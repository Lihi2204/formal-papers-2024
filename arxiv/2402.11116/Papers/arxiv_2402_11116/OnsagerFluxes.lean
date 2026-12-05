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

public import Papers.arxiv_2402_11116.SemidefiniteCurvature

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# GNS Metriplectic Brackets, Onsager Flux-Affinity Relations, and Chain-Rule Closure

Formalizes Sections 2.3.3 and 2.4.2 of `arXiv:2402.11116v1` under standard Lean axioms:

1. General 6-field fluid Kulkarni–Nomizu 4- and 2-brackets (`\eqref{ML4bkt}`, `\eqref{chns4}`):
   `phaseVal6`, `phaseGrad6`, `fluidKNFourBracket`, `fluidKNTwoBracket`, symmetries, and
   Second Law nonnegativity via `knSectionalCurvature_nonneg`.
2. Specific GNS metriplectic 4- and 2-brackets (`\eqref{4BSICHNS}`): `gnsFourBracket`,
   specialization `gnsFourBracket_eq_fluidKNFourBracket`, first/second laws, and `gnsTwoBracket`.
3. Energy-representation `ξ`-coordinates (`\eqref{psim1}`, `\eqref{2bktxi}`), Onsager tensor
   (`\eqref{tensorL2}`), flux-affinity identities (`\eqref{L1}`–`\eqref{L3}`), `gnsXiTwoBracket`
   (`\eqref{Dissbracket}`), and chain-rule closure `gnsXiTwoBracket_chainRule_eq_gnsTwoBracket`.

## Main declarations

- `Papers.arxiv_2402_11116.phaseVal6`, `Papers.arxiv_2402_11116.phaseGrad6`,
  `Papers.arxiv_2402_11116.fluidKNFourBracket`, `Papers.arxiv_2402_11116.fluidKNTwoBracket`
- `Papers.arxiv_2402_11116.gnsFourBracket`,
  `Papers.arxiv_2402_11116.gnsFourBracket_eq_fluidKNFourBracket`,
  `Papers.arxiv_2402_11116.gnsTwoBracket`
- `Papers.arxiv_2402_11116.XiCoords`, `Papers.arxiv_2402_11116.xiTwoBracket`,
  `Papers.arxiv_2402_11116.onsagerBilinForm`, `Papers.arxiv_2402_11116.onsagerFluxM_eq`,
  `Papers.arxiv_2402_11116.onsagerFluxE_eq`, `Papers.arxiv_2402_11116.onsagerFluxC_eq`,
  `Papers.arxiv_2402_11116.gnsXiTwoBracket`,
  `Papers.arxiv_2402_11116.gnsXiTwoBracket_chainRule_eq_gnsTwoBracket`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`):
  - `\label{sssec:GNS}`, `\label{MSI}`–`\label{4BSICHNS}` (lines 780–873).
  - `\label{ssec:SI2bkt}`, `\label{2bktxi}` (lines 973–1008).
  - `\label{ssec:fandf}`, `\label{L1}`–`\label{Dissbracket}` (lines 1013–1122).

## Formalization Notes

None in this module (in `\eqref{tensorL2}`, line 1086 writes `L_{e\tilde{c}} = T \mu \bar{D}'` while
the text states `L_{e\tilde{c}} = L_{\tilde{c}e}` and `\bar{D}` is symmetric).
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Gradient RealInnerProductSpace

noncomputable section

/-! ### Private Calculus & Linear Algebra Helpers -/

private theorem inner_clm_comm_of_adjoint_eq {A : Space3 →L[ℝ] Space3}
    (hA : A.adjoint = A) (u w : Space3) : ⟪u, A w⟫ = ⟪w, A u⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, hA, real_inner_comm]

private theorem frobeniusInner_outerProd_left (u w : Space3) (B : Space3 →L[ℝ] Space3) :
    frobeniusInner (outerProd u w) B = ⟪u, B.adjoint w⟫ := by
  rw [frobeniusInner_def]
  conv_rhs => rw [← sum_stdBasis3_smul u, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [outerProd_apply, real_inner_smul_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm w, inner_stdBasis3_right]

private theorem outerProd_add_left (a b w : Space3) :
    outerProd (a + b) w = outerProd a w + outerProd b w := by
  ext h; simp [outerProd_apply, inner_add_left, add_smul]

private theorem outerProd_smul_left (c : ℝ) (a w : Space3) :
    outerProd (c • a) w = c • outerProd a w := by
  ext h; simp [outerProd_apply, real_inner_smul_left, smul_smul]

private theorem gradient_congr_eventuallyEq {f g : Space3 → ℝ} {x : Space3}
    (h : f =ᶠ[𝓝 x] g) : ∇ f x = ∇ g x := by
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, inner_gradient_left, h.fderiv_eq]

private theorem gradient_const {c : ℝ} (x : Space3) : ∇ (fun _ : Space3 ↦ c) x = 0 := by
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left]; simp

private theorem gradient_neg {f : Space3 → ℝ} {x : Space3} (hf : DifferentiableAt ℝ f x) :
    ∇ (fun y ↦ -f y) x = -∇ f x := by
  have hneg : HasFDerivAt (fun y ↦ -f y) (-fderiv ℝ f x) x := hf.hasFDerivAt.neg
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, inner_neg_left, inner_gradient_left, hneg.fderiv, neg_apply]

private theorem gradient_inv {T : Space3 → ℝ} {x : Space3} (hT : DifferentiableAt ℝ T x)
    (hT0 : T x ≠ 0) : ∇ (fun y ↦ 1 / T y) x = -(1 / T x ^ 2) • ∇ T x := by
  have hinv : HasFDerivAt (fun y ↦ 1 / T y) (-(T x ^ 2)⁻¹ • fderiv ℝ T x) x :=
    ((hasDerivAt_inv hT0).comp_hasFDerivAt x hT.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ one_div (T y))
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, hinv.fderiv, inner_smul_left, inner_gradient_left, smul_apply,
    smul_eq_mul, RCLike.conj_to_real]
  simp only [one_div]

private theorem gradient_div {f T : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0) :
    ∇ (fun y ↦ f y / T y) x = (1 / T x ^ 2) • (T x • ∇ f x - f x • ∇ T x) := by
  have hinv := (hasDerivAt_inv hT0).comp_hasFDerivAt x hT.hasFDerivAt
  have hmul : HasFDerivAt (fun y ↦ f y / T y)
      (f x • -(T x ^ 2)⁻¹ • fderiv ℝ T x + (T x)⁻¹ • fderiv ℝ f x) x :=
    (hf.hasFDerivAt.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv (f y) (T y))
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, hmul.fderiv, inner_smul_left, inner_sub_left, inner_smul_left,
    inner_smul_left, inner_gradient_left, inner_gradient_left]
  simp only [add_apply, smul_apply, smul_eq_mul, RCLike.conj_to_real]
  field_simp [hT0]; ring

private theorem gradient_sub_mul {f g h : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    ∇ (fun y ↦ f y - g y * h y) x = ∇ f x - (g x • ∇ h x + h x • ∇ g x) := by
  have hsub : HasFDerivAt (fun y ↦ f y - g y * h y)
      (fderiv ℝ f x - (g x • fderiv ℝ h x + h x • fderiv ℝ g x)) x :=
    hf.hasFDerivAt.sub (hg.hasFDerivAt.mul hh.hasFDerivAt)
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, hsub.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, inner_sub_left, inner_add_left,
    inner_smul_left, inner_gradient_left, RCLike.conj_to_real]

private theorem fderiv_smul_vec {c : Space3 → ℝ} {w : Space3 → Space3} {x : Space3}
    (hc : DifferentiableAt ℝ c x) (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ (fun y ↦ c y • w y) x = c x • fderiv ℝ w x + outerProd (∇ c x) (w x) := by
  have hsmul : HasFDerivAt (fun y ↦ c y • w y)
      (c x • fderiv ℝ w x + (fderiv ℝ c x).smulRight (w x)) x :=
    hc.hasFDerivAt.smul hw.hasFDerivAt
  rw [hsmul.fderiv]
  ext h i
  simp [outerProd_apply, inner_gradient_left]

/-! ### 1. General 6-Field Fluid Kulkarni–Nomizu 4-Bracket and 2-Bracket -/

/-- Six-component evaluation `(m₀, m₁, m₂, ρ, c̃, σ)` of a `PhaseSpace` field `ξ` at `x`. -/
def phaseVal6 (ξ : PhaseSpace) (x : Space3) : Fin 6 → ℝ
  | ⟨0, _⟩ => ξ.1 x 0 | ⟨1, _⟩ => ξ.1 x 1 | ⟨2, _⟩ => ξ.1 x 2
  | ⟨3, _⟩ => ξ.2.1 x | ⟨4, _⟩ => ξ.2.2.1 x | ⟨5, _⟩ => ξ.2.2.2 x

theorem phaseVal6_def (ξ : PhaseSpace) (x : Space3) :
    phaseVal6 ξ x = fun i : Fin 6 ↦ match i with
      | ⟨0, _⟩ => ξ.1 x 0 | ⟨1, _⟩ => ξ.1 x 1 | ⟨2, _⟩ => ξ.1 x 2
      | ⟨3, _⟩ => ξ.2.1 x | ⟨4, _⟩ => ξ.2.2.1 x | ⟨5, _⟩ => ξ.2.2.2 x := by rfl

@[simp, grind =] theorem phaseVal6_zero (ξ : PhaseSpace) (x : Space3) :
    phaseVal6 ξ x 0 = ξ.1 x 0 := by rfl
@[simp, grind =] theorem phaseVal6_one (ξ : PhaseSpace) (x : Space3) :
    phaseVal6 ξ x 1 = ξ.1 x 1 := by rfl
@[simp, grind =] theorem phaseVal6_two (ξ : PhaseSpace) (x : Space3) :
    phaseVal6 ξ x 2 = ξ.1 x 2 := by rfl
@[simp, grind =] theorem phaseVal6_three (ξ : PhaseSpace) (x : Space3) :
    phaseVal6 ξ x 3 = ξ.2.1 x := by rfl
@[simp, grind =] theorem phaseVal6_four (ξ : PhaseSpace) (x : Space3) :
    phaseVal6 ξ x 4 = ξ.2.2.1 x := by rfl
@[simp, grind =] theorem phaseVal6_five (ξ : PhaseSpace) (x : Space3) :
    phaseVal6 ξ x 5 = ξ.2.2.2 x := by rfl

/-- Six-component spatial gradient `(∇ m₀, ∇ m₁, ∇ m₂, ∇ ρ, ∇ c̃, ∇ σ)` of `ξ` at `x`. -/
def phaseGrad6 (ξ : PhaseSpace) (x : Space3) : Fin 6 → Space3
  | ⟨0, _⟩ => ∇ (fun y ↦ ξ.1 y 0) x | ⟨1, _⟩ => ∇ (fun y ↦ ξ.1 y 1) x
  | ⟨2, _⟩ => ∇ (fun y ↦ ξ.1 y 2) x | ⟨3, _⟩ => ∇ ξ.2.1 x
  | ⟨4, _⟩ => ∇ ξ.2.2.1 x | ⟨5, _⟩ => ∇ ξ.2.2.2 x

theorem phaseGrad6_def (ξ : PhaseSpace) (x : Space3) :
    phaseGrad6 ξ x = fun i : Fin 6 ↦ match i with
      | ⟨0, _⟩ => ∇ (fun y ↦ ξ.1 y 0) x | ⟨1, _⟩ => ∇ (fun y ↦ ξ.1 y 1) x
      | ⟨2, _⟩ => ∇ (fun y ↦ ξ.1 y 2) x | ⟨3, _⟩ => ∇ ξ.2.1 x
      | ⟨4, _⟩ => ∇ ξ.2.2.1 x | ⟨5, _⟩ => ∇ ξ.2.2.2 x := by rfl

@[simp, grind =] theorem phaseGrad6_zero (ξ : PhaseSpace) (x : Space3) :
    phaseGrad6 ξ x 0 = ∇ (fun y ↦ ξ.1 y 0) x := by rfl
@[simp, grind =] theorem phaseGrad6_one (ξ : PhaseSpace) (x : Space3) :
    phaseGrad6 ξ x 1 = ∇ (fun y ↦ ξ.1 y 1) x := by rfl
@[simp, grind =] theorem phaseGrad6_two (ξ : PhaseSpace) (x : Space3) :
    phaseGrad6 ξ x 2 = ∇ (fun y ↦ ξ.1 y 2) x := by rfl
@[simp, grind =] theorem phaseGrad6_three (ξ : PhaseSpace) (x : Space3) :
    phaseGrad6 ξ x 3 = ∇ ξ.2.1 x := by rfl
@[simp, grind =] theorem phaseGrad6_four (ξ : PhaseSpace) (x : Space3) :
    phaseGrad6 ξ x 4 = ∇ ξ.2.2.1 x := by rfl
@[simp, grind =] theorem phaseGrad6_five (ξ : PhaseSpace) (x : Space3) :
    phaseGrad6 ξ x 5 = ∇ ξ.2.2.2 x := by rfl

private theorem phaseGrad6_fin3 (ξ : PhaseSpace) (x : Space3) (i : Fin 3) :
    phaseGrad6 ξ x ⟨i.1, by omega⟩ = ∇ (fun y ↦ ξ.1 y i) x := by
  fin_cases i <;> rfl

/-- General 6-field fluid Kulkarni–Nomizu metriplectic 4-bracket (`\eqref{ML4bkt}`). -/
def fluidKNFourBracket (Ω : Set Space3)
    (A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ))
    (B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) : ℝ :=
  weightedPointwiseKNBracket Ω (fun _ ↦ 1)
    (fun x ξ₁ ξ₂ ↦ B x (phaseGrad6 ξ₁ x) (phaseGrad6 ξ₂ x))
    (fun x ξ₁ ξ₂ ↦ A x (phaseVal6 ξ₁ x) (phaseVal6 ξ₂ x))
    F K G N ψ

theorem fluidKNFourBracket_def (Ω : Set Space3)
    (A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ))
    (B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    fluidKNFourBracket Ω A B F K G N ψ =
      weightedPointwiseKNBracket Ω (fun _ ↦ 1)
        (fun x ξ₁ ξ₂ ↦ B x (phaseGrad6 ξ₁ x) (phaseGrad6 ξ₂ x))
        (fun x ξ₁ ξ₂ ↦ A x (phaseVal6 ξ₁ x) (phaseVal6 ξ₂ x))
        F K G N ψ := by rfl

/-- General 6-field fluid Kulkarni–Nomizu metriplectic 2-bracket `(F, G)_H` (`\eqref{chns4}`). -/
def fluidKNTwoBracket (Ω : Set Space3)
    (A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ))
    (B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F G H : PhaseSpace → ℝ) (ψ : PhaseSpace) : ℝ :=
  ∫ x in Ω,
    (B x (phaseGrad6 (variationalDeriv Ω F ψ) x) (phaseGrad6 (variationalDeriv Ω G ψ) x) *
        A x (phaseVal6 (variationalDeriv Ω H ψ) x) (phaseVal6 (variationalDeriv Ω H ψ) x) -
      B x (phaseGrad6 (variationalDeriv Ω F ψ) x) (phaseGrad6 (variationalDeriv Ω H ψ) x) *
        A x (phaseVal6 (variationalDeriv Ω H ψ) x) (phaseVal6 (variationalDeriv Ω G ψ) x) +
      B x (phaseGrad6 (variationalDeriv Ω H ψ) x) (phaseGrad6 (variationalDeriv Ω H ψ) x) *
        A x (phaseVal6 (variationalDeriv Ω F ψ) x) (phaseVal6 (variationalDeriv Ω G ψ) x) -
      B x (phaseGrad6 (variationalDeriv Ω H ψ) x) (phaseGrad6 (variationalDeriv Ω G ψ) x) *
        A x (phaseVal6 (variationalDeriv Ω F ψ) x) (phaseVal6 (variationalDeriv Ω H ψ) x))

theorem fluidKNTwoBracket_def (Ω : Set Space3)
    (A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ))
    (B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F G H : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    fluidKNTwoBracket Ω A B F G H ψ =
      ∫ x in Ω,
        (B x (phaseGrad6 (variationalDeriv Ω F ψ) x) (phaseGrad6 (variationalDeriv Ω G ψ) x) *
            A x (phaseVal6 (variationalDeriv Ω H ψ) x) (phaseVal6 (variationalDeriv Ω H ψ) x) -
          B x (phaseGrad6 (variationalDeriv Ω F ψ) x) (phaseGrad6 (variationalDeriv Ω H ψ) x) *
            A x (phaseVal6 (variationalDeriv Ω H ψ) x) (phaseVal6 (variationalDeriv Ω G ψ) x) +
          B x (phaseGrad6 (variationalDeriv Ω H ψ) x) (phaseGrad6 (variationalDeriv Ω H ψ) x) *
            A x (phaseVal6 (variationalDeriv Ω F ψ) x) (phaseVal6 (variationalDeriv Ω G ψ) x) -
          B x (phaseGrad6 (variationalDeriv Ω H ψ) x) (phaseGrad6 (variationalDeriv Ω G ψ) x) *
            A x (phaseVal6 (variationalDeriv Ω F ψ) x)
              (phaseVal6 (variationalDeriv Ω H ψ) x)) := by rfl

theorem fluidKNTwoBracket_eq_fourBracket (Ω : Set Space3)
    (A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ))
    (B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F G H : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    fluidKNTwoBracket Ω A B F G H ψ = fluidKNFourBracket Ω A B F H G H ψ := by
  rw [fluidKNTwoBracket_def, fluidKNFourBracket_def, weightedPointwiseKNBracket_def]
  exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ by ring)

theorem fluidKNFourBracket_antisymm_first (Ω : Set Space3)
    (A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ))
    (B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    fluidKNFourBracket Ω A B F K G N ψ = -fluidKNFourBracket Ω A B K F G N ψ :=
  weightedPointwiseKNBracket_antisymm_first Ω _ _ _ F K G N ψ

theorem fluidKNFourBracket_antisymm_second (Ω : Set Space3)
    (A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ))
    (B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    fluidKNFourBracket Ω A B F K G N ψ = -fluidKNFourBracket Ω A B F K N G ψ :=
  weightedPointwiseKNBracket_antisymm_second Ω _ _ _ F K G N ψ

theorem fluidKNFourBracket_swap_pairs {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ)}
    {B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3)}
    (hA : ∀ x ∈ Ω, (A x).IsSymm) (hB : ∀ x ∈ Ω, (B x).IsSymm)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    fluidKNFourBracket Ω A B F K G N ψ = fluidKNFourBracket Ω A B G N F K ψ :=
  weightedPointwiseKNBracket_swap_pairs hΩ _
    (fun x hx _ _ ↦ (hB x hx).eq _ _) (fun x hx _ _ ↦ (hA x hx).eq _ _) F K G N ψ

theorem fluidKNFourBracket_first_law (Ω : Set Space3)
    (A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ))
    (B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (H S : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    fluidKNFourBracket Ω A B H H S H ψ = 0 :=
  weightedPointwiseKNBracket_first_law Ω _ _ _ H S ψ

private def liftBilinGrad6 (B : LinearMap.BilinForm ℝ (Fin 6 → Space3)) :
    LinearMap.BilinForm ℝ ((Fin 6 → Space3) × (Fin 6 → ℝ)) :=
  LinearMap.mk₂ ℝ (fun u w ↦ B u.1 w.1)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private def liftBilinVal6 (A : LinearMap.BilinForm ℝ (Fin 6 → ℝ)) :
    LinearMap.BilinForm ℝ ((Fin 6 → Space3) × (Fin 6 → ℝ)) :=
  LinearMap.mk₂ ℝ (fun u w ↦ A u.2 w.2)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Second Law for `fluidKNFourBracket`: `0 ≤ (S, H; S, H)` whenever `A x`, `B x` are symmetric
positive semidefinite on `Ω`. -/
theorem fluidKNFourBracket_second_law {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ)}
    {B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3)}
    (hA_symm : ∀ x ∈ Ω, (A x).IsSymm) (hA_psd : ∀ x ∈ Ω, (A x).IsPosSemidef)
    (hB_symm : ∀ x ∈ Ω, (B x).IsSymm) (hB_psd : ∀ x ∈ Ω, (B x).IsPosSemidef)
    (S H : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    0 ≤ fluidKNFourBracket Ω A B S H S H ψ := by
  rw [fluidKNFourBracket_def, weightedPointwiseKNBracket_def]
  refine setIntegral_nonneg hΩ fun x hx ↦ ?_
  have hBs : (liftBilinGrad6 (B x)).IsSymm := ⟨fun u w ↦ by
    change (B x) u.1 w.1 = (B x) w.1 u.1
    exact (hB_symm x hx).eq u.1 w.1⟩
  have hAs : (liftBilinVal6 (A x)).IsSymm := ⟨fun u w ↦ by
    change (A x) u.2 w.2 = (A x) w.2 u.2
    exact (hA_symm x hx).eq u.2 w.2⟩
  have hBp : (liftBilinGrad6 (B x)).IsPosSemidef :=
    (LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg _ hBs).mpr fun u ↦ by
      change 0 ≤ (B x) u.1 u.1
      exact bilinForm_self_nonneg (hB_symm x hx) (hB_psd x hx) u.1
  have hAp : (liftBilinVal6 (A x)).IsPosSemidef :=
    (LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg _ hAs).mpr fun u ↦ by
      change 0 ≤ (A x) u.2 u.2
      exact bilinForm_self_nonneg (hA_symm x hx) (hA_psd x hx) u.2
  have hkn := knSectionalCurvature_nonneg hBs hBp hAs hAp
    (phaseGrad6 (variationalDeriv Ω S ψ) x, phaseVal6 (variationalDeriv Ω S ψ) x)
    (phaseGrad6 (variationalDeriv Ω H ψ) x, phaseVal6 (variationalDeriv Ω H ψ) x)
  simpa only [knSectionalCurvature_def, knDualProduct_apply, liftBilinGrad6, liftBilinVal6,
    LinearMap.mk₂_apply, one_mul] using hkn

theorem fluidKNTwoBracket_symm {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ)}
    {B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3)}
    (hA : ∀ x ∈ Ω, (A x).IsSymm) (hB : ∀ x ∈ Ω, (B x).IsSymm)
    (F G H : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    fluidKNTwoBracket Ω A B F G H ψ = fluidKNTwoBracket Ω A B G F H ψ := by
  rw [fluidKNTwoBracket_eq_fourBracket, fluidKNTwoBracket_eq_fourBracket,
    fluidKNFourBracket_swap_pairs hΩ hA hB]

theorem fluidKNTwoBracket_hamiltonian_left (Ω : Set Space3)
    (A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ))
    (B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F H : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    fluidKNTwoBracket Ω A B H F H ψ = 0 := by
  rw [fluidKNTwoBracket_eq_fourBracket, fluidKNFourBracket_first_law]

theorem fluidKNTwoBracket_hamiltonian_right (Ω : Set Space3)
    (A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ))
    (B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F H : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    fluidKNTwoBracket Ω A B F H H ψ = 0 := by
  rw [fluidKNTwoBracket_eq_fourBracket]
  linarith [fluidKNFourBracket_antisymm_second Ω A B F H H H ψ]

theorem fluidKNTwoBracket_self_nonneg {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {A : Space3 → LinearMap.BilinForm ℝ (Fin 6 → ℝ)}
    {B : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3)}
    (hA_symm : ∀ x ∈ Ω, (A x).IsSymm) (hA_psd : ∀ x ∈ Ω, (A x).IsPosSemidef)
    (hB_symm : ∀ x ∈ Ω, (B x).IsSymm) (hB_psd : ∀ x ∈ Ω, (B x).IsPosSemidef)
    (F H : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    0 ≤ fluidKNTwoBracket Ω A B F F H ψ := by
  rw [fluidKNTwoBracket_eq_fourBracket]
  exact fluidKNFourBracket_second_law hΩ hA_symm hA_psd hB_symm hB_psd F H ψ

/-! ### 2. Specific GNS Metriplectic 4-Bracket and 2-Bracket (`\eqref{4BSICHNS}`) -/

/-- Pointwise integrand density of the GNS metriplectic 4-bracket (`\eqref{4BSICHNS}`). -/
def gnsFourBracketDensity (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (x : Space3) (ξF ξK ξG ξN : PhaseSpace) : ℝ :=
  (1 / T x) *
    (frobeniusInner (ξK.2.2.2 x • fderiv ℝ ξF.1 x - ξF.2.2.2 x • fderiv ℝ ξK.1 x)
        (viscousStress (η x) (ζ x)
          (ξN.2.2.2 x • fderiv ℝ ξG.1 x - ξG.2.2.2 x • fderiv ℝ ξN.1 x)) +
      (1 / T x) *
        ⟪ξK.2.2.2 x • ∇ ξF.2.2.2 x - ξF.2.2.2 x • ∇ ξK.2.2.2 x,
          κ x (ξN.2.2.2 x • ∇ ξG.2.2.2 x - ξG.2.2.2 x • ∇ ξN.2.2.2 x)⟫ +
      ⟪ξK.2.2.2 x • ∇ ξF.2.2.1 x - ξF.2.2.2 x • ∇ ξK.2.2.1 x,
        D x (ξN.2.2.2 x • ∇ ξG.2.2.1 x - ξG.2.2.2 x • ∇ ξN.2.2.1 x)⟫)

theorem gnsFourBracketDensity_def (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (x : Space3) (ξF ξK ξG ξN : PhaseSpace) :
    gnsFourBracketDensity η ζ κ D T x ξF ξK ξG ξN =
      (1 / T x) *
        (frobeniusInner (ξK.2.2.2 x • fderiv ℝ ξF.1 x - ξF.2.2.2 x • fderiv ℝ ξK.1 x)
            (viscousStress (η x) (ζ x)
              (ξN.2.2.2 x • fderiv ℝ ξG.1 x - ξG.2.2.2 x • fderiv ℝ ξN.1 x)) +
          (1 / T x) *
            ⟪ξK.2.2.2 x • ∇ ξF.2.2.2 x - ξF.2.2.2 x • ∇ ξK.2.2.2 x,
              κ x (ξN.2.2.2 x • ∇ ξG.2.2.2 x - ξG.2.2.2 x • ∇ ξN.2.2.2 x)⟫ +
          ⟪ξK.2.2.2 x • ∇ ξF.2.2.1 x - ξF.2.2.2 x • ∇ ξK.2.2.1 x,
            D x (ξN.2.2.2 x • ∇ ξG.2.2.1 x - ξG.2.2.2 x • ∇ ξN.2.2.1 x)⟫) := by rfl

/-- GNS 4-bracket evaluated directly on four variational derivative fields. -/
def gnsFourBracketFromDerivs (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (ξF ξK ξG ξN : PhaseSpace) : ℝ :=
  ∫ x in Ω, gnsFourBracketDensity η ζ κ D T x ξF ξK ξG ξN

theorem gnsFourBracketFromDerivs_def (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (ξF ξK ξG ξN : PhaseSpace) :
    gnsFourBracketFromDerivs Ω η ζ κ D T ξF ξK ξG ξN =
      ∫ x in Ω, gnsFourBracketDensity η ζ κ D T x ξF ξK ξG ξN := by rfl

/-- Specific GNS metriplectic 4-bracket `(F, K; G, N)` (`\eqref{4BSICHNS}`). -/
def gnsFourBracket (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) : ℝ :=
  gnsFourBracketFromDerivs Ω η ζ κ D T
    (variationalDeriv Ω F ψ) (variationalDeriv Ω K ψ)
    (variationalDeriv Ω G ψ) (variationalDeriv Ω N ψ)

theorem gnsFourBracket_def (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    gnsFourBracket Ω η ζ κ D T F K G N ψ =
      gnsFourBracketFromDerivs Ω η ζ κ D T
        (variationalDeriv Ω F ψ) (variationalDeriv Ω K ψ)
        (variationalDeriv Ω G ψ) (variationalDeriv Ω N ψ) := by rfl

/-- Rank-2 tensor `∑ᵢ (uᵢ · ·) eᵢ` reconstructing `∇ F_m` from `Fin 6 → Space3`. -/
def tensorFromGrad3 (u : Fin 6 → Space3) : Space3 →L[ℝ] Space3 :=
  ∑ i : Fin 3, (innerSL ℝ (u ⟨i.1, by omega⟩)).smulRight (stdBasis3 i)

theorem tensorFromGrad3_def (u : Fin 6 → Space3) :
    tensorFromGrad3 u =
      ∑ i : Fin 3, (innerSL ℝ (u ⟨i.1, by omega⟩)).smulRight (stdBasis3 i) := by rfl

@[simp, grind =]
theorem tensorFromGrad3_apply (u : Fin 6 → Space3) (h : Space3) :
    tensorFromGrad3 u h = ∑ i : Fin 3, ⟪u ⟨i.1, by omega⟩, h⟫ • stdBasis3 i := by
  simp [tensorFromGrad3_def]

private theorem tensorFromGrad3_add (u w : Fin 6 → Space3) :
    tensorFromGrad3 (u + w) = tensorFromGrad3 u + tensorFromGrad3 w := by
  ext h i; simp [inner_add_left, add_smul, Finset.sum_add_distrib]

private theorem tensorFromGrad3_smul (c : ℝ) (u : Fin 6 → Space3) :
    tensorFromGrad3 (c • u) = c • tensorFromGrad3 u := by
  ext h i; simp [real_inner_smul_left, ← smul_smul, Finset.smul_sum]

private theorem tensorFromGrad3_sub (u w : Fin 6 → Space3) :
    tensorFromGrad3 (u - w) = tensorFromGrad3 u - tensorFromGrad3 w := by
  ext h i; simp [inner_sub_left, sub_smul, Finset.sum_sub_distrib]

private theorem tensorFromGrad3_phaseGrad6 {ξ : PhaseSpace} {x : Space3}
    (hξ : DifferentiableAt ℝ ξ.1 x) :
    tensorFromGrad3 (phaseGrad6 ξ x) = fderiv ℝ ξ.1 x := by
  apply ContinuousLinearMap.ext; intro h
  conv_rhs => rw [← sum_stdBasis3_smul (fderiv ℝ ξ.1 x h)]
  rw [tensorFromGrad3_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phaseGrad6_fin3, inner_gradient_left]
  have heq : (fun y ↦ ξ.1 y i) = fun y ↦ innerSL ℝ (stdBasis3 i) (ξ.1 y) := by
    ext y; simp [inner_stdBasis3_left]
  have hf : HasFDerivAt (fun y ↦ innerSL ℝ (stdBasis3 i) (ξ.1 y))
      ((innerSL ℝ (stdBasis3 i)).comp (fderiv ℝ ξ.1 x)) x :=
    (innerSL ℝ (stdBasis3 i)).hasFDerivAt.comp x hξ.hasFDerivAt
  rw [heq, hf.fderiv, comp_apply, innerSL_apply_apply, inner_stdBasis3_left]

/-- Rank-1 entropy bilinear form `M(u, w) = u₅ w₅` (`\eqref{MSI}`). -/
def gnsEntropyMetricForm : LinearMap.BilinForm ℝ (Fin 6 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u w ↦ u 5 * w 5)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp, grind =]
theorem gnsEntropyMetricForm_apply (u w : Fin 6 → ℝ) :
    gnsEntropyMetricForm u w = u 5 * w 5 := by rfl

/-- Block-diagonal GNS dissipative bilinear form `Σ` (`\eqref{SiSI}`, `\eqref{TensorsLa}`). -/
def gnsDissipationMetricForm (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (x : Space3) : LinearMap.BilinForm ℝ (Fin 6 → Space3) :=
  LinearMap.mk₂ ℝ
    (fun u w ↦
      (1 / T x) *
        (frobeniusInner (tensorFromGrad3 u) (viscousStress (η x) (ζ x) (tensorFromGrad3 w)) +
          (1 / T x) * ⟪u 5, κ x (w 5)⟫ + ⟪u 4, D x (w 4)⟫))
    (fun _ _ _ ↦ by
      simp only [tensorFromGrad3_add, frobeniusInner_add_left, Pi.add_apply, inner_add_left]
      ring)
    (fun _ _ _ ↦ by
      simp only [tensorFromGrad3_smul, frobeniusInner_smul_left, Pi.smul_apply,
        real_inner_smul_left, smul_eq_mul]
      ring)
    (fun _ _ _ ↦ by
      simp only [tensorFromGrad3_add, viscousStress_add, frobeniusInner_add_right, Pi.add_apply,
        map_add, inner_add_right]
      ring)
    (fun _ _ _ ↦ by
      simp only [tensorFromGrad3_smul, viscousStress_smul, frobeniusInner_smul_right, Pi.smul_apply,
        map_smul, real_inner_smul_right, smul_eq_mul]
      ring)

@[simp, grind =]
theorem gnsDissipationMetricForm_apply (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (x : Space3)
    (u w : Fin 6 → Space3) :
    gnsDissipationMetricForm η ζ κ D T x u w =
      (1 / T x) *
        (frobeniusInner (tensorFromGrad3 u) (viscousStress (η x) (ζ x) (tensorFromGrad3 w)) +
          (1 / T x) * ⟪u 5, κ x (w 5)⟫ + ⟪u 4, D x (w 4)⟫) := by rfl

/-- Specialization theorem: `gnsFourBracket` (`\eqref{4BSICHNS}`) equals `fluidKNFourBracket`
(`\eqref{ML4bkt}`) with `M = gnsEntropyMetricForm` and `Σ = gnsDissipationMetricForm`. -/
theorem gnsFourBracket_eq_fluidKNFourBracket {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    {F K G N : PhaseSpace → ℝ} {ψ : PhaseSpace}
    (hF : ∀ x ∈ Ω, DifferentiableAt ℝ (variationalDeriv Ω F ψ).1 x)
    (hK : ∀ x ∈ Ω, DifferentiableAt ℝ (variationalDeriv Ω K ψ).1 x)
    (hG : ∀ x ∈ Ω, DifferentiableAt ℝ (variationalDeriv Ω G ψ).1 x)
    (hN : ∀ x ∈ Ω, DifferentiableAt ℝ (variationalDeriv Ω N ψ).1 x) :
    gnsFourBracket Ω η ζ κ D T F K G N ψ =
      fluidKNFourBracket Ω (fun _ ↦ gnsEntropyMetricForm)
        (gnsDissipationMetricForm η ζ κ D T) F K G N ψ := by
  rw [gnsFourBracket_def, gnsFourBracketFromDerivs_def, fluidKNFourBracket_def,
    weightedPointwiseKNBracket_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  set ξF := variationalDeriv Ω F ψ
  set ξK := variationalDeriv Ω K ψ
  set ξG := variationalDeriv Ω G ψ
  set ξN := variationalDeriv Ω N ψ
  set B := gnsDissipationMetricForm η ζ κ D T x
  have hB : B (phaseGrad6 ξF x) (phaseGrad6 ξG x) * (ξK.2.2.2 x * ξN.2.2.2 x) -
      B (phaseGrad6 ξF x) (phaseGrad6 ξN x) * (ξK.2.2.2 x * ξG.2.2.2 x) +
      ξF.2.2.2 x * ξG.2.2.2 x * B (phaseGrad6 ξK x) (phaseGrad6 ξN x) -
      ξF.2.2.2 x * ξN.2.2.2 x * B (phaseGrad6 ξK x) (phaseGrad6 ξG x) =
      B (ξK.2.2.2 x • phaseGrad6 ξF x - ξF.2.2.2 x • phaseGrad6 ξK x)
        (ξN.2.2.2 x • phaseGrad6 ξG x - ξG.2.2.2 x • phaseGrad6 ξN x) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  simp only [gnsEntropyMetricForm_apply, phaseVal6_five, one_mul]
  rw [hB]
  simp only [B, gnsDissipationMetricForm_apply, tensorFromGrad3_sub, tensorFromGrad3_smul,
    tensorFromGrad3_phaseGrad6 (hF x hx), tensorFromGrad3_phaseGrad6 (hK x hx),
    tensorFromGrad3_phaseGrad6 (hG x hx), tensorFromGrad3_phaseGrad6 (hN x hx),
    gnsFourBracketDensity_def, Pi.sub_apply, Pi.smul_apply, phaseGrad6_four, phaseGrad6_five]

theorem gnsFourBracket_antisymm_first (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    gnsFourBracket Ω η ζ κ D T F K G N ψ = -gnsFourBracket Ω η ζ κ D T K F G N ψ := by
  rw [gnsFourBracket_def, gnsFourBracket_def, gnsFourBracketFromDerivs_def,
    gnsFourBracketFromDerivs_def, ← integral_neg]
  refine congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
  set ξF := variationalDeriv Ω F ψ
  set ξK := variationalDeriv Ω K ψ
  have hs1 : ξK.2.2.2 x • fderiv ℝ ξF.1 x - ξF.2.2.2 x • fderiv ℝ ξK.1 x =
      (-1 : ℝ) • (ξF.2.2.2 x • fderiv ℝ ξK.1 x - ξK.2.2.2 x • fderiv ℝ ξF.1 x) := by
    rw [neg_one_smul, neg_sub]
  have hs2 : ξK.2.2.2 x • ∇ ξF.2.2.2 x - ξF.2.2.2 x • ∇ ξK.2.2.2 x =
      (-1 : ℝ) • (ξF.2.2.2 x • ∇ ξK.2.2.2 x - ξK.2.2.2 x • ∇ ξF.2.2.2 x) := by
    rw [neg_one_smul, neg_sub]
  have hs3 : ξK.2.2.2 x • ∇ ξF.2.2.1 x - ξF.2.2.2 x • ∇ ξK.2.2.1 x =
      (-1 : ℝ) • (ξF.2.2.2 x • ∇ ξK.2.2.1 x - ξK.2.2.2 x • ∇ ξF.2.2.1 x) := by
    rw [neg_one_smul, neg_sub]
  rw [gnsFourBracketDensity_def, gnsFourBracketDensity_def, hs1, hs2, hs3]
  simp only [frobeniusInner_smul_left, real_inner_smul_left]; ring

theorem gnsFourBracket_antisymm_second (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    gnsFourBracket Ω η ζ κ D T F K G N ψ = -gnsFourBracket Ω η ζ κ D T F K N G ψ := by
  rw [gnsFourBracket_def, gnsFourBracket_def, gnsFourBracketFromDerivs_def,
    gnsFourBracketFromDerivs_def, ← integral_neg]
  refine congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
  set ξG := variationalDeriv Ω G ψ
  set ξN := variationalDeriv Ω N ψ
  have hs1 : ξN.2.2.2 x • fderiv ℝ ξG.1 x - ξG.2.2.2 x • fderiv ℝ ξN.1 x =
      (-1 : ℝ) • (ξG.2.2.2 x • fderiv ℝ ξN.1 x - ξN.2.2.2 x • fderiv ℝ ξG.1 x) := by
    rw [neg_one_smul, neg_sub]
  have hs2 : ξN.2.2.2 x • ∇ ξG.2.2.2 x - ξG.2.2.2 x • ∇ ξN.2.2.2 x =
      (-1 : ℝ) • (ξG.2.2.2 x • ∇ ξN.2.2.2 x - ξN.2.2.2 x • ∇ ξG.2.2.2 x) := by
    rw [neg_one_smul, neg_sub]
  have hs3 : ξN.2.2.2 x • ∇ ξG.2.2.1 x - ξG.2.2.2 x • ∇ ξN.2.2.1 x =
      (-1 : ℝ) • (ξG.2.2.2 x • ∇ ξN.2.2.1 x - ξN.2.2.2 x • ∇ ξG.2.2.1 x) := by
    rw [neg_one_smul, neg_sub]
  rw [gnsFourBracketDensity_def, gnsFourBracketDensity_def, hs1, hs2, hs3]
  simp only [viscousStress_smul, frobeniusInner_smul_right, map_smul, real_inner_smul_right]
  ring

theorem gnsFourBracket_swap_pairs {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    (η ζ : Space3 → ℝ) {κ D : Space3 → Space3 →L[ℝ] Space3} (T : Space3 → ℝ)
    (hκ : ∀ x ∈ Ω, (κ x).adjoint = κ x) (hD : ∀ x ∈ Ω, (D x).adjoint = D x)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    gnsFourBracket Ω η ζ κ D T F K G N ψ = gnsFourBracket Ω η ζ κ D T G N F K ψ := by
  rw [gnsFourBracket_def, gnsFourBracket_def, gnsFourBracketFromDerivs_def,
    gnsFourBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  simp only [gnsFourBracketDensity_def, frobeniusInner_viscousStress_comm,
    inner_clm_comm_of_adjoint_eq (hκ x hx), inner_clm_comm_of_adjoint_eq (hD x hx)]

theorem gnsFourBracket_first_law (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (H S : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    gnsFourBracket Ω η ζ κ D T H H S H ψ = 0 := by
  linarith [gnsFourBracket_antisymm_first Ω η ζ κ D T H H S H ψ]

/-- Second Law for `gnsFourBracket`: `0 ≤ (S, H; S, H)` when `0 < T`, `0 ≤ η, ζ`, and `κ, D`
are symmetric positive semidefinite on `Ω`. -/
theorem gnsFourBracket_second_law_nonneg {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {T : Space3 → ℝ}
    (hT : ∀ x ∈ Ω, 0 < T x) (hη : ∀ x ∈ Ω, 0 ≤ η x) (hζ : ∀ x ∈ Ω, 0 ≤ ζ x)
    (hκ_psd : ∀ x ∈ Ω, ∀ u, 0 ≤ ⟪u, κ x u⟫) (hD_psd : ∀ x ∈ Ω, ∀ u, 0 ≤ ⟪u, D x u⟫)
    (S H : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    0 ≤ gnsFourBracket Ω η ζ κ D T S H S H ψ := by
  rw [gnsFourBracket_def, gnsFourBracketFromDerivs_def]
  refine setIntegral_nonneg hΩ fun x hx ↦ ?_
  rw [gnsFourBracketDensity_def]
  exact mul_nonneg (one_div_nonneg.mpr (hT x hx).le)
    (add_nonneg (add_nonneg (frobeniusInner_viscousStress_nonneg (hη x hx) (hζ x hx) _)
      (mul_nonneg (one_div_nonneg.mpr (hT x hx).le) (hκ_psd x hx _))) (hD_psd x hx _))

/-- GNS 2-bracket evaluated on variational derivatives `ξF, ξG` with `H_m = v, H_{c̃} = μ,
H_σ = T`. -/
def gnsTwoBracketFromDerivs (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (ξF ξG : PhaseSpace) : ℝ :=
  gnsFourBracketFromDerivs Ω η ζ κ D T ξF (v, 0, μ, T) ξG (v, 0, μ, T)

theorem gnsTwoBracketFromDerivs_def (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (ξF ξG : PhaseSpace) :
    gnsTwoBracketFromDerivs Ω η ζ κ D T v μ ξF ξG =
      gnsFourBracketFromDerivs Ω η ζ κ D T ξF (v, 0, μ, T) ξG (v, 0, μ, T) := by rfl

/-- GNS metriplectic 2-bracket `(F, G)_H = (F, H; G, H)` with `H_m = v, H_{c̃} = μ, H_σ = T`. -/
def gnsTwoBracket (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (F G : PhaseSpace → ℝ) (ψ : PhaseSpace) : ℝ :=
  gnsTwoBracketFromDerivs Ω η ζ κ D T v μ
    (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ)

theorem gnsTwoBracket_def (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (F G : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    gnsTwoBracket Ω η ζ κ D T v μ F G ψ =
      gnsTwoBracketFromDerivs Ω η ζ κ D T v μ
        (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ) := by rfl

theorem gnsTwoBracket_eq_fourBracket {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (v : Space3 → Space3) (μ : Space3 → ℝ) {H : PhaseSpace → ℝ} {ρH : Space3 → ℝ}
    {ψ : PhaseSpace} (hH : HasVariationalDerivOn Ω H ψ (v, ρH, μ, T))
    (F G : PhaseSpace → ℝ) :
    gnsTwoBracket Ω η ζ κ D T v μ F G ψ = gnsFourBracket Ω η ζ κ D T F H G H ψ := by
  rw [gnsTwoBracket_def, gnsTwoBracketFromDerivs_def, gnsFourBracket_def,
    gnsFourBracketFromDerivs_def, gnsFourBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have hev := hH.eventuallyEq_of_mem hΩ hx
  have hσ := (hH.variationalDeriv_eq_on hΩ x hx).2.2.2
  simp only [gnsFourBracketDensity_def, hσ, hev.1.fderiv_eq,
    gradient_congr_eventuallyEq hev.2.2.1, gradient_congr_eventuallyEq hev.2.2.2]

theorem gnsTwoBracket_symm {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    (η ζ : Space3 → ℝ) {κ D : Space3 → Space3 →L[ℝ] Space3} (T : Space3 → ℝ)
    (v : Space3 → Space3) (μ : Space3 → ℝ)
    (hκ : ∀ x ∈ Ω, (κ x).adjoint = κ x) (hD : ∀ x ∈ Ω, (D x).adjoint = D x)
    (F G : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    gnsTwoBracket Ω η ζ κ D T v μ F G ψ = gnsTwoBracket Ω η ζ κ D T v μ G F ψ := by
  rw [gnsTwoBracket_def, gnsTwoBracket_def, gnsTwoBracketFromDerivs_def,
    gnsTwoBracketFromDerivs_def, gnsFourBracketFromDerivs_def, gnsFourBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  simp only [gnsFourBracketDensity_def, frobeniusInner_viscousStress_comm,
    inner_clm_comm_of_adjoint_eq (hκ x hx), inner_clm_comm_of_adjoint_eq (hD x hx)]

theorem gnsTwoBracket_hamiltonian_right {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (v : Space3 → Space3) (μ : Space3 → ℝ) {H : PhaseSpace → ℝ} {ρH : Space3 → ℝ}
    {ψ : PhaseSpace} (hH : HasVariationalDerivOn Ω H ψ (v, ρH, μ, T))
    (F : PhaseSpace → ℝ) :
    gnsTwoBracket Ω η ζ κ D T v μ F H ψ = 0 := by
  rw [gnsTwoBracket_eq_fourBracket hΩ η ζ κ D T v μ hH]
  linarith [gnsFourBracket_antisymm_second Ω η ζ κ D T F H H H ψ]

theorem gnsTwoBracket_self_nonneg {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {T : Space3 → ℝ}
    (v : Space3 → Space3) (μ : Space3 → ℝ)
    (hT : ∀ x ∈ Ω, 0 < T x) (hη : ∀ x ∈ Ω, 0 ≤ η x) (hζ : ∀ x ∈ Ω, 0 ≤ ζ x)
    (hκ_psd : ∀ x ∈ Ω, ∀ u, 0 ≤ ⟪u, κ x u⟫) (hD_psd : ∀ x ∈ Ω, ∀ u, 0 ≤ ⟪u, D x u⟫)
    (F : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    0 ≤ gnsTwoBracket Ω η ζ κ D T v μ F F ψ := by
  rw [gnsTwoBracket_def, gnsTwoBracketFromDerivs_def, gnsFourBracketFromDerivs_def]
  refine setIntegral_nonneg hΩ fun x hx ↦ ?_
  rw [gnsFourBracketDensity_def]
  exact mul_nonneg (one_div_nonneg.mpr (hT x hx).le)
    (add_nonneg (add_nonneg (frobeniusInner_viscousStress_nonneg (hη x hx) (hζ x hx) _)
      (mul_nonneg (one_div_nonneg.mpr (hT x hx).le) (hκ_psd x hx _))) (hD_psd x hx _))

/-! ### 3. Energy-Representation `ξ`-Coordinates, Onsager Tensor, and Chain-Rule Closure -/

/-- Extensive energy-representation fluid phase space `(m, ρ, c̃, e)` (`\eqref{psim1}`). -/
abbrev XiCoords : Type := PhaseSpace

/-- Energy-representation metriplectic 2-bracket `(F, G)_H = ∫_Ω ∇F_ξ · L · ∇G_ξ`
(`\eqref{2bktxi}`). -/
def xiTwoBracket (Ω : Set Space3) (L : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F G : XiCoords → ℝ) (ψ : XiCoords) : ℝ :=
  ∫ x in Ω, L x (phaseGrad6 (variationalDeriv Ω F ψ) x) (phaseGrad6 (variationalDeriv Ω G ψ) x)

theorem xiTwoBracket_def (Ω : Set Space3)
    (L : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    (F G : XiCoords → ℝ) (ψ : XiCoords) :
    xiTwoBracket Ω L F G ψ =
      ∫ x in Ω, L x (phaseGrad6 (variationalDeriv Ω F ψ) x)
        (phaseGrad6 (variationalDeriv Ω G ψ) x) := by rfl

/-- Reduction of `fluidKNTwoBracket` (`\eqref{chns4}`) to `xiTwoBracket` (`\eqref{2bktxi}`) when
`H = ∫_Ω e` (`δH/δξ = (0, 0, 0, 1)`) and `A^{66} = 1`. -/
theorem fluidKNTwoBracket_eq_xiTwoBracket {Ω : Set Space3} (hΩ : IsOpen Ω)
    (L : Space3 → LinearMap.BilinForm ℝ (Fin 6 → Space3))
    {H : XiCoords → ℝ} {ψ : XiCoords}
    (hH : HasVariationalDerivOn Ω H ψ (0, 0, 0, 1)) (F G : XiCoords → ℝ) :
    fluidKNTwoBracket Ω (fun _ ↦ gnsEntropyMetricForm) L F G H ψ =
      xiTwoBracket Ω L F G ψ := by
  rw [fluidKNTwoBracket_def, xiTwoBracket_def]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have hev := hH.eventuallyEq_of_mem hΩ hx
  have h5 : (variationalDeriv Ω H ψ).2.2.2 x = 1 := (hH.variationalDeriv_eq_on hΩ x hx).2.2.2
  have h00 : ∇ (fun y ↦ (variationalDeriv Ω H ψ).1 y 0) x = 0 := by
    have h0 : (fun y ↦ (variationalDeriv Ω H ψ).1 y 0) =ᶠ[𝓝 x] 0 :=
      hev.1.mono fun y hy ↦ by simp [hy]
    rw [gradient_congr_eventuallyEq h0]; exact gradient_const x
  have h01 : ∇ (fun y ↦ (variationalDeriv Ω H ψ).1 y 1) x = 0 := by
    have h0 : (fun y ↦ (variationalDeriv Ω H ψ).1 y 1) =ᶠ[𝓝 x] 0 :=
      hev.1.mono fun y hy ↦ by simp [hy]
    rw [gradient_congr_eventuallyEq h0]; exact gradient_const x
  have h02 : ∇ (fun y ↦ (variationalDeriv Ω H ψ).1 y 2) x = 0 := by
    have h0 : (fun y ↦ (variationalDeriv Ω H ψ).1 y 2) =ᶠ[𝓝 x] 0 :=
      hev.1.mono fun y hy ↦ by simp [hy]
    rw [gradient_congr_eventuallyEq h0]; exact gradient_const x
  have h03 : ∇ (variationalDeriv Ω H ψ).2.1 x = 0 := by
    rw [gradient_congr_eventuallyEq hev.2.1]; exact gradient_const x
  have h04 : ∇ (variationalDeriv Ω H ψ).2.2.1 x = 0 := by
    rw [gradient_congr_eventuallyEq hev.2.2.1]; exact gradient_const x
  have h05 : ∇ (variationalDeriv Ω H ψ).2.2.2 x = 0 := by
    rw [gradient_congr_eventuallyEq hev.2.2.2]
    change ∇ (fun _ : Space3 ↦ (1 : ℝ)) x = 0
    exact gradient_const x
  have hg0 : phaseGrad6 (variationalDeriv Ω H ψ) x = 0 := by
    ext i v
    fin_cases i <;> simp [h00, h01, h02, h03, h04, h05]
  simp [gnsEntropyMetricForm_apply, h5, hg0]

/-- Variational derivative of entropy `S` in `ξ`-coordinates: `(-v/T, 0, -μ/T, 1/T)`. -/
def xiEntropyDeriv (v : Space3 → Space3) (μ T : Space3 → ℝ) : XiCoords :=
  (fun x ↦ -(1 / T x) • v x, 0, fun x ↦ -μ x / T x, fun x ↦ 1 / T x)

theorem xiEntropyDeriv_def (v : Space3 → Space3) (μ T : Space3 → ℝ) :
    xiEntropyDeriv v μ T =
      (fun x ↦ -(1 / T x) • v x, 0, fun x ↦ -μ x / T x, fun x ↦ 1 / T x) := by rfl

/-- Variational derivative of Hamiltonian `H = ∫_Ω e` in `ξ`-coordinates: `(0, 0, 0, 1)`. -/
def xiHamiltonianDeriv : XiCoords := (0, 0, 0, 1)

theorem xiHamiltonianDeriv_def : xiHamiltonianDeriv = ((0, 0, 0, 1) : XiCoords) := by rfl

/-- Onsager block `L_{mm} = T Λ` (`\eqref{tensorL2}`). -/
def onsagerLmm (η ζ T : Space3 → ℝ) (x : Space3) (A : Space3 →L[ℝ] Space3) :
    Space3 →L[ℝ] Space3 := T x • viscousStress (η x) (ζ x) A

/-- Onsager block `L_{me} = T Λ · v` (`\eqref{tensorL2}`). -/
def onsagerLme (η ζ T : Space3 → ℝ) (v : Space3 → Space3) (x : Space3) (u : Space3) :
    Space3 →L[ℝ] Space3 := T x • viscousStress (η x) (ζ x) (outerProd u (v x))

/-- Onsager block `L_{em} = T Λ · v` acting on rank-2 tensors (`\eqref{tensorL2}`). -/
def onsagerLem (η ζ T : Space3 → ℝ) (v : Space3 → Space3) (x : Space3)
    (A : Space3 →L[ℝ] Space3) : Space3 := T x • (viscousStress (η x) (ζ x) A) (v x)

/-- Onsager block `L_{ee} = T² κ + T v · Λ · v + T μ² D` (`\eqref{tensorL2}`). -/
def onsagerLee (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) (u : Space3) :
    Space3 :=
  (T x ^ 2) • κ x u + T x • (viscousStress (η x) (ζ x) (outerProd u (v x))) (v x) +
    (T x * μ x ^ 2) • D x u

/-- Onsager block `L_{e c̃} = T μ D` (`\eqref{tensorL2}`). -/
def onsagerLec (D : Space3 → Space3 →L[ℝ] Space3) (T μ : Space3 → ℝ) (x : Space3)
    (w : Space3) : Space3 := (T x * μ x) • D x w

/-- Onsager block `L_{c̃ e} = T μ D` (`\eqref{tensorL2}`). -/
def onsagerLce (D : Space3 → Space3 →L[ℝ] Space3) (T μ : Space3 → ℝ) (x : Space3)
    (u : Space3) : Space3 := (T x * μ x) • D x u

/-- Onsager block `L_{c̃ c̃} = T D` (`\eqref{tensorL2}`). -/
def onsagerLcc (D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (x : Space3)
    (w : Space3) : Space3 := T x • D x w

private theorem onsagerLmm_add (η ζ T : Space3 → ℝ) (x : Space3)
    (A₁ A₂ : Space3 →L[ℝ] Space3) :
    onsagerLmm η ζ T x (A₁ + A₂) = onsagerLmm η ζ T x A₁ + onsagerLmm η ζ T x A₂ := by
  rw [onsagerLmm, viscousStress_add, smul_add]; rfl

private theorem onsagerLmm_smul (η ζ T : Space3 → ℝ) (x : Space3) (c : ℝ)
    (A : Space3 →L[ℝ] Space3) :
    onsagerLmm η ζ T x (c • A) = c • onsagerLmm η ζ T x A := by
  rw [onsagerLmm, viscousStress_smul, smul_comm]; rfl

private theorem onsagerLme_add (η ζ T : Space3 → ℝ) (v : Space3 → Space3) (x : Space3)
    (u₁ u₂ : Space3) :
    onsagerLme η ζ T v x (u₁ + u₂) = onsagerLme η ζ T v x u₁ + onsagerLme η ζ T v x u₂ := by
  rw [onsagerLme, outerProd_add_left, viscousStress_add, smul_add]; rfl

private theorem onsagerLme_smul (η ζ T : Space3 → ℝ) (v : Space3 → Space3) (x : Space3) (c : ℝ)
    (u : Space3) : onsagerLme η ζ T v x (c • u) = c • onsagerLme η ζ T v x u := by
  rw [onsagerLme, outerProd_smul_left, viscousStress_smul, smul_comm]; rfl

private theorem onsagerLem_add (η ζ T : Space3 → ℝ) (v : Space3 → Space3) (x : Space3)
    (A₁ A₂ : Space3 →L[ℝ] Space3) :
    onsagerLem η ζ T v x (A₁ + A₂) = onsagerLem η ζ T v x A₁ + onsagerLem η ζ T v x A₂ := by
  rw [onsagerLem, viscousStress_add, add_apply, smul_add]; rfl

private theorem onsagerLem_smul (η ζ T : Space3 → ℝ) (v : Space3 → Space3) (x : Space3) (c : ℝ)
    (A : Space3 →L[ℝ] Space3) :
    onsagerLem η ζ T v x (c • A) = c • onsagerLem η ζ T v x A := by
  rw [onsagerLem, viscousStress_smul, smul_apply, smul_comm]; rfl

private theorem onsagerLee_add (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) (u₁ u₂ : Space3) :
    onsagerLee η ζ κ D T v μ x (u₁ + u₂) =
      onsagerLee η ζ κ D T v μ x u₁ + onsagerLee η ζ κ D T v μ x u₂ := by
  simp only [onsagerLee, map_add, outerProd_add_left, viscousStress_add, add_apply, smul_add]
  abel

private theorem onsagerLee_smul (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) (c : ℝ)
    (u : Space3) :
    onsagerLee η ζ κ D T v μ x (c • u) = c • onsagerLee η ζ κ D T v μ x u := by
  simp only [onsagerLee, map_smul, outerProd_smul_left, viscousStress_smul, smul_apply, smul_add]
  rw [smul_comm (T x ^ 2) c, smul_comm (T x) c, smul_comm (T x * μ x ^ 2) c]

private theorem onsagerLec_add (D : Space3 → Space3 →L[ℝ] Space3) (T μ : Space3 → ℝ) (x : Space3)
    (w₁ w₂ : Space3) :
    onsagerLec D T μ x (w₁ + w₂) = onsagerLec D T μ x w₁ + onsagerLec D T μ x w₂ := by
  rw [onsagerLec, map_add, smul_add]; rfl

private theorem onsagerLec_smul (D : Space3 → Space3 →L[ℝ] Space3) (T μ : Space3 → ℝ) (x : Space3)
    (c : ℝ) (w : Space3) : onsagerLec D T μ x (c • w) = c • onsagerLec D T μ x w := by
  rw [onsagerLec, map_smul, smul_comm]; rfl

private theorem onsagerLce_add (D : Space3 → Space3 →L[ℝ] Space3) (T μ : Space3 → ℝ) (x : Space3)
    (u₁ u₂ : Space3) :
    onsagerLce D T μ x (u₁ + u₂) = onsagerLce D T μ x u₁ + onsagerLce D T μ x u₂ := by
  rw [onsagerLce, map_add, smul_add]; rfl

private theorem onsagerLce_smul (D : Space3 → Space3 →L[ℝ] Space3) (T μ : Space3 → ℝ) (x : Space3)
    (c : ℝ) (u : Space3) : onsagerLce D T μ x (c • u) = c • onsagerLce D T μ x u := by
  rw [onsagerLce, map_smul, smul_comm]; rfl

private theorem onsagerLcc_add (D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (x : Space3)
    (w₁ w₂ : Space3) :
    onsagerLcc D T x (w₁ + w₂) = onsagerLcc D T x w₁ + onsagerLcc D T x w₂ := by
  rw [onsagerLcc, map_add, smul_add]; rfl

private theorem onsagerLcc_smul (D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (x : Space3)
    (c : ℝ) (w : Space3) : onsagerLcc D T x (c • w) = c • onsagerLcc D T x w := by
  rw [onsagerLcc, map_smul, smul_comm]; rfl

/-- Full Onsager bilinear tensor `L` (`\eqref{tensorL2}`) on `Fin 6 → Space3`. -/
def onsagerBilinForm (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) :
    LinearMap.BilinForm ℝ (Fin 6 → Space3) :=
  LinearMap.mk₂ ℝ
    (fun u w ↦
      ⟪u 5, onsagerLee η ζ κ D T v μ x (w 5)⟫ +
        frobeniusInner (tensorFromGrad3 u) (onsagerLmm η ζ T x (tensorFromGrad3 w)) +
        ⟪u 4, onsagerLcc D T x (w 4)⟫ +
        ⟪u 5, onsagerLem η ζ T v x (tensorFromGrad3 w)⟫ +
        frobeniusInner (tensorFromGrad3 u) (onsagerLme η ζ T v x (w 5)) +
        ⟪u 5, onsagerLec D T μ x (w 4)⟫ +
        ⟪w 5, onsagerLce D T μ x (u 4)⟫)
    (fun _ _ _ ↦ by
      simp only [Pi.add_apply, tensorFromGrad3_add, frobeniusInner_add_left, inner_add_left,
        onsagerLce_add, inner_add_right]
      abel)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, tensorFromGrad3_smul, frobeniusInner_smul_left,
        real_inner_smul_left, onsagerLce_smul, real_inner_smul_right, smul_eq_mul]
      ring)
    (fun _ _ _ ↦ by
      simp only [Pi.add_apply, tensorFromGrad3_add, onsagerLee_add, onsagerLmm_add,
        onsagerLcc_add, onsagerLem_add, onsagerLme_add, onsagerLec_add,
        frobeniusInner_add_right, inner_add_right, inner_add_left]
      abel)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, tensorFromGrad3_smul, onsagerLee_smul, onsagerLmm_smul,
        onsagerLcc_smul, onsagerLem_smul, onsagerLme_smul, onsagerLec_smul,
        frobeniusInner_smul_right, real_inner_smul_right, real_inner_smul_left, smul_eq_mul]
      ring)

@[simp, grind =]
theorem onsagerBilinForm_apply (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3)
    (u w : Fin 6 → Space3) :
    onsagerBilinForm η ζ κ D T v μ x u w =
      ⟪u 5, onsagerLee η ζ κ D T v μ x (w 5)⟫ +
        frobeniusInner (tensorFromGrad3 u) (onsagerLmm η ζ T x (tensorFromGrad3 w)) +
        ⟪u 4, onsagerLcc D T x (w 4)⟫ +
        ⟪u 5, onsagerLem η ζ T v x (tensorFromGrad3 w)⟫ +
        frobeniusInner (tensorFromGrad3 u) (onsagerLme η ζ T v x (w 5)) +
        ⟪u 5, onsagerLec D T μ x (w 4)⟫ +
        ⟪w 5, onsagerLce D T μ x (u 4)⟫ := by rfl

/-- Momentum flux-affinity combination (`\eqref{L1}`). -/
def onsagerFluxM (η ζ T : Space3 → ℝ) (v : Space3 → Space3) (x : Space3) :
    Space3 →L[ℝ] Space3 :=
  onsagerLme η ζ T v x (∇ (fun y ↦ 1 / T y) x) +
    onsagerLmm η ζ T x (fderiv ℝ (fun y ↦ -(1 / T y) • v y) x)

theorem onsagerFluxM_def (η ζ T : Space3 → ℝ) (v : Space3 → Space3) (x : Space3) :
    onsagerFluxM η ζ T v x =
      onsagerLme η ζ T v x (∇ (fun y ↦ 1 / T y) x) +
        onsagerLmm η ζ T x (fderiv ℝ (fun y ↦ -(1 / T y) • v y) x) := by rfl

private theorem fderiv_neg_inv_smul_add_outerProd {T : Space3 → ℝ} {v : Space3 → Space3}
    {x : Space3} (hT : DifferentiableAt ℝ T x) (hv : DifferentiableAt ℝ v x) (hT0 : T x ≠ 0) :
    fderiv ℝ (fun y ↦ -(1 / T y) • v y) x + outerProd (∇ (fun y ↦ 1 / T y) x) (v x) =
      -(1 / T x) • fderiv ℝ v x := by
  have hinv : DifferentiableAt ℝ (fun y ↦ 1 / T y) x := by
    simpa only [one_div] using hT.fun_inv hT0
  have hfn : (fun y ↦ -(1 / T y) • v y) = fun y ↦ (-(1 / T y)) • v y := by
    ext y; simp [neg_smul]
  rw [hfn, fderiv_smul_vec hinv.fun_neg hv]
  change (-(1 / T x)) • fderiv ℝ v x + outerProd (∇ (fun y ↦ -(1 / T y)) x) (v x) +
      outerProd (∇ (fun y ↦ 1 / T y) x) (v x) = -(1 / T x) • fderiv ℝ v x
  rw [gradient_neg hinv]
  have hop : outerProd (-∇ (fun y ↦ 1 / T y) x) (v x) =
      -outerProd (∇ (fun y ↦ 1 / T y) x) (v x) := by
    ext h; simp [outerProd_apply, inner_neg_left]
  rw [hop, neg_smul]; abel

/-- Exact Onsager flux-affinity identity `\eqref{L1}`:
`L_{me} · ∇(1/T) + L_{mm} : ∇(-v/T) = -Λ : ∇v`. -/
theorem onsagerFluxM_eq (η ζ : Space3 → ℝ) {T : Space3 → ℝ} {v : Space3 → Space3} {x : Space3}
    (hT : DifferentiableAt ℝ T x) (hv : DifferentiableAt ℝ v x) (hT0 : T x ≠ 0) :
    onsagerFluxM η ζ T v x = -viscousStress (η x) (ζ x) (fderiv ℝ v x) := by
  rw [onsagerFluxM_def, onsagerLme, onsagerLmm, ← smul_add, ← viscousStress_add, add_comm,
    fderiv_neg_inv_smul_add_outerProd hT hv hT0, viscousStress_smul, smul_smul,
    mul_neg, mul_one_div_cancel hT0, neg_one_smul]

/-- Energy flux-affinity combination (`\eqref{L2}`). -/
def onsagerFluxE (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) : Space3 :=
  onsagerLee η ζ κ D T v μ x (∇ (fun y ↦ 1 / T y) x) +
    onsagerLem η ζ T v x (fderiv ℝ (fun y ↦ -(1 / T y) • v y) x) +
    onsagerLec D T μ x (∇ (fun y ↦ -μ y / T y) x)

theorem onsagerFluxE_def (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3) :
    onsagerFluxE η ζ κ D T v μ x =
      onsagerLee η ζ κ D T v μ x (∇ (fun y ↦ 1 / T y) x) +
        onsagerLem η ζ T v x (fderiv ℝ (fun y ↦ -(1 / T y) • v y) x) +
        onsagerLec D T μ x (∇ (fun y ↦ -μ y / T y) x) := by rfl

private theorem gradient_neg_div_add_smul_inv {μ T : Space3 → ℝ} {x : Space3}
    (hμ : DifferentiableAt ℝ μ x) (hT : DifferentiableAt ℝ T x) (hT0 : T x ≠ 0) :
    ∇ (fun y ↦ -μ y / T y) x + μ x • ∇ (fun y ↦ 1 / T y) x = -(1 / T x) • ∇ μ x := by
  rw [gradient_div hμ.fun_neg hT hT0, gradient_neg hμ, gradient_inv hT hT0]
  simp only [smul_neg, neg_smul, smul_sub, smul_smul]
  have h1 : (1 / T x ^ 2) * μ x - μ x * (1 / T x ^ 2) = 0 := by ring
  have h2 : (1 / T x ^ 2) * T x = 1 / T x := by field_simp [hT0]
  rw [sub_eq_add_neg, neg_neg, add_assoc, ← sub_eq_add_neg, ← sub_smul, h1, zero_smul,
    add_zero, h2]

/-- Exact Onsager flux-affinity identity `\eqref{L2}`:
`L_{ee} · ∇(1/T) + L_{em} : ∇(-v/T) + L_{ec} · ∇(-μ/T) = -(Λ : ∇v)ᵀ v - κ ∇T - μ D ∇μ`. -/
theorem onsagerFluxE_eq (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ} {x : Space3}
    (hT : DifferentiableAt ℝ T x) (hv : DifferentiableAt ℝ v x) (hμ : DifferentiableAt ℝ μ x)
    (hT0 : T x ≠ 0) :
    onsagerFluxE η ζ κ D T v μ x =
      -((viscousStress (η x) (ζ x) (fderiv ℝ v x)).adjoint (v x)) -
        κ x (∇ T x) - μ x • D x (∇ μ x) := by
  have hL1 := congr_arg (fun L : Space3 →L[ℝ] Space3 ↦ L (v x)) (onsagerFluxM_eq η ζ hT hv hT0)
  rw [onsagerFluxM_def, add_apply, neg_apply] at hL1
  have hD : (T x * μ x ^ 2) • D x (∇ (fun y ↦ 1 / T y) x) +
      (T x * μ x) • D x (∇ (fun y ↦ -μ y / T y) x) = -μ x • D x (∇ μ x) := by
    have hs : (T x * μ x ^ 2) • D x (∇ (fun y ↦ 1 / T y) x) =
        (T x * μ x) • D x (μ x • ∇ (fun y ↦ 1 / T y) x) := by
      rw [map_smul, smul_smul]; ring_nf
    rw [hs, ← smul_add, ← map_add, add_comm (μ x • _),
      gradient_neg_div_add_smul_inv hμ hT hT0, map_smul, smul_smul]
    have hmul : T x * μ x * -(1 / T x) = -μ x := by field_simp [hT0]
    rw [hmul, neg_smul]
  have hκ : (T x ^ 2) • κ x (∇ (fun y ↦ 1 / T y) x) = -κ x (∇ T x) := by
    rw [gradient_inv hT hT0, map_smul, smul_smul]
    have hmul : T x ^ 2 * -(1 / T x ^ 2) = -1 := by field_simp [hT0]
    rw [hmul, neg_one_smul]
  rw [onsagerFluxE_def, onsagerLee, onsagerLem, onsagerLec, adjoint_viscousStress]
  change (T x ^ 2 • κ x (∇ (fun y ↦ 1 / T y) x) +
      onsagerLme η ζ T v x (∇ (fun y ↦ 1 / T y) x) (v x) +
      (T x * μ x ^ 2) • D x (∇ (fun y ↦ 1 / T y) x)) +
      onsagerLmm η ζ T x (fderiv ℝ (fun y ↦ -(1 / T y) • v y) x) (v x) +
      (T x * μ x) • D x (∇ (fun y ↦ -μ y / T y) x) = _
  calc _ = (onsagerLme η ζ T v x (∇ (fun y ↦ 1 / T y) x) (v x) +
          onsagerLmm η ζ T x (fderiv ℝ (fun y ↦ -(1 / T y) • v y) x) (v x)) +
          T x ^ 2 • κ x (∇ (fun y ↦ 1 / T y) x) +
          ((T x * μ x ^ 2) • D x (∇ (fun y ↦ 1 / T y) x) +
            (T x * μ x) • D x (∇ (fun y ↦ -μ y / T y) x)) := by abel
    _ = _ := by rw [hL1, hκ, hD]; module

/-- Concentration flux-affinity combination (`\eqref{L3}`). -/
def onsagerFluxC (D : Space3 → Space3 →L[ℝ] Space3) (T μ : Space3 → ℝ) (x : Space3) :
    Space3 :=
  onsagerLce D T μ x (∇ (fun y ↦ 1 / T y) x) +
    onsagerLcc D T x (∇ (fun y ↦ -μ y / T y) x)

theorem onsagerFluxC_def (D : Space3 → Space3 →L[ℝ] Space3) (T μ : Space3 → ℝ) (x : Space3) :
    onsagerFluxC D T μ x =
      onsagerLce D T μ x (∇ (fun y ↦ 1 / T y) x) +
        onsagerLcc D T x (∇ (fun y ↦ -μ y / T y) x) := by rfl

/-- Exact Onsager flux-affinity identity `\eqref{L3}`:
`L_{c̃ e} · ∇(1/T) + L_{c̃ c̃} · ∇(-μ/T) = -D · ∇μ`. -/
theorem onsagerFluxC_eq (D : Space3 → Space3 →L[ℝ] Space3)
    {T μ : Space3 → ℝ} {x : Space3} (hT : DifferentiableAt ℝ T x)
    (hμ : DifferentiableAt ℝ μ x) (hT0 : T x ≠ 0) :
    onsagerFluxC D T μ x = -D x (∇ μ x) := by
  rw [onsagerFluxC_def, onsagerLce, onsagerLcc]
  have hs : (T x * μ x) • D x (∇ (fun y ↦ 1 / T y) x) =
      T x • D x (μ x • ∇ (fun y ↦ 1 / T y) x) := by rw [map_smul, smul_smul, mul_comm]
  rw [hs, ← smul_add, ← map_add, add_comm (μ x • _),
    gradient_neg_div_add_smul_inv hμ hT hT0, map_smul, smul_smul, mul_neg,
    mul_one_div_cancel hT0, neg_one_smul]

/-- Pointwise density of the `ξ`-coordinate GNS dissipative 2-bracket (`\eqref{Dissbracket}`). -/
def gnsXiTwoBracketDensity (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3)
    (ξF ξG : XiCoords) : ℝ :=
  T x *
    (⟪∇ ξF.2.2.2 x,
        (T x • κ x (∇ ξG.2.2.2 x)) +
          (viscousStress (η x) (ζ x) (outerProd (∇ ξG.2.2.2 x) (v x))) (v x) +
          (μ x ^ 2) • D x (∇ ξG.2.2.2 x)⟫ +
      frobeniusInner (fderiv ℝ ξF.1 x) (viscousStress (η x) (ζ x) (fderiv ℝ ξG.1 x)) +
      ⟪∇ ξF.2.2.1 x, D x (∇ ξG.2.2.1 x)⟫ +
      ⟪∇ ξF.2.2.2 x, (viscousStress (η x) (ζ x) (fderiv ℝ ξG.1 x)) (v x)⟫ +
      ⟪∇ ξG.2.2.2 x, (viscousStress (η x) (ζ x) (fderiv ℝ ξF.1 x)) (v x)⟫ +
      μ x * ⟪∇ ξF.2.2.2 x, D x (∇ ξG.2.2.1 x)⟫ +
      μ x * ⟪∇ ξG.2.2.2 x, D x (∇ ξF.2.2.1 x)⟫)

theorem gnsXiTwoBracketDensity_def (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ) (x : Space3)
    (ξF ξG : XiCoords) :
    gnsXiTwoBracketDensity η ζ κ D T v μ x ξF ξG =
      T x *
        (⟪∇ ξF.2.2.2 x,
            (T x • κ x (∇ ξG.2.2.2 x)) +
              (viscousStress (η x) (ζ x) (outerProd (∇ ξG.2.2.2 x) (v x))) (v x) +
              (μ x ^ 2) • D x (∇ ξG.2.2.2 x)⟫ +
          frobeniusInner (fderiv ℝ ξF.1 x) (viscousStress (η x) (ζ x) (fderiv ℝ ξG.1 x)) +
          ⟪∇ ξF.2.2.1 x, D x (∇ ξG.2.2.1 x)⟫ +
          ⟪∇ ξF.2.2.2 x, (viscousStress (η x) (ζ x) (fderiv ℝ ξG.1 x)) (v x)⟫ +
          ⟪∇ ξG.2.2.2 x, (viscousStress (η x) (ζ x) (fderiv ℝ ξF.1 x)) (v x)⟫ +
          μ x * ⟪∇ ξF.2.2.2 x, D x (∇ ξG.2.2.1 x)⟫ +
          μ x * ⟪∇ ξG.2.2.2 x, D x (∇ ξF.2.2.1 x)⟫) := by rfl

/-- Energy-coordinate GNS 2-bracket evaluated on variational derivatives. -/
def gnsXiTwoBracketFromDerivs (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (ξF ξG : XiCoords) : ℝ :=
  ∫ x in Ω, gnsXiTwoBracketDensity η ζ κ D T v μ x ξF ξG

theorem gnsXiTwoBracketFromDerivs_def (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (ξF ξG : XiCoords) :
    gnsXiTwoBracketFromDerivs Ω η ζ κ D T v μ ξF ξG =
      ∫ x in Ω, gnsXiTwoBracketDensity η ζ κ D T v μ x ξF ξG := by rfl

/-- Energy-coordinate GNS metriplectic 2-bracket `(F, G)_H` (`\eqref{Dissbracket}`). -/
def gnsXiTwoBracket (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (F G : XiCoords → ℝ) (ψ : XiCoords) : ℝ :=
  gnsXiTwoBracketFromDerivs Ω η ζ κ D T v μ
    (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ)

theorem gnsXiTwoBracket_def (Ω : Set Space3) (η ζ : Space3 → ℝ)
    (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ) (v : Space3 → Space3)
    (μ : Space3 → ℝ) (F G : XiCoords → ℝ) (ψ : XiCoords) :
    gnsXiTwoBracket Ω η ζ κ D T v μ F G ψ =
      gnsXiTwoBracketFromDerivs Ω η ζ κ D T v μ
        (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ) := by rfl

/-- Identification of `xiTwoBracket Ω (onsagerBilinForm ...)` (`\eqref{2bktxi}`, `\eqref{tensorL2}`)
with `gnsXiTwoBracket` (`\eqref{Dissbracket}`). -/
theorem gnsXiTwoBracket_eq_xiTwoBracket {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (v : Space3 → Space3) (μ : Space3 → ℝ) {F G : XiCoords → ℝ} {ψ : XiCoords}
    (hF : ∀ x ∈ Ω, DifferentiableAt ℝ (variationalDeriv Ω F ψ).1 x)
    (hG : ∀ x ∈ Ω, DifferentiableAt ℝ (variationalDeriv Ω G ψ).1 x) :
    xiTwoBracket Ω (onsagerBilinForm η ζ κ D T v μ) F G ψ =
      gnsXiTwoBracket Ω η ζ κ D T v μ F G ψ := by
  rw [xiTwoBracket_def, gnsXiTwoBracket_def, gnsXiTwoBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  simp only [onsagerBilinForm_apply, onsagerLee, onsagerLmm, onsagerLcc, onsagerLem, onsagerLme,
    onsagerLec, onsagerLce, tensorFromGrad3_phaseGrad6 (hF x hx),
    tensorFromGrad3_phaseGrad6 (hG x hx), phaseGrad6_four, phaseGrad6_five,
    frobeniusInner_smul_right, inner_add_right, real_inner_smul_right, gnsXiTwoBracketDensity_def]
  have hcross : frobeniusInner (fderiv ℝ (variationalDeriv Ω F ψ).1 x)
      (viscousStress (η x) (ζ x) (outerProd (∇ (variationalDeriv Ω G ψ).2.2.2 x) (v x))) =
      ⟪∇ (variationalDeriv Ω G ψ).2.2.2 x,
        (viscousStress (η x) (ζ x) (fderiv ℝ (variationalDeriv Ω F ψ).1 x)) (v x)⟫ := by
    rw [frobeniusInner_viscousStress_comm, frobeniusInner_outerProd_left, adjoint_viscousStress]
  rw [hcross]; ring

/-- Quadratic factorization of `gnsXiTwoBracketDensity` for symmetric `D x`. -/
theorem gnsXiTwoBracketDensity_eq_factored
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    (T : Space3 → ℝ) (v : Space3 → Space3) (μ : Space3 → ℝ)
    {x : Space3} (hD : (D x).adjoint = D x) (ξF ξG : XiCoords) :
    gnsXiTwoBracketDensity η ζ κ D T v μ x ξF ξG =
      T x *
        (frobeniusInner (fderiv ℝ ξF.1 x + outerProd (∇ ξF.2.2.2 x) (v x))
            (viscousStress (η x) (ζ x) (fderiv ℝ ξG.1 x + outerProd (∇ ξG.2.2.2 x) (v x))) +
          T x * ⟪∇ ξF.2.2.2 x, κ x (∇ ξG.2.2.2 x)⟫ +
          ⟪∇ ξF.2.2.1 x + μ x • ∇ ξF.2.2.2 x,
            D x (∇ ξG.2.2.1 x + μ x • ∇ ξG.2.2.2 x)⟫) := by
  rw [gnsXiTwoBracketDensity_def]
  simp only [viscousStress_add, frobeniusInner_add_left, frobeniusInner_add_right,
    frobeniusInner_outerProd_left, adjoint_viscousStress,
    frobeniusInner_viscousStress_comm (η x) (ζ x) (outerProd (∇ ξG.2.2.2 x) (v x))
      (fderiv ℝ ξF.1 x),
    map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_clm_comm_of_adjoint_eq hD (∇ ξF.2.2.1 x) (∇ ξG.2.2.2 x)]
  ring

theorem gnsXiTwoBracket_symm {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    (η ζ : Space3 → ℝ) {κ D : Space3 → Space3 →L[ℝ] Space3} (T : Space3 → ℝ)
    (v : Space3 → Space3) (μ : Space3 → ℝ)
    (hκ : ∀ x ∈ Ω, (κ x).adjoint = κ x) (hD : ∀ x ∈ Ω, (D x).adjoint = D x)
    (F G : XiCoords → ℝ) (ψ : XiCoords) :
    gnsXiTwoBracket Ω η ζ κ D T v μ F G ψ = gnsXiTwoBracket Ω η ζ κ D T v μ G F ψ := by
  rw [gnsXiTwoBracket_def, gnsXiTwoBracket_def, gnsXiTwoBracketFromDerivs_def,
    gnsXiTwoBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  rw [gnsXiTwoBracketDensity_eq_factored _ _ _ _ _ _ _ (hD x hx),
    gnsXiTwoBracketDensity_eq_factored _ _ _ _ _ _ _ (hD x hx),
    frobeniusInner_viscousStress_comm, inner_clm_comm_of_adjoint_eq (hκ x hx),
    inner_clm_comm_of_adjoint_eq (hD x hx)]

theorem gnsXiTwoBracket_self_nonneg {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3} {T : Space3 → ℝ}
    (v : Space3 → Space3) (μ : Space3 → ℝ)
    (hT : ∀ x ∈ Ω, 0 ≤ T x) (hη : ∀ x ∈ Ω, 0 ≤ η x) (hζ : ∀ x ∈ Ω, 0 ≤ ζ x)
    (hκ_psd : ∀ x ∈ Ω, ∀ u, 0 ≤ ⟪u, κ x u⟫)
    (hD_symm : ∀ x ∈ Ω, (D x).adjoint = D x) (hD_psd : ∀ x ∈ Ω, ∀ u, 0 ≤ ⟪u, D x u⟫)
    (F : XiCoords → ℝ) (ψ : XiCoords) :
    0 ≤ gnsXiTwoBracket Ω η ζ κ D T v μ F F ψ := by
  rw [gnsXiTwoBracket_def, gnsXiTwoBracketFromDerivs_def]
  refine setIntegral_nonneg hΩ fun x hx ↦ ?_
  rw [gnsXiTwoBracketDensity_eq_factored _ _ _ _ _ _ _ (hD_symm x hx)]
  exact mul_nonneg (hT x hx) (add_nonneg
    (add_nonneg (frobeniusInner_viscousStress_nonneg (hη x hx) (hζ x hx) _)
      (mul_nonneg (hT x hx) (hκ_psd x hx _))) (hD_psd x hx _))

private theorem viscousStress_zero (η ζ : ℝ) :
    viscousStress η ζ (0 : Space3 →L[ℝ] Space3) = 0 := by
  simpa [zero_smul] using viscousStress_smul η ζ 0 (0 : Space3 →L[ℝ] Space3)

theorem gnsXiTwoBracket_first_law_left {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (v : Space3 → Space3) (μ : Space3 → ℝ) {H : XiCoords → ℝ} {ψ : XiCoords}
    (hH : HasVariationalDerivOn Ω H ψ xiHamiltonianDeriv) (G : XiCoords → ℝ) :
    gnsXiTwoBracket Ω η ζ κ D T v μ H G ψ = 0 := by
  rw [gnsXiTwoBracket_def, gnsXiTwoBracketFromDerivs_def]
  refine (setIntegral_congr_fun hΩ.measurableSet (g := 0) fun x hx ↦ ?_).trans (by simp)
  have hev := hH.eventuallyEq_of_mem hΩ hx
  have hf1 : fderiv ℝ (variationalDeriv Ω H ψ).1 x = 0 := by
    rw [hev.1.fderiv_eq]; simp [xiHamiltonianDeriv_def]
  have hg4 : ∇ (variationalDeriv Ω H ψ).2.2.1 x = 0 := by
    rw [gradient_congr_eventuallyEq hev.2.2.1]; exact gradient_const x
  have hg5 : ∇ (variationalDeriv Ω H ψ).2.2.2 x = 0 := by
    rw [gradient_congr_eventuallyEq hev.2.2.2]
    change ∇ (fun _ : Space3 ↦ (1 : ℝ)) x = 0; exact gradient_const x
  simp [gnsXiTwoBracketDensity_def, hf1, hg4, hg5, viscousStress_zero]

theorem gnsXiTwoBracket_first_law_right {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (v : Space3 → Space3) (μ : Space3 → ℝ) {H : XiCoords → ℝ} {ψ : XiCoords}
    (hH : HasVariationalDerivOn Ω H ψ xiHamiltonianDeriv) (F : XiCoords → ℝ) :
    gnsXiTwoBracket Ω η ζ κ D T v μ F H ψ = 0 := by
  rw [gnsXiTwoBracket_def, gnsXiTwoBracketFromDerivs_def]
  refine (setIntegral_congr_fun hΩ.measurableSet (g := 0) fun x hx ↦ ?_).trans (by simp)
  have hev := hH.eventuallyEq_of_mem hΩ hx
  have hf1 : fderiv ℝ (variationalDeriv Ω H ψ).1 x = 0 := by
    rw [hev.1.fderiv_eq]; simp [xiHamiltonianDeriv_def]
  have hg4 : ∇ (variationalDeriv Ω H ψ).2.2.1 x = 0 := by
    rw [gradient_congr_eventuallyEq hev.2.2.1]; exact gradient_const x
  have hg5 : ∇ (variationalDeriv Ω H ψ).2.2.2 x = 0 := by
    rw [gradient_congr_eventuallyEq hev.2.2.2]
    change ∇ (fun _ : Space3 ↦ (1 : ℝ)) x = 0; exact gradient_const x
  have hop : outerProd (0 : Space3) (v x) = 0 := by ext h; simp [outerProd_apply]
  simp [gnsXiTwoBracketDensity_def, hf1, hg4, hg5, hop, viscousStress_zero]

theorem gnsXiTwoBracket_first_law {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (T : Space3 → ℝ)
    (v : Space3 → Space3) (μ : Space3 → ℝ) {H : XiCoords → ℝ} {ψ : XiCoords}
    (hH : HasVariationalDerivOn Ω H ψ xiHamiltonianDeriv) (F : XiCoords → ℝ) :
    gnsXiTwoBracket Ω η ζ κ D T v μ H F ψ = 0 ∧
      gnsXiTwoBracket Ω η ζ κ D T v μ F H ψ = 0 :=
  ⟨gnsXiTwoBracket_first_law_left hΩ η ζ κ D T v μ hH F,
    gnsXiTwoBracket_first_law_right hΩ η ζ κ D T v μ hH F⟩

/-- Second Law entropy production (`\eqref{dots2}`): evaluating `gnsXiTwoBracketFromDerivs` at
`xiEntropyDeriv v μ T = (-v/T, 0, -μ/T, 1/T)`. -/
theorem gnsXiTwoBracket_second_law {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ}
    (hD : ∀ x ∈ Ω, (D x).adjoint = D x)
    (hT : ContDiffOn ℝ 1 T Ω) (hv : ContDiffOn ℝ 1 v Ω) (hμ : ContDiffOn ℝ 1 μ Ω)
    (hT0 : ∀ x ∈ Ω, T x ≠ 0) :
    gnsXiTwoBracketFromDerivs Ω η ζ κ D T v μ
        (xiEntropyDeriv v μ T) (xiEntropyDeriv v μ T) =
      ∫ x in Ω, (1 / T x) *
        (frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
          (1 / T x) * ⟪∇ T x, κ x (∇ T x)⟫ + ⟪∇ μ x, D x (∇ μ x)⟫) := by
  rw [gnsXiTwoBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have hTx := (hT.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hvx := (hv.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hμx := (hμ.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hx0 := hT0 x hx
  rw [gnsXiTwoBracketDensity_eq_factored η ζ κ D T v μ (hD x hx)]
  simp only [xiEntropyDeriv_def]
  rw [fderiv_neg_inv_smul_add_outerProd hTx hvx hx0, gradient_neg_div_add_smul_inv hμx hTx hx0,
    gradient_inv hTx hx0]
  simp only [viscousStress_smul, frobeniusInner_smul_left, frobeniusInner_smul_right,
    map_smul, real_inner_smul_left, real_inner_smul_right]
  field_simp [hx0]

/-- Chain-rule closure (`main.tex:1116–1121`): transforming `ψ`-coordinate variational
derivatives `ξF, ξG` via `F_e = F_σ / T`, `F_m' = F_m - F_e v`, `F_{c̃}' = F_{c̃} - F_e μ`
turns `\eqref{Dissbracket}` identically into `\eqref{4BSICHNS}` (`gnsTwoBracketFromDerivs`). -/
theorem gnsXiTwoBracket_chainRule_eq_gnsTwoBracket {Ω : Set Space3} (hΩ : IsOpen Ω)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {T : Space3 → ℝ} {v : Space3 → Space3} {μ : Space3 → ℝ}
    (hD : ∀ x ∈ Ω, (D x).adjoint = D x)
    (hT : ContDiffOn ℝ 1 T Ω) (hv : ContDiffOn ℝ 1 v Ω) (hμ : ContDiffOn ℝ 1 μ Ω)
    (hT0 : ∀ x ∈ Ω, T x ≠ 0) {ξF ξG : PhaseSpace}
    (hFm : ContDiffOn ℝ 1 ξF.1 Ω) (hFc : ContDiffOn ℝ 1 ξF.2.2.1 Ω)
    (hFσ : ContDiffOn ℝ 1 ξF.2.2.2 Ω)
    (hGm : ContDiffOn ℝ 1 ξG.1 Ω) (hGc : ContDiffOn ℝ 1 ξG.2.2.1 Ω)
    (hGσ : ContDiffOn ℝ 1 ξG.2.2.2 Ω) :
    let Fe : Space3 → ℝ := fun x ↦ ξF.2.2.2 x / T x
    let Fm' : Space3 → Space3 := fun x ↦ ξF.1 x - Fe x • v x
    let Fc' : Space3 → ℝ := fun x ↦ ξF.2.2.1 x - Fe x * μ x
    let Ge : Space3 → ℝ := fun x ↦ ξG.2.2.2 x / T x
    let Gm' : Space3 → Space3 := fun x ↦ ξG.1 x - Ge x • v x
    let Gc' : Space3 → ℝ := fun x ↦ ξG.2.2.1 x - Ge x * μ x
    gnsXiTwoBracketFromDerivs Ω η ζ κ D T v μ (Fm', 0, Fc', Fe) (Gm', 0, Gc', Ge) =
      gnsTwoBracketFromDerivs Ω η ζ κ D T v μ ξF ξG := by
  dsimp only
  rw [gnsXiTwoBracketFromDerivs_def, gnsTwoBracketFromDerivs_def, gnsFourBracketFromDerivs_def]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have hTx := (hT.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hvx := (hv.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hμx := (hμ.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hx0 := hT0 x hx
  have hFmx := (hFm.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hFcx := (hFc.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hFσx := (hFσ.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hGmx := (hGm.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hGcx := (hGc.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hGσx := (hGσ.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have hm_id : ∀ {f : Space3 → Space3} {fσ : Space3 → ℝ},
      DifferentiableAt ℝ f x → DifferentiableAt ℝ fσ x →
      fderiv ℝ (fun y ↦ f y - (fσ y / T y) • v y) x +
          outerProd (∇ (fun y ↦ fσ y / T y) x) (v x) =
        (1 / T x) • (T x • fderiv ℝ f x - fσ x • fderiv ℝ v x) := by
    intro f fσ hfx hfσx
    have hfe : DifferentiableAt ℝ (fun y ↦ fσ y / T y) x := by
      simpa only [div_eq_mul_inv] using hfσx.fun_mul (hTx.fun_inv hx0)
    have hsub : HasFDerivAt (fun y ↦ f y - (fσ y / T y) • v y)
        (fderiv ℝ f x - fderiv ℝ (fun y ↦ (fσ y / T y) • v y) x) x :=
      hfx.hasFDerivAt.sub (hfe.smul hvx).hasFDerivAt
    rw [hsub.fderiv, fderiv_smul_vec hfe hvx]
    have hsimp : fderiv ℝ f x - ((fσ x / T x) • fderiv ℝ v x +
        outerProd (∇ (fun y ↦ fσ y / T y) x) (v x)) +
        outerProd (∇ (fun y ↦ fσ y / T y) x) (v x) =
        fderiv ℝ f x - (fσ x / T x) • fderiv ℝ v x := by abel
    rw [hsimp, smul_sub, smul_smul, smul_smul, one_div_mul_cancel hx0, one_smul,
      div_eq_mul_inv, mul_comm (fσ x) _, one_div]
  have hc_id : ∀ {fc fσ : Space3 → ℝ},
      DifferentiableAt ℝ fc x → DifferentiableAt ℝ fσ x →
      ∇ (fun y ↦ fc y - (fσ y / T y) * μ y) x + μ x • ∇ (fun y ↦ fσ y / T y) x =
        (1 / T x) • (T x • ∇ fc x - fσ x • ∇ μ x) := by
    intro fc fσ hfcx hfσx
    have hfe : DifferentiableAt ℝ (fun y ↦ fσ y / T y) x := by
      simpa only [div_eq_mul_inv] using hfσx.fun_mul (hTx.fun_inv hx0)
    rw [gradient_sub_mul hfcx hfe hμx]
    have hsimp : ∇ fc x - ((fσ x / T x) • ∇ μ x + μ x • ∇ (fun y ↦ fσ y / T y) x) +
        μ x • ∇ (fun y ↦ fσ y / T y) x = ∇ fc x - (fσ x / T x) • ∇ μ x := by abel
    rw [hsimp, smul_sub, smul_smul, smul_smul, one_div_mul_cancel hx0, one_smul,
      div_eq_mul_inv, mul_comm (fσ x) _, one_div]
  rw [gnsXiTwoBracketDensity_eq_factored η ζ κ D T v μ (hD x hx), gnsFourBracketDensity_def]
  dsimp only
  rw [hm_id hFmx hFσx, hm_id hGmx hGσx, hc_id hFcx hFσx, hc_id hGcx hGσx,
    gradient_div hFσx hTx hx0, gradient_div hGσx hTx hx0]
  simp only [viscousStress_smul, frobeniusInner_smul_left, frobeniusInner_smul_right,
    map_smul, real_inner_smul_left, real_inner_smul_right]
  field_simp [hx0]

end

end Papers.arxiv_2402_11116
