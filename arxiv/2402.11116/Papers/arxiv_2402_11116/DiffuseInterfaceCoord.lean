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

public import Papers.arxiv_2402_11116.DiffuseInterface

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# CHNS Entropy-Aligning Coordinate Map, Chain Rule, and Capillary Variational Derivative

Section 3.2 (`\label{ssec:chnsPB}`, lines 1244–1335) of `arXiv:2402.11116v1` under standard Lean
axioms: the entropy-aligning coordinate equivalence `\eqref{hattrans}` (`chnsCoordEquiv`,
`geEntropy_chnsCoordEquiv_eq`), the functional chain rule and pushforward variation `\eqref{var2}`
(`chnsCoordPushforwardVariation`, `chnsPullbackDeriv`, `chnsChainRuleDeriv`, weak IBP duality),
and the capillary functional variational derivative (`chnsCapillaryFunctional`,
`chnsCapillaryDeriv`, `hasVariationalDerivOn_chnsCapillaryFunctional`).

## Main declarations

- `Papers.arxiv_2402_11116.chnsCoordEquiv`,
  `Papers.arxiv_2402_11116.geEntropy_chnsCoordEquiv_eq`
- `Papers.arxiv_2402_11116.chnsCoordPushforwardVariation`,
  `Papers.arxiv_2402_11116.chnsPullbackDeriv`,
  `Papers.arxiv_2402_11116.chnsChainRuleDeriv`,
  `Papers.arxiv_2402_11116.l2Pairing_chnsPullbackDeriv_eq`,
  `Papers.arxiv_2402_11116.l2Pairing_chnsChainRuleDeriv_eq`
- `Papers.arxiv_2402_11116.chnsCapillaryDensity`,
  `Papers.arxiv_2402_11116.chnsCapillaryFunctional`,
  `Papers.arxiv_2402_11116.chnsCapillaryDeriv`,
  `Papers.arxiv_2402_11116.hasVariationalDerivOn_chnsCapillaryFunctional`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`), `\label{ssec:chnsPB}`
  (lines 1244–1335): `\eqref{hattrans}` and `\eqref{var2}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

/-! ### 1. Entropy-Aligning Coordinate Transformation -/

/-- Coordinate transformation `\eqref{hattrans}` mapping `(m, ρ, c̃, σ̂)` to
`(m, ρ, c̃, σ̂ + (ρ^a / 2) λ_s Γ²(∇(c̃ / ρ)))`. -/
def chnsCoordEquiv (a lam_s : ℝ) (Γ : Space3 → ℝ) : PhaseSpace ≃ PhaseSpace where
  toFun ψHat := (ψHat.1, ψHat.2.1, ψHat.2.2.1, fun x ↦ ψHat.2.2.2 x +
    (ψHat.2.1 x ^ a / 2) * lam_s * Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2)
  invFun ψ := (ψ.1, ψ.2.1, ψ.2.2.1, fun x ↦ ψ.2.2.2 x -
    (ψ.2.1 x ^ a / 2) * lam_s * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2)
  left_inv _ := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun _ ↦ by dsimp; ring)))
  right_inv _ := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun _ ↦ by dsimp; ring)))

@[simp, grind =]
theorem chnsCoordEquiv_apply (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat : PhaseSpace) :
    chnsCoordEquiv a lam_s Γ ψHat = (ψHat.1, ψHat.2.1, ψHat.2.2.1, fun x ↦ ψHat.2.2.2 x +
      (ψHat.2.1 x ^ a / 2) * lam_s *
        Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2) := by rfl

@[simp, grind =]
theorem chnsCoordEquiv_symm_apply (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace) :
    (chnsCoordEquiv a lam_s Γ).symm ψ = (ψ.1, ψ.2.1, ψ.2.2.1, fun x ↦ ψ.2.2.2 x -
      (ψ.2.1 x ^ a / 2) * lam_s * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2) := by rfl

/-- Negating `λ_s` gives the inverse coordinate transformation. -/
theorem chnsCoordEquiv_symm_eq (a lam_s : ℝ) (Γ : Space3 → ℝ) :
    (chnsCoordEquiv a lam_s Γ).symm = chnsCoordEquiv a (-lam_s) Γ := by
  ext ψ x <;> first | rfl | (simp; ring)

/-- Pullback of `geEntropy` under `chnsCoordEquiv` equals `chnsEntropy` (`main.tex:1258`). -/
theorem geEntropy_chnsCoordEquiv_eq (a lam_s : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3)
    (ψHat : PhaseSpace) :
    geEntropy Ω (chnsCoordEquiv a lam_s Γ ψHat) = chnsEntropy a lam_s Γ Ω ψHat := by
  rw [geEntropy_def, chnsEntropy_def]; simp [chnsTotalEntropyDensity_apply]

/-! ### 2. Functional Chain Rule, Pushforward Variation, and Weak Duality -/

/-- Pushforward of a variation `δψ̂` under `d(chnsCoordEquiv)` (`main.tex:1269`–`1275`). -/
def chnsCoordPushforwardVariation (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat δψHat : PhaseSpace) : PhaseSpace :=
  (δψHat.1, δψHat.2.1, δψHat.2.2.1, fun x ↦ δψHat.2.2.2 x +
    (a / 2) * ψHat.2.1 x ^ (a - 1) * lam_s *
        Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 * δψHat.2.1 x +
      (ψHat.2.1 x ^ a * lam_s) * ⟪Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) •
          ∇ Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x),
        ∇ (fun y ↦ δψHat.2.2.1 y / ψHat.2.1 y -
          (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * δψHat.2.1 y) x⟫)

@[simp, grind =]
theorem chnsCoordPushforwardVariation_apply (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat δψHat : PhaseSpace) : chnsCoordPushforwardVariation a lam_s Γ ψHat δψHat =
      (δψHat.1, δψHat.2.1, δψHat.2.2.1, fun x ↦ δψHat.2.2.2 x +
        (a / 2) * ψHat.2.1 x ^ (a - 1) * lam_s *
            Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 * δψHat.2.1 x +
          (ψHat.2.1 x ^ a * lam_s) * ⟪Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) •
              ∇ Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x),
            ∇ (fun y ↦ δψHat.2.2.1 y / ψHat.2.1 y -
              (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * δψHat.2.1 y) x⟫) := by rfl

/-- Forward functional chain rule `F_ψ ↦ F̂_{ψ̂}` along `chnsCoordEquiv`. -/
def chnsPullbackDeriv (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξ : PhaseSpace) : PhaseSpace :=
  let Fcap : Space3 → Space3 := fun y ↦ (ψHat.2.1 y ^ a * lam_s *
    Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) * ξ.2.2.2 y) •
    ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)
  (ξ.1, fun x ↦ ξ.2.1 x + (a / 2) * ψHat.2.1 x ^ (a - 1) * lam_s *
      Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 * ξ.2.2.2 x +
      (ψHat.2.2.1 x / ψHat.2.1 x ^ 2) * TauCeti.PDE.divVec Fcap x,
   fun x ↦ ξ.2.2.1 x - (1 / ψHat.2.1 x) * TauCeti.PDE.divVec Fcap x, ξ.2.2.2)

@[simp, grind =]
theorem chnsPullbackDeriv_apply (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξ : PhaseSpace) :
    chnsPullbackDeriv a lam_s Γ ψHat ξ = (ξ.1,
      fun x ↦ ξ.2.1 x + (a / 2) * ψHat.2.1 x ^ (a - 1) * lam_s *
          Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 * ξ.2.2.2 x +
        (ψHat.2.2.1 x / ψHat.2.1 x ^ 2) * TauCeti.PDE.divVec (fun y ↦
          (ψHat.2.1 y ^ a * lam_s * Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) * ξ.2.2.2 y) •
          ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x,
      fun x ↦ ξ.2.2.1 x - (1 / ψHat.2.1 x) * TauCeti.PDE.divVec (fun y ↦ (ψHat.2.1 y ^ a *
        lam_s * Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) * ξ.2.2.2 y) •
        ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x, ξ.2.2.2) := by rfl

/-- Inverse functional chain rule `\eqref{var2}` (`main.tex:1287`–`1296`) from `F̂_{ψ̂}` to
`F_ψ`. -/
def chnsChainRuleDeriv (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξHat : PhaseSpace) : PhaseSpace :=
  let Fcap : Space3 → Space3 := fun y ↦ (ψHat.2.1 y ^ a * lam_s *
    Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) * ξHat.2.2.2 y) •
    ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)
  (ξHat.1, fun x ↦ ξHat.2.1 x - (a / 2) * ψHat.2.1 x ^ (a - 1) * lam_s *
      Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 * ξHat.2.2.2 x -
      (ψHat.2.2.1 x / ψHat.2.1 x ^ 2) * TauCeti.PDE.divVec Fcap x,
   fun x ↦ ξHat.2.2.1 x + (1 / ψHat.2.1 x) * TauCeti.PDE.divVec Fcap x, ξHat.2.2.2)

@[simp, grind =]
theorem chnsChainRuleDeriv_apply (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξHat : PhaseSpace) :
    chnsChainRuleDeriv a lam_s Γ ψHat ξHat = (ξHat.1,
      fun x ↦ ξHat.2.1 x - (a / 2) * ψHat.2.1 x ^ (a - 1) * lam_s *
          Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 * ξHat.2.2.2 x -
        (ψHat.2.2.1 x / ψHat.2.1 x ^ 2) * TauCeti.PDE.divVec (fun y ↦
          (ψHat.2.1 y ^ a * lam_s * Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) * ξHat.2.2.2 y) •
          ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x,
      fun x ↦ ξHat.2.2.1 x + (1 / ψHat.2.1 x) * TauCeti.PDE.divVec (fun y ↦ (ψHat.2.1 y ^ a *
        lam_s * Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) * ξHat.2.2.2 y) •
        ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y)) x, ξHat.2.2.2) := by rfl

/-- Capillary flux vector field `(ρ^a λ Γ(∇c) f) ∇Γ(∇c)` entering `chnsPullbackDeriv` and
`chnsChainRuleDeriv`. -/
def chnsCapFlux (a lam : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace) (f : Space3 → ℝ)
    (y : Space3) : Space3 :=
  (ψ.2.1 y ^ a * lam * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) * f y) •
    ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)

theorem chnsCapFlux_def (a lam : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace) (f : Space3 → ℝ) :
    chnsCapFlux a lam Γ ψ f = fun y ↦
      (ψ.2.1 y ^ a * lam * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) * f y) •
        ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) := by rfl

@[simp, grind =]
theorem chnsCapFlux_apply (a lam : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace) (f : Space3 → ℝ)
    (y : Space3) : chnsCapFlux a lam Γ ψ f y =
      (ψ.2.1 y ^ a * lam * Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) * f y) •
        ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y) := by rfl

/-- Rewriting `chnsPullbackDeriv` in terms of `chnsCapFlux`. -/
theorem chnsPullbackDeriv_eq_flux (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξ : PhaseSpace) :
    chnsPullbackDeriv a lam_s Γ ψHat ξ = (ξ.1, fun x ↦ ξ.2.1 x + (a / 2) * ψHat.2.1 x ^ (a - 1) *
        lam_s * Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 * ξ.2.2.2 x +
      (ψHat.2.2.1 x / ψHat.2.1 x ^ 2) *
        TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat ξ.2.2.2) x,
      fun x ↦ ξ.2.2.1 x - (1 / ψHat.2.1 x) *
        TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat ξ.2.2.2) x, ξ.2.2.2) := by
  rw [chnsPullbackDeriv_apply, chnsCapFlux_def]

/-- Rewriting `chnsChainRuleDeriv` in terms of `chnsCapFlux`. -/
theorem chnsChainRuleDeriv_eq_flux (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξ : PhaseSpace) :
    chnsChainRuleDeriv a lam_s Γ ψHat ξ = (ξ.1, fun x ↦ ξ.2.1 x - (a / 2) * ψHat.2.1 x ^ (a - 1) *
        lam_s * Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 * ξ.2.2.2 x -
      (ψHat.2.2.1 x / ψHat.2.1 x ^ 2) *
        TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat ξ.2.2.2) x,
      fun x ↦ ξ.2.2.1 x + (1 / ψHat.2.1 x) *
        TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat ξ.2.2.2) x, ξ.2.2.2) := by
  rw [chnsChainRuleDeriv_apply, chnsCapFlux_def]

/-- Divergence pulls out constant scalar multipliers at points of differentiability. -/
theorem divVec_const_smul_apply {F : Space3 → Space3} {x : Space3} (c : ℝ)
    (hF : DifferentiableAt ℝ F x) :
    TauCeti.PDE.divVec (fun y ↦ c • F y) x = c * TauCeti.PDE.divVec F x := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
    show fderiv ℝ (fun y ↦ c • F y) x = c • fderiv ℝ F x from
      (hF.hasFDerivAt.const_smul c).fderiv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [real_inner_smul_left]

/-- `chnsChainRuleDeriv` with parameter `λ_s` equals `chnsPullbackDeriv` with `-λ_s`. -/
theorem chnsChainRuleDeriv_eq_pullback_neg (a lam_s : ℝ) (Γ : Space3 → ℝ) (ψHat ξ : PhaseSpace) :
    chnsChainRuleDeriv a lam_s Γ ψHat ξ = chnsPullbackDeriv a (-lam_s) Γ ψHat ξ := by
  have hdiv (x : Space3) : TauCeti.PDE.divVec (chnsCapFlux a (-lam_s) Γ ψHat ξ.2.2.2) x =
      -TauCeti.PDE.divVec (chnsCapFlux a lam_s Γ ψHat ξ.2.2.2) x := by
    rw [show chnsCapFlux a (-lam_s) Γ ψHat ξ.2.2.2 = -chnsCapFlux a lam_s Γ ψHat ξ.2.2.2 by
        ext y; simp [chnsCapFlux],
      TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
      TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
      fderiv_neg, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [inner_neg_left]
  refine Prod.ext rfl (Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ ?_) rfl)) <;>
  · rw [chnsChainRuleDeriv_eq_flux, chnsPullbackDeriv_eq_flux]; dsimp only; rw [hdiv x]; ring

/-- Left inverse identity: `chnsChainRuleDeriv ∘ chnsPullbackDeriv = id`. -/
theorem chnsChainRuleDeriv_chnsPullbackDeriv (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat ξ : PhaseSpace) :
    chnsChainRuleDeriv a lam_s Γ ψHat (chnsPullbackDeriv a lam_s Γ ψHat ξ) = ξ := by
  refine Prod.ext rfl (Prod.ext (funext fun _ ↦ ?_) (Prod.ext (funext fun _ ↦ ?_) rfl)) <;>
  · rw [chnsChainRuleDeriv_apply, chnsPullbackDeriv_apply]; ring

/-- Right inverse identity: `chnsPullbackDeriv ∘ chnsChainRuleDeriv = id`. -/
theorem chnsPullbackDeriv_chnsChainRuleDeriv (a lam_s : ℝ) (Γ : Space3 → ℝ)
    (ψHat ξHat : PhaseSpace) :
    chnsPullbackDeriv a lam_s Γ ψHat (chnsChainRuleDeriv a lam_s Γ ψHat ξHat) = ξHat := by
  refine Prod.ext rfl (Prod.ext (funext fun _ ↦ ?_) (Prod.ext (funext fun _ ↦ ?_) rfl)) <;>
  · rw [chnsPullbackDeriv_apply, chnsChainRuleDeriv_apply]; ring

private noncomputable def dualInv : (Space3 →L[ℝ] ℝ) →L[ℝ] Space3 :=
  (InnerProductSpace.toDual ℝ Space3).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma eq_dualInv (L : Space3 →L[ℝ] ℝ) (u : Space3) (hu : ∀ w, ⟪u, w⟫ = L w) :
    u = dualInv L :=
  ext_inner_right ℝ fun w ↦ by rw [hu w]; exact (InnerProductSpace.toDual_symm_apply).symm

/-- Additivity of `ContinuousPhaseFieldOn` on `Ω`. -/
theorem continuousPhaseFieldOn_add {Ω : Set Space3} {ξ₁ ξ₂ : PhaseSpace}
    (h₁ : ContinuousPhaseFieldOn Ω ξ₁) (h₂ : ContinuousPhaseFieldOn Ω ξ₂) :
    ContinuousPhaseFieldOn Ω (ξ₁ + ξ₂) := by
  rw [continuousPhaseFieldOn_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1, h₁.2.2.2.add h₂.2.2.2⟩

/-- Scalar homogeneity of `SmoothPhaseFieldOn` on `Ω`. -/
theorem smoothPhaseFieldOn_smul (c : ℝ) {k : WithTop ℕ∞} {Ω : Set Space3} {ξ : PhaseSpace}
    (hξ : SmoothPhaseFieldOn k Ω ξ) : SmoothPhaseFieldOn k Ω (c • ξ) := by
  rw [smoothPhaseFieldOn_iff] at hξ ⊢
  exact ⟨hξ.1.const_smul c, hξ.2.1.const_smul c, hξ.2.2.1.const_smul c, hξ.2.2.2.const_smul c⟩

/-- Slicing `ContinuousOn` from `ball 0 ε₀ ×ˢ Ω` to `Ω` at fixed `ε`. -/
theorem continuousOn_slice {f : ℝ × Space3 → ℝ} {ε₀ : ℝ} {Ω : Set Space3}
    (hf : ContinuousOn f (Metric.ball (0 : ℝ) ε₀ ×ˢ Ω)) {ε : ℝ}
    (hε : ε ∈ Metric.ball (0 : ℝ) ε₀) : ContinuousOn (fun x ↦ f (ε, x)) Ω :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨hε, hx⟩

/-- Extending a function `ContinuousOn f Ω` and vanishing outside closed `K ⊆ Ω` to a globally
continuous function. -/
theorem continuous_of_compact_subset {Ω K : Set Space3} (hΩ : IsOpen Ω) (hKc : IsClosed K)
    (hK_sub : K ⊆ Ω) {β : Type*} [TopologicalSpace β] [Zero β] {f : Space3 → β}
    (hf_cont : ContinuousOn f Ω) (hf_zero : ∀ x ∉ K, f x = 0) : Continuous f := by
  classical
  exact continuous_iff_continuousAt.mpr fun x ↦ if hx : x ∈ K then
    (hf_cont x (hK_sub hx)).continuousAt (hΩ.mem_nhds (hK_sub hx)) else
    (continuousAt_const (y := (0 : β))).congr (eventually_of_mem (hKc.isOpen_compl.mem_nhds hx)
      fun y hy ↦ (hf_zero y hy).symm)

/-- Integrability on open `Ω` of a function continuous on `Ω` and vanishing outside compact
closed `K ⊆ Ω`. -/
theorem integrableOn_of_compact_subset {Ω K : Set Space3} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKc : IsClosed K) (hK_sub : K ⊆ Ω) {g : Space3 → ℝ} (hg_cont : ContinuousOn g Ω)
    (hg_zero : ∀ x ∉ K, g x = 0) : IntegrableOn g Ω volume :=
  ((continuous_of_compact_subset hΩ hKc hK_sub hg_cont hg_zero).integrable_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport g) (closure_minimal (fun _ hx ↦ by
      by_contra h; exact hx (hg_zero _ h)) hKc))).integrableOn

/-- `C^k` regularity of Euclidean gradient `∇f` from `C^{k+1}` regularity of `f` on open `Ω`. -/
theorem contDiffOn_gradient {k : ℕ∞ω} {Ω : Set Space3} (hΩ : IsOpen Ω) {f : Space3 → ℝ}
    (hf : ContDiffOn ℝ (k + 1) f Ω) : ContDiffOn ℝ k (∇ f) Ω :=
  (dualInv.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hΩ le_rfl)).congr fun _ _ ↦
    eq_dualInv _ _ fun _ ↦ by rw [inner_gradient_left]

/-- `C^k` regularity of `divVec F` from `C^{k+1}` regularity of `F` on open `Ω`. -/
theorem contDiffOn_divVec {k : ℕ∞ω} {Ω : Set Space3} (hΩ : IsOpen Ω) {F : Space3 → Space3}
    (hF : ContDiffOn ℝ (k + 1) F Ω) : ContDiffOn ℝ k (TauCeti.PDE.divVec F) Ω := by
  rw [show TauCeti.PDE.divVec F =
      fun x ↦ ∑ i : Fin 3, ⟪fderiv ℝ F x (stdBasis3 i), stdBasis3 i⟫ by
    ext x
    rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp_rw [← stdBasis3_def]]
  exact ContDiffOn.sum fun _ _ ↦
    ((hF.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const).inner ℝ contDiffOn_const

/-- `C^k` regularity of the capillary flux `chnsCapFlux` on open `Ω`. -/
theorem chnsCapFlux_contDiffOn {k : ℕ∞ω} (hk : k ≤ k + 1) {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace}
    (hρ_cd : ContDiffOn ℝ (k + 1) ψHat.2.1 Ω) (hc_cd : ContDiffOn ℝ (k + 1) ψHat.2.2.1 Ω)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hΓ_sq : ContDiff ℝ (k + 1) (fun q ↦ Γ q ^ 2)) {f : Space3 → ℝ} (hf : ContDiffOn ℝ k f Ω) :
    ContDiffOn ℝ k (chnsCapFlux a lam_s Γ ψHat f) Ω := by
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  rw [show chnsCapFlux a lam_s Γ ψHat f = fun y ↦ (ψHat.2.1 y ^ a * lam_s * f y) •
      (fun q ↦ ∇ (fun p ↦ (1 / 2 : ℝ) * Γ p ^ 2) q)
        (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) y) by
    ext y; simp only [chnsCapFlux, hΓ.gradient_half_sq_eq, smul_smul]; ring_nf]
  exact (((ContDiffOn.rpow_const_of_ne hρ_cd hρne).of_le hk |>.mul contDiffOn_const).mul hf).smul
    ((contDiffOn_univ.mp (contDiffOn_gradient isOpen_univ
      (contDiff_const.mul hΓ_sq).contDiffOn)).contDiffOn.comp
      (contDiffOn_gradient hΩ (hc_cd.div hρ_cd hρne)) fun _ _ ↦ Set.mem_univ _)

/-- Integral of `divVec G` vanishes on open `Ω` when `G` is `C¹` on `Ω` and vanishes outside
compact closed `K ⊆ Ω`. -/
theorem divVec_compact_support_integral_zero {Ω K : Set Space3} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKc : IsClosed K) (hK_sub : K ⊆ Ω) {G : Space3 → Space3}
    (hG_cd : ContDiffOn ℝ 1 G Ω) (hG_zero : ∀ x ∉ K, G x = 0) :
    IntegrableOn (TauCeti.PDE.divVec G) Ω volume ∧ ∫ x in Ω, TauCeti.PDE.divVec G x = 0 := by
  classical
  have hG_all : ContDiff ℝ 1 G := contDiff_iff_contDiffAt.mpr fun x ↦ if hx : x ∈ K then
    hG_cd.contDiffAt (hΩ.mem_nhds (hK_sub hx)) else (contDiffAt_const (c := (0 : Space3))
    ).congr_of_eventuallyEq (eventually_of_mem (hKc.isOpen_compl.mem_nhds hx) hG_zero)
  have hG_cs : HasCompactSupport G := hK.of_isClosed_subset (isClosed_tsupport G)
    (closure_minimal (fun _ hx ↦ by by_contra h; exact hx (hG_zero _ h)) hKc)
  have h0 : TauCeti.PDE.divVec (0 : Space3 → Space3) = 0 := by
    ext x
    rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp
  have hdiv_cs : HasCompactSupport (TauCeti.PDE.divVec G) :=
    hG_cs.isCompact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by
      by_contra hnx
      have hev : G =ᶠ[𝓝 x] 0 := eventually_of_mem
        ((isClosed_tsupport G).isOpen_compl.mem_nhds hnx) fun _ hy ↦
          image_eq_zero_of_notMem_tsupport hy
      exact hx (by rw [divVec_congr_eventuallyEq3 hev, h0, Pi.zero_apply])) (isClosed_tsupport _))
  refine ⟨((TauCeti.PDE.continuous_divVec hG_all).integrable_of_hasCompactSupport
    hdiv_cs).integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_]
  · exact TauCeti.PDE.integral_divVec_eq_zero hG_all hG_cs
  · have hev : G =ᶠ[𝓝 x] (0 : Space3 → Space3) :=
      eventually_of_mem (hKc.isOpen_compl.mem_nhds fun h ↦ hxΩ (hK_sub h)) hG_zero
    rw [divVec_congr_eventuallyEq3 hev, h0, Pi.zero_apply]

/-- Continuity of `chnsPullbackDeriv` on open `Ω`. -/
theorem continuousPhaseFieldOn_chnsPullbackDeriv {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat ξ : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hξ : ContinuousPhaseFieldOn Ω ξ)
    (hξ4 : ContDiffOn ℝ 1 ξ.2.2.2 Ω) (hΓ : IsAnisotropyFunction Γ) :
    ContinuousPhaseFieldOn Ω (chnsPullbackDeriv a lam_s Γ ψHat ξ) := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  rcases (continuousPhaseFieldOn_iff Ω ξ).mp hξ with ⟨hξ1, hξ2, hξ3, hξ4_cont⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hΓ_sq := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  have hdiv := continuousOn_divVec_of_contDiffOn hΩ (chnsCapFlux_contDiffOn (a := a)
    (lam_s := lam_s) (by norm_num) hΩ hρ_cd hc_cd hρ hΓ hΓ_sq hξ4)
  rw [chnsPullbackDeriv_eq_flux, continuousPhaseFieldOn_iff]
  exact ⟨hξ1, (hξ2.add ((((continuousOn_const.mul (ContDiffOn.rpow_const_of_ne hρ_cd
    hρne).continuousOn).mul continuousOn_const).mul (hΓ_sq.continuous.comp_continuousOn
    (contDiffOn_gradient (k := 1) hΩ (hc_cd.div hρ_cd hρne)).continuousOn)).mul hξ4_cont)).add
    ((hc_cd.continuousOn.div (hρ_cd.continuousOn.pow 2)
      fun x hx ↦ pow_ne_zero 2 (hρne x hx)).mul hdiv),
    hξ3.sub ((continuousOn_const.div hρ_cd.continuousOn hρne).mul hdiv), hξ4_cont⟩

/-- Continuity of `chnsChainRuleDeriv` on open `Ω`. -/
theorem continuousPhaseFieldOn_chnsChainRuleDeriv {a lam_s : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat ξHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hξ : ContinuousPhaseFieldOn Ω ξHat)
    (hξ4 : ContDiffOn ℝ 1 ξHat.2.2.2 Ω) (hΓ : IsAnisotropyFunction Γ) :
    ContinuousPhaseFieldOn Ω (chnsChainRuleDeriv a lam_s Γ ψHat ξHat) := by
  rw [chnsChainRuleDeriv_eq_pullback_neg]
  exact continuousPhaseFieldOn_chnsPullbackDeriv hΩ hψ hρ hξ hξ4 hΓ

/-- Weak integration-by-parts duality between `chnsPullbackDeriv` and
`chnsCoordPushforwardVariation` (`main.tex:1278`–`1285`). -/
theorem l2Pairing_chnsPullbackDeriv_eq {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξ δψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hξ : ContinuousPhaseFieldOn Ω ξ)
    (hξ4 : ContDiffOn ℝ 1 ξ.2.2.2 Ω) (hΓ : IsAnisotropyFunction Γ)
    (hδ : IsTestVariation Ω δψHat) :
    l2Pairing Ω (chnsPullbackDeriv a lam_s Γ ψHat ξ) δψHat =
      l2Pairing Ω ξ (chnsCoordPushforwardVariation a lam_s Γ ψHat δψHat) := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  rcases (isTestVariation_iff Ω δψHat).mp hδ with ⟨_, hd2, hd3, _, _, hk2, hk3, _, _, hs2, hs3, _⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  let w : Space3 → ℝ := fun y ↦
    δψHat.2.2.1 y / ψHat.2.1 y - (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * δψHat.2.1 y
  let Fcap := chnsCapFlux a lam_s Γ ψHat ξ.2.2.2
  have hFcap_cd := chnsCapFlux_contDiffOn (a := a) (lam_s := lam_s) (by norm_num) hΩ hρ_cd hc_cd hρ
    hΓ ((isAnisotropyFunction_iff Γ).mp hΓ |>.2.1) hξ4
  have hw_cd : ContDiffOn ℝ 2 w Ω :=
    ((hd3.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn.div hρ_cd hρne).sub
      ((hc_cd.div (hρ_cd.pow 2) fun x hx ↦ pow_ne_zero 2 (hρne x hx)).mul
      (hd2.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn)
  rcases divVec_compact_support_integral_zero hΩ (hk2.isCompact.union hk3.isCompact)
      ((isClosed_tsupport _).union (isClosed_tsupport _)) (Set.union_subset hs2 hs3)
      (G := fun y ↦ w y • Fcap y) ((hw_cd.of_le (by norm_num)).smul hFcap_cd) (fun x hx ↦ by
        simp [w, image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl h),
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h)]) with ⟨hdivG_int, hdivG_zero⟩
  let pf := chnsCoordPushforwardVariation a lam_s Γ ψHat δψHat
  let pb := chnsPullbackDeriv a lam_s Γ ψHat ξ
  let rhs : Space3 → ℝ := fun x ↦
    ⟪ξ.1 x, pf.1 x⟫ + ξ.2.1 x * pf.2.1 x + ξ.2.2.1 x * pf.2.2.1 x + ξ.2.2.2 x * pf.2.2.2 x
  have hpw : ∀ x ∈ Ω, ⟪pb.1 x, δψHat.1 x⟫ + pb.2.1 x * δψHat.2.1 x +
      pb.2.2.1 x * δψHat.2.2.1 x + pb.2.2.2 x * δψHat.2.2.2 x =
      rhs x - TauCeti.PDE.divVec (fun y ↦ w y • Fcap y) x := fun x hx ↦ by
    have hdiv := TauCeti.PDE.divVec_smul_fun
      ((hw_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
      ((hFcap_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
    have hinner : ⟪∇ w x, Fcap x⟫ = ξ.2.2.2 x * ((ψHat.2.1 x ^ a * lam_s) *
        ⟪Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) x) •
          ∇ Γ (∇ (fun z ↦ ψHat.2.2.1 z / ψHat.2.1 z) x), ∇ w x⟫) := by
      dsimp only [Fcap, chnsCapFlux]; rw [real_inner_comm, real_inner_smul_left,
        real_inner_smul_left]; ring
    rw [show pb = chnsPullbackDeriv a lam_s Γ ψHat ξ from rfl, chnsPullbackDeriv_eq_flux]
    dsimp only [rhs, pf]; rw [chnsCoordPushforwardVariation_apply]; dsimp only
    rw [hdiv, hinner]; dsimp only [w, Fcap]; ring
  have hRHS_int : IntegrableOn rhs Ω volume :=
    (((integrableOn_l2Pairing_integrand hΩ (continuousPhaseFieldOn_chnsPullbackDeriv hΩ hψ hρ hξ
      hξ4 hΓ) hδ).congr_fun hpw hΩ.measurableSet).add hdivG_int).congr_fun
      (fun _ _ ↦ by simp) hΩ.measurableSet
  rw [l2Pairing_def, l2Pairing_def, setIntegral_congr_fun hΩ.measurableSet hpw,
    integral_sub hRHS_int hdivG_int, hdivG_zero, sub_zero]

/-- Weak IBP duality (`\eqref{var2}`) for `chnsChainRuleDeriv` and
`chnsCoordPushforwardVariation`. -/
theorem l2Pairing_chnsChainRuleDeriv_eq {a lam_s : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat ξHat δψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hξ : ContinuousPhaseFieldOn Ω ξHat)
    (hξ4 : ContDiffOn ℝ 1 ξHat.2.2.2 Ω) (hΓ : IsAnisotropyFunction Γ)
    (hδ : IsTestVariation Ω δψHat) : l2Pairing Ω ξHat δψHat =
      l2Pairing Ω (chnsChainRuleDeriv a lam_s Γ ψHat ξHat)
        (chnsCoordPushforwardVariation a lam_s Γ ψHat δψHat) := by
  have h := l2Pairing_chnsPullbackDeriv_eq (a := a) (lam_s := lam_s) hΩ hψ hρ
    (continuousPhaseFieldOn_chnsChainRuleDeriv (a := a) (lam_s := lam_s) hΩ hψ hρ hξ hξ4 hΓ)
    (hξ4.congr fun _ _ ↦ by rw [chnsChainRuleDeriv_apply]) hΓ hδ
  rwa [chnsPullbackDeriv_chnsChainRuleDeriv] at h

/-! ### 3. Schwarz Mixed-Partial Helper and Capillary Variational Derivative -/

private noncomputable def clmCompInr : ((ℝ × Space3) →L[ℝ] ℝ) →L[ℝ] (Space3 →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ L.comp (inr ℝ ℝ Space3)
      map_add' := fun L₁ L₂ ↦ add_comp L₁ L₂ _
      map_smul' := fun r L ↦ smul_comp r L _ }
    ‖inr ℝ ℝ Space3‖ fun L ↦ by simpa [mul_comm] using L.opNorm_comp_le _

private def chnsQuot (cTilde dcTilde ρ δρ : Space3 → ℝ) (t : ℝ) (y : Space3) : ℝ :=
  (cTilde y + t * dcTilde y) / (ρ y + t * δρ y)

private def chnsQuotDeriv (cTilde dcTilde ρ δρ : Space3 → ℝ) (t : ℝ) (y : Space3) : ℝ :=
  (ρ y * dcTilde y - cTilde y * δρ y) / (ρ y + t * δρ y) ^ 2

private lemma schwarz_quotient_grad_setup {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ρ cTilde δρ dcTilde : Space3 → ℝ} (hρ_cd : ContDiffOn ℝ 2 ρ Ω)
    (hc_cd : ContDiffOn ℝ 2 cTilde Ω) (hδρ_cd : ContDiff ℝ (⊤ : ℕ∞) δρ)
    (hδc_cd : ContDiff ℝ (⊤ : ℕ∞) dcTilde) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hρ_pos : ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ x ∈ Ω, 0 < ρ x + ε * δρ x) :
    ContinuousOn (fun p : ℝ × Space3 ↦ ∇ (chnsQuot cTilde dcTilde ρ δρ p.1) p.2)
        (Metric.ball (0 : ℝ) ε₀ ×ˢ Ω) ∧
      ContinuousOn (fun p : ℝ × Space3 ↦ ∇ (chnsQuotDeriv cTilde dcTilde ρ δρ p.1) p.2)
        (Metric.ball (0 : ℝ) ε₀ ×ˢ Ω) ∧
      (∀ x ∈ Ω, ∀ t ∈ Metric.ball (0 : ℝ) ε₀, HasDerivAt
        (fun s ↦ ∇ (chnsQuot cTilde dcTilde ρ δρ s) x)
        (∇ (chnsQuotDeriv cTilde dcTilde ρ δρ t) x) t) ∧
      (∀ y ∈ Ω, chnsQuotDeriv cTilde dcTilde ρ δρ 0 y =
        dcTilde y / ρ y - (cTilde y / ρ y ^ 2) * δρ y) := by
  let B := Metric.ball (0 : ℝ) ε₀; let U := B ×ˢ Ω
  let g : ℝ × Space3 → ℝ := fun p ↦ chnsQuot cTilde dcTilde ρ δρ p.1 p.2
  have hU : IsOpen U := Metric.isOpen_ball.prod hΩ
  have hg_cd : ContDiffOn ℝ 2 g U :=
    ((hc_cd.comp contDiffOn_snd fun p (hp : p ∈ U) ↦ hp.2).add (contDiffOn_fst.mul
      ((hδc_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp contDiff_snd).contDiffOn)).div
      ((hρ_cd.comp contDiffOn_snd fun p (hp : p ∈ U) ↦ hp.2).add (contDiffOn_fst.mul
        ((hδρ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp contDiff_snd).contDiffOn))
      fun p hp ↦ (hρ_pos p.1 hp.1 p.2 hp.2).ne'
  have hg_diff {t y} (ht : t ∈ B) (hy : y ∈ Ω) :=
    (hg_cd.contDiffAt (hU.mem_nhds (Set.mk_mem_prod ht hy))).differentiableAt (by norm_num)
  have hinr (t : ℝ) (x : Space3) : HasFDerivAt (fun y : Space3 ↦ (t, y)) (inr ℝ ℝ Space3) x :=
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv
      (by ext w <;> simp)
  have hfd1_cd : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg_cd.fderiv_of_isOpen hU (by norm_num)
  have hgrad_g_eq : ∀ t ∈ B, ∀ x ∈ Ω,
      ∇ (chnsQuot cTilde dcTilde ρ δρ t) x = dualInv (clmCompInr (fderiv ℝ g (t, x))) :=
    fun t ht x hx ↦ eq_dualInv _ _ fun _ ↦ by
      rw [inner_gradient_left,
        show chnsQuot cTilde dcTilde ρ δρ t = g ∘ fun y ↦ (t, y) from rfl,
        ((hg_diff ht hx).hasFDerivAt.comp x (hinr t x)).fderiv]; rfl
  have hD1_eq : ∀ t ∈ B, ∀ y ∈ Ω,
      fderiv ℝ g (t, y) (1, 0) = chnsQuotDeriv cTilde dcTilde ρ δρ t y := fun t ht y hy ↦ by
    have h1 : HasDerivAt (g ∘ fun s ↦ (s, y)) (fderiv ℝ g (t, y) (1, 0)) t :=
      (((hg_diff ht hy).hasFDerivAt.comp t
        ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) y t))).hasDerivAt
        ).congr_deriv (by simp)
    have h2 : HasDerivAt (g ∘ fun s ↦ (s, y)) _ t :=
      (((hasDerivAt_id t).mul_const (dcTilde y)).const_add (cTilde y)).div
        (((hasDerivAt_id t).mul_const (δρ y)).const_add (ρ y)) (hρ_pos t ht y hy).ne'
    rw [h1.unique h2]; dsimp only [chnsQuotDeriv, id_eq]; ring
  have hgrad_dc_eq : ∀ t ∈ B, ∀ x ∈ Ω, ∇ (chnsQuotDeriv cTilde dcTilde ρ δρ t) x =
      dualInv (clmCompInr (fderiv ℝ (fderiv ℝ g) (t, x) ((1 : ℝ), (0 : Space3)))) :=
    fun t ht x hx ↦ by
    have hmem := hU.mem_nhds (Set.mk_mem_prod ht hx)
    have hsymm := (hg_cd.contDiffAt hmem).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
    have heval := ((apply ℝ ℝ ((1 : ℝ), (0 : Space3))).hasFDerivAt.comp (t, x)
      ((hfd1_cd.contDiffAt hmem).differentiableAt one_ne_zero).hasFDerivAt).comp x (hinr t x)
    have hev : chnsQuotDeriv cTilde dcTilde ρ δρ t =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ g (t, y) ((1 : ℝ), (0 : Space3)) :=
      eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hD1_eq t ht y hy).symm
    exact eq_dualInv _ _ fun w ↦ by
      rw [inner_gradient_left, hev.fderiv_eq,
        show (fun y ↦ fderiv ℝ g (t, y) ((1 : ℝ), (0 : Space3))) =
          (⇑(apply ℝ ℝ ((1 : ℝ), (0 : Space3))) ∘ fderiv ℝ g) ∘ fun y ↦ (t, y) from rfl,
        heval.fderiv]; exact hsymm (0, w) (1, 0)
  refine ⟨((dualInv.comp clmCompInr).continuous.comp_continuousOn hfd1_cd.continuousOn).congr
      fun p hp ↦ hgrad_g_eq p.1 hp.1 p.2 hp.2,
    ((dualInv.comp clmCompInr).continuous.comp_continuousOn ((apply ℝ (ℝ × Space3 →L[ℝ] ℝ)
      ((1 : ℝ), (0 : Space3))).continuous.comp_continuousOn
      (hfd1_cd.continuousOn_fderiv_of_isOpen hU le_rfl))).congr
      fun p hp ↦ hgrad_dc_eq p.1 hp.1 p.2 hp.2, fun x hx t ht ↦ ?_, fun y hy ↦ ?_⟩
  · have hfd1_diff := (hfd1_cd.contDiffAt (hU.mem_nhds (Set.mk_mem_prod ht hx))).differentiableAt
      one_ne_zero
    have hcomp : HasDerivAt (fun s ↦ dualInv (clmCompInr (fderiv ℝ g (s, x))))
        (dualInv (clmCompInr (fderiv ℝ (fderiv ℝ g) (t, x) ((1 : ℝ), (0 : Space3))))) t :=
      (((dualInv.comp clmCompInr).hasFDerivAt.comp t (hfd1_diff.hasFDerivAt.comp t
        ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t)))).hasDerivAt
        ).congr_deriv (by simp)
    rw [← hgrad_dc_eq t ht x hx] at hcomp
    exact hcomp.congr_of_eventuallyEq
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦ hgrad_g_eq s hs x hx)
  · have hρ0 : ρ y ≠ 0 := by simpa using (hρ_pos 0 (Metric.mem_ball_self hε₀) y hy).ne'
    dsimp only [chnsQuotDeriv]; simp only [zero_mul, add_zero]; field_simp [hρ0]

/-- Joint topological support of all four components of a variation `δψ : PhaseSpace`. -/
def testSupp (δψ : PhaseSpace) : Set Space3 :=
  tsupport δψ.1 ∪ tsupport δψ.2.1 ∪ tsupport δψ.2.2.1 ∪ tsupport δψ.2.2.2

/-- Compactness, closure, inclusion in `Ω`, and exterior vanishing of `testSupp δψ`. -/
theorem testSupp_spec {Ω : Set Space3} {δψ : PhaseSpace} (hδ : IsTestVariation Ω δψ) :
    IsCompact (testSupp δψ) ∧ IsClosed (testSupp δψ) ∧ testSupp δψ ⊆ Ω ∧
      ∀ x ∉ testSupp δψ, δψ.1 x = 0 ∧ δψ.2.1 x = 0 ∧ δψ.2.2.1 x = 0 ∧ δψ.2.2.2 x = 0 := by
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨_, _, _, _, k1, k2, k3, k4, s1, s2, s3, s4⟩
  exact ⟨((k1.isCompact.union k2.isCompact).union k3.isCompact).union k4.isCompact,
    (((isClosed_tsupport _).union (isClosed_tsupport _)).union (isClosed_tsupport _)).union
      (isClosed_tsupport _), Set.union_subset (Set.union_subset (Set.union_subset s1 s2) s3) s4,
    fun _ hx ↦ ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl (Or.inl (Or.inl h))),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl (Or.inl (Or.inr h))),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl (Or.inr h)),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h)⟩⟩

/-- Existence of a small ball `ball 0 ε₀` preserving positivity of density under a test
variation `δψHat`. -/
theorem pos_density_ball {Ω : Set Space3} {ψHat δψHat : PhaseSpace}
    (hρ_cont : ContinuousOn ψHat.2.1 Ω) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hδ : IsTestVariation Ω δψHat) :
    ∃ ε₀ > 0, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ x ∈ Ω, 0 < (ψHat + ε • δψHat).2.1 x := by
  rcases (isTestVariation_iff Ω δψHat).mp hδ with ⟨_, hd2, _, _, _⟩
  rcases testSupp_spec hδ with ⟨hK, _, hK_sub, hδ_zero⟩
  by_cases hKne : (testSupp δψHat).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne (hρ_cont.mono hK_sub)
    obtain ⟨M, hM⟩ := hK.bddAbove_image hd2.continuous.norm.continuousOn
    let ε₀ := ψHat.2.1 x₀ / (2 * (max M 0 + 1))
    have hρ₀ := hρ x₀ (hK_sub hx₀); have hden : 0 < 2 * (max M 0 + 1) := by positivity
    refine ⟨ε₀, div_pos hρ₀ hden, fun ε hε x hx ↦ ?_⟩
    by_cases hxK : x ∈ testSupp δψHat
    · have hε_le : |ε| ≤ ε₀ := (by simpa [Real.dist_eq] using hε : |ε| < ε₀).le
      have hmul : |ε * δψHat.2.1 x| ≤ ψHat.2.1 x₀ / 2 := by
        rw [abs_mul]
        exact (mul_le_mul hε_le ((hM (Set.mem_image_of_mem _ hxK)).trans (le_add_of_le_of_nonneg
          (le_max_left M 0) zero_le_one)) (abs_nonneg _) (div_pos hρ₀ hden).le).trans_eq
          (by dsimp [ε₀]; field_simp [hden.ne'])
      have hle : ψHat.2.1 x₀ ≤ ψHat.2.1 x := hmin hxK
      have hmul1 := (abs_le.mp hmul).1
      change 0 < ψHat.2.1 x + ε * δψHat.2.1 x; linarith
    · simpa [(hδ_zero x hxK).2.1] using hρ x hx
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, one_pos, fun _ _ x hx ↦
      by simpa [(hδ_zero x (by rw [hKne]; exact Set.notMem_empty x)).2.1] using hρ x hx⟩

/-- Capillary energy/entropy density `(ρ^a / 2) λ Γ²(∇(c̃ / ρ))`. -/
def chnsCapillaryDensity (a lam : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace) (x : Space3) : ℝ :=
  (ψ.2.1 x ^ a / 2) * lam * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2

@[simp, grind =]
theorem chnsCapillaryDensity_apply (a lam : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace) (x : Space3) :
    chnsCapillaryDensity a lam Γ ψ x =
      (ψ.2.1 x ^ a / 2) * lam * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2 := by rfl

/-- Capillary functional `∫_Ω (ρ^a / 2) λ Γ²(∇(c̃ / ρ))`. -/
def chnsCapillaryFunctional (a lam : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3) (ψ : PhaseSpace) : ℝ :=
  ∫ x in Ω, chnsCapillaryDensity a lam Γ ψ x

theorem chnsCapillaryFunctional_def (a lam : ℝ) (Γ : Space3 → ℝ) (Ω : Set Space3)
    (ψ : PhaseSpace) :
    chnsCapillaryFunctional a lam Γ Ω ψ = ∫ x in Ω, chnsCapillaryDensity a lam Γ ψ x := by rfl

/-- Variational derivative of `chnsCapillaryFunctional`. -/
def chnsCapillaryDeriv (a lam : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace) : PhaseSpace :=
  (0, fun x ↦ (a / 2) * ψ.2.1 x ^ (a - 1) * lam * Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2 +
      (ψ.2.2.1 x / ψ.2.1 x ^ 2) * TauCeti.PDE.divVec (fun y ↦ (ψ.2.1 y ^ a * lam *
        Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) • ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) x,
   fun x ↦ -(1 / ψ.2.1 x) * TauCeti.PDE.divVec (fun y ↦ (ψ.2.1 y ^ a * lam *
     Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) • ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) x, 0)

@[simp, grind =]
theorem chnsCapillaryDeriv_apply (a lam : ℝ) (Γ : Space3 → ℝ) (ψ : PhaseSpace) :
    chnsCapillaryDeriv a lam Γ ψ = (0, fun x ↦ (a / 2) * ψ.2.1 x ^ (a - 1) * lam *
        Γ (∇ (fun y ↦ ψ.2.2.1 y / ψ.2.1 y) x) ^ 2 + (ψ.2.2.1 x / ψ.2.1 x ^ 2) *
        TauCeti.PDE.divVec (fun y ↦ (ψ.2.1 y ^ a * lam *
          Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
          ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) x,
      fun x ↦ -(1 / ψ.2.1 x) * TauCeti.PDE.divVec (fun y ↦ (ψ.2.1 y ^ a * lam *
        Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) •
        ∇ Γ (∇ (fun z ↦ ψ.2.2.1 z / ψ.2.1 z) y)) x, 0) := by rfl

/-- Pointwise `t`-derivative of `chnsCapillaryDensity a lam Γ (ψHat + t • δψHat) x`. -/
def chnsCapillaryPerturbDeriv (a lam : ℝ) (Γ : Space3 → ℝ) (ψHat δψHat : PhaseSpace)
    (t : ℝ) (x : Space3) : ℝ :=
  (a / 2) * (ψHat.2.1 x + t * δψHat.2.1 x) ^ (a - 1) * lam *
      Γ (∇ (chnsQuot ψHat.2.2.1 δψHat.2.2.1 ψHat.2.1 δψHat.2.1 t) x) ^ 2 * δψHat.2.1 x +
    ((ψHat.2.1 x + t * δψHat.2.1 x) ^ a * lam) *
      ⟪∇ (fun p ↦ (1 / 2 : ℝ) * Γ p ^ 2)
          (∇ (chnsQuot ψHat.2.2.1 δψHat.2.2.1 ψHat.2.1 δψHat.2.1 t) x),
        ∇ (chnsQuotDeriv ψHat.2.2.1 δψHat.2.2.1 ψHat.2.1 δψHat.2.1 t) x⟫

/-- Regularity, support, and Schwarz derivative package for `chnsCapillaryDensity` along a
test curve `ψHat + t • δψHat`. -/
theorem chnsCapillary_perturbation_data {a lam : ℝ} {Γ : Space3 → ℝ} {Ω : Set Space3}
    (hΩ : IsOpen Ω) {ψHat δψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hδ : IsTestVariation Ω δψHat) :
    ∃ ε₀ > 0, (∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ x ∈ Ω, 0 < (ψHat + ε • δψHat).2.1 x) ∧
      (∀ x ∈ Ω, chnsCapillaryPerturbDeriv a lam Γ ψHat δψHat 0 x =
        (a / 2) * ψHat.2.1 x ^ (a - 1) * lam *
          Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) ^ 2 * δψHat.2.1 x +
        (ψHat.2.1 x ^ a * lam) * ⟪Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x) •
          ∇ Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x),
          ∇ (fun y ↦ δψHat.2.2.1 y / ψHat.2.1 y -
            (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * δψHat.2.1 y) x⟫) ∧
      (∀ ε : ℝ, ∀ x ∉ testSupp δψHat,
        chnsCapillaryDensity a lam Γ (ψHat + ε • δψHat) x =
          chnsCapillaryDensity a lam Γ ψHat x) ∧
      (∀ x ∉ testSupp δψHat, chnsCapillaryPerturbDeriv a lam Γ ψHat δψHat 0 x = 0) ∧
      ContinuousOn (fun p : ℝ × Space3 ↦ chnsCapillaryDensity a lam Γ (ψHat + p.1 • δψHat) p.2)
        (Metric.ball (0 : ℝ) ε₀ ×ˢ Ω) ∧
      ContinuousOn (fun p : ℝ × Space3 ↦ chnsCapillaryPerturbDeriv a lam Γ ψHat δψHat p.1 p.2)
        (Metric.ball (0 : ℝ) ε₀ ×ˢ Ω) ∧
      (∀ x ∈ testSupp δψHat, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, HasDerivAt
        (fun t ↦ chnsCapillaryDensity a lam Γ (ψHat + t • δψHat) x)
        (chnsCapillaryPerturbDeriv a lam Γ ψHat δψHat ε x) ε) := by
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, _⟩
  rcases (isTestVariation_iff Ω δψHat).mp hδ with ⟨_, hd2, hd3, _, _⟩
  rcases testSupp_spec hδ with ⟨_, hKc, hK_sub, hδ_zero⟩
  rcases pos_density_ball hρ_cd.continuousOn hρ hδ with ⟨ε₀, hε₀, hpos⟩
  have hpos' : ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ x ∈ Ω, 0 < ψHat.2.1 x + ε * δψHat.2.1 x :=
    fun ε hε x hx ↦ by simpa using hpos ε hε x hx
  rcases schwarz_quotient_grad_setup hΩ hρ_cd hc_cd hd2 hd3 hε₀ hpos' with
    ⟨hgrad_g, hgrad_dc, hgrad_deriv, hdc0⟩
  let q := chnsQuot ψHat.2.2.1 δψHat.2.2.1 ψHat.2.1 δψHat.2.1
  let q' := chnsQuotDeriv ψHat.2.2.1 δψHat.2.2.1 ψHat.2.1 δψHat.2.1
  have hΓ_sq := (isAnisotropyFunction_iff Γ).mp hΓ |>.2.1
  let U := Metric.ball (0 : ℝ) ε₀ ×ˢ Ω
  have hbase_U : ContDiffOn ℝ 1 (fun p : ℝ × Space3 ↦ ψHat.2.1 p.2 + p.1 * δψHat.2.1 p.2) U :=
    ((hρ_cd.of_le (by norm_num)).comp contDiffOn_snd fun p (hp : p ∈ U) ↦ hp.2).add
      (contDiffOn_fst.mul ((hd2.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp
        contDiff_snd).contDiffOn)
  have hposU : ∀ p ∈ U, ψHat.2.1 p.2 + p.1 * δψHat.2.1 p.2 ≠ 0 :=
    fun p hp ↦ (hpos' p.1 hp.1 p.2 hp.2).ne'
  have hrpow_a1 := (ContDiffOn.rpow_const_of_ne hbase_U hposU (p := a - 1)).continuousOn
  have hrpow_a := (ContDiffOn.rpow_const_of_ne hbase_U hposU (p := a)).continuousOn
  let gradH : Space3 → Space3 := fun q ↦ ∇ (fun p ↦ (1 / 2 : ℝ) * Γ p ^ 2) q
  have hgradH_cont : Continuous gradH := (contDiffOn_univ.mp (contDiffOn_gradient (k := 1)
    isOpen_univ (contDiff_const.mul hΓ_sq).contDiffOn) : ContDiff ℝ 1 gradH).continuous
  refine ⟨ε₀, hε₀, hpos, fun x hx ↦ ?_, fun ε x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_,
    fun x hx ε hε ↦ ?_⟩
  · have hg0 : q 0 = fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y := by ext y; simp [q, chnsQuot]
    dsimp only [chnsCapillaryPerturbDeriv]
    rw [zero_mul, add_zero, show chnsQuot ψHat.2.2.1 δψHat.2.2.1 ψHat.2.1 δψHat.2.1 0 = q 0
      from rfl, hg0, gradient_congr_eventuallyEq (eventually_of_mem (hΩ.mem_nhds hx) hdc0),
      hΓ.gradient_half_sq_eq]
  · have hev : (fun y ↦ (ψHat + ε • δψHat).2.2.1 y / (ψHat + ε • δψHat).2.1 y) =ᶠ[𝓝 x]
        fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y := eventually_of_mem (hKc.isOpen_compl.mem_nhds hx)
      fun y hy ↦ by have hz := hδ_zero y hy; simp [hz.2.1, hz.2.2.1]
    rw [chnsCapillaryDensity_apply, chnsCapillaryDensity_apply, gradient_congr_eventuallyEq hev]
    simp [(hδ_zero x hx).2.1]
  · have hev : q' 0 =ᶠ[𝓝 x] 0 := eventually_of_mem (hKc.isOpen_compl.mem_nhds hx)
      fun y hy ↦ by have hz := hδ_zero y hy; simp [q', chnsQuotDeriv, hz.2.1, hz.2.2.1]
    have hg0 : ∇ (q' 0) x = 0 := by
      rw [gradient_congr_eventuallyEq hev]; exact ext_inner_right ℝ fun _ ↦ by simp
    dsimp only [chnsCapillaryPerturbDeriv]
    rw [(hδ_zero x hx).2.1, show chnsQuotDeriv ψHat.2.2.1 δψHat.2.2.1 ψHat.2.1 δψHat.2.1 0 = q' 0
      from rfl, hg0, inner_zero_right, mul_zero, mul_zero, add_zero]
  · exact (((hrpow_a.div_const 2).mul continuousOn_const).mul
      (hΓ_sq.continuous.comp_continuousOn hgrad_g)).congr fun p _ ↦ by
      simp [chnsCapillaryDensity_apply]; rfl
  · exact (((((continuousOn_const.mul hrpow_a1).mul continuousOn_const).mul
        (hΓ_sq.continuous.comp_continuousOn hgrad_g)).mul
      (hd2.continuous.comp continuous_snd).continuousOn).add ((hrpow_a.mul continuousOn_const).mul
        ((hgradH_cont.comp_continuousOn hgrad_g).inner hgrad_dc))).congr fun p _ ↦ by
      simp [chnsCapillaryPerturbDeriv, gradH]; rfl
  · have hxΩ := hK_sub hx
    have hlin : HasDerivAt (fun t ↦ ψHat.2.1 x + t * δψHat.2.1 x) (δψHat.2.1 x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (δψHat.2.1 x)).const_add (ψHat.2.1 x)
    have hhalf_d : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Γ (∇ (q t) x) ^ 2)
        ⟪gradH (∇ (q ε) x), ∇ (q' ε) x⟫ ε :=
      ((((contDiff_const.mul hΓ_sq).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt ε
        (hgrad_deriv x hxΩ ε hε)).congr_deriv (by rw [← inner_gradient_left])
    have hprod := ((hlin.rpow_const (p := a) (Or.inl (hpos' ε hε x hxΩ).ne')).const_mul lam).mul
      hhalf_d
    rw [show ((fun y ↦ lam * (ψHat.2.1 x + y * δψHat.2.1 x) ^ a) * fun t ↦ (1 / 2 : ℝ) *
        Γ (∇ (q t) x) ^ 2) = fun t ↦ chnsCapillaryDensity a lam Γ (ψHat + t • δψHat) x from
      funext fun t ↦ by dsimp only [Pi.mul_apply]; rw [chnsCapillaryDensity_apply, show q t =
        fun y ↦ (ψHat + t • δψHat).2.2.1 y / (ψHat + t • δψHat).2.1 y from by
          ext y; simp [q, chnsQuot]]; simp; ring] at hprod
    exact hprod.congr_deriv (by dsimp only [chnsCapillaryPerturbDeriv, gradH, q, q']; ring)

/-- Variational derivative of `chnsCapillaryFunctional` on open `Ω`. -/
theorem hasVariationalDerivOn_chnsCapillaryFunctional {a lam : ℝ} {Γ : Space3 → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψ : PhaseSpace} (hψ : SmoothPhaseFieldOn 2 Ω ψ)
    (hρ : ∀ x ∈ Ω, 0 < ψ.2.1 x) (hΓ : IsAnisotropyFunction Γ)
    (hint : IntegrableOn (chnsCapillaryDensity a lam Γ ψ) Ω volume) :
    HasVariationalDerivOn Ω (chnsCapillaryFunctional a lam Γ Ω) ψ
      (chnsCapillaryDeriv a lam Γ ψ) := by
  have h01 : ContinuousPhaseFieldOn Ω (0, 0, 0, (1 : Space3 → ℝ)) :=
    (continuousPhaseFieldOn_iff Ω _).mpr
      ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩
  rcases (continuousPhaseFieldOn_iff Ω _).mp (continuousPhaseFieldOn_chnsPullbackDeriv
    (a := a) (lam_s := lam) hΩ hψ hρ h01 (contDiffOn_const (c := (1 : ℝ))) hΓ) with
    ⟨_, hpb2, hpb3, _⟩
  have hcont : ContinuousPhaseFieldOn Ω (chnsCapillaryDeriv a lam Γ ψ) :=
    (continuousPhaseFieldOn_iff Ω _).mpr ⟨continuousOn_const, hpb2.congr fun _ _ ↦ by
      simp [chnsCapillaryDeriv_apply, chnsPullbackDeriv_apply], hpb3.congr fun _ _ ↦ by
      simp [chnsCapillaryDeriv_apply, chnsPullbackDeriv_apply], continuousOn_const⟩
  rw [hasVariationalDerivOn_iff]; refine ⟨hcont, fun δψ hδ ↦ ?_⟩
  rcases chnsCapillary_perturbation_data (a := a) (lam := lam) hΩ hψ hρ hΓ hδ with
    ⟨ε₀, hε₀, _, h0_eq, hsupp, hsupp', hcont_ball, hcont'_ball, hderiv⟩
  rcases testSupp_spec hδ with ⟨hK, hKc, hK_sub, _⟩
  have hda := hasDerivAt_integral_sub_of_compact_support hΩ hK hKc hK_sub
    (hint.congr_fun (fun _ _ ↦ by simp) hΩ.measurableSet)
    (fun ε x hx ↦ by simpa using hsupp ε x hx.2) (fun x hx ↦ hsupp' x hx.2) hε₀
    (fun ε hε ↦ continuousOn_slice hcont_ball hε)
    (hcont'_ball.mono (Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) hK_sub)) hderiv
  have hpb_eq := l2Pairing_chnsPullbackDeriv_eq (a := a) (lam_s := lam) hΩ hψ hρ h01
    (contDiffOn_const (c := (1 : ℝ))) hΓ hδ
  have heq : chnsPullbackDeriv a lam Γ ψ (0, 0, 0, 1) =
      chnsCapillaryDeriv a lam Γ ψ + (0, 0, 0, 1) := by
    ext x <;> simp [chnsPullbackDeriv_apply, chnsCapillaryDeriv_apply]
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨_, _, _, hd4, _, _, _, hk4, _, _, _, _⟩
  rw [heq, l2Pairing_add_left hΩ hcont h01 hδ] at hpb_eq
  simp only [l2Pairing_def, Pi.zero_apply, inner_zero_left, zero_mul, zero_add, Pi.one_apply,
    one_mul] at hpb_eq
  rw [setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ show (chnsCoordPushforwardVariation a
      lam Γ ψ δψ).2.2.2 x = δψ.2.2.2 x + chnsCapillaryPerturbDeriv a lam Γ ψ δψ 0 x from by
      rw [chnsCoordPushforwardVariation_apply]; dsimp only; rw [add_assoc, ← h0_eq x hx],
    integral_add (hd4.continuous.integrable_of_hasCompactSupport hk4).integrableOn
      (integrableOn_of_compact_subset hΩ hK hKc hK_sub
        (continuousOn_slice hcont'_ball (Metric.mem_ball_self hε₀)) hsupp')] at hpb_eq
  rwa [show ∫ x in Ω, chnsCapillaryPerturbDeriv a lam Γ ψ δψ 0 x =
    l2Pairing Ω (chnsCapillaryDeriv a lam Γ ψ) δψ from by rw [l2Pairing_def]; linarith] at hda

end

end Papers.arxiv_2402_11116
