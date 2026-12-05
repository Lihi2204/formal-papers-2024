module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Martinić-Bilać, S. Meljanac, S. Mignemi,
   "Realizations and star-product of doubly $\kappa$-deformed Yang models", arXiv:2404.01792
   (v1), https://arxiv.org/abs/2404.01792v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01792.HeisenbergAlgebra
public import PaperLib.RingTheory.WeylAlgebra.DuhamelSymmetrization
public import PaperLib.Geometry.ScatteringDiagram.TruncatedEnveloping
public import TauCeti.RingTheory.Nilpotent.Log
public import TauCeti.Algebra.Lie.UniversalEnveloping.HopfAlgebra
public import Mathlib.Algebra.DualNumber

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Coproduct, Deformed Momentum Addition, and Exact Weyl Star Product

Formalization of Section 4 (lines 424–446, 461–470) of Martinić-Bilać, Meljanac, and Mignemi,
"Realizations and star-product of doubly $\kappa$-deformed Yang models" (`arXiv:2404.01792v1`),
under standard Lean axioms.

## Main declarations

- First-order deformed addition `deformedAddParam`, `deformedAdd1`, congruence, mod-$O(\lambda^2)$
  associativity via `DualNumber`, untruncated non-associativity witness, and $3$-truncated BCH
  derivation (`log_exp_mul_exp_trunc3`, `log_exp_mul_exp_trunc3_so15g`, `exp_mul_exp_trunc3_so15g`).
- First-order coproduct `deltaZero`, `deltaKParam`, `deltaK`, congruence, mod-$O(\lambda^2)$
  coassociativity, untruncated non-coassociativity in `WeylAlgebra ℂ Pair6`, trivial antipode
  identities, and all-order cocommutative Hopf algebra structure on `U(so(1,5; g))`.
- All-order associative Weyl star product `weylStarMul` on `MvPolynomial Pair6 R`, degree-$< 3$
  comparison via `TruncatedEnveloping R L 3`, and $O(\lambda^2)$ plane-wave associativity.
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Constructive invertibility of `2` in `DualNumber R` lifted from `Invertible (2 : R)`. -/
@[instance_reducible]
def invertibleTwoDual (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Invertible (2 : DualNumber R) where
  invOf := algebraMap R (DualNumber R) (⅟(2 : R))
  invOf_mul_self := by
    rw [← map_ofNat (algebraMap R (DualNumber R)) 2, ← map_mul, invOf_mul_self, map_one]
  mul_invOf_self := by
    rw [← map_ofNat (algebraMap R (DualNumber R)) 2, ← map_mul, mul_invOf_self, map_one]

attribute [local instance 100] invertibleTwoDual

/-! ### 1. First-order deformed addition $\mathcal{D}^{\mu\nu}(s,t)$ and BCH derivation -/

section DeformedAddition

/-- Parametric first-order deformed momentum addition with scalar deformation parameter `lam`. -/
def deformedAddParam {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (lam : R) (s t : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : A :=
  s μ ν + t μ ν - (lam * ⅟(2 : R)) • ∑ α : Fin 6,
    (s μ α * lowerSecondIndex g t ν α - s ν α * lowerSecondIndex g t μ α)

theorem deformedAddParam_def {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (lam : R) (s t : Fin 6 → Fin 6 → A) :
    deformedAddParam g lam s t = fun μ ν => s μ ν + t μ ν - (lam * ⅟(2 : R)) •
      ∑ α : Fin 6, (s μ α * lowerSecondIndex g t ν α - s ν α * lowerSecondIndex g t μ α) := by
  funext μ ν; rw [deformedAddParam]

@[simp]
theorem deformedAddParam_apply {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (lam : R) (s t : Fin 6 → Fin 6 → A)
    (μ ν : Fin 6) :
    deformedAddParam g lam s t μ ν = s μ ν + t μ ν - (lam * ⅟(2 : R)) • ∑ α : Fin 6,
      (s μ α * lowerSecondIndex g t ν α - s ν α * lowerSecondIndex g t μ α) := by
  rw [deformedAddParam]

/-- Deformed momentum addition at unit coupling $\lambda = 1$. -/
abbrev deformedAdd1 {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (s t : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : A :=
  deformedAddParam g 1 s t μ ν

theorem deformedAdd1_def {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (s t : Fin 6 → Fin 6 → A) :
    deformedAdd1 g s t = deformedAddParam g 1 s t := rfl

theorem deformedAddParam_antisymm {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (lam : R) {s t : Fin 6 → Fin 6 → A}
    (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ) (ht : ∀ μ ν : Fin 6, t μ ν = -t ν μ)
    (μ ν : Fin 6) :
    deformedAddParam g lam s t μ ν = -deformedAddParam g lam s t ν μ := by
  simp only [deformedAddParam_apply]
  rw [hs μ ν, ht μ ν, show ∑ α : Fin 6, (s μ α * lowerSecondIndex g t ν α -
      s ν α * lowerSecondIndex g t μ α) =
      -(∑ α : Fin 6, (s ν α * lowerSecondIndex g t μ α - s μ α * lowerSecondIndex g t ν α)) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ => by abel]
  rw [smul_neg]; abel

theorem deformedAddParam_diag {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (lam : R) {s t : Fin 6 → Fin 6 → A}
    (hs : ∀ μ : Fin 6, s μ μ = 0) (ht : ∀ μ : Fin 6, t μ μ = 0) (μ : Fin 6) :
    deformedAddParam g lam s t μ μ = 0 := by
  simp [hs μ, ht μ]

private theorem lowerSecondIndex_congruence {R A : Type*} [CommRing R] [AddCommMonoid A]
    [Module R A] (S SInv : Matrix (Fin 6) (Fin 6) R) (hSS' : SInv * S = 1)
    {η g : Matrix (Fin 6) (Fin 6) R} (hg : g = S * η * Sᵀ) (t₀ : Fin 6 → Fin 6 → A)
    (ν α : Fin 6) :
    lowerSecondIndex g (congruentGen SInvᵀ t₀) ν α =
      ∑ γ : Fin 6, ∑ q : Fin 6, (SInv γ ν * S α q) • lowerSecondIndex η t₀ γ q := by
  have hSg : SInv * g = η * Sᵀ := by
    rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS', Matrix.one_mul]
  have hτ : ∀ δ : Fin 6, ∑ τ : Fin 6, SInv δ τ * g τ α = ∑ q : Fin 6, η δ q * S α q := by
    intro δ; simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hSg δ) α
  simp only [lowerSecondIndex_apply, congruentGen_def, Matrix.transpose_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_comm]
  calc
    (∑ δ : Fin 6, ∑ τ : Fin 6, (g τ α * (SInv γ ν * SInv δ τ)) • t₀ γ δ)
      = ∑ δ : Fin 6, (SInv γ ν * ∑ τ : Fin 6, SInv δ τ * g τ α) • t₀ γ δ := by
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [← Finset.sum_smul]; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by ring
    _ = ∑ δ : Fin 6, ∑ q : Fin 6, (SInv γ ν * S α q) • η δ q • t₀ γ δ := by
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [hτ δ, Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun q _ => by rw [smul_smul]; congr 1; ring
    _ = ∑ q : Fin 6, (SInv γ ν * S α q) • ∑ δ : Fin 6, η δ q • t₀ γ δ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => (Finset.smul_sum ..).symm
    _ = ∑ q : Fin 6, ∑ δ : Fin 6, (SInv γ ν * S α q * η δ q) • t₀ γ δ := by
        simp only [Finset.smul_sum, smul_smul]

private theorem sum_congruence_prod {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S SInv : Matrix (Fin 6) (Fin 6) R) (hSS' : SInv * S = 1)
    {η g : Matrix (Fin 6) (Fin 6) R} (hg : g = S * η * Sᵀ) (s₀ t₀ : Fin 6 → Fin 6 → A)
    (μ ν : Fin 6) :
    ∑ α : Fin 6, congruentGen SInvᵀ s₀ μ α * lowerSecondIndex g (congruentGen SInvᵀ t₀) ν α =
      congruentGen SInvᵀ (fun a c => ∑ b : Fin 6, s₀ a b * lowerSecondIndex η t₀ c b) μ ν := by
  simp_rw [lowerSecondIndex_congruence S SInv hSS' hg t₀]
  have hmul : ∀ b q : Fin 6, (∑ α : Fin 6, SInv b α * S α q) = if b = q then 1 else 0 := by
    intro b q; simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hSS' b) q
  have hstep : ∀ α : Fin 6,
      congruentGen SInvᵀ s₀ μ α *
        (∑ c : Fin 6, ∑ q : Fin 6, (SInv c ν * S α q) • lowerSecondIndex η t₀ c q) =
      ∑ a : Fin 6, ∑ c : Fin 6, ∑ b : Fin 6, ∑ q : Fin 6,
        ((SInv a μ * SInv c ν) * (SInv b α * S α q)) • (s₀ a b * lowerSecondIndex η t₀ c q) := by
    intro α
    rw [congruentGen_def]
    simp only [Matrix.transpose_apply, Finset.sum_mul, Algebra.smul_mul_assoc]
    simp only [Finset.mul_sum, Algebra.mul_smul_comm, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1; ring
  have hinner : ∀ a c b : Fin 6,
      (∑ α : Fin 6, ∑ q : Fin 6,
        ((SInv a μ * SInv c ν) * (SInv b α * S α q)) • (s₀ a b * lowerSecondIndex η t₀ c q)) =
      (SInv a μ * SInv c ν) • (s₀ a b * lowerSecondIndex η t₀ c b) := by
    intro a c b
    rw [Finset.sum_comm]
    calc
      (∑ q : Fin 6, ∑ α : Fin 6,
          ((SInv a μ * SInv c ν) * (SInv b α * S α q)) • (s₀ a b * lowerSecondIndex η t₀ c q))
        = ∑ q : Fin 6, ((SInv a μ * SInv c ν) * ∑ α : Fin 6, SInv b α * S α q) •
            (s₀ a b * lowerSecondIndex η t₀ c q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_smul, ← Finset.mul_sum]
      _ = ∑ q : Fin 6, (if b = q then (SInv a μ * SInv c ν) •
            (s₀ a b * lowerSecondIndex η t₀ c q) else 0) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hmul b q]; split_ifs <;> simp
      _ = (SInv a μ * SInv c ν) • (s₀ a b * lowerSecondIndex η t₀ c b) := by
          simp
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  simp only [Matrix.transpose_apply]
  have hpull : (∑ b : Fin 6, ∑ α : Fin 6, ∑ q : Fin 6,
      ((SInv a μ * SInv c ν) * (SInv b α * S α q)) • (s₀ a b * lowerSecondIndex η t₀ c q)) =
      ∑ b : Fin 6, (SInv a μ * SInv c ν) • (s₀ a b * lowerSecondIndex η t₀ c b) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    exact hinner a c b
  rw [hpull, ← Finset.smul_sum]

private theorem congruentGen_add {R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A]
    (M : Matrix (Fin 6) (Fin 6) R) (f g : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    congruentGen M (fun a b => f a b + g a b) μ ν =
      congruentGen M f μ ν + congruentGen M g μ ν := by
  simp [congruentGen_def, smul_add, Finset.sum_add_distrib]

private theorem congruentGen_sub {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (M : Matrix (Fin 6) (Fin 6) R) (f g : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    congruentGen M (fun a b => f a b - g a b) μ ν =
      congruentGen M f μ ν - congruentGen M g μ ν := by
  simp [congruentGen_def, smul_sub, Finset.sum_sub_distrib]

private theorem congruentGen_smul {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (M : Matrix (Fin 6) (Fin 6) R) (c : R) (f : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    congruentGen M (fun a b => c • f a b) μ ν = c • congruentGen M f μ ν := by
  simp only [congruentGen_def, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm c]

private theorem congruentGen_swap {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (M : Matrix (Fin 6) (Fin 6) R) (f : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    congruentGen M (fun a b => f b a) μ ν = congruentGen M f ν μ := by
  simp only [congruentGen_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- Congruence pushforward of `deformedAddParam`. -/
theorem deformedAddParam_congruence {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (S SInv : Matrix (Fin 6) (Fin 6) R) (hSS' : SInv * S = 1)
    {η g : Matrix (Fin 6) (Fin 6) R} (hg : g = S * η * Sᵀ) (lam : R)
    (s₀ t₀ : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    deformedAddParam g lam (congruentGen SInvᵀ s₀) (congruentGen SInvᵀ t₀) μ ν =
      congruentGen SInvᵀ (deformedAddParam η lam s₀ t₀) μ ν := by
  simp only [deformedAddParam_apply, Finset.sum_sub_distrib]
  rw [sum_congruence_prod S SInv hSS' hg s₀ t₀ μ ν,
    sum_congruence_prod S SInv hSS' hg s₀ t₀ ν μ,
    ← congruentGen_swap SInvᵀ _ μ ν, ← congruentGen_sub SInvᵀ _ _ μ ν,
    ← congruentGen_smul SInvᵀ _ _ μ ν, ← congruentGen_add SInvᵀ s₀ t₀ μ ν,
    ← congruentGen_sub SInvᵀ _ _ μ ν]
  refine congrFun (congrFun (congrArg (congruentGen SInvᵀ) ?_) μ) ν
  funext a b; simp [Finset.sum_sub_distrib]

/-- Congruence pushforward of `deformedAdd1` at unit coupling. -/
theorem deformedAdd1_congruence {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (S SInv : Matrix (Fin 6) (Fin 6) R) (hSS' : SInv * S = 1)
    {η g : Matrix (Fin 6) (Fin 6) R} (hg : g = S * η * Sᵀ)
    (s₀ t₀ : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    deformedAdd1 g (congruentGen SInvᵀ s₀) (congruentGen SInvᵀ t₀) μ ν =
      congruentGen SInvᵀ (deformedAdd1 η s₀ t₀) μ ν :=
  deformedAddParam_congruence S SInv hSS' hg 1 s₀ t₀ μ ν

private def deformBracket {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (s t : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : A :=
  ∑ α : Fin 6, (s μ α * lowerSecondIndex g t ν α - s ν α * lowerSecondIndex g t μ α)

private theorem deformBracket_add_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (s₁ s₂ t : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    deformBracket g (fun a b => s₁ a b + s₂ a b) t μ ν =
      deformBracket g s₁ t μ ν + deformBracket g s₂ t μ ν := by
  simp only [deformBracket, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by abel

private theorem deformBracket_add_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (s t₁ t₂ : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    deformBracket g s (fun a b => t₁ a b + t₂ a b) μ ν =
      deformBracket g s t₁ μ ν + deformBracket g s t₂ μ ν := by
  simp only [deformBracket, lowerSecondIndex_apply, smul_add, Finset.sum_add_distrib, mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by abel

private theorem deformBracket_smul_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (c : R) (s t : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    deformBracket g (fun a b => c • s a b) t μ ν = c • deformBracket g s t μ ν := by
  simp only [deformBracket, Algebra.smul_mul_assoc, ← smul_sub, ← Finset.smul_sum]

private theorem deformBracket_smul_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (c : R) (s t : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    deformBracket g s (fun a b => c • t a b) μ ν = c • deformBracket g s t μ ν := by
  simp only [deformBracket, lowerSecondIndex_apply, smul_comm _ c, ← Finset.smul_sum,
    Algebra.mul_smul_comm, ← smul_sub]

/-- First-order associativity of `deformedAddParam` at $\lambda = \varepsilon$ over
`DualNumber R` ($\varepsilon^2 = 0$), holding in any `DualNumber R`-algebra `A`. -/
theorem deformedAddParam_assoc_dual {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [Ring A] [Algebra (DualNumber R) A] (g : Matrix (Fin 6) (Fin 6) (DualNumber R))
    (s t u : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    deformedAddParam g DualNumber.eps (deformedAddParam g DualNumber.eps s t) u μ ν =
      deformedAddParam g DualNumber.eps s (deformedAddParam g DualNumber.eps t u) μ ν := by
  let c : DualNumber R := DualNumber.eps * ⅟(2 : DualNumber R)
  have hc2 : c * c = 0 := by
    calc c * c = (DualNumber.eps * DualNumber.eps) *
        (⅟(2 : DualNumber R) * ⅟(2 : DualNumber R)) := by ring
      _ = 0 := by rw [DualNumber.eps_mul_eps, zero_mul]
  have heq : ∀ x y : Fin 6 → Fin 6 → A,
      deformedAddParam g DualNumber.eps x y =
        fun a b => x a b + y a b - c • deformBracket g x y a b :=
    fun _ _ => rfl
  rw [heq _ u, heq s t, heq s _, heq t u]
  dsimp only
  have hl : deformBracket g (fun a b => s a b + t a b - c • deformBracket g s t a b) u μ ν =
      deformBracket g s u μ ν + deformBracket g t u μ ν -
        c • deformBracket g (deformBracket g s t) u μ ν := by
    simp only [sub_eq_add_neg, deformBracket_add_left]
    rw [show (fun a b => -(c • deformBracket g s t a b)) =
        (fun a b => (-c) • deformBracket g s t a b) by funext a b; exact (neg_smul c _).symm,
      deformBracket_smul_left, neg_smul]
  have hr : deformBracket g s (fun a b => t a b + u a b - c • deformBracket g t u a b) μ ν =
      deformBracket g s t μ ν + deformBracket g s u μ ν -
        c • deformBracket g s (deformBracket g t u) μ ν := by
    simp only [sub_eq_add_neg, deformBracket_add_right]
    rw [show (fun a b => -(c • deformBracket g t u a b)) =
        (fun a b => (-c) • deformBracket g t u a b) by funext a b; exact (neg_smul c _).symm,
      deformBracket_smul_right, neg_smul]
  rw [hl, hr]
  simp only [smul_sub, smul_add, smul_smul, hc2, zero_smul]
  module

/-- First-order associativity of `deformedAddParam` for scalar matrices lifted to
`DualNumber R`. -/
theorem deformedAddParam_assoc_mod_sq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (s t u : Fin 6 → Fin 6 → R) (μ ν : Fin 6) :
    let gD := g.map (algebraMap R (DualNumber R))
    let sD := fun a b : Fin 6 => (algebraMap R (DualNumber R) (s a b))
    let tD := fun a b : Fin 6 => (algebraMap R (DualNumber R) (t a b))
    let uD := fun a b : Fin 6 => (algebraMap R (DualNumber R) (u a b))
    deformedAddParam gD DualNumber.eps (deformedAddParam gD DualNumber.eps sD tD) uD μ ν =
      deformedAddParam gD DualNumber.eps sD (deformedAddParam gD DualNumber.eps tD uD) μ ν :=
  deformedAddParam_assoc_dual (g.map (algebraMap R (DualNumber R))) _ _ _ μ ν

/-- Explicit counterexample over $\mathbb{Q}$ showing `deformedAdd1` is not associative without
$O(\lambda^2)$ truncation. -/
theorem deformedAdd1_not_assoc_untruncated :
    let E12 : Fin 6 → Fin 6 → ℚ := fun μ ν =>
      if μ = 1 ∧ ν = 2 then 1 else if μ = 2 ∧ ν = 1 then -1 else 0
    let E23 : Fin 6 → Fin 6 → ℚ := fun μ ν =>
      if μ = 2 ∧ ν = 3 then 1 else if μ = 3 ∧ ν = 2 then -1 else 0
    deformedAdd1 (eta6 ℚ) (deformedAdd1 (eta6 ℚ) E12 E12) E23 2 3 ≠
      deformedAdd1 (eta6 ℚ) E12 (deformedAdd1 (eta6 ℚ) E12 E23) 2 3 := by
  intro E12 E23 h
  have hv : deformedAdd1 (eta6 ℚ) (deformedAdd1 (eta6 ℚ) E12 E12) E23 2 3 =
      deformedAdd1 (eta6 ℚ) E12 (deformedAdd1 (eta6 ℚ) E12 E23) 2 3 := h
  simp only [deformedAddParam_apply, lowerSecondIndex_apply, Fin.sum_univ_six, E12, E23] at hv
  norm_num at hv

/-- Order-$3$ Baker–Campbell–Hausdorff formula in `TauCeti.TruncatedEnveloping R L 3` for any
Lie algebra `L` over a commutative $\mathbb{Q}$-algebra `R`. -/
theorem log_exp_mul_exp_trunc3 {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L]
    [LieAlgebra R L] (x y : L) :
    let π₃ := TauCeti.truncatedEnvelopingLieHom R L 3
    IsNilpotent.log (IsNilpotent.exp (π₃ x) * IsNilpotent.exp (π₃ y)) =
      π₃ (x + y + algebraMap ℚ R (1 / 2 : ℚ) • ⁅x, y⁆) := by
  intro π₃
  let a := π₃ x
  let b := π₃ y
  let I := TauCeti.truncatedAugIdeal R L 3
  have haI : a ∈ I := TauCeti.truncatedEnvelopingLieHom_mem_truncatedAugIdeal R L 3 x
  have hbI : b ∈ I := TauCeti.truncatedEnvelopingLieHom_mem_truncatedAugIdeal R L 3 y
  have hI2 : I ^ 2 = I * I := by rw [Submodule.pow_succ I (n := 1), Submodule.pow_one]
  have hI3 : ∀ u v w : TauCeti.TruncatedEnveloping R L 3,
      u ∈ I → v ∈ I → w ∈ I → u * v * w = 0 := by
    intro u v w hu hv hw
    have hmem : u * v * w ∈ I ^ 3 := by
      rw [Submodule.pow_succ I (n := 2), hI2]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hu hv) hw
    rwa [TauCeti.truncatedAugIdeal_pow_eq_bot R L 3, Ideal.mem_bot] at hmem
  have ha3 : a ^ 3 = 0 := TauCeti.pow_truncatedEnvelopingLieHom_eq_zero R L 3 x
  have hb3 : b ^ 3 = 0 := TauCeti.pow_truncatedEnvelopingLieHom_eq_zero R L 3 y
  have hexpa : IsNilpotent.exp a = 1 + a + (1 / 2 : ℚ) • a ^ 2 := by
    rw [IsNilpotent.exp_eq_sum ha3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  have hexpb : IsNilpotent.exp b = 1 + b + (1 / 2 : ℚ) • b ^ 2 := by
    rw [IsNilpotent.exp_eq_sum hb3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  have ha2b : a ^ 2 * b = 0 := by rw [pow_two]; exact hI3 a a b haI haI hbI
  have hab2 : a * b ^ 2 = 0 := by rw [pow_two, ← mul_assoc]; exact hI3 a b b haI hbI hbI
  have ha2b2 : a ^ 2 * b ^ 2 = 0 := by rw [pow_two b, ← mul_assoc, ha2b, zero_mul]
  have hprod : IsNilpotent.exp a * IsNilpotent.exp b - 1 =
      a + b + (1 / 2 : ℚ) • a ^ 2 + a * b + (1 / 2 : ℚ) • b ^ 2 := by
    rw [hexpa, hexpb]
    have h1 : (1 + a + (1 / 2 : ℚ) • a ^ 2) * (1 : TauCeti.TruncatedEnveloping R L 3) =
        1 + a + (1 / 2 : ℚ) • a ^ 2 := mul_one _
    have h2 : (1 + a + (1 / 2 : ℚ) • a ^ 2) * b = b + a * b := by
      simp only [add_mul, one_mul, Algebra.smul_mul_assoc, ha2b, smul_zero, add_zero]
    have h3 : (1 + a + (1 / 2 : ℚ) • a ^ 2) * ((1 / 2 : ℚ) • b ^ 2) = (1 / 2 : ℚ) • b ^ 2 := by
      simp only [add_mul, one_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hab2, ha2b2,
        smul_zero, add_zero]
    rw [mul_add, mul_add, h1, h2, h3]
    abel_nf
  have hv2 : (IsNilpotent.exp a * IsNilpotent.exp b - 1) ^ 2 =
      a ^ 2 + a * b + b * a + b ^ 2 := by
    let w := (1 / 2 : ℚ) • a ^ 2 + a * b + (1 / 2 : ℚ) • b ^ 2
    have hwI2 : w ∈ I ^ 2 := by
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · rw [Algebra.smul_def]
        refine Ideal.mul_mem_left _ _ ?_
        rw [hI2, pow_two]; exact Ideal.mul_mem_mul haI haI
      · rw [hI2]; exact Ideal.mul_mem_mul haI hbI
      · rw [Algebra.smul_def]
        refine Ideal.mul_mem_left _ _ ?_
        rw [hI2, pow_two]; exact Ideal.mul_mem_mul hbI hbI
    have hw_mul : ∀ z ∈ I, w * z = 0 := fun z hz => by
      have hmem : w * z ∈ I ^ 3 := by
        rw [Submodule.pow_succ I (n := 2)]
        exact Ideal.mul_mem_mul hwI2 hz
      rwa [TauCeti.truncatedAugIdeal_pow_eq_bot R L 3, Ideal.mem_bot] at hmem
    have hmul_w : ∀ z ∈ I, z * w = 0 := fun z hz => by
      have hmem : z * w ∈ I ^ 3 := by
        rw [Submodule.pow_succ I (n := 2), hI2, mul_assoc, ← hI2]
        exact Ideal.mul_mem_mul hz hwI2
      rwa [TauCeti.truncatedAugIdeal_pow_eq_bot R L 3, Ideal.mem_bot] at hmem
    have hwI : w ∈ I := Ideal.pow_le_self (by norm_num) hwI2
    have hsplit : a + b + (1 / 2 : ℚ) • a ^ 2 + a * b + (1 / 2 : ℚ) • b ^ 2 = (a + b) + w := by
      simp only [w]; abel_nf
    rw [hprod, hsplit, pow_two, add_mul, mul_add, mul_add, hmul_w (a + b) (I.add_mem haI hbI),
      hw_mul (a + b + w) (I.add_mem (I.add_mem haI hbI) hwI), add_zero, add_zero,
      add_mul, add_mul, ← pow_two, ← pow_two]
    abel_nf
  have hlie : π₃ (x + y + algebraMap ℚ R (1 / 2 : ℚ) • ⁅x, y⁆) =
      a + b + (1 / 2 : ℚ) • (a * b - b * a) := by
    rw [map_add, map_add, map_smul, LieHom.map_lie, algebraMap_smul, Ring.lie_def]
  have hp3 := TauCeti.pow_exp_mul_exp_sub_one_truncatedEnvelopingLieHom R L 3 x y
  rw [hlie, IsNilpotent.log_eq_sum hp3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num
  rw [hv2, hprod]
  module

private theorem sum_lie_eq {ι L : Type*} [LieRing L] (u : Finset ι) (f : ι → L) (z : L) :
    ⁅∑ x ∈ u, f x, z⁆ = ∑ x ∈ u, ⁅f x, z⁆ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp | insert a u ha ih => simp [Finset.sum_insert ha, add_lie, ih]

private theorem lie_sum_eq {ι L : Type*} [LieRing L] (u : Finset ι) (z : L) (f : ι → L) :
    ⁅z, ∑ y ∈ u, f y⁆ = ∑ y ∈ u, ⁅z, f y⁆ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp | insert a u ha ih => simp [Finset.sum_insert ha, lie_add, ih]

private theorem isSo15gGenerators_doubleSum_bracket {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {i : R} {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g)
    {M : Fin 6 → Fin 6 → L} (hM : IsSo15gGenerators i g M) {s t : Fin 6 → Fin 6 → R}
    (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ) (ht : ∀ μ ν : Fin 6, t μ ν = -t ν μ) :
    ⁅∑ μ : Fin 6, ∑ ν : Fin 6, s μ ν • M μ ν,
      ∑ ρ : Fin 6, ∑ σ : Fin 6, t ρ σ • M ρ σ⁆ =
      (2 : R) • (i • ∑ μ : Fin 6, ∑ ν : Fin 6,
        (∑ α : Fin 6, (s μ α * lowerSecondIndex g t ν α -
          s ν α * lowerSecondIndex g t μ α)) • M μ ν) := by
  simp_rw [sum_lie_eq, smul_lie, lie_sum_eq, lie_smul, hM.bracket]
  conv_lhs =>
    simp only [smul_add, smul_sub, Finset.smul_sum, smul_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  let F : Fin 6 → Fin 6 → R := fun μ' ν' => ∑ α : Fin 6, s μ' α * lowerSecondIndex g t ν' α
  have hcore : ∀ μ' ν' : Fin 6,
      (∑ α : Fin 6, ∑ τ : Fin 6, (i * (s μ' α * t ν' τ * g α τ)) • M μ' ν') =
      (i * F μ' ν') • M μ' ν' := fun μ' ν' => by
    simp only [F, lowerSecondIndex_apply, Finset.mul_sum, ← Finset.sum_smul]
    congr 1; refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [show g τ α = g α τ by simpa using congrFun (congrFun hg.symm τ) α]; ring
  let T1 : L := ∑ μ : Fin 6, ∑ ν : Fin 6, ∑ ρ : Fin 6, ∑ σ : Fin 6,
    (s μ ν * (t ρ σ * (i * g μ ρ))) • M ν σ
  have hT1 : T1 = i • ∑ μ' : Fin 6, ∑ ν' : Fin 6, F μ' ν' • M μ' ν' := by
    have hstep : ∀ μ ν ρ σ : Fin 6,
        (s μ ν * (t ρ σ * (i * g μ ρ))) • M ν σ =
        (i * (s ν μ * t σ ρ * g μ ρ)) • M ν σ := fun μ ν ρ σ => by
      rw [hs μ ν, ht ρ σ]; congr 1; ring
    have hre : T1 = ∑ ν : Fin 6, ∑ σ : Fin 6, ∑ μ : Fin 6, ∑ ρ : Fin 6,
        (i * (s ν μ * t σ ρ * g μ ρ)) • M ν σ := by
      dsimp only [T1]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun ρ σ => (i * (s ν _ * t σ ρ * g _ ρ)) • M ν σ)]
      exact Finset.sum_comm
    have hre2 : (∑ ν : Fin 6, ∑ σ : Fin 6, ∑ μ : Fin 6, ∑ ρ : Fin 6,
        (i * (s ν μ * t σ ρ * g μ ρ)) • M ν σ) =
        ∑ ν : Fin 6, ∑ σ : Fin 6, (i * F ν σ) • M ν σ := by
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => ?_
      exact hcore ν σ
    rw [hre, hre2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [smul_smul]
  have hT2 : (∑ μ : Fin 6, ∑ ν : Fin 6, ∑ ρ : Fin 6, ∑ σ : Fin 6,
      (s μ ν * (t ρ σ * (i * g μ σ))) • M ν ρ) = -T1 := by
    dsimp only [T1]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [ht σ ρ, ← neg_smul]; congr 1; ring
  have hT3 : (∑ μ : Fin 6, ∑ ν : Fin 6, ∑ ρ : Fin 6, ∑ σ : Fin 6,
      (s μ ν * (t ρ σ * (i * g ν ρ))) • M μ σ) = -T1 := by
    dsimp only [T1]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hs ν μ, ← neg_smul]; congr 1; ring
  have hT4 : (∑ μ : Fin 6, ∑ ν : Fin 6, ∑ ρ : Fin 6, ∑ σ : Fin 6,
      (s μ ν * (t ρ σ * (i * g ν σ))) • M μ ρ) = T1 := by
    dsimp only [T1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [hs ν μ, ht σ ρ]; congr 1; ring
  change T1 - _ - _ + _ = _
  rw [hT2, hT3, hT4, hT1]
  have hskew : (∑ μ : Fin 6, ∑ ν : Fin 6, F ν μ • M μ ν) =
      -∑ μ : Fin 6, ∑ ν : Fin 6, F μ ν • M μ ν := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ => by rw [hM.antisymm ν μ, smul_neg]
  have hdiff : (∑ μ : Fin 6, ∑ ν : Fin 6, (F μ ν - F ν μ) • M μ ν) =
      (2 : R) • ∑ μ : Fin 6, ∑ ν : Fin 6, F μ ν • M μ ν := by
    simp only [sub_smul, Finset.sum_sub_distrib, hskew, sub_neg_eq_add, two_smul]
  have hF : (∑ μ : Fin 6, ∑ ν : Fin 6, (∑ α : Fin 6, (s μ α * lowerSecondIndex g t ν α -
      s ν α * lowerSecondIndex g t μ α)) • M μ ν) =
      ∑ μ : Fin 6, ∑ ν : Fin 6, (F μ ν - F ν μ) • M μ ν :=
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
      simp only [F, Finset.sum_sub_distrib]
  rw [hF, hdiff, smul_comm (2 : R) i]
  module

/-- BCH derivation of `deformedAdd1` in `TauCeti.TruncatedEnveloping R L 3` for
$\mathfrak{so}(1,5; g)$ generators. -/
theorem log_exp_mul_exp_trunc3_so15g {R L : Type*} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    [LieRing L] [LieAlgebra R L] {i : R} (hi : i * i = -1) {g : Matrix (Fin 6) (Fin 6) R}
    (hg : gᵀ = g) {M : Fin 6 → Fin 6 → L} (hM : IsSo15gGenerators i g M)
    {s t : Fin 6 → Fin 6 → R} (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ)
    (ht : ∀ μ ν : Fin 6, t μ ν = -t ν μ) :
    let π₃ := TauCeti.truncatedEnvelopingLieHom R L 3
    let c := i * algebraMap ℚ R (1 / 2 : ℚ)
    let x := c • ∑ μ : Fin 6, ∑ ν : Fin 6, s μ ν • M μ ν
    let y := c • ∑ μ : Fin 6, ∑ ν : Fin 6, t μ ν • M μ ν
    IsNilpotent.log (IsNilpotent.exp (π₃ x) * IsNilpotent.exp (π₃ y)) =
      π₃ (c • ∑ μ : Fin 6, ∑ ν : Fin 6, deformedAdd1 g s t μ ν • M μ ν) := by
  intro π₃ c x y
  rw [log_exp_mul_exp_trunc3 x y]
  congr 1
  let q2 : R := algebraMap ℚ R (1 / 2 : ℚ)
  have h2q2 : (2 : R) * q2 = 1 := by
    have h2 : (2 : R) = algebraMap ℚ R 2 := (map_ofNat (algebraMap ℚ R) 2).symm
    have hq : q2 = algebraMap ℚ R (1 / 2 : ℚ) := rfl
    rw [h2, hq, ← map_mul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, map_one]
  have hinv2 : ⅟(2 : R) = q2 := by
    calc ⅟(2 : R) = ⅟(2 : R) * ((2 : R) * q2) := by rw [h2q2, mul_one]
      _ = q2 := by rw [← mul_assoc, invOf_mul_self, one_mul]
  let S : L := ∑ μ : Fin 6, ∑ ν : Fin 6, s μ ν • M μ ν
  let T : L := ∑ μ : Fin 6, ∑ ν : Fin 6, t μ ν • M μ ν
  let B : L := ∑ μ : Fin 6, ∑ ν : Fin 6, (∑ α : Fin 6,
    (s μ α * lowerSecondIndex g t ν α - s ν α * lowerSecondIndex g t μ α)) • M μ ν
  have hbr : ⁅x, y⁆ = (c * c * 2 * i) • B := by
    dsimp only [x, y]
    rw [smul_lie, lie_smul, isSo15gGenerators_doubleSum_bracket hg hM hs ht, smul_smul, smul_smul,
      smul_smul]
  have hcoeff : q2 * (c * c * 2 * i) = -(c * q2) := by
    calc q2 * (c * c * 2 * i) = q2 * ((i * q2) * (i * q2) * 2 * i) := rfl
      _ = -(i * q2) * q2 * ((i * i) * -(2 * q2)) := by ring
      _ = -(c * q2) := by rw [hi, h2q2]; ring
  have hB : (∑ μ : Fin 6, ∑ ν : Fin 6, (q2 • ∑ α : Fin 6,
      (s μ α * lowerSecondIndex g t ν α - s ν α * lowerSecondIndex g t μ α)) • M μ ν) =
      q2 • B := by
    dsimp only [B]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul]; rfl
  have hsplit2 : ∀ f g' : Fin 6 → Fin 6 → L,
      (∑ μ : Fin 6, ∑ ν : Fin 6, (f μ ν - g' μ ν)) =
        (∑ μ : Fin 6, ∑ ν : Fin 6, f μ ν) - ∑ μ : Fin 6, ∑ ν : Fin 6, g' μ ν := fun f g' => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_sub_distrib (f μ) (g' μ)
  have hrhs : c • ∑ μ : Fin 6, ∑ ν : Fin 6, deformedAdd1 g s t μ ν • M μ ν =
      c • S + c • T - (c * q2) • B := by
    simp only [deformedAddParam_apply, one_mul, hinv2, sub_smul, add_smul]
    rw [hsplit2 _ _, hB, smul_sub]
    simp only [Finset.sum_add_distrib, smul_add, smul_smul]
    rfl
  rw [hrhs]
  change c • S + c • T + q2 • ⁅x, y⁆ = _
  rw [hbr, smul_smul, hcoeff, neg_smul, sub_eq_add_neg]

/-- Exponential product form of the $3$-truncated BCH identity in
`TauCeti.TruncatedEnveloping R L 3` for $\mathfrak{so}(1,5; g)$ generators (eq. 432). -/
theorem exp_mul_exp_trunc3_so15g {R L : Type*} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    [LieRing L] [LieAlgebra R L] {i : R} (hi : i * i = -1) {g : Matrix (Fin 6) (Fin 6) R}
    (hg : gᵀ = g) {M : Fin 6 → Fin 6 → L} (hM : IsSo15gGenerators i g M)
    {s t : Fin 6 → Fin 6 → R} (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ)
    (ht : ∀ μ ν : Fin 6, t μ ν = -t ν μ) :
    let π₃ := TauCeti.truncatedEnvelopingLieHom R L 3
    let c := i * algebraMap ℚ R (1 / 2 : ℚ)
    let x := c • ∑ μ : Fin 6, ∑ ν : Fin 6, s μ ν • M μ ν
    let y := c • ∑ μ : Fin 6, ∑ ν : Fin 6, t μ ν • M μ ν
    IsNilpotent.exp (π₃ x) * IsNilpotent.exp (π₃ y) =
      IsNilpotent.exp (π₃ (c • ∑ μ : Fin 6, ∑ ν : Fin 6, deformedAdd1 g s t μ ν • M μ ν)) := by
  intro π₃ c x y
  rw [← IsNilpotent.exp_log
      (TauCeti.isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom R L 3 x y),
    log_exp_mul_exp_trunc3_so15g hi hg hM hs ht]

end DeformedAddition

/-! ### 2. First-order coproduct $\Delta K^{\mu\nu}$, coassociativity mod $O(\lambda^2)$,
and all-order Hopf algebra -/

section Coproduct

/-- Undeformed primitive coproduct $\Delta_0(a) = a \otimes 1 + 1 \otimes a$ (eq. 444). -/
def deltaZero {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (a : A) : A ⊗[R] A :=
  a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] a

theorem deltaZero_def {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    (deltaZero (R := R) (A := A)) = fun a => a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] a := by
  funext a; rw [deltaZero]

@[simp]
theorem deltaZero_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (a : A) :
    deltaZero (R := R) a = a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] a := by rw [deltaZero]

/-- Parametric first-order coproduct $\Delta_\lambda K^{\mu\nu}$ (eqs. 438, 442). -/
def deltaKParam {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (lam : R) (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : A ⊗[R] A :=
  deltaZero (R := R) (K μ ν) - (lam * ⅟(2 : R)) • ∑ α : Fin 6,
    (K μ α ⊗ₜ[R] lowerSecondIndex g K ν α - K ν α ⊗ₜ[R] lowerSecondIndex g K μ α)

theorem deltaKParam_def {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (lam : R) (K : Fin 6 → Fin 6 → A) :
    deltaKParam g lam K = fun μ ν => deltaZero (R := R) (K μ ν) - (lam * ⅟(2 : R)) •
      ∑ α : Fin 6, (K μ α ⊗ₜ[R] lowerSecondIndex g K ν α -
        K ν α ⊗ₜ[R] lowerSecondIndex g K μ α) := by
  funext μ ν; rw [deltaKParam]

@[simp]
theorem deltaKParam_apply {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (lam : R) (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    deltaKParam g lam K μ ν = deltaZero (R := R) (K μ ν) - (lam * ⅟(2 : R)) • ∑ α : Fin 6,
      (K μ α ⊗ₜ[R] lowerSecondIndex g K ν α - K ν α ⊗ₜ[R] lowerSecondIndex g K μ α) := by
  rw [deltaKParam]

/-- First-order coproduct $\Delta K^{\mu\nu}$ at unit coupling $\lambda = 1$ (eq. 442). -/
abbrev deltaK {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : A ⊗[R] A :=
  deltaKParam g 1 K μ ν

theorem deltaK_def {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) :
    deltaK g K = deltaKParam g 1 K := rfl

private theorem lowerSecondIndex_tmul_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (ν α : Fin 6) :
    lowerSecondIndex g (fun a b => K a b ⊗ₜ[R] (1 : A)) ν α =
      lowerSecondIndex g K ν α ⊗ₜ[R] (1 : A) := by
  simp only [lowerSecondIndex_apply, TensorProduct.smul_tmul', TensorProduct.sum_tmul]

private theorem lowerSecondIndex_tmul_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (ν α : Fin 6) :
    lowerSecondIndex g (fun a b => (1 : A) ⊗ₜ[R] K a b) ν α =
      (1 : A) ⊗ₜ[R] lowerSecondIndex g K ν α := by
  simp only [lowerSecondIndex_apply, TensorProduct.tmul_smul, TensorProduct.tmul_sum]

/-- Expressing `deltaKParam` via `deformedAddParam` acting on $K^{\mu\nu} \otimes 1$ and
$1 \otimes K^{\mu\nu}$ (eq. 442). -/
theorem deltaKParam_eq_deformedAddParam {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (lam : R) (K : Fin 6 → Fin 6 → A)
    (μ ν : Fin 6) :
    let KL : Fin 6 → Fin 6 → A ⊗[R] A := fun a b => K a b ⊗ₜ[R] 1
    let KR : Fin 6 → Fin 6 → A ⊗[R] A := fun a b => 1 ⊗ₜ[R] K a b
    deltaKParam g lam K μ ν = deformedAddParam g lam KL KR μ ν := by
  simp only [deltaKParam_apply, deltaZero_apply, deformedAddParam_apply,
    lowerSecondIndex_tmul_right, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Coproduct in terms of deformed momentum addition at $\lambda = 1$ (eq. 442). -/
theorem deltaK_eq_deformedAdd1 {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    let KL : Fin 6 → Fin 6 → A ⊗[R] A := fun a b => K a b ⊗ₜ[R] 1
    let KR : Fin 6 → Fin 6 → A ⊗[R] A := fun a b => 1 ⊗ₜ[R] K a b
    deltaK g K μ ν = deformedAdd1 g KL KR μ ν :=
  deltaKParam_eq_deformedAddParam g 1 K μ ν

theorem deltaKParam_antisymm {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (lam : R) {K : Fin 6 → Fin 6 → A}
    (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (μ ν : Fin 6) :
    deltaKParam g lam K μ ν = -deltaKParam g lam K ν μ := by
  rw [deltaKParam_eq_deformedAddParam, deltaKParam_eq_deformedAddParam]
  exact deformedAddParam_antisymm g lam
    (fun a b => by rw [hK a b, TensorProduct.neg_tmul])
    (fun a b => by rw [hK a b, TensorProduct.tmul_neg]) μ ν

theorem deltaKParam_diag {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (lam : R) {K : Fin 6 → Fin 6 → A}
    (hK : ∀ μ : Fin 6, K μ μ = 0) (μ : Fin 6) :
    deltaKParam g lam K μ μ = 0 := by
  rw [deltaKParam_eq_deformedAddParam]
  exact deformedAddParam_diag g lam
    (fun a => by rw [hK a, TensorProduct.zero_tmul])
    (fun a => by rw [hK a, TensorProduct.tmul_zero]) μ

private theorem congruentGen_tmul_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (M : Matrix (Fin 6) (Fin 6) R) (k : Fin 6 → Fin 6 → A) (a b : Fin 6) :
    congruentGen M k a b ⊗ₜ[R] (1 : A) =
      congruentGen M (fun p q => k p q ⊗ₜ[R] (1 : A)) a b := by
  simp only [congruentGen_def, TensorProduct.sum_tmul, TensorProduct.smul_tmul']

private theorem one_tmul_congruentGen {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (M : Matrix (Fin 6) (Fin 6) R) (k : Fin 6 → Fin 6 → A) (a b : Fin 6) :
    (1 : A) ⊗ₜ[R] congruentGen M k a b =
      congruentGen M (fun p q => (1 : A) ⊗ₜ[R] k p q) a b := by
  simp only [congruentGen_def, TensorProduct.tmul_sum, TensorProduct.tmul_smul]

/-- Congruence pushforward of `deltaK` under $K = (S^{-1})^{\mathsf{T}} \cdot k$ (line 461). -/
theorem deltaK_congruence {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (S SInv : Matrix (Fin 6) (Fin 6) R) (hSS' : SInv * S = 1)
    {η g : Matrix (Fin 6) (Fin 6) R} (hg : g = S * η * Sᵀ) (k : Fin 6 → Fin 6 → A)
    (μ ν : Fin 6) :
    deltaK g (congruentGen SInvᵀ k) μ ν = congruentGen SInvᵀ (deltaK η k) μ ν := by
  rw [deltaK_eq_deformedAdd1]
  have hL : (fun a b => congruentGen SInvᵀ k a b ⊗ₜ[R] (1 : A)) =
      congruentGen SInvᵀ (fun p q => k p q ⊗ₜ[R] (1 : A)) := by
    funext a b; exact congruentGen_tmul_one SInvᵀ k a b
  have hR : (fun a b => (1 : A) ⊗ₜ[R] congruentGen SInvᵀ k a b) =
      congruentGen SInvᵀ (fun p q => (1 : A) ⊗ₜ[R] k p q) := by
    funext a b; exact one_tmul_congruentGen SInvᵀ k a b
  rw [hL, hR, deformedAdd1_congruence S SInv hSS' hg]
  refine congrFun (congrFun (congrArg (congruentGen SInvᵀ) ?_) μ) ν
  funext a b; exact (deltaK_eq_deformedAdd1 η k a b).symm

private theorem map_deformedAddParam {R A B : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Ring B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (g : Matrix (Fin 6) (Fin 6) R) (lam : R)
    (s t : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    φ (deformedAddParam g lam s t μ ν) =
      deformedAddParam g lam (fun a b => φ (s a b)) (fun a b => φ (t a b)) μ ν := by
  have hl : ∀ a b : Fin 6, φ (lowerSecondIndex g t a b) =
      lowerSecondIndex g (fun p q => φ (t p q)) a b := by
    intro a b; simp [lowerSecondIndex_apply, map_sum, map_smul]
  simp only [deformedAddParam_apply, map_sub, map_add, map_smul, map_sum, map_mul, hl]

@[instance_reducible]
private noncomputable def commSemiringAdjoin {R ι A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : ι → A) (hf : ∀ i j : ι, Commute (f i) (f j)) :
    CommSemiring ↥(Algebra.adjoin R (Set.range f)) :=
  let S : Subalgebra R A := Algebra.adjoin R (Set.range f)
  have h1 : ∀ x ∈ S, ∀ j : ι, Commute x (f j) := by
    intro x hx j
    induction hx using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hf i j
    | algebraMap r => exact Algebra.commutes r (f j)
    | add _ _ _ _ hx hy => exact hx.add_left hy
    | mul _ _ _ _ hx hy => exact hx.mul_left hy
  have h2 : ∀ x ∈ S, ∀ y ∈ S, Commute x y := by
    intro x hx y hy
    induction hy using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; exact h1 x hx j
    | algebraMap r => exact (Algebra.commutes r x).symm
    | add _ _ _ _ hy hz => exact hy.add_right hz
    | mul _ _ _ _ hy hz => exact hy.mul_right hz
  { Subalgebra.toSemiring S with
    mul_comm := fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (h2 x hx y hy).eq }

private noncomputable def mvPolyLiftNC {R ι A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : ι → A) (hf : ∀ i j : ι, Commute (f i) (f j)) : MvPolynomial ι R →ₐ[R] A :=
  let S : Subalgebra R A := Algebra.adjoin R (Set.range f)
  S.val.comp (@MvPolynomial.aeval R S ι _ (commSemiringAdjoin f hf) (Subalgebra.algebra S)
    fun i => ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

private theorem mvPolyLiftNC_X {R ι A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : ι → A) (hf : ∀ i j : ι, Commute (f i) (f j)) (i : ι) :
    mvPolyLiftNC (R := R) f hf (MvPolynomial.X i) = f i := by
  dsimp only [mvPolyLiftNC]
  rw [AlgHom.comp_apply, Subalgebra.coe_val]
  exact congrArg Subtype.val (@MvPolynomial.aeval_X R _ ι _ (commSemiringAdjoin f hf)
    (Subalgebra.algebra _) (fun j => ⟨f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩) i)

/-- Canonical commuting polynomial generators $k^{\mu\nu}$ in `MvPolynomial Pair6 R`. -/
noncomputable def mvK (R : Type*) [CommRing R] (μ ν : Fin 6) : MvPolynomial Pair6 R :=
  if h : μ < ν then MvPolynomial.X ⟨(μ, ν), h⟩
  else if h' : ν < μ then -MvPolynomial.X ⟨(ν, μ), h'⟩ else 0

theorem mvK_antisymm (R : Type*) [CommRing R] (μ ν : Fin 6) : mvK R μ ν = -mvK R ν μ := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · simp [mvK, h, not_lt_of_gt h]
  · simp [mvK]
  · simp [mvK, h, not_lt_of_gt h]

theorem mvK_diag (R : Type*) [CommRing R] (μ : Fin 6) : mvK R μ μ = 0 := by
  simp [mvK]

/-- Canonical $R$-algebra homomorphism `MvPolynomial Pair6 R →ₐ[R] A` mapping `mvK R μ ν ↦ K μ ν`
for any `IsHeisenbergPair i0 X K`. -/
noncomputable def heisenbergKLift {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {i0 : R} {X K : Fin 6 → Fin 6 → A} (hXK : IsHeisenbergPair i0 X K) :
    MvPolynomial Pair6 R →ₐ[R] A :=
  mvPolyLiftNC (fun p : Pair6 => K p.1.1 p.1.2) fun p q =>
    sub_eq_zero.mp (by simpa [Ring.lie_def] using hXK.k_comm p.1.1 p.1.2 q.1.1 q.1.2)

theorem heisenbergKLift_mvK {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {i0 : R} {X K : Fin 6 → Fin 6 → A} (hXK : IsHeisenbergPair i0 X K) (μ ν : Fin 6) :
    heisenbergKLift hXK (mvK R μ ν) = K μ ν := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · simp only [mvK, h, ↓reduceDIte, heisenbergKLift]
    exact mvPolyLiftNC_X (R := R) _ _ _
  · simp [mvK, hXK.k_diag]
  · simp only [mvK, not_lt_of_gt h, ↓reduceDIte, h, map_neg, heisenbergKLift]
    exact (congrArg Neg.neg (mvPolyLiftNC_X (R := R) _ _ _)).trans (hXK.k_antisymm μ ν).symm

/-- Algebra homomorphism defining the parametric first-order coproduct on `MvPolynomial Pair6 R`. -/
noncomputable def deltaKMvParamHom {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (lam : R) :
    MvPolynomial Pair6 R →ₐ[R] MvPolynomial Pair6 R ⊗[R] MvPolynomial Pair6 R :=
  MvPolynomial.aeval fun p : Pair6 => deltaKParam g lam (mvK R) p.1.1 p.1.2

theorem deltaKMvParamHom_mvK {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (lam : R) (μ ν : Fin 6) :
    deltaKMvParamHom g lam (mvK R μ ν) = deltaKParam g lam (mvK R) μ ν := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · simp [mvK, h, deltaKMvParamHom]
  · rw [mvK_diag, map_zero, deltaKParam_diag g lam (mvK_diag R)]
  · simp only [mvK, not_lt_of_gt h, ↓reduceDIte, h, map_neg, deltaKMvParamHom, MvPolynomial.aeval_X]
    exact (deltaKParam_antisymm g lam (mvK_antisymm R) μ ν).symm

/-- First-order coassociativity of `deltaKMvParamHom` modulo $O(\lambda^2)$ over `DualNumber R`
(eq. 445). -/
theorem deltaKParam_coassoc_mod_sq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) :
    let B := MvPolynomial Pair6 (DualNumber R)
    let Δ := deltaKMvParamHom (g.map (algebraMap R (DualNumber R)))
      (DualNumber.eps : DualNumber R)
    (Algebra.TensorProduct.assoc (DualNumber R) (DualNumber R) (DualNumber R) B B B).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (AlgHom.id (DualNumber R) B)).comp Δ) =
      (Algebra.TensorProduct.map (AlgHom.id (DualNumber R) B) Δ).comp Δ := by
  intro B Δ
  let _ : Ring (B ⊗[DualNumber R] (B ⊗[DualNumber R] B)) := by
    dsimp only [B]; exact inferInstance
  let _ : Algebra (DualNumber R) (B ⊗[DualNumber R] (B ⊗[DualNumber R] B)) := by
    dsimp only [B]; exact inferInstance
  let gD := g.map (algebraMap R (DualNumber R))
  let ε : DualNumber R := DualNumber.eps
  let T3 := B ⊗[DualNumber R] (B ⊗[DualNumber R] B)
  let K1 : Fin 6 → Fin 6 → T3 := fun a b =>
    mvK (DualNumber R) a b ⊗ₜ[DualNumber R] ((1 : B) ⊗ₜ[DualNumber R] (1 : B))
  let K2 : Fin 6 → Fin 6 → T3 := fun a b =>
    (1 : B) ⊗ₜ[DualNumber R] (mvK (DualNumber R) a b ⊗ₜ[DualNumber R] (1 : B))
  let K3 : Fin 6 → Fin 6 → T3 := fun a b =>
    (1 : B) ⊗ₜ[DualNumber R] ((1 : B) ⊗ₜ[DualNumber R] mvK (DualNumber R) a b)
  let f1 : B ⊗[DualNumber R] B →ₐ[DualNumber R] T3 :=
    (Algebra.TensorProduct.assoc (DualNumber R) (DualNumber R) (DualNumber R) B B B).toAlgHom.comp
      (Algebra.TensorProduct.map Δ (AlgHom.id (DualNumber R) B))
  let f2 : B ⊗[DualNumber R] B →ₐ[DualNumber R] T3 :=
    Algebra.TensorProduct.map (AlgHom.id (DualNumber R) B) Δ
  have hf1_L : ∀ a b : Fin 6,
      f1 (mvK (DualNumber R) a b ⊗ₜ[DualNumber R] 1) = deformedAddParam gD ε K1 K2 a b := by
    intro a b
    have hΔ : Δ (mvK (DualNumber R) a b) = deformedAddParam gD ε
        (fun x y => mvK (DualNumber R) x y ⊗ₜ[DualNumber R] 1)
        (fun x y => 1 ⊗ₜ[DualNumber R] mvK (DualNumber R) x y) a b := by
      rw [deltaKMvParamHom_mvK, deltaKParam_eq_deformedAddParam]
    have hmap : f1 (mvK (DualNumber R) a b ⊗ₜ[DualNumber R] 1) =
        (Algebra.TensorProduct.assoc (DualNumber R) (DualNumber R) (DualNumber R)
          B B B).toAlgHom.comp
          (Algebra.TensorProduct.includeLeft (S := DualNumber R))
          (Δ (mvK (DualNumber R) a b)) := by
      simp [f1, Algebra.TensorProduct.map_tmul]
    rw [hmap, hΔ, map_deformedAddParam]
    refine congrFun (congrFun (congrArg₂ (deformedAddParam gD ε) ?_ ?_) a) b <;>
      funext x y <;> simp [K1, K2]
  have hf1_R : ∀ a b : Fin 6, f1 (1 ⊗ₜ[DualNumber R] mvK (DualNumber R) a b) = K3 a b :=
    fun a b => by simp [f1, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.one_def, K3]
  have hf2_L : ∀ a b : Fin 6, f2 (mvK (DualNumber R) a b ⊗ₜ[DualNumber R] 1) = K1 a b :=
    fun a b => by
      simp only [f2, K1]; erw [Algebra.TensorProduct.map_tmul]
      simp [Algebra.TensorProduct.one_def]
  have hf2_R : ∀ a b : Fin 6,
      f2 (1 ⊗ₜ[DualNumber R] mvK (DualNumber R) a b) = deformedAddParam gD ε K2 K3 a b := by
    intro a b
    have hΔ : Δ (mvK (DualNumber R) a b) = deformedAddParam gD ε
        (fun x y => mvK (DualNumber R) x y ⊗ₜ[DualNumber R] 1)
        (fun x y => 1 ⊗ₜ[DualNumber R] mvK (DualNumber R) x y) a b := by
      rw [deltaKMvParamHom_mvK, deltaKParam_eq_deformedAddParam]
    have hmap : f2 (1 ⊗ₜ[DualNumber R] mvK (DualNumber R) a b) =
        Algebra.TensorProduct.includeRight (R := DualNumber R) (A := B)
          (Δ (mvK (DualNumber R) a b)) := by
      simp only [f2]; erw [Algebra.TensorProduct.map_tmul]
    rw [hmap, hΔ, map_deformedAddParam]
    refine congrFun (congrFun (congrArg₂ (deformedAddParam gD ε) ?_ ?_) a) b <;>
      funext x y <;> simp [K2, K3]
  refine MvPolynomial.algHom_ext fun p => ?_
  change f1 (Δ (MvPolynomial.X p)) = f2 (Δ (MvPolynomial.X p))
  have hp : (MvPolynomial.X p : B) = mvK (DualNumber R) p.1.1 p.1.2 := by simp [mvK, p.2]
  rw [hp, deltaKMvParamHom_mvK, deltaKParam_eq_deformedAddParam,
    map_deformedAddParam f1, map_deformedAddParam f2]
  simp_rw [hf1_L, hf1_R, hf2_L, hf2_R]
  exact deformedAddParam_assoc_dual gD K1 K2 K3 p.1.1 p.1.2

private noncomputable def weylEv (p : Pair6) : WeylAlgebra ℂ Pair6 →ₗ[ℂ] ℂ where
  toFun T := MvPolynomial.constantCoeff
    ((WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6 T) (MvPolynomial.X p))
  map_add' x y := by simp
  map_smul' c x := by simp

private noncomputable def weylTensorEv2 (p₁ p₂ : Pair6) :
    WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6 →ₗ[ℂ] ℂ :=
  (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map (weylEv p₁) (weylEv p₂))

private noncomputable def weylTensorEv3 (p₁ p₂ p₃ : Pair6) :
    WeylAlgebra ℂ Pair6 ⊗[ℂ] (WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6) →ₗ[ℂ] ℂ :=
  (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map (weylEv p₁) (weylTensorEv2 p₂ p₃))

private theorem weylTensorEv2_tmul (p₁ p₂ : Pair6) (a b : WeylAlgebra ℂ Pair6) :
    weylTensorEv2 p₁ p₂ (a ⊗ₜ[ℂ] b) = weylEv p₁ a * weylEv p₂ b := by
  simp [weylTensorEv2]

private theorem weylTensorEv3_tmul (p₁ p₂ p₃ : Pair6) (a b c : WeylAlgebra ℂ Pair6) :
    weylTensorEv3 p₁ p₂ p₃ (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) =
      weylEv p₁ a * (weylEv p₂ b * weylEv p₃ c) := by
  simp [weylTensorEv3, weylTensorEv2]

private theorem weylEv_one (p : Pair6) : weylEv p 1 = 0 := by simp [weylEv]

private theorem weylEv_weylHeisK (p : Pair6) (μ ν : Fin 6) :
    weylEv p (weylHeisK ℂ Complex.I μ ν) =
      if (μ, ν) = p.1 then -Complex.I else if (ν, μ) = p.1 then Complex.I else 0 := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · have hne : (ν, μ) ≠ p.1 := fun heq => by
      have hp := p.2; rw [← heq] at hp; exact lt_asymm h hp
    rw [weylHeisK_apply_lt ℂ Complex.I h]
    simp only [weylEv, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
      WeylAlgebra.toPolynomialEndAlgHom_D, MvPolynomial.weylPderiv_apply,
      MvPolynomial.pderiv_X, smul_eq_mul, hne, ↓reduceIte]
    by_cases hp : ⟨(μ, ν), h⟩ = p
    · subst hp; simp
    · have hne2 : (μ, ν) ≠ p.1 := fun h1 => hp (Subtype.ext h1)
      have hne3 : p ≠ ⟨(μ, ν), h⟩ := Ne.symm hp
      simp [hne2, hne3]
  · have hne : (μ, μ) ≠ p.1 := fun heq => by have hp := p.2; rw [← heq] at hp; exact lt_irrefl _ hp
    simp [weylEv, hne]
  · have hne : (μ, ν) ≠ p.1 := fun heq => by
      have hp := p.2; rw [← heq] at hp; exact lt_asymm h hp
    rw [weylHeisK_apply_gt ℂ Complex.I h]
    simp only [weylEv, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
      WeylAlgebra.toPolynomialEndAlgHom_D, MvPolynomial.weylPderiv_apply,
      MvPolynomial.pderiv_X, smul_eq_mul, hne, ↓reduceIte]
    by_cases hp : ⟨(ν, μ), h⟩ = p
    · subst hp; simp
    · have hne2 : (ν, μ) ≠ p.1 := fun h1 => hp (Subtype.ext h1)
      have hne3 : p ≠ ⟨(ν, μ), h⟩ := Ne.symm hp
      simp [hne2, hne3]

/-- Untruncated non-coassociativity of `deltaK` in `WeylAlgebra ℂ Pair6` at $\lambda = 1$:
$((\Delta \otimes \mathrm{id}) \circ \Delta)(K^{23}) \ne ((\mathrm{id} \otimes \Delta) \circ
\Delta)(K^{23})$ without $O(\lambda^2)$ truncation. -/
theorem deltaK_not_coassoc_untruncated :
    let W := WeylAlgebra ℂ Pair6
    let K := weylHeisK ℂ Complex.I
    let K1 : Fin 6 → Fin 6 → W ⊗[ℂ] (W ⊗[ℂ] W) := fun a b => K a b ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] 1)
    let K2 : Fin 6 → Fin 6 → W ⊗[ℂ] (W ⊗[ℂ] W) := fun a b => 1 ⊗ₜ[ℂ] (K a b ⊗ₜ[ℂ] 1)
    let K3 : Fin 6 → Fin 6 → W ⊗[ℂ] (W ⊗[ℂ] W) := fun a b => 1 ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] K a b)
    deformedAdd1 (eta6 ℂ) (deformedAdd1 (eta6 ℂ) K1 K2) K3 2 3 ≠
      deformedAdd1 (eta6 ℂ) K1 (deformedAdd1 (eta6 ℂ) K2 K3) 2 3 := by
  intro W K K1 K2 K3 heq
  let p12 : Pair6 := ⟨(1, 2), by decide⟩
  let p23 : Pair6 := ⟨(2, 3), by decide⟩
  have heval := congrArg (weylTensorEv3 p12 p12 p23) heq
  have h12 : (⅟(2 : ℂ)) = (1 / 2 : ℂ) := by rw [invOf_eq_inv, one_div]
  have hlower : ∀ (f : Fin 6 → Fin 6 → W ⊗[ℂ] (W ⊗[ℂ] W)) (ν α : Fin 6),
      lowerSecondIndex (eta6 ℂ) f ν α = if α = 0 then (-1 : ℂ) • f ν 0 else f ν α := by
    intro f ν α
    simp only [lowerSecondIndex_apply, eta6_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with h
    · rw [h]
    · rfl
  simp only [deformedAddParam_apply, one_mul, h12, hlower, Fin.sum_univ_six,
    K1, K2, K3] at heval
  simp only [Fin.reduceEq, ite_true, ite_false] at heval
  simp only [W, add_mul, sub_mul, mul_add, mul_sub,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    map_sub, map_add, map_smul,
    weylTensorEv3_tmul, weylEv_one] at heval
  simp only [K, weylEv_weylHeisK, p12, p23] at heval
  norm_num at heval

/-- All-order cocommutative Hopf algebra properties of `UniversalEnvelopingAlgebra R
(so15Deformed g)` from `TauCeti` (lines 445, 462). -/
theorem uea_so15Deformed_hopf_coassoc_antipode {R : Type*} [CommRing R]
    (g : Matrix (Fin 6) (Fin 6) R) (u : UniversalEnvelopingAlgebra R (so15Deformed g))
    (x : so15Deformed g) :
    (Coalgebra.comul (R := R) (UniversalEnvelopingAlgebra.ι R x) =
      UniversalEnvelopingAlgebra.ι R x ⊗ₜ[R] 1 +
        1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R x) ∧
    (TensorProduct.assoc R _ _ _
        ((LinearMap.rTensor _ CoalgebraStruct.comul) (CoalgebraStruct.comul (R := R) u)) =
      (LinearMap.lTensor _ CoalgebraStruct.comul) (CoalgebraStruct.comul (R := R) u)) ∧
    ((TensorProduct.comm R _ _) (CoalgebraStruct.comul (R := R) u) =
      CoalgebraStruct.comul (R := R) u) ∧
    (HopfAlgebraStruct.antipode R (UniversalEnvelopingAlgebra.ι R x) =
      -UniversalEnvelopingAlgebra.ι R x) ∧
    ((LinearMap.mul' R _) ((LinearMap.rTensor _ (HopfAlgebraStruct.antipode R))
        (CoalgebraStruct.comul (R := R) u)) =
      algebraMap R (UniversalEnvelopingAlgebra R (so15Deformed g))
        (CoalgebraStruct.counit (R := R) u)) ∧
    ((LinearMap.mul' R _) ((LinearMap.lTensor _ (HopfAlgebraStruct.antipode R))
        (CoalgebraStruct.comul (R := R) u)) =
      algebraMap R (UniversalEnvelopingAlgebra R (so15Deformed g))
        (CoalgebraStruct.counit (R := R) u)) :=
  ⟨TauCeti.UniversalEnvelopingAlgebra.comul_ι R _ x,
    Coalgebra.coassoc_apply u,
    Coalgebra.comm_comul R u,
    (by
      rw [TauCeti.UniversalEnvelopingAlgebra.hopfAlgebraStructAntipode_eq_antipode]
      exact UniversalEnvelopingAlgebra.antipode_ι R x),
    HopfAlgebra.mul_antipode_rTensor_comul_apply u,
    HopfAlgebra.mul_antipode_lTensor_comul_apply u⟩

/-- The trivial antipode involution $S(K^{\mu\nu}) = -K^{\mu\nu}$ on `MvPolynomial Pair6 R`. -/
noncomputable def mvKAntipode (R : Type*) [CommRing R] :
    MvPolynomial Pair6 R →ₐ[R] MvPolynomial Pair6 R :=
  MvPolynomial.aeval fun p : Pair6 => -MvPolynomial.X p

theorem mvKAntipode_mvK (R : Type*) [CommRing R] (μ ν : Fin 6) :
    mvKAntipode R (mvK R μ ν) = -mvK R μ ν := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · simp [mvK, h, mvKAntipode]
  · simp [mvK]
  · simp [mvK, h, not_lt_of_gt h, mvKAntipode]

/-- Left antipode identity $m \circ (S \otimes \mathrm{id}) \circ \Delta K^{\mu\nu} = 0$ on
`MvPolynomial Pair6 R` for symmetric `g` (line 462). -/
theorem deltaK_antipode_left {R : Type*} [CommRing R] [Invertible (2 : R)]
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) :
    (LinearMap.mul' R (MvPolynomial Pair6 R))
      ((LinearMap.rTensor (MvPolynomial Pair6 R) (mvKAntipode R).toLinearMap)
        (deltaK g (mvK R) μ ν)) = 0 := by
  simp only [deltaKParam_apply, deltaZero_apply, map_sub, map_add, map_smul, map_sum,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, mvKAntipode_mvK,
    LinearMap.mul'_apply, neg_mul, one_mul, mul_one, neg_add_cancel, zero_sub, neg_eq_zero]
  suffices h : (∑ α : Fin 6, (-(mvK R μ α * lowerSecondIndex g (mvK R) ν α) -
      -(mvK R ν α * lowerSecondIndex g (mvK R) μ α))) = 0 by
    rw [h, smul_zero]
  simp only [lowerSecondIndex_apply, Finset.mul_sum, Algebra.mul_smul_comm]
  have hswap : (∑ α : Fin 6, ∑ τ : Fin 6, g τ α • (mvK R ν α * mvK R μ τ)) =
      ∑ α : Fin 6, ∑ τ : Fin 6, g τ α • (mvK R μ α * mvK R ν τ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [show g α τ = g τ α by simpa using congrFun (congrFun hg.symm α) τ, mul_comm]
  simp only [sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, hswap, neg_add_cancel]

/-- Right antipode identity $m \circ (\mathrm{id} \otimes S) \circ \Delta K^{\mu\nu} = 0$ on
`MvPolynomial Pair6 R` for symmetric `g` (line 462). -/
theorem deltaK_antipode_right {R : Type*} [CommRing R] [Invertible (2 : R)]
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) :
    (LinearMap.mul' R (MvPolynomial Pair6 R))
      ((LinearMap.lTensor (MvPolynomial Pair6 R) (mvKAntipode R).toLinearMap)
        (deltaK g (mvK R) μ ν)) = 0 := by
  simp only [deltaKParam_apply, deltaZero_apply, map_sub, map_add, map_smul, map_sum,
    LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one, mvKAntipode_mvK,
    LinearMap.mul'_apply, mul_one, one_mul, add_neg_cancel, zero_sub, neg_eq_zero]
  suffices h : (∑ α : Fin 6,
      (mvK R μ α * (mvKAntipode R) (lowerSecondIndex g (mvK R) ν α) -
        mvK R ν α * (mvKAntipode R) (lowerSecondIndex g (mvK R) μ α))) = 0 by
    rw [h, smul_zero]
  simp only [lowerSecondIndex_apply, map_sum, map_smul, mvKAntipode_mvK,
    Finset.mul_sum, Algebra.mul_smul_comm, mul_neg]
  have hswap : (∑ α : Fin 6, ∑ τ : Fin 6, g τ α • (mvK R ν α * mvK R μ τ)) =
      ∑ α : Fin 6, ∑ τ : Fin 6, g τ α • (mvK R μ α * mvK R ν τ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [show g α τ = g τ α by simpa using congrFun (congrFun hg.symm α) τ, mul_comm]
  simp only [sub_eq_add_neg, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_neg,
    hswap, neg_add_cancel]

/-- Pushforward of the trivial antipode identities to any generalized Heisenberg pair
`(X, K)` (line 462). -/
theorem deltaK_antipode_heisenberg {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] {i0 : R} {X K : Fin 6 → Fin 6 → A} (hXK : IsHeisenbergPair i0 X K)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) :
    let ιK := heisenbergKLift (R := R) hXK
    (LinearMap.mul' R A)
      ((TensorProduct.map (ιK.comp (mvKAntipode R)).toLinearMap ιK.toLinearMap)
        (deltaK g (mvK R) μ ν)) = 0 ∧
    (LinearMap.mul' R A)
      ((TensorProduct.map ιK.toLinearMap (ιK.comp (mvKAntipode R)).toLinearMap)
        (deltaK g (mvK R) μ ν)) = 0 := by
  intro ιK
  have hL : (LinearMap.mul' R A).comp
      (TensorProduct.map (ιK.comp (mvKAntipode R)).toLinearMap ιK.toLinearMap) =
      ιK.toLinearMap.comp ((LinearMap.mul' R (MvPolynomial Pair6 R)).comp
        (LinearMap.rTensor (MvPolynomial Pair6 R) (mvKAntipode R).toLinearMap)) := by
    ext x y; simp
  have hR : (LinearMap.mul' R A).comp
      (TensorProduct.map ιK.toLinearMap (ιK.comp (mvKAntipode R)).toLinearMap) =
      ιK.toLinearMap.comp ((LinearMap.mul' R (MvPolynomial Pair6 R)).comp
        (LinearMap.lTensor (MvPolynomial Pair6 R) (mvKAntipode R).toLinearMap)) := by
    ext x y; simp
  constructor
  · rw [← LinearMap.comp_apply, hL, LinearMap.comp_apply, LinearMap.comp_apply,
      deltaK_antipode_left hg μ ν, map_zero]
  · rw [← LinearMap.comp_apply, hR, LinearMap.comp_apply, LinearMap.comp_apply,
      deltaK_antipode_right hg μ ν, map_zero]

end Coproduct

/-! ### 3. Exact all-order associative Weyl star product and degree-$< 3$ comparison -/

section StarProduct

/-- Exact all-order Weyl star product on `MvPolynomial ι R` induced via
`UniversalEnvelopingAlgebra.symmetrizationEquiv b` (eqs. 467–469). -/
noncomputable def weylStarMul {R L ι : Type*} [CommRing R] [Algebra ℚ R] [LieRing L]
    [LieAlgebra R L] (b : Module.Basis ι R L) (f g : MvPolynomial ι R) : MvPolynomial ι R :=
  (UniversalEnvelopingAlgebra.symmetrizationEquiv b).symm
    (UniversalEnvelopingAlgebra.symmetrizationEquiv b f *
      UniversalEnvelopingAlgebra.symmetrizationEquiv b g)

theorem weylStarMul_def {R L ι : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) :
    weylStarMul b = fun f g => (UniversalEnvelopingAlgebra.symmetrizationEquiv b).symm
      (UniversalEnvelopingAlgebra.symmetrizationEquiv b f *
        UniversalEnvelopingAlgebra.symmetrizationEquiv b g) := by
  funext f g; rw [weylStarMul]

@[simp]
theorem weylStarMul_apply {R L ι : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (f g : MvPolynomial ι R) :
    weylStarMul b f g = (UniversalEnvelopingAlgebra.symmetrizationEquiv b).symm
      (UniversalEnvelopingAlgebra.symmetrizationEquiv b f *
        UniversalEnvelopingAlgebra.symmetrizationEquiv b g) := by
  rw [weylStarMul]

/-- Exact all-order associativity of `weylStarMul` (eq. 469). -/
theorem weylStarMul_assoc {R L ι : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (f g h : MvPolynomial ι R) :
    weylStarMul b (weylStarMul b f g) h = weylStarMul b f (weylStarMul b g h) := by
  simp only [weylStarMul_apply, LinearEquiv.apply_symm_apply, mul_assoc]

theorem weylStarMul_one_mul {R L ι : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (f : MvPolynomial ι R) : weylStarMul b 1 f = f := by
  have h1 : UniversalEnvelopingAlgebra.symmetrizationEquiv b 1 = 1 := by
    rw [UniversalEnvelopingAlgebra.symmetrizationEquiv_apply,
      UniversalEnvelopingAlgebra.symmetrizationLinearMap_one]
  rw [weylStarMul_apply, h1, one_mul, LinearEquiv.symm_apply_apply]

theorem weylStarMul_mul_one {R L ι : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (f : MvPolynomial ι R) : weylStarMul b f 1 = f := by
  have h1 : UniversalEnvelopingAlgebra.symmetrizationEquiv b 1 = 1 := by
    rw [UniversalEnvelopingAlgebra.symmetrizationEquiv_apply,
      UniversalEnvelopingAlgebra.symmetrizationLinearMap_one]
  rw [weylStarMul_apply, h1, mul_one, LinearEquiv.symm_apply_apply]

/-- Order-$2$ truncated exponential $1 + u + \frac{1}{2} u^2$ over a commutative
$\mathbb{Q}$-algebra `R`. -/
def truncExp2 (R : Type*) {A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (u : A) : A :=
  1 + u + algebraMap ℚ R (1 / 2 : ℚ) • u ^ 2

theorem truncExp2_def (R : Type*) {A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] :
    truncExp2 R (A := A) = fun u => 1 + u + algebraMap ℚ R (1 / 2 : ℚ) • u ^ 2 := by
  funext u; rw [truncExp2]

@[simp]
theorem truncExp2_apply (R : Type*) {A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (u : A) : truncExp2 R u = 1 + u + algebraMap ℚ R (1 / 2 : ℚ) • u ^ 2 := by
  rw [truncExp2]

private theorem sum_pair6_eq_double_sum {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L]
    [LieAlgebra R L] {i0 : R} {g : Matrix (Fin 6) (Fin 6) R} {M : Fin 6 → Fin 6 → L}
    (hM : IsSo15gGenerators i0 g M) {s : Fin 6 → Fin 6 → R}
    (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ) :
    (i0 * algebraMap ℚ R (1 / 2 : ℚ)) • ∑ μ : Fin 6, ∑ ν : Fin 6, s μ ν • M μ ν =
      ∑ p : Pair6, (i0 * s p.1.1 p.1.2) • M p.1.1 p.1.2 := by
  let F : Fin 6 × Fin 6 → L := fun p => s p.1 p.2 • M p.1 p.2
  have hFsym : ∀ μ ν : Fin 6, F (ν, μ) = F (μ, ν) := fun μ ν => by
    simp only [F, hs ν μ, hM.antisymm ν μ, neg_smul, smul_neg, neg_neg]
  have hFdiag : ∀ μ : Fin 6, F (μ, μ) = 0 := fun μ => by
    simp only [F, hM.diag_zero μ, smul_zero]
  have hsplit : ∑ p : Fin 6 × Fin 6, F p = (2 : R) • ∑ p : Pair6, F p.1 := by
    have h1 : ∑ p : Fin 6 × Fin 6, F p =
        (∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2), F p) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => ¬p.1 < p.2), F p :=
      (Finset.sum_filter_add_sum_filter_not _ _ F).symm
    have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => ¬p.1 < p.2), F p =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.2 < p.1), F p := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.2 < p.1))
          (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 = p.2)) :=
        Finset.disjoint_filter.mpr fun p _ hlt heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
      have hunion : Finset.univ.filter (fun p : Fin 6 × Fin 6 => ¬p.1 < p.2) =
          Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.2 < p.1) ∪
            Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 = p.2) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rcases lt_trichotomy p.1 p.2 with h | h | h <;>
          simp [h, lt_asymm, ne_of_lt, ne_of_gt]
      rw [hunion, Finset.sum_union hdisj]
      suffices ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 = p.2), F p = 0 by
        rw [this, add_zero]
      exact Finset.sum_eq_zero fun p hp => by
        have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        rcases p with ⟨a, b⟩; dsimp at heq; subst heq; exact hFdiag a
    have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.2 < p.1), F p =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2), F p :=
      Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simpa using hp)
        (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun q hq => ⟨(q.2, q.1), by simpa using hq, rfl⟩)
        (fun p _ => hFsym p.2 p.1)
    have hsub : ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2), F p =
        ∑ p : Pair6, F p.1 :=
      (Finset.sum_bij (fun p _ => p.1)
        (fun p _ => by simp [p.2])
        (fun _ _ _ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [h1, h2, h3, hsub, ← two_smul R]
  rw [← Fintype.sum_prod_type F, hsplit, smul_smul]
  have hcoeff : (i0 * algebraMap ℚ R (1 / 2 : ℚ)) * (2 : R) = i0 := by
    have h2 : (2 : R) = algebraMap ℚ R 2 := (map_ofNat (algebraMap ℚ R) 2).symm
    rw [mul_assoc, h2, ← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, mul_one]
  rw [hcoeff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [F, smul_smul]

private theorem truncExp2_mk3_eq_exp {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L]
    [LieAlgebra R L] (x : L) :
    TauCeti.truncatedEnvelopingMk R L 3 (truncExp2 R (UniversalEnvelopingAlgebra.ι R x)) =
      IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom R L 3 x) := by
  rw [truncExp2_apply, map_add, map_add, map_one, map_smul, map_pow,
    ← TauCeti.truncatedEnvelopingLieHom_apply, algebraMap_smul,
    IsNilpotent.exp_eq_sum (TauCeti.pow_truncatedEnvelopingLieHom_eq_zero R L 3 x),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Plane-wave exponential composition in `MvPolynomial Pair6 R` under `weylStarMul` agrees with
`deformedAdd1` modulo degree $\ge 3$ in `TauCeti.TruncatedEnveloping R L 3` (eq. 467). -/
theorem weylStarMul_trunc3_planeWave {R L : Type*} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    [LieRing L] [LieAlgebra R L] (b : Module.Basis Pair6 R L) {i0 : R} (hi : i0 * i0 = -1)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) {M : Fin 6 → Fin 6 → L}
    (hM : IsSo15gGenerators i0 g M) (hb : ∀ p : Pair6, b p = M p.1.1 p.1.2)
    {s t : Fin 6 → Fin 6 → R} (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ)
    (ht : ∀ μ ν : Fin 6, t μ ν = -t ν μ) :
    let us : MvPolynomial Pair6 R := ∑ p : Pair6, (i0 * s p.1.1 p.1.2) • MvPolynomial.X p
    let ut : MvPolynomial Pair6 R := ∑ p : Pair6, (i0 * t p.1.1 p.1.2) • MvPolynomial.X p
    let ust : MvPolynomial Pair6 R :=
      ∑ p : Pair6, (i0 * deformedAdd1 g s t p.1.1 p.1.2) • MvPolynomial.X p
    TauCeti.truncatedEnvelopingMk R L 3
        (UniversalEnvelopingAlgebra.symmetrizationEquiv b
          (weylStarMul b (truncExp2 R us) (truncExp2 R ut))) =
      TauCeti.truncatedEnvelopingMk R L 3
        (UniversalEnvelopingAlgebra.symmetrizationEquiv b (truncExp2 R ust)) := by
  intro us ut ust
  let c : R := i0 * algebraMap ℚ R (1 / 2 : ℚ)
  let xs : L := c • ∑ μ : Fin 6, ∑ ν : Fin 6, s μ ν • M μ ν
  let xt : L := c • ∑ μ : Fin 6, ∑ ν : Fin 6, t μ ν • M μ ν
  have hsym : ∀ (w : Fin 6 → Fin 6 → R) (hw : ∀ μ ν : Fin 6, w μ ν = -w ν μ),
      UniversalEnvelopingAlgebra.symmetrizationEquiv b
          (truncExp2 R (∑ p : Pair6, (i0 * w p.1.1 p.1.2) • MvPolynomial.X p)) =
        truncExp2 R (UniversalEnvelopingAlgebra.ι R
          (c • ∑ μ : Fin 6, ∑ ν : Fin 6, w μ ν • M μ ν)) := by
    intro w hw
    simp only [truncExp2_apply, map_add, map_smul,
      UniversalEnvelopingAlgebra.symmetrizationEquiv_apply,
      UniversalEnvelopingAlgebra.symmetrizationLinearMap_one, map_sum,
      UniversalEnvelopingAlgebra.symmetrizationLinearMap_X,
      UniversalEnvelopingAlgebra.symmetrizationLinearMap_pow_linear b
        (fun p : Pair6 => i0 * w p.1.1 p.1.2) 2]
    have hsum : (∑ p : Pair6, (i0 * w p.1.1 p.1.2) • UniversalEnvelopingAlgebra.ι R (b p)) =
        UniversalEnvelopingAlgebra.ι R (c • ∑ μ : Fin 6, ∑ ν : Fin 6, w μ ν • M μ ν) := by
      rw [sum_pair6_eq_double_sum hM hw, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, hb p]
    rw [hsum]
    simp only [map_smul, map_sum]
  have hst_anti : ∀ μ ν : Fin 6, deformedAdd1 g s t μ ν = -deformedAdd1 g s t ν μ :=
    deformedAddParam_antisymm g 1 hs ht
  rw [weylStarMul_apply, LinearEquiv.apply_symm_apply, map_mul,
    hsym s hs, hsym t ht, hsym (deformedAdd1 g s t) hst_anti,
    truncExp2_mk3_eq_exp, truncExp2_mk3_eq_exp, truncExp2_mk3_eq_exp,
    ← IsNilpotent.exp_log
      (TauCeti.isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom R L 3 xs xt),
    log_exp_mul_exp_trunc3_so15g hi hg hM hs ht]

/-- Formal plane-wave star-product parameter composition at coupling $\lambda$ (eq. 467). -/
def planeWaveStarParam {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (g : Matrix (Fin 6) (Fin 6) R) (lam : R) (s t : Fin 6 → Fin 6 → A) : Fin 6 → Fin 6 → A :=
  deformedAddParam g lam s t

theorem planeWaveStarParam_def {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] (g : Matrix (Fin 6) (Fin 6) R) (lam : R) (s t : Fin 6 → Fin 6 → A) :
    planeWaveStarParam g lam s t = deformedAddParam g lam s t := by
  funext μ ν; rw [planeWaveStarParam]

/-- First-order associativity of the plane-wave star-product composition rule modulo $O(\lambda^2)$
over `DualNumber R` (eq. 469). -/
theorem planeWaveStar_assoc_mod_sq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (s t u : Fin 6 → Fin 6 → R) :
    let gD := g.map (algebraMap R (DualNumber R))
    let sD := fun a b : Fin 6 => algebraMap R (DualNumber R) (s a b)
    let tD := fun a b : Fin 6 => algebraMap R (DualNumber R) (t a b)
    let uD := fun a b : Fin 6 => algebraMap R (DualNumber R) (u a b)
    planeWaveStarParam gD DualNumber.eps (planeWaveStarParam gD DualNumber.eps sD tD) uD =
      planeWaveStarParam gD DualNumber.eps sD (planeWaveStarParam gD DualNumber.eps tD uD) := by
  funext μ ν; exact deformedAddParam_assoc_mod_sq g s t u μ ν

end StarProduct

end Papers.arxiv_2404_01792
