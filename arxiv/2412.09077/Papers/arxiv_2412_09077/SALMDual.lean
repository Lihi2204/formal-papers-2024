module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09077.PrecondProx

/-!
# Perturbation Lagrangian, Product Pairing, and Dual Objective for SALM

This module formalizes the perturbation Lagrangian, product Hilbert space convexity predicate
$\Gamma_0(\mathcal{H} \times \mathcal{H}')$, Fenchel dual objective, and subproblem optimality
equivalence from Section 4 of Yuan–Zhang (`arXiv:2412.09077v1`).

## Main declarations

* `Papers.arxiv_2412_09077.prodInnerₗ`, `Papers.arxiv_2412_09077.IsClosedProperConvexProd`:
  inner-product pairing and $\Gamma_0(\mathcal{H} \times \mathcal{H}')$ on the product Hilbert
  space `H × H'`.
* `Papers.arxiv_2412_09077.salmLagrangian`, `Papers.arxiv_2412_09077.salmDualObj`,
  `Papers.arxiv_2412_09077.salmAugmentedLagrangian`,
  `Papers.arxiv_2412_09077.salmSubproblemObj`: perturbation Lagrangian `L(x, λ)`, dual objective
  `-inf_x L(x, λ)` (identified with the conjugate slice `φ⋆(0, λ)`), augmented Lagrangian, and
  primal–perturbation proximal subproblem.
* `Papers.arxiv_2412_09077.mem_subdifferential_of_isMinOn_salmSubproblemObj`,
  `Papers.arxiv_2412_09077.mem_subdifferential_salmDualObj_of_mem_subdifferential_prod`,
  `Papers.arxiv_2412_09077.eq_precondProx_salmDualObj_of_isMinOn_salmSubproblemObj`: first-order
  subgradient optimality and equivalence of the primal perturbation subproblem with the
  `L⁻¹`-preconditioned proximal step on `salmDualObj φ`.

## Source correspondence

Read against `Manuscript.tex` (`arXiv:2412.09077v1`):

* Section 4, lines 682–711 (`\eqref{eq:perturbation}`, `\eqref{eq:lagrangian}`, `\eqref{eq:LD}`,
  `\eqref{eq:minmax1}`–`\eqref{eq:minmax3}`): `Papers.arxiv_2412_09077.salmLagrangian`,
  `Papers.arxiv_2412_09077.salmDualObj`,
  `Papers.arxiv_2412_09077.salmDualObj_eq_neg_iInf_salmLagrangian`,
  `Papers.arxiv_2412_09077.eq_precondProx_salmDualObj_of_isMinOn_salmSubproblemObj`.
* Section 4, lines 713–729:
  `Papers.arxiv_2412_09077.salmAugmentedLagrangian`,
  `Papers.arxiv_2412_09077.salmSubproblemObj`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section LagrangianDefs

variable {H H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- Perturbation Lagrangian `L(x, λ) = ⨅ u, (φ(x, u) - ⟨λ, u⟩)`. -/
def salmLagrangian (φ : H × H' → EReal) (x : H) (lam : H') : EReal :=
  ⨅ u : H', (φ (x, u) - (⟪lam, u⟫_ℝ : EReal))

/-- Definitional formula for `Papers.arxiv_2412_09077.salmLagrangian`. -/
theorem salmLagrangian_def (φ : H × H' → EReal) (x : H) (lam : H') :
    salmLagrangian φ x lam = ⨅ u : H', (φ (x, u) - (⟪lam, u⟫_ℝ : EReal)) := (rfl)

/-- Every perturbation `u` upper-bounds `salmLagrangian φ x lam`. -/
theorem salmLagrangian_le (φ : H × H' → EReal) (x : H) (lam u : H') :
    salmLagrangian φ x lam ≤ φ (x, u) - (⟪lam, u⟫_ℝ : EReal) :=
  iInf_le (fun u' ↦ φ (x, u') - (⟪lam, u'⟫_ℝ : EReal)) u

/-- Augmented Lagrangian `L_ρ(x, λ) = ⨅ u, (φ(x, u) - ⟨λ, u⟩ + (ρ / 2) ‖u‖²)`. -/
def salmAugmentedLagrangian (φ : H × H' → EReal) (ρ : ℝ) (x : H) (lam : H') : EReal :=
  ⨅ u : H', (φ (x, u) - (⟪lam, u⟫_ℝ : EReal) + (((ρ / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal))

/-- Definitional formula for `Papers.arxiv_2412_09077.salmAugmentedLagrangian`. -/
theorem salmAugmentedLagrangian_def (φ : H × H' → EReal) (ρ : ℝ) (x : H) (lam : H') :
    salmAugmentedLagrangian φ ρ x lam =
      ⨅ u : H', (φ (x, u) - (⟪lam, u⟫_ℝ : EReal) + (((ρ / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal)) :=
  (rfl)

/-- Primal–perturbation proximal subproblem objective
`(x, u) ↦ φ(x, u) + (τ / 2) ‖u‖_L² - ⟨λ̃, u⟩` in Algorithm 2. -/
def salmSubproblemObj (L : H' →L[ℝ] H') (φ : H × H' → EReal) (τ : ℝ) (lamTilde : H')
    (p : H × H') : EReal :=
  φ p + (((τ / 2 : ℝ) * normL L p.2 ^ 2 - ⟪lamTilde, p.2⟫_ℝ : ℝ) : EReal)

/-- Definitional formula for `Papers.arxiv_2412_09077.salmSubproblemObj`. -/
theorem salmSubproblemObj_def (L : H' →L[ℝ] H') (φ : H × H' → EReal) (τ : ℝ) (lamTilde : H')
    (p : H × H') :
    salmSubproblemObj L φ τ lamTilde p =
      φ p + (((τ / 2 : ℝ) * normL L p.2 ^ 2 - ⟪lamTilde, p.2⟫_ℝ : ℝ) : EReal) := (rfl)

end LagrangianDefs

section ProductConvexAndDual

/-- Canonical product inner-product bilinear pairing on `H × H'`,
`⟨(x₁, u₁), (x₂, u₂)⟩ = ⟪x₁, x₂⟫_ℝ + ⟪u₁, u₂⟫_ℝ`. -/
def prodInnerₗ (H H' : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] :
    (H × H') →ₗ[ℝ] (H × H') →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q : H × H' ↦ ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ)
    (fun p₁ p₂ q ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun r p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left]; ring)
    (fun p q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun r p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right]; ring)

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

@[simp, grind =]
theorem prodInnerₗ_apply_apply (p q : H × H') :
    prodInnerₗ H H' p q = ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ := (rfl)

@[simp, grind =]
theorem prodInnerₗ_flip : (prodInnerₗ H H').flip = prodInnerₗ H H' :=
  LinearMap.ext fun p ↦ LinearMap.ext fun q ↦ by
    rw [LinearMap.flip_apply, prodInnerₗ_apply_apply, prodInnerₗ_apply_apply,
      real_inner_comm p.1, real_inner_comm p.2]

theorem continuous_prodInnerₗ_apply (p : H × H') : Continuous (prodInnerₗ H H' p) :=
  (continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd)

/-- Membership in $\Gamma_0(\mathcal{H} \times \mathcal{H}')$: `φ : H × H' → EReal` is proper,
lower semicontinuous, and has convex real epigraph. -/
def IsClosedProperConvexProd (φ : H × H' → EReal) : Prop :=
  TauCeti.IsProper φ ∧ LowerSemicontinuous φ ∧ Convex ℝ {p : (H × H') × ℝ | φ p.1 ≤ p.2}

/-- Definitional formula for `Papers.arxiv_2412_09077.IsClosedProperConvexProd`. -/
theorem isClosedProperConvexProd_def (φ : H × H' → EReal) :
    IsClosedProperConvexProd φ ↔
      TauCeti.IsProper φ ∧ LowerSemicontinuous φ ∧ Convex ℝ {p : (H × H') × ℝ | φ p.1 ≤ p.2} :=
  (Iff.rfl)

@[simp, grind =]
theorem isClosedProperConvexProd_iff {φ : H × H' → EReal} :
    IsClosedProperConvexProd φ ↔
      TauCeti.IsProper φ ∧ LowerSemicontinuous φ ∧ Convex ℝ {p : (H × H') × ℝ | φ p.1 ≤ p.2} :=
  (Iff.rfl)

/-- Properness projection from `IsClosedProperConvexProd`. -/
theorem IsClosedProperConvexProd.isProper {φ : H × H' → EReal}
    (hφ : IsClosedProperConvexProd φ) : TauCeti.IsProper φ := hφ.1

/-- Lower semicontinuity projection from `IsClosedProperConvexProd`. -/
theorem IsClosedProperConvexProd.lowerSemicontinuous {φ : H × H' → EReal}
    (hφ : IsClosedProperConvexProd φ) : LowerSemicontinuous φ := hφ.2.1

/-- Epigraph convexity projection from `IsClosedProperConvexProd`. -/
theorem IsClosedProperConvexProd.convex_epigraph {φ : H × H' → EReal}
    (hφ : IsClosedProperConvexProd φ) : Convex ℝ {p : (H × H') × ℝ | φ p.1 ≤ p.2} := hφ.2.2

/-- Dual minimization objective `g(λ) = φ⋆(0, λ)` corresponding to `-inf_x L(x, λ)`. -/
def salmDualObj (φ : H × H' → EReal) (lam : H') : EReal :=
  TauCeti.fenchelConjugate (prodInnerₗ H H') φ (0, lam)

/-- Definitional formula for `Papers.arxiv_2412_09077.salmDualObj`. -/
theorem salmDualObj_def (φ : H × H' → EReal) (lam : H') :
    salmDualObj φ lam = TauCeti.fenchelConjugate (prodInnerₗ H H') φ (0, lam) := (rfl)

/-- Identification of the Fenchel-conjugate slice `salmDualObj φ lam` with `-inf_x L(x, λ)`. -/
theorem salmDualObj_eq_neg_iInf_salmLagrangian (φ : H × H' → EReal) (lam : H') :
    salmDualObj φ lam = -(⨅ x : H, salmLagrangian φ x lam) := by
  have hle (b : EReal) :
      -(⨅ x : H, salmLagrangian φ x lam) ≤ b ↔ salmDualObj φ lam ≤ b := by
    rw [EReal.neg_le, le_iInf_iff]
    simp only [salmLagrangian_def, le_iInf_iff, salmDualObj_def, TauCeti.fenchelConjugate_le_iff,
      Prod.forall, prodInnerₗ_apply_apply, inner_zero_right, zero_add]
    refine forall₂_congr fun x u ↦ ?_
    rw [real_inner_comm lam u, ← EReal.neg_sub_coe, EReal.neg_le]
  exact le_antisymm ((hle _).1 le_rfl) ((hle _).2 le_rfl)

/-- For proper `φ`, `salmDualObj φ` never takes the value `⊥`. -/
theorem salmDualObj_ne_bot {φ : H × H' → EReal} (hφ : TauCeti.IsProper φ) (lam : H') :
    salmDualObj φ lam ≠ ⊥ := by
  obtain ⟨p₀, hp₀⟩ := hφ.exists_ne_top
  exact TauCeti.fenchelConjugate_ne_bot (prodInnerₗ H H') hp₀ (0, lam)

/-- `salmDualObj φ` is always lower semicontinuous on `H'`. -/
theorem lowerSemicontinuous_salmDualObj (φ : H × H' → EReal) :
    LowerSemicontinuous (salmDualObj φ) := by
  have hlsc := TauCeti.lowerSemicontinuous_fenchelConjugate (prodInnerₗ H H')
    (continuous_prodInnerₗ_apply (H := H) (H' := H')) φ
  exact hlsc.comp (continuous_const.prodMk continuous_id)

/-- The real epigraph of `salmDualObj φ` is always convex. -/
theorem convex_epigraph_salmDualObj (φ : H × H' → EReal) :
    Convex ℝ {p : H' × ℝ | salmDualObj φ p.1 ≤ p.2} := by
  let incl : H' × ℝ →ₗ[ℝ] (H × H') × ℝ :=
    (((0 : H' →ₗ[ℝ] H).prod (LinearMap.id (R := ℝ) (M := H'))).comp (LinearMap.fst ℝ H' ℝ)).prod
      (LinearMap.snd ℝ H' ℝ)
  have heq : {p : H' × ℝ | salmDualObj φ p.1 ≤ p.2} =
      incl ⁻¹' {q : (H × H') × ℝ |
        TauCeti.fenchelConjugate (prodInnerₗ H H') φ q.1 ≤ q.2} := by
    ext p
    simp [incl, salmDualObj_def]
  rw [heq]
  exact (TauCeti.convex_epigraph_fenchelConjugate (prodInnerₗ H H') φ).linear_preimage incl

/-- Whenever `φ` is proper and `salmDualObj φ` is finite at some point, `salmDualObj φ` belongs
to $\Gamma_0(\mathcal{H}')$. -/
theorem isClosedProperConvex_salmDualObj_of_exists_ne_top {φ : H × H' → EReal}
    (hφ : TauCeti.IsProper φ) (hne : ∃ lam : H', salmDualObj φ lam ≠ ⊤) :
    IsClosedProperConvex (salmDualObj φ) :=
  isClosedProperConvex_iff.2
    ⟨TauCeti.isProper_iff.2 ⟨salmDualObj_ne_bot hφ, hne⟩,
      lowerSemicontinuous_salmDualObj φ, convex_epigraph_salmDualObj φ⟩

/-- First-order subgradient optimality for a global minimizer `(xNext, uNext)` of
`salmSubproblemObj L φ τ lamTilde`: `(0, lamTilde - τ • L uNext) ∈ ∂φ(xNext, uNext)`. -/
theorem mem_subdifferential_of_isMinOn_salmSubproblemObj {L : H' →L[ℝ] H'} {φ : H × H' → EReal}
    (hL : L.IsPositive) (hprop : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : (H × H') × ℝ | φ p.1 ≤ p.2}) {τ : ℝ} {lamTilde : H'}
    {xNext : H} {uNext : H'}
    (hmin : IsMinOn (salmSubproblemObj L φ τ lamTilde) Set.univ (xNext, uNext)) :
    ((0 : H), lamTilde - τ • L uNext) ∈
      TauCeti.subdifferential (prodInnerₗ H H') φ (xNext, uNext) := by
  have hne_top : φ (xNext, uNext) ≠ ⊤ := by
    obtain ⟨p₀, hp₀⟩ := hprop.exists_ne_top
    have hle := hmin (Set.mem_univ p₀)
    intro htop
    rw [salmSubproblemObj_def, htop, EReal.top_add_coe] at hle
    dsimp only [Set.mem_ofPred_eq] at hle
    rw [top_le_iff, salmSubproblemObj_def] at hle
    exact EReal.add_ne_top hp₀ (EReal.coe_ne_top _) hle
  have hne_bot : φ (xNext, uNext) ≠ ⊥ := hprop.ne_bot _
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (prodInnerₗ H H')
    (fun p ↦ hprop.ne_bot p) hne_top).2 fun p' hp' ↦ ?_
  set p : H × H' := (xNext, uNext)
  have hpt_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (φ p).toReal + ((τ / 2 : ℝ) * normL L uNext ^ 2 - ⟪lamTilde, uNext⟫_ℝ) ≤
        (1 - t) * (φ p).toReal + t * (φ p').toReal +
          ((τ / 2 : ℝ) * normL L (uNext + t • (p'.2 - uNext)) ^ 2 -
            ⟪lamTilde, uNext + t • (p'.2 - uNext)⟫_ℝ) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hsum : (1 - t) + t = 1 := by ring
    have hepi : φ ((1 - t) • p + t • p') ≤
        (((1 - t) * (φ p).toReal + t * (φ p').toReal : ℝ) : EReal) := by
      have hp_epi : (p, (φ p).toReal) ∈ {q : (H × H') × ℝ | φ q.1 ≤ q.2} := by
        simp [EReal.coe_toReal hne_top hne_bot]
      have hp'_epi : (p', (φ p').toReal) ∈ {q : (H × H') × ℝ | φ q.1 ≤ q.2} := by
        simp [EReal.coe_toReal hp' (hprop.ne_bot p')]
      simpa using hconv hp_epi hp'_epi h1t ht0 hsum
    have hmin_t := hmin (Set.mem_univ ((1 - t) • p + t • p'))
    have hmin_t' : salmSubproblemObj L φ τ lamTilde p ≤
        (((1 - t) * (φ p).toReal + t * (φ p').toReal : ℝ) : EReal) +
          (((τ / 2 : ℝ) * normL L (((1 - t) • p + t • p').2) ^ 2 -
            ⟪lamTilde, ((1 - t) • p + t • p').2⟫_ℝ : ℝ) : EReal) :=
      hmin_t.trans (add_le_add hepi le_rfl)
    rw [salmSubproblemObj_def, ← EReal.coe_toReal hne_top hne_bot, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_t'
    have hu_eq : ((1 - t) • p + t • p').2 = uNext + t • (p'.2 - uNext) := by
      simp only [Prod.snd_add, Prod.smul_snd, p]
      module
    rwa [hu_eq] at hmin_t'
  have hdiff_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ (φ p').toReal - (φ p).toReal + τ * ⟪L uNext, p'.2 - uNext⟫_ℝ +
        (t * (τ / 2)) * normL L (p'.2 - uNext) ^ 2 - ⟪lamTilde, p'.2 - uNext⟫_ℝ := by
    intro t ht
    have h1 := hpt_bound t ht
    have hnorm := normL_add_sq hL uNext (t • (p'.2 - uNext))
    rw [innerL_smul_right, innerL_def, normL_smul, abs_of_nonneg ht.1.le, mul_pow] at hnorm
    have hinner : ⟪lamTilde, uNext + t • (p'.2 - uNext)⟫_ℝ =
        ⟪lamTilde, uNext⟫_ℝ + t * ⟪lamTilde, p'.2 - uNext⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]
    rw [hnorm, hinner] at h1
    have hmul : 0 ≤ t * ((φ p').toReal - (φ p).toReal + τ * ⟪L uNext, p'.2 - uNext⟫_ℝ +
        (t * (τ / 2)) * normL L (p'.2 - uNext) ^ 2 - ⟪lamTilde, p'.2 - uNext⟫_ℝ) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul ht.1
  have htend : Tendsto
      (fun t : ℝ ↦ (φ p').toReal - (φ p).toReal + τ * ⟪L uNext, p'.2 - uNext⟫_ℝ +
        (t * (τ / 2)) * normL L (p'.2 - uNext) ^ 2 - ⟪lamTilde, p'.2 - uNext⟫_ℝ)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((φ p').toReal - (φ p).toReal + τ * ⟪L uNext, p'.2 - uNext⟫_ℝ +
        (0 * (τ / 2)) * normL L (p'.2 - uNext) ^ 2 - ⟪lamTilde, p'.2 - uNext⟫_ℝ)) :=
    (tendsto_const_nhds.add ((continuousWithinAt_id.mul_const _).mul_const _)).sub
      tendsto_const_nhds
  have hmem_nhds : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
  have hlim_nonneg : 0 ≤ (φ p').toReal - (φ p).toReal + τ * ⟪L uNext, p'.2 - uNext⟫_ℝ +
      (0 * (τ / 2)) * normL L (p'.2 - uNext) ^ 2 - ⟪lamTilde, p'.2 - uNext⟫_ℝ :=
    ge_of_tendsto htend (Eventually.mono hmem_nhds hdiff_bound)
  simp only [prodInnerₗ_apply_apply, Prod.snd_sub, inner_zero_right, zero_add, p]
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm lamTilde (p'.2 - uNext),
    real_inner_comm (L uNext) (p'.2 - uNext)]
  linarith

/-- Conjugate–subdifferential reciprocity from `∂φ(x, u)` to `∂(salmDualObj φ)(λ)`:
if `(0, λ) ∈ ∂φ(x, u)`, then `u ∈ ∂(salmDualObj φ)(λ)` and `salmDualObj φ λ ≠ ⊤`. -/
theorem mem_subdifferential_salmDualObj_of_mem_subdifferential_prod {φ : H × H' → EReal}
    {x : H} {u lam : H'}
    (hsub : ((0 : H), lam) ∈ TauCeti.subdifferential (prodInnerₗ H H') φ (x, u)) :
    u ∈ TauCeti.subdifferential (innerₗ H') (salmDualObj φ) lam ∧ salmDualObj φ lam ≠ ⊤ := by
  have hconj := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
    (prodInnerₗ H H') hsub
  have hbot : salmDualObj φ lam ≠ ⊥ :=
    TauCeti.ne_bot_of_mem_subdifferential (prodInnerₗ H H').flip hconj
  have htop : salmDualObj φ lam ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (prodInnerₗ H H').flip hconj
  refine ⟨(TauCeti.mem_subdifferential_iff (innerₗ H')).2 ⟨hbot, htop, fun lam' ↦ ?_⟩, htop⟩
  have hle := TauCeti.add_le_of_mem_subdifferential (prodInnerₗ H H').flip hconj (0, lam')
  simp only [LinearMap.flip_apply, prodInnerₗ_apply_apply, Prod.fst_sub, Prod.snd_sub,
    sub_zero, inner_zero_right, zero_add] at hle
  rw [real_inner_comm (lam' - lam) u] at hle
  simpa only [salmDualObj_def, innerₗ_apply_apply] using hle

/-- Identification of the primal–perturbation subproblem minimizer with the `L⁻¹`-preconditioned
proximal point of `salmDualObj φ` (`\eqref{eq:minmax1}`–`\eqref{eq:minmax3}`). -/
theorem eq_precondProx_salmDualObj_of_isMinOn_salmSubproblemObj {L : H' →L[ℝ] H'}
    [CompleteSpace H'] (hL : IsPosDefOp L) {φ : H × H' → EReal} (hprop : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : (H × H') × ℝ | φ p.1 ≤ p.2}) {τ : ℝ} (hτ : 0 < τ)
    {lamTilde : H'} {xNext : H} {uNext : H'}
    (hmin : IsMinOn (salmSubproblemObj L φ τ lamTilde) Set.univ (xNext, uNext)) :
    IsClosedProperConvex (salmDualObj φ) ∧
      lamTilde - τ • L uNext = precondProx (posDefInv L hL) (salmDualObj φ) τ lamTilde ∧
      uNext = τ⁻¹ • posDefInv L hL (lamTilde - (lamTilde - τ • L uNext)) := by
  have hsubφ := mem_subdifferential_of_isMinOn_salmSubproblemObj hL.isPositive hprop hconv hmin
  obtain ⟨hsub_dual, hne_top⟩ := mem_subdifferential_salmDualObj_of_mem_subdifferential_prod hsubφ
  have hdual_cpc := isClosedProperConvex_salmDualObj_of_exists_ne_top hprop ⟨_, hne_top⟩
  have hu_eq : τ⁻¹ • posDefInv L hL (lamTilde - (lamTilde - τ • L uNext)) = uNext := by
    rw [sub_sub_cancel, ContinuousLinearMap.map_smul, posDefInv_apply, smul_smul,
      inv_mul_cancel₀ hτ.ne', one_smul]
  have hprox : lamTilde - τ • L uNext =
      precondProx (posDefInv L hL) (salmDualObj φ) τ lamTilde := by
    rw [eq_precondProx_iff_mem_subdifferential (isPosDefOp_posDefInv hL) hdual_cpc hτ, hu_eq]
    exact hsub_dual
  exact ⟨hdual_cpc, hprox, hu_eq.symm⟩

end ProductConvexAndDual

end Papers.arxiv_2412_09077
