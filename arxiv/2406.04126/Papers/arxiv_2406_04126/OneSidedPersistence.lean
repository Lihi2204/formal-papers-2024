

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, "A
   characterization of $(μ,ν)$-dichotomies via admissibility", arXiv:2406.04126,
   https://arxiv.org/abs/2406.04126, DOI: https://doi.org/10.1002/mana.70005. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2406_04126.OneSidedAdmissibility

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# One-Sided Persistence of $(\mu, \nu)$-Dichotomies

Section 3.3 ("Persistence of $(\mu, \nu)$-dichotomy") of `mainFinal.tex`: closed-graph operator
reformulation of one-sided $(\mu, \nu)$-admissibility on
$(\ell_{\gamma, 0}^1, \ell_{\gamma, Z}^\infty)$, invertibility characterization of one-sided
$(\mu, \nu)$-dichotomies, persistence under small weighted linear perturbations, comparisons with
slowly-growing and $\lambda$-exponent robustness conditions, and the super-exponential
counterexample where bounded $\phi^\mu$-admissibility fails.

## Main declarations

* **Graph domain and admissibility operator**: `oneSidedAdmOpDomain`, `oneSidedAdmOpDomain_def`,
  `mem_oneSidedAdmOpDomain_iff`, `isClosed_oneSidedAdmOpDomain`,
  `completeSpace_oneSidedAdmOpDomain`, `oneSidedAdmOp`, `oneSidedAdmOp_apply`,
  `norm_oneSidedAdmOp_le`, `oneSidedAdmOp_bijective_iff_admissible`,
  `oneSidedAdmOp_isInvertible_iff_bijective`.
* **Operator-invertibility characterization**: `oneSided_dichotomy_to_bijective_admOp`,
  `oneSided_dichotomy_to_isInvertible_admOp`, `oneSided_dichotomy_to_exists_isInvertible_admOp`,
  `oneSided_bijective_admOp_to_dichotomy`, `oneSided_isInvertible_admOp_to_dichotomy`.
* **Persistence and robustness comparisons**: `oneSided_persistence_unif_bound`,
  `oneSided_persistence_of_le_mul`, `oneSided_robalt_le_unif_bound`,
  `not_unif_bound_le_mul_robalt_of_tendsto_ratio`.
* **Super-exponential counterexample**: `superExpGrowthRate`, `superExpGrowthRate_def`,
  `superExpGrowthRate_apply`, `isOneSidedGrowthRate_superExpGrowthRate`,
  `tendsto_superExpGrowthRate_ratio_atTop`, `silvaPhi`, `silvaPhi_def`, `silvaPhi_pos`,
  `silvaExampleOp`, `silvaExampleOp_def`, `silvaExampleOp_apply`, `silvaExample_evol`,
  `silvaExample_hasDichotomy`, `silvaExample_admitsDichotomy`, `silvaExampleRhs`,
  `silvaExampleRhs_def`, `silvaExampleRhs_zero`, `silvaExampleRhs_succ`,
  `bddAbove_range_norm_silvaExampleRhs`, `silvaExample_not_exists_bounded_sol`,
  `silvaExample_superExp`.

## Source correspondence

`mainFinal.tex`, Section 3.3 (lines 773–901):
* Lines 813–817, 834–838 (graph domain $\mathcal{D}(\mathbf{A}_j)$ and operator $\mathbf{A}_j$):
  `oneSidedAdmOpDomain`, `isClosed_oneSidedAdmOpDomain`, `completeSpace_oneSidedAdmOpDomain`,
  `oneSidedAdmOp`, `oneSidedAdmOp_bijective_iff_admissible`,
  `oneSidedAdmOp_isInvertible_iff_bijective`.
* Lines 821–828 (`\label{theo: reformulation charct dich}`):
  `oneSided_dichotomy_to_bijective_admOp`, `oneSided_dichotomy_to_isInvertible_admOp`,
  `oneSided_dichotomy_to_exists_isInvertible_admOp`, `oneSided_bijective_admOp_to_dichotomy`,
  `oneSided_isInvertible_admOp_to_dichotomy`.
* Lines 775–789, 833–865 (`\label{theo: persistance unif bound}`,
  `\eqref{eq: unif condition on Bn}`): `oneSided_persistence_unif_bound`.
* Lines 791–811 (`\label{remark: cond on Bn}`, `\eqref{eq: unif cond Bn remark}`,
  `\eqref{robalt}`): `oneSided_persistence_of_le_mul`, `oneSided_robalt_le_unif_bound`,
  `not_unif_bound_le_mul_robalt_of_tendsto_ratio`.
* Lines 869–897 (super-exponential counterexample): `superExpGrowthRate`,
  `isOneSidedGrowthRate_superExpGrowthRate`, `tendsto_superExpGrowthRate_ratio_atTop`, `silvaPhi`,
  `silvaExampleOp`, `silvaExample_evol`, `silvaExample_hasDichotomy`,
  `silvaExample_admitsDichotomy`, `silvaExampleRhs`, `bddAbove_range_norm_silvaExampleRhs`,
  `silvaExample_not_exists_bounded_sol`, `silvaExample_superExp`.

-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2406_04126

/-! ### Section 1: Graph domain and admissibility operator -/

section AdmOperator

section Domain

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Graph domain `𝒟(𝐀_γ) ⊆ ℓ_{γ, Z}^∞ × ℓ_{γ, 0}^1` endowed with the `ℓ^1`-product norm
`‖(x, y)‖ = ‖x‖_{∞, γ} + ‖y‖_{1, γ}` for sequences on `ℕ` satisfying
`x_{n+1} - A_n x_n = y_{n+1}`. -/
def oneSidedAdmOpDomain (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X) (γ : ℝ) :
    Submodule 𝕜 (WithLp 1 (OneSidedLInftySub 𝕜 hμ γ Z × OneSidedLOneZero 𝕜 hμ hν γ X)) where
  carrier := {p | ∀ n : ℕ,
    (p.fst : OneSidedLInfty hμ γ X) (n + 1) - A n ((p.fst : OneSidedLInfty hμ γ X) n) =
      (p.snd : OneSidedLOne hμ hν γ X) (n + 1)}
  zero_mem' n := by simp
  add_mem' {p q} hp hq n := by
    simp only [WithLp.add_fst, WithLp.add_snd, Submodule.coe_add, WeightedLp.add_apply, map_add]
    have hpn := hp n
    have hqn := hq n
    rw [← hpn, ← hqn]
    abel
  smul_mem' c {p} hp n := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, Submodule.coe_smul, WeightedLp.smul_apply,
      map_smul]
    rw [← hp n, smul_sub]

/-- Definitional carrier characterization of `oneSidedAdmOpDomain`. -/
theorem oneSidedAdmOpDomain_def (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X) (γ : ℝ) :
    (oneSidedAdmOpDomain A hμ hν Z γ :
      Set (WithLp 1 (OneSidedLInftySub 𝕜 hμ γ Z × OneSidedLOneZero 𝕜 hμ hν γ X))) =
      {p | ∀ n : ℕ,
        (p.fst : OneSidedLInfty hμ γ X) (n + 1) - A n ((p.fst : OneSidedLInfty hμ γ X) n) =
          (p.snd : OneSidedLOne hμ hν γ X) (n + 1)} :=
  rfl

/-- Membership characterization for `oneSidedAdmOpDomain`. -/
@[simp, grind =]
theorem mem_oneSidedAdmOpDomain_iff (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X) (γ : ℝ)
    (p : WithLp 1 (OneSidedLInftySub 𝕜 hμ γ Z × OneSidedLOneZero 𝕜 hμ hν γ X)) :
    p ∈ oneSidedAdmOpDomain A hμ hν Z γ ↔
      ∀ n : ℕ, (p.fst : OneSidedLInfty hμ γ X) (n + 1) -
        A n ((p.fst : OneSidedLInfty hμ γ X) n) =
        (p.snd : OneSidedLOne hμ hν γ X) (n + 1) :=
  Iff.rfl

/-- `oneSidedAdmOpDomain` is closed in `WithLp 1 (OneSidedLInftySub × OneSidedLOneZero)`. -/
theorem isClosed_oneSidedAdmOpDomain (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X) (γ : ℝ) :
    IsClosed (oneSidedAdmOpDomain A hμ hν Z γ :
      Set (WithLp 1 (OneSidedLInftySub 𝕜 hμ γ Z × OneSidedLOneZero 𝕜 hμ hν γ X))) := by
  let evalInfty (m : ℕ) :=
    (WeightedLp.evalCLM (p := ∞) 𝕜 m).comp
      ((OneSidedLInftySub 𝕜 hμ γ Z).subtypeL.comp
        (WithLp.fstL 1 𝕜 (OneSidedLInftySub 𝕜 hμ γ Z) (OneSidedLOneZero 𝕜 hμ hν γ X)))
  let evalOne (m : ℕ) :=
    (WeightedLp.evalCLM (p := 1) 𝕜 m).comp
      ((OneSidedLOneZero 𝕜 hμ hν γ X).subtypeL.comp
        (WithLp.sndL 1 𝕜 (OneSidedLInftySub 𝕜 hμ γ Z) (OneSidedLOneZero 𝕜 hμ hν γ X)))
  let res (n : ℕ) :
      WithLp 1 (OneSidedLInftySub 𝕜 hμ γ Z × OneSidedLOneZero 𝕜 hμ hν γ X) →L[𝕜] X :=
    (evalInfty (n + 1) - (A n).comp (evalInfty n)) - evalOne (n + 1)
  have hset : (oneSidedAdmOpDomain A hμ hν Z γ :
      Set (WithLp 1 (OneSidedLInftySub 𝕜 hμ γ Z × OneSidedLOneZero 𝕜 hμ hν γ X))) =
      ⋂ n : ℕ, res n ⁻¹' {(0 : X)} := by
    ext p
    simp only [SetLike.mem_coe, mem_oneSidedAdmOpDomain_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, res, evalInfty, evalOne, sub_apply, ContinuousLinearMap.comp_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      WeightedLp.evalCLM_apply, sub_eq_zero]
  rw [hset]
  exact isClosed_iInter fun n ↦ isClosed_singleton.preimage (res n).continuous

/-- Completeness of `oneSidedAdmOpDomain` when `X` is complete and `Z` is closed. -/
theorem completeSpace_oneSidedAdmOpDomain [CompleteSpace X] (A : ℕ → X →L[𝕜] X)
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    {Z : Submodule 𝕜 X} (hZ : IsClosed (Z : Set X)) (γ : ℝ) :
    CompleteSpace (oneSidedAdmOpDomain A hμ hν Z γ) :=
  have : CompleteSpace (OneSidedLInftySub 𝕜 hμ γ Z) := completeSpace_oneSidedLInftySub hμ γ hZ
  have : CompleteSpace (OneSidedLOneZero 𝕜 hμ hν γ X) := completeSpace_oneSidedLOneZero hμ hν γ
  (isClosed_oneSidedAdmOpDomain A hμ hν Z γ).completeSpace_coe

/-- Graph admissibility operator `𝐀_γ : 𝒟(𝐀_γ) →L[𝕜] ℓ_{γ, 0}^1(ℕ, X)` projecting `(x, y)` to
its residual `y`. -/
def oneSidedAdmOp (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X) (γ : ℝ) :
    oneSidedAdmOpDomain A hμ hν Z γ →L[𝕜] OneSidedLOneZero 𝕜 hμ hν γ X :=
  (WithLp.sndL 1 𝕜 (OneSidedLInftySub 𝕜 hμ γ Z) (OneSidedLOneZero 𝕜 hμ hν γ X)).comp
    (oneSidedAdmOpDomain A hμ hν Z γ).subtypeL

/-- Evaluation formula `oneSidedAdmOp ... p = p.1.snd`. -/
@[simp, grind =]
theorem oneSidedAdmOp_apply (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X) (γ : ℝ)
    (p : oneSidedAdmOpDomain A hμ hν Z γ) :
    oneSidedAdmOp A hμ hν Z γ p = p.1.snd := rfl

/-- Operator norm bound `‖oneSidedAdmOp ...‖ ≤ 1` with respect to the graph norm. -/
theorem norm_oneSidedAdmOp_le (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X) (γ : ℝ) :
    ‖oneSidedAdmOp A hμ hν Z γ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound (oneSidedAdmOp A hμ hν Z γ) zero_le_one fun p ↦ ?_
  rw [one_mul, oneSidedAdmOp_apply]
  exact WithLp.norm_snd_le _ p.1

/-- Bijectivity of `oneSidedAdmOp` is equivalent to proper `(ℓ_{γ, 0}^1, ℓ_{γ, Z}^∞)`
admissibility of `x_{n+1} - A_n x_n = y_{n+1}` on `ℕ`. -/
theorem oneSidedAdmOp_bijective_iff_admissible (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X) (γ : ℝ) :
    Function.Bijective (oneSidedAdmOp A hμ hν Z γ) ↔
      ∀ y : OneSidedLOneZero 𝕜 hμ hν γ X, ∃! x : OneSidedLInftySub 𝕜 hμ γ Z,
        ∀ n : ℕ, (x : OneSidedLInfty hμ γ X) (n + 1) -
          A n ((x : OneSidedLInfty hμ γ X) n) = (y : OneSidedLOne hμ hν γ X) (n + 1) := by
  constructor
  · intro hBij y
    obtain ⟨p, hp⟩ := hBij.2 y
    refine ⟨p.1.fst, fun n ↦ ?_, fun x' hx' ↦ ?_⟩
    · have hp_sol := (mem_oneSidedAdmOpDomain_iff A hμ hν Z γ p.1).mp p.2 n
      rwa [← oneSidedAdmOp_apply A hμ hν Z γ p, hp] at hp_sol
    · let q : WithLp 1 (OneSidedLInftySub 𝕜 hμ γ Z × OneSidedLOneZero 𝕜 hμ hν γ X) :=
        WithLp.toLp 1 (x', y)
      have hq : q ∈ oneSidedAdmOpDomain A hμ hν Z γ :=
        (mem_oneSidedAdmOpDomain_iff A hμ hν Z γ q).mpr fun n ↦ by simpa [q] using hx' n
      have hEq : (⟨q, hq⟩ : oneSidedAdmOpDomain A hμ hν Z γ) = p :=
        hBij.1 (by simp [hp.symm, q])
      exact congrArg (fun r : oneSidedAdmOpDomain A hμ hν Z γ ↦ r.1.fst) hEq
  · intro hAdm
    refine ⟨fun p₁ p₂ hEq ↦ ?_, fun y ↦ ?_⟩
    · have hSnd : p₁.1.snd = p₂.1.snd := by simpa using hEq
      have hFst : p₁.1.fst = p₂.1.fst :=
        (hAdm p₁.1.snd).unique ((mem_oneSidedAdmOpDomain_iff A hμ hν Z γ p₁.1).mp p₁.2)
          (fun n ↦ by rw [hSnd]; exact (mem_oneSidedAdmOpDomain_iff A hμ hν Z γ p₂.1).mp p₂.2 n)
      exact Subtype.ext ((WithLp.equiv 1 _).injective (Prod.ext hFst hSnd))
    · obtain ⟨x, hx, _⟩ := hAdm y
      let q : WithLp 1 (OneSidedLInftySub 𝕜 hμ γ Z × OneSidedLOneZero 𝕜 hμ hν γ X) :=
        WithLp.toLp 1 (x, y)
      refine ⟨⟨q, (mem_oneSidedAdmOpDomain_iff A hμ hν Z γ q).mpr
        fun n ↦ by simpa [q] using hx n⟩, ?_⟩
      simp [q]

/-- On a Banach space `X` with closed subspace `Z`, `oneSidedAdmOp` is invertible as a continuous
linear map if and only if it is bijective. -/
theorem oneSidedAdmOp_isInvertible_iff_bijective [CompleteSpace X] (A : ℕ → X →L[𝕜] X)
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    {Z : Submodule 𝕜 X} (hZ : IsClosed (Z : Set X)) (γ : ℝ) :
    (oneSidedAdmOp A hμ hν Z γ).IsInvertible ↔
      Function.Bijective (oneSidedAdmOp A hμ hν Z γ) :=
  have : CompleteSpace (oneSidedAdmOpDomain A hμ hν Z γ) :=
    completeSpace_oneSidedAdmOpDomain A hμ hν hZ γ
  have : CompleteSpace (OneSidedLOneZero 𝕜 hμ hν γ X) :=
    completeSpace_oneSidedLOneZero hμ hν γ
  ContinuousLinearMap.isInvertible_iff_bijective

end Domain

section Characterization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Under a one-sided `(μ, ν)`-dichotomy with `sup_{n ∈ ℕ} μ_n^{-ε} ν_n < +∞` (`0 ≤ ε < λ`) and
`0 < β < λ - ε`, both graph admissibility operators `oneSidedAdmOp` at `β` and `-β` for
`Z = ker (P 0)` are bijective. -/
theorem oneSided_dichotomy_to_bijective_admOp [CompleteSpace X]
    {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam eps β : ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ (-eps) * ν n))
    (hβ₀ : 0 < β) (hβ₁ : β < lam - eps) :
    Function.Bijective (oneSidedAdmOp A hμ hν (LinearMap.ker (P 0 : X →ₗ[𝕜] X)) β) ∧
    Function.Bijective (oneSidedAdmOp A hμ hν (LinearMap.ker (P 0 : X →ₗ[𝕜] X)) (-β)) := by
  have hAdmPos := oneSided_from_dichotomy_to_admissibility hμ hν hDich heps₀ heps₁ hGrowth
    (β := β) (by linarith) (by linarith)
  have hAdmNeg := oneSided_from_dichotomy_to_admissibility hμ hν hDich heps₀ heps₁ hGrowth
    (β := -β) (by linarith) (by linarith)
  exact ⟨(oneSidedAdmOp_bijective_iff_admissible A hμ hν _ β).mpr hAdmPos,
    (oneSidedAdmOp_bijective_iff_admissible A hμ hν _ (-β)).mpr hAdmNeg⟩

/-- Under a one-sided `(μ, ν)`-dichotomy with `sup_{n ∈ ℕ} μ_n^{-ε} ν_n < +∞` (`0 ≤ ε < λ`) and
`0 < β < λ - ε`, both graph admissibility operators `oneSidedAdmOp` at `β` and `-β` for
`Z = ker (P 0)` are invertible as continuous linear maps. -/
theorem oneSided_dichotomy_to_isInvertible_admOp [CompleteSpace X]
    {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam eps β : ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ (-eps) * ν n))
    (hβ₀ : 0 < β) (hβ₁ : β < lam - eps) :
    (oneSidedAdmOp A hμ hν (LinearMap.ker (P 0 : X →ₗ[𝕜] X)) β).IsInvertible ∧
    (oneSidedAdmOp A hμ hν (LinearMap.ker (P 0 : X →ₗ[𝕜] X)) (-β)).IsInvertible := by
  have hBij := oneSided_dichotomy_to_bijective_admOp hμ hν hDich heps₀ heps₁ hGrowth hβ₀ hβ₁
  exact ⟨(oneSidedAdmOp_isInvertible_iff_bijective A hμ hν (P 0).isClosed_ker β).mpr hBij.1,
    (oneSidedAdmOp_isInvertible_iff_bijective A hμ hν (P 0).isClosed_ker (-β)).mpr hBij.2⟩

/-- **Operator-invertibility characterization, forward direction**
(`\label{theo: reformulation charct dich}`): under a one-sided `(μ, ν)`-dichotomy with
`sup_{n ∈ ℕ} μ_n^{-ε} ν_n < +∞` (`0 ≤ ε < λ`), there exist a closed subspace `Z ⊆ X` and `β > 0`
such that `oneSidedAdmOp` is invertible at both `β` and `-β`. -/
theorem oneSided_dichotomy_to_exists_isInvertible_admOp [CompleteSpace X]
    {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam eps : ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ (-eps) * ν n)) :
    ∃ Z : Submodule 𝕜 X, IsClosed (Z : Set X) ∧
      ∃ β : ℝ, 0 < β ∧
        (oneSidedAdmOp A hμ hν Z β).IsInvertible ∧
        (oneSidedAdmOp A hμ hν Z (-β)).IsInvertible :=
  ⟨LinearMap.ker (P 0 : X →ₗ[𝕜] X), (P 0).isClosed_ker, (lam - eps) / 2, by linarith,
    oneSided_dichotomy_to_isInvertible_admOp hμ hν hDich heps₀ heps₁ hGrowth
      (by linarith) (by linarith)⟩

/-- If there exist a closed subspace `Z ⊆ X` and `β > 0` such that `oneSidedAdmOp` is bijective
at both `β` and `-β`, then `x_{n+1} = A_n x_n` admits a one-sided `(μ, ν)`-dichotomy. -/
theorem oneSided_bijective_admOp_to_dichotomy [CompleteSpace X]
    {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    {Z : Submodule 𝕜 X} (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hBijPos : Function.Bijective (oneSidedAdmOp A hμ hν Z β))
    (hBijNeg : Function.Bijective (oneSidedAdmOp A hμ hν Z (-β))) :
    AdmitsOneSidedMuNuDichotomy A μ ν :=
  oneSided_admissibility_to_dichotomy hμ hν hZ hβ
    ((oneSidedAdmOp_bijective_iff_admissible A hμ hν Z β).mp hBijPos)
    ((oneSidedAdmOp_bijective_iff_admissible A hμ hν Z (-β)).mp hBijNeg)

/-- **Operator-invertibility characterization, converse direction**
(`\label{theo: reformulation charct dich}`): if there exist a closed subspace `Z ⊆ X` and `β > 0`
such that `oneSidedAdmOp` is invertible at both `β` and `-β`, then `x_{n+1} = A_n x_n` admits a
one-sided `(μ, ν)`-dichotomy. -/
theorem oneSided_isInvertible_admOp_to_dichotomy [CompleteSpace X]
    {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    {Z : Submodule 𝕜 X} (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hInvPos : (oneSidedAdmOp A hμ hν Z β).IsInvertible)
    (hInvNeg : (oneSidedAdmOp A hμ hν Z (-β)).IsInvertible) :
    AdmitsOneSidedMuNuDichotomy A μ ν :=
  oneSided_bijective_admOp_to_dichotomy hμ hν hZ hβ hInvPos.bijective hInvNeg.bijective

end Characterization

end AdmOperator

/-! ### Section 2: Persistence under small linear perturbations -/

section Persistence

section PerturbedSystem

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private def oneSidedPertSeq (B : ℕ → X →L[𝕜] X) (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => B n (x n)

private lemma oneSidedOneWeight_mul_pert_le {μ ν γ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) {c β j : ℝ} (hc : 0 ≤ c) (hj : j ≤ β)
    (hγ_pos : ∀ n : ℕ, 0 < γ n) {B : ℕ → X →L[𝕜] X}
    (hB : ∀ n : ℕ, ‖B n‖ ≤ c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) (n : ℕ) :
    oneSidedOneWeight μ ν j (n + 1) * ‖B n‖ ≤ c * γ n * oneSidedInftyWeight μ j n := by
  have hμn := hμ.pos n
  have hμn1 := hμ.pos (n + 1)
  have hνn1 : 0 < ν (n + 1) := lt_of_lt_of_le zero_lt_one (hν (n + 1))
  have hw_pos : 0 ≤ (μ (n + 1)) ^ j * ν (n + 1) :=
    mul_nonneg (Real.rpow_nonneg hμn1.le j) hνn1.le
  have hpow_eq : (μ (n + 1)) ^ j * ν (n + 1) *
      (c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) =
      c * γ n * (μ n) ^ j * (μ n / μ (n + 1)) ^ (β - j) := by
    rw [Real.div_rpow hμn.le hμn1.le, Real.rpow_sub hμn, Real.rpow_sub hμn1]
    field_simp
  have hratio_le : (μ n / μ (n + 1)) ^ (β - j) ≤ 1 :=
    Real.rpow_le_one (hμ.div_pos n (n + 1)).le (hμ.div_le_one_of_le (Nat.le_succ n))
      (sub_nonneg.mpr hj)
  have hcg : 0 ≤ c * γ n * (μ n) ^ j :=
    mul_nonneg (mul_nonneg hc (hγ_pos n).le) (Real.rpow_nonneg hμn.le j)
  calc oneSidedOneWeight μ ν j (n + 1) * ‖B n‖
      = (μ (n + 1)) ^ j * ν (n + 1) * ‖B n‖ := by rw [oneSidedOneWeight_def]
    _ ≤ (μ (n + 1)) ^ j * ν (n + 1) *
          (c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) :=
        mul_le_mul_of_nonneg_left (hB n) hw_pos
    _ = c * γ n * (μ n) ^ j * (μ n / μ (n + 1)) ^ (β - j) := hpow_eq
    _ ≤ c * γ n * (μ n) ^ j := mul_le_of_le_one_right hcg hratio_le
    _ = c * γ n * oneSidedInftyWeight μ j n := by rw [oneSidedInftyWeight_def]

private lemma oneSidedPertSeq_weight_le {μ ν γ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X} {c β j : ℝ} (hc : 0 ≤ c) (hj : j ≤ β)
    (hγ_pos : ∀ n : ℕ, 0 < γ n) {B : ℕ → X →L[𝕜] X}
    (hB : ∀ n : ℕ, ‖B n‖ ≤ c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β))
    (x : OneSidedLInftySub 𝕜 hμ j Z) (n : ℕ) :
    oneSidedOneWeight μ ν j (n + 1) *
        ‖oneSidedPertSeq B (x : OneSidedLInfty hμ j X) (n + 1)‖ ≤
      c * ‖x‖ * γ n := by
  have hBw := oneSidedOneWeight_mul_pert_le hμ hν hc hj hγ_pos hB n
  have h1 : oneSidedOneWeight μ ν j (n + 1) * ‖B n ((x : OneSidedLInfty hμ j X) n)‖ ≤
      oneSidedOneWeight μ ν j (n + 1) * (‖B n‖ * ‖(x : OneSidedLInfty hμ j X) n‖) :=
    mul_le_mul_of_nonneg_left ((B n).le_opNorm _) (oneSidedOneWeight_pos hμ hν j (n + 1)).le
  have h2 : (oneSidedOneWeight μ ν j (n + 1) * ‖B n‖) * ‖(x : OneSidedLInfty hμ j X) n‖ ≤
      (c * γ n * oneSidedInftyWeight μ j n) * ‖(x : OneSidedLInfty hμ j X) n‖ :=
    mul_le_mul_of_nonneg_right hBw (norm_nonneg _)
  have h3 : c * γ n * (oneSidedInftyWeight μ j n * ‖(x : OneSidedLInfty hμ j X) n‖) ≤
      c * γ n * ‖x‖ :=
    mul_le_mul_of_nonneg_left
      (WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero (x : OneSidedLInfty hμ j X) n)
      (mul_nonneg hc (hγ_pos n).le)
  calc oneSidedOneWeight μ ν j (n + 1) *
        ‖oneSidedPertSeq B (x : OneSidedLInfty hμ j X) (n + 1)‖
      = oneSidedOneWeight μ ν j (n + 1) * ‖B n ((x : OneSidedLInfty hμ j X) n)‖ := rfl
    _ ≤ oneSidedOneWeight μ ν j (n + 1) * (‖B n‖ * ‖(x : OneSidedLInfty hμ j X) n‖) := h1
    _ = (oneSidedOneWeight μ ν j (n + 1) * ‖B n‖) * ‖(x : OneSidedLInfty hμ j X) n‖ := by ring
    _ ≤ (c * γ n * oneSidedInftyWeight μ j n) * ‖(x : OneSidedLInfty hμ j X) n‖ := h2
    _ = c * γ n * (oneSidedInftyWeight μ j n * ‖(x : OneSidedLInfty hμ j X) n‖) := by ring
    _ ≤ c * γ n * ‖x‖ := h3
    _ = c * ‖x‖ * γ n := by ring

private lemma oneSidedPertSeq_summable {μ ν γ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X} {c β j : ℝ} (hc : 0 ≤ c) (hj : j ≤ β)
    (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ_sum : Summable γ) {B : ℕ → X →L[𝕜] X}
    (hB : ∀ n : ℕ, ‖B n‖ ≤ c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β))
    (x : OneSidedLInftySub 𝕜 hμ j Z) :
    Summable fun m : ℕ ↦
      oneSidedOneWeight μ ν j m * ‖oneSidedPertSeq B (x : OneSidedLInfty hμ j X) m‖ := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (oneSidedOneWeight_pos hμ hν j _).le (norm_nonneg _))
    (fun n ↦ oneSidedPertSeq_weight_le hμ hν hc hj hγ_pos hB x n)
    (hγ_sum.mul_left (c * ‖x‖))

private def oneSidedPertOp {μ ν γ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X) {c β j : ℝ} (hc : 0 ≤ c) (hj : j ≤ β)
    (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ_sum : Summable γ) {B : ℕ → X →L[𝕜] X}
    (hB : ∀ n : ℕ, ‖B n‖ ≤ c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) :
    OneSidedLInftySub 𝕜 hμ j Z →L[𝕜] OneSidedLOneZero 𝕜 hμ hν j X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨WeightedLp.ofSummableOne (oneSidedPertSeq B (x : OneSidedLInfty hμ j X))
          (oneSidedPertSeq_summable hμ hν hc hj hγ_pos hγ_sum hB x), by
            rw [mem_oneSidedLOneZero_iff]
            simp [oneSidedPertSeq]⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext <| by
        ext m
        rcases m with _ | n <;> simp [oneSidedPertSeq, map_add]
      map_smul' := fun a x ↦ Subtype.ext <| by
        ext m
        rcases m with _ | n <;> simp [oneSidedPertSeq, map_smul] }
    (c * ∑' n : ℕ, γ n) fun x ↦ by
      have hsum := oneSidedPertSeq_summable hμ hν hc hj hγ_pos hγ_sum hB x
      change ‖WeightedLp.ofSummableOne (oneSidedPertSeq B (x : OneSidedLInfty hμ j X)) hsum‖ ≤
        (c * ∑' n : ℕ, γ n) * ‖x‖
      rw [WeightedLp.norm_eq_tsum_mul_norm_one]
      simp only [WeightedLp.ofSummableOne_apply]
      rw [hsum.tsum_eq_zero_add]
      have h0 : oneSidedOneWeight μ ν j 0 *
          ‖oneSidedPertSeq B (x : OneSidedLInfty hμ j X) 0‖ = 0 := by
        simp [oneSidedPertSeq]
      rw [h0, zero_add]
      calc (∑' n : ℕ, oneSidedOneWeight μ ν j (n + 1) *
              ‖oneSidedPertSeq B (x : OneSidedLInfty hμ j X) (n + 1)‖)
          ≤ ∑' n : ℕ, c * ‖x‖ * γ n :=
            ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum
              (fun n ↦ oneSidedPertSeq_weight_le hμ hν hc hj hγ_pos hB x n)
              (hγ_sum.mul_left (c * ‖x‖))
        _ = (c * ∑' n : ℕ, γ n) * ‖x‖ := by rw [tsum_mul_left]; ring

private lemma norm_oneSidedPertOp_le {μ ν γ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X) {c β j : ℝ} (hc : 0 ≤ c) (hj : j ≤ β)
    (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ_sum : Summable γ) {B : ℕ → X →L[𝕜] X}
    (hB : ∀ n : ℕ, ‖B n‖ ≤ c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) :
    ‖oneSidedPertOp hμ hν Z hc hj hγ_pos hγ_sum hB‖ ≤ c * ∑' n : ℕ, γ n :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg hc (tsum_nonneg fun n ↦ (hγ_pos n).le)) _

private lemma oneSided_perturbed_admOp_isInvertible [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν γ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    {Z : Submodule 𝕜 X} (hZ : IsClosed (Z : Set X)) {c β j : ℝ} (hc : 0 ≤ c) (hj : j ≤ β)
    (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ_sum : Summable γ) {B : ℕ → X →L[𝕜] X}
    (hB : ∀ n : ℕ, ‖B n‖ ≤ c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β))
    (hInv : (oneSidedAdmOp A hμ hν Z j -
      (oneSidedPertOp hμ hν Z hc hj hγ_pos hγ_sum hB).comp
        ((WithLp.fstL 1 𝕜 (OneSidedLInftySub 𝕜 hμ j Z)
          (OneSidedLOneZero 𝕜 hμ hν j X)).comp
            (oneSidedAdmOpDomain A hμ hν Z j).subtypeL)).IsInvertible) :
    (oneSidedAdmOp (fun n ↦ A n + B n) hμ hν Z j).IsInvertible := by
  rw [oneSidedAdmOp_isInvertible_iff_bijective _ hμ hν hZ j,
    oneSidedAdmOp_bijective_iff_admissible]
  let P_j := oneSidedPertOp hμ hν Z hc hj hγ_pos hγ_sum hB
  let F_j :=
    (WithLp.fstL 1 𝕜 (OneSidedLInftySub 𝕜 hμ j Z) (OneSidedLOneZero 𝕜 hμ hν j X)).comp
      (oneSidedAdmOpDomain A hμ hν Z j).subtypeL
  let T_j := oneSidedAdmOp A hμ hν Z j - P_j.comp F_j
  have hBij : Function.Bijective T_j := hInv.bijective
  have hP_eval : ∀ (x : OneSidedLInftySub 𝕜 hμ j Z) (n : ℕ),
      (P_j x : OneSidedLOne hμ hν j X) (n + 1) = B n ((x : OneSidedLInfty hμ j X) n) :=
    fun x n ↦ by simp [P_j, oneSidedPertOp, oneSidedPertSeq]
  intro y
  obtain ⟨p, hp⟩ := hBij.2 y
  refine ⟨p.1.fst, fun n ↦ ?_, fun x' hx' ↦ ?_⟩
  · have hp_dom := (mem_oneSidedAdmOpDomain_iff A hμ hν Z j p.1).mp p.2 n
    have hp_eval : (p.1.snd : OneSidedLOne hμ hν j X) (n + 1) -
        B n ((p.1.fst : OneSidedLInfty hμ j X) n) = (y : OneSidedLOne hμ hν j X) (n + 1) := by
      have hTp := congrArg (fun z : OneSidedLOneZero 𝕜 hμ hν j X ↦
        (z : OneSidedLOne hμ hν j X) (n + 1)) hp
      simpa [T_j, P_j, F_j, hP_eval] using hTp
    rw [add_apply, ← hp_eval, ← hp_dom]
    abel
  · let y' : OneSidedLOneZero 𝕜 hμ hν j X := y + P_j x'
    let q : WithLp 1 (OneSidedLInftySub 𝕜 hμ j Z × OneSidedLOneZero 𝕜 hμ hν j X) :=
      WithLp.toLp 1 (x', y')
    have hq : q ∈ oneSidedAdmOpDomain A hμ hν Z j :=
      (mem_oneSidedAdmOpDomain_iff A hμ hν Z j q).mpr fun n ↦ by
        have hxn := hx' n
        rw [add_apply] at hxn
        have hy'_n : (q.snd : OneSidedLOne hμ hν j X) (n + 1) =
            (y : OneSidedLOne hμ hν j X) (n + 1) + B n ((x' : OneSidedLInfty hμ j X) n) := by
          simp [q, y', P_j, hP_eval]
        rw [show q.fst = x' from rfl, hy'_n, ← hxn]
        abel
    have hTq : T_j ⟨q, hq⟩ = T_j p := by
      rw [hp]
      apply Subtype.ext
      ext m
      simp [T_j, P_j, F_j, q, y']
    exact congrArg (fun r : oneSidedAdmOpDomain A hμ hν Z j ↦ r.1.fst) (hBij.1 hTq)

/-- **Persistence of one-sided $(\mu, \nu)$-dichotomy** (`\label{theo: persistance unif bound}`):
if `x_{n+1} = A_n x_n` admits a one-sided `(μ, ν)`-dichotomy with exponent `λ > 0` and growth
condition `sup_{n ∈ ℕ} μ_n^{-ε} ν_n < +∞` (`0 ≤ ε < λ`), `0 < β < λ - ε`, and `(γ_n)_{n ∈ ℕ}` is
a positive summable sequence, then for sufficiently small `c > 0`, any perturbation
`(B_n)_{n ∈ ℕ}` with `‖B_n‖ ≤ c γ_n μ_n^β / (ν_{n+1} μ_{n+1}^β)` preserves the one-sided
`(μ, ν)`-dichotomy. -/
theorem oneSided_persistence_unif_bound [CompleteSpace X]
    {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam eps β : ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ_sum : Summable γ)
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ (-eps) * ν n))
    (hβ₀ : 0 < β) (hβ₁ : β < lam - eps) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ → ∀ B : ℕ → X →L[𝕜] X,
      (∀ n : ℕ, ‖B n‖ ≤ c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) →
      AdmitsOneSidedMuNuDichotomy (fun n ↦ A n + B n) μ ν := by
  let Z : Submodule 𝕜 X := LinearMap.ker (P 0 : X →ₗ[𝕜] X)
  have hZ : IsClosed (Z : Set X) := (P 0).isClosed_ker
  have hInv := oneSided_dichotomy_to_isInvertible_admOp hμ hν hDich heps₀ heps₁ hGrowth hβ₀ hβ₁
  have : CompleteSpace (oneSidedAdmOpDomain A hμ hν Z β) :=
    completeSpace_oneSidedAdmOpDomain A hμ hν hZ β
  have : CompleteSpace (oneSidedAdmOpDomain A hμ hν Z (-β)) :=
    completeSpace_oneSidedAdmOpDomain A hμ hν hZ (-β)
  have : CompleteSpace (OneSidedLOneZero 𝕜 hμ hν β X) :=
    completeSpace_oneSidedLOneZero hμ hν β
  have : CompleteSpace (OneSidedLOneZero 𝕜 hμ hν (-β) X) :=
    completeSpace_oneSidedLOneZero hμ hν (-β)
  obtain ⟨δPos, hδPos, hBallPos⟩ := Metric.isOpen_iff.mp
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible (𝕜 := 𝕜)
      (E := ↥(oneSidedAdmOpDomain A hμ hν Z β)) (F := OneSidedLOneZero 𝕜 hμ hν β X))
    (oneSidedAdmOp A hμ hν Z β) hInv.1
  obtain ⟨δNeg, hδNeg, hBallNeg⟩ := Metric.isOpen_iff.mp
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible (𝕜 := 𝕜)
      (E := ↥(oneSidedAdmOpDomain A hμ hν Z (-β))) (F := OneSidedLOneZero 𝕜 hμ hν (-β) X))
    (oneSidedAdmOp A hμ hν Z (-β)) hInv.2
  let δ : ℝ := min δPos δNeg
  have hδ : 0 < δ := lt_min hδPos hδNeg
  let S : ℝ := ∑' n : ℕ, γ n
  have hS : 0 < S := hγ_sum.tsum_pos (fun n ↦ (hγ_pos n).le) 0 (hγ_pos 0)
  refine ⟨δ / S, div_pos hδ hS, fun c hc₀ hc B hB ↦ ?_⟩
  have hDist (j : ℝ) (hj : j ≤ β) :
      dist (oneSidedAdmOp A hμ hν Z j -
        (oneSidedPertOp hμ hν Z hc₀.le hj hγ_pos hγ_sum hB).comp
          ((WithLp.fstL 1 𝕜 (OneSidedLInftySub 𝕜 hμ j Z)
            (OneSidedLOneZero 𝕜 hμ hν j X)).comp (oneSidedAdmOpDomain A hμ hν Z j).subtypeL))
        (oneSidedAdmOp A hμ hν Z j) < δ := by
    rw [@dist_eq_norm (↥(oneSidedAdmOpDomain A hμ hν Z j) →L[𝕜] OneSidedLOneZero 𝕜 hμ hν j X) _,
      sub_sub_cancel_left, ContinuousLinearMap.opNorm_neg]
    have hFst : ‖(WithLp.fstL 1 𝕜 (OneSidedLInftySub 𝕜 hμ j Z)
        (OneSidedLOneZero 𝕜 hμ hν j X)).comp (oneSidedAdmOpDomain A hμ hν Z j).subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
        rw [one_mul]; exact WithLp.norm_fst_le _ p.1
    have hnorm : ‖(oneSidedPertOp hμ hν Z hc₀.le hj hγ_pos hγ_sum hB).comp
        ((WithLp.fstL 1 𝕜 (OneSidedLInftySub 𝕜 hμ j Z)
          (OneSidedLOneZero 𝕜 hμ hν j X)).comp
            (oneSidedAdmOpDomain A hμ hν Z j).subtypeL)‖ ≤ c * S :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (norm_oneSidedPertOp_le hμ hν Z hc₀.le hj hγ_pos hγ_sum hB) hFst
          (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg hc₀.le hS.le)).trans_eq (mul_one _)
    exact hnorm.trans_lt ((lt_div_iff₀ hS).mp hc)
  have hInvPos := oneSided_perturbed_admOp_isInvertible hμ hν hZ hc₀.le le_rfl hγ_pos hγ_sum hB
    (hBallPos ((hDist β le_rfl).trans_le (min_le_left _ _)))
  have hInvNeg := oneSided_perturbed_admOp_isInvertible hμ hν hZ hc₀.le (by linarith) hγ_pos
    hγ_sum hB (hBallNeg ((hDist (-β) (by linarith)).trans_le (min_le_right _ _)))
  exact oneSided_isInvertible_admOp_to_dichotomy hμ hν hZ hβ₀ hInvPos hInvNeg

/-- **One-sided persistence under non-superexponential growth** (`\label{remark: cond on Bn}`,
`\eqref{eq: unif cond Bn remark}`): when `μ (n + 1) ≤ K * μ n` for some `K > 0` and all `n : ℕ`,
the perturbation bound reduces to `‖B n‖ ≤ c * γ n / ν (n + 1)` for `c > 0` sufficiently small. -/
theorem oneSided_persistence_of_le_mul [CompleteSpace X]
    {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam eps : ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ_sum : Summable γ)
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ (-eps) * ν n))
    (hGrow : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, μ (n + 1) ≤ K * μ n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ → ∀ B : ℕ → X →L[𝕜] X,
      (∀ n : ℕ, ‖B n‖ ≤ c * γ n / ν (n + 1)) →
      AdmitsOneSidedMuNuDichotomy (fun n ↦ A n + B n) μ ν := by
  obtain ⟨K, hK, hK_le⟩ := hGrow
  let β : ℝ := (lam - eps) / 2
  have hβ₀ : 0 < β := by dsimp [β]; linarith
  have hβ₁ : β < lam - eps := by dsimp [β]; linarith
  obtain ⟨c₀, hc₀, hPers⟩ := oneSided_persistence_unif_bound hμ hν hγ_pos hγ_sum hDich
    heps₀ heps₁ hGrowth hβ₀ hβ₁
  have hKpow : 0 < K ^ β := Real.rpow_pos_of_pos hK β
  refine ⟨c₀ / K ^ β, div_pos hc₀ hKpow, fun c hc_pos hc_lt B hB ↦ ?_⟩
  refine hPers (c * K ^ β) (mul_pos hc_pos hKpow) ((lt_div_iff₀ hKpow).mp hc_lt) B fun n ↦ ?_
  have hμn := hμ.pos n
  have hμn1 := hμ.pos (n + 1)
  have hνn1 : 0 < ν (n + 1) := lt_of_lt_of_le zero_lt_one (hν (n + 1))
  have hpow_le : (μ (n + 1)) ^ β ≤ K ^ β * (μ n) ^ β := by
    calc (μ (n + 1)) ^ β ≤ (K * μ n) ^ β := Real.rpow_le_rpow hμn1.le (hK_le n) hβ₀.le
      _ = K ^ β * (μ n) ^ β := Real.mul_rpow hK.le hμn.le
  have hone_le : 1 ≤ K ^ β * (μ n) ^ β / (μ (n + 1)) ^ β :=
    (one_le_div (Real.rpow_pos_of_pos hμn1 β)).mpr hpow_le
  have hcg : 0 ≤ c * γ n / ν (n + 1) :=
    div_nonneg (mul_nonneg hc_pos.le (hγ_pos n).le) hνn1.le
  calc ‖B n‖ ≤ c * γ n / ν (n + 1) := hB n
    _ ≤ (c * γ n / ν (n + 1)) * (K ^ β * (μ n) ^ β / (μ (n + 1)) ^ β) :=
        le_mul_of_one_le_right hcg hone_le
    _ = c * K ^ β * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β) := by ring

end PerturbedSystem

section Comparison

/-- For a one-sided growth rate `μ`, weights `ν` with `1 ≤ ν n`, `0 ≤ γ n`, `0 ≤ c`, and `β ≤ λ`,
the `λ`-exponent perturbation bound (`\eqref{robalt}`) implies the `β`-exponent perturbation bound
(`\eqref{eq: unif condition on Bn}`). -/
theorem oneSided_robalt_le_unif_bound {μ ν γ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) (hγ : ∀ n : ℕ, 0 ≤ γ n) {c lam β : ℝ} (hc : 0 ≤ c) (hβ : β ≤ lam)
    (n : ℕ) :
    c * γ n * (μ n) ^ lam / (ν (n + 1) * (μ (n + 1)) ^ lam) ≤
      c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β) := by
  have hμn := hμ.pos n
  have hμn1 := hμ.pos (n + 1)
  have hνn1 : 0 < ν (n + 1) := lt_of_lt_of_le zero_lt_one (hν (n + 1))
  have hrpow : (μ n / μ (n + 1)) ^ lam ≤ (μ n / μ (n + 1)) ^ β :=
    Real.rpow_le_rpow_of_exponent_ge (hμ.div_pos n (n + 1))
      (hμ.div_le_one_of_le (Nat.le_succ n)) hβ
  rw [Real.div_rpow hμn.le hμn1.le, Real.div_rpow hμn.le hμn1.le] at hrpow
  have hcg : 0 ≤ c * γ n / ν (n + 1) := div_nonneg (mul_nonneg hc (hγ n)) hνn1.le
  calc c * γ n * (μ n) ^ lam / (ν (n + 1) * (μ (n + 1)) ^ lam)
      = (c * γ n / ν (n + 1)) * ((μ n) ^ lam / (μ (n + 1)) ^ lam) := by ring
    _ ≤ (c * γ n / ν (n + 1)) * ((μ n) ^ β / (μ (n + 1)) ^ β) :=
        mul_le_mul_of_nonneg_left hrpow hcg
    _ = c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β) := by ring

/-- When `μ (n + 1) / μ n → +∞` and `β < λ`, no constant `C` bounds `(μ n / μ (n + 1)) ^ β` by
`C * (μ n / μ (n + 1)) ^ λ` uniformly in `n`, so the converse of `\eqref{robalt}` implying
`\eqref{eq: unif condition on Bn}` fails for super-exponential growth rates. -/
theorem not_unif_bound_le_mul_robalt_of_tendsto_ratio {μ : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ)
    (hRatio : Tendsto (fun n : ℕ ↦ μ (n + 1) / μ n) atTop atTop)
    {β lam : ℝ} (hβ : β < lam) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, (μ n / μ (n + 1)) ^ β ≤ C * (μ n / μ (n + 1)) ^ lam := by
  rintro ⟨C, hC⟩
  have hle : ∀ n : ℕ, (μ (n + 1) / μ n) ^ (lam - β) ≤ C := fun n ↦ by
    have hr := hμ.div_pos n (n + 1)
    have hpow : (μ n / μ (n + 1)) ^ lam > 0 := Real.rpow_pos_of_pos hr lam
    have hdiv : (μ n / μ (n + 1)) ^ β / (μ n / μ (n + 1)) ^ lam ≤ C :=
      (div_le_iff₀ hpow).mpr (hC n)
    have heq : (μ (n + 1) / μ n) ^ (lam - β) =
        (μ n / μ (n + 1)) ^ β / (μ n / μ (n + 1)) ^ lam := by
      rw [← Real.rpow_sub hr, ← inv_div (μ n) (μ (n + 1)), Real.inv_rpow hr.le,
        ← Real.rpow_neg hr.le, neg_sub]
    rwa [heq]
  have htend : Tendsto (fun n : ℕ ↦ (μ (n + 1) / μ n) ^ (lam - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ)).comp hRatio
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend (C + 1)
  linarith [hN N le_rfl, hle N]

end Comparison

end Persistence

/-! ### Section 3: Super-exponential counterexample -/

section SuperExpCounterexample

/-- Super-exponential growth rate `μ_n = exp (exp n)` on `ℕ`. -/
def superExpGrowthRate (n : ℕ) : ℝ := Real.exp (Real.exp n)

/-- Definitional unfolding of `superExpGrowthRate`. -/
theorem superExpGrowthRate_def (n : ℕ) : superExpGrowthRate n = Real.exp (Real.exp n) := rfl

/-- Evaluation formula for `superExpGrowthRate`. -/
@[simp, grind =]
theorem superExpGrowthRate_apply (n : ℕ) : superExpGrowthRate n = Real.exp (Real.exp n) := rfl

/-- `superExpGrowthRate` is a one-sided growth rate. -/
theorem isOneSidedGrowthRate_superExpGrowthRate : IsOneSidedGrowthRate superExpGrowthRate :=
  ⟨fun _ ↦ Real.exp_pos _,
    fun _ _ hmn ↦ Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (Nat.cast_lt.mpr hmn)),
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)⟩

/-- Adjacent ratios `superExpGrowthRate (n + 1) / superExpGrowthRate n` tend to `+∞`. -/
theorem tendsto_superExpGrowthRate_ratio_atTop :
    Tendsto (fun n : ℕ ↦ superExpGrowthRate (n + 1) / superExpGrowthRate n) atTop atTop := by
  have heq : (fun n : ℕ ↦ superExpGrowthRate (n + 1) / superExpGrowthRate n) =
      fun n : ℕ ↦ Real.exp (Real.exp n * (Real.exp 1 - 1)) := by
    ext n
    rw [superExpGrowthRate_apply, superExpGrowthRate_apply, ← Real.exp_sub, Nat.cast_add,
      Nat.cast_one, Real.exp_add]
    ring_nf
  rw [heq]
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  exact Real.tendsto_exp_atTop.comp
    ((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const he1)

/-- Scaling weight `φ_n^μ = μ_n / (μ_{n+1} - μ_n)` appearing in the super-exponential
counterexample. -/
def silvaPhi (μ : ℕ → ℝ) (n : ℕ) : ℝ := μ n / (μ (n + 1) - μ n)

/-- Definitional unfolding of `silvaPhi`. -/
theorem silvaPhi_def (μ : ℕ → ℝ) (n : ℕ) : silvaPhi μ n = μ n / (μ (n + 1) - μ n) := rfl

/-- Positivity of `silvaPhi μ n` for any one-sided growth rate `μ`. -/
theorem silvaPhi_pos {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (n : ℕ) : 0 < silvaPhi μ n :=
  div_pos (hμ.pos n) (sub_pos.mpr (hμ.lt_of_lt (Nat.lt_succ_self n)))

/-- Scalar linear dynamics `A_n = (μ_{n+1} / μ_n)^{-1/2} • Id` on `ℝ`. -/
def silvaExampleOp (μ : ℕ → ℝ) (n : ℕ) : ℝ →L[ℝ] ℝ :=
  ((μ (n + 1) / μ n) ^ (-(1 / 2 : ℝ))) • ContinuousLinearMap.id ℝ ℝ

/-- Definitional unfolding of `silvaExampleOp`. -/
theorem silvaExampleOp_def (μ : ℕ → ℝ) (n : ℕ) :
    silvaExampleOp μ n = ((μ (n + 1) / μ n) ^ (-(1 / 2 : ℝ))) • ContinuousLinearMap.id ℝ ℝ :=
  rfl

/-- Pointwise evaluation of `silvaExampleOp`. -/
@[simp, grind =]
theorem silvaExampleOp_apply (μ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    silvaExampleOp μ n x = (μ (n + 1) / μ n) ^ (-(1 / 2 : ℝ)) * x :=
  rfl

/-- Explicit forward evolution `𝒜(m, n) = (μ_m / μ_n)^{-1/2} • Id` for `silvaExampleOp μ` when
`n ≤ m`. -/
theorem silvaExample_evol {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) {m n : ℕ} (hnm : n ≤ m) :
    oneSidedEvol (silvaExampleOp μ) m n =
      ((μ m / μ n) ^ (-(1 / 2 : ℝ))) • ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero =>
    rw [Nat.add_zero, oneSidedEvol_self, div_self (hμ.pos n).ne', Real.one_rpow, one_smul]
  | succ d ih =>
    have hnd : n ≤ n + d := Nat.le_add_right n d
    rw [← Nat.add_assoc, oneSidedEvol_succ_left _ hnd, ih hnd, silvaExampleOp_def,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
      smul_smul, ← Real.mul_rpow (hμ.div_pos (n + d + 1) (n + d)).le (hμ.div_pos (n + d) n).le,
      div_mul_div_cancel₀ (hμ.pos (n + d)).ne']

/-- `silvaExampleOp μ` has a uniform one-sided `(μ, 1)`-dichotomy with `P_n = Id`, `D = 1`, and
`λ = 1 / 2`. -/
theorem silvaExample_hasDichotomy {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) :
    HasOneSidedMuNuDichotomyWith (silvaExampleOp μ)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) μ (fun _ ↦ 1) 1 (1 / 2) := by
  have hIdem : IsIdempotentElem (ContinuousLinearMap.id ℝ ℝ) := by
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_id]
  have hKerIso : ∀ n : ℕ, IsKerIsomorphism (silvaExampleOp μ n)
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) := fun n ↦ by
    refine ⟨ContinuousLinearEquiv.refl ℝ _, fun v ↦ ?_⟩
    have hv : (v : ℝ) = 0 := by simpa using v.2
    change (v : ℝ) = silvaExampleOp μ n v
    rw [hv, map_zero]
  refine ⟨zero_lt_one, by norm_num, fun _ ↦ hIdem, fun _ ↦ by simp,
    hKerIso, fun m n hnm ↦ ?_, fun m n hmn ↦ ?_⟩
  · rw [ContinuousLinearMap.comp_id, silvaExample_evol hμ hnm, norm_smul,
      ContinuousLinearMap.norm_id, mul_one, one_mul, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (hμ.div_pos m n).le _)]
  · have hBack0 : oneSidedEvolBack (silvaExampleOp μ)
        (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) m n = 0 :=
      (eq_oneSidedEvolBack_of_comp hmn hIdem
        ((oneSidedEvol_isKerIsomorphism_iff _ _).mp hKerIso n m hmn)
        (fun _ ↦ by simp) (by simp)).symm
    rw [hBack0, norm_zero, one_mul, one_mul]
    exact Real.rpow_nonneg (hμ.div_pos n m).le _

/-- `silvaExampleOp μ` admits a one-sided `(μ, 1)`-dichotomy for any one-sided growth rate `μ`. -/
theorem silvaExample_admitsDichotomy {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) :
    AdmitsOneSidedMuNuDichotomy (silvaExampleOp μ) μ (fun _ ↦ 1) :=
  ⟨fun _ ↦ ContinuousLinearMap.id ℝ ℝ, 1, 1 / 2, silvaExample_hasDichotomy hμ⟩

/-- Bounded forcing sequence `y_0 = 0`, `y_n = 1` for `n ≥ 1`. -/
def silvaExampleRhs (n : ℕ) : ℝ := if n = 0 then 0 else 1

/-- Definitional unfolding of `silvaExampleRhs`. -/
theorem silvaExampleRhs_def (n : ℕ) : silvaExampleRhs n = if n = 0 then 0 else 1 := rfl

/-- Value of `silvaExampleRhs` at `0`. -/
@[simp, grind =]
theorem silvaExampleRhs_zero : silvaExampleRhs 0 = 0 := rfl

/-- Value of `silvaExampleRhs` at positive indices `n + 1`. -/
@[simp, grind =]
theorem silvaExampleRhs_succ (n : ℕ) : silvaExampleRhs (n + 1) = 1 := rfl

/-- `silvaExampleRhs` is bounded in norm by `1`. -/
theorem bddAbove_range_norm_silvaExampleRhs :
    BddAbove (Set.range fun n : ℕ ↦ ‖silvaExampleRhs n‖) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨_ | n, rfl⟩ <;> simp

private lemma silva_term_lower_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (b ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ)) ≤ (b - a) / a * a ^ (1 / 2 : ℝ) := by
  let sa := a ^ (1 / 2 : ℝ)
  let sb := b ^ (1 / 2 : ℝ)
  have hsa : 0 < sa := Real.rpow_pos_of_pos ha _
  have hsa2 : sa ^ 2 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have hsb2 : sb ^ 2 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have hdiff : (b - a) / a * a ^ (1 / 2 : ℝ) - 2 * (b ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ)) =
      (sb - sa) ^ 2 / sa := by
    change (b - a) / a * sa - 2 * (sb - sa) = (sb - sa) ^ 2 / sa
    rw [← hsa2, ← hsb2]
    field_simp [hsa.ne']
    ring
  have hnonneg : 0 ≤ (sb - sa) ^ 2 / sa := div_nonneg (sq_nonneg _) hsa.le
  linarith

/-- For any one-sided growth rate `μ` with `μ (n + 1) / μ n → +∞`, there is no bounded sequence
`x : ℕ → ℝ` with `x 0 = 0` solving `φ_{n+1}^μ (x_{n+1} - A_n x_n) = y_{n+1}` for
`A_n = silvaExampleOp μ n` and `y = silvaExampleRhs`. -/
theorem silvaExample_not_exists_bounded_sol {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hRatio : Tendsto (fun n : ℕ ↦ μ (n + 1) / μ n) atTop atTop) :
    ¬ ∃ x : ℕ → ℝ, x 0 = 0 ∧ BddAbove (Set.range fun n : ℕ ↦ ‖x n‖) ∧
      ∀ n : ℕ, silvaPhi μ (n + 1) * (x (n + 1) - silvaExampleOp μ n (x n)) =
        silvaExampleRhs (n + 1) := by
  rintro ⟨x, hx0, ⟨M, hM⟩, hEq⟩
  have hFormula : ∀ n : ℕ, (μ n) ^ (1 / 2 : ℝ) * x n =
      ∑ k ∈ Finset.range n, (silvaPhi μ (k + 1))⁻¹ * (μ (k + 1)) ^ (1 / 2 : ℝ) := by
    intro n
    induction n with
    | zero => simp [hx0]
    | succ n ih =>
      have hstep := hEq n
      rw [silvaExampleOp_apply, silvaExampleRhs_succ] at hstep
      have hx_succ : x (n + 1) =
          (μ (n + 1) / μ n) ^ (-(1 / 2 : ℝ)) * x n + (silvaPhi μ (n + 1))⁻¹ := by
        have h1 : x (n + 1) - (μ (n + 1) / μ n) ^ (-(1 / 2 : ℝ)) * x n =
            (silvaPhi μ (n + 1))⁻¹ := eq_inv_of_mul_eq_one_right hstep
        linarith
      have hpow : (μ (n + 1)) ^ (1 / 2 : ℝ) * (μ (n + 1) / μ n) ^ (-(1 / 2 : ℝ)) =
          (μ n) ^ (1 / 2 : ℝ) := by
        rw [Real.div_rpow (hμ.pos (n + 1)).le (hμ.pos n).le,
          Real.rpow_neg (hμ.pos (n + 1)).le, Real.rpow_neg (hμ.pos n).le]
        have h1 := (Real.rpow_pos_of_pos (hμ.pos (n + 1)) (1 / 2 : ℝ)).ne'
        have h2 := (Real.rpow_pos_of_pos (hμ.pos n) (1 / 2 : ℝ)).ne'
        field_simp [h1, h2]
      rw [Finset.sum_range_succ, ← ih, hx_succ, mul_add, ← mul_assoc, hpow,
        mul_comm ((μ (n + 1)) ^ (1 / 2 : ℝ))]
  have hLower : ∀ n : ℕ, 1 ≤ n →
      2 * ((μ (n + 1) / μ n) ^ (1 / 2 : ℝ) - 1) ≤ x n := by
    intro n hn
    have hsum_ge : 2 * ((μ (n + 1)) ^ (1 / 2 : ℝ) - (μ 1) ^ (1 / 2 : ℝ)) ≤
        (μ n) ^ (1 / 2 : ℝ) * x n := by
      rw [hFormula n]
      have htele : ∑ k ∈ Finset.range n,
          ((μ (k + 2)) ^ (1 / 2 : ℝ) - (μ (k + 1)) ^ (1 / 2 : ℝ)) =
          (μ (n + 1)) ^ (1 / 2 : ℝ) - (μ 1) ^ (1 / 2 : ℝ) :=
        Finset.sum_range_sub (fun k ↦ (μ (k + 1)) ^ (1 / 2 : ℝ)) n
      rw [← htele, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [silvaPhi_def, inv_div]
      exact silva_term_lower_bound (hμ.pos (k + 1)) (hμ.pos (k + 2))
    have hμn_pos : 0 < (μ n) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (hμ.pos n) _
    have hdiv : 2 * ((μ (n + 1) / μ n) ^ (1 / 2 : ℝ) - (μ 1 / μ n) ^ (1 / 2 : ℝ)) ≤ x n := by
      rw [Real.div_rpow (hμ.pos (n + 1)).le (hμ.pos n).le,
        Real.div_rpow (hμ.pos 1).le (hμ.pos n).le]
      have heq : 2 * ((μ (n + 1)) ^ (1 / 2 : ℝ) - (μ 1) ^ (1 / 2 : ℝ)) / (μ n) ^ (1 / 2 : ℝ) =
          2 * ((μ (n + 1)) ^ (1 / 2 : ℝ) / (μ n) ^ (1 / 2 : ℝ) -
            (μ 1) ^ (1 / 2 : ℝ) / (μ n) ^ (1 / 2 : ℝ)) := by ring
      rw [← heq]
      exact (div_le_iff₀' hμn_pos).mpr hsum_ge
    have h1_le : (μ 1 / μ n) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (hμ.div_pos 1 n).le (hμ.div_le_one_of_le hn) (by norm_num)
    linarith
  have htend : Tendsto (fun n : ℕ ↦ (μ (n + 1) / μ n) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hRatio
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend (M / 2 + 2)
  let n : ℕ := max N 1
  have h1 := hN n (le_max_left N 1)
  have h2 := hLower n (le_max_right N 1)
  have h3 : x n ≤ M := (le_abs_self (x n)).trans (by simpa [Real.norm_eq_abs] using hM ⟨n, rfl⟩)
  linarith

/-- Concrete super-exponential counterexample with `μ_n = exp (exp n)`: the system
`silvaExampleOp superExpGrowthRate` admits a one-sided `(μ, 1)`-dichotomy, while the bounded
forcing `silvaExampleRhs` admits no bounded solution of
`φ_{n+1}^μ (x_{n+1} - A_n x_n) = y_{n+1}` with `x_0 = 0`. -/
theorem silvaExample_superExp :
    AdmitsOneSidedMuNuDichotomy (silvaExampleOp superExpGrowthRate)
      superExpGrowthRate (fun _ ↦ 1) ∧
    ¬ ∃ x : ℕ → ℝ, x 0 = 0 ∧ BddAbove (Set.range fun n : ℕ ↦ ‖x n‖) ∧
      ∀ n : ℕ, silvaPhi superExpGrowthRate (n + 1) *
        (x (n + 1) - silvaExampleOp superExpGrowthRate n (x n)) =
        silvaExampleRhs (n + 1) :=
  ⟨silvaExample_admitsDichotomy isOneSidedGrowthRate_superExpGrowthRate,
    silvaExample_not_exists_bounded_sol isOneSidedGrowthRate_superExpGrowthRate
      tendsto_superExpGrowthRate_ratio_atTop⟩

end SuperExpCounterexample

end Papers.arxiv_2406_04126
