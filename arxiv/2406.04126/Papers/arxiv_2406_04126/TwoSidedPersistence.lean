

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
public import Papers.arxiv_2406_04126.TwoSidedAdmissibility

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Two-Sided Persistence of $(\mu, \nu)$-Dichotomies

Section 4.2 (`\label{sec: two sided}` persistence subsection) of `mainFinal.tex`: closed-graph
operator reformulation of two-sided $(\mu, \nu)$-admissibility on signed-weight spaces
$(\ell_\gamma^1, \ell_\gamma^\infty)$ and absolute-weight spaces
$(\ell_{\beta, |\cdot|}^1, \ell_{\beta, |\cdot|}^\infty)$, graph-operator characterization of
two-sided $(\mu, \nu)$-dichotomies, persistence under small weighted linear perturbations, and
comparisons with slowly-growing and $\lambda$-exponent robustness conditions.

## Main declarations

* **Signed-weight graph domain and admissibility operator**: `twoSidedAdmOpDomain`,
  `twoSidedAdmOpDomain_def`, `mem_twoSidedAdmOpDomain_iff`, `isClosed_twoSidedAdmOpDomain`,
  `completeSpace_twoSidedAdmOpDomain`, `twoSidedAdmOp`, `twoSidedAdmOp_apply`,
  `norm_twoSidedAdmOp_le`, `twoSidedAdmOp_bijective_iff_admissible`,
  `twoSidedAdmOp_isInvertible_iff_bijective`.
* **Absolute-weight graph domain and admissibility operator**: `twoSidedAbsAdmOpDomain`,
  `twoSidedAbsAdmOpDomain_def`, `mem_twoSidedAbsAdmOpDomain_iff`,
  `isClosed_twoSidedAbsAdmOpDomain`, `completeSpace_twoSidedAbsAdmOpDomain`, `twoSidedAbsAdmOp`,
  `twoSidedAbsAdmOp_apply`, `norm_twoSidedAbsAdmOp_le`,
  `twoSidedAbsAdmOp_bijective_iff_admissible`, `twoSidedAbsAdmOp_isInvertible_iff_bijective`.
* **Two-sided graph-operator characterization**: `twoSided_dichotomy_to_bijective_admOp`,
  `twoSided_dichotomy_to_isInvertible_admOp`, `twoSided_bijective_admOp_to_dichotomy`,
  `twoSided_isInvertible_admOp_to_dichotomy`.
* **Persistence and robustness comparisons**: `twoSided_persistence_unif_bound`,
  `twoSided_persistence_of_le_mul`, `twoSided_robalt_le_unif_bound`.

## Source correspondence

`mainFinal.tex`, Section 4.2 (`\label{sec: two sided}`):
* Lines 1234–1248 (`\label{theo: persistance unif bound two sided}`,
  `\eqref{eq: unif condition on Bn two sided}`): `twoSidedAdmOpDomain`, `twoSidedAdmOp`,
  `twoSidedAbsAdmOpDomain`, `twoSidedAbsAdmOp`, `twoSided_dichotomy_to_bijective_admOp`,
  `twoSided_dichotomy_to_isInvertible_admOp`, `twoSided_bijective_admOp_to_dichotomy`,
  `twoSided_isInvertible_admOp_to_dichotomy`, `twoSided_persistence_unif_bound`.
* Lines 1252–1254 (two-sided analogue of `\label{remark: cond on Bn}` and `\eqref{robalt}`):
  `twoSided_persistence_of_le_mul`, `twoSided_robalt_le_unif_bound`.

-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2406_04126

/-! ### Section 1: Graph domains and admissibility operators -/

section AdmOperator

section Domain

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private lemma isClosed_weightedAdmOpDomain (A : ℤ → X →L[𝕜] X) {wInfty wOne : ℤ → ℝ}
    (hwInfty : ∀ n : ℤ, 0 < wInfty n) (hwOne : ∀ n : ℤ, 0 < wOne n) :
    IsClosed ({p : WithLp 1 (WeightedLp ∞ wInfty hwInfty X × WeightedLp 1 wOne hwOne X) |
      ∀ n : ℤ, p.fst (n + 1) - A n (p.fst n) = p.snd (n + 1)}) := by
  let evalInfty (m : ℤ) :=
    (WeightedLp.evalCLM (p := ∞) (w := wInfty) (hw := hwInfty) 𝕜 m).comp
      (WithLp.fstL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X) (WeightedLp 1 wOne hwOne X))
  let evalOne (m : ℤ) :=
    (WeightedLp.evalCLM (p := 1) (w := wOne) (hw := hwOne) 𝕜 m).comp
      (WithLp.sndL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X) (WeightedLp 1 wOne hwOne X))
  let res (n : ℤ) :
      WithLp 1 (WeightedLp ∞ wInfty hwInfty X × WeightedLp 1 wOne hwOne X) →L[𝕜] X :=
    (evalInfty (n + 1) - (A n).comp (evalInfty n)) - evalOne (n + 1)
  have hset : {p : WithLp 1 (WeightedLp ∞ wInfty hwInfty X × WeightedLp 1 wOne hwOne X) |
      ∀ n : ℤ, p.fst (n + 1) - A n (p.fst n) = p.snd (n + 1)} =
      ⋂ n : ℤ, res n ⁻¹' {(0 : X)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      res, evalInfty, evalOne, sub_apply, ContinuousLinearMap.comp_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, WeightedLp.evalCLM_apply, sub_eq_zero]
  rw [hset]
  exact isClosed_iInter fun n ↦ isClosed_singleton.preimage (res n).continuous

private lemma weightedAdmOp_bijective_iff (A : ℤ → X →L[𝕜] X) {wInfty wOne : ℤ → ℝ}
    (hwInfty : ∀ n : ℤ, 0 < wInfty n) (hwOne : ∀ n : ℤ, 0 < wOne n)
    (D : Submodule 𝕜 (WithLp 1 (WeightedLp ∞ wInfty hwInfty X × WeightedLp 1 wOne hwOne X)))
    (hD : ∀ p, p ∈ D ↔ ∀ n : ℤ, p.fst (n + 1) - A n (p.fst n) = p.snd (n + 1)) :
    Function.Bijective
      ((WithLp.sndL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X) (WeightedLp 1 wOne hwOne X)).comp
        D.subtypeL) ↔
      ∀ y : WeightedLp 1 wOne hwOne X, ∃! x : WeightedLp ∞ wInfty hwInfty X,
        ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1) := by
  let op : D →L[𝕜] WeightedLp 1 wOne hwOne X :=
    (WithLp.sndL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X) (WeightedLp 1 wOne hwOne X)).comp D.subtypeL
  change Function.Bijective op ↔ _
  have hop : ∀ p : D, op p = p.1.snd := fun _ ↦ rfl
  constructor
  · intro hBij y
    obtain ⟨p, hp⟩ := hBij.2 y
    refine ⟨p.1.fst, fun n ↦ ?_, fun x' hx' ↦ ?_⟩
    · have hp_sol := (hD p.1).mp p.2 n
      rwa [← hop p, hp] at hp_sol
    · let q : WithLp 1 (WeightedLp ∞ wInfty hwInfty X × WeightedLp 1 wOne hwOne X) :=
        WithLp.toLp 1 (x', y)
      have hq : q ∈ D := (hD q).mpr fun n ↦ by simpa [q] using hx' n
      have hEq : (⟨q, hq⟩ : D) = p := hBij.1 (by simp [hop, hp.symm, q])
      exact congrArg (fun r : D ↦ r.1.fst) hEq
  · intro hAdm
    refine ⟨fun p₁ p₂ hEq ↦ ?_, fun y ↦ ?_⟩
    · have hSnd : p₁.1.snd = p₂.1.snd := by simpa [hop] using hEq
      have hFst : p₁.1.fst = p₂.1.fst :=
        (hAdm p₁.1.snd).unique ((hD p₁.1).mp p₁.2)
          (fun n ↦ by rw [hSnd]; exact (hD p₂.1).mp p₂.2 n)
      exact Subtype.ext ((WithLp.equiv 1 _).injective (Prod.ext hFst hSnd))
    · obtain ⟨x, hx, _⟩ := hAdm y
      let q : WithLp 1 (WeightedLp ∞ wInfty hwInfty X × WeightedLp 1 wOne hwOne X) :=
        WithLp.toLp 1 (x, y)
      refine ⟨⟨q, (hD q).mpr fun n ↦ by simpa [q] using hx n⟩, ?_⟩
      simp [hop, q]

/-- Graph domain `𝒟(𝐀_γ) ⊆ ℓ_γ^∞ × ℓ_γ^1` endowed with the `ℓ^1`-product norm
`‖(x, y)‖ = ‖x‖_{∞, γ} + ‖y‖_{1, γ}` for sequences on `ℤ` satisfying
`x_{n+1} - A_n x_n = y_{n+1}`. -/
def twoSidedAdmOpDomain (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ) :
    Submodule 𝕜 (WithLp 1 (TwoSidedLInfty hμ γ X × TwoSidedLOne hμ hν γ X)) where
  carrier := {p | ∀ n : ℤ, p.fst (n + 1) - A n (p.fst n) = p.snd (n + 1)}
  zero_mem' n := by simp
  add_mem' {p q} hp hq n := by
    simp only [WithLp.add_fst, WithLp.add_snd, WeightedLp.add_apply, map_add]
    have hpn := hp n
    have hqn := hq n
    rw [← hpn, ← hqn]
    abel
  smul_mem' c {p} hp n := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, WeightedLp.smul_apply, map_smul]
    rw [← hp n, smul_sub]

/-- Definitional carrier characterization of `twoSidedAdmOpDomain`. -/
theorem twoSidedAdmOpDomain_def (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ) :
    (twoSidedAdmOpDomain A hμ hν γ :
      Set (WithLp 1 (TwoSidedLInfty hμ γ X × TwoSidedLOne hμ hν γ X))) =
      {p | ∀ n : ℤ, p.fst (n + 1) - A n (p.fst n) = p.snd (n + 1)} :=
  rfl

/-- Membership characterization for `twoSidedAdmOpDomain`. -/
@[simp, grind =]
theorem mem_twoSidedAdmOpDomain_iff (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ)
    (p : WithLp 1 (TwoSidedLInfty hμ γ X × TwoSidedLOne hμ hν γ X)) :
    p ∈ twoSidedAdmOpDomain A hμ hν γ ↔
      ∀ n : ℤ, p.fst (n + 1) - A n (p.fst n) = p.snd (n + 1) :=
  Iff.rfl

/-- `twoSidedAdmOpDomain` is closed in `WithLp 1 (TwoSidedLInfty × TwoSidedLOne)`. -/
theorem isClosed_twoSidedAdmOpDomain (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ) :
    IsClosed (twoSidedAdmOpDomain A hμ hν γ :
      Set (WithLp 1 (TwoSidedLInfty hμ γ X × TwoSidedLOne hμ hν γ X))) :=
  isClosed_weightedAdmOpDomain A (twoSidedInftyWeight_pos hμ γ) (twoSidedOneWeight_pos hμ hν γ)

/-- Completeness of `twoSidedAdmOpDomain` when `X` is complete. -/
theorem completeSpace_twoSidedAdmOpDomain [CompleteSpace X] (A : ℤ → X →L[𝕜] X)
    {μ ν : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ) :
    CompleteSpace (twoSidedAdmOpDomain A hμ hν γ) :=
  (isClosed_twoSidedAdmOpDomain A hμ hν γ).completeSpace_coe

/-- Graph admissibility operator `𝐀_γ : 𝒟(𝐀_γ) →L[𝕜] ℓ_γ^1(ℤ, X)` projecting `(x, y)` to
its residual `y`. -/
def twoSidedAdmOp (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ) :
    twoSidedAdmOpDomain A hμ hν γ →L[𝕜] TwoSidedLOne hμ hν γ X :=
  (WithLp.sndL 1 𝕜 (TwoSidedLInfty hμ γ X) (TwoSidedLOne hμ hν γ X)).comp
    (twoSidedAdmOpDomain A hμ hν γ).subtypeL

/-- Evaluation formula `twoSidedAdmOp ... p = p.1.snd`. -/
@[simp, grind =]
theorem twoSidedAdmOp_apply (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ)
    (p : twoSidedAdmOpDomain A hμ hν γ) :
    twoSidedAdmOp A hμ hν γ p = p.1.snd := rfl

/-- Operator norm bound `‖twoSidedAdmOp ...‖ ≤ 1` with respect to the graph norm. -/
theorem norm_twoSidedAdmOp_le (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ) :
    ‖twoSidedAdmOp A hμ hν γ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound (twoSidedAdmOp A hμ hν γ) zero_le_one fun p ↦ ?_
  rw [one_mul, twoSidedAdmOp_apply]
  exact WithLp.norm_snd_le _ p.1

/-- Bijectivity of `twoSidedAdmOp` is equivalent to proper `(ℓ_γ^1, ℓ_γ^∞)` admissibility of
`x_{n+1} - A_n x_n = y_{n+1}` on `ℤ`. -/
theorem twoSidedAdmOp_bijective_iff_admissible (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ) :
    Function.Bijective (twoSidedAdmOp A hμ hν γ) ↔
      ∀ y : TwoSidedLOne hμ hν γ X, ∃! x : TwoSidedLInfty hμ γ X,
        ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1) :=
  weightedAdmOp_bijective_iff A (twoSidedInftyWeight_pos hμ γ) (twoSidedOneWeight_pos hμ hν γ)
    (twoSidedAdmOpDomain A hμ hν γ) (mem_twoSidedAdmOpDomain_iff A hμ hν γ)

/-- On a Banach space `X`, `twoSidedAdmOp` is invertible as a continuous linear map if and only if
it is bijective. -/
theorem twoSidedAdmOp_isInvertible_iff_bijective [CompleteSpace X] (A : ℤ → X →L[𝕜] X)
    {μ ν : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ) :
    (twoSidedAdmOp A hμ hν γ).IsInvertible ↔ Function.Bijective (twoSidedAdmOp A hμ hν γ) :=
  have : CompleteSpace (twoSidedAdmOpDomain A hμ hν γ) :=
    completeSpace_twoSidedAdmOpDomain A hμ hν γ
  ContinuousLinearMap.isInvertible_iff_bijective

/-- Absolute-weight graph domain `𝒟(𝐀_{β, |·|}) ⊆ ℓ_{β, |·|}^∞ × ℓ_{β, |·|}^1` endowed with the
`ℓ^1`-product norm for sequences on `ℤ` satisfying `x_{n+1} - A_n x_n = y_{n+1}`. -/
def twoSidedAbsAdmOpDomain (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    Submodule 𝕜 (WithLp 1 (TwoSidedAbsLInfty hμ β X × TwoSidedAbsLOne hμ hν β X)) where
  carrier := {p | ∀ n : ℤ, p.fst (n + 1) - A n (p.fst n) = p.snd (n + 1)}
  zero_mem' n := by simp
  add_mem' {p q} hp hq n := by
    simp only [WithLp.add_fst, WithLp.add_snd, WeightedLp.add_apply, map_add]
    have hpn := hp n
    have hqn := hq n
    rw [← hpn, ← hqn]
    abel
  smul_mem' c {p} hp n := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, WeightedLp.smul_apply, map_smul]
    rw [← hp n, smul_sub]

/-- Definitional carrier characterization of `twoSidedAbsAdmOpDomain`. -/
theorem twoSidedAbsAdmOpDomain_def (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    (twoSidedAbsAdmOpDomain A hμ hν β :
      Set (WithLp 1 (TwoSidedAbsLInfty hμ β X × TwoSidedAbsLOne hμ hν β X))) =
      {p | ∀ n : ℤ, p.fst (n + 1) - A n (p.fst n) = p.snd (n + 1)} :=
  rfl

/-- Membership characterization for `twoSidedAbsAdmOpDomain`. -/
@[simp, grind =]
theorem mem_twoSidedAbsAdmOpDomain_iff (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (p : WithLp 1 (TwoSidedAbsLInfty hμ β X × TwoSidedAbsLOne hμ hν β X)) :
    p ∈ twoSidedAbsAdmOpDomain A hμ hν β ↔
      ∀ n : ℤ, p.fst (n + 1) - A n (p.fst n) = p.snd (n + 1) :=
  Iff.rfl

/-- `twoSidedAbsAdmOpDomain` is closed in `WithLp 1 (TwoSidedAbsLInfty × TwoSidedAbsLOne)`. -/
theorem isClosed_twoSidedAbsAdmOpDomain (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    IsClosed (twoSidedAbsAdmOpDomain A hμ hν β :
      Set (WithLp 1 (TwoSidedAbsLInfty hμ β X × TwoSidedAbsLOne hμ hν β X))) :=
  isClosed_weightedAdmOpDomain A (twoSidedAbsInftyWeight_pos hμ β)
    (twoSidedAbsOneWeight_pos hμ hν β)

/-- Completeness of `twoSidedAbsAdmOpDomain` when `X` is complete. -/
theorem completeSpace_twoSidedAbsAdmOpDomain [CompleteSpace X] (A : ℤ → X →L[𝕜] X)
    {μ ν : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    CompleteSpace (twoSidedAbsAdmOpDomain A hμ hν β) :=
  (isClosed_twoSidedAbsAdmOpDomain A hμ hν β).completeSpace_coe

/-- Absolute-weight graph admissibility operator `𝐀_{β, |·|} : 𝒟(𝐀_{β, |·|}) →L[𝕜] ℓ_{β, |·|}^1`
projecting `(x, y)` to its residual `y`. -/
def twoSidedAbsAdmOp (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    twoSidedAbsAdmOpDomain A hμ hν β →L[𝕜] TwoSidedAbsLOne hμ hν β X :=
  (WithLp.sndL 1 𝕜 (TwoSidedAbsLInfty hμ β X) (TwoSidedAbsLOne hμ hν β X)).comp
    (twoSidedAbsAdmOpDomain A hμ hν β).subtypeL

/-- Evaluation formula `twoSidedAbsAdmOp ... p = p.1.snd`. -/
@[simp, grind =]
theorem twoSidedAbsAdmOp_apply (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (p : twoSidedAbsAdmOpDomain A hμ hν β) :
    twoSidedAbsAdmOp A hμ hν β p = p.1.snd := rfl

/-- Operator norm bound `‖twoSidedAbsAdmOp ...‖ ≤ 1` with respect to the graph norm. -/
theorem norm_twoSidedAbsAdmOp_le (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    ‖twoSidedAbsAdmOp A hμ hν β‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound (twoSidedAbsAdmOp A hμ hν β) zero_le_one fun p ↦ ?_
  rw [one_mul, twoSidedAbsAdmOp_apply]
  exact WithLp.norm_snd_le _ p.1

/-- Bijectivity of `twoSidedAbsAdmOp` is equivalent to proper
`(ℓ_{β, |·|}^1, ℓ_{β, |·|}^∞)` admissibility of `x_{n+1} - A_n x_n = y_{n+1}` on `ℤ`. -/
theorem twoSidedAbsAdmOp_bijective_iff_admissible (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    Function.Bijective (twoSidedAbsAdmOp A hμ hν β) ↔
      ∀ y : TwoSidedAbsLOne hμ hν β X, ∃! x : TwoSidedAbsLInfty hμ β X,
        ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1) :=
  weightedAdmOp_bijective_iff A (twoSidedAbsInftyWeight_pos hμ β)
    (twoSidedAbsOneWeight_pos hμ hν β) (twoSidedAbsAdmOpDomain A hμ hν β)
    (mem_twoSidedAbsAdmOpDomain_iff A hμ hν β)

/-- On a Banach space `X`, `twoSidedAbsAdmOp` is invertible as a continuous linear map if and only
if it is bijective. -/
theorem twoSidedAbsAdmOp_isInvertible_iff_bijective [CompleteSpace X] (A : ℤ → X →L[𝕜] X)
    {μ ν : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    (twoSidedAbsAdmOp A hμ hν β).IsInvertible ↔
      Function.Bijective (twoSidedAbsAdmOp A hμ hν β) :=
  have : CompleteSpace (twoSidedAbsAdmOpDomain A hμ hν β) :=
    completeSpace_twoSidedAbsAdmOpDomain A hμ hν β
  ContinuousLinearMap.isInvertible_iff_bijective

end Domain

section Characterization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Under a two-sided `(μ, ν)`-dichotomy with `sup_{n ∈ ℕ} μ_{-n}^ε ν_{-n} < +∞` and
`sup_{n ∈ ℕ} μ_n^{-ε} ν_n < +∞` (`0 ≤ ε < λ`) and `0 < β < λ - ε`, all three graph
admissibility operators `twoSidedAdmOp` at `β` and `-β` and `twoSidedAbsAdmOp` at `β` are
bijective. -/
theorem twoSided_dichotomy_to_bijective_admOp [CompleteSpace X]
    {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ} {D lam eps β : ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hNegGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (-(n : ℤ))) ^ eps * ν (-(n : ℤ))))
    (hPosGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (n : ℤ)) ^ (-eps) * ν (n : ℤ)))
    (hβ₀ : 0 < β) (hβ₁ : β < lam - eps) :
    Function.Bijective (twoSidedAdmOp A hμ hν β) ∧
    Function.Bijective (twoSidedAdmOp A hμ hν (-β)) ∧
    Function.Bijective (twoSidedAbsAdmOp A hμ hν β) := by
  have hAdmPos := twoSided_from_dichotomy_to_admissibility hμ hν hDich heps₀ heps₁
    hNegGrowth hPosGrowth (β := β) (by linarith) hβ₁
  have hAdmNeg := twoSided_from_dichotomy_to_admissibility hμ hν hDich heps₀ heps₁
    hNegGrowth hPosGrowth (β := -β) (by linarith) (by linarith)
  exact ⟨(twoSidedAdmOp_bijective_iff_admissible A hμ hν β).mpr hAdmPos.1,
    (twoSidedAdmOp_bijective_iff_admissible A hμ hν (-β)).mpr hAdmNeg.1,
    (twoSidedAbsAdmOp_bijective_iff_admissible A hμ hν β).mpr hAdmPos.2⟩

/-- Under a two-sided `(μ, ν)`-dichotomy with `sup_{n ∈ ℕ} μ_{-n}^ε ν_{-n} < +∞` and
`sup_{n ∈ ℕ} μ_n^{-ε} ν_n < +∞` (`0 ≤ ε < λ`) and `0 < β < λ - ε`, all three graph
admissibility operators `twoSidedAdmOp` at `β` and `-β` and `twoSidedAbsAdmOp` at `β` are
invertible as continuous linear maps. -/
theorem twoSided_dichotomy_to_isInvertible_admOp [CompleteSpace X]
    {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ} {D lam eps β : ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hNegGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (-(n : ℤ))) ^ eps * ν (-(n : ℤ))))
    (hPosGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (n : ℤ)) ^ (-eps) * ν (n : ℤ)))
    (hβ₀ : 0 < β) (hβ₁ : β < lam - eps) :
    (twoSidedAdmOp A hμ hν β).IsInvertible ∧
    (twoSidedAdmOp A hμ hν (-β)).IsInvertible ∧
    (twoSidedAbsAdmOp A hμ hν β).IsInvertible := by
  have hBij := twoSided_dichotomy_to_bijective_admOp hμ hν hDich heps₀ heps₁
    hNegGrowth hPosGrowth hβ₀ hβ₁
  exact ⟨(twoSidedAdmOp_isInvertible_iff_bijective A hμ hν β).mpr hBij.1,
    (twoSidedAdmOp_isInvertible_iff_bijective A hμ hν (-β)).mpr hBij.2.1,
    (twoSidedAbsAdmOp_isInvertible_iff_bijective A hμ hν β).mpr hBij.2.2⟩

/-- If there exists `β > 0` such that `twoSidedAdmOp` is bijective at both `β` and `-β` and
`twoSidedAbsAdmOp` is bijective at `β`, then `x_{n+1} = A_n x_n` admits a two-sided
`(μ, ν)`-dichotomy. -/
theorem twoSided_bijective_admOp_to_dichotomy [CompleteSpace X]
    {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hBijPos : Function.Bijective (twoSidedAdmOp A hμ hν β))
    (hBijNeg : Function.Bijective (twoSidedAdmOp A hμ hν (-β)))
    (hBijAbs : Function.Bijective (twoSidedAbsAdmOp A hμ hν β)) :
    AdmitsTwoSidedMuNuDichotomy A μ ν :=
  twoSided_admissibility_to_dichotomy hμ hν hβ
    ((twoSidedAdmOp_bijective_iff_admissible A hμ hν β).mp hBijPos)
    ((twoSidedAdmOp_bijective_iff_admissible A hμ hν (-β)).mp hBijNeg)
    ((twoSidedAbsAdmOp_bijective_iff_admissible A hμ hν β).mp hBijAbs)

/-- If there exists `β > 0` such that `twoSidedAdmOp` is invertible at both `β` and `-β` and
`twoSidedAbsAdmOp` is invertible at `β`, then `x_{n+1} = A_n x_n` admits a two-sided
`(μ, ν)`-dichotomy. -/
theorem twoSided_isInvertible_admOp_to_dichotomy [CompleteSpace X]
    {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hInvPos : (twoSidedAdmOp A hμ hν β).IsInvertible)
    (hInvNeg : (twoSidedAdmOp A hμ hν (-β)).IsInvertible)
    (hInvAbs : (twoSidedAbsAdmOp A hμ hν β).IsInvertible) :
    AdmitsTwoSidedMuNuDichotomy A μ ν :=
  twoSided_bijective_admOp_to_dichotomy hμ hν hβ hInvPos.bijective hInvNeg.bijective
    hInvAbs.bijective

end Characterization

end AdmOperator

/-! ### Section 2: Persistence under small linear perturbations -/

section Persistence

section PerturbedSystem

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private def twoSidedPertSeq (B : ℤ → X →L[𝕜] X) (x : ℤ → X) (m : ℤ) : X :=
  B (m - 1) (x (m - 1))

private lemma twoSidedPertSeq_add_one (B : ℤ → X →L[𝕜] X) (x : ℤ → X) (n : ℤ) :
    twoSidedPertSeq B x (n + 1) = B n (x n) := by
  simp [twoSidedPertSeq]

private lemma twoSidedAbsInftyWeight_mul_ratio_le {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {β : ℝ} (hβ : 0 ≤ β) (n : ℤ) :
    twoSidedAbsInftyWeight μ β (n + 1) * (μ n / μ (n + 1)) ^ β ≤
      twoSidedAbsInftyWeight μ β n := by
  rw [twoSidedAbsInftyWeight_eq_min hμ, twoSidedAbsInftyWeight_eq_min hμ, abs_of_nonneg hβ]
  refine le_min ?_ ?_
  · calc min ((μ (n + 1)) ^ β) ((μ (n + 1)) ^ (-β)) * (μ n / μ (n + 1)) ^ β
        ≤ (μ (n + 1)) ^ β * (μ n / μ (n + 1)) ^ β :=
          mul_le_mul_of_nonneg_right (min_le_left _ _)
            (Real.rpow_nonneg (hμ.div_pos n (n + 1)).le _)
      _ = (μ n) ^ β := by
          rw [Real.div_rpow (hμ.pos n).le (hμ.pos (n + 1)).le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hμ.pos (n + 1)) β).ne']
  · have hneg : (μ (n + 1)) ^ (-β) ≤ (μ n) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (hμ.pos n) (hμ.le_of_le (by omega)) (neg_nonpos.mpr hβ)
    have hrat : (μ n / μ (n + 1)) ^ β ≤ 1 :=
      Real.rpow_le_one (hμ.div_pos n (n + 1)).le (hμ.div_le_one_of_le (by omega)) hβ
    calc min ((μ (n + 1)) ^ β) ((μ (n + 1)) ^ (-β)) * (μ n / μ (n + 1)) ^ β
        ≤ (μ (n + 1)) ^ (-β) * (μ n / μ (n + 1)) ^ β :=
          mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg (hμ.div_pos n (n + 1)).le _)
      _ ≤ (μ n) ^ (-β) * 1 :=
          mul_le_mul hneg hrat (Real.rpow_nonneg (hμ.div_pos n (n + 1)).le _)
            (Real.rpow_nonneg (hμ.pos n).le _)
      _ = (μ n) ^ (-β) := mul_one _

private lemma twoSidedOneWeight_mul_pert_le {μ ν γ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hν : ∀ n : ℤ, 1 ≤ ν n) {c β j : ℝ} (hc : 0 ≤ c) (hj : j ≤ β)
    (hγ_pos : ∀ n : ℤ, 0 < γ n) {B : ℤ → X →L[𝕜] X}
    (hB : ∀ n : ℤ, ‖B n‖ ≤ c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) (n : ℤ) :
    twoSidedOneWeight μ ν j (n + 1) * ‖B n‖ ≤ c * γ n * twoSidedInftyWeight μ j n := by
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
    Real.rpow_le_one (hμ.div_pos n (n + 1)).le (hμ.div_le_one_of_le (by omega))
      (sub_nonneg.mpr hj)
  have hcg : 0 ≤ c * γ n * (μ n) ^ j :=
    mul_nonneg (mul_nonneg hc (hγ_pos n).le) (Real.rpow_nonneg hμn.le j)
  calc twoSidedOneWeight μ ν j (n + 1) * ‖B n‖
      = (μ (n + 1)) ^ j * ν (n + 1) * ‖B n‖ := by rw [twoSidedOneWeight_def]
    _ ≤ (μ (n + 1)) ^ j * ν (n + 1) *
          (c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) :=
        mul_le_mul_of_nonneg_left (hB n) hw_pos
    _ = c * γ n * (μ n) ^ j * (μ n / μ (n + 1)) ^ (β - j) := hpow_eq
    _ ≤ c * γ n * (μ n) ^ j := mul_le_of_le_one_right hcg hratio_le
    _ = c * γ n * twoSidedInftyWeight μ j n := by rw [twoSidedInftyWeight_def]

private lemma twoSidedAbsOneWeight_mul_pert_le {μ ν γ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hν : ∀ n : ℤ, 1 ≤ ν n) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hγ_pos : ∀ n : ℤ, 0 < γ n) {B : ℤ → X →L[𝕜] X}
    (hB : ∀ n : ℤ, ‖B n‖ ≤ c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) (n : ℤ) :
    twoSidedAbsOneWeight μ ν β (n + 1) * ‖B n‖ ≤ c * γ n * twoSidedAbsInftyWeight μ β n := by
  have hμn := hμ.pos n
  have hμn1 := hμ.pos (n + 1)
  have hνn1 : 0 < ν (n + 1) := lt_of_lt_of_le zero_lt_one (hν (n + 1))
  have hw_pos : 0 ≤ twoSidedAbsInftyWeight μ β (n + 1) * ν (n + 1) :=
    mul_nonneg (twoSidedAbsInftyWeight_pos hμ β (n + 1)).le hνn1.le
  have hpow_eq : twoSidedAbsInftyWeight μ β (n + 1) * ν (n + 1) *
      (c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) =
      c * γ n * (twoSidedAbsInftyWeight μ β (n + 1) * (μ n / μ (n + 1)) ^ β) := by
    rw [Real.div_rpow hμn.le hμn1.le]
    field_simp
  calc twoSidedAbsOneWeight μ ν β (n + 1) * ‖B n‖
      = twoSidedAbsInftyWeight μ β (n + 1) * ν (n + 1) * ‖B n‖ := by
        rw [twoSidedAbsOneWeight_def]
    _ ≤ twoSidedAbsInftyWeight μ β (n + 1) * ν (n + 1) *
          (c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) :=
        mul_le_mul_of_nonneg_left (hB n) hw_pos
    _ = c * γ n * (twoSidedAbsInftyWeight μ β (n + 1) * (μ n / μ (n + 1)) ^ β) := hpow_eq
    _ ≤ c * γ n * twoSidedAbsInftyWeight μ β n :=
        mul_le_mul_of_nonneg_left (twoSidedAbsInftyWeight_mul_ratio_le hμ hβ n)
          (mul_nonneg hc (hγ_pos n).le)

private lemma weightedPertSeq_weight_le {wInfty wOne γ : ℤ → ℝ}
    {hwInfty : ∀ n : ℤ, 0 < wInfty n} (hwOne : ∀ n : ℤ, 0 < wOne n)
    {c : ℝ} (hc : 0 ≤ c) (hγ_pos : ∀ n : ℤ, 0 < γ n) {B : ℤ → X →L[𝕜] X}
    (hBw : ∀ n : ℤ, wOne (n + 1) * ‖B n‖ ≤ c * γ n * wInfty n)
    (x : WeightedLp ∞ wInfty hwInfty X) (n : ℤ) :
    wOne (n + 1) * ‖twoSidedPertSeq B x (n + 1)‖ ≤ c * ‖x‖ * γ n := by
  have h1 : wOne (n + 1) * ‖B n (x n)‖ ≤ wOne (n + 1) * (‖B n‖ * ‖x n‖) :=
    mul_le_mul_of_nonneg_left ((B n).le_opNorm (x n)) (hwOne (n + 1)).le
  have h2 : (wOne (n + 1) * ‖B n‖) * ‖x n‖ ≤ (c * γ n * wInfty n) * ‖x n‖ :=
    mul_le_mul_of_nonneg_right (hBw n) (norm_nonneg (x n))
  have h3 : c * γ n * (wInfty n * ‖x n‖) ≤ c * γ n * ‖x‖ :=
    mul_le_mul_of_nonneg_left (WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero x n)
      (mul_nonneg hc (hγ_pos n).le)
  calc wOne (n + 1) * ‖twoSidedPertSeq B x (n + 1)‖
      = wOne (n + 1) * ‖B n (x n)‖ := by rw [twoSidedPertSeq_add_one]
    _ ≤ wOne (n + 1) * (‖B n‖ * ‖x n‖) := h1
    _ = (wOne (n + 1) * ‖B n‖) * ‖x n‖ := by ring
    _ ≤ (c * γ n * wInfty n) * ‖x n‖ := h2
    _ = c * γ n * (wInfty n * ‖x n‖) := by ring
    _ ≤ c * γ n * ‖x‖ := h3
    _ = c * ‖x‖ * γ n := by ring

private lemma weightedPertSeq_summable {wInfty wOne γ : ℤ → ℝ}
    {hwInfty : ∀ n : ℤ, 0 < wInfty n} (hwOne : ∀ n : ℤ, 0 < wOne n)
    {c : ℝ} (hc : 0 ≤ c) (hγ_pos : ∀ n : ℤ, 0 < γ n) (hγ_sum : Summable γ)
    {B : ℤ → X →L[𝕜] X} (hBw : ∀ n : ℤ, wOne (n + 1) * ‖B n‖ ≤ c * γ n * wInfty n)
    (x : WeightedLp ∞ wInfty hwInfty X) :
    Summable fun m : ℤ ↦ wOne m * ‖twoSidedPertSeq B x m‖ := by
  rw [← (Equiv.addRight (1 : ℤ)).summable_iff]
  exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hwOne _).le (norm_nonneg _))
    (fun n ↦ weightedPertSeq_weight_le hwOne hc hγ_pos hBw x n)
    (hγ_sum.mul_left (c * ‖x‖))

private def weightedPertOp {wInfty wOne γ : ℤ → ℝ} (hwInfty : ∀ n : ℤ, 0 < wInfty n)
    (hwOne : ∀ n : ℤ, 0 < wOne n) {c : ℝ} (hc : 0 ≤ c) (hγ_pos : ∀ n : ℤ, 0 < γ n)
    (hγ_sum : Summable γ) {B : ℤ → X →L[𝕜] X}
    (hBw : ∀ n : ℤ, wOne (n + 1) * ‖B n‖ ≤ c * γ n * wInfty n) :
    WeightedLp ∞ wInfty hwInfty X →L[𝕜] WeightedLp 1 wOne hwOne X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WeightedLp.ofSummableOne (twoSidedPertSeq B x)
        (weightedPertSeq_summable hwOne hc hγ_pos hγ_sum hBw x)
      map_add' := fun x₁ x₂ ↦ by
        ext m; simp [twoSidedPertSeq, map_add]
      map_smul' := fun a x ↦ by
        ext m; simp [twoSidedPertSeq, map_smul] }
    (c * ∑' n : ℤ, γ n) fun x ↦ by
      have hsum := weightedPertSeq_summable hwOne hc hγ_pos hγ_sum hBw x
      change ‖WeightedLp.ofSummableOne (twoSidedPertSeq B x) hsum‖ ≤ (c * ∑' n : ℤ, γ n) * ‖x‖
      rw [WeightedLp.norm_eq_tsum_mul_norm_one]
      simp only [WeightedLp.ofSummableOne_apply]
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
        (fun m : ℤ ↦ wOne m * ‖twoSidedPertSeq B x m‖)]
      calc (∑' n : ℤ, wOne (n + 1) * ‖twoSidedPertSeq B x (n + 1)‖)
          ≤ ∑' n : ℤ, c * ‖x‖ * γ n :=
            ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hsum).tsum_le_tsum
              (fun n ↦ weightedPertSeq_weight_le hwOne hc hγ_pos hBw x n)
              (hγ_sum.mul_left (c * ‖x‖))
        _ = (c * ∑' n : ℤ, γ n) * ‖x‖ := by rw [tsum_mul_left]; ring

private lemma norm_weightedPertOp_le {wInfty wOne γ : ℤ → ℝ}
    (hwInfty : ∀ n : ℤ, 0 < wInfty n) (hwOne : ∀ n : ℤ, 0 < wOne n)
    {c : ℝ} (hc : 0 ≤ c) (hγ_pos : ∀ n : ℤ, 0 < γ n) (hγ_sum : Summable γ)
    {B : ℤ → X →L[𝕜] X} (hBw : ∀ n : ℤ, wOne (n + 1) * ‖B n‖ ≤ c * γ n * wInfty n) :
    ‖weightedPertOp hwInfty hwOne hc hγ_pos hγ_sum hBw‖ ≤ c * ∑' n : ℤ, γ n :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg hc (tsum_nonneg fun n ↦ (hγ_pos n).le)) _

private lemma weighted_admissible_of_perturbed_isInvertible {A : ℤ → X →L[𝕜] X}
    {wInfty wOne γ : ℤ → ℝ} {hwInfty : ∀ n : ℤ, 0 < wInfty n}
    {hwOne : ∀ n : ℤ, 0 < wOne n}
    (D : Submodule 𝕜 (WithLp 1 (WeightedLp ∞ wInfty hwInfty X × WeightedLp 1 wOne hwOne X)))
    (hD : ∀ p, p ∈ D ↔ ∀ n : ℤ, p.fst (n + 1) - A n (p.fst n) = p.snd (n + 1))
    {c : ℝ} (hc : 0 ≤ c) (hγ_pos : ∀ n : ℤ, 0 < γ n) (hγ_sum : Summable γ)
    {B : ℤ → X →L[𝕜] X} (hBw : ∀ n : ℤ, wOne (n + 1) * ‖B n‖ ≤ c * γ n * wInfty n)
    (hInv : ((WithLp.sndL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X)
        (WeightedLp 1 wOne hwOne X)).comp D.subtypeL -
      (weightedPertOp hwInfty hwOne hc hγ_pos hγ_sum hBw).comp
        ((WithLp.fstL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X)
          (WeightedLp 1 wOne hwOne X)).comp D.subtypeL)).IsInvertible) :
    ∀ y : WeightedLp 1 wOne hwOne X, ∃! x : WeightedLp ∞ wInfty hwInfty X,
      ∀ n : ℤ, x (n + 1) - (A n + B n) (x n) = y (n + 1) := by
  let P_w := weightedPertOp hwInfty hwOne hc hγ_pos hγ_sum hBw
  let F_w :=
    (WithLp.fstL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X) (WeightedLp 1 wOne hwOne X)).comp D.subtypeL
  let T_w :=
    (WithLp.sndL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X) (WeightedLp 1 wOne hwOne X)).comp D.subtypeL -
      P_w.comp F_w
  have hBij : Function.Bijective T_w := hInv.bijective
  have hP_eval : ∀ (x : WeightedLp ∞ wInfty hwInfty X) (n : ℤ), P_w x (n + 1) = B n (x n) :=
    fun x n ↦ by simp [P_w, weightedPertOp, twoSidedPertSeq_add_one]
  intro y
  obtain ⟨p, hp⟩ := hBij.2 y
  refine ⟨p.1.fst, fun n ↦ ?_, fun x' hx' ↦ ?_⟩
  · have hp_dom := (hD p.1).mp p.2 n
    have hp_eval : p.1.snd (n + 1) - B n (p.1.fst n) = y (n + 1) := by
      have hTp := congrArg (fun z : WeightedLp 1 wOne hwOne X ↦ z (n + 1)) hp
      simpa [T_w, P_w, F_w, hP_eval] using hTp
    rw [add_apply, ← hp_eval, ← hp_dom]
    abel
  · let y' : WeightedLp 1 wOne hwOne X := y + P_w x'
    let q : WithLp 1 (WeightedLp ∞ wInfty hwInfty X × WeightedLp 1 wOne hwOne X) :=
      WithLp.toLp 1 (x', y')
    have hq : q ∈ D := (hD q).mpr fun n ↦ by
      have hxn := hx' n
      rw [add_apply] at hxn
      have hy'_n : q.snd (n + 1) = y (n + 1) + B n (x' n) := by
        simp [q, y', P_w, hP_eval]
      rw [show q.fst = x' from rfl, hy'_n, ← hxn]
      abel
    have hTq : T_w ⟨q, hq⟩ = T_w p := by
      rw [hp]
      ext m
      simp [T_w, P_w, F_w, q, y']
    exact congrArg (fun r : D ↦ r.1.fst) (hBij.1 hTq)

/-- **Persistence of two-sided $(\mu, \nu)$-dichotomy**
(`\label{theo: persistance unif bound two sided}`): if `x_{n+1} = A_n x_n` admits a two-sided
`(μ, ν)`-dichotomy with exponent `λ > 0` and growth conditions
`sup_{n ∈ ℕ} μ_{-n}^ε ν_{-n} < +∞` and `sup_{n ∈ ℕ} μ_n^{-ε} ν_n < +∞` (`0 ≤ ε < λ`),
`0 < β < λ - ε`, and `(γ_n)_{n ∈ ℤ}` is a positive summable sequence, then for sufficiently small
`c > 0`, any perturbation `(B_n)_{n ∈ ℤ}` with `‖B_n‖ ≤ c γ_n μ_n^β / (ν_{n+1} μ_{n+1}^β)`
preserves the two-sided `(μ, ν)`-dichotomy. -/
theorem twoSided_persistence_unif_bound [CompleteSpace X]
    {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ} {D lam eps β : ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    {γ : ℤ → ℝ} (hγ_pos : ∀ n : ℤ, 0 < γ n) (hγ_sum : Summable γ)
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hNegGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (-(n : ℤ))) ^ eps * ν (-(n : ℤ))))
    (hPosGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (n : ℤ)) ^ (-eps) * ν (n : ℤ)))
    (hβ₀ : 0 < β) (hβ₁ : β < lam - eps) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ → ∀ B : ℤ → X →L[𝕜] X,
      (∀ n : ℤ, ‖B n‖ ≤ c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β)) →
      AdmitsTwoSidedMuNuDichotomy (fun n ↦ A n + B n) μ ν := by
  have hInv := twoSided_dichotomy_to_isInvertible_admOp hμ hν hDich heps₀ heps₁
    hNegGrowth hPosGrowth hβ₀ hβ₁
  have : CompleteSpace (twoSidedAdmOpDomain A hμ hν β) :=
    completeSpace_twoSidedAdmOpDomain A hμ hν β
  have : CompleteSpace (twoSidedAdmOpDomain A hμ hν (-β)) :=
    completeSpace_twoSidedAdmOpDomain A hμ hν (-β)
  have : CompleteSpace (twoSidedAbsAdmOpDomain A hμ hν β) :=
    completeSpace_twoSidedAbsAdmOpDomain A hμ hν β
  obtain ⟨δPos, hδPos, hBallPos⟩ := Metric.isOpen_iff.mp
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible (𝕜 := 𝕜)
      (E := ↥(twoSidedAdmOpDomain A hμ hν β)) (F := TwoSidedLOne hμ hν β X))
    (twoSidedAdmOp A hμ hν β) hInv.1
  obtain ⟨δNeg, hδNeg, hBallNeg⟩ := Metric.isOpen_iff.mp
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible (𝕜 := 𝕜)
      (E := ↥(twoSidedAdmOpDomain A hμ hν (-β))) (F := TwoSidedLOne hμ hν (-β) X))
    (twoSidedAdmOp A hμ hν (-β)) hInv.2.1
  obtain ⟨δAbs, hδAbs, hBallAbs⟩ := Metric.isOpen_iff.mp
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible (𝕜 := 𝕜)
      (E := ↥(twoSidedAbsAdmOpDomain A hμ hν β)) (F := TwoSidedAbsLOne hμ hν β X))
    (twoSidedAbsAdmOp A hμ hν β) hInv.2.2
  let δ : ℝ := min δPos (min δNeg δAbs)
  have hδ : 0 < δ := lt_min hδPos (lt_min hδNeg hδAbs)
  let S : ℝ := ∑' n : ℤ, γ n
  have hS : 0 < S := hγ_sum.tsum_pos (fun n ↦ (hγ_pos n).le) 0 (hγ_pos 0)
  refine ⟨δ / S, div_pos hδ hS, fun c hc₀ hc B hB ↦ ?_⟩
  have hDistWeighted {wInfty wOne : ℤ → ℝ} (hwInfty : ∀ n : ℤ, 0 < wInfty n)
      (hwOne : ∀ n : ℤ, 0 < wOne n)
      (D : Submodule 𝕜 (WithLp 1 (WeightedLp ∞ wInfty hwInfty X × WeightedLp 1 wOne hwOne X)))
      (hBw : ∀ n : ℤ, wOne (n + 1) * ‖B n‖ ≤ c * γ n * wInfty n) :
      dist ((WithLp.sndL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X)
          (WeightedLp 1 wOne hwOne X)).comp D.subtypeL -
        (weightedPertOp hwInfty hwOne hc₀.le hγ_pos hγ_sum hBw).comp
          ((WithLp.fstL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X)
            (WeightedLp 1 wOne hwOne X)).comp D.subtypeL))
        ((WithLp.sndL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X)
          (WeightedLp 1 wOne hwOne X)).comp D.subtypeL) <
        δ := by
    rw [@dist_eq_norm (↥D →L[𝕜] WeightedLp 1 wOne hwOne X) _, sub_sub_cancel_left,
      ContinuousLinearMap.opNorm_neg]
    have hFst : ‖(WithLp.fstL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X)
        (WeightedLp 1 wOne hwOne X)).comp D.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
        rw [one_mul]; exact WithLp.norm_fst_le _ p.1
    have hnorm : ‖(weightedPertOp hwInfty hwOne hc₀.le hγ_pos hγ_sum hBw).comp
        ((WithLp.fstL 1 𝕜 (WeightedLp ∞ wInfty hwInfty X)
          (WeightedLp 1 wOne hwOne X)).comp D.subtypeL)‖ ≤ c * S :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (norm_weightedPertOp_le hwInfty hwOne hc₀.le hγ_pos hγ_sum hBw) hFst
          (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg hc₀.le hS.le)).trans_eq (mul_one _)
    exact hnorm.trans_lt ((lt_div_iff₀ hS).mp hc)
  have hBPos : ∀ n : ℤ, twoSidedOneWeight μ ν β (n + 1) * ‖B n‖ ≤
      c * γ n * twoSidedInftyWeight μ β n :=
    twoSidedOneWeight_mul_pert_le hμ hν hc₀.le le_rfl hγ_pos hB
  have hBNeg : ∀ n : ℤ, twoSidedOneWeight μ ν (-β) (n + 1) * ‖B n‖ ≤
      c * γ n * twoSidedInftyWeight μ (-β) n :=
    twoSidedOneWeight_mul_pert_le hμ hν hc₀.le (by linarith) hγ_pos hB
  have hBAbs : ∀ n : ℤ, twoSidedAbsOneWeight μ ν β (n + 1) * ‖B n‖ ≤
      c * γ n * twoSidedAbsInftyWeight μ β n :=
    twoSidedAbsOneWeight_mul_pert_le hμ hν hc₀.le hβ₀.le hγ_pos hB
  have hInvPos := hBallPos ((hDistWeighted _ _ (twoSidedAdmOpDomain A hμ hν β) hBPos).trans_le
    (min_le_left _ _))
  have hInvNeg := hBallNeg ((hDistWeighted _ _ (twoSidedAdmOpDomain A hμ hν (-β)) hBNeg).trans_le
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hInvAbs := hBallAbs ((hDistWeighted _ _ (twoSidedAbsAdmOpDomain A hμ hν β) hBAbs).trans_le
    ((min_le_right _ _).trans (min_le_right _ _)))
  exact twoSided_admissibility_to_dichotomy hμ hν hβ₀
    (weighted_admissible_of_perturbed_isInvertible (twoSidedAdmOpDomain A hμ hν β)
      (mem_twoSidedAdmOpDomain_iff A hμ hν β) hc₀.le hγ_pos hγ_sum hBPos hInvPos)
    (weighted_admissible_of_perturbed_isInvertible (twoSidedAdmOpDomain A hμ hν (-β))
      (mem_twoSidedAdmOpDomain_iff A hμ hν (-β)) hc₀.le hγ_pos hγ_sum hBNeg hInvNeg)
    (weighted_admissible_of_perturbed_isInvertible (twoSidedAbsAdmOpDomain A hμ hν β)
      (mem_twoSidedAbsAdmOpDomain_iff A hμ hν β) hc₀.le hγ_pos hγ_sum hBAbs hInvAbs)

/-- **Two-sided persistence under non-superexponential growth**: when `μ (n + 1) ≤ K * μ n` for
some `K > 0` and all `n : ℤ`, the ratio `(μ n / μ (n + 1)) ^ β` is uniformly bounded below by
`K ^ (-β)`, so the perturbation condition reduces to `‖B n‖ ≤ c * γ n / ν (n + 1)` for `c > 0`
sufficiently small. -/
theorem twoSided_persistence_of_le_mul [CompleteSpace X]
    {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ} {D lam eps : ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    {γ : ℤ → ℝ} (hγ_pos : ∀ n : ℤ, 0 < γ n) (hγ_sum : Summable γ)
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hNegGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (-(n : ℤ))) ^ eps * ν (-(n : ℤ))))
    (hPosGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (n : ℤ)) ^ (-eps) * ν (n : ℤ)))
    (hGrow : ∃ K : ℝ, 0 < K ∧ ∀ n : ℤ, μ (n + 1) ≤ K * μ n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ → ∀ B : ℤ → X →L[𝕜] X,
      (∀ n : ℤ, ‖B n‖ ≤ c * γ n / ν (n + 1)) →
      AdmitsTwoSidedMuNuDichotomy (fun n ↦ A n + B n) μ ν := by
  obtain ⟨K, hK, hK_le⟩ := hGrow
  let β : ℝ := (lam - eps) / 2
  have hβ₀ : 0 < β := by dsimp [β]; linarith
  have hβ₁ : β < lam - eps := by dsimp [β]; linarith
  obtain ⟨c₀, hc₀, hPers⟩ := twoSided_persistence_unif_bound hμ hν hγ_pos hγ_sum hDich
    heps₀ heps₁ hNegGrowth hPosGrowth hβ₀ hβ₁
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

/-- For a two-sided growth rate `μ`, weights `ν` with `1 ≤ ν n`, `0 ≤ γ n`, `0 ≤ c`, and
`β ≤ λ`, the `λ`-exponent perturbation bound implies the `β`-exponent perturbation bound. -/
theorem twoSided_robalt_le_unif_bound {μ ν γ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hν : ∀ n : ℤ, 1 ≤ ν n) (hγ : ∀ n : ℤ, 0 ≤ γ n) {c lam β : ℝ} (hc : 0 ≤ c) (hβ : β ≤ lam)
    (n : ℤ) :
    c * γ n * (μ n) ^ lam / (ν (n + 1) * (μ (n + 1)) ^ lam) ≤
      c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β) := by
  have hμn := hμ.pos n
  have hμn1 := hμ.pos (n + 1)
  have hνn1 : 0 < ν (n + 1) := lt_of_lt_of_le zero_lt_one (hν (n + 1))
  have hrpow : (μ n / μ (n + 1)) ^ lam ≤ (μ n / μ (n + 1)) ^ β :=
    Real.rpow_le_rpow_of_exponent_ge (hμ.div_pos n (n + 1))
      (hμ.div_le_one_of_le (by omega)) hβ
  rw [Real.div_rpow hμn.le hμn1.le, Real.div_rpow hμn.le hμn1.le] at hrpow
  have hcg : 0 ≤ c * γ n / ν (n + 1) := div_nonneg (mul_nonneg hc (hγ n)) hνn1.le
  calc c * γ n * (μ n) ^ lam / (ν (n + 1) * (μ (n + 1)) ^ lam)
      = (c * γ n / ν (n + 1)) * ((μ n) ^ lam / (μ (n + 1)) ^ lam) := by ring
    _ ≤ (c * γ n / ν (n + 1)) * ((μ n) ^ β / (μ (n + 1)) ^ β) :=
        mul_le_mul_of_nonneg_left hrpow hcg
    _ = c * γ n * (μ n) ^ β / (ν (n + 1) * (μ (n + 1)) ^ β) := by ring

end Comparison

end Persistence

end Papers.arxiv_2406_04126
