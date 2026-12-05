/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02356.PMGTKatyushaXTheorem

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extension of PMGT-KatyushaX to General Convex Objectives (`arXiv:2402.02356v1`)

Formalizes the Tikhonov regularization reduction from the general convex (`σ = 0`) decentralized
sum-of-nonconvex setting to the strongly convex PMGT-KatyushaX theorem (`appendix.tex:1390-1438`).

## Main declarations

* `GeneralConvexSpec`: decentralized sum-of-nonconvex problem specification allowing `σ_f = 0`
  and `σ_ψ = 0` (`generalSmooth`, `generalGrad`, `generalCompObj`), together with constructors
  `GeneralConvexSpec.ofConvex` and `ProblemSpec.toGeneralConvexSpec`.
* `tikhonovPsi`, `tikhonovSpec`: Tikhonov-regularized strongly convex `ProblemSpec` with
  `ψ_ε(x) = ψ(x) + (ε_f / 2) ‖x‖²` (`σ_ψ_ε = σ_ψ + ε_f > 0`).
* `tikhonov_subopt_le`, `tikhonov_katyushaX_convergence`: general `F_ε` Tikhonov convergence
  bound (`appendix.tex:1414-1438`) with genuine `katyushaXMeasure` Bochner integrability.
* `generalConvexTikhonovParam`, `theorem_general_convex`, `theorem_general_convex_zero_init`:
  repaired non-circular general convex theorem (`appendix.tex:1400-1413`) with
  `ε_f = min ε (ε / max 1 ‖x*‖²)`, achieving `𝔼[F(ȳ^K) - F(x*)] ≤ ε` and explicit SFO and
  communication complexities.

## Source correspondence

* `appendix.tex:1394-1399`: `tikhonovPsi`, `tikhonovSpec`.
* `appendix.tex:1400-1413`: `generalConvexTikhonovParam`, `theorem_general_convex`.
* `appendix.tex:1414-1438`: `tikhonov_subopt_le`, `tikhonov_katyushaX_convergence`.

## Formalization Notes

* `appendix.tex:1402, 1430, 1435`: the source defines `ε_f = min (ε, ε / ‖x_ε^*‖²)` circularly
  using the regularized minimizer `x_ε^*` (and divides by `0` when `x* = 0`), writes
  `(ε_f / 2) max (‖x_ε^*‖², 1)` in place of `(ε_f / 2) ‖x*‖²`, and omits guards for
  `F(ȳ^0) - F(x*) < ε` inside `log`. We repair `ε_f := min ε (ε / max 1 ‖x*‖²)` using a
  fixed minimizer `x*` of `F` and guard the logarithm with `max 1 (...)` (see
  `ErrataAndWitnesses.counterexample_general_convex_log_and_tikhonov`).
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

public section

namespace Papers.arxiv_2402_02356

section GeneralConvexProblem

/-- Problem specification for decentralized composite sum-of-nonconvex optimization in the
general convex setting (`appendix.tex:1390-1402`): `m > 0` agents, `n > 0` component functions
per agent, `f` `L`-smooth and `σ_f`-strongly convex (`σ_f ≥ 0`), `ψ` continuous and `σ_ψ`-strongly
convex (`σ_ψ ≥ 0`, allowing `σ_f = σ_ψ = 0`), each `f_{i,j}` `(ℓ₁, ℓ₂)`-smooth with
`0 ≤ ℓ₁ ≤ ℓ₂`, and `W` gossip-mixing (`Matrix.IsGossipMixing W`). -/
structure GeneralConvexSpec (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m n : ℕ) where
  hm : 0 < m
  hn : 0 < n
  /-- Local nonconvex component objectives `f_{i,j} : H → ℝ` for agent `i` and sample `j`. -/
  fComp : Fin m → Fin n → H → ℝ
  /-- Gradient fields `∇f_{i,j} : H → H` for each component function `f_{i,j}`. -/
  gComp : Fin m → Fin n → H → H
  /-- Shared convex regularizer `ψ : H → ℝ`. -/
  ψ : H → ℝ
  /-- Global smoothness constant `L > 0` of `f`. -/
  L : ℝ
  /-- Upper smoothness constant `ℓ₁ ≥ 0` of each component `f_{i,j}`. -/
  ℓ₁ : ℝ
  /-- Lower smoothness constant `ℓ₂ > 0` of each component `f_{i,j}` (`ℓ₁ ≤ ℓ₂`). -/
  ℓ₂ : ℝ
  /-- Strong convexity parameter `σ_f ≥ 0` of global smooth objective `f`. -/
  σf : ℝ
  /-- Strong convexity parameter `σ_ψ ≥ 0` of regularizer `ψ`. -/
  σψ : ℝ
  hL_pos : 0 < L
  hℓ₁_nonneg : 0 ≤ ℓ₁
  hℓ₁_le_ℓ₂ : ℓ₁ ≤ ℓ₂
  hℓ₂_pos : 0 < ℓ₂
  hσf_nonneg : 0 ≤ σf
  hσψ_nonneg : 0 ≤ σψ
  hcomp_smooth : ∀ i j, IsLowerUpperSmooth ℓ₁ ℓ₂ (fComp i j) (gComp i j)
  hf_smooth : TauCeti.HasLipschitzGrad L
    (fun x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, fComp i j x)
    (fun x ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, (n : ℝ)⁻¹ • ∑ j : Fin n, gComp i j x)
  hf_strong : StrongConvexOn univ σf
    (fun x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, fComp i j x)
  hψ_strong : StrongConvexOn univ σψ ψ
  hψ_cont : Continuous ψ
  /-- Symmetric doubly-stochastic gossip mixing matrix `W` across the `m` agents. -/
  W : Matrix (Fin m) (Fin m) ℝ
  hW_gm : Matrix.IsGossipMixing W

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

/-- Global smooth objective `f(x) = (m n)⁻¹ ∑ i j f_{i,j}(x)` of a `GeneralConvexSpec`. -/
def generalSmooth (P : GeneralConvexSpec H m n) (x : H) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, P.fComp i j x

theorem generalSmooth_def (P : GeneralConvexSpec H m n) (x : H) :
    generalSmooth P x =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, P.fComp i j x := by rfl

/-- Global smooth gradient `∇f(x) = (m n)⁻¹ ∑ i j ∇f_{i,j}(x)` of a `GeneralConvexSpec`. -/
def generalGrad (P : GeneralConvexSpec H m n) (x : H) : H :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, (n : ℝ)⁻¹ • ∑ j : Fin n, P.gComp i j x

theorem generalGrad_def (P : GeneralConvexSpec H m n) (x : H) :
    generalGrad P x =
      (m : ℝ)⁻¹ • ∑ i : Fin m, (n : ℝ)⁻¹ • ∑ j : Fin n, P.gComp i j x := by rfl

/-- Global composite objective `F(x) = f(x) + ψ(x)` of a `GeneralConvexSpec`. -/
def generalCompObj (P : GeneralConvexSpec H m n) (x : H) : ℝ :=
  generalSmooth P x + P.ψ x

theorem generalCompObj_def (P : GeneralConvexSpec H m n) (x : H) :
    generalCompObj P x = generalSmooth P x + P.ψ x := by rfl

/-- Construct a `GeneralConvexSpec` directly from `ConvexOn` assumptions (`σf = 0, σψ = 0`). -/
def GeneralConvexSpec.ofConvex (hm : 0 < m) (hn : 0 < n)
    (fComp : Fin m → Fin n → H → ℝ) (gComp : Fin m → Fin n → H → H) (ψ : H → ℝ)
    {L ℓ₁ ℓ₂ : ℝ} (hL_pos : 0 < L) (hℓ₁_nonneg : 0 ≤ ℓ₁) (hℓ₁_le_ℓ₂ : ℓ₁ ≤ ℓ₂)
    (hℓ₂_pos : 0 < ℓ₂) (hcomp_smooth : ∀ i j, IsLowerUpperSmooth ℓ₁ ℓ₂ (fComp i j) (gComp i j))
    (hf_smooth : TauCeti.HasLipschitzGrad L
      (fun x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, fComp i j x)
      (fun x ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, (n : ℝ)⁻¹ • ∑ j : Fin n, gComp i j x))
    (hf_conv : ConvexOn ℝ univ
      (fun x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, fComp i j x))
    (hψ_conv : ConvexOn ℝ univ ψ) (hψ_cont : Continuous ψ)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW_gm : Matrix.IsGossipMixing W) :
    GeneralConvexSpec H m n where
  hm := hm
  hn := hn
  fComp := fComp
  gComp := gComp
  ψ := ψ
  L := L
  ℓ₁ := ℓ₁
  ℓ₂ := ℓ₂
  σf := 0
  σψ := 0
  hL_pos := hL_pos
  hℓ₁_nonneg := hℓ₁_nonneg
  hℓ₁_le_ℓ₂ := hℓ₁_le_ℓ₂
  hℓ₂_pos := hℓ₂_pos
  hσf_nonneg := le_rfl
  hσψ_nonneg := le_rfl
  hcomp_smooth := hcomp_smooth
  hf_smooth := hf_smooth
  hf_strong := strongConvexOn_zero.mpr hf_conv
  hψ_strong := strongConvexOn_zero.mpr hψ_conv
  hψ_cont := hψ_cont
  W := W
  hW_gm := hW_gm

/-- Forget strict positivity of `σ_f + σ_ψ` to view any `ProblemSpec` as a `GeneralConvexSpec`. -/
def ProblemSpec.toGeneralConvexSpec (P : ProblemSpec H m n) : GeneralConvexSpec H m n where
  hm := P.hm
  hn := P.hn
  fComp := P.fComp
  gComp := P.gComp
  ψ := P.ψ
  L := P.L
  ℓ₁ := P.ℓ₁
  ℓ₂ := P.ℓ₂
  σf := P.σf
  σψ := P.σψ
  hL_pos := P.hL_pos
  hℓ₁_nonneg := P.hℓ₁_nonneg
  hℓ₁_le_ℓ₂ := P.hℓ₁_le_ℓ₂
  hℓ₂_pos := P.hℓ₂_pos
  hσf_nonneg := P.hσf_nonneg
  hσψ_nonneg := P.hσψ_nonneg
  hcomp_smooth := P.hcomp_smooth
  hf_smooth := P.hf_smooth
  hf_strong := P.hf_strong
  hψ_strong := P.hψ_strong
  hψ_cont := P.hψ_cont
  W := P.W
  hW_gm := P.hW_gm

/-- Tikhonov-regularized nonsmooth component `ψ_ε(x) = ψ(x) + (εf / 2) ‖x‖²`
(`appendix.tex:1395`). -/
def tikhonovPsi (P : GeneralConvexSpec H m n) (εf : ℝ) (x : H) : ℝ :=
  P.ψ x + (εf / 2) * ‖x‖ ^ 2

theorem tikhonovPsi_def (P : GeneralConvexSpec H m n) (εf : ℝ) (x : H) :
    tikhonovPsi P εf x = P.ψ x + (εf / 2) * ‖x‖ ^ 2 := by rfl

theorem tikhonovPsi_strongConvex (P : GeneralConvexSpec H m n) (εf : ℝ) :
    StrongConvexOn univ (P.σψ + εf) (tikhonovPsi P εf) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : H ↦ tikhonovPsi P εf x - (P.σψ + εf) / (2 : ℝ) * ‖x‖ ^ 2) =
      fun x : H ↦ P.ψ x - P.σψ / (2 : ℝ) * ‖x‖ ^ 2 := by
    ext x; dsimp only [tikhonovPsi]; ring
  rw [heq]
  exact strongConvexOn_iff_convex.mp P.hψ_strong

theorem tikhonovPsi_cont (P : GeneralConvexSpec H m n) (εf : ℝ) :
    Continuous (tikhonovPsi P εf) :=
  P.hψ_cont.add (continuous_const.mul (continuous_norm.pow 2))

/-- Tikhonov-regularized strongly convex problem specification (`appendix.tex:1395-1397`) with
`ψ_ε(x) = ψ(x) + (εf / 2) ‖x‖²` and `σψ_ε = P.σψ + εf > 0`. -/
def tikhonovSpec (P : GeneralConvexSpec H m n) {εf : ℝ} (hεf : 0 < εf) : ProblemSpec H m n where
  hm := P.hm
  hn := P.hn
  fComp := P.fComp
  gComp := P.gComp
  ψ := tikhonovPsi P εf
  L := P.L
  ℓ₁ := P.ℓ₁
  ℓ₂ := P.ℓ₂
  σf := P.σf
  σψ := P.σψ + εf
  hL_pos := P.hL_pos
  hℓ₁_nonneg := P.hℓ₁_nonneg
  hℓ₁_le_ℓ₂ := P.hℓ₁_le_ℓ₂
  hℓ₂_pos := P.hℓ₂_pos
  hσf_nonneg := P.hσf_nonneg
  hσψ_nonneg := add_nonneg P.hσψ_nonneg hεf.le
  hσ_pos := by linarith only [P.hσf_nonneg, P.hσψ_nonneg, hεf]
  hcomp_smooth := P.hcomp_smooth
  hf_smooth := P.hf_smooth
  hf_strong := P.hf_strong
  hψ_strong := tikhonovPsi_strongConvex P εf
  hψ_cont := tikhonovPsi_cont P εf
  W := P.W
  hW_gm := P.hW_gm

theorem compObj_tikhonovSpec (P : GeneralConvexSpec H m n) {εf : ℝ} (hεf : 0 < εf) (x : H) :
    compObj (tikhonovSpec P hεf) x = generalCompObj P x + (εf / 2) * ‖x‖ ^ 2 := by
  simp only [compObj_def, globalSmooth_def, tikhonovSpec, tikhonovPsi_def, generalCompObj_def,
    generalSmooth_def]
  ring

theorem totalStrong_tikhonovSpec (P : GeneralConvexSpec H m n) {εf : ℝ} (hεf : 0 < εf) :
    totalStrong (tikhonovSpec P hεf) = P.σf + P.σψ + εf := by
  simp only [totalStrong_def, tikhonovSpec]
  ring

theorem le_totalStrong_tikhonovSpec (P : GeneralConvexSpec H m n) {εf : ℝ} (hεf : 0 < εf) :
    εf ≤ totalStrong (tikhonovSpec P hεf) := by
  rw [totalStrong_tikhonovSpec]
  linarith only [P.hσf_nonneg, P.hσψ_nonneg]

/-- Deterministic Tikhonov suboptimality comparison (`appendix.tex:1419-1437`):
1. `F_ε(x_ε^*) ≤ F(x*) + (εf / 2) ‖x*‖²`
2. `F(y) - F(x*) ≤ (F_ε(y) - F_ε(x_ε^*)) + (εf / 2) ‖x*‖²`
3. `F_ε(x0) - F_ε(x_ε^*) ≤ (F(x0) - F(x*)) + (εf / 2) ‖x0‖²`. -/
theorem tikhonov_subopt_le (P : GeneralConvexSpec H m n) {εf : ℝ} (hεf : 0 < εf)
    {xStar xEps : H} (hxStar : IsMinOn (generalCompObj P) univ xStar)
    (hxEps : IsMinOn (compObj (tikhonovSpec P hεf)) univ xEps) (x0 y : H) :
    compObj (tikhonovSpec P hεf) xEps - generalCompObj P xStar ≤ (εf / 2) * ‖xStar‖ ^ 2 ∧
      generalCompObj P y - generalCompObj P xStar ≤
        (compObj (tikhonovSpec P hεf) y - compObj (tikhonovSpec P hεf) xEps) +
          (εf / 2) * ‖xStar‖ ^ 2 ∧
      compObj (tikhonovSpec P hεf) x0 - compObj (tikhonovSpec P hεf) xEps ≤
        (generalCompObj P x0 - generalCompObj P xStar) + (εf / 2) * ‖x0‖ ^ 2 := by
  let Pε := tikhonovSpec P hεf
  have h1 : compObj Pε xEps ≤ generalCompObj P xStar + (εf / 2) * ‖xStar‖ ^ 2 := by
    have hm : compObj Pε xEps ≤ compObj Pε xStar := hxEps (mem_univ xStar)
    rwa [compObj_tikhonovSpec P hεf xStar] at hm
  have h2 : generalCompObj P y - generalCompObj P xStar ≤
      (compObj Pε y - compObj Pε xEps) + (εf / 2) * ‖xStar‖ ^ 2 := by
    have hy : generalCompObj P y ≤ compObj Pε y := by
      rw [compObj_tikhonovSpec]
      have hnn : 0 ≤ (εf / 2) * ‖y‖ ^ 2 := by positivity
      linarith only [hnn]
    linarith only [hy, h1]
  have h3 : compObj Pε x0 - compObj Pε xEps ≤
      (generalCompObj P x0 - generalCompObj P xStar) + (εf / 2) * ‖x0‖ ^ 2 := by
    have hlow : generalCompObj P xStar ≤ compObj Pε xEps := by
      have hm1 : generalCompObj P xStar ≤ generalCompObj P xEps := hxStar (mem_univ xEps)
      have hm2 : generalCompObj P xEps ≤ compObj Pε xEps := by
        rw [compObj_tikhonovSpec]
        have hnn : 0 ≤ (εf / 2) * ‖xEps‖ ^ 2 := by positivity
        linarith only [hnn]
      exact hm1.trans hm2
    rw [compObj_tikhonovSpec P hεf x0]
    linarith only [hlow]
  exact ⟨by linarith only [h1], h2, h3⟩

end GeneralConvexProblem

section TikhonovConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma measurableSingletonClass_trace' (K m b n : ℕ) :
    MeasurableSingletonClass (Fin K → EpochSample m b n) := by
  have h1 : MeasurableSingletonClass (EpochSample m b n) :=
    ⟨fun ⟨t, ξ⟩ ↦ by
      change MeasurableSet[⨅ a, MeasurableSpace.map (Sigma.mk a) inferInstance] _
      rw [MeasurableSpace.measurableSet_iInf]
      intro s
      change MeasurableSet (Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)))
      by_cases h : s = t
      · subst h
        rw [show Sigma.mk s ⁻¹' ({⟨s, ξ⟩} : Set (EpochSample m b n)) = {ξ} by ext; simp]
        exact measurableSet_singleton ξ
      · rw [show Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)) = ∅ by ext; simp [h]]
        exact MeasurableSet.empty⟩
  infer_instance

private lemma aesm_trace {K m b n : ℕ} (μ : Measure (Fin K → EpochSample m b n))
    (φ : (Fin K → EpochSample m b n) → ℝ) : AEStronglyMeasurable φ μ :=
  have := measurableSingletonClass_trace' K m b n
  Measurable.aestronglyMeasurable fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma integrable_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma norm_add_two_sq {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith only [this, sq_nonneg (‖a‖ - ‖b‖)]

private lemma dist_sq_le_compObj_sub (P : ProblemSpec H m n) {xStar : H}
    (hxStar : IsMinOn (compObj P) univ xStar) (y : H) :
    ‖y - xStar‖ ^ 2 ≤ (2 / totalStrong P) * (compObj P y - compObj P xStar) := by
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hs := (compObj_strongConvex P).half_mul_norm_sub_sq_le_of_isMin hxStar y
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 / totalStrong P)
  rwa [← mul_assoc, div_mul_div_comm, mul_comm 2 (totalStrong P),
    div_self (by positivity), one_mul] at hm

private lemma katyushaXTrace_four_integrable [CompleteSpace H] (P : ProblemSpec H m n) {η τ α : ℝ}
    (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 2) (M : ℕ)
    {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) (hα1 : α = (t₀ : ℝ) * η / (2 * τ))
    (hα2 : α = 2 * τ / totalStrong P) {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (hρ_tau : 64 * fastMixRate P.hW_gm M ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) ≤ 1)
    (x0 xStar : H) (hxStar : IsMinOn (compObj P) univ xStar) (k : ℕ) :
    let tr := katyushaXTrace P η hη.le τ α M b t₀ x0
    Integrable (fun ξ ↦ compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj P xStar)
        (katyushaXMeasure k m b n p) ∧
      Integrable (fun ξ ↦ ‖xStar - TauCeti.finiteMean ℝ (tr k ξ).qCurr‖ ^ 2)
        (katyushaXMeasure k m b n p) ∧
      Integrable (fun ξ ↦ ‖TauCeti.finiteMean ℝ (tr k ξ).xCurr - xStar‖ ^ 2)
        (katyushaXMeasure k m b n p) ∧
      Integrable (fun ξ ↦ kxZOut η (tr k ξ)) (katyushaXMeasure k m b n p) := by
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hα_pos : 0 < α := by rw [hα2]; positivity
  induction k with
  | zero =>
    have := isProbabilityMeasure_katyushaXMeasure 0 m b P.hn p
    have heq : ∀ ξ : Fin 0 → EpochSample m b n,
        katyushaXTrace P η hη.le τ α M b t₀ x0 0 ξ = katyushaXInitState P x0 :=
      fun ξ ↦ katyushaXTrace_zero P η hη.le τ α M b t₀ x0 ξ
    dsimp only
    simp_rw [heq]
    refine ⟨integrable_const _, integrable_const _, integrable_const _, integrable_const _⟩
  | succ k ih =>
    have := isProbabilityMeasure_epochMeasure m b P.hn p
    have := isProbabilityMeasure_katyushaXMeasure k m b P.hn p
    obtain ⟨ihΔ, ihQ, ihX, ihZ⟩ := ih
    set tr := katyushaXTrace P η hη.le τ α M b t₀ x0
    have hs_inv : ∀ ξ₀ : Fin k → EpochSample m b n,
        TauCeti.finiteMean ℝ (tr k ξ₀).sHat =
          (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i ((tr k ξ₀).xCurr i) :=
      fun ξ₀ ↦ katyushaXTrace_sHat_mean P η hη.le τ α M b t₀ x0 k ξ₀
    have hX_succ_fib : ∀ ξ₀ : Fin k → EpochSample m b n,
        ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2 ≤
          2 * τ ^ 2 * ‖xStar - TauCeti.finiteMean ℝ (tr k ξ₀).qCurr‖ ^ 2 +
            4 * (1 - τ) ^ 2 / totalStrong P *
              (compObj P (TauCeti.finiteMean ℝ (tr k ξ₀).yCurr) - compObj P xStar) :=
      fun ξ₀ ↦ by
        rw [norm_sub_rev xStar]
        exact xMeanDist_sq_le P τ M (tr k ξ₀) hxStar
    have hX_succ_base : Integrable (fun ξ₀ ↦
        ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2)
        (katyushaXMeasure k m b n p) := by
      refine ((ihQ.const_mul (2 * τ ^ 2)).add
        (ihΔ.const_mul (4 * (1 - τ) ^ 2 / totalStrong P))).mono'
        (aesm_trace _ _) (ae_of_all _ fun ξ₀ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hX_succ_fib ξ₀
    have hX_succ : Integrable (fun ξ ↦ ‖TauCeti.finiteMean ℝ (tr (k + 1) ξ).xCurr - xStar‖ ^ 2)
        (katyushaXMeasure (k + 1) m b n p) := by
      refine integrable_katyushaXMeasure_snoc P.hn p (fun ξ₀ ↦ ?_) ?_
      · simp only [tr, katyushaXTrace_snoc, katyushaXStep_xCurr]
        exact integrable_const _
      · refine hX_succ_base.congr (ae_of_all _ fun ξ₀ ↦ ?_)
        dsimp only
        simp_rw [tr, katyushaXTrace_snoc, katyushaXStep_xCurr, Real.norm_of_nonneg (sq_nonneg _),
          integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hdisp_base : Integrable (fun ξ₀ ↦
        ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
          TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2) (katyushaXMeasure k m b n p) := by
      refine ((hX_succ_base.const_mul 2).add (ihX.const_mul 2)).mono'
        (aesm_trace _ _) (ae_of_all _ fun ξ₀ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h2 := norm_add_two_sq (TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar)
        (xStar - TauCeti.finiteMean ℝ (tr k ξ₀).xCurr)
      dsimp only [Pi.add_apply]
      simpa only [sub_add_sub_cancel, norm_sub_rev xStar] using h2
    have hlyap_fib : ∀ ξ₀ : Fin k → EpochSample m b n,
        (2 / totalStrong P) * ∫ e, (compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) ∂epochMeasure m b n p +
            ((1 + τ / 2) / 2) * ∫ e, ‖xStar - TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2 ∂epochMeasure m b n p ≤
          (1 + τ / 2)⁻¹ * ((2 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
                (tr k ξ₀).yCurr) - compObj P xStar) +
              ((1 + τ / 2) / 2) * ‖xStar - TauCeti.finiteMean ℝ (tr k ξ₀).qCurr‖ ^ 2) +
            (1 / (2 * totalStrong P)) * innerJ P b η * kxZOut η (tr k ξ₀) +
            (12 * fastMixRate P.hW_gm M ^ 2 * m * P.ℓ₁ * P.ℓ₂ * innerJ P b η * η ^ 2 /
                totalStrong P) *
              ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
                TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2 :=
      fun ξ₀ ↦ by
        simpa only [tr, katyushaXTrace_snoc] using katyushaX_lyapunov_step_le P hη hηL hτ_pos hτ_le
          M hb ht₀ hα1 hα2 hp_eq hp_bound hρ hJρ (tr k ξ₀) (hs_inv ξ₀) hxStar
    have hrhs_int : Integrable (fun ξ₀ ↦
        (1 + τ / 2)⁻¹ * ((2 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
              (tr k ξ₀).yCurr) - compObj P xStar) +
            ((1 + τ / 2) / 2) * ‖xStar - TauCeti.finiteMean ℝ (tr k ξ₀).qCurr‖ ^ 2) +
          (1 / (2 * totalStrong P)) * innerJ P b η * kxZOut η (tr k ξ₀) +
          (12 * fastMixRate P.hW_gm M ^ 2 * m * P.ℓ₁ * P.ℓ₂ * innerJ P b η * η ^ 2 /
              totalStrong P) *
            ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
              TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2) (katyushaXMeasure k m b n p) :=
      ((((ihΔ.const_mul _).add (ihQ.const_mul _)).const_mul _).add
        (ihZ.const_mul _)).add (hdisp_base.const_mul _)
    have hΔ_succ : Integrable (fun ξ ↦ compObj P (TauCeti.finiteMean ℝ (tr (k + 1) ξ).yCurr) -
        compObj P xStar) (katyushaXMeasure (k + 1) m b n p) := by
      refine integrable_katyushaXMeasure_snoc P.hn p (fun ξ₀ ↦ ?_) ?_
      · simpa only [tr, katyushaXTrace_snoc] using
          (katyushaX_inner_step_integrable P hη hηL hα_pos τ M hb ht₀ hp_eq hp_bound hρ hJρ
            (tr k ξ₀) (hs_inv ξ₀) xStar).1
      · refine (hrhs_int.const_mul (totalStrong P / 2)).mono' (aesm_trace _ _)
          (ae_of_all _ fun ξ₀ ↦ ?_)
        have hnn : 0 ≤ ∫ e, ‖compObj P (TauCeti.finiteMean ℝ
            (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar‖ ∂epochMeasure m b n p :=
          integral_nonneg fun _ ↦ norm_nonneg _
        have heq_n : ∫ e, ‖compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar‖ ∂epochMeasure m b n p =
            ∫ e, (compObj P (TauCeti.finiteMean ℝ (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) -
              compObj P xStar) ∂epochMeasure m b n p :=
          integral_congr_ae (ae_of_all _ fun _ ↦
            Real.norm_of_nonneg (sub_nonneg.mpr (hxStar (mem_univ _))))
        have hq_nn : 0 ≤ ((1 + τ / 2) / 2) * ∫ e, ‖xStar - TauCeti.finiteMean ℝ
            (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2 ∂epochMeasure m b n p :=
          mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
        rw [Real.norm_of_nonneg hnn, heq_n]
        have hle : (2 / totalStrong P) * ∫ e, (compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) ∂epochMeasure m b n p ≤
            (1 + τ / 2)⁻¹ * ((2 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
                  (tr k ξ₀).yCurr) - compObj P xStar) +
                ((1 + τ / 2) / 2) * ‖xStar - TauCeti.finiteMean ℝ (tr k ξ₀).qCurr‖ ^ 2) +
              (1 / (2 * totalStrong P)) * innerJ P b η * kxZOut η (tr k ξ₀) +
              (12 * fastMixRate P.hW_gm M ^ 2 * m * P.ℓ₁ * P.ℓ₂ * innerJ P b η * η ^ 2 /
                  totalStrong P) *
                ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
                  TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2 := by
          linarith only [hlyap_fib ξ₀, hq_nn]
        have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ totalStrong P / 2)
        rw [← mul_assoc, show (totalStrong P / 2) * (2 / totalStrong P) = 1 by
          field_simp [hσ_pos.ne'], one_mul] at hm
        exact hm
    have hQ_succ : Integrable (fun ξ ↦ ‖xStar - TauCeti.finiteMean ℝ (tr (k + 1) ξ).qCurr‖ ^ 2)
        (katyushaXMeasure (k + 1) m b n p) := by
      refine integrable_katyushaXMeasure_snoc P.hn p (fun ξ₀ ↦ ?_) ?_
      · simpa only [tr, katyushaXTrace_snoc] using
          (katyushaX_inner_step_integrable P hη hηL hα_pos τ M hb ht₀ hp_eq hp_bound hρ hJρ
            (tr k ξ₀) (hs_inv ξ₀) xStar).2.2.2.2
      · refine (hrhs_int.const_mul 2).mono' (aesm_trace _ _) (ae_of_all _ fun ξ₀ ↦ ?_)
        have hnn : 0 ≤ ∫ e, ‖‖xStar - TauCeti.finiteMean ℝ
            (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2‖ ∂epochMeasure m b n p :=
          integral_nonneg fun _ ↦ norm_nonneg _
        have heq_n : ∫ e, ‖‖xStar - TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2‖ ∂epochMeasure m b n p =
            ∫ e, ‖xStar - TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2 ∂epochMeasure m b n p :=
          integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
        have hΔ_nn : 0 ≤ (2 / totalStrong P) * ∫ e, (compObj P (TauCeti.finiteMean ℝ
            (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) ∂epochMeasure m b n p :=
          mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _)))
        have h12 : (1 / 2 : ℝ) * ∫ e, ‖xStar - TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2 ∂epochMeasure m b n p ≤
            ((1 + τ / 2) / 2) * ∫ e, ‖xStar - TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2 ∂epochMeasure m b n p :=
          mul_le_mul_of_nonneg_right (by linarith only [hτ_pos])
            (integral_nonneg fun _ ↦ sq_nonneg _)
        rw [Real.norm_of_nonneg hnn, heq_n]
        linarith only [hlyap_fib ξ₀, hΔ_nn, h12]
    have hΔ_succ_base := (integral_katyushaXMeasure_succ P.hn p hΔ_succ).1
    have hz_fib : ∀ ξ₀ : Fin k → EpochSample m b n,
        Integrable (fun e ↦ kxZOut η (tr (k + 1) (Fin.snoc ξ₀ e))) (epochMeasure m b n p) ∧
          ∫ e, kxZOut η (tr (k + 1) (Fin.snoc ξ₀ e)) ∂epochMeasure m b n p ≤
            (1 / 3 : ℝ) * kxZOut η (tr k ξ₀) +
              (1 / 3 : ℝ) * fastMixRate P.hW_gm M ^ 2 * m * b *
                ((∫ e, ‖TauCeti.finiteMean ℝ (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr -
                    TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀))‖ ^ 2
                  ∂epochMeasure m b n p) +
                  ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
                    TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2) := fun ξ₀ ↦ by
      simpa only [tr, katyushaXTrace_snoc] using katyushaXZOut_step_le P hη hηL hτ_pos hτ_le M
        hb ht₀ hα1 hα2 hp_eq hp_bound hρ hJρ hρ_tau (tr k ξ₀) (hs_inv ξ₀)
    have hZ_succ : Integrable (fun ξ ↦ kxZOut η (tr (k + 1) ξ))
        (katyushaXMeasure (k + 1) m b n p) := by
      refine integrable_katyushaXMeasure_snoc P.hn p (fun ξ₀ ↦ (hz_fib ξ₀).1) ?_
      have hyx_dom : Integrable (fun ξ₀ ↦ (1 / 3 : ℝ) * kxZOut η (tr k ξ₀) +
          (1 / 3 : ℝ) * fastMixRate P.hW_gm M ^ 2 * m * b *
            ((4 / totalStrong P) * (∫ e, (compObj P (TauCeti.finiteMean ℝ
                (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) ∂epochMeasure m b n p) +
              2 * ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2 +
              ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
                TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2)) (katyushaXMeasure k m b n p) :=
        (ihZ.const_mul _).add
          ((((hΔ_succ_base.const_mul _).add (hX_succ_base.const_mul _)).add hdisp_base).const_mul _)
      refine hyx_dom.mono' (aesm_trace _ _) (ae_of_all _ fun ξ₀ ↦ ?_)
      have hnn : 0 ≤ ∫ e, ‖kxZOut η (tr (k + 1) (Fin.snoc ξ₀ e))‖ ∂epochMeasure m b n p :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have heq_n : ∫ e, ‖kxZOut η (tr (k + 1) (Fin.snoc ξ₀ e))‖ ∂epochMeasure m b n p =
          ∫ e, kxZOut η (tr (k + 1) (Fin.snoc ξ₀ e)) ∂epochMeasure m b n p :=
        integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (kxZOut_nonneg _ _))
      have hy_disp_int : Integrable (fun e ↦ ‖TauCeti.finiteMean ℝ
          (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr -
            TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀))‖ ^ 2)
          (epochMeasure m b n p) := by
        simpa only [tr, katyushaXTrace_snoc] using
          (katyushaX_inner_step_integrable P hη hηL hα_pos τ M hb ht₀ hp_eq hp_bound hρ hJρ
            (tr k ξ₀) (hs_inv ξ₀) xStar).2.2.1
      have hy_F_int : Integrable (fun e ↦ compObj P (TauCeti.finiteMean ℝ
          (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) (epochMeasure m b n p) := by
        simpa only [tr, katyushaXTrace_snoc] using
          (katyushaX_inner_step_integrable P hη hηL hα_pos τ M hb ht₀ hp_eq hp_bound hρ hJρ
            (tr k ξ₀) (hs_inv ξ₀) xStar).1
      have hy_pt : ∀ e, ‖TauCeti.finiteMean ℝ (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr -
            TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀))‖ ^ 2 ≤
          (4 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) +
            2 * ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2 := fun e ↦ by
        have h2 := norm_add_two_sq
          (TauCeti.finiteMean ℝ (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr - xStar)
          (xStar - TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)))
        have hd := dist_sq_le_compObj_sub P hxStar
          (TauCeti.finiteMean ℝ (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr)
        rw [sub_add_sub_cancel, norm_sub_rev xStar] at h2
        linarith only [h2, hd,
          show 2 * (2 / totalStrong P * (compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar)) =
            (4 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) by ring]
      have hy_int := integral_mono hy_disp_int
        (integrable_add_fn (hy_F_int.const_mul (4 / totalStrong P)) (integrable_const _)) hy_pt
      rw [integral_add (hy_F_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul] at hy_int
      have hmb_nn : 0 ≤ (1 / 3 : ℝ) * fastMixRate P.hW_gm M ^ 2 * m * b := by positivity
      have hm := mul_le_mul_of_nonneg_left
        (add_le_add hy_int (le_refl
          (‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
            TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2))) hmb_nn
      rw [Real.norm_of_nonneg hnn, heq_n]
      dsimp only [Pi.add_apply]
      exact (hz_fib ξ₀).2.trans (add_le_add (le_refl _) hm)
    exact ⟨hΔ_succ, hQ_succ, hX_succ, hZ_succ⟩

/-- **Tikhonov-Regularized PMGT-KatyushaX Convergence (`appendix.tex:1414-1438`)**:
running PMGT-KatyushaX on `Pε = tikhonovSpec P hεf` for any `εf > 0`, `b > 0`, `t₀ ≥ 1`, and `K`
gives a logarithmic `FastMix` round count `M` such that for all `k ≤ K`, `F(ȳ^k) - F(x*)` is
`katyushaXMeasure k m b n p`-integrable and satisfies both the sharp `(εf / 2) ‖x*‖²` bound and
the repaired `appendix.tex:1435` bound `(εf / 2) max (‖x*‖²) 1 + 3 (1 + τ / 2)⁻ᵏ Δ₀ε`. -/
theorem tikhonov_katyushaX_convergence [CompleteSpace H] (P : GeneralConvexSpec H m n)
    {εf : ℝ} (hεf : 0 < εf) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) (K : ℕ) (x0 : H)
    {xStar : H} (hxStar : IsMinOn (generalCompObj P) univ xStar) :
    let Pε := tikhonovSpec P hεf
    let η := katyushaXStepSize Pε b t₀
    let τ := katyushaXMomentum Pε b t₀
    let α := katyushaXDualStep Pε b t₀
    let p := epochStopProb t₀ ht₀
    let rInv : ℝ := (1 + τ / 2)⁻¹
    ∃ xEps : H, IsMinOn (compObj Pε) univ xEps ∧
      ∃ M : ℕ,
        (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap Pε.hW_gm.isHermitian)) *
          Real.log (max 1 (14 * katyushaXMixingThreshold Pε η τ b K)) ∧
        ∀ k ≤ K,
          Integrable (fun ξ ↦ compObj Pε (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
                (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ x0 k ξ).yCurr) -
                compObj Pε xEps) (katyushaXMeasure k m b n p) ∧
          Integrable (fun ξ ↦ generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
                (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ x0 k ξ).yCurr) -
                generalCompObj P xStar) (katyushaXMeasure k m b n p) ∧
          ∫ ξ, (generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
                (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ x0 k ξ).yCurr) -
                generalCompObj P xStar) ∂katyushaXMeasure k m b n p ≤
              (εf / 2) * ‖xStar‖ ^ 2 + 3 * rInv ^ k * (compObj Pε x0 - compObj Pε xEps) ∧
          ∫ ξ, (generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
                (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ x0 k ξ).yCurr) -
                generalCompObj P xStar) ∂katyushaXMeasure k m b n p ≤
              (εf / 2) * max (‖xStar‖ ^ 2) 1 +
                3 * rInv ^ k * (compObj Pε x0 - compObj Pε xEps) := by
  intro Pε η τ α p rInv
  obtain ⟨xEps, hxEps, _⟩ := existsUnique_minimizer Pε
  obtain ⟨hη, hηL, hτ_pos, hτ_le, hα1, hα2, hp_bnd⟩ := katyushaX_params_valid Pε hb ht₀
  obtain ⟨M, hMT, hM_log⟩ := exists_fastMix_rounds Pε.hW_gm
    (katyushaXMixingThreshold Pε η τ b K)
  obtain ⟨hρ, hJρ, hρ_tau, hKρ⟩ := mixing_bounds_of_threshold Pε hη τ M b K hMT
  have hthm := theorem_strong_convex_of_params Pε hη hηL hτ_pos hτ_le M hb ht₀ hα1 hα2
    (coe_epochStopProb t₀ ht₀) hp_bnd hρ hJρ hρ_tau hKρ x0 xEps hxEps
  refine ⟨xEps, hxEps, M, hM_log, fun k hkK ↦ ?_⟩
  have hΔ := (hthm k hkK).2.1
  have hint1 := (katyushaXTrace_four_integrable Pε hη hηL hτ_pos hτ_le M hb ht₀ hα1 hα2
    (coe_epochStopProb t₀ ht₀) hp_bnd hρ hJρ hρ_tau x0 xEps hxEps k).1
  have := isProbabilityMeasure_katyushaXMeasure k m b P.hn p
  set tr := katyushaXTrace Pε η (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ x0
  have hnonneg : ∀ ξ : Fin k → EpochSample m b n,
      0 ≤ generalCompObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - generalCompObj P xStar :=
    fun ξ ↦ sub_nonneg.mpr (hxStar (mem_univ _))
  have hpt : ∀ ξ : Fin k → EpochSample m b n,
      generalCompObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - generalCompObj P xStar ≤
        (compObj Pε (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj Pε xEps) +
          (εf / 2) * ‖xStar‖ ^ 2 := fun ξ ↦
    (tikhonov_subopt_le P hεf hxStar hxEps x0 (TauCeti.finiteMean ℝ (tr k ξ).yCurr)).2.1
  have hupper_int : Integrable (fun ξ ↦
      (compObj Pε (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj Pε xEps) +
        (εf / 2) * ‖xStar‖ ^ 2) (katyushaXMeasure k m b n p) :=
    hint1.add (integrable_const _)
  have hInt_gen : Integrable (fun ξ ↦
      generalCompObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - generalCompObj P xStar)
      (katyushaXMeasure k m b n p) :=
    hupper_int.mono' (aesm_trace _ _) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (hnonneg ξ)]
      exact hpt ξ)
  have hmono := integral_mono hInt_gen hupper_int hpt
  rw [integral_add hint1 (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hmono
  have hbd1 : ∫ ξ, (generalCompObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) -
        generalCompObj P xStar) ∂katyushaXMeasure k m b n p ≤
      (εf / 2) * ‖xStar‖ ^ 2 + 3 * rInv ^ k * (compObj Pε x0 - compObj Pε xEps) := by
    linarith only [hmono, hΔ]
  have hmax : (εf / 2) * ‖xStar‖ ^ 2 ≤ (εf / 2) * max (‖xStar‖ ^ 2) 1 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  exact ⟨hint1, hInt_gen, hbd1, by linarith only [hbd1, hmax]⟩

end TikhonovConvergence

section GeneralConvexTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

/-- Non-circular repaired Tikhonov parameter `ε_f = min ε (ε / max 1 ‖x*‖²) = ε / max 1 ‖x*‖²`
computed from a fixed minimizer `x*` of `F` (`appendix.tex:1402`). -/
def generalConvexTikhonovParam (ε : ℝ) (xStar : H) : ℝ :=
  min ε (ε / max 1 (‖xStar‖ ^ 2))

omit [InnerProductSpace ℝ H] in
theorem generalConvexTikhonovParam_eq (ε : ℝ) (hε : 0 ≤ ε) (xStar : H) :
    generalConvexTikhonovParam ε xStar = ε / max 1 (‖xStar‖ ^ 2) := by
  refine min_eq_right ?_
  exact div_le_self hε (le_max_left 1 _)

omit [InnerProductSpace ℝ H] in
theorem generalConvexTikhonovParam_pos {ε : ℝ} (hε : 0 < ε) (xStar : H) :
    0 < generalConvexTikhonovParam ε xStar := by
  rw [generalConvexTikhonovParam_eq ε hε.le]
  exact div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

omit [InnerProductSpace ℝ H] in
theorem generalConvexTikhonovParam_le (ε : ℝ) (xStar : H) :
    generalConvexTikhonovParam ε xStar ≤ ε := min_le_left _ _

omit [InnerProductSpace ℝ H] in
theorem generalConvexTikhonovParam_mul_norm_sq_le {ε : ℝ} (hε : 0 ≤ ε) (xStar : H) :
    (generalConvexTikhonovParam ε xStar / 2) * ‖xStar‖ ^ 2 ≤ ε / 2 := by
  rw [generalConvexTikhonovParam_eq ε hε]
  have hm_pos : (0 : ℝ) < max 1 (‖xStar‖ ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc (ε / max 1 (‖xStar‖ ^ 2) / 2) * ‖xStar‖ ^ 2
      = (ε / 2) * (‖xStar‖ ^ 2 / max 1 (‖xStar‖ ^ 2)) := by ring
    _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hm_pos).mpr (le_max_right _ _)) (by positivity)
    _ = ε / 2 := mul_one _

private lemma pow_inv_one_add_half_le_exp' {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    ((1 + τ / 2)⁻¹) ^ K ≤ Real.exp (-((K : ℝ) * (1 + 2 / τ)⁻¹)) := by
  have h12 : (1 + τ / 2)⁻¹ = 1 - (1 + 2 / τ)⁻¹ := by
    field_simp [hτ.ne']; ring
  have hexp : (1 + τ / 2)⁻¹ ≤ Real.exp (-(1 + 2 / τ)⁻¹) := by
    rw [h12]; linarith [Real.add_one_le_exp (-(1 + 2 / τ)⁻¹)]
  calc ((1 + τ / 2)⁻¹) ^ K
      ≤ (Real.exp (-(1 + 2 / τ)⁻¹)) ^ K := pow_le_pow_left₀ (by positivity) hexp K
    _ = Real.exp (-((K : ℝ) * (1 + 2 / τ)⁻¹)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

private lemma gen_k_sqrt_n_le (P : ProblemSpec H m n) (Δ₀ ε : ℝ) {K : ℕ}
    (hK_bnd : (K : ℝ) ≤ 1 + (5 + 8 * Real.sqrt (P.L /
        ((Nat.ceil ((n : ℝ) / Nat.ceil (Real.sqrt n)) : ℝ) * totalStrong P)) +
        8 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt (totalStrong P) *
            ((Nat.ceil ((n : ℝ) / Nat.ceil (Real.sqrt n)) : ℝ) *
              (Nat.ceil (Real.sqrt n) : ℝ)) ^ (1 / 4 : ℝ))) *
          Real.log (max 1 (6 * Δ₀ / ε))) :
    (K : ℝ) ≤ 1 + (5 + 8 * Real.sqrt 2 *
        ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
          (Real.sqrt (totalStrong P) * (n : ℝ) ^ (1 / 4 : ℝ)))) *
        Real.log (max 1 (6 * Δ₀ / ε)) := by
  set b : ℕ := Nat.ceil (Real.sqrt n)
  set t₀ : ℕ := Nat.ceil ((n : ℝ) / b)
  set σ := totalStrong P
  have hσ_pos : 0 < σ := totalStrong_pos P
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast P.hn
  have hb : 0 < b := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have ht₀ : 1 ≤ t₀ := Nat.ceil_pos.mpr (div_pos hn_pos (Nat.cast_pos.mpr hb))
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hsqn_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn_ge1
  have hb_le_2sqn : (b : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg n); linarith only [h1, hsqn_ge1]
  have ht₀b_ge_n : (n : ℝ) ≤ (t₀ : ℝ) * (b : ℝ) := by
    rw [← div_le_iff₀ hb_pos]; exact Nat.le_ceil _
  have hL_term : Real.sqrt (P.L / ((t₀ : ℝ) * σ)) ≤
      Real.sqrt 2 * (P.L ^ (1 / 2 : ℝ) / (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) := by
    have h1 : (n : ℝ) ≤ (t₀ : ℝ) * (2 * Real.sqrt n) :=
      ht₀b_ge_n.trans (mul_le_mul_of_nonneg_left hb_le_2sqn ht₀_pos.le)
    have hsq : Real.sqrt n / 2 ≤ (t₀ : ℝ) := by
      have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_pos.mpr hn_pos).le
      have h3 : Real.sqrt n = (n : ℝ) / Real.sqrt n := (Real.div_sqrt).symm
      have h4 : (t₀ : ℝ) * (2 * Real.sqrt n) / Real.sqrt n = 2 * (t₀ : ℝ) := by
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
      linarith only [h2, h3, h4]
    have ht₀_b_div : P.L / ((t₀ : ℝ) * σ) ≤ 2 * P.L / (σ * Real.sqrt n) := by
      calc P.L / ((t₀ : ℝ) * σ)
          ≤ P.L / ((Real.sqrt n / 2) * σ) :=
            div_le_div_of_nonneg_left P.hL_pos.le (by positivity)
              (mul_le_mul_of_nonneg_right hsq hσ_pos.le)
        _ = 2 * P.L / (σ * Real.sqrt n) := by ring
    have heq : Real.sqrt (2 * P.L / (σ * Real.sqrt n)) =
        Real.sqrt 2 * (P.L ^ (1 / 2 : ℝ) / (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) := by
      have h2L : 0 ≤ 2 * P.L := mul_nonneg (by norm_num) P.hL_pos.le
      rw [Real.sqrt_div h2L, Real.sqrt_mul (by norm_num), Real.sqrt_mul hσ_pos.le,
        Real.sqrt_eq_rpow P.L, Real.sqrt_eq_rpow (Real.sqrt n), Real.sqrt_eq_rpow (n : ℝ),
        ← Real.rpow_mul hn_pos.le]
      norm_num; ring
    exact (Real.sqrt_le_sqrt ht₀_b_div).trans_eq heq
  have hℓ_term : (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
        (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) ≤
      (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) / (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ)) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (mul_nonneg P.hℓ₁_nonneg P.hℓ₂_pos.le) _)
      (by positivity) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn_pos.le ht₀b_ge_n (by norm_num)) (Real.sqrt_nonneg σ))
  have hlog_nn : 0 ≤ Real.log (max 1 (6 * Δ₀ / ε)) := Real.log_nonneg (le_max_left _ _)
  have h1 : 5 + 8 * Real.sqrt (P.L / ((t₀ : ℝ) * σ)) +
        8 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) ≤
      5 + 8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
        (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) := by
    have hL8 := mul_le_mul_of_nonneg_left hL_term (by norm_num : (0 : ℝ) ≤ 8)
    have hℓ8 := mul_le_mul_of_nonneg_left hℓ_term (by positivity : 0 ≤ 8 * Real.sqrt 2)
    linarith only [hL8, hℓ8,
      show 8 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) =
        8 * Real.sqrt 2 * ((P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ))) by ring,
      show 8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
          (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) =
        8 * (Real.sqrt 2 * (P.L ^ (1 / 2 : ℝ) / (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ)))) +
          8 * Real.sqrt 2 * ((P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
            (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) by ring]
  exact hK_bnd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 hlog_nn))

/-- **General Convex PMGT-KatyushaX Complexity Theorem (`appendix.tex:1400-1413`, repaired)**:
applying PMGT-KatyushaX with `b = ⌈√n⌉₊`, `t₀ = ⌈n / b⌉₊`, and Tikhonov regularization
`ε_f = min ε (ε / max 1 ‖x*‖²)` at target `ε / 2` yields `M, K : ℕ` (`1 ≤ K`) such that:
* `F(ȳ^K) - F(x*)` is `katyushaXMeasure K m b n p`-integrable and `𝔼[F(ȳ^K) - F(x*)] ≤ ε`,
* SFO calls `K * (n + t₀ * b) =`
  `O((n + √(max 1 ‖x*‖²) (L^{1/2} + (ℓ₁ ℓ₂)^{1/4}) / √ε * n^{3/4}) logTerm)`,
* outer communication rounds `K * t₀ =`
  `O((√n + √(max 1 ‖x*‖²) (L^{1/2} + (ℓ₁ ℓ₂)^{1/4}) / √ε * n^{1/4}) logTerm)`,
* inner `FastMix` rounds
  `M ≤ 1 + (2 / √(1 - λ₂(W))) log (max 1 (14 * katyushaXMixingThreshold ...))`,
where `logTerm := log (max 1 (6 * Δ₀ / ε + 3 * ‖x0‖²))`. -/
theorem theorem_general_convex [CompleteSpace H] (P : GeneralConvexSpec H m n) (x0 : H)
    {xStar : H} (hxStar : IsMinOn (generalCompObj P) univ xStar) {ε : ℝ} (hε : 0 < ε) :
    let Pε := tikhonovSpec P (generalConvexTikhonovParam_pos hε xStar)
    let b : ℕ := Nat.ceil (Real.sqrt n)
    let t₀ : ℕ := Nat.ceil ((n : ℝ) / b)
    have hb : 0 < b := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr P.hn))
    have ht₀ : 1 ≤ t₀ := Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr P.hn) (Nat.cast_pos.mpr hb))
    let η := katyushaXStepSize Pε b t₀
    let τ := katyushaXMomentum Pε b t₀
    let α := katyushaXDualStep Pε b t₀
    let p := epochStopProb t₀ ht₀
    let Δ₀ : ℝ := generalCompObj P x0 - generalCompObj P xStar
    let logTerm : ℝ := Real.log (max 1 (6 * Δ₀ / ε + 3 * ‖x0‖ ^ 2))
    ∃ xEps : H, IsMinOn (compObj Pε) univ xEps ∧
      ∃ M K : ℕ, 1 ≤ K ∧
        Integrable (fun ξ ↦ generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
              (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ x0 K ξ).yCurr) -
              generalCompObj P xStar) (katyushaXMeasure K m b n p) ∧
        ∫ ξ, (generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
              (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ x0 K ξ).yCurr) -
              generalCompObj P xStar) ∂katyushaXMeasure K m b n p ≤ ε ∧
        (K : ℝ) * ((n : ℝ) + (t₀ : ℝ) * (b : ℝ)) ≤
          4 * (n : ℝ) +
            4 * (5 * (n : ℝ) +
              8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
                ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
                (n : ℝ) ^ (3 / 4 : ℝ)) * logTerm ∧
        (K : ℝ) * (t₀ : ℝ) ≤
          2 * Real.sqrt n +
            2 * (5 * Real.sqrt n +
              8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
                ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
                (n : ℝ) ^ (1 / 4 : ℝ)) * logTerm ∧
        (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
            Real.log (max 1 (14 * katyushaXMixingThreshold Pε η τ b K)) := by
  intro Pε b t₀ hb ht₀ η τ α p Δ₀ logTerm
  set εf : ℝ := generalConvexTikhonovParam ε xStar
  have hεf_pos : 0 < εf := generalConvexTikhonovParam_pos hε xStar
  obtain ⟨_, _, hτ_pos, _, _, _, _⟩ := katyushaX_params_valid Pε hb ht₀
  obtain ⟨xEps, hxEps, _⟩ := existsUnique_minimizer Pε
  set Δ₀ε : ℝ := compObj Pε x0 - compObj Pε xEps
  have hΔ₀ε_nn : 0 ≤ Δ₀ε := sub_nonneg.mpr (hxEps (mem_univ x0))
  set R : ℝ := max 1 (6 * Δ₀ε / ε)
  have hR_ge : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith only [hR_ge]
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge
  set xK : ℝ := (1 + 2 / τ) * Real.log R
  have hxK_nn : 0 ≤ xK := mul_nonneg (by positivity) hlog_nn
  set K : ℕ := max 1 (Nat.ceil xK)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_ge_x : xK ≤ (K : ℝ) :=
    (Nat.le_ceil xK).trans (by exact_mod_cast le_max_right 1 (Nat.ceil xK))
  obtain ⟨xEps', hxEps', M, hM_log, hconv⟩ :=
    tikhonov_katyushaX_convergence P hεf_pos hb ht₀ K x0 hxStar
  obtain ⟨_, _, huniq⟩ := existsUnique_minimizer Pε
  have hxEps_eq : xEps' = xEps := (huniq xEps' hxEps').trans (huniq xEps hxEps).symm
  rw [hxEps_eq] at hconv
  obtain ⟨_, hInt_gen, hbd_sharp, _⟩ := hconv K le_rfl
  have hε_half : 3 * ((1 + τ / 2)⁻¹) ^ K * Δ₀ε ≤ ε / 2 := by
    have hlog_le : Real.log R ≤ (K : ℝ) * (1 + 2 / τ)⁻¹ := by
      have hm := mul_le_mul_of_nonneg_right hK_ge_x (by positivity : 0 ≤ (1 + 2 / τ)⁻¹)
      have h1τ : 1 + 2 / τ ≠ 0 := by positivity
      rwa [show xK * (1 + 2 / τ)⁻¹ = Real.log R by
        dsimp [xK]; field_simp [hτ_pos.ne', h1τ]] at hm
    have hexp : ((1 + τ / 2)⁻¹) ^ K ≤ R⁻¹ := by
      refine (pow_inv_one_add_half_le_exp' hτ_pos K).trans ?_
      rw [← Real.exp_log hR_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith only [hlog_le])
    have h6Δ : 6 * Δ₀ε ≤ ε * R :=
      ((div_le_iff₀ hε).mp (le_max_right _ _)).trans_eq (mul_comm R ε)
    calc 3 * ((1 + τ / 2)⁻¹) ^ K * Δ₀ε
        ≤ (3 * Δ₀ε) * R⁻¹ :=
          (mul_le_mul_of_nonneg_left hexp (mul_nonneg (by norm_num) hΔ₀ε_nn)).trans_eq' (by ring)
      _ ≤ (ε * R / 2) * R⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [h6Δ]) (by positivity)
      _ = ε / 2 := by field_simp [hR_pos.ne']
  have hεf_mul : (εf / 2) * ‖xStar‖ ^ 2 ≤ ε / 2 :=
    generalConvexTikhonovParam_mul_norm_sq_le hε.le xStar
  have hε_le : ∫ ξ, (generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
        (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ x0 K ξ).yCurr) -
        generalCompObj P xStar) ∂katyushaXMeasure K m b n p ≤ ε := by
    linarith only [hbd_sharp, hε_half, hεf_mul]
  have hK_ub : (K : ℝ) ≤ 1 + xK := by
    by_cases hc : Nat.ceil xK = 0
    · have hKeq : K = 1 := by simp [K, hc]
      rw [hKeq, Nat.cast_one]; linarith only [hxK_nn]
    · have hpos : 1 ≤ Nat.ceil xK := Nat.one_le_iff_ne_zero.mpr hc
      have hKeq : K = Nat.ceil xK := max_eq_right hpos
      rw [hKeq]; linarith only [Nat.ceil_lt_add_one hxK_nn]
  have hK_bnd : (K : ℝ) ≤ 1 + (5 + 8 * Real.sqrt (Pε.L / ((t₀ : ℝ) * totalStrong Pε)) +
      8 * Real.sqrt 2 * (Pε.ℓ₁ * Pε.ℓ₂) ^ (1 / 4 : ℝ) /
        (Real.sqrt (totalStrong Pε) * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ))) * Real.log R := by
    have hτ_inv := katyushaXMomentum_inv_le Pε hb ht₀
    have hcoeff : 1 + 2 / τ ≤ 5 + 8 * Real.sqrt (Pε.L / ((t₀ : ℝ) * totalStrong Pε)) +
        8 * Real.sqrt 2 * (Pε.ℓ₁ * Pε.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt (totalStrong Pε) * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) := by
      have hm2 := mul_le_mul_of_nonneg_left hτ_inv (by norm_num : (0 : ℝ) ≤ 2)
      rw [show (2 : ℝ) / τ = 2 * (katyushaXMomentum Pε b t₀)⁻¹ by dsimp [τ]; ring]
      linarith only [hm2,
        show 8 * Real.sqrt 2 * (Pε.ℓ₁ * Pε.ℓ₂) ^ (1 / 4 : ℝ) /
            (Real.sqrt (totalStrong Pε) * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) =
          2 * (4 * Real.sqrt 2 * (Pε.ℓ₁ * Pε.ℓ₂) ^ (1 / 4 : ℝ) /
            (Real.sqrt (totalStrong Pε) * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ))) by ring]
    exact hK_ub.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff hlog_nn))
  have hK_n := gen_k_sqrt_n_le Pε Δ₀ε ε hK_bnd
  have hΔ₀ε_le : Δ₀ε ≤ Δ₀ + (ε / 2) * ‖x0‖ ^ 2 := by
    have h3 := (tikhonov_subopt_le P hεf_pos hxStar hxEps x0 x0).2.2
    have h0 : (εf / 2) * ‖x0‖ ^ 2 ≤ (ε / 2) * ‖x0‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (generalConvexTikhonovParam_le ε xStar) (by norm_num))
        (sq_nonneg _)
    linarith only [h3, h0]
  have hR_le : R ≤ max 1 (6 * Δ₀ / ε + 3 * ‖x0‖ ^ 2) := by
    refine max_le_max_left 1 ?_
    have hm := div_le_div_of_nonneg_right hΔ₀ε_le hε.le
    calc 6 * Δ₀ε / ε
        = 6 * (Δ₀ε / ε) := by ring
      _ ≤ 6 * ((Δ₀ + (ε / 2) * ‖x0‖ ^ 2) / ε) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 6 * Δ₀ / ε + 3 * ‖x0‖ ^ 2 := by field_simp [hε.ne']; ring
  have hlog_le : Real.log R ≤ logTerm := Real.log_le_log hR_pos hR_le
  have hlogTerm_nn : 0 ≤ logTerm := hlog_nn.trans hlog_le
  have hinv_sqrt_σ : (Real.sqrt (totalStrong Pε))⁻¹ ≤
      Real.sqrt (max 1 (‖xStar‖ ^ 2)) / Real.sqrt ε := by
    have hεf_eq : εf = ε / max 1 (‖xStar‖ ^ 2) := generalConvexTikhonovParam_eq ε hε.le xStar
    have hle_σ : ε / max 1 (‖xStar‖ ^ 2) ≤ totalStrong Pε :=
      hεf_eq.symm.le.trans (le_totalStrong_tikhonovSpec P hεf_pos)
    have hrt := Real.sqrt_le_sqrt hle_σ
    rw [Real.sqrt_div hε.le] at hrt
    have hpos_rt : 0 < Real.sqrt ε / Real.sqrt (max 1 (‖xStar‖ ^ 2)) :=
      div_pos (Real.sqrt_pos.mpr hε)
        (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact (inv_anti₀ hpos_rt hrt).trans_eq (inv_div _ _)
  have hL_nn : 0 ≤ P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) :=
    add_nonneg (Real.rpow_nonneg P.hL_pos.le _)
      (Real.rpow_nonneg (mul_nonneg P.hℓ₁_nonneg P.hℓ₂_pos.le) _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
  have hn4_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hcoeff_nn : 0 ≤ 5 + 8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
      ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
        (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ))) := by
    have h1 : 0 ≤ Real.sqrt (max 1 (‖xStar‖ ^ 2)) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) hn4_pos.le
    have h3 : 0 ≤ 8 * Real.sqrt 2 := by positivity
    exact add_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg h3 h1) (div_nonneg hL_nn h2))
  have hK_eps : (K : ℝ) ≤ 1 + (5 + 8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
      ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
        (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ)))) * logTerm := by
    have hfrac : (P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
          (Real.sqrt (totalStrong Pε) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
        Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
          ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left hinv_sqrt_σ
        (div_nonneg hL_nn hn4_pos.le)
      refine (hm.trans_eq' ?_).trans_eq ?_
      · rw [← div_eq_mul_inv, div_div,
          mul_comm ((n : ℝ) ^ (1 / 4 : ℝ)) (Real.sqrt (totalStrong Pε))]
      · rw [div_mul_div_comm, mul_comm _ (Real.sqrt (max 1 (‖xStar‖ ^ 2))),
          mul_comm ((n : ℝ) ^ (1 / 4 : ℝ)) (Real.sqrt ε), mul_div_assoc']
    have hfac : 5 + 8 * Real.sqrt 2 *
          ((Pε.L ^ (1 / 2 : ℝ) + (Pε.ℓ₁ * Pε.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt (totalStrong Pε) * (n : ℝ) ^ (1 / 4 : ℝ))) ≤
        5 + 8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
          ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 8 * Real.sqrt 2)
      change 5 + 8 * Real.sqrt 2 *
          ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt (totalStrong Pε) * (n : ℝ) ^ (1 / 4 : ℝ))) ≤ _
      linarith only [hm, show 8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
          ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ))) =
        8 * Real.sqrt 2 * (Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
          ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ)))) by ring]
    exact hK_n.trans (add_le_add le_rfl (mul_le_mul hfac hlog_le hlog_nn hcoeff_nn))
  have hK_rhs_nn : 0 ≤ 1 + (5 + 8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
      ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
        (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ)))) * logTerm :=
    add_nonneg zero_le_one (mul_nonneg hcoeff_nn hlogTerm_nn)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast P.hn
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hsqn_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn_ge1
  have hsqn_le_b : Real.sqrt n ≤ (b : ℝ) := Nat.le_ceil _
  have hb_le_2sqn : (b : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg n); linarith only [h1, hsqn_ge1]
  have ht₀_le_2sqn : (t₀ : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 : (t₀ : ℝ) ≤ (n : ℝ) / (b : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) / (b : ℝ) ≤ Real.sqrt n :=
      (div_le_div_of_nonneg_left hn_pos.le (Real.sqrt_pos.mpr hn_pos) hsqn_le_b).trans_eq
        Real.div_sqrt
    linarith only [h1, h2, hsqn_ge1]
  have ht₀b_le_3n : (t₀ : ℝ) * (b : ℝ) ≤ 3 * (n : ℝ) := by
    have h1 : (t₀ : ℝ) ≤ (n : ℝ) / (b : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (t₀ : ℝ) * (b : ℝ) ≤ (n : ℝ) + (b : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h1 hb_pos.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hb_pos.ne'] at hm
    have hsqn_le_n : Real.sqrt n ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.sqrt_sq hn_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith only [hn_ge1])
    linarith only [h2, hb_le_2sqn, hsqn_le_n]
  refine ⟨xEps, hxEps, M, K, hK1, hInt_gen, hε_le, ?_, ?_, hM_log⟩
  · have hnrpow : (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]; norm_num
    have hSFO : (n : ℝ) + (t₀ : ℝ) * (b : ℝ) ≤ 4 * (n : ℝ) := by linarith only [ht₀b_le_3n]
    have hm1 := mul_le_mul hK_eps hSFO (by positivity) hK_rhs_nn
    refine hm1.trans_eq ?_
    have heq : (n : ℝ) * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
          (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ))) =
        ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
          (n : ℝ) ^ (3 / 4 : ℝ) := by
      calc (n : ℝ) * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ)))
          = ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
              ((n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
              (n : ℝ) ^ (3 / 4 : ℝ) := by rw [hnrpow]
    calc (1 + (5 + 8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
            ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ)))) * logTerm) * (4 * (n : ℝ))
        = 4 * (n : ℝ) + 4 * (5 * (n : ℝ) + 8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
            ((n : ℝ) * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ))))) * logTerm := by ring
      _ = 4 * (n : ℝ) + 4 * (5 * (n : ℝ) + 8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
            ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
              (n : ℝ) ^ (3 / 4 : ℝ)) * logTerm := by rw [heq]; ring
  · have hsqrpow : Real.sqrt n / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
      norm_num
    have hm2 := mul_le_mul hK_eps ht₀_le_2sqn ht₀_pos.le hK_rhs_nn
    refine hm2.trans_eq ?_
    have heq : Real.sqrt n * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
          (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ))) =
        ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
          (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc Real.sqrt n * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ)))
          = ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
              (Real.sqrt n / (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
              (n : ℝ) ^ (1 / 4 : ℝ) := by rw [hsqrpow]
    calc (1 + (5 + 8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
            ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ)))) * logTerm) * (2 * Real.sqrt n)
        = 2 * Real.sqrt n + 2 * (5 * Real.sqrt n +
            8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
              (Real.sqrt n * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
                (Real.sqrt ε * (n : ℝ) ^ (1 / 4 : ℝ))))) * logTerm := by ring
      _ = 2 * Real.sqrt n + 2 * (5 * Real.sqrt n +
            8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
              ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
              (n : ℝ) ^ (1 / 4 : ℝ)) * logTerm := by rw [heq]; ring

/-- Specialization of `theorem_general_convex` starting from `x0 = 0`, simplifying `logTerm`
to `Real.log (max 1 (6 * (generalCompObj P 0 - generalCompObj P xStar) / ε))`. -/
theorem theorem_general_convex_zero_init [CompleteSpace H] (P : GeneralConvexSpec H m n)
    {xStar : H} (hxStar : IsMinOn (generalCompObj P) univ xStar) {ε : ℝ} (hε : 0 < ε) :
    let Pε := tikhonovSpec P (generalConvexTikhonovParam_pos hε xStar)
    let b : ℕ := Nat.ceil (Real.sqrt n)
    let t₀ : ℕ := Nat.ceil ((n : ℝ) / b)
    have hb : 0 < b := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr P.hn))
    have ht₀ : 1 ≤ t₀ := Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr P.hn) (Nat.cast_pos.mpr hb))
    let η := katyushaXStepSize Pε b t₀
    let τ := katyushaXMomentum Pε b t₀
    let α := katyushaXDualStep Pε b t₀
    let p := epochStopProb t₀ ht₀
    let Δ₀ : ℝ := generalCompObj P 0 - generalCompObj P xStar
    let logTerm : ℝ := Real.log (max 1 (6 * Δ₀ / ε))
    ∃ xEps : H, IsMinOn (compObj Pε) univ xEps ∧
      ∃ M K : ℕ, 1 ≤ K ∧
        Integrable (fun ξ ↦ generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
              (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ 0 K ξ).yCurr) -
              generalCompObj P xStar) (katyushaXMeasure K m b n p) ∧
        ∫ ξ, (generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
              (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ 0 K ξ).yCurr) -
              generalCompObj P xStar) ∂katyushaXMeasure K m b n p ≤ ε ∧
        (K : ℝ) * ((n : ℝ) + (t₀ : ℝ) * (b : ℝ)) ≤
          4 * (n : ℝ) +
            4 * (5 * (n : ℝ) +
              8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
                ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
                (n : ℝ) ^ (3 / 4 : ℝ)) * logTerm ∧
        (K : ℝ) * (t₀ : ℝ) ≤
          2 * Real.sqrt n +
            2 * (5 * Real.sqrt n +
              8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
                ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
                (n : ℝ) ^ (1 / 4 : ℝ)) * logTerm ∧
        (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
            Real.log (max 1 (14 * katyushaXMixingThreshold Pε η τ b K)) := by
  have h0 := theorem_general_convex P 0 hxStar hε
  dsimp only at h0 ⊢
  rw [norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, add_zero] at h0
  exact h0

end GeneralConvexTheorem

end Papers.arxiv_2402_02356

end
