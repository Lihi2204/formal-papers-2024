module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lorraine, "Scalable Nested
   Optimization for Deep Learning", arXiv:2407.01526 (v1), https://arxiv.org/abs/2407.01526.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nested Bilevel Optimization, Hypergradient Decomposition, and Hypernetwork Surrogates

Formalizes Chapters 1 and 2 (and the shared bilevel and pure-response game foundations of Chapters
3 and 4) of Jonathan Lorraine, *Scalable Nested Optimization for Deep Learning*
(`arXiv:2407.01526v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2407.01526».bestResponseLoss`, `Papers.«arxiv-2407.01526».IsInnerBestResponse`,
  `Papers.«arxiv-2407.01526».IsUniqueInnerBestResponse`,
  `Papers.«arxiv-2407.01526».IsStackelbergSolution`,
  `Papers.«arxiv-2407.01526».isStackelbergSolution_of_zeroSum_isSaddlePointOn`,
  `Papers.«arxiv-2407.01526».isStackelbergSolution_of_zeroSum_isNashEquilibrium`.
- `Papers.«arxiv-2407.01526».hypergradientForm`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_bestResponseLoss`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_bestResponseLoss_of_coprod`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_bestResponseLoss_of_partials`,
  `Papers.«arxiv-2407.01526».IsPureResponseLoss`, `Papers.«arxiv-2407.01526».directOuterStep`.
- `Papers.«arxiv-2407.01526».hypernetTrainObj`, `Papers.«arxiv-2407.01526».hypernetValObj`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_hypernetTrainObj`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_hypernetValObj`,
  `Papers.«arxiv-2407.01526».hypernetGlobalParamStep`, `Papers.«arxiv-2407.01526».hypernetValStep`,
  `Papers.«arxiv-2407.01526».hypernetJointStep`, `Papers.«arxiv-2407.01526».affineHypernet`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_affineHypernet`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_hypernetValObj_eq_bestResponseLoss_of_firstOrderJet`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_affineHypernet_valObj`.
- `Papers.«arxiv-2407.01526».ridgeTrainLoss`, `Papers.«arxiv-2407.01526».ridgeValLoss`,
  `Papers.«arxiv-2407.01526».ridgeBestResponse`,
  `Papers.«arxiv-2407.01526».isUniqueInnerBestResponse_ridgeBestResponse`,
  `Papers.«arxiv-2407.01526».hasDerivAt_ridge_bestResponseLoss`,
  `Papers.«arxiv-2407.01526».ridge_bilevel_intended_domain_witness`.

## Source correspondence

Anchored to `arXiv:2407.01526v1`:
- `latex/1_introduction.tex` `\label{eq:main_bilevel_opt}` (lines 38–43, 57),
  `latex/hyperparamsWithHypernets/main.tex` `\label{hypernet_eq nested}` and
  `\label{hypernet_best response equation}` (lines 262–266, 282–285),
  `latex/hyperparamsWithIFT/main.tex` `\label{ift_eqn:main-equilibrium}` (lines 222–226), and
  `latex/complexMomentum/main.tex` `\label{cm_eq:stackelberg_equilibrium}` (lines 424–431):
  bilevel definitions and zero-sum saddle-point / Nash bridges.
- `latex/1_introduction.tex` `\label{intro_eq:gradient-decomp}` (lines 61–72) and
  `latex/hyperparamsWithIFT/main.tex` `\label{ift_eqn:gradient-decomp}` (lines 234–245) and
  Section 3.4.1 (lines 528–541): hypergradient decomposition and pure-response games.
- `latex/hyperparamsWithHypernets/main.tex` `\label{hypernet_sec.new_formulation}` (lines 319–348),
  `\label{hypernet_algGlobal}` (lines 463–479), `\label{hypernet_algLocal}` (lines 520–533),
  `\label{hypernet_joint optimization}` (lines 714–718), and `\label{hypernet_sec.experiments}`
  (lines 860–875): hypernetwork surrogates, chain rules, tangent-hyperplane exactness, and `exp(λ)`
  ridge regularization (excluding `%`-commented `hypernet_amoritizedExactness` at lines 559–582).
-/

@[expose] public section

namespace Papers.arxiv_2407_01526

open scoped InnerProductSpace RealInnerProductSpace Gradient

/-! ### 1. Bilevel / Stackelberg Optimization and Zero-Sum Saddle-Point Bridge -/

section BilevelDefs

variable {Λ W : Type*}

/-- Outer objective $\mathcal{L}_{\mathrm{V}}^*(\lambda) =
\mathcal{L}_{\mathrm{V}}(\lambda, w^*(\lambda))$ evaluated along $w^* : \Lambda \to W$. -/
def bestResponseLoss (L_out : Λ → W → ℝ) (wStar : Λ → W) (lam : Λ) : ℝ := L_out lam (wStar lam)

theorem bestResponseLoss_def (L_out : Λ → W → ℝ) (wStar : Λ → W) :
    bestResponseLoss L_out wStar = fun lam ↦ L_out lam (wStar lam) := rfl

@[simp, grind =] theorem bestResponseLoss_apply (L_out : Λ → W → ℝ) (wStar : Λ → W) (lam : Λ) :
    bestResponseLoss L_out wStar lam = L_out lam (wStar lam) := rfl

/-- Predicate stating that $w^*(\lambda)$ globally minimizes $w \mapsto L_{\mathrm{in}}(\lambda, w)$
for every $\lambda \in \Lambda$. -/
def IsInnerBestResponse (L_in : Λ → W → ℝ) (wStar : Λ → W) : Prop :=
  ∀ lam : Λ, IsMinOn (L_in lam) Set.univ (wStar lam)

theorem isInnerBestResponse_def (L_in : Λ → W → ℝ) (wStar : Λ → W) :
    IsInnerBestResponse L_in wStar = ∀ lam : Λ, IsMinOn (L_in lam) Set.univ (wStar lam) := rfl

@[simp, grind =] theorem isInnerBestResponse_iff {L_in : Λ → W → ℝ} {wStar : Λ → W} :
    IsInnerBestResponse L_in wStar ↔ ∀ lam : Λ, IsMinOn (L_in lam) Set.univ (wStar lam) := Iff.rfl

/-- Pointwise optimality bound extracted from `IsInnerBestResponse`. -/
theorem IsInnerBestResponse.le {L_in : Λ → W → ℝ} {wStar : Λ → W}
    (h : IsInnerBestResponse L_in wStar) (lam : Λ) (w : W) :
    L_in lam (wStar lam) ≤ L_in lam w := by
  have hm := h lam
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ,
    forall_true_left] at hm
  exact hm w

/-- Predicate stating that $w^*(\lambda)$ is the unique global minimizer of
$w \mapsto L_{\mathrm{in}}(\lambda, w)$ for every $\lambda \in \Lambda$. -/
def IsUniqueInnerBestResponse (L_in : Λ → W → ℝ) (wStar : Λ → W) : Prop :=
  ∀ lam : Λ, ∀ w : W, IsMinOn (L_in lam) Set.univ w ↔ w = wStar lam

theorem isUniqueInnerBestResponse_def (L_in : Λ → W → ℝ) (wStar : Λ → W) :
    IsUniqueInnerBestResponse L_in wStar =
      ∀ lam : Λ, ∀ w : W, IsMinOn (L_in lam) Set.univ w ↔ w = wStar lam := rfl

@[simp, grind =] theorem isUniqueInnerBestResponse_iff {L_in : Λ → W → ℝ} {wStar : Λ → W} :
    IsUniqueInnerBestResponse L_in wStar ↔
      ∀ lam : Λ, ∀ w : W, IsMinOn (L_in lam) Set.univ w ↔ w = wStar lam := Iff.rfl

/-- Every unique inner best-response map is an inner best-response map. -/
theorem IsUniqueInnerBestResponse.isInnerBestResponse {L_in : Λ → W → ℝ} {wStar : Λ → W}
    (h : IsUniqueInnerBestResponse L_in wStar) : IsInnerBestResponse L_in wStar :=
  fun lam ↦ (h lam (wStar lam)).mpr rfl

private lemma isUniqueInnerBestResponse_of_strict_gt {L_in : Λ → W → ℝ} {wStar : Λ → W}
    (hgt : ∀ (lam : Λ) (w : W), w ≠ wStar lam → L_in lam (wStar lam) < L_in lam w) :
    IsUniqueInnerBestResponse L_in wStar := by
  intro lam w
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left]
  refine ⟨fun hw ↦ by_contra fun hne ↦ (hgt lam w hne).not_ge (hw (wStar lam)), ?_⟩
  rintro rfl w'
  by_cases hne : w' = wStar lam
  · exact hne ▸ le_rfl
  · exact (hgt lam w' hne).le

/-- Bilevel Stackelberg equilibrium predicate: $w^*$ is an inner best-response for `L_in` and
`lamStar` globally minimizes `bestResponseLoss L_out wStar`. -/
def IsStackelbergSolution (L_out L_in : Λ → W → ℝ) (wStar : Λ → W) (lamStar : Λ) : Prop :=
  IsInnerBestResponse L_in wStar ∧ IsMinOn (bestResponseLoss L_out wStar) Set.univ lamStar

theorem isStackelbergSolution_def (L_out L_in : Λ → W → ℝ) (wStar : Λ → W) (lamStar : Λ) :
    IsStackelbergSolution L_out L_in wStar lamStar =
      (IsInnerBestResponse L_in wStar ∧
        IsMinOn (bestResponseLoss L_out wStar) Set.univ lamStar) := rfl

@[simp, grind =] theorem isStackelbergSolution_iff {L_out L_in : Λ → W → ℝ} {wStar : Λ → W}
    {lamStar : Λ} :
    IsStackelbergSolution L_out L_in wStar lamStar ↔
      IsInnerBestResponse L_in wStar ∧
        IsMinOn (bestResponseLoss L_out wStar) Set.univ lamStar := Iff.rfl

/-- In a zero-sum game with `L_in = -L_out`, any global saddle point `(lamStar, wStar lamStar)`
paired with an inner best-response map `wStar` yields a Stackelberg solution. -/
theorem isStackelbergSolution_of_zeroSum_isSaddlePointOn
    {L_out L_in : Λ → W → ℝ} {wStar : Λ → W} {lamStar : Λ}
    (hZeroSum : L_in = fun lam w ↦ -L_out lam w)
    (hSaddle : IsSaddlePointOn Set.univ Set.univ L_out lamStar (wStar lamStar))
    (hInner : IsInnerBestResponse L_in wStar) :
    IsStackelbergSolution L_out L_in wStar lamStar := by
  refine ⟨hInner, ?_⟩
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    bestResponseLoss_apply]
  intro lam
  have hle := hInner.le lam (wStar lamStar)
  rw [hZeroSum] at hle
  exact (hSaddle lam trivial (wStar lamStar) trivial).trans (neg_le_neg_iff.mp hle)

/-- At a zero-sum saddle point `(lamStar, wStar lamStar)` with inner best-response `wStar`, the
Stackelberg outer value equals `GameTheory.minimaxValue Set.univ Set.univ L_out`. -/
theorem bestResponseLoss_eq_minimaxValue_of_zeroSum_isSaddlePointOn
    {L_out : Λ → W → ℝ} {wStar : Λ → W} {lamStar : Λ}
    (hSaddle : IsSaddlePointOn Set.univ Set.univ L_out lamStar (wStar lamStar))
    (hInner : IsInnerBestResponse (fun lam w ↦ -L_out lam w) wStar) :
    bestResponseLoss L_out wStar lamStar =
      GameTheory.minimaxValue Set.univ Set.univ L_out := by
  have hbdd : ∀ lam ∈ (Set.univ : Set Λ), BddAbove ((fun w ↦ L_out lam w) '' Set.univ) :=
    fun lam _ ↦ ⟨L_out lam (wStar lam),
      by rintro _ ⟨w, -, rfl⟩; exact neg_le_neg_iff.mp (hInner.le lam w)⟩
  exact (GameTheory.minimaxValue_eq_of_isSaddlePointOn
    (Set.mem_univ lamStar) (Set.mem_univ (wStar lamStar)) hSaddle hbdd).symm

end BilevelDefs

section ZeroSumNashBridge

universe u

/-- Strategic-form Nash equilibrium bridge: if `(lamStar, wStar lamStar)` is a pure Nash
equilibrium of `GameTheory.zeroSumPayoff L_out` and `wStar` is an inner best-response for
`L_in = -L_out`, then `(wStar, lamStar)` is a Stackelberg equilibrium. -/
theorem isStackelbergSolution_of_zeroSum_isNashEquilibrium
    {Λ W : Type u} {L_out L_in : Λ → W → ℝ} {wStar : Λ → W} {lamStar : Λ}
    (hZeroSum : L_in = fun lam w ↦ -L_out lam w)
    (hNash : GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff L_out)
      (GameTheory.twoPlayerProfile lamStar (wStar lamStar)))
    (hInner : IsInnerBestResponse L_in wStar) :
    IsStackelbergSolution L_out L_in wStar lamStar :=
  isStackelbergSolution_of_zeroSum_isSaddlePointOn hZeroSum
    (GameTheory.isNashEquilibrium_zeroSumPayoff_iff.mp hNash) hInner

end ZeroSumNashBridge

/-! ### 2. Hypergradient Direct + Indirect Decomposition and Pure-Response Games -/

section HypergradientDecomp

variable {Λ W : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Continuous linear functional combining the direct outer derivative `dL_lam` and the indirect
response-mediated derivative `dL_w ∘ J_w`. -/
def hypergradientForm (dL_lam : StrongDual ℝ Λ) (dL_w : StrongDual ℝ W)
    (J_w : Λ →L[ℝ] W) : StrongDual ℝ Λ := dL_lam + dL_w.comp J_w

theorem hypergradientForm_def (dL_lam : StrongDual ℝ Λ) (dL_w : StrongDual ℝ W)
    (J_w : Λ →L[ℝ] W) : hypergradientForm dL_lam dL_w J_w = dL_lam + dL_w.comp J_w := rfl

@[simp, grind =] theorem hypergradientForm_apply (dL_lam : StrongDual ℝ Λ) (dL_w : StrongDual ℝ W)
    (J_w : Λ →L[ℝ] W) (v : Λ) :
    hypergradientForm dL_lam dL_w J_w v = dL_lam v + dL_w (J_w v) := rfl

@[simp, grind =] theorem hypergradientForm_zero_direct (dL_w : StrongDual ℝ W) (J_w : Λ →L[ℝ] W) :
    hypergradientForm (0 : StrongDual ℝ Λ) dL_w J_w = dL_w.comp J_w := zero_add _

/-- **Hypergradient direct + indirect decomposition**: if `Function.uncurry L_out` has joint
Fréchet derivative `dL` at `(lam, wStar lam)` and `wStar` has Fréchet derivative `J_w` at `lam`,
then `bestResponseLoss L_out wStar` has Fréchet derivative `hypergradientForm (dL ∘ inl) (dL ∘ inr)
J_w` at `lam`. -/
theorem hasFDerivAt_bestResponseLoss {L_out : Λ → W → ℝ} {wStar : Λ → W}
    {dL : StrongDual ℝ (Λ × W)} {J_w : Λ →L[ℝ] W} {lam : Λ}
    (hL : HasFDerivAt (Function.uncurry L_out) dL (lam, wStar lam))
    (hw : HasFDerivAt wStar J_w lam) :
    HasFDerivAt (bestResponseLoss L_out wStar)
      (hypergradientForm (dL.comp (ContinuousLinearMap.inl ℝ Λ W))
        (dL.comp (ContinuousLinearMap.inr ℝ Λ W)) J_w) lam := by
  have hcomp : HasFDerivAt ((Function.uncurry L_out) ∘ fun l ↦ (l, wStar l))
      (dL.comp ((ContinuousLinearMap.id ℝ Λ).prod J_w)) lam :=
    hL.comp lam ((hasFDerivAt_id (𝕜 := ℝ) lam).prodMk hw)
  refine hcomp.congr_fderiv ?_
  ext v
  have hsplit : (v, J_w v) = (v, (0 : W)) + ((0 : Λ), J_w v) := by ext <;> simp
  change dL (v, J_w v) = dL (v, 0) + dL (0, J_w v)
  rw [hsplit, map_add]

/-- Partial-derivative (`coprod`) form of `hasFDerivAt_bestResponseLoss`. -/
theorem hasFDerivAt_bestResponseLoss_of_coprod {L_out : Λ → W → ℝ} {wStar : Λ → W}
    {dL_lam : StrongDual ℝ Λ} {dL_w : StrongDual ℝ W} {J_w : Λ →L[ℝ] W} {lam : Λ}
    (hL : HasFDerivAt (Function.uncurry L_out) (dL_lam.coprod dL_w) (lam, wStar lam))
    (hw : HasFDerivAt wStar J_w lam) :
    HasFDerivAt (bestResponseLoss L_out wStar) (hypergradientForm dL_lam dL_w J_w) lam :=
  (hasFDerivAt_bestResponseLoss hL hw).congr_fderiv (by ext v; simp)

/-- Joint Fréchet derivative assembly from partial derivatives under joint differentiability. -/
theorem hasFDerivAt_uncurry_of_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Λ → W → E} {J_lam : Λ →L[ℝ] E} {J_w : W →L[ℝ] E} {lam : Λ} {w : W}
    (hDiff : DifferentiableAt ℝ (Function.uncurry f) (lam, w))
    (h_lam : HasFDerivAt (fun l ↦ f l w) J_lam lam)
    (h_w : HasFDerivAt (f lam) J_w w) :
    HasFDerivAt (Function.uncurry f) (J_lam.coprod J_w) (lam, w) := by
  have hd := hDiff.hasFDerivAt
  have hpair1 : HasFDerivAt (fun l : Λ ↦ (l, w)) (ContinuousLinearMap.inl ℝ Λ W) lam :=
    ((hasFDerivAt_id (𝕜 := ℝ) lam).prodMk (hasFDerivAt_const (𝕜 := ℝ) w lam)).congr_fderiv
      (by ext u <;> simp)
  have hpair2 : HasFDerivAt (fun u : W ↦ (lam, u)) (ContinuousLinearMap.inr ℝ Λ W) w :=
    ((hasFDerivAt_const (𝕜 := ℝ) lam w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)).congr_fderiv
      (by ext v <;> simp)
  have hc1 := HasFDerivAt.comp lam hd hpair1
  have hc2 := HasFDerivAt.comp w hd hpair2
  have heq1 := h_lam.unique hc1
  have heq2 := h_w.unique hc2
  exact hd.congr_fderiv (by ext x <;> simp [heq1, heq2])

/-- Hypergradient decomposition from joint differentiability of `Function.uncurry L_out` and
partial Fréchet derivatives `dL_lam` and `dL_w`. -/
theorem hasFDerivAt_bestResponseLoss_of_partials {L_out : Λ → W → ℝ} {wStar : Λ → W}
    {dL_lam : StrongDual ℝ Λ} {dL_w : StrongDual ℝ W} {J_w : Λ →L[ℝ] W} {lam : Λ}
    (hDiff : DifferentiableAt ℝ (Function.uncurry L_out) (lam, wStar lam))
    (hL_lam : HasFDerivAt (fun l ↦ L_out l (wStar lam)) dL_lam lam)
    (hL_w : HasFDerivAt (L_out lam) dL_w (wStar lam))
    (hw : HasFDerivAt wStar J_w lam) :
    HasFDerivAt (bestResponseLoss L_out wStar) (hypergradientForm dL_lam dL_w J_w) lam :=
  hasFDerivAt_bestResponseLoss_of_coprod
    (hasFDerivAt_uncurry_of_partials hDiff hL_lam hL_w) hw

end HypergradientDecomp

section PureResponse

/-- A bilevel outer objective `L_out` is *pure-response* if `L_out lam₁ w = L_out lam₂ w` for all
`lam₁, lam₂, w` (hyperparameters enter only through the inner objective). -/
def IsPureResponseLoss {Λ W : Type*} (L_out : Λ → W → ℝ) : Prop :=
  ∀ lam₁ lam₂ : Λ, ∀ w : W, L_out lam₁ w = L_out lam₂ w

theorem isPureResponseLoss_def {Λ W : Type*} (L_out : Λ → W → ℝ) :
    IsPureResponseLoss L_out = ∀ lam₁ lam₂ : Λ, ∀ w : W, L_out lam₁ w = L_out lam₂ w := rfl

@[simp, grind =] theorem isPureResponseLoss_iff {Λ W : Type*} {L_out : Λ → W → ℝ} :
    IsPureResponseLoss L_out ↔ ∀ lam₁ lam₂ : Λ, ∀ w : W, L_out lam₁ w = L_out lam₂ w := Iff.rfl

/-- Any outer loss factoring solely through inner parameters `V : W → ℝ` is pure-response. -/
theorem isPureResponseLoss_const_outer {Λ W : Type*} (V : W → ℝ) :
    IsPureResponseLoss (fun (_ : Λ) w ↦ V w) := fun _ _ _ ↦ rfl

/-- For any pure-response outer loss `L_out`, the direct partial Fréchet derivative with respect to
`lam` vanishes identically at every `(lam, w)`. -/
theorem IsPureResponseLoss.hasFDerivAt_direct_zero
    {Λ W : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {L_out : Λ → W → ℝ} (hPure : IsPureResponseLoss L_out) (lam : Λ) (w : W) :
    HasFDerivAt (fun l ↦ L_out l w) (0 : StrongDual ℝ Λ) lam := by
  have heq : (fun l ↦ L_out l w) = fun _ ↦ L_out lam w := funext fun l ↦ hPure l lam w
  rw [heq]
  exact hasFDerivAt_const (𝕜 := ℝ) (L_out lam w) lam

/-- For a pure-response outer loss `L_out` depending smoothly on `w`, the hypergradient reduces
purely to the indirect term `dL_w ∘ J_w`. -/
theorem IsPureResponseLoss.hasFDerivAt_bestResponseLoss
    {Λ W : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L_out : Λ → W → ℝ} {wStar : Λ → W} {dL_w : StrongDual ℝ W} {J_w : Λ →L[ℝ] W} {lam : Λ}
    (hPure : IsPureResponseLoss L_out)
    (hL_w : HasFDerivAt (L_out lam) dL_w (wStar lam))
    (hw : HasFDerivAt wStar J_w lam) :
    HasFDerivAt (bestResponseLoss L_out wStar) (dL_w.comp J_w) lam := by
  have heq : bestResponseLoss L_out wStar = (L_out lam) ∘ wStar :=
    funext fun l ↦ hPure l lam (wStar l)
  rw [heq]
  exact hL_w.comp lam hw

/-- Direct-gradient-only outer parameter update $\lambda \mapsto \lambda - \beta \nabla_\lambda
L_{\mathrm{out}}(\lambda, w)$ neglecting the indirect response Jacobian. -/
noncomputable def directOuterStep {Λ W : Type*}
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    (L_out : Λ → W → ℝ) (β : ℝ) (lam : Λ) (w : W) : Λ :=
  lam - β • ∇ (fun l ↦ L_out l w) lam

theorem directOuterStep_def {Λ W : Type*}
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    (L_out : Λ → W → ℝ) (β : ℝ) (lam : Λ) (w : W) :
    directOuterStep L_out β lam w = lam - β • ∇ (fun l ↦ L_out l w) lam := rfl

/-- In any pure-response game, direct-gradient-only outer updates leave $\lambda$ unchanged. -/
theorem IsPureResponseLoss.directOuterStep_eq_self {Λ W : Type*}
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    {L_out : Λ → W → ℝ} (hPure : IsPureResponseLoss L_out) (β : ℝ) (lam : Λ) (w : W) :
    directOuterStep L_out β lam w = lam := by
  simp [directOuterStep_def, gradient, (hPure.hasFDerivAt_direct_zero lam w).fderiv]

end PureResponse

/-! ### 3. Hypernetwork Surrogate Best-Response and Hyper-Training -/

section HypernetObjectives

variable {Λ W Φ : Type*}

/-- Surrogate hypernetwork training objective
$\phi \mapsto L_{\mathrm{in}}(\lambda, w_\phi(\lambda))$. -/
def hypernetTrainObj (L_in : Λ → W → ℝ) (wNet : Φ → Λ → W) (lam : Λ) (phi : Φ) : ℝ :=
  L_in lam (wNet phi lam)

theorem hypernetTrainObj_def (L_in : Λ → W → ℝ) (wNet : Φ → Λ → W) (lam : Λ) :
    hypernetTrainObj L_in wNet lam = fun phi ↦ L_in lam (wNet phi lam) := rfl

@[simp, grind =] theorem hypernetTrainObj_apply (L_in : Λ → W → ℝ) (wNet : Φ → Λ → W)
    (lam : Λ) (phi : Φ) :
    hypernetTrainObj L_in wNet lam phi = L_in lam (wNet phi lam) := rfl

/-- Surrogate hypernetwork validation objective
$\lambda \mapsto L_{\mathrm{out}}(\lambda, w_\phi(\lambda))$. -/
def hypernetValObj (L_out : Λ → W → ℝ) (wNet : Φ → Λ → W) (phi : Φ) (lam : Λ) : ℝ :=
  L_out lam (wNet phi lam)

theorem hypernetValObj_def (L_out : Λ → W → ℝ) (wNet : Φ → Λ → W) (phi : Φ) :
    hypernetValObj L_out wNet phi = fun lam ↦ L_out lam (wNet phi lam) := rfl

@[simp, grind =] theorem hypernetValObj_apply (L_out : Λ → W → ℝ) (wNet : Φ → Λ → W)
    (phi : Φ) (lam : Λ) :
    hypernetValObj L_out wNet phi lam = L_out lam (wNet phi lam) := rfl

/-- Chain-rule Fréchet derivative of `hypernetTrainObj` with respect to hypernetwork weights
$\phi$. -/
theorem hasFDerivAt_hypernetTrainObj
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {L_in : Λ → W → ℝ} {wNet : Φ → Λ → W}
    {dL_w : StrongDual ℝ W} {J_phi : Φ →L[ℝ] W} {lam : Λ} {phi : Φ}
    (hL : HasFDerivAt (L_in lam) dL_w (wNet phi lam))
    (hw : HasFDerivAt (fun p ↦ wNet p lam) J_phi phi) :
    HasFDerivAt (hypernetTrainObj L_in wNet lam) (dL_w.comp J_phi) phi :=
  hL.comp phi hw

end HypernetObjectives

section HypernetValAndJet

variable {Λ W Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Chain-rule Fréchet derivative of `hypernetValObj` with respect to hyperparameters $\lambda$. -/
theorem hasFDerivAt_hypernetValObj {L_out : Λ → W → ℝ} {wNet : Φ → Λ → W}
    {dL_lam : StrongDual ℝ Λ} {dL_w : StrongDual ℝ W} {J_lam : Λ →L[ℝ] W} {phi : Φ} {lam : Λ}
    (hL : HasFDerivAt (Function.uncurry L_out) (dL_lam.coprod dL_w) (lam, wNet phi lam))
    (hw : HasFDerivAt (wNet phi) J_lam lam) :
    HasFDerivAt (hypernetValObj L_out wNet phi) (hypergradientForm dL_lam dL_w J_lam) lam :=
  hasFDerivAt_bestResponseLoss_of_coprod hL hw

/-- Affine (tangent-hyperplane) hypernetwork $w(\lambda) = w_0 + A(\lambda - \lambda_0)$. -/
def affineHypernet (lam₀ : Λ) (w₀ : W) (A : Λ →L[ℝ] W) (lam : Λ) : W := w₀ + A (lam - lam₀)

theorem affineHypernet_def (lam₀ : Λ) (w₀ : W) (A : Λ →L[ℝ] W) :
    affineHypernet lam₀ w₀ A = fun lam ↦ w₀ + A (lam - lam₀) := rfl

@[simp, grind =] theorem affineHypernet_apply (lam₀ : Λ) (w₀ : W) (A : Λ →L[ℝ] W) (lam : Λ) :
    affineHypernet lam₀ w₀ A lam = w₀ + A (lam - lam₀) := rfl

/-- Evaluating `affineHypernet lam₀ w₀ A` at `lam₀` returns `w₀`. -/
@[grind =] theorem affineHypernet_self (lam₀ : Λ) (w₀ : W) (A : Λ →L[ℝ] W) :
    affineHypernet lam₀ w₀ A lam₀ = w₀ := by simp

/-- Every `affineHypernet lam₀ w₀ A` has constant Fréchet derivative `A` everywhere. -/
theorem hasFDerivAt_affineHypernet (lam₀ : Λ) (w₀ : W) (A : Λ →L[ℝ] W) (lam : Λ) :
    HasFDerivAt (affineHypernet lam₀ w₀ A) A lam := by
  have hsub : HasFDerivAt (fun l : Λ ↦ l - lam₀) (ContinuousLinearMap.id ℝ Λ) lam :=
    ((hasFDerivAt_id (𝕜 := ℝ) lam).sub
      (hasFDerivAt_const (𝕜 := ℝ) lam₀ lam)).congr_fderiv (sub_zero _)
  have hA : HasFDerivAt (fun l : Λ ↦ A (l - lam₀)) A lam :=
    (A.hasFDerivAt.comp lam hsub).congr_fderiv (ContinuousLinearMap.comp_id A)
  exact ((hasFDerivAt_const (𝕜 := ℝ) w₀ lam).add hA).congr_fderiv (zero_add A)

/-- **First-order jet exactness of surrogate hypergradients**: whenever `wNet phi` matches both the
value `wNet phi lam₀ = wStar lam₀` and the Fréchet Jacobian `J_w` of `wStar` at `lam₀`, the
surrogate validation objective and `bestResponseLoss L_out wStar` share the exact same
hypergradient at `lam₀`. -/
theorem hasFDerivAt_hypernetValObj_eq_bestResponseLoss_of_firstOrderJet
    {L_out : Λ → W → ℝ} {wStar : Λ → W} {wNet : Φ → Λ → W}
    {dL : StrongDual ℝ (Λ × W)} {J_w : Λ →L[ℝ] W} {phi : Φ} {lam₀ : Λ}
    (hL : HasFDerivAt (Function.uncurry L_out) dL (lam₀, wStar lam₀))
    (hwStar : HasFDerivAt wStar J_w lam₀)
    (hVal : wNet phi lam₀ = wStar lam₀)
    (hwNet : HasFDerivAt (wNet phi) J_w lam₀) :
    HasFDerivAt (hypernetValObj L_out wNet phi)
        (hypergradientForm (dL.comp (ContinuousLinearMap.inl ℝ Λ W))
          (dL.comp (ContinuousLinearMap.inr ℝ Λ W)) J_w) lam₀ ∧
      HasFDerivAt (bestResponseLoss L_out wStar)
        (hypergradientForm (dL.comp (ContinuousLinearMap.inl ℝ Λ W))
          (dL.comp (ContinuousLinearMap.inr ℝ Λ W)) J_w) lam₀ ∧
      fderiv ℝ (hypernetValObj L_out wNet phi) lam₀ =
        fderiv ℝ (bestResponseLoss L_out wStar) lam₀ := by
  have h1 : HasFDerivAt (hypernetValObj L_out wNet phi)
      (hypergradientForm (dL.comp (ContinuousLinearMap.inl ℝ Λ W))
        (dL.comp (ContinuousLinearMap.inr ℝ Λ W)) J_w) lam₀ :=
    hasFDerivAt_bestResponseLoss (hVal.symm ▸ hL) hwNet
  have h2 := hasFDerivAt_bestResponseLoss hL hwStar
  exact ⟨h1, h2, h1.fderiv.trans h2.fderiv.symm⟩

/-- **Tangent-hyperplane linear hypernetwork exactness**: fitting `affineHypernet lam₀ (wStar lam₀)
J_w` tangent to `wStar` at `lam₀` yields the exact Stackelberg hypergradient at `lam₀`. -/
theorem hasFDerivAt_affineHypernet_valObj
    {L_out : Λ → W → ℝ} {wStar : Λ → W}
    {dL : StrongDual ℝ (Λ × W)} {J_w : Λ →L[ℝ] W} {lam₀ : Λ}
    (hL : HasFDerivAt (Function.uncurry L_out) dL (lam₀, wStar lam₀))
    (hwStar : HasFDerivAt wStar J_w lam₀) :
    HasFDerivAt (bestResponseLoss L_out (affineHypernet lam₀ (wStar lam₀) J_w))
        (hypergradientForm (dL.comp (ContinuousLinearMap.inl ℝ Λ W))
          (dL.comp (ContinuousLinearMap.inr ℝ Λ W)) J_w) lam₀ ∧
      fderiv ℝ (bestResponseLoss L_out (affineHypernet lam₀ (wStar lam₀) J_w)) lam₀ =
        fderiv ℝ (bestResponseLoss L_out wStar) lam₀ := by
  have hjet := hasFDerivAt_hypernetValObj_eq_bestResponseLoss_of_firstOrderJet
    (wNet := fun (_ : Unit) ↦ affineHypernet lam₀ (wStar lam₀) J_w) (phi := ())
    hL hwStar (affineHypernet_self lam₀ (wStar lam₀) J_w)
    (hasFDerivAt_affineHypernet lam₀ (wStar lam₀) J_w lam₀)
  exact ⟨hjet.1, hjet.2.2⟩

end HypernetValAndJet

section HypernetStepOperators

/-- Single hypernetwork parameter gradient step $\phi \mapsto \phi - \alpha \nabla_\phi
L_{\mathrm{in}}(\lambda, w_\phi(\lambda))$. -/
noncomputable def hypernetGlobalParamStep {Λ W Φ : Type*}
    [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    (L_in : Λ → W → ℝ) (wNet : Φ → Λ → W) (α : ℝ) (lam : Λ) (phi : Φ) : Φ :=
  phi - α • ∇ (hypernetTrainObj L_in wNet lam) phi

theorem hypernetGlobalParamStep_def {Λ W Φ : Type*}
    [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    (L_in : Λ → W → ℝ) (wNet : Φ → Λ → W) (α : ℝ) (lam : Λ) (phi : Φ) :
    hypernetGlobalParamStep L_in wNet α lam phi =
      phi - α • ∇ (hypernetTrainObj L_in wNet lam) phi := rfl

/-- Single outer hyperparameter gradient step through a surrogate hypernetwork:
$\hat{\lambda} \mapsto \hat{\lambda} - \beta \nabla_{\hat{\lambda}}
L_{\mathrm{out}}(\hat{\lambda}, w_\phi(\hat{\lambda}))$. -/
noncomputable def hypernetValStep {Λ W Φ : Type*}
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    (L_out : Λ → W → ℝ) (wNet : Φ → Λ → W) (β : ℝ) (phi : Φ) (lamHat : Λ) : Λ :=
  lamHat - β • ∇ (hypernetValObj L_out wNet phi) lamHat

theorem hypernetValStep_def {Λ W Φ : Type*}
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    (L_out : Λ → W → ℝ) (wNet : Φ → Λ → W) (β : ℝ) (phi : Φ) (lamHat : Λ) :
    hypernetValStep L_out wNet β phi lamHat =
      lamHat - β • ∇ (hypernetValObj L_out wNet phi) lamHat := rfl

/-- Whenever `wNet phi` matches the value and first-order jet of `wStar` at `lam₀`,
`hypernetValStep` coincides with the exact outer Stackelberg gradient step. -/
theorem hypernetValStep_eq_exact_of_firstOrderJet {Λ W Φ : Type*}
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L_out : Λ → W → ℝ} {wStar : Λ → W} {wNet : Φ → Λ → W}
    {dL : StrongDual ℝ (Λ × W)} {J_w : Λ →L[ℝ] W} {phi : Φ} {lam₀ : Λ} (β : ℝ)
    (hL : HasFDerivAt (Function.uncurry L_out) dL (lam₀, wStar lam₀))
    (hwStar : HasFDerivAt wStar J_w lam₀)
    (hVal : wNet phi lam₀ = wStar lam₀)
    (hwNet : HasFDerivAt (wNet phi) J_w lam₀) :
    hypernetValStep L_out wNet β phi lam₀ =
      lam₀ - β • ∇ (bestResponseLoss L_out wStar) lam₀ := by
  have hjet :=
    hasFDerivAt_hypernetValObj_eq_bestResponseLoss_of_firstOrderJet hL hwStar hVal hwNet
  simp [hypernetValStep_def, gradient, hjet.2.2]

section JointStep

variable {Λ W Φ : Type*}
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]

/-- Single fused joint hyper-training iteration updating $\phi$ at sampled $\lambda$ and then
updating $\hat{\lambda}$ using the updated hypernetwork parameters. -/
noncomputable def hypernetJointStep (L_in L_out : Λ → W → ℝ) (wNet : Φ → Λ → W)
    (α β : ℝ) (lamSample : Λ) (state : Φ × Λ) : Φ × Λ :=
  let phi' := hypernetGlobalParamStep L_in wNet α lamSample state.1
  (phi', hypernetValStep L_out wNet β phi' state.2)

theorem hypernetJointStep_def (L_in L_out : Λ → W → ℝ) (wNet : Φ → Λ → W)
    (α β : ℝ) (lamSample : Λ) (state : Φ × Λ) :
    hypernetJointStep L_in L_out wNet α β lamSample state =
      (hypernetGlobalParamStep L_in wNet α lamSample state.1,
        hypernetValStep L_out wNet β
          (hypernetGlobalParamStep L_in wNet α lamSample state.1) state.2) := rfl

@[simp, grind =] theorem hypernetJointStep_fst (L_in L_out : Λ → W → ℝ) (wNet : Φ → Λ → W)
    (α β : ℝ) (lamSample : Λ) (state : Φ × Λ) :
    (hypernetJointStep L_in L_out wNet α β lamSample state).1 =
      hypernetGlobalParamStep L_in wNet α lamSample state.1 := rfl

@[simp, grind =] theorem hypernetJointStep_snd (L_in L_out : Λ → W → ℝ) (wNet : Φ → Λ → W)
    (α β : ℝ) (lamSample : Λ) (state : Φ × Λ) :
    (hypernetJointStep L_in L_out wNet α β lamSample state).2 =
      hypernetValStep L_out wNet β
        (hypernetGlobalParamStep L_in wNet α lamSample state.1) state.2 := rfl

end JointStep

end HypernetStepOperators

/-! ### 4. Concrete Intended-Domain Bilevel Ridge-Regression Witness -/

section RidgeRegressionWitness

variable {d : ℕ}

/-- Regularized quadratic training objective
$\mathcal{L}_{\mathrm{T}}(\lambda, w) = \frac{1}{2}\|w - w_{\mathrm{tr}}\|^2 +
\frac{\exp(\lambda)}{2}\|w\|^2$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ridgeTrainLoss (target_tr : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖w - target_tr‖ ^ 2 + (Real.exp lam / 2) * ‖w‖ ^ 2

theorem ridgeTrainLoss_def (target_tr : EuclideanSpace ℝ (Fin d)) :
    ridgeTrainLoss target_tr =
      fun lam w ↦ (1 / 2 : ℝ) * ‖w - target_tr‖ ^ 2 + (Real.exp lam / 2) * ‖w‖ ^ 2 := rfl

@[simp, grind =] theorem ridgeTrainLoss_apply (target_tr : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ridgeTrainLoss target_tr lam w =
      (1 / 2 : ℝ) * ‖w - target_tr‖ ^ 2 + (Real.exp lam / 2) * ‖w‖ ^ 2 := rfl

/-- Unregularized quadratic validation objective
$\mathcal{L}_{\mathrm{V}}(\lambda, w) = \frac{1}{2}\|w - w_{\mathrm{val}}\|^2$. -/
noncomputable def ridgeValLoss (target_val : EuclideanSpace ℝ (Fin d))
    (_lam : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / 2 : ℝ) * ‖w - target_val‖ ^ 2

theorem ridgeValLoss_def (target_val : EuclideanSpace ℝ (Fin d)) :
    ridgeValLoss target_val = fun _ w ↦ (1 / 2 : ℝ) * ‖w - target_val‖ ^ 2 := rfl

@[simp, grind =] theorem ridgeValLoss_apply (target_val : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ridgeValLoss target_val lam w = (1 / 2 : ℝ) * ‖w - target_val‖ ^ 2 := rfl

/-- Closed-form inner best-response $w^*(\lambda) = (1 + \exp\lambda)^{-1} w_{\mathrm{tr}}$ for
`ridgeTrainLoss`. -/
noncomputable def ridgeBestResponse (target_tr : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) : EuclideanSpace ℝ (Fin d) := (1 + Real.exp lam)⁻¹ • target_tr

theorem ridgeBestResponse_def (target_tr : EuclideanSpace ℝ (Fin d)) :
    ridgeBestResponse target_tr = fun lam ↦ (1 + Real.exp lam)⁻¹ • target_tr := rfl

@[simp, grind =] theorem ridgeBestResponse_apply (target_tr : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    ridgeBestResponse target_tr lam = (1 + Real.exp lam)⁻¹ • target_tr := rfl

/-- `ridgeValLoss` is a pure-response outer objective. -/
theorem isPureResponseLoss_ridgeValLoss (target_val : EuclideanSpace ℝ (Fin d)) :
    IsPureResponseLoss (ridgeValLoss target_val) := isPureResponseLoss_const_outer _

private lemma ridgeTrainLoss_eq_min_add_sq (target_tr : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ridgeTrainLoss target_tr lam w =
      ridgeTrainLoss target_tr lam (ridgeBestResponse target_tr lam) +
        ((1 + Real.exp lam) / 2) * ‖w - ridgeBestResponse target_tr lam‖ ^ 2 := by
  let w₀ := ridgeBestResponse target_tr lam
  let δ := w - w₀
  have hpos : (0 : ℝ) < 1 + Real.exp lam := by linarith [Real.exp_pos lam]
  have hw : w = w₀ + δ := (add_sub_cancel w₀ w).symm
  have hwsub : w - target_tr = (w₀ - target_tr) + δ := by dsimp [δ]; abel
  have hstat : (w₀ - target_tr) + Real.exp lam • w₀ = 0 := by
    have hsum : w₀ + Real.exp lam • w₀ = target_tr := by
      calc w₀ + Real.exp lam • w₀
          = (1 : ℝ) • w₀ + Real.exp lam • w₀ := by rw [one_smul]
        _ = (1 + Real.exp lam) • ((1 + Real.exp lam)⁻¹ • target_tr) := by rw [← add_smul]; rfl
        _ = target_tr := smul_inv_smul₀ hpos.ne' target_tr
    rw [sub_add_eq_add_sub, hsum, sub_self]
  have h1 : ‖w - target_tr‖ ^ 2 = ‖w₀ - target_tr‖ ^ 2 + 2 * ⟪w₀ - target_tr, δ⟫ + ‖δ‖ ^ 2 := by
    rw [hwsub, norm_add_sq_real]
  have h2 : ‖w‖ ^ 2 = ‖w₀‖ ^ 2 + 2 * ⟪w₀, δ⟫ + ‖δ‖ ^ 2 := by rw [hw, norm_add_sq_real]
  have hinner : ⟪w₀ - target_tr, δ⟫ + Real.exp lam * ⟪w₀, δ⟫ = 0 := by
    rw [← real_inner_smul_left, ← inner_add_left, hstat, inner_zero_left]
  change (1 / 2 : ℝ) * ‖w - target_tr‖ ^ 2 + (Real.exp lam / 2) * ‖w‖ ^ 2 =
    ((1 / 2 : ℝ) * ‖w₀ - target_tr‖ ^ 2 + (Real.exp lam / 2) * ‖w₀‖ ^ 2) +
      ((1 + Real.exp lam) / 2) * ‖δ‖ ^ 2
  rw [h1, h2]
  linarith

/-- `ridgeBestResponse target_tr` is the unique global inner best-response of `ridgeTrainLoss`. -/
theorem isUniqueInnerBestResponse_ridgeBestResponse (target_tr : EuclideanSpace ℝ (Fin d)) :
    IsUniqueInnerBestResponse (ridgeTrainLoss target_tr) (ridgeBestResponse target_tr) := by
  refine isUniqueInnerBestResponse_of_strict_gt fun lam w hne ↦ ?_
  rw [ridgeTrainLoss_eq_min_add_sq target_tr lam w]
  have hpos : (0 : ℝ) < (1 + Real.exp lam) / 2 := by linarith [Real.exp_pos lam]
  have hnorm : (0 : ℝ) < ‖w - ridgeBestResponse target_tr lam‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith [mul_pos hpos hnorm]

/-- Exact derivative of `ridgeBestResponse target_tr` with respect to $\lambda$. -/
theorem hasDerivAt_ridgeBestResponse (target_tr : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    HasDerivAt (ridgeBestResponse target_tr)
      ((-(Real.exp lam / (1 + Real.exp lam) ^ 2)) • target_tr) lam := by
  have hpos : (1 : ℝ) + Real.exp lam ≠ 0 := by linarith [Real.exp_pos lam]
  have h1 : HasDerivAt (fun l : ℝ ↦ (1 : ℝ) + Real.exp l) (Real.exp lam) lam :=
    ((hasDerivAt_const lam (1 : ℝ)).add (Real.hasDerivAt_exp lam)).congr_deriv (zero_add _)
  exact ((h1.inv hpos).congr_deriv (by ring)).smul_const target_tr

private lemma hasFDerivAt_ridgeValLoss_inner (target_val : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (ridgeValLoss target_val lam) (innerSL ℝ (w - target_val)) w := by
  have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u - target_val)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) w :=
    ((hasFDerivAt_id (𝕜 := ℝ) w).sub
      (hasFDerivAt_const (𝕜 := ℝ) target_val w)).congr_fderiv (sub_zero _)
  exact (hsub.norm_sq.const_smul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp)

/-- Exact scalar outer hypergradient of `bestResponseLoss (ridgeValLoss target_val)
(ridgeBestResponse target_tr)`. -/
theorem hasDerivAt_ridge_bestResponseLoss
    (target_tr target_val : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    HasDerivAt (bestResponseLoss (ridgeValLoss target_val) (ridgeBestResponse target_tr))
      (-(Real.exp lam / (1 + Real.exp lam) ^ 2) *
        ⟪ridgeBestResponse target_tr lam - target_val, target_tr⟫) lam := by
  have hf := (isPureResponseLoss_ridgeValLoss target_val).hasFDerivAt_bestResponseLoss
    (hasFDerivAt_ridgeValLoss_inner target_val lam (ridgeBestResponse target_tr lam))
    (hasDerivAt_ridgeBestResponse target_tr lam).hasFDerivAt
  refine hf.hasDerivAt.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, innerSL_apply_apply, real_inner_smul_right]

/-- The ridge-regression outer hypergradient at $\lambda$ is nonzero iff the validation residual
$w^*(\lambda) - w_{\mathrm{val}}$ has nonzero inner product with $w_{\mathrm{tr}}$. -/
theorem deriv_ridge_bestResponseLoss_ne_zero_iff
    (target_tr target_val : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    deriv (bestResponseLoss (ridgeValLoss target_val) (ridgeBestResponse target_tr)) lam ≠ 0 ↔
      ⟪ridgeBestResponse target_tr lam - target_val, target_tr⟫ ≠ 0 := by
  rw [(hasDerivAt_ridge_bestResponseLoss target_tr target_val lam).deriv]
  have hfac : -(Real.exp lam / (1 + Real.exp lam) ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.exp lam / (1 + Real.exp lam) ^ 2 :=
      div_pos (Real.exp_pos lam) (sq_pos_of_pos (by linarith [Real.exp_pos lam]))
    linarith
  exact mul_ne_zero_iff.trans (and_iff_right_of_imp fun _ ↦ hfac)

/-- Concrete intended-domain bilevel ridge-regression witness in every positive dimension `d`:
exhibits nonzero `target_tr` and `target_val = 0` with unique closed-form `ridgeBestResponse`,
stationary `directOuterStep`, strictly nonzero indirect hypergradient, and exact hypergradient
recovery by `affineHypernet`. -/
theorem ridge_bilevel_intended_domain_witness (d : ℕ) [NeZero d] (lam₀ β : ℝ) :
    ∃ (target_tr target_val : EuclideanSpace ℝ (Fin d)),
      target_tr ≠ 0 ∧ target_val ≠ ridgeBestResponse target_tr lam₀ ∧
      IsUniqueInnerBestResponse (ridgeTrainLoss target_tr) (ridgeBestResponse target_tr) ∧
      directOuterStep (ridgeValLoss target_val) β lam₀
        (ridgeBestResponse target_tr lam₀) = lam₀ ∧
      deriv (bestResponseLoss (ridgeValLoss target_val) (ridgeBestResponse target_tr)) lam₀ ≠ 0 ∧
      fderiv ℝ (bestResponseLoss (ridgeValLoss target_val)
          (affineHypernet lam₀ (ridgeBestResponse target_tr lam₀)
            (fderiv ℝ (ridgeBestResponse target_tr) lam₀))) lam₀ =
        fderiv ℝ (bestResponseLoss (ridgeValLoss target_val)
          (ridgeBestResponse target_tr)) lam₀ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀_norm : ⟪e₀, e₀⟫ = (1 : ℝ) := by simp [e₀]
  have hpos : (0 : ℝ) < (1 + Real.exp lam₀)⁻¹ := inv_pos.mpr (by linarith [Real.exp_pos lam₀])
  refine ⟨e₀, 0, fun h0 ↦ by have h1 := he₀_norm; simp [h0] at h1, ?_,
    isUniqueInnerBestResponse_ridgeBestResponse e₀,
    (isPureResponseLoss_ridgeValLoss 0).directOuterStep_eq_self β lam₀ _, ?_, ?_⟩
  · intro hval
    have h1 : ⟪ridgeBestResponse e₀ lam₀, e₀⟫ = 0 := by rw [← hval, inner_zero_left]
    rw [ridgeBestResponse_apply, real_inner_smul_left, he₀_norm, mul_one] at h1
    exact hpos.ne' h1
  · rw [deriv_ridge_bestResponseLoss_ne_zero_iff, sub_zero, ridgeBestResponse_apply,
      real_inner_smul_left, he₀_norm, mul_one]
    exact hpos.ne'
  · have hUncurry : HasFDerivAt (Function.uncurry (ridgeValLoss (0 : EuclideanSpace ℝ (Fin d))))
        (((0 : StrongDual ℝ ℝ)).coprod (innerSL ℝ (ridgeBestResponse e₀ lam₀ - 0)))
        (lam₀, ridgeBestResponse e₀ lam₀) := by
      have hcomp : Function.uncurry (ridgeValLoss (0 : EuclideanSpace ℝ (Fin d))) =
          (ridgeValLoss 0 lam₀) ∘ Prod.snd := rfl
      rw [hcomp]
      exact ((hasFDerivAt_ridgeValLoss_inner 0 lam₀ (ridgeBestResponse e₀ lam₀)).comp
        (lam₀, ridgeBestResponse e₀ lam₀)
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    have hwStar := (hasDerivAt_ridgeBestResponse e₀ lam₀).hasFDerivAt
    rw [hwStar.fderiv]
    exact (hasFDerivAt_affineHypernet_valObj hUncurry hwStar).2

end RidgeRegressionWitness

end Papers.arxiv_2407_01526
