module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01000.DiscretePiMeasure

/-!
# Finite-Sum Bridges for Longitudinal Causal Estimands and Influence Functions

Explicit finite-sum formulas (`finiteStepCondProb`, `finiteBSeq`, `finitePropensityFactor`,
`finiteLambdaProd`, `finiteTrueWeight`, `finitePaperEIF`, `finiteTrueEIF`, `finiteIPWIntegrand`)
and almost-everywhere / exact-equality bridges connecting them to the measure-theoretic estimands
(`strictOverlap`, `bSeq`, `propensityFactor`, `lambdaProd`, `trueWeight`, `paperEIF`, `trueEIF`,
`gFormulaMean`, `ipwEstimand`, `asymptoticVariance`) on finite discrete product probability spaces.

## Main declarations

- `Papers.«arxiv-2410.01000».finiteStepCondProb`, `Papers.«arxiv-2410.01000».finiteBSeq`,
  `Papers.«arxiv-2410.01000».finitePropensityFactor`,
  `Papers.«arxiv-2410.01000».finiteLambdaProd`, `Papers.«arxiv-2410.01000».finiteTrueWeight`,
  `Papers.«arxiv-2410.01000».finitePaperEIF`, `Papers.«arxiv-2410.01000».finiteTrueEIF`,
  `Papers.«arxiv-2410.01000».finiteIPWIntegrand`
- `Papers.«arxiv-2410.01000».strictOverlap_iff_finite`
- `Papers.«arxiv-2410.01000».bSeq_ae_eq_finiteBSeq`,
  `Papers.«arxiv-2410.01000».propensityFactor_ae_eq_finitePropensityFactor`,
  `Papers.«arxiv-2410.01000».lambdaProd_ae_eq_finiteLambdaProd`,
  `Papers.«arxiv-2410.01000».trueWeight_ae_eq_finiteTrueWeight`,
  `Papers.«arxiv-2410.01000».paperEIF_ae_eq_finitePaperEIF`,
  `Papers.«arxiv-2410.01000».trueEIF_ae_eq_finiteTrueEIF`
- `Papers.«arxiv-2410.01000».gFormulaMean_eq_finite`,
  `Papers.«arxiv-2410.01000».ipwEstimand_eq_finite`,
  `Papers.«arxiv-2410.01000».asymptoticVariance_paperEIF_eq_finite`,
  `Papers.«arxiv-2410.01000».asymptoticVariance_trueEIF_eq_finite`,
  `Papers.«arxiv-2410.01000».asymptoticVariance_contrast_trueEIF_eq_finite`,
  `Papers.«arxiv-2410.01000».asymptoticVariance_contrast_paperEIF_eq_finite`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 2–5: finite discrete
product model bridges for Sections 2–4 functionals and influence functions.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

section FiniteCausalDefs

variable {V : Type*} [Fintype V] {𝒳 : V → Type*} [∀ v, Fintype (𝒳 v)] {q : ℕ}

/-- Explicit finite-sum conditional step probability
`P(A_k = a_k, A_{S_k} = a_{S_k} | Z_k \ trt)` at `x`. -/
noncomputable def finiteStepCondProb (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (k : Fin (q + 1))
    (x : ∀ v, 𝒳 v) : ℝ :=
  let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
  let E := activeStepEvent A (pastTrtOfNodeSet trtNodes Z) a k
  (by
    classical
    exact cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0)
      (Z k \ Set.range trtNodes) x / cylinderMarginal prob (Z k \ Set.range trtNodes) x)

lemma finiteStepCondProb_def (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (k : Fin (q + 1)) :
    finiteStepCondProb prob trtNodes Z a k = fun x ↦
      let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
      let E := activeStepEvent A (pastTrtOfNodeSet trtNodes Z) a k
      (by
        classical
        exact cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0)
          (Z k \ Set.range trtNodes) x / cylinderMarginal prob (Z k \ Set.range trtNodes) x) := by
  rfl

/-- Explicit finite-sum iterated $g$-formula regression `finiteBSeq`. -/
noncomputable def finiteBSeq (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) : ℕ → (∀ v, 𝒳 v) → ℝ
  | k =>
    if hk : k < q + 1 then
      let kf : Fin (q + 1) := ⟨k, hk⟩
      let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
      let E := activeStepEvent A (pastTrtOfNodeSet trtNodes Z) a kf
      let C := Z kf \ Set.range trtNodes
      let bNext := finiteBSeq prob trtNodes Z Y a (k + 1)
      fun x ↦
        (by
          classical
          exact cylinderMarginal (fun y ↦ if y ∈ E then prob y * bNext y else 0) C x /
            cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0) C x)
    else Y
termination_by k => q + 1 - k

@[simp]
lemma finiteBSeq_last (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) :
    finiteBSeq prob trtNodes Z Y a (q + 1) = Y := by
  rw [finiteBSeq]; simp

lemma finiteBSeq_lt (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) {k : ℕ} (hk : k < q + 1) :
    finiteBSeq prob trtNodes Z Y a k = fun x ↦
      let kf : Fin (q + 1) := ⟨k, hk⟩
      let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
      let E := activeStepEvent A (pastTrtOfNodeSet trtNodes Z) a kf
      let C := Z kf \ Set.range trtNodes
      (by
        classical
        exact cylinderMarginal
            (fun y ↦ if y ∈ E then prob y * finiteBSeq prob trtNodes Z Y a (k + 1) y else 0)
            C x /
          cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0) C x) := by
  conv_lhs => rw [finiteBSeq]
  simp [hk]

/-- Explicit finite-sum propensity factor `finitePropensityFactor`. -/
noncomputable def finitePropensityFactor (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (k : Fin (q + 1))
    (x : ∀ v, 𝒳 v) : ℝ :=
  let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
  let S := pastTrtOfNodeSet trtNodes Z
  let E := activeStepEvent A S a k
  let Ep := activePastEvent A S a k
  let C := Z k \ Set.range trtNodes
  (by
    classical
    exact cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0) C x /
      cylinderMarginal (fun y ↦ if y ∈ Ep then prob y else 0) C x)

lemma finitePropensityFactor_def (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (k : Fin (q + 1)) :
    finitePropensityFactor prob trtNodes Z a k = fun x ↦
      let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
      let S := pastTrtOfNodeSet trtNodes Z
      let E := activeStepEvent A S a k
      let Ep := activePastEvent A S a k
      let C := Z k \ Set.range trtNodes
      (by
        classical
        exact cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0) C x /
          cylinderMarginal (fun y ↦ if y ∈ Ep then prob y else 0) C x) := by
  rfl

/-- Explicit finite-sum cumulative propensity product `finiteLambdaProd`. -/
noncomputable def finiteLambdaProd (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (k : ℕ)
    (x : ∀ v, 𝒳 v) : ℝ :=
  ∏ j : Fin (q + 1), if j.1 < k then finitePropensityFactor prob trtNodes Z a j x else 1

lemma finiteLambdaProd_def (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (k : ℕ) :
    finiteLambdaProd prob trtNodes Z a k = fun x ↦
      ∏ j : Fin (q + 1),
        if j.1 < k then finitePropensityFactor prob trtNodes Z a j x else 1 := by
  rfl

/-- Explicit finite-sum recursive Riesz representer weight `finiteTrueWeight`. -/
noncomputable def finiteTrueWeight (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) :
    ℕ → (∀ v, 𝒳 v) → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 =>
    if hk : k < q + 1 then
      let kf : Fin (q + 1) := ⟨k, hk⟩
      let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
      let E := activeStepEvent A (pastTrtOfNodeSet trtNodes Z) a kf
      let C := Z kf \ Set.range trtNodes
      let wPrev := finiteTrueWeight prob trtNodes Z a k
      fun x ↦
        (by
          classical
          exact (if x ∈ E then cylinderMarginal (fun y ↦ prob y * wPrev y) C x else 0) /
            cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0) C x)
    else finiteTrueWeight prob trtNodes Z a k

@[simp]
lemma finiteTrueWeight_zero (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) :
    finiteTrueWeight prob trtNodes Z a 0 = fun _ ↦ 1 := by
  rfl

lemma finiteTrueWeight_succ (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k))
    {k : ℕ} (hk : k < q + 1) :
    finiteTrueWeight prob trtNodes Z a (k + 1) = fun x ↦
      let kf : Fin (q + 1) := ⟨k, hk⟩
      let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
      let E := activeStepEvent A (pastTrtOfNodeSet trtNodes Z) a kf
      let C := Z kf \ Set.range trtNodes
      let wPrev := finiteTrueWeight prob trtNodes Z a k
      (by
        classical
        exact (if x ∈ E then cylinderMarginal (fun y ↦ prob y * wPrev y) C x else 0) /
          cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0) C x) := by
  rw [finiteTrueWeight]; simp [hk]

/-- Explicit finite-sum formula for `paperEIF`. -/
noncomputable def finitePaperEIF (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (chi : ℝ) (x : ∀ v, 𝒳 v) : ℝ :=
  let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
  let b := finiteBSeq prob trtNodes Z Y a
  let lam := finiteLambdaProd prob trtNodes Z a
  (by
    classical
    exact
      ((if x ∈ fullTrtPrefixEvent A a (q + 1) then (1 : ℝ) else 0) / lam (q + 1) x) *
          (Y x - b q x) +
        ∑ k : Fin (q + 1),
          ((if x ∈ fullTrtPrefixEvent A a k.1 then (1 : ℝ) else 0) / lam k.1 x) *
            (b k.1 x - if k.1 = 0 then chi else b (k.1 - 1) x))

lemma finitePaperEIF_def (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (chi : ℝ) :
    finitePaperEIF prob trtNodes Z Y a chi = fun x ↦
      let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
      let b := finiteBSeq prob trtNodes Z Y a
      let lam := finiteLambdaProd prob trtNodes Z a
      (by
        classical
        exact
          ((if x ∈ fullTrtPrefixEvent A a (q + 1) then (1 : ℝ) else 0) / lam (q + 1) x) *
              (Y x - b q x) +
            ∑ k : Fin (q + 1),
              ((if x ∈ fullTrtPrefixEvent A a k.1 then (1 : ℝ) else 0) / lam k.1 x) *
                (b k.1 x - if k.1 = 0 then chi else b (k.1 - 1) x)) := by
  rfl

/-- Explicit finite-sum formula for `trueEIF`. -/
noncomputable def finiteTrueEIF (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (chi : ℝ) (x : ∀ v, 𝒳 v) : ℝ :=
  let b := finiteBSeq prob trtNodes Z Y a
  let w := finiteTrueWeight prob trtNodes Z a
  w (q + 1) x * (Y x - b q x) +
    ∑ k : Fin (q + 1), w k.1 x * (b k.1 x - if k.1 = 0 then chi else b (k.1 - 1) x)

lemma finiteTrueEIF_def (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (chi : ℝ) :
    finiteTrueEIF prob trtNodes Z Y a chi = fun x ↦
      let b := finiteBSeq prob trtNodes Z Y a
      let w := finiteTrueWeight prob trtNodes Z a
      w (q + 1) x * (Y x - b q x) +
        ∑ k : Fin (q + 1), w k.1 x * (b k.1 x - if k.1 = 0 then chi else b (k.1 - 1) x) := by
  rfl

/-- Explicit finite-sum IPW integrand. -/
noncomputable def finiteIPWIntegrand (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (x : ∀ v, 𝒳 v) : ℝ :=
  let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
  (by
    classical
    exact if x ∈ fullTrtPrefixEvent A a (q + 1) then
      (1 / finiteLambdaProd prob trtNodes Z a (q + 1) x) * Y x else 0)

lemma finiteIPWIntegrand_def (prob : (∀ v, 𝒳 v) → ℝ) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) :
    finiteIPWIntegrand prob trtNodes Z Y a = fun x ↦
      let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
      (by
        classical
        exact if x ∈ fullTrtPrefixEvent A a (q + 1) then
          (1 / finiteLambdaProd prob trtNodes Z a (q + 1) x) * Y x else 0) := by
  rfl

end FiniteCausalDefs

section FiniteCausalBridges

variable {V : Type*} [Fintype V] [DecidableEq V] {𝒳 : V → Type*} [∀ v, Fintype (𝒳 v)]
  [∀ v, MeasurableSpace (𝒳 v)] [∀ v, DiscreteMeasurableSpace (𝒳 v)] {q : ℕ}

omit [∀ v, MeasurableSpace (𝒳 v)] [∀ v, DiscreteMeasurableSpace (𝒳 v)] in
private lemma cylinderMarginal_pos_of_pos {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (S : Set V) {x : ∀ v, 𝒳 v} (hx : 0 < prob x) : 0 < cylinderMarginal prob S x := by
  classical
  rw [cylinderMarginal_eq_sum]
  refine lt_of_lt_of_le hx ?_
  simpa using Finset.single_le_sum (f := fun y : ∀ v, 𝒳 v ↦
    if ∀ v ∈ S, y v = x v then prob y else 0)
    (fun y _ ↦ by split_ifs; exacts [hp.nonneg y, le_rfl]) (Finset.mem_univ x)

/-- Exact finite equivalence for strict overlap on discrete product spaces. -/
theorem strictOverlap_iff_finite {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (k : Fin (q + 1)) (δ : ℝ) :
    (∀ᵐ x ∂hp.toPMF.toMeasure, δ ≤ hp.toPMF.toMeasure[(activeStepEvent
        (fun j y ↦ y (trtNodes j)) (pastTrtOfNodeSet trtNodes Z) a k).indicator
        (fun _ ↦ (1 : ℝ)) |
      covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z k] x) ↔
      ∀ x, 0 < prob x → δ ≤ finiteStepCondProb prob trtNodes Z a k x := by
  let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
  let S := pastTrtOfNodeSet trtNodes Z
  let E := activeStepEvent A S a k
  have hce := condExp_blockSigma_ae_eq hp (Z k \ Set.range trtNodes) (E.indicator fun _ ↦ (1 : ℝ))
  have hheq : ∀ x, finiteStepCondProb prob trtNodes Z a k x =
      cylinderMarginal (fun y ↦ prob y * E.indicator (fun _ ↦ (1 : ℝ)) y)
        (Z k \ Set.range trtNodes) x /
        cylinderMarginal prob (Z k \ Set.range trtNodes) x := by
    intro x
    classical
    rw [finiteStepCondProb_def]
    refine congrArg (· / cylinderMarginal prob (Z k \ Set.range trtNodes) x) ?_
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ E <;> simp [hy, E, A, S]
  have hae : (∀ᵐ x ∂hp.toPMF.toMeasure,
      δ ≤ hp.toPMF.toMeasure[E.indicator (fun _ ↦ (1 : ℝ)) |
        covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z k] x) ↔
      ∀ᵐ x ∂hp.toPMF.toMeasure, δ ≤ finiteStepCondProb prob trtNodes Z a k x := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [h, hce] with x h1 h2
      rw [covarSigmaOfNodeSet_def, h2, ← hheq x] at h1
      exact h1
    · filter_upwards [h, hce] with x h1 h2
      rw [covarSigmaOfNodeSet_def, h2, ← hheq x]
      exact h1
  exact hae.trans (ae_iff_forall_pos_pi hp _)

/-- Exact `=ᵐ` bridge for `bSeq`. -/
theorem bSeq_ae_eq_finiteBSeq {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) :
    ∀ k : ℕ, k ≤ q + 1 →
      bSeq hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j)) Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) a k
        =ᵐ[hp.toPMF.toMeasure]
      finiteBSeq prob trtNodes Z Y a k := by
  let P := hp.toPMF.toMeasure
  have _ : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
  let mC := covarSigmaOfNodeSet (fun (v : V) (x : ∀ w, 𝒳 w) ↦ x v) trtNodes Z
  let S := pastTrtOfNodeSet trtNodes Z
  intro k hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    have hkp : k = q + 1 := by omega
    subst hkp
    simp [bSeq_last, finiteBSeq_last]
  | succ d ih =>
    have hk_lt : k < q + 1 := by omega
    let kf : Fin (q + 1) := ⟨k, hk_lt⟩
    have ih1 : bSeq P A Y mC S a (k + 1) =ᵐ[P] finiteBSeq prob trtNodes Z Y a (k + 1) :=
      ih (k + 1) (by omega) (by omega)
    rw [bSeq_eq_condExpOnEvent P A Y mC S a hk_lt, finiteBSeq_lt prob trtNodes Z Y a hk_lt]
    classical
    have hcongr := condExpOnEvent_congr_ae (mC kf) (activeStepEvent A S a kf) ih1
    have hce := condExpOnEvent_blockSigma_ae_eq hp (Z kf \ Set.range trtNodes)
      (activeStepEvent A S a kf) (finiteBSeq prob trtNodes Z Y a (k + 1))
    refine hcongr.trans ?_
    filter_upwards [hce] with x hx
    change condExpOnEvent P (mC kf) (activeStepEvent A S a kf)
      (finiteBSeq prob trtNodes Z Y a (k + 1)) x = _
    rw [show mC kf = blockSigma (fun (v : V) (x : ∀ w, 𝒳 w) ↦ x v) (Z kf \ Set.range trtNodes)
      from covarSigmaOfNodeSet_def _ _ _ kf, hx]

/-- Exact `=ᵐ` bridge for `propensityFactor`. -/
theorem propensityFactor_ae_eq_finitePropensityFactor {prob : (∀ v, 𝒳 v) → ℝ}
    (hp : IsProbDist prob) (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (k : Fin (q + 1)) :
    propensityFactor hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j))
        (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) a k
        =ᵐ[hp.toPMF.toMeasure]
      finitePropensityFactor prob trtNodes Z a k := by
  classical
  let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
  let S := pastTrtOfNodeSet trtNodes Z
  rw [propensityFactor_eq_condExpOnEvent]
  have hce := condExpOnEvent_blockSigma_ae_eq hp (Z k \ Set.range trtNodes)
    (activePastEvent A S a k) ({y | A k y = a k}.indicator fun _ ↦ (1 : ℝ))
  filter_upwards [hce] with x hx
  rw [covarSigmaOfNodeSet_def, hx, finitePropensityFactor_def]
  congr 1
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy_mem : (y ∈ activeStepEvent A S a k) ↔ (y ∈ activePastEvent A S a k ∧ A k y = a k) := by
    rw [activeStepEvent_def, Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]
  by_cases hpast : y ∈ activePastEvent A S a k <;> by_cases hcur : A k y = a k <;>
    simp [hy_mem, hpast, hcur, A, S]

/-- Exact `=ᵐ` bridge for `lambdaProd`. -/
theorem lambdaProd_ae_eq_finiteLambdaProd {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (k : ℕ) :
    lambdaProd hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j))
        (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) a k
        =ᵐ[hp.toPMF.toMeasure]
      finiteLambdaProd prob trtNodes Z a k := by
  have hall := ae_all_iff.mpr fun j : Fin (q + 1) ↦
    propensityFactor_ae_eq_finitePropensityFactor hp trtNodes Z a j
  filter_upwards [hall] with x hx
  rw [lambdaProd_def, finiteLambdaProd_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · exact hx j
  · rfl

/-- Exact `=ᵐ` bridge for `trueWeight`. -/
theorem trueWeight_ae_eq_finiteTrueWeight {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) :
    ∀ k : ℕ, k ≤ q + 1 →
      trueWeight hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j))
        (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) a k
        =ᵐ[hp.toPMF.toMeasure]
      finiteTrueWeight prob trtNodes Z a k := by
  let P := hp.toPMF.toMeasure
  have _ : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  let A : ∀ j : Fin (q + 1), (∀ w, 𝒳 w) → 𝒳 (trtNodes j) := fun j y ↦ y (trtNodes j)
  let mC := covarSigmaOfNodeSet (fun (v : V) (x : ∀ w, 𝒳 w) ↦ x v) trtNodes Z
  let S := pastTrtOfNodeSet trtNodes Z
  intro k hk
  induction k with
  | zero => simp [trueWeight_zero, finiteTrueWeight_zero]
  | succ k ih =>
    have hk_lt : k < q + 1 := Nat.lt_of_succ_le hk
    let kf : Fin (q + 1) := ⟨k, hk_lt⟩
    have ihk := ih (Nat.le_of_lt hk_lt)
    rw [trueWeight_succ P A mC S a hk_lt, finiteTrueWeight_succ prob trtNodes Z a hk_lt]
    have hce_w := (condExp_congr_ae ihk).trans
      (condExp_blockSigma_ae_eq hp (Z kf \ Set.range trtNodes)
        (finiteTrueWeight prob trtNodes Z a k))
    have hce_ind := condExp_blockSigma_ae_eq hp (Z kf \ Set.range trtNodes)
      ((activeStepEvent A S a kf).indicator fun _ ↦ (1 : ℝ))
    have hpos : ∀ᵐ x ∂P, 0 < prob x := (ae_iff_forall_pos_pi hp _).mpr fun _ hx ↦ hx
    filter_upwards [hce_w, hce_ind, hpos] with x hw hind hx
    classical
    change P[trueWeight P A mC S a k | mC kf] x *
        (activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) x /
        P[(activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] x = _
    rw [show mC kf = blockSigma (fun (v : V) (x : ∀ w, 𝒳 w) ↦ x v) (Z kf \ Set.range trtNodes)
      from covarSigmaOfNodeSet_def _ _ _ kf, hw, hind]
    have heq_den : cylinderMarginal
        (fun y ↦ prob y * (activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) y)
        (Z kf \ Set.range trtNodes) x =
        cylinderMarginal (fun y ↦ if y ∈ activeStepEvent A S a kf then prob y else 0)
          (Z kf \ Set.range trtNodes) x := by
      rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        by_cases hy : y ∈ activeStepEvent A S a kf <;> simp [hy]
    rw [heq_den]
    have hmarg_pos := cylinderMarginal_pos_of_pos hp (Z kf \ Set.range trtNodes) hx
    dsimp only
    by_cases hxE : x ∈ activeStepEvent A S a kf
    · rw [Set.indicator_of_mem hxE, mul_one]
      split_ifs with hxE'
      · rw [div_div_div_cancel_right₀ hmarg_pos.ne']
      · exact absurd hxE hxE'
    · rw [Set.indicator_of_notMem hxE, mul_zero, zero_div]
      split_ifs with hxE'
      · exact absurd hxE' hxE
      · exact (zero_div _).symm

/-- Exact `=ᵐ` bridge for `paperEIF`. -/
theorem paperEIF_ae_eq_finitePaperEIF {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (chi : ℝ) :
    paperEIF hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j)) Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) a chi
        =ᵐ[hp.toPMF.toMeasure]
      finitePaperEIF prob trtNodes Z Y a chi := by
  have hb := ae_all_iff.mpr fun k : Fin (q + 1) ↦
    bSeq_ae_eq_finiteBSeq hp trtNodes Z Y a k.1 k.2.le
  have hlam := ae_all_iff.mpr fun k : Fin (q + 1) ↦
    lambdaProd_ae_eq_finiteLambdaProd hp trtNodes Z a k.1
  have hlam_last := lambdaProd_ae_eq_finiteLambdaProd hp trtNodes Z a (q + 1)
  filter_upwards [hb, hlam, hlam_last] with x hbx hlamx hlamlast
  classical
  rw [paperEIF_def, finitePaperEIF_def]
  dsimp only
  rw [hlamlast, hbx ⟨q, Nat.lt_succ_self q⟩]
  have hind_eq : ∀ k : ℕ,
      (fullTrtPrefixEvent (fun j y ↦ y (trtNodes j)) a k).indicator (fun _ ↦ (1 : ℝ)) x =
        if x ∈ fullTrtPrefixEvent (fun j y ↦ y (trtNodes j)) a k then 1 else 0 := fun k ↦ by
    by_cases h : x ∈ fullTrtPrefixEvent (fun j y ↦ y (trtNodes j)) a k <;> simp [h]
  rw [hind_eq (q + 1)]
  refine congrArg₂ (· + ·) (by split_ifs <;> rfl) ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hind_eq k.1, hlamx k, hbx k]
  by_cases hk0 : k.1 = 0
  · simp [hk0]
  · have hk1 : k.1 - 1 < q + 1 := by omega
    simp [hk0, hbx ⟨k.1 - 1, hk1⟩]

/-- Exact `=ᵐ` bridge for `trueEIF`. -/
theorem trueEIF_ae_eq_finiteTrueEIF {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (chi : ℝ) :
    trueEIF hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j)) Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) a chi
        =ᵐ[hp.toPMF.toMeasure]
      finiteTrueEIF prob trtNodes Z Y a chi := by
  have hb := ae_all_iff.mpr fun k : Fin (q + 1) ↦
    bSeq_ae_eq_finiteBSeq hp trtNodes Z Y a k.1 k.2.le
  have hw := ae_all_iff.mpr fun k : Fin (q + 1) ↦
    trueWeight_ae_eq_finiteTrueWeight hp trtNodes Z a k.1 k.2.le
  have hw_last := trueWeight_ae_eq_finiteTrueWeight hp trtNodes Z a (q + 1) le_rfl
  filter_upwards [hb, hw, hw_last] with x hbx hwx hwlast
  rw [trueEIF_def, finiteTrueEIF_def]
  dsimp only
  rw [hwlast, hbx ⟨q, Nat.lt_succ_self q⟩]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hwx k, hbx k]
  by_cases hk0 : k.1 = 0
  · simp [hk0]
  · have hk1 : k.1 - 1 < q + 1 := by omega
    simp [hk0, hbx ⟨k.1 - 1, hk1⟩]

/-- Exact finite-sum formula for `gFormulaMean`. -/
theorem gFormulaMean_eq_finite {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) :
    gFormulaMean hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j)) Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) a =
      ∑ x : ∀ v, 𝒳 v, prob x * finiteBSeq prob trtNodes Z Y a 0 x := by
  rw [gFormulaMean_def,
    integral_congr_ae (bSeq_ae_eq_finiteBSeq hp trtNodes Z Y a 0 (Nat.zero_le _)),
    integral_pi_toMeasure hp]

/-- Exact finite-sum formula for `ipwEstimand`. -/
theorem ipwEstimand_eq_finite {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) :
    ipwEstimand hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j)) Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) a =
      ∑ x : ∀ v, 𝒳 v, prob x * finiteIPWIntegrand prob trtNodes Z Y a x := by
  have hae : (fun x ↦ ((fullTrtPrefixEvent (fun j y ↦ y (trtNodes j)) a (q + 1)).indicator
        (fun _ ↦ (1 : ℝ)) x /
        lambdaProd hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j))
          (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z)
          (pastTrtOfNodeSet trtNodes Z) a (q + 1) x) * Y x) =ᵐ[hp.toPMF.toMeasure]
      finiteIPWIntegrand prob trtNodes Z Y a := by
    filter_upwards [lambdaProd_ae_eq_finiteLambdaProd hp trtNodes Z a (q + 1)] with x hx
    classical
    rw [finiteIPWIntegrand_def]
    dsimp only
    by_cases hmem : x ∈ fullTrtPrefixEvent (fun j y ↦ y (trtNodes j)) a (q + 1)
    · simp [hmem, hx]
    · simp [hmem]
  rw [ipwEstimand_def, integral_congr_ae hae, integral_pi_toMeasure hp]

/-- Exact finite-sum formula for single-regime `paperEIF` asymptotic variance. -/
theorem asymptoticVariance_paperEIF_eq_finite {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (chi : ℝ) :
    asymptoticVariance hp.toPMF.toMeasure (paperEIF hp.toPMF.toMeasure
        (fun j y ↦ y (trtNodes j)) Y (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z)
        (pastTrtOfNodeSet trtNodes Z) a chi) =
      (∑ x, prob x * (finitePaperEIF prob trtNodes Z Y a chi x) ^ 2) -
        (∑ x, prob x * finitePaperEIF prob trtNodes Z Y a chi x) ^ 2 := by
  rw [asymptoticVariance_def,
    variance_congr (paperEIF_ae_eq_finitePaperEIF hp trtNodes Z Y a chi),
    ← asymptoticVariance_def, asymptoticVariance_pi_toMeasure hp]

/-- Exact finite-sum formula for single-regime `trueEIF` asymptotic variance. -/
theorem asymptoticVariance_trueEIF_eq_finite {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (chi : ℝ) :
    asymptoticVariance hp.toPMF.toMeasure (trueEIF hp.toPMF.toMeasure
        (fun j y ↦ y (trtNodes j)) Y (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z)
        (pastTrtOfNodeSet trtNodes Z) a chi) =
      (∑ x, prob x * (finiteTrueEIF prob trtNodes Z Y a chi x) ^ 2) -
        (∑ x, prob x * finiteTrueEIF prob trtNodes Z Y a chi x) ^ 2 := by
  rw [asymptoticVariance_def,
    variance_congr (trueEIF_ae_eq_finiteTrueEIF hp trtNodes Z Y a chi),
    ← asymptoticVariance_def, asymptoticVariance_pi_toMeasure hp]

/-- Exact finite-sum formula for contrast `trueEIF` asymptotic variance. -/
theorem asymptoticVariance_contrast_trueEIF_eq_finite {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ι → (∀ k : Fin (q + 1), 𝒳 (trtNodes k))) (chi : ι → ℝ) :
    asymptoticVariance hp.toPMF.toMeasure (contrastEIF c fun i ↦ trueEIF hp.toPMF.toMeasure
        (fun j y ↦ y (trtNodes j)) Y (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z)
        (pastTrtOfNodeSet trtNodes Z) (a i) (chi i)) =
      (∑ x, prob x * (∑ i : ι, c i * finiteTrueEIF prob trtNodes Z Y (a i) (chi i) x) ^ 2) -
        (∑ x, prob x * ∑ i : ι, c i * finiteTrueEIF prob trtNodes Z Y (a i) (chi i) x) ^ 2 := by
  have hae : contrastEIF c (fun i ↦ trueEIF hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j)) Y
      (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) (a i)
      (chi i)) =ᵐ[hp.toPMF.toMeasure]
      fun x ↦ ∑ i : ι, c i * finiteTrueEIF prob trtNodes Z Y (a i) (chi i) x := by
    have hall := ae_all_iff.mpr fun i : ι ↦
      trueEIF_ae_eq_finiteTrueEIF hp trtNodes Z Y (a i) (chi i)
    filter_upwards [hall] with x hx
    simp only [contrastEIF_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
  rw [asymptoticVariance_def, variance_congr hae, ← asymptoticVariance_def,
    asymptoticVariance_pi_toMeasure hp]

/-- Exact finite-sum formula for contrast `paperEIF` asymptotic variance. -/
theorem asymptoticVariance_contrast_paperEIF_eq_finite {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ι → (∀ k : Fin (q + 1), 𝒳 (trtNodes k))) (chi : ι → ℝ) :
    asymptoticVariance hp.toPMF.toMeasure (contrastEIF c fun i ↦ paperEIF hp.toPMF.toMeasure
        (fun j y ↦ y (trtNodes j)) Y (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z)
        (pastTrtOfNodeSet trtNodes Z) (a i) (chi i)) =
      (∑ x, prob x * (∑ i : ι, c i * finitePaperEIF prob trtNodes Z Y (a i) (chi i) x) ^ 2) -
        (∑ x, prob x * ∑ i : ι, c i * finitePaperEIF prob trtNodes Z Y (a i) (chi i) x) ^ 2 := by
  have hae : contrastEIF c (fun i ↦ paperEIF hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j)) Y
      (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) (a i)
      (chi i)) =ᵐ[hp.toPMF.toMeasure]
      fun x ↦ ∑ i : ι, c i * finitePaperEIF prob trtNodes Z Y (a i) (chi i) x := by
    have hall := ae_all_iff.mpr fun i : ι ↦
      paperEIF_ae_eq_finitePaperEIF hp trtNodes Z Y (a i) (chi i)
    filter_upwards [hall] with x hx
    simp only [contrastEIF_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
  rw [asymptoticVariance_def, variance_congr hae, ← asymptoticVariance_def,
    asymptoticVariance_pi_toMeasure hp]

end FiniteCausalBridges

end Papers.arxiv_2410_01000
