module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.CategoricalApprox
public import Papers.arxiv_2405_14749.RiskExamples
public import Papers.arxiv_2405_14749.RiskGradients

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Categorical Projected Pushforward Operator and Gradient Foundations (`arXiv:2405.14749v3`)

Foundational operator calculus for Section 4.2 and Appendices A–B (`theorem:CatPolicyGrad`,
`eq:CarPolicyGradient`) of Yu, Xiao, and Ying (`arXiv:2405.14749v3`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Categorical projected pushforward operator**: `catProjPushforwardVec`, `catProjChainVec`,
   linearity, signed-measure bridge via `discreteSignedProj`, Fréchet gradient commutation, and
   Cramér-norm $\sqrt{\gamma}$-contraction on zero-sum vectors.
2. **Categorical Bellman gradient operators**: `catActionProbs_eq_sum_catProjPushforwardVec`,
   `catStateGradVec`, `catStateSignedGradTerm`, `catBellmanVecOp`, `catBellmanGradCLM`,
   `catStateGradCLM`, trajectory-history unrolling via `catExpectedSubTrajVec` and
   `catPrefixExpectationVec`, `catStateProbsGrad`, and one-step Bellman gradient equations.

The full Categorical Policy Gradient Theorem, `remark:CatPolicyGradComputation` (`eq:CVaR_Grad`),
and `algorithm:CDPG` live in `Papers/arxiv-2405.14749/CDPGAlgorithm.lean`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2405.14749v3`): Section 4.2
(`root.tex:447–456`), Appendix A (`prop: projected pushforward props`, `root.tex:746–752`), and
Appendix B (`theorem:CatPolicyGrad`, `root.tex:1009–1029`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2405_14749

universe u v

/-! ### 1. Categorical Projected Pushforward Operator and Cramér Contraction -/

section CatProjPushforward

/-- Weight-vector representation of `Π_C (b_{c, γ})_#` on the `N`-atom uniform grid over
`[zMin, zMax]`. -/
def catProjPushforwardVec (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ) (w : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ ∑ i : Fin N, w i * gridProjPointWeight zMin zMax N (c + γ * gridNode zMin zMax N i) j

lemma catProjPushforwardVec_def (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ) (w : Fin N → ℝ) :
    catProjPushforwardVec zMin zMax N c γ w = fun j ↦ ∑ i : Fin N,
      w i * gridProjPointWeight zMin zMax N (c + γ * gridNode zMin zMax N i) j := by rfl

@[simp, grind =]
lemma catProjPushforwardVec_apply (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ) (w : Fin N → ℝ) (j : Fin N) :
    catProjPushforwardVec zMin zMax N c γ w j =
      ∑ i : Fin N, w i * gridProjPointWeight zMin zMax N (c + γ * gridNode zMin zMax N i) j := by
  rfl

lemma catProjPushforwardVec_eq_discreteProjWeights (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ)
    (w : Fin N → ℝ) :
    catProjPushforwardVec zMin zMax N c γ w =
      discreteProjWeights (gridProjPointWeight zMin zMax N)
        (affineBootstrap c γ ∘ gridNode zMin zMax N) w := by
  ext j; simp [catProjPushforwardVec_apply, discreteProjWeights_apply, affineBootstrap_apply]

@[simp]
theorem catProjPushforwardVec_zero (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ) :
    catProjPushforwardVec zMin zMax N c γ 0 = 0 := by ext j; simp [catProjPushforwardVec_apply]

@[simp]
theorem catProjPushforwardVec_add (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ) (w₁ w₂ : Fin N → ℝ) :
    catProjPushforwardVec zMin zMax N c γ (w₁ + w₂) =
      catProjPushforwardVec zMin zMax N c γ w₁ + catProjPushforwardVec zMin zMax N c γ w₂ := by
  ext j; simp only [Pi.add_apply, catProjPushforwardVec_apply, add_mul, Finset.sum_add_distrib]

@[simp]
theorem catProjPushforwardVec_sub (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ) (w₁ w₂ : Fin N → ℝ) :
    catProjPushforwardVec zMin zMax N c γ (w₁ - w₂) =
      catProjPushforwardVec zMin zMax N c γ w₁ - catProjPushforwardVec zMin zMax N c γ w₂ := by
  ext j; simp only [Pi.sub_apply, catProjPushforwardVec_apply, sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem catProjPushforwardVec_smul (zMin zMax : ℝ) (N : ℕ) (c γ a : ℝ) (w : Fin N → ℝ) :
    catProjPushforwardVec zMin zMax N c γ (a • w) =
      a • catProjPushforwardVec zMin zMax N c γ w := by
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, catProjPushforwardVec_apply, mul_assoc, Finset.mul_sum]

theorem catProjPushforwardVec_sum {ι : Type*} (s : Finset ι) (zMin zMax : ℝ) (N : ℕ)
    (c γ : ℝ) (α : ι → ℝ) (w : ι → Fin N → ℝ) :
    catProjPushforwardVec zMin zMax N c γ (∑ k ∈ s, α k • w k) =
      ∑ k ∈ s, α k • catProjPushforwardVec zMin zMax N c γ (w k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, catProjPushforwardVec_add, catProjPushforwardVec_smul, ih,
        Finset.sum_insert ha]

theorem catProjPushforwardVec_nonneg (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ) {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) (j : Fin N) : 0 ≤ catProjPushforwardVec zMin zMax N c γ w j :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (gridProjPointWeight_nonneg _ _ _ _ _)

/-- Conservation of total signed mass under `catProjPushforwardVec` (`2 ≤ N`, `zMin < zMax`). -/
theorem sum_catProjPushforwardVec {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (c γ : ℝ) (w : Fin N → ℝ) :
    ∑ j : Fin N, catProjPushforwardVec zMin zMax N c γ w j = ∑ i : Fin N, w i := by
  simp_rw [catProjPushforwardVec_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_gridProjPointWeight_eq_one hN hz, mul_one]

theorem isWeightVec_catProjPushforwardVec {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (c γ : ℝ) {w : Fin N → ℝ} (hw : IsWeightVec w) :
    IsWeightVec (catProjPushforwardVec zMin zMax N c γ w) :=
  ⟨catProjPushforwardVec_nonneg zMin zMax N c γ hw.nonneg,
    (sum_catProjPushforwardVec hN hz c γ w).trans hw.sum_eq_one⟩

/-- `t`-step categorical projected pushforward chain
`Π_C(b_{c_0, γ})_# ∘ Π_C(b_{c_1, γ})_# ∘ ⋯ ∘ Π_C(b_{c_{t-1}, γ})_#` on `Fin N → ℝ`
(`root.tex:455, 1015`). -/
def catProjChainVec (zMin zMax : ℝ) (N : ℕ) (c : ℕ → ℝ) (γ : ℝ) :
    ℕ → (Fin N → ℝ) → (Fin N → ℝ)
  | 0, w => w
  | t + 1, w =>
      catProjPushforwardVec zMin zMax N (c 0) γ
        (catProjChainVec zMin zMax N (fun k ↦ c (k + 1)) γ t w)

@[simp]
lemma catProjChainVec_zero (zMin zMax : ℝ) (N : ℕ) (c : ℕ → ℝ) (γ : ℝ) (w : Fin N → ℝ) :
    catProjChainVec zMin zMax N c γ 0 w = w := by rfl

@[simp]
lemma catProjChainVec_succ (zMin zMax : ℝ) (N : ℕ) (c : ℕ → ℝ) (γ : ℝ) (t : ℕ)
    (w : Fin N → ℝ) :
    catProjChainVec zMin zMax N c γ (t + 1) w =
      catProjPushforwardVec zMin zMax N (c 0) γ
        (catProjChainVec zMin zMax N (fun k ↦ c (k + 1)) γ t w) := by rfl

@[simp]
theorem catProjChainVec_zero_vec (zMin zMax : ℝ) (N : ℕ) (c : ℕ → ℝ) (γ : ℝ) (t : ℕ) :
    catProjChainVec zMin zMax N c γ t 0 = 0 := by
  induction t generalizing c with | zero => rfl | succ t ih => simp [ih]

@[simp]
theorem catProjChainVec_add (zMin zMax : ℝ) (N : ℕ) (c : ℕ → ℝ) (γ : ℝ) (t : ℕ)
    (w₁ w₂ : Fin N → ℝ) :
    catProjChainVec zMin zMax N c γ t (w₁ + w₂) =
      catProjChainVec zMin zMax N c γ t w₁ + catProjChainVec zMin zMax N c γ t w₂ := by
  induction t generalizing c with | zero => rfl | succ t ih => simp [ih]

@[simp]
theorem catProjChainVec_sub (zMin zMax : ℝ) (N : ℕ) (c : ℕ → ℝ) (γ : ℝ) (t : ℕ)
    (w₁ w₂ : Fin N → ℝ) :
    catProjChainVec zMin zMax N c γ t (w₁ - w₂) =
      catProjChainVec zMin zMax N c γ t w₁ - catProjChainVec zMin zMax N c γ t w₂ := by
  induction t generalizing c with | zero => rfl | succ t ih => simp [ih]

@[simp]
theorem catProjChainVec_smul (zMin zMax : ℝ) (N : ℕ) (c : ℕ → ℝ) (γ : ℝ) (t : ℕ)
    (a : ℝ) (w : Fin N → ℝ) :
    catProjChainVec zMin zMax N c γ t (a • w) = a • catProjChainVec zMin zMax N c γ t w := by
  induction t generalizing c with | zero => rfl | succ t ih => simp [ih]

theorem catProjChainVec_sum {ι : Type*} (s : Finset ι) (zMin zMax : ℝ) (N : ℕ) (c : ℕ → ℝ)
    (γ : ℝ) (t : ℕ) (α : ι → ℝ) (w : ι → Fin N → ℝ) :
    catProjChainVec zMin zMax N c γ t (∑ k ∈ s, α k • w k) =
      ∑ k ∈ s, α k • catProjChainVec zMin zMax N c γ t (w k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a u ha ih =>
      rw [Finset.sum_insert ha, catProjChainVec_add, catProjChainVec_smul, ih,
        Finset.sum_insert ha]

theorem sum_catProjChainVec {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    (c : ℕ → ℝ) (γ : ℝ) (t : ℕ) (w : Fin N → ℝ) :
    ∑ j : Fin N, catProjChainVec zMin zMax N c γ t w j = ∑ i : Fin N, w i := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => rw [catProjChainVec_succ, sum_catProjPushforwardVec hN hz, ih]

theorem catProjChainVec_congr {zMin zMax : ℝ} {N : ℕ} (c₁ c₂ : ℕ → ℝ) (γ : ℝ) :
    ∀ (t : ℕ) (w : Fin N → ℝ), (∀ k < t, c₁ k = c₂ k) →
      catProjChainVec zMin zMax N c₁ γ t w = catProjChainVec zMin zMax N c₂ γ t w
  | 0, _, _ => rfl
  | t + 1, w, hc => by
      rw [catProjChainVec_succ, catProjChainVec_succ, hc 0 (Nat.zero_lt_succ t),
        catProjChainVec_congr (fun k ↦ c₁ (k + 1)) (fun k ↦ c₂ (k + 1)) γ t w
          fun k hk ↦ hc (k + 1) (Nat.succ_lt_succ hk)]

theorem gridProjMeasure_affinePushforward_finiteProbMeasure {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (c γ : ℝ) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    gridProjMeasure zMin zMax N
        (affinePushforward c γ (finiteProbMeasure (gridNode zMin zMax N) w)) =
      finiteProbMeasure (gridNode zMin zMax N) (catProjPushforwardVec zMin zMax N c γ w) := by
  rw [affinePushforward_def, map_finiteProbMeasure _ _ (measurable_affineBootstrap c γ),
    gridProjMeasure_finiteProbMeasure_eq_discreteProbProj hN hz _ hw, discreteProbProj_def,
    ← catProjPushforwardVec_eq_discreteProjWeights]

theorem catProj_affinePushforward_finiteProbMeasure {S A : Type u} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (c γ : ℝ) {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    catProj M N (affinePushforward c γ (finiteProbMeasure (gridNode M.zMin M.zMax N) w)) =
      finiteProbMeasure (gridNode M.zMin M.zMax N)
        (catProjPushforwardVec M.zMin M.zMax N c γ w) := by
  rw [catProj_apply]
  exact gridProjMeasure_affinePushforward_finiteProbMeasure hN hz c γ hw

theorem realDiscreteSignedMeasure_catProjPushforwardVec_eq_discreteSignedProj (zMin zMax : ℝ)
    (N : ℕ) (c γ : ℝ) (w : Fin N → ℝ) :
    realDiscreteSignedMeasure (gridNode zMin zMax N) (catProjPushforwardVec zMin zMax N c γ w) =
      discreteSignedProj (gridNode zMin zMax N) (gridProjPointWeight zMin zMax N)
        (affineBootstrap c γ ∘ gridNode zMin zMax N) w := by
  rw [catProjPushforwardVec_eq_discreteProjWeights, discreteSignedProj_def]

/-- **Categorical projected pushforward gradient commutation**
(`prop: projected pushforward props`): differentiating `Π_C (b_{c, γ})_# η_θ` commutes with
`catProjPushforwardVec`. -/
theorem hasMeasureGrad_catProjPushforward {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ) {p : Θ → Fin N → ℝ} {dp : Fin N → Θ →L[ℝ] ℝ}
    {θ₀ : Θ} (hp_nn : ∀ θ i, 0 ≤ p θ i)
    (hp_deriv : ∀ i, HasFDerivAt (fun θ ↦ p θ i) (dp i) θ₀) :
    HasMeasureGrad
      (fun θ ↦ finiteProbMeasure (gridNode zMin zMax N)
        (catProjPushforwardVec zMin zMax N c γ (p θ)))
      (fun v ↦ realDiscreteSignedMeasure (gridNode zMin zMax N)
        (catProjPushforwardVec zMin zMax N c γ (fun i ↦ dp i v))) θ₀ := by
  have heq1 : (fun θ ↦ finiteProbMeasure (gridNode zMin zMax N)
        (catProjPushforwardVec zMin zMax N c γ (p θ))) =
      fun θ ↦ discreteProbProj (gridNode zMin zMax N) (gridProjPointWeight zMin zMax N)
        (affineBootstrap c γ ∘ gridNode zMin zMax N) (p θ) := by
    funext θ; simp only [discreteProbProj_def, catProjPushforwardVec_eq_discreteProjWeights]
  have heq2 : (fun v ↦ realDiscreteSignedMeasure (gridNode zMin zMax N)
        (catProjPushforwardVec zMin zMax N c γ (fun i ↦ dp i v))) =
      fun v ↦ discreteSignedProj (gridNode zMin zMax N) (gridProjPointWeight zMin zMax N)
        (affineBootstrap c γ ∘ gridNode zMin zMax N) (fun i ↦ dp i v) := by
    funext v; exact realDiscreteSignedMeasure_catProjPushforwardVec_eq_discreteSignedProj ..
  rw [heq1, heq2]
  exact hasMeasureGrad_discreteProbProjPushforward c γ (gridNode zMin zMax N)
    (gridProjPointWeight zMin zMax N) (gridNode zMin zMax N) hp_nn
    (gridProjPointWeight_nonneg zMin zMax N) hp_deriv

theorem hasFDerivAt_catProjPushforwardVec {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ) {p : Θ → Fin N → ℝ} {dp : Fin N → Θ →L[ℝ] ℝ}
    {θ₀ : Θ} (hp_deriv : ∀ i, HasFDerivAt (fun θ ↦ p θ i) (dp i) θ₀) (j : Fin N) :
    HasFDerivAt (fun θ ↦ catProjPushforwardVec zMin zMax N c γ (p θ) j)
      (∑ i : Fin N,
        gridProjPointWeight zMin zMax N (c + γ * gridNode zMin zMax N i) j • dp i) θ₀ :=
  HasFDerivAt.fun_sum fun i _ ↦ (hp_deriv i).mul_const _

lemma catProjPushforwardVec_fderiv_apply {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (zMin zMax : ℝ) (N : ℕ) (c γ : ℝ) (dp : Fin N → Θ →L[ℝ] ℝ) (j : Fin N) (v : Θ) :
    (∑ i : Fin N,
        gridProjPointWeight zMin zMax N (c + γ * gridNode zMin zMax N i) j • dp i) v =
      catProjPushforwardVec zMin zMax N c γ (fun i ↦ dp i v) j := by
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, catProjPushforwardVec_apply, mul_comm]

/-- Cumulative prefix-sum vector in `EuclideanSpace ℝ (Fin (N - 1))` measuring the Cramér norm
up to `gridSpacing zMin zMax N`. -/
def catPartialSumVec (N : ℕ) (w : Fin N → ℝ) : EuclideanSpace ℝ (Fin (N - 1)) :=
  WithLp.toLp 2 (fun k : Fin (N - 1) ↦ ∑ i : Fin N, if i.1 ≤ k.1 then w i else 0)

lemma catPartialSumVec_def (N : ℕ) (w : Fin N → ℝ) :
    catPartialSumVec N w =
      WithLp.toLp 2 (fun k : Fin (N - 1) ↦ ∑ i : Fin N, if i.1 ≤ k.1 then w i else 0) := by rfl

@[simp, grind =]
lemma catPartialSumVec_apply (N : ℕ) (w : Fin N → ℝ) (k : Fin (N - 1)) :
    (catPartialSumVec N w).ofLp k = ∑ i : Fin N, if i.1 ≤ k.1 then w i else 0 := by rfl

@[simp] theorem catPartialSumVec_zero (N : ℕ) : catPartialSumVec N 0 = 0 := by ext k; simp

@[simp] theorem catPartialSumVec_add (N : ℕ) (w₁ w₂ : Fin N → ℝ) :
    catPartialSumVec N (w₁ + w₂) = catPartialSumVec N w₁ + catPartialSumVec N w₂ := by
  ext k; simp only [PiLp.add_apply, catPartialSumVec_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

@[simp] theorem catPartialSumVec_sub (N : ℕ) (w₁ w₂ : Fin N → ℝ) :
    catPartialSumVec N (w₁ - w₂) = catPartialSumVec N w₁ - catPartialSumVec N w₂ := by
  ext k; simp only [PiLp.sub_apply, catPartialSumVec_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

@[simp] theorem catPartialSumVec_smul (N : ℕ) (a : ℝ) (w : Fin N → ℝ) :
    catPartialSumVec N (a • w) = a • catPartialSumVec N w := by
  ext k
  simp only [PiLp.smul_apply, smul_eq_mul, catPartialSumVec_apply, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

theorem catPartialSumVec_sum {ι : Type*} (s : Finset ι) (N : ℕ) (α : ι → ℝ) (w : ι → Fin N → ℝ) :
    catPartialSumVec N (∑ k ∈ s, α k • w k) = ∑ k ∈ s, α k • catPartialSumVec N (w k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, catPartialSumVec_add, catPartialSumVec_smul, ih,
        Finset.sum_insert ha]

/-- Coordinate bound `|w i| ≤ 2 * ‖catPartialSumVec N w‖` on zero-sum vectors `∑ i, w i = 0`. -/
theorem abs_le_two_mul_norm_catPartialSumVec {N : ℕ} {w : Fin N → ℝ} (hw : ∑ i : Fin N, w i = 0)
    (i : Fin N) : |w i| ≤ 2 * ‖catPartialSumVec N w‖ := by
  have hi_lt : i.1 < N := i.isLt
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have hN1 : N = 1 := by omega
    subst hN1
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    have h0 : ∑ j : Fin 1, w j = w 0 := Fin.sum_univ_one w
    rw [h0] at hw
    simp [hw]
  · have hk : ∀ k : Fin (N - 1),
        |∑ j : Fin N, if j.1 ≤ k.1 then w j else 0| ≤ ‖catPartialSumVec N w‖ := fun k ↦ by
      simpa only [catPartialSumVec_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (catPartialSumVec N w) k
    by_cases hi0 : i.1 = 0
    · let k0 : Fin (N - 1) := ⟨0, by omega⟩
      have heq : (∑ j : Fin N, if j.1 ≤ k0.1 then w j else 0) = w i := by
        rw [Finset.sum_eq_single i]
        · simp [k0, hi0]
        · intro j _ hj; have : j.1 ≠ 0 := fun h ↦ hj (Fin.ext (by omega)); simp [k0, this]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      linarith [heq ▸ hk k0, norm_nonneg (catPartialSumVec N w)]
    · by_cases hil : i.1 + 1 = N
      · let kl : Fin (N - 1) := ⟨N - 2, by omega⟩
        have htail : ∑ j ∈ Finset.univ.erase i, (if j.1 ≤ kl.1 then w j else 0) =
            ∑ j ∈ Finset.univ.erase i, w j := Finset.sum_congr rfl fun j hj ↦ by
          have hji : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
          have hj_lt : j.1 < N := j.isLt
          have hle : j.1 ≤ kl.1 := by dsimp [kl]; omega
          simp [hle]
        have h0 : (if i.1 ≤ kl.1 then w i else 0) = 0 := by
          have : ¬ i.1 ≤ kl.1 := by dsimp [kl]; omega
          simp [this]
        have hsum_erase : (∑ j : Fin N, if j.1 ≤ kl.1 then w j else 0) =
            ∑ j ∈ Finset.univ.erase i, w j := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j.1 ≤ kl.1 then w j else 0)
            (Finset.mem_univ i), h0, zero_add, htail]
        have htot : w i + ∑ j ∈ Finset.univ.erase i, w j = ∑ j : Fin N, w j :=
          Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
        have hneg : w i = -(∑ j : Fin N, if j.1 ≤ kl.1 then w j else 0) := by linarith
        rw [hneg, abs_neg]; linarith [hk kl, norm_nonneg (catPartialSumVec N w)]
      · let k1 : Fin (N - 1) := ⟨i.1, by omega⟩
        let k0 : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
        have hdiff : w i = (∑ j : Fin N, if j.1 ≤ k1.1 then w j else 0) -
            (∑ j : Fin N, if j.1 ≤ k0.1 then w j else 0) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · have h1 : i.1 ≤ k1.1 := by dsimp [k1]; omega
            have h0 : ¬ i.1 ≤ k0.1 := by dsimp [k0]; omega
            simp [h1, h0]
          · intro j _ hj; have : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
            by_cases hle : j.1 ≤ i.1 - 1
            · have h1 : j.1 ≤ k1.1 := by dsimp [k1]; omega
              have h0 : j.1 ≤ k0.1 := by dsimp [k0]; omega
              simp [h1, h0]
            · have h1 : ¬ j.1 ≤ k1.1 := by dsimp [k1]; omega
              have h0 : ¬ j.1 ≤ k0.1 := by dsimp [k0]; omega
              simp [h1, h0]
          · exact fun hm ↦ absurd (Finset.mem_univ _) hm
        rw [hdiff]; exact (abs_sub _ _).trans (by linarith [hk k1, hk k0])

/-- Upper bound `‖catPartialSumVec N w‖ ≤ √(N - 1) * ∑ i, |w i|`. -/
theorem norm_catPartialSumVec_le (N : ℕ) (w : Fin N → ℝ) :
    ‖catPartialSumVec N w‖ ≤ Real.sqrt (N - 1 : ℕ) * ∑ i : Fin N, |w i| := by
  have hS : 0 ≤ ∑ i : Fin N, |w i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ‖catPartialSumVec N w‖ ^ 2 ≤ ((N - 1 : ℕ) : ℝ) * (∑ i : Fin N, |w i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin (N - 1), ‖(catPartialSumVec N w).ofLp k‖ ^ 2
        ≤ ∑ _k : Fin (N - 1), (∑ i : Fin N, |w i|) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [Real.norm_eq_abs, sq_abs, catPartialSumVec_apply,
            ← sq_abs (∑ i : Fin N, if i.1 ≤ k.1 then w i else 0)]
          have hle : |∑ i : Fin N, if i.1 ≤ k.1 then w i else 0| ≤ ∑ i : Fin N, |w i| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp)
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = ((N - 1 : ℕ) : ℝ) * (∑ i : Fin N, |w i|) ^ 2 := by simp [nsmul_eq_mul]
  calc ‖catPartialSumVec N w‖
      = Real.sqrt (‖catPartialSumVec N w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((N - 1 : ℕ) : ℝ) * (∑ i : Fin N, |w i|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (N - 1 : ℕ) * ∑ i : Fin N, |w i| := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hS]

private lemma cdf_finiteProbMeasure_gridNode_eq_sum {zMin zMax : ℝ} {N : ℕ} {w : Fin N → ℝ}
    (hw : IsWeightVec w) (x : ℝ) :
    cdf (finiteProbMeasure (gridNode zMin zMax N) w) x =
      ∑ i : Fin N, if gridNode zMin zMax N i ≤ x then w i else 0 := by
  have := isProbabilityMeasure_finiteProbMeasure (gridNode zMin zMax N) hw
  have hne : ∀ i : Fin N, ENNReal.ofReal (w i) *
      (Iic x).indicator 1 (gridNode zMin zMax N i) ≠ ⊤ := fun i ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [Set.indicator_apply]; split_ifs <;> simp)
  rw [cdf_eq_real, measureReal_def, finiteProbMeasure_apply _ _ measurableSet_Iic,
    ENNReal.toReal_sum fun i _ ↦ hne i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw.nonneg i), Set.indicator_apply]
  simp only [Pi.one_apply, Set.mem_Iic, gridNode_apply]
  split_ifs <;> simp

/-- Exact formula expressing `cramerDistSq` between grid-supported probability distributions in
terms of `catPartialSumVec`. -/
theorem cramerDistSq_finiteProbMeasure_gridNode_eq {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {p q : Fin N → ℝ} (hp : IsWeightVec p) (hq : IsWeightVec q) :
    cramerDistSq (finiteProbMeasure (gridNode zMin zMax N) p)
        (finiteProbMeasure (gridNode zMin zMax N) q) =
      gridSpacing zMin zMax N * ‖catPartialSumVec N (p - q)‖ ^ 2 := by
  let z := gridNode zMin zMax N
  let μ := finiteProbMeasure z p; let ν := finiteProbMeasure z q
  have := isProbabilityMeasure_finiteProbMeasure z hp
  have := isProbabilityMeasure_finiteProbMeasure z hq
  have hsupp : ∀ {w : Fin N → ℝ}, finiteProbMeasure z w (Icc zMin zMax)ᶜ = 0 := fun {w} ↦ by
    rw [finiteProbMeasure_apply_of_measurableSingletonClass]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (gridNode_mem_Icc hN hz.le i)),
        mul_zero]
  let a : ℕ → ℝ := fun k ↦ zMin + (k : ℝ) * gridSpacing zMin zMax N
  have hint : ∀ k < N - 1, IntervalIntegrable (fun x ↦ (cdf μ x - cdf ν x) ^ 2) volume
      (a k) (a (k + 1)) := fun k _ ↦
    IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
      (((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable).pow_const
        2).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_one, sq_le_one_iff_abs_le_one,
          abs_sub_le_iff]
        exact ⟨by linarith [cdf_le_one μ t, cdf_nonneg ν t],
          by linarith [cdf_le_one ν t, cdf_nonneg μ t]⟩)
  have hpart := (intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N - 1) hint).symm
  rw [show a 0 = zMin by simp [a],
    show a (N - 1) = zMax by simpa [a, gridNode_apply] using gridNode_last zMin zMax hN] at hpart
  rw [cramerDistSq_eq_intervalIntegral hsupp hsupp, hpart, ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ k : Fin (N - 1),
      (∫ x in a k.1..a (k.1 + 1), (cdf μ x - cdf ν x) ^ 2) =
      gridSpacing zMin zMax N * ‖(catPartialSumVec N (p - q)).ofLp k‖ ^ 2 := fun k ↦ by
    have hk_lt : k.1 < N - 1 := k.isLt
    have hkN : k.1 + 1 < N := by omega
    have ha0 : a k.1 = gridNode zMin zMax N ⟨k.1, by omega⟩ := by simp [a, gridNode_apply]
    have ha1 : a (k.1 + 1) = gridNode zMin zMax N ⟨k.1 + 1, hkN⟩ := by
      simp [a, gridNode_apply]
    have hstep : a (k.1 + 1) - a k.1 = gridSpacing zMin zMax N := by
      have := gridNode_succ zMin zMax hkN; linarith
    have hle : a k.1 ≤ a (k.1 + 1) := by linarith [gridSpacing_pos hN hz]
    have hIoo : ∀ x ∈ Ioo (a k.1) (a (k.1 + 1)),
        (cdf μ x - cdf ν x) ^ 2 = ((catPartialSumVec N (p - q)).ofLp k) ^ 2 := fun x hx ↦ by
      have hmono := strictMono_gridNode hN hz
      have hiff : ∀ i : Fin N, (gridNode zMin zMax N i ≤ x ↔ i.1 ≤ k.1) := fun i ↦
        ⟨fun hix ↦ by_contra fun hik ↦ by
          have h1 : gridNode zMin zMax N ⟨k.1 + 1, hkN⟩ ≤ gridNode zMin zMax N i :=
            hmono.monotone (Fin.le_def.2 (by dsimp; omega))
          linarith [hx.2, ha1, h1],
         fun hik ↦ (hmono.monotone (Fin.le_def.2 hik)).trans (ha0 ▸ hx.1.le)⟩
      rw [cdf_finiteProbMeasure_gridNode_eq_sum hp x, cdf_finiteProbMeasure_gridNode_eq_sum hq x,
        ← Finset.sum_sub_distrib, catPartialSumVec_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 ≤ k.1
      · have hgx : gridNode zMin zMax N i ≤ x := (hiff i).2 hi
        simp only [hgx, ↓reduceIte, hi, Pi.sub_apply]
      · have hgx : ¬ gridNode zMin zMax N i ≤ x := mt (hiff i).1 hi
        simp only [hgx, ↓reduceIte, hi, sub_zero]
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hIoo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, smul_eq_mul,
      hstep, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]

theorem cramerDist_finiteProbMeasure_gridNode_eq {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {p q : Fin N → ℝ} (hp : IsWeightVec p) (hq : IsWeightVec q) :
    cramerDist (finiteProbMeasure (gridNode zMin zMax N) p)
        (finiteProbMeasure (gridNode zMin zMax N) q) =
      Real.sqrt (gridSpacing zMin zMax N) * ‖catPartialSumVec N (p - q)‖ := by
  rw [cramerDist_def, cramerDistSq_finiteProbMeasure_gridNode_eq hN hz hp hq,
    Real.sqrt_mul (gridSpacing_pos hN hz).le, Real.sqrt_sq (norm_nonneg _)]

/-- **Cramér-norm $\sqrt{\gamma}$-contraction of `catProjPushforwardVec`** on any zero-sum vector
`∑ i, w i = 0` (`2 ≤ N`, `zMin < zMax`, `0 ≤ γ`). -/
theorem norm_catPartialSumVec_catProjPushforwardVec_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {w : Fin N → ℝ}
    (hw : ∑ i : Fin N, w i = 0) :
    ‖catPartialSumVec N (catProjPushforwardVec zMin zMax N c γ w)‖ ≤
      Real.sqrt γ * ‖catPartialSumVec N w‖ := by
  let wp : Fin N → ℝ := fun i ↦ max (w i) 0
  let wn : Fin N → ℝ := fun i ↦ max (-w i) 0
  have hwp_nn : ∀ i, 0 ≤ wp i := fun i ↦ le_max_right _ _
  have hwn_nn : ∀ i, 0 ≤ wn i := fun i ↦ le_max_right _ _
  have hsplit : w = wp - wn := by
    ext i; dsimp [wp, wn]; rcases le_total 0 (w i) with h | h <;> simp [h]
  have hsum_eq : ∑ i : Fin N, wp i = ∑ i : Fin N, wn i := by
    have hfun : (fun i : Fin N ↦ wp i - wn i) = w := funext fun i ↦ (congrFun hsplit i).symm
    have hz' : ∑ i : Fin N, (wp i - wn i) = 0 := by rwa [hfun]
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at hz'
  set M : ℝ := ∑ i : Fin N, wp i
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hwp_nn i
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · have hw0 : w = 0 := by
      rw [hsplit]; ext i
      have h1 := le_antisymm ((Finset.single_le_sum (fun j _ ↦ hwp_nn j)
        (Finset.mem_univ i)).trans hM0.symm.le) (hwp_nn i)
      have h2 := le_antisymm ((Finset.single_le_sum (fun j _ ↦ hwn_nn j)
        (Finset.mem_univ i)).trans (by rw [← hsum_eq, ← hM0])) (hwn_nn i)
      simp [h1, h2]
    simp [hw0]
  · let p : Fin N → ℝ := fun i ↦ wp i / M; let q : Fin N → ℝ := fun i ↦ wn i / M
    have hp : IsWeightVec p := ⟨fun i ↦ div_nonneg (hwp_nn i) hM_nn,
      by simp_rw [p, ← Finset.sum_div]; exact div_self hMpos.ne'⟩
    have hq : IsWeightVec q := ⟨fun i ↦ div_nonneg (hwn_nn i) hM_nn,
      by simp_rw [q, ← Finset.sum_div, ← hsum_eq]; exact div_self hMpos.ne'⟩
    have hw_eq : w = M • (p - q) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, p, q, hsplit]
      field_simp [hMpos.ne']
    let z := gridNode zMin zMax N
    let μ := finiteProbMeasure z p; let ν := finiteProbMeasure z q
    have := isProbabilityMeasure_finiteProbMeasure z hp
    have := isProbabilityMeasure_finiteProbMeasure z hq
    have := isProbabilityMeasure_affinePushforward c γ μ
    have := isProbabilityMeasure_affinePushforward c γ ν
    have haff_supp : ∀ {r : Fin N → ℝ},
        affinePushforward c γ (finiteProbMeasure z r)
          (Icc (min (c + γ * zMin) (c + γ * zMax)) (max (c + γ * zMin) (c + γ * zMax)))ᶜ = 0 :=
      fun {r} ↦ by
        rw [affinePushforward_def,
          Measure.map_apply (measurable_affineBootstrap c γ) measurableSet_Icc.compl]
        refine measure_mono_null (t := (Icc zMin zMax)ᶜ) (fun y hy hyIcc ↦ hy ⟨?_, ?_⟩) ?_
        · exact (min_le_left _ _).trans (by
            rw [affineBootstrap_apply]; linarith [mul_le_mul_of_nonneg_left hyIcc.1 hγ])
        · exact (le_max_right _ _).trans' (by
            rw [affineBootstrap_apply]; linarith [mul_le_mul_of_nonneg_left hyIcc.2 hγ])
        · rw [finiteProbMeasure_apply_of_measurableSingletonClass]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (gridNode_mem_Icc hN hz.le i)),
              mul_zero]
    have hproj_le := cramerDist_gridProjMeasure_le hN hz
      (integrable_cdf_sub_sq_of_compl_Icc_eq_zero (haff_supp (r := p)) (haff_supp (r := q)))
    rw [gridProjMeasure_affinePushforward_finiteProbMeasure hN hz c γ hp.nonneg,
      gridProjMeasure_affinePushforward_finiteProbMeasure hN hz c γ hq.nonneg,
      cramerDist_finiteProbMeasure_gridNode_eq hN hz
        (isWeightVec_catProjPushforwardVec hN hz c γ hp)
        (isWeightVec_catProjPushforwardVec hN hz c γ hq),
      affinePushforward_def, affinePushforward_def,
      show affineBootstrap c γ = fun z ↦ c + γ * z from funext (affineBootstrap_apply c γ),
      cramerDist_map_affine μ ν c hγ, cramerDist_finiteProbMeasure_gridNode_eq hN hz hp hq]
      at hproj_le
    have hsp_pos : 0 < Real.sqrt (gridSpacing zMin zMax N) :=
      Real.sqrt_pos.2 (gridSpacing_pos hN hz)
    have hnorm_pq : ‖catPartialSumVec N (catProjPushforwardVec zMin zMax N c γ (p - q))‖ ≤
        Real.sqrt γ * ‖catPartialSumVec N (p - q)‖ := by
      rw [catProjPushforwardVec_sub]
      exact (mul_le_mul_iff_right₀ hsp_pos).1 (by linarith)
    rw [hw_eq, catProjPushforwardVec_smul, catPartialSumVec_smul, catPartialSumVec_smul,
      norm_smul, norm_smul, Real.norm_of_nonneg hM_nn]
    nlinarith

/-- Iterated `t`-step Cramér-norm contraction of `catProjChainVec` on zero-sum vectors. -/
theorem norm_catPartialSumVec_catProjChainVec_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (c : ℕ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) {w : Fin N → ℝ}
    (hw : ∑ i : Fin N, w i = 0) :
    ‖catPartialSumVec N (catProjChainVec zMin zMax N c γ t w)‖ ≤
      Real.sqrt γ ^ t * ‖catPartialSumVec N w‖ := by
  induction t generalizing c with
  | zero => simp
  | succ t ih =>
      rw [catProjChainVec_succ]
      have hsum : ∑ i : Fin N, catProjChainVec zMin zMax N (fun k ↦ c (k + 1)) γ t w i = 0 :=
        (sum_catProjChainVec hN hz (fun k ↦ c (k + 1)) γ t w).trans hw
      have h1 := norm_catPartialSumVec_catProjPushforwardVec_le hN hz (c 0) hγ hsum
      calc ‖catPartialSumVec N (catProjPushforwardVec zMin zMax N (c 0) γ
              (catProjChainVec zMin zMax N (fun k ↦ c (k + 1)) γ t w))‖
          ≤ Real.sqrt γ * ‖catPartialSumVec N
              (catProjChainVec zMin zMax N (fun k ↦ c (k + 1)) γ t w)‖ := h1
        _ ≤ Real.sqrt γ * (Real.sqrt γ ^ t * ‖catPartialSumVec N w‖) :=
            mul_le_mul_of_nonneg_left (ih (fun k ↦ c (k + 1))) (Real.sqrt_nonneg _)
        _ = Real.sqrt γ ^ (t + 1) * ‖catPartialSumVec N w‖ := by rw [pow_succ']; ring

end CatProjPushforward

/-! ### 2. Categorical Policy Gradient Theorem (`theorem:CatPolicyGrad`) -/

section CategoricalPolicyGradient

variable {Θ : Type v} {S A : Type u}

/-- Bellman probability-vector identity for `catActionProbs` (`lemma:ProjDistBellmanEquation`). -/
theorem catActionProbs_eq_sum_catProjPushforwardVec [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (π₀ : S → PMF A)
    (s : S) (a : A) :
    catActionProbs M N π₀ s a =
      ∑ s' : S, (M.trans s a s').toReal •
        catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma
          (catStateProbs M N π₀ s') := by
  ext j
  have hbell := congrArg (fun ν : Measure ℝ ↦ (ν {gridNode M.zMin M.zMax N j}).toReal)
    (catActionReturnMeasure_eq_sum_catProj_affinePushforward M hN hz π₀ s a)
  rw [← catActionProbs_apply] at hbell
  rw [hbell, sum_apply]
  have hterm : ∀ s' : S,
      (M.trans s a s' • catProj M N (affinePushforward (M.cost s a) M.gamma
        (catStateReturnMeasure M N π₀ s'))) {gridNode M.zMin M.zMax N j} =
      ENNReal.ofReal ((M.trans s a s').toReal *
        catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma
          (catStateProbs M N π₀ s') j) := fun s' ↦ by
    rw [smul_apply, smul_eq_mul, catStateReturnMeasure_eq_finiteProbMeasure M hN hz π₀ s',
      catProj_affinePushforward_finiteProbMeasure M hN hz (M.cost s a) M.gamma
        (catStateProbs_nonneg M N π₀ s'),
      finiteProbMeasure_apply_of_measurableSingletonClass]
    conv_lhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (M.trans s a) s')]
    have hsum : (∑ i : Fin N, ENNReal.ofReal
          (catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma
            (catStateProbs M N π₀ s') i) *
          ({gridNode M.zMin M.zMax N j} : Set ℝ).indicator 1 (gridNode M.zMin M.zMax N i)) =
        ENNReal.ofReal (catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma
          (catStateProbs M N π₀ s') j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hnot : gridNode M.zMin M.zMax N i ∉ ({gridNode M.zMin M.zMax N j} : Set ℝ) :=
          fun h ↦ hij ((strictMono_gridNode hN hz).injective h)
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hsum, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (catProjPushforwardVec_nonneg M.zMin M.zMax N (M.cost s a) M.gamma
      (catStateProbs_nonneg M N π₀ s') j),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (catProjPushforwardVec_nonneg M.zMin M.zMax N (M.cost s a) M.gamma
        (catStateProbs_nonneg M N π₀ s') j))]
  simp [Finset.sum_apply, smul_eq_mul]

/-- Categorical state policy-gradient vector
`g_{N,∞}(s) = ∑ a, ∇_θ π_{θ₀}(a ∣ s) • η_{N,∞}^{(s, a)}` in direction `v : Θ`. -/
def catStateGradVec [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ)
    (θ₀ v : Θ) (s : S) : Fin N → ℝ :=
  fun i ↦ ∑ a : A, dπ s a v * catActionProbs M N (π.policy θ₀) s a i

lemma catStateGradVec_def [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ)
    (θ₀ v : Θ) (s : S) :
    catStateGradVec M N π dπ θ₀ v s =
      fun i ↦ ∑ a : A, dπ s a v * catActionProbs M N (π.policy θ₀) s a i := by rfl

@[simp, grind =]
lemma catStateGradVec_apply [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ)
    (θ₀ v : Θ) (s : S) (i : Fin N) :
    catStateGradVec M N π dπ θ₀ v s i =
      ∑ a : A, dπ s a v * catActionProbs M N (π.policy θ₀) s a i := by rfl

/-- Signed-measure form of `catStateGradVec`. -/
def catStateSignedGradTerm [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ)
    (θ₀ v : Θ) (s : S) : SignedMeasure ℝ :=
  realDiscreteSignedMeasure (gridNode M.zMin M.zMax N) (catStateGradVec M N π dπ θ₀ v s)

lemma catStateSignedGradTerm_def [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ)
    (θ₀ v : Θ) (s : S) :
    catStateSignedGradTerm M N π dπ θ₀ v s =
      realDiscreteSignedMeasure (gridNode M.zMin M.zMax N)
        (catStateGradVec M N π dπ θ₀ v s) := by rfl

private lemma sum_fderiv_policy_prob_eq_zero_cat [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype A] {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ} {s : S}
    (hdπ : ∀ a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) :
    ∑ a : A, dπ s a = 0 := by
  have hsum : HasFDerivAt (fun θ ↦ ∑ a : A, π.prob θ s a) (∑ a : A, dπ s a) θ₀ :=
    HasFDerivAt.fun_sum fun a _ ↦ hdπ a
  rw [show (fun θ ↦ ∑ a : A, π.prob θ s a) = fun _ ↦ (1 : ℝ) from
    funext fun θ ↦ π.sum_prob_eq_one θ s] at hsum
  exact hsum.unique (hasFDerivAt_const (1 : ℝ) θ₀)

theorem sum_catStateGradVec_eq_zero [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A}
    {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ} (v : Θ) {s : S}
    (hdπ : ∀ a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) :
    ∑ i : Fin N, catStateGradVec M N π dπ θ₀ v s i = 0 := by
  simp_rw [catStateGradVec_apply]; rw [Finset.sum_comm]
  have h1 : ∀ a : A,
      ∑ i : Fin N, dπ s a v * catActionProbs M N (π.policy θ₀) s a i = dπ s a v := fun a ↦ by
    rw [← Finset.mul_sum, (isWeightVec_catActionProbs M hN hz (π.policy θ₀) s a).sum_eq_one,
      mul_one]
  simp_rw [h1]
  simpa only [FunLike.coe_sum, Finset.sum_apply, zero_apply] using
    congrArg (fun L : Θ →L[ℝ] ℝ ↦ L v) (sum_fderiv_policy_prob_eq_zero_cat hdπ)

theorem catStateSignedGradTerm_univ [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype S]
    [Fintype A] (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax)
    {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ} (v : Θ) {s : S}
    (hdπ : ∀ a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) :
    catStateSignedGradTerm M N π dπ θ₀ v s Set.univ = 0 := by
  rw [catStateSignedGradTerm_def, realDiscreteSignedMeasure_apply _ _ MeasurableSet.univ]
  simpa using sum_catStateGradVec_eq_zero M hN hz v hdπ

section OperatorsAndPrefix

variable [Fintype S] [Fintype A]

/-- One-step categorical Bellman linear operator on state-indexed `Fin N → ℝ` vectors. -/
def catBellmanVecOp (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (u : S → Fin N → ℝ) (s : S) : Fin N → ℝ :=
  ∑ a : A, (π₀ s a).toReal • ∑ s' : S, (M.trans s a s').toReal •
    catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s')

@[simp, grind =]
lemma catBellmanVecOp_apply (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (u : S → Fin N → ℝ) (s : S) (j : Fin N) :
    catBellmanVecOp M N π₀ u s j =
      ∑ a : A, (π₀ s a).toReal * ∑ s' : S, (M.trans s a s').toReal *
        catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s') j := by
  simp [catBellmanVecOp, Finset.sum_apply, smul_eq_mul]

lemma catStateProbs_eq_catBellmanVecOp (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π₀ : S → PMF A) (s : S) :
    catStateProbs M N π₀ s = catBellmanVecOp M N π₀ (catStateProbs M N π₀) s := by
  ext j; rw [catStateProbs_eq_sum, catBellmanVecOp_apply]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg ((π₀ s a).toReal * ·) ?_
  simpa [Finset.sum_apply, smul_eq_mul] using
    congrFun (catActionProbs_eq_sum_catProjPushforwardVec M hN hz π₀ s a) j

lemma sum_catBellmanVecOp_eq_zero (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π₀ : S → PMF A) {u : S → Fin N → ℝ}
    (hu : ∀ s, ∑ j : Fin N, u s j = 0) (s : S) :
    ∑ j : Fin N, catBellmanVecOp M N π₀ u s j = 0 := by
  simp_rw [catBellmanVecOp_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s' _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_catProjPushforwardVec hN hz, hu s', mul_zero,
    mul_zero]

lemma catBellmanVecOp_add (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (u₁ u₂ : S → Fin N → ℝ) (s : S) :
    catBellmanVecOp M N π₀ (fun s' ↦ u₁ s' + u₂ s') s =
      catBellmanVecOp M N π₀ u₁ s + catBellmanVecOp M N π₀ u₂ s := by
  ext j
  simp only [Pi.add_apply, catBellmanVecOp_apply, catProjPushforwardVec_add, mul_add,
    Finset.sum_add_distrib]

lemma catBellmanVecOp_sub (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (u₁ u₂ : S → Fin N → ℝ) (s : S) :
    catBellmanVecOp M N π₀ (fun s' ↦ u₁ s' - u₂ s') s =
      catBellmanVecOp M N π₀ u₁ s - catBellmanVecOp M N π₀ u₂ s := by
  ext j
  simp only [Pi.sub_apply, catBellmanVecOp_apply, catProjPushforwardVec_sub, mul_sub,
    Finset.sum_sub_distrib]

/-- Supremum Cramér norm `sup_s ‖catPartialSumVec N (u s)‖` across states. -/
def cramerSupNorm [Nonempty S] (N : ℕ) (u : S → Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s : S ↦ ‖catPartialSumVec N (u s)‖

lemma cramerSupNorm_def [Nonempty S] (N : ℕ) (u : S → Fin N → ℝ) :
    cramerSupNorm N u =
      Finset.univ.sup' Finset.univ_nonempty fun s : S ↦ ‖catPartialSumVec N (u s)‖ := by rfl

lemma cramerSupNorm_le [Nonempty S] {N : ℕ} {u : S → Fin N → ℝ} {B : ℝ}
    (h : ∀ s, ‖catPartialSumVec N (u s)‖ ≤ B) : cramerSupNorm N u ≤ B :=
  Finset.sup'_le _ _ fun s _ ↦ h s

lemma cramerSupNorm_nonneg [Nonempty S] (N : ℕ) (u : S → Fin N → ℝ) :
    0 ≤ cramerSupNorm N u :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (fun s : S ↦ ‖catPartialSumVec N (u s)‖)
      (Finset.mem_univ (Classical.arbitrary S)))

lemma norm_catPartialSumVec_le_cramerSupNorm [Nonempty S] (N : ℕ) (u : S → Fin N → ℝ)
    (s : S) : ‖catPartialSumVec N (u s)‖ ≤ cramerSupNorm N u :=
  Finset.le_sup' (fun s' : S ↦ ‖catPartialSumVec N (u s')‖) (Finset.mem_univ s)

lemma cramerSupNorm_catBellmanVecOp_le [Nonempty S] (M : FiniteMDP S A) {N : ℕ}
    (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (π₀ : S → PMF A) {u : S → Fin N → ℝ}
    (hu : ∀ s, ∑ j : Fin N, u s j = 0) :
    cramerSupNorm N (catBellmanVecOp M N π₀ u) ≤ Real.sqrt M.gamma * cramerSupNorm N u := by
  refine Finset.sup'_le _ _ fun s _ ↦ ?_
  have hlin : catPartialSumVec N (catBellmanVecOp M N π₀ u s) =
      ∑ a : A, (π₀ s a).toReal • ∑ s' : S, (M.trans s a s').toReal •
        catPartialSumVec N (catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s')) :=
    by rw [catBellmanVecOp, catPartialSumVec_sum]
       exact Finset.sum_congr rfl fun a _ ↦ congrArg ((π₀ s a).toReal • ·) (catPartialSumVec_sum ..)
  rw [hlin]
  have hinner : ∀ a : A, ‖(π₀ s a).toReal • ∑ s' : S, (M.trans s a s').toReal •
      catPartialSumVec N
        (catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s'))‖ ≤
      (π₀ s a).toReal * (Real.sqrt M.gamma * cramerSupNorm N u) := fun a ↦ by
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc ‖∑ s' : S, (M.trans s a s').toReal • catPartialSumVec N
            (catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s'))‖
        ≤ ∑ s' : S, ‖(M.trans s a s').toReal • catPartialSumVec N
            (catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s'))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ s' : S, (M.trans s a s').toReal * (Real.sqrt M.gamma * cramerSupNorm N u) :=
          Finset.sum_le_sum fun s' _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left
              ((norm_catPartialSumVec_catProjPushforwardVec_le hN hz (M.cost s a)
                M.gamma_nonneg (hu s')).trans (mul_le_mul_of_nonneg_left
                  (norm_catPartialSumVec_le_cramerSupNorm N u s') (Real.sqrt_nonneg _)))
              ENNReal.toReal_nonneg
      _ = Real.sqrt M.gamma * cramerSupNorm N u := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (M.trans s a), one_mul]
  calc ‖∑ a : A, (π₀ s a).toReal • ∑ s' : S, (M.trans s a s').toReal •
          catPartialSumVec N
            (catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s'))‖
      ≤ ∑ a : A, ‖(π₀ s a).toReal • ∑ s' : S, (M.trans s a s').toReal •
          catPartialSumVec N
            (catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s'))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a : A, (π₀ s a).toReal * (Real.sqrt M.gamma * cramerSupNorm N u) :=
        Finset.sum_le_sum fun a _ ↦ hinner a
    _ = Real.sqrt M.gamma * cramerSupNorm N u := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (π₀ s), one_mul]

lemma cramerSupNorm_fixed_sub_le [Nonempty S] (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π₀ : S → PMF A) {u diff : S → Fin N → ℝ}
    (hu_zero : ∀ s, ∑ j : Fin N, u s j = 0)
    (hu_eq : ∀ s, u s = diff s + catBellmanVecOp M N π₀ u s) :
    cramerSupNorm N u ≤ (1 - Real.sqrt M.gamma)⁻¹ * cramerSupNorm N diff := by
  have hsqrt_lt : Real.sqrt M.gamma < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt M.gamma_nonneg M.gamma_lt_one
  have h1γ : 0 < 1 - Real.sqrt M.gamma := sub_pos.2 hsqrt_lt
  have htri : cramerSupNorm N u ≤
      cramerSupNorm N diff + cramerSupNorm N (catBellmanVecOp M N π₀ u) := by
    refine Finset.sup'_le _ _ fun s _ ↦ ?_
    rw [hu_eq s, catPartialSumVec_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_catPartialSumVec_le_cramerSupNorm N diff s)
      (norm_catPartialSumVec_le_cramerSupNorm N _ s))
  have hcon := cramerSupNorm_catBellmanVecOp_le M hN hz π₀ hu_zero
  have hmul := mul_le_mul_of_nonneg_left (show (1 - Real.sqrt M.gamma) * cramerSupNorm N u ≤
    cramerSupNorm N diff by linarith) (inv_nonneg.2 h1γ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul] at hmul

/-- Continuous linear Bellman operator on `S → Fin N → Θ →L[ℝ] ℝ`. -/
def catBellmanGradCLM [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (M : FiniteMDP S A) (N : ℕ)
    (π₀ : S → PMF A) (U : S → Fin N → Θ →L[ℝ] ℝ) (s : S) (j : Fin N) : Θ →L[ℝ] ℝ :=
  ∑ a : A, (π₀ s a).toReal • ∑ s' : S, (M.trans s a s').toReal •
    ∑ i : Fin N,
      gridProjPointWeight M.zMin M.zMax N (M.cost s a + M.gamma * gridNode M.zMin M.zMax N i) j •
        U s' i

@[simp]
lemma catBellmanGradCLM_apply [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (M : FiniteMDP S A)
    (N : ℕ) (π₀ : S → PMF A) (U : S → Fin N → Θ →L[ℝ] ℝ) (s : S) (j : Fin N) (v : Θ) :
    catBellmanGradCLM M N π₀ U s j v =
      catBellmanVecOp M N π₀ (fun s' i ↦ U s' i v) s j := by
  simp only [catBellmanGradCLM, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    catBellmanVecOp_apply, catProjPushforwardVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

lemma catBellmanGradCLM_iterate_apply [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A) (U : S → Fin N → Θ →L[ℝ] ℝ) :
    ∀ (t : ℕ) (s : S) (j : Fin N) (v : Θ),
      ((catBellmanGradCLM M N π₀)^[t] U) s j v =
        ((catBellmanVecOp M N π₀)^[t] (fun s' i ↦ U s' i v)) s j
  | 0, _, _, _ => rfl
  | t + 1, s, j, v => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', catBellmanGradCLM_apply]
      congr 1; funext s' i; exact catBellmanGradCLM_iterate_apply M N π₀ U t s' i v

/-- Local policy-gradient CLM `g_{N,∞}(s) = ∑ a, catActionProbs ... s a i • dπ s a`. -/
def catStateGradCLM [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (M : FiniteMDP S A) (N : ℕ)
    (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ : Θ) (s : S) (i : Fin N) :
    Θ →L[ℝ] ℝ :=
  ∑ a : A, catActionProbs M N (π.policy θ₀) s a i • dπ s a

@[simp]
lemma catStateGradCLM_apply [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (M : FiniteMDP S A) (N : ℕ)
    (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ : Θ) (s : S) (i : Fin N) (v : Θ) :
    catStateGradCLM M N π dπ θ₀ s i v = catStateGradVec M N π dπ θ₀ v s i := by
  simp only [catStateGradCLM, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    catStateGradVec_apply, mul_comm]

end OperatorsAndPrefix

section TrajectoryAndHistory

/-- Stage cost sequence `k ↦ c(s_k, a_k)` (zero for `k ≥ t`) extracted from `MDP.History S A t`.
-/
def catHistoryStageCost (c : S → A → ℝ) : ∀ {t : ℕ}, MDP.History S A t → ℕ → ℝ
  | 0, _ => fun _ ↦ 0
  | t + 1, (h, a, _) => fun k ↦
      if k < t then catHistoryStageCost c h k
      else if k = t then c (MDP.History.lastState (t := t) h) a else 0

@[simp]
lemma catHistoryStageCost_zero (c : S → A → ℝ) (h : MDP.History S A 0) (k : ℕ) :
    catHistoryStageCost c (t := 0) h k = 0 := by rfl

lemma catHistoryStageCost_succ (c : S → A → ℝ) {t : ℕ} (h : MDP.History S A t) (a : A)
    (s' : S) (k : ℕ) :
    catHistoryStageCost c (t := t + 1) (h, a, s') k =
      if k < t then catHistoryStageCost c h k else if k = t then c h.lastState a else 0 := by rfl

private def catPrependHist {S' A' : Type u} (s : S') (a : A') :
    ∀ {t : ℕ}, MDP.History S' A' t → MDP.History S' A' (t + 1)
  | 0, s' => (s, a, s')
  | _ + 1, (h, a', s'') => (catPrependHist s a h, a', s'')

private lemma lastState_catPrependHist {S' A' : Type u} (s : S') (a : A') :
    ∀ {t : ℕ} (h : MDP.History S' A' t), (catPrependHist s a h).lastState = h.lastState
  | 0, _ | _ + 1, (_, _, _) => rfl

private lemma catHistoryStageCost_prepend_zero (c : S → A → ℝ) (s : S) (a : A) :
    ∀ {t : ℕ} (h : MDP.History S A t), catHistoryStageCost c (catPrependHist s a h) 0 = c s a
  | 0, s' => (catHistoryStageCost_succ c (t := 0) s a s' 0).trans (by simp)
  | t + 1, (h, a', s'') => (catHistoryStageCost_succ c (t := t + 1)
      (catPrependHist s a (h : MDP.History S A t)) a' s'' 0).trans
      (by simp [catHistoryStageCost_prepend_zero c s a (h : MDP.History S A t)])

private lemma catHistoryStageCost_prepend_succ (c : S → A → ℝ) (s : S) (a : A) :
    ∀ {t : ℕ} (h : MDP.History S A t) (k : ℕ),
      catHistoryStageCost c (catPrependHist s a h) (k + 1) = catHistoryStageCost c h k
  | 0, s', k =>
      (catHistoryStageCost_succ c (t := 0) s a s' (k + 1)).trans
        (by simp [catHistoryStageCost_zero])
  | t + 1, (h, a', s''), k => by
      let h₀ : MDP.History S A t := h
      refine (catHistoryStageCost_succ c (t := t + 1) (catPrependHist s a h₀) a' s'' (k + 1)).trans
        (Eq.trans ?_ (catHistoryStageCost_succ c h₀ a' s'' k).symm)
      rcases lt_trichotomy k t with hlt | rfl | hgt
      · simp [hlt, Nat.succ_lt_succ hlt, catHistoryStageCost_prepend_succ c s a h₀ k]
      · simp [lastState_catPrependHist]
      · have : ¬ k + 1 < t + 1 ∧ ¬ k < t ∧ k ≠ t := by omega
        simp [this.1, this.2.1, this.2.2]

private lemma catHistoryStageCost_trajToHistory (c : S → A → ℝ) :
    ∀ {t : ℕ} (ω : ℕ → S × A) {k : ℕ}, k < t →
      catHistoryStageCost c (MDP.trajToHistory t ω) k = c (ω k).1 (ω k).2
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | t + 1, ω, k, hk => by
      rw [MDP.trajToHistory_succ]
      refine (catHistoryStageCost_succ c (MDP.trajToHistory t ω) (ω t).2 (ω (t + 1)).1 k).trans ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · simp [hlt, catHistoryStageCost_trajToHistory c ω hlt]
      · have hlast : (MDP.trajToHistory k ω).lastState = (ω k).1 := by cases k <;> rfl
        simp [hlast]

variable [Fintype S] [Fintype A]

/-- `t`-step iterated categorical Bellman operator `(catBellmanVecOp M N π₀)^[t] ν`. -/
def catExpectedSubTrajVec (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν : S → Fin N → ℝ) (t : ℕ) (s : S) : Fin N → ℝ :=
  ((catBellmanVecOp M N π₀)^[t] ν) s

lemma catExpectedSubTrajVec_def (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν : S → Fin N → ℝ) (t : ℕ) (s : S) :
    catExpectedSubTrajVec M N π₀ ν t s = ((catBellmanVecOp M N π₀)^[t] ν) s := by rfl

lemma catExpectedSubTrajVec_one (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν : S → Fin N → ℝ) (s : S) :
    catExpectedSubTrajVec M N π₀ ν 1 s = catBellmanVecOp M N π₀ ν s := by
  rw [catExpectedSubTrajVec_def, Function.iterate_one]

@[simp]
lemma catExpectedSubTrajVec_zero (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν : S → Fin N → ℝ) (s : S) : catExpectedSubTrajVec M N π₀ ν 0 s = ν s := by rfl

@[simp]
lemma catExpectedSubTrajVec_succ (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν : S → Fin N → ℝ) (t : ℕ) (s : S) :
    catExpectedSubTrajVec M N π₀ ν (t + 1) s =
      ∑ a : A, (π₀ s a).toReal • ∑ s' : S, (M.trans s a s').toReal •
        catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma
          (catExpectedSubTrajVec M N π₀ ν t s') := by
  rw [catExpectedSubTrajVec, Function.iterate_succ_apply']; rfl

lemma catExpectedSubTrajVec_add (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν₁ ν₂ : S → Fin N → ℝ) (t : ℕ) (s : S) :
    catExpectedSubTrajVec M N π₀ (fun x ↦ ν₁ x + ν₂ x) t s =
      catExpectedSubTrajVec M N π₀ ν₁ t s + catExpectedSubTrajVec M N π₀ ν₂ t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
      simp only [catExpectedSubTrajVec_succ, ih, catProjPushforwardVec_add, smul_add,
        Finset.sum_add_distrib]

lemma catExpectedSubTrajVec_shift (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν : S → Fin N → ℝ) (t : ℕ) (s : S) :
    catExpectedSubTrajVec M N π₀ (catExpectedSubTrajVec M N π₀ ν 1) t s =
      catExpectedSubTrajVec M N π₀ ν (t + 1) s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [catExpectedSubTrajVec_succ, ih]

/-- `MDP.prefixPMF`-weighted expectation of `catProjChainVec`. -/
def catPrefixExpectationVec (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν : S → Fin N → ℝ) (t : ℕ) (s₀ : S) : Fin N → ℝ :=
  ∑ h : MDP.History S A t,
    (MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀ t h).toReal •
      catProjChainVec M.zMin M.zMax N (catHistoryStageCost M.cost h) M.gamma t (ν h.lastState)

lemma catPrefixExpectationVec_def (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν : S → Fin N → ℝ) (t : ℕ) (s₀ : S) :
    catPrefixExpectationVec M N π₀ ν t s₀ = ∑ h : MDP.History S A t,
      (MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀ t h).toReal •
        catProjChainVec M.zMin M.zMax N (catHistoryStageCost M.cost h) M.gamma t
          (ν h.lastState) := by rfl

/-- Signed-measure form of `catPrefixExpectationVec`. -/
def catPrefixExpectationSigned (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν : S → Fin N → ℝ) (t : ℕ) (s₀ : S) : SignedMeasure ℝ :=
  realDiscreteSignedMeasure (gridNode M.zMin M.zMax N)
    (catPrefixExpectationVec M N π₀ ν t s₀)

lemma catPrefixExpectationSigned_eq_sum (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (ν : S → Fin N → ℝ) (t : ℕ) (s₀ : S) :
    catPrefixExpectationSigned M N π₀ ν t s₀ = ∑ h : MDP.History S A t,
      (MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀ t h).toReal •
        realDiscreteSignedMeasure (gridNode M.zMin M.zMax N)
          (catProjChainVec M.zMin M.zMax N (catHistoryStageCost M.cost h) M.gamma t
            (ν h.lastState)) := by
  rw [catPrefixExpectationSigned, catPrefixExpectationVec_def, realDiscreteSignedMeasure_sum]

private lemma catPrefixPMF_stationary_succ {S' A' : Type u} (P : S' → A' → PMF S')
    (π : S' → PMF A') (s : S') :
    ∀ T : ℕ, MDP.prefixPMF P (MDP.StationaryPolicy.toHistoryPolicy π) s (T + 1) =
      (π s).bind fun a ↦ (P s a).bind fun s' ↦
        (MDP.prefixPMF P (MDP.StationaryPolicy.toHistoryPolicy π) s' T).map
          (catPrependHist s a)
  | 0 => by
      let H := MDP.History S' A'; let πH := MDP.StationaryPolicy.toHistoryPolicy π
      refine (@PMF.pure_bind (H 0) (H 1) s fun h ↦ (πH 0 h).bind fun a ↦
        @PMF.map S' (H 1) (fun s' ↦ (h, a, s')) (P h.lastState a)).trans
        (congrArg (PMF.bind (π s)) (funext fun a ↦
          ((@PMF.bind_pure_comp S' (H 1) (fun s' ↦ ((s, a, s') : H 1)) (P s a)).symm.trans
            (congrArg (PMF.bind (P s a)) (funext fun s' ↦
              ((@PMF.bind_pure_comp (H 0) (H 1) (catPrependHist s a) (PMF.pure s')).trans
                (@PMF.pure_bind (H 0) (H 1) s' _)).symm)))))
  | T + 1 => by
      let H := MDP.History S' A'; let πH := MDP.StationaryPolicy.toHistoryPolicy π
      let step : ∀ t : ℕ, H t → PMF (H (t + 1)) := fun t h ↦ (πH t h).bind fun a' ↦
        @PMF.map S' (H (t + 1)) (fun s'' ↦ ((h, a', s'') : H (t + 1))) (P h.lastState a')
      change (MDP.prefixPMF P πH s (T + 1)).bind (step (T + 1)) = (π s).bind fun a ↦
        (P s a).bind fun s' ↦ @PMF.map (H (T + 1)) (H (T + 2)) (catPrependHist s a)
          ((MDP.prefixPMF P πH s' T).bind (step T))
      rw [catPrefixPMF_stationary_succ P π s T, @PMF.bind_bind A' (H (T + 1)) (H (T + 2))]
      refine congrArg (PMF.bind (π s)) (funext fun a ↦ ?_)
      rw [@PMF.bind_bind S' (H (T + 1)) (H (T + 2))]
      refine congrArg (PMF.bind (P s a)) (funext fun s' ↦ ?_)
      rw [@PMF.bind_map (H T) (H (T + 1)) (H (T + 2)),
        @PMF.map_bind (H T) (H (T + 1)) (H (T + 2))]
      refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
      have hπ1 : πH (T + 1) (catPrependHist s a h) = π h.lastState := by
        dsimp only [πH]; rw [MDP.StationaryPolicy.toHistoryPolicy_apply, lastState_catPrependHist]
      have hπ0 : πH T h = π h.lastState := MDP.StationaryPolicy.toHistoryPolicy_apply π T h
      have hls : (catPrependHist s a h).lastState = h.lastState := lastState_catPrependHist s a h
      change step (T + 1) (catPrependHist s a h) =
        @PMF.map (H (T + 1)) (H (T + 2)) (catPrependHist s a) (step T h)
      dsimp only [step]
      rw [hπ1, hπ0, hls, @PMF.map_bind A' (H (T + 1)) (H (T + 2))]
      exact congrArg (PMF.bind _) (funext fun a' ↦
        (@PMF.map_comp S' (H (T + 1)) (H (T + 2)) (fun s'' ↦ ((h, a', s'') : H (T + 1)))
          (P h.lastState a') (catPrependHist s a)).symm)

private lemma sum_toReal_bind_smul_cat {α β M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] [Module ℝ M] (p : PMF α) (q : α → PMF β) (F : β → M) :
    ∑ b : β, ((p.bind q) b).toReal • F b =
      ∑ a : α, (p a).toReal • ∑ b : β, (q a b).toReal • F b := by
  have hcoord : ∀ b : β, ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := by
    intro b; rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [hcoord, Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ ↦ mul_smul _ _ _

private lemma sum_toReal_map_smul_cat {α β M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] [Module ℝ M] (p : PMF α) (g : α → β) (F : β → M) :
    ∑ b : β, ((p.map g) b).toReal • F b = ∑ a : α, (p a).toReal • F (g a) := by
  classical
  rw [← PMF.bind_pure_comp, sum_toReal_bind_smul_cat]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg ((p a).toReal • ·) ?_
  simp [PMF.pure_apply, Function.comp_apply, apply_ite ENNReal.toReal]

/-- Equivalence between `catExpectedSubTrajVec` and `catPrefixExpectationVec`. -/
theorem catExpectedSubTrajVec_eq_catPrefixExpectationVec (M : FiniteMDP S A) (N : ℕ)
    (π₀ : S → PMF A) (ν : S → Fin N → ℝ) (t : ℕ) (s₀ : S) :
    catExpectedSubTrajVec M N π₀ ν t s₀ = catPrefixExpectationVec M N π₀ ν t s₀ := by
  induction t generalizing s₀ with
  | zero =>
      classical
      rw [catExpectedSubTrajVec_zero, catPrefixExpectationVec_def]
      let s₀' : MDP.History S A 0 := s₀
      have hp : ∀ h : MDP.History S A 0,
          MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀ 0 h =
            if h = s₀' then 1 else 0 := fun h ↦
        (congrArg (fun p : PMF S ↦ p (h : S))
          (MDP.prefixPMF_zero M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀)).trans
          (PMF.pure_apply s₀ (h : S))
      refine Eq.symm ((Finset.sum_eq_single s₀' (fun h _ hh ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_)
      · rw [hp h, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hh), ENNReal.toReal_zero, zero_smul]
      · rw [hp s₀', ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), ENNReal.toReal_one, one_smul,
          catProjChainVec_zero]; rfl
  | succ t ih =>
      rw [catExpectedSubTrajVec_succ, catPrefixExpectationVec_def,
        catPrefixPMF_stationary_succ M.trans π₀ s₀ t, sum_toReal_bind_smul_cat]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg ((π₀ s₀ a).toReal • ·) ?_
      rw [sum_toReal_bind_smul_cat]
      refine Finset.sum_congr rfl fun s₁ _ ↦ congrArg ((M.trans s₀ a s₁).toReal • ·) ?_
      rw [sum_toReal_map_smul_cat, ih s₁, catPrefixExpectationVec_def, catProjPushforwardVec_sum]
      refine Finset.sum_congr rfl fun h _ ↦ congrArg
        ((MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₁ t h).toReal • ·) ?_
      rw [lastState_catPrependHist, catProjChainVec_succ,
        catHistoryStageCost_prepend_zero M.cost s₀ a h,
        show (fun k ↦ catHistoryStageCost M.cost (catPrependHist s₀ a h) (k + 1)) =
          catHistoryStageCost M.cost h from funext (catHistoryStageCost_prepend_succ M.cost s₀ a h)]

/-- `MDP.trajMeasure` integral representation of `catPrefixExpectationVec`. -/
theorem catPrefixExpectationVec_eq_integral_trajMeasure [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : FiniteMDP S A) (N : ℕ)
    (π₀ : S → PMF A) (ν : S → Fin N → ℝ) (t : ℕ) (s₀ : S) (i : Fin N) :
    catPrefixExpectationVec M N π₀ ν t s₀ i =
      ∫ ω, catProjChainVec M.zMin M.zMax N (fun k ↦ M.cost (ω k).1 (ω k).2) M.gamma t
          (ν (ω t).1) i
        ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀) := by
  let f : MDP.History S A t → ℝ := fun h ↦
    catProjChainVec M.zMin M.zMax N (catHistoryStageCost M.cost h) M.gamma t (ν h.lastState) i
  have hcomp :
      (fun ω : ℕ → S × A ↦
        catProjChainVec M.zMin M.zMax N (fun k ↦ M.cost (ω k).1 (ω k).2) M.gamma t
          (ν (ω t).1) i) = fun ω ↦ f (MDP.trajToHistory t ω) := by
    ext ω; simp only [f]
    have hlast : (MDP.trajToHistory t ω).lastState = (ω t).1 := by cases t <;> rfl
    rw [hlast]
    exact congrFun (catProjChainVec_congr _ _ M.gamma t (ν (ω t).1)
      fun k hk ↦ (catHistoryStageCost_trajToHistory M.cost ω hk).symm) i
  rw [hcomp, ← integral_map (MDP.measurable_trajToHistory t).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable,
    MDP.map_trajMeasure_eq_prefixPMF, integral_fintype Integrable.of_finite,
    catPrefixExpectationVec_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Pi.smul_apply, smul_eq_mul]

/-- `MDP.trajMeasure` integral representation of `catPrefixExpectationSigned` on any measurable
set `E : Set ℝ`. -/
theorem catPrefixExpectationSigned_apply_eq_integral_trajMeasure [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A) (ν : S → Fin N → ℝ) (t : ℕ) (s₀ : S)
    {E : Set ℝ} (hE : MeasurableSet E) :
    catPrefixExpectationSigned M N π₀ ν t s₀ E =
      ∫ ω, realDiscreteSignedMeasure (gridNode M.zMin M.zMax N)
          (catProjChainVec M.zMin M.zMax N (fun k ↦ M.cost (ω k).1 (ω k).2) M.gamma t
            (ν (ω t).1)) E
        ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀) := by
  rw [catPrefixExpectationSigned, realDiscreteSignedMeasure_apply _ _ hE]
  simp_rw [catPrefixExpectationVec_eq_integral_trajMeasure M N π₀ ν t s₀]
  have hint : ∀ i : Fin N, Integrable (fun ω : ℕ → S × A ↦
      catProjChainVec M.zMin M.zMax N (fun k ↦ M.cost (ω k).1 (ω k).2) M.gamma t
          (ν (ω t).1) i * E.indicator (fun _ ↦ (1 : ℝ)) (gridNode M.zMin M.zMax N i))
      (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀) := fun i ↦ by
    let f : MDP.History S A t → ℝ := fun h ↦
      catProjChainVec M.zMin M.zMax N (catHistoryStageCost M.cost h) M.gamma t
        (ν h.lastState) i * E.indicator (fun _ ↦ (1 : ℝ)) (gridNode M.zMin M.zMax N i)
    have hcomp :
        (fun ω : ℕ → S × A ↦
          catProjChainVec M.zMin M.zMax N (fun k ↦ M.cost (ω k).1 (ω k).2) M.gamma t
              (ν (ω t).1) i * E.indicator (fun _ ↦ (1 : ℝ)) (gridNode M.zMin M.zMax N i)) =
          fun ω ↦ f (MDP.trajToHistory t ω) := by
      ext ω; simp only [f]
      have hlast : (MDP.trajToHistory t ω).lastState = (ω t).1 := by cases t <;> rfl
      rw [hlast]; congr 1
      exact congrFun (catProjChainVec_congr _ _ M.gamma t (ν (ω t).1)
        fun k hk ↦ (catHistoryStageCost_trajToHistory M.cost ω hk).symm) i
    rw [hcomp]
    refine (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
      (MDP.measurable_trajToHistory t).aemeasurable).1 ?_
    rw [MDP.map_trajMeasure_eq_prefixPMF]; exact Integrable.of_finite
  simp_rw [← integral_mul_const]
  rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦ hint i]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [realDiscreteSignedMeasure_apply _ _ hE]

end TrajectoryAndHistory

section PolicyGradTheorems

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype S] [Fintype A]

private lemma catPrefixExpectationVec_cramer_bound [Nonempty S] (M : FiniteMDP S A) {N : ℕ}
    (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (π₀ : S → PMF A) {ν : S → Fin N → ℝ}
    (hν : ∀ s, ∑ i : Fin N, ν s i = 0) (t : ℕ) (s₀ : S) (i : Fin N) :
    |catPrefixExpectationVec M N π₀ ν t s₀ i| ≤
      2 * (Real.sqrt M.gamma) ^ t * cramerSupNorm N ν := by
  rw [← catExpectedSubTrajVec_eq_catPrefixExpectationVec, catExpectedSubTrajVec]
  have hsum_t : ∀ m s, ∑ j : Fin N, ((catBellmanVecOp M N π₀)^[m] ν) s j = 0 := by
    intro m; induction m with
    | zero => exact hν
    | succ m ih =>
        intro s; rw [Function.iterate_succ_apply']
        exact sum_catBellmanVecOp_eq_zero M hN hz π₀ ih s
  have hcram : cramerSupNorm N ((catBellmanVecOp M N π₀)^[t] ν) ≤
      (Real.sqrt M.gamma) ^ t * cramerSupNorm N ν := by
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact (cramerSupNorm_catBellmanVecOp_le M hN hz π₀ (hsum_t t)).trans
          ((mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)).trans_eq
            (by rw [pow_succ']; ring))
  calc |((catBellmanVecOp M N π₀)^[t] ν) s₀ i|
      ≤ 2 * ‖catPartialSumVec N (((catBellmanVecOp M N π₀)^[t] ν) s₀)‖ :=
        abs_le_two_mul_norm_catPartialSumVec (hsum_t t s₀) i
    _ ≤ 2 * cramerSupNorm N ((catBellmanVecOp M N π₀)^[t] ν) :=
        mul_le_mul_of_nonneg_left (norm_catPartialSumVec_le_cramerSupNorm N _ s₀) zero_le_two
    _ ≤ 2 * (Real.sqrt M.gamma) ^ t * cramerSupNorm N ν := by
        linarith [mul_le_mul_of_nonneg_left hcram zero_le_two]

/-- Geometric summability of `(catBellmanGradCLM M N (π.policy θ₀))^[t] (catStateGradCLM ...)`. -/
theorem summable_catBellmanGradCLM_iterate (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) (s : S) (i : Fin N) :
    Summable fun t : ℕ ↦
      ((catBellmanGradCLM M N (π.policy θ₀))^[t] (catStateGradCLM M N π dπ θ₀)) s i := by
  have _ : Nonempty S := ⟨s⟩
  let C : ℝ := 2 * (Real.sqrt (N - 1 : ℕ) * ∑ s' : S, ∑ a : A, ‖dπ s' a‖)
  have hC : 0 ≤ C := by positivity
  have hsqrt_lt : Real.sqrt M.gamma < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt M.gamma_nonneg M.gamma_lt_one
  refine Summable.of_norm_bounded (g := fun t : ℕ ↦ C * (Real.sqrt M.gamma) ^ t)
    ((summable_geometric_of_lt_one (Real.sqrt_nonneg _) hsqrt_lt).mul_left C) fun t ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (pow_nonneg (Real.sqrt_nonneg _) t))
    fun v ↦ ?_
  rw [Real.norm_eq_abs, catBellmanGradCLM_iterate_apply]
  have hG : (fun s' j ↦ catStateGradCLM M N π dπ θ₀ s' j v) = catStateGradVec M N π dπ θ₀ v := by
    ext s' j; exact catStateGradCLM_apply M N π dπ θ₀ s' j v
  rw [hG]
  change |catExpectedSubTrajVec M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s i| ≤ _
  rw [catExpectedSubTrajVec_eq_catPrefixExpectationVec]
  have hbd := catPrefixExpectationVec_cramer_bound M hN hz (π.policy θ₀)
    (fun s' ↦ sum_catStateGradVec_eq_zero M hN hz v (hdπ s')) t s i
  have hC_bd : cramerSupNorm N (catStateGradVec M N π dπ θ₀ v) ≤
      Real.sqrt (N - 1 : ℕ) * (∑ s' : S, ∑ a : A, ‖dπ s' a‖) * ‖v‖ := by
    refine Finset.sup'_le _ _ fun s' _ ↦ (norm_catPartialSumVec_le N _).trans ?_
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc ∑ j : Fin N, |catStateGradVec M N π dπ θ₀ v s' j|
        ≤ ∑ j : Fin N, ∑ a : A, |dπ s' a v| * catActionProbs M N (π.policy θ₀) s' a j := by
          refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (catActionProbs_nonneg _ _ _ _ _ j)]
      _ = ∑ a : A, |dπ s' a v| * ∑ j : Fin N, catActionProbs M N (π.policy θ₀) s' a j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a : A, ‖dπ s' a‖ * ‖v‖ := Finset.sum_le_sum fun a _ ↦ by
          rw [(isWeightVec_catActionProbs M hN hz (π.policy θ₀) s' a).sum_eq_one, mul_one]
          exact (dπ s' a).le_opNorm v
      _ ≤ (∑ s'' : S, ∑ a : A, ‖dπ s'' a‖) * ‖v‖ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun s'' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ s')) (norm_nonneg _)
  exact (hbd.trans (mul_le_mul_of_nonneg_left hC_bd
    (mul_nonneg zero_le_two (pow_nonneg (Real.sqrt_nonneg _) t)))).trans_eq (by dsimp [C]; ring)

/-- Infinite-horizon gradient `∇_θ p_i^θ(s)` of `catStateProbs` (`theorem:CatPolicyGrad`),
defined via the convergent Neumann series of `catBellmanGradCLM`. -/
def catStateProbsGrad (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A)
    (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ : Θ) (s : S) (i : Fin N) : Θ →L[ℝ] ℝ :=
  ∑' t : ℕ, ((catBellmanGradCLM M N (π.policy θ₀))^[t] (catStateGradCLM M N π dπ θ₀)) s i

/-- Signed-measure state return gradient `∇_θ η_{N,∞}^s` evaluated on direction `v : Θ`. -/
def catStateReturnSignedGrad (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A)
    (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (s : S) : SignedMeasure ℝ :=
  realDiscreteSignedMeasure (gridNode M.zMin M.zMax N)
    (fun i ↦ catStateProbsGrad M N π dπ θ₀ s i v)
lemma catStateReturnSignedGrad_def (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A)
    (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (s : S) :
    catStateReturnSignedGrad M N π dπ θ₀ v s =
      realDiscreteSignedMeasure (gridNode M.zMin M.zMax N)
        (fun i ↦ catStateProbsGrad M N π dπ θ₀ s i v) := by rfl
@[simp, grind =] lemma catStateReturnSignedGrad_apply (M : FiniteMDP S A) (N : ℕ)
    (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (s : S) (E : Set ℝ) :
    catStateReturnSignedGrad M N π dπ θ₀ v s E =
      realDiscreteSignedMeasure (gridNode M.zMin M.zMax N)
        (fun i ↦ catStateProbsGrad M N π dπ θ₀ s i v) E := by rfl

private lemma summable_catStateProbsGrad_eval (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) (s : S) (i : Fin N) (v : Θ) :
    Summable fun t : ℕ ↦
      ((catBellmanGradCLM M N (π.policy θ₀))^[t] (catStateGradCLM M N π dπ θ₀)) s i v :=
  (summable_catBellmanGradCLM_iterate M hN hz hdπ s i).map
    (ContinuousLinearMap.apply ℝ ℝ v) (ContinuousLinearMap.apply ℝ ℝ v).continuous

private lemma catStateProbsGrad_eval_eq_tsum (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) (s : S) (i : Fin N) (v : Θ) :
    catStateProbsGrad M N π dπ θ₀ s i v = ∑' t : ℕ,
      ((catBellmanGradCLM M N (π.policy θ₀))^[t] (catStateGradCLM M N π dπ θ₀)) s i v :=
  (((summable_catBellmanGradCLM_iterate M hN hz hdπ s i).hasSum.map
    (ContinuousLinearMap.apply ℝ ℝ v) (ContinuousLinearMap.apply ℝ ℝ v).continuous).tsum_eq).symm

/-- Series representation of `catStateProbsGrad` in terms of `catPrefixExpectationVec`. -/
theorem catStateProbsGrad_apply_eq_tsum (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) (s : S) (i : Fin N)
    (v : Θ) :
    catStateProbsGrad M N π dπ θ₀ s i v = ∑' t : ℕ,
      catPrefixExpectationVec M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s i := by
  rw [catStateProbsGrad_eval_eq_tsum M hN hz hdπ s i v]
  refine tsum_congr fun t ↦ ?_
  rw [catBellmanGradCLM_iterate_apply]
  have hG : (fun s' j ↦ catStateGradCLM M N π dπ θ₀ s' j v) = catStateGradVec M N π dπ θ₀ v := by
    ext s' j; exact catStateGradCLM_apply M N π dπ θ₀ s' j v
  rw [hG, ← catExpectedSubTrajVec_eq_catPrefixExpectationVec]; rfl

theorem summable_catPrefixExpectationVec (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) (s : S) (i : Fin N)
    (v : Θ) :
    Summable fun t : ℕ ↦
      catPrefixExpectationVec M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s i := by
  refine (summable_catStateProbsGrad_eval M hN hz hdπ s i v).congr fun t ↦ ?_
  rw [catBellmanGradCLM_iterate_apply]
  have hG : (fun s' j ↦ catStateGradCLM M N π dπ θ₀ s' j v) = catStateGradVec M N π dπ θ₀ v := by
    ext s' j; exact catStateGradCLM_apply M N π dπ θ₀ s' j v
  rw [hG, ← catExpectedSubTrajVec_eq_catPrefixExpectationVec]; rfl

/-- One-step Bellman fixed-point equation for `catStateProbsGrad`. -/
theorem catStateProbsGrad_bellman_eq (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) (s : S) (i : Fin N)
    (v : Θ) :
    catStateProbsGrad M N π dπ θ₀ s i v =
      catStateGradVec M N π dπ θ₀ v s i +
        catBellmanVecOp M N (π.policy θ₀)
          (fun s' j ↦ catStateProbsGrad M N π dπ θ₀ s' j v) s i := by
  let U : ℕ → S → Fin N → ℝ := fun t s' j ↦
    ((catBellmanGradCLM M N (π.policy θ₀))^[t] (catStateGradCLM M N π dπ θ₀)) s' j v
  have hU_sum : ∀ s' j, Summable (fun t ↦ U t s' j) :=
    fun s' j ↦ summable_catStateProbsGrad_eval M hN hz hdπ s' j v
  have hU_eq : ∀ s' j, catStateProbsGrad M N π dπ θ₀ s' j v = ∑' t, U t s' j :=
    fun s' j ↦ catStateProbsGrad_eval_eq_tsum M hN hz hdπ s' j v
  have hU0 : U 0 s i = catStateGradVec M N π dπ θ₀ v s i := by simp [U, catStateGradCLM_apply]
  have hUsucc : ∀ t, U (t + 1) s i = catBellmanVecOp M N (π.policy θ₀) (U t) s i := fun t ↦ by
    simp [U, Function.iterate_succ_apply', catBellmanGradCLM_apply]
  rw [hU_eq s i, (hU_sum s i).tsum_eq_zero_add, hU0]
  refine congrArg (_ + ·) ?_
  simp_rw [hUsucc, catBellmanVecOp_apply, catProjPushforwardVec_apply]
  have hsum_j : ∀ s' a', Summable fun t ↦ ∑ j : Fin N, U t s' j *
      gridProjPointWeight M.zMin M.zMax N (M.cost s a' + M.gamma * gridNode M.zMin M.zMax N j) i :=
    fun s' a' ↦ summable_sum fun j _ ↦ (hU_sum s' j).mul_right _
  have hsum_a : ∀ a : A, Summable fun t ↦ (π.policy θ₀ s a).toReal * ∑ s' : S,
      (M.trans s a s').toReal * ∑ j : Fin N, U t s' j *
        gridProjPointWeight M.zMin M.zMax N
          (M.cost s a + M.gamma * gridNode M.zMin M.zMax N j) i := fun a ↦
    (summable_sum fun s' _ ↦ (hsum_j s' a).mul_left _).mul_left _
  rw [Summable.tsum_finsetSum fun a _ ↦ hsum_a a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [tsum_mul_left, Summable.tsum_finsetSum fun s' _ ↦ (hsum_j s' a).mul_left _]
  refine congrArg ((π.policy θ₀ s a).toReal * ·) (Finset.sum_congr rfl fun s' _ ↦ ?_)
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ ↦ (hU_sum s' j).mul_right _]
  exact congrArg ((M.trans s a s').toReal * ·)
    (Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_right, hU_eq s' j])

lemma sum_catStateProbsGrad_eq_zero (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) (s : S) (v : Θ) :
    ∑ i : Fin N, catStateProbsGrad M N π dπ θ₀ s i v = 0 := by
  simp_rw [catStateProbsGrad_apply_eq_tsum M hN hz hdπ s _ v]
  rw [← Summable.tsum_finsetSum fun i _ ↦ summable_catPrefixExpectationVec M hN hz hdπ s i v]
  have ht0 : ∀ t : ℕ, ∑ i : Fin N,
      catPrefixExpectationVec M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s i = 0 :=
    fun t ↦ by
      rw [← catExpectedSubTrajVec_eq_catPrefixExpectationVec, catExpectedSubTrajVec]
      induction t generalizing s with
      | zero => exact sum_catStateGradVec_eq_zero M hN hz v (hdπ s)
      | succ t ih =>
          rw [Function.iterate_succ_apply']; exact sum_catBellmanVecOp_eq_zero M hN hz _ ih s
  simp [ht0]

lemma sum_abs_weighted_catProjPushforward_le (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (u : S → Fin N → ℝ) (hu : ∀ s' k, 0 ≤ u s' k) (s : S) :
    ∑ j : Fin N, |∑ a : A, w a * ∑ s' : S, (M.trans s a s').toReal *
        catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s') j| ≤
      ∑ a : A, w a * ∑ s' : S, (M.trans s a s').toReal * ∑ k : Fin N, u s' k := by
  have hterm_nn : ∀ j : Fin N, 0 ≤ ∑ a : A, w a * ∑ s' : S, (M.trans s a s').toReal *
      catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s') j := fun j ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) (Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (catProjPushforwardVec_nonneg _ _ _ _ _ (hu s') j))
  refine le_of_eq ?_
  calc ∑ j : Fin N, |∑ a : A, w a * ∑ s' : S, (M.trans s a s').toReal *
        catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s') j|
      = ∑ j : Fin N, ∑ a : A, w a * ∑ s' : S, (M.trans s a s').toReal *
          catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s') j :=
        Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hterm_nn j)
    _ = ∑ a : A, ∑ j : Fin N, w a * ∑ s' : S, (M.trans s a s').toReal *
          catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s') j :=
        Finset.sum_comm
    _ = ∑ a : A, w a * ∑ j : Fin N, ∑ s' : S, (M.trans s a s').toReal *
          catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s') j :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a : A, w a * ∑ s' : S, ∑ j : Fin N, (M.trans s a s').toReal *
          catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma (u s') j :=
        Finset.sum_congr rfl fun a _ ↦ congrArg (w a * ·) Finset.sum_comm
    _ = ∑ a : A, w a * ∑ s' : S, (M.trans s a s').toReal * ∑ k : Fin N, u s' k :=
        Finset.sum_congr rfl fun a _ ↦ congrArg (w a * ·) (Finset.sum_congr rfl fun s' _ ↦ by
          rw [← Finset.mul_sum, sum_catProjPushforwardVec hN hz])

omit [Fintype S] [Fintype A] in
lemma policy_prob_lipschitz_nhds [Finite S] [Finite A] {π : ParamPolicy Θ S A}
    {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ θ in 𝓝 θ₀, ∀ s a, |π.prob θ s a - π.prob θ₀ s a| ≤ K * ‖θ - θ₀‖ := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite A
  let K : ℝ := ∑ s'' : S, ∑ a'' : A, (‖dπ s'' a''‖ + 1)
  refine ⟨K, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  have hev : ∀ s a, ∀ᶠ θ in 𝓝 θ₀,
      |π.prob θ s a - π.prob θ₀ s a| ≤ (‖dπ s a‖ + 1) * ‖θ - θ₀‖ := fun s a ↦ by
    filter_upwards [(Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 (hdπ s a)))
      zero_lt_one] with θ hθ
    rw [Real.norm_eq_abs, one_mul] at hθ
    have h2 := (dπ s a).le_opNorm (θ - θ₀); rw [Real.norm_eq_abs] at h2
    linarith [abs_sub_abs_le_abs_sub (π.prob θ s a - π.prob θ₀ s a) (dπ s a (θ - θ₀))]
  filter_upwards [eventually_all.2 fun s ↦ eventually_all.2 fun a ↦ hev s a] with θ hθ s a
  exact (hθ s a).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f := fun a'' ↦ ‖dπ s a''‖ + 1) (fun _ _ ↦ by positivity)
      (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun s'' ↦ ∑ a'' : A, (‖dπ s'' a''‖ + 1))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ s)))
    (norm_nonneg _))

end PolicyGradTheorems
end CategoricalPolicyGradient
end Papers.arxiv_2405_14749
end
