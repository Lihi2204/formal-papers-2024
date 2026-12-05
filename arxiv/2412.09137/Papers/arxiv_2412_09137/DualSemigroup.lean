module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import PaperLib.Order.Partition.Mobius
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Finset.NoncommProd
public import Papers.arxiv_2412_09137.DualLiouville
public import TauCeti.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Dual Liouville Semigroup, Backward Kolmogorov Problem, and Dual Operator Cumulants

This module formalizes the sector dual Liouville generator on `L^1_{1+n}`, Lemma 2 and the
backward Kolmogorov Cauchy problem, the direct-sum dual contraction semigroup on `L^1_α`, and the
`(1 + n)`-order dual operator cumulants with their `2 ^ (#Z + 1) * (#Z)!` norm bound, bilinear
cumulant pairing, and sector permutation symmetry.

## Main declarations

- `Papers.arxiv_2412_09137.twoBodyDualGenerator`, `Papers.arxiv_2412_09137.evolveStateSector`,
  `Papers.arxiv_2412_09137.hasDerivAt_evolveStateSector`,
  `Papers.arxiv_2412_09137.eq_evolveStateSector_of_hasDerivWithinAt`: sector dual generator,
  evolution semigroup, and backward Kolmogorov Cauchy problem on `StateSector Ω μ n`.
- `Papers.arxiv_2412_09137.dualSectorSemigroup`,
  `Papers.arxiv_2412_09137.lemma2_dualSectorSemigroup`,
  `Papers.arxiv_2412_09137.dualStateSemigroup`,
  `Papers.arxiv_2412_09137.seqPairing_observableSemigroup_eq`,
  `Papers.arxiv_2412_09137.grandNormFactor_dualStateSemigroup`,
  `Papers.arxiv_2412_09137.meanValue_observableSemigroup_eq`,
  `Papers.arxiv_2412_09137.tendsto_norm_dualStateSemigroup_sub`: **Lemma 2**, direct-sum dual
  semigroup on `L^1_α`, Schrödinger–Heisenberg duality, and strong continuity.
- `Papers.arxiv_2412_09137.dualCumulant`,
  `Papers.arxiv_2412_09137.dualCumulant_zero_env`,
  `Papers.arxiv_2412_09137.dualCumulant_one_clustered`,
  `Papers.arxiv_2412_09137.dualCumulant_two_split`,
  `Papers.arxiv_2412_09137.dualCumulant_at_zero`,
  `Papers.arxiv_2412_09137.norm_dualCumulant_le`,
  `Papers.arxiv_2412_09137.integral_obsCumulantSum_mul_eq`,
  `mem_stateSector_dualCumulant_empty_univ`: dual operator cumulants, ordered-Bell norm bound,
  bilinear pairing, and sector symmetry.

## Source correspondence

Corresponds to Section 3 of V. I. Gerasimenko, *Towards kinetic equations of open systems of
active soft matter*, `arXiv:2412.09137` (`main.tex`, lines
560–655): `\label{dgen}` (`twoBodyDualGenerator`), Lemma 2 & backward Kolmogorov problem
(`dualSectorSemigroup`, `lemma2_dualSectorSemigroup`, `hasDerivAt_evolveStateSector`,
`eq_evolveStateSector_of_hasDerivWithinAt`), `\label{dsemi}` (`dualStateSemigroup`,
`tendsto_norm_dualStateSemigroup_sub`), and `\label{dkymyl}` (`dualCumulant`,
`norm_dualCumulant_le`, `integral_obsCumulantSum_mul_eq`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

/-! ### Sector Dual Generator, Lemma 2, Cauchy Problem, and Direct-Sum Semigroup on `L^1_α` -/

section DualSemigroupAndCauchy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private def restrictDualSubmodule {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) (T : V →L[ℝ] V) (hT : ∀ f ∈ S, T f ∈ S) : ↥S →L[ℝ] ↥S :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨T f.1, hT f.1 f.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (T.map_add f₁.1 f₂.1)
      map_smul' := fun r f ↦ Subtype.ext (T.map_smul r f.1) }
    ‖T‖ fun f ↦ T.le_opNorm f.1

private lemma coe_exp_restrictDualSubmodule {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (S : Submodule ℝ V) [CompleteSpace ↥S] (T : V →L[ℝ] V)
    (hT : ∀ f ∈ S, T f ∈ S) (t : ℝ) (f : ↥S) :
    (NormedSpace.exp (t • restrictDualSubmodule S T hT) f).1 = NormedSpace.exp (t • T) f.1 := by
  set T_S := restrictDualSubmodule S T hT
  have hpow : ∀ k : ℕ, (((t • T_S) ^ k) f).1 = ((t • T) ^ k) f.1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, Submodule.coe_smul]
      exact congrArg (t • ·) (congrArg T ih)
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • T_S)).mapL
    (ContinuousLinearMap.apply ℝ ↥S f)).mapL S.subtypeL
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • T)).mapL
    (ContinuousLinearMap.apply ℝ V f.1)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  change ((k !⁻¹ : ℝ) • (((t • T_S) ^ k) f)).1 = (k !⁻¹ : ℝ) • (((t • T) ^ k) f.1)
  rw [Submodule.coe_smul, hpow k]

private lemma mem_stateSector_dualSubsetGenerator_univ (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (n : ℕ) (f : Lp ℝ 1 (configMeasure μ n)) (hf : f ∈ stateSectorSubmodule Ω μ n) :
    dualSubsetGenerator (n := n) sys ε true Finset.univ f ∈ stateSectorSubmodule Ω μ n := by
  rw [mem_stateSectorSubmodule] at hf ⊢; intro σ
  rw [compMeasurePreserving_dualSubsetGenerator, Finset.map_univ_equiv σ, hf σ]

/-- Sector dual Liouville generator of a two-body open system on `StateSector Ω μ n`
(`L^1_{1+n}`, `main.tex:573-578`). -/
def twoBodyDualGenerator (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ) :
    StateSector Ω μ n →L[ℝ] StateSector Ω μ n :=
  restrictDualSubmodule (stateSectorSubmodule Ω μ n)
    (dualSubsetGenerator (n := n) sys ε true Finset.univ)
    (mem_stateSector_dualSubsetGenerator_univ sys ε n)

@[simp] theorem coe_twoBodyDualGenerator_apply (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ)
    (f : StateSector Ω μ n) :
    (twoBodyDualGenerator sys ε n f).1 =
      dualSubsetGenerator (n := n) sys ε true Finset.univ f.1 := by
  unfold twoBodyDualGenerator restrictDualSubmodule; rfl

/-- Markov contraction bound `‖exp (t • twoBodyDualGenerator sys ε n)‖ ≤ 1` for `0 ≤ ε` and
`0 ≤ t`. -/
theorem norm_exp_twoBodyDualGenerator_le (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) (n : ℕ) :
    ‖NormedSpace.exp (t • twoBodyDualGenerator sys ε n)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]; change ‖(NormedSpace.exp (t • twoBodyDualGenerator sys ε n) f).1‖ ≤ ‖f.1‖
  unfold twoBodyDualGenerator; rw [coe_exp_restrictDualSubmodule]
  exact ((NormedSpace.exp (t • dualSubsetGenerator (n := n) sys ε true Finset.univ)).le_opNorm
    f.1).trans ((mul_le_mul_of_nonneg_right
      (norm_exp_dualSubsetGenerator_le sys hε ht true Finset.univ)
      (norm_nonneg f.1)).trans_eq (one_mul _))

/-- Sector state evolution operator `exp (t • twoBodyDualGenerator sys ε n)` on
`StateSector Ω μ n` (`main.tex:622-625`). -/
def evolveStateSector (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ) (t : ℝ) :
    StateSector Ω μ n →L[ℝ] StateSector Ω μ n :=
  NormedSpace.exp (t • twoBodyDualGenerator sys ε n)

/-- Unfolding identity for `evolveStateSector`. -/
theorem evolveStateSector_def (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ) (t : ℝ) :
    evolveStateSector sys ε n t = NormedSpace.exp (t • twoBodyDualGenerator sys ε n) := by
  unfold evolveStateSector; rfl

@[simp] theorem evolveStateSector_zero (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ)
    (D₀ : StateSector Ω μ n) : evolveStateSector sys ε n 0 D₀ = D₀ := by
  simp [evolveStateSector_def, ContinuousLinearMap.one_def]

/-- One-parameter addition law for `evolveStateSector`. -/
theorem evolveStateSector_add (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ) (t₁ t₂ : ℝ) :
    evolveStateSector sys ε n (t₁ + t₂) =
      (evolveStateSector sys ε n t₁).comp (evolveStateSector sys ε n t₂) :=
  ContinuousLinearMap.exp_add_smul (twoBodyDualGenerator sys ε n) t₁ t₂

/-- Pointwise addition law for `evolveStateSector`. -/
theorem evolveStateSector_add_apply (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ) (t₁ t₂ : ℝ)
    (D₀ : StateSector Ω μ n) :
    evolveStateSector sys ε n (t₁ + t₂) D₀ =
      evolveStateSector sys ε n t₁ (evolveStateSector sys ε n t₂ D₀) := by
  rw [evolveStateSector_add, ContinuousLinearMap.comp_apply]

/-- Compatibility of `evolveStateSector` with the ambient exponential on `Lp ℝ 1`. -/
theorem coe_evolveStateSector_apply (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ) (t : ℝ)
    (f : StateSector Ω μ n) :
    (evolveStateSector sys ε n t f).1 =
      NormedSpace.exp (t • dualSubsetGenerator (n := n) sys ε true Finset.univ) f.1 := by
  rw [evolveStateSector_def]
  exact coe_exp_restrictDualSubmodule _ _ _ t f

/-- Contraction bound `‖evolveStateSector sys ε n t‖ ≤ 1` for `0 ≤ ε` and `0 ≤ t`. -/
theorem norm_evolveStateSector_le (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ} (hε : 0 ≤ ε)
    (ht : 0 ≤ t) (n : ℕ) : ‖evolveStateSector sys ε n t‖ ≤ 1 :=
  norm_exp_twoBodyDualGenerator_le sys hε ht n

/-- Sector-level duality between `evolveObservableSector` and `evolveStateSector`. -/
theorem sectorPairing_evolveObservableSector_eq (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ)
    (t : ℝ) (b : ObservableSector Ω n) (f : StateSector Ω μ n) :
    sectorPairing μ (evolveObservableSector sys.toManyBody ε n t b) f =
      sectorPairing μ b (evolveStateSector sys ε n t f) := by
  rw [sectorPairing_def, sectorPairing_def, coe_evolveObservableSector_twoBody,
    coe_evolveStateSector_apply]
  exact integral_exp_obsSubsetGenerator_mul_eq sys ε t true Finset.univ b.1 f.1

/-- Global-in-time strong derivative solving the dual Liouville / Kolmogorov backward Cauchy
problem on `StateSector Ω μ n` (`main.tex:621-627`). -/
theorem hasDerivAt_evolveStateSector (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ)
    (D₀ : StateSector Ω μ n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evolveStateSector sys ε n s D₀)
      (twoBodyDualGenerator sys ε n (evolveStateSector sys ε n t D₀)) t := by
  have h := (hasDerivAt_exp_smul_const' (twoBodyDualGenerator sys ε n) t).clm_apply
    (hasDerivAt_const t D₀)
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.map_zero, add_zero] at h
  simpa only [evolveStateSector_def] using h

/-- Uniqueness of solutions to the dual Liouville / Kolmogorov backward Cauchy problem on
`[0, ∞)` in `StateSector Ω μ n` (`main.tex:621-627`). -/
theorem eq_evolveStateSector_of_hasDerivWithinAt (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ)
    {D : ℝ → StateSector Ω μ n} (hcont : ContinuousOn D (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt D (twoBodyDualGenerator sys ε n (D t)) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) : D t = evolveStateSector sys ε n t (D 0) :=
  ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hcont hderiv ht

/-- Strongly continuous contraction semigroup on `StateSector Ω μ n` (`L^1_{1+n}`) generated by
`twoBodyDualGenerator sys ε n` for `0 ≤ ε` (**Lemma 2**, `main.tex:616-619`). -/
def dualSectorSemigroup (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    TauCeti.Semigroups.ContractionSemigroup (StateSector Ω μ n) where
  toStronglyContinuousSemigroup :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (twoBodyDualGenerator sys ε n)
  contracting t := by
    change ‖TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
      (twoBodyDualGenerator sys ε n) t‖ ≤ 1
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply]
    exact norm_exp_twoBodyDualGenerator_le sys hε t.coe_nonneg n

@[simp] theorem dualSectorSemigroup_apply (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε)
    (n : ℕ) (t : ℝ≥0) :
    dualSectorSemigroup sys hε n t = evolveStateSector sys ε n (t : ℝ) :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply (twoBodyDualGenerator sys ε n) t

/-- **Lemma 2** (`main.tex:616-619`): in each sector Banach space `L^1_{1+n}` (`StateSector Ω μ n`),
`t ↦ evolveStateSector sys ε n t` is a bounded (contractive for `t ≥ 0`) strongly continuous
one-parameter semigroup of operators. -/
theorem lemma2_dualSectorSemigroup (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    evolveStateSector sys ε n 0 = ContinuousLinearMap.id ℝ (StateSector Ω μ n) ∧
      (∀ t₁ t₂ : ℝ, evolveStateSector sys ε n (t₁ + t₂) =
        (evolveStateSector sys ε n t₁).comp (evolveStateSector sys ε n t₂)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖evolveStateSector sys ε n t‖ ≤ 1) ∧
      ∀ f : StateSector Ω μ n, Continuous fun t : ℝ ↦ evolveStateSector sys ε n t f :=
  ⟨by ext1 f; exact evolveStateSector_zero sys ε n f, evolveStateSector_add sys ε n,
    fun _ ht ↦ norm_evolveStateSector_le sys hε ht n, fun _ ↦
      (differentiable_exp_smul_const ℝ (twoBodyDualGenerator sys ε n)).continuous.clm_apply
        continuous_const⟩

private lemma norm_evolveStateSector_apply_le (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε)
    (n : ℕ) (t : ℝ≥0) (f : StateSector Ω μ n) :
    ‖evolveStateSector sys ε n (t : ℝ) f‖ ≤ ‖f‖ :=
  ((evolveStateSector sys ε n (t : ℝ)).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right (norm_evolveStateSector_le sys hε t.coe_nonneg n)
      (norm_nonneg f)).trans_eq (one_mul _))

/-- Direct-sum dual Markov jump semigroup `\bigoplus_{n=0}^∞ e^{t Λ^*_{1+n}}` on
`StateSeq Ω μ α hα` (`L^1_α`, `main.tex:566-569`). -/
def dualStateSemigroup {α : ℝ} {hα : 1 < α} (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε)
    (t : ℝ≥0) : StateSeq Ω μ α hα →ₗ[ℝ] StateSeq Ω μ α hα where
  toFun f :=
    { term := fun n ↦ evolveStateSector sys ε n (t : ℝ) (f.term n)
      summable := Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (pow_nonneg (zero_lt_one.trans hα).le n) (norm_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_left
          (norm_evolveStateSector_apply_le sys hε n t (f.term n))
          (pow_nonneg (zero_lt_one.trans hα).le n))
        f.summable }
  map_add' _ _ := StateSeq.ext fun n ↦ map_add (evolveStateSector sys ε n (t : ℝ)) _ _
  map_smul' r _ := StateSeq.ext fun n ↦ map_smul (evolveStateSector sys ε n (t : ℝ)) r _

@[simp] theorem dualStateSemigroup_term {α : ℝ} {hα : 1 < α} (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℝ≥0) (f : StateSeq Ω μ α hα) (n : ℕ) :
    (dualStateSemigroup sys hε t f).term n = evolveStateSector sys ε n (t : ℝ) (f.term n) := by
  unfold dualStateSemigroup; rfl

@[simp] theorem dualStateSemigroup_zero {α : ℝ} {hα : 1 < α} (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ}
    (hε : 0 ≤ ε) : dualStateSemigroup (α := α) (hα := hα) sys hε 0 = LinearMap.id := by
  ext1 f; exact StateSeq.ext fun n ↦ by simp

/-- Semigroup composition law for `dualStateSemigroup` on `StateSeq Ω μ α hα`. -/
theorem dualStateSemigroup_add {α : ℝ} {hα : 1 < α} (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ}
    (hε : 0 ≤ ε) (t₁ t₂ : ℝ≥0) :
    dualStateSemigroup (α := α) (hα := hα) sys hε (t₁ + t₂) =
      (dualStateSemigroup sys hε t₁).comp (dualStateSemigroup sys hε t₂) := by
  ext1 f; exact StateSeq.ext fun n ↦ by simp [NNReal.coe_add, evolveStateSector_add_apply]

/-- Contraction bound `‖dualStateSemigroup sys hε t f‖_{L^1_α} ≤ ‖f‖_{L^1_α}`. -/
theorem norm_dualStateSemigroup_le {α : ℝ} {hα : 1 < α} (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℝ≥0) (f : StateSeq Ω μ α hα) :
    (dualStateSemigroup sys hε t f).norm ≤ f.norm := by
  rw [StateSeq.norm_def, StateSeq.norm_def]
  exact (dualStateSemigroup sys hε t f).summable.tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (norm_evolveStateSector_apply_le sys hε n t (f.term n))
      (pow_nonneg (zero_lt_one.trans hα).le n)) f.summable

/-- Sequence-level duality `(observableSemigroup t b, f) = (b, dualStateSemigroup t f)`. -/
theorem seqPairing_observableSemigroup_eq {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (b : ObservableSeq Ω γ hγ) (f : StateSeq Ω μ α hα) :
    seqPairing μ hγα (observableSemigroup sys.toManyBody hε t b) f =
      seqPairing μ hγα b (dualStateSemigroup sys hε t f) := by
  simp only [seqPairing_def, observableSemigroup_term, dualStateSemigroup_term,
    sectorPairing_evolveObservableSector_eq]

/-- Conservation of the grand-canonical normalization factor `(I, D(t)) = (I, D(0))` under
`dualStateSemigroup`. -/
theorem grandNormFactor_dualStateSemigroup {α : ℝ} {hα : 1 < α} (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0) (D : StateSeq Ω μ α hα) :
    grandNormFactor μ (dualStateSemigroup sys hε t D) = grandNormFactor μ D := by
  simp only [grandNormFactor_def, dualStateSemigroup_term, coe_evolveStateSector_apply,
    integral_exp_dualSubsetGenerator_eq]

/-- Mean-value Schroedinger-Heisenberg duality under `observableSemigroup` and
`dualStateSemigroup`. -/
theorem meanValue_observableSemigroup_eq {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (O : ObservableSeq Ω γ hγ) (D : StateSeq Ω μ α hα) (hD : grandNormFactor μ D ≠ 0) :
    meanValue μ hγα (observableSemigroup sys.toManyBody hε t O) D hD =
      meanValue μ hγα O (dualStateSemigroup sys hε t D)
        (by rw [grandNormFactor_dualStateSemigroup]; exact hD) := by
  rw [meanValue_def, meanValue_def, grandNormFactor_dualStateSemigroup,
    seqPairing_observableSemigroup_eq]

/-- Continuity of `t ↦ (dualStateSemigroup sys hε t f - dualStateSemigroup sys hε t₀ f).norm` in
`L^1_α` for `1 < α` and `0 ≤ ε`. -/
theorem continuous_norm_dualStateSemigroup_sub {α : ℝ} {hα : 1 < α}
    (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε) (f : StateSeq Ω μ α hα) (t₀ : ℝ≥0) :
    Continuous fun t : ℝ≥0 ↦
      (dualStateSemigroup sys hε t f - dualStateSemigroup sys hε t₀ f).norm := by
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  simp only [StateSeq.norm_def, StateSeq.sub_term, dualStateSemigroup_term]
  refine continuous_tsum (fun n ↦ ?_) (f.summable.mul_left 2) (fun n t ↦ ?_)
  · have horb : Continuous fun t : ℝ≥0 ↦ evolveStateSector sys ε n (t : ℝ) (f.term n) := by
      simpa only [evolveStateSector_def, Function.comp_def] using
        (((differentiable_exp_smul_const ℝ (twoBodyDualGenerator sys ε n)).continuous.comp
          NNReal.continuous_coe).clm_apply continuous_const)
    exact continuous_const.mul (horb.sub continuous_const).norm
  · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hα0 n) (norm_nonneg _))]
    have hsub : ‖evolveStateSector sys ε n (t : ℝ) (f.term n) -
        evolveStateSector sys ε n (t₀ : ℝ) (f.term n)‖ ≤ 2 * ‖f.term n‖ :=
      (norm_sub_le _ _).trans ((add_le_add (norm_evolveStateSector_apply_le sys hε n t _)
        (norm_evolveStateSector_apply_le sys hε n t₀ _)).trans_eq (two_mul _).symm)
    exact (mul_le_mul_of_nonneg_left hsub (pow_nonneg hα0 n)).trans_eq (by ring)

/-- Strong continuity of `dualStateSemigroup` in the `L^1_α` sequence norm (`1 < α`, `0 ≤ ε`,
`main.tex:613-619`). -/
theorem tendsto_norm_dualStateSemigroup_sub {α : ℝ} {hα : 1 < α}
    (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε) (f : StateSeq Ω μ α hα) (t₀ : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦
      (dualStateSemigroup sys hε t f - dualStateSemigroup sys hε t₀ f).norm) (𝓝 t₀) (𝓝 0) := by
  have h0 : (dualStateSemigroup sys hε t₀ f - dualStateSemigroup sys hε t₀ f).norm = 0 := by
    rw [sub_self, StateSeq.norm_zero]
  simpa only [h0] using (continuous_norm_dualStateSemigroup_sub sys hε f t₀).tendsto t₀

end DualSemigroupAndCauchy

/-! ### Dual Operator Cumulants, Combinatorial Norm Bound, and Cumulant Pairing -/

section DualCumulants

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

/-- Pairwise commutativity of dual block semigroups over any partition of `ClusterElem Z`. -/
theorem pairwise_commute_exp_dualDecluster (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    {m : ℕ} {K Z : Finset (Fin m)} (hKZ : Disjoint K Z)
    (P : Finpartition (Finset.univ : Finset (ClusterElem Z))) :
    (P.parts : Set (Finset (ClusterElem Z))).Pairwise
      (Function.onFun Commute fun B ↦
        NormedSpace.exp (t • dualSubsetGenerator sys ε (decluster K B).1
          (decluster K B).2)) :=
  fun _ hB₁ _ hB₂ hne ↦
    let ⟨htr, hW⟩ := decluster_disjoint hKZ (P.disjoint hB₁ hB₂ hne)
    commute_exp_dualSubsetGenerator sys ε t t htr hW

/-- Pairwise commutativity of observable block semigroups over any partition of
`ClusterElem Z`. -/
theorem pairwise_commute_exp_obsDecluster (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    {m : ℕ} {K Z : Finset (Fin m)} (hKZ : Disjoint K Z)
    (P : Finpartition (Finset.univ : Finset (ClusterElem Z))) :
    (P.parts : Set (Finset (ClusterElem Z))).Pairwise
      (Function.onFun Commute fun B ↦
        NormedSpace.exp (t • obsSubsetGenerator sys ε (decluster K B).1
          (decluster K B).2)) :=
  fun _ hB₁ _ hB₂ hne ↦
    let ⟨htr, hW⟩ := decluster_disjoint hKZ (P.disjoint hB₁ hB₂ hne)
    commute_exp_obsSubsetGenerator sys ε t t htr hW

/-- Dual operator cumulant `\mathfrak{A}_{1+n}^*(t, {◇, K}, Z)` on `Lp ℝ 1 (configMeasure μ m)`
(`main.tex:632-644`). -/
def dualCumulant (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) :
    Lp ℝ 1 (configMeasure μ m) →L[ℝ] Lp ℝ 1 (configMeasure μ m) :=
  ∑ P : Finpartition (Finset.univ : Finset (ClusterElem Z)),
    ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) •
      P.parts.noncommProd
        (fun B ↦ NormedSpace.exp (t • dualSubsetGenerator sys ε (decluster K B).1
          (decluster K B).2))
        (pairwise_commute_exp_dualDecluster sys ε t hKZ P)

/-- Unfolding identity for `dualCumulant`. -/
theorem dualCumulant_def (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) :
    dualCumulant sys ε t K Z hKZ =
      ∑ P : Finpartition (Finset.univ : Finset (ClusterElem Z)),
        ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) •
          P.parts.noncommProd
            (fun B ↦ NormedSpace.exp (t • dualSubsetGenerator sys ε (decluster K B).1
              (decluster K B).2))
            (pairwise_commute_exp_dualDecluster sys ε t hKZ P) := by
  unfold dualCumulant; rfl

private lemma noncommProd_congr' {α R : Type*} [Monoid R] {s₁ s₂ : Finset α}
    {f g : α → R} (h₁ : s₁ = s₂) (h₂ : ∀ x ∈ s₂, f x = g x)
    (hc₁ : (s₁ : Set α).Pairwise (Function.onFun Commute f))
    (_hc₂ : (s₂ : Set α).Pairwise (Function.onFun Commute g)) :
    s₁.noncommProd f hc₁ = s₂.noncommProd g _hc₂ :=
  Finset.noncommProd_congr h₁ h₂ hc₁

/-- When `Z = ∅`, `dualCumulant` reduces to `exp (t • dualSubsetGenerator sys ε true K)`. -/
@[simp] theorem dualCumulant_empty_right (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K : Finset (Fin m)) :
    dualCumulant sys ε t K ∅ (Finset.disjoint_empty_right K) =
      NormedSpace.exp (t • dualSubsetGenerator sys ε true K) := by
  let S : Finset (ClusterElem (∅ : Finset (Fin m))) := Finset.univ
  have hS : S = {none} := by
    ext o; cases o with
    | none => exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton_self _)
    | some z => exact absurd z.2 (Finset.notMem_empty _)
  have hSne : S.Nonempty := ⟨none, Finset.mem_univ none⟩
  have huniq : ∀ P : Finpartition S, P = ⊤ := fun P ↦ (Finpartition.card_parts_eq_one_iff
    hSne.ne_empty).1 (Nat.le_antisymm ((Finpartition.card_mono (bot_le : ⊥ ≤ P)).trans_eq
      ((Finpartition.card_bot S).trans (by rw [hS, Finset.card_singleton])))
      (P.parts_nonempty hSne.ne_empty).card_pos)
  rw [dualCumulant_def]; change (∑ P ∈ (Finset.univ : Finset (Finpartition S)), _) = _
  rw [show (Finset.univ : Finset (Finpartition S)) = {⊤} by ext P; simp [huniq P],
    Finset.sum_singleton]
  have hparts : (⊤ : Finpartition S).parts = {S} := Finpartition.parts_top hSne.ne_empty
  have hprod := (noncommProd_congr' hparts (fun _ _ ↦ rfl)
    (pairwise_commute_exp_dualDecluster sys ε t (Finset.disjoint_empty_right K) ⊤) (by
      rw [← hparts]
      exact pairwise_commute_exp_dualDecluster sys ε t (Finset.disjoint_empty_right K) ⊤)).trans
    (by rw [Finset.noncommProd_singleton, show decluster K S = (true, K) by
      change decluster K (Finset.univ : Finset (ClusterElem (∅ : Finset (Fin m)))) = (true, K)
      rw [decluster_univ, Finset.union_empty]])
  rw [show #(⊤ : Finpartition S).parts = 1 by rw [hparts, Finset.card_singleton], tsub_self,
    pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_smul]
  exact hprod

/-- First-order free tracer dual cumulant `\mathfrak{A}_1^*(t, {◇}) = e^{t Λ_s^*(◇)}`
(`main.tex:648`). -/
theorem dualCumulant_zero_env (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) :
    dualCumulant sys ε t (∅ : Finset (Fin 0)) ∅ (Finset.disjoint_empty_right _) =
      NormedSpace.exp (t • dualTracerOp sys) := by
  rw [dualCumulant_empty_right, dualSubsetGenerator_true_empty]

/-- Clustered two-entity first-order dual cumulant `\mathfrak{A}_1^*(t, {◇, 1})`
(`main.tex:649-650`). -/
theorem dualCumulant_one_clustered (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) :
    dualCumulant sys ε t (Finset.univ : Finset (Fin 1)) ∅ (Finset.disjoint_empty_right _) =
      NormedSpace.exp (t • dualSubsetGenerator sys ε true Finset.univ) :=
  dualCumulant_empty_right sys ε t Finset.univ

/-- Second-order split dual cumulant `\mathfrak{A}_2^*(t, ◇, 1)` (`main.tex:651-653`). -/
theorem dualCumulant_two_split (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) :
    dualCumulant sys ε t (∅ : Finset (Fin 1)) Finset.univ (Finset.disjoint_empty_left _) =
      NormedSpace.exp (t • dualSubsetGenerator sys ε true Finset.univ) -
        (NormedSpace.exp (t • dualSubsetGenerator sys ε true ∅)).comp
          (NormedSpace.exp (t • dualSubsetGenerator sys ε false Finset.univ)) := by
  let Z1 : Finset (Fin 1) := Finset.univ
  let a : ClusterElem Z1 := none; let b : ClusterElem Z1 := some ⟨0, Finset.mem_univ 0⟩
  let S : Finset (ClusterElem Z1) := Finset.univ
  have hab : a ≠ b := by simp [a, b]
  have hS : S = {a, b} := by
    ext o; cases o with
    | none => simp [S, a]
    | some z =>
      simp [S, show z = ⟨0, Finset.mem_univ 0⟩ from Subtype.ext (Fin.eq_zero z.1), b]
  have hSne : S.Nonempty := ⟨a, Finset.mem_univ a⟩
  have hcardS : #S = 2 := by rw [hS, Finset.card_pair hab]
  have htop_parts : (⊤ : Finpartition S).parts = {S} := Finpartition.parts_top hSne.ne_empty
  have hbot_parts : (⊥ : Finpartition S).parts = {{a}, {b}} := by
    ext C; rw [Finpartition.mem_bot_iff, hS]; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩ <;> simp, by
      rintro (rfl | rfl) <;> [exact ⟨a, Or.inl rfl, rfl⟩; exact ⟨b, Or.inr rfl, rfl⟩]⟩
  have htop_ne_bot : (⊤ : Finpartition S) ≠ ⊥ := fun h ↦ by
    have hc := congrArg (fun P : Finpartition S ↦ #P.parts) h
    rw [htop_parts, Finset.card_singleton, Finpartition.card_bot, hcardS] at hc; omega
  have huniv_part : (Finset.univ : Finset (Finpartition S)) = {⊤, ⊥} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have := (P.parts_nonempty hSne.ne_empty).card_pos
    have := (Finpartition.card_mono (bot_le : ⊥ ≤ P)).trans_eq
      ((Finpartition.card_bot S).trans hcardS)
    rcases (by omega : #P.parts = 1 ∨ #P.parts = 2) with h1 | h2
    · exact Or.inl ((Finpartition.card_parts_eq_one_iff hSne.ne_empty).1 h1)
    · exact Or.inr (eq_of_le_of_not_lt bot_le fun hlt ↦ by
        have := Finpartition.bot_lt_iff_card_parts_lt.1 hlt; omega).symm
  have hdec_a : decluster (∅ : Finset (Fin 1)) {a} = (true, ∅) := by
    rw [decluster_def]; ext1 <;> simp [a]
  have hdec_b : decluster (∅ : Finset (Fin 1)) {b} = (false, Finset.univ) := by
    ext1; · simp [decluster_def, b]
    · ext i; simp [mem_snd_decluster, Fin.eq_zero i, b, Z1]
  have hdec_S : decluster (∅ : Finset (Fin 1)) S = (true, Finset.univ) := by
    change decluster ∅ (Finset.univ : Finset (ClusterElem Z1)) = (true, Finset.univ)
    rw [decluster_univ, Finset.empty_union]
  have htop_prod := (noncommProd_congr' htop_parts (fun _ _ ↦ rfl)
    (pairwise_commute_exp_dualDecluster sys ε t (Finset.disjoint_empty_left Z1) ⊤) (by
      rw [← htop_parts]
      exact pairwise_commute_exp_dualDecluster sys ε t (Finset.disjoint_empty_left Z1) ⊤)).trans
    (by rw [Finset.noncommProd_singleton, hdec_S])
  have hbot_prod := (noncommProd_congr' hbot_parts (fun _ _ ↦ rfl)
    (pairwise_commute_exp_dualDecluster sys ε t (Finset.disjoint_empty_left Z1) ⊥) (by
      rw [← hbot_parts]
      exact pairwise_commute_exp_dualDecluster sys ε t (Finset.disjoint_empty_left Z1) ⊥)).trans
    (by rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (fun h ↦
        hab (Finset.singleton_injective (Finset.mem_singleton.1 h))),
      Finset.noncommProd_singleton, ContinuousLinearMap.mul_def, hdec_a, hdec_b])
  rw [dualCumulant_def]; change (∑ P ∈ (Finset.univ : Finset (Finpartition S)), _) = _
  rw [huniv_part, Finset.sum_pair htop_ne_bot,
    show #(⊤ : Finpartition S).parts = 1 by rw [htop_parts, Finset.card_singleton],
    show #(⊥ : Finpartition S).parts = 2 by rw [Finpartition.card_bot, hcardS],
    htop_prod, hbot_prod]
  dsimp only
  simp only [show (1 : ℕ) - 1 = 0 by rfl, show (2 : ℕ) - 1 = 1 by rfl, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, one_smul, neg_one_smul,
    sub_eq_add_neg]

/-- At initial time `t = 0`, `dualCumulant` equals the identity if `Z = ∅` and `0` if
`Z.Nonempty`. -/
theorem dualCumulant_at_zero (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) :
    dualCumulant sys ε 0 K Z hKZ =
      if Z = ∅ then ContinuousLinearMap.id ℝ (Lp ℝ 1 (configMeasure μ m)) else 0 := by
  by_cases hZ : Z = ∅
  · subst hZ; simp only [↓reduceIte]
    rw [dualCumulant_empty_right, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def]
  · simp only [hZ, ↓reduceIte]; rw [dualCumulant_def]
    let S : Finset (ClusterElem Z) := Finset.univ
    have hSne : S.Nonempty := ⟨none, Finset.mem_univ none⟩
    have hprod1 : ∀ P : Finpartition S, P.parts.noncommProd
        (fun B ↦ NormedSpace.exp ((0 : ℝ) • dualSubsetGenerator sys ε (decluster K B).1
          (decluster K B).2))
        (pairwise_commute_exp_dualDecluster sys ε 0 hKZ P) = 1 := fun P ↦
      (P.parts.noncommProd_eq_pow_card _ (pairwise_commute_exp_dualDecluster sys ε 0 hKZ P) 1
        fun _ _ ↦ by
          rw [zero_smul ℝ (dualSubsetGenerator sys ε (decluster K _).1
            (decluster K _).2), NormedSpace.exp_zero]).trans (one_pow _)
    simp_rw [hprod1, ← IncidenceAlgebra.mu_top_finpartition (𝕜 := ℝ) hSne, ← Finset.sum_smul]
    have hbot_ne_top : (⊥ : Finpartition S) ≠ ⊤ := fun h ↦ by
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hZ
      have hp := congrArg (fun P : Finpartition S ↦ (some ⟨z, hz⟩ : ClusterElem Z) ∈ P.part none) h
      simp [Finpartition.part_bot, Finpartition.part_top, S] at hp
    change (∑ P ∈ (Finset.univ : Finset (Finpartition S)),
      (IncidenceAlgebra.mu ℝ : IncidenceAlgebra ℝ (Finpartition S)) P ⊤) • _ = 0
    rw [show (Finset.univ : Finset (Finpartition S)) = Finset.Icc ⊥ ⊤ by ext; simp,
      IncidenceAlgebra.sum_Icc_mu_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hbot_ne_top),
      zero_smul]

/-! #### Combinatorial Ordered-Bell Norm Bound -/

private lemma sum_pow_two_lt (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ]; omega

private lemma sum_filter_mem_parts_factorial {α : Type*} [DecidableEq α] {s B : Finset α}
    (hBs : B ⊆ s) (hBne : B.Nonempty) :
    (∑ P ∈ (Finset.univ : Finset (Finpartition s)).filter (B ∈ ·.parts), (#P.parts - 1)!) =
      ∑ Q : Finpartition (s \ B), (#Q.parts)! := by
  symm; refine Finset.sum_bij (fun Q _ ↦ Finpartition.disjUnionCompl hBs (⊤ : Finpartition B) Q)
    (fun Q _ ↦ by simp [Finpartition.parts_top hBne.ne_empty])
    (fun Q₁ _ Q₂ _ h ↦ Finpartition.ext_of_part fun x hx ↦ by
      rw [← Finpartition.part_disjUnionCompl_of_notMem hBs ⊤ Q₁ (Finset.mem_sdiff.1 hx).1
          (Finset.mem_sdiff.1 hx).2,
        ← Finpartition.part_disjUnionCompl_of_notMem hBs ⊤ Q₂ (Finset.mem_sdiff.1 hx).1
          (Finset.mem_sdiff.1 hx).2, h])
    (fun P hP ↦ ⟨(P.sdiffParts (Finset.singleton_subset_iff.2 (Finset.mem_filter.1 hP).2)).copy
      (by simp), Finset.mem_univ _, by
        ext C; simp [Finpartition.parts_top hBne.ne_empty,
          Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.2 (Finset.mem_filter.1 hP).2)]⟩)
    (fun Q _ ↦ by
      rw [Finpartition.card_parts_disjUnionCompl, Finpartition.parts_top hBne.ne_empty,
        Finset.card_singleton, Nat.add_sub_cancel_left])

private lemma sum_finpartition_factorial_le {α : Type*} [DecidableEq α] :
    ∀ m : ℕ, ∀ W : Finset α, #W = m → ∑ Q : Finpartition W, (#Q.parts)! ≤ 2 ^ m * m ! := by
  intro m; refine Nat.strongRecOn m fun m ih W hm ↦ ?_
  rcases m with _ | k
  · have hW : W = ∅ := Finset.card_eq_zero.1 hm; subst hW
    have huniq : (Finset.univ : Finset (Finpartition (∅ : Finset α))) = {⊥} := by
      ext Q; simpa using Finpartition.ext_of_part fun x hx ↦ (Finset.notMem_empty x hx).elim
    change (∑ Q ∈ (Finset.univ : Finset (Finpartition (∅ : Finset α))), (#Q.parts)!) ≤ _
    rw [huniq, Finset.sum_singleton, Finpartition.card_bot]; simp
  · have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    let Pset := W.powerset.filter Finset.Nonempty
    have hstep1 : (∑ Q : Finpartition W, (#Q.parts)!) =
        ∑ B ∈ Pset, ∑ Q ∈ (Finset.univ : Finset (Finpartition W)).filter (B ∈ ·.parts),
          (#Q.parts - 1)! := by
      have hQ : ∀ Q : Finpartition W, (#Q.parts)! =
          ∑ B ∈ Pset, if B ∈ Q.parts then (#Q.parts - 1)! else 0 := fun Q ↦ by
        have hsub : Q.parts ⊆ Pset := fun B hB ↦ Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Q.le hB), Q.nonempty_of_mem_parts hB⟩
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub,
          Finset.sum_const, smul_eq_mul, Nat.mul_factorial_pred
            (Q.parts_nonempty hWne.ne_empty).card_pos.ne']
      rw [Finset.sum_congr rfl fun Q _ ↦ hQ Q, Finset.sum_comm]
      simp only [Finset.sum_filter]
    have hstep2 : (∑ B ∈ Pset, ∑ Q ∈ (Finset.univ : Finset (Finpartition W)).filter
          (B ∈ ·.parts), (#Q.parts - 1)!) ≤
        ∑ B ∈ Pset, 2 ^ (k + 1 - #B) * (k + 1 - #B)! := Finset.sum_le_sum fun B hB ↦ by
      obtain ⟨hBW, hBne⟩ := Finset.mem_filter.1 hB
      have hBW' : B ⊆ W := Finset.mem_powerset.1 hBW
      rw [sum_filter_mem_parts_factorial hBW' hBne]
      exact ih (k + 1 - #B) (Nat.sub_lt (by omega) hBne.card_pos) (W \ B)
        (by rw [Finset.card_sdiff_of_subset hBW', hm])
    have hstep3 : (∑ B ∈ Pset, 2 ^ (k + 1 - #B) * (k + 1 - #B)!) =
        ∑ d ∈ Finset.Icc 1 (k + 1), (k + 1).choose d * (2 ^ (k + 1 - d) * (k + 1 - d)!) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 (k + 1)) (g := Finset.card)
        (fun B hB ↦ Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hB).2.card_pos,
          hm ▸ Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1)⟩)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
      have hfib : Pset.filter (fun B ↦ #B = d) = Finset.powersetCard d W := by
        ext B; simp only [Pset, Finset.mem_filter, Finset.powersetCard_eq_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h3⟩ ↦ ⟨⟨h1, Finset.card_pos.1 (by omega)⟩, h3⟩⟩
      rw [hfib, Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_powersetCard.1 hB).2],
        Finset.sum_const, Finset.card_powersetCard, hm, smul_eq_mul]
    have hstep4 : (∑ d ∈ Finset.Icc 1 (k + 1),
          (k + 1).choose d * (2 ^ (k + 1 - d) * (k + 1 - d)!)) ≤
        (k + 1)! * ∑ d ∈ Finset.Icc 1 (k + 1), 2 ^ (k + 1 - d) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
      calc (k + 1).choose d * (2 ^ (k + 1 - d) * (k + 1 - d)!)
          = ((k + 1).choose d * (k + 1 - d)!) * 2 ^ (k + 1 - d) := by ring
        _ ≤ (k + 1)! * 2 ^ (k + 1 - d) := Nat.mul_le_mul_right _
            ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos d))).trans_eq
              (Nat.choose_mul_factorial_mul_factorial (Finset.mem_Icc.1 hd).2))
    have hrev : (∑ d ∈ Finset.Icc 1 (k + 1), 2 ^ (k + 1 - d)) =
        ∑ j ∈ Finset.range (k + 1), 2 ^ j :=
      Finset.sum_bij (fun d _ ↦ k + 1 - d)
        (fun _ hd ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hd; omega))
        (fun _ h₁ _ h₂ h ↦ by have := Finset.mem_Icc.1 h₁; have := Finset.mem_Icc.1 h₂; omega)
        (fun j hj ↦ ⟨k + 1 - j, Finset.mem_Icc.2
          (by have := Finset.mem_range.1 hj; omega), by have := Finset.mem_range.1 hj; omega⟩)
        (fun _ _ ↦ rfl)
    exact hstep1.trans_le (hstep2.trans (hstep3.trans_le (hstep4.trans (by
      rw [hrev, mul_comm]; exact Nat.mul_le_mul_right _ (sum_pow_two_lt (k + 1)).le))))

private lemma sum_finpartition_pred_factorial_option_le {β : Type*} [DecidableEq β]
    (Z : Finset β) :
    (∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)), (#P.parts - 1)!) ≤
      2 ^ (#Z + 1) * (#Z)! := by
  let S : Finset (Option ↥Z) := Finset.univ; let R := S.erase none
  have hRcard : #R = #Z := by simp [R, S]
  have hpart : (∑ P : Finpartition S, (#P.parts - 1)!) =
      ∑ U ∈ R.powerset, ∑ P ∈ (Finset.univ : Finset (Finpartition S)).filter
        (insert none U ∈ ·.parts), (#P.parts - 1)! := by
    have hP : ∀ P : Finpartition S, (#P.parts - 1)! =
        ∑ U ∈ R.powerset, if insert none U ∈ P.parts then (#P.parts - 1)! else 0 := fun P ↦ by
      have hU : P.part none = insert none (P.part none \ {none}) := by
        ext o; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun ho ↦ by by_cases h : o = none; exacts [Or.inl h, Or.inr ⟨ho, h⟩],
          by rintro (rfl | ⟨ho, _⟩); exacts [P.mem_part (Finset.mem_univ none), ho]⟩
      have hmemR : P.part none \ {none} ∈ R.powerset := Finset.mem_powerset.2 fun o ho ↦
        Finset.mem_erase.2 ⟨mt Finset.mem_singleton.2 (Finset.mem_sdiff.1 ho).2, Finset.mem_univ o⟩
      have huniq : ∀ U ∈ R.powerset, insert none U ∈ P.parts ↔ U = P.part none \ {none} :=
        fun U hUR ↦ ⟨fun hins ↦ by
          have hp := P.part_eq_of_mem hins (Finset.mem_insert_self none U)
          have hnot : none ∉ U := fun hn ↦
            (Finset.mem_erase.1 (Finset.mem_powerset.1 hUR hn)).1 rfl
          ext o; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          refine ⟨fun hoU ↦ ⟨hp ▸ Finset.mem_insert_of_mem hoU,
            fun hm ↦ hnot (hm ▸ hoU)⟩, fun ⟨ho1, ho2⟩ ↦ ?_⟩
          rcases Finset.mem_insert.1 (hp ▸ ho1) with rfl | hoU
          · exact absurd rfl ho2
          · exact hoU,
          fun hEq ↦ hEq ▸ hU ▸ P.part_mem.2 (Finset.mem_univ none)⟩
      rw [← Finset.sum_filter, show R.powerset.filter (fun U ↦ insert none U ∈ P.parts) =
          {P.part none \ {none}} by
        ext U; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ (huniq U h1).1 h2, fun h ↦ h ▸ ⟨hmemR, (huniq _ hmemR).2 rfl⟩⟩,
        Finset.sum_singleton]
    rw [Finset.sum_congr rfl fun P _ ↦ hP P, Finset.sum_comm]; simp only [Finset.sum_filter]
  have hle1 : (∑ U ∈ R.powerset, ∑ P ∈ (Finset.univ : Finset (Finpartition S)).filter
        (insert none U ∈ ·.parts), (#P.parts - 1)!) ≤
      ∑ U ∈ R.powerset, 2 ^ (#Z - #U) * (#Z - #U)! := Finset.sum_le_sum fun U hUR ↦ by
    have hsubS : insert none U ⊆ S := fun _ _ ↦ Finset.mem_univ _
    rw [sum_filter_mem_parts_factorial hsubS (Finset.insert_nonempty none U)]
    have hnot : none ∉ U := fun hn ↦ (Finset.mem_erase.1 (Finset.mem_powerset.1 hUR hn)).1 rfl
    have hleU : #U ≤ #Z := hRcard ▸ Finset.card_le_card (Finset.mem_powerset.1 hUR)
    exact sum_finpartition_factorial_le (#Z - #U) (S \ insert none U) (by
      rw [Finset.card_sdiff_of_subset hsubS, Finset.card_insert_of_notMem hnot,
        show #S = #Z + 1 by simp [S]]; omega)
  have hle2 : (∑ U ∈ R.powerset, 2 ^ (#Z - #U) * (#Z - #U)!) =
      ∑ d ∈ Finset.range (#Z + 1), (#Z).choose d * (2 ^ (#Z - d) * (#Z - d)!) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (#Z + 1)) (g := Finset.card)
      (fun U hU ↦ Finset.mem_range.2 (Nat.lt_succ_of_le
        (hRcard ▸ Finset.card_le_card (Finset.mem_powerset.1 hU))))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.powersetCard_eq_filter,
      Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_powersetCard.1 hU).2],
      Finset.sum_const, Finset.card_powersetCard, hRcard, smul_eq_mul]
  have hle3 : (∑ d ∈ Finset.range (#Z + 1), (#Z).choose d * (2 ^ (#Z - d) * (#Z - d)!)) ≤
      (#Z)! * ∑ d ∈ Finset.range (#Z + 1), 2 ^ (#Z - d) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
    calc (#Z).choose d * (2 ^ (#Z - d) * (#Z - d)!)
        = ((#Z).choose d * (#Z - d)!) * 2 ^ (#Z - d) := by ring
      _ ≤ (#Z)! * 2 ^ (#Z - d) := Nat.mul_le_mul_right _
          ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos d))).trans_eq
            (Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.1 hd))))
  have h2 : (∑ d ∈ Finset.range (#Z + 1), 2 ^ (#Z - d)) =
      ∑ j ∈ Finset.range (#Z + 1), 2 ^ j := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun k ↦ 2 ^ k) (#Z + 1)
  exact hpart.trans_le (hle1.trans (hle2.trans_le (hle3.trans (by
    rw [h2, mul_comm]; exact Nat.mul_le_mul_right _ (sum_pow_two_lt (#Z + 1)).le))))

/-- Combinatorial `L^1` operator norm bound `‖dualCumulant sys ε t K Z hKZ‖ ≤ 2 ^ (#Z + 1) * (#Z)!`
for `0 ≤ ε` and `0 ≤ t`. -/
theorem norm_dualCumulant_le (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    {m : ℕ} (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) :
    ‖dualCumulant sys ε t K Z hKZ‖ ≤ (2 : ℝ) ^ (#Z + 1) * ((#Z)! : ℝ) := by
  rw [dualCumulant_def]
  calc ‖∑ P : Finpartition (Finset.univ : Finset (ClusterElem Z)),
          ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) • P.parts.noncommProd
            (fun B ↦ NormedSpace.exp (t • dualSubsetGenerator sys ε (decluster K B).1
              (decluster K B).2)) (pairwise_commute_exp_dualDecluster sys ε t hKZ P)‖
      ≤ ∑ P : Finpartition (Finset.univ : Finset (ClusterElem Z)), (((#P.parts - 1)! : ℕ) : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        have hp : ‖P.parts.noncommProd _ (pairwise_commute_exp_dualDecluster sys ε t hKZ P)‖ ≤ 1 :=
          P.parts.noncommProd_induction _ _ (fun T ↦ ‖T‖ ≤ 1)
            (fun A B hA hB ↦ (ContinuousLinearMap.opNorm_comp_le A B).trans
              ((mul_le_mul hA hB (norm_nonneg B) zero_le_one).trans_eq (one_mul 1)))
            ContinuousLinearMap.norm_id_le fun B _ ↦ norm_exp_dualSubsetGenerator_le sys hε ht _ _
        exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq (mul_one _)
    _ ≤ (2 : ℝ) ^ (#Z + 1) * ((#Z)! : ℝ) :=
        by exact_mod_cast sum_finpartition_pred_factorial_option_le Z

/-! #### Bilinear Cumulant Pairing and Sector Symmetry -/

private lemma integral_noncommProd_adjoint {ι X : Type*} [MeasurableSpace X]
    {ν : Measure X} (s : Finset ι)
    (Eobs : ι → BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ)
    (Edual : ι → Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 ν)
    (cObs : (s : Set ι).Pairwise (Function.onFun Commute Eobs))
    (cDual : (s : Set ι).Pairwise (Function.onFun Commute Edual))
    (hadj : ∀ i ∈ s, ∀ b f, ∫ x, (Eobs i b) x * f x ∂ν = ∫ x, b x * (Edual i f) x ∂ν)
    (b : BoundedBorelMap X ℝ) (f : Lp ℝ 1 ν) :
    (∫ x, (s.noncommProd Eobs cObs b) x * f x ∂ν) =
      ∫ x, b x * (s.noncommProd Edual cDual f) x ∂ν := by
  classical
  induction s using Finset.induction_on generalizing b f with
  | empty => simp [Finset.noncommProd_empty]
  | insert a s ha ih =>
    have hcomm_a : Commute (Edual a)
        (s.noncommProd Edual (cDual.mono fun _ ↦ Finset.mem_insert_of_mem)) :=
      s.noncommProd_commute Edual _ (Edual a) fun j hj ↦
        cDual (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))
    rw [Finset.noncommProd_insert_of_notMem s a Eobs cObs ha,
      Finset.noncommProd_insert_of_notMem s a Edual cDual ha, hcomm_a.eq,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hadj a (Finset.mem_insert_self a s),
      ih _ _ (fun i hi ↦ hadj i (Finset.mem_insert_of_mem hi)),
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Bilinear pairing identity for a partition-block product of subset semigroups. -/
theorem integral_noncommProd_exp_obsSubsetGenerator_mul_eq (sys : TwoBodyOpenSystem Ω μ)
    (ε t : ℝ) {m : ℕ} (K Z : Finset (Fin m)) (hKZ : Disjoint K Z)
    (P : Finpartition (Finset.univ : Finset (ClusterElem Z)))
    (b : BoundedBorelMap (Config Ω m) ℝ) (f : Lp ℝ 1 (configMeasure μ m))
    (cObs : (P.parts : Set (Finset (ClusterElem Z))).Pairwise
      (Function.onFun Commute fun B ↦
        NormedSpace.exp (t • obsSubsetGenerator sys ε (decluster K B).1
          (decluster K B).2)) := pairwise_commute_exp_obsDecluster sys ε t hKZ P) :
    (∫ x : Config Ω m,
        (P.parts.noncommProd
          (fun B ↦ NormedSpace.exp (t • obsSubsetGenerator sys ε (decluster K B).1
            (decluster K B).2)) cObs b) x * f x ∂(configMeasure μ m)) =
      ∫ x : Config Ω m,
        b x * (P.parts.noncommProd
          (fun B ↦ NormedSpace.exp (t • dualSubsetGenerator sys ε (decluster K B).1
            (decluster K B).2))
          (pairwise_commute_exp_dualDecluster sys ε t hKZ P) f) x ∂(configMeasure μ m) :=
  integral_noncommProd_adjoint P.parts _ _ cObs _
    (fun B _ ↦ integral_exp_obsSubsetGenerator_mul_eq sys ε t
      (decluster K B).1 (decluster K B).2) b f

private lemma integrable_bounded_mul_lp {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (b : BoundedBorelMap X ℝ) (f : Lp ℝ 1 ν) : Integrable (fun x ↦ b x * f x) ν := by
  refine ((L1.integrable_coeFn f).norm.const_mul ‖b‖).mono'
    (b.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with x; rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (BoundedBorelMap.norm_coe_le_norm b x) (norm_nonneg _)

private lemma integral_sum_adjoint_local {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) (A : ι → BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ)
    (B : ι → Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 ν)
    (hadj : ∀ i ∈ s, ∀ b f, ∫ x, (A i b) x * f x ∂ν = ∫ x, b x * (B i f) x ∂ν)
    (b : BoundedBorelMap X ℝ) (f : Lp ℝ 1 ν) :
    (∫ x, ((∑ i ∈ s, A i) b) x * f x ∂ν) = ∫ x, b x * ((∑ i ∈ s, B i) f) x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, FunLike.coe_zero, Pi.zero_apply, BoundedBorelMap.zero_apply,
      zero_mul, integral_zero]
    exact (integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 1 ν).mono fun x hx ↦ by
      rw [hx, Pi.zero_apply, mul_zero])).symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, FunLike.coe_add, FunLike.coe_add,
      Pi.add_apply, Pi.add_apply]
    have hL : (∫ x, (A i b + (∑ j ∈ s, A j) b) x * f x ∂ν) =
        (∫ x, (A i b) x * f x ∂ν) + ∫ x, ((∑ j ∈ s, A j) b) x * f x ∂ν := by
      simp only [BoundedBorelMap.add_apply, add_mul]
      exact integral_add (integrable_bounded_mul_lp _ f) (integrable_bounded_mul_lp _ f)
    have hR : (∫ x, b x * (B i f + (∑ j ∈ s, B j) f) x ∂ν) =
        (∫ x, b x * (B i f) x ∂ν) + ∫ x, b x * ((∑ j ∈ s, B j) f) x ∂ν := by
      have hae : (fun x ↦ b x * (B i f + (∑ j ∈ s, B j) f) x) =ᵐ[ν]
          fun x ↦ b x * (B i f) x + b x * ((∑ j ∈ s, B j) f) x :=
        (Lp.coeFn_add (B i f) ((∑ j ∈ s, B j) f)).mono fun x hx ↦ by
          dsimp only at hx ⊢; rw [hx, Pi.add_apply, mul_add]
      exact (integral_congr_ae hae).trans
        (integral_add (integrable_bounded_mul_lp b _) (integrable_bounded_mul_lp b _))
    rw [hL, hR, hadj i (Finset.mem_insert_self i s) b f,
      ih (fun j hj ↦ hadj j (Finset.mem_insert_of_mem hj))]

/-- Bilinear cumulant pairing identity between the observable cumulant sum and `dualCumulant`. -/
theorem integral_obsCumulantSum_mul_eq (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z)
    (b : BoundedBorelMap (Config Ω m) ℝ) (f : Lp ℝ 1 (configMeasure μ m))
    (cObs : ∀ P : Finpartition (Finset.univ : Finset (ClusterElem Z)),
      (P.parts : Set (Finset (ClusterElem Z))).Pairwise
        (Function.onFun Commute fun B ↦
          NormedSpace.exp (t • obsSubsetGenerator sys ε (decluster K B).1
            (decluster K B).2)) := pairwise_commute_exp_obsDecluster sys ε t hKZ) :
    (∫ x : Config Ω m,
        ((∑ P : Finpartition (Finset.univ : Finset (ClusterElem Z)),
          ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) •
            P.parts.noncommProd
              (fun B ↦ NormedSpace.exp (t • obsSubsetGenerator sys ε (decluster K B).1
                (decluster K B).2)) (cObs P)) b) x * f x ∂(configMeasure μ m)) =
      ∫ x : Config Ω m, b x * (dualCumulant sys ε t K Z hKZ f) x ∂(configMeasure μ m) := by
  rw [dualCumulant_def]
  refine integral_sum_adjoint_local Finset.univ _ _ (fun P _ b₀ f₀ ↦ ?_) b f
  let c : ℝ := (-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)
  change (∫ x, (c • P.parts.noncommProd _ (cObs P) b₀) x * f₀ x ∂(configMeasure μ m)) =
    ∫ x, b₀ x * (c • P.parts.noncommProd _ (pairwise_commute_exp_dualDecluster sys ε t hKZ P)
      f₀) x ∂(configMeasure μ m)
  have hL : (∫ x, (c • P.parts.noncommProd _ (cObs P) b₀) x * f₀ x ∂(configMeasure μ m)) =
      c * ∫ x, (P.parts.noncommProd _ (cObs P) b₀) x * f₀ x ∂(configMeasure μ m) := by
    simp only [BoundedBorelMap.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul c _
  have hR : (∫ x, b₀ x * (c • P.parts.noncommProd _
        (pairwise_commute_exp_dualDecluster sys ε t hKZ P) f₀) x ∂(configMeasure μ m)) =
      c * ∫ x, b₀ x * (P.parts.noncommProd _ (pairwise_commute_exp_dualDecluster sys ε t hKZ P)
        f₀) x ∂(configMeasure μ m) := by
    have hae : (fun x ↦ b₀ x * (c • P.parts.noncommProd _
          (pairwise_commute_exp_dualDecluster sys ε t hKZ P) f₀) x) =ᵐ[configMeasure μ m]
        fun x ↦ c * (b₀ x * (P.parts.noncommProd _
          (pairwise_commute_exp_dualDecluster sys ε t hKZ P) f₀) x) :=
      (Lp.coeFn_smul c _).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, Pi.smul_apply, smul_eq_mul]; ring
    exact (integral_congr_ae hae).trans (integral_const_mul c _)
  rw [hL, hR, integral_noncommProd_exp_obsSubsetGenerator_mul_eq sys ε t K Z hKZ P b₀ f₀ (cObs P)]

/-- Environment-permutation symmetry preservation of the full-sector cumulant
`dualCumulant sys ε t ∅ Finset.univ` on `StateSector Ω μ m` (used in `\label{F_1(t)}`). -/
theorem mem_stateSector_dualCumulant_empty_univ (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    {m : ℕ} (f : StateSector Ω μ m) :
    dualCumulant sys ε t (∅ : Finset (Fin m)) Finset.univ (Finset.disjoint_empty_left _) f.1 ∈
      stateSectorSubmodule Ω μ m := by
  rw [mem_stateSectorSubmodule]; intro σ
  let U : Lp ℝ 1 (configMeasure μ m) →L[ℝ] Lp ℝ 1 (configMeasure μ m) :=
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv (Ω := Ω) σ)
      (measurePreserving_permuteEnv μ σ)).toContinuousLinearMap
  change U (dualCumulant sys ε t ∅ Finset.univ (Finset.disjoint_empty_left _) f.1) = _
  rw [dualCumulant_def]; simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
  let Z0 : Finset (Fin m) := Finset.univ
  let eOpt : ClusterElem Z0 ≃ ClusterElem Z0 := Equiv.optionCongr
    ⟨fun z ↦ ⟨σ z.1, Finset.mem_univ _⟩, fun z ↦ ⟨σ.symm z.1, Finset.mem_univ _⟩,
      fun z ↦ Subtype.ext (σ.symm_apply_apply z.1),
      fun z ↦ Subtype.ext (σ.apply_symm_apply z.1)⟩
  let S : Finset (ClusterElem Z0) := Finset.univ
  let ePart : Finpartition S ≃ Finpartition S := (Finpartition.orderIsoOfEquiv eOpt S).toEquiv.trans
    ⟨fun Q ↦ Q.copy (Finset.map_univ_equiv eOpt), fun Q ↦ Q.copy (Finset.map_univ_equiv eOpt).symm,
      fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  have hdec_map : ∀ B : Finset (ClusterElem Z0),
      ((decluster (∅ : Finset (Fin m)) B).1,
        (decluster (∅ : Finset (Fin m)) B).2.map σ.toEmbedding) =
      decluster (∅ : Finset (Fin m)) (B.map eOpt.toEmbedding) := fun B ↦ by
    ext1
    · dsimp only
      simp only [decluster_def, decide_eq_decide, Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun h ↦ ⟨none, h, rfl⟩,
        fun ⟨o, ho, h⟩ ↦ by cases o with | none => exact ho | some _ => cases h⟩
    · ext j; dsimp only
      simp only [Finset.mem_map, mem_snd_decluster, Equiv.toEmbedding_apply,
        Finset.notMem_empty, and_false, false_or]
      refine ⟨fun ⟨k, ⟨hk, hm⟩, hkj⟩ ↦ ⟨Finset.mem_univ j, some ⟨k, hk⟩, hm,
        congrArg (Option.some : ↥Z0 → ClusterElem Z0) (Subtype.ext hkj)⟩, fun ⟨_, o, hoB, ho⟩ ↦ ?_⟩
      cases o with | none => cases ho | some z => exact ⟨z.1, ⟨z.2, hoB⟩, congrArg Subtype.val
        (Option.some.inj ho)⟩
  let E (B : Finset (ClusterElem Z0)) :=
    NormedSpace.exp (t • dualSubsetGenerator sys ε (decluster (∅ : Finset (Fin m)) B).1
      (decluster (∅ : Finset (Fin m)) B).2)
  have hconj : ∀ B : Finset (ClusterElem Z0), U.comp (E B) = (E (B.map eOpt.toEmbedding)).comp U :=
    fun B ↦ ContinuousLinearMap.ext fun g ↦ by
      dsimp only [ContinuousLinearMap.comp_apply, U, E]; rw [← hdec_map B]
      exact compMeasurePreserving_exp_dualSubsetGenerator sys ε t
        (decluster (∅ : Finset (Fin m)) B).1 (decluster (∅ : Finset (Fin m)) B).2 σ g
  have hprod_conj : ∀ {s : Finset (Finset (Option ↥Z0))} (c₁) (c₂),
      U (s.noncommProd E c₁ f.1) =
        (s.image (Finset.map eOpt.toEmbedding)).noncommProd E c₂ f.1 := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [Finset.noncommProd_empty, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply, Finset.image_empty]
      exact (mem_stateSectorSubmodule Ω f.1).1 f.2 σ
    | insert a s ha ih =>
      intro c₁ c₂
      have ha' : a.map eOpt.toEmbedding ∉ s.image (Finset.map eOpt.toEmbedding) := by
        simpa [Finset.mem_image, (Finset.map_injective _).eq_iff] using ha
      have hcomm : ((insert (a.map eOpt.toEmbedding)
            (s.image (Finset.map eOpt.toEmbedding)) : Finset (Finset (Option ↥Z0))) :
            Set (Finset (Option ↥Z0))).Pairwise (Function.onFun Commute E) :=
        fun x hx y hy hxy ↦ c₂
          (by simpa only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq] using hx)
          (by simpa only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq] using hy) hxy
      have hsub : (s.image (Finset.map eOpt.toEmbedding) : Set (Finset (Option ↥Z0))) ⊆
          ↑(insert (a.map eOpt.toEmbedding) (s.image (Finset.map eOpt.toEmbedding))) :=
        Finset.coe_subset.2 (Finset.subset_insert _ _)
      rw [Finset.noncommProd_insert_of_notMem s a E c₁ ha, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, show U (E a _) = (U.comp (E a)) _ from rfl, hconj a,
        ContinuousLinearMap.comp_apply, ih _ (hcomm.mono hsub)]
      have hR := congrFun (congrArg DFunLike.coe
        ((noncommProd_congr' (Finset.image_insert _ a s) (fun _ _ ↦ rfl) c₂ hcomm).trans
          (Finset.noncommProd_insert_of_notMem _ _ E hcomm ha'))) f.1
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hR; exact hR.symm
  conv_rhs => rw [← Equiv.sum_comp ePart]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hcard : #(ePart P).parts = #P.parts := by
    simpa [ePart] using Finpartition.card_parts_orderIsoOfEquiv eOpt S P
  have hparts_eq : (ePart P).parts = P.parts.image (Finset.map eOpt.toEmbedding) := by
    ext C; simp [ePart, Finpartition.parts_orderIsoOfEquiv]
  have hc_img : ((P.parts.image (Finset.map eOpt.toEmbedding) : Finset (Finset (Option ↥Z0))) :
        Set (Finset (Option ↥Z0))).Pairwise (Function.onFun Commute E) := by
    rw [← hparts_eq]
    exact pairwise_commute_exp_dualDecluster sys ε t (Finset.disjoint_empty_left _) (ePart P)
  simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, hcard]
  exact congrArg _ ((hprod_conj _ hc_img).trans (congrFun (congrArg DFunLike.coe
    (noncommProd_congr' hparts_eq.symm (fun _ _ ↦ rfl) hc_img _)) f.1))

end DualCumulants

end

end Papers.arxiv_2412_09137
