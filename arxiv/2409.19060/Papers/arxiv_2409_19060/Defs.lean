module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.SpecialFunctions.Exponential

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped Matrix NNReal

public section

/-!
# Preliminaries on Causal Graph Discovery, Differential Privacy, and NOTEARS

Formalizes Section 2 (`\label{prelim}`, Definitions 1–4 and the NOTEARS continuous acyclicity
objective and clipped-gradient `ℓ₂`-sensitivity bounds) of Bhattacharjee and Tandon (2024),
*CURATE: Scaling-up Differentially Private Causal Graph Discovery* (`arXiv:2409.19060v1`).
-/

section PGMAndCGD

variable {d n : ℕ} {α : Fin d → Type*}

/-- **Faithfulness assumption (Section 2, Definition 1, main.tex:175)**:
every conditional independence `(F_a ⊥_P F_b | S)` in `p` implies graphical `d`-separation
`(v_a ⊥_G v_b | S)` in `D` for distinct nodes `a ≠ b` outside `S`. -/
def IsFaithfulPGM [∀ v, Fintype (α v)]
    (D : Digraph (Fin d)) (p : (∀ v : Fin d, α v) → ℝ) : Prop :=
  ∀ (hp : IsProbDist p) (a b : Fin d) (S : Set (Fin d)),
    a ∉ S → b ∉ S → a ≠ b → configCondIndep hp {a} {b} S → D.DSeparated {a} {b} S

lemma isFaithfulPGM_def [∀ v, Fintype (α v)]
    (D : Digraph (Fin d)) (p : (∀ v : Fin d, α v) → ℝ) :
    IsFaithfulPGM D p =
      (∀ (hp : IsProbDist p) (a b : Fin d) (S : Set (Fin d)),
        a ∉ S → b ∉ S → a ≠ b → configCondIndep hp {a} {b} S → D.DSeparated {a} {b} S) := by rfl

lemma isFaithfulPGM_iff [∀ v, Fintype (α v)]
    (D : Digraph (Fin d)) (p : (∀ v : Fin d, α v) → ℝ) :
    IsFaithfulPGM D p ↔
      ∀ (hp : IsProbDist p) (a b : Fin d) (S : Set (Fin d)),
        a ∉ S → b ∉ S → a ≠ b → configCondIndep hp {a} {b} S → D.DSeparated {a} {b} S := by rfl

/-- **Definition 1 (Probabilistic Graphical Model, Section 2, main.tex:171–176)**:
a directed graph `D` on `d` feature vertices is a probabilistic graphical model for a joint
distribution `p` over `∀ v : Fin d, α v` when `p` factorizes into parent-conditioned factors
`∏ v, K v (x|_{Pa(v)}) (x v)` and satisfies the faithfulness condition `IsFaithfulPGM D p`. -/
def IsProbabilisticGraphicalModel [∀ v, Fintype (α v)]
    (D : Digraph (Fin d)) (p : (∀ v : Fin d, α v) → ℝ) : Prop :=
  HasBayesianFactorization D p ∧ IsFaithfulPGM D p

lemma isProbabilisticGraphicalModel_def [∀ v, Fintype (α v)]
    (D : Digraph (Fin d)) (p : (∀ v : Fin d, α v) → ℝ) :
    IsProbabilisticGraphicalModel D p =
      (HasBayesianFactorization D p ∧ IsFaithfulPGM D p) := by rfl

@[simp]
lemma isProbabilisticGraphicalModel_iff [∀ v, Fintype (α v)]
    (D : Digraph (Fin d)) (p : (∀ v : Fin d, α v) → ℝ) :
    IsProbabilisticGraphicalModel D p ↔
      HasBayesianFactorization D p ∧ IsFaithfulPGM D p := by rfl

lemma IsProbabilisticGraphicalModel.hasBayesianFactorization [∀ v, Fintype (α v)]
    {D : Digraph (Fin d)} {p : (∀ v : Fin d, α v) → ℝ}
    (hPGM : IsProbabilisticGraphicalModel D p) : HasBayesianFactorization D p :=
  hPGM.1

lemma IsProbabilisticGraphicalModel.isFaithfulPGM [∀ v, Fintype (α v)]
    {D : Digraph (Fin d)} {p : (∀ v : Fin d, α v) → ℝ}
    (hPGM : IsProbabilisticGraphicalModel D p) : IsFaithfulPGM D p :=
  hPGM.2

/-- An acyclic probabilistic graphical model satisfies the directed global Markov property
(Lauritzen–Verma–Pearl): every `d`-separation in `D` yields conditional independence under `p`. -/
theorem IsProbabilisticGraphicalModel.isDirectedGlobalMarkov
    [∀ v, Fintype (α v)]
    {D : Digraph (Fin d)} {p : (∀ v : Fin d, α v) → ℝ}
    (hPGM : IsProbabilisticGraphicalModel D p) (hp : IsProbDist p) (hD : D.IsAcyclic) :
    IsDirectedGlobalMarkov D (configCondIndep hp) :=
  HasBayesianFactorization.isDirectedGlobalMarkov hp hD hPGM.hasBayesianFactorization

/-- Non-vacuity witness for `IsProbabilisticGraphicalModel` on a nontrivial `Fin 2` DAG `0 → 1`. -/
theorem exists_isProbabilisticGraphicalModel_fin_two :
    ∃ (D : Digraph (Fin 2)) (p : (Fin 2 → Bool) → ℝ),
      D ≠ ⊥ ∧ D.IsAcyclic ∧ IsProbDist p ∧
        IsProbabilisticGraphicalModel (α := fun _ ↦ Bool) D p := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  let p : (Fin 2 → Bool) → ℝ := fun x ↦ if x 1 = x 0 then 3 / 8 else 1 / 8
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun z i ↦ if i = 0 then z.1 else z.2
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
  let K : ∀ v : Fin 2, (∀ _ : D.inNeighborSet v, Bool) → Bool → ℝ := fun v u b ↦
    if hv : v = 1 then
      if b = u ⟨0, Digraph.mem_inNeighborSet_iff.mpr ⟨rfl, hv⟩⟩ then 3 / 4 else 1 / 4
    else 1 / 2
  have hDne : D ≠ ⊥ := fun h ↦ by
    have hadj : D.Adj 0 1 := ⟨rfl, rfl⟩
    rw [h] at hadj
    exact hadj
  have hDacyc : D.IsAcyclic := by
    have hlt : ∀ {a b : Fin 2}, Relation.TransGen D.Adj a b → a < b := by
      intro a b hab
      induction hab with
      | single h => rcases h with ⟨rfl, rfl⟩; decide
      | tail _ h ih => rcases h with ⟨rfl, rfl⟩; exact lt_trans ih (by decide)
    intro v hv
    exact lt_irrefl v (hlt hv)
  have hK : IsCondProbTableFamily (α := fun _ ↦ Bool) D K := by
    intro v u
    rw [isProbDist_iff]
    rcases eq_or_ne v 0 with rfl | hv0
    · refine ⟨fun b ↦ by dsimp only [K]; norm_num, ?_⟩
      simp only [K, Fintype.sum_bool]
      norm_num
    · have hv1 : v = 1 := Fin.eq_one_of_ne_zero v hv0
      subst hv1
      refine ⟨fun b ↦ by dsimp only [K]; split_ifs <;> norm_num, ?_⟩
      simp only [K, Fintype.sum_bool]
      rcases Bool.dichotomy (u ⟨0, Digraph.mem_inNeighborSet_iff.mpr ⟨rfl, rfl⟩⟩) with hu | hu <;>
        simp [hu] <;> norm_num
  have hjoint : p = bayesianJointDist (α := fun _ ↦ Bool) D K := by
    funext x
    rw [bayesianJointDist_apply, Fin.prod_univ_two]
    dsimp only [p, K]
    rcases Bool.dichotomy (x 0) with hx0 | hx0 <;> rcases Bool.dichotomy (x 1) with hx1 | hx1 <;>
      simp [hx0, hx1] <;> norm_num
  have hp : IsProbDist p := by
    rw [isProbDist_iff]
    refine ⟨fun x ↦ by dsimp only [p]; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_equiv e.symm p (fun z ↦ if z.2 = z.1 then (3 / 8 : ℝ) else 1 / 8)
      (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  have hnot01 : ¬ configCondIndep hp ({0} : Set (Fin 2)) {1} ∅ := by
    rw [configCondIndep_iff_cylinderMarginal_of_disjoint hp (by simp)]
    push Not
    refine ⟨fun _ ↦ true, ?_⟩
    classical
    have hs1 : cylinderMarginal p (({0} : Set (Fin 2)) ∪ {1} ∪ ∅) (fun _ ↦ true) = 3 / 8 := by
      rw [cylinderMarginal_eq_sum]
      rw [Fintype.sum_equiv e.symm _
        (fun z ↦ if z.1 = true ∧ z.2 = true then (if z.2 = z.1 then (3 / 8 : ℝ) else 1 / 8)
          else 0)
        (fun y ↦ by
          dsimp only [e, p]
          simp [and_comm])]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num
    have hs2 : cylinderMarginal p (∅ : Set (Fin 2)) (fun _ ↦ true) = 1 := by
      rw [cylinderMarginal_eq_sum]
      simp only [Set.mem_empty_iff_false, false_imp_iff, implies_true, ↓reduceIte]
      exact hp.sum_eq_one
    have hs3 : cylinderMarginal p (({0} : Set (Fin 2)) ∪ ∅) (fun _ ↦ true) = 1 / 2 := by
      rw [cylinderMarginal_eq_sum]
      rw [Fintype.sum_equiv e.symm _
        (fun z ↦ if z.1 = true then (if z.2 = z.1 then (3 / 8 : ℝ) else 1 / 8) else 0)
        (fun y ↦ by dsimp only [e, p]; simp)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num
    have hs4 : cylinderMarginal p (({1} : Set (Fin 2)) ∪ ∅) (fun _ ↦ true) = 1 / 2 := by
      rw [cylinderMarginal_eq_sum]
      rw [Fintype.sum_equiv e.symm _
        (fun z ↦ if z.2 = true then (if z.2 = z.1 then (3 / 8 : ℝ) else 1 / 8) else 0)
        (fun y ↦ by dsimp only [e, p]; simp)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num
    rw [hs1, hs2, hs3, hs4]
    norm_num
  have hfaith : IsFaithfulPGM (α := fun _ ↦ Bool) D p := by
    intro hp' a b S ha hb hab hci
    have hS : S = ∅ := by
      ext v
      fin_cases a <;> fin_cases b <;> fin_cases v <;> simp_all
    subst hS
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact absurd hci hnot01
    · exact absurd ((isSemiGraphoid_configCondIndep hp').symm hci) hnot01
    · exact absurd rfl hab
  exact ⟨D, p, hDne, hDacyc, hp, ⟨K, hK, hjoint⟩, hfaith⟩

/-- **Definition 2 (Causal Graph Discovery, Section 2, main.tex:177–179)**:
A deterministic causal graph discovery (CGD) algorithm maps an `n`-sample observational dataset
on `d` features to a directed graph on `Fin d`. -/
abbrev CGDEstimator (n d : ℕ) (α : Fin d → Type*) :=
  (Fin n → ∀ v : Fin d, α v) → Digraph (Fin d)

/-- A randomized causal graph discovery (CGD) mechanism maps an `n`-sample observational dataset
on `d` features to a probability measure over directed graphs on `Fin d`. -/
abbrev RandomizedCGDEstimator (n d : ℕ) (α : Fin d → Type*)
    [MeasurableSpace (Digraph (Fin d))] :=
  (Fin n → ∀ v : Fin d, α v) → Measure (Digraph (Fin d))

end PGMAndCGD

section DifferentialPrivacy

variable {Z Y : Type*} [MeasurableSpace Y] {n m : ℕ}

/-- **Definition 3 (`(ε, δ)`-Differential Privacy, Section 2, main.tex:180–185)**:
A randomized mechanism `M : (Fin n → Z) → Measure Y` is `(ε, δ)`-differentially private if
for every pair of neighboring datasets `D, D'` differing in at most one record
(`InformationTheory.AdjacentDatasets D D'`), `M D` and `M D'` are `(ε, δ)`-indistinguishable. -/
def IsApproxDPMechanism (M : (Fin n → Z) → Measure Y) (ε δ : ℝ) : Prop :=
  IsDifferentiallyPrivate M ε δ

lemma isApproxDPMechanism_def (M : (Fin n → Z) → Measure Y) (ε δ : ℝ) :
    IsApproxDPMechanism M ε δ = IsDifferentiallyPrivate M ε δ := by rfl

@[simp]
lemma isApproxDPMechanism_iff (M : (Fin n → Z) → Measure Y) (ε δ : ℝ) :
    IsApproxDPMechanism M ε δ ↔ IsDifferentiallyPrivate M ε δ := by rfl

/-- Pure `ε`-differential privacy (`δ = 0`). -/
def IsPureDPMechanism (M : (Fin n → Z) → Measure Y) (ε : ℝ) : Prop :=
  IsDifferentiallyPrivate M ε 0

lemma isPureDPMechanism_def (M : (Fin n → Z) → Measure Y) (ε : ℝ) :
    IsPureDPMechanism M ε = IsDifferentiallyPrivate M ε 0 := by rfl

@[simp]
lemma isPureDPMechanism_iff (M : (Fin n → Z) → Measure Y) (ε : ℝ) :
    IsPureDPMechanism M ε ↔ IsDifferentiallyPrivate M ε 0 := by rfl

/-- Post-processing invariance of `(ε, δ)`-DP (Section 3.1, main.tex:227):
applying any measurable post-processing map preserves `(ε, δ)`-differential privacy. -/
theorem IsApproxDPMechanism.postProcess {Y' : Type*} [MeasurableSpace Y']
    {M : (Fin n → Z) → Measure Y} {ε δ : ℝ}
    (hM : IsApproxDPMechanism M ε δ) {g : Y → Y'} (hg : Measurable g) :
    IsApproxDPMechanism (fun D ↦ (M D).map g) ε δ :=
  IsDifferentiallyPrivate.map ((isApproxDPMechanism_iff M ε δ).mp hM) hg

/-- **Definition 4 (`ℓ₁`-sensitivity, Section 2, main.tex:187–192)**:
`Δ₁` bounds the `ℓ₁`-sensitivity of a vector-valued query `f : (Fin n → Z) → (Fin m → ℝ)`
if `∑ j, |f D j - f D' j| ≤ Δ₁` for all neighboring datasets `D, D'`. -/
def HasL1Sensitivity (f : (Fin n → Z) → (Fin m → ℝ)) (Δ₁ : ℝ) : Prop :=
  ∀ D D' : Fin n → Z, AdjacentDatasets D D' → ∑ j : Fin m, |f D j - f D' j| ≤ Δ₁

lemma hasL1Sensitivity_def (f : (Fin n → Z) → (Fin m → ℝ)) (Δ₁ : ℝ) :
    HasL1Sensitivity f Δ₁ =
      (∀ D D' : Fin n → Z, AdjacentDatasets D D' → ∑ j : Fin m, |f D j - f D' j| ≤ Δ₁) := by rfl

lemma hasL1Sensitivity_iff (f : (Fin n → Z) → (Fin m → ℝ)) (Δ₁ : ℝ) :
    HasL1Sensitivity f Δ₁ ↔
      ∀ D D' : Fin n → Z, AdjacentDatasets D D' → ∑ j : Fin m, |f D j - f D' j| ≤ Δ₁ := by rfl

/-- Scalar `ℓ₁`-sensitivity for a real-valued test statistic `f : (Fin n → Z) → ℝ`. -/
def HasScalarL1Sensitivity (f : (Fin n → Z) → ℝ) (Δ₁ : ℝ) : Prop :=
  ∀ D D' : Fin n → Z, AdjacentDatasets D D' → |f D - f D'| ≤ Δ₁

lemma hasScalarL1Sensitivity_def (f : (Fin n → Z) → ℝ) (Δ₁ : ℝ) :
    HasScalarL1Sensitivity f Δ₁ =
      (∀ D D' : Fin n → Z, AdjacentDatasets D D' → |f D - f D'| ≤ Δ₁) := by rfl

lemma hasScalarL1Sensitivity_iff (f : (Fin n → Z) → ℝ) (Δ₁ : ℝ) :
    HasScalarL1Sensitivity f Δ₁ ↔
      ∀ D D' : Fin n → Z, AdjacentDatasets D D' → |f D - f D'| ≤ Δ₁ := by rfl

/-- **Definition 4 (`ℓ₂`-sensitivity, Section 2, main.tex:187–192)**:
`Δ₂` bounds the `ℓ₂`-sensitivity of `f : (Fin n → Z) → (Fin m → ℝ)` if
`Real.sqrt (∑ j, (f D j - f D' j) ^ 2) ≤ Δ₂` for all neighboring datasets `D, D'`. -/
def HasL2Sensitivity (f : (Fin n → Z) → (Fin m → ℝ)) (Δ₂ : ℝ) : Prop :=
  ∀ D D' : Fin n → Z, AdjacentDatasets D D' →
    Real.sqrt (∑ j : Fin m, (f D j - f D' j) ^ 2) ≤ Δ₂

lemma hasL2Sensitivity_def (f : (Fin n → Z) → (Fin m → ℝ)) (Δ₂ : ℝ) :
    HasL2Sensitivity f Δ₂ =
      (∀ D D' : Fin n → Z, AdjacentDatasets D D' →
        Real.sqrt (∑ j : Fin m, (f D j - f D' j) ^ 2) ≤ Δ₂) := by rfl

lemma hasL2Sensitivity_iff (f : (Fin n → Z) → (Fin m → ℝ)) (Δ₂ : ℝ) :
    HasL2Sensitivity f Δ₂ ↔
      ∀ D D' : Fin n → Z, AdjacentDatasets D D' →
        Real.sqrt (∑ j : Fin m, (f D j - f D' j) ^ 2) ≤ Δ₂ := by rfl

lemma HasL1Sensitivity.nonneg [NeZero n] (f : (Fin n → Z) → (Fin m → ℝ)) {Δ₁ : ℝ}
    (hf : HasL1Sensitivity f Δ₁) (D : Fin n → Z) : 0 ≤ Δ₁ := by
  have h0 : (0 : ℝ) ≤ ∑ j : Fin m, |f D j - f D j| := by simp
  exact h0.trans ((hasL1Sensitivity_iff f Δ₁).mp hf D D (adjacentDatasets_refl D))

lemma HasScalarL1Sensitivity.nonneg [NeZero n] (f : (Fin n → Z) → ℝ) {Δ₁ : ℝ}
    (hf : HasScalarL1Sensitivity f Δ₁) (D : Fin n → Z) : 0 ≤ Δ₁ := by
  have h0 : (0 : ℝ) ≤ |f D - f D| := by simp
  exact h0.trans ((hasScalarL1Sensitivity_iff f Δ₁).mp hf D D (adjacentDatasets_refl D))

lemma HasL2Sensitivity.nonneg [NeZero n] (f : (Fin n → Z) → (Fin m → ℝ)) {Δ₂ : ℝ}
    (hf : HasL2Sensitivity f Δ₂) (D : Fin n → Z) : 0 ≤ Δ₂ := by
  have h0 : (0 : ℝ) ≤ Real.sqrt (∑ j : Fin m, (f D j - f D j) ^ 2) := by simp
  exact h0.trans ((hasL2Sensitivity_iff f Δ₂).mp hf D D (adjacentDatasets_refl D))

end DifferentialPrivacy

section NOTEARS

open scoped Matrix.Norms.Operator

variable {n d : ℕ}

/-- Squared Frobenius loss `ℓ(W; X) = (1 / (2n)) ∑_{r, c} (X_{r,c} - (X W)_{r,c})²`
(Section 2, main.tex:214). -/
noncomputable def notearsSquaredLoss (X : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ r : Fin n, ∑ c : Fin d, (X r c - (X * W) r c) ^ 2

lemma notearsSquaredLoss_def (X : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    notearsSquaredLoss X W =
      (1 / (2 * (n : ℝ))) * ∑ r : Fin n, ∑ c : Fin d, (X r c - (X * W) r c) ^ 2 := by rfl

lemma notearsSquaredLoss_nonneg (X : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ notearsSquaredLoss X W := by
  rw [notearsSquaredLoss_def]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg _

/-- Entrywise `ℓ₁` norm `‖W‖₁ = ∑_{i, j} |W_{i,j}|` (Section 2, main.tex:214). -/
def matrixEntryL1Norm (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, |W i j|

lemma matrixEntryL1Norm_def (W : Matrix (Fin d) (Fin d) ℝ) :
    matrixEntryL1Norm W = ∑ i : Fin d, ∑ j : Fin d, |W i j| := by rfl

lemma matrixEntryL1Norm_nonneg (W : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ matrixEntryL1Norm W := by
  rw [matrixEntryL1Norm_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _

/-- Smooth continuous acyclicity function `h(W) = tr(exp(W ⊙ W)) - d`
(Zheng et al. 2018; Section 3.2, main.tex:327). -/
noncomputable def notearsAcyclicity (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Matrix.trace (NormedSpace.exp (W ⊙ W)) - (d : ℝ)

lemma notearsAcyclicity_def (W : Matrix (Fin d) (Fin d) ℝ) :
    notearsAcyclicity W = Matrix.trace (NormedSpace.exp (W ⊙ W)) - (d : ℝ) := by rfl

/-- At the zero matrix `W = 0`, `h(0) = 0`. -/
@[simp]
theorem notearsAcyclicity_zero : notearsAcyclicity (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  rw [notearsAcyclicity_def]
  have h0 : (0 : Matrix (Fin d) (Fin d) ℝ) ⊙ (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
    ext i j; simp
  rw [h0, NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_fin, sub_self]

/-- Support directed graph of a `d × d` weight matrix `W`: `u → v` iff `W u v ≠ 0`. -/
def notearsSupportDigraph (W : Matrix (Fin d) (Fin d) ℝ) : Digraph (Fin d) where
  Adj u v := W u v ≠ 0

lemma notearsSupportDigraph_adj (W : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d) :
    (notearsSupportDigraph W).Adj u v ↔ W u v ≠ 0 := by rfl

private lemma hadamard_sq_pow_nonneg (W : Matrix (Fin d) (Fin d) ℝ) :
    ∀ (k : ℕ) (i j : Fin d), 0 ≤ ((W ⊙ W) ^ k) i j
  | 0, i, j => by
    by_cases hij : i = j <;> simp [hij]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (hadamard_sq_pow_nonneg W k i m) ?_
    simp [Matrix.hadamard_apply, mul_self_nonneg]

private lemma hadamard_sq_pow_pos_iff (W : Matrix (Fin d) (Fin d) ℝ) :
    ∀ (k : ℕ) (i j : Fin d),
      0 < ((W ⊙ W) ^ (k + 1)) i j ↔
        ∃ m : Fin d, ((k = 0 ∧ i = m) ∨ 0 < ((W ⊙ W) ^ k) i m) ∧ W m j ≠ 0
  | 0, i, j => by
    simp only [zero_add, pow_one, pow_zero, Matrix.hadamard_apply, mul_self_pos, ne_eq]
    constructor
    · intro h
      exact ⟨i, Or.inl ⟨trivial, rfl⟩, h⟩
    · rintro ⟨m, ⟨_, rfl⟩ | hm, hmj⟩
      · exact hmj
      · by_cases him : i = m
        · subst him; exact hmj
        · simp [him] at hm
  | k + 1, i, j => by
    rw [pow_succ (W ⊙ W) (k + 1), Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg (fun m _ ↦ mul_nonneg
        (hadamard_sq_pow_nonneg W (k + 1) i m) (by simp [Matrix.hadamard_apply, mul_self_nonneg]))]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, _, hm⟩
      have hsq : 0 ≤ (W ⊙ W) m j := by simp [Matrix.hadamard_apply, mul_self_nonneg]
      have hpos1 : 0 < ((W ⊙ W) ^ (k + 1)) i m := by
        by_contra hle
        push Not at hle
        have h0 : ((W ⊙ W) ^ (k + 1)) i m = 0 :=
          le_antisymm hle (hadamard_sq_pow_nonneg W (k + 1) i m)
        rw [h0, zero_mul] at hm
        exact lt_irrefl 0 hm
      have hpos2 : 0 < (W ⊙ W) m j := by
        by_contra hle
        push Not at hle
        have h0 : (W ⊙ W) m j = 0 := le_antisymm hle hsq
        rw [h0, mul_zero] at hm
        exact lt_irrefl 0 hm
      simp only [Matrix.hadamard_apply, mul_self_pos, ne_eq] at hpos2
      exact ⟨m, Or.inr hpos1, hpos2⟩
    · rintro ⟨m, ⟨h0, _⟩ | hpos1, hmj⟩
      · omega
      · refine ⟨m, Finset.mem_univ m, mul_pos hpos1 ?_⟩
        simp [Matrix.hadamard_apply, mul_self_pos, hmj]

private lemma hadamard_sq_pow_pos_iff_transGen (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (∃ k : ℕ, 0 < ((W ⊙ W) ^ (k + 1)) i j) ↔
      Relation.TransGen (notearsSupportDigraph W).Adj i j := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing i j with
    | zero =>
      obtain ⟨m, ⟨_, rfl⟩ | hm, hmj⟩ := (hadamard_sq_pow_pos_iff W 0 i j).mp hk
      · exact Relation.TransGen.single hmj
      · by_cases him : i = m
        · subst him; exact Relation.TransGen.single hmj
        · simp [him] at hm
    | succ k ih =>
      obtain ⟨m, ⟨h0, _⟩ | hm, hmj⟩ := (hadamard_sq_pow_pos_iff W (k + 1) i j).mp hk
      · omega
      · exact Relation.TransGen.tail (ih i m hm) hmj
  · intro htr
    induction htr with
    | single hij =>
      exact ⟨0, (hadamard_sq_pow_pos_iff W 0 i _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩, hij⟩⟩
    | tail _ hmj ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, (hadamard_sq_pow_pos_iff W (k + 1) _ _).mpr ⟨_, Or.inr hk, hmj⟩⟩

private noncomputable def matrixDiagCLM (i : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M i i
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
private lemma matrixDiagCLM_apply (i : Fin d) (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixDiagCLM i M = M i i := by rfl

/-- **NOTEARS Continuous Acyclicity Characterization (Zheng et al. 2018; Section 3.2,
main.tex:327)**:
`h(W) = tr(exp(W ⊙ W)) - d = 0` if and only if the support digraph `notearsSupportDigraph W`
is acyclic. -/
theorem notearsAcyclicity_eq_zero_iff (W : Matrix (Fin d) (Fin d) ℝ) :
    notearsAcyclicity W = 0 ↔ (notearsSupportDigraph W).IsAcyclic := by
  let A : Matrix (Fin d) (Fin d) ℝ := W ⊙ W
  have hsum_term : ∀ i : Fin d,
      Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (A ^ k) i i) := by
    intro i
    have hs := (matrixDiagCLM i).summable (NormedSpace.expSeries_summable' (𝕂 := ℝ) A)
    simpa [Matrix.smul_apply, smul_eq_mul] using hs
  have hexp_diag : ∀ i : Fin d,
      NormedSpace.exp A i i = 1 + ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ * (A ^ (k + 1)) i i := by
    intro i
    have hmap := (matrixDiagCLM i).map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) A)
    have hexp_eq : NormedSpace.exp A i i =
        ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (A ^ k) i i := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      simpa [Matrix.smul_apply, smul_eq_mul] using hmap
    rw [hexp_eq, (hsum_term i).tsum_eq_zero_add]
    simp
  have hacyc_eq : notearsAcyclicity W =
      ∑ i : Fin d, ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ * (A ^ (k + 1)) i i := by
    rw [notearsAcyclicity_def]
    change (∑ i : Fin d, NormedSpace.exp A i i) - (d : ℝ) = _
    simp_rw [hexp_diag]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, add_sub_cancel_left]
  have hnonneg_outer : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ * (A ^ (k + 1)) i i := by
    intro i _
    exact tsum_nonneg fun k ↦ mul_nonneg (by positivity) (hadamard_sq_pow_nonneg W (k + 1) i i)
  rw [hacyc_eq, Finset.sum_eq_zero_iff_of_nonneg hnonneg_outer]
  constructor
  · intro hzero v hcyc
    have htsum := hzero v (Finset.mem_univ v)
    have hs_shift : Summable (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * (A ^ (k + 1)) v v) :=
      (summable_nat_add_iff 1).mpr (hsum_term v)
    obtain ⟨k, hk⟩ := (hadamard_sq_pow_pos_iff_transGen W v v).mpr hcyc
    have hle_tsum := hs_shift.le_tsum k (fun m _ ↦
      mul_nonneg (by positivity) (hadamard_sq_pow_nonneg W (m + 1) v v))
    have hpos_term : 0 < ((k + 1).factorial : ℝ)⁻¹ * (A ^ (k + 1)) v v :=
      mul_pos (by positivity) hk
    linarith
  · intro hacyc i _
    have hz : (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * (A ^ (k + 1)) i i) = fun _ ↦ 0 := by
      funext k
      have hnot : ¬ 0 < ((W ⊙ W) ^ (k + 1)) i i := fun hk ↦
        hacyc i ((hadamard_sq_pow_pos_iff_transGen W i i).mp ⟨k, hk⟩)
      have hpow0 : ((W ⊙ W) ^ (k + 1)) i i = 0 :=
        le_antisymm (not_lt.mp hnot) (hadamard_sq_pow_nonneg W (k + 1) i i)
      simp [A, hpow0]
    rw [hz, tsum_zero]

/-- **NOTEARS Acyclicity Gradient (Zheng et al. 2018; Section 3.2, main.tex:329)**:
`∇h(W) = (exp(W ⊙ W))ᵀ ⊙ (2 • W)` under the Frobenius inner product `Matrix.frobInner`. -/
noncomputable def notearsAcyclicityGrad (W : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (NormedSpace.exp (W ⊙ W))ᵀ ⊙ (2 • W)

lemma notearsAcyclicityGrad_def (W : Matrix (Fin d) (Fin d) ℝ) :
    notearsAcyclicityGrad W = (NormedSpace.exp (W ⊙ W))ᵀ ⊙ (2 • W) := by rfl

/-- Continuous linear functional `H ↦ Matrix.frobInner G H` induced by a `d × d` real matrix `G`. -/
noncomputable def frobInnerCLM (G : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ((LinearMap.mk₂ ℝ (fun A B : Matrix (Fin d) (Fin d) ℝ ↦ Matrix.frobInner A B)
      (fun A₁ A₂ B ↦ Matrix.frobInner_add_left A₁ A₂ B)
      (fun c A B ↦ Matrix.frobInner_smul_left c A B)
      (fun A B₁ B₂ ↦ Matrix.frobInner_add_right A B₁ B₂)
      (fun c A B ↦ Matrix.frobInner_smul_right c A B))
    G).toContinuousLinearMap

lemma frobInnerCLM_def (G : Matrix (Fin d) (Fin d) ℝ) :
    frobInnerCLM G =
      ((LinearMap.mk₂ ℝ (fun A B : Matrix (Fin d) (Fin d) ℝ ↦ Matrix.frobInner A B)
          (fun A₁ A₂ B ↦ Matrix.frobInner_add_left A₁ A₂ B)
          (fun c A B ↦ Matrix.frobInner_smul_left c A B)
          (fun A B₁ B₂ ↦ Matrix.frobInner_add_right A B₁ B₂)
          (fun c A B ↦ Matrix.frobInner_smul_right c A B))
        G).toContinuousLinearMap := by rfl

@[simp]
lemma frobInnerCLM_apply (G H : Matrix (Fin d) (Fin d) ℝ) :
    frobInnerCLM G H = Matrix.frobInner G H := by rfl

lemma frobInnerCLM_add (G₁ G₂ : Matrix (Fin d) (Fin d) ℝ) :
    frobInnerCLM (G₁ + G₂) = frobInnerCLM G₁ + frobInnerCLM G₂ := by
  ext H
  simp

lemma frobInnerCLM_smul (c : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    frobInnerCLM (c • G) = c • frobInnerCLM G := by
  ext H
  simp

private lemma trace_expFDerivTerm_eq {d : ℕ} (M B : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    Matrix.trace (TauCeti.expFDerivTerm ℝ M k B) =
      Matrix.trace (((k.factorial : ℝ)⁻¹ • M ^ k) * B) := by
  rw [TauCeti.expFDerivTerm_apply, Matrix.trace_smul, Matrix.trace_sum]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      Matrix.trace (M ^ (k - i) * B * M ^ i) = Matrix.trace (M ^ k * B) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      Matrix.trace (M ^ (k - i) * B * M ^ i)
        = Matrix.trace (M ^ i * (M ^ (k - i) * B)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((M ^ i * M ^ (k - i)) * B) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (M ^ (i + (k - i)) * B) := by rw [← pow_add]
      _ = Matrix.trace (M ^ k * B) := by rw [Nat.add_sub_of_le hik]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hfac : ((k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℝ)⁻¹) = ((k.factorial : ℝ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_mul]
  calc
    (((k + 1).factorial : ℝ)⁻¹) * (((k + 1 : ℕ) : ℝ) * Matrix.trace (M ^ k * B))
      = (((k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℝ)⁻¹)) * Matrix.trace (M ^ k * B) := by ring
    _ = ((k.factorial : ℝ)⁻¹) * Matrix.trace (M ^ k * B) := by rw [hfac]

private lemma trace_expFDeriv_eq {d : ℕ} (M B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (TauCeti.expFDeriv ℝ M B) = Matrix.trace (NormedSpace.exp M * B) := by
  rw [TauCeti.expFDeriv_apply, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have htr : Matrix.trace (∑' k : ℕ, TauCeti.expFDerivTerm ℝ M k B) =
      ∑' k : ℕ, Matrix.trace (TauCeti.expFDerivTerm ℝ M k B) :=
    (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.map_tsum
      (TauCeti.summable_expFDerivTerm_apply M B)
  have htr2 : Matrix.trace ((∑' k : ℕ, (k.factorial : ℝ)⁻¹ • M ^ k) * B) =
      ∑' k : ℕ, Matrix.trace (((k.factorial : ℝ)⁻¹ • M ^ k) * B) := by
    have hmul : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • M ^ k) * B =
        ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • M ^ k) * B :=
      (Summable.tsum_mul_right B (NormedSpace.expSeries_summable' M)).symm
    rw [hmul]
    exact (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.map_tsum
      ((NormedSpace.expSeries_summable' M).mul_right B)
  exact htr.trans ((tsum_congr (trace_expFDerivTerm_eq M B)).trans htr2.symm)

/-- Fréchet derivative of `notearsAcyclicity` at `W`, showing that
`notearsAcyclicityGrad W = (exp(W ⊙ W))ᵀ ⊙ (2 • W)` is the exact gradient of `h(W)`. -/
theorem hasFDerivAt_notearsAcyclicity (W : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt notearsAcyclicity (frobInnerCLM (notearsAcyclicityGrad W)) W := by
  let hadBilin : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
      Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.mk₂ ℝ (fun A B : Matrix (Fin d) (Fin d) ℝ ↦ A ⊙ B)
      (fun A₁ A₂ B ↦ by ext i j; simp [add_mul])
      (fun c A B ↦ by ext i j; simp [mul_assoc])
      (fun A B₁ B₂ ↦ by ext i j; simp [mul_add])
      (fun c A B ↦ by ext i j; simp [mul_left_comm])
  let hadSq : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (hadBilin W + hadBilin.flip W).toContinuousLinearMap
  have hsq : HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X ⊙ X) hadSq W := by
    have hbil : IsBoundedBilinearMap ℝ (fun p : Matrix (Fin d) (Fin d) ℝ ×
        Matrix (Fin d) (Fin d) ℝ ↦ p.1 ⊙ p.2) :=
      { add_left := fun A₁ A₂ B ↦ by ext i j; simp [add_mul]
        smul_left := fun c A B ↦ by ext i j; simp [mul_assoc]
        add_right := fun A B₁ B₂ ↦ by ext i j; simp [mul_add]
        smul_right := fun c A B ↦ by ext i j; simp [mul_left_comm]
        bound := by
          refine ⟨1, zero_lt_one, fun A B ↦ ?_⟩
          rw [one_mul, Matrix.linfty_opNorm_def]
          have hsup : (Finset.univ.sup fun i : Fin d ↦ ∑ j : Fin d, ‖(A ⊙ B) i j‖₊) ≤
              ‖A‖₊ * ‖B‖₊ := by
            refine Finset.sup_le fun i _ ↦ ?_
            have hrowA : ∑ j : Fin d, ‖A i j‖₊ ≤ ‖A‖₊ := by
              have h1 := Finset.le_sup (f := fun i' : Fin d ↦ ∑ j : Fin d, ‖A i' j‖₊)
                (Finset.mem_univ i)
              exact_mod_cast (show ((∑ j : Fin d, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ ‖A‖ by
                rw [Matrix.linfty_opNorm_def]; exact_mod_cast h1)
            calc
              ∑ j : Fin d, ‖(A ⊙ B) i j‖₊
                = ∑ j : Fin d, ‖A i j‖₊ * ‖B i j‖₊ := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    simp [Matrix.hadamard_apply, nnNorm_mul]
              _ ≤ ∑ j : Fin d, ‖A i j‖₊ * ‖B‖₊ :=
                    Finset.sum_le_sum fun j _ ↦
                      mul_le_mul_of_nonneg_left
                        (by exact_mod_cast Matrix.norm_apply_le_linfty_opNorm B i j) zero_le
              _ = (∑ j : Fin d, ‖A i j‖₊) * ‖B‖₊ := (Finset.sum_mul _ _ _).symm
              _ ≤ ‖A‖₊ * ‖B‖₊ := mul_le_mul_of_nonneg_right hrowA zero_le
          exact_mod_cast hsup }
    have hcomp := (hbil.hasFDerivAt (W, W)).comp
      (f := fun X : Matrix (Fin d) (Fin d) ℝ ↦ (X, X)) W
      ((hasFDerivAt_id W).prodMk (hasFDerivAt_id W))
    exact hcomp.congr_fderiv (by ext H i j; rfl)
  have hexp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (W ⊙ W)).comp
    (f := fun X : Matrix (Fin d) (Fin d) ℝ ↦ X ⊙ X) W hsq
  have htr := ((Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.hasFDerivAt).comp W hexp
  have hsub := htr.sub_const (d : ℝ)
  refine hsub.congr_fderiv ?_
  ext H
  have hhad : hadSq H = (2 • W) ⊙ H := by
    ext i j
    dsimp only [hadSq, hadBilin, LinearMap.add_apply, LinearMap.flip_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.mk₂_apply, Matrix.hadamard_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.add_apply, Matrix.hadamard_apply]
    ring
  change Matrix.trace (TauCeti.expFDeriv ℝ (W ⊙ W) (hadSq H)) =
    Matrix.frobInner (notearsAcyclicityGrad W) H
  rw [hhad, trace_expFDeriv_eq, Matrix.frobInner_eq_sum, notearsAcyclicityGrad]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.hadamard_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Augmented Lagrangian score function `score(W, α)` for score-based CGD
(Section 3.2, Equation `(5)`, main.tex:322–324):
`score(W, α) = ℓ(W; X) + λ ‖W‖₁ + (ρ / 2) |h(W)|² + α h(W)`. -/
noncomputable def notearsScore (X : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (lam rho alpha : ℝ) : ℝ :=
  notearsSquaredLoss X W + lam * matrixEntryL1Norm W +
    (rho / 2) * |notearsAcyclicity W| ^ 2 + alpha * notearsAcyclicity W

lemma notearsScore_def (X : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (lam rho alpha : ℝ) :
    notearsScore X W lam rho alpha =
      notearsSquaredLoss X W + lam * matrixEntryL1Norm W +
        (rho / 2) * |notearsAcyclicity W| ^ 2 + alpha * notearsAcyclicity W := by rfl

/-- **NOTEARS Constrained Optimization Problem (Equation `(4)`,
main.tex:318–320)**:
`WStar` is a global minimizer of `notearsScore X · lam rho alpha` subject to the continuous
acyclicity constraint `notearsAcyclicity W = 0`. -/
def IsNotearsMinimizer (X : Matrix (Fin n) (Fin d) ℝ)
    (lam rho alpha : ℝ) (WStar : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  notearsAcyclicity WStar = 0 ∧
    ∀ W : Matrix (Fin d) (Fin d) ℝ, notearsAcyclicity W = 0 →
      notearsScore X WStar lam rho alpha ≤ notearsScore X W lam rho alpha

lemma isNotearsMinimizer_def (X : Matrix (Fin n) (Fin d) ℝ)
    (lam rho alpha : ℝ) (WStar : Matrix (Fin d) (Fin d) ℝ) :
    IsNotearsMinimizer X lam rho alpha WStar =
      (notearsAcyclicity WStar = 0 ∧
        ∀ W : Matrix (Fin d) (Fin d) ℝ, notearsAcyclicity W = 0 →
          notearsScore X WStar lam rho alpha ≤ notearsScore X W lam rho alpha) := by rfl

@[simp]
lemma isNotearsMinimizer_iff (X : Matrix (Fin n) (Fin d) ℝ)
    (lam rho alpha : ℝ) (WStar : Matrix (Fin d) (Fin d) ℝ) :
    IsNotearsMinimizer X lam rho alpha WStar ↔
      notearsAcyclicity WStar = 0 ∧
        ∀ W : Matrix (Fin d) (Fin d) ℝ, notearsAcyclicity W = 0 →
          notearsScore X WStar lam rho alpha ≤ notearsScore X W lam rho alpha := by rfl

/-- Non-vacuity witness for `IsNotearsMinimizer` on the zero design matrix `X = 0` (`lam ≥ 0`). -/
theorem exists_isNotearsMinimizer_zero {lam : ℝ} (hlam : 0 ≤ lam) (rho alpha : ℝ) :
    ∃ WStar : Matrix (Fin d) (Fin d) ℝ, IsNotearsMinimizer (0 : Matrix (Fin n) (Fin d) ℝ)
      lam rho alpha WStar := by
  refine ⟨0, notearsAcyclicity_zero, fun W hW ↦ ?_⟩
  rw [notearsScore_def, notearsScore_def, notearsAcyclicity_zero, hW]
  have h0 : notearsSquaredLoss (0 : Matrix (Fin n) (Fin d) ℝ) 0 = 0 := by
    rw [notearsSquaredLoss_def]
    simp
  have hl0 : matrixEntryL1Norm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
    rw [matrixEntryL1Norm_def]
    simp
  rw [h0, hl0]
  have hnonneg : 0 ≤ notearsSquaredLoss (0 : Matrix (Fin n) (Fin d) ℝ) W +
      lam * matrixEntryL1Norm W :=
    add_nonneg (notearsSquaredLoss_nonneg _ _) (mul_nonneg hlam (matrixEntryL1Norm_nonneg W))
  simp only [mul_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  linarith

/-- Zero out diagonal entries of a `d × d` weighted adjacency matrix (no self-loops). -/
def zeroDiag (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else W i j

@[simp]
lemma zeroDiag_apply (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    zeroDiag W i j = if i = j then 0 else W i j := by rfl

lemma zeroDiag_self (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    zeroDiag W i i = 0 := by simp

lemma zeroDiag_of_ne (W : Matrix (Fin d) (Fin d) ℝ) {i j : Fin d} (hij : i ≠ j) :
    zeroDiag W i j = W i j := by simp [hij]

@[simp]
lemma zeroDiag_zero :
    zeroDiag (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext i j
  simp

/-- Entrywise clipping of a `d × d` gradient matrix to `[-s / 2, s / 2]` so that the entrywise
difference between any two clipped per-sample gradients is at most `s`. -/
noncomputable def clipMatrix (s : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ max (-(s / 2)) (min (s / 2) (G i j))

lemma clipMatrix_def (s : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    clipMatrix s G = Matrix.of fun i j ↦ max (-(s / 2)) (min (s / 2) (G i j)) := by rfl

lemma clipMatrix_entry_sub_le {s : ℝ} (hs : 0 ≤ s) (G₁ G₂ : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    |clipMatrix s G₁ i j - clipMatrix s G₂ i j| ≤ s := by
  have h1a : -(s / 2) ≤ clipMatrix s G₁ i j := le_max_left _ _
  have h1b : clipMatrix s G₁ i j ≤ s / 2 := max_le (by linarith) (min_le_left _ _)
  have h2a : -(s / 2) ≤ clipMatrix s G₂ i j := le_max_left _ _
  have h2b : clipMatrix s G₂ i j ≤ s / 2 := max_le (by linarith) (min_le_left _ _)
  rw [abs_le]
  constructor <;> linarith

/-- Clipped empirical mean gradient `(1 / n) ∑_{k} clipMatrix s (g (D k))` over an
`n`-sample dataset `D : Fin n → Z` (Section 2, main.tex:216; NOLEAKS, Ma et al. 2022). -/
noncomputable def clippedGradAvg {Z : Type*} (g : Z → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (D : Fin n → Z) : Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹) • ∑ k : Fin n, clipMatrix s (g (D k))

lemma clippedGradAvg_def {Z : Type*} (g : Z → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (D : Fin n → Z) :
    clippedGradAvg g s D = ((n : ℝ)⁻¹) • ∑ k : Fin n, clipMatrix s (g (D k)) := by rfl

/-- **Clipped Gradient `ℓ₂`-Sensitivity Bound I (Section 2, main.tex:216)**:
for any per-sample gradient map `g : Z → ℝ^{d × d}` clipped at threshold `s ≥ 0` over an
`n`-sample dataset, the Frobenius `ℓ₂`-sensitivity of the empirical mean gradient satisfies
`Δ₂ ≤ d * s / n` (note `AdjacentDatasets D D'` automatically ensures `n > 0`). -/
theorem clippedGradAvg_frob_sensitivity_le {Z : Type*}
    (g : Z → Matrix (Fin d) (Fin d) ℝ) {s : ℝ} (hs : 0 ≤ s)
    {D D' : Fin n → Z} (hadj : AdjacentDatasets D D') :
    Matrix.matrixFrobNorm (clippedGradAvg g s D - clippedGradAvg g s D') ≤
      (d : ℝ) * s / (n : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := (adjacentDatasets_iff D D').mp hadj
  have hentry : ∀ i j : Fin d,
      |clippedGradAvg g s D i j - clippedGradAvg g s D' i j| ≤ s / (n : ℝ) := by
    intro i j
    simp only [clippedGradAvg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single k₀
        (fun k _ hk ↦ by simp [hk₀ k hk])
        (fun hk0 ↦ absurd (Finset.mem_univ k₀) hk0),
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (clipMatrix_entry_sub_le hs _ _ i j)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [Matrix.matrixFrobNorm_def]
  have hsum : ∑ i : Fin d, ∑ j : Fin d,
      ‖clippedGradAvg g s D i j - clippedGradAvg g s D' i j‖ ^ 2 ≤
      ((d : ℝ) * s / (n : ℝ)) ^ 2 := by
    calc
      ∑ i : Fin d, ∑ j : Fin d,
          ‖clippedGradAvg g s D i j - clippedGradAvg g s D' i j‖ ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d, (s / (n : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
      _ = ((d : ℝ) * s / (n : ℝ)) ^ 2 := by
          simp [Finset.sum_const]
          ring
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- **Clipped Gradient `ℓ₂`-Sensitivity Bound II (Section 2, main.tex:216)**:
when diagonal entries vanish (`zeroDiag`, no self-loops), the Frobenius `ℓ₂`-sensitivity of the
clipped empirical mean gradient improves to `Δ₂ ≤ √(d (d - 1)) * s / n`
(`AdjacentDatasets D D'` ensures `n > 0`). -/
theorem zeroDiag_clippedGradAvg_frob_sensitivity_le {Z : Type*}
    (g : Z → Matrix (Fin d) (Fin d) ℝ) {s : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ d)
    {D D' : Fin n → Z} (hadj : AdjacentDatasets D D') :
    Matrix.matrixFrobNorm (zeroDiag (clippedGradAvg g s D) - zeroDiag (clippedGradAvg g s D')) ≤
      Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := (adjacentDatasets_iff D D').mp hadj
  have hentry : ∀ i j : Fin d,
      |zeroDiag (clippedGradAvg g s D) i j - zeroDiag (clippedGradAvg g s D') i j| ≤
        if i = j then 0 else s / (n : ℝ) := by
    intro i j
    split_ifs with hij
    · simp [zeroDiag_apply, hij]
    · simp only [zeroDiag_apply, hij, ↓reduceIte, clippedGradAvg,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single k₀
          (fun k _ hk ↦ by simp [hk₀ k hk])
          (fun hk0 ↦ absurd (Finset.mem_univ k₀) hk0),
        abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (clipMatrix_entry_sub_le hs _ _ i j)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [Matrix.matrixFrobNorm_def]
  have hsum : ∑ i : Fin d, ∑ j : Fin d,
      ‖zeroDiag (clippedGradAvg g s D) i j - zeroDiag (clippedGradAvg g s D') i j‖ ^ 2 ≤
      (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ)) ^ 2 := by
    calc
      ∑ i : Fin d, ∑ j : Fin d,
          ‖zeroDiag (clippedGradAvg g s D) i j - zeroDiag (clippedGradAvg g s D') i j‖ ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d, (if i = j then (0 : ℝ) else (s / (n : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs with hij
          · simp [zeroDiag_apply, hij]
          · have h := hentry i j
            simp only [hij, ↓reduceIte] at h
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = ∑ i : Fin d, ((d : ℝ) - 1) * (s / (n : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have herase : ∑ j ∈ Finset.univ.erase i,
              (if i = j then (0 : ℝ) else (s / (n : ℝ)) ^ 2) =
              ∑ _j ∈ Finset.univ.erase i, (s / (n : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [Ne.symm (Finset.ne_of_mem_erase hj)]
          simp only [↓reduceIte, zero_add, herase, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
      _ = (d : ℝ) * ((d : ℝ) - 1) * (s / (n : ℝ)) ^ 2 := by
          simp [Finset.sum_const]; ring
      _ = (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ)) ^ 2 := by
          have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
            linarith
          have hsq : Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) ^ 2 = (d : ℝ) * ((d : ℝ) - 1) :=
            Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) hd1)
          calc
            (d : ℝ) * ((d : ℝ) - 1) * (s / (n : ℝ)) ^ 2
              = Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) ^ 2 * (s / (n : ℝ)) ^ 2 := by rw [hsq]
            _ = (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ)) ^ 2 := by ring
  have hrhs : 0 ≤ Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ) := by positivity
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hrhs)

end NOTEARS

end

end Papers.arxiv_2409_19060
