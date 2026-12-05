module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Leblanc, Aiky Rasolomanana, Marco
   Armenta, "Hidden Activations Are Not Enough: A General Approach to Neural Network
   Predictions", arXiv:2409.13163 (v1), https://arxiv.org/abs/2409.13163v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13163.QuiverInvariance

/-!
# Concrete 1-Hidden-Layer MLP Quiver and Network Formulas

This module formalizes the concrete 1-hidden-layer fully-connected MLP quiver `MLPVertex d h k`
and its feed-forward and induced-matrix formulas for Leblanc, Rasolomanana, and Armenta
(`arXiv:2409.13163v1`, Sections 1--4) under standard Lean axioms:

- the 1-hidden-layer fully-connected MLP quiver `MLPVertex d h k` and its network quiver
  structure `mlpNetworkQuiver hd hh hk`, together with acyclicity (`isAcyclic_mlpVertex`),
  source/sink/hidden characterizations, and vertex-sum splitting (`sum_mlpVertex`);
- general MLP weights `mlpWeights`, network constructor `mlpNetwork`, and closed-form formulas for
  hidden pre-activations (`mlpNetwork_preActivation_hid`), hidden activations
  (`mlpNetwork_activation_hid`), logits (`mlpNetwork_networkFunction_apply`), valid input domain
  (`mlpNetwork_validInput_iff`), and induced matrix entries (`mlpNetwork_inducedMatrix_apply`).

## Main declarations

- `Papers.arxiv_2409_13163.MLPVertex`, `Papers.arxiv_2409_13163.mlpVertexEquivSum`,
  `Papers.arxiv_2409_13163.mlpInHid`, `Papers.arxiv_2409_13163.mlpHidOut`
- `Papers.arxiv_2409_13163.sum_mlpVertex`, `Papers.arxiv_2409_13163.isAcyclic_mlpVertex`,
  `Papers.arxiv_2409_13163.mlpNetworkQuiver`
- `Papers.arxiv_2409_13163.mlpWeights`, `Papers.arxiv_2409_13163.mlpNetwork`,
  `Papers.arxiv_2409_13163.mlpNetwork_preActivation_hid`,
  `Papers.arxiv_2409_13163.mlpNetwork_activation_hid`,
  `Papers.arxiv_2409_13163.mlpNetwork_networkFunction_apply`,
  `Papers.arxiv_2409_13163.mlpNetwork_validInput_iff`,
  `Papers.arxiv_2409_13163.mlpNetwork_inducedMatrix_apply`

## Source correspondence

- `main.tex` (`arXiv:2409.13163v1`), Section 1 (line 119),
  Section 2 (line 141), Section 3 (lines 181, 188), and Section 4 (lines 217--221, 275).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_13163

open scoped BigOperators

/-! ### Concrete 1-hidden-layer MLP quiver -/

/-- Vertices of a 1-hidden-layer fully-connected MLP quiver with `d` input neurons, `h` hidden
neurons, and `k` output neurons. -/
inductive MLPVertex (d h k : ℕ) : Type
  | /-- Input (source) neuron `i`. -/ inp : Fin d → MLPVertex d h k
  | /-- Hidden neuron `m`. -/ hid : Fin h → MLPVertex d h k
  | /-- Output (sink) neuron `j`. -/ out : Fin k → MLPVertex d h k
  deriving DecidableEq

/-- Equivalence identifying `MLPVertex d h k` with `(Fin d ⊕ Fin h) ⊕ Fin k`. -/
def mlpVertexEquivSum (d h k : ℕ) : MLPVertex d h k ≃ (Fin d ⊕ Fin h) ⊕ Fin k where
  toFun
    | .inp i => Sum.inl (Sum.inl i)
    | .hid m => Sum.inl (Sum.inr m)
    | .out j => Sum.inr j
  invFun
    | Sum.inl (Sum.inl i) => .inp i
    | Sum.inl (Sum.inr m) => .hid m
    | Sum.inr j => .out j
  left_inv q := by cases q <;> rfl
  right_inv q := by rcases q with (i | m) | j <;> rfl

/-- Forward application of `mlpVertexEquivSum` on `.inp i`. -/
@[simp]
theorem mlpVertexEquivSum_inp (d h k : ℕ) (i : Fin d) :
    mlpVertexEquivSum d h k (.inp i) = Sum.inl (Sum.inl i) := by
  rfl

/-- Forward application of `mlpVertexEquivSum` on `.hid m`. -/
@[simp]
theorem mlpVertexEquivSum_hid (d h k : ℕ) (m : Fin h) :
    mlpVertexEquivSum d h k (.hid m) = Sum.inl (Sum.inr m) := by
  rfl

/-- Forward application of `mlpVertexEquivSum` on `.out j`. -/
@[simp]
theorem mlpVertexEquivSum_out (d h k : ℕ) (j : Fin k) :
    mlpVertexEquivSum d h k (.out j) = Sum.inr j := by
  rfl

/-- `Fintype` instance on `MLPVertex d h k` transported along `mlpVertexEquivSum`. -/
instance instFintypeMLPVertex (d h k : ℕ) : Fintype (MLPVertex d h k) :=
  Fintype.ofEquiv _ (mlpVertexEquivSum d h k).symm

/-- `Quiver` structure on `MLPVertex d h k` with a single arrow from each `.inp i` to each
`.hid m` and from each `.hid m` to each `.out j`. -/
instance instQuiverMLPVertex (d h k : ℕ) : Quiver (MLPVertex d h k) where
  Hom u v :=
    match u, v with
    | .inp _, .hid _ => PUnit
    | .hid _, .out _ => PUnit
    | _, _ => Empty

/-- Finite arrow types between any two vertices of `MLPVertex d h k`. -/
instance instFintypeMLPHom (d h k : ℕ) : ∀ u v : MLPVertex d h k, Fintype (u ⟶ v)
  | .inp _, .inp _ => inferInstanceAs (Fintype Empty)
  | .inp _, .hid _ => inferInstanceAs (Fintype PUnit)
  | .inp _, .out _ => inferInstanceAs (Fintype Empty)
  | .hid _, .inp _ => inferInstanceAs (Fintype Empty)
  | .hid _, .hid _ => inferInstanceAs (Fintype Empty)
  | .hid _, .out _ => inferInstanceAs (Fintype PUnit)
  | .out _, .inp _ => inferInstanceAs (Fintype Empty)
  | .out _, .hid _ => inferInstanceAs (Fintype Empty)
  | .out _, .out _ => inferInstanceAs (Fintype Empty)

/-- Unique arrow from input vertex `.inp i` to hidden vertex `.hid m`. -/
def mlpInHid {d h k : ℕ} (i : Fin d) (m : Fin h) : (.inp i : MLPVertex d h k) ⟶ .hid m :=
  PUnit.unit

/-- Unique arrow from hidden vertex `.hid m` to output vertex `.out j`. -/
def mlpHidOut {d h k : ℕ} (m : Fin h) (j : Fin k) : (.hid m : MLPVertex d h k) ⟶ .out j :=
  PUnit.unit

/-- Uniqueness of the arrow from `.inp i` to `.hid m` in `MLPVertex d h k`. -/
instance instUniqueMLPHomInHid {d h k : ℕ} (i : Fin d) (m : Fin h) :
    Unique ((.inp i : MLPVertex d h k) ⟶ .hid m) :=
  inferInstanceAs (Unique PUnit)

/-- Uniqueness of the arrow from `.hid m` to `.out j` in `MLPVertex d h k`. -/
instance instUniqueMLPHomHidOut {d h k : ℕ} (m : Fin h) (j : Fin k) :
    Unique ((.hid m : MLPVertex d h k) ⟶ .out j) :=
  inferInstanceAs (Unique PUnit)

/-- Absence of incoming arrows into any input vertex `.inp i` of `MLPVertex d h k`. -/
instance instIsEmptyMLPHomToInp {d h k : ℕ} (u : MLPVertex d h k) (i : Fin d) :
    IsEmpty (u ⟶ .inp i) := by
  cases u <;> exact inferInstanceAs (IsEmpty Empty)

/-- Absence of outgoing arrows from any output vertex `.out j` of `MLPVertex d h k`. -/
instance instIsEmptyMLPHomFromOut {d h k : ℕ} (j : Fin k) (v : MLPVertex d h k) :
    IsEmpty (.out j ⟶ v) := by
  cases v <;> exact inferInstanceAs (IsEmpty Empty)

/-- Absence of direct skip arrows from `.inp i` to `.out j` in `MLPVertex d h k`. -/
instance instIsEmptyMLPHomInOut {d h k : ℕ} (i : Fin d) (j : Fin k) :
    IsEmpty ((.inp i : MLPVertex d h k) ⟶ .out j) :=
  inferInstanceAs (IsEmpty Empty)

/-- Absence of arrows between hidden vertices `.hid m₁` and `.hid m₂` in `MLPVertex d h k`. -/
instance instIsEmptyMLPHomHidHid {d h k : ℕ} (m₁ m₂ : Fin h) :
    IsEmpty ((.hid m₁ : MLPVertex d h k) ⟶ .hid m₂) :=
  inferInstanceAs (IsEmpty Empty)

/-- Every arrow type in `MLPVertex d h k` has at most one element. -/
instance instSubsingletonMLPHom {d h k : ℕ} : ∀ u v : MLPVertex d h k, Subsingleton (u ⟶ v)
  | .inp _, .inp _ => inferInstanceAs (Subsingleton Empty)
  | .inp _, .hid _ => inferInstanceAs (Subsingleton PUnit)
  | .inp _, .out _ => inferInstanceAs (Subsingleton Empty)
  | .hid _, .inp _ => inferInstanceAs (Subsingleton Empty)
  | .hid _, .hid _ => inferInstanceAs (Subsingleton Empty)
  | .hid _, .out _ => inferInstanceAs (Subsingleton PUnit)
  | .out _, .inp _ => inferInstanceAs (Subsingleton Empty)
  | .out _, .hid _ => inferInstanceAs (Subsingleton Empty)
  | .out _, .out _ => inferInstanceAs (Subsingleton Empty)

/-- Sum over all vertices of `MLPVertex d h k` splits into input, hidden, and output sums. -/
theorem sum_mlpVertex {d h k : ℕ} (f : MLPVertex d h k → ℝ) :
    (∑ q : MLPVertex d h k, f q) =
      (∑ i : Fin d, f (.inp i)) + (∑ m : Fin h, f (.hid m)) + (∑ j : Fin k, f (.out j)) := by
  calc
    (∑ q : MLPVertex d h k, f q)
        = ∑ s : (Fin d ⊕ Fin h) ⊕ Fin k, f ((mlpVertexEquivSum d h k).symm s) :=
          Fintype.sum_equiv (mlpVertexEquivSum d h k) f
            (fun s ↦ f ((mlpVertexEquivSum d h k).symm s))
            (fun q ↦ by simp)
    _ = (∑ i : Fin d, f (.inp i)) + (∑ m : Fin h, f (.hid m)) + (∑ j : Fin k, f (.out j)) := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          rfl

private def mlpRank {d h k : ℕ} : MLPVertex d h k → ℕ
  | .inp _ => 0
  | .hid _ => 1
  | .out _ => 2

private lemma mlpRank_lt_of_hom {d h k : ℕ} {u v : MLPVertex d h k} (α : u ⟶ v) :
    mlpRank u < mlpRank v := by
  cases u <;> cases v <;> first | exact Empty.elim α | simp [mlpRank]

private lemma mlpRank_le_of_path {d h k : ℕ} {u v : MLPVertex d h k}
    (p : Quiver.Path u v) : mlpRank u ≤ mlpRank v := by
  induction p with
  | nil => exact le_rfl
  | cons _ α ih => exact le_trans ih (le_of_lt (mlpRank_lt_of_hom α))

/-- The 1-hidden-layer MLP quiver `MLPVertex d h k` is acyclic. -/
theorem isAcyclic_mlpVertex (d h k : ℕ) : TauCeti.Quiver.IsAcyclic (MLPVertex d h k) := by
  rw [TauCeti.Quiver.isAcyclic_def]
  intro v p
  cases p with
  | nil => rfl
  | cons q α =>
    exact absurd (lt_of_le_of_lt (mlpRank_le_of_path q) (mlpRank_lt_of_hom α)) (lt_irrefl _)

/-- Every input vertex `.inp i` is a source vertex of `MLPVertex d h k`. -/
@[simp]
theorem isSource_mlpVertex_inp {d h k : ℕ} (i : Fin d) :
    TauCeti.Quiver.IsSource (.inp i : MLPVertex d h k) := by
  rw [TauCeti.Quiver.isSource_iff]
  intro u
  cases u <;> infer_instance

/-- Every output vertex `.out j` is a sink vertex of `MLPVertex d h k`. -/
@[simp]
theorem isSink_mlpVertex_out {d h k : ℕ} (j : Fin k) :
    TauCeti.Quiver.IsSink (.out j : MLPVertex d h k) := by
  rw [TauCeti.Quiver.isSink_iff]
  intro v
  cases v <;> infer_instance

/-- Characterization of source vertices in `MLPVertex d h k` when `0 < d` and `0 < h`. -/
theorem isSource_mlpVertex_iff {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (q : MLPVertex d h k) :
    TauCeti.Quiver.IsSource q ↔ ∃ i : Fin d, q = .inp i := by
  constructor
  · intro hq
    cases q with
    | inp i => exact ⟨i, rfl⟩
    | hid m =>
      exact False.elim ((hq.isEmpty_hom (.inp ⟨0, hd⟩)).false PUnit.unit)
    | out j =>
      exact False.elim ((hq.isEmpty_hom (.hid ⟨0, hh⟩)).false PUnit.unit)
  · rintro ⟨i, rfl⟩
    exact isSource_mlpVertex_inp i

/-- Characterization of sink vertices in `MLPVertex d h k` when `0 < h` and `0 < k`. -/
theorem isSink_mlpVertex_iff {d h k : ℕ} (hh : 0 < h) (hk : 0 < k) (q : MLPVertex d h k) :
    TauCeti.Quiver.IsSink q ↔ ∃ j : Fin k, q = .out j := by
  constructor
  · intro hq
    cases q with
    | inp i =>
      exact False.elim ((hq.isEmpty_hom (.hid ⟨0, hh⟩)).false PUnit.unit)
    | hid m =>
      exact False.elim ((hq.isEmpty_hom (.out ⟨0, hk⟩)).false PUnit.unit)
    | out j => exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact isSink_mlpVertex_out j

/-- Characterization of hidden vertices in `MLPVertex d h k` when `0 < d`, `0 < h`, `0 < k`. -/
theorem isHidden_mlpVertex_iff {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (q : MLPVertex d h k) :
    IsHidden q ↔ ∃ m : Fin h, q = .hid m := by
  rw [isHidden_iff, isSource_mlpVertex_iff hd hh, isSink_mlpVertex_iff hh hk]
  cases q with
  | inp i => simp
  | hid m => simp
  | out j => simp

/-- Network quiver structure on the 1-hidden-layer MLP quiver `MLPVertex d h k` for positive
layer dimensions `d`, `h`, and `k`. -/
def mlpNetworkQuiver {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k) :
    NetworkQuiver (MLPVertex d h k) d k where
  isAcyclic := isAcyclic_mlpVertex d h k
  inEquiv :=
    { toFun := fun i ↦ ⟨.inp i, isSource_mlpVertex_inp i⟩
      invFun := fun ⟨q, hq⟩ ↦ by
        cases q with
        | inp i => exact i
        | hid m => exact False.elim ((hq.isEmpty_hom (.inp ⟨0, hd⟩)).false PUnit.unit)
        | out j => exact False.elim ((hq.isEmpty_hom (.hid ⟨0, hh⟩)).false PUnit.unit)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨q, hq⟩ ↦ by
        cases q with
        | inp i => rfl
        | hid m => exact False.elim ((hq.isEmpty_hom (.inp ⟨0, hd⟩)).false PUnit.unit)
        | out j => exact False.elim ((hq.isEmpty_hom (.hid ⟨0, hh⟩)).false PUnit.unit) }
  outEquiv :=
    { toFun := fun j ↦ ⟨.out j, isSink_mlpVertex_out j⟩
      invFun := fun ⟨q, hq⟩ ↦ by
        cases q with
        | inp i => exact False.elim ((hq.isEmpty_hom (.hid ⟨0, hh⟩)).false PUnit.unit)
        | hid m => exact False.elim ((hq.isEmpty_hom (.out ⟨0, hk⟩)).false PUnit.unit)
        | out j => exact j
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨q, hq⟩ ↦ by
        cases q with
        | inp i => exact False.elim ((hq.isEmpty_hom (.hid ⟨0, hh⟩)).false PUnit.unit)
        | hid m => exact False.elim ((hq.isEmpty_hom (.out ⟨0, hk⟩)).false PUnit.unit)
        | out j => rfl }
  not_source_and_sink := by
    intro q ⟨hs, hk'⟩
    rw [isSource_mlpVertex_iff hd hh] at hs
    rw [isSink_mlpVertex_iff hh hk] at hk'
    rcases hs with ⟨i, rfl⟩
    rcases hk' with ⟨j, hEq⟩
    cases hEq

/-- The `i`-th input vertex of `mlpNetworkQuiver hd hh hk` is `.inp i`. -/
@[simp]
theorem mlpNetworkQuiver_inVertex {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (i : Fin d) : (mlpNetworkQuiver hd hh hk).inVertex i = .inp i := by
  rw [NetworkQuiver.inVertex_def]
  rfl

/-- The `j`-th output vertex of `mlpNetworkQuiver hd hh hk` is `.out j`. -/
@[simp]
theorem mlpNetworkQuiver_outVertex {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (j : Fin k) : (mlpNetworkQuiver hd hh hk).outVertex j = .out j := by
  rw [NetworkQuiver.outVertex_def]
  rfl

/-! ### General MLP weight and network constructors -/

/-- Thin quiver representation on `MLPVertex d h k` determined by input-to-hidden weight matrix
`wIn` and hidden-to-output weight matrix `wOut`. -/
noncomputable def mlpWeights {d h k : ℕ} (wIn : Fin d → Fin h → ℝ)
    (wOut : Fin h → Fin k → ℝ) : ThinQuiverRep (MLPVertex d h k)
  | .inp i, .hid m, _ => wIn i m • LinearMap.id
  | .hid m, .out j, _ => wOut m j • LinearMap.id
  | .inp _, .inp _, α => Empty.elim α
  | .inp _, .out _, α => Empty.elim α
  | .hid _, .inp _, α => Empty.elim α
  | .hid _, .hid _, α => Empty.elim α
  | .out _, .inp _, α => Empty.elim α
  | .out _, .hid _, α => Empty.elim α
  | .out _, .out _, α => Empty.elim α

/-- Action of `mlpWeights wIn wOut` on an input-to-hidden arrow. -/
@[simp]
theorem mlpWeights_in_hid {d h k : ℕ} (wIn : Fin d → Fin h → ℝ) (wOut : Fin h → Fin k → ℝ)
    (i : Fin d) (m : Fin h) (α : (.inp i : MLPVertex d h k) ⟶ .hid m) (z : ℝ) :
    mlpWeights wIn wOut (.inp i) (.hid m) α z = wIn i m * z := by
  simp [mlpWeights]

/-- Action of `mlpWeights wIn wOut` on a hidden-to-output arrow. -/
@[simp]
theorem mlpWeights_hid_out {d h k : ℕ} (wIn : Fin d → Fin h → ℝ) (wOut : Fin h → Fin k → ℝ)
    (m : Fin h) (j : Fin k) (α : (.hid m : MLPVertex d h k) ⟶ .out j) (z : ℝ) :
    mlpWeights wIn wOut (.hid m) (.out j) α z = wOut m j * z := by
  simp [mlpWeights]

/-- Neural network on `mlpNetworkQuiver hd hh hk` with weights `(wIn, wOut)` and hidden activation
functions `actHid`. -/
noncomputable def mlpNetwork {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (wIn : Fin d → Fin h → ℝ) (wOut : Fin h → Fin k → ℝ) (actHid : Fin h → ℝ → ℝ) :
    NeuralNetwork (mlpNetworkQuiver hd hh hk) where
  weights := mlpWeights wIn wOut
  act
    | .inp _ => id
    | .hid m => actHid m
    | .out _ => id
  act_source q hq := by
    rw [isSource_mlpVertex_iff hd hh] at hq
    rcases hq with ⟨i, rfl⟩
    rfl
  act_sink q hq := by
    rw [isSink_mlpVertex_iff hh hk] at hq
    rcases hq with ⟨j, rfl⟩
    rfl

/-- Weights of `mlpNetwork` coincide with `mlpWeights wIn wOut`. -/
@[simp]
theorem mlpNetwork_weights {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (wIn : Fin d → Fin h → ℝ) (wOut : Fin h → Fin k → ℝ) (actHid : Fin h → ℝ → ℝ) :
    (mlpNetwork hd hh hk wIn wOut actHid).weights = mlpWeights wIn wOut := by
  rfl

/-- Hidden-neuron activation function of `mlpNetwork` at `.hid m` is `actHid m`. -/
@[simp]
theorem mlpNetwork_act_hid {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (wIn : Fin d → Fin h → ℝ) (wOut : Fin h → Fin k → ℝ) (actHid : Fin h → ℝ → ℝ)
    (m : Fin h) :
    (mlpNetwork hd hh hk wIn wOut actHid).act (.hid m) = actHid m := by
  rfl

/-- Hidden-neuron pre-activation of `mlpNetwork` at `.hid m`. -/
theorem mlpNetwork_preActivation_hid {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (wIn : Fin d → Fin h → ℝ) (wOut : Fin h → Fin k → ℝ) (actHid : Fin h → ℝ → ℝ)
    (m : Fin h) (x : Fin d → ℝ) :
    (mlpNetwork hd hh hk wIn wOut actHid).preActivation (.hid m) x =
      ∑ i : Fin d, wIn i m * x i := by
  have hns : ¬TauCeti.Quiver.IsSource (.hid m : MLPVertex d h k) := by
    rw [isSource_mlpVertex_iff hd hh]
    rintro ⟨i, h⟩
    cases h
  rw [NeuralNetwork.preActivation_of_not_isSource _ hns x, sum_mlpVertex]
  have h1 : ∀ m' : Fin h,
      (∑ α : (.hid m' : MLPVertex d h k) ⟶ .hid m,
        (mlpNetwork hd hh hk wIn wOut actHid).weights (.hid m') (.hid m) α
          ((mlpNetwork hd hh hk wIn wOut actHid).activation (.hid m') x)) = 0 :=
    fun _ ↦ Fintype.sum_empty _
  have h2 : ∀ j : Fin k,
      (∑ α : (.out j : MLPVertex d h k) ⟶ .hid m,
        (mlpNetwork hd hh hk wIn wOut actHid).weights (.out j) (.hid m) α
          ((mlpNetwork hd hh hk wIn wOut actHid).activation (.out j) x)) = 0 :=
    fun _ ↦ Fintype.sum_empty _
  simp only [h1, h2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_unique]
  have hα : (default : (.inp i : MLPVertex d h k) ⟶ .hid m) = mlpInHid i m :=
    Subsingleton.elim _ _
  have hActIn : (mlpNetwork hd hh hk wIn wOut actHid).activation (.inp i) x = x i := by
    rw [← mlpNetworkQuiver_inVertex hd hh hk i, NeuralNetwork.activation_inVertex]
  rw [hα, mlpNetwork_weights, mlpWeights_in_hid, hActIn]

/-- Hidden-neuron activation of `mlpNetwork` at `.hid m`. -/
theorem mlpNetwork_activation_hid {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (wIn : Fin d → Fin h → ℝ) (wOut : Fin h → Fin k → ℝ) (actHid : Fin h → ℝ → ℝ)
    (m : Fin h) (x : Fin d → ℝ) :
    (mlpNetwork hd hh hk wIn wOut actHid).activation (.hid m) x =
      actHid m (∑ i : Fin d, wIn i m * x i) := by
  have hns : ¬TauCeti.Quiver.IsSource (.hid m : MLPVertex d h k) := by
    rw [isSource_mlpVertex_iff hd hh]
    rintro ⟨i, h⟩
    cases h
  rw [NeuralNetwork.activation_of_not_isSource _ hns x, mlpNetwork_act_hid,
    mlpNetwork_preActivation_hid]

/-- Logit coordinate `j` of `mlpNetwork`. -/
theorem mlpNetwork_networkFunction_apply {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (wIn : Fin d → Fin h → ℝ) (wOut : Fin h → Fin k → ℝ) (actHid : Fin h → ℝ → ℝ)
    (x : Fin d → ℝ) (j : Fin k) :
    (mlpNetwork hd hh hk wIn wOut actHid).networkFunction x j =
      ∑ m : Fin h, wOut m j * actHid m (∑ i : Fin d, wIn i m * x i) := by
  have hns : ¬TauCeti.Quiver.IsSource (.out j : MLPVertex d h k) := by
    rw [isSource_mlpVertex_iff hd hh]
    rintro ⟨i, h⟩
    cases h
  rw [NeuralNetwork.networkFunction_apply, mlpNetworkQuiver_outVertex,
    NeuralNetwork.activation_of_isSink _ (isSink_mlpVertex_out j) x,
    NeuralNetwork.preActivation_of_not_isSource _ hns x, sum_mlpVertex]
  have h0 : ∀ i : Fin d,
      (∑ α : (.inp i : MLPVertex d h k) ⟶ .out j,
        (mlpNetwork hd hh hk wIn wOut actHid).weights (.inp i) (.out j) α
          ((mlpNetwork hd hh hk wIn wOut actHid).activation (.inp i) x)) = 0 :=
    fun _ ↦ Fintype.sum_empty _
  have h2 : ∀ j' : Fin k,
      (∑ α : (.out j' : MLPVertex d h k) ⟶ .out j,
        (mlpNetwork hd hh hk wIn wOut actHid).weights (.out j') (.out j) α
          ((mlpNetwork hd hh hk wIn wOut actHid).activation (.out j') x)) = 0 :=
    fun _ ↦ Fintype.sum_empty _
  simp only [h0, h2, Finset.sum_const_zero, zero_add, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_unique]
  have hα : (default : (.hid m : MLPVertex d h k) ⟶ .out j) = mlpHidOut m j :=
    Subsingleton.elim _ _
  rw [hα, mlpNetwork_weights, mlpWeights_hid_out, mlpNetwork_activation_hid]

/-- Characterization of `ValidInput` for `mlpNetwork`. -/
theorem mlpNetwork_validInput_iff {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (wIn : Fin d → Fin h → ℝ) (wOut : Fin h → Fin k → ℝ) (actHid : Fin h → ℝ → ℝ)
    (x : Fin d → ℝ) :
    (mlpNetwork hd hh hk wIn wOut actHid).ValidInput x ↔
      ∀ m : Fin h, ∑ i : Fin d, wIn i m * x i ≠ 0 := by
  rw [NeuralNetwork.validInput_iff]
  constructor
  · intro hx m
    rw [← mlpNetwork_preActivation_hid hd hh hk wIn wOut actHid m x]
    exact hx (.hid m) ((isHidden_mlpVertex_iff hd hh hk (.hid m)).mpr ⟨m, rfl⟩)
  · intro hm q hq
    rw [isHidden_mlpVertex_iff hd hh hk] at hq
    rcases hq with ⟨m, rfl⟩
    rw [mlpNetwork_preActivation_hid]
    exact hm m

private def mlpPathEquivHid {d h k : ℕ} (i : Fin d) (j : Fin k) :
    Quiver.Path (.inp i : MLPVertex d h k) (.out j) ≃ Fin h where
  toFun
    | .cons (b := .inp _) _ α => Empty.elim α
    | .cons (b := .out _) _ α => Empty.elim α
    | .cons (b := .hid m) _ _ => m
  invFun m := (Quiver.Path.nil.cons (mlpInHid i m)).cons (mlpHidOut m j)
  left_inv γ := by
    cases γ with
    | cons p α =>
      rename_i u
      cases u with
      | inp _ => exact Empty.elim α
      | out _ => exact Empty.elim α
      | hid m =>
        cases p with
        | cons q β =>
          rename_i w
          cases w with
          | hid _ => exact Empty.elim β
          | out _ => exact Empty.elim β
          | inp i' =>
            cases q with
            | nil =>
              obtain rfl : α = mlpHidOut m j := Subsingleton.elim _ _
              obtain rfl : β = mlpInHid i m := Subsingleton.elim _ _
              rfl
            | cons _ δ =>
              exact False.elim (IsEmpty.false δ)
  right_inv _ := rfl

/-- Explicit entry formula for `inducedMatrix` of `mlpNetwork`. -/
theorem mlpNetwork_inducedMatrix_apply {d h k : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (wIn : Fin d → Fin h → ℝ) (wOut : Fin h → Fin k → ℝ) (actHid : Fin h → ℝ → ℝ)
    (x : Fin d → ℝ) (j : Fin k) (i : Fin d) :
    (mlpNetwork hd hh hk wIn wOut actHid).inducedMatrix x j i =
      ∑ m : Fin h,
        wOut m j *
          (((mlpNetwork hd hh hk wIn wOut actHid).activation (.hid m) x /
            (mlpNetwork hd hh hk wIn wOut actHid).preActivation (.hid m) x) *
            (x i * wIn i m)) := by
  let N := mlpNetwork hd hh hk wIn wOut actHid
  have : Finite (Quiver.Path (.inp i : MLPVertex d h k) (.out j)) :=
    (mlpNetworkQuiver hd hh hk).finite_path (.inp i) (.out j)
  let _ : Fintype (Quiver.Path (.inp i : MLPVertex d h k) (.out j)) :=
    Fintype.ofFinite _
  rw [NeuralNetwork.inducedMatrix_apply, mlpNetworkQuiver_inVertex, mlpNetworkQuiver_outVertex,
    pathSum_eq_sum]
  rw [← Fintype.sum_equiv (mlpPathEquivHid i j).symm
    (fun m ↦ (N.knowledgeMap x).evalPath ((mlpPathEquivHid i j).symm m) 1)
    (fun γ ↦ (N.knowledgeMap x).evalPath γ 1) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change (N.knowledgeMap x).evalPath
    ((Quiver.Path.nil.cons (mlpInHid i m)).cons (mlpHidOut m j)) 1 = _
  have hActIn : N.activation (.inp i) x = x i := by
    rw [← mlpNetworkQuiver_inVertex hd hh hk i, N.activation_inVertex]
  have hPreIn : N.preActivation (.inp i) x = 1 := by
    rw [← mlpNetworkQuiver_inVertex hd hh hk i, N.preActivation_inVertex]
  rw [TauCeti.RepSpace.evalPath_cons, LinearMap.comp_apply, TauCeti.RepSpace.evalPath_cons,
    LinearMap.comp_apply, TauCeti.RepSpace.evalPath_nil, LinearMap.id_apply,
    N.knowledgeMap_apply x (mlpInHid i m), N.knowledgeMap_apply x (mlpHidOut m j),
    LinearMap.smul_apply, LinearMap.smul_apply, hActIn, hPreIn, div_one, mlpNetwork_weights,
    mlpWeights_in_hid, mlpWeights_hid_out, smul_eq_mul, smul_eq_mul, mul_one, mul_left_comm]

end Papers.arxiv_2409_13163
