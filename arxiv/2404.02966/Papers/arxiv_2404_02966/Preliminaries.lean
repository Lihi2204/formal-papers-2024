module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Nat.Dist
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Algebra.Basic
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CStarAlgebra.QuantumSpin.GibbsState
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Preliminaries: Qubit Lattice, Interaction Picture, and Duhamel's Principle

This module sets up the finite one-dimensional qubit lattice algebra for `arXiv:2404.02966`
("Hamiltonian Simulation in the Interaction Picture Using the Magnus Expansion" by Kunal Sharma
and Minh C. Tran), building directly on `TauCeti.QuantumSpin` and `TauCeti.dysonSeriesLeft`.

## Main definitions

* `Papers.arxiv_2404_02966.Lattice`, `QubitOp`, `LocalOp`, `ball`, `SupportedOn`: the
  one-dimensional `n`-qubit lattice `Finset.range n`, operator algebra with spectral (`ℓ²`) norm,
  lattice balls, and local operator support via `TauCeti.QuantumSpin.inclusion`.
* `IsGeometricallyLocal`, `IsKLocal`: geometrically local and `k`-local Hamiltonians with
  effective interaction degree (Section 2 and Appendix A).
* `timeEvol`, `heisenbergEvol`, `interactionHam`, `interactionUnitary`: unitary time evolution,
  Heisenberg evolution, and interaction-picture evolution via `TauCeti.dysonSeriesLeft`.

## Main results

* `timeEvol_add_eq_mul_interactionUnitary`: interaction-picture factorization
  `e^{-i(A + α B)t} = e^{-iAt} T exp(∫₀ᵗ B_I(τ) dτ)` (Section 2, Section 3, Appendix A).
* `duhamel_formula`, `duhamel_norm_bound`, `norm_exp_sub_exp_le_of_skew`: Duhamel's principle
  for Hamiltonian simulation (Appendix A main.tex:L563–567, Appendix B main.tex:L627).
* `exp_mem_unitary_of_skew`, `norm_mul_left_of_mem_unitary`, `norm_conj_of_mem_unitary`:
  unitary exponential and operator-norm invariance utilities used across the package.
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

/-- Scoped normed `ℝ`-algebra instance on complex matrices with the `ℓ²` operator norm,
extending `Matrix.l2OpNormedAlgebraReal`. -/
scoped instance instMatrixL2OpNormedAlgebraReal {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Scoped normed `ℚ`-algebra instance on complex matrices with the `ℓ²` operator norm,
extending `TauCeti.normedAlgebraRatOfReal`. -/
scoped instance instMatrixL2OpNormedAlgebraRat {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  TauCeti.normedAlgebraRatOfReal

/-- The one-dimensional regular lattice `Λ = {0, …, n - 1}` of `n` qubit sites. -/
abbrev Lattice (n : ℕ) : Finset ℕ := Finset.range n

/-- Membership characterization for `Lattice n`. -/
lemma mem_lattice {n i : ℕ} : i ∈ Lattice n ↔ i < n := Finset.mem_range

/-- Cardinality of `Lattice n`. -/
lemma card_lattice (n : ℕ) : (Lattice n).card = n := Finset.card_range n

/-- Operator algebra on `n` qubits equipped with the spectral (`ℓ²` operator) norm. -/
abbrev QubitOp (n : ℕ) : Type := Matrix (Lattice n → Bool) (Lattice n → Bool) ℂ

/-- Operator algebra on a finite subset `X` of qubit sites. -/
abbrev LocalOp (X : Finset ℕ) : Type := Matrix (X → Bool) (X → Bool) ℂ

section LatticeBalls

/-- The lattice ball of radius `r` centered at site `i` in `Lattice n`. -/
def ball (n i r : ℕ) : Finset ℕ :=
  (Lattice n).filter (fun j => Nat.dist i j ≤ r)

/-- Every lattice ball is a subset of `Lattice n`. -/
lemma ball_subset_lattice (n i r : ℕ) : ball n i r ⊆ Lattice n :=
  Finset.filter_subset _ _

/-- Membership characterization for `ball n i r`. -/
lemma mem_ball {n i r j : ℕ} : j ∈ ball n i r ↔ j < n ∧ Nat.dist i j ≤ r := by
  simp [ball, Lattice]

/-- The center `i` belongs to `ball n i r` whenever `i ∈ Lattice n`. -/
lemma mem_ball_self {n i r : ℕ} (hi : i ∈ Lattice n) : i ∈ ball n i r := by
  rw [mem_ball]
  exact ⟨Finset.mem_range.mp hi, by simp⟩

/-- Lattice balls are monotone in the radius. -/
lemma ball_mono {n i r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : ball n i r₁ ⊆ ball n i r₂ := by
  intro j hj
  rw [mem_ball] at hj ⊢
  exact ⟨hj.1, hj.2.trans h⟩

/-- Once `n ≤ r` and `i < n`, the ball `ball n i r` covers the entire lattice `Lattice n`. -/
lemma ball_eq_lattice_of_le {n i r : ℕ} (hi : i ∈ Lattice n) (hr : n ≤ r) :
    ball n i r = Lattice n := by
  ext j
  simp only [mem_ball, Lattice, Finset.mem_range, and_iff_left_iff_imp]
  intro hj
  have hi' : i < n := Finset.mem_range.mp hi
  have hd : Nat.dist i j ≤ n := by
    rw [Nat.dist]
    omega
  exact hd.trans hr

/-- A ball of radius `r` on the 1D lattice contains at most `2 * r + 1` sites. -/
lemma card_ball_le (n i r : ℕ) : (ball n i r).card ≤ 2 * r + 1 := by
  have hsub : ball n i r ⊆ Finset.Icc (i - r) (i + r) := by
    intro j hj
    rw [mem_ball] at hj
    rw [Finset.mem_Icc]
    have hd := hj.2
    rw [Nat.dist] at hd
    omega
  calc (ball n i r).card ≤ (Finset.Icc (i - r) (i + r)).card := Finset.card_le_card hsub
    _ = i + r + 1 - (i - r) := Nat.card_Icc (i - r) (i + r)
    _ ≤ 2 * r + 1 := by omega

/-- Balls around `i` and `j` are disjoint whenever the sum of their radii is strictly less than
`Nat.dist i j`. -/
lemma disjoint_ball_of_lt_dist {n i j r₁ r₂ : ℕ} (h : r₁ + r₂ < Nat.dist i j) :
    Disjoint (ball n i r₁) (ball n j r₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_ball] at hx₁ hx₂
  have htri : Nat.dist i j ≤ Nat.dist i x + Nat.dist x j := Nat.dist.triangle_inequality i x j
  have hsym : Nat.dist x j = Nat.dist j x := Nat.dist_comm x j
  omega

/-- Number of sites `j ∈ Lattice n` at exact distance `d` from `i` is at most `2`. -/
lemma card_filter_dist_eq_le_two (n i d : ℕ) :
    ((Lattice n).filter (fun j => Nat.dist i j = d)).card ≤ 2 := by
  have hsub : (Lattice n).filter (fun j => Nat.dist i j = d) ⊆ {i + d, i - d} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    have hd := hj.2
    rw [Nat.dist] at hd
    omega
  calc ((Lattice n).filter (fun j => Nat.dist i j = d)).card
      ≤ ({i + d, i - d} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

end LatticeBalls

section Support

/-- An operator `O : QubitOp n` is supported on `X ⊆ Lattice n` if it lies in the range of the
canonical local-algebra inclusion `TauCeti.QuantumSpin.inclusion`. -/
def SupportedOn (n : ℕ) (X : Finset ℕ) (O : QubitOp n) : Prop :=
  ∃ (h : X ⊆ Lattice n) (O₀ : LocalOp X), O = TauCeti.QuantumSpin.inclusion h O₀

/-- Unfolding characterization of `SupportedOn`. -/
lemma supportedOn_iff {n : ℕ} {X : Finset ℕ} {O : QubitOp n} :
    SupportedOn n X O ↔
      ∃ (h : X ⊆ Lattice n) (O₀ : LocalOp X), O = TauCeti.QuantumSpin.inclusion h O₀ :=
  Iff.rfl

/-- The local-algebra inclusion is isometric for the spectral (`ℓ²` operator) norm. -/
lemma norm_inclusion_eq {X Λ : Finset ℕ} (h : X ⊆ Λ) (O₀ : LocalOp X) :
    ‖TauCeti.QuantumSpin.inclusion h O₀‖ = ‖O₀‖ :=
  NonUnitalStarAlgHom.norm_map (TauCeti.QuantumSpin.inclusion h)
    (TauCeti.QuantumSpin.inclusion_injective h) O₀

/-- The zero operator is supported on any subset `X ⊆ Lattice n`. -/
lemma supportedOn_zero {n : ℕ} {X : Finset ℕ} (hX : X ⊆ Lattice n) :
    SupportedOn n X (0 : QubitOp n) :=
  ⟨hX, 0, (map_zero _).symm⟩

/-- The identity operator is supported on any subset `X ⊆ Lattice n`. -/
lemma supportedOn_one {n : ℕ} {X : Finset ℕ} (hX : X ⊆ Lattice n) :
    SupportedOn n X (1 : QubitOp n) :=
  ⟨hX, 1, (map_one _).symm⟩

/-- Every operator on `n` qubits is supported on the full lattice `Lattice n`. -/
lemma supportedOn_lattice {n : ℕ} (O : QubitOp n) : SupportedOn n (Lattice n) O := by
  refine ⟨Finset.Subset.rfl, O, ?_⟩
  rw [TauCeti.QuantumSpin.inclusion_self]
  rfl

/-- Support is monotone in the subset of sites. -/
lemma SupportedOn.mono {n : ℕ} {X Y : Finset ℕ} {O : QubitOp n}
    (hXY : X ⊆ Y) (hY : Y ⊆ Lattice n) (hO : SupportedOn n X O) :
    SupportedOn n Y O := by
  rcases hO with ⟨hX, O₀, rfl⟩
  exact ⟨hY, TauCeti.QuantumSpin.inclusion hXY O₀,
    (TauCeti.QuantumSpin.inclusion_inclusion hXY hY O₀).symm⟩

/-- Sum of two operators supported on `X` is supported on `X`. -/
lemma SupportedOn.add {n : ℕ} {X : Finset ℕ} {O₁ O₂ : QubitOp n}
    (h₁ : SupportedOn n X O₁) (h₂ : SupportedOn n X O₂) : SupportedOn n X (O₁ + O₂) := by
  rcases h₁ with ⟨hX, A, rfl⟩
  rcases h₂ with ⟨_, B, rfl⟩
  exact ⟨hX, A + B, (map_add _ A B).symm⟩

/-- Negation preserves support. -/
lemma SupportedOn.neg {n : ℕ} {X : Finset ℕ} {O : QubitOp n}
    (h : SupportedOn n X O) : SupportedOn n X (-O) := by
  rcases h with ⟨hX, A, rfl⟩
  exact ⟨hX, -A, (map_neg _ A).symm⟩

/-- Difference of operators supported on `X` is supported on `X`. -/
lemma SupportedOn.sub {n : ℕ} {X : Finset ℕ} {O₁ O₂ : QubitOp n}
    (h₁ : SupportedOn n X O₁) (h₂ : SupportedOn n X O₂) : SupportedOn n X (O₁ - O₂) := by
  rcases h₁ with ⟨hX, A, rfl⟩
  rcases h₂ with ⟨_, B, rfl⟩
  exact ⟨hX, A - B, (map_sub _ A B).symm⟩

/-- Complex scalar multiplication preserves support. -/
lemma SupportedOn.smul {n : ℕ} {X : Finset ℕ} {O : QubitOp n} (c : ℂ)
    (h : SupportedOn n X O) : SupportedOn n X (c • O) := by
  rcases h with ⟨hX, A, rfl⟩
  exact ⟨hX, c • A, (map_smul _ c A).symm⟩

/-- Real scalar multiplication preserves support. -/
lemma SupportedOn.smul_real {n : ℕ} {X : Finset ℕ} {O : QubitOp n} (c : ℝ)
    (h : SupportedOn n X O) : SupportedOn n X (c • O) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact h.smul (c : ℂ)

/-- Product of two operators supported on `X` is supported on `X`. -/
lemma SupportedOn.mul {n : ℕ} {X : Finset ℕ} {O₁ O₂ : QubitOp n}
    (h₁ : SupportedOn n X O₁) (h₂ : SupportedOn n X O₂) : SupportedOn n X (O₁ * O₂) := by
  rcases h₁ with ⟨hX, A, rfl⟩
  rcases h₂ with ⟨_, B, rfl⟩
  exact ⟨hX, A * B, (map_mul _ A B).symm⟩

/-- Product of operators supported on `X` and `Y` is supported on `X ∪ Y`. -/
lemma SupportedOn.mul_union {n : ℕ} {X Y : Finset ℕ} {O₁ O₂ : QubitOp n}
    (h₁ : SupportedOn n X O₁) (h₂ : SupportedOn n Y O₂) :
    SupportedOn n (X ∪ Y) (O₁ * O₂) := by
  rcases h₁ with ⟨hX, A, rfl⟩
  rcases h₂ with ⟨hY, B, rfl⟩
  have hU : X ∪ Y ⊆ Lattice n := Finset.union_subset hX hY
  exact (SupportedOn.mono Finset.subset_union_left hU ⟨hX, A, rfl⟩).mul
    (SupportedOn.mono Finset.subset_union_right hU ⟨hY, B, rfl⟩)

/-- Commutator of operators supported on `X` and `Y` is supported on `X ∪ Y`. -/
lemma SupportedOn.lie_union {n : ℕ} {X Y : Finset ℕ} {O₁ O₂ : QubitOp n}
    (h₁ : SupportedOn n X O₁) (h₂ : SupportedOn n Y O₂) :
    SupportedOn n (X ∪ Y) ⁅O₁, O₂⁆ := by
  rw [Ring.lie_def]
  have h₂' : SupportedOn n (X ∪ Y) (O₂ * O₁) := by
    rw [Finset.union_comm]
    exact h₂.mul_union h₁
  exact (h₁.mul_union h₂).sub h₂'

/-- Conjugate transpose preserves support. -/
lemma SupportedOn.conjTranspose {n : ℕ} {X : Finset ℕ} {O : QubitOp n}
    (h : SupportedOn n X O) : SupportedOn n X Oᴴ := by
  rcases h with ⟨hX, A, rfl⟩
  exact ⟨hX, Aᴴ, (map_star _ A).symm⟩

/-- Finite sums preserve support. -/
lemma supportedOn_sum {n : ℕ} {ι : Type*} {s : Finset ι} {X : Finset ℕ}
    (hX : X ⊆ Lattice n) {f : ι → QubitOp n} (hf : ∀ a ∈ s, SupportedOn n X (f a)) :
    SupportedOn n X (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportedOn_zero hX
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Matrix exponential preserves support. -/
lemma SupportedOn.exp {n : ℕ} {X : Finset ℕ} {O : QubitOp n}
    (h : SupportedOn n X O) : SupportedOn n X (NormedSpace.exp O) := by
  rcases h with ⟨hX, A, rfl⟩
  exact ⟨hX, NormedSpace.exp A, TauCeti.QuantumSpin.exp_inclusion hX A⟩

/-- Operators supported on disjoint subsets of sites commute. -/
lemma commute_of_supportedOn_disjoint {n : ℕ} {X Y : Finset ℕ} {O₁ O₂ : QubitOp n}
    (hd : Disjoint X Y) (h₁ : SupportedOn n X O₁) (h₂ : SupportedOn n Y O₂) :
    Commute O₁ O₂ := by
  rcases h₁ with ⟨hX, A, rfl⟩
  rcases h₂ with ⟨hY, B, rfl⟩
  exact TauCeti.QuantumSpin.commute_inclusion_inclusion hX hY hd A B

/-- The commutator of operators supported on disjoint subsets of sites vanishes. -/
lemma lie_eq_zero_of_supportedOn_disjoint {n : ℕ} {X Y : Finset ℕ} {O₁ O₂ : QubitOp n}
    (hd : Disjoint X Y) (h₁ : SupportedOn n X O₁) (h₂ : SupportedOn n Y O₂) :
    ⁅O₁, O₂⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  exact commute_of_supportedOn_disjoint hd h₁ h₂

/-- Operators supported on `X` form a closed subspace of `QubitOp n`. -/
lemma isClosed_supportedOn (n : ℕ) (X : Finset ℕ) :
    IsClosed {O : QubitOp n | SupportedOn n X O} := by
  by_cases hX : X ⊆ Lattice n
  · have hEq : {O : QubitOp n | SupportedOn n X O} =
        ((TauCeti.QuantumSpin.inclusion (S := Bool) (R := ℂ) hX).toLinearMap.range :
          Set (QubitOp n)) := by
      ext O
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range, SupportedOn]
      constructor
      · rintro ⟨_, O₀, rfl⟩; exact ⟨O₀, rfl⟩
      · rintro ⟨O₀, rfl⟩; exact ⟨hX, O₀, rfl⟩
    rw [hEq]
    exact Submodule.isClosed_of_finiteDimensional _
  · have hEq : {O : QubitOp n | SupportedOn n X O} = ∅ := by
      ext O
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, _⟩
      exact hX h
    rw [hEq]
    exact isClosed_empty

/-- Support on `X` is preserved under `HasSum`. -/
lemma supportedOn_of_hasSum {n : ℕ} {ι : Type*} {X : Finset ℕ} {f : ι → QubitOp n}
    {S : QubitOp n} (hX : X ⊆ Lattice n) (hf : ∀ a, SupportedOn n X (f a))
    (hs : HasSum f S) : SupportedOn n X S := by
  refine (isClosed_supportedOn n X).mem_of_tendsto hs ?_
  filter_upwards with t
  exact supportedOn_sum hX (fun a _ => hf a)

/-- Support on `X` is preserved under `intervalIntegral`. -/
lemma supportedOn_intervalIntegral {n : ℕ} {X : Finset ℕ} {f : ℝ → QubitOp n}
    {a b : ℝ} (hX : X ⊆ Lattice n) (hcont : ContinuousOn f (Set.uIcc a b))
    (hf : ∀ t ∈ Set.uIcc a b, SupportedOn n X (f t)) :
    SupportedOn n X (∫ t in a..b, f t) := by
  have hint : IntervalIntegrable f MeasureTheory.volume a b := hcont.intervalIntegrable
  have h_eq : ∀ t ∈ Set.uIcc a b,
      TauCeti.QuantumSpin.inclusion hX (TauCeti.QuantumSpin.expectation hX (f t)) = f t := by
    intro t ht
    rcases hf t ht with ⟨_, O₀, hO₀⟩
    rw [hO₀, TauCeti.QuantumSpin.expectation_inclusion]
  let P : QubitOp n →L[ℝ] QubitOp n :=
    (((TauCeti.QuantumSpin.inclusion (S := Bool) (R := ℂ) hX).toLinearMap.comp
      (TauCeti.QuantumSpin.expectation hX)).restrictScalars ℝ).toContinuousLinearMap
  have hP_int : P (∫ t in a..b, f t) = ∫ t in a..b, P (f t) :=
    (ContinuousLinearMap.intervalIntegral_comp_comm P hint).symm
  have hP_eq : ∫ t in a..b, P (f t) = ∫ t in a..b, f t :=
    intervalIntegral.integral_congr (fun t ht => h_eq t ht)
  rw [← hP_eq, ← hP_int]
  exact ⟨hX, TauCeti.QuantumSpin.expectation hX (∫ t in a..b, f t), rfl⟩

end Support

section LocalHamiltonians

/-- A Hamiltonian `H : QubitOp n` is *geometrically local* with interaction range `χ`
(Section 2 and Appendix A of `arXiv:2404.02966`) if it decomposes as `H = ∑ i ∈ Λ, H_i` where
each `H_i` is Hermitian, satisfies `‖H_i‖ ≤ 1`, and is supported on a subset `S_i ⊆ Λ` containing
`i` of diameter at most `χ`. -/
def IsGeometricallyLocal (n χ : ℕ) (H : QubitOp n) : Prop :=
  ∃ (S : ℕ → Finset ℕ) (hH : ℕ → QubitOp n),
    H = ∑ i ∈ Lattice n, hH i ∧
    ∀ i ∈ Lattice n,
      (hH i).IsHermitian ∧
      ‖hH i‖ ≤ 1 ∧
      S i ⊆ Lattice n ∧
      i ∈ S i ∧
      (∀ x ∈ S i, ∀ y ∈ S i, Nat.dist x y ≤ χ) ∧
      SupportedOn n (S i) (hH i)

/-- Characterization of `IsGeometricallyLocal`. -/
lemma isGeometricallyLocal_iff {n χ : ℕ} {H : QubitOp n} :
    IsGeometricallyLocal n χ H ↔
      ∃ (S : ℕ → Finset ℕ) (hH : ℕ → QubitOp n),
        H = ∑ i ∈ Lattice n, hH i ∧
        ∀ i ∈ Lattice n,
          (hH i).IsHermitian ∧
          ‖hH i‖ ≤ 1 ∧
          S i ⊆ Lattice n ∧
          i ∈ S i ∧
          (∀ x ∈ S i, ∀ y ∈ S i, Nat.dist x y ≤ χ) ∧
          SupportedOn n (S i) (hH i) :=
  Iff.rfl

/-- Every geometrically local Hamiltonian is Hermitian. -/
lemma IsGeometricallyLocal.isHermitian {n χ : ℕ} {H : QubitOp n}
    (h : IsGeometricallyLocal n χ H) : H.IsHermitian := by
  rcases h with ⟨_, hH, rfl, hprop⟩
  rw [Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hprop i hi).1

/-- The spectral norm of a geometrically local Hamiltonian on `n` qubits is at most `n`. -/
lemma IsGeometricallyLocal.norm_le {n χ : ℕ} {H : QubitOp n}
    (h : IsGeometricallyLocal n χ H) : ‖H‖ ≤ n := by
  rcases h with ⟨_, hH, rfl, hprop⟩
  calc ‖∑ i ∈ Lattice n, hH i‖
      ≤ ∑ i ∈ Lattice n, ‖hH i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Lattice n, (1 : ℝ) := Finset.sum_le_sum fun i hi => (hprop i hi).2.1
    _ = n := by simp [Lattice]

/-- A Hamiltonian `B : QubitOp n` is *`k`-local with effective interaction degree `d`*
(Theorem 1 and Appendix A of `arXiv:2404.02966`) if `B = ∑_{X ⊆ Λ} B_X` with `B_∅ = 0`,
each `B_X` Hermitian and supported on `X`, `B_X = 0` whenever `|X| > k`, and
`∑_{X ∋ i} ‖B_X‖ ≤ d` for every site `i ∈ Λ`. -/
def IsKLocal (n k : ℕ) (d : ℝ) (B : QubitOp n) : Prop :=
  ∃ B_term : Finset ℕ → QubitOp n,
    B = ∑ X ∈ (Lattice n).powerset, B_term X ∧
    B_term ∅ = 0 ∧
    (∀ X ∈ (Lattice n).powerset,
      (B_term X).IsHermitian ∧ SupportedOn n X (B_term X) ∧ (k < X.card → B_term X = 0)) ∧
    (∀ i ∈ Lattice n, ∑ X ∈ (Lattice n).powerset with i ∈ X, ‖B_term X‖ ≤ d)

/-- Characterization of `IsKLocal`. -/
lemma isKLocal_iff {n k : ℕ} {d : ℝ} {B : QubitOp n} :
    IsKLocal n k d B ↔
      ∃ B_term : Finset ℕ → QubitOp n,
        B = ∑ X ∈ (Lattice n).powerset, B_term X ∧
        B_term ∅ = 0 ∧
        (∀ X ∈ (Lattice n).powerset,
          (B_term X).IsHermitian ∧ SupportedOn n X (B_term X) ∧ (k < X.card → B_term X = 0)) ∧
        (∀ i ∈ Lattice n, ∑ X ∈ (Lattice n).powerset with i ∈ X, ‖B_term X‖ ≤ d) :=
  Iff.rfl

/-- Every `k`-local Hamiltonian is Hermitian. -/
lemma IsKLocal.isHermitian {n k : ℕ} {d : ℝ} {B : QubitOp n} (h : IsKLocal n k d B) :
    B.IsHermitian := by
  rcases h with ⟨B_term, rfl, _, hprop, _⟩
  rw [Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun X hX => (hprop X hX).1

/-- The effective interaction degree of a `k`-local Hamiltonian is nonnegative when `n ≥ 1`. -/
lemma IsKLocal.degree_nonneg {n k : ℕ} {d : ℝ} {B : QubitOp n} (hn : 0 < n)
    (h : IsKLocal n k d B) : 0 ≤ d := by
  rcases h with ⟨B_term, _, _, _, hdeg⟩
  have h0 : 0 ∈ Lattice n := Finset.mem_range.mpr hn
  exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hdeg 0 h0)

/-- The spectral norm of a `k`-local Hamiltonian with effective interaction degree `d` on `n`
qubits is at most `n * d` (Appendix A, main.tex:L495). -/
lemma IsKLocal.norm_le {n k : ℕ} {d : ℝ} {B : QubitOp n} (h : IsKLocal n k d B) :
    ‖B‖ ≤ (n : ℝ) * d := by
  rcases h with ⟨B_term, rfl, h0, _, hdeg⟩
  have hstep1 : ‖∑ X ∈ (Lattice n).powerset, B_term X‖ ≤
      ∑ X ∈ (Lattice n).powerset, ‖B_term X‖ := norm_sum_le _ _
  have hstep2 : ∑ X ∈ (Lattice n).powerset, ‖B_term X‖ ≤
      ∑ X ∈ (Lattice n).powerset, (X.card : ℝ) * ‖B_term X‖ := by
    refine Finset.sum_le_sum fun X _ => ?_
    by_cases hXe : X = ∅
    · subst hXe; simp [h0]
    · have hne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXe
      have hpos : (1 : ℝ) ≤ X.card := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr hne)
      nlinarith [norm_nonneg (B_term X)]
  have hswap : ∑ X ∈ (Lattice n).powerset, (X.card : ℝ) * ‖B_term X‖ =
      ∑ i ∈ Lattice n, ∑ X ∈ (Lattice n).powerset with i ∈ X, ‖B_term X‖ := by
    trans ∑ X ∈ (Lattice n).powerset, ∑ i ∈ Lattice n, if i ∈ X then ‖B_term X‖ else 0
    · refine Finset.sum_congr rfl fun X hX => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 2
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hX)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
  calc ‖∑ X ∈ (Lattice n).powerset, B_term X‖
      ≤ ∑ i ∈ Lattice n, ∑ X ∈ (Lattice n).powerset with i ∈ X, ‖B_term X‖ :=
        (hstep1.trans hstep2).trans_eq hswap
    _ ≤ ∑ _i ∈ Lattice n, d := Finset.sum_le_sum hdeg
    _ = (n : ℝ) * d := by simp [Lattice]

end LocalHamiltonians

section UnitaryAndEvolution

/-- If `X` is skew-adjoint (`star X = -X`), then `NormedSpace.exp X` is unitary. -/
lemma exp_mem_unitary_of_skew {A : Type*} [CStarAlgebra A] [NormedAlgebra ℚ A] {X : A}
    (hX : star X = -X) : NormedSpace.exp X ∈ unitary A :=
  NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hX

/-- If `H : QubitOp n` is Hermitian and `r : ℝ`, then `(I * r) • H` is skew-adjoint. -/
lemma skew_I_mul_smul_of_isHermitian {n : ℕ} {H : QubitOp n} (hH : H.IsHermitian) (r : ℝ) :
    star ((Complex.I * (r : ℂ)) • H) = -((Complex.I * (r : ℂ)) • H) := by
  change ((Complex.I * (r : ℂ)) • H)ᴴ = -((Complex.I * (r : ℂ)) • H)
  rw [conjTranspose_smul, hH.eq]
  simp [neg_smul]

/-- Left multiplication by a unitary element preserves the C⋆-norm. -/
lemma norm_mul_left_of_mem_unitary {A : Type*} [CStarAlgebra A] {U : A}
    (hU : U ∈ unitary A) (X : A) : ‖U * X‖ = ‖X‖ :=
  CStarRing.norm_coe_unitary_mul ⟨U, hU⟩ X

/-- Right multiplication by a unitary element preserves the C⋆-norm. -/
lemma norm_mul_right_of_mem_unitary {A : Type*} [CStarAlgebra A] {U : A}
    (hU : U ∈ unitary A) (X : A) : ‖X * U‖ = ‖X‖ := by
  rw [← norm_star, star_mul, CStarRing.norm_coe_unitary_mul ⟨star U, Unitary.star_mem hU⟩,
    norm_star]

/-- Unitary conjugation preserves the C⋆-norm. -/
lemma norm_conj_of_mem_unitary {A : Type*} [CStarAlgebra A] {U : A}
    (hU : U ∈ unitary A) (X : A) : ‖U * X * star U‖ = ‖X‖ := by
  rw [norm_mul_right_of_mem_unitary (Unitary.star_mem hU), norm_mul_left_of_mem_unitary hU]

/-- Every unitary element of `QubitOp n` has norm `1`. -/
lemma norm_of_mem_unitary {n : ℕ} {U : QubitOp n} (hU : U ∈ unitary (QubitOp n)) : ‖U‖ = 1 :=
  CStarRing.norm_coe_unitary ⟨U, hU⟩

/-- For skew-adjoint `X`, `‖exp X‖ = 1` in `QubitOp n`. -/
lemma norm_exp_of_skew {n : ℕ} {X : QubitOp n} (hX : star X = -X) :
    ‖NormedSpace.exp X‖ = 1 :=
  norm_of_mem_unitary (exp_mem_unitary_of_skew hX)

/-- Unitary time-evolution operator `e^{-i H t}`. -/
def timeEvol {n : ℕ} (H : QubitOp n) (t : ℝ) : QubitOp n :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- Heisenberg time-evolution `e^{i A t} O e^{-i A t}`. -/
def heisenbergEvol {n : ℕ} (A : QubitOp n) (t : ℝ) (O : QubitOp n) : QubitOp n :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * O * NormedSpace.exp (-(Complex.I * (t : ℂ)) • A)

/-- Interaction-picture generator `B_I(t) = -i α e^{i A t} B e^{-i A t}` (main.tex:L493). -/
def interactionHam {n : ℕ} (A B : QubitOp n) (α t : ℝ) : QubitOp n :=
  (-Complex.I * (α : ℂ)) • heisenbergEvol A t B

/-- Interaction-picture time-ordered unitary `U_{BI}(t) = T exp(∫₀ᵗ B_I(τ) dτ)`. -/
def interactionUnitary {n : ℕ} (A B : QubitOp n) (α t : ℝ) : QubitOp n :=
  TauCeti.dysonSeriesLeft (interactionHam A B α) t

/-- `timeEvol H t` is unitary when `H` is Hermitian. -/
lemma timeEvol_mem_unitary {n : ℕ} {H : QubitOp n} (hH : H.IsHermitian) (t : ℝ) :
    timeEvol H t ∈ unitary (QubitOp n) := by
  refine exp_mem_unitary_of_skew ?_
  have h := skew_I_mul_smul_of_isHermitian hH (-t)
  simpa [timeEvol, mul_neg, neg_mul] using h

/-- `timeEvol H (-t)` is the adjoint of `timeEvol H t` when `H` is Hermitian. -/
lemma star_timeEvol {n : ℕ} {H : QubitOp n} (hH : H.IsHermitian) (t : ℝ) :
    star (timeEvol H t) = timeEvol H (-t) := by
  unfold timeEvol
  rw [NormedSpace.star_exp]
  congr 1
  change ((-Complex.I * (t : ℂ)) • H)ᴴ = (-Complex.I * ((-t : ℝ) : ℂ)) • H
  rw [conjTranspose_smul, hH.eq]
  simp

/-- `timeEvol H 0 = 1`. -/
@[simp]
lemma timeEvol_zero {n : ℕ} (H : QubitOp n) : timeEvol H 0 = 1 := by
  simp [timeEvol]

/-- `timeEvol 0 t = 1`. -/
@[simp]
lemma timeEvol_zero_ham {n : ℕ} (t : ℝ) : timeEvol (0 : QubitOp n) t = 1 := by
  simp [timeEvol]

/-- Group law `timeEvol H (s + t) = timeEvol H s * timeEvol H t`. -/
lemma timeEvol_add {n : ℕ} (H : QubitOp n) (s t : ℝ) :
    timeEvol H (s + t) = timeEvol H s * timeEvol H t := by
  unfold timeEvol
  rw [← NormedSpace.exp_add_of_commute ((Commute.refl H).smul_left _ |>.smul_right _)]
  congr 1
  rw [← add_smul]
  congr 1
  push_cast
  ring

/-- `timeEvol H t * timeEvol H (-t) = 1`. -/
lemma timeEvol_mul_neg {n : ℕ} (H : QubitOp n) (t : ℝ) :
    timeEvol H t * timeEvol H (-t) = 1 := by
  rw [← timeEvol_add, add_neg_cancel, timeEvol_zero]

/-- `timeEvol H (-t) * timeEvol H t = 1`. -/
lemma timeEvol_neg_mul {n : ℕ} (H : QubitOp n) (t : ℝ) :
    timeEvol H (-t) * timeEvol H t = 1 := by
  rw [← timeEvol_add, neg_add_cancel, timeEvol_zero]

/-- `‖timeEvol H t‖ = 1` when `H` is Hermitian. -/
lemma norm_timeEvol {n : ℕ} {H : QubitOp n} (hH : H.IsHermitian) (t : ℝ) :
    ‖timeEvol H t‖ = 1 :=
  norm_of_mem_unitary (timeEvol_mem_unitary hH t)

/-- `timeEvol H t = exp (t • (-I • H))`. -/
lemma timeEvol_eq_exp_real_smul {n : ℕ} (H : QubitOp n) (t : ℝ) :
    timeEvol H t = NormedSpace.exp (t • (-Complex.I • H)) := by
  unfold timeEvol
  congr 1
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  simp [mul_comm]

/-- `timeEvol H (-t) = exp (t • (I • H))`. -/
lemma timeEvol_neg_eq_exp_real_smul {n : ℕ} (H : QubitOp n) (t : ℝ) :
    timeEvol H (-t) = NormedSpace.exp (t • (Complex.I • H)) := by
  unfold timeEvol
  congr 1
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  simp [mul_comm]

/-- `timeEvol H` satisfies the Schrödinger ODE `∂_t U(t) = (-i H) U(t)`. -/
lemma hasDerivAt_timeEvol {n : ℕ} (H : QubitOp n) (t : ℝ) :
    HasDerivAt (timeEvol H) ((-Complex.I • H) * timeEvol H t) t := by
  have h1 : timeEvol H = fun s : ℝ => NormedSpace.exp (s • (-Complex.I • H)) :=
    funext (timeEvol_eq_exp_real_smul H)
  rw [h1]
  exact hasDerivAt_exp_smul_const' (-Complex.I • H) t

/-- Alternative right-multiplied Schrödinger derivative `∂_t U(t) = U(t) (-i H)`. -/
lemma hasDerivAt_timeEvol_right {n : ℕ} (H : QubitOp n) (t : ℝ) :
    HasDerivAt (timeEvol H) (timeEvol H t * (-Complex.I • H)) t := by
  have h1 : timeEvol H = fun s : ℝ => NormedSpace.exp (s • (-Complex.I • H)) :=
    funext (timeEvol_eq_exp_real_smul H)
  rw [h1]
  exact hasDerivAt_exp_smul_const (-Complex.I • H) t

/-- Derivative of `s ↦ timeEvol H (-s)` in left-multiplied form. -/
lemma hasDerivAt_timeEvol_neg {n : ℕ} (H : QubitOp n) (t : ℝ) :
    HasDerivAt (fun s => timeEvol H (-s)) ((Complex.I • H) * timeEvol H (-t)) t := by
  have h1 : (fun s => timeEvol H (-s)) = fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)) :=
    funext (timeEvol_neg_eq_exp_real_smul H)
  rw [h1, timeEvol_neg_eq_exp_real_smul]
  exact hasDerivAt_exp_smul_const' (Complex.I • H) t

/-- Derivative of `s ↦ timeEvol H (-s)` in right-multiplied form. -/
lemma hasDerivAt_timeEvol_neg_right {n : ℕ} (H : QubitOp n) (t : ℝ) :
    HasDerivAt (fun s => timeEvol H (-s)) (timeEvol H (-t) * (Complex.I • H)) t := by
  have h1 : (fun s => timeEvol H (-s)) = fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)) :=
    funext (timeEvol_neg_eq_exp_real_smul H)
  rw [h1, timeEvol_neg_eq_exp_real_smul]
  exact hasDerivAt_exp_smul_const (Complex.I • H) t

/-- Commutator skew-symmetry on `QubitOp n`. -/
lemma lie_skew_op {n : ℕ} (A B : QubitOp n) : ⁅A, B⁆ = -⁅B, A⁆ := by
  simp [Ring.lie_def]

/-- Right `ℂ`-scalar homogeneity of the commutator on `QubitOp n`. -/
lemma lie_smul_complex {n : ℕ} (A B : QubitOp n) (c : ℂ) : ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp [Ring.lie_def, smul_sub]

/-- Left `ℂ`-scalar homogeneity of the commutator on `QubitOp n`. -/
lemma smul_lie_complex {n : ℕ} (A B : QubitOp n) (c : ℂ) : ⁅c • A, B⁆ = c • ⁅A, B⁆ := by
  simp [Ring.lie_def, smul_sub]

/-- `timeEvol H t` commutes with `H`. -/
lemma commute_timeEvol_self {n : ℕ} (H : QubitOp n) (t : ℝ) : Commute (timeEvol H t) H := by
  unfold timeEvol
  exact Commute.exp_left ((Commute.refl H).smul_left _)

/-- Scaled Schrödinger derivative `∂_t e^{-i H (c t)} = (-i c H) e^{-i H (c t)}`. -/
lemma hasDerivAt_timeEvol_scale {n : ℕ} (H : QubitOp n) (c t : ℝ) :
    HasDerivAt (fun u => timeEvol H (c * u))
      ((-Complex.I • ((c : ℂ) • H)) * timeEvol H (c * t)) t := by
  have hfun : ∀ u : ℝ, timeEvol H (c * u) = NormedSpace.exp (u • (-Complex.I • ((c : ℂ) • H))) := by
    intro u
    unfold timeEvol
    congr 1
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, smul_smul]
    congr 1
    simp [mul_left_comm, mul_comm]
  rw [show (fun u => timeEvol H (c * u)) = _ from funext hfun, hfun t]
  exact hasDerivAt_exp_smul_const' (-Complex.I • ((c : ℂ) • H)) t

/-- `timeEvol H` is continuous. -/
@[fun_prop]
lemma continuous_timeEvol {n : ℕ} (H : QubitOp n) : Continuous (timeEvol H) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_timeEvol H t).continuousAt

/-- `heisenbergEvol A t O = timeEvol A (-t) * O * timeEvol A t`. -/
lemma heisenbergEvol_eq_timeEvol {n : ℕ} (A : QubitOp n) (t : ℝ) (O : QubitOp n) :
    heisenbergEvol A t O = timeEvol A (-t) * O * timeEvol A t := by
  simp [heisenbergEvol, timeEvol]

/-- `heisenbergEvol A 0 O = O`. -/
@[simp]
lemma heisenbergEvol_zero {n : ℕ} (A O : QubitOp n) : heisenbergEvol A 0 O = O := by
  simp [heisenbergEvol]

/-- `heisenbergEvol A t` is multiplicative. -/
lemma heisenbergEvol_mul {n : ℕ} (A : QubitOp n) (t : ℝ) (O₁ O₂ : QubitOp n) :
    heisenbergEvol A t (O₁ * O₂) = heisenbergEvol A t O₁ * heisenbergEvol A t O₂ := by
  simp only [heisenbergEvol_eq_timeEvol, mul_assoc]
  have h : timeEvol A t * (timeEvol A (-t) * (O₂ * timeEvol A t)) = O₂ * timeEvol A t := by
    rw [← mul_assoc, timeEvol_mul_neg, one_mul]
  rw [h]

/-- `timeEvol H t = exp ((-i t) • H)`. -/
lemma timeEvol_eq_exp {n : ℕ} (H : QubitOp n) (t : ℝ) :
    timeEvol H t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by rfl

/-- `interactionHam A B α t = (-i α) • heisenbergEvol A t B`. -/
lemma interactionHam_eq {n : ℕ} (A B : QubitOp n) (α t : ℝ) :
    interactionHam A B α t = (-Complex.I * (α : ℂ)) • heisenbergEvol A t B := by rfl

/-- `heisenbergEvol A t 1 = 1`. -/
lemma heisenbergEvol_one {n : ℕ} (A : QubitOp n) (t : ℝ) : heisenbergEvol A t 1 = 1 := by
  simp [heisenbergEvol_eq_timeEvol, timeEvol_neg_mul]

/-- `heisenbergEvol A t` commutes with `ℝ`-scalar multiplication. -/
lemma heisenbergEvol_smul_real {n : ℕ} (A : QubitOp n) (t r : ℝ) (O : QubitOp n) :
    heisenbergEvol A t (r • O) = r • heisenbergEvol A t O := by
  simp [heisenbergEvol]

/-- `heisenbergEvol A t` is additive. -/
lemma heisenbergEvol_add {n : ℕ} (A : QubitOp n) (t : ℝ) (O₁ O₂ : QubitOp n) :
    heisenbergEvol A t (O₁ + O₂) = heisenbergEvol A t O₁ + heisenbergEvol A t O₂ := by
  simp [heisenbergEvol, mul_add, add_mul]

/-- `heisenbergEvol A t` commutes with `ℂ`-scalar multiplication. -/
lemma heisenbergEvol_smul {n : ℕ} (A : QubitOp n) (t : ℝ) (c : ℂ) (O : QubitOp n) :
    heisenbergEvol A t (c • O) = c • heisenbergEvol A t O := by
  simp [heisenbergEvol]

/-- `heisenbergEvol A t` preserves finite sums. -/
lemma heisenbergEvol_sum {n : ℕ} {ι : Type*} (s : Finset ι) (A : QubitOp n) (t : ℝ)
    (f : ι → QubitOp n) :
    heisenbergEvol A t (∑ i ∈ s, f i) = ∑ i ∈ s, heisenbergEvol A t (f i) := by
  simp [heisenbergEvol, Finset.mul_sum, Finset.sum_mul]

/-- `heisenbergEvol A t` preserves the commutator bracket. -/
lemma heisenbergEvol_lie {n : ℕ} (A : QubitOp n) (t : ℝ) (O₁ O₂ : QubitOp n) :
    heisenbergEvol A t ⁅O₁, O₂⁆ = ⁅heisenbergEvol A t O₁, heisenbergEvol A t O₂⁆ := by
  rw [Ring.lie_def, Ring.lie_def, ← heisenbergEvol_mul, ← heisenbergEvol_mul]
  simp [heisenbergEvol_eq_timeEvol, mul_sub, sub_mul]

/-- `heisenbergEvol A t` preserves Hermiticity when `A` is Hermitian. -/
lemma heisenbergEvol_isHermitian {n : ℕ} {A O : QubitOp n}
    (hA : A.IsHermitian) (hO : O.IsHermitian) (t : ℝ) :
    (heisenbergEvol A t O).IsHermitian := by
  rw [heisenbergEvol_eq_timeEvol, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
    hO.eq]
  have h1 : (timeEvol A t)ᴴ = timeEvol A (-t) := star_timeEvol hA t
  have h2 : (timeEvol A (-t))ᴴ = timeEvol A t := by
    change star (timeEvol A (-t)) = timeEvol A t
    rw [star_timeEvol hA (-t), neg_neg]
  rw [h1, h2, mul_assoc]

/-- `heisenbergEvol A t` preserves the spectral norm when `A` is Hermitian. -/
lemma norm_heisenbergEvol {n : ℕ} {A : QubitOp n} (hA : A.IsHermitian) (t : ℝ) (O : QubitOp n) :
    ‖heisenbergEvol A t O‖ = ‖O‖ := by
  rw [heisenbergEvol_eq_timeEvol]
  have hstar : timeEvol A t = star (timeEvol A (-t)) := by
    have h := star_timeEvol hA (-t)
    simpa only [neg_neg] using h.symm
  rw [hstar]
  exact norm_conj_of_mem_unitary (timeEvol_mem_unitary hA (-t)) O

/-- Group composition of Heisenberg evolution. -/
lemma heisenbergEvol_add_time {n : ℕ} (A : QubitOp n) (s t : ℝ) (O : QubitOp n) :
    heisenbergEvol A (s + t) O = heisenbergEvol A s (heisenbergEvol A t O) := by
  simp only [heisenbergEvol_eq_timeEvol, neg_add, timeEvol_add, mul_assoc]
  have hcomm : timeEvol A s * timeEvol A t = timeEvol A t * timeEvol A s := by
    rw [← timeEvol_add, ← timeEvol_add, add_comm]
  rw [hcomm]

/-- Derivative of Heisenberg evolution: `∂_t (e^{iAt} O e^{-iAt}) = i [A, e^{iAt} O e^{-iAt}]`. -/
lemma hasDerivAt_heisenbergEvol {n : ℕ} (A O : QubitOp n) (t : ℝ) :
    HasDerivAt (fun s => heisenbergEvol A s O) (Complex.I • ⁅A, heisenbergEvol A t O⁆) t := by
  have hL := hasDerivAt_timeEvol_neg A t
  have hR := hasDerivAt_timeEvol_right A t
  have hprod := (hL.mul_const O).mul hR
  have hfun : (fun s => heisenbergEvol A s O) =
      fun s => (timeEvol A (-s) * O) * timeEvol A s :=
    funext fun s => heisenbergEvol_eq_timeEvol A s O
  rw [hfun]
  convert hprod using 1
  simp only [heisenbergEvol_eq_timeEvol, Ring.lie_def, smul_sub, smul_mul_assoc,
    mul_smul_comm, neg_smul, mul_neg, ← mul_assoc]
  abel

/-- `heisenbergEvol (-H) (-t) O = heisenbergEvol H t O`. -/
lemma heisenbergEvol_neg_ham {n : ℕ} (H : QubitOp n) (t : ℝ) (O : QubitOp n) :
    heisenbergEvol (-H) (-t) O = heisenbergEvol H t O := by
  simp [heisenbergEvol, smul_neg, mul_neg]

/-- `heisenbergEvol A · O` is continuous. -/
@[fun_prop]
lemma continuous_heisenbergEvol {n : ℕ} (A O : QubitOp n) :
    Continuous (fun t => heisenbergEvol A t O) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_heisenbergEvol A O t).continuousAt

/-- Continuity of finite sums of continuous functions into an additive topological monoid. -/
lemma continuous_finset_sum_fun {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Interval integrability of a finite sum of interval-integrable functions. -/
lemma intervalIntegrable_finset_sum_fun {E ι : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    exact (hf c (Finset.mem_insert_self c s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of `intervalIntegral` over finite sums. -/
lemma intervalIntegral_finset_sum_fun {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    have hsum := intervalIntegrable_finset_sum_fun s
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) hsum,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- `interactionHam A B α t` is skew-adjoint when `A` and `B` are Hermitian. -/
lemma interactionHam_skew {n : ℕ} {A B : QubitOp n} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (α t : ℝ) : star (interactionHam A B α t) = -interactionHam A B α t := by
  have h := skew_I_mul_smul_of_isHermitian (heisenbergEvol_isHermitian hA hB t) (-α)
  simpa [interactionHam, mul_neg, neg_mul] using h

/-- `interactionHam A B α` is continuous in `t`. -/
@[fun_prop]
lemma continuous_interactionHam {n : ℕ} (A B : QubitOp n) (α : ℝ) :
    Continuous (interactionHam A B α) :=
  (continuous_heisenbergEvol A B).const_smul (-Complex.I * (α : ℂ))

/-- Exact norm of `interactionHam A B α t`: `‖B_I(t)‖ = |α| ‖B‖`. -/
lemma norm_interactionHam {n : ℕ} {A : QubitOp n} (hA : A.IsHermitian) (B : QubitOp n)
    (α t : ℝ) : ‖interactionHam A B α t‖ = |α| * ‖B‖ := by
  rw [interactionHam, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, norm_heisenbergEvol hA]

/-- Norm bound `‖B_I(t)‖ ≤ |α| n d` for `k`-local `B` (Appendix A main.tex:L495). -/
lemma norm_interactionHam_le {n k : ℕ} {A B : QubitOp n} {d : ℝ}
    (hA : A.IsHermitian) (hB : IsKLocal n k d B) (α t : ℝ) :
    ‖interactionHam A B α t‖ ≤ |α| * (n : ℝ) * d := by
  rw [norm_interactionHam hA, mul_assoc]
  exact mul_le_mul_of_nonneg_left hB.norm_le (abs_nonneg α)

/-- `interactionUnitary A B α t` solves `∂_t U_{BI}(t) = B_I(t) U_{BI}(t)`. -/
lemma hasDerivAt_interactionUnitary {n : ℕ} (A B : QubitOp n) (α t : ℝ) :
    HasDerivAt (interactionUnitary A B α)
      (interactionHam A B α t * interactionUnitary A B α t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_interactionHam A B α) t

/-- `interactionUnitary A B α t` is unitary when `A` and `B` are Hermitian. -/
lemma interactionUnitary_mem_unitary {n : ℕ} {A B : QubitOp n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (α t : ℝ) :
    interactionUnitary A B α t ∈ unitary (QubitOp n) := by
  have hOp : MulOpposite.op (interactionUnitary A B α t) ∈ unitary (QubitOp n)ᵐᵒᵖ := by
    rw [interactionUnitary, TauCeti.op_dysonSeriesLeft]
    refine TauCeti.dysonSeries_mem_unitary ?_ ?_ t
    · exact MulOpposite.continuous_op.comp (continuous_interactionHam A B α)
    · intro s
      rw [← MulOpposite.op_star, interactionHam_skew hA hB α s, MulOpposite.op_neg]
  rw [Unitary.mem_iff] at hOp ⊢
  constructor
  · apply MulOpposite.op_injective
    simpa [MulOpposite.op_mul, MulOpposite.op_star] using hOp.2
  · apply MulOpposite.op_injective
    simpa [MulOpposite.op_mul, MulOpposite.op_star] using hOp.1

/-- `‖interactionUnitary A B α t‖ = 1` when `A` and `B` are Hermitian. -/
lemma norm_interactionUnitary {n : ℕ} {A B : QubitOp n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (α t : ℝ) :
    ‖interactionUnitary A B α t‖ = 1 :=
  norm_of_mem_unitary (interactionUnitary_mem_unitary hA hB α t)

/-- Interaction-picture factorization (Section 3 main.tex:L212, Appendix A main.tex:L489):
`e^{-i (A + α B) t} = e^{-i A t} T exp(∫₀ᵗ B_I(τ) dτ)`. -/
theorem timeEvol_add_eq_mul_interactionUnitary {n : ℕ} (A B : QubitOp n) (α t : ℝ) :
    timeEvol (A + (α : ℂ) • B) t = timeEvol A t * interactionUnitary A B α t := by
  let W : ℝ → QubitOp n := fun s => timeEvol A (-s) * timeEvol (A + (α : ℂ) • B) s
  have hW : ∀ s, HasDerivAt W (interactionHam A B α s * W s) s := by
    intro s
    have hL := hasDerivAt_timeEvol_neg_right A s
    have hR := hasDerivAt_timeEvol (A + (α : ℂ) • B) s
    convert hL.mul hR using 1
    simp only [W, interactionHam, heisenbergEvol_eq_timeEvol, smul_add, neg_smul, smul_smul]
    have hcancel : timeEvol A s * timeEvol A (-s) = 1 := timeEvol_mul_neg A s
    have h1 : (-Complex.I * (α : ℂ)) • (timeEvol A (-s) * B * timeEvol A s) *
        (timeEvol A (-s) * timeEvol (A + (α : ℂ) • B) s) =
        timeEvol A (-s) * ((-(Complex.I * (α : ℂ))) • B) *
          timeEvol (A + (α : ℂ) • B) s := by
      calc (-Complex.I * (α : ℂ)) • (timeEvol A (-s) * B * timeEvol A s) *
            (timeEvol A (-s) * timeEvol (A + (α : ℂ) • B) s)
          = (-Complex.I * (α : ℂ)) •
              (timeEvol A (-s) * B * ((timeEvol A s * timeEvol A (-s)) *
                timeEvol (A + (α : ℂ) • B) s)) := by
            simp [mul_assoc]
        _ = timeEvol A (-s) * ((-(Complex.I * (α : ℂ))) • B) *
              timeEvol (A + (α : ℂ) • B) s := by
            rw [hcancel, one_mul]
            simp [neg_mul]
    rw [h1]
    simp only [mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    abel
  have hEq : W t = interactionUnitary A B α t := by
    have h := TauCeti.eq_dysonSeriesLeft_mul (continuous_interactionHam A B α) hW t
    simpa [W, interactionUnitary] using h
  calc timeEvol (A + (α : ℂ) • B) t
      = (timeEvol A t * timeEvol A (-t)) * timeEvol (A + (α : ℂ) • B) t := by
        rw [timeEvol_mul_neg, one_mul]
    _ = timeEvol A t * W t := by simp [W, mul_assoc]
    _ = timeEvol A t * interactionUnitary A B α t := by rw [hEq]

/-- Subadditivity of approximation error for powers of unitaries:
`‖U^r - V^r‖ ≤ r ‖U - V‖`. -/
lemma norm_pow_sub_pow_le_of_mem_unitary {n : ℕ} {U V : QubitOp n}
    (hU : U ∈ unitary (QubitOp n)) (hV : V ∈ unitary (QubitOp n)) (r : ℕ) :
    ‖U ^ r - V ^ r‖ ≤ (r : ℝ) * ‖U - V‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    have hsplit : U ^ r * U - V ^ r * V = (U ^ r - V ^ r) * U + V ^ r * (U - V) := by
      noncomm_ring
    rw [hsplit]
    have hVr : V ^ r ∈ unitary (QubitOp n) := Submonoid.pow_mem _ hV r
    calc ‖(U ^ r - V ^ r) * U + V ^ r * (U - V)‖
        ≤ ‖(U ^ r - V ^ r) * U‖ + ‖V ^ r * (U - V)‖ := norm_add_le _ _
      _ = ‖U ^ r - V ^ r‖ + ‖U - V‖ := by
        rw [norm_mul_right_of_mem_unitary hU, norm_mul_left_of_mem_unitary hVr]
      _ ≤ (r : ℝ) * ‖U - V‖ + ‖U - V‖ := by linarith
      _ = ((r + 1 : ℕ) : ℝ) * ‖U - V‖ := by push_cast; ring

end UnitaryAndEvolution

section Duhamel

/-- Duhamel's principle (Appendix A, main.tex:L563): if `i ∂_t U(t) = H U(t)`,
`i ∂_t V(t) = H V(t) + E(t)`, and `U(0) = V(0) = 1`, then
`V(t) = U(t) - i ∫₀ᵗ U(t - s) E(s) ds`. -/
theorem duhamel_formula {n : ℕ} {H : QubitOp n} {U V E : ℝ → QubitOp n}
    (hE : Continuous E)
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hU : ∀ t, HasDerivAt U ((-Complex.I • H) * U t) t)
    (hV : ∀ t, HasDerivAt V ((-Complex.I • H) * V t + (-Complex.I) • E t) t)
    (t : ℝ) :
    V t = U t - Complex.I • ∫ s in (0 : ℝ)..t, U (t - s) * E s := by
  have hU_eq : ∀ s, U s = timeEvol H s := by
    intro s
    have h := TauCeti.eq_dysonSeriesLeft_mul (p := fun _ => -Complex.I • H) continuous_const hU s
    rw [hU0, mul_one, TauCeti.dysonSeriesLeft_const] at h
    rw [h, timeEvol_eq_exp_real_smul]
  let g : ℝ → QubitOp n := fun s => timeEvol H (-s) * V s
  have hg : ∀ s, HasDerivAt g ((-Complex.I) • (timeEvol H (-s) * E s)) s := by
    intro s
    have hL := hasDerivAt_timeEvol_neg_right H s
    convert hL.mul (hV s) using 1
    simp only [mul_add, neg_smul, neg_mul, mul_neg, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
    abel
  have hcont : Continuous (fun s => (-Complex.I) • (timeEvol H (-s) * E s)) :=
    (((continuous_timeEvol H).comp continuous_neg).mul hE).const_smul (-Complex.I)
  have hftc : ∫ s in (0 : ℝ)..t, (-Complex.I) • (timeEvol H (-s) * E s) = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s) (hcont.intervalIntegrable _ _)
  have hg0 : g 0 = 1 := by simp [g, hV0]
  have hgt : g t = 1 + ∫ s in (0 : ℝ)..t, (-Complex.I) • (timeEvol H (-s) * E s) := by
    rw [hftc, hg0]; abel
  have hmul : V t = timeEvol H t * g t := by
    simp [g, ← mul_assoc, timeEvol_mul_neg]
  rw [hmul, hgt, mul_add, mul_one, hU_eq t]
  have hint_eq : timeEvol H t * ∫ s in (0 : ℝ)..t, (-Complex.I) • (timeEvol H (-s) * E s) =
      (-Complex.I) • ∫ s in (0 : ℝ)..t, U (t - s) * E s := by
    have hint1 : IntervalIntegrable (fun s => timeEvol H (-s) * E s) MeasureTheory.volume 0 t :=
      (((continuous_timeEvol H).comp continuous_neg).mul hE).intervalIntegrable _ _
    rw [intervalIntegral.integral_smul, mul_smul_comm]
    let L : QubitOp n →L[ℝ] QubitOp n := ContinuousLinearMap.mul ℝ (QubitOp n) (timeEvol H t)
    have hL_comm : timeEvol H t * ∫ s in (0 : ℝ)..t, timeEvol H (-s) * E s =
        ∫ s in (0 : ℝ)..t, timeEvol H t * (timeEvol H (-s) * E s) :=
      (ContinuousLinearMap.intervalIntegral_comp_comm L hint1).symm
    rw [hL_comm]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hU_eq (t - s), ← mul_assoc, ← timeEvol_add, sub_eq_add_neg]
  rw [hint_eq, sub_eq_add_neg, neg_smul]

/-- Duhamel norm bound (Appendix A, main.tex:L567): under the hypotheses of `duhamel_formula` with
Hermitian `H` and `0 ≤ t`, `‖U(t) - V(t)‖ ≤ ∫₀ᵗ ‖E(s)‖ ds`. -/
theorem duhamel_norm_bound {n : ℕ} {H : QubitOp n} (hH : H.IsHermitian)
    {U V E : ℝ → QubitOp n} (hE : Continuous E)
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hU : ∀ t, HasDerivAt U ((-Complex.I • H) * U t) t)
    (hV : ∀ t, HasDerivAt V ((-Complex.I • H) * V t + (-Complex.I) • E t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖U t - V t‖ ≤ ∫ s in (0 : ℝ)..t, ‖E s‖ := by
  have hU_eq : ∀ s, U s = timeEvol H s := by
    intro s
    have h := TauCeti.eq_dysonSeriesLeft_mul (p := fun _ => -Complex.I • H) continuous_const hU s
    rw [hU0, mul_one, TauCeti.dysonSeriesLeft_const] at h
    rw [h, timeEvol_eq_exp_real_smul]
  rw [duhamel_formula hE hU0 hV0 hU hV t, sub_sub_cancel, norm_smul, Complex.norm_I, one_mul]
  calc ‖∫ s in (0 : ℝ)..t, U (t - s) * E s‖
      ≤ ∫ s in (0 : ℝ)..t, ‖U (t - s) * E s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ = ∫ s in (0 : ℝ)..t, ‖E s‖ := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [hU_eq (t - s), norm_mul_left_of_mem_unitary (timeEvol_mem_unitary hH (t - s))]

/-- Exponential perturbation bound for skew-adjoint operators (Appendix B, main.tex:L627):
`‖e^X - e^Y‖ ≤ ‖X - Y‖` whenever `star X = -X` and `star Y = -Y`. -/
theorem norm_exp_sub_exp_le_of_skew {n : ℕ} {X Y : QubitOp n}
    (hX : star X = -X) (hY : star Y = -Y) :
    ‖NormedSpace.exp X - NormedSpace.exp Y‖ ≤ ‖X - Y‖ := by
  have hEq : NormedSpace.exp X - NormedSpace.exp Y =
      ∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((1 - t) • X) * (X - Y) * NormedSpace.exp (t • Y) := by
    have h := TauCeti.exp_add_sub_exp_eq_integral Y (X - Y)
    simpa [add_sub_cancel] using h
  rw [hEq]
  calc ‖∫ t in (0 : ℝ)..1,
          NormedSpace.exp ((1 - t) • X) * (X - Y) * NormedSpace.exp (t • Y)‖
      ≤ ∫ t in (0 : ℝ)..1,
          ‖NormedSpace.exp ((1 - t) • X) * (X - Y) * NormedSpace.exp (t • Y)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ _t in (0 : ℝ)..1, ‖X - Y‖ := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have h1 : star ((1 - t) • X) = -((1 - t) • X) := by
          rw [star_smul, star_trivial, hX, smul_neg]
        have h2 : star (t • Y) = -(t • Y) := by
          rw [star_smul, star_trivial, hY, smul_neg]
        rw [norm_mul_right_of_mem_unitary (exp_mem_unitary_of_skew h2),
          norm_mul_left_of_mem_unitary (exp_mem_unitary_of_skew h1)]
    _ = ‖X - Y‖ := by simp

end Duhamel

end Papers.arxiv_2404_02966
