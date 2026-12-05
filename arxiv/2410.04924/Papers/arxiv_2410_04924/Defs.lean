module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxiang Chen, Meng Li, Xiaoming Sun,
   "Quantum Walk Search on Complete Multipartite Graph with Multiple Marked Vertices",
   arXiv:2410.04924, https://arxiv.org/abs/2410.04924. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coined Quantum Walk Search on Complete Multipartite Graphs: Core Definitions

This module defines the coined discrete-time quantum walk search model on finite simple graphs
(Section 2 and Section 4.1 of Chen, Li, and Sun, arXiv:2410.04924), specialized to complete
equipartite graphs `SimpleGraph.completeEquipartiteGraph M N` with `M` parts of equal size `N`.

## Main definitions

- `isMarkedCase1`: Case 1 marked-vertex predicate (`n` marked vertices in every part).
- `isMarkedCase2`: Case 2 marked-vertex predicate (`n` marked vertices in the first part only).
- `shiftMatrix`: shift operator `S|uv⟩ = |vu⟩` on `G.Dart`.
- `coinProjMatrix`, `coinMatrix`, `groverCoinMatrix`: parameterized coin operator
  `C(α) = ∑_u |u⟩⟨u| ⊗ [(1 - e^{-iα}) |s_u⟩⟨s_u| - I]`.
- `queryMatrix`, `standardQueryMatrix`: parameterized phase oracle `Q(β)`.
- `searchMatrix`, `standardSearchMatrix`: search operator `U(α, β) = S C(α) Q(β)`.
- `uniformInitialState`, `walkState`, `robustWalkMatrix`, `robustWalkState`, `successProb`:
  initial uniform superposition, non-robust and robust walk evolutions, and measurement success
  probability `p_succ(t)`.

## Main results

- `shiftMatrix_mem_unitaryGroup`, `coinMatrix_mem_unitaryGroup`, `queryMatrix_mem_unitaryGroup`,
  `searchMatrix_mem_unitaryGroup`, `robustWalkMatrix_mem_unitaryGroup`: unitarity of all walk
  operators.
- `coinMatrix_pi`, `coinMatrix_neg_pi`, `queryMatrix_pi`, `queryMatrix_neg_pi`,
  `searchMatrix_pi_pi`, `searchMatrix_neg_pi_neg_pi`: specialization at `α = β = ±π`.
- `norm_uniformInitialState`, `norm_walkState`, `norm_robustWalkState`: norm preservation.
-/

public section

namespace Papers.arxiv_2410_04924

open Complex SimpleGraph
open scoped BigOperators Matrix

section MarkedPredicates

/-- Case 1 marked-vertex predicate on `completeEquipartiteGraph M N`: in every subset `i : Fin M`,
the first `n` vertices (`j.val < n`) are marked. -/
def isMarkedCase1 (M N n : ℕ) (v : Fin M × Fin N) : Bool :=
  decide (v.2.val < n)

/-- Case 2 marked-vertex predicate on `completeEquipartiteGraph M N`: only the first `n` vertices
of the first subset (`i.val = 0 ∧ j.val < n`) are marked. -/
def isMarkedCase2 (M N n : ℕ) (v : Fin M × Fin N) : Bool :=
  decide (v.1.val = 0 ∧ v.2.val < n)

@[simp]
theorem isMarkedCase1_apply (M N n : ℕ) (i : Fin M) (j : Fin N) :
    isMarkedCase1 M N n (i, j) = decide (j.val < n) := by
  unfold isMarkedCase1; rfl

@[simp]
theorem isMarkedCase2_apply (M N n : ℕ) (i : Fin M) (j : Fin N) :
    isMarkedCase2 M N n (i, j) = decide (i.val = 0 ∧ j.val < n) := by
  unfold isMarkedCase2; rfl

end MarkedPredicates

section ShiftAndQueryBasic

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- The shift operator `S|uv⟩ = |vu⟩` on `G.Dart`. -/
def shiftMatrix : Matrix G.Dart G.Dart ℂ :=
  Matrix.of fun a b ↦ if a = b.symm then 1 else 0

@[simp]
theorem shiftMatrix_apply (a b : G.Dart) :
    shiftMatrix G a b = if a = b.symm then 1 else 0 := by
  unfold shiftMatrix; rfl

theorem star_shiftMatrix : star (shiftMatrix G) = shiftMatrix G := by
  ext a b
  rw [Matrix.star_apply, shiftMatrix_apply, shiftMatrix_apply]
  have hiff : b = a.symm ↔ a = b.symm := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  by_cases h1 : b = a.symm
  · have h2 : a = b.symm := hiff.mp h1
    rw [ite_eq_left h1, ite_eq_left h2, star_one]
  · have h2 : a ≠ b.symm := fun h ↦ h1 (hiff.mpr h)
    rw [ite_eq_right h1, ite_eq_right h2, star_zero]

/-- The parameterized query oracle `Q(β)`: multiplies `|uv⟩` by `e^{iβ}` if `u` is marked,
and leaves it unchanged otherwise. -/
noncomputable def queryMatrix (isMarked : V → Bool) (β : ℝ) : Matrix G.Dart G.Dart ℂ :=
  Matrix.diagonal fun d ↦ if isMarked d.fst then Complex.exp (Complex.I * (β : ℂ)) else 1

/-- The standard sign-flip query oracle `Q = Q(π)`. -/
noncomputable def standardQueryMatrix (isMarked : V → Bool) : Matrix G.Dart G.Dart ℂ :=
  Matrix.diagonal fun d ↦ if isMarked d.fst then -1 else 1

theorem queryMatrix_apply (isMarked : V → Bool) (β : ℝ) (a b : G.Dart) :
    queryMatrix G isMarked β a b =
      if a = b then (if isMarked a.fst then Complex.exp (Complex.I * (β : ℂ)) else 1) else 0 := by
  by_cases h : a = b
  · subst h; simp [queryMatrix]
  · simp [queryMatrix, h]

theorem queryMatrix_pi (isMarked : V → Bool) :
    queryMatrix G isMarked Real.pi = standardQueryMatrix G isMarked := by
  unfold queryMatrix standardQueryMatrix
  congr 1; ext d
  have h : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  simp [h]

theorem queryMatrix_neg_pi (isMarked : V → Bool) :
    queryMatrix G isMarked (-Real.pi) = standardQueryMatrix G isMarked := by
  unfold queryMatrix standardQueryMatrix
  congr 1; ext d
  have h : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    rw [Complex.ofReal_neg,
      show Complex.I * -(Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  by_cases hm : isMarked d.fst = true
  · rw [ite_eq_left hm, ite_eq_left hm, h]
  · rw [ite_eq_right hm, ite_eq_right hm]

theorem queryMatrix_zero (isMarked : V → Bool) : queryMatrix G isMarked 0 = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [queryMatrix]
  · simp [queryMatrix, h]

theorem star_queryMatrix (isMarked : V → Bool) (β : ℝ) :
    star (queryMatrix G isMarked β) = queryMatrix G isMarked (-β) := by
  unfold queryMatrix
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1; ext d
  change star (if isMarked d.fst then Complex.exp (Complex.I * (β : ℂ)) else 1) = _
  by_cases hm : isMarked d.fst = true
  · simp only [hm, ↓reduceIte, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I]
  · simp [hm]

end ShiftAndQueryBasic

section GraphOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem shiftMatrix_mul_shiftMatrix : shiftMatrix G * shiftMatrix G = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ c : G.Dart, shiftMatrix G a c * shiftMatrix G c b) =
      shiftMatrix G a a.symm * shiftMatrix G a.symm b :=
    Finset.sum_eq_single a.symm (fun c _ hc ↦ by
      have hne : a ≠ c.symm := fun h ↦ hc (by simp [h])
      simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum]
  have heq : a.symm = b.symm ↔ a = b :=
    ⟨fun h ↦ by simpa using congrArg Dart.symm h, fun h ↦ congrArg Dart.symm h⟩
  simp [heq]

theorem shiftMatrix_mem_unitaryGroup : shiftMatrix G ∈ Matrix.unitaryGroup G.Dart ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_shiftMatrix, shiftMatrix_mul_shiftMatrix]

theorem queryMatrix_mul_star (isMarked : V → Bool) (β : ℝ) :
    queryMatrix G isMarked β * star (queryMatrix G isMarked β) = 1 := by
  rw [star_queryMatrix]
  unfold queryMatrix
  rw [Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split_ifs
    · rw [← Complex.exp_add, Complex.ofReal_neg]
      have : Complex.I * (β : ℂ) + Complex.I * -(β : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem queryMatrix_mem_unitaryGroup (isMarked : V → Bool) (β : ℝ) :
    queryMatrix G isMarked β ∈ Matrix.unitaryGroup G.Dart ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (queryMatrix_mul_star G isMarked β)

/-- The vertex-local uniform-neighbor projection `∑_u |u⟩⟨u| ⊗ |s_u⟩⟨s_u|` on `G.Dart`. -/
noncomputable def coinProjMatrix : Matrix G.Dart G.Dart ℂ :=
  Matrix.of fun a b ↦ if a.fst = b.fst then ((G.degree a.fst : ℂ))⁻¹ else 0

@[simp]
theorem coinProjMatrix_apply (a b : G.Dart) :
    coinProjMatrix G a b = if a.fst = b.fst then ((G.degree a.fst : ℂ))⁻¹ else 0 := by
  unfold coinProjMatrix; rfl

theorem star_coinProjMatrix : star (coinProjMatrix G) = coinProjMatrix G := by
  ext a b
  rw [Matrix.star_apply, coinProjMatrix_apply, coinProjMatrix_apply]
  by_cases h : b.fst = a.fst
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
    simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

private lemma card_dart_fst_eq (u : V) :
    (Finset.univ.filter fun d : G.Dart ↦ d.fst = u).card = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun d _ ↦ d.snd) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
    (fun w hw ↦ ⟨⟨(u, w), (G.mem_neighborFinset u w).mp hw⟩, by simp, rfl⟩)
  · rw [Finset.mem_filter] at hd
    rw [G.mem_neighborFinset, ← hd.2]
    exact d.adj
  · rw [Finset.mem_filter] at hd₁ hd₂
    exact Dart.ext _ _ (Prod.ext (hd₁.2.trans hd₂.2.symm) h)

theorem coinProjMatrix_mul_coinProjMatrix :
    coinProjMatrix G * coinProjMatrix G = coinProjMatrix G := by
  ext a b
  rw [Matrix.mul_apply, coinProjMatrix_apply]
  by_cases hab : a.fst = b.fst
  · simp only [hab, ↓reduceIte]
    have hsum : (∑ c : G.Dart, coinProjMatrix G a c * coinProjMatrix G c b) =
        ∑ c ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = b.fst),
          (((G.degree b.fst : ℂ))⁻¹ * ((G.degree b.fst : ℂ))⁻¹) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c.fst = b.fst
      · have hac : a.fst = c.fst := hab.trans hc.symm
        rw [coinProjMatrix_apply, coinProjMatrix_apply, ite_eq_left hac, ite_eq_left hc,
          ite_eq_left hc, hab, hc]
      · have hne : a.fst ≠ c.fst := by rw [hab]; exact Ne.symm hc
        rw [coinProjMatrix_apply, coinProjMatrix_apply, ite_eq_right hne, ite_eq_right hc,
          ite_eq_right hc, mul_zero]
    rw [hsum, Finset.sum_const, card_dart_fst_eq, nsmul_eq_mul, hab]
    have hdeg_pos : 0 < G.degree b.fst := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b.snd, (G.mem_neighborFinset _ _).mpr b.adj⟩
    have hdeg_ne : (G.degree b.fst : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
    field_simp [hdeg_ne]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases h1 : a.fst = c.fst
    · have h2 : c.fst ≠ b.fst := h1 ▸ hab
      simp [coinProjMatrix_apply, h1, h2]
    · simp [coinProjMatrix_apply, h1]

/-- The parameterized coin operator
`C(α) = ∑_u |u⟩⟨u| ⊗ [(1 - e^{-iα}) |s_u⟩⟨s_u| - I]`. -/
noncomputable def coinMatrix (α : ℝ) : Matrix G.Dart G.Dart ℂ :=
  (1 - Complex.exp (-Complex.I * (α : ℂ))) • coinProjMatrix G - 1

/-- The standard Grover diffusion coin operator `C = C(π) = ∑_u |u⟩⟨u| ⊗ (2 |s_u⟩⟨s_u| - I)`. -/
noncomputable def groverCoinMatrix : Matrix G.Dart G.Dart ℂ :=
  (2 : ℂ) • coinProjMatrix G - 1

theorem coinMatrix_apply (α : ℝ) (a b : G.Dart) :
    coinMatrix G α a b =
      (1 - Complex.exp (-Complex.I * (α : ℂ))) *
          (if a.fst = b.fst then ((G.degree a.fst : ℂ))⁻¹ else 0) -
        if a = b then 1 else 0 := by
  simp [coinMatrix, Matrix.one_apply]

theorem coinMatrix_pi : coinMatrix G Real.pi = groverCoinMatrix G := by
  unfold coinMatrix groverCoinMatrix
  have h : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [h]
  norm_num

theorem coinMatrix_neg_pi : coinMatrix G (-Real.pi) = groverCoinMatrix G := by
  unfold coinMatrix groverCoinMatrix
  have h : Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    rw [Complex.ofReal_neg,
      show -Complex.I * -(Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  rw [h]
  norm_num

theorem coinMatrix_zero : coinMatrix G 0 = -1 := by
  simp [coinMatrix]

theorem star_coinMatrix (α : ℝ) : star (coinMatrix G α) = coinMatrix G (-α) := by
  unfold coinMatrix
  rw [star_sub, star_smul, star_one, star_coinProjMatrix]
  congr 2
  rw [star_sub, star_one, Complex.star_def, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_I, mul_comm]

theorem coinMatrix_mul_star (α : ℝ) : coinMatrix G α * star (coinMatrix G α) = 1 := by
  rw [star_coinMatrix]
  unfold coinMatrix
  set c₁ : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
  set c₂ : ℂ := 1 - Complex.exp (-Complex.I * ((-α : ℝ) : ℂ))
  have hc : c₁ * c₂ - c₁ - c₂ = 0 := by
    have hprod : Complex.exp (-Complex.I * (α : ℂ)) *
        Complex.exp (-Complex.I * ((-α : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, Complex.ofReal_neg]
      have : -Complex.I * (α : ℂ) + -Complex.I * -(α : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    dsimp only [c₁, c₂]
    calc (1 - Complex.exp (-Complex.I * ↑α)) * (1 - Complex.exp (-Complex.I * ↑(-α))) -
          (1 - Complex.exp (-Complex.I * ↑α)) - (1 - Complex.exp (-Complex.I * ↑(-α)))
        = Complex.exp (-Complex.I * ↑α) * Complex.exp (-Complex.I * ↑(-α)) - 1 := by ring
      _ = 0 := by rw [hprod, sub_self]
  calc (c₁ • coinProjMatrix G - 1) * (c₂ • coinProjMatrix G - 1)
      = (c₁ * c₂ - c₁ - c₂) • coinProjMatrix G + 1 := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, coinProjMatrix_mul_coinProjMatrix]
          ext a b
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = 1 := by rw [hc, zero_smul, zero_add]

theorem coinMatrix_mem_unitaryGroup (α : ℝ) :
    coinMatrix G α ∈ Matrix.unitaryGroup G.Dart ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (coinMatrix_mul_star G α)

/-- The parameterized quantum walk search operator `U(α, β) = S C(α) Q(β)`. -/
noncomputable def searchMatrix (isMarked : V → Bool) (α β : ℝ) : Matrix G.Dart G.Dart ℂ :=
  shiftMatrix G * coinMatrix G α * queryMatrix G isMarked β

/-- The standard non-robust quantum walk search operator `U = S C Q`. -/
noncomputable def standardSearchMatrix (isMarked : V → Bool) : Matrix G.Dart G.Dart ℂ :=
  shiftMatrix G * groverCoinMatrix G * standardQueryMatrix G isMarked

theorem searchMatrix_pi_pi (isMarked : V → Bool) :
    searchMatrix G isMarked Real.pi Real.pi = standardSearchMatrix G isMarked := by
  simp only [searchMatrix, standardSearchMatrix, coinMatrix_pi, queryMatrix_pi]

theorem searchMatrix_neg_pi_neg_pi (isMarked : V → Bool) :
    searchMatrix G isMarked (-Real.pi) (-Real.pi) = standardSearchMatrix G isMarked := by
  simp only [searchMatrix, standardSearchMatrix, coinMatrix_neg_pi, queryMatrix_neg_pi]

theorem searchMatrix_zero_zero (isMarked : V → Bool) :
    searchMatrix G isMarked 0 0 = -shiftMatrix G := by
  simp [searchMatrix, coinMatrix_zero, queryMatrix_zero]

theorem searchMatrix_mem_unitaryGroup (isMarked : V → Bool) (α β : ℝ) :
    searchMatrix G isMarked α β ∈ Matrix.unitaryGroup G.Dart ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (shiftMatrix_mem_unitaryGroup G) (coinMatrix_mem_unitaryGroup G α))
    (queryMatrix_mem_unitaryGroup G isMarked β)

theorem standardSearchMatrix_mem_unitaryGroup (isMarked : V → Bool) :
    standardSearchMatrix G isMarked ∈ Matrix.unitaryGroup G.Dart ℂ := by
  rw [← searchMatrix_pi_pi]
  exact searchMatrix_mem_unitaryGroup G isMarked Real.pi Real.pi

/-- One paired step `U(α, β₂) U(α, β₁)` of the robust quantum walk. -/
noncomputable def robustDoubleStepMatrix (isMarked : V → Bool) (α β₁ β₂ : ℝ) :
    Matrix G.Dart G.Dart ℂ :=
  searchMatrix G isMarked α β₂ * searchMatrix G isMarked α β₁

theorem robustDoubleStepMatrix_zero (isMarked : V → Bool) :
    robustDoubleStepMatrix G isMarked 0 0 0 = 1 := by
  simp [robustDoubleStepMatrix, searchMatrix_zero_zero, shiftMatrix_mul_shiftMatrix]

theorem robustDoubleStepMatrix_mem_unitaryGroup (isMarked : V → Bool) (α β₁ β₂ : ℝ) :
    robustDoubleStepMatrix G isMarked α β₁ β₂ ∈ Matrix.unitaryGroup G.Dart ℂ :=
  Submonoid.mul_mem _ (searchMatrix_mem_unitaryGroup G isMarked α β₂)
    (searchMatrix_mem_unitaryGroup G isMarked α β₁)

/-- The `2t`-step robust quantum walk operator
`(U(α_t, β_{t+1}) U(α_t, β_t)) ⋯ (U(α_1, β_2) U(α_1, β_1))`, indexed by `0`-based `Fin`. -/
noncomputable def robustWalkMatrix (isMarked : V → Bool) :
    (t : ℕ) → (Fin t → ℝ) → (Fin (t + 1) → ℝ) → Matrix G.Dart G.Dart ℂ
  | 0, _, _ => 1
  | t + 1, α, β =>
      robustDoubleStepMatrix G isMarked (α (Fin.last t))
        (β (Fin.castSucc (Fin.last t))) (β (Fin.last (t + 1))) *
      robustWalkMatrix isMarked t (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc)

@[simp]
theorem robustWalkMatrix_zero (isMarked : V → Bool) (α : Fin 0 → ℝ) (β : Fin 1 → ℝ) :
    robustWalkMatrix G isMarked 0 α β = 1 := by
  unfold robustWalkMatrix; rfl

theorem robustWalkMatrix_succ (isMarked : V → Bool) (t : ℕ) (α : Fin (t + 1) → ℝ)
    (β : Fin (t + 2) → ℝ) :
    robustWalkMatrix G isMarked (t + 1) α β =
      robustDoubleStepMatrix G isMarked (α (Fin.last t))
        (β (Fin.castSucc (Fin.last t))) (β (Fin.last (t + 1))) *
      robustWalkMatrix G isMarked t (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc) := by
  rfl

theorem robustWalkMatrix_mem_unitaryGroup (isMarked : V → Bool) (t : ℕ)
    (α : Fin t → ℝ) (β : Fin (t + 1) → ℝ) :
    robustWalkMatrix G isMarked t α β ∈ Matrix.unitaryGroup G.Dart ℂ := by
  induction t with
  | zero => exact Submonoid.one_mem _
  | succ t ih =>
    rw [robustWalkMatrix_succ]
    exact Submonoid.mul_mem _
      (robustDoubleStepMatrix_mem_unitaryGroup G isMarked _ _ _) (ih _ _)

end GraphOperators

section StatesBasic

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Apply a matrix on `G.Dart` to a state vector in `EuclideanSpace ℂ G.Dart`. -/
noncomputable def applyMatrix (A : Matrix G.Dart G.Dart ℂ)
    (ψ : EuclideanSpace ℂ G.Dart) : EuclideanSpace ℂ G.Dart :=
  WithLp.toLp 2 (A *ᵥ ψ.ofLp)

@[simp]
theorem applyMatrix_ofLp (A : Matrix G.Dart G.Dart ℂ) (ψ : EuclideanSpace ℂ G.Dart) :
    (applyMatrix G A ψ).ofLp = A *ᵥ ψ.ofLp := by
  unfold applyMatrix; rfl

theorem applyMatrix_mul (A B : Matrix G.Dart G.Dart ℂ) (ψ : EuclideanSpace ℂ G.Dart) :
    applyMatrix G (A * B) ψ = applyMatrix G A (applyMatrix G B ψ) := by
  ext d; simp [applyMatrix, Matrix.mulVec_mulVec]

/-- The uniform superposition initial state `|ψ_0⟩ = (1 / √|Dart(G)|) ∑_{d ∈ Dart(G)} |d⟩`. -/
noncomputable def uniformInitialState : EuclideanSpace ℂ G.Dart :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (Fintype.card G.Dart) : ℝ) : ℂ))⁻¹

@[simp]
theorem uniformInitialState_apply (d : G.Dart) :
    (uniformInitialState G).ofLp d = (((Real.sqrt (Fintype.card G.Dart) : ℝ) : ℂ))⁻¹ := by
  unfold uniformInitialState; rfl

theorem norm_uniformInitialState (hD : Nonempty G.Dart) :
    ‖uniformInitialState G‖ = 1 := by
  have hpos : (0 : ℝ) < Fintype.card G.Dart := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖uniformInitialState G‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformInitialState_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (uniformInitialState G)]

/-- Measurement success probability: probability that either the position vertex or coin vertex
is marked upon measuring both registers (`main.tex:167`). -/
noncomputable def successProb (isMarked : V → Bool) (ψ : EuclideanSpace ℂ G.Dart) : ℝ :=
  ∑ d : G.Dart, if isMarked d.fst || isMarked d.snd then ‖ψ.ofLp d‖ ^ 2 else 0

theorem successProb_nonneg (isMarked : V → Bool) (ψ : EuclideanSpace ℂ G.Dart) :
    0 ≤ successProb G isMarked ψ :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

theorem successProb_eq_norm_sq_sub_unmarked (isMarked : V → Bool)
    (ψ : EuclideanSpace ℂ G.Dart) :
    successProb G isMarked ψ =
      ‖ψ‖ ^ 2 -
        ∑ d : G.Dart, if !(isMarked d.fst || isMarked d.snd) then ‖ψ.ofLp d‖ ^ 2 else 0 := by
  rw [successProb, EuclideanSpace.norm_sq_eq, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  cases isMarked d.fst || isMarked d.snd <;> simp

theorem successProb_le_norm_sq (isMarked : V → Bool) (ψ : EuclideanSpace ℂ G.Dart) :
    successProb G isMarked ψ ≤ ‖ψ‖ ^ 2 := by
  rw [successProb_eq_norm_sq_sub_unmarked]
  have h : 0 ≤ ∑ d : G.Dart,
      if !(isMarked d.fst || isMarked d.snd) then ‖ψ.ofLp d‖ ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  linarith

end StatesBasic

section StatesUnitary

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp]
theorem applyMatrix_one (ψ : EuclideanSpace ℂ G.Dart) :
    applyMatrix G 1 ψ = ψ := by
  ext d; simp [applyMatrix]

theorem norm_applyMatrix_of_mem_unitaryGroup {A : Matrix G.Dart G.Dart ℂ}
    (hA : A ∈ Matrix.unitaryGroup G.Dart ℂ) (ψ : EuclideanSpace ℂ G.Dart) :
    ‖applyMatrix G A ψ‖ = ‖ψ‖ := by
  have hsq : ‖applyMatrix G A ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hinner :
        @inner ℂ _ _ (applyMatrix G A ψ) (applyMatrix G A ψ) = @inner ℂ _ _ ψ ψ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, applyMatrix_ofLp, Matrix.star_mulVec]
      have hU : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
      rw [Matrix.star_eq_conjTranspose] at hU
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
        Matrix.vecMul_one, dotProduct_comm]
    have hre := congrArg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
    simpa only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  nlinarith [norm_nonneg (applyMatrix G A ψ), norm_nonneg ψ]

theorem applyMatrix_searchMatrix (isMarked : V → Bool) (α β : ℝ)
    (ψ : EuclideanSpace ℂ G.Dart) :
    applyMatrix G (searchMatrix G isMarked α β) ψ =
      applyMatrix G (shiftMatrix G)
        (applyMatrix G (coinMatrix G α)
          (applyMatrix G (queryMatrix G isMarked β) ψ)) := by
  unfold searchMatrix
  rw [applyMatrix_mul, applyMatrix_mul]

theorem applyMatrix_robustDoubleStepMatrix (isMarked : V → Bool) (α β₁ β₂ : ℝ)
    (ψ : EuclideanSpace ℂ G.Dart) :
    applyMatrix G (robustDoubleStepMatrix G isMarked α β₁ β₂) ψ =
      applyMatrix G (searchMatrix G isMarked α β₂)
        (applyMatrix G (searchMatrix G isMarked α β₁) ψ) := by
  unfold robustDoubleStepMatrix
  rw [applyMatrix_mul]

/-- State after `t` steps of the non-robust quantum walk search starting from `ψ₀`. -/
noncomputable def walkState (isMarked : V → Bool) (t : ℕ)
    (ψ₀ : EuclideanSpace ℂ G.Dart) : EuclideanSpace ℂ G.Dart :=
  applyMatrix G ((standardSearchMatrix G isMarked) ^ t) ψ₀

@[simp]
theorem walkState_zero (isMarked : V → Bool) (ψ₀ : EuclideanSpace ℂ G.Dart) :
    walkState G isMarked 0 ψ₀ = ψ₀ := by
  unfold walkState
  rw [pow_zero, applyMatrix_one]

theorem walkState_succ (isMarked : V → Bool) (t : ℕ) (ψ₀ : EuclideanSpace ℂ G.Dart) :
    walkState G isMarked (t + 1) ψ₀ =
      applyMatrix G (standardSearchMatrix G isMarked) (walkState G isMarked t ψ₀) := by
  unfold walkState
  rw [pow_succ', applyMatrix_mul]

/-- State after `2t` steps of the robust quantum walk search starting from `ψ₀`. -/
noncomputable def robustWalkState (isMarked : V → Bool) (t : ℕ)
    (α : Fin t → ℝ) (β : Fin (t + 1) → ℝ)
    (ψ₀ : EuclideanSpace ℂ G.Dart) : EuclideanSpace ℂ G.Dart :=
  applyMatrix G (robustWalkMatrix G isMarked t α β) ψ₀

@[simp]
theorem robustWalkState_zero (isMarked : V → Bool) (α : Fin 0 → ℝ) (β : Fin 1 → ℝ)
    (ψ₀ : EuclideanSpace ℂ G.Dart) :
    robustWalkState G isMarked 0 α β ψ₀ = ψ₀ := by
  unfold robustWalkState
  rw [robustWalkMatrix_zero, applyMatrix_one]

theorem robustWalkState_succ (isMarked : V → Bool) (t : ℕ) (α : Fin (t + 1) → ℝ)
    (β : Fin (t + 2) → ℝ) (ψ₀ : EuclideanSpace ℂ G.Dart) :
    robustWalkState G isMarked (t + 1) α β ψ₀ =
      applyMatrix G (robustDoubleStepMatrix G isMarked (α (Fin.last t))
          (β (Fin.castSucc (Fin.last t))) (β (Fin.last (t + 1))))
        (robustWalkState G isMarked t (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc) ψ₀) := by
  unfold robustWalkState
  rw [robustWalkMatrix_succ, applyMatrix_mul]

theorem norm_walkState (isMarked : V → Bool) (t : ℕ) (ψ₀ : EuclideanSpace ℂ G.Dart) :
    ‖walkState G isMarked t ψ₀‖ = ‖ψ₀‖ :=
  norm_applyMatrix_of_mem_unitaryGroup G
    (Submonoid.pow_mem _ (standardSearchMatrix_mem_unitaryGroup G isMarked) t) ψ₀

theorem norm_robustWalkState (isMarked : V → Bool) (t : ℕ)
    (α : Fin t → ℝ) (β : Fin (t + 1) → ℝ) (ψ₀ : EuclideanSpace ℂ G.Dart) :
    ‖robustWalkState G isMarked t α β ψ₀‖ = ‖ψ₀‖ :=
  norm_applyMatrix_of_mem_unitaryGroup G
    (robustWalkMatrix_mem_unitaryGroup G isMarked t α β) ψ₀

end StatesUnitary

section CompleteEquipartiteHelpers

/-- Cardinality of the dart set of `completeEquipartiteGraph M N` is `M * (M - 1) * N ^ 2`. -/
theorem card_dart_completeEquipartiteGraph (M N : ℕ) :
    Fintype.card (completeEquipartiteGraph M N).Dart = M * (M - 1) * N ^ 2 := by
  have hsum : Fintype.card (completeEquipartiteGraph M N).Dart =
      ∑ v : Fin M × Fin N, (completeEquipartiteGraph M N).degree v := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun d ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact card_dart_fst_eq (completeEquipartiteGraph M N) v
  rw [hsum]
  simp_rw [SimpleGraph.degree_completeEquipartiteGraph]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

theorem nonempty_dart_completeEquipartiteGraph {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) :
    Nonempty (completeEquipartiteGraph M N).Dart := by
  refine ⟨⟨((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)), ?_⟩⟩
  simp

end CompleteEquipartiteHelpers

end Papers.arxiv_2410_04924

end
