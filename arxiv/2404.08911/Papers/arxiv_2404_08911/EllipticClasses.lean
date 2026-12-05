module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Weber, "Link patterns and elliptic
   Hecke algebra", arXiv:2404.08911, https://arxiv.org/abs/2404.08911, DOI:
   https://doi.org/10.1112/jlms.70648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08911.LinkPatterns
public import Papers.arxiv_2404_08911.DemazureAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Elliptic Classes of Link Patterns and the Basic `m = 4, r = 2` Flip Relation

Formalizes Sections 8, 13–14, and 16 of Andrzej Weber, *Link patterns and elliptic Hecke algebra*
(`arXiv:2404.08911`): the minimal elliptic class `ellMinClass` and its exact line-bundle type
`ellMinType`, consecutive loose-node annihilation, the reduced-word parameter-multiset bridge to
`invWeightMultiset`, permutation-indexed classes `ellClassPerm` and `ellClassBarPerm`, the basic
`m = 4, r = 2` charts/Jacobians and flip relation (Section 16), and erratum counterexamples for
the `w` vs. `w⁻¹` node-weight index typo and the introductory flip-relation parameter sign. All
theorems are proved under standard Lean axioms.
-/

public section

open Complex EllipticDynamicalRMatrix TauCeti TauCeti.BraidGroup
open scoped Real BigOperators Matrix

namespace Papers.arxiv_2404_08911

/-! ### 1. Minimal Elliptic Class, Bundle-Type Computation, and Loose-Node Annihilation -/

section MinClass

variable {K : Type*} [Field K]

/-- Minimal elliptic class $\mathcal{E}(\pi^{\min}_{m,r})$ in additive coordinates (Section 8). -/
def ellMinClass (θ : K → K) (m r : ℕ) (hrm : 2 * r ≤ m) (h u : K) (μ : Fin r → K)
    (x : Fin m → K) : K :=
  ∏ i : Fin r,
    (ellDelta θ (u + x ⟨i.1, by omega⟩ - x ⟨m - r + i.1, by omega⟩) (μ i) *
      ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - r + i.1 < j.1),
        ellDelta θ (u + x ⟨i.1, by omega⟩ - x j) h)

/-- Definitional expansion of `ellMinClass`. -/
theorem ellMinClass_def (θ : K → K) (m r : ℕ) (hrm : 2 * r ≤ m) (h u : K) (μ : Fin r → K)
    (x : Fin m → K) :
    ellMinClass θ m r hrm h u μ x =
      ∏ i : Fin r,
        (ellDelta θ (u + x ⟨i.1, by omega⟩ - x ⟨m - r + i.1, by omega⟩) (μ i) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - r + i.1 < j.1),
            ellDelta θ (u + x ⟨i.1, by omega⟩ - x j) h) := by rfl

/-- Explicit specialization of `ellMinClass` for `m = 4, r = 2` (Section 16). -/
theorem ellMinClass_42 (θ : K → K) (h u : K) (μ : Fin 2 → K) (x : Fin 4 → K) :
    ellMinClass θ 4 2 (by omega) h u μ x =
      ellDelta θ (u + x 0 - x 2) (μ 0) * ellDelta θ (u + x 1 - x 3) (μ 1) *
        ellDelta θ (u + x 0 - x 3) h := by
  rw [ellMinClass_def, Fin.prod_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 4 ↦ 4 - 2 + 0 < j.1) = {3} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 4 ↦ 4 - 2 + 1 < j.1) = ∅ := by decide
  simp only [Fin.val_zero, Fin.val_one, hf0, hf1, Finset.prod_singleton, Finset.prod_empty,
    mul_one]
  change ellDelta θ (u + x 0 - x 2) (μ 0) * ellDelta θ (u + x 0 - x 3) h *
      ellDelta θ (u + x 1 - x 3) (μ 1) = _
  ring

/-- Explicit specialization of `ellMinClass` for `m = 8, r = 2` (Section 13). -/
theorem ellMinClass_82 (θ : K → K) (h u : K) (μ : Fin 2 → K) (x : Fin 8 → K) :
    ellMinClass θ 8 2 (by omega) h u μ x =
      ellDelta θ (u + x 0 - x 6) (μ 0) * ellDelta θ (u + x 1 - x 7) (μ 1) *
        ellDelta θ (u + x 0 - x 7) h := by
  rw [ellMinClass_def, Fin.prod_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 8 ↦ 8 - 2 + 0 < j.1) = {7} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 8 ↦ 8 - 2 + 1 < j.1) = ∅ := by decide
  simp only [Fin.val_zero, Fin.val_one, hf0, hf1, Finset.prod_singleton, Finset.prod_empty,
    mul_one]
  change ellDelta θ (u + x 0 - x 6) (μ 0) * ellDelta θ (u + x 0 - x 7) h *
      ellDelta θ (u + x 1 - x 7) (μ 1) = _
  ring

/-- `ellMinClass` is invariant under transposing two consecutive loose nodes. -/
theorem ellMinClass_comp_loose_transposition (θ : K → K) (m r : ℕ) (hrm : 2 * r ≤ m)
    (h u : K) (μ : Fin r → K) (i : Fin (m - 1)) (hlo : r ≤ i.1) (hhi : i.1 + 1 < m - r)
    (x : Fin m → K) :
    ellMinClass θ m r hrm h u μ (x ∘ transposition i) = ellMinClass θ m r hrm h u μ x := by
  have hfix : ∀ a : Fin m, a.1 < r ∨ m - r ≤ a.1 → transposition i a = a := fun a ha ↦ by
    rw [transposition_eq_swap]
    refine Equiv.swap_apply_of_ne_of_ne (fun h1 ↦ ?_) (fun h2 ↦ ?_)
    · have := congrArg Fin.val h1; rw [val_strand] at this; omega
    · have := congrArg Fin.val h2; rw [val_strandSucc] at this; omega
  rw [ellMinClass_def, ellMinClass_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply, hfix ⟨k.1, by omega⟩ (Or.inl k.2),
    hfix ⟨m - r + k.1, by omega⟩ (Or.inr (by dsimp; omega))]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjl : m - r + k.1 < j.1 := (Finset.mem_filter.mp hj).2
  rw [hfix j (Or.inr (by omega))]

/-- Consecutive loose-node annihilation: $\mathcal{C}_i^{-h}(\mathcal{E}(\pi^{\min}_{m,r})) = 0$
for $r \le i$ and $i + 1 < m - r$ (Section 13). -/
theorem ellDemazure_loose_minClass_eq_zero {θ : K → K} [IsOddRiemannTheta θ]
    (m r : ℕ) (hrm : 2 * r ≤ m) (h u : K) (μ : Fin r → K) (i : Fin (m - 1))
    (hlo : r ≤ i.1) (hhi : i.1 + 1 < m - r) (x : Fin m → K) :
    ellDemazure θ h i (-h) (ellMinClass θ m r hrm h u μ) x = 0 := by
  rw [ellDemazure_def, ellMinClass_comp_loose_transposition θ m r hrm h u μ i hlo hhi x,
    show x (strand i) - x (strandSucc i) = -(x (strandSucc i) - x (strand i)) by ring, ← add_mul,
    add_comm (ellDelta θ _ (-h)), ellDelta_neg_add_self, zero_mul]

end MinClass

section MinClassPurity

/-- Index of the parameter $h$ in `Fin (r + 2)`. -/
def idxH (r : ℕ) : Fin (r + 2) := ⟨0, by omega⟩

/-- Index of the parameter $u$ in `Fin (r + 2)`. -/
def idxU (r : ℕ) : Fin (r + 2) := ⟨1, by omega⟩

/-- Index of the arc parameter $\mu_k$ in `Fin (r + 2)`. -/
def idxMu {r : ℕ} (k : Fin r) : Fin (r + 2) := ⟨k.1 + 2, by omega⟩

@[simp] theorem idxH_val (r : ℕ) : (idxH r).1 = 0 := by rfl
@[simp] theorem idxU_val (r : ℕ) : (idxU r).1 = 1 := by rfl
@[simp] theorem idxMu_val {r : ℕ} (k : Fin r) : (idxMu k).1 = k.1 + 2 := by rfl

/-- Total-coordinate evaluation of `ellMinClass (normTheta τ)` on `Fin (m + (r + 2)) → ℂ`. -/
noncomputable def ellMinClassTotal (τ : UpperHalfPlane) (m r : ℕ) (hrm : 2 * r ≤ m)
    (z : Fin (m + (r + 2)) → ℂ) : ℂ :=
  ellMinClass (normTheta τ) m r hrm
    (z (Fin.natAdd m (idxH r))) (z (Fin.natAdd m (idxU r)))
    (fun k ↦ z (Fin.natAdd m (idxMu k))) (fun j ↦ z (Fin.castAdd (r + 2) j))

/-- Definitional expansion of `ellMinClassTotal`. -/
theorem ellMinClassTotal_def (τ : UpperHalfPlane) (m r : ℕ) (hrm : 2 * r ≤ m)
    (z : Fin (m + (r + 2)) → ℂ) :
    ellMinClassTotal τ m r hrm z =
      ellMinClass (normTheta τ) m r hrm
        (z (Fin.natAdd m (idxH r))) (z (Fin.natAdd m (idxU r)))
        (fun k ↦ z (Fin.natAdd m (idxMu k))) (fun j ↦ z (Fin.castAdd (r + 2) j)) := by rfl

/-- Coordinate vector representing the linear form `u + x_i - x_j` in `Fin (m + (r + 2)) → ℤ`. -/
def minFactorVec (m r : ℕ) (i j : Fin m) : Fin (m + (r + 2)) → ℤ :=
  embedY (Pi.single (idxU r) (1 : ℤ)) + embedX (Pi.single i 1 - Pi.single j 1)

private theorem sum_minFactorVec (m r : ℕ) (i j : Fin m) (z : Fin (m + (r + 2)) → ℂ) :
    (∑ a, (minFactorVec m r i j a : ℂ) * z a) =
      z (Fin.natAdd m (idxU r)) + z (Fin.castAdd (r + 2) i) - z (Fin.castAdd (r + 2) j) := by
  rw [Fin.sum_univ_add]
  simp only [minFactorVec, Pi.add_apply, Pi.sub_apply, embedY_castAdd, embedY_natAdd,
    embedX_castAdd, embedX_natAdd, zero_add, add_zero, Int.cast_sub, sub_mul,
    Finset.sum_sub_distrib, Pi.single_apply, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem sum_embedY_single {m p : ℕ} (a : Fin p) (z : Fin (m + p) → ℂ) :
    (∑ c, (embedY (m := m) (Pi.single a (1 : ℤ)) c : ℂ) * z c) = z (Fin.natAdd m a) := by
  rw [Fin.sum_univ_add]
  simp [Pi.single_apply]

/-- Symmetric bundle-type matrix of `ellMinClassTotal τ m r hrm` (Section 13). -/
def ellMinType (m r : ℕ) (hrm : 2 * r ≤ m) :
    Matrix (Fin (m + (r + 2))) (Fin (m + (r + 2))) ℤ :=
  ∑ i : Fin r,
    (linPairMatrix (minFactorVec m r ⟨i.1, by omega⟩ ⟨m - r + i.1, by omega⟩)
        (embedY (Pi.single (idxMu i) 1)) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - r + i.1 < j.1),
        linPairMatrix (minFactorVec m r ⟨i.1, by omega⟩ j) (embedY (Pi.single (idxH r) 1)))

/-- Definitional expansion of `ellMinType`. -/
theorem ellMinType_def (m r : ℕ) (hrm : 2 * r ≤ m) :
    ellMinType m r hrm =
      ∑ i : Fin r,
        (linPairMatrix (minFactorVec m r ⟨i.1, by omega⟩ ⟨m - r + i.1, by omega⟩)
            (embedY (Pi.single (idxMu i) 1)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - r + i.1 < j.1),
            linPairMatrix (minFactorVec m r ⟨i.1, by omega⟩ j)
              (embedY (Pi.single (idxH r) 1))) := by rfl

private theorem isSymm_sum {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin n) (Fin n) ℤ) (hf : ∀ a ∈ s, (f a).IsSymm) :
    (∑ a ∈ s, f a).IsSymm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- `ellMinType m r hrm` is symmetric and its $xx$-block vanishes. -/
theorem ellMinType_isSymm_and_xx_zero (m r : ℕ) (hrm : 2 * r ≤ m) :
    (ellMinType m r hrm).IsSymm ∧
      ∀ j k : Fin m, ellMinType m r hrm (Fin.castAdd (r + 2) j) (Fin.castAdd (r + 2) k) = 0 := by
  refine ⟨?_, fun j k ↦ ?_⟩
  · rw [ellMinType_def]
    exact isSymm_sum Finset.univ _ fun i _ ↦
      (linPairMatrix_isSymm _ _).add
        (isSymm_sum _ _ fun _ _ ↦ linPairMatrix_isSymm _ _)
  · rw [ellMinType_def]
    simp only [Matrix.sum_apply, Matrix.add_apply, linPairMatrix_apply, embedY_castAdd,
      mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

private theorem isPureOfType_one (τ : UpperHalfPlane) {n : ℕ} :
    IsPureOfType τ (0 : Matrix (Fin n) (Fin n) ℤ) (fun _ ↦ (1 : ℂ)) :=
  (isPureOfType_def τ 0 _).mpr fun k l z ↦ by simp [lineBundleFactor_def]

private theorem isPureOfType_prod (τ : UpperHalfPlane) {n : ℕ} {α : Type*} (s : Finset α)
    (A : α → Matrix (Fin n) (Fin n) ℤ) (f : α → (Fin n → ℂ) → ℂ)
    (hf : ∀ a ∈ s, IsPureOfType τ (A a) (f a)) :
    IsPureOfType τ (∑ a ∈ s, A a) (fun z ↦ ∏ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPureOfType_one τ
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- `ellMinClassTotal τ m r hrm` is pure of type `ellMinType m r hrm` (Section 13). -/
theorem ellMinClassTotal_isPureOfType (τ : UpperHalfPlane) (m r : ℕ) (hrm : 2 * r ≤ m) :
    IsPureOfType τ (ellMinType m r hrm) (ellMinClassTotal τ m r hrm) := by
  have hfac : ∀ (i j : Fin m) (a : Fin (r + 2)),
      IsPureOfType τ (linPairMatrix (minFactorVec m r i j) (embedY (Pi.single a 1)))
        (fun z ↦ ellDelta (normTheta τ)
          (z (Fin.natAdd m (idxU r)) + z (Fin.castAdd (r + 2) i) - z (Fin.castAdd (r + 2) j))
          (z (Fin.natAdd m a))) := fun i j a ↦ by
    convert ellF_linear_isPureOfType τ (minFactorVec m r i j) (embedY (Pi.single a 1)) using 1
    funext z; rw [sum_minFactorVec, sum_embedY_single, ellF_eq_ellDelta_normTheta]
  rw [ellMinType_def]
  exact isPureOfType_prod τ Finset.univ
    (fun i : Fin r ↦
      linPairMatrix (minFactorVec m r ⟨i.1, by omega⟩ ⟨m - r + i.1, by omega⟩)
        (embedY (Pi.single (idxMu i) 1)) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - r + i.1 < j.1),
        linPairMatrix (minFactorVec m r ⟨i.1, by omega⟩ j) (embedY (Pi.single (idxH r) 1)))
    (fun i : Fin r ↦ fun z ↦
      ellDelta (normTheta τ)
        (z (Fin.natAdd m (idxU r)) + z (Fin.castAdd (r + 2) ⟨i.1, by omega⟩) -
          z (Fin.castAdd (r + 2) ⟨m - r + i.1, by omega⟩))
        (z (Fin.natAdd m (idxMu i))) *
      ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - r + i.1 < j.1),
        ellDelta (normTheta τ)
          (z (Fin.natAdd m (idxU r)) + z (Fin.castAdd (r + 2) ⟨i.1, by omega⟩) -
            z (Fin.castAdd (r + 2) j))
          (z (Fin.natAdd m (idxH r))))
    (fun i _ ↦ (hfac _ _ _).mul (isPureOfType_prod τ _ _ _ fun j _ ↦ hfac _ _ _))

/-- The $x$-coefficients of `ellMinType m r hrm - rhoMatrix` coincide with `minNodeWeight`
(Section 13, equation `(wpolczynnikixi)`). -/
theorem ellMinType_sub_rhoVec_eq_minNodeWeight (m r : ℕ) (hrm : 2 * r ≤ m) (j : Fin m)
    (a : Fin (r + 2)) :
    ellMinType m r hrm (Fin.castAdd (r + 2) j) (Fin.natAdd m a) -
        rhoVec m j * (Pi.single (idxH r) (1 : ℤ) : Fin (r + 2) → ℤ) a =
      minNodeWeight m r ((Pi.single (idxH r) (1 : ℤ) : Fin (r + 2) → ℤ) a)
        (fun k ↦ (Pi.single (idxMu k) (1 : ℤ) : Fin (r + 2) → ℤ) a) j := by
  have hlin : ∀ (i k : Fin m) (b : Fin (r + 2)),
      linPairMatrix (minFactorVec m r i k) (embedY (Pi.single b (1 : ℤ)))
        (Fin.castAdd (r + 2) j) (Fin.natAdd m a) =
        ((Pi.single i (1 : ℤ) : Fin m → ℤ) j - (Pi.single k (1 : ℤ) : Fin m → ℤ) j) *
          (Pi.single b (1 : ℤ) : Fin (r + 2) → ℤ) a := fun i k b ↦ by
    simp [linPairMatrix_apply, minFactorVec]
  rw [ellMinType_def]
  simp only [Matrix.sum_apply, Matrix.add_apply, Finset.sum_add_distrib]
  have hrew1 : (∑ i : Fin r,
      linPairMatrix (minFactorVec m r ⟨i.1, by omega⟩ ⟨m - r + i.1, by omega⟩)
        (embedY (Pi.single (idxMu i) 1)) (Fin.castAdd (r + 2) j) (Fin.natAdd m a)) =
      ∑ i : Fin r,
        ((Pi.single (⟨i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j -
          (Pi.single (⟨m - r + i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j) *
        (Pi.single (idxMu i) (1 : ℤ) : Fin (r + 2) → ℤ) a :=
    Finset.sum_congr rfl fun i _ ↦ hlin _ _ _
  have hrew2 : (∑ i : Fin r, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - r + i.1 < k.1),
      linPairMatrix (minFactorVec m r ⟨i.1, by omega⟩ k)
        (embedY (Pi.single (idxH r) 1)) (Fin.castAdd (r + 2) j) (Fin.natAdd m a)) =
      (∑ i : Fin r, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - r + i.1 < k.1),
        ((Pi.single (⟨i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j -
          (Pi.single k (1 : ℤ) : Fin m → ℤ) j)) *
        (Pi.single (idxH r) (1 : ℤ) : Fin (r + 2) → ℤ) a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ hlin _ _ _
  rw [hrew1, hrew2]
  by_cases hj1 : j.1 < r
  · rw [minNodeWeight_of_lt m r _ _ j hj1, rhoVec_def]
    have hs1 : (∑ i : Fin r,
        ((Pi.single (⟨i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j -
          (Pi.single (⟨m - r + i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j) *
        (Pi.single (idxMu i) (1 : ℤ) : Fin (r + 2) → ℤ) a) =
        (Pi.single (idxMu ⟨j.1, hj1⟩) (1 : ℤ) : Fin (r + 2) → ℤ) a := by
      rw [Finset.sum_eq_single ⟨j.1, hj1⟩]
      · simp [Pi.single_apply, show (⟨m - r + j.1, by omega⟩ : Fin m) ≠ j from
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
      · intro i _ hne
        have h1 : j ≠ (⟨i.1, by omega⟩ : Fin m) := fun h ↦
          hne (Fin.ext (by simpa using congrArg Fin.val h.symm))
        have h2 : j ≠ (⟨m - r + i.1, by omega⟩ : Fin m) := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [Pi.single_apply, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : (∑ i : Fin r, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - r + i.1 < k.1),
        ((Pi.single (⟨i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j -
          (Pi.single k (1 : ℤ) : Fin m → ℤ) j)) = ((r - 1 - j.1 : ℕ) : ℤ) := by
      rw [Finset.sum_eq_single ⟨j.1, hj1⟩]
      · have hcard : (Finset.univ.filter (fun k : Fin m ↦ m - r + j.1 < k.1)).card =
            r - 1 - j.1 := by
          have heq : Finset.univ.filter (fun k : Fin m ↦ m - r + j.1 < k.1) =
              Finset.Ioi ⟨m - r + j.1, by omega⟩ := by
            ext k; simp [Fin.lt_def]
          rw [heq, Fin.card_Ioi]; dsimp; omega
        have hsum1 : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - r + j.1 < k.1),
            ((Pi.single (⟨j.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j -
              (Pi.single k (1 : ℤ) : Fin m → ℤ) j)) =
            ∑ _k ∈ Finset.univ.filter (fun k : Fin m ↦ m - r + j.1 < k.1), (1 : ℤ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hklt : m - r + j.1 < k.1 := (Finset.mem_filter.mp hk).2
          have hne : j ≠ k := fun h ↦ by subst h; omega
          simp [hne]
        rw [hsum1]; simp [hcard]
      · intro i _ hne
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hklt : m - r + i.1 < k.1 := (Finset.mem_filter.mp hk).2
        have h1 : j ≠ (⟨i.1, by omega⟩ : Fin m) := fun h ↦
          hne (Fin.ext (by simpa using congrArg Fin.val h.symm))
        have h2 : j ≠ k := fun h ↦ by subst h; omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2]
    have hcast : ((r - 1 - j.1 : ℕ) : ℤ) + ((j.1 + 1 : ℕ) : ℤ) = (r : ℤ) := by omega
    linear_combination hcast * (Pi.single (idxH r) (1 : ℤ) : Fin (r + 2) → ℤ) a
  · by_cases hj2 : j.1 < m - r
    · rw [minNodeWeight_of_loose m r _ _ j (by omega) hj2, rhoVec_def]
      have hs1 : (∑ i : Fin r,
          ((Pi.single (⟨i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j -
            (Pi.single (⟨m - r + i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j) *
          (Pi.single (idxMu i) (1 : ℤ) : Fin (r + 2) → ℤ) a) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have h1 : j ≠ (⟨i.1, by omega⟩ : Fin m) := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h2 : j ≠ (⟨m - r + i.1, by omega⟩ : Fin m) := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2]
      have hs2 : (∑ i : Fin r, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - r + i.1 < k.1),
          ((Pi.single (⟨i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j -
            (Pi.single k (1 : ℤ) : Fin m → ℤ) j)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k hk ↦ by
          have hklt : m - r + i.1 < k.1 := (Finset.mem_filter.mp hk).2
          have h1 : j ≠ (⟨i.1, by omega⟩ : Fin m) := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h2 : j ≠ k := fun h ↦ by subst h; omega
          simp [h1, h2]
      rw [hs1, hs2]; ring
    · rw [minNodeWeight_of_ge m r _ _ hrm j (by omega), rhoVec_def]
      let l : Fin r := ⟨j.1 - (m - r), by omega⟩
      have hs1 : (∑ i : Fin r,
          ((Pi.single (⟨i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j -
            (Pi.single (⟨m - r + i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j) *
          (Pi.single (idxMu i) (1 : ℤ) : Fin (r + 2) → ℤ) a) =
          -(Pi.single (idxMu l) (1 : ℤ) : Fin (r + 2) → ℤ) a := by
        rw [Finset.sum_eq_single l]
        · have h1 : j ≠ (⟨l.1, by omega⟩ : Fin m) := fun h ↦ by
            have := congrArg Fin.val h; dsimp [l] at this; omega
          have h2 : j = (⟨m - r + l.1, by omega⟩ : Fin m) := Fin.ext (by dsimp [l]; omega)
          rw [Pi.single_eq_of_ne h1, h2, Pi.single_eq_same]; ring
        · intro i _ hne
          have h1 : j ≠ (⟨i.1, by omega⟩ : Fin m) := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h2 : j ≠ (⟨m - r + i.1, by omega⟩ : Fin m) := fun h ↦
            hne (Fin.ext (by have := congrArg Fin.val h; dsimp [l] at this ⊢; omega))
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : (∑ i : Fin r, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - r + i.1 < k.1),
          ((Pi.single (⟨i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j -
            (Pi.single k (1 : ℤ) : Fin m → ℤ) j)) = -(l.1 : ℤ) := by
        have hinner : ∀ i : Fin r,
            (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - r + i.1 < k.1),
              ((Pi.single (⟨i.1, by omega⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) j -
                (Pi.single k (1 : ℤ) : Fin m → ℤ) j)) =
              if i < l then (-1 : ℤ) else 0 := fun i ↦ by
          have h1 : j ≠ (⟨i.1, by omega⟩ : Fin m) := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [Pi.single_eq_of_ne h1, zero_sub, Finset.sum_neg_distrib]
          split_ifs with hil
          · rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hne; simp [hne.symm]
            · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have : i.1 < l.1 := hil; dsimp [l] at this; omega⟩) hnot
          · rw [Finset.sum_eq_zero]
            · simp
            · intro k hk
              have hklt : m - r + i.1 < k.1 := (Finset.mem_filter.mp hk).2
              have hne : j ≠ k := fun h ↦ by subst h; apply hil; exact Fin.mk_lt_mk.mpr (by omega)
              simp [hne]
        simp only [hinner, Finset.sum_ite, Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one,
          mul_zero, add_zero]
        have hcard : (Finset.univ.filter fun i : Fin r ↦ i < l).card = l.1 := by
          have : Finset.univ.filter (fun i : Fin r ↦ i < l) = Finset.Iio l := by ext x; simp
          rw [this, Fin.card_Iio]
        rw [hcard]
      rw [hs1, hs2]
      have hcast : -(l.1 : ℤ) + ((j.1 + 1 : ℕ) : ℤ) = ((m - r + 1 : ℕ) : ℤ) := by
        dsimp [l]; omega
      linear_combination hcast * (Pi.single (idxH r) (1 : ℤ) : Fin (r + 2) → ℤ) a

end MinClassPurity

/-- Counterexample to the printed node-weight index formula `v(w(i)) - v(w(i+1))` (Section 13):
for the 3-cycle `w = s_0 s_1` on `m = 3, r = 1`, `v(w(0)) - v(w(1)) ≠ v(w⁻¹(0)) - v(w⁻¹(1))`. -/
theorem paper_admissible_mu_inverse_false :
    let w : Equiv.Perm (Fin 3) :=
      transposition (n := 3) ⟨0, by omega⟩ * transposition (n := 3) ⟨1, by omega⟩
    let h : ℂ := 1 / 7
    let μ : Fin 1 → ℂ := ![(1 / 5 : ℂ)]
    minNodeWeight 3 1 h μ (w ⟨0, by omega⟩) - minNodeWeight 3 1 h μ (w ⟨1, by omega⟩) ≠
      minNodeWeight 3 1 h μ (w⁻¹ ⟨0, by omega⟩) - minNodeWeight 3 1 h μ (w⁻¹ ⟨1, by omega⟩) := by
  intro w h μ heq
  have ht0 : transposition (n := 3) ⟨0, by omega⟩ = Equiv.swap (0 : Fin 3) 1 := by
    rw [transposition_eq_swap,
      show strand (n := 3) ⟨0, by omega⟩ = (0 : Fin 3) from Fin.ext (val_strand _),
      show strandSucc (n := 3) ⟨0, by omega⟩ = (1 : Fin 3) from Fin.ext (val_strandSucc _)]
  have ht1 : transposition (n := 3) ⟨1, by omega⟩ = Equiv.swap (1 : Fin 3) 2 := by
    rw [transposition_eq_swap,
      show strand (n := 3) ⟨1, by omega⟩ = (1 : Fin 3) from Fin.ext (val_strand _),
      show strandSucc (n := 3) ⟨1, by omega⟩ = (2 : Fin 3) from Fin.ext (val_strandSucc _)]
  have hw_eq : w = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by rw [← ht0, ← ht1]
  have hw0 : w ⟨0, by omega⟩ = ⟨1, by omega⟩ := by rw [hw_eq]; decide
  have hw1 : w ⟨1, by omega⟩ = ⟨2, by omega⟩ := by rw [hw_eq]; decide
  have hwi0 : w⁻¹ ⟨0, by omega⟩ = ⟨2, by omega⟩ := by rw [hw_eq]; decide
  have hwi1 : w⁻¹ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by rw [hw_eq]; decide
  rw [hw0, hw1, hwi0, hwi1] at heq
  simp only [minNodeWeight_def, h, μ] at heq
  norm_num at heq

/-! ### 2. Reduced-Word `wordParams` ↔ `invWeightMultiset` Bridge & Permutation Classes -/

section ReducedWordBridge

variable {m : ℕ}

private def invFinset (w : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ w p.2 < w p.1

private theorem invFinset_cons_of_not_isLeftDescent {i : Fin (m - 1)} {w : Equiv.Perm (Fin m)}
    (hd : ¬ (TauCeti.permCoxeterSystem m).IsLeftDescent w i) :
    invFinset (transposition i * w) =
      insert (w⁻¹ (strand i), w⁻¹ (strandSucc i)) (invFinset w) ∧
    (w⁻¹ (strand i), w⁻¹ (strandSucc i)) ∉ invFinset w := by
  have hlt : w⁻¹ (strand i) < w⁻¹ (strandSucc i) := by
    rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, not_lt] at hd
    exact lt_of_le_of_ne hd (fun h ↦ strand_ne_strandSucc i (w⁻¹.injective h))
  have hnotmem : (w⁻¹ (strand i), w⁻¹ (strandSucc i)) ∉ invFinset w := by
    simp only [invFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
    intro _
    rw [show w (w⁻¹ (strand i)) = strand i from Equiv.apply_symm_apply w _,
      show w (w⁻¹ (strandSucc i)) = strandSucc i from Equiv.apply_symm_apply w _]
    exact le_of_lt (Fin.mk_lt_mk.mpr (by rw [val_strand, val_strandSucc]; omega))
  refine ⟨?_, hnotmem⟩
  apply Finset.ext; rintro ⟨a, b⟩
  rw [Finset.mem_insert, invFinset, invFinset, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Prod.mk.injEq, Equiv.Perm.mul_apply]
  have hswap : ∀ x y : Fin m, x ≠ y →
      (transposition i x < transposition i y ↔
        (x < y ∧ ¬ (x = strand i ∧ y = strandSucc i)) ∨ (x = strandSucc i ∧ y = strand i)) := by
    intro x y hxy
    have hsi : strand i < strandSucc i :=
      Fin.mk_lt_mk.mpr (by rw [val_strand, val_strandSucc]; omega)
    by_cases hx1 : x = strand i
    · subst hx1
      by_cases hy2 : y = strandSucc i
      · subst hy2
        simp [transposition_apply_strand, transposition_apply_strandSucc,
          not_lt_of_gt hsi, strand_ne_strandSucc i]
      · have hy1 : y ≠ strand i := hxy.symm
        rw [transposition_apply_strand, transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne hy1 hy2]
        have hy_gt : strandSucc i < y ↔ strand i < y := by
          simp only [Fin.lt_def, val_strand, val_strandSucc]
          have h1 : y.1 ≠ i.1 := fun h ↦ hy1 (Fin.ext (by rw [val_strand]; exact h))
          have h2 : y.1 ≠ i.1 + 1 := fun h ↦ hy2 (Fin.ext (by rw [val_strandSucc]; exact h))
          omega
        simp [hy2, hy_gt, strand_ne_strandSucc i]
    · by_cases hx2 : x = strandSucc i
      · subst hx2
        by_cases hy1 : y = strand i
        · subst hy1
          simp [transposition_apply_strand, transposition_apply_strandSucc, hsi]
        · have hy2 : y ≠ strandSucc i := hxy.symm
          rw [transposition_apply_strandSucc, transposition_eq_swap,
            Equiv.swap_apply_of_ne_of_ne hy1 hy2]
          have hy_gt : strand i < y ↔ strandSucc i < y := by
            simp only [Fin.lt_def, val_strand, val_strandSucc]
            have h1 : y.1 ≠ i.1 := fun h ↦ hy1 (Fin.ext (by rw [val_strand]; exact h))
            have h2 : y.1 ≠ i.1 + 1 := fun h ↦ hy2 (Fin.ext (by rw [val_strandSucc]; exact h))
            omega
          simp [hy1, hy_gt, (strand_ne_strandSucc i).symm]
      · by_cases hy1 : y = strand i
        · subst hy1
          rw [transposition_apply_strand, transposition_eq_swap,
            Equiv.swap_apply_of_ne_of_ne hx1 hx2]
          have hx_lt : x < strandSucc i ↔ x < strand i := by
            simp only [Fin.lt_def, val_strand, val_strandSucc]
            have h1 : x.1 ≠ i.1 := fun h ↦ hx1 (Fin.ext (by rw [val_strand]; exact h))
            have h2 : x.1 ≠ i.1 + 1 := fun h ↦ hx2 (Fin.ext (by rw [val_strandSucc]; exact h))
            omega
          simp [hx1, hx2, hx_lt]
        · by_cases hy2 : y = strandSucc i
          · subst hy2
            rw [transposition_apply_strandSucc, transposition_eq_swap,
              Equiv.swap_apply_of_ne_of_ne hx1 hx2]
            have hx_lt : x < strand i ↔ x < strandSucc i := by
              simp only [Fin.lt_def, val_strand, val_strandSucc]
              have h1 : x.1 ≠ i.1 := fun h ↦ hx1 (Fin.ext (by rw [val_strand]; exact h))
              have h2 : x.1 ≠ i.1 + 1 := fun h ↦ hx2 (Fin.ext (by rw [val_strandSucc]; exact h))
              omega
            simp [hx1, hx2, hx_lt]
          · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne hy1 hy2]
            simp [hx1, hx2]
  constructor
  · rintro ⟨hab, htr⟩
    have hwbne : w b ≠ w a := fun h ↦ ne_of_lt hab (w.injective h.symm)
    rw [hswap (w b) (w a) hwbne] at htr
    rcases htr with ⟨hwb, _⟩ | ⟨hb, ha⟩
    · exact Or.inr ⟨hab, hwb⟩
    · exact Or.inl ⟨by rw [← ha]; exact (Equiv.symm_apply_apply w a).symm,
        by rw [← hb]; exact (Equiv.symm_apply_apply w b).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hab, hwb⟩)
    · refine ⟨hlt, ?_⟩
      rw [show w (w⁻¹ (strandSucc i)) = strandSucc i from Equiv.apply_symm_apply w _,
        show w (w⁻¹ (strand i)) = strand i from Equiv.apply_symm_apply w _,
        transposition_apply_strand, transposition_apply_strandSucc]
      exact Fin.mk_lt_mk.mpr (by rw [val_strand, val_strandSucc]; omega)
    · refine ⟨hab, ?_⟩
      have hwbne : w b ≠ w a := fun h ↦ ne_of_lt hab (w.injective h.symm)
      rw [hswap (w b) (w a) hwbne]
      refine Or.inl ⟨hwb, fun ⟨hb, ha⟩ ↦ ?_⟩
      have ha' : a = w⁻¹ (strandSucc i) := by rw [← ha]; exact (Equiv.symm_apply_apply w a).symm
      have hb' : b = w⁻¹ (strand i) := by rw [← hb]; exact (Equiv.symm_apply_apply w b).symm
      exact lt_asymm hab (by rw [ha', hb']; exact hlt)

/-- **Bridge theorem**: for any reduced word `ω` with `w = wordProd ω`, the multiset of Demazure
parameters `wordParams α ω` equals the multiset of inversion differences `α p.1 - α p.2`. -/
theorem wordParams_multiset_eq_inversions {V : Type*} [AddCommGroup V] (α : Fin m → V)
    {ω : List (Fin (m - 1))} (hred : (TauCeti.permCoxeterSystem m).IsReduced ω) :
    let w := (TauCeti.permCoxeterSystem m).wordProd ω
    (wordParams α ω : Multiset V) =
      ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ w p.2 < w p.1).val).map
        fun p ↦ α p.1 - α p.2 := by
  induction ω with
  | nil =>
      simp only [wordParams_nil, Multiset.coe_nil, CoxeterSystem.wordProd_nil,
        Equiv.Perm.one_apply]
      have hempty : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ p.2 < p.1) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        exact fun h ↦ not_lt_of_gt h
      rw [hempty]; rfl
  | cons i ω ih =>
      have hred' : (TauCeti.permCoxeterSystem m).IsReduced ω := by
        simpa using hred.drop 1
      have hdesc : ¬ (TauCeti.permCoxeterSystem m).IsLeftDescent
          ((TauCeti.permCoxeterSystem m).wordProd ω) i := by
        have h1 := hred.isLeftDescent_wordProd_cons
        rw [CoxeterSystem.wordProd_cons, CoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul,
          CoxeterSystem.simple_mul_simple_cancel_left] at h1
        exact h1
      obtain ⟨hins, hnot⟩ := invFinset_cons_of_not_isLeftDescent hdesc
      dsimp only
      rw [wordParams_cons, CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple]
      change _ ::ₘ (wordParams α ω : Multiset V) = (invFinset (transposition i * _)).val.map _
      rw [hins, Finset.insert_val_of_notMem hnot, Multiset.map_cons, ih hred']
      rfl

/-- For `α = minNodeWeight m r h (μ ∘ σ)`, the multiset of reduced-word parameters coincides with
`invWeightMultiset m r h μ σ w`. -/
theorem wordParams_multiset_eq_invWeightMultiset {K : Type*} [CommRing K] (r : ℕ) (h : K)
    (μ : Fin r → K) (σ : Equiv.Perm (Fin r)) {ω : List (Fin (m - 1))}
    (hred : (TauCeti.permCoxeterSystem m).IsReduced ω) :
    (wordParams (minNodeWeight m r h (μ ∘ σ)) ω : Multiset K) =
      invWeightMultiset m r h μ σ ((TauCeti.permCoxeterSystem m).wordProd ω) := by
  rw [wordParams_multiset_eq_inversions _ hred, invWeightMultiset_def]

/-- Every permutation `w : Equiv.Perm (Fin m)` admits a reduced word in `permCoxeterSystem m`. -/
theorem exists_reduced_word (w : Equiv.Perm (Fin m)) :
    ∃ ω : List (Fin (m - 1)),
      (TauCeti.permCoxeterSystem m).IsReduced ω ∧
      (TauCeti.permCoxeterSystem m).wordProd ω = w := by
  obtain ⟨ω, hred, hw⟩ := (TauCeti.permCoxeterSystem m).exists_isReduced w
  exact ⟨ω, hred, hw.symm⟩

end ReducedWordBridge

section PermClasses

variable {K : Type*} [Field K]

/-- Unnormalized elliptic class $\mathcal{C}_w^{\nu}(\mathcal{E}(\pi^{\min}_{m,r}))$ attached to a
permutation `w : Equiv.Perm (Fin m)` via a chosen reduced word (Section 14). -/
noncomputable def ellClassPerm (θ : K → K) (m r : ℕ) (hrm : 2 * r ≤ m) (h u : K) (μ : Fin r → K)
    (w : Equiv.Perm (Fin m)) (x : Fin m → K) : K :=
  ellDemazureWord θ h (minNodeWeight m r h μ) (exists_reduced_word w).choose
    (ellMinClass θ m r hrm h u μ) x

/-- Normalized elliptic class $\overline{\mathcal{C}}_w^{\nu}(\mathcal{E}(\pi^{\min}_{m,r}))$
attached to a permutation `w : Equiv.Perm (Fin m)` via a chosen reduced word (Section 14). -/
noncomputable def ellClassBarPerm (θ : K → K) (m r : ℕ) (hrm : 2 * r ≤ m) (h u : K)
    (μ : Fin r → K) (w : Equiv.Perm (Fin m)) (x : Fin m → K) : K :=
  ellDemazureBarWord θ h (minNodeWeight m r h μ) (exists_reduced_word w).choose
    (ellMinClass θ m r hrm h u μ) x

/-- Definitional expansion of `ellClassPerm`. -/
theorem ellClassPerm_def (θ : K → K) (m r : ℕ) (hrm : 2 * r ≤ m) (h u : K) (μ : Fin r → K)
    (w : Equiv.Perm (Fin m)) (x : Fin m → K) :
    ellClassPerm θ m r hrm h u μ w x =
      ellDemazureWord θ h (minNodeWeight m r h μ) (exists_reduced_word w).choose
        (ellMinClass θ m r hrm h u μ) x := by rfl

/-- Definitional expansion of `ellClassBarPerm`. -/
theorem ellClassBarPerm_def (θ : K → K) (m r : ℕ) (hrm : 2 * r ≤ m) (h u : K) (μ : Fin r → K)
    (w : Equiv.Perm (Fin m)) (x : Fin m → K) :
    ellClassBarPerm θ m r hrm h u μ w x =
      ellDemazureBarWord θ h (minNodeWeight m r h μ) (exists_reduced_word w).choose
        (ellMinClass θ m r hrm h u μ) x := by rfl

/-- **Corollary (Section 14, reduced-word independence of unnormalized classes)**:
for any reduced word `ω` of `w`, `ellClassPerm` equals `ellDemazureWord` along `ω`. -/
theorem ellClassPerm_eq_word {θ : K → K} [IsOddRiemannTheta θ] {m r : ℕ} (hrm : 2 * r ≤ m)
    {h u : K} {μ : Fin r → K} {w : Equiv.Perm (Fin m)} {ω : List (Fin (m - 1))}
    (hred : (TauCeti.permCoxeterSystem m).IsReduced ω)
    (hprod : (TauCeti.permCoxeterSystem m).wordProd ω = w) {x : Fin m → K}
    (hx : ∀ a b : Fin m, a ≠ b → θ (x a - x b) ≠ 0) (hh : θ h ≠ 0)
    (hinv : ∀ ν ∈ invWeightMultiset m r h μ 1 w, θ ν ≠ 0) :
    ellClassPerm θ m r hrm h u μ w x =
      ellDemazureWord θ h (minNodeWeight m r h μ) ω (ellMinClass θ m r hrm h u μ) x := by
  have hspec := (exists_reduced_word w).choose_spec
  rw [ellClassPerm_def]
  refine ellDemazureWord_eq_of_isReduced (minNodeWeight m r h μ) hspec.1 hred
    (hspec.2.trans hprod.symm) _ x hx hh fun ν hν ↦ ?_
  have hmem : ν ∈ (wordParams (minNodeWeight m r h μ)
      (exists_reduced_word w).choose : Multiset K) :=
    Multiset.mem_coe.mpr hν
  have hms := wordParams_multiset_eq_invWeightMultiset r h μ 1 hspec.1
  rw [hspec.2] at hms
  exact hinv ν (hms ▸ hmem)

/-- **Corollary (Section 14, arbitrary-word independence of normalized classes)**:
for any word `ω` representing `w` with valid parameters, `ellClassBarPerm` equals
`ellDemazureBarWord` along `ω`. -/
theorem ellClassBarPerm_eq_word {θ : K → K} [IsOddRiemannTheta θ] {m r : ℕ} (hrm : 2 * r ≤ m)
    {h u : K} {μ : Fin r → K} {w : Equiv.Perm (Fin m)} {ω : List (Fin (m - 1))}
    (hprod : (TauCeti.permCoxeterSystem m).wordProd ω = w) {x : Fin m → K}
    (hx : ∀ a b : Fin m, a ≠ b → θ (x a - x b) ≠ 0) (hh : θ h ≠ 0)
    (hpar : ∀ ν ∈ wordParams (minNodeWeight m r h μ) ω, θ ν ≠ 0 ∧ θ (ν + h) ≠ 0)
    (hinv : ∀ ν ∈ invWeightMultiset m r h μ 1 w, θ ν ≠ 0 ∧ θ (ν + h) ≠ 0) :
    ellClassBarPerm θ m r hrm h u μ w x =
      ellDemazureBarWord θ h (minNodeWeight m r h μ) ω (ellMinClass θ m r hrm h u μ) x := by
  have hspec := (exists_reduced_word w).choose_spec
  rw [ellClassBarPerm_def]
  refine ellDemazureBarWord_eq_of_wordProd_eq (minNodeWeight m r h μ) (hspec.2.trans hprod.symm)
    _ x hx hh (fun ν hν ↦ ?_) hpar
  have hmem : ν ∈ (wordParams (minNodeWeight m r h μ)
      (exists_reduced_word w).choose : Multiset K) :=
    Multiset.mem_coe.mpr hν
  have hms := wordParams_multiset_eq_invWeightMultiset r h μ 1 hspec.1
  rw [hspec.2] at hms
  exact hinv ν (hms ▸ hmem)

/-- Exact normalization relation between `ellClassPerm` and `ellClassBarPerm` via the inversion
weight multiset (Section 17). -/
theorem ellClassPerm_eq_prod_mul_barPerm {θ : K → K} {m r : ℕ} (hrm : 2 * r ≤ m)
    {h u : K} {μ : Fin r → K} (w : Equiv.Perm (Fin m)) (x : Fin m → K) (hh : θ h ≠ 0)
    (hinv : ∀ ν ∈ invWeightMultiset m r h μ 1 w, θ ν ≠ 0 ∧ θ (ν + h) ≠ 0) :
    ellClassPerm θ m r hrm h u μ w x =
      ((invWeightMultiset m r h μ 1 w).map fun ν ↦ ellDelta θ ν h).prod *
        ellClassBarPerm θ m r hrm h u μ w x := by
  have hspec := (exists_reduced_word w).choose_spec
  have hms : (wordParams (minNodeWeight m r h μ) (exists_reduced_word w).choose : Multiset K) =
      invWeightMultiset m r h μ 1 w := by
    have h1 := wordParams_multiset_eq_invWeightMultiset r h μ 1 hspec.1
    rw [hspec.2] at h1
    exact h1
  have hden : ∀ ν ∈ wordParams (minNodeWeight m r h μ) (exists_reduced_word w).choose,
      ellDelta θ ν h ≠ 0 := fun ν hν ↦ by
    have hmem : ν ∈ invWeightMultiset m r h μ 1 w := hms ▸ Multiset.mem_coe.mpr hν
    rw [ellDelta_def]
    exact div_ne_zero (hinv ν hmem).2 (mul_ne_zero (hinv ν hmem).1 hh)
  rw [ellClassPerm_def, ellClassBarPerm_def, ellDemazureWord_eq_prod_mul_barWord _ _ _ _ _ _ hden,
    ← hms, Multiset.map_coe, Multiset.prod_coe]

/-- Unnormalized total-space elliptic Demazure word operator (Section 14). -/
noncomputable def ellDemazureWordTotal (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p)
    (α : Fin m → Fin p → ℤ) :
    List (Fin (m - 1)) → ((Fin (m + p) → ℂ) → ℂ) → (Fin (m + p) → ℂ) → ℂ
  | [], f => f
  | i :: ω, f =>
      let w' := (TauCeti.permCoxeterSystem m).wordProd ω
      ellDemazureTotal τ m p ih i
        (fun a ↦ α (w'⁻¹ (strand i)) a - α (w'⁻¹ (strandSucc i)) a)
        (ellDemazureWordTotal τ m p ih α ω f)

@[simp] theorem ellDemazureWordTotal_nil (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p)
    (α : Fin m → Fin p → ℤ) (f : (Fin (m + p) → ℂ) → ℂ) :
    ellDemazureWordTotal τ m p ih α [] f = f := by rfl

@[simp] theorem ellDemazureWordTotal_cons (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p)
    (α : Fin m → Fin p → ℤ) (i : Fin (m - 1)) (ω : List (Fin (m - 1)))
    (f : (Fin (m + p) → ℂ) → ℂ) :
    ellDemazureWordTotal τ m p ih α (i :: ω) f = ellDemazureTotal τ m p ih i
      (fun a ↦ α (((TauCeti.permCoxeterSystem m).wordProd ω)⁻¹ (strand i)) a -
        α (((TauCeti.permCoxeterSystem m).wordProd ω)⁻¹ (strandSucc i)) a)
      (ellDemazureWordTotal τ m p ih α ω f) := by rfl

/-- **Corollary 14.1, Part 2 (unnormalized bundle-type purity, `main.tex:1178–1181`)**:
if $A$ is $x$-linear, $f$ is pure of type $A$, and $\alpha_j = (A - \rho_m h)_{x_j,\cdot}$, then
the unnormalized word operator $\mathfrak{C}^\diamond_\omega(f)$ is pure of type
$w(A - \rho_m h) + \rho_m h$ where $w = \mathrm{wordProd}(\omega)$. -/
theorem ellDemazureWordTotal_isPureOfType (τ : UpperHalfPlane) {m p : ℕ} (ih : Fin p)
    {A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ} (hA : IsXLinearType A)
    {f : (Fin (m + p) → ℂ) → ℂ} (hf : IsPureOfType τ A f) (ω : List (Fin (m - 1))) :
    let α : Fin m → Fin p → ℤ :=
      fun j a ↦ A (Fin.castAdd p j) (Fin.natAdd m a) -
        rhoVec m j * (Pi.single ih (1 : ℤ) : Fin p → ℤ) a
    let w := (TauCeti.permCoxeterSystem m).wordProd ω
    IsPureOfType τ (permMatrixAct w (A - rhoMatrix m p ih) + rhoMatrix m p ih)
      (ellDemazureWordTotal τ m p ih α ω f) := by
  intro α; induction ω with
  | nil =>
      simpa [CoxeterSystem.wordProd_nil] using hf
  | cons i ω ih_ω =>
      let w' := (TauCeti.permCoxeterSystem m).wordProd ω
      let A' := permMatrixAct w' (A - rhoMatrix m p ih) + rhoMatrix m p ih
      have hA' : IsXLinearType A' := (isXLinearType_iff A').2
        ⟨by
          dsimp only [A']; rw [rhoMatrix_def]
          exact (permMatrixAct_isSymm w'
            (((isXLinearType_iff A).1 hA).1.sub (linPairMatrix_isSymm _ _))).add
            (linPairMatrix_isSymm _ _),
          fun _ _ ↦ by simp [A', rhoMatrix_def, ((isXLinearType_iff A).1 hA).2]⟩
      have hν : admissibleNu ih A' i =
          fun a ↦ α (w'⁻¹ (strand i)) a - α (w'⁻¹ (strandSucc i)) a := by
        funext a; have hd := dividedDiff_rhoVec (m := m) i; simp only [dividedDiff_def] at hd
        simp only [admissibleNu_def, A', α, Matrix.sub_apply, Matrix.add_apply,
          permMatrixAct_apply, liftPerm_inv, liftPerm_castAdd, liftPerm_natAdd, rhoMatrix_def,
          linPairMatrix_apply, embedX_castAdd, embedX_natAdd, embedY_castAdd, embedY_natAdd,
          mul_zero, add_zero]
        linear_combination ((Pi.single ih (1 : ℤ) : Fin p → ℤ) a) * hd
      have hstep := ellDemazureTotal_isPureOfType τ ih hA' i ih_ω; rw [hν] at hstep
      dsimp only; rw [ellDemazureWordTotal_cons]; convert hstep using 1
      rw [show A' - rhoMatrix m p ih = permMatrixAct w' (A - rhoMatrix m p ih) by
            simp only [A']; abel,
        ← permMatrixAct_mul, CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple]

/-- **Purity of $\mathcal{E}(\mathcal{P})$ (Section 10(i) `main.tex:572` and Corollary 14.1
`main.tex:1178–1181`)**: for every word `ω` representing `w`, the unnormalized total-space elliptic
class applied to `ellMinClassTotal τ m r hrm` is pure of type
$w(\mathrm{type}(\mathcal{E}(\pi^{\min}_{m,r})) - \rho_m h) + \rho_m h$. -/
theorem ellDemazureWordTotal_ellMinClassTotal_isPureOfType (τ : UpperHalfPlane) (m r : ℕ)
    (hrm : 2 * r ≤ m) (ω : List (Fin (m - 1))) :
    let α : Fin m → Fin (r + 2) → ℤ :=
      fun j a ↦ ellMinType m r hrm (Fin.castAdd (r + 2) j) (Fin.natAdd m a) -
        rhoVec m j * (Pi.single (idxH r) (1 : ℤ) : Fin (r + 2) → ℤ) a
    let w := (TauCeti.permCoxeterSystem m).wordProd ω
    IsPureOfType τ
      (permMatrixAct w (ellMinType m r hrm - rhoMatrix m (r + 2) (idxH r)) +
        rhoMatrix m (r + 2) (idxH r))
      (ellDemazureWordTotal τ m (r + 2) (idxH r) α ω (ellMinClassTotal τ m r hrm)) :=
  ellDemazureWordTotal_isPureOfType τ (idxH r)
    ((isXLinearType_iff _).2 (ellMinType_isSymm_and_xx_zero m r hrm))
    (ellMinClassTotal_isPureOfType τ m r hrm) ω

end PermClasses

/-! ### 3. Section 16: The Basic Example `m = 4, r = 2` -/

section BasicExample42

/-- Minimal-orbit matrix in $X^{\min}_{4,2}$ (Section 16). -/
def minMat42 {R : Type*} [Zero R] (a b c : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, a, b; 0, 0, 0, c; 0, 0, 0, 0; 0, 0, 0, 0]

theorem minMat42_def {R : Type*} [Zero R] (a b c : R) :
    minMat42 a b c = !![0, 0, a, b; 0, 0, 0, c; 0, 0, 0, 0; 0, 0, 0, 0] := by rfl

/-- First chart conjugation matrix in $P_1 \subset \mathrm{GL}_4$ (Section 16). -/
def chart1Mat {R : Type*} [Ring R] (z : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0; z, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem chart1Mat_def {R : Type*} [Ring R] (z : R) :
    chart1Mat z = !![1, 0, 0, 0; z, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by rfl

/-- Second chart conjugation matrix in $P_1 \subset \mathrm{GL}_4$ (Section 16). -/
def chart2Mat {R : Type*} [Ring R] (z : R) : Matrix (Fin 4) (Fin 4) R :=
  !![z, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem chart2Mat_def {R : Type*} [Ring R] (z : R) :
    chart2Mat z = !![z, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by rfl

/-- Inverse of `chart2Mat z`. -/
def chart2MatInv {R : Type*} [Ring R] (z : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 0, 0; 1, -z, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem chart2MatInv_def {R : Type*} [Ring R] (z : R) :
    chart2MatInv z = !![0, 1, 0, 0; 1, -z, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by rfl

/-- Third chart conjugation matrix in $P_3 \subset \mathrm{GL}_4$ (Section 16). -/
def chart3Mat {R : Type*} [Ring R] (z : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, z, 1]

theorem chart3Mat_def {R : Type*} [Ring R] (z : R) :
    chart3Mat z = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, z, 1] := by rfl

/-- `chart2MatInv z` is the two-sided inverse of `chart2Mat z`. -/
theorem chart2Mat_mul_inv {R : Type*} [Ring R] (z : R) :
    chart2Mat z * chart2MatInv z = 1 ∧ chart2MatInv z * chart2Mat z = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [chart2Mat_def, chart2MatInv_def, Matrix.mul_apply, Fin.sum_univ_four])

/-- Chart 1 conjugation identity in $Z_1 = P_1 \times_{B_4} X$ (Section 16). -/
theorem chart1_conj_minMat42 {R : Type*} [CommRing R] (a b c z : R) :
    chart1Mat z * minMat42 a b c * chart1Mat (-z) =
      !![0, 0, a, b; 0, 0, a * z, b * z + c; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [chart1Mat_def, minMat42_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Chart 2 conjugation identity in $Z_1 = P_1 \times_{B_4} X$ (Section 16). -/
theorem chart2_conj_minMat42 {R : Type*} [CommRing R] (a b c z : R) :
    chart2Mat z * minMat42 a b c * chart2MatInv z =
      !![0, 0, a * z, c + b * z; 0, 0, a, b; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [chart2Mat_def, chart2MatInv_def, minMat42_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

/-- Chart 3 conjugation identity in $Z_3 = P_3 \times_{B_4} X$ (Section 16). -/
theorem chart3_conj_minMat42 {R : Type*} [CommRing R] (a b c z : R) :
    chart3Mat z * minMat42 a b c * chart3Mat (-z) =
      !![0, 0, a - b * z, b; 0, 0, -c * z, c; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [chart3Mat_def, minMat42_def, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- Chart 1 Jacobian determinant and $sv - tu = ac$ identity (Section 16). -/
theorem chart1_jacobian_det {R : Type*} [CommRing R] (a b c z : R) :
    Matrix.det !![(1 : R), 0, 0, 0; 0, 1, 0, 0; z, 0, a, 0; 0, z, b, 1] = a ∧
      a * (b * z + c) - b * (a * z) = a * c := by
  refine ⟨?_, by ring⟩
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix, Fin.succAbove]

/-- Chart 3 Jacobian determinant and $sv - tu = ac$ identity (Section 16). -/
theorem chart3_jacobian_det {R : Type*} [CommRing R] (a b c z : R) :
    Matrix.det !![(1 : R), -z, -b, 0; 0, 1, 0, 0; 0, 0, -c, -z; 0, 0, 0, 1] = -c ∧
      (a - b * z) * c - b * (-c * z) = a * c := by
  refine ⟨?_, by ring⟩
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix, Fin.succAbove]

variable {K : Type*} [Field K] {θ : K → K} [hθ : IsOddRiemannTheta θ]

/-- **Corollary (Section 16, unnormalized `m = 4, r = 2` flip relation)**:
$\mathcal{C}_1^{\mu_1 - \mu_2}(\mathcal{E}(\pi^{\min}_{4,2})) =
s_1^\mu \mathcal{C}_3^{\mu_2 - \mu_1}(\mathcal{E}(\pi^{\min}_{4,2}))$ written with swapped
parameters $\mu \circ s_1$ on the right. -/
theorem flip_42 {h u : K} {μ : Fin 2 → K} {x : Fin 4 → K}
    (h01 : θ (x 0 - x 1) ≠ 0) (h23 : θ (x 2 - x 3) ≠ 0)
    (h02 : θ (u + x 0 - x 2) ≠ 0) (h03 : θ (u + x 0 - x 3) ≠ 0)
    (h12 : θ (u + x 1 - x 2) ≠ 0) (h13 : θ (u + x 1 - x 3) ≠ 0)
    (hh : θ h ≠ 0) (hμ0 : θ (μ 0) ≠ 0) (hμ1 : θ (μ 1) ≠ 0) (hμ01 : θ (μ 0 - μ 1) ≠ 0) :
    ellDemazure θ h ⟨0, by omega⟩ (μ 0 - μ 1) (ellMinClass θ 4 2 (by omega) h u μ) x =
      ellDemazure θ h ⟨2, by omega⟩ (μ 0 - μ 1)
        (ellMinClass θ 4 2 (by omega) h u (μ ∘ Equiv.swap 0 1)) x := by
  have hf := ellDelta_flip_four_term (θ := θ) (x1 := u + x 0) (x2 := u + x 1)
    (x3 := x 2) (x4 := x 3) (h := h) (m1 := μ 0) (m2 := μ 1)
    (by rwa [show u + x 0 - (u + x 1) = x 0 - x 1 by ring]) h02 h03 h12 h13 h23 hh hμ0 hμ1 hμ01
  have hs0 : strand (n := 4) ⟨0, by omega⟩ = (0 : Fin 4) := Fin.ext (val_strand _)
  have hs0' : strandSucc (n := 4) ⟨0, by omega⟩ = (1 : Fin 4) := Fin.ext (val_strandSucc _)
  have hs2 : strand (n := 4) ⟨2, by omega⟩ = (2 : Fin 4) := Fin.ext (val_strand _)
  have hs2' : strandSucc (n := 4) ⟨2, by omega⟩ = (3 : Fin 4) := Fin.ext (val_strandSucc _)
  have ht0 : transposition (n := 4) ⟨0, by omega⟩ = Equiv.swap (0 : Fin 4) 1 := by
    rw [transposition_eq_swap, hs0, hs0']
  have ht2 : transposition (n := 4) ⟨2, by omega⟩ = Equiv.swap (2 : Fin 4) 3 := by
    rw [transposition_eq_swap, hs2, hs2']
  simp only [ellDemazure_def, ellMinClass_42, Function.comp_apply, hs0, hs0', hs2, hs2', ht0, ht2,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide, show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide,
    show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide, show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide]
  rw [show u + x 1 - (u + x 0) = x 1 - x 0 by ring,
    show u + x 0 - (u + x 1) = x 0 - x 1 by ring] at hf
  linear_combination hf

/-- Normalized `m = 4, r = 2` flip relation for $\overline{\mathcal{C}}_i^\nu$ (Section 16). -/
theorem flip_42_bar {h u : K} {μ : Fin 2 → K} {x : Fin 4 → K}
    (h01 : θ (x 0 - x 1) ≠ 0) (h23 : θ (x 2 - x 3) ≠ 0)
    (h02 : θ (u + x 0 - x 2) ≠ 0) (h03 : θ (u + x 0 - x 3) ≠ 0)
    (h12 : θ (u + x 1 - x 2) ≠ 0) (h13 : θ (u + x 1 - x 3) ≠ 0)
    (hh : θ h ≠ 0) (hμ0 : θ (μ 0) ≠ 0) (hμ1 : θ (μ 1) ≠ 0) (hμ01 : θ (μ 0 - μ 1) ≠ 0) :
    ellDemazureBar θ h ⟨0, by omega⟩ (μ 0 - μ 1) (ellMinClass θ 4 2 (by omega) h u μ) x =
      ellDemazureBar θ h ⟨2, by omega⟩ (μ 0 - μ 1)
        (ellMinClass θ 4 2 (by omega) h u (μ ∘ Equiv.swap 0 1)) x := by
  rw [ellDemazureBar_def, ellDemazureBar_def,
    flip_42 h01 h23 h02 h03 h12 h13 hh hμ0 hμ1 hμ01]

end BasicExample42

/-- Counterexample to the sign-flipped introductory flip display (Section 10): at
`θ = normTheta UpperHalfPlane.I`, `x = ![0, 1/20, 3/10, 1/2]`, `u = 0`, `h = 1/7`,
`μ = ![1/5, 2/5]` (pole-free), the displayed equation fails. -/
theorem paper_flip_eq_false :
    let θ := normTheta UpperHalfPlane.I
    let x : Fin 4 → ℂ := ![(0 : ℂ), 1 / 20, 3 / 10, 1 / 2]
    let u : ℂ := 0
    let h : ℂ := 1 / 7
    let μ : Fin 2 → ℂ := ![(1 / 5 : ℂ), 2 / 5]
    ellDemazure θ h ⟨0, by omega⟩ (μ 1 - μ 0)
        (ellMinClass θ 4 2 (by omega) h u (μ ∘ Equiv.swap 0 1)) x ≠
      ellDemazure θ h ⟨2, by omega⟩ (μ 0 - μ 1) (ellMinClass θ 4 2 (by omega) h u μ) x := by
  intro θ x u h μ heq
  have : IsOddRiemannTheta θ := isOddRiemannTheta_normTheta UpperHalfPlane.I
  have hflip : ellDemazure θ h ⟨0, by omega⟩ (μ 1 - μ 0)
      (ellMinClass θ 4 2 (by omega) h u (μ ∘ Equiv.swap 0 1)) x =
      ellDemazure θ h ⟨2, by omega⟩ (μ 1 - μ 0) (ellMinClass θ 4 2 (by omega) h u μ) x := by
    have h0 := flip_42 (θ := θ) (h := h) (u := u) (μ := μ ∘ Equiv.swap 0 1) (x := x)
      (normTheta_real_ne_zero _ (by simp [x]) (by norm_num [x]) (by norm_num [x]))
      (normTheta_real_ne_zero _ (by simp [x]) (by norm_num [x]) (by norm_num [x]))
      (normTheta_real_ne_zero _ (by simp [x, u]) (by norm_num [x, u]) (by norm_num [x, u]))
      (normTheta_real_ne_zero _ (by simp [x, u]) (by norm_num [x, u]) (by norm_num [x, u]))
      (normTheta_real_ne_zero _ (by simp [x, u]) (by norm_num [x, u]) (by norm_num [x, u]))
      (normTheta_real_ne_zero _ (by simp [x, u]) (by norm_num [x, u]) (by norm_num [x, u]))
      (normTheta_real_ne_zero _ (by simp [h]) (by norm_num [h]) (by norm_num [h]))
      (normTheta_real_ne_zero _ (by simp [μ]) (by norm_num [μ]) (by norm_num [μ]))
      (normTheta_real_ne_zero _ (by simp [μ]) (by norm_num [μ]) (by norm_num [μ]))
      (normTheta_real_ne_zero _ (by simp [μ]) (by norm_num [μ]) (by norm_num [μ]))
    have hcomp : (μ ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap 0 1 = μ := by funext k; simp
    simpa [hcomp] using h0
  rw [hflip] at heq
  have hs2 : strand (n := 4) ⟨2, by omega⟩ = (2 : Fin 4) := Fin.ext (val_strand _)
  have hs2' : strandSucc (n := 4) ⟨2, by omega⟩ = (3 : Fin 4) := Fin.ext (val_strandSucc _)
  simp only [ellDemazure_def, hs2, hs2'] at heq
  have hsub : ellDelta θ (x 3 - x 2) (μ 1 - μ 0) * ellMinClass θ 4 2 (by omega) h u μ x =
      ellDelta θ (x 3 - x 2) (μ 0 - μ 1) * ellMinClass θ 4 2 (by omega) h u μ x := by
    linear_combination heq
  have hzero : ellDelta θ (x 3 - x 2) (μ 0 - μ 1) = 0 := by
    rw [show x 3 - x 2 = (1 / 5 : ℂ) by simp [x]; norm_num,
      show μ 0 - μ 1 = -(1 / 5 : ℂ) by simp [μ]; norm_num, ellDelta_self_neg]
  rw [hzero, zero_mul] at hsub
  have hd : ∀ a b : ℂ, θ (a + b) ≠ 0 → θ a ≠ 0 → θ b ≠ 0 → ellDelta θ a b ≠ 0 :=
    fun a b h1 h2 h3 ↦ by rw [ellDelta_def]; exact div_ne_zero h1 (mul_ne_zero h2 h3)
  have hne : ellDelta θ (x 3 - x 2) (μ 1 - μ 0) * ellMinClass θ 4 2 (by omega) h u μ x ≠ 0 := by
    rw [ellMinClass_42]
    refine mul_ne_zero (hd _ _ ?_ ?_ ?_)
      (mul_ne_zero (mul_ne_zero (hd _ _ ?_ ?_ ?_) (hd _ _ ?_ ?_ ?_)) (hd _ _ ?_ ?_ ?_)) <;>
      exact normTheta_real_ne_zero _ (by simp [x, u, h, μ]) (by norm_num [x, u, h, μ])
        (by norm_num [x, u, h, μ])
  exact hne hsub


end Papers.arxiv_2404_08911
