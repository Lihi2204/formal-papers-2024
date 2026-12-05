module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chenghong Zhu, Keming He,
   Yingjian Liu, Xin Wang, "Hypothesis testing of symmetry in quantum dynamics",
   arXiv:2411.14292 (v1), https://arxiv.org/abs/2411.14292. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.RepresentationTheory.Continuous.Schur
import TauCeti.RepresentationTheory.SU2.Basic
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Symmetric-Power `SU(2)` Representations and Explicit Clebsch–Gordan Decomposition

Constructs the `(n + 1)`-dimensional irreducible unitary symmetric-power representations `symRep n`
of `SU(2)` via the Dicke isometry into `(ℂ²)^⊗n`, together with the inductive Clebsch–Gordan
decomposition of `M^⊗m` on `(ℂ²)^⊗m` with `U(2)` determinant twists, the multiplicity-summed block
entries `blockAt`, and the combinatorial dimension sums used for the Z- and T-symmetry lower bounds
in `arXiv:2411.14292v1` (`PRA_v2.tex`, Sections III–IV and
Appendix).

## Main declarations

* `zLowerConst`, `zLowerConst_def`, `zLowerConst_pos`, `zLowerConst_inv_eq_sum`,
  `tLowerConst`, `tLowerConst_def`, `tLowerConst_pos`, `sum_spin_dim_parity`,
  `weighted_sum_bound`, `exp_weight_injective`.
* `symOp`, `symOp_mul`, `symOp_diagonal_basis`, `pauliX`, `pauliX_def`, `symOp_pauliX_basis`,
  `symRep`, `symRep_apply`, `continuous_symRep`, `symRep_isUnitary`, `symRep_isIrreducible`.
* `weightSpins`, `weightSpins_def`, `mem_weightSpins_iff`, `weightSpins_eq_univ_of_two_mul_eq`,
  `half_sum_spin_dim_le_tLowerConst_inv`, `blockAt`, `sum_spin_weight_swap`,
  `star_trace_conjTranspose_mul_piKronecker_eq`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2411_14292

open Finset Real
open scoped InnerProductSpace Matrix

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ
private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n → Fin 2)
private abbrev SymV (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))
private abbrev eB (n : ℕ) := EuclideanSpace.basisFun (Fin (n + 1)) ℂ

/-! ### 1. Lower-bound constants and combinatorial dimension sums -/

section Constants

/-- Optimal lower-bound constant for qubit Z-symmetry testing with `m` queries:
`4 / (m + 2)²` when `m` is even, and `4 / ((m + 1)(m + 3))` when `m` is odd. -/
def zLowerConst (m : ℕ) : ℝ :=
  if Even m then (4 : ℝ) / ((m : ℝ) + 2) ^ 2 else (4 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 3))

/-- Definitional unfolding of `zLowerConst`. -/
theorem zLowerConst_def (m : ℕ) :
    zLowerConst m = if Even m then (4 : ℝ) / ((m : ℝ) + 2) ^ 2
      else (4 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 3)) := by rfl

/-- `zLowerConst m` is strictly positive for all `m : ℕ`. -/
theorem zLowerConst_pos (m : ℕ) : 0 < zLowerConst m := by
  rw [zLowerConst_def]; split_ifs <;> positivity

/-- Optimal lower-bound constant for qubit T-symmetry testing with `m` queries:
`2 / ((⌊m / 2⌋ + 1)(⌊m / 2⌋ + 2))`. -/
def tLowerConst (m : ℕ) : ℝ :=
  (2 : ℝ) / ((((m / 2 : ℕ) : ℝ) + 1) * (((m / 2 : ℕ) : ℝ) + 2))

/-- Definitional unfolding of `tLowerConst`. -/
theorem tLowerConst_def (m : ℕ) :
    tLowerConst m = (2 : ℝ) / ((((m / 2 : ℕ) : ℝ) + 1) * (((m / 2 : ℕ) : ℝ) + 2)) := by rfl

/-- `tLowerConst m` is strictly positive for all `m : ℕ`. -/
theorem tLowerConst_pos (m : ℕ) : 0 < tLowerConst m := by rw [tLowerConst_def]; positivity

private theorem sum_spin_dim_aux (K : ℕ) (a : ℝ) :
    ∑ r : Fin (K + 1), (2 * (K : ℝ) - 2 * (r.1 : ℝ) + a) = ((K : ℝ) + 1) * ((K : ℝ) + a) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    simp_rw [show ∀ r : Fin (K + 1),
      2 * ((K : ℝ) + 1) - 2 * ((r.1 : ℝ) + 1) + a = 2 * (K : ℝ) - 2 * (r.1 : ℝ) + a from
      fun _ ↦ by ring]
    rw [ih]; ring

/-- The inverse of `zLowerConst m` equals the sum of irreducible dimensions `m - 2r + 1` over
`r = 0, …, ⌊m / 2⌋`. -/
theorem zLowerConst_inv_eq_sum (m : ℕ) :
    (zLowerConst m)⁻¹ = ∑ r : Fin (m / 2 + 1), ((m - 2 * r.1 + 1 : ℕ) : ℝ) := by
  rw [zLowerConst_def]
  rcases Nat.even_or_odd m with ⟨K, rfl⟩ | ⟨K, rfl⟩
  · simp only [show Even (K + K) from ⟨K, rfl⟩, ↓reduceIte]
    have hsum : ∑ r : Fin ((K + K) / 2 + 1), (((K + K) - 2 * r.1 + 1 : ℕ) : ℝ) =
        ∑ r : Fin (K + 1), (2 * (K : ℝ) - 2 * (r.1 : ℝ) + 1) := by
      rw [show (K + K) / 2 = K by omega]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * r.1 ≤ K + K)]; push_cast; ring
    rw [hsum, sum_spin_dim_aux]; push_cast; field_simp; ring
  · simp only [show ¬ Even (2 * K + 1) by rintro ⟨j, hj⟩; omega, ↓reduceIte]
    have hsum : ∑ r : Fin ((2 * K + 1) / 2 + 1), (((2 * K + 1) - 2 * r.1 + 1 : ℕ) : ℝ) =
        ∑ r : Fin (K + 1), (2 * (K : ℝ) - 2 * (r.1 : ℝ) + 2) := by
      rw [show (2 * K + 1) / 2 = K by omega]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * r.1 ≤ 2 * K + 1)]; push_cast; ring
    rw [hsum, sum_spin_dim_aux]; push_cast; field_simp; ring

/-- Sums of the irreducible dimensions `2K - 2r + 1` separated by parity of `r` for `0 ≤ r ≤ K`. -/
theorem sum_spin_dim_parity (K : ℕ) :
    (∑ r ∈ univ.filter (fun r : Fin (K + 1) ↦ Even r.1), ((2 * K - 2 * r.1 + 1 : ℕ) : ℝ) =
      ((K : ℝ) + 1) * ((K : ℝ) + 2) / 2) ∧
    (∑ r ∈ univ.filter (fun r : Fin (K + 1) ↦ ¬ Even r.1), ((2 * K - 2 * r.1 + 1 : ℕ) : ℝ) =
      (K : ℝ) * ((K : ℝ) + 1) / 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hfilt (P : ℕ → Prop) [DecidablePred P] :
        ∑ r ∈ univ.filter (fun r : Fin (K + 2) ↦ P r.1), ((2 * (K + 1) - 2 * r.1 + 1 : ℕ) : ℝ) =
          (if P 0 then ((2 * (K + 1) + 1 : ℕ) : ℝ) else 0) +
          ∑ r ∈ univ.filter (fun r : Fin (K + 1) ↦ P (r.1 + 1)),
            ((2 * K - 2 * r.1 + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp only [Fin.val_zero, mul_zero, Nat.sub_zero, Fin.val_succ]; congr 1
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [show 2 * (K + 1) - 2 * (r.1 + 1) = 2 * K - 2 * r.1 by omega]
    constructor
    · rw [hfilt Even]; simp only [Even.zero, ↓reduceIte]
      simp_rw [show (fun r : Fin (K + 1) ↦ Even (r.1 + 1)) = fun r ↦ ¬ Even r.1 from
        funext fun _ ↦ propext Nat.even_add_one]; rw [ih.2]; push_cast; ring
    · rw [hfilt (fun n ↦ ¬ Even n)]
      simp only [Even.zero, not_true_eq_false, ↓reduceIte, zero_add]
      simp_rw [show (fun r : Fin (K + 1) ↦ ¬ Even (r.1 + 1)) = fun r ↦ Even r.1 from
        funext fun _ ↦ propext (by rw [Nat.even_add_one, not_not])]; rw [ih.1]; push_cast; ring

/-- Weighted Cauchy–Schwarz inequality for finite complex sums with positive real weights whose
sum is bounded above by `B`. -/
theorem weighted_sum_bound {ι : Type*} (s : Finset ι) (a : ι → ℝ) (c : ι → ℂ) (B : ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hB : ∑ i ∈ s, a i ≤ B) :
    ‖∑ i ∈ s, c i‖ ^ 2 ≤ B * ∑ i ∈ s, (a i)⁻¹ * ‖c i‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s c) 2
  have hsplit : ∑ i ∈ s, ‖c i‖ = ∑ i ∈ s, √(a i) * (‖c i‖ / √(a i)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have : √(a i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha i hi)); field_simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ √(a i)) (fun i ↦ ‖c i‖ / √(a i))
  have hl : ∑ i ∈ s, √(a i) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (le_of_lt (ha i hi))
  have hr : ∑ i ∈ s, (‖c i‖ / √(a i)) ^ 2 = ∑ i ∈ s, (a i)⁻¹ * ‖c i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [div_pow, Real.sq_sqrt (le_of_lt (ha i hi)), div_eq_inv_mul]
  rw [hl, hr] at hcs
  exact (hsq.trans (hsplit ▸ hcs)).trans (mul_le_mul_of_nonneg_right hB
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (inv_nonneg.mpr (le_of_lt (ha i hi))) (sq_nonneg _)))

/-- The torus characters `k ↦ exp(i (n - 2k) π / (2(n + 1)))` are pairwise distinct on
`Fin (n + 1)`. -/
theorem exp_weight_injective (n : ℕ) :
    Function.Injective (fun k : Fin (n + 1) ↦
      Complex.exp ((((n : ℝ) - 2 * (k.1 : ℝ)) * (Real.pi / (2 * ((n : ℝ) + 1))) : ℝ) *
        Complex.I)) := by
  intro j k hjk
  have him := congrArg Complex.im hjk; simp only [Complex.exp_ofReal_mul_I_im] at him
  let θ : ℝ := Real.pi / (2 * ((n : ℝ) + 1)); have hθ : 0 < θ := by positivity
  have hmem (l : Fin (n + 1)) :
      ((n : ℝ) - 2 * (l.1 : ℝ)) * θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hl : (l.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp l.2
    have h0 : (0 : ℝ) ≤ (l.1 : ℝ) := Nat.cast_nonneg _
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨?_, ?_⟩
    · calc -(Real.pi / 2) = -((n : ℝ) + 1) * θ := by dsimp [θ]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hθ)
    · calc _ ≤ ((n : ℝ) + 1) * θ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hθ)
        _ = Real.pi / 2 := by dsimp [θ]; field_simp
  have := mul_right_cancel₀ (ne_of_gt hθ) (Real.strictMonoOn_sin.injOn (hmem j) (hmem k) him)
  exact Fin.ext (by exact_mod_cast (by linarith : (j.1 : ℝ) = (k.1 : ℝ)))

end Constants

/-! ### 2. Dicke isometry and irreducible `SU(2)` symmetric-power representations -/

section SymmetricRep

private theorem fin2_0 {a : Fin 2} (h : a ≠ 1) : a = 0 := by fin_cases a <;> simp_all
private theorem fin2_1 {a : Fin 2} (h : a ≠ 0) : a = 1 := by fin_cases a <;> simp_all

private theorem euclidean_inner_eq_sum {α : Type*} [Fintype α] (u v : EuclideanSpace ℂ α) :
    ⟪u, v⟫_ℂ = ∑ x : α, star (u.ofLp x) * v.ofLp x := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply, mul_comm]; rfl

private def hammingWeight {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (univ.filter fun i : Fin n ↦ x i = 1).card

private theorem hammingWeight_le {n : ℕ} (x : Fin n → Fin 2) : hammingWeight x ≤ n :=
  (card_filter_le _ _).trans (by simp)

private theorem card_filter_eq_zero_of_hammingWeight {n : ℕ} (x : Fin n → Fin 2) :
    (univ.filter fun i : Fin n ↦ x i = 0).card = n - hammingWeight x := by
  have hs : hammingWeight x + (univ.filter fun i : Fin n ↦ x i = 0).card = n := by
    rw [hammingWeight, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    calc _ = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ ↦ by
            by_cases h : x i = 1 <;> simp [h, fin2_0]
      _ = n := by simp
  omega

private theorem hammingWeight_comp_perm {n : ℕ} (x : Fin n → Fin 2) (σ : Equiv.Perm (Fin n)) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  simp only [hammingWeight, Finset.card_filter]
  exact Equiv.sum_comp σ fun i ↦ if x i = 1 then 1 else 0

private theorem hammingWeight_eq_zero_iff {n : ℕ} (x : Fin n → Fin 2) :
    hammingWeight x = 0 ↔ x = fun _ ↦ 0 := by
  rw [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ funext fun i ↦ fin2_0 (h (mem_univ i)), fun h i _ ↦ by simp [h]⟩

private theorem prod_fin2_eq_pow {n : ℕ} (f : Fin 2 → ℂ) (x : Fin n → Fin 2) :
    ∏ i : Fin n, f (x i) = f 0 ^ (n - hammingWeight x) * f 1 ^ hammingWeight x := by
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin n ↦ x i = 1)]
  have hp1 : ∏ i ∈ univ.filter (fun i : Fin n ↦ x i = 1), f (x i) = f 1 ^ hammingWeight x := by
    rw [Finset.prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2], Finset.prod_const]; rfl
  have hp0 : ∏ i ∈ univ.filter (fun i : Fin n ↦ ¬ x i = 1), f (x i) =
      f 0 ^ (n - hammingWeight x) := by
    rw [show (univ.filter fun i : Fin n ↦ ¬ x i = 1) = univ.filter fun i : Fin n ↦ x i = 0 by
          ext i; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fin2_0, fun h0 h1 ↦ by simp [h0] at h1⟩,
      Finset.prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2],
      Finset.prod_const, card_filter_eq_zero_of_hammingWeight]
  rw [hp1, hp0, mul_comm]

private theorem card_hammingWeight_eq {n k : ℕ} :
    (univ.filter fun x : Fin n → Fin 2 ↦ hammingWeight x = k).card = n.choose k := by
  rw [← show ((univ : Finset (Fin n)).powersetCard k).card = n.choose k by
    simp [Finset.card_powersetCard]]
  refine Finset.card_bij (fun x _ ↦ univ.filter fun i : Fin n ↦ x i = 1)
    (fun x hx ↦ by
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at hx ⊢; exact hx)
    (fun x₁ _ x₂ _ h ↦ funext fun i ↦ by
      have hi := Finset.ext_iff.mp h i; simp only [mem_filter, mem_univ, true_and] at hi
      by_cases h1 : x₁ i = 1
      · rw [h1, hi.mp h1]
      · rw [fin2_0 h1, fin2_0 (fun h2 ↦ h1 (hi.mpr h2))])
    (fun s hs ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, by
      simp only [mem_powersetCard, subset_univ, true_and] at hs
      rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      rw [hammingWeight, show (univ.filter fun i : Fin n ↦ (if i ∈ s then (1 : Fin 2) else 0) = 1)
        = s by ext i; simp, hs], by ext i; simp⟩)

private theorem exists_perm_of_hammingWeight_eq {n : ℕ} {x y : Fin n → Fin 2}
    (h : hammingWeight x = hammingWeight y) : ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  have hc1 : Fintype.card {i : Fin n // y i = 1} = Fintype.card {i : Fin n // x i = 1} := by
    simp only [Fintype.card_subtype]; exact h.symm
  have hc0 : Fintype.card {i : Fin n // ¬ y i = 1} = Fintype.card {i : Fin n // ¬ x i = 1} := by
    have := Fintype.card_subtype_compl (fun i : Fin n ↦ y i = 1)
    have := Fintype.card_subtype_compl (fun i : Fin n ↦ x i = 1); omega
  let e1 := Fintype.equivOfCardEq hc1; let e0 := Fintype.equivOfCardEq hc0
  refine ⟨(Equiv.sumCompl (fun i : Fin n ↦ y i = 1)).symm.trans
    ((Equiv.sumCongr e1 e0).trans (Equiv.sumCompl (fun i : Fin n ↦ x i = 1))), funext fun i ↦ ?_⟩
  simp only [Function.comp_apply, Equiv.trans_apply]
  by_cases hy : y i = 1
  · rw [(Equiv.sumCompl _).symm_apply_eq.mpr (by simp : i = (Equiv.sumCompl _) (Sum.inl ⟨i, hy⟩)),
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e1 ⟨i, hy⟩).2.trans hy.symm
  · rw [(Equiv.sumCompl _).symm_apply_eq.mpr (by simp : i = (Equiv.sumCompl _) (Sum.inr ⟨i, hy⟩)),
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr,
      fin2_0 (e0 ⟨i, hy⟩).2, fin2_0 hy]

private def dickeIso (n : ℕ) : SymV n →ₗᵢ[ℂ] Vec n where
  toFun v := WithLp.toLp 2 fun x ↦
    v.ofLp ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ *
      ((Real.sqrt (n.choose (hammingWeight x)) : ℝ) : ℂ)⁻¹
  map_add' _ _ := by ext x; simp [add_mul]
  map_smul' _ _ := by ext x; simp [mul_assoc]
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun x : Fin n → Fin 2 ↦ (⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ :
          Fin (n + 1))) (t := univ) (fun _ _ ↦ mem_univ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (univ.filter fun x : Fin n → Fin 2 ↦
        (⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ : Fin (n + 1)) = k) =
        univ.filter fun x : Fin n → Fin 2 ↦ hammingWeight x = k.1 by ext x; simp [Fin.ext_iff]]
    have hc : (0 : ℝ) < (n.choose k.1 : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp k.2)
    calc _ = ∑ _x ∈ univ.filter (fun x : Fin n → Fin 2 ↦ hammingWeight x = k.1),
            ‖v.ofLp k‖ ^ 2 * (n.choose k.1 : ℝ)⁻¹ := Finset.sum_congr rfl fun x hx ↦ by
          have hxk : hammingWeight x = k.1 := (mem_filter.mp hx).2
          have hfin : (⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ : Fin (n + 1)) =
              k := Fin.ext hxk
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
          rw [hfin, hxk, norm_mul, mul_pow, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hc)]
      _ = ‖v.ofLp k‖ ^ 2 := by
          rw [Finset.sum_const, card_hammingWeight_eq, nsmul_eq_mul, mul_left_comm,
            mul_inv_cancel₀ (ne_of_gt hc), mul_one]

private theorem dickeIso_eq_of_hammingWeight {n : ℕ} (v : SymV n) {x y : Fin n → Fin 2}
    (h : hammingWeight x = hammingWeight y) : (dickeIso n v).ofLp x = (dickeIso n v).ofLp y := by
  simp only [dickeIso, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  have hfin : (⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ : Fin (n + 1)) =
      ⟨hammingWeight y, Nat.lt_succ_of_le (hammingWeight_le y)⟩ := Fin.ext h
  rw [hfin, h]

private def dickeProj (n : ℕ) : Vec n →L[ℂ] SymV n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun k ↦ ((Real.sqrt (n.choose k.1) : ℝ) : ℂ)⁻¹ *
        ∑ x ∈ univ.filter (fun x : Fin n → Fin 2 ↦ hammingWeight x = k.1), w.ofLp x
      map_add' := fun _ _ ↦ by ext k; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun _ _ ↦ by ext k; simp [← Finset.mul_sum]; ring }

private theorem dickeIso_dickeProj {n : ℕ} {w : Vec n}
    (hw : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2), w.ofLp (x ∘ σ) = w.ofLp x) :
    dickeIso n (dickeProj n w) = w := by
  ext x; simp only [dickeIso, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dickeProj,
    LinearMap.coe_toContinuousLinearMap', WithLp.ofLp_toLp]
  have hsum : ∑ y ∈ univ.filter (fun y : Fin n → Fin 2 ↦ hammingWeight y = hammingWeight x),
      w.ofLp y = ((n.choose (hammingWeight x) : ℕ) : ℂ) * w.ofLp x := by
    calc _ = ∑ _y ∈ univ.filter (fun y : Fin n → Fin 2 ↦ hammingWeight y = hammingWeight x),
          w.ofLp x := Finset.sum_congr rfl fun y hy ↦ by
            obtain ⟨σ, rfl⟩ := exists_perm_of_hammingWeight_eq (mem_filter.mp hy).2.symm
            exact hw σ x
      _ = _ := by rw [Finset.sum_const, card_hammingWeight_eq, nsmul_eq_mul]
  have hsq : ((Real.sqrt (n.choose (hammingWeight x)) : ℝ) : ℂ) *
      ((Real.sqrt (n.choose (hammingWeight x)) : ℝ) : ℂ) =
      ((n.choose (hammingWeight x) : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hne : ((Real.sqrt (n.choose (hammingWeight x)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by
      exact_mod_cast Nat.choose_pos (hammingWeight_le x)))
  rw [hsum, ← hsq]; field_simp [hne]

private def tensorPowOp (n : ℕ) (M : Mat2) : Vec n →L[ℂ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Matrix.piKronecker (fun _ : Fin n ↦ M) *ᵥ v.ofLp)
      map_add' := fun _ _ ↦ by ext x; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext x; simp [Matrix.mulVec_smul] }

private theorem tensorPowOp_apply {n : ℕ} (M : Mat2) (v : Vec n) (x : Fin n → Fin 2) :
    (tensorPowOp n M v).ofLp x = ∑ y : Fin n → Fin 2, (∏ i : Fin n, M (x i) (y i)) * v.ofLp y := by
  simp [tensorPowOp, Matrix.mulVec, dotProduct, Matrix.piKronecker_apply]

private theorem tensorPowOp_perm {n : ℕ} (M : Mat2) {v : Vec n}
    (hv : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2), v.ofLp (x ∘ σ) = v.ofLp x)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2) :
    (tensorPowOp n M v).ofLp (x ∘ σ) = (tensorPowOp n M v).ofLp x := by
  rw [tensorPowOp_apply, tensorPowOp_apply,
    ← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2)))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change (∏ i : Fin n, M ((x ∘ σ) i) ((y ∘ σ) i)) * v.ofLp (y ∘ σ) = _
  rw [hv σ y]; exact congrArg (· * v.ofLp y) (Equiv.prod_comp σ fun i ↦ M (x i) (y i))

private theorem inner_tensorPowOp_unitary (n : ℕ) (U : U2) (v w : Vec n) :
    ⟪tensorPowOp n U.1 v, tensorPowOp n U.1 w⟫_ℂ = ⟪v, w⟫_ℂ := by
  let P := Matrix.piKronecker (fun _ : Fin n ↦ U.1)
  have hmul : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU : Pᴴ * P = 1 := by
    rw [show Pᴴ * P = Matrix.piKronecker (fun _ : Fin n ↦ U.1ᴴ * U.1) by
        simp [P, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul],
      hmul, Matrix.piKronecker_one]
  rw [euclidean_inner_eq_sum, euclidean_inner_eq_sum]
  have hdot : (star (P *ᵥ v.ofLp)) ⬝ᵥ (P *ᵥ w.ofLp) = (star v.ofLp) ⬝ᵥ w.ofLp := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  simpa [tensorPowOp, P, dotProduct] using hdot

/-- Action of a `2 × 2` complex matrix `M` on the `(n + 1)`-dimensional symmetric-power space
`EuclideanSpace ℂ (Fin (n + 1))` induced by `M^⊗n` through the Dicke isometry. -/
def symOp (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
  (dickeProj n).comp ((tensorPowOp n M).comp (dickeIso n).toContinuousLinearMap)

private theorem dickeIso_symOp (n : ℕ) (M : Mat2) (v : SymV n) :
    dickeIso n (symOp n M v) = tensorPowOp n M (dickeIso n v) :=
  dickeIso_dickeProj (tensorPowOp_perm M fun σ x ↦
    dickeIso_eq_of_hammingWeight v (hammingWeight_comp_perm x σ))

private theorem symOp_one (n : ℕ) : symOp n (1 : Mat2) = ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun v ↦ (dickeIso n).injective ?_
  rw [dickeIso_symOp]; ext x; simp [tensorPowOp, Matrix.piKronecker_one]

/-- Multiplicativity of the symmetric-power action `symOp n` on `2 × 2` complex matrices. -/
theorem symOp_mul (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    symOp n (M * N) = (symOp n M).comp (symOp n N) := by
  refine ContinuousLinearMap.ext fun v ↦ (dickeIso n).injective ?_
  rw [dickeIso_symOp, ContinuousLinearMap.comp_apply, dickeIso_symOp, dickeIso_symOp]
  ext x; simp [tensorPowOp, ← Matrix.piKronecker_mul, Matrix.mulVec_mulVec]

private theorem continuous_symOp (n : ℕ) : Continuous (symOp n) := by
  have hpi : Continuous (fun M : Mat2 ↦ Matrix.piKronecker (fun _ : Fin n ↦ M)) :=
    continuous_matrix fun σ τ ↦ by
      simp only [Matrix.piKronecker_apply]
      exact continuous_finsetProd _ fun i _ ↦ continuous_id.matrix_elem (σ i) (τ i)
  let matToCLM : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ] (Vec n →L[ℂ] Vec n) :=
    { toFun := fun X ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 (X *ᵥ v.ofLp)
          map_add' := fun _ _ ↦ by ext x; simp [Matrix.mulVec_add]
          map_smul' := fun _ _ ↦ by ext x; simp [Matrix.mulVec_smul] }
      map_add' := fun _ _ ↦ by ext v x; simp [Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by ext v x; simp [Matrix.smul_mulVec] }
  exact continuous_const.clm_comp
    ((matToCLM.continuous_of_finiteDimensional.comp hpi).clm_comp continuous_const)

/-- Action of a diagonal `2 × 2` matrix on the standard Dicke basis of
`EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem symOp_diagonal_basis (n : ℕ) (f : Fin 2 → ℂ) (k : Fin (n + 1)) :
    symOp n (Matrix.diagonal f) (EuclideanSpace.basisFun (Fin (n + 1)) ℂ k) =
      (f 0 ^ (n - k.1) * f 1 ^ k.1) • EuclideanSpace.basisFun (Fin (n + 1)) ℂ k := by
  apply (dickeIso n).injective; rw [dickeIso_symOp, map_smul]; ext x
  rw [tensorPowOp_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_eq_single x]
  · simp only [dickeIso, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff, Matrix.diagonal_apply_eq]
    split_ifs with hx
    · rw [prod_fin2_eq_pow f x]; simp only [hx]
    · simp
  · intro y _ hyx; obtain ⟨i, hi⟩ := Function.ne_iff.mp hyx
    rw [Finset.prod_eq_zero (mem_univ i) (by rw [Matrix.diagonal_apply_ne _ hi.symm]), zero_mul]
  · intro hx; exact absurd (mem_univ x) hx

/-- The complex `2 × 2` Pauli-X matrix `[[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Definitional unfolding of `pauliX`. -/
theorem pauliX_def : pauliX = !![(0 : ℂ), 1; 1, 0] := by rfl

/-- Action of `pauliX` on the standard Dicke basis reverses basis indices `k ↦ n - k`. -/
theorem symOp_pauliX_basis (n : ℕ) (k : Fin (n + 1)) :
    symOp n pauliX (EuclideanSpace.basisFun (Fin (n + 1)) ℂ k) =
      EuclideanSpace.basisFun (Fin (n + 1)) ℂ ⟨n - k.1, by omega⟩ := by
  apply (dickeIso n).injective; rw [dickeIso_symOp]; ext x
  let flip : Fin n → Fin 2 := fun i ↦ x i + 1
  have hflip_wt : hammingWeight flip = n - hammingWeight x := by
    have hf : (univ.filter fun i : Fin n ↦ flip i = 1) = univ.filter fun i : Fin n ↦ x i = 0 := by
      ext i; simp only [mem_filter, mem_univ, true_and, flip]
      generalize x i = a; fin_cases a <;> decide
    rw [hammingWeight, hf, card_filter_eq_zero_of_hammingWeight]
  rw [tensorPowOp_apply, Finset.sum_eq_single flip]
  · have hp : ∏ i : Fin n, pauliX (x i) (flip i) = 1 := Finset.prod_eq_one fun i _ ↦ by
      dsimp [flip]; generalize x i = a; fin_cases a <;> simp [pauliX]
    rw [hp, one_mul]
    simp only [dickeIso, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff, hflip_wt]
    have hiff : n - hammingWeight x = k.1 ↔ hammingWeight x = n - k.1 := by
      have := hammingWeight_le x; omega
    by_cases h1 : n - hammingWeight x = k.1
    · have h2 : hammingWeight x = n - k.1 := hiff.mp h1
      rw [h1]; simp only [↓reduceIte, one_mul, h2, Nat.choose_symm (Nat.lt_succ_iff.mp k.2)]
    · have h2 : hammingWeight x ≠ n - k.1 := fun h ↦ h1 (hiff.mpr h)
      simp only [h1, h2, ↓reduceIte, zero_mul]
  · intro y _ hy; obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hz : pauliX (x i) (y i) = 0 := by
      dsimp [flip] at hi; generalize x i = a at hi ⊢; generalize y i = b at hi ⊢
      fin_cases a <;> fin_cases b <;> simp_all [pauliX]
    rw [Finset.prod_eq_zero (mem_univ i) hz, zero_mul]
  · intro h; exact absurd (mem_univ flip) h

/-- The canonical continuous unitary representation of `SU(2)` on the `(n + 1)`-dimensional
symmetric-power space `EuclideanSpace ℂ (Fin (n + 1))` induced by the Dicke embedding into
`(ℂ²)^⊗n`. -/
def symRep (n : ℕ) :
    ContRepresentation ℂ (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (EuclideanSpace ℂ (Fin (n + 1))) :=
  ⟨{ toFun := fun V ↦ symOp n V.1, map_one' := symOp_one n, map_mul' := fun _ _ ↦ symOp_mul n _ _ }⟩

/-- Evaluation of `symRep n` at an element of `SU(2)`. -/
theorem symRep_apply (n : ℕ) (V : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    symRep n V = symOp n V.1 := by rfl

/-- `symRep n` is continuous on `SU(2)`. -/
@[fun_prop]
theorem continuous_symRep (n : ℕ) : Continuous (symRep n) :=
  (continuous_symOp n).comp continuous_subtype_val

/-- `symRep n` is a unitary representation of `SU(2)`. -/
theorem symRep_isUnitary (n : ℕ) : ContRepresentation.IsUnitary (symRep n) :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun V v ↦ by
    have hinner : ⟪symOp n V.1 v, symOp n V.1 v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [← (dickeIso n).inner_map_map, ← (dickeIso n).inner_map_map v v, dickeIso_symOp]
      exact inner_tensorPowOp_unitary n ⟨V.1, Matrix.specialUnitaryGroup_le_unitaryGroup V.2⟩ _ _
    have hsq : ‖symOp n V.1 v‖ ^ 2 = ‖v‖ ^ 2 := by
      exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (symOp n V.1 v)).symm.trans
        (hinner.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem symRep_inv_cancel (d : ℕ) (V : SU2) (z : SymV d) :
    symRep d V (symRep d V⁻¹ z) = z := Representation.self_inv_apply (symRep d).toRepresentation V z

private def mixMat : Mat2 := !![(3 : ℂ) / 5, -(4 : ℂ) / 5; (4 : ℂ) / 5, (3 : ℂ) / 5]

private def mixSU2 : SU2 :=
  ⟨mixMat, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mixMat, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num),
    by rw [Matrix.det_fin_two]; simp [mixMat]; norm_num⟩⟩

/-- The symmetric power representation `symRep n` of `SU(2)` is irreducible for every `n : ℕ`. -/
theorem symRep_isIrreducible (n : ℕ) :
    Representation.IsIrreducible (symRep n).toRepresentation := by
  have hnt : Nontrivial (SymV n) := Module.nontrivial_of_finrank_pos (R := ℂ) (by simp)
  refine ⟨fun S ↦ ?_⟩; rcases eq_or_ne S ⊥ with hS | hS; · exact Or.inl hS
  refine Or.inr (Subrepresentation.toSubmodule_injective ?_); rw [Subrepresentation.toSubmodule_top]
  let ρ : Representation ℂ SU2 (SymV n) := (symRep n).toRepresentation
  let θ : ℝ := Real.pi / (2 * ((n : ℝ) + 1)); let g₀ : SU2 := TauCeti.SU2.torusHom (Circle.exp θ)
  have hdiag : ∀ k : Fin (n + 1), ρ g₀ ((eB n).toBasis k) =
      Complex.exp ((((n : ℝ) - 2 * (k.1 : ℝ)) * θ : ℝ) * Complex.I) • (eB n).toBasis k := fun k ↦ by
    have hmat : g₀.1 = Matrix.diagonal ![(Circle.exp θ : ℂ), ((Circle.exp θ : ℂ)⁻¹)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [g₀, TauCeti.SU2.coe_torusHom, TauCeti.SU2.torusMatrix_apply_zero_zero,
          TauCeti.SU2.torusMatrix_apply_zero_one, TauCeti.SU2.torusMatrix_apply_one_zero,
          TauCeti.SU2.torusMatrix_apply_one_one]
    change symOp n g₀.1 (eB n k) = _; rw [hmat, symOp_diagonal_basis]; congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Circle.coe_exp]
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; rw [Nat.cast_sub (Nat.lt_succ_iff.mp k.2)]; push_cast; ring
  have hmem (w : SymV n) (hw : w ∈ S.toSubmodule) (k : Fin (n + 1)) (hk : w.ofLp k ≠ 0) :
      eB n k ∈ S.toSubmodule :=
    (eB n).toBasis.self_mem_of_repr_ne_zero hdiag (exp_weight_injective n)
      (fun v hv ↦ S.apply_mem_toSubmodule g₀ hv) hw (by simpa using hk)
  have hne : S.toSubmodule ≠ ⊥ := fun h ↦
    hS (Subrepresentation.toSubmodule_injective (by rw [h, Subrepresentation.toSubmodule_bot]))
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin (n + 1), v.ofLp k ≠ 0 := by
    by_contra hall; push Not at hall; exact hv0 (by ext k; exact hall k)
  have hmixk (k : Fin (n + 1)) : (symOp n mixMat (eB n 0)).ofLp k ≠ 0 := by
    have hc : 0 < n.choose k.1 := Nat.choose_pos (Nat.lt_succ_iff.mp k.2)
    have hw0 : hammingWeight (fun _ : Fin n ↦ (0 : Fin 2)) = 0 :=
      (hammingWeight_eq_zero_iff _).mpr rfl
    simp only [symOp, ContinuousLinearMap.comp_apply, dickeProj,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      LinearIsometry.coe_toContinuousLinearMap]
    have hact (x : Fin n → Fin 2) :
        (tensorPowOp n mixMat (dickeIso n (eB n 0))).ofLp x = ∏ i : Fin n, mixMat (x i) 0 := by
      rw [tensorPowOp_apply, Finset.sum_eq_single (fun _ : Fin n ↦ (0 : Fin 2))]
      · simp [dickeIso, hw0]
      · intro y _ hy; simp [dickeIso, Fin.ext_iff, hammingWeight_eq_zero_iff, hy]
      · intro h; exact absurd (mem_univ _) h
    have hsum : ∑ x ∈ univ.filter (fun x : Fin n → Fin 2 ↦ hammingWeight x = k.1),
        (tensorPowOp n mixMat (dickeIso n (eB n 0))).ofLp x =
        ((n.choose k.1 : ℕ) : ℂ) * (((3 : ℂ) / 5) ^ (n - k.1) * ((4 : ℂ) / 5) ^ k.1) := by
      calc _ = ∑ _x ∈ univ.filter (fun x : Fin n → Fin 2 ↦ hammingWeight x = k.1),
            (((3 : ℂ) / 5) ^ (n - k.1) * ((4 : ℂ) / 5) ^ k.1) := Finset.sum_congr rfl fun x hx ↦ by
              rw [hact, prod_fin2_eq_pow (fun b ↦ mixMat b 0) x, (mem_filter.mp hx).2]
              simp [mixMat]
        _ = _ := by rw [Finset.sum_const, card_hammingWeight_eq, nsmul_eq_mul]
    rw [hsum]; exact mul_ne_zero
      (inv_ne_zero (by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hc))))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hc))
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))))
  have hmix0 : (symRep n mixSU2⁻¹ (eB n k₀)).ofLp 0 ≠ 0 := by
    have hu := (symRep_isUnitary n).inner_map_map mixSU2 (eB n 0) (symRep n mixSU2⁻¹ (eB n k₀))
    rw [symRep_inv_cancel] at hu
    have hL : ⟪eB n 0, symRep n mixSU2⁻¹ (eB n k₀)⟫_ℂ = (symRep n mixSU2⁻¹ (eB n k₀)).ofLp 0 := by
      rw [← (eB n).repr_apply_apply, EuclideanSpace.basisFun_repr]
    have hR : ⟪symRep n mixSU2 (eB n 0), eB n k₀⟫_ℂ = star ((symOp n mixMat (eB n 0)).ofLp k₀) := by
      rw [← inner_conj_symm, ← (eB n).repr_apply_apply, EuclideanSpace.basisFun_repr]; rfl
    rw [← hL, ← hu, hR]; exact star_ne_zero.mpr (hmixk k₀)
  have hd0 : eB n 0 ∈ S.toSubmodule :=
    hmem _ (S.apply_mem_toSubmodule mixSU2⁻¹ (hmem v hvS k₀ hk₀)) 0 hmix0
  rw [eq_top_iff, ← (eB n).toBasis.span_eq]
  exact Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩; exact hmem _ (S.apply_mem_toSubmodule mixSU2 hd0) k (hmixk k))

end SymmetricRep

/-! ### 3. Explicit Clebsch–Gordan decomposition with `U(2)` determinant twist -/

section ClebschGordan

private def snocEquiv (n : ℕ) : (Fin n → Fin 2) × Fin 2 ≃ (Fin (n + 1) → Fin 2) where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (Fin.init x, x (Fin.last n))
  left_inv p := by rcases p with ⟨y, b⟩; simp [Fin.init_snoc, Fin.snoc_last]
  right_inv x := Fin.snoc_init_self x

private def splitPairEquiv {k : ℕ} (i : Fin (k + 1)) :
    (Fin (k + 2) → Fin 2) ≃ Fin 2 × Fin 2 × (Fin k → Fin 2) where
  toFun x := (x i.castSucc, x (Fin.last (k + 1)), i.removeNth (Fin.init x))
  invFun p := Fin.snoc (i.insertNth p.1 p.2.2) p.2.1
  left_inv x := by
    change Fin.snoc (i.insertNth ((Fin.init x) i) (i.removeNth (Fin.init x))) (x (Fin.last _)) = x
    rw [Fin.insertNth_self_removeNth, Fin.snoc_init_self]
  right_inv p := by
    rcases p with ⟨a, b, z⟩
    simp [Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last, Fin.insertNth_apply_same,
      Fin.removeNth_insertNth]

private theorem hammingWeight_snoc {n : ℕ} (y : Fin n → Fin 2) (b : Fin 2) :
    hammingWeight (Fin.snoc y b) = hammingWeight y + if b = 1 then 1 else 0 := by
  simp only [hammingWeight, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_last]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.snoc_castSucc]

private theorem hammingWeight_removeNth {k : ℕ} (i : Fin (k + 1)) (y : Fin (k + 1) → Fin 2) :
    hammingWeight y = hammingWeight (i.removeNth y) + if y i = 1 then 1 else 0 := by
  simp only [hammingWeight, Finset.card_filter]; rw [Fin.sum_univ_succAbove _ i, add_comm]; rfl

private theorem prod_snoc_fin {n : ℕ} (M : Mat2) (x : Fin (n + 1) → Fin 2)
    (y : Fin n → Fin 2) (b : Fin 2) :
    ∏ i : Fin (n + 1), M (x i) (Fin.snoc (α := fun _ ↦ Fin 2) y b i) =
      (∏ i : Fin n, M (Fin.init x i) (y i)) * M (x (Fin.last n)) b := by
  rw [Fin.prod_univ_castSucc, Fin.snoc_last]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by simp [Fin.snoc_castSucc, Fin.init_def]

private def singlet (a b : Fin 2) : ℂ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

private theorem sum_matrix_mul_singlet (M : Mat2) (p q : Fin 2) :
    ∑ a : Fin 2, ∑ b : Fin 2, M p a * M q b * singlet a b = M.det * singlet p q := by
  fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_two, singlet, Matrix.det_fin_two] <;> ring

private def liftTwo {n d m : ℕ} (ι : SymV n →ₗᵢ[ℂ] Vec m) (f₀ f₁ : SymV d →ₗ[ℂ] SymV n) :
    SymV d →ₗ[ℂ] Vec (m + 1) where
  toFun v := WithLp.toLp 2 fun x ↦
    if x (Fin.last m) = 0 then (ι (f₀ v)).ofLp (Fin.init x) else (ι (f₁ v)).ofLp (Fin.init x)
  map_add' _ _ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> simp [map_add]
  map_smul' _ _ := by
    ext x; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [map_smul]

private theorem inner_liftTwo {n₁ n₂ d₁ d₂ m : ℕ} (ι₁ : SymV n₁ →ₗᵢ[ℂ] Vec m)
    (ι₂ : SymV n₂ →ₗᵢ[ℂ] Vec m) (f₀ f₁ : SymV d₁ →ₗ[ℂ] SymV n₁) (g₀ g₁ : SymV d₂ →ₗ[ℂ] SymV n₂)
    (u : SymV d₁) (v : SymV d₂) :
    ⟪liftTwo ι₁ f₀ f₁ u, liftTwo ι₂ g₀ g₁ v⟫_ℂ =
      ⟪ι₁ (f₀ u), ι₂ (g₀ v)⟫_ℂ + ⟪ι₁ (f₁ u), ι₂ (g₁ v)⟫_ℂ := by
  rw [euclidean_inner_eq_sum, ← Equiv.sum_comp (snocEquiv m), Fintype.sum_prod_type_right,
    Fin.sum_univ_two, euclidean_inner_eq_sum, euclidean_inner_eq_sum]
  simp only [snocEquiv, Equiv.coe_fn_mk, liftTwo, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    Fin.snoc_last, Fin.init_snoc, ↓reduceIte, one_ne_zero]

private def liftTwoIso {n d m : ℕ} (ι : SymV n →ₗᵢ[ℂ] Vec m) (f₀ f₁ : SymV d →ₗ[ℂ] SymV n)
    (hiso : ∀ v, ⟪f₀ v, f₀ v⟫_ℂ + ⟪f₁ v, f₁ v⟫_ℂ = ⟪v, v⟫_ℂ) : SymV d →ₗᵢ[ℂ] Vec (m + 1) where
  toLinearMap := liftTwo ι f₀ f₁
  norm_map' v := by
    have h1 := inner_liftTwo ι ι f₀ f₁ f₀ f₁ v v
    rw [ι.inner_map_map, ι.inner_map_map, hiso v] at h1
    have hsq : ‖liftTwo ι f₀ f₁ v‖ ^ 2 = ‖v‖ ^ 2 := by
      have ha := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (liftTwo ι f₀ f₁ v)
      rw [h1] at ha; exact_mod_cast ha.symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem tensorPowOp_liftTwo {n d m r : ℕ} (ι : SymV n →ₗᵢ[ℂ] Vec m)
    (heq : ∀ (M : Mat2) (u : SymV n), tensorPowOp m M (ι u) = M.det ^ r • ι (symOp n M u))
    (f₀ f₁ : SymV d →ₗ[ℂ] SymV n) (M : Mat2) (v : SymV d) :
    tensorPowOp (m + 1) M (liftTwo ι f₀ f₁ v) =
      M.det ^ r • liftTwo ι
        ((M 0 0 • (symOp n M).toLinearMap).comp f₀ + (M 0 1 • (symOp n M).toLinearMap).comp f₁)
        ((M 1 0 • (symOp n M).toLinearMap).comp f₀ +
          (M 1 1 • (symOp n M).toLinearMap).comp f₁) v := by
  ext x
  rw [tensorPowOp_apply, PiLp.smul_apply, smul_eq_mul, ← Equiv.sum_comp (snocEquiv m),
    Fintype.sum_prod_type_right, Fin.sum_univ_two]
  simp only [snocEquiv, Equiv.coe_fn_mk]; simp_rw [prod_snoc_fin]
  have hs (b : Fin 2) : ∑ y : Fin m → Fin 2,
      (∏ i : Fin m, M (Fin.init x i) (y i)) * M (x (Fin.last m)) b *
        (liftTwo ι f₀ f₁ v).ofLp (Fin.snoc y b) =
      M (x (Fin.last m)) b *
        (M.det ^ r * (ι (symOp n M (if b = 0 then f₀ v else f₁ v))).ofLp (Fin.init x)) := by
    have hmul := congrFun (congrArg WithLp.ofLp (heq M (if b = 0 then f₀ v else f₁ v))) (Fin.init x)
    simp only [tensorPowOp_apply, PiLp.smul_apply, smul_eq_mul] at hmul
    rw [← hmul, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [liftTwo, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.snoc_last,
      Fin.init_snoc]; split_ifs <;> ring
  rw [hs 0, hs 1]; simp only [↓reduceIte, one_ne_zero]
  by_cases hx : x (Fin.last m) = 0
  · simp only [hx, liftTwo, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ↓reduceIte,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [fin2_1 hx, one_ne_zero, liftTwo, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      ↓reduceIte, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring

private def projSlice (n : ℕ) (b : Fin 2) : Vec (n + 1) →ₗ[ℂ] SymV n where
  toFun w := dickeProj n (WithLp.toLp 2 fun y ↦ w.ofLp (Fin.snoc y b))
  map_add' _ _ := by rw [← map_add]; congr 1
  map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul]; congr 1

private theorem liftTwo_dickeIso_projSlice {n d : ℕ} (T : SymV d →ₗ[ℂ] Vec (n + 1))
    (hsym : ∀ v (σ : Equiv.Perm (Fin n)) (y : Fin n → Fin 2) (b : Fin 2),
      (T v).ofLp (Fin.snoc (y ∘ σ) b) = (T v).ofLp (Fin.snoc y b)) (v : SymV d) :
    liftTwo (dickeIso n) ((projSlice n 0).comp T) ((projSlice n 1).comp T) v = T v := by
  ext x; simp only [liftTwo, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    LinearMap.comp_apply, projSlice]
  by_cases hx : x (Fin.last n) = 0
  · simp only [hx, ↓reduceIte]
    rw [dickeIso_dickeProj (fun σ y ↦ hsym v σ y 0), WithLp.ofLp_toLp, ← hx, Fin.snoc_init_self]
  · simp only [hx, ↓reduceIte]
    rw [dickeIso_dickeProj (fun σ y ↦ hsym v σ y 1), WithLp.ofLp_toLp, ← fin2_1 hx,
      Fin.snoc_init_self]

private def cgHigh (n : ℕ) (b : Fin 2) : SymV (n + 1) →ₗ[ℂ] SymV n :=
  (projSlice n b).comp (dickeIso (n + 1)).toLinearMap

private theorem liftTwo_dickeIso_cgHigh (n : ℕ) (v : SymV (n + 1)) :
    liftTwo (dickeIso n) (cgHigh n 0) (cgHigh n 1) v = dickeIso (n + 1) v :=
  liftTwo_dickeIso_projSlice (dickeIso (n + 1)).toLinearMap (fun v σ y b ↦
    dickeIso_eq_of_hammingWeight v (by simp [hammingWeight_snoc, hammingWeight_comp_perm])) v

private def singletLift (k : ℕ) : SymV k →ₗ[ℂ] Vec (k + 2) where
  toFun v := WithLp.toLp 2 fun x ↦
    ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
      ∑ i : Fin (k + 1), singlet (x i.castSucc) (x (Fin.last (k + 1))) *
        (dickeIso k v).ofLp (i.removeNth (Fin.init x))
  map_add' _ _ := by ext x; simp only [PiLp.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext x; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def cgLow (b : Fin 2) : ∀ {n : ℕ}, 0 < n → SymV (n - 1) →ₗ[ℂ] SymV n
  | 0, h => absurd h (lt_irrefl 0)
  | k + 1, _ => (projSlice (k + 1) b).comp (singletLift k)

private theorem liftTwo_dickeIso_cgLow (k : ℕ) (v : SymV k) :
    liftTwo (dickeIso (k + 1)) (cgLow 0 (Nat.succ_pos k)) (cgLow 1 (Nat.succ_pos k)) v =
      singletLift k v := by
  refine liftTwo_dickeIso_projSlice (singletLift k) (fun v σ y b ↦ ?_) v
  simp only [singletLift, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.init_snoc]
  congr 1; conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhw : hammingWeight (i.removeNth (y ∘ σ)) = hammingWeight ((σ i).removeNth y) := by
    have h1 := hammingWeight_removeNth i (y ∘ σ); have h2 := hammingWeight_removeNth (σ i) y
    rw [hammingWeight_comp_perm] at h1; simp only [Function.comp_apply] at h1; omega
  rw [dickeIso_eq_of_hammingWeight v hhw]; rfl

private theorem tensorPowOp_singletLift (k : ℕ) (M : Mat2) (v : SymV k) :
    tensorPowOp (k + 2) M (singletLift k v) = M.det • singletLift k (symOp k M v) := by
  ext x; rw [tensorPowOp_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [singletLift, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  simp_rw [dickeIso_symOp, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp (splitPairEquiv i).symm]; simp only [Fintype.sum_prod_type]
  have hterm (a b : Fin 2) (z : Fin k → Fin 2) :
      (∏ l : Fin (k + 2), M (x l) ((splitPairEquiv i).symm (a, b, z) l)) *
        (((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
          (singlet ((splitPairEquiv i).symm (a, b, z) i.castSucc)
            ((splitPairEquiv i).symm (a, b, z) (Fin.last (k + 1))) *
            (dickeIso k v).ofLp (i.removeNth (Fin.init ((splitPairEquiv i).symm (a, b, z)))))) =
      ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
        ((M (x i.castSucc) a * M (x (Fin.last (k + 1))) b * singlet a b) *
          ((∏ j : Fin k, M ((i.removeNth (Fin.init x)) j) (z j)) * (dickeIso k v).ofLp z)) := by
    have hval : (splitPairEquiv i).symm (a, b, z) = Fin.snoc (i.insertNth a z) b := rfl
    have hprod : ∏ l : Fin (k + 2), M (x l) ((splitPairEquiv i).symm (a, b, z) l) =
        M (x i.castSucc) a * M (x (Fin.last (k + 1))) b *
          ∏ j : Fin k, M ((i.removeNth (Fin.init x)) j) (z j) := by
      change ∏ l : Fin (k + 2),
        M (x l) (Fin.snoc (α := fun _ ↦ Fin 2) (i.insertNth (α := fun _ ↦ Fin 2) a z) b l) = _
      have hprod_eq :
          (∏ j : Fin k, M (Fin.init x (i.succAbove j))
            (i.insertNth (α := fun _ ↦ Fin 2) a z (i.succAbove j))) =
          ∏ j : Fin k, M ((i.removeNth (Fin.init x)) j) (z j) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
      rw [prod_snoc_fin, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, hprod_eq]
      change M (x i.castSucc) a * _ * _ = _; ring
    rw [hprod, hval, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc,
      Fin.insertNth_apply_same, Fin.removeNth_insertNth]; ring
  simp_rw [hterm, ← Finset.mul_sum]; simp_rw [← Finset.sum_mul]
  rw [sum_matrix_mul_singlet, ← tensorPowOp_apply]; ring

private def adjointCompIntertwining {k d : ℕ} (U : SymV d →L[ℂ] Vec (k + 2))
    (T : SymV k →L[ℂ] Vec (k + 2))
    (hU : ∀ (V : SU2) u, tensorPowOp (k + 2) V.1 (U u) = U (symRep d V u))
    (hT : ∀ (V : SU2) u, tensorPowOp (k + 2) V.1 (T u) = T (symRep k V u)) :
    ContIntertwiningMap (symRep k) (symRep d) where
  toContinuousLinearMap := U.adjoint.comp T
  isIntertwining' V := ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun z ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    have h1 := inner_tensorPowOp_unitary (k + 2)
      ⟨V.1, Matrix.specialUnitaryGroup_le_unitaryGroup V.2⟩ (U (symRep d V⁻¹ z)) (T w)
    rw [hU, hT, symRep_inv_cancel] at h1
    have h2 := (symRep_isUnitary d).inner_map_map V (symRep d V⁻¹ z) (U.adjoint (T w))
    rw [symRep_inv_cancel] at h2; rw [h1, ← ContinuousLinearMap.adjoint_inner_right, h2]

private theorem inner_singletLift_self (k : ℕ) (v : SymV k) :
    ⟪singletLift k v, singletLift k v⟫_ℂ = ⟪v, v⟫_ℂ := by
  let T : SymV k →L[ℂ] Vec (k + 2) := LinearMap.toContinuousLinearMap (singletLift k)
  have hTeq (V : SU2) (u : SymV k) : tensorPowOp (k + 2) V.1 (T u) = T (symRep k V u) := by
    change tensorPowOp (k + 2) V.1 (singletLift k u) = singletLift k (symOp k V.1 u)
    rw [tensorPowOp_singletLift, (Matrix.mem_specialUnitaryGroup_iff.mp V.2).2, one_smul]
  obtain ⟨c, hc⟩ := (symRep k).exists_eq_smul_one_of_isIrreducible (symRep_isIrreducible k)
    (adjointCompIntertwining T T hTeq hTeq)
  have hS (u : SymV k) : T.adjoint (T u) = c • u := by
    have h := congrArg (fun f : ContIntertwiningMap (symRep k) (symRep k) ↦ f u) hc
    rw [ContIntertwiningMap.smul_apply, ContIntertwiningMap.one_apply] at h; exact h
  have hd0 (z : Fin k → Fin 2) : (dickeIso k (eB k 0)).ofLp z = if z = fun _ ↦ 0 then 1 else 0 := by
    have hw0 : hammingWeight (fun _ : Fin k ↦ (0 : Fin 2)) = 0 :=
      (hammingWeight_eq_zero_iff _).mpr rfl
    simp only [dickeIso, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff, Fin.val_zero,
      hammingWeight_eq_zero_iff]
    split_ifs with hz
    · simp [hz, hw0]
    · simp
  have hTe0 (y : Fin (k + 1) → Fin 2) (b : Fin 2) :
      (T (eB k 0)).ofLp (snocEquiv (k + 1) (y, b)) =
        ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
          ∑ i : Fin (k + 1), singlet (y i) b *
            if i.removeNth y = fun _ ↦ 0 then (1 : ℂ) else 0 := by
    simp only [T, LinearMap.coe_toContinuousLinearMap', snocEquiv, Equiv.coe_fn_mk, singletLift,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.init_snoc, hd0]
  let e1 (i : Fin (k + 1)) : Fin (k + 1) → Fin 2 := fun j ↦ if j = i then 1 else 0
  have hnorm_e0 : ‖T (eB k 0)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (snocEquiv (k + 1)),
      Fintype.sum_prod_type_right, Fin.sum_univ_two]
    have h1 : ∑ y : Fin (k + 1) → Fin 2, ‖(T (eB k 0)).ofLp (snocEquiv (k + 1) (y, 1))‖ ^ 2 =
        (((k + 1) * (k + 2) : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single (fun _ : Fin (k + 1) ↦ (0 : Fin 2))]
      · rw [hTe0]
        have hr (i : Fin (k + 1)) : i.removeNth (fun _ : Fin (k + 1) ↦ (0 : Fin 2)) = fun _ ↦ 0 :=
          funext fun _ ↦ rfl
        simp_rw [hr, singlet]; simp only [and_self, ↓reduceIte, mul_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul, mul_pow, norm_inv,
          Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      · intro y _ hy; rw [hTe0, Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : y i = 0
          · have hr : i.removeNth y ≠ fun _ ↦ 0 := fun h ↦ hy (by
              rw [← Fin.insertNth_self_removeNth i y, hi, h]
              ext j; exact Fin.succAboveCases i (by simp) (fun _ ↦ by simp) j)
            simp [hr]
          · simp [fin2_1 hi, singlet], mul_zero, norm_zero, zero_pow two_ne_zero]
      · intro h; exact absurd (mem_univ _) h
    have h0 : ∑ y : Fin (k + 1) → Fin 2, ‖(T (eB k 0)).ofLp (snocEquiv (k + 1) (y, 0))‖ ^ 2 =
        (((k + 1) * (k + 2) : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) := by
      have hpt (y : Fin (k + 1) → Fin 2) : ‖(T (eB k 0)).ofLp (snocEquiv (k + 1) (y, 0))‖ ^ 2 =
          (((k + 1) * (k + 2) : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (k + 1), if y = e1 i then (1 : ℝ) else 0 := by
        rw [hTe0, norm_mul, mul_pow, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        congr 1
        have hterm (i : Fin (k + 1)) : singlet (y i) 0 *
            (if i.removeNth y = fun _ ↦ 0 then (1 : ℂ) else 0) =
            if y = e1 i then (-1 : ℂ) else 0 := by
          by_cases h : y = e1 i
          · subst h
            have hr : i.removeNth (e1 i) = fun _ ↦ 0 := funext fun j ↦ by
              simp [e1, Fin.removeNth_apply, i.succAbove_ne j]
            simp [hr, e1, singlet]
          · simp only [h, ↓reduceIte]
            by_cases hi : y i = 1
            · have hr : i.removeNth y ≠ fun _ ↦ 0 := fun hr ↦ h (by
                rw [← Fin.insertNth_self_removeNth i y, hi, hr]
                ext j; exact Fin.succAboveCases i (by simp [e1])
                  (fun l ↦ by simp [e1, i.succAbove_ne l]) j)
              simp [hr]
            · simp [fin2_0 hi, singlet]
        simp_rw [hterm]
        by_cases hex : ∃ i₀ : Fin (k + 1), y = e1 i₀
        · obtain ⟨i₀, rfl⟩ := hex
          have hinj (i : Fin (k + 1)) : (e1 i₀ = e1 i) ↔ i = i₀ :=
            ⟨fun h ↦ by by_contra hne; have := congrFun h i₀; simp [e1, Ne.symm hne] at this,
              fun h ↦ by rw [h]⟩
          simp_rw [hinj]; simp
        · push Not at hex; simp [hex]
      simp_rw [hpt, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp
    rw [h0, h1]; push_cast; field_simp; ring
  have hc1 : c = 1 := by
    have h1 : ⟪eB k 0, T.adjoint (T (eB k 0))⟫_ℂ = c := by
      rw [hS, inner_smul_right, orthonormal_iff_ite.mp (eB k).orthonormal]; simp
    have h2 : ⟪eB k 0, T.adjoint (T (eB k 0))⟫_ℂ = 1 := by
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        ← map_pow, hnorm_e0, map_one]
    exact h1.symm.trans h2
  calc ⟪singletLift k v, singletLift k v⟫_ℂ = ⟪v, T.adjoint (T v)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right T v (T v)).symm
    _ = ⟪v, v⟫_ℂ := by rw [hS, hc1, one_smul]

private theorem inner_dickeIso_singletLift (k : ℕ) (u : SymV (k + 2)) (v : SymV k) :
    ⟪dickeIso (k + 2) u, singletLift k v⟫_ℂ = 0 := by
  let T := LinearMap.toContinuousLinearMap (singletLift k)
  let F := adjointCompIntertwining (dickeIso (k + 2)).toContinuousLinearMap T
    (fun V z ↦ (dickeIso_symOp (k + 2) V.1 z).symm)
    (fun V w ↦ by
      change tensorPowOp (k + 2) V.1 (singletLift k w) = singletLift k (symOp k V.1 w)
      rw [tensorPowOp_singletLift, (Matrix.mem_specialUnitaryGroup_iff.mp V.2).2, one_smul])
  have hne : IsEmpty (ContRepresentation.Equiv (symRep k) (symRep (k + 2))) :=
    ⟨fun e ↦ by
      have hr := e.toContinuousLinearEquiv.toLinearEquiv.finrank_eq
      simp only [finrank_euclideanSpace_fin] at hr; omega⟩
  have hFz : F v = 0 := by
    rw [ContRepresentation.eq_zero_of_isEmpty_equiv
      (symRep_isIrreducible k) (symRep_isIrreducible (k + 2)) hne F]; rfl
  have hadj := ContinuousLinearMap.adjoint_inner_right (dickeIso (k + 2)).toContinuousLinearMap
    u (T v)
  calc ⟪dickeIso (k + 2) u, singletLift k v⟫_ℂ = ⟪u, F v⟫_ℂ := hadj.symm
    _ = 0 := by rw [hFz, inner_zero_right]

private theorem cg_equivariant_of_liftTwo {n d : ℕ} (f₀ f₁ : SymV d →ₗ[ℂ] SymV n) (M : Mat2)
    (c : ℂ) (v : SymV d)
    (hact : tensorPowOp (n + 1) M (liftTwo (dickeIso n) f₀ f₁ v) =
      c • liftTwo (dickeIso n) f₀ f₁ (symOp d M v)) :
    (M 0 0 • symOp n M (f₀ v) + M 0 1 • symOp n M (f₁ v) = c • f₀ (symOp d M v)) ∧
    (M 1 0 • symOp n M (f₀ v) + M 1 1 • symOp n M (f₁ v) = c • f₁ (symOp d M v)) := by
  have h := tensorPowOp_liftTwo (dickeIso n)
    (fun N u ↦ by rw [pow_zero, one_smul, dickeIso_symOp]) f₀ f₁ M v
  rw [hact, pow_zero, one_smul] at h
  constructor <;> apply (dickeIso n).injective <;> ext y
  · simpa [liftTwo, Fin.init_snoc, Fin.snoc_last, map_smul] using
      (congrFun (congrArg WithLp.ofLp h) (Fin.snoc y 0)).symm
  · simpa [liftTwo, Fin.init_snoc, Fin.snoc_last, map_smul] using
      (congrFun (congrArg WithLp.ofLp h) (Fin.snoc y 1)).symm

private structure CGDecomp (m : ℕ) where
  idx : Type
  [fintype : Fintype idx]
  [decEq : DecidableEq idx]
  spin : idx → ℕ
  twist : idx → ℕ
  spin_add_two_mul_twist : ∀ α, spin α + 2 * twist α = m
  iso : ∀ α, SymV (spin α) →ₗᵢ[ℂ] Vec m
  orth : ∀ α β, α ≠ β → ∀ u v, ⟪iso α u, iso β v⟫_ℂ = 0
  equivariant : ∀ α (M : Mat2) (v : SymV (spin α)),
    tensorPowOp m M (iso α v) = M.det ^ (twist α) • iso α (symOp (spin α) M v)
  finrank_sum : ∑ α, (spin α + 1) = 2 ^ m

attribute [local instance] CGDecomp.fintype CGDecomp.decEq

private def cgDecompStep {m : ℕ} (d : CGDecomp m) : CGDecomp (m + 1) where
  idx := d.idx ⊕ {α : d.idx // 0 < d.spin α}
  spin | Sum.inl α => d.spin α + 1 | Sum.inr α => d.spin α.1 - 1
  twist | Sum.inl α => d.twist α | Sum.inr α => d.twist α.1 + 1
  spin_add_two_mul_twist p := by
    rcases p with α | ⟨α, hα⟩ <;> have := d.spin_add_two_mul_twist α <;> dsimp <;> omega
  iso
    | Sum.inl α => liftTwoIso (d.iso α) (cgHigh (d.spin α) 0) (cgHigh (d.spin α) 1) fun v ↦ by
        have h := inner_liftTwo (dickeIso (d.spin α)) (dickeIso (d.spin α))
          (cgHigh (d.spin α) 0) (cgHigh (d.spin α) 1)
          (cgHigh (d.spin α) 0) (cgHigh (d.spin α) 1) v v
        rw [(dickeIso _).inner_map_map, (dickeIso _).inner_map_map,
          liftTwo_dickeIso_cgHigh, (dickeIso _).inner_map_map] at h; exact h.symm
    | Sum.inr α =>
        have hlow_iso : ∀ {n : ℕ} (hn : 0 < n) (v : SymV (n - 1)),
            ⟪cgLow 0 hn v, cgLow 0 hn v⟫_ℂ + ⟪cgLow 1 hn v, cgLow 1 hn v⟫_ℂ = ⟪v, v⟫_ℂ
          | 0, h, _ => absurd h (lt_irrefl 0)
          | k + 1, _, v => by
            have h := inner_liftTwo (dickeIso (k + 1)) (dickeIso (k + 1))
              (cgLow 0 (Nat.succ_pos k)) (cgLow 1 (Nat.succ_pos k))
              (cgLow 0 (Nat.succ_pos k)) (cgLow 1 (Nat.succ_pos k)) v v
            rw [(dickeIso _).inner_map_map, (dickeIso _).inner_map_map,
              liftTwo_dickeIso_cgLow, inner_singletLift_self] at h; exact h.symm
        liftTwoIso (d.iso α.1) (cgLow 0 α.2) (cgLow 1 α.2) (hlow_iso α.2)
  orth p q hne u v := by
    have hoff {α β : d.idx} (hαβ : α ≠ β) {d₁ d₂} (f₀ f₁ : SymV d₁ →ₗ[ℂ] SymV (d.spin α))
        (g₀ g₁ : SymV d₂ →ₗ[ℂ] SymV (d.spin β)) (a : SymV d₁) (b : SymV d₂) :
        ⟪liftTwo (d.iso α) f₀ f₁ a, liftTwo (d.iso β) g₀ g₁ b⟫_ℂ = 0 :=
      (inner_liftTwo _ _ _ _ _ _ a b).trans (by rw [d.orth α β hαβ, d.orth α β hαβ, add_zero])
    have hlow_orth : ∀ {n : ℕ} (hn : 0 < n) (a : SymV (n + 1)) (b : SymV (n - 1)),
        ⟪cgHigh n 0 a, cgLow 0 hn b⟫_ℂ + ⟪cgHigh n 1 a, cgLow 1 hn b⟫_ℂ = 0
      | 0, h, _, _ => absurd h (lt_irrefl 0)
      | k + 1, _, a, b => by
        have h := inner_liftTwo (dickeIso (k + 1)) (dickeIso (k + 1))
          (cgHigh (k + 1) 0) (cgHigh (k + 1) 1)
          (cgLow 0 (Nat.succ_pos k)) (cgLow 1 (Nat.succ_pos k)) a b
        rw [(dickeIso _).inner_map_map, (dickeIso _).inner_map_map,
          liftTwo_dickeIso_cgHigh, liftTwo_dickeIso_cgLow, inner_dickeIso_singletLift] at h
        exact h.symm
    rcases p with α | ⟨α, hα⟩ <;> rcases q with β | ⟨β, hβ⟩
    · exact hoff (fun h ↦ hne (congrArg Sum.inl h)) _ _ _ _ u v
    · by_cases hαβ : α = β
      · subst hαβ; change ⟪liftTwo (d.iso α) _ _ u, liftTwo (d.iso α) _ _ v⟫_ℂ = 0
        rw [inner_liftTwo, (d.iso α).inner_map_map, (d.iso α).inner_map_map]; exact hlow_orth hβ u v
      · exact hoff hαβ _ _ _ _ u v
    · by_cases hαβ : α = β
      · subst hαβ; change ⟪liftTwo (d.iso α) _ _ u, liftTwo (d.iso α) _ _ v⟫_ℂ = 0
        rw [inner_liftTwo, (d.iso α).inner_map_map, (d.iso α).inner_map_map,
          ← inner_conj_symm (cgLow 0 hα u) (cgHigh (d.spin α) 0 v),
          ← inner_conj_symm (cgLow 1 hα u) (cgHigh (d.spin α) 1 v), ← map_add,
          hlow_orth hα v u, map_zero]
      · exact hoff hαβ _ _ _ _ u v
    · exact hoff (fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))) _ _ _ _ u v
  equivariant p M v := by
    have hstep {α : d.idx} {k : ℕ} (f₀ f₁ : SymV k →ₗ[ℂ] SymV (d.spin α)) (c : ℂ) (w : SymV k)
        (h0 : M 0 0 • symOp (d.spin α) M (f₀ w) + M 0 1 • symOp (d.spin α) M (f₁ w) =
          c • f₀ (symOp k M w))
        (h1 : M 1 0 • symOp (d.spin α) M (f₀ w) + M 1 1 • symOp (d.spin α) M (f₁ w) =
          c • f₁ (symOp k M w)) :
        tensorPowOp (m + 1) M (liftTwo (d.iso α) f₀ f₁ w) =
          (M.det ^ d.twist α * c) • liftTwo (d.iso α) f₀ f₁ (symOp k M w) := by
      rw [tensorPowOp_liftTwo (d.iso α) (d.equivariant α)]; ext x
      simp only [liftTwo, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, PiLp.smul_apply,
        smul_eq_mul]
      split_ifs <;> simp [h0, h1, map_smul] <;> ring
    rcases p with α | ⟨α, hα⟩
    · have ⟨h0, h1⟩ := cg_equivariant_of_liftTwo (cgHigh (d.spin α) 0) (cgHigh (d.spin α) 1) M 1 v
        (by rw [liftTwo_dickeIso_cgHigh, liftTwo_dickeIso_cgHigh, one_smul, dickeIso_symOp])
      simpa only [liftTwoIso, LinearIsometry.coe_mk, mul_one] using hstep _ _ 1 v h0 h1
    · have hlow_eq : ∀ {n : ℕ} (hn : 0 < n) (w : SymV (n - 1)),
          (M 0 0 • symOp n M (cgLow 0 hn w) + M 0 1 • symOp n M (cgLow 1 hn w) =
            M.det • cgLow 0 hn (symOp (n - 1) M w)) ∧
          (M 1 0 • symOp n M (cgLow 0 hn w) + M 1 1 • symOp n M (cgLow 1 hn w) =
            M.det • cgLow 1 hn (symOp (n - 1) M w))
        | 0, h, _ => absurd h (lt_irrefl 0)
        | k + 1, _, w => cg_equivariant_of_liftTwo _ _ M M.det w
            (by rw [liftTwo_dickeIso_cgLow, liftTwo_dickeIso_cgLow, tensorPowOp_singletLift]; rfl)
      have ⟨h0, h1⟩ := hlow_eq hα v
      simpa only [liftTwoIso, LinearIsometry.coe_mk, pow_succ] using hstep _ _ M.det v h0 h1
  finrank_sum := by
    rw [Fintype.sum_sum_type]
    have hright : ∑ α : {α : d.idx // 0 < d.spin α}, (d.spin α.1 - 1 + 1) =
        ∑ α : d.idx, d.spin α := by
      rw [← Finset.sum_subtype (univ.filter fun α : d.idx ↦ 0 < d.spin α) (fun _ ↦ by simp)
          (fun α ↦ d.spin α - 1 + 1), Finset.sum_filter]
      exact Finset.sum_congr rfl fun α _ ↦ by by_cases h : 0 < d.spin α <;> simp [h] <;> omega
    rw [hright, ← Finset.sum_add_distrib,
      show ∑ α : d.idx, (d.spin α + 1 + 1 + d.spin α) = 2 * ∑ α : d.idx, (d.spin α + 1) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by omega,
      d.finrank_sum, mul_comm, pow_succ]

private def cgDecomp : ∀ m : ℕ, CGDecomp m
  | 0 =>
    { idx := Unit
      spin := fun _ ↦ 0
      twist := fun _ ↦ 0
      spin_add_two_mul_twist := fun _ ↦ rfl
      iso := fun _ ↦ dickeIso 0
      orth := fun α β h ↦ absurd (Subsingleton.elim α β) h
      equivariant := fun _ M v ↦ by simp [dickeIso_symOp]
      finrank_sum := by simp }
  | m + 1 => cgDecompStep (cgDecomp m)

private def cgBasis {m : ℕ} (d : CGDecomp m) :
    OrthonormalBasis (Σ α : d.idx, Fin (d.spin α + 1)) ℂ (Vec m) :=
  have horth : Orthonormal ℂ (fun p : Σ α : d.idx, Fin (d.spin α + 1) ↦
      d.iso p.1 (eB (d.spin p.1) p.2)) := by
    rw [orthonormal_iff_ite]; rintro ⟨α, j⟩ ⟨β, l⟩
    by_cases hαβ : α = β
    · subst hαβ; rw [(d.iso α).inner_map_map, orthonormal_iff_ite.mp (eB _).orthonormal]
      by_cases hjl : j = l <;> simp [hjl]
    · rw [d.orth α β hαβ]
      simp [show (⟨α, j⟩ : Σ α : d.idx, Fin (d.spin α + 1)) ≠ ⟨β, l⟩ from
        fun h ↦ hαβ (congrArg Sigma.fst h)]
  have hcard : Fintype.card (Σ α : d.idx, Fin (d.spin α + 1)) = Module.finrank ℂ (Vec m) := by
    rw [Fintype.card_sigma, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin]
    simpa [Fintype.card_fin] using d.finrank_sum
  have : Nonempty (Σ α : d.idx, Fin (d.spin α + 1)) :=
    Fintype.card_pos_iff.mp (by rw [hcard, finrank_euclideanSpace, Fintype.card_fun]; positivity)
  (basisOfOrthonormalOfCardEqFinrank horth hcard).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])

private theorem trace_conjTranspose_mul_eq_sum_inner {α ι : Type*} [Fintype α] [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ α)) (A X : Matrix α α ℂ) :
    (Aᴴ * X).trace =
      ∑ p : ι, ⟪WithLp.toLp 2 (A *ᵥ (b p).ofLp), WithLp.toLp 2 (X *ᵥ (b p).ofLp)⟫_ℂ := by
  classical
  have hres (y z : α) : ∑ p : ι, star ((b p).ofLp y) * (b p).ofLp z = if y = z then 1 else 0 := by
    let e := EuclideanSpace.basisFun α ℂ
    have h1 := b.sum_inner_mul_inner (e z) (e y)
    have h2 : ⟪e z, e y⟫_ℂ = if y = z then 1 else 0 := by
      rw [orthonormal_iff_ite.mp e.orthonormal]
      by_cases h : y = z
      · subst h; rfl
      · simp [h, Ne.symm h]
    rw [h2] at h1; rw [← h1]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hz : ⟪e z, b p⟫_ℂ = (b p).ofLp z := by
      rw [← e.repr_apply_apply, EuclideanSpace.basisFun_repr]
    have hy : ⟪b p, e y⟫_ℂ = star ((b p).ofLp y) := by
      rw [← inner_conj_symm, ← e.repr_apply_apply, EuclideanSpace.basisFun_repr]; rfl
    rw [hz, hy, mul_comm]
  simp_rw [euclidean_inner_eq_sum, Matrix.mulVec, dotProduct, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext x; rw [Finset.sum_comm]; arg 2; ext y; rw [Finset.sum_comm]; arg 2; ext z
    rw [Finset.sum_congr rfl fun p _ ↦ show star (A x y) * star ((b p).ofLp y) *
        (X x z * (b p).ofLp z) = (star (A x y) * X x z) * (star ((b p).ofLp y) * (b p).ofLp z) by
      ring, ← Finset.mul_sum, hres y z]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]

private def bMat {m : ℕ} (d : CGDecomp m) (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (α : d.idx) (j l : Fin (d.spin α + 1)) : ℂ :=
  ⟪d.iso α (eB (d.spin α) j), WithLp.toLp 2 (A *ᵥ (d.iso α (eB (d.spin α) l)).ofLp)⟫_ℂ

private def blockEntry {m : ℕ} (d : CGDecomp m) (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (r : Fin (m / 2 + 1)) (j l : Fin (m - 2 * r.1 + 1)) : ℂ :=
  ∑ α : d.idx, if h : d.spin α = m - 2 * r.1 then
    bMat d A α (j.cast (by rw [h])) (l.cast (by rw [h])) else 0

/-- Spin indices `r ∈ Fin (m / 2 + 1)` whose irreducible summand of spin `m - 2r` contains the
torus weight `w ∈ Fin (m + 1)`. -/
def weightSpins (m : ℕ) (w : Fin (m + 1)) : Finset (Fin (m / 2 + 1)) :=
  univ.filter fun r : Fin (m / 2 + 1) ↦ r.1 ≤ w.1 ∧ w.1 + r.1 ≤ m

/-- Definitional unfolding of `weightSpins`. -/
theorem weightSpins_def (m : ℕ) (w : Fin (m + 1)) :
    weightSpins m w = univ.filter fun r : Fin (m / 2 + 1) ↦ r.1 ≤ w.1 ∧ w.1 + r.1 ≤ m := by rfl

/-- Membership characterization for `weightSpins`. -/
@[simp]
theorem mem_weightSpins_iff {m : ℕ} {w : Fin (m + 1)} {r : Fin (m / 2 + 1)} :
    r ∈ weightSpins m w ↔ r.1 ≤ w.1 ∧ w.1 + r.1 ≤ m := by
  simp [weightSpins]

/-- At the middle weight `2 * w = m`, every spin index `r ∈ Fin (m / 2 + 1)` belongs to
`weightSpins m w`. -/
theorem weightSpins_eq_univ_of_two_mul_eq (m : ℕ) (w : Fin (m + 1)) (hw : 2 * w.1 = m) :
    weightSpins m w = univ := by
  ext r; simp only [mem_weightSpins_iff, mem_univ, iff_true]; omega

/-- For off-middle weights (`2 * w ≠ m`), half the sum of spin dimensions contributing to
weight `w` is at most `(tLowerConst m)⁻¹`. -/
theorem half_sum_spin_dim_le_tLowerConst_inv (m : ℕ) (w : Fin (m + 1)) (hw : 2 * w.1 ≠ m) :
    (1 / 2 : ℝ) * ∑ r ∈ weightSpins m w, ((m - 2 * r.1 + 1 : ℕ) : ℝ) ≤
      (tLowerConst m)⁻¹ := by
  rw [weightSpins_def, tLowerConst_def, inv_div]
  rcases Nat.even_or_odd m with ⟨K, rfl⟩ | ⟨K, rfl⟩
  · let rL : Fin ((K + K) / 2 + 1) := ⟨K, by omega⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := univ.filter
        (fun r : Fin ((K + K) / 2 + 1) ↦ r.1 ≤ w.1 ∧ w.1 + r.1 ≤ K + K)) (t := univ.erase rL)
      (fun r hr ↦ mem_erase.mpr
        ⟨fun h ↦ by simp only [mem_filter, mem_univ, true_and, h, rL] at hr; omega, mem_univ r⟩)
      (f := fun r : Fin ((K + K) / 2 + 1) ↦ (((K + K) - 2 * r.1 + 1 : ℕ) : ℝ)) fun _ _ _ ↦ by
        positivity
    have herase : ∑ r ∈ univ.erase rL, (((K + K) - 2 * r.1 + 1 : ℕ) : ℝ) =
        (∑ r : Fin ((K + K) / 2 + 1), (((K + K) - 2 * r.1 + 1 : ℕ) : ℝ)) - 1 := by
      rw [Finset.sum_erase_eq_sub (mem_univ rL),
        show K + K - 2 * rL.1 + 1 = 1 by simp [rL]; omega, Nat.cast_one]
    have htot : ∑ r : Fin ((K + K) / 2 + 1), (((K + K) - 2 * r.1 + 1 : ℕ) : ℝ) =
        ((K : ℝ) + 1) ^ 2 := by
      rw [← zLowerConst_inv_eq_sum (K + K), zLowerConst_def]
      simp only [show Even (K + K) from ⟨K, rfl⟩, ↓reduceIte]; push_cast; field_simp; ring
    have hrhs : ((((K + K) / 2 : ℕ) : ℝ) + 1) * ((((K + K) / 2 : ℕ) : ℝ) + 2) / 2 =
        ((K : ℝ) + 1) * ((K : ℝ) + 2) / 2 := by rw [show (K + K) / 2 = K by omega]
    rw [hrhs]; nlinarith [hle, herase, htot, Nat.cast_nonneg (α := ℝ) K]
  · have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun r : Fin ((2 * K + 1) / 2 + 1) ↦ r.1 ≤ w.1 ∧ w.1 + r.1 ≤ 2 * K + 1) univ)
      (f := fun r : Fin ((2 * K + 1) / 2 + 1) ↦ (((2 * K + 1) - 2 * r.1 + 1 : ℕ) : ℝ)) fun _ _ _ ↦
        by positivity
    have htot : ∑ r : Fin ((2 * K + 1) / 2 + 1), (((2 * K + 1) - 2 * r.1 + 1 : ℕ) : ℝ) =
        ((K : ℝ) + 1) * ((K : ℝ) + 2) := by
      rw [← zLowerConst_inv_eq_sum (2 * K + 1), zLowerConst_def]
      simp only [show ¬ Even (2 * K + 1) by rintro ⟨j, hj⟩; omega, ↓reduceIte]
      push_cast; field_simp; ring
    have hrhs : ((((2 * K + 1) / 2 : ℕ) : ℝ) + 1) * ((((2 * K + 1) / 2 : ℕ) : ℝ) + 2) / 2 =
        ((K : ℝ) + 1) * ((K : ℝ) + 2) / 2 := by rw [show (2 * K + 1) / 2 = K by omega]
    rw [hrhs]; linarith [hle, htot]

/-- Multiplicity-summed `(j, l)` matrix block entry of `A` in the spin-`(m - 2r)` sector of the
explicit Clebsch–Gordan decomposition, extended by `0` outside `j, l < m - 2r + 1`. -/
def blockAt (m : ℕ) (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (r : Fin (m / 2 + 1)) (j l : ℕ) : ℂ :=
  if h : j < m - 2 * r.1 + 1 ∧ l < m - 2 * r.1 + 1 then
    blockEntry (cgDecomp m) A r ⟨j, h.1⟩ ⟨l, h.2⟩ else 0

/-- Reindexing identity swapping the outer sum over torus weights `w` and spin indices
`r ∈ weightSpins m w` with the outer sum over spins `r` and local basis indices `l`. -/
theorem sum_spin_weight_swap {α : Type*} [AddCommMonoid α] (m : ℕ)
    (F : Fin (m / 2 + 1) → ℕ → α) :
    ∑ w : Fin (m + 1), ∑ r ∈ weightSpins m w, F r (w.1 - r.1) =
      ∑ r : Fin (m / 2 + 1), ∑ l : Fin (m - 2 * r.1 + 1), F r l.1 := by
  simp_rw [weightSpins, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.sum_filter]
  exact (Finset.sum_bij (fun l _ ↦ (⟨l.1 + r.1, by omega⟩ : Fin (m + 1)))
    (fun l _ ↦ by simp only [mem_filter, mem_univ, true_and]; omega)
    (fun l₁ _ l₂ _ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
    (fun w hw ↦ by
      simp only [mem_filter, mem_univ, true_and] at hw
      exact ⟨⟨w.1 - r.1, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun l _ ↦ by dsimp; rw [Nat.add_sub_cancel])).symm

private theorem star_trace_conjTranspose_mul_piKronecker_decomp {m : ℕ} (d : CGDecomp m)
    (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (M : Mat2) :
    star ((Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ M)).trace) =
      ∑ r : Fin (m / 2 + 1), (star M.det) ^ r.1 *
        ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1),
          blockEntry d A r j l * ⟪symOp (m - 2 * r.1) M (eB _ l), eB _ j⟫_ℂ := by
  rw [trace_conjTranspose_mul_eq_sum_inner (cgBasis d), star_sum, Fintype.sum_sigma]
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (j l : Fin (n₂ + 1)),
      ⟪symOp n₁ M (eB n₁ (l.cast (by rw [h]))), eB n₁ (j.cast (by rw [h]))⟫_ℂ =
      ⟪symOp n₂ M (eB n₂ l), eB n₂ j⟫_ℂ := by rintro _ _ rfl _ _; rfl
  have hα (α : d.idx) :
      ∑ l : Fin (d.spin α + 1),
        star ⟪WithLp.toLp 2 (A *ᵥ (cgBasis d ⟨α, l⟩).ofLp),
          WithLp.toLp 2 (Matrix.piKronecker (fun _ : Fin m ↦ M) *ᵥ (cgBasis d ⟨α, l⟩).ofLp)⟫_ℂ =
      (star M.det) ^ (d.twist α) * ∑ j : Fin (d.spin α + 1), ∑ l : Fin (d.spin α + 1),
        bMat d A α j l * ⟪symOp (d.spin α) M (eB _ l), eB _ j⟫_ℂ := by
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show cgBasis d ⟨α, l⟩ = d.iso α (eB (d.spin α) l) by simp [cgBasis]]
    change star ⟪WithLp.toLp 2 (A *ᵥ (d.iso α _).ofLp), tensorPowOp m M (d.iso α _)⟫_ℂ = _
    rw [d.equivariant α M, inner_smul_right, star_mul', star_pow]; congr 1
    calc star ⟪WithLp.toLp 2 (A *ᵥ (d.iso α (eB (d.spin α) l)).ofLp),
            d.iso α (symOp (d.spin α) M (eB (d.spin α) l))⟫_ℂ
        = star ⟪WithLp.toLp 2 (A *ᵥ (d.iso α (eB (d.spin α) l)).ofLp),
            d.iso α (∑ j : Fin (d.spin α + 1),
              ⟪eB (d.spin α) j, symOp (d.spin α) M (eB (d.spin α) l)⟫_ℂ • eB (d.spin α) j)⟫_ℂ :=
          by rw [(eB (d.spin α)).sum_repr']
      _ = ∑ j : Fin (d.spin α + 1),
            star ⟪WithLp.toLp 2 (A *ᵥ (d.iso α (eB (d.spin α) l)).ofLp),
              d.iso α (⟪eB (d.spin α) j, symOp (d.spin α) M (eB (d.spin α) l)⟫_ℂ •
                eB (d.spin α) j)⟫_ℂ := by rw [map_sum, inner_sum, star_sum]
      _ = _ := Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul, inner_smul_right, star_mul', Complex.star_def,
              inner_conj_symm, inner_conj_symm, mul_comm]
            rfl
  simp_rw [hα]
  have hgrp : ∑ α : d.idx, (star M.det) ^ (d.twist α) *
        ∑ j : Fin (d.spin α + 1), ∑ l : Fin (d.spin α + 1),
          bMat d A α j l * ⟪symOp (d.spin α) M (eB _ l), eB _ j⟫_ℂ =
      ∑ r : Fin (m / 2 + 1), ∑ α : d.idx, if h : d.spin α = m - 2 * r.1 then
        (star M.det) ^ r.1 * ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1),
          bMat d A α (j.cast (by rw [h])) (l.cast (by rw [h])) *
            ⟪symOp (m - 2 * r.1) M (eB _ l), eB _ j⟫_ℂ else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    have htw := d.spin_add_two_mul_twist α
    let r₀ : Fin (m / 2 + 1) := ⟨d.twist α, by omega⟩
    rw [Finset.sum_eq_single r₀]
    · have hspin : d.spin α = m - 2 * r₀.1 := by simp [r₀]; omega
      simp only [hspin, ↓reduceDIte]; congr 1
      rw [← Equiv.sum_comp (Fin.castOrderIso (by rw [hspin])).toEquiv]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Equiv.sum_comp (Fin.castOrderIso (by rw [hspin])).toEquiv]
      exact Finset.sum_congr rfl fun l _ ↦ congrArg _ (hcast hspin j l)
    · intro r _ hr
      simp only [show d.spin α ≠ m - 2 * r.1 from fun h ↦ hr (Fin.ext (by simp [r₀]; omega)),
        ↓reduceDIte]
    · intro h; exact absurd (mem_univ r₀) h
  rw [hgrp]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 (α : d.idx) : (if h : d.spin α = m - 2 * r.1 then
        (star M.det) ^ r.1 * ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1),
          bMat d A α (j.cast (by rw [h])) (l.cast (by rw [h])) *
            ⟪symOp (m - 2 * r.1) M (eB _ l), eB _ j⟫_ℂ else 0) =
      ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1), (star M.det) ^ r.1 *
        ((if h : d.spin α = m - 2 * r.1 then
            bMat d A α (j.cast (by rw [h])) (l.cast (by rw [h])) else 0) *
          ⟪symOp (m - 2 * r.1) M (eB _ l), eB _ j⟫_ℂ) := by
    by_cases h : d.spin α = m - 2 * r.1 <;> simp [h, Finset.mul_sum]
  simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

/-- Explicit Clebsch–Gordan expansion of `star (tr (Aᴴ M^⊗m))` in terms of the multiplicity-summed
blocks `blockAt` and the irreducible symmetric-power matrix elements. -/
theorem star_trace_conjTranspose_mul_piKronecker_eq (m : ℕ)
    (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    star ((Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ M)).trace) =
      ∑ r : Fin (m / 2 + 1), (star M.det) ^ r.1 *
        ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1),
          blockAt m A r j.1 l.1 *
            ⟪symOp (m - 2 * r.1) M (EuclideanSpace.basisFun (Fin (m - 2 * r.1 + 1)) ℂ l),
              EuclideanSpace.basisFun (Fin (m - 2 * r.1 + 1)) ℂ j⟫_ℂ := by
  rw [star_trace_conjTranspose_mul_piKronecker_decomp (cgDecomp m) A M]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      simp [blockAt, j.2, l.2]

end ClebschGordan

end Papers.arxiv_2411_14292
