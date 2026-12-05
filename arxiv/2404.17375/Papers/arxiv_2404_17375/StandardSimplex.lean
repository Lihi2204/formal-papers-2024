module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Matrix.Basic

/-!
# Standard Probability Simplex on `ι → ℝ`

Local compatibility definitions for the standard simplex `Optimization.piStdSimplex` and its basic
compactness, nonemptiness, standard-basis vertex, and Cauchy–Schwarz lower-bound properties.
-/

@[expose] public section

namespace Optimization

/-- The standard probability simplex on a finite index type `ι`: nonnegative real vectors whose
entries sum to `1`. -/
def piStdSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { t | (∀ k, 0 ≤ t k) ∧ ∑ k : ι, t k = 1 }

/-- Membership characterization for `Optimization.piStdSimplex`. -/
theorem mem_piStdSimplex_iff {ι : Type*} [Fintype ι] {t : ι → ℝ} :
    t ∈ piStdSimplex ι ↔ (∀ k, 0 ≤ t k) ∧ ∑ k : ι, t k = 1 :=
  Iff.rfl

/-- Every vector in `Optimization.piStdSimplex ι` is nonzero. -/
theorem ne_zero_of_mem_piStdSimplex {ι : Type*} [Fintype ι] {t : ι → ℝ}
    (ht : t ∈ piStdSimplex ι) : t ≠ 0 := by
  intro h0
  have hsum := ht.2
  rw [h0] at hsum
  simp at hsum

/-- Every standard basis vector `Pi.single j 1` belongs to `Optimization.piStdSimplex ι`. -/
theorem single_mem_piStdSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    Pi.single j (1 : ℝ) ∈ piStdSimplex ι := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  · simp [Finset.sum_eq_single j]

/-- For a nonempty finite type `ι`, `Optimization.piStdSimplex ι` is nonempty. -/
theorem nonempty_piStdSimplex {ι : Type*} [Fintype ι] [Nonempty ι] :
    (piStdSimplex ι).Nonempty := by
  classical
  exact ⟨Pi.single (Classical.arbitrary ι) 1, single_mem_piStdSimplex _⟩

/-- `Optimization.piStdSimplex ι` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_piStdSimplex {ι : Type*} [Fintype ι] :
    IsClosed (piStdSimplex ι) := by
  have heq : piStdSimplex ι =
      (⋂ k : ι, { t : ι → ℝ | 0 ≤ t k }) ∩ { t : ι → ℝ | ∑ k : ι, t k = 1 } := by
    ext t
    simp [piStdSimplex]
  rw [heq]
  refine (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter ?_
  exact isClosed_eq (continuous_finsetSum _ fun k _ ↦ continuous_apply k) continuous_const

/-- `Optimization.piStdSimplex ι` is compact in the product topology on `ι → ℝ`. -/
theorem isCompact_piStdSimplex {ι : Type*} [Fintype ι] :
    IsCompact (piStdSimplex ι) := by
  have hsub : piStdSimplex ι ⊆ Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
    intro t ht k _
    refine ⟨ht.1 k, ?_⟩
    calc t k ≤ ∑ j : ι, t j :=
          Finset.single_le_sum (fun j _ ↦ ht.1 j) (Finset.mem_univ k)
      _ = 1 := ht.2
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_piStdSimplex hsub

/-- `Optimization.piStdSimplex ι` is convex over `ℝ`. -/
theorem convex_piStdSimplex {ι : Type*} [Fintype ι] :
    Convex ℝ (piStdSimplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

/-- Cauchy–Schwarz lower bound `(|ι| : ℝ)⁻¹ ≤ t ⬝ᵥ t` on `Optimization.piStdSimplex ι`. -/
theorem inv_card_le_dotProduct_self_of_mem_piStdSimplex {ι : Type*} [Fintype ι] {t : ι → ℝ}
    (ht : t ∈ piStdSimplex ι) :
    (Fintype.card ι : ℝ)⁻¹ ≤ t ⬝ᵥ t := by
  have hne : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    have hsum := ht.2
    simp at hsum
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ k : ι, (1 : ℝ) * t k) ^ 2 ≤
      (∑ _ : ι, (1 : ℝ) ^ 2) * (∑ k : ι, t k ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) t
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ht.2, one_pow] at hcs
  have hdot : t ⬝ᵥ t = ∑ k : ι, t k ^ 2 := by
    simp only [dotProduct, sq]
  rw [hdot, inv_le_iff_one_le_mul₀' hcard_pos]
  exact hcs

end Optimization
