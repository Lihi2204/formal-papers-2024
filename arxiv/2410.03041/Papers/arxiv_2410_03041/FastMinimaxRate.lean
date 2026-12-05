module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.NoiseAndMainBounds
public import Papers.arxiv_2410_03041.PiecewisePolyApprox
import Mathlib.Algebra.Order.Chebyshev

/-!
# Piecewise Polynomial Bias and Fast Minimax Rate (`arXiv:2410.03041v4`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
piecewise polynomial partition characterization, zero-bias property, interval-partition harmonic and
square-root sums, and the repaired Fast Rate Theorem (`\label{thm:fast}`) for both $\ell_1$ and
mean squared error losses.

## Main declarations

- **Piecewise polynomial partitions and zero bias**: `IsPiecewisePolyPartition`,
  `isPiecewisePolyPartition_iff`, `isPiecewisePolyPartition_iff_polySubspace`,
  `localPolyProj_congr_on`, `localPolyProj_eq_self_of_mem_polyOnInterval`,
  `biasPos_eq_zero_of_piecewisePoly`, `biasNeg_eq_zero_of_piecewisePoly`.
- **Partition and probabilistic helpers**: `sum_partition_card`, `partition_card_le_n`,
  `sum_inv_sqrt_distBoundary_partition_le`, `sum_inv_distBoundary_partition_le`,
  `ae_zero_of_subgaussian_zero`, `rpow_neg_le_measureReal_of_ae`, `localSD_le_of_mem`.
- **Fast rate (`thm:fast`)**: `thm_fast_repaired`, `thm_fast_repaired_nondegenerate_witness`.

## Source correspondence

- Section 7 (`slowfast.tex:32–64`, `\label{thm:fast}`) and Appendix G
  (`slowfastproofs.tex:124–178`) of `arXiv:2410.03041v4`.

## Formalization notes

- In the harmonic sum `∑_{J ∈ part} (log |J| + 1)` over piece lengths (`slowfastproofs.tex:50`),
  retaining the `+ 1` boundary term replaces `log(n / k)` with `log(2 * n / k)` in the MSE
  bound (`n ≥ 2`, probability `≥ 1 - n^(-c)`), resolving the `k = n` boundary vanishing
  demonstrated in `FastMinimaxCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2410_03041

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal BigOperators

/-! ### 1. Piecewise Polynomial Partitions and Zero-Bias Property -/

section PiecewisePolynomialBias

/-- Predicate asserting that `part` is a discrete interval partition of `Fin n` on each piece of
which `θ` agrees with a discrete polynomial of degree at most `r`. -/
def IsPiecewisePolyPartition (n r : ℕ) (part : Finset (Finset (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsIntervalPartition n part ∧ ∀ J ∈ part, ∃ v ∈ polyOnInterval n r J, ∀ j ∈ J, θ j = v j

/-- Expanding equivalence for `IsPiecewisePolyPartition`. -/
theorem isPiecewisePolyPartition_iff (n r : ℕ) (part : Finset (Finset (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n)) :
    IsPiecewisePolyPartition n r part θ ↔
      IsIntervalPartition n part ∧
        ∀ J ∈ part, ∃ v ∈ polyOnInterval n r J, ∀ j ∈ J, θ j = v j := by
  rw [IsPiecewisePolyPartition]

private lemma sum_euclidean_apply {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (t : Fin m) :
    (∑ j ∈ s, f j) t = ∑ j ∈ s, f j t := by
  simp

private lemma exists_coeffs_span_range {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → E) {v : E} (hv : v ∈ Submodule.span ℝ (Set.range f)) :
    ∃ c : Fin m → ℝ, v = ∑ k : Fin m, c k • f k := by
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨fun j ↦ if j = k then 1 else 0, (Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [hjk]) (fun hk ↦ absurd (Finset.mem_univ k) hk) |>.trans
      (by simp)).symm⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨cx, rfl⟩ := hx; obtain ⟨cy, rfl⟩ := hy
    exact ⟨cx + cy, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul a _ _ hx =>
    obtain ⟨cx, rfl⟩ := hx; exact ⟨fun k ↦ a * cx k, by simp [Finset.smul_sum, smul_smul]⟩

private lemma sub_mem_polyOnInterval_orth {n r : ℕ} {I : Finset (Fin n)}
    {u w : EuclideanSpace ℝ (Fin n)} (h : ∀ t ∈ I, u t = w t) :
    u - w ∈ (polyOnInterval n r I)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro z hz; rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  by_cases ht : t ∈ I
  · simp [PiLp.sub_apply, h t ht]
  · simp [apply_eq_zero_of_mem_polyOnInterval hz ht]

/-- `localPolyProj r I y i` depends only on the values of `y` on `I`. -/
theorem localPolyProj_congr_on {n r : ℕ} {I : Finset (Fin n)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} (h : ∀ t ∈ I, y₁ t = y₂ t) (i : Fin n) :
    localPolyProj r I y₁ i = localPolyProj r I y₂ i := by
  have h0 : (polyOnInterval n r I).starProjection (y₁ - y₂) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _)
      (by simpa using sub_mem_polyOnInterval_orth (r := r) h)
  rw [← sub_eq_zero, ← localPolyProj_sub, localPolyProj_def, h0, PiLp.zero_apply]

/-- If `θ` agrees on `J` with a polynomial vector `v ∈ polyOnInterval n r J`, then on any subset
`I ⊆ J` containing `i`, `localPolyProj r I θ i = θ i`. -/
theorem localPolyProj_eq_self_of_mem_polyOnInterval {n r : ℕ} {I J : Finset (Fin n)}
    (hIJ : I ⊆ J) {θ v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ polyOnInterval n r J)
    (hθ : ∀ j ∈ J, θ j = v j) {i : Fin n} (hi : i ∈ I) :
    localPolyProj r I θ i = θ i := by
  rw [polyOnInterval_def] at hv; obtain ⟨c, rfl⟩ := exists_coeffs_span_range _ hv
  let v' : EuclideanSpace ℝ (Fin n) := ∑ k : Fin (r + 1), c k • intervalMonomialVec n I k.val
  have hv'_mem : v' ∈ polyOnInterval n r I := by
    rw [polyOnInterval_def]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hv'_eq : ∀ j ∈ I, θ j = v' j := fun j hj ↦ by
    rw [hθ j (hIJ hj)]; dsimp only [v']; rw [sum_euclidean_apply, sum_euclidean_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, intervalMonomialVec_apply, hj, hIJ hj, ↓reduceIte]
  rw [localPolyProj_def, Submodule.eq_starProjection_of_mem_orthogonal hv'_mem
    (sub_mem_polyOnInterval_orth hv'_eq), ← hv'_eq i hi]

/-- Zero positive bias when `θ` agrees with a degree-`≤ r` polynomial on `J`. -/
theorem biasPos_eq_zero_of_piecewisePoly {n r : ℕ} {i : Fin n} {J : Finset (Fin n)}
    (hi : i ∈ J) {θ v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ polyOnInterval n r J)
    (hθ : ∀ j ∈ J, θ j = v j) : biasPos r i J θ = 0 := by
  refine le_antisymm ?_ (biasPos_nonneg r hi θ)
  rw [biasPos_def, dite_eq_left hi, Finset.sup'_le_iff]; intro I hI
  obtain ⟨_, hiI, hIJ⟩ := mem_subintervalsContaining.mp hI
  rw [localPolyProj_eq_self_of_mem_polyOnInterval hIJ hv hθ hiI, sub_self]

/-- Zero negative bias when `θ` agrees with a degree-`≤ r` polynomial on `J`. -/
theorem biasNeg_eq_zero_of_piecewisePoly {n r : ℕ} {i : Fin n} {J : Finset (Fin n)}
    (hi : i ∈ J) {θ v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ polyOnInterval n r J)
    (hθ : ∀ j ∈ J, θ j = v j) : biasNeg r i J θ = 0 := by
  refine le_antisymm (biasNeg_nonpos r hi θ) ?_
  rw [biasNeg_def, dite_eq_left hi, Finset.le_inf'_iff]; intro I hI
  obtain ⟨_, hiI, hIJ⟩ := mem_subintervalsContaining.mp hI
  rw [localPolyProj_eq_self_of_mem_polyOnInterval hIJ hv hθ hiI, sub_self]

private lemma mem_polyOnInterval_iff_restrictIcc {n r : ℕ} {a b : Fin n} (hab : a ≤ b)
    (θ : EuclideanSpace ℝ (Fin n)) :
    (∃ v ∈ polyOnInterval n r (Finset.Icc a b), ∀ j ∈ Finset.Icc a b, θ j = v j) ↔
      restrictIcc a b θ ∈ polySubspace (b.val - a.val + 1) r := by
  let m := b.val - a.val + 1
  have hmem : ∀ t : Fin m, (⟨a.val + t.val, by omega⟩ : Fin n) ∈ Finset.Icc a b := fun t ↦
    Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (Nat.le_add_right _ _), Fin.mk_le_mk.mpr (by omega)⟩
  constructor
  · rintro ⟨v, hv, hθ⟩; rw [polyOnInterval_def] at hv
    obtain ⟨c, rfl⟩ := exists_coeffs_span_range _ hv
    have hshift : ∀ k : Fin (r + 1),
        restrictIcc a b (intervalMonomialVec n (Finset.Icc a b) k.val) ∈ polySubspace m r := by
      intro k
      have heq : restrictIcc a b (intervalMonomialVec n (Finset.Icc a b) k.val) =
          ∑ j : Fin (k.val + 1), ((k.val.choose j.val : ℝ) * (a.val : ℝ) ^ (k.val - j.val)) •
            monomialVec m j.val := by
        ext t
        rw [restrictIcc_apply, intervalMonomialVec_apply, ite_eq_left (hmem t),
          show ((a.val + t.val + 1 : ℕ) : ℝ) = ((t.val + 1 : ℕ) : ℝ) + (a.val : ℝ) by
            push_cast; ring, add_pow, ← Fin.sum_univ_eq_sum_range, sum_euclidean_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, monomialVec_apply]; ring
      rw [heq]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      rw [polySubspace_def]; exact Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩
    have hres : restrictIcc a b θ = ∑ k : Fin (r + 1),
        c k • restrictIcc a b (intervalMonomialVec n (Finset.Icc a b) k.val) := by
      ext t; rw [restrictIcc_apply, hθ _ (hmem t), sum_euclidean_apply, sum_euclidean_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [restrictIcc_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hres]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hshift k)
  · intro hmem; rw [polySubspace_def] at hmem; obtain ⟨c, hc⟩ := exists_coeffs_span_range _ hmem
    let v : EuclideanSpace ℝ (Fin n) := ∑ k : Fin (r + 1), c k • ∑ j : Fin (k.val + 1),
      ((k.val.choose j.val : ℝ) * (-(a.val : ℝ)) ^ (k.val - j.val)) •
        intervalMonomialVec n (Finset.Icc a b) j.val
    refine ⟨v, ?_, fun i hi ↦ ?_⟩
    · rw [polyOnInterval_def]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩))
    · have hi1 := Finset.mem_Icc.mp hi; have hai : a.val ≤ i.val := hi1.1
      have hib : i.val ≤ b.val := hi1.2; let s : Fin m := ⟨i.val - a.val, by omega⟩
      have hieq : i = ⟨a.val + s.val, by omega⟩ := Fin.ext (by dsimp [s]; omega)
      have hres := congr_arg (fun u : EuclideanSpace ℝ (Fin m) ↦ u s) hc
      rw [restrictIcc_apply, ← hieq] at hres; rw [hres]; dsimp only [v]
      rw [sum_euclidean_apply, sum_euclidean_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; congr 1
      rw [sum_euclidean_apply, monomialVec_apply,
        show ((s.val + 1 : ℕ) : ℝ) = ((i.val + 1 : ℕ) : ℝ) + (-(a.val : ℝ)) by
          dsimp [s]; push_cast [hai]; ring, add_pow, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, intervalMonomialVec_apply, hi, ↓reduceIte]; ring

/-- Equivalence between `IsPiecewisePolyPartition` and the restricted `polySubspace` condition on
each discrete interval `J = [a : b]` of the partition. -/
theorem isPiecewisePolyPartition_iff_polySubspace (n r : ℕ) (part : Finset (Finset (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n)) :
    IsPiecewisePolyPartition n r part θ ↔
      IsIntervalPartition n part ∧
        ∀ J ∈ part, ∃ a b : Fin n, a ≤ b ∧ J = Finset.Icc a b ∧
          restrictIcc a b θ ∈ polySubspace (b.val - a.val + 1) r := by
  rw [isPiecewisePolyPartition_iff]
  refine and_congr_right fun hpart ↦ ⟨fun h J hJ ↦ ?_, fun h J hJ ↦ ?_⟩
  · obtain ⟨a, b, hab, hJeq⟩ :=
      mem_discreteIntervals_iff.mp (((isIntervalPartition_iff n part).mp hpart).1 J hJ)
    exact ⟨a, b, hab, hJeq, (mem_polyOnInterval_iff_restrictIcc hab θ).mp (hJeq ▸ h J hJ)⟩
  · obtain ⟨a, b, hab, hJeq, hsub⟩ := h J hJ
    exact hJeq ▸ (mem_polyOnInterval_iff_restrictIcc hab θ).mpr hsub

end PiecewisePolynomialBias

/-! ### 2. Interval Partition Sums and Subgaussian Helper Lemmas -/

section PartitionAndNoiseHelpers

private lemma sum_range_one_div_sqrt_succ_le (m : ℕ) :
    ∑ t ∈ Finset.range m, (1 : ℝ) / Real.sqrt ((t + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsm1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hle := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ (m + 1 : ℕ))
    have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) = 1 := by
      rw [← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) :=
      (div_le_iff₀ hsm1).mpr (by
        nlinarith [mul_le_mul_of_nonneg_right (by linarith :
          Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ))
          (sub_nonneg.mpr hle)])
    linarith

private lemma sum_inv_sqrt_distBoundary_Icc_le {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, (1 : ℝ) / Real.sqrt (distBoundary i (Finset.Icc a b) : ℝ) ≤
      4 * Real.sqrt ((Finset.Icc a b).card : ℝ) := by
  let m := b.val - a.val + 1
  have hterm : ∀ i ∈ Finset.Icc a b,
      (1 : ℝ) / Real.sqrt (distBoundary i (Finset.Icc a b) : ℝ) ≤
        (1 : ℝ) / Real.sqrt ((i.val - a.val + 1 : ℕ) : ℝ) +
          (1 : ℝ) / Real.sqrt ((b.val - i.val + 1 : ℕ) : ℝ) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; rw [distBoundary_Icc hi.1 hi.2]
    rcases le_total (i.val - a.val + 1) (b.val - i.val + 1) with h | h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  have hL : ∑ i ∈ Finset.Icc a b, (1 : ℝ) / Real.sqrt ((i.val - a.val + 1 : ℕ) : ℝ) =
      ∑ t ∈ Finset.range m, (1 : ℝ) / Real.sqrt ((t + 1 : ℕ) : ℝ) :=
    Finset.sum_bij (fun i _ ↦ i.val - a.val)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; have := hi.2; omega))
      (fun _ h₁ _ h₂ _ ↦ by
        rw [Finset.mem_Icc] at h₁ h₂; exact Fin.ext (by have := h₁.1; have := h₂.1; omega))
      (fun k hk ↦ ⟨⟨a.val + k, by rw [Finset.mem_range] at hk; omega⟩, Finset.mem_Icc.mpr
        ⟨Fin.mk_le_mk.mpr (by omega),
          Fin.mk_le_mk.mpr (by rw [Finset.mem_range] at hk; omega)⟩, by simp⟩) fun _ _ ↦ rfl
  have hR : ∑ i ∈ Finset.Icc a b, (1 : ℝ) / Real.sqrt ((b.val - i.val + 1 : ℕ) : ℝ) =
      ∑ t ∈ Finset.range m, (1 : ℝ) / Real.sqrt ((t + 1 : ℕ) : ℝ) :=
    Finset.sum_bij (fun i _ ↦ b.val - i.val)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; have := hi.1; omega))
      (fun _ h₁ _ h₂ _ ↦ by
        rw [Finset.mem_Icc] at h₁ h₂; exact Fin.ext (by have := h₁.2; have := h₂.2; omega))
      (fun k hk ↦ ⟨⟨b.val - k, by rw [Finset.mem_range] at hk; omega⟩, Finset.mem_Icc.mpr
        ⟨Fin.mk_le_mk.mpr (by rw [Finset.mem_range] at hk; omega), Fin.mk_le_mk.mpr (by omega)⟩,
        by rw [Finset.mem_range] at hk; dsimp; omega⟩) fun _ _ ↦ rfl
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, hL, hR, ← two_mul, card_Icc_fin hab]
  exact (mul_le_mul_of_nonneg_left (sum_range_one_div_sqrt_succ_le m) zero_le_two).trans_eq
    (by ring)

/-- Sum of piece cardinalities in an interval partition of `Fin n` equals `n`. -/
lemma sum_partition_card {n : ℕ} {part : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n part) : ∑ J ∈ part, (J.card : ℝ) = (n : ℝ) := by
  simpa using (sum_partition_eq hpart (fun _ : Fin n ↦ (1 : ℝ))).symm

/-- Number of pieces in an interval partition of `Fin n` is at most `n`. -/
lemma partition_card_le_n {n : ℕ} {part : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n part) : part.card ≤ n := by
  have hp := (isIntervalPartition_iff n part).mp hpart
  have hsum : ∑ J ∈ part, J.card = n := by
    simpa [id_eq] using (Finset.card_biUnion hp.2.1).symm.trans
      (by rw [hp.2.2, Finset.card_univ, Fintype.card_fin])
  exact ((by simp : part.card = ∑ _ ∈ part, 1).trans_le (Finset.sum_le_sum fun J hJ ↦
    card_pos_of_mem_discreteIntervals (hp.1 J hJ))).trans_eq hsum

/-- Partition bound for `∑ i, 1 / √(distBoundary i (pieceOf part i))`. -/
lemma sum_inv_sqrt_distBoundary_partition_le {n : ℕ} {part : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n part) :
    ∑ i : Fin n, (1 : ℝ) / Real.sqrt (distBoundary i (pieceOf part i) : ℝ) ≤
      4 * Real.sqrt ((part.card : ℝ) * (n : ℝ)) := by
  rw [sum_partition_eq hpart, Finset.sum_congr rfl fun J hJ ↦ Finset.sum_congr rfl fun i hi ↦ by
    rw [pieceOf_eq_of_mem hpart hJ hi]]
  have hJ_bd : ∀ J ∈ part, ∑ i ∈ J, (1 : ℝ) / Real.sqrt (distBoundary i J : ℝ) ≤
      4 * Real.sqrt (J.card : ℝ) := fun J hJ ↦ by
    have hJ_int := ((isIntervalPartition_iff n part).mp hpart).1 J hJ
    conv_lhs => rw [eq_Icc_min'_max' hJ_int]
    conv_rhs => rw [eq_Icc_min'_max' hJ_int]
    exact sum_inv_sqrt_distBoundary_Icc_le
      (Finset.min'_le J _ (Finset.max'_mem J (nonempty_of_mem_discreteIntervals hJ_int)))
  have hcs := sq_sum_le_card_mul_sum_sq (s := part) (f := fun J ↦ Real.sqrt (J.card : ℝ))
  rw [Finset.sum_congr rfl fun J _ ↦ Real.sq_sqrt (Nat.cast_nonneg J.card),
    sum_partition_card hpart] at hcs
  exact ((Finset.sum_le_sum hJ_bd).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Real.abs_le_sqrt hcs)) (by norm_num))

/-- Partition harmonic bound for `∑ i, 1 / distBoundary i (pieceOf part i)` with `log(2n/k)`. -/
lemma sum_inv_distBoundary_partition_le {n : ℕ} (hn : 0 < n)
    {part : Finset (Finset (Fin n))} (hpart : IsIntervalPartition n part) :
    ∑ i : Fin n, (1 : ℝ) / (distBoundary i (pieceOf part i) : ℝ) ≤
      2 * (1 + 1 / Real.log 2) * (part.card : ℝ) * Real.log (2 * (n : ℝ) / (part.card : ℝ)) := by
  have hk_pos : (0 : ℝ) < part.card := Nat.cast_pos.mpr (card_isIntervalPartition_pos hn hpart)
  let m₀ : ℝ := (n : ℝ) / (part.card : ℝ)
  have hm₀_ge1 : 1 ≤ m₀ := (one_le_div hk_pos).mpr (by exact_mod_cast partition_card_le_n hpart)
  have hm₀_pos : 0 < m₀ := lt_of_lt_of_le zero_lt_one hm₀_ge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum_log : ∑ J ∈ part, (Real.log (J.card : ℝ) + 1) ≤
      (part.card : ℝ) * (Real.log m₀ + 1) := by
    calc ∑ J ∈ part, (Real.log (J.card : ℝ) + 1)
        ≤ ∑ J ∈ part, (Real.log m₀ + (J.card : ℝ) / m₀) := Finset.sum_le_sum fun J hJ ↦ by
          have hJp : (0 : ℝ) < J.card := Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals
            (((isIntervalPartition_iff n part).mp hpart).1 J hJ))
          have hlog := Real.log_le_sub_one_of_pos (div_pos hJp hm₀_pos)
          rw [Real.log_div hJp.ne' hm₀_pos.ne'] at hlog; linarith
      _ = (part.card : ℝ) * (Real.log m₀ + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
            sum_partition_card hpart]; dsimp only [m₀]; field_simp [hk_pos.ne']
  have hlog_p1 : Real.log m₀ + 1 ≤
      (1 + 1 / Real.log 2) * Real.log (2 * (n : ℝ) / (part.card : ℝ)) := by
    rw [show 2 * (n : ℝ) / (part.card : ℝ) = 2 * m₀ by ring,
      Real.log_mul (by norm_num) hm₀_pos.ne']
    have hdiv_nn : 0 ≤ Real.log m₀ / Real.log 2 :=
      div_nonneg (Real.log_nonneg hm₀_ge1) hlog2_pos.le
    have hid : (1 + 1 / Real.log 2) * (Real.log 2 + Real.log m₀) =
        Real.log 2 + Real.log m₀ + 1 + Real.log m₀ / Real.log 2 := by
      field_simp [hlog2_pos.ne']; ring
    linarith
  have hlog_le : ∑ J ∈ part, ∑ i ∈ J, (1 : ℝ) / (distBoundary i J : ℝ) ≤
      2 * ∑ J ∈ part, (Real.log (J.card : ℝ) + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun J hJ ↦ ?_
    have hJ_int := ((isIntervalPartition_iff n part).mp hpart).1 J hJ
    conv_lhs => rw [eq_Icc_min'_max' hJ_int]
    conv_rhs => rw [eq_Icc_min'_max' hJ_int]
    exact sum_inv_distBoundary_Icc_le
      (Finset.min'_le J _ (Finset.max'_mem J (nonempty_of_mem_discreteIntervals hJ_int)))
  rw [sum_partition_eq hpart, Finset.sum_congr rfl fun J hJ ↦ Finset.sum_congr rfl fun i hi ↦ by
    rw [pieceOf_eq_of_mem hpart hJ hi]]
  exact (hlog_le.trans (mul_le_mul_of_nonneg_left hsum_log zero_le_two)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_p1 hk_pos.le) zero_le_two).trans_eq
      (by ring))

private lemma sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Elementary four-term quadratic inequality `(a + b + c + d)^2 ≤ 4(a^2 + b^2 + c^2 + d^2)`. -/
lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- Zero-variance subgaussian noise vector vanishes almost surely. -/
lemma ae_zero_of_subgaussian_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {eps : Fin n → Ω → ℝ}
    (hsub : ∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (0 ^ 2) (sq_nonneg 0)) P) :
    ∀ᵐ ω ∂P, WithLp.toLp 2 (fun t ↦ eps t ω) = 0 := by
  filter_upwards [ae_all_iff.mpr fun t ↦ by
    have ht := hsub t
    rw [show NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg (0 : ℝ)) = 0 from NNReal.eq (by simp)] at ht
    exact ht.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
  ext t; exact hω t

/-- An a.e. event has `P.real` probability at least `1 - n^(-c)`. -/
lemma rpow_neg_le_measureReal_of_ae {n : ℕ} (c : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : ∀ᵐ ω ∂P, ω ∈ E) :
    1 - (n : ℝ) ^ (-c) ≤ P.real E := by
  have hc0 : P.real Eᶜ = 0 := by
    rw [measureReal_def, show Eᶜ = {ω | ω ∉ E} from rfl, ae_iff.mp hE, ENNReal.toReal_zero]
  have huniv : (1 : ℝ) = P.real (E ∪ Eᶜ) := by
    rw [Set.union_compl_self, measureReal_def, measure_univ, ENNReal.toReal_one]
  linarith [huniv.le.trans (measureReal_union_le E Eᶜ), Real.rpow_nonneg (Nat.cast_nonneg n) (-c)]

/-- Singleton interval partition of `0 : EuclideanSpace ℝ (Fin n)`. -/
lemma isPiecewisePolyPartition_singleton (n r : ℕ) :
    IsPiecewisePolyPartition n r (Finset.univ.image fun i : Fin n ↦ ({i} : Finset (Fin n))) 0 := by
  refine ⟨(isIntervalPartition_iff n _).mpr ⟨?_, ?_, ?_⟩, fun _ _ ↦ ⟨0, zero_mem _, fun _ _ ↦ rfl⟩⟩
  · intro J hJ; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    exact singleton_mem_discreteIntervals i
  · intro J₁ h₁ J₂ h₂ hne
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨i₁, rfl⟩ := h₁; obtain ⟨i₂, rfl⟩ := h₂
    exact Finset.disjoint_singleton.mpr fun heq ↦ hne (by subst heq; rfl)
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
      iff_true]; exact ⟨{x}, ⟨x, rfl⟩, Finset.mem_singleton_self x⟩

/-- One-piece interval partition `{Finset.univ}` of `0 : EuclideanSpace ℝ (Fin n)`. -/
lemma isPiecewisePolyPartition_univ (n r : ℕ) (hn : 0 < n) :
    IsPiecewisePolyPartition n r ({Finset.univ} : Finset (Finset (Fin n))) 0 := by
  refine ⟨(isIntervalPartition_iff n _).mpr ⟨fun J hJ ↦ ?_, by simp, by simp⟩,
    fun _ _ ↦ ⟨0, zero_mem _, fun _ _ ↦ rfl⟩⟩
  rw [Finset.mem_singleton.mp hJ]; exact univ_mem_discreteIntervals hn

end PartitionAndNoiseHelpers

/-! ### 3. Repaired Fast Rate for Piecewise Polynomial Signals (`thm:fast`) -/

section FastRate

/-- Upper bound on `localSD` when `i ∈ J ∈ discreteIntervals n`, bounding `interiorIndicator i`
by `1` and `1 / √|J|` by `1 / √(distBoundary i J)` via `distBoundary_le_card`. -/
lemma localSD_le_of_mem {n : ℕ} {C_r sigma lam : ℝ} (hC : 0 ≤ C_r) (hsigma : 0 ≤ sigma)
    {i : Fin n} {J : Finset (Fin n)} (hJ : J ∈ discreteIntervals n) (hi : i ∈ J) :
    localSD C_r sigma i J lam ≤
      2 * C_r * sigma * Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (distBoundary i J : ℝ) +
        C_r * sigma ^ 2 * Real.log (n : ℝ) / lam + 2 * lam / (J.card : ℝ) := by
  have hdist_pos : (0 : ℝ) < Real.sqrt (distBoundary i J : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (distBoundary_pos hJ hi))
  have hsqrt_le : Real.sqrt (distBoundary i J : ℝ) ≤ Real.sqrt (J.card : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (distBoundary_le_card hJ hi))
  have hcard_le : (1 : ℝ) / Real.sqrt (J.card : ℝ) ≤ 1 / Real.sqrt (distBoundary i J : ℝ) :=
    one_div_le_one_div_of_le hdist_pos hsqrt_le
  have hind_le : interiorIndicator i / Real.sqrt (distBoundary i J : ℝ) ≤
      1 / Real.sqrt (distBoundary i J : ℝ) :=
    div_le_div_of_nonneg_right (interiorIndicator_le_one i) hdist_pos.le
  have hsum_le : interiorIndicator i / Real.sqrt (distBoundary i J : ℝ) +
      1 / Real.sqrt (J.card : ℝ) ≤ 2 / Real.sqrt (distBoundary i J : ℝ) := by
    linarith [show (1 : ℝ) / Real.sqrt (distBoundary i J : ℝ) +
      1 / Real.sqrt (distBoundary i J : ℝ) = 2 / Real.sqrt (distBoundary i J : ℝ) by ring]
  have hmul : C_r * sigma * Real.sqrt (Real.log (n : ℝ)) *
        (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ) + 1 / Real.sqrt (J.card : ℝ)) ≤
      2 * C_r * sigma * Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (distBoundary i J : ℝ) :=
    (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  rw [localSD_def]
  linarith

/-- Repaired Fast Rate Theorem (`thm:fast`): for any degree `r : ℕ` and `c > 0`, there exist
`C_lam > 0` and `C_l1 > 0` (independent of `c₁`), and for any minimum-length parameter `c₁ > 0`
there exists `C_mse > 0`, such that for all `n ≥ 2`, `σ ≥ 0`, piecewise polynomial `θstar` on a
`k`-piece partition `part`, and independent `Subgaussian(σ)` noise, with probability at least
`1 - n^(-c)` every Minmax Trend Filter estimator achieves the fast `ℓ₁` rate without minimum
length assumption and the fast MSE rate with `log(2 * n / k)` under minimum length `c₁ * n / k`.
-/
theorem thm_fast_repaired (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_lam > 0, ∃ C_l1 > 0, ∀ {c₁ : ℝ}, 0 < c₁ → ∃ C_mse > 0,
      ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ → ∀ (θstar : EuclideanSpace ℝ (Fin n))
        {part : Finset (Finset (Fin n))}, IsPiecewisePolyPartition n r part θstar →
        let k := part.card
        let lam := C_lam * Real.sqrt ((n : ℝ) * σ ^ 2 * Real.log (n : ℝ) / (k : ℝ))
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
          iIndepFun eps P →
          (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
          1 - (n : ℝ) ^ (-c) ≤
            P.real {ω | ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsMinmaxTrendFilter r lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
              (1 / (n : ℝ)) * ∑ i : Fin n, |θhat i - θstar i| ≤
                C_l1 * σ * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ)) ∧
              ((∀ J ∈ part, c₁ * (n : ℝ) / (k : ℝ) ≤ (J.card : ℝ)) →
                (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤
                  C_mse * σ ^ 2 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ) *
                    Real.log (2 * (n : ℝ) / (k : ℝ)))} := by
  obtain ⟨C_r, hC_r, hmain⟩ := thm_maingeneral r hc
  let C_l1 : ℝ := 10 * C_r + 2
  refine ⟨1, one_pos, C_l1, by positivity, fun {c₁} hc₁ ↦ ?_⟩
  let C_mse : ℝ := 3 * (8 * C_r ^ 2 * (1 + 1 / Real.log 2) +
    C_r ^ 2 / Real.log 2 + 4 / (c₁ * Real.log 2))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C_mse, by positivity, fun {n} hn {σ} hσ θstar {part} hpart {Ω} _ {P} {eps} hindep
      hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hk_real : (0 : ℝ) < part.card :=
    Nat.cast_pos.mpr (card_isIntervalPartition_pos hn_pos hpart.1)
  have hkn : (part.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast partition_card_le_n hpart.1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · refine rpow_neg_le_measureReal_of_ae c ?_
    filter_upwards [ae_zero_of_subgaussian_zero hsub] with ω hω θhat hhat
    have hlam0 : (1 : ℝ) * Real.sqrt ((n : ℝ) * (0 : ℝ) ^ 2 * Real.log (n : ℝ) /
        (part.card : ℝ)) = 0 := by simp
    rw [hω, add_zero, hlam0, isMinmaxTrendFilter_zero_iff] at hhat; subst hhat; simp
  · let lam : ℝ := (1 : ℝ) * Real.sqrt ((n : ℝ) * σ ^ 2 * Real.log (n : ℝ) / (part.card : ℝ))
    have hlam_pos : 0 < lam := by dsimp [lam]; positivity
    have hlam_sq : lam ^ 2 = (n : ℝ) * σ ^ 2 * Real.log (n : ℝ) / (part.card : ℝ) := by
      dsimp [lam]; rw [one_mul, Real.sq_sqrt (by positivity)]
    refine (hmain (by omega) hσ hindep hsub).trans
      (measureReal_mono (fun ω hω θhat hhat ↦ ?_) (measure_ne_top P _))
    have hpt : ∀ i : Fin n, |θhat i - θstar i| ≤ localSD C_r σ i (pieceOf part i) lam := fun i ↦
      by
      obtain ⟨v, hv_mem, hv_eq⟩ := hpart.2 (pieceOf part i) (pieceOf_mem hpart.1 i)
      have hiJi := mem_pieceOf hpart.1 i
      have hb := hω θstar hlam_pos θhat hhat i (pieceOf part i)
        (mem_intervalsContaining.mpr ⟨pieceOf_mem_discreteIntervals hpart.1 i, hiJi⟩)
      rw [biasNeg_eq_zero_of_piecewisePoly hiJi hv_mem hv_eq,
        biasPos_eq_zero_of_piecewisePoly hiJi hv_mem hv_eq, zero_sub, zero_add] at hb
      exact abs_le.mpr hb
    let R : ℝ := Real.sqrt ((part.card : ℝ) * Real.log (n : ℝ) / (n : ℝ))
    have hl1 : (1 / (n : ℝ)) * ∑ i : Fin n, |θhat i - θstar i| ≤ C_l1 * σ * R := by
      have hsum_sd : ∑ i : Fin n, |θhat i - θstar i| ≤
          2 * C_r * σ * Real.sqrt (Real.log (n : ℝ)) *
              ∑ i : Fin n, (1 : ℝ) / Real.sqrt (distBoundary i (pieceOf part i) : ℝ) +
            (n : ℝ) * (C_r * σ ^ 2 * Real.log (n : ℝ) / lam) +
            2 * lam * ∑ i : Fin n, (1 : ℝ) / ((pieceOf part i).card : ℝ) := by
        calc ∑ i : Fin n, |θhat i - θstar i|
            ≤ ∑ i : Fin n, (2 * C_r * σ * Real.sqrt (Real.log (n : ℝ)) /
                  Real.sqrt (distBoundary i (pieceOf part i) : ℝ) +
                C_r * σ ^ 2 * Real.log (n : ℝ) / lam +
                2 * lam / ((pieceOf part i).card : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ (hpt i).trans
                (localSD_le_of_mem hC_r.le hσ (pieceOf_mem_discreteIntervals hpart.1 i)
                  (mem_pieceOf hpart.1 i))
          _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv, ← Finset.mul_sum]; ring
      have hT3 : ∑ i : Fin n, (1 : ℝ) / ((pieceOf part i).card : ℝ) = (part.card : ℝ) := by
        rw [sum_partition_eq hpart.1, Finset.sum_congr rfl fun J hJ ↦
          Finset.sum_congr rfl fun i hi ↦ by rw [pieceOf_eq_of_mem hpart.1 hJ hi]]
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact (Finset.sum_congr rfl fun J hJ ↦ mul_one_div_cancel (Nat.cast_pos.mpr
          (card_pos_of_mem_discreteIntervals
            (((isIntervalPartition_iff n part).mp hpart.1).1 J hJ))).ne').trans (by simp)
      have hsqrt_prod : σ * Real.sqrt ((part.card : ℝ) * (n : ℝ) * Real.log (n : ℝ)) =
          (n : ℝ) * σ * R := by
        rw [show (part.card : ℝ) * (n : ℝ) * Real.log (n : ℝ) =
            (n : ℝ) ^ 2 * ((part.card : ℝ) * Real.log (n : ℝ) / (n : ℝ)) by
              field_simp [hn_real.ne'], Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_real.le]; ring
      have hlam_eq : lam * (part.card : ℝ) = (n : ℝ) * σ * R := by
        rw [← hsqrt_prod]; dsimp [lam]
        rw [one_mul, show (n : ℝ) * σ ^ 2 * Real.log (n : ℝ) / (part.card : ℝ) =
            σ ^ 2 * ((part.card : ℝ) * (n : ℝ) * Real.log (n : ℝ) / (part.card : ℝ) ^ 2) by
              field_simp [hk_real.ne'], Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ,
          Real.sqrt_div (by positivity), Real.sqrt_sq hk_real.le]; field_simp [hk_real.ne']
      have hterm1 : 2 * C_r * σ * Real.sqrt (Real.log (n : ℝ)) *
          (4 * Real.sqrt ((part.card : ℝ) * (n : ℝ))) = (8 * C_r) * (n : ℝ) * σ * R := by
        rw [show 2 * C_r * σ * Real.sqrt (Real.log (n : ℝ)) *
            (4 * Real.sqrt ((part.card : ℝ) * (n : ℝ))) = 8 * C_r * (σ * (Real.sqrt
            ((part.card : ℝ) * (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)))) by ring,
          ← Real.sqrt_mul (by positivity), hsqrt_prod]; ring
      have hterm2 : (n : ℝ) * (C_r * σ ^ 2 * Real.log (n : ℝ) / lam) =
          C_r * (n : ℝ) * σ * R := by
        rw [show C_r * (n : ℝ) * σ * R = C_r * (lam * (part.card : ℝ)) by rw [hlam_eq]; ring,
          mul_div_assoc', div_eq_iff hlam_pos.ne',
          show (n : ℝ) * (C_r * σ ^ 2 * Real.log (n : ℝ)) =
            C_r * (lam ^ 2 * (part.card : ℝ)) by rw [hlam_sq]; field_simp [hk_real.ne']]; ring
      have h1 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_distBoundary_partition_le hpart.1)
        (by positivity : 0 ≤ 2 * C_r * σ * Real.sqrt (Real.log (n : ℝ)))
      have h2lam : 2 * lam * (part.card : ℝ) = 2 * ((n : ℝ) * σ * R) := by
        rw [mul_assoc, hlam_eq]
      rw [hT3, h2lam] at hsum_sd
      have hCrR : 0 ≤ C_r * (n : ℝ) * σ * R := by positivity
      have hle : ∑ i : Fin n, |θhat i - θstar i| ≤ C_l1 * (n : ℝ) * σ * R := by
        dsimp [C_l1]; linarith
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [hn_real.ne'])
    refine ⟨hl1, fun hminlen ↦ ?_⟩
    have hsum_sq : ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤
        3 * (4 * C_r ^ 2 * σ ^ 2 * Real.log (n : ℝ) *
            ∑ i : Fin n, (1 : ℝ) / (distBoundary i (pieceOf part i) : ℝ) +
          (n : ℝ) * (C_r ^ 2 * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / lam ^ 2) +
          4 * lam ^ 2 * ∑ i : Fin n, (1 : ℝ) / ((pieceOf part i).card : ℝ) ^ 2) := by
      have h1 : ∀ i : Fin n, (θhat i - θstar i) ^ 2 ≤
          3 * (4 * C_r ^ 2 * σ ^ 2 * Real.log (n : ℝ) *
              ((1 : ℝ) / (distBoundary i (pieceOf part i) : ℝ)) +
            C_r ^ 2 * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / lam ^ 2 +
            4 * lam ^ 2 * ((1 : ℝ) / ((pieceOf part i).card : ℝ) ^ 2)) := fun i ↦ by
        have habs : |θhat i - θstar i| ≤
            2 * C_r * σ * Real.sqrt (Real.log (n : ℝ)) /
                Real.sqrt (distBoundary i (pieceOf part i) : ℝ) +
              C_r * σ ^ 2 * Real.log (n : ℝ) / lam + 2 * lam / ((pieceOf part i).card : ℝ) :=
          (hpt i).trans (localSD_le_of_mem hC_r.le hσ (pieceOf_mem_discreteIntervals hpart.1 i)
            (mem_pieceOf hpart.1 i))
        calc (θhat i - θstar i) ^ 2 = |θhat i - θstar i| ^ 2 := (sq_abs _).symm
          _ ≤ (_ + _ + _) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ ≤ 3 * ((_ / _) ^ 2 + (_ / _) ^ 2 + (_ / _) ^ 2) := sq_add_three_le _ _ _
          _ = _ := by
            rw [div_pow, div_pow, div_pow]
            simp only [mul_pow]
            rw [Real.sq_sqrt hlog_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
            ring
      exact (Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq (by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum])
    have hone_le_log2n : 1 ≤ (1 / Real.log 2) * Real.log (2 * (n : ℝ) / (part.card : ℝ)) := by
      rw [one_div, inv_mul_eq_div, one_le_div hlog2_pos]
      exact Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hk_real]; linarith)
    have hterm1 := (mul_le_mul_of_nonneg_left (sum_inv_distBoundary_partition_le hn_pos hpart.1)
      (by positivity : 0 ≤ 4 * C_r ^ 2 * σ ^ 2 * Real.log (n : ℝ))).trans_eq (by ring :
      4 * C_r ^ 2 * σ ^ 2 * Real.log (n : ℝ) *
        (2 * (1 + 1 / Real.log 2) * (part.card : ℝ) * Real.log (2 * (n : ℝ) / (part.card : ℝ))) =
      (8 * C_r ^ 2 * (1 + 1 / Real.log 2)) * σ ^ 2 * (part.card : ℝ) * Real.log (n : ℝ) *
        Real.log (2 * (n : ℝ) / (part.card : ℝ)))
    have hterm2 : (n : ℝ) * (C_r ^ 2 * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / lam ^ 2) ≤
        (C_r ^ 2 / Real.log 2) * σ ^ 2 * (part.card : ℝ) * Real.log (n : ℝ) *
          Real.log (2 * (n : ℝ) / (part.card : ℝ)) := by
      rw [show (n : ℝ) * (C_r ^ 2 * σ ^ 4 * (Real.log (n : ℝ)) ^ 2 / lam ^ 2) =
          C_r ^ 2 * σ ^ 2 * (part.card : ℝ) * Real.log (n : ℝ) by
        rw [hlam_sq]; field_simp [hn_real.ne', hσ_pos.ne', hlog_pos.ne', hk_real.ne']]
      exact (le_mul_of_one_le_right (by positivity) hone_le_log2n).trans_eq (by ring)
    have hT2 : ∑ i : Fin n, (1 : ℝ) / ((pieceOf part i).card : ℝ) ^ 2 ≤
        (part.card : ℝ) ^ 2 / (c₁ * (n : ℝ)) := by
      rw [sum_pieceOf_inv_card_sq hpart.1]
      exact (Finset.sum_le_sum fun J hJ ↦ show (1 : ℝ) / (J.card : ℝ) ≤
          (part.card : ℝ) / (c₁ * (n : ℝ)) by
        have hJp : (0 : ℝ) < J.card := Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals
          (((isIntervalPartition_iff n part).mp hpart.1).1 J hJ))
        rw [div_le_div_iff₀ hJp (by positivity), one_mul]
        have hc1J := hminlen J hJ; rw [div_le_iff₀ hk_real] at hc1J; linarith).trans_eq (by
          rw [Finset.sum_const, nsmul_eq_mul]; ring)
    have hterm3 : 4 * lam ^ 2 * ∑ i : Fin n, (1 : ℝ) / ((pieceOf part i).card : ℝ) ^ 2 ≤
        (4 / (c₁ * Real.log 2)) * σ ^ 2 * (part.card : ℝ) * Real.log (n : ℝ) *
          Real.log (2 * (n : ℝ) / (part.card : ℝ)) := by
      have h3 := (mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ 4 * lam ^ 2)).trans_eq (by
        rw [hlam_sq]; field_simp [hn_real.ne', hk_real.ne', hc₁.ne'] :
        4 * lam ^ 2 * ((part.card : ℝ) ^ 2 / (c₁ * (n : ℝ))) =
          4 * σ ^ 2 * (part.card : ℝ) * Real.log (n : ℝ) / c₁)
      exact (h3.trans (le_mul_of_one_le_right (by positivity) hone_le_log2n)).trans_eq (by ring)
    have hsum_all : ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤ C_mse * σ ^ 2 * (part.card : ℝ) *
        Real.log (n : ℝ) * Real.log (2 * (n : ℝ) / (part.card : ℝ)) := by
      dsimp [C_mse]; linarith
    exact (mul_le_mul_of_nonneg_left hsum_all (by positivity)).trans_eq (by ring)

/-- Unconditional non-degenerate joint-hypothesis witness for `IsPiecewisePolyPartition` and
`thm_fast_repaired` at `n = 4`, `k = 2`, `r = 1`, `c = 1`, `c₁ = 1`, and `σ = 1` under
`stdGaussian`, using a discontinuous piecewise-linear signal `θstar ≠ 0` on
`part = {Finset.Icc 0 1, Finset.Icc 2 3}`. -/
theorem thm_fast_repaired_nondegenerate_witness :
    let part : Finset (Finset (Fin 4)) := {Finset.Icc 0 1, Finset.Icc 2 3}
    let θstar : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 (fun i : Fin 4 ↦ if i.val < 2 then (i.val + 1 : ℝ) else 0)
    let P : Measure (EuclideanSpace ℝ (Fin 4)) := stdGaussian (EuclideanSpace ℝ (Fin 4))
    let eps : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ := fun t x ↦ x t
    θstar ≠ 0 ∧
    θstar ∉ polyOnInterval 4 1 Finset.univ ∧
    part.card = 2 ∧
    IsPiecewisePolyPartition 4 1 part θstar ∧
    (∀ J ∈ part, (1 : ℝ) * (4 : ℝ) / (2 : ℝ) ≤ (J.card : ℝ)) ∧
    iIndepFun eps P ∧
    (∀ t : Fin 4,
      HasSubgaussianMGF (eps t) (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg (1 : ℝ))) P) ∧
    ∃ C_lam > 0, ∃ C_l1 > 0, ∃ C_mse > 0,
      let lam := C_lam * Real.sqrt ((4 : ℝ) * (1 : ℝ) ^ 2 * Real.log (4 : ℝ) / (2 : ℝ))
      0 < lam ∧
      (∀ x : EuclideanSpace ℝ (Fin 4),
        ∃ θhat : EuclideanSpace ℝ (Fin 4), IsMinmaxTrendFilter 1 lam (θstar + x) θhat) ∧
      0 < 1 - (4 : ℝ) ^ (-(1 : ℝ)) ∧
      1 - (4 : ℝ) ^ (-(1 : ℝ)) ≤
        P.real {x : EuclideanSpace ℝ (Fin 4) |
          ∀ θhat : EuclideanSpace ℝ (Fin 4),
            IsMinmaxTrendFilter 1 lam (θstar + x) θhat →
            (1 / (4 : ℝ)) * ∑ i : Fin 4, |θhat i - θstar i| ≤
              C_l1 * (1 : ℝ) * Real.sqrt ((2 : ℝ) * Real.log (4 : ℝ) / (4 : ℝ)) ∧
            (1 / (4 : ℝ)) * ∑ i : Fin 4, (θhat i - θstar i) ^ 2 ≤
              C_mse * (1 : ℝ) ^ 2 * ((2 : ℝ) / (4 : ℝ)) * Real.log (4 : ℝ) *
                Real.log (2 * (4 : ℝ) / (2 : ℝ))} := by
  intro part θstar P eps
  have hk : part.card = 2 := by decide
  have hθne : θstar ≠ 0 := by
    intro h0
    have h := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h0
    simp [θstar] at h
  have hθ_not_poly : θstar ∉ polyOnInterval 4 1 Finset.univ := by
    intro hmem
    rw [polyOnInterval_def] at hmem
    obtain ⟨c, hc⟩ := exists_coeffs_span_range _ hmem
    have eval_at (i : Fin 4) :
        θstar i = c 0 * 1 + c 1 * ((i.val + 1 : ℕ) : ℝ) := by
      have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z i) hc
      simpa [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        intervalMonomialVec_apply] using hi
    have h0 := eval_at 0
    have h1 := eval_at 1
    have h2 := eval_at 2
    simp only [θstar, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] at h0 h1 h2
    norm_num at h0 h1 h2
    linarith
  have hpart : IsPiecewisePolyPartition 4 1 part θstar := by
    refine ⟨(isIntervalPartition_iff 4 part).mpr ⟨?_, ?_, by decide⟩, ?_⟩
    · intro J hJ
      dsimp [part] at hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ'
      · exact Icc_mem_discreteIntervals (by decide)
      · rw [Finset.mem_singleton.mp hJ']
        exact Icc_mem_discreteIntervals (by decide)
    · intro J₁ h₁ J₂ h₂ hne
      dsimp [part] at h₁ h₂
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne
    · intro J hJ
      dsimp [part] at hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ'
      · refine ⟨intervalMonomialVec 4 (Finset.Icc 0 1) 1, ?_, fun j hj ↦ ?_⟩
        · rw [polyOnInterval_def]
          exact Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
        · have hj_le : j.val ≤ 1 := (Finset.mem_Icc.mp hj).2
          simp [θstar, intervalMonomialVec_apply, hj, show j.val < 2 by omega]
      · rw [Finset.mem_singleton.mp hJ']
        refine ⟨0, zero_mem _, fun j hj ↦ ?_⟩
        have hj_ge : 2 ≤ j.val := (Finset.mem_Icc.mp hj).1
        simp [θstar, show ¬ j.val < 2 by omega]
  have hminlen : ∀ J ∈ part, (1 : ℝ) * (4 : ℝ) / (2 : ℝ) ≤ (J.card : ℝ) := by
    intro J hJ
    dsimp [part] at hJ
    rcases Finset.mem_insert.mp hJ with rfl | hJ'
    · have hcard : (Finset.Icc (0 : Fin 4) 1).card = 2 := by decide
      rw [hcard]; norm_num
    · rw [Finset.mem_singleton.mp hJ']
      have hcard : (Finset.Icc (2 : Fin 4) 3).card = 2 := by decide
      rw [hcard]; norm_num
  have hindep : iIndepFun eps P := stdGaussian_coord_iIndepFun 4
  have hsub : ∀ t : Fin 4,
      HasSubgaussianMGF (eps t) (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg (1 : ℝ))) P :=
    stdGaussian_coord_hasSubgaussianMGF
  obtain ⟨C_lam, hClam, C_l1, hCl1, hfor⟩ := thm_fast_repaired 1 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨C_mse, hCmse, hbound⟩ := hfor (c₁ := 1) one_pos
  refine ⟨hθne, hθ_not_poly, hk, hpart, hminlen, hindep, hsub, C_lam, hClam, C_l1, hCl1,
    C_mse, hCmse, ?_⟩
  let lam := C_lam * Real.sqrt ((4 : ℝ) * (1 : ℝ) ^ 2 * Real.log (4 : ℝ) / (2 : ℝ))
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hprob_pos : 0 < 1 - (4 : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]; norm_num
  refine ⟨hlam, fun x ↦ exists_isMinmaxTrendFilter hlam.le (θstar + x), hprob_pos, ?_⟩
  have hb := hbound (n := 4) (by norm_num) (σ := 1) zero_le_one θstar hpart hindep hsub
  have hk_real : (part.card : ℝ) = 2 := by exact_mod_cast hk
  refine hb.trans (measureReal_mono (fun x hx θhat hhat ↦ ?_) (measure_ne_top P _))
  obtain ⟨hl1, hmse⟩ := hx θhat (by simpa [hk_real] using hhat)
  exact ⟨by simpa [hk_real] using hl1,
    by simpa [hk_real] using hmse (by simpa [hk_real] using hminlen)⟩

end FastRate

end Papers.arxiv_2410_03041

end
