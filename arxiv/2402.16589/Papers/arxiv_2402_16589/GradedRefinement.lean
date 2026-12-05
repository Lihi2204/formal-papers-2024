module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import Papers.arxiv_2402_16589.GradedMeshes

/-!
# Two-Parameter Graded Spline and NURBS Refinement on the Slit Unit Disk

Formalization of the two-parameter `(J₁, J₂, μ)` radial-and-angular spline and NURBS refinement
scheme from Section 4.4.1 of Thomas Apel and Philipp Zilk (`arXiv:2402.16589`), proving degree-`1`
and degree-`2` Marsden identities, explicit quarterwise quadratic blossom refinement of the coarse
angular B-spline basis onto `uniformAngularKnot J₂` (`4 ∣ J₂`, `1 ≤ J₂`), positive refined NURBS
weights and control points, exact invariance of `diskWeightFn` and `diskParam`, and nested spline
and NURBS approximation spaces `S_{p⁰} ⊆ S_p` and `N_{p⁰} ⊆ N_p`.

## Main declarations

* Marsden identities & univariate radial refinement: `sum_knot_mul_clampedBasis_one_eq`,
  `sum_blossom_mul_clampedBasis_two_eq`, `gradedRadialBasis`, `radialRefCoeff`,
  `radialBSpline_eq_sum_gradedRadialBasis`, `radialBSpline_mem_gradedRefSpace`.
* Univariate angular quadratic refinement: `uniformAngularBasis`, `uniformAngularBasis_four_eq`,
  `sum_uniformAngularBasis_eq_one`, `angQuarter`, `quarterBlossomCoeff`, `angRefCoeff`,
  `angRefCoeff_nonneg`, `sum_angRefCoeff_eq_one`, `angRefCoeff_four_eq`,
  `uniformAngularBasis_eq_zero_of_not_quarter`, `angularBSpline_eq_sum_uniformAngularBasis`,
  `angularBSpline_mem_uniformRefSpace`.
* Bivariate graded disk refinement: `gradedDiskBSplineBasis`, `uniformAngularWeights`,
  `uniformAngularWeights_bounds`, `gradedDiskWeights`, `gradedDiskNURBSBasis`,
  `uniformAngularControlPoints`, `gradedDiskControlPoints`,
  `gradedRefinement_preserves_spaces_and_diskParam`, `gradedDisk_coarse_reduction`.

## Source correspondence

`2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`):
* Section 3.1.3 (`\label{eq: refined spline spaces}`, `\label{eq: refined NURBS spaces}`) and
  Section 4.4.1 (`\label{eq: uniform refinement knot vector 1}`,
  `\label{eq: knot vector graded mesh refinement}`, lines 1123–1169).
-/

public section

open Filter Function Set Topology

namespace Papers.arxiv_2402_16589

/-! ### 1. Marsden Identities and Degree-1 Radial Refinement -/

/-- **Degree-`1` Marsden identity**: `∑ i, k (i + 1) * clampedBasis k 1 J₁ i x = x` on
`[k 1, k (J₁ + 1)] = [0, 1]`. -/
theorem sum_knot_mul_clampedBasis_one_eq {k : ℕ → ℝ} (hk : Monotone k) {J₁ : ℕ}
    (hk0 : k 0 = 0) (hk1 : k 1 = 0) (hkJ : k (J₁ + 1) = 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∑ i : Fin (J₁ + 1), k (i.1 + 1) * BSpline.clampedBasis k 1 J₁ i.1 x = x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hk_lt : k 1 < k (J₁ + 1) := by rw [hk1, hkJ]; exact zero_lt_one
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ k (i + 1) * BSpline.clampedBasis k 1 J₁ i 1) (J₁ + 1),
      ← hkJ]; simp_rw [BSpline.clampedBasis_right hk_lt]
    rw [Finset.sum_eq_single J₁ (fun j _ hj ↦ by simp [hj])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self J₁)) hnot)]; simp [hkJ]
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ k (i + 1) * BSpline.clampedBasis k 1 J₁ i x) (J₁ + 1),
      Finset.sum_congr rfl fun i _ ↦ by
        rw [BSpline.clampedBasis_eq_basis_of_lt k 1 J₁ i (hkJ ▸ hlt)]]
    simp_rw [BSpline.basis_succ_apply, mul_add]; rw [Finset.sum_add_distrib,
      Finset.sum_range_succ', hk1, zero_mul, add_zero, Finset.sum_range_succ,
      BSpline.basis_eq_zero_of_lt hk (hkJ ▸ hlt), mul_zero, ite_self, mul_zero, add_zero,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ ?_, ← Finset.mul_sum]
    · have hsum0 := BSpline.sum_basis_eq_one hk (Nat.zero_le J₁) (x := x) ⟨hk0 ▸ hx.1, hkJ ▸ hlt⟩
      rw [Finset.sum_range_succ', BSpline.basis_eq_zero_of_eq (p := 0) (i := 0) hk
        (hk0.trans hk1.symm) x, add_zero] at hsum0; rw [hsum0, mul_one]
    · by_cases heq : k (j + 2) = k (j + 1)
      · simp [heq, BSpline.basis_eq_zero_of_eq (p := 0) (i := j + 1) hk heq.symm x]
      · simp only [heq, ↓reduceIte]; field_simp [sub_ne_zero.mpr heq]; ring

private lemma sum_basis_two_to_one {k : ℕ → ℝ} (hk : Monotone k) {n : ℕ}
    (hk02 : k 0 = k 2) {x : ℝ} (hx : x ∈ Ico (k 2) (k (n + 1))) (c d : ℕ → ℝ)
    (hcd : ∀ j, 1 ≤ j → j ≤ n → k (j + 2) ≠ k j →
      c j * (x - k j) + c (j - 1) * (k (j + 2) - x) = d j * (k (j + 2) - k j)) :
    ∑ j ∈ Finset.range (n + 1), c j * BSpline.basis k 2 j x =
      ∑ j ∈ Finset.range n, d (j + 1) * BSpline.basis k 1 (j + 1) x := by
  have hstep : ∀ j, BSpline.basis k 2 j x =
      (if k (j + 2) = k j then 0 else ((x - k j) / (k (j + 2) - k j)) * BSpline.basis k 1 j x) +
      (if k (j + 3) = k (j + 1) then 0 else
        ((k (j + 3) - x) / (k (j + 3) - k (j + 1))) * BSpline.basis k 1 (j + 1) x) :=
    fun j ↦ BSpline.basis_succ_apply k 1 j x
  simp_rw [hstep, mul_add]; rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (n + 1), c j *
      (if k (j + 2) = k j then 0 else ((x - k j) / (k (j + 2) - k j)) * BSpline.basis k 1 j x) =
      ∑ j ∈ Finset.range n, c (j + 1) * (if k (j + 3) = k (j + 1) then 0 else
        ((x - k (j + 1)) / (k (j + 3) - k (j + 1))) * BSpline.basis k 1 (j + 1) x) := by
    rw [Finset.sum_range_succ', BSpline.basis_eq_zero_of_eq hk hk02 x]
    simp [Nat.add_assoc]
  have h2 : ∑ j ∈ Finset.range (n + 1), c j *
      (if k (j + 3) = k (j + 1) then 0 else
        ((k (j + 3) - x) / (k (j + 3) - k (j + 1))) * BSpline.basis k 1 (j + 1) x) =
      ∑ j ∈ Finset.range n, c j * (if k (j + 3) = k (j + 1) then 0 else
        ((k (j + 3) - x) / (k (j + 3) - k (j + 1))) * BSpline.basis k 1 (j + 1) x) := by
    rw [Finset.sum_range_succ, BSpline.basis_eq_zero_of_lt hk hx.2]; simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  by_cases heq : k (j + 3) = k (j + 1)
  · simp [heq,
      BSpline.basis_eq_zero_of_eq (p := 1) (i := j + 1) hk heq.symm x]
  · simp only [heq, ↓reduceIte]
    have hd : c (j + 1) * (x - k (j + 1)) + c j * (k (j + 3) - x) =
        d (j + 1) * (k (j + 3) - k (j + 1)) := hcd (j + 1) (by omega) (by omega) heq
    have hne : k (j + 3) - k (j + 1) ≠ 0 := sub_ne_zero.mpr heq
    calc
      c (j + 1) * (((x - k (j + 1)) / (k (j + 3) - k (j + 1))) * BSpline.basis k 1 (j + 1) x) +
          c j * (((k (j + 3) - x) / (k (j + 3) - k (j + 1))) * BSpline.basis k 1 (j + 1) x)
          = ((c (j + 1) * (x - k (j + 1)) + c j * (k (j + 3) - x)) /
              (k (j + 3) - k (j + 1))) * BSpline.basis k 1 (j + 1) x := by ring
      _ = ((d (j + 1) * (k (j + 3) - k (j + 1))) / (k (j + 3) - k (j + 1))) *
            BSpline.basis k 1 (j + 1) x := by rw [hd]
      _ = d (j + 1) * BSpline.basis k 1 (j + 1) x := by rw [mul_div_cancel_right₀ _ hne]

private lemma sum_basis_one_to_zero {k : ℕ → ℝ} (hk : Monotone k) {n : ℕ} (hn : 2 ≤ n)
    (hk0 : k 0 = k 1) (hk1 : k 1 = k 2) {x : ℝ} (hx : x ∈ Ico (k 2) (k (n + 1)))
    (d : ℕ → ℝ) (e : ℝ) (hde : ∀ j, 2 ≤ j → j ≤ n → k (j + 1) ≠ k j →
      d j * (x - k j) + d (j - 1) * (k (j + 1) - x) = e * (k (j + 1) - k j)) :
    ∑ j ∈ Finset.range n, d (j + 1) * BSpline.basis k 1 (j + 1) x = e := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hstep : ∀ j, BSpline.basis k 1 j x =
      (if k (j + 1) = k j then 0 else ((x - k j) / (k (j + 1) - k j)) * BSpline.basis k 0 j x) +
      (if k (j + 2) = k (j + 1) then 0 else
        ((k (j + 2) - x) / (k (j + 2) - k (j + 1))) * BSpline.basis k 0 (j + 1) x) :=
    fun j ↦ BSpline.basis_succ_apply k 0 j x
  simp_rw [hstep, mul_add]; rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (m + 1), d (j + 1) *
      (if k (j + 2) = k (j + 1) then 0 else
        ((x - k (j + 1)) / (k (j + 2) - k (j + 1))) * BSpline.basis k 0 (j + 1) x) =
      ∑ j ∈ Finset.range m, d (j + 2) * (if k (j + 3) = k (j + 2) then 0 else
        ((x - k (j + 2)) / (k (j + 3) - k (j + 2))) * BSpline.basis k 0 (j + 2) x) := by
    rw [Finset.sum_range_succ', BSpline.basis_eq_zero_of_eq (p := 0) (i := 1) hk hk1 x]
    simp [Nat.add_assoc]
  have h2 : ∑ j ∈ Finset.range (m + 1), d (j + 1) *
      (if k (j + 3) = k (j + 2) then 0 else
        ((k (j + 3) - x) / (k (j + 3) - k (j + 2))) * BSpline.basis k 0 (j + 2) x) =
      ∑ j ∈ Finset.range m, d (j + 1) * (if k (j + 3) = k (j + 2) then 0 else
        ((k (j + 3) - x) / (k (j + 3) - k (j + 2))) * BSpline.basis k 0 (j + 2) x) := by
    rw [Finset.sum_range_succ, BSpline.basis_eq_zero_of_lt hk hx.2]; simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hterm : ∑ j ∈ Finset.range m,
      (d (j + 2) * (if k (j + 3) = k (j + 2) then 0 else
        ((x - k (j + 2)) / (k (j + 3) - k (j + 2))) * BSpline.basis k 0 (j + 2) x) +
      d (j + 1) * (if k (j + 3) = k (j + 2) then 0 else
        ((k (j + 3) - x) / (k (j + 3) - k (j + 2))) * BSpline.basis k 0 (j + 2) x)) =
      ∑ j ∈ Finset.range m, e * BSpline.basis k 0 (j + 2) x := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    by_cases heq : k (j + 3) = k (j + 2)
    · simp [heq, BSpline.basis_eq_zero_of_eq (p := 0) (i := j + 2) hk heq.symm x]
    · simp only [heq, ↓reduceIte]
      have he : d (j + 2) * (x - k (j + 2)) + d (j + 1) * (k (j + 3) - x) =
          e * (k (j + 3) - k (j + 2)) := hde (j + 2) (by omega) (by omega) heq
      have hne : k (j + 3) - k (j + 2) ≠ 0 := sub_ne_zero.mpr heq
      calc
        d (j + 2) * (((x - k (j + 2)) / (k (j + 3) - k (j + 2))) * BSpline.basis k 0 (j + 2) x) +
            d (j + 1) * (((k (j + 3) - x) / (k (j + 3) - k (j + 2))) *
              BSpline.basis k 0 (j + 2) x)
            = ((d (j + 2) * (x - k (j + 2)) + d (j + 1) * (k (j + 3) - x)) /
                (k (j + 3) - k (j + 2))) * BSpline.basis k 0 (j + 2) x := by ring
        _ = ((e * (k (j + 3) - k (j + 2))) / (k (j + 3) - k (j + 2))) *
              BSpline.basis k 0 (j + 2) x := by rw [he]
        _ = e * BSpline.basis k 0 (j + 2) x := by rw [mul_div_cancel_right₀ _ hne]
  have hsum0 := BSpline.sum_basis_eq_one hk (Nat.zero_le (m + 1))
    ⟨(hk0.trans hk1).symm ▸ hx.1, hx.2⟩
  rw [Finset.sum_range_succ', BSpline.basis_eq_zero_of_eq (p := 0) (i := 0) hk hk0 x, add_zero,
    Finset.sum_range_succ', BSpline.basis_eq_zero_of_eq (p := 0) (i := 1) hk hk1 x,
    add_zero] at hsum0
  rw [hterm, ← Finset.mul_sum, hsum0, mul_one]

/-- **Degree-`2` Marsden identity (blossom form)**: for any monotone knot sequence `k` clamped on
the support interval (`k 0 = k 1 = k 2`, `k (n + 1) = k (n + 2)`, `k 2 < k (n + 1)`), every
quadratic polynomial `A₂ x² + A₁ x + A₀` on `[k 2, k (n + 1)]` is exactly reproduced by evaluating
its symmetric blossom at `(k (j + 1), k (j + 2))`. -/
theorem sum_blossom_mul_clampedBasis_two_eq {k : ℕ → ℝ} (hk : Monotone k) {n : ℕ}
    (hn : 2 ≤ n) (hk0 : k 0 = k 1) (hk1 : k 1 = k 2) (hkn1 : k (n + 1) = k (n + 2))
    (hklt : k 2 < k (n + 1)) (A₂ A₁ A₀ : ℝ) {x : ℝ} (hx : x ∈ Icc (k 2) (k (n + 1))) :
    ∑ j : Fin (n + 1),
      (A₂ * (k (j.1 + 1) * k (j.1 + 2)) + A₁ * ((k (j.1 + 1) + k (j.1 + 2)) / 2) + A₀) *
        BSpline.clampedBasis k 2 n j.1 x = A₂ * x ^ 2 + A₁ * x + A₀ := by
  have hsum_one : ∑ j : Fin (n + 1), BSpline.clampedBasis k 2 n j.1 x = 1 :=
    BSpline.sum_clampedBasis_fin_eq_one hk hn hklt hx
  have hmon : (∑ j : Fin (n + 1), ((k (j.1 + 1) + k (j.1 + 2)) / 2) *
        BSpline.clampedBasis k 2 n j.1 x = x) ∧
      (∑ j : Fin (n + 1), (k (j.1 + 1) * k (j.1 + 2)) *
        BSpline.clampedBasis k 2 n j.1 x = x ^ 2) := by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · simp_rw [BSpline.clampedBasis_right hklt]
      constructor
      · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩
          (fun j _ hj ↦ by simp [Fin.val_ne_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [hkn1.symm]
      · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩
          (fun j _ hj ↦ by simp [Fin.val_ne_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [hkn1.symm]; ring
    · have hc : ∀ j : Fin (n + 1), BSpline.clampedBasis k 2 n j.1 x = BSpline.basis k 2 j.1 x :=
        fun j ↦ BSpline.clampedBasis_eq_basis_of_lt k 2 n j.1 hlt
      simp_rw [hc]
      constructor
      · rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((k (j + 1) + k (j + 2)) / 2) *
            BSpline.basis k 2 j x) (n + 1),
          sum_basis_two_to_one hk (hk0.trans hk1) ⟨hx.1, hlt⟩
            (fun j ↦ (k (j + 1) + k (j + 2)) / 2) (fun j ↦ (x + k (j + 1)) / 2)
            (fun j hj _ _ ↦ by
              rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]; ring)]
        exact sum_basis_one_to_zero hk hn hk0 hk1 ⟨hx.1, hlt⟩
          (fun j ↦ (x + k (j + 1)) / 2) x
          (fun j hj _ _ ↦ by rw [show j - 1 + 1 = j by omega]; ring)
      · rw [Fin.sum_univ_eq_sum_range (fun j ↦ (k (j + 1) * k (j + 2)) *
            BSpline.basis k 2 j x) (n + 1),
          sum_basis_two_to_one hk (hk0.trans hk1) ⟨hx.1, hlt⟩
            (fun j ↦ k (j + 1) * k (j + 2)) (fun j ↦ k (j + 1) * x)
            (fun j hj _ _ ↦ by
              rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]; ring)]
        exact sum_basis_one_to_zero hk hn hk0 hk1 ⟨hx.1, hlt⟩
          (fun j ↦ k (j + 1) * x) (x ^ 2)
          (fun j hj _ _ ↦ by rw [show j - 1 + 1 = j by omega]; ring)
  calc
    ∑ j : Fin (n + 1),
        (A₂ * (k (j.1 + 1) * k (j.1 + 2)) + A₁ * ((k (j.1 + 1) + k (j.1 + 2)) / 2) + A₀) *
          BSpline.clampedBasis k 2 n j.1 x
        = A₂ * (∑ j : Fin (n + 1), (k (j.1 + 1) * k (j.1 + 2)) *
              BSpline.clampedBasis k 2 n j.1 x) +
          A₁ * (∑ j : Fin (n + 1), ((k (j.1 + 1) + k (j.1 + 2)) / 2) *
              BSpline.clampedBasis k 2 n j.1 x) +
          A₀ * (∑ j : Fin (n + 1), BSpline.clampedBasis k 2 n j.1 x) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    _ = A₂ * x ^ 2 + A₁ * x + A₀ := by rw [hmon.1, hmon.2, hsum_one, mul_one]

/-- Graded degree-`1` univariate radial B-spline basis function on `gradedRadialKnot J₁ μ`. -/
noncomputable def gradedRadialBasis (J₁ : ℕ) (μ : ℝ) (i : Fin (J₁ + 1)) (ζ₁ : ℝ) : ℝ :=
  BSpline.clampedBasis (gradedRadialKnot J₁ μ) 1 J₁ i.1 ζ₁
@[simp, grind =] theorem gradedRadialBasis_apply (J₁ : ℕ) (μ : ℝ) (i : Fin (J₁ + 1))
    (ζ₁ : ℝ) : gradedRadialBasis J₁ μ i ζ₁ =
      BSpline.clampedBasis (gradedRadialKnot J₁ μ) 1 J₁ i.1 ζ₁ := by rfl

/-- Coarse-to-graded degree-`1` radial refinement coefficient `radialRefCoeff J₁ μ i₁ j₁`. -/
noncomputable def radialRefCoeff (J₁ : ℕ) (μ : ℝ) (i₁ : Fin 2) (j₁ : Fin (J₁ + 1)) : ℝ :=
  if i₁.1 = 0 then 1 - gradedBreakpoint J₁ μ j₁.1 else gradedBreakpoint J₁ μ j₁.1
@[simp, grind =] theorem radialRefCoeff_apply (J₁ : ℕ) (μ : ℝ) (i₁ : Fin 2)
    (j₁ : Fin (J₁ + 1)) : radialRefCoeff J₁ μ i₁ j₁ =
      if i₁.1 = 0 then 1 - gradedBreakpoint J₁ μ j₁.1 else gradedBreakpoint J₁ μ j₁.1 := by rfl

private lemma gradedRadialKnot_eval_interior {J₁ : ℕ} (hJ₁ : 1 ≤ J₁) {μ : ℝ} (hμ : 0 < μ)
    (i : Fin (J₁ + 1)) : gradedRadialKnot J₁ μ (i.1 + 1) = gradedBreakpoint J₁ μ i.1 := by
  rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
  · rw [← hi0, gradedBreakpoint_zero hμ]; simp [gradedRadialKnot_apply]
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with hiJ | hilt
    · rw [hiJ, gradedBreakpoint_self hJ₁ μ]; simp [show ¬ J₁ + 1 ≤ 1 by omega]
    · simp [gradedRadialKnot_apply, show ¬ i.1 + 1 ≤ 1 by omega, show ¬ J₁ + 1 ≤ i.1 + 1 by omega]

/-- Partition of unity and exact coarse-to-graded linear B-spline refinement on `[0, 1]`. -/
theorem radialBSpline_eq_sum_gradedRadialBasis {J₁ : ℕ} (hJ₁ : 1 ≤ J₁) {μ : ℝ} (hμ : 0 < μ)
    {ζ₁ : ℝ} (hζ₁ : ζ₁ ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin (J₁ + 1), gradedRadialBasis J₁ μ i ζ₁ = 1) ∧
      ∀ i₁ : Fin 2, radialBSpline i₁ ζ₁ =
        ∑ j₁ : Fin (J₁ + 1), radialRefCoeff J₁ μ i₁ j₁ * gradedRadialBasis J₁ μ j₁ ζ₁ := by
  have hk1 : gradedRadialKnot J₁ μ 1 = 0 := by simp
  have hkJ : gradedRadialKnot J₁ μ (J₁ + 1) = 1 := by simp [show ¬ J₁ + 1 ≤ 1 by omega]
  have hsum : ∑ i : Fin (J₁ + 1), gradedRadialBasis J₁ μ i ζ₁ = 1 := by
    simp_rw [gradedRadialBasis_apply]
    exact BSpline.sum_clampedBasis_fin_eq_one (monotone_gradedRadialKnot hJ₁ hμ) hJ₁
      (by rw [hk1, hkJ]; exact zero_lt_one) (by rwa [hk1, hkJ])
  have hmars : ∑ i : Fin (J₁ + 1), gradedBreakpoint J₁ μ i.1 * gradedRadialBasis J₁ μ i ζ₁ =
      ζ₁ := (Finset.sum_congr rfl fun i _ ↦ by
    rw [← gradedRadialKnot_eval_interior hJ₁ hμ i, gradedRadialBasis_apply]).trans
    (sum_knot_mul_clampedBasis_one_eq (monotone_gradedRadialKnot hJ₁ hμ) (by simp) hk1 hkJ hζ₁)
  refine ⟨hsum, fun i₁ ↦ ?_⟩
  fin_cases i₁
  · change radialBSpline 0 ζ₁ =
      ∑ j₁ : Fin (J₁ + 1), radialRefCoeff J₁ μ 0 j₁ * gradedRadialBasis J₁ μ j₁ ζ₁
    have h0 : ∀ j₁, radialRefCoeff J₁ μ 0 j₁ = 1 - gradedBreakpoint J₁ μ j₁.1 :=
      fun _ ↦ by rw [radialRefCoeff_apply]; simp
    simp_rw [h0, sub_mul, Finset.sum_sub_distrib, one_mul]
    rw [radialBSpline_zero_eq hζ₁, hsum, hmars]
  · change radialBSpline 1 ζ₁ =
      ∑ j₁ : Fin (J₁ + 1), radialRefCoeff J₁ μ 1 j₁ * gradedRadialBasis J₁ μ j₁ ζ₁
    have h1 : ∀ j₁, radialRefCoeff J₁ μ 1 j₁ = gradedBreakpoint J₁ μ j₁.1 :=
      fun _ ↦ by rw [radialRefCoeff_apply]; simp
    simp_rw [h1]
    rw [radialBSpline_one_eq hζ₁, hmars]

/-- Every coarse radial B-spline `radialBSpline i₁` on `[0, 1]` lies in the graded linear span. -/
theorem radialBSpline_mem_gradedRefSpace {J₁ : ℕ} (hJ₁ : 1 ≤ J₁) {μ : ℝ} (hμ : 0 < μ)
    (i₁ : Fin 2) : (fun x : Icc (0 : ℝ) 1 ↦ radialBSpline i₁ x.1) ∈
      Isoparametric.refSpace (fun j (x : Icc (0 : ℝ) 1) ↦ gradedRadialBasis J₁ μ j x.1) :=
  Isoparametric.mem_refSpace_of_eq_sum (fun j (x : Icc (0 : ℝ) 1) ↦ gradedRadialBasis J₁ μ j x.1)
    (radialRefCoeff J₁ μ i₁) fun x ↦ (radialBSpline_eq_sum_gradedRadialBasis hJ₁ hμ x.2).2 i₁

/-! ### 2. Uniform Quadratic Angular Refinement onto `uniformAngularKnot J₂` -/

/-- Uniformly refined degree-`2` univariate angular B-spline basis function on
`uniformAngularKnot J₂`. -/
noncomputable def uniformAngularBasis (J₂ : ℕ) (j₂ : Fin (J₂ + 5)) (ζ₂ : ℝ) : ℝ :=
  BSpline.clampedBasis (uniformAngularKnot J₂) 2 (J₂ + 4) j₂.1 ζ₂
@[simp, grind =] theorem uniformAngularBasis_apply (J₂ : ℕ) (j₂ : Fin (J₂ + 5)) (ζ₂ : ℝ) :
    uniformAngularBasis J₂ j₂ ζ₂ =
      BSpline.clampedBasis (uniformAngularKnot J₂) 2 (J₂ + 4) j₂.1 ζ₂ := by rfl

/-- Reduction of `uniformAngularBasis 4` to `angularBSpline`. -/
theorem uniformAngularBasis_four_eq (j₂ : Fin 9) (ζ₂ : ℝ) :
    uniformAngularBasis 4 j₂ ζ₂ = angularBSpline j₂ ζ₂ := by
  rw [uniformAngularBasis_apply, uniformAngularKnot_four_eq_coarseKnot2, angularBSpline_apply]

/-- Global nonnegativity of `uniformAngularBasis J₂` on `ℝ`. -/
theorem uniformAngularBasis_nonneg (J₂ : ℕ) (j₂ : Fin (J₂ + 5)) (ζ₂ : ℝ) :
    0 ≤ uniformAngularBasis J₂ j₂ ζ₂ :=
  BSpline.clampedBasis_nonneg (monotone_uniformAngularKnot J₂) 2 (J₂ + 4) j₂.1 ζ₂

/-- Partition of unity `∑ j₂, uniformAngularBasis J₂ j₂ ζ₂ = 1` on `[0, 1]` when `4 ∣ J₂`,
`1 ≤ J₂`. -/
theorem sum_uniformAngularBasis_eq_one {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂)
    {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Icc (0 : ℝ) 1) :
    ∑ j₂ : Fin (J₂ + 5), uniformAngularBasis J₂ j₂ ζ₂ = 1 := by
  have hm := uniformAngularKnot_multiplicities hdiv hJ₂
  have hk2 : uniformAngularKnot J₂ 2 = 0 := hm.1 2 le_rfl
  have hkJ : uniformAngularKnot J₂ (J₂ + 5) = 1 := hm.2.2.2.1 (J₂ + 5) le_rfl
  simp_rw [uniformAngularBasis_apply]
  exact BSpline.sum_clampedBasis_fin_eq_one (monotone_uniformAngularKnot J₂) (by omega)
    (by rw [hk2, hkJ]; exact zero_lt_one) (by rwa [hk2, hkJ])

/-- Quarter index `q ∈ {0, 1, 2, 3}` containing the support of `uniformAngularBasis J₂ j₂`. -/
def angQuarter (J₂ : ℕ) (j₂ : Fin (J₂ + 5)) : Fin 4 :=
  ⟨min (j₂.1 / (J₂ / 4 + 1)) 3, by omega⟩
@[simp, grind =] theorem angQuarter_apply (J₂ : ℕ) (j₂ : Fin (J₂ + 5)) :
    angQuarter J₂ j₂ = ⟨min (j₂.1 / (J₂ / 4 + 1)) 3, by omega⟩ := by rfl

/-- Symmetric degree-`2` Bernstein blossom on `[q / 4, (q + 1) / 4]` for coarse angular B-spline
`angularBSpline i₂` evaluated at knot pair `(u, v)`. -/
noncomputable def quarterBlossomCoeff (q : Fin 4) (i₂ : Fin 9) (u v : ℝ) : ℝ :=
  if i₂.1 = 2 * q.1 then (1 - (4 * u - (q : ℝ))) * (1 - (4 * v - (q : ℝ)))
  else if i₂.1 = 2 * q.1 + 1 then
    (4 * u - (q : ℝ)) * (1 - (4 * v - (q : ℝ))) + (1 - (4 * u - (q : ℝ))) * (4 * v - (q : ℝ))
  else if i₂.1 = 2 * q.1 + 2 then (4 * u - (q : ℝ)) * (4 * v - (q : ℝ))
  else 0
@[simp, grind =] theorem quarterBlossomCoeff_apply (q : Fin 4) (i₂ : Fin 9) (u v : ℝ) :
    quarterBlossomCoeff q i₂ u v =
      if i₂.1 = 2 * q.1 then (1 - (4 * u - (q : ℝ))) * (1 - (4 * v - (q : ℝ)))
      else if i₂.1 = 2 * q.1 + 1 then
        (4 * u - (q : ℝ)) * (1 - (4 * v - (q : ℝ))) + (1 - (4 * u - (q : ℝ))) * (4 * v - (q : ℝ))
      else if i₂.1 = 2 * q.1 + 2 then (4 * u - (q : ℝ)) * (4 * v - (q : ℝ))
      else 0 := by rfl

/-- Coarse-to-uniform quadratic angular B-spline refinement coefficient `angRefCoeff J₂ i₂ j₂`
expressing `angularBSpline i₂` in the basis `uniformAngularBasis J₂`. -/
noncomputable def angRefCoeff (J₂ : ℕ) (i₂ : Fin 9) (j₂ : Fin (J₂ + 5)) : ℝ :=
  quarterBlossomCoeff (angQuarter J₂ j₂) i₂
    (uniformAngularKnot J₂ (j₂.1 + 1)) (uniformAngularKnot J₂ (j₂.1 + 2))
@[simp, grind =] theorem angRefCoeff_apply (J₂ : ℕ) (i₂ : Fin 9) (j₂ : Fin (J₂ + 5)) :
    angRefCoeff J₂ i₂ j₂ = quarterBlossomCoeff (angQuarter J₂ j₂) i₂
      (uniformAngularKnot J₂ (j₂.1 + 1)) (uniformAngularKnot J₂ (j₂.1 + 2)) := by rfl

private lemma uniformAngularKnot_quarter_start {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂)
    (q : Fin 4) :
    uniformAngularKnot J₂ (q.1 * (J₂ / 4 + 1) + 1) = (q : ℝ) / 4 ∧
      uniformAngularKnot J₂ (q.1 * (J₂ / 4 + 1) + 2) = (q : ℝ) / 4 := by
  have hm := uniformAngularKnot_multiplicities hdiv hJ₂
  rcases q with ⟨q, hq⟩; dsimp only; interval_cases q
  · rw [zero_mul, zero_add, zero_add, hm.1 1 (by omega), hm.1 2 (by omega)]; norm_num
  · exact ⟨(hm.2.2.2.2.1 1 (by decide)).2.1, (hm.2.2.2.2.1 1 (by decide)).2.2.1⟩
  · exact ⟨(hm.2.2.2.2.1 2 (by decide)).2.1, (hm.2.2.2.2.1 2 (by decide)).2.2.1⟩
  · exact ⟨(hm.2.2.2.2.1 3 (by decide)).2.1, (hm.2.2.2.2.1 3 (by decide)).2.2.1⟩

private lemma uniformAngularKnot_quarter_end {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂) (q : Fin 4) :
    uniformAngularKnot J₂ ((q.1 + 1) * (J₂ / 4 + 1) + 1) = ((q : ℝ) + 1) / 4 ∧
      uniformAngularKnot J₂ ((q.1 + 1) * (J₂ / 4 + 1) + 2) = ((q : ℝ) + 1) / 4 := by
  have hm := uniformAngularKnot_multiplicities hdiv hJ₂; have hm4 := Nat.mul_div_cancel' hdiv
  rcases q with ⟨q, hq⟩; dsimp only; interval_cases q
  · have ha := (hm.2.2.2.2.1 1 (by decide)).2; norm_num at ha ⊢; exact ⟨ha.1, ha.2.1⟩
  · have ha := (hm.2.2.2.2.1 2 (by decide)).2; norm_num at ha ⊢; exact ⟨ha.1, ha.2.1⟩
  · have ha := (hm.2.2.2.2.1 3 (by decide)).2; norm_num at ha ⊢; exact ⟨ha.1, ha.2.1⟩
  · have h1 := hm.2.2.2.1 (4 * (J₂ / 4 + 1) + 1) (by omega)
    have h2 := hm.2.2.2.1 (4 * (J₂ / 4 + 1) + 2) (by omega)
    norm_num at h1 h2 ⊢; exact ⟨h1, h2⟩

private lemma uniformAngularKnot_pair_mem_quarter {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂)
    {q : Fin 4} {j₂ : ℕ} (hj_lo : q.1 * (J₂ / 4 + 1) ≤ j₂)
    (hj_hi : j₂ ≤ (q.1 + 1) * (J₂ / 4 + 1)) :
    uniformAngularKnot J₂ (j₂ + 1) ∈ Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) ∧
      uniformAngularKnot J₂ (j₂ + 2) ∈ Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) := by
  have hk := monotone_uniformAngularKnot J₂
  have hs := uniformAngularKnot_quarter_start hdiv hJ₂ q
  have he := uniformAngularKnot_quarter_end hdiv hJ₂ q
  have h1 := hk (by omega : q.1 * (J₂ / 4 + 1) + 1 ≤ j₂ + 1)
  have h2 := hk (by omega : j₂ + 1 ≤ j₂ + 2)
  have h3 := hk (by omega : j₂ + 2 ≤ (q.1 + 1) * (J₂ / 4 + 1) + 2)
  rw [hs.1] at h1; rw [he.2] at h3
  exact ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩

private lemma angQuarter_bounds {J₂ : ℕ} (hdiv : 4 ∣ J₂) (j₂ : Fin (J₂ + 5)) :
    (angQuarter J₂ j₂).1 * (J₂ / 4 + 1) ≤ j₂.1 ∧
      j₂.1 ≤ ((angQuarter J₂ j₂).1 + 1) * (J₂ / 4 + 1) := by
  have hm4 := Nat.mul_div_cancel' hdiv; have hd : 0 < J₂ / 4 + 1 := by omega
  have hj_lt := j₂.isLt
  by_cases htop : 4 * (J₂ / 4 + 1) ≤ j₂.1
  · have heq : j₂.1 = 4 * (J₂ / 4 + 1) := by omega
    have hq3 : angQuarter J₂ j₂ = 3 := by
      ext; simp only [angQuarter_apply, heq, Nat.mul_div_left 4 hd]; decide
    rw [hq3]; exact ⟨by omega, by omega⟩
  · have hdiv_lt : j₂.1 / (J₂ / 4 + 1) < 4 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    have hqv : (angQuarter J₂ j₂).1 = j₂.1 / (J₂ / 4 + 1) := by
      simp [angQuarter_apply]; omega
    rw [hqv]
    exact ⟨Nat.div_mul_le_self _ _, ((Nat.div_lt_iff_lt_mul hd).mp (lt_add_one _)).le⟩

/-- Quarter invariance: for any `j₂` belonging to quarter `q`, `angRefCoeff J₂ i₂ j₂` equals
the blossom on quarter `q`. -/
theorem angRefCoeff_eq_quarterBlossomCoeff {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂)
    (q : Fin 4) (i₂ : Fin 9) {j₂ : Fin (J₂ + 5)}
    (hj_lo : q.1 * (J₂ / 4 + 1) ≤ j₂.1) (hj_hi : j₂.1 ≤ (q.1 + 1) * (J₂ / 4 + 1)) :
    angRefCoeff J₂ i₂ j₂ = quarterBlossomCoeff q i₂
      (uniformAngularKnot J₂ (j₂.1 + 1)) (uniformAngularKnot J₂ (j₂.1 + 2)) := by
  have hm4 := Nat.mul_div_cancel' hdiv; have hd : 0 < J₂ / 4 + 1 := by omega
  rw [angRefCoeff_apply]
  by_cases hlt : j₂.1 < (q.1 + 1) * (J₂ / 4 + 1)
  · have hdiv_lo : q.1 ≤ j₂.1 / (J₂ / 4 + 1) := (Nat.le_div_iff_mul_le hd).mpr hj_lo
    have hdiv_hi : j₂.1 / (J₂ / 4 + 1) < q.1 + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hlt
    have hqeq : angQuarter J₂ j₂ = q := by ext; simp [angQuarter_apply]; omega
    rw [hqeq]
  · have hj_eq : j₂.1 = (q.1 + 1) * (J₂ / 4 + 1) := by omega
    have he := uniformAngularKnot_quarter_end hdiv hJ₂ q
    rcases q with ⟨q, hq⟩
    have hq_cases : q = 3 ∨ q ≤ 2 := by omega
    rcases hq_cases with rfl | hq2
    · have hq3 : angQuarter J₂ j₂ = ⟨3, hq⟩ := by
        ext; simp [angQuarter_apply, hj_eq, Nat.mul_div_left 4 hd]
      rw [hq3]
    · have hq1_lt : q + 1 < 4 := by omega
      let q' : Fin 4 := ⟨q + 1, hq1_lt⟩
      have hq' : angQuarter J₂ j₂ = q' := by
        ext; simp [angQuarter_apply, q', hj_eq, Nat.mul_div_left (q + 1) hd]; omega
      have hu1 : uniformAngularKnot J₂ (j₂.1 + 1) = (q' : ℝ) / 4 := by
        rw [hj_eq, he.1]; simp [q']
      have hv1 : uniformAngularKnot J₂ (j₂.1 + 2) = (q' : ℝ) / 4 := by
        rw [hj_eq, he.2]; simp [q']
      have hu2 : uniformAngularKnot J₂ (j₂.1 + 1) = ((q : ℝ) + 1) / 4 := by
        rw [hj_eq, he.1]
      have hv2 : uniformAngularKnot J₂ (j₂.1 + 2) = ((q : ℝ) + 1) / 4 := by
        rw [hj_eq, he.2]
      conv_lhs => rw [hq', hu1, hv1]
      conv_rhs => rw [hu2, hv2]
      simp only [quarterBlossomCoeff_apply, q']
      have hsub1 : 4 * ((↑(q + 1) : ℝ) / 4) - ((q + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
      have hsub2 : 4 * (((q : ℝ) + 1) / 4) - (q : ℝ) = 1 := by ring
      rw [hsub1, hsub2]
      split_ifs <;> first | omega | norm_num

/-- Global nonnegativity of `angRefCoeff J₂ i₂ j₂` when `4 ∣ J₂`, `1 ≤ J₂`. -/
theorem angRefCoeff_nonneg {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂) (i₂ : Fin 9)
    (j₂ : Fin (J₂ + 5)) : 0 ≤ angRefCoeff J₂ i₂ j₂ := by
  have hb := angQuarter_bounds hdiv j₂
  have hp := uniformAngularKnot_pair_mem_quarter hdiv hJ₂ hb.1 hb.2
  rw [angRefCoeff_apply, quarterBlossomCoeff_apply]
  have ha0 : 0 ≤ 4 * uniformAngularKnot J₂ (j₂.1 + 1) - (angQuarter J₂ j₂ : ℝ) := by
    linarith [hp.1.1]
  have ha1 : 4 * uniformAngularKnot J₂ (j₂.1 + 1) - (angQuarter J₂ j₂ : ℝ) ≤ 1 := by
    linarith [hp.1.2]
  have hb0 : 0 ≤ 4 * uniformAngularKnot J₂ (j₂.1 + 2) - (angQuarter J₂ j₂ : ℝ) := by
    linarith [hp.2.1]
  have hb1 : 4 * uniformAngularKnot J₂ (j₂.1 + 2) - (angQuarter J₂ j₂ : ℝ) ≤ 1 := by
    linarith [hp.2.2]
  split_ifs <;> [exact mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1);
    exact add_nonneg (mul_nonneg ha0 (sub_nonneg.mpr hb1)) (mul_nonneg (sub_nonneg.mpr ha1) hb0);
    exact mul_nonneg ha0 hb0; exact le_rfl]

/-- Partition of unity `∑ i₂ : Fin 9, angRefCoeff J₂ i₂ j₂ = 1` for every refined index `j₂`. -/
theorem sum_angRefCoeff_eq_one (J₂ : ℕ) (j₂ : Fin (J₂ + 5)) :
    ∑ i₂ : Fin 9, angRefCoeff J₂ i₂ j₂ = 1 := by
  simp_rw [angRefCoeff_apply, quarterBlossomCoeff_apply]
  generalize angQuarter J₂ j₂ = q; generalize uniformAngularKnot J₂ (j₂.1 + 1) = u
  generalize uniformAngularKnot J₂ (j₂.1 + 2) = v
  fin_cases q <;>
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
    norm_num; ring

/-- Reduction of `angRefCoeff 4 i₂ j₂` to the Kronecker delta `if i₂ = j₂ then 1 else 0`. -/
theorem angRefCoeff_four_eq (i₂ j₂ : Fin 9) :
    angRefCoeff 4 i₂ j₂ = if i₂ = j₂ then 1 else 0 := by
  fin_cases j₂ <;>
  · simp only [angRefCoeff_apply, angQuarter_apply, quarterBlossomCoeff_apply,
      uniformAngularKnot_four_eq_coarseKnot2, coarseKnot2_apply]
    fin_cases i₂ <;> norm_num

/-- Support containment of `uniformAngularBasis J₂ j₂` inside its quarter `[q / 4, (q + 1) / 4)`. -/
theorem uniformAngularBasis_eq_zero_of_not_quarter {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂)
    {q : Fin 4} {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Ico ((q : ℝ) / 4) (((q : ℝ) + 1) / 4))
    {j₂ : Fin (J₂ + 5)}
    (hj : j₂.1 < q.1 * (J₂ / 4 + 1) ∨ (q.1 + 1) * (J₂ / 4 + 1) < j₂.1) :
    uniformAngularBasis J₂ j₂ ζ₂ = 0 := by
  have hm := uniformAngularKnot_multiplicities hdiv hJ₂
  have hk1 : ζ₂ < uniformAngularKnot J₂ (J₂ + 5) := by
    rw [hm.2.2.2.1 (J₂ + 5) le_rfl]
    have : ((q : ℝ) + 1) / 4 ≤ 1 := by
      have : (q.1 : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ q.2
      linarith
    exact hζ₂.2.trans_le this
  rw [uniformAngularBasis_apply, BSpline.clampedBasis_eq_basis_of_lt _ _ _ _ hk1]
  rcases hj with hlo | hhi
  · have hknot : uniformAngularKnot J₂ (j₂.1 + 2 + 1) ≤ ζ₂ :=
      ((monotone_uniformAngularKnot J₂) (by omega : j₂.1 + 2 + 1 ≤ q.1 * (J₂ / 4 + 1) + 2)).trans
        ((uniformAngularKnot_quarter_start hdiv hJ₂ q).2.symm ▸ hζ₂.1)
    exact BSpline.basis_eq_zero_of_le (monotone_uniformAngularKnot J₂) hknot
  · have hknot : ζ₂ < uniformAngularKnot J₂ j₂.1 :=
      hζ₂.2.trans_le ((uniformAngularKnot_quarter_end hdiv hJ₂ q).1.symm.trans_le
        ((monotone_uniformAngularKnot J₂) (by omega : (q.1 + 1) * (J₂ / 4 + 1) + 1 ≤ j₂.1)))
    exact BSpline.basis_eq_zero_of_lt (monotone_uniformAngularKnot J₂) hknot

private noncomputable def qPoly2 (q : Fin 4) (i₂ : Fin 9) : ℝ :=
  if i₂.1 = 2 * q.1 then 16 else if i₂.1 = 2 * q.1 + 1 then -32
  else if i₂.1 = 2 * q.1 + 2 then 16 else 0

private noncomputable def qPoly1 (q : Fin 4) (i₂ : Fin 9) : ℝ :=
  if i₂.1 = 2 * q.1 then -8 * ((q : ℝ) + 1)
  else if i₂.1 = 2 * q.1 + 1 then 8 * (2 * (q : ℝ) + 1)
  else if i₂.1 = 2 * q.1 + 2 then -8 * (q : ℝ) else 0

private noncomputable def qPoly0 (q : Fin 4) (i₂ : Fin 9) : ℝ :=
  if i₂.1 = 2 * q.1 then ((q : ℝ) + 1) ^ 2
  else if i₂.1 = 2 * q.1 + 1 then -2 * (q : ℝ) * ((q : ℝ) + 1)
  else if i₂.1 = 2 * q.1 + 2 then (q : ℝ) ^ 2 else 0

private lemma quarterBlossomCoeff_eq_poly (q : Fin 4) (i₂ : Fin 9) (u v : ℝ) :
    quarterBlossomCoeff q i₂ u v =
      qPoly2 q i₂ * (u * v) + qPoly1 q i₂ * ((u + v) / 2) + qPoly0 q i₂ := by
  dsimp only [quarterBlossomCoeff, qPoly2, qPoly1, qPoly0]
  split_ifs <;> ring

private lemma poly_eq_angularBSpline_quarter (q : Fin 4) (i₂ : Fin 9) {ζ₂ : ℝ}
    (hζ₂ : ζ₂ ∈ Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) :
    qPoly2 q i₂ * ζ₂ ^ 2 + qPoly1 q i₂ * ζ₂ + qPoly0 q i₂ = angularBSpline i₂ ζ₂ := by
  rw [angularBSpline_eq_quarter q i₂ hζ₂]
  dsimp only [qPoly2, qPoly1, qPoly0]
  split_ifs <;> ring

/-- Exact coarse-to-uniform representation of `angularBSpline i₂` on `[0, 1]` in the refined
quadratic angular B-spline basis `uniformAngularBasis J₂` (`4 ∣ J₂`, `1 ≤ J₂`). -/
theorem angularBSpline_eq_sum_uniformAngularBasis {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂)
    (i₂ : Fin 9) {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Icc (0 : ℝ) 1) :
    angularBSpline i₂ ζ₂ =
      ∑ j₂ : Fin (J₂ + 5), angRefCoeff J₂ i₂ j₂ * uniformAngularBasis J₂ j₂ ζ₂ := by
  have hm := uniformAngularKnot_multiplicities hdiv hJ₂
  have hm4 := Nat.mul_div_cancel' hdiv
  have hk0 : uniformAngularKnot J₂ 0 = uniformAngularKnot J₂ 1 := by
    rw [hm.1 0 (by omega), hm.1 1 (by omega)]
  have hk1 : uniformAngularKnot J₂ 1 = uniformAngularKnot J₂ 2 := by
    rw [hm.1 1 (by omega), hm.1 2 (by omega)]
  have hkn1 : uniformAngularKnot J₂ (J₂ + 5) = uniformAngularKnot J₂ (J₂ + 6) := by
    rw [hm.2.2.2.1 (J₂ + 5) (by omega), hm.2.2.2.1 (J₂ + 6) (by omega)]
  have hklt : uniformAngularKnot J₂ 2 < uniformAngularKnot J₂ (J₂ + 5) := by
    rw [hm.1 2 (by omega), hm.2.2.2.1 (J₂ + 5) (by omega)]; exact zero_lt_one
  rcases eq_or_lt_of_le hζ₂.2 with rfl | hlt1
  · simp_rw [uniformAngularBasis_apply, ← hm.2.2.2.1 (J₂ + 5) le_rfl,
      BSpline.clampedBasis_right hklt]
    rw [Finset.sum_eq_single ⟨J₂ + 4, Nat.lt_succ_self _⟩
      (fun j₂ _ hj₂ ↦ by simp [Fin.val_ne_of_ne hj₂])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [mul_one, ↓reduceIte]
    have hlo : (3 : Fin 4).1 * (J₂ / 4 + 1) ≤
        (⟨J₂ + 4, Nat.lt_succ_self _⟩ : Fin (J₂ + 5)).1 := by dsimp; omega
    have hhi : (⟨J₂ + 4, Nat.lt_succ_self _⟩ : Fin (J₂ + 5)).1 ≤
        ((3 : Fin 4).1 + 1) * (J₂ / 4 + 1) := by dsimp; omega
    have he := uniformAngularKnot_quarter_end hdiv hJ₂ 3
    have he1 : uniformAngularKnot J₂
        ((⟨J₂ + 4, Nat.lt_succ_self _⟩ : Fin (J₂ + 5)).1 + 1) = 1 := by
      rw [show (⟨J₂ + 4, Nat.lt_succ_self _⟩ : Fin (J₂ + 5)).1 + 1 =
        ((3 : Fin 4).1 + 1) * (J₂ / 4 + 1) + 1 by dsimp; omega, he.1]; norm_num
    have he2 : uniformAngularKnot J₂
        ((⟨J₂ + 4, Nat.lt_succ_self _⟩ : Fin (J₂ + 5)).1 + 2) = 1 := by
      rw [show (⟨J₂ + 4, Nat.lt_succ_self _⟩ : Fin (J₂ + 5)).1 + 2 =
        ((3 : Fin 4).1 + 1) * (J₂ / 4 + 1) + 2 by dsimp; omega, he.2]; norm_num
    rw [angRefCoeff_eq_quarterBlossomCoeff hdiv hJ₂ 3 i₂ hlo hhi, he1, he2,
      (angularBSpline_breakpoints i₂).2.2.2.2, quarterBlossomCoeff_apply]
    fin_cases i₂ <;> norm_num
  · have hq : ∃ q : Fin 4, ζ₂ ∈ Ico ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) := by
      rcases lt_or_ge ζ₂ (1 / 4) with h1 | h1
      · exact ⟨0, by norm_num; exact hζ₂.1, by norm_num; exact h1⟩
      · rcases lt_or_ge ζ₂ (1 / 2) with h2 | h2
        · exact ⟨1, by norm_num; exact h1, by norm_num; exact h2⟩
        · rcases lt_or_ge ζ₂ (3 / 4) with h3 | h3
          · exact ⟨2, by norm_num; exact h2, by norm_num; exact h3⟩
          · exact ⟨3, by norm_num; exact h3, by norm_num; exact hlt1⟩
    obtain ⟨q, hqz⟩ := hq
    have hcongr : ∑ j₂ : Fin (J₂ + 5), angRefCoeff J₂ i₂ j₂ * uniformAngularBasis J₂ j₂ ζ₂ =
        ∑ j₂ : Fin (J₂ + 5), (qPoly2 q i₂ *
            (uniformAngularKnot J₂ (j₂.1 + 1) * uniformAngularKnot J₂ (j₂.1 + 2)) +
          qPoly1 q i₂ * ((uniformAngularKnot J₂ (j₂.1 + 1) +
            uniformAngularKnot J₂ (j₂.1 + 2)) / 2) +
          qPoly0 q i₂) * uniformAngularBasis J₂ j₂ ζ₂ := by
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      by_cases hj : q.1 * (J₂ / 4 + 1) ≤ j₂.1 ∧ j₂.1 ≤ (q.1 + 1) * (J₂ / 4 + 1)
      · rw [angRefCoeff_eq_quarterBlossomCoeff hdiv hJ₂ q i₂ hj.1 hj.2,
          quarterBlossomCoeff_eq_poly]
      · have hj_or : j₂.1 < q.1 * (J₂ / 4 + 1) ∨ (q.1 + 1) * (J₂ / 4 + 1) < j₂.1 := by omega
        rw [uniformAngularBasis_eq_zero_of_not_quarter hdiv hJ₂ hqz hj_or, mul_zero, mul_zero]
    rw [hcongr]
    simp_rw [uniformAngularBasis_apply]
    rw [sum_blossom_mul_clampedBasis_two_eq (monotone_uniformAngularKnot J₂) (by omega)
      hk0 hk1 hkn1 hklt (qPoly2 q i₂) (qPoly1 q i₂) (qPoly0 q i₂)
      (by rwa [hm.1 2 le_rfl, hm.2.2.2.1 (J₂ + 5) le_rfl])]
    exact (poly_eq_angularBSpline_quarter q i₂ ⟨hqz.1, hqz.2.le⟩).symm

/-- Every coarse angular B-spline `angularBSpline i₂` on `[0, 1]` lies in the refined quadratic
angular spline space (`4 ∣ J₂`, `1 ≤ J₂`). -/
theorem angularBSpline_mem_uniformRefSpace {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂)
    (i₂ : Fin 9) : (fun x : Icc (0 : ℝ) 1 ↦ angularBSpline i₂ x.1) ∈
      Isoparametric.refSpace (fun j₂ (x : Icc (0 : ℝ) 1) ↦ uniformAngularBasis J₂ j₂ x.1) :=
  Isoparametric.mem_refSpace_of_eq_sum
    (fun j₂ (x : Icc (0 : ℝ) 1) ↦ uniformAngularBasis J₂ j₂ x.1) (angRefCoeff J₂ i₂) fun x ↦
    angularBSpline_eq_sum_uniformAngularBasis hdiv hJ₂ i₂ x.2

/-! ### 3. Two-Parameter `(J₁, J₂, μ)` Graded Disk NURBS Refinement -/

/-- Bivariate B-spline basis on `[0, 1]²` for `(gradedRadialKnot J₁ μ, uniformAngularKnot J₂)`. -/
noncomputable def gradedDiskBSplineBasis (J₁ J₂ : ℕ) (μ : ℝ) :
    Fin (J₁ + 1) × Fin (J₂ + 5) → ℝ × ℝ → ℝ :=
  BSpline.tensorBasis (gradedRadialBasis J₁ μ) (uniformAngularBasis J₂)
@[simp, grind =] theorem gradedDiskBSplineBasis_apply (J₁ J₂ : ℕ) (μ : ℝ)
    (j : Fin (J₁ + 1) × Fin (J₂ + 5)) (ζ : ℝ × ℝ) : gradedDiskBSplineBasis J₁ J₂ μ j ζ =
      gradedRadialBasis J₁ μ j.1 ζ.1 * uniformAngularBasis J₂ j.2 ζ.2 := by rfl

/-- Refined angular NURBS weights `w̃_{j₂} = ∑ i₂, diskWeights (1, i₂) * angRefCoeff J₂ i₂ j₂`. -/
noncomputable def uniformAngularWeights (J₂ : ℕ) (j₂ : Fin (J₂ + 5)) : ℝ :=
  ∑ i₂ : Fin 9, diskWeights (1, i₂) * angRefCoeff J₂ i₂ j₂
@[simp, grind =] theorem uniformAngularWeights_apply (J₂ : ℕ) (j₂ : Fin (J₂ + 5)) :
    uniformAngularWeights J₂ j₂ =
      ∑ i₂ : Fin 9, diskWeights (1, i₂) * angRefCoeff J₂ i₂ j₂ := by rfl

/-- Sharp weight bounds `1 / √2 ≤ uniformAngularWeights J₂ j₂ ≤ 1` (`4 ∣ J₂`, `1 ≤ J₂`). -/
theorem uniformAngularWeights_bounds {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂)
    (j₂ : Fin (J₂ + 5)) :
    1 / Real.sqrt 2 ≤ uniformAngularWeights J₂ j₂ ∧ uniformAngularWeights J₂ j₂ ≤ 1 := by
  have hsum := sum_angRefCoeff_eq_one J₂ j₂
  have hsq : (1 : ℝ) / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have hlo : ∑ i₂ : Fin 9, (1 / Real.sqrt 2) * angRefCoeff J₂ i₂ j₂ ≤
      uniformAngularWeights J₂ j₂ := Finset.sum_le_sum fun i₂ _ ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (angRefCoeff_nonneg hdiv hJ₂ i₂ j₂)
    rw [diskWeights_apply]; split_ifs <;> [exact hsq; exact le_rfl]
  have hhi : uniformAngularWeights J₂ j₂ ≤ ∑ i₂ : Fin 9, 1 * angRefCoeff J₂ i₂ j₂ :=
    Finset.sum_le_sum fun i₂ _ ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (angRefCoeff_nonneg hdiv hJ₂ i₂ j₂)
      rw [diskWeights_apply]; split_ifs <;> [exact le_rfl; exact hsq]
  rw [← Finset.mul_sum, hsum, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Strict positivity of `uniformAngularWeights J₂ j₂` when `4 ∣ J₂`, `1 ≤ J₂`. -/
theorem uniformAngularWeights_pos {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂) (j₂ : Fin (J₂ + 5)) :
    0 < uniformAngularWeights J₂ j₂ :=
  lt_of_lt_of_le (by positivity) (uniformAngularWeights_bounds hdiv hJ₂ j₂).1

/-- Refined bivariate NURBS weights `w_{(j₁, j₂)} = uniformAngularWeights J₂ j₂`. -/
noncomputable def gradedDiskWeights (J₁ J₂ : ℕ) (j : Fin (J₁ + 1) × Fin (J₂ + 5)) : ℝ :=
  uniformAngularWeights J₂ j.2
@[simp, grind =] theorem gradedDiskWeights_apply (J₁ J₂ : ℕ)
    (j : Fin (J₁ + 1) × Fin (J₂ + 5)) :
    gradedDiskWeights J₁ J₂ j = uniformAngularWeights J₂ j.2 := by rfl

/-- Refined bivariate rational NURBS basis functions `\hat N_{j, (1, 2)}` on `[0, 1]²`. -/
noncomputable def gradedDiskNURBSBasis (J₁ J₂ : ℕ) (μ : ℝ)
    (j : Fin (J₁ + 1) × Fin (J₂ + 5)) (ζ : ℝ × ℝ) : ℝ :=
  NURBS.basis (gradedDiskWeights J₁ J₂) (fun l ↦ gradedDiskBSplineBasis J₁ J₂ μ l ζ) j
@[simp, grind =] theorem gradedDiskNURBSBasis_apply (J₁ J₂ : ℕ) (μ : ℝ)
    (j : Fin (J₁ + 1) × Fin (J₂ + 5)) (ζ : ℝ × ℝ) : gradedDiskNURBSBasis J₁ J₂ μ j ζ =
      NURBS.basis (gradedDiskWeights J₁ J₂) (fun l ↦ gradedDiskBSplineBasis J₁ J₂ μ l ζ) j := by
  rfl

/-- Refined outer angular NURBS control points obtained by projective knot insertion. -/
noncomputable def uniformAngularControlPoints (J₂ : ℕ) (j₂ : Fin (J₂ + 5)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / uniformAngularWeights J₂ j₂) •
    ∑ i₂ : Fin 9, (diskWeights (1, i₂) * angRefCoeff J₂ i₂ j₂) • diskControlPoints (1, i₂)

private lemma uniformAngularControlPoints_coord {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂)
    (j₂ : Fin (J₂ + 5)) (d : Fin 2) :
    uniformAngularWeights J₂ j₂ * uniformAngularControlPoints J₂ j₂ d =
      ∑ i₂ : Fin 9, (diskWeights (1, i₂) * angRefCoeff J₂ i₂ j₂) *
        diskControlPoints (1, i₂) d := by
  have hw_pos : uniformAngularWeights J₂ j₂ ≠ 0 :=
    (uniformAngularWeights_pos hdiv hJ₂ j₂).ne'
  have hproj : uniformAngularControlPoints J₂ j₂ d = (1 / uniformAngularWeights J₂ j₂) *
      ∑ i₂ : Fin 9, (diskWeights (1, i₂) * angRefCoeff J₂ i₂ j₂) *
        diskControlPoints (1, i₂) d := by
    change EuclideanSpace.proj d (uniformAngularControlPoints J₂ j₂) = _
    rw [uniformAngularControlPoints, map_smul, map_sum, smul_eq_mul]
    congr 1
  rw [hproj, ← mul_assoc, mul_one_div_cancel hw_pos, one_mul]

/-- Refined control points
`c_{(j₁, j₂)}^{J₁, J₂, μ} = ζ_{1, j₁}^μ • uniformAngularControlPoints`. -/
noncomputable def gradedDiskControlPoints (J₁ J₂ : ℕ) (μ : ℝ)
    (j : Fin (J₁ + 1) × Fin (J₂ + 5)) : EuclideanSpace ℝ (Fin 2) :=
  gradedBreakpoint J₁ μ j.1.1 • uniformAngularControlPoints J₂ j.2
@[simp, grind =] theorem gradedDiskControlPoints_apply (J₁ J₂ : ℕ) (μ : ℝ)
    (j : Fin (J₁ + 1) × Fin (J₂ + 5)) : gradedDiskControlPoints J₁ J₂ μ j =
      gradedBreakpoint J₁ μ j.1.1 • uniformAngularControlPoints J₂ j.2 := by rfl

/-- **Exact two-parameter NURBS weight, spline/NURBS space, and geometry preservation**
(Section 4.4.1, `(J₁, J₂, μ)` with `1 ≤ J₁`, `4 ∣ J₂`, `1 ≤ J₂`, `0 < μ`). -/
theorem gradedRefinement_preserves_spaces_and_diskParam {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁)
    (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂) {μ : ℝ} (hμ : 0 < μ) :
    (∀ ζ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      NURBS.weightSum (gradedDiskWeights J₁ J₂) (fun j ↦ gradedDiskBSplineBasis J₁ J₂ μ j ζ) =
        diskWeightFn ζ) ∧
    (∀ ζ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      NURBS.point (gradedDiskWeights J₁ J₂) (fun j ↦ gradedDiskBSplineBasis J₁ J₂ μ j ζ)
        (gradedDiskControlPoints J₁ J₂ μ) = diskParam ζ) ∧
    (∀ i : Fin 2 × Fin 9, (fun ζ : paramUnitSquare ↦ diskBSplineBasis i ζ.1) ∈
      Isoparametric.refSpace
        (fun j (ζ : paramUnitSquare) ↦ gradedDiskBSplineBasis J₁ J₂ μ j ζ.1)) ∧
    (∀ i : Fin 2 × Fin 9, (fun ζ : paramUnitSquare ↦ diskNURBSBasis i ζ.1) ∈
      Isoparametric.refSpace
        (fun j (ζ : paramUnitSquare) ↦ gradedDiskNURBSBasis J₁ J₂ μ j ζ.1)) := by
  have hW (ζ : ℝ × ℝ) (hζ : ζ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      NURBS.weightSum (gradedDiskWeights J₁ J₂) (fun j ↦ gradedDiskBSplineBasis J₁ J₂ μ j ζ) =
        diskWeightFn ζ := by
    have hrad1 := (radialBSpline_eq_sum_gradedRadialBasis hJ₁ hμ hζ.1).1
    rw [NURBS.weightSum_def, Fintype.sum_prod_type, show ζ = (ζ.1, ζ.2) from rfl,
      diskWeightFn_eq_unitWeightFn hζ.1 ζ.2, unitWeightFn_apply, NURBS.weightSum_def]
    calc
      ∑ j₁ : Fin (J₁ + 1), ∑ j₂ : Fin (J₂ + 5),
          gradedDiskWeights J₁ J₂ (j₁, j₂) * gradedDiskBSplineBasis J₁ J₂ μ (j₁, j₂) (ζ.1, ζ.2)
          = ∑ j₁ : Fin (J₁ + 1), gradedRadialBasis J₁ μ j₁ ζ.1 *
              ∑ j₂ : Fin (J₂ + 5),
                uniformAngularWeights J₂ j₂ * uniformAngularBasis J₂ j₂ ζ.2 := by
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            rw [gradedDiskWeights_apply, gradedDiskBSplineBasis_apply]; ring
      _ = 1 * ∑ j₂ : Fin (J₂ + 5),
            (∑ i₂ : Fin 9, diskWeights (1, i₂) * angRefCoeff J₂ i₂ j₂) *
              uniformAngularBasis J₂ j₂ ζ.2 := by
            rw [← Finset.sum_mul, hrad1]; rfl
      _ = ∑ i₂ : Fin 9, diskWeights (1, i₂) *
            ∑ j₂ : Fin (J₂ + 5), angRefCoeff J₂ i₂ j₂ * uniformAngularBasis J₂ j₂ ζ.2 := by
            rw [one_mul]; simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
      _ = ∑ i₂ : Fin 9, diskWeights (1, i₂) * angularBSpline i₂ ζ.2 := by
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [← angularBSpline_eq_sum_uniformAngularBasis hdiv hJ₂ i₂ hζ.2]
  let coeff (i : Fin 2 × Fin 9) (j : Fin (J₁ + 1) × Fin (J₂ + 5)) : ℝ :=
    radialRefCoeff J₁ μ i.1 j.1 * angRefCoeff J₂ i.2 j.2
  have hcomb (i : Fin 2 × Fin 9) {ζ : ℝ × ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      diskBSplineBasis i ζ =
        ∑ j : Fin (J₁ + 1) × Fin (J₂ + 5), coeff i j * gradedDiskBSplineBasis J₁ J₂ μ j ζ := by
    have hrad := (radialBSpline_eq_sum_gradedRadialBasis hJ₁ hμ hζ.1).2 i.1
    have hang := angularBSpline_eq_sum_uniformAngularBasis hdiv hJ₂ i.2 hζ.2
    rw [diskBSplineBasis_apply, hrad, hang, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    dsimp only [coeff]; rw [gradedDiskBSplineBasis_apply]; ring
  let ψB (j : Fin (J₁ + 1) × Fin (J₂ + 5)) (ζ : paramUnitSquare) :=
    gradedDiskBSplineBasis J₁ J₂ μ j ζ.1
  let ψN (j : Fin (J₁ + 1) × Fin (J₂ + 5)) (ζ : paramUnitSquare) :=
    gradedDiskNURBSBasis J₁ J₂ μ j ζ.1
  refine ⟨hW, fun ζ hζ ↦ ?_, fun i ↦ Isoparametric.mem_refSpace_of_eq_sum ψB (coeff i) fun ζ ↦
    hcomb i ⟨Ioo_subset_Icc_self ζ.2.1, Ioo_subset_Icc_self ζ.2.2⟩, fun i ↦ ?_⟩
  · have hrad := (radialBSpline_eq_sum_gradedRadialBasis hJ₁ hμ hζ.1).2 1
    ext d; rw [NURBS.point_euclidean_apply, diskParam_apply, NURBS.point_euclidean_apply]
    simp_rw [NURBS.basis_apply, hW ζ hζ, ← diskWeightFn_apply, div_mul_eq_mul_div,
      ← Finset.sum_div]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.isValue, diskControlPoints_fst_zero, PiLp.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add]
    calc
      ∑ j₁ : Fin (J₁ + 1), ∑ j₂ : Fin (J₂ + 5),
          gradedDiskWeights J₁ J₂ (j₁, j₂) * gradedDiskBSplineBasis J₁ J₂ μ (j₁, j₂) ζ *
            gradedDiskControlPoints J₁ J₂ μ (j₁, j₂) d
          = (∑ j₁ : Fin (J₁ + 1), gradedBreakpoint J₁ μ j₁.1 * gradedRadialBasis J₁ μ j₁ ζ.1) *
              ∑ j₂ : Fin (J₂ + 5), uniformAngularBasis J₂ j₂ ζ.2 *
                (uniformAngularWeights J₂ j₂ * uniformAngularControlPoints J₂ j₂ d) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            rw [gradedDiskWeights_apply, gradedDiskBSplineBasis_apply,
              gradedDiskControlPoints_apply, PiLp.smul_apply, smul_eq_mul]; ring
      _ = radialBSpline 1 ζ.1 * ∑ j₂ : Fin (J₂ + 5), uniformAngularBasis J₂ j₂ ζ.2 *
            ∑ i₂ : Fin 9,
              (diskWeights (1, i₂) * angRefCoeff J₂ i₂ j₂) * diskControlPoints (1, i₂) d := by
            have hrad' : radialBSpline 1 ζ.1 =
                ∑ j₁ : Fin (J₁ + 1),
                  gradedBreakpoint J₁ μ j₁.1 * gradedRadialBasis J₁ μ j₁ ζ.1 := by
              simpa [radialRefCoeff_apply] using hrad
            rw [← hrad']; congr 1; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            rw [uniformAngularControlPoints_coord hdiv hJ₂ j₂ d]
      _ = ∑ i₂ : Fin 9, diskWeights (1, i₂) *
            (radialBSpline 1 ζ.1 * ∑ j₂ : Fin (J₂ + 5),
              angRefCoeff J₂ i₂ j₂ * uniformAngularBasis J₂ j₂ ζ.2) *
            diskControlPoints (1, i₂) d := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
      _ = ∑ i₂ : Fin 9,
            diskWeights (1, i₂) * diskBSplineBasis (1, i₂) ζ * diskControlPoints (1, i₂) d := by
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [← angularBSpline_eq_sum_uniformAngularBasis hdiv hJ₂ i₂ hζ.2,
              diskBSplineBasis_apply]
  · let coeffN (j : Fin (J₁ + 1) × Fin (J₂ + 5)) : ℝ :=
      (diskWeights (1, i.2) / uniformAngularWeights J₂ j.2) * coeff i j
    refine Isoparametric.mem_refSpace_of_eq_sum ψN coeffN fun ζ ↦ ?_
    have hζ_Icc : ζ.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨Ioo_subset_Icc_self ζ.2.1, Ioo_subset_Icc_self ζ.2.2⟩
    have hw_eq : diskWeights i = diskWeights (1, i.2) := by
      rcases i with ⟨⟨k, hk⟩, i₂⟩; interval_cases k <;> [exact diskWeights_fst_zero i₂; rfl]
    rw [diskNURBSBasis_apply, NURBS.basis_apply, ← diskWeightFn_apply, hw_eq, hcomb i hζ_Icc,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [ψN, coeffN]
    rw [gradedDiskNURBSBasis_apply, NURBS.basis_apply, hW ζ.1 hζ_Icc, gradedDiskWeights_apply]
    have hwj : uniformAngularWeights J₂ j.2 ≠ 0 :=
      (uniformAngularWeights_pos hdiv hJ₂ j.2).ne'
    field_simp [hwj]

/-- Coarse reduction at `J₁ = 1`, `J₂ = 4`, `μ = 1`: all refined weights, basis functions,
NURBS bases, and control points reduce identically to the coarse disk parameterization. -/
theorem gradedDisk_coarse_reduction :
    gradedDiskWeights 1 4 = diskWeights ∧
    gradedDiskBSplineBasis 1 4 1 = diskBSplineBasis ∧
    gradedDiskNURBSBasis 1 4 1 = diskNURBSBasis ∧
    gradedDiskControlPoints 1 4 1 = diskControlPoints := by
  have hzero (x j₂ : Fin 9) (hx : x ≠ j₂) : angRefCoeff 4 x j₂ = 0 := by
    rw [angRefCoeff_four_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  have hone (j₂ : Fin 9) : angRefCoeff 4 j₂ j₂ = 1 := by
    rw [angRefCoeff_four_eq, ite_eq_left_iff.mpr (absurd rfl)]
  have hw : gradedDiskWeights 1 4 = diskWeights := by
    ext ⟨i₁, j₂⟩
    rw [gradedDiskWeights_apply, uniformAngularWeights_apply,
      Finset.sum_eq_single j₂ (fun x _ hx ↦ by rw [hzero x j₂ hx, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      hone j₂, mul_one]
    fin_cases i₁ <;> [exact (diskWeights_fst_zero j₂).symm; rfl]
  have hb : gradedDiskBSplineBasis 1 4 1 = diskBSplineBasis := by
    ext ⟨i₁, j₂⟩ ζ
    rw [gradedDiskBSplineBasis_apply, gradedRadialBasis_apply, gradedRadialKnot_one,
      uniformRadialKnot_one_eq_coarseKnot1, uniformAngularBasis_four_eq, diskBSplineBasis_apply,
      radialBSpline_apply]
  have hn : gradedDiskNURBSBasis 1 4 1 = diskNURBSBasis := by
    ext i ζ; rw [gradedDiskNURBSBasis_apply, diskNURBSBasis_apply, hw, hb]
  have hc : gradedDiskControlPoints 1 4 1 = diskControlPoints := by
    funext ⟨i₁, j₂⟩
    rw [gradedDiskControlPoints_apply, gradedBreakpoint_one]
    have hu : uniformAngularControlPoints 4 j₂ = diskControlPoints (1, j₂) := by
      have hw4 : uniformAngularWeights 4 j₂ = diskWeights (1, j₂) := by
        simpa [gradedDiskWeights_apply] using congrFun hw (1, j₂)
      rw [uniformAngularControlPoints, hw4,
        Finset.sum_eq_single j₂ (fun x _ hx ↦ by rw [hzero x j₂ hx, mul_zero, zero_smul])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        hone j₂, mul_one, smul_smul,
        one_div_mul_cancel (diskWeights_pos (1, j₂)).ne', one_smul]
    rw [hu]
    fin_cases i₁
    · simp [diskControlPoints_fst_zero]
    · simp
  exact ⟨hw, hb, hn, hc⟩

end Papers.arxiv_2402_16589

end
