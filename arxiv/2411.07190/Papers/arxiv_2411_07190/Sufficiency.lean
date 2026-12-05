module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import Papers.arxiv_2411_07190.Defs
public import Papers.arxiv_2411_07190.HalfPlaneLogDeriv
public import Papers.arxiv_2411_07190.Necessity

import PaperLib.Analysis.TranslationalTiling.CosetRingStructure
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.PSeries
import Papers.arxiv_2411_07190.AlmostPeriodicAlgebra
import Papers.arxiv_2411_07190.ContourResidue
import Papers.arxiv_2411_07190.EntireOrderExp
import Papers.arxiv_2411_07190.MeyerQuasicrystal
import Papers.arxiv_2411_07190.ZeroMeasureGrowth

/-!
# Sufficiency Direction and Main Characterization of Finite Products of Sines

Under standard Lean axioms, this module completes the proof of Favorov's characterization of
finite products of sines among real-rooted absolutely convergent Dirichlet series and finite
exponential polynomials in S. Yu. Favorov, *Application of Meyer's theorem on quasicrystals to
exponential polynomials and Dirichlet series* (`arXiv:2411.07190`, lines 113–128 and 263–316):

1. **Dyadic convergence and translation identity `\eqref{c}`**: linear coefficient growth
   `HasLinearCoeffGrowth h` implies `∑_{γ ≠ 0} ‖h_γ‖ / (1 + γ^2) < ∞`, extending the
   contour-residue distributional identity to all Schwartz functions and showing that `μ_A * φ` is
   Bohr almost periodic for every `φ ∈ C_c^∞(ℝ)`.
2. **Arithmetic-progression decomposition and vanishing of `ν`**: combining Rosenthal's
   arithmetic-progression decomposition across all nonzero multiplicity levels `1 ≤ k ≤ K` yields
   arithmetic progressions whose pairwise intersections are subsingletons, so the remainder
   measure `ν` is finitely supported with Bohr almost-periodic convolutions `ν * φ` of compact
   support, forcing `ν = 0`.
3. **Sine-product reconstruction and main theorems**: matching zero multiplicities with a finite
   product of sines and applying `isFiniteProductOfSines_of_order_eq_sinProd` proves
   `DirichletSeries.sufficiency_of_linearCoeffGrowth` and the full equivalence theorems for both
   `DirichletSeries` and `ExpPoly`, together with a joint verification on `twoSineProductSeries`.

## Main declarations

* `Papers.arxiv_2411_07190.DirichletSeries`:
  `sufficiency_of_linearCoeffGrowth`,
  `isFiniteProductOfSines_iff_hasLinearCoeffGrowth`,
  `isFiniteProductOfSines_iff_exists_logDeriv_linearGrowth`
* `Papers.arxiv_2411_07190.ExpPoly`:
  `exists_logDerivHalfPlaneExpansion_of_hasOnlyRealZeros`,
  `isFiniteProductOfSines_iff_hasLinearCoeffGrowth`,
  `isFiniteProductOfSines_iff_exists_logDeriv_linearGrowth`
* `Papers.arxiv_2411_07190.twoSineProductSeries_main_theorem`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* Lines 263–316: `DirichletSeries.sufficiency_of_linearCoeffGrowth`
* Lines 113–128 (Main Theorem `\label{Q}`, and Remark):
  `DirichletSeries.isFiniteProductOfSines_iff_hasLinearCoeffGrowth`,
  `DirichletSeries.isFiniteProductOfSines_iff_exists_logDeriv_linearGrowth`, and the `ExpPoly`
  specializations.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform SchwartzMap

namespace Papers.arxiv_2411_07190

/-! ### 1. Dyadic Convergence and Translation Extension of `\eqref{c}` -/

private lemma exists_radius_tsupport_subset_closedBall {φ : ℝ → ℂ}
    (hcs : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Metric.closedBall (0 : ℝ) R := by
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  exact ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1),
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))⟩

private lemma summable_norm_mul_inv_one_add_sq_of_linearCoeffGrowth
    {h : ℝ → ℂ} (hgrowth : HasLinearCoeffGrowth h) :
    Summable fun γ : {γ : ℝ // γ ≠ 0} ↦ ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ := by
  classical
  obtain ⟨hsum_ball, C, hC, r₀, hr₀, hlin⟩ := hgrowth
  let k₀ : ℕ := Nat.ceil r₀
  have hk₀_le : r₀ ≤ (2 : ℝ) ^ k₀ :=
    (Nat.le_ceil r₀).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k₀)).le)
  have hpow_ge_one : ∀ m : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ m := fun m ↦
    by exact_mod_cast Nat.one_le_two_pow (n := m)
  let S_geom : ℝ := ∑' k : ℕ, (2⁻¹ : ℝ) ^ k
  have hS_geom_nn : 0 ≤ S_geom := tsum_nonneg fun _ ↦ by positivity
  let B : ℝ := C * (2 : ℝ) ^ k₀ + (2 * C / (2 : ℝ) ^ k₀) * S_geom
  refine summable_of_sum_le (c := B) (fun _ ↦ by positivity) fun s ↦ ?_
  let N : ℕ := s.sup fun γ ↦ Nat.floor |γ.1| + 1
  let s₀ : Finset {γ : ℝ // γ ≠ 0} := s.filter fun γ ↦ |γ.1| < (2 : ℝ) ^ k₀
  let shell : ℕ → Finset {γ : ℝ // γ ≠ 0} := fun k ↦
    s.filter fun γ ↦ (2 : ℝ) ^ (k₀ + k) ≤ |γ.1| ∧ |γ.1| < (2 : ℝ) ^ (k₀ + k + 1)
  have hs_cov : s ⊆ s₀ ∪ (Finset.range (N + 1)).biUnion shell := by
    intro γ hγ
    by_cases hlt : |γ.1| < (2 : ℝ) ^ k₀
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hlt⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      have hN_ge : Nat.floor |γ.1| + 1 ≤ N :=
        Finset.le_sup (f := fun x : {γ : ℝ // γ ≠ 0} ↦ Nat.floor |x.1| + 1) hγ
      have hPN1 : |γ.1| < (2 : ℝ) ^ (k₀ + (N + 1)) := by
        have hfl : |γ.1| < ((Nat.floor |γ.1| + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one |γ.1|
        have hle_N : ((Nat.floor |γ.1| + 1 : ℕ) : ℝ) ≤ (k₀ + (N + 1) : ℕ) := by
          exact_mod_cast hN_ge.trans (Nat.le_trans (Nat.le_succ N) (Nat.le_add_left _ k₀))
        exact hfl.trans (hle_N.trans_lt (by exact_mod_cast Nat.lt_two_pow_self))
      have hex : ∃ m : ℕ, |γ.1| < (2 : ℝ) ^ (k₀ + m) := ⟨N + 1, hPN1⟩
      let m : ℕ := Nat.find hex
      have hspec : |γ.1| < (2 : ℝ) ^ (k₀ + m) := Nat.find_spec hex
      have hm_pos : 0 < m := by
        refine Nat.pos_of_ne_zero fun hm0 ↦ hlt ?_
        simpa [hm0] using hspec
      let k : ℕ := m - 1
      have hmk : k + 1 = m := Nat.sub_add_cancel hm_pos
      have hk_range : k ∈ Finset.range (N + 1) := by
        rw [Finset.mem_range]
        have hm_le : m ≤ N + 1 := Nat.find_min' hex hPN1
        omega
      have hk_lo : (2 : ℝ) ^ (k₀ + k) ≤ |γ.1| := by
        by_contra hbad
        exact Nat.find_min hex (by omega : k < m) (lt_of_not_ge hbad)
      have hk_hi : |γ.1| < (2 : ℝ) ^ (k₀ + k + 1) := by
        rwa [← hmk, ← add_assoc] at hspec
      exact ⟨k, hk_range, Finset.mem_filter.mpr ⟨hγ, hk_lo, hk_hi⟩⟩
  have hs₀_le : (∑ γ ∈ s₀, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹) ≤ C * (2 : ℝ) ^ k₀ := by
    let emb : s₀ ↪ {γ : ℝ // |γ| < (2 : ℝ) ^ k₀ ∧ γ ≠ 0} :=
      ⟨fun γ ↦ ⟨γ.1.1, (Finset.mem_filter.mp γ.2).2, γ.1.2⟩,
       fun _ _ heq ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj heq))⟩
    calc (∑ γ ∈ s₀, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹)
        ≤ ∑ γ ∈ s₀, ‖h γ.1‖ := by
          refine Finset.sum_le_sum fun γ _ ↦ mul_le_of_le_one_right (norm_nonneg _) ?_
          exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg γ.1))
      _ = ∑ u ∈ Finset.univ.map emb, ‖h u.1‖ := by
          rw [Finset.sum_map, ← Finset.sum_coe_sort s₀]; rfl
      _ ≤ ∑' u : {γ : ℝ // |γ| < (2 : ℝ) ^ k₀ ∧ γ ≠ 0}, ‖h u.1‖ :=
          (hsum_ball ((2 : ℝ) ^ k₀) (by positivity)).sum_le_tsum _ fun _ _ ↦ norm_nonneg _
      _ ≤ C * (2 : ℝ) ^ k₀ := hlin ((2 : ℝ) ^ k₀) hk₀_le
  have hshell_le : ∀ k : ℕ,
      (∑ γ ∈ shell k, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹) ≤
        (2 * C / (2 : ℝ) ^ k₀) * (2⁻¹ : ℝ) ^ k := by
    intro k
    let emb : shell k ↪ {γ : ℝ // |γ| < (2 : ℝ) ^ (k₀ + k + 1) ∧ γ ≠ 0} :=
      ⟨fun γ ↦ ⟨γ.1.1, (Finset.mem_filter.mp γ.2).2.2, γ.1.2⟩,
       fun _ _ heq ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj heq))⟩
    have hpt : ∀ γ ∈ shell k,
        ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ ≤ ‖h γ.1‖ * ((4 : ℝ) ^ (k₀ + k))⁻¹ := by
      intro γ hγ
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (norm_nonneg _)
      have hge : (2 : ℝ) ^ (k₀ + k) ≤ |γ.1| := (Finset.mem_filter.mp hγ).2.1
      have hsq : ((2 : ℝ) ^ (k₀ + k)) ^ 2 ≤ γ.1 ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hge 2
      have h4 : (4 : ℝ) ^ (k₀ + k) = ((2 : ℝ) ^ (k₀ + k)) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      linarith
    have hr_le : r₀ ≤ (2 : ℝ) ^ (k₀ + k + 1) := hk₀_le.trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have hsum_h : (∑ γ ∈ shell k, ‖h γ.1‖) ≤ C * (2 : ℝ) ^ (k₀ + k + 1) := by
      calc (∑ γ ∈ shell k, ‖h γ.1‖)
          = ∑ u ∈ Finset.univ.map emb, ‖h u.1‖ := by
            rw [Finset.sum_map, ← Finset.sum_coe_sort (shell k)]; rfl
        _ ≤ ∑' u : {γ : ℝ // |γ| < (2 : ℝ) ^ (k₀ + k + 1) ∧ γ ≠ 0}, ‖h u.1‖ :=
            (hsum_ball ((2 : ℝ) ^ (k₀ + k + 1)) (by positivity)).sum_le_tsum _
              fun _ _ ↦ norm_nonneg _
        _ ≤ C * (2 : ℝ) ^ (k₀ + k + 1) := hlin _ hr_le
    calc (∑ γ ∈ shell k, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹)
        ≤ ∑ γ ∈ shell k, ‖h γ.1‖ * ((4 : ℝ) ^ (k₀ + k))⁻¹ := Finset.sum_le_sum hpt
      _ = (∑ γ ∈ shell k, ‖h γ.1‖) * ((4 : ℝ) ^ (k₀ + k))⁻¹ := (Finset.sum_mul _ _ _).symm
      _ ≤ (C * (2 : ℝ) ^ (k₀ + k + 1)) * ((4 : ℝ) ^ (k₀ + k))⁻¹ :=
          mul_le_mul_of_nonneg_right hsum_h (by positivity)
      _ = (2 * C / (2 : ℝ) ^ k₀) * (2⁻¹ : ℝ) ^ k := by
          have h4_eq : (4 : ℝ) ^ (k₀ + k) = (2 : ℝ) ^ (k₀ + k) * (2 : ℝ) ^ (k₀ + k) := by
            rw [← pow_two, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
          rw [h4_eq, pow_succ (2 : ℝ) (k₀ + k), pow_add (2 : ℝ) k₀ k, inv_pow]
          have hne1 : (2 : ℝ) ^ k₀ ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [hne1, hne2]
  have hsum_union_le : ∀ s₁ s₂ : Finset {γ : ℝ // γ ≠ 0},
      (∑ γ ∈ s₁ ∪ s₂, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹) ≤
        (∑ γ ∈ s₁, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹) +
          ∑ γ ∈ s₂, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ := fun s₁ s₂ ↦ by
    have hnn : 0 ≤ ∑ γ ∈ s₁ ∩ s₂, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂)
      (f := fun γ : {γ : ℝ // γ ≠ 0} ↦ ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹)]
  have hsum_biUnion_le : ∀ t : Finset ℕ,
      (∑ γ ∈ t.biUnion shell, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹) ≤
        ∑ k ∈ t, ∑ γ ∈ shell k, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ := fun t ↦ by
    induction t using Finset.induction with
    | empty => simp
    | @insert k t hk ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hk]
      exact (hsum_union_le _ _).trans (add_le_add le_rfl ih)
  have hbi_le : (∑ γ ∈ (Finset.range (N + 1)).biUnion shell, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹) ≤
      (2 * C / (2 : ℝ) ^ k₀) * S_geom := by
    have hgeom : Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    calc (∑ γ ∈ (Finset.range (N + 1)).biUnion shell, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹)
        ≤ ∑ k ∈ Finset.range (N + 1), ∑ γ ∈ shell k, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ :=
          hsum_biUnion_le _
      _ ≤ ∑ k ∈ Finset.range (N + 1), (2 * C / (2 : ℝ) ^ k₀) * (2⁻¹ : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ ↦ hshell_le k
      _ = (2 * C / (2 : ℝ) ^ k₀) * ∑ k ∈ Finset.range (N + 1), (2⁻¹ : ℝ) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C / (2 : ℝ) ^ k₀) * S_geom :=
          mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
  calc (∑ γ ∈ s, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹)
      ≤ ∑ γ ∈ s₀ ∪ (Finset.range (N + 1)).biUnion shell, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_cov fun _ _ _ ↦ by positivity
    _ ≤ (∑ γ ∈ s₀, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹) +
          ∑ γ ∈ (Finset.range (N + 1)).biUnion shell, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ :=
        hsum_union_le _ _
    _ ≤ B := add_le_add hs₀_le hbi_le

private lemma schwartz_norm_le_inv_sq (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖ψ x‖ ≤ (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) *
      (1 + x ^ 2)⁻¹ := by
  have h0 : ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 ψ := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 ψ x
  have h2 : |x| ^ 2 * ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ 2 0 ψ := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ 2 0 ψ x
  rw [sq_abs] at h2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith

private lemma seminorm_sum_le_two_sup (ψ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ ≤
      2 * (({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ) := by
  have hle : ∀ p ∈ ({(0, 0), (2, 0)} : Finset (ℕ × ℕ)),
      SchwartzMap.seminorm ℂ p.1 p.2 ψ ≤
        ({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ :=
    fun p hp ↦ Seminorm.le_def.mp
      (Finset.le_sup (f := fun q : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ q.1 q.2) hp) ψ
  linarith [hle (0, 0) (by simp), hle (2, 0) (by simp)]

private lemma spectral_subset_schwartz_bound {h : ℝ → ℂ} (hgrowth : HasLinearCoeffGrowth h)
    (S : Set ℝ) (hS : ∀ γ ∈ S, γ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    Summable (fun γ : S ↦ ‖(Complex.I * h γ / (2 * Real.pi)) * ψ γ‖) ∧
      ‖∑' γ : S, (Complex.I * h γ / (2 * Real.pi)) * ψ γ‖ ≤
        ((SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) / (2 * Real.pi)) *
          ∑' γ : {γ : ℝ // γ ≠ 0}, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ := by
  have hbase := summable_norm_mul_inv_one_add_sq_of_linearCoeffGrowth hgrowth
  have hinj : Function.Injective (fun γ : S ↦ (⟨γ.1, hS γ.1 γ.2⟩ : {x : ℝ // x ≠ 0})) :=
    fun _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq)
  have hcomp := hbase.comp_injective hinj
  let C_ψ : ℝ := SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ
  have hC_nn : 0 ≤ C_ψ := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hpt : ∀ γ : S,
      ‖(Complex.I * h γ / (2 * Real.pi)) * ψ γ‖ ≤
        (C_ψ / (2 * Real.pi)) * (‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹) := fun γ ↦ by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc (‖h γ.1‖ / (2 * Real.pi)) * ‖ψ γ.1‖
        ≤ (‖h γ.1‖ / (2 * Real.pi)) * (C_ψ * (1 + γ.1 ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (schwartz_norm_le_inv_sq ψ γ.1) (by positivity)
      _ = (C_ψ / (2 * Real.pi)) * (‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹) := by ring
  have hsum : Summable fun γ : S ↦ ‖(Complex.I * h γ / (2 * Real.pi)) * ψ γ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hcomp.mul_left _)
  refine ⟨hsum, ?_⟩
  calc ‖∑' γ : S, (Complex.I * h γ / (2 * Real.pi)) * ψ γ‖
      ≤ ∑' γ : S, ‖(Complex.I * h γ / (2 * Real.pi)) * ψ γ‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' γ : S, (C_ψ / (2 * Real.pi)) * (‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹) :=
        hsum.tsum_le_tsum hpt (hcomp.mul_left _)
    _ = (C_ψ / (2 * Real.pi)) * ∑' γ : S, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ := tsum_mul_left
    _ ≤ (C_ψ / (2 * Real.pi)) * ∑' γ : {γ : ℝ // γ ≠ 0}, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (hcomp.tsum_le_tsum_of_inj _ hinj (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hbase)
          (by positivity)

private lemma schwartz_zero_fourier_sum_eq_freq_sum
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg)
    (hgrowth : HasLinearCoeffGrowth h) (ψ : 𝓢(ℝ, ℂ)) :
    (∑' t : {t : ℝ | Q t = 0},
      (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * ((𝓕 ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t.1) =
      (∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * ψ γ) -
        (∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * ψ γ) +
        (Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * ψ 0 := by
  let Λ := {t : ℝ | Q t = 0}
  obtain ⟨B_z, _, hsum_zero_fn⟩ := summable_zero_multiplicity_of_inv_sq_bound hreal
  have hS_L_sum : ∀ f : 𝓢(ℝ, ℂ),
      Summable fun t : Λ ↦ (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * f t.1 := fun f ↦
    (hsum_zero_fn (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
      (schwartz_norm_le_inv_sq f)).1
  let S_L : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
    SchwartzMap.mkCLMtoNormedSpace
      (fun f : 𝓢(ℝ, ℂ) ↦ ∑' t : Λ, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * f t.1)
      (fun f₁ f₂ ↦ by
        simp only [add_apply, mul_add]
        exact (hS_L_sum f₁).tsum_add (hS_L_sum f₂))
      (fun c f ↦ by
        simp only [smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← (hS_L_sum f).tsum_mul_left]
        exact tsum_congr fun _ ↦ by ring)
      ⟨{(0, 0), (2, 0)}, 2 * B_z, by positivity, fun f ↦ by
        let C_f : ℝ := SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ 2 0 f
        calc ‖∑' t : Λ, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * f t.1‖
            ≤ B_z * C_f := (norm_tsum_le_tsum_norm (hS_L_sum f).norm).trans
              (hsum_zero_fn (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
                (schwartz_norm_le_inv_sq f)).2
          _ ≤ (2 * B_z) * (({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup
                (schwartzSeminormFamily ℂ ℝ ℂ) f) := by nlinarith [seminorm_sum_le_two_sup f]⟩
  let T_L : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := S_L.comp (SchwartzMap.fourierTransformCLM ℂ)
  let B_h : ℝ := ∑' γ : {γ : ℝ // γ ≠ 0}, ‖h γ.1‖ * (1 + γ.1 ^ 2)⁻¹
  have hB_h0 : 0 ≤ B_h := tsum_nonneg fun _ ↦ by positivity
  let C_TS : ℝ := 2 * ((2 * B_h + ‖h₀Pos - h₀Neg‖) / (2 * Real.pi))
  have hsum_pos : ∀ f : 𝓢(ℝ, ℂ),
      Summable fun γ : Set.Ioi (0 : ℝ) ↦ (Complex.I * h γ / (2 * Real.pi)) * f γ := fun f ↦
    (spectral_subset_schwartz_bound hgrowth (Set.Ioi (0 : ℝ)) (fun _ hγ ↦ hγ.ne') f).1.of_norm
  have hsum_neg : ∀ f : 𝓢(ℝ, ℂ),
      Summable fun γ : Set.Iio (0 : ℝ) ↦ (Complex.I * h γ / (2 * Real.pi)) * f γ := fun f ↦
    (spectral_subset_schwartz_bound hgrowth (Set.Iio (0 : ℝ)) (fun _ hγ ↦ hγ.ne) f).1.of_norm
  let T_S : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
    SchwartzMap.mkCLMtoNormedSpace
      (fun f : 𝓢(ℝ, ℂ) ↦
        (∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ) -
          (∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ) +
          (Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * f 0)
      (fun f₁ f₂ ↦ by
        simp only [add_apply, mul_add]
        rw [(hsum_pos f₁).tsum_add (hsum_pos f₂), (hsum_neg f₁).tsum_add (hsum_neg f₂)]
        ring)
      (fun c f ↦ by
        simp only [smul_apply, RingHom.id_apply, smul_eq_mul]
        have hp : (∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * (c * f γ)) =
            c * ∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ := by
          rw [← (hsum_pos f).tsum_mul_left]
          exact tsum_congr fun _ ↦ by ring
        have hn : (∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * (c * f γ)) =
            c * ∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ := by
          rw [← (hsum_neg f).tsum_mul_left]
          exact tsum_congr fun _ ↦ by ring
        rw [hp, hn]
        ring)
      ⟨{(0, 0), (2, 0)}, C_TS, by positivity, fun f ↦ by
        let C_f : ℝ := SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ 2 0 f
        have hpos_bd :
            ‖∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ‖ ≤
              (C_f / (2 * Real.pi)) * B_h :=
          (spectral_subset_schwartz_bound hgrowth (Set.Ioi (0 : ℝ)) (fun _ hγ ↦ hγ.ne') f).2
        have hneg_bd :
            ‖∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ‖ ≤
              (C_f / (2 * Real.pi)) * B_h :=
          (spectral_subset_schwartz_bound hgrowth (Set.Iio (0 : ℝ)) (fun _ hγ ↦ hγ.ne) f).2
        have hzero_bd :
            ‖(Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * f 0‖ ≤
              (‖h₀Pos - h₀Neg‖ / (2 * Real.pi)) * C_f := by
          have hf0 : ‖f 0‖ ≤ C_f := by
            have h := schwartz_norm_le_inv_sq f 0
            simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
              inv_one, mul_one] using h
          rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          exact mul_le_mul_of_nonneg_left hf0 (by positivity)
        calc ‖(∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ) -
                (∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ) +
                (Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * f 0‖
            ≤ ‖(∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ) -
                  ∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ‖ +
                ‖(Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * f 0‖ := norm_add_le _ _
          _ ≤ (‖∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ‖ +
                  ‖∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * f γ‖) +
                ‖(Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * f 0‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ((C_f / (2 * Real.pi)) * B_h + (C_f / (2 * Real.pi)) * B_h) +
                (‖h₀Pos - h₀Neg‖ / (2 * Real.pi)) * C_f :=
              add_le_add (add_le_add hpos_bd hneg_bd) hzero_bd
          _ = ((2 * B_h + ‖h₀Pos - h₀Neg‖) / (2 * Real.pi)) * C_f := by ring
          _ ≤ C_TS * (({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup
                (schwartzSeminormFamily ℂ ℝ ℂ) f) := by
              have hnn : 0 ≤ (2 * B_h + ‖h₀Pos - h₀Neg‖) / (2 * Real.pi) := by positivity
              have hsup := seminorm_sum_le_two_sup f
              dsimp only [C_TS]
              nlinarith⟩
  have h_eq : T_L = T_S := DFunLike.ext' (Continuous.ext_on SchwartzMap.dense_hasCompactSupport
    T_L.continuous T_S.continuous fun φ hcs ↦ by
      have hcs' : HasCompactSupport (φ : ℝ → ℂ) := hcs
      have hres := Q.zero_fourier_sum_eq_freq_sum hreal hexp hcs' (φ.smooth ⊤)
      change S_L (SchwartzMap.fourierTransformCLM ℂ φ) = T_S φ
      rw [SchwartzMap.fourierTransformCLM_apply]
      change (∑' t : Λ, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * (𝓕 φ) t.1) = _
      simp_rw [SchwartzMap.fourier_coe]
      exact hres.2.2.2)
  exact DFunLike.congr_fun h_eq ψ

private lemma hasCompactSupport_sub_left {φ : ℝ → ℂ} (hcs : HasCompactSupport φ) (t : ℝ) :
    HasCompactSupport (fun u : ℝ ↦ φ (t - u)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset_closedBall hcs
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall t R) fun u hu ↦ ?_
  by_contra hnot
  apply hu
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot ?_
  have hcb := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_sub_comm] at hcb
  simpa [Metric.mem_closedBall, Real.dist_eq] using hcb

private lemma hasCompactSupport_sub_right {φ : ℝ → ℂ} (hcs : HasCompactSupport φ) (x : ℝ) :
    HasCompactSupport (fun t : ℝ ↦ φ (t - x)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset_closedBall hcs
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R) fun t ht ↦ ?_
  by_contra hnot
  apply ht
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot ?_
  have hcb := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hcb
  simpa [Metric.mem_closedBall, Real.dist_eq] using hcb

private lemma zero_conv_isBohrAlmostPeriodic
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg)
    (hgrowth : HasLinearCoeffGrowth h)
    {φ : ℝ → ℂ} (hcs : HasCompactSupport φ) (hsm : ContDiff ℝ ∞ φ) :
    ODE.IsBohrAlmostPeriodic
      (fun t : ℝ ↦ ∑' x : {x : ℝ | Q x = 0},
        (analyticOrderNatAt (Q : ℂ → ℂ) (x.1 : ℂ) : ℂ) * φ (t - x.1)) := by
  let Φ : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap hsm
  have hconv_eq : ∀ t : ℝ,
      (∑' x : {x : ℝ | Q x = 0},
        (analyticOrderNatAt (Q : ℂ → ℂ) (x.1 : ℂ) : ℂ) * φ (t - x.1)) =
      (∑' γ : Set.Ioi (0 : ℝ),
        ((Complex.I * h γ / (2 * Real.pi)) * ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) γ) *
          Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (t : ℂ))) -
      (∑' γ : Set.Iio (0 : ℝ),
        ((Complex.I * h γ / (2 * Real.pi)) * ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) γ) *
          Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (t : ℂ))) +
      (Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 := by
    intro t
    have hcs_t : HasCompactSupport (fun u : ℝ ↦ φ (t - u)) := hasCompactSupport_sub_left hcs t
    have hsm_t : ContDiff ℝ ∞ (fun u : ℝ ↦ φ (t - u)) := hsm.comp (contDiff_const.sub contDiff_id)
    let Φ_t : 𝓢(ℝ, ℂ) := hcs_t.toSchwartzMap hsm_t
    let ψ_t : 𝓢(ℝ, ℂ) := 𝓕⁻ Φ_t
    have hres := schwartz_zero_fourier_sum_eq_freq_sum hreal hexp hgrowth ψ_t
    have hlhs : ∀ x : ℝ, ((𝓕 ψ_t : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x = φ (t - x) := fun x ↦ by
      dsimp only [ψ_t]
      rw [FourierTransform.fourier_fourierInv_eq Φ_t]
      rfl
    have hrhs : ∀ γ : ℝ, (ψ_t : ℝ → ℂ) γ =
        ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) γ *
          Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (t : ℂ)) := by
      intro γ
      dsimp only [ψ_t]
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', SchwartzMap.fourier_coe,
        Real.fourier_eq']
      have hchange :
          (∫ x : ℝ, Complex.exp ((↑(2 * Real.pi * inner ℝ x γ) * Complex.I)) • (Φ_t : ℝ → ℂ) x) =
            ∫ u : ℝ, Complex.exp ((↑(2 * Real.pi * ((t - u) * γ)) * Complex.I)) * φ u := by
        have hsub := MeasureTheory.integral_sub_left_eq_self
          (fun u : ℝ ↦ Complex.exp ((↑(2 * Real.pi * ((t - u) * γ)) * Complex.I)) * φ u) volume t
        refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hsub
        rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, sub_sub_cancel, mul_comm x γ]
        rfl
      rw [hchange]
      have hfactor : ∀ u : ℝ,
          Complex.exp ((↑(2 * Real.pi * ((t - u) * γ)) * Complex.I)) * φ u =
            Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (t : ℂ)) *
              (Complex.exp ((↑(-2 * Real.pi * (u * γ)) * Complex.I)) * φ u) := fun u ↦ by
        have hexp_eq :
            Complex.exp ((↑(2 * Real.pi * ((t - u) * γ)) * Complex.I)) =
              Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (t : ℂ)) *
                Complex.exp ((↑(-2 * Real.pi * (u * γ)) * Complex.I)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp_eq, mul_assoc]
      simp_rw [hfactor, integral_const_mul]
      rw [mul_comm (Complex.exp _)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm u γ]
      rfl
    simp_rw [hlhs, hrhs] at hres
    simpa [mul_assoc] using hres
  have hfn_eq :
      (fun t : ℝ ↦ ∑' x : {x : ℝ | Q x = 0},
        (analyticOrderNatAt (Q : ℂ → ℂ) (x.1 : ℂ) : ℂ) * φ (t - x.1)) =
      fun t : ℝ ↦
        (∑' γ : Set.Ioi (0 : ℝ),
          ((Complex.I * h γ / (2 * Real.pi)) * ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) γ) *
            Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (t : ℂ))) -
        (∑' γ : Set.Iio (0 : ℝ),
          ((Complex.I * h γ / (2 * Real.pi)) * ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) γ) *
            Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (t : ℂ))) +
        (Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 :=
    funext hconv_eq
  rw [hfn_eq]
  have hexp_norm : ∀ (γ : ℝ) (t : ℝ),
      ‖Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (t : ℂ))‖ = 1 := fun γ t ↦ by
    have hre : (2 * Real.pi * Complex.I * (γ : ℂ) * (t : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hap_pos : ODE.IsBohrAlmostPeriodic
      (fun t : ℝ ↦ ∑' γ : Set.Ioi (0 : ℝ),
        ((Complex.I * h γ / (2 * Real.pi)) * ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) γ) *
          Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (t : ℂ))) :=
    isBohrAlmostPeriodic_tsum_of_norm_summable
      (M := fun γ : Set.Ioi (0 : ℝ) ↦
        ‖(Complex.I * h γ / (2 * Real.pi)) * ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) γ‖)
      (fun γ ↦ isBohrAlmostPeriodic_cexp _ γ.1)
      (spectral_subset_schwartz_bound hgrowth (Set.Ioi (0 : ℝ)) (fun _ hγ ↦ hγ.ne') (𝓕 Φ)).1
      (fun γ t ↦ by rw [norm_mul, hexp_norm γ.1 t, mul_one])
  have hap_neg : ODE.IsBohrAlmostPeriodic
      (fun t : ℝ ↦ ∑' γ : Set.Iio (0 : ℝ),
        ((Complex.I * h γ / (2 * Real.pi)) * ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) γ) *
          Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (t : ℂ))) :=
    isBohrAlmostPeriodic_tsum_of_norm_summable
      (M := fun γ : Set.Iio (0 : ℝ) ↦
        ‖(Complex.I * h γ / (2 * Real.pi)) * ((𝓕 Φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) γ‖)
      (fun γ ↦ isBohrAlmostPeriodic_cexp _ γ.1)
      (spectral_subset_schwartz_bound hgrowth (Set.Iio (0 : ℝ)) (fun _ hγ ↦ hγ.ne) (𝓕 Φ)).1
      (fun γ t ↦ by rw [norm_mul, hexp_norm γ.1 t, mul_one])
  exact isBohrAlmostPeriodic_add (isBohrAlmostPeriodic_sub hap_pos hap_neg)
    (ODE.isBohrAlmostPeriodic_const _)

/-! ### 2. Arithmetic Progression Decomposition and Vanishing of Remainder `ν` -/

private lemma arithProg_subsingleton_of_finite {a₁ b₁ a₂ b₂ : ℝ}
    (hfin : (MeasureTheory.arithProgSet a₁ b₁ ∩ MeasureTheory.arithProgSet a₂ b₂).Finite) :
    (MeasureTheory.arithProgSet a₁ b₁ ∩ MeasureTheory.arithProgSet a₂ b₂).Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  by_contra hne
  obtain ⟨⟨n₁, hx₁₁⟩, ⟨m₁, hx₁₂⟩⟩ := hx₁
  obtain ⟨⟨n₂, hx₂₁⟩, ⟨m₂, hx₂₂⟩⟩ := hx₂
  let f : ℤ → ℝ := fun r ↦ x₁ + (r : ℝ) * (x₂ - x₁)
  have hinj : Function.Injective f := fun r₁ r₂ heq ↦ by
    have hmul : ((r₁ : ℝ) - (r₂ : ℝ)) * (x₂ - x₁) = 0 := by dsimp only [f] at heq; linarith
    have hdiff_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiff_ne))
  have hmem : ∀ r : ℤ,
      f r ∈ MeasureTheory.arithProgSet a₁ b₁ ∩ MeasureTheory.arithProgSet a₂ b₂ := by
    intro r
    refine ⟨⟨n₁ + r * (n₂ - n₁), ?_⟩, ⟨m₁ + r * (m₂ - m₁), ?_⟩⟩
    · dsimp only [f]; rw [hx₁₁, hx₂₁]; push_cast; ring
    · dsimp only [f]; rw [hx₁₂, hx₂₂]; push_cast; ring
  exact Set.infinite_of_injective_forall_mem hinj hmem hfin

private lemma periodic_conv_arithProg_isBohrAlmostPeriodic
    {a b : ℝ} (ha : 0 < a) (w : ℕ)
    {φ : ℝ → ℂ} (hcs : HasCompactSupport φ) (hsm : ContDiff ℝ ∞ φ) :
    ODE.IsBohrAlmostPeriodic
      (fun t : ℝ ↦ ∑' x : MeasureTheory.arithProgSet a b, (w : ℂ) * φ (t - x.1)) := by
  let e : ℤ ≃ MeasureTheory.arithProgSet a b :=
    { toFun := fun n ↦ ⟨a * (n : ℝ) + b, n, rfl⟩
      invFun := fun x ↦ x.2.choose
      left_inv := fun n ↦ by
        have hspec : a * (n : ℝ) + b = a * ((⟨a * (n : ℝ) + b, n, rfl⟩ :
            MeasureTheory.arithProgSet a b).2.choose : ℝ) + b :=
          (⟨a * (n : ℝ) + b, n, rfl⟩ : MeasureTheory.arithProgSet a b).2.choose_spec
        exact (Int.cast_injective (mul_left_cancel₀ ha.ne' (by linarith))).symm
      right_inv := fun x ↦ Subtype.ext x.2.choose_spec.symm }
  let P : ℝ → ℂ := fun t ↦ ∑' n : ℤ, (w : ℂ) * φ (t - (a * (n : ℝ) + b))
  have hP_eq :
      (fun t : ℝ ↦ ∑' x : MeasureTheory.arithProgSet a b, (w : ℂ) * φ (t - x.1)) = P := by
    ext t
    exact (e.tsum_eq fun x : MeasureTheory.arithProgSet a b ↦ (w : ℂ) * φ (t - x.1)).symm
  rw [hP_eq]
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset_closedBall hcs
  have hP_cont : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let M : ℤ := ⌈(|t₀| + 1 + R + |b|) / a⌉
    let F : Finset ℤ := Finset.Icc (-M) M
    have hlocal : P =ᶠ[𝓝 t₀] fun t : ℝ ↦ ∑ n ∈ F, (w : ℂ) * φ (t - (a * (n : ℝ) + b)) := by
      filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with
        t ht
      refine tsum_eq_sum fun n hn ↦ ?_
      have hnot : t - (a * (n : ℝ) + b) ∉ tsupport φ := fun hmem ↦ by
        have hcb := hR hmem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hcb
        have ht_bd : |t| ≤ |t₀| + 1 := abs_le.mpr
          ⟨by linarith [ht.1, neg_le_abs t₀], by linarith [ht.2, le_abs_self t₀]⟩
        have hbd : a * |(n : ℝ)| ≤ |t₀| + 1 + R + |b| := by
          calc a * |(n : ℝ)| = |a * (n : ℝ)| := by rw [abs_mul, abs_of_pos ha]
            _ = |(a * (n : ℝ) + b - t) + (t - b)| := by ring_nf
            _ ≤ |a * (n : ℝ) + b - t| + |t - b| := abs_add_le _ _
            _ ≤ R + (|t| + |b|) := add_le_add (by simpa [abs_sub_comm] using hcb)
                (by simpa using abs_sub_le t 0 b)
            _ ≤ |t₀| + 1 + R + |b| := by linarith
        have hM : |(n : ℝ)| ≤ (M : ℝ) := ((le_div_iff₀' ha).mpr hbd).trans (Int.le_ceil _)
        rw [← Int.cast_abs] at hM
        exact hn (Finset.mem_Icc.mpr (abs_le.mp (Int.cast_le.mp hM)))
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    have hfin_cont : Continuous fun t : ℝ ↦ ∑ n ∈ F, (w : ℂ) * φ (t - (a * (n : ℝ) + b)) :=
      continuous_finsetSum _ fun _ _ ↦
        continuous_const.mul (hsm.continuous.comp (continuous_id.sub continuous_const))
    exact hfin_cont.continuousAt.congr hlocal.symm
  have hP_per : Function.Periodic P a := fun t ↦ by
    dsimp only [P]
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun n : ℤ ↦ (w : ℂ) * φ (t - (a * (n : ℝ) + b)))]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.subRight_apply, Int.cast_sub, Int.cast_one]
    congr 2
    ring
  exact isBohrAlmostPeriodic_periodic hP_cont ha hP_per

private lemma zeroMultiplicity_eq_arithProg_sum
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg)
    (hgrowth : HasLinearCoeffGrowth h) :
    ∃ (N : ℕ) (w : Fin N → ℕ) (a b : Fin N → ℝ),
      (∀ j : Fin N, 0 < a j) ∧
      ∀ t : ℝ, analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) =
        ∑ j : Fin N, (MeasureTheory.arithProgSet (a j) (b j)).indicator (fun _ ↦ w j) t := by
  classical
  obtain ⟨K, hK⟩ := Q.bounded_zeroMultiplicity_of_hasOnlyRealZeros hreal
  have hfin_range := Q.finite_range_zeroMultiplicity_of_hasOnlyRealZeros hreal
  have hfm := Q.hasFourierMeasureLinearGrowth_zeroMultiplicity hreal hexp hgrowth
  have hlocfin := Q.isLocallyFiniteSet_zeroSet hreal
  let c : ℝ → ℂ := fun t ↦ (analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) : ℂ)
  have hsupp : Function.support c ⊆ {t : ℝ | Q t = 0} := fun t ht ↦ by
    simp only [Function.mem_support, ne_eq, Nat.cast_eq_zero, c] at ht
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero ht
  let K_set : Finset ℕ := Finset.Icc 1 K
  have hdecomp : ∀ k : K_set, ∃ (M : ℕ) (a b : Fin M → ℝ),
      (∀ m : Fin M, 0 < a m) ∧
      Pairwise (fun m₁ m₂ : Fin M ↦
        (MeasureTheory.arithProgSet (a m₁) (b m₁) ∩
          MeasureTheory.arithProgSet (a m₂) (b m₂)).Subsingleton ∧
        MeasureTheory.arithProgSet (a m₁) (b m₁) ≠
          MeasureTheory.arithProgSet (a m₂) (b m₂)) ∧
      (symmDiff {t : ℝ | c t = (k.1 : ℂ)}
        (⋃ m : Fin M, MeasureTheory.arithProgSet (a m) (b m))).Finite := by
    intro k
    have hk_ne : (k.1 : ℂ) ≠ 0 := by
      have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
      exact Nat.cast_ne_zero.mpr (by omega)
    exact meyer_quasicrystal_arithProg_decomp hlocfin hsupp hfin_range hfm hk_ne
  choose M₀ a₀ b₀ ha₀_pos ha₀_pair hsymm using hdecomp
  let Idx := Σ k : K_set, Fin (M₀ k)
  let N : ℕ := Fintype.card Idx
  let e : Idx ≃ Fin N := Fintype.equivFin Idx
  let w : Fin N → ℕ := fun j ↦ (e.symm j).1.1
  let a : Fin N → ℝ := fun j ↦ a₀ (e.symm j).1 (e.symm j).2
  let b : Fin N → ℝ := fun j ↦ b₀ (e.symm j).1 (e.symm j).2
  let L : Fin N → Set ℝ := fun j ↦ MeasureTheory.arithProgSet (a j) (b j)
  have ha_pos : ∀ j : Fin N, 0 < a j := fun j ↦ ha₀_pos (e.symm j).1 (e.symm j).2
  have hL_congr : ∀ {p₁ p₂ : Idx}, p₁ = p₂ →
      MeasureTheory.arithProgSet (a₀ p₁.1 p₁.2) (b₀ p₁.1 p₁.2) =
        MeasureTheory.arithProgSet (a₀ p₂.1 p₂.2) (b₀ p₂.1 p₂.2) := by
    rintro _ _ rfl; rfl
  have hL_pair : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → (L j₁ ∩ L j₂).Subsingleton := by
    intro j₁ j₂ hj
    rcases h₁ : e.symm j₁ with ⟨k₁, m₁⟩
    rcases h₂ : e.symm j₂ with ⟨k₂, m₂⟩
    have hp_ne : (⟨k₁, m₁⟩ : Idx) ≠ ⟨k₂, m₂⟩ := by
      rw [← h₁, ← h₂]
      exact e.symm.injective.ne hj
    by_cases hk : k₁ = k₂
    · subst hk
      have hm_ne : m₁ ≠ m₂ := fun hm ↦ hp_ne (by simp [hm])
      have hL₁ : L j₁ = MeasureTheory.arithProgSet (a₀ k₁ m₁) (b₀ k₁ m₁) := hL_congr h₁
      have hL₂ : L j₂ = MeasureTheory.arithProgSet (a₀ k₁ m₂) (b₀ k₁ m₂) := hL_congr h₂
      rw [hL₁, hL₂]
      exact (ha₀_pair k₁ hm_ne).1
    · have hinter_sub : L j₁ ∩ L j₂ ⊆
          symmDiff {t : ℝ | c t = (k₁.1 : ℂ)}
            (⋃ m, MeasureTheory.arithProgSet (a₀ k₁ m) (b₀ k₁ m)) ∪
          symmDiff {t : ℝ | c t = (k₂.1 : ℂ)}
            (⋃ m, MeasureTheory.arithProgSet (a₀ k₂ m) (b₀ k₂ m)) := by
        rintro x ⟨hx₁, hx₂⟩
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have hx₁' : x ∈ MeasureTheory.arithProgSet (a₀ k₁ m₁) (b₀ k₁ m₁) :=
          (hL_congr h₁ : L j₁ = _) ▸ hx₁
        have hx₂' : x ∈ MeasureTheory.arithProgSet (a₀ k₂ m₂) (b₀ k₂ m₂) :=
          (hL_congr h₂ : L j₂ = _) ▸ hx₂
        have hxU₁ : x ∈ ⋃ m, MeasureTheory.arithProgSet (a₀ k₁ m) (b₀ k₁ m) :=
          Set.mem_iUnion.mpr ⟨m₁, hx₁'⟩
        have hxU₂ : x ∈ ⋃ m, MeasureTheory.arithProgSet (a₀ k₂ m) (b₀ k₂ m) :=
          Set.mem_iUnion.mpr ⟨m₂, hx₂'⟩
        have hcx₁ : c x = (k₁.1 : ℂ) := by
          by_contra hne
          exact hnot.1 (Set.mem_symmDiff.mpr (Or.inr ⟨hxU₁, hne⟩))
        have hcx₂ : c x = (k₂.1 : ℂ) := by
          by_contra hne
          exact hnot.2 (Set.mem_symmDiff.mpr (Or.inr ⟨hxU₂, hne⟩))
        exact hk (Subtype.ext (Nat.cast_injective (hcx₁.symm.trans hcx₂)))
      exact arithProg_subsingleton_of_finite (((hsymm k₁).union (hsymm k₂)).subset hinter_sub)
  let ν : ℝ → ℂ := fun t ↦ c t - ∑ j : Fin N, if t ∈ L j then (w j : ℂ) else 0
  let S_ν : Set ℝ := {t : ℝ | ν t ≠ 0}
  have hS_ν_fin : S_ν.Finite := by
    have hcov : S_ν ⊆
        (⋃ k : K_set,
          symmDiff {t : ℝ | c t = (k.1 : ℂ)}
            (⋃ m, MeasureTheory.arithProgSet (a₀ k m) (b₀ k m))) ∪
        (⋃ p : {p : Fin N × Fin N // p.1 ≠ p.2}, L p.1.1 ∩ L p.1.2) := by
      intro t ht
      by_cases hinter : ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ t ∈ L j₁ ∧ t ∈ L j₂
      · obtain ⟨j₁, j₂, hj, h1, h2⟩ := hinter
        exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨⟨(j₁, j₂), hj⟩, h1, h2⟩)
      · push Not at hinter
        refine Set.mem_union_left _ (Set.mem_iUnion.mpr ?_)
        by_cases hex : ∃ j₀ : Fin N, t ∈ L j₀
        · obtain ⟨j₀, hj₀⟩ := hex
          have hsum_j₀ : (∑ j : Fin N, if t ∈ L j then (w j : ℂ) else 0) = (w j₀ : ℂ) := by
            rw [Finset.sum_eq_single j₀]
            · simp [hj₀]
            · intro j _ hj
              simp [hinter j₀ j hj.symm hj₀]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
          have hne_w : c t ≠ (w j₀ : ℂ) := by
            intro heq
            apply ht
            simp [ν, hsum_j₀, heq]
          let k₀ : K_set := (e.symm j₀).1
          refine ⟨k₀, Set.mem_symmDiff.mpr (Or.inr ⟨Set.mem_iUnion.mpr ⟨(e.symm j₀).2, hj₀⟩, ?_⟩)⟩
          exact hne_w
        · push Not at hex
          have hsum0 : (∑ j : Fin N, if t ∈ L j then (w j : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
          have hc_ne : c t ≠ 0 := by
            intro hc0
            apply ht
            simp [ν, hsum0, hc0]
          have hord_pos : 1 ≤ analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) :=
            Nat.pos_of_ne_zero fun h0 ↦ hc_ne (by simp [c, h0])
          let k₀ : K_set :=
            ⟨analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ), Finset.mem_Icc.mpr ⟨hord_pos, hK t⟩⟩
          refine ⟨k₀, Set.mem_symmDiff.mpr (Or.inl ⟨rfl, ?_⟩)⟩
          intro hm
          rw [Set.mem_iUnion] at hm
          obtain ⟨m, hm⟩ := hm
          have hLm : L (e ⟨k₀, m⟩) = MeasureTheory.arithProgSet (a₀ k₀ m) (b₀ k₀ m) :=
            hL_congr (e.symm_apply_apply ⟨k₀, m⟩)
          exact hex (e ⟨k₀, m⟩) (hLm.symm ▸ hm)
    have hU₁ : (⋃ k : K_set,
        symmDiff {t : ℝ | c t = (k.1 : ℂ)}
          (⋃ m, MeasureTheory.arithProgSet (a₀ k m) (b₀ k m))).Finite :=
      Set.finite_iUnion hsymm
    have hU₂ : (⋃ p : {p : Fin N × Fin N // p.1 ≠ p.2}, L p.1.1 ∩ L p.1.2).Finite :=
      Set.finite_iUnion fun p ↦ (hL_pair p.1.1 p.1.2 p.2).finite
    exact (hU₁.union hU₂).subset hcov
  have hν_conv_zero : ∀ {φ : ℝ → ℂ}, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ∀ t : ℝ, ∑ x ∈ hS_ν_fin.toFinset, ν x * φ (t - x) = 0 := by
    intro φ hcs hsm
    obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset_closedBall hcs
    have hconv_eq : ∀ t : ℝ,
        (∑ x ∈ hS_ν_fin.toFinset, ν x * φ (t - x)) =
          (∑' x : {x : ℝ | Q x = 0},
            (analyticOrderNatAt (Q : ℂ → ℂ) (x.1 : ℂ) : ℂ) * φ (t - x.1)) -
          ∑ j : Fin N, ∑' x : L j, (w j : ℂ) * φ (t - x.1) := by
      intro t
      have hQ_ball_fin : ({x : ℝ | Q x = 0} ∩ Metric.closedBall t R).Finite :=
        ProbabilityTheory.isLocallyFiniteSet_iff.mp hlocfin Metric.isBounded_closedBall
      have hL_ball_fin : ∀ j : Fin N, (L j ∩ Metric.closedBall t R).Finite := by
        intro j
        let M : ℤ := ⌈(|t| + R + |b j|) / a j⌉
        have hcov : L j ∩ Metric.closedBall t R ⊆
            ((Finset.Icc (-M) M : Finset ℤ) : Set ℤ).image
              (fun n : ℤ ↦ a j * (n : ℝ) + b j) := by
          rintro x ⟨⟨n, rfl⟩, hx⟩
          rw [Metric.mem_closedBall, Real.dist_eq] at hx
          have hbd : a j * |(n : ℝ)| ≤ |t| + R + |b j| := by
            calc a j * |(n : ℝ)| = |a j * (n : ℝ)| := by rw [abs_mul, abs_of_pos (ha_pos j)]
              _ = |(a j * (n : ℝ) + b j - t) + (t - b j)| := by ring_nf
              _ ≤ |a j * (n : ℝ) + b j - t| + |t - b j| := abs_add_le _ _
              _ ≤ R + (|t| + |b j|) := add_le_add hx (by simpa using abs_sub_le t 0 (b j))
              _ = |t| + R + |b j| := by ring
          have hM : |(n : ℝ)| ≤ (M : ℝ) :=
            ((le_div_iff₀' (ha_pos j)).mpr hbd).trans (Int.le_ceil _)
          rw [← Int.cast_abs] at hM
          exact ⟨n, Finset.mem_Icc.mpr (abs_le.mp (Int.cast_le.mp hM)), rfl⟩
        exact ((Finset.finite_toSet _).image _).subset hcov
      let U : Finset ℝ := hS_ν_fin.toFinset ∪ hQ_ball_fin.toFinset ∪
        Finset.univ.biUnion fun j ↦ (hL_ball_fin j).toFinset
      have hφ_ball : ∀ x : ℝ, φ (t - x) ≠ 0 → x ∈ Metric.closedBall t R := by
        intro x hx
        by_contra hnot
        apply hx
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot ?_
        have hcb := hR hmem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_sub_comm] at hcb
        simpa [Metric.mem_closedBall, Real.dist_eq] using hcb
      have hsum_Q :
          (∑' x : {x : ℝ | Q x = 0},
            (analyticOrderNatAt (Q : ℂ → ℂ) (x.1 : ℂ) : ℂ) * φ (t - x.1)) =
            ∑ x ∈ U, c x * φ (t - x) := by
        have hsupp_Q : Function.support (fun x : ℝ ↦ c x * φ (t - x)) ⊆ {x : ℝ | Q x = 0} := by
          intro x hx
          exact hsupp (Function.mem_support.mpr fun h0 ↦ hx (by simp [h0]))
        change (∑' x : {x : ℝ | Q x = 0}, c x.1 * φ (t - x.1)) = ∑ x ∈ U, c x * φ (t - x)
        rw [tsum_subtype_eq_of_support_subset hsupp_Q, tsum_eq_sum (s := U)]
        intro x hx
        by_cases hφ0 : φ (t - x) = 0
        · simp [hφ0]
        · by_cases hxQ : Q x = 0
          · exact False.elim (hx (Finset.mem_union_left _ (Finset.mem_union_right _
              (hQ_ball_fin.mem_toFinset.mpr ⟨hxQ, hφ_ball x hφ0⟩))))
          · have hc0 : c x = 0 := by
              by_contra hc_ne
              exact hxQ (hsupp (Function.mem_support.mpr hc_ne))
            simp [hc0]
      have hsum_L : ∀ j : Fin N,
          (∑' x : L j, (w j : ℂ) * φ (t - x.1)) =
            ∑ x ∈ U, (if x ∈ L j then (w j : ℂ) else 0) * φ (t - x) := by
        intro j
        have hsupp_L : Function.support
            (fun x : ℝ ↦ (if x ∈ L j then (w j : ℂ) else 0) * φ (t - x)) ⊆ L j := by
          intro x hx
          by_contra hnot
          apply hx
          simp [hnot]
        have hsub_eq :
            (∑' x : L j, (w j : ℂ) * φ (t - x.1)) =
              ∑' x : L j, (if x.1 ∈ L j then (w j : ℂ) else 0) * φ (t - x.1) :=
          tsum_congr fun x ↦ by simp [x.2]
        rw [hsub_eq, tsum_subtype_eq_of_support_subset hsupp_L, tsum_eq_sum (s := U)]
        intro x hx
        by_cases hφ0 : φ (t - x) = 0
        · simp [hφ0]
        · by_cases hxL : x ∈ L j
          · exact False.elim (hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_univ j, (hL_ball_fin j).mem_toFinset.mpr ⟨hxL, hφ_ball x hφ0⟩⟩)))
          · simp [hxL]
      have hsum_ν :
          (∑ x ∈ hS_ν_fin.toFinset, ν x * φ (t - x)) = ∑ x ∈ U, ν x * φ (t - x) := by
        refine Finset.sum_subset (Finset.Subset.trans (Finset.subset_union_left)
          Finset.subset_union_left) fun x _ hx ↦ ?_
        have hν0 : ν x = 0 := by
          by_contra hne
          exact hx (hS_ν_fin.mem_toFinset.mpr hne)
        simp [hν0]
      rw [hsum_ν, hsum_Q]
      simp_rw [hsum_L]
      rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [ν]
      rw [← Finset.sum_mul]
      ring
    have hap_diff : ODE.IsBohrAlmostPeriodic
        (fun t : ℝ ↦ ∑ x ∈ hS_ν_fin.toFinset, ν x * φ (t - x)) := by
      have hfn : (fun t : ℝ ↦ ∑ x ∈ hS_ν_fin.toFinset, ν x * φ (t - x)) =
          fun t : ℝ ↦
            (∑' x : {x : ℝ | Q x = 0},
              (analyticOrderNatAt (Q : ℂ → ℂ) (x.1 : ℂ) : ℂ) * φ (t - x.1)) -
            ∑ j : Fin N, ∑' x : L j, (w j : ℂ) * φ (t - x.1) := funext hconv_eq
      rw [hfn]
      exact isBohrAlmostPeriodic_sub (zero_conv_isBohrAlmostPeriodic hreal hexp hgrowth hcs hsm)
        (isBohrAlmostPeriodic_finset_sum Finset.univ fun j _ ↦
          periodic_conv_arithProg_isBohrAlmostPeriodic (ha_pos j) (w j) hcs hsm)
    have hcs_conv : HasCompactSupport
        (fun t : ℝ ↦ ∑ x ∈ hS_ν_fin.toFinset, ν x * φ (t - x)) := by
      have hfn_sum : (∑ x ∈ hS_ν_fin.toFinset, fun t : ℝ ↦ ν x * φ (t - x)) =
          fun t : ℝ ↦ ∑ x ∈ hS_ν_fin.toFinset, ν x * φ (t - x) :=
        funext fun t ↦ Finset.sum_apply t _ _
      rw [← hfn_sum]
      exact HasCompactSupport.finset_sum fun x _ ↦ (hasCompactSupport_sub_right hcs x).mul_left
    have hzero := eq_zero_of_isBohrAlmostPeriodic_of_hasCompactSupport hap_diff hcs_conv
    intro t
    exact congrFun hzero t
  have hν_zero : ∀ t₀ : ℝ, ν t₀ = 0 := by
    intro t₀
    by_cases ht₀ : t₀ ∈ S_ν
    · let F_other : Finset ℝ := hS_ν_fin.toFinset.erase t₀
      let δ : ℝ := if hF : F_other.Nonempty then min 1 (F_other.inf' hF fun x ↦ |t₀ - x|) else 1
      have hδ : 0 < δ := by
        dsimp only [δ]
        split_ifs with hF
        · refine lt_min zero_lt_one ((Finset.lt_inf'_iff hF).mpr fun x hx ↦ ?_)
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hx).symm)
        · exact zero_lt_one
      obtain ⟨b_fn, hb_tsupp, hb_cs, hb_sm, _, hb_zero⟩ :=
        exists_contDiff_tsupport_subset (s := Metric.ball (0 : ℝ) δ) (x := (0 : ℝ))
          (n := (⊤ : ℕ∞)) (Metric.ball_mem_nhds 0 hδ)
      let φ : ℝ → ℂ := fun u ↦ (b_fn u : ℂ)
      have hcs : HasCompactSupport φ := hb_cs.comp_left Complex.ofReal_zero
      have hsm : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hb_sm
      have hsum0 := hν_conv_zero hcs hsm t₀
      have hcollapse : (∑ x ∈ hS_ν_fin.toFinset, ν x * φ (t₀ - x)) = ν t₀ := by
        rw [Finset.sum_eq_single t₀]
        · simp [φ, hb_zero]
        · intro x hx hne
          have hxF : x ∈ F_other := Finset.mem_erase.mpr ⟨hne, hx⟩
          have hδ_le : δ ≤ |t₀ - x| := by
            dsimp only [δ]
            split_ifs with hF2
            · exact (min_le_right _ _).trans (Finset.inf'_le _ hxF)
            · exact False.elim (hF2 ⟨x, hxF⟩)
          have hnot_ball : t₀ - x ∉ Metric.ball (0 : ℝ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
            exact hδ_le
          have hb0 : b_fn (t₀ - x) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_ball (hb_tsupp hm)
          simp [φ, hb0]
        · intro hnot; exact False.elim (hnot (hS_ν_fin.mem_toFinset.mpr ht₀))
      rwa [hcollapse] at hsum0
    · by_contra hne
      exact ht₀ hne
  refine ⟨N, w, a, b, ha_pos, fun t ↦ ?_⟩
  have heq_ℂ : c t = ∑ j : Fin N, if t ∈ L j then (w j : ℂ) else 0 := sub_eq_zero.mp (hν_zero t)
  have heq_cast : (analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) : ℂ) =
      ((∑ j : Fin N, (MeasureTheory.arithProgSet (a j) (b j)).indicator
        (fun _ ↦ w j) t : ℕ) : ℂ) := by
    simpa [c, L, Set.indicator_apply] using heq_ℂ
  exact Nat.cast_injective heq_cast

/-! ### 3. Sine Product Reconstruction and Main Theorems -/

/-- **Sufficiency direction of Favorov's theorem**: if an absolutely
convergent `DirichletSeries` `Q` has only real zeros and its logarithmic-derivative half-plane
expansion `HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg` satisfies the linear coefficient growth
bound `HasLinearCoeffGrowth h`, then `Q` is a finite product of sines
(`IsFiniteProductOfSines`). -/
theorem DirichletSeries.sufficiency_of_linearCoeffGrowth
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg)
    (hgrowth : HasLinearCoeffGrowth h) :
    IsFiniteProductOfSines (Q : ℂ → ℂ) := by
  classical
  obtain ⟨N, w, a, b, ha_pos, hord⟩ := zeroMultiplicity_eq_arithProg_sum hreal hexp hgrowth
  let Idx := Σ j : Fin N, Fin (w j)
  let N' : ℕ := Fintype.card Idx
  let e : Idx ≃ Fin N' := Fintype.equivFin Idx
  let α : Fin N' → ℝ := fun i ↦ Real.pi / a (e.symm i).1
  let β : Fin N' → ℝ := fun i ↦ -(Real.pi * b (e.symm i).1 / a (e.symm i).1)
  have hα : ∀ i : Fin N', 0 < α i := fun i ↦ div_pos Real.pi_pos (ha_pos (e.symm i).1)
  have hsin_iff : ∀ (j : Fin N) (t : ℝ),
      Complex.sin (((Real.pi / a j : ℝ) : ℂ) * (t : ℂ) +
        ((-(Real.pi * b j / a j) : ℝ) : ℂ)) = 0 ↔
        t ∈ MeasureTheory.arithProgSet (a j) (b j) := by
    intro j t
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sin, Complex.ofReal_eq_zero,
      Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hmul : (k : ℝ) * Real.pi * a j =
          (Real.pi / a j * t + -(Real.pi * b j / a j)) * a j := congrArg (· * a j) hk
      have hpi_mul : Real.pi * (a j * (k : ℝ) + b j) = Real.pi * t := by
        have ha_ne := (ha_pos j).ne'
        calc Real.pi * (a j * (k : ℝ) + b j)
            = (k : ℝ) * Real.pi * a j + Real.pi * b j := by ring
          _ = (Real.pi / a j * t + -(Real.pi * b j / a j)) * a j + Real.pi * b j := by rw [hmul]
          _ = Real.pi * t := by field_simp [ha_ne]; ring
      exact (mul_left_cancel₀ Real.pi_pos.ne' hpi_mul).symm
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      have ha_ne := (ha_pos j).ne'
      field_simp [ha_ne]
      ring
  refine isFiniteProductOfSines_of_order_eq_sinProd hreal (β := β) hα fun t ↦ ?_
  rw [hord t]
  have hsum_sin :
      (∑ i : Fin N',
        if Complex.sin ((α i : ℂ) * (t : ℂ) + (β i : ℂ)) = 0 then (1 : ℕ) else 0) =
      ∑ p : Idx,
        if t ∈ MeasureTheory.arithProgSet (a p.1) (b p.1) then (1 : ℕ) else 0 := by
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
    simp only [α, β, hsin_iff (e.symm i).1 t]
  rw [hsum_sin, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Set.indicator_apply]
  split_ifs <;> simp

/-- **Favorov's main characterization theorem**: given any half-plane
logarithmic-derivative expansion `HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg` of a real-rooted
`DirichletSeries` `Q`, `Q` is a finite product of sines if and only if `h` satisfies the linear
coefficient growth condition `HasLinearCoeffGrowth h`. -/
theorem DirichletSeries.isFiniteProductOfSines_iff_hasLinearCoeffGrowth
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg) :
    IsFiniteProductOfSines (Q : ℂ → ℂ) ↔ HasLinearCoeffGrowth h := by
  refine ⟨fun hsin ↦ ?_, Q.sufficiency_of_linearCoeffGrowth hreal hexp⟩
  obtain ⟨h', h₀Pos', h₀Neg', hexp', hgrowth'⟩ := necessity_of_isFiniteProductOfSines hreal hsin
  obtain ⟨_, _, heq⟩ := Q.eqOn_of_hasLogDerivHalfPlaneExpansion hexp hexp'
  have hcongr : ∀ r : ℝ,
      (fun γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0} ↦ ‖h γ.1‖) = fun γ ↦ ‖h' γ.1‖ := fun r ↦
    funext fun γ ↦ congrArg norm (heq γ.1 γ.2.2)
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [hcongr r]
    exact hgrowth'.1 r hr
  · obtain ⟨C, hC, r₀, hr₀, hbd⟩ := hgrowth'.2
    refine ⟨C, hC, r₀, hr₀, fun r hr ↦ ?_⟩
    rw [hcongr r]
    exact hbd r hr

/-- Existential characterization combining the half-plane expansion remark and Favorov's main
theorem: a real-rooted `DirichletSeries` `Q` is a finite product of sines if and only if there
exist `h, h₀Pos, h₀Neg` satisfying `HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg` and
`HasLinearCoeffGrowth h`. -/
theorem DirichletSeries.isFiniteProductOfSines_iff_exists_logDeriv_linearGrowth
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    IsFiniteProductOfSines (Q : ℂ → ℂ) ↔
      ∃ (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ),
        HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg ∧ HasLinearCoeffGrowth h :=
  ⟨necessity_of_isFiniteProductOfSines hreal,
   fun ⟨_, _, _, hexp, hgrowth⟩ ↦ Q.sufficiency_of_linearCoeffGrowth hreal hexp hgrowth⟩

/-- Existence of half-plane logarithmic-derivative expansions for any real-rooted finite
exponential polynomial `P : ExpPoly` via `DirichletSeries.ofExpPoly P`. -/
theorem ExpPoly.exists_logDerivHalfPlaneExpansion_of_hasOnlyRealZeros
    {P : ExpPoly} (hreal : HasOnlyRealZeros (P : ℂ → ℂ)) :
    ∃ (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ),
      HasLogDerivHalfPlaneExpansion (DirichletSeries.ofExpPoly P) h h₀Pos h₀Neg :=
  DirichletSeries.exists_logDerivHalfPlaneExpansion_of_hasOnlyRealZeros
    (fun z hz ↦ hreal z (by simpa [DirichletSeries.ofExpPoly_apply] using hz))

/-- **Favorov's main theorem for finite exponential polynomials**: given any half-plane
logarithmic-derivative expansion of `DirichletSeries.ofExpPoly P` for a real-rooted `P : ExpPoly`,
`P` is a finite product of sines if and only if `HasLinearCoeffGrowth h` holds. -/
theorem ExpPoly.isFiniteProductOfSines_iff_hasLinearCoeffGrowth
    {P : ExpPoly} (hreal : HasOnlyRealZeros (P : ℂ → ℂ))
    {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion (DirichletSeries.ofExpPoly P) h h₀Pos h₀Neg) :
    IsFiniteProductOfSines (P : ℂ → ℂ) ↔ HasLinearCoeffGrowth h := by
  have hreal' : HasOnlyRealZeros ((DirichletSeries.ofExpPoly P : DirichletSeries) : ℂ → ℂ) :=
    fun z hz ↦ hreal z (by simpa [DirichletSeries.ofExpPoly_apply] using hz)
  have hfn : (P : ℂ → ℂ) = ((DirichletSeries.ofExpPoly P : DirichletSeries) : ℂ → ℂ) :=
    funext fun z ↦ (DirichletSeries.ofExpPoly_apply P z).symm
  rw [hfn]
  exact DirichletSeries.isFiniteProductOfSines_iff_hasLinearCoeffGrowth hreal' hexp

/-- Existential characterization for finite exponential polynomials: a real-rooted `P : ExpPoly`
is a finite product of sines if and only if `DirichletSeries.ofExpPoly P` admits a half-plane
logarithmic-derivative expansion with linear coefficient growth. -/
theorem ExpPoly.isFiniteProductOfSines_iff_exists_logDeriv_linearGrowth
    {P : ExpPoly} (hreal : HasOnlyRealZeros (P : ℂ → ℂ)) :
    IsFiniteProductOfSines (P : ℂ → ℂ) ↔
      ∃ (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ),
        HasLogDerivHalfPlaneExpansion (DirichletSeries.ofExpPoly P) h h₀Pos h₀Neg ∧
          HasLinearCoeffGrowth h := by
  have hreal' : HasOnlyRealZeros ((DirichletSeries.ofExpPoly P : DirichletSeries) : ℂ → ℂ) :=
    fun z hz ↦ hreal z (by simpa [DirichletSeries.ofExpPoly_apply] using hz)
  have hfn : (P : ℂ → ℂ) = ((DirichletSeries.ofExpPoly P : DirichletSeries) : ℂ → ℂ) :=
    funext fun z ↦ (DirichletSeries.ofExpPoly_apply P z).symm
  rw [hfn]
  exact DirichletSeries.isFiniteProductOfSines_iff_exists_logDeriv_linearGrowth hreal'

/-- Joint non-degenerate verification of Favorov's main theorem on the non-periodic two-sine
product `twoSineProductSeries`: it has only real zeros, admits a half-plane logarithmic-derivative
expansion with linear coefficient growth, satisfies `IsFiniteProductOfSines` via the sufficiency
theorem, and satisfies the main equivalence for any half-plane expansion. -/
theorem twoSineProductSeries_main_theorem :
    HasOnlyRealZeros (twoSineProductSeries : ℂ → ℂ) ∧
    (∃ (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ),
      HasLogDerivHalfPlaneExpansion twoSineProductSeries h h₀Pos h₀Neg ∧
        HasLinearCoeffGrowth h) ∧
    IsFiniteProductOfSines (twoSineProductSeries : ℂ → ℂ) ∧
    (∀ {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ},
      HasLogDerivHalfPlaneExpansion twoSineProductSeries h h₀Pos h₀Neg →
      (IsFiniteProductOfSines (twoSineProductSeries : ℂ → ℂ) ↔ HasLinearCoeffGrowth h)) := by
  refine ⟨twoSineProductSeries_hasOnlyRealZeros, twoSineProductSeries_necessity,
    ?_, fun hexp ↦
      DirichletSeries.isFiniteProductOfSines_iff_hasLinearCoeffGrowth
        twoSineProductSeries_hasOnlyRealZeros hexp⟩
  obtain ⟨_, _, _, hexp, hgrowth⟩ := twoSineProductSeries_necessity
  exact DirichletSeries.sufficiency_of_linearCoeffGrowth
    twoSineProductSeries_hasOnlyRealZeros hexp hgrowth

end Papers.arxiv_2411_07190
