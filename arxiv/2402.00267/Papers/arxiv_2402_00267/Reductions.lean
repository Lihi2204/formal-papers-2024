module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Gautam Kamath, Argyris Mouzakis,
   Vikrant Singhal, "Not All Learnable Distribution Classes are Privately Learnable",
   arXiv:2402.00267, https://arxiv.org/abs/2402.00267. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00267.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reductions Between Density Estimation and Binary Product Mean Estimation

This module formalizes Lemmas 3.1 and 3.2
and Remark 3.6 of Bun, Kamath, Mouzakis, and Singhal,
*Not All Learnable Distribution Classes are Privately Learnable* (`arXiv:2402.00267`).

## Main definitions

* `Papers.arxiv_2402_00267.sampleKernel`, `preprocessDataset`: the row-wise randomized
  pre-processing kernel converting i.i.d. samples from a binary product distribution into i.i.d.
  samples from `D_{w, d, p}`.
* `Papers.arxiv_2402_00267.projectToTrapdoorClass`: TV-distance projection from any distribution
  on `AmbientSample` onto the compact class `H_{w, d}` (Remark 3.6).

## Main results

* `reduction1`, `reduction1_general`, `reduction1_prob`: Lemma 3.1, extracting an `ℓ₁` parameter
  estimator from a proper density
  estimator for `H_{w, d}` while preserving `(ε, δ)`-DP.
* `reduction2`, `reduction2_construct`: Lemma 3.2, transferring sample-complexity lower bounds
  from `ℓ₁` binary product
  mean estimation to density estimation for `H_{w, d}`.
* `Papers.arxiv_2402_00267.improper_to_proper_dp`: Remark 3.6,
  converting an improper `(ε, δ)`-DP learner into a proper one for `H_{w, d}` at a factor-of-2
  error cost.
-/

public section

namespace Papers.arxiv_2402_00267

open scoped ENNReal BigOperators
open Cslib.Privacy Cslib.Probability

/-! ### Lemma 3.1: From Proper Density Estimation to `ℓ₁` Parameter Estimation -/

/-- General-weight form of Lemma 3.1: given a proper `(ε, δ)`-DP density estimator `M` for
`H_{w, d}` (`w < 1`), post-processing by `extractMean w d` preserves `(ε, δ)`-DP, outputs vectors
in `[0, 1]^d`, and converts expected TV error `≤ α` into expected `ℓ₁` error `≤ d * α / (1 - w)`. -/
theorem reduction1_general {d n : ℕ} (hd : 2 ≤ d) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hw1 : w < 1) {ε α : ℝ} {δ : ℝ≥0∞}
    (M : (Fin n → Sample d) → PMF (PMF (Sample d)))
    (hDP : IsHammingDP M ε δ)
    (hproper : ∀ X, ∀ μ ∈ (M X).support, μ ∈ trapdoorClass w hw d hd) :
    let T : (Fin n → Sample d) → PMF (Fin d → ℝ) := fun X => (M X).map (extractMean w d)
    IsHammingDP T ε δ ∧
      (∀ X, ∀ q ∈ (T X).support, InUnitCube d q) ∧
      (∀ (p : Fin d → ℝ) (hp : InUnitCube d p),
        pmfExpect
          ((Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw (by omega) p hp)).bind M)
          (fun μ => tvDistPMF μ (trapdoorDist w hw (by omega) p hp)) ≤ α →
        pmfExpect
          ((Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw (by omega) p hp)).bind T)
          (fun q => l1Dist q p) ≤ (d : ℝ) * α / (1 - w)) := by
  classical
  intro T
  refine ⟨post_processing_det hDP (extractMean w d), ?_, ?_⟩
  · intro X q hq
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨μ, hμ, rfl⟩
    exact extractMean_inUnitCube_of_mem hw1 (hproper X μ hμ)
  · intro p hp hTV
    let μX : PMF (Fin n → Sample d) :=
      Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw (by omega) p hp)
    have hTbind : μX.bind T = (μX.bind M).map (extractMean w d) := by
      rw [PMF.map_bind]
    have hcoeff_pos : 0 < (1 - w) / (d : ℝ) :=
      div_pos (sub_pos.mpr hw1) (Nat.cast_pos.mpr (by omega))
    have hsupp_l1 : ∀ μ ∈ (μX.bind M).support,
        (1 - w) / (d : ℝ) * l1Dist (extractMean w d μ) p ≤
          tvDistPMF μ (trapdoorDist w hw (by omega) p hp) := by
      intro μ hμ
      rw [PMF.mem_support_bind_iff] at hμ
      rcases hμ with ⟨X, _, hμX⟩
      rcases mem_trapdoorClass_iff.mp (hproper X μ hμX) with ⟨q, hq, rfl⟩
      rw [extractMean_trapdoorDist w hw hw1 (by omega) q hq]
      exact l1Dist_le_of_tvDistPMF_trapdoorDist hq hp
    have hl1_bdd : ∀ μ, |l1Dist (extractMean w d μ) p| ≤
        (d : ℝ) * ((d : ℝ) / (1 - w) + 1) := fun μ => by
      rw [abs_of_nonneg (l1Dist_nonneg _ _)]
      exact l1Dist_extractMean_le hw1 hp μ
    have hTV_bdd : ∀ μ, |tvDistPMF μ (trapdoorDist w hw (by omega) p hp)| ≤ 1 := fun μ => by
      rw [abs_of_nonneg (tvDistPMF_nonneg _ _)]
      exact tvDistPMF_le_one _ _
    have hscaled :
        (1 - w) / (d : ℝ) * pmfExpect (μX.bind T) (fun q => l1Dist q p) ≤
          pmfExpect (μX.bind M) (fun μ => tvDistPMF μ (trapdoorDist w hw (by omega) p hp)) := by
      rw [hTbind]
      have hmap_eq :
          pmfExpect ((μX.bind M).map (extractMean w d)) (fun q => l1Dist q p) =
            pmfExpect (μX.bind M) (fun μ => l1Dist (extractMean w d μ) p) := by
        have hsupp_bound :
            pmfExpect ((μX.bind M).map (extractMean w d)) (fun q => l1Dist q p) =
              pmfExpect ((μX.bind M).map (extractMean w d))
                (fun q => min (l1Dist q p) (d : ℝ)) := by
          refine pmfExpect_congr_support _ fun q hq => ?_
          rw [PMF.mem_support_map_iff] at hq
          rcases hq with ⟨μ, hμ, rfl⟩
          rw [PMF.mem_support_bind_iff] at hμ
          rcases hμ with ⟨X, _, hμX⟩
          have hqCube := extractMean_inUnitCube_of_mem hw1 (hproper X μ hμX)
          exact (min_eq_left (l1Dist_le_card_of_inUnitCube hqCube hp)).symm
        rw [hsupp_bound, pmfExpect_map _ _ (B := (d : ℝ)) (fun q => by
          rw [abs_of_nonneg (le_min (l1Dist_nonneg q p) (Nat.cast_nonneg d))]
          exact min_le_right _ _)]
        refine pmfExpect_congr_support _ fun μ hμ => ?_
        rw [PMF.mem_support_bind_iff] at hμ
        rcases hμ with ⟨X, _, hμX⟩
        have hqCube := extractMean_inUnitCube_of_mem hw1 (hproper X μ hμX)
        exact min_eq_left (l1Dist_le_card_of_inUnitCube hqCube hp)
      rw [hmap_eq, ← pmfExpect_const_mul]
      have hscaled_bdd : ∀ μ,
          |(1 - w) / (d : ℝ) * l1Dist (extractMean w d μ) p| ≤
            (1 - w) / (d : ℝ) * ((d : ℝ) * ((d : ℝ) / (1 - w) + 1)) := fun μ => by
        rw [abs_mul, abs_of_pos hcoeff_pos]
        exact mul_le_mul_of_nonneg_left (hl1_bdd μ) hcoeff_pos.le
      have hcongr :
          pmfExpect (μX.bind M) (fun μ => (1 - w) / (d : ℝ) * l1Dist (extractMean w d μ) p) =
            pmfExpect (μX.bind M) (fun μ =>
              if μ ∈ (μX.bind M).support then
                (1 - w) / (d : ℝ) * l1Dist (extractMean w d μ) p else 0) :=
        pmfExpect_congr_support _ fun μ hμ => (ite_eq_left hμ).symm
      rw [hcongr]
      refine pmfExpect_mono _ (fun μ => by
        by_cases hμ : μ ∈ (μX.bind M).support
        · rw [ite_eq_left hμ]
          exact hscaled_bdd μ
        · rw [ite_eq_right hμ, abs_zero]
          have h1 : 0 ≤ (d : ℝ) / (1 - w) + 1 :=
            add_nonneg (div_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hw.2)) zero_le_one
          exact mul_nonneg hcoeff_pos.le (mul_nonneg (Nat.cast_nonneg d) h1)) hTV_bdd fun μ => ?_
      by_cases hμ : μ ∈ (μX.bind M).support
      · rw [ite_eq_left hμ]
        exact hsupp_l1 μ hμ
      · rw [ite_eq_right hμ]
        exact tvDistPMF_nonneg _ _
    have hle := hscaled.trans hTV
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_pos : (0 : ℝ) < 1 - w := sub_pos.mpr hw1
    rw [le_div_iff₀ hw_pos]
    have hmul := (mul_le_mul_iff_right₀ hd_pos).mpr hle
    have hcancel : (1 - w) / (d : ℝ) *
        pmfExpect (μX.bind T) (fun q => l1Dist q p) * (d : ℝ) =
        pmfExpect (μX.bind T) (fun q => l1Dist q p) * (1 - w) := by
      field_simp
    linarith

/-- Lemma 3.1: for `d ≥ 2`, `α ∈ [0, 1]`, and a proper `(ε, δ)`-DP
mechanism `M` for `H_{α/2, d}`, deterministic extraction yields an `(ε, δ)`-DP mechanism
outputting `p̂ ∈ [0, 1]^d` whose expected `ℓ₁` error is at most `2 * d * α` whenever `M` has
expected TV error at most `α`. -/
theorem reduction1 {d n : ℕ} (hd : 2 ≤ d) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {δ : ℝ≥0∞}
    (M : (Fin n → Sample d) → PMF (PMF (Sample d)))
    (hDP : IsHammingDP M ε δ)
    (hproper : ∀ X, ∀ μ ∈ (M X).support,
      μ ∈ trapdoorClass (α / 2) ⟨by linarith, by linarith⟩ d hd) :
    let hw : α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let T : (Fin n → Sample d) → PMF (Fin d → ℝ) := fun X => (M X).map (extractMean (α / 2) d)
    IsHammingDP T ε δ ∧
      (∀ X, ∀ q ∈ (T X).support, InUnitCube d q) ∧
      (∀ (p : Fin d → ℝ) (hp : InUnitCube d p),
        pmfExpect
          ((Cslib.Probability.PMF.pi
            (fun _ : Fin n => trapdoorDist (α / 2) hw (by omega) p hp)).bind M)
          (fun μ => tvDistPMF μ (trapdoorDist (α / 2) hw (by omega) p hp)) ≤ α →
        pmfExpect
          ((Cslib.Probability.PMF.pi
            (fun _ : Fin n => trapdoorDist (α / 2) hw (by omega) p hp)).bind T)
          (fun q => l1Dist q p) ≤ 2 * (d : ℝ) * α) := by
  have hw : α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hw1 : α / 2 < 1 := by linarith
  obtain ⟨h1, h2, h3⟩ := reduction1_general hd hw hw1 M hDP hproper
  refine ⟨h1, h2, fun p hp hTV => (h3 p hp hTV).trans ?_⟩
  have hden_pos : 0 < 1 - α / 2 := by linarith
  have hdα : 0 ≤ (d : ℝ) * α := mul_nonneg (Nat.cast_nonneg d) hα0
  rw [div_le_iff₀ hden_pos]
  nlinarith

/-- High-probability companion of Lemma 3.1: if `M` is proper on `H_{w, d}` (`w ≤ 1/2`) and
satisfies `Pr[d_TV(M(X), D_{w,d,p}) ≤ α] ≥ q`, then `extractMean w d` yields
`Pr[‖p̂ - p‖₁ ≤ 2 * d * α] ≥ q`. -/
theorem reduction1_prob {d n : ℕ} (hd : 2 ≤ d) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hw_half : w ≤ 1 / 2) {α : ℝ} {q : ℝ≥0∞}
    (M : (Fin n → Sample d) → PMF (PMF (Sample d)))
    (hproper : ∀ X, ∀ μ ∈ (M X).support, μ ∈ trapdoorClass w hw d hd)
    (p : Fin d → ℝ) (hp : InUnitCube d p)
    (hprob : q ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
        trapdoorDist w hw (by omega) p hp)).bind M).toOuterMeasure
        {μ | tvDistPMF μ (trapdoorDist w hw (by omega) p hp) ≤ α}) :
    q ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw (by omega) p hp)).bind
        (fun X => (M X).map (extractMean w d))).toOuterMeasure
        {r | l1Dist r p ≤ 2 * (d : ℝ) * α} := by
  classical
  let μX := Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw (by omega) p hp)
  have hbind : μX.bind (fun X => (M X).map (extractMean w d)) =
      (μX.bind M).map (extractMean w d) := by rw [PMF.map_bind]
  rw [hbind, PMF.toOuterMeasure_map_apply]
  refine hprob.trans ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun μ => ?_
  by_cases hsupp : μ ∈ (μX.bind M).support
  · by_cases hgood : tvDistPMF μ (trapdoorDist w hw (by omega) p hp) ≤ α
    · have hmem : μ ∈ extractMean w d ⁻¹' {r | l1Dist r p ≤ 2 * (d : ℝ) * α} := by
        rw [PMF.mem_support_bind_iff] at hsupp
        rcases hsupp with ⟨X, _, hμX⟩
        rcases mem_trapdoorClass_iff.mp (hproper X μ hμX) with ⟨r, hr, rfl⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq,
          extractMean_trapdoorDist w hw (by linarith) (by omega) r hr]
        have hle := (l1Dist_le_of_tvDistPMF_trapdoorDist hr hp).trans hgood
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul := (mul_le_mul_iff_right₀ hd_pos).mpr hle
        have hcancel : (d : ℝ) * ((1 - w) / (d : ℝ) * l1Dist r p) = (1 - w) * l1Dist r p := by
          field_simp
        rw [hcancel] at hmul
        nlinarith [l1Dist_nonneg r p]
      rw [Set.indicator_of_mem hgood, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hgood]
      exact zero_le
  · have hzero : (μX.bind M) μ = 0 := (PMF.apply_eq_zero_iff _ μ).mpr hsupp
    rw [Set.indicator_apply, Set.indicator_apply, hzero]
    split_ifs <;> rfl

/-! ### Lemma 3.2: Pre-Processing Reduction from Binary Product Estimation -/

/-- The single-sample randomized kernel from the proof of Lemma 3.2 (`main.tex:478-480`): given
`x ∈ {0, 1}^d`, output `Sum.inl x` with probability `w`, and with probability `1 - w` pick
`j ∈ Fin d` uniformly at random and output `Sum.inr (j, x j)`. -/
noncomputable def sampleKernel (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) {d : ℕ} (hd : 0 < d)
    (x : Fin d → Bool) : PMF (Sample d) :=
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  (bernoulliPMF w hw).bind fun c =>
    if c then PMF.pure (Sum.inl x)
    else (PMF.uniformOfFintype (Fin d)).map fun j => Sum.inr (j, x j)

/-- Pushing a binary product distribution `P_p` through `sampleKernel w hw hd` yields `D_{w, d, p}`
exactly. -/
theorem bernoulliProduct_bind_sampleKernel (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) {d : ℕ}
    (hd : 0 < d) (p : Fin d → ℝ) (hp : InUnitCube d p) :
    (bernoulliProduct p hp).bind (sampleKernel w hw hd) = trapdoorDist w hw hd p hp := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  ext s
  cases s with
  | inl v =>
    rw [trapdoorDist_apply_inl, PMF.bind_apply, tsum_fintype]
    have hkern (x : Fin d → Bool) :
        sampleKernel w hw hd x (Sum.inl v) = if v = x then ENNReal.ofReal w else 0 := by
      unfold sampleKernel
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      have h2 : ((PMF.uniformOfFintype (Fin d)).map fun j =>
          (Sum.inr (j, x j) : Sample d)) (Sum.inl v) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro j; simp
      simp [h2, PMF.pure_apply]
    simp_rw [hkern]
    rw [Finset.sum_eq_single v]
    · simp [mul_comm]
    · intro x _ hxv; simp [Ne.symm hxv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  | inr jb =>
    rcases jb with ⟨j, b⟩
    rw [trapdoorDist_apply_inr, signedComponentPMF_apply, PMF.bind_apply, tsum_fintype]
    have hkern (x : Fin d → Bool) :
        sampleKernel w hw hd x (Sum.inr (j, b)) =
          ENNReal.ofReal (1 - w) * (d : ℝ≥0∞)⁻¹ * (if b = x j then 1 else 0) := by
      unfold sampleKernel
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      have h1 : (PMF.pure (Sum.inl x) : PMF (Sample d)) (Sum.inr (j, b)) = 0 := by
        simp [PMF.pure_apply]
      have h2 : ((PMF.uniformOfFintype (Fin d)).map fun k =>
          (Sum.inr (k, x k) : Sample d)) (Sum.inr (j, b)) =
          (d : ℝ≥0∞)⁻¹ * (if b = x j then 1 else 0) := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single j]
        · simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Sum.inr.injEq, Prod.mk.injEq,
            true_and]
          split_ifs <;> simp
        · intro k _ hkj
          have : Sum.inr (j, b) ≠ (Sum.inr (k, x k) : Sample d) := by
            intro h; exact hkj (congrArg Prod.fst (Sum.inr.inj h)).symm
          simp [this]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp [h1, h2]
    simp_rw [hkern]
    have hsum :
        ∑ x : Fin d → Bool,
            bernoulliProduct p hp x *
              (ENNReal.ofReal (1 - w) * (d : ℝ≥0∞)⁻¹ * (if b = x j then 1 else 0)) =
          ENNReal.ofReal (1 - w) * (d : ℝ≥0∞)⁻¹ *
            ((bernoulliProduct p hp).map (fun x => x j) b) := by
      rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hsum, bernoulliProduct_map_eval p hp j, mul_assoc]

/-- Row-wise dataset pre-processing kernel mapping `X ∈ ({0, 1}^d)^n` to `Y ∈ (Sample d)^n`. -/
noncomputable def preprocessDataset (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) {d : ℕ} (hd : 0 < d)
    (n : ℕ) (X : Fin n → Fin d → Bool) : PMF (Fin n → Sample d) :=
  Cslib.Probability.PMF.pi (fun i => sampleKernel w hw hd (X i))

/-- Pushing `P_p^{⊗ n}` through `preprocessDataset` produces `D_{w, d, p}^{⊗ n}` identically. -/
theorem pi_bernoulliProduct_bind_preprocessDataset (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    {d : ℕ} (hd : 0 < d) (n : ℕ) (p : Fin d → ℝ) (hp : InUnitCube d p) :
    (Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct p hp)).bind
        (preprocessDataset w hw hd n) =
      Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw hd p hp) := by
  unfold preprocessDataset
  rw [← Cslib.Probability.PMF.pi_bind]
  congr 1
  funext i
  exact bernoulliProduct_bind_sampleKernel w hw hd p hp

/-- Constructive reduction from a proper `(ε, δ)`-DP density estimator `M` on `H_{w, d}` to an
`(ε, δ)`-DP parameter estimator `T` for binary product distributions over `{0, 1}^d`. -/
theorem reduction2_construct {d n : ℕ} (hd : 2 ≤ d) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hw1 : w < 1) {ε α : ℝ} {δ : ℝ≥0∞}
    (M : (Fin n → Sample d) → PMF (PMF (Sample d)))
    (hDP : IsHammingDP M ε δ)
    (hproper : ∀ X, ∀ μ ∈ (M X).support, μ ∈ trapdoorClass w hw d hd) :
    let T : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ) :=
      fun X => (preprocessDataset w hw (by omega) n X).bind fun Y =>
        (M Y).map (extractMean w d)
    IsHammingDP T ε δ ∧
      (∀ X, ∀ q ∈ (T X).support, InUnitCube d q) ∧
      (∀ (p : Fin d → ℝ) (hp : InUnitCube d p),
        pmfExpect
          ((Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw (by omega) p hp)).bind M)
          (fun μ => tvDistPMF μ (trapdoorDist w hw (by omega) p hp)) ≤ α →
        pmfExpect
          ((Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct p hp)).bind T)
          (fun q => l1Dist q p) ≤ (d : ℝ) * α / (1 - w)) := by
  intro T
  obtain ⟨hDP1, hCube1, hAcc1⟩ := reduction1_general hd hw hw1 M hDP hproper
  refine ⟨preprocess_rowwise_dp hDP1 (sampleKernel w hw (by omega)), ?_, ?_⟩
  · intro X q hq
    rw [PMF.mem_support_bind_iff] at hq
    rcases hq with ⟨Y, _, hqY⟩
    exact hCube1 Y q hqY
  · intro p hp hTV
    have hlaw :
        (Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct p hp)).bind T =
          (Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw (by omega) p hp)).bind
            fun Y => (M Y).map (extractMean w d) := by
      dsimp only [T]
      rw [← PMF.bind_bind, pi_bernoulliProduct_bind_preprocessDataset]
    rw [hlaw]
    exact hAcc1 p hp hTV

/-- Lemma 3.2: any sample-complexity lower bound `n ≥ n₀` for
`(ε, δ)`-DP `ℓ₁` mean estimation (error `≤ 2 d α`) of binary product distributions over `{0, 1}^d`
transfers directly to proper `(ε, δ)`-DP density estimation (TV error `≤ α`) for `H_{α/2, d}`. -/
theorem reduction2 {d n n₀ : ℕ} (hd : 2 ≤ d) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {δ : ℝ≥0∞}
    (p : Fin d → ℝ) (hp : InUnitCube d p)
    (hLB : ∀ (T : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)),
      IsHammingDP T ε δ →
      (∀ X, ∀ q ∈ (T X).support, InUnitCube d q) →
      pmfExpect
        ((Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct p hp)).bind T)
        (fun q => l1Dist q p) ≤ 2 * (d : ℝ) * α →
      n₀ ≤ n)
    (M : (Fin n → Sample d) → PMF (PMF (Sample d)))
    (hDP : IsHammingDP M ε δ)
    (hproper : ∀ X, ∀ μ ∈ (M X).support,
      μ ∈ trapdoorClass (α / 2) ⟨by linarith, by linarith⟩ d hd)
    (hTV : pmfExpect
      ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
        trapdoorDist (α / 2) ⟨by linarith, by linarith⟩ (by omega) p hp)).bind M)
      (fun μ => tvDistPMF μ
        (trapdoorDist (α / 2) ⟨by linarith, by linarith⟩ (by omega) p hp)) ≤ α) :
    n₀ ≤ n := by
  have hw : α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hw1 : α / 2 < 1 := by linarith
  obtain ⟨hTDP, hTCube, hTAcc⟩ := reduction2_construct hd hw hw1 M hDP hproper
  refine hLB _ hTDP hTCube ((hTAcc p hp hTV).trans ?_)
  have hden_pos : 0 < 1 - α / 2 := by linarith
  have hdα : 0 ≤ (d : ℝ) * α := mul_nonneg (Nat.cast_nonneg d) hα0
  rw [div_le_iff₀ hden_pos]
  nlinarith

/-! ### Remark 3.6: Converting Improper Learners to Proper Learners via TV Projection -/

private noncomputable def clampUnit {d : ℕ} (p : Fin d → ℝ) : Fin d → ℝ :=
  fun j => max 0 (min 1 (p j))

private theorem clampUnit_inUnitCube {d : ℕ} (p : Fin d → ℝ) : InUnitCube d (clampUnit p) :=
  fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clampUnit_eq_of_mem {d : ℕ} {p : Fin d → ℝ} (hp : InUnitCube d p) :
    clampUnit p = p := by
  funext j
  unfold clampUnit
  rw [min_eq_right (hp j).2, max_eq_right (hp j).1]

private theorem continuous_clampUnit {d : ℕ} (j : Fin d) :
    Continuous (fun p : Fin d → ℝ => clampUnit p j) := by
  unfold clampUnit
  exact continuous_const.max (continuous_const.min (continuous_apply j))

/-- Total variation distance from an arbitrary `μ : PMF AmbientSample` to
`trapdoorDistAmbient w hw d hd p hp` equals a finite sum over `Sample d`. -/
private theorem tvDistPMF_ambient_eq_sum (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) (hd : 2 ≤ d) (μ : PMF AmbientSample) (p : Fin d → ℝ) (hp : InUnitCube d p) :
    tvDistPMF μ (trapdoorDistAmbient w hw d hd p hp) =
      ∑ x : Sample d,
        max ((trapdoorDist w hw (by omega) p hp x).toReal - (μ (embedSample d hd x)).toReal) 0 := by
  rw [tvDistPMF_comm, tvDistPMF_eq_tsum_tsub]
  have htsub_toReal (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
      (a - b).toReal = max (a.toReal - b.toReal) 0 := by
    rcases le_total a b with h | h
    · rw [tsub_eq_zero_of_le h, ENNReal.toReal_zero, eq_comm, max_eq_right]
      exact sub_nonpos.mpr (ENNReal.toReal_mono hb h)
    · rw [ENNReal.toReal_sub_of_le h ha, eq_comm, max_eq_left]
      exact sub_nonneg.mpr (ENNReal.toReal_mono ha h)
  have htsum_eq :
      ∑' y : AmbientSample, (trapdoorDistAmbient w hw d hd p hp y - μ y) =
        ∑ x : Sample d, (trapdoorDist w hw (by omega) p hp x - μ (embedSample d hd x)) := by
    classical
    rw [tsum_eq_sum (s := Finset.univ.image (embedSample d hd))]
    · rw [Finset.sum_image (fun a _ b _ h => embedSample_injective d hd h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [trapdoorDistAmbient_apply_embed]
    · intro y hy
      have hnot : y ∉ Set.range (embedSample d hd) := by
        rintro ⟨x, rfl⟩
        exact hy (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      rw [trapdoorDistAmbient_apply_not_mem_range w hw d hd p hp hnot, zero_tsub]
  rw [htsum_eq, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ =>
      htsub_toReal _ _ (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · intro x _
    exact ne_top_of_le_ne_top (PMF.apply_ne_top _ _) tsub_le_self

private theorem continuous_sum_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_prod_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `p ↦ tvDistPMF μ (trapdoorDistAmbient w hw d hd (clampUnit p) ...)` on `ℝ^d`. -/
private theorem continuous_tvDistPMF_ambient (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) (hd : 2 ≤ d) (μ : PMF AmbientSample) :
    Continuous (fun p : Fin d → ℝ =>
      tvDistPMF μ (trapdoorDistAmbient w hw d hd (clampUnit p) (clampUnit_inUnitCube p))) := by
  simp_rw [tvDistPMF_ambient_eq_sum]
  refine continuous_sum_finset _ fun x _ => Continuous.max ?_ continuous_const
  refine Continuous.sub ?_ continuous_const
  cases x with
  | inl v =>
    simp_rw [trapdoorDist_toReal_inl, bernoulliProduct_toReal]
    refine continuous_const.mul (continuous_prod_finset _ fun j _ => ?_)
    cases v j
    · exact continuous_const.sub (continuous_clampUnit j)
    · exact continuous_clampUnit j
  | inr jb =>
    rcases jb with ⟨j, b⟩
    cases b
    · simp_rw [trapdoorDist_toReal_inr_false]
      exact continuous_const.mul (continuous_const.sub (continuous_clampUnit j))
    · simp_rw [trapdoorDist_toReal_inr_true]
      exact continuous_const.mul (continuous_clampUnit j)

/-- Existence of a closest distribution in `H_{w, d}` (in TV distance) to any
`μ : PMF AmbientSample`, by compactness of `[0, 1]^d`. -/
theorem exists_closest_trapdoorDist (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (hd : 2 ≤ d)
    (μ : PMF AmbientSample) :
    ∃ (p : Fin d → ℝ) (hp : InUnitCube d p),
      ∀ (q : Fin d → ℝ) (hq : InUnitCube d q),
        tvDistPMF μ (trapdoorDistAmbient w hw d hd p hp) ≤
          tvDistPMF μ (trapdoorDistAmbient w hw d hd q hq) := by
  let S : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hcomp : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : S.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  let f : (Fin d → ℝ) → ℝ := fun p =>
    tvDistPMF μ (trapdoorDistAmbient w hw d hd (clampUnit p) (clampUnit_inUnitCube p))
  obtain ⟨p, hpS, hpMin⟩ :=
    hcomp.exists_isMinOn hne (continuous_tvDistPMF_ambient w hw d hd μ).continuousOn
  have hp : InUnitCube d p := fun j => hpS j (Set.mem_univ j)
  refine ⟨p, hp, fun q hq => ?_⟩
  have hqS : q ∈ S := fun j _ => hq j
  have hle : f p ≤ f q := hpMin hqS
  have hfp : f p = tvDistPMF μ (trapdoorDistAmbient w hw d hd p hp) := by
    dsimp only [f]
    congr 2
    exact clampUnit_eq_of_mem hp
  have hfq : f q = tvDistPMF μ (trapdoorDistAmbient w hw d hd q hq) := by
    dsimp only [f]
    congr 2
    exact clampUnit_eq_of_mem hq
  rwa [hfp, hfq] at hle

/-- Deterministic TV-distance projection from an arbitrary distribution `μ : PMF AmbientSample` onto
the fixed-dimension class `H_{w, d}` (Remark 3.6). -/
noncomputable def projectToTrapdoorClass (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (hd : 2 ≤ d)
    (μ : PMF AmbientSample) : PMF (Sample d) :=
  let h := exists_closest_trapdoorDist w hw d hd μ
  trapdoorDist w hw (by omega) h.choose h.choose_spec.choose

/-- `projectToTrapdoorClass` always outputs an element of `trapdoorClass w hw d hd`. -/
theorem projectToTrapdoorClass_mem (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (hd : 2 ≤ d)
    (μ : PMF AmbientSample) :
    projectToTrapdoorClass w hw d hd μ ∈ trapdoorClass w hw d hd := by
  unfold projectToTrapdoorClass
  exact mem_trapdoorClass_iff.mpr ⟨_, _, rfl⟩

/-- Triangle-inequality factor-of-2 guarantee for `projectToTrapdoorClass` (Remark 3.6):
`d_TV(project(μ), D_{w,d,p}) ≤ 2 * d_TV(μ, D_{w,d,p})`. -/
theorem tvDistPMF_projectToTrapdoorClass_le (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (d : ℕ)
    (hd : 2 ≤ d) (μ : PMF AmbientSample) (p : Fin d → ℝ) (hp : InUnitCube d p) :
    tvDistPMF (projectToTrapdoorClass w hw d hd μ) (trapdoorDist w hw (by omega) p hp) ≤
      2 * tvDistPMF μ (trapdoorDistAmbient w hw d hd p hp) := by
  let h := exists_closest_trapdoorDist w hw d hd μ
  have hproj : projectToTrapdoorClass w hw d hd μ =
      trapdoorDist w hw (by omega) h.choose h.choose_spec.choose := rfl
  rw [hproj, ← tvDistPMF_map_injective _ _ (embedSample_injective d hd),
    ← trapdoorDistAmbient_eq_map, ← trapdoorDistAmbient_eq_map]
  have hmin := h.choose_spec.choose_spec p hp
  calc
    tvDistPMF (trapdoorDistAmbient w hw d hd h.choose h.choose_spec.choose)
        (trapdoorDistAmbient w hw d hd p hp)
        ≤ tvDistPMF (trapdoorDistAmbient w hw d hd h.choose h.choose_spec.choose) μ +
          tvDistPMF μ (trapdoorDistAmbient w hw d hd p hp) :=
        tvDistPMF_triangle _ μ _
    _ = tvDistPMF μ (trapdoorDistAmbient w hw d hd h.choose h.choose_spec.choose) +
        tvDistPMF μ (trapdoorDistAmbient w hw d hd p hp) := by rw [tvDistPMF_comm]
    _ ≤ tvDistPMF μ (trapdoorDistAmbient w hw d hd p hp) +
        tvDistPMF μ (trapdoorDistAmbient w hw d hd p hp) := add_le_add hmin le_rfl
    _ = 2 * tvDistPMF μ (trapdoorDistAmbient w hw d hd p hp) := by ring

/-- Remark 3.6: an improper `(ε, δ)`-DP learner on
`AmbientSample` with TV error `≤ α` and success probability `≥ q` for every `D ∈ H_{w, d}` yields
a proper `(ε, δ)`-DP learner on `Sample d` with TV error `≤ 2 * α` and success probability `≥ q`. -/
theorem improper_to_proper_dp {d n : ℕ} (hd : 2 ≤ d) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    {ε α : ℝ} {δ q : ℝ≥0∞}
    (M : (Fin n → AmbientSample) → PMF (PMF AmbientSample))
    (hDP : IsHammingDP M ε δ) :
    let M' : (Fin n → Sample d) → PMF (PMF (Sample d)) :=
      fun X => (M (fun i => embedSample d hd (X i))).map (projectToTrapdoorClass w hw d hd)
    IsHammingDP M' ε δ ∧
      (∀ X, ∀ μ ∈ (M' X).support, μ ∈ trapdoorClass w hw d hd) ∧
      (∀ (p : Fin d → ℝ) (hp : InUnitCube d p),
        q ≤ ((Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw (by omega) p hp)).bind
              (fun X => M (fun i => embedSample d hd (X i)))).toOuterMeasure
              {μ | tvDistPMF μ (trapdoorDistAmbient w hw d hd p hp) ≤ α} →
        q ≤ ((Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw (by omega) p hp)).bind
              M').toOuterMeasure
              {μ | tvDistPMF μ (trapdoorDist w hw (by omega) p hp) ≤ 2 * α}) := by
  intro M'
  have hcomp : IsHammingDP (fun X : Fin n → Sample d => M (fun i => embedSample d hd (X i))) ε δ :=
    hDP.comp (D' := Fin n → Sample d) (Adj' := HammingAdjacent)
      (fun X i => embedSample d hd (X i)) fun X Y hXY i hi j hj =>
        hXY (fun h => hi (congrArg (embedSample d hd) h))
          (fun h => hj (congrArg (embedSample d hd) h))
  refine ⟨post_processing_det hcomp (projectToTrapdoorClass w hw d hd), ?_, ?_⟩
  · intro X μ hμ
    rw [PMF.mem_support_map_iff] at hμ
    rcases hμ with ⟨ν, _, rfl⟩
    exact projectToTrapdoorClass_mem w hw d hd ν
  · intro p hp hprob
    let μX := Cslib.Probability.PMF.pi (fun _ : Fin n => trapdoorDist w hw (by omega) p hp)
    have hbind : μX.bind M' =
        (μX.bind fun X => M (fun i => embedSample d hd (X i))).map
          (projectToTrapdoorClass w hw d hd) := by
      rw [PMF.map_bind]
    rw [hbind, PMF.toOuterMeasure_map_apply]
    refine hprob.trans (MeasureTheory.measure_mono fun ν hν => ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hν ⊢
    exact (tvDistPMF_projectToTrapdoorClass_le w hw d hd ν p hp).trans (by linarith)

end Papers.arxiv_2402_00267
