module

public import Papers.arxiv_2409_10817.RemainderSequence

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vanishing of Iterated Moment-Block Derivative Series (`arXiv:2409.10817v1`, Section 3)

This module proves the distributional vanishing series identity needed in the proof of Theorem
1.1(2) in Section 3 (`main.tex` lines 656–666) of Masato Hoshino's *"A note on the Taylor
estimates of iterated paraproducts"* (`arXiv:2409.10817v1`):

* `tendsto_sum_dyadicMul_momentBlock_zero`: for $k \neq 0$, $|\ell_1| < \alpha - |k|$, and
  $|\ell_1 + \ell_2| < \alpha + \beta$, the series
  $\sum_{j=0}^\infty \partial^{\ell_1 + k} f \cdot \partial^{\ell_2} \Delta_{j-1}^k g$
  converges to $0$ in $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$.
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal LineDeriv NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section MomentProductVanishing

variable {d : ℕ}

private theorem hasTemperateGrowth_of_dyadicBlock {R s : ℝ}
    {uSeq : ℕ → CoordinateSpace d → ℂ} (hu : IsDyadicBlockSeq R s ∞ ∞ uSeq) (m : ℕ) :
    (uSeq m).HasTemperateGrowth := by
  refine ⟨hu.2.1 m, fun n ↦ ⟨0, ∑ r : Fin n → Fin d,
    bernsteinConst d (fun i ↦ (List.ofFn r).count i) * R ^ n * dyadicNorm s ∞ ∞ uSeq *
      ((2 : ℝ) ^ (-(s - n))) ^ m, fun x ↦ ?_⟩⟩
  simp only [pow_zero, mul_one]
  refine (norm_iteratedFDeriv_le_sum_partialDeriv
    ((hu.2.1 m).of_le (by exact_mod_cast le_top)) x).trans ?_
  refine Finset.sum_le_sum fun r _ ↦ ?_
  let kM : MultiIndex d := fun i ↦ (List.ofFn r).count i
  have hperm : (List.ofFn r).Perm (multiIndexToWord kM) := by
    rw [List.perm_iff_count]; intro i; simp [kM]
  have hdeg : kM.degree = n := by
    have hl := hperm.length_eq
    rw [List.length_ofFn, length_multiIndexToWord] at hl
    exact hl.symm
  have hpd := isDyadicBlockSeq_partialDerivSeq kM hu
  have hle := norm_dyadicBlock_le hpd.1 m x
  refine hle.trans ?_
  calc (2 : ℝ) ^ (-((m : ℝ) * (s - kM.degree))) *
        dyadicNorm (s - kM.degree) ∞ ∞ (partialDerivSeq kM uSeq)
      ≤ ((2 : ℝ) ^ (-(s - n))) ^ m *
          (bernsteinConst d kM * R ^ kM.degree * dyadicNorm s ∞ ∞ uSeq) := by
        refine mul_le_mul ?_ hpd.2 (dyadicNorm_nonneg _ _ _ _) (by positivity)
        rw [hdeg, ← Real.rpow_mul_natCast zero_le_two, mul_comm (-(s - (n : ℝ))) (m : ℝ), mul_neg]
    _ = bernsteinConst d kM * R ^ n * dyadicNorm s ∞ ∞ uSeq * ((2 : ℝ) ^ (-(s - n))) ^ m := by
        rw [hdeg]; ring

private theorem summable_geom_prod {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun p : ℕ × ℕ ↦ C * (r ^ p.1 * r ^ p.2) := by
  rw [summable_prod_of_nonneg fun p ↦
    mul_nonneg hC (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _))]
  refine ⟨fun m ↦ ((summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ m)).mul_left C, ?_⟩
  simp_rw [tsum_mul_left]
  exact ((summable_geometric_of_lt_one hr0 hr1).mul_right _).mul_left C

private theorem integrable_norm_partialDeriv_schwartz (ℓ : MultiIndex d)
    (φ : 𝓢(CoordinateSpace d, ℂ)) :
    Integrable (fun x : CoordinateSpace d ↦ ‖partialDeriv ℓ (φ : CoordinateSpace d → ℂ) x‖)
      volume := by
  have heq : (fun x : CoordinateSpace d ↦ ‖partialDeriv ℓ (φ : CoordinateSpace d → ℂ) x‖) =
      fun x ↦ ‖(partialDerivSchwartz ℓ φ : CoordinateSpace d → ℂ) x‖ := by
    ext x
    rw [coe_partialDerivSchwartz]
  rw [heq]
  exact (partialDerivSchwartz ℓ φ).integrable.norm

private theorem continuous_partialDeriv_schwartz (ℓ : MultiIndex d)
    (φ : 𝓢(CoordinateSpace d, ℂ)) :
    Continuous (partialDeriv ℓ (φ : CoordinateSpace d → ℂ)) := by
  have heq : partialDeriv ℓ (φ : CoordinateSpace d → ℂ) =
      (partialDerivSchwartz ℓ φ : CoordinateSpace d → ℂ) := by
    ext x
    rw [coe_partialDerivSchwartz]
  rw [heq]
  exact (partialDerivSchwartz ℓ φ).continuous

private theorem norm_ibp_piece_le {R₁ R₂ s₁ s₂ δ₂ : ℝ} {ℓ₂ : MultiIndex d}
    {USeq vSeq : ℕ → CoordinateSpace d → ℂ} (hUSeq : IsDyadicBlockSeq R₁ s₁ ∞ ∞ USeq)
    (hvSeq : IsDyadicBlockSeq R₂ s₂ ∞ ∞ vSeq)
    (hδ₂ : 0 < δ₂) (hdmax : 0 ≤ max 0 ((ℓ₂.degree : ℝ) - s₁))
    (hσ_eq : 2 * δ₂ = s₂ - max 0 ((ℓ₂.degree : ℝ) - s₁))
    (φ : 𝓢(CoordinateSpace d, ℂ)) {m j : ℕ} (hmj : m < j) :
    ‖∫ x : CoordinateSpace d,
        partialDeriv ℓ₂ (fun y ↦ USeq m y * (φ : CoordinateSpace d → ℂ) y) x * vSeq j x‖ ≤
      ((∑ r ∈ MultiIndex.iicFinset ℓ₂,
          (MultiIndex.choose ℓ₂ r : ℝ) *
            dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
            ∫ x : CoordinateSpace d,
              ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖ ∂volume) *
          dyadicNorm s₂ ∞ ∞ vSeq) *
        ((2 : ℝ) ^ (-δ₂)) ^ m * ((2 : ℝ) ^ (-δ₂)) ^ j := by
  let dmax : ℝ := max 0 ((ℓ₂.degree : ℝ) - s₁)
  let Cr_fn : MultiIndex d → ℝ := fun r ↦
    (MultiIndex.choose ℓ₂ r : ℝ) * dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
      ∫ x : CoordinateSpace d, ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖ ∂volume
  have hCr_nn (r : MultiIndex d) : 0 ≤ Cr_fn r :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (dyadicNorm_nonneg _ _ _ _))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  have hint_r (r : MultiIndex d) :
      Integrable (fun x : CoordinateSpace d ↦
        ((MultiIndex.choose ℓ₂ r : ℝ) *
          (dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
            (2 : ℝ) ^ (-((m : ℝ) * (s₁ - r.degree)))) *
          ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖) *
        (dyadicNorm s₂ ∞ ∞ vSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂)))) volume := by
    have hlin : (fun x : CoordinateSpace d ↦
        ((MultiIndex.choose ℓ₂ r : ℝ) *
          (dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
            (2 : ℝ) ^ (-((m : ℝ) * (s₁ - r.degree)))) *
          ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖) *
        (dyadicNorm s₂ ∞ ∞ vSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂)))) =
        fun x ↦ ((MultiIndex.choose ℓ₂ r : ℝ) *
          (dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
            (2 : ℝ) ^ (-((m : ℝ) * (s₁ - r.degree)))) *
          (dyadicNorm s₂ ∞ ∞ vSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂)))) *
          ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖ := by
      ext x; ring
    rw [hlin]
    exact (integrable_norm_partialDeriv_schwartz (ℓ₂ - r) φ).const_mul _
  have hint_ibp : Integrable (fun x : CoordinateSpace d ↦
      ∑ r ∈ MultiIndex.iicFinset ℓ₂,
        ((MultiIndex.choose ℓ₂ r : ℝ) *
          (dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
            (2 : ℝ) ^ (-((m : ℝ) * (s₁ - r.degree)))) *
          ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖) *
        (dyadicNorm s₂ ∞ ∞ vSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂)))) volume :=
    integrable_finsetSum _ fun r _ ↦ hint_r r
  have hv_pt (x : CoordinateSpace d) :
      ‖vSeq j x‖ ≤ dyadicNorm s₂ ∞ ∞ vSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂)) := by
    simpa [mul_comm] using norm_dyadicBlock_le hvSeq j x
  have hpt_ibp : ∀ᵐ x ∂volume,
      ‖partialDeriv ℓ₂ (fun y ↦ USeq m y * (φ : CoordinateSpace d → ℂ) y) x * vSeq j x‖ ≤
        ∑ r ∈ MultiIndex.iicFinset ℓ₂,
          ((MultiIndex.choose ℓ₂ r : ℝ) *
            (dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
              (2 : ℝ) ^ (-((m : ℝ) * (s₁ - r.degree)))) *
            ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖) *
          (dyadicNorm s₂ ∞ ∞ vSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂))) := .of_forall fun x ↦ by
    rw [norm_mul, partialDeriv_mul ℓ₂ ((hUSeq.2.1 m).of_le (by exact_mod_cast le_top))
      ((φ.smooth ⊤).of_le (by exact_mod_cast le_top)) x, ← Finset.sum_mul]
    refine mul_le_mul ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_))
      (hv_pt x) (norm_nonneg _) (Finset.sum_nonneg fun r _ ↦ by
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (dyadicNorm_nonneg _ _ _ _) (by positivity))) (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_mul, ← mul_assoc]
    have hru := isDyadicBlockSeq_partialDerivSeq r hUSeq
    have hru_bd : ‖partialDeriv r (USeq m) x‖ ≤
        dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
          (2 : ℝ) ^ (-((m : ℝ) * (s₁ - r.degree))) := by
      simpa [mul_comm] using norm_dyadicBlock_le hru.1 m x
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hru_bd (Nat.cast_nonneg _))
      (norm_nonneg _)
  refine (norm_integral_le_of_norm_le hint_ibp hpt_ibp).trans ?_
  rw [integral_finsetSum _ fun r _ ↦ hint_r r]
  calc ∑ r ∈ MultiIndex.iicFinset ℓ₂,
        ∫ x : CoordinateSpace d,
          ((MultiIndex.choose ℓ₂ r : ℝ) *
            (dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
              (2 : ℝ) ^ (-((m : ℝ) * (s₁ - r.degree)))) *
            ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖) *
          (dyadicNorm s₂ ∞ ∞ vSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂)))
      = ∑ r ∈ MultiIndex.iicFinset ℓ₂,
          Cr_fn r * dyadicNorm s₂ ∞ ∞ vSeq *
            ((2 : ℝ) ^ (-((m : ℝ) * (s₁ - r.degree))) *
              (2 : ℝ) ^ (-((j : ℝ) * s₂))) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hlin : (fun x : CoordinateSpace d ↦
            ((MultiIndex.choose ℓ₂ r : ℝ) *
              (dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
                (2 : ℝ) ^ (-((m : ℝ) * (s₁ - r.degree)))) *
              ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖) *
            (dyadicNorm s₂ ∞ ∞ vSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂)))) =
            fun x ↦ ((MultiIndex.choose ℓ₂ r : ℝ) *
              dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
              dyadicNorm s₂ ∞ ∞ vSeq *
              ((2 : ℝ) ^ (-((m : ℝ) * (s₁ - r.degree))) *
                (2 : ℝ) ^ (-((j : ℝ) * s₂)))) *
              ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖ := by
          ext x; ring
        rw [hlin, integral_const_mul]
        dsimp only [Cr_fn]
        ring
    _ ≤ ∑ r ∈ MultiIndex.iicFinset ℓ₂,
          Cr_fn r * dyadicNorm s₂ ∞ ∞ vSeq *
            (((2 : ℝ) ^ (-δ₂)) ^ m * ((2 : ℝ) ^ (-δ₂)) ^ j) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCr_nn r) (dyadicNorm_nonneg _ _ _ _))
        rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_mul_natCast zero_le_two,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hr_deg : (r.degree : ℝ) ≤ ℓ₂.degree := by
          have hle := MultiIndex.mem_iicFinset_iff.1 hr
          exact_mod_cast Finset.sum_le_sum fun i _ ↦ hle i
        have hmd : -(s₁ - r.degree) ≤ dmax :=
          (show -(s₁ - r.degree) ≤ (ℓ₂.degree : ℝ) - s₁ by linarith).trans (le_max_right 0 _)
        have hmj_r : (m : ℝ) ≤ (j : ℝ) := (Nat.cast_lt.2 hmj).le
        have hm_le : -((m : ℝ) * (s₁ - r.degree)) ≤ (j : ℝ) * dmax := by
          calc -((m : ℝ) * (s₁ - r.degree)) = (m : ℝ) * (-(s₁ - r.degree)) := by ring
            _ ≤ (m : ℝ) * dmax := mul_le_mul_of_nonneg_left hmd (Nat.cast_nonneg _)
            _ ≤ (j : ℝ) * dmax := mul_le_mul_of_nonneg_right hmj_r hdmax
        have h2δ : (m : ℝ) * δ₂ + (j : ℝ) * δ₂ ≤ (j : ℝ) * (2 * δ₂) := by
          have := mul_le_mul_of_nonneg_right hmj_r hδ₂.le
          linarith
        have hσ_j :
            (j : ℝ) * (2 * δ₂) = (j : ℝ) * s₂ - (j : ℝ) * max 0 ((ℓ₂.degree : ℝ) - s₁) := by
          rw [hσ_eq, mul_sub]
        dsimp only [dmax] at hm_le
        linarith
    _ = ((∑ r ∈ MultiIndex.iicFinset ℓ₂, Cr_fn r) * dyadicNorm s₂ ∞ ∞ vSeq) *
          ((2 : ℝ) ^ (-δ₂)) ^ m * ((2 : ℝ) ^ (-δ₂)) ^ j := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring

private theorem norm_sum_momentBlockSeq_uniform_le
    {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ) {β : ℝ} (hβ : 0 < β)
    (k : MultiIndex d) {g : 𝓢'(CoordinateSpace d, ℂ)} (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (N : ℕ) (x : CoordinateSpace d) :
    ‖∑ j ∈ Finset.range N, momentBlockSeq hLP k (besovRep hLP hβ hg) j x‖ ≤
      (2 : ℝ) ^ (k.degree : ℝ) *
        (∫ z : CoordinateSpace d,
          ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP (-1))) : 𝓢(CoordinateSpace d, ℂ)) :
            CoordinateSpace d → ℂ) z‖ ∂volume) *
        ‖(memLp_besovRep_and_toDistr_eq hLP hβ hg).1.toLp (besovRep hLP hβ hg)‖ := by
  have hg_rep_mem := (memLp_besovRep_and_toDistr_eq hLP hβ hg).1
  have hg_bd : ∀ᵐ t ∂volume, ‖besovRep hLP hβ hg t‖ ≤
      ‖hg_rep_mem.toLp (besovRep hLP hβ hg)‖ := by
    filter_upwards [hg_rep_mem.coeFn_toLp,
      Lp.ae_norm_le_norm_top (hg_rep_mem.toLp (besovRep hLP hβ hg))] with t ht hnt
    rw [← ht]; exact hnt
  let I₁ : ℝ := ∫ z : CoordinateSpace d,
    ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP (-1))) : 𝓢(CoordinateSpace d, ℂ)) :
      CoordinateSpace d → ℂ) z‖ ∂volume
  let Mg : ℝ := ‖hg_rep_mem.toLp (besovRep hLP hβ hg)‖
  rcases N with _ | n
  · simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ norm_nonneg _)) (norm_nonneg _)
  · refine (norm_sum_momentBlockSeq_le hLP k (norm_nonneg _)
      hg_rep_mem.aestronglyMeasurable hg_bd (Nat.succ_pos n) x).trans ?_
    have hpow : (2 : ℝ) ^ (-((((n + 1 : ℕ) : ℤ) - 1 : ℝ) * k.degree)) ≤
        (2 : ℝ) ^ (k.degree : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hk0 : (0 : ℝ) ≤ (k.degree : ℝ) := Nat.cast_nonneg k.degree
      push_cast
      nlinarith
    have hI_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ norm_nonneg _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow hI_nn) (norm_nonneg _)

private theorem tendsto_mul_integral_partialDeriv_sum_momentBlockSeq
    {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ) {β : ℝ} (hβ : 0 < β)
    {k : MultiIndex d} (hk : k ≠ 0) (ℓ₂ : MultiIndex d) {g : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (φ_m : 𝓢(CoordinateSpace d, ℂ)) :
    Tendsto (fun N : ℕ ↦
        (-1 : ℂ) ^ ℓ₂.degree * ∫ x : CoordinateSpace d,
          partialDeriv ℓ₂ (φ_m : CoordinateSpace d → ℂ) x *
            ∑ j ∈ Finset.range N, momentBlockSeq hLP k (besovRep hLP hβ hg) j x)
      atTop (𝓝 0) := by
  let vSeq := momentBlockSeq hLP k (besovRep hLP hβ hg)
  have hvSeq : IsDyadicBlockSeq (4 / 3) (β + k.degree) ∞ ∞ vSeq :=
    (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg |>.1
  have hg_rep_mem := (memLp_besovRep_and_toDistr_eq hLP hβ hg).1
  have hg_bd : ∀ᵐ t ∂volume, ‖besovRep hLP hβ hg t‖ ≤
      ‖hg_rep_mem.toLp (besovRep hLP hβ hg)‖ := by
    filter_upwards [hg_rep_mem.coeFn_toLp,
      Lp.ae_norm_le_norm_top (hg_rep_mem.toLp (besovRep hLP hβ hg))] with t ht hnt
    rw [← ht]; exact hnt
  let C_v : ℝ := (2 : ℝ) ^ (k.degree : ℝ) *
    (∫ z : CoordinateSpace d,
      ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP (-1))) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) z‖ ∂volume) *
    ‖hg_rep_mem.toLp (besovRep hLP hβ hg)‖
  have hψ_pd_int : Integrable (fun x : CoordinateSpace d ↦
      ‖partialDeriv ℓ₂ (φ_m : CoordinateSpace d → ℂ) x‖ * C_v) volume :=
    (integrable_norm_partialDeriv_schwartz ℓ₂ φ_m).mul_const C_v
  have hdom_bd (N : ℕ) : ∀ᵐ x : CoordinateSpace d ∂volume,
      ‖partialDeriv ℓ₂ (φ_m : CoordinateSpace d → ℂ) x * ∑ j ∈ Finset.range N, vSeq j x‖ ≤
        ‖partialDeriv ℓ₂ (φ_m : CoordinateSpace d → ℂ) x‖ * C_v := by
    refine .of_forall fun x ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_sum_momentBlockSeq_uniform_le hLP hβ k hg N x) (norm_nonneg _)
  have hdom_lim : ∀ᵐ x : CoordinateSpace d ∂volume,
      Tendsto (fun N : ℕ ↦ partialDeriv ℓ₂ (φ_m : CoordinateSpace d → ℂ) x *
        ∑ j ∈ Finset.range N, vSeq j x) atTop (𝓝 0) := by
    refine .of_forall fun x ↦ ?_
    have ht := (tendsto_sum_momentBlockSeq_uniform hLP hk (norm_nonneg _)
      hg_rep_mem.aestronglyMeasurable hg_bd x).const_mul
      (partialDeriv ℓ₂ (φ_m : CoordinateSpace d → ℂ) x)
    rw [mul_zero] at ht
    exact ht
  have hdom_j : Tendsto (fun N : ℕ ↦
      ∫ x : CoordinateSpace d, partialDeriv ℓ₂ (φ_m : CoordinateSpace d → ℂ) x *
        ∑ j ∈ Finset.range N, vSeq j x) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _ : CoordinateSpace d, (0 : ℂ) ∂volume by simp]
    exact tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖partialDeriv ℓ₂ (φ_m : CoordinateSpace d → ℂ) x‖ * C_v)
      (fun N ↦ (continuous_partialDeriv_schwartz ℓ₂ φ_m).aestronglyMeasurable.mul
        (continuous_finsetSum _ fun j _ ↦ (hvSeq.2.1 j).continuous).aestronglyMeasurable)
      hψ_pd_int hdom_bd hdom_lim
  have h1 := hdom_j.const_mul ((-1 : ℂ) ^ ℓ₂.degree)
  rw [mul_zero] at h1
  exact h1

/-- **Vanishing of iterated moment-block derivative series**:
for $k \neq 0$, $|\ell_1| < \alpha - |k|$, and $|\ell_1 + \ell_2| < \alpha + \beta$,
let $U = \partial^{k + \ell_1} f$ and $W_j = \partial^{\ell_2} \Delta_{j-1}^k g$.
Then $\sum_{j=0}^{N-1} U \cdot W_j \to 0$ in $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$. -/
theorem tendsto_sum_dyadicMul_momentBlock_zero {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {k ℓ₁ ℓ₂ : MultiIndex d} (hk : k ≠ 0)
    (hk₁ : ((k + ℓ₁).degree : ℝ) < α) (hℓ : ((ℓ₁ + ℓ₂).degree : ℝ) < α + β)
    {f g : 𝓢'(CoordinateSpace d, ℂ)} (hf : MemLPBesov χ ϱ α ∞ ∞ f)
    (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    {U : CoordinateSpace d → ℂ}
    (hU_eq : U = partialDeriv ℓ₁
      (dyadicSum (partialDerivSeq k (lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose))))
    (hmem_U : MemLp U ∞ (volume : Measure (CoordinateSpace d)))
    (hmem_W : ∀ j : ℕ, MemLp (partialDeriv ℓ₂ (momentBlockSeq hLP k (besovRep hLP hβ hg) j)) ∞
      (volume : Measure (CoordinateSpace d))) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        distrMul (hmem_U.toLp U : 𝓢'(CoordinateSpace d, ℂ))
          ((hmem_W j).toLp (partialDeriv ℓ₂ (momentBlockSeq hLP k (besovRep hLP hβ hg) j)) :
            𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 0) := by
  let fBlk := (memLPBesov_iff.1 hf).choose
  let fSeq := lpSmoothSeq hLP fBlk
  have hf_seq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  let USeq : ℕ → CoordinateSpace d → ℂ := partialDerivSeq (k + ℓ₁) fSeq
  have hUSeq_bd := isDyadicBlockSeq_partialDerivSeq (k + ℓ₁) hf_seq.1
  let s₁ : ℝ := α - ((k + ℓ₁).degree : ℝ)
  have hs₁ : 0 < s₁ := sub_pos.2 hk₁
  have hUSeq : IsDyadicBlockSeq (4 / 3) s₁ ∞ ∞ USeq := hUSeq_bd.1
  have hU_sum : ∀ x : CoordinateSpace d, U x = ∑' m : ℕ, USeq m x := by
    intro x
    rw [hU_eq]
    have hdk_eq : dyadicSum (partialDerivSeq k fSeq) = partialDeriv k (dyadicSum fSeq) := by
      ext z
      have hdk : (k.degree : ℝ) < α := by
        have h1 : k.degree ≤ (k + ℓ₁).degree := by rw [MultiIndex.degree_add]; omega
        exact lt_of_le_of_lt (Nat.cast_le.2 h1) hk₁
      rw [dyadicSum_apply, partialDeriv_dyadicSum_eq_tsum hα hf_seq.1 hdk z]
      rfl
    have hcd_f : ContDiff ℝ (ℓ₁.degree + k.degree) (dyadicSum fSeq) := by
      refine contDiff_dyadicSum hα hf_seq.1 ?_
      have hdeg_eq : ℓ₁.degree + k.degree = (k + ℓ₁).degree := by
        rw [add_comm, MultiIndex.degree_add]
      change ((ℓ₁.degree + k.degree : ℕ) : ℝ) < α
      rwa [hdeg_eq]
    rw [hdk_eq, ← partialDeriv_add_right hcd_f, add_comm ℓ₁ k,
      partialDeriv_dyadicSum_eq_tsum hα hf_seq.1 hk₁ x]
    rfl
  let vSeq := momentBlockSeq hLP k (besovRep hLP hβ hg)
  have hvSeq : IsDyadicBlockSeq (4 / 3) (β + k.degree) ∞ ∞ vSeq :=
    (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg |>.1
  let s₂ : ℝ := β + k.degree - ℓ₂.degree
  let WSeq : ℕ → CoordinateSpace d → ℂ := partialDerivSeq ℓ₂ vSeq
  have hmem_W' : ∀ j : ℕ, MemLp (WSeq j) ∞ volume := hmem_W
  have hWSeq : IsDyadicBlockSeq (4 / 3) s₂ ∞ ∞ WSeq :=
    (isDyadicBlockSeq_partialDerivSeq ℓ₂ hvSeq).1
  have hs_add : 0 < s₁ + s₂ := by
    have hdeg1 : (k + ℓ₁).degree = k.degree + ℓ₁.degree := MultiIndex.degree_add k ℓ₁
    have hdeg2 : (ℓ₁ + ℓ₂).degree = ℓ₁.degree + ℓ₂.degree := MultiIndex.degree_add ℓ₁ ℓ₂
    dsimp only [s₁, s₂]
    push_cast [hdeg1, hdeg2] at hk₁ hℓ ⊢
    linarith
  have hTG (m : ℕ) : (USeq m).HasTemperateGrowth :=
    hasTemperateGrowth_of_dyadicBlock hUSeq m
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro φ
  rw [zero_apply]
  let a : ℕ → ℕ → ℂ := fun m j ↦
    ∫ x : CoordinateSpace d, (φ : CoordinateSpace d → ℂ) x * (USeq m x * WSeq j x)
  have hU_pt (m : ℕ) (x : CoordinateSpace d) :
      ‖USeq m x‖ ≤ dyadicNorm s₁ ∞ ∞ USeq * (2 : ℝ) ^ (-((m : ℝ) * s₁)) := by
    simpa [mul_comm] using norm_dyadicBlock_le hUSeq m x
  have hW_pt (j : ℕ) (x : CoordinateSpace d) :
      ‖WSeq j x‖ ≤ dyadicNorm s₂ ∞ ∞ WSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂)) := by
    simpa [mul_comm] using norm_dyadicBlock_le hWSeq j x
  have hv_pt (j : ℕ) (x : CoordinateSpace d) :
      ‖vSeq j x‖ ≤
        dyadicNorm (β + k.degree) ∞ ∞ vSeq * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) := by
    simpa [mul_comm] using norm_dyadicBlock_le hvSeq j x
  let ψ (m : ℕ) : 𝓢(CoordinateSpace d, ℂ) := SchwartzMap.smulLeftCLM ℂ (USeq m) φ
  have hψ_coe (m : ℕ) (x : CoordinateSpace d) :
      (ψ m : CoordinateSpace d → ℂ) x = USeq m x * (φ : CoordinateSpace d → ℂ) x := by
    change (SchwartzMap.smulLeftCLM ℂ (USeq m) φ : CoordinateSpace d → ℂ) x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (hTG m), smul_eq_mul]
  have hmem_v (j : ℕ) : MemLp (vSeq j) ∞ (volume : Measure (CoordinateSpace d)) :=
    memLp_dyadicBlock hvSeq j
  have ha_ibp (m j : ℕ) :
      a m j = (-1 : ℂ) ^ ℓ₂.degree *
        ∫ x : CoordinateSpace d,
          partialDeriv ℓ₂ (ψ m : CoordinateSpace d → ℂ) x * vSeq j x := by
    have hb_v : ∀ M : List (Fin d), M.length ≤ ℓ₂.degree →
        ∃ C : ℝ, ∀ x : CoordinateSpace d, ‖TauCeti.coordinateDeriv M (vSeq j) x‖ ≤ C := by
      intro M _
      let kM : MultiIndex d := fun i ↦ M.count i
      have hkm := isDyadicBlockSeq_partialDerivSeq kM hvSeq
      refine ⟨(2 : ℝ) ^ (-((j : ℝ) * (β + k.degree - kM.degree))) *
          dyadicNorm (β + k.degree - kM.degree) ∞ ∞ (partialDerivSeq kM vSeq), fun x ↦ ?_⟩
      rw [coordinateDeriv_eq_partialDeriv_count M ((hvSeq.2.1 j).of_le (by exact_mod_cast le_top))]
      exact norm_dyadicBlock_le hkm.1 j x
    have hpd := partialDerivDistr_toDistr_eq_partialDeriv ℓ₂
      ((hvSeq.2.1 j).of_le (by exact_mod_cast le_top)) hb_v (hmem_v j) (hmem_W j)
    have ha_lhs : a m j = ((hmem_W' j).toLp (WSeq j) : 𝓢'(CoordinateSpace d, ℂ)) (ψ m) := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [(hmem_W' j).coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, hψ_coe m x]
      ring
    rw [ha_lhs]
    have hpd' : partialDerivDistr ℓ₂ ((hmem_v j).toLp (vSeq j) : 𝓢'(CoordinateSpace d, ℂ)) =
        ((hmem_W' j).toLp (WSeq j) : 𝓢'(CoordinateSpace d, ℂ)) := hpd
    rw [← hpd', partialDerivDistr_apply, smul_eq_mul, Lp.toTemperedDistribution_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hmem_v j).coeFn_toLp] with x hx
    rw [hx, smul_eq_mul, coe_partialDerivSchwartz]
  have hle_dom : ∃ (B₁ B₂ δ₁ δ₂ : ℝ), 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < δ₁ ∧ 0 < δ₂ ∧
      ∀ m j : ℕ, ‖a m j‖ ≤ B₁ * ((2 : ℝ) ^ (-δ₁)) ^ m * ((2 : ℝ) ^ (-δ₁)) ^ j +
        B₂ * ((2 : ℝ) ^ (-δ₂)) ^ m * ((2 : ℝ) ^ (-δ₂)) ^ j := by
    let δ₁ : ℝ := min s₁ ((s₁ + s₂) / 2)
    have hδ₁ : 0 < δ₁ := lt_min hs₁ (half_pos hs_add)
    let Iφ : ℝ := ∫ x : CoordinateSpace d, ‖(φ : CoordinateSpace d → ℂ) x‖ ∂volume
    have hIφ0 : 0 ≤ Iφ := integral_nonneg fun _ ↦ norm_nonneg _
    let B₁ : ℝ := Iφ * dyadicNorm s₁ ∞ ∞ USeq * dyadicNorm s₂ ∞ ∞ WSeq
    have hB₁0 : 0 ≤ B₁ := mul_nonneg (mul_nonneg hIφ0 (dyadicNorm_nonneg _ _ _ _))
      (dyadicNorm_nonneg _ _ _ _)
    have ha_ge (m j : ℕ) (hmj : j ≤ m) :
        ‖a m j‖ ≤ B₁ * ((2 : ℝ) ^ (-δ₁)) ^ m * ((2 : ℝ) ^ (-δ₁)) ^ j := by
      have hint_a : Integrable (fun x : CoordinateSpace d ↦
          ‖(φ : CoordinateSpace d → ℂ) x‖ *
            ((dyadicNorm s₁ ∞ ∞ USeq * (2 : ℝ) ^ (-((m : ℝ) * s₁))) *
              (dyadicNorm s₂ ∞ ∞ WSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂))))) volume :=
        φ.integrable.norm.mul_const _
      have hpt_a : ∀ᵐ x ∂volume,
          ‖(φ : CoordinateSpace d → ℂ) x * (USeq m x * WSeq j x)‖ ≤
            ‖(φ : CoordinateSpace d → ℂ) x‖ *
              ((dyadicNorm s₁ ∞ ∞ USeq * (2 : ℝ) ^ (-((m : ℝ) * s₁))) *
                (dyadicNorm s₂ ∞ ∞ WSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂)))) := .of_forall fun x ↦ by
        rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hU_pt m x) (hW_pt j x)
          (norm_nonneg _) ?_) (norm_nonneg _)
        exact mul_nonneg (dyadicNorm_nonneg _ _ _ _) (by positivity)
      refine (norm_integral_le_of_norm_le hint_a hpt_a).trans ?_
      rw [integral_mul_const]
      have hexp : (2 : ℝ) ^ (-((m : ℝ) * s₁)) * (2 : ℝ) ^ (-((j : ℝ) * s₂)) ≤
          ((2 : ℝ) ^ (-δ₁)) ^ m * ((2 : ℝ) ^ (-δ₁)) ^ j := by
        rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_mul_natCast zero_le_two,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hjm : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hmj
        have h1 : δ₁ ≤ s₁ := min_le_left _ _
        have h2 : 2 * δ₁ ≤ s₁ + s₂ := by linarith [min_le_right s₁ ((s₁ + s₂) / 2)]
        have hmul1 : ((m : ℝ) - j) * δ₁ ≤ ((m : ℝ) - j) * s₁ :=
          mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hjm)
        have hmul2 : (j : ℝ) * (2 * δ₁) ≤ (j : ℝ) * (s₁ + s₂) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        linarith
      calc Iφ * ((dyadicNorm s₁ ∞ ∞ USeq * (2 : ℝ) ^ (-((m : ℝ) * s₁))) *
              (dyadicNorm s₂ ∞ ∞ WSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂))))
          = B₁ * ((2 : ℝ) ^ (-((m : ℝ) * s₁)) * (2 : ℝ) ^ (-((j : ℝ) * s₂))) := by
            dsimp only [B₁]; ring
        _ ≤ B₁ * (((2 : ℝ) ^ (-δ₁)) ^ m * ((2 : ℝ) ^ (-δ₁)) ^ j) :=
            mul_le_mul_of_nonneg_left hexp hB₁0
        _ = B₁ * ((2 : ℝ) ^ (-δ₁)) ^ m * ((2 : ℝ) ^ (-δ₁)) ^ j := by ring
    let dmax : ℝ := max 0 ((ℓ₂.degree : ℝ) - s₁)
    have hdmax0 : 0 ≤ dmax := le_max_left _ _
    have hσ_pos : 0 < (β + k.degree) - dmax := by
      dsimp only [dmax]
      rcases le_total ((ℓ₂.degree : ℝ) - s₁) 0 with h | h
      · rw [max_eq_left h]; linarith [Nat.cast_nonneg (α := ℝ) k.degree]
      · rw [max_eq_right h]
        have h1 : k.degree + ℓ₁.degree = (k + ℓ₁).degree := (MultiIndex.degree_add k ℓ₁).symm
        have h2 : ℓ₁.degree + ℓ₂.degree = (ℓ₁ + ℓ₂).degree := (MultiIndex.degree_add ℓ₁ ℓ₂).symm
        dsimp only [s₁]
        linarith
    let δ₂ : ℝ := ((β + k.degree) - dmax) / 2
    have hδ₂ : 0 < δ₂ := half_pos hσ_pos
    let Cr_fn : MultiIndex d → ℝ := fun r ↦
      (MultiIndex.choose ℓ₂ r : ℝ) * dyadicNorm (s₁ - r.degree) ∞ ∞ (partialDerivSeq r USeq) *
        ∫ x : CoordinateSpace d, ‖partialDeriv (ℓ₂ - r) (φ : CoordinateSpace d → ℂ) x‖ ∂volume
    have hCr_nn (r : MultiIndex d) : 0 ≤ Cr_fn r :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (dyadicNorm_nonneg _ _ _ _))
        (integral_nonneg fun _ ↦ norm_nonneg _)
    let B₂ : ℝ := (∑ r ∈ MultiIndex.iicFinset ℓ₂, Cr_fn r) * dyadicNorm (β + k.degree) ∞ ∞ vSeq
    have hB₂0 : 0 ≤ B₂ :=
      mul_nonneg (Finset.sum_nonneg fun r _ ↦ hCr_nn r) (dyadicNorm_nonneg _ _ _ _)
    have ha_lt (m j : ℕ) (hmj : m < j) :
        ‖a m j‖ ≤ B₂ * ((2 : ℝ) ^ (-δ₂)) ^ m * ((2 : ℝ) ^ (-δ₂)) ^ j := by
      rw [ha_ibp m j, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hfun : (ψ m : CoordinateSpace d → ℂ) =
          fun y ↦ USeq m y * (φ : CoordinateSpace d → ℂ) y :=
        funext (hψ_coe m)
      rw [hfun]
      exact norm_ibp_piece_le hUSeq hvSeq hδ₂ hdmax0 (by dsimp only [δ₂]; ring) φ hmj
    refine ⟨B₁, B₂, δ₁, δ₂, hB₁0, hB₂0, hδ₁, hδ₂, fun m j ↦ ?_⟩
    rcases le_or_gt j m with hjm | hmj
    · exact (ha_ge m j hjm).trans (le_add_of_nonneg_right (by positivity))
    · exact (ha_lt m j hmj).trans (le_add_of_nonneg_left (by positivity))
  rcases hle_dom with ⟨B₁, B₂, δ₁, δ₂, hB₁0, hB₂0, hδ₁, hδ₂, hdom_bd⟩
  have hr₁0 : 0 ≤ (2 : ℝ) ^ (-δ₁) := by positivity
  have hr₁1 : (2 : ℝ) ^ (-δ₁) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ₁)
  have hr₂0 : 0 ≤ (2 : ℝ) ^ (-δ₂) := by positivity
  have hr₂1 : (2 : ℝ) ^ (-δ₂) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ₂)
  have hsum_pair : Summable (Function.uncurry a) := by
    have hmaj : Summable fun p : ℕ × ℕ ↦
        B₁ * (((2 : ℝ) ^ (-δ₁)) ^ p.1 * ((2 : ℝ) ^ (-δ₁)) ^ p.2) +
          B₂ * (((2 : ℝ) ^ (-δ₂)) ^ p.1 * ((2 : ℝ) ^ (-δ₂)) ^ p.2) :=
      (summable_geom_prod hB₁0 hr₁0 hr₁1).add (summable_geom_prod hB₂0 hr₂0 hr₂1)
    exact .of_norm_bounded hmaj fun ⟨m, j⟩ ↦ by
      simpa only [Function.uncurry_apply_pair, mul_assoc] using hdom_bd m j
  have hsum_row (m : ℕ) : Summable (a m) :=
    hsum_pair.comp_injective (i := fun j ↦ (m, j)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hsum_col (j : ℕ) : Summable (fun m ↦ a m j) :=
    hsum_pair.comp_injective (i := fun m ↦ (m, j)) (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hterm_eq (j : ℕ) :
      (distrMul (hmem_U.toLp U : 𝓢'(CoordinateSpace d, ℂ))
          ((hmem_W j).toLp (partialDeriv ℓ₂ (momentBlockSeq hLP k (besovRep hLP hβ hg) j)) :
            𝓢'(CoordinateSpace d, ℂ))) φ =
        ∑' m : ℕ, a m j := by
    have hmem_UW : MemLp (fun x : CoordinateSpace d ↦ U x * WSeq j x) ∞ volume := by
      let nu := hmem_U.toLp U
      let nw := (hmem_W' j).toLp (WSeq j)
      have hae : ∀ᵐ x ∂volume, ‖U x * WSeq j x‖ ≤ ‖nu‖ * ‖nw‖ := by
        filter_upwards [hmem_U.coeFn_toLp, (hmem_W' j).coeFn_toLp,
          Lp.ae_norm_le_norm_top nu, Lp.ae_norm_le_norm_top nw] with x h1 h2 hn1 hn2
        rw [norm_mul, ← h1, ← h2]
        exact mul_le_mul hn1 hn2 (norm_nonneg _) (norm_nonneg _)
      exact memLp_top_of_bound (hmem_U.aestronglyMeasurable.mul
        (hmem_W' j).aestronglyMeasurable) _ hae
    change (distrMul (hmem_U.toLp U : 𝓢'(CoordinateSpace d, ℂ))
        ((hmem_W' j).toLp (WSeq j) : 𝓢'(CoordinateSpace d, ℂ))) φ = _
    rw [distrMul_eq_mul_of_memLp hmem_U (hmem_W' j) hmem_UW, Lp.toTemperedDistribution_apply]
    have hlhs : ∫ x : CoordinateSpace d, (φ : CoordinateSpace d → ℂ) x •
          (hmem_UW.toLp (fun x ↦ U x * WSeq j x) : CoordinateSpace d → ℂ) x =
        ∫ x : CoordinateSpace d, (φ : CoordinateSpace d → ℂ) x * (U x * WSeq j x) := by
      refine integral_congr_ae ?_
      filter_upwards [hmem_UW.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]
    rw [hlhs]
    have hr₁_lt : (2 : ℝ) ^ (-s₁) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs₁)
    let Cw : ℝ := dyadicNorm s₁ ∞ ∞ USeq * (1 - (2 : ℝ) ^ (-s₁))⁻¹ *
      (dyadicNorm s₂ ∞ ∞ WSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂)))
    have hdom_m : Tendsto (fun M : ℕ ↦
        ∫ x : CoordinateSpace d, (φ : CoordinateSpace d → ℂ) x *
          ((∑ m ∈ Finset.range M, USeq m x) * WSeq j x))
        atTop (𝓝 (∫ x : CoordinateSpace d,
          (φ : CoordinateSpace d → ℂ) x * (U x * WSeq j x))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖(φ : CoordinateSpace d → ℂ) x‖ * Cw)
        (fun M ↦ φ.continuous.aestronglyMeasurable.mul
          (((continuous_finsetSum _ fun m _ ↦ (hUSeq.2.1 m).continuous).mul
            (hWSeq.2.1 j).continuous).aestronglyMeasurable))
        (φ.integrable.norm.mul_const Cw) (fun M ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hsum_u : ‖∑ m ∈ Finset.range M, USeq m x‖ ≤
            dyadicNorm s₁ ∞ ∞ USeq * (1 - (2 : ℝ) ^ (-s₁))⁻¹ := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ m ∈ Finset.range M, ‖USeq m x‖
              ≤ ∑ m ∈ Finset.range M, dyadicNorm s₁ ∞ ∞ USeq * ((2 : ℝ) ^ (-s₁)) ^ m := by
                refine Finset.sum_le_sum fun m _ ↦ (hU_pt m x).trans_eq ?_
                rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-s₁) (m : ℝ), mul_neg]
            _ ≤ ∑' m : ℕ, dyadicNorm s₁ ∞ ∞ USeq * ((2 : ℝ) ^ (-s₁)) ^ m :=
                ((summable_geometric_of_lt_one (by positivity) hr₁_lt).mul_left _).sum_le_tsum _
                  fun _ _ ↦ mul_nonneg (dyadicNorm_nonneg _ _ _ _) (by positivity)
            _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr₁_lt]
        calc ‖∑ m ∈ Finset.range M, USeq m x‖ * ‖WSeq j x‖
            ≤ (dyadicNorm s₁ ∞ ∞ USeq * (1 - (2 : ℝ) ^ (-s₁))⁻¹) *
                (dyadicNorm s₂ ∞ ∞ WSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂))) :=
              mul_le_mul hsum_u (hW_pt j x) (norm_nonneg _)
                (mul_nonneg (dyadicNorm_nonneg _ _ _ _) (inv_nonneg.2 (sub_nonneg.2 hr₁_lt.le)))
          _ = Cw := rfl
      · have hsum_u : Summable (fun m : ℕ ↦ USeq m x) := by
          refine .of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hr₁_lt).mul_left
            (dyadicNorm s₁ ∞ ∞ USeq)) fun m ↦ (hU_pt m x).trans_eq ?_
          rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-s₁) (m : ℝ), mul_neg]
        have hlim_u : Tendsto (fun M ↦ ∑ m ∈ Finset.range M, USeq m x) atTop (𝓝 (U x)) := by
          rw [hU_sum x]
          exact hsum_u.hasSum.tendsto_sum_nat
        exact tendsto_const_nhds.mul (hlim_u.mul tendsto_const_nhds)
    have hsum_int (M : ℕ) :
        ∫ x : CoordinateSpace d, (φ : CoordinateSpace d → ℂ) x *
          ((∑ m ∈ Finset.range M, USeq m x) * WSeq j x) =
          ∑ m ∈ Finset.range M, a m j := by
      have hint_m (m : ℕ) : Integrable (fun x : CoordinateSpace d ↦
          (φ : CoordinateSpace d → ℂ) x * (USeq m x * WSeq j x)) volume := by
        refine (φ.integrable.norm.mul_const ((dyadicNorm s₁ ∞ ∞ USeq *
            (2 : ℝ) ^ (-((m : ℝ) * s₁))) *
            (dyadicNorm s₂ ∞ ∞ WSeq * (2 : ℝ) ^ (-((j : ℝ) * s₂))))).mono'
          (φ.continuous.aestronglyMeasurable.mul
            (((hUSeq.2.1 m).continuous.mul (hWSeq.2.1 j).continuous).aestronglyMeasurable))
          (.of_forall fun x ↦ ?_)
        rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hU_pt m x) (hW_pt j x)
          (norm_nonneg _) ?_) (norm_nonneg _)
        exact mul_nonneg (dyadicNorm_nonneg _ _ _ _) (by positivity)
      calc ∫ x : CoordinateSpace d, (φ : CoordinateSpace d → ℂ) x *
            ((∑ m ∈ Finset.range M, USeq m x) * WSeq j x)
          = ∫ x : CoordinateSpace d, ∑ m ∈ Finset.range M,
              (φ : CoordinateSpace d → ℂ) x * (USeq m x * WSeq j x) := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            simp only [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ m ∈ Finset.range M, a m j := integral_finsetSum _ fun m _ ↦ hint_m m
    exact tendsto_nhds_unique (hdom_m.congr hsum_int) (hsum_col j).hasSum.tendsto_sum_nat
  have hrow_zero (m : ℕ) : ∑' j : ℕ, a m j = 0 := by
    have hlim_int : Tendsto (fun N : ℕ ↦
        (-1 : ℂ) ^ ℓ₂.degree * ∫ x : CoordinateSpace d,
          partialDeriv ℓ₂ (ψ m : CoordinateSpace d → ℂ) x *
            ∑ j ∈ Finset.range N, vSeq j x) atTop (𝓝 0) :=
      tendsto_mul_integral_partialDeriv_sum_momentBlockSeq hLP hβ hk ℓ₂ hg (ψ m)
    have hsum_j (N : ℕ) :
        ∑ j ∈ Finset.range N, a m j =
          (-1 : ℂ) ^ ℓ₂.degree * ∫ x : CoordinateSpace d,
            partialDeriv ℓ₂ (ψ m : CoordinateSpace d → ℂ) x *
              ∑ j ∈ Finset.range N, vSeq j x := by
      have hint_j (j : ℕ) : Integrable (fun x : CoordinateSpace d ↦
          partialDeriv ℓ₂ (ψ m : CoordinateSpace d → ℂ) x * vSeq j x) volume := by
        have hψ_pd : Integrable (fun x : CoordinateSpace d ↦
            ‖partialDeriv ℓ₂ (ψ m : CoordinateSpace d → ℂ) x‖ *
              (dyadicNorm (β + k.degree) ∞ ∞ vSeq *
                (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))))) volume :=
          (integrable_norm_partialDeriv_schwartz ℓ₂ (ψ m)).mul_const _
        exact hψ_pd.mono'
          ((continuous_partialDeriv_schwartz ℓ₂ (ψ m)).aestronglyMeasurable.mul
            (hvSeq.2.1 j).continuous.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hv_pt j x) (norm_nonneg _))
      calc ∑ j ∈ Finset.range N, a m j
          = ∑ j ∈ Finset.range N, (-1 : ℂ) ^ ℓ₂.degree *
              ∫ x : CoordinateSpace d,
                partialDeriv ℓ₂ (ψ m : CoordinateSpace d → ℂ) x * vSeq j x := by
            refine Finset.sum_congr rfl fun j _ ↦ ha_ibp m j
        _ = (-1 : ℂ) ^ ℓ₂.degree * ∑ j ∈ Finset.range N,
              ∫ x : CoordinateSpace d,
                partialDeriv ℓ₂ (ψ m : CoordinateSpace d → ℂ) x * vSeq j x :=
            (Finset.mul_sum _ _ _).symm
        _ = (-1 : ℂ) ^ ℓ₂.degree * ∫ x : CoordinateSpace d,
              ∑ j ∈ Finset.range N,
                partialDeriv ℓ₂ (ψ m : CoordinateSpace d → ℂ) x * vSeq j x := by
            rw [integral_finsetSum _ fun j _ ↦ hint_j j]
        _ = (-1 : ℂ) ^ ℓ₂.degree * ∫ x : CoordinateSpace d,
              partialDeriv ℓ₂ (ψ m : CoordinateSpace d → ℂ) x *
                ∑ j ∈ Finset.range N, vSeq j x := by
            congr 1
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only
            rw [Finset.mul_sum]
    exact tendsto_nhds_unique (hsum_row m).hasSum.tendsto_sum_nat
      (hlim_int.congr fun N ↦ (hsum_j N).symm)
  have hsum_j_outer : Summable (fun j : ℕ ↦ ∑' m : ℕ, a m j) := by
    have hmaj : Summable (fun j : ℕ ↦
        ∑' m : ℕ,
          (B₁ * (((2 : ℝ) ^ (-δ₁)) ^ m * ((2 : ℝ) ^ (-δ₁)) ^ j) +
            B₂ * (((2 : ℝ) ^ (-δ₂)) ^ m * ((2 : ℝ) ^ (-δ₂)) ^ j))) :=
      (((summable_prod_of_nonneg (fun p ↦ add_nonneg
        (mul_nonneg hB₁0 (mul_nonneg (pow_nonneg hr₁0 _) (pow_nonneg hr₁0 _)))
        (mul_nonneg hB₂0 (mul_nonneg (pow_nonneg hr₂0 _) (pow_nonneg hr₂0 _))))).1 <|
          ((summable_geom_prod hB₁0 hr₁0 hr₁1).add
            (summable_geom_prod hB₂0 hr₂0 hr₂1)).comp_injective
            Prod.swap_injective).2).congr fun j ↦ by
        refine tsum_congr fun m ↦ ?_; dsimp only [Function.comp_def, Prod.swap]
    refine .of_norm_bounded hmaj fun j ↦ ?_
    refine (norm_tsum_le_tsum_norm (hsum_col j).norm).trans ?_
    exact (hsum_col j).norm.tsum_le_tsum (fun m ↦ by
      simpa only [mul_assoc] using hdom_bd m j)
      (((summable_geometric_of_lt_one hr₁0 hr₁1).mul_right _).mul_left B₁ |>.add
        (((summable_geometric_of_lt_one hr₂0 hr₂1).mul_right _).mul_left B₂))
  have htsum_zero : ∑' j : ℕ, ∑' m : ℕ, a m j = 0 := by
    rw [hsum_pair.tsum_comm' hsum_row hsum_col]
    simp only [hrow_zero, tsum_zero]
  have hlim_val : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, ∑' m : ℕ, a m j) atTop (𝓝 0) := by
    rw [← htsum_zero]
    exact hsum_j_outer.hasSum.tendsto_sum_nat
  refine hlim_val.congr fun N ↦ ?_
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (hterm_eq j).symm

end MomentProductVanishing

end Papers.arxiv_2409_10817
