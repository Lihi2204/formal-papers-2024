module

public import Papers.arxiv_2409_10817.DyadicBlockSeries

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Besov Taylor Remainder Estimate and Lemma 2.10 (`arXiv:2409.10817v1`)

This module proves Lemma 2.10 (`\cite[Lemma 3.7]{Hos20}`, `\cite[Lemma 2.5]{Hos21}`), the Besov
Taylor remainder estimate `(1.1)` (`\eqref{1:def:Omegaalpha}`) for $\mathbb{B}^\alpha$ and
$B^\alpha_{\infty, \infty}$, and constructs the canonical bounded $C^{\lfloor \alpha \rfloor_+}$
representative `besovRep` of any $u \in B^\alpha_{\infty, \infty}$ ($\alpha > 0$) for Masato
Hoshino's *"A note on the Taylor estimates of iterated paraproducts"* (`arXiv:2409.10817v1`):

* `tsum_bound_of_rpow_nbhd`: dyadic rescaling summation bound (Lemma 2.10).
* `norm_taylorRemainder_dyadicSum_le`: Taylor remainder bound on $\mathbb{B}^\alpha$.
* `lpSmoothSeq`, `isDyadicBlockSeq_lpSmoothSeq`: smooth band-limited block lifting
  $B^\alpha_{\infty, \infty} \hookrightarrow \mathbb{B}^\alpha$.
* `besovRep`, `contDiff_besovRep`, `memLp_besovRep_and_toDistr_eq`, `besovRep_eq_of_memLp`:
  canonical smooth representative of $u \in B^\alpha_{\infty, \infty}$, distributional equality,
  and uniqueness among bounded continuous functions.
* `exists_norm_partialDeriv_besovRep_le`, `exists_norm_taylorRemainder_besovRep_le`: uniform
  derivative bounds and Taylor remainder estimate `(1.1)` on $B^\alpha_{\infty, \infty}$.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section LemmaHos20AndTaylor

variable {d : ℕ}

private theorem rpow_neg_mul_nat (j : ℕ) (a : ℝ) :
    (2 : ℝ) ^ (-((j : ℝ) * a)) = ((2 : ℝ) ^ (-a)) ^ j := by
  rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-a) (j : ℝ), mul_neg]

/-- Dyadic neighborhood summation bound: if `‖Ω^j(y, x)‖ ≤ C * 2^{j(θ - α)} * ‖y - x‖^θ` holds for
all `θ ∈ (α - δ, α + δ)` with `0 < α` and `0 < δ`, then `∑' j, Ω^j(y, x)` converges absolutely and
`‖∑' j, Ω^j(y, x)‖ ≤ (2 / (1 - 2 ^ (-(min δ (α / 2) / 2)))) * C * ‖y - x‖ ^ α`. -/
theorem tsum_bound_of_rpow_nbhd {F : Type*} [NormedAddCommGroup F]
    {Ω : ℕ → CoordinateSpace d → CoordinateSpace d → F} {C α δ : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) (hδ₁ : 0 < δ)
    (hbound : ∀ θ ∈ Set.Ioo (α - δ) (α + δ), ∀ (j : ℕ) (y x : CoordinateSpace d),
      ‖Ω j y x‖ ≤ C * (2 : ℝ) ^ ((j : ℝ) * (θ - α)) * ‖y - x‖ ^ θ)
    (y x : CoordinateSpace d) :
    Summable (fun j : ℕ ↦ ‖Ω j y x‖) ∧
      ‖∑' j : ℕ, Ω j y x‖ ≤
        (2 / (1 - (2 : ℝ) ^ (-(min δ (α / 2) / 2)))) * C * ‖y - x‖ ^ α := by
  let δ' : ℝ := min δ (α / 2)
  have hδ'₁ : 0 < δ' := lt_min hδ₁ (half_pos hα)
  have hδ'₂ : δ' < α := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hα)
  have hsub : Set.Ioo (α - δ') (α + δ') ⊆ Set.Ioo (α - δ) (α + δ) :=
    Set.Ioo_subset_Ioo (sub_le_sub_left (min_le_left _ _) _)
      (add_le_add_right (min_le_left _ _) _)
  have hbound' : ∀ θ ∈ Set.Ioo (α - δ') (α + δ'), ∀ (j : ℕ) (y x : CoordinateSpace d),
      ‖Ω j y x‖ ≤ C * (2 : ℝ) ^ ((j : ℝ) * (θ - α)) * ‖y - x‖ ^ θ :=
    fun θ hθ j y x ↦ hbound θ (hsub hθ) j y x
  let θ₁ : ℝ := α - δ' / 2
  let θ₂ : ℝ := α + δ' / 2
  have hθ₁_mem : θ₁ ∈ Set.Ioo (α - δ') (α + δ') :=
    ⟨by dsimp only [θ₁]; linarith, by dsimp only [θ₁]; linarith⟩
  have hθ₂_mem : θ₂ ∈ Set.Ioo (α - δ') (α + δ') :=
    ⟨by dsimp only [θ₂]; linarith, by dsimp only [θ₂]; linarith⟩
  have hr2 : (2 : ℝ) ^ (-(δ' / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum_θ₁ : ∀ j : ℕ,
      ‖Ω j y x‖ ≤ (C * ‖y - x‖ ^ θ₁) * ((2 : ℝ) ^ (-(δ' / 2))) ^ j := fun j ↦ by
    refine (hbound' θ₁ hθ₁_mem j y x).trans_eq ?_
    have hexp : θ₁ - α = -(δ' / 2) := by dsimp only [θ₁]; ring
    rw [hexp, ← Real.rpow_mul_natCast zero_le_two, mul_comm (-(δ' / 2)) (j : ℝ)]
    ring
  have hsumm_norm : Summable (fun j : ℕ ↦ ‖Ω j y x‖) :=
    ((summable_geometric_of_lt_one (by positivity) hr2).mul_left
      (C * ‖y - x‖ ^ θ₁)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hsum_θ₁
  refine ⟨hsumm_norm, ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg (y - x)) with hr0 | hr_pos
  · have hθ₁_pos : 0 < θ₁ := by dsimp only [θ₁]; linarith
    have hΩ0 : ∀ j : ℕ, Ω j y x = 0 := fun j ↦ by
      have hb := hbound' θ₁ hθ₁_mem j y x
      rw [← hr0, Real.zero_rpow hθ₁_pos.ne', mul_zero] at hb
      exact norm_le_zero_iff.1 hb
    simp [hΩ0, hr0.symm, Real.zero_rpow hα.ne']
  · have hstep_tail (N : ℕ) (hN : 1 ≤ (2 : ℝ) ^ N * ‖y - x‖) :
        ∑' m : ℕ, ‖Ω (N + m) y x‖ ≤
          (1 - (2 : ℝ) ^ (-(δ' / 2)))⁻¹ * C * ‖y - x‖ ^ α := by
      have hterm (m : ℕ) :
          ‖Ω (N + m) y x‖ ≤ C * ‖y - x‖ ^ α * ((2 : ℝ) ^ (-(δ' / 2))) ^ m := by
        refine (hbound' θ₁ hθ₁_mem (N + m) y x).trans ?_
        have h1 : (2 : ℝ) ^ (((N + m : ℕ) : ℝ) * (θ₁ - α)) * ‖y - x‖ ^ θ₁ =
            ‖y - x‖ ^ α * ((2 : ℝ) ^ N * ‖y - x‖) ^ (-(δ' / 2)) *
              ((2 : ℝ) ^ (-(δ' / 2))) ^ m := by
          have hexp : θ₁ - α = -(δ' / 2) := by dsimp only [θ₁]; ring
          have hθ1 : θ₁ = α + -(δ' / 2) := by dsimp only [θ₁]; ring
          rw [hexp, Real.mul_rpow (by positivity) hr_pos.le,
            ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul zero_le_two,
            hθ1, Real.rpow_add hr_pos, Nat.cast_add, add_mul, Real.rpow_add two_pos,
            ← Real.rpow_mul_natCast zero_le_two, mul_comm (-(δ' / 2)) (m : ℝ)]
          ring
        rw [mul_assoc, h1]
        have hle1 : ((2 : ℝ) ^ N * ‖y - x‖) ^ (-(δ' / 2)) ≤ 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hN (by positivity))
        calc C * (‖y - x‖ ^ α * ((2 : ℝ) ^ N * ‖y - x‖) ^ (-(δ' / 2)) *
              ((2 : ℝ) ^ (-(δ' / 2))) ^ m)
            ≤ C * (‖y - x‖ ^ α * 1 * ((2 : ℝ) ^ (-(δ' / 2))) ^ m) := by gcongr
          _ = C * ‖y - x‖ ^ α * ((2 : ℝ) ^ (-(δ' / 2))) ^ m := by ring
      have hsum_m : Summable (fun m : ℕ ↦ ‖Ω (N + m) y x‖) :=
        hsumm_norm.comp_injective (add_right_injective N)
      have hsum_rhs : Summable (fun m : ℕ ↦ C * ‖y - x‖ ^ α * ((2 : ℝ) ^ (-(δ' / 2))) ^ m) :=
        (summable_geometric_of_lt_one (by positivity) hr2).mul_left _
      refine (hsum_m.tsum_le_tsum hterm hsum_rhs).trans_eq ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr2]
      ring
    have hnorm_sum : ‖∑' j : ℕ, Ω j y x‖ ≤ ∑' j : ℕ, ‖Ω j y x‖ :=
      norm_tsum_le_tsum_norm hsumm_norm
    refine hnorm_sum.trans ?_
    by_cases hr1_gt : 1 ≤ ‖y - x‖
    · have h0 := hstep_tail 0 (by simpa using hr1_gt)
      simp only [zero_add] at h0
      refine h0.trans ?_
      have hden0 : 0 ≤ (1 - (2 : ℝ) ^ (-(δ' / 2)))⁻¹ := inv_nonneg.2 (sub_nonneg.2 hr2.le)
      have hnon : 0 ≤ (1 - (2 : ℝ) ^ (-(δ' / 2)))⁻¹ * C * ‖y - x‖ ^ α :=
        mul_nonneg (mul_nonneg hden0 hC) (by positivity)
      calc (1 - (2 : ℝ) ^ (-(δ' / 2)))⁻¹ * C * ‖y - x‖ ^ α
          ≤ 2 * ((1 - (2 : ℝ) ^ (-(δ' / 2)))⁻¹ * C * ‖y - x‖ ^ α) :=
            le_mul_of_one_le_left hnon one_le_two
        _ = (2 / (1 - (2 : ℝ) ^ (-(δ' / 2)))) * C * ‖y - x‖ ^ α := by ring
    · push Not at hr1_gt
      obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (‖y - x‖⁻¹) (one_lt_two (α := ℝ))
      let S : Finset ℕ := (Finset.range (M + 1)).filter (fun j ↦ (2 : ℝ) ^ j * ‖y - x‖ ≤ 1)
      have h0_mem : 0 ∈ S :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos M), by simpa using hr1_gt.le⟩
      let N : ℕ := S.max' ⟨0, h0_mem⟩
      have hN_le : (2 : ℝ) ^ N * ‖y - x‖ ≤ 1 :=
        (Finset.mem_filter.1 (S.max'_mem ⟨0, h0_mem⟩)).2
      have hN_lt_M : N < M := by
        by_contra! hMN
        have hM_le : (2 : ℝ) ^ M * ‖y - x‖ ≤ 1 := by
          calc (2 : ℝ) ^ M * ‖y - x‖ ≤ (2 : ℝ) ^ N * ‖y - x‖ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hMN) hr_pos.le
            _ ≤ 1 := hN_le
        have hgt1 : 1 < (2 : ℝ) ^ M * ‖y - x‖ := (inv_lt_iff_one_lt_mul₀ hr_pos).1 hM
        linarith
      have hN1_gt : 1 < (2 : ℝ) ^ (N + 1) * ‖y - x‖ := by
        by_contra! hle
        have hmem : N + 1 ∈ S :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hle⟩
        exact absurd (S.le_max' (N + 1) hmem) (by omega)
      have hsplit : ∑' j : ℕ, ‖Ω j y x‖ =
          ∑ j ∈ Finset.range (N + 1), ‖Ω j y x‖ + ∑' m : ℕ, ‖Ω ((N + 1) + m) y x‖ := by
        simpa [Nat.add_comm] using (Summable.sum_add_tsum_nat_add (N + 1) hsumm_norm).symm
      have hhead : ∑ j ∈ Finset.range (N + 1), ‖Ω j y x‖ ≤
          (1 - (2 : ℝ) ^ (-(δ' / 2)))⁻¹ * C * ‖y - x‖ ^ α := by
        have hterm (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
            ‖Ω j y x‖ ≤ C * ‖y - x‖ ^ α * ((2 : ℝ) ^ (-(δ' / 2))) ^ (N - j) := by
          have hjN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          refine (hbound' θ₂ hθ₂_mem j y x).trans ?_
          have h1 : (2 : ℝ) ^ ((j : ℝ) * (θ₂ - α)) * ‖y - x‖ ^ θ₂ =
              ‖y - x‖ ^ α * ((2 : ℝ) ^ N * ‖y - x‖) ^ (δ' / 2) *
                ((2 : ℝ) ^ (-(δ' / 2))) ^ (N - j) := by
            have hexp : θ₂ - α = δ' / 2 := by dsimp only [θ₂]; ring
            have hθ2 : θ₂ = α + δ' / 2 := rfl
            have h2pow : (2 : ℝ) ^ ((j : ℝ) * (δ' / 2)) =
                (2 : ℝ) ^ ((N : ℝ) * (δ' / 2)) * (2 : ℝ) ^ (-(δ' / 2) * ((N - j : ℕ) : ℝ)) := by
              rw [← Real.rpow_add two_pos, Nat.cast_sub hjN]
              congr 1
              ring
            rw [hexp, Real.mul_rpow (by positivity) hr_pos.le,
              ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul_natCast zero_le_two, hθ2, Real.rpow_add hr_pos, h2pow]
            ring
          rw [mul_assoc, h1]
          have hle1 : ((2 : ℝ) ^ N * ‖y - x‖) ^ (δ' / 2) ≤ 1 :=
            Real.rpow_le_one (by positivity) hN_le (by positivity)
          calc C * (‖y - x‖ ^ α * ((2 : ℝ) ^ N * ‖y - x‖) ^ (δ' / 2) *
                ((2 : ℝ) ^ (-(δ' / 2))) ^ (N - j))
              ≤ C * (‖y - x‖ ^ α * 1 * ((2 : ℝ) ^ (-(δ' / 2))) ^ (N - j)) := by gcongr
            _ = C * ‖y - x‖ ^ α * ((2 : ℝ) ^ (-(δ' / 2))) ^ (N - j) := by ring
        calc ∑ j ∈ Finset.range (N + 1), ‖Ω j y x‖
            ≤ ∑ j ∈ Finset.range (N + 1),
                C * ‖y - x‖ ^ α * ((2 : ℝ) ^ (-(δ' / 2))) ^ (N - j) :=
              Finset.sum_le_sum hterm
          _ = C * ‖y - x‖ ^ α * ∑ j ∈ Finset.range (N + 1), ((2 : ℝ) ^ (-(δ' / 2))) ^ (N - j) :=
              (Finset.mul_sum _ _ _).symm
          _ = C * ‖y - x‖ ^ α * ∑ m ∈ Finset.range (N + 1), ((2 : ℝ) ^ (-(δ' / 2))) ^ m := by
              congr 1
              exact Finset.sum_range_reflect (fun m ↦ ((2 : ℝ) ^ (-(δ' / 2))) ^ m) (N + 1)
          _ ≤ C * ‖y - x‖ ^ α * ∑' m : ℕ, ((2 : ℝ) ^ (-(δ' / 2))) ^ m :=
              mul_le_mul_of_nonneg_left
                ((summable_geometric_of_lt_one (by positivity) hr2).sum_le_tsum _
                  fun _ _ ↦ by positivity) (by positivity)
          _ = (1 - (2 : ℝ) ^ (-(δ' / 2)))⁻¹ * C * ‖y - x‖ ^ α := by
              rw [tsum_geometric_of_lt_one (by positivity) hr2]
              ring
      have htail := hstep_tail (N + 1) hN1_gt.le
      rw [hsplit]
      calc ∑ j ∈ Finset.range (N + 1), ‖Ω j y x‖ + ∑' m : ℕ, ‖Ω ((N + 1) + m) y x‖
          ≤ (1 - (2 : ℝ) ^ (-(δ' / 2)))⁻¹ * C * ‖y - x‖ ^ α +
              (1 - (2 : ℝ) ^ (-(δ' / 2)))⁻¹ * C * ‖y - x‖ ^ α := add_le_add hhead htail
        _ = (2 / (1 - (2 : ℝ) ^ (-(δ' / 2)))) * C * ‖y - x‖ ^ α := by ring

/-- Taylor remainder estimate on $\mathbb{B}^\alpha$: for non-integer `α > 0` and any `f ∈ 𝔹^α`,
`‖taylorRemainder α (dyadicSum f) y x‖ ≤ C * dyadicNorm α ∞ ∞ f * ‖y - x‖ ^ α`. -/
theorem norm_taylorRemainder_dyadicSum_le (d : ℕ) {R α : ℝ} (hα : 0 < α)
    (hα_not : ∀ n : ℕ, α ≠ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℕ → CoordinateSpace d → ℂ}, IsDyadicBlockSeq R α ∞ ∞ f →
      ∀ (y x : CoordinateSpace d),
      ‖taylorRemainder α (dyadicSum f) y x‖ ≤ C * dyadicNorm α ∞ ∞ f * ‖y - x‖ ^ α := by
  by_cases hR : 0 < R
  swap
  · exact ⟨0, le_rfl, fun hf ↦ absurd hf.1 hR⟩
  let m : ℕ := Nat.floor α
  have hm₁ : (m : ℝ) < α := lt_of_le_of_ne (Nat.floor_le hα.le) (hα_not m).symm
  have hm₂ : α < (m + 1 : ℝ) := Nat.lt_floor_add_one α
  let δ : ℝ := min (α - m) (m + 1 - α) / 2
  have hδ₁ : 0 < δ := half_pos (lt_min (sub_pos.2 hm₁) (sub_pos.2 hm₂))
  have hδ_left : δ ≤ (α - m) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hδ_right : δ ≤ (m + 1 - α) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hδ₂ : δ ≤ α / 2 := by
    have hle2 : (α - m) / 2 ≤ α / 2 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    exact hδ_left.trans hle2
  let K_b (n : ℕ) : ℝ := ∑ k ∈ multiIndexEq d n, bernsteinConst d k * R ^ n
  have hKb0 (n : ℕ) : 0 ≤ K_b n := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (bernsteinConst_nonneg d k) (by positivity)
  let C_pre : ℝ := ((d ^ m : ℝ) / (m.factorial : ℝ) + ((multiIndexEq d m).card : ℝ)) * K_b m
  let C_sup : ℝ := ((d ^ (m + 1) : ℝ) / ((m + 1 : ℕ).factorial : ℝ)) * K_b (m + 1)
  let C_total : ℝ := (2 / (1 - (2 : ℝ) ^ (-(δ / 2)))) * max C_pre C_sup
  have hCpre0 : 0 ≤ C_pre := mul_nonneg (by positivity) (hKb0 m)
  have hCsup0 : 0 ≤ C_sup := mul_nonneg (by positivity) (hKb0 (m + 1))
  have hCtot0 : 0 ≤ C_total := by
    dsimp only [C_total]
    have h1 : (2 : ℝ) ^ (-(δ / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    positivity
  refine ⟨C_total, hCtot0, fun {f} hf y x ↦ ?_⟩
  let Ω : ℕ → CoordinateSpace d → CoordinateSpace d → ℂ := fun j y x ↦ taylorRemainder α (f j) y x
  have hml_eq : ∀ θ ∈ Set.Ioo (α - δ) (α + δ), multiIndexLt d θ = multiIndexLt d α := by
    intro θ hθ
    have hθ₁ : (m : ℝ) < θ := by linarith [hθ.1, hδ_left]
    have hθ₂ : θ < (m + 1 : ℝ) := by linarith [hθ.2, hδ_right]
    ext k
    rw [mem_multiIndexLt_iff_le hθ₁ hθ₂.le, mem_multiIndexLt_iff_le hm₁ hm₂.le]
  have hΩ_bd : ∀ θ ∈ Set.Ioo (α - δ) (α + δ), ∀ (j : ℕ) (y x : CoordinateSpace d),
      ‖Ω j y x‖ ≤
        (max C_pre C_sup * dyadicNorm α ∞ ∞ f) * (2 : ℝ) ^ ((j : ℝ) * (θ - α)) * ‖y - x‖ ^ θ := by
    intro θ hθ j y x
    have hθ₁ : (m : ℝ) < θ := by linarith [hθ.1, hδ_left]
    have hθ₂ : θ < (m + 1 : ℝ) := by linarith [hθ.2, hδ_right]
    have hΩθ : Ω j y x = taylorRemainder θ (f j) y x := by
      simp only [Ω, taylorRemainder_def, taylorPoly_def, hml_eq θ hθ]
    have hbd_n : ∀ (n : ℕ) (k : MultiIndex d), k ∈ multiIndexEq d n → ∀ z : CoordinateSpace d,
        ‖partialDeriv k (f j) z‖ ≤
          K_b n * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - n))) := by
      intro n k hk z
      have hkdeg : k.degree = n := mem_multiIndexEq_iff.1 hk
      have hpd := isDyadicBlockSeq_partialDerivSeq k hf
      have hk_le := (norm_dyadicBlock_le hpd.1 j z).trans
        (mul_le_mul_of_nonneg_left hpd.2 (by positivity))
      rw [hkdeg] at hk_le
      have hkle_sum : bernsteinConst d k * R ^ n ≤ K_b n :=
        Finset.single_le_sum (fun k' _ ↦
          mul_nonneg (bernsteinConst_nonneg d k') (by positivity)) hk
      exact hk_le.trans (by
        have hdn0 : 0 ≤ dyadicNorm α ∞ ∞ f := dyadicNorm_nonneg _ _ _ _
        calc (2 : ℝ) ^ (-((j : ℝ) * (α - n))) * (bernsteinConst d k * R ^ n * dyadicNorm α ∞ ∞ f)
            = (bernsteinConst d k * R ^ n) * dyadicNorm α ∞ ∞ f *
                (2 : ℝ) ^ (-((j : ℝ) * (α - n))) := by ring
          _ ≤ K_b n * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - n))) := by
              gcongr)
    have h1 : ‖Ω j y x‖ ≤
        (C_pre * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - m)))) * ‖y - x‖ ^ m := by
      rw [hΩθ]
      refine (norm_taylorRemainder_le_pred_of_sup hθ₁ hθ₂.le
        ((hf.2.1 j).of_le (by exact_mod_cast le_top)) (hbd_n m) y x).trans_eq ?_
      dsimp only [C_pre]; ring
    have h2 : ‖Ω j y x‖ ≤
        (C_sup * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))))) *
          ‖y - x‖ ^ (m + 1) := by
      rw [hΩθ]
      refine (norm_taylorRemainder_le_of_sup hθ₁ hθ₂.le
        ((hf.2.1 j).of_le (by exact_mod_cast le_top)) (hbd_n (m + 1)) y x).trans_eq ?_
      dsimp only [C_sup]; push_cast; ring
    have hint := rpow_interp_bound hθ₁ hθ₂ (norm_nonneg _)
      (mul_nonneg (mul_nonneg hCpre0 (dyadicNorm_nonneg _ _ _ _)) (by positivity))
      (mul_nonneg (mul_nonneg hCsup0 (dyadicNorm_nonneg _ _ _ _)) (by positivity))
      (norm_nonneg _) h1 h2
    have hA_le :
        (C_pre * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - m)))) ^ ((m + 1 : ℝ) - θ) *
          (C_sup * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))))) ^
            (θ - (m : ℝ)) ≤
        max C_pre C_sup * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ ((j : ℝ) * (θ - α)) := by
      have hc1 : (0 : ℝ) < (m + 1 : ℝ) - θ := sub_pos.2 hθ₂
      have hc2 : (0 : ℝ) < θ - (m : ℝ) := sub_pos.2 hθ₁
      have hc_sum : ((m + 1 : ℝ) - θ) + (θ - (m : ℝ)) = 1 := by ring
      have hf1 : (C_pre * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - m)))) ^
            ((m + 1 : ℝ) - θ) =
          C_pre ^ ((m + 1 : ℝ) - θ) * (dyadicNorm α ∞ ∞ f) ^ ((m + 1 : ℝ) - θ) *
            (2 : ℝ) ^ (-((j : ℝ) * (α - m)) * ((m + 1 : ℝ) - θ)) := by
        rw [Real.mul_rpow (mul_nonneg hCpre0 (dyadicNorm_nonneg _ _ _ _)) (by positivity),
          Real.mul_rpow hCpre0 (dyadicNorm_nonneg _ _ _ _),
          ← Real.rpow_mul (by positivity)]
      have hf2 : (C_sup * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))))) ^
            (θ - (m : ℝ)) =
          C_sup ^ (θ - (m : ℝ)) * (dyadicNorm α ∞ ∞ f) ^ (θ - (m : ℝ)) *
            (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))) * (θ - (m : ℝ))) := by
        rw [Real.mul_rpow (mul_nonneg hCsup0 (dyadicNorm_nonneg _ _ _ _)) (by positivity),
          Real.mul_rpow hCsup0 (dyadicNorm_nonneg _ _ _ _),
          ← Real.rpow_mul (by positivity)]
      rw [hf1, hf2]
      have hC_prod : C_pre ^ ((m + 1 : ℝ) - θ) * C_sup ^ (θ - (m : ℝ)) ≤ max C_pre C_sup := by
        calc C_pre ^ ((m + 1 : ℝ) - θ) * C_sup ^ (θ - (m : ℝ))
            ≤ (max C_pre C_sup) ^ ((m + 1 : ℝ) - θ) * (max C_pre C_sup) ^ (θ - (m : ℝ)) := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
          _ = (max C_pre C_sup) ^ (((m + 1 : ℝ) - θ) + (θ - (m : ℝ))) :=
              (Real.rpow_add' (le_max_of_le_left hCpre0) (by rw [hc_sum]; exact one_ne_zero)).symm
          _ = max C_pre C_sup := by rw [hc_sum, Real.rpow_one]
      have hdn_prod : (dyadicNorm α ∞ ∞ f) ^ ((m + 1 : ℝ) - θ) *
          (dyadicNorm α ∞ ∞ f) ^ (θ - (m : ℝ)) = dyadicNorm α ∞ ∞ f := by
        rw [← Real.rpow_add' (dyadicNorm_nonneg _ _ _ _) (by rw [hc_sum]; exact one_ne_zero),
          hc_sum, Real.rpow_one]
      have h2_prod : (2 : ℝ) ^ (-((j : ℝ) * (α - m)) * ((m + 1 : ℝ) - θ)) *
          (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))) * (θ - (m : ℝ))) =
          (2 : ℝ) ^ ((j : ℝ) * (θ - α)) := by
        rw [← Real.rpow_add two_pos]
        congr 1
        push_cast
        ring
      calc C_pre ^ ((m + 1 : ℝ) - θ) * (dyadicNorm α ∞ ∞ f) ^ ((m + 1 : ℝ) - θ) *
            (2 : ℝ) ^ (-((j : ℝ) * (α - m)) * ((m + 1 : ℝ) - θ)) *
            (C_sup ^ (θ - (m : ℝ)) * (dyadicNorm α ∞ ∞ f) ^ (θ - (m : ℝ)) *
              (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))) * (θ - (m : ℝ))))
          = (C_pre ^ ((m + 1 : ℝ) - θ) * C_sup ^ (θ - (m : ℝ))) *
              ((dyadicNorm α ∞ ∞ f) ^ ((m + 1 : ℝ) - θ) *
                (dyadicNorm α ∞ ∞ f) ^ (θ - (m : ℝ))) *
              ((2 : ℝ) ^ (-((j : ℝ) * (α - m)) * ((m + 1 : ℝ) - θ)) *
                (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))) * (θ - (m : ℝ)))) := by ring
        _ ≤ max C_pre C_sup * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ ((j : ℝ) * (θ - α)) := by
            rw [hdn_prod, h2_prod]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_prod (dyadicNorm_nonneg _ _ _ _)) (by positivity)
    exact hint.trans (mul_le_mul_of_nonneg_right hA_le (by positivity))
  have htsum_eq : taylorRemainder α (dyadicSum f) y x = ∑' j : ℕ, Ω j y x := by
    have hrα : (2 : ℝ) ^ (-α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
    have hsum_f : Summable (fun j : ℕ ↦ f j y) := by
      refine ((summable_geometric_of_lt_one (by positivity) hrα).mul_left
        (dyadicNorm α ∞ ∞ f)).of_norm_bounded fun j ↦ ?_
      refine (norm_dyadicBlock_le hf j y).trans_eq ?_
      rw [rpow_neg_mul_nat j α, mul_comm]
    have hsum_term : ∀ k ∈ multiIndexLt d α,
        Summable (fun j : ℕ ↦
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            partialDeriv k (f j) x) := by
      intro k hk
      have hk_lt : (k.degree : ℝ) < α := mem_multiIndexLt_iff.1 hk
      have hpd := isDyadicBlockSeq_partialDerivSeq k hf
      have hrk : (2 : ℝ) ^ (-(α - k.degree)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (sub_pos.2 hk_lt))
      have hsum_df : Summable (fun j : ℕ ↦ partialDeriv k (f j) x) := by
        refine ((summable_geometric_of_lt_one (by positivity) hrk).mul_left
          (dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k f))).of_norm_bounded fun j ↦ ?_
        refine (norm_dyadicBlock_le hpd.1 j x).trans_eq ?_
        rw [rpow_neg_mul_nat j (α - k.degree), mul_comm]
      exact hsum_df.const_smul _
    have hpoly_tsum : taylorPoly α (dyadicSum f) y x = ∑' j : ℕ, taylorPoly α (f j) y x := by
      simp only [taylorPoly_def]
      calc ∑ k ∈ multiIndexLt d α,
              ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                partialDeriv k (dyadicSum f) x
          = ∑ k ∈ multiIndexLt d α,
              ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                ∑' j : ℕ, partialDeriv k (f j) x := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [partialDeriv_dyadicSum_eq_tsum hα hf (mem_multiIndexLt_iff.1 hk) x]
        _ = ∑ k ∈ multiIndexLt d α,
              ∑' j : ℕ, ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                partialDeriv k (f j) x := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_lt : (k.degree : ℝ) < α := mem_multiIndexLt_iff.1 hk
            have hpd := isDyadicBlockSeq_partialDerivSeq k hf
            have hrk : (2 : ℝ) ^ (-(α - k.degree)) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (sub_pos.2 hk_lt))
            have hsum_df : Summable (fun j : ℕ ↦ partialDeriv k (f j) x) := by
              refine ((summable_geometric_of_lt_one (by positivity) hrk).mul_left
                (dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k f))).of_norm_bounded
                fun j ↦ ?_
              refine (norm_dyadicBlock_le hpd.1 j x).trans_eq ?_
              rw [rpow_neg_mul_nat j (α - k.degree), mul_comm]
            exact (hsum_df.hasSum.const_smul
              ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k)).tsum_eq.symm
        _ = ∑' j : ℕ, ∑ k ∈ multiIndexLt d α,
              ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                partialDeriv k (f j) x :=
            (Summable.tsum_finsetSum hsum_term).symm
    have hsum_poly : Summable (fun j : ℕ ↦ taylorPoly α (f j) y x) :=
      summable_sum hsum_term
    rw [taylorRemainder_def, hpoly_tsum, dyadicSum_apply, ← hsum_f.tsum_sub hsum_poly]
    rfl
  rw [htsum_eq]
  refine ((tsum_bound_of_rpow_nbhd (mul_nonneg (le_max_of_le_left hCpre0)
      (dyadicNorm_nonneg _ _ _ _)) hα hδ₁ hΩ_bd y x).2).trans_eq ?_
  rw [min_eq_left hδ₂]
  dsimp only [C_total]
  ring

/-- Smooth band-limited block sequence associated with Littlewood–Paley `L^∞` representatives
`f j` of `lpBlock χ ϱ (j - 1) u`. -/
def lpSmoothSeq {χ ϱ : CoordinateSpace d → ℝ} (_hLP : IsLPPartition d χ ϱ)
    (f : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
    ℕ → CoordinateSpace d → ℂ :=
  fun j ↦ smoothBandRep (by positivity : 0 < (4 / 3 : ℝ) * 2 ^ j) (f j)

/-- A Besov distribution `u ∈ B^α_{∞, ∞}` yields a `𝔹^α` sequence `lpSmoothSeq hLP f` of
radius `4 / 3` and `dyadicNorm` at most `2 ^ α * ‖u‖_{B^α_{∞, ∞}}`. -/
theorem isDyadicBlockSeq_lpSmoothSeq {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α : ℝ} {u : 𝓢'(CoordinateSpace d, ℂ)} (hu : MemLPBesov χ ϱ α ∞ ∞ u)
    {f : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (hf : ∀ j : ℕ, lpBlock χ ϱ ((j : ℤ) - 1) u = f j) :
    IsDyadicBlockSeq (4 / 3) α ∞ ∞ (lpSmoothSeq hLP f) ∧
      dyadicNorm α ∞ ∞ (lpSmoothSeq hLP f) ≤ (2 : ℝ) ^ α * lpBesovNorm χ ϱ α ∞ ∞ u := by
  have hvan_f (j : ℕ) : IsVanishingOn (𝓕 (f j : 𝓢'(CoordinateSpace d, ℂ)) :
      𝓢'(CoordinateSpace d, ℂ)) (closedBall (0 : CoordinateSpace d) ((4 / 3 : ℝ) * 2 ^ j))ᶜ := by
    rw [← hf j]
    exact isVanishingOn_fourier_lpBlock_shifted hLP j u
  have hseq : IsDyadicBlockSeq (4 / 3) α ∞ ∞ (lpSmoothSeq hLP f) := by
    refine ⟨by norm_num, fun j ↦ contDiff_smoothBandRep _ (f j), f, fun j ↦ ?_, hvan_f, ?_⟩
    · exact (smoothBandRep_ae_eq (by positivity : 0 < (4 / 3 : ℝ) * 2 ^ j) (hvan_f j)).symm
    · refine memℓp_infty ⟨(2 : ℝ) ^ α * lpBesovNorm χ ϱ α ∞ ∞ u,
        Set.forall_mem_range.2 fun j ↦ ?_⟩
      rw [Real.norm_of_nonneg (by positivity)]
      have hle := rpow_mul_norm_lpBlock_le hu hf j
      have hexp : (2 : ℝ) ^ ((j : ℝ) * α) =
          (2 : ℝ) ^ α * (2 : ℝ) ^ (((j : ℤ) - 1 : ℝ) * α) := by
        rw [← Real.rpow_add two_pos]
        congr 1
        push_cast
        ring
      rw [hexp, mul_assoc]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
  refine ⟨hseq, ?_⟩
  rw [dyadicNorm_eq_ciSup hseq fun j ↦
    (smoothBandRep_ae_eq (by positivity : 0 < (4 / 3 : ℝ) * 2 ^ j) (hvan_f j)).symm]
  refine ciSup_le fun j ↦ ?_
  have hle := rpow_mul_norm_lpBlock_le hu hf j
  have hexp : (2 : ℝ) ^ ((j : ℝ) * α) =
      (2 : ℝ) ^ α * (2 : ℝ) ^ (((j : ℤ) - 1 : ℝ) * α) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  rw [hexp, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- Canonical `C^{\lfloor α \rfloor_+}` bounded representative of `u ∈ B^α_{∞, ∞}` for `α > 0`. -/
def besovRep {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ) {α : ℝ} (_hα : 0 < α)
    {u : 𝓢'(CoordinateSpace d, ℂ)} (hu : MemLPBesov χ ϱ α ∞ ∞ u) : CoordinateSpace d → ℂ :=
  dyadicSum (lpSmoothSeq hLP (memLPBesov_iff.1 hu).choose)

/-- Pointwise definition of `lpSmoothSeq`. -/
theorem lpSmoothSeq_apply {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (f : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) (j : ℕ) :
    lpSmoothSeq hLP f j = smoothBandRep (by positivity : 0 < (4 / 3 : ℝ) * 2 ^ j) (f j) := by
  rfl

/-- Representation of `besovRep` for any sequence `f` of `L^∞` block representatives of `u`. -/
theorem besovRep_eq_dyadicSum {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α : ℝ} (hα : 0 < α) {u : 𝓢'(CoordinateSpace d, ℂ)} (hu : MemLPBesov χ ϱ α ∞ ∞ u)
    {f : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (hf : ∀ j : ℕ, lpBlock χ ϱ ((j : ℤ) - 1) u = f j) :
    besovRep hLP hα hu = dyadicSum (lpSmoothSeq hLP f) := by
  dsimp only [besovRep]
  congr 2
  funext j
  exact LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, ← hf j, ← (memLPBesov_iff.1 hu).choose_spec.1 j]

/-- Regularity `ContDiff ℝ m (besovRep hLP hα hu)` for all `(m : ℝ) < α`. -/
theorem contDiff_besovRep {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ) {α : ℝ}
    (hα : 0 < α) {u : 𝓢'(CoordinateSpace d, ℂ)} (hu : MemLPBesov χ ϱ α ∞ ∞ u)
    {m : ℕ} (hm : (m : ℝ) < α) :
    ContDiff ℝ m (besovRep hLP hα hu) :=
  contDiff_dyadicSum hα
    (isDyadicBlockSeq_lpSmoothSeq hLP hu (memLPBesov_iff.1 hu).choose_spec.1).1 hm

/-- Distributional compatibility and `L^∞` membership of `besovRep hLP hα hu`. -/
theorem memLp_besovRep_and_toDistr_eq {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α : ℝ} (hα : 0 < α) {u : 𝓢'(CoordinateSpace d, ℂ)} (hu : MemLPBesov χ ϱ α ∞ ∞ u) :
    ∃ hmem : MemLp (besovRep hLP hα hu) ∞ (volume : Measure (CoordinateSpace d)),
      (hmem.toLp (besovRep hLP hα hu) : 𝓢'(CoordinateSpace d, ℂ)) = u := by
  let f := (memLPBesov_iff.1 hu).choose
  have hf := (memLPBesov_iff.1 hu).choose_spec.1
  have hseq := (isDyadicBlockSeq_lpSmoothSeq hLP hu hf).1
  have hmem : MemLp (besovRep hLP hα hu) ∞ volume := memLp_dyadicSum hα hseq
  refine ⟨hmem, ?_⟩
  have hlp_eq : hmem.toLp (besovRep hLP hα hu) = dyadicSumLp hα hseq :=
    Lp.ext (hmem.coeFn_toLp.trans (dyadicSumLp_ae_eq hα hseq).symm)
  rw [hlp_eq]
  have hlim1 := tendsto_sum_dyadicBlock_toDistr hα hseq
  have hlim2 := tendsto_sum_lpBlock hLP u
  have heq_seq : (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      ((dyadicBlockLp hseq j : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ))) =
      fun N : ℕ ↦ ∑ j ∈ Finset.range N, lpBlock χ ϱ ((j : ℤ) - 1) u := by
    funext N
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvan_j : IsVanishingOn (𝓕 (f j : 𝓢'(CoordinateSpace d, ℂ)) :
        𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) ((4 / 3 : ℝ) * 2 ^ j))ᶜ := by
      rw [← hf j]; exact isVanishingOn_fourier_lpBlock_shifted hLP j u
    have hfj_eq : dyadicBlockLp hseq j = f j :=
      Lp.ext ((dyadicBlockLp_ae_eq hseq j).trans
        (smoothBandRep_ae_eq (by positivity : 0 < (4 / 3 : ℝ) * 2 ^ j) hvan_j))
    rw [hfj_eq, ← hf j]
  rw [heq_seq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- Uniqueness of continuous bounded representatives: any continuous function `g ∈ L^∞` whose
distribution equals `u` agrees pointwise everywhere with `besovRep hLP hα hu`. -/
theorem besovRep_eq_of_memLp {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α : ℝ} (hα : 0 < α) {u : 𝓢'(CoordinateSpace d, ℂ)} (hu : MemLPBesov χ ϱ α ∞ ∞ u)
    {g : CoordinateSpace d → ℂ} (hg_cont : Continuous g)
    (hg_mem : MemLp g ∞ (volume : Measure (CoordinateSpace d)))
    (hg_eq : (hg_mem.toLp g : 𝓢'(CoordinateSpace d, ℂ)) = u) :
    g = besovRep hLP hα hu := by
  obtain ⟨hrep_mem, hrep_eq⟩ := memLp_besovRep_and_toDistr_eq hLP hα hu
  have hlp : hg_mem.toLp g = hrep_mem.toLp (besovRep hLP hα hu) :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, hg_eq, hrep_eq]
  have hae : g =ᵐ[volume] besovRep hLP hα hu :=
    hg_mem.coeFn_toLp.symm.trans
      ((EventuallyEq.of_eq
        (congrArg (fun x : Lp ℂ ∞ volume ↦ (x : CoordinateSpace d → ℂ)) hlp)).trans
        hrep_mem.coeFn_toLp)
  exact (hg_cont.ae_eq_iff_eq volume
    (contDiff_besovRep hLP hα hu (m := 0) (by simpa using hα)).continuous).1 hae

/-- Uniform boundedness and continuity of `∂^k (besovRep hLP hα hu)` for `|k| < α`. -/
theorem exists_norm_partialDeriv_besovRep_le {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α : ℝ} (hα : 0 < α) {k : MultiIndex d}
    (hk : (k.degree : ℝ) < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : 𝓢'(CoordinateSpace d, ℂ)} (hu : MemLPBesov χ ϱ α ∞ ∞ u)
      (x : CoordinateSpace d),
      ‖partialDeriv k (besovRep hLP hα hu) x‖ ≤ C * lpBesovNorm χ ϱ α ∞ ∞ u := by
  let C : ℝ := (1 - (2 : ℝ) ^ (-(α - k.degree)))⁻¹ *
    (bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree) * (2 : ℝ) ^ α
  have hak : 0 < α - k.degree := sub_pos.2 hk
  have hr : (2 : ℝ) ^ (-(α - k.degree)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hak)
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hr.le))
    (mul_nonneg (bernsteinConst_nonneg d k) (by positivity))) (by positivity)
  refine ⟨C, hC0, fun {u} hu x ↦ ?_⟩
  have hseq := isDyadicBlockSeq_lpSmoothSeq hLP hu (memLPBesov_iff.1 hu).choose_spec.1
  refine (norm_partialDeriv_dyadicSum_le hα hseq.1 hk x).trans ?_
  calc (1 - (2 : ℝ) ^ (-(α - k.degree)))⁻¹ * (bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree) *
        dyadicNorm α ∞ ∞ (lpSmoothSeq hLP (memLPBesov_iff.1 hu).choose)
      ≤ (1 - (2 : ℝ) ^ (-(α - k.degree)))⁻¹ * (bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree) *
          ((2 : ℝ) ^ α * lpBesovNorm χ ϱ α ∞ ∞ u) :=
        mul_le_mul_of_nonneg_left hseq.2
          (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hr.le))
            (mul_nonneg (bernsteinConst_nonneg d k) (by positivity)))
    _ = C * lpBesovNorm χ ϱ α ∞ ∞ u := by dsimp only [C]; ring

/-- Besov Taylor remainder estimate: for non-integer `α > 0`, any `u ∈ B^α_{∞, ∞}` has a bounded
$C^{\lfloor \alpha \rfloor_+}$ representative `besovRep hLP hα hu` satisfying
`‖taylorRemainder α (besovRep hLP hα hu) y x‖ ≤ C * ‖u‖_{B^α_{∞,∞}} * ‖y - x‖ ^ α`. -/
theorem exists_norm_taylorRemainder_besovRep_le (d : ℕ) {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α : ℝ} (hα : 0 < α) (hα_not : ∀ n : ℕ, α ≠ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : 𝓢'(CoordinateSpace d, ℂ)} (hu : MemLPBesov χ ϱ α ∞ ∞ u)
      (y x : CoordinateSpace d),
      ‖taylorRemainder α (besovRep hLP hα hu) y x‖ ≤
        C * lpBesovNorm χ ϱ α ∞ ∞ u * ‖y - x‖ ^ α := by
  obtain ⟨C₀, hC₀, hT⟩ := norm_taylorRemainder_dyadicSum_le d (R := 4 / 3) hα hα_not
  refine ⟨C₀ * (2 : ℝ) ^ α, mul_nonneg hC₀ (by positivity), fun {u} hu y x ↦ ?_⟩
  have hseq := isDyadicBlockSeq_lpSmoothSeq hLP hu (memLPBesov_iff.1 hu).choose_spec.1
  refine (hT hseq.1 y x).trans ?_
  calc C₀ * dyadicNorm α ∞ ∞ (lpSmoothSeq hLP (memLPBesov_iff.1 hu).choose) * ‖y - x‖ ^ α
      ≤ C₀ * ((2 : ℝ) ^ α * lpBesovNorm χ ϱ α ∞ ∞ u) * ‖y - x‖ ^ α := by
        gcongr
        exact hseq.2
    _ = C₀ * (2 : ℝ) ^ α * lpBesovNorm χ ϱ α ∞ ∞ u * ‖y - x‖ ^ α := by ring

end LemmaHos20AndTaylor

end Papers.arxiv_2409_10817
