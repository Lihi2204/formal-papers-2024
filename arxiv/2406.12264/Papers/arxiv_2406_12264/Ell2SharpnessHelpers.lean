module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emanuele Zappala, "Projection Methods for Operator Learning and Universal Approximation",
arXiv:2406.12264 (arXiv:2406.12264v5), https://arxiv.org/abs/2406.12264.
Original paper copyright (c) 2026 Emanuele Zappala, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Shared `L²(ℕ, count)` Helpers for Galerkin Sharpness Witnesses

Provides the orthonormal standard basis `ell2Basis` and square-summable geometric tail vector
`ell2TailVec` in `Lp ℝ 2 (Measure.count : Measure ℕ)` together with coordinate, norm, inner-product,
and finite-span density lemmas shared by `GalerkinSharpness` and `GalerkinDegSharpness`.

## Main declarations

- `Papers.arxiv_2406_12264.L2Count`
- `Papers.arxiv_2406_12264.ell2Basis`
- `Papers.arxiv_2406_12264.ell2TailVec`
- `Papers.arxiv_2406_12264.dense_union_span_ell2Basis`
-/

public section

namespace Papers.arxiv_2406_12264

open scoped BigOperators ENNReal RealInnerProductSpace
open Filter MeasureTheory Topology

/-- `ℓ²(ℕ, ℝ)` realized as `Lp ℝ 2 (Measure.count : Measure ℕ)`. -/
abbrev L2Count : Type := Lp ℝ 2 (Measure.count : Measure ℕ)

/-- Standard unit basis vector supported at `{k}` in `L2Count`. -/
noncomputable def ell2Basis (k : ℕ) : L2Count :=
  indicatorConstLp 2 (MeasurableSet.singleton k) (by simp) (1 : ℝ)

lemma norm_ell2Basis (k : ℕ) : ‖ell2Basis k‖ = 1 := by
  rw [ell2Basis, norm_indicatorConstLp (by norm_num) (by norm_num),
    Measure.real_def, Measure.count_singleton]
  simp

lemma ell2Basis_apply (k m : ℕ) :
    ell2Basis k m = if m = k then 1 else 0 := by
  have h := Measure.ae_count_iff.mp (indicatorConstLp_coeFn (p := 2)
    (hs := MeasurableSet.singleton k) (hμs := by simp) (c := (1 : ℝ))) m
  simpa [ell2Basis, Set.indicator_apply, Set.mem_singleton_iff] using h

lemma ell2Basis_inner_left (k : ℕ) (x : L2Count) :
    ⟪ell2Basis k, x⟫ = x k := by
  rw [ell2Basis, L2.inner_indicatorConstLp_one (MeasurableSet.singleton k) (by simp) x,
    Measure.restrict_singleton, Measure.count_singleton, one_smul, integral_dirac]

lemma ell2Basis_inner_right (x : L2Count) (k : ℕ) :
    ⟪x, ell2Basis k⟫ = x k := by
  rw [real_inner_comm, ell2Basis_inner_left]

lemma ell2Basis_inner_eq (m n : ℕ) :
    ⟪ell2Basis m, ell2Basis n⟫ = if m = n then 1 else 0 := by
  rw [ell2Basis_inner_left, ell2Basis_apply]

lemma ell2_ext {u v : L2Count} (h : ∀ m : ℕ, u m = v m) : u = v :=
  Lp.ext (Measure.ae_count_iff.mpr h)

lemma ell2_zero_apply (m : ℕ) : ((0 : L2Count) : ℕ → ℝ) m = 0 :=
  Measure.ae_count_iff.mp (Lp.coeFn_zero ℝ 2 (Measure.count : Measure ℕ)) m

lemma ell2_add_apply (u v : L2Count) (m : ℕ) : (u + v) m = u m + v m :=
  Measure.ae_count_iff.mp (Lp.coeFn_add u v) m

lemma ell2_sub_apply (u v : L2Count) (m : ℕ) : (u - v) m = u m - v m :=
  Measure.ae_count_iff.mp (Lp.coeFn_sub u v) m

lemma ell2_smul_apply (c : ℝ) (u : L2Count) (m : ℕ) : (c • u) m = c * u m :=
  Measure.ae_count_iff.mp (Lp.coeFn_smul c u) m

lemma ell2_sum_apply {ι : Type*} (s : Finset ι) (g : ι → L2Count) (m : ℕ) :
    (∑ k ∈ s, g k) m = ∑ k ∈ s, g k m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ell2_zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, ell2_add_apply, ih, Finset.sum_insert ha]

lemma ell2_summable_sq (u : L2Count) : Summable fun k : ℕ ↦ (u k) ^ 2 := by
  have hint := L2.integrable_inner (𝕜 := ℝ) u u
  simp_rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at hint
  have hsum := integrable_count_iff.mp hint
  have hnorm : (fun k : ℕ ↦ ‖(u k) ^ 2‖) = fun k : ℕ ↦ (u k) ^ 2 :=
    funext fun k ↦ abs_of_nonneg (sq_nonneg (u k))
  rwa [hnorm] at hsum

lemma ell2_norm_sq_eq_tsum (u : L2Count) : ‖u‖ ^ 2 = ∑' k : ℕ, (u k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    integral_countable (L2.integrable_inner (𝕜 := ℝ) u u)]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    real_inner_self_eq_norm_sq (F := ℝ), Real.norm_eq_abs, sq_abs]

lemma ell2_norm_apply_le (u : L2Count) (k : ℕ) : |u k| ≤ ‖u‖ := by
  have hle : (u k) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [ell2_norm_sq_eq_tsum]
    exact (ell2_summable_sq u).le_tsum k fun _ _ ↦ sq_nonneg _
  have hsq : |u k| ^ 2 ≤ ‖u‖ ^ 2 := by simpa only [sq_abs] using hle
  nlinarith [norm_nonneg u, abs_nonneg (u k)]

lemma dense_union_span_ell2Basis :
    Dense (⋃ n : ℕ, (Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ ell2Basis k) :
      Set L2Count)) := by
  rw [Metric.dense_iff]
  intro u ε hε
  have hsum := (ell2_summable_sq u).hasSum
  have htend : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range (N + 1), (u k) ^ 2)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (u k) ^ 2)
        atTop (𝓝 (∑' k : ℕ, (u k) ^ 2)) :=
      hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [← sub_self (∑' k : ℕ, (u k) ^ 2)]
    exact (tendsto_const_nhds (x := ∑' k : ℕ, (u k) ^ 2)).sub h0
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε ^ 2) (sq_pos_of_pos hε)
  let y : L2Count := ∑ k ∈ Finset.range (N + 1), u k • ell2Basis k
  have hy_mem : y ∈ Submodule.span ℝ (Set.range fun k : Fin (N + 1) ↦ ell2Basis k) :=
    Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩)
  refine ⟨y, ?_, Set.mem_iUnion.mpr ⟨N, hy_mem⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hy_coord : ∀ m : ℕ, (u - y) m = if m < N + 1 then 0 else u m := fun m ↦ by
    rw [ell2_sub_apply, ell2_sum_apply]
    have hterm : ∀ k ∈ Finset.range (N + 1), (u k • ell2Basis k) m =
        if k = m then u m else 0 := fun k _ ↦ by
      rw [ell2_smul_apply, ell2Basis_apply]
      by_cases hk : k = m
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (N + 1)) m (fun _ ↦ u m)]
    by_cases hm : m < N + 1
    · simp [hm, Finset.mem_range.mpr hm]
    · simp [hm, Finset.mem_range]
  have hnorm_sq : ‖u - y‖ ^ 2 = ∑' j : ℕ, (u (j + (N + 1))) ^ 2 := by
    rw [ell2_norm_sq_eq_tsum]
    have hsplit := ((ell2_summable_sq (u - y)).sum_add_tsum_nat_add (N + 1)).symm
    have hhead : ∑ k ∈ Finset.range (N + 1), ((u - y) k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk' : k < N + 1 := Finset.mem_range.mp hk
        rw [hy_coord k]
        simp [hk']
    have htail : (fun j : ℕ ↦ ((u - y) (j + (N + 1))) ^ 2) =
        fun j : ℕ ↦ (u (j + (N + 1))) ^ 2 := by
      ext j
      have hj : ¬ (j + (N + 1) < N + 1) := by omega
      rw [hy_coord (j + (N + 1))]
      simp [hj]
    rw [hhead, zero_add, htail] at hsplit
    exact hsplit
  have htail_eq : ∑' j : ℕ, (u (j + (N + 1))) ^ 2 =
      (∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range (N + 1), (u k) ^ 2 :=
    eq_sub_of_add_eq' ((ell2_summable_sq u).sum_add_tsum_nat_add (N + 1))
  have hlt : ‖u - y‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq, htail_eq]
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hN'
    · exact hN'
    · rw [← htail_eq]
      exact tsum_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (u - y), hε]

private lemma memLp_ell2Tail :
    MemLp (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ k) 2 Measure.count := by
  refine (memLp_two_iff_integrable_sq
    (Measurable.of_discrete.aestronglyMeasurable)).mpr (integrable_count_iff.mpr ?_)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  split_ifs with hk
  · simp
  · rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num

/-- Square-summable geometric tail vector `∑_{k ≥ 1} 2^{-k} e_k` in `L2Count`. -/
noncomputable def ell2TailVec : L2Count :=
  memLp_ell2Tail.toLp (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ k)

lemma ell2TailVec_apply (k : ℕ) :
    ell2TailVec k = if k = 0 then 0 else (2 : ℝ)⁻¹ ^ k :=
  Measure.ae_count_iff.mp (MemLp.coeFn_toLp memLp_ell2Tail) k

lemma geom_quarter_sum (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      ring

lemma norm_sq_ell2TailVec : ‖ell2TailVec‖ ^ 2 = 1 / 3 := by
  rw [ell2_norm_sq_eq_tsum, (ell2_summable_sq ell2TailVec).tsum_eq_zero_add]
  have h0 : (ell2TailVec 0) ^ 2 = 0 := by simp [ell2TailVec_apply]
  have htail : (fun k : ℕ ↦ (ell2TailVec (k + 1)) ^ 2) =
      fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
    ext k
    simp only [ell2TailVec_apply, Nat.succ_ne_zero, ↓reduceIte]
    rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, pow_succ']
    norm_num
  rw [h0, zero_add, htail, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)]
  norm_num

lemma sum_sq_ell2TailVec_fin (n : ℕ) :
    ∑ k : Fin (n + 1), (ell2TailVec k) ^ 2 = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
  induction n with
  | zero => simp [ell2TailVec_apply]
  | succ n ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc]
      rw [ih]
      simp only [ell2TailVec_apply, Nat.succ_ne_zero, ↓reduceIte]
      rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]
      norm_num
      ring

end Papers.arxiv_2406_12264
