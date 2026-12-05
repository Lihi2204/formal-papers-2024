module

/- Source paper attribution (adapted work):
   Adapted from: Yi C. Huang and Sijie Luo,
   "On noncommutative Hölder inequality of Sukochev and Zanin for weak Schatten class",
   arXiv:2403.17990, https://arxiv.org/abs/2403.17990.
   Copyright (c) 2024 Yi C. Huang and Sijie Luo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2403_17990.SingularValueStep
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Finite-Rank Diagonal Operators and Sharpness Model (`arXiv:2403.17990`)

Finite-rank orthonormal diagonal operators on arbitrary `RCLike` inner product spaces, their
exact singular values and weak Schatten quasi-norms, the weighted AM-GM lower bound for the
reversed rank-`n` diagonal product used in Section 2 of `arXiv:2403.17990`
(`HuaY-LuoSJ-HolderSchatten.ltx`, lines 394–396), and concrete
specializations to `ℓ²(ℕ, ℂ)` via `lp.diagonalCLM`.

## Main declarations

- **Infinite-dimensional Hilbert basis index**:
  `HilbertBasis.infinite_of_not_finiteDimensional`.
- **Finite-rank diagonal operators**:
  `ContinuousLinearMap.diagRankOp`, `ContinuousLinearMap.diagRankOp_def`,
  `ContinuousLinearMap.diagRankOp_apply`,
  `ContinuousLinearMap.diagRankOp_apply_of_orthonormal`,
  `ContinuousLinearMap.diagRankOp_apply_of_orthogonal`,
  `ContinuousLinearMap.diagRankOp_comp`,
  `ContinuousLinearMap.rank_diagRankOp_le`,
  `ContinuousLinearMap.memWeakSchatten_diagRankOp`,
  `ContinuousLinearMap.singularValue_diagRankOp_of_antitone`,
  `ContinuousLinearMap.singularValue_diagRankOp_of_monotone`,
  `ContinuousLinearMap.le_singularValue_diagRankOp_last`.
- **Canonical rank-`n` diagonal sequences and weighted AM-GM lower bound**:
  `ContinuousLinearMap.invRpowNNSeq`, `ContinuousLinearMap.invRpowNNSeq_def`,
  `ContinuousLinearMap.coe_invRpowNNSeq`,
  `ContinuousLinearMap.revInvRpowNNSeq`, `ContinuousLinearMap.revInvRpowNNSeq_def`,
  `ContinuousLinearMap.coe_revInvRpowNNSeq`,
  `ContinuousLinearMap.antitone_invRpowNNSeq`,
  `ContinuousLinearMap.monotone_revInvRpowNNSeq`,
  `ContinuousLinearMap.weakSchattenENorm_diagRankOp_invRpowNNSeq`,
  `ContinuousLinearMap.weakSchattenNorm_diagRankOp_invRpowNNSeq`,
  `ContinuousLinearMap.weakSchattenENorm_diagRankOp_revInvRpowNNSeq`,
  `ContinuousLinearMap.weakSchattenNorm_diagRankOp_revInvRpowNNSeq`,
  `ContinuousLinearMap.invRpow_mul_revInvRpow_ge`,
  `ContinuousLinearMap.weakSchattenNorm_diagRankOp_inv_comp_rev_ge`,
  `ContinuousLinearMap.weakSchattenENorm_diagRankOp_inv_comp_aligned`,
  `ContinuousLinearMap.weakSchattenNorm_diagRankOp_inv_comp_aligned`.
- **Concrete `ℓ²(ℕ, ℂ)` diagonal operators**:
  `lp.finInvRpowSeq`, `lp.finInvRpowSeq_def`, `lp.finInvRpowSeq_apply`,
  `lp.finRevInvRpowSeq`, `lp.finRevInvRpowSeq_def`, `lp.finRevInvRpowSeq_apply`,
  `lp.diagonalCLM_finInvRpowSeq_eq_diagRankOp`,
  `lp.diagonalCLM_finRevInvRpowSeq_eq_diagRankOp`,
  `lp.weakSchattenENorm_diagonalCLM_finInvRpowSeq`,
  `lp.weakSchattenNorm_diagonalCLM_finInvRpowSeq`,
  `lp.memWeakSchatten_diagonalCLM_finInvRpowSeq`,
  `lp.weakSchattenENorm_diagonalCLM_finRevInvRpowSeq`,
  `lp.weakSchattenNorm_diagonalCLM_finRevInvRpowSeq`,
  `lp.memWeakSchatten_diagonalCLM_finRevInvRpowSeq`,
  `lp.weakSchattenNorm_diagonalCLM_finInvRpowSeq_comp_finRevInvRpowSeq_ge`,
  `lp.infInvRpowSeq`, `lp.infInvRpowSeq_apply`,
  `lp.singularValue_diagonalCLM_infInvRpowSeq`,
  `lp.weakSchattenENorm_diagonalCLM_infInvRpowSeq`,
  `lp.weakSchattenNorm_diagonalCLM_infInvRpowSeq`,
  `lp.memWeakSchatten_diagonalCLM_infInvRpowSeq`.

## Source correspondence

`HuaY-LuoSJ-HolderSchatten.ltx` (Section 2, lines 394–396):
- Rank-`n` diagonal sharpness family $\{k^{-1/p}\}_{1 \le k \le n}$ and its reversed
  counterpart $\{(n + 1 - k)^{-1/q}\}_{1 \le k \le n}$: `diagRankOp`, `invRpowNNSeq`,
  `revInvRpowNNSeq`, `invRpow_mul_revInvRpow_ge`, `weakSchattenNorm_diagRankOp_inv_comp_rev_ge`.
-/

public section
noncomputable section

open Filter Set TopologicalSpace Topology
open scoped ENNReal NNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2403_17990

open _root_.ContinuousLinearMap

namespace HilbertBasis

/-- Any Hilbert basis of an infinite-dimensional inner product space has an infinite index
type. -/
theorem infinite_of_not_finiteDimensional {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (hInf : ¬ FiniteDimensional 𝕜 H) (b : HilbertBasis ι 𝕜 H) : Infinite ι := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have : Fintype ι := Fintype.ofFinite ι
  exact hInf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

end HilbertBasis

namespace ContinuousLinearMap

open InnerProductSpace

/-! ### Finite-rank diagonal operators on inner product spaces -/

section DiagRankOp

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Finite-rank diagonal operator $\sum_{k=0}^{n-1} d_k \langle v_k, \cdot \rangle v_k$
along a sequence `v : ℕ → H`. -/
def diagRankOp (v : ℕ → H) (n : ℕ) (d : Fin n → 𝕜) : H →L[𝕜] H :=
  ∑ k : Fin n, d k • rankOne 𝕜 (v k) (v k)

/-- Definitional unfolding of `diagRankOp`. -/
theorem diagRankOp_def (v : ℕ → H) (n : ℕ) (d : Fin n → 𝕜) :
    diagRankOp v n d = ∑ k : Fin n, d k • rankOne 𝕜 (v k) (v k) := by
  rw [diagRankOp]

/-- Pointwise evaluation of `diagRankOp`. -/
@[simp]
theorem diagRankOp_apply (v : ℕ → H) (n : ℕ) (d : Fin n → 𝕜) (x : H) :
    diagRankOp v n d x = ∑ k : Fin n, (d k * ⟪v k, x⟫_𝕜) • v k := by
  simp [diagRankOp_def, sum_apply, smul_apply, rankOne_apply, smul_smul]

/-- An orthonormal diagonal operator acts diagonally on the vectors `v j` for `j : Fin n`. -/
theorem diagRankOp_apply_of_orthonormal {v : ℕ → H} (hv : Orthonormal 𝕜 v) (n : ℕ)
    (d : Fin n → 𝕜) (j : Fin n) :
    diagRankOp v n d (v j) = d j • v j := by
  rw [diagRankOp_apply, Finset.sum_eq_single j]
  · have hj : ⟪v (j : ℕ), v (j : ℕ)⟫_𝕜 = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hv.1 (j : ℕ)]
    rw [hj, mul_one]
  · intro k _ hkj
    rw [hv.inner_eq_zero (Fin.val_ne_of_ne hkj), mul_zero, zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- A finite-rank diagonal operator vanishes on vectors orthogonal to `v k` for all
`k : Fin n`. -/
theorem diagRankOp_apply_of_orthogonal (v : ℕ → H) (n : ℕ) (d : Fin n → 𝕜) {x : H}
    (hx : ∀ k : Fin n, ⟪v k, x⟫_𝕜 = 0) :
    diagRankOp v n d x = 0 := by
  rw [diagRankOp_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hx k, mul_zero, zero_smul]

/-- Composition of two diagonal operators along the same orthonormal sequence multiplies their
diagonal coefficients pointwise. -/
theorem diagRankOp_comp {v : ℕ → H} (hv : Orthonormal 𝕜 v) (n : ℕ) (d₁ d₂ : Fin n → 𝕜) :
    diagRankOp v n d₁ ∘L diagRankOp v n d₂ = diagRankOp v n (fun k ↦ d₁ k * d₂ k) := by
  ext x
  simp only [comp_apply]
  rw [diagRankOp_apply v n d₂ x, map_sum]
  simp_rw [map_smul, diagRankOp_apply_of_orthonormal hv, smul_smul, diagRankOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf

/-- A rank-`n` diagonal operator has rank at most `n`. -/
theorem rank_diagRankOp_le (v : ℕ → H) (n : ℕ) (d : Fin n → 𝕜) :
    (diagRankOp v n d).rank ≤ n := by
  classical
  have hrange : LinearMap.range (diagRankOp v n d : H →ₗ[𝕜] H) ≤
      Submodule.span 𝕜 ((Finset.univ.image fun k : Fin n ↦ v k : Finset H) : Set H) := by
    rintro _ ⟨x, rfl⟩
    simp only [coe_coe, diagRankOp_apply]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  calc
    (diagRankOp v n d).rank
        ≤ Module.rank 𝕜 (Submodule.span 𝕜
            ((Finset.univ.image fun k : Fin n ↦ v k : Finset H) : Set H)) :=
          Submodule.rank_mono hrange
    _ ≤ n := (rank_span_finset_le _).trans (by
        exact_mod_cast Finset.card_image_le.trans (by simp))

/-- Every finite-rank diagonal operator `diagRankOp v n d` lies in the weak Schatten class
$\mathcal{S}_{p,\infty}$ for every `0 < p`. -/
theorem memWeakSchatten_diagRankOp (v : ℕ → H) (n : ℕ) (d : Fin n → 𝕜) {p : ℝ} (hp : 0 < p) :
    (diagRankOp v n d).MemWeakSchatten p := by
  rw [memWeakSchatten_iff_weakSchattenENorm_ne_top]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ eNorm_ne_top)
    ((diagRankOp v n d).weakSchattenENorm_le_of_rank_le hp (rank_diagRankOp_le v n d))
  exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp.le) (ENNReal.natCast_ne_top n)

private theorem diagRankOp_hilbertBasis_apply_not_mem {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (emb : ℕ ↪ ι) (n : ℕ) (d : Fin n → 𝕜) {i : ι} (hi : ∀ k : Fin n, emb k ≠ i) :
    diagRankOp (fun k ↦ b (emb k)) n d (b i) = 0 :=
  diagRankOp_apply_of_orthogonal _ n d fun k ↦ b.orthonormal.inner_eq_zero (hi k)

private theorem pairwise_inner_diagRankOp_hilbertBasis {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (emb : ℕ ↪ ι) (n : ℕ) (d : Fin n → 𝕜) :
    Pairwise fun i j : ι ↦
      ⟪diagRankOp (fun k ↦ b (emb k)) n d (b i),
        diagRankOp (fun k ↦ b (emb k)) n d (b j)⟫_𝕜 = 0 := by
  intro i j hij
  by_cases hi : ∃ k : Fin n, emb k = i
  · obtain ⟨k, rfl⟩ := hi
    by_cases hj : ∃ l : Fin n, emb l = j
    · obtain ⟨l, rfl⟩ := hj
      have horth : Orthonormal 𝕜 (fun m ↦ b (emb m)) := b.orthonormal.comp emb emb.injective
      rw [diagRankOp_apply_of_orthonormal horth, diagRankOp_apply_of_orthonormal horth,
        inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
    · push Not at hj
      rw [diagRankOp_hilbertBasis_apply_not_mem b emb n d hj, inner_zero_right]
  · push Not at hi
    rw [diagRankOp_hilbertBasis_apply_not_mem b emb n d hi, inner_zero_left]

/-- Exact singular values of a finite-rank diagonal operator on a Hilbert basis with antitone
nonnegative real coefficients. -/
theorem singularValue_diagRankOp_of_antitone {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (emb : ℕ ↪ ι) {n : ℕ} {a : Fin n → ℝ≥0} (ha : Antitone a) (m : ℕ) :
    (diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((a k : ℝ) : 𝕜))).singularValue m =
      if h : m < n then a ⟨m, h⟩ else 0 := by
  set T : H →L[𝕜] H := diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((a k : ℝ) : 𝕜))
  by_cases hm : m < n
  · simp only [hm, ↓reduceDIte]
    have hpair := pairwise_inner_diagRankOp_hilbertBasis b emb n (fun k ↦ ((a k : ℝ) : 𝕜))
    have horth : Orthonormal 𝕜 (fun k ↦ b (emb k)) := b.orthonormal.comp emb emb.injective
    have hnorm (k : Fin n) : ‖T (b (emb k))‖ = (a k : ℝ) := by
      dsimp only [T]
      rw [diagRankOp_apply_of_orthonormal horth, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (a k).coe_nonneg, b.orthonormal.1 (emb k), mul_one]
    refine le_antisymm ?_ ?_
    · let f : Fin n ↪ ι := ⟨fun k ↦ emb k.1, emb.injective.comp Fin.val_injective⟩
      refine b.singularValue_le_of_pairwise_inner_eq_zero hpair
        (s := (Finset.Iio (⟨m, hm⟩ : Fin n)).map f) ?_ fun i hi ↦ ?_
      · rw [Finset.card_map, Fin.card_Iio]
      · by_cases hmem : ∃ k : Fin n, emb k = i
        · obtain ⟨k, rfl⟩ := hmem
          have hk_ge : (⟨m, hm⟩ : Fin n) ≤ k := by
            by_contra hlt
            push Not at hlt
            exact hi (Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr hlt, rfl⟩)
          rw [hnorm k]
          exact NNReal.coe_le_coe.mpr (ha hk_ge)
        · push Not at hmem
          rw [diagRankOp_hilbertBasis_apply_not_mem b emb n _ hmem, norm_zero]
          exact (a ⟨m, hm⟩).coe_nonneg
    · let f : Fin n ↪ ι := ⟨fun k ↦ emb k.1, emb.injective.comp Fin.val_injective⟩
      refine NNReal.coe_le_coe.mp (b.le_singularValue_of_pairwise_inner_eq_zero hpair
        (s := (Finset.Iic (⟨m, hm⟩ : Fin n)).map f) ?_ fun i hi ↦ ?_)
      · rw [Finset.card_map, Fin.card_Iic]
        exact Nat.lt_succ_self m
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
        have hfk : f k = emb k.1 := rfl
        rw [hfk]
        change (a ⟨m, hm⟩ : ℝ) ≤ ‖T (b (emb k.1))‖
        rw [hnorm k]
        exact NNReal.coe_le_coe.mpr (ha (Finset.mem_Iic.mp hk))
  · simp only [hm, ↓reduceDIte]
    exact T.singularValue_eq_zero_of_rank_le
      ((rank_diagRankOp_le _ _ _).trans (Nat.cast_le.mpr (not_lt.mp hm)))

/-- Exact singular values of a finite-rank diagonal operator on a Hilbert basis with monotone
nonnegative real coefficients. -/
theorem singularValue_diagRankOp_of_monotone {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (emb : ℕ ↪ ι) {n : ℕ} {a : Fin n → ℝ≥0} (ha : Monotone a) (m : ℕ) :
    (diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((a k : ℝ) : 𝕜))).singularValue m =
      if h : m < n then a ⟨n - 1 - m, by omega⟩ else 0 := by
  let embRev : ℕ ↪ ι :=
    ⟨fun k ↦ if k < n then emb (n - 1 - k) else emb k, fun k₁ k₂ h ↦ by
      dsimp only at h
      split_ifs at h with h1 h2 <;> have hinj := emb.injective h <;> omega⟩
  have hrev_eq :
      diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((a k : ℝ) : 𝕜)) =
        diagRankOp (fun k ↦ b (embRev k)) n (fun k ↦ ((a (Fin.rev k) : ℝ) : 𝕜)) := by
    rw [diagRankOp_def, diagRankOp_def, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hemb : embRev k.1 = emb (Fin.rev k).1 := by
      change (if k.1 < n then emb (n - 1 - k.1) else emb k.1) = emb (Fin.rev k).1
      rw [ite_eq_left_iff.mpr fun hk ↦ absurd k.isLt hk, Fin.val_rev]
      congr 1
      omega
    change ((a (Fin.rev k) : ℝ) : 𝕜) • rankOne 𝕜 (b (emb (Fin.rev k).1)) (b (emb (Fin.rev k).1)) =
      ((a (Fin.rev k) : ℝ) : 𝕜) • rankOne 𝕜 (b (embRev k.1)) (b (embRev k.1))
    rw [hemb]
  have hanti : Antitone fun k : Fin n ↦ a (Fin.rev k) := fun k₁ k₂ hk ↦
    ha (Fin.rev_le_rev.mpr hk)
  rw [hrev_eq, singularValue_diagRankOp_of_antitone b embRev hanti m]
  split_ifs with hm
  · congr 1
    ext
    simp only [Fin.val_rev]
    omega
  · rfl

/-- Lower bound for the `(n - 1)`-th singular value of a rank-`n` diagonal operator whose
coefficients all have magnitude at least `c`. -/
theorem le_singularValue_diagRankOp_last {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (emb : ℕ ↪ ι) {n : ℕ} (hn : 0 < n) (d : Fin n → 𝕜) {c : ℝ}
    (hc : ∀ k : Fin n, c ≤ ‖d k‖) :
    c ≤ (diagRankOp (fun k ↦ b (emb k)) n d).singularValue (n - 1) := by
  have hpair := pairwise_inner_diagRankOp_hilbertBasis b emb n d
  have horth : Orthonormal 𝕜 (fun k ↦ b (emb k)) := b.orthonormal.comp emb emb.injective
  let f : Fin n ↪ ι := ⟨fun k ↦ emb k.1, emb.injective.comp Fin.val_injective⟩
  refine b.le_singularValue_of_pairwise_inner_eq_zero hpair
    (s := (Finset.univ : Finset (Fin n)).map f) ?_ fun i hi ↦ ?_
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt hn zero_lt_one
  · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
    dsimp only [f]
    simpa [diagRankOp_apply_of_orthonormal horth, norm_smul, b.orthonormal.1 (emb k)] using hc k

end DiagRankOp

/-! ### Canonical rank-`n` diagonal sequences and weighted AM-GM lower bound -/

section CanonicalSequences

/-- Canonical aligned rank-`n` diagonal sequence `k ↦ (k + 1) ^ (-(1 / p))` in `ℝ≥0`. -/
def invRpowNNSeq (p : ℝ) (n : ℕ) (k : Fin n) : ℝ≥0 :=
  ⟨((k.1 + 1 : ℕ) : ℝ) ^ (-(1 / p)), Real.rpow_nonneg (Nat.cast_nonneg _) _⟩

/-- Definitional unfolding of `invRpowNNSeq`. -/
theorem invRpowNNSeq_def (p : ℝ) (n : ℕ) (k : Fin n) :
    invRpowNNSeq p n k =
      ⟨((k.1 + 1 : ℕ) : ℝ) ^ (-(1 / p)), Real.rpow_nonneg (Nat.cast_nonneg _) _⟩ := by
  rw [invRpowNNSeq]

/-- Real coercion of `invRpowNNSeq`. -/
@[simp]
theorem coe_invRpowNNSeq (p : ℝ) (n : ℕ) (k : Fin n) :
    ((invRpowNNSeq p n k : ℝ≥0) : ℝ) = ((k.1 + 1 : ℕ) : ℝ) ^ (-(1 / p)) := by
  rw [invRpowNNSeq_def]
  rfl

/-- Canonical reversed rank-`n` diagonal sequence `k ↦ (n - k) ^ (-(1 / q))` in `ℝ≥0`. -/
def revInvRpowNNSeq (q : ℝ) (n : ℕ) (k : Fin n) : ℝ≥0 :=
  ⟨((n - k.1 : ℕ) : ℝ) ^ (-(1 / q)), Real.rpow_nonneg (Nat.cast_nonneg _) _⟩

/-- Definitional unfolding of `revInvRpowNNSeq`. -/
theorem revInvRpowNNSeq_def (q : ℝ) (n : ℕ) (k : Fin n) :
    revInvRpowNNSeq q n k =
      ⟨((n - k.1 : ℕ) : ℝ) ^ (-(1 / q)), Real.rpow_nonneg (Nat.cast_nonneg _) _⟩ := by
  rw [revInvRpowNNSeq]

/-- Real coercion of `revInvRpowNNSeq`. -/
@[simp]
theorem coe_revInvRpowNNSeq (q : ℝ) (n : ℕ) (k : Fin n) :
    ((revInvRpowNNSeq q n k : ℝ≥0) : ℝ) = ((n - k.1 : ℕ) : ℝ) ^ (-(1 / q)) := by
  rw [revInvRpowNNSeq_def]
  rfl

/-- For `0 ≤ p`, `invRpowNNSeq p n` is antitone on `Fin n`. -/
theorem antitone_invRpowNNSeq {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    Antitone (invRpowNNSeq p n) := by
  intro k₁ k₂ hle
  rw [← NNReal.coe_le_coe, coe_invRpowNNSeq, coe_invRpowNNSeq,
    Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
  have hk₁ : (0 : ℝ) < ((k₁.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k₁.1)
  exact inv_anti₀ (Real.rpow_pos_of_pos hk₁ _)
    (Real.rpow_le_rpow hk₁.le (by exact_mod_cast Nat.add_le_add_right hle 1)
      (one_div_nonneg.mpr hp))

/-- For `0 ≤ q`, `revInvRpowNNSeq q n` is monotone on `Fin n`. -/
theorem monotone_revInvRpowNNSeq {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    Monotone (revInvRpowNNSeq q n) := by
  intro k₁ k₂ hle
  rw [← NNReal.coe_le_coe, coe_revInvRpowNNSeq, coe_revInvRpowNNSeq,
    Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
  have hk₂ : (0 : ℝ) < ((n - k₂.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt k₂.2)
  exact inv_anti₀ (Real.rpow_pos_of_pos hk₂ _)
    (Real.rpow_le_rpow hk₂.le (by exact_mod_cast Nat.sub_le_sub_left hle n)
      (one_div_nonneg.mpr hq))

private theorem rpow_mul_invRpowNNSeq_eq_one {p : ℝ} {n m : ℕ} (hm : m < n) :
    ((m + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (invRpowNNSeq p n ⟨m, hm⟩ : ℝ≥0∞) = 1 := by
  have hm_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m)),
    ← ENNReal.ofReal_coe_nnreal, coe_invRpowNNSeq,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hm_nonneg _),
    ← Real.rpow_add (Nat.cast_pos.mpr (Nat.succ_pos m)), add_neg_cancel, Real.rpow_zero,
    ENNReal.ofReal_one]

section WeakSchattenCanonical

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Exact extended weak Schatten quasi-norm of the canonical aligned rank-`n` diagonal operator. -/
theorem weakSchattenENorm_diagRankOp_invRpowNNSeq (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    (diagRankOp (fun k ↦ b (emb k)) n
      (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜))).weakSchattenENorm p = 1 := by
  rw [weakSchattenENorm_of_pos hp]
  refine le_antisymm (iSup_le fun m ↦ ?_) ?_
  · rw [singularValue_diagRankOp_of_antitone b emb (antitone_invRpowNNSeq hp.le n) m]
    split_ifs with hm
    · exact (rpow_mul_invRpowNNSeq_eq_one hm).le
    · simp
  · refine le_iSup_of_le 0 ?_
    rw [singularValue_diagRankOp_of_antitone b emb (antitone_invRpowNNSeq hp.le n) 0]
    simp only [hn, ↓reduceDIte, rpow_mul_invRpowNNSeq_eq_one hn, le_refl]

/-- Exact weak Schatten quasi-norm of the canonical aligned rank-`n` diagonal operator. -/
theorem weakSchattenNorm_diagRankOp_invRpowNNSeq (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    (diagRankOp (fun k ↦ b (emb k)) n
      (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜))).weakSchattenNorm p = 1 := by
  rw [weakSchattenNorm_def, weakSchattenENorm_diagRankOp_invRpowNNSeq b emb hp hn,
    ENNReal.toReal_one]

/-- Exact extended weak Schatten quasi-norm of the canonical reversed rank-`n` diagonal
operator. -/
theorem weakSchattenENorm_diagRankOp_revInvRpowNNSeq (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    (diagRankOp (fun k ↦ b (emb k)) n
      (fun k ↦ ((revInvRpowNNSeq q n k : ℝ) : 𝕜))).weakSchattenENorm q = 1 := by
  have hsv (m : ℕ) :
      (diagRankOp (fun k ↦ b (emb k)) n
        (fun k ↦ ((revInvRpowNNSeq q n k : ℝ) : 𝕜))).singularValue m =
          if h : m < n then invRpowNNSeq q n ⟨m, h⟩ else 0 := by
    rw [singularValue_diagRankOp_of_monotone b emb (monotone_revInvRpowNNSeq hq.le n) m]
    split_ifs with hm
    · apply NNReal.coe_injective
      rw [coe_revInvRpowNNSeq, coe_invRpowNNSeq]
      have hidx : n - (n - 1 - m) = m + 1 := by omega
      rw [hidx]
    · rfl
  rw [weakSchattenENorm_of_pos hq]
  refine le_antisymm (iSup_le fun m ↦ ?_) ?_
  · rw [hsv m]
    split_ifs with hm
    · exact (rpow_mul_invRpowNNSeq_eq_one hm).le
    · simp
  · refine le_iSup_of_le 0 ?_
    rw [hsv 0]
    simp only [hn, ↓reduceDIte, rpow_mul_invRpowNNSeq_eq_one hn, le_refl]

/-- Exact weak Schatten quasi-norm of the canonical reversed rank-`n` diagonal operator. -/
theorem weakSchattenNorm_diagRankOp_revInvRpowNNSeq (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    (diagRankOp (fun k ↦ b (emb k)) n
      (fun k ↦ ((revInvRpowNNSeq q n k : ℝ) : 𝕜))).weakSchattenNorm q = 1 := by
  rw [weakSchattenNorm_def, weakSchattenENorm_diagRankOp_revInvRpowNNSeq b emb hq hn,
    ENNReal.toReal_one]

end WeakSchattenCanonical

/-- Weighted AM-GM lower bound for the pointwise product of the aligned and reversed rank-`n`
diagonal sequences. -/
theorem invRpow_mul_revInvRpow_ge {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hinv : 1 / r = 1 / p + 1 / q) (n : ℕ) (k : Fin n) :
    (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / r)) ≤
      (invRpowNNSeq p n k : ℝ) * (revInvRpowNNSeq q n k : ℝ) := by
  let α : ℝ := r / p
  let β : ℝ := r / q
  have hα : 0 < α := div_pos hr hp
  have hβ : 0 < β := div_pos hr hq
  have hαβ : α + β = 1 := calc
    α + β = r * (1 / p + 1 / q) := by dsimp [α, β]; ring
    _ = r * (1 / r) := by rw [hinv]
    _ = 1 := mul_one_div_cancel hr.ne'
  let a : ℝ := ((k.1 + 1 : ℕ) : ℝ)
  let b_ : ℝ := ((n - k.1 : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.succ_pos k.1)
  have hb : 0 < b_ := Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.2)
  have hab : a + b_ = ((n + 1 : ℕ) : ℝ) := by
    dsimp only [a, b_]
    exact_mod_cast (by omega : k.1 + 1 + (n - k.1) = n + 1)
  have hamgm : (a / α) ^ α * (b_ / β) ^ β ≤ ((n + 1 : ℕ) : ℝ) := by
    calc (a / α) ^ α * (b_ / β) ^ β
        ≤ α * (a / α) + β * (b_ / β) :=
          Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le
            (div_pos ha hα).le (div_pos hb hβ).le hαβ
      _ = a + b_ := by rw [mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hβ.ne']
      _ = ((n + 1 : ℕ) : ℝ) := hab
  have hrpow :
      ((a / α) ^ α * (b_ / β) ^ β) ^ (1 / r) ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / r) :=
    Real.rpow_le_rpow (by positivity) hamgm (one_div_nonneg.mpr hr.le)
  have hlhs :
      ((a / α) ^ α * (b_ / β) ^ β) ^ (1 / r) =
        (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) * (a ^ (1 / p) * b_ ^ (1 / q)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have h1 : α * (1 / r) = 1 / p := by dsimp [α]; field_simp
    have h2 : β * (1 / r) = 1 / q := by dsimp [β]; field_simp
    rw [h1, h2, Real.div_rpow ha.le hα.le, Real.div_rpow hb.le hβ.le,
      Real.div_rpow hr.le hp.le, Real.div_rpow hr.le hq.le]
    have hrr : r ^ (1 / p) * r ^ (1 / q) = r ^ (1 / r) := by
      rw [← Real.rpow_add hr, ← hinv]
    have hpr_ne : p ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hqr_ne : q ^ (1 / q) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    have hr1_ne : r ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hr2_ne : r ^ (1 / q) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    calc (a ^ (1 / p) / (r ^ (1 / p) / p ^ (1 / p))) *
          (b_ ^ (1 / q) / (r ^ (1 / q) / q ^ (1 / q)))
        = (p ^ (1 / p) * q ^ (1 / q) / (r ^ (1 / p) * r ^ (1 / q))) *
            (a ^ (1 / p) * b_ ^ (1 / q)) := by
          field_simp
      _ = (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) * (a ^ (1 / p) * b_ ^ (1 / q)) := by
          rw [hrr]
  rw [hlhs] at hrpow
  have hpos_ab : 0 < a ^ (1 / p) * b_ ^ (1 / q) :=
    mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have hpos_nr : 0 < ((n + 1 : ℕ) : ℝ) ^ (1 / r) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _
  have hdiv :
      (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) * (((n + 1 : ℕ) : ℝ) ^ (1 / r))⁻¹ ≤
        (a ^ (1 / p))⁻¹ * (b_ ^ (1 / q))⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hrpow
      (inv_nonneg.mpr (mul_pos hpos_ab hpos_nr).le)
    have hC :
        (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) * (a ^ (1 / p) * b_ ^ (1 / q)) *
            (a ^ (1 / p) * b_ ^ (1 / q) * ((n + 1 : ℕ) : ℝ) ^ (1 / r))⁻¹ =
          (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) * (((n + 1 : ℕ) : ℝ) ^ (1 / r))⁻¹ := by
      have hab_ne : a ^ (1 / p) * b_ ^ (1 / q) ≠ 0 := hpos_ab.ne'
      have hnr_ne : ((n + 1 : ℕ) : ℝ) ^ (1 / r) ≠ 0 := hpos_nr.ne'
      field_simp
    have hR :
        ((n + 1 : ℕ) : ℝ) ^ (1 / r) *
            (a ^ (1 / p) * b_ ^ (1 / q) * ((n + 1 : ℕ) : ℝ) ^ (1 / r))⁻¹ =
          (a ^ (1 / p))⁻¹ * (b_ ^ (1 / q))⁻¹ := by
      have ha_ne : a ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
      have hb_ne : b_ ^ (1 / q) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
      have hnr_ne : ((n + 1 : ℕ) : ℝ) ^ (1 / r) ≠ 0 := hpos_nr.ne'
      field_simp
    rwa [hC, hR] at hmul
  simpa only [coe_invRpowNNSeq, coe_revInvRpowNNSeq, Real.rpow_neg ha.le, Real.rpow_neg hb.le,
    Real.rpow_neg (Nat.cast_nonneg _)] using hdiv

section ProductNormBounds

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Weighted AM-GM lower bound for the weak Schatten `r`-norm of the reversed rank-`n`
diagonal product:
`((n : ℝ) / (n + 1))^(1/r) * (p^(1/p) * q^(1/q) / r^(1/r)) ≤ ‖T ∘L S‖_{r,∞}`. -/
theorem weakSchattenNorm_diagRankOp_inv_comp_rev_ge (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q)
    {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 / r) * (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) ≤
      (diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜)) ∘L
        diagRankOp (fun k ↦ b (emb k)) n
          (fun k ↦ ((revInvRpowNNSeq q n k : ℝ) : 𝕜))).weakSchattenNorm r := by
  have horth : Orthonormal 𝕜 (fun k ↦ b (emb k)) := b.orthonormal.comp emb emb.injective
  let d : Fin n → 𝕜 := fun k ↦
    ((invRpowNNSeq p n k : ℝ) : 𝕜) * ((revInvRpowNNSeq q n k : ℝ) : 𝕜)
  have hcomp :
      diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜)) ∘L
        diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((revInvRpowNNSeq q n k : ℝ) : 𝕜)) =
        diagRankOp (fun k ↦ b (emb k)) n d :=
    diagRankOp_comp horth n _ _
  rw [hcomp]
  let c : ℝ :=
    (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / r))
  have hc (k : Fin n) : c ≤ ‖d k‖ := by
    have hnorm : ‖d k‖ = (invRpowNNSeq p n k : ℝ) * (revInvRpowNNSeq q n k : ℝ) := by
      dsimp only [d]
      rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg (invRpowNNSeq p n k).coe_nonneg,
        abs_of_nonneg (revInvRpowNNSeq q n k).coe_nonneg]
    rw [hnorm]
    exact invRpow_mul_revInvRpow_ge hp hq hr hinv n k
  have hsv := le_singularValue_diagRankOp_last b emb hn d hc
  have hmem : (diagRankOp (fun k ↦ b (emb k)) n d).MemWeakSchatten r :=
    memWeakSchatten_diagRankOp _ n d hr
  have hws := ENNReal.toReal_mono hmem.weakSchattenENorm_ne_top
    ((diagRankOp (fun k ↦ b (emb k)) n d).mul_singularValue_le_weakSchattenENorm hr (n - 1))
  have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast, hidx,
    ENNReal.coe_toReal, ← weakSchattenNorm_def] at hws
  have hmul : (n : ℝ) ^ (1 / r) * c ≤
      (n : ℝ) ^ (1 / r) * ((diagRankOp (fun k ↦ b (emb k)) n d).singularValue (n - 1) : ℝ) :=
    mul_le_mul_of_nonneg_left hsv (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hlhs :
      (n : ℝ) ^ (1 / r) * c =
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 / r) * (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) := by
    dsimp only [c]
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    ring
  exact hlhs ▸ hmul.trans hws

/-- Exact extended weak Schatten quasi-norm of the aligned rank-`n` diagonal product. -/
theorem weakSchattenENorm_diagRankOp_inv_comp_aligned (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {p q r : ℝ} (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q) {n : ℕ} (hn : 0 < n) :
    (diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜)) ∘L
      diagRankOp (fun k ↦ b (emb k)) n
        (fun k ↦ ((invRpowNNSeq q n k : ℝ) : 𝕜))).weakSchattenENorm r = 1 := by
  have horth : Orthonormal 𝕜 (fun k ↦ b (emb k)) := b.orthonormal.comp emb emb.injective
  have hcomp :
      diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜)) ∘L
        diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((invRpowNNSeq q n k : ℝ) : 𝕜)) =
        diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((invRpowNNSeq r n k : ℝ) : 𝕜)) := by
    rw [diagRankOp_comp horth]
    congr 1
    ext k
    rw [← RCLike.ofReal_mul, coe_invRpowNNSeq, coe_invRpowNNSeq, coe_invRpowNNSeq,
      ← Real.rpow_add (Nat.cast_pos.mpr (Nat.succ_pos k.1)), ← neg_add, ← hinv]
  rw [hcomp, weakSchattenENorm_diagRankOp_invRpowNNSeq b emb hr hn]

/-- Exact weak Schatten quasi-norm of the aligned rank-`n` diagonal product. -/
theorem weakSchattenNorm_diagRankOp_inv_comp_aligned (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {p q r : ℝ} (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q) {n : ℕ} (hn : 0 < n) :
    (diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜)) ∘L
      diagRankOp (fun k ↦ b (emb k)) n
        (fun k ↦ ((invRpowNNSeq q n k : ℝ) : 𝕜))).weakSchattenNorm r = 1 := by
  rw [weakSchattenNorm_def,
    weakSchattenENorm_diagRankOp_inv_comp_aligned b emb hr hinv hn, ENNReal.toReal_one]

end ProductNormBounds

end CanonicalSequences

end ContinuousLinearMap

/-! ### Concrete `ℓ²(ℕ, ℂ)` specializations via `lp.diagonalCLM` -/

namespace lp

/-- Finite-support aligned `ℓ^∞(ℕ, ℂ)` sequence with entries `(k + 1) ^ (-(1 / p))` for
`k < n` and `0` for `n ≤ k`. -/
def finInvRpowSeq (p : ℝ) (n : ℕ) : ℓ^∞(ℕ, ℂ) :=
  ∑ k : Fin n, _root_.lp.single ∞ (k : ℕ) ((ContinuousLinearMap.invRpowNNSeq p n k : ℝ) : ℂ)

/-- Definitional unfolding of `lp.finInvRpowSeq`. -/
theorem finInvRpowSeq_def (p : ℝ) (n : ℕ) :
    finInvRpowSeq p n =
      ∑ k : Fin n,
        _root_.lp.single ∞ (k : ℕ) ((ContinuousLinearMap.invRpowNNSeq p n k : ℝ) : ℂ) := by
  rw [finInvRpowSeq]

/-- Pointwise evaluation of `lp.finInvRpowSeq`. -/
@[simp]
theorem finInvRpowSeq_apply (p : ℝ) (n m : ℕ) :
    finInvRpowSeq p n m =
      if h : m < n then ((ContinuousLinearMap.invRpowNNSeq p n ⟨m, h⟩ : ℝ) : ℂ) else 0 := by
  rw [finInvRpowSeq_def, _root_.lp.coeFn_sum, Finset.sum_apply]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hkm
      have hk : (k : ℕ) ≠ m := fun h ↦ hkm (Fin.ext h)
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨m, hm⟩ : Fin n)) hmem
  · exact Finset.sum_eq_zero fun k _ ↦ by
      have hk : (k : ℕ) ≠ m := fun h ↦ hm (h ▸ k.isLt)
      simp [hk]

/-- Finite-support reversed `ℓ^∞(ℕ, ℂ)` sequence with entries `(n - k) ^ (-(1 / q))` for
`k < n` and `0` for `n ≤ k`. -/
def finRevInvRpowSeq (q : ℝ) (n : ℕ) : ℓ^∞(ℕ, ℂ) :=
  ∑ k : Fin n, _root_.lp.single ∞ (k : ℕ) ((ContinuousLinearMap.revInvRpowNNSeq q n k : ℝ) : ℂ)

/-- Definitional unfolding of `lp.finRevInvRpowSeq`. -/
theorem finRevInvRpowSeq_def (q : ℝ) (n : ℕ) :
    finRevInvRpowSeq q n =
      ∑ k : Fin n,
        _root_.lp.single ∞ (k : ℕ) ((ContinuousLinearMap.revInvRpowNNSeq q n k : ℝ) : ℂ) := by
  rw [finRevInvRpowSeq]

/-- Pointwise evaluation of `lp.finRevInvRpowSeq`. -/
@[simp]
theorem finRevInvRpowSeq_apply (q : ℝ) (n m : ℕ) :
    finRevInvRpowSeq q n m =
      if h : m < n then ((ContinuousLinearMap.revInvRpowNNSeq q n ⟨m, h⟩ : ℝ) : ℂ) else 0 := by
  rw [finRevInvRpowSeq_def, _root_.lp.coeFn_sum, Finset.sum_apply]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hkm
      have hk : (k : ℕ) ≠ m := fun h ↦ hkm (Fin.ext h)
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨m, hm⟩ : Fin n)) hmem
  · exact Finset.sum_eq_zero fun k _ ↦ by
      have hk : (k : ℕ) ≠ m := fun h ↦ hm (h ▸ k.isLt)
      simp [hk]

private theorem diagonalCLM_sum_single_eq_diagRankOp (n : ℕ) (d : Fin n → ℂ) :
    _root_.lp.diagonalCLM (p := 2) (∑ k : Fin n, _root_.lp.single ∞ (k : ℕ) (d k)) =
      ContinuousLinearMap.diagRankOp (fun k ↦ _root_.lp.single 2 k (1 : ℂ)) n d := by
  ext x m
  simp only [_root_.lp.diagonalCLM_apply, _root_.lp.coeFn_sum, Finset.sum_apply,
    _root_.lp.coeFn_single, Pi.single_apply, ContinuousLinearMap.diagRankOp_apply,
    _root_.lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, _root_.lp.inner_single_left,
    RCLike.inner_apply, map_one, mul_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · subst h
    ring
  · ring

/-- Bridge between the `ℓ²(ℕ, ℂ)` diagonal multiplier `_root_.lp.diagonalCLM` on
`lp.finInvRpowSeq` and `ContinuousLinearMap.diagRankOp` along the standard coordinate vectors. -/
theorem diagonalCLM_finInvRpowSeq_eq_diagRankOp (p : ℝ) (n : ℕ) :
    _root_.lp.diagonalCLM (p := 2) (finInvRpowSeq p n) =
      ContinuousLinearMap.diagRankOp (fun k ↦ _root_.lp.single 2 k (1 : ℂ)) n
        (fun k ↦ ((ContinuousLinearMap.invRpowNNSeq p n k : ℝ) : ℂ)) := by
  rw [finInvRpowSeq_def, diagonalCLM_sum_single_eq_diagRankOp]

/-- Bridge between the `ℓ²(ℕ, ℂ)` diagonal multiplier `_root_.lp.diagonalCLM` on
`lp.finRevInvRpowSeq` and `ContinuousLinearMap.diagRankOp` along the standard coordinate vectors. -/
theorem diagonalCLM_finRevInvRpowSeq_eq_diagRankOp (q : ℝ) (n : ℕ) :
    _root_.lp.diagonalCLM (p := 2) (finRevInvRpowSeq q n) =
      ContinuousLinearMap.diagRankOp (fun k ↦ _root_.lp.single 2 k (1 : ℂ)) n
        (fun k ↦ ((ContinuousLinearMap.revInvRpowNNSeq q n k : ℝ) : ℂ)) := by
  rw [finRevInvRpowSeq_def, diagonalCLM_sum_single_eq_diagRankOp]

private theorem default_hilbertBasis_l2_apply (k : ℕ) :
    (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) k = _root_.lp.single 2 k (1 : ℂ) :=
  ((default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)).repr_symm_single k).symm

/-- Exact extended weak Schatten `p`-norm of `_root_.lp.diagonalCLM (p := 2) (lp.finInvRpowSeq p n)`
for `0 < p` and `0 < n`. -/
theorem weakSchattenENorm_diagonalCLM_finInvRpowSeq {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    (_root_.lp.diagonalCLM (p := 2) (finInvRpowSeq p n)).weakSchattenENorm p = 1 := by
  rw [diagonalCLM_finInvRpowSeq_eq_diagRankOp]
  simp_rw [← default_hilbertBasis_l2_apply]
  exact ContinuousLinearMap.weakSchattenENorm_diagRankOp_invRpowNNSeq
    (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) (Function.Embedding.refl ℕ) hp hn

/-- Exact weak Schatten `p`-norm of `_root_.lp.diagonalCLM (p := 2) (lp.finInvRpowSeq p n)` for
`0 < p` and `0 < n`. -/
theorem weakSchattenNorm_diagonalCLM_finInvRpowSeq {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    (_root_.lp.diagonalCLM (p := 2) (finInvRpowSeq p n)).weakSchattenNorm p = 1 := by
  rw [_root_.ContinuousLinearMap.weakSchattenNorm_def,
    weakSchattenENorm_diagonalCLM_finInvRpowSeq hp hn, ENNReal.toReal_one]

/-- `_root_.lp.diagonalCLM (p := 2) (lp.finInvRpowSeq p n)` belongs to $\mathcal{S}_{p,\infty}$ for
`0 < p`. -/
theorem memWeakSchatten_diagonalCLM_finInvRpowSeq {p : ℝ} (hp : 0 < p) (n : ℕ) :
    (_root_.lp.diagonalCLM (p := 2) (finInvRpowSeq p n)).MemWeakSchatten p := by
  rw [diagonalCLM_finInvRpowSeq_eq_diagRankOp]
  exact ContinuousLinearMap.memWeakSchatten_diagRankOp _ n _ hp

/-- Exact extended weak Schatten `q`-norm of
`_root_.lp.diagonalCLM (p := 2) (lp.finRevInvRpowSeq q n)` for `0 < q` and `0 < n`. -/
theorem weakSchattenENorm_diagonalCLM_finRevInvRpowSeq {q : ℝ} (hq : 0 < q) {n : ℕ}
    (hn : 0 < n) :
    (_root_.lp.diagonalCLM (p := 2) (finRevInvRpowSeq q n)).weakSchattenENorm q = 1 := by
  rw [diagonalCLM_finRevInvRpowSeq_eq_diagRankOp]
  simp_rw [← default_hilbertBasis_l2_apply]
  exact ContinuousLinearMap.weakSchattenENorm_diagRankOp_revInvRpowNNSeq
    (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) (Function.Embedding.refl ℕ) hq hn

/-- Exact weak Schatten `q`-norm of `_root_.lp.diagonalCLM (p := 2) (lp.finRevInvRpowSeq q n)` for
`0 < q` and `0 < n`. -/
theorem weakSchattenNorm_diagonalCLM_finRevInvRpowSeq {q : ℝ} (hq : 0 < q) {n : ℕ}
    (hn : 0 < n) :
    (_root_.lp.diagonalCLM (p := 2) (finRevInvRpowSeq q n)).weakSchattenNorm q = 1 := by
  rw [_root_.ContinuousLinearMap.weakSchattenNorm_def,
    weakSchattenENorm_diagonalCLM_finRevInvRpowSeq hq hn, ENNReal.toReal_one]

/-- `_root_.lp.diagonalCLM (p := 2) (lp.finRevInvRpowSeq q n)` belongs to $\mathcal{S}_{q,\infty}$
for `0 < q`. -/
theorem memWeakSchatten_diagonalCLM_finRevInvRpowSeq {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (_root_.lp.diagonalCLM (p := 2) (finRevInvRpowSeq q n)).MemWeakSchatten q := by
  rw [diagonalCLM_finRevInvRpowSeq_eq_diagRankOp]
  exact ContinuousLinearMap.memWeakSchatten_diagRankOp _ n _ hq

/-- Weighted AM-GM lower bound specialized to the `ℓ²(ℕ, ℂ)` diagonal operators
`_root_.lp.diagonalCLM (p := 2) (lp.finInvRpowSeq p n)` and
`_root_.lp.diagonalCLM (p := 2) (lp.finRevInvRpowSeq q n)`. -/
theorem weakSchattenNorm_diagonalCLM_finInvRpowSeq_comp_finRevInvRpowSeq_ge
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q)
    {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 / r) * (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) ≤
      (_root_.lp.diagonalCLM (p := 2) (finInvRpowSeq p n) ∘L
        _root_.lp.diagonalCLM (p := 2) (finRevInvRpowSeq q n)).weakSchattenNorm r := by
  rw [diagonalCLM_finInvRpowSeq_eq_diagRankOp, diagonalCLM_finRevInvRpowSeq_eq_diagRankOp]
  simp_rw [← default_hilbertBasis_l2_apply]
  exact ContinuousLinearMap.weakSchattenNorm_diagRankOp_inv_comp_rev_ge
    (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) (Function.Embedding.refl ℕ) hp hq hr hinv hn

private def infInvRpowNNSeq (p : ℝ) (k : ℕ) : ℝ≥0 :=
  ((k + 1 : ℕ) : ℝ≥0) ^ (-(1 / p))

private theorem antitone_infInvRpowNNSeq {p : ℝ} (hp : 0 ≤ p) :
    Antitone (infInvRpowNNSeq p) := by
  intro m k hmk
  dsimp only [infInvRpowNNSeq]
  rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_natCast,
    NNReal.coe_natCast, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  exact inv_anti₀ (Real.rpow_pos_of_pos hm _)
    (Real.rpow_le_rpow hm.le (by exact_mod_cast Nat.add_le_add_right hmk 1)
      (one_div_nonneg.mpr hp))

/-- Infinite sequence `k ↦ (k + 1) ^ (-(1 / p))` in `ℓ^∞(ℕ, ℂ)` for `0 < p`. -/
def infInvRpowSeq (p : ℝ) (hp : 0 < p) : ℓ^∞(ℕ, ℂ) :=
  _root_.lp.ofAntitone ℂ (antitone_infInvRpowNNSeq hp.le)

/-- Pointwise evaluation of `lp.infInvRpowSeq`. -/
@[simp]
theorem infInvRpowSeq_apply (p : ℝ) (hp : 0 < p) (k : ℕ) :
    infInvRpowSeq p hp k = ((((k + 1 : ℕ) : ℝ) ^ (-(1 / p)) : ℝ) : ℂ) := by
  rw [infInvRpowSeq, _root_.lp.ofAntitone_apply (𝕜 := ℂ)]
  simp [infInvRpowNNSeq]

/-- Exact singular values of `_root_.lp.diagonalCLM (p := 2) (lp.infInvRpowSeq p hp)`. -/
@[simp]
theorem singularValue_diagonalCLM_infInvRpowSeq (p : ℝ) (hp : 0 < p) (k : ℕ) :
    (_root_.lp.diagonalCLM (p := 2) (infInvRpowSeq p hp)).singularValue k =
      ((k + 1 : ℕ) : ℝ≥0) ^ (-(1 / p)) := by
  rw [infInvRpowSeq]
  exact _root_.lp.singularValue_diagonalCLM_ofAntitone (p := 2) (𝕜 := ℂ)
    (antitone_infInvRpowNNSeq hp.le) k

/-- Exact extended weak Schatten `p`-norm of
`_root_.lp.diagonalCLM (p := 2) (lp.infInvRpowSeq p hp)`. -/
theorem weakSchattenENorm_diagonalCLM_infInvRpowSeq (p : ℝ) (hp : 0 < p) :
    (_root_.lp.diagonalCLM (p := 2) (infInvRpowSeq p hp)).weakSchattenENorm p = 1 := by
  rw [_root_.ContinuousLinearMap.weakSchattenENorm_of_pos hp]
  have hterm (k : ℕ) :
      ((k + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) *
        ((_root_.lp.diagonalCLM (p := 2) (infInvRpowSeq p hp)).singularValue k : ℝ≥0∞) = 1 := by
    rw [singularValue_diagonalCLM_infInvRpowSeq,
      ENNReal.coe_rpow_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), ENNReal.coe_natCast,
      ← ENNReal.rpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) (ENNReal.natCast_ne_top _),
      add_neg_cancel, ENNReal.rpow_zero]
  simp_rw [hterm, ciSup_const]

/-- Exact weak Schatten `p`-norm of `_root_.lp.diagonalCLM (p := 2) (lp.infInvRpowSeq p hp)`. -/
theorem weakSchattenNorm_diagonalCLM_infInvRpowSeq (p : ℝ) (hp : 0 < p) :
    (_root_.lp.diagonalCLM (p := 2) (infInvRpowSeq p hp)).weakSchattenNorm p = 1 := by
  rw [_root_.ContinuousLinearMap.weakSchattenNorm_def,
    weakSchattenENorm_diagonalCLM_infInvRpowSeq p hp, ENNReal.toReal_one]

/-- `_root_.lp.diagonalCLM (p := 2) (lp.infInvRpowSeq p hp)` belongs to $\mathcal{S}_{p,\infty}$. -/
theorem memWeakSchatten_diagonalCLM_infInvRpowSeq (p : ℝ) (hp : 0 < p) :
    (_root_.lp.diagonalCLM (p := 2) (infInvRpowSeq p hp)).MemWeakSchatten p := by
  rw [_root_.ContinuousLinearMap.memWeakSchatten_iff_weakSchattenENorm_ne_top,
    weakSchattenENorm_diagonalCLM_infInvRpowSeq p hp]
  exact ENNReal.one_ne_top

end lp

end Papers.arxiv_2403_17990
