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

public import Papers.arxiv_2403_17990.DiagonalModel
public import Papers.arxiv_2403_17990.RenormalizedHolder

import Mathlib.Analysis.PSeries

/-!
# Sharpness, Optimality, Refutation of Simon's Conjecture, and Errata (`arXiv:2403.17990`)

Formalization of the optimality and sharpness results from Yi C. Huang and Sijie Luo,
*On noncommutative Hölder inequality of Sukochev and Zanin for weak Schatten class*
(`HuaY-LuoSJ-HolderSchatten.ltx`, lines 355–396):

1. **Reversed diagonal product in the renormalized norm**: asymptotic lower bound
   `(n / (n + 1)) ^ (1 / r) * (‖T‖'_{p,∞} * ‖S‖'_{q,∞}) ≤ ‖T ∘L S‖'_{r,∞}` and its limit
   `(n / (n + 1)) ^ (1 / r) → 1`.
2. **Optimality of constant `1` in the renormalized Hölder inequality**: on any
   infinite-dimensional `RCLike` Hilbert space `H`, no constant `C < 1` holds uniformly.
3. **Full renormalized Hölder theorem and Sukochev–Zanin theorem**: bundled statements with
   ideal closure, norm inequality, and constant optimality, plus concrete instantiation on
   `ℓ²(ℕ, ℂ)`.
4. **Refutation of B. Simon's conjecture**: disproof of `SimonWeakSchattenHolderProp` on any
   infinite-dimensional complex Hilbert space and disproof of `SimonWeakSchattenHolderConjecture`.
5. **Infinite-rank intended-domain witness on `ℓ²(ℕ, ℂ)`**: non-finite-rank, non-Schatten-$p$
   compact diagonal operators witnessing non-vacuity of the main theorems.
6. **Section 2 sharpness-proof counterexamples**: proof that the aligned rank-`n` diagonal
   choices `{k^{-1/p}}_{1 ≤ k ≤ n}` and `{k^{-1/q}}_{1 ≤ k ≤ n}` strictly fail to saturate
   the inequality for every finite `n ≥ 1`, and in fact no operators with those singular
   values can saturate it.

## Main declarations

- `ContinuousLinearMap.renormWeakSchattenNorm_diagRankOp_inv_comp_rev_ge`
- `ContinuousLinearMap.exists_comp_renormWeakSchattenNorm_gt_of_lt_one`
- `ContinuousLinearMap.renormWeakSchattenNorm_comp_constant_optimal`
- `ContinuousLinearMap.theorem_FZ`
- `ContinuousLinearMap.not_finiteDimensional_lp_nat_complex`
- `ContinuousLinearMap.theorem_FZ_lp`
- `ContinuousLinearMap.exists_comp_weakSchattenNorm_gt_of_lt_sukochevZaninConst`
- `ContinuousLinearMap.sukochevZanin_constant_optimal`
- `ContinuousLinearMap.sukochevZanin_holder`
- `ContinuousLinearMap.not_simonWeakSchattenHolderProp`
- `ContinuousLinearMap.not_simonWeakSchattenHolderConjecture`
- `ContinuousLinearMap.not_summable_rpow_neg_one`
- `ContinuousLinearMap.theorem_FZ_infiniteRank_witness_lp`
- `ContinuousLinearMap.aligned_diag_renormWeakSchattenNorm_eq_lt`
- `ContinuousLinearMap.aligned_diag_lp_strict_suboptimal`
- `ContinuousLinearMap.finiteRank_diag_strict_ineq_of_singularValues`

## Source correspondence

`HuaY-LuoSJ-HolderSchatten.ltx` (lines 355–396):
- Lines 355–358 (Conjecture 1.2 of B. Simon): `not_simonWeakSchattenHolderProp`,
  `not_simonWeakSchattenHolderConjecture`.
- Lines 361–365 (Theorem 1.3, Sukochev–Zanin):
  `exists_comp_weakSchattenNorm_gt_of_lt_sukochevZaninConst`, `sukochevZanin_constant_optimal`,
  `sukochevZanin_holder`.
- Lines 378–382 (`\label{thm:FZ}`): `exists_comp_renormWeakSchattenNorm_gt_of_lt_one`,
  `renormWeakSchattenNorm_comp_constant_optimal`, `theorem_FZ`, `theorem_FZ_lp`,
  `theorem_FZ_infiniteRank_witness_lp`.
- Lines 394–396 (Section 2 sharpness claim): `renormWeakSchattenNorm_diagRankOp_inv_comp_rev_ge`,
  `aligned_diag_renormWeakSchattenNorm_eq_lt`, `aligned_diag_lp_strict_suboptimal`,
  `finiteRank_diag_strict_ineq_of_singularValues`.
-/

public section
noncomputable section

open Filter Set TopologicalSpace Topology
open scoped ENNReal NNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2403_17990

open _root_.ContinuousLinearMap

namespace ContinuousLinearMap

/-! ### Reversed diagonal product in the renormalized norm -/

section ReversedProduct

private theorem tendsto_nat_div_add_one_rpow (r : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 / r)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  simpa [Real.one_rpow] using hdiv.rpow_const (Or.inl one_ne_zero)

private theorem renorm_diagRankOp_invRpowNNSeq {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    renormWeakSchattenNorm p (diagRankOp (fun k ↦ b (emb k)) n
      (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜))) = p ^ (1 / p) := by
  rw [renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm,
    weakSchattenNorm_diagRankOp_invRpowNNSeq b emb hp hn, mul_one]

private theorem renorm_diagRankOp_revInvRpowNNSeq {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    renormWeakSchattenNorm q (diagRankOp (fun k ↦ b (emb k)) n
      (fun k ↦ ((revInvRpowNNSeq q n k : ℝ) : 𝕜))) = q ^ (1 / q) := by
  rw [renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm,
    weakSchattenNorm_diagRankOp_revInvRpowNNSeq b emb hq hn, mul_one]

/-- Asymptotic lower bound in the renormalized weak Schatten quasi-norm for the composition of the
aligned and reversed canonical rank-`n` diagonal operators. -/
theorem renormWeakSchattenNorm_diagRankOp_inv_comp_rev_ge {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q)
    {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 / r) *
        (renormWeakSchattenNorm p (diagRankOp (fun k ↦ b (emb k)) n
            (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜))) *
          renormWeakSchattenNorm q (diagRankOp (fun k ↦ b (emb k)) n
            (fun k ↦ ((revInvRpowNNSeq q n k : ℝ) : 𝕜)))) ≤
      renormWeakSchattenNorm r (diagRankOp (fun k ↦ b (emb k)) n
          (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜)) ∘L
        diagRankOp (fun k ↦ b (emb k)) n
          (fun k ↦ ((revInvRpowNNSeq q n k : ℝ) : 𝕜))) := by
  rw [renorm_diagRankOp_invRpowNNSeq b emb hp hn,
    renorm_diagRankOp_revInvRpowNNSeq b emb hq hn,
    renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm]
  have hge := weakSchattenNorm_diagRankOp_inv_comp_rev_ge b emb hp hq hr hinv hn
  have hrpos : 0 < r ^ (1 / r) := Real.rpow_pos_of_pos hr _
  have hmul := mul_le_mul_of_nonneg_left hge hrpos.le
  refine le_trans ?_ hmul
  have hrne : r ^ (1 / r) ≠ 0 := hrpos.ne'
  apply le_of_eq
  field_simp

end ReversedProduct

/-! ### Optimality of constant `1` and bundled renormalized Hölder theorem -/

section Optimality

private theorem isCompactOperator_diagRankOp {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (v : ℕ → H) (n : ℕ) (d : Fin n → 𝕜) :
    IsCompactOperator (diagRankOp v n d) := by
  have hfin : Module.Finite 𝕜 (LinearMap.range (diagRankOp v n d : H →ₗ[𝕜] H)) :=
    Module.rank_lt_aleph0_iff.mp ((rank_diagRankOp_le v n d).trans_lt Cardinal.natCast_lt_aleph0)
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)

/-- On any infinite-dimensional `RCLike` Hilbert space `H`, for every `C < 1`, there exist
compact operators $T \in \mathcal{S}_{p,\infty}$ and $S \in \mathcal{S}_{q,\infty}$ with
strictly positive renormalized quasi-norms violating
$\|T \circ S\|'_{r,\infty} \le C \|T\|'_{p,\infty} \|S\|'_{q,\infty}$. -/
theorem exists_comp_renormWeakSchattenNorm_gt_of_lt_one {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hInf : ¬ FiniteDimensional 𝕜 H) {p q r C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q) (hC : C < 1) :
    ∃ T S : H →L[𝕜] H, IsCompactOperator T ∧ IsCompactOperator S ∧
      T.MemWeakSchatten p ∧ S.MemWeakSchatten q ∧
      0 < renormWeakSchattenNorm p T ∧ 0 < renormWeakSchattenNorm q S ∧
      C * (renormWeakSchattenNorm p T * renormWeakSchattenNorm q S) <
        renormWeakSchattenNorm r (T ∘L S) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis 𝕜 H
  have hInf_idx : Infinite ι := HilbertBasis.infinite_of_not_finiteDimensional hInf b
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_nat_div_add_one_rpow r).eventually (eventually_gt_nhds hC))
  let n : ℕ := max N₀ 1
  have hn : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hC_lt : C < ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 / r) := hN₀ n (le_max_left N₀ 1)
  let T : H →L[𝕜] H := diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜))
  let S : H →L[𝕜] H :=
    diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((revInvRpowNNSeq q n k : ℝ) : 𝕜))
  have hTp : renormWeakSchattenNorm p T = p ^ (1 / p) :=
    renorm_diagRankOp_invRpowNNSeq b emb hp hn
  have hSq : renormWeakSchattenNorm q S = q ^ (1 / q) :=
    renorm_diagRankOp_revInvRpowNNSeq b emb hq hn
  have hTp_pos : 0 < renormWeakSchattenNorm p T := by
    rw [hTp]
    exact Real.rpow_pos_of_pos hp _
  have hSq_pos : 0 < renormWeakSchattenNorm q S := by
    rw [hSq]
    exact Real.rpow_pos_of_pos hq _
  refine ⟨T, S, isCompactOperator_diagRankOp _ n _, isCompactOperator_diagRankOp _ n _,
    memWeakSchatten_diagRankOp _ n _ hp, memWeakSchatten_diagRankOp _ n _ hq,
    hTp_pos, hSq_pos, ?_⟩
  calc C * (renormWeakSchattenNorm p T * renormWeakSchattenNorm q S)
      < ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (1 / r) *
          (renormWeakSchattenNorm p T * renormWeakSchattenNorm q S) :=
        mul_lt_mul_of_pos_right hC_lt (mul_pos hTp_pos hSq_pos)
    _ ≤ renormWeakSchattenNorm r (T ∘L S) :=
        renormWeakSchattenNorm_diagRankOp_inv_comp_rev_ge b emb hp hq hr hinv hn

/-- On any infinite-dimensional `RCLike` Hilbert space `H`, `1` is the optimal constant in the
renormalized weak Schatten Hölder inequality. -/
theorem renormWeakSchattenNorm_comp_constant_optimal {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hInf : ¬ FiniteDimensional 𝕜 H) {p q r C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q)
    (hbound : ∀ T S : H →L[𝕜] H, T.MemWeakSchatten p → S.MemWeakSchatten q →
      renormWeakSchattenNorm r (T ∘L S) ≤
        C * renormWeakSchattenNorm p T * renormWeakSchattenNorm q S) :
    1 ≤ C := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, S, _, _, hT, hS, _, _, hgt⟩ :=
    exists_comp_renormWeakSchattenNorm_gt_of_lt_one hInf hp hq hr hinv hlt
  have hle := hbound T S hT hS
  linarith

/-- Full renormalized weak Schatten Hölder theorem on any infinite-dimensional `RCLike` Hilbert
space `H`: ideal closure, Hölder inequality with constant `1`, and sharpness of constant `1`. -/
theorem theorem_FZ {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hInf : ¬ FiniteDimensional 𝕜 H) {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q) :
    (∀ T S : H →L[𝕜] H, T.MemWeakSchatten p → S.MemWeakSchatten q →
      (T ∘L S).MemWeakSchatten r ∧
        renormWeakSchattenNorm r (T ∘L S) ≤
          renormWeakSchattenNorm p T * renormWeakSchattenNorm q S) ∧
      (∀ C : ℝ, C < 1 →
        ∃ T S : H →L[𝕜] H, IsCompactOperator T ∧ IsCompactOperator S ∧
          T.MemWeakSchatten p ∧ S.MemWeakSchatten q ∧
          0 < renormWeakSchattenNorm p T ∧ 0 < renormWeakSchattenNorm q S ∧
          C * (renormWeakSchattenNorm p T * renormWeakSchattenNorm q S) <
            renormWeakSchattenNorm r (T ∘L S)) :=
  ⟨fun _ _ hT hS ↦ ⟨MemWeakSchatten.comp_of_inv_add hp hq hr hinv hT hS,
      renormWeakSchattenNorm_comp_le hp hq hr hinv hT hS⟩,
    fun _ hC ↦ exists_comp_renormWeakSchattenNorm_gt_of_lt_one hInf hp hq hr hinv hC⟩

/-- The complex Hilbert sequence space `ℓ²(ℕ, ℂ)` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_nat_complex : ¬ FiniteDimensional ℂ ℓ²(ℕ, ℂ) := by
  intro hfin
  have hlin : LinearIndependent ℂ (fun k : ℕ ↦ _root_.lp.single (2 : ℝ≥0∞) k (1 : ℂ)) :=
    _root_.lp.linearIndependent_single_one (p := 2) (𝕜 := ℂ)
  have hle : Cardinal.aleph0 ≤ Module.rank ℂ ℓ²(ℕ, ℂ) := by
    simpa [Cardinal.mk_nat] using hlin.cardinal_le_rank
  exact hle.not_gt (Module.rank_lt_aleph0_iff.mpr hfin)

/-- Concrete instantiation of the renormalized weak Schatten Hölder theorem on `ℓ²(ℕ, ℂ)`. -/
theorem theorem_FZ_lp {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q) :
    (∀ T S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), T.MemWeakSchatten p → S.MemWeakSchatten q →
      (T ∘L S).MemWeakSchatten r ∧
        renormWeakSchattenNorm r (T ∘L S) ≤
          renormWeakSchattenNorm p T * renormWeakSchattenNorm q S) ∧
      (∀ C : ℝ, C < 1 →
        ∃ T S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), IsCompactOperator T ∧ IsCompactOperator S ∧
          T.MemWeakSchatten p ∧ S.MemWeakSchatten q ∧
          0 < renormWeakSchattenNorm p T ∧ 0 < renormWeakSchattenNorm q S ∧
          C * (renormWeakSchattenNorm p T * renormWeakSchattenNorm q S) <
            renormWeakSchattenNorm r (T ∘L S)) :=
  theorem_FZ not_finiteDimensional_lp_nat_complex hp hq hr hinv

/-- On any infinite-dimensional `RCLike` Hilbert space `H`, for every `C < sukochevZaninConst p q`,
there exist compact operators $T \in \mathcal{S}_{p,\infty}$ and $S \in \mathcal{S}_{q,\infty}$
with positive weak Schatten quasi-norms violating
$\|T \circ S\|_{r,\infty} \le C \|T\|_{p,\infty} \|S\|_{q,\infty}$. -/
theorem exists_comp_weakSchattenNorm_gt_of_lt_sukochevZaninConst {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hInf : ¬ FiniteDimensional 𝕜 H) {p q r C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q)
    (hC : C < sukochevZaninConst p q) :
    ∃ T S : H →L[𝕜] H, IsCompactOperator T ∧ IsCompactOperator S ∧
      T.MemWeakSchatten p ∧ S.MemWeakSchatten q ∧
      0 < T.weakSchattenNorm p ∧ 0 < S.weakSchattenNorm q ∧
      C * T.weakSchattenNorm p * S.weakSchattenNorm q < (T ∘L S).weakSchattenNorm r := by
  have hSZ_pos : 0 < sukochevZaninConst p q := sukochevZaninConst_pos hp hq
  have hC' : C / sukochevZaninConst p q < 1 := (div_lt_one hSZ_pos).mpr hC
  obtain ⟨T, S, hTc, hSc, hTp, hSq, hTpos, hSpos, hlt⟩ :=
    exists_comp_renormWeakSchattenNorm_gt_of_lt_one hInf hp hq hr hinv hC'
  have hp_pos : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos hp _
  have hq_pos : 0 < q ^ (1 / q) := Real.rpow_pos_of_pos hq _
  have hr_pos : 0 < r ^ (1 / r) := Real.rpow_pos_of_pos hr _
  simp_rw [renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm] at hTpos hSpos hlt
  have hT_ws_pos : 0 < T.weakSchattenNorm p := pos_of_mul_pos_right hTpos hp_pos.le
  have hS_ws_pos : 0 < S.weakSchattenNorm q := pos_of_mul_pos_right hSpos hq_pos.le
  refine ⟨T, S, hTc, hSc, hTp, hSq, hT_ws_pos, hS_ws_pos, ?_⟩
  rw [sukochevZaninConst_eq hp hq hr hinv] at hlt
  have hlhs :
      (C / (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r))) *
          (p ^ (1 / p) * T.weakSchattenNorm p * (q ^ (1 / q) * S.weakSchattenNorm q)) =
        r ^ (1 / r) * (C * T.weakSchattenNorm p * S.weakSchattenNorm q) := by
    have hp_ne : p ^ (1 / p) ≠ 0 := hp_pos.ne'
    have hq_ne : q ^ (1 / q) ≠ 0 := hq_pos.ne'
    have hr_ne : r ^ (1 / r) ≠ 0 := hr_pos.ne'
    field_simp
  rw [hlhs] at hlt
  exact lt_of_mul_lt_mul_left hlt hr_pos.le

/-- On any infinite-dimensional `RCLike` Hilbert space `H`, `sukochevZaninConst p q` is the
optimal constant in the weak Schatten Hölder inequality. -/
theorem sukochevZanin_constant_optimal {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hInf : ¬ FiniteDimensional 𝕜 H) {p q r C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q)
    (hbound : ∀ T S : H →L[𝕜] H, T.MemWeakSchatten p → S.MemWeakSchatten q →
      (T ∘L S).weakSchattenNorm r ≤ C * T.weakSchattenNorm p * S.weakSchattenNorm q) :
    sukochevZaninConst p q ≤ C := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, S, _, _, hT, hS, _, _, hgt⟩ :=
    exists_comp_weakSchattenNorm_gt_of_lt_sukochevZaninConst hInf hp hq hr hinv hlt
  exact absurd (hbound T S hT hS) hgt.not_ge

/-- Full Sukochev–Zanin weak Schatten Hölder theorem on any infinite-dimensional `RCLike`
Hilbert space `H`: ideal closure, weak Schatten Hölder inequality with constant
`sukochevZaninConst p q`, and optimality of that constant. -/
theorem sukochevZanin_holder {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hInf : ¬ FiniteDimensional 𝕜 H) {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q) :
    (∀ T S : H →L[𝕜] H, T.MemWeakSchatten p → S.MemWeakSchatten q →
      (T ∘L S).MemWeakSchatten r ∧
        (T ∘L S).weakSchattenNorm r ≤
          sukochevZaninConst p q * T.weakSchattenNorm p * S.weakSchattenNorm q) ∧
      (∀ C : ℝ, C < sukochevZaninConst p q →
        ∃ T S : H →L[𝕜] H, IsCompactOperator T ∧ IsCompactOperator S ∧
          T.MemWeakSchatten p ∧ S.MemWeakSchatten q ∧
          0 < T.weakSchattenNorm p ∧ 0 < S.weakSchattenNorm q ∧
          C * T.weakSchattenNorm p * S.weakSchattenNorm q < (T ∘L S).weakSchattenNorm r) :=
  ⟨fun _ _ hT hS ↦ ⟨MemWeakSchatten.comp_of_inv_add hp hq hr hinv hT hS,
      sukochevZanin_weakSchattenNorm_comp_le hp hq hr hinv hT hS⟩,
    fun _ hC ↦ exists_comp_weakSchattenNorm_gt_of_lt_sukochevZaninConst hInf hp hq hr hinv hC⟩

end Optimality

/-! ### Refutation of B. Simon's conjecture -/

section SimonRefutation

/-- For every infinite-dimensional complex Hilbert space `H` and all positive exponents
`p, q, r` satisfying `1 / r = 1 / p + 1 / q`, B. Simon's object-level weak Schatten Hölder
property fails. -/
theorem not_simonWeakSchattenHolderProp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hInf : ¬ FiniteDimensional ℂ H) {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q) :
    ¬ SimonWeakSchattenHolderProp H p q r := by
  intro hprop
  rw [simonWeakSchattenHolderProp_iff] at hprop
  obtain ⟨T, S, _, _, hT, hS, _, _, hgt⟩ :=
    exists_comp_weakSchattenNorm_gt_of_lt_sukochevZaninConst hInf hp hq hr hinv
      (one_lt_sukochevZaninConst hp hq)
  have hle := hprop hp hq hr hinv T S hT hS
  linarith

/-- Disproof of B. Simon's conjecture on separable complex Hilbert spaces, witnessed on
`ℓ²(ℕ, ℂ)` at `(p, q, r) = (2, 2, 1)`. -/
theorem not_simonWeakSchattenHolderConjecture : ¬ SimonWeakSchattenHolderConjecture := by
  intro hconj
  rw [simonWeakSchattenHolderConjecture_iff] at hconj
  have : SeparableSpace ℓ²(ℕ, ℂ) := _root_.lp.separableSpace (by simp)
  exact not_simonWeakSchattenHolderProp not_finiteDimensional_lp_nat_complex
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hconj ℓ²(ℕ, ℂ) 2 2 1)

end SimonRefutation

/-! ### Non-vacuity witness on `ℓ²(ℕ, ℂ)` beyond finite-rank / Schatten-`p` -/

section InfiniteRankWitness

/-- The `p`-th powers of `(k + 1) ^ (-(1 / p))` fail to be summable for `0 < p`. -/
theorem not_summable_rpow_neg_one {p : ℝ} (hp : 0 < p) :
    ¬ Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (-(1 / p))) ^ p) := by
  have heq : (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (-(1 / p))) ^ p) =
      fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    ext k
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [← Real.rpow_mul hk.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one, one_div]
  rw [heq]
  intro hs
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp (by simpa using hs))

/-- Concrete infinite-rank, non-Schatten-$p$ intended-domain witness on `ℓ²(ℕ, ℂ)` for the
renormalized weak Schatten Hölder inequality and its exact norms. -/
theorem theorem_FZ_infiniteRank_witness_lp {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q) :
    let T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := _root_.lp.diagonalCLM (p := 2) (lp.infInvRpowSeq p hp)
    let S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := _root_.lp.diagonalCLM (p := 2) (lp.infInvRpowSeq q hq)
    IsCompactOperator T ∧ IsCompactOperator S ∧
      T.MemWeakSchatten p ∧ S.MemWeakSchatten q ∧
      ¬ Summable (fun k : ℕ ↦ (T.singularValue k : ℝ) ^ p) ∧
      ¬ Summable (fun k : ℕ ↦ (S.singularValue k : ℝ) ^ q) ∧
      (T ∘L S).MemWeakSchatten r ∧
      renormWeakSchattenNorm p T = p ^ (1 / p) ∧
      renormWeakSchattenNorm q S = q ^ (1 / q) ∧
      renormWeakSchattenNorm r (T ∘L S) = r ^ (1 / r) ∧
      renormWeakSchattenNorm r (T ∘L S) ≤
        renormWeakSchattenNorm p T * renormWeakSchattenNorm q S := by
  intro T S
  have hT_mem : T.MemWeakSchatten p := lp.memWeakSchatten_diagonalCLM_infInvRpowSeq p hp
  have hS_mem : S.MemWeakSchatten q := lp.memWeakSchatten_diagonalCLM_infInvRpowSeq q hq
  have hprod_seq : lp.infInvRpowSeq p hp * lp.infInvRpowSeq q hq = lp.infInvRpowSeq r hr := by
    ext k
    simp only [_root_.lp.infty_coeFn_mul, Pi.mul_apply, lp.infInvRpowSeq_apply,
      ← Complex.ofReal_mul]
    congr 1
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [← Real.rpow_add hk, ← neg_add, ← hinv]
  have hcomp_eq : T ∘L S = _root_.lp.diagonalCLM (p := 2) (lp.infInvRpowSeq r hr) := by
    change (_root_.lp.diagonalCLM (p := 2) (lp.infInvRpowSeq p hp)).comp
      (_root_.lp.diagonalCLM (p := 2) (lp.infInvRpowSeq q hq)) = _
    rw [← _root_.lp.diagonalCLM_mul, hprod_seq]
  have hTS_mem : (T ∘L S).MemWeakSchatten r := by
    rw [hcomp_eq]
    exact lp.memWeakSchatten_diagonalCLM_infInvRpowSeq r hr
  have hT_norm : renormWeakSchattenNorm p T = p ^ (1 / p) := by
    rw [renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm,
      lp.weakSchattenNorm_diagonalCLM_infInvRpowSeq p hp, mul_one]
  have hS_norm : renormWeakSchattenNorm q S = q ^ (1 / q) := by
    rw [renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm,
      lp.weakSchattenNorm_diagonalCLM_infInvRpowSeq q hq, mul_one]
  have hTS_norm : renormWeakSchattenNorm r (T ∘L S) = r ^ (1 / r) := by
    rw [hcomp_eq, renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm,
      lp.weakSchattenNorm_diagonalCLM_infInvRpowSeq r hr, mul_one]
  have hT_nsum : ¬ Summable (fun k : ℕ ↦ (T.singularValue k : ℝ) ^ p) := by
    have hfun : (fun k : ℕ ↦ (T.singularValue k : ℝ) ^ p) =
        fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (-(1 / p))) ^ p := by
      ext k
      simp [T, lp.singularValue_diagonalCLM_infInvRpowSeq, NNReal.coe_rpow]
    rw [hfun]
    exact not_summable_rpow_neg_one hp
  have hS_nsum : ¬ Summable (fun k : ℕ ↦ (S.singularValue k : ℝ) ^ q) := by
    have hfun : (fun k : ℕ ↦ (S.singularValue k : ℝ) ^ q) =
        fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (-(1 / q))) ^ q := by
      ext k
      simp [S, lp.singularValue_diagonalCLM_infInvRpowSeq, NNReal.coe_rpow]
    rw [hfun]
    exact not_summable_rpow_neg_one hq
  exact ⟨MemWeakSchatten.isCompactOperator hT_mem, MemWeakSchatten.isCompactOperator hS_mem,
    hT_mem, hS_mem, hT_nsum, hS_nsum, hTS_mem, hT_norm, hS_norm, hTS_norm,
    renormWeakSchattenNorm_comp_le hp hq hr hinv hT_mem hS_mem⟩

end InfiniteRankWitness

/-! ### Section 2 sharpness-proof counterexamples -/

section SharpnessCounterexamples

/-- For aligned rank-`n` diagonal operators `T` and `S` with diagonal values
`{k^{-1/p}}_{1 ≤ k ≤ n}` and `{k^{-1/q}}_{1 ≤ k ≤ n}`, the renormalized Hölder inequality
is always strict: `‖T ∘L S‖'_{r,∞} = (r^{1/r} / (p^{1/p} q^{1/q})) * ‖T‖'_{p,∞} * ‖S‖'_{q,∞}`
and `‖T ∘L S‖'_{r,∞} < ‖T‖'_{p,∞} * ‖S‖'_{q,∞}`. -/
theorem aligned_diag_renormWeakSchattenNorm_eq_lt {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (b : HilbertBasis ι 𝕜 H) (emb : ℕ ↪ ι)
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q)
    {n : ℕ} (hn : 0 < n) :
    let T : H →L[𝕜] H :=
      diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((invRpowNNSeq p n k : ℝ) : 𝕜))
    let S : H →L[𝕜] H :=
      diagRankOp (fun k ↦ b (emb k)) n (fun k ↦ ((invRpowNNSeq q n k : ℝ) : 𝕜))
    renormWeakSchattenNorm r (T ∘L S) =
        (r ^ (1 / r) / (p ^ (1 / p) * q ^ (1 / q))) *
          (renormWeakSchattenNorm p T * renormWeakSchattenNorm q S) ∧
      renormWeakSchattenNorm r (T ∘L S) <
        renormWeakSchattenNorm p T * renormWeakSchattenNorm q S := by
  intro T S
  have hTp : renormWeakSchattenNorm p T = p ^ (1 / p) :=
    renorm_diagRankOp_invRpowNNSeq b emb hp hn
  have hSq : renormWeakSchattenNorm q S = q ^ (1 / q) :=
    renorm_diagRankOp_invRpowNNSeq b emb hq hn
  have hTSr : renormWeakSchattenNorm r (T ∘L S) = r ^ (1 / r) := by
    rw [renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm,
      weakSchattenNorm_diagRankOp_inv_comp_aligned b emb hr hinv hn, mul_one]
  rw [hTp, hSq, hTSr]
  have hp_pos : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos hp _
  have hq_pos : 0 < q ^ (1 / q) := Real.rpow_pos_of_pos hq _
  have hr_pos : 0 < r ^ (1 / r) := Real.rpow_pos_of_pos hr _
  refine ⟨?_, ?_⟩
  · have hpq_ne : p ^ (1 / p) * q ^ (1 / q) ≠ 0 := (mul_pos hp_pos hq_pos).ne'
    field_simp
  · have hSZ : 1 < p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r) := by
      rw [← sukochevZaninConst_eq hp hq hr hinv]
      exact one_lt_sukochevZaninConst hp hq
    simpa only [one_mul] using (lt_div_iff₀ hr_pos).mp hSZ

/-- Concrete `ℓ²(ℕ, ℂ)` specialization showing that the aligned finite-rank diagonal operators
`_root_.lp.diagonalCLM (p := 2) (lp.finInvRpowSeq p n)` and
`_root_.lp.diagonalCLM (p := 2) (lp.finInvRpowSeq q n)` strictly fail to saturate the renormalized
Hölder inequality for every `0 < n`. -/
theorem aligned_diag_lp_strict_suboptimal {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q)
    {n : ℕ} (hn : 0 < n) :
    let T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := _root_.lp.diagonalCLM (p := 2) (lp.finInvRpowSeq p n)
    let S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := _root_.lp.diagonalCLM (p := 2) (lp.finInvRpowSeq q n)
    renormWeakSchattenNorm r (T ∘L S) =
        (r ^ (1 / r) / (p ^ (1 / p) * q ^ (1 / q))) *
          (renormWeakSchattenNorm p T * renormWeakSchattenNorm q S) ∧
      renormWeakSchattenNorm r (T ∘L S) <
        renormWeakSchattenNorm p T * renormWeakSchattenNorm q S := by
  have hbasis : (fun k ↦ _root_.lp.single (2 : ℝ≥0∞) k (1 : ℂ)) =
      fun k ↦ (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) k :=
    funext fun k ↦ (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)).repr_symm_single k
  have hT : _root_.lp.diagonalCLM (p := 2) (lp.finInvRpowSeq p n) =
      diagRankOp (fun k ↦ (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) k) n
        (fun k ↦ ((invRpowNNSeq p n k : ℝ) : ℂ)) := by
    rw [lp.diagonalCLM_finInvRpowSeq_eq_diagRankOp, hbasis]
  have hS : _root_.lp.diagonalCLM (p := 2) (lp.finInvRpowSeq q n) =
      diagRankOp (fun k ↦ (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) k) n
        (fun k ↦ ((invRpowNNSeq q n k : ℝ) : ℂ)) := by
    rw [lp.diagonalCLM_finInvRpowSeq_eq_diagRankOp, hbasis]
  dsimp only
  rw [hT, hS]
  exact aligned_diag_renormWeakSchattenNorm_eq_lt
    (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) (Function.Embedding.refl ℕ) hp hq hr hinv hn

private theorem renormWeakSchattenNorm_eq_rpow_of_singularValues {𝕜 H : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
    {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) {T : H →L[𝕜] H}
    (hT : ∀ m : ℕ, T.singularValue m = if h : m < n then invRpowNNSeq p n ⟨m, h⟩ else 0) :
    renormWeakSchattenNorm p T = p ^ (1 / p) := by
  have hrpow_eq (m : ℕ) (hm : m < n) :
      ((m + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (invRpowNNSeq p n ⟨m, hm⟩ : ℝ≥0∞) = 1 := by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hm_pos, ← ENNReal.ofReal_coe_nnreal,
      coe_invRpowNNSeq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hm_pos.le _),
      ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hws : T.weakSchattenENorm p = 1 := by
    rw [weakSchattenENorm_of_pos hp]
    refine le_antisymm (iSup_le fun m ↦ ?_) ?_
    · rw [hT m]
      split_ifs with hm
      · exact (hrpow_eq m hm).le
      · simp
    · refine le_iSup_of_le 0 ?_
      rw [hT 0]
      simp only [hn, ↓reduceDIte, hrpow_eq 0 hn, le_refl]
  rw [renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm, weakSchattenNorm_def, hws,
    ENNReal.toReal_one, mul_one]

private theorem rpow_mul_singularValue_comp_lt_of_lt {𝕜 H : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q)
    {n : ℕ} {T S : H →L[𝕜] H}
    (hT : ∀ m : ℕ, T.singularValue m = if h : m < n then invRpowNNSeq p n ⟨m, h⟩ else 0)
    (hS : ∀ m : ℕ, S.singularValue m = if h : m < n then invRpowNNSeq q n ⟨m, h⟩ else 0)
    {m : ℕ} (hm : m < n) :
    ((m + 1 : ℕ) : ℝ) ^ (1 / r) * ((T ∘L S).singularValue m : ℝ) <
      p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r) := by
  let α : ℝ := r / p
  let β : ℝ := r / q
  have hα_pos : 0 < α := div_pos hr hp
  have hβ_pos : 0 < β := div_pos hr hq
  have hαβ : α + β = 1 := by
    calc α + β = r * (1 / p + 1 / q) := by dsimp [α, β]; ring
      _ = r * (1 / r) := by rw [hinv]
      _ = 1 := mul_one_div_cancel hr.ne'
  have hα_lt_one : α < 1 := by linarith
  let j₁ : ℕ := ⌊α * ((m + 1 : ℕ) : ℝ)⌋₊
  let j₂ : ℕ := m - j₁
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hj₁_le_real : (j₁ : ℝ) ≤ α * ((m + 1 : ℕ) : ℝ) :=
    Nat.floor_le (mul_nonneg hα_pos.le hm1_pos.le)
  have hj₁_lt_m1 : j₁ < m + 1 := by
    rw [← Nat.cast_lt (α := ℝ)]
    calc (j₁ : ℝ) ≤ α * ((m + 1 : ℕ) : ℝ) := hj₁_le_real
      _ < 1 * ((m + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hα_lt_one hm1_pos
      _ = ((m + 1 : ℕ) : ℝ) := one_mul _
  have hj₁_le_m : j₁ ≤ m := Nat.lt_succ_iff.mp hj₁_lt_m1
  have hj_sum : j₁ + j₂ = m := Nat.add_sub_of_le hj₁_le_m
  have hj₁_lt_n : j₁ < n := hj₁_le_m.trans_lt hm
  have hj₂_lt_n : j₂ < n := (Nat.sub_le m j₁).trans_lt hm
  have h1_lt : α * ((m + 1 : ℕ) : ℝ) < ((j₁ + 1 : ℕ) : ℝ) := by
    push_cast
    simpa [j₁, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (α * ((m + 1 : ℕ) : ℝ))
  have h2_le : β * ((m + 1 : ℕ) : ℝ) ≤ ((j₂ + 1 : ℕ) : ℝ) := by
    have hj_sum_real : (j₁ : ℝ) + (j₂ : ℝ) = (m : ℝ) := by exact_mod_cast hj_sum
    have hj₁_le' : (j₁ : ℝ) ≤ α * ((m : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hj₁_le_real
    have hsum_αβ : α * ((m : ℝ) + 1) + β * ((m : ℝ) + 1) = (m : ℝ) + 1 := by
      rw [← add_mul, hαβ, one_mul]
    push_cast
    linarith
  have hsv_le : ((T ∘L S).singularValue m : ℝ) ≤
      ((j₁ + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ((j₂ + 1 : ℕ) : ℝ) ^ (-(1 / q)) := by
    have hmul := singularValue_comp_add_le_mul T S j₁ j₂
    rw [hj_sum] at hmul
    have hmul_real : ((T ∘L S).singularValue m : ℝ) ≤
        (T.singularValue j₁ : ℝ) * (S.singularValue j₂ : ℝ) := by exact_mod_cast hmul
    rw [hT j₁, hS j₂] at hmul_real
    simpa only [hj₁_lt_n, hj₂_lt_n, ↓reduceDIte, coe_invRpowNNSeq] using hmul_real
  have hαm_pos : 0 < α * ((m + 1 : ℕ) : ℝ) := mul_pos hα_pos hm1_pos
  have hβm_pos : 0 < β * ((m + 1 : ℕ) : ℝ) := mul_pos hβ_pos hm1_pos
  have hpow1_lt : ((j₁ + 1 : ℕ) : ℝ) ^ (-(1 / p)) <
      (α * ((m + 1 : ℕ) : ℝ)) ^ (-(1 / p)) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hαm_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hαm_pos _)
      (Real.rpow_lt_rpow hαm_pos.le h1_lt (one_div_pos.mpr hp))
  have hpow2_le : ((j₂ + 1 : ℕ) : ℝ) ^ (-(1 / q)) ≤
      (β * ((m + 1 : ℕ) : ℝ)) ^ (-(1 / q)) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hβm_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hβm_pos _)
      (Real.rpow_le_rpow hβm_pos.le h2_le (one_div_pos.mpr hq).le)
  have hj₂_pos : 0 < ((j₂ + 1 : ℕ) : ℝ) ^ (-(1 / q)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos j₂)) _
  have hprod_lt :
      ((j₁ + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ((j₂ + 1 : ℕ) : ℝ) ^ (-(1 / q)) <
        (α * ((m + 1 : ℕ) : ℝ)) ^ (-(1 / p)) * (β * ((m + 1 : ℕ) : ℝ)) ^ (-(1 / q)) :=
    (mul_lt_mul_of_pos_right hpow1_lt hj₂_pos).trans_le
      (mul_le_mul_of_nonneg_left hpow2_le (Real.rpow_nonneg hαm_pos.le _))
  have hrhs_eq :
      (α * ((m + 1 : ℕ) : ℝ)) ^ (-(1 / p)) * (β * ((m + 1 : ℕ) : ℝ)) ^ (-(1 / q)) =
        (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / r)) := by
    rw [Real.mul_rpow hα_pos.le hm1_pos.le, Real.mul_rpow hβ_pos.le hm1_pos.le]
    have hm_rpow : ((m + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / q)) =
        ((m + 1 : ℕ) : ℝ) ^ (-(1 / r)) := by
      rw [← Real.rpow_add hm1_pos, ← neg_add, ← hinv]
    have hα_rpow : α ^ (-(1 / p)) = p ^ (1 / p) / r ^ (1 / p) := by
      dsimp [α]
      rw [Real.rpow_neg (div_nonneg hr.le hp.le), Real.div_rpow hr.le hp.le, inv_div]
    have hβ_rpow : β ^ (-(1 / q)) = q ^ (1 / q) / r ^ (1 / q) := by
      dsimp [β]
      rw [Real.rpow_neg (div_nonneg hr.le hq.le), Real.div_rpow hr.le hq.le, inv_div]
    have hr_rpow : r ^ (1 / p) * r ^ (1 / q) = r ^ (1 / r) := by
      rw [← Real.rpow_add hr, ← hinv]
    calc (α ^ (-(1 / p)) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / p))) *
          (β ^ (-(1 / q)) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / q)))
        = (α ^ (-(1 / p)) * β ^ (-(1 / q))) *
            (((m + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / q))) := by ring
      _ = ((p ^ (1 / p) / r ^ (1 / p)) * (q ^ (1 / q) / r ^ (1 / q))) *
            ((m + 1 : ℕ) : ℝ) ^ (-(1 / r)) := by rw [hα_rpow, hβ_rpow, hm_rpow]
      _ = (p ^ (1 / p) * q ^ (1 / q) / (r ^ (1 / p) * r ^ (1 / q))) *
            ((m + 1 : ℕ) : ℝ) ^ (-(1 / r)) := by ring
      _ = (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) *
            ((m + 1 : ℕ) : ℝ) ^ (-(1 / r)) := by rw [hr_rpow]
  have hcomb : ((T ∘L S).singularValue m : ℝ) <
      (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / r)) :=
    (hsv_le.trans_lt hprod_lt).trans_eq hrhs_eq
  have hm_r_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ (1 / r) := Real.rpow_pos_of_pos hm1_pos _
  refine (mul_lt_mul_of_pos_left hcomb hm_r_pos).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hm1_pos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- For any finite `n ≥ 1` and any pair of bounded operators `T, S : H →L[𝕜] H` on a normed
space whose approximation numbers satisfy $\mu(m, T) = (m + 1)^{-1/p}$ and
$\mu(m, S) = (m + 1)^{-1/q}$ for `m < n` and vanish for `n ≤ m`, the renormalized Hölder
inequality is always strict, regardless of relative basis alignment. -/
theorem finiteRank_diag_strict_ineq_of_singularValues {𝕜 H : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q)
    {n : ℕ} (hn : 0 < n) {T S : H →L[𝕜] H}
    (hT : ∀ m : ℕ, T.singularValue m = if h : m < n then invRpowNNSeq p n ⟨m, h⟩ else 0)
    (hS : ∀ m : ℕ, S.singularValue m = if h : m < n then invRpowNNSeq q n ⟨m, h⟩ else 0) :
    renormWeakSchattenNorm r (T ∘L S) <
      renormWeakSchattenNorm p T * renormWeakSchattenNorm q S := by
  have hTp : renormWeakSchattenNorm p T = p ^ (1 / p) :=
    renormWeakSchattenNorm_eq_rpow_of_singularValues hp hn hT
  have hSq : renormWeakSchattenNorm q S = q ^ (1 / q) :=
    renormWeakSchattenNorm_eq_rpow_of_singularValues hq hn hS
  have hcomp_zero {m : ℕ} (hm : n ≤ m) : (T ∘L S).singularValue m = 0 := by
    have hTn : T.singularValue n = 0 := by simp [hT n]
    have hn_zero : (T ∘L S).singularValue n = 0 := by
      refine le_antisymm ?_ zero_le
      calc (T ∘L S).singularValue n = (T ∘L S).singularValue (n + 0) := rfl
        _ ≤ T.singularValue n * S.singularValue 0 := singularValue_comp_add_le_mul T S n 0
        _ = 0 := by rw [hTn, zero_mul]
    exact le_antisymm (((T ∘L S).antitone_singularValue hm).trans_eq hn_zero) zero_le
  let C : ℝ := p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)
  let f : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) ^ (1 / r) * ((T ∘L S).singularValue m : ℝ)
  have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  let M : ℝ := (Finset.range n).sup' hne f
  have hM_lt : M < C := (Finset.sup'_lt_iff hne).mpr fun m hm ↦
    rpow_mul_singularValue_comp_lt_of_lt hp hq hr hinv hT hS (Finset.mem_range.mp hm)
  have hM_nonneg : 0 ≤ M := by
    have h0_nonneg : 0 ≤ f 0 :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ((T ∘L S).singularValue 0).coe_nonneg
    exact h0_nonneg.trans (Finset.le_sup' f (Finset.mem_range.mpr hn))
  have hws_le : (T ∘L S).weakSchattenENorm r ≤ ENNReal.ofReal M := by
    rw [weakSchattenENorm_le_iff hr]
    intro m
    by_cases hm : m < n
    · have hm_coe : ((m + 1 : ℕ) : ℝ≥0∞) ^ (1 / r) * ((T ∘L S).singularValue m : ℝ≥0∞) =
          ENNReal.ofReal (f m) := by
        dsimp [f]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hr.le),
          ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
      rw [hm_coe]
      exact ENNReal.ofReal_le_ofReal (Finset.le_sup' f (Finset.mem_range.mpr hm))
    · have hzm : (T ∘L S).singularValue m = 0 := hcomp_zero (not_lt.mp hm)
      rw [hzm, ENNReal.coe_zero, mul_zero]
      exact zero_le
  have hws_real_le : (T ∘L S).weakSchattenNorm r ≤ M := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hws_le
    rwa [ENNReal.toReal_ofReal hM_nonneg, ← weakSchattenNorm_def] at h
  have hr_pos : 0 < r ^ (1 / r) := Real.rpow_pos_of_pos hr _
  rw [hTp, hSq, renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm]
  calc r ^ (1 / r) * (T ∘L S).weakSchattenNorm r
      ≤ r ^ (1 / r) * M := mul_le_mul_of_nonneg_left hws_real_le hr_pos.le
    _ < r ^ (1 / r) * C := mul_lt_mul_of_pos_left hM_lt hr_pos
    _ = p ^ (1 / p) * q ^ (1 / q) := by
        dsimp [C]
        have hr_ne : r ^ (1 / r) ≠ 0 := hr_pos.ne'
        field_simp

end SharpnessCounterexamples

end ContinuousLinearMap

end Papers.arxiv_2403_17990
