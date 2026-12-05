module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v1, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.Algorithm

import PaperLib.Optimization.FirstOrder.BregmanMartingale
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Lazy Implementation of Randomized Extrapolated BCM (`arXiv:2411.00979`)

Formalizes the `O(m + d)`-memory lazy coordinate-block implementation of the Randomized
Extrapolated Method from Section 2 and Appendix A (`Algorithm 2`) of
`arXiv:2411.00979v1`. We establish exact iterate-for-iterate equivalence (`x`, `z` after lazy
catch-up, `\widetilde{F}`, internal sparse block evaluations `F^{(j_1)}` and `F^{(j_2)}`, and the
sampled subset ergodic average `\bar{x}_{\mathcal{S}_K}`) with `Algorithm 1` (`remXDet`,
`remZDet`, `remFtildeEntryDet`, `remFtildeDet`), together with concrete Euclidean counterexamples
to the literal pseudocode typos in `arXiv:2411.00979v1` under standard Lean axioms.

## Main declarations

- `DependsOnBlocks`, `remBlockProxObj`, `remBlockProx`, `strictConvexOn_remProxObj`,
  `remProx_zero_eq`, `remBlockProx_eq_blockProj_remProx`: coordinate-block dependency predicate
  and block-separable proximal selector matching `remProx` blockwise.
- `LazyRemState`, `lazyRemInit`, `lazyRemPrevEntry`, `lazyCatchUpBlocks`, `lazyCatchUpAll`,
  `lazyRemF1`, `lazyRemF2`, `lazyRemStep`, `lazyRemIter`, `lazyRemSubsetAvg`: repaired
  `O(m + d)`-memory lazy block-coordinate state and transition operators using a single-slot
  history buffer (`lastPrevIdx`, `lastPrevBlock`) for `\widetilde{F}_{k-2}^{(j_1)}`.
- `lazyRem_equiv_remDet`, `lazyRemSubsetAvg_eq_sum_remXDet`, `exists_lazyRem_sparse_game_witness`:
  exact iterate-for-iterate equivalence with `remXDet`, `remZDet`, and `remFtildeEntryDet` at all
  steps `k`, subset ergodic average identity, and sparse off-diagonal game inhabitation witness.
- `exists_lazy_stepSize_init_zero_bug`, `exists_lazy_alast_index_overwrite_bug`,
  `exists_lazy_ftilde_minus_stale_bug`: concrete Euclidean counterexamples to literal pseudocode
  discrepancies in `arXiv:2411.00979v1`.

## Source correspondence

Read against `main.tex` (`sec:algo` lines 211–225 and
`appx:lazy-algo` lines 940–971, `arXiv:2411.00979v1`):

- `\eqref{xk-equiv-block-def}` and `alg:lazy` lines 11, 15, 16: `DependsOnBlocks`,
  `remBlockProxObj`, `remBlockProx`, `remBlockProx_eq_blockProj_remProx`.
- `alg:lazy` repaired `O(m + d)` implementation: `LazyRemState`,
  `lazyRemInit`, `lazyCatchUpBlocks`, `lazyRemStep`, `lazyRemIter`, `lazyRemSubsetAvg`,
  `lazyRem_equiv_remDet`, `lazyRemSubsetAvg_eq_sum_remXDet`.

## Formalization notes

In `arXiv:2411.00979v1`, Appendix A (`\label{alg:lazy}`, `main.tex:948–964`) and `main.tex:220`
contain implementation-level discrepancies when read literally (each demonstrated by a concrete
counterexample in this file and documented in `README.md`):

1. `main.tex:948, 951–955`: initializing `a ← 0` before `a_- ← a` and
   `a ← min{√(1 + q_{j_*}/5) a_-, (A γ + 1)/(10 L_{p,q})}` when `γ ≠ 0` forces `a_k = 0` and
   `A_k = 0` for all `k ≥ 1` (`exists_lazy_stepSize_init_zero_bug`).
2. `main.tex:220, 957–958, 962`: (a) storing loop index `k` instead of `A_k` in
   `A_{\mathrm{last}}[j_1] ← k`, (b) overwriting `z^{(j)} ← (A - A_{\mathrm{last}}[j])
   \widetilde{F}^{(j)}` instead of adding to prior `z^{(j)}`, and (c) using `A_k` instead of
   `A_{k-1}` during pre-extrapolation catch-up in line 11 each diverge from `remZDet`
   (`exists_lazy_alast_index_overwrite_bug`); additionally, flushing `z^{(j_2)}` before
   overwriting `\widetilde{F}^{(j_2)}` handles off-diagonal dependencies with `j_2 ∉ dep(j_2)`.
3. `main.tex:963`: updating `\widetilde{F}_-^{(j_2)} ← \widetilde{F}^{(j_2)}` only on the sampled
   block `j_2` leaves `\widetilde{F}_-^{(j)}` stale across non-selected iterations, diverging from
   `\widetilde{F}_{k-2, j}` at `k = 3` (`exists_lazy_ftilde_minus_stale_bug`); storing the single
   overwritten block `(lastPrevIdx, lastPrevBlock)` preserves `O(m + d)` memory and exactness.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section BlockDependencyAndProx

/-- An operator `G` on `EuclideanSpace ℝ (Fin d)` depends only on coordinate blocks in `dep` if
`G x = G y` whenever `x` and `y` agree on `blockProj blocks j` for every `j ∈ dep`. -/
def DependsOnBlocks {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (dep : Finset (Fin m)) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d),
    (∀ j ∈ dep, blockProj blocks j x = blockProj blocks j y) → G x = G y

@[grind =]
theorem dependsOnBlocks_iff {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {dep : Finset (Fin m)} :
    DependsOnBlocks blocks G dep ↔ ∀ x y : EuclideanSpace ℝ (Fin d),
      (∀ j ∈ dep, blockProj blocks j x = blockProj blocks j y) → G x = G y := by
  rfl

/-- Enlarging the dependency set preserves `DependsOnBlocks`. -/
theorem DependsOnBlocks.mono {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {dep₁ dep₂ : Finset (Fin m)}
    (h : DependsOnBlocks blocks G dep₁) (hsub : dep₁ ⊆ dep₂) : DependsOnBlocks blocks G dep₂ :=
  fun x y hxy ↦ h x y fun j hj ↦ hxy j (hsub hj)

/-- Under a block partition, every operator depends on `Finset.univ`. -/
theorem dependsOnBlocks_univ {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    DependsOnBlocks blocks G Finset.univ := fun x y hxy ↦ by
  rw [show x = y by
    rw [← sum_blockProj hb x, ← sum_blockProj hb y]
    exact Finset.sum_congr rfl fun j hj ↦ hxy j hj]

/-- The projection `blockProj blocks j` depends only on the singleton `{j}`. -/
theorem dependsOnBlocks_blockProj_self {d m : ℕ} (blocks : Fin m → Finset (Fin d)) (j : Fin m) :
    DependsOnBlocks blocks (blockProj blocks j) {j} :=
  fun _ _ hxy ↦ hxy j (Finset.mem_singleton_self j)

/-- Objective of the `j`-th coordinate-block proximal subproblem:
`uⱼ ↦ ⟪zⱼ, uⱼ⟫_ℝ + A * gBlock j uⱼ + dBlock j uⱼ`. -/
noncomputable def remBlockProxObj {d m : ℕ}
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin m) (zⱼ : EuclideanSpace ℝ (Fin d)) (A : ℝ) (uⱼ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪zⱼ, uⱼ⟫_ℝ + A * gBlock j uⱼ + dBlock j uⱼ

@[grind =]
theorem remBlockProxObj_apply {d m : ℕ} (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin m) (zⱼ : EuclideanSpace ℝ (Fin d)) (A : ℝ) (uⱼ : EuclideanSpace ℝ (Fin d)) :
    remBlockProxObj gBlock dBlock j zⱼ A uⱼ = ⟪zⱼ, uⱼ⟫_ℝ + A * gBlock j uⱼ + dBlock j uⱼ := by
  rfl

/-- Blockwise proximal selector returning a minimizer of `remBlockProxObj gBlock dBlock j zⱼ A`
on `domBlock j` when one exists, and falling back to `blockProj blocks j x₀` otherwise. -/
noncomputable def remBlockProx {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (j : Fin m) (zⱼ : EuclideanSpace ℝ (Fin d)) (A : ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ uⱼ ∈ domBlock j, IsMinOn (remBlockProxObj gBlock dBlock j zⱼ A) (domBlock j) uⱼ
    then Classical.choose h else blockProj blocks j x₀

/-- Whenever a minimizer of `remBlockProxObj` on `domBlock j` exists, `remBlockProx` belongs to
`domBlock j` and minimizes `remBlockProxObj` on `domBlock j`. -/
theorem remBlockProx_mem_and_isMinOn {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    {gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {j : Fin m} {zⱼ : EuclideanSpace ℝ (Fin d)} {A : ℝ}
    (hex : ∃ uⱼ ∈ domBlock j, IsMinOn (remBlockProxObj gBlock dBlock j zⱼ A) (domBlock j) uⱼ) :
    remBlockProx blocks domBlock gBlock dBlock x₀ j zⱼ A ∈ domBlock j ∧
      IsMinOn (remBlockProxObj gBlock dBlock j zⱼ A) (domBlock j)
        (remBlockProx blocks domBlock gBlock dBlock x₀ j zⱼ A) := by
  classical
  rw [remBlockProx, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Under `∀ v ∈ domBlock j, blockProj blocks j v = v`, the output of `remBlockProx` for block `j`
is fixed by `blockProj blocks j`. -/
theorem blockProj_remBlockProx_self {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (j : Fin m) (zⱼ : EuclideanSpace ℝ (Fin d)) (A : ℝ) :
    blockProj blocks j (remBlockProx blocks domBlock gBlock dBlock x₀ j zⱼ A) =
      remBlockProx blocks domBlock gBlock dBlock x₀ j zⱼ A := by
  classical
  by_cases hex : ∃ uⱼ ∈ domBlock j, IsMinOn (remBlockProxObj gBlock dBlock j zⱼ A) (domBlock j) uⱼ
  · exact hdom_proj j _ (remBlockProx_mem_and_isMinOn hex).1
  · rw [remBlockProx, dite_eq_right_of_eq_false (eq_false hex)]
    exact blockProj_idem blocks j x₀

/-- Under a block partition and `hdom_proj`, `remBlockProx` for block `j` has zero projection onto
every distinct block `j' ≠ j`. -/
theorem blockProj_remBlockProx_ne {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {j' j : Fin m} (hne : j' ≠ j)
    (zⱼ : EuclideanSpace ℝ (Fin d)) (A : ℝ) :
    blockProj blocks j' (remBlockProx blocks domBlock gBlock dBlock x₀ j zⱼ A) = 0 := by
  rw [← blockProj_remBlockProx_self hdom_proj gBlock dBlock x₀ j zⱼ A]
  exact blockProj_comp_eq_zero hb hne _

/-- Strict convexity of `remProxObj g ψ x₀ z A` on `domG` whenever `ψ` is `1`-strongly convex on
`domG` with respect to `pNorm` in a dual-norm pair, `g` is convex on `domG`, and `0 ≤ A`. -/
theorem strictConvexOn_remProxObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domG : Set E} {pNorm qNorm g ψ : E → ℝ} {x₀ z : E} {A : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    (hg_conv : ConvexOn ℝ domG g) (hA : 0 ≤ A) :
    StrictConvexOn ℝ domG (remProxObj g ψ x₀ z A) := by
  have hconv_lin : ConvexOn ℝ domG (fun u ↦ ⟪z, u⟫_ℝ - ψ x₀ - fderiv ℝ ψ x₀ (u - x₀)) := by
    let L : E →ₗ[ℝ] ℝ := (innerSL ℝ z).toLinearMap - (fderiv ℝ ψ x₀).toLinearMap
    have hL : ConvexOn ℝ domG (fun u ↦ L u + (fderiv ℝ ψ x₀ x₀ - ψ x₀)) :=
      (L.convexOn hψ_sc.1).add_const _
    refine hL.congr fun u _ ↦ ?_
    simp only [L, LinearMap.sub_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, map_sub]
    ring
  have hlin0 : TauCeti.IsStronglyConvexWrt domG pNorm 0
      (fun u ↦ ⟪z, u⟫_ℝ - ψ x₀ - fderiv ℝ ψ x₀ (u - x₀)) :=
    TauCeti.isStronglyConvexWrt_zero_iff.mpr hconv_lin
  have hg0 : TauCeti.IsStronglyConvexWrt domG pNorm 0 (fun u ↦ A * g u) :=
    TauCeti.isStronglyConvexWrt_zero_iff.mpr (hg_conv.smul hA)
  have htot := (hlin0.add hg0).add hψ_sc
  rw [zero_add, zero_add] at htot
  refine ⟨htot.1, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have hle := htot.2 hx hy ha.le hb.le hab
  have hfeq : ∀ u, (⟪z, u⟫_ℝ - ψ x₀ - fderiv ℝ ψ x₀ (u - x₀)) + A * g u + ψ u =
      remProxObj g ψ x₀ z A u := fun u ↦ by rw [remProxObj_apply, bregmanDivergence_def]; ring
  simp only [hfeq] at hle
  have hp_ne : pNorm (x - y) ≠ 0 := fun h0 ↦
    hne (sub_eq_zero.mp ((Optimization.isDualNormPair_eq_zero_iff_left hd).mp h0))
  have hpos : 0 < a * b * (1 / 2 * pNorm (x - y) ^ 2) :=
    mul_pos (mul_pos ha hb) (mul_pos (by norm_num) (sq_pos_of_ne_zero hp_ne))
  simp only [smul_eq_mul]; linarith

/-- At `z = 0` and `A = 0`, `remProx domG g ψ x₀ 0 0` equals `x₀` whenever `x₀ ∈ domG`, `ψ` is
differentiable at `x₀` and `1`-strongly convex wrt `pNorm`, and `g` is convex on `domG`. -/
theorem remProx_zero_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domG : Set E} {pNorm qNorm g ψ : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ domG) (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    (hψ_diff : DifferentiableAt ℝ ψ x₀) (hg_conv : ConvexOn ℝ domG g) :
    remProx domG g ψ x₀ 0 0 = x₀ := by
  have hmin_x₀ : IsMinOn (remProxObj g ψ x₀ 0 0) domG x₀ := fun u hu ↦ by
    change remProxObj g ψ x₀ 0 0 x₀ ≤ remProxObj g ψ x₀ 0 0 u
    rw [remProxObj_apply, remProxObj_apply, bregmanDivergence_self, bregmanDivergence_def]
    simp only [inner_zero_left, zero_mul, add_zero, zero_add]
    have hsc : StrongConvexOn domG 0 ψ := strongConvexOn_zero.mpr (hψ_sc.convexOn zero_le_one)
    have hle := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc hx₀ hu
      hψ_diff.hasFDerivAt.hasFDerivWithinAt
    linarith
  have hprox := remProx_mem_and_isMinOn ⟨x₀, hx₀, hmin_x₀⟩
  exact (strictConvexOn_remProxObj hd hψ_sc hg_conv le_rfl).eq_of_isMinOn hprox.2 hmin_x₀
    hprox.1 hx₀

/-- Under block separability and `1`-strong convexity of `ψ` on a closed domain `domG`, the `j`-th
block proximal operator `remBlockProx` coincides with `blockProj blocks j (remProx ...)`. -/
theorem remBlockProx_eq_blockProj_remProx {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks)
    {domG : Set (EuclideanSpace ℝ (Fin d))} {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom : ∀ u, u ∈ domG ↔ ∀ j, blockProj blocks j u ∈ domBlock j)
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    {pNorm qNorm g ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : domG.Nonempty) (hclosed : IsClosed domG) (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) (hψ_cont : ContinuousOn ψ domG)
    (hg_conv : ConvexOn ℝ domG g) (hg_lsc : LowerSemicontinuousOn g domG)
    (hg_sep : IsBlockSeparable blocks g gBlock)
    {x₀ z : EuclideanSpace ℝ (Fin d)} {A : ℝ} (hA : 0 ≤ A)
    (hD_sep : ∀ u, bregmanDivergence ψ u x₀ = ∑ j : Fin m, dBlock j (blockProj blocks j u))
    (j : Fin m) :
    remBlockProx blocks domBlock gBlock dBlock x₀ j (blockProj blocks j z) A =
      blockProj blocks j (remProx domG g ψ x₀ z A) := by
  have hex_full := exists_isMinOn_remProxObj_of_closed (x₀ := x₀) (z := z) hne hclosed hd hψ_sc
    hψ_cont hg_conv hg_lsc hA
  have hprox := remProx_mem_and_isMinOn hex_full
  set xStar := remProx domG g ψ x₀ z A
  have hblock_all :=
    (isMinOn_remProxObj_iff_block hb hdom hdom_proj hg_sep hD_sep hprox.1).mp hprox.2
  have hex_j : ∃ uⱼ ∈ domBlock j,
      IsMinOn (remBlockProxObj gBlock dBlock j (blockProj blocks j z) A) (domBlock j) uⱼ :=
    ⟨blockProj blocks j xStar, (hdom xStar).mp hprox.1 j, hblock_all j⟩
  have hbprox := remBlockProx_mem_and_isMinOn (blocks := blocks) (x₀ := x₀) hex_j
  set v := remBlockProx blocks domBlock gBlock dBlock x₀ j (blockProj blocks j z) A
  let y : EuclideanSpace ℝ (Fin d) := xStar - blockProj blocks j xStar + v
  have hy_proj : ∀ j', blockProj blocks j' y =
      if j' = j then v else blockProj blocks j' xStar := by
    intro j'
    simp only [y, map_add, map_sub]
    split_ifs with hj'
    · subst hj'; rw [blockProj_idem, sub_self, zero_add, hdom_proj j' v hbprox.1]
    · rw [blockProj_comp_eq_zero hb hj', sub_zero, ← hdom_proj j v hbprox.1,
        blockProj_comp_eq_zero hb hj', add_zero]
  have hy_mem : y ∈ domG := (hdom y).mpr fun j' ↦ by
    rw [hy_proj j']; split_ifs with hj'
    · subst hj'; exact hbprox.1
    · exact (hdom xStar).mp hprox.1 j'
  have hy_min : IsMinOn (remProxObj g ψ x₀ z A) domG y :=
    (isMinOn_remProxObj_iff_block hb hdom hdom_proj hg_sep hD_sep hy_mem).mpr fun j' ↦ by
      rw [hy_proj j']; split_ifs with hj'
      · subst hj'; exact hbprox.2
      · exact hblock_all j'
  have hy_eq : y = xStar :=
    (strictConvexOn_remProxObj (z := z) hd hψ_sc hg_conv hA).eq_of_isMinOn hy_min hprox.2
      hy_mem hprox.1
  simpa only [hy_proj j, ↓reduceIte] using congrArg (blockProj blocks j) hy_eq

end BlockDependencyAndProx

section RepairedLazyAlgorithm

/-- `O(m + d)`-memory state of the lazy block-coordinate algorithm, maintaining `d`-dimensional
vectors `x`, `z`, `ftilde`, a single-block history slot `(lastPrevIdx, lastPrevBlock)` for the
sole overwritten block of `\widetilde{F}_{k-2}`, per-block catch-up weights `aLast : Fin m → ℝ`,
and cumulative step weight `A`. -/
@[ext]
structure LazyRemState (d m : ℕ) where
  /-- Lazily updated primal coordinate vector. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Lazily updated dual vector. -/
  z : EuclideanSpace ℝ (Fin d)
  /-- Full operator estimator `\widetilde{F}_k` stored as a single `d`-dimensional vector. -/
  ftilde : EuclideanSpace ℝ (Fin d)
  /-- Optional index `j'_{k-1}` of the unique block of `ftilde` overwritten in the previous
  step. -/
  lastPrevIdx : Option (Fin m)
  /-- Saved value `\widetilde{F}_{k-2}^{(j'_{k-1})}` prior to the previous step's overwrite. -/
  lastPrevBlock : EuclideanSpace ℝ (Fin d)
  /-- Cumulative step weight `A` at which each block `j` of `z` was last caught up. -/
  aLast : Fin m → ℝ
  /-- Current cumulative step weight `A_k`. -/
  A : ℝ

/-- Initial `O(m + d)` lazy state at iteration `k = 0`. -/
def lazyRemInit {d : ℕ} (m : ℕ) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) : LazyRemState d m :=
  ⟨x₀, 0, F x₀, none, 0, fun _ ↦ 0, 0⟩

/-- Retrieval of `\widetilde{F}_{k-1, j}` (used as `\widetilde{F}_{(k+1)-2, j}` in step `k + 1`)
from the `O(m + d)` single-slot history buffer. -/
noncomputable def lazyRemPrevEntry {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (st : LazyRemState d m) (j : Fin m) : EuclideanSpace ℝ (Fin d) :=
  if st.lastPrevIdx = some j then st.lastPrevBlock else blockProj blocks j st.ftilde

@[grind =]
theorem lazyRemPrevEntry_apply {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (st : LazyRemState d m) (j : Fin m) :
    lazyRemPrevEntry blocks st j =
      if st.lastPrevIdx = some j then st.lastPrevBlock else blockProj blocks j st.ftilde := by
  rfl

/-- Simultaneous lazy catch-up of all coordinate blocks `j ∈ S` in `st` to cumulative weight
`aTarget`, updating only coordinates belonging to blocks in `S`. -/
noncomputable def lazyCatchUpBlocks {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) (aTarget : ℝ)
    (st : LazyRemState d m) : LazyRemState d m :=
  let zNew := st.z + ∑ j ∈ S, (aTarget - st.aLast j) • blockProj blocks j st.ftilde
  let xNew := st.x + ∑ j ∈ S,
    (remBlockProx blocks domBlock gBlock dBlock x₀ j (blockProj blocks j zNew) aTarget -
      blockProj blocks j st.x)
  { st with x := xNew, z := zNew, aLast := fun j ↦ if j ∈ S then aTarget else st.aLast j }

/-- Full catch-up of all `m` blocks of `st` to its current cumulative weight `st.A`. -/
noncomputable def lazyCatchUpAll {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (st : LazyRemState d m) : LazyRemState d m :=
  lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ Finset.univ st.A st

private lemma blockProj_lazyCatchUpBlocks_z {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin m)) (aTarget : ℝ) (st : LazyRemState d m) (j₀ : Fin m) :
    blockProj blocks j₀ (lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ S aTarget st).z =
      if j₀ ∈ S then
        blockProj blocks j₀ st.z + (aTarget - st.aLast j₀) • blockProj blocks j₀ st.ftilde
      else blockProj blocks j₀ st.z := by
  simp only [lazyCatchUpBlocks, map_add, map_sum, map_smul]
  split_ifs with hj₀
  · rw [Finset.sum_eq_single j₀]
    · rw [blockProj_idem]
    · intro j _ hne; rw [blockProj_comp_eq_zero hb hne.symm, smul_zero]
    · intro hnot; exact absurd hj₀ hnot
  · rw [Finset.sum_eq_zero, add_zero]
    intro j hj
    have hne : j₀ ≠ j := fun heq ↦ hj₀ (heq ▸ hj)
    rw [blockProj_comp_eq_zero hb hne, smul_zero]

private lemma blockProj_lazyCatchUpBlocks_x_mem {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin m)} (aTarget : ℝ) (st : LazyRemState d m) {j₀ : Fin m} (hj₀ : j₀ ∈ S) :
    blockProj blocks j₀ (lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ S aTarget st).x =
      remBlockProx blocks domBlock gBlock dBlock x₀ j₀
        (blockProj blocks j₀ (lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ S aTarget st).z)
        aTarget := by
  let zNew := (lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ S aTarget st).z
  change blockProj blocks j₀
      (st.x + ∑ j ∈ S,
        (remBlockProx blocks domBlock gBlock dBlock x₀ j (blockProj blocks j zNew) aTarget -
          blockProj blocks j st.x)) =
    remBlockProx blocks domBlock gBlock dBlock x₀ j₀ (blockProj blocks j₀ zNew) aTarget
  rw [map_add, map_sum, Finset.sum_eq_single j₀]
  · rw [map_sub, blockProj_remBlockProx_self hdom_proj, blockProj_idem]; abel
  · intro j _ hne
    rw [map_sub, blockProj_remBlockProx_ne hb hdom_proj _ _ _ hne.symm,
      blockProj_comp_eq_zero hb hne.symm, sub_zero]
  · intro hnot; exact absurd hj₀ hnot

private lemma blockProj_lazyCatchUpBlocks_x_notMem {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin m)} (aTarget : ℝ) (st : LazyRemState d m) {j₀ : Fin m} (hj₀ : j₀ ∉ S) :
    blockProj blocks j₀ (lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ S aTarget st).x =
      blockProj blocks j₀ st.x := by
  simp only [lazyCatchUpBlocks, map_add, map_sum, map_sub]
  rw [Finset.sum_eq_zero, add_zero]
  intro j hj
  have hne : j₀ ≠ j := fun heq ↦ hj₀ (heq ▸ hj)
  rw [blockProj_remBlockProx_ne hb hdom_proj _ _ _ hne, blockProj_comp_eq_zero hb hne, sub_zero]

/-- Block evaluation `F^{(j_1)}` computed in iteration `k + 1` after lazily catching up only the
dependency blocks `dep (jSeq (k + 1))` to `st.A`. -/
noncomputable def lazyRemF1 {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (dep : Fin m → Finset (Fin m)) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (jSeq : ℕ → Fin m) (k : ℕ)
    (st : LazyRemState d m) : EuclideanSpace ℝ (Fin d) :=
  let j₁ := jSeq (k + 1)
  blockProj blocks j₁ (F (lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ (dep j₁) st.A st).x)

private noncomputable def lazyRemPreF2State {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (dep : Fin m → Finset (Fin m)) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) (st : LazyRemState d m) : LazyRemState d m :=
  let j₁ := jSeq (k + 1)
  let j₂ := j'Seq (k + 1)
  let aPrev := st.A
  let aCurr := aPrev + a (k + 1)
  let st₁ := lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ (dep j₁) aPrev st
  let f₁ := blockProj blocks j₁ (F st₁.x)
  let zPrevJ1 :=
    blockProj blocks j₁ st₁.z + (aPrev - st₁.aLast j₁) • blockProj blocks j₁ st₁.ftilde
  let fhatJ1 := blockProj blocks j₁ st₁.ftilde +
    (a k / (a (k + 1) * p j₁)) • (f₁ - lazyRemPrevEntry blocks st₁ j₁)
  let zCurrJ1 := zPrevJ1 + a (k + 1) • fhatJ1
  let xCurrJ1 := remBlockProx blocks domBlock gBlock dBlock x₀ j₁ zCurrJ1 aCurr
  let st₂ : LazyRemState d m :=
    { st₁ with
      z := st₁.z - blockProj blocks j₁ st₁.z + zCurrJ1
      x := st₁.x - blockProj blocks j₁ st₁.x + xCurrJ1
      aLast := Function.update st₁.aLast j₁ aCurr }
  lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ ((dep j₂).erase j₁) aCurr st₂

/-- Block evaluation `F^{(j_2)}` computed in iteration `k + 1` using only lazily caught-up blocks
in `insert (jSeq (k + 1)) (dep (j'Seq (k + 1)))`. -/
noncomputable def lazyRemF2 {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (dep : Fin m → Finset (Fin m)) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) (st : LazyRemState d m) : EuclideanSpace ℝ (Fin d) :=
  blockProj blocks (j'Seq (k + 1))
    (F (lazyRemPreF2State blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k st).x)

/-- Single iteration `k + 1` (`k : ℕ`) of the repaired `O(m + d)`-memory lazy block-coordinate
algorithm. -/
noncomputable def lazyRemStep {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (dep : Fin m → Finset (Fin m)) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) (st : LazyRemState d m) : LazyRemState d m :=
  let j₂ := j'Seq (k + 1)
  let aCurr := st.A + a (k + 1)
  let st₃ := lazyRemPreF2State blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k st
  let f₂ := blockProj blocks j₂ (F st₃.x)
  let oldJ2 := blockProj blocks j₂ st₃.ftilde
  { x := st₃.x
    z := st₃.z + (aCurr - st₃.aLast j₂) • oldJ2
    ftilde := st₃.ftilde - oldJ2 + f₂
    lastPrevIdx := some j₂
    lastPrevBlock := oldJ2
    aLast := Function.update st₃.aLast j₂ aCurr
    A := aCurr }

/-- `k`-step trajectory of the repaired `O(m + d)`-memory lazy block-coordinate algorithm. -/
noncomputable def lazyRemIter {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (dep : Fin m → Finset (Fin m)) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) : ℕ → LazyRemState d m
  | 0 => lazyRemInit m F x₀
  | k + 1 =>
    lazyRemStep blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k
      (lazyRemIter blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k)

@[simp, grind =]
theorem lazyRemIter_zero {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (dep : Fin m → Finset (Fin m)) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) :
    lazyRemIter blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq 0 = lazyRemInit m F x₀ := by
  rfl

@[simp, grind =]
theorem lazyRemIter_succ {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (dep : Fin m → Finset (Fin m)) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (k : ℕ) :
    lazyRemIter blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq (k + 1) =
      lazyRemStep blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k
        (lazyRemIter blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k) := by
  rfl

/-- Sampled-subset ergodic average `\bar{x}_{\mathcal{S}_K}` accumulated iteratively over
`k = 1, …, K` from full caught-up lazy iterates whenever `k ∈ S_K`. -/
noncomputable def lazyRemSubsetAvg {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (dep : Fin m → Finset (Fin m)) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (S_K : Finset ℕ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | k + 1 =>
    let prev := lazyRemSubsetAvg blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq S_K k
    if k + 1 ∈ S_K then
      let stNext := lazyRemIter blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq (k + 1)
      prev + (S_K.card : ℝ)⁻¹ • (lazyCatchUpAll blocks domBlock gBlock dBlock x₀ stNext).x
    else prev

@[simp, grind =]
theorem lazyRemSubsetAvg_zero {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (dep : Fin m → Finset (Fin m)) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (S_K : Finset ℕ) :
    lazyRemSubsetAvg blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq S_K 0 = 0 := by
  rfl

@[simp, grind =]
theorem lazyRemSubsetAvg_succ {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (dep : Fin m → Finset (Fin m)) (domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (jSeq j'Seq : ℕ → Fin m) (S_K : Finset ℕ) (k : ℕ) :
    lazyRemSubsetAvg blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq S_K (k + 1) =
      if k + 1 ∈ S_K then
        lazyRemSubsetAvg blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq S_K k +
          (S_K.card : ℝ)⁻¹ •
            (lazyCatchUpAll blocks domBlock gBlock dBlock x₀
              (lazyRemIter blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq (k + 1))).x
      else lazyRemSubsetAvg blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq S_K k := by
  rfl

private lemma blockProj_remFtildeEntryDet_self_and_ne {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) (domG : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (n : ℕ) (j : Fin m) :
    let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
    blockProj blocks j (remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq n j) =
        remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq n j ∧
      ∀ j₀, j₀ ≠ j →
        blockProj blocks j (remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq n j₀) = 0 := by
  intro Fcomp
  induction n with
  | zero =>
    rw [remFtildeEntryDet_zero]
    refine ⟨blockProj_idem blocks j _, fun j₀ hne ↦ ?_⟩
    rw [remFtildeEntryDet_zero]; exact blockProj_comp_eq_zero hb hne.symm _
  | succ n ih =>
    refine ⟨?_, fun j₀ hne ↦ ?_⟩
    · rw [remFtildeEntryDet_succ]; split_ifs
      · exact blockProj_idem blocks j _
      · exact ih.1
    · rw [remFtildeEntryDet_succ]; split_ifs
      · exact blockProj_comp_eq_zero hb hne.symm _
      · exact ih.2 j₀ hne

private lemma blockProj_remFtildeDet_eq_entry {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) (domG : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m) (n : ℕ) (j : Fin m) :
    let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
    blockProj blocks j (remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq n) =
      remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq n j := by
  intro Fcomp
  have hmem := blockProj_remFtildeEntryDet_self_and_ne hb domG F g ψ x₀ p a jSeq j'Seq n j
  rw [remFtildeDet_apply, map_sum, Finset.sum_eq_single j]
  · exact hmem.1
  · intro j₀ _ hne; exact hmem.2 j₀ hne
  · intro hj; exact absurd (Finset.mem_univ j) hj

private def lazyInv {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (domG : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m)
    (k : ℕ) (st : LazyRemState d m) : Prop :=
  let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
  st.A = remA a k ∧
    (∀ j, blockProj blocks j st.ftilde =
      remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq k j) ∧
    (∀ j, lazyRemPrevEntry blocks st j =
      remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k - 1) j) ∧
    (∀ j, blockProj blocks j st.z + (remA a k - st.aLast j) • blockProj blocks j st.ftilde =
      blockProj blocks j (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k))

private lemma lazyRemStep_props {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) {dep : Fin m → Finset (Fin m)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdep : ∀ j, DependsOnBlocks blocks (fun x ↦ blockProj blocks j (F x)) (dep j))
    {domG : Set (EuclideanSpace ℝ (Fin d))} {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    {g ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (p : Fin m → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin m)
    (hprox_eq : ∀ n j, remBlockProx blocks domBlock gBlock dBlock x₀ j
      (blockProj blocks j (remZDet domG (fun j' x ↦ blockProj blocks j' (F x))
        g ψ x₀ p a jSeq j'Seq n)) (remA a n) =
      blockProj blocks j (remXDet domG (fun j' x ↦ blockProj blocks j' (F x))
        g ψ x₀ p a jSeq j'Seq n))
    (k : ℕ) (st : LazyRemState d m)
    (hinv : lazyInv blocks domG F g ψ x₀ p a jSeq j'Seq k st) :
    let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
    lazyRemF1 blocks dep domBlock F gBlock dBlock x₀ jSeq k st =
        Fcomp (jSeq (k + 1)) (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) ∧
      lazyRemF2 blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k st =
        Fcomp (j'Seq (k + 1)) (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) ∧
      lazyInv blocks domG F g ψ x₀ p a jSeq j'Seq (k + 1)
        (lazyRemStep blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k st) := by
  intro Fcomp
  rcases hinv with ⟨hA, hft, hprev, hz⟩
  set j₁ := jSeq (k + 1)
  set j₂ := j'Seq (k + 1)
  set aPrev := st.A
  set aCurr := aPrev + a (k + 1)
  have haCurr : aCurr = remA a (k + 1) := by rw [remA_succ, ← hA]
  set st₁ := lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ (dep j₁) aPrev st
  have hst₁_x_dep : ∀ j ∈ dep j₁,
      blockProj blocks j st₁.x =
        blockProj blocks j (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) := fun j hj ↦ by
    rw [blockProj_lazyCatchUpBlocks_x_mem hb hdom_proj _ _ _ _ _ hj,
      blockProj_lazyCatchUpBlocks_z hb, ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      hA, hz j, hprox_eq k j]
  have hf₁_eq : blockProj blocks j₁ (F st₁.x) =
      Fcomp j₁ (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) :=
    dependsOnBlocks_iff.mp (hdep j₁) _ _ hst₁_x_dep
  have hst₁_z : ∀ j, blockProj blocks j st₁.z +
      (remA a k - st₁.aLast j) • blockProj blocks j st.ftilde =
      blockProj blocks j (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) := fun j ↦ by
    rw [blockProj_lazyCatchUpBlocks_z hb]
    by_cases hj : j ∈ dep j₁
    · simp only [st₁, lazyCatchUpBlocks, hj, ↓reduceIte, hA, sub_self, zero_smul, add_zero]
      exact hz j
    · simp only [st₁, lazyCatchUpBlocks, hj, ↓reduceIte]; exact hz j
  set zPrevJ1 :=
    blockProj blocks j₁ st₁.z + (aPrev - st₁.aLast j₁) • blockProj blocks j₁ st₁.ftilde
  have hzPrevJ1 : zPrevJ1 =
      blockProj blocks j₁ (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) := by
    dsimp only [zPrevJ1]
    rw [show st₁.ftilde = st.ftilde from rfl, hA]
    exact hst₁_z j₁
  set fhatJ1 := blockProj blocks j₁ st₁.ftilde +
    (a k / (a (k + 1) * p j₁)) • (blockProj blocks j₁ (F st₁.x) - lazyRemPrevEntry blocks st₁ j₁)
  have hfhat_j1 : fhatJ1 =
      blockProj blocks j₁ (remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) := by
    rw [remFhatDet_succ, map_add, map_smul, map_sub,
      blockProj_remFtildeDet_eq_entry hb domG F g ψ x₀ p a jSeq j'Seq k j₁,
      (blockProj_remFtildeEntryDet_self_and_ne hb domG F g ψ x₀ p a jSeq j'Seq (k - 1) j₁).1]
    dsimp only [fhatJ1]
    rw [show st₁.ftilde = st.ftilde from rfl, hft j₁, hf₁_eq,
      show lazyRemPrevEntry blocks st₁ j₁ = lazyRemPrevEntry blocks st j₁ from rfl,
      hprev j₁, blockProj_idem]
  set zCurrJ1 := zPrevJ1 + a (k + 1) • fhatJ1
  have hzCurrJ1 : zCurrJ1 =
      blockProj blocks j₁ (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) := by
    rw [remZDet_succ, map_add, map_smul, ← hzPrevJ1, ← hfhat_j1]
  set xCurrJ1 := remBlockProx blocks domBlock gBlock dBlock x₀ j₁ zCurrJ1 aCurr
  have hxCurrJ1 : xCurrJ1 =
      blockProj blocks j₁ (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) := by
    dsimp only [xCurrJ1]; rw [hzCurrJ1, haCurr, hprox_eq (k + 1) j₁]
  set st₂ : LazyRemState d m :=
    { st₁ with
      z := st₁.z - blockProj blocks j₁ st₁.z + zCurrJ1
      x := st₁.x - blockProj blocks j₁ st₁.x + xCurrJ1
      aLast := Function.update st₁.aLast j₁ aCurr }
  have hst₂_z : ∀ j, blockProj blocks j st₂.z +
      (aCurr - st₂.aLast j) • blockProj blocks j st.ftilde =
      blockProj blocks j (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) := by
    intro j
    by_cases hj : j = j₁
    · subst hj
      simp only [st₂, map_add, map_sub, blockProj_idem, sub_self, zero_add, hzCurrJ1,
        Function.update_self, zero_smul, add_zero]
    · have hproj_z : blockProj blocks j st₂.z = blockProj blocks j st₁.z := by
        simp only [st₂, map_add, map_sub, blockProj_comp_eq_zero hb hj, sub_zero, hzCurrJ1,
          add_zero]
      have hal : st₂.aLast j = st₁.aLast j := Function.update_of_ne hj _ _
      have hproj_hat :
          blockProj blocks j (remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) =
            blockProj blocks j st.ftilde := by
        rw [remFhatDet_succ, map_add, map_smul, map_sub,
          blockProj_remFtildeDet_eq_entry hb domG F g ψ x₀ p a jSeq j'Seq k j, hft j,
          blockProj_comp_eq_zero hb hj,
          (blockProj_remFtildeEntryDet_self_and_ne hb domG F g ψ x₀ p a jSeq j'Seq (k - 1) j).2
            j₁ (Ne.symm hj),
          sub_zero, smul_zero, add_zero]
      rw [hproj_z, hal, remZDet_succ, map_add, map_smul, hproj_hat, ← hst₁_z j, haCurr, remA_succ]
      module
  set st₃ := lazyCatchUpBlocks blocks domBlock gBlock dBlock x₀ ((dep j₂).erase j₁) aCurr st₂
  have hst₃_eq : st₃ =
      lazyRemPreF2State blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k st := rfl
  have hst₃_z : ∀ j, blockProj blocks j st₃.z +
      (aCurr - st₃.aLast j) • blockProj blocks j st.ftilde =
      blockProj blocks j (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) := fun j ↦ by
    rw [blockProj_lazyCatchUpBlocks_z hb]
    by_cases hj : j ∈ (dep j₂).erase j₁
    · simp only [st₃, lazyCatchUpBlocks, hj, ↓reduceIte, sub_self, zero_smul, add_zero]
      exact hst₂_z j
    · simp only [st₃, lazyCatchUpBlocks, hj, ↓reduceIte]; exact hst₂_z j
  have hst₃_x_dep : ∀ j ∈ dep j₂,
      blockProj blocks j st₃.x =
        blockProj blocks j (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) := by
    intro j hj
    by_cases hj1 : j = j₁
    · rw [hj1, blockProj_lazyCatchUpBlocks_x_notMem hb hdom_proj _ _ _ _ _
        (Finset.notMem_erase j₁ _)]
      simp only [st₂, map_add, map_sub, blockProj_idem, sub_self, zero_add, hxCurrJ1]
    · have hmem : j ∈ (dep j₂).erase j₁ := Finset.mem_erase.mpr ⟨hj1, hj⟩
      rw [blockProj_lazyCatchUpBlocks_x_mem hb hdom_proj _ _ _ _ _ hmem,
        blockProj_lazyCatchUpBlocks_z hb, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      rw [show st₂.ftilde = st.ftilde from rfl, hst₂_z j, haCurr, hprox_eq (k + 1) j]
  have hf₂_eq : blockProj blocks j₂ (F st₃.x) =
      Fcomp j₂ (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) :=
    dependsOnBlocks_iff.mp (hdep j₂) _ _ hst₃_x_dep
  refine ⟨hf₁_eq, hf₂_eq, haCurr, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · change blockProj blocks j (st.ftilde - blockProj blocks j₂ st.ftilde +
        blockProj blocks j₂ (F st₃.x)) =
      remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1) j
    rw [map_add, map_sub, hf₂_eq, remFtildeEntryDet_succ]
    change _ = if j₂ = j then _ else _
    split_ifs with hj
    · rw [← hj, blockProj_idem, sub_self, zero_add, blockProj_idem]
    · rw [blockProj_comp_eq_zero hb (Ne.symm hj), sub_zero,
        blockProj_comp_eq_zero hb (Ne.symm hj), add_zero, hft j]
  · rw [Nat.add_sub_cancel]
    change (if (some j₂ : Option (Fin m)) = some j then blockProj blocks j₂ st.ftilde
        else blockProj blocks j (st.ftilde - blockProj blocks j₂ st.ftilde +
          blockProj blocks j₂ (F st₃.x))) =
      remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq k j
    by_cases hj : j₂ = j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (congrArg some hj) h, hj, hft j]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Option.some.inj h) hj,
        map_add, map_sub, blockProj_comp_eq_zero hb (Ne.symm hj), sub_zero, hf₂_eq,
        blockProj_comp_eq_zero hb (Ne.symm hj), add_zero, hft j]
  · rw [← haCurr]
    change blockProj blocks j (st₃.z + (aCurr - st₃.aLast j₂) • blockProj blocks j₂ st.ftilde) +
        (aCurr - Function.update st₃.aLast j₂ aCurr j) •
          blockProj blocks j (st.ftilde - blockProj blocks j₂ st.ftilde +
            blockProj blocks j₂ (F st₃.x)) =
      blockProj blocks j (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1))
    by_cases hj : j = j₂
    · rw [hj, Function.update_self, sub_self, zero_smul, add_zero,
        map_add, map_smul, blockProj_idem]
      exact hst₃_z j₂
    · rw [Function.update_of_ne hj, map_add, map_smul,
        blockProj_comp_eq_zero hb hj, smul_zero, add_zero,
        map_add, map_sub, blockProj_comp_eq_zero hb hj, sub_zero, hf₂_eq,
        blockProj_comp_eq_zero hb hj, add_zero]
      exact hst₃_z j

/-- **Exact iterate-for-iterate equivalence of the lazy BCM implementation with REM**: under a
block partition `blocks`, coordinate-block dependencies `dep`, block-separable closed domain
`domG`, regularizer `g`, and Bregman divergence `D_ψ(·, x₀)` with `ψ` `1`-strongly convex wrt
`pNorm` and differentiable at `x₀ ∈ domG`, at every step `k : ℕ`:
1. `st.A = remA a k`,
2. catching up any block `j` of `st.z` yields `blockProj blocks j (remZDet ... k)`,
3. full catch-up `lazyCatchUpAll` recovers `remZDet ... k` and `remXDet ... k` identically,
4. `blockProj blocks j st.ftilde = remFtildeEntryDet ... k j` and
   `st.ftilde = remFtildeDet ... k`,
5. the sparse lazy evaluations `lazyRemF1` and `lazyRemF2` inside step `k + 1` equal
   `Fcomp (jSeq (k + 1)) (remXDet ... k)` and `Fcomp (j'Seq (k + 1)) (remXDet ... (k + 1))`. -/
theorem lazyRem_equiv_remDet {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) {dep : Fin m → Finset (Fin m)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdep : ∀ j, DependsOnBlocks blocks (fun x ↦ blockProj blocks j (F x)) (dep j))
    {domG : Set (EuclideanSpace ℝ (Fin d))} {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom : ∀ u, u ∈ domG ↔ ∀ j, blockProj blocks j u ∈ domBlock j)
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    {pNorm qNorm g ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ domG) (hclosed : IsClosed domG)
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) (hψ_cont : ContinuousOn ψ domG)
    (hψ_diff : DifferentiableAt ℝ ψ x₀)
    (hg_conv : ConvexOn ℝ domG g) (hg_lsc : LowerSemicontinuousOn g domG)
    (hg_sep : IsBlockSeparable blocks g gBlock)
    (hD_sep : ∀ u, bregmanDivergence ψ u x₀ = ∑ j : Fin m, dBlock j (blockProj blocks j u))
    (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (jSeq j'Seq : ℕ → Fin m) (k : ℕ) :
    let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
    let st := lazyRemIter blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k
    let stFull := lazyCatchUpAll blocks domBlock gBlock dBlock x₀ st
    st.A = remA a k ∧
      (∀ j, blockProj blocks j st.z + (remA a k - st.aLast j) • blockProj blocks j st.ftilde =
        blockProj blocks j (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k)) ∧
      stFull.z = remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k ∧
      stFull.x = remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k ∧
      (∀ j, blockProj blocks j st.ftilde =
        remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq j'Seq k j) ∧
      st.ftilde = remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq k ∧
      lazyRemF1 blocks dep domBlock F gBlock dBlock x₀ jSeq k st =
        Fcomp (jSeq (k + 1)) (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) ∧
      lazyRemF2 blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq k st =
        Fcomp (j'Seq (k + 1)) (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq (k + 1)) := by
  intro Fcomp st stFull
  have hprox_eq : ∀ n j, remBlockProx blocks domBlock gBlock dBlock x₀ j
      (blockProj blocks j (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq n)) (remA a n) =
      blockProj blocks j (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq n) := fun n j ↦ by
    rw [remBlockProx_eq_blockProj_remProx hb hdom hdom_proj ⟨x₀, hx₀⟩ hclosed hd hψ_sc
      hψ_cont hg_conv hg_lsc hg_sep (remA_nonneg ha_nn n) hD_sep j]
    cases n with
    | zero =>
      rw [remZDet_zero, remA_zero, remXDet_zero, remProx_zero_eq hx₀ hd hψ_sc hψ_diff hg_conv]
    | succ n => rw [remXDet_succ]
  have hinv_all : ∀ n, lazyInv blocks domG F g ψ x₀ p a jSeq j'Seq n
      (lazyRemIter blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq n) := by
    intro n; induction n with
    | zero => simp [lazyInv, lazyRemInit, lazyRemPrevEntry_apply]
    | succ n ihn =>
      rw [lazyRemIter_succ]
      exact (lazyRemStep_props hb hdep hdom_proj p a jSeq j'Seq hprox_eq n _ ihn).2.2
  have hinv := hinv_all k
  have hstep := lazyRemStep_props hb hdep hdom_proj p a jSeq j'Seq hprox_eq k st hinv
  rcases hinv with ⟨hA, hft, _, hz⟩
  have hfull_z : stFull.z = remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k := by
    rw [← sum_blockProj hb stFull.z,
      ← sum_blockProj hb (remZDet domG Fcomp g ψ x₀ p a jSeq j'Seq k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [stFull, lazyCatchUpAll]
    rw [blockProj_lazyCatchUpBlocks_z hb,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h, hA, hz j]
  have hfull_x : stFull.x = remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k := by
    rw [← sum_blockProj hb stFull.x,
      ← sum_blockProj hb (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [stFull, lazyCatchUpAll]
    rw [blockProj_lazyCatchUpBlocks_x_mem hb hdom_proj _ _ _ _ _ (Finset.mem_univ j),
      blockProj_lazyCatchUpBlocks_z hb,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h, hA, hz j, hprox_eq k j]
  have hft_sum : st.ftilde = remFtildeDet domG Fcomp g ψ x₀ p a jSeq j'Seq k := by
    rw [← sum_blockProj hb st.ftilde, remFtildeDet_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hft j
  exact ⟨hA, hz, hfull_z, hfull_x, hft, hft_sum, hstep.1, hstep.2.1⟩

/-- Exact equivalence of the lazy sampled-subset ergodic average `lazyRemSubsetAvg` with the
uniform average of `remXDet` over `(Finset.Icc 1 K).filter (· ∈ S_K)` (and over `S_K` itself when
`S_K ⊆ Finset.Icc 1 K`). -/
theorem lazyRemSubsetAvg_eq_sum_remXDet {d m : ℕ} {blocks : Fin m → Finset (Fin d)}
    (hb : IsBlockPartition blocks) {dep : Fin m → Finset (Fin m)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdep : ∀ j, DependsOnBlocks blocks (fun x ↦ blockProj blocks j (F x)) (dep j))
    {domG : Set (EuclideanSpace ℝ (Fin d))} {domBlock : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hdom : ∀ u, u ∈ domG ↔ ∀ j, blockProj blocks j u ∈ domBlock j)
    (hdom_proj : ∀ j (v : EuclideanSpace ℝ (Fin d)), v ∈ domBlock j → blockProj blocks j v = v)
    {pNorm qNorm g ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gBlock dBlock : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ domG) (hclosed : IsClosed domG)
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) (hψ_cont : ContinuousOn ψ domG)
    (hψ_diff : DifferentiableAt ℝ ψ x₀)
    (hg_conv : ConvexOn ℝ domG g) (hg_lsc : LowerSemicontinuousOn g domG)
    (hg_sep : IsBlockSeparable blocks g gBlock)
    (hD_sep : ∀ u, bregmanDivergence ψ u x₀ = ∑ j : Fin m, dBlock j (blockProj blocks j u))
    (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i)
    (jSeq j'Seq : ℕ → Fin m) (S_K : Finset ℕ) (K : ℕ) :
    let Fcomp := fun j' x ↦ blockProj blocks j' (F x)
    lazyRemSubsetAvg blocks dep domBlock F gBlock dBlock x₀ p a jSeq j'Seq S_K K =
      (S_K.card : ℝ)⁻¹ •
        ∑ i ∈ (Finset.Icc 1 K).filter (· ∈ S_K),
          remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq i := by
  intro Fcomp
  induction K with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ (Finset.Icc 1 k).filter (· ∈ S_K) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [lazyRemSubsetAvg_succ, ih, hsplit, Finset.filter_insert]
    split_ifs with hk
    · have heq := (lazyRem_equiv_remDet hb hdep hdom hdom_proj hx₀ hclosed hd hψ_sc hψ_cont
        hψ_diff hg_conv hg_lsc hg_sep hD_sep p ha_nn jSeq j'Seq (k + 1)).2.2.2.1
      rw [Finset.sum_insert hnot, smul_add, heq, add_comm]
    · rfl

end RepairedLazyAlgorithm

section PseudocodeDiscrepancyCounterexamples

private def twoCoordBlocks : Fin 2 → Finset (Fin 2) := ![{0}, {1}]

private lemma isBlockPartition_twoCoordBlocks : IsBlockPartition twoCoordBlocks := by
  refine isBlockPartition_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [twoCoordBlocks]
  · fin_cases i
    · exact ⟨0, by simp [twoCoordBlocks]⟩
    · exact ⟨1, by simp [twoCoordBlocks]⟩

private noncomputable def euclidHalfSq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2

private lemma isStronglyConvexWrt_euclidHalfSq (d : ℕ) :
    TauCeti.IsStronglyConvexWrt (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
      norm 1 euclidHalfSq := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have halg : ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    calc
      (a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2 =
          a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 -
            a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by ring
      _ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by
        rw [hab, mul_one, mul_one]
  dsimp only [euclidHalfSq]
  rw [halg]; linarith

private lemma remProx_univ_zero_euclidHalfSq {d : ℕ}
    (x₀ z : EuclideanSpace ℝ (Fin d)) (A : ℝ) :
    remProx Set.univ 0 (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) x₀ z A = x₀ - z := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  have hident : ∀ u : EuclideanSpace ℝ (Fin d),
      remProxObj 0 ψ x₀ z A u =
        (1 / 2 : ℝ) * ‖u - (x₀ - z)‖ ^ 2 + (⟪z, x₀⟫_ℝ - (1 / 2 : ℝ) * ‖z‖ ^ 2) := fun u ↦ by
    rw [remProxObj_apply, show bregmanDivergence ψ u x₀ = (1 / 2 : ℝ) * ‖u - x₀‖ ^ 2
      from bregmanDivergence_half_norm_sq u x₀,
      show u - (x₀ - z) = (u - x₀) + z by abel, norm_add_sq_real]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    linarith [inner_sub_right (𝕜 := ℝ) z u x₀, real_inner_comm (u - x₀) z]
  have hmin : IsMinOn (remProxObj 0 ψ x₀ z A) Set.univ (x₀ - z) := fun u _ ↦ by
    change remProxObj 0 ψ x₀ z A (x₀ - z) ≤ remProxObj 0 ψ x₀ z A u
    rw [hident (x₀ - z), hident u, sub_self, norm_zero]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖u - (x₀ - z)‖ ^ 2 := by positivity
    linarith
  have hprox := remProx_mem_and_isMinOn ⟨x₀ - z, Set.mem_univ _, hmin⟩
  set w := remProx Set.univ 0 ψ x₀ z A
  have hle : remProxObj 0 ψ x₀ z A w ≤ remProxObj 0 ψ x₀ z A (x₀ - z) :=
    hprox.2 (Set.mem_univ _)
  rw [hident w, hident (x₀ - z), sub_self, norm_zero] at hle
  have hnorm0 : ‖w - (x₀ - z)‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `lazyRem_equiv_remDet` using the sparse
off-diagonal skew-symmetric game operator `F(x₀, x₁) = (x₁, -x₀)` (where `dep 0 = {1}` and
`dep 1 = {0}` are proper subsets of `Finset.univ` with `j ∉ dep j`). -/
theorem exists_lazyRem_sparse_game_witness :
    ∃ (blocks : Fin 2 → Finset (Fin 2)) (dep : Fin 2 → Finset (Fin 2))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (domBlock : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (dBlock : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsBlockPartition blocks ∧
      (∀ j, dep j ≠ Finset.univ ∧ j ∉ dep j) ∧
      (∀ j, DependsOnBlocks blocks (fun x ↦ blockProj blocks j (F x)) (dep j)) ∧
      GameTheory.IsMonotoneOperatorOn Set.univ F ∧
      x₀ ≠ 0 ∧
      ∀ (p : Fin 2 → ℝ) (a : ℕ → ℝ), (∀ i, 0 ≤ a i) → ∀ (jSeq j'Seq : ℕ → Fin 2) (k : ℕ),
        (lazyCatchUpAll blocks domBlock (fun _ _ ↦ 0) dBlock x₀
          (lazyRemIter blocks dep domBlock F (fun _ _ ↦ 0) dBlock x₀ p a jSeq j'Seq k)).x =
          remXDet Set.univ (fun j x ↦ blockProj blocks j (F x))
            0 (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) x₀ p a jSeq j'Seq k := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 1, -x 0]
  let dep : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
  let domBlock : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ { v | blockProj twoCoordBlocks j v = v }
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let dBlock : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun j uⱼ ↦ (1 / 2 : ℝ) * ‖uⱼ - blockProj twoCoordBlocks j x₀‖ ^ 2
  have hdep_F : ∀ j, DependsOnBlocks twoCoordBlocks
      (fun x ↦ blockProj twoCoordBlocks j (F x)) (dep j) := by
    intro j x y hxy
    fin_cases j
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hxy 1 (by simp [dep]))
      simp only [blockProj_apply, twoCoordBlocks, Matrix.cons_val_one, Matrix.cons_val_zero,
        Finset.mem_singleton, ↓reduceIte] at h1
      ext i; fin_cases i
      · simp [blockProj_apply, twoCoordBlocks, F, h1]
      · simp [twoCoordBlocks]
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hxy 0 (by simp [dep]))
      simp only [blockProj_apply, twoCoordBlocks, Matrix.cons_val_zero, Finset.mem_singleton,
        ↓reduceIte] at h0
      ext i; fin_cases i
      · simp [twoCoordBlocks]
      · simp [twoCoordBlocks, F, h0]
  refine ⟨twoCoordBlocks, dep, F, domBlock, dBlock, x₀,
    isBlockPartition_twoCoordBlocks, ?_, hdep_F, ?_, ?_, ?_⟩
  · intro j; fin_cases j
    · refine ⟨fun h ↦ ?_, by simp [dep]⟩
      have h0 : (0 : Fin 2) ∈ dep 0 := h ▸ Finset.mem_univ 0
      simp [dep] at h0
    · refine ⟨fun h ↦ ?_, by simp [dep]⟩
      have h1 : (1 : Fin 2) ∈ dep 1 := h ▸ Finset.mem_univ 1
      simp [dep] at h1
  · intro x _ y _
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fin.sum_univ_two, F, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  · intro hx0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx0
    simp [x₀] at h
  · intro p a ha_nn jSeq j'Seq k
    have hdom : ∀ u, u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ↔
        ∀ j, blockProj twoCoordBlocks j u ∈ domBlock j :=
      fun u ↦ ⟨fun _ j ↦ blockProj_idem twoCoordBlocks j u, fun _ ↦ trivial⟩
    have hD_sep : ∀ u, bregmanDivergence euclidHalfSq u x₀ =
        ∑ j : Fin 2, dBlock j (blockProj twoCoordBlocks j u) := fun u ↦ by
      rw [show bregmanDivergence euclidHalfSq u x₀ = (1 / 2 : ℝ) * ‖u - x₀‖ ^ 2 from
        bregmanDivergence_half_norm_sq u x₀]
      simp only [dBlock, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        WithLp.ofLp_sub, Pi.sub_apply, blockProj_apply, twoCoordBlocks,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton]
      norm_num; ring
    have hg_sep : IsBlockSeparable twoCoordBlocks (0 : EuclideanSpace ℝ (Fin 2) → ℝ)
        (fun _ _ ↦ 0) := isBlockSeparable_iff.mpr fun _ ↦ by simp
    exact (lazyRem_equiv_remDet isBlockPartition_twoCoordBlocks hdep_F hdom (fun _ _ hv ↦ hv)
      (Set.mem_univ x₀) isClosed_univ TauCeti.isDualNormPair_norm
      (isStronglyConvexWrt_euclidHalfSq 2)
      ((continuous_const.mul (continuous_norm.pow 2)).continuousOn)
      (hasFDerivAt_half_norm_sq x₀).differentiableAt (convexOn_const 0 convex_univ)
      lowerSemicontinuousOn_const hg_sep hD_sep p ha_nn jSeq j'Seq k).2.2.2.1

/-- **Counterexample to literal `a ← 0` step-size initialization when `γ ≠ 0`**: any sequences
`(a, A)` initialized at `a 0 = 0, A 0 = 0` and obeying
`a (k + 1) = min (√(1 + qMin / 5) * a k) ((A k * γ + 1) / (10 * Lval))` and
`A (k + 1) = a (k + 1) + A k` with `0 < Lval` satisfy `a k = 0` and `A k = 0` for all `k : ℕ`,
stalling `remZDet` at `0` and `remXDet` at `x₀ ≠ xStar` on a `1`-strongly monotone Euclidean
VI. -/
theorem exists_lazy_stepSize_init_zero_bug :
    (∀ (γ Lval qMin : ℝ) (a A : ℕ → ℝ), 0 < Lval → a 0 = 0 → A 0 = 0 →
      (∀ k, a (k + 1) = min (Real.sqrt (1 + qMin / 5) * a k) ((A k * γ + 1) / (10 * Lval)) ∧
        A (k + 1) = a (k + 1) + A k) →
      ∀ k : ℕ, a k = 0 ∧ A k = 0) ∧
    ∃ (blocks : Fin 2 → Finset (Fin 2))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ xStar : EuclideanSpace ℝ (Fin 2)) (aLit ALit : ℕ → ℝ),
      IsBlockPartition blocks ∧
      aLit 0 = 0 ∧ ALit 0 = 0 ∧
      (∀ k, aLit (k + 1) = min (Real.sqrt (1 + (1 / 2 : ℝ) / 5) * aLit k)
          ((ALit k * 1 + 1) / (10 * 1)) ∧
        ALit (k + 1) = aLit (k + 1) + ALit k) ∧
      IsMintyGMVISol Set.univ F 0 xStar ∧
      x₀ ≠ xStar ∧
      ∀ (p : Fin 2 → ℝ) (jSeq j'Seq : ℕ → Fin 2) (k : ℕ),
        remZDet Set.univ (fun j x ↦ blockProj blocks j (F x))
            0 (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) x₀ p aLit jSeq j'Seq k = 0 ∧
          remXDet Set.univ (fun j x ↦ blockProj blocks j (F x))
            0 (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) x₀ p aLit jSeq j'Seq k = x₀ := by
  have hzero : ∀ (γ Lval qMin : ℝ) (a A : ℕ → ℝ), 0 < Lval → a 0 = 0 → A 0 = 0 →
      (∀ k, a (k + 1) = min (Real.sqrt (1 + qMin / 5) * a k) ((A k * γ + 1) / (10 * Lval)) ∧
        A (k + 1) = a (k + 1) + A k) → ∀ k : ℕ, a k = 0 ∧ A k = 0 := by
    intro γ Lval qMin a A hL ha0 hA0 hrec k
    induction k with
    | zero => exact ⟨ha0, hA0⟩
    | succ k ih =>
      obtain ⟨hak, hAk⟩ := hrec k
      have hpos : 0 ≤ ((0 : ℝ) * γ + 1) / (10 * Lval) := by
        rw [zero_mul, zero_add]; positivity
      have ha_next : a (k + 1) = 0 := by rw [hak, ih.1, ih.2, mul_zero, min_eq_left hpos]
      exact ⟨ha_next, by rw [hAk, ha_next, ih.2, add_zero]⟩
  refine ⟨hzero, twoCoordBlocks, id, WithLp.toLp 2 ![1, 1], 0, fun _ ↦ 0, fun _ ↦ 0,
    isBlockPartition_twoCoordBlocks, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro k
    have hpos : (0 : ℝ) ≤ (0 * 1 + 1) / (10 * 1) := by norm_num
    exact ⟨by rw [mul_zero, min_eq_left hpos], by norm_num⟩
  · exact isMintyGMVISol_iff.mpr ⟨Set.mem_univ _, fun x _ ↦ by simp⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  · intro p jSeq j'Seq k
    have hz : remZDet Set.univ (fun j x ↦ blockProj twoCoordBlocks j x)
        0 (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (WithLp.toLp 2 ![1, 1]) p (fun _ ↦ 0) jSeq j'Seq k =
        0 := by
      induction k with
      | zero => simp
      | succ n ihn => rw [remZDet_succ, ihn]; simp
    refine ⟨hz, ?_⟩
    cases k with
    | zero => simp
    | succ n =>
      change remXDet Set.univ (fun j x ↦ blockProj twoCoordBlocks j x)
        0 (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (WithLp.toLp 2 ![1, 1]) p (fun _ ↦ 0)
        jSeq j'Seq (n + 1) = _
      rw [remXDet_succ, hz, remProx_univ_zero_euclidHalfSq, sub_zero]

/-- **Counterexamples to literal `A_{\mathrm{last}}` / `z^{(j)}` catch-up formulas**: on the
`2`-block strongly monotone VI `F = id` on `EuclideanSpace ℝ (Fin 2)` with `x₀ = (1, 1)` and step
size `a_k = 1 / 2` (`k ≥ 1`), all three literal variants strictly diverge from `remZDet`:
(a) storing loop index `k = 1` instead of `A_1 = 1 / 2` in `A_{\mathrm{last}}[0]` gives a wrong
dual block at `k = 2`,
(b) overwriting `z^{(0)} ← (A_2 - A_1) \widetilde{F}_{1, 0}` instead of adding to `z_1^{(0)}`
gives a wrong dual block at `k = 2`, and
(c) catching up with `A_1` instead of `A_0` before adding `a_1 \widehat{F}_1^{(0)}` double-counts
step `1` at `k = 1`. -/
theorem exists_lazy_alast_index_overwrite_bug :
    ∃ (blocks : Fin 2 → Finset (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
      (p : Fin 2 → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin 2),
      IsBlockPartition blocks ∧
      (∀ k ≥ 1, 0 < a k) ∧
      let Fcomp := fun j (x : EuclideanSpace ℝ (Fin 2)) ↦ blockProj blocks j x
      let ψ := fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
      let zTrue1 := blockProj blocks 0 (remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1)
      let zTrue2 := blockProj blocks 0 (remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 2)
      let ft1_0 := remFtildeEntryDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1 0
      let ft0_0 := remFtildeEntryDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 0 0
      zTrue1 + (remA a 2 - (1 : ℝ)) • ft1_0 ≠ zTrue2 ∧
      (remA a 2 - remA a 1) • ft1_0 ≠ zTrue2 ∧
      (remA a 1 - remA a 0) • ft0_0 +
          a 1 • blockProj blocks 0 (remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1) ≠
        zTrue1 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / 2
  let jSeq : ℕ → Fin 2 := fun k ↦ if k = 1 then 0 else 1
  let j'Seq : ℕ → Fin 2 := fun k ↦ if k = 1 then 1 else 0
  refine ⟨twoCoordBlocks, x₀, p, a, jSeq, j'Seq, isBlockPartition_twoCoordBlocks,
    fun k hk ↦ by simp [a, Nat.ne_of_gt hk], ?_⟩
  intro Fcomp ψ zTrue1 zTrue2 ft1_0 ft0_0
  have hFc : Fcomp = fun j' x ↦ blockProj twoCoordBlocks j' (id x) := rfl
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = 1 / 2 := rfl
  have ha2 : a 2 = 1 / 2 := rfl
  have hA1 : remA a 1 = 1 / 2 := by rw [remA_succ, remA_zero, ha1, zero_add]
  have hA2 : remA a 2 = 1 := by rw [remA_succ, hA1, ha2]; norm_num
  have hft0_0_val : ft0_0 0 = 1 := by simp [ft0_0, Fcomp, blockProj_apply, twoCoordBlocks, x₀]
  have hft1_0_eq : ft1_0 = ft0_0 := by simp [ft1_0, ft0_0, j'Seq]
  have hfhat1_0 : (blockProj twoCoordBlocks 0
      (remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1)) 0 = 1 := by
    rw [remFhatDet_one _ _ _ _ _ _ ha0, hFc,
      blockProj_remFtildeDet_eq_entry isBlockPartition_twoCoordBlocks _ id _ _ _ _ _ _ _ 0 0]
    exact hft0_0_val
  have hzTrue1_val : zTrue1 0 = 1 / 2 := by
    have h : zTrue1 = a 1 • blockProj twoCoordBlocks 0
        (remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1) := by
      simp [zTrue1, remZDet_succ, remZDet_zero]
    rw [h, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ha1, hfhat1_0, mul_one]
  have hzTrue2_val : zTrue2 0 = 1 := by
    have hfhat2_0 : (blockProj twoCoordBlocks 0
        (remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 2)) 0 = 1 := by
      have hne : (0 : Fin 2) ≠ jSeq 2 := by decide
      rw [remFhatDet_succ, map_add, map_smul, map_sub, hFc,
        blockProj_remFtildeDet_eq_entry isBlockPartition_twoCoordBlocks _ id _ _ _ _ _ _ _ 1 0,
        blockProj_comp_eq_zero isBlockPartition_twoCoordBlocks hne,
        (blockProj_remFtildeEntryDet_self_and_ne isBlockPartition_twoCoordBlocks
          Set.univ id 0 ψ x₀ p a jSeq j'Seq 0 0).2 (jSeq 2) hne.symm,
        sub_zero, smul_zero, add_zero]
      change ft1_0 0 = 1; rw [hft1_0_eq, hft0_0_val]
    have h : zTrue2 = zTrue1 + a 2 • blockProj twoCoordBlocks 0
        (remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 2) := by
      simp [zTrue2, zTrue1, remZDet_succ, map_add, map_smul]
    rw [h, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hzTrue1_val, ha2, hfhat2_0]
    norm_num
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
    simp only [hA2, sub_self, zero_smul, add_zero, hzTrue1_val, hzTrue2_val] at hc
    norm_num at hc
  · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h2
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hA2, hA1, hft1_0_eq, hft0_0_val,
      hzTrue2_val] at hc
    norm_num at hc
  · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h3
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hA1, remA_zero, sub_zero, hft0_0_val, ha1, hfhat1_0, hzTrue1_val] at hc
    norm_num at hc

private noncomputable def literalStaleFtildePair {d m : ℕ} (blocks : Fin m → Finset (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) (j'Seq : ℕ → Fin m) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (F (xSeq 0), F (xSeq 0))
  | k + 1 =>
    let prev := literalStaleFtildePair blocks F xSeq j'Seq k
    let j₂ := j'Seq (k + 1)
    let oldJ2 := blockProj blocks j₂ prev.1
    let newJ2 := blockProj blocks j₂ (F (xSeq (k + 1)))
    (prev.1 - oldJ2 + newJ2, prev.2 - blockProj blocks j₂ prev.2 + oldJ2)

/-- **Counterexample to literal per-block `\widetilde{F}_-^{(j_2)} ← \widetilde{F}^{(j_2)}`
update**: on `EuclideanSpace ℝ (Fin 2)` with `F = id`, `x₀ = (1, 1)`, `a_k = 1 / 2` (`k ≥ 1`),
and deterministic draws `(j'_1, j'_2) = (0, 1)`, `j_3 = 0`, updating `\widetilde{F}_-` only on the
sampled block `j'_k` retains `\widetilde{F}_-^{(0)} = F^{(0)}(x_0) ≠ \widetilde{F}_{1, 0}` at
`k = 3`, causing `\widehat{F}_3`, `z_3`, and `x_3` to diverge from `remFhatDet`, `remZDet`, and
`remXDet`. -/
theorem exists_lazy_ftilde_minus_stale_bug :
    ∃ (blocks : Fin 2 → Finset (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
      (p : Fin 2 → ℝ) (a : ℕ → ℝ) (jSeq j'Seq : ℕ → Fin 2)
      (ftLit ftMinusLit : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsBlockPartition blocks ∧
      j'Seq 1 = 0 ∧ j'Seq 2 = 1 ∧ jSeq 3 = 0 ∧
      let Fcomp := fun j (x : EuclideanSpace ℝ (Fin 2)) ↦ blockProj blocks j x
      let ψ := fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
      let xTrue := fun n ↦ remXDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq n
      ftLit 0 = x₀ ∧ ftMinusLit 0 = x₀ ∧
      (∀ n, ftMinusLit (n + 1) =
          ftMinusLit n - blockProj blocks (j'Seq (n + 1)) (ftMinusLit n) +
            blockProj blocks (j'Seq (n + 1)) (ftLit n) ∧
        ftLit (n + 1) =
          ftLit n - blockProj blocks (j'Seq (n + 1)) (ftLit n) +
            Fcomp (j'Seq (n + 1)) (xTrue (n + 1))) ∧
      let ftMinusLit0 := blockProj blocks 0 (ftMinusLit 2)
      let fhatLit3 := ftLit 2 + (a 2 / (a 3 * p (jSeq 3))) • (Fcomp 0 (xTrue 2) - ftMinusLit0)
      let zLit3 := remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 2 + a 3 • fhatLit3
      let xLit3 := remProx Set.univ 0 ψ x₀ zLit3 (remA a 3)
      ftMinusLit0 ≠ remFtildeEntryDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1 0 ∧
      fhatLit3 ≠ remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3 ∧
      zLit3 ≠ remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3 ∧
      xLit3 ≠ xTrue 3 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / 2
  let jSeq : ℕ → Fin 2 := fun k ↦ if k = 2 then 1 else 0
  let j'Seq : ℕ → Fin 2 := fun k ↦ if k = 2 then 1 else 0
  let Fcomp := fun j (x : EuclideanSpace ℝ (Fin 2)) ↦ blockProj twoCoordBlocks j x
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  let xTrue := fun n ↦ remXDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq n
  let pairSeq := literalStaleFtildePair twoCoordBlocks id xTrue j'Seq
  have hFc : Fcomp = fun j' x ↦ blockProj twoCoordBlocks j' (id x) := rfl
  have hbp0 : ∀ v : EuclideanSpace ℝ (Fin 2), (blockProj twoCoordBlocks 0 v) 0 = v 0 := fun v ↦ by
    simp [blockProj_apply, twoCoordBlocks]
  have hbp1 : ∀ v : EuclideanSpace ℝ (Fin 2), (blockProj twoCoordBlocks 1 v) 0 = 0 := fun v ↦ by
    simp [twoCoordBlocks]
  refine ⟨twoCoordBlocks, x₀, p, a, jSeq, j'Seq,
    fun n ↦ (pairSeq n).1, fun n ↦ (pairSeq n).2,
    isBlockPartition_twoCoordBlocks, rfl, rfl, rfl,
    by simp [pairSeq, literalStaleFtildePair, xTrue],
    by simp [pairSeq, literalStaleFtildePair, xTrue],
    fun n ↦ ⟨rfl, rfl⟩, ?_⟩
  intro ftMinusLit0 fhatLit3 zLit3 xLit3
  have hfhatLit3_eq :
      fhatLit3 = (pairSeq 2).1 + (a 2 / (a 3 * p (jSeq 3))) • (Fcomp 0 (xTrue 2) - ftMinusLit0) :=
    rfl
  have hzLit3_eq :
      zLit3 = remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 2 + a 3 • fhatLit3 := rfl
  have hxLit3_eq : xLit3 = remProx Set.univ 0 ψ x₀ zLit3 (remA a 3) := rfl
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = 1 / 2 := rfl
  have ha2 : a 2 = 1 / 2 := rfl
  have ha3 : a 3 = 1 / 2 := rfl
  have hp0 : p (jSeq 3) = 1 / 2 := rfl
  have hx0_0 : x₀ 0 = 1 := by simp [x₀]
  have hxTrue0_0 : (xTrue 0) 0 = 1 := by simp [xTrue, hx0_0]
  have hx1_0 : (xTrue 1) 0 = 1 / 2 := by
    have hfhat1 : (remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1) 0 = 1 := by
      rw [remFhatDet_one _ _ _ _ _ _ ha0, hFc,
        remFtildeDet_zero_eq (isFiniteSumDecomp_blockProj isBlockPartition_twoCoordBlocks _ id)
          (Set.mem_univ x₀)]
      exact hx0_0
    have hz1 : (remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1) 0 = 1 / 2 := by
      rw [remZDet_succ, remZDet_zero, zero_add, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ha1, hfhat1, mul_one]
    have hx1 : xTrue 1 = x₀ - remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1 := by
      dsimp only [xTrue]; rw [remXDet_succ, remProx_univ_zero_euclidHalfSq]
    rw [hx1, WithLp.ofLp_sub, Pi.sub_apply, hx0_0, hz1]; norm_num
  have hft1_0_coord :
      (remFtildeEntryDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1 0) 0 = 1 / 2 := by
    have hj1' : j'Seq (0 + 1) = 0 := rfl
    rw [remFtildeEntryDet_succ, ite_eq_left_iff.mpr fun h ↦ absurd hj1' h]
    change (blockProj twoCoordBlocks 0 (xTrue 1)) 0 = 1 / 2
    rw [hbp0, hx1_0]
  have hft2_0_coord : (remFtildeDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 2) 0 = 1 / 2 := by
    rw [← hbp0, hFc,
      blockProj_remFtildeDet_eq_entry isBlockPartition_twoCoordBlocks _ id _ _ _ _ _ _ _ 2 0,
      ← hFc, remFtildeEntryDet_succ,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : j'Seq (1 + 1) ≠ 0), hft1_0_coord]
  have hlit1_1 : ((pairSeq 1).1) 0 = 1 / 2 := by
    change ((pairSeq 0).1 - blockProj twoCoordBlocks 0 (pairSeq 0).1 +
      blockProj twoCoordBlocks 0 (xTrue 1)) 0 = 1 / 2
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, hbp0, hx1_0]; ring
  have hlit1_2 : ((pairSeq 1).2) 0 = 1 := by
    change ((pairSeq 0).2 - blockProj twoCoordBlocks 0 (pairSeq 0).2 +
      blockProj twoCoordBlocks 0 (pairSeq 0).1) 0 = 1
    have hp0_1 : ((pairSeq 0).1) 0 = 1 := hxTrue0_0
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, hbp0, hp0_1]; ring
  have hlit2_1_0 : ((pairSeq 2).1) 0 = 1 / 2 := by
    change ((pairSeq 1).1 - blockProj twoCoordBlocks 1 (pairSeq 1).1 +
      blockProj twoCoordBlocks 1 (xTrue 2)) 0 = 1 / 2
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, hbp1, hlit1_1]; ring
  have hftMinusLit0_coord : ftMinusLit0 0 = 1 := by
    rw [show ftMinusLit0 0 = ((pairSeq 2).2) 0 from hbp0 _]
    change ((pairSeq 1).2 - blockProj twoCoordBlocks 1 (pairSeq 1).2 +
      blockProj twoCoordBlocks 1 (pairSeq 1).1) 0 = 1
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, hbp1, hlit1_2]; ring
  have hne_ft : ftMinusLit0 ≠ remFtildeEntryDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 1 0 :=
    fun heq ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      rw [hftMinusLit0_coord, hft1_0_coord] at hc; norm_num at hc
  have hfhat_diff : (fhatLit3 - remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3) 0 = -1 := by
    have hfhat3_0 : (remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3) 0 =
        1 / 2 + 2 * ((xTrue 2) 0 - 1 / 2) := by
      have hj3 : jSeq (2 + 1) = 0 := rfl
      rw [remFhatDet_succ, hj3]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, hft2_0_coord, ha2, ha3, show p 0 = 1 / 2 from rfl,
        show (Fcomp 0 (remXDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 2)) 0 = (xTrue 2) 0 from
          hbp0 (xTrue 2),
        show (remFtildeEntryDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq (2 - 1) 0) 0 = 1 / 2 from
          hft1_0_coord]
      ring
    have hlit3_0 : fhatLit3 0 = 1 / 2 + 2 * ((xTrue 2) 0 - 1) := by
      rw [hfhatLit3_eq]
      have hF0 : (Fcomp 0 (xTrue 2)) 0 = (xTrue 2) 0 := hbp0 (xTrue 2)
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, hlit2_1_0, ha2, ha3, hp0, hftMinusLit0_coord, hF0]
      ring
    rw [WithLp.ofLp_sub, Pi.sub_apply, hlit3_0, hfhat3_0]; ring
  have hne_fhat : fhatLit3 ≠ remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3 := fun heq ↦ by
    rw [heq, sub_self] at hfhat_diff; simp at hfhat_diff
  have hz_diff : (zLit3 - remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3) 0 = -(1 / 2 : ℝ) := by
    have hz3 : remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3 =
        remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 2 +
          a 3 • remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, remZDet_succ]
    have hsub : zLit3 - remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3 =
        a 3 • (fhatLit3 - remFhatDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3) := by
      rw [hzLit3_eq, hz3]
      module
    rw [hsub, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ha3, hfhat_diff]; ring
  have hne_z : zLit3 ≠ remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3 := fun heq ↦ by
    rw [heq, sub_self] at hz_diff; simp at hz_diff
  have hne_x : xLit3 ≠ xTrue 3 := fun heq ↦ by
    have hxLit : xLit3 = x₀ - zLit3 := by rw [hxLit3_eq, remProx_univ_zero_euclidHalfSq]
    have hxTr : xTrue 3 = x₀ - remZDet Set.univ Fcomp 0 ψ x₀ p a jSeq j'Seq 3 := by
      dsimp only [xTrue]; rw [remXDet_succ, remProx_univ_zero_euclidHalfSq]
    rw [hxLit, hxTr] at heq
    exact hne_z (sub_right_inj.mp (by abel_nf at heq ⊢; exact heq))
  exact ⟨hne_ft, hne_fhat, hne_z, hne_x⟩

end PseudocodeDiscrepancyCounterexamples

end Papers.arxiv_2411_00979
