module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas DeFilippis, Shari Moskow, John C
   Schotland, "Nonlinearity helps the convergence of the inverse Born series", arXiv:2410.04998v1,
   https://arxiv.org/abs/2410.04998v1, DOI: https://doi.org/10.1088/1361-6420/ad92a1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04998.DomainAndGreen
public import Papers.arxiv_2410_04998.MultilinearBounds
public import Papers.arxiv_2410_04998.ForwardFixedPoint

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Forward Born Series and Operator Bounds (`arXiv:2410.04998` §3)

This module formalizes Section 3 (`Born series`, `nonlninearonly.tex:112-176`) of
DeFilippis–Moskow–Schotland (`arXiv:2410.04998`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Recursive forward Born operators `K_n`**: defines `bornInteriorOp`, `bornBoundaryOp`, and
   the single-source operator `bornInteriorSingleOp` (using the repaired `-k^2` bilinear maps
   `bornBilinearOp` / `bornBilinearSingleOp`), together with `bornInteriorOpUnsigned`,
   `bornBoundaryOpUnsigned`, and `bornInteriorSingleOpUnsigned` (using `+k^2` for errata checks).
2. **Proposition 2 (`forwardopbounds`)**: defines `cubicNu` and `cubicK`, proves
   `‖K_n‖ ≤ cubicSeq ‖u₀‖ n * (kernelMu Ω k G)^n` and
   `‖K_n‖ ≤ cubicNu u₀ * (cubicK u₀ * kernelMu Ω k G)^n`, and bridges the operator norm to eq.
   (135) via `bornBoundaryOp_opNorm_eq_iSup_nonzero`.
3. **Corollary (convergence & fixed-point agreement)**: proves summability of `bornInteriorOp`,
   `bornBoundaryOp`, and `bornInteriorSingleOp` series when
   `‖β‖ < 1 / (cubicK u₀ * kernelMu Ω k G)`,
   proves `‖∑' n, bornInteriorSingleOp ... (n + 1) (fun _ ↦ β)‖ < ‖u₀‖ / 2` via `cubicGenFun_lt`,
   establishes fixed-point agreement `bornSeriesSum_eq_kerrFixedPoint` via trilinear Cauchy
   product + continuous linear map `tsum` interchange, and deduces the boundary-data series
   identity `φ = ∑' n, bornBoundaryOp ... (n + 1) (fun _ ↦ β)`.

## Main declarations

* `Papers.«arxiv-2410.04998».bornInteriorOp`
* `Papers.«arxiv-2410.04998».bornBoundaryOp`
* `Papers.«arxiv-2410.04998».bornInteriorSingleOp`
* `Papers.«arxiv-2410.04998».bornInteriorOpUnsigned`
* `Papers.«arxiv-2410.04998».bornBoundaryOpUnsigned`
* `Papers.«arxiv-2410.04998».bornInteriorSingleOpUnsigned`
* `Papers.«arxiv-2410.04998».cubicNu`
* `Papers.«arxiv-2410.04998».cubicK`
* `Papers.«arxiv-2410.04998».forwardopbounds`
* `Papers.«arxiv-2410.04998».bornSeries_summable`
* `Papers.«arxiv-2410.04998».bornBoundarySeries_summable`
* `Papers.«arxiv-2410.04998».bornSingleSeries_summable`
* `Papers.«arxiv-2410.04998».bornSeriesSum_eq_kerrFixedPoint`
* `Papers.«arxiv-2410.04998».hasSum_bornBoundaryOp_of_fiber_fixedPt`

## Source correspondence

* `nonlninearonly.tex` (`arXiv:2410.04998`, Section 3,
  lines 112–176, eqs. (115)–(125), (135), Proposition 2 `forwardopbounds`, and Corollary).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2410_04998

section AbstractCubicBorn

private noncomputable def cubicBornSeqOp {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormedAlgebra ℝ A] (b : A →L[ℝ] E →L[ℝ] A) (u₀ : A) :
    ∀ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A :=
  Nat.lt_wfRel.wf.fix fun n ih ↦
    match n with
    | 0 => multilinearZero u₀
    | k + 1 =>
        extendLast b
          (∑ i ∈ cubicCompositions k,
            if h : i 0 + i 1 + i 2 = k then
              have hi0 : i 0 < k + 1 := by omega
              have hi1 : i 1 < k + 1 := by omega
              have hi2 : i 2 < k + 1 := by omega
              (multilinearMul3 (ih (i 0) hi0) (ih (i 1) hi1) (ih (i 2) hi2)).domDomCongr
                (finCongr h)
            else 0)

private lemma cubicBornSeqOp_zero {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormedAlgebra ℝ A] (b : A →L[ℝ] E →L[ℝ] A) (u₀ : A) :
    cubicBornSeqOp b u₀ 0 = multilinearZero u₀ := by
  rw [cubicBornSeqOp, WellFounded.fix_eq]

private lemma cubicBornSeqOp_succ {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormedAlgebra ℝ A] (b : A →L[ℝ] E →L[ℝ] A) (u₀ : A) (n : ℕ) :
    cubicBornSeqOp b u₀ (n + 1) =
      extendLast b
        (∑ i ∈ cubicCompositions n,
          if h : i 0 + i 1 + i 2 = n then
            (multilinearMul3
              (cubicBornSeqOp b u₀ (i 0))
              (cubicBornSeqOp b u₀ (i 1))
              (cubicBornSeqOp b u₀ (i 2))).domDomCongr (finCongr h)
          else 0) := by
  rw [cubicBornSeqOp, WellFounded.fix_eq]

private lemma cubicBornSeqOp_one {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormedAlgebra ℝ A] (b : A →L[ℝ] E →L[ℝ] A) (u₀ : A) :
    cubicBornSeqOp b u₀ 1 =
      extendLast b
        (multilinearMul3 (multilinearZero u₀) (multilinearZero u₀) (multilinearZero u₀)) := by
  rw [cubicBornSeqOp_succ]
  have hcomp : cubicCompositions 0 = {fun _ ↦ 0} := by
    ext i
    simp only [mem_cubicCompositions, Finset.mem_singleton]
    constructor
    · intro h
      have h3 : i 0 + i 1 + i 2 = 0 := (Fin.sum_univ_three i).symm.trans h
      have hi0 : i 0 = 0 := by omega
      have hi1 : i 1 = 0 := by omega
      have hi2 : i 2 = 0 := by omega
      ext j
      fin_cases j
      · exact hi0
      · exact hi1
      · exact hi2
    · rintro rfl
      simp
  rw [hcomp, Finset.sum_singleton]
  have h0 : (0 : ℕ) + 0 + 0 = 0 := rfl
  simp only [h0, ↓reduceDIte, cubicBornSeqOp_zero]
  ext m
  simp [extendLast_apply]

private lemma cubicBornSeqOp_diag_succ {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormedAlgebra ℝ A] (b : A →L[ℝ] E →L[ℝ] A) (u₀ : A) (n : ℕ)
    (β : E) :
    cubicBornSeqOp b u₀ (n + 1) (fun _ ↦ β) =
      b (∑ i ∈ cubicCompositions n,
        cubicBornSeqOp b u₀ (i 0) (fun _ ↦ β) *
          cubicBornSeqOp b u₀ (i 1) (fun _ ↦ β) *
          cubicBornSeqOp b u₀ (i 2) (fun _ ↦ β)) β := by
  rw [cubicBornSeqOp_succ, extendLast_diag]
  congr 2
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hsum : i 0 + i 1 + i 2 = n :=
    (Fin.sum_univ_three i).symm.trans (mem_cubicCompositions.mp hi)
  simp only [hsum, ↓reduceDIte, ContinuousMultilinearMap.domDomCongr_apply]
  change (multilinearMul3 (cubicBornSeqOp b u₀ (i 0)) (cubicBornSeqOp b u₀ (i 1))
    (cubicBornSeqOp b u₀ (i 2))) (fun _ ↦ β) = _
  exact multilinearMul3_diag _ _ _ β

private lemma norm_cubicBornSeqOp_le_cubicSeq {E A : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedCommRing A] [NormedAlgebra ℝ A]
    (b : A →L[ℝ] E →L[ℝ] A) (u₀ : A) {μ : ℝ} (hμ : 0 ≤ μ)
    (hb : ∀ v β, ‖b v β‖ ≤ μ * ‖v‖ * ‖β‖) (n : ℕ) :
    ‖cubicBornSeqOp b u₀ n‖ ≤ cubicSeq ‖u₀‖ n * μ ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [cubicBornSeqOp_zero, norm_multilinearZero, cubicSeq_zero, pow_zero, mul_one]
    | succ k =>
      rw [cubicBornSeqOp_succ]
      have h_ext := norm_extendLast_le_of_bound b
        (∑ i ∈ cubicCompositions k,
          if h : i 0 + i 1 + i 2 = k then
            (multilinearMul3
              (cubicBornSeqOp b u₀ (i 0))
              (cubicBornSeqOp b u₀ (i 1))
              (cubicBornSeqOp b u₀ (i 2))).domDomCongr (finCongr h)
          else 0)
        hμ (fun v β ↦ (hb v β).trans_eq (by ring))
      have h_sum_le :
          ‖∑ i ∈ cubicCompositions k,
              if h : i 0 + i 1 + i 2 = k then
                (multilinearMul3
                  (cubicBornSeqOp b u₀ (i 0))
                  (cubicBornSeqOp b u₀ (i 1))
                  (cubicBornSeqOp b u₀ (i 2))).domDomCongr (finCongr h)
              else 0‖ ≤
            ∑ i ∈ cubicCompositions k,
              (cubicSeq ‖u₀‖ (i 0) * cubicSeq ‖u₀‖ (i 1) * cubicSeq ‖u₀‖ (i 2)) * μ ^ k := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have hsum : i 0 + i 1 + i 2 = k :=
          (Fin.sum_univ_three i).symm.trans (mem_cubicCompositions.mp hi)
        simp only [hsum, ↓reduceDIte, ContinuousMultilinearMap.norm_domDomCongr]
        have h0 := ih (i 0) (by omega)
        have h1 := ih (i 1) (by omega)
        have h2 := ih (i 2) (by omega)
        have hmul := norm_multilinearMul3_le
          (cubicBornSeqOp b u₀ (i 0)) (cubicBornSeqOp b u₀ (i 1)) (cubicBornSeqOp b u₀ (i 2))
        have hc0 : 0 ≤ cubicSeq ‖u₀‖ (i 0) * μ ^ i 0 :=
          mul_nonneg (cubicSeq_nonneg (norm_nonneg u₀) _) (pow_nonneg hμ _)
        have hc1 : 0 ≤ cubicSeq ‖u₀‖ (i 1) * μ ^ i 1 :=
          mul_nonneg (cubicSeq_nonneg (norm_nonneg u₀) _) (pow_nonneg hμ _)
        calc
          ‖multilinearMul3 (cubicBornSeqOp b u₀ (i 0)) (cubicBornSeqOp b u₀ (i 1))
              (cubicBornSeqOp b u₀ (i 2))‖
              ≤ ‖cubicBornSeqOp b u₀ (i 0)‖ * ‖cubicBornSeqOp b u₀ (i 1)‖ *
                  ‖cubicBornSeqOp b u₀ (i 2)‖ := hmul
          _ ≤ (cubicSeq ‖u₀‖ (i 0) * μ ^ i 0) * (cubicSeq ‖u₀‖ (i 1) * μ ^ i 1) *
                (cubicSeq ‖u₀‖ (i 2) * μ ^ i 2) := by
                gcongr
          _ = (cubicSeq ‖u₀‖ (i 0) * cubicSeq ‖u₀‖ (i 1) * cubicSeq ‖u₀‖ (i 2)) *
                (μ ^ i 0 * μ ^ i 1 * μ ^ i 2) := by ring
          _ = (cubicSeq ‖u₀‖ (i 0) * cubicSeq ‖u₀‖ (i 1) * cubicSeq ‖u₀‖ (i 2)) * μ ^ k := by
                rw [← pow_add, ← pow_add, hsum]
      calc
        ‖extendLast b _‖
            ≤ μ * ‖∑ i ∈ cubicCompositions k, _‖ := h_ext
        _ ≤ μ * ∑ i ∈ cubicCompositions k,
              (cubicSeq ‖u₀‖ (i 0) * cubicSeq ‖u₀‖ (i 1) * cubicSeq ‖u₀‖ (i 2)) * μ ^ k :=
              mul_le_mul_of_nonneg_left h_sum_le hμ
        _ = (∑ i ∈ cubicCompositions k, ∏ j : Fin 3, cubicSeq ‖u₀‖ (i j)) * μ ^ (k + 1) := by
              rw [← Finset.sum_mul]
              have hsum_eq :
                  ∑ i ∈ cubicCompositions k,
                    cubicSeq ‖u₀‖ (i 0) * cubicSeq ‖u₀‖ (i 1) * cubicSeq ‖u₀‖ (i 2) =
                    ∑ i ∈ cubicCompositions k, ∏ j : Fin 3, cubicSeq ‖u₀‖ (i j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Fin.prod_univ_three]
              rw [hsum_eq, pow_succ']
              ring
        _ = cubicSeq ‖u₀‖ (k + 1) * μ ^ (k + 1) := by rw [← cubicSeq_succ]

end AbstractCubicBorn

section BornOperators

variable {d : ℕ}

/-- Recursive interior forward Born operator `K_n : [L^∞(Ω)]^n → C(closure Ω × frontier Ω, ℝ)`
from eqs. (119)–(120) with the repaired `-k^2` bilinear map `bornBilinearOp`. -/
noncomputable def bornInteriorOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ LInfty Ω) (C(closure Ω × frontier Ω, ℝ)) :=
  cubicBornSeqOp (bornBilinearOp hΩ k hG) u₀ n

theorem bornInteriorOp_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    bornInteriorOp hΩ k hG u₀ 0 = multilinearZero u₀ := by
  rw [bornInteriorOp, cubicBornSeqOp_zero]

@[simp]
theorem bornInteriorOp_zero_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ))
    (m : Fin 0 → LInfty Ω) :
    bornInteriorOp hΩ k hG u₀ 0 m = u₀ := by
  rw [bornInteriorOp_zero, multilinearZero_apply]

theorem bornInteriorOp_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    bornInteriorOp hΩ k hG u₀ 1 =
      extendLast (bornBilinearOp hΩ k hG)
        (multilinearMul3 (multilinearZero u₀) (multilinearZero u₀) (multilinearZero u₀)) := by
  rw [bornInteriorOp, cubicBornSeqOp_one]

@[simp]
theorem bornInteriorOp_one_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ))
    (m : Fin 1 → LInfty Ω) :
    bornInteriorOp hΩ k hG u₀ 1 m = bornBilinearOp hΩ k hG (u₀ ^ 3) (m 0) := by
  rw [bornInteriorOp_one, extendLast_apply, multilinearMul3_apply]
  simp [Fin.init, pow_three']

theorem bornInteriorOp_succ {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    bornInteriorOp hΩ k hG u₀ (n + 1) =
      extendLast (bornBilinearOp hΩ k hG)
        (∑ i ∈ cubicCompositions n,
          if h : i 0 + i 1 + i 2 = n then
            (multilinearMul3
              (bornInteriorOp hΩ k hG u₀ (i 0))
              (bornInteriorOp hΩ k hG u₀ (i 1))
              (bornInteriorOp hΩ k hG u₀ (i 2))).domDomCongr (finCongr h)
          else 0) := by
  simp only [bornInteriorOp]
  exact cubicBornSeqOp_succ (bornBilinearOp hΩ k hG) u₀ n

theorem bornInteriorOp_diag_succ {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ)
    (β : LInfty Ω) :
    bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) =
      bornBilinearOp hΩ k hG
        (∑ i ∈ cubicCompositions n,
          bornInteriorOp hΩ k hG u₀ (i 0) (fun _ ↦ β) *
            bornInteriorOp hΩ k hG u₀ (i 1) (fun _ ↦ β) *
            bornInteriorOp hΩ k hG u₀ (i 2) (fun _ ↦ β))
        β := by
  simp only [bornInteriorOp]
  exact cubicBornSeqOp_diag_succ (bornBilinearOp hΩ k hG) u₀ n β

/-- Boundary forward Born operator `K_n : [L^∞(Ω)]^n → C(frontier Ω × frontier Ω, ℝ)`
obtained by restricting `bornInteriorOp` to `frontier Ω × frontier Ω`. -/
noncomputable def bornBoundaryOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ LInfty Ω) (C(frontier Ω × frontier Ω, ℝ)) :=
  (boundaryRestrictCLM Ω).compContinuousMultilinearMap (bornInteriorOp hΩ k hG u₀ n)

theorem bornBoundaryOp_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    bornBoundaryOp hΩ k hG u₀ n =
      (boundaryRestrictCLM Ω).compContinuousMultilinearMap (bornInteriorOp hΩ k hG u₀ n) := by
  rw [bornBoundaryOp]

@[simp]
theorem bornBoundaryOp_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ)
    (m : Fin n → LInfty Ω) :
    bornBoundaryOp hΩ k hG u₀ n m =
      boundaryRestrictCLM Ω (bornInteriorOp hΩ k hG u₀ n m) := by
  rw [bornBoundaryOp_def]
  rfl

theorem bornBoundaryOp_zero_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ))
    (m : Fin 0 → LInfty Ω) :
    bornBoundaryOp hΩ k hG u₀ 0 m = boundaryRestrictCLM Ω u₀ := by
  simp

theorem bornBoundaryOp_one_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ))
    (m : Fin 1 → LInfty Ω) :
    bornBoundaryOp hΩ k hG u₀ 1 m =
      boundaryRestrictCLM Ω (bornBilinearOp hΩ k hG (u₀ ^ 3) (m 0)) := by
  simp

/-- Scaling `u₀` by `γ` scales `bornInteriorOp ... 1` by `γ^3` (`nonlninearonly.tex:229`). -/
theorem bornInteriorOp_one_smul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (γ : ℝ) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    bornInteriorOp hΩ k hG (γ • u₀) 1 = (γ ^ 3) • bornInteriorOp hΩ k hG u₀ 1 := by
  ext m p
  simp only [bornInteriorOp_one_apply, smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hpow : (γ • u₀) ^ 3 = (γ ^ 3) • (u₀ ^ 3) := by
    ext q
    simp only [ContinuousMap.pow_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [hpow, map_smul, smul_apply, ContinuousMap.smul_apply, smul_eq_mul]

/-- Scaling `u₀` by `γ` scales `bornBoundaryOp ... 1` (`K₁`) by `γ^3`. -/
theorem bornBoundaryOp_one_smul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (γ : ℝ) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    bornBoundaryOp hΩ k hG (γ • u₀) 1 = (γ ^ 3) • bornBoundaryOp hΩ k hG u₀ 1 := by
  ext m p
  simp only [bornBoundaryOp_apply, bornInteriorOp_one_smul, smul_apply, map_smul,
    ContinuousMap.smul_apply, smul_eq_mul]

/-- Single-source recursive forward Born operator `K_n : [L^∞(Ω)]^n → C(closure Ω, ℝ)`
matching `kerrFixedPointOp` in `ForwardFixedPoint`. -/
noncomputable def bornInteriorSingleOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ LInfty Ω) (C(closure Ω, ℝ)) :=
  cubicBornSeqOp (bornBilinearSingleOp hΩ k hG) u₀ n

theorem bornInteriorSingleOp_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) :
    bornInteriorSingleOp hΩ k hG u₀ 0 = multilinearZero u₀ := by
  rw [bornInteriorSingleOp, cubicBornSeqOp_zero]

@[simp]
theorem bornInteriorSingleOp_zero_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (m : Fin 0 → LInfty Ω) :
    bornInteriorSingleOp hΩ k hG u₀ 0 m = u₀ := by
  rw [bornInteriorSingleOp_zero, multilinearZero_apply]

theorem bornInteriorSingleOp_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) :
    bornInteriorSingleOp hΩ k hG u₀ 1 =
      extendLast (bornBilinearSingleOp hΩ k hG)
        (multilinearMul3 (multilinearZero u₀) (multilinearZero u₀) (multilinearZero u₀)) := by
  rw [bornInteriorSingleOp, cubicBornSeqOp_one]

@[simp]
theorem bornInteriorSingleOp_one_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (m : Fin 1 → LInfty Ω) :
    bornInteriorSingleOp hΩ k hG u₀ 1 m = bornBilinearSingleOp hΩ k hG (u₀ ^ 3) (m 0) := by
  rw [bornInteriorSingleOp_one, extendLast_apply, multilinearMul3_apply]
  simp [Fin.init, pow_three']

theorem bornInteriorSingleOp_succ {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (n : ℕ) :
    bornInteriorSingleOp hΩ k hG u₀ (n + 1) =
      extendLast (bornBilinearSingleOp hΩ k hG)
        (∑ i ∈ cubicCompositions n,
          if h : i 0 + i 1 + i 2 = n then
            (multilinearMul3
              (bornInteriorSingleOp hΩ k hG u₀ (i 0))
              (bornInteriorSingleOp hΩ k hG u₀ (i 1))
              (bornInteriorSingleOp hΩ k hG u₀ (i 2))).domDomCongr (finCongr h)
          else 0) := by
  simp only [bornInteriorSingleOp]
  exact cubicBornSeqOp_succ (bornBilinearSingleOp hΩ k hG) u₀ n

theorem bornInteriorSingleOp_diag_succ {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (n : ℕ) (β : LInfty Ω) :
    bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) =
      bornBilinearSingleOp hΩ k hG
        (∑ i ∈ cubicCompositions n,
          bornInteriorSingleOp hΩ k hG u₀ (i 0) (fun _ ↦ β) *
            bornInteriorSingleOp hΩ k hG u₀ (i 1) (fun _ ↦ β) *
            bornInteriorSingleOp hΩ k hG u₀ (i 2) (fun _ ↦ β))
        β := by
  simp only [bornInteriorSingleOp]
  exact cubicBornSeqOp_diag_succ (bornBilinearSingleOp hΩ k hG) u₀ n β

/-- Literal unsigned interior forward Born operator using `bornBilinearOpUnsigned` (`+k^2`,
eq. (125)) for errata verification. -/
noncomputable def bornInteriorOpUnsigned {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ LInfty Ω) (C(closure Ω × frontier Ω, ℝ)) :=
  cubicBornSeqOp (bornBilinearOpUnsigned hΩ k hG) u₀ n

/-- Literal unsigned boundary forward Born operator using `bornInteriorOpUnsigned`. -/
noncomputable def bornBoundaryOpUnsigned {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ LInfty Ω) (C(frontier Ω × frontier Ω, ℝ)) :=
  (boundaryRestrictCLM Ω).compContinuousMultilinearMap (bornInteriorOpUnsigned hΩ k hG u₀ n)

/-- Literal unsigned single-source forward Born operator using `bornBilinearSingleOpUnsigned`
(`+k^2`, eq. (125)) for errata verification. -/
noncomputable def bornInteriorSingleOpUnsigned {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ LInfty Ω) (C(closure Ω, ℝ)) :=
  cubicBornSeqOp (bornBilinearSingleOpUnsigned hΩ k hG) u₀ n

@[simp]
theorem bornInteriorSingleOpUnsigned_zero_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (m : Fin 0 → LInfty Ω) :
    bornInteriorSingleOpUnsigned hΩ k hG u₀ 0 m = u₀ := by
  rw [bornInteriorSingleOpUnsigned, cubicBornSeqOp_zero, multilinearZero_apply]

@[simp]
theorem bornInteriorSingleOpUnsigned_one_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (m : Fin 1 → LInfty Ω) :
    bornInteriorSingleOpUnsigned hΩ k hG u₀ 1 m =
      bornBilinearSingleOpUnsigned hΩ k hG (u₀ ^ 3) (m 0) := by
  rw [bornInteriorSingleOpUnsigned, cubicBornSeqOp_one, extendLast_apply, multilinearMul3_apply]
  simp [Fin.init, pow_three']

/-- Boundary-source evaluation slice `x ↦ v (x, z)` from `C(closure Ω × frontier Ω, ℝ)` to
`C(closure Ω, ℝ)`. -/
def boundarySourceSlice {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω × frontier Ω, ℝ)) (z : frontier Ω) : C(closure Ω, ℝ) :=
  ⟨fun x ↦ v (x, z), v.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem boundarySourceSlice_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω × frontier Ω, ℝ)) (z : frontier Ω) :
    boundarySourceSlice v z =
      ⟨fun x ↦ v (x, z), v.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
  rw [boundarySourceSlice]

@[simp]
theorem boundarySourceSlice_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω × frontier Ω, ℝ)) (z : frontier Ω) (x : closure Ω) :
    boundarySourceSlice v z x = v (x, z) := by
  rw [boundarySourceSlice_def]
  rfl

theorem norm_boundarySourceSlice_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (v : C(closure Ω × frontier Ω, ℝ)) (z : frontier Ω) :
    ‖boundarySourceSlice v z‖ ≤ ‖v‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg v)]
  intro x
  exact ContinuousMap.norm_coe_le_norm v (x, z)

private noncomputable def boundarySourceSliceCLM {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (z : frontier Ω) :
    C(closure Ω × frontier Ω, ℝ) →L[ℝ] C(closure Ω, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ boundarySourceSlice v z
      map_add' := fun v₁ v₂ ↦ by ext x; simp
      map_smul' := fun r v ↦ by ext x; simp }
    1
    (fun v ↦ (norm_boundarySourceSlice_le v z).trans_eq (one_mul _).symm)

@[simp]
private lemma boundarySourceSliceCLM_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (z : frontier Ω)
    (v : C(closure Ω × frontier Ω, ℝ)) :
    boundarySourceSliceCLM z v = boundarySourceSlice v z :=
  rfl

/-- Evaluating `bornInteriorOp` at `(x, z)` agrees with the single-source operator
`bornInteriorSingleOp` applied to the boundary-source slice `boundarySourceSlice u₀ z`. -/
theorem bornInteriorOp_apply_pair {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ))
    (n : ℕ) (m : Fin n → LInfty Ω) (x : closure Ω) (z : frontier Ω) :
    bornInteriorOp hΩ k hG u₀ n m (x, z) =
      bornInteriorSingleOp hΩ k hG (boundarySourceSlice u₀ z) n m x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k' =>
      rw [bornInteriorOp_succ, bornInteriorSingleOp_succ, extendLast_apply, extendLast_apply]
      rw [bornBilinearOp_apply, bornBilinearSingleOp_apply]
      congr 1
      refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun y hy ↦ ?_
      have hycl : y ∈ closure Ω := subset_closure hy
      simp only [hycl, ↓reduceDIte, sum_apply, ContinuousMap.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsum : i 0 + i 1 + i 2 = k' :=
        (Fin.sum_univ_three i).symm.trans (mem_cubicCompositions.mp hi)
      simp only [hsum, ↓reduceDIte, ContinuousMultilinearMap.domDomCongr_apply,
        multilinearMul3_apply, ContinuousMap.mul_apply]
      rw [ih (i 0) (by omega) _ ⟨y, hycl⟩, ih (i 1) (by omega) _ ⟨y, hycl⟩,
        ih (i 2) (by omega) _ ⟨y, hycl⟩]

end BornOperators

section ForwardOperatorBounds

variable {d : ℕ}

/-- The cubic prefactor `ν = (3 / 2) * ‖u₀‖` from Proposition 2 (`forwardopbounds`, line 139). -/
noncomputable def cubicNu {A : Type*} [SeminormedAddGroup A] (u₀ : A) : ℝ :=
  (3 / 2 : ℝ) * ‖u₀‖

theorem cubicNu_def {A : Type*} [SeminormedAddGroup A] (u₀ : A) :
    cubicNu u₀ = (3 / 2 : ℝ) * ‖u₀‖ := by
  rw [cubicNu]

theorem cubicNu_nonneg {A : Type*} [SeminormedAddGroup A] (u₀ : A) : 0 ≤ cubicNu u₀ := by
  rw [cubicNu_def]
  exact mul_nonneg (by norm_num) (norm_nonneg u₀)

/-- The cubic geometric base `K = (27 / 4) * ‖u₀‖^2` from Proposition 2 (`forwardopbounds`,
line 139). -/
noncomputable def cubicK {A : Type*} [SeminormedAddGroup A] (u₀ : A) : ℝ :=
  (27 / 4 : ℝ) * ‖u₀‖ ^ 2

theorem cubicK_def {A : Type*} [SeminormedAddGroup A] (u₀ : A) :
    cubicK u₀ = (27 / 4 : ℝ) * ‖u₀‖ ^ 2 := by
  rw [cubicK]

theorem cubicK_nonneg {A : Type*} [SeminormedAddGroup A] (u₀ : A) : 0 ≤ cubicK u₀ := by
  rw [cubicK_def]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

private lemma cubicSeq_mul_pow_le {A : Type*} [SeminormedAddGroup A] (u₀ : A) (μ : ℝ)
    (hμ : 0 ≤ μ) (n : ℕ) :
    cubicSeq ‖u₀‖ n * μ ^ n ≤ cubicNu u₀ * (cubicK u₀ * μ) ^ n := by
  calc
    cubicSeq ‖u₀‖ n * μ ^ n
        ≤ ((3 / 2 : ℝ) * ‖u₀‖ * ((27 / 4 : ℝ) * ‖u₀‖ ^ 2) ^ n) * μ ^ n :=
          mul_le_mul_of_nonneg_right (cubicSeq_le (norm_nonneg u₀) n) (pow_nonneg hμ n)
    _ = cubicNu u₀ * (cubicK u₀ * μ) ^ n := by
          rw [cubicNu_def, cubicK_def, mul_pow]
          ring

/-- Inductive majorant bound (eq. (144)) for `bornInteriorOp`:
`‖bornInteriorOp hΩ k hG u₀ n‖ ≤ cubicSeq ‖u₀‖ n * (kernelMu Ω k G)^n`. -/
theorem norm_bornInteriorOp_le_cubicSeq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖bornInteriorOp hΩ k hG u₀ n‖ ≤ cubicSeq ‖u₀‖ n * kernelMu Ω k G ^ n :=
  norm_cubicBornSeqOp_le_cubicSeq (bornBilinearOp hΩ k hG) u₀ (kernelMu_nonneg Ω k G)
    (norm_bornBilinearOp_apply_le hΩ k hG) n

/-- Inductive majorant bound (eq. (144)) for `bornBoundaryOp`:
`‖bornBoundaryOp hΩ k hG u₀ n‖ ≤ cubicSeq ‖u₀‖ n * (kernelMu Ω k G)^n`. -/
theorem norm_bornBoundaryOp_le_cubicSeq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖bornBoundaryOp hΩ k hG u₀ n‖ ≤ cubicSeq ‖u₀‖ n * kernelMu Ω k G ^ n := by
  rw [bornBoundaryOp_def]
  calc
    ‖(boundaryRestrictCLM Ω).compContinuousMultilinearMap (bornInteriorOp hΩ k hG u₀ n)‖
        ≤ ‖boundaryRestrictCLM Ω‖ * ‖bornInteriorOp hΩ k hG u₀ n‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖bornInteriorOp hΩ k hG u₀ n‖ :=
          mul_le_mul_of_nonneg_right (norm_boundaryRestrictCLM_le Ω)
            (norm_nonneg (bornInteriorOp hΩ k hG u₀ n))
    _ = ‖bornInteriorOp hΩ k hG u₀ n‖ := one_mul _
    _ ≤ cubicSeq ‖u₀‖ n * kernelMu Ω k G ^ n := norm_bornInteriorOp_le_cubicSeq hΩ k hG u₀ n

/-- Inductive majorant bound for `bornInteriorSingleOp`. -/
theorem norm_bornInteriorSingleOp_le_cubicSeq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (n : ℕ) :
    ‖bornInteriorSingleOp hΩ k hG u₀ n‖ ≤ cubicSeq ‖u₀‖ n * kernelMu Ω k G ^ n :=
  norm_cubicBornSeqOp_le_cubicSeq (bornBilinearSingleOp hΩ k hG) u₀ (kernelMu_nonneg Ω k G)
    (norm_bornBilinearSingleOp_apply_le hΩ k hG) n

/-- Inductive majorant bound for `bornInteriorOpUnsigned`. -/
theorem norm_bornInteriorOpUnsigned_le_cubicSeq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖bornInteriorOpUnsigned hΩ k hG u₀ n‖ ≤ cubicSeq ‖u₀‖ n * kernelMu Ω k G ^ n :=
  norm_cubicBornSeqOp_le_cubicSeq (bornBilinearOpUnsigned hΩ k hG) u₀ (kernelMu_nonneg Ω k G)
    (fun v β ↦ ((bornBilinearOpUnsigned hΩ k hG).le_opNorm₂ v β).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_bornBilinearOpUnsigned_le hΩ k hG) (norm_nonneg v))
        (norm_nonneg β)))
    n

/-- Inductive majorant bound for `bornBoundaryOpUnsigned`. -/
theorem norm_bornBoundaryOpUnsigned_le_cubicSeq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖bornBoundaryOpUnsigned hΩ k hG u₀ n‖ ≤ cubicSeq ‖u₀‖ n * kernelMu Ω k G ^ n := by
  rw [bornBoundaryOpUnsigned]
  calc
    ‖(boundaryRestrictCLM Ω).compContinuousMultilinearMap
        (bornInteriorOpUnsigned hΩ k hG u₀ n)‖
        ≤ ‖boundaryRestrictCLM Ω‖ * ‖bornInteriorOpUnsigned hΩ k hG u₀ n‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖bornInteriorOpUnsigned hΩ k hG u₀ n‖ :=
          mul_le_mul_of_nonneg_right (norm_boundaryRestrictCLM_le Ω)
            (norm_nonneg (bornInteriorOpUnsigned hΩ k hG u₀ n))
    _ = ‖bornInteriorOpUnsigned hΩ k hG u₀ n‖ := one_mul _
    _ ≤ cubicSeq ‖u₀‖ n * kernelMu Ω k G ^ n :=
          norm_bornInteriorOpUnsigned_le_cubicSeq hΩ k hG u₀ n

/-- Inductive majorant bound for `bornInteriorSingleOpUnsigned`. -/
theorem norm_bornInteriorSingleOpUnsigned_le_cubicSeq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (n : ℕ) :
    ‖bornInteriorSingleOpUnsigned hΩ k hG u₀ n‖ ≤ cubicSeq ‖u₀‖ n * kernelMu Ω k G ^ n :=
  norm_cubicBornSeqOp_le_cubicSeq (bornBilinearSingleOpUnsigned hΩ k hG) u₀
    (kernelMu_nonneg Ω k G) (norm_bornBilinearSingleOpUnsigned_apply_le hΩ k hG) n

/-- Interior operator bound `‖bornInteriorOp ... n‖ ≤ cubicNu u₀ * (cubicK u₀ * kernelMu Ω k G)^n`
from Proposition 2 (`forwardopbounds`). -/
theorem norm_bornInteriorOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖bornInteriorOp hΩ k hG u₀ n‖ ≤ cubicNu u₀ * (cubicK u₀ * kernelMu Ω k G) ^ n :=
  (norm_bornInteriorOp_le_cubicSeq hΩ k hG u₀ n).trans
    (cubicSeq_mul_pow_le u₀ (kernelMu Ω k G) (kernelMu_nonneg Ω k G) n)

/-- **Proposition 2 (`forwardopbounds`, `nonlninearonly.tex:137-140`)**:
The forward boundary operator `K_n = bornBoundaryOp hΩ k hG u₀ n` satisfies
`‖K_n‖ ≤ cubicNu u₀ * (cubicK u₀ * kernelMu Ω k G)^n`. -/
theorem forwardopbounds {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖bornBoundaryOp hΩ k hG u₀ n‖ ≤ cubicNu u₀ * (cubicK u₀ * kernelMu Ω k G) ^ n :=
  (norm_bornBoundaryOp_le_cubicSeq hΩ k hG u₀ n).trans
    (cubicSeq_mul_pow_le u₀ (kernelMu Ω k G) (kernelMu_nonneg Ω k G) n)

/-- Single-source Proposition 2 bound:
`‖bornInteriorSingleOp ... n‖ ≤ cubicNu u₀ * (cubicK u₀ * kernelMu Ω k G)^n`. -/
theorem norm_bornInteriorSingleOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (n : ℕ) :
    ‖bornInteriorSingleOp hΩ k hG u₀ n‖ ≤ cubicNu u₀ * (cubicK u₀ * kernelMu Ω k G) ^ n :=
  (norm_bornInteriorSingleOp_le_cubicSeq hΩ k hG u₀ n).trans
    (cubicSeq_mul_pow_le u₀ (kernelMu Ω k G) (kernelMu_nonneg Ω k G) n)

/-- On any nonempty smooth bounded domain `Ω`, `LInfty Ω` is nontrivial. -/
theorem nontrivial_LInfty_of_nonempty {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty) :
    Nontrivial (LInfty Ω) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict Ω) :=
    isFiniteMeasure_restrict_of_smooth hΩ
  let c : LInfty Ω := MeasureTheory.Lp.const ⊤ (MeasureTheory.volume.restrict Ω) (1 : ℝ)
  have hne_zero : c ≠ 0 := by
    intro h0
    have h1 : (c : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[MeasureTheory.volume.restrict Ω]
        fun _ ↦ (1 : ℝ) :=
      MeasureTheory.Lp.coeFn_const ⊤ (MeasureTheory.volume.restrict Ω) (1 : ℝ)
    have h2 : (c : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[MeasureTheory.volume.restrict Ω] 0 := by
      rw [h0]
      exact MeasureTheory.Lp.coeFn_zero ℝ ⊤ (MeasureTheory.volume.restrict Ω)
    have h3 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =ᵐ[MeasureTheory.volume.restrict Ω]
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) := h1.symm.trans h2
    have hnull : (MeasureTheory.volume.restrict Ω) Set.univ = 0 := by
      convert ae_iff.mp h3
      simp
    have hpos : 0 < (MeasureTheory.volume.restrict Ω) Set.univ := by
      rw [Measure.restrict_apply_univ]
      exact hΩ.isOpen.measure_pos MeasureTheory.volume hne
    exact hpos.ne' hnull
  exact ⟨⟨c, 0, hne_zero⟩⟩

/-- Multilinear operator norm formula (eq. (135)) for `bornBoundaryOp`. -/
theorem bornBoundaryOp_opNorm_eq_iSup_nonzero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖bornBoundaryOp hΩ k hG u₀ n‖ =
      ⨆ (m : Fin n → {x : LInfty Ω // x ≠ 0}),
        ‖bornBoundaryOp hΩ k hG u₀ n (fun i ↦ (m i).1)‖ / ∏ i, ‖(m i).1‖ := by
  have : Nontrivial (LInfty Ω) := nontrivial_LInfty_of_nonempty hΩ hne
  exact opNorm_eq_iSup_nonzero hn (bornBoundaryOp hΩ k hG u₀ n)

end ForwardOperatorBounds

section BornSeriesConvergence

variable {d : ℕ}

theorem inv_cubicK_mul_eq {A : Type*} [SeminormedAddGroup A]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : A) :
    1 / (cubicK u₀ * kernelMu Ω k G) = 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) := by
  rw [cubicK_def]
  have h : ((27 / 4 : ℝ) * ‖u₀‖ ^ 2) * kernelMu Ω k G =
      (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) / 4 := by ring
  rw [h, one_div_div]

private lemma contractionConst_lt_one_of_inv_cubicK_lt {A : Type*} [SeminormedAddGroup A]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : A) (β : LInfty Ω)
    (hβ : ‖β‖ < 1 / (cubicK u₀ * kernelMu Ω k G)) :
    cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1 := by
  have hpos : 0 < 1 / (cubicK u₀ * kernelMu Ω k G) := lt_of_le_of_lt (norm_nonneg β) hβ
  have hden : 0 < cubicK u₀ * kernelMu Ω k G := by
    by_contra hle
    push Not at hle
    have hle0 : 1 / (cubicK u₀ * kernelMu Ω k G) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos zero_le_one hle
    linarith
  exact (lt_div_iff₀' hden).mp hβ

private lemma norm_diag_le_cubicGeom {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (K : ∀ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A)
    {ν μ : ℝ} (hK : ∀ n, ‖K n‖ ≤ ν * μ ^ n) (β : E) (n : ℕ) :
    ‖K n (fun _ ↦ β)‖ ≤ ν * (μ * ‖β‖) ^ n := by
  calc
    ‖K n (fun _ ↦ β)‖ ≤ ‖K n‖ * ∏ _i : Fin n, ‖β‖ := (K n).le_opNorm _
    _ = ‖K n‖ * ‖β‖ ^ n := by simp [Finset.prod_const]
    _ ≤ (ν * μ ^ n) * ‖β‖ ^ n :=
          mul_le_mul_of_nonneg_right (hK n) (pow_nonneg (norm_nonneg β) n)
    _ = ν * (μ * ‖β‖) ^ n := by rw [mul_assoc, ← mul_pow]

private lemma norm_diag_le_cubicSeq_mul {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (K : ∀ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A)
    {ν₀ μ : ℝ} (hK : ∀ n, ‖K n‖ ≤ cubicSeq ν₀ n * μ ^ n) (β : E) (n : ℕ) :
    ‖K n (fun _ ↦ β)‖ ≤ cubicSeq ν₀ n * (μ * ‖β‖) ^ n := by
  calc
    ‖K n (fun _ ↦ β)‖ ≤ ‖K n‖ * ∏ _i : Fin n, ‖β‖ := (K n).le_opNorm _
    _ = ‖K n‖ * ‖β‖ ^ n := by simp [Finset.prod_const]
    _ ≤ (cubicSeq ν₀ n * μ ^ n) * ‖β‖ ^ n :=
          mul_le_mul_of_nonneg_right (hK n) (pow_nonneg (norm_nonneg β) n)
    _ = cubicSeq ν₀ n * (μ * ‖β‖) ^ n := by rw [mul_assoc, ← mul_pow]

private lemma summable_norm_of_geom_bound {A : Type*} [NormedAddCommGroup A]
    {f : ℕ → A} {ν q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hf : ∀ n, ‖f n‖ ≤ ν * q ^ n) :
    Summable fun n ↦ ‖f n‖ :=
  ((summable_geometric_of_lt_one hq0 hq1).mul_left ν).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hf

theorem summable_norm_bornSeries_of_mul_lt_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hβ : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Summable fun n ↦ ‖bornInteriorOp hΩ k hG u₀ n (fun _ ↦ β)‖ :=
  summable_norm_of_geom_bound
    (mul_nonneg (mul_nonneg (cubicK_nonneg u₀) (kernelMu_nonneg Ω k G)) (norm_nonneg β)) hβ
    (norm_diag_le_cubicGeom (bornInteriorOp hΩ k hG u₀) (norm_bornInteriorOp_le hΩ k hG u₀) β)

theorem bornSeries_summable_of_mul_lt_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hβ : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Summable fun n ↦ bornInteriorOp hΩ k hG u₀ n (fun _ ↦ β) := by
  have : CompleteSpace (C(closure Ω × frontier Ω, ℝ)) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (closure Ω × frontier Ω) ℝ).completeSpace
  exact (summable_norm_bornSeries_of_mul_lt_one hΩ k hG u₀ β hβ).of_norm

theorem bornSeries_summable {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 1 / (cubicK u₀ * kernelMu Ω k G)) :
    Summable fun n ↦ bornInteriorOp hΩ k hG u₀ n (fun _ ↦ β) :=
  bornSeries_summable_of_mul_lt_one hΩ k hG u₀ β
    (contractionConst_lt_one_of_inv_cubicK_lt Ω k G u₀ β hβ)

theorem summable_norm_bornBoundarySeries_of_mul_lt_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hβ : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Summable fun n ↦ ‖bornBoundaryOp hΩ k hG u₀ n (fun _ ↦ β)‖ :=
  summable_norm_of_geom_bound
    (mul_nonneg (mul_nonneg (cubicK_nonneg u₀) (kernelMu_nonneg Ω k G)) (norm_nonneg β)) hβ
    (norm_diag_le_cubicGeom (bornBoundaryOp hΩ k hG u₀) (forwardopbounds hΩ k hG u₀) β)

theorem bornBoundarySeries_summable_of_mul_lt_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hβ : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Summable fun n ↦ bornBoundaryOp hΩ k hG u₀ n (fun _ ↦ β) := by
  have : CompleteSpace (C(frontier Ω × frontier Ω, ℝ)) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (frontier Ω × frontier Ω) ℝ).completeSpace
  exact (summable_norm_bornBoundarySeries_of_mul_lt_one hΩ k hG u₀ β hβ).of_norm

theorem bornBoundarySeries_summable {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 1 / (cubicK u₀ * kernelMu Ω k G)) :
    Summable fun n ↦ bornBoundaryOp hΩ k hG u₀ n (fun _ ↦ β) :=
  bornBoundarySeries_summable_of_mul_lt_one hΩ k hG u₀ β
    (contractionConst_lt_one_of_inv_cubicK_lt Ω k G u₀ β hβ)

theorem summable_norm_bornSingleSeries_of_mul_lt_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Summable fun n ↦ ‖bornInteriorSingleOp hΩ k hG u₀ n (fun _ ↦ β)‖ :=
  summable_norm_of_geom_bound
    (mul_nonneg (mul_nonneg (cubicK_nonneg u₀) (kernelMu_nonneg Ω k G)) (norm_nonneg β)) hβ
    (norm_diag_le_cubicGeom (bornInteriorSingleOp hΩ k hG u₀)
      (norm_bornInteriorSingleOp_le hΩ k hG u₀) β)

theorem bornSingleSeries_summable_of_mul_lt_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Summable fun n ↦ bornInteriorSingleOp hΩ k hG u₀ n (fun _ ↦ β) := by
  have : CompleteSpace C(closure Ω, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (closure Ω) ℝ).completeSpace
  exact (summable_norm_bornSingleSeries_of_mul_lt_one hΩ k hG u₀ β hβ).of_norm

theorem bornSingleSeries_summable {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 1 / (cubicK u₀ * kernelMu Ω k G)) :
    Summable fun n ↦ bornInteriorSingleOp hΩ k hG u₀ n (fun _ ↦ β) :=
  bornSingleSeries_summable_of_mul_lt_one hΩ k hG u₀ β
    (contractionConst_lt_one_of_inv_cubicK_lt Ω k G u₀ β hβ)

theorem bornSingleSeriesUnsigned_summable_of_mul_lt_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Summable fun n ↦ bornInteriorSingleOpUnsigned hΩ k hG u₀ n (fun _ ↦ β) := by
  have : CompleteSpace C(closure Ω, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (closure Ω) ℝ).completeSpace
  have hle : ∀ n, ‖bornInteriorSingleOpUnsigned hΩ k hG u₀ n‖ ≤
      cubicNu u₀ * (cubicK u₀ * kernelMu Ω k G) ^ n := fun n ↦
    (norm_bornInteriorSingleOpUnsigned_le_cubicSeq hΩ k hG u₀ n).trans
      (cubicSeq_mul_pow_le u₀ (kernelMu Ω k G) (kernelMu_nonneg Ω k G) n)
  exact (summable_norm_of_geom_bound
    (mul_nonneg (mul_nonneg (cubicK_nonneg u₀) (kernelMu_nonneg Ω k G)) (norm_nonneg β)) hβ
    (norm_diag_le_cubicGeom (bornInteriorSingleOpUnsigned hΩ k hG u₀) hle β)).of_norm

theorem bornSingleSeriesUnsigned_summable {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 1 / (cubicK u₀ * kernelMu Ω k G)) :
    Summable fun n ↦ bornInteriorSingleOpUnsigned hΩ k hG u₀ n (fun _ ↦ β) :=
  bornSingleSeriesUnsigned_summable_of_mul_lt_one hΩ k hG u₀ β
    (contractionConst_lt_one_of_inv_cubicK_lt Ω k G u₀ β hβ)

private lemma norm_tsum_succ_lt_of_cubicSeq {E A : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (K : ∀ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A)
    {ν₀ μ : ℝ} (hν : 0 < ν₀) (hμ : 0 < μ) (hK : ∀ n, ‖K n‖ ≤ cubicSeq ν₀ n * μ ^ n)
    {β : E} (hβ : ‖β‖ < 4 / (27 * μ * ν₀ ^ 2))
    (hs_norm : Summable fun n ↦ ‖K (n + 1) (fun _ ↦ β)‖) :
    ‖∑' n, K (n + 1) (fun _ ↦ β)‖ < ν₀ / 2 := by
  let x : ℝ := μ * ‖β‖
  have hx0 : 0 ≤ x := mul_nonneg hμ.le (norm_nonneg β)
  have hx : x < 4 / (27 * ν₀ ^ 2) := by
    have hden1 : 0 < 27 * μ * ν₀ ^ 2 := by positivity
    have hden2 : 0 < 27 * ν₀ ^ 2 := by positivity
    rw [lt_div_iff₀ hden2]
    have hmul := (lt_div_iff₀ hden1).mp hβ
    calc
      x * (27 * ν₀ ^ 2) = ‖β‖ * (27 * μ * ν₀ ^ 2) := by dsimp [x]; ring
      _ < 4 := hmul
  have hgen_sum := cubicGenFun_summable hν hx0 hx
  have hgen_lt := cubicGenFun_lt hν hx0 hx
  have hsplit : ∑' n, cubicSeq ν₀ n * x ^ n =
      ν₀ + ∑' n, cubicSeq ν₀ (n + 1) * x ^ (n + 1) := by
    rw [hgen_sum.tsum_eq_zero_add]
    simp
  have htail_lt : ∑' n, cubicSeq ν₀ (n + 1) * x ^ (n + 1) < ν₀ / 2 := by
    linarith
  have hgen_tail : Summable fun n ↦ cubicSeq ν₀ (n + 1) * x ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hgen_sum
  have hbound : ∑' n, ‖K (n + 1) (fun _ ↦ β)‖ ≤
      ∑' n, cubicSeq ν₀ (n + 1) * x ^ (n + 1) :=
    hs_norm.tsum_le_tsum (fun n ↦ norm_diag_le_cubicSeq_mul K hK β (n + 1)) hgen_tail
  exact (norm_tsum_le_tsum_norm hs_norm).trans_lt (hbound.trans_lt htail_lt)

/-- Tail-sum bound for the single-source Born series: under Proposition 1's bound,
`‖∑' n, bornInteriorSingleOp ... (n + 1) (fun _ ↦ β)‖ < ‖u₀‖ / 2`. -/
theorem norm_tsum_bornInteriorSingleOp_succ_lt {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    ‖∑' n, bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)‖ < ‖u₀‖ / 2 := by
  have hμ := kernelMu_pos_of_norm_lt k u₀ β hβ
  have hu₀ := norm_u0_pos_of_norm_lt k u₀ β hβ
  have hmul : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1 := by
    rw [cubicK_def]
    calc
      (27 / 4 : ℝ) * ‖u₀‖ ^ 2 * kernelMu Ω k G * ‖β‖
          = (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ := by ring
      _ < 1 := contractionConst_lt_one_of_norm_lt k u₀ β hβ
  have hs_norm : Summable fun n ↦
      ‖bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)‖ :=
    (summable_nat_add_iff 1).mpr (summable_norm_bornSingleSeries_of_mul_lt_one hΩ k hG u₀ β hmul)
  exact norm_tsum_succ_lt_of_cubicSeq (bornInteriorSingleOp hΩ k hG u₀) hu₀ hμ
    (norm_bornInteriorSingleOp_le_cubicSeq hΩ k hG u₀) hβ hs_norm

/-- Tail-sum bound for the interior boundary-source Born series:
`‖∑' n, bornInteriorOp ... (n + 1) (fun _ ↦ β)‖ < ‖u₀‖ / 2`. -/
theorem norm_tsum_bornInteriorOp_succ_lt {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    ‖∑' n, bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)‖ < ‖u₀‖ / 2 := by
  have hpos : 0 < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) := lt_of_le_of_lt (norm_nonneg β) hβ
  have hdenom : 0 < 27 * kernelMu Ω k G * ‖u₀‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hdiv : 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by norm_num) hle
    linarith
  have hμ : 0 < kernelMu Ω k G := by
    rcases lt_or_eq_of_le (kernelMu_nonneg Ω k G) with h | heq
    · exact h
    · rw [← heq, mul_zero, zero_mul] at hdenom; linarith
  have hu₀ : 0 < ‖u₀‖ := by
    rcases lt_or_eq_of_le (norm_nonneg u₀) with h | heq
    · exact h
    · rw [← heq] at hdenom; norm_num at hdenom
  have hmul : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1 := by
    have hβ' := (lt_div_iff₀ hdenom).mp hβ
    rw [cubicK_def]
    calc
      (27 / 4 : ℝ) * ‖u₀‖ ^ 2 * kernelMu Ω k G * ‖β‖
          = (‖β‖ * (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) / 4 := by ring
      _ < 4 / 4 := div_lt_div_of_pos_right hβ' (by norm_num)
      _ = 1 := by norm_num
  have hs_norm : Summable fun n ↦
      ‖bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)‖ :=
    (summable_nat_add_iff 1).mpr (summable_norm_bornSeries_of_mul_lt_one hΩ k hG u₀ β hmul)
  exact norm_tsum_succ_lt_of_cubicSeq (bornInteriorOp hΩ k hG u₀) hu₀ hμ
    (norm_bornInteriorOp_le_cubicSeq hΩ k hG u₀) hβ hs_norm

private lemma tsum_pow_three_eq_tsum_sum_cubicCompositions {A : Type*} [NormedCommRing A]
    [CompleteSpace A] {a : ℕ → A} (ha : Summable fun n ↦ ‖a n‖) :
    Summable (fun n ↦ ∑ i ∈ cubicCompositions n, a (i 0) * a (i 1) * a (i 2)) ∧
      (∑' n, a n) ^ 3 =
        ∑' n, ∑ i ∈ cubicCompositions n, a (i 0) * a (i 1) * a (i 2) := by
  have h2_norm : Summable fun p : ℕ × ℕ ↦ ‖a p.1 * a p.2‖ :=
    (ha.mul_of_nonneg ha (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun p ↦ norm_mul_le _ _)
  have h3_norm : Summable fun q : (ℕ × ℕ) × ℕ ↦ ‖(a q.1.1 * a q.1.2) * a q.2‖ :=
    (h2_norm.mul_of_nonneg ha (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun q ↦ norm_mul_le _ _)
  let e3 : (Fin 3 → ℕ) ≃ (ℕ × ℕ) × ℕ :=
    { toFun := fun i ↦ ((i 0, i 1), i 2)
      invFun := fun q ↦ ![q.1.1, q.1.2, q.2]
      left_inv := fun i ↦ by ext j; fin_cases j <;> rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hpi_norm : Summable fun i : Fin 3 → ℕ ↦ ‖a (i 0) * a (i 1) * a (i 2)‖ := by
    exact (e3.summable_iff.mpr h3_norm).congr fun i ↦ by rfl
  let equiv : (Σ n : ℕ, cubicCompositions n) ≃ (Fin 3 → ℕ) :=
    { toFun := fun p ↦ p.2.1
      invFun := fun i ↦
        ⟨i 0 + i 1 + i 2, ⟨i, mem_cubicCompositions.mpr (Fin.sum_univ_three i)⟩⟩
      left_inv := fun ⟨n, ⟨i, hi⟩⟩ ↦ by
        have hn : i 0 + i 1 + i 2 = n :=
          (Fin.sum_univ_three i).symm.trans (mem_cubicCompositions.mp hi)
        subst hn
        rfl
      right_inv := fun _ ↦ rfl }
  have hsum_sig : Summable
      (fun p : Σ n : ℕ, cubicCompositions n ↦ a (p.2.1 0) * a (p.2.1 1) * a (p.2.1 2)) :=
    equiv.summable_iff.mpr hpi_norm.of_norm
  have hfib : ∀ n : ℕ,
      (∑' i : cubicCompositions n, a (i.1 0) * a (i.1 1) * a (i.1 2)) =
        ∑ i ∈ cubicCompositions n, a (i 0) * a (i 1) * a (i 2) := fun n ↦ by
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (cubicCompositions n) (fun i ↦ a (i 0) * a (i 1) * a (i 2))
  refine ⟨(hsum_sig.sigma' fun _ ↦ (hasSum_fintype _).summable).congr hfib, ?_⟩
  calc
    (∑' n, a n) ^ 3 = ((∑' n, a n) * (∑' n, a n)) * (∑' n, a n) := by ring
    _ = (∑' p : ℕ × ℕ, a p.1 * a p.2) * (∑' n, a n) := by
          rw [tsum_mul_tsum_of_summable_norm ha ha]
    _ = ∑' q : (ℕ × ℕ) × ℕ, (a q.1.1 * a q.1.2) * a q.2 :=
          tsum_mul_tsum_of_summable_norm h2_norm ha
    _ = ∑' i : Fin 3 → ℕ, a (i 0) * a (i 1) * a (i 2) :=
          (e3.tsum_eq fun q ↦ (a q.1.1 * a q.1.2) * a q.2).symm
    _ = ∑' p : Σ n : ℕ, cubicCompositions n, a (p.2.1 0) * a (p.2.1 1) * a (p.2.1 2) :=
          (equiv.tsum_eq fun i ↦ a (i 0) * a (i 1) * a (i 2)).symm
    _ = ∑' n, ∑ i ∈ cubicCompositions n, a (i 0) * a (i 1) * a (i 2) := by
          rw [Summable.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable) hsum_sig]
          exact tsum_congr hfib

/-- Fixed-point property of the single-source Born series sum under the non-division condition
`cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1`. -/
theorem isFixedPt_bornSingleSeriesSum {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Function.IsFixedPt (kerrFixedPointOp hΩ k hG u₀ β)
      (u₀ + ∑' n, bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)) := by
  have : CompleteSpace C(closure Ω, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (closure Ω) ℝ).completeSpace
  let a : ℕ → C(closure Ω, ℝ) := fun n ↦ bornInteriorSingleOp hΩ k hG u₀ n (fun _ ↦ β)
  have ha_norm : Summable fun n ↦ ‖a n‖ :=
    summable_norm_bornSingleSeries_of_mul_lt_one hΩ k hG u₀ β hβ
  have ha : Summable a := ha_norm.of_norm
  have h0 : a 0 = u₀ := by simp [a]
  have hu_eq : u₀ + ∑' n, a (n + 1) = ∑' n, a n := by
    rw [ha.tsum_eq_zero_add, h0]
  obtain ⟨hs_comp, hpow⟩ := tsum_pow_three_eq_tsum_sum_cubicCompositions ha_norm
  let L : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ) := (bornBilinearSingleOp hΩ k hG).flip β
  have hL_apply : ∀ v, L v = bornBilinearSingleOp hΩ k hG v β := fun _ ↦ rfl
  rw [Function.IsFixedPt, kerrFixedPointOp_def, hu_eq, hpow, ← hL_apply,
    L.map_tsum hs_comp]
  have hterm : ∀ n, L (∑ i ∈ cubicCompositions n, a (i 0) * a (i 1) * a (i 2)) = a (n + 1) := by
    intro n
    rw [hL_apply]
    exact (bornInteriorSingleOp_diag_succ hΩ k hG u₀ n β).symm
  simp_rw [hterm]
  rw [← h0, ← ha.tsum_eq_zero_add]

/-- Non-division fixed-point agreement: under `(27 / 4) * kernelMu Ω k G * ‖u₀‖^2 * ‖β‖ < 1`,
the single-source Born series sum agrees with `kerrFixedPointOfMul`. -/
theorem bornSeriesSum_eq_kerrFixedPointOfMul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1) :
    u₀ + ∑' n, bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) =
      kerrFixedPointOfMul hΩ k hG u₀ β hβ := by
  have hmul : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1 := by
    rw [cubicK_def]
    calc
      (27 / 4 : ℝ) * ‖u₀‖ ^ 2 * kernelMu Ω k G * ‖β‖
          = (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ := by ring
      _ < 1 := hβ
  have hfix := isFixedPt_bornSingleSeriesSum hΩ k hG u₀ β hmul
  have hmem : u₀ + ∑' n, bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) ∈
      Metric.closedBall u₀ (‖u₀‖ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    rcases eq_or_lt_of_le (norm_nonneg u₀) with hu0_zero | hu0_pos
    · have hzero : ∀ n, bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) = 0 := by
        intro n
        have hle := norm_diag_le_cubicSeq_mul (bornInteriorSingleOp hΩ k hG u₀)
          (norm_bornInteriorSingleOp_le_cubicSeq hΩ k hG u₀) β (n + 1)
        have hseq : cubicSeq ‖u₀‖ (n + 1) ≤ 0 := by
          have hle_seq := cubicSeq_le (norm_nonneg u₀) (n + 1)
          rw [← hu0_zero] at hle_seq ⊢
          simpa using hle_seq
        have hnorm0 : ‖bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)‖ ≤ 0 :=
          hle.trans (mul_nonpos_of_nonpos_of_nonneg hseq
            (pow_nonneg (mul_nonneg (kernelMu_nonneg Ω k G) (norm_nonneg β)) _))
        exact norm_le_zero_iff.mp hnorm0
      simp [hzero, ← hu0_zero]
    · rcases eq_or_lt_of_le (kernelMu_nonneg Ω k G) with hμ_zero | hμ_pos
      · have hzero : ∀ n, bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) = 0 := by
          intro n
          have hle := norm_bornInteriorSingleOp_le_cubicSeq hΩ k hG u₀ (n + 1)
          rw [← hμ_zero, zero_pow (Nat.succ_ne_zero n), mul_zero] at hle
          have happly : ‖bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)‖ ≤ 0 := by
            have := (bornInteriorSingleOp hΩ k hG u₀ (n + 1)).le_opNorm (fun _ ↦ β)
            calc
              ‖bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)‖
                  ≤ ‖bornInteriorSingleOp hΩ k hG u₀ (n + 1)‖ * ∏ _i : Fin (n + 1), ‖β‖ := this
              _ ≤ 0 * ∏ _i : Fin (n + 1), ‖β‖ :=
                    mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              _ = 0 := zero_mul _
          exact norm_le_zero_iff.mp happly
        simp_rw [hzero]
        rw [tsum_zero, norm_zero]
        positivity
      · have hβ_lt : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) := by
          have hden : 0 < 27 * kernelMu Ω k G * ‖u₀‖ ^ 2 := by positivity
          rw [lt_div_iff₀ hden]
          calc
            ‖β‖ * (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)
                = 4 * ((27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖) := by ring
            _ < 4 * 1 := mul_lt_mul_of_pos_left hβ (by norm_num)
            _ = 4 := mul_one 4
        have hlt := norm_tsum_bornInteriorSingleOp_succ_lt hΩ k hG u₀ β hβ_lt
        exact hlt.le
  exact eq_kerrFixedPointOfMul_of_mem_closedBall hΩ k hG u₀ β hβ hmem hfix

/-- **Fixed-point agreement (`nonlninearonly.tex:131`, `171-176`)**:
For `‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖^2)` (equivalently
`‖β‖ < 1 / (cubicK u₀ * kernelMu Ω k G)`),
the forward Born series converges in `C(closure Ω, ℝ)` to the unique fixed point
`kerrFixedPoint` of Proposition 1. -/
theorem bornSeriesSum_eq_kerrFixedPoint {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    u₀ + ∑' n, bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) =
      kerrFixedPoint hΩ k hG u₀ β hβ := by
  rw [kerrFixedPoint_def]
  exact bornSeriesSum_eq_kerrFixedPointOfMul hΩ k hG u₀ β _

/-- Boundary-data `HasSum` identity for the product Born series sum:
`HasSum (fun n ↦ bornBoundaryOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)) (boundaryRestrictCLM Ω (u - u₀))`
where `u = u₀ + ∑' n, bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)`. -/
theorem hasSum_bornBoundaryOp_of_prodSeries {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hβ : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    let u : C(closure Ω × frontier Ω, ℝ) :=
      u₀ + ∑' n, bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)
    HasSum (fun n ↦ bornBoundaryOp hΩ k hG u₀ (n + 1) (fun _ ↦ β))
      (boundaryRestrictCLM Ω (u - u₀)) := by
  intro u
  have hs : Summable fun n ↦ bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) :=
    (summable_nat_add_iff 1).mpr (bornSeries_summable_of_mul_lt_one hΩ k hG u₀ β hβ)
  have hsub : u - u₀ = ∑' n, bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) := by
    dsimp [u]; abel
  have hhas : HasSum (fun n ↦ bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)) (u - u₀) := by
    rw [hsub]; exact hs.hasSum
  exact hhas.map (boundaryRestrictCLM Ω) (boundaryRestrictCLM Ω).continuous

/-- Fiberwise fixed-point agreement and boundary-data identity: if
`u : C(closure Ω × frontier Ω, ℝ)` solves the Kerr fixed-point equation on each boundary-source
slice inside `Metric.closedBall (boundarySourceSlice u₀ z) (‖boundarySourceSlice u₀ z‖ / 2)`,
then `u` equals the interior Born series sum and `φ = boundaryRestrictCLM Ω (u - u₀)` has sum
`∑' n, bornBoundaryOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)`. -/
theorem hasSum_bornBoundaryOp_of_fiber_fixedPt {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ u : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2))
    (hu_ball : ∀ z : frontier Ω,
      boundarySourceSlice u z ∈
        Metric.closedBall (boundarySourceSlice u₀ z) (‖boundarySourceSlice u₀ z‖ / 2))
    (hu_fix : ∀ z : frontier Ω,
      Function.IsFixedPt (kerrFixedPointOp hΩ k hG (boundarySourceSlice u₀ z) β)
        (boundarySourceSlice u z)) :
    u = u₀ + ∑' n, bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) ∧
      HasSum (fun n ↦ bornBoundaryOp hΩ k hG u₀ (n + 1) (fun _ ↦ β))
        (boundaryRestrictCLM Ω (u - u₀)) := by
  have hmul : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1 := by
    rw [← inv_cubicK_mul_eq Ω k G u₀] at hβ
    exact contractionConst_lt_one_of_inv_cubicK_lt Ω k G u₀ β hβ
  have hs_prod : Summable fun n ↦ bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) :=
    (summable_nat_add_iff 1).mpr (bornSeries_summable_of_mul_lt_one hΩ k hG u₀ β hmul)
  have hu_eq : u = u₀ + ∑' n, bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) := by
    ext ⟨x, z⟩
    have hslice_mul :
        (27 / 4 : ℝ) * kernelMu Ω k G * ‖boundarySourceSlice u₀ z‖ ^ 2 * ‖β‖ < 1 := by
      have hle : ‖boundarySourceSlice u₀ z‖ ≤ ‖u₀‖ := norm_boundarySourceSlice_le u₀ z
      have hle2 : ‖boundarySourceSlice u₀ z‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (boundarySourceSlice u₀ z), norm_nonneg u₀]) hle
      have hμ := kernelMu_nonneg Ω k G
      calc
        (27 / 4 : ℝ) * kernelMu Ω k G * ‖boundarySourceSlice u₀ z‖ ^ 2 * ‖β‖
            ≤ (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ := by
              gcongr
        _ = cubicK u₀ * kernelMu Ω k G * ‖β‖ := by rw [cubicK_def]; ring
        _ < 1 := hmul
    have hu_z : boundarySourceSlice u z =
        kerrFixedPointOfMul hΩ k hG (boundarySourceSlice u₀ z) β hslice_mul :=
      eq_kerrFixedPointOfMul_of_mem_closedBall hΩ k hG (boundarySourceSlice u₀ z) β hslice_mul
        (hu_ball z) (hu_fix z)
    have hser_z : boundarySourceSlice u₀ z +
        ∑' n, bornInteriorSingleOp hΩ k hG (boundarySourceSlice u₀ z) (n + 1) (fun _ ↦ β) =
        kerrFixedPointOfMul hΩ k hG (boundarySourceSlice u₀ z) β hslice_mul :=
      bornSeriesSum_eq_kerrFixedPointOfMul hΩ k hG (boundarySourceSlice u₀ z) β hslice_mul
    have hmap : boundarySourceSliceCLM z (∑' n, bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)) =
        ∑' n, boundarySourceSliceCLM z (bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)) :=
      (boundarySourceSliceCLM z).map_tsum hs_prod
    have hterm : ∀ n,
        boundarySourceSliceCLM z (bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)) =
          bornInteriorSingleOp hΩ k hG (boundarySourceSlice u₀ z) (n + 1) (fun _ ↦ β) := by
      intro n
      ext y
      exact bornInteriorOp_apply_pair hΩ k hG u₀ (n + 1) (fun _ ↦ β) y z
    have hev : u (x, z) =
        (boundarySourceSlice u₀ z +
          ∑' n, bornInteriorSingleOp hΩ k hG (boundarySourceSlice u₀ z) (n + 1)
            (fun _ ↦ β)) x := by
      change boundarySourceSlice u z x = _
      rw [hu_z, ← hser_z]
    rw [hev, ContinuousMap.add_apply, boundarySourceSlice_apply, ContinuousMap.add_apply]
    congr 1
    simp_rw [← hterm, ← hmap]
    rfl
  refine ⟨hu_eq, ?_⟩
  rw [hu_eq]
  exact hasSum_bornBoundaryOp_of_prodSeries hΩ k hG u₀ β hmul

/-- **Corollary (`nonlninearonly.tex:171-176`)**:
For `‖β‖ < 1 / (cubicK u₀ * kernelMu Ω k G)` (equivalently
`‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖^2)`), both the single-source and product forward Born
series converge in `C(closure Ω)` / `C(closure Ω × frontier Ω)` and the boundary Born series
converges in `C(frontier Ω × frontier Ω)`, with the single-source Born series sum matching
`kerrFixedPoint`. -/
theorem born_corollary {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 1 / (cubicK u₀ * kernelMu Ω k G)) :
    Summable (fun n ↦ bornInteriorSingleOp hΩ k hG u₀ n (fun _ ↦ β)) ∧
      ‖∑' n, bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)‖ < ‖u₀‖ / 2 ∧
      u₀ + ∑' n, bornInteriorSingleOp hΩ k hG u₀ (n + 1) (fun _ ↦ β) =
        kerrFixedPoint hΩ k hG u₀ β ((inv_cubicK_mul_eq Ω k G u₀) ▸ hβ) := by
  have hβ' : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) :=
    (inv_cubicK_mul_eq Ω k G u₀) ▸ hβ
  exact ⟨bornSingleSeries_summable hΩ k hG u₀ β hβ,
    norm_tsum_bornInteriorSingleOp_succ_lt hΩ k hG u₀ β hβ',
    bornSeriesSum_eq_kerrFixedPoint hΩ k hG u₀ β hβ'⟩

end BornSeriesConvergence

end Papers.arxiv_2410_04998
