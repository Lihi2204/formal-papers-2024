module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas DeFilippis, Shari Moskow, John C
   Schotland, "Nonlinearity helps the convergence of the inverse Born series", arXiv:2410.04998v2,
   https://arxiv.org/abs/2410.04998v2, DOI: https://doi.org/10.1088/1361-6420/ad92a1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sets
public import Papers.arxiv_2410_04998.DomainAndGreen
public import Papers.arxiv_2410_04998.MultilinearBounds
public import Papers.arxiv_2410_04998.InverseBornAbstract

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# General Polynomial Nonlinearities (`arXiv:2410.04998` §5)

This module formalizes Section 5 ("General polynomial nonlinearities", `nonlninearonly.tex`,
lines 232–263) of DeFilippis–Moskow–Schotland (`arXiv:2410.04998`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Polynomial susceptibility space & coordinate operators**: `PolySusceptibility`,
   `polyBornBilinearOp` (carrying the repaired `-k^2` sign), and literal unsigned
   `polyBornBilinearOpUnsigned` (`+k^2`, eq. (247)) for errata verification.
2. **Recursive forward operators**: `polyBornInteriorOp`, `polyBornBoundaryOp`, base/step
   identities (`polyBornInteriorOp_zero`, `polyBornInteriorOp_one`, `polyBornInteriorOp_succ`),
   and literal unsigned variants.
3. **Forward operator bounds & convergence**: `norm_polyBornInteriorOp_le_polySeq`, `polyNu`,
   `polyK`, `norm_polyBornBoundaryOp_le`, `polyBornSeries_summable`,
   `polyBornSeries_eq_integralEquation`, `polyBornSeries_eq_classicalPolySolution`, and
   `polyK_le_mul_norm`.
4. **Inverse Born Series for general polynomials**: `polyIbsC`, `polyIbsRadius`,
   `polyIbsErrorRadius`, `poly_inverseBornSeries_summable`, `poly_inverseBornSeries_error_bound`,
   and the small-data scaling limit `tendsto_polyIbsRadius_atTop`.

(Mixed `(u, \overline{u})` complex polynomial nonlinearities from the remark at lines 265–266 are
formalized in `MixedComplexPolynomial`.)

## Source correspondence

* `nonlninearonly.tex` (`arXiv:2410.04998`, Section 5,
  equations (236)–(263), lines 232–263).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2410_04998

noncomputable section

section SusceptibilityAndBilinear

variable {d : ℕ}

/-- Product susceptibility space `∏_{l=2}^L L^∞(Ω)` for degree-`[2, L]` polynomial
nonlinearities, equipped with the supremum product norm. -/
abbrev PolySusceptibility (Ω : Set (EuclideanSpace ℝ (Fin d))) (L : ℕ) : Type :=
  {l : ℕ // l ∈ Finset.Icc 2 L} → LInfty Ω

/-- Each coordinate `β l` of `β : PolySusceptibility Ω L` has norm bounded by `‖β‖`. -/
theorem norm_polySusceptibility_coord_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {L : ℕ}
    (β : PolySusceptibility Ω L) (l : {l : ℕ // l ∈ Finset.Icc 2 L}) : ‖β l‖ ≤ ‖β‖ :=
  norm_le_pi_norm β l

private noncomputable def coordBilinearOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (B : C(closure Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω →L[ℝ] C(closure Ω × frontier Ω, ℝ))
    (L l : ℕ) :
    C(closure Ω × frontier Ω, ℝ) →L[ℝ]
      PolySusceptibility Ω L →L[ℝ] C(closure Ω × frontier Ω, ℝ) :=
  if hl : l ∈ Finset.Icc 2 L then
    ((ContinuousLinearMap.compL ℝ (PolySusceptibility Ω L) (LInfty Ω)
      (C(closure Ω × frontier Ω, ℝ))).flip
        (ContinuousLinearMap.proj (R := ℝ) (⟨l, hl⟩ : {x : ℕ // x ∈ Finset.Icc 2 L}))).comp B
  else 0

private lemma norm_coordBilinearOp_apply_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    {B : C(closure Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω →L[ℝ] C(closure Ω × frontier Ω, ℝ)}
    {μ : ℝ} (hμ : 0 ≤ μ) (hB : ∀ v β, ‖B v β‖ ≤ μ * ‖v‖ * ‖β‖) (L l : ℕ)
    (v : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L) :
    ‖coordBilinearOp B L l v β‖ ≤ μ * ‖β‖ * ‖v‖ := by
  rw [coordBilinearOp]
  split_ifs with hl
  · change ‖B v (β ⟨l, hl⟩)‖ ≤ μ * ‖β‖ * ‖v‖
    calc
      ‖B v (β ⟨l, hl⟩)‖ ≤ μ * ‖v‖ * ‖β ⟨l, hl⟩‖ := hB v _
      _ ≤ μ * ‖v‖ * ‖β‖ :=
          mul_le_mul_of_nonneg_left (norm_polySusceptibility_coord_le β ⟨l, hl⟩)
            (mul_nonneg hμ (norm_nonneg v))
      _ = μ * ‖β‖ * ‖v‖ := by ring
  · simp only [zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg hμ (norm_nonneg β)) (norm_nonneg v)

/-- Coordinate-extraction bilinear operator `b^{(l)}(v, β⃗) = b(v, β^{(l)})` carrying the
repaired `-k^2` sign (`arXiv:2410.04998`, eqs. (244)–(247)). Returns `0` for `l ∉ [2, L]`. -/
def polyBornBilinearOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L l : ℕ) :
    C(closure Ω × frontier Ω, ℝ) →L[ℝ]
      PolySusceptibility Ω L →L[ℝ] C(closure Ω × frontier Ω, ℝ) :=
  coordBilinearOp (bornBilinearOp hΩ k hG) L l

theorem polyBornBilinearOp_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L l : ℕ) :
    polyBornBilinearOp hΩ k hG L l =
      if hl : l ∈ Finset.Icc 2 L then
        ((ContinuousLinearMap.compL ℝ (PolySusceptibility Ω L) (LInfty Ω)
          (C(closure Ω × frontier Ω, ℝ))).flip
            (ContinuousLinearMap.proj (R := ℝ)
              (⟨l, hl⟩ : {x : ℕ // x ∈ Finset.Icc 2 L}))).comp (bornBilinearOp hΩ k hG)
      else 0 := by rw [polyBornBilinearOp, coordBilinearOp]

@[simp]
theorem polyBornBilinearOp_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L l : ℕ) (v : C(closure Ω × frontier Ω, ℝ))
    (β : PolySusceptibility Ω L) :
    polyBornBilinearOp hΩ k hG L l v β =
      if hl : l ∈ Finset.Icc 2 L then bornBilinearOp hΩ k hG v (β ⟨l, hl⟩) else 0 := by
  rw [polyBornBilinearOp_def]; split_ifs with hl <;> rfl

theorem polyBornBilinearOp_apply_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L l : ℕ} (hl : l ∈ Finset.Icc 2 L)
    (v : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L) :
    polyBornBilinearOp hΩ k hG L l v β = bornBilinearOp hΩ k hG v (β ⟨l, hl⟩) := by simp [hl]

theorem polyBornBilinearOp_apply_of_not_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L l : ℕ} (hl : l ∉ Finset.Icc 2 L)
    (v : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L) :
    polyBornBilinearOp hΩ k hG L l v β = 0 := by simp [hl]

theorem norm_polyBornBilinearOp_apply_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L l : ℕ) (v : C(closure Ω × frontier Ω, ℝ))
    (β : PolySusceptibility Ω L) :
    ‖polyBornBilinearOp hΩ k hG L l v β‖ ≤ kernelMu Ω k G * ‖β‖ * ‖v‖ :=
  norm_coordBilinearOp_apply_le (kernelMu_nonneg Ω k G)
    (norm_bornBilinearOp_apply_le hΩ k hG) L l v β

/-- Literal unsigned coordinate-extraction bilinear operator `b^{(l)}(v, β⃗)` preserving the `+k^2`
sign printed in equation (247) for errata verification. -/
def polyBornBilinearOpUnsigned {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L l : ℕ) :
    C(closure Ω × frontier Ω, ℝ) →L[ℝ]
      PolySusceptibility Ω L →L[ℝ] C(closure Ω × frontier Ω, ℝ) :=
  coordBilinearOp (bornBilinearOpUnsigned hΩ k hG) L l

theorem polyBornBilinearOpUnsigned_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L l : ℕ) :
    polyBornBilinearOpUnsigned hΩ k hG L l =
      if hl : l ∈ Finset.Icc 2 L then
        ((ContinuousLinearMap.compL ℝ (PolySusceptibility Ω L) (LInfty Ω)
          (C(closure Ω × frontier Ω, ℝ))).flip
            (ContinuousLinearMap.proj (R := ℝ)
              (⟨l, hl⟩ : {x : ℕ // x ∈ Finset.Icc 2 L}))).comp (bornBilinearOpUnsigned hΩ k hG)
      else 0 := by rw [polyBornBilinearOpUnsigned, coordBilinearOp]

@[simp]
theorem polyBornBilinearOpUnsigned_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L l : ℕ) (v : C(closure Ω × frontier Ω, ℝ))
    (β : PolySusceptibility Ω L) :
    polyBornBilinearOpUnsigned hΩ k hG L l v β =
      if hl : l ∈ Finset.Icc 2 L then bornBilinearOpUnsigned hΩ k hG v (β ⟨l, hl⟩) else 0 := by
  rw [polyBornBilinearOpUnsigned_def]; split_ifs with hl <;> rfl

theorem polyBornBilinearOpUnsigned_apply_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L l : ℕ} (hl : l ∈ Finset.Icc 2 L)
    (v : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L) :
    polyBornBilinearOpUnsigned hΩ k hG L l v β =
      bornBilinearOpUnsigned hΩ k hG v (β ⟨l, hl⟩) := by simp [hl]

theorem norm_polyBornBilinearOpUnsigned_apply_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L l : ℕ) (v : C(closure Ω × frontier Ω, ℝ))
    (β : PolySusceptibility Ω L) :
    ‖polyBornBilinearOpUnsigned hΩ k hG L l v β‖ ≤ kernelMu Ω k G * ‖β‖ * ‖v‖ := by
  refine norm_coordBilinearOp_apply_le (kernelMu_nonneg Ω k G) (fun w γ ↦ ?_) L l v β
  exact ((bornBilinearOpUnsigned hΩ k hG).le_opNorm₂ w γ).trans
    (by gcongr; exact norm_bornBilinearOpUnsigned_le hΩ k hG)

end SusceptibilityAndBilinear

section RecursiveForwardOperators

variable {d : ℕ}

private noncomputable def polyForwardOpAux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (b : ℕ → C(closure Ω × frontier Ω, ℝ) →L[ℝ] E →L[ℝ] C(closure Ω × frontier Ω, ℝ))
    (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) (C(closure Ω × frontier Ω, ℝ))
  | 0 => multilinearZero u₀
  | n + 1 =>
    ∑ l ∈ Finset.Icc 2 L,
      extendLast (b l)
        (∑ i ∈ (polyCompositions l n).attach,
          (multilinearProd fun j : Fin l ↦
            polyForwardOpAux b L u₀ (i.1 j)).domDomCongr (finCongr (mem_polyCompositions.mp i.2)))
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)) (mem_polyCompositions.mp i.2).le)

private lemma polyForwardOpAux_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (b : ℕ → C(closure Ω × frontier Ω, ℝ) →L[ℝ] E →L[ℝ] C(closure Ω × frontier Ω, ℝ))
    (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    polyForwardOpAux b L u₀ 0 = multilinearZero u₀ := by rw [polyForwardOpAux.eq_1]

private lemma polyForwardOpAux_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (b : ℕ → C(closure Ω × frontier Ω, ℝ) →L[ℝ] E →L[ℝ] C(closure Ω × frontier Ω, ℝ))
    (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    polyForwardOpAux b L u₀ (n + 1) =
      ∑ l ∈ Finset.Icc 2 L, extendLast (b l)
        (∑ i ∈ polyCompositions l n,
          if hi : ∑ j, i j = n then
            (multilinearProd fun j : Fin l ↦
              polyForwardOpAux b L u₀ (i j)).domDomCongr (finCongr hi)
          else 0) := by
  conv_lhs => rw [polyForwardOpAux.eq_2]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (extendLast (b l)) ?_
  rw [← Finset.sum_attach (polyCompositions l n)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [mem_polyCompositions.mp i.2, ↓reduceDIte]

private lemma polyForwardOpAux_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (b : ℕ → C(closure Ω × frontier Ω, ℝ) →L[ℝ] E →L[ℝ] C(closure Ω × frontier Ω, ℝ))
    (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    polyForwardOpAux b L u₀ 1 =
      ∑ l ∈ Finset.Icc 2 L, extendLast (b l)
        ((multilinearProd fun _ : Fin l ↦ multilinearZero u₀).domDomCongr
          (finCongr (by simp))) := by
  rw [polyForwardOpAux_succ]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (extendLast (b l)) ?_
  have hcomp : polyCompositions l 0 = {fun _ ↦ 0} := by
    ext i; simp [mem_polyCompositions, funext_iff]
  rw [hcomp, Finset.sum_singleton]
  have h0 : ∑ _j : Fin l, (0 : ℕ) = 0 := by simp
  simp only [h0, ↓reduceDIte]
  congr 1; ext m; simp only [multilinearProd_apply, polyForwardOpAux_zero]

private lemma polyForwardOpAux_one_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (b : ℕ → C(closure Ω × frontier Ω, ℝ) →L[ℝ] E →L[ℝ] C(closure Ω × frontier Ω, ℝ))
    (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (m : Fin 1 → E) :
    polyForwardOpAux b L u₀ 1 m = ∑ l ∈ Finset.Icc 2 L, b l (u₀ ^ l) (m 0) := by
  rw [polyForwardOpAux_one, sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [extendLast_apply, ContinuousMultilinearMap.domDomCongr_apply, multilinearProd_apply]
  simp [Fin.last]

private lemma polyForwardOpAux_succ_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (b : ℕ → C(closure Ω × frontier Ω, ℝ) →L[ℝ] E →L[ℝ] C(closure Ω × frontier Ω, ℝ))
    (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) (β : E) :
    polyForwardOpAux b L u₀ (n + 1) (fun _ ↦ β) =
      ∑ l ∈ Finset.Icc 2 L, ∑ i ∈ polyCompositions l n,
        b l (∏ j : Fin l, polyForwardOpAux b L u₀ (i j) (fun _ ↦ β)) β := by
  rw [polyForwardOpAux_succ, sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [extendLast_diag, sum_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [mem_polyCompositions.mp hi, ↓reduceDIte, ContinuousMultilinearMap.domDomCongr_apply,
    multilinearProd_diag]

/-- Recursive forward polynomial Born operator `K_n` on `closure Ω × frontier Ω` with the
repaired `-k^2` sign (`arXiv:2410.04998`, eqs. (241)–(242)). -/
def polyBornInteriorOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ PolySusceptibility Ω L)
      (C(closure Ω × frontier Ω, ℝ)) :=
  polyForwardOpAux (polyBornBilinearOp hΩ k hG L) L u₀ n

@[simp]
theorem polyBornInteriorOp_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    polyBornInteriorOp hΩ k hG L u₀ 0 = multilinearZero u₀ :=
  polyForwardOpAux_zero _ L u₀

theorem polyBornInteriorOp_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    polyBornInteriorOp hΩ k hG L u₀ 1 =
      ∑ l ∈ Finset.Icc 2 L, extendLast (polyBornBilinearOp hΩ k hG L l)
        ((multilinearProd fun _ : Fin l ↦ multilinearZero u₀).domDomCongr (finCongr (by simp))) :=
  polyForwardOpAux_one _ L u₀

@[simp]
theorem polyBornInteriorOp_one_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ))
    (m : Fin 1 → PolySusceptibility Ω L) :
    polyBornInteriorOp hΩ k hG L u₀ 1 m =
      ∑ l ∈ (Finset.Icc 2 L).attach, bornBilinearOp hΩ k hG (u₀ ^ l.1) (m 0 l) := by
  rw [polyBornInteriorOp, polyForwardOpAux_one_apply, ← Finset.sum_attach (Finset.Icc 2 L)]
  exact Finset.sum_congr rfl fun l _ ↦ polyBornBilinearOp_apply_of_mem hΩ k hG l.2 (u₀ ^ l.1) (m 0)

theorem polyBornInteriorOp_succ {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    polyBornInteriorOp hΩ k hG L u₀ (n + 1) =
      ∑ l ∈ Finset.Icc 2 L, extendLast (polyBornBilinearOp hΩ k hG L l)
        (∑ i ∈ polyCompositions l n,
          if hi : ∑ j, i j = n then
            (multilinearProd fun j : Fin l ↦
              polyBornInteriorOp hΩ k hG L u₀ (i j)).domDomCongr (finCongr hi)
          else 0) := polyForwardOpAux_succ _ L u₀ n

theorem polyBornInteriorOp_succ_diag {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ)
    (β : PolySusceptibility Ω L) :
    polyBornInteriorOp hΩ k hG L u₀ (n + 1) (fun _ ↦ β) =
      ∑ l ∈ Finset.Icc 2 L, ∑ i ∈ polyCompositions l n, polyBornBilinearOp hΩ k hG L l
        (∏ j : Fin l, polyBornInteriorOp hΩ k hG L u₀ (i j) (fun _ ↦ β)) β :=
  polyForwardOpAux_succ_diag _ L u₀ n β

/-- Boundary-restricted forward polynomial Born operator `K_n` mapping
`[PolySusceptibility Ω L]^n` to `C(frontier Ω × frontier Ω, ℝ)`. -/
def polyBornBoundaryOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ PolySusceptibility Ω L)
      (C(frontier Ω × frontier Ω, ℝ)) :=
  (boundaryRestrictCLM Ω).compContinuousMultilinearMap (polyBornInteriorOp hΩ k hG L u₀ n)

theorem polyBornBoundaryOp_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    polyBornBoundaryOp hΩ k hG L u₀ n =
      (boundaryRestrictCLM Ω).compContinuousMultilinearMap (polyBornInteriorOp hΩ k hG L u₀ n) := by
  rw [polyBornBoundaryOp]

@[simp]
theorem polyBornBoundaryOp_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ)
    (m : Fin n → PolySusceptibility Ω L) :
    polyBornBoundaryOp hΩ k hG L u₀ n m =
      boundaryRestrictCLM Ω (polyBornInteriorOp hΩ k hG L u₀ n m) := by
  rw [polyBornBoundaryOp_def]; rfl

/-- Literal unsigned forward polynomial Born operator `K_n` using `+k^2` from equation (247). -/
def polyBornInteriorOpUnsigned {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ PolySusceptibility Ω L)
      (C(closure Ω × frontier Ω, ℝ)) :=
  polyForwardOpAux (polyBornBilinearOpUnsigned hΩ k hG L) L u₀ n

@[simp]
theorem polyBornInteriorOpUnsigned_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    polyBornInteriorOpUnsigned hΩ k hG L u₀ 0 = multilinearZero u₀ :=
  polyForwardOpAux_zero _ L u₀

@[simp]
theorem polyBornInteriorOpUnsigned_one_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ))
    (m : Fin 1 → PolySusceptibility Ω L) :
    polyBornInteriorOpUnsigned hΩ k hG L u₀ 1 m =
      ∑ l ∈ (Finset.Icc 2 L).attach, bornBilinearOpUnsigned hΩ k hG (u₀ ^ l.1) (m 0 l) := by
  rw [polyBornInteriorOpUnsigned, polyForwardOpAux_one_apply, ← Finset.sum_attach (Finset.Icc 2 L)]
  exact Finset.sum_congr rfl fun l _ ↦
    polyBornBilinearOpUnsigned_apply_of_mem hΩ k hG l.2 (u₀ ^ l.1) (m 0)

/-- Literal unsigned boundary-restricted forward polynomial Born operator `K_n`. -/
def polyBornBoundaryOpUnsigned {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ PolySusceptibility Ω L)
      (C(frontier Ω × frontier Ω, ℝ)) :=
  (boundaryRestrictCLM Ω).compContinuousMultilinearMap (polyBornInteriorOpUnsigned hΩ k hG L u₀ n)

theorem polyBornBoundaryOpUnsigned_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    polyBornBoundaryOpUnsigned hΩ k hG L u₀ n =
      (boundaryRestrictCLM Ω).compContinuousMultilinearMap
        (polyBornInteriorOpUnsigned hΩ k hG L u₀ n) := by rw [polyBornBoundaryOpUnsigned]

@[simp]
theorem polyBornBoundaryOpUnsigned_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ)
    (m : Fin n → PolySusceptibility Ω L) :
    polyBornBoundaryOpUnsigned hΩ k hG L u₀ n m =
      boundaryRestrictCLM Ω (polyBornInteriorOpUnsigned hΩ k hG L u₀ n m) := by
  rw [polyBornBoundaryOpUnsigned_def]; rfl

end RecursiveForwardOperators

section ForwardBoundsAndConvergence

variable {d : ℕ}

private lemma sub_one_pos {L : ℕ} (hL : 2 ≤ L) : (0 : ℝ) < (L : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast (by omega : 1 < L))

private lemma div_sub_one_pos {L : ℕ} (hL : 2 ≤ L) : (0 : ℝ) < (L : ℝ) / ((L : ℝ) - 1) :=
  div_pos (Nat.cast_pos.mpr (by omega)) (sub_one_pos hL)

private lemma norm_boundaryRestrictCLM_comp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) (C(closure Ω × frontier Ω, ℝ))) :
    ‖(boundaryRestrictCLM Ω).compContinuousMultilinearMap f‖ ≤ ‖f‖ :=
  ((boundaryRestrictCLM Ω).norm_compContinuousMultilinearMap_le f).trans
    (by simpa using mul_le_mul_of_nonneg_right (norm_boundaryRestrictCLM_le Ω) (norm_nonneg f))

private lemma norm_polyForwardOpAux_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    {b : ℕ → C(closure Ω × frontier Ω, ℝ) →L[ℝ] E →L[ℝ] C(closure Ω × frontier Ω, ℝ)}
    {μ : ℝ} (hμ : 0 ≤ μ) (hb : ∀ l v β, ‖b l v β‖ ≤ μ * ‖β‖ * ‖v‖)
    (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖polyForwardOpAux b L u₀ n‖ ≤ polySeq L ‖u₀‖ n * μ ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [polyForwardOpAux_zero, norm_multilinearZero, polySeq_zero, pow_zero, mul_one]
    | succ k =>
      rw [polyForwardOpAux_succ, polySeq_succ, Finset.sum_mul]
      have h_sum1 :
          ‖∑ l ∈ Finset.Icc 2 L, extendLast (b l)
            (∑ i ∈ polyCompositions l k,
              if hi : ∑ j, i j = k then
                (multilinearProd fun j : Fin l ↦
                  polyForwardOpAux b L u₀ (i j)).domDomCongr (finCongr hi)
              else 0)‖ ≤
            ∑ l ∈ Finset.Icc 2 L, ‖extendLast (b l)
              (∑ i ∈ polyCompositions l k,
                if hi : ∑ j, i j = k then
                  (multilinearProd fun j : Fin l ↦
                    polyForwardOpAux b L u₀ (i j)).domDomCongr (finCongr hi)
                else 0)‖ :=
        norm_sum_le _ _
      refine h_sum1.trans (Finset.sum_le_sum fun l hl ↦ ?_)
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      have h_sum2 :
          ‖∑ i ∈ polyCompositions l k,
            if hi : ∑ j, i j = k then
              (multilinearProd fun j : Fin l ↦
                polyForwardOpAux b L u₀ (i j)).domDomCongr (finCongr hi)
            else 0‖ ≤
            ∑ i ∈ polyCompositions l k, ‖if hi : ∑ j, i j = k then
              (multilinearProd fun j : Fin l ↦
                polyForwardOpAux b L u₀ (i j)).domDomCongr (finCongr hi)
            else 0‖ :=
        norm_sum_le _ _
      refine (norm_extendLast_le_of_bound (b l) _ hμ (hb l)).trans ?_
      refine (mul_le_mul_of_nonneg_left h_sum2 hμ).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hsum : ∑ j : Fin l, i j = k := mem_polyCompositions.mp hi
      simp only [hsum, ↓reduceDIte, ContinuousMultilinearMap.norm_domDomCongr]
      have h_prod :
          ‖multilinearProd fun j : Fin l ↦ polyForwardOpAux b L u₀ (i j)‖ ≤
            (∏ j : Fin l, polySeq L ‖u₀‖ (i j)) * μ ^ k := by
        refine (norm_multilinearProd_le (by omega : 0 < l) _).trans ?_
        calc
          ∏ j : Fin l, ‖polyForwardOpAux b L u₀ (i j)‖
              ≤ ∏ j : Fin l, (polySeq L ‖u₀‖ (i j) * μ ^ (i j)) :=
                Finset.prod_le_prod₀
                  (fun j _ ↦ norm_nonneg (polyForwardOpAux b L u₀ (i j))) fun j _ ↦ ih (i j)
                  (Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_univ j)) hsum.le))
          _ = (∏ j : Fin l, polySeq L ‖u₀‖ (i j)) * μ ^ k := by
                rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
      exact (mul_le_mul_of_nonneg_left h_prod hμ).trans_eq (by rw [pow_succ']; ring)

/-- Forward interior operator bound `‖K_n‖ ≤ ν_n μ^n` (`arXiv:2410.04998`, eq. (249)). -/
theorem norm_polyBornInteriorOp_le_polySeq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖polyBornInteriorOp hΩ k hG L u₀ n‖ ≤ polySeq L ‖u₀‖ n * (kernelMu Ω k G) ^ n :=
  norm_polyForwardOpAux_le (kernelMu_nonneg Ω k G)
    (fun l v β ↦ norm_polyBornBilinearOp_apply_le hΩ k hG L l v β) L u₀ n

/-- Forward boundary operator bound `‖K_n‖ ≤ ν_n μ^n`. -/
theorem norm_polyBornBoundaryOp_le_polySeq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖polyBornBoundaryOp hΩ k hG L u₀ n‖ ≤ polySeq L ‖u₀‖ n * (kernelMu Ω k G) ^ n := by
  rw [polyBornBoundaryOp_def]
  exact (norm_boundaryRestrictCLM_comp_le Ω _).trans
    (norm_polyBornInteriorOp_le_polySeq hΩ k hG L u₀ n)

/-- Polynomial majorant prefactor `ν = (L / (L - 1)) * ‖u₀‖` (`arXiv:2410.04998`, eq. (258)). -/
def polyNu (L : ℕ) {A : Type*} [NormedAddCommGroup A] (u₀ : A) : ℝ :=
  ((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖

theorem polyNu_def (L : ℕ) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    polyNu L u₀ = ((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖ := by rw [polyNu]

/-- Polynomial majorant growth factor `K = (L - 1) * Q((L / (L - 1)) * ‖u₀‖) / ‖u₀‖`
(`arXiv:2410.04998`, eq. (258)). -/
def polyK (L : ℕ) {A : Type*} [NormedAddCommGroup A] (u₀ : A) : ℝ :=
  ((L : ℝ) - 1) * polyQ L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖) / ‖u₀‖

theorem polyK_def (L : ℕ) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    polyK L u₀ = ((L : ℝ) - 1) * polyQ L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖) / ‖u₀‖ := by rw [polyK]

theorem polyNu_nonneg {L : ℕ} (hL : 2 ≤ L) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    0 ≤ polyNu L u₀ := by
  rw [polyNu_def]; exact mul_nonneg (div_sub_one_pos hL).le (norm_nonneg u₀)

theorem polyNu_pos {L : ℕ} (hL : 2 ≤ L) {A : Type*} [NormedAddCommGroup A] {u₀ : A}
    (hu₀ : u₀ ≠ 0) : 0 < polyNu L u₀ := by
  rw [polyNu_def]; exact mul_pos (div_sub_one_pos hL) (norm_pos_iff.mpr hu₀)

theorem polyK_nonneg {L : ℕ} (hL : 2 ≤ L) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    0 ≤ polyK L u₀ := by
  rw [polyK_def, polyQ_def]
  exact div_nonneg (mul_nonneg (sub_one_pos hL).le (Finset.sum_nonneg fun l _ ↦
    pow_nonneg (mul_nonneg (div_sub_one_pos hL).le (norm_nonneg u₀)) l)) (norm_nonneg u₀)

theorem polyK_pos {L : ℕ} (hL : 2 ≤ L) {A : Type*} [NormedAddCommGroup A] {u₀ : A}
    (hu₀ : u₀ ≠ 0) : 0 < polyK L u₀ := by
  rw [polyK_def]
  exact div_pos (mul_pos (sub_one_pos hL)
    (polyQ_pos hL (mul_pos (div_sub_one_pos hL) (norm_pos_iff.mpr hu₀)))) (norm_pos_iff.mpr hu₀)

theorem polyNu_mul_polyK_eq {L : ℕ} (hL : 2 ≤ L) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    polyNu L u₀ * polyK L u₀ = (L : ℝ) * polyQ L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖) := by
  rw [polyNu_def, polyK_def]
  by_cases hu : ‖u₀‖ = 0
  · simp only [hu, mul_zero, div_zero, polyQ_def]
    have h0 : ∑ l ∈ Finset.Icc 2 L, (0 : ℝ) ^ l = 0 := Finset.sum_eq_zero fun l hl ↦
      zero_pow (by have := (Finset.mem_Icc.mp hl).1; omega)
    rw [h0, mul_zero]
  · field_simp [(sub_one_pos hL).ne', hu]

theorem polyK_eq_sum {L : ℕ} (hL : 2 ≤ L) {A : Type*} [NormedAddCommGroup A] (u₀ : A) :
    polyK L u₀ =
      ∑ l ∈ Finset.Icc 2 L, ((L : ℝ) ^ l / ((L : ℝ) - 1) ^ (l - 1)) * ‖u₀‖ ^ (l - 1) := by
  rw [polyK_def, polyQ_def, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
  by_cases hu : ‖u₀‖ = 0
  · have hl1 : l - 1 ≠ 0 := by omega
    have hl0 : l ≠ 0 := by omega
    simp [hu, hl1, hl0]
  · have hpowL : ((L : ℝ) - 1) ^ l = ((L : ℝ) - 1) ^ (l - 1) * ((L : ℝ) - 1) := by
      rw [← pow_succ, show (l - 1) + 1 = l from by omega]
    have hpowu : ‖u₀‖ ^ l = ‖u₀‖ ^ (l - 1) * ‖u₀‖ := by
      rw [← pow_succ, show (l - 1) + 1 = l from by omega]
    rw [mul_pow, div_pow, hpowL, hpowu]
    field_simp [(sub_one_pos hL).ne', hu]

/-- Explicit linear bound `K ≤ C * ‖u₀‖` on `‖u₀‖ ≤ B` (`arXiv:2410.04998`, lines 259–260). -/
theorem polyK_le_mul_norm {L : ℕ} (hL : 2 ≤ L) {B : ℝ} (_hB : 0 ≤ B)
    {A : Type*} [NormedAddCommGroup A] {u₀ : A} (hu₀ : ‖u₀‖ ≤ B) :
    polyK L u₀ ≤
      (∑ l ∈ Finset.Icc 2 L, ((L : ℝ) ^ l / ((L : ℝ) - 1) ^ (l - 1)) * B ^ (l - 2)) * ‖u₀‖ := by
  rw [polyK_eq_sum hL u₀, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
  have hc : 0 ≤ (L : ℝ) ^ l / ((L : ℝ) - 1) ^ (l - 1) :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg L) l) (pow_nonneg (sub_one_pos hL).le _)
  have hpow : ‖u₀‖ ^ (l - 1) = ‖u₀‖ ^ (l - 2) * ‖u₀‖ := by
    rw [← pow_succ, show (l - 2) + 1 = l - 1 from by omega]
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u₀) hu₀ (l - 2)) hc) (norm_nonneg u₀)

/-- Forward interior operator bound `‖K_n‖ ≤ ν (K μ)^n` (`arXiv:2410.04998`, eq. (256)). -/
theorem norm_polyBornInteriorOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖polyBornInteriorOp hΩ k hG L u₀ n‖ ≤ polyNu L u₀ * (polyK L u₀ * kernelMu Ω k G) ^ n := by
  calc
    ‖polyBornInteriorOp hΩ k hG L u₀ n‖
        ≤ polySeq L ‖u₀‖ n * (kernelMu Ω k G) ^ n :=
          norm_polyBornInteriorOp_le_polySeq hΩ k hG L u₀ n
    _ ≤ (polyNu L u₀ * (polyK L u₀) ^ n) * (kernelMu Ω k G) ^ n :=
          mul_le_mul_of_nonneg_right (polySeq_le hL (norm_nonneg u₀) n)
            (pow_nonneg (kernelMu_nonneg Ω k G) n)
    _ = polyNu L u₀ * (polyK L u₀ * kernelMu Ω k G) ^ n := by rw [mul_pow]; ring

/-- Forward boundary operator bound `‖K_n‖ ≤ ν (K μ)^n` (`arXiv:2410.04998`, eq. (256)). -/
theorem norm_polyBornBoundaryOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (n : ℕ) :
    ‖polyBornBoundaryOp hΩ k hG L u₀ n‖ ≤ polyNu L u₀ * (polyK L u₀ * kernelMu Ω k G) ^ n := by
  rw [polyBornBoundaryOp_def]
  exact (norm_boundaryRestrictCLM_comp_le Ω _).trans (norm_polyBornInteriorOp_le hΩ k hG hL u₀ n)

private lemma norm_polyBornInteriorOp_diag_le_polySeq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (u₀ : C(closure Ω × frontier Ω, ℝ))
    (β : PolySusceptibility Ω L) (n : ℕ) :
    ‖polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)‖ ≤
      polySeq L ‖u₀‖ n * (kernelMu Ω k G * ‖β‖) ^ n := by
  calc
    ‖polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)‖
        ≤ ‖polyBornInteriorOp hΩ k hG L u₀ n‖ * ∏ _j : Fin n, ‖β‖ :=
          (polyBornInteriorOp hΩ k hG L u₀ n).le_opNorm _
    _ ≤ (polySeq L ‖u₀‖ n * (kernelMu Ω k G) ^ n) * ‖β‖ ^ n := by
          rw [Finset.prod_const, Finset.card_fin]
          exact mul_le_mul_of_nonneg_right (norm_polyBornInteriorOp_le_polySeq hΩ k hG L u₀ n)
            (pow_nonneg (norm_nonneg β) n)
    _ = polySeq L ‖u₀‖ n * (kernelMu Ω k G * ‖β‖) ^ n := by rw [mul_assoc, ← mul_pow]

private lemma poly_threshold_implies_mul_lt_one {L : ℕ} (hL : 2 ≤ L) {μ : ℝ} (hμ : 0 ≤ μ)
    {A : Type*} [NormedAddCommGroup A] {u₀ : A} {r : ℝ} (hr : 0 ≤ r)
    (h : μ * r < ‖u₀‖ / (((L : ℝ) - 1) * polyQ L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖))) :
    u₀ ≠ 0 ∧ polyK L u₀ * μ * r < 1 := by
  have hu0_pos : 0 < ‖u₀‖ := by
    by_contra hle
    have h0 : ‖u₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg u₀)
    rw [h0, zero_div] at h; linarith [mul_nonneg hμ hr]
  have hQ := polyQ_pos hL (mul_pos (div_sub_one_pos hL) hu0_pos)
  have hlt := (lt_div_iff₀ (mul_pos (sub_one_pos hL) hQ)).mp h
  refine ⟨norm_pos_iff.mp hu0_pos, ?_⟩
  rw [polyK_def, mul_assoc, div_mul_eq_mul_div, div_lt_one hu0_pos]; linarith

/-- Forward polynomial Born series convergence in `C(closure Ω × frontier Ω, ℝ)` and
`C(frontier Ω × frontier Ω, ℝ)` (`arXiv:2410.04998`, §5, line 259). -/
theorem polyBornSeries_summable {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L)
    (hβ : polyK L u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    Summable (fun n ↦ polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)) ∧
      Summable (fun n ↦ ‖polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)‖) ∧
      Summable (fun n ↦ polyBornBoundaryOp hΩ k hG L u₀ n (fun _ ↦ β)) ∧
      Summable (fun n ↦ ‖polyBornBoundaryOp hΩ k hG L u₀ n (fun _ ↦ β)‖) := by
  let q : ℝ := polyK L u₀ * kernelMu Ω k G * ‖β‖
  have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg (polyK_nonneg hL u₀) (kernelMu_nonneg Ω k G))
    (norm_nonneg β)
  have hmaj : Summable fun n : ℕ ↦ polyNu L u₀ * q ^ n :=
    (summable_geometric_of_lt_one hq0 hβ).mul_left (polyNu L u₀)
  have h_int_norm : Summable (fun n ↦ ‖polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)‖) := by
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc
      ‖polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)‖
          ≤ polySeq L ‖u₀‖ n * (kernelMu Ω k G * ‖β‖) ^ n :=
            norm_polyBornInteriorOp_diag_le_polySeq hΩ k hG L u₀ β n
      _ ≤ (polyNu L u₀ * (polyK L u₀) ^ n) * (kernelMu Ω k G * ‖β‖) ^ n :=
            mul_le_mul_of_nonneg_right (polySeq_le hL (norm_nonneg u₀) n)
              (pow_nonneg (mul_nonneg (kernelMu_nonneg Ω k G) (norm_nonneg β)) n)
      _ = polyNu L u₀ * q ^ n := by dsimp [q]; rw [mul_assoc, ← mul_pow, ← mul_assoc]
  have h_bd_norm : Summable (fun n ↦ ‖polyBornBoundaryOp hΩ k hG L u₀ n (fun _ ↦ β)‖) :=
    h_int_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [polyBornBoundaryOp_apply]
      exact ((boundaryRestrictCLM Ω).le_opNorm _).trans
        (by simpa using mul_le_mul_of_nonneg_right (norm_boundaryRestrictCLM_le Ω) (norm_nonneg _))
  exact ⟨h_int_norm.of_norm, h_int_norm, h_bd_norm.of_norm, h_bd_norm⟩

private lemma summable_norm_pi_prod_ring {A : Type*} [NormedCommRing A]
    {a : ℕ → A} (ha : Summable fun n ↦ ‖a n‖) (l : ℕ) :
    Summable fun i : Fin l → ℕ ↦ ‖∏ j : Fin l, a (i j)‖ := by
  have h_scal : Summable fun i : Fin l → ℕ ↦ ∏ j : Fin l, ‖a (i j)‖ := by
    induction l with
    | zero => exact (hasSum_fintype _).summable
    | succ l ih =>
      let e : (Fin (l + 1) → ℕ) ≃ ℕ × (Fin l → ℕ) :=
        ⟨fun i ↦ (i 0, Fin.tail i), fun p ↦ Fin.cons p.1 p.2, Fin.cons_self_tail, fun ⟨_, _⟩ ↦ rfl⟩
      have hmul := ha.mul_of_nonneg ih (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      refine (e.summable_iff.mpr hmul).congr fun i ↦ ?_
      change ‖a (i 0)‖ * ∏ j : Fin l, ‖a (Fin.tail i j)‖ = ∏ j : Fin (l + 1), ‖a (i j)‖
      rw [Fin.prod_univ_succ]; rfl
  rcases l with _ | l
  · exact (hasSum_fintype _).summable
  · exact h_scal.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦
      Finset.norm_prod_le' Finset.univ Finset.univ_nonempty _

private lemma tsum_pow_eq_tsum_sum_polyCompositions_ring {A : Type*} [NormedCommRing A]
    [CompleteSpace A] {a : ℕ → A} (ha : Summable fun n ↦ ‖a n‖) (l : ℕ) :
    Summable (fun n ↦ ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j)) ∧
      (∑' n, a n) ^ l = ∑' n, ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j) := by
  have hp : (∑' n, a n) ^ l = ∑' i : Fin l → ℕ, ∏ j : Fin l, a (i j) := by
    induction l with
    | zero => simp
    | succ l ih =>
      let e : (Fin (l + 1) → ℕ) ≃ ℕ × (Fin l → ℕ) :=
        ⟨fun i ↦ (i 0, Fin.tail i), fun p ↦ Fin.cons p.1 p.2, Fin.cons_self_tail, fun ⟨_, _⟩ ↦ rfl⟩
      rw [pow_succ', ih, tsum_mul_tsum_of_summable_norm (f := a)
        (g := fun i : Fin l → ℕ ↦ ∏ j : Fin l, a (i j)) ha (summable_norm_pi_prod_ring ha l)]
      refine (e.tsum_eq (fun p ↦ a p.1 * ∏ j : Fin l, a (p.2 j))).symm.trans (tsum_congr fun i ↦ ?_)
      change a (i 0) * ∏ j : Fin l, a (Fin.tail i j) = ∏ j : Fin (l + 1), a (i j)
      rw [Fin.prod_univ_succ]; rfl
  let equiv : (Σ n : ℕ, polyCompositions l n) ≃ (Fin l → ℕ) :=
    ⟨fun p ↦ p.2.1, fun i ↦ ⟨∑ j, i j, ⟨i, mem_polyCompositions.mpr rfl⟩⟩,
      fun ⟨n, ⟨i, hi⟩⟩ ↦ by have hn := mem_polyCompositions.mp hi; subst hn; rfl, fun _ ↦ rfl⟩
  have hsum_sig :
      Summable (fun p : Σ n : ℕ, polyCompositions l n ↦ ∏ j : Fin l, a (p.2.1 j)) :=
    equiv.summable_iff.mpr (summable_norm_pi_prod_ring ha l).of_norm
  have hfib : ∀ n : ℕ,
      (∑' i : polyCompositions l n, ∏ j : Fin l, a (i.1 j)) =
        ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j) := fun n ↦ by
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (polyCompositions l n) (fun i ↦ ∏ j : Fin l, a (i j))
  refine ⟨(hsum_sig.sigma' fun _ ↦ (hasSum_fintype _).summable).congr hfib, ?_⟩
  rw [hp, ← equiv.tsum_eq (fun i ↦ ∏ j : Fin l, a (i j))]
  change (∑' p : Σ n : ℕ, polyCompositions l n, ∏ j : Fin l, a (p.2.1 j)) = _
  rw [Summable.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable) hsum_sig]
  exact tsum_congr hfib

/-- The convergent polynomial Born series sum `u` solves the polynomial integral equation
`u = u₀ + ∑_{l=2}^L b(u^l, β^{(l)})` (`arXiv:2410.04998`, eqs. (236)–(242)). -/
theorem polyBornSeries_eq_integralEquation {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L)
    (hβ : polyK L u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    let u := ∑' n, polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)
    u = u₀ + ∑ l ∈ (Finset.Icc 2 L).attach, bornBilinearOp hΩ k hG (u ^ l.1) (β l) := by
  intro u
  let a : ℕ → C(closure Ω × frontier Ω, ℝ) :=
    fun n ↦ polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)
  obtain ⟨ha, ha_norm, _, _⟩ := polyBornSeries_summable hΩ k hG hL u₀ β hβ
  have hpow := fun l ↦ tsum_pow_eq_tsum_sum_polyCompositions_ring ha_norm l
  have h_bl_summ : ∀ l ∈ Finset.Icc 2 L,
      Summable fun n ↦ (polyBornBilinearOp hΩ k hG L l).flip β
        (∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j)) := fun l _ ↦
    (hpow l).1.mapL ((polyBornBilinearOp hΩ k hG L l).flip β)
  have h_sum_bl :
      ∑ l ∈ Finset.Icc 2 L, polyBornBilinearOp hΩ k hG L l (u ^ l) β = ∑' n, a (n + 1) := by
    calc
      ∑ l ∈ Finset.Icc 2 L, polyBornBilinearOp hΩ k hG L l (u ^ l) β
          = ∑ l ∈ Finset.Icc 2 L, (polyBornBilinearOp hΩ k hG L l).flip β
              (∑' n, ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j)) :=
            Finset.sum_congr rfl fun l _ ↦ by
              change (polyBornBilinearOp hΩ k hG L l).flip β (u ^ l) = _
              rw [show u = ∑' n, a n from rfl, (hpow l).2]
      _ = ∑ l ∈ Finset.Icc 2 L, ∑' n, (polyBornBilinearOp hΩ k hG L l).flip β
              (∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j)) :=
            Finset.sum_congr rfl fun l _ ↦
              ((polyBornBilinearOp hΩ k hG L l).flip β).map_tsum (hpow l).1
      _ = ∑' n, ∑ l ∈ Finset.Icc 2 L, (polyBornBilinearOp hΩ k hG L l).flip β
              (∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j)) :=
            (Summable.tsum_finsetSum h_bl_summ).symm
      _ = ∑' n, a (n + 1) := tsum_congr fun n ↦ by
            dsimp only [a]; rw [polyBornInteriorOp_succ_diag]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [map_sum]; rfl
  have h_attach :
      ∑ l ∈ (Finset.Icc 2 L).attach, bornBilinearOp hΩ k hG (u ^ l.1) (β l) =
        ∑ l ∈ Finset.Icc 2 L, polyBornBilinearOp hΩ k hG L l (u ^ l) β := by
    rw [← Finset.sum_attach (Finset.Icc 2 L)
      (fun l ↦ polyBornBilinearOp hΩ k hG L l (u ^ l) β)]
    exact Finset.sum_congr rfl fun l _ ↦
      (polyBornBilinearOp_apply_of_mem hΩ k hG l.2 (u ^ l.1) β).symm
  have h_split : u = u₀ + ∑' n, a (n + 1) := by
    change ∑' n, a n = u₀ + ∑' n, a (n + 1); rw [ha.tsum_eq_zero_add]; simp [a]
  rw [h_attach, h_sum_bl, ← h_split]

/-- Under the Section 5 threshold condition `μ ‖β⃗‖ < ‖u₀‖ / ((L - 1) Q((L/(L-1)) ‖u₀‖))`, the
polynomial Born series converges and solves the polynomial integral equation. -/
theorem polyBornSeries_eq_integralEquation_of_lt_threshold {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L)
    (hβ : kernelMu Ω k G * ‖β‖ <
      ‖u₀‖ / (((L : ℝ) - 1) * polyQ L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖))) :
    let u := ∑' n, polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)
    Summable (fun n ↦ polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)) ∧
      Summable (fun n ↦ polyBornBoundaryOp hΩ k hG L u₀ n (fun _ ↦ β)) ∧
      u = u₀ + ∑ l ∈ (Finset.Icc 2 L).attach, bornBilinearOp hΩ k hG (u ^ l.1) (β l) := by
  have hcond := (poly_threshold_implies_mul_lt_one hL (kernelMu_nonneg Ω k G)
    (norm_nonneg β) hβ).2
  obtain ⟨h1, _, h3, _⟩ := polyBornSeries_summable hΩ k hG hL u₀ β hcond
  exact ⟨h1, h3, polyBornSeries_eq_integralEquation hΩ k hG hL u₀ β hcond⟩

private lemma integrable_kernel_mul_LInfty_mul_pow_cont {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω)
    (β : LInfty Ω) (u : C(closure Ω × frontier Ω, ℝ)) (z : frontier Ω) (l : ℕ) :
    Integrable (fun y ↦ G x y * β y *
      (by classical exact if hy : y ∈ closure Ω then u (⟨y, hy⟩, z) ^ l else 0))
      (MeasureTheory.volume.restrict Ω) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    by classical exact if hy : y ∈ closure Ω then u (⟨y, hy⟩, z) ^ l else 0
  have hf_cont : ContinuousOn f (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (closure Ω).domRestrict f = fun y : closure Ω ↦ u (y, z) ^ l := by
      ext y; simp [f, Set.domRestrict, y.2]
    rw [hfun]; exact (u.continuous.comp (continuous_id.prodMk continuous_const)).pow l
  have hprod_aesm : AEStronglyMeasurable (fun y ↦ β y * f y) (MeasureTheory.volume.restrict Ω) :=
    (Lp.aestronglyMeasurable β).mul
      ((hf_cont.aestronglyMeasurable isClosed_closure.measurableSet).mono_set subset_closure)
  have hbound : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ‖β y * f y‖ ≤ ‖β‖ * ‖u‖ ^ l := by
    filter_upwards [ae_abs_le_norm_LInfty β] with y hyβ
    have hfy : |f y| ≤ ‖u‖ ^ l := by
      classical
      by_cases hy : y ∈ closure Ω
      · simp only [f, hy, ↓reduceDIte, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u (⟨y, hy⟩, z)) l
      · simp [f, hy, pow_nonneg (norm_nonneg u)]
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hyβ hfy (abs_nonneg _) (norm_nonneg β)
  exact ((hG.integrableOn hx).bdd_mul hprod_aesm hbound).congr
    (Eventually.of_forall fun y ↦ by ring)

private lemma sum_bornBilinearOp_eval {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (L : ℕ) (v : C(closure Ω × frontier Ω, ℝ))
    (β : PolySusceptibility Ω L) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (z : frontier Ω) :
    (∑ l ∈ (Finset.Icc 2 L).attach, bornBilinearOp hΩ k hG (v ^ l.1) (β l))
        (⟨x, subset_closure hx⟩, z) =
      -(k ^ 2 * ∫ y in Ω, G x y * ∑ l ∈ (Finset.Icc 2 L).attach, (β l) y *
        (by classical exact if hy : y ∈ closure Ω then v (⟨y, hy⟩, z) ^ l.1 else 0)) := by
  have hint : ∀ l ∈ (Finset.Icc 2 L).attach,
      Integrable (fun y ↦ G x y * (β l) y *
        (by classical exact if hy : y ∈ closure Ω then v (⟨y, hy⟩, z) ^ l.1 else 0))
        (MeasureTheory.volume.restrict Ω) := fun l _ ↦
    integrable_kernel_mul_LInfty_mul_pow_cont hG (subset_closure hx) (β l) v z l.1
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  have h1 :
      (∑ l ∈ (Finset.Icc 2 L).attach,
          bornBilinearOp hΩ k hG (v ^ l.1) (β l) (⟨x, subset_closure hx⟩, z)) =
        (-k ^ 2) * ∑ l ∈ (Finset.Icc 2 L).attach, ∫ y in Ω, G x y * (β l) y *
          (by classical exact if hy : y ∈ closure Ω then v (⟨y, hy⟩, z) ^ l.1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [bornBilinearOp_apply]; rfl
  rw [h1, ← MeasureTheory.integral_finsetSum _ hint, neg_mul]
  refine congrArg (fun I ↦ -(k ^ 2 * I))
    (setIntegral_congr_fun hΩ.isOpen.measurableSet fun y hy ↦ ?_)
  have hycl : y ∈ closure Ω := subset_closure hy
  simp only [hycl, ↓reduceDIte, mul_assoc, ← Finset.mul_sum]

/-- Pointwise evaluation of the polynomial Born integral equation on `Ω × frontier Ω`. -/
theorem polyBornSeries_eq_integralEquation_pointwise {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L)
    (hβ : polyK L u₀ * kernelMu Ω k G * ‖β‖ < 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (z : frontier Ω) :
    let u := ∑' n, polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)
    u (⟨x, subset_closure hx⟩, z) =
      u₀ (⟨x, subset_closure hx⟩, z) - k ^ 2 * ∫ y in Ω, G x y *
        ∑ l ∈ (Finset.Icc 2 L).attach, (β l) y *
          (by classical exact if hy : y ∈ closure Ω then u (⟨y, hy⟩, z) ^ l.1 else 0) := by
  intro u
  have heq := congrArg (fun f : C(closure Ω × frontier Ω, ℝ) ↦ f (⟨x, subset_closure hx⟩, z))
    (polyBornSeries_eq_integralEquation hΩ k hG hL u₀ β hβ)
  dsimp only [ContinuousMap.add_apply] at heq
  rw [sum_bornBilinearOp_eval hΩ k hG L u β hx z, ← sub_eq_add_neg] at heq
  exact heq

theorem polyBornSeries_norm_le_polyNu {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L)
    (hβ : polyK L u₀ * kernelMu Ω k G * ‖β‖ < 1) :
    ‖∑' n, polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)‖ ≤ polyNu L u₀ := by
  obtain ⟨_, ha_norm, _, _⟩ := polyBornSeries_summable hΩ k hG hL u₀ β hβ
  by_cases hu : ‖u₀‖ = 0
  · have h_zero : ∀ n, ‖polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)‖ = 0 := fun n ↦ by
      have h1 := norm_polyBornInteriorOp_diag_le_polySeq hΩ k hG L u₀ β n
      rw [hu, polySeq_def, weightedPolySeq_zero_base, zero_mul] at h1
      exact le_antisymm h1 (norm_nonneg _)
    have h_tsum : (∑' n, ‖polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)‖) = 0 := by simp [h_zero]
    exact (norm_tsum_le_tsum_norm ha_norm).trans (h_tsum.le.trans (polyNu_nonneg hL u₀))
  · have hν : 0 < ‖u₀‖ := lt_of_le_of_ne (norm_nonneg u₀) (Ne.symm hu)
    have hQ := polyQ_pos hL (mul_pos (div_sub_one_pos hL) hν)
    have hx_lt : kernelMu Ω k G * ‖β‖ <
        ‖u₀‖ / (((L : ℝ) - 1) * polyQ L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖)) := by
      rw [lt_div_iff₀ (mul_pos (sub_one_pos hL) hQ)]
      rw [polyK_def, mul_assoc, div_mul_eq_mul_div, div_lt_one hν] at hβ; linarith
    have h_sum_maj := polyGenFun_summable hL hν
      (mul_nonneg (kernelMu_nonneg Ω k G) (norm_nonneg β)) hx_lt
    have h_lt := polyGenFun_lt hL hν
      (mul_nonneg (kernelMu_nonneg Ω k G) (norm_nonneg β)) hx_lt
    calc
      ‖∑' n, polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)‖
          ≤ ∑' n, ‖polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)‖ :=
            norm_tsum_le_tsum_norm ha_norm
      _ ≤ ∑' n, polySeq L ‖u₀‖ n * (kernelMu Ω k G * ‖β‖) ^ n :=
            ha_norm.tsum_le_tsum
              (fun n ↦ norm_polyBornInteriorOp_diag_le_polySeq hΩ k hG L u₀ β n) h_sum_maj
      _ ≤ polyNu L u₀ := by rw [polyNu_def]; exact h_lt.le

private lemma norm_pow_sub_pow_le {A : Type*} [NormedCommRing A] (a b : A) :
    ∀ l : ℕ, ‖a ^ l - b ^ l‖ ≤ (l : ℝ) * (max ‖a‖ ‖b‖) ^ (l - 1) * ‖a - b‖
  | 0 => by simp [sub_self]
  | 1 => by simp
  | l + 2 => by
    set M := max ‖a‖ ‖b‖
    have haM : ‖a‖ ≤ M := le_max_left _ _
    have hbM : ‖b‖ ≤ M := le_max_right _ _
    have h1 : ‖a * (a ^ (l + 1) - b ^ (l + 1))‖ ≤ ((l + 1 : ℕ) : ℝ) * M ^ (l + 1) * ‖a - b‖ :=
      calc
        ‖a * (a ^ (l + 1) - b ^ (l + 1))‖ ≤ ‖a‖ * ‖a ^ (l + 1) - b ^ (l + 1)‖ := norm_mul_le _ _
        _ ≤ M * (((l + 1 : ℕ) : ℝ) * M ^ ((l + 1) - 1) * ‖a - b‖) :=
            mul_le_mul haM (norm_pow_sub_pow_le a b (l + 1)) (norm_nonneg _)
              (le_trans (norm_nonneg a) haM)
        _ = ((l + 1 : ℕ) : ℝ) * M ^ (l + 1) * ‖a - b‖ := by
            rw [Nat.add_sub_cancel, show M ^ (l + 1) = M * M ^ l from pow_succ' _ _]; ring
    have h2 : ‖(a - b) * b ^ (l + 1)‖ ≤ M ^ (l + 1) * ‖a - b‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_pow_le' b (Nat.succ_pos l)).trans
        (pow_le_pow_left₀ (norm_nonneg b) hbM _)) (norm_nonneg _)).trans_eq (mul_comm _ _))
    rw [show a ^ (l + 2) - b ^ (l + 2) = a * (a ^ (l + 1) - b ^ (l + 1)) + (a - b) * b ^ (l + 1)
      from by rw [pow_succ', pow_succ']; ring]
    calc
      ‖a * (a ^ (l + 1) - b ^ (l + 1)) + (a - b) * b ^ (l + 1)‖
          ≤ ‖a * (a ^ (l + 1) - b ^ (l + 1))‖ + ‖(a - b) * b ^ (l + 1)‖ := norm_add_le _ _
      _ ≤ ((l + 1 : ℕ) : ℝ) * M ^ (l + 1) * ‖a - b‖ + M ^ (l + 1) * ‖a - b‖ := add_le_add h1 h2
      _ = ((l + 2 : ℕ) : ℝ) * M ^ ((l + 2) - 1) * ‖a - b‖ := by
          rw [show (l + 2) - 1 = l + 1 from rfl]; push_cast; ring

private lemma continuousMap_eq_of_eq_on_interior {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (f g : C(closure Ω × frontier Ω, ℝ))
    (h : ∀ x (hx : x ∈ Ω), ∀ z : frontier Ω,
      f (⟨x, subset_closure hx⟩, z) = g (⟨x, subset_closure hx⟩, z)) : f = g := by
  ext ⟨x, z⟩
  by_contra hne
  have hε : 0 < dist (f (x, z)) (g (x, z)) / 2 := half_pos (dist_pos.mpr hne)
  let fz : C(closure Ω, ℝ) :=
    ⟨fun y ↦ f (y, z), f.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let gz : C(closure Ω, ℝ) :=
    ⟨fun y ↦ g (y, z), g.continuous.comp (continuous_id.prodMk continuous_const)⟩
  rcases Metric.continuousAt_iff.mp fz.continuous.continuousAt _ hε with ⟨δ₁, hδ₁, hfδ⟩
  rcases Metric.continuousAt_iff.mp gz.continuous.continuousAt _ hε with ⟨δ₂, hδ₂, hgδ⟩
  obtain ⟨y, hyΩ, hyd⟩ := Metric.mem_closure_iff.mp x.2 (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have hyd' : dist (⟨y, subset_closure hyΩ⟩ : closure Ω) x < min δ₁ δ₂ := by
    simpa [Subtype.dist_eq, dist_comm] using hyd
  have hf_lt := hfδ (lt_of_lt_of_le hyd' (min_le_left _ _))
  have hg_lt := hgδ (lt_of_lt_of_le hyd' (min_le_right _ _))
  change dist (f (⟨y, subset_closure hyΩ⟩, z)) (f (x, z)) < _ at hf_lt
  change dist (g (⟨y, subset_closure hyΩ⟩, z)) (g (x, z)) < _ at hg_lt
  rw [dist_comm (f (⟨y, subset_closure hyΩ⟩, z))] at hf_lt
  have htri : dist (f (x, z)) (g (x, z)) ≤
      dist (f (x, z)) (f (⟨y, subset_closure hyΩ⟩, z)) +
        dist (g (⟨y, subset_closure hyΩ⟩, z)) (g (x, z)) := by
    rw [h y hyΩ z]; exact dist_triangle _ _ _
  linarith

/-- Connection to `IsNeumannHelmholtzGreenKernel.integralEquation_of_poly_solution`: any classical
solution `u_cl` to the polynomial Neumann PDE with `‖u_cl‖ ≤ polyNu L u₀` agrees with the
convergent polynomial Born series sum when `polyK L u₀ * kernelMu Ω k G * ‖β‖ < 1`. -/
theorem polyBornSeries_eq_classicalPolySolution (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsNeumannHelmholtzGreenKernel Ω k G) {L : ℕ} (hL : 2 ≤ L)
    (u₀ u_cl : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L)
    (hβ : polyK L u₀ * kernelMu Ω k G * ‖β‖ < 1) (hu_cl_bound : ‖u_cl‖ ≤ polyNu L u₀)
    (g : frontier Ω → EuclideanSpace ℝ (Fin d) → ℝ) (β_fun : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hβ_ae : ∀ l (hl : l ∈ Finset.Icc 2 L),
      β_fun l =ᵐ[MeasureTheory.volume.restrict Ω] fun y ↦ (β ⟨l, hl⟩) y)
    (hpde : ∀ z : frontier Ω, ∃ u₀_z u_z : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ y (hy : y ∈ closure Ω), u₀_z y = u₀ (⟨y, hy⟩, z)) ∧
      (∀ y (hy : y ∈ closure Ω), u_z y = u_cl (⟨y, hy⟩, z)) ∧
      IsClassicalBackgroundNeumannSolution Ω k (g z) u₀_z ∧
      IsClassicalPolyNeumannSolution Ω k L β_fun (g z) u_z) :
    u_cl = ∑' n, polyBornInteriorOp hΩ k hG.isL1ContinuousKernel L u₀ n (fun _ ↦ β) := by
  let T : C(closure Ω × frontier Ω, ℝ) → C(closure Ω × frontier Ω, ℝ) := fun v ↦
    u₀ + ∑ l ∈ (Finset.Icc 2 L).attach,
      bornBilinearOp hΩ k hG.isL1ContinuousKernel (v ^ l.1) (β l)
  let u_sum := ∑' n, polyBornInteriorOp hΩ k hG.isL1ContinuousKernel L u₀ n (fun _ ↦ β)
  have hu_sum_fp : T u_sum = u_sum :=
    (polyBornSeries_eq_integralEquation hΩ k hG.isL1ContinuousKernel hL u₀ β hβ).symm
  have hu_sum_bound : ‖u_sum‖ ≤ polyNu L u₀ :=
    polyBornSeries_norm_le_polyNu hΩ k hG.isL1ContinuousKernel hL u₀ β hβ
  have hu_cl_fp : T u_cl = u_cl := by
    refine (continuousMap_eq_of_eq_on_interior u_cl (T u_cl) fun x hx z ↦ ?_).symm
    obtain ⟨u₀_z, u_z, hu₀_ext, hu_ext, hu₀_sol, hu_sol⟩ := hpde z
    have hie := hG.integralEquation_of_poly_solution hd hΩ hu₀_sol hu_sol hx
    rw [hu_ext x (subset_closure hx), hu₀_ext x (subset_closure hx)] at hie
    have h_all_ae : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω),
        ∀ l : {l : ℕ // l ∈ Finset.Icc 2 L}, β_fun l.1 y = (β l) y :=
      ae_all_iff.mpr fun l ↦ hβ_ae l.1 l.2
    have h_ae_int :
        (∫ y in Ω, G x y * ∑ l ∈ Finset.Icc 2 L, β_fun l y * u_z y ^ l) =
          ∫ y in Ω, G x y * ∑ l ∈ (Finset.Icc 2 L).attach, (β l) y *
            (by classical exact if hy : y ∈ closure Ω then u_cl (⟨y, hy⟩, z) ^ l.1 else 0) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, h_all_ae] with y hyΩ hyβ
      have hycl : y ∈ closure Ω := subset_closure hyΩ
      congr 1; rw [← Finset.sum_attach (Finset.Icc 2 L) (fun l ↦ β_fun l y * u_z y ^ l)]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hyβ l, hu_ext y hycl]; simp [hycl]
    have hT_eval : (T u_cl) (⟨x, subset_closure hx⟩, z) = u₀ (⟨x, subset_closure hx⟩, z) -
        k ^ 2 * ∫ y in Ω, G x y * ∑ l ∈ (Finset.Icc 2 L).attach, (β l) y *
          (by classical exact if hy : y ∈ closure Ω then u_cl (⟨y, hy⟩, z) ^ l.1 else 0) := by
      dsimp only [T]
      rw [ContinuousMap.add_apply,
        sum_bornBilinearOp_eval hΩ k hG.isL1ContinuousKernel L u_cl β hx z,
        ← sub_eq_add_neg]
    rw [h_ae_int] at hie; rw [hie, hT_eval]
  have h_lip : ‖T u_cl - T u_sum‖ ≤ (polyK L u₀ * kernelMu Ω k G * ‖β‖) * ‖u_cl - u_sum‖ := by
    by_cases hu : ‖u₀‖ = 0
    · have hnu0 : polyNu L u₀ = 0 := by rw [polyNu_def, hu, mul_zero]
      have h1 : u_cl = 0 := norm_le_zero_iff.mp (hu_cl_bound.trans hnu0.le)
      have h2 : u_sum = 0 := norm_le_zero_iff.mp (hu_sum_bound.trans hnu0.le)
      simp [h1, h2]
    · have hν : 0 < ‖u₀‖ := lt_of_le_of_ne (norm_nonneg u₀) (Ne.symm hu)
      have hnu_pos : 0 < polyNu L u₀ := polyNu_pos hL (norm_pos_iff.mp hν)
      have hM_le : max ‖u_cl‖ ‖u_sum‖ ≤ polyNu L u₀ := max_le hu_cl_bound hu_sum_bound
      have hT_sub : T u_cl - T u_sum = ∑ l ∈ (Finset.Icc 2 L).attach,
          bornBilinearOp hΩ k hG.isL1ContinuousKernel (u_cl ^ l.1 - u_sum ^ l.1) (β l) := by
        dsimp only [T]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [← sub_apply, ← map_sub]
      rw [hT_sub]
      calc
        ‖∑ l ∈ (Finset.Icc 2 L).attach,
            bornBilinearOp hΩ k hG.isL1ContinuousKernel (u_cl ^ l.1 - u_sum ^ l.1) (β l)‖
            ≤ ∑ l ∈ (Finset.Icc 2 L).attach,
                ‖bornBilinearOp hΩ k hG.isL1ContinuousKernel (u_cl ^ l.1 - u_sum ^ l.1) (β l)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ l ∈ (Finset.Icc 2 L).attach,
              kernelMu Ω k G * ((l.1 : ℝ) * (polyNu L u₀) ^ (l.1 - 1) * ‖u_cl - u_sum‖) * ‖β‖ :=
            Finset.sum_le_sum fun l _ ↦ by
              have hpow_le : ‖u_cl ^ l.1 - u_sum ^ l.1‖ ≤
                  (l.1 : ℝ) * (polyNu L u₀) ^ (l.1 - 1) * ‖u_cl - u_sum‖ :=
                (norm_pow_sub_pow_le u_cl u_sum l.1).trans (by gcongr)
              refine (norm_bornBilinearOp_apply_le hΩ k hG.isL1ContinuousKernel _ _).trans ?_
              exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (kernelMu_nonneg Ω k G))
                (norm_polySusceptibility_coord_le β l) (norm_nonneg _) (mul_nonneg
                  (kernelMu_nonneg Ω k G) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                    (pow_nonneg hnu_pos.le _)) (norm_nonneg _)))
        _ = (kernelMu Ω k G * ‖β‖ * ‖u_cl - u_sum‖) *
              ∑ l ∈ Finset.Icc 2 L, (l : ℝ) * (polyNu L u₀) ^ (l - 1) := by
              rw [Finset.sum_attach (Finset.Icc 2 L) (fun l ↦ kernelMu Ω k G *
                ((l : ℝ) * (polyNu L u₀) ^ (l - 1) * ‖u_cl - u_sum‖) * ‖β‖), Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ ≤ (kernelMu Ω k G * ‖β‖ * ‖u_cl - u_sum‖) * polyK L u₀ := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (kernelMu_nonneg Ω k G)
                (norm_nonneg β)) (norm_nonneg _))
              have h_le_L :
                  ∑ l ∈ Finset.Icc 2 L, (l : ℝ) * (polyNu L u₀) ^ (l - 1) ≤
                    ∑ l ∈ Finset.Icc 2 L, (L : ℝ) * (polyNu L u₀) ^ (l - 1) :=
                Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (Finset.mem_Icc.mp hl).2) (pow_nonneg hnu_pos.le _)
              refine h_le_L.trans_eq ?_
              have h_eq_Q :
                  (∑ l ∈ Finset.Icc 2 L, (L : ℝ) * (polyNu L u₀) ^ (l - 1)) * polyNu L u₀ =
                    (L : ℝ) * polyQ L (polyNu L u₀) := by
                rw [polyQ_def, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                have hl1 : 1 ≤ l := by have := (Finset.mem_Icc.mp hl).1; omega
                rw [mul_assoc, ← pow_succ, show l - 1 + 1 = l from by omega]
              rw [← mul_div_cancel_right₀
                (∑ l ∈ Finset.Icc 2 L, (L : ℝ) * (polyNu L u₀) ^ (l - 1)) hnu_pos.ne', h_eq_Q,
                polyK_def, polyNu_def]
              field_simp [(sub_one_pos hL).ne', hν.ne']
        _ = (polyK L u₀ * kernelMu Ω k G * ‖β‖) * ‖u_cl - u_sum‖ := by ring
  rw [hu_cl_fp, hu_sum_fp] at h_lip
  have h0 : (1 - polyK L u₀ * kernelMu Ω k G * ‖β‖) * ‖u_cl - u_sum‖ ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 (sub_pos.mpr hβ)))

end ForwardBoundsAndConvergence

section GeneralPolynomialIBS

variable {d : ℕ}

/-- Auxiliary IBS constant `C = max 2 (‖𝒦₁‖ ν K μ)` for general polynomial nonlinearities
(`arXiv:2410.04998`, line 263). -/
def polyIbsC (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) : ℝ :=
  ibsC ‖𝒦₁‖ (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G)

theorem polyIbsC_def (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    polyIbsC Ω k G L 𝒦₁ u₀ = ibsC ‖𝒦₁‖ (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G) := by
  rw [polyIbsC]

theorem polyIbsC_eq (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) {L : ℕ} (hL : 2 ≤ L)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    polyIbsC Ω k G L 𝒦₁ u₀ =
      max 2 (‖𝒦₁‖ * ((L : ℝ) * polyQ L (((L : ℝ) / ((L : ℝ) - 1)) * ‖u₀‖) *
        kernelMu Ω k G)) := by
  rw [polyIbsC_def, ibsC_def, polyNu_mul_polyK_eq hL]

/-- Convergence radius `r = (1 / (2 K μ)) * (√(16 C^2 + 1) - 4 C)` for the general polynomial
inverse Born series (`arXiv:2410.04998`, eq. (261)). -/
def polyIbsRadius (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) : ℝ :=
  (1 / (2 * polyK L u₀ * kernelMu Ω k G)) *
    (Real.sqrt (16 * (polyIbsC Ω k G L 𝒦₁ u₀) ^ 2 + 1) - 4 * polyIbsC Ω k G L 𝒦₁ u₀)

theorem polyIbsRadius_def (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    polyIbsRadius Ω k G L 𝒦₁ u₀ =
      (1 / (2 * polyK L u₀ * kernelMu Ω k G)) *
        (Real.sqrt (16 * (polyIbsC Ω k G L 𝒦₁ u₀) ^ 2 + 1) - 4 * polyIbsC Ω k G L 𝒦₁ u₀) := by
  rw [polyIbsRadius]

theorem polyIbsRadius_eq_ibsRadius (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    polyIbsRadius Ω k G L 𝒦₁ u₀ =
      ibsRadius ‖𝒦₁‖ (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G) (polyK L u₀ * kernelMu Ω k G) := by
  rw [polyIbsRadius_def, ibsRadius_def, polyIbsC_def, mul_assoc 2]

/-- Approximation error radius for the general polynomial inverse Born series. -/
def polyIbsErrorRadius (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) : ℝ :=
  ibsErrorRadius ‖𝒦₁‖ (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G) (polyK L u₀ * kernelMu Ω k G)

theorem polyIbsErrorRadius_def (Ω : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    polyIbsErrorRadius Ω k G L 𝒦₁ u₀ =
      ibsErrorRadius ‖𝒦₁‖ (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G)
        (polyK L u₀ * kernelMu Ω k G) := by rw [polyIbsErrorRadius]

private lemma pos_of_lt_polyIbsRadius {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℕ} (hL : 2 ≤ L)
    {𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L}
    {u₀ : C(closure Ω × frontier Ω, ℝ)} {φ : C(frontier Ω × frontier Ω, ℝ)}
    (hφ : ‖𝒦₁ φ‖ < polyIbsRadius Ω k G L 𝒦₁ u₀) : 0 < polyK L u₀ * kernelMu Ω k G := by
  rcases eq_or_lt_of_le (mul_nonneg (polyK_nonneg hL u₀) (kernelMu_nonneg Ω k G)) with h0 | hpos
  · have hr0 : polyIbsRadius Ω k G L 𝒦₁ u₀ = 0 := by
      rw [polyIbsRadius_def, mul_assoc 2, ← h0, mul_zero, div_zero, zero_mul]
    rw [hr0] at hφ; linarith [norm_nonneg (𝒦₁ φ)]
  · exact hpos

private lemma polyBornBoundaryOp_opNorm_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    ‖polyBornBoundaryOp hΩ k hG L u₀ n‖ ≤
      (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G) * (polyK L u₀ * kernelMu Ω k G) ^ (n - 1) := by
  refine (norm_polyBornBoundaryOp_le hΩ k hG hL u₀ n).trans_eq ?_
  have hpow : (polyK L u₀ * kernelMu Ω k G) ^ n =
      (polyK L u₀ * kernelMu Ω k G) * (polyK L u₀ * kernelMu Ω k G) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow]; ring

/-- Convergence of the inverse Born series for general polynomial nonlinearities
(`arXiv:2410.04998`, Section 5, eqs. (260)–(263)). -/
theorem poly_inverseBornSeries_summable {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (φ : C(frontier Ω × frontier Ω, ℝ))
    (hφ : ‖𝒦₁ φ‖ < polyIbsRadius Ω k G L 𝒦₁ u₀) :
    Summable (fun m ↦ inverseBornTerm (polyBornBoundaryOp hΩ k hG L u₀) 𝒦₁ (m + 1) φ) ∧
      Summable (fun m ↦ ‖inverseBornTerm (polyBornBoundaryOp hΩ k hG L u₀) 𝒦₁ (m + 1) φ‖) ∧
      ∑' m, ‖inverseBornTerm (polyBornBoundaryOp hΩ k hG L u₀) 𝒦₁ (m + 1) φ‖ <
        polyIbsErrorRadius Ω k G L 𝒦₁ u₀ := by
  have hμ := pos_of_lt_polyIbsRadius hL hφ
  have hν : 0 ≤ polyNu L u₀ * polyK L u₀ * kernelMu Ω k G :=
    mul_nonneg (mul_nonneg (polyNu_nonneg hL u₀) (polyK_nonneg hL u₀)) (kernelMu_nonneg Ω k G)
  rw [polyIbsRadius_eq_ibsRadius] at hφ; rw [polyIbsErrorRadius_def]
  exact inverseBornSeries_summable hν hμ
    (fun n hn ↦ polyBornBoundaryOp_opNorm_le hΩ k hG hL u₀ hn) hφ

/-- Approximation error bound for the general polynomial inverse Born series
(`arXiv:2410.04998`, Section 5, eqs. (260)–(263)). -/
theorem poly_inverseBornSeries_error_bound {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (φ : C(frontier Ω × frontier Ω, ℝ))
    (hφ : ‖𝒦₁ φ‖ < polyIbsRadius Ω k G L 𝒦₁ u₀) {β βtilde : PolySusceptibility Ω L}
    (hβ : HasSum (fun n ↦ polyBornBoundaryOp hΩ k hG L u₀ (n + 1) (fun _ ↦ β)) φ)
    (hβtilde : βtilde = ∑' m, inverseBornTerm (polyBornBoundaryOp hΩ k hG L u₀) 𝒦₁ (m + 1) φ)
    (hM : max ‖β‖ ‖βtilde‖ < polyIbsErrorRadius Ω k G L 𝒦₁ u₀) :
    ‖β - βtilde‖ ≤
      (1 - (‖𝒦₁‖ * (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G)) /
        (1 - (polyK L u₀ * kernelMu Ω k G) * max ‖β‖ ‖βtilde‖) ^ 2 +
        ‖𝒦₁‖ * (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G))⁻¹ *
        ‖β - 𝒦₁ (polyBornBoundaryOp hΩ k hG L u₀ 1 (fun _ ↦ β))‖ := by
  have hμ := pos_of_lt_polyIbsRadius hL hφ
  have hν : 0 ≤ polyNu L u₀ * polyK L u₀ * kernelMu Ω k G :=
    mul_nonneg (mul_nonneg (polyNu_nonneg hL u₀) (polyK_nonneg hL u₀)) (kernelMu_nonneg Ω k G)
  rw [polyIbsRadius_eq_ibsRadius] at hφ; rw [polyIbsErrorRadius_def] at hM
  exact inverseBornSeries_error_bound hν hμ
    (fun n hn ↦ polyBornBoundaryOp_opNorm_le hΩ k hG hL u₀ hn) hφ hβ hβtilde hM

/-- Combined forward-to-inverse error bound when `β` lies in the forward convergence ball and
`φ = (u - u₀)|_{∂Ω × ∂Ω}`. -/
theorem poly_inverseBornSeries_error_bound_of_forward {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)]
    [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {L : ℕ} (hL : 2 ≤ L)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : PolySusceptibility Ω L)
    (hβ_fwd : polyK L u₀ * kernelMu Ω k G * ‖β‖ < 1) {φ : C(frontier Ω × frontier Ω, ℝ)}
    (hφ_data : φ = boundaryRestrictCLM Ω
      ((∑' n, polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)) - u₀))
    (hφ : ‖𝒦₁ φ‖ < polyIbsRadius Ω k G L 𝒦₁ u₀) {βtilde : PolySusceptibility Ω L}
    (hβtilde : βtilde = ∑' m, inverseBornTerm (polyBornBoundaryOp hΩ k hG L u₀) 𝒦₁ (m + 1) φ)
    (hM : max ‖β‖ ‖βtilde‖ < polyIbsErrorRadius Ω k G L 𝒦₁ u₀) :
    ‖β - βtilde‖ ≤
      (1 - (‖𝒦₁‖ * (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G)) /
        (1 - (polyK L u₀ * kernelMu Ω k G) * max ‖β‖ ‖βtilde‖) ^ 2 +
        ‖𝒦₁‖ * (polyNu L u₀ * polyK L u₀ * kernelMu Ω k G))⁻¹ *
        ‖β - 𝒦₁ (polyBornBoundaryOp hΩ k hG L u₀ 1 (fun _ ↦ β))‖ := by
  obtain ⟨ha_int, _, _, _⟩ := polyBornSeries_summable hΩ k hG hL u₀ β hβ_fwd
  have h_split : (∑' n, polyBornInteriorOp hΩ k hG L u₀ n (fun _ ↦ β)) - u₀ =
      ∑' n, polyBornInteriorOp hΩ k hG L u₀ (n + 1) (fun _ ↦ β) := by
    rw [ha_int.tsum_eq_zero_add]; simp
  have h_hasSum : HasSum (fun n ↦ polyBornBoundaryOp hΩ k hG L u₀ (n + 1) (fun _ ↦ β)) φ := by
    rw [hφ_data, h_split]
    simpa [polyBornBoundaryOp_apply] using
      ((summable_nat_add_iff 1).mpr ha_int).hasSum.mapL (boundaryRestrictCLM Ω)
  exact poly_inverseBornSeries_error_bound hΩ k hG hL 𝒦₁ u₀ φ hφ h_hasSum hβtilde hM

/-- Small-data scaling limit for general polynomial nonlinearities (`arXiv:2410.04998`, line 263):
when `u₀` is scaled by `γ > 0` and `‖𝒦₁ γ‖ * Q((L / (L - 1)) γ ‖u₀‖)` remains bounded, the
convergence radius `polyIbsRadius` tends to `+∞` as `γ → 0⁺`. -/
theorem tendsto_polyIbsRadius_atTop {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) {L : ℕ} (hL : 2 ≤ L)
    (hμ : 0 < kernelMu Ω k G) {u₀ : C(closure Ω × frontier Ω, ℝ)} (hu₀ : u₀ ≠ 0) (M_bound : ℝ)
    (𝒦₁ : ℝ → C(frontier Ω × frontier Ω, ℝ) →L[ℝ] PolySusceptibility Ω L)
    (hbound : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ‖𝒦₁ γ‖ * polyQ L (((L : ℝ) / ((L : ℝ) - 1)) * (γ * ‖u₀‖)) ≤ M_bound) :
    Tendsto (fun γ ↦ polyIbsRadius Ω k G L (𝒦₁ γ) (γ • u₀)) (𝓝[>] 0) atTop := by
  let C_max : ℝ := max 2 ((L : ℝ) * kernelMu Ω k G * M_bound)
  have hC_max_pos : 0 < C_max := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  have hsqrt_gt : 4 * C_max < Real.sqrt (16 * C_max ^ 2 + 1) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  let δ₀ : ℝ := (1 / 2 : ℝ) * (Real.sqrt (16 * C_max ^ 2 + 1) - 4 * C_max)
  have hδ₀ : 0 < δ₀ := mul_pos (by norm_num) (sub_pos.mpr hsqrt_gt)
  let C_K : ℝ :=
    (∑ l ∈ Finset.Icc 2 L, ((L : ℝ) ^ l / ((L : ℝ) - 1) ^ (l - 1)) * ‖u₀‖ ^ (l - 2)) * ‖u₀‖
  have hCK_pos : 0 < C_K := by
    have h_sum_pos :
        0 < ∑ l ∈ Finset.Icc 2 L, ((L : ℝ) ^ l / ((L : ℝ) - 1) ^ (l - 1)) * ‖u₀‖ ^ (l - 2) := by
      refine Finset.sum_pos' (fun l _ ↦ mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg L) l)
        (pow_nonneg (sub_one_pos hL).le _)) (pow_nonneg (norm_nonneg u₀) _))
        ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, ?_⟩
      simp only [Nat.sub_self, pow_zero, mul_one, show 2 - 1 = 1 from rfl, pow_one]
      exact div_pos (by positivity) (sub_one_pos hL)
    exact mul_pos h_sum_pos (norm_pos_iff.mpr hu₀)
  rw [Filter.tendsto_atTop]; intro R
  let R' : ℝ := max R 1
  let γ_max : ℝ := min 1 (δ₀ / (R' * C_K * kernelMu Ω k G))
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hγ_max : 0 < γ_max := lt_min one_pos (div_pos hδ₀ (mul_pos (mul_pos hR' hCK_pos) hμ))
  filter_upwards [Ioo_mem_nhdsGT hγ_max, hbound] with γ hγ_Ioo hγ_bd
  have hγ0 : 0 < γ := hγ_Ioo.1
  have hγ1 : γ ≤ 1 := (le_of_lt hγ_Ioo.2).trans (min_le_left _ _)
  have hγ_R' : γ ≤ δ₀ / (R' * C_K * kernelMu Ω k G) :=
    (le_of_lt hγ_Ioo.2).trans (min_le_right _ _)
  have hnorm_γ : ‖γ • u₀‖ = γ * ‖u₀‖ := by rw [norm_smul, Real.norm_of_nonneg hγ0.le]
  have hCγ_le : polyIbsC Ω k G L (𝒦₁ γ) (γ • u₀) ≤ C_max := by
    rw [polyIbsC_eq Ω k G hL, hnorm_γ]
    refine max_le (le_max_left 2 _) (le_trans ?_ (le_max_right 2 _))
    calc
      ‖𝒦₁ γ‖ * ((L : ℝ) * polyQ L (((L : ℝ) / ((L : ℝ) - 1)) * (γ * ‖u₀‖)) * kernelMu Ω k G)
          = (L : ℝ) * kernelMu Ω k G *
              (‖𝒦₁ γ‖ * polyQ L (((L : ℝ) / ((L : ℝ) - 1)) * (γ * ‖u₀‖))) := by ring
      _ ≤ (L : ℝ) * kernelMu Ω k G * M_bound :=
          mul_le_mul_of_nonneg_left hγ_bd (mul_nonneg (Nat.cast_nonneg L) hμ.le)
  have hCγ_nn : 0 ≤ polyIbsC Ω k G L (𝒦₁ γ) (γ • u₀) := by
    rw [polyIbsC_def, ibsC_def]; exact le_trans (by norm_num) (le_max_left 2 _)
  have hnum_ge : 2 * δ₀ ≤
      Real.sqrt (16 * (polyIbsC Ω k G L (𝒦₁ γ) (γ • u₀)) ^ 2 + 1) -
        4 * polyIbsC Ω k G L (𝒦₁ γ) (γ • u₀) := by
    set Cγ := polyIbsC Ω k G L (𝒦₁ γ) (γ • u₀)
    have hSγ_pos : 0 < Real.sqrt (16 * Cγ ^ 2 + 1) + 4 * Cγ := by positivity
    have h_add_le : Real.sqrt (16 * Cγ ^ 2 + 1) + 4 * Cγ ≤
        Real.sqrt (16 * C_max ^ 2 + 1) + 4 * C_max :=
      add_le_add (Real.sqrt_le_sqrt (by nlinarith)) (by linarith)
    have hidγ : (Real.sqrt (16 * Cγ ^ 2 + 1) - 4 * Cγ) *
        (Real.sqrt (16 * Cγ ^ 2 + 1) + 4 * Cγ) = 1 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ 16 * Cγ ^ 2 + 1); nlinarith
    have hidm : (Real.sqrt (16 * C_max ^ 2 + 1) - 4 * C_max) *
        (Real.sqrt (16 * C_max ^ 2 + 1) + 4 * C_max) = 1 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ 16 * C_max ^ 2 + 1); nlinarith
    have h_inv_le := one_div_le_one_div_of_le hSγ_pos h_add_le
    rw [← eq_one_div_of_mul_eq_one_left hidm, ← eq_one_div_of_mul_eq_one_left hidγ] at h_inv_le
    dsimp only [δ₀]; linarith
  have hK_le : polyK L (γ • u₀) ≤ C_K * γ := by
    have h_norm_le : ‖γ • u₀‖ ≤ ‖u₀‖ := by
      rw [hnorm_γ]; simpa using mul_le_mul_of_nonneg_right hγ1 (norm_nonneg u₀)
    calc
      polyK L (γ • u₀)
          ≤ (∑ l ∈ Finset.Icc 2 L, ((L : ℝ) ^ l / ((L : ℝ) - 1) ^ (l - 1)) * ‖u₀‖ ^ (l - 2)) *
              ‖γ • u₀‖ := polyK_le_mul_norm hL (norm_nonneg u₀) h_norm_le
      _ = C_K * γ := by rw [hnorm_γ]; dsimp only [C_K]; ring
  have hK_pos : 0 < polyK L (γ • u₀) := polyK_pos hL (smul_ne_zero hγ0.ne' hu₀)
  have h_recip : 1 / (2 * (C_K * γ * kernelMu Ω k G)) ≤
      1 / (2 * polyK L (γ • u₀) * kernelMu Ω k G) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [hK_le, hμ])
  have hR'_le : R ≤ δ₀ / (γ * C_K * kernelMu Ω k G) := by
    have h1 := (le_div_iff₀ (mul_pos (mul_pos hR' hCK_pos) hμ)).mp hγ_R'
    have h2 : R' ≤ δ₀ / (γ * C_K * kernelMu Ω k G) := by
      rw [le_div_iff₀ (mul_pos (mul_pos hγ0 hCK_pos) hμ)]; linarith
    exact (le_max_left R 1).trans h2
  calc
    R ≤ δ₀ / (γ * C_K * kernelMu Ω k G) := hR'_le
    _ = (1 / (2 * (C_K * γ * kernelMu Ω k G))) * (2 * δ₀) := by
          field_simp [hγ0.ne', hCK_pos.ne', hμ.ne']
    _ ≤ (1 / (2 * polyK L (γ • u₀) * kernelMu Ω k G)) *
          (Real.sqrt (16 * (polyIbsC Ω k G L (𝒦₁ γ) (γ • u₀)) ^ 2 + 1) -
            4 * polyIbsC Ω k G L (𝒦₁ γ) (γ • u₀)) :=
          mul_le_mul h_recip hnum_ge (by positivity) (by positivity)
    _ = polyIbsRadius Ω k G L (𝒦₁ γ) (γ • u₀) := (polyIbsRadius_def Ω k G L (𝒦₁ γ) (γ • u₀)).symm

end GeneralPolynomialIBS

end

end Papers.arxiv_2410_04998
