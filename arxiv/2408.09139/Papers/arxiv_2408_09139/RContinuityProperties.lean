module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Michel Théra, "Explicit
   Convergence Rate of The Proximal Point Algorithm under R-Continuity", arXiv:2408.09139v1,
   https://arxiv.org/abs/2408.09139v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09139.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Properties of $R$-Continuity and Global $R$-Lipschitz Continuity

Formalization of Section 3 of Ba Khiet Le and Michel Théra, *Explicit Convergence Rate of The
Proximal Point Algorithm under R-Continuity* (`arXiv:2408.09139v1`), proved under standard Lean
axioms:

1. **Sum and difference preservation (`Theorem 4`)**: $R$-continuity at a point is preserved
   under operator addition and subtraction (`IsRContinuousAt.opAdd`, `IsRContinuousAt.opSub`).
2. **Local compactness and closed graph at zero (`Theorem 5` and `Theorem 6`)**: an operator
   with closed graph at zero that is locally compact at zero is $R$-continuous at zero
   (`isRContinuousAt_zero_of_hasClosedGraphAtZero_of_locallyCompact`), and conversely an
   $R$-continuous operator at zero with closed value at zero has closed graph at zero
   (`IsRContinuousAt.hasClosedGraphAtZero`).
3. **Hoffman consistency (`Theorem 7`)**: $R$-continuity of $A^{-1}$ at $0$ implies quantitative
   error-bound consistency of $0 \in A(x)$ (`hoffman_consistency_of_isRContinuousAt_opInv`).
4. **Global $R$-Lipschitz continuity of inverses (`Theorem 8`, `Proposition 9`,
   `Proposition 10`)**: global $R$-Lipschitz continuity of the inverse of any finite-dimensional
   linear operator or matrix (`isGloballyRLipschitz_opInv_ofFun_linearMap`,
   `isGloballyRLipschitz_opInv_toEuclideanLin`), of $B + F \circ B$ for a matrix $B$ and monotone
   operator $F$ (`isGloballyRLipschitz_opInv_add_comp_matrix`), and of $B + C$ when $B$ is
   $\kappa$-coercive and $(B, C)$ is monotone in a normed space
   (`isGloballyRLipschitz_opInv_opAdd_of_isSetCoercive`).

## Main declarations

- `Papers.arxiv_2408_09139.IsRContinuousAt.opAdd`
- `Papers.arxiv_2408_09139.IsRContinuousAt.opSub`
- `Papers.arxiv_2408_09139.isRContinuousAt_zero_of_hasClosedGraphAtZero_of_locallyCompact`
- `Papers.arxiv_2408_09139.IsRContinuousAt.hasClosedGraphAtZero`
- `Papers.arxiv_2408_09139.hoffman_consistency_of_isRContinuousAt_opInv`
- `Papers.arxiv_2408_09139.isGloballyRLipschitz_opInv_ofFun_linearMap`
- `Papers.arxiv_2408_09139.isGloballyRLipschitz_opInv_toEuclideanLin`
- `Papers.arxiv_2408_09139.isGloballyRLipschitz_opInv_add_comp_matrix`
- `Papers.arxiv_2408_09139.isGloballyRLipschitz_opInv_opAdd_of_isSetCoercive`

## Source correspondence

- `LT.tex`, Section 3:
  - Theorem 4 (sum and difference of $R$-continuous operators): `IsRContinuousAt.opAdd`,
    `IsRContinuousAt.opSub`.
  - Theorem 5:
    `isRContinuousAt_zero_of_hasClosedGraphAtZero_of_locallyCompact`.
  - Theorem 6: `IsRContinuousAt.hasClosedGraphAtZero`.
  - Theorem 7: `hoffman_consistency_of_isRContinuousAt_opInv`.
  - Theorem 8: `isGloballyRLipschitz_opInv_ofFun_linearMap`,
    `isGloballyRLipschitz_opInv_toEuclideanLin`.
  - Proposition 9: `isGloballyRLipschitz_opInv_add_comp_matrix`.
  - Proposition 10: `isGloballyRLipschitz_opInv_opAdd_of_isSetCoercive`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Proposition 3(a) and Example 1.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2408_09139

open MonotoneOperator
open PaperLib.MonotoneOperator

section RContinuityAlgebraAndGraph

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- The sum `MonotoneOperator.opAdd A₁ A₂` of two operators that are $R$-continuous at `x₀` is
$R$-continuous at `x₀`. -/
theorem IsRContinuousAt.opAdd {A₁ A₂ : X → Set Y} {x₀ : X}
    (h₁ : IsRContinuousAt A₁ x₀) (h₂ : IsRContinuousAt A₂ x₀) :
    IsRContinuousAt (MonotoneOperator.opAdd A₁ A₂) x₀ := by
  rcases h₁ with ⟨hdom₁, σ₁, hσ₁, ρ₁, hmono₁, h0₁, hlim₁, hb₁⟩
  rcases h₂ with ⟨hdom₂, σ₂, hσ₂, ρ₂, hmono₂, h0₂, hlim₂, hb₂⟩
  have hdom : x₀ ∈ effectiveDomain (MonotoneOperator.opAdd A₁ A₂) := by
    rw [effectiveDomain_opAdd]
    exact ⟨hdom₁, hdom₂⟩
  refine ⟨hdom, min σ₁ σ₂, lt_min hσ₁ hσ₂, fun r ↦ 2 * max (ρ₁ r) (ρ₂ r), ?_, by simp [h0₁, h0₂],
    ?_, fun x hx y hy ↦ ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hle
    exact mul_le_mul_of_nonneg_left
      (max_le_max (hmono₁ hr₁ hr₂ hle) (hmono₂ hr₁ hr₂ hle)) zero_le_two
  · simpa using (hlim₁.max hlim₂).const_mul 2
  · have hx₁ : x ∈ Metric.closedBall x₀ σ₁ :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hx
    have hx₂ : x ∈ Metric.closedBall x₀ σ₂ :=
      Metric.closedBall_subset_closedBall (min_le_right _ _) hx
    rw [mem_opAdd_iff] at hy
    rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    obtain ⟨y₁₀, hy₁₀, hle₁⟩ := hb₁ x hx₁ y₁ hy₁
    obtain ⟨y₂₀, hy₂₀, hle₂⟩ := hb₂ x hx₂ y₂ hy₂
    refine ⟨y₁₀ + y₂₀, mem_opAdd_iff.mpr ⟨y₁₀, hy₁₀, y₂₀, hy₂₀, rfl⟩, ?_⟩
    have hsplit : y₁ + y₂ - (y₁₀ + y₂₀) = (y₁ - y₁₀) + (y₂ - y₂₀) := by abel
    calc ‖y₁ + y₂ - (y₁₀ + y₂₀)‖
        = ‖(y₁ - y₁₀) + (y₂ - y₂₀)‖ := by rw [hsplit]
      _ ≤ ‖y₁ - y₁₀‖ + ‖y₂ - y₂₀‖ := norm_add_le _ _
      _ ≤ ρ₁ ‖x - x₀‖ + ρ₂ ‖x - x₀‖ := add_le_add hle₁ hle₂
      _ ≤ 2 * max (ρ₁ ‖x - x₀‖) (ρ₂ ‖x - x₀‖) := by
        linarith [le_max_left (ρ₁ ‖x - x₀‖) (ρ₂ ‖x - x₀‖),
          le_max_right (ρ₁ ‖x - x₀‖) (ρ₂ ‖x - x₀‖)]

private theorem IsRContinuousAt.opNeg {A : X → Set Y} {x₀ : X} (h : IsRContinuousAt A x₀) :
    IsRContinuousAt (fun x ↦ Neg.neg '' A x) x₀ := by
  rcases h with ⟨hdom, σ, hσ, ρ, hmono, h0, hlim, hb⟩
  refine ⟨hdom.image Neg.neg, σ, hσ, ρ, hmono, h0, hlim, fun x hx y hy ↦ ?_⟩
  rcases hy with ⟨z, hz, rfl⟩
  obtain ⟨z₀, hz₀, hle⟩ := hb x hx z hz
  refine ⟨-z₀, ⟨z₀, hz₀, rfl⟩, ?_⟩
  have hneg : -z - -z₀ = -(z - z₀) := by abel
  rw [hneg, norm_neg]
  exact hle

/-- The difference `MonotoneOperator.opAdd A₁ (fun x ↦ Neg.neg '' A₂ x)` of two operators that are
$R$-continuous at `x₀` is $R$-continuous at `x₀`. -/
theorem IsRContinuousAt.opSub {A₁ A₂ : X → Set Y} {x₀ : X}
    (h₁ : IsRContinuousAt A₁ x₀) (h₂ : IsRContinuousAt A₂ x₀) :
    IsRContinuousAt (MonotoneOperator.opAdd A₁ (fun x ↦ Neg.neg '' A₂ x)) x₀ :=
  IsRContinuousAt.opAdd h₁ (IsRContinuousAt.opNeg h₂)

/-- If `A` contains `0` in its effective domain, has closed graph at zero, and maps a closed ball
around `0` into a compact set, then `A` is $R$-continuous at `0`. -/
theorem isRContinuousAt_zero_of_hasClosedGraphAtZero_of_locallyCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {A : E → Set F} (hdom : (0 : E) ∈ effectiveDomain A)
    (hclosed : HasClosedGraphAtZero A)
    (hcomp : ∃ σ > (0 : ℝ), IsCompact (⋃ x ∈ Metric.closedBall (0 : E) σ, A x)) :
    IsRContinuousAt A 0 := by
  obtain ⟨σ, hσ, hK0⟩ := hcomp
  obtain ⟨K, hK_eq⟩ : ∃ K : Set F, K = ⋃ x ∈ Metric.closedBall (0 : E) σ, A x := ⟨_, rfl⟩
  have hK : IsCompact K := hK_eq ▸ hK0
  have hsub : ∀ x ∈ Metric.closedBall (0 : E) σ \ {0}, A x ⊆ K := by
    intro x hx
    rw [hK_eq]
    exact subset_biUnion_of_mem hx.1
  have hseq : IsSeqClosedGraphAt A 0 :=
    ⟨hdom, fun x y y₀ hy hx hy_lim ↦ hclosed x y y₀ hy hx hy_lim⟩
  exact isRContinuousAt_zero_of_isSeqClosedGraphAt_of_locallyCompact hseq ⟨σ, hσ, K, hK, hsub⟩

/-- If `A` is $R$-continuous at `0` and `A 0` is closed, then `A` has a closed graph at zero. -/
theorem IsRContinuousAt.hasClosedGraphAtZero
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {A : E → Set F} (hA : IsRContinuousAt A 0) (hclosed : IsClosed (A 0)) :
    HasClosedGraphAtZero A := by
  rcases hA with ⟨hdom, σ, hσ, ρ, hmono, h0, hlim, hbound⟩
  intro x y y₀ hy hx hy_lim
  have hdist_lim : Tendsto (fun k ↦ Metric.infDist (y k) (A 0)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    have hx_ball : ∀ᶠ k in atTop, x k ∈ Metric.closedBall (0 : E) (min σ (δ / 2)) :=
      hx.eventually (Metric.closedBall_mem_nhds (0 : E) (lt_min hσ (half_pos hδ)))
    filter_upwards [hx_ball] with k hk
    have hk_norm : ‖x k - 0‖ ≤ min σ (δ / 2) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hk
    have hk_σ : x k ∈ Metric.closedBall (0 : E) σ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hk_norm.trans (min_le_left _ _)
    obtain ⟨z, hz, hle⟩ := hbound (x k) hk_σ (y k) (hy k)
    have hρ_nn : 0 ≤ ρ ‖x k - 0‖ := by
      rw [← h0]
      exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _)
    have hinf_le : Metric.infDist (y k) (A 0) ≤ ρ ‖x k - 0‖ :=
      (Metric.infDist_le_dist_of_mem hz).trans ((dist_eq_norm _ _).trans_le hle)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    rcases eq_or_lt_of_le (norm_nonneg (x k - 0)) with hzero | hpos
    · rw [← hzero, h0] at hinf_le
      exact hinf_le.trans_lt hε
    · have hρ_lt : ρ ‖x k - 0‖ < ε := by
        have hd := hδ_bound (mem_Ioi.mpr hpos)
          (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
            exact lt_of_le_of_lt (hk_norm.trans (min_le_right _ _)) (half_lt_self hδ))
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hρ_nn] at hd
      exact hinf_le.trans_lt hρ_lt
  have hdist_y : Tendsto (fun k ↦ dist y₀ (y k)) atTop (𝓝 0) := by
    simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hy_lim
  have hsum_lim :
      Tendsto (fun k ↦ Metric.infDist (y k) (A 0) + dist y₀ (y k)) atTop (𝓝 0) := by
    simpa using hdist_lim.add hdist_y
  have hle0 : Metric.infDist y₀ (A 0) ≤ 0 :=
    ge_of_tendsto' hsum_lim fun k ↦ Metric.infDist_le_infDist_add_dist
  have hdist0 : Metric.infDist y₀ (A 0) = 0 := le_antisymm hle0 Metric.infDist_nonneg
  exact (hclosed.mem_iff_infDist_zero hdom).mpr hdist0

/-- Hoffman consistency: if `opInv A` is $R$-continuous at `0`, then there exist `σ > 0` and an
$R$-modulus `ρ` such that every `(x, y)` with `y ∈ A x` and `‖y‖ ≤ σ` admits `x₀ ∈ zeroSet A`
with `‖x - x₀‖ ≤ ρ ‖y‖` (and hence `Metric.infDist x (zeroSet A) ≤ ρ ‖y‖`). -/
theorem hoffman_consistency_of_isRContinuousAt_opInv {A : X → Set Y}
    (hinv : IsRContinuousAt (opInv A) 0) :
    ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
      MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
      ∀ {x : X} {y : Y}, y ∈ A x → ‖y‖ ≤ σ →
        (∃ x₀ ∈ zeroSet A, ‖x - x₀‖ ≤ ρ ‖y‖) ∧ Metric.infDist x (zeroSet A) ≤ ρ ‖y‖ := by
  rcases hinv with ⟨_, σ, hσ, ρ, hmono, h0, hlim, hbound⟩
  have hzero_eq : opInv A 0 = zeroSet A := by
    ext x
    simp [mem_opInv_iff, mem_zeroSet_iff]
  refine ⟨σ, hσ, ρ, hmono, h0, hlim, fun {x y} hy hy_norm ↦ ?_⟩
  have hy_ball : y ∈ Metric.closedBall (0 : Y) σ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy_norm
  obtain ⟨x₀, hx₀, hle⟩ := hbound y hy_ball x (mem_opInv_iff.mpr hy)
  rw [hzero_eq] at hx₀
  have hle' : ‖x - x₀‖ ≤ ρ ‖y‖ := by simpa using hle
  refine ⟨⟨x₀, hx₀, hle'⟩, ?_⟩
  exact (Metric.infDist_le_dist_of_mem hx₀).trans (by simpa [dist_eq_norm] using hle')

end RContinuityAlgebraAndGraph

section GlobalRLipschitzInverses

private lemma exists_norm_le_mul_linearMap_of_mem_ker_orthogonal
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (T : E₁ →ₗ[ℝ] E₂) :
    ∃ L > (0 : ℝ), ∀ z ∈ (LinearMap.ker T)ᗮ, ‖z‖ ≤ L * ‖T z‖ := by
  let K := LinearMap.ker T
  let φ : Kᗮ →ₗ[ℝ] E₂ := T.comp Kᗮ.subtype
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have hzK : (z : E₁) ∈ K := LinearMap.mem_ker.mpr hz
    have hz_bot : (z : E₁) ∈ (⊥ : Submodule ℝ E₁) := by
      rw [← Submodule.inf_orthogonal_eq_bot K]
      exact ⟨hzK, z.2⟩
    rw [Submodule.mem_bot] at hz_bot
    exact Subtype.ext hz_bot
  let e : Kᗮ ≃L[ℝ] LinearMap.range φ :=
    (LinearEquiv.ofInjective φ hφ_inj).toContinuousLinearEquiv
  refine ⟨‖(e.symm : LinearMap.range φ →L[ℝ] Kᗮ)‖ + 1,
    add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, fun z hz ↦ ?_⟩
  let z' : Kᗮ := ⟨z, hz⟩
  have hmem : φ z' ∈ LinearMap.range φ := LinearMap.mem_range_self φ z'
  have hsymm : (e.symm : LinearMap.range φ →L[ℝ] Kᗮ) ⟨φ z', hmem⟩ = z' :=
    (LinearEquiv.ofInjective φ hφ_inj).symm_apply_apply z'
  have hbound := (e.symm : LinearMap.range φ →L[ℝ] Kᗮ).le_opNorm ⟨φ z', hmem⟩
  rw [hsymm] at hbound
  have hnorm_z : ‖z'‖ = ‖z‖ := rfl
  have hnorm_φ : ‖(⟨φ z', hmem⟩ : LinearMap.range φ)‖ = ‖T z‖ := rfl
  rw [hnorm_z, hnorm_φ] at hbound
  calc ‖z‖ ≤ ‖(e.symm : LinearMap.range φ →L[ℝ] Kᗮ)‖ * ‖T z‖ := hbound
    _ ≤ (‖(e.symm : LinearMap.range φ →L[ℝ] Kᗮ)‖ + 1) * ‖T z‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- The set-valued inverse of any linear map from a finite-dimensional real inner product space
into a real normed space is globally $R$-Lipschitz continuous. -/
theorem isGloballyRLipschitz_opInv_ofFun_linearMap
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (T : E₁ →ₗ[ℝ] E₂) :
    IsGloballyRLipschitz (opInv (ofFun T)) := by
  obtain ⟨L, hL, hbound⟩ := exists_norm_le_mul_linearMap_of_mem_ker_orthogonal T
  let K := LinearMap.ker T
  let p : E₁ →L[ℝ] E₁ := K.starProjection
  intro y₀ hy₀
  refine ⟨hy₀, L, hL, fun y x hx ↦ ?_⟩
  rcases hy₀ with ⟨x₀, hx₀⟩
  rw [mem_opInv_iff, mem_ofFun_iff] at hx hx₀
  let x₁ : E₁ := (x₀ - p x₀) + p x
  have hpx₀ : T (p x₀) = 0 := LinearMap.mem_ker.mp (K.starProjection_apply_mem x₀)
  have hpx : T (p x) = 0 := LinearMap.mem_ker.mp (K.starProjection_apply_mem x)
  have hx₁ : T x₁ = y₀ := by
    dsimp [x₁]
    rw [map_add, map_sub, hx₀, hpx₀, hpx, sub_zero, add_zero]
  have hx₁_mem : x₁ ∈ opInv (ofFun T) y₀ := by
    rw [mem_opInv_iff, mem_ofFun_iff]
    exact hx₁.symm
  have hdiff_eq : x - x₁ = (x - x₀) - p (x - x₀) := by
    dsimp [x₁]
    rw [map_sub]
    abel
  have hdiff_orth : x - x₁ ∈ Kᗮ := by
    rw [hdiff_eq]
    exact K.sub_starProjection_mem_orthogonal (x - x₀)
  have hT_diff : T (x - x₁) = y - y₀ := by
    rw [map_sub, hx, hx₁]
  refine ⟨x₁, hx₁_mem, ?_⟩
  calc ‖x - x₁‖ ≤ L * ‖T (x - x₁)‖ := hbound (x - x₁) hdiff_orth
    _ = L * ‖y - y₀‖ := by rw [hT_diff]

/-- The set-valued inverse of any real matrix `A : Matrix (Fin m) (Fin n) ℝ` acting on Euclidean
space via `Matrix.toEuclideanLin` is globally $R$-Lipschitz continuous. -/
theorem isGloballyRLipschitz_opInv_toEuclideanLin
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsGloballyRLipschitz (opInv (ofFun (Matrix.toEuclideanLin A))) :=
  isGloballyRLipschitz_opInv_ofFun_linearMap (Matrix.toEuclideanLin A)

/-- For any real matrix `B` and set-valued monotone operator `F`, the inverse of `B + F ∘ B` is
globally $R$-Lipschitz continuous. -/
theorem isGloballyRLipschitz_opInv_add_comp_matrix
    {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    {F : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    (hF : IsSetMonotone F) :
    IsGloballyRLipschitz
      (opInv (MonotoneOperator.opAdd (ofFun (Matrix.toEuclideanLin B))
        (fun x ↦ F (Matrix.toEuclideanLin B x)))) := by
  let T := Matrix.toEuclideanLin B
  intro y₀ hy₀
  rcases hy₀ with ⟨x₀, hx₀⟩
  rw [mem_opInv_iff, mem_opAdd_iff] at hx₀
  rcases hx₀ with ⟨u₀, hu₀, v₀, hv₀, rfl⟩
  rw [mem_ofFun_iff] at hu₀
  subst hu₀
  have hT_dom : T x₀ ∈ effectiveDomain (opInv (ofFun T)) :=
    ⟨x₀, mem_opInv_iff.mpr (mem_ofFun_iff.mpr rfl)⟩
  obtain ⟨_, L, hL, hT_lip⟩ := isGloballyRLipschitz_opInv_toEuclideanLin B (T x₀) hT_dom
  refine ⟨⟨x₀, mem_opInv_iff.mpr
    (mem_opAdd_iff.mpr ⟨T x₀, mem_ofFun_iff.mpr rfl, v₀, hv₀, rfl⟩)⟩, L, hL, fun y x hx ↦ ?_⟩
  rw [mem_opInv_iff, mem_opAdd_iff] at hx
  rcases hx with ⟨u, hu, v, hv, rfl⟩
  rw [mem_ofFun_iff] at hu
  subst hu
  obtain ⟨x₁, hx₁_T, hle_x⟩ := hT_lip (T x) x (mem_opInv_iff.mpr (mem_ofFun_iff.mpr rfl))
  rw [mem_opInv_iff, mem_ofFun_iff] at hx₁_T
  change T x₀ = T x₁ at hx₁_T
  change v₀ ∈ F (T x₀) at hv₀
  have hv₀' : v₀ ∈ F (T x₁) := by rw [← hx₁_T]; exact hv₀
  have hx₁_mem :
      x₁ ∈ opInv (MonotoneOperator.opAdd (ofFun T) (fun z ↦ F (T z))) (T x₀ + v₀) := by
    rw [mem_opInv_iff, mem_opAdd_iff]
    exact ⟨T x₁, mem_ofFun_iff.mpr rfl, v₀, hv₀', by rw [hx₁_T]⟩
  have hmono : 0 ≤ ⟪T x - T x₁, v - v₀⟫_ℝ := hF hv hv₀'
  have hsq : ‖T x - T x₁‖ ^ 2 ≤ ‖(T x + v) - (T x₀ + v₀)‖ ^ 2 := by
    have hsplit : (T x + v) - (T x₀ + v₀) = (T x - T x₁) + (v - v₀) := by
      rw [hx₁_T]
      abel
    rw [hsplit, norm_add_sq_real]
    have hv_sq : 0 ≤ ‖v - v₀‖ ^ 2 := sq_nonneg _
    linarith
  have hnorm_le : ‖T x - T x₁‖ ≤ ‖(T x + v) - (T x₀ + v₀)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine ⟨x₁, hx₁_mem, ?_⟩
  calc ‖x - x₁‖ ≤ L * ‖T x - T x₀‖ := hle_x
    _ = L * ‖T x - T x₁‖ := by rw [hx₁_T]
    _ ≤ L * ‖(T x + v) - (T x₀ + v₀)‖ :=
      mul_le_mul_of_nonneg_left hnorm_le hL.le

/-- If `B` is `κ`-coercive (`κ > 0`) and `(B, C)` is pair monotone in a normed space, then the
inverse of `B + C` is globally $R$-Lipschitz continuous. -/
theorem isGloballyRLipschitz_opInv_opAdd_of_isSetCoercive
    {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {B C : X → Set Y} {κ : ℝ}
    (hB : IsSetCoercive κ B) (hBC : IsBanachSetPairMonotone B C) :
    IsGloballyRLipschitz (opInv (opAdd B C)) := by
  rcases hB with ⟨hκ, hcoerc⟩
  intro y₀ hy₀
  rcases hy₀ with ⟨x₀, hx₀⟩
  rw [mem_opInv_iff, mem_opAdd_iff] at hx₀
  rcases hx₀ with ⟨xb₀, hxb₀, xc₀, hxc₀, rfl⟩
  refine ⟨⟨x₀, mem_opInv_iff.mpr (mem_opAdd_iff.mpr ⟨xb₀, hxb₀, xc₀, hxc₀, rfl⟩)⟩,
    κ⁻¹, inv_pos.mpr hκ, fun y x hx ↦ ?_⟩
  rw [mem_opInv_iff, mem_opAdd_iff] at hx
  rcases hx with ⟨xb, hxb, xc, hxc, rfl⟩
  have hpair := hBC hxb hxb₀ hxc hxc₀
  have hsq : ‖xb - xb₀‖ ^ 2 ≤ ‖(xb + xc) - (xb₀ + xc₀)‖ ^ 2 := by
    have hsplit : (xb + xc) - (xb₀ + xc₀) = (xb - xb₀) + (xc - xc₀) := by abel
    rw [hsplit]
    have hxc_sq : 0 ≤ ‖xc - xc₀‖ ^ 2 := sq_nonneg _
    linarith
  have hnorm_le : ‖xb - xb₀‖ ≤ ‖(xb + xc) - (xb₀ + xc₀)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hcoerc_le : κ * ‖x - x₀‖ ≤ ‖(xb + xc) - (xb₀ + xc₀)‖ :=
    (hcoerc hxb hxb₀).trans hnorm_le
  refine ⟨x₀, mem_opInv_iff.mpr (mem_opAdd_iff.mpr ⟨xb₀, hxb₀, xc₀, hxc₀, rfl⟩), ?_⟩
  exact (le_inv_mul_iff₀ hκ).mpr (by simpa [mul_comm] using hcoerc_le)

end GlobalRLipschitzInverses

end Papers.arxiv_2408_09139
