module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Valette, Guillaume Valette, "A remark
   on $\mathscr{C}^\infty$ definable equivalence", arXiv:2403.03164,
   https://arxiv.org/abs/2403.03164, DOI: https://doi.org/10.4064/ap230321-10-8. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import Papers.arxiv_2403_03164.DefinableDeformation
public import Papers.arxiv_2403_03164.Defs
public import Papers.arxiv_2403_03164.RetractionDiffeomorphism

import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.TangentDistance
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Non-Degenerate Positive and Negative Witnesses

Verifies joint hypothesis satisfiability and sharpness of Theorem 2.1 and Corollary 2.3 of
Anna Valette and Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable equivalence*
(`arXiv:2403.03164`), on genuinely curved, nonconvex, unbounded submanifolds in
`Real.semialgebraicOMinimalStructure` and non-trivial deformations.

## Main declarations

- `Papers.arxiv_2403_03164.retraction_diffeomorph_parabola_witness`: joint satisfaction of
  Theorem 2.1 hypotheses on the nonconvex unbounded parabola in
  `Real.semialgebraicOMinimalStructure`.
- `Papers.arxiv_2403_03164.exists_delta_definably_trivial_parabola_witness`: joint satisfaction
  of Corollary 2.3 hypotheses on the parabola with a nonconstant positive definable tolerance.
- `Papers.arxiv_2403_03164.isDefinablyEpsCpTrivial_parabola_shift_witness`: non-trivial
  non-constant `C^∞` definable deformation of the parabola realizing `(1/2, C^∞)` definable
  triviality.
- `Papers.arxiv_2403_03164.not_isEpsCpTrivial_coordLine_shift_half`: negative witness showing
  that a `(2, C^∞)` definably trivial deformation fails `(1/2, C^∞)` triviality.
- `Papers.arxiv_2403_03164.not_isSubmanifoldDiffeomorphOn_orthAxis_retraction`: negative witness
  showing that Theorem 2.1's `C^1`-closeness condition cannot be omitted even when `N ⊆ U` is
  definably `C^∞` diffeomorphic to `M`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.03164`):

- Section 2, Theorem `\ref{iso}` (lines 179–182) and Corollary 2.3 (lines 232–235):
  `retraction_diffeomorph_parabola_witness`, `exists_delta_definably_trivial_parabola_witness`,
  `isDefinablyEpsCpTrivial_parabola_shift_witness`,
  `not_isEpsCpTrivial_coordLine_shift_half`,
  `not_isSubmanifoldDiffeomorphOn_orthAxis_retraction`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2403_03164

/-! ### Semialgebraic Parabola Helpers -/

private lemma isClosed_parabola_shift (c : ℝ) :
    IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2 + c} := by
  have heq : {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2 + c} =
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 - ((p 0) ^ 2 + c)) ⁻¹' {0} := by
    ext p
    simp [sub_eq_zero]
  rw [heq]
  exact isClosed_singleton.preimage (by fun_prop)

private lemma isDefinableEuclidean_parabola_shift (c : ℝ) :
    Real.semialgebraicOMinimalStructure.IsDefinableEuclidean
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2 + c} := by
  let D := Real.semialgebraicOMinimalStructure
  have univ2 := Real.OMinimalStructure.IsDefinableEuclidean.univ D 2
  have hrhs : D.IsDefinableEuclideanFun Set.univ
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0) ^ 2 + c) :=
    (((Real.OMinimalStructure.IsDefinableEuclideanFun.coord univ2 0).mul
      (Real.OMinimalStructure.IsDefinableEuclideanFun.coord univ2 0)).congr
        fun _ _ ↦ (sq _).symm).add
      (Real.OMinimalStructure.IsDefinableEuclideanFun.const univ2 c)
  exact (Real.OMinimalStructure.IsDefinableEuclidean.eq_fun
    (Real.OMinimalStructure.IsDefinableEuclideanFun.coord univ2 1) hrhs).of_eq
    (Set.ext fun _ ↦ by simp)

private lemma isEmbeddedSubmanifold_parabola_shift (c : ℝ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2 + c} := by
  let E : EuclideanSpace ℝ (Fin 2) ≃ₜ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    { toFun := fun p ↦ (fun _ ↦ p 0, fun _ ↦ p 1 - ((p 0) ^ 2 + c))
      invFun := fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q.1 0, q.2 0 + (q.1 0) ^ 2 + c]
      left_inv := fun p ↦ by
        ext i
        fin_cases i <;> simp
        ring
      right_inv := fun q ↦ by
        ext i
        · fin_cases i; simp
        · fin_cases i; simp
      continuous_toFun := by fun_prop
      continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (by fun_prop) }
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin 1 → ℝ) (G := Fin 1 → ℝ)
    (by simp) (by simp) fun y _ ↦ ?_
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let q0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hE_cd : ContDiff ℝ ∞ E :=
    ContDiff.prodMk (contDiff_pi.2 fun _ ↦ p0.contDiff)
      (contDiff_pi.2 fun _ ↦ p1.contDiff.sub ((p0.contDiff.pow 2).add contDiff_const))
  have hEs_cd : ContDiff ℝ ∞ E.symm := by
    have hcoord : ContDiff ℝ ∞
        (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ![q.1 0, q.2 0 + (q.1 0) ^ 2 + c]) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact q0.contDiff.comp contDiff_fst
      · exact ((q0.contDiff.comp contDiff_snd).add ((q0.contDiff.comp contDiff_fst).pow 2)).add
          contDiff_const
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hcoord
  refine ⟨E.toOpenPartialHomeomorph, Set.mem_univ y, ?_,
    hE_cd.contMDiff.contMDiffOn, hEs_cd.contMDiff.contMDiffOn⟩
  refine TauCeti.isSliceChart_iff.2 fun z _ ↦ ?_
  change z 1 = (z 0) ^ 2 + c ↔ (E z).1 ∈ Set.univ ∧ (E z).2 = 0
  constructor
  · intro hz
    refine ⟨Set.mem_univ _, ?_⟩
    ext _
    exact sub_eq_zero.2 hz
  · rintro ⟨-, h2⟩
    exact sub_eq_zero.1 (congrFun h2 0)

private lemma parabola_not_convex_not_compact :
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = (p 0) ^ 2}
    ¬ Convex ℝ M ∧ ¬ IsCompact M := by
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = (p 0) ^ 2}
  constructor
  · intro hconv
    let p₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 4]
    have hp₀ : p₀ ∈ M := by simp [M, p₀]
    have hp₂ : p₂ ∈ M := by change (4 : ℝ) = (2 : ℝ) ^ 2; norm_num
    have hmid : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₂ ∈ M :=
      hconv hp₀ hp₂ (by norm_num) (by norm_num) (by norm_num)
    change ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₂) 1 =
      (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₂) 0) ^ 2 at hmid
    simp [p₀, p₂] at hmid
    norm_num at hmid
  · intro hcomp
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    let t : ℝ := max R 0 + 1
    let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, t ^ 2]
    have hpM : p ∈ M := by simp [M, p]
    have hle : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hpM
    have hcoord0 : |p 0| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le p (0 : Fin 2)
    have hpt : p 0 = t := by simp [p]
    have ht0 : 0 ≤ t := by positivity
    rw [hpt, abs_of_nonneg ht0] at hcoord0
    linarith [le_max_left R 0]

/-! ### Positive Witnesses for Theorem 2.1 and Corollary 2.3 -/

/-- Joint positive witness for Theorem 2.1 (`retraction_diffeomorph_of_c1_close`): the nonconvex
unbounded parabola `M = {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2}` in
`Real.semialgebraicOMinimalStructure` satisfies all hypotheses jointly and admits a retraction
closeness threshold `ε ∈ 𝒟⁺(ℝ^2)` (instantiated with `N = M` and `h = id`). -/
theorem retraction_diffeomorph_parabola_witness :
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = (p 0) ^ 2}
    (∃ U : Set (EuclideanSpace ℝ (Fin 2)),
      Real.semialgebraicOMinimalStructure.IsDefinableTubularNhds
        ∞ M U (Metric.nearestPointProj M) ∧
      ∃ ε : EuclideanSpace ℝ (Fin 2) → ℝ,
        Real.semialgebraicOMinimalStructure.IsPosDefinableContOn Set.univ ε ∧
        ∀ {dN : ℕ} {N : Set (EuclideanSpace ℝ (Fin 2))},
          Real.semialgebraicOMinimalStructure.IsDefinableEuclidean N →
          Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 dN N →
          ∀ {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
            Manifold.IsSubmanifoldDiffeomorphOn 1 N M h →
            (∀ x ∈ N, Manifold.submanifoldC1Norm N (fun y ↦ h y - y) x < ε x) →
              N ⊆ U ∧ Manifold.IsSubmanifoldDiffeomorphOn 1 N M (Metric.nearestPointProj M) ∧
                Real.semialgebraicOMinimalStructure.IsDefinableEuclideanMap
                  N (Metric.nearestPointProj M) ∧
                Real.semialgebraicOMinimalStructure.IsDefinableEuclideanMap
                  M (Function.invFunOn (Metric.nearestPointProj M) N)) ∧
      ¬ Convex ℝ M ∧ ¬ IsCompact M := by
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = (p 0) ^ 2}
  have hM_closed : IsClosed M := by simpa [M] using isClosed_parabola_shift 0
  have hM_def : Real.semialgebraicOMinimalStructure.IsDefinableEuclidean M := by
    simpa [M] using isDefinableEuclidean_parabola_shift 0
  have hM_inf : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 M := by
    simpa [M] using isEmbeddedSubmanifold_parabola_shift 0
  have hM_c2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 1 M :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hM_inf
  obtain ⟨U, hU⟩ := exists_definableTubularNhds_sub_one (k := (⊤ : ℕ∞)) (by simp) hM_def hM_inf
  have hU_inf : Real.semialgebraicOMinimalStructure.IsDefinableTubularNhds
      ∞ M U (Metric.nearestPointProj M) := by
    simpa using hU
  obtain ⟨ε, hε, hthm⟩ := retraction_diffeomorph_of_c1_close (q := (∞ : ℕ∞ω)) (by simp)
    hM_closed hM_def hM_c2 hU_inf
  exact ⟨⟨U, hU_inf, ε, hε, fun {dN} {N} hN_def hN {h} hh hbound ↦ hthm hN_def hN hh hbound⟩,
    parabola_not_convex_not_compact⟩

/-- Joint positive witness for Corollary 2.3
(`exists_delta_definably_trivial_of_deformation_infty`): on the nonconvex unbounded parabola
`M = {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2}` in `Real.semialgebraicOMinimalStructure`
with nonconstant tolerance `ε x = 1 / (1 + ‖x‖ ^ 2)`, there exists `δ ∈ 𝒟⁺(M)` enforcing
`(ε, C^∞)` definable triviality. -/
theorem exists_delta_definably_trivial_parabola_witness :
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = (p 0) ^ 2}
    let ε : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / (1 + ‖x‖ ^ 2)
    (∃ δ : EuclideanSpace ℝ (Fin 2) → ℝ,
      Real.semialgebraicOMinimalStructure.IsPosDefinableContOn M δ ∧
      ∀ {Z : ℝ → Set (EuclideanSpace ℝ (Fin 2))},
        IsDefinableDeformation Real.semialgebraicOMinimalStructure ∞ M Z →
        IsEpsCpTrivial ∞ M Z δ →
        IsDefinablyEpsCpTrivial Real.semialgebraicOMinimalStructure ∞ M Z ε) ∧
      ¬ Convex ℝ M ∧ ¬ IsCompact M := by
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = (p 0) ^ 2}
  let ε : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / (1 + ‖x‖ ^ 2)
  have hM_closed : IsClosed M := by simpa [M] using isClosed_parabola_shift 0
  have hM_def : Real.semialgebraicOMinimalStructure.IsDefinableEuclidean M := by
    simpa [M] using isDefinableEuclidean_parabola_shift 0
  have hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 M := by
    simpa [M] using isEmbeddedSubmanifold_parabola_shift 0
  have hε_def : Real.semialgebraicOMinimalStructure.IsPosDefinableContOn M ε :=
    (Real.OMinimalStructure.isPosDefinableContOn_inv_one_add_norm_sq
      Real.semialgebraicOMinimalStructure 2).mono hM_def (Set.subset_univ M)
  exact ⟨exists_delta_definably_trivial_of_deformation_infty hM_closed hM_def hM_sub hε_def,
    parabola_not_convex_not_compact⟩

/-- Non-trivial deformation witness: the vertical shift family
`Z t = {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2 + t / 4}` is a non-constant
`Real.semialgebraicOMinimalStructure`-definable `C^∞` deformation of the parabola `M` that is
definably `(1/2, C^∞)` trivial. -/
theorem isDefinablyEpsCpTrivial_parabola_shift_witness :
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = (p 0) ^ 2}
    let Z : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦ {p | p 1 = (p 0) ^ 2 + t / 4}
    IsDefinableDeformation Real.semialgebraicOMinimalStructure ∞ M Z ∧
      IsDefinablyEpsCpTrivial Real.semialgebraicOMinimalStructure ∞ M Z (fun _ ↦ 1 / 2) ∧
      Z 1 ≠ M := by
  let D := Real.semialgebraicOMinimalStructure
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = (p 0) ^ 2}
  let Z : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦ {p | p 1 = (p 0) ^ 2 + t / 4}
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t x ↦ x + (t / 4) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hZ_tot : D.IsDefinable {p : Fin (1 + 2) → ℝ |
      Real.OMinimalStructure.splitLeft p 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      WithLp.toLp 2 (Real.OMinimalStructure.splitRight p) ∈
        Z (Real.OMinimalStructure.splitLeft p 0)} := by
    have univ3 := Real.OMinimalStructure.IsDefinableEuclidean.univ D (1 + 2)
    have ht0 : D.IsDefinableEuclideanFun Set.univ (fun w : EuclideanSpace ℝ (Fin (1 + 2)) ↦ w 0) :=
      Real.OMinimalStructure.IsDefinableEuclideanFun.coord univ3 0
    have hx0 : D.IsDefinableEuclideanFun Set.univ (fun w : EuclideanSpace ℝ (Fin (1 + 2)) ↦ w 1) :=
      Real.OMinimalStructure.IsDefinableEuclideanFun.coord univ3 1
    have hx1 : D.IsDefinableEuclideanFun Set.univ (fun w : EuclideanSpace ℝ (Fin (1 + 2)) ↦ w 2) :=
      Real.OMinimalStructure.IsDefinableEuclideanFun.coord univ3 2
    have h0le : D.IsDefinableEuclidean {w : EuclideanSpace ℝ (Fin (1 + 2)) | (0 : ℝ) ≤ w 0} :=
      (Real.OMinimalStructure.IsDefinableEuclidean.le_fun
        (Real.OMinimalStructure.IsDefinableEuclideanFun.const univ3 0) ht0).of_eq
        (Set.ext fun _ ↦ by simp)
    have hle1 : D.IsDefinableEuclidean {w : EuclideanSpace ℝ (Fin (1 + 2)) | w 0 ≤ (1 : ℝ)} :=
      (Real.OMinimalStructure.IsDefinableEuclidean.le_fun ht0
        (Real.OMinimalStructure.IsDefinableEuclideanFun.const univ3 1)).of_eq
        (Set.ext fun _ ↦ by simp)
    have hrhs : D.IsDefinableEuclideanFun Set.univ
        (fun w : EuclideanSpace ℝ (Fin (1 + 2)) ↦ (w 1) ^ 2 + w 0 / 4) :=
      ((hx0.mul hx0).congr fun _ _ ↦ (sq _).symm).add
        (ht0.div (Real.OMinimalStructure.IsDefinableEuclideanFun.const univ3 4)
          fun _ _ ↦ by norm_num)
    have heq : D.IsDefinableEuclidean
        {w : EuclideanSpace ℝ (Fin (1 + 2)) | w 2 = (w 1) ^ 2 + w 0 / 4} :=
      (Real.OMinimalStructure.IsDefinableEuclidean.eq_fun hx1 hrhs).of_eq
        (Set.ext fun _ ↦ by simp)
    refine (Real.OMinimalStructure.isDefinableEuclidean_iff.mp
      ((h0le.inter hle1).inter heq)).of_eq (Set.ext fun p ↦ ?_)
    have hsplit0 : Real.OMinimalStructure.splitLeft p 0 = p 0 := rfl
    have hsplit1 : (Real.OMinimalStructure.splitRight p) 0 = p 1 := rfl
    have hsplit2 : (Real.OMinimalStructure.splitRight p) 1 = p 2 := rfl
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Z, hsplit0, hsplit1, hsplit2]
  have hZ_fam : D.IsDefinableRealFamily (Set.Icc (0 : ℝ) 1) Z :=
    Real.OMinimalStructure.isDefinableRealFamily_iff_isDefinable.mpr hZ_tot
  have hZ_def : IsDefinableDeformation D ∞ M Z :=
    isDefinableDeformation_iff.mpr
      ⟨hZ_fam, by ext p; simp [Z, M], fun t _ ↦ ⟨1, isEmbeddedSubmanifold_parabola_shift (t / 4)⟩⟩
  have hφ_def : D.IsDefinableRealMapFamily (Set.Icc (0 : ℝ) 1) (fun _ ↦ M) φ := by
    have hIcc : D.IsDefinable {v : Fin 1 → ℝ | v 0 ∈ Set.Icc (0 : ℝ) 1} :=
      (Real.OMinimalStructure.IsDefinable.const_le_coord D 0 (0 : Fin 1)).inter
        (Real.OMinimalStructure.IsDefinable.coord_le_const D (0 : Fin 1) 1)
    have hM_def : D.IsDefinableEuclidean M := by
      simpa [D, M] using isDefinableEuclidean_parabola_shift 0
    have hdom_def := Real.OMinimalStructure.IsDefinableRealFamily.const hIcc hM_def
    let Dom : Set (EuclideanSpace ℝ (Fin (1 + 2))) :=
      {w | Real.OMinimalStructure.splitLeft w.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧
        WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp) ∈ M}
    have hDom_eucl : D.IsDefinableEuclidean Dom :=
      Real.OMinimalStructure.isDefinableEuclidean_iff.mpr hdom_def.totalSpace
    have hmap : D.IsDefinableEuclideanMap Dom
        (fun w ↦ φ (Real.OMinimalStructure.splitLeft w.ofLp 0)
          (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp))) := by
      refine Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord hDom_eucl fun i ↦ ?_
      fin_cases i
      · exact (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hDom_eucl 1).congr
          fun w _ ↦ by
          change w 1 = (φ (Real.OMinimalStructure.splitLeft w.ofLp 0)
            (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp))) 0
          simp [φ]
          rfl
      · refine ((Real.OMinimalStructure.IsDefinableEuclideanFun.coord hDom_eucl 2).add
          ((Real.OMinimalStructure.IsDefinableEuclideanFun.coord hDom_eucl 0).div
            (Real.OMinimalStructure.IsDefinableEuclideanFun.const hDom_eucl 4)
            fun _ _ ↦ by norm_num)).congr fun w _ ↦ ?_
        change w 2 + w 0 / 4 =
          (φ (Real.OMinimalStructure.splitLeft w.ofLp 0)
            (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp))) 1
        simp [φ]
        rfl
    exact Real.OMinimalStructure.isDefinableRealMapFamily_iff_isDefinableEuclideanMap.mpr hmap
  have hφ_triv : IsTrivializingFamily ∞ M Z (fun _ ↦ 1 / 2) φ := by
    refine isTrivializingFamily_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hcont : ContDiff ℝ ∞
          (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            q.2 + (q.1 / 4) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
        contDiff_snd.add ((contDiff_fst.div_const 4).smul contDiff_const)
      exact hcont.contDiffOn
    · intro t _
      let φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun y ↦ y - (t / 4) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hmaps : Set.MapsTo (φ t) M (Z t) := fun x (hx : x 1 = (x 0) ^ 2) ↦ by
        change (x + (t / 4) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 =
          ((x + (t / 4) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) ^ 2 + t / 4
        simp [hx]
      have hmapsInv : Set.MapsTo φInv (Z t) M := fun y (hy : y 1 = (y 0) ^ 2 + t / 4) ↦ by
        change (y - (t / 4) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 =
          ((y - (t / 4) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) ^ 2
        simp [hy]
      have hinv : Set.InvOn φInv (φ t) M (Z t) :=
        ⟨fun x _ ↦ add_sub_cancel_right x _, fun y _ ↦ sub_add_cancel y _⟩
      have hbij : Set.BijOn (φ t) M (Z t) :=
        ⟨hmaps, fun _ _ _ _ h ↦ add_right_cancel h,
          fun y hy ↦ ⟨φInv y, hmapsInv hy, hinv.2 hy⟩⟩
      exact Manifold.isSubmanifoldDiffeomorphOn_iff.mpr
        ⟨hbij, (contDiff_id.add contDiff_const).contDiffOn, φInv, hmapsInv, hinv,
          (contDiff_id.sub contDiff_const).contDiffOn⟩
    · intro x _
      simp [φ]
    · intro t ht x _
      have hsub : x - φ t x = -((t / 4) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
        dsimp only [φ]
        abel
      have hsing : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1]),
        hsing, mul_one]
      linarith [ht.2]
    · intro t _ x _ u _
      let c : EuclideanSpace ℝ (Fin 2) := (t / 4) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hfderiv : fderiv ℝ (φ t) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
        ((hasFDerivAt_id x).add_const c).fderiv
      have hdiff : DifferentiableAt ℝ (φ t) x := differentiableAt_id.add_const c
      rw [Manifold.submanifoldFDeriv_eq_of_differentiableAt M hdiff]
      change ‖(u : EuclideanSpace ℝ (Fin 2)) - fderiv ℝ (φ t) x (u : EuclideanSpace ℝ (Fin 2))‖ <
        1 / 2
      rw [hfderiv, ContinuousLinearMap.id_apply, sub_self, norm_zero]
      norm_num
  have hneq : Z 1 ≠ M := by
    intro heq
    let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 4]
    have hpZ : p ∈ Z 1 := by simp [Z, p]
    rw [heq] at hpZ
    have h0 : p 1 = (p 0) ^ 2 := hpZ
    simp [p] at h0
  exact ⟨hZ_def, isDefinablyEpsCpTrivial_iff.mpr ⟨φ, hφ_def, hφ_triv⟩, hneq⟩

/-! ### Negative Witnesses -/

/-- Negative witness for Corollary 2.3: the vertical shift family
`Z t = {p : EuclideanSpace ℝ (Fin 2) | p 1 = t}` of `M = {p | p 1 = 0}` is a `(2, C^∞)` definably
trivial `D`-definable deformation for every `D`, yet fails `(1/2, C^∞)` triviality. -/
theorem not_isEpsCpTrivial_coordLine_shift_half :
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
    let Z : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦ {p | p 1 = t}
    (∀ D : Real.OMinimalStructure,
      IsDefinableDeformation D ∞ M Z ∧ IsDefinablyEpsCpTrivial D ∞ M Z (fun _ ↦ 2)) ∧
      ¬ IsEpsCpTrivial ∞ M Z (fun _ ↦ 1 / 2) := by
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  let Z : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦ {p | p 1 = t}
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t x ↦ x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hZ_sub : ∀ t : ℝ, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 (Z t) :=
    fun t ↦ by
      let E : EuclideanSpace ℝ (Fin 2) ≃ₜ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
        { toFun := fun p ↦ (fun _ ↦ p 0, fun _ ↦ p 1 - t)
          invFun := fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q.1 0, q.2 0 + t]
          left_inv := fun p ↦ by ext i; fin_cases i <;> simp
          right_inv := fun q ↦ by
            ext i
            · fin_cases i; simp
            · fin_cases i; simp
          continuous_toFun := by fun_prop
          continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (by fun_prop) }
      refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin 1 → ℝ) (G := Fin 1 → ℝ)
        (by simp) (by simp) fun y _ ↦ ?_
      let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
      let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
      let q0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
      have hE_cd : ContDiff ℝ ∞ E :=
        ContDiff.prodMk (contDiff_pi.2 fun _ ↦ p0.contDiff)
          (contDiff_pi.2 fun _ ↦ p1.contDiff.sub contDiff_const)
      have hEs_cd : ContDiff ℝ ∞ E.symm := by
        have hcoord : ContDiff ℝ ∞
            (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ![q.1 0, q.2 0 + t]) := by
          rw [contDiff_pi]
          intro i
          fin_cases i
          · exact q0.contDiff.comp contDiff_fst
          · exact (q0.contDiff.comp contDiff_snd).add contDiff_const
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hcoord
      refine ⟨E.toOpenPartialHomeomorph, Set.mem_univ y, ?_,
        hE_cd.contMDiff.contMDiffOn, hEs_cd.contMDiff.contMDiffOn⟩
      refine TauCeti.isSliceChart_iff.2 fun z _ ↦ ?_
      change z 1 = t ↔ (E z).1 ∈ Set.univ ∧ (E z).2 = 0
      constructor
      · intro hz
        refine ⟨Set.mem_univ _, ?_⟩
        ext _
        exact sub_eq_zero.2 hz
      · rintro ⟨-, h2⟩
        exact sub_eq_zero.1 (congrFun h2 0)
  have hφ_triv : IsTrivializingFamily ∞ M Z (fun _ ↦ 2) φ := by
    refine isTrivializingFamily_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (contDiff_snd.add (contDiff_fst.smul contDiff_const)).contDiffOn
    · intro t _
      let φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun y ↦ y - t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hmaps : Set.MapsTo (φ t) M (Z t) := fun x (hx : x 1 = 0) ↦ by
        change (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = t
        simp [hx]
      have hmapsInv : Set.MapsTo φInv (Z t) M := fun y (hy : y 1 = t) ↦ by
        change (y - t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0
        simp [hy]
      have hinv : Set.InvOn φInv (φ t) M (Z t) :=
        ⟨fun x _ ↦ add_sub_cancel_right x _, fun y _ ↦ sub_add_cancel y _⟩
      have hbij : Set.BijOn (φ t) M (Z t) :=
        ⟨hmaps, fun _ _ _ _ h ↦ add_right_cancel h,
          fun y hy ↦ ⟨φInv y, hmapsInv hy, hinv.2 hy⟩⟩
      exact Manifold.isSubmanifoldDiffeomorphOn_iff.mpr
        ⟨hbij, (contDiff_id.add contDiff_const).contDiffOn, φInv, hmapsInv, hinv,
          (contDiff_id.sub contDiff_const).contDiffOn⟩
    · intro x _
      simp [φ]
    · intro t ht x _
      have hsub : x - φ t x = -(t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
        dsimp only [φ]
        abel
      have hsing : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hsing, mul_one]
      linarith [ht.2]
    · intro t _ x _ u _
      let c : EuclideanSpace ℝ (Fin 2) := t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hfderiv : fderiv ℝ (φ t) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
        ((hasFDerivAt_id x).add_const c).fderiv
      have hdiff : DifferentiableAt ℝ (φ t) x := differentiableAt_id.add_const c
      rw [Manifold.submanifoldFDeriv_eq_of_differentiableAt M hdiff]
      change ‖(u : EuclideanSpace ℝ (Fin 2)) - fderiv ℝ (φ t) x (u : EuclideanSpace ℝ (Fin 2))‖ <
        2
      rw [hfderiv, ContinuousLinearMap.id_apply, sub_self, norm_zero]
      norm_num
  refine ⟨fun D ↦ ?_, ?_⟩
  · have hZ_tot : D.IsDefinable {p : Fin (1 + 2) → ℝ |
        Real.OMinimalStructure.splitLeft p 0 ∈ Set.Icc (0 : ℝ) 1 ∧
        WithLp.toLp 2 (Real.OMinimalStructure.splitRight p) ∈
          Z (Real.OMinimalStructure.splitLeft p 0)} := by
      have univ3 := Real.OMinimalStructure.IsDefinableEuclidean.univ D (1 + 2)
      have ht0 : D.IsDefinableEuclideanFun Set.univ
          (fun w : EuclideanSpace ℝ (Fin (1 + 2)) ↦ w 0) :=
        Real.OMinimalStructure.IsDefinableEuclideanFun.coord univ3 0
      have hx1 : D.IsDefinableEuclideanFun Set.univ
          (fun w : EuclideanSpace ℝ (Fin (1 + 2)) ↦ w 2) :=
        Real.OMinimalStructure.IsDefinableEuclideanFun.coord univ3 2
      have h0le : D.IsDefinableEuclidean {w : EuclideanSpace ℝ (Fin (1 + 2)) | (0 : ℝ) ≤ w 0} :=
        (Real.OMinimalStructure.IsDefinableEuclidean.le_fun
          (Real.OMinimalStructure.IsDefinableEuclideanFun.const univ3 0) ht0).of_eq
          (Set.ext fun _ ↦ by simp)
      have hle1 : D.IsDefinableEuclidean {w : EuclideanSpace ℝ (Fin (1 + 2)) | w 0 ≤ (1 : ℝ)} :=
        (Real.OMinimalStructure.IsDefinableEuclidean.le_fun ht0
          (Real.OMinimalStructure.IsDefinableEuclideanFun.const univ3 1)).of_eq
          (Set.ext fun _ ↦ by simp)
      have heq : D.IsDefinableEuclidean {w : EuclideanSpace ℝ (Fin (1 + 2)) | w 2 = w 0} :=
        (Real.OMinimalStructure.IsDefinableEuclidean.eq_fun hx1 ht0).of_eq
          (Set.ext fun _ ↦ by simp)
      refine (Real.OMinimalStructure.isDefinableEuclidean_iff.mp
        ((h0le.inter hle1).inter heq)).of_eq (Set.ext fun p ↦ ?_)
      have hsplit0 : Real.OMinimalStructure.splitLeft p 0 = p 0 := rfl
      have hsplit2 : (Real.OMinimalStructure.splitRight p) 1 = p 2 := rfl
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Z, hsplit0, hsplit2]
    have hZ_fam : D.IsDefinableRealFamily (Set.Icc (0 : ℝ) 1) Z :=
      Real.OMinimalStructure.isDefinableRealFamily_iff_isDefinable.mpr hZ_tot
    have hZ_def : IsDefinableDeformation D ∞ M Z :=
      isDefinableDeformation_iff.mpr ⟨hZ_fam, by ext p; simp [Z, M], fun t _ ↦ ⟨1, hZ_sub t⟩⟩
    have hM_def : D.IsDefinableEuclidean M :=
      (Real.OMinimalStructure.IsDefinableEuclidean.eq_fun
        (Real.OMinimalStructure.IsDefinableEuclideanFun.coord
          (Real.OMinimalStructure.IsDefinableEuclidean.univ D 2) 1)
        (Real.OMinimalStructure.IsDefinableEuclideanFun.const
          (Real.OMinimalStructure.IsDefinableEuclidean.univ D 2) 0)).of_eq
        (Set.ext fun _ ↦ by simp [M])
    have hIcc : D.IsDefinable {v : Fin 1 → ℝ | v 0 ∈ Set.Icc (0 : ℝ) 1} :=
      (Real.OMinimalStructure.IsDefinable.const_le_coord D 0 (0 : Fin 1)).inter
        (Real.OMinimalStructure.IsDefinable.coord_le_const D (0 : Fin 1) 1)
    have hdom_def := Real.OMinimalStructure.IsDefinableRealFamily.const hIcc hM_def
    let Dom : Set (EuclideanSpace ℝ (Fin (1 + 2))) :=
      {w | Real.OMinimalStructure.splitLeft w.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧
        WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp) ∈ M}
    have hDom_eucl : D.IsDefinableEuclidean Dom :=
      Real.OMinimalStructure.isDefinableEuclidean_iff.mpr hdom_def.totalSpace
    have hmap : D.IsDefinableEuclideanMap Dom
        (fun w ↦ φ (Real.OMinimalStructure.splitLeft w.ofLp 0)
          (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp))) := by
      refine Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord hDom_eucl fun i ↦ ?_
      fin_cases i
      · exact (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hDom_eucl 1).congr
          fun w _ ↦ by
          change w 1 = (φ (Real.OMinimalStructure.splitLeft w.ofLp 0)
            (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp))) 0
          simp [φ]
          rfl
      · exact ((Real.OMinimalStructure.IsDefinableEuclideanFun.coord hDom_eucl 2).add
          (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hDom_eucl 0)).congr
          fun w _ ↦ by
          change w 2 + w 0 = (φ (Real.OMinimalStructure.splitLeft w.ofLp 0)
            (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w.ofLp))) 1
          simp [φ]
          rfl
    have hφ_def : D.IsDefinableRealMapFamily (Set.Icc (0 : ℝ) 1) (fun _ ↦ M) φ :=
      Real.OMinimalStructure.isDefinableRealMapFamily_iff_isDefinableEuclideanMap.mpr hmap
    exact ⟨hZ_def, isDefinablyEpsCpTrivial_iff.mpr ⟨φ, hφ_def, hφ_triv⟩⟩
  · intro h_eps
    obtain ⟨ψ, hψ⟩ := isEpsCpTrivial_iff.mp h_eps
    have ht1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
    have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ M := by simp [M]
    have hmem : ψ 1 0 ∈ Z 1 := (hψ.diffeomorphOn ht1).mapsTo hx0
    have hy1 : (ψ 1 0) 1 = 1 := hmem
    have hlt := hψ.norm_sub_lt ht1 hx0
    have hle : |(0 - ψ 1 0) 1| ≤ ‖(0 : EuclideanSpace ℝ (Fin 2)) - ψ 1 0‖ := by
      simpa using PiLp.norm_apply_le ((0 : EuclideanSpace ℝ (Fin 2)) - ψ 1 0) (1 : Fin 2)
    have habs : |(0 - ψ 1 0) 1| = 1 := by simp [hy1]
    linarith

/-- Negative witness for Theorem 2.1: the orthogonal axis `N = {p : EuclideanSpace ℝ (Fin 2) |
p 0 = 0}` lies inside the tubular neighborhood `Set.univ` of `M = {p | p 1 = 0}` and is
definably `C^∞` diffeomorphic to `M`, yet the tubular retraction `r p = EuclideanSpace.single 0
(p 0)` collapses `N` to `{0}` and fails to be a submanifold diffeomorphism `N → M`, showing the
`C^1`-closeness condition `|h - id_{|_N}|_1 < ε` cannot be omitted. -/
theorem not_isSubmanifoldDiffeomorphOn_orthAxis_retraction (D : Real.OMinimalStructure) :
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
    let N : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = 0}
    let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ EuclideanSpace.single (0 : Fin 2) (p 0)
    D.IsDefinableTubularNhds ∞ M Set.univ r ∧
      (∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Manifold.IsSubmanifoldDiffeomorphOn ∞ N M h ∧ D.IsDefinableEuclideanMap N h) ∧
      N ⊆ Set.univ ∧
      ¬ Manifold.IsSubmanifoldDiffeomorphOn 1 N M r := by
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  let N : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = 0}
  let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ EuclideanSpace.single (0 : Fin 2) (p 0)
  have hU := Real.OMinimalStructure.isDefinableTubularNhds_coordLine D ∞
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 1, -p 0]
  let hInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-q 1, q 0]
  have hmaps : Set.MapsTo h N M := fun p (hp : p 0 = 0) ↦ by simp [M, h, hp]
  have hmapsInv : Set.MapsTo hInv M N := fun q (hq : q 1 = 0) ↦ by simp [N, hInv, hq]
  have hinv : Set.InvOn hInv h N M := by
    refine ⟨fun p _ ↦ ?_, fun q _ ↦ ?_⟩
    · ext i; fin_cases i <;> simp [h, hInv]
    · ext i; fin_cases i <;> simp [h, hInv]
  have hbij : Set.BijOn h N M :=
    ⟨hmaps, fun p₁ _ p₂ _ heq ↦ by
      ext i
      have hi := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ (hInv q) i) heq
      fin_cases i <;> simpa [h, hInv] using hi,
      fun q hq ↦ ⟨hInv q, hmapsInv hq, hinv.2 hq⟩⟩
  let hL : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := h
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [h]; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [h]
      cont := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (by fun_prop) }
  let hInvL : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := hInv
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [hInv]; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [hInv]
      cont := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (by fun_prop) }
  have hh_diffeo : Manifold.IsSubmanifoldDiffeomorphOn ∞ N M h :=
    Manifold.isSubmanifoldDiffeomorphOn_iff.mpr
      ⟨hbij, hL.contDiff.contDiffOn, hInv, hmapsInv, hinv, hInvL.contDiff.contDiffOn⟩
  have hN_def : D.IsDefinableEuclidean N :=
    (Real.OMinimalStructure.IsDefinableEuclidean.eq_fun
      (Real.OMinimalStructure.IsDefinableEuclideanFun.coord
        (Real.OMinimalStructure.IsDefinableEuclidean.univ D 2) 0)
      (Real.OMinimalStructure.IsDefinableEuclideanFun.const
        (Real.OMinimalStructure.IsDefinableEuclidean.univ D 2) 0)).of_eq
      (Set.ext fun _ ↦ by simp [N])
  have hh_def : D.IsDefinableEuclideanMap N h := by
    refine Real.OMinimalStructure.IsDefinableEuclideanMap.of_coord hN_def fun i ↦ ?_
    fin_cases i
    · exact (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hN_def 1).congr
        fun p _ ↦ by simp [h]
    · exact (Real.OMinimalStructure.IsDefinableEuclideanFun.coord hN_def 0).neg.congr
        fun p _ ↦ by simp [h]
  refine ⟨hU, ⟨h, hh_diffeo, hh_def⟩, Set.subset_univ N, fun hr_diffeo ↦ ?_⟩
  let p₁ : EuclideanSpace ℝ (Fin 2) := 0
  let p₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hp₁ : p₁ ∈ N := by simp [N, p₁]
  have hp₂ : p₂ ∈ N := by simp [N, p₂]
  have hreq : r p₁ = r p₂ := by ext i; fin_cases i <;> simp [r, p₁, p₂]
  have hpeq := hr_diffeo.bijOn.injOn hp₁ hp₂ hreq
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpeq
  simp [p₁, p₂] at h1

end Papers.arxiv_2403_03164
