module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velibor Bojković, Jovana Nikolić, Mladen
   Zekić, "A note on rational surgeries on a Hopf link", arXiv:2410.13014 (v1),
   https://arxiv.org/abs/2410.13014, DOI: https://doi.org/10.21136/CMJ.2023.0144-22. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13014/README.md.
-/

public import Papers.arxiv_2410_13014.Defs
import PaperLib.Topology.SurfaceMappingClass.TorusBaer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rolfsen Rational Surgery Calculus on the Hopf Link

This module formalizes the topological surgery-equivalence moves on the Hopf link in $\mathbb{S}^3$
from Section 2 and Proposition 3.1 of `arXiv:2410.13014v1`:

## Main declarations

* `hopfShellTorusMap`, `hopfShellTwistFilling`, `hopfSurgerySpace_homeomorph_of_matrix`,
  `hopfSurgerySpace_homeomorph_rolfsenPos_rolfsenNeg`,
  `hopfSurgerySpace_homeomorph_rolfsenNeg_rolfsenPos`,
  `hopfSurgerySpace_homeomorph_rolfsenStep`,
  `hopfSurgerySpace_homeomorph_rolfsenComp_neg_pos`,
  `hopfSurgerySpace_homeomorph_rolfsenComp_pos_neg`: unconditional realization of Rolfsen moves
  of the second kind on `LowDimTopology.hopfSolidTorus` via `LowDimTopology.hopfShellHomeomorph`
  (Section 2, Lemma 2.1 `\label{Lemma:EquivalentSurgery}` and `\label{Figure:2RolfsenHopf}`).
* `hopfSwapExteriorHomeomorph`, `hopfSwapFilling`, `hopfSurgerySpace_homeomorph_swap`:
  component-exchange symmetry `(x₀, x₁) ↔ (x₁, x₀)` via `LowDimTopology.hopfSwapLinearIsometry`.
* `hopfSurgerySpace_homeomorph_lensSpaceManifold_infty_right`,
  `hopfSurgerySpace_homeomorph_lensSpaceManifold_infty_left`,
  `hopfSurgerySpace_homeomorph_lensSpaceManifold_one_right`,
  `hopfSurgerySpace_homeomorph_lensSpaceManifold_one_left`: Rolfsen move of the first kind
  ($\infty$-deletion) and reduction of $(p/q, 1)$ and $(1, r/s)$ surgeries to lens spaces
  (Section 2, lines 197 and 228).
* `hopfSurgerySpace_homeomorph_slamDunk`, `hopfSurgerySpace_homeomorph_slamDunk_rat`:
  the slam-dunk equivalence between $(m, p/q)$ Hopf surgery and $L(a, b)$ with $a/b = m - q/p$
  (Section 1, line 59 and `\label{Figure:HopfLink}`).
* `hopfSurgerySpace_homeomorph_prop3_1`, `hopfSurgerySpace_homeomorph_prop3_1_tail_add_one`,
  `hopfSurgerySpace_homeomorph_one_right_of_cfEvalSnocAddOne`: Proposition 3.1 Part 1 (repaired
  with $b_m + 1$ in $e/f$ and $l \ge 1$) and Part 2 reducing `(p/q, r/s)` to `(a/b, 1)`
  (Section 3, lines 328–371).

## Formalization Notes

In `arXiv:2410.13014v1`, Section 3, Proposition 3.1 (line 346), the printed formula for $e/f$
omits $+1$ on the final entry $b_m$ (and assumes $l \ge 1$ so $k_1 + b_0$ is formed). Here
Part 1 is proved with the repaired `snocAddOne` tail (`b_m + 1`) for $l \ge 1$; the unedited
counterexample is formalized in `Errata.lean`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_13014

open Metric Set Function Topology Matrix PaperLib.LowDimTopology TauCeti
open scoped OnePoint

/-! ### 1. Shell torus-twist homeomorphisms and Lemma 2.1 -/

private theorem finTwoCases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem cfStepGL_zero_torusHomeomorph :
    (cfStepGL 0).torusHomeomorph = Homeomorph.prodComm Circle Circle := by
  rw [← Matrix.GeneralLinearGroup.torusHomeomorph_swap]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.swap]

private theorem cfStepGL_zero_conj_transvection_one_zero (m : ℤ) :
    cfStepGL 0 * Matrix.GeneralLinearGroup.transvection 1 0 (by decide) m * cfStepGL 0 =
      Matrix.GeneralLinearGroup.transvection 0 1 (by decide) m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.val_transvection,
      Matrix.transvection]

private theorem cfStepGL_zero_conj_transvection_zero_one (m : ℤ) :
    cfStepGL 0 * Matrix.GeneralLinearGroup.transvection 0 1 (by decide) m * cfStepGL 0 =
      Matrix.GeneralLinearGroup.transvection 1 0 (by decide) m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.val_transvection,
      Matrix.transvection]

/-- Self-homeomorphism of `linkExterior hopfSolidTorus` induced by conjugating
`M.torusHomeomorph × id` across the concentric torus shell `LowDimTopology.hopfShellHomeomorph`. -/
noncomputable def hopfShellTorusMap (M : GL (Fin 2) ℤ) :
    linkExterior hopfSolidTorus ≃ₜ linkExterior hopfSolidTorus :=
  hopfShellHomeomorph.symm.trans
    ((M.torusHomeomorph.prodCongr (Homeomorph.refl _)).trans hopfShellHomeomorph)

/-- Definitional unfolding of `hopfShellTorusMap`. -/
theorem hopfShellTorusMap_def (M : GL (Fin 2) ℤ) :
    hopfShellTorusMap M =
      hopfShellHomeomorph.symm.trans
        ((M.torusHomeomorph.prodCongr (Homeomorph.refl _)).trans hopfShellHomeomorph) :=
  (rfl)

/-- On the `0`-th boundary torus of `hopfSolidTorus`, `hopfShellTorusMap M` acts by the conjugated
matrix `cfStepGL 0 * M * cfStepGL 0`. -/
@[simp] theorem hopfShellTorusMap_exteriorBoundaryInclusion_zero (M : GL (Fin 2) ℤ)
    (q : Circle × Circle) :
    hopfShellTorusMap M
        (isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 0 q) =
      isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 0
        ((cfStepGL 0 * M * cfStepGL 0).torusHomeomorph q) := by
  let s₀ : Icc (1 / 5 : ℝ) (4 / 5) := ⟨1 / 5, by norm_num, by norm_num⟩
  have hq : isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 0 q =
      hopfShellHomeomorph ((cfStepGL 0).torusHomeomorph q, s₀) := by
    rw [cfStepGL_zero_torusHomeomorph]
    exact (hopfShellHomeomorph_boundary_zero q.1 q.2).symm
  have hres :
      hopfShellHomeomorph (M.torusHomeomorph ((cfStepGL 0).torusHomeomorph q), s₀) =
        isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 0
          ((cfStepGL 0 * M * cfStepGL 0).torusHomeomorph q) := by
    have hmul :
        M.torusHomeomorph ((cfStepGL 0).torusHomeomorph q) =
          (cfStepGL 0).torusHomeomorph ((cfStepGL 0 * M * cfStepGL 0).torusHomeomorph q) := by
      rw [Matrix.GeneralLinearGroup.torusHomeomorph_mul,
        Matrix.GeneralLinearGroup.torusHomeomorph_mul]
      dsimp only [Homeomorph.trans_apply]
      have hinv : (cfStepGL 0).torusHomeomorph
          ((cfStepGL 0).torusHomeomorph (M.torusHomeomorph ((cfStepGL 0).torusHomeomorph q))) =
          M.torusHomeomorph ((cfStepGL 0).torusHomeomorph q) := by
        have hsq : ((cfStepGL 0).torusHomeomorph.trans (cfStepGL 0).torusHomeomorph) =
            Homeomorph.refl _ := by
          rw [← Matrix.GeneralLinearGroup.torusHomeomorph_mul, cfStepGL_zero_mul_self,
            Matrix.GeneralLinearGroup.torusHomeomorph_one]
        exact congrArg (fun f : Circle × Circle ≃ₜ Circle × Circle ↦ f _) hsq
      exact hinv.symm
    rw [hmul, cfStepGL_zero_torusHomeomorph]
    exact hopfShellHomeomorph_boundary_zero _ _
  rw [hopfShellTorusMap_def, Homeomorph.trans_apply, Homeomorph.trans_apply, hq,
    Homeomorph.symm_apply_apply]
  exact hres

/-- On the `1`-st boundary torus of `hopfSolidTorus`, `hopfShellTorusMap M` acts directly by
`M.torusHomeomorph`. -/
@[simp] theorem hopfShellTorusMap_exteriorBoundaryInclusion_one (M : GL (Fin 2) ℤ)
    (q : Circle × Circle) :
    hopfShellTorusMap M
        (isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 1 q) =
      isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 1
        (M.torusHomeomorph q) := by
  let s₁ : Icc (1 / 5 : ℝ) (4 / 5) := ⟨4 / 5, by norm_num, by norm_num⟩
  have hq : isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 1 q =
      hopfShellHomeomorph (q, s₁) :=
    (hopfShellHomeomorph_boundary_one q.1 q.2).symm
  have hres : hopfShellHomeomorph (M.torusHomeomorph q, s₁) =
      isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 1
        (M.torusHomeomorph q) :=
    hopfShellHomeomorph_boundary_one _ _
  rw [hopfShellTorusMap_def, Homeomorph.trans_apply, Homeomorph.trans_apply, hq,
    Homeomorph.symm_apply_apply]
  exact hres

/-- Precomposing a Hopf link Dehn filling `F` with `hopfShellTorusMap B₁⁻¹` yields a new
`LinkDehnFilling` inside the same 3-manifold `Y` whose surgery coefficients are transformed by
`(cfStepGL 0 * B₁ * cfStepGL 0, B₁)`. -/
noncomputable def hopfShellTwistFilling {x₀ x₁ : OnePoint ℚ} {Y : Type*} [TopologicalSpace Y]
    (B₁ : GL (Fin 2) ℤ)
    (F : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) Y) :
    LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus
      (hopfSlopes (glMobius (cfStepGL 0 * B₁ * cfStepGL 0) x₀) (glMobius B₁ x₁)) Y where
  exteriorEmbedding := F.exteriorEmbedding ∘ hopfShellTorusMap B₁⁻¹
  isClosedEmbedding_exteriorEmbedding :=
    F.isClosedEmbedding_exteriorEmbedding.comp (hopfShellTorusMap B₁⁻¹).isClosedEmbedding
  solidTorusEmbedding := F.solidTorusEmbedding
  isClosedEmbedding_solidTorusEmbedding := F.isClosedEmbedding_solidTorusEmbedding
  gluing i := match i with
    | 0 => (F.gluing 0).trans (cfStepGL 0 * B₁ * cfStepGL 0).torusHomeomorph
    | 1 => (F.gluing 1).trans B₁.torusHomeomorph
  exteriorEmbedding_exteriorBoundaryInclusion i q := by
    fin_cases i
    · dsimp only [Function.comp_apply]
      rw [show isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion
          ((fun i ↦ i) ⟨0, by decide⟩) =
          isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 0 from rfl]
      rw [hopfShellTorusMap_exteriorBoundaryInclusion_zero]
      have hmul :
          (cfStepGL 0 * B₁⁻¹ * cfStepGL 0).torusHomeomorph
              (((F.gluing 0).trans (cfStepGL 0 * B₁ * cfStepGL 0).torusHomeomorph) q) =
            F.gluing 0 q := by
        change (((cfStepGL 0 * B₁ * cfStepGL 0).torusHomeomorph.trans
            (cfStepGL 0 * B₁⁻¹ * cfStepGL 0).torusHomeomorph)) (F.gluing 0 q) = F.gluing 0 q
        have hmat :
            (cfStepGL 0 * B₁⁻¹ * cfStepGL 0) * (cfStepGL 0 * B₁ * cfStepGL 0) = 1 := by
          have h1 : (cfStepGL 0 * B₁⁻¹ * cfStepGL 0) * (cfStepGL 0 * B₁ * cfStepGL 0) =
              cfStepGL 0 * (B₁⁻¹ * (cfStepGL 0 * cfStepGL 0 * B₁)) * cfStepGL 0 := by
            simp only [mul_assoc]
          rw [h1, cfStepGL_zero_mul_self, one_mul, inv_mul_cancel, mul_one,
            cfStepGL_zero_mul_self]
        have hhom :
            ((cfStepGL 0 * B₁ * cfStepGL 0).torusHomeomorph.trans
              (cfStepGL 0 * B₁⁻¹ * cfStepGL 0).torusHomeomorph) = Homeomorph.refl _ := by
          rw [← Matrix.GeneralLinearGroup.torusHomeomorph_mul, hmat,
            Matrix.GeneralLinearGroup.torusHomeomorph_one]
        exact congrArg (fun f : Circle × Circle ≃ₜ Circle × Circle ↦ f _) hhom
      rw [hmul, F.exteriorEmbedding_exteriorBoundaryInclusion]
      rfl
    · dsimp only [Function.comp_apply]
      rw [show isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion
          ((fun i ↦ i) ⟨1, by decide⟩) =
          isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 1 from rfl]
      rw [hopfShellTorusMap_exteriorBoundaryInclusion_one]
      have hmul : B₁⁻¹.torusHomeomorph (((F.gluing 1).trans B₁.torusHomeomorph) q) =
          F.gluing 1 q := by
        have hhom : (B₁.torusHomeomorph.trans B₁⁻¹.torusHomeomorph) = Homeomorph.refl _ := by
          rw [← Matrix.GeneralLinearGroup.torusHomeomorph_mul, inv_mul_cancel,
            Matrix.GeneralLinearGroup.torusHomeomorph_one]
        exact congrArg (fun f : Circle × Circle ≃ₜ Circle × Circle ↦ f _) hhom
      rw [hmul, F.exteriorEmbedding_exteriorBoundaryInclusion]
      rfl
  range_union_iUnion_range := by
    rw [Set.range_comp, (hopfShellTorusMap B₁⁻¹).surjective.range_eq, Set.image_univ]
    exact F.range_union_iUnion_range
  range_inter_range_subset i := by
    rw [Set.range_comp, (hopfShellTorusMap B₁⁻¹).surjective.range_eq, Set.image_univ]
    exact F.range_inter_range_subset i
  pairwiseDisjoint_range := F.pairwiseDisjoint_range
  fillingSlope_gluing i := by
    fin_cases i
    · dsimp
      apply (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0
        ).framedBoundaryTorus.slopeEquiv.injective
      rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
        value_fillingSlope_trans_torusHomeomorph, F.fillingSlope_gluing 0, hopfSlopes_zero,
        value_hopfSlope, hopfSlopes_zero, value_hopfSlope]
    · dsimp
      apply (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 1
        ).framedBoundaryTorus.slopeEquiv.injective
      rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
        value_fillingSlope_trans_torusHomeomorph, F.fillingSlope_gluing 1, hopfSlopes_one,
        value_hopfSlope, hopfSlopes_one, value_hopfSlope]

/-- Definitional unfolding of `hopfShellTwistFilling` on `exteriorEmbedding`. -/
theorem hopfShellTwistFilling_exteriorEmbedding {x₀ x₁ : OnePoint ℚ} {Y : Type*}
    [TopologicalSpace Y] (B₁ : GL (Fin 2) ℤ)
    (F : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) Y) :
    (hopfShellTwistFilling B₁ F).exteriorEmbedding =
      F.exteriorEmbedding ∘ hopfShellTorusMap B₁⁻¹ :=
  (rfl)

/-- General matrix form of Rolfsen twist equivalence on `hopfSurgerySpace`. -/
theorem hopfSurgerySpace_homeomorph_of_matrix (x₀ x₁ : OnePoint ℚ) (B₁ : GL (Fin 2) ℤ) :
    Nonempty (hopfSurgerySpace x₀ x₁ ≃ₜ
      hopfSurgerySpace (glMobius (cfStepGL 0 * B₁ * cfStepGL 0) x₀) (glMobius B₁ x₁)) :=
  nonempty_homeomorph_hopfSurgerySpace (hopfShellTwistFilling B₁ (hopfSurgeryFilling x₀ x₁))

/-- Rolfsen move of the second kind (twisting on component `1`): `(x₀, x₁) ≃ (R_{1,m}(x₀),
R_{-1,m}(x₁))`. -/
theorem hopfSurgerySpace_homeomorph_rolfsenPos_rolfsenNeg (m : ℤ) (x₀ x₁ : OnePoint ℚ) :
    Nonempty (hopfSurgerySpace x₀ x₁ ≃ₜ
      hopfSurgerySpace (rolfsenPos m x₀) (rolfsenNeg m x₁)) := by
  have h := hopfSurgerySpace_homeomorph_of_matrix x₀ x₁
    (Matrix.GeneralLinearGroup.transvection 1 0 (by decide) m)
  rwa [cfStepGL_zero_conj_transvection_one_zero, ← rolfsenPos_eq_glMobius_transvection,
    ← rolfsenNeg_eq_glMobius_transvection] at h

/-- Rolfsen move of the second kind (twisting on component `0`, Lemma 2.1
`\label{Lemma:EquivalentSurgery}` and Figure `\label{Figure:2RolfsenHopf}`):
`(x₀, x₁) ≃ (R_{-1,m}(x₀), R_{1,m}(x₁))`. -/
theorem hopfSurgerySpace_homeomorph_rolfsenNeg_rolfsenPos (m : ℤ) (x₀ x₁ : OnePoint ℚ) :
    Nonempty (hopfSurgerySpace x₀ x₁ ≃ₜ
      hopfSurgerySpace (rolfsenNeg m x₀) (rolfsenPos m x₁)) := by
  have h := hopfSurgerySpace_homeomorph_of_matrix x₀ x₁
    (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) m)
  rwa [cfStepGL_zero_conj_transvection_zero_one, ← rolfsenNeg_eq_glMobius_transvection,
    ← rolfsenPos_eq_glMobius_transvection] at h

/-- Boolean-indexed Rolfsen move of the second kind (Lemma 2.1):
`(x₀, x₁) ≃ (rolfsenStep pos m x₀, rolfsenStep (!pos) m x₁)`. -/
theorem hopfSurgerySpace_homeomorph_rolfsenStep (pos : Bool) (m : ℤ) (x₀ x₁ : OnePoint ℚ) :
    Nonempty (hopfSurgerySpace x₀ x₁ ≃ₜ
      hopfSurgerySpace (rolfsenStep pos m x₀) (rolfsenStep (!pos) m x₁)) := by
  cases pos
  · rw [rolfsenStep_false, Bool.not_false, rolfsenStep_true]
    exact hopfSurgerySpace_homeomorph_rolfsenNeg_rolfsenPos m x₀ x₁
  · rw [rolfsenStep_true, Bool.not_true, rolfsenStep_false]
    exact hopfSurgerySpace_homeomorph_rolfsenPos_rolfsenNeg m x₀ x₁

/-- Iterated alternating Rolfsen moves along a sequence `ms : List ℤ`:
`(x₀, x₁) ≃ (rolfsenComp pos ms x₀, rolfsenComp (!pos) ms x₁)`. -/
theorem hopfSurgerySpace_homeomorph_rolfsenComp (pos : Bool) (ms : List ℤ) (x₀ x₁ : OnePoint ℚ) :
    Nonempty (hopfSurgerySpace x₀ x₁ ≃ₜ
      hopfSurgerySpace (rolfsenComp pos ms x₀) (rolfsenComp (!pos) ms x₁)) := by
  induction ms generalizing pos x₀ x₁ with
  | nil =>
    rw [rolfsenComp_nil, rolfsenComp_nil]
    exact ⟨Homeomorph.refl _⟩
  | cons m rest ih =>
    obtain ⟨e₁⟩ := hopfSurgerySpace_homeomorph_rolfsenStep pos m x₀ x₁
    obtain ⟨e₂⟩ := ih (!pos) (rolfsenStep pos m x₀) (rolfsenStep (!pos) m x₁)
    rw [rolfsenComp_cons, rolfsenComp_cons]
    exact ⟨e₁.trans e₂⟩

/-- Iterated alternating Rolfsen moves starting negatively on component `0`:
`(x₀, x₁) ≃ (rolfsenCompNegStart ms x₀, rolfsenCompPosStart ms x₁)`. -/
theorem hopfSurgerySpace_homeomorph_rolfsenComp_neg_pos (ms : List ℤ) (x₀ x₁ : OnePoint ℚ) :
    Nonempty (hopfSurgerySpace x₀ x₁ ≃ₜ
      hopfSurgerySpace (rolfsenCompNegStart ms x₀) (rolfsenCompPosStart ms x₁)) := by
  have h := hopfSurgerySpace_homeomorph_rolfsenComp false ms x₀ x₁
  rw [Bool.not_false] at h
  rw [rolfsenCompNegStart_def, rolfsenCompPosStart_def]
  exact h

/-- Iterated alternating Rolfsen moves starting positively on component `0`:
`(x₀, x₁) ≃ (rolfsenCompPosStart ms x₀, rolfsenCompNegStart ms x₁)`. -/
theorem hopfSurgerySpace_homeomorph_rolfsenComp_pos_neg (ms : List ℤ) (x₀ x₁ : OnePoint ℚ) :
    Nonempty (hopfSurgerySpace x₀ x₁ ≃ₜ
      hopfSurgerySpace (rolfsenCompPosStart ms x₀) (rolfsenCompNegStart ms x₁)) := by
  have h := hopfSurgerySpace_homeomorph_rolfsenComp true ms x₀ x₁
  rw [Bool.not_true] at h
  rw [rolfsenCompPosStart_def, rolfsenCompNegStart_def]
  exact h

/-- Homeomorphic `hopfSurgerySpace` pairs preserve `IsLensSpaceSurgery`. -/
theorem isLensSpaceSurgery_hopfSlopes_congr_of_homeomorph {x₀ x₁ y₀ y₁ : OnePoint ℚ}
    (he : Nonempty (hopfSurgerySpace x₀ x₁ ≃ₜ hopfSurgerySpace y₀ y₁)) :
    IsLensSpaceSurgery isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) ↔
      IsLensSpaceSurgery isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes y₀ y₁) := by
  rw [isLensSpaceSurgery_hopfSlopes_iff, isLensSpaceSurgery_hopfSlopes_iff]
  obtain ⟨e⟩ := he
  exact ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-! ### 2. Component-exchange symmetry via `LowDimTopology.hopfSwapLinearIsometry` -/

private theorem hopfSwap_involutive (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    hopfSwapLinearIsometry.unitSphereIsometryEquiv
        (hopfSwapLinearIsometry.unitSphereIsometryEquiv x) = x := by
  ext1
  ext i
  fin_cases i <;> simp

private theorem hopfSwap_mem_linkExterior {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ linkExterior hopfSolidTorus) :
    hopfSwapLinearIsometry.unitSphereIsometryEquiv x ∈ linkExterior hopfSolidTorus := by
  rw [mem_linkExterior] at hx ⊢
  rintro i ⟨p, hp, hpeq⟩
  fin_cases i
  · dsimp at hpeq
    apply hx 1
    refine ⟨p, hp, ?_⟩
    have h0 : hopfSwapLinearIsometry.unitSphereIsometryEquiv (hopfSolidTorus 0 p) =
        hopfSolidTorus 1 p :=
      congrFun hopfSwapLinearIsometry_comp_hopfSolidTorus_zero p
    rw [hpeq, hopfSwap_involutive] at h0
    exact h0.symm
  · dsimp at hpeq
    apply hx 0
    refine ⟨p, hp, ?_⟩
    have h1 : hopfSwapLinearIsometry.unitSphereIsometryEquiv (hopfSolidTorus 1 p) =
        hopfSolidTorus 0 p :=
      congrFun hopfSwapLinearIsometry_comp_hopfSolidTorus_one p
    rw [hpeq, hopfSwap_involutive] at h1
    exact h1.symm

/-- Self-homeomorphism of `linkExterior hopfSolidTorus` exchanging the two Hopf link components
via `LowDimTopology.hopfSwapLinearIsometry`. -/
noncomputable def hopfSwapExteriorHomeomorph :
    linkExterior hopfSolidTorus ≃ₜ linkExterior hopfSolidTorus where
  toFun x := ⟨hopfSwapLinearIsometry.unitSphereIsometryEquiv x.1, hopfSwap_mem_linkExterior x.2⟩
  invFun x := ⟨hopfSwapLinearIsometry.unitSphereIsometryEquiv x.1, hopfSwap_mem_linkExterior x.2⟩
  left_inv x := Subtype.ext (hopfSwap_involutive x.1)
  right_inv x := Subtype.ext (hopfSwap_involutive x.1)
  continuous_toFun :=
    (hopfSwapLinearIsometry.unitSphereIsometryEquiv.continuous.comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (hopfSwapLinearIsometry.unitSphereIsometryEquiv.continuous.comp
      continuous_subtype_val).subtype_mk _

/-- Component `i` boundary inclusion is carried to component `Equiv.swap 0 1 i` under
`hopfSwapExteriorHomeomorph`. -/
@[simp] theorem hopfSwapExteriorHomeomorph_exteriorBoundaryInclusion (i : Fin 2)
    (q : Circle × Circle) :
    hopfSwapExteriorHomeomorph
        (isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion i q) =
      isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion
        (Equiv.swap (0 : Fin 2) 1 i) q := by
  ext1
  rcases finTwoCases i with rfl | rfl
  · rw [Equiv.swap_apply_left]
    change hopfSwapLinearIsometry.unitSphereIsometryEquiv
        ((isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 0 q :
          linkExterior hopfSolidTorus) : _) = _
    rw [IsSolidTorusLinkNeighborhood.coe_exteriorBoundaryInclusion_apply,
      IsSolidTorusLinkNeighborhood.coe_exteriorBoundaryInclusion_apply]
    exact congrFun hopfSwapLinearIsometry_comp_hopfSolidTorus_zero (SolidTorus.boundaryInclusion q)
  · rw [Equiv.swap_apply_right]
    change hopfSwapLinearIsometry.unitSphereIsometryEquiv
        ((isSolidTorusLinkNeighborhood_hopfSolidTorus.exteriorBoundaryInclusion 1 q :
          linkExterior hopfSolidTorus) : _) = _
    rw [IsSolidTorusLinkNeighborhood.coe_exteriorBoundaryInclusion_apply,
      IsSolidTorusLinkNeighborhood.coe_exteriorBoundaryInclusion_apply]
    exact congrFun hopfSwapLinearIsometry_comp_hopfSolidTorus_one (SolidTorus.boundaryInclusion q)

/-- Re-indexing a Hopf link Dehn filling `F` along `hopfSwapExteriorHomeomorph` yields a
`LinkDehnFilling` with swapped surgery coefficients `(x₁, x₀)`. -/
noncomputable def hopfSwapFilling {x₀ x₁ : OnePoint ℚ} {Y : Type*} [TopologicalSpace Y]
    (F : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) Y) :
    LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₁ x₀) Y where
  exteriorEmbedding := F.exteriorEmbedding ∘ hopfSwapExteriorHomeomorph
  isClosedEmbedding_exteriorEmbedding :=
    F.isClosedEmbedding_exteriorEmbedding.comp hopfSwapExteriorHomeomorph.isClosedEmbedding
  solidTorusEmbedding i := F.solidTorusEmbedding (Equiv.swap (0 : Fin 2) 1 i)
  isClosedEmbedding_solidTorusEmbedding i :=
    F.isClosedEmbedding_solidTorusEmbedding (Equiv.swap (0 : Fin 2) 1 i)
  gluing i := F.gluing (Equiv.swap (0 : Fin 2) 1 i)
  exteriorEmbedding_exteriorBoundaryInclusion i q := by
    dsimp only [Function.comp_apply]
    rw [hopfSwapExteriorHomeomorph_exteriorBoundaryInclusion,
      F.exteriorEmbedding_exteriorBoundaryInclusion]
  range_union_iUnion_range := by
    rw [Set.range_comp, hopfSwapExteriorHomeomorph.surjective.range_eq, Set.image_univ]
    have hU :
        (⋃ i : Fin 2, range (F.solidTorusEmbedding (Equiv.swap (0 : Fin 2) 1 i))) =
          ⋃ i : Fin 2, range (F.solidTorusEmbedding i) := by
      ext y
      simp only [mem_iUnion, Fin.exists_fin_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact or_comm
    rw [hU]
    exact F.range_union_iUnion_range
  range_inter_range_subset i := by
    rw [Set.range_comp, hopfSwapExteriorHomeomorph.surjective.range_eq, Set.image_univ]
    exact F.range_inter_range_subset (Equiv.swap (0 : Fin 2) 1 i)
  pairwiseDisjoint_range i j hij :=
    F.pairwiseDisjoint_range ((Equiv.swap (0 : Fin 2) 1).injective.ne hij)
  fillingSlope_gluing i := by
    apply (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i
      ).framedBoundaryTorus.slopeEquiv.injective
    rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
      value_fillingSlope,
      ← value_fillingSlope
        (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood (Equiv.swap (0 : Fin 2) 1 i)),
      F.fillingSlope_gluing]
    rcases finTwoCases i with rfl | rfl
    · rw [Equiv.swap_apply_left, hopfSlopes_one, hopfSlopes_zero, value_hopfSlope,
        value_hopfSlope]
    · rw [Equiv.swap_apply_right, hopfSlopes_zero, hopfSlopes_one, value_hopfSlope,
        value_hopfSlope]

/-- Definitional unfolding of `hopfSwapFilling` on `exteriorEmbedding`. -/
theorem hopfSwapFilling_exteriorEmbedding {x₀ x₁ : OnePoint ℚ} {Y : Type*} [TopologicalSpace Y]
    (F : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) Y) :
    (hopfSwapFilling F).exteriorEmbedding = F.exteriorEmbedding ∘ hopfSwapExteriorHomeomorph :=
  (rfl)

/-- Component symmetry of `hopfSurgerySpace`: `(x₀, x₁) ≃ (x₁, x₀)`. -/
theorem hopfSurgerySpace_homeomorph_swap (x₀ x₁ : OnePoint ℚ) :
    Nonempty (hopfSurgerySpace x₀ x₁ ≃ₜ hopfSurgerySpace x₁ x₀) :=
  nonempty_homeomorph_hopfSurgerySpace (hopfSwapFilling (hopfSurgeryFilling x₀ x₁))

/-! ### 3. $\infty$-deletion, $(p/q, 1)$ and $(1, r/s)$ reductions, and slam-dunk move -/

private theorem mem_complOne_of_mem_knotExterior_zero
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ knotExterior (Φ := hopfSolidTorus 0)) :
    x ∈ linkExterior (fun j : {j : Fin 2 // j ≠ 1} ↦ hopfSolidTorus j.1) := by
  rw [mem_linkExterior]
  intro j
  rcases finTwoCases j.1 with hj0 | hj1
  · rw [hj0]; exact mem_knotExterior.mp hx
  · exact absurd hj1 j.2

private theorem mem_knotExterior_zero_of_mem_complOne
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ linkExterior (fun j : {j : Fin 2 // j ≠ 1} ↦ hopfSolidTorus j.1)) :
    x ∈ knotExterior (Φ := hopfSolidTorus 0) :=
  mem_knotExterior.mpr ((mem_linkExterior.mp hx) ⟨0, by decide⟩)

private noncomputable def hopfZeroToComplOneHomeomorph :
    knotExterior (Φ := hopfSolidTorus 0) ≃ₜ
      linkExterior (fun j : {j : Fin 2 // j ≠ 1} ↦ hopfSolidTorus j.1) where
  toFun x := ⟨x.1, mem_complOne_of_mem_knotExterior_zero x.2⟩
  invFun x := ⟨x.1, mem_knotExterior_zero_of_mem_complOne x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    continuous_subtype_val.subtype_mk fun x ↦ mem_complOne_of_mem_knotExterior_zero x.2
  continuous_invFun :=
    continuous_subtype_val.subtype_mk fun x ↦ mem_knotExterior_zero_of_mem_complOne x.2

private noncomputable def hopfComplOneExteriorHomeomorph :
    knotExterior (Φ := unknotSolidTorus) ≃ₜ
      linkExterior
        (fun j : {j : Fin 2 // j ≠ 1} ↦ hopfSolidTorus j.1) :=
  hopfZeroKnotExteriorHomeomorph.symm.trans hopfZeroToComplOneHomeomorph

private theorem hopfComplOneExteriorHomeomorph_exteriorBoundaryInclusion (q : Circle × Circle) :
    hopfComplOneExteriorHomeomorph
        (isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryInclusion q) =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.complSublink 1).exteriorBoundaryInclusion
        ⟨0, by decide⟩ q := by
  ext1
  unfold hopfComplOneExteriorHomeomorph
  rw [Homeomorph.trans_apply]
  change (hopfZeroKnotExteriorHomeomorph.symm
      (isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryInclusion q) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
  rw [hopfZeroKnotExteriorHomeomorph_symm_exteriorBoundaryInclusion,
    IsSolidTorusNeighborhood.coe_exteriorBoundaryInclusion_apply,
    IsSolidTorusLinkNeighborhood.coe_exteriorBoundaryInclusion_apply]

private noncomputable def unknotDehnFillingOfHopfComplOne {x₀ : OnePoint ℚ} {Y : Type*}
    [TopologicalSpace Y]
    (G : LinkDehnFilling (isSolidTorusLinkNeighborhood_hopfSolidTorus.complSublink 1)
      (fun j : {j : Fin 2 // j ≠ 1} ↦ hopfSlopes x₀ ∞ j.1) Y) :
    DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm x₀) Y where
  exteriorEmbedding := G.exteriorEmbedding ∘ hopfComplOneExteriorHomeomorph
  isClosedEmbedding_exteriorEmbedding :=
    G.isClosedEmbedding_exteriorEmbedding.comp hopfComplOneExteriorHomeomorph.isClosedEmbedding
  solidTorusEmbedding := G.solidTorusEmbedding ⟨0, by decide⟩
  isClosedEmbedding_solidTorusEmbedding := G.isClosedEmbedding_solidTorusEmbedding ⟨0, by decide⟩
  gluing := G.gluing ⟨0, by decide⟩
  exteriorEmbedding_exteriorBoundaryInclusion q := by
    dsimp only [Function.comp_apply]
    rw [hopfComplOneExteriorHomeomorph_exteriorBoundaryInclusion,
      G.exteriorEmbedding_exteriorBoundaryInclusion]
  range_union_range := by
    rw [Set.range_comp, hopfComplOneExteriorHomeomorph.surjective.range_eq, Set.image_univ]
    have hU :
        (⋃ j : {j : Fin 2 // j ≠ 1}, range (G.solidTorusEmbedding j)) =
          range (G.solidTorusEmbedding ⟨0, by decide⟩) := by
      ext y
      simp only [mem_iUnion, mem_range]
      refine ⟨fun ⟨j, p, hp⟩ ↦ ⟨p, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨⟨0, by decide⟩, p, hp⟩⟩
      have hj : j = ⟨0, by decide⟩ := Subtype.ext (by
        rcases finTwoCases j.1 with h0 | h1
        · exact h0
        · exact absurd h1 j.2)
      rwa [← hj]
    rw [← hU]
    exact G.range_union_iUnion_range
  range_inter_range_subset := by
    rw [Set.range_comp, hopfComplOneExteriorHomeomorph.surjective.range_eq, Set.image_univ]
    exact G.range_inter_range_subset ⟨0, by decide⟩
  fillingSlope_gluing := by
    apply isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.injective
    rw [FramedBoundaryTorus.slopeEquiv_apply, Equiv.apply_symm_apply, value_fillingSlope,
      ← value_fillingSlope (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood 0),
      G.fillingSlope_gluing ⟨0, by decide⟩, hopfSlopes_zero, value_hopfSlope]

/-- Rolfsen move of the first kind ($\infty$-deletion on component `1`):
`(slopeValue (a, b), ∞) ≃ L(a, b)` for every coprime pair `(a, b)`. -/
theorem hopfSurgerySpace_homeomorph_lensSpaceManifold_infty_right {a b : ℤ} (hab : IsCoprime a b) :
    Nonempty (hopfSurgerySpace (slopeValue (a, b)) ∞ ≃ₜ LensSpaceManifold a b hab) := by
  obtain ⟨G, -, -⟩ :=
    (hopfSurgeryFilling (slopeValue (a, b)) ∞).exists_deleteOfMeridianSlope_of_torusDehnNielsenBaer
      Homeomorph.torusDehnNielsenBaerProperty_proved 1
      ((hopfSlopes_one (slopeValue (a, b)) ∞).trans (hopfSlope_infty_eq_meridian 1))
  exact nonempty_homeomorph_lensSpaceManifold_of_unknot_slopeValue hab
    (unknotDehnFillingOfHopfComplOne G)

/-- Rolfsen move of the first kind ($\infty$-deletion on component `0`):
`(∞, slopeValue (a, b)) ≃ L(a, b)` for every coprime pair `(a, b)`. -/
theorem hopfSurgerySpace_homeomorph_lensSpaceManifold_infty_left {a b : ℤ} (hab : IsCoprime a b) :
    Nonempty (hopfSurgerySpace ∞ (slopeValue (a, b)) ≃ₜ LensSpaceManifold a b hab) := by
  obtain ⟨e₁⟩ := hopfSurgerySpace_homeomorph_swap ∞ (slopeValue (a, b))
  obtain ⟨e₂⟩ := hopfSurgerySpace_homeomorph_lensSpaceManifold_infty_right hab
  exact ⟨e₁.trans e₂⟩

/-- Reduction of `(x, 1)` to `L(a, b)` when `x - 1 = slopeValue (a, b)` (Section 2, line 228 and
Section 3, line 374): `(x, 1) ≃ (x - 1, ∞) ≃ L(a, b)`. -/
theorem hopfSurgerySpace_homeomorph_lensSpaceManifold_one_right {x : OnePoint ℚ} {a b : ℤ}
    (hab : IsCoprime a b) (hx : projSub x 1 = slopeValue (a, b)) :
    Nonempty (hopfSurgerySpace x ((1 : ℚ) : OnePoint ℚ) ≃ₜ LensSpaceManifold a b hab) := by
  obtain ⟨e₁⟩ :=
    hopfSurgerySpace_homeomorph_rolfsenPos_rolfsenNeg (-1) x ((1 : ℚ) : OnePoint ℚ)
  have hpos : rolfsenPos (-1) x = slopeValue (a, b) := by
    rw [rolfsenPos_def, Int.cast_neg, Int.cast_one, ← projSub_def, hx]
  have hneg : rolfsenNeg (-1) ((1 : ℚ) : OnePoint ℚ) = ∞ := by
    simp [rolfsenNeg_def, rolfsenPos_coe]
  rw [hpos, hneg] at e₁
  obtain ⟨e₂⟩ := hopfSurgerySpace_homeomorph_lensSpaceManifold_infty_right hab
  exact ⟨e₁.trans e₂⟩

/-- Explicit integer-fraction reduction `(p/q, 1) ≃ L(p - q, q)` (Section 2, line 228). -/
theorem hopfSurgerySpace_homeomorph_lensSpaceManifold_slope_one {p q : ℤ} (hpq : IsCoprime p q) :
    Nonempty (hopfSurgerySpace (slopeValue (p, q)) ((1 : ℚ) : OnePoint ℚ) ≃ₜ
      LensSpaceManifold (p - q) q (by
        rcases hpq with ⟨u, v, huv⟩
        exact ⟨u, u + v, by linear_combination huv⟩)) :=
  hopfSurgerySpace_homeomorph_lensSpaceManifold_one_right _ (by
    rw [← Int.cast_one, projSub_slopeValue, one_mul])

/-- Reduction `(1, slopeValue (r, s)) ≃ L(r - s, s)` (Section 2, line 228). -/
theorem hopfSurgerySpace_homeomorph_lensSpaceManifold_one_left {r s : ℤ} (hrs : IsCoprime r s) :
    Nonempty (hopfSurgerySpace ((1 : ℚ) : OnePoint ℚ) (slopeValue (r, s)) ≃ₜ
      LensSpaceManifold (r - s) s (by
        rcases hrs with ⟨u, v, huv⟩
        exact ⟨u, u + v, by linear_combination huv⟩)) := by
  obtain ⟨e₁⟩ :=
    hopfSurgerySpace_homeomorph_swap ((1 : ℚ) : OnePoint ℚ) (slopeValue (r, s))
  obtain ⟨e₂⟩ := hopfSurgerySpace_homeomorph_lensSpaceManifold_slope_one hrs
  exact ⟨e₁.trans e₂⟩

/-- Slam-dunk move on the Hopf link (Section 1, line 59 and `\label{Figure:HopfLink}`):
`(m, slopeValue (p, q)) ≃ L(m * p - q, p)` for every integer `m` and coprime `(p, q)`. -/
theorem hopfSurgerySpace_homeomorph_slamDunk (m : ℤ) {p q : ℤ} (hpq : IsCoprime p q) :
    Nonempty (hopfSurgerySpace ((m : ℚ) : OnePoint ℚ) (slopeValue (p, q)) ≃ₜ
      LensSpaceManifold (m * p - q) p (by
        rcases hpq with ⟨u, v, huv⟩
        exact ⟨-v, u + v * m, by linear_combination huv⟩)) := by
  let q' : ℤ := q - (m - 1) * p
  have hpq' : IsCoprime p q' := by
    rcases hpq with ⟨u, v, huv⟩
    exact ⟨u + v * (m - 1), v, by linear_combination huv⟩
  have hcop' : IsCoprime (m * p - q) q' := by
    rcases hpq' with ⟨u, v, huv⟩
    refine ⟨u, u + v, ?_⟩
    dsimp only [q']
    linear_combination huv
  have hcop : IsCoprime (m * p - q) p := by
    rcases hpq with ⟨u, v, huv⟩
    exact ⟨-v, u + v * m, by linear_combination huv⟩
  obtain ⟨e₁⟩ := hopfSurgerySpace_homeomorph_swap ((m : ℚ) : OnePoint ℚ) (slopeValue (p, q))
  obtain ⟨e₂⟩ := hopfSurgerySpace_homeomorph_rolfsenNeg_rolfsenPos (-(m - 1))
    (slopeValue (p, q)) ((m : ℚ) : OnePoint ℚ)
  have hneg : rolfsenNeg (-(m - 1)) (slopeValue (p, q)) = slopeValue (p, q') := by
    rw [rolfsenNeg_slopeValue_of_isCoprime hpq]
    congr 1; exact Prod.ext rfl (by dsimp [q']; ring)
  have hpos : rolfsenPos (-(m - 1)) ((m : ℚ) : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) := by
    rw [rolfsenPos_coe]
    congr 1; push_cast; ring
  rw [hneg, hpos] at e₂
  have hsub : projSub (slopeValue (p, q')) 1 = slopeValue (m * p - q, q') := by
    rw [← Int.cast_one, projSub_slopeValue]
    congr 1; exact Prod.ext (by dsimp [q']; ring) rfl
  obtain ⟨e₃⟩ := hopfSurgerySpace_homeomorph_lensSpaceManifold_one_right hcop' hsub
  have hmod : q' ≡ p [ZMOD (m * p - q)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨1, by dsimp [q']; ring⟩
  exact ⟨e₁.trans <| e₂.trans <| e₃.trans (lensSpaceManifoldCongrMod hcop' hcop hmod)⟩

/-- Rational form of the slam-dunk move (Section 1, line 59 and `\label{Figure:HopfLink}`):
if `m : ℤ`, `p q : ℤ` are coprime with `p ≠ 0`, `q ≠ 0`, and coprime `(a, b)` satisfy
`a / b = m - q / p`, then `(m, p/q)` Hopf surgery produces `L(a, b)`. -/
theorem hopfSurgerySpace_homeomorph_slamDunk_rat (m : ℤ) {p q a b : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hb : b ≠ 0) (hpq : IsCoprime p q) (hab : IsCoprime a b)
    (hfrac : (a : ℚ) / (b : ℚ) = (m : ℚ) - (q : ℚ) / (p : ℚ)) :
    Nonempty (hopfSurgerySpace ((m : ℚ) : OnePoint ℚ)
        ((((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)) ≃ₜ LensSpaceManifold a b hab) := by
  have hp_rat : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hcop : IsCoprime (m * p - q) p := by
    rcases hpq with ⟨u, v, huv⟩
    exact ⟨-v, u + v * m, by linear_combination huv⟩
  have heq_rat : ((a : ℚ) / (b : ℚ)) = ((m * p - q : ℤ) : ℚ) / (p : ℚ) := by
    rw [hfrac]; push_cast; field_simp
  have hslope_eq : slopeValue (a, b) = slopeValue (m * p - q, p) := by
    rw [slopeValue_of_snd_ne_zero hb, slopeValue_of_snd_ne_zero hp, heq_rat]
  have hprim1 : IsPrimitive (a, b) := isPrimitive_prod_iff.mpr hab
  have hprim2 : IsPrimitive (m * p - q, p) := isPrimitive_prod_iff.mpr hcop
  have hmk : Slope.mk (a, b) hprim1 = Slope.mk (m * p - q, p) hprim2 := by
    rw [← slopeOfValue_value (Slope.mk (a, b) hprim1), Slope.value_mk, hslope_eq,
      ← Slope.value_mk (m * p - q, p) hprim2, slopeOfValue_value]
  obtain ⟨e⟩ := hopfSurgerySpace_homeomorph_slamDunk m hpq
  rw [slopeValue_of_snd_ne_zero hq] at e
  rcases (Slope.mk_eq_mk_iff hprim1 hprim2).mp hmk with heq | hneg
  · rcases heq with ⟨rfl, rfl⟩
    exact ⟨e⟩
  · rcases hneg with ⟨rfl, rfl⟩
    exact ⟨e.trans (lensSpaceManifoldNeg hcop hab).symm⟩

/-! ### 4. Proposition 3.1 (repaired Part 1 and Part 2, `arXiv:2410.13014v1`, lines 328–371) -/

private theorem snocAddOne_fst_add (k₁ b₀ : ℤ) (bs : List ℤ) :
    k₁ + (snocAddOne b₀ bs).1 = (snocAddOne (k₁ + b₀) bs).1 := by
  cases bs <;> simp [add_assoc]

private theorem snocAddOne_snd_add (k₁ b₀ : ℤ) (bs : List ℤ) :
    (snocAddOne b₀ bs).2 = (snocAddOne (k₁ + b₀) bs).2 := by
  cases bs <;> simp

/-- Proposition 3.1, Part 1 (repaired with `snocAddOne` keeping `+ 1` on `bₘ`, for nonempty
sequence `k₁ :: ks`, `arXiv:2410.13014v1`, Section 3, lines 328–346):
`(cfEval a₀ as, cfEvalSnocAddOne b₀ bs)` is homeomorphic to `(c/d, e/f)` where
`c/d = [k_l; …, k_1, a_0, …, a_n]^{(-1)^l}` and
`e/f = [k_l; …, k_1 + b_0, …, b_m + 1]^{(-1)^{l+1}}`. -/
theorem hopfSurgerySpace_homeomorph_prop3_1 (a₀ b₀ k₁ : ℤ) (as bs ks : List ℤ) :
    Nonempty (hopfSurgerySpace (cfEval a₀ as) (cfEvalSnocAddOne b₀ bs) ≃ₜ
      hopfSurgerySpace
        (projSignPow (cfEvalPrepend (k₁ :: ks).reverse a₀ as) (k₁ :: ks).length)
        (projSignPow
          (cfEvalPrepend ks.reverse (snocAddOne (k₁ + b₀) bs).1 (snocAddOne (k₁ + b₀) bs).2)
          ((k₁ :: ks).length + 1))) := by
  obtain ⟨e⟩ := hopfSurgerySpace_homeomorph_rolfsenComp_neg_pos (k₁ :: ks)
    (cfEval a₀ as) (cfEvalSnocAddOne b₀ bs)
  have h1 : rolfsenCompNegStart (k₁ :: ks) (cfEval a₀ as) =
      projSignPow (cfEvalPrepend (k₁ :: ks).reverse a₀ as) (k₁ :: ks).length :=
    rolfsenCompNegStart_cfEval (k₁ :: ks) a₀ as
  have h2 : rolfsenCompPosStart (k₁ :: ks) (cfEvalSnocAddOne b₀ bs) =
      projSignPow
        (cfEvalPrepend ks.reverse (snocAddOne (k₁ + b₀) bs).1 (snocAddOne (k₁ + b₀) bs).2)
        ((k₁ :: ks).length + 1) := by
    rw [cfEvalSnocAddOne_def, rolfsenCompPosStart_cons_cfEval, snocAddOne_fst_add,
      snocAddOne_snd_add]
  rw [h1, h2] at e
  exact ⟨e⟩

/-- Explicit non-empty tail form of Proposition 3.1 Part 1 (`m ≥ 1`, `bs = bsInit ++ [bLast]`),
showing `bLast + 1` in `e/f`. -/
theorem hopfSurgerySpace_homeomorph_prop3_1_tail_add_one
    (a₀ b₀ bLast k₁ : ℤ) (as bsInit ks : List ℤ) :
    Nonempty (hopfSurgerySpace (cfEval a₀ as) (cfEval b₀ (bsInit ++ [bLast + 1])) ≃ₜ
      hopfSurgerySpace
        (projSignPow (cfEvalPrepend (k₁ :: ks).reverse a₀ as) (k₁ :: ks).length)
        (projSignPow (cfEvalPrepend ks.reverse (k₁ + b₀) (bsInit ++ [bLast + 1]))
          ((k₁ :: ks).length + 1))) := by
  have h := hopfSurgerySpace_homeomorph_prop3_1 a₀ b₀ k₁ as (bsInit ++ [bLast]) ks
  rw [cfEvalSnocAddOne_append_singleton, snocAddOne_append_singleton] at h
  exact h

/-- Proposition 3.1, Part 2 (`arXiv:2410.13014v1`, Section 3, lines 346–365):
choosing `k₁, …, k_l = -b₀, …, -bₘ` reduces `([a₀; …, aₙ], [b₀; …, bₘ + 1])` to
`([-bₘ; …, -b₀, a₀, …, aₙ]^{(-1)^{m+1}}, 1)`. -/
theorem hopfSurgerySpace_homeomorph_one_right_of_cfEvalSnocAddOne
    (a₀ b₀ : ℤ) (as bs : List ℤ) :
    Nonempty (hopfSurgerySpace (cfEval a₀ as) (cfEvalSnocAddOne b₀ bs) ≃ₜ
      hopfSurgerySpace
        (projSignPow (cfEvalPrepend ((b₀ :: bs).reverse.map (-·)) a₀ as) (bs.length + 1))
        ((1 : ℚ) : OnePoint ℚ)) := by
  obtain ⟨e⟩ := hopfSurgerySpace_homeomorph_rolfsenComp_neg_pos
    ((b₀ :: bs).map (-·)) (cfEval a₀ as) (cfEvalSnocAddOne b₀ bs)
  rw [rolfsenCompNegStart_cfEval, ← List.map_reverse, List.length_map, List.length_cons,
    rolfsenCompPosStart_neg_cfEvalSnocAddOne] at e
  exact ⟨e⟩

/-- Direct lens space identification for any continued-fraction presentation
`([a₀; …, aₙ], [b₀; …, bₘ + 1])` (`arXiv:2410.13014v1`, Section 3, proof of Theorem 1.1,
lines 373–374):
if `[-bₘ; …, -b₀, a₀, …, aₙ]^{(-1)^{m+1}} - 1 = slopeValue (a, b)` with `IsCoprime a b`, then the
Hopf link surgery yields `LensSpaceManifold a b hab`. -/
theorem hopfSurgerySpace_homeomorph_lensSpaceManifold_of_cfEvalSnocAddOne
    (a₀ b₀ : ℤ) (as bs : List ℤ) {a b : ℤ} (hab : IsCoprime a b)
    (heq : projSub
      (projSignPow (cfEvalPrepend ((b₀ :: bs).reverse.map (-·)) a₀ as) (bs.length + 1)) 1 =
        slopeValue (a, b)) :
    Nonempty (hopfSurgerySpace (cfEval a₀ as) (cfEvalSnocAddOne b₀ bs) ≃ₜ
      LensSpaceManifold a b hab) := by
  obtain ⟨e₁⟩ := hopfSurgerySpace_homeomorph_one_right_of_cfEvalSnocAddOne a₀ b₀ as bs
  obtain ⟨e₂⟩ := hopfSurgerySpace_homeomorph_lensSpaceManifold_one_right hab heq
  exact ⟨e₁.trans e₂⟩

end Papers.arxiv_2410_13014
