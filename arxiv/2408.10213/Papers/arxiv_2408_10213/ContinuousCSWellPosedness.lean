module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, and Wook Yoon, "Mono-cluster flocking and
uniform-in-time stability of the discrete Motsch-Tadmor model", arXiv:2408.10213,
https://arxiv.org/abs/2408.10213. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_10213/README.md. -/

public import Papers.arxiv_2408_10213.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2408_10213.ContinuousWellPosedness
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Global Well-Posedness, Conservation Laws, and Witnesses for the Continuous Cucker–Smale Model

Global existence and uniqueness (`∃!`) of forward solutions (`t ≥ 0`) to the continuous
Cucker–Smale ODE (`main.tex` lines 64–69, 185–191), uniform
velocity convex-hull bounds, global momentum conservation, global kinetic energy dissipation,
unconditional initial-data corollaries for `\label{B-0-0-1}`, and `\label{B-0-1}`
(`main.tex` lines 216–226), and non-degenerate 2D witnesses (`main.tex` line 73).

## Main declarations

- `csVectorField`, `isContinuousCSSol_iff_phaseSpace`, `isContinuousCSSol_iff_forall`:
  phase-space vector field and solution characterizations for `IsContinuousCSSol`.
- `continuousCS_norm_vel_le`, `existsUnique_continuousCSSol`,
  `existsUnique_continuousCSSol_of_isMTKernel`: convex-hull bound and global well-posedness.
- `cs_momentum_eq_init`, `cs_energy_le_init`, `continuousCS_momentum_deriv_eq_of_init`,
  `continuousCS_momentum_deriv_eq_zero_of_init`, `continuousCS_energy_deriv_eq_of_init`:
  conservation laws and unconditional initial-data corollaries.
- `exists_nondegenerate_continuousCSSol`, `exists_nondegenerate_continuousCSSol_isMTKernel`:
  non-degenerate 2D multi-particle witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_10213

open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### 1. Phase-Space Vector Field and Solution Characterizations -/

section VectorField

variable {N d : ℕ}

/-- Phase-space vector field `f(X, V) = (V, csVelRHS a κ N X V)` of the continuous Cucker–Smale
ODE on `MTPhaseSpace N d`. -/
@[expose] noncomputable def csVectorField (a : ℝ → ℝ) (κ : ℝ) (z : MTPhaseSpace N d) :
    MTPhaseSpace N d :=
  WithLp.toLp 2 (z.snd, csVelRHS a κ N z.fst z.snd)

lemma csVectorField_def (a : ℝ → ℝ) (κ : ℝ) (z : MTPhaseSpace N d) :
    csVectorField a κ z = WithLp.toLp 2 (z.snd, csVelRHS a κ N z.fst z.snd) := rfl

@[simp, grind =]
lemma csVectorField_fst (a : ℝ → ℝ) (κ : ℝ) (z : MTPhaseSpace N d) :
    (csVectorField a κ z).fst = z.snd := rfl

@[simp, grind =]
lemma csVectorField_snd (a : ℝ → ℝ) (κ : ℝ) (z : MTPhaseSpace N d) :
    (csVectorField a κ z).snd = csVelRHS a κ N z.fst z.snd := rfl

/-- Equivalence between `IsContinuousCSSol` and being a forward solution to
`csVectorField a κ` in `MTPhaseSpace N d`. -/
theorem isContinuousCSSol_iff_phaseSpace {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} :
    IsContinuousCSSol a κ X V ↔
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ WithLp.toLp 2 (X s, V s))
          (csVectorField a κ (WithLp.toLp 2 (X t, V t))) (Set.Ici 0) t := by
  let R : ParticleEnsemble N d × ParticleEnsemble N d →L[ℝ] MTPhaseSpace N d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (ParticleEnsemble N d)
      (ParticleEnsemble N d)).symm.toContinuousLinearMap
  exact ⟨fun h t ht ↦ R.hasFDerivAt.comp_hasDerivWithinAt t ((h t ht).1.prodMk (h t ht).2),
    fun h t ht ↦ ⟨(WithLp.fstL 2 ℝ (ParticleEnsemble N d)
        (ParticleEnsemble N d)).hasFDerivAt.comp_hasDerivWithinAt t (h t ht),
      (WithLp.sndL 2 ℝ (ParticleEnsemble N d)
        (ParticleEnsemble N d)).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)⟩⟩

/-- Componentwise derivative characterization of `IsContinuousCSSol`. -/
theorem isContinuousCSSol_iff_forall {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} :
    IsContinuousCSSol a κ X V ↔ ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ X s i) (V t i) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ V s i)
        ((κ / (N : ℝ)) • ∑ j : Fin N, a ‖X t j - X t i‖ • (V t j - V t i)) (Set.Ici 0) t := by
  let I : (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] ParticleEnsemble N d :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
  exact ⟨fun h t ht i ↦
      ⟨(PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))
          i).hasFDerivAt.comp_hasDerivWithinAt t (h t ht).1,
       (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))
          i).hasFDerivAt.comp_hasDerivWithinAt t (h t ht).2⟩,
    fun h t ht ↦ ⟨I.hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_pi.2 fun i ↦ (h t ht i).1),
      I.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.2 fun i ↦ (h t ht i).2)⟩⟩

end VectorField

/-! ### 2. Velocity Convex-Hull Bound and Global Well-Posedness -/

section WellPosedness

private lemma norm_mtPhaseSpace_toLp_le {N d : ℕ} (A B : ParticleEnsemble N d) :
    ‖(WithLp.toLp 2 (A, B) : MTPhaseSpace N d)‖ ≤ ‖A‖ + ‖B‖ := by
  have hsq : ‖(WithLp.toLp 2 (A, B) : MTPhaseSpace N d)‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2
    nlinarith [norm_nonneg A, norm_nonneg B]
  exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg A) (norm_nonneg B))

private lemma norm_pairDiff_sub_le {N d : ℕ} (A B : ParticleEnsemble N d) (i j : Fin N) :
    ‖(A j - B j) - (A i - B i)‖ ≤ 2 * ‖A - B‖ := by
  calc
    ‖(A j - B j) - (A i - B i)‖ ≤ ‖(A - B) j‖ + ‖(A - B) i‖ := by
      simpa only [PiLp.sub_apply] using norm_sub_le ((A - B) j) ((A - B) i)
    _ ≤ ‖A - B‖ + ‖A - B‖ :=
      add_le_add (norm_apply_le_norm (A - B) j) (norm_apply_le_norm (A - B) i)
    _ = 2 * ‖A - B‖ := by ring

private lemma norm_csAvg_sum_le {N d : ℕ} {κ M : ℝ} (hM : 0 ≤ M)
    {g : Fin N → EuclideanSpace ℝ (Fin d)} (hg : ∀ j : Fin N, ‖g j‖ ≤ M) :
    ‖(κ / (N : ℝ)) • ∑ j : Fin N, g j‖ ≤ |κ| * M := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  have hsum : ‖∑ j : Fin N, g j‖ ≤ (N : ℝ) * M :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hg j).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  by_cases hN : (N : ℝ) = 0
  · simp only [hN, div_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) hM
  · exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)

private lemma csVelRHS_smul_vel {N d : ℕ} (a : ℝ → ℝ) (κ c : ℝ) (X V : ParticleEnsemble N d) :
    csVelRHS a κ N X (c • V) = c • csVelRHS a κ N X V := by
  refine PiLp.ext fun i ↦ ?_
  simp only [csVelRHS_apply, PiLp.smul_apply]
  rw [smul_comm c (κ / (N : ℝ))]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_sub, smul_comm]

private lemma norm_csVelRHS_sub_le {N d : ℕ} {a : ℝ → ℝ} {C κ R : ℝ} {L : ℝ≥0}
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r) (hC : 0 ≤ C) (ha_bdd : ∀ r, 0 ≤ r → a r ≤ C)
    (ha_lip : LipschitzOnWith L a (Set.Ici 0))
    {X₁ X₂ V₁ V₂ : ParticleEnsemble N d} (hR : 0 ≤ R) (hV₂ : ‖V₂‖ ≤ R) :
    ‖csVelRHS a κ N X₁ V₁ - csVelRHS a κ N X₂ V₂‖ ≤
      √(N : ℝ) * (2 * |κ| * C * ‖V₁ - V₂‖ + 4 * |κ| * (L : ℝ) * R * ‖X₁ - X₂‖) := by
  set C₁ : ℝ := 2 * |κ| * C
  set C₂ : ℝ := 4 * |κ| * (L : ℝ) * R
  have hcoord : ∀ i : Fin N,
      ‖csVelRHS a κ N X₁ V₁ i - csVelRHS a κ N X₂ V₂ i‖ ≤
        C₁ * ‖V₁ - V₂‖ + C₂ * ‖X₁ - X₂‖ := by
    intro i
    have hsplit : csVelRHS a κ N X₁ V₁ i - csVelRHS a κ N X₂ V₂ i =
        (κ / (N : ℝ)) • ∑ j : Fin N, a ‖X₁ j - X₁ i‖ • ((V₁ j - V₂ j) - (V₁ i - V₂ i)) +
        (κ / (N : ℝ)) • ∑ j : Fin N, (a ‖X₁ j - X₁ i‖ - a ‖X₂ j - X₂ i‖) • (V₂ j - V₂ i) := by
      simp only [csVelRHS_apply]
      rw [← smul_sub, ← Finset.sum_sub_distrib, ← smul_add, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [smul_sub, sub_smul]; abel
    have ht1 :
        ‖(κ / (N : ℝ)) • ∑ j : Fin N, a ‖X₁ j - X₁ i‖ • ((V₁ j - V₂ j) - (V₁ i - V₂ i))‖ ≤
          C₁ * ‖V₁ - V₂‖ := by
      refine (norm_csAvg_sum_le (M := C * (2 * ‖V₁ - V₂‖)) (by positivity) fun j ↦ ?_).trans_eq
        (by simp only [C₁]; ring)
      rw [norm_smul, Real.norm_of_nonneg (ha_nonneg _ (norm_nonneg _))]
      exact mul_le_mul (ha_bdd _ (norm_nonneg _)) (norm_pairDiff_sub_le V₁ V₂ i j)
        (norm_nonneg _) hC
    have ht2 :
        ‖(κ / (N : ℝ)) • ∑ j : Fin N, (a ‖X₁ j - X₁ i‖ - a ‖X₂ j - X₂ i‖) • (V₂ j - V₂ i)‖ ≤
          C₂ * ‖X₁ - X₂‖ := by
      refine (norm_csAvg_sum_le (M := (2 * (L : ℝ) * ‖X₁ - X₂‖) * (2 * R))
        (by positivity) fun j ↦ ?_).trans_eq (by simp only [C₂]; ring)
      rw [norm_smul, Real.norm_eq_abs]
      have hlip := ha_lip.dist_le_mul ‖X₁ j - X₁ i‖ (norm_nonneg _) ‖X₂ j - X₂ i‖ (norm_nonneg _)
      rw [Real.dist_eq, Real.dist_eq] at hlip
      have h1 : ‖(X₁ j - X₁ i) - (X₂ j - X₂ i)‖ ≤ 2 * ‖X₁ - X₂‖ := by
        rw [show (X₁ j - X₁ i) - (X₂ j - X₂ i) = (X₁ j - X₂ j) - (X₁ i - X₂ i) by abel]
        exact norm_pairDiff_sub_le X₁ X₂ i j
      have h2 := (abs_norm_sub_norm_le (X₁ j - X₁ i) (X₂ j - X₂ i)).trans h1
      have ha_diff : |a ‖X₁ j - X₁ i‖ - a ‖X₂ j - X₂ i‖| ≤ 2 * (L : ℝ) * ‖X₁ - X₂‖ := by
        nlinarith [L.coe_nonneg]
      have hV₂_pair : ‖V₂ j - V₂ i‖ ≤ 2 * R :=
        (norm_sub_le _ _).trans (by linarith [norm_apply_le_norm V₂ j, norm_apply_le_norm V₂ i])
      exact mul_le_mul ha_diff hV₂_pair (norm_nonneg _) (by positivity)
    exact (hsplit ▸ norm_add_le _ _).trans (add_le_add ht1 ht2)
  have hsq : ‖csVelRHS a κ N X₁ V₁ - csVelRHS a κ N X₂ V₂‖ ^ 2 ≤
      (√(N : ℝ) * (C₁ * ‖V₁ - V₂‖ + C₂ * ‖X₁ - X₂‖)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact le_of_sq_le_sq hsq (by dsimp [C₁, C₂]; positivity)

private noncomputable def cutoffCSField {N d : ℕ} (a : ℝ → ℝ) (κ R : ℝ)
    (z : MTPhaseSpace N d) : MTPhaseSpace N d :=
  WithLp.toLp 2 (TauCeti.radialRetraction R z.snd,
    csVelRHS a κ N z.fst (TauCeti.radialRetraction R z.snd))

private lemma exists_lipschitzWith_cutoffCSField {N d : ℕ} {a : ℝ → ℝ} {C κ R : ℝ} {L : ℝ≥0}
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r) (hC : 0 ≤ C) (ha_bdd : ∀ r, 0 ≤ r → a r ≤ C)
    (ha_lip : LipschitzOnWith L a (Set.Ici 0)) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffCSField (N := N) (d := d) a κ R) := by
  set K_real : ℝ := 2 + √(N : ℝ) * (4 * |κ| * C + 4 * |κ| * (L : ℝ) * R)
  refine ⟨⟨K_real, by dsimp [K_real]; positivity⟩, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  set w₁ := TauCeti.radialRetraction R z₁.snd
  set w₂ := TauCeti.radialRetraction R z₂.snd
  have hw_lip : ‖w₁ - w₂‖ ≤ 2 * ‖z₁.snd - z₂.snd‖ := by
    simpa only [w₁, w₂, dist_eq_norm, NNReal.coe_ofNat] using
      (TauCeti.lipschitzWith_radialRetraction hR).dist_le_mul z₁.snd z₂.snd
  have hw₂_norm : ‖w₂‖ ≤ R := by
    dsimp [w₂]; rw [TauCeti.norm_radialRetraction hR]; exact min_le_right _ _
  have hfst : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := by
    have hsq : ‖z₁.fst - z₂.fst‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hsnd : ‖z₁.snd - z₂.snd‖ ≤ ‖z₁ - z₂‖ := by
    have hsq : ‖z₁.snd - z₂.snd‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hrhs := norm_csVelRHS_sub_le (κ := κ) ha_nonneg hC ha_bdd ha_lip hR hw₂_norm
    (X₁ := z₁.fst) (X₂ := z₂.fst) (V₁ := w₁)
  have h1 : 2 * |κ| * C * ‖w₁ - w₂‖ ≤ 4 * |κ| * C * ‖z₁ - z₂‖ :=
    (mul_le_mul_of_nonneg_left (hw_lip.trans (mul_le_mul_of_nonneg_left hsnd (by norm_num)))
      (by positivity)).trans_eq (by ring)
  have h2 : 4 * |κ| * (L : ℝ) * R * ‖z₁.fst - z₂.fst‖ ≤ 4 * |κ| * (L : ℝ) * R * ‖z₁ - z₂‖ :=
    mul_le_mul_of_nonneg_left hfst (by positivity)
  calc
    ‖cutoffCSField a κ R z₁ - cutoffCSField a κ R z₂‖
        ≤ ‖w₁ - w₂‖ + ‖csVelRHS a κ N z₁.fst w₁ - csVelRHS a κ N z₂.fst w₂‖ :=
          norm_mtPhaseSpace_toLp_le _ _
    _ ≤ 2 * ‖z₁ - z₂‖ + √(N : ℝ) *
          (4 * |κ| * C * ‖z₁ - z₂‖ + 4 * |κ| * (L : ℝ) * R * ‖z₁ - z₂‖) :=
          add_le_add (hw_lip.trans (mul_le_mul_of_nonneg_left hsnd (by norm_num)))
            (hrhs.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.sqrt_nonneg _)))
    _ = K_real * ‖z₁ - z₂‖ := by simp only [K_real]; ring

private lemma hull_inner_csVelRHS_le {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    (ha : ∀ r, 0 ≤ r → 0 ≤ a r) (hκ : 0 ≤ κ) (X V : ParticleEnsemble N d) {i : Fin N}
    (hmax : ∀ j : Fin N, ‖V j‖ ≤ ‖V i‖) :
    ⟪V i, csVelRHS a κ N X V i⟫ ≤ 0 := by
  rw [csVelRHS_apply, inner_smul_right, inner_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hκ (Nat.cast_nonneg N))
    (Finset.sum_nonpos fun j _ ↦ ?_)
  rw [inner_smul_right]
  refine mul_nonpos_of_nonneg_of_nonpos (ha _ (norm_nonneg _)) ?_
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith [real_inner_le_norm (V i) (V j), hmax j, norm_nonneg (V i)]

private lemma scaled_cs_vel_hull_bound {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    (ha : ∀ r, 0 ≤ r → 0 ≤ a r) (hκ : 0 ≤ κ)
    {X V : ℝ → ParticleEnsemble N d} {scale : ℝ → ℝ}
    (hscale : ∀ t ≥ 0, 0 ≤ scale t)
    (hderiv : ∀ t ≥ 0, ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ V s i) (scale t • csVelRHS a κ N (X t) (V t) i) (Set.Ici 0) t) :
    ∀ t ≥ 0, ∀ i : Fin N,
      ‖V t i‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V 0 j‖) := by
  set M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V 0 j‖)
  intro T hT i
  have hsq_bound : ∀ δ > 0, ‖V T i‖ ^ 2 ≤ M₀ ^ 2 * Real.exp (δ * T) := by
    intro δ hδ
    let F : ℝ × Fin N → ℝ := fun p ↦ ‖V p.1 p.2‖ ^ 2 * Real.exp (-δ * p.1)
    have hVcont : ∀ j : Fin N, ContinuousOn (fun t ↦ V t j) (Set.Icc 0 T) := fun j t ht ↦
      ((hderiv t ht.1 j).continuousWithinAt).mono Icc_subset_Ici_self
    have hFcont : ContinuousOn F (Set.Icc 0 T ×ˢ (Set.univ : Set (Fin N))) := by
      intro p hp
      have hfst : ContinuousWithinAt (fun q : ℝ × Fin N ↦ ‖V q.1 p.2‖ ^ 2)
          (Set.Icc 0 T ×ˢ Set.univ) p :=
        ((hVcont p.2 p.1 hp.1).norm.pow 2).comp continuous_fst.continuousWithinAt fun _ h ↦ h.1
      have hexp : ContinuousWithinAt (fun q : ℝ × Fin N ↦ Real.exp (-δ * q.1))
          (Set.Icc 0 T ×ˢ Set.univ) p :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousWithinAt
      have hopen : Set.univ ×ˢ ({p.2} : Set (Fin N)) ∈ 𝓝[Set.Icc 0 T ×ˢ Set.univ] p :=
        nhdsWithin_le_nhds
          (IsOpen.mem_nhds (isOpen_univ.prod (isOpen_discrete _)) ⟨Set.mem_univ _, rfl⟩)
      refine (hfst.mul hexp).congr_of_eventuallyEq ?_ rfl
      filter_upwards [hopen] with q hq
      have hq2 : q.2 = p.2 := hq.2; simp [F, hq2]
    obtain ⟨⟨t₀, i₀⟩, ht₀_mem, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      ⟨(0, 0), ⟨le_rfl, hT⟩, mem_univ _⟩ hFcont
    have hmax_val : F (t₀, i₀) ≤ M₀ ^ 2 := by
      rcases ht₀_mem.1.1.eq_or_lt with ht₀_zero | ht₀_pos
      · have h0sq : ‖V 0 i₀‖ ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          (Finset.le_sup' (fun j ↦ ‖V 0 j‖) (mem_univ i₀)) 2
        have ht0 : t₀ = 0 := ht₀_zero.symm; subst ht0; simpa [F] using h0sq
      · have hnorm_deriv : HasDerivAt (fun s ↦ ‖V s i₀‖ ^ 2)
            (2 * ⟪V t₀ i₀, scale t₀ • csVelRHS a κ N (X t₀) (V t₀) i₀⟫) t₀ :=
          ((hderiv t₀ ht₀_pos.le i₀).hasDerivAt (Ici_mem_nhds ht₀_pos)).norm_sq
        have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-δ * s))
            ((-δ) * Real.exp (-δ * t₀)) t₀ :=
          (((hasDerivAt_id' t₀).const_mul (-δ)).exp).congr_deriv (by ring)
        have hprod_deriv : HasDerivAt (fun s ↦ F (s, i₀))
            ((2 * ⟪V t₀ i₀, scale t₀ • csVelRHS a κ N (X t₀) (V t₀) i₀⟫ - δ * ‖V t₀ i₀‖ ^ 2) *
              Real.exp (-δ * t₀)) t₀ :=
          (hnorm_deriv.mul hexp_deriv).congr_deriv (by ring)
        have hderiv_nonneg := deriv_nonneg_of_isMaxOn_Icc_of_lt hprod_deriv
          (fun t ht ↦ hmax ⟨ht, mem_univ i₀⟩) ht₀_pos ht₀_mem.1.2
        have hmax_i₀ : ∀ j : Fin N, ‖V t₀ j‖ ≤ ‖V t₀ i₀‖ := fun j ↦ by
          have hj : F (t₀, j) ≤ F (t₀, i₀) := hmax ⟨ht₀_mem.1, mem_univ j⟩
          dsimp [F] at hj
          exact le_of_sq_le_sq ((mul_le_mul_iff_left₀ (Real.exp_pos (-δ * t₀))).mp hj)
            (norm_nonneg _)
        have hinner_nonpos : ⟪V t₀ i₀, scale t₀ • csVelRHS a κ N (X t₀) (V t₀) i₀⟫ ≤ 0 := by
          rw [inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (hscale t₀ ht₀_pos.le)
            (hull_inner_csVelRHS_le ha hκ (X t₀) (V t₀) hmax_i₀)
        have hnorm_zero : ‖V t₀ i₀‖ ^ 2 = 0 := by
          have hle : (2 * ⟪V t₀ i₀, scale t₀ • csVelRHS a κ N (X t₀) (V t₀) i₀⟫ -
              δ * ‖V t₀ i₀‖ ^ 2) * Real.exp (-δ * t₀) ≤
              -δ * ‖V t₀ i₀‖ ^ 2 * Real.exp (-δ * t₀) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          have heq0 : δ * ‖V t₀ i₀‖ ^ 2 * Real.exp (-δ * t₀) = 0 :=
            le_antisymm (by linarith) (by positivity)
          rcases mul_eq_zero.mp heq0 with h1 | h2
          · exact (mul_eq_zero.mp h1).resolve_left hδ.ne'
          · exact absurd h2 (Real.exp_pos _).ne'
        have hF0 : F (t₀, i₀) = 0 := by simp [F, hnorm_zero]
        rw [hF0]; exact sq_nonneg M₀
    have hF_le : F (T, i) ≤ F (t₀, i₀) := hmax ⟨⟨hT, le_rfl⟩, mem_univ i⟩
    have hmul := mul_le_mul_of_nonneg_right (hF_le.trans hmax_val) (Real.exp_pos (δ * T)).le
    have hid : F (T, i) * Real.exp (δ * T) = ‖V T i‖ ^ 2 := by
      simp only [F, mul_assoc, ← Real.exp_add]; norm_num
    rwa [hid] at hmul
  have htend : Tendsto (fun δ : ℝ ↦ M₀ ^ 2 * Real.exp (δ * T)) (𝓝[>] 0) (𝓝 (M₀ ^ 2)) := by
    have h0 : Continuous fun δ : ℝ ↦ M₀ ^ 2 * Real.exp (δ * T) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_sq_le_sq
    (ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hsq_bound δ hδ))
    ((norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖V 0 j‖) (mem_univ (0 : Fin N))))

private lemma norm_ensemble_lt_of_coord_le {N d : ℕ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    {W : ParticleEnsemble N d} (hW : ∀ i : Fin N, ‖W i‖ ≤ M₀) :
    ‖W‖ < √(N : ℝ) * M₀ + 1 := by
  have hsq : ‖W‖ ^ 2 ≤ (√(N : ℝ) * M₀) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hW i) 2).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  linarith [le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hM₀)]

/-- Uniform convex-hull velocity norm bound for global continuous Cucker–Smale solutions:
`‖V t i‖ ≤ max_j ‖V 0 j‖` for all `t ≥ 0` and `i : Fin N`. -/
theorem continuousCS_norm_vel_le {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousCSSol a κ X V)
    (ha : ∀ r, 0 ≤ r → 0 ≤ a r) (hκ : 0 ≤ κ) :
    ∀ t ≥ 0, ∀ i : Fin N,
      ‖V t i‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V 0 j‖) := by
  refine scaled_cs_vel_hull_bound (X := X) (V := V) ha hκ
    (scale := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) fun t ht i ↦ ?_
  simpa only [csVelRHS_apply, one_smul] using (isContinuousCSSol_iff_forall.mp hsol t ht i).2

/-- Global existence and uniqueness (`∃!`) of forward solutions (`t ≥ 0`) to the continuous
Cucker–Smale ODE under non-negativity, boundedness, and
Lipschitz continuity of `a` on `[0, ∞)` and `0 ≤ κ`. -/
theorem existsUnique_continuousCSSol {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r)
    (ha_bdd : ∃ C : ℝ, ∀ r, 0 ≤ r → a r ≤ C)
    (ha_lip : ∃ L : ℝ≥0, LipschitzOnWith L a (Set.Ici 0))
    (hκ : 0 ≤ κ) (X₀ V₀ : ParticleEnsemble N d) :
    ∃ X V : ℝ → ParticleEnsemble N d,
      X 0 = X₀ ∧ V 0 = V₀ ∧ IsContinuousCSSol a κ X V ∧
        ∀ X' V' : ℝ → ParticleEnsemble N d,
          X' 0 = X₀ → V' 0 = V₀ → IsContinuousCSSol a κ X' V' →
            ∀ t ≥ 0, X' t = X t ∧ V' t = V t := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, Subsingleton.elim _ _, Subsingleton.elim _ _, fun t _ ↦ ?_,
      fun _ _ _ _ _ _ _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    rw [show csVelRHS a κ 0 (0 : ParticleEnsemble 0 d) 0 = 0 from Subsingleton.elim _ _]
    exact ⟨hasDerivWithinAt_const t (Set.Ici 0) 0, hasDerivWithinAt_const t (Set.Ici 0) 0⟩
  · have : NeZero N := ⟨hN0⟩
    obtain ⟨C, hC_bdd⟩ := ha_bdd
    obtain ⟨L, hL_lip⟩ := ha_lip
    have hC_nn : 0 ≤ C := (ha_nonneg 0 le_rfl).trans (hC_bdd 0 le_rfl)
    set M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V₀ j‖)
    have hM₀_nonneg : 0 ≤ M₀ :=
      (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖V₀ j‖) (mem_univ (0 : Fin N)))
    set R : ℝ := √(N : ℝ) * M₀ + 1
    obtain ⟨K, hLip⟩ := exists_lipschitzWith_cutoffCSField (N := N) (d := d)
      ha_nonneg hC_nn hC_bdd hL_lip (by positivity : 0 ≤ R)
    let z₀ : MTPhaseSpace N d := WithLp.toLp 2 (X₀, V₀)
    let flow := TauCeti.flowOfLipschitz (cutoffCSField (N := N) (d := d) a κ R) hLip
    let X : ℝ → ParticleEnsemble N d := fun t ↦ (flow t z₀).fst
    let V : ℝ → ParticleEnsemble N d := fun t ↦ (flow t z₀).snd
    let L₁ := WithLp.fstL 2 ℝ (ParticleEnsemble N d) (ParticleEnsemble N d)
    let L₂ := WithLp.sndL 2 ℝ (ParticleEnsemble N d) (ParticleEnsemble N d)
    let P : Fin N → ParticleEnsemble N d →L[ℝ] EuclideanSpace ℝ (Fin d) := fun i ↦
      PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
    let scale : ℝ → ℝ := fun t ↦ if ‖V t‖ = 0 then 1 else min (R / ‖V t‖) 1
    have hV_scaled : ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivWithinAt (fun s ↦ V s i)
          (scale t • csVelRHS a κ N (X t) (V t) i) (Set.Ici 0) t := by
      intro t _ i
      have hz := (TauCeti.hasDerivAt_flowOfLipschitz hLip z₀ t).hasDerivWithinAt (s := Set.Ici 0)
      have hcoord := (P i).hasFDerivAt.comp_hasDerivWithinAt t
        (L₂.hasFDerivAt.comp_hasDerivWithinAt t hz)
      have hretract : TauCeti.radialRetraction R (V t) = scale t • V t := by
        dsimp [scale]
        split_ifs with h0
        · rw [TauCeti.radialRetraction_of_norm_eq_zero h0, norm_eq_zero.mp h0]; simp
        · rw [TauCeti.radialRetraction_def, min_comm]
      have hEq : (cutoffCSField a κ R (flow t z₀)).snd i =
          scale t • csVelRHS a κ N (X t) (V t) i := by
        change csVelRHS a κ N (X t) (TauCeti.radialRetraction R (V t)) i = _
        rw [hretract, csVelRHS_smul_vel]; rfl
      exact hEq ▸ hcoord
    have hV_hull := scaled_cs_vel_hull_bound (X := X) (V := V) ha_nonneg hκ
      (fun t _ ↦ by dsimp [scale]; split_ifs; exacts [zero_le_one, by positivity]) hV_scaled
    have hV₀_eq : V 0 = V₀ := by simp [V, flow, z₀]
    have hX₀_eq : X 0 = X₀ := by simp [X, flow, z₀]
    have hV_norm_lt : ∀ t ≥ 0, ‖V t‖ < R := fun t ht ↦
      norm_ensemble_lt_of_coord_le hM₀_nonneg fun i ↦ by simpa only [hV₀_eq] using hV_hull t ht i
    have hsol : IsContinuousCSSol a κ X V := by
      intro t ht
      have hz := (TauCeti.hasDerivAt_flowOfLipschitz hLip z₀ t).hasDerivWithinAt (s := Set.Ici 0)
      have hret : TauCeti.radialRetraction R (V t) = V t :=
        TauCeti.radialRetraction_of_norm_le (hV_norm_lt t ht).le
      have hx : HasDerivWithinAt X (V t) (Set.Ici 0) t := by
        have h1 := L₁.hasFDerivAt.comp_hasDerivWithinAt t hz
        have hval : L₁ (cutoffCSField a κ R (flow t z₀)) = V t := hret
        rwa [show (L₁ ∘ fun t ↦ flow t z₀) = X from rfl, hval] at h1
      have hv : HasDerivWithinAt V (csVelRHS a κ N (X t) (V t)) (Set.Ici 0) t := by
        have h2 := L₂.hasFDerivAt.comp_hasDerivWithinAt t hz
        have hval : L₂ (cutoffCSField a κ R (flow t z₀)) = csVelRHS a κ N (X t) (V t) := by
          change csVelRHS a κ N (X t) (TauCeti.radialRetraction R (V t)) = _; rw [hret]
        rwa [show (L₂ ∘ fun t ↦ flow t z₀) = V from rfl, hval] at h2
      exact ⟨hx, hv⟩
    refine ⟨X, V, hX₀_eq, hV₀_eq, hsol, fun X' V' hX'0 hV'0 hsol' t ht ↦ ?_⟩
    have hV'_hull := continuousCS_norm_vel_le hsol' ha_nonneg hκ
    have hV'_norm_lt : ∀ τ ≥ 0, ‖V' τ‖ < R := fun τ hτ ↦
      norm_ensemble_lt_of_coord_le hM₀_nonneg fun i ↦ by simpa only [hV'0] using hV'_hull τ hτ i
    let γ' : ℝ → MTPhaseSpace N d := fun τ ↦ WithLp.toLp 2 (X' τ, V' τ)
    have hγ'_curve : IsIntegralCurveOn γ'
        (fun _ z ↦ cutoffCSField (N := N) (d := d) a κ R z) (uIcc 0 t) := by
      intro τ hτ
      rw [uIcc_of_le ht] at hτ
      have hbase := (isContinuousCSSol_iff_phaseSpace.mp hsol') τ hτ.1
      have hret : TauCeti.radialRetraction R (V' τ) = V' τ :=
        TauCeti.radialRetraction_of_norm_le (hV'_norm_lt τ hτ.1).le
      have hvec : csVectorField a κ (γ' τ) = cutoffCSField a κ R (γ' τ) := by
        apply WithLp.ofLp_injective 2
        ext <;> simp [csVectorField_fst, csVectorField_snd, cutoffCSField, γ', hret]
      rw [hvec] at hbase
      exact hbase.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)
    have huniq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hLip hγ'_curve le_rfl
    have hγ'0 : γ' 0 = z₀ := WithLp.ofLp_injective 2 (Prod.ext hX'0 hV'0)
    rw [hγ'0] at huniq
    exact ⟨congrArg WithLp.fst huniq, congrArg WithLp.snd huniq⟩

/-- Global existence and uniqueness (`∃!`) of forward solutions (`t ≥ 0`) to the continuous
Cucker–Smale ODE under `IsMTKernel a c₁ c₂ Lₐ` and `0 ≤ κ`. -/
theorem existsUnique_continuousCSSol_of_isMTKernel {N d : ℕ} {a : ℝ → ℝ} {c₁ c₂ Lₐ κ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 ≤ κ) (X₀ V₀ : ParticleEnsemble N d) :
    ∃ X V : ℝ → ParticleEnsemble N d,
      X 0 = X₀ ∧ V 0 = V₀ ∧ IsContinuousCSSol a κ X V ∧
        ∀ X' V' : ℝ → ParticleEnsemble N d,
          X' 0 = X₀ → V' 0 = V₀ → IsContinuousCSSol a κ X' V' →
            ∀ t ≥ 0, X' t = X t ∧ V' t = V t := by
  refine existsUnique_continuousCSSol
    (fun r hr ↦ ha.c₁_pos.le.trans (ha.bounds r hr).1)
    ⟨c₂, fun r hr ↦ (ha.bounds r hr).2⟩
    ⟨⟨Lₐ, ha.Lₐ_pos.le⟩, LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
    hκ X₀ V₀
  rw [Real.dist_eq, Real.dist_eq]
  exact ha.lipschitz r₁ hr₁ r₂ hr₂

end WellPosedness

/-! ### 3. Global Conservation Laws and Unconditional Initial-Data Corollaries -/

section ConservationAndCorollaries

/-- Global conservation of total momentum along any continuous Cucker–Smale solution on `[0, ∞)`:
`∑ i, V t i = ∑ i, V 0 i` for all `t ≥ 0`. -/
theorem cs_momentum_eq_init {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousCSSol a κ X V) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∑ i : Fin N, V t i = ∑ i : Fin N, V 0 i := fun t ht ↦
  constant_of_has_deriv_right_zero
    (fun _ hs ↦ (cs_momentum_deriv_eq_zero hsol hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun _ hs ↦ (cs_momentum_deriv_eq_zero hsol hs.1).mono (Ici_subset_Ici.mpr hs.1))
    t ⟨ht, le_rfl⟩

/-- Global kinetic energy dissipation along any continuous Cucker–Smale solution on `[0, ∞)` when
`a ≥ 0` on `[0, ∞)` and `0 ≤ κ`: `∑ i, ‖V t i‖ ^ 2 ≤ ∑ i, ‖V 0 i‖ ^ 2` for all `t ≥ 0`. -/
theorem cs_energy_le_init {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    (ha : ∀ r, 0 ≤ r → 0 ≤ a r) (hκ : 0 ≤ κ)
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousCSSol a κ X V) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∑ i : Fin N, ‖V t i‖ ^ 2 ≤ ∑ i : Fin N, ‖V 0 i‖ ^ 2 := by
  have hanti : AntitoneOn (fun s ↦ ∑ i : Fin N, ‖V s i‖ ^ 2) (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs ↦ (cs_energy_deriv_eq hsol hs).continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact ((cs_energy_deriv_eq hsol hs.le).hasDerivAt
          (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [((cs_energy_deriv_eq hsol hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv]
        exact cs_energy_deriv_nonpos ha hκ (X s) (V s))
  exact fun t ht ↦ hanti le_rfl ht ht

/-- Unconditional initial-data corollary for `\label{B-0-0-1}`: existence and uniqueness of the
global continuous Cucker–Smale solution together with the skew-symmetric momentum derivative
identity for all `t ∈ Set.Ici (0 : ℝ)`. -/
theorem continuousCS_momentum_deriv_eq_of_init {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r)
    (ha_bdd : ∃ C : ℝ, ∀ r, 0 ≤ r → a r ≤ C)
    (ha_lip : ∃ L : ℝ≥0, LipschitzOnWith L a (Set.Ici 0))
    (hκ : 0 ≤ κ) (X₀ V₀ : ParticleEnsemble N d) :
    ∃ X V : ℝ → ParticleEnsemble N d,
      X 0 = X₀ ∧ V 0 = V₀ ∧ IsContinuousCSSol a κ X V ∧
        (∀ X' V' : ℝ → ParticleEnsemble N d,
          X' 0 = X₀ → V' 0 = V₀ → IsContinuousCSSol a κ X' V' →
            ∀ t ≥ 0, X' t = X t ∧ V' t = V t) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ ∑ i : Fin N, V s i)
            ((κ / (2 * (N : ℝ))) • ∑ i : Fin N, ∑ j : Fin N,
              (a ‖X t j - X t i‖ - a ‖X t i - X t j‖) • (V t j - V t i))
            (Set.Ici 0) t := by
  obtain ⟨X, V, hX0, hV0, hsol, huniq⟩ :=
    existsUnique_continuousCSSol ha_nonneg ha_bdd ha_lip hκ X₀ V₀
  exact ⟨X, V, hX0, hV0, hsol, huniq, fun t ht ↦ cs_momentum_deriv_eq hsol ht⟩

/-- Unconditional initial-data corollary for `\label{B-0-0-2}`: existence and uniqueness of the
global continuous Cucker–Smale solution together with vanishing momentum derivative and global
momentum conservation `∑ i, V t i = ∑ i, V₀ i` for all `t ∈ Set.Ici (0 : ℝ)`. -/
theorem continuousCS_momentum_deriv_eq_zero_of_init {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r)
    (ha_bdd : ∃ C : ℝ, ∀ r, 0 ≤ r → a r ≤ C)
    (ha_lip : ∃ L : ℝ≥0, LipschitzOnWith L a (Set.Ici 0))
    (hκ : 0 ≤ κ) (X₀ V₀ : ParticleEnsemble N d) :
    ∃ X V : ℝ → ParticleEnsemble N d,
      X 0 = X₀ ∧ V 0 = V₀ ∧ IsContinuousCSSol a κ X V ∧
        (∀ X' V' : ℝ → ParticleEnsemble N d,
          X' 0 = X₀ → V' 0 = V₀ → IsContinuousCSSol a κ X' V' →
            ∀ t ≥ 0, X' t = X t ∧ V' t = V t) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ ∑ i : Fin N, V s i) 0 (Set.Ici 0) t ∧
          ∑ i : Fin N, V t i = ∑ i : Fin N, V₀ i := by
  obtain ⟨X, V, hX0, hV0, hsol, huniq⟩ :=
    existsUnique_continuousCSSol ha_nonneg ha_bdd ha_lip hκ X₀ V₀
  refine ⟨X, V, hX0, hV0, hsol, huniq, fun t ht ↦ ⟨cs_momentum_deriv_eq_zero hsol ht, ?_⟩⟩
  simpa only [hV0] using cs_momentum_eq_init hsol t ht

/-- Unconditional initial-data corollary for `\label{B-0-1}`: existence and uniqueness of the
global continuous Cucker–Smale solution together with the kinetic energy dissipation identity,
non-positivity of the dissipation rate, and global energy decay `∑ i, ‖V t i‖ ^ 2 ≤ ∑ i, ‖V₀ i‖ ^ 2`
for all `t ∈ Set.Ici (0 : ℝ)`. -/
theorem continuousCS_energy_deriv_eq_of_init {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r)
    (ha_bdd : ∃ C : ℝ, ∀ r, 0 ≤ r → a r ≤ C)
    (ha_lip : ∃ L : ℝ≥0, LipschitzOnWith L a (Set.Ici 0))
    (hκ : 0 ≤ κ) (X₀ V₀ : ParticleEnsemble N d) :
    ∃ X V : ℝ → ParticleEnsemble N d,
      X 0 = X₀ ∧ V 0 = V₀ ∧ IsContinuousCSSol a κ X V ∧
        (∀ X' V' : ℝ → ParticleEnsemble N d,
          X' 0 = X₀ → V' 0 = V₀ → IsContinuousCSSol a κ X' V' →
            ∀ t ≥ 0, X' t = X t ∧ V' t = V t) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ ∑ i : Fin N, ‖V s i‖ ^ 2)
            (-(κ / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
              a ‖X t j - X t i‖ * ‖V t j - V t i‖ ^ 2)
            (Set.Ici 0) t ∧
          -(κ / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
            a ‖X t j - X t i‖ * ‖V t j - V t i‖ ^ 2 ≤ 0 ∧
          ∑ i : Fin N, ‖V t i‖ ^ 2 ≤ ∑ i : Fin N, ‖V₀ i‖ ^ 2 := by
  obtain ⟨X, V, hX0, hV0, hsol, huniq⟩ :=
    existsUnique_continuousCSSol ha_nonneg ha_bdd ha_lip hκ X₀ V₀
  refine ⟨X, V, hX0, hV0, hsol, huniq, fun t ht ↦
    ⟨cs_energy_deriv_eq hsol ht, cs_energy_deriv_nonpos ha_nonneg hκ (X t) (V t), ?_⟩⟩
  simpa only [hV0] using cs_energy_le_init ha_nonneg hκ hsol t ht

end ConservationAndCorollaries

/-! ### 4. Concrete Non-Degenerate 2D Witnesses -/

section Witnesses

private lemma rational_kernel_lipschitz (r₁ r₂ : ℝ) :
    |1 / (1 + r₁ ^ 2) - 1 / (1 + r₂ ^ 2)| ≤ |r₁ - r₂| := by
  have hden : 0 < (1 + r₁ ^ 2) * (1 + r₂ ^ 2) := by positivity
  have heq : 1 / (1 + r₁ ^ 2) - 1 / (1 + r₂ ^ 2) =
      (r₂ - r₁) * (r₁ + r₂) / ((1 + r₁ ^ 2) * (1 + r₂ ^ 2)) := by field_simp; ring
  have hsum : |r₁ + r₂| ≤ (1 + r₁ ^ 2) * (1 + r₂ ^ 2) := by
    have hquad : |r₁| + |r₂| ≤ (1 + r₁ ^ 2) * (1 + r₂ ^ 2) := by
      rw [← sq_abs r₁, ← sq_abs r₂]
      nlinarith [sq_nonneg (|r₁| - 1 / 2), sq_nonneg (|r₂| - 1 / 2), sq_nonneg (|r₁| * |r₂|)]
    exact (abs_add_le r₁ r₂).trans hquad
  rw [heq, abs_div, abs_mul, abs_of_pos hden, abs_sub_comm r₂ r₁, mul_div_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hden).mpr hsum)

private lemma rational_kernel_bounds :
    (∀ r : ℝ, 0 < 1 / (1 + r ^ 2) ∧ 1 / (1 + r ^ 2) ≤ 1) ∧
      LipschitzOnWith 1 (fun r : ℝ ↦ 1 / (1 + r ^ 2)) (Set.Ici 0) :=
  ⟨fun r ↦ ⟨by positivity, div_le_one_of_le₀ (by linarith [sq_nonneg r]) (by positivity)⟩,
   LipschitzOnWith.of_dist_le_mul fun r₁ _ r₂ _ ↦ by
     simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using rational_kernel_lipschitz r₁ r₂⟩

private lemma norm_sq_pair2 (x₁ y₁ x₂ y₂ : ℝ) :
    ‖(WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![x₂, y₂]‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma witness2D_nondegenerate {a : ℝ → ℝ} (ha1 : 0 < a 1) :
    let X₀ : ParticleEnsemble 2 2 :=
      WithLp.toLp 2 ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    let V₀ : ParticleEnsemble 2 2 :=
      WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    X₀ 0 ≠ X₀ 1 ∧ V₀ 0 ≠ V₀ 1 ∧
      ∀ X V : ℝ → ParticleEnsemble 2 2, X 0 = X₀ → V 0 = V₀ →
        -(1 / (2 : ℝ)) * ∑ i : Fin 2, ∑ j : Fin 2,
          a ‖X 0 j - X 0 i‖ * ‖V 0 j - V 0 i‖ ^ 2 < 0 := by
  intro X₀ V₀
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun X V hX0 hV0 ↦ ?_⟩
  · have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h; simp [X₀] at this
  · have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h; simp [V₀] at this
  · rw [hX0, hV0, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hX01 : ‖X₀ 1 - X₀ 0‖ = 1 := by
      have hsq : ‖X₀ 1 - X₀ 0‖ ^ 2 = 1 ^ 2 := by dsimp [X₀]; rw [norm_sq_pair2]; norm_num
      exact le_antisymm (le_of_sq_le_sq hsq.le zero_le_one) (le_of_sq_le_sq hsq.ge (norm_nonneg _))
    have hX10 : ‖X₀ 0 - X₀ 1‖ = 1 := by rw [norm_sub_rev, hX01]
    have hV01 : ‖V₀ 1 - V₀ 0‖ ^ 2 = 2 := by dsimp [V₀]; rw [norm_sq_pair2]; norm_num
    have hV10 : ‖V₀ 0 - V₀ 1‖ ^ 2 = 2 := by dsimp [V₀]; rw [norm_sq_pair2]; norm_num
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, add_zero, hX01, hX10, hV01, hV10]
    linarith

/-- Non-degenerate 2D multi-particle witness for the classical Cucker–Smale kernel
`a(r) = 1 / (1 + r ^ 2)` (`main.tex` line 73 with `β = 1`, `N = 2`, `d = 2`, `κ = 1`),
exhibiting global solution existence, distinct initial positions and velocities, global
momentum conservation, and strictly negative initial kinetic energy dissipation rate. -/
theorem exists_nondegenerate_continuousCSSol :
    let a : ℝ → ℝ := fun r ↦ 1 / (1 + r ^ 2)
    let X₀ : ParticleEnsemble 2 2 :=
      WithLp.toLp 2 ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    let V₀ : ParticleEnsemble 2 2 :=
      WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    ∃ X V : ℝ → ParticleEnsemble 2 2,
      X 0 = X₀ ∧ V 0 = V₀ ∧ IsContinuousCSSol a 1 X V ∧
        X₀ 0 ≠ X₀ 1 ∧ V₀ 0 ≠ V₀ 1 ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ∑ i : Fin 2, V t i = ∑ i : Fin 2, V₀ i) ∧
        -(1 / (2 : ℝ)) * ∑ i : Fin 2, ∑ j : Fin 2,
          a ‖X 0 j - X 0 i‖ * ‖V 0 j - V 0 i‖ ^ 2 < 0 := by
  intro a X₀ V₀
  obtain ⟨X, V, hX0, hV0, hsol, -, hmom⟩ := continuousCS_momentum_deriv_eq_zero_of_init
    (fun r _ ↦ (rational_kernel_bounds.1 r).1.le)
    ⟨1, fun r _ ↦ (rational_kernel_bounds.1 r).2⟩
    ⟨1, rational_kernel_bounds.2⟩ zero_le_one X₀ V₀
  obtain ⟨hX_ne, hV_ne, hdiss⟩ := witness2D_nondegenerate (a := a) (by norm_num [a])
  exact ⟨X, V, hX0, hV0, hsol, hX_ne, hV_ne, fun t ht ↦ (hmom t ht).2, hdiss X V hX0 hV0⟩

/-- Non-degenerate 2D multi-particle witness for the lifted rational kernel
`a(r) = 1 + 1 / (1 + r ^ 2)` (`N = 2`, `d = 2`, `κ = 1`), satisfying `IsMTKernel a 1 2 1`
together with global solution existence, distinct initial positions and velocities, global
momentum conservation, and strictly negative initial kinetic energy dissipation rate. -/
theorem exists_nondegenerate_continuousCSSol_isMTKernel :
    let a : ℝ → ℝ := fun r ↦ 1 + 1 / (1 + r ^ 2)
    let X₀ : ParticleEnsemble 2 2 :=
      WithLp.toLp 2 ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    let V₀ : ParticleEnsemble 2 2 :=
      WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    IsMTKernel a 1 2 1 ∧
      ∃ X V : ℝ → ParticleEnsemble 2 2,
        X 0 = X₀ ∧ V 0 = V₀ ∧ IsContinuousCSSol a 1 X V ∧
          X₀ 0 ≠ X₀ 1 ∧ V₀ 0 ≠ V₀ 1 ∧
          (∀ t ∈ Set.Ici (0 : ℝ), ∑ i : Fin 2, V t i = ∑ i : Fin 2, V₀ i) ∧
          -(1 / (2 : ℝ)) * ∑ i : Fin 2, ∑ j : Fin 2,
            a ‖X 0 j - X 0 i‖ * ‖V 0 j - V 0 i‖ ^ 2 < 0 := by
  intro a X₀ V₀
  have ha_mt : IsMTKernel a 1 2 1 := ⟨zero_lt_one, zero_lt_two, zero_lt_one,
    fun r _ ↦ ⟨by dsimp [a]; linarith [(rational_kernel_bounds.1 r).1],
      by dsimp [a]; linarith [(rational_kernel_bounds.1 r).2]⟩,
    fun r₁ _ r₂ _ ↦ by
      dsimp [a]
      rw [show (1 + 1 / (1 + r₁ ^ 2)) - (1 + 1 / (1 + r₂ ^ 2)) =
        1 / (1 + r₁ ^ 2) - 1 / (1 + r₂ ^ 2) by ring, one_mul]
      exact rational_kernel_lipschitz r₁ r₂⟩
  obtain ⟨X, V, hX0, hV0, hsol, -⟩ :=
    existsUnique_continuousCSSol_of_isMTKernel ha_mt zero_le_one X₀ V₀
  obtain ⟨hX_ne, hV_ne, hdiss⟩ := witness2D_nondegenerate (a := a) (by norm_num [a])
  exact ⟨ha_mt, X, V, hX0, hV0, hsol, hX_ne, hV_ne,
    fun t ht ↦ by simpa only [hV0] using cs_momentum_eq_init hsol t ht, hdiss X V hX0 hV0⟩

end Witnesses

end Papers.arxiv_2408_10213
