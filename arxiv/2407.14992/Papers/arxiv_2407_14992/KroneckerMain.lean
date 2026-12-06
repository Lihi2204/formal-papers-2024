module

/- Source paper attribution (adapted work):
   Adapted from: Fatma Kılınç-Karzan and Shengding Sun, "On the strength of Burer's lifted
   convex relaxation to quadratic programming with ball constraints", arXiv:2407.14992 (v1),
   https://arxiv.org/abs/2407.14992v1 (DOI: 10.1007/s10107-025-02278-1). Copyright (c) 2024
   Fatma Kılınç-Karzan and Shengding Sun, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original authors is implied.
-/

public import Papers.arxiv_2407_14992.ExtremeRays

import Papers.arxiv_2407_14992.KroneckerLemmas
import Papers.arxiv_2407_14992.ZhenRLT

/-!
# Domination of Kronecker RLT Inequalities by Burer's Lifted Convex Relaxation

This module completes the proof of the main Kronecker reformulation-linearization technique (RLT)
domination theorems of `arXiv:2407.14992v1` (Sections 3, 3.1, and 3.3). Combining the rank-one ray
analysis of `Defs.lean`, the non-rank-one extreme-ray decomposition of `ExtremeRays.lean`, Klee's
conical Krein–Milman decomposition on salient proper cones, and the Lorentz-to-moment-matrix engine
of `KroneckerLemmas.lean`, we establish that every element of Burer's pairwise relaxation cone
`burerPairCone c r i j` (and hence of Burer's `m`-ball cone `burerCone c r`) satisfies the
homogenized Kronecker RLT linear matrix inequality, and satisfies Anstreicher's affine Kronecker
RLT linear matrix inequality on the normalized relaxation slice `Z_{n+2, n+2} = 1`.

We also formalize an explicit rational counterexample on `Fin 3` (`rankThreeWitnessZ`, where
`Z_{3, 3} = 293 / 73`) showing that the inhomogeneous operator `kroneckerRLT` is not positive
semidefinite on unnormalized rays of `burerConeTwo`, alongside a joint non-vacuity theorem on
`rankThreeWitnessNormalizedZ` (`Z_{3, 3} = 1`) simultaneously inhabiting the hypotheses and
conclusions of both Kronecker and Zhen RLT domination theorems on a rank-`3` extreme ray.

## Main declarations

- `Papers.arxiv_2407_14992.burerCone_pair_eq_burerConeTwo`,
  `Papers.arxiv_2407_14992.isSalient_burerConeTwo`.
- `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLTTwo_of_rank_eq_one`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLTTwo_of_rank_eq_one`: Kronecker RLT positivity
  on rank-one elements of `burerConeTwo`.
- `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLTTwo_of_isExtremeRay_rank_gt_one`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLTTwo_of_isExtremeRay_rank_gt_one`: Kronecker RLT
  positivity on non-rank-one extreme rays of `burerConeTwo`.
- `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLTTwo_of_mem_burerConeTwo`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLTTwo_of_mem_burerConeTwo`: two-ball cone and
  normalized-slice Kronecker RLT domination.
- `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLT_of_mem_burerPairCone`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLT_of_mem_burerPairCone`: pairwise Burer-cone
  domination of Kronecker RLT inequalities.
- `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLT_of_mem_burerCone`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLT_of_mem_burerCone`: full `m`-ball Burer-cone
  domination of Kronecker RLT inequalities.
- `Papers.arxiv_2407_14992.not_posSemidef_kroneckerRLTTwo_rankThreeWitnessZ`,
  `Papers.arxiv_2407_14992.unnormalized_kroneckerRLT_counterexample_rankThreeWitnessZ`,
  `Papers.arxiv_2407_14992.joint_normalized_nonvacuity_rankThreeWitnessNormalizedZ`: unnormalized
  slice counterexample and joint normalized non-vacuity witness on `Fin 3`.

## Source correspondence

Formalizes Section 3, Section 3.1 (rank-one Kronecker consequence), and Section 3.3 of
`main2.4.tex` (`arXiv:2407.14992v1`):
- Proposition 1 (`main2.4.tex:213-215`, Kronecker RLT consequence, Section 3.1 lines 223–224):
  `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLTTwo_of_rank_eq_one`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLTTwo_of_rank_eq_one`.
- Theorem 5 (`main2.4.tex:348-350`):
  `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLTTwo_of_isExtremeRay_rank_gt_one`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLTTwo_of_isExtremeRay_rank_gt_one`.
- Theorem 2 (`main2.4.tex:179-184`):
  `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLTTwo_of_mem_burerConeTwo`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLTTwo_of_mem_burerConeTwo`,
  `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLT_of_mem_burerPairCone`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLT_of_mem_burerPairCone`.
- Theorem 1 (`main2.4.tex:168-170`):
  `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLT_of_mem_burerCone`,
  `Papers.arxiv_2407_14992.posSemidef_kroneckerRLT_of_mem_burerCone`,
  `Papers.arxiv_2407_14992.unnormalized_kroneckerRLT_counterexample_rankThreeWitnessZ`,
  `Papers.arxiv_2407_14992.joint_normalized_nonvacuity_rankThreeWitnessNormalizedZ`.

## Formalization Notes

- Theorems 1, 2, and 5 (`main2.4.tex:168-170, 179-184, 348-350`, homogenizing slice omission):
  Section 2 (`main2.4.tex:111-116`) defines $\mathcal{C}_m$ as a homogeneous cone and Burer's
  relaxation as $\mathcal{C}_m \cap \{Z : Z_{n+2, n+2} = 1\}$. Whereas Theorem 6
  (`main2.4.tex:487-492`) explicitly writes $Z_{n+2, n+2} = 1$, the statements of Theorems 1, 2,
  and 5 write $Z \in \mathcal{C}_m$, $Z \in \mathcal{C}_{\{i, j\}}$, and $\bar{Z}$ spanning an
  extreme ray of $\mathcal{C}_2$ without recording $Z_{n+2, n+2} = 1$. Because
  $\mathcal{K}_{i, j}(X, x)$ is inhomogeneous affine in $(X, x)$, positive conic scaling along an
  extreme ray does not preserve $\mathcal{K}_{i, j}(\pi_X(Z), \pi_x(Z)) \succeq 0$: on the explicit
  rank-`3` extreme-ray witness `Papers.arxiv_2407_14992.rankThreeWitnessZ` (where
  $S = [0, 1] \ne \emptyset$ and $Z_{3, 3} = 293 / 73$),
  $\mathcal{K}_{1, 2}(\pi_X(Z), \pi_x(Z))$ is not positive semidefinite
  (`Papers.arxiv_2407_14992.unnormalized_kroneckerRLT_counterexample_rankThreeWitnessZ`). Both the
  homogenized conic form (`Papers.arxiv_2407_14992.homogKroneckerRLT`) and the normalized slice
  form ($Z_{n+2, n+2} = 1$) hold unconditionally whenever $S \ne \emptyset$.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2407_14992

/-! ### 1. Two-ball cone identification and rank-one Kronecker RLT positivity -/

section RankOneKronecker
variable {n : ℕ}

/-- For two balls `(c₁, r₁)` and `(c₂, r₂)`, Burer's `2`-ball cone
`burerCone ![c₁, c₂] ![r₁, r₂]` coincides with `burerConeTwo c₁ r₁ c₂ r₂`. -/
theorem burerCone_pair_eq_burerConeTwo (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) :
    burerCone ![c₁, c₂] ![r₁, r₂] = burerConeTwo c₁ r₁ c₂ r₂ := by
  rw [burerCone_eq_iInf_burerPairCone (by omega : 2 ≤ 2)]
  ext Z
  simp only [ClosedSubmodule.mem_iInf]
  refine ⟨fun h ↦ ?_, fun hZ i j hij ↦ ?_⟩
  · have h10 := h 1 0 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    rwa [burerPairCone_eq_burerConeTwo, Matrix.cons_val_one, Matrix.cons_val_zero,
      burerConeTwo_symm] at h10
  · fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (by decide)
    · dsimp only
      rw [burerPairCone_eq_burerConeTwo, Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one,
        Matrix.cons_val_zero, burerConeTwo_symm]
      exact hZ
    · exact absurd hij (lt_irrefl _)

/-- `burerConeTwo c₁ r₁ c₂ r₂` is salient (pointed). -/
theorem isSalient_burerConeTwo (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) :
    (burerConeTwo c₁ r₁ c₂ r₂).IsSalient := by
  rw [← burerCone_pair_eq_burerConeTwo]
  exact isSalient_burerCone ![c₁, c₂] ![r₁, r₂]

/-- **Rank-one Kronecker RLT positivity**: if `(ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty`,
`Z ∈ burerConeTwo c₁ r₁ c₂ r₂`, and `Z.toMatrix.rank = 1`, then
`homogKroneckerRLTTwo c₁ r₁ c₂ r₂ Z` is positive semidefinite. -/
theorem posSemidef_homogKroneckerRLTTwo_of_rank_eq_one
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    (hS : (ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z ∈ burerConeTwo c₁ r₁ c₂ r₂) (hrank : Z.toMatrix.rank = 1) :
    (homogKroneckerRLTTwo c₁ r₁ c₂ r₂ Z).PosSemidef := by
  have hZ_psd : Z ∈ ProperCone.psdCone (Fin (n + 2)) :=
    ProperCone.mem_psdCone_iff.mpr (mem_burerConeTwo_iff.mp hZ).1
  obtain ⟨w, hw0, rfl⟩ := (Matrix.SymmFrobenius.rank_eq_one_iff_exists_outerSelf hZ_psd).mp hrank
  have hZ0 : Matrix.SymmFrobenius.outerSelf w ≠ 0 :=
    Matrix.SymmFrobenius.outerSelf_eq_zero_iff.not.mpr hw0
  have hZ_cone : Matrix.SymmFrobenius.outerSelf w ∈ burerCone ![c₁, c₂] ![r₁, r₂] := by
    rwa [burerCone_pair_eq_burerConeTwo]
  let x₀ : ℝ := liftHomog w
  have hw_eta : w = liftVec (liftHead w) (liftQuad w) x₀ := (liftVec_eta w).symm
  have hx₀ : x₀ ≠ 0 := (rank_one_mem_burerCone (by omega : 1 ≤ 2) hw_eta hZ_cone hZ0).2.1
  have hw_homog : x₀⁻¹ • w ∈ homogBallSet ![c₁, c₂] ![r₁, r₂] :=
    inv_smul_mem_homogBallSet_of_rank_one_mem_burerCone (by omega : 1 ≤ 2) hw_eta hZ_cone hZ0
  let y : EuclideanSpace ℝ (Fin n) := liftHead (x₀⁻¹ • w)
  have hy_mem : y ∈ ballConstraintSet ![c₁, c₂] ![r₁, r₂] := by
    rw [← image_liftHead_homogBallSet hS]
    exact ⟨x₀⁻¹ • w, hw_homog, rfl⟩
  have hw'_eq : x₀⁻¹ • w = liftVec y (‖y‖ ^ 2) 1 := by
    obtain ⟨hhom, hquad, -⟩ := mem_homogBallSet_iff.mp hw_homog
    conv_lhs => rw [← liftVec_eta (x₀⁻¹ • w)]
    rw [hhom, mul_one] at hquad
    rw [hhom, ← hquad]
  have hw_rec : w = x₀ • liftVec y (‖y‖ ^ 2) 1 := by
    rw [← hw'_eq, smul_inv_smul₀ hx₀]
  have hout : Matrix.SymmFrobenius.outerSelf w =
      (x₀ ^ 2) • Matrix.SymmFrobenius.outerSelf (liftVec y (‖y‖ ^ 2) 1) := by
    conv_lhs => rw [hw_rec]
    exact Matrix.SymmFrobenius.outerSelf_smul x₀ _
  rw [hout, map_smul, homogKroneckerRLTTwo_outerSelf_liftVec_one]
  have hy₁ : (ballArrow y c₁ r₁).PosSemidef :=
    posSemidef_ballArrow_iff.mpr (by simpa using mem_ballConstraintSet_iff.mp hy_mem 0)
  have hy₂ : (ballArrow y c₂ r₂).PosSemidef :=
    posSemidef_ballArrow_iff.mpr (by simpa using mem_ballConstraintSet_iff.mp hy_mem 1)
  exact (hy₂.kronecker hy₁).smul (sq_nonneg x₀)

/-- Normalized-slice rank-one Kronecker RLT positivity: if
`(ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty`, `Z ∈ burerConeTwo c₁ r₁ c₂ r₂`,
`Z.toMatrix.rank = 1`, and `Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`, then
`kroneckerRLTTwo c₁ r₁ c₂ r₂ (projX Z) (projx Z)` is positive semidefinite. -/
theorem posSemidef_kroneckerRLTTwo_of_rank_eq_one
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    (hS : (ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z ∈ burerConeTwo c₁ r₁ c₂ r₂) (hrank : Z.toMatrix.rank = 1)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    (kroneckerRLTTwo c₁ r₁ c₂ r₂ (projX Z) (projx Z)).PosSemidef := by
  rw [← homogKroneckerRLTTwo_eq_kroneckerRLTTwo c₁ r₁ c₂ r₂ hZ1]
  exact posSemidef_homogKroneckerRLTTwo_of_rank_eq_one hS hZ hrank

end RankOneKronecker

/-! ### 2. Non-rank-one extreme-ray Kronecker RLT positivity -/

section NonRankOneKronecker
variable {n : ℕ}

/-- Homogenized Kronecker RLT positivity on non-rank-one extreme rays: if
`(ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty` and `Z` generates an extreme ray of
`burerConeTwo c₁ r₁ c₂ r₂` with `1 < Z.toMatrix.rank`, then
`homogKroneckerRLTTwo c₁ r₁ c₂ r₂ Z` is positive semidefinite. -/
theorem posSemidef_homogKroneckerRLTTwo_of_isExtremeRay_rank_gt_one
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    (hS : (ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : (burerConeTwo c₁ r₁ c₂ r₂).IsExtremeRay Z) (hrank : 1 < Z.toMatrix.rank) :
    (homogKroneckerRLTTwo c₁ r₁ c₂ r₂ Z).PosSemidef := by
  obtain ⟨x, α, hα_pos, hZ_eq, hx0₁, hx0₂, hxi₁, hfr₂⟩ :=
    non_rank_one_extreme_ray_burerConeTwo hS hZ hrank
  have hr₁ : 0 < r₁ := (norm_nonneg _).trans_lt hx0₁
  have hr₂ : 0 < r₂ := (norm_nonneg _).trans_lt hx0₂
  have hx : ∀ i : Fin Z.toMatrix.rank,
      ‖x i - c₁‖ = r₁ ∨ (‖x i - c₁‖ < r₁ ∧ ‖x i - c₂‖ < r₂) := fun i ↦ by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      exact Or.inr ⟨hx0₁, hx0₂⟩
    · exact Or.inl (hxi₁ i hipos)
  have hL : burerAct n (burerBallVecSingle c₂ r₂)
      (∑ i, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) (‖x i‖ ^ 2) 1)) ∈
        lorentzConeLast n := by
    rw [← hZ_eq]
    have hcl := frontier_subset_closure hfr₂
    rwa [(lorentzConeLast n).isClosed.closure_eq] at hcl
  rw [hZ_eq]
  exact posSemidef_homogKroneckerRLTTwo_of_burerAct_mem hr₁ hr₂ (fun i ↦ (hα_pos i).le) hx hL

/-- **Kronecker RLT positivity on normalized non-rank-one extreme rays**: if
`(ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty` and `Z` generates an extreme ray of
`burerConeTwo c₁ r₁ c₂ r₂` with `1 < Z.toMatrix.rank` and
`Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`, then
`kroneckerRLTTwo c₁ r₁ c₂ r₂ (projX Z) (projx Z)` is positive semidefinite. -/
theorem posSemidef_kroneckerRLTTwo_of_isExtremeRay_rank_gt_one
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    (hS : (ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : (burerConeTwo c₁ r₁ c₂ r₂).IsExtremeRay Z) (hrank : 1 < Z.toMatrix.rank)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    (kroneckerRLTTwo c₁ r₁ c₂ r₂ (projX Z) (projx Z)).PosSemidef := by
  rw [← homogKroneckerRLTTwo_eq_kroneckerRLTTwo c₁ r₁ c₂ r₂ hZ1]
  exact posSemidef_homogKroneckerRLTTwo_of_isExtremeRay_rank_gt_one hS hZ hrank

end NonRankOneKronecker

/-! ### 3. Domination of Kronecker RLT inequalities on `burerConeTwo`, `burerPairCone`, and
`burerCone` -/

section KroneckerDomination

private lemma posSemidef_finset_sum {ι α : Type*} (s : Finset ι)
    (f : ι → Matrix α α ℝ) (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

section TwoBall
variable {n : ℕ}

/-- Homogenized two-ball Kronecker RLT domination: if
`(ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty` and `Z ∈ burerConeTwo c₁ r₁ c₂ r₂`, then
`homogKroneckerRLTTwo c₁ r₁ c₂ r₂ Z` is positive semidefinite. -/
theorem posSemidef_homogKroneckerRLTTwo_of_mem_burerConeTwo
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    (hS : (ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerConeTwo c₁ r₁ c₂ r₂) :
    (homogKroneckerRLTTwo c₁ r₁ c₂ r₂ Z).PosSemidef := by
  obtain ⟨k, -, v, hv_ext, hv_sum⟩ :=
    (isSalient_burerConeTwo c₁ r₁ c₂ r₂).exists_sum_isExtremeRay hZ
  rw [← hv_sum, map_sum]
  refine posSemidef_finset_sum Finset.univ _ fun l _ ↦ ?_
  have hrk_ne : (v l).toMatrix.rank ≠ 0 := fun hrk0 ↦ by
    obtain ⟨hpsd, hQ, -⟩ := mem_burerConeTwo_iff.mp (hv_ext l).mem
    obtain ⟨w, -, -, hsum⟩ := Matrix.SymmFrobenius.exists_fin_rank_sum_outerSelf_inner_eq_zero
      (burerQ n) (v l) (ProperCone.mem_psdCone_iff.mpr hpsd) hQ
    have hempty : IsEmpty (Fin (v l).toMatrix.rank) := by rw [hrk0]; infer_instance
    exact (hv_ext l).ne_zero (hsum.trans (by simp))
  rcases ( by omega : (v l).toMatrix.rank = 1 ∨ 1 < (v l).toMatrix.rank ) with hrk1 | hrk_gt
  · exact posSemidef_homogKroneckerRLTTwo_of_rank_eq_one hS (hv_ext l).mem hrk1
  · exact posSemidef_homogKroneckerRLTTwo_of_isExtremeRay_rank_gt_one hS (hv_ext l) hrk_gt

/-- Normalized-slice two-ball Kronecker RLT domination: if
`(ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty`, `Z ∈ burerConeTwo c₁ r₁ c₂ r₂`, and
`Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`, then
`kroneckerRLTTwo c₁ r₁ c₂ r₂ (projX Z) (projx Z)` is positive semidefinite. -/
theorem posSemidef_kroneckerRLTTwo_of_mem_burerConeTwo
    {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ}
    (hS : (ballConstraintSet ![c₁, c₂] ![r₁, r₂]).Nonempty)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerConeTwo c₁ r₁ c₂ r₂)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    (kroneckerRLTTwo c₁ r₁ c₂ r₂ (projX Z) (projx Z)).PosSemidef := by
  rw [← homogKroneckerRLTTwo_eq_kroneckerRLTTwo c₁ r₁ c₂ r₂ hZ1]
  exact posSemidef_homogKroneckerRLTTwo_of_mem_burerConeTwo hS hZ

end TwoBall

section MultiBall
variable {m n : ℕ}

/-- Homogenized pairwise Kronecker RLT domination: whenever `(ballConstraintSet c r).Nonempty`, for
any indices `i, j : Fin m` and any `Z ∈ burerPairCone c r i j`, the matrix
`homogKroneckerRLT c r i j Z` is positive semidefinite. -/
theorem posSemidef_homogKroneckerRLT_of_mem_burerPairCone
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    (hS : (ballConstraintSet c r).Nonempty) (i j : Fin m)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerPairCone c r i j) :
    (homogKroneckerRLT c r i j Z).PosSemidef := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hS_pair : (ballConstraintSet ![c i, c j] ![r i, r j]).Nonempty :=
    ⟨x₀, mem_ballConstraintSet_iff.mpr fun a ↦ by
      fin_cases a
      · simpa using mem_ballConstraintSet_iff.mp hx₀ i
      · simpa using mem_ballConstraintSet_iff.mp hx₀ j⟩
  rw [homogKroneckerRLT_def]
  rw [burerPairCone_eq_burerConeTwo] at hZ
  exact posSemidef_homogKroneckerRLTTwo_of_mem_burerConeTwo hS_pair hZ

/-- **Pairwise domination of Kronecker RLT inequalities**: whenever
`(ballConstraintSet c r).Nonempty`, for any indices `i, j : Fin m` and any
`Z ∈ burerPairCone c r i j` satisfying `Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`, the
projected Kronecker RLT matrix `kroneckerRLT c r i j (projX Z) (projx Z)` is positive
semidefinite. -/
theorem posSemidef_kroneckerRLT_of_mem_burerPairCone
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    (hS : (ballConstraintSet c r).Nonempty) (i j : Fin m)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerPairCone c r i j)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    (kroneckerRLT c r i j (projX Z) (projx Z)).PosSemidef := by
  rw [← homogKroneckerRLT_eq_kroneckerRLT c r i j hZ1]
  exact posSemidef_homogKroneckerRLT_of_mem_burerPairCone hS i j hZ

/-- Homogenized `m`-ball Kronecker RLT domination: whenever `(ballConstraintSet c r).Nonempty`, for
any `Z ∈ burerCone c r` and all `i, j : Fin m`, `homogKroneckerRLT c r i j Z` is positive
semidefinite. -/
theorem posSemidef_homogKroneckerRLT_of_mem_burerCone
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    (hS : (ballConstraintSet c r).Nonempty)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerCone c r) (i j : Fin m) :
    (homogKroneckerRLT c r i j Z).PosSemidef :=
  posSemidef_homogKroneckerRLT_of_mem_burerPairCone hS i j
    (burerCone_le_burerPairCone c r i j hZ)

/-- **Domination of Kronecker RLT inequalities by Burer's lifted convex relaxation**: whenever
`(ballConstraintSet c r).Nonempty`, for any `Z ∈ burerCone c r` satisfying
`Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1` and all `i, j : Fin m`, the projected Kronecker
RLT matrix `kroneckerRLT c r i j (projX Z) (projx Z)` is positive semidefinite. -/
theorem posSemidef_kroneckerRLT_of_mem_burerCone
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    (hS : (ballConstraintSet c r).Nonempty)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerCone c r)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) (i j : Fin m) :
    (kroneckerRLT c r i j (projX Z) (projx Z)).PosSemidef :=
  posSemidef_kroneckerRLT_of_mem_burerPairCone hS i j
    (burerCone_le_burerPairCone c r i j hZ) hZ1

end MultiBall

end KroneckerDomination

/-! ### 4. Unnormalized slice counterexamples and joint normalized non-vacuity -/

section CounterexampleAndNonVacuity

private lemma projx_rankThreeWitnessZ_zero :
    projx rankThreeWitnessZ 0 = 509 / 146 := by
  rw [rankThreeWitnessZ_def]
  simp only [map_add, map_smul, projx_outerSelf_liftVec, one_smul, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero]
  norm_num

/-- On the unnormalized rank-`3` extreme-ray generator `rankThreeWitnessZ` (whose homogenizing
entry is `293 / 73 ≠ 1`), the inhomogeneous two-ball Kronecker RLT matrix
`kroneckerRLTTwo 0 1 (WithLp.toLp 2 ![1]) 1 (projX rankThreeWitnessZ) (projx rankThreeWitnessZ)`
is not positive semidefinite. -/
theorem not_posSemidef_kroneckerRLTTwo_rankThreeWitnessZ :
    ¬ (kroneckerRLTTwo (0 : EuclideanSpace ℝ (Fin 1)) 1 (WithLp.toLp 2 ![(1 : ℝ)]) 1
      (projX rankThreeWitnessZ) (projx rankThreeWitnessZ)).PosSemidef := by
  intro hK
  let f : Fin 2 → Fin 2 × Fin 2 := fun p ↦ ((0 : Fin 1).castSucc, p)
  have hsub : (ballArrow (projx rankThreeWitnessZ) 0 1).PosSemidef := by
    have hM := hK.submatrix f
    have heq : (kroneckerRLTTwo (0 : EuclideanSpace ℝ (Fin 1)) 1 (WithLp.toLp 2 ![(1 : ℝ)]) 1
        (projX rankThreeWitnessZ) (projx rankThreeWitnessZ)).submatrix f f =
        ballArrow (projx rankThreeWitnessZ) 0 1 := by
      ext p q
      simp only [f, Matrix.submatrix_apply, kroneckerRLTTwo_castSucc_castSucc, ↓reduceIte, one_mul]
    rwa [heq] at hM
  have hnorm : ‖projx rankThreeWitnessZ - 0‖ ≤ 1 := posSemidef_ballArrow_iff.mp hsub
  have hsq : ‖projx rankThreeWitnessZ - 0‖ ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    projx_rankThreeWitnessZ_zero] at hsq
  norm_num at hsq

/-- **Unnormalized slice counterexample**: for `c = ![0, WithLp.toLp 2 ![1]]` and `r = ![1, 1]` on
`Fin 1` (`m = 2`, nonempty ball intersection, distinct indices `0 ≠ 1`), `rankThreeWitnessZ`
generates a rank-`3` extreme ray of `burerConeTwo (c 0) (r 0) (c 1) (r 1)` and belongs to both
`burerCone c r` and `burerPairCone c r 0 1`, and its homogenized Kronecker RLT image is positive
semidefinite, yet `kroneckerRLTTwo (c 0) (r 0) (c 1) (r 1) (projX rankThreeWitnessZ)
(projx rankThreeWitnessZ)` and `kroneckerRLT c r 0 1 (projX rankThreeWitnessZ)
(projx rankThreeWitnessZ)` are not positive semidefinite because its homogenizing entry equals
`293 / 73 ≠ 1`. -/
theorem unnormalized_kroneckerRLT_counterexample_rankThreeWitnessZ :
    let c : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![(0 : EuclideanSpace ℝ (Fin 1)),
      WithLp.toLp 2 ![(1 : ℝ)]]
    let r : Fin 2 → ℝ := ![1, 1]
    (ballConstraintSet c r).Nonempty ∧
      (0 : Fin 2) ≠ 1 ∧
      c 0 ≠ c 1 ∧
      (burerConeTwo (c 0) (r 0) (c 1) (r 1)).IsExtremeRay rankThreeWitnessZ ∧
      rankThreeWitnessZ.toMatrix.rank = 3 ∧
      1 < rankThreeWitnessZ.toMatrix.rank ∧
      rankThreeWitnessZ ∈ burerCone c r ∧
      rankThreeWitnessZ ∈ burerPairCone c r 0 1 ∧
      rankThreeWitnessZ.toMatrix (Fin.natAdd 1 (1 : Fin 2))
        (Fin.natAdd 1 (1 : Fin 2)) = 293 / 73 ∧
      (homogKroneckerRLTTwo (c 0) (r 0) (c 1) (r 1) rankThreeWitnessZ).PosSemidef ∧
      ¬ (kroneckerRLTTwo (c 0) (r 0) (c 1) (r 1)
          (projX rankThreeWitnessZ) (projx rankThreeWitnessZ)).PosSemidef ∧
      ¬ (kroneckerRLT c r 0 1
          (projX rankThreeWitnessZ) (projx rankThreeWitnessZ)).PosSemidef := by
  intro c r
  have hS : (ballConstraintSet c r).Nonempty := nonempty_ballConstraintSet_rankThreeWitness
  have hc_ne : c 0 ≠ c 1 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [c] at h0
  have hext : (burerConeTwo (c 0) (r 0) (c 1) (r 1)).IsExtremeRay rankThreeWitnessZ :=
    isExtremeRay_rankThreeWitnessZ
  have hrk : rankThreeWitnessZ.toMatrix.rank = 3 := rank_toMatrix_rankThreeWitnessZ
  have hmem_cone : rankThreeWitnessZ ∈ burerCone c r := by
    change rankThreeWitnessZ ∈ burerCone ![c 0, c 1] ![r 0, r 1]
    rw [burerCone_pair_eq_burerConeTwo]
    exact hext.mem
  have hmem_pair : rankThreeWitnessZ ∈ burerPairCone c r 0 1 :=
    burerCone_le_burerPairCone c r 0 1 hmem_cone
  have hentry : rankThreeWitnessZ.toMatrix (Fin.natAdd 1 (1 : Fin 2))
      (Fin.natAdd 1 (1 : Fin 2)) = 293 / 73 := by
    rw [rankThreeWitnessZ_def]
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, liftVec_natAdd_one, smul_eq_mul]
    norm_num
  have hhomog : (homogKroneckerRLTTwo (c 0) (r 0) (c 1) (r 1) rankThreeWitnessZ).PosSemidef :=
    posSemidef_homogKroneckerRLTTwo_of_mem_burerConeTwo hS hext.mem
  have hnot_two : ¬ (kroneckerRLTTwo (c 0) (r 0) (c 1) (r 1)
      (projX rankThreeWitnessZ) (projx rankThreeWitnessZ)).PosSemidef :=
    not_posSemidef_kroneckerRLTTwo_rankThreeWitnessZ
  have hnot_rlt : ¬ (kroneckerRLT c r 0 1
      (projX rankThreeWitnessZ) (projx rankThreeWitnessZ)).PosSemidef := by
    rw [kroneckerRLT_def]
    exact hnot_two
  exact ⟨hS, by decide, hc_ne, hext, hrk, by omega, hmem_cone, hmem_pair, hentry, hhomog,
    hnot_two, hnot_rlt⟩

/-- **Joint normalized non-vacuity on `rankThreeWitnessNormalizedZ`**: for
`c = ![0, WithLp.toLp 2 ![1]]` and `r = ![1, 1]` on `Fin 1`, the normalized rank-`3` matrix
`rankThreeWitnessNormalizedZ` simultaneously satisfies `(ballConstraintSet c r).Nonempty`, `0 ≠ 1`,
`c 0 ≠ c 1`, extreme-ray generation of `burerConeTwo (c 0) (r 0) (c 1) (r 1)`, full rank `3 > 1`,
membership in `burerCone c r` and `burerPairCone c r 0 1`, slice normalization `Z_{3, 3} = 1`, a
strict Shor gap `(projX Z).toMatrix ≠ (outerSelf (projx Z)).toMatrix`, and positive
semidefiniteness of both `kroneckerRLT c r i j (projX Z) (projx Z)` and
`zhenMatrix c r i j (projX Z) (projx Z)` for all `i, j : Fin 2`. -/
theorem joint_normalized_nonvacuity_rankThreeWitnessNormalizedZ :
    let c : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![(0 : EuclideanSpace ℝ (Fin 1)),
      WithLp.toLp 2 ![(1 : ℝ)]]
    let r : Fin 2 → ℝ := ![1, 1]
    let Z : Matrix.SymmFrobenius (Fin (1 + 2)) := rankThreeWitnessNormalizedZ
    (ballConstraintSet c r).Nonempty ∧
      (0 : Fin 2) ≠ 1 ∧
      c 0 ≠ c 1 ∧
      (burerConeTwo (c 0) (r 0) (c 1) (r 1)).IsExtremeRay Z ∧
      Z.toMatrix.rank = 3 ∧
      1 < Z.toMatrix.rank ∧
      Z ∈ burerCone c r ∧
      Z ∈ burerPairCone c r 0 1 ∧
      Z.toMatrix (Fin.natAdd 1 (1 : Fin 2)) (Fin.natAdd 1 (1 : Fin 2)) = 1 ∧
      (projX Z).toMatrix ≠ (Matrix.SymmFrobenius.outerSelf (projx Z)).toMatrix ∧
      (kroneckerRLTTwo (c 0) (r 0) (c 1) (r 1) (projX Z) (projx Z)).PosSemidef ∧
      (∀ i j : Fin 2, (kroneckerRLT c r i j (projX Z) (projx Z)).PosSemidef) ∧
      (∀ i j : Fin 2, (zhenMatrix c r i j (projX Z) (projx Z)).PosSemidef) := by
  intro c r Z
  have hS : (ballConstraintSet c r).Nonempty := nonempty_ballConstraintSet_rankThreeWitness
  have hc_ne : c 0 ≠ c 1 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [c] at h0
  have hext : (burerConeTwo (c 0) (r 0) (c 1) (r 1)).IsExtremeRay Z :=
    isExtremeRay_rankThreeWitnessNormalizedZ
  have hrk : Z.toMatrix.rank = 3 := rank_toMatrix_rankThreeWitnessNormalizedZ
  have hmem_cone : Z ∈ burerCone c r := by
    change Z ∈ burerCone ![c 0, c 1] ![r 0, r 1]
    rw [burerCone_pair_eq_burerConeTwo]
    exact hext.mem
  have hmem_pair : Z ∈ burerPairCone c r 0 1 :=
    burerCone_le_burerPairCone c r 0 1 hmem_cone
  have hZ1 : Z.toMatrix (Fin.natAdd 1 (1 : Fin 2)) (Fin.natAdd 1 (1 : Fin 2)) = 1 :=
    toMatrix_rankThreeWitnessNormalizedZ_natAdd_one
  have hgap : (projX Z).toMatrix ≠ (Matrix.SymmFrobenius.outerSelf (projx Z)).toMatrix := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    have hpx : projx Z 0 = 509 / 586 := by
      change projx rankThreeWitnessNormalizedZ 0 = 509 / 586
      rw [rankThreeWitnessNormalizedZ_def, map_smul, PiLp.smul_apply, smul_eq_mul,
        projx_rankThreeWitnessZ_zero]
      norm_num
    have hpX : (projX Z).toMatrix 0 0 = 953 / 1172 := by
      change (projX rankThreeWitnessNormalizedZ).toMatrix 0 0 = 953 / 1172
      rw [rankThreeWitnessNormalizedZ_def, rankThreeWitnessZ_def]
      simp only [map_smul, map_add, Matrix.smul_apply, Matrix.add_apply, projX_outerSelf_liftVec,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.cons_val_zero, smul_eq_mul]
      norm_num
    rw [hpX, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, hpx] at h00
    norm_num at h00
  exact ⟨hS, by decide, hc_ne, hext, hrk, by omega, hmem_cone, hmem_pair, hZ1, hgap,
    posSemidef_kroneckerRLTTwo_of_isExtremeRay_rank_gt_one hS hext (by omega) hZ1,
    posSemidef_kroneckerRLT_of_mem_burerCone hS hmem_cone hZ1,
    posSemidef_zhenMatrix_of_mem_burerCone hmem_cone hZ1⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2407_14992
