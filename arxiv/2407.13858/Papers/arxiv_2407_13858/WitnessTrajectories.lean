module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v1), https://arxiv.org/abs/2407.13858v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Papers.arxiv_2407_13858.Algorithm2QNSCD
public import Papers.arxiv_2407_13858.Convergence2QNSCD
public import Papers.arxiv_2407_13858.Defs
public import Papers.arxiv_2407_13858.EnsembleMetric
public import Papers.arxiv_2407_13858.GeneralConvergence
public import Papers.arxiv_2407_13858.GradEstimator
public import Papers.arxiv_2407_13858.QFIMEstimator
public import Papers.arxiv_2407_13858.SampleComplexity
public import Papers.arxiv_2407_13858.UpdateEquiv

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Full Trajectory-Invariant Witness 1 and Bounded-Basin Escape Witness 2

This module provides concrete trajectory-level non-vacuity and counterexample analyses complementing
`Papers/arxiv_2407_13858/GeneralConvergence.lean` and
`Papers/arxiv_2407_13858/SampleComplexity.lean`:

1. **Witness 1 full trajectory-invariant instantiation (`witness1_general_twoQnscd_convergence`)**:
   instantiates `witness1PQC` (`c = 3`), `witness1Ensemble`, `L(θ) = (1/2) (θ ⬝ᵥ θ)`, `Ls₂ = 500`,
   `β = 2`, `μBar = 8/35`, and the genuinely stochastic unbiased coordinate gradient estimators
   `witness1GradP`, `witness1GradG` with initial point `witness1Theta0 = e_{(0,0)}`. Proves strict
   trajectory invariance of `Ω = {θ | θ ⬝ᵥ θ ≤ 1}` across every step `t : ℕ` and jointly
   discharges `general_twoQnscd_convergence` and `general_twoQnscd_convergence_on`.
2. **Witness 2 bounded-basin trajectory escape (`witness2_badStep_escapes_t1`,
   `witness2_escapes_bounded_basin`)**: proves that for Witness 2 (`witness2PQC`,
   `witness2Ensemble`, `witness2POVM`, `witness2Q`), constant-step single-shot gradient noise
   drives trajectories out of `Ω = {θ | |θ (0,0) + θ (1,0) + θ (2,0)| ≤ π/2}` at `t = 1`
   (`(3/2, 3/2, 0)`, sum `3 > π/2`) for `Ls₂ = 1, β = 2`, and out of every bounded interval
   `|θ (0,0) + θ (1,0) + θ (2,0)| ≤ M ≤ π/2` in finitely many steps with strictly positive
   probability for all `Ls₂ > 0` and `β > 3/2`.

## Source correspondence

- `ArticleFile_npj.tex` lines 4252–4295 (Assumptions 1–2, Theorem 3 `thm:2QNCDconv`)

## Formalization Notes

See `README.md#formalization-notes` (§5): demonstrates that constant-step single-shot gradient
noise escapes bounded basins of `4π`-periodic PQC classification losses (`hΩ` of
`twoQnscd_convergence_on`), whereas Theorem 3 holds non-vacuously on general smooth losses
(`witness1_general_twoQnscd_convergence`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2407_13858

/-! ### 1. Witness 1 Full Trajectory-Invariant Instantiation of General Theorem 3 -/

section Witness1FullInstantiation

/-- Coordinatewise unbiased stochastic gradient distribution (`1/2, 1/2` over `Fin 2`) for
Witness 1. -/
def witness1GradP (_θ : Coord 1 3 → ℝ) (_k : Coord 1 3) (_b : Fin 2) : ℝ := 1 / 2

/-- Coordinatewise unbiased stochastic gradient estimator `Gg θ k b ∈ {0.9 θ k, 1.1 θ k}` for
Witness 1. -/
def witness1GradG (θ : Coord 1 3 → ℝ) (k : Coord 1 3) (b : Fin 2) : ℝ :=
  if b = 0 then (9 / 10 : ℝ) * θ k else (11 / 10 : ℝ) * θ k

/-- Non-optimal initial iterate `θ₀ = e_{(0,0)}` (`L(θ₀) = 1/2 ≠ 0`) for Witness 1. -/
def witness1Theta0 : Coord 1 3 → ℝ := fun k ↦ if k = (0, 0) then 1 else 0

private lemma witness1Theta0_dotProduct : witness1Theta0 ⬝ᵥ witness1Theta0 = 1 := by
  rw [dotProduct, Finset.sum_eq_single (0, 0)]
  · simp [witness1Theta0]
  · intro b _ hb; simp [witness1Theta0, hb]
  · intro hmem; exact absurd (Finset.mem_univ (0, 0)) hmem

private lemma witness1GradP_nonneg (θ : Coord 1 3 → ℝ) (k : Coord 1 3) (b : Fin 2) :
    0 ≤ witness1GradP θ k b := by
  norm_num [witness1GradP]

private lemma witness1GradP_sum (θ : Coord 1 3 → ℝ) (k : Coord 1 3) :
    ∑ b : Fin 2, witness1GradP θ k b = 1 := by
  simp [witness1GradP]

private lemma witness1GradG_unbiased (θ : Coord 1 3 → ℝ) (k : Coord 1 3) :
    ∑ b : Fin 2, witness1GradP θ k b * witness1GradG θ k b = id θ k := by
  simp [Fin.sum_univ_two, witness1GradP, witness1GradG]; ring

private lemma z11Est_le_half (ω : QFIMOutcome) : z11Est ω ≤ 1 / 2 := by
  rcases ω with ⟨_, _, u₁, _, u₂, _⟩
  change (1 - spinVal u₁ * spinVal u₂) / 4 ≤ 1 / 2
  cases u₁ <;> cases u₂ <;> norm_num

private lemma z22Est_le_half (ω : QFIMOutcome) : z22Est ω ≤ 1 / 2 := by
  rcases ω with ⟨v₁, v₂, _, _, _, _⟩
  change (1 - spinVal v₁ * spinVal v₂) / 4 ≤ 1 / 2
  cases v₁ <;> cases v₂ <;> norm_num

private lemma shiftedZSubmat_three_two_le (ω : QFIMOutcome) :
    shiftedZSubmat 3 2 ω ≤ (17 / 12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
    (shiftedZSubmat_isHermitian 3 2 ω), fun x ↦ ?_⟩
  have h11 : shiftedZSubmat 3 2 ω 0 0 ≤ 11 / 12 := by
    have hdef : shiftedZSubmat 3 2 ω 0 0 =
        z11Est ω / (((3 : ℕ) : ℝ) - 1) + 2 - (2 * 2 / (3 : ℕ) : ℝ) * 1 := rfl
    rw [hdef]; norm_num; linarith [z11Est_le_half ω]
  have h22 : shiftedZSubmat 3 2 ω 1 1 ≤ 11 / 12 := by
    have hdef : shiftedZSubmat 3 2 ω 1 1 =
        z22Est ω / (((3 : ℕ) : ℝ) - 1) + 2 - (2 * 2 / (3 : ℕ) : ℝ) * 1 := rfl
    rw [hdef]; norm_num; linarith [z22Est_le_half ω]
  have h12 : |shiftedZSubmat 3 2 ω 0 1| ≤ 1 / 2 := by
    have hdef : shiftedZSubmat 3 2 ω 0 1 = z12Est ω - (2 * 2 / (3 : ℕ) : ℝ) * 0 := rfl
    rw [hdef]; norm_num; exact abs_z12Est_le_half ω
  have hsymm : shiftedZSubmat 3 2 ω 1 0 = shiftedZSubmat 3 2 ω 0 1 :=
    congrFun (congrFun (shiftedZSubmat_isSymm 3 2 ω).eq 0) 1
  have hcross : 2 * shiftedZSubmat 3 2 ω 0 1 * x 0 * x 1 ≤ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
    have h1 : 2 * shiftedZSubmat 3 2 ω 0 1 * x 0 * x 1 ≤
        2 * |shiftedZSubmat 3 2 ω 0 1| * (|x 0| * |x 1|) := by
      have hle : shiftedZSubmat 3 2 ω 0 1 * x 0 * x 1 ≤
          |shiftedZSubmat 3 2 ω 0 1 * x 0 * x 1| := le_abs_self _
      rw [abs_mul, abs_mul] at hle
      linarith
    have h2 : 2 * |shiftedZSubmat 3 2 ω 0 1| * (|x 0| * |x 1|) ≤
        2 * (1 / 2 : ℝ) * (|x 0| * |x 1|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by norm_num))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h3 : |x 0| * |x 1| ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 := by
      nlinarith [sq_abs (x 0), sq_abs (x 1), sq_nonneg (|x 0| - |x 1|)]
    linarith
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
    hsymm]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma inv_shiftedZSubmat_three_two_dotProduct_ge (ω : QFIMOutcome) (x : Fin 2 → ℝ) :
    (12 / 17 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (shiftedZSubmat 3 2 ω)⁻¹ *ᵥ x := by
  have hc : (2 : ℕ) < 3 := by omega
  have hβ : ((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 2)) < (2 : ℝ) := by norm_num
  have hpd := shiftedZSubmat_posDef hc hβ ω
  have hinv_le := hpd.inv_le_inv (shiftedZSubmat_three_two_le ω)
  have hquad := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg x
  have hinv_id : ((17 / 12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (12 / 17 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]; norm_num
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hinv_id, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
  exact hquad

private lemma witness1_dotProduct_mulVec_le_opNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ ^ 2 * (v ⬝ᵥ v) := by
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v)‖ ≤
      ‖M‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 v)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v)‖ ^ 2 ≤
      (‖M‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hlhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v)‖ ^ 2 =
      (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    change ‖M.toEuclideanLin (WithLp.toLp 2 v)‖ ^ 2 = (M *ᵥ v) ⬝ᵥ (M *ᵥ v)
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hrhs : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hlhs, mul_pow, hrhs] at hsq
  exact hsq

private lemma witness1_step_norm_le (θ : Coord 1 3 → ℝ)
    {s : GenStepSample 1 3 (Fin 2) (Fin 2)} (hs : s.1 ≠ s.2.1) :
    let θ' := genQnscdStep witness1GradG 2 (2 / 500) θ s
    θ' ⬝ᵥ θ' ≤ θ ⬝ᵥ θ := by
  intro θ'
  rcases s with ⟨i, j, xs, ω, b₁, b₂⟩
  dsimp only at hs
  let k₁ := (orderedPair i j).1
  let k₂ := (orderedPair i j).2
  have hk_ne : k₁ ≠ k₂ := orderedPair_fst_ne_snd hs
  have hc : 2 < Fintype.card (Coord 1 3) := by decide
  have hcard : Fintype.card (Coord 1 3) = 3 := by decide
  have hβ : (Fintype.card (Coord 1 3) : ℝ) /
      (2 * ((Fintype.card (Coord 1 3) : ℝ) - 2)) < (2 : ℝ) := by
    rw [hcard]; norm_num
  let gi := witness1GradG θ i b₁
  let gj := witness1GradG θ j b₂
  let g := orderedGradVec i j gi gj
  let x : Fin 2 → ℝ := ![θ k₁, θ k₂]
  let Sinv := (shiftedZSubmat 3 2 ω)⁻¹
  let w : Fin 2 → ℝ := Sinv *ᵥ g
  have hup := (twoQnscd_updateVec_equiv hc hβ hs ω gi gj).2.1
  have hθ'_eq : θ' = θ - (1 / 500 : ℝ) • embedVec k₁ k₂ w := by
    rw [show θ' = genQnscdStep witness1GradG 2 (2 / 500) θ (i, j, xs, ω, b₁, b₂) from rfl,
      genQnscdStep_def]
    dsimp only
    rw [hup, hcard]
    simp only [gi, gj, k₁, k₂, w, Sinv, g, smul_smul]
    congr 1; norm_num
  have hg_entries : ∀ (a b : ℝ) (r : Fin 2),
      orderedGradVec i j a b r =
        if r = 0 then (if i.1.1 ≤ j.1.1 then a else b)
        else (if i.1.1 ≤ j.1.1 then b else a) := by
    intro a b r
    have h1 := embedVec_orderedGradVec_eq i j a b
    have hdot0 := congrArg (Pi.single k₁ (1 : ℝ) ⬝ᵥ ·) h1
    have hdot1 := congrArg (Pi.single k₂ (1 : ℝ) ⬝ᵥ ·) h1
    rw [dotProduct_embedVec hk_ne] at hdot0 hdot1
    have hlhs0 : ![(Pi.single k₁ (1 : ℝ) : Coord 1 3 → ℝ) k₁,
          (Pi.single k₁ (1 : ℝ) : Coord 1 3 → ℝ) k₂] ⬝ᵥ orderedGradVec i j a b =
        orderedGradVec i j a b 0 := by
      simp [dotProduct, Fin.sum_univ_two, hk_ne.symm]
    have hlhs1 : ![(Pi.single k₂ (1 : ℝ) : Coord 1 3 → ℝ) k₁,
          (Pi.single k₂ (1 : ℝ) : Coord 1 3 → ℝ) k₂] ⬝ᵥ orderedGradVec i j a b =
        orderedGradVec i j a b 1 := by
      simp [dotProduct, Fin.sum_univ_two, hk_ne]
    rw [hlhs0] at hdot0
    rw [hlhs1] at hdot1
    have hgrad_k1 : Pi.single k₁ (1 : ℝ) ⬝ᵥ (a • Pi.single i (1 : ℝ) + b • Pi.single j 1) =
        if i.1.1 ≤ j.1.1 then a else b := by
      simp only [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
      by_cases hord : i.1.1 ≤ j.1.1
      · have hk1_eq : k₁ = i := by simp [k₁, orderedPair_def, hord]
        rw [hk1_eq]
        simp [hord, hs.symm]
      · have hk1_eq : k₁ = j := by simp [k₁, orderedPair_def, hord]
        rw [hk1_eq]
        simp [hord, hs]
    have hgrad_k2 : Pi.single k₂ (1 : ℝ) ⬝ᵥ (a • Pi.single i (1 : ℝ) + b • Pi.single j 1) =
        if i.1.1 ≤ j.1.1 then b else a := by
      simp only [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
      by_cases hord : i.1.1 ≤ j.1.1
      · have hk2_eq : k₂ = j := by simp [k₂, orderedPair_def, hord]
        rw [hk2_eq]
        simp [hord, hs]
      · have hk2_eq : k₂ = i := by simp [k₂, orderedPair_def, hord]
        rw [hk2_eq]
        simp [hord, hs.symm]
    fin_cases r
    · exact hdot0.trans hgrad_k1
    · exact hdot1.trans hgrad_k2
  have hgi : g 0 = if i.1.1 ≤ j.1.1 then gi else gj := hg_entries gi gj 0
  have hgj : g 1 = if i.1.1 ≤ j.1.1 then gj else gi := hg_entries gi gj 1
  have hx_entries : x 0 = (if i.1.1 ≤ j.1.1 then θ i else θ j) ∧
      x 1 = (if i.1.1 ≤ j.1.1 then θ j else θ i) := by
    by_cases hord : i.1.1 ≤ j.1.1
    · simp [x, k₁, k₂, orderedPair_def, hord]
    · simp [x, k₁, k₂, orderedPair_def, hord]
  have hδ_sq : (g - x) ⬝ᵥ (g - x) ≤ (1 / 100 : ℝ) * (x ⬝ᵥ x) := by
    have hcomp : ∀ r : Fin 2, |g r - x r| = (1 / 10 : ℝ) * |x r| := by
      intro r
      have h0 : |witness1GradG θ i b₁ - θ i| = (1 / 10 : ℝ) * |θ i| := by
        fin_cases b₁ <;>
          simp [witness1GradG,
            show (9 / 10 : ℝ) * θ i - θ i = -(1 / 10 : ℝ) * θ i by ring,
            show (11 / 10 : ℝ) * θ i - θ i = (1 / 10 : ℝ) * θ i by ring, abs_mul]
      have h1 : |witness1GradG θ j b₂ - θ j| = (1 / 10 : ℝ) * |θ j| := by
        fin_cases b₂ <;>
          simp [witness1GradG,
            show (9 / 10 : ℝ) * θ j - θ j = -(1 / 10 : ℝ) * θ j by ring,
            show (11 / 10 : ℝ) * θ j - θ j = (1 / 10 : ℝ) * θ j by ring, abs_mul]
      fin_cases r
      · change |g 0 - x 0| = (1 / 10 : ℝ) * |x 0|
        rw [hgi, hx_entries.1]; split_ifs <;> assumption
      · change |g 1 - x 1| = (1 / 10 : ℝ) * |x 1|
        rw [hgj, hx_entries.2]; split_ifs <;> assumption
    simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_two]
    have h0 : (g 0 - x 0) ^ 2 = (1 / 100 : ℝ) * x 0 ^ 2 := by
      have hsq := congrArg (· ^ 2) (hcomp 0)
      rw [sq_abs, mul_pow, sq_abs] at hsq
      nlinarith
    have h1 : (g 1 - x 1) ^ 2 = (1 / 100 : ℝ) * x 1 ^ 2 := by
      have hsq := congrArg (· ^ 2) (hcomp 1)
      rw [sq_abs, mul_pow, sq_abs] at hsq
      nlinarith
    nlinarith
  have hg_sq : g ⬝ᵥ g ≤ (121 / 100 : ℝ) * (x ⬝ᵥ x) := by
    have hcomp : ∀ r : Fin 2, |g r| ≤ (11 / 10 : ℝ) * |x r| := by
      intro r
      have h0 : |witness1GradG θ i b₁| ≤ (11 / 10 : ℝ) * |θ i| := by
        fin_cases b₁
        · simp only [witness1GradG, Fin.zero_eta, Fin.isValue, ↓reduceIte, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
          nlinarith [abs_nonneg (θ i)]
        · simp only [witness1GradG, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 11 / 10), le_refl]
      have h1 : |witness1GradG θ j b₂| ≤ (11 / 10 : ℝ) * |θ j| := by
        fin_cases b₂
        · simp only [witness1GradG, Fin.zero_eta, Fin.isValue, ↓reduceIte, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
          nlinarith [abs_nonneg (θ j)]
        · simp only [witness1GradG, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 11 / 10), le_refl]
      fin_cases r
      · change |g 0| ≤ (11 / 10 : ℝ) * |x 0|
        rw [hgi, hx_entries.1]; split_ifs <;> assumption
      · change |g 1| ≤ (11 / 10 : ℝ) * |x 1|
        rw [hgj, hx_entries.2]; split_ifs <;> assumption
    simp only [dotProduct, Fin.sum_univ_two]
    have h0 : g 0 ^ 2 ≤ (121 / 100 : ℝ) * x 0 ^ 2 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (hcomp 0) 2
      rw [sq_abs, mul_pow, sq_abs] at hpow
      nlinarith
    have h1 : g 1 ^ 2 ≤ (121 / 100 : ℝ) * x 1 ^ 2 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (hcomp 1) 2
      rw [sq_abs, mul_pow, sq_abs] at hpow
      nlinarith
    nlinarith
  have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (x r)
  have hSinv_op : ∀ v : Fin 2 → ℝ, (Sinv *ᵥ v) ⬝ᵥ (Sinv *ᵥ v) ≤ 36 * (v ⬝ᵥ v) := by
    intro v
    have hc3 : (2 : ℕ) < 3 := by omega
    have hβ3 : ((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 2)) < (2 : ℝ) := by norm_num
    have hbd := dotProduct_inv_mulVec_shiftedZSubmat_le hc3 hβ3 ω v
    have h36 : ((((3 : ℕ) : ℝ) - 2) / ((3 : ℕ) : ℝ) * 2 - 1 / 2)⁻¹ ^ 2 = (36 : ℝ) := by norm_num
    rwa [h36] at hbd
  have hcs_err : (x ⬝ᵥ (Sinv *ᵥ (g - x))) ^ 2 ≤ (36 / 100 : ℝ) * (x ⬝ᵥ x) ^ 2 := by
    have hcs : (x ⬝ᵥ (Sinv *ᵥ (g - x))) ^ 2 ≤
        (x ⬝ᵥ x) * ((Sinv *ᵥ (g - x)) ⬝ᵥ (Sinv *ᵥ (g - x))) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        x (Sinv *ᵥ (g - x))
    have hS1 : (Sinv *ᵥ (g - x)) ⬝ᵥ (Sinv *ᵥ (g - x)) ≤ (36 / 100 : ℝ) * (x ⬝ᵥ x) := by
      calc
        (Sinv *ᵥ (g - x)) ⬝ᵥ (Sinv *ᵥ (g - x)) ≤ 36 * ((g - x) ⬝ᵥ (g - x)) := hSinv_op (g - x)
        _ ≤ 36 * ((1 / 100 : ℝ) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hδ_sq (by norm_num)
        _ = (36 / 100 : ℝ) * (x ⬝ᵥ x) := by ring
    exact hcs.trans ((mul_le_mul_of_nonneg_left hS1 hx_nn).trans_eq (by ring))
  have herr_lb : -(6 / 10 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Sinv *ᵥ (g - x)) := by
    have hsq : (x ⬝ᵥ (Sinv *ᵥ (g - x))) ^ 2 ≤ ((6 / 10 : ℝ) * (x ⬝ᵥ x)) ^ 2 :=
      hcs_err.trans_eq (by ring)
    have h1 := (abs_le_of_sq_le_sq' hsq (by positivity)).1
    linarith
  have hcross_lb : (9 / 85 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ w := by
    have hsplit : x ⬝ᵥ w = x ⬝ᵥ (Sinv *ᵥ x) + x ⬝ᵥ (Sinv *ᵥ (g - x)) := by
      have hg_eq : g = x + (g - x) := by abel
      dsimp only [w]
      conv_lhs => rw [hg_eq, Matrix.mulVec_add, dotProduct_add]
    have hmain := inv_shiftedZSubmat_three_two_dotProduct_ge ω x
    rw [hsplit]
    linarith
  have hw_sq : w ⬝ᵥ w ≤ 44 * (x ⬝ᵥ x) := by
    have h1 := hSinv_op g
    have h2 : 36 * (g ⬝ᵥ g) ≤ 36 * ((121 / 100 : ℝ) * (x ⬝ᵥ x)) :=
      mul_le_mul_of_nonneg_left hg_sq (by norm_num)
    dsimp only [w]
    linarith
  have hdot_w : θ ⬝ᵥ embedVec k₁ k₂ w = x ⬝ᵥ w := by
    rw [dotProduct_embedVec hk_ne]
  have hw_embed_sq : embedVec k₁ k₂ w ⬝ᵥ embedVec k₁ k₂ w = w ⬝ᵥ w :=
    embedVec_dotProduct_embedVec hk_ne w w
  have hnorm_eq : θ' ⬝ᵥ θ' =
      θ ⬝ᵥ θ - (2 / 500 : ℝ) * (θ ⬝ᵥ embedVec k₁ k₂ w) +
        (1 / 250000 : ℝ) * (embedVec k₁ k₂ w ⬝ᵥ embedVec k₁ k₂ w) := by
    rw [hθ'_eq, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm (embedVec k₁ k₂ w) θ]
    ring
  rw [hnorm_eq, hdot_w, hw_embed_sq]
  linarith

private lemma witness1_reachable_norm_le_one :
    ∀ θ ∈ genReachable witness1PQC witness1Ensemble witness1GradP witness1GradG 2 (2 / 500)
        witness1Theta0,
      θ ⬝ᵥ θ ≤ 1 := by
  intro θ hθ
  rw [genReachable_mem_iff] at hθ
  rcases hθ with ⟨t, path, hp, rfl⟩
  induction t with
  | zero =>
    rw [genQnscdPathState_zero, witness1Theta0_dotProduct]
  | succ k ih =>
    rw [genQnscdPathProb_succ] at hp
    have hprev_pos : 0 < genQnscdPathProb witness1PQC witness1Ensemble witness1GradP
        witness1GradG 2 (2 / 500) witness1Theta0 (Fin.init path) := by
      by_contra hle
      push Not at hle
      have h0 : genQnscdPathProb witness1PQC witness1Ensemble witness1GradP
          witness1GradG 2 (2 / 500) witness1Theta0 (Fin.init path) = 0 :=
        le_antisymm hle (genQnscdPathProb_nonneg witness1PQC witness1Ensemble witness1GradP_nonneg
          witness1GradG 2 (2 / 500) witness1Theta0 (Fin.init path))
      rw [h0, zero_mul] at hp
      exact lt_irrefl 0 hp
    have hstep_pos : 0 < genStepSampleProb witness1PQC witness1Ensemble witness1GradP
        (genQnscdPathState witness1GradG 2 (2 / 500) witness1Theta0 (Fin.init path))
        (path (Fin.last k)) := by
      by_contra hle
      push Not at hle
      have h0 : genStepSampleProb witness1PQC witness1Ensemble witness1GradP
          (genQnscdPathState witness1GradG 2 (2 / 500) witness1Theta0 (Fin.init path))
          (path (Fin.last k)) = 0 :=
        le_antisymm hle (genStepSampleProb_nonneg witness1PQC witness1Ensemble
          witness1GradP_nonneg _ _)
      rw [h0, mul_zero] at hp
      exact lt_irrefl 0 hp
    have hne : (path (Fin.last k)).1 ≠ (path (Fin.last k)).2.1 := by
      intro heq
      rcases hlast : path (Fin.last k) with ⟨i, j, xs, ω, b₁, b₂⟩
      rw [hlast] at heq hstep_pos
      dsimp only at heq
      rw [genStepSampleProb_apply] at hstep_pos
      simp [heq] at hstep_pos
    rw [genQnscdPathState_succ]
    exact (witness1_step_norm_le _ hne).trans (ih (Fin.init path) hprev_pos)

/-- **Witness 1 full Theorem 3 instantiation (`witness1_general_twoQnscd_convergence`)**:
with `witness1PQC` (`c = 3`), `witness1Ensemble`, `L(θ) = (1/2) (θ ⬝ᵥ θ)`, `Ls₂ = 500`, `β = 2`,
`μBar = 8/35`, genuinely stochastic unbiased coordinate estimators `witness1GradP`,
`witness1GradG`, and initial iterate `witness1Theta0 = e_{(0,0)}`:
1. All global hypotheses (`2 < c`, `3/2 < β`, `0 < μBar`, global minimum at `0`, non-constant
   initial loss `L(θ₀) = 1/2 ≠ 0`, global `IsPairwiseSmooth 500`, global `SatisfiesRegQGI`,
   unbiased estimators, strictly nontrivial contraction `4 * μBar * β / (c² * Ls₂) < 1`) hold;
2. `Ω = {θ | θ ⬝ᵥ θ ≤ 1}` is **strictly trajectory-invariant** for all steps `t : ℕ` and paths;
3. `0 < αSq` on reachable iterates and `αSq ≤ 144`;
4. Both the global general-loss Theorem 3 (`general_twoQnscd_convergence`) and the basin form
   (`general_twoQnscd_convergence_on`) apply non-vacuously. -/
theorem witness1_general_twoQnscd_convergence :
    let C := witness1PQC
    let E := witness1Ensemble
    let Pg := witness1GradP
    let Gg := witness1GradG
    let β : ℝ := 2
    let Ls₂ : ℝ := 500
    let μBar : ℝ := 8 / 35
    let θ₀ : Coord 1 3 → ℝ := witness1Theta0
    let L : (Coord 1 3 → ℝ) → ℝ := fun θ ↦ (1 / 2 : ℝ) * (θ ⬝ᵥ θ)
    let gradL : (Coord 1 3 → ℝ) → (Coord 1 3 → ℝ) := id
    let Ω : Set (Coord 1 3 → ℝ) := {θ | θ ⬝ᵥ θ ≤ 1}
    let c := Fintype.card (Coord 1 3)
    let η := β / Ls₂
    let αSq := genAlphaSqOn C E Pg Gg β (genReachable C E Pg Gg β η θ₀)
    2 < c ∧ (c : ℝ) / (2 * ((c : ℝ) - 2)) < β ∧ 0 < Ls₂ ∧ 0 < β ∧ 0 < μBar ∧
      4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂) < 1 ∧
      L θ₀ ≠ L 0 ∧
      (∀ θ, L 0 ≤ L θ) ∧
      (∀ θ k, HasDerivAt (fun t : ℝ ↦ L (Function.update θ k t)) (gradL θ k) (θ k)) ∧
      IsPairwiseSmooth Ls₂ L gradL ∧
      SatisfiesRegQGI (pqcEqfi C E) β μBar 0 L gradL ∧
      (∀ (t : ℕ) (path : Fin t → GenStepSample 1 3 (Fin 2) (Fin 2)),
        0 < genQnscdPathProb C E Pg Gg β η θ₀ path →
        genQnscdPathState Gg β η θ₀ path ∈ Ω) ∧
      0 < αSq ∧ αSq ≤ 144 ∧
      (∀ t : ℕ,
        genQnscdExpectation C E Pg Gg β η θ₀ t (fun θ ↦ L θ - L 0) ≤
          (1 - 4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂)) ^ t * (L θ₀ - L 0) +
            αSq * β / (4 * μBar)) ∧
      Filter.limsup
        (fun t : ℕ ↦ genQnscdExpectation C E Pg Gg β η θ₀ t (fun θ ↦ L θ - L 0))
        Filter.atTop ≤ αSq * β / (4 * μBar) := by
  intro C E Pg Gg β Ls₂ μBar θ₀ L gradL Ω c η αSq
  have hw := nonvacuity_general_loss_global_assumptions
  obtain ⟨hc, hβ, _, hβ0, hμ0, _, hmin, _, hDeriv, hSmooth1, hQGI⟩ := hw
  have hc3 : c = 3 := by decide
  have hLθ₀ : L θ₀ = 1 / 2 := by
    dsimp only [L, θ₀]; rw [witness1Theta0_dotProduct]; norm_num
  have hL0 : L 0 = 0 := by simp [L]
  have hSmooth500 : IsPairwiseSmooth Ls₂ L gradL := by
    rw [isPairwiseSmooth_iff]
    refine ⟨by norm_num [Ls₂], fun i j θ αi αj ↦ ?_⟩
    set d : Coord 1 3 → ℝ := αi • Pi.single i 1 + αj • Pi.single j 1
    have h1 := ((isPairwiseSmooth_iff 1 L gradL).mp hSmooth1).2 i j θ αi αj
    dsimp only at h1 ⊢
    have hdd : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (d k)
    nlinarith
  have hReach_mem : ∀ (t : ℕ) (path : Fin t → GenStepSample 1 3 (Fin 2) (Fin 2)),
      0 < genQnscdPathProb C E Pg Gg β η θ₀ path →
      genQnscdPathState Gg β η θ₀ path ∈ Ω := fun t path hp ↦
    witness1_reachable_norm_le_one _ (genReachable_mem C E Pg Gg β η θ₀ t path hp)
  have hMom_bd : ∀ θ ∈ Ω, ∀ i j : Coord 1 3, i ≠ j →
      stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j ≤ 144 := by
    intro θ hθ i j hij
    have hz := stepInvZSqMoment_le C E hc hβ θ i j
    have hz_bd : stepInvZSqMoment C E β θ i j ≤ 36 := by
      have heq : (((((Fintype.card (Coord 1 3) : ℝ) - 2) / (Fintype.card (Coord 1 3) : ℝ)) * 2 -
          1 / 2)⁻¹) ^ 2 = (36 : ℝ) := by
        rw [show Fintype.card (Coord 1 3) = 3 from hc3]; norm_num
      linarith
    have hgrad_bd : genStepGradPairSqMoment Pg Gg θ i j ≤ 4 := by
      have hcoord : ∀ k : Coord 1 3,
          (∑ b : Fin 2, Pg θ k b * (Gg θ k b) ^ 2) ≤ (2 : ℝ) * (θ k) ^ 2 := fun k ↦ by
        simp only [Fin.sum_univ_two, Pg, Gg, witness1GradP, witness1GradG, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        nlinarith [sq_nonneg (θ k)]
      have hsum_ij : genStepGradPairSqMoment Pg Gg θ i j =
          (∑ b₁ : Fin 2, Pg θ i b₁ * (Gg θ i b₁) ^ 2) +
            (∑ b₂ : Fin 2, Pg θ j b₂ * (Gg θ j b₂) ^ 2) := by
        rw [genStepGradPairSqMoment_def]
        simp_rw [mul_add, Finset.sum_add_distrib]
        have ht1 : ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, Pg θ i b₁ * Pg θ j b₂ * (Gg θ i b₁) ^ 2 =
            ∑ b₁ : Fin 2, Pg θ i b₁ * (Gg θ i b₁) ^ 2 := by
          simp_rw [show ∀ b₁ b₂, Pg θ i b₁ * Pg θ j b₂ * (Gg θ i b₁) ^ 2 =
              (Pg θ i b₁ * (Gg θ i b₁) ^ 2) * Pg θ j b₂ from fun _ _ ↦ by ring,
            ← Finset.mul_sum]
          have hsum_j : ∑ b₂ : Fin 2, Pg θ j b₂ = 1 := witness1GradP_sum θ j
          simp_rw [hsum_j, mul_one]
        have ht2 : ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, Pg θ i b₁ * Pg θ j b₂ * (Gg θ j b₂) ^ 2 =
            ∑ b₂ : Fin 2, Pg θ j b₂ * (Gg θ j b₂) ^ 2 := by
          simp_rw [show ∀ b₁ b₂, Pg θ i b₁ * Pg θ j b₂ * (Gg θ j b₂) ^ 2 =
              Pg θ i b₁ * (Pg θ j b₂ * (Gg θ j b₂) ^ 2) from fun _ _ ↦ by ring,
            ← Finset.mul_sum, ← Finset.sum_mul]
          have hsum_i : ∑ b₁ : Fin 2, Pg θ i b₁ = 1 := witness1GradP_sum θ i
          rw [hsum_i, one_mul]
        rw [ht1, ht2]
      have hij_sq : (θ i) ^ 2 + (θ j) ^ 2 ≤ θ ⬝ᵥ θ := by
        have hsum := Finset.sum_le_univ_sum_of_nonneg (f := fun k : Coord 1 3 ↦ θ k * θ k)
          (s := {i, j}) (fun k ↦ mul_self_nonneg (θ k))
        rw [Finset.sum_pair hij] at hsum
        simpa only [dotProduct, sq] using hsum
      have hθ1 : θ ⬝ᵥ θ ≤ 1 := hθ
      linarith [hcoord i, hcoord j]
    have hgnn := genStepGradPairSqMoment_nonneg witness1GradP_nonneg Gg θ i j
    have hznn := stepInvZSqMoment_nonneg C E β θ i j
    nlinarith
  have hBddReach : ∃ B : ℝ, ∀ θ ∈ genReachable C E Pg Gg β η θ₀, ∀ i j : Coord 1 3, i ≠ j →
      stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j ≤ B :=
    ⟨144, fun θ hθ i j hij ↦ hMom_bd θ (by
      rw [genReachable_mem_iff] at hθ
      rcases hθ with ⟨t, path, hp, rfl⟩
      exact hReach_mem t path hp) i j hij⟩
  have hα_pos : 0 < αSq := by
    have hθ₀_reach : θ₀ ∈ genReachable C E Pg Gg β η θ₀ := by
      rw [genReachable_mem_iff]
      exact ⟨0, Fin.elim0, by rw [genQnscdPathProb_zero]; exact zero_lt_one,
        (genQnscdPathState_zero ..).symm⟩
    have hne01 : ((0, 0) : Coord 1 3) ≠ ((1, 0) : Coord 1 3) := by decide
    have hinv_pos : (12 / 17 : ℝ) ^ 2 ≤ stepInvZSqMoment C E β θ₀ (0, 0) (1, 0) := by
      have hω_le : ∀ ω : QFIMOutcome, (12 / 17 : ℝ) ^ 2 ≤ ‖(shiftedZSubmat 3 2 ω)⁻¹‖ ^ 2 := by
        intro ω
        have hs0 := inv_shiftedZSubmat_three_two_dotProduct_ge ω ![1, 0]
        have hdot : (12 / 17 : ℝ) ≤ ![(1 : ℝ), 0] ⬝ᵥ (shiftedZSubmat 3 2 ω)⁻¹ *ᵥ ![1, 0] := by
          simpa [dotProduct] using hs0
        have hle := witness1_dotProduct_mulVec_le_opNorm_sq (shiftedZSubmat 3 2 ω)⁻¹ ![1, 0]
        have h10 : ![(1 : ℝ), 0] ⬝ᵥ ![(1 : ℝ), 0] = 1 := by simp [dotProduct]
        rw [h10, mul_one] at hle
        have hcs : (![(1 : ℝ), 0] ⬝ᵥ (shiftedZSubmat 3 2 ω)⁻¹ *ᵥ ![1, 0]) ^ 2 ≤
            (![(1 : ℝ), 0] ⬝ᵥ ![(1 : ℝ), 0]) *
              (((shiftedZSubmat 3 2 ω)⁻¹ *ᵥ ![1, 0]) ⬝ᵥ ((shiftedZSubmat 3 2 ω)⁻¹ *ᵥ ![1, 0])) := by
          simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (![(1 : ℝ), 0]) ((shiftedZSubmat 3 2 ω)⁻¹ *ᵥ ![1, 0])
        rw [h10, one_mul] at hcs
        have hsq : (12 / 17 : ℝ) ^ 2 ≤
            (![(1 : ℝ), 0] ⬝ᵥ (shiftedZSubmat 3 2 ω)⁻¹ *ᵥ ![1, 0]) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdot 2
        linarith
      rw [stepInvZSqMoment_def]
      calc
        (12 / 17 : ℝ) ^ 2 = ∑ xs : Fin 2 × Fin 2 × Fin 2 × Fin 2, ∑ ω : QFIMOutcome,
            qfimSampleProb C θ₀ E (orderedPair (0, 0) (1, 0)).1
              (orderedPair (0, 0) (1, 0)).2 xs ω * (12 / 17 : ℝ) ^ 2 := by
          simp_rw [← Finset.sum_mul, sum_qfimSampleProb, one_mul]
        _ ≤ ∑ xs : Fin 2 × Fin 2 × Fin 2 × Fin 2, ∑ ω : QFIMOutcome,
            qfimSampleProb C θ₀ E (orderedPair (0, 0) (1, 0)).1
              (orderedPair (0, 0) (1, 0)).2 xs ω * ‖(shiftedZSubmat 3 2 ω)⁻¹‖ ^ 2 := by
          refine Finset.sum_le_sum fun xs _ ↦ Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (hω_le ω) (qfimSampleProb_nonneg C θ₀ E _ _ xs ω)
    have hgrad_pos : 0 < genStepGradPairSqMoment Pg Gg θ₀ (0, 0) (1, 0) := by
      rw [genStepGradPairSqMoment_def]
      simp only [Fin.sum_univ_two, Pg, Gg, witness1GradP, witness1GradG, θ₀, witness1Theta0,
        Fin.isValue]
      norm_num
    have hmul_pos : 0 < stepInvZSqMoment C E β θ₀ (0, 0) (1, 0) *
        genStepGradPairSqMoment Pg Gg θ₀ (0, 0) (1, 0) :=
      mul_pos (lt_of_lt_of_le (by positivity) hinv_pos) hgrad_pos
    exact hmul_pos.trans_le (stepMomentPair_le_genAlphaSqOn C E Pg Gg β hBddReach hθ₀_reach hne01)
  have hα_le : αSq ≤ 144 := by
    have hθ₀_reach : θ₀ ∈ genReachable C E Pg Gg β η θ₀ := by
      rw [genReachable_mem_iff]
      exact ⟨0, Fin.elim0, by rw [genQnscdPathProb_zero]; exact zero_lt_one,
        (genQnscdPathState_zero ..).symm⟩
    exact genAlphaSqOn_le hc C E Pg Gg β hθ₀_reach fun θ hθ i j hij ↦ hMom_bd θ (by
      rw [genReachable_mem_iff] at hθ
      rcases hθ with ⟨t, path, hp, rfl⟩
      exact hReach_mem t path hp) i j hij
  have hconv := general_twoQnscd_convergence hc C E Pg Gg L gradL witness1GradP_nonneg
    witness1GradP_sum witness1GradG_unbiased hβ hμ0 hmin hSmooth500 hQGI hBddReach
  refine ⟨hc, hβ, by norm_num [Ls₂], hβ0, hμ0, ?_, ?_, hmin, hDeriv, hSmooth500, hQGI,
    hReach_mem, hα_pos, hα_le, hconv.1, hconv.2⟩
  · rw [hc3]; norm_num [μBar, β, Ls₂]
  · rw [hLθ₀, hL0]; norm_num

end Witness1FullInstantiation

/-! ### 2. Witness 2 Bounded-Basin Trajectory Escape -/

section Witness2BasinEscape

/-- Concrete `t = 1` escape sample for Witness 2 (`Algorithm2QNSCD.StepSample`): selects distinct
coordinates `(0, 0)` and `(1, 0)`, E-QFIM states `(0, 0, 0, 0)` with outcome
`(true, true, true, true, true, true)` (giving `zSubmatEst = 0` and `shiftedZSubmat = (β/3) I₂`),
and two labeled samples `((0, false), (true, 0))` (giving `g = -1`). -/
def witness2BadStep : StepSample 1 3 (Fin 2) Bool :=
  ((0, 0), (1, 0), (0, 0, 0, 0), (true, true, true, true, true, true),
    ((0, false), (true, 0)), ((0, false), (true, 0)))

private lemma witness2_pauliMat_Y :
    pauliMat .Y = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  have hY : pauliMat .Y = TauCeti.pauli ![0, 1, 0] := rfl
  rw [hY, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma witness2_qubitIdx1_cases (q : QubitIdx 1) :
    q = (fun _ ↦ 0) ∨ q = (fun _ ↦ 1) := by
  have h0 : q 0 = 0 ∨ q 0 = 1 := by rcases q 0 with ⟨v, hv⟩; interval_cases v <;> simp
  rcases h0 with h0 | h0
  · left; funext p; fin_cases p; exact h0
  · right; funext p; fin_cases p; exact h0

private lemma witness2_sum_qubitIdx1 {α : Type*} [AddCommMonoid α] (f : QubitIdx 1 → α) :
    ∑ q : QubitIdx 1, f q = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  have huniv : (Finset.univ : Finset (QubitIdx 1)) = {fun _ ↦ 0, fun _ ↦ 1} := by
    ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact witness2_qubitIdx1_cases q
  rw [huniv, Finset.sum_pair (by decide)]

private lemma witness2_rotY_apply (α : ℝ) :
    singleQubitRot (pauliMat .Y) α =
      !![(Real.cos (α / 2) : ℂ), -(Real.sin (α / 2) : ℂ);
         (Real.sin (α / 2) : ℂ), (Real.cos (α / 2) : ℂ)] := by
  have hrot : singleQubitRot (pauliMat .Y) α =
      (Real.cos (α / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (α / 2) : ℂ)) • pauliMat .Y := rfl
  rw [hrot, witness2_pauliMat_Y]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq]

private lemma witness2_rotY_mul (α β : ℝ) :
    singleQubitRot (pauliMat .Y) β * singleQubitRot (pauliMat .Y) α =
      singleQubitRot (pauliMat .Y) (α + β) := by
  rw [witness2_rotY_apply, witness2_rotY_apply, witness2_rotY_apply]
  have hcos : Real.cos ((α + β) / 2) =
      Real.cos (β / 2) * Real.cos (α / 2) - Real.sin (β / 2) * Real.sin (α / 2) := by
    rw [show (α + β) / 2 = β / 2 + α / 2 by ring, Real.cos_add]
  have hsin : Real.sin ((α + β) / 2) =
      Real.sin (β / 2) * Real.cos (α / 2) + Real.cos (β / 2) * Real.sin (α / 2) := by
    rw [show (α + β) / 2 = β / 2 + α / 2 by ring, Real.sin_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] <;> ring

private lemma witness2_sigmaOp_eq (a : Fin 3) (p : Fin 1) :
    witness2PQC.sigmaOp a p = tensorQubitOps (fun _ ↦ pauliMat .Y) := by
  have hp0 : p = 0 := Fin.eq_zero p
  subst hp0
  change tensorQubitOps (fun q ↦ if q = 0 then pauliMat (witness2PQC.pauli a 0) else 1) = _
  rw [witness2PQC_pauli]
  congr 1; funext q; fin_cases q; simp

private lemma witness2_layerUnitary_eq (a : Fin 3) (θ : Coord 1 3 → ℝ) :
    witness2PQC.layerUnitary a θ =
      tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) (θ (a, 0))) := by
  change witness2PQC.fixedGate a *
      tensorQubitOps (fun p ↦ singleQubitRot (pauliMat (witness2PQC.pauli a p)) (θ (a, p))) = _
  rw [witness2PQC_fixedGate, one_mul]
  congr 1; funext p; fin_cases p; simp [witness2PQC_pauli]

private lemma witness2_layerProd_zero_eq (θ : Coord 1 3 → ℝ) (k : ℕ) (hk : k ≤ 3) :
    witness2PQC.layerProd θ 0 k =
      tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y)
        (if k = 0 then 0 else if k = 1 then θ (0, 0)
         else if k = 2 then θ (0, 0) + θ (1, 0)
         else θ (0, 0) + θ (1, 0) + θ (2, 0))) := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hk3 | rfl
  · have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [witness2PQC.layerProd_of_le θ (le_refl 0), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      ext x y
      simp only [tensorQubitOps_apply, Fin.prod_univ_one, witness2_rotY_apply, zero_div,
        Real.cos_zero, Complex.ofReal_one, Real.sin_zero, Complex.ofReal_zero, neg_zero]
      rcases witness2_qubitIdx1_cases x with rfl | rfl <;>
        rcases witness2_qubitIdx1_cases y with rfl | rfl <;>
        simp [show (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) by decide,
          show (fun _ : Fin 1 ↦ (1 : Fin 2)) ≠ (fun _ ↦ 0) by decide]
    · rw [witness2PQC.layerProd_succ θ (by omega : 0 ≤ 0) (by omega : 0 < 3),
        witness2PQC.layerProd_of_le θ (le_refl 0), mul_one, witness2_layerUnitary_eq]
      rfl
    · rw [witness2PQC.layerProd_succ θ (by omega : 0 ≤ 1) (by omega : 1 < 3),
        witness2PQC.layerProd_succ θ (by omega : 0 ≤ 0) (by omega : 0 < 3),
        witness2PQC.layerProd_of_le θ (le_refl 0), mul_one, witness2_layerUnitary_eq,
        witness2_layerUnitary_eq, tensorQubitOps_mul]
      simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega]
      congr 1; funext _; exact witness2_rotY_mul _ _
  · rw [witness2PQC.layerProd_succ θ (by omega : 0 ≤ 2) (by omega : 2 < 3),
      witness2PQC.layerProd_succ θ (by omega : 0 ≤ 1) (by omega : 1 < 3),
      witness2PQC.layerProd_succ θ (by omega : 0 ≤ 0) (by omega : 0 < 3),
      witness2PQC.layerProd_of_le θ (le_refl 0), mul_one, witness2_layerUnitary_eq,
      witness2_layerUnitary_eq, witness2_layerUnitary_eq, tensorQubitOps_mul, tensorQubitOps_mul]
    simp only [show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega]
    congr 1; funext _
    rw [witness2_rotY_mul, witness2_rotY_mul]
    congr 1

private lemma witness2_singleMeasProb_true (θ : Coord 1 3 → ℝ) (k : Coord 1 3) :
    singleMeasProb witness2PQC θ k ket0OneQubit true = 1 / 2 := by
  let W := witness2PQC.layerProd θ 0 k.1.1
  change (invProjPlus (witness2PQC.sigmaOp k.1 k.2) *
      (W * pureDensity ket0OneQubit * Wᴴ)).trace.re = 1 / 2
  have hsigma : witness2PQC.sigmaOp k.1 k.2 = tensorQubitOps (fun _ ↦ pauliMat .Y) :=
    witness2_sigmaOp_eq k.1 k.2
  have hk3 : k.1.1 ≤ 3 := by omega
  obtain ⟨α, hW_eq⟩ : ∃ α : ℝ, W = tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) α) :=
    ⟨_, witness2_layerProd_zero_eq θ k.1.1 hk3⟩
  let a : ℝ := Real.cos (α / 2)
  let b : ℝ := Real.sin (α / 2)
  have ha : W (fun _ ↦ 0) (fun _ ↦ 0) = (a : ℂ) := by simp [hW_eq, witness2_rotY_apply, a]
  have hb : W (fun _ ↦ 1) (fun _ ↦ 0) = (b : ℂ) := by simp [hW_eq, witness2_rotY_apply, b]
  have hab : a ^ 2 + b ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hquad :
      (invProjPlus (witness2PQC.sigmaOp k.1 k.2) * (W * pureDensity ket0OneQubit * Wᴴ)).trace =
        (1 / 2 : ℂ) := by
    rw [mul_pureDensity_mul_conjTranspose, trace_mul_pureDensity]
    have hmul : W.mulVec ket0OneQubit =
        fun q ↦ if q 0 = 0 then (a : ℂ) else (b : ℂ) := by
      ext q
      rw [Matrix.mulVec, dotProduct, witness2_sum_qubitIdx1]
      rcases witness2_qubitIdx1_cases q with rfl | rfl <;>
        simp [ket0OneQubit_apply, ha, hb]
    have hPdef : invProjPlus (witness2PQC.sigmaOp k.1 k.2) =
        (1 / 2 : ℂ) • (1 + witness2PQC.sigmaOp k.1 k.2) := rfl
    rw [hmul, hPdef, hsigma, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_add, smul_eq_mul]
    simp only [dotProduct, Matrix.mulVec, witness2_sum_qubitIdx1, tensorQubitOps_apply,
      Fin.prod_univ_one, witness2_pauliMat_Y, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add]
    have habC : (a : ℂ) * (a : ℂ) + (b : ℂ) * (b : ℂ) = 1 := by
      exact_mod_cast (by linarith [sq a, sq b] : a * a + b * b = 1)
    linear_combination (1 / 2 : ℂ) * habC
  rw [hquad]
  norm_num

private lemma witness2_seqMeasProb_true_true (θ : Coord 1 3 → ℝ) :
    seqMeasProb witness2PQC θ (0, 0) (1, 0) ket0OneQubit (true, true) = 1 / 2 := by
  have hσ00 : witness2PQC.sigmaOp 0 0 = tensorQubitOps (fun _ ↦ pauliMat .Y) :=
    witness2_sigmaOp_eq 0 0
  have hσ10 : witness2PQC.sigmaOp 1 0 = tensorQubitOps (fun _ ↦ pauliMat .Y) :=
    witness2_sigmaOp_eq 1 0
  have hlayer0 : witness2PQC.layerProd θ 0 (0 : Fin 3).1 = 1 := by
    simpa [Fin.val_zero] using witness2PQC.layerProd_of_le θ (le_refl 0)
  have hlayer01 : witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 =
      tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) (θ (0, 0))) := by
    simpa [Fin.val_zero, Fin.val_one] using
      witness2_layerProd_zero_eq θ 1 (by omega)
  have hp1 : invProb (witness2PQC.sigmaOp 0 0) true
      (witness2PQC.layerProd θ 0 (0 : Fin 3).1 * pureDensity ket0OneQubit *
        (witness2PQC.layerProd θ 0 (0 : Fin 3).1)ᴴ) = 1 / 2 :=
    witness2_singleMeasProb_true θ (0, 0)
  have hcomm : witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 *
        tensorQubitOps (fun _ ↦ pauliMat .Y) =
      tensorQubitOps (fun _ ↦ pauliMat .Y) *
        witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 := by
    rw [hlayer01, tensorQubitOps_mul, tensorQubitOps_mul]
    congr 1; funext _
    rw [witness2_rotY_apply, witness2_pauliMat_Y]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hW_u' : (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1)ᴴ *
      witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').1
        (witness2PQC.layerProd_mem_unitaryGroup θ (0 : Fin 3).1 (1 : Fin 3).1)
  have hP_proj : invProjPlus (witness2PQC.sigmaOp 0 0) * invProjPlus (witness2PQC.sigmaOp 0 0) =
      invProjPlus (witness2PQC.sigmaOp 0 0) :=
    invProjPlus_mul_self (witness2PQC.sigmaOp_mul_self 0 0)
  have hp2 : invProb (witness2PQC.sigmaOp 1 0) true
      (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 *
        invPostState (witness2PQC.sigmaOp 0 0) true
          (witness2PQC.layerProd θ 0 (0 : Fin 3).1 * pureDensity ket0OneQubit *
            (witness2PQC.layerProd θ 0 (0 : Fin 3).1)ᴴ) *
        (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1)ᴴ) = 1 := by
    have hpost_def : invPostState (witness2PQC.sigmaOp 0 0) true
          (witness2PQC.layerProd θ 0 (0 : Fin 3).1 * pureDensity ket0OneQubit *
            (witness2PQC.layerProd θ 0 (0 : Fin 3).1)ᴴ) =
        ((invProb (witness2PQC.sigmaOp 0 0) true
          (witness2PQC.layerProd θ 0 (0 : Fin 3).1 * pureDensity ket0OneQubit *
            (witness2PQC.layerProd θ 0 (0 : Fin 3).1)ᴴ) : ℝ) : ℂ)⁻¹ •
          (invProj (witness2PQC.sigmaOp 0 0) true *
            (witness2PQC.layerProd θ 0 (0 : Fin 3).1 * pureDensity ket0OneQubit *
              (witness2PQC.layerProd θ 0 (0 : Fin 3).1)ᴴ) *
            invProj (witness2PQC.sigmaOp 0 0) true) := rfl
    change (invProjPlus (witness2PQC.sigmaOp 1 0) * _).trace.re = 1
    rw [hpost_def, hp1, hlayer0, one_mul, Matrix.conjTranspose_one, mul_one, hσ10, ← hσ00]
    have hP_comm : witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 *
          invProjPlus (witness2PQC.sigmaOp 0 0) =
        invProjPlus (witness2PQC.sigmaOp 0 0) *
          witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 := by
      have hPdef : invProjPlus (witness2PQC.sigmaOp 0 0) =
          (1 / 2 : ℂ) • (1 + witness2PQC.sigmaOp 0 0) := rfl
      rw [hPdef, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, one_mul,
        hσ00, hcomm]
    have hP_comm_conj : (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1)ᴴ *
          invProjPlus (witness2PQC.sigmaOp 0 0) =
        invProjPlus (witness2PQC.sigmaOp 0 0) *
          (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1)ᴴ := by
      have hc := congrArg Matrix.conjTranspose hP_comm.symm
      simpa only [Matrix.conjTranspose_mul,
        (invProjPlus_isHermitian (witness2PQC.sigmaOp_isHermitian 0 0)).eq] using hc
    have hconj : witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 *
        (((1 / 2 : ℝ) : ℂ)⁻¹ • (invProj (witness2PQC.sigmaOp 0 0) true * pureDensity ket0OneQubit *
          invProj (witness2PQC.sigmaOp 0 0) true)) *
        (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1)ᴴ =
        (2 : ℂ) • (invProjPlus (witness2PQC.sigmaOp 0 0) *
          (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 * pureDensity ket0OneQubit *
            (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1)ᴴ) *
          invProjPlus (witness2PQC.sigmaOp 0 0)) := by
      have hinj : (invProj (witness2PQC.sigmaOp 0 0) true) =
          invProjPlus (witness2PQC.sigmaOp 0 0) := rfl
      rw [hinj]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      congr 1
      · norm_num
      · rw [← Matrix.mul_assoc (witness2PQC.layerProd θ _ _) (invProjPlus _), hP_comm]
        simp only [Matrix.mul_assoc]
        congr 2
        rw [hP_comm_conj]
    rw [hconj, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm (invProjPlus _), Matrix.mul_assoc _ _ (invProjPlus _),
      Matrix.mul_assoc (invProjPlus _), ← Matrix.mul_assoc (invProjPlus _), hP_proj,
      Matrix.trace_mul_comm _ (invProjPlus _), ← Matrix.mul_assoc (invProjPlus _), hP_proj]
    change ((2 : ℂ) * (invProjPlus (witness2PQC.sigmaOp 0 0) *
        (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 * pureDensity ket0OneQubit *
          (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1)ᴴ)).trace).re = 1
    have htr_re : ((invProjPlus (witness2PQC.sigmaOp 0 0) *
        (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 * pureDensity ket0OneQubit *
          (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1)ᴴ)).trace) =
        ((1 / 2 : ℝ) : ℂ) := by
      have hcommP : invProjPlus (witness2PQC.sigmaOp 0 0) *
            witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 =
          witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1 *
            invProjPlus (witness2PQC.sigmaOp 0 0) := hP_comm.symm
      rw [← Matrix.mul_assoc (invProjPlus _), ← Matrix.mul_assoc (invProjPlus _), hcommP,
        Matrix.trace_mul_comm _ (witness2PQC.layerProd θ (0 : Fin 3).1 (1 : Fin 3).1)ᴴ,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW_u', one_mul]
      have hp_eq : (invProjPlus (witness2PQC.sigmaOp 0 0) * pureDensity ket0OneQubit).trace.re =
          1 / 2 := by
        have hraw : (invProjPlus (witness2PQC.sigmaOp 0 0) *
            (witness2PQC.layerProd θ 0 (0 : Fin 3).1 * pureDensity ket0OneQubit *
              (witness2PQC.layerProd θ 0 (0 : Fin 3).1)ᴴ)).trace.re = 1 / 2 := hp1
        rw [hlayer0, one_mul, Matrix.conjTranspose_one, mul_one] at hraw
        exact hraw
      have him : (invProjPlus (witness2PQC.sigmaOp 0 0) * pureDensity ket0OneQubit).trace.im =
          0 := trace_mul_im_eq_zero_of_isHermitian
            (invProjPlus_isHermitian (witness2PQC.sigmaOp_isHermitian 0 0))
            (pureDensity_isHermitian _)
      exact Complex.ext (by simpa using hp_eq) (by simpa using him)
    rw [htr_re]; norm_num
  exact (congrArg₂ (· * ·) hp1 hp2).trans (mul_one _)

private lemma witness2_qfimSampleProb_bad_pos (θ : Coord 1 3 → ℝ)
    (ω : QFIMOutcome) (hω₁ : ω.1 = true ∧ ω.2.1 = true)
    (hω₂ : ω.2.2.1 = true ∧ ω.2.2.2.1 = true)
    (hω₃ : ω.2.2.2.2.1 = true ∧ ω.2.2.2.2.2 = true) :
    0 < qfimSampleProb witness2PQC θ witness2Ensemble (0, 0) (1, 0) (0, 0, 0, 0) ω := by
  rcases ω with ⟨v₁, v₂, u₁, w₁, u₂, w₂⟩
  dsimp only at hω₁ hω₂ hω₃
  rcases hω₁ with ⟨rfl, rfl⟩
  rcases hω₂ with ⟨rfl, rfl⟩
  rcases hω₃ with ⟨rfl, rfl⟩
  change 0 < (witness2Ensemble.prob 0 *
      singleMeasProb witness2PQC θ (1, 0) (witness2Ensemble.state 0) true) *
    (witness2Ensemble.prob 0 *
      singleMeasProb witness2PQC θ (1, 0) (witness2Ensemble.state 0) true) *
    (witness2Ensemble.prob 0 *
      seqMeasProb witness2PQC θ (0, 0) (1, 0) (witness2Ensemble.state 0) (true, true)) *
    (witness2Ensemble.prob 0 *
      seqMeasProb witness2PQC θ (0, 0) (1, 0) (witness2Ensemble.state 0) (true, true))
  simp only [witness2Ensemble_prob_zero, witness2Ensemble_state_zero,
    witness2_singleMeasProb_true θ (1, 0), witness2_seqMeasProb_true_true θ]
  norm_num

private lemma witness2_shifted_layerProd (θ : Coord 1 3 → ℝ) (a : Fin 3) :
    witness2PQC.layerProd θ a.1 3 *
      NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • witness2PQC.sigmaOp a 0) *
      witness2PQC.layerProd θ 0 a.1 =
      tensorQubitOps (fun _ ↦
        singleQubitRot (pauliMat .Y) (θ (0, 0) + θ (1, 0) + θ (2, 0) - Real.pi / 2)) := by
  have hrot_exp : NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
      witness2PQC.sigmaOp a 0) =
      tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) (-(Real.pi / 2))) := by
    have hsq : witness2PQC.sigmaOp a 0 * witness2PQC.sigmaOp a 0 = 1 :=
      witness2PQC.sigmaOp_mul_self a 0
    rw [exp_I_smul_of_sq_eq_one hsq (Real.pi / 4), witness2_sigmaOp_eq a 0]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tensorQubitOps_apply,
      Fin.prod_univ_one, Matrix.one_apply]
    have hcos4 : (Real.cos (Real.pi / 4) : ℂ) = (Real.sqrt 2 / 2 : ℝ) := by
      rw [Real.cos_pi_div_four]
    have hsin4 : (Real.sin (Real.pi / 4) : ℂ) = (Real.sqrt 2 / 2 : ℝ) := by
      rw [Real.sin_pi_div_four]
    have hcos_neg : (Real.cos (-(Real.pi / 2) / 2) : ℂ) = (Real.sqrt 2 / 2 : ℝ) := by
      rw [neg_div, Real.cos_neg, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hsin_neg : (Real.sin (-(Real.pi / 2) / 2) : ℂ) = -(Real.sqrt 2 / 2 : ℝ) := by
      rw [neg_div, Real.sin_neg, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
      push_cast; ring
    rw [witness2_rotY_apply, hcos_neg, hsin_neg]
    rcases witness2_qubitIdx1_cases x with rfl | rfl <;>
      rcases witness2_qubitIdx1_cases y with rfl | rfl
    · simp [witness2_pauliMat_Y]
    · simp only [witness2_pauliMat_Y, hcos4, hsin4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte,
        show (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) by decide,
        Complex.ofReal_div, Complex.ofReal_ofNat, mul_zero, mul_neg, zero_add, neg_neg]
      ring_nf; simp [Complex.I_sq]; ring
    · simp only [witness2_pauliMat_Y, hcos4, hsin4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte,
        show (fun _ : Fin 1 ↦ (1 : Fin 2)) ≠ (fun _ ↦ 0) by decide,
        Complex.ofReal_div, Complex.ofReal_ofNat, mul_zero, zero_add]
      ring_nf; simp [Complex.I_sq]; ring
    · simp [witness2_pauliMat_Y]
  have hlo : witness2PQC.layerProd θ 0 a.1 =
      tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y)
        (if a.1 = 0 then 0 else if a.1 = 1 then θ (0, 0) else θ (0, 0) + θ (1, 0))) := by
    have h3 : a.1 ≤ 3 := le_of_lt a.2
    have hraw := witness2_layerProd_zero_eq θ a.1 h3
    by_cases h0 : a.1 = 0
    · simp only [h0, ↓reduceIte] at hraw ⊢; exact hraw
    · by_cases h1 : a.1 = 1
      · simp only [h1, ↓reduceIte] at hraw ⊢; exact hraw
      · have h2 : a.1 = 2 := by omega
        simp only [h2, ↓reduceIte] at hraw ⊢; exact hraw
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  rcases ha_cases with rfl | rfl | rfl
  · have ha0 : witness2PQC.layerProd θ (0 : Fin 3).1 0 = 1 :=
      witness2PQC.layerProd_of_le θ (le_refl 0)
    change witness2PQC.layerProd θ 0 3 *
        NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • witness2PQC.sigmaOp 0 0) *
        witness2PQC.layerProd θ (0 : Fin 3).1 0 = _
    rw [ha0, mul_one, hrot_exp, witness2_layerProd_zero_eq θ 3 (le_refl 3), tensorQubitOps_mul]
    simp only [show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega]
    congr 1; funext _; rw [witness2_rotY_mul]; congr 1; ring
  · have hhi : witness2PQC.layerProd θ (1 : Fin 3).1 3 =
        tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) (θ (1, 0) + θ (2, 0))) := by
      change witness2PQC.layerProd θ 1 (2 + 1) = _
      rw [witness2PQC.layerProd_succ θ (by omega : 1 ≤ 2) (by omega : 2 < 3),
        witness2PQC.layerProd_succ θ (by omega : 1 ≤ 1) (by omega : 1 < 3),
        witness2PQC.layerProd_of_le θ (le_refl 1), mul_one,
        witness2_layerUnitary_eq, witness2_layerUnitary_eq, tensorQubitOps_mul]
      congr 1; funext _; rw [witness2_rotY_mul]
      rfl
    rw [hhi, hrot_exp, hlo, tensorQubitOps_mul, tensorQubitOps_mul]
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
    congr 1; funext _; rw [witness2_rotY_mul, witness2_rotY_mul]; congr 1; ring
  · have hhi : witness2PQC.layerProd θ (2 : Fin 3).1 3 =
        tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) (θ (2, 0))) := by
      change witness2PQC.layerProd θ 2 (2 + 1) = _
      rw [witness2PQC.layerProd_succ θ (by omega : 2 ≤ 2) (by omega : 2 < 3),
        witness2PQC.layerProd_of_le θ (le_refl 2), mul_one, witness2_layerUnitary_eq]
      rfl
    rw [hhi, hrot_exp, hlo, tensorQubitOps_mul, tensorQubitOps_mul]
    simp only [show (2 : Fin 3).1 = 2 from rfl, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte,
      show (2 : ℕ) ≠ 1 by omega]
    congr 1; funext _; rw [witness2_rotY_mul, witness2_rotY_mul]; congr 1; ring

private lemma witness2_shifted_rotY_mulVec (α : ℝ) :
    (tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) α)).mulVec ket0OneQubit =
      fun q ↦ if q 0 = 0 then (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ) := by
  ext q
  rw [Matrix.mulVec, dotProduct, witness2_sum_qubitIdx1]
  rcases witness2_qubitIdx1_cases q with rfl | rfl <;>
    simp [ket0OneQubit_apply, tensorQubitOps_apply, witness2_rotY_apply]

private lemma witness2_gradOutcomeProb_bad (θ : Coord 1 3 → ℝ) (a : Fin 3) :
    gradOutcomeProb witness2PQC θ witness2POVM a 0 ket0OneQubit (true, 0) =
      (1 / 2 : ℝ) * Real.sin ((θ (0, 0) + θ (1, 0) + θ (2, 0) - Real.pi / 2) / 2) ^ 2 := by
  rw [gradOutcomeProb_zero, witness2_shifted_layerProd]
  set α := θ (0, 0) + θ (1, 0) + θ (2, 0) - Real.pi / 2
  set U := tensorQubitOps (fun _ : Fin 1 ↦ singleQubitRot (pauliMat .Y) α)
  change (1 / 2 : ℝ) * (CStarMatrix.trace (witness2POVM true *
      CStarMatrix.ofMatrix (U * pureDensity ket0OneQubit * Uᴴ))).re = _
  have htr : CStarMatrix.trace (witness2POVM true *
      CStarMatrix.ofMatrix (U * pureDensity ket0OneQubit * Uᴴ)) =
      (pureDensity ket1OneQubit * (U * pureDensity ket0OneQubit * Uᴴ)).trace := by
    have hmul : witness2POVM true * CStarMatrix.ofMatrix (U * pureDensity ket0OneQubit * Uᴴ) =
        CStarMatrix.ofMatrix (pureDensity ket1OneQubit * (U * pureDensity ket0OneQubit * Uᴴ)) := by
      rw [← witness2POVM_true]; rfl
    rw [hmul, CStarMatrix.trace_ofMatrix]
  rw [htr, mul_pureDensity_mul_conjTranspose, trace_mul_pureDensity, witness2_shifted_rotY_mulVec]
  have hquad : star (fun q : QubitIdx 1 ↦
        if q 0 = 0 then (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ)) ⬝ᵥ
      (pureDensity ket1OneQubit).mulVec
        (fun q ↦ if q 0 = 0 then (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ)) =
      ((Real.sin (α / 2) ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, pureDensity_apply, witness2_sum_qubitIdx1,
      ket1OneQubit_apply, Pi.star_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, zero_add,
      one_mul, Complex.star_def, map_zero, map_one, Complex.conj_ofReal]
    push_cast; ring
  rw [hquad, Complex.ofReal_re]

private lemma witness2_gradOutcomeProb_false0 (θ : Coord 1 3 → ℝ) (a : Fin 3) :
    gradOutcomeProb witness2PQC θ witness2POVM a 0 ket0OneQubit (false, 0) =
      (1 / 2 : ℝ) * Real.cos ((θ (0, 0) + θ (1, 0) + θ (2, 0) - Real.pi / 2) / 2) ^ 2 := by
  rw [gradOutcomeProb_zero, witness2_shifted_layerProd]
  set α := θ (0, 0) + θ (1, 0) + θ (2, 0) - Real.pi / 2
  set U := tensorQubitOps (fun _ : Fin 1 ↦ singleQubitRot (pauliMat .Y) α)
  change (1 / 2 : ℝ) * (CStarMatrix.trace (witness2POVM false *
      CStarMatrix.ofMatrix (U * pureDensity ket0OneQubit * Uᴴ))).re = _
  have htr : CStarMatrix.trace (witness2POVM false *
      CStarMatrix.ofMatrix (U * pureDensity ket0OneQubit * Uᴴ)) =
      (pureDensity ket0OneQubit * (U * pureDensity ket0OneQubit * Uᴴ)).trace := by
    have hmul : witness2POVM false * CStarMatrix.ofMatrix (U * pureDensity ket0OneQubit * Uᴴ) =
        CStarMatrix.ofMatrix (pureDensity ket0OneQubit * (U * pureDensity ket0OneQubit * Uᴴ)) := by
      rw [← witness2POVM_false]; rfl
    rw [hmul, CStarMatrix.trace_ofMatrix]
  rw [htr, mul_pureDensity_mul_conjTranspose, trace_mul_pureDensity, witness2_shifted_rotY_mulVec]
  have hquad : star (fun q : QubitIdx 1 ↦
        if q 0 = 0 then (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ)) ⬝ᵥ
      (pureDensity ket0OneQubit).mulVec
        (fun q ↦ if q 0 = 0 then (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ)) =
      ((Real.cos (α / 2) ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, pureDensity_apply, witness2_sum_qubitIdx1,
      ket0OneQubit_apply, Pi.star_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
      one_mul, Complex.star_def, map_zero, map_one, Complex.conj_ofReal]
    push_cast; ring
  rw [hquad, Complex.ofReal_re]

private lemma witness2_shiftedZSubmat_allTrue (β : ℝ) :
    shiftedZSubmat 3 β (true, true, true, true, true, true) =
      (β / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (1 - (1 : ℝ) * 1) / 4 / (((3 : ℕ) : ℝ) - 1) + β - (2 * β / (3 : ℕ)) * 1 =
      (β / 3) * 1
    norm_num; ring
  · change (((1 : ℝ) * 1 + 1 * 1) / 8 - (1 + 1) * (1 + 1) / 16) -
      (2 * β / (3 : ℕ)) * 0 = (β / 3) * 0
    norm_num
  · change (((1 : ℝ) * 1 + 1 * 1) / 8 - (1 + 1) * (1 + 1) / 16) -
      (2 * β / (3 : ℕ)) * 0 = (β / 3) * 0
    norm_num
  · change (1 - (1 : ℝ) * 1) / 4 / (((3 : ℕ) : ℝ) - 1) + β - (2 * β / (3 : ℕ)) * 1 =
      (β / 3) * 1
    norm_num; ring

private lemma witness2_badStep_step (θ : Coord 1 3 → ℝ) {Ls₂ β : ℝ}
    (hβ : (Fintype.card (Coord 1 3) : ℝ) / (2 * ((Fintype.card (Coord 1 3) : ℝ) - 2)) < β) :
    qnscdStep zeroOneLoss β (β / Ls₂) θ witness2BadStep =
      fun k ↦ θ k + if k = (0, 0) ∨ k = (1, 0) then (3 / (2 * Ls₂)) else 0 := by
  have hc : 2 < Fintype.card (Coord 1 3) := by decide
  have hcard : Fintype.card (Coord 1 3) = 3 := by decide
  have hne : ((0, 0) : Coord 1 3) ≠ ((1, 0) : Coord 1 3) := by decide
  have hord : orderedPair ((0, 0) : Coord 1 3) ((1, 0) : Coord 1 3) = ((0, 0), (1, 0)) := by
    rw [orderedPair_def]; simp
  have hg0 : coordGradEst zeroOneLoss false (true, 0) = -1 := by
    change (-1 : ℝ) ^ (1 + (0 : Fin 2).1) * (if false = true then (0 : ℝ) else 1) = -1
    norm_num
  have hβ_pos : 0 < β := by rw [hcard] at hβ; norm_num at hβ; linarith
  have hshifted := witness2_shiftedZSubmat_allTrue β
  have hsinv : (shiftedZSubmat 3 β (true, true, true, true, true, true))⁻¹ =
      (3 / β : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hshifted]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
      show (β / 3 : ℝ) * (3 / β : ℝ) = 1 by field_simp [hβ_pos.ne'], one_smul]
  have hup := (twoQnscd_updateVec_equiv hc hβ hne
    (true, true, true, true, true, true) (-1) (-1)).2.1
  rw [qnscdStep_def]
  dsimp only [witness2BadStep]
  rw [hg0, hup, hcard, hord, hsinv, Matrix.smul_mulVec, Matrix.one_mulVec]
  have heq_vec :
      embedVec ((0 : Fin 3), (0 : Fin 1)) ((1 : Fin 3), (0 : Fin 1))
        ((3 / β : ℝ) • orderedGradVec ((0 : Fin 3), (0 : Fin 1)) ((1 : Fin 3), (0 : Fin 1))
          (-1) (-1)) =
      (-(3 / β : ℝ)) • Pi.single ((0 : Fin 3), (0 : Fin 1)) 1 +
        (-(3 / β : ℝ)) • Pi.single ((1 : Fin 3), (0 : Fin 1)) 1 := by
    have h1 := embedVec_orderedGradVec_eq ((0 : Fin 3), (0 : Fin 1)) ((1 : Fin 3), (0 : Fin 1))
      (-1 : ℝ) (-1 : ℝ)
    rw [hord] at h1
    ext k
    have h1k := congrFun h1 k
    simp only [embedVec_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_apply] at h1k ⊢
    by_cases hk0 : k = (0, 0)
    · subst hk0
      simp only [hne, ↓reduceIte, mul_one, mul_zero, add_zero] at h1k ⊢
      rw [h1k]; ring
    · by_cases hk1 : k = (1, 0)
      · subst hk1
        simp only [hne.symm, ↓reduceIte, mul_zero, mul_one, zero_add] at h1k ⊢
        rw [h1k]; ring
      · simp [hk0, hk1]
  rw [heq_vec]
  ext k
  have hk : k = (0, 0) ∨ k = (1, 0) ∨ k = (2, 0) := by
    rcases k with ⟨a, p⟩; fin_cases p; fin_cases a <;> simp
  rcases hk with rfl | rfl | rfl
  · simp only [Nat.cast_ofNat, Fin.isValue, neg_smul, smul_add, smul_neg, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      ne_eq, Prod.mk.injEq, zero_ne_one, and_true, not_false_eq_true, Pi.single_eq_of_ne,
      mul_zero, neg_zero, add_zero, sub_neg_eq_add, or_false, ↓reduceIte, add_right_inj]
    field_simp [hβ_pos.ne']; ring
  · simp only [Nat.cast_ofNat, Fin.isValue, neg_smul, smul_add, smul_neg, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, ne_eq, Prod.mk.injEq, one_ne_zero, and_true,
      not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero, neg_zero, Pi.single_eq_same,
      mul_one, zero_add, sub_neg_eq_add, or_true, ↓reduceIte, add_right_inj]
    field_simp [hβ_pos.ne']; ring
  · simp [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

private lemma witness2_badStep_prob_pos (θ : Coord 1 3 → ℝ)
    (hs : θ (0, 0) + θ (1, 0) + θ (2, 0) ≠ Real.pi / 2)
    (hs_range : |θ (0, 0) + θ (1, 0) + θ (2, 0)| ≤ Real.pi / 2) :
    0 < stepSampleProb witness2PQC witness2Ensemble witness2Q witness2Ensemble.state
      witness2POVM θ witness2BadStep := by
  have hcard : Fintype.card (Coord 1 3) = 3 := by decide
  have hne : ((0, 0) : Coord 1 3) ≠ ((1, 0) : Coord 1 3) := by decide
  have hord : orderedPair ((0, 0) : Coord 1 3) ((1, 0) : Coord 1 3) = ((0, 0), (1, 0)) := by
    rw [orderedPair_def]; simp
  rw [show stepSampleProb witness2PQC witness2Ensemble witness2Q witness2Ensemble.state
      witness2POVM θ witness2BadStep =
      stepSampleProb witness2PQC witness2Ensemble witness2Q witness2Ensemble.state
        witness2POVM θ ((0, 0), (1, 0), (0, 0, 0, 0), (true, true, true, true, true, true),
          ((0, false), (true, 0)), ((0, false), (true, 0))) from rfl,
    stepSampleProb_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hne h), hcard, hord]
  have hq : 0 < qfimSampleProb witness2PQC θ witness2Ensemble (0, 0) (1, 0) (0, 0, 0, 0)
      (true, true, true, true, true, true) :=
    witness2_qfimSampleProb_bad_pos θ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have hgrad : ∀ a : Fin 3, 0 < gradOutcomeProb witness2PQC θ witness2POVM a 0
      (witness2Ensemble.state 0) (true, 0) := fun a ↦ by
    rw [witness2Ensemble_state_zero, witness2_gradOutcomeProb_bad]
    have hsin_ne : Real.sin ((θ (0, 0) + θ (1, 0) + θ (2, 0) - Real.pi / 2) / 2) ≠ 0 := by
      intro h0
      have harg_le : |(θ (0, 0) + θ (1, 0) + θ (2, 0) - Real.pi / 2) / 2| ≤ Real.pi / 2 := by
        have h1 : -(Real.pi / 2) ≤ θ (0, 0) + θ (1, 0) + θ (2, 0) := (abs_le.mp hs_range).1
        have h2 : θ (0, 0) + θ (1, 0) + θ (2, 0) ≤ Real.pi / 2 := (abs_le.mp hs_range).2
        rw [abs_le]
        constructor <;> linarith
      have hsub : (θ (0, 0) + θ (1, 0) + θ (2, 0) - Real.pi / 2) / 2 = 0 := by
        have hmem1 : (θ (0, 0) + θ (1, 0) + θ (2, 0) - Real.pi / 2) / 2 ∈
            Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := abs_le.mp harg_le
        have hmem2 : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], by positivity⟩
        exact Real.strictMonoOn_sin.injOn hmem1 hmem2 (by simpa using h0)
      exact hs (by linarith)
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hsin_ne)
  have hQ0 : witness2Q (0, false) = 2 / 3 := witness2Q_zero_false
  have hc0 : (0 : ℝ) < (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1))⁻¹ := by norm_num
  exact mul_pos (mul_pos (mul_pos hc0 hq) (mul_pos (by rw [hQ0]; norm_num) (hgrad 0)))
    (mul_pos (by rw [hQ0]; norm_num) (hgrad 1))

/-- Half-step sample for Witness 2: pairs `(0, 0)` and `(1, 0)` with QFIM outcome
`(true, true, true, true, true, true)`, `g_{(0,0)} = -1`, and `g_{(1,0)} = 0`, shifting the
coordinate sum `θ (0,0) + θ (1,0) + θ (2,0)` by `3 / (2 * Ls₂) = step / 2`. Used at `t = 0`
to shift off the lattice `{k * step}` whenever `π / 2` lies on it. -/
private def witness2HalfStep : StepSample 1 3 (Fin 2) Bool :=
  ((0, 0), (1, 0), (0, 0, 0, 0), (true, true, true, true, true, true),
    ((0, false), (true, 0)), ((0, false), (false, 0)))

private lemma witness2_halfStep_step (θ : Coord 1 3 → ℝ) {Ls₂ β : ℝ}
    (hβ : (Fintype.card (Coord 1 3) : ℝ) / (2 * ((Fintype.card (Coord 1 3) : ℝ) - 2)) < β) :
    qnscdStep zeroOneLoss β (β / Ls₂) θ witness2HalfStep =
      fun k ↦ θ k + if k = (0, 0) then (3 / (2 * Ls₂)) else 0 := by
  have hc : 2 < Fintype.card (Coord 1 3) := by decide
  have hcard : Fintype.card (Coord 1 3) = 3 := by decide
  have hne : ((0, 0) : Coord 1 3) ≠ ((1, 0) : Coord 1 3) := by decide
  have hord : orderedPair ((0, 0) : Coord 1 3) ((1, 0) : Coord 1 3) = ((0, 0), (1, 0)) := by
    rw [orderedPair_def]; simp
  have hg0 : coordGradEst zeroOneLoss false (true, 0) = -1 := by
    change (-1 : ℝ) ^ (1 + (0 : Fin 2).1) * (if false = true then (0 : ℝ) else 1) = -1
    norm_num
  have hg1 : coordGradEst zeroOneLoss false (false, 0) = 0 := by
    change (-1 : ℝ) ^ (1 + (0 : Fin 2).1) * (if false = false then (0 : ℝ) else 1) = 0
    norm_num
  have hβ_pos : 0 < β := by rw [hcard] at hβ; norm_num at hβ; linarith
  have hshifted := witness2_shiftedZSubmat_allTrue β
  have hsinv : (shiftedZSubmat 3 β (true, true, true, true, true, true))⁻¹ =
      (3 / β : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hshifted]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
      show (β / 3 : ℝ) * (3 / β : ℝ) = 1 by field_simp [hβ_pos.ne'], one_smul]
  have hup := (twoQnscd_updateVec_equiv hc hβ hne
    (true, true, true, true, true, true) (-1) 0).2.1
  rw [qnscdStep_def]
  dsimp only [witness2HalfStep]
  rw [hg0, hg1, hup, hcard, hord, hsinv, Matrix.smul_mulVec, Matrix.one_mulVec]
  have heq_vec :
      embedVec ((0 : Fin 3), (0 : Fin 1)) ((1 : Fin 3), (0 : Fin 1))
        ((3 / β : ℝ) • orderedGradVec ((0 : Fin 3), (0 : Fin 1)) ((1 : Fin 3), (0 : Fin 1))
          (-1) 0) =
      (-(3 / β : ℝ)) • Pi.single ((0 : Fin 3), (0 : Fin 1)) 1 +
        (0 : ℝ) • Pi.single ((1 : Fin 3), (0 : Fin 1)) 1 := by
    have h1 := embedVec_orderedGradVec_eq ((0 : Fin 3), (0 : Fin 1)) ((1 : Fin 3), (0 : Fin 1))
      (-1 : ℝ) (0 : ℝ)
    rw [hord] at h1
    ext k
    have h1k := congrFun h1 k
    simp only [embedVec_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_apply,
      zero_smul, Pi.zero_apply] at h1k ⊢
    by_cases hk0 : k = (0, 0)
    · subst hk0
      simp only [hne, ↓reduceIte, mul_one, mul_zero, add_zero] at h1k ⊢
      rw [h1k]; ring
    · by_cases hk1 : k = (1, 0)
      · subst hk1
        simp only [hne.symm, ↓reduceIte, mul_zero, mul_one, zero_add] at h1k ⊢
        rw [h1k]; ring
      · simp [hk0, hk1]
  rw [heq_vec]
  ext k
  have hk : k = (0, 0) ∨ k = (1, 0) ∨ k = (2, 0) := by
    rcases k with ⟨a, p⟩; fin_cases p; fin_cases a <;> simp
  rcases hk with rfl | rfl | rfl
  · simp only [Nat.cast_ofNat, Fin.isValue, neg_smul, zero_smul, add_zero, smul_neg, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, sub_neg_eq_add,
      ↓reduceIte, add_right_inj]
    field_simp [hβ_pos.ne']; ring
  · simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

private lemma witness2_halfStep_prob_pos_at_zero :
    0 < stepSampleProb witness2PQC witness2Ensemble witness2Q witness2Ensemble.state
      witness2POVM 0 witness2HalfStep := by
  have hcard : Fintype.card (Coord 1 3) = 3 := by decide
  have hne : ((0, 0) : Coord 1 3) ≠ ((1, 0) : Coord 1 3) := by decide
  have hord : orderedPair ((0, 0) : Coord 1 3) ((1, 0) : Coord 1 3) = ((0, 0), (1, 0)) := by
    rw [orderedPair_def]; simp
  rw [show stepSampleProb witness2PQC witness2Ensemble witness2Q witness2Ensemble.state
      witness2POVM 0 witness2HalfStep =
      stepSampleProb witness2PQC witness2Ensemble witness2Q witness2Ensemble.state
        witness2POVM 0 ((0, 0), (1, 0), (0, 0, 0, 0), (true, true, true, true, true, true),
          ((0, false), (true, 0)), ((0, false), (false, 0))) from rfl,
    stepSampleProb_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hne h), hcard, hord]
  have hq : 0 < qfimSampleProb witness2PQC 0 witness2Ensemble (0, 0) (1, 0) (0, 0, 0, 0)
      (true, true, true, true, true, true) :=
    witness2_qfimSampleProb_bad_pos 0 _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have hgrad0 : 0 < gradOutcomeProb witness2PQC 0 witness2POVM 0 0
      (witness2Ensemble.state 0) (true, 0) := by
    rw [witness2Ensemble_state_zero, witness2_gradOutcomeProb_bad]
    simp only [Pi.zero_apply, add_zero, zero_sub, neg_div, Real.sin_neg, neg_sq]
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    norm_num
  have hgrad1 : 0 < gradOutcomeProb witness2PQC 0 witness2POVM 1 0
      (witness2Ensemble.state 0) (false, 0) := by
    rw [witness2Ensemble_state_zero, witness2_gradOutcomeProb_false0]
    simp only [Pi.zero_apply, add_zero, zero_sub, neg_div, Real.cos_neg]
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    norm_num
  have hQ0 : witness2Q (0, false) = 2 / 3 := witness2Q_zero_false
  have hc0 : (0 : ℝ) < (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1))⁻¹ := by norm_num
  exact mul_pos (mul_pos (mul_pos hc0 hq) (mul_pos (by rw [hQ0]; norm_num) hgrad0))
    (mul_pos (by rw [hQ0]; norm_num) hgrad1)

private def witness2AllBadPath (n : ℕ) : Fin n → StepSample 1 3 (Fin 2) Bool :=
  fun _ ↦ witness2BadStep

private def witness2HalfThenBadPath :
    (n : ℕ) → Fin (n + 1) → StepSample 1 3 (Fin 2) Bool
  | 0 => fun _ ↦ witness2HalfStep
  | n + 1 => Fin.snoc (witness2HalfThenBadPath n) witness2BadStep

/-- **Witness 2 `t = 1` escape (`witness2_badStep_escapes_t1`)**: on Witness 2 (`witness2PQC`,
`witness2Ensemble`, `witness2POVM`, `witness2Q`) with `Ls₂ = 1`, `β = 2`, `η = 2`, starting at
`θ₀ = 0 ∈ Ω`, the single-step sample `![witness2BadStep]` has strictly positive probability
(`0 < qnscdPathProb`) and reaches `(3/2, 3/2, 0)` whose coordinate sum is `3 > π/2` (hence `∉ Ω`).
Thus `hΩ` of `twoQnscd_convergence_on` fails at `t = 1`. -/
theorem witness2_badStep_escapes_t1 :
    let C := witness2PQC
    let E := witness2Ensemble
    let Λ := witness2POVM
    let Q := witness2Q
    let β : ℝ := 2
    let Ls₂ : ℝ := 1
    let Ω : Set (Coord 1 3 → ℝ) := {θ | |θ (0, 0) + θ (1, 0) + θ (2, 0)| ≤ Real.pi / 2}
    let path : Fin 1 → StepSample 1 3 (Fin 2) Bool := ![witness2BadStep]
    (0 : Coord 1 3 → ℝ) ∈ Ω ∧
      0 < qnscdPathProb C E Q E.state Λ zeroOneLoss β (β / Ls₂) 0 path ∧
      qnscdPathState zeroOneLoss β (β / Ls₂) 0 path (0, 0) = 3 / 2 ∧
      qnscdPathState zeroOneLoss β (β / Ls₂) 0 path (1, 0) = 3 / 2 ∧
      qnscdPathState zeroOneLoss β (β / Ls₂) 0 path (2, 0) = 0 ∧
      qnscdPathState zeroOneLoss β (β / Ls₂) 0 path ∉ Ω := by
  intro C E Λ Q β Ls₂ Ω path
  have hβ : (Fintype.card (Coord 1 3) : ℝ) /
      (2 * ((Fintype.card (Coord 1 3) : ℝ) - 2)) < β := by
    have hc : Fintype.card (Coord 1 3) = 3 := by decide
    rw [hc]; norm_num [β]
  have h0_mem : (0 : Coord 1 3 → ℝ) ∈ Ω := by
    simp only [Ω, Set.mem_ofPred_eq, Pi.zero_apply, add_zero, abs_zero]
    positivity
  have hprob : 0 < qnscdPathProb C E Q E.state Λ zeroOneLoss β (β / Ls₂) 0 path := by
    rw [qnscdPathProb_succ, qnscdPathProb_zero, one_mul, qnscdPathState_zero]
    exact witness2_badStep_prob_pos 0
      (by simp only [Pi.zero_apply, add_zero, ne_eq]; positivity)
      (by simp only [Pi.zero_apply, add_zero, abs_zero]; positivity)
  have hstate : qnscdPathState zeroOneLoss β (β / Ls₂) 0 path =
      fun k ↦ if k = (0, 0) ∨ k = (1, 0) then (3 / 2 : ℝ) else 0 := by
    rw [qnscdPathState_succ, qnscdPathState_zero, Fin.last_zero,
      show path 0 = witness2BadStep from rfl, witness2_badStep_step 0 hβ]
    ext k; simp only [Pi.zero_apply, zero_add]; split_ifs <;> norm_num [β, Ls₂]
  have h00 : qnscdPathState zeroOneLoss β (β / Ls₂) 0 path (0, 0) = 3 / 2 := by
    rw [hstate]; simp
  have h10 : qnscdPathState zeroOneLoss β (β / Ls₂) 0 path (1, 0) = 3 / 2 := by
    rw [hstate]; simp
  have h20 : qnscdPathState zeroOneLoss β (β / Ls₂) 0 path (2, 0) = 0 := by
    rw [hstate]; simp
  have hnot_mem : qnscdPathState zeroOneLoss β (β / Ls₂) 0 path ∉ Ω := by
    simp only [Ω, Set.mem_ofPred_eq, h00, h10, h20, not_le]
    have hsum : (3 / 2 : ℝ) + 3 / 2 + 0 = 3 := by norm_num
    rw [hsum, abs_of_pos (by norm_num)]
    linarith [Real.pi_lt_four]
  exact ⟨h0_mem, hprob, h00, h10, h20, hnot_mem⟩

/-- **Witness 2 general bounded-basin escape (`witness2_escapes_bounded_basin`)**: for ALL
smoothness constants `0 < Ls₂`, ALL regularization parameters `3/2 < β`, and ALL basin radii
`0 ≤ M ≤ π/2`, constant-step 2-QNSCD starting at `0` escapes
`{θ | |θ (0,0) + θ (1,0) + θ (2,0)| ≤ M}` in finitely many steps with strictly positive probability
(using `witness2HalfStep` at `t = 0` to shift off `{k * step}` whenever `π / 2` lies on it). -/
theorem witness2_escapes_bounded_basin {Ls₂ β M : ℝ} (hLs : 0 < Ls₂) (hβ : 3 / 2 < β)
    (hM0 : 0 ≤ M) (hM : M ≤ Real.pi / 2) :
    let C := witness2PQC
    let E := witness2Ensemble
    let Λ := witness2POVM
    let Q := witness2Q
    let Ω : Set (Coord 1 3 → ℝ) := {θ | |θ (0, 0) + θ (1, 0) + θ (2, 0)| ≤ M}
    ∃ (t : ℕ) (path : Fin t → StepSample 1 3 (Fin 2) Bool),
      0 < qnscdPathProb C E Q E.state Λ zeroOneLoss β (β / Ls₂) 0 path ∧
      qnscdPathState zeroOneLoss β (β / Ls₂) 0 path ∉ Ω := by
  intro C E Λ Q Ω
  have hc3 : Fintype.card (Coord 1 3) = 3 := by decide
  have hβ_card : (Fintype.card (Coord 1 3) : ℝ) /
      (2 * ((Fintype.card (Coord 1 3) : ℝ) - 2)) < β := by
    rw [hc3]; norm_num; exact hβ
  have hβ0 : 0 < β := by linarith
  let step : ℝ := 3 / Ls₂
  have hstep_pos : 0 < step := by positivity
  have hsum_bad : ∀ θ : Coord 1 3 → ℝ,
      let θ' := qnscdStep zeroOneLoss β (β / Ls₂) θ witness2BadStep
      θ' (0, 0) + θ' (1, 0) + θ' (2, 0) = θ (0, 0) + θ (1, 0) + θ (2, 0) + step := fun θ ↦ by
    intro θ'
    dsimp only [θ']
    rw [witness2_badStep_step θ hβ_card]
    simp only [or_true, true_or, ↓reduceIte,
      show ¬(((2 : Fin 3), (0 : Fin 1)) = (0, 0) ∨ ((2 : Fin 3), (0 : Fin 1)) = (1, 0)) by decide,
      add_zero]
    dsimp only [step]; ring
  have hsum_half : ∀ θ : Coord 1 3 → ℝ,
      let θ' := qnscdStep zeroOneLoss β (β / Ls₂) θ witness2HalfStep
      θ' (0, 0) + θ' (1, 0) + θ' (2, 0) = θ (0, 0) + θ (1, 0) + θ (2, 0) + step / 2 := fun θ ↦ by
    intro θ'
    dsimp only [θ']
    rw [witness2_halfStep_step θ hβ_card]
    simp only [↓reduceIte,
      show ¬(((1 : Fin 3), (0 : Fin 1)) = ((0 : Fin 3), (0 : Fin 1))) by decide,
      show ¬(((2 : Fin 3), (0 : Fin 1)) = ((0 : Fin 3), (0 : Fin 1))) by decide,
      add_zero]
    dsimp only [step]; ring
  have hallBad : ∀ t : ℕ,
      (∀ j : ℕ, j < t → |(j : ℝ) * step| ≤ Real.pi / 2 ∧ (j : ℝ) * step ≠ Real.pi / 2) →
      0 < qnscdPathProb C E Q E.state Λ zeroOneLoss β (β / Ls₂) 0 (witness2AllBadPath t) ∧
        (let θ := qnscdPathState zeroOneLoss β (β / Ls₂) 0 (witness2AllBadPath t)
         θ (0, 0) + θ (1, 0) + θ (2, 0) = (t : ℝ) * step) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [qnscdPathProb_zero, qnscdPathState_zero]
      simp
    | succ k ih =>
      intro hk
      obtain ⟨hprob_k, hsum_k⟩ := ih fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
      obtain ⟨hk_range, hk_ne⟩ := hk k (Nat.lt_succ_self k)
      have hinit : Fin.init (witness2AllBadPath (k + 1)) = witness2AllBadPath k := rfl
      have hlast : witness2AllBadPath (k + 1) (Fin.last k) = witness2BadStep := rfl
      have hstep_prob : 0 < stepSampleProb C E Q E.state Λ
          (qnscdPathState zeroOneLoss β (β / Ls₂) 0 (witness2AllBadPath k))
          witness2BadStep := by
        refine witness2_badStep_prob_pos _ ?_ ?_ <;> rwa [hsum_k]
      refine ⟨?_, ?_⟩
      · rw [qnscdPathProb_succ, hinit, hlast]
        exact mul_pos hprob_k hstep_prob
      · dsimp only
        rw [qnscdPathState_succ, hinit, hlast, hsum_bad]
        rw [hsum_k, Nat.cast_succ]
        ring
  have hhalfBad : ∀ n : ℕ,
      (∀ j : ℕ, j < n →
        |step / 2 + (j : ℝ) * step| ≤ Real.pi / 2 ∧ step / 2 + (j : ℝ) * step ≠ Real.pi / 2) →
      0 < qnscdPathProb C E Q E.state Λ zeroOneLoss β (β / Ls₂) 0
          (witness2HalfThenBadPath n) ∧
        (let θ := qnscdPathState zeroOneLoss β (β / Ls₂) 0 (witness2HalfThenBadPath n)
         θ (0, 0) + θ (1, 0) + θ (2, 0) = step / 2 + (n : ℝ) * step) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hinit_prob : qnscdPathProb C E Q E.state Λ zeroOneLoss β (β / Ls₂) 0
          (Fin.init (witness2HalfThenBadPath 0)) = 1 := qnscdPathProb_zero ..
      have hinit_state : qnscdPathState zeroOneLoss β (β / Ls₂) 0
          (Fin.init (witness2HalfThenBadPath 0)) = 0 := qnscdPathState_zero ..
      have hlast : witness2HalfThenBadPath 0 (Fin.last 0) = witness2HalfStep := rfl
      refine ⟨?_, ?_⟩
      · rw [qnscdPathProb_succ, hinit_prob, hinit_state, hlast, one_mul]
        exact witness2_halfStep_prob_pos_at_zero
      · dsimp only
        rw [qnscdPathState_succ, hinit_state, hlast, hsum_half]
        simp
    | succ k ih =>
      intro hk
      obtain ⟨hprob_k, hsum_k⟩ := ih fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
      obtain ⟨hk_range, hk_ne⟩ := hk k (Nat.lt_succ_self k)
      have hinit : Fin.init (witness2HalfThenBadPath (k + 1)) = witness2HalfThenBadPath k := by
        simp [witness2HalfThenBadPath]
      have hlast : witness2HalfThenBadPath (k + 1) (Fin.last (k + 1)) = witness2BadStep := by
        simp [witness2HalfThenBadPath]
      have hstep_prob : 0 < stepSampleProb C E Q E.state Λ
          (qnscdPathState zeroOneLoss β (β / Ls₂) 0 (witness2HalfThenBadPath k))
          witness2BadStep := by
        refine witness2_badStep_prob_pos _ ?_ ?_ <;> rwa [hsum_k]
      refine ⟨?_, ?_⟩
      · rw [qnscdPathProb_succ, hinit, hlast]
        exact mul_pos hprob_k hstep_prob
      · dsimp only
        rw [qnscdPathState_succ, hinit, hlast, hsum_bad]
        rw [hsum_k, Nat.cast_succ]
        ring
  by_cases hgrid : ∃ k : ℕ, (k : ℝ) * step = Real.pi / 2
  · obtain ⟨k, hk⟩ := hgrid
    have hnot_grid : ∀ j : ℕ, step / 2 + (j : ℝ) * step ≠ Real.pi / 2 := by
      intro j heq
      have hmul : (((2 * j + 1 : ℕ) : ℝ)) * (step / 2) = (((2 * k : ℕ) : ℝ)) * (step / 2) := by
        push_cast
        linarith
      have hnat : ((2 * j + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) :=
        mul_right_cancel₀ (half_pos hstep_pos).ne' hmul
      have hnat' : 2 * j + 1 = 2 * k := Nat.cast_injective hnat
      omega
    by_cases hhalf_gt : M < step / 2
    · obtain ⟨hprob, hsum⟩ := hhalfBad 0 (fun j hj ↦ absurd hj (Nat.not_lt_zero j))
      refine ⟨1, witness2HalfThenBadPath 0, hprob, ?_⟩
      simp only [Ω, Set.mem_ofPred_eq, not_le]
      rw [hsum, Nat.cast_zero, zero_mul, add_zero]
      exact lt_of_lt_of_le hhalf_gt (le_abs_self _)
    · push Not at hhalf_gt
      let n : ℕ := Nat.floor ((M - step / 2) / step) + 1
      have hj_cond : ∀ j : ℕ, j < n →
          |step / 2 + (j : ℝ) * step| ≤ Real.pi / 2 ∧
            step / 2 + (j : ℝ) * step ≠ Real.pi / 2 := fun j hj ↦ by
        have hj_le : j ≤ Nat.floor ((M - step / 2) / step) := Nat.lt_succ_iff.mp hj
        have hj_real : (j : ℝ) ≤ (M - step / 2) / step :=
          le_trans (by exact_mod_cast hj_le) (Nat.floor_le (div_nonneg (sub_nonneg.mpr hhalf_gt)
            hstep_pos.le))
        have hj_step : (j : ℝ) * step ≤ M - step / 2 :=
          (le_div_iff₀ hstep_pos).mp hj_real
        have hnonneg : 0 ≤ step / 2 + (j : ℝ) * step := by positivity
        refine ⟨?_, hnot_grid j⟩
        rw [abs_of_nonneg hnonneg]
        linarith
      obtain ⟨hprob, hsum⟩ := hhalfBad n hj_cond
      refine ⟨n + 1, witness2HalfThenBadPath n, hprob, ?_⟩
      simp only [Ω, Set.mem_ofPred_eq, not_le]
      have hn_lt : (M - step / 2) / step < (n : ℝ) := by
        simpa [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((M - step / 2) / step)
      have hn_mul : M - step / 2 < (n : ℝ) * step := (div_lt_iff₀ hstep_pos).mp hn_lt
      rw [hsum]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · let t : ℕ := Nat.floor (M / step) + 1
    have hj_cond : ∀ j : ℕ, j < t → |(j : ℝ) * step| ≤ Real.pi / 2 ∧
        (j : ℝ) * step ≠ Real.pi / 2 := fun j hj ↦ by
      have hj_le : j ≤ Nat.floor (M / step) := Nat.lt_succ_iff.mp hj
      have hj_real : (j : ℝ) ≤ M / step :=
        le_trans (by exact_mod_cast hj_le) (Nat.floor_le (div_nonneg hM0 hstep_pos.le))
      have hj_step : (j : ℝ) * step ≤ M := (le_div_iff₀ hstep_pos).mp hj_real
      have hnonneg : 0 ≤ (j : ℝ) * step := by positivity
      refine ⟨?_, fun heq ↦ hgrid ⟨j, heq⟩⟩
      rw [abs_of_nonneg hnonneg]
      linarith
    obtain ⟨hprob, hsum⟩ := hallBad t hj_cond
    refine ⟨t, witness2AllBadPath t, hprob, ?_⟩
    simp only [Ω, Set.mem_ofPred_eq, not_le]
    have ht_lt : M / step < (t : ℝ) := by
      simpa [t, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (M / step)
    have ht_mul : M < (t : ℝ) * step := (div_lt_iff₀ hstep_pos).mp ht_lt
    rw [hsum]
    exact lt_of_lt_of_le ht_mul (le_abs_self _)

end Witness2BasinEscape

end Papers.arxiv_2407_13858

