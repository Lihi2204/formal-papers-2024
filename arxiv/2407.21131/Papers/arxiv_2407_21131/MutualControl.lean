module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup and Andrei Stan, "A mutual control
   problem for semilinear systems via fixed point approach", arXiv:2407.21131,
   https://arxiv.org/abs/2407.21131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21131.OperatorBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2407_21131.ApproxMatrix
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Existence, Uniqueness, and Localization for Semilinear Mutual Control

Formalization under standard Lean axioms of Sections 2.3–2.5 of Radu Precup and Andrei Stan,
*A mutual control problem for semilinear systems via fixed point approach* (`arXiv:2407.21131`,
`main.tex`, lines 750–1096), establishing:

## Main declarations

* **Perov existence and uniqueness (`\S 2.3`, `main.tex` lines 755–863)**:
  `Papers.«arxiv-2407.21131».mutualControl_perov_existsUnique`.
* **Schauder existence and localization (`\S 2.4`, `main.tex` lines 871–1023)**:
  `Papers.«arxiv-2407.21131».mutualControl_schauder_exists_of_invariant_radii`,
  `Papers.«arxiv-2407.21131».mutualControl_schauder_exists`,
  `Papers.«arxiv-2407.21131».mutualControl_schauder_exists_pos`.
* **Avramescu existence and partial uniqueness (`\S 2.5`, `main.tex` lines 1031–1096)**:
  `Papers.«arxiv-2407.21131».mutualControl_avramescu_exists`,
  `Papers.«arxiv-2407.21131».mutualControl_avramescu_partial_unique_of_lt`,
  `Papers.«arxiv-2407.21131».mutualControl_avramescu_partial_unique`.
* **Abstract mutual control connection (`\S 1`–`\S 2`)**:
  `Papers.«arxiv-2407.21131».isAbstractMutualControlSol_of_isMutualControlDiffSol`.
* **Section 2.4 proof-step counterexample**:
  `Papers.«arxiv-2407.21131».erratum2_schauder_converse_counterexample`.
* **Coupled `n = 2` non-vacuity ODE benchmarks**:
  `Papers.«arxiv-2407.21131».sinVec`, `Papers.«arxiv-2407.21131».sqrtGate`,
  `Papers.«arxiv-2407.21131».rotMatrix2`,
  `Papers.«arxiv-2407.21131».perov_exampleOne_ode_benchmark`,
  `Papers.«arxiv-2407.21131».schauder_nonLipschitz_benchmark`,
  `Papers.«arxiv-2407.21131».avramescu_mixed_benchmark`.

## Paper correspondence

* `main.tex` lines 755–863 (Section 2.3 Theorem): `mutualControl_perov_existsUnique`.
* `main.tex` lines 871–1023 (Section 2.4 Theorem `\label{schauder}`):
  `mutualControl_schauder_exists_of_invariant_radii`, `mutualControl_schauder_exists_at`,
  `mutualControl_schauder_exists`, `mutualControl_schauder_exists_pos`,
  `erratum2_schauder_converse_counterexample`.
* `main.tex` lines 1031–1096 (Section 2.5 Theorem and Remark):
  `mutualControl_avramescu_exists`, `mutualControl_avramescu_partial_unique_of_lt`,
  `mutualControl_avramescu_partial_unique`.

## Boundary notes

* `main.tex` lines 1005–1021 (Section 2.4 proof): the proof asserts that for `M(θ)` convergent
  to zero, `(I - M(θ))⁻¹ η ≤ R` implies the invariance condition `M(θ) R + η ≤ R` (and hence
  invariance of `B_{R₁} × B_{R₂}` under `(N₁, N₂)`). Multiplication by `(I - M(θ))⁻¹ ≥ 0` gives
  the forward implication `M(θ) R + η ≤ R → (I - M(θ))⁻¹ η ≤ R`, not the converse;
  `erratum2_schauder_converse_counterexample` exhibits a genuine `n = 1` mutual control problem and
  radii `R = ![12, 100]` satisfying `(I - M(0))⁻¹ η = ![10, 6] ≤ R` for which both
  `M(0) R + η ≤ R` (first entry `58 > 12`) and `‖N₁(0, y)‖ ≤ 12` (`≥ 25 > 12`) fail.
  Theorem 2.5 itself holds as stated by taking `R = (I - M(θ))⁻¹ η` (or a shifted
  `η + 1` variant for strict positivity). -/

@[expose] public section

namespace Papers.arxiv_2407_21131

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped Matrix

section AbstractBridge

/-- Any classical mutual control solution `(x, y)` with `k ≠ 0` lifts to `DiffPath` and solves
`IsAbstractMutualControlSol` for `(mutualControlResidual₁, mutualControlResidual₂,
mutualControlConstraint₁, mutualControlConstraint₂)`. -/
theorem isAbstractMutualControlSol_of_isMutualControlDiffSol {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {T k : ℝ} (hT : 0 < T) (hk : k ≠ 0) {β : EuclideanSpace ℝ (Fin n)}
    {x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))}
    (hsol : IsMutualControlDiffSol A B f g T k hT β x y) :
    let dx : DiffPath n T hT.le :=
      ⟨x, fun t ht ↦ (hsol.2.2.1 t ht).differentiableWithinAt⟩
    let dy : DiffPath n T hT.le :=
      ⟨y, fun t ht ↦ (hsol.2.2.2 t ht).differentiableWithinAt⟩
    IsAbstractMutualControlSol (mutualControlResidual₁ A f T hT.le)
      (mutualControlResidual₂ B g T hT.le β)
      (mutualControlConstraint₁ n T k hT.le) (mutualControlConstraint₂ n T k hT.le)
      (dx, dy) := by
  intro dx dy
  exact (isAbstractMutualControlSol_iff_isMutualControlDiffSol A B f g T k hT hk β dx dy).mpr hsol

end AbstractBridge

section PerovSection23

private lemma continuous_of_lipschitz_add {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlip : ∀ u u' v v', ‖h (u, v) - h (u', v')‖ ≤ a * ‖u - u'‖ + b * ‖v - v'‖) :
    Continuous h := by
  refine LipschitzWith.continuous (K := ⟨a + b, add_nonneg ha hb⟩)
    (LipschitzWith.of_dist_le_mul fun p q ↦ ?_)
  rw [dist_eq_norm, Prod.dist_eq]
  have hd1 : ‖p.1 - q.1‖ ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [← dist_eq_norm]; exact le_max_left _ _
  have hd2 : ‖p.2 - q.2‖ ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [← dist_eq_norm]; exact le_max_right _ _
  calc ‖h p - h q‖
      ≤ a * ‖p.1 - q.1‖ + b * ‖p.2 - q.2‖ := hlip p.1 q.1 p.2 q.2
    _ ≤ a * max (dist p.1 q.1) (dist p.2 q.2) + b * max (dist p.1 q.1) (dist p.2 q.2) :=
        add_le_add (mul_le_mul_of_nonneg_left hd1 ha) (mul_le_mul_of_nonneg_left hd2 hb)
    _ = (a + b) * max (dist p.1 q.1) (dist p.2 q.2) := by ring

/-- **Perov existence and uniqueness** for semilinear differential mutual control: if `0 < T`,
`0 < k`, `f` and `g` satisfy global componentwise Lipschitz bounds with constants `a, b, c, d ≥ 0`,
and there exists `θ ≥ 0` such that `mcMatrix T k C_A C_B a b c d θ` converges to zero, then there
is a unique classical `C¹` solution `(x, y)` with `y(0) = β`. -/
theorem mutualControl_perov_existsUnique {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {T k C_A C_B a b c d : ℝ} (hT : 0 < T) (hk : 0 < k)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf_lip : ∀ u u' v v', ‖f (u, v) - f (u', v')‖ ≤ a * ‖u - u'‖ + b * ‖v - v'‖)
    (hg_lip : ∀ u u' v v', ‖g (u, v) - g (u', v')‖ ≤ c * ‖u - u'‖ + d * ‖v - v'‖)
    (hconv : ∃ θ ≥ 0, IsConvergentToZero (mcMatrix T k C_A C_B a b c d θ))
    (β : EuclideanSpace ℝ (Fin n)) :
    ∃! p : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) ×
        C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)),
      IsMutualControlDiffSol A B f g T k hT β p.1 p.2 := by
  obtain ⟨θ, hθ, hM_conv⟩ := hconv
  have hf : Continuous f := continuous_of_lipschitz_add ha hb hf_lip
  have hg : Continuous g := continuous_of_lipschitz_add hc hd hg_lip
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT.le hCA
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT.le hCB
  let E := EuclideanSpace ℝ (Fin n)
  let X₁ := C(Icc (0 : ℝ) T, E)
  let X₂ := {w : X₁ // w ∈ controlPathSet T hT.le β}
  have : CompleteSpace X₂ := (isClosed_controlPathSet T hT.le β).completeSpace_coe
  have : Nonempty X₂ :=
    ⟨⟨ContinuousMap.const (Icc (0 : ℝ) T) β, const_mem_controlPathSet T hT.le β⟩⟩
  let W := bieleckiRescale E θ T
  let F₁ : X₁ × X₂ → X₁ := fun q ↦ opN₁ A B hf hg T k hT.le β (q.1, W.symm q.2.1)
  let F₂ : X₁ × X₂ → X₂ := fun q ↦
    ⟨W (opN₂ B hg T hT.le β (q.1, W.symm q.2.1)),
      (bieleckiRescale_mem_controlPathSet_iff θ T hT.le β _).mpr
        (opN₂_mem_controlPathSet B hg T hT.le β q.1 (W.symm q.2.1))⟩
  let M := mcMatrix T k C_A C_B a b c d θ
  have hM_nn : ∀ i j, 0 ≤ M i j := mcMatrix_nonneg hT.le hk.le hCA0 hCB0 ha hb hc hd θ
  have hLip₁ : ∀ x u : X₁, ∀ w v : X₂,
      dist (F₁ (x, w)) (F₁ (u, v)) ≤ M 0 0 * dist x u + M 0 1 * dist w v := fun x u w v ↦ by
    change dist (opN₁ A B hf hg T k hT.le β (x, W.symm w.1))
        (opN₁ A B hf hg T k hT.le β (u, W.symm v.1)) ≤ M 0 0 * dist x u + M 0 1 * dist w v
    have h := opN₁_lipschitz_le A B hf hg hT.le hk.le hCA hCB ha hb hc hd hf_lip hg_lip β
      x u (W.symm w.1) (W.symm v.1) (θ := θ)
    have hwv : bieleckiNorm θ T (W.symm w.1 - W.symm v.1) = dist w v := by
      rw [← map_sub W.symm w.1 v.1, bieleckiNorm_symm, Subtype.dist_eq, dist_eq_norm]
    rw [hwv, ← dist_eq_norm, ← dist_eq_norm] at h
    simpa only [M, mcMatrix_zero_zero, mcMatrix_zero_one] using h
  have hLip₂ : ∀ x u : X₁, ∀ w v : X₂,
      dist (F₂ (x, w)) (F₂ (u, v)) ≤ M 1 0 * dist x u + M 1 1 * dist w v := fun x u w v ↦ by
    rw [Subtype.dist_eq, dist_eq_norm]
    change ‖W (opN₂ B hg T hT.le β (x, W.symm w.1)) -
        W (opN₂ B hg T hT.le β (u, W.symm v.1))‖ ≤ M 1 0 * dist x u + M 1 1 * dist w v
    rw [← map_sub, ← bieleckiNorm_def]
    have h := opN₂_lipschitz_bielecki_le B hg hT.le hθ hCB hc hd hg_lip β
      x u (W.symm w.1) (W.symm v.1)
    have hwv : bieleckiNorm θ T (W.symm w.1 - W.symm v.1) = dist w v := by
      rw [← map_sub W.symm w.1 v.1, bieleckiNorm_symm, Subtype.dist_eq, dist_eq_norm]
    rw [hwv, ← dist_eq_norm] at h
    simpa only [M, mcMatrix_one_zero, mcMatrix_one_one] using h
  obtain ⟨⟨xstar, wstar⟩, hfix, huniq⟩ :=
    perov_fixed_point_of_componentwise_of_isConvergentToZero F₁ F₂ M hM_nn hM_conv hLip₁ hLip₂
  refine ⟨(xstar, W.symm wstar.1), ?_, ?_⟩
  · dsimp only
    rw [isMutualControlDiffSol_iff_fixedPoint A B hf hg T k hT β]
    have h1 : xstar = F₁ (xstar, wstar) := congrArg Prod.fst hfix
    have h2 : wstar = F₂ (xstar, wstar) := congrArg Prod.snd hfix
    refine ⟨h1, ?_⟩
    have h2' : wstar.1 = W (opN₂ B hg T hT.le β (xstar, W.symm wstar.1)) :=
      congrArg Subtype.val h2
    have h2'' := congrArg W.symm h2'
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h2''
  · rintro ⟨x', y'⟩ hsol
    have hy'_mem : y' ∈ controlPathSet T hT.le β := hsol.1
    rw [isMutualControlDiffSol_iff_fixedPoint A B hf hg T k hT β] at hsol
    rcases hsol with ⟨hx'_fp, hy'_fp⟩
    let w' : X₂ :=
      ⟨W y', (bieleckiRescale_mem_controlPathSet_iff θ T hT.le β y').mpr hy'_mem⟩
    have hfix' : (x', w') = (F₁ (x', w'), F₂ (x', w')) := by
      ext1
      · change x' = opN₁ A B hf hg T k hT.le β (x', W.symm (W y'))
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact hx'_fp
      · apply Subtype.ext
        change W y' = W (opN₂ B hg T hT.le β (x', W.symm (W y')))
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact congrArg W hy'_fp
    have heq := huniq (x', w') hfix'
    have hx_eq : x' = xstar := congrArg Prod.fst heq
    have hw_eq : W y' = wstar.1 := congrArg (fun z : X₁ × X₂ ↦ z.2.1) heq
    have hy_eq : y' = W.symm wstar.1 := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using congrArg W.symm hw_eq
    exact Prod.ext hx_eq hy_eq

end PerovSection23

section SchauderSection24

private lemma one_sub_inv_mulVec_fixed_of_isConvergentToZero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM_nn : ∀ i j, 0 ≤ M i j) (hM_conv : IsConvergentToZero M)
    {η : Fin 2 → ℝ} (hη_nn : ∀ i, 0 ≤ η i) :
    let R : Fin 2 → ℝ := (1 - M)⁻¹ *ᵥ η
    (∀ i, 0 ≤ R i) ∧ M *ᵥ R + η = R := by
  intro R
  obtain ⟨hunit, hinv⟩ := (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM_nn).mp hM_conv
  have hR_nn : ∀ i, 0 ≤ R i := fun i ↦ by
    dsimp [R]
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv i j) (hη_nn j)
  have hAU : (1 - M) * (1 - M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - M) ((Matrix.isUnit_iff_isUnit_det (1 - M)).mp hunit)
  have hsub : R - M *ᵥ R = η := by
    calc R - M *ᵥ R = 1 *ᵥ R - M *ᵥ R := by rw [Matrix.one_mulVec]
      _ = (1 - M) *ᵥ R := (Matrix.sub_mulVec 1 M R).symm
      _ = ((1 - M) * (1 - M)⁻¹) *ᵥ η := by rw [Matrix.mulVec_mulVec]
      _ = 1 *ᵥ η := by rw [hAU]
      _ = η := Matrix.one_mulVec η
  refine ⟨hR_nn, ?_⟩
  ext i
  have hi : R i - (M *ᵥ R) i = η i := congr_fun hsub i
  change (M *ᵥ R) i + η i = R i
  linarith

/-- **Schauder existence with explicit invariant radii**: given nonnegative constants `R₁, R₂`
satisfying `mcMatrix T k C_A C_B a b c d θ *ᵥ ![R₁, R₂] + ![η₁, η₂] ≤ ![R₁, R₂]`, under `0 < T`,
`0 < k`, `0 ≤ θ`, continuous `f, g` with linear growth, the differential mutual control problem
admits a classical `C¹` solution `(x, y)` localized inside `‖x‖ ≤ R₁` and `bieleckiNorm θ T y ≤ R₂`.
-/
theorem mutualControl_schauder_exists_of_invariant_radii {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) {T k C_A C_B a b γ c d δ θ R₁ R₂ : ℝ}
    (hT : 0 < T) (hk : 0 < k) (hθ : 0 ≤ θ)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hf_gr : ∀ u v, ‖f (u, v)‖ ≤ a * ‖u‖ + b * ‖v‖ + γ)
    (hg_gr : ∀ u v, ‖g (u, v)‖ ≤ c * ‖u‖ + d * ‖v‖ + δ)
    (β : EuclideanSpace ℝ (Fin n)) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hinv : mcMatrix T k C_A C_B a b c d θ *ᵥ ![R₁, R₂] +
        ![mcEta1 T k C_A C_B γ δ ‖β‖, mcEta2 T C_B δ ‖β‖] ≤ ![R₁, R₂]) :
    ∃ x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)),
      IsMutualControlDiffSol A B f g T k hT β x y ∧
        ‖x‖ ≤ R₁ ∧ bieleckiNorm θ T y ≤ R₂ ∧
        ∀ t : Icc (0 : ℝ) T, ‖x t‖ ≤ R₁ ∧ ‖y t‖ ≤ Real.exp (θ * (t : ℝ)) * R₂ := by
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT.le hCA
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT.le hCB
  let E := EuclideanSpace ℝ (Fin n)
  let Y := C(Icc (0 : ℝ) T, E)
  let D : Set (Y × Y) := Metric.closedBall 0 R₁ ×ˢ controlBall θ T hT.le β R₂
  let N : Y × Y → Y × Y := fun p ↦ (opN₁ A B hf hg T k hT.le β p, opN₂ B hg T hT.le β p)
  have hD_closed : IsClosed D :=
    Metric.isClosed_closedBall.prod (isClosed_controlBall θ T hT.le β R₂)
  have hD_conv : Convex ℝ D :=
    (convex_closedBall (0 : Y) R₁).prod (convex_controlBall θ T hT.le β R₂)
  have hM_nn := mcMatrix_nonneg hT.le hk.le hCA0 hCB0 ha hb hc hd θ
  have hMR₁ : 0 ≤ mcMatrix T k C_A C_B a b c d θ 1 0 * R₁ +
      mcMatrix T k C_A C_B a b c d θ 1 1 * R₂ :=
    add_nonneg (mul_nonneg (hM_nn 1 0) hR₁) (mul_nonneg (hM_nn 1 1) hR₂)
  have hinv₀ : mcMatrix T k C_A C_B a b c d θ 0 0 * R₁ +
      mcMatrix T k C_A C_B a b c d θ 0 1 * R₂ + mcEta1 T k C_A C_B γ δ ‖β‖ ≤ R₁ := by
    simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hinv 0
  have hinv₁ : mcMatrix T k C_A C_B a b c d θ 1 0 * R₁ +
      mcMatrix T k C_A C_B a b c d θ 1 1 * R₂ + mcEta2 T C_B δ ‖β‖ ≤ R₂ := by
    simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hinv 1
  have hβR₂ : ‖β‖ ≤ R₂ := by
    have h1 : ‖β‖ ≤ C_B * ‖β‖ := norm_le_mul_of_semigroupCLM_bound hT.le hCB β
    have h2 : C_B * ‖β‖ ≤ mcEta2 T C_B δ ‖β‖ := by
      rw [mcEta2_def]; linarith [mul_nonneg (mul_nonneg hT.le hCB0) hδ]
    have h3 : mcEta2 T C_B δ ‖β‖ ≤ R₂ := by linarith [hMR₁, hinv₁]
    exact h1.trans (h2.trans h3)
  have hD_ne : D.Nonempty :=
    ⟨(0, ContinuousMap.const (Icc (0 : ℝ) T) β),
      Metric.mem_closedBall_self hR₁, const_mem_controlBall hθ hT.le hβR₂⟩
  have hN_cont : Continuous N :=
    (continuous_opN₁ A B hf hg T k hT.le β).prodMk (continuous_opN₂ B hg T hT.le β)
  have hN_maps : MapsTo N D D := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rcases (mem_controlBall_iff θ T hT.le β R₂ y).mp hy with ⟨hy0, hy_b⟩
    have hN1_le : ‖opN₁ A B hf hg T k hT.le β (x, y)‖ ≤ R₁ := by
      have hg1 := opN₁_growth_le A B hf hg hT.le hk.le hCA hCB ha hb hγ hc hd hδ
        hf_gr hg_gr β x y (θ := θ)
      have hmon : mcA11 T k C_A C_B a c * ‖x‖ +
          (mcA12 k C_A C_B b d * expDiffDiv T θ) * bieleckiNorm θ T y +
          mcEta1 T k C_A C_B γ δ ‖β‖ ≤
          mcA11 T k C_A C_B a c * R₁ + (mcA12 k C_A C_B b d * expDiffDiv T θ) * R₂ +
          mcEta1 T k C_A C_B γ δ ‖β‖ := by
        refine add_le_add (add_le_add ?_ ?_) le_rfl
        · exact mul_le_mul_of_nonneg_left hx (mcA11_nonneg hT.le hk.le hCA0 hCB0 ha hc)
        · exact mul_le_mul_of_nonneg_left hy_b
            (mul_nonneg (mcA12_nonneg hk.le hCA0 hCB0 hb hd) (expDiffDiv_nonneg hT.le θ))
      exact hg1.trans (hmon.trans hinv₀)
    have hN2_le : bieleckiNorm θ T (opN₂ B hg T hT.le β (x, y)) ≤ R₂ := by
      have hg2 := opN₂_growth_bielecki_le B hg hT.le hθ hCB hc hd hδ hg_gr β x y
      have hmon : mcA21 T C_B c * ‖x‖ + (mcA22 C_B d * oneSubExpNegDiv T θ) * bieleckiNorm θ T y +
          mcEta2 T C_B δ ‖β‖ ≤
          mcA21 T C_B c * R₁ + (mcA22 C_B d * oneSubExpNegDiv T θ) * R₂ +
          mcEta2 T C_B δ ‖β‖ := by
        refine add_le_add (add_le_add ?_ ?_) le_rfl
        · exact mul_le_mul_of_nonneg_left hx (mcA21_nonneg hT.le hCB0 hc)
        · exact mul_le_mul_of_nonneg_left hy_b
            (mul_nonneg (mcA22_nonneg hCB0 hd) (oneSubExpNegDiv_nonneg hT.le θ))
      exact hg2.trans (hmon.trans hinv₁)
    refine ⟨?_, opN₂_mem_controlPathSet B hg T hT.le β x y, hN2_le⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hN1_le
  have hK1 : IsCompact (closure (opN₁ A B hf hg T k hT.le β ''
      (Metric.closedBall 0 R₁ ×ˢ bieleckiBall θ T R₂))) :=
    isCompact_closure_opN₁_image A B hf hg T k hT.le hθ β R₁ R₂
  have hK2 : IsCompact (closure (opN₂ B hg T hT.le β ''
      (Metric.closedBall 0 R₁ ×ˢ bieleckiBall θ T R₂))) :=
    isCompact_closure_opN₂_image B hg T hT.le hθ β R₁ R₂
  have hK_prod : IsCompact (closure (opN₁ A B hf hg T k hT.le β ''
      (Metric.closedBall 0 R₁ ×ˢ bieleckiBall θ T R₂)) ×ˢ
      closure (opN₂ B hg T hT.le β '' (Metric.closedBall 0 R₁ ×ˢ bieleckiBall θ T R₂))) :=
    hK1.prod hK2
  have hK : IsCompact (closure (N '' D)) := by
    refine hK_prod.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ hK_prod.isClosed)
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hp_mem : (x, y) ∈ Metric.closedBall 0 R₁ ×ˢ bieleckiBall θ T R₂ := ⟨hx, hy.2⟩
    exact ⟨subset_closure (mem_image_of_mem _ hp_mem), subset_closure (mem_image_of_mem _ hp_mem)⟩
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hD_closed hD_conv hD_ne hN_cont.continuousOn hN_maps hK
  have hxy_fp : x = opN₁ A B hf hg T k hT.le β (x, y) ∧ y = opN₂ B hg T hT.le β (x, y) :=
    ⟨(congrArg Prod.fst hfix).symm, (congrArg Prod.snd hfix).symm⟩
  have hsol : IsMutualControlDiffSol A B f g T k hT β x y :=
    (isMutualControlDiffSol_iff_fixedPoint A B hf hg T k hT β x y).mpr hxy_fp
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rcases (mem_controlBall_iff θ T hT.le β R₂ y).mp hy with ⟨_, hy_b⟩
  refine ⟨x, y, hsol, hx, hy_b, fun t ↦ ⟨(x.norm_coe_le_norm t).trans hx, ?_⟩⟩
  exact (norm_apply_le_exp_mul_bieleckiNorm θ T y t).trans
    (mul_le_mul_of_nonneg_left hy_b (Real.exp_pos _).le)

private lemma exists_mc_invariant_radii {T k C_A C_B a b c d γ δ θ : ℝ}
    (hT : 0 ≤ T) (hk : 0 ≤ k) (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hM_conv : IsConvergentToZero (mcMatrix T k C_A C_B a b c d θ))
    (nrmβ shift : ℝ) (hnrm : 0 ≤ nrmβ) (hshift : 0 ≤ shift) :
    let M := mcMatrix T k C_A C_B a b c d θ
    let η : Fin 2 → ℝ := ![mcEta1 T k C_A C_B γ δ nrmβ, mcEta2 T C_B δ nrmβ]
    let R : Fin 2 → ℝ :=
      (1 - M)⁻¹ *ᵥ ![mcEta1 T k C_A C_B γ δ nrmβ + shift, mcEta2 T C_B δ nrmβ + shift]
    (∀ i, 0 ≤ R i) ∧
      (0 < shift → ∀ i, 0 < R i) ∧
      M *ᵥ ![R 0, R 1] + η ≤ ![R 0, R 1] ∧
      M 0 0 * R 0 + M 0 1 * R 1 + η 0 ≤ R 0 ∧
      M 1 0 * R 0 + M 1 1 * R 1 + η 1 ≤ R 1 ∧
      C_B * nrmβ ≤ R 1 := by
  intro M η R
  have hM_nn := mcMatrix_nonneg hT hk hCA hCB ha hb hc hd θ
  let η' : Fin 2 → ℝ := ![mcEta1 T k C_A C_B γ δ nrmβ + shift, mcEta2 T C_B δ nrmβ + shift]
  have hη_nn : ∀ i : Fin 2, 0 ≤ η i := fun i ↦ by
    fin_cases i
    · exact mcEta1_nonneg hT hk hCA hCB hγ hδ hnrm
    · exact mcEta2_nonneg hT hCB hδ hnrm
  have hη'_nn : ∀ i : Fin 2, 0 ≤ η' i := fun i ↦ by
    fin_cases i
    · exact add_nonneg (hη_nn 0) hshift
    · exact add_nonneg (hη_nn 1) hshift
  obtain ⟨hR_nn, hR_eq⟩ := one_sub_inv_mulVec_fixed_of_isConvergentToZero hM_nn hM_conv hη'_nn
  have hR_pair : ![R 0, R 1] = R := by
    ext i; fin_cases i <;> rfl
  have hMR_nn : ∀ i : Fin 2, 0 ≤ (M *ᵥ R) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (hM_nn i 0) (hR_nn 0)) (mul_nonneg (hM_nn i 1) (hR_nn 1))
  have hR_pos : 0 < shift → ∀ i : Fin 2, 0 < R i := fun hsp i ↦ by
    have h0 : (M *ᵥ R) i + η' i = R i := congr_fun hR_eq i
    have hη'p : 0 < η' i := by
      fin_cases i
      · exact add_pos_of_nonneg_of_pos (hη_nn 0) hsp
      · exact add_pos_of_nonneg_of_pos (hη_nn 1) hsp
    linarith [hMR_nn i]
  have hinv : M *ᵥ ![R 0, R 1] + η ≤ ![R 0, R 1] := by
    rw [hR_pair]
    intro i
    have hle : η i ≤ η' i := by
      fin_cases i <;> exact le_add_of_nonneg_right hshift
    have h0 : (M *ᵥ R) i + η' i = R i := congr_fun hR_eq i
    change (M *ᵥ R) i + η i ≤ R i
    linarith
  have hinv₀ : M 0 0 * R 0 + M 0 1 * R 1 + η 0 ≤ R 0 := by
    have h := hinv 0
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    exact h
  have hinv₁ : M 1 0 * R 0 + M 1 1 * R 1 + η 1 ≤ R 1 := by
    have h := hinv 1
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    exact h
  have hCB_le : C_B * nrmβ ≤ R 1 := by
    have h1 : C_B * nrmβ ≤ mcEta2 T C_B δ nrmβ := by
      rw [mcEta2_def]; linarith [mul_nonneg (mul_nonneg hT hCB) hδ]
    have h2 : mcEta2 T C_B δ nrmβ = η 1 := rfl
    have h3 : 0 ≤ M 1 0 * R 0 + M 1 1 * R 1 :=
      add_nonneg (mul_nonneg (hM_nn 1 0) (hR_nn 0)) (mul_nonneg (hM_nn 1 1) (hR_nn 1))
    linarith
  exact ⟨hR_nn, hR_pos, hinv, hinv₀, hinv₁, hCB_le⟩

/-- Fixed-`θ` Schauder existence and localization: for a given `θ ≥ 0` with
`mcMatrix T k C_A C_B a b c d θ` convergent to zero, under `0 < T`, `0 < k`, and continuous
`f, g` with linear growth, there exist `R₁, R₂ > 0` and a classical `C¹` solution `(x, y)` with
`‖x(t)‖ ≤ R₁` and `‖y(t)‖ ≤ exp (θ * t) * R₂`. -/
theorem mutualControl_schauder_exists_at {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) {T k C_A C_B a b γ c d δ θ : ℝ}
    (hT : 0 < T) (hk : 0 < k) (hθ : 0 ≤ θ)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hf_gr : ∀ u v, ‖f (u, v)‖ ≤ a * ‖u‖ + b * ‖v‖ + γ)
    (hg_gr : ∀ u v, ‖g (u, v)‖ ≤ c * ‖u‖ + d * ‖v‖ + δ)
    (hM_conv : IsConvergentToZero (mcMatrix T k C_A C_B a b c d θ))
    (β : EuclideanSpace ℝ (Fin n)) :
    ∃ R₁ > 0, ∃ R₂ > 0, ∃ x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)),
      IsMutualControlDiffSol A B f g T k hT β x y ∧
        ‖x‖ ≤ R₁ ∧ bieleckiNorm θ T y ≤ R₂ ∧
        ∀ t : Icc (0 : ℝ) T, ‖x t‖ ≤ R₁ ∧ ‖y t‖ ≤ Real.exp (θ * (t : ℝ)) * R₂ := by
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT.le hCA
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT.le hCB
  let M := mcMatrix T k C_A C_B a b c d θ
  let R : Fin 2 → ℝ := (1 - M)⁻¹ *ᵥ ![mcEta1 T k C_A C_B γ δ ‖β‖ + 1, mcEta2 T C_B δ ‖β‖ + 1]
  obtain ⟨hR_nn, hR_pos, hinv, _⟩ := exists_mc_invariant_radii hT.le hk.le hCA0 hCB0 ha hb hc hd
    hγ hδ hM_conv ‖β‖ 1 (norm_nonneg β) zero_le_one
  obtain ⟨x, y, hsol, hx, hy, hpt⟩ := mutualControl_schauder_exists_of_invariant_radii A B hf hg
    hT hk hθ hCA hCB ha hb hγ hc hd hδ hf_gr hg_gr β (hR_nn 0) (hR_nn 1) hinv
  exact ⟨R 0, hR_pos zero_lt_one 0, R 1, hR_pos zero_lt_one 1, x, y, hsol, hx, hy, hpt⟩

/-- Schauder existence and localization: assuming `0 < T`, `0 < k`, continuous `f, g` with linear
growth (`a, b, c, d, γ, δ ≥ 0`), and `∃ θ ≥ 0` such that `mcMatrix T k C_A C_B a b c d θ`
converges to zero, there exist `R₁, R₂ ≥ 0` and a classical `C¹` solution `(x, y)` with
`‖x(t)‖ ≤ R₁` and `‖y(t)‖ ≤ exp (θ * t) * R₂`. -/
theorem mutualControl_schauder_exists {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) {T k C_A C_B a b γ c d δ : ℝ}
    (hT : 0 < T) (hk : 0 < k)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hf_gr : ∀ u v, ‖f (u, v)‖ ≤ a * ‖u‖ + b * ‖v‖ + γ)
    (hg_gr : ∀ u v, ‖g (u, v)‖ ≤ c * ‖u‖ + d * ‖v‖ + δ)
    (hconv : ∃ θ ≥ 0, IsConvergentToZero (mcMatrix T k C_A C_B a b c d θ))
    (β : EuclideanSpace ℝ (Fin n)) :
    ∃ θ ≥ 0, ∃ R₁ ≥ 0, ∃ R₂ ≥ 0, ∃ x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)),
      IsMutualControlDiffSol A B f g T k hT β x y ∧
        ‖x‖ ≤ R₁ ∧ bieleckiNorm θ T y ≤ R₂ ∧
        ∀ t : Icc (0 : ℝ) T, ‖x t‖ ≤ R₁ ∧ ‖y t‖ ≤ Real.exp (θ * (t : ℝ)) * R₂ := by
  obtain ⟨θ, hθ, hM_conv⟩ := hconv
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT.le hCA
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT.le hCB
  let M := mcMatrix T k C_A C_B a b c d θ
  let R : Fin 2 → ℝ := (1 - M)⁻¹ *ᵥ ![mcEta1 T k C_A C_B γ δ ‖β‖ + 0, mcEta2 T C_B δ ‖β‖ + 0]
  obtain ⟨hR_nn, _, hinv, _⟩ := exists_mc_invariant_radii hT.le hk.le hCA0 hCB0 ha hb hc hd
    hγ hδ hM_conv ‖β‖ 0 (norm_nonneg β) le_rfl
  obtain ⟨x, y, hsol, hx, hy, hpt⟩ := mutualControl_schauder_exists_of_invariant_radii A B hf hg
    hT hk hθ hCA hCB ha hb hγ hc hd hδ hf_gr hg_gr β (hR_nn 0) (hR_nn 1) hinv
  exact ⟨θ, hθ, R 0, hR_nn 0, R 1, hR_nn 1, x, y, hsol, hx, hy, hpt⟩

/-- Positive-radii Schauder existence and localization: taking
`R = (1 - M(θ))⁻¹ *ᵥ ![η₁ + 1, η₂ + 1]` provides strictly positive invariant radii
`0 < R₁, 0 < R₂` and a classical `C¹` solution `(x, y)` localized inside `‖x(t)‖ ≤ R₁` and
`‖y(t)‖ ≤ exp (θ * t) * R₂`. -/
theorem mutualControl_schauder_exists_pos {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) {T k C_A C_B a b γ c d δ : ℝ}
    (hT : 0 < T) (hk : 0 < k)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hf_gr : ∀ u v, ‖f (u, v)‖ ≤ a * ‖u‖ + b * ‖v‖ + γ)
    (hg_gr : ∀ u v, ‖g (u, v)‖ ≤ c * ‖u‖ + d * ‖v‖ + δ)
    (hconv : ∃ θ ≥ 0, IsConvergentToZero (mcMatrix T k C_A C_B a b c d θ))
    (β : EuclideanSpace ℝ (Fin n)) :
    ∃ θ ≥ 0, ∃ R₁ > 0, ∃ R₂ > 0, ∃ x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)),
      IsMutualControlDiffSol A B f g T k hT β x y ∧
        ‖x‖ ≤ R₁ ∧ bieleckiNorm θ T y ≤ R₂ ∧
        ∀ t : Icc (0 : ℝ) T, ‖x t‖ ≤ R₁ ∧ ‖y t‖ ≤ Real.exp (θ * (t : ℝ)) * R₂ := by
  obtain ⟨θ, hθ, hM_conv⟩ := hconv
  obtain ⟨R₁, hR₁, R₂, hR₂, x, y, hsol, hx, hy, hpt⟩ := mutualControl_schauder_exists_at A B hf hg
    hT hk hθ hCA hCB ha hb hγ hc hd hδ hf_gr hg_gr hM_conv β
  exact ⟨θ, hθ, R₁, hR₁, R₂, hR₂, x, y, hsol, hx, hy, hpt⟩

end SchauderSection24

section Erratum2

/-- Concrete `n = 1` mutual control instance with `A = B = 0`, `T = 1`, `k = 1`, `β = 0`,
`f(u, v) = (1/2) • v + e₀`, `g(u, v) = (1/2) • u + e₀`, `θ = 0`, `M = [[1/2, 1/2], [1/2, 0]]`,
`η = ![2, 1]`, and `R = ![12, 100]` satisfying `(1 - M)⁻¹ *ᵥ η ≤ R`, for which both
`M *ᵥ R + η ≤ R` (`(M *ᵥ R + η) 0 = 58 > 12`) and invariance of `closedBall 0 12 ×ˢ controlBall 0
1 0 100` under `opN₁` fail (`‖opN₁ (0, y)‖ ≥ 25 > 12` for `y(t) = (100 * t) • e₀`). -/
theorem erratum2_schauder_converse_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ (1 / 2 : ℝ) • p.2 + e₀
    let g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ (1 / 2 : ℝ) • p.1 + e₀
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := mcMatrix 1 1 1 1 0 (1 / 2) (1 / 2) 0 0
    let η : Fin 2 → ℝ := ![mcEta1 1 1 1 1 1 1 ‖(0 : EuclideanSpace ℝ (Fin 1))‖,
      mcEta2 1 1 1 ‖(0 : EuclideanSpace ℝ (Fin 1))‖]
    let R : Fin 2 → ℝ := ![12, 100]
    (∀ t ∈ Icc (-1 : ℝ) 1, ‖semigroupCLM A t‖ ≤ 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ‖semigroupCLM B t‖ ≤ 1) ∧
      (∀ u v, ‖f (u, v)‖ ≤ 0 * ‖u‖ + (1 / 2 : ℝ) * ‖v‖ + 1) ∧
      (∀ u v, ‖g (u, v)‖ ≤ (1 / 2 : ℝ) * ‖u‖ + 0 * ‖v‖ + 1) ∧
      IsConvergentToZero M ∧
      (1 - M)⁻¹ *ᵥ η ≤ R ∧
      ¬ (M *ᵥ R + η ≤ R) ∧
      ∃ hf : Continuous f, ∃ hg : Continuous g,
        ∃ x ∈ Metric.closedBall (0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) 12,
        ∃ y ∈ controlBall (0 : ℝ) 1 zero_le_one (0 : EuclideanSpace ℝ (Fin 1)) 100,
          ¬ ‖opN₁ A B hf hg 1 1 zero_le_one 0 (x, y)‖ ≤ 12 := by
  intro e₀ f g A B M η R
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have hsem0 : ∀ t : ℝ, semigroupCLM (0 : Matrix (Fin 1) (Fin 1) ℝ) t = 1 := fun t ↦ by
    rw [semigroupCLM_def, map_zero (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)),
      smul_zero, NormedSpace.exp_zero]
  have hCA : ∀ t ∈ Icc (-1 : ℝ) 1, ‖semigroupCLM A t‖ ≤ 1 := fun t _ ↦ by
    dsimp [A]; rw [hsem0 t]; exact ContinuousLinearMap.norm_id_le
  have hCB : ∀ t ∈ Icc (-1 : ℝ) 1, ‖semigroupCLM B t‖ ≤ 1 := fun t _ ↦ by
    dsimp [B]; rw [hsem0 t]; exact ContinuousLinearMap.norm_id_le
  have hf_gr : ∀ u v, ‖f (u, v)‖ ≤ 0 * ‖u‖ + (1 / 2 : ℝ) * ‖v‖ + 1 := fun u v ↦ by
    dsimp [f]
    calc ‖(1 / 2 : ℝ) • v + e₀‖ ≤ ‖(1 / 2 : ℝ) • v‖ + ‖e₀‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖v‖ + 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm]
      _ = 0 * ‖u‖ + (1 / 2 : ℝ) * ‖v‖ + 1 := by ring
  have hg_gr : ∀ u v, ‖g (u, v)‖ ≤ (1 / 2 : ℝ) * ‖u‖ + 0 * ‖v‖ + 1 := fun u v ↦ by
    dsimp [g]
    calc ‖(1 / 2 : ℝ) • u + e₀‖ ≤ ‖(1 / 2 : ℝ) • u‖ + ‖e₀‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖u‖ + 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm]
      _ = (1 / 2 : ℝ) * ‖u‖ + 0 * ‖v‖ + 1 := by ring
  have hM_nn : ∀ i j, 0 ≤ M i j :=
    mcMatrix_nonneg zero_le_one zero_le_one zero_le_one zero_le_one
      le_rfl (by norm_num) (by norm_num) le_rfl 0
  have hM_conv : IsConvergentToZero M := by
    rw [isConvergentToZero_fin_two_iff hM_nn]
    simp only [M, mcMatrix_zero_zero, mcMatrix_zero_one, mcMatrix_one_zero, mcMatrix_one_one,
      mcA11_def, mcA12_def, mcA21_def, mcA22_def, expDiffDiv_zero, oneSubExpNegDiv_zero]
    norm_num
  have hM_entries :
      M 0 0 = 1 / 2 ∧ M 0 1 = 1 / 2 ∧ M 1 0 = 1 / 2 ∧ M 1 1 = 0 := by
    simp only [M, mcMatrix_zero_zero, mcMatrix_zero_one, mcMatrix_one_zero, mcMatrix_one_one,
      mcA11_def, mcA12_def, mcA21_def, mcA22_def, expDiffDiv_zero, oneSubExpNegDiv_zero]
    norm_num
  have hdet_pos : (1 - M).det = 1 / 4 := by
    rw [det_one_sub_fin_two, hM_entries.1, hM_entries.2.1, hM_entries.2.2.1, hM_entries.2.2.2]
    norm_num
  have hη_vals : η 0 = 2 ∧ η 1 = 1 := by
    simp [η, mcEta1_def, mcEta2_def]
    norm_num
  have hinv_le : (1 - M)⁻¹ *ᵥ η ≤ R := by
    rw [inv_one_sub_fin_two_eq M (by linarith : (1 - M).det ≠ 0)]
    intro i
    fin_cases i <;>
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hdet_pos,
          hM_entries.1, hM_entries.2.1, hM_entries.2.2.1, hM_entries.2.2.2,
          hη_vals.1, hη_vals.2]
        norm_num [R]
  have hnot_inv : ¬ (M *ᵥ R + η ≤ R) := by
    intro hle
    have h0 := hle 0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hM_entries.1, hM_entries.2.1,
      hη_vals.1, R] at h0
    norm_num at h0
  refine ⟨hCA, hCB, hf_gr, hg_gr, hM_conv, hinv_le, hnot_inv, ?_⟩
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  refine ⟨hf, hg, 0, Metric.mem_closedBall_self (by norm_num), ?_⟩
  let y : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
    ⟨fun t ↦ (100 * (t : ℝ)) • e₀, by fun_prop⟩
  have hy_mem : y ∈ controlBall (0 : ℝ) 1 zero_le_one (0 : EuclideanSpace ℝ (Fin 1)) 100 := by
    refine ⟨?_, ?_⟩
    · simp [y]
    · rw [mem_bieleckiBall_iff, bieleckiNorm_zero_weight]
      refine (ContinuousMap.norm_le y (by norm_num)).mpr fun t ↦ ?_
      change ‖(100 * (t : ℝ)) • e₀‖ ≤ 100
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) t.2.1), he₀_norm, mul_one]
      linarith [t.2.2]
  refine ⟨y, hy_mem, ?_⟩
  intro hle
  have h0_le : ‖opN₁ A B hf hg 1 1 zero_le_one 0 (0, y) ⟨0, le_rfl, zero_le_one⟩‖ ≤ 12 :=
    ((opN₁ A B hf hg 1 1 zero_le_one 0 (0, y)).norm_coe_le_norm
      ⟨0, le_rfl, zero_le_one⟩).trans hle
  have h0_eq :
      opN₁ A B hf hg 1 1 zero_le_one 0 (0, y) ⟨0, le_rfl, zero_le_one⟩ = (-25 : ℝ) • e₀ := by
    rw [opN₁_apply, opN₁Value_def]
    have hg_int : (∫ s in (0 : ℝ)..1,
        semigroupCLM A (0 - 1) (semigroupCLM B (1 - s)
          (g ((0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) (projIcc 0 1 zero_le_one s),
            y (projIcc 0 1 zero_le_one s))))) = e₀ := by
      have hcongr : (fun s : ℝ ↦ semigroupCLM A (0 - 1) (semigroupCLM B (1 - s)
          (g ((0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) (projIcc 0 1 zero_le_one s),
            y (projIcc 0 1 zero_le_one s))))) = fun _ ↦ e₀ := by
        ext1 s
        dsimp [A, B, g]
        rw [hsem0, hsem0]
        simp
      rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]
    have hf_int : (∫ s in (0 : ℝ)..1,
        semigroupCLM A (0 - s)
          (f ((0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) (projIcc 0 1 zero_le_one s),
            y (projIcc 0 1 zero_le_one s)))) = (26 : ℝ) • e₀ := by
      have hcongr : EqOn (fun s : ℝ ↦ semigroupCLM A (0 - s)
          (f ((0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) (projIcc 0 1 zero_le_one s),
            y (projIcc 0 1 zero_le_one s))))
          (fun s : ℝ ↦ (50 * s + 1) • e₀) (uIcc 0 1) := fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        dsimp [A, f, y]
        rw [hsem0, one_apply_eq_self, projIcc_of_mem zero_le_one hs]
        change (1 / 2 : ℝ) • ((100 * s) • e₀) + e₀ = (50 * s + 1) • e₀
        rw [smul_smul, add_smul, one_smul]
        congr 2
        ring
      rw [intervalIntegral.integral_congr hcongr]
      have hlin : (fun s : ℝ ↦ (50 * s + 1) • e₀) = fun s : ℝ ↦ (50 * s) • e₀ + (1 : ℝ) • e₀ := by
        ext1 s; rw [add_smul]
      rw [hlin, intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
      have hid_int : (∫ s in (0 : ℝ)..1, 50 * s) = 25 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        norm_num
      have h1_int : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
      rw [hid_int, h1_int, ← add_smul]
      norm_num
    change (1 : ℝ) • semigroupCLM A (0 - 1) (semigroupCLM B 1 (0 : EuclideanSpace ℝ (Fin 1))) +
        (1 : ℝ) • (∫ s in (0 : ℝ)..1,
          semigroupCLM A (0 - 1) (semigroupCLM B (1 - s)
            (g ((0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) (projIcc 0 1 zero_le_one s),
              y (projIcc 0 1 zero_le_one s))))) -
        (∫ s in (0 : ℝ)..1,
          semigroupCLM A (0 - s)
            (f ((0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) (projIcc 0 1 zero_le_one s),
              y (projIcc 0 1 zero_le_one s)))) = (-25 : ℝ) • e₀
    have hzero_term :
        semigroupCLM A (0 - 1) (semigroupCLM B 1 (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
      rw [map_zero, map_zero]
    rw [hzero_term, smul_zero, zero_add, hg_int, one_smul, hf_int]
    calc e₀ - (26 : ℝ) • e₀ = (1 : ℝ) • e₀ - (26 : ℝ) • e₀ := by rw [one_smul]
      _ = (1 - 26 : ℝ) • e₀ := (sub_smul (1 : ℝ) (26 : ℝ) e₀).symm
      _ = (-25 : ℝ) • e₀ := by norm_num
  rw [h0_eq, norm_smul, Real.norm_of_nonpos (by norm_num), he₀_norm] at h0_le
  norm_num at h0_le

end Erratum2

section AvramescuSection25

private lemma growth_of_lip_snd_of_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c d δ : ℝ} (hg_lip₂ : ∀ u v v', ‖g (u, v) - g (u, v')‖ ≤ d * ‖v - v'‖)
    (hg_zero : ∀ u, ‖g (u, 0)‖ ≤ c * ‖u‖ + δ) :
    ∀ u v, ‖g (u, v)‖ ≤ c * ‖u‖ + d * ‖v‖ + δ := fun u v ↦ by
  calc ‖g (u, v)‖ = ‖(g (u, v) - g (u, 0)) + g (u, 0)‖ := by rw [sub_add_cancel]
    _ ≤ ‖g (u, v) - g (u, 0)‖ + ‖g (u, 0)‖ := norm_add_le _ _
    _ ≤ d * ‖v - 0‖ + (c * ‖u‖ + δ) := add_le_add (hg_lip₂ u v 0) (hg_zero u)
    _ = c * ‖u‖ + d * ‖v‖ + δ := by rw [sub_zero]; ring

/-- Avramescu existence: under `0 < T`, `0 < k`, continuous `f, g`, linear growth on `f`,
global `d`-Lipschitz dependence of `g` in `y` with `‖g(u, 0)‖ ≤ c‖u‖ + δ`, and `∃ θ ≥ 0` with
`mcMatrix T k C_A C_B a b c d θ` convergent to zero, there exists a classical `C¹` solution `(x, y)`
with `y(0) = β`. -/
theorem mutualControl_avramescu_exists {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) {T k C_A C_B a b c d γ δ : ℝ}
    (hT : 0 < T) (hk : 0 < k)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hf_gr : ∀ u v, ‖f (u, v)‖ ≤ a * ‖u‖ + b * ‖v‖ + γ)
    (hg_lip₂ : ∀ u v v', ‖g (u, v) - g (u, v')‖ ≤ d * ‖v - v'‖)
    (hg_zero : ∀ u, ‖g (u, 0)‖ ≤ c * ‖u‖ + δ)
    (hconv : ∃ θ ≥ 0, IsConvergentToZero (mcMatrix T k C_A C_B a b c d θ))
    (β : EuclideanSpace ℝ (Fin n)) :
    ∃ x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)),
      IsMutualControlDiffSol A B f g T k hT β x y := by
  obtain ⟨θ, hθ, hM_conv⟩ := hconv
  have hg_gr := growth_of_lip_snd_of_zero hg_lip₂ hg_zero
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT.le hCA
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT.le hCB
  let M := mcMatrix T k C_A C_B a b c d θ
  let η : Fin 2 → ℝ := ![mcEta1 T k C_A C_B γ δ ‖β‖, mcEta2 T C_B δ ‖β‖]
  let R : Fin 2 → ℝ := (1 - M)⁻¹ *ᵥ ![mcEta1 T k C_A C_B γ δ ‖β‖ + 0, mcEta2 T C_B δ ‖β‖ + 0]
  obtain ⟨hR_nn, _, _, hinv₀, hinv₁, hCB_le⟩ := exists_mc_invariant_radii hT.le hk.le hCA0 hCB0
    ha hb hc hd hγ hδ hM_conv ‖β‖ 0 (norm_nonneg β) le_rfl
  let R₁ : ℝ := R 0
  let R₂ : ℝ := R 1
  have hR₁ : 0 ≤ R₁ := hR_nn 0
  have hR₂ : 0 ≤ R₂ := hR_nn 1
  have hβR₂ : ‖β‖ ≤ R₂ := (norm_le_mul_of_semigroupCLM_bound hT.le hCB β).trans hCB_le
  let E := EuclideanSpace ℝ (Fin n)
  let Y := C(Icc (0 : ℝ) T, E)
  let W := bieleckiRescale E θ T
  let D₁ : Set Y := Metric.closedBall 0 R₁
  let S₂ : Set Y := controlPathSet T hT.le β ∩ Metric.closedBall 0 R₂
  let D₂ := {w : Y // w ∈ S₂}
  have hD₁_closed : IsClosed D₁ := Metric.isClosed_closedBall
  have hD₁_conv : Convex ℝ D₁ := convex_closedBall 0 R₁
  have hD₁_ne : D₁.Nonempty := ⟨0, Metric.mem_closedBall_self hR₁⟩
  have hS₂_closed : IsClosed S₂ :=
    (isClosed_controlPathSet T hT.le β).inter Metric.isClosed_closedBall
  have : CompleteSpace D₂ := hS₂_closed.completeSpace_coe
  have hconst_mem : W (ContinuousMap.const (Icc (0 : ℝ) T) β) ∈ S₂ := by
    refine ⟨(bieleckiRescale_mem_controlPathSet_iff θ T hT.le β _).mpr
      (const_mem_controlPathSet T hT.le β), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← bieleckiNorm_def]
    exact const_mem_bieleckiBall hθ hβR₂
  have : Nonempty D₂ := ⟨⟨W (ContinuousMap.const (Icc (0 : ℝ) T) β), hconst_mem⟩⟩
  have hw_symm_mem : ∀ w : D₂, W.symm w.1 ∈ controlBall θ T hT.le β R₂ := fun w ↦ by
    refine ⟨(bieleckiRescale_symm_mem_controlPathSet_iff θ T hT.le β w.1).mpr w.2.1, ?_⟩
    rw [mem_bieleckiBall_iff, bieleckiNorm_symm]
    simpa only [Metric.mem_closedBall, dist_zero_right] using w.2.2
  have hN1_mem : ∀ x : D₁, ∀ w : D₂,
      opN₁ A B hf hg T k hT.le β (x.1, W.symm w.1) ∈ D₁ := fun x w ↦ by
    have hx : ‖x.1‖ ≤ R₁ := by simpa only [D₁, Metric.mem_closedBall, dist_zero_right] using x.2
    have hw : bieleckiNorm θ T (W.symm w.1) ≤ R₂ := (hw_symm_mem w).2
    have hg1 := opN₁_growth_le A B hf hg hT.le hk.le hCA hCB ha hb hγ hc hd hδ
      hf_gr hg_gr β x.1 (W.symm w.1) (θ := θ)
    have hmon : mcA11 T k C_A C_B a c * ‖x.1‖ +
        (mcA12 k C_A C_B b d * expDiffDiv T θ) * bieleckiNorm θ T (W.symm w.1) +
        mcEta1 T k C_A C_B γ δ ‖β‖ ≤
        M 0 0 * R₁ + M 0 1 * R₂ + η 0 := by
      refine add_le_add (add_le_add ?_ ?_) le_rfl
      · exact mul_le_mul_of_nonneg_left hx (mcA11_nonneg hT.le hk.le hCA0 hCB0 ha hc)
      · exact mul_le_mul_of_nonneg_left hw
          (mul_nonneg (mcA12_nonneg hk.le hCA0 hCB0 hb hd) (expDiffDiv_nonneg hT.le θ))
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hg1.trans (hmon.trans hinv₀)
  have hN2_mem : ∀ x : D₁, ∀ w : D₂,
      W (opN₂ B hg T hT.le β (x.1, W.symm w.1)) ∈ S₂ := fun x w ↦ by
    have hx : ‖x.1‖ ≤ R₁ := by simpa only [D₁, Metric.mem_closedBall, dist_zero_right] using x.2
    have hw : bieleckiNorm θ T (W.symm w.1) ≤ R₂ := (hw_symm_mem w).2
    refine ⟨(bieleckiRescale_mem_controlPathSet_iff θ T hT.le β _).mpr
      (opN₂_mem_controlPathSet B hg T hT.le β x.1 (W.symm w.1)), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← bieleckiNorm_def]
    have hg2 := opN₂_growth_bielecki_le B hg hT.le hθ hCB hc hd hδ hg_gr β x.1 (W.symm w.1)
    have hmon : mcA21 T C_B c * ‖x.1‖ +
        (mcA22 C_B d * oneSubExpNegDiv T θ) * bieleckiNorm θ T (W.symm w.1) +
        mcEta2 T C_B δ ‖β‖ ≤
        M 1 0 * R₁ + M 1 1 * R₂ + η 1 := by
      refine add_le_add (add_le_add ?_ ?_) le_rfl
      · exact mul_le_mul_of_nonneg_left hx (mcA21_nonneg hT.le hCB0 hc)
      · exact mul_le_mul_of_nonneg_left hw
          (mul_nonneg (mcA22_nonneg hCB0 hd) (oneSubExpNegDiv_nonneg hT.le θ))
    exact hg2.trans (hmon.trans hinv₁)
  let F₁ : D₁ × D₂ → D₁ := fun q ↦
    ⟨opN₁ A B hf hg T k hT.le β (q.1.1, W.symm q.2.1), hN1_mem q.1 q.2⟩
  let F₂ : D₁ × D₂ → D₂ := fun q ↦
    ⟨W (opN₂ B hg T hT.le β (q.1.1, W.symm q.2.1)), hN2_mem q.1 q.2⟩
  have hF₁_cont : Continuous F₁ := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_opN₁ A B hf hg T k hT.le β).comp ?_
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (W.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hF₂_cont : Continuous F₂ := by
    refine Continuous.subtype_mk ?_ _
    refine W.continuous.comp ((continuous_opN₂ B hg T hT.le β).comp ?_)
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (W.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hF₁_comp : IsCompact (closure (Subtype.val '' Set.range F₁)) := by
    have hK := isCompact_closure_opN₁_image A B hf hg T k hT.le hθ β R₁ R₂
    refine hK.of_isClosed_subset isClosed_closure (closure_mono ?_)
    rintro _ ⟨_, ⟨⟨x, w⟩, rfl⟩, rfl⟩
    exact ⟨(x.1, W.symm w.1), ⟨x.2, (hw_symm_mem w).2⟩, rfl⟩
  let L : ℝ := d * C_B * oneSubExpNegDiv T θ
  have hM_nn := mcMatrix_nonneg hT.le hk.le hCA0 hCB0 ha hb hc hd θ
  have hM_fin2 := (isConvergentToZero_fin_two_iff hM_nn).mp hM_conv
  have hL_mem : L ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (mul_nonneg hd hCB0) (oneSubExpNegDiv_nonneg hT.le θ), ?_⟩
    simpa only [L, M, mcMatrix_one_one, mcA22_def] using hM_fin2.2.1
  have hF₂_contr : ∀ (x : D₁) (w w' : D₂), dist (F₂ (x, w)) (F₂ (x, w')) ≤ L * dist w w' := by
    intro x w w'
    rw [Subtype.dist_eq, dist_eq_norm]
    change ‖W (opN₂ B hg T hT.le β (x.1, W.symm w.1)) -
        W (opN₂ B hg T hT.le β (x.1, W.symm w'.1))‖ ≤ _
    rw [← map_sub, ← bieleckiNorm_def]
    have h := opN₂_bielecki_sub_left_fixed_le B hg hT.le hθ hCB hd hg_lip₂ β
      x.1 (W.symm w.1) (W.symm w'.1)
    have hww' : bieleckiNorm θ T (W.symm w.1 - W.symm w'.1) = dist w w' := by
      rw [← map_sub W.symm w.1 w'.1, bieleckiNorm_symm, Subtype.dist_eq, dist_eq_norm]
    rwa [hww'] at h
  obtain ⟨⟨x, w⟩, hx_fix, hw_fix⟩ := avramescu_fixed_point hD₁_closed hD₁_conv hD₁_ne
    F₁ F₂ hF₁_cont hF₂_cont hF₁_comp hL_mem hF₂_contr
  have hx_fp : x.1 = opN₁ A B hf hg T k hT.le β (x.1, W.symm w.1) :=
    (congrArg Subtype.val hx_fix).symm
  have hw_fp : W.symm w.1 = opN₂ B hg T hT.le β (x.1, W.symm w.1) := by
    have h := congrArg (fun z : D₂ ↦ W.symm z.1) hw_fix
    simpa only [F₂, ContinuousLinearEquiv.symm_apply_apply] using h.symm
  exact ⟨x.1, W.symm w.1,
    (isMutualControlDiffSol_iff_fixedPoint A B hf hg T k hT β x.1 (W.symm w.1)).mpr
      ⟨hx_fp, hw_fp⟩⟩

/-- Partial uniqueness in the second component: whenever `(x, y)` and `(x, y')` are classical
`C¹` mutual control solutions sharing `x`, `g` is `d`-Lipschitz in its second argument, and
`d * C_B * oneSubExpNegDiv T θ < 1`, one has `y = y'`. -/
theorem mutualControl_avramescu_partial_unique_of_lt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) {T k C_B d θ : ℝ}
    (hT : 0 < T) (hθ : 0 ≤ θ) (hd : 0 ≤ d)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (hg_lip₂ : ∀ u v v', ‖g (u, v) - g (u, v')‖ ≤ d * ‖v - v'‖)
    (hL : d * C_B * oneSubExpNegDiv T θ < 1)
    {β : EuclideanSpace ℝ (Fin n)} {x y y' : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))}
    (hsol : IsMutualControlDiffSol A B f g T k hT β x y)
    (hsol' : IsMutualControlDiffSol A B f g T k hT β x y') :
    y = y' := by
  let E := EuclideanSpace ℝ (Fin n)
  let Y := C(Icc (0 : ℝ) T, E)
  let W := bieleckiRescale E θ T
  have hy_fp : y = opN₂ B hg T hT.le β (x, y) :=
    ((isMutualControlDiffSol_iff_fixedPoint A B hf hg T k hT β x y).mp hsol).2
  have hy'_fp : y' = opN₂ B hg T hT.le β (x, y') :=
    ((isMutualControlDiffSol_iff_fixedPoint A B hf hg T k hT β x y').mp hsol').2
  let N₂ : Y × Y → Y := fun q ↦ W (opN₂ B hg T hT.le β (q.1, W.symm q.2))
  have hcontr : ∀ w w' : Y, dist (N₂ (x, w)) (N₂ (x, w')) ≤
      (d * C_B * oneSubExpNegDiv T θ) * dist w w' := fun w w' ↦ by
    rw [dist_eq_norm]
    change ‖W (opN₂ B hg T hT.le β (x, W.symm w)) -
        W (opN₂ B hg T hT.le β (x, W.symm w'))‖ ≤ _
    rw [← map_sub, ← bieleckiNorm_def]
    have h := opN₂_bielecki_sub_left_fixed_le B hg hT.le hθ hCB hd hg_lip₂ β
      x (W.symm w) (W.symm w')
    have hww' : bieleckiNorm θ T (W.symm w - W.symm w') = dist w w' := by
      rw [← map_sub W.symm w w', bieleckiNorm_symm, dist_eq_norm]
    rwa [hww'] at h
  have hW_fix : N₂ (x, W y) = W y := by
    change W (opN₂ B hg T hT.le β (x, W.symm (W y))) = W y
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg W hy_fp.symm
  have hW_fix' : N₂ (x, W y') = W y' := by
    change W (opN₂ B hg T hT.le β (x, W.symm (W y'))) = W y'
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg W hy'_fp.symm
  have hW_eq := avramescu_partial_unique N₂ hL x hcontr hW_fix hW_fix'
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using congrArg W.symm hW_eq

/-- Partial uniqueness in the second component: under the convergence-to-zero condition on
`mcMatrix T k C_A C_B a b c d θ` and `d`-Lipschitz dependence of `g` in `y`, two classical
`C¹` mutual control solutions `(x, y)` and `(x, y')` sharing `x` satisfy `y = y'`. -/
theorem mutualControl_avramescu_partial_unique {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) {T k C_A C_B a b c d : ℝ}
    (hT : 0 < T) (hk : 0 < k)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hg_lip₂ : ∀ u v v', ‖g (u, v) - g (u, v')‖ ≤ d * ‖v - v'‖)
    (hconv : ∃ θ ≥ 0, IsConvergentToZero (mcMatrix T k C_A C_B a b c d θ))
    {β : EuclideanSpace ℝ (Fin n)} {x y y' : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))}
    (hsol : IsMutualControlDiffSol A B f g T k hT β x y)
    (hsol' : IsMutualControlDiffSol A B f g T k hT β x y') :
    y = y' := by
  obtain ⟨θ, hθ, hM_conv⟩ := hconv
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT.le hCA
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT.le hCB
  have hM_nn := mcMatrix_nonneg hT.le hk.le hCA0 hCB0 ha hb hc hd θ
  have hL : d * C_B * oneSubExpNegDiv T θ < 1 := by
    simpa only [mcMatrix_one_one, mcA22_def] using
      ((isConvergentToZero_fin_two_iff hM_nn).mp hM_conv).2.1
  exact mutualControl_avramescu_partial_unique_of_lt A B hf hg hT hθ hd hCB hg_lip₂ hL hsol hsol'

end AvramescuSection25

section NonVacuityBenchmarks

/-- Componentwise sine nonlinearity on `ℝ²`. -/
noncomputable def sinVec (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ Real.sin (u i))

/-- Definitional equation for `Papers.«arxiv-2407.21131».sinVec`. -/
lemma sinVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    sinVec u = WithLp.toLp 2 (fun i ↦ Real.sin (u i)) := rfl

@[simp, grind =] theorem sinVec_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    sinVec u i = Real.sin (u i) := rfl

private lemma continuous_sinVec : Continuous sinVec := by
  change Continuous ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
    fun u : EuclideanSpace ℝ (Fin 2) ↦ fun i ↦ Real.sin (u i))
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ Real.continuous_sin.comp (EuclideanSpace.proj i).continuous)

private lemma norm_sinVec_sub_le (u u' : EuclideanSpace ℝ (Fin 2)) :
    ‖sinVec u - sinVec u'‖ ≤ ‖u - u'‖ := by
  have hcomp : ∀ i : Fin 2, ‖sinVec u i - sinVec u' i‖ ≤ ‖u i - u' i‖ := fun i ↦ by
    simp only [sinVec_apply]
    have hder : ∀ r ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt Real.sin (Real.cos r) Set.univ r :=
      fun r _ ↦ (Real.hasDerivAt_sin r).hasDerivWithinAt
    have hbd : ∀ r ∈ (Set.univ : Set ℝ), ‖Real.cos r‖ ≤ (1 : ℝ) := fun r _ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one r
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
      (Set.mem_univ (u' i)) (Set.mem_univ (u i))
    simpa only [one_mul] using hmvt
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : sinVec u i - sinVec u' i = (sinVec u - sinVec u') i := rfl
  have h2 : u i - u' i = (u - u') i := rfl
  have hci := hcomp i
  rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs] at hci
  exact sq_le_sq.mpr hci

/-- Continuous non-Lipschitz radial square-root nonlinearity on `ℝ²`. -/
noncomputable def sqrtGate (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ ↦ Real.sqrt ‖u‖)

/-- Definitional equation for `Papers.«arxiv-2407.21131».sqrtGate`. -/
lemma sqrtGate_def (u : EuclideanSpace ℝ (Fin 2)) :
    sqrtGate u = WithLp.toLp 2 (fun _ ↦ Real.sqrt ‖u‖) := rfl

@[simp, grind =] theorem sqrtGate_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    sqrtGate u i = Real.sqrt ‖u‖ := rfl

private lemma continuous_sqrtGate : Continuous sqrtGate := by
  change Continuous ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
    fun u : EuclideanSpace ℝ (Fin 2) ↦ fun _ ↦ Real.sqrt ‖u‖)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ Real.continuous_sqrt.comp continuous_norm)

private lemma norm_sqrtGate_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖sqrtGate u‖ = Real.sqrt 2 * Real.sqrt ‖u‖ := by
  have hsq : ‖sqrtGate u‖ ^ 2 = (Real.sqrt 2 * Real.sqrt ‖u‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (norm_nonneg u)]
    simp [sqrtGate_apply, Real.sq_sqrt (norm_nonneg u)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_sqrtGate_le (u : EuclideanSpace ℝ (Fin 2)) :
    ‖sqrtGate u‖ ≤ Real.sqrt 2 * (‖u‖ + 1) := by
  rw [norm_sqrtGate_eq]
  have hsqrt_le : Real.sqrt ‖u‖ ≤ ‖u‖ + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg u]
  exact mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg 2)

private lemma norm_smul_sqrtGate_le (u : EuclideanSpace ℝ (Fin 2)) :
    ‖(1 / 8 : ℝ) • sqrtGate u‖ ≤ (1 / 4 : ℝ) * ‖u‖ + 1 / 4 := by
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc (1 / 8 : ℝ) * ‖sqrtGate u‖
      ≤ (1 / 8 : ℝ) * (Real.sqrt 2 * (‖u‖ + 1)) :=
        mul_le_mul_of_nonneg_left (norm_sqrtGate_le u) (by norm_num)
    _ ≤ (1 / 8 : ℝ) * (2 * (‖u‖ + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrt2_lt.le (by positivity)) (by norm_num)
    _ = (1 / 4 : ℝ) * ‖u‖ + 1 / 4 := by ring

/-- Skew-symmetric `2 × 2` rotation generator `[[0, -1], [1, 0]]`. -/
def rotMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional equation for `Papers.«arxiv-2407.21131».rotMatrix2`. -/
lemma rotMatrix2_def :
    rotMatrix2 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => -1
        | 1, 0 => 1
        | 1, 1 => 0 := rfl

@[simp, grind =] lemma rotMatrix2_zero_zero : rotMatrix2 0 0 = 0 := rfl

@[simp, grind =] lemma rotMatrix2_zero_one : rotMatrix2 0 1 = -1 := rfl

@[simp, grind =] lemma rotMatrix2_one_zero : rotMatrix2 1 0 = 1 := rfl

@[simp, grind =] lemma rotMatrix2_one_one : rotMatrix2 1 1 = 0 := rfl

/-- Skew-symmetry of `rotMatrix2`. -/
theorem rotMatrix2_transpose : rotMatrix2ᵀ = -rotMatrix2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma norm_semigroupCLM_rotMatrix2_le (t : ℝ) : ‖semigroupCLM rotMatrix2 t‖ ≤ 1 :=
  norm_semigroupCLM_le_one_of_transpose_eq_neg rotMatrix2 rotMatrix2_transpose t

private lemma isConvergentToZero_mcMatrix_benchmark :
    IsConvergentToZero (mcMatrix 1 1 1 1 (1 / 4) 0 (1 / 4) (1 / 4) 0) := by
  have hM_nn : ∀ i j, 0 ≤ mcMatrix 1 1 1 1 (1 / 4) 0 (1 / 4) (1 / 4) 0 i j :=
    mcMatrix_nonneg zero_le_one zero_le_one zero_le_one zero_le_one
      (by norm_num) le_rfl (by norm_num) (by norm_num) 0
  rw [isConvergentToZero_fin_two_iff hM_nn]
  simp only [mcMatrix_zero_zero, mcMatrix_zero_one, mcMatrix_one_zero, mcMatrix_one_one,
    mcA11_def, mcA12_def, mcA21_def, mcA22_def, expDiffDiv_zero, oneSubExpNegDiv_zero]
  norm_num

/-- Non-vacuity coupled `n = 2` ODE benchmark for Perov existence and uniqueness with
`A = B = rotMatrix2`, `T = 0.98`, `k = 1 / 2`, and `sinVec` nonlinearities whose `mcMatrix`
does not converge at `θ = 0` yet converges at `θ = 0.3505`, yielding a unique classical `C¹`
solution for every `β : ℝ²`. -/
theorem perov_exampleOne_ode_benchmark (β : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (15 / 196 : ℝ) • sinVec p.1 + (61 / 200 : ℝ) • sinVec p.2
    let g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (45 / 98 : ℝ) • sinVec p.1 + (63 / 100 : ℝ) • sinVec p.2
    ¬ IsConvergentToZero (mcMatrix 0.98 (1 / 2) 1 1 (15 / 196) (61 / 200) (45 / 98) (63 / 100) 0) ∧
      IsConvergentToZero
        (mcMatrix 0.98 (1 / 2) 1 1 (15 / 196) (61 / 200) (45 / 98) (63 / 100) 0.3505) ∧
      ∃! p : C(Icc (0 : ℝ) 0.98, EuclideanSpace ℝ (Fin 2)) ×
          C(Icc (0 : ℝ) 0.98, EuclideanSpace ℝ (Fin 2)),
        IsMutualControlDiffSol rotMatrix2 rotMatrix2 f g 0.98 (1 / 2) (by norm_num) β p.1 p.2 := by
  intro f g
  have hmc : ∀ θ : ℝ, mcMatrix 0.98 (1 / 2) 1 1 (15 / 196) (61 / 200) (45 / 98) (63 / 100) θ =
      paramMatrix 0.98 0.3 0.62 0.45 0.63 θ := fun θ ↦ by
    rw [mcMatrix_def]
    congr 1 <;> simp only [mcA11_def, mcA12_def, mcA21_def, mcA22_def] <;> norm_num
  have hno0 : ¬ IsConvergentToZero
      (mcMatrix 0.98 (1 / 2) 1 1 (15 / 196) (61 / 200) (45 / 98) (63 / 100) 0) := by
    rw [hmc 0]
    exact exampleOne_not_isConvergentToZero_paramMatrix_zero
  have hyes : IsConvergentToZero
      (mcMatrix 0.98 (1 / 2) 1 1 (15 / 196) (61 / 200) (45 / 98) (63 / 100) 0.3505) := by
    rw [hmc 0.3505]
    exact exampleOne_paramMatrix_converges_at_theta0.2
  have hC : ∀ t ∈ Icc (-0.98 : ℝ) 0.98, ‖semigroupCLM rotMatrix2 t‖ ≤ 1 := fun t _ ↦
    norm_semigroupCLM_rotMatrix2_le t
  have hcomb : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ u u' v v' : EuclideanSpace ℝ (Fin 2),
      ‖(a • sinVec u + b • sinVec v) - (a • sinVec u' + b • sinVec v')‖ ≤
        a * ‖u - u'‖ + b * ‖v - v'‖ := fun a b ha hb u u' v v' ↦ by
    have hsub : (a • sinVec u + b • sinVec v) - (a • sinVec u' + b • sinVec v') =
        a • (sinVec u - sinVec u') + b • (sinVec v - sinVec v') := by module
    rw [hsub]
    calc ‖a • (sinVec u - sinVec u') + b • (sinVec v - sinVec v')‖
        ≤ ‖a • (sinVec u - sinVec u')‖ + ‖b • (sinVec v - sinVec v')‖ := norm_add_le _ _
      _ = a * ‖sinVec u - sinVec u'‖ + b * ‖sinVec v - sinVec v'‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * ‖u - u'‖ + b * ‖v - v'‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_sinVec_sub_le u u') ha)
            (mul_le_mul_of_nonneg_left (norm_sinVec_sub_le v v') hb)
  have hf_lip : ∀ u u' v v',
      ‖f (u, v) - f (u', v')‖ ≤ (15 / 196 : ℝ) * ‖u - u'‖ + (61 / 200 : ℝ) * ‖v - v'‖ :=
    fun u u' v v' ↦ hcomb (15 / 196) (61 / 200) (by norm_num) (by norm_num) u u' v v'
  have hg_lip : ∀ u u' v v',
      ‖g (u, v) - g (u', v')‖ ≤ (45 / 98 : ℝ) * ‖u - u'‖ + (63 / 100 : ℝ) * ‖v - v'‖ :=
    fun u u' v v' ↦ hcomb (45 / 98) (63 / 100) (by norm_num) (by norm_num) u u' v v'
  exact ⟨hno0, hyes, mutualControl_perov_existsUnique rotMatrix2 rotMatrix2 f g (by norm_num)
    (by norm_num) hC hC (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf_lip hg_lip
    ⟨0.3505, by norm_num, hyes⟩ β⟩

/-- **Schauder non-Lipschitz coupled `n = 2` ODE benchmark**:
for `A = B = [[0, -1], [1, 0]]`, `T = 1, k = 1`, `f(u, v) = (1/8) sqrtGate(u)`, and
`g(u, v) = (1/4) v + (1/8) sqrtGate(u)`, `f` is continuous and has linear growth while failing
any global Lipschitz bound at `0`, yet Schauder's theorem yields a classical `C¹` solution. -/
theorem schauder_nonLipschitz_benchmark (β : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (1 / 8 : ℝ) • sqrtGate p.1
    let g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (1 / 4 : ℝ) • p.2 + (1 / 8 : ℝ) • sqrtGate p.1
    (¬ ∃ L : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2), ‖f (u, 0) - f (0, 0)‖ ≤ L * ‖u - 0‖) ∧
      ∃ θ ≥ 0, ∃ R₁ ≥ 0, ∃ R₂ ≥ 0,
        ∃ x y : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)),
          IsMutualControlDiffSol rotMatrix2 rotMatrix2 f g 1 1 zero_lt_one β x y ∧
            ‖x‖ ≤ R₁ ∧ bieleckiNorm θ 1 y ≤ R₂ := by
  intro f g
  have hnot_lip : ¬ ∃ L : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖f (u, 0) - f (0, 0)‖ ≤ L * ‖u - 0‖ := by
    rintro ⟨L, hL⟩
    let r : ℝ := (1 / 8) / (max L 0 + 1)
    have hr_pos : 0 < r := by positivity
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r ^ 2, 0]
    have hu_norm : ‖u‖ = r ^ 2 := by
      have hsq : ‖u‖ ^ 2 = (r ^ 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [u, Fin.sum_univ_two]
      exact (sq_eq_sq₀ (norm_nonneg u) (sq_nonneg r)).mp hsq
    have hgate0 : sqrtGate 0 = 0 := by
      ext i
      simp [sqrtGate_apply]
    have hf0 : f (0, 0) = 0 := by simp [f, hgate0]
    have hfu : ‖f (u, 0)‖ = (Real.sqrt 2 / 8) * r := by
      dsimp [f]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_sqrtGate_eq, hu_norm,
        Real.sqrt_sq hr_pos.le]
      ring
    have hspec := hL u
    rw [hf0, sub_zero, sub_zero, hfu, hu_norm] at hspec
    have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hLr : L * r ^ 2 ≤ (max L 0 + 1) * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_left L 0]) (sq_nonneg r)
    have hr_mul : (max L 0 + 1) * r = 1 / 8 := by
      dsimp [r]; field_simp [(by positivity : max L 0 + 1 ≠ 0)]
    have hbound : (1 / 8 : ℝ) * r < (Real.sqrt 2 / 8) * r := by nlinarith
    have hcontra : (1 / 8 : ℝ) * r < (1 / 8 : ℝ) * r := by
      calc (1 / 8 : ℝ) * r < (Real.sqrt 2 / 8) * r := hbound
        _ ≤ L * r ^ 2 := hspec
        _ ≤ (max L 0 + 1) * r ^ 2 := hLr
        _ = ((max L 0 + 1) * r) * r := by ring
        _ = (1 / 8 : ℝ) * r := by rw [hr_mul]
    exact lt_irrefl _ hcontra
  have hf : Continuous f := by
    change Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (1 / 8 : ℝ) • sqrtGate p.1
    exact (continuous_sqrtGate.comp continuous_fst).const_smul (1 / 8 : ℝ)
  have hg : Continuous g := by
    change Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (1 / 4 : ℝ) • p.2 + (1 / 8 : ℝ) • sqrtGate p.1
    exact (continuous_snd.const_smul (1 / 4 : ℝ)).add
      ((continuous_sqrtGate.comp continuous_fst).const_smul (1 / 8 : ℝ))
  have hf_gr : ∀ u v, ‖f (u, v)‖ ≤ (1 / 4 : ℝ) * ‖u‖ + 0 * ‖v‖ + (1 / 4 : ℝ) := fun u v ↦ by
    dsimp [f]
    linarith [norm_smul_sqrtGate_le u]
  have hg_gr : ∀ u v, ‖g (u, v)‖ ≤ (1 / 4 : ℝ) * ‖u‖ + (1 / 4 : ℝ) * ‖v‖ + (1 / 4 : ℝ) :=
    fun u v ↦ by
      dsimp [g]
      calc ‖(1 / 4 : ℝ) • v + (1 / 8 : ℝ) • sqrtGate u‖
          ≤ ‖(1 / 4 : ℝ) • v‖ + ‖(1 / 8 : ℝ) • sqrtGate u‖ := norm_add_le _ _
        _ ≤ (1 / 4 : ℝ) * ‖v‖ + ((1 / 4 : ℝ) * ‖u‖ + 1 / 4) := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            exact add_le_add le_rfl (norm_smul_sqrtGate_le u)
        _ = (1 / 4 : ℝ) * ‖u‖ + (1 / 4 : ℝ) * ‖v‖ + (1 / 4 : ℝ) := by ring
  have hC : ∀ t ∈ Icc (-1 : ℝ) 1, ‖semigroupCLM rotMatrix2 t‖ ≤ 1 := fun t _ ↦
    norm_semigroupCLM_rotMatrix2_le t
  obtain ⟨θ, hθ, R₁, hR₁, R₂, hR₂, x, y, hsol, hx, hy, _⟩ :=
    mutualControl_schauder_exists rotMatrix2 rotMatrix2 hf hg zero_lt_one zero_lt_one
      hC hC (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hf_gr hg_gr ⟨0, le_rfl, isConvergentToZero_mcMatrix_benchmark⟩ β
  exact ⟨hnot_lip, θ, hθ, R₁, hR₁, R₂, hR₂, x, y, hsol, hx, hy⟩

/-- **Avramescu mixed coupled `n = 2` ODE benchmark**:
with `A = B = rotMatrix2`, `T = 1, k = 1`, non-Lipschitz `f(u, v) = (1/8) sqrtGate(u)` and
mixed `g(u, v) = (1/4) sinVec(v) + (1/8) sqrtGate(u)` (non-Lipschitz in `u`, Lipschitz in `v`),
Avramescu's theorem yields a classical solution `(x, y)` whose control `y` is uniquely determined
by `x`. -/
theorem avramescu_mixed_benchmark (β : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (1 / 8 : ℝ) • sqrtGate p.1
    let g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (1 / 4 : ℝ) • sinVec p.2 + (1 / 8 : ℝ) • sqrtGate p.1
    ∃ x y : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)),
      IsMutualControlDiffSol rotMatrix2 rotMatrix2 f g 1 1 zero_lt_one β x y ∧
        ∀ y' : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)),
          IsMutualControlDiffSol rotMatrix2 rotMatrix2 f g 1 1 zero_lt_one β x y' → y' = y := by
  intro f g
  have hf : Continuous f := by
    change Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (1 / 8 : ℝ) • sqrtGate p.1
    exact (continuous_sqrtGate.comp continuous_fst).const_smul (1 / 8 : ℝ)
  have hg : Continuous g := by
    change Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (1 / 4 : ℝ) • sinVec p.2 + (1 / 8 : ℝ) • sqrtGate p.1
    exact ((continuous_sinVec.comp continuous_snd).const_smul (1 / 4 : ℝ)).add
      ((continuous_sqrtGate.comp continuous_fst).const_smul (1 / 8 : ℝ))
  have hf_gr : ∀ u v, ‖f (u, v)‖ ≤ (1 / 4 : ℝ) * ‖u‖ + 0 * ‖v‖ + (1 / 4 : ℝ) := fun u v ↦ by
    dsimp [f]; linarith [norm_smul_sqrtGate_le u]
  have hg_lip₂ : ∀ u v v', ‖g (u, v) - g (u, v')‖ ≤ (1 / 4 : ℝ) * ‖v - v'‖ := fun u v v' ↦ by
    dsimp [g]
    have hsub : ((1 / 4 : ℝ) • sinVec v + (1 / 8 : ℝ) • sqrtGate u) -
        ((1 / 4 : ℝ) • sinVec v' + (1 / 8 : ℝ) • sqrtGate u) =
        (1 / 4 : ℝ) • (sinVec v - sinVec v') := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_sinVec_sub_le v v') (by norm_num)
  have hg_zero : ∀ u, ‖g (u, 0)‖ ≤ (1 / 4 : ℝ) * ‖u‖ + (1 / 4 : ℝ) := fun u ↦ by
    have hsin0 : sinVec 0 = 0 := by ext i; simp [sinVec_apply]
    dsimp [g]
    rw [hsin0, smul_zero, zero_add]
    exact norm_smul_sqrtGate_le u
  have hC : ∀ t ∈ Icc (-1 : ℝ) 1, ‖semigroupCLM rotMatrix2 t‖ ≤ 1 := fun t _ ↦
    norm_semigroupCLM_rotMatrix2_le t
  obtain ⟨x, y, hsol⟩ := mutualControl_avramescu_exists rotMatrix2 rotMatrix2 hf hg zero_lt_one
    zero_lt_one hC hC (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hf_gr hg_lip₂ hg_zero ⟨0, le_rfl, isConvergentToZero_mcMatrix_benchmark⟩ β
  refine ⟨x, y, hsol, fun y' hy' ↦ ?_⟩
  exact mutualControl_avramescu_partial_unique rotMatrix2 rotMatrix2 hf hg zero_lt_one zero_lt_one
    hC hC (by norm_num) le_rfl (by norm_num) (by norm_num) hg_lip₂
    ⟨0, le_rfl, isConvergentToZero_mcMatrix_benchmark⟩ hy' hsol

end NonVacuityBenchmarks

end Papers.arxiv_2407_21131
