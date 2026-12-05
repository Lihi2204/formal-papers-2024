module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Abhishek, Thilo Strauss, Taufiquar
   Khan, "Simultaneous Estimation of Piecewise Constant Coefficients in Elliptic PDEs via
   Bayesian Level-Set Methods", arXiv:2404.11552 (v1), https://arxiv.org/abs/2404.11552.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Papers.arxiv_2404_11552.LevelSetAdmissibility

import Mathlib.Topology.Sequences

/-!
# Concatenated Forward Operator, Negative Log-Likelihood Potential, and Lemma 5.1

This module formalizes Eqs. `(2.7)`, `(5.1)`, `(5.3)`, repaired Eq. `(5.4)`, the uniform forward
bound `(5.7)`, and all three parts of Lemma 5.1:
1. Concatenated multi-flux forward operator `concatForwardOp` and level-set forward map
   `levelSetForwardMapG` $G(u_1, u_2)$.
2. Negative log-likelihood potential `potentialPhi` $\Phi(u_1, u_2; y)$ and normalizing constant
   `partitionZ` $Z(y)$.
3. Uniform forward bound `levelSetForwardBound` $\tilde{C} \ge 0$ in $|\cdot|_\Gamma$.
4. Lemma 5.1 (1)–(3): polynomial bound $K(\rho)$, $\mu^0$-almost-sure continuity of $G$ and
   $\Phi(\cdot, \cdot; y)$, and local Lipschitz continuity in $y$ with constant $\tilde{K}(\rho)$.

## Main declarations

* `Papers.«arxiv-2404.11552».concatForwardOp`, `Papers.«arxiv-2404.11552».levelSetForwardMapG`:
  multi-experiment boundary voltage forward operators (Eqs. `(2.7)`, `(5.1)`).
* `Papers.«arxiv-2404.11552».potentialPhi`, `Papers.«arxiv-2404.11552».partitionZ`:
  negative log-likelihood potential (Eq. `(5.3)`) and repaired partition function.
* `Papers.«arxiv-2404.11552».levelSetForwardBound`: uniform upper bound $\tilde{C}$ on
  $|G(u_1, u_2)|_\Gamma$.
* `Papers.«arxiv-2404.11552».lemma_5_1_part1`, `Papers.«arxiv-2404.11552».lemma_5_1_part2`,
  `Papers.«arxiv-2404.11552».lemma_5_1_part3`: Lemma 5.1.

## Source correspondence

* `interacttfssample.tex`:
  Section 2 (Eq. `(2.7)`), Section 5 (Eqs. `(5.1)`--`(5.4)` and Lemma 5.1).

## Formalization notes

Eq. (5.4) at `interacttfssample.tex:330` omits the minus sign inside `\exp(\Phi(u_1,u_2;y))`;
`partitionZ` uses the repaired integrand `\exp(-\Phi(u_1,u_2;y))` matching Eq. (5.8) and line 408
(see `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2404_11552

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

section ForwardAndPotential

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Concatenated multi-flux forward operator $\mathcal{G}(a, b) \in \mathbb{R}^{L \times J}$ of
Eq. (2.7), stacking `boundaryForwardOp D a b ... (F j)` across experiments
$j \in \mathrm{Fin}\,J$. -/
def concatForwardOp {L J : ℕ} (D : ElectrodeDomain E L)
    (F : Fin J → EuclideanSpace ℝ (Fin L)) (a b : Amb E → ℝ) {m M : ℝ} (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M) :
    EuclideanSpace ℝ (Fin L × Fin J) :=
  Matrix.blockVec fun j ↦
    boundaryForwardOp D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub (F j)

/-- Unfolding equation for `concatForwardOp`. -/
theorem concatForwardOp_def {L J : ℕ} (D : ElectrodeDomain E L)
    (F : Fin J → EuclideanSpace ℝ (Fin L)) (a b : Amb E → ℝ) {m M : ℝ} (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M) :
    concatForwardOp D F a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub =
      Matrix.blockVec fun j ↦
        boundaryForwardOp D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub (F j) := by rfl

/-- Level-set forward operator $G(u_1, u_2) = \mathcal{G}(H_1(u_1), H_2(u_2))$ of Eq. (5.1)
mapping pairs of continuous level-set functions $(u_1, u_2) \in C(\overline{\Omega})^2$ to
predicted multi-experiment boundary electrode voltages in $\mathbb{R}^{L \times J}$. -/
def levelSetForwardMapG {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :
    EuclideanSpace ℝ (Fin L × Fin J) :=
  let m := min (levelSetLowerBound S₁ bgVal₁) (levelSetLowerBound S₂ bgVal₂)
  let M := max (levelSetUpperBound S₁ bgVal₁) (levelSetUpperBound S₂ bgVal₂)
  let hm : 0 < m := lt_min (levelSetLowerBound_pos S₁ hbg₁) (levelSetLowerBound_pos S₂ hbg₂)
  let ha_meas := (measurable_levelSetMap D S₁ bgVal₁ p.1).aestronglyMeasurable
  let hb_meas := (measurable_levelSetMap D S₂ bgVal₂ p.2).aestronglyMeasurable
  let ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ levelSetMap D S₁ bgVal₁ p.1 x := by
    filter_upwards [ae_restrict_mem D.omega.isOpen.measurableSet] with x hx
    exact (min_le_left _ _).trans (levelSetMap_pos_and_le D S₁ hbg₁ p.1 hx).2.1
  let hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ levelSetMap D S₂ bgVal₂ p.2 x := by
    filter_upwards [ae_restrict_mem D.omega.isOpen.measurableSet] with x hx
    exact (min_le_right _ _).trans (levelSetMap_pos_and_le D S₂ hbg₂ p.2 hx).2.1
  let ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |levelSetMap D S₁ bgVal₁ p.1 x| ≤ M := by
    filter_upwards with _
    exact (abs_levelSetMap_le D S₁ hbg₁ p.1 _).trans (le_max_left _ _)
  let hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |levelSetMap D S₂ bgVal₂ p.2 x| ≤ M := by
    filter_upwards with _
    exact (abs_levelSetMap_le D S₂ hbg₂ p.2 _).trans (le_max_right _ _)
  concatForwardOp D F (levelSetMap D S₁ bgVal₁ p.1) (levelSetMap D S₂ bgVal₂ p.2)
    hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub

/-- Block-slice characterization of `levelSetForwardMapG`: each $j$-th block equals
`boundaryForwardOp` on `(H₁(u₁), H₂(u₂))` with flux `F j`. -/
@[simp]
theorem blockSlice_levelSetForwardMapG {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) (j : Fin J) :
    Matrix.blockSlice (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p) j =
      boundaryForwardOp D (levelSetMap D S₁ bgVal₁ p.1) (levelSetMap D S₂ bgVal₂ p.2)
        (lt_min (levelSetLowerBound_pos S₁ hbg₁) (levelSetLowerBound_pos S₂ hbg₂))
        (measurable_levelSetMap D S₁ bgVal₁ p.1).aestronglyMeasurable
        (measurable_levelSetMap D S₂ bgVal₂ p.2).aestronglyMeasurable
        ((ae_restrict_mem D.omega.isOpen.measurableSet).mono fun _ hx ↦
          (min_le_left _ _).trans (levelSetMap_pos_and_le D S₁ hbg₁ p.1 hx).2.1)
        ((ae_restrict_mem D.omega.isOpen.measurableSet).mono fun _ hx ↦
          (min_le_right _ _).trans (levelSetMap_pos_and_le D S₂ hbg₂ p.2 hx).2.1)
        (ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₁ hbg₁ p.1 x).trans (le_max_left _ _))
        (ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₂ hbg₂ p.2 x).trans (le_max_right _ _))
        (F j) := by
  dsimp [levelSetForwardMapG, concatForwardOp]
  rw [Matrix.blockSlice_blockVec]

/-- Negative log-likelihood potential $\Phi(u_1, u_2; y) = \frac{1}{2} |y - G(u_1, u_2)|_\Gamma^2$
of Eq. (5.3). -/
def potentialPhi {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (y : EuclideanSpace ℝ (Fin L × Fin J))
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) : ℝ :=
  (1 / 2 : ℝ) *
    gammaNorm Γ₀ hΓ₀ (y - levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p) ^ 2

/-- Unfolding equation for `potentialPhi`. -/
theorem potentialPhi_def {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (y : EuclideanSpace ℝ (Fin L × Fin J))
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :
    potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p =
      (1 / 2 : ℝ) *
        gammaNorm Γ₀ hΓ₀ (y - levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p) ^ 2 := by
  rfl

/-- Nonnegativity of `potentialPhi`. -/
theorem potentialPhi_nonneg {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (y : EuclideanSpace ℝ (Fin L × Fin J))
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :
    0 ≤ potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p := by
  rw [potentialPhi_def]
  positivity

/-- Normalizing constant $Z(y) = \int \exp(-\Phi(u_1, u_2; y))\,\mu^0(du_1, du_2)$ (repaired
Eq. (5.4) matching Eq. (5.8) and line 408). -/
def partitionZ {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    (μ₀ : Measure (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)))
    (y : EuclideanSpace ℝ (Fin L × Fin J)) : ℝ :=
  ProbabilityTheory.gibbsPartition μ₀
    (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y)

/-- Unfolding equation for `partitionZ`. -/
theorem partitionZ_def {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    (μ₀ : Measure (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)))
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₀ y =
      ProbabilityTheory.gibbsPartition μ₀
        (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y) := by rfl

end ForwardAndPotential

section Lemma51

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Uniform bound on `gammaNorm Γ₀ hΓ₀ (levelSetForwardMapG ... p)` over all continuous
level-set pairs $(u_1, u_2) \in C(\overline{\Omega})^2$ (Eq. (5.7) / Lemma 5.1). -/
theorem exists_gammaNorm_levelSetForwardMapG_le {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef) :
    ∃ C_tilde : ℝ, 0 ≤ C_tilde ∧
      ∀ p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ),
        gammaNorm Γ₀ hΓ₀ (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p) ≤ C_tilde := by
  obtain ⟨_, C_eq, _, _, hnorm⟩ := lemma_3_2_norm_equiv D
  obtain ⟨_, c_hi, _, hc_hi, hgam⟩ := gammaNorm_equiv Γ₀ hΓ₀
  let m := min (levelSetLowerBound S₁ bgVal₁) (levelSetLowerBound S₂ bgVal₂)
  have hm : 0 < m := lt_min (levelSetLowerBound_pos S₁ hbg₁) (levelSetLowerBound_pos S₂ hbg₂)
  have hmin_pos : 0 < min m (1 / 2) := lt_min hm (by norm_num)
  let B : Fin J → ℝ := fun j ↦ (‖F j‖ * C_eq ^ 2) / min m (1 / 2)
  have hB_nn : ∀ j, 0 ≤ B j := fun j ↦ by positivity
  let C_tilde : ℝ := c_hi * √(∑ j : Fin J, B j ^ 2)
  refine ⟨C_tilde, by positivity, fun p ↦ ?_⟩
  let Gp := levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p
  have h_eucl_sq : ‖Gp‖ ^ 2 ≤ ∑ j : Fin J, B j ^ 2 := by
    rw [Matrix.norm_sq_eq_sum_norm_sq_blockSlice]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have ha_meas : AEStronglyMeasurable (levelSetMap D S₁ bgVal₁ p.1) (volume.restrict D.omega) :=
      (measurable_levelSetMap D S₁ bgVal₁ p.1).aestronglyMeasurable
    have hb_meas : AEStronglyMeasurable (levelSetMap D S₂ bgVal₂ p.2) (volume.restrict D.omega) :=
      (measurable_levelSetMap D S₂ bgVal₂ p.2).aestronglyMeasurable
    have ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ levelSetMap D S₁ bgVal₁ p.1 x :=
      (ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
        (min_le_left _ _).trans (levelSetMap_pos_and_le D S₁ hbg₁ p.1 hx).2.1
    have hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ levelSetMap D S₂ bgVal₂ p.2 x :=
      (ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
        (min_le_right _ _).trans (levelSetMap_pos_and_le D S₂ hbg₂ p.2 hx).2.1
    have ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |levelSetMap D S₁ bgVal₁ p.1 x| ≤
        max (levelSetUpperBound S₁ bgVal₁) (levelSetUpperBound S₂ bgVal₂) :=
      ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₁ hbg₁ p.1 x).trans (le_max_left _ _)
    have hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |levelSetMap D S₂ bgVal₂ p.2 x| ≤
        max (levelSetUpperBound S₁ bgVal₁) (levelSetUpperBound S₂ bgVal₂) :=
      ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₂ hbg₂ p.2 x).trans (le_max_right _ _)
    let w := measurementOp D (levelSetMap D S₁ bgVal₁ p.1) (levelSetMap D S₂ bgVal₂ p.2) hm
      ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub (F j)
    have hw_star : starNorm D w ≤ (‖F j‖ * C_eq) / min m (1 / 2) := by
      have hcoerc := min_mul_starNormSq_le_dotBilinForm D
        (levelSetMap D S₁ bgVal₁ p.1) (levelSetMap D S₂ bgVal₂ p.2)
        ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub w
      change min m (1 / 2) * starNormSq D w ≤ dotBilinForm D
        (levelSetMap D S₁ bgVal₁ p.1) (levelSetMap D S₂ bgVal₂ p.2) _ _ _ _ w w at hcoerc
      rw [show w = measurementOp D (levelSetMap D S₁ bgVal₁ p.1) (levelSetMap D S₂ bgVal₂ p.2) hm
        ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub (F j) from rfl,
        measurementOp_spec, fluxFunctional_apply] at hcoerc
      have h_inner : ∑ l : Fin L, F j l * w.ofLp.2 l = ⟪F j, w.ofLp.2⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [mul_comm]
      have hflux : -∑ l : Fin L, F j l * w.ofLp.2 l ≤ ‖F j‖ * C_eq * starNorm D w := by
        calc -∑ l : Fin L, F j l * w.ofLp.2 l
            ≤ |-∑ l : Fin L, F j l * w.ofLp.2 l| := le_abs_self _
          _ = |⟪F j, w.ofLp.2⟫_ℝ| := by rw [abs_neg, h_inner]
          _ ≤ ‖F j‖ * ‖w.ofLp.2‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖F j‖ * hNorm D w :=
              mul_le_mul_of_nonneg_left (by rw [hNorm_def]; linarith [norm_nonneg w.ofLp.1])
                (norm_nonneg _)
          _ ≤ ‖F j‖ * (C_eq * starNorm D w) :=
              mul_le_mul_of_nonneg_left (hnorm w).2 (norm_nonneg _)
          _ = ‖F j‖ * C_eq * starNorm D w := by ring
      rw [le_div_iff₀ hmin_pos]
      rcases eq_or_lt_of_le (starNorm_nonneg D w) with hzero | hpos
      · rw [← hzero, zero_mul]; positivity
      · have hquad : (starNorm D w * min m (1 / 2)) * starNorm D w ≤
            (‖F j‖ * C_eq) * starNorm D w := by
          calc (starNorm D w * min m (1 / 2)) * starNorm D w
              = min m (1 / 2) * starNormSq D w := by rw [← sq_starNorm]; ring
            _ ≤ -∑ l : Fin L, F j l * w.ofLp.2 l := hcoerc
            _ ≤ ‖F j‖ * C_eq * starNorm D w := hflux
        exact le_of_mul_le_mul_right hquad hpos
    have hslice_le : ‖Matrix.blockSlice Gp j‖ ≤ B j := by
      calc ‖Matrix.blockSlice Gp j‖
          = ‖w.ofLp.2‖ := by
            dsimp [Gp]
            rw [blockSlice_levelSetForwardMapG, boundaryForwardOp_def, electrodeProj_apply]
            rfl
        _ ≤ hNorm D w := by rw [hNorm_def]; linarith [norm_nonneg w.ofLp.1]
        _ ≤ C_eq * starNorm D w := (hnorm w).2
        _ ≤ C_eq * ((‖F j‖ * C_eq) / min m (1 / 2)) :=
            mul_le_mul_of_nonneg_left hw_star (by positivity)
        _ = B j := by dsimp [B]; ring
    exact pow_le_pow_left₀ (norm_nonneg _) hslice_le 2
  have hnorm_le : ‖Gp‖ ≤ √(∑ j : Fin J, B j ^ 2) := by
    have hrt := Real.sqrt_le_sqrt h_eucl_sq
    rwa [Real.sqrt_sq (norm_nonneg Gp)] at hrt
  calc gammaNorm Γ₀ hΓ₀ Gp
      ≤ c_hi * ‖Gp‖ := (hgam Gp).2
    _ ≤ c_hi * √(∑ j : Fin J, B j ^ 2) := mul_le_mul_of_nonneg_left hnorm_le hc_hi.le

/-- Canonical uniform bound $\tilde{C} \ge 0$ on `gammaNorm Γ₀ hΓ₀ (levelSetForwardMapG ... p)`
over all $p \in C(\overline{\Omega})^2$. -/
def levelSetForwardBound {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef) : ℝ :=
  (exists_gammaNorm_levelSetForwardMapG_le D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀).choose

/-- Nonnegativity of `levelSetForwardBound`. -/
theorem levelSetForwardBound_nonneg {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef) :
    0 ≤ levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ :=
  (exists_gammaNorm_levelSetForwardMapG_le D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀).choose_spec.1

/-- Uniform upper bound of `gammaNorm` of `levelSetForwardMapG` by `levelSetForwardBound`. -/
theorem gammaNorm_levelSetForwardMapG_le_bound {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :
    gammaNorm Γ₀ hΓ₀ (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p) ≤
      levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ :=
  (exists_gammaNorm_levelSetForwardMapG_le D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀).choose_spec.2
    p

/-- Explicit polynomial upper bound for `potentialPhi` on `gammaNorm Γ₀ hΓ₀ y ≤ ρ`. -/
theorem potentialPhi_le_bound {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    {ρ : ℝ} {y : EuclideanSpace ℝ (Fin L × Fin J)} (hy : gammaNorm Γ₀ hΓ₀ y ≤ ρ)
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :
    potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p ≤
      levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ ^ 2 + ρ ^ 2 + 1 := by
  let C_tilde := levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  have hC_nn := levelSetForwardBound_nonneg D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  have hGp := gammaNorm_levelSetForwardMapG_le_bound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ p
  have htri : gammaNorm Γ₀ hΓ₀ (y - levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p) ≤
      ρ + C_tilde :=
    (gammaNorm_sub_le Γ₀ hΓ₀ y _).trans (add_le_add hy hGp)
  have hsq : gammaNorm Γ₀ hΓ₀ (y - levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p) ^ 2 ≤
      (ρ + C_tilde) ^ 2 :=
    pow_le_pow_left₀ (gammaNorm_nonneg _ _ _) htri 2
  rw [potentialPhi_def]
  nlinarith [sq_nonneg (ρ - C_tilde)]

/-- Explicit local Lipschitz estimate for `potentialPhi` in the observation `y`. -/
theorem abs_potentialPhi_sub_le_bound {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    {ρ : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin L × Fin J)}
    (hy₁ : gammaNorm Γ₀ hΓ₀ y₁ ≤ ρ) (hy₂ : gammaNorm Γ₀ hΓ₀ y₂ ≤ ρ)
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :
    |potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₁ p -
        potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₂ p| ≤
      (ρ + levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ + 1) *
        gammaNorm Γ₀ hΓ₀ (y₁ - y₂) := by
  let Gp := levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p
  let C_tilde := levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  have hGp := gammaNorm_levelSetForwardMapG_le_bound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ p
  let r₁ := y₁ - Gp
  let r₂ := y₂ - Gp
  have hr₁ : gammaNorm Γ₀ hΓ₀ r₁ ≤ ρ + C_tilde :=
    (gammaNorm_sub_le Γ₀ hΓ₀ y₁ Gp).trans (add_le_add hy₁ hGp)
  have hr₂ : gammaNorm Γ₀ hΓ₀ r₂ ≤ ρ + C_tilde :=
    (gammaNorm_sub_le Γ₀ hΓ₀ y₂ Gp).trans (add_le_add hy₂ hGp)
  have hdiff : r₁ - r₂ = y₁ - y₂ := by
    dsimp [r₁, r₂]; abel
  have hsum : gammaNorm Γ₀ hΓ₀ (r₁ + r₂) ≤ 2 * (ρ + C_tilde) := by
    calc gammaNorm Γ₀ hΓ₀ (r₁ + r₂)
        ≤ gammaNorm Γ₀ hΓ₀ r₁ + gammaNorm Γ₀ hΓ₀ r₂ := gammaNorm_add_le Γ₀ hΓ₀ r₁ r₂
      _ ≤ (ρ + C_tilde) + (ρ + C_tilde) := add_le_add hr₁ hr₂
      _ = 2 * (ρ + C_tilde) := by ring
  calc |potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₁ p -
          potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₂ p|
      = |(1 / 2 : ℝ) * (gammaNorm Γ₀ hΓ₀ r₁ ^ 2 - gammaNorm Γ₀ hΓ₀ r₂ ^ 2)| := by
        rw [potentialPhi_def, potentialPhi_def]
        dsimp [r₁, r₂, Gp]
        ring_nf
    _ = (1 / 2 : ℝ) * |gammaInner Γ₀ hΓ₀ (r₁ + r₂) (r₁ - r₂)| := by
        rw [gammaNorm_sq_sub_gammaNorm_sq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * (gammaNorm Γ₀ hΓ₀ (r₁ + r₂) * gammaNorm Γ₀ hΓ₀ (r₁ - r₂)) :=
        mul_le_mul_of_nonneg_left (abs_gammaInner_le Γ₀ hΓ₀ _ _) (by norm_num)
    _ = (1 / 2 : ℝ) * (gammaNorm Γ₀ hΓ₀ (r₁ + r₂) * gammaNorm Γ₀ hΓ₀ (y₁ - y₂)) := by
        rw [hdiff]
    _ ≤ (1 / 2 : ℝ) * ((2 * (ρ + C_tilde)) * gammaNorm Γ₀ hΓ₀ (y₁ - y₂)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsum (gammaNorm_nonneg Γ₀ hΓ₀ _)) (by norm_num)
    _ = (ρ + C_tilde) * gammaNorm Γ₀ hΓ₀ (y₁ - y₂) := by ring
    _ ≤ (ρ + C_tilde + 1) * gammaNorm Γ₀ hΓ₀ (y₁ - y₂) :=
        mul_le_mul_of_nonneg_right (lt_add_one _).le (gammaNorm_nonneg Γ₀ hΓ₀ _)

/-- **Lemma 5.1 (1)**: there exists a strictly positive continuous function
$K : \mathbb{R} \to \mathbb{R}$ such that $0 \le \Phi(u_1, u_2; y) \le K(\rho)$ whenever
$|y|_\Gamma < \rho$ (and in fact whenever $|y|_\Gamma \le \rho$). -/
theorem lemma_5_1_part1 {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef) :
    ∃ K : ℝ → ℝ, Continuous K ∧ (∀ ρ, 0 < K ρ) ∧
      ∀ (ρ : ℝ) (y : EuclideanSpace ℝ (Fin L × Fin J))
        (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)),
        gammaNorm Γ₀ hΓ₀ y ≤ ρ →
        0 ≤ potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p ∧
          potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p ≤ K ρ := by
  let C_tilde := levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  refine ⟨fun ρ ↦ C_tilde ^ 2 + ρ ^ 2 + 1, by fun_prop, fun ρ ↦ by positivity,
    fun ρ y p hy ↦ ⟨potentialPhi_nonneg _ _ _ _ _ _ _ _ _ _ _ _,
      potentialPhi_le_bound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ hy p⟩⟩

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    have hfun : (fun n ↦ ∑ i ∈ insert a s', f i n) = fun n ↦ f a n + ∑ i ∈ s', f i n := by
      ext n; exact Finset.sum_insert ha
    rw [hfun]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Lemma 5.1 (2)**: under a joint prior $\mu^0 = \mu_1 \times \mu_2$ whose
samples almost surely have zero-Lebesgue-measure level-set boundaries, $G$ and $\Phi(\cdot, \cdot;
y)$ are $\mu^0$-almost surely continuous on $C(\overline{\Omega}) \times C(\overline{\Omega})$. -/
theorem lemma_5_1_part2 {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ : Measure (C(closure D.omega.carrier, ℝ)))
    (μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    ∀ᵐ p ∂jointPrior μ₁ μ₂,
      ContinuousAt (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F) p ∧
        ∀ y : EuclideanSpace ℝ (Fin L × Fin J),
          ContinuousAt (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y) p := by
  have : CompactSpace (closure D.omega.carrier) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  filter_upwards [ae_jointPrior_tendstoInMeasure D S₁ S₂ bgVal₁ bgVal₂ μ₁ μ₂ h₁ h₂] with p hp
  have hG_at : ContinuousAt (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F) p := by
    rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
    intro p_n hp_n
    have hp1 : Tendsto (fun n ↦ (p_n n).1) atTop (𝓝 p.1) :=
      continuous_fst.continuousAt.tendsto.comp hp_n
    have hp2 : Tendsto (fun n ↦ (p_n n).2) atTop (𝓝 p.2) :=
      continuous_snd.continuousAt.tendsto.comp hp_n
    obtain ⟨ha_inm, hb_inm⟩ := hp (fun n ↦ (p_n n).1) (fun n ↦ (p_n n).2) hp1 hp2
    have h_slice : ∀ j : Fin J,
        Tendsto (fun n ↦ Matrix.blockSlice
          (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F (p_n n)) j)
          atTop (𝓝 (Matrix.blockSlice
          (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p) j)) := by
      intro j
      have h36 := theorem_3_6 D
        (levelSetMap D S₁ bgVal₁ p.1) (levelSetMap D S₂ bgVal₂ p.2)
        (fun n ↦ levelSetMap D S₁ bgVal₁ (p_n n).1) (fun n ↦ levelSetMap D S₂ bgVal₂ (p_n n).2)
        (lt_min (levelSetLowerBound_pos S₁ hbg₁) (levelSetLowerBound_pos S₂ hbg₂))
        (isAdmissibleParameter_levelSetMap D S₁ hbg₁ p.1)
        (isAdmissibleParameter_levelSetMap D S₂ hbg₂ p.2)
        (fun n ↦ isAdmissibleParameter_levelSetMap D S₁ hbg₁ (p_n n).1)
        (fun n ↦ isAdmissibleParameter_levelSetMap D S₂ hbg₂ (p_n n).2)
        ((ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
          (min_le_left _ _).trans (levelSetMap_pos_and_le D S₁ hbg₁ p.1 hx).2.1)
        ((ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
          (min_le_right _ _).trans (levelSetMap_pos_and_le D S₂ hbg₂ p.2 hx).2.1)
        (ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₁ hbg₁ p.1 x).trans (le_max_left _ _))
        (ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₂ hbg₂ p.2 x).trans (le_max_right _ _))
        (fun n ↦ (ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
          (min_le_left _ _).trans (levelSetMap_pos_and_le D S₁ hbg₁ (p_n n).1 hx).2.1)
        (fun n ↦ (ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
          (min_le_right _ _).trans (levelSetMap_pos_and_le D S₂ hbg₂ (p_n n).2 hx).2.1)
        (fun n ↦ ae_of_all _ fun x ↦
          (abs_levelSetMap_le D S₁ hbg₁ (p_n n).1 x).trans (le_max_left _ _))
        (fun n ↦ ae_of_all _ fun x ↦
          (abs_levelSetMap_le D S₂ hbg₂ (p_n n).2 x).trans (le_max_right _ _))
        ha_inm hb_inm (F j)
      have h_proj : Tendsto (fun n ↦
          boundaryForwardOp D (levelSetMap D S₁ bgVal₁ (p_n n).1)
            (levelSetMap D S₂ bgVal₂ (p_n n).2)
            (lt_min (levelSetLowerBound_pos S₁ hbg₁) (levelSetLowerBound_pos S₂ hbg₂))
            (measurable_levelSetMap D S₁ bgVal₁ (p_n n).1).aestronglyMeasurable
            (measurable_levelSetMap D S₂ bgVal₂ (p_n n).2).aestronglyMeasurable
            ((ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
              (min_le_left _ _).trans (levelSetMap_pos_and_le D S₁ hbg₁ (p_n n).1 hx).2.1)
            ((ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
              (min_le_right _ _).trans (levelSetMap_pos_and_le D S₂ hbg₂ (p_n n).2 hx).2.1)
            (ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₁ hbg₁ (p_n n).1 x).trans (le_max_left _ _))
            (ae_of_all _ fun x ↦
              (abs_levelSetMap_le D S₂ hbg₂ (p_n n).2 x).trans (le_max_right _ _))
            (F j))
          atTop (𝓝 (boundaryForwardOp D (levelSetMap D S₁ bgVal₁ p.1)
            (levelSetMap D S₂ bgVal₂ p.2)
            (lt_min (levelSetLowerBound_pos S₁ hbg₁) (levelSetLowerBound_pos S₂ hbg₂))
            (measurable_levelSetMap D S₁ bgVal₁ p.1).aestronglyMeasurable
            (measurable_levelSetMap D S₂ bgVal₂ p.2).aestronglyMeasurable
            ((ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
              (min_le_left _ _).trans (levelSetMap_pos_and_le D S₁ hbg₁ p.1 hx).2.1)
            ((ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
              (min_le_right _ _).trans (levelSetMap_pos_and_le D S₂ hbg₂ p.2 hx).2.1)
            (ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₁ hbg₁ p.1 x).trans (le_max_left _ _))
            (ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₂ hbg₂ p.2 x).trans (le_max_right _ _))
            (F j))) := by
        let w₀ := measurementOp D (levelSetMap D S₁ bgVal₁ p.1) (levelSetMap D S₂ bgVal₂ p.2)
          (lt_min (levelSetLowerBound_pos S₁ hbg₁) (levelSetLowerBound_pos S₂ hbg₂))
          (measurable_levelSetMap D S₁ bgVal₁ p.1).aestronglyMeasurable
          (measurable_levelSetMap D S₂ bgVal₂ p.2).aestronglyMeasurable
          ((ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
            (min_le_left _ _).trans (levelSetMap_pos_and_le D S₁ hbg₁ p.1 hx).2.1)
          ((ae_restrict_mem D.omega.isOpen.measurableSet).mono fun x hx ↦
            (min_le_right _ _).trans (levelSetMap_pos_and_le D S₂ hbg₂ p.2 hx).2.1)
          (ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₁ hbg₁ p.1 x).trans (le_max_left _ _))
          (ae_of_all _ fun x ↦ (abs_levelSetMap_le D S₂ hbg₂ p.2 x).trans (le_max_right _ _))
          (F j)
        have hsub := h36.2
        change Tendsto (fun n ↦ electrodeProj D _ - electrodeProj D w₀) atTop (𝓝 0) at hsub
        simp only [boundaryForwardOp_def]
        simpa only [sub_add_cancel, zero_add] using hsub.add_const (electrodeProj D w₀)
      simpa only [blockSlice_levelSetForwardMapG] using h_proj
    change Tendsto (fun n ↦ levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F (p_n n)) atTop
      (𝓝 (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tendsto : Tendsto (fun n ↦
        ‖levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F (p_n n) -
          levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p‖ ^ 2) atTop (𝓝 0) := by
      have h_sum_eq : (fun n ↦
          ‖levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F (p_n n) -
            levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p‖ ^ 2) =
          fun n ↦ ∑ j : Fin J,
            ‖Matrix.blockSlice (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F (p_n n)) j -
              Matrix.blockSlice
                (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p) j‖ ^ 2 := by
        ext n
        rw [Matrix.norm_sq_eq_sum_norm_sq_blockSlice]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.blockSlice_sub]
      rw [h_sum_eq]
      refine tendsto_finset_sum_zero Finset.univ fun j _ ↦ ?_
      have hj := tendsto_iff_norm_sub_tendsto_zero.mp (h_slice j)
      simpa using hj.pow 2
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    change Tendsto (fun n ↦ √(‖levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F (p_n n) -
      levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p‖ ^ 2)) atTop (𝓝 (√0)) at hrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt
  refine ⟨hG_at, fun y ↦ ?_⟩
  have hphi_cont : Continuous (fun v : EuclideanSpace ℝ (Fin L × Fin J) ↦
      (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ (y - v) ^ 2) :=
    continuous_const.mul
      (((continuous_gammaNorm J Γ₀ hΓ₀).comp (continuous_const.sub continuous_id)).pow 2)
  exact hphi_cont.continuousAt.comp hG_at

/-- **Lemma 5.1 (3)**: there exists a strictly positive continuous function
$\tilde{K} : \mathbb{R} \to \mathbb{R}$ such that for all $y_1, y_2$ with
$\max\{|y_1|_\Gamma, |y_2|_\Gamma\} \le \rho$,
$|\Phi(u_1, u_2; y_1) - \Phi(u_1, u_2; y_2)| \le \tilde{K}(\rho) |y_1 - y_2|_\Gamma$. -/
theorem lemma_5_1_part3 {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef) :
    ∃ K_tilde : ℝ → ℝ, Continuous K_tilde ∧ (∀ ρ, 0 < K_tilde ρ) ∧
      ∀ (ρ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin L × Fin J))
        (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)),
        max (gammaNorm Γ₀ hΓ₀ y₁) (gammaNorm Γ₀ hΓ₀ y₂) ≤ ρ →
        |potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₁ p -
            potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₂ p| ≤
          K_tilde ρ * gammaNorm Γ₀ hΓ₀ (y₁ - y₂) := by
  let C_tilde := levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  have hC_nn := levelSetForwardBound_nonneg D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  refine ⟨fun ρ ↦ max ρ 0 + C_tilde + 1, by fun_prop, fun ρ ↦ by positivity,
    fun ρ y₁ y₂ p hmax ↦ ?_⟩
  have hy₁ : gammaNorm Γ₀ hΓ₀ y₁ ≤ max ρ 0 :=
    (le_max_left _ _).trans (hmax.trans (le_max_left _ _))
  have hy₂ : gammaNorm Γ₀ hΓ₀ y₂ ≤ max ρ 0 :=
    (le_max_right _ _).trans (hmax.trans (le_max_left _ _))
  exact abs_potentialPhi_sub_le_bound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ hy₁ hy₂ p

end Lemma51

end

end Papers.arxiv_2404_11552

end
