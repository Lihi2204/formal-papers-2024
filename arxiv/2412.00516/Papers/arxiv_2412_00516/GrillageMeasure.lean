module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00516.Defs

import PaperLib.Analysis.BoundedDeformation.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Grillage Superposition Matrix Measures and Diameter-Ball Geometry

Diameter-ball geometry, the parametric unit-interval representation of `twoBarMeasure`, and the
superposition grillage matrix measure `grillageMeasure` for *Kantorovich-Rubinstein duality theory
for the Hessian* (`arXiv:2412.00516v3`) by Karol Bołbotowski and Guy Bouchitté, proved under
standard Lean axioms:

1. **Diameter-ball geometry**: symmetry of `diameterBall` and `diameterBallUnion`, endpoint and
   midpoint-gradient containment, compactness and closedness of `diameterBallUnion` for compact
   endpoint sets, and Borel measurability for closed endpoint sets.
2. **Unit-interval representation of `twoBarMeasure`**: `twoBarMeasure_apply_eq_unitInterval`
   expressing `twoBarMeasure x y z s` as a smooth `[0, 1]`-integral without normalizing by
   `‖x - z‖` or `‖y - z‖`.
3. **Grillage superposition measure**: `grillageMeasure` ($\sigma_\pi = \iiint \sigma^{x,y,z}\,
   \mathrm{d}\pi$), Fubini set-evaluation `grillageMeasure_apply`, nuclear-norm energy bound
   `beckmannEnergy_grillageMeasure_le`, distributional Hessian pairing
   `pairMatrix_hessianMatrix_grillageMeasure`, and general diameter-ball concentration
   `matrixControlMeasure_grillageMeasure_compl_diameterBallUnion_eq_zero`.

## Source correspondence (`grillage_arxivV3.tex`)

* Eq. (1.20) `\label{eq:convention}` (lines 673–680) and Eq. (5.5) `\label{eq:sigma_pi}`
  (lines 1752–1760): `twoBarMeasure_apply_eq_unitInterval`, `grillageMeasure`,
  `grillageMeasure_apply`, `beckmannEnergy_grillageMeasure_le`,
  `pairMatrix_hessianMatrix_grillageMeasure`,
  `matrixControlMeasure_grillageMeasure_compl_diameterBallUnion_eq_zero`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Matrix Matrix.Norms.Frobenius MatrixOrder NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Diameter-Ball Geometry and Parametric Two-Bar Representation -/

section GrillageMeasure

/-- Symmetry of `diameterBall` in its two endpoints. -/
lemma diameterBall_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    diameterBall x y = diameterBall y x := by
  rw [diameterBall_def, diameterBall_def, add_comm x y, norm_sub_rev x y]

/-- Symmetry of `diameterBallUnion` in its two endpoint sets. -/
lemma diameterBallUnion_comm {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    diameterBallUnion A B = diameterBallUnion B A := by
  ext z
  simp only [mem_diameterBallUnion_iff]
  exact ⟨fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨y, hy, x, hx, diameterBall_comm x y ▸ hz⟩,
    fun ⟨y, hy, x, hx, hz⟩ ↦ ⟨x, hx, y, hy, diameterBall_comm y x ▸ hz⟩⟩

/-- Left endpoint membership $x \in B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$. -/
lemma left_mem_diameterBall {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    x ∈ diameterBall x y := by
  rw [mem_diameterBall_iff_inner_nonpos, sub_self, inner_zero_left]

/-- Right endpoint membership $y \in B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$. -/
lemma right_mem_diameterBall {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    y ∈ diameterBall x y := by
  rw [mem_diameterBall_iff_inner_nonpos, sub_self, inner_zero_right]

/-- For any potential $u$ with $1$-Lipschitz gradient, `MeasureTheory.midpointGradTarget u x y`
belongs to `diameterBall x y`. -/
theorem midpointGradTarget_mem_diameterBall {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MeasureTheory.HasOneLipGrad u)
    (x y : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.midpointGradTarget u x y ∈ diameterBall x y := by
  rw [diameterBall_def, Metric.mem_closedBall, dist_eq_norm, MeasureTheory.midpointGradTarget_apply,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hlip := hu.norm_gradient_sub_le y x
  rw [norm_sub_rev y x] at hlip
  linarith

private lemma diameterBallUnion_eq_image {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    diameterBallUnion A B =
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦
        (2 : ℝ)⁻¹ • (p.1 + p.2.1) + (‖p.1 - p.2.1‖ / 2) • p.2.2) ''
      (A ×ˢ B ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  ext z
  simp only [mem_diameterBallUnion_iff, mem_image, mem_prod, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hz⟩
    rw [diameterBall_def, Metric.mem_closedBall, dist_eq_norm] at hz
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, norm_zero, zero_div, norm_le_zero_iff, sub_eq_zero] at hz
      refine ⟨(x, x, 0), ⟨hx, hy, by simp⟩, ?_⟩
      simp [hz]
    · have hr : 0 < ‖x - y‖ / 2 := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) two_pos
      let w : E := (‖x - y‖ / 2)⁻¹ • (z - (2 : ℝ)⁻¹ • (x + y))
      have hw : ‖w‖ ≤ 1 := by
        dsimp [w]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact (inv_mul_le_iff₀ hr).mpr (hz.trans_eq (mul_one _).symm)
      refine ⟨(x, y, w), ⟨hx, hy, hw⟩, ?_⟩
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  · rintro ⟨⟨x, y, w⟩, ⟨hx, hy, hw⟩, rfl⟩
    refine ⟨x, hx, y, hy, ?_⟩
    rw [diameterBall_def, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hw

/-- Compactness of `diameterBallUnion A B` whenever both `A` and `B` are compact. -/
theorem isCompact_diameterBallUnion {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (diameterBallUnion A B) := by
  rw [diameterBallUnion_eq_image]
  exact (hA.prod (hB.prod (isCompact_closedBall 0 1))).image (by fun_prop)

/-- Closedness of `diameterBallUnion A B` whenever both `A` and `B` are compact. -/
theorem isClosed_diameterBallUnion_of_isCompact {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hB : IsCompact B) :
    IsClosed (diameterBallUnion A B) :=
  (isCompact_diameterBallUnion hA hB).isClosed

/-- Borel measurability ($\sigma$-compactness) of `diameterBallUnion A B` whenever `A` and `B` are
closed subsets of $\mathbb{R}^d$. -/
lemma measurableSet_diameterBallUnion_of_isClosed {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsClosed A) (hB : IsClosed B) :
    MeasurableSet (diameterBallUnion A B) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hunion : diameterBallUnion A B =
      ⋃ n : ℕ, diameterBallUnion (A ∩ Metric.closedBall 0 (n : ℝ))
        (B ∩ Metric.closedBall 0 (n : ℝ)) := by
    ext z
    simp only [mem_diameterBallUnion_iff, mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨x, hx, y, hy, hz⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
      exact ⟨n, x, ⟨hx, (le_max_left _ _).trans hn⟩, y, ⟨hy, (le_max_right _ _).trans hn⟩, hz⟩
    · rintro ⟨_, x, ⟨hx, _⟩, y, ⟨hy, _⟩, hz⟩
      exact ⟨x, hx, y, hy, hz⟩
  rw [hunion]
  exact MeasurableSet.iUnion fun n ↦
    (isCompact_diameterBallUnion ((isCompact_closedBall (0 : E) n).inter_left hA)
      ((isCompact_closedBall (0 : E) n).inter_left hB)).measurableSet

private lemma rankOneSymm_zero_vec (d : ℕ) :
    rankOneSymm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i j; simp [rankOneSymm_apply]

private lemma rankOneSymm_smul {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    rankOneSymm (c • v) = (c ^ 2) • rankOneSymm v := by
  ext i j; simp only [rankOneSymm_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring

/-- **Unit-interval parametric representation of `twoBarMeasure`**: on every Borel set $s \subseteq
\mathbb{R}^d$ and for all $x, y, z \in \mathbb{R}^d$ (including degenerate coincidences $z = x$ or
$z = y$), `twoBarMeasure x y z s` equals the difference of smooth $[0, 1]$-weighted rank-one tensors
without division by $\|x - z\|$ or $\|y - z\|$. -/
theorem twoBarMeasure_apply_eq_unitInterval {d : ℕ}
    (x y z : EuclideanSpace ℝ (Fin d)) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) :
    twoBarMeasure x y z s =
      (∫ u in Set.Icc (0 : ℝ) 1,
          s.indicator (fun _ ↦ (1 : ℝ)) (z + u • (x - z)) * u) •
        rankOneSymm (x - z) -
      (∫ u in Set.Icc (0 : ℝ) 1,
          s.indicator (fun _ ↦ (1 : ℝ)) (z + u • (y - z)) * u) •
        rankOneSymm (y - z) := by
  let E := EuclideanSpace ℝ (Fin d)
  have harm : ∀ w : E,
      (if z = w then (0 : Matrix (Fin d) (Fin d) ℝ)
        else (∫ ξ in s ∩ segment ℝ z w, ‖ξ - z‖ ∂(μH[1] : Measure E)) •
          rankOneSymm (‖w - z‖⁻¹ • (w - z))) =
        (∫ u in Set.Icc (0 : ℝ) 1,
          s.indicator (fun _ ↦ (1 : ℝ)) (z + u • (w - z)) * u) •
          rankOneSymm (w - z) := fun w ↦ by
    by_cases hzw : z = w
    · subst hzw
      simp [rankOneSymm_zero_vec]
    · simp only [hzw, ↓reduceIte]
      let L : ℝ := ‖w - z‖
      have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzw))
      let e : E := L⁻¹ • (w - z)
      have he : ‖e‖ = 1 := by
        dsimp [e, L]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne']
      let γ : ℝ → E := fun t ↦ z + t • e
      have hint_eq : (∫ ξ in s ∩ segment ℝ z w, ‖ξ - z‖ ∂(μH[1] : Measure E)) =
          L ^ 2 * ∫ u in Set.Icc (0 : ℝ) 1,
            s.indicator (fun _ ↦ (1 : ℝ)) (z + u • (w - z)) * u := by
        rw [← Measure.restrict_restrict hs,
          hausdorffMeasure_restrict_segment_eq_map hzw,
          Measure.restrict_map (by fun_prop : Continuous γ).measurable hs,
          integral_map (by fun_prop : Continuous γ).aemeasurable
            (by fun_prop : Continuous fun ξ : E ↦ ‖ξ - z‖).aestronglyMeasurable,
          Measure.restrict_restrict ((by fun_prop : Continuous γ).measurable hs),
          inter_comm, ← setIntegral_indicator ((by fun_prop : Continuous γ).measurable hs),
          ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hL.le]
        have h1 : (∫ t in (0 : ℝ)..L,
              (γ ⁻¹' s).indicator (fun t ↦ ‖γ t - z‖) t) =
            ∫ t in L * (0 : ℝ)..L * 1,
              s.indicator (fun _ : E ↦ (1 : ℝ)) (γ t) * t := by
          rw [mul_zero, mul_one]
          refine intervalIntegral.integral_congr ?_
          rw [Set.uIcc_of_le hL.le]
          intro t ht
          have hnorm_t : ‖γ t - z‖ = t := by
            dsimp [γ]
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, he, mul_one]
          by_cases hmem : γ t ∈ s <;> simp [hmem, hnorm_t]
        rw [h1, ← intervalIntegral.smul_integral_comp_mul_left
          (fun t ↦ s.indicator (fun _ : E ↦ (1 : ℝ)) (γ t) * t) L, smul_eq_mul]
        have h2 : (∫ u in (0 : ℝ)..1,
              s.indicator (fun _ : E ↦ (1 : ℝ)) (γ (L * u)) * (L * u)) =
            L * ∫ u in (0 : ℝ)..1,
              s.indicator (fun _ : E ↦ (1 : ℝ)) (z + u • (w - z)) * u := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          have hγu : γ (L * u) = z + u • (w - z) := by
            dsimp [γ, e]
            rw [smul_smul, mul_assoc, mul_comm u L⁻¹, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
          rw [hγu]; ring
        rw [h2, intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
        ring
      rw [hint_eq, rankOneSymm_smul, smul_smul, inv_pow, mul_assoc, mul_comm _ (L ^ 2)⁻¹,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hL.ne'), one_mul]
  rw [twoBarMeasure_apply x y z hs, harm x, harm y]

private noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance isFiniteMeasure_unitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := by
  dsimp [unitIntervalMeasure]
  infer_instance

private noncomputable def grillageArmVecLeft {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  p.1 - p.2.2

private noncomputable def grillageArmVecRight {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  p.2.1 - p.2.2

private noncomputable def grillageArmMapLeft (d : ℕ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  q.1.2.2 + q.2 • (q.1.1 - q.1.2.2)

private noncomputable def grillageArmMapRight (d : ℕ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  q.1.2.2 + q.2 • (q.1.2.1 - q.1.2.2)

private noncomputable def armEntrySignedMeasure {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)))
    (V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  ((π.prod unitIntervalMeasure).withDensityᵥ (fun q ↦ q.2 * (V q.1 i * V q.1 j))).map
    (fun q ↦ q.1.2.2 + q.2 • V q.1)

private lemma matrix_eq_sum_single_of {d : ℕ} (M : Fin d → Fin d → ℝ) :
    Matrix.of M = ∑ a : Fin d, ∑ b : Fin d, M a b • Matrix.single a b (1 : ℝ) := by
  ext p q
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ q) h
  · intro a _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha]
  · intro h; exact absurd (Finset.mem_univ p) h

private noncomputable def armMatrixMeasure {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)))
    (V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) :
    VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ) where
  measureOf' s := Matrix.of fun i j ↦ armEntrySignedMeasure π V i j s
  empty' := by ext i j; simp
  not_measurable' s hs := by ext i j; simp [VectorMeasure.not_measurable _ hs]
  m_iUnion' f hf_meas hf_disj := by
    have h1 : ∀ a b : Fin d, HasSum (fun i ↦ armEntrySignedMeasure π V a b (f i))
        (armEntrySignedMeasure π V a b (⋃ i, f i)) :=
      fun a b ↦ (armEntrySignedMeasure π V a b).m_iUnion hf_meas hf_disj
    have h2 : ∀ a b : Fin d,
        HasSum (fun i ↦ armEntrySignedMeasure π V a b (f i) • Matrix.single a b (1 : ℝ))
          (armEntrySignedMeasure π V a b (⋃ i, f i) • Matrix.single a b (1 : ℝ)) :=
      fun a b ↦ (h1 a b).smul_const _
    have h3 := hasSum_sum (s := Finset.univ) fun a _ ↦
      hasSum_sum (s := Finset.univ) fun b _ ↦ h2 a b
    simpa only [← matrix_eq_sum_single_of] using h3

/-- Superposition grillage matrix measure
$\sigma_\pi = \iiint \sigma^{x,y,z}\,\pi(\mathrm{d}x\,\mathrm{d}y\,\mathrm{d}z)$ induced by a
three-marginal plan $\pi$ on $(\mathbb{R}^d)^3$. -/
noncomputable def grillageMeasure {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))) :
    VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ) :=
  armMatrixMeasure π grillageArmVecLeft - armMatrixMeasure π grillageArmVecRight

private lemma grillageMeasure_eq_sub {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))) :
    grillageMeasure π =
      armMatrixMeasure π grillageArmVecLeft - armMatrixMeasure π grillageArmVecRight := by rfl

private lemma matrixEntry_armMatrixMeasure {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)))
    (V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    (armMatrixMeasure π V).matrixEntry i j = armEntrySignedMeasure π V i j := by
  ext s
  rw [VectorMeasure.matrixEntry_apply]
  rfl

private lemma armMatrixMeasure_apply_entry {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)))
    (V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    armMatrixMeasure π V s i j = armEntrySignedMeasure π V i j s := by rfl

private lemma integrable_unitInterval_abs :
    Integrable (fun u : ℝ ↦ |u|) unitIntervalMeasure :=
  (integrable_const (1 : ℝ)).mono' continuous_abs.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg hu.1]; exact hu.2)

private lemma integral_unitInterval_id :
    ∫ u, u ∂unitIntervalMeasure = (1 / 2 : ℝ) := by
  dsimp [unitIntervalMeasure]
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private lemma ae_mem_Icc_prod_unitInterval {α : Type*} [MeasurableSpace α] (π : Measure α) :
    ∀ᵐ q ∂(π.prod unitIntervalMeasure), q.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  have hsub : {q : α × ℝ | q.2 ∉ Set.Icc (0 : ℝ) 1} = Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ := by
    ext q; simp
  rw [hsub, Measure.prod_prod]
  have h0 : unitIntervalMeasure (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    dsimp [unitIntervalMeasure]
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  rw [h0, mul_zero]

private lemma integrable_arm_sq_of_cost3 {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hcost : Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) π) :
    Integrable (fun p ↦ ‖grillageArmVecLeft p‖ ^ 2) π ∧
      Integrable (fun p ↦ ‖grillageArmVecRight p‖ ^ 2) π := by
  refine ⟨(hcost.const_mul 2).mono' (by unfold grillageArmVecLeft; fun_prop)
      (ae_of_all π fun p ↦ ?_),
    (hcost.const_mul 2).mono' (by unfold grillageArmVecRight; fun_prop)
      (ae_of_all π fun p ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _), cost3_apply, grillageArmVecLeft, norm_sub_rev p.1 p.2.2]
    linarith [sq_nonneg ‖p.2.2 - p.2.1‖]
  · rw [Real.norm_of_nonneg (sq_nonneg _), cost3_apply, grillageArmVecRight,
      norm_sub_rev p.2.1 p.2.2]
    linarith [sq_nonneg ‖p.2.2 - p.1‖]

private lemma integrable_armEntryWeight {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    {V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    (hV_cont : Continuous V) (hV_sq : Integrable (fun p ↦ ‖V p‖ ^ 2) π) (i j : Fin d) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.2 * (V q.1 i * V q.1 j))
      (π.prod unitIntervalMeasure) := by
  have hcont : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.2 * (V q.1 i * V q.1 j)) :=
    continuous_snd.mul
      (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp
        (hV_cont.comp continuous_fst)).mul
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) j).continuous.comp
          (hV_cont.comp continuous_fst)))
  refine (hV_sq.mul_prod integrable_unitInterval_abs).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (‖V q.1‖ ^ 2) |q.2|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q.2)
  have hi : |V q.1 i| ≤ ‖V q.1‖ := PiLp.norm_apply_le (V q.1) i
  have hj : |V q.1 j| ≤ ‖V q.1‖ := PiLp.norm_apply_le (V q.1) j
  simpa [sq] using mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)

private lemma armMatrixMeasure_apply_entry_eq {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    {V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    (hV_cont : Continuous V) (hV_sq : Integrable (fun p ↦ ‖V p‖ ^ 2) π)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (i j : Fin d) :
    armMatrixMeasure π V s i j =
      ∫ q in (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.1.2.2 + q.2 • V q.1) ⁻¹' s,
        q.2 * (V q.1 i * V q.1 j) ∂(π.prod unitIntervalMeasure) := by
  have hΦ : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.1.2.2 + q.2 • V q.1) :=
    (by fun_prop : Continuous fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.1.2.2 + q.2 • V q.1).measurable
  have hWij := integrable_armEntryWeight hV_cont hV_sq i j
  rw [armMatrixMeasure_apply_entry, armEntrySignedMeasure, VectorMeasure.map_apply _ hΦ hs,
    withDensityᵥ_apply hWij (hΦ hs)]

private lemma isSymmMatrixMeasure_armMatrixMeasure {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)))
    (V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) :
    IsSymmMatrixMeasure (armMatrixMeasure π V) := by
  rw [isSymmMatrixMeasure_iff_matrixEntry]
  intro i j
  have hfun : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.2 * (V q.1 i * V q.1 j)) =
      fun q ↦ q.2 * (V q.1 j * V q.1 i) := funext fun q ↦ by ring
  rw [matrixEntry_armMatrixMeasure, matrixEntry_armMatrixMeasure]
  simp only [armEntrySignedMeasure, hfun]

private lemma isPSDMatrixMeasure_armMatrixMeasure {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    {V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    (hV_cont : Continuous V) (hV_sq : Integrable (fun p ↦ ‖V p‖ ^ 2) π) :
    IsPSDMatrixMeasure (armMatrixMeasure π V) := by
  let Λ := π.prod unitIntervalMeasure
  let Φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ →
      EuclideanSpace ℝ (Fin d) := fun q ↦ q.1.2.2 + q.2 • V q.1
  have hsymm : IsSymmMatrixMeasure (armMatrixMeasure π V) :=
    isSymmMatrixMeasure_armMatrixMeasure π V
  rw [isPSDMatrixMeasure_iff]
  intro s hs
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ((isSymmMatrixMeasure_def _).mp hsymm s hs)) fun v ↦ ?_
  have hq : star v ⬝ᵥ (armMatrixMeasure π V s *ᵥ v) =
      ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * armMatrixMeasure π V s i j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_ij : ∀ i j : Fin d,
      IntegrableOn (fun q ↦ (v i * v j) * (q.2 * (V q.1 i * V q.1 j))) (Φ ⁻¹' s) Λ :=
    fun i j ↦ ((integrable_armEntryWeight hV_cont hV_sq i j).const_mul (v i * v j)).integrableOn
  have hsum : (∑ i : Fin d, ∑ j : Fin d, (v i * v j) * armMatrixMeasure π V s i j) =
      ∫ q in Φ ⁻¹' s, ∑ i : Fin d, ∑ j : Fin d,
        (v i * v j) * (q.2 * (V q.1 i * V q.1 j)) ∂Λ := by
    have hrow : ∀ i : Fin d,
        (∑ j : Fin d, (v i * v j) * armMatrixMeasure π V s i j) =
          ∫ q in Φ ⁻¹' s, ∑ j : Fin d, (v i * v j) * (q.2 * (V q.1 i * V q.1 j)) ∂Λ :=
      fun i ↦ by
        simp_rw [armMatrixMeasure_apply_entry_eq hV_cont hV_sq hs i _, ← integral_const_mul]
        exact (integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm
    simp_rw [hrow]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm
  change 0 ≤ star v ⬝ᵥ (armMatrixMeasure π V s *ᵥ v)
  rw [hq, hsum]
  refine setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae ?_)
  filter_upwards [ae_mem_Icc_prod_unitInterval π] with q hq_mem
  have hexpr : (∑ i : Fin d, ∑ j : Fin d, (v i * v j) * (q.2 * (V q.1 i * V q.1 j))) =
      q.2 * (∑ i : Fin d, v i * V q.1 i) ^ 2 := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpr]
  exact mul_nonneg hq_mem.1 (sq_nonneg _)

private lemma beckmannEnergy_armMatrixMeasure {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))} [SFinite π]
    {V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    (hV_cont : Continuous V) (hV_sq : Integrable (fun p ↦ ‖V p‖ ^ 2) π) :
    beckmannEnergy (armMatrixMeasure π V) = ∫ p, ‖V p‖ ^ 2 / 2 ∂π := by
  have hpsd := isPSDMatrixMeasure_armMatrixMeasure hV_cont hV_sq
  have htr : ((armMatrixMeasure π V) Set.univ).trace = ∫ p, ‖V p‖ ^ 2 / 2 ∂π := by
    simp only [Matrix.trace, Matrix.diag_apply]
    have hii : ∀ i : Fin d, armMatrixMeasure π V Set.univ i i =
        ∫ q, q.2 * (V q.1 i * V q.1 i) ∂(π.prod unitIntervalMeasure) := fun i ↦ by
      rw [armMatrixMeasure_apply_entry_eq hV_cont hV_sq MeasurableSet.univ i i, preimage_univ,
        Measure.restrict_univ]
    simp_rw [hii]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_armEntryWeight hV_cont hV_sq i i]
    have hpt : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × ℝ ↦ ∑ i : Fin d, q.2 * (V q.1 i * V q.1 i)) =
        fun q ↦ ‖V q.1‖ ^ 2 * q.2 := funext fun q ↦ by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.mul_sum, mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hpt, integral_prod_mul (fun p ↦ ‖V p‖ ^ 2) (fun u : ℝ ↦ u), integral_unitInterval_id]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const]
    norm_num
  exact ((trace_apply_univ_eq_beckmannEnergy_iff_isPSDMatrixMeasure
    hpsd.isSymmMatrixMeasure).mpr hpsd).symm.trans htr

private lemma pairSigned_withDensityᵥ_map {α : Type*} [MeasurableSpace α] {d : ℕ}
    {Λ : Measure α} {w : α → ℝ} (hw_meas : Measurable w) (hw : Integrable w Λ)
    {Φ : α → EuclideanSpace ℝ (Fin d)} (hΦ : Measurable Φ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    pairSigned g ((Λ.withDensityᵥ w).map Φ) = ∫ q, g (Φ q) * w q ∂Λ := by
  let wpos : α → ℝ := fun q ↦ max (w q) 0
  let wneg : α → ℝ := fun q ↦ max (-w q) 0
  have hwpos_meas : Measurable wpos := hw_meas.max measurable_const
  have hwneg_meas : Measurable wneg := hw_meas.neg.max measurable_const
  have hwpos_int : Integrable wpos Λ := hw.pos_part
  have hwneg_int : Integrable wneg Λ := hw.neg.pos_part
  let μp : Measure α := Λ.withDensity (fun q ↦ ENNReal.ofReal (wpos q))
  let μn : Measure α := Λ.withDensity (fun q ↦ ENNReal.ofReal (wneg q))
  have hfin_p : IsFiniteMeasure μp := isFiniteMeasure_withDensity <| by
    have h2 : (∫⁻ q, ‖wpos q‖ₑ ∂Λ) < ⊤ := hwpos_int.2
    refine ne_top_of_lt (lt_of_le_of_lt (lintegral_mono fun q ↦ ?_) h2)
    rw [Real.eNorm_eq_ofReal (le_max_right _ _)]
  have hfin_n : IsFiniteMeasure μn := isFiniteMeasure_withDensity <| by
    have h2 : (∫⁻ q, ‖wneg q‖ₑ ∂Λ) < ⊤ := hwneg_int.2
    refine ne_top_of_lt (lt_of_le_of_lt (lintegral_mono fun q ↦ ?_) h2)
    rw [Real.eNorm_eq_ofReal (le_max_right _ _)]
  have : IsFiniteMeasure (μp.map Φ) := Measure.isFiniteMeasure_map μp Φ
  have : IsFiniteMeasure (μn.map Φ) := Measure.isFiniteMeasure_map μn Φ
  have hdecomp : ∀ q, wpos q - wneg q = w q := fun q ↦ by
    dsimp [wpos, wneg]
    rcases le_total 0 (w q) with hq | hq
    · rw [max_eq_left hq, max_eq_right (neg_nonpos.mpr hq), sub_zero]
    · rw [max_eq_right hq, max_eq_left (neg_nonneg.mpr hq), zero_sub, neg_neg]
  have hsm_eq : (Λ.withDensityᵥ w).map Φ =
      (μp.map Φ).toSignedMeasure - (μn.map Φ).toSignedMeasure := by
    ext s hs
    rw [VectorMeasure.map_apply _ hΦ hs, withDensityᵥ_apply hw (hΦ hs), sub_apply,
      Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs,
      measureReal_def, measureReal_def, Measure.map_apply hΦ hs, Measure.map_apply hΦ hs,
      withDensity_apply _ (hΦ hs), withDensity_apply _ (hΦ hs),
      ← ofReal_integral_eq_lintegral_ofReal (f := wpos) hwpos_int.integrableOn
        (ae_of_all _ fun _ ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal (f := wneg) hwneg_int.integrableOn
        (ae_of_all _ fun _ ↦ le_max_right _ _),
      ENNReal.toReal_ofReal (integral_nonneg fun q ↦ show 0 ≤ wpos q from le_max_right _ _),
      ENNReal.toReal_ofReal (integral_nonneg fun q ↦ show 0 ≤ wneg q from le_max_right _ _),
      ← integral_sub hwpos_int.integrableOn hwneg_int.integrableOn]
    exact setIntegral_congr_fun (hΦ hs) fun q _ ↦ (hdecomp q).symm
  have hg_int : ∀ (η : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure η],
      Integrable g η := fun _ _ ↦
    (integrable_const B).mono' hg_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))
  have hmul_int : ∀ {v : α → ℝ}, Measurable v → Integrable v Λ →
      Integrable (fun q ↦ v q * g (Φ q)) Λ := fun {v} hv_m hv_i ↦
    (hv_i.norm.mul_const B).mono'
      (hv_m.mul (hg_cont.measurable.comp hΦ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB (Φ q)) (abs_nonneg _))
  rw [hsm_eq, pairSigned_toSignedMeasure_sub (hg_int _) (hg_int _),
    integral_map hΦ.aemeasurable hg_cont.aestronglyMeasurable,
    integral_map hΦ.aemeasurable hg_cont.aestronglyMeasurable]
  dsimp only [μp, μn]
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun q ↦ ENNReal.ofReal (wpos q))
      (ENNReal.continuous_ofReal.measurable.comp hwpos_meas)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (f := fun q ↦ ENNReal.ofReal (wneg q))
      (ENNReal.continuous_ofReal.measurable.comp hwneg_meas)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hp : (fun q ↦ (ENNReal.ofReal (wpos q)).toReal • g (Φ q)) =
      fun q ↦ wpos q * g (Φ q) := funext fun q ↦ by
    rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
  have hn : (fun q ↦ (ENNReal.ofReal (wneg q)).toReal • g (Φ q)) =
      fun q ↦ wneg q * g (Φ q) := funext fun q ↦ by
    rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
  rw [hp, hn, ← integral_sub (hmul_int hwpos_meas hwpos_int) (hmul_int hwneg_meas hwneg_int)]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only
  rw [← sub_mul, hdecomp q, mul_comm]

private lemma unitInterval_hessian_arm_integral {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    ∫ u, (∑ i : Fin d, ∑ j : Fin d,
        hessianMatrix φ (z + u • (x - z)) i j * (u * ((x - z) i * (x - z) j)))
      ∂unitIntervalMeasure =
      φ z - φ x - ⟪gradient φ x, z - x⟫ := by
  let E := EuclideanSpace ℝ (Fin d)
  let v : E := x - z
  let γ : ℝ → E := fun u ↦ z + u • v
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ_d1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  let g1 : ℝ → ℝ := fun u ↦ ⟪gradient φ (γ u), v⟫
  let g2 : ℝ → ℝ := fun u ↦ ∑ i : Fin d, ∑ j : Fin d, hessianMatrix φ (γ u) i j * (v i * v j)
  let G : ℝ → ℝ := fun u ↦ u * g1 u - φ (γ u)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ v u := fun u ↦ by
    simpa [γ] using ((hasDerivAt_id u).smul_const v).const_add z
  have hφγ_deriv : ∀ u : ℝ, HasDerivAt (fun t ↦ φ (γ t)) (g1 u) u := fun u ↦ by
    dsimp [g1]; rw [inner_gradient_left]
    exact (hφ_diff (γ u)).hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)
  have hv_sum : v = ∑ j : Fin d, v j • EuclideanSpace.single j 1 := by
    ext k; simp [Pi.single_apply]
  have hg1_deriv : ∀ u : ℝ, HasDerivAt g1 (g2 u) u := fun u ↦ by
    have hg1_eq : g1 = fun t ↦ ∑ i : Fin d, v i *
        fderiv ℝ φ (γ t) (EuclideanSpace.single i 1) := funext fun t ↦ by
      dsimp [g1]; rw [inner_gradient_left]
      conv_lhs => rw [hv_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hg1_eq]
    exact HasDerivAt.fun_sum fun i _ ↦ by
      let evi : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
      let fi : E → ℝ := fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)
      have hfi_diff : DifferentiableAt ℝ fi (γ u) :=
        evi.differentiableAt.comp (γ u) (hφ_d1.differentiable one_ne_zero (γ u))
      have hfd_v : fderiv ℝ fi (γ u) v = ∑ j : Fin d, v j * hessianMatrix φ (γ u) i j := by
        conv_lhs => rw [hv_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, hessianMatrix_apply]
      refine ((hfi_diff.hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)).const_mul (v i)).congr_deriv ?_
      rw [hfd_v, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hG_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (u * g2 u) u := fun u _ ↦
    (((hasDerivAt_id u).mul (hg1_deriv u)).sub (hφγ_deriv u)).congr_deriv (by simp)
  have hg2_cont : Continuous (fun u : ℝ ↦ u * g2 u) :=
    continuous_id.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_hessianMatrix_apply hφ i j).comp (by fun_prop)).mul continuous_const)
  unfold unitIntervalMeasure
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : (∫ u in (0 : ℝ)..1, ∑ i : Fin d, ∑ j : Fin d,
      hessianMatrix φ (z + u • (x - z)) i j * (u * ((x - z) i * (x - z) j))) =
      ∫ u in (0 : ℝ)..1, u * g2 u := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [g2, γ, v]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hg2_cont.intervalIntegrable 0 1)]
  dsimp [G, g1, γ, v]
  rw [one_smul, zero_smul, add_zero, add_sub_cancel, one_mul, zero_mul, zero_sub,
    show x - z = -(z - x) by abel, inner_neg_right]
  ring

private lemma pairMatrix_hessianMatrix_armMatrixMeasure {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))} [SFinite π]
    {V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    (hV_cont : Continuous V) (hV_sq : Integrable (fun p ↦ ‖V p‖ ^ 2) π)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {B : ℝ} (hB : ∀ x (i j : Fin d), |hessianMatrix φ x i j| ≤ B) :
    Integrable (fun p ↦ φ p.2.2 - φ (p.2.2 + V p) -
        ⟪gradient φ (p.2.2 + V p), -(V p)⟫) π ∧
      pairMatrix (hessianMatrix φ) (armMatrixMeasure π V) =
        ∫ p, (φ p.2.2 - φ (p.2.2 + V p) - ⟪gradient φ (p.2.2 + V p), -(V p)⟫) ∂π := by
  let E := EuclideanSpace ℝ (Fin d)
  let Λ := π.prod unitIntervalMeasure
  let w : (E × E × E) × ℝ → Fin d → Fin d → ℝ := fun q i j ↦ q.2 * (V q.1 i * V q.1 j)
  let Φ : (E × E × E) × ℝ → E := fun q ↦ q.1.2.2 + q.2 • V q.1
  have hΦ : Measurable Φ := (by fun_prop : Continuous Φ).measurable
  have hWm : ∀ i j : Fin d, Measurable (fun q ↦ w q i j) := fun i j ↦ by
    dsimp [w]
    exact continuous_snd.measurable.mul
      (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.measurable.comp
        (hV_cont.measurable.comp measurable_fst)).mul
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) j).continuous.measurable.comp
          (hV_cont.measurable.comp measurable_fst)))
  have hentry_int : ∀ i j : Fin d, Integrable (fun q ↦ w q i j) Λ :=
    integrable_armEntryWeight hV_cont hV_sq
  have hmul_int : ∀ i j : Fin d, Integrable (fun q ↦ hessianMatrix φ (Φ q) i j * w q i j) Λ :=
    fun i j ↦ ((hentry_int i j).norm.const_mul B).mono'
      (((continuous_hessianMatrix_apply hφ i j).measurable.comp hΦ).mul
        (hWm i j)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB (Φ q) i j) (abs_nonneg _))
  have hSumInt : Integrable (fun q ↦ ∑ i : Fin d, ∑ j : Fin d,
      hessianMatrix φ (Φ q) i j * w q i j) Λ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hmul_int i j
  have hfib : ∀ p : E × E × E,
      (∫ u, ∑ i : Fin d, ∑ j : Fin d, hessianMatrix φ (Φ (p, u)) i j * w (p, u) i j
        ∂unitIntervalMeasure) =
        φ p.2.2 - φ (p.2.2 + V p) - ⟪gradient φ (p.2.2 + V p), -(V p)⟫ := fun p ↦ by
    have hcongr : (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
        hessianMatrix φ (Φ (p, u)) i j * w (p, u) i j) =
        fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
          hessianMatrix φ (p.2.2 + u • (p.2.2 + V p - p.2.2)) i j *
            (u * ((p.2.2 + V p - p.2.2) i * (p.2.2 + V p - p.2.2) j)) := by
      ext u
      simp only [Φ, w, add_sub_cancel_left]
    rw [hcongr]
    simpa only [add_sub_cancel_left, neg_sub, sub_add_cancel_left] using
      unitInterval_hessian_arm_integral hφ p.2.2 (p.2.2 + V p)
  have hInt : Integrable
      (fun p ↦ φ p.2.2 - φ (p.2.2 + V p) - ⟪gradient φ (p.2.2 + V p), -(V p)⟫) π :=
    hSumInt.integral_prod_left.congr (ae_of_all π fun p ↦ hfib p)
  refine ⟨hInt, ?_⟩
  rw [pairMatrix_def]
  have hij : ∀ i j : Fin d,
      pairSigned (fun x ↦ hessianMatrix φ x i j) ((armMatrixMeasure π V).matrixEntry i j) =
        ∫ q, hessianMatrix φ (Φ q) i j * w q i j ∂Λ := fun i j ↦ by
    rw [matrixEntry_armMatrixMeasure]
    exact pairSigned_withDensityᵥ_map (hWm i j) (hentry_int i j) hΦ
      (continuous_hessianMatrix_apply hφ i j) (fun x ↦ hB x i j)
  have hrow : ∀ i : Fin d,
      (∑ j : Fin d, ∫ q, hessianMatrix φ (Φ q) i j * w q i j ∂Λ) =
        ∫ q, ∑ j : Fin d, hessianMatrix φ (Φ q) i j * w q i j ∂Λ := fun i ↦
    (integral_finsetSum Finset.univ fun j _ ↦ hmul_int i j).symm
  simp_rw [hij, hrow]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hmul_int i j,
    integral_prod _ hSumInt]
  exact integral_congr_ae (ae_of_all π fun p ↦ hfib p)

private lemma matrixControlMeasure_armMatrixMeasure_compl_eq_zero {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    {V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    (hnull : (π.prod unitIntervalMeasure)
      ((fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.1.2.2 + q.2 • V q.1) ⁻¹' Sᶜ) = 0)
    (i j : Fin d) :
    ((armMatrixMeasure π V).matrixEntry i j).totalVariation Sᶜ = 0 := by
  let Λ := π.prod unitIntervalMeasure
  let Φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ →
      EuclideanSpace ℝ (Fin d) := fun q ↦ q.1.2.2 + q.2 • V q.1
  by_cases hm : Measurable Φ
  · rw [matrixEntry_armMatrixMeasure, armEntrySignedMeasure,
      SignedMeasure.totalVariation_eq_variation]
    refine le_antisymm ((VectorMeasure.variation_map_le _).trans ?_) bot_le
    rw [Measure.map_apply hm hS_meas.compl]
    refine (VectorMeasure.variation_withDensityᵥ_le Λ (fun q ↦ q.2 * (V q.1 i * V q.1 j))
      (Φ ⁻¹' Sᶜ)).trans ?_
    rw [(withDensity_absolutelyContinuous Λ _) hnull]
  · rw [matrixEntry_armMatrixMeasure, armEntrySignedMeasure,
      VectorMeasure.map_not_measurable _ hm]
    simp [SignedMeasure.totalVariation_zero]

/-- `grillageMeasure` of the zero three-plan is the zero matrix measure. -/
@[simp]
lemma grillageMeasure_zero (d : ℕ) :
    grillageMeasure
      (0 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [grillageMeasure_eq_sub]
  have harm0 : ∀ V, armMatrixMeasure
      (0 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))) V = 0 := fun V ↦ by
    ext s hs i j
    rw [armMatrixMeasure_apply_entry, armEntrySignedMeasure, Measure.zero_prod]
    by_cases hm : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.1.2.2 + q.2 • V q.1)
    · rw [VectorMeasure.map_apply _ hm hs, withDensityᵥ_apply integrable_zero_measure (hm hs),
        Measure.restrict_zero, integral_zero_measure]
      rfl
    · rw [VectorMeasure.map_not_measurable _ hm]
      rfl
  rw [harm0, harm0, sub_self]

/-- `grillageMeasure π` is a symmetric matrix measure for every measure `π`. -/
theorem isSymmMatrixMeasure_grillageMeasure {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))) :
    IsSymmMatrixMeasure (grillageMeasure π) := by
  rw [grillageMeasure_eq_sub]
  exact IsSymmMatrixMeasure.sub
    (isSymmMatrixMeasure_armMatrixMeasure π grillageArmVecLeft)
    (isSymmMatrixMeasure_armMatrixMeasure π grillageArmVecRight)

private lemma aestronglyMeasurable_finset_sum_matrix_local {α ι : Type*} [MeasurableSpace α]
    {d : ℕ} (s : Finset ι) {f : ι → α → Matrix (Fin d) (Fin d) ℝ} {μ : Measure α}
    (hf : ∀ k ∈ s, AEStronglyMeasurable (f k) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ k ∈ s, f k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- **Set-evaluation Fubini identity for `grillageMeasure`**: for any `SFinite` measure `π` on
$(\mathbb{R}^d)^3$ with integrable three-point cost `cost3` and any Borel set `s ⊆ ℝᵈ`,
`p ↦ twoBarMeasure p.1 p.2.1 p.2.2 s` is `π`-integrable and its integral equals
`grillageMeasure π s`. -/
theorem grillageMeasure_apply {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))} [SFinite π]
    (hcost : Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) π)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    Integrable (fun p ↦ twoBarMeasure p.1 p.2.1 p.2.2 s) π ∧
      grillageMeasure π s = ∫ p, twoBarMeasure p.1 p.2.1 p.2.2 s ∂π := by
  obtain ⟨hsqL, hsqR⟩ := integrable_arm_sq_of_cost3 hcost
  let Λ := π.prod unitIntervalMeasure
  have hint_ind : ∀ {V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)},
      Continuous V → Integrable (fun p ↦ ‖V p‖ ^ 2) π →
      Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × ℝ ↦
        (s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
          rankOneSymm (V q.1)) Λ := fun {V} hVc hVsq ↦ by
    have hΦ : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.1.2.2 + q.2 • V q.1) :=
      (by fun_prop : Continuous fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.1.2.2 + q.2 • V q.1).measurable
    have hW_int : ∀ i j : Fin d, Integrable (fun q ↦
        ((s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
          rankOneSymm (V q.1)) i j) Λ := fun i j ↦ by
      have heq : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)) × ℝ ↦
            ((s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
              rankOneSymm (V q.1)) i j) =
          ((fun q ↦ q.1.2.2 + q.2 • V q.1) ⁻¹' s).indicator
            (fun q ↦ q.2 * (V q.1 i * V q.1 j)) := funext fun q ↦ by
        by_cases hq : q.1.2.2 + q.2 • V q.1 ∈ s <;> simp [hq, rankOneSymm_apply, smul_eq_mul]
      rw [heq]
      exact (integrable_armEntryWeight hVc hVsq i j).indicator (hΦ hs)
    have hdecomp : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × ℝ ↦
          (s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
            rankOneSymm (V q.1)) =
        fun q ↦ ∑ i : Fin d, ∑ j : Fin d,
          (((s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
            rankOneSymm (V q.1)) i j) • Matrix.single i j (1 : ℝ) := by
      funext q; ext p r
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ r) h
      · intro i _ hi; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
      · intro h; exact absurd (Finset.mem_univ p) h
    have haesm : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
        (s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
          rankOneSymm (V q.1)) Λ := by
      rw [hdecomp]
      exact aestronglyMeasurable_finset_sum_matrix_local Finset.univ fun i _ ↦
        aestronglyMeasurable_finset_sum_matrix_local Finset.univ fun j _ ↦
          (hW_int i j).aestronglyMeasurable.smul_const (Matrix.single i j (1 : ℝ))
    refine ((hVsq.mul_prod integrable_unitInterval_abs).const_mul (d : ℝ)).mono' haesm
      (ae_of_all _ fun q ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hsq_sum : ∑ i : Fin d, ∑ j : Fin d, ‖rankOneSymm (V q.1) i j‖ ^ (2 : ℝ) =
        (‖V q.1‖ ^ 2) ^ 2 := by
      simp_rw [Real.rpow_two, rankOneSymm_apply, Real.norm_eq_abs, sq_abs, mul_pow,
        ← Finset.mul_sum, ← Finset.sum_mul]
      have hv : ∑ k : Fin d, (V q.1 k) ^ 2 = ‖V q.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [hv, ← sq]
    have hfro : ‖rankOneSymm (V q.1)‖ = ‖V q.1‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, hsq_sum, Real.sqrt_sq (sq_nonneg _)]
    have hnorm_sum : ‖rankOneSymm (V q.1)‖ ≤ (d : ℝ) * ‖V q.1‖ ^ 2 := by
      by_cases hd : d = 0
      · subst hd; simp [hfro, EuclideanSpace.norm_sq_eq]
      · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
        rw [hfro]; exact le_mul_of_one_le_left (sq_nonneg _) hd1
    have hind : |s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1)| ≤ 1 := by
      by_cases hq : q.1.2.2 + q.2 • V q.1 ∈ s <;> simp [hq]
    calc |s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1)| * |q.2| * ‖rankOneSymm (V q.1)‖
        ≤ 1 * |q.2| * ((d : ℝ) * ‖V q.1‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hind (abs_nonneg _)) hnorm_sum
            (norm_nonneg _) (by positivity)
      _ = (d : ℝ) * (‖V q.1‖ ^ 2 * |q.2|) := by ring
  have hVcL : Continuous (grillageArmVecLeft (d := d)) := by unfold grillageArmVecLeft; fun_prop
  have hVcR : Continuous (grillageArmVecRight (d := d)) := by unfold grillageArmVecRight; fun_prop
  have hindL := hint_ind hVcL hsqL
  have hindR := hint_ind hVcR hsqR
  have hpt : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ twoBarMeasure p.1 p.2.1 p.2.2 s) =
      fun p ↦
        (∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • grillageArmVecLeft p) * u) •
            rankOneSymm (grillageArmVecLeft p) ∂unitIntervalMeasure) -
          ∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • grillageArmVecRight p) * u) •
            rankOneSymm (grillageArmVecRight p) ∂unitIntervalMeasure :=
    funext fun p ↦ by
      rw [twoBarMeasure_apply_eq_unitInterval _ _ _ hs, integral_smul_const, integral_smul_const]
      rfl
  have hint_tb : Integrable (fun p ↦ twoBarMeasure p.1 p.2.1 p.2.2 s) π := by
    rw [hpt]
    exact hindL.integral_prod_left.sub hindR.integral_prod_left
  refine ⟨hint_tb, ?_⟩
  rw [grillageMeasure_eq_sub, sub_apply]
  have harm_int : ∀ {V : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)},
      Continuous V → Integrable (fun p ↦ ‖V p‖ ^ 2) π →
      Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × ℝ ↦
        (s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
          rankOneSymm (V q.1)) Λ →
      armMatrixMeasure π V s =
        ∫ p, ∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
          rankOneSymm (V p) ∂unitIntervalMeasure ∂π := fun {V} hVc hVsq hind ↦ by
    ext i j
    rw [armMatrixMeasure_apply_entry_eq hVc hVsq hs i j]
    have heval_l :
        (∫ q in (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.1.2.2 + q.2 • V q.1) ⁻¹' s,
            q.2 * (V q.1 i * V q.1 j) ∂Λ) =
          ∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
              EuclideanSpace ℝ (Fin d)) × ℝ,
            ((s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
              rankOneSymm (V q.1)) i j ∂Λ := by
      have hΦ : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.1.2.2 + q.2 • V q.1) :=
        (by fun_prop : Continuous fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × ℝ ↦ q.1.2.2 + q.2 • V q.1).measurable
      rw [← integral_indicator (hΦ hs)]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      by_cases hq : q.1.2.2 + q.2 • V q.1 ∈ s <;> simp [hq, rankOneSymm_apply, smul_eq_mul]
    rw [heval_l]
    have houter : (∫ p, ∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
        rankOneSymm (V p) ∂unitIntervalMeasure ∂π) i j =
        ∫ p, (∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
          rankOneSymm (V p) ∂unitIntervalMeasure) i j ∂π := by
      calc (∫ p, ∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
              rankOneSymm (V p) ∂unitIntervalMeasure ∂π) i j
          = (MeasureTheory.VectorMeasure.matrixEntryCLM i j)
              (∫ p, ∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
                rankOneSymm (V p) ∂unitIntervalMeasure ∂π) :=
            (MeasureTheory.VectorMeasure.matrixEntryCLM_apply i j _).symm
        _ = ∫ p, (MeasureTheory.VectorMeasure.matrixEntryCLM i j)
              (∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
                rankOneSymm (V p) ∂unitIntervalMeasure) ∂π :=
            ((MeasureTheory.VectorMeasure.matrixEntryCLM i j).integral_comp_comm
              hind.integral_prod_left).symm
        _ = ∫ p, (∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
              rankOneSymm (V p) ∂unitIntervalMeasure) i j ∂π :=
            integral_congr_ae (ae_of_all _ fun p ↦
              MeasureTheory.VectorMeasure.matrixEntryCLM_apply i j _)
    have hinner : ∀ p, (∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
        rankOneSymm (V p) ∂unitIntervalMeasure) i j =
        ∫ u, ((s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
          rankOneSymm (V p)) i j ∂unitIntervalMeasure := fun p ↦ by
      have h1 : Integrable (fun u : ℝ ↦
          s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) unitIntervalMeasure := by
        have hΦp : Measurable (fun u : ℝ ↦ p.2.2 + u • V p) :=
          (by fun_prop : Continuous fun u : ℝ ↦ p.2.2 + u • V p).measurable
        have hcon : (fun u : ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) =
            ((fun u : ℝ ↦ p.2.2 + u • V p) ⁻¹' s).indicator (fun u ↦ u) :=
          funext fun u ↦ by by_cases hu : p.2.2 + u • V p ∈ s <;> simp [hu]
        rw [hcon]
        exact (integrable_unitInterval_abs.mono' continuous_id.aestronglyMeasurable
          (ae_of_all _ fun u ↦ by simp [Real.norm_eq_abs])).indicator (hΦp hs)
      calc (∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
              rankOneSymm (V p) ∂unitIntervalMeasure) i j
          = (MeasureTheory.VectorMeasure.matrixEntryCLM i j)
              (∫ u, (s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
                rankOneSymm (V p) ∂unitIntervalMeasure) :=
            (MeasureTheory.VectorMeasure.matrixEntryCLM_apply i j _).symm
        _ = ∫ u, (MeasureTheory.VectorMeasure.matrixEntryCLM i j)
              ((s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
                rankOneSymm (V p)) ∂unitIntervalMeasure :=
            ((MeasureTheory.VectorMeasure.matrixEntryCLM i j).integral_comp_comm
              (h1.smul_const (rankOneSymm (V p)))).symm
        _ = ∫ u, ((s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
              rankOneSymm (V p)) i j ∂unitIntervalMeasure :=
            integral_congr_ae (ae_of_all _ fun u ↦
              MeasureTheory.VectorMeasure.matrixEntryCLM_apply i j _)
    rw [houter]
    simp_rw [hinner]
    have hint_ij : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × ℝ ↦
        ((s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
          rankOneSymm (V q.1)) i j) (π.prod unitIntervalMeasure) :=
      MeasureTheory.VectorMeasure.integrable_matrixEntry hind i j
    calc (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)) × ℝ,
            ((s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
              rankOneSymm (V q.1)) i j ∂Λ)
        = ∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)) × ℝ,
            ((s.indicator (fun _ ↦ (1 : ℝ)) (q.1.2.2 + q.2 • V q.1) * q.2) •
              rankOneSymm (V q.1)) i j ∂(π.prod unitIntervalMeasure) := rfl
      _ = ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d),
            ∫ u : ℝ, ((s.indicator (fun _ ↦ (1 : ℝ)) (p.2.2 + u • V p) * u) •
              rankOneSymm (V p)) i j ∂unitIntervalMeasure ∂π :=
          integral_prod _ hint_ij
  rw [harm_int hVcL hsqL hindL, harm_int hVcR hsqR hindR,
    ← integral_sub hindL.integral_prod_left hindR.integral_prod_left, ← hpt]

/-- Nonnegative scalar homogeneity of `grillageMeasure` under measure scaling. -/
theorem grillageMeasure_smul_ofReal {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))} [SFinite π]
    (hcost : Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) π) {c : ℝ} (hc : 0 ≤ c) :
    grillageMeasure (ENNReal.ofReal c • π) = c • grillageMeasure π := by
  have hcost_c : Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) (ENNReal.ofReal c • π) :=
    hcost.smul_measure ENNReal.ofReal_ne_top
  ext s hs
  rw [(grillageMeasure_apply hcost_c hs).2, smul_apply,
    (grillageMeasure_apply hcost hs).2, integral_smul_measure, ENNReal.toReal_ofReal hc]

/-- Evaluation of `grillageMeasure` on a Dirac three-plan recovers `twoBarMeasure`. -/
theorem grillageMeasure_dirac {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    grillageMeasure (Measure.dirac p) = twoBarMeasure p.1 p.2.1 p.2.2 := by
  have hcost : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ cost3 q.1 q.2.1 q.2.2) (Measure.dirac p) :=
    integrable_dirac (by simp)
  ext s hs
  rw [(grillageMeasure_apply hcost hs).2, integral_dirac]

/-- **Beckmann nuclear-norm energy bound for `grillageMeasure`**: for any `SFinite` measure `π` on
$(\mathbb{R}^d)^3$ with integrable three-point cost `cost3`,
$\int \varrho^0(\sigma_\pi) \le \iiint c(x, y, z)\,\mathrm{d}\pi(x, y, z)$. -/
theorem beckmannEnergy_grillageMeasure_le {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))} [SFinite π]
    (hcost : Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) π) :
    beckmannEnergy (grillageMeasure π) ≤ ∫ p, cost3 p.1 p.2.1 p.2.2 ∂π := by
  obtain ⟨hsqL, hsqR⟩ := integrable_arm_sq_of_cost3 hcost
  have hbL := beckmannEnergy_armMatrixMeasure (by unfold grillageArmVecLeft; fun_prop) hsqL
  have hbR := beckmannEnergy_armMatrixMeasure (by unfold grillageArmVecRight; fun_prop) hsqR
  rw [grillageMeasure_eq_sub]
  calc beckmannEnergy (armMatrixMeasure π grillageArmVecLeft -
        armMatrixMeasure π grillageArmVecRight)
      = beckmannEnergy (armMatrixMeasure π grillageArmVecLeft +
          -armMatrixMeasure π grillageArmVecRight) := by rw [sub_eq_add_neg]
    _ ≤ beckmannEnergy (armMatrixMeasure π grillageArmVecLeft) +
          beckmannEnergy (-armMatrixMeasure π grillageArmVecRight) :=
        beckmannEnergy_add_le _ _
    _ = (∫ p, ‖grillageArmVecLeft p‖ ^ 2 / 2 ∂π) +
          ∫ p, ‖grillageArmVecRight p‖ ^ 2 / 2 ∂π := by
        rw [beckmannEnergy_neg, hbL, hbR]
    _ = ∫ p, cost3 p.1 p.2.1 p.2.2 ∂π := by
        rw [← integral_add (hsqL.div_const 2) (hsqR.div_const 2)]
        refine integral_congr_ae (ae_of_all π fun p ↦ ?_)
        dsimp only
        rw [cost3_apply, grillageArmVecLeft, grillageArmVecRight, norm_sub_rev p.1 p.2.2,
          norm_sub_rev p.2.1 p.2.2]
        ring

/-- **Distributional Hessian pairing for `grillageMeasure`**: for any `SFinite` measure `π` on
$(\mathbb{R}^d)^3$ with integrable `cost3` and any $\varphi \in C_c^2(\mathbb{R}^d)$,
$\langle \nabla^2 \varphi, \sigma_\pi \rangle = \iiint \langle \varphi, f^{x,y,z} \rangle\,
\mathrm{d}\pi(x, y, z)$. -/
theorem pairMatrix_hessianMatrix_grillageMeasure {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))} [SFinite π]
    (hcost : Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) π)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_cs : HasCompactSupport φ) :
    Integrable (fun p ↦ (basicPointLoad p.1 p.2.1 p.2.2).eval φ) π ∧
      pairMatrix (hessianMatrix φ) (grillageMeasure π) =
        ∫ p, (basicPointLoad p.1 p.2.1 p.2.2).eval φ ∂π := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hsqL, hsqR⟩ := integrable_arm_sq_of_cost3 hcost
  have hH_cs : HasCompactSupport (hessianMatrix φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ ?_
    by_contra hnt
    have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
      ((isOpen_compl_iff.mpr (isClosed_tsupport φ)).mem_nhds hnt)
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
    have hH0 : hessianMatrix φ x = 0 := by
      ext i j
      have hfd1 : (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        (hev.fderiv (𝕜 := ℝ)).mono fun _ hy ↦ by dsimp only; rw [hy]; simp
      rw [hessianMatrix_apply, (hfd1.fderiv (𝕜 := ℝ)).eq_of_nhds]; simp
    exact hx hH0
  let B : ℝ := ∑ i : Fin d, ∑ j : Fin d,
    sSup (Set.range fun x : E ↦ |hessianMatrix φ x i j|) + 1
  have hij_bound : ∀ i j : Fin d, ∃ C : ℝ, ∀ x : E, |hessianMatrix φ x i j| ≤ C := fun i j ↦ by
    have hcs_ij : HasCompactSupport (fun x ↦ hessianMatrix φ x i j) :=
      hH_cs.comp_left (g := fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i j) rfl
    exact hcs_ij.exists_bound_of_continuous (continuous_hessianMatrix_apply hφ i j)
  have hB : ∀ x (i j : Fin d), |hessianMatrix φ x i j| ≤ B := fun x i j ↦ by
    obtain ⟨C, hC⟩ := hij_bound i j
    have hbdd : BddAbove (Set.range fun y : E ↦ |hessianMatrix φ y i j|) :=
      ⟨C, by rintro _ ⟨y, rfl⟩; exact hC y⟩
    have hle1 : |hessianMatrix φ x i j| ≤ sSup (Set.range fun y : E ↦ |hessianMatrix φ y i j|) :=
      le_csSup hbdd ⟨x, rfl⟩
    have hnn : ∀ a b : Fin d, 0 ≤ sSup (Set.range fun y : E ↦ |hessianMatrix φ y a b|) :=
      fun a b ↦ by
        obtain ⟨Ca, hCa⟩ := hij_bound a b
        exact (abs_nonneg _).trans (le_csSup ⟨Ca, by rintro _ ⟨y, rfl⟩; exact hCa y⟩ ⟨0, rfl⟩)
    have hsum_le : sSup (Set.range fun y : E ↦ |hessianMatrix φ y i j|) ≤
        ∑ a : Fin d, ∑ b : Fin d, sSup (Set.range fun y : E ↦ |hessianMatrix φ y a b|) :=
      (Finset.single_le_sum (fun b _ ↦ hnn i b) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b)
          (Finset.mem_univ i))
    dsimp [B]; linarith
  obtain ⟨hIntL, hpairL⟩ := pairMatrix_hessianMatrix_armMatrixMeasure
    (by unfold grillageArmVecLeft; fun_prop) hsqL hφ hB
  obtain ⟨hIntR, hpairR⟩ := pairMatrix_hessianMatrix_armMatrixMeasure
    (by unfold grillageArmVecRight; fun_prop) hsqR hφ hB
  have hpair_sub : pairMatrix (hessianMatrix φ) (grillageMeasure π) =
      pairMatrix (hessianMatrix φ) (armMatrixMeasure π grillageArmVecLeft) -
        pairMatrix (hessianMatrix φ) (armMatrixMeasure π grillageArmVecRight) := by
    rw [grillageMeasure_eq_sub, pairMatrix_def, pairMatrix_def, pairMatrix_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [VectorMeasure.matrixEntry_sub]
    have htv : ∀ s : SignedMeasure E,
        Integrable (fun x ↦ hessianMatrix φ x i j) s.totalVariation := fun s ↦
      (integrable_const B).mono' (continuous_hessianMatrix_apply hφ i j).aestronglyMeasurable
        (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hB x i j))
    have hiL : ((armMatrixMeasure π grillageArmVecLeft).matrixEntry i j).Integrable
        (fun x ↦ hessianMatrix φ x i j) := by
      rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]; exact htv _
    have hiR : ((armMatrixMeasure π grillageArmVecRight).matrixEntry i j).Integrable
        (fun x ↦ hessianMatrix φ x i j) := by
      rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]; exact htv _
    rw [pairSigned_eq_vectorMeasure_integral (htv _), sub_eq_add_neg,
      VectorMeasure.integral_add_vectorMeasure hiL hiR.neg_vectorMeasure,
      VectorMeasure.integral_neg_vectorMeasure,
      ← pairSigned_eq_vectorMeasure_integral (htv _),
      ← pairSigned_eq_vectorMeasure_integral (htv _)]
    ring
  have hbpl_eq : (fun p : E × E × E ↦ (basicPointLoad p.1 p.2.1 p.2.2).eval φ) =
      fun p : E × E × E ↦
        (φ p.2.2 - φ (p.2.2 + grillageArmVecLeft p) -
          ⟪gradient φ (p.2.2 + grillageArmVecLeft p), -(grillageArmVecLeft p)⟫) -
        (φ p.2.2 - φ (p.2.2 + grillageArmVecRight p) -
          ⟪gradient φ (p.2.2 + grillageArmVecRight p), -(grillageArmVecRight p)⟫) :=
    funext fun p ↦ by
      simp only [basicPointLoad_eval, grillageArmVecLeft, grillageArmVecRight,
        add_sub_cancel, neg_sub]
      ring
  refine ⟨hbpl_eq ▸ hIntL.sub hIntR, ?_⟩
  rw [hpair_sub, hpairL, hpairR, ← integral_sub hIntL hIntR, ← hbpl_eq]

private lemma diameterBall_segment_mem {d : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} {x y z : EuclideanSpace ℝ (Fin d)} {u : ℝ}
    (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ diameterBall x y) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    z + u • (x - z) ∈ diameterBallUnion A B ∧ z + u • (y - z) ∈ diameterBallUnion A B := by
  have hconv : Convex ℝ (diameterBall x y) := by
    rw [diameterBall_def]; exact convex_closedBall _ _
  have hcomb : ∀ w : EuclideanSpace ℝ (Fin d), z + u • (w - z) = (1 - u) • z + u • w := fun w ↦ by
    rw [sub_smul, one_smul, smul_sub]; abel
  refine ⟨mem_diameterBallUnion_iff.mpr ⟨x, hx, y, hy, ?_⟩,
    mem_diameterBallUnion_iff.mpr ⟨x, hx, y, hy, ?_⟩⟩
  · rw [hcomb x]
    exact hconv hz (left_mem_diameterBall x y) (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  · rw [hcomb y]
    exact hconv hz (right_mem_diameterBall x y) (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

private lemma matrixControlMeasure_grillageMeasure_compl_eq_zero {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : IsClosed A) (hB : IsClosed B)
    (hae : ∀ᵐ p ∂π, p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ diameterBall p.1 p.2.1) :
    matrixControlMeasure (grillageMeasure π) (diameterBallUnion A B)ᶜ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := diameterBallUnion A B
  have hS_meas : MeasurableSet S := measurableSet_diameterBallUnion_of_isClosed hA hB
  let Λ := π.prod unitIntervalMeasure
  have hae_fst : ∀ᵐ q ∂Λ, q.1.1 ∈ A ∧ q.1.2.1 ∈ B ∧ q.1.2.2 ∈ diameterBall q.1.1 q.1.2.1 := by
    rw [ae_iff] at hae ⊢
    have hset : {q : (E × E × E) × ℝ |
        ¬(q.1.1 ∈ A ∧ q.1.2.1 ∈ B ∧ q.1.2.2 ∈ diameterBall q.1.1 q.1.2.1)} =
        {p : E × E × E | ¬(p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ diameterBall p.1 p.2.1)} ×ˢ Set.univ := by
      ext q; simp
    rw [hset, Measure.prod_prod, hae, zero_mul]
  have hΛ_L0 : Λ ((fun q : (E × E × E) × ℝ ↦
      q.1.2.2 + q.2 • grillageArmVecLeft q.1) ⁻¹' Sᶜ) = 0 := by
    change Λ {q | ¬(q.1.2.2 + q.2 • (q.1.1 - q.1.2.2) ∈ S)} = 0
    rw [ae_iff.symm]
    filter_upwards [hae_fst, ae_mem_Icc_prod_unitInterval π] with q hq hu
    exact (diameterBall_segment_mem hq.1 hq.2.1 hq.2.2 hu).1
  have hΛ_R0 : Λ ((fun q : (E × E × E) × ℝ ↦
      q.1.2.2 + q.2 • grillageArmVecRight q.1) ⁻¹' Sᶜ) = 0 := by
    change Λ {q | ¬(q.1.2.2 + q.2 • (q.1.2.1 - q.1.2.2) ∈ S)} = 0
    rw [ae_iff.symm]
    filter_upwards [hae_fst, ae_mem_Icc_prod_unitInterval π] with q hq hu
    exact (diameterBall_segment_mem hq.1 hq.2.1 hq.2.2 hu).2
  have hentry_zero : ∀ i j : Fin d,
      ((grillageMeasure π).matrixEntry i j).totalVariation Sᶜ = 0 := fun i j ↦ by
    rw [grillageMeasure_eq_sub, VectorMeasure.matrixEntry_sub]
    have hsub_le : ((armMatrixMeasure π grillageArmVecLeft).matrixEntry i j -
        (armMatrixMeasure π grillageArmVecRight).matrixEntry i j).totalVariation ≤
        ((armMatrixMeasure π grillageArmVecLeft).matrixEntry i j).totalVariation +
          ((armMatrixMeasure π grillageArmVecRight).matrixEntry i j).totalVariation := by
      simp_rw [SignedMeasure.totalVariation_eq_variation, sub_eq_add_neg]
      exact VectorMeasure.variation_add_le.trans (by rw [VectorMeasure.variation_neg])
    have hL0 := matrixControlMeasure_armMatrixMeasure_compl_eq_zero hS_meas hΛ_L0 i j
    have hR0 := matrixControlMeasure_armMatrixMeasure_compl_eq_zero hS_meas hΛ_R0 i j
    refine le_antisymm ((hsub_le Sᶜ).trans ?_) bot_le
    change ((armMatrixMeasure π grillageArmVecLeft).matrixEntry i j).totalVariation Sᶜ +
      ((armMatrixMeasure π grillageArmVecRight).matrixEntry i j).totalVariation Sᶜ ≤ 0
    rw [hL0, hR0, add_zero]
  rw [matrixControlMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ hentry_zero i j

/-- **General diameter-ball concentration of `grillageMeasure`**: whenever `A` and `B` are closed
subsets of $\mathbb{R}^d$, `π` is a measure on $(\mathbb{R}^d)^3$, and `π`-almost every
$(x, y, z)$ satisfies $x \in A$, $y \in B$, and
$z \in B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$,
`matrixControlMeasure (grillageMeasure π)` vanishes outside `diameterBallUnion A B` and its
topological support lies in `closure (diameterBallUnion A B)`. -/
theorem matrixControlMeasure_grillageMeasure_compl_diameterBallUnion_eq_zero {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : IsClosed A) (hB : IsClosed B)
    (hae : ∀ᵐ p ∂π, p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ diameterBall p.1 p.2.1) :
    matrixControlMeasure (grillageMeasure π) (diameterBallUnion A B)ᶜ = 0 ∧
      (∀ s, MeasurableSet s → Disjoint s (diameterBallUnion A B) → grillageMeasure π s = 0) ∧
      (∀ i j, ((grillageMeasure π).matrixEntry i j).totalVariation.support ⊆
        closure (diameterBallUnion A B)) ∧
      (matrixControlMeasure (grillageMeasure π)).support ⊆ closure (diameterBallUnion A B) := by
  have hctrl0 : matrixControlMeasure (grillageMeasure π) (diameterBallUnion A B)ᶜ = 0 :=
    matrixControlMeasure_grillageMeasure_compl_eq_zero hA hB hae
  have hdisj : ∀ s, MeasurableSet s → Disjoint s (diameterBallUnion A B) →
      grillageMeasure π s = 0 := fun s _ hds ↦ by
    ext i j
    rw [Matrix.zero_apply, ← VectorMeasure.matrixEntry_apply]
    have htv0 : ((grillageMeasure π).matrixEntry i j).totalVariation s = 0 :=
      measure_mono_null hds.subset_compl_right
        (le_zero_iff.mp ((totalVariation_matrixEntry_le_matrixControlMeasure _ i j _).trans_eq
          hctrl0))
    have h1 := ((grillageMeasure π).matrixEntry i j).eNorm_measure_le_variation s
    rw [Real.eNorm_eq_ofReal_abs, ← SignedMeasure.totalVariation_eq_variation, htv0,
      nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    exact abs_nonpos_iff.mp h1
  have hsupp_ctrl :
      (matrixControlMeasure (grillageMeasure π)).support ⊆ closure (diameterBallUnion A B) := by
    refine Measure.support_subset_of_isClosed isClosed_closure ?_
    rw [mem_ae_iff]
    exact measure_mono_null (compl_subset_compl.mpr subset_closure) hctrl0
  exact ⟨hctrl0, hdisj, fun i j ↦
    (Measure.support_mono (totalVariation_matrixEntry_le_matrixControlMeasure _ i j)).trans
      hsupp_ctrl, hsupp_ctrl⟩

end GrillageMeasure

end Papers.arxiv_2412_00516
