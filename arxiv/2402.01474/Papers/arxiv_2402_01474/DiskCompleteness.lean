module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Baur, Timo Weidl, "Eigenvalues of
   the magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field
   limit", arXiv:2402.01474, https://arxiv.org/abs/2402.01474v3, DOI:
   https://doi.org/10.1007/s13324-024-01008-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01474.BranchAsymptotics
public import Papers.arxiv_2402_01474.DiskBasis
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Papers.arxiv_2402_01474.KummerSturmLiouville
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthonormality, Completeness, and `L²` Hilbert Basis of Magnetic Disk Eigenfunctions

This module completes the Section 2.1 spectral description of the constant-field magnetic
Dirichlet problem on `diskDomain R` (`0 < R`, `0 < B`) from Matthias Baur and Timo Weidl
(`arXiv:2402.01474v3`):

1. **Normalized form-domain eigenvectors (`diskEigenvecForm`)**: unit `L²`-norm eigenvectors
   with exact weak eigenvalue equation `energyForm (diskEigenvecForm R B hR hB idx) v =`
   `(diskBranch R idx.1.1 idx.2 B : ℂ) * ⟪valueCLM (diskEigenvecForm R B hR hB idx), valueCLM v⟫_ℂ`.
2. **Orthonormality (`orthonormal_valueCLM_diskEigenvecForm`)**: polar coordinate separation via
   `angHarmonic_polar` and `Real.kummerM_green_identity`.
3. **Completeness and `HilbertBasis` (`orthogonal_span_diskEigenvecForm_eq_bot`,
   `diskHilbertBasis`)**: angular Fourier completeness on `AddCircle (2 * π)` combined with the
   weighted Kummer Sturm–Liouville completeness theorem on `(0, B R² / 2)`.

All declarations are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Interval NNReal Real Topology

namespace Papers.arxiv_2402_01474

/-! ### Section 1: Form-Domain Transport and Normalized Disk Eigenvectors -/

private lemma norm_valueCLM_cast_smul {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω₁ = Ω₂)
    (B : ℝ) (c : ℂ) (u : MagneticDirichlet.FormDomain Ω₁ B) :
    ‖MagneticDirichlet.valueCLM Ω₂ B (c • (h ▸ u))‖ =
      ‖c‖ * ‖MagneticDirichlet.valueCLM Ω₁ B u‖ := by
  subst h; simp [map_smul, norm_smul]

private lemma energyForm_cast_smul {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω₁ = Ω₂)
    (B : ℝ) (u : MagneticDirichlet.FormDomain Ω₁ B) (c : ℂ) (hc : starRingEnd ℂ c = c)
    (lam : ℂ) (hu : ∀ w, MagneticDirichlet.energyForm Ω₁ B u w =
      lam * ⟪MagneticDirichlet.valueCLM Ω₁ B u, MagneticDirichlet.valueCLM Ω₁ B w⟫_ℂ)
    (v : MagneticDirichlet.FormDomain Ω₂ B) :
    MagneticDirichlet.energyForm Ω₂ B (c • (h ▸ u)) v =
      lam * ⟪MagneticDirichlet.valueCLM Ω₂ B (c • (h ▸ u)),
        MagneticDirichlet.valueCLM Ω₂ B v⟫_ℂ := by
  subst h
  have hL : MagneticDirichlet.energyForm Ω₁ B (c • u) v =
      starRingEnd ℂ c * MagneticDirichlet.energyForm Ω₁ B u v := by
    rw [← MagneticDirichlet.sesqEnergyForm_apply,
      (MagneticDirichlet.sesqEnergyForm Ω₁ B).map_smulₛₗ c u,
      smul_apply, smul_eq_mul, MagneticDirichlet.sesqEnergyForm_apply]
  have hR : MagneticDirichlet.valueCLM Ω₁ B (c • u) = c • MagneticDirichlet.valueCLM Ω₁ B u :=
    (MagneticDirichlet.valueCLM Ω₁ B).map_smul c u
  rw [hL, hR, hu v, inner_smul_left, hc]
  ring

private lemma energyForm_cast_diskEigenfunForm {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (idx : DiskMode) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ = Ω)
    (c : ℂ) (hc : starRingEnd ℂ c = c) (v : MagneticDirichlet.FormDomain Ω B) :
    MagneticDirichlet.energyForm Ω B (c • (hΩ ▸ diskEigenfunForm R B hR hB idx)) v =
      (diskBranch R idx.1.1 idx.2 B : ℂ) *
        ⟪MagneticDirichlet.valueCLM Ω B (c • (hΩ ▸ diskEigenfunForm R B hR hB idx)),
          MagneticDirichlet.valueCLM Ω B v⟫_ℂ := by
  have hlam : ((((idx.2 : ℝ) + |(idx.2 : ℝ)| + 1 -
      2 * Real.kummerParamRoot (|(idx.2 : ℝ)| + 1) idx.1.1 (B * R ^ 2 / 2)) * B : ℂ)) =
      (diskBranch R idx.1.1 idx.2 B : ℂ) := by
    rw [diskBranch_def]; push_cast; rfl
  exact energyForm_cast_smul hΩ B (diskEigenfunForm R B hR hB idx) c hc _
    (fun w ↦ by rw [energyForm_diskEigenfunForm, hlam]) v

private lemma inner_valueCLM_cast_eq_setIntegral {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (idx : DiskMode) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ = Ω)
    (f : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪MagneticDirichlet.valueCLM Ω B (hΩ ▸ diskEigenfunForm R B hR hB idx), f⟫_ℂ =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        starRingEnd ℂ (diskEigenfunRaw R B idx x) * f x := by
  subst hΩ
  rw [valueCLM_diskEigenfunForm, L2.inner_def]
  refine integral_congr_ae ((memLp_diskEigenfunRaw R B idx).coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [hx, RCLike.inner_apply']

private lemma inner_valueCLM_cast_self_eq_setIntegral {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (idx₁ idx₂ : DiskMode) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ = Ω) :
    ⟪MagneticDirichlet.valueCLM Ω B (hΩ ▸ diskEigenfunForm R B hR hB idx₁),
        MagneticDirichlet.valueCLM Ω B (hΩ ▸ diskEigenfunForm R B hR hB idx₂)⟫_ℂ =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        starRingEnd ℂ (diskEigenfunRaw R B idx₁ x) * diskEigenfunRaw R B idx₂ x := by
  subst hΩ
  rw [valueCLM_diskEigenfunForm, valueCLM_diskEigenfunForm, L2.inner_def]
  refine integral_congr_ae (((memLp_diskEigenfunRaw R B idx₁).coeFn_toLp.and
    (memLp_diskEigenfunRaw R B idx₂).coeFn_toLp).mono fun x ⟨h1, h2⟩ ↦ ?_)
  dsimp only; rw [h1, h2, RCLike.inner_apply']

private def normFactor (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) : ℝ :=
  ‖MagneticDirichlet.valueCLM
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B
    (diskEigenfunForm R B hR hB idx)‖⁻¹

private lemma normFactor_pos {R B : ℝ} (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) :
    0 < normFactor R B hR hB idx :=
  inv_pos.mpr (norm_valueCLM_diskEigenfunForm_pos hR hB idx)

/-- `L²`-normalized magnetic Dirichlet eigenfunction in
`MagneticDirichlet.FormDomain (diskDomain R) B` for radial index `idx.1` (`≥ 1`) and angular
momentum `idx.2 : ℤ`. -/
def diskEigenvecForm (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) :
    MagneticDirichlet.FormDomain (diskDomain R) B :=
  ((normFactor R B hR hB idx : ℝ) : ℂ) •
    ((diskDomain_def R).symm ▸ diskEigenfunForm R B hR hB idx)

/-- Definitional unfolding of `diskEigenvecForm`. -/
theorem diskEigenvecForm_def (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) :
    diskEigenvecForm R B hR hB idx =
      ((‖MagneticDirichlet.valueCLM (diskDomain R) B
          ((diskDomain_def R).symm ▸ diskEigenfunForm R B hR hB idx)‖⁻¹ : ℝ) : ℂ) •
        ((diskDomain_def R).symm ▸ diskEigenfunForm R B hR hB idx) := by
  unfold diskEigenvecForm normFactor
  have h : ∀ {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω₁ = Ω₂)
      (u : MagneticDirichlet.FormDomain Ω₁ B),
      ‖MagneticDirichlet.valueCLM Ω₁ B u‖ = ‖MagneticDirichlet.valueCLM Ω₂ B (hΩ ▸ u)‖ := by
    intro Ω₁ Ω₂ hΩ u; subst hΩ; rfl
  rw [h (diskDomain_def R).symm (diskEigenfunForm R B hR hB idx)]

/-- Unit `L²(diskDomain R)` norm of `valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx)`. -/
theorem norm_valueCLM_diskEigenvecForm (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) :
    ‖MagneticDirichlet.valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx)‖ = 1 := by
  rw [diskEigenvecForm, norm_valueCLM_cast_smul, Complex.norm_real,
    Real.norm_of_nonneg (normFactor_pos hR hB idx).le, normFactor,
    inv_mul_cancel₀ (norm_valueCLM_diskEigenfunForm_pos hR hB idx).ne']

/-- Weak variational eigenvalue equation for the normalized eigenvector `diskEigenvecForm` against
every `v : MagneticDirichlet.FormDomain (diskDomain R) B`. -/
theorem energyForm_diskEigenvecForm (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (idx : DiskMode)
    (v : MagneticDirichlet.FormDomain (diskDomain R) B) :
    MagneticDirichlet.energyForm (diskDomain R) B (diskEigenvecForm R B hR hB idx) v =
      (diskBranch R idx.1.1 idx.2 B : ℂ) *
        ⟪MagneticDirichlet.valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx),
          MagneticDirichlet.valueCLM (diskDomain R) B v⟫_ℂ :=
  energyForm_cast_diskEigenfunForm hR hB idx (diskDomain_def R).symm
    ((normFactor R B hR hB idx : ℝ) : ℂ) (Complex.conj_ofReal _) v

/-! ### Section 2: Polar Coordinate Integration on the Disk -/

private def euclidOfProd : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_euclidOfProd : MeasurePreserving euclidOfProd volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm

private def polarPt (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

private lemma euclidOfProd_polarCoord_symm (p : ℝ × ℝ) :
    euclidOfProd (polarCoord.symm p) = polarPt p.1 p.2 := by
  ext i
  fin_cases i <;> rfl

private lemma polarPt_eq_add (r θ : ℝ) :
    polarPt r θ = (r * Real.cos θ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (r * Real.sin θ) • EuclideanSpace.single (1 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp [polarPt]

private lemma continuous_polarPt : Continuous (fun p : ℝ × ℝ ↦ polarPt p.1 p.2) :=
  (((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).smul continuous_const).add
    ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).smul continuous_const)).congr
    fun p ↦ (polarPt_eq_add p.1 p.2).symm

private lemma norm_polarPt {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPt r θ‖ = r := by
  have hsq : ‖polarPt r θ‖ ^ 2 = r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [polarPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp hsq

private lemma polar_integrableOn_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (_hR : 0 < R) {F : EuclideanSpace ℝ (Fin 2) → E} (hF_sm : StronglyMeasurable F)
    (hF_int : IntegrableOn F (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • F (polarPt p.1 p.2))
      (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
  refine ⟨(continuous_fst.stronglyMeasurable.smul
    (hF_sm.comp_measurable continuous_polarPt.measurable)).aestronglyMeasurable, ?_⟩
  let G : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (fun x ↦ ‖F x‖ₑ) (euclidOfProd q)
  have hle : ∫⁻ p in Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ‖p.1 • F (polarPt p.1 p.2)‖ₑ ≤
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • G (polarCoord.symm p) := by
    calc ∫⁻ p in Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi, ‖p.1 • F (polarPt p.1 p.2)‖ₑ
        = ∫⁻ p in Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal p.1 • G (polarCoord.symm p) := by
          refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
          have hp_ball : polarPt p.1 p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
            simp [Metric.mem_ball, dist_zero_right, norm_polarPt hp.1.1.le, hp.1.2]
          rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg hp.1.1.le,
            ENNReal.ofReal_mul hp.1.1.le, ofReal_norm]
          dsimp only [G]
          rw [smul_eq_mul, euclidOfProd_polarCoord_symm, Set.indicator_of_mem hp_ball]
      _ ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • G (polarCoord.symm p) := by
          refine lintegral_mono_set ?_
          rw [polarCoord_target]
          exact Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl
  refine hle.trans_lt ?_
  have hG : ∫⁻ q, G q =
      ∫⁻ x, (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (fun y ↦ ‖F y‖ₑ) x :=
    measurePreserving_euclidOfProd.lintegral_comp_emb euclidOfProd.measurableEmbedding
      (fun x ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (fun y ↦ ‖F y‖ₑ) x)
  rw [lintegral_comp_polarCoord_symm G, hG, lintegral_indicator measurableSet_ball]
  exact hF_int.2

private lemma setIntegral_ball_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {F : EuclideanSpace ℝ (Fin 2) → E} (hF_sm : StronglyMeasurable F)
    (hF_int : IntegrableOn F (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, F x =
      ∫ r in Set.Ioo 0 R, ∫ θ in Set.Ioo (-Real.pi) Real.pi, r • F (polarPt r θ) := by
  have hpol_int := polar_integrableOn_of_ball hR hF_sm hF_int
  have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, F x =
      ∫ p in polarCoord.target, p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        F (euclidOfProd (polarCoord.symm p)) := by
    rw [← integral_indicator measurableSet_ball,
      ← measurePreserving_euclidOfProd.integral_comp euclidOfProd.measurableEmbedding,
      ← integral_comp_polarCoord_symm]
  have h2 : ∫ p in polarCoord.target, p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        F (euclidOfProd (polarCoord.symm p)) =
      ∫ p in Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • F (polarPt p.1 p.2) := by
    have hcongr : ∀ p ∈ polarCoord.target,
        p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator F
          (euclidOfProd (polarCoord.symm p)) =
        (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ ↦ q.1 • F (polarPt q.1 q.2)) p := fun p hp ↦ by
      rw [polarCoord_target] at hp
      rw [euclidOfProd_polarCoord_symm]
      by_cases hpR : p.1 < R
      · have hball : polarPt p.1 p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
          simp [Metric.mem_ball, dist_zero_right, norm_polarPt hp.1.le, hpR]
        have hmem : p ∈ Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hpR⟩, hp.2⟩
        rw [Set.indicator_of_mem hball, Set.indicator_of_mem hmem]
      · have hball : polarPt p.1 p.2 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
          simp [Metric.mem_ball, dist_zero_right, norm_polarPt hp.1.le, hpR]
        have hmem : p ∉ Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hpR h.1.2
        rw [Set.indicator_of_notMem hball, smul_zero, Set.indicator_of_notMem hmem]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
      setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), polarCoord_target]
    have hinter : (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩
        (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi) =
        Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi :=
      Set.inter_eq_right.mpr (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl)
    rw [hinter]
  rw [h1, h2]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hpol_int
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod (fun p : ℝ × ℝ ↦ p.1 • F (polarPt p.1 p.2)) hpol_int

/-! ### Section 3: Orthonormality of Disk Eigenfunctions -/

private lemma integral_exp_int_mul_I_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp (Complex.I * (k : ℂ) * θ) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hkC : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  let F : ℝ → ℂ := fun θ ↦ (Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * θ)
  have hF : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * θ)) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) θ := by
      simpa using (((hasDerivAt_id θ).ofReal_comp).const_mul (Complex.I * (k : ℂ)))
    have hexp := (Complex.hasDerivAt_exp _).scomp θ hlin
    refine (hexp.const_mul (Complex.I * (k : ℂ))⁻¹).congr_deriv ?_
    rw [smul_eq_mul]; field_simp [hkC]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hexp_eq : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
    rw [show Complex.I * (k : ℂ) * (Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) =
        ((-((k : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.sin_int_mul_pi]
    simp
  dsimp [F]; rw [hexp_eq, sub_self]

private lemma integral_ball_conj_diskEigenfunRaw_mul_eq_zero {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    {idx₁ idx₂ : DiskMode} (hne : idx₁ ≠ idx₂) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      starRingEnd ℂ (diskEigenfunRaw R B idx₁ x) * diskEigenfunRaw R B idx₂ x = 0 := by
  have hcont₁ : Continuous (diskEigenfunRaw R B idx₁) :=
    (contDiff_diskEigenfunRaw R B idx₁).continuous
  have hcont₂ : Continuous (diskEigenfunRaw R B idx₂) :=
    (contDiff_diskEigenfunRaw R B idx₂).continuous
  have hF_cont : Continuous (fun x ↦ starRingEnd ℂ (diskEigenfunRaw R B idx₁ x) *
      diskEigenfunRaw R B idx₂ x) :=
    (Complex.continuous_conj.comp hcont₁).mul hcont₂
  have hF_int : IntegrableOn (fun x ↦ starRingEnd ℂ (diskEigenfunRaw R B idx₁ x) *
      diskEigenfunRaw R B idx₂ x) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume :=
    hF_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R) |>.mono_set
      Metric.ball_subset_closedBall
  rw [setIntegral_ball_eq_polar hR hF_cont.stronglyMeasurable hF_int]
  set m₁ := idx₁.1.1
  set l₁ := idx₁.2
  set m₂ := idx₂.1.1
  set l₂ := idx₂.2
  set b₁ : ℝ := (l₁.natAbs : ℝ) + 1
  set b₂ : ℝ := (l₂.natAbs : ℝ) + 1
  set Z : ℝ := B * R ^ 2 / 2
  set a₁ : ℝ := Real.kummerParamRoot b₁ m₁ Z
  set a₂ : ℝ := Real.kummerParamRoot b₂ m₂ Z
  let rad : ℝ → ℂ := fun r ↦ ((r * r ^ l₁.natAbs * r ^ l₂.natAbs *
    Real.exp (-B * r ^ 2 / 2) * Real.kummerM a₁ b₁ (B * r ^ 2 / 2) *
    Real.kummerM a₂ b₂ (B * r ^ 2 / 2) : ℝ) : ℂ)
  have hpol_eq : ∀ r ∈ Set.Ioo 0 R, ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      r • (starRingEnd ℂ (diskEigenfunRaw R B idx₁ (polarPt r θ)) *
        diskEigenfunRaw R B idx₂ (polarPt r θ)) =
        rad r * Complex.exp (Complex.I * ((l₂ - l₁ : ℤ) : ℂ) * θ) := fun r hr θ _ ↦ by
    have hn : ‖polarPt r θ‖ = r := norm_polarPt hr.1.le θ
    have hp : polarPt r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := rfl
    rw [diskEigenfunRaw_apply, diskEigenfunRaw_apply, hn, hp, angHarmonic_polar,
      angHarmonic_polar, map_mul, map_mul, map_pow, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.exp_conj, Complex.real_smul]
    have hconj : starRingEnd ℂ (Complex.I * (l₁ : ℂ) * (θ : ℂ)) =
        -Complex.I * (l₁ : ℂ) * (θ : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hexp_mul : Complex.exp (-Complex.I * (l₁ : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (l₂ : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((l₂ - l₁ : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_r : Real.exp (-B * r ^ 2 / 4) * Real.exp (-B * r ^ 2 / 4) =
        Real.exp (-B * r ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrexp : ((Real.exp (-B * r ^ 2 / 4) : ℝ) : ℂ) *
        ((Real.exp (-B * r ^ 2 / 4) : ℝ) : ℂ) = ((Real.exp (-B * r ^ 2 / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hexp_r]
    rw [hconj]
    change (r : ℂ) * ((r : ℂ) ^ l₁.natAbs * Complex.exp (-Complex.I * (l₁ : ℂ) * θ) *
        ((Real.exp (-B * r ^ 2 / 4) * Real.kummerM a₁ b₁ (B * r ^ 2 / 2) : ℝ) : ℂ) *
        ((r : ℂ) ^ l₂.natAbs * Complex.exp (Complex.I * (l₂ : ℂ) * θ) *
        ((Real.exp (-B * r ^ 2 / 4) * Real.kummerM a₂ b₂ (B * r ^ 2 / 2) : ℝ) : ℂ))) =
      rad r * Complex.exp (Complex.I * ((l₂ - l₁ : ℤ) : ℂ) * θ)
    dsimp [rad]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    calc (r : ℂ) * ((r : ℂ) ^ l₁.natAbs * Complex.exp (-Complex.I * (l₁ : ℂ) * θ) *
          (↑(Real.exp (-B * r ^ 2 / 4)) * ↑(Real.kummerM a₁ b₁ (B * r ^ 2 / 2))) *
          ((r : ℂ) ^ l₂.natAbs * Complex.exp (Complex.I * (l₂ : ℂ) * θ) *
            (↑(Real.exp (-B * r ^ 2 / 4)) * ↑(Real.kummerM a₂ b₂ (B * r ^ 2 / 2)))))
        = (r : ℂ) * (r : ℂ) ^ l₁.natAbs * (r : ℂ) ^ l₂.natAbs *
            (↑(Real.exp (-B * r ^ 2 / 4)) * ↑(Real.exp (-B * r ^ 2 / 4))) *
            ↑(Real.kummerM a₁ b₁ (B * r ^ 2 / 2)) * ↑(Real.kummerM a₂ b₂ (B * r ^ 2 / 2)) *
            (Complex.exp (-Complex.I * (l₁ : ℂ) * θ) *
              Complex.exp (Complex.I * (l₂ : ℂ) * θ)) := by ring
      _ = _ := by rw [hrexp, hexp_mul]
  have hr_eq : ∀ r ∈ Set.Ioo 0 R,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        r • (starRingEnd ℂ (diskEigenfunRaw R B idx₁ (polarPt r θ)) *
          diskEigenfunRaw R B idx₂ (polarPt r θ))) =
        rad r * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          Complex.exp (Complex.I * ((l₂ - l₁ : ℤ) : ℂ) * θ) := fun r hr ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo (hpol_eq r hr), integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hr_eq]
  by_cases hl : l₁ = l₂
  · have hm_ne : m₁ ≠ m₂ := fun hm ↦ hne (Prod.ext (Subtype.ext hm) hl)
    have hb_eq : b₁ = b₂ := by simp [b₁, b₂, hl]
    have hl_sub : l₂ - l₁ = 0 := sub_eq_zero.mpr hl.symm
    have hθ_int : (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        Complex.exp (Complex.I * ((l₂ - l₁ : ℤ) : ℂ) * θ)) = ((2 * Real.pi : ℝ) : ℂ) := by
      simp_rw [hl_sub, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, setIntegral_const,
        Measure.real_def, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi),
        Complex.real_smul, mul_one]
    simp_rw [hθ_int]
    have hb_pos : 0 < b₁ := by positivity
    have hZ_pos : 0 < Z := by positivity
    have hkm_zero : ∫ t in (0 : ℝ)..Z,
        t ^ (b₁ - 1) * Real.exp (-t) * Real.kummerM a₁ b₁ t * Real.kummerM a₂ b₁ t = 0 := by
      have hgr := Real.kummerM_green_identity a₁ a₂ hb_pos hZ_pos
      have hm1 : Real.kummerM a₁ b₁ Z = 0 := Real.kummerM_kummerParamRoot idx₁.1.2 hb_pos hZ_pos
      have hm2 : Real.kummerM a₂ b₁ Z = 0 := by
        rw [hb_eq]; exact Real.kummerM_kummerParamRoot idx₂.1.2 (hb_eq ▸ hb_pos) hZ_pos
      rw [hm1, hm2, mul_zero, zero_mul, sub_zero, mul_zero] at hgr
      have ha_ne : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
        dsimp [a₁, a₂] at heq
        rw [← hb_eq] at heq
        rcases lt_or_gt_of_ne hm_ne with hlt | hlt
        · exact (Real.kummerParamRoot_strictAnti_index idx₁.1.2 hlt hb_pos hZ_pos).ne' heq
        · exact (Real.kummerParamRoot_strictAnti_index idx₂.1.2 hlt hb_pos hZ_pos).ne heq
      exact (mul_eq_zero.mp hgr.symm).resolve_left ha_ne
    let K : ℝ := (2 * Real.pi) / (B * (B / 2) ^ l₁.natAbs)
    have hr_real : ∫ r in Set.Ioo 0 R, rad r * ((2 * Real.pi : ℝ) : ℂ) =
        ((K * ∫ t in (0 : ℝ)..Z,
          t ^ (b₁ - 1) * Real.exp (-t) * Real.kummerM a₁ b₁ t * Real.kummerM a₂ b₁ t : ℝ) : ℂ) := by
      have hrew : (fun r : ℝ ↦ rad r * ((2 * Real.pi : ℝ) : ℂ)) = fun r ↦
          (((2 * Real.pi) * (r * r ^ l₁.natAbs * r ^ l₂.natAbs * Real.exp (-B * r ^ 2 / 2) *
            Real.kummerM a₁ b₁ (B * r ^ 2 / 2) * Real.kummerM a₂ b₂ (B * r ^ 2 / 2)) : ℝ) : ℂ) := by
        ext r; dsimp [rad]; push_cast; ring
      rw [hrew, integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hR.le]
      congr 1
      let g : ℝ → ℝ := fun t ↦ t ^ l₁.natAbs * Real.exp (-t) *
        Real.kummerM a₁ b₁ t * Real.kummerM a₂ b₁ t
      have hg_cont : Continuous g := by
        have hne : ∀ n : ℕ, b₁ + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact (((continuous_pow l₁.natAbs).mul (Real.continuous_exp.comp continuous_neg)).mul
          (Real.continuous_kummerM a₁ hne)).mul (Real.continuous_kummerM a₂ hne)
      have hderiv : ∀ r ∈ Set.uIcc 0 R, HasDerivAt (fun s : ℝ ↦ B * s ^ 2 / 2) (B * r) r :=
        fun r _ ↦ by
          simpa [mul_div_assoc] using (((hasDerivAt_pow 2 r).const_mul B).div_const 2).congr_deriv
            (by ring)
      have hsub := intervalIntegral.integral_comp_mul_deriv hderiv
        (Continuous.continuousOn (by fun_prop)) hg_cont
      have h0 : B * (0 : ℝ) ^ 2 / 2 = 0 := by ring
      have hZ' : B * R ^ 2 / 2 = Z := rfl
      rw [h0, hZ'] at hsub
      have hb_pow : ∀ t : ℝ, t ^ (b₁ - 1) = t ^ l₁.natAbs := fun t ↦ by
        rw [show b₁ - 1 = (l₁.natAbs : ℝ) by dsimp [b₁]; ring, Real.rpow_natCast]
      have hcomp_eq : (fun r : ℝ ↦ (2 * Real.pi) * (r * r ^ l₁.natAbs * r ^ l₂.natAbs *
          Real.exp (-B * r ^ 2 / 2) * Real.kummerM a₁ b₁ (B * r ^ 2 / 2) *
          Real.kummerM a₂ b₂ (B * r ^ 2 / 2))) =
          fun r : ℝ ↦ K * ((g ∘ fun s ↦ B * s ^ 2 / 2) r * (B * r)) := by
        ext r
        have hl_abs : l₂.natAbs = l₁.natAbs := by rw [hl]
        have hpow_fac : (B * r ^ 2 / 2) ^ l₁.natAbs =
            (B / 2) ^ l₁.natAbs * r ^ (2 * l₁.natAbs) := by
          rw [show B * r ^ 2 / 2 = (B / 2) * r ^ 2 by ring, mul_pow, ← pow_mul, mul_comm]
        have hpow2 : r ^ (2 * l₁.natAbs) = r ^ l₁.natAbs * r ^ l₁.natAbs := by
          rw [← pow_add, two_mul]
        have hBne : B ≠ 0 := hB.ne'
        have hB2ne : (B / 2) ^ l₁.natAbs ≠ 0 := pow_ne_zero _ (by positivity)
        dsimp [K, g]
        rw [hl_abs, ← hb_eq, hpow_fac, hpow2, show -(B * r ^ 2 / 2) = -B * r ^ 2 / 2 by ring]
        field_simp [hBne, hB2ne]
      rw [hcomp_eq, intervalIntegral.integral_const_mul, hsub]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [g]; rw [hb_pow]
    rw [hr_real, hkm_zero, mul_zero, Complex.ofReal_zero]
  · have hk : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
    simp_rw [integral_exp_int_mul_I_eq_zero hk, mul_zero, integral_zero]

/-- Orthonormality in `L²(diskDomain R; ℂ)` of the normalized magnetic disk eigenmodes
`valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx)`. -/
theorem orthonormal_valueCLM_diskEigenvecForm (R B : ℝ) (hR : 0 < R) (hB : 0 < B) :
    Orthonormal ℂ fun idx : DiskMode ↦
      MagneticDirichlet.valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx) := by
  rw [orthonormal_iff_ite]
  intro idx₁ idx₂
  split_ifs with h
  · subst h
    rw [inner_self_eq_norm_sq_to_K, norm_valueCLM_diskEigenvecForm]
    norm_num
  · rw [diskEigenvecForm, diskEigenvecForm, map_smul, map_smul, inner_smul_left, inner_smul_right,
      inner_valueCLM_cast_self_eq_setIntegral hR hB idx₁ idx₂ (diskDomain_def R).symm,
      integral_ball_conj_diskEigenfunRaw_mul_eq_zero hR hB h]
    simp

/-! ### Section 4: Fourier + Kummer Sturm–Liouville Completeness and `HilbertBasis` -/

private lemma kummerChange_bijOn {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    Set.BijOn (fun r : ℝ ↦ B * r ^ 2 / 2) (Set.Ioo 0 R) (Set.Ioo 0 (B * R ^ 2 / 2)) := by
  refine ⟨fun r hr ↦ ⟨?_, ?_⟩, fun r₁ hr₁ r₂ hr₂ heq ↦ ?_, fun t ht ↦ ?_⟩
  · have hr0 : 0 < r := hr.1; positivity
  · have hlt : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero
    linarith [mul_lt_mul_of_pos_left hlt hB]
  · have heq' : B * r₁ ^ 2 / 2 = B * r₂ ^ 2 / 2 := heq
    have hsq : r₁ ^ 2 = r₂ ^ 2 := mul_left_cancel₀ hB.ne' (by linarith)
    exact (sq_eq_sq₀ hr₁.1.le hr₂.1.le).mp hsq
  · have ht0 : 0 < t := ht.1
    refine ⟨Real.sqrt (2 * t / B), ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩, ?_⟩
    · rw [Real.sqrt_lt' hR]
      have h2t : 2 * t < R ^ 2 * B := by linarith [ht.2]
      exact (div_lt_iff₀ hB).mpr h2t
    · dsimp only; rw [Real.sq_sqrt (by positivity)]; field_simp [hB.ne']

private lemma kummerChange_hasDerivWithinAt (R B : ℝ) :
    ∀ r ∈ Set.Ioo 0 R,
      HasDerivWithinAt (fun s : ℝ ↦ B * s ^ 2 / 2) (B * r) (Set.Ioo 0 R) r := fun r _ ↦ by
  simpa [mul_div_assoc] using (((hasDerivAt_pow 2 r).const_mul B).div_const 2).congr_deriv
    (by ring) |>.hasDerivWithinAt

private lemma setIntegral_Ioo_pi_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, h θ = ∫ θ in (-Real.pi)..Real.pi, h θ := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private lemma orthogonal_fourier_slice_ae_zero {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (f : Lp ℂ 2 (volume.restrict (diskDomain R : Set (EuclideanSpace ℝ (Fin 2)))))
    (hf_orth : ∀ idx : DiskMode,
      ⟪MagneticDirichlet.valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx), f⟫_ℂ = 0)
    (l : ℤ) :
    (fun r : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (l : ℂ) * θ) * f (polarPt r θ)) =ᵐ[
        volume.restrict (Set.Ioo 0 R)] 0 := by
  have hf_mem_ball : MemLp (f : EuclideanSpace ℝ (Fin 2) → ℂ) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) := by
    rw [← coe_diskDomain R]; exact Lp.memLp f
  have hf_sm : StronglyMeasurable (f : EuclideanSpace ℝ (Fin 2) → ℂ) := Lp.stronglyMeasurable f
  let g : ℝ → ℂ := fun r ↦
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (l : ℂ) * θ) * f (polarPt r θ)
  have hg_sm : StronglyMeasurable g := by
    have hF_sm : StronglyMeasurable (Function.uncurry fun r θ : ℝ ↦
        Complex.exp (-Complex.I * (l : ℂ) * θ) * f (polarPt r θ)) :=
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).stronglyMeasurable).mul
        (hf_sm.comp_measurable continuous_polarPt.measurable)
    have hg_eq : g = fun r ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (-Complex.I * (l : ℂ) * θ) * f (polarPt r θ) := funext fun r ↦ by
      dsimp [g]; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rw [hg_eq]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
    exact hF_sm.integral_prod_right
  set Z : ℝ := B * R ^ 2 / 2
  have hZ : 0 < Z := by positivity
  set b : ℝ := (l.natAbs : ℝ) + 1
  have hb : 1 ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) l.natAbs]
  let u : ℝ → ℂ := fun t ↦
    ((t ^ (-((l.natAbs : ℝ) / 2)) * Real.exp (t / 2) : ℝ) : ℂ) * g (Real.sqrt (2 * t / B))
  have hu_sm : StronglyMeasurable u :=
    (Complex.continuous_ofReal.measurable.comp ((measurable_id.pow_const _).mul
      (Real.measurable_exp.comp (measurable_id.div_const 2)))).stronglyMeasurable.mul
      (hg_sm.comp_measurable (by fun_prop))
  have hnorm_sq_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * ‖f (polarPt p.1 p.2)‖ ^ 2)
      (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hsq := (memLp_two_iff_integrable_sq_norm hf_sm.aestronglyMeasurable).mp hf_mem_ball
    simpa [smul_eq_mul] using polar_integrableOn_of_ball hR (hf_sm.norm.pow 2) hsq
  have hnorm_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 * ‖f (polarPt p.1 p.2)‖ ^ 2)
      ((volume.restrict (Set.Ioo 0 R)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hnorm_sq_int
    exact hnorm_sq_int
  let H : ℝ → ℝ := fun r ↦ ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (polarPt r θ)‖ ^ 2
  have hrH_int : IntegrableOn (fun r : ℝ ↦ r * H r) (Set.Ioo 0 R) volume := by
    have hp := hnorm_prod.integral_prod_left
    refine hp.congr (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp [H]; rw [integral_const_mul]
  have hae_slice : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 R)),
      IntegrableOn (fun θ ↦ ‖f (polarPt r θ)‖ ^ 2) (Set.Ioo (-Real.pi) Real.pi) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnorm_prod.prod_right_ae] with r hr hri
    have h1 : Integrable (fun θ ↦ r⁻¹ * (r * ‖f (polarPt r θ)‖ ^ 2))
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := hri.const_mul r⁻¹
    exact h1.congr (Filter.Eventually.of_forall fun θ ↦ by field_simp [hr.1.ne'])
  have hrg_int : IntegrableOn (fun r : ℝ ↦ r * ‖g r‖ ^ 2) (Set.Ioo 0 R) volume := by
    refine (hrH_int.const_mul (2 * Real.pi)).mono'
      ((continuous_id.stronglyMeasurable.mul (hg_sm.norm.pow 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_slice] with r hr hslice
    have hpol_sm : StronglyMeasurable (fun θ : ℝ ↦ f (polarPt r θ)) :=
      hf_sm.comp_measurable
        (continuous_polarPt.comp (continuous_const.prodMk continuous_id)).measurable
    have hmem_θ : MemLp (fun θ ↦ f (polarPt r θ)) 2
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
      (memLp_two_iff_integrable_sq_norm hpol_sm.aestronglyMeasurable).mpr hslice
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
      isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
    have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := memLp_const 1
    have hcs := abs_real_inner_le_norm (h1_mem.toLp (fun _ ↦ (1 : ℝ)))
      (hmem_θ.norm.toLp (fun θ ↦ ‖f (polarPt r θ)‖))
    have hcs_sq : (∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (polarPt r θ)‖) ^ 2 ≤
        (2 * Real.pi) * H r := by
      have hinner_eq : ⟪h1_mem.toLp (fun _ ↦ (1 : ℝ)),
            hmem_θ.norm.toLp (fun θ ↦ ‖f (polarPt r θ)‖)⟫_ℝ =
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (polarPt r θ)‖ := by
        rw [L2.inner_def]
        refine integral_congr_ae
          ((h1_mem.coeFn_toLp.and hmem_θ.norm.coeFn_toLp).mono fun θ ⟨h1, h2⟩ ↦ ?_)
        dsimp only; rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_one]
      have hn1 : ‖h1_mem.toLp (fun _ ↦ (1 : ℝ))‖ ^ 2 = 2 * Real.pi := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (fun θ ↦ ⟪(h1_mem.toLp (fun _ ↦ (1 : ℝ))) θ,
              (h1_mem.toLp (fun _ ↦ (1 : ℝ))) θ⟫_ℝ) =ᵐ[
            volume.restrict (Set.Ioo (-Real.pi) Real.pi)] fun _ ↦ (1 : ℝ) :=
          h1_mem.coeFn_toLp.mono fun θ hθ ↦ by dsimp only; rw [hθ]; simp
        rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
          Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
        ring
      have hn2 : ‖hmem_θ.norm.toLp (fun θ ↦ ‖f (polarPt r θ)‖)‖ ^ 2 = H r := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (fun θ ↦ ⟪(hmem_θ.norm.toLp (fun θ ↦ ‖f (polarPt r θ)‖)) θ,
              (hmem_θ.norm.toLp (fun θ ↦ ‖f (polarPt r θ)‖)) θ⟫_ℝ) =ᵐ[
            volume.restrict (Set.Ioo (-Real.pi) Real.pi)] fun θ ↦ ‖f (polarPt r θ)‖ ^ 2 :=
          hmem_θ.norm.coeFn_toLp.mono fun θ hθ ↦ by
            dsimp only; rw [hθ, RCLike.inner_apply, conj_trivial, sq]
        exact integral_congr_ae heq
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow, hn1, hn2, hinner_eq] at hsq
      exact hsq
    have hg_bd : ‖g r‖ ≤ ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (polarPt r θ)‖ := by
      rw [show g r = ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          Complex.exp (-Complex.I * (l : ℂ) * θ) * f (polarPt r θ) from
        (setIntegral_Ioo_pi_eq_interval _).symm]
      refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioo
        fun θ _ ↦ ?_)
      rw [norm_mul, show -Complex.I * (l : ℂ) * (θ : ℂ) =
          ((-((l : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hg_sq : ‖g r‖ ^ 2 ≤ (2 * Real.pi) * H r :=
      (pow_le_pow_left₀ (norm_nonneg _) hg_bd 2).trans hcs_sq
    rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (sq_nonneg _))]
    nlinarith [hr.1]
  have hu_mem : MemLp u 2 (kummerWeightMeasure b Z) := by
    have hint_on : IntegrableOn (fun t ↦ kummerWeight b t * ‖u t‖ ^ 2) (Set.Ioo 0 Z) volume := by
      have hch := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (kummerChange_hasDerivWithinAt R B) (kummerChange_bijOn hR hB).injOn
        (fun t ↦ kummerWeight b t • ‖u t‖ ^ 2)).mpr ?_
      · rw [(kummerChange_bijOn hR hB).image_eq] at hch
        exact hch.congr (Filter.Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
      · refine (hrg_int.const_mul B).congr (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦ ?_)
        set t : ℝ := B * r ^ 2 / 2
        have ht_pos : 0 < t := by have := hr.1; positivity
        have hrt : Real.sqrt (2 * t / B) = r := by
          dsimp [t]; rw [show 2 * (B * r ^ 2 / 2) / B = r ^ 2 by field_simp [hB.ne'],
            Real.sqrt_sq hr.1.le]
        have hpow_comb : t ^ (b - 1) * (t ^ (-((l.natAbs : ℝ) / 2))) ^ 2 = 1 := by
          rw [← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
          simp [b]
        have hexp_comb : Real.exp (-t) * (Real.exp (t / 2)) ^ 2 = 1 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add,
            show -t + ↑(2 : ℕ) * (t / 2) = 0 by push_cast; ring, Real.exp_zero]
        dsimp only
        rw [abs_of_pos (mul_pos hB hr.1), smul_eq_mul, smul_eq_mul, kummerWeight_def]
        dsimp [u]
        rw [hrt, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
        calc B * (r * ‖g r‖ ^ 2)
            = B * (r * ‖g r‖ ^ 2) *
                ((t ^ (b - 1) * (t ^ (-((l.natAbs : ℝ) / 2))) ^ 2) *
                  (Real.exp (-t) * Real.exp (t / 2) ^ 2)) := by rw [hpow_comb, hexp_comb]; ring
          _ = B * r * ((t ^ (b - 1) * Real.exp (-t)) *
                ((t ^ (-((l.natAbs : ℝ) / 2))) ^ 2 * Real.exp (t / 2) ^ 2 * ‖g r‖ ^ 2)) := by
              ring
    have heq : kummerWeightMeasure b Z =
        (volume.restrict (Set.Ioo 0 Z)).withDensity
          (fun t ↦ (Real.toNNReal (kummerWeight b t) : ℝ≥0∞)) := by
      rw [kummerWeightMeasure_def]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hw : 0 ≤ kummerWeight b t := by
        rw [kummerWeight_def]; exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le
      rw [ENNReal.ofReal_eq_coe_nnreal hw, Real.toNNReal_of_nonneg hw]
    have hm_kw : Measurable (kummerWeight b) := by
      rw [show kummerWeight b = fun t ↦ t ^ (b - 1) * Real.exp (-t) from
        funext (kummerWeight_def b)]
      exact (measurable_id.pow_const _).mul (Real.measurable_exp.comp measurable_neg)
    have hm_w : Measurable (fun t : ℝ ↦ Real.toNNReal (kummerWeight b t)) := hm_kw.real_toNNReal
    rw [memLp_two_iff_integrable_sq_norm hu_sm.aestronglyMeasurable, heq,
      integrable_withDensity_iff_integrable_smul hm_w]
    refine hint_on.congr (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
    have hw : 0 ≤ kummerWeight b t := by
      rw [kummerWeight_def]; exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ hw, smul_eq_mul]
  have hu_orth : ∀ m : ℕ, 1 ≤ m →
      ∫ t in Set.Ioo 0 Z,
        (Real.kummerM (Real.kummerParamRoot b m Z) b t * kummerWeight b t : ℂ) * u t = 0 := by
    intro m hm
    let idx : DiskMode := (⟨m, hm⟩, l)
    have h0 := hf_orth idx
    rw [diskEigenvecForm, map_smul, inner_smul_left,
      inner_valueCLM_cast_eq_setIntegral hR hB idx (diskDomain_def R).symm f] at h0
    have hint_ball : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        starRingEnd ℂ (diskEigenfunRaw R B idx x) * f x = 0 := by
      rw [Complex.conj_ofReal] at h0
      exact (mul_eq_zero.mp h0).resolve_left
        (Complex.ofReal_ne_zero.mpr (normFactor_pos hR hB idx).ne')
    have hprod_int : IntegrableOn (fun x ↦ starRingEnd ℂ (diskEigenfunRaw R B idx x) * f x)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume := by
      have hm1 : MemLp (fun x ↦ starRingEnd ℂ (diskEigenfunRaw R B idx x)) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) :=
        Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_diskEigenfunRaw R B idx)
      have hmul := hm1.mul hf_mem_ball (p := 2) (q := 2) (r := 1)
      exact memLp_one_iff_integrable.mp hmul
    have hsm_prod : StronglyMeasurable
        (fun x ↦ starRingEnd ℂ (diskEigenfunRaw R B idx x) * f x) :=
      (Complex.continuous_conj.comp
        (contDiff_diskEigenfunRaw R B idx).continuous).stronglyMeasurable.mul hf_sm
    rw [setIntegral_ball_eq_polar hR hsm_prod hprod_int] at hint_ball
    set a : ℝ := Real.kummerParamRoot b m Z
    have hpolar_fubini : ∫ r in Set.Ioo 0 R,
        ((r * r ^ l.natAbs * Real.exp (-B * r ^ 2 / 4) * Real.kummerM a b (B * r ^ 2 / 2) :
          ℝ) : ℂ) * g r = 0 := by
      refine (setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_).symm.trans hint_ball
      have hcongr : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
          r • (starRingEnd ℂ (diskEigenfunRaw R B idx (polarPt r θ)) * f (polarPt r θ)) =
            ((r * r ^ l.natAbs * Real.exp (-B * r ^ 2 / 4) * Real.kummerM a b (B * r ^ 2 / 2) :
              ℝ) : ℂ) * (Complex.exp (-Complex.I * (l : ℂ) * θ) * f (polarPt r θ)) :=
        fun θ _ ↦ by
          have hn : ‖polarPt r θ‖ = r := norm_polarPt hr.1.le θ
          have hp : polarPt r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := rfl
          rw [diskEigenfunRaw_apply, hn, hp, angHarmonic_polar, map_mul, map_mul,
            map_pow, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj,
            Complex.real_smul]
          have hconj : starRingEnd ℂ (Complex.I * (l : ℂ) * (θ : ℂ)) =
              -Complex.I * (l : ℂ) * (θ : ℂ) := by
            simp [Complex.conj_I, Complex.conj_ofReal]
          rw [hconj]; dsimp [idx, a, b, Z]; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
        setIntegral_Ioo_pi_eq_interval]
    let c₀ : ℝ := B * (B / 2) ^ ((l.natAbs : ℝ) / 2)
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (kummerChange_hasDerivWithinAt R B) (kummerChange_bijOn hR hB).injOn
      (fun t ↦ (Real.kummerM a b t * kummerWeight b t : ℂ) * u t)
    rw [(kummerChange_bijOn hR hB).image_eq] at hch
    rw [hch]
    have hcongr2 : ∀ r ∈ Set.Ioo 0 R,
        |B * r| • ((Real.kummerM a b (B * r ^ 2 / 2) * kummerWeight b (B * r ^ 2 / 2) : ℂ) *
          u (B * r ^ 2 / 2)) =
          (c₀ : ℂ) * (((r * r ^ l.natAbs * Real.exp (-B * r ^ 2 / 4) *
            Real.kummerM a b (B * r ^ 2 / 2) : ℝ) : ℂ) * g r) := fun r hr ↦ by
      set t : ℝ := B * r ^ 2 / 2
      have ht_pos : 0 < t := by have := hr.1; positivity
      have hrt : Real.sqrt (2 * t / B) = r := by
        dsimp [t]; rw [show 2 * (B * r ^ 2 / 2) / B = r ^ 2 by field_simp [hB.ne'],
          Real.sqrt_sq hr.1.le]
      have hpow_t : t ^ (b - 1) * t ^ (-((l.natAbs : ℝ) / 2)) =
          (B / 2) ^ ((l.natAbs : ℝ) / 2) * r ^ l.natAbs := by
        rw [← Real.rpow_add ht_pos, show (b - 1) + -((l.natAbs : ℝ) / 2) = (l.natAbs : ℝ) / 2 by
            dsimp [b]; ring,
          show t = (B / 2) * r ^ 2 by dsimp [t]; ring,
          Real.mul_rpow (by positivity) (sq_nonneg r),
          ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le,
          show (2 : ℕ) * ((l.natAbs : ℝ) / 2) = (l.natAbs : ℝ) by ring, Real.rpow_natCast]
      have hexp_t : Real.exp (-t) * Real.exp (t / 2) = Real.exp (-B * r ^ 2 / 4) := by
        rw [← Real.exp_add]; congr 1; dsimp [t]; ring
      rw [abs_of_pos (mul_pos hB hr.1), Complex.real_smul, kummerWeight_def]
      dsimp [u]; rw [hrt]
      have hid : ((B * r : ℝ) : ℂ) *
          ((Real.kummerM a b t * (t ^ (b - 1) * Real.exp (-t)) : ℝ) : ℂ) *
          ((t ^ (-((l.natAbs : ℝ) / 2)) * Real.exp (t / 2) : ℝ) : ℂ) =
          (c₀ : ℂ) * ((r * r ^ l.natAbs * Real.exp (-B * r ^ 2 / 4) *
            Real.kummerM a b t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        calc (B * r) * (Real.kummerM a b t * (t ^ (b - 1) * Real.exp (-t))) *
              (t ^ (-((l.natAbs : ℝ) / 2)) * Real.exp (t / 2))
            = B * r * Real.kummerM a b t * (t ^ (b - 1) * t ^ (-((l.natAbs : ℝ) / 2))) *
                (Real.exp (-t) * Real.exp (t / 2)) := by ring
          _ = _ := by rw [hpow_t, hexp_t]; dsimp [c₀]; ring
      push_cast at hid ⊢
      linear_combination g r * hid
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr2, integral_const_mul, hpolar_fubini,
      mul_zero]
  have hu_zero := eq_zero_ae_of_forall_setIntegral_kummerM_mul_eq_zero hb hZ hu_mem hu_orth
  have hlint : ∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal (B * r) * ‖g r‖ₑ = 0 := by
    have hch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (kummerChange_hasDerivWithinAt R B) (kummerChange_bijOn hR hB).injOn
      (fun t ↦ ‖g (Real.sqrt (2 * t / B))‖ₑ)
    rw [(kummerChange_bijOn hR hB).image_eq] at hch
    have h0_t : ∫⁻ t in Set.Ioo 0 Z, ‖g (Real.sqrt (2 * t / B))‖ₑ = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_zero] with t ht hut
      have hfac_ne : ((t ^ (-((l.natAbs : ℝ) / 2)) * Real.exp (t / 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.rpow_pos_of_pos ht.1 _).ne'
          (Real.exp_pos _).ne')
      have hg0 : g (Real.sqrt (2 * t / B)) = 0 := (mul_eq_zero.mp hut).resolve_left hfac_ne
      simp [hg0]
    rw [h0_t] at hch
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_).trans hch.symm
    rw [abs_of_pos (mul_pos hB hr.1),
      show 2 * (B * r ^ 2 / 2) / B = r ^ 2 by field_simp [hB.ne'], Real.sqrt_sq hr.1.le]
  have hae0 := (lintegral_eq_zero_iff' (AEMeasurable.mul (by fun_prop)
    hg_sm.eNorm.aemeasurable)).mp hlint
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae0] with r hr h0
  simp only [Pi.mul_apply, Pi.zero_apply] at h0
  rcases mul_eq_zero.mp h0 with hBr | hgr
  · exact absurd hBr (ENNReal.ofReal_pos.mpr (mul_pos hB hr.1)).ne'
  · exact eNorm_eq_zero.mp hgr

/-- Completeness of `{valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx)}` in
`L²(diskDomain R; ℂ)`. -/
theorem orthogonal_span_diskEigenvecForm_eq_bot (R B : ℝ) (hR : 0 < R) (hB : 0 < B) :
    (Submodule.span ℂ (Set.range fun idx : DiskMode ↦
      MagneticDirichlet.valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hf_orth : ∀ idx : DiskMode,
      ⟪MagneticDirichlet.valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx), f⟫_ℂ = 0 :=
    fun idx ↦ hf _ (Submodule.subset_span ⟨idx, rfl⟩)
  have hf_mem_ball : MemLp (f : EuclideanSpace ℝ (Fin 2) → ℂ) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) := by
    rw [← coe_diskDomain R]; exact Lp.memLp f
  have hf_sm : StronglyMeasurable (f : EuclideanSpace ℝ (Fin 2) → ℂ) := Lp.stronglyMeasurable f
  have hnorm_sq_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * ‖f (polarPt p.1 p.2)‖ ^ 2)
      (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hsq := (memLp_two_iff_integrable_sq_norm hf_sm.aestronglyMeasurable).mp hf_mem_ball
    simpa [smul_eq_mul] using polar_integrableOn_of_ball hR (hf_sm.norm.pow 2) hsq
  have hnorm_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 * ‖f (polarPt p.1 p.2)‖ ^ 2)
      ((volume.restrict (Set.Ioo 0 R)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hnorm_sq_int
    exact hnorm_sq_int
  have hae_slice : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 R)),
      IntegrableOn (fun θ ↦ ‖f (polarPt r θ)‖ ^ 2) (Set.Ioo (-Real.pi) Real.pi) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnorm_prod.prod_right_ae] with r hr hri
    exact (hri.const_mul r⁻¹).congr (Filter.Eventually.of_forall fun θ ↦ by field_simp [hr.1.ne'])
  have hae_all : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 R)),
      ∀ l : ℤ, ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (l : ℂ) * θ) * f (polarPt r θ) = 0 :=
    ae_all_iff.mpr fun l ↦ orthogonal_fourier_slice_ae_zero hR hB f hf_orth l
  have hslice_zero : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 R)),
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * ‖f (polarPt r θ)‖ ^ 2 = 0 := by
    filter_upwards [hae_slice, hae_all] with r hr_int hr_four
    have hpol_sm : StronglyMeasurable (fun θ : ℝ ↦ f (polarPt r θ)) :=
      hf_sm.comp_measurable
        (continuous_polarPt.comp (continuous_const.prodMk continuous_id)).measurable
    have hIoc_mem : MemLp (fun θ ↦ f (polarPt r θ)) 2
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
      rw [memLp_two_iff_integrable_sq_norm hpol_sm.aestronglyMeasurable,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hr_int
    have hcoeff_zero : ∀ l : ℤ, fourierCoeffOn (by linarith [Real.pi_pos] : -Real.pi < Real.pi)
        (fun θ ↦ f (polarPt r θ)) l = 0 := fun l ↦ by
      rw [fourierCoeffOn_eq_integral]
      have heq : ∫ θ in (-Real.pi)..Real.pi,
          fourier (-l) (θ : AddCircle (Real.pi - -Real.pi)) • f (polarPt r θ) = 0 := by
        convert hr_four l using 1
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [smul_eq_mul, fourier_coe_apply]
        congr 1; congr 1
        have h2pi : (Real.pi - -Real.pi : ℂ) = 2 * Real.pi := by ring
        rw [Complex.ofReal_sub, Complex.ofReal_neg, h2pi]
        field_simp [Real.pi_pos.ne']
        push_cast; ring
      rw [heq, smul_zero]
    have htsum := tsum_sq_fourierCoeffOn (by linarith [Real.pi_pos] : -Real.pi < Real.pi) hIoc_mem
    simp only [hcoeff_zero, norm_zero, zero_pow two_ne_zero, tsum_zero, smul_eq_mul] at htsum
    have hinv_ne : (Real.pi - -Real.pi)⁻¹ ≠ 0 := by
      have : (0 : ℝ) < Real.pi - -Real.pi := by linarith [Real.pi_pos]
      exact inv_ne_zero this.ne'
    have hint_zero : ∫ θ in (-Real.pi)..Real.pi, ‖f (polarPt r θ)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp htsum.symm).resolve_left hinv_ne
    rw [integral_const_mul, setIntegral_Ioo_pi_eq_interval, hint_zero, mul_zero]
  have hnorm_zero : ‖f‖ ^ 2 = 0 := by
    have h := congrArg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := f))
    rw [RCLike.re_ofReal_pow, L2.inner_def] at h
    have hsq_dom : ‖f‖ ^ 2 =
        ∫ x in (diskDomain R : Set (EuclideanSpace ℝ (Fin 2))), ‖f x‖ ^ 2 := by
      rw [← h, ← integral_re (L2.integrable_inner f f)]
      refine setIntegral_congr_fun (diskDomain R).isOpen.measurableSet fun x _ ↦ ?_
      change RCLike.re ⟪f x, f x⟫_ℂ = ‖f x‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]
    have hsq_ball : ‖f‖ ^ 2 = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ‖f x‖ ^ 2 :=
      hsq_dom.trans (congrArg (fun m ↦ ∫ x, ‖f x‖ ^ 2 ∂m)
        (congrArg volume.restrict (coe_diskDomain R)))
    have hsm_sq : StronglyMeasurable (fun x ↦ ‖f x‖ ^ 2) :=
      (continuous_pow 2).comp_stronglyMeasurable hf_sm.norm
    rw [hsq_ball, setIntegral_ball_eq_polar hR hsm_sq
      ((memLp_two_iff_integrable_sq_norm hf_sm.aestronglyMeasurable).mp hf_mem_ball)]
    simp_rw [smul_eq_mul]
    exact integral_eq_zero_of_ae hslice_zero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)

/-- Complete `L²(diskDomain R; ℂ)` orthonormal `HilbertBasis` formed by the normalized magnetic
Dirichlet disk eigenfunctions `valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx)`. -/
def diskHilbertBasis (R B : ℝ) (hR : 0 < R) (hB : 0 < B) :
    HilbertBasis DiskMode ℂ
      (Lp ℂ 2 (volume.restrict (diskDomain R : Set (EuclideanSpace ℝ (Fin 2))))) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_valueCLM_diskEigenvecForm R B hR hB)
    (orthogonal_span_diskEigenvecForm_eq_bot R B hR hB)

/-- Evaluation of `diskHilbertBasis R B hR hB` at `idx : DiskMode`. -/
@[simp, grind =]
theorem diskHilbertBasis_apply (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) :
    diskHilbertBasis R B hR hB idx =
      MagneticDirichlet.valueCLM (diskDomain R) B (diskEigenvecForm R B hR hB idx) :=
  HilbertBasis.coe_mkOfOrthogonalEqBot
    (orthonormal_valueCLM_diskEigenvecForm R B hR hB)
    (orthogonal_span_diskEigenvecForm_eq_bot R B hR hB) ▸ rfl

end Papers.arxiv_2402_01474
