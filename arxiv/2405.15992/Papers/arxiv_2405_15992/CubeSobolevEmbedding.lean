module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2405_15992.CubePartition
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
public import TauCeti.Analysis.Sobolev.W1p.Convex
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Cube Sobolev Continuous Representatives and Point Evaluation (`arXiv:2405.15992v1`)

This module supplies the canonical cube function-space embeddings and continuous-representative
theory on $[0, 1]^d$ used in Section 2.2.1 (`thm:sampling_width`, `thm:continous_width`,
Remarks 2.3–2.4) of `arXiv:2405.15992v1`:

* Density of $(0, 1)^d$ in $[0, 1]^d$ (`closure_unitOpenCube_eq_unitCube`) and uniqueness of
  continuous functions agreeing Lebesgue-almost everywhere on $(0, 1)^d$
  (`eq_of_ae_eq_unitOpenCube`).
* Canonical continuous-to-$L^p((0,1)^d)$ embedding `contCubeToLp` via clamping to $[0, 1]^d$.
* Existence and uniqueness of a continuous representative on $[0, 1]^d$ for every
  $u \in W^{k,q}((0, 1)^d)$ in the Sobolev embedding regime (`wkp_unitOpenCube_continuous_rep`:
  $1 < q < \infty$ with $d < k q$; $q = \infty$ with $1 \le k$; $q = 1$ with $d \le k$), using
  Morrey embedding, convex $W^{1,\infty}$ Lipschitz regularity, and an inductive mixed-derivative
  fundamental-theorem-of-calculus estimate for $q = 1$, $k \ge d$.
* Canonical point evaluation `pointEvalWkp` on `Lp ℝ p (volume.restrict (unitOpenCube d))`,
  canonical inclusion `wkpToLp` from `TauCeti.Wkp volume (unitOpenCube d) q k`, and unit-ball
  membership definition `wkpUnitBallLp`.

## Main declarations

* `Papers.«arxiv-2405.15992».closure_unitOpenCube_eq_unitCube`,
  `Papers.«arxiv-2405.15992».eq_of_ae_eq_unitOpenCube`
* `Papers.«arxiv-2405.15992».contCubeToLp`, `Papers.«arxiv-2405.15992».contCubeToLp_injective`
* `Papers.«arxiv-2405.15992».wkp_unitOpenCube_continuous_rep`,
  `Papers.«arxiv-2405.15992».pointEvalWkp`, `Papers.«arxiv-2405.15992».wkpToLp`,
  `Papers.«arxiv-2405.15992».wkpUnitBallLp`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`), Section 2.1 (line 171)
  and Appendix C.1 (lines 1018–1156).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology Distributions InnerProductSpace

/-! ### Cube Density, Uniqueness, and Continuous-to-$L^p$ Embedding -/

theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  have heq : unitCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    rw [unitCube_def]
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

theorem closure_unitOpenCube_eq_unitCube (d : ℕ) :
    closure (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) = unitCube d := by
  refine Subset.antisymm
    (closure_minimal (unitOpenCube_subset_unitCube d) (isClosed_unitCube d))
    fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let δ : ℝ := min (1 / 2) (ε / (2 * (d + 1 : ℝ)))
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  let y : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ (1 - δ) * x i + δ * (1 / 2 : ℝ)
  refine ⟨y, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_unitOpenCube]
    intro i
    have hxi := mem_unitCube.mp hx i
    change 0 < (1 - δ) * x i + δ * (1 / 2 : ℝ) ∧ (1 - δ) * x i + δ * (1 / 2 : ℝ) < 1
    constructor <;> nlinarith [hxi.1, hxi.2]
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin d, ‖x i - y i‖ ≤ δ := fun i ↦ by
      have hxi := mem_unitCube.mp hx i
      have hdiff : x i - y i = δ * (x i - 1 / 2) := by
        change x i - ((1 - δ) * x i + δ * (1 / 2 : ℝ)) = δ * (x i - 1 / 2)
        ring
      rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hδpos]
      have habs : |x i - 1 / 2| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hxi.1, hxi.2]
      exact mul_le_of_le_one_right hδpos.le habs
    have hsum : ∑ i : Fin d, ‖x i - y i‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
      calc ∑ i : Fin d, ‖x i - y i‖ ^ 2
          ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            gcongr
            exact hcoord i
        _ = (d : ℝ) * δ ^ 2 := by simp
    have hsq : Real.sqrt (∑ i : Fin d, ‖x i - y i‖ ^ 2) ≤ (d + 1 : ℝ) * δ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc ∑ i : Fin d, ‖x i - y i‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := hsum
        _ ≤ (d + 1 : ℝ) ^ 2 * δ ^ 2 := by
            gcongr
            nlinarith [Nat.cast_nonneg (α := ℝ) d]
        _ = ((d + 1 : ℝ) * δ) ^ 2 := by ring
    have hδle : δ ≤ ε / (2 * (d + 1 : ℝ)) := min_le_right _ _
    have hprod : (d + 1 : ℝ) * δ ≤ ε / 2 := by
      calc (d + 1 : ℝ) * δ ≤ (d + 1 : ℝ) * (ε / (2 * (d + 1 : ℝ))) := by gcongr
        _ = ε / 2 := by field_simp
    have hnorm : √(∑ i : Fin d, ‖(x - y) i‖ ^ 2) = √(∑ i : Fin d, ‖x i - y i‖ ^ 2) := rfl
    rw [hnorm]
    linarith

instance instIsProbabilityMeasureUnitOpenCube (d : ℕ) :
    IsProbabilityMeasure (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, volume_unitOpenCube]

/-- Continuous projection from $\mathbb{R}^d$ onto the closed unit cube $[0, 1]^d$ by
coordinatewise clamping to $[0, 1]$. -/
def clampUnitCube (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : unitCube d :=
  ⟨WithLp.toLp 2 fun i : Fin d ↦ max 0 (min 1 (x i)), by
    rw [mem_unitCube]
    intro i
    change 0 ≤ max 0 (min 1 (x i)) ∧ max 0 (min 1 (x i)) ≤ 1
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

theorem continuous_clampUnitCube (d : ℕ) : Continuous (clampUnitCube d) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  exact continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 _ i))

theorem clampUnitCube_eq_self {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    clampUnitCube d x = ⟨x, hx⟩ := by
  ext i
  have hxi := mem_unitCube.mp hx i
  change max 0 (min 1 (x i)) = x i
  rw [min_eq_right hxi.2, max_eq_right hxi.1]

theorem eq_of_ae_eq_unitOpenCube {d : ℕ} {g₁ g₂ : C(unitCube d, ℝ)}
    (h : (fun x : EuclideanSpace ℝ (Fin d) ↦ g₁ (clampUnitCube d x))
        =ᵐ[volume.restrict (unitOpenCube d)]
      (fun x : EuclideanSpace ℝ (Fin d) ↦ g₂ (clampUnitCube d x))) :
    g₁ = g₂ := by
  have hcl := closure_unitOpenCube_eq_unitCube d
  let e : closure (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) ≃ₜ unitCube d :=
    Homeomorph.setCongr hcl
  let f₁ : closure (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) → ℝ := fun x ↦ g₁ (e x)
  let f₂ : closure (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) → ℝ := fun x ↦ g₂ (e x)
  have hf₁ : Continuous f₁ := g₁.continuous.comp e.continuous
  have hf₂ : Continuous f₂ := g₂.continuous.comp e.continuous
  have hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))),
      f₁ ⟨x, subset_closure hx⟩ = f₂ ⟨x, subset_closure hx⟩ := by
    have h1 := (ae_restrict_iff' (unitOpenCube d).isOpen.measurableSet).mp h
    filter_upwards [h1] with x hx hxU
    have hxC : x ∈ unitCube d := unitOpenCube_subset_unitCube d hxU
    have hval := hx hxU
    rw [clampUnitCube_eq_self hxC] at hval
    exact hval
  have heq : f₁ = f₂ :=
    (unitOpenCube d).isOpen.ext_closure_of_ae_eq hf₁ hf₂ hae
  ext x
  have hxcl : x.1 ∈ closure (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hcl]
    exact x.2
  have hpt := congrFun heq ⟨x.1, hxcl⟩
  have hex : e ⟨x.1, hxcl⟩ = x := by
    ext i
    rfl
  simpa only [f₁, f₂, hex] using hpt

private lemma continuous_clamp_apply {d : ℕ} (g : C(unitCube d, ℝ)) :
    Continuous (fun x ↦ g (clampUnitCube d x)) :=
  g.continuous.comp (continuous_clampUnitCube d)

theorem memLp_clamp {d : ℕ} (p : ℝ≥0∞) (g : C(unitCube d, ℝ)) :
    MemLp (fun x ↦ g (clampUnitCube d x)) p (volume.restrict (unitOpenCube d : Set _)) := by
  have htop : MemLp (fun x ↦ g (clampUnitCube d x)) ⊤
      (volume.restrict (unitOpenCube d : Set _)) :=
    memLp_top_of_bound (continuous_clamp_apply g).aestronglyMeasurable ‖g‖
      (.of_forall fun x ↦ (Real.norm_eq_abs _).symm ▸
        (Real.norm_eq_abs _ ▸ g.norm_coe_le_norm (clampUnitCube d x)))
  exact htop.mono_exponent le_top

/-- Canonical bounded linear embedding
`C(unitCube d, ℝ) →L[ℝ] Lp ℝ p (volume.restrict (unitOpenCube d))`. -/
def contCubeToLp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(unitCube d, ℝ) →L[ℝ]
      Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_clamp p g).toLp (fun x ↦ g (clampUnitCube d x))
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_clamp p (g₁ + g₂)).coeFn_toLp,
          (memLp_clamp p g₁).coeFn_toLp, (memLp_clamp p g₂).coeFn_toLp,
          Lp.coeFn_add ((memLp_clamp p g₁).toLp _) ((memLp_clamp p g₂).toLp _)]
          with x h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3]
        rfl
      map_smul' := fun c g ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_clamp p (c • g)).coeFn_toLp, (memLp_clamp p g).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_clamp p g).toLp _)] with x h1 h2 h3
        rw [h1, h3, Pi.smul_apply, h2]
        rfl }
    1
    fun g ↦ by
      rw [one_mul]
      change ‖(memLp_clamp p g).toLp (fun x ↦ g (clampUnitCube d x))‖ ≤ ‖g‖
      rw [Lp.norm_toLp (fun x ↦ g (clampUnitCube d x)) (memLp_clamp p g)]
      have he : eLpNorm (fun x ↦ g (clampUnitCube d x)) p
          (volume.restrict (unitOpenCube d : Set _)) ≤ ENNReal.ofReal ‖g‖ := by
        calc eLpNorm (fun x ↦ g (clampUnitCube d x)) p
              (volume.restrict (unitOpenCube d : Set _))
            ≤ eLpNorm (fun x ↦ g (clampUnitCube d x)) ⊤
                (volume.restrict (unitOpenCube d : Set _)) :=
              eLpNorm_le_eLpNorm_of_exponent_le le_top
          _ ≤ ENNReal.ofReal ‖g‖ := by
              have hle := eLpNorm_le_of_ae_bound
                (μ := volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))
                (p := ⊤) (continuous_clamp_apply g).aestronglyMeasurable
                (.of_forall fun x ↦ (Real.norm_eq_abs _).symm ▸
                  (Real.norm_eq_abs _ ▸ g.norm_coe_le_norm (clampUnitCube d x)))
              simpa using hle
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg g))

theorem contCubeToLp_ae_eq {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : C(unitCube d, ℝ)) :
    (contCubeToLp d p g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
      fun x ↦ g (clampUnitCube d x) :=
  (memLp_clamp p g).coeFn_toLp

theorem norm_contCubeToLp_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : C(unitCube d, ℝ)) :
    ‖contCubeToLp d p g‖ ≤ ‖g‖ :=
  ((contCubeToLp d p).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) g).trans_eq (one_mul _)

theorem contCubeToLp_injective (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (contCubeToLp d p) := by
  intro g₁ g₂ h
  refine eq_of_ae_eq_unitOpenCube ?_
  filter_upwards [contCubeToLp_ae_eq p g₁, contCubeToLp_ae_eq p g₂] with x h1 h2
  rw [← h1, ← h2, h]

/-! ### $W^{k,1}((0,1)^d)$ Trace-to-Continuous Bound for $k \ge d$ -/

private lemma integral_fin_succ_prod {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : (Fin (n + 1) → ℝ) → ℝ)
    (hf : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2))
      ((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ))) :
    ∫ x : Fin (n + 1) → ℝ, f x ∂Measure.pi μ =
      ∫ y : Fin n → ℝ, ∫ t : ℝ, f (Fin.cons t y) ∂(μ 0)
        ∂(Measure.pi fun i : Fin n ↦ μ i.succ) := by
  have he : ∀ p : ℝ × (Fin n → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p =
        Fin.cons p.1 p.2 :=
    fun p ↦ MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2
  have hf' : Integrable
      (fun p : ℝ × (Fin n → ℝ) ↦
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p))
      ((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)) := by
    simpa only [he] using hf
  have hsucc : ∫ x : Fin (n + 1) → ℝ, f x ∂Measure.pi μ =
      ∫ p : ℝ × (Fin n → ℝ),
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p)
        ∂((μ 0).prod (Measure.pi fun i : Fin n ↦ μ (Fin.succAbove (0 : Fin (n + 1)) i))) := by
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
  rw [hsucc]
  simpa only [he, Fin.succAbove_zero] using integral_prod_symm _ hf'

private lemma integral_unitOpenCube_eq_pi {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))), f x =
      ∫ y : Fin d → ℝ, f (WithLp.toLp 2 y)
        ∂(Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) =
      (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
  rfl

private lemma abs_eval_le_oneDim_ftc {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |g t| ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |g s| + |deriv g s| := by
  have hg_int : IntegrableOn (fun s ↦ |g s|) (Set.Ioo (0 : ℝ) 1) :=
    ((hg.continuous.abs.continuousOn).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hdg_int : IntegrableOn (fun s ↦ |deriv g s|) (Set.Ioo (0 : ℝ) 1) :=
    ((hg.continuous_deriv le_rfl).abs.continuousOn).integrableOn_compact isCompact_Icc |>.mono_set
      Ioo_subset_Icc_self
  have hpos_int : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, |g s₀| ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |g s| := by
    by_contra! hgt
    have hlt_pt : ∃ c ∈ Set.Icc (0 : ℝ) 1,
        (∫ s in Set.Ioo (0 : ℝ) 1, |g s|) < |g c| :=
      ⟨1 / 2, by norm_num, hgt (1 / 2) (by norm_num)⟩
    have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := (0 : ℝ)) (b := 1) zero_lt_one continuousOn_const
      hg.continuous.abs.continuousOn (fun s hs ↦ (hgt s (Ioc_subset_Icc_self hs)).le) hlt_pt
    have hconst : ∫ _s in (0 : ℝ)..1, (∫ u in Set.Ioo (0 : ℝ) 1, |g u|) =
        ∫ u in Set.Ioo (0 : ℝ) 1, |g u| := by
      simp
    have hioo : ∫ s in (0 : ℝ)..1, |g s| = ∫ s in Set.Ioo (0 : ℝ) 1, |g s| := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    linarith
  obtain ⟨s₀, hs₀, hs₀_le⟩ := hpos_int
  have hdiff : ∀ x ∈ Set.uIcc s₀ t, DifferentiableAt ℝ g x := fun x _ ↦
    hg.differentiable one_ne_zero x
  have hint : IntervalIntegrable (deriv g) volume s₀ t :=
    (hg.continuous_deriv le_rfl).intervalIntegrable s₀ t
  have hftc : g t - g s₀ = ∫ s in s₀..t, deriv g s :=
    (intervalIntegral.integral_deriv_eq_sub hdiff hint).symm
  have hsub_le : |g t - g s₀| ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |deriv g s| := by
    rw [hftc]
    have hnorm : |∫ s in s₀..t, deriv g s| ≤
        ∫ s in Set.Icc (min s₀ t) (max s₀ t), |deriv g s| := by
      calc |∫ s in s₀..t, deriv g s|
          ≤ |∫ s in min s₀ t..max s₀ t, deriv g s| := by
            rcases le_total s₀ t with h | h
            · rw [min_eq_left h, max_eq_right h]
            · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, abs_neg]
        _ ≤ ∫ s in min s₀ t..max s₀ t, |deriv g s| :=
            intervalIntegral.abs_integral_le_integral_abs min_le_max
        _ = ∫ s in Set.Ioc (min s₀ t) (max s₀ t), |deriv g s| :=
            intervalIntegral.integral_of_le min_le_max
        _ ≤ ∫ s in Set.Icc (min s₀ t) (max s₀ t), |deriv g s| := by
            refine setIntegral_mono_set ?_ (.of_forall fun _ ↦ abs_nonneg _)
              (.of_forall fun _ hx ↦ Ioc_subset_Icc_self hx)
            exact ((hg.continuous_deriv le_rfl).abs.continuousOn).integrableOn_compact
              isCompact_Icc
    refine hnorm.trans ?_
    have hsub : Set.Icc (min s₀ t) (max s₀ t) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨le_trans (le_min hs₀.1 ht.1) hx.1, le_trans hx.2 (max_le hs₀.2 ht.2)⟩
    have hle_icc : ∫ s in Set.Icc (min s₀ t) (max s₀ t), |deriv g s| ≤
        ∫ s in Set.Icc (0 : ℝ) 1, |deriv g s| :=
      setIntegral_mono_set
        (((hg.continuous_deriv le_rfl).abs.continuousOn).integrableOn_compact isCompact_Icc)
        (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ hx ↦ hsub hx)
    have h_eq : ∫ s in Set.Icc (0 : ℝ) 1, |deriv g s| =
        ∫ s in Set.Ioo (0 : ℝ) 1, |deriv g s| := by
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    exact hle_icc.trans_eq h_eq
  calc |g t| = |(g t - g s₀) + g s₀| := by ring_nf
    _ ≤ |g t - g s₀| + |g s₀| := abs_add_le _ _
    _ ≤ (∫ s in Set.Ioo (0 : ℝ) 1, |deriv g s|) + (∫ s in Set.Ioo (0 : ℝ) 1, |g s|) :=
        add_le_add hsub_le hs₀_le
    _ = ∫ s in Set.Ioo (0 : ℝ) 1, |g s| + |deriv g s| := by
        rw [add_comm, integral_add hg_int hdg_int]

private lemma norm_iteratedFDeriv_finCons_le {n j : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) (y : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ j (fun z : Fin n → ℝ ↦ f (Fin.cons t z)) y‖ ≤
      ‖iteratedFDeriv ℝ j f (Fin.cons t y)‖ := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ Fin.cons (0 : ℝ) z
        map_add' := fun a b ↦ by ext i; refine Fin.cases (by simp) (fun k ↦ rfl) i
        map_smul' := fun c a ↦ by ext i; refine Fin.cases (by simp) (fun k ↦ rfl) i }
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg z)]
    intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · change ‖(0 : ℝ)‖ ≤ ‖z‖
      simp [norm_nonneg]
    · change ‖z k‖ ≤ ‖z‖
      exact norm_le_pi_norm z k
  have hcomp : (fun z : Fin n → ℝ ↦ f (Fin.cons t z)) =
      (fun u : Fin (n + 1) → ℝ ↦ f (Fin.cons t 0 + u)) ∘ L := by
    ext z
    congr 1
    ext i
    refine Fin.cases (by simp [L]) (fun k ↦ by simp [L]) i
  have hshift_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin (n + 1) → ℝ ↦ f (Fin.cons t 0 + u)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right L hshift_cd y (by simp),
    iteratedFDeriv_comp_add_left]
  have hadd : Fin.cons t (0 : Fin n → ℝ) + L y = Fin.cons t y := by
    ext i
    refine Fin.cases (by simp [L]) (fun k ↦ by simp [L]) i
  rw [hadd]
  calc ‖(iteratedFDeriv ℝ j f (Fin.cons t y)).compContinuousLinearMap (fun _ ↦ L)‖
      ≤ ‖iteratedFDeriv ℝ j f (Fin.cons t y)‖ * ∏ _i : Fin j, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j f (Fin.cons t y)‖ * ∏ _i : Fin j, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hL)
    _ = ‖iteratedFDeriv ℝ j f (Fin.cons t y)‖ := by simp

private lemma norm_deriv_iteratedFDeriv_finCons_eval_le {n j : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (y : Fin n → ℝ) (m : Fin j → (Fin n → ℝ))
    (hm : ∀ i, ‖m i‖ ≤ 1) (t : ℝ) :
    ContDiff ℝ 1 (fun s : ℝ ↦ iteratedFDeriv ℝ j (fun z : Fin n → ℝ ↦ f (Fin.cons s z)) y m) ∧
    |deriv (fun s : ℝ ↦ iteratedFDeriv ℝ j (fun z : Fin n → ℝ ↦ f (Fin.cons s z)) y m) t| ≤
      ‖iteratedFDeriv ℝ (j + 1) f (Fin.cons t y)‖ := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ Fin.cons (0 : ℝ) z
        map_add' := fun a b ↦ by ext i; refine Fin.cases (by simp) (fun k ↦ rfl) i
        map_smul' := fun c a ↦ by ext i; refine Fin.cases (by simp) (fun k ↦ rfl) i }
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg z)]
    intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · change ‖(0 : ℝ)‖ ≤ ‖z‖
      simp [norm_nonneg]
    · change ‖z k‖ ≤ ‖z‖
      exact norm_le_pi_norm z k
  let e₀ : (Fin (n + 1) → ℝ) := Fin.cons (1 : ℝ) 0
  have he₀ : ‖e₀‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [e₀]
  have hrew : (fun s : ℝ ↦ iteratedFDeriv ℝ j (fun z : Fin n → ℝ ↦ f (Fin.cons s z)) y m) =
      fun s : ℝ ↦ iteratedFDeriv ℝ j f (Fin.cons s y) (L ∘ m) := by
    ext s
    have hcomp : (fun z : Fin n → ℝ ↦ f (Fin.cons s z)) =
        (fun u : Fin (n + 1) → ℝ ↦ f (Fin.cons s 0 + u)) ∘ L := by
      ext z
      congr 1
      ext i
      refine Fin.cases (by simp [L]) (fun k ↦ by simp [L]) i
    have hshift_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin (n + 1) → ℝ ↦ f (Fin.cons s 0 + u)) :=
      hf.comp (contDiff_const.add contDiff_id)
    rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right L hshift_cd y (by simp),
      iteratedFDeriv_comp_add_left]
    have hadd : Fin.cons s (0 : Fin n → ℝ) + L y = Fin.cons s y := by
      ext i
      refine Fin.cases (by simp [L]) (fun k ↦ by simp [L]) i
    rw [hadd]
    rfl
  rw [hrew]
  let γ : ℝ → (Fin (n + 1) → ℝ) := fun s ↦ Fin.cons s y
  have hγ_eq : ∀ s : ℝ, γ s = Fin.cons (0 : ℝ) y + s • e₀ := fun s ↦ by
    ext i
    refine Fin.cases (by simp [γ, e₀]) (fun k ↦ by simp [γ, e₀]) i
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := by
    have heq : γ = fun s ↦ Fin.cons (0 : ℝ) y + s • e₀ := funext hγ_eq
    rw [heq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ e₀ s := fun s ↦ by
    have heq : γ = fun r ↦ Fin.cons (0 : ℝ) y + r • e₀ := funext hγ_eq
    rw [heq]
    simpa [one_smul] using ((hasDerivAt_id s).smul_const e₀).const_add (Fin.cons (0 : ℝ) y)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Fin (n + 1) → ℝ) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M (L ∘ m)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun M ↦ by
        rw [one_mul]
        calc ‖M (L ∘ m)‖ ≤ ‖M‖ * ∏ i : Fin j, ‖L (m i)‖ := M.le_opNorm (L ∘ m)
          _ ≤ ‖M‖ * ∏ _i : Fin j, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
                (L.le_opNorm (m i)).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hm i))
          _ = ‖M‖ := by simp
  have hev_norm : ‖ev‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hDf_cd : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right (by simp)
  have hcomp_cd : ContDiff ℝ 1 (fun s : ℝ ↦ ev (iteratedFDeriv ℝ j f (γ s))) :=
    (ev.contDiff (n := 1)).comp ((hDf_cd.of_le (by simp)).comp (hγ_cd.of_le (by simp)))
  refine ⟨hcomp_cd, ?_⟩
  have hhasF : HasFDerivAt (fun u : Fin (n + 1) → ℝ ↦ ev (iteratedFDeriv ℝ j f u))
      (ev.comp (fderiv ℝ (iteratedFDeriv ℝ j f) (γ t))) (γ t) :=
    ev.hasFDerivAt.comp (γ t) (hDf_cd.differentiable (by simp) (γ t)).hasFDerivAt
  have hhasD : HasDerivAt (fun s : ℝ ↦ ev (iteratedFDeriv ℝ j f (γ s)))
      (ev (fderiv ℝ (iteratedFDeriv ℝ j f) (γ t) e₀)) t :=
    hhasF.comp_hasDerivAt t (hγ_deriv t)
  change |deriv (fun s : ℝ ↦ ev (iteratedFDeriv ℝ j f (γ s))) t| ≤ _
  rw [hhasD.deriv, ← Real.norm_eq_abs]
  calc ‖ev (fderiv ℝ (iteratedFDeriv ℝ j f) (γ t) e₀)‖
      ≤ ‖ev‖ * ‖fderiv ℝ (iteratedFDeriv ℝ j f) (γ t) e₀‖ := ev.le_opNorm _
    _ ≤ 1 * (‖fderiv ℝ (iteratedFDeriv ℝ j f) (γ t)‖ * ‖e₀‖) := by
        refine mul_le_mul hev_norm ((fderiv ℝ (iteratedFDeriv ℝ j f) (γ t)).le_opNorm e₀)
          (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖iteratedFDeriv ℝ (j + 1) f (γ t)‖ * 1) := by
        rw [norm_fderiv_iteratedFDeriv]
        gcongr
    _ = ‖iteratedFDeriv ℝ (j + 1) f (Fin.cons t y)‖ := by simp [γ]

private lemma abs_contDiff_le_sum_norm_iteratedFDeriv_pi :
    ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
        |f x| ≤ ∑ j ∈ Finset.range (d + 1),
          ((d.choose j : ℕ) : ℝ) *
            ∫ y : Fin d → ℝ, ‖iteratedFDeriv ℝ j f y‖
              ∂(Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1))
  | 0, f, _, x, _ => by
    have hx0 : x = ![] := Subsingleton.elim _ _
    subst hx0
    have hconst : (fun y : Fin 0 → ℝ ↦ ‖iteratedFDeriv ℝ 0 f y‖) = fun _ ↦ |f ![]| := by
      ext y
      rw [Subsingleton.elim y ![], norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    rw [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, hconst, integral_const,
      Measure.real_def, Measure.pi_empty_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  | n + 1, f, hf, x, hx => by
    let μn : Measure (Fin n → ℝ) :=
      Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)
    let μ1 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let F0 : (Fin n → ℝ) → ℝ := fun y ↦ f (Fin.cons (x 0) y)
    have hcons_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2)) := by
      let L : ℝ × (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun p ↦ Fin.cons p.1 p.2
            map_add' := fun p q ↦ by ext i; refine Fin.cases rfl (fun j ↦ rfl) i
            map_smul' := fun c p ↦ by ext i; refine Fin.cases rfl (fun j ↦ rfl) i }
      exact hf.comp L.contDiff
    have hF0_cd : ContDiff ℝ (⊤ : ℕ∞) F0 :=
      hcons_cd.comp (contDiff_const.prodMk contDiff_id)
    have ih := abs_contDiff_le_sum_norm_iteratedFDeriv_pi n F0 hF0_cd (Fin.tail x)
      (fun i ↦ hx i.succ)
    have hcons_x : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    have hfx_eq : f x = F0 (Fin.tail x) := by simp [F0, hcons_x]
    have hint_j : ∀ j : ℕ, IntegrableOn
        (fun z : Fin (n + 1) → ℝ ↦ ‖iteratedFDeriv ℝ j f z‖)
        (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) := fun j ↦
      ((hf.continuous_iteratedFDeriv (by simp)).norm.continuousOn).integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hint_pi : ∀ j : ℕ, Integrable
        (fun z : Fin (n + 1) → ℝ ↦ ‖iteratedFDeriv ℝ j f z‖)
        (Measure.pi fun _ : Fin (n + 1) ↦ μ1) := by
      intro j
      have hsub : (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Ioo (0 : ℝ) 1) ⊆
          (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) :=
        Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self
      have hOn : IntegrableOn (fun z : Fin (n + 1) → ℝ ↦ ‖iteratedFDeriv ℝ j f z‖)
          (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Ioo (0 : ℝ) 1) :=
        (hint_j j).mono_set hsub
      rwa [IntegrableOn, volume_pi, Measure.restrict_pi_pi] at hOn
    have hint_prod : ∀ j : ℕ, Integrable
        (fun p : ℝ × (Fin n → ℝ) ↦ ‖iteratedFDeriv ℝ j f (Fin.cons p.1 p.2)‖)
        (μ1.prod μn) := by
      intro j
      have he : ∀ p : ℝ × (Fin n → ℝ),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p =
            Fin.cons p.1 p.2 :=
        fun p ↦ MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ1) 0).symm
      have hcomp := hmp.integrable_comp_of_integrable (hint_pi j)
      simpa only [Function.comp_def, he, Fin.succAbove_zero] using hcomp
    have hstep_pt : ∀ j : ℕ, ∀ y : Fin n → ℝ,
        ‖iteratedFDeriv ℝ j F0 y‖ ≤
          ∫ t in Set.Ioo (0 : ℝ) 1,
            ‖iteratedFDeriv ℝ j f (Fin.cons t y)‖ +
            ‖iteratedFDeriv ℝ (j + 1) f (Fin.cons t y)‖ := by
      intro j y
      refine (iteratedFDeriv ℝ j F0 y).opNorm_le_bound
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) fun m ↦ ?_
      have hprod_ge : ∀ m' : Fin j → (Fin n → ℝ),
          (∏ i : Fin j, ‖m' i‖) ≥ 0 := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      by_cases hm_zero : ∃ i₀ : Fin j, m i₀ = 0
      · obtain ⟨i₀, hi₀⟩ := hm_zero
        have hzero : iteratedFDeriv ℝ j F0 y m = 0 :=
          (iteratedFDeriv ℝ j F0 y).map_coord_zero i₀ hi₀
        rw [hzero, norm_zero]
        exact mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
          (hprod_ge m)
      · push Not at hm_zero
        let P : ℝ := ∏ i : Fin j, ‖m i‖
        have hP : 0 < P := Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hm_zero i)
        let m₀ : Fin j → (Fin n → ℝ) := fun i ↦ (‖m i‖)⁻¹ • m i
        have hm₀ : ∀ i : Fin j, ‖m₀ i‖ ≤ 1 := fun i ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hm_zero i))]
        have hm_eq : iteratedFDeriv ℝ j F0 y m = P * iteratedFDeriv ℝ j F0 y m₀ := by
          have hm' : m = fun i ↦ ‖m i‖ • m₀ i := by
            ext i k
            simp [m₀, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (hm_zero i))]
          conv_lhs => rw [hm', (iteratedFDeriv ℝ j F0 y).map_smul_univ]
          simp [P, smul_eq_mul]
        rw [hm_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hP, mul_comm P _]
        refine mul_le_mul_of_nonneg_right ?_ hP.le
        let g : ℝ → ℝ := fun s ↦ iteratedFDeriv ℝ j (fun z : Fin n → ℝ ↦ f (Fin.cons s z)) y m₀
        have hg_info : ∀ s : ℝ, ContDiff ℝ 1 g ∧
            |deriv g s| ≤ ‖iteratedFDeriv ℝ (j + 1) f (Fin.cons s y)‖ := fun s ↦
          norm_deriv_iteratedFDeriv_finCons_eval_le hf y m₀ hm₀ s
        have hftc := abs_eval_le_oneDim_ftc (hg_info 0).1 (hx 0)
        have hgs_le : ∀ s : ℝ, |g s| ≤ ‖iteratedFDeriv ℝ j f (Fin.cons s y)‖ := fun s ↦ by
          have h1 : |g s| = ‖iteratedFDeriv ℝ j (fun z ↦ f (Fin.cons s z)) y m₀‖ :=
            (Real.norm_eq_abs _).symm
          calc |g s| ≤ ‖iteratedFDeriv ℝ j (fun z ↦ f (Fin.cons s z)) y‖ * ∏ i : Fin j, ‖m₀ i‖ :=
                h1 ▸ (iteratedFDeriv ℝ j (fun z ↦ f (Fin.cons s z)) y).le_opNorm m₀
            _ ≤ ‖iteratedFDeriv ℝ j f (Fin.cons s y)‖ * ∏ _i : Fin j, (1 : ℝ) := by
                refine mul_le_mul (norm_iteratedFDeriv_finCons_le hf s y)
                  (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hm₀ i)
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
            _ = ‖iteratedFDeriv ℝ j f (Fin.cons s y)‖ := by simp
        have hpt_add : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |g s| + |deriv g s| ≤
            ‖iteratedFDeriv ℝ j f (Fin.cons s y)‖ + ‖iteratedFDeriv ℝ (j + 1) f (Fin.cons s y)‖ :=
          fun s _ ↦ add_le_add (hgs_le s) (hg_info s).2
        have hg_int1 : IntegrableOn (fun s ↦ |g s| + |deriv g s|) (Set.Ioo (0 : ℝ) 1) := by
          have hc : Continuous (fun s ↦ |g s| + |deriv g s|) :=
            ((hg_info 0).1.continuous.abs).add (((hg_info 0).1.continuous_deriv le_rfl).abs)
          exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        have hf_int1 : IntegrableOn
            (fun s ↦ ‖iteratedFDeriv ℝ j f (Fin.cons s y)‖ +
              ‖iteratedFDeriv ℝ (j + 1) f (Fin.cons s y)‖) (Set.Ioo (0 : ℝ) 1) := by
          have hc : Continuous (fun s : ℝ ↦
              ‖iteratedFDeriv ℝ j f (Fin.cons s y)‖ +
              ‖iteratedFDeriv ℝ (j + 1) f (Fin.cons s y)‖) := by
            have hγ : Continuous (fun s : ℝ ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) s y) := by
              rw [continuous_pi_iff]
              intro i
              refine Fin.cases continuous_id (fun k ↦ continuous_const) i
            exact ((hf.continuous_iteratedFDeriv (by simp)).norm.comp hγ).add
              ((hf.continuous_iteratedFDeriv (by simp)).norm.comp hγ)
          exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        exact hftc.trans (setIntegral_mono_on hg_int1 hf_int1 measurableSet_Ioo hpt_add)
    have hstep_int : ∀ j : ℕ,
        (∫ y : Fin n → ℝ, ‖iteratedFDeriv ℝ j F0 y‖ ∂μn) ≤
          (∫ z : Fin (n + 1) → ℝ, ‖iteratedFDeriv ℝ j f z‖
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ1)) +
          (∫ z : Fin (n + 1) → ℝ, ‖iteratedFDeriv ℝ (j + 1) f z‖
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ1)) := by
      intro j
      have hF0_int : Integrable (fun y : Fin n → ℝ ↦ ‖iteratedFDeriv ℝ j F0 y‖) μn := by
        have hsub : (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ⊆
            (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
          Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self
        have hOn : IntegrableOn (fun y : Fin n → ℝ ↦ ‖iteratedFDeriv ℝ j F0 y‖)
            (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) :=
          (((hF0_cd.continuous_iteratedFDeriv (by simp)).norm.continuousOn).integrableOn_compact
            (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set hsub
        rwa [IntegrableOn, volume_pi, Measure.restrict_pi_pi] at hOn
      have hprod_sum : Integrable
          (fun p : ℝ × (Fin n → ℝ) ↦
            ‖iteratedFDeriv ℝ j f (Fin.cons p.1 p.2)‖ +
            ‖iteratedFDeriv ℝ (j + 1) f (Fin.cons p.1 p.2)‖) (μ1.prod μn) :=
        (hint_prod j).add (hint_prod (j + 1))
      have hRHS_eq : (∫ y : Fin n → ℝ, ∫ t : ℝ,
            (‖iteratedFDeriv ℝ j f (Fin.cons t y)‖ +
              ‖iteratedFDeriv ℝ (j + 1) f (Fin.cons t y)‖) ∂μ1 ∂μn) =
          (∫ z : Fin (n + 1) → ℝ, ‖iteratedFDeriv ℝ j f z‖
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ1)) +
          (∫ z : Fin (n + 1) → ℝ, ‖iteratedFDeriv ℝ (j + 1) f z‖
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ1)) := by
        rw [← integral_fin_succ_prod (fun _ : Fin (n + 1) ↦ μ1)
            (fun z ↦ ‖iteratedFDeriv ℝ j f z‖ + ‖iteratedFDeriv ℝ (j + 1) f z‖) hprod_sum,
          integral_add (hint_pi j) (hint_pi (j + 1))]
      rw [← hRHS_eq]
      exact integral_mono hF0_int (hprod_sum.integral_prod_right) fun y ↦ hstep_pt j y
    let I : ℕ → ℝ := fun j ↦
      ∫ z : Fin (n + 1) → ℝ, ‖iteratedFDeriv ℝ j f z‖
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ1)
    have hsum1 : ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * (I j + I (j + 1)) =
        ∑ j ∈ Finset.range (n + 2), (((n + 1).choose j : ℕ) : ℝ) * I j := by
      have hsplit : ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * (I j + I (j + 1)) =
          (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * I j) +
          (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * I (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit]
      have hshift : (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * I (j + 1)) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then (0 : ℝ) else ((n.choose (k - 1) : ℕ) : ℝ)) * I k := by
        rw [Finset.sum_range_succ' (fun k ↦
          (if k = 0 then (0 : ℝ) else ((n.choose (k - 1) : ℕ) : ℝ)) * I k) (n + 1)]
        simp
      have hleft : (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * I j) =
          ∑ k ∈ Finset.range (n + 2), ((n.choose k : ℕ) : ℝ) * I k := by
        rw [Finset.sum_range_succ (fun k ↦ ((n.choose k : ℕ) : ℝ) * I k) (n + 1)]
        have hcz : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
        rw [hcz]
        simp
      rw [hleft, hshift, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ]
        push_cast
        ring
    rw [hfx_eq]
    calc |F0 (Fin.tail x)|
        ≤ ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) *
            ∫ y : Fin n → ℝ, ‖iteratedFDeriv ℝ j F0 y‖ ∂μn := ih
      _ ≤ ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * (I j + I (j + 1)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hstep_int j) (Nat.cast_nonneg _)
      _ = ∑ j ∈ Finset.range (n + 2), (((n + 1).choose j : ℕ) : ℝ) * I j := hsum1

private lemma abs_contDiff_le_sum_lpNorm_unitOpenCube {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    |f x| ≤ ∑ j ∈ Finset.range (d + 1),
      ((d.choose j : ℕ) : ℝ) * (Real.sqrt d) ^ j *
        lpNorm (iteratedFDeriv ℝ j f) 1 (volume.restrict (unitOpenCube d : Set _)) := by
  let L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
  let g : (Fin d → ℝ) → ℝ := f ∘ L
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp L.contDiff
  have hL : ‖L‖ ≤ Real.sqrt d := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
    change ‖WithLp.toLp 2 y‖ ≤ Real.sqrt d * ‖y‖
    rw [EuclideanSpace.norm_eq]
    calc √(∑ i : Fin d, ‖y i‖ ^ 2)
        ≤ √(∑ _i : Fin d, ‖y‖ ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          gcongr
          exact norm_le_pi_norm y i
      _ = √((d : ℝ) * ‖y‖ ^ 2) := by simp
      _ = Real.sqrt d * ‖y‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg y)]
  have hpi := abs_contDiff_le_sum_norm_iteratedFDeriv_pi d g hg_cd (x.ofLp)
    (fun i ↦ mem_unitCube.mp hx i)
  have hfx_eq : g (x.ofLp) = f x := rfl
  rw [← hfx_eq]
  refine hpi.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hpt : ∀ y : Fin d → ℝ,
      ‖iteratedFDeriv ℝ j g y‖ ≤ (Real.sqrt d) ^ j * ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 y)‖ := by
    intro y
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hf y (by simp)]
    calc ‖(iteratedFDeriv ℝ j f (L y)).compContinuousLinearMap (fun _ ↦ L)‖
        ≤ ‖iteratedFDeriv ℝ j f (L y)‖ * ∏ _i : Fin j, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ j f (L y)‖ * ∏ _i : Fin j, Real.sqrt d := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hL)
      _ = (Real.sqrt d) ^ j * ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 y)‖ := by
          simp [L, mul_comm]
  have hmeas_g : Integrable (fun y : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j g y‖)
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hsub : (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) ⊆
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
      Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self
    have hOn : IntegrableOn (fun y : Fin d → ℝ ↦ ‖iteratedFDeriv ℝ j g y‖)
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) :=
      (((hg_cd.continuous_iteratedFDeriv (by simp)).norm.continuousOn).integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set hsub
    rwa [IntegrableOn, volume_pi, Measure.restrict_pi_pi] at hOn
  have hmeas_f : Integrable
      (fun y : Fin d → ℝ ↦ (Real.sqrt d) ^ j * ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 y)‖)
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hOn : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt d) ^ j * ‖iteratedFDeriv ℝ j f z‖) (unitOpenCube d : Set _) :=
      (((hf.continuous_iteratedFDeriv (by simp)).norm.const_smul
        ((Real.sqrt d) ^ j)).continuousOn.integrableOn_compact
          (isCompact_unitCube d)).mono_set (unitOpenCube_subset_unitCube d)
    have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) =
        (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x
      simp
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
        (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))
        (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
      exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).restrict_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    exact hmp.symm.integrable_comp_of_integrable hOn
  calc ∫ y : Fin d → ℝ, ‖iteratedFDeriv ℝ j g y‖
        ∂(Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1))
      ≤ ∫ y : Fin d → ℝ, (Real.sqrt d) ^ j * ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 y)‖
          ∂(Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        integral_mono hmeas_g hmeas_f hpt
    _ = (Real.sqrt d) ^ j *
          ∫ y : Fin d → ℝ, ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 y)‖
            ∂(Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        integral_const_mul _ _
    _ = (Real.sqrt d) ^ j *
          ∫ z in (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))),
            ‖iteratedFDeriv ℝ j f z‖ := by
        rw [← integral_unitOpenCube_eq_pi (fun z ↦ ‖iteratedFDeriv ℝ j f z‖)]
    _ = (Real.sqrt d) ^ j *
          lpNorm (iteratedFDeriv ℝ j f) 1 (volume.restrict (unitOpenCube d : Set _)) := by
        congr 1
        rw [← toReal_eLpNorm, eLpNorm_one_eq_lintegral_eNorm
          ((hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable)]
        have hf_int : Integrable (fun z ↦ iteratedFDeriv ℝ j f z)
            (volume.restrict (unitOpenCube d : Set _)) :=
          ((hf.continuous_iteratedFDeriv (by simp)).continuousOn.integrableOn_compact
            (isCompact_unitCube d)).mono_set (unitOpenCube_subset_unitCube d)
        have hof : ENNReal.ofReal (∫ z in (unitOpenCube d : Set _), ‖iteratedFDeriv ℝ j f z‖) =
            ∫⁻ z in (unitOpenCube d : Set _), ‖iteratedFDeriv ℝ j f z‖ₑ := by
          simpa using ofReal_integral_norm_eq_lintegral_eNorm hf_int
        rw [← hof, ENNReal.toReal_ofReal (setIntegral_nonneg (unitOpenCube d).isOpen.measurableSet
          fun _ _ ↦ norm_nonneg _)]

private lemma exists_wkp_one_continuous_rep {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    ∃ T : TauCeti.Wkp volume (unitOpenCube d) 1 k →L[ℝ] C(unitCube d, ℝ),
      ∀ u : TauCeti.Wkp volume (unitOpenCube d) 1 k,
        (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
          fun x ↦ T u (clampUnitCube d x) := by
  have hd_pos : 0 < d := hd
  let e := TauCeti.PDE.euclideanSplitEquiv hd_pos
  let Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    e '' (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))
  have hΩ'o : IsOpen Ω' := e.toHomeomorph.isOpenMap _ (unitOpenCube d).isOpen
  let Omega' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨Ω', hΩ'o⟩
  have hconv : Convex ℝ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx y hy a b ha hb hab
    rw [SetLike.mem_coe, mem_unitOpenCube] at hx hy ⊢
    intro i
    change 0 < a * x i + b * y i ∧ a * x i + b * y i < 1
    constructor
    · by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hab; subst hab; simpa using (hy i).1
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        exact add_pos_of_pos_of_nonneg (mul_pos hap (hx i).1) (mul_nonneg hb (hy i).1.le)
    · calc a * x i + b * y i < a * 1 + b * 1 := by
            rcases eq_or_lt_of_le ha with rfl | hap
            · rw [zero_add] at hab; subst hab; simpa using (hy i).2
            · refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i).2 hap)
                (mul_le_mul_of_nonneg_left (hy i).2.le hb)
        _ = 1 := by linarith
  have hbdd : Bornology.IsBounded (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) :=
    (isCompact_unitCube d).isBounded.subset (unitOpenCube_subset_unitCube d)
  obtain ⟨L, hΩ'L⟩ := hconv.exists_isLipschitzDomainWith_image_of_isBounded
    (unitOpenCube d).isOpen hbdd e.toAffineIsometryEquiv
  have hΩ'b :
      Bornology.IsBounded (Omega' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    change Bornology.IsBounded Ω'
    exact e.isometry.lipschitzWith.isBounded_image hbdd
  have hpre : ((unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Omega' : Set _) := by
    ext x
    simp [Omega', Ω', e]
  let iso : TauCeti.Wkp volume Omega' 1 k ≃ₗᵢ[ℝ] TauCeti.Wkp volume (unitOpenCube d) 1 k :=
    TauCeti.PDE.wkpCompLIE e hpre k
  have hdense' : DenseRange fun psi : 𝓓((⊤ : TopologicalSpace.Opens _), ℝ) ↦
      TauCeti.Wkp.restrictL (le_top : Omega' ≤ ⊤) k
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 1) k psi) :=
    TauCeti.Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
      (by simp) hΩ'L hΩ'b k
  let emb : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))), ℝ) →ₗ[ℝ]
      TauCeti.Wkp volume (unitOpenCube d) 1 k :=
    (TauCeti.Wkp.restrictL (le_top : unitOpenCube d ≤ ⊤) k).toLinearMap.comp
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 1) k)
  have hdense_emb : DenseRange emb := by
    intro v
    have hv' := hdense' (iso.symm v)
    rw [Metric.mem_closure_iff] at hv' ⊢
    intro ε hε
    obtain ⟨w', ⟨psi, rfl⟩, hdist⟩ := hv' ε hε
    let phiFun : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ psi (e x)
    have hphi_cd : ContDiff ℝ (⊤ : ℕ∞) phiFun :=
      psi.contDiff.comp e.toLinearIsometry.toContinuousLinearMap.contDiff
    have hphi_cs : HasCompactSupport phiFun := by
      have hK_comp : IsCompact (e.toHomeomorph.symm '' tsupport (psi : _ → ℝ)) :=
        (psi.hasCompactSupport).image e.toHomeomorph.symm.continuous
      refine HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦ ?_
      refine ⟨e x, subset_tsupport _ (by simpa [phiFun] using hx), by simp⟩
    let phi : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
      ⟨phiFun, hphi_cd, hphi_cs, subset_univ _⟩
    refine ⟨emb phi, ⟨phi, rfl⟩, ?_⟩
    have heq_w : emb phi =
        iso (TauCeti.Wkp.restrictL (le_top : Omega' ≤ ⊤) k
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 1) k psi)) := by
      apply TauCeti.Wkp.ext k
      apply Lp.ext
      have h1 := TauCeti.Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 1)
        (le_top : unitOpenCube d ≤ ⊤) k phi
      have h2 := TauCeti.PDE.value_wkpCompLIE_ae e hpre k
        (TauCeti.Wkp.restrictL (le_top : Omega' ≤ ⊤) k
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 1) k psi))
      have h3 := (TauCeti.PDE.measurePreserving_restrict_of_lie e hpre).quasiMeasurePreserving
        |>.ae_eq_comp (TauCeti.Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 1)
          (le_top : Omega' ≤ ⊤) k psi)
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      have hx1' : (TauCeti.Wkp.value k (emb phi) : EuclideanSpace ℝ (Fin d) → ℝ) x = phi x :=
        hx1
      have hx3' : (TauCeti.Wkp.value k (TauCeti.Wkp.restrictL (le_top : Omega' ≤ ⊤) k
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 1) k psi)) : _ → ℝ) (e x) =
          psi (e x) := hx3
      rw [hx1', hx2, hx3']
      rfl
    rw [heq_w]
    have hdist' : dist v (iso (TauCeti.Wkp.restrictL (le_top : Omega' ≤ ⊤) k
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 1) k psi))) =
        dist (iso.symm v) (TauCeti.Wkp.restrictL (le_top : Omega' ≤ ⊤) k
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 1) k psi)) := by
      rw [← iso.symm.dist_map, iso.symm_apply_apply]
    rwa [hdist']
  let Cconst : ℝ := ∑ j ∈ Finset.range (d + 1), ((d.choose j : ℕ) : ℝ) * (Real.sqrt d) ^ j
  have hCnonneg : 0 ≤ Cconst := Finset.sum_nonneg fun _ _ ↦ by positivity
  let toCont : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))), ℝ) →ₗ[ℝ]
      C(unitCube d, ℝ) :=
    { toFun := fun phi ↦ ⟨fun x ↦ phi x.1, phi.continuous.comp continuous_subtype_val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbound : ∀ phi, ‖toCont phi‖ ≤ Cconst * ‖emb phi‖ := by
    intro phi
    refine (ContinuousMap.norm_le (f := toCont phi) (mul_nonneg hCnonneg (norm_nonneg _))).mpr
      fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have hpt := abs_contDiff_le_sum_lpNorm_unitOpenCube phi.contDiff x.2
    have hae := TauCeti.Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 1)
      (le_top : unitOpenCube d ≤ ⊤) k phi
    refine hpt.trans ?_
    calc ∑ j ∈ Finset.range (d + 1), ((d.choose j : ℕ) : ℝ) * (Real.sqrt d) ^ j *
            lpNorm (iteratedFDeriv ℝ j (phi : EuclideanSpace ℝ (Fin d) → ℝ)) 1
              (volume.restrict (unitOpenCube d : Set _))
        ≤ ∑ j ∈ Finset.range (d + 1), ((d.choose j : ℕ) : ℝ) * (Real.sqrt d) ^ j * ‖emb phi‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hjk : j ≤ k := hjd.trans hdk
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k (emb phi)
            (phi.contDiff.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn hae j hjk
      _ = Cconst * ‖emb phi‖ := by rw [← Finset.sum_mul]
  let T : TauCeti.Wkp volume (unitOpenCube d) 1 k →L[ℝ] C(unitCube d, ℝ) :=
    toCont.extendOfNorm emb
  have hTeq : ∀ phi, T (emb phi) = toCont phi := fun phi ↦
    toCont.extendOfNorm_eq hdense_emb ⟨Cconst, hbound⟩ phi
  refine ⟨T, fun u ↦ ?_⟩
  have hcompat : (contCubeToLp d 1).comp T u = TauCeti.Wkp.valueL k u := by
    refine hdense_emb.induction_on u ?_ fun phi ↦ ?_
    · exact isClosed_eq ((contCubeToLp d 1).comp T).continuous (TauCeti.Wkp.valueL k).continuous
    · rw [ContinuousLinearMap.comp_apply, hTeq phi]
      apply Lp.ext
      have hae1 := contCubeToLp_ae_eq 1 (toCont phi)
      have hae2 := TauCeti.Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 1)
        (le_top : unitOpenCube d ≤ ⊤) k phi
      filter_upwards [hae1, hae2, ae_restrict_mem (unitOpenCube d).isOpen.measurableSet]
        with x hx1 hx2 hxU
      have hxC : x ∈ unitCube d := unitOpenCube_subset_unitCube d hxU
      rw [hx1, clampUnitCube_eq_self hxC, TauCeti.Wkp.valueL_apply]
      exact hx2.symm
  have hae := contCubeToLp_ae_eq 1 (T u)
  rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply] at hcompat
  rw [hcompat] at hae
  exact hae

private lemma convex_unitOpenCube (d : ℕ) :
    Convex ℝ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx y hy a b ha hb hab
  rw [SetLike.mem_coe, mem_unitOpenCube] at hx hy ⊢
  intro i
  change 0 < a * x i + b * y i ∧ a * x i + b * y i < 1
  constructor
  · by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using (hy i).1
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_pos_of_pos_of_nonneg (mul_pos hap (hx i).1) (mul_nonneg hb (hy i).1.le)
  · calc a * x i + b * y i < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | hap
          · rw [zero_add] at hab; subst hab; simpa using (hy i).2
          · refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i).2 hap)
              (mul_le_mul_of_nonneg_left (hy i).2.le hb)
      _ = 1 := by linarith

private lemma exists_wkp_coe_continuous_rep {d k : ℕ} (hd : 1 ≤ d) {q₀ : ℝ≥0}
    [Fact (1 ≤ (q₀ : ℝ≥0∞))] (hdkq : (d : ℝ) < (k : ℝ) * (q₀ : ℝ)) :
    ∃ C > 0, ∀ u : TauCeti.Wkp volume (unitOpenCube d) (q₀ : ℝ≥0∞) k, ∃! g : C(unitCube d, ℝ),
      (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
        (fun x ↦ g (clampUnitCube d x)) ∧
      ‖g‖ ≤ C * ‖u‖ := by
  have hd_pos : 0 < d := hd
  let e := TauCeti.PDE.euclideanSplitEquiv hd_pos
  let Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    e '' (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))
  have hΩ'o : IsOpen Ω' := e.toHomeomorph.isOpenMap _ (unitOpenCube d).isOpen
  let Omega' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨Ω', hΩ'o⟩
  have hbdd : Bornology.IsBounded (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) :=
    (isCompact_unitCube d).isBounded.subset (unitOpenCube_subset_unitCube d)
  obtain ⟨L, hΩ'L⟩ := (convex_unitOpenCube d).exists_isLipschitzDomainWith_image_of_isBounded
    (unitOpenCube d).isOpen hbdd e.toAffineIsometryEquiv
  have hΩ'b :
      Bornology.IsBounded (Omega' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    change Bornology.IsBounded Ω'
    exact e.isometry.lipschitzWith.isBounded_image hbdd
  have hpre : ((unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Omega' : Set _) := by
    ext x
    simp [Omega', Ω', e]
  have hfin : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) = d := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hkp : (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) <
      k * q₀ := by
    rw [hfin]
    change (d : ℝ) < (k : ℝ) * (q₀ : ℝ)
    exact hdkq
  let iso : TauCeti.Wkp volume Omega' (q₀ : ℝ≥0∞) k ≃ₗᵢ[ℝ]
      TauCeti.Wkp volume (unitOpenCube d) (q₀ : ℝ≥0∞) k :=
    TauCeti.PDE.wkpCompLIE e hpre k
  obtain ⟨T, hT⟩ := TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith
    (p := q₀) (Ω := Omega') hkp hΩ'L hΩ'b
  have hcl_eq : closure (Omega' : Set _) = e '' unitCube d := by
    have himg := e.toHomeomorph.image_closure (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))
    simpa [Omega', Ω', closure_unitOpenCube_eq_unitCube] using himg.symm
  refine ⟨‖T‖ + 1, by positivity, fun u ↦ ?_⟩
  let g : C(unitCube d, ℝ) :=
    { toFun := fun x ↦ T (iso.symm u) ⟨e x.1, hcl_eq ▸ mem_image_of_mem e x.2⟩
      continuous_toFun := by
        refine (T (iso.symm u)).continuous.comp (Continuous.subtype_mk ?_ _)
        exact e.continuous.comp continuous_subtype_val }
  have hae : (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitOpenCube d)] fun x ↦ g (clampUnitCube d x) := by
    have h1 := e.measurePreserving.quasiMeasurePreserving.ae (hT (iso.symm u))
    have h2 := (TauCeti.PDE.measurePreserving_restrict_of_lie e hpre).quasiMeasurePreserving
      |>.ae_eq_comp (TauCeti.PDE.value_wkpCompLIE_symm_ae e hpre k u)
    filter_upwards [ae_restrict_of_ae h1, h2,
      ae_restrict_mem (unitOpenCube d).isOpen.measurableSet] with x hx1 hx2 hxU
    have hxC : x ∈ unitCube d := unitOpenCube_subset_unitCube d hxU
    rw [clampUnitCube_eq_self hxC]
    have hx1' := hx1 (mem_image_of_mem e hxU)
    have hx2' : TauCeti.Wkp.value k (iso.symm u) (e x) = TauCeti.Wkp.value k u x := by
      simpa only [Function.comp_apply, e.symm_apply_apply] using hx2
    rw [← hx2', ← hx1']
    rfl
  have hgnorm : ‖g‖ ≤ (‖T‖ + 1) * ‖u‖ := by
    refine (ContinuousMap.norm_le (f := g)
      (mul_nonneg (by positivity) (norm_nonneg u))).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have hpt : ‖T (iso.symm u) ⟨e x.1, hcl_eq ▸ mem_image_of_mem e x.2⟩‖ ≤ ‖T (iso.symm u)‖ :=
      TauCeti.HolderSpace.norm_apply_le _ _
    have htu : ‖T (iso.symm u)‖ ≤ ‖T‖ * ‖iso.symm u‖ := T.le_opNorm (iso.symm u)
    rw [iso.symm.norm_map u] at htu
    have hnorm_g : |g x| ≤ ‖T‖ * ‖u‖ := by
      simpa [Real.norm_eq_abs, g] using hpt.trans htu
    exact hnorm_g.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))
  exact ⟨g, ⟨hae, hgnorm⟩, fun g' ⟨hae', _⟩ ↦ eq_of_ae_eq_unitOpenCube (hae'.symm.trans hae)⟩

/-! ### Sobolev Continuous Representative, Point Evaluation, and `wkpToLp` -/

/-- Continuous representative of cube Sobolev functions: for $d \ge 1$ and $(k, q)$ in the
Sobolev embedding regime ($1 < q < \infty$ with $d < k q$; $q = \infty$ with $1 \le k$; or
$q = 1$ with $d \le k$), every $u \in W^{k,q}((0, 1)^d)$ admits a unique continuous representative
$g \in C([0, 1]^d, \mathbb{R})$, bounded in $C([0, 1]^d)$ norm by a constant depending only on
$(d, k, q)$ times $\|u\|_{W^{k,q}}$. -/
theorem wkp_unitOpenCube_continuous_rep {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hd : 1 ≤ d)
    (hq : (1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
      (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k)) :
    ∃ C > 0, ∀ u : TauCeti.Wkp volume (unitOpenCube d) q k, ∃! g : C(unitCube d, ℝ),
      (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
        (fun x ↦ g (clampUnitCube d x)) ∧
      ‖g‖ ≤ C * ‖u‖ := by
  classical
  rcases hq with ⟨_, hqtop, hdkq⟩ | ⟨rfl, hk1⟩ | ⟨rfl, hdk⟩
  · obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ≥0, (q₀ : ℝ≥0∞) = q := ⟨q.toNNReal, ENNReal.coe_toNNReal hqtop⟩
    subst q
    have hdkq' : (d : ℝ) < (k : ℝ) * (q₀ : ℝ) := by simpa using hdkq
    exact exists_wkp_coe_continuous_rep hd hdkq'
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    let v : TauCeti.W1p volume (unitOpenCube d) ⊤ := TauCeti.Wkp.firstOrder j u
    have hlip :=
      TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex v (convex_unitOpenCube d)
        Subset.rfl
    obtain ⟨gExt, hgExt_lip, hgExt_eq⟩ := hlip.extend_real
    let g : C(unitCube d, ℝ) :=
      { toFun := fun x ↦ gExt x.1
        continuous_toFun := hgExt_lip.continuous.comp continuous_subtype_val }
    have hae : (TauCeti.Wkp.value (j + 1) u : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (unitOpenCube d)] fun x ↦ g (clampUnitCube d x) := by
      filter_upwards [TauCeti.W1p.ae_eq_preciseRepresentative v,
        ae_restrict_mem (unitOpenCube d).isOpen.measurableSet] with x hx hxU
      have hxC : x ∈ unitCube d := unitOpenCube_subset_unitCube d hxU
      rw [clampUnitCube_eq_self hxC]
      have hv_eq : TauCeti.Wkp.value (j + 1) u = TauCeti.W1p.value v :=
        (TauCeti.Wkp.value_firstOrder j u).symm
      change (TauCeti.Wkp.value (j + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) x = gExt x
      rw [hv_eq, hx, hgExt_eq hxU]
    have hgnorm : ‖g‖ ≤ 1 * ‖u‖ := by
      rw [one_mul]
      refine (ContinuousMap.norm_le (f := g) (norm_nonneg u)).mpr fun x ↦ ?_
      rw [Real.norm_eq_abs]
      have htop_bd : ‖TauCeti.Wkp.value (j + 1) u‖ ≤ ‖u‖ := TauCeti.Wkp.norm_value_le (j + 1) u
      have hae_bd : ∀ᵐ y ∂volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))),
          |(TauCeti.Wkp.value (j + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) y| ≤ ‖u‖ := by
        filter_upwards [Lp.ae_norm_le_norm_top (TauCeti.Wkp.value (j + 1) u)] with y hy
        rw [Real.norm_eq_abs] at hy
        exact hy.trans htop_bd
      have hcl := closure_unitOpenCube_eq_unitCube d
      let e : closure (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) ≃ₜ unitCube d :=
        Homeomorph.setCongr hcl
      let f₁ : closure (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) → ℝ :=
        fun z ↦ max |g (e z)| ‖u‖
      let f₂ : closure (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) → ℝ := fun _ ↦ ‖u‖
      have hf₁ : Continuous f₁ := ((g.continuous.comp e.continuous).abs).max continuous_const
      have hf₂ : Continuous f₂ := continuous_const
      have hmax_ae : ∀ᵐ y ∂volume, ∀ hy : y ∈ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))),
          f₁ ⟨y, subset_closure hy⟩ = f₂ ⟨y, subset_closure hy⟩ := by
        filter_upwards [(ae_restrict_iff' (unitOpenCube d).isOpen.measurableSet).mp hae,
          (ae_restrict_iff' (unitOpenCube d).isOpen.measurableSet).mp hae_bd]
          with y hval hbd hyU
        have hyC : y ∈ unitCube d := unitOpenCube_subset_unitCube d hyU
        have hvy := hval hyU
        rw [clampUnitCube_eq_self hyC] at hvy
        have hgy : |g ⟨y, hyC⟩| ≤ ‖u‖ := by
          rw [← hvy]
          exact hbd hyU
        have he_eq : e ⟨y, subset_closure hyU⟩ = ⟨y, hyC⟩ := rfl
        simp only [f₁, f₂, he_eq]
        exact max_eq_right hgy
      have heq : f₁ = f₂ := (unitOpenCube d).isOpen.ext_closure_of_ae_eq hf₁ hf₂ hmax_ae
      have hxcl : x.1 ∈ closure (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [hcl]
        exact x.2
      have hmax_x := congrFun heq ⟨x.1, hxcl⟩
      have he_x : e ⟨x.1, hxcl⟩ = x := by
        ext i
        rfl
      simp only [f₁, f₂, he_x] at hmax_x
      exact (le_max_left _ _).trans_eq hmax_x
    exact ⟨g, ⟨hae, hgnorm⟩, fun g' ⟨hae', _⟩ ↦ eq_of_ae_eq_unitOpenCube (hae'.symm.trans hae)⟩
  · obtain ⟨T, hT⟩ := exists_wkp_one_continuous_rep hd hdk
    refine ⟨‖T‖ + 1, by positivity, fun u ↦ ?_⟩
    have hgnorm : ‖T u‖ ≤ (‖T‖ + 1) * ‖u‖ :=
      (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))
    exact ⟨T u, ⟨hT u, hgnorm⟩,
      fun g' ⟨hae', _⟩ ↦ eq_of_ae_eq_unitOpenCube (hae'.symm.trans (hT u))⟩

/-- Canonical point evaluation on `Lp ℝ p (volume.restrict (unitOpenCube d))`: returns `g z` if
`h` agrees Lebesgue-almost everywhere on `(0, 1)^d` with `g : C(unitCube d, ℝ)`
(unique by `eq_of_ae_eq_unitOpenCube`), and `0` otherwise. -/
def pointEvalWkp {d : ℕ} {p : ℝ≥0∞}
    (h : Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))))
    (z : unitCube d) : ℝ :=
  by
    classical
    exact if hex : ∃ g : C(unitCube d, ℝ),
        (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
          fun x ↦ g (clampUnitCube d x)
      then (Classical.choose hex) z else 0

theorem pointEvalWkp_eq_of_continuous {d : ℕ} {p : ℝ≥0∞}
    {h : Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))}
    {g : C(unitCube d, ℝ)}
    (hae : (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
      fun x ↦ g (clampUnitCube d x))
    (z : unitCube d) :
    pointEvalWkp h z = g z := by
  classical
  have hex : ∃ g' : C(unitCube d, ℝ),
      (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
        fun x ↦ g' (clampUnitCube d x) :=
    ⟨g, hae⟩
  rw [pointEvalWkp, dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = g :=
    eq_of_ae_eq_unitOpenCube (hspec.symm.trans hae)
  rw [heq]

theorem pointEvalWkp_contCubeToLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : C(unitCube d, ℝ)) (z : unitCube d) :
    pointEvalWkp (contCubeToLp d p g) z = g z :=
  pointEvalWkp_eq_of_continuous (contCubeToLp_ae_eq p g) z

theorem pointEvalWkp_eq_of_ae_eq {d : ℕ} {p : ℝ≥0∞}
    {h₁ h₂ : Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))}
    {g : C(unitCube d, ℝ)}
    (h1 : (h₁ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
      fun x ↦ g (clampUnitCube d x))
    (h2 : (h₂ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
      fun x ↦ g (clampUnitCube d x))
    (z : unitCube d) :
    pointEvalWkp h₁ z = pointEvalWkp h₂ z := by
  rw [pointEvalWkp_eq_of_continuous h1 z, pointEvalWkp_eq_of_continuous h2 z]

lemma wkp_value_memLp_of_le {d k : ℕ} {q p : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (u : TauCeti.Wkp volume (unitOpenCube d) q k) :
    MemLp (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) p
      (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Lp.memLp (TauCeti.Wkp.value k u)).mono_exponent hpq

lemma wkp_value_memLp_of_continuous_rep {d k : ℕ} {q p : ℝ≥0∞} [Fact (1 ≤ q)]
    (hd : 1 ≤ d)
    (hq : (1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
      (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k))
    (u : TauCeti.Wkp volume (unitOpenCube d) q k) :
    MemLp (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) p
      (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨_, _, hrep⟩ := wkp_unitOpenCube_continuous_rep hd hq
  obtain ⟨g, ⟨hae, _⟩, _⟩ := hrep u
  exact (memLp_clamp p g).ae_eq hae.symm

lemma wkpToLp_memLp {d k : ℕ} {q p : ℝ≥0∞} [Fact (1 ≤ q)]
    (h : p ≤ q ∨ (1 ≤ d ∧ ((1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
      (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k))))
    (u : TauCeti.Wkp volume (unitOpenCube d) q k) :
    MemLp (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) p
      (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) := by
  by_cases hpq : p ≤ q
  · exact wkp_value_memLp_of_le hpq u
  · exact wkp_value_memLp_of_continuous_rep (h.resolve_left hpq).1 (h.resolve_left hpq).2 u

/-- Canonical inclusion from `TauCeti.Wkp volume (unitOpenCube d) q k` into
`Lp ℝ p (volume.restrict (unitOpenCube d))`, well-defined whenever either `p ≤ q` or `(k, q)` lies
in the Sobolev continuous-embedding regime; totalized to `0` otherwise. -/
def wkpToLp (d k : ℕ) (q p : ℝ≥0∞) [Fact (1 ≤ q)] :
    TauCeti.Wkp volume (unitOpenCube d) q k →
      Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) :=
  fun u ↦ by
    classical
    exact if h : p ≤ q ∨ (1 ≤ d ∧ ((1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
        (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k)))
      then (wkpToLp_memLp h u).toLp (TauCeti.Wkp.value k u)
      else 0

theorem wkpToLp_ae_eq_of_le {d k : ℕ} {q p : ℝ≥0∞} [Fact (1 ≤ q)]
    (hpq : p ≤ q) (u : TauCeti.Wkp volume (unitOpenCube d) q k) :
    (wkpToLp d k q p u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
      TauCeti.Wkp.value k u := by
  classical
  dsimp only [wkpToLp]
  split_ifs with hcond
  · exact (wkpToLp_memLp hcond u).coeFn_toLp
  · exact absurd (Or.inl hpq) hcond

theorem wkpToLp_ae_eq_of_continuous_rep {d k : ℕ} {q p : ℝ≥0∞} [Fact (1 ≤ q)]
    (hd : 1 ≤ d)
    (hq : (1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
      (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k))
    (u : TauCeti.Wkp volume (unitOpenCube d) q k) :
    (wkpToLp d k q p u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
      TauCeti.Wkp.value k u := by
  classical
  dsimp only [wkpToLp]
  split_ifs with hcond
  · exact (wkpToLp_memLp hcond u).coeFn_toLp
  · exact absurd (Or.inr ⟨hd, hq⟩) hcond

theorem wkpToLp_eq_contCubeToLp_of_continuous_rep {d k : ℕ} {q p : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hd : 1 ≤ d)
    (hq : (1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
      (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k))
    (u : TauCeti.Wkp volume (unitOpenCube d) q k) {g : C(unitCube d, ℝ)}
    (hae : (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitOpenCube d)] fun x ↦ g (clampUnitCube d x)) :
    wkpToLp d k q p u = contCubeToLp d p g := by
  apply Lp.ext
  have h1 := wkpToLp_ae_eq_of_continuous_rep (p := p) hd hq u
  have h2 := contCubeToLp_ae_eq (d := d) p g
  filter_upwards [h1, h2, hae] with x hx1 hx2 hx3
  rw [hx1, hx3, ← hx2]

theorem wkpToLp_eq_contCubeToLp_of_le {d k : ℕ} {q p : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hpq : p ≤ q)
    (u : TauCeti.Wkp volume (unitOpenCube d) q k) {g : C(unitCube d, ℝ)}
    (hae : (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitOpenCube d)] fun x ↦ g (clampUnitCube d x)) :
    wkpToLp d k q p u = contCubeToLp d p g := by
  apply Lp.ext
  have h1 := wkpToLp_ae_eq_of_le (p := p) hpq u
  have h2 := contCubeToLp_ae_eq (d := d) p g
  filter_upwards [h1, h2, hae] with x hx1 hx2 hx3
  rw [hx1, hx3, ← hx2]

/-- Subset $\mathcal{U}(W^{k,q}((0,1)^d)) \cap L^p((0,1)^d)$ inside
`Lp ℝ p (volume.restrict (unitOpenCube d))`. -/
def wkpUnitBallLp (d k : ℕ) (q p : ℝ≥0∞) [Fact (1 ≤ q)] :
    Set (Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))) :=
  {h | ∃ u ∈ wkpMultiUnitBall d k q,
    (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)] TauCeti.Wkp.value k u}

theorem mem_wkpUnitBallLp_iff {d k : ℕ} {q p : ℝ≥0∞} [Fact (1 ≤ q)]
    {h : Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))} :
    h ∈ wkpUnitBallLp d k q p ↔
      ∃ u ∈ wkpMultiUnitBall d k q,
        (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
          TauCeti.Wkp.value k u := by rfl

theorem wkpToLp_mem_wkpUnitBallLp_of_continuous_rep {d k : ℕ} {q p : ℝ≥0∞}
    [Fact (1 ≤ q)] (hd : 1 ≤ d)
    (hq : (1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
      (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k))
    {u : TauCeti.Wkp volume (unitOpenCube d) q k} (hu : u ∈ wkpMultiUnitBall d k q) :
    wkpToLp d k q p u ∈ wkpUnitBallLp d k q p :=
  ⟨u, hu, wkpToLp_ae_eq_of_continuous_rep hd hq u⟩

theorem wkpToLp_mem_wkpUnitBallLp_of_le {d k : ℕ} {q p : ℝ≥0∞}
    [Fact (1 ≤ q)] (hpq : p ≤ q)
    {u : TauCeti.Wkp volume (unitOpenCube d) q k} (hu : u ∈ wkpMultiUnitBall d k q) :
    wkpToLp d k q p u ∈ wkpUnitBallLp d k q p :=
  ⟨u, hu, wkpToLp_ae_eq_of_le hpq u⟩

end Papers.arxiv_2405_15992

end
