module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, L. Oger, J.R. Partington,
   "Linear isometries of Hol(D)", arXiv:2402.14671, https://arxiv.org/abs/2402.14671, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskAlgebra
public import Papers.arxiv_2402_14671.Basic

import PaperLib.Analysis.Complex.BlaschkeCharacterization
import PaperLib.Analysis.Complex.DiskAlgebraIsometry
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Single-Seminorm Linear Isometries of $\mathrm{Hol}(\mathbb{D})$

Formalization of Section 4 of
Chalendar--Oger--Partington, *Linear isometries of $\mathrm{Hol}(\mathbb{D})$*
(`arXiv:2402.14671`, `main.tex`), characterizing continuous
$\mathbb{C}$-linear endomorphisms of $\mathrm{Hol}(\mathbb{D})$ that preserve a single
closed-subdisk supremum seminorm $\| \cdot \|_{\infty, r}$ ($0 < r < 1$):

1. **El-Gebeily--Wolfe disc-algebra boundary representation**:
   `Papers.arxiv_2402_14671.diskAlgebra_linearIsometry_boundary_rep` exposes the boundary
   representation of (not necessarily surjective) $\mathbb{C}$-linear isometries of
   `Complex.DiskAlgebra`.
2. **Classification of single-seminorm isometries**:
   `Papers.arxiv_2402_14671.eq_blaschke_weightedComp_of_preserves_one_discSeminorm` proves that
   every $T \in \mathcal{L}(\mathrm{Hol}(\mathbb{D}))$ preserving `discSeminorm hr0.le hr1`
   ($0 < r < 1$) has the form $(Tf)(z) = B_{u, A}(z / r)\, f(\beta z)$ on $B(0, 1)$ for some
   $u, \beta \in S^1$ and finite multiset $A$ with `Complex.IsUnitDiscBlaschkeZeros A` and
   $\forall a \in A,\; \|a\| \le r$ (covering both unimodular constants when $A = 0$ and
   nonconstant finite Blaschke products when $A \ne 0$).
3. **Converse, equivalence, and concrete separation witness**:
   `Papers.arxiv_2402_14671.blaschkeDilatedHol`,
   `Papers.arxiv_2402_14671.blaschkeWeightedCompOp`,
   `Papers.arxiv_2402_14671.preserves_one_discSeminorm_of_blaschke_weightedComp`,
   `Papers.arxiv_2402_14671.preserves_one_discSeminorm_iff`, and
   `Papers.arxiv_2402_14671.preserves_half_not_threeQuarters_blaschkeWeightedCompOp` construct
   the bundled weighted composition operators, prove the converse isometry property via the maximum
   modulus principle on $\overline{B}(0, r)$, and exhibit the concrete witness $r = 1/2$, $u = 1$,
   $A = \{1/2\}$, $\beta = i$ preserving $\| \cdot \|_{\infty, 1/2}$ while failing to preserve
   $\| \cdot \|_{\infty, 3/4}$.

## Main declarations

- `Papers.arxiv_2402_14671.diskAlgebra_linearIsometry_boundary_rep`
- `Papers.arxiv_2402_14671.eq_blaschke_weightedComp_of_preserves_one_discSeminorm`
- `Papers.arxiv_2402_14671.differentiableOn_blaschkeProduct_div`,
  `Papers.arxiv_2402_14671.blaschkeDilatedHol`,
  `Papers.arxiv_2402_14671.blaschkeWeightedCompOp`
- `Papers.arxiv_2402_14671.preserves_one_discSeminorm_of_blaschke_weightedComp`,
  `Papers.arxiv_2402_14671.preserves_one_discSeminorm_iff`
- `Papers.arxiv_2402_14671.preserves_half_not_threeQuarters_blaschkeWeightedCompOp`

## Source correspondence

- `main.tex` (`arXiv:2402.14671`):
  - `\label{Prop - EGW}`: `Papers.arxiv_2402_14671.diskAlgebra_linearIsometry_boundary_rep`.
  - `\label{Thm - 1 semi-norme}`:
    `Papers.arxiv_2402_14671.eq_blaschke_weightedComp_of_preserves_one_discSeminorm`,
    `Papers.arxiv_2402_14671.blaschkeDilatedHol`,
    `Papers.arxiv_2402_14671.blaschkeWeightedCompOp`,
    `Papers.arxiv_2402_14671.preserves_one_discSeminorm_of_blaschke_weightedComp`,
    `Papers.arxiv_2402_14671.preserves_one_discSeminorm_iff`,
    `Papers.arxiv_2402_14671.preserves_half_not_threeQuarters_blaschkeWeightedCompOp`.

## Formalization Notes

None. Step 2 of `\label{Thm - 1 semi-norme}` bypasses `[MacDonald]` and `[El-G-W]` Proposition 1
directly under standard Lean axioms via the monomial relation $f_0^{n - 1} f_n = f_1^n$ from the
identity principle on $r^{-1}\mathbb{D}$ together with analytic order-of-vanishing monotonicity.
-/

@[expose] public section

namespace Papers.arxiv_2402_14671

open Complex Filter Function Metric Set
open scoped ComplexConjugate NNReal Topology

/-! ### 1. El-Gebeily--Wolfe Disc-Algebra Boundary Representation -/

/-- **El-Gebeily--Wolfe boundary representation**: every `ℂ`-linear isometry
`S` of `Complex.DiskAlgebra` admits a closed subset `K` of `Circle`, a continuous weight
`ρ : K → Circle`, and a continuous surjection `φ : K → Circle` such that
`ρ(ξ) * (S f)(ξ) = f(φ(ξ))` for all `f : Complex.DiskAlgebra` and `ξ : K`. -/
theorem diskAlgebra_linearIsometry_boundary_rep (S : DiskAlgebra →ₗᵢ[ℂ] DiskAlgebra) :
    ∃ (K : Set Circle) (ρ φ : K → Circle),
      IsClosed K ∧ Continuous ρ ∧ Continuous φ ∧ Surjective φ ∧
        ∀ (f : DiskAlgebra) (ξ : K),
          (ρ ξ : ℂ) * (S f).1 ⟨(ξ.1 : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ.1).le⟩ =
            f.1 ⟨(φ ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe (φ ξ)).le⟩ :=
  DiskAlgebra.exists_boundary_weightedComp_of_linearIsometry S

/-! ### 2. Radial Dilation Equivalence and Disc-Algebra Isometric Extension -/

private lemma mul_mem_ball_one_of_mem_ball_inv {r : ℝ} (hr0 : 0 < r) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) r⁻¹) : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_of_nonneg hr0.le]
  calc r * ‖w‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hw hr0
    _ = 1 := mul_inv_cancel₀ hr0.ne'

private lemma div_mem_ball_inv_of_mem_ball_one {r : ℝ} (hr0 : 0 < r) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : z / r ∈ ball (0 : ℂ) r⁻¹ := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_div, Complex.norm_of_nonneg hr0.le, div_eq_mul_inv]
  calc ‖z‖ * r⁻¹ < 1 * r⁻¹ := mul_lt_mul_of_pos_right hz (inv_pos.mpr hr0)
    _ = r⁻¹ := one_mul _

private noncomputable def dilateToInvCLM {r : ℝ} (hr0 : 0 < r) :
    HolUnitDisc →L[ℂ] HolOpenDisk r⁻¹ where
  toFun f := ofDisc (fun w ↦ extendDisc f ((r : ℂ) * w))
    ((differentiableOn_extendDisc f).comp
      ((differentiable_const (r : ℂ)).mul differentiable_id).differentiableOn
      fun _ hw ↦ mul_mem_ball_one_of_mem_ball_inv hr0 hw)
  map_add' f g := HolOpenDisk.ext_ball fun w hw ↦ by
    rw [extendDisc_add, extendDisc_ofDisc_of_mem _ _ hw, extendDisc_ofDisc_of_mem _ _ hw,
      extendDisc_ofDisc_of_mem _ _ hw, extendDisc_add]
  map_smul' c f := HolOpenDisk.ext_ball fun w hw ↦ by
    rw [RingHom.id_apply, extendDisc_smul, extendDisc_ofDisc_of_mem _ _ hw,
      extendDisc_ofDisc_of_mem _ _ hw, extendDisc_smul]
  cont := by
    have hm1 : ∀ w : ProbabilityTheory.openDisk r⁻¹,
        (r : ℂ) * w.1 ∈ ProbabilityTheory.openDisk 1 := fun w ↦ by
      rw [ProbabilityTheory.mem_openDisk, ← mem_ball_zero_iff]
      exact mul_mem_ball_one_of_mem_ball_inv hr0
        (mem_ball_zero_iff.mpr (ProbabilityTheory.mem_openDisk.mp w.2))
    let φ : C(ProbabilityTheory.openDisk r⁻¹, ProbabilityTheory.openDisk 1) :=
      { toFun := fun w ↦ ⟨(r : ℂ) * w.1, hm1 w⟩
        continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk hm1 }
    refine Continuous.subtype_mk ?_ _
    have hcomp : Continuous (fun F : C(ProbabilityTheory.openDisk 1, ℂ) ↦ F.comp φ) :=
      ContinuousMap.continuous_precomp φ
    refine (hcomp.comp continuous_subtype_val).congr fun f ↦ ?_
    ext w
    change f.val (φ w) = (ofDisc (fun z ↦ extendDisc f ((r : ℂ) * z)) _).val w
    rw [ofDisc_apply]
    exact (extendDisc_apply f (φ w)).symm

private noncomputable def dilateFromInvCLM {r : ℝ} (hr0 : 0 < r) :
    HolOpenDisk r⁻¹ →L[ℂ] HolUnitDisc where
  toFun g := ofDisc (fun z ↦ extendDisc g (z / r))
    ((differentiableOn_extendDisc g).comp
      (differentiable_id.div_const (r : ℂ)).differentiableOn
      fun _ hz ↦ div_mem_ball_inv_of_mem_ball_one hr0 hz)
  map_add' f g := HolOpenDisk.ext_ball fun z hz ↦ by
    rw [extendDisc_add, extendDisc_ofDisc_of_mem _ _ hz, extendDisc_ofDisc_of_mem _ _ hz,
      extendDisc_ofDisc_of_mem _ _ hz, extendDisc_add]
  map_smul' c g := HolOpenDisk.ext_ball fun z hz ↦ by
    rw [RingHom.id_apply, extendDisc_smul, extendDisc_ofDisc_of_mem _ _ hz,
      extendDisc_ofDisc_of_mem _ _ hz, extendDisc_smul]
  cont := by
    have hd1 : ∀ z : ProbabilityTheory.openDisk 1,
        z.1 / r ∈ ProbabilityTheory.openDisk r⁻¹ := fun z ↦ by
      rw [ProbabilityTheory.mem_openDisk, ← mem_ball_zero_iff]
      exact div_mem_ball_inv_of_mem_ball_one hr0
        (mem_ball_zero_iff.mpr (ProbabilityTheory.mem_openDisk.mp z.2))
    let ψ : C(ProbabilityTheory.openDisk 1, ProbabilityTheory.openDisk r⁻¹) :=
      { toFun := fun z ↦ ⟨z.1 / r, hd1 z⟩
        continuous_toFun := (continuous_subtype_val.div_const (r : ℂ)).subtype_mk hd1 }
    refine Continuous.subtype_mk ?_ _
    have hcomp : Continuous (fun G : C(ProbabilityTheory.openDisk r⁻¹, ℂ) ↦ G.comp ψ) :=
      ContinuousMap.continuous_precomp ψ
    refine (hcomp.comp continuous_subtype_val).congr fun g ↦ ?_
    ext z
    change g.val (ψ z) = (ofDisc (fun w ↦ extendDisc g (w / r)) _).val z
    rw [ofDisc_apply]
    exact (extendDisc_apply g (ψ z)).symm

private lemma extendDisc_dilateToInvCLM {r : ℝ} (hr0 : 0 < r) (f : HolUnitDisc) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) r⁻¹) :
    extendDisc (dilateToInvCLM hr0 f) w = extendDisc f ((r : ℂ) * w) :=
  extendDisc_ofDisc_of_mem _ _ hw

private lemma extendDisc_dilateFromInvCLM {r : ℝ} (hr0 : 0 < r) (g : HolOpenDisk r⁻¹) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    extendDisc (dilateFromInvCLM hr0 g) z = extendDisc g (z / r) :=
  extendDisc_ofDisc_of_mem _ _ hz

private noncomputable def dilateOpenDiskEquiv {r : ℝ} (hr0 : 0 < r) :
    HolUnitDisc ≃L[ℂ] HolOpenDisk r⁻¹ :=
  ContinuousLinearEquiv.equivOfInverse (dilateToInvCLM hr0) (dilateFromInvCLM hr0)
    (fun f ↦ HolOpenDisk.ext_ball fun z hz ↦ by
      have hdiv := div_mem_ball_inv_of_mem_ball_one hr0 hz
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      rw [extendDisc_dilateFromInvCLM hr0 _ hz, extendDisc_dilateToInvCLM hr0 f hdiv,
        mul_div_cancel₀ _ hr_ne])
    (fun g ↦ HolOpenDisk.ext_ball fun w hw ↦ by
      have hmul := mul_mem_ball_one_of_mem_ball_inv hr0 hw
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      rw [extendDisc_dilateToInvCLM hr0 _ hw, extendDisc_dilateFromInvCLM hr0 g hmul,
        mul_div_cancel_left₀ _ hr_ne])

private lemma extendDisc_dilateOpenDiskEquiv {r : ℝ} (hr0 : 0 < r) (f : HolUnitDisc) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) r⁻¹) :
    extendDisc (dilateOpenDiskEquiv hr0 f) w = extendDisc f ((r : ℂ) * w) :=
  extendDisc_ofDisc_of_mem _ _ hw

private lemma extendDisc_dilateOpenDiskEquiv_symm {r : ℝ} (hr0 : 0 < r) (g : HolOpenDisk r⁻¹)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    extendDisc ((dilateOpenDiskEquiv hr0).symm g) z = extendDisc g (z / r) :=
  extendDisc_ofDisc_of_mem _ _ hz

private lemma discSeminorm_dilateOpenDiskEquiv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : HolUnitDisc) :
    discSeminorm zero_le_one ((one_lt_inv₀ hr0).mpr hr1) (dilateOpenDiskEquiv hr0 f) =
      discSeminorm hr0.le hr1 f := by
  have hr_inv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  refine le_antisymm ?_ ?_
  · rw [discSeminorm_le_iff zero_le_one hr_inv]
    intro w hw
    rw [extendDisc_dilateOpenDiskEquiv hr0 f (closedBall_subset_ball hr_inv hw)]
    refine norm_apply_le_discSeminorm hr0.le hr1 f ?_
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg w]
  · rw [discSeminorm_le_iff hr0.le hr1]
    intro z hz
    have hw_cb : z / r ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_div, Complex.norm_of_nonneg hr0.le]
      exact (div_le_one hr0).mpr hz
    have hle := norm_apply_le_discSeminorm zero_le_one hr_inv (dilateOpenDiskEquiv hr0 f) hw_cb
    rwa [extendDisc_dilateOpenDiskEquiv hr0 f (closedBall_subset_ball hr_inv hw_cb),
      mul_div_cancel₀ _ hr_ne] at hle

private noncomputable def toDiskAlgebraAlgHom {R : ℝ} (hR : 1 < R) :
    HolOpenDisk R →ₐ[ℂ] DiskAlgebra where
  toFun g :=
    ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦ extendDisc g z.1,
      (differentiableOn_extendDisc g).continuousOn.comp_continuous continuous_subtype_val fun z ↦
        closedBall_subset_ball hR z.2⟩, by
      rw [mem_diskAlgebra_iff]
      refine ((differentiableOn_extendDisc g).mono (ball_subset_ball hR.le)).congr fun z hz ↦ ?_
      rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
      rfl⟩
  map_one' := by
    apply Subtype.ext; ext z
    exact extendDisc_one (closedBall_subset_ball hR z.2)
  map_mul' f g := by
    apply Subtype.ext; ext z
    exact extendDisc_mul f g z.1
  map_zero' := by
    apply Subtype.ext; ext z
    exact extendDisc_zero z.1
  map_add' f g := by
    apply Subtype.ext; ext z
    exact extendDisc_add f g z.1
  commutes' c := by
    apply Subtype.ext; ext z
    change extendDisc (algebraMap ℂ (HolOpenDisk R) c) z.1 = c
    rw [Algebra.algebraMap_eq_smul_one, extendDisc_smul,
      extendDisc_one (closedBall_subset_ball hR z.2), mul_one]

private lemma coe_toDiskAlgebraAlgHom_apply {R : ℝ} (hR : 1 < R) (g : HolOpenDisk R)
    (z : closedBall (0 : ℂ) 1) :
    (toDiskAlgebraAlgHom hR g).1 z = extendDisc g z.1 := rfl

private lemma norm_toDiskAlgebraAlgHom {R : ℝ} (hR : 1 < R) (g : HolOpenDisk R) :
    ‖toDiskAlgebraAlgHom hR g‖ = discSeminorm zero_le_one hR g := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (apply_nonneg _ _)).mpr fun z ↦ ?_
    exact norm_apply_le_discSeminorm zero_le_one hR g z.2
  · rw [discSeminorm_le_iff zero_le_one hR]
    intro z hz
    exact norm_diskAlgebra_apply_le (toDiskAlgebraAlgHom hR g) ⟨z, hz⟩

private lemma denseRange_toDiskAlgebraAlgHom {R : ℝ} (hR : 1 < R) :
    DenseRange (toDiskAlgebraAlgHom hR).toLinearMap := by
  refine denseRange_polynomialToDiskAlgebra.mono ?_
  rintro _ ⟨p, rfl⟩
  refine ⟨Polynomial.aeval (monom R 1) p, ?_⟩
  change (toDiskAlgebraAlgHom hR) (Polynomial.aeval (monom R 1) p) = polynomialToDiskAlgebra p
  rw [polynomialToDiskAlgebra_def, ← Polynomial.aeval_algHom_apply]
  congr 2
  apply Subtype.ext; ext z
  rw [coe_toDiskAlgebraAlgHom_apply, coe_diskCoord_apply,
    extendDisc_monom 1 (closedBall_subset_ball hR z.2), pow_one]

/-! ### 3. Monomial Quotient Factorization and Finite Blaschke Symbols on `r⁻¹ 𝔻` -/

private lemma mul_left_cancel_holOpenDisk {R : ℝ} {h g₁ g₂ : HolOpenDisk R} (hh : h ≠ 0)
    (heq : h * g₁ = h * g₂) : g₁ = g₂ := by
  obtain ⟨w₀, hw₀, hhw₀⟩ : ∃ w₀ ∈ ball (0 : ℂ) R, extendDisc h w₀ ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact hh (HolOpenDisk.ext_ball fun z hz ↦ by rw [hzero z hz, extendDisc_zero])
  have hcont : ContinuousAt (extendDisc h) w₀ :=
    ((differentiableOn_extendDisc h).analyticOnNhd isOpen_ball w₀ hw₀).continuousAt
  refine eq_of_eventuallyEq_ball hw₀ ?_
  filter_upwards [isOpen_ball.mem_nhds hw₀, hcont.eventually_ne hhw₀] with w _ hhw
  have hmul : extendDisc (h * g₁) w = extendDisc (h * g₂) w := congrArg (extendDisc · w) heq
  rw [extendDisc_mul, extendDisc_mul] at hmul
  exact mul_left_cancel₀ hhw hmul

private lemma infinite_circle_univ : (univ : Set Circle).Infinite :=
  (infinite_range_pow_of_isAperiodicRotation
    ((isAperiodicRotation_exp_iff (Real.sqrt 2)).mpr irrational_sqrt_two)).mono (subset_univ _)

private lemma infinite_sphere_one : (sphere (0 : ℂ) 1).Infinite := by
  have heq : Subtype.val '' (univ : Set Circle) = sphere (0 : ℂ) 1 := by
    ext z
    exact ⟨fun ⟨w, _, hzw⟩ ↦ hzw ▸ w.2, fun hz ↦ ⟨⟨z, hz⟩, mem_univ _, rfl⟩⟩
  rw [← heq]
  exact infinite_circle_univ.image Subtype.coe_injective.injOn

private lemma analyticOrderAt_le_of_pow_mul_eq {R : ℝ}
    {f : ℕ → HolOpenDisk R} (hf0 : f 0 ≠ 0)
    (hpow : ∀ k : ℕ, f 0 ^ k * f (k + 1) = f 1 ^ (k + 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    analyticOrderAt (extendDisc (f 0)) w ≤ analyticOrderAt (extendDisc (f 1)) w := by
  let F₀ := extendDisc (f 0)
  let F₁ := extendDisc (f 1)
  have hF₀a : AnalyticOnNhd ℂ F₀ (ball (0 : ℂ) R) :=
    (differentiableOn_extendDisc (f 0)).analyticOnNhd isOpen_ball
  have hF₁a : AnalyticOnNhd ℂ F₁ (ball (0 : ℂ) R) :=
    (differentiableOn_extendDisc (f 1)).analyticOnNhd isOpen_ball
  obtain ⟨z₀, hz₀, hFz₀⟩ : ∃ z₀ ∈ ball (0 : ℂ) R, F₀ z₀ ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact hf0 (HolOpenDisk.ext_ball fun z hz ↦ by
      rw [extendDisc_zero]; exact hzero z hz)
  have hord0_ne : analyticOrderAt F₀ w ≠ ⊤ := fun htop ↦ hFz₀ <|
    hF₀a.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected hw
      (analyticOrderAt_eq_top.mp htop) hz₀
  by_cases hord1_top : analyticOrderAt F₁ w = ⊤
  · rw [hord1_top]; exact le_top
  · let a : ℕ := analyticOrderNatAt F₀ w
    let b : ℕ := analyticOrderNatAt F₁ w
    have ha_eq : analyticOrderAt F₀ w = (a : ENat) := (Nat.cast_analyticOrderNatAt hord0_ne).symm
    have hb_eq : analyticOrderAt F₁ w = (b : ENat) := (Nat.cast_analyticOrderNatAt hord1_top).symm
    have hineq : ∀ k : ℕ, k * a ≤ (k + 1) * b := fun k ↦ by
      let G := extendDisc (f (k + 1))
      have hGa : AnalyticAt ℂ G w :=
        (differentiableOn_extendDisc (f (k + 1))).analyticOnNhd isOpen_ball w hw
      have hev : F₀ ^ k * G =ᶠ[𝓝 w] F₁ ^ (k + 1) := by
        filter_upwards [isOpen_ball.mem_nhds hw] with z hz
        have h1 := congrArg (extendDisc · z) (hpow k)
        simpa only [F₀, F₁, G, extendDisc_mul, extendDisc_pow _ _ hz, Pi.mul_apply,
          Pi.pow_apply] using h1
      have hord_eq : analyticOrderAt (F₀ ^ k * G) w = analyticOrderAt (F₁ ^ (k + 1)) w :=
        analyticOrderAt_congr hev
      rw [analyticOrderAt_mul ((hF₀a w hw).pow k) hGa, analyticOrderAt_pow (hF₀a w hw),
        analyticOrderAt_pow (hF₁a w hw), ha_eq, hb_eq] at hord_eq
      have hle_enat : ((k * a : ℕ) : ENat) ≤ (((k + 1) * b : ℕ) : ENat) := by
        calc ((k * a : ℕ) : ENat)
            = k • (a : ENat) := by simp [nsmul_eq_mul]
          _ ≤ k • (a : ENat) + analyticOrderAt G w := le_self_add
          _ = (k + 1) • (b : ENat) := hord_eq
          _ = (((k + 1) * b : ℕ) : ENat) := by simp [nsmul_eq_mul]
      exact Nat.cast_le.mp hle_enat
    have hspec := hineq (b + 1)
    have hab : a ≤ b := by
      by_contra hlt
      have hba : b + 1 ≤ a := Nat.succ_le_of_lt (not_le.mp hlt)
      have h1 : (b + 1) * (b + 1) ≤ (b + 1) * a := Nat.mul_le_mul_left (b + 1) hba
      nlinarith
    rw [ha_eq, hb_eq]
    exact Nat.cast_le.mpr hab

private lemma exists_quotient_pow_of_boundary_rep {R : ℝ} (hR : 1 < R)
    {S₀ : HolOpenDisk R →L[ℂ] HolOpenDisk R} {K : Set Circle} {ρ φ : K → Circle}
    (hφ_surj : Surjective φ)
    (hmon_rep : ∀ (n : ℕ) (ξ : K),
      (ρ ξ : ℂ) * extendDisc (S₀ (monom R n)) (ξ.1 : ℂ) = (φ ξ : ℂ) ^ n) :
    ∃ ψ : HolOpenDisk R,
      S₀ (monom R 0) ≠ 0 ∧
      (∀ n : ℕ, S₀ (monom R n) = S₀ (monom R 0) * ψ ^ n) ∧
      (∀ ξ : K, extendDisc ψ (ξ.1 : ℂ) = (φ ξ : ℂ)) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  let f : ℕ → HolOpenDisk R := fun n ↦ S₀ (monom R n)
  have hK_inf : K.Infinite := fun hfin ↦ by
    have : Finite K := hfin.to_subtype
    exact infinite_circle_univ (hφ_surj.range_eq ▸ Set.finite_range φ)
  obtain ⟨ξ₀, hξ₀⟩ := hK_inf.nonempty
  have hf0_ne : f 0 ≠ 0 := fun h0 ↦ by
    have h1 := hmon_rep 0 ⟨ξ₀, hξ₀⟩
    change (ρ ⟨ξ₀, hξ₀⟩ : ℂ) * extendDisc (f 0) (ξ₀ : ℂ) = 1 at h1
    rw [h0, extendDisc_zero, mul_zero] at h1
    exact zero_ne_one h1
  have hK_img_inf : (Subtype.val '' K : Set ℂ).Infinite :=
    hK_inf.image Subtype.coe_injective.injOn
  have hK_img_sub : (Subtype.val '' K : Set ℂ) ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨ξ, -, rfl⟩; exact ξ.2
  obtain ⟨z₀, hz₀_sph, hz₀_acc⟩ :=
    hK_img_inf.exists_accPt_of_subset_isCompact (isCompact_sphere 0 1) hK_img_sub
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz₀_sph]; exact hR
  have hrec : ∀ n : ℕ, f 0 * f (n + 1) = f 1 * f n := fun n ↦ by
    refine eq_of_accPt_ball hz₀_ball (hz₀_acc.mono (principal_mono.mpr ?_))
    rintro _ ⟨ξ, hξK, rfl⟩
    rw [Set.mem_ofPred_eq, extendDisc_mul, extendDisc_mul]
    have h0 := hmon_rep 0 ⟨ξ, hξK⟩
    have h1 := hmon_rep 1 ⟨ξ, hξK⟩
    have hn := hmon_rep n ⟨ξ, hξK⟩
    have hn1 := hmon_rep (n + 1) ⟨ξ, hξK⟩
    change (ρ ⟨ξ, hξK⟩ : ℂ) * extendDisc (f 0) (ξ : ℂ) = (φ ⟨ξ, hξK⟩ : ℂ) ^ 0 at h0
    change (ρ ⟨ξ, hξK⟩ : ℂ) * extendDisc (f 1) (ξ : ℂ) = (φ ⟨ξ, hξK⟩ : ℂ) ^ 1 at h1
    change (ρ ⟨ξ, hξK⟩ : ℂ) * extendDisc (f n) (ξ : ℂ) = (φ ⟨ξ, hξK⟩ : ℂ) ^ n at hn
    change (ρ ⟨ξ, hξK⟩ : ℂ) * extendDisc (f (n + 1)) (ξ : ℂ) = (φ ⟨ξ, hξK⟩ : ℂ) ^ (n + 1) at hn1
    have hρ_ne : (ρ ⟨ξ, hξK⟩ : ℂ) * (ρ ⟨ξ, hξK⟩ : ℂ) ≠ 0 :=
      mul_ne_zero (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
    refine mul_left_cancel₀ hρ_ne ?_
    calc ((ρ ⟨ξ, hξK⟩ : ℂ) * (ρ ⟨ξ, hξK⟩ : ℂ)) * (extendDisc (f 0) (ξ : ℂ) *
            extendDisc (f (n + 1)) (ξ : ℂ))
        = ((ρ ⟨ξ, hξK⟩ : ℂ) * extendDisc (f 0) (ξ : ℂ)) *
            ((ρ ⟨ξ, hξK⟩ : ℂ) * extendDisc (f (n + 1)) (ξ : ℂ)) := by ring
      _ = (φ ⟨ξ, hξK⟩ : ℂ) ^ 0 * (φ ⟨ξ, hξK⟩ : ℂ) ^ (n + 1) := by rw [h0, hn1]
      _ = (φ ⟨ξ, hξK⟩ : ℂ) ^ 1 * (φ ⟨ξ, hξK⟩ : ℂ) ^ n := by ring
      _ = ((ρ ⟨ξ, hξK⟩ : ℂ) * extendDisc (f 1) (ξ : ℂ)) *
            ((ρ ⟨ξ, hξK⟩ : ℂ) * extendDisc (f n) (ξ : ℂ)) := by rw [h1, hn]
      _ = ((ρ ⟨ξ, hξK⟩ : ℂ) * (ρ ⟨ξ, hξK⟩ : ℂ)) *
            (extendDisc (f 1) (ξ : ℂ) * extendDisc (f n) (ξ : ℂ)) := by ring
  have hpow : ∀ k : ℕ, f 0 ^ k * f (k + 1) = f 1 ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc f 0 ^ (k + 1) * f (k + 2)
          = f 0 ^ k * (f 0 * f (k + 2)) := by ring
        _ = f 0 ^ k * (f 1 * f (k + 1)) := by rw [hrec (k + 1)]
        _ = f 1 * (f 0 ^ k * f (k + 1)) := by ring
        _ = f 1 * f 1 ^ (k + 1) := by rw [ih]
        _ = f 1 ^ (k + 2) := by ring
  let F₀ := extendDisc (f 0)
  let F₁ := extendDisc (f 1)
  have hF₀a : AnalyticOnNhd ℂ F₀ (ball (0 : ℂ) R) :=
    (differentiableOn_extendDisc (f 0)).analyticOnNhd isOpen_ball
  have hF₁a : AnalyticOnNhd ℂ F₁ (ball (0 : ℂ) R) :=
    (differentiableOn_extendDisc (f 1)).analyticOnNhd isOpen_ball
  let q : ℂ → ℂ := toMeromorphicNFOn (F₁ / F₀) (ball (0 : ℂ) R)
  have hqm : MeromorphicOn (F₁ / F₀) (ball (0 : ℂ) R) :=
    hF₁a.meromorphicOn.div hF₀a.meromorphicOn
  have hqnf : MeromorphicNFOn q (ball (0 : ℂ) R) := meromorphicNFOn_toMeromorphicNFOn _ _
  have hqa : AnalyticOnNhd ℂ q (ball (0 : ℂ) R) := fun w hw ↦
    (hqnf hw).meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
      rw [meromorphicOrderAt_toMeromorphicNFOn hqm hw,
        meromorphicOrderAt_div (hF₁a w hw).meromorphicAt (hF₀a w hw).meromorphicAt,
        (hF₁a w hw).meromorphicOrderAt_eq, (hF₀a w hw).meromorphicOrderAt_eq]
      have hle := analyticOrderAt_le_of_pow_mul_eq hf0_ne hpow hw
      cases h0 : analyticOrderAt F₀ w with
      | top =>
        exfalso
        have hz₀_f0 : F₀ (ξ₀ : ℂ) ≠ 0 := by
          intro h0z
          have h1 := hmon_rep 0 ⟨ξ₀, hξ₀⟩
          change (ρ ⟨ξ₀, hξ₀⟩ : ℂ) * F₀ (ξ₀ : ℂ) = 1 at h1
          rw [h0z, mul_zero] at h1
          exact zero_ne_one h1
        have hξ₀_ball : (ξ₀ : ℂ) ∈ ball (0 : ℂ) R := by
          rw [mem_ball_zero_iff, Circle.norm_coe]; exact hR
        exact hz₀_f0 (hF₀a.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball 0 R).isPreconnected hw (analyticOrderAt_eq_top.mp h0) hξ₀_ball)
      | coe a =>
        rw [h0] at hle
        cases h1 : analyticOrderAt F₁ w with
        | top => simp
        | coe b =>
          rw [h1] at hle
          rw [ENat.map_natCast, ENat.map_natCast,
            ← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_nonneg]
          have hab : a ≤ b := Nat.cast_le.mp hle
          omega
  let ψ : HolOpenDisk R := ofDisc q hqa.differentiableOn
  have hf1_eq : f 1 = f 0 * ψ := by
    have hξ₀_ball : (ξ₀ : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Circle.norm_coe]; exact hR
    have hF₀_ne : F₀ (ξ₀ : ℂ) ≠ 0 := fun h0z ↦ by
      have h1 := hmon_rep 0 ⟨ξ₀, hξ₀⟩
      change (ρ ⟨ξ₀, hξ₀⟩ : ℂ) * F₀ (ξ₀ : ℂ) = 1 at h1
      rw [h0z, mul_zero] at h1; exact zero_ne_one h1
    have hfreq : ∃ᶠ w in 𝓝[≠] (ξ₀ : ℂ), F₁ w = F₀ w * q w := Eventually.frequently <| by
      filter_upwards [((hF₀a _ hξ₀_ball).continuousAt.eventually_ne hF₀_ne).filter_mono
        nhdsWithin_le_nhds, hqm.toMeromorphicNFOn_eq_self_on_nhdsNE hξ₀_ball] with w hw_ne hqw
      rw [show q w = F₁ w / F₀ w from hqw, mul_div_cancel₀ _ hw_ne]
    have heq := hF₁a.eqOn_of_preconnected_of_frequently_eq (hF₀a.mul hqa)
      (convex_ball 0 R).isPreconnected hξ₀_ball hfreq
    refine HolOpenDisk.ext_ball fun w hw ↦ ?_
    rw [extendDisc_mul, extendDisc_ofDisc_of_mem _ _ hw]
    exact heq hw
  have hfn_eq : ∀ n : ℕ, f n = f 0 * ψ ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      refine mul_left_cancel_holOpenDisk hf0_ne ?_
      rw [hrec n, hf1_eq, ih]
      ring
  refine ⟨ψ, hf0_ne, hfn_eq, fun ξ ↦ ?_⟩
  have hξ_ball : (ξ.1 : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Circle.norm_coe]; exact hR
  have h0 := hmon_rep 0 ξ
  have h1 := hmon_rep 1 ξ
  change (ρ ξ : ℂ) * extendDisc (f 0) (ξ.1 : ℂ) = 1 at h0
  change (ρ ξ : ℂ) * extendDisc (f 1) (ξ.1 : ℂ) = (φ ξ : ℂ) ^ 1 at h1
  rw [pow_one, hf1_eq, extendDisc_mul] at h1
  calc extendDisc ψ (ξ.1 : ℂ)
      = 1 * extendDisc ψ (ξ.1 : ℂ) := (one_mul _).symm
    _ = ((ρ ξ : ℂ) * extendDisc (f 0) (ξ.1 : ℂ)) * extendDisc ψ (ξ.1 : ℂ) := by rw [h0]
    _ = (ρ ξ : ℂ) * (extendDisc (f 0) (ξ.1 : ℂ) * extendDisc ψ (ξ.1 : ℂ)) := by ring
    _ = (φ ξ : ℂ) := h1

private lemma mapsTo_closedBall_of_mul_pow_le_one {R : ℝ} (hR : 1 < R)
    {f₀ ψ : HolOpenDisk R} (hf₀ : f₀ ≠ 0)
    (hle : ∀ n : ℕ, discSeminorm zero_le_one hR (f₀ * ψ ^ n) ≤ 1) :
    MapsTo (extendDisc ψ) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  have hle_of_ne : ∀ w ∈ closedBall (0 : ℂ) 1, extendDisc f₀ w ≠ 0 → ‖extendDisc ψ w‖ ≤ 1 :=
    fun w hw hfw ↦ by
      by_contra hgt; push Not at hgt
      have hfpos : 0 < ‖extendDisc f₀ w‖ := norm_pos_iff.mpr hfw
      have htend : Tendsto (fun n : ℕ ↦ ‖extendDisc f₀ w‖ * ‖extendDisc ψ w‖ ^ n) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hgt).const_mul_atTop hfpos
      obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop 1).exists
      have hbound : ‖extendDisc (f₀ * ψ ^ n) w‖ ≤ 1 :=
        (norm_apply_le_discSeminorm zero_le_one hR (f₀ * ψ ^ n) hw).trans (hle n)
      rw [extendDisc_mul, extendDisc_pow _ _ (closedBall_subset_ball hR hw), norm_mul,
        norm_pow] at hbound
      linarith
  intro w hw
  rw [mem_closedBall_zero_iff]
  by_cases hfw : extendDisc f₀ w ≠ 0
  · exact hle_of_ne w hw hfw
  · push Not at hfw
    have hw_ball : w ∈ ball (0 : ℂ) R := closedBall_subset_ball hR hw
    have hF₀a : AnalyticOnNhd ℂ (extendDisc f₀) (ball (0 : ℂ) R) :=
      (differentiableOn_extendDisc f₀).analyticOnNhd isOpen_ball
    obtain ⟨z₀, hz₀, hFz₀⟩ : ∃ z₀ ∈ ball (0 : ℂ) R, extendDisc f₀ z₀ ≠ 0 := by
      by_contra hzero; push Not at hzero
      exact hf₀ (HolOpenDisk.ext_ball fun z hz ↦ by rw [hzero z hz, extendDisc_zero])
    have hev_ne : ∀ᶠ z in 𝓝[≠] w, extendDisc f₀ z ≠ 0 := by
      rcases (hF₀a w hw_ball).eventually_eq_zero_or_eventually_ne_zero with heq0 | hne0
      · exfalso
        exact hFz₀ (hF₀a.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball 0 R).isPreconnected hw_ball heq0 hz₀)
      · exact hne0
    let seq : ℕ → ℂ := fun k ↦
      if w = 0 then ((1 / ((k : ℝ) + 2) : ℝ) : ℂ) else ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * w
    have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq_tend : Tendsto seq atTop (𝓝 w) := by
      by_cases hw0 : w = 0
      · simp only [seq, hw0, ↓reduceIte]
        rw [← Complex.ofReal_zero]
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hinv0
      · simp only [seq, hw0, ↓reduceIte]
        have h1 : Tendsto (fun k : ℕ ↦ ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
          rw [← Complex.ofReal_one]
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp
            (by simpa using tendsto_const_nhds.sub hinv0)
        simpa using h1.mul tendsto_const_nhds
    have hseq_ne : ∀ k : ℕ, seq k ≠ w := fun k ↦ by
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      by_cases hw0 : w = 0
      · simp only [seq, hw0, ↓reduceIte]
        exact Complex.ofReal_ne_zero.mpr hk_pos.ne'
      · simp only [seq, hw0, ↓reduceIte]
        intro heq
        have hsub : (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) - 1) * w = 0 := by
          linear_combination heq
        rcases mul_eq_zero.mp hsub with hc | hzw
        · have hre := congrArg Complex.re hc
          simp only [sub_re, ofReal_re, one_re, zero_re] at hre
          linarith
        · exact hw0 hzw
    have hseq_cb : ∀ k : ℕ, seq k ∈ closedBall (0 : ℂ) 1 := fun k ↦ by
      rw [mem_closedBall_zero_iff]
      have hk_le : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      by_cases hw0 : w = 0
      · simp only [seq, hw0, ↓reduceIte]
        rw [Complex.norm_of_nonneg hk_pos.le]
        exact hk_le
      · simp only [seq, hw0, ↓reduceIte, norm_mul]
        rw [Complex.norm_of_nonneg (by linarith)]
        exact (mul_le_of_le_one_left (norm_nonneg w) (by linarith)).trans
          (mem_closedBall_zero_iff.mp hw)
    have hseq_nhdsNE : Tendsto seq atTop (𝓝[≠] w) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Eventually.of_forall hseq_ne⟩
    have hψ_cont : ContinuousAt (fun z ↦ ‖extendDisc ψ z‖) w :=
      continuous_norm.continuousAt.comp
        (((differentiableOn_extendDisc ψ).analyticOnNhd isOpen_ball w hw_ball).continuousAt)
    refine le_of_tendsto (hψ_cont.tendsto.comp hseq_tend) ?_
    filter_upwards [hseq_nhdsNE.eventually hev_ne] with k hk_ne
    exact hle_of_ne (seq k) (hseq_cb k) hk_ne

private lemma eq_blaschkeProduct_on_ball_of_cb {R : ℝ} (hR : 1 < R) {g : HolOpenDisk R}
    {u : Circle} {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ R⁻¹)
    (hcb : ∀ z ∈ closedBall (0 : ℂ) 1, extendDisc g z = blaschkeProduct u A z) :
    ∀ w ∈ ball (0 : ℂ) R, extendDisc g w = blaschkeProduct u A w := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hB_diff : DifferentiableOn ℂ (blaschkeProduct u A) (ball (0 : ℂ) R) := by
    refine (analyticOnNhd_blaschkeProduct u A).differentiableOn.mono fun w hw a ha hmul ↦ ?_
    have hlt : ‖starRingEnd ℂ a * w‖ < 1 := by
      rw [norm_mul, norm_conj]
      calc ‖a‖ * ‖w‖ ≤ R⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right (hAr a ha) (norm_nonneg w)
        _ < R⁻¹ * R := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) (inv_pos.mpr hR0)
        _ = 1 := inv_mul_cancel₀ hR0.ne'
    rw [hmul, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hev : extendDisc g =ᶠ[𝓝 (0 : ℂ)] blaschkeProduct u A := by
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact hcb z (ball_subset_closedBall hz)
  exact eqOn_of_eventuallyEq_ball (differentiableOn_extendDisc g) hB_diff
    (mem_ball_self hR0) hev

private lemma exists_blaschke_psi {R : ℝ} (hR : 1 < R) {f₀ ψ : HolOpenDisk R}
    {K : Set Circle} {φ : K → Circle} (hφ_surj : Surjective φ) (hf₀ : f₀ ≠ 0)
    (hle : ∀ n : ℕ, discSeminorm zero_le_one hR (f₀ * ψ ^ n) ≤ 1)
    (hψK : ∀ ξ : K, extendDisc ψ (ξ.1 : ℂ) = (φ ξ : ℂ)) :
    ∃ (u₂ : Circle) (A₂ : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A₂ ∧ A₂ ≠ 0 ∧
      MapsTo (extendDisc ψ) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      ∀ w ∈ ball (0 : ℂ) R, extendDisc ψ w = blaschkeProduct u₂ A₂ w := by
  have hψ_cb : MapsTo (extendDisc ψ) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
    mapsTo_closedBall_of_mul_pow_le_one hR hf₀ hle
  have hε : 0 < R - 1 := sub_pos.mpr hR
  have hR_eq : 1 + (R - 1) = R := add_sub_cancel 1 R
  have hψ_diff : DifferentiableOn ℂ (extendDisc ψ) (ball (0 : ℂ) (1 + (R - 1))) :=
    hR_eq.symm ▸ differentiableOn_extendDisc ψ
  have hK_inf : K.Infinite := fun hfin ↦ by
    have : Finite K := hfin.to_subtype
    exact infinite_circle_univ (hφ_surj.range_eq ▸ Set.finite_range φ)
  have hX_inf : {ξ ∈ sphere (0 : ℂ) 1 | ‖extendDisc ψ ξ‖ = 1}.Infinite := by
    refine (hK_inf.image Subtype.coe_injective.injOn).mono ?_
    rintro _ ⟨ξ, hξK, rfl⟩
    exact ⟨ξ.2, by rw [hψK ⟨ξ, hξK⟩, Circle.norm_coe]⟩
  have hX_eq : {ξ ∈ sphere (0 : ℂ) 1 | ‖extendDisc ψ ξ‖ = 1} = sphere (0 : ℂ) 1 :=
    (finite_or_eq_sphere_of_differentiableOn_ball hε hψ_diff hψ_cb).resolve_left hX_inf
  have hψ_sph : MapsTo (extendDisc ψ) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := fun ξ hξ ↦ by
    rw [← hX_eq] at hξ; exact mem_sphere_zero_iff_norm.mpr hξ.2
  obtain ⟨u₂, A₂, hA₂_unit, hA₂_rad, -, hB₂_cb⟩ :=
    exists_blaschkeProduct_of_mapsTo_closedBall_of_mapsTo_sphere hε hψ_diff hψ_cb hψ_sph
  rw [hR_eq] at hA₂_rad
  have hψ_all : ∀ w ∈ ball (0 : ℂ) R, extendDisc ψ w = blaschkeProduct u₂ A₂ w :=
    eq_blaschkeProduct_on_ball_of_cb hR hA₂_rad hB₂_cb
  have hA₂_ne : A₂ ≠ 0 := fun hA0 ↦ by
    obtain ⟨ξ₁, hξ₁⟩ := hφ_surj 1
    obtain ⟨ξ₂, hξ₂⟩ := hφ_surj (-1)
    have hv₁ : (φ ξ₁ : ℂ) = (u₂ : ℂ) := by
      rw [← hψK ξ₁, hB₂_cb (ξ₁.1 : ℂ) (sphere_subset_closedBall ξ₁.1.2), hA0, blaschkeProduct_zero]
    have hv₂ : (φ ξ₂ : ℂ) = (u₂ : ℂ) := by
      rw [← hψK ξ₂, hB₂_cb (ξ₂.1 : ℂ) (sphere_subset_closedBall ξ₂.1.2), hA0, blaschkeProduct_zero]
    have h1_neg1 : (1 : ℂ) = -1 := by
      calc (1 : ℂ) = (φ ξ₁ : ℂ) := by rw [hξ₁, Circle.coe_one]
        _ = (u₂ : ℂ) := hv₁
        _ = (φ ξ₂ : ℂ) := hv₂.symm
        _ = -1 := by rw [hξ₂, Circle.coe_neg, Circle.coe_one]
    norm_num at h1_neg1
  exact ⟨u₂, A₂, hA₂_unit, hA₂_ne, hψ_cb, hψ_all⟩

private lemma eq_one_of_norm_one_add_div_two_eq_one {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (h1 : ‖(1 + ζ) / 2‖ = 1) : ζ = 1 := by
  have h2 : ‖1 + ζ‖ = 2 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_eq_one_iff_eq two_ne_zero] at h1
    exact h1
  have hsq4 : ‖1 + ζ‖ ^ 2 = 4 := by rw [h2]; norm_num
  have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 ≤ 1 := by
    have hle : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hle
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq4
  simp only [add_re, one_re, add_im, one_im, zero_add] at hsq4
  have hre_le : ζ.re ≤ 1 := (Complex.re_le_norm ζ).trans hζ
  have hre : ζ.re = 1 := by nlinarith
  have him : ζ.im = 0 := by nlinarith
  exact Complex.ext hre him

private lemma exists_blaschke_f0 {R : ℝ} (hR : 1 < R)
    {S₀ : HolOpenDisk R →L[ℂ] HolOpenDisk R}
    (hS₀ : ∀ g : HolOpenDisk R, discSeminorm zero_le_one hR (S₀ g) = discSeminorm zero_le_one hR g)
    {ψ : HolOpenDisk R} {u₂ : Circle} {A₂ : Multiset ℂ}
    (hA₂_unit : IsUnitDiscBlaschkeZeros A₂) (hA₂_ne : A₂ ≠ 0)
    (hψ_cb : MapsTo (extendDisc ψ) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hψ_all : ∀ w ∈ ball (0 : ℂ) R, extendDisc ψ w = blaschkeProduct u₂ A₂ w)
    (hf1 : S₀ (monom R 1) = S₀ (monom R 0) * ψ) :
    ∃ (u₁ : Circle) (A₁ : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A₁ ∧ (∀ a ∈ A₁, ‖a‖ ≤ R⁻¹) ∧
      ∀ w ∈ ball (0 : ℂ) R, extendDisc (S₀ (monom R 0)) w = blaschkeProduct u₁ A₁ w := by
  let f₀ := S₀ (monom R 0)
  have hf₀_norm : discSeminorm zero_le_one hR f₀ = 1 := by
    rw [hS₀, discSeminorm_monom, pow_zero]
  have hf₀_cb : MapsTo (extendDisc f₀) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
    fun w hw ↦ mem_closedBall_zero_iff.mpr
      ((norm_apply_le_discSeminorm zero_le_one hR f₀ hw).trans hf₀_norm.le)
  have hε : 0 < R - 1 := sub_pos.mpr hR
  have hR_eq : 1 + (R - 1) = R := add_sub_cancel 1 R
  have hf₀_diff : DifferentiableOn ℂ (extendDisc f₀) (ball (0 : ℂ) (1 + (R - 1))) :=
    hR_eq.symm ▸ differentiableOn_extendDisc f₀
  let X₀ : Set ℂ := {ξ ∈ sphere (0 : ℂ) 1 | ‖extendDisc f₀ ξ‖ = 1}
  have hX₀_not_fin : ¬ X₀.Finite := fun hfin ↦ by
    obtain ⟨w₀, hw₀_sph, hw₀_not_img⟩ :=
      (infinite_sphere_one.sdiff (hfin.image (extendDisc ψ))).nonempty
    have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀_sph
    let g : HolOpenDisk R := (1 / 2 : ℂ) • (monom R 0 + (starRingEnd ℂ w₀) • monom R 1)
    have hg_norm : discSeminorm zero_le_one hR g = 1 := by
      refine le_antisymm ?_ ?_
      · rw [discSeminorm_le_iff zero_le_one hR]; intro w hw
        have hwb := closedBall_subset_ball hR hw
        rw [extendDisc_smul, extendDisc_add, extendDisc_monom 0 hwb, extendDisc_smul,
          extendDisc_monom 1 hwb, pow_zero, pow_one, one_div, inv_mul_eq_div, norm_div,
          show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one zero_lt_two]
        calc ‖1 + starRingEnd ℂ w₀ * w‖
            ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w₀ * w‖ := norm_add_le _ _
          _ = 1 + ‖w‖ := by rw [norm_one, norm_mul, norm_conj, hw₀_norm, one_mul]
          _ ≤ 2 := by linarith [mem_closedBall_zero_iff.mp hw]
      · have hw₀_cb : w₀ ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw₀_sph
        have hw₀_b : w₀ ∈ ball (0 : ℂ) R := closedBall_subset_ball hR hw₀_cb
        have hle := norm_apply_le_discSeminorm zero_le_one hR g hw₀_cb
        have hval : extendDisc g w₀ = 1 := by
          rw [extendDisc_smul, extendDisc_add, extendDisc_monom 0 hw₀_b, extendDisc_smul,
            extendDisc_monom 1 hw₀_b, pow_zero, pow_one, Complex.conj_mul', hw₀_norm,
            Complex.ofReal_one, one_pow]
          norm_num
        rwa [hval, norm_one] at hle
    have hSg_norm : discSeminorm zero_le_one hR (S₀ g) = 1 := (hS₀ g).trans hg_norm
    have hSg_eq : S₀ g = (1 / 2 : ℂ) • (f₀ + (starRingEnd ℂ w₀) • (f₀ * ψ)) := by
      simp only [g, map_smul, map_add, hf1]; rfl
    have hSg_lt : ∀ w ∈ closedBall (0 : ℂ) 1, ‖extendDisc (S₀ g) w‖ < 1 := fun w hw ↦ by
      have hwb := closedBall_subset_ball hR hw
      have heval : extendDisc (S₀ g) w =
          extendDisc f₀ w * ((1 + starRingEnd ℂ w₀ * extendDisc ψ w) / 2) := by
        rw [hSg_eq, extendDisc_smul, extendDisc_add, extendDisc_smul, extendDisc_mul]
        ring
      rw [heval, norm_mul]
      have hf_le : ‖extendDisc f₀ w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hf₀_cb hw)
      let ζ := starRingEnd ℂ w₀ * extendDisc ψ w
      have hζ_le : ‖ζ‖ ≤ 1 := by
        rw [norm_mul, norm_conj, hw₀_norm, one_mul]
        exact mem_closedBall_zero_iff.mp (hψ_cb hw)
      have hp_le : ‖(1 + ζ) / 2‖ ≤ 1 := by
        rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one zero_lt_two]
        calc ‖1 + ζ‖ ≤ ‖(1 : ℂ)‖ + ‖ζ‖ := norm_add_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
      have hprod_le : ‖extendDisc f₀ w‖ * ‖(1 + ζ) / 2‖ ≤ 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) hf_le).trans hp_le
      refine lt_of_le_of_ne hprod_le fun heq1 ↦ ?_
      have hf_eq1 : ‖extendDisc f₀ w‖ = 1 := by nlinarith [norm_nonneg (extendDisc f₀ w)]
      have hp_eq1 : ‖(1 + ζ) / 2‖ = 1 := by nlinarith [norm_nonneg ((1 + ζ) / 2)]
      have hζ1 : ζ = 1 := eq_one_of_norm_one_add_div_two_eq_one hζ_le hp_eq1
      have hψw : extendDisc ψ w = w₀ := by
        calc extendDisc ψ w
            = (w₀ * starRingEnd ℂ w₀) * extendDisc ψ w := by
              rw [Complex.mul_conj', hw₀_norm, Complex.ofReal_one, one_pow, one_mul]
          _ = w₀ * ζ := by ring
          _ = w₀ := by rw [hζ1, mul_one]
      have hw_sph : w ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        refine le_antisymm (mem_closedBall_zero_iff.mp hw) ?_
        by_contra hlt; push Not at hlt
        have hlt1 := norm_blaschkeProduct_lt_one u₂ hA₂_unit hA₂_ne (mem_ball_zero_iff.mpr hlt)
        rw [← hψ_all w hwb, hψw, hw₀_norm] at hlt1
        exact lt_irrefl 1 hlt1
      exact hw₀_not_img ⟨w, ⟨hw_sph, hf_eq1⟩, hψw⟩
    have hcont : ContinuousOn (fun w ↦ ‖extendDisc (S₀ g) w‖) (closedBall (0 : ℂ) 1) :=
      ((differentiableOn_extendDisc (S₀ g)).continuousOn.mono
        (closedBall_subset_ball hR)).norm
    obtain ⟨w_max, hw_max, hisMax⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, mem_closedBall_self zero_le_one⟩ hcont
    have hle_max : discSeminorm zero_le_one hR (S₀ g) ≤ ‖extendDisc (S₀ g) w_max‖ :=
      (discSeminorm_le_iff zero_le_one hR (S₀ g)).mpr fun w hw ↦ hisMax hw
    linarith [hSg_lt w_max hw_max]
  have hX₀_eq : X₀ = sphere (0 : ℂ) 1 :=
    (finite_or_eq_sphere_of_differentiableOn_ball hε hf₀_diff hf₀_cb).resolve_left hX₀_not_fin
  have hf₀_sph : MapsTo (extendDisc f₀) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := fun ξ hξ ↦ by
    rw [← hX₀_eq] at hξ; exact mem_sphere_zero_iff_norm.mpr hξ.2
  obtain ⟨u₁, A₁, hA₁_unit, hA₁_rad, -, hB₁_cb⟩ :=
    exists_blaschkeProduct_of_mapsTo_closedBall_of_mapsTo_sphere hε hf₀_diff hf₀_cb hf₀_sph
  rw [hR_eq] at hA₁_rad
  exact ⟨u₁, A₁, hA₁_unit, hA₁_rad, eq_blaschkeProduct_on_ball_of_cb hR hA₁_rad hB₁_cb⟩

private lemma extendDisc_finset_sum_hol {R : ℝ} {ι : Type*} (s : Finset ι) (f : ι → HolOpenDisk R)
    (z : ℂ) : extendDisc (∑ i ∈ s, f i) z = ∑ i ∈ s, extendDisc (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, extendDisc_add, ih]

private lemma tendsto_geom_partial_sum {c : ℂ} (hc : ‖c‖ ≤ 1)
    (hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - c * z ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (c ^ j) • monom 1 j) atTop
      (𝓝 (ofDisc (fun z ↦ (1 - c * z)⁻¹)
        ((differentiable_const (1 : ℂ) |>.sub
          (differentiable_const c |>.mul differentiable_id)).differentiableOn.inv hden))) := by
  let g : HolUnitDisc := ofDisc (fun z ↦ (1 - c * z)⁻¹)
    ((differentiable_const (1 : ℂ) |>.sub
      (differentiable_const c |>.mul differentiable_id)).differentiableOn.inv hden)
  let Q : ℕ → HolUnitDisc := fun N ↦ ∑ j ∈ Finset.range N, (c ^ j) • monom 1 j
  rw [withSeminorms_discExhaustionSeminorm.tendsto_nhds Q g]
  intro k ε hε
  let s : ℝ := discExhaustionRadius k
  have hs0 : 0 ≤ s := discExhaustionRadius_nonneg k
  have hs1 : s < 1 := discExhaustionRadius_lt_one k
  have hbound : ∀ N : ℕ, discExhaustionSeminorm k (Q N - g) ≤ s ^ N / (1 - s) := fun N ↦ by
    rw [discExhaustionSeminorm_apply, discSeminorm_le_iff]; intro z hz
    have hzb := closedBall_subset_ball hs1 hz
    have hzn : ‖z‖ ≤ s := mem_closedBall_zero_iff.mp hz
    have hczn : ‖c * z‖ ≤ s := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans hzn
    have h1cz : 1 - s ≤ ‖1 - c * z‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) (c * z); rw [norm_one] at hsub; linarith
    have hsum_eq : extendDisc (Q N - g) z = -(c * z) ^ N / (1 - c * z) := by
      have hQ_eval : extendDisc (Q N) z = ∑ j ∈ Finset.range N, (c * z) ^ j := by
        dsimp only [Q]; rw [extendDisc_finset_sum_hol]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [extendDisc_smul, extendDisc_monom j hzb, mul_pow]
      have hgeom : (∑ j ∈ Finset.range N, (c * z) ^ j) * (1 - c * z) = 1 - (c * z) ^ N := by
        linear_combination -(geom_sum_mul (c * z) N)
      have h1cz_ne : 1 - c * z ≠ 0 := hden z hzb
      rw [extendDisc_sub, hQ_eval, extendDisc_ofDisc_of_mem _ _ hzb,
        ← mul_inv_cancel_right₀ h1cz_ne (∑ j ∈ Finset.range N, (c * z) ^ j), hgeom]
      field_simp [h1cz_ne]; ring
    rw [hsum_eq, norm_div, norm_neg, norm_pow]
    exact div_le_div₀ (pow_nonneg hs0 N)
      (pow_le_pow_left₀ (norm_nonneg _) hczn N) (sub_pos.mpr hs1) h1cz
  have ht : Tendsto (fun N ↦ discExhaustionSeminorm k (Q N - g)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ apply_nonneg _ _) hbound
      (by simpa [zero_div] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).div_const (1 - s))
  exact (Metric.tendsto_nhds.mp ht ε hε).mono fun N hN ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (apply_nonneg _ _)] using hN

private lemma mapsTo_ball_psi {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {T : HolUnitDisc →L[ℂ] HolUnitDisc}
    {f₀ ψ : HolOpenDisk r⁻¹} (hf₀ : f₀ ≠ 0)
    {u₂ : Circle} {A₂ : Multiset ℂ}
    (hA₂_unit : IsUnitDiscBlaschkeZeros A₂) (hA₂_ne : A₂ ≠ 0)
    (hψ_all : ∀ w ∈ ball (0 : ℂ) r⁻¹, extendDisc ψ w = blaschkeProduct u₂ A₂ w)
    (hT_monom : ∀ (n : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      extendDisc (T (monom 1 n)) z =
        extendDisc f₀ (z / r) * ((r : ℂ) * extendDisc ψ (z / r)) ^ n) :
    MapsTo (extendDisc ψ) (ball (0 : ℂ) r⁻¹) (ball (0 : ℂ) r⁻¹) := by
  have hR : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  intro w₀ hw₀
  by_contra hnot
  rw [mem_ball_zero_iff, not_lt] at hnot
  let δ : ℝ := (r⁻¹ - ‖w₀‖) / 2
  have hw₀_lt : ‖w₀‖ < r⁻¹ := mem_ball_zero_iff.mp hw₀
  have hδ : 0 < δ := half_pos (sub_pos.mpr hw₀_lt)
  have hball_sub : ball w₀ δ ⊆ ball (0 : ℂ) r⁻¹ := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have htri : ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := norm_le_insert' w w₀
    dsimp only [δ] at hw
    linarith
  have hnot_max : ¬ ∀ w ∈ ball w₀ δ, ‖extendDisc ψ w‖ ≤ ‖extendDisc ψ w₀‖ := fun hall ↦ by
    have hisMax : IsMaxOn (norm ∘ extendDisc ψ) (ball w₀ δ) w₀ := hall
    have hconst_δ := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball w₀ δ).isPreconnected isOpen_ball
      ((differentiableOn_extendDisc ψ).mono hball_sub) (mem_ball_self hδ) hisMax
    have hconst_R : EqOn (extendDisc ψ) (fun _ ↦ extendDisc ψ w₀) (ball (0 : ℂ) r⁻¹) :=
      eqOn_of_eventuallyEq_ball (differentiableOn_extendDisc ψ) (differentiableOn_const _)
        hw₀ (hconst_δ.eventuallyEq_of_mem (ball_mem_nhds w₀ hδ))
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hA₂_ne
    have ha_b1 : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hA₂_unit a ha)
    have ha_bR : a ∈ ball (0 : ℂ) r⁻¹ := ball_subset_ball hR.le ha_b1
    have h1_bR : (1 : ℂ) ∈ ball (0 : ℂ) r⁻¹ := by rw [mem_ball_zero_iff, norm_one]; exact hR
    have hψa : extendDisc ψ a = 0 := by
      rw [hψ_all a ha_bR, blaschkeProduct_eq_zero_iff u₂ hA₂_unit ha_b1]; exact ha
    have hψ1 : ‖extendDisc ψ 1‖ = 1 := by
      rw [hψ_all 1 h1_bR]
      exact norm_blaschkeProduct_eq_one u₂ hA₂_unit (by simp)
    have heq01 : extendDisc ψ 1 = extendDisc ψ a := (hconst_R h1_bR).trans (hconst_R ha_bR).symm
    rw [heq01, hψa, norm_zero] at hψ1
    exact zero_ne_one hψ1
  push Not at hnot_max
  obtain ⟨w', hw'_δ, hw'_gt⟩ := hnot_max
  have hw'_R : w' ∈ ball (0 : ℂ) r⁻¹ := hball_sub hw'_δ
  have hw'_gt_R : r⁻¹ < ‖extendDisc ψ w'‖ := hnot.trans_lt hw'_gt
  have hcont_ψ : ContinuousAt (fun w ↦ ‖extendDisc ψ w‖) w' :=
    continuous_norm.continuousAt.comp
      (((differentiableOn_extendDisc ψ).analyticOnNhd isOpen_ball w' hw'_R).continuousAt)
  obtain ⟨η₀, hη₀_pos, hη₀_gt⟩ :=
    Metric.eventually_nhds_iff.mp (hcont_ψ.eventually (lt_mem_nhds hw'_gt_R))
  let η : ℝ := min η₀ ((r⁻¹ - ‖w'‖) / 2)
  have hη : 0 < η := lt_min hη₀_pos (half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hw'_R)))
  have hη_sub : ball w' η ⊆ ball (0 : ℂ) r⁻¹ := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have htri : ‖w‖ ≤ ‖w'‖ + ‖w - w'‖ := norm_le_insert' w w'
    dsimp only [η] at hw
    linarith [min_le_right η₀ ((r⁻¹ - ‖w'‖) / 2)]
  obtain ⟨w₁, hw₁_η, hfw₁_ne⟩ : ∃ w₁ ∈ ball w' η, extendDisc f₀ w₁ ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hev0 : extendDisc f₀ =ᶠ[𝓝 w'] extendDisc (0 : HolOpenDisk r⁻¹) := by
      filter_upwards [ball_mem_nhds w' hη] with w hw
      rw [hall0 w hw, extendDisc_zero]
    exact hf₀ (eq_of_eventuallyEq_ball hw'_R hev0)
  have hw₁_R : w₁ ∈ ball (0 : ℂ) r⁻¹ := hη_sub hw₁_η
  have hw₁_gt_R : r⁻¹ < ‖extendDisc ψ w₁‖ :=
    hη₀_gt ((mem_ball.mp hw₁_η).trans_le (min_le_left _ _))
  let z₁ : ℂ := (r : ℂ) * w₁
  have hz₁ : z₁ ∈ ball (0 : ℂ) 1 := mul_mem_ball_one_of_mem_ball_inv hr0 hw₁_R
  have hz₁_div : z₁ / r = w₁ := mul_div_cancel_left₀ w₁ (Complex.ofReal_ne_zero.mpr hr0.ne')
  have hrψ_gt1 : 1 < ‖(r : ℂ) * extendDisc ψ w₁‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hr0.le]
    calc 1 = r * r⁻¹ := (mul_inv_cancel₀ hr0.ne').symm
      _ < r * ‖extendDisc ψ w₁‖ := mul_lt_mul_of_pos_left hw₁_gt_R hr0
  have hrψ_ne : (r : ℂ) * extendDisc ψ w₁ ≠ 0 :=
    norm_ne_zero_iff.mp (zero_lt_one.trans hrψ_gt1).ne'
  let c : ℂ := ((r : ℂ) * extendDisc ψ w₁)⁻¹
  have hc : ‖c‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ hrψ_gt1.le
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - c * z ≠ 0 := fun z hz heq ↦ by
    have h1 : ‖c * z‖ = 1 := by rw [(sub_eq_zero.mp heq).symm, norm_one]
    have h2 : ‖c * z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans_lt (mem_ball_zero_iff.mp hz)
    linarith
  have hQ_tend := tendsto_geom_partial_sum hc hden
  let Q : ℕ → HolUnitDisc := fun N ↦ ∑ j ∈ Finset.range N, (c ^ j) • monom 1 j
  have hTQ_tend := ((continuous_extendDisc_eval hz₁).comp T.continuous).tendsto _ |>.comp hQ_tend
  have hTQ_eval : ∀ N : ℕ, extendDisc (T (Q N)) z₁ = (N : ℂ) * extendDisc f₀ w₁ := fun N ↦ by
    have hsum : T (Q N) = ∑ j ∈ Finset.range N, (c ^ j) • T (monom 1 j) := by
      dsimp only [Q]; rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul T (c ^ j) (monom 1 j)
    rw [hsum, extendDisc_finset_sum_hol]
    have hterm : ∀ j ∈ Finset.range N,
        extendDisc ((c ^ j) • T (monom 1 j)) z₁ = extendDisc f₀ w₁ := fun j _ ↦ by
      rw [extendDisc_smul, hT_monom j hz₁, hz₁_div]
      calc c ^ j * (extendDisc f₀ w₁ * ((r : ℂ) * extendDisc ψ w₁) ^ j)
          = extendDisc f₀ w₁ * (c * ((r : ℂ) * extendDisc ψ w₁)) ^ j := by rw [mul_pow]; ring
        _ = extendDisc f₀ w₁ := by rw [inv_mul_cancel₀ hrψ_ne, one_pow, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdiff := ((hTQ_tend.congr hTQ_eval).comp (tendsto_add_atTop_nat 1)).sub
    (hTQ_tend.congr hTQ_eval)
  have hconst_f₀ : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * extendDisc f₀ w₁ -
      (n : ℂ) * extendDisc f₀ w₁) = fun _ ↦ extendDisc f₀ w₁ := by
    funext n; push_cast; ring
  simp only [Function.comp_def, sub_self] at hdiff
  rw [hconst_f₀] at hdiff
  exact hfw₁_ne (tendsto_nhds_unique tendsto_const_nhds hdiff)

/-- **Single-seminorm linear isometry classification**: for fixed
`0 < r < 1`, every continuous `ℂ`-linear operator `T : HolUnitDisc →L[ℂ] HolUnitDisc` preserving
`discSeminorm hr0.le hr1` is given by `(T f)(z) = B_{u, A}(z / r) * f(β * z)` on `B(0, 1)` for some
`u, β : Circle` and finite multiset `A` with `Complex.IsUnitDiscBlaschkeZeros A` and
`∀ a ∈ A, ‖a‖ ≤ r`. -/
theorem eq_blaschke_weightedComp_of_preserves_one_discSeminorm {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (T : HolUnitDisc →L[ℂ] HolUnitDisc)
    (hT : ∀ f : HolUnitDisc, discSeminorm hr0.le hr1 (T f) = discSeminorm hr0.le hr1 f) :
    ∃ (u : Circle) (A : Multiset ℂ) (β : Circle),
      Complex.IsUnitDiscBlaschkeZeros A ∧ (∀ a ∈ A, ‖a‖ ≤ r) ∧
        ∀ (f : HolUnitDisc) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
          extendDisc (T f) z =
            Complex.blaschkeProduct u A (z / r) * extendDisc f ((β : ℂ) * z) := by
  let R := r⁻¹
  have hR : 1 < R := (one_lt_inv₀ hr0).mpr hr1
  have hR_inv : R⁻¹ = r := inv_inv r
  let U := dilateOpenDiskEquiv hr0
  let S₀ : HolOpenDisk R →L[ℂ] HolOpenDisk R :=
    (U : HolUnitDisc →L[ℂ] HolOpenDisk R).comp
      (T.comp (U.symm : HolOpenDisk R →L[ℂ] HolUnitDisc))
  have hS₀ : ∀ g : HolOpenDisk R,
      discSeminorm zero_le_one hR (S₀ g) = discSeminorm zero_le_one hR g := fun g ↦ by
    change discSeminorm zero_le_one hR (U (T (U.symm g))) = discSeminorm zero_le_one hR g
    rw [discSeminorm_dilateOpenDiskEquiv hr0 hr1, hT (U.symm g),
      ← discSeminorm_dilateOpenDiskEquiv hr0 hr1 (U.symm g), U.apply_symm_apply]
  let e := (toDiskAlgebraAlgHom hR).toLinearMap
  let f_lin := e.comp S₀.toLinearMap
  have h_dense : DenseRange e := denseRange_toDiskAlgebraAlgHom hR
  have h_norm : ∀ g : HolOpenDisk R, ‖f_lin g‖ = ‖e g‖ := fun g ↦ by
    change ‖toDiskAlgebraAlgHom hR (S₀ g)‖ = ‖toDiskAlgebraAlgHom hR g‖
    rw [norm_toDiskAlgebraAlgHom hR, norm_toDiskAlgebraAlgHom hR, hS₀ g]
  let S : DiskAlgebra →ₗᵢ[ℂ] DiskAlgebra := f_lin.extendOfIsometry h_dense h_norm
  have hS_eq : ∀ g : HolOpenDisk R,
      S (toDiskAlgebraAlgHom hR g) = toDiskAlgebraAlgHom hR (S₀ g) :=
    fun g ↦ f_lin.extendOfIsometry_eq h_dense h_norm g
  obtain ⟨K, ρ, φ, -, -, -, hφ_surj, hrep⟩ := diskAlgebra_linearIsometry_boundary_rep S
  have hmon_rep : ∀ (n : ℕ) (ξ : K),
      (ρ ξ : ℂ) * extendDisc (S₀ (monom R n)) (ξ.1 : ℂ) = (φ ξ : ℂ) ^ n := fun n ξ ↦ by
    have h := hrep (toDiskAlgebraAlgHom hR (monom R n)) ξ
    rw [hS_eq, coe_toDiskAlgebraAlgHom_apply, coe_toDiskAlgebraAlgHom_apply,
      extendDisc_monom n (closedBall_subset_ball hR
        (mem_closedBall_zero_iff.mpr (Circle.norm_coe (φ ξ)).le))] at h
    exact h
  obtain ⟨ψ, hf₀_ne, hfn_eq, hψK⟩ := exists_quotient_pow_of_boundary_rep hR hφ_surj hmon_rep
  have hpow_le : ∀ n : ℕ, discSeminorm zero_le_one hR (S₀ (monom R 0) * ψ ^ n) ≤ 1 := fun n ↦ by
    rw [← hfn_eq n, hS₀, discSeminorm_monom, one_pow]
  obtain ⟨u₂, A₂, hA₂_unit, hA₂_ne, hψ_cb, hψ_all⟩ :=
    exists_blaschke_psi hR hφ_surj hf₀_ne hpow_le hψK
  have hf1_eq : S₀ (monom R 1) = S₀ (monom R 0) * ψ := by
    simpa using hfn_eq 1
  obtain ⟨u₁, A₁, hA₁_unit, hA₁_rad, hf₀_all⟩ :=
    exists_blaschke_f0 hR hS₀ hA₂_unit hA₂_ne hψ_cb hψ_all hf1_eq
  rw [hR_inv] at hA₁_rad
  have hU_monom : ∀ n : ℕ, U (monom 1 n) = ((r : ℂ) ^ n) • monom R n := fun n ↦
    HolOpenDisk.ext_ball fun w hw ↦ by
      rw [extendDisc_dilateOpenDiskEquiv hr0 _ hw,
        extendDisc_monom n (mul_mem_ball_one_of_mem_ball_inv hr0 hw),
        extendDisc_smul, extendDisc_monom n hw, mul_pow]
  have hT_monom : ∀ (n : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      extendDisc (T (monom 1 n)) z =
        extendDisc (S₀ (monom R 0)) (z / r) * ((r : ℂ) * extendDisc ψ (z / r)) ^ n :=
    fun n z hz ↦ by
      have hzw : z / r ∈ ball (0 : ℂ) R := div_mem_ball_inv_of_mem_ball_one hr0 hz
      have hTU : T (monom 1 n) = U.symm (S₀ (U (monom 1 n))) := by
        change T (monom 1 n) = U.symm (U (T (U.symm (U (monom 1 n)))))
        rw [U.symm_apply_apply, U.symm_apply_apply]
      rw [hTU, hU_monom n, map_smul, map_smul, extendDisc_smul,
        extendDisc_dilateOpenDiskEquiv_symm hr0 _ hz, hfn_eq n, extendDisc_mul,
        extendDisc_pow _ n hzw, mul_pow]
      ring
  have hψ_maps : MapsTo (extendDisc ψ) (ball (0 : ℂ) R) (ball (0 : ℂ) R) :=
    mapsTo_ball_psi hr0 hr1 hf₀_ne hA₂_unit hA₂_ne hψ_all hT_monom
  have hψ_img : extendDisc ψ '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1 := by
    refine Subset.antisymm hψ_cb.image_subset ?_
    intro w hw
    obtain ⟨z, hz, rfl⟩ := surjOn_blaschkeProduct_closedBall u₂ hA₂_unit hA₂_ne hw
    exact ⟨z, hz, hψ_all z (closedBall_subset_ball hR hz)⟩
  have hε : 0 < R - 1 := sub_pos.mpr hR
  have hR_eq : 1 + (R - 1) = R := add_sub_cancel 1 R
  obtain ⟨β, hβ⟩ := eq_circle_mul_of_mapsTo_dilated_ball hε
    (hR_eq.symm ▸ differentiableOn_extendDisc ψ) hψ_img (hR_eq.symm ▸ hψ_maps)
  rw [hR_eq] at hβ
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hT_monom_β : ∀ (n : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      extendDisc (T (monom 1 n)) z =
        blaschkeProduct u₁ A₁ (z / r) * ((β : ℂ) * z) ^ n := fun n z hz ↦ by
    have hzw : z / r ∈ ball (0 : ℂ) R := div_mem_ball_inv_of_mem_ball_one hr0 hz
    rw [hT_monom n hz, hf₀_all (z / r) hzw, hβ (z / r) hzw]
    congr 1
    have hmul : (r : ℂ) * ((β : ℂ) * (z / r)) = (β : ℂ) * z := by
      calc (r : ℂ) * ((β : ℂ) * (z / r)) = (β : ℂ) * ((r : ℂ) * (z / r)) := by ring
        _ = (β : ℂ) * z := by rw [mul_div_cancel₀ _ hr_ne]
    rw [hmul]
  refine ⟨u₁, A₁, β, hA₁_unit, hA₁_rad, fun f z hz ↦ ?_⟩
  let P : ℕ → HolUnitDisc := fun N ↦ ProbabilityTheory.taylorPartialSum N f
  have hP_eq : ∀ N : ℕ, P N =
      ∑ j ∈ Finset.range N, (ProbabilityTheory.taylorCoeff j f) • monom 1 j := fun N ↦
    HolOpenDisk.ext_ball fun w hw ↦ by
      have he := ProbabilityTheory.extend_taylorPartialSum_of_mem N f
        (show w ∈ ProbabilityTheory.openDisk 1 from hw)
      dsimp only [P]
      rw [extendDisc_def, he, extendDisc_finset_sum_hol]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [extendDisc_smul, extendDisc_monom j hw]
  have hP_tend : Tendsto P atTop (𝓝 f) := ProbabilityTheory.tendsto_taylorPartialSum f
  have hβz : (β : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.mp hz
  have h1 := ((continuous_extendDisc_eval hz).comp T.continuous).tendsto f |>.comp hP_tend
  have h2 :=
    (((continuous_const (y := blaschkeProduct u₁ A₁ (z / r))).mul
      (continuous_extendDisc_eval hβz)).tendsto f).comp hP_tend
  have heq_seq : ∀ N : ℕ, extendDisc (T (P N)) z =
      blaschkeProduct u₁ A₁ (z / r) * extendDisc (P N) ((β : ℂ) * z) := fun N ↦ by
    have hTP : T (P N) =
        ∑ j ∈ Finset.range N, (ProbabilityTheory.taylorCoeff j f) • T (monom 1 j) := by
      rw [hP_eq N, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul T _ _
    have he := ProbabilityTheory.extend_taylorPartialSum_of_mem N f
      (show (β : ℂ) * z ∈ ProbabilityTheory.openDisk 1 from hβz)
    dsimp only [P]
    rw [hTP, extendDisc_finset_sum_hol, extendDisc_def, he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [extendDisc_smul, hT_monom_β j hz]
    ring
  exact tendsto_nhds_unique (h1.congr heq_seq) h2

/-! ### 4. Converse, Equivalence, and Concrete Single-Seminorm Witness -/

/-- When `0 < r` and `∀ a ∈ A, ‖a‖ ≤ r`, the rescaled finite Blaschke product
`z ↦ blaschkeProduct u A (z / r)` is holomorphic on `B(0, 1)`. -/
theorem differentiableOn_blaschkeProduct_div {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) :
    DifferentiableOn ℂ (fun z : ℂ ↦ blaschkeProduct u A (z / r)) (ball (0 : ℂ) 1) := by
  have hopen : MapsTo (fun z : ℂ ↦ z / r) (ball (0 : ℂ) 1)
      {w : ℂ | ∀ a ∈ A, starRingEnd ℂ a * w ≠ 1} := fun z hz a ha hmul ↦ by
    have hlt : ‖starRingEnd ℂ a * (z / r)‖ < 1 := by
      rw [norm_mul, norm_conj, norm_div, Complex.norm_of_nonneg hr0.le]
      calc ‖a‖ * (‖z‖ / r) ≤ r * (‖z‖ / r) :=
            mul_le_mul_of_nonneg_right (hAr a ha) (div_nonneg (norm_nonneg z) hr0.le)
        _ = ‖z‖ := mul_div_cancel₀ _ hr0.ne'
        _ < 1 := mem_ball_zero_iff.mp hz
    rw [hmul, norm_one] at hlt
    exact lt_irrefl 1 hlt
  exact (analyticOnNhd_blaschkeProduct u A).differentiableOn.comp
    (differentiable_id.div_const (r : ℂ)).differentiableOn hopen

/-- The rescaled finite Blaschke product `z ↦ blaschkeProduct u A (z / r)` bundled in `HolUnitDisc`
when `0 < r` and `∀ a ∈ A, ‖a‖ ≤ r`. -/
noncomputable def blaschkeDilatedHol {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) : HolUnitDisc :=
  ofDisc (fun z ↦ blaschkeProduct u A (z / r)) (differentiableOn_blaschkeProduct_div hr0 u hAr)

theorem blaschkeDilatedHol_def {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) :
    blaschkeDilatedHol hr0 u hAr =
      ofDisc (fun z ↦ blaschkeProduct u A (z / r))
        (differentiableOn_blaschkeProduct_div hr0 u hAr) := rfl

@[simp, grind =]
theorem extendDisc_blaschkeDilatedHol {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    extendDisc (blaschkeDilatedHol hr0 u hAr) z = blaschkeProduct u A (z / r) :=
  extendDisc_ofDisc_of_mem _ _ hz

/-- The single-seminorm isometric weighted composition operator
`f ↦ (z ↦ blaschkeProduct u A (z / r) * f(β * z))` on `HolUnitDisc`. -/
noncomputable def blaschkeWeightedCompOp {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) :
    HolUnitDisc →L[ℂ] HolUnitDisc :=
  weightedCompOp (blaschkeDilatedHol hr0 u hAr) ((β : ℂ) • monom 1 1) (mapsTo_rot β)

theorem blaschkeWeightedCompOp_def {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) :
    blaschkeWeightedCompOp hr0 u hAr β =
      weightedCompOp (blaschkeDilatedHol hr0 u hAr) ((β : ℂ) • monom 1 1) (mapsTo_rot β) := rfl

@[simp, grind =]
theorem blaschkeWeightedCompOp_apply {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) (f : HolUnitDisc)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    extendDisc (blaschkeWeightedCompOp hr0 u hAr β f) z =
      blaschkeProduct u A (z / r) * extendDisc f ((β : ℂ) * z) := by
  rw [blaschkeWeightedCompOp_def, weightedCompOp_apply,
    extendDisc_blaschkeDilatedHol hr0 u hAr hz, extendDisc_smul, extendDisc_monom 1 hz, pow_one]

@[simp]
theorem blaschkeWeightedCompOp_zero_multiset {r : ℝ} (hr0 : 0 < r) (u : Circle)
    (hAr : ∀ a ∈ (0 : Multiset ℂ), ‖a‖ ≤ r) (β : Circle) :
    blaschkeWeightedCompOp hr0 u hAr β = rotIsoOp u β :=
  ContinuousLinearMap.ext fun f ↦ HolOpenDisk.ext_ball fun z hz ↦ by
    rw [blaschkeWeightedCompOp_apply hr0 u hAr β f hz, blaschkeProduct_zero, rotIsoOp_apply]

/-- **Converse to `\label{Thm - 1 semi-norme}`**: when `0 < r < 1`,
`Complex.IsUnitDiscBlaschkeZeros A`, and `∀ a ∈ A, ‖a‖ ≤ r`, `blaschkeWeightedCompOp hr0 u hAr β`
preserves `discSeminorm hr0.le hr1`. -/
theorem preserves_one_discSeminorm_of_blaschke_weightedComp {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hAr : ∀ a ∈ A, ‖a‖ ≤ r)
    (β : Circle) (f : HolUnitDisc) :
    discSeminorm hr0.le hr1 (blaschkeWeightedCompOp hr0 u hAr β f) =
      discSeminorm hr0.le hr1 f := by
  let W := blaschkeWeightedCompOp hr0 u hAr β
  refine le_antisymm ?_ ?_
  · rw [discSeminorm_le_iff hr0.le hr1]; intro z hz
    have hzb : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz
    rw [blaschkeWeightedCompOp_apply hr0 u hAr β f hzb, norm_mul]
    have hz_div : ‖z / r‖ ≤ 1 := by
      rw [norm_div, Complex.norm_of_nonneg hr0.le]
      exact (div_le_one hr0).mpr (mem_closedBall_zero_iff.mp hz)
    have hB_le : ‖blaschkeProduct u A (z / r)‖ ≤ 1 := by
      rcases hz_div.eq_or_lt with h1 | hlt
      · exact (norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr h1)).le
      · exact norm_blaschkeProduct_le_one u hA (mem_ball_zero_iff.mpr hlt)
    have hβz_cb : (β : ℂ) * z ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.mp hz
    calc ‖blaschkeProduct u A (z / r)‖ * ‖extendDisc f ((β : ℂ) * z)‖
        ≤ 1 * discSeminorm hr0.le hr1 f :=
          mul_le_mul hB_le (norm_apply_le_discSeminorm hr0.le hr1 f hβz_cb)
            (norm_nonneg _) zero_le_one
      _ = discSeminorm hr0.le hr1 f := one_mul _
  · rw [discSeminorm_le_iff hr0.le hr1]; intro w hw
    have hcl_sub : closure (ball (0 : ℂ) r) ⊆ ball (0 : ℂ) 1 := by
      rw [closure_ball 0 hr0.ne']; exact closedBall_subset_ball hr1
    have hdiff : DiffContOnCl ℂ (extendDisc f) (ball (0 : ℂ) r) :=
      ((differentiableOn_extendDisc f).mono hcl_sub).diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff (fun ξ hξ ↦ ?_)
      (by rw [closure_ball 0 hr0.ne']; exact hw)
    rw [frontier_ball 0 hr0.ne'] at hξ
    let z : ℂ := ((β⁻¹ : Circle) : ℂ) * ξ
    have hz_sph : z ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, one_mul]
      exact mem_sphere_zero_iff_norm.mp hξ
    have hz_cb : z ∈ closedBall (0 : ℂ) r := sphere_subset_closedBall hz_sph
    have hz_b1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz_cb
    have hz_div_sph : z / r ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.mp hz_sph,
        Complex.norm_of_nonneg hr0.le, div_self hr0.ne']
    have hβz_eq : (β : ℂ) * z = ξ := by
      dsimp only [z]
      rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
    have hnorm_eq : ‖extendDisc (W f) z‖ = ‖extendDisc f ξ‖ := by
      rw [blaschkeWeightedCompOp_apply hr0 u hAr β f hz_b1, hβz_eq, norm_mul,
        norm_blaschkeProduct_eq_one u hA hz_div_sph, one_mul]
    rw [← hnorm_eq]
    exact norm_apply_le_discSeminorm hr0.le hr1 (W f) hz_cb

/-- **Two-way single-seminorm isometry characterization**: for
`0 < r < 1`, `T : HolUnitDisc →L[ℂ] HolUnitDisc` preserves `discSeminorm hr0.le hr1` if and only if
`T = blaschkeWeightedCompOp hr0 u hAr β` for some `u, β : Circle` and finite multiset `A` with
`Complex.IsUnitDiscBlaschkeZeros A` and `∀ a ∈ A, ‖a‖ ≤ r`. -/
theorem preserves_one_discSeminorm_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (T : HolUnitDisc →L[ℂ] HolUnitDisc) :
    (∀ f : HolUnitDisc, discSeminorm hr0.le hr1 (T f) = discSeminorm hr0.le hr1 f) ↔
      ∃ (u : Circle) (A : Multiset ℂ) (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle),
        Complex.IsUnitDiscBlaschkeZeros A ∧ T = blaschkeWeightedCompOp hr0 u hAr β := by
  constructor
  · intro hT
    obtain ⟨u, A, β, hA, hAr, heq⟩ :=
      eq_blaschke_weightedComp_of_preserves_one_discSeminorm hr0 hr1 T hT
    refine ⟨u, A, hAr, β, hA, ContinuousLinearMap.ext fun f ↦ HolOpenDisk.ext_ball fun z hz ↦ ?_⟩
    rw [heq f hz, blaschkeWeightedCompOp_apply hr0 u hAr β f hz]
  · rintro ⟨u, A, hAr, β, hA, rfl⟩ f
    exact preserves_one_discSeminorm_of_blaschke_weightedComp hr0 hr1 u hA hAr β f

/-- **Concrete single-seminorm separation witness**: at `r = 1 / 2`, `u = 1`, `A = {1 / 2}`, and
`β = i`, `blaschkeWeightedCompOp` satisfies all hypotheses of
`eq_blaschke_weightedComp_of_preserves_one_discSeminorm` and preserves `discSeminorm` at
`r = 1 / 2`, yet fails to preserve `discSeminorm` at `s = 3 / 4` (strictly separating
single-seminorm isometries from two-seminorm / Fréchet isometries). -/
theorem preserves_half_not_threeQuarters_blaschkeWeightedCompOp :
    let hr0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hr1 : (1 / 2 : ℝ) < 1 := by norm_num
    let hs0 : (0 : ℝ) ≤ 3 / 4 := by norm_num
    let hs1 : (3 / 4 : ℝ) < 1 := by norm_num
    let hAr : ∀ a ∈ ({(1 / 2 : ℂ)} : Multiset ℂ), ‖a‖ ≤ 1 / 2 := by
      intro a ha
      rw [Multiset.mem_singleton.mp ha]
      norm_num
    let βI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr norm_I⟩
    let W : HolUnitDisc →L[ℂ] HolUnitDisc := blaschkeWeightedCompOp hr0 1 hAr βI
    Complex.IsUnitDiscBlaschkeZeros ({(1 / 2 : ℂ)} : Multiset ℂ) ∧
      (∀ f : HolUnitDisc, discSeminorm hr0.le hr1 (W f) = discSeminorm hr0.le hr1 f) ∧
      discSeminorm hs0 hs1 (W 1) ≠ discSeminorm hs0 hs1 1 ∧
      ¬ IsHolIsometry W := by
  intro hr0 hr1 hs0 hs1 hAr βI W
  have hA : Complex.IsUnitDiscBlaschkeZeros ({(1 / 2 : ℂ)} : Multiset ℂ) := by
    rw [isUnitDiscBlaschkeZeros_singleton]
    norm_num
  have hpres : ∀ f : HolUnitDisc, discSeminorm hr0.le hr1 (W f) = discSeminorm hr0.le hr1 f :=
    preserves_one_discSeminorm_of_blaschke_weightedComp hr0 hr1 1 hA hAr βI
  have hnot_34 : discSeminorm hs0 hs1 (W 1) ≠ discSeminorm hs0 hs1 1 := by
    rw [discSeminorm_one]
    intro heq
    have hz_cb : (3 / 4 : ℂ) ∈ closedBall (0 : ℂ) (3 / 4) := by
      rw [mem_closedBall_zero_iff]; norm_num
    have hz_b1 : (3 / 4 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have hβz_b1 : (βI : ℂ) * (3 / 4 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]; norm_num
    have hle := norm_apply_le_discSeminorm hs0 hs1 (W 1) hz_cb
    have hval : extendDisc (W 1) (3 / 4 : ℂ) = 4 := by
      rw [blaschkeWeightedCompOp_apply hr0 1 hAr βI 1 hz_b1, extendDisc_one hβz_b1, mul_one,
        blaschkeProduct_singleton, blaschkeFactor_def, Circle.coe_one, one_mul, map_div₀,
        map_one, map_ofNat]
      push_cast
      norm_num
    rw [hval, heq] at hle
    norm_num at hle
  refine ⟨hA, hpres, hnot_34, fun hiso ↦ hnot_34 ?_⟩
  let k₄ : ℕ+ := ⟨4, by omega⟩
  have hk := (isHolIsometry_iff W).mp hiso 1 k₄
  rw [discExhaustionSeminorm_def] at hk
  have hrad : discExhaustionRadius k₄ = 3 / 4 := by
    rw [discExhaustionRadius_def]; dsimp only [k₄]; norm_num
  have hcong : ∀ g : HolUnitDisc,
      discSeminorm (discExhaustionRadius_nonneg k₄) (discExhaustionRadius_lt_one k₄) g =
      discSeminorm hs0 hs1 g := fun g ↦ by
    rw [discSeminorm_eq_supNormClosedBall, discSeminorm_eq_supNormClosedBall, hrad]
  rwa [← hcong (W 1), ← hcong 1]

end Papers.arxiv_2402_14671

end
