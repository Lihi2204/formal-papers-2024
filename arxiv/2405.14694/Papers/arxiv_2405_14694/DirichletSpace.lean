module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee A. Joshi, Vinayak M. Sholapurkar,
   "Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak
   spaces", arXiv:2405.14694v1, https://arxiv.org/abs/2405.14694v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2405_14694.LocalDirichlet

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

/-!
# Weighted Dirichlet Hilbert Spaces $D(\mu)$

Formalizes the measurability of local Dirichlet quotients and evaluations on the closed unit disk
$\overline{\mathbb{D}}$ and constructs the weighted Dirichlet Hilbert space $D(\mu)$ for a finite
positive Borel measure $\mu$ supported on $\overline{\mathbb{D}}$, together with its inner product,
norm, monomials, Szegő reproducing kernels, and Riesz point-evaluation kernels, following Section 1
of Joshi and Sholapurkar (`arXiv:2405.14694`).

## Main declarations

* `Papers.«arxiv-2405.14694».IsInDirichletSpace`: membership predicate
  $\int D_\zeta(f)\,d\mu(\zeta) < \infty$ for $f \in H^2(\mathbb{T})$.
* `Papers.«arxiv-2405.14694».DirichletMeasureSpace`: the weighted Dirichlet Hilbert space
  $D(\mu)$ with norm $\|f\|_{D(\mu)}^2 = \|f\|_{H^2}^2 + \int D_\zeta(f)\,d\mu(\zeta)$.
* `Papers.«arxiv-2405.14694».dirichletCoeHardy`: contractive inclusion $D(\mu) \hookrightarrow H^2$.
* `Papers.«arxiv-2405.14694».inner_dirichletMeasureSpace_eq`,
  `Papers.«arxiv-2405.14694».norm_dirichletMeasureSpace_sq`: inner product and squared norm
  formulas on $D(\mu)$.
* `Papers.«arxiv-2405.14694».dirichletMonomial`,
  `Papers.«arxiv-2405.14694».dirichletReproducingKernel`,
  `Papers.«arxiv-2405.14694».dirichletEvalCLM`,
  `Papers.«arxiv-2405.14694».dirichletPointKernel`: monomials $z^n$, Szegő kernels $k_w$, and
  point-evaluation reproducing kernels $\kappa_\zeta$ in $D(\mu)$.

## Source correspondence

* `CH_operators_and_deBR_spaces.tex` (Section 1, lines 222–224):
  - Weighted Dirichlet space $D(\mu)$: `IsInDirichletSpace`, `DirichletMeasureSpace`,
    `inner_dirichletMeasureSpace_eq`, `norm_dirichletMeasureSpace_sq`.
* `CH_operators_and_deBR_spaces.tex` (Section 2, line 355):
  - Bounded point evaluations and reproducing kernels $\kappa_\zeta$: `dirichletEvalCLM`,
    `dirichletPointKernel`, `inner_dirichletPointKernel`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_14694

section DirichletMeasurability

private abbrev shiftSub (ζ : ℂ) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.hardyShift - ζ • ContinuousLinearMap.id ℂ TauCeti.HardySpace

private lemma shiftSub_apply (ζ : ℂ) (g : TauCeti.HardySpace) :
    shiftSub ζ g = TauCeti.hardyShift g - ζ • g :=
  rfl

private lemma hardyBasis_repr_shiftSub_zero (ζ : ℂ) (g : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr (shiftSub ζ g) 0 = -ζ * TauCeti.hardyBasis.repr g 0 := by
  rw [shiftSub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, HilbertBasis.repr_apply_apply,
    ← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr, TauCeti.coe_hardyShift_apply,
    TauCeti.fourierCoeff_fourierLp_smul, TauCeti.HardySpace.fourierCoeff_eq_zero g (by omega),
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hardyBasis_repr_shiftSub_succ (ζ : ℂ) (g : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr (shiftSub ζ g) (k + 1) =
      TauCeti.hardyBasis.repr g k - ζ * TauCeti.hardyBasis.repr g (k + 1) := by
  rw [shiftSub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, TauCeti.hardyBasis_repr,
    TauCeti.coe_hardyShift_apply, TauCeti.fourierCoeff_fourierLp_smul,
    show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, ← TauCeti.hardyBasis_repr,
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

private lemma continuousOn_dirichletQuotient_ball (f : TauCeti.HardySpace) :
    ContinuousOn (fun ζ : ℂ ↦ dirichletQuotient ζ f) (Metric.ball (0 : ℂ) 1) := by
  rw [Metric.continuousOn_iff]
  intro ζ₀ hζ₀ ε hε
  have hζ₀_norm : ‖ζ₀‖ < 1 := mem_ball_zero_iff.mp hζ₀
  have hpos : 0 < (1 - ‖ζ₀‖) / 2 := by linarith
  let q₀ := dirichletQuotient ζ₀ f
  have hcont_f : ContinuousAt f.diskFunction ζ₀ :=
    (f.analyticOnNhd_diskFunction ζ₀ hζ₀).continuousAt
  obtain ⟨δ₂, hδ₂, hdisk⟩ := Metric.continuousAt_iff.mp hcont_f
    (ε * ((1 - ‖ζ₀‖) / 2) / 2) (by positivity)
  let δ₃ : ℝ := ε * ((1 - ‖ζ₀‖) / 2) / (2 * (‖q₀‖ + 1))
  refine ⟨min ((1 - ‖ζ₀‖) / 2) (min δ₂ δ₃),
    lt_min hpos (lt_min hδ₂ (by positivity)), fun ζ _ hdist_orig ↦ ?_⟩
  have hdist : ‖ζ - ζ₀‖ < min ((1 - ‖ζ₀‖) / 2) (min δ₂ δ₃) := by
    rwa [← Complex.dist_eq]
  have hd_half : ‖ζ - ζ₀‖ < (1 - ‖ζ₀‖) / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hζ_norm : ‖ζ‖ < 1 := by
    have htri : ‖ζ‖ ≤ ‖ζ₀‖ + ‖ζ - ζ₀‖ := by simpa [add_sub_cancel] using norm_add_le ζ₀ (ζ - ζ₀)
    linarith
  have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hζ_norm
  let q := dirichletQuotient ζ f
  have hq₀ := dirichletEval_spec (hasLocalDirichlet_of_mem_ball hζ₀ f)
  have hq := dirichletEval_spec (hasLocalDirichlet_of_mem_ball hζ_ball f)
  rw [dirichletEval_of_mem_ball hζ₀ f] at hq₀
  rw [dirichletEval_of_mem_ball hζ_ball f] at hq
  have hdiff : shiftSub ζ (q - q₀) =
      (f.diskFunction ζ₀ - f.diskFunction ζ) • TauCeti.hardyBasis 0 + (ζ - ζ₀) • q₀ := by
    rw [map_sub, shiftSub_apply, shiftSub_apply]
    have hq' : f = f.diskFunction ζ • TauCeti.hardyBasis 0 + (TauCeti.hardyShift q - ζ • q) := hq
    have hq₀' : f = f.diskFunction ζ₀ • TauCeti.hardyBasis 0 +
        (TauCeti.hardyShift q₀ - ζ₀ • q₀) := hq₀
    have hsub := sub_eq_zero.mpr (hq'.symm.trans hq₀')
    calc (TauCeti.hardyShift q - ζ • q) - (TauCeti.hardyShift q₀ - ζ • q₀)
        = (f.diskFunction ζ • TauCeti.hardyBasis 0 + (TauCeti.hardyShift q - ζ • q) -
            (f.diskFunction ζ₀ • TauCeti.hardyBasis 0 + (TauCeti.hardyShift q₀ - ζ₀ • q₀))) +
            ((f.diskFunction ζ₀ - f.diskFunction ζ) • TauCeti.hardyBasis 0 +
              (ζ - ζ₀) • q₀) := by module
      _ = (f.diskFunction ζ₀ - f.diskFunction ζ) • TauCeti.hardyBasis 0 +
            (ζ - ζ₀) • q₀ := by rw [hsub, zero_add]
  have h1mζ : (1 - ‖ζ₀‖) / 2 ≤ 1 - ‖ζ‖ := by
    have htri : ‖ζ‖ ≤ ‖ζ₀‖ + ‖ζ - ζ₀‖ := by simpa [add_sub_cancel] using norm_add_le ζ₀ (ζ - ζ₀)
    linarith
  have hlower : ((1 - ‖ζ₀‖) / 2) * ‖q - q₀‖ ≤ ‖shiftSub ζ (q - q₀)‖ := by
    rw [shiftSub_apply]
    have htri := norm_sub_norm_le (TauCeti.hardyShift (q - q₀)) (ζ • (q - q₀))
    rw [TauCeti.norm_hardyShift_apply, norm_smul] at htri
    nlinarith [norm_nonneg (q - q₀)]
  have hupper : ‖shiftSub ζ (q - q₀)‖ ≤
      ‖f.diskFunction ζ₀ - f.diskFunction ζ‖ + ‖ζ - ζ₀‖ * ‖q₀‖ := by
    rw [hdiff]
    calc ‖(f.diskFunction ζ₀ - f.diskFunction ζ) • TauCeti.hardyBasis 0 + (ζ - ζ₀) • q₀‖
        ≤ ‖(f.diskFunction ζ₀ - f.diskFunction ζ) • TauCeti.hardyBasis 0‖ + ‖(ζ - ζ₀) • q₀‖ :=
          norm_add_le _ _
      _ = ‖f.diskFunction ζ₀ - f.diskFunction ζ‖ + ‖ζ - ζ₀‖ * ‖q₀‖ := by
          rw [norm_smul, norm_smul, TauCeti.hardyBasis.orthonormal.1 0, mul_one]
  have hd1 : ‖f.diskFunction ζ₀ - f.diskFunction ζ‖ < ε * ((1 - ‖ζ₀‖) / 2) / 2 := by
    have h := hdisk (lt_of_lt_of_le hdist_orig (le_trans (min_le_right _ _) (min_le_left _ _)))
    rwa [dist_comm, Complex.dist_eq] at h
  have hd2 : ‖ζ - ζ₀‖ < δ₃ :=
    lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
  have hd2' : ‖ζ - ζ₀‖ * ‖q₀‖ ≤ ε * ((1 - ‖ζ₀‖) / 2) / 2 := by
    have h := mul_le_mul_of_nonneg_right hd2.le (by positivity : 0 ≤ ‖q₀‖ + 1)
    dsimp only [δ₃] at h
    have h2q : 2 * (‖q₀‖ + 1) ≠ 0 := by positivity
    calc ‖ζ - ζ₀‖ * ‖q₀‖ ≤ ‖ζ - ζ₀‖ * (‖q₀‖ + 1) := by gcongr; linarith
      _ ≤ ε * ((1 - ‖ζ₀‖) / 2) / (2 * (‖q₀‖ + 1)) * (‖q₀‖ + 1) := h
      _ = ε * ((1 - ‖ζ₀‖) / 2) / 2 := by field_simp [h2q]
  rw [dist_eq_norm]
  nlinarith

private def spherePartialSum (f : TauCeti.HardySpace) (N : ℕ) (ζ : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, ζ ^ j * TauCeti.hardyBasis.repr f (j + 1)

private def sphereInitCoeff (f : TauCeti.HardySpace) (ζ : ℂ) : ℂ := by
  classical
  exact if h : ∃ l : ℂ, Tendsto (fun N ↦ spherePartialSum f N ζ) atTop (𝓝 l) then
    Classical.choose h
  else 0

private lemma sphereInitCoeff_eq_of_tendsto {f : TauCeti.HardySpace} {ζ l : ℂ}
    (hl : Tendsto (fun N ↦ spherePartialSum f N ζ) atTop (𝓝 l)) :
    sphereInitCoeff f ζ = l := by
  unfold sphereInitCoeff
  split_ifs with h
  · exact tendsto_nhds_unique (Classical.choose_spec h) hl
  · exact False.elim (h ⟨l, hl⟩)

private lemma sphereInitCoeff_eq_zero_of_not_exists {f : TauCeti.HardySpace} {ζ : ℂ}
    (h : ¬ ∃ l : ℂ, Tendsto (fun N ↦ spherePartialSum f N ζ) atTop (𝓝 l)) :
    sphereInitCoeff f ζ = 0 := by
  unfold sphereInitCoeff
  split_ifs
  rfl

private def sphereCandidateCoeff (f : TauCeti.HardySpace) (n : ℕ) (ζ : ℂ) : ℂ :=
  (ζ ^ n)⁻¹ * sphereInitCoeff f ζ -
    ∑ j ∈ Finset.range n, ζ ^ j * (ζ ^ n)⁻¹ * TauCeti.hardyBasis.repr f (j + 1)

private lemma measurableSet_tendsto_spherePartialSum (f : TauCeti.HardySpace) :
    MeasurableSet {ζ | ∃ l : ℂ, Tendsto (fun N ↦ spherePartialSum f N ζ) atTop (𝓝 l)} := by
  have hC_eq : {ζ | ∃ l : ℂ, Tendsto (fun N ↦ spherePartialSum f N ζ) atTop (𝓝 l)} =
      ⋂ k : ℕ, ⋃ M : ℕ, ⋂ m ≥ M, ⋂ n ≥ M,
        {ζ | dist (spherePartialSum f m ζ) (spherePartialSum f n ζ) ≤ 1 / ((k : ℝ) + 1)} := by
    ext ζ
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨l, hl⟩ k
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨M, fun m hm n hn ↦ (hM m hm n hn).le⟩
    · intro h
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨M, hM⟩ := h k
      refine ⟨M, fun m hm n hn ↦ lt_of_le_of_lt (hM m hm n hn) ?_⟩
      simpa using hk
  rw [hC_eq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hcont : Continuous fun ζ : ℂ ↦ dist (spherePartialSum f m ζ) (spherePartialSum f n ζ) := by
    unfold spherePartialSum; fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

private lemma measurable_sphereInitCoeff (f : TauCeti.HardySpace) :
    Measurable (sphereInitCoeff f) := by
  classical
  let C : Set ℂ := {ζ | ∃ l : ℂ, Tendsto (fun N ↦ spherePartialSum f N ζ) atTop (𝓝 l)}
  have hC_meas : MeasurableSet C := measurableSet_tendsto_spherePartialSum f
  have hsub : Measurable (fun x : C ↦ sphereInitCoeff f x.1) := by
    refine measurable_of_tendsto_metrizable
      (f := fun N (x : C) ↦ spherePartialSum f N x.1)
      (fun N ↦ (by unfold spherePartialSum; fun_prop :
        Continuous (spherePartialSum f N)).measurable.comp measurable_subtype_coe)
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    obtain ⟨l, hl⟩ := x.2
    simpa [sphereInitCoeff_eq_of_tendsto hl] using hl
  intro t ht
  have hpre : sphereInitCoeff f ⁻¹' t =
      (Subtype.val '' ((fun x : C ↦ sphereInitCoeff f x.1) ⁻¹' t)) ∪
        (if (0 : ℂ) ∈ t then Cᶜ else ∅) := by
    ext ζ
    simp only [mem_preimage, mem_union, mem_image, Subtype.exists,
      exists_and_right, exists_eq_right]
    by_cases hζ : ζ ∈ C
    · simp [hζ]
    · simp [hζ, sphereInitCoeff_eq_zero_of_not_exists hζ]
  rw [hpre]
  refine (hC_meas.subtype_image (hsub ht)).union ?_
  split_ifs
  · exact hC_meas.compl
  · exact MeasurableSet.empty

private lemma measurable_sphereCandidateCoeff (f : TauCeti.HardySpace) (n : ℕ) :
    Measurable (sphereCandidateCoeff f n) := by
  unfold sphereCandidateCoeff
  have hi := measurable_sphereInitCoeff f
  fun_prop

private lemma sphereCandidateCoeff_rec {ζ : ℂ} (hζ : ζ ≠ 0) (f : TauCeti.HardySpace) (k : ℕ) :
    sphereCandidateCoeff f k ζ - ζ * sphereCandidateCoeff f (k + 1) ζ =
      TauCeti.hardyBasis.repr f (k + 1) := by
  unfold sphereCandidateCoeff
  rw [Finset.sum_range_succ]
  set c0 : ℂ := sphereInitCoeff f ζ
  set a : ℕ → ℂ := fun j ↦ (TauCeti.hardyBasis.repr f) (j + 1)
  have h0 : ζ * ((ζ ^ (k + 1))⁻¹ * c0) = (ζ ^ k)⁻¹ * c0 := by
    rw [pow_succ', mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hζ, one_mul]
  have hsum : ζ * ((∑ j ∈ Finset.range k, ζ ^ j * (ζ ^ (k + 1))⁻¹ * a j) +
      ζ ^ k * (ζ ^ (k + 1))⁻¹ * a k) =
      (∑ j ∈ Finset.range k, ζ ^ j * (ζ ^ k)⁻¹ * a j) + a k := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_inv]
      calc ζ * (ζ ^ j * (ζ⁻¹ * (ζ ^ k)⁻¹) * a j)
          = (ζ * ζ⁻¹) * (ζ ^ j * (ζ ^ k)⁻¹ * a j) := by ring
        _ = ζ ^ j * (ζ ^ k)⁻¹ * a j := by rw [mul_inv_cancel₀ hζ, one_mul]
    · rw [pow_succ', mul_inv]
      calc ζ * (ζ ^ k * (ζ⁻¹ * (ζ ^ k)⁻¹) * a k)
          = (ζ * ζ⁻¹) * (ζ ^ k * (ζ ^ k)⁻¹) * a k := by ring
        _ = a k := by rw [mul_inv_cancel₀ hζ, mul_inv_cancel₀ (pow_ne_zero k hζ), one_mul, one_mul]
  calc ((ζ ^ k)⁻¹ * c0 - ∑ j ∈ Finset.range k, ζ ^ j * (ζ ^ k)⁻¹ * a j) -
        ζ * ((ζ ^ (k + 1))⁻¹ * c0 -
          ((∑ j ∈ Finset.range k, ζ ^ j * (ζ ^ (k + 1))⁻¹ * a j) +
            ζ ^ k * (ζ ^ (k + 1))⁻¹ * a k))
      = ((ζ ^ k)⁻¹ * c0 - ∑ j ∈ Finset.range k, ζ ^ j * (ζ ^ k)⁻¹ * a j) -
          (ζ * ((ζ ^ (k + 1))⁻¹ * c0) -
            ζ * ((∑ j ∈ Finset.range k, ζ ^ j * (ζ ^ (k + 1))⁻¹ * a j) +
              ζ ^ k * (ζ ^ (k + 1))⁻¹ * a k)) := by ring
    _ = a k := by rw [h0, hsum]; ring

private lemma hardyBasis_repr_of_decomp {ζ : ℂ} (hζ : ζ ≠ 0) {f g : TauCeti.HardySpace} {c : ℂ}
    (h : f = c • TauCeti.hardyBasis 0 + shiftSub ζ g) (n : ℕ) :
    TauCeti.hardyBasis.repr g n =
      (ζ ^ n)⁻¹ * TauCeti.hardyBasis.repr g 0 -
        ∑ j ∈ Finset.range n, ζ ^ j * (ζ ^ n)⁻¹ * TauCeti.hardyBasis.repr f (j + 1) := by
  set g0 : ℂ := TauCeti.hardyBasis.repr g 0
  set a : ℕ → ℂ := fun j ↦ (TauCeti.hardyBasis.repr f) (j + 1)
  induction n with
  | zero => simp [g0]
  | succ k ih =>
    have hk := congrArg (fun x : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr x (k + 1)) h
    dsimp only at hk
    rw [map_add, lp.coeFn_add, Pi.add_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero k),
      smul_zero, zero_add, hardyBasis_repr_shiftSub_succ] at hk
    have hstep : TauCeti.hardyBasis.repr g (k + 1) =
        ζ⁻¹ * (TauCeti.hardyBasis.repr g k - a k) := by
      have hdiff : TauCeti.hardyBasis.repr g k - a k = ζ * TauCeti.hardyBasis.repr g (k + 1) := by
        dsimp only [a]; linear_combination -hk
      rw [hdiff, ← mul_assoc, inv_mul_cancel₀ hζ, one_mul]
    rw [hstep, ih, Finset.sum_range_succ]
    have h0 : ζ⁻¹ * ((ζ ^ k)⁻¹ * g0) = (ζ ^ (k + 1))⁻¹ * g0 := by
      rw [pow_succ', mul_inv]; ring
    have hsum : ζ⁻¹ * ((∑ j ∈ Finset.range k, ζ ^ j * (ζ ^ k)⁻¹ * a j) + a k) =
        (∑ j ∈ Finset.range k, ζ ^ j * (ζ ^ (k + 1))⁻¹ * a j) +
          ζ ^ k * (ζ ^ (k + 1))⁻¹ * a k := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ', mul_inv]; ring
      · rw [pow_succ', mul_inv]
        calc ζ⁻¹ * a k = (ζ ^ k * (ζ ^ k)⁻¹) * ζ⁻¹ * a k := by
              rw [mul_inv_cancel₀ (pow_ne_zero k hζ), one_mul]
          _ = _ := by ring
    calc ζ⁻¹ * ((ζ ^ k)⁻¹ * g0 - ∑ j ∈ Finset.range k, ζ ^ j * (ζ ^ k)⁻¹ * a j - a k)
        = ζ⁻¹ * ((ζ ^ k)⁻¹ * g0) -
            ζ⁻¹ * ((∑ j ∈ Finset.range k, ζ ^ j * (ζ ^ k)⁻¹ * a j) + a k) := by ring
      _ = _ := by rw [h0, hsum]

private lemma spherePartialSum_eq_of_decomp {ζ : ℂ} (hζ : ζ ≠ 0) {f g : TauCeti.HardySpace} {c : ℂ}
    (h : f = c • TauCeti.hardyBasis 0 + shiftSub ζ g) (N : ℕ) :
    spherePartialSum f N ζ = TauCeti.hardyBasis.repr g 0 - ζ ^ N * TauCeti.hardyBasis.repr g N := by
  have hN := hardyBasis_repr_of_decomp hζ h N
  have hmul : ζ ^ N * TauCeti.hardyBasis.repr g N =
      TauCeti.hardyBasis.repr g 0 - spherePartialSum f N ζ := by
    rw [hN, mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hζ), one_mul]
    congr 1
    unfold spherePartialSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ζ ^ N * (ζ ^ j * (ζ ^ N)⁻¹ * (TauCeti.hardyBasis.repr f) (j + 1))
        = (ζ ^ N * (ζ ^ N)⁻¹) * (ζ ^ j * (TauCeti.hardyBasis.repr f) (j + 1)) := by ring
      _ = ζ ^ j * (TauCeti.hardyBasis.repr f) (j + 1) := by
        rw [mul_inv_cancel₀ (pow_ne_zero N hζ), one_mul]
  set g0 : ℂ := TauCeti.hardyBasis.repr g 0
  set gN : ℂ := TauCeti.hardyBasis.repr g N
  set sN : ℂ := spherePartialSum f N ζ
  change sN = g0 - ζ ^ N * gN
  have hmul' : ζ ^ N * gN = g0 - sN := hmul
  linear_combination hmul'

private lemma tendsto_hardyBasis_repr_zero (g : TauCeti.HardySpace) :
    Tendsto (fun N : ℕ ↦ TauCeti.hardyBasis.repr g N) atTop (𝓝 0) := by
  have hsum : Summable (fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr g n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr g)).summable (by norm_num)
  have hsq : Tendsto (fun N : ℕ ↦ ‖TauCeti.hardyBasis.repr g N‖ ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma sphereCandidateCoeff_eq_repr_of_mem_sphere {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) {f : TauCeti.HardySpace} (hf : HasLocalDirichlet ζ f) :
    Tendsto (fun N ↦ spherePartialSum f N ζ) atTop
        (𝓝 (TauCeti.hardyBasis.repr (dirichletQuotient ζ f) 0)) ∧
      ∀ n : ℕ, sphereCandidateCoeff f n ζ = TauCeti.hardyBasis.repr (dirichletQuotient ζ f) n := by
  have hnormζ : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ0 : ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnormζ; exact zero_ne_one hnormζ
  let g := dirichletQuotient ζ f
  have hdecomp : f = dirichletEval ζ f • TauCeti.hardyBasis 0 + shiftSub ζ g :=
    dirichletEval_spec hf
  have htend : Tendsto (fun N ↦ spherePartialSum f N ζ) atTop
      (𝓝 (TauCeti.hardyBasis.repr g 0)) := by
    have h0 : Tendsto (fun N : ℕ ↦ ζ ^ N * TauCeti.hardyBasis.repr g N) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_mul, norm_pow, hnormζ, one_pow, one_mul]
      exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_hardyBasis_repr_zero g)
    have hsub := tendsto_const_nhds (x := TauCeti.hardyBasis.repr g 0) |>.sub h0
    rw [sub_zero] at hsub
    exact hsub.congr fun N ↦ (spherePartialSum_eq_of_decomp hζ0 hdecomp N).symm
  refine ⟨htend, fun n ↦ ?_⟩
  rw [sphereCandidateCoeff, sphereInitCoeff_eq_of_tendsto htend,
    hardyBasis_repr_of_decomp hζ0 hdecomp n]

private lemma hasLocalDirichlet_iff_sphere {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    (f : TauCeti.HardySpace) :
    HasLocalDirichlet ζ f ↔
      (∃ l : ℂ, Tendsto (fun N ↦ spherePartialSum f N ζ) atTop (𝓝 l)) ∧
        ∃ B : ℕ, ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖sphereCandidateCoeff f n ζ‖ ^ 2 ≤ (B : ℝ) := by
  have hnormζ : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ0 : ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnormζ; exact zero_ne_one hnormζ
  constructor
  · intro hf
    obtain ⟨htend, hcoeff⟩ := sphereCandidateCoeff_eq_repr_of_mem_sphere hζ hf
    refine ⟨⟨_, htend⟩, ?_⟩
    have hsum :
        Summable (fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr (dirichletQuotient ζ f) n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (TauCeti.hardyBasis.repr (dirichletQuotient ζ f))).summable (by norm_num)
    obtain ⟨B, hB⟩ :=
      exists_nat_ge (∑' n : ℕ, ‖TauCeti.hardyBasis.repr (dirichletQuotient ζ f) n‖ ^ 2)
    refine ⟨B, fun N ↦ ?_⟩
    simp_rw [hcoeff]
    exact (hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)).trans hB
  · rintro ⟨_, B, hB⟩
    have hsum : Summable (fun n : ℕ ↦ ‖sphereCandidateCoeff f n ζ‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hB
    let b : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨fun n ↦ sphereCandidateCoeff f n ζ, memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum)⟩
    let g : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm b
    have hg_repr (n : ℕ) : TauCeti.hardyBasis.repr g n = sphereCandidateCoeff f n ζ := by
      simp [g, b]
    let c : ℂ := TauCeti.hardyBasis.repr f 0 + ζ * sphereInitCoeff f ζ
    refine ⟨c, g, TauCeti.hardyBasis.repr.injective ?_⟩
    ext n
    cases n with
    | zero =>
      rw [map_add, lp.coeFn_add, Pi.add_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
        HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        hardyBasis_repr_shiftSub_zero, hg_repr 0, sphereCandidateCoeff]
      simp only [c, pow_zero, inv_one, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero]
      ring
    | succ k =>
      rw [map_add, lp.coeFn_add, Pi.add_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
        HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero k),
        smul_zero, zero_add, hardyBasis_repr_shiftSub_succ, hg_repr k, hg_repr (k + 1),
        sphereCandidateCoeff_rec hζ0 f k]

private lemma measurableSet_hasLocalDirichlet (f : TauCeti.HardySpace) :
    MeasurableSet {ζ ∈ Metric.closedBall (0 : ℂ) 1 | HasLocalDirichlet ζ f} := by
  have hsplit : {ζ ∈ Metric.closedBall (0 : ℂ) 1 | HasLocalDirichlet ζ f} =
      Metric.ball (0 : ℂ) 1 ∪
        (Metric.sphere (0 : ℂ) 1 ∩
          ({ζ | ∃ l : ℂ, Tendsto (fun N ↦ spherePartialSum f N ζ) atTop (𝓝 l)} ∩
            {ζ | ∃ B : ℕ, ∀ N : ℕ,
              ∑ n ∈ Finset.range N, ‖sphereCandidateCoeff f n ζ‖ ^ 2 ≤ (B : ℝ)})) := by
    ext ζ
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨hcb, hf⟩
      rw [← Metric.ball_union_sphere] at hcb
      rcases hcb with hb | hs
      · exact Or.inl hb
      · exact Or.inr ⟨hs, (hasLocalDirichlet_iff_sphere hs f).mp hf⟩
    · rintro (hb | ⟨hs, h1, h2⟩)
      · exact ⟨Metric.ball_subset_closedBall hb, hasLocalDirichlet_of_mem_ball hb f⟩
      · exact ⟨Metric.sphere_subset_closedBall hs,
          (hasLocalDirichlet_iff_sphere hs f).mpr ⟨h1, h2⟩⟩
  rw [hsplit]
  refine Metric.isOpen_ball.measurableSet.union (Metric.isClosed_sphere.measurableSet.inter ?_)
  refine (measurableSet_tendsto_spherePartialSum f).inter ?_
  have heq : {ζ | ∃ B : ℕ, ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ‖sphereCandidateCoeff f n ζ‖ ^ 2 ≤ (B : ℝ)} =
      ⋃ B : ℕ, ⋂ N : ℕ,
        {ζ | ∑ n ∈ Finset.range N, ‖sphereCandidateCoeff f n ζ‖ ^ 2 ≤ (B : ℝ)} := by
    ext ζ; simp
  rw [heq]
  refine MeasurableSet.iUnion fun B ↦ MeasurableSet.iInter fun N ↦ ?_
  have hm : Measurable fun ζ : ℂ ↦ ∑ n ∈ Finset.range N, ‖sphereCandidateCoeff f n ζ‖ ^ 2 :=
    Finset.measurable_sum _ fun n _ ↦ (measurable_sphereCandidateCoeff f n).norm.pow_const 2
  exact measurableSet_le hm measurable_const

lemma aestronglyMeasurable_dirichletQuotient {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    {f : TauCeti.HardySpace} (hf : ∀ᵐ ζ ∂μ, HasLocalDirichlet ζ f) :
    AEStronglyMeasurable (fun ζ ↦ dirichletQuotient ζ f) μ := by
  have hball : AEStronglyMeasurable (fun ζ ↦ dirichletQuotient ζ f)
      (μ.restrict (Metric.ball (0 : ℂ) 1)) :=
    (continuousOn_dirichletQuotient_ball f).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hsphere : AEStronglyMeasurable (fun ζ ↦ dirichletQuotient ζ f)
      (μ.restrict (Metric.sphere (0 : ℂ) 1)) := by
    have hae_sph : ∀ᵐ ζ ∂(μ.restrict (Metric.sphere (0 : ℂ) 1)),
        ζ ∈ Metric.sphere (0 : ℂ) 1 ∧ HasLocalDirichlet ζ f := by
      rw [ae_restrict_iff' Metric.isClosed_sphere.measurableSet]
      exact hf.mono fun ζ hhf hζs ↦ ⟨hζs, hhf⟩
    have hcoeff_meas (n : ℕ) :
        AEMeasurable (fun ζ : ℂ ↦ TauCeti.hardyBasis.repr (dirichletQuotient ζ f) n)
          (μ.restrict (Metric.sphere (0 : ℂ) 1)) := by
      refine (measurable_sphereCandidateCoeff f n).aemeasurable.congr ?_
      filter_upwards [hae_sph] with ζ ⟨hζs, hhf⟩
      exact (sphereCandidateCoeff_eq_repr_of_mem_sphere hζs hhf).2 n
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N (ζ : ℂ) ↦
        ∑ n ∈ Finset.range N, (TauCeti.hardyBasis.repr (dirichletQuotient ζ f) n) •
          TauCeti.hardyBasis n)
      (fun N ↦ ?_)
      (Eventually.of_forall fun ζ ↦
        (TauCeti.hardyBasis.hasSum_repr (dirichletQuotient ζ f)).tendsto_sum_nat)
    have hsum : AEStronglyMeasurable
        (∑ n ∈ Finset.range N, fun ζ : ℂ ↦
          (TauCeti.hardyBasis.repr (dirichletQuotient ζ f) n) • TauCeti.hardyBasis n)
        (μ.restrict (Metric.sphere (0 : ℂ) 1)) :=
      Finset.aestronglyMeasurable_sum _ fun n _ ↦
        (hcoeff_meas n).aestronglyMeasurable.smul aestronglyMeasurable_const
    exact hsum.congr (Eventually.of_forall fun ζ ↦ by simp)
  have hcb : AEStronglyMeasurable (fun ζ ↦ dirichletQuotient ζ f)
      (μ.restrict (Metric.closedBall (0 : ℂ) 1)) := by
    rw [← Metric.ball_union_sphere]
    exact (aestronglyMeasurable_add_measure_iff.mpr ⟨hball, hsphere⟩).mono_measure
      (Measure.restrict_union_le _ _)
  have hμeq : μ.restrict (Metric.closedBall (0 : ℂ) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  rwa [hμeq] at hcb

end DirichletMeasurability

section DirichletMeasureSpace

/-- A Hardy function `f : TauCeti.HardySpace` belongs to the weighted Dirichlet space `D(μ)` if
it has finite local Dirichlet integral `μ`-a.e. and `ζ ↦ ‖dirichletQuotient ζ f‖^2` is
`μ`-integrable. -/
@[expose] def IsInDirichletSpace (μ : MeasureTheory.Measure ℂ) (f : TauCeti.HardySpace) : Prop :=
  (∀ᵐ ζ ∂μ, HasLocalDirichlet ζ f) ∧
    MeasureTheory.Integrable (fun ζ ↦ ‖dirichletQuotient ζ f‖ ^ 2) μ

/-- Definitional unfolding of `IsInDirichletSpace`. -/
theorem isInDirichletSpace_def (μ : MeasureTheory.Measure ℂ) (f : TauCeti.HardySpace) :
    IsInDirichletSpace μ f =
      ((∀ᵐ ζ ∂μ, HasLocalDirichlet ζ f) ∧
        MeasureTheory.Integrable (fun ζ ↦ ‖dirichletQuotient ζ f‖ ^ 2) μ) :=
  rfl

/-- Membership in `D(μ)` is equivalent to finiteness of `∫⁻ ζ, localDirichletIntegral ζ f ∂μ`. -/
theorem isInDirichletSpace_iff_lintegral_lt_top {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (f : TauCeti.HardySpace) :
    IsInDirichletSpace μ f ↔ ∫⁻ ζ, localDirichletIntegral ζ f ∂μ < ⊤ := by
  constructor
  · rintro ⟨hae, hint⟩
    have hfi : ∫⁻ ζ, ENNReal.ofReal (‖dirichletQuotient ζ f‖ ^ 2) ∂μ < ⊤ := by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using
        hint.hasFiniteIntegral
    rwa [lintegral_congr_ae (hae.mono fun _ h ↦ localDirichletIntegral_eq_ofReal h)]
  · intro hfin
    let S : Set ℂ := {ζ ∈ Metric.closedBall (0 : ℂ) 1 | HasLocalDirichlet ζ f}
    have hS : MeasurableSet S := measurableSet_hasLocalDirichlet f
    have hμS : (μ.restrict S) (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
      rw [Measure.restrict_apply' hS]
      exact measure_mono_null (fun _ h ↦ h.1 h.2.1) measure_empty
    have hqS := aestronglyMeasurable_dirichletQuotient hμS ((ae_restrict_mem hS).mono fun _ h ↦ h.2)
    let F1 : ℂ → ℝ≥0∞ := S.indicator (fun ζ ↦ ENNReal.ofReal (‖dirichletQuotient ζ f‖ ^ 2))
    let F2 : ℂ → ℝ≥0∞ := Sᶜ.indicator (fun _ ↦ ⊤)
    have hF1_meas : AEMeasurable F1 μ :=
      (aemeasurable_indicator_iff hS).mpr
        (ENNReal.measurable_ofReal.comp_aemeasurable (hqS.norm.pow 2).aemeasurable)
    have hF2_meas : AEMeasurable F2 μ := aemeasurable_const.indicator hS.compl
    have hcongr : (fun ζ ↦ localDirichletIntegral ζ f) =ᵐ[μ] (F1 + F2) := by
      filter_upwards [ae_iff.mpr hμ] with ζ hζ
      by_cases hf : HasLocalDirichlet ζ f
      · have hmem : ζ ∈ S := ⟨hζ, hf⟩
        simp [F1, F2, hmem, localDirichletIntegral_eq_ofReal hf]
      · have hmem : ζ ∉ S := fun h ↦ hf h.2
        simp [F1, F2, hmem, localDirichletIntegral_eq_top hf]
    have hae_lt : ∀ᵐ ζ ∂μ, localDirichletIntegral ζ f < ⊤ :=
      ae_lt_top' ((hF1_meas.add hF2_meas).congr hcongr.symm) hfin.ne
    have hae : ∀ᵐ ζ ∂μ, HasLocalDirichlet ζ f :=
      hae_lt.mono fun _ h ↦ localDirichletIntegral_lt_top_iff.mp h
    refine ⟨hae, ⟨(aestronglyMeasurable_dirichletQuotient hμ hae).norm.pow 2, ?_⟩⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rwa [← lintegral_congr_ae (hae.mono fun _ h ↦ localDirichletIntegral_eq_ofReal h)]

/-- The weighted Dirichlet Hilbert space `D(μ)` associated to a finite positive Borel measure `μ`
supported on the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
structure DirichletMeasureSpace (μ : MeasureTheory.Measure ℂ)
    (_hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) : Type _ where
  /-- The underlying Hardy space element. -/
  val : TauCeti.HardySpace
  /-- Membership in `D(μ)`. -/
  property : IsInDirichletSpace μ val

instance (μ : MeasureTheory.Measure ℂ) (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    CoeOut (DirichletMeasureSpace μ hμ) TauCeti.HardySpace :=
  ⟨DirichletMeasureSpace.val⟩

/-- Extensionality for elements of `DirichletMeasureSpace μ hμ`. -/
@[ext]
theorem DirichletMeasureSpace.ext {μ : MeasureTheory.Measure ℂ}
    {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {f g : DirichletMeasureSpace μ hμ}
    (h : (f : TauCeti.HardySpace) = (g : TauCeti.HardySpace)) : f = g := by
  cases f; cases g; cases h; rfl

lemma isInDirichletSpace_zero {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    IsInDirichletSpace μ 0 := by
  refine ⟨Eventually.of_forall hasLocalDirichlet_zero, (integrable_zero ℂ ℝ μ).congr ?_⟩
  filter_upwards [ae_iff.mpr hμ] with ζ hζ
  simp [dirichletQuotient_zero hζ]

lemma isInDirichletSpace_add {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    {f g : TauCeti.HardySpace} (hf : IsInDirichletSpace μ f) (hg : IsInDirichletSpace μ g) :
    IsInDirichletSpace μ (f + g) := by
  have hae : ∀ᵐ ζ ∂μ, HasLocalDirichlet ζ (f + g) := by
    filter_upwards [hf.1, hg.1] with ζ h1 h2 using h1.add h2
  refine ⟨hae, ((hf.2.add hg.2).const_mul 2).mono'
    ((aestronglyMeasurable_dirichletQuotient hμ hae).norm.pow 2) ?_⟩
  filter_upwards [ae_iff.mpr hμ, hf.1, hg.1] with ζ hζ h1 h2
  change ‖‖dirichletQuotient ζ (f + g)‖ ^ 2‖ ≤
    2 * (‖dirichletQuotient ζ f‖ ^ 2 + ‖dirichletQuotient ζ g‖ ^ 2)
  rw [Real.norm_of_nonneg (sq_nonneg _), dirichletQuotient_add hζ h1 h2]
  have htri := norm_add_le (dirichletQuotient ζ f) (dirichletQuotient ζ g)
  have hsq := sq_nonneg (‖dirichletQuotient ζ f‖ - ‖dirichletQuotient ζ g‖)
  have hnonneg : 0 ≤ ‖dirichletQuotient ζ f + dirichletQuotient ζ g‖ := norm_nonneg _
  nlinarith

lemma isInDirichletSpace_smul {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (a : ℂ) {f : TauCeti.HardySpace} (hf : IsInDirichletSpace μ f) :
    IsInDirichletSpace μ (a • f) := by
  have hae : ∀ᵐ ζ ∂μ, HasLocalDirichlet ζ (a • f) := hf.1.mono fun _ h ↦ h.smul a
  refine ⟨hae, (hf.2.const_mul (‖a‖ ^ 2)).congr ?_⟩
  filter_upwards [ae_iff.mpr hμ, hf.1] with ζ hζ h1
  rw [dirichletQuotient_smul hζ a h1, norm_smul, mul_pow]

lemma isInDirichletSpace_nsmul {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (n : ℕ) {f : TauCeti.HardySpace} (hf : IsInDirichletSpace μ f) :
    IsInDirichletSpace μ (n • f) := by
  induction n with
  | zero => simpa using isInDirichletSpace_zero hμ
  | succ k ih =>
    rw [succ_nsmul]
    exact isInDirichletSpace_add hμ ih hf

/-- Additive commutative group structure on `DirichletMeasureSpace μ hμ`. -/
@[expose, instance_reducible]
def dirichletAddCommGroup {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    AddCommGroup (DirichletMeasureSpace μ hμ) :=
  let _ : Zero (DirichletMeasureSpace μ hμ) := ⟨⟨0, isInDirichletSpace_zero hμ⟩⟩
  let _ : Add (DirichletMeasureSpace μ hμ) :=
    ⟨fun f g ↦ ⟨f.1 + g.1, isInDirichletSpace_add hμ f.2 g.2⟩⟩
  let _ : Neg (DirichletMeasureSpace μ hμ) :=
    ⟨fun f ↦ ⟨-f.1, by simpa only [neg_one_smul] using isInDirichletSpace_smul hμ (-1) f.2⟩⟩
  let _ : Sub (DirichletMeasureSpace μ hμ) :=
    ⟨fun f g ↦ ⟨f.1 - g.1, by
      rw [sub_eq_add_neg]
      exact isInDirichletSpace_add hμ f.2 (by
        simpa only [neg_one_smul] using isInDirichletSpace_smul hμ (-1) g.2)⟩⟩
  let _ : SMul ℕ (DirichletMeasureSpace μ hμ) :=
    ⟨fun n f ↦ ⟨n • f.1, isInDirichletSpace_nsmul hμ n f.2⟩⟩
  let _ : SMul ℤ (DirichletMeasureSpace μ hμ) :=
    ⟨fun n f ↦ ⟨n • f.1, by
      cases n with
      | ofNat k =>
        simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using isInDirichletSpace_nsmul hμ k f.2
      | negSucc k =>
        rw [negSucc_zsmul]
        simpa only [neg_one_smul] using
          isInDirichletSpace_smul hμ (-1) (isInDirichletSpace_nsmul hμ (k + 1) f.2)⟩⟩
  Function.Injective.addCommGroup DirichletMeasureSpace.val
    (fun _ _ h ↦ DirichletMeasureSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `ℂ`-module structure on `DirichletMeasureSpace μ hμ`. -/
@[expose, instance_reducible]
def dirichletModule {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    let _ := dirichletAddCommGroup hμ
    Module ℂ (DirichletMeasureSpace μ hμ) :=
  let _ := dirichletAddCommGroup hμ
  let _ : SMul ℂ (DirichletMeasureSpace μ hμ) :=
    ⟨fun a f ↦ ⟨a • f.1, isInDirichletSpace_smul hμ a f.2⟩⟩
  { one_smul := fun f ↦ DirichletMeasureSpace.ext (one_smul ℂ f.1)
    mul_smul := fun a b f ↦ DirichletMeasureSpace.ext (mul_smul a b f.1)
    smul_zero := fun a ↦ DirichletMeasureSpace.ext (smul_zero a)
    smul_add := fun a f g ↦ DirichletMeasureSpace.ext (smul_add a f.1 g.1)
    add_smul := fun a b f ↦ DirichletMeasureSpace.ext (add_smul a b f.1)
    zero_smul := fun f ↦ DirichletMeasureSpace.ext (zero_smul ℂ f.1) }

attribute [local instance] dirichletAddCommGroup dirichletModule

/-- The local Dirichlet difference quotient `ζ ↦ dirichletQuotient ζ f.1` in `L^2(μ)`. -/
def dirichletQuotientLp {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (f : DirichletMeasureSpace μ hμ) : MeasureTheory.Lp TauCeti.HardySpace 2 μ :=
  ((memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_dirichletQuotient hμ f.2.1)).mpr f.2.2).toLp _

lemma coeFn_dirichletQuotientLp {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (f : DirichletMeasureSpace μ hμ) :
    (dirichletQuotientLp hμ f : ℂ → TauCeti.HardySpace) =ᵐ[μ] fun ζ ↦ dirichletQuotient ζ f.1 :=
  MemLp.coeFn_toLp
    ((memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_dirichletQuotient hμ f.2.1)).mpr f.2.2)

/-- Ambient `L^2`-product Hilbert space `H^2(𝕋) × L^2(μ; H^2(𝕋))` used to equip `D(μ)` with its
inner product. -/
abbrev DirichletEmbed (μ : MeasureTheory.Measure ℂ) :=
  WithLp 2 (TauCeti.HardySpace × MeasureTheory.Lp TauCeti.HardySpace 2 μ)

/-- Canonical `ℂ`-linear embedding `f ↦ (f, ζ ↦ dirichletQuotient ζ f)` of `D(μ)` into
`H^2(𝕋) × L^2(μ; H^2(𝕋))`. -/
def toEmbedLinear {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    DirichletMeasureSpace μ hμ →ₗ[ℂ] DirichletEmbed μ where
  toFun f := WithLp.toLp 2 (f.1, dirichletQuotientLp hμ f)
  map_add' f g := by
    apply (WithLp.equiv 2 (TauCeti.HardySpace × Lp TauCeti.HardySpace 2 μ)).injective
    refine Prod.ext rfl (Lp.ext_iff.mpr ?_)
    simp only [WithLp.equiv_apply, WithLp.ofLp_add, Prod.snd_add]
    filter_upwards [ae_iff.mpr hμ, f.2.1, g.2.1, coeFn_dirichletQuotientLp hμ (f + g),
      Lp.coeFn_add (dirichletQuotientLp hμ f) (dirichletQuotientLp hμ g),
      coeFn_dirichletQuotientLp hμ f, coeFn_dirichletQuotientLp hμ g]
      with ζ hζ hf hg hfg hadd hfl hgl
    rw [hfg, hadd, Pi.add_apply, hfl, hgl]
    exact dirichletQuotient_add hζ hf hg
  map_smul' a f := by
    apply (WithLp.equiv 2 (TauCeti.HardySpace × Lp TauCeti.HardySpace 2 μ)).injective
    refine Prod.ext rfl (Lp.ext_iff.mpr ?_)
    simp only [RingHom.id_apply, WithLp.equiv_apply, WithLp.ofLp_smul, Prod.smul_snd]
    filter_upwards [ae_iff.mpr hμ, f.2.1, coeFn_dirichletQuotientLp hμ (a • f),
      Lp.coeFn_smul a (dirichletQuotientLp hμ f), coeFn_dirichletQuotientLp hμ f]
      with ζ hζ hf haf hsmul hfl
    rw [haf, hsmul, Pi.smul_apply, hfl]
    exact dirichletQuotient_smul hζ a hf

lemma toEmbedLinear_injective {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    Function.Injective (toEmbedLinear hμ) := by
  intro f g h
  exact DirichletMeasureSpace.ext (congrArg (fun p : DirichletEmbed μ ↦ (WithLp.ofLp p).1) h)

/-- Inner product space core on `DirichletMeasureSpace μ hμ` induced by `toEmbedLinear`. -/
@[expose, instance_reducible]
def dirichletCore {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    InnerProductSpace.Core ℂ (DirichletMeasureSpace μ hμ) where
  inner f g := ⟪toEmbedLinear hμ f, toEmbedLinear hμ g⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  definite _ h := toEmbedLinear_injective hμ
    ((inner_self_eq_zero.mp h).trans (map_zero _).symm)
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]

instance (μ : MeasureTheory.Measure ℂ)
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    NormedAddCommGroup (DirichletMeasureSpace μ hμ) :=
  { (dirichletCore hμ).toNormedAddCommGroup with
    toAddCommGroup := dirichletAddCommGroup hμ }

instance (μ : MeasureTheory.Measure ℂ)
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    InnerProductSpace ℂ (DirichletMeasureSpace μ hμ) :=
  { InnerProductSpace.ofCore (dirichletCore hμ).toCore with
    toModule := dirichletModule hμ }

lemma norm_toEmbedLinear {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (f : DirichletMeasureSpace μ hμ) :
    ‖toEmbedLinear hμ f‖ = ‖f‖ :=
  (norm_eq_sqrt_re_inner (𝕜 := ℂ) (toEmbedLinear hμ f)).trans
    (norm_eq_sqrt_re_inner (𝕜 := ℂ) f).symm

/-- Coercion from `DirichletMeasureSpace μ hμ` to `TauCeti.HardySpace` sends `0` to `0`. -/
@[simp]
theorem coe_dirichletMeasureSpace_zero {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    ((0 : DirichletMeasureSpace μ hμ) : TauCeti.HardySpace) = 0 := rfl

/-- Coercion from `DirichletMeasureSpace μ hμ` to `TauCeti.HardySpace` preserves addition. -/
@[simp]
theorem coe_dirichletMeasureSpace_add {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (f g : DirichletMeasureSpace μ hμ) :
    ((f + g : DirichletMeasureSpace μ hμ) : TauCeti.HardySpace) =
      (f : TauCeti.HardySpace) + (g : TauCeti.HardySpace) := rfl

/-- Coercion from `DirichletMeasureSpace μ hμ` to `TauCeti.HardySpace` preserves scalar
multiplication. -/
@[simp]
theorem coe_dirichletMeasureSpace_smul {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (c : ℂ) (f : DirichletMeasureSpace μ hμ) :
    ((c • f : DirichletMeasureSpace μ hμ) : TauCeti.HardySpace) =
      c • (f : TauCeti.HardySpace) := rfl

instance (μ : MeasureTheory.Measure ℂ)
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    CompleteSpace (DirichletMeasureSpace μ hμ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hisom : Isometry (toEmbedLinear hμ) :=
    isometry_iff_dist_eq.mpr fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact norm_toEmbedLinear hμ (x - y)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (hisom.uniformContinuous.comp_cauchySeq hu)
  let f₀ : TauCeti.HardySpace := (WithLp.ofLp p).1
  let qLp : MeasureTheory.Lp TauCeti.HardySpace 2 μ := (WithLp.ofLp p).2
  have hp1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 f₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (tendsto_iff_dist_tendsto_zero.mp hp)
    rw [dist_eq_norm, dist_eq_norm]
    exact WithLp.norm_fst_le (x := toEmbedLinear hμ (u n) - p)
  have hp2 : Tendsto (fun n ↦ dirichletQuotientLp hμ (u n)) atTop (𝓝 qLp) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (tendsto_iff_dist_tendsto_zero.mp hp)
    rw [dist_eq_norm, dist_eq_norm]
    exact WithLp.norm_snd_le (x := toEmbedLinear hμ (u n) - p)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hp2).exists_seq_tendsto_ae
  have hae_all : ∀ᵐ ζ ∂μ, ∀ k : ℕ,
      HasLocalDirichlet ζ (u (φ k)).1 ∧
        (dirichletQuotientLp hμ (u (φ k)) : ℂ → TauCeti.HardySpace) ζ =
          dirichletQuotient ζ (u (φ k)).1 := by
    rw [ae_all_iff]
    intro k
    filter_upwards [(u (φ k)).2.1, coeFn_dirichletQuotientLp hμ (u (φ k))]
      with ζ hk1 hk2 using ⟨hk1, hk2⟩
  have hae_lim : ∀ᵐ ζ ∂μ, HasLocalDirichlet ζ f₀ ∧
      dirichletQuotient ζ f₀ = (qLp : ℂ → TauCeti.HardySpace) ζ := by
    filter_upwards [ae_iff.mpr hμ, hφ_ae, hae_all] with ζ hζ hlim hk
    set q : TauCeti.HardySpace := (qLp : ℂ → TauCeti.HardySpace) ζ
    have hq_lim : Tendsto (fun k ↦ dirichletQuotient ζ (u (φ k)).1) atTop (𝓝 q) :=
      hlim.congr fun k ↦ (hk k).2
    have hf_lim : Tendsto (fun k ↦ (u (φ k)).1) atTop (𝓝 f₀) :=
      hp1.comp hφ_mono.tendsto_atTop
    have hrepr0 : Continuous fun x : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr x 0 :=
      (innerSL ℂ (TauCeti.hardyBasis 0)).continuous.congr fun x ↦
        (HilbertBasis.repr_apply_apply TauCeti.hardyBasis x 0).symm
    have hc_lim : Tendsto (fun k ↦ dirichletEval ζ (u (φ k)).1) atTop
        (𝓝 (TauCeti.hardyBasis.repr f₀ 0 + ζ * TauCeti.hardyBasis.repr q 0)) := by
      have hsum := (hrepr0.tendsto f₀ |>.comp hf_lim).add
        ((tendsto_const_nhds (x := ζ)).mul (hrepr0.tendsto q |>.comp hq_lim))
      refine hsum.congr fun k ↦ ?_
      have h0 := congrArg (fun x : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr x 0)
        (dirichletEval_spec (hk k).1)
      dsimp only at h0
      rw [map_add, lp.coeFn_add, Pi.add_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
        HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        hardyBasis_repr_shiftSub_zero] at h0
      dsimp only [Function.comp_apply]
      linear_combination h0
    have hdecomp_lim :=
      (hc_lim.smul (tendsto_const_nhds (x := TauCeti.hardyBasis 0))).add
        ((shiftSub ζ).continuous.tendsto q |>.comp hq_lim)
    have hf₀_eq : f₀ = (TauCeti.hardyBasis.repr f₀ 0 + ζ * TauCeti.hardyBasis.repr q 0) •
        TauCeti.hardyBasis 0 + shiftSub ζ q :=
      tendsto_nhds_unique hf_lim (hdecomp_lim.congr fun k ↦ (dirichletEval_spec (hk k).1).symm)
    exact ⟨⟨_, q, hf₀_eq⟩, dirichletQuotient_eq_of_eq hζ hf₀_eq⟩
  have hae_f₀ : ∀ᵐ ζ ∂μ, HasLocalDirichlet ζ f₀ := hae_lim.mono fun _ h ↦ h.1
  have hint_f₀ : MeasureTheory.Integrable (fun ζ ↦ ‖dirichletQuotient ζ f₀‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable qLp)).mp (Lp.memLp qLp)).congr
      (hae_lim.mono fun _ h ↦ by dsimp only; rw [h.2])
  let f : DirichletMeasureSpace μ hμ := ⟨f₀, ⟨hae_f₀, hint_f₀⟩⟩
  have hfp : toEmbedLinear hμ f = p := by
    apply (WithLp.equiv 2 (TauCeti.HardySpace × MeasureTheory.Lp TauCeti.HardySpace 2 μ)).injective
    refine Prod.ext (by simp [toEmbedLinear, f, f₀]) (Lp.ext_iff.mpr ?_)
    filter_upwards [hae_lim, coeFn_dirichletQuotientLp hμ f] with ζ h1 h2
    change (dirichletQuotientLp hμ f : ℂ → TauCeti.HardySpace) ζ = (qLp : ℂ → TauCeti.HardySpace) ζ
    rw [h2, h1.2]
  have hp' : Tendsto (⇑(toEmbedLinear hμ) ∘ u) atTop (𝓝 (toEmbedLinear hμ f)) := hfp ▸ hp
  exact ⟨f, hisom.tendsto_nhds_iff.mpr hp'⟩

section Operations

variable {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
  (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)

/-- Canonical continuous embedding `D(μ) →L[ℂ] H²`. -/
@[expose] def dirichletCoeHardy : DirichletMeasureSpace μ hμ →L[ℂ] TauCeti.HardySpace :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ f.1
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : DirichletMeasureSpace μ hμ →ₗ[ℂ] TauCeti.HardySpace)
    1
    fun f ↦ by
      rw [one_mul]
      exact (WithLp.norm_fst_le (x := WithLp.toLp 2 (f.1, dirichletQuotientLp hμ f))).trans_eq
        (norm_toEmbedLinear hμ f)

omit [MeasureTheory.IsFiniteMeasure μ] in
@[simp]
theorem dirichletCoeHardy_apply (f : DirichletMeasureSpace μ hμ) : dirichletCoeHardy hμ f = f.1 :=
  rfl

omit [MeasureTheory.IsFiniteMeasure μ] in
theorem dirichletCoeHardy_injective : Function.Injective (dirichletCoeHardy hμ) :=
  fun _ _ h ↦ DirichletMeasureSpace.ext h

omit [MeasureTheory.IsFiniteMeasure μ] in
/-- Inner product formula on `D(μ)`:
`⟪f, g⟫_{D(μ)} = ⟪f, g⟫_{H²} + ∫ ζ, ⟪dirichletQuotient ζ f, dirichletQuotient ζ g⟫_{H²} dμ(ζ)`. -/
theorem inner_dirichletMeasureSpace_eq (f g : DirichletMeasureSpace μ hμ) :
    ⟪f, g⟫_ℂ = ⟪(f : TauCeti.HardySpace), (g : TauCeti.HardySpace)⟫_ℂ +
      ∫ ζ, ⟪dirichletQuotient ζ f.1, dirichletQuotient ζ g.1⟫_ℂ ∂μ := by
  have h0 : ⟪f, g⟫_ℂ =
      ⟪(f : TauCeti.HardySpace), (g : TauCeti.HardySpace)⟫_ℂ +
        ⟪dirichletQuotientLp hμ f, dirichletQuotientLp hμ g⟫_ℂ := rfl
  rw [h0]
  congr 1
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_dirichletQuotientLp hμ f, coeFn_dirichletQuotientLp hμ g] with ζ hf hg
  rw [hf, hg]

omit [MeasureTheory.IsFiniteMeasure μ] in
/-- Squared norm formula on `D(μ)`:
`‖f‖_{D(μ)}^2 = ‖f‖_{H²}^2 + ∫ ζ, ‖dirichletQuotient ζ f‖_{H²}^2 dμ(ζ)`. -/
theorem norm_dirichletMeasureSpace_sq (f : DirichletMeasureSpace μ hμ) :
    ‖f‖ ^ 2 = ‖(f : TauCeti.HardySpace)‖ ^ 2 + ∫ ζ, ‖dirichletQuotient ζ f.1‖ ^ 2 ∂μ := by
  have hre := congrArg RCLike.re (inner_dirichletMeasureSpace_eq hμ f f)
  simp only [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex, map_add,
    ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
  rw [hre]
  congr 1
  rw [integral_ofReal]
  simp

/-- The monomial `z^n` in `D(μ)`. -/
@[expose] def dirichletMonomial (n : ℕ) : DirichletMeasureSpace μ hμ :=
  ⟨TauCeti.hardyBasis n,
    ⟨Eventually.of_forall (fun ζ ↦ hasLocalDirichlet_hardyBasis ζ n),
      (integrable_const ((n : ℝ) ^ 2)).mono'
        ((aestronglyMeasurable_dirichletQuotient hμ
          (Eventually.of_forall fun ζ ↦ hasLocalDirichlet_hardyBasis ζ n)).norm.pow 2)
        (by
          filter_upwards [ae_iff.mpr hμ] with ζ hζ
          rw [Real.norm_of_nonneg (sq_nonneg _), dirichletQuotient_hardyBasis hζ n]
          have hnorm : ‖∑ i ∈ Finset.range n, ζ ^ (n - 1 - i) • TauCeti.hardyBasis i‖ ≤ n := by
            calc ‖∑ i ∈ Finset.range n, ζ ^ (n - 1 - i) • TauCeti.hardyBasis i‖
                ≤ ∑ i ∈ Finset.range n, ‖ζ ^ (n - 1 - i) • TauCeti.hardyBasis i‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  rw [norm_smul, norm_pow, TauCeti.hardyBasis.orthonormal.1 i, mul_one]
                  exact pow_le_one₀ (norm_nonneg ζ) (mem_closedBall_zero_iff.mp hζ)
              _ = n := by simp
          nlinarith [norm_nonneg (∑ i ∈ Finset.range n, ζ ^ (n - 1 - i) • TauCeti.hardyBasis i)])⟩⟩

@[simp]
theorem coe_dirichletMonomial (n : ℕ) :
    ((dirichletMonomial hμ n : DirichletMeasureSpace μ hμ) : TauCeti.HardySpace) =
      TauCeti.hardyBasis n :=
  rfl

/-- The Szegő reproducing kernel `k_w` as an element of `D(μ)` for `w ∈ Metric.ball (0 : ℂ) 1`. -/
@[expose] def dirichletReproducingKernel (w : Metric.ball (0 : ℂ) 1) : DirichletMeasureSpace μ hμ :=
  ⟨TauCeti.HardySpace.reproducingKernel w, by
    have hae : ∀ᵐ ζ ∂μ, HasLocalDirichlet ζ (TauCeti.HardySpace.reproducingKernel w) :=
      (ae_iff.mpr hμ).mono fun ζ hζ ↦ hasLocalDirichlet_reproducingKernel w hζ
    have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
    have hpos : 0 < 1 - ‖(w : ℂ)‖ := sub_pos.mpr hw1
    let C : ℝ := ‖(w : ℂ)‖ / (1 - ‖(w : ℂ)‖) * ‖TauCeti.HardySpace.reproducingKernel w‖
    refine ⟨hae, (integrable_const (C ^ 2)).mono'
      ((aestronglyMeasurable_dirichletQuotient hμ hae).norm.pow 2) ?_⟩
    filter_upwards [ae_iff.mpr hμ] with ζ hζ
    rw [Real.norm_of_nonneg (sq_nonneg _), dirichletQuotient_reproducingKernel w hζ, norm_smul,
      norm_div, Complex.norm_conj]
    have hden : 1 - ‖(w : ℂ)‖ ≤ ‖1 - starRingEnd ℂ (w : ℂ) * ζ‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (w : ℂ) * ζ)
      rw [norm_one, norm_mul, Complex.norm_conj] at htri
      have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
      nlinarith [norm_nonneg (w : ℂ), norm_nonneg ζ]
    have hqle : ‖(w : ℂ)‖ / ‖1 - starRingEnd ℂ (w : ℂ) * ζ‖ *
        ‖TauCeti.HardySpace.reproducingKernel w‖ ≤ C :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (norm_nonneg _) hpos hden)
        (norm_nonneg _)
    have hnonneg : 0 ≤ ‖(w : ℂ)‖ / ‖1 - starRingEnd ℂ (w : ℂ) * ζ‖ *
        ‖TauCeti.HardySpace.reproducingKernel w‖ := by positivity
    nlinarith⟩

@[simp]
theorem coe_dirichletReproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    ((dirichletReproducingKernel hμ w : DirichletMeasureSpace μ hμ) : TauCeti.HardySpace) =
      TauCeti.HardySpace.reproducingKernel w :=
  rfl

lemma norm_dirichletEval_le_of_mem_ball_or_atom {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1 ∨ μ {ζ} ≠ 0) :
    ∃ C : ℝ, ∀ f : DirichletMeasureSpace μ hμ, ‖dirichletEval ζ f.1‖ ≤ C * ‖f‖ := by
  rcases hζ with hb | ha
  · refine ⟨(Real.sqrt (1 - ‖ζ‖ ^ 2))⁻¹, fun f ↦ ?_⟩
    rw [dirichletEval_of_mem_ball hb f.1, inv_mul_eq_div]
    calc ‖f.1.diskFunction ζ‖ ≤ ‖f.1‖ / Real.sqrt (1 - ‖ζ‖ ^ 2) :=
          f.1.norm_diskFunction_le (mem_ball_zero_iff.mp hb)
      _ ≤ ‖f‖ / Real.sqrt (1 - ‖ζ‖ ^ 2) := by
          gcongr
          exact (WithLp.norm_fst_le (x := WithLp.toLp 2 (f.1, dirichletQuotientLp hμ f))).trans_eq
            (norm_toEmbedLinear hμ f)
  · have hζcb : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
      by_contra hnot
      exact ha (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hμ)
    have hmpos : 0 < (μ {ζ}).toReal := ENNReal.toReal_pos ha (measure_ne_top μ {ζ})
    refine ⟨1 + 2 * Real.sqrt ((μ {ζ}).toReal)⁻¹, fun f ↦ ?_⟩
    have hloc : HasLocalDirichlet ζ f.1 := by
      by_contra hnot
      exact ha (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp f.2.1))
    have hfun : ∀ z ∈ ({ζ} : Set ℂ),
        ‖dirichletQuotient z f.1‖ ^ 2 = ‖dirichletQuotient ζ f.1‖ ^ 2 := fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
    have hset : ∫ z in ({ζ} : Set ℂ), ‖dirichletQuotient z f.1‖ ^ 2 ∂μ =
        (μ {ζ}).toReal * ‖dirichletQuotient ζ f.1‖ ^ 2 := by
      rw [setIntegral_congr_fun (measurableSet_singleton ζ) hfun, setIntegral_const,
        smul_eq_mul, Measure.real]
    have hq_sq : (μ {ζ}).toReal * ‖dirichletQuotient ζ f.1‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      calc (μ {ζ}).toReal * ‖dirichletQuotient ζ f.1‖ ^ 2
          = ∫ z in ({ζ} : Set ℂ), ‖dirichletQuotient z f.1‖ ^ 2 ∂μ := hset.symm
        _ ≤ ∫ z, ‖dirichletQuotient z f.1‖ ^ 2 ∂μ :=
            setIntegral_le_integral f.2.2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        _ ≤ ‖f‖ ^ 2 := by
            rw [norm_dirichletMeasureSpace_sq hμ f]
            linarith [sq_nonneg ‖f.1‖]
    have hq_norm : ‖dirichletQuotient ζ f.1‖ ≤ Real.sqrt ((μ {ζ}).toReal)⁻¹ * ‖f‖ := by
      have h1 : ‖dirichletQuotient ζ f.1‖ ^ 2 ≤ ((μ {ζ}).toReal)⁻¹ * ‖f‖ ^ 2 := by
        rw [inv_mul_eq_div, le_div_iff₀' hmpos]
        exact hq_sq
      calc ‖dirichletQuotient ζ f.1‖ = Real.sqrt (‖dirichletQuotient ζ f.1‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (((μ {ζ}).toReal)⁻¹ * ‖f‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt ((μ {ζ}).toReal)⁻¹ * ‖f‖ := by
            rw [Real.sqrt_mul (inv_nonneg.mpr hmpos.le), Real.sqrt_sq (norm_nonneg f)]
    have hdecomp := dirichletEval_spec hloc
    have hc_le : ‖dirichletEval ζ f.1‖ ≤ ‖f.1‖ + 2 * ‖dirichletQuotient ζ f.1‖ := by
      have h1 : dirichletEval ζ f.1 • TauCeti.hardyBasis 0 =
          f.1 - shiftSub ζ (dirichletQuotient ζ f.1) := eq_sub_of_add_eq hdecomp.symm
      calc ‖dirichletEval ζ f.1‖ = ‖dirichletEval ζ f.1 • TauCeti.hardyBasis 0‖ := by
            rw [norm_smul, TauCeti.hardyBasis.orthonormal.1 0, mul_one]
        _ = ‖f.1 - shiftSub ζ (dirichletQuotient ζ f.1)‖ := by rw [h1]
        _ ≤ ‖f.1‖ + ‖shiftSub ζ (dirichletQuotient ζ f.1)‖ := norm_sub_le _ _
        _ ≤ ‖f.1‖ + 2 * ‖dirichletQuotient ζ f.1‖ := by
            rw [shiftSub_apply]
            have hsub := norm_sub_le (TauCeti.hardyShift (dirichletQuotient ζ f.1))
              (ζ • dirichletQuotient ζ f.1)
            rw [TauCeti.norm_hardyShift_apply, norm_smul] at hsub
            have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζcb
            nlinarith [norm_nonneg (dirichletQuotient ζ f.1)]
    have hf1_le : ‖f.1‖ ≤ ‖f‖ :=
      (WithLp.norm_fst_le (x := WithLp.toLp 2 (f.1, dirichletQuotientLp hμ f))).trans_eq
        (norm_toEmbedLinear hμ f)
    calc ‖dirichletEval ζ f.1‖ ≤ ‖f‖ + 2 * (Real.sqrt ((μ {ζ}).toReal)⁻¹ * ‖f‖) := by linarith
      _ = (1 + 2 * Real.sqrt ((μ {ζ}).toReal)⁻¹) * ‖f‖ := by ring

/-- Bounded point evaluation `f ↦ dirichletEval ζ f` on `D(μ)` at interior points `ζ ∈ ball 0 1`
or atoms `μ {ζ} ≠ 0`. -/
@[expose] def dirichletEvalCLM (ζ : ℂ) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1 ∨ μ {ζ} ≠ 0) :
    DirichletMeasureSpace μ hμ →L[ℂ] ℂ :=
  have hζcb : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rcases hζ with hb | ha
    · exact Metric.ball_subset_closedBall hb
    · by_contra hnot
      exact ha (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hμ)
  have hloc (f : DirichletMeasureSpace μ hμ) : HasLocalDirichlet ζ f.1 := by
    rcases hζ with hb | ha
    · exact hasLocalDirichlet_of_mem_ball hb f.1
    · by_contra hnot
      exact ha (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp f.2.1))
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ dirichletEval ζ f.1
       map_add' := fun f g ↦ dirichletEval_add hζcb (hloc f) (hloc g)
       map_smul' := fun a f ↦ by
         simp only [RingHom.id_apply]
         exact dirichletEval_smul hζcb a (hloc f) } :
      DirichletMeasureSpace μ hμ →ₗ[ℂ] ℂ)
    (Classical.choose (norm_dirichletEval_le_of_mem_ball_or_atom hμ hζ))
    (Classical.choose_spec (norm_dirichletEval_le_of_mem_ball_or_atom hμ hζ))

@[simp]
theorem dirichletEvalCLM_apply (ζ : ℂ) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1 ∨ μ {ζ} ≠ 0)
    (f : DirichletMeasureSpace μ hμ) :
    dirichletEvalCLM hμ ζ hζ f = dirichletEval ζ f.1 :=
  rfl

/-- The Riesz reproducing kernel `κ_ζ ∈ D(μ)` representing point evaluation at `ζ` when
`ζ ∈ Metric.ball (0 : ℂ) 1` or `μ {ζ} ≠ 0`. -/
def dirichletPointKernel (ζ : ℂ) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1 ∨ μ {ζ} ≠ 0) :
    DirichletMeasureSpace μ hμ :=
  (InnerProductSpace.toDual ℂ (DirichletMeasureSpace μ hμ)).symm (dirichletEvalCLM hμ ζ hζ)

@[simp]
theorem inner_dirichletPointKernel (ζ : ℂ) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1 ∨ μ {ζ} ≠ 0)
    (f : DirichletMeasureSpace μ hμ) :
    ⟪dirichletPointKernel hμ ζ hζ, f⟫_ℂ = dirichletEval ζ f.1 := by
  rw [dirichletPointKernel, InnerProductSpace.toDual_symm_apply]
  exact dirichletEvalCLM_apply hμ ζ hζ f

end Operations

end DirichletMeasureSpace

end Papers.arxiv_2405_14694
