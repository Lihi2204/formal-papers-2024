module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order
public import Papers.arxiv_2403_16255.ConcentricCircles
public import Papers.arxiv_2403_16255.DiskInnerOuter
public import Papers.arxiv_2403_16255.MobiusAutomorphisms
public import Papers.arxiv_2403_16255.NevanlinnaAndBlaschke

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Papers.arxiv_2403_16255.InnerOuterFactorization
import Papers.arxiv_2403_16255.IntersectingCurves

/-!
# Phase Retrieval on Infinite Subsets of Disjoint Circles and Finite Blaschke Products

Meromorphic unimodularity on $\mathbb{T}$ from infinitely many points, phase retrieval on infinite
subsets of concentric and off-centre interior circles in $\mathbb{D}$, finite-subset inner
counterexamples, and finite Blaschke product uniqueness from $2N + 2M$ points on $r\mathbb{T}$,
formalizing the remainder of Subsection 2.2 of I. Chalendar and J. R. Partington, *Phase retrieval
on circles and lines* (`arXiv:2403.16255`, `phase_mar27.tex`) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.16255».norm_eq_one_on_sphere_of_meromorphicNFOn`,
  `Papers.«arxiv-2403.16255».norm_toMeromorphicNFOn_eq_one_on_sphere`,
  `Papers.«arxiv-2403.16255».norm_div_eq_one_on_sphere_of_analyticOnNhd`: meromorphic functions on
  a neighborhood of `Metric.sphere (0 : ℂ) 1` having unit modulus at infinitely many points of
  `Metric.sphere (0 : ℂ) 1` have no poles and unit modulus everywhere on `Metric.sphere (0 : ℂ) 1`.
- `Papers.«arxiv-2403.16255».eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_diskHardyOne`,
  `Papers.«arxiv-2403.16255».eq_circle_smul_of_eqOn_norm_infinite_subset_sphere_diskHardyOne`,
  `Papers.«arxiv-2403.16255».eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_nevanlinna`: phase
  retrieval on $\mathbb{T}$ together with an infinite subset of `Metric.sphere (0 : ℂ) r`
  (`0 < r < 1`) for $H^1(\mathbb{D})$ and the Nevanlinna class.
- `Papers.«arxiv-2403.16255».exists_psiOmegaAlpha_image_sphere_eq_sphere_general`,
  `Papers.«arxiv-2403.16255».eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_in_ball_diskHardyOne`
  : off-centre circle parametrization by $\Psi_{\omega, \alpha}$ and phase retrieval on an infinite
  subset of any interior Euclidean circle in $\mathbb{D}$ (together with the corresponding
  `IsInNevanlinnaClass` and $\Psi_{\omega, \alpha}(r\mathbb{T})$ variants).
- `Papers.«arxiv-2403.16255».finite_subset_inner_counterexample_of_inner`,
  `Papers.«arxiv-2403.16255».finite_subset_inner_counterexample`: inner functions agreeing on any
  finite subset `X ⊆ Metric.sphere (0 : ℂ) r` without differing by a unimodular constant.
- `Papers.«arxiv-2403.16255».eq_circle_mul_blaschkeProduct_of_eqOn_norm_sphere`: finite Blaschke
  products of degrees $M$ and $N$ with equal modulus at $2M + 2N$ distinct points of
  `Metric.sphere (0 : ℂ) r` (`0 < r < 1`) differ by a unimodular constant.

## Source correspondence

- Lemma 2.7 (`\label{lem:annulus}`, `phase_mar27.tex`, lines 355–381):
  `norm_eq_one_on_sphere_of_meromorphicNFOn`, `norm_toMeromorphicNFOn_eq_one_on_sphere`, and
  `norm_div_eq_one_on_sphere_of_analyticOnNhd`.
- Theorem 2.8 (`\label{thm:infsub}`, lines 387–409):
  `eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_diskHardyOne`,
  `eq_circle_smul_of_eqOn_norm_infinite_subset_sphere_diskHardyOne`, and
  `eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_nevanlinna`.
- Corollary 2.9 (`\label{cor:offcentre}`, lines 410–418) and circle parametrization note
  (lines 420–422):
  `eq_circle_mul_of_eqOn_norm_infinite_subset_psiOmegaAlpha_sphere_diskHardyOne`,
  `eq_circle_mul_of_eqOn_norm_infinite_subset_psiOmegaAlpha_sphere_nevanlinna`,
  `exists_psiOmegaAlpha_image_sphere_eq_sphere_general`,
  `eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_in_ball_diskHardyOne`, and
  `eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_in_ball_nevanlinna`.
- Remark 2.10 (lines 424–433): `finite_subset_inner_counterexample_of_inner` and
  `finite_subset_inner_counterexample`.
- Theorem 2.11 (`\label{thm:BPpolyeq}`, lines 438–470):
  `eq_circle_mul_blaschkeProduct_of_eqOn_norm_sphere`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2403_16255

/-! ### Shared Circle-Sequence and Product Helpers -/

section LocalHelpers

private lemma sphere_subset_ball_of_lt_one {r : ℝ} (hr : r < 1) :
    sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ by
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr

private lemma div_mem_sphere_one {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) :
    z / (r : ℂ) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.mp hz, div_self hr.ne']

private lemma mul_mem_ball_one {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / r)) :
    (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.le]
  simpa [mul_inv_cancel₀ hr.ne'] using
    (mul_lt_mul_iff_of_pos_left hr).mpr (mem_ball_zero_iff.mp hw : ‖w‖ < 1 / r)

private lemma norm_sq_ofReal_eq_mul_conj (z : ℂ) :
    (((‖z‖ : ℝ) : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]

private lemma infinite_ball_zero_one : (ball (0 : ℂ) 1).Infinite := by
  refine (infinite_range_of_injective (f := fun n : ℕ ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ))
    fun _ _ hmn ↦ Nat.cast_injective
      (add_right_cancel (inv_injective (ofReal_injective hmn)))).mono ?_
  rintro _ ⟨n, rfl⟩
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]
  exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma exp_ofReal_mul_I_eq_iff_of_lt_two_pi {x y : ℝ}
    (hx0 : 0 ≤ x) (hx : x < 2 * Real.pi) (hy0 : 0 ≤ y) (hy : y < 2 * Real.pi) :
    exp ((x : ℂ) * I) = exp ((y : ℂ) * I) ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨j, hj⟩ := exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hj
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_im, I_re, intCast_im, intCast_re, re_ofNat,
    im_ofNat, add_im, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
  have hj0 : j = 0 := by
    rcases lt_trichotomy j 0 with hjneg | rfl | hjpos
    · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hjneg
      nlinarith [Real.pi_pos]
    · rfl
    · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
      nlinarith [Real.pi_pos]
  subst hj0; simpa using him

private def circleRotSeq (w₀ : ℂ) (n : ℕ) : ℂ :=
  w₀ * exp (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I)

private lemma norm_circleRotSeq (w₀ : ℂ) (n : ℕ) : ‖circleRotSeq w₀ n‖ = ‖w₀‖ := by
  dsimp [circleRotSeq]; rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

private lemma inv_nat_add_one_lt_two_pi (k : ℕ) : ((k : ℝ) + 1)⁻¹ < 2 * Real.pi := by
  have : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith [Real.two_le_pi]

private lemma circleRotSeq_injective {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    Function.Injective (circleRotSeq w₀) := fun _ _ hmn ↦
  Nat.cast_injective (add_right_cancel (inv_injective
    ((exp_ofReal_mul_I_eq_iff_of_lt_two_pi (by positivity) (inv_nat_add_one_lt_two_pi _)
      (by positivity) (inv_nat_add_one_lt_two_pi _)).mp (mul_left_cancel₀ hw₀ hmn))))

private lemma tendsto_circleRotSeq (w₀ : ℂ) : Tendsto (circleRotSeq w₀) atTop (𝓝 w₀) := by
  unfold circleRotSeq
  have harg : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 0) := by
    simpa [one_div] using
      (continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
  simpa [one_div] using
    (tendsto_const_nhds (x := w₀)).mul (continuous_exp.continuousAt.tendsto.comp harg)

private lemma norm_multiset_prod_map {α : Type*} (A : Multiset α) (f : α → ℂ) :
    ‖(A.map f).prod‖ = (A.map fun a ↦ ‖f a‖).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {a z : ℂ} (ha : a ∈ A) (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - starRingEnd ℂ a * z ≠ 0 := by
  intro h0
  have h1 : ‖starRingEnd ℂ a * z‖ = 1 := by
    have : starRingEnd ℂ a * z = 1 := by linear_combination -h0
    rw [this, norm_one]
  rw [norm_mul, norm_conj] at h1
  nlinarith [hA a ha, mem_closedBall_zero_iff.mp hz, norm_nonneg a, norm_nonneg z]

private lemma isInnerFunction_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hA0 : A ≠ 0) :
    IsInnerFunction (blaschkeProduct u A) := by
  rcases Multiset.exists_mem_of_ne_zero hA0 with ⟨a, ha⟩
  have hdisk := isDiskInner_blaschkeProduct u hA
  rcases isDiskInner_iff_isInnerFunction_or_const.mp hdisk with hinner | ⟨c, hc⟩
  · exact hinner
  · exfalso
    have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hA a ha)
    have h0 : blaschkeProduct u A a = 0 :=
      (blaschkeProduct_eq_zero_iff u hA ha_ball).2 ha
    rw [hc a ha_ball] at h0
    exact Circle.coe_ne_zero c h0

private lemma analyticOnNhd_blaschkeProduct_closedBall (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    AnalyticOnNhd ℂ (blaschkeProduct u A) (closedBall (0 : ℂ) 1) := by
  intro z hz
  rw [funext (blaschkeProduct_def u A)]
  refine ((analyticAt_const (v := (u : ℂ))).mul ?_).congr (Eventually.of_forall fun _ ↦ rfl)
  induction A using Multiset.induction_on with
  | empty => simp [analyticAt_const]
  | cons a s ih =>
    have ha := one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA
      (Multiset.mem_cons_self a s) hz
    have hfac : AnalyticAt ℂ (blaschkeFactor a) z := by
      rw [funext (blaschkeFactor_def a)]
      exact (analyticAt_id.sub analyticAt_const).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) ha
    have hs : IsUnitDiscBlaschkeZeros s := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact hfac.mul (ih hs)

private lemma eq_circle_mul_of_inner_reduction {f g : ℂ → ℂ} {X : Set ℂ}
    (hred : (∀ z ∈ ball (0 : ℂ) 1, f z = 0 ∧ g z = 0) ∨
      ∃ I₁ I₂ : ℂ → ℂ, IsInnerFunction I₁ ∧ IsInnerFunction I₂ ∧
        (∀ z ∈ X, ‖I₁ z‖ = ‖I₂ z‖) ∧
        ∀ c : Circle, (∀ z ∈ ball (0 : ℂ) 1, I₁ z = (c : ℂ) * I₂ z) →
          ∀ z ∈ ball (0 : ℂ) 1, f z = (c : ℂ) * g z)
    (hinner : ∀ {I₁ I₂ : ℂ → ℂ}, IsInnerFunction I₁ → IsInnerFunction I₂ →
      (∀ z ∈ X, ‖I₁ z‖ = ‖I₂ z‖) → ∃ c : Circle, ∀ z ∈ ball (0 : ℂ) 1, I₁ z = (c : ℂ) * I₂ z) :
    ∃ c : Circle, ∀ z ∈ ball (0 : ℂ) 1, f z = (c : ℂ) * g z := by
  rcases hred with hzero | ⟨I₁, I₂, hI₁, hI₂, hI_norm, hI_imp⟩
  · exact ⟨1, fun z hz ↦ by rw [(hzero z hz).1, (hzero z hz).2, mul_zero]⟩
  · obtain ⟨c, hc⟩ := hinner hI₁ hI₂ hI_norm; exact ⟨c, hI_imp c hc⟩

end LocalHelpers

/-! ### Unimodularity on $\mathbb{T}$ from Infinitely Many Points -/

section MeromorphicUnitCircle

private lemma exists_accPt_and_compl_accPt_on_sphere {X : Set ℂ}
    (hX_sub : X ⊆ sphere (0 : ℂ) 1) (hX_closed : IsClosed X)
    (hX_inf : X.Infinite) (hX_ne : X ≠ sphere (0 : ℂ) 1) :
    ∃ z₀ ∈ X, ∃ (u v : ℕ → ℂ), (∀ n, u n ∈ X ∧ u n ≠ z₀) ∧ Tendsto u atTop (𝓝 z₀) ∧
      (∀ n, v n ∈ sphere (0 : ℂ) 1 \ X) ∧ Tendsto v atTop (𝓝 z₀) := by
  obtain ⟨z₁, _, hz₁_acc⟩ := hX_inf.exists_accPt_of_subset_isCompact (isCompact_sphere 0 1) hX_sub
  have hz₁_X : z₁ ∈ X :=
    hX_closed.mem_of_nhdsWithin_neBot (accPt_iff_clusterPt.mp hz₁_acc).of_inf_right.neBot
  let γ : ℝ → ℂ := fun t ↦ exp ((t : ℂ) * I)
  have hγ_surj : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t : ℝ, γ t = z := fun z hz ↦ ⟨arg z, by
    have h1 := norm_mul_exp_arg_mul_I z
    rwa [mem_sphere_zero_iff_norm.mp hz, ofReal_one, one_mul] at h1⟩
  have hγ_sub_ne : ∀ {t d : ℝ}, 0 < d → d < 2 * Real.pi → γ (t - d) ≠ γ t := by
    intro t d hd0 hd2 hγeq; dsimp [γ] at hγeq
    have hd_eq : (t : ℂ) = ((t - d : ℝ) : ℂ) + (d : ℂ) := by
      exact_mod_cast (sub_add_cancel t d).symm
    have h1 : exp (((t : ℝ) : ℂ) * I) = exp (((t : ℝ) : ℂ) * I) * exp ((d : ℂ) * I) := by
      conv_lhs => rw [hd_eq, add_mul, exp_add, hγeq]
    have hexp : exp ((d : ℂ) * I) = exp (((0 : ℝ) : ℂ) * I) := by
      simpa using mul_left_cancel₀ (exp_ne_zero _) (h1.symm.trans (mul_one _).symm)
    linarith [(exp_ofReal_mul_I_eq_iff_of_lt_two_pi hd0.le hd2 le_rfl (by positivity)).mp hexp]
  let E : Set ℝ := γ ⁻¹' X
  have hE_closed : IsClosed E := hX_closed.preimage (by fun_prop)
  obtain ⟨t₁', ht₁'⟩ := hγ_surj z₁ (hX_sub hz₁_X)
  obtain ⟨z₂, hz₂_sph, hz₂_notX⟩ : (sphere (0 : ℂ) 1 \ X).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hX_ne (Subset.antisymm hX_sub hemp)
  obtain ⟨t₂, ht₂⟩ := hγ_surj z₂ hz₂_sph
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt ((t₁' - t₂) / (2 * Real.pi))
  let t₁ : ℝ := t₁' - (k : ℝ) * (2 * Real.pi)
  have ht₁_lt_t₂ : t₁ < t₂ := by dsimp [t₁]; rw [div_lt_iff₀ (by positivity)] at hk; linarith
  have hγ_t₁ : γ t₁ = z₁ := by
    dsimp [γ, t₁] at ht₁' ⊢
    rw [show exp ((((t₁' - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * I) = exp ((t₁' : ℂ) * I) by
      rw [exp_eq_exp_iff_exists_int]; exact ⟨-(k : ℤ), by push_cast; ring⟩, ht₁']
  let J : Set ℝ := {t ∈ Icc t₁ t₂ | Icc t₁ t ⊆ E}
  have hJ_closed : IsClosed J := by
    have hJ_eq : J = (Icc t₁ t₂ ∩ E) \ ⋃ s ∈ Ici t₁ \ E, Ioi s := by
      ext t; simp only [J, mem_inter_iff, mem_iUnion, mem_Ici, mem_Ioi, exists_prop,
        mem_ofPred_eq, Set.mem_sdiff]
      refine ⟨fun ⟨ht, hsub⟩ ↦ ⟨⟨ht, hsub ⟨ht.1, le_rfl⟩⟩, fun ⟨s, ⟨hs1, hsE⟩, hst⟩ ↦
        hsE (hsub ⟨hs1, hst.le⟩)⟩, fun ⟨⟨ht, htE⟩, hno⟩ ↦ ⟨ht, fun s ⟨hs1, hst⟩ ↦ ?_⟩⟩
      by_contra hsE; rcases lt_or_eq_of_le hst with hlt | rfl
      · exact hno ⟨s, ⟨hs1, hsE⟩, hlt⟩
      · exact hsE htE
    rw [hJ_eq]; exact (isClosed_Icc.inter hE_closed).sdiff (isOpen_biUnion fun _ _ ↦ isOpen_Ioi)
  let t₀ : ℝ := sSup J; have hJ_bdd : BddAbove J := ⟨t₂, fun _ hx ↦ hx.1.2⟩
  have ht₀_mem : t₀ ∈ J := hJ_closed.csSup_mem ⟨t₁, ⟨le_rfl, ht₁_lt_t₂.le⟩, fun s hs ↦ by
      rw [le_antisymm hs.2 hs.1]; simp [E, hγ_t₁, hz₁_X]⟩ hJ_bdd
  have ht₀_lt_t₂ : t₀ < t₂ := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦
    hz₂_notX (ht₂ ▸ (h ▸ ht₀_mem.2 ⟨ht₀_mem.1.1, le_rfl⟩ : t₂ ∈ E))
  have hs_exists : ∀ n : ℕ, ∃ s : ℝ, s ∈ Ioo t₀ (t₀ + (t₂ - t₀) / ((n : ℝ) + 1)) ∧ s ∉ E := by
    intro n; let b : ℝ := min t₂ (t₀ + (t₂ - t₀) / ((n : ℝ) + 2))
    have ht₀_lt_b : t₀ < b := lt_min ht₀_lt_t₂
      (by linarith [div_pos (sub_pos.mpr ht₀_lt_t₂) (by positivity : (0 : ℝ) < (n : ℝ) + 2)])
    obtain ⟨s, hs_icc, hs_notE⟩ := Set.not_subset.mp fun hsub ↦
      (le_csSup hJ_bdd ⟨⟨ht₀_mem.1.1.trans ht₀_lt_b.le, min_le_left _ _⟩, hsub⟩).not_gt ht₀_lt_b
    have hlt_step : (t₂ - t₀) / ((n : ℝ) + 2) < (t₂ - t₀) / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_left (sub_pos.mpr ht₀_lt_t₂) (by positivity) (by linarith)
    exact ⟨s, ⟨lt_of_not_ge fun hle ↦ hs_notE (ht₀_mem.2 ⟨hs_icc.1, hle⟩),
      lt_of_le_of_lt (hs_icc.2.trans (min_le_right _ _)) (by linarith)⟩, hs_notE⟩
  choose s hs_mem hs_notE using hs_exists
  let z₀ : ℂ := γ t₀; have hz₀_X : z₀ ∈ X := ht₀_mem.2 ⟨ht₀_mem.1.1, le_rfl⟩
  have hv_lim : Tendsto (fun n ↦ γ (s n)) atTop (𝓝 z₀) := by
    have htop_lim : Tendsto (fun n : ℕ ↦ t₀ + (t₂ - t₀) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 t₀) := by
      simpa [mul_zero, add_zero] using Tendsto.add tendsto_const_nhds
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t₂ - t₀))
    exact (by fun_prop : Continuous γ).continuousAt.tendsto.comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_lim
        (fun n ↦ (hs_mem n).1.le) (fun n ↦ by simpa [div_eq_mul_inv] using (hs_mem n).2.le))
  rcases eq_or_lt_of_le ht₀_mem.1.1 with ht₀_eq | ht₁_lt_t₀
  · have hz₀_eq : z₀ = z₁ := by dsimp [z₀]; rw [← ht₀_eq, hγ_t₁]
    subst hz₀_eq
    have : (𝓝[≠] z₀ ⊓ 𝓟 X).NeBot := by
      rw [nhdsWithin, inf_assoc]; exact (accPt_iff_clusterPt.mp hz₁_acc).neBot
    obtain ⟨u, hu_lim⟩ := exists_seq_tendsto (𝓝[≠] z₀ ⊓ 𝓟 X)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Filter.inter_mem
      ((tendsto_inf.mp hu_lim).1 self_mem_nhdsWithin)
      ((tendsto_inf.mp hu_lim).2 (mem_principal_self X)))
    exact ⟨z₀, hz₀_X, fun n ↦ u (n + N₀), fun n ↦ γ (s n),
      fun n ↦ ⟨(hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2,
        (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1⟩,
      ((tendsto_inf.mp hu_lim).1.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N₀),
      fun n ↦ ⟨mem_sphere_zero_iff_norm.mpr (norm_exp_ofReal_mul_I _), hs_notE n⟩, hv_lim⟩
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t₀ - t₁) / (2 * Real.pi))
    let d_seq : ℕ → ℝ := fun n ↦ (t₀ - t₁) / ((n + N₀ : ℕ) + 2 : ℝ)
    have hd_pos : ∀ n : ℕ, 0 < d_seq n := fun _ ↦ div_pos (sub_pos.mpr ht₁_lt_t₀) (by positivity)
    have hr_ne : ∀ n : ℕ, γ (t₀ - d_seq n) ≠ z₀ := fun n ↦ hγ_sub_ne (hd_pos n) <| by
      dsimp [d_seq]; rw [div_lt_iff₀ (by positivity)] at hN₀ ⊢
      have hNle : (N₀ : ℝ) ≤ (n + N₀ : ℕ) + 2 := by
        exact_mod_cast Nat.le_add_right_of_le (Nat.le_add_left N₀ n)
      nlinarith [Real.pi_pos]
    have h0 : Tendsto d_seq atTop (𝓝 0) := by
      have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat (N₀ + 1))).const_mul (t₀ - t₁)
      rw [mul_zero] at h1; exact h1.congr fun n ↦ by
        dsimp [d_seq, Function.comp]; simp only [Nat.cast_add, div_eq_mul_inv]; ring
    have hd_le : ∀ n : ℕ, t₁ ≤ t₀ - d_seq n := fun n ↦ by
      have hdiv := div_le_self (sub_nonneg.mpr ht₁_lt_t₀.le)
        (by linarith : (1 : ℝ) ≤ (n + N₀ : ℕ) + 2)
      dsimp [d_seq]; linarith
    exact ⟨z₀, hz₀_X, fun n ↦ γ (t₀ - d_seq n), fun n ↦ γ (s n),
      fun n ↦ ⟨ht₀_mem.2 ⟨hd_le n, by linarith [hd_pos n]⟩, hr_ne n⟩,
      (by fun_prop : Continuous γ).continuousAt.tendsto.comp
        (by simpa using Tendsto.sub tendsto_const_nhds h0),
      fun n ↦ ⟨mem_sphere_zero_iff_norm.mpr (norm_exp_ofReal_mul_I _), hs_notE n⟩, hv_lim⟩

private lemma not_analyticAt_of_norm_eq_one_and_ne_one_seq {F : ℂ → ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (hF_an : AnalyticAt ℂ F z₀) (hFz₀ : ‖F z₀‖ = 1)
    {u v : ℕ → ℂ}
    (hu_sph : ∀ n, u n ∈ sphere (0 : ℂ) 1) (hu_ne : ∀ n, u n ≠ z₀)
    (hu_lim : Tendsto u atTop (𝓝 z₀)) (hu_norm : ∀ n, ‖F (u n)‖ = 1)
    (hv_sph : ∀ n, v n ∈ sphere (0 : ℂ) 1)
    (hv_lim : Tendsto v atTop (𝓝 z₀)) (hv_norm : ∀ n, ‖F (v n)‖ ≠ 1) : False := by
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp hz₀; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hFz₀_ne : F z₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hFz₀; exact zero_ne_one hFz₀
  let φ : ℂ → ℂ := fun w ↦ z₀ * ((1 + I * w) / (1 - I * w))
  have hφ_an : AnalyticAt ℂ φ 0 := (analyticAt_const (v := z₀)).mul
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by simp))
  let ψ : ℂ → ℂ := fun ζ ↦ -I * ((ζ - F z₀) / (ζ + F z₀))
  have hψ_an : AnalyticAt ℂ ψ (F z₀) := (analyticAt_const (v := -I)).mul
    ((analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) fun h0 ↦
      mul_ne_zero two_ne_zero hFz₀_ne (by linear_combination h0 : (2 : ℂ) * F z₀ = 0))
  have h_cayley_im : ∀ {ζ w₀ : ℂ}, ‖w₀‖ = 1 → ζ + w₀ ≠ 0 →
      ((-I * ((ζ - w₀) / (ζ + w₀))).im = 0 ↔ ‖ζ‖ = 1) := by
    intro ζ w₀ hw₀ hden
    have him : (-I * ((ζ - w₀) / (ζ + w₀))).im = -((ζ - w₀) / (ζ + w₀)).re := by simp
    have hre : ((ζ - w₀) / (ζ + w₀)).re = (‖ζ‖ ^ 2 - 1) / ‖ζ + w₀‖ ^ 2 := by
      rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
        normSq_eq_norm_sq, div_eq_mul_inv]
      congr 1
      have hw₀_sq : w₀.re ^ 2 + w₀.im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw₀, one_pow]
      have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      simp only [sub_re, sub_im, add_re, add_im, mul_re, conj_re, conj_im]
      linear_combination hζ_sq - hw₀_sq
    rw [him, hre, neg_eq_zero, div_eq_zero_iff,
      or_iff_left (sq_pos_of_pos (norm_pos_iff.mpr hden)).ne', sub_eq_zero]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg ζ], fun h ↦ by rw [h, one_pow]⟩
  let cayley : ℂ → ℝ := fun z ↦ (-I * ((z - z₀) / (z + z₀))).re
  have hcayley_spec : ∀ z ∈ sphere (0 : ℂ) 1, z + z₀ ≠ 0 →
      (cayley z : ℂ) = -I * ((z - z₀) / (z + z₀)) ∧ φ (cayley z : ℂ) = z := by
    intro z hz hden
    have hw_eq : (cayley z : ℂ) = -I * ((z - z₀) / (z + z₀)) := Complex.ext rfl
      ((h_cayley_im (mem_sphere_zero_iff_norm.mp hz₀) hden).mpr
        (mem_sphere_zero_iff_norm.mp hz)).symm
    refine ⟨hw_eq, ?_⟩; dsimp [φ]; rw [hw_eq, ← mul_assoc, show I * (-I) = 1 by simp, one_mul]
    field_simp [hden, hz₀_ne]; ring
  have hadd_ne : ∀ {x : ℕ → ℂ} {w₀ : ℂ}, w₀ ≠ 0 → Tendsto x atTop (𝓝 w₀) →
      ∀ᶠ n in atTop, x n + w₀ ≠ 0 := fun {x w₀} hw₀ hx ↦
    (by simpa [two_mul] using hx.add tendsto_const_nhds :
      Tendsto (fun n ↦ x n + w₀) atTop (𝓝 ((2 : ℂ) * w₀))).eventually_ne
      (mul_ne_zero two_ne_zero hw₀)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hadd_ne hz₀_ne hu_lim).and ((hadd_ne hz₀_ne hv_lim).and
    ((hadd_ne hFz₀_ne (hF_an.continuousAt.tendsto.comp hu_lim)).and
      (hadd_ne hFz₀_ne (hF_an.continuousAt.tendsto.comp hv_lim)))))
  let a : ℕ → ℝ := fun n ↦ cayley (u (n + N₀)); let b : ℕ → ℝ := fun n ↦ cayley (v (n + N₀))
  have hcayley_lim : ∀ {x : ℕ → ℂ}, Tendsto x atTop (𝓝 z₀) →
      Tendsto (fun n ↦ cayley (x (n + N₀))) atTop (𝓝 0) := fun {x} hx ↦ by
    have hnum : Tendsto (fun n ↦ x (n + N₀) - z₀) atTop (𝓝 (z₀ - z₀)) :=
      (hx.comp (tendsto_add_atTop_nat N₀)).sub tendsto_const_nhds
    have hden : Tendsto (fun n ↦ x (n + N₀) + z₀) atTop (𝓝 ((2 : ℂ) * z₀)) := by
      simpa [two_mul] using (hx.comp (tendsto_add_atTop_nat N₀)).add tendsto_const_nhds
    have h1 := Tendsto.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ -I) atTop (𝓝 (-I)))
      (hnum.div hden (mul_ne_zero two_ne_zero hz₀_ne))
    simp only [sub_self, zero_div, mul_zero] at h1
    exact (continuous_re.continuousAt.tendsto.comp h1).congr fun _ ↦ rfl
  let h : ℂ → ℂ := fun w ↦ ψ (F (φ w))
  have hφ_zero : φ 0 = z₀ := by simp [φ]
  have hh_an : AnalyticAt ℂ h 0 :=
    hψ_an.comp_of_eq (hF_an.comp_of_eq hφ_an hφ_zero) (by rw [hφ_zero])
  have ha_phi : ∀ n, φ (a n : ℂ) = u (n + N₀) := fun n ↦
    (hcayley_spec _ (hu_sph (n + N₀)) (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1).2
  have hb_phi : ∀ n, φ (b n : ℂ) = v (n + N₀) := fun n ↦
    (hcayley_spec _ (hv_sph (n + N₀)) (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.1).2
  have hderiv_real : ∀ k : ℕ, (iteratedDeriv k h 0).im = 0 := fun k ↦ by
    simpa using iteratedDeriv_comp_exp_mul_I_im_eq_zero h hh_an 0 a
      (fun n ha0 ↦ hu_ne (n + N₀) (by
        have h1 := ha_phi n
        rw [show a n = 0 from ha0, ofReal_zero, hφ_zero] at h1
        exact h1.symm))
      (hcayley_lim hu_lim)
      (fun n ↦ by
        dsimp only [h]; simp only [ofReal_zero, zero_mul, exp_zero, mul_one]; rw [ha_phi n]
        exact (h_cayley_im hFz₀ (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.2.1).mpr
          (hu_norm (n + N₀))) k
  obtain ⟨r_ps, hr_ps⟩ := hh_an.hasFPowerSeriesAt
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp
    (((continuous_ofReal.continuousAt.tendsto.comp (hcayley_lim hv_lim)).congr
      (fun _ ↦ rfl) : Tendsto (fun n : ℕ ↦ (b n : ℂ)) atTop (𝓝 0)).eventually
        (eball_mem_nhds 0 hr_ps.r_pos))
  have hsum_im := continuous_im.continuousAt.tendsto.comp
    (hr_ps.hasSum (y := (b n₁ : ℂ)) (by simpa using hn₁ n₁ le_rfl)).tendsto_sum_nat
  rw [zero_add] at hsum_im
  refine hv_norm (n₁ + N₀)
    ((h_cayley_im hFz₀ (hN₀ (n₁ + N₀) (Nat.le_add_left N₀ n₁)).2.2.2).mp ?_)
  dsimp only [Function.comp_apply]
  rw [← hb_phi n₁]; change (h (b n₁ : ℂ)).im = 0
  refine tendsto_nhds_unique (hsum_im.congr fun m ↦ ?_) tendsto_const_nhds
  dsimp only [Function.comp_apply]; rw [im_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul]
  rw [show iteratedDeriv k h 0 / (k.factorial : ℂ) * (b n₁ : ℂ) ^ k =
      ((((b n₁) ^ k * (k.factorial : ℝ)⁻¹ : ℝ) : ℂ)) * iteratedDeriv k h 0 by
    rw [div_eq_mul_inv]; push_cast; ring, im_ofReal_mul, hderiv_real k, mul_zero]

/-- If `F` is meromorphic in normal form on a neighborhood of `Metric.sphere (0 : ℂ) 1`
(`MeromorphicNFOn F (Metric.sphere (0 : ℂ) 1)`) and `{z ∈ Metric.sphere (0 : ℂ) 1 | ‖F z‖ = 1}` is
infinite, then `F` is analytic and satisfies `‖F z‖ = 1` everywhere on `Metric.sphere (0 : ℂ) 1`. -/
theorem norm_eq_one_on_sphere_of_meromorphicNFOn {F : ℂ → ℂ}
    (hF : MeromorphicNFOn F (Metric.sphere (0 : ℂ) 1))
    (hinf : {z ∈ Metric.sphere (0 : ℂ) 1 | ‖F z‖ = 1}.Infinite) :
    AnalyticOnNhd ℂ F (Metric.sphere (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖F z‖ = 1 := by
  let X : Set ℂ := {z ∈ sphere (0 : ℂ) 1 | ‖F z‖ = 1}
  have hX_sub : X ⊆ sphere (0 : ℂ) 1 := fun _ hz ↦ hz.1
  have hcl_an : ∀ z ∈ closure X, AnalyticAt ℂ F z := fun z hz_cl ↦ by
    have hz_sph : z ∈ sphere (0 : ℂ) 1 :=
      (isClosed_sphere (x := (0 : ℂ)) (ε := 1)).closure_subset_iff.mpr hX_sub hz_cl
    rcases meromorphicNFAt_iff_analyticAt_or.mp (hF hz_sph) with han | ⟨_, ho, hFz0⟩
    · exact han
    · exfalso
      obtain ⟨w, hw_nhds, hw_X⟩ := mem_closure_iff_nhds.mp hz_cl _
        (eventually_nhdsWithin_iff.mp ((tendsto_norm_atTop_iff_cobounded.mpr
          (tendsto_cobounded_of_meromorphicOrderAt_neg ho)).eventually (eventually_gt_atTop 1)))
      by_cases hw_eq : w = z
      · subst hw_eq; have h1 := hw_X.2; rw [hFz0, norm_zero] at h1; exact zero_ne_one h1
      · have h1 := hw_nhds hw_eq; rw [hw_X.2] at h1; exact lt_irrefl 1 h1
  have hX_closed : IsClosed X := by
    rw [← closure_eq_iff_isClosed]; refine Subset.antisymm (fun z hz_cl ↦ ?_) subset_closure
    have hz_sph : z ∈ sphere (0 : ℂ) 1 :=
      (isClosed_sphere (x := (0 : ℂ)) (ε := 1)).closure_subset_iff.mpr hX_sub hz_cl
    obtain ⟨x, hx_mem, hx_lim⟩ := mem_closure_iff_seq_limit.mp hz_cl
    exact ⟨hz_sph, tendsto_nhds_unique ((hcl_an z hz_cl).continuousAt.tendsto.comp
      hx_lim).norm (tendsto_const_nhds.congr fun n ↦ (hx_mem n).2.symm)⟩
  have hX_eq : X = sphere (0 : ℂ) 1 := by
    by_contra hne
    obtain ⟨z₀, hz₀_X, u, v, hu_mem, hu_lim, hv_mem, hv_lim⟩ :=
      exists_accPt_and_compl_accPt_on_sphere hX_sub hX_closed hinf hne
    exact not_analyticAt_of_norm_eq_one_and_ne_one_seq hz₀_X.1
      (hcl_an z₀ (subset_closure hz₀_X)) hz₀_X.2
      (fun n ↦ (hu_mem n).1.1) (fun n ↦ (hu_mem n).2) hu_lim (fun n ↦ (hu_mem n).1.2)
      (fun n ↦ (hv_mem n).1) hv_lim (fun n h1 ↦ (hv_mem n).2 ⟨(hv_mem n).1, h1⟩)
  exact ⟨fun z hz ↦ hcl_an z (subset_closure (hX_eq ▸ hz)), fun z hz ↦ (hX_eq ▸ hz).2⟩

/-- General `MeromorphicOn` formulation of Lemma 2.7 via `toMeromorphicNFOn`: if `F` is meromorphic
on `U` (`Metric.sphere (0 : ℂ) 1 ⊆ U`) and its normal form `toMeromorphicNFOn F U` has unit modulus
at infinitely many points of `Metric.sphere (0 : ℂ) 1`, then `F` has nonnegative meromorphic order
everywhere on `Metric.sphere (0 : ℂ) 1` and `toMeromorphicNFOn F U` is analytic and unimodular on
`Metric.sphere (0 : ℂ) 1`. -/
theorem norm_toMeromorphicNFOn_eq_one_on_sphere {U : Set ℂ}
    (hsph : Metric.sphere (0 : ℂ) 1 ⊆ U) {F : ℂ → ℂ} (hF : MeromorphicOn F U)
    (hinf : {z ∈ Metric.sphere (0 : ℂ) 1 | ‖toMeromorphicNFOn F U z‖ = 1}.Infinite) :
    (∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ meromorphicOrderAt F z) ∧
      AnalyticOnNhd ℂ (toMeromorphicNFOn F U) (Metric.sphere (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖toMeromorphicNFOn F U z‖ = 1 := by
  obtain ⟨han, hnorm⟩ := norm_eq_one_on_sphere_of_meromorphicNFOn
    (fun z hz ↦ meromorphicNFOn_toMeromorphicNFOn F U (hsph hz)) hinf
  refine ⟨fun z hz ↦ ?_, han, hnorm⟩
  rw [← meromorphicOrderAt_toMeromorphicNFOn hF (hsph hz)]
  exact (han z hz).meromorphicOrderAt_nonneg

/-- Analytic-quotient formulation of Lemma 2.7: if `h₁, h₂` are analytic on a neighborhood of
`Metric.sphere (0 : ℂ) 1` and `{z ∈ Metric.sphere (0 : ℂ) 1 | h₂ z ≠ 0 ∧ ‖h₁ z / h₂ z‖ = 1}` is
infinite, then `h₁ / h₂` has no poles on `Metric.sphere (0 : ℂ) 1` and `‖h₁ z / h₂ z‖ = 1` whenever
`h₂ z ≠ 0`. -/
theorem norm_div_eq_one_on_sphere_of_analyticOnNhd {h₁ h₂ : ℂ → ℂ}
    (hh₁ : AnalyticOnNhd ℂ h₁ (Metric.sphere (0 : ℂ) 1))
    (hh₂ : AnalyticOnNhd ℂ h₂ (Metric.sphere (0 : ℂ) 1))
    (hinf : {z ∈ Metric.sphere (0 : ℂ) 1 | h₂ z ≠ 0 ∧ ‖h₁ z / h₂ z‖ = 1}.Infinite) :
    (∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ meromorphicOrderAt (fun w ↦ h₁ w / h₂ w) z) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, h₂ z ≠ 0 → ‖h₁ z / h₂ z‖ = 1 := by
  let F : ℂ → ℂ := fun w ↦ h₁ w / h₂ w
  have hF_mero : MeromorphicOn F (sphere (0 : ℂ) 1) := hh₁.meromorphicOn.div hh₂.meromorphicOn
  have heq_nz : ∀ z ∈ sphere (0 : ℂ) 1, h₂ z ≠ 0 →
      toMeromorphicNFOn F (sphere (0 : ℂ) 1) z = h₁ z / h₂ z := fun z hz h2 ↦ by
    have han : AnalyticAt ℂ F z := (hh₁ z hz).div (hh₂ z hz) h2
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hF_mero hz,
      congrFun (toMeromorphicNFAt_eq_self.mpr han.meromorphicNFAt) z]
  have hinf_nf : {z ∈ sphere (0 : ℂ) 1 | ‖toMeromorphicNFOn F (sphere (0 : ℂ) 1) z‖ = 1}.Infinite :=
    by
      refine hinf.mono ?_
      rintro z ⟨hz, h2, hn⟩
      exact ⟨hz, by rw [heq_nz z hz h2]; exact hn⟩
  obtain ⟨hord, _, hnorm⟩ := norm_toMeromorphicNFOn_eq_one_on_sphere Subset.rfl hF_mero hinf_nf
  exact ⟨hord, fun z hz h2 ↦ by rw [← heq_nz z hz h2]; exact hnorm z hz⟩

end MeromorphicUnitCircle

/-! ### Infinite Subsets of Concentric and Off-Centre Circles -/

section InfiniteSubsetsAndOffCentreCircles

private lemma exists_mem_ball_ne_zero_of_isInnerFunction {I : ℂ → ℂ}
    (hI : IsInnerFunction I) : ∃ z₀ ∈ ball (0 : ℂ) 1, I z₀ ≠ 0 := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  obtain ⟨ξ, hξ, w, hw, hlim⟩ := (ae_mem_unitCircleSet.and hI.ae_radial_limit).exists
  obtain ⟨s, hs_ne, hs⟩ := ((hlim.eventually_ne fun h0 ↦ by
    have h1 := mem_unitCircleSet_iff.mp hw; rw [h0, norm_zero] at h1; exact zero_ne_one h1).and
    (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact ⟨(s : ℂ) * ξ, by rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1.le,
    mem_unitCircleSet_iff.mp hξ, mul_one]; exact hs.2, hs_ne⟩

private lemma eq_circle_mul_of_isInnerFunction_eqOn_infinite_subset_sphere {I₁ I₂ : ℂ → ℂ}
    (hI₁ : IsInnerFunction I₁) (hI₂ : IsInnerFunction I₂)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {X : Set ℂ} (hX_sub : X ⊆ sphere (0 : ℂ) r)
    (hX_inf : X.Infinite) (hX_norm : ∀ z ∈ X, ‖I₁ z‖ = ‖I₂ z‖) :
    ∃ c : Circle, ∀ z ∈ ball (0 : ℂ) 1, I₁ z = (c : ℂ) * I₂ z := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
  let R₀ : ℝ := 1 / r; have hR₀ : 1 < R₀ := one_lt_one_div hr.1 hr.2
  let h₁ : ℂ → ℂ := fun w ↦ I₁ ((r : ℂ) * w); let h₂ : ℂ → ℂ := fun w ↦ I₂ ((r : ℂ) * w)
  have hsc : ∀ {I : ℂ → ℂ}, IsInnerFunction I →
      AnalyticOnNhd ℂ (fun w ↦ I ((r : ℂ) * w)) (ball (0 : ℂ) R₀) := fun hI w hw ↦
    (hI.differentiableOn.analyticOnNhd isOpen_ball _ (mul_mem_ball_one hr.1 hw)).comp
      ((analyticAt_const (v := (r : ℂ))).mul analyticAt_id)
  have hsph : sphere (0 : ℂ) 1 ⊆ ball (0 : ℂ) R₀ := fun w hw ↦ by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; exact hR₀
  obtain ⟨z₂, hz₂_ball, _⟩ := exists_mem_ball_ne_zero_of_isInnerFunction hI₂
  have hh₂_ne : z₂ / (r : ℂ) ∈ ball (0 : ℂ) R₀ ∧ h₂ (z₂ / (r : ℂ)) ≠ 0 :=
    ⟨by rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hr.1.le]
        exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp hz₂_ball) hr.1,
     by dsimp [h₂]; rwa [mul_div_cancel₀ _ hr_ne]⟩
  have hh₂_ord : ∀ w ∈ sphere (0 : ℂ) 1, meromorphicOrderAt h₂ w ≠ ⊤ := fun w hw ht ↦ by
    rw [(hsc hI₂ w (hsph hw)).meromorphicOrderAt_eq, ENat.map_eq_top_iff] at ht
    exact hh₂_ne.2 ((hsc hI₂).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R₀).isPreconnected (hsph hw) (analyticOrderAt_eq_top.mp ht) hh₂_ne.1)
  have hZ₂_fin : {w ∈ sphere (0 : ℂ) 1 | h₂ w = 0}.Finite := by
    by_contra hnot_fin
    have hinf : {w ∈ sphere (0 : ℂ) 1 | h₂ w = 0}.Infinite := Set.not_finite.mp hnot_fin
    have hsub_sph : {w ∈ sphere (0 : ℂ) 1 | h₂ w = 0} ⊆ sphere (0 : ℂ) 1 := fun _ h ↦ h.1
    obtain ⟨w, _, hw_acc⟩ := hinf.exists_accPt_of_subset_isCompact (isCompact_sphere 0 1) hsub_sph
    have hw_sph : w ∈ sphere (0 : ℂ) 1 :=
      (isClosed_sphere (x := (0 : ℂ)) (ε := 1)).closure_subset_iff.mpr hsub_sph
        (mem_closure_iff_clusterPt.mpr (accPt_iff_clusterPt.mp hw_acc).of_inf_right)
    obtain ⟨y, hyZ, hy_nz⟩ := ((accPt_iff_frequently_nhdsNE.mp hw_acc).and_eventually
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero
        (hsc hI₂ w (hsph hw_sph)).meromorphicAt).mp (hh₂_ord w hw_sph))).exists
    exact hy_nz hyZ.2
  have hY_inf : {w ∈ sphere (0 : ℂ) 1 | (r : ℂ) * w ∈ X}.Infinite :=
    Set.Infinite.of_image (f := fun w : ℂ ↦ (r : ℂ) * w) <| by
      convert hX_inf using 1; ext z; refine ⟨?_, fun hzX ↦ ⟨z / (r : ℂ),
        ⟨div_mem_sphere_one hr.1 (hX_sub hzX), by rwa [mul_div_cancel₀ _ hr_ne]⟩,
        mul_div_cancel₀ _ hr_ne⟩⟩
      rintro ⟨_, ⟨_, hwX⟩, hw_eq⟩; rwa [← hw_eq]
  have hquot_inf : {w ∈ sphere (0 : ℂ) 1 | h₂ w ≠ 0 ∧ ‖h₁ w / h₂ w‖ = 1}.Infinite := by
    refine (hY_inf.sdiff hZ₂_fin).mono ?_
    rintro w ⟨⟨hs, hwX⟩, hnot⟩
    have hh₂w : h₂ w ≠ 0 := fun h0 ↦ hnot ⟨hs, h0⟩
    refine ⟨hs, hh₂w, ?_⟩; dsimp [h₁, h₂]
    rw [norm_div, hX_norm _ hwX, div_self (norm_ne_zero_iff.mpr hh₂w)]
  have hdiv_sph := (norm_div_eq_one_on_sphere_of_analyticOnNhd
    ((hsc hI₁).mono hsph) ((hsc hI₂).mono hsph) hquot_inf).2
  have hnorm_nz : ∀ z ∈ sphere (0 : ℂ) r, I₂ z ≠ 0 → ‖I₁ z‖ = ‖I₂ z‖ := fun z hz hI₂z ↦ by
    have h1 := hdiv_sph (z / (r : ℂ)) (div_mem_sphere_one hr.1 hz)
      (by dsimp [h₂]; rwa [mul_div_cancel₀ _ hr_ne])
    rwa [mul_div_cancel₀ _ hr_ne, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hI₂z)] at h1
  refine eq_circle_mul_of_isInnerFunction_eqOn_norm_sphere hI₁ hI₂ hr fun z hz ↦ ?_
  by_cases hI₂z : I₂ z ≠ 0
  · exact hnorm_nz z hz hI₂z
  · push Not at hI₂z; have hz_ne : z ≠ 0 := fun h0 ↦ by
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hr.1.ne hz
    have hw_sph := div_mem_sphere_one hr.1 hz
    let seq : ℕ → ℂ := fun n ↦ (r : ℂ) * circleRotSeq (z / (r : ℂ)) n
    rcases (hZ₂_fin.preimage (circleRotSeq_injective (div_ne_zero hz_ne hr_ne)).injOn
      ).bddAbove with ⟨N, hN⟩
    have hlim : Tendsto seq atTop (𝓝 z) := by
      have h1 := (tendsto_const_nhds (x := (r : ℂ))).mul (tendsto_circleRotSeq (z / (r : ℂ)))
      rwa [mul_div_cancel₀ _ hr_ne] at h1
    have hcont : ∀ {I : ℂ → ℂ}, IsInnerFunction I →
        Tendsto (fun n ↦ ‖I (seq n)‖) atTop (𝓝 ‖I z‖) := fun hI ↦
      ((hI.differentiableOn.analyticOnNhd isOpen_ball z
        (sphere_subset_ball_of_lt_one hr.2 hz)).continuousAt.tendsto.comp hlim).norm
    exact tendsto_nhds_unique (hcont hI₁) ((hcont hI₂).congr'
      ((eventually_atTop.mpr ⟨N + 1, fun n hn h0 ↦ Nat.not_succ_le_self N ((hN ⟨by
        rw [mem_sphere_zero_iff_norm, norm_circleRotSeq, mem_sphere_zero_iff_norm.mp hw_sph],
        h0⟩).trans' hn)⟩).mono fun n hn ↦ (hnorm_nz (seq n) (by
        rw [mem_sphere_zero_iff_norm]; dsimp [seq]
        rw [norm_mul, Complex.norm_of_nonneg hr.1.le, norm_circleRotSeq,
          mem_sphere_zero_iff_norm.mp hw_sph, mul_one]) hn).symm))

/-- Functions `f, g : Complex.DiskHardySpace 1` having equal boundary modulus almost everywhere on
$\mathbb{T}$ and equal modulus on an infinite subset `X ⊆ Metric.sphere (0 : ℂ) r` (`0 < r < 1`)
satisfy `f z = (c : ℂ) * g z` on `Metric.ball (0 : ℂ) 1` for some `c : Circle`. -/
theorem eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_diskHardyOne
    (f g : Complex.DiskHardySpace 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {X : Set ℂ} (hX_sub : X ⊆ Metric.sphere (0 : ℂ) r) (hX_inf : X.Infinite)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ‖)
    (hX_norm : ∀ z ∈ X, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z :=
  eq_circle_mul_of_inner_reduction
    (exists_inner_reduction_diskHardyOne
      (hX_sub.trans (sphere_subset_ball_of_lt_one hr.2)) hbdry hX_norm)
    fun hI₁ hI₂ hI_norm ↦
      eq_circle_mul_of_isInnerFunction_eqOn_infinite_subset_sphere hI₁ hI₂ hr hX_sub hX_inf hI_norm

/-- Space-equality form of Theorem 2.8: equal boundary modulus a.e. on $\mathbb{T}$ and equal
modulus on an infinite subset `X ⊆ Metric.sphere (0 : ℂ) r` (`0 < r < 1`) imply `f = (c : ℂ) • g`
in `Complex.DiskHardySpace 1` for some `c : Circle`. -/
theorem eq_circle_smul_of_eqOn_norm_infinite_subset_sphere_diskHardyOne
    (f g : Complex.DiskHardySpace 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {X : Set ℂ} (hX_sub : X ⊆ Metric.sphere (0 : ℂ) r) (hX_inf : X.Infinite)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ‖)
    (hX_norm : ∀ z ∈ X, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, f = (c : ℂ) • g := by
  obtain ⟨c, hc⟩ := eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_diskHardyOne
    f g hr hX_sub hX_inf hbdry hX_norm
  exact ⟨c, DiskHardySpace.ext fun z hz ↦ by rw [hc z hz, DiskHardySpace.smul_apply (c : ℂ) g z]⟩

/-- Nevanlinna-class extension of Theorem 2.8: equal boundary modulus a.e. on $\mathbb{T}$ and equal
modulus on an infinite subset `X ⊆ Metric.sphere (0 : ℂ) r` (`0 < r < 1`) for
`f, g : IsInNevanlinnaClass` imply `f z = (c : ℂ) * g z` on `Metric.ball (0 : ℂ) 1` for some
`c : Circle`. -/
theorem eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_nevanlinna {f g : ℂ → ℂ}
    (hf : IsInNevanlinnaClass f) (hg : IsInNevanlinnaClass g) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {X : Set ℂ} (hX_sub : X ⊆ Metric.sphere (0 : ℂ) r) (hX_inf : X.Infinite)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖hf.nevanlinnaBoundaryMap θ‖ = ‖hg.nevanlinnaBoundaryMap θ‖)
    (hX_norm : ∀ z ∈ X, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z :=
  eq_circle_mul_of_inner_reduction
    (exists_inner_reduction_nevanlinna hf hg
      (hX_sub.trans (sphere_subset_ball_of_lt_one hr.2)) hbdry hX_norm)
    fun hI₁ hI₂ hI_norm ↦
      eq_circle_mul_of_isInnerFunction_eqOn_infinite_subset_sphere hI₁ hI₂ hr hX_sub hX_inf hI_norm

private lemma preimage_psiOmegaAlpha_inter_sphere_infinite {ω α : ℂ} {r : ℝ} {X : Set ℂ}
    (hX_sub : X ⊆ psiOmegaAlpha ω α '' sphere (0 : ℂ) r) (hX_inf : X.Infinite) :
    (psiOmegaAlpha ω α ⁻¹' X ∩ sphere (0 : ℂ) r).Infinite :=
  Set.Infinite.of_image (f := psiOmegaAlpha ω α) <| by
    convert hX_inf using 1; ext z; refine ⟨?_, fun hzX ↦ ?_⟩
    · rintro ⟨_, ⟨hwX, _⟩, hw_eq⟩; rwa [← hw_eq]
    · obtain ⟨w, hw_sph, hw_eq⟩ := hX_sub hzX
      exact ⟨w, ⟨by rw [Set.mem_preimage, hw_eq]; exact hzX, hw_sph⟩, hw_eq⟩

/-- Functions `f, g : Complex.DiskHardySpace 1` having equal boundary modulus a.e. on $\mathbb{T}$
and equal modulus on an infinite subset `X ⊆ psiOmegaAlpha ω α '' Metric.sphere (0 : ℂ) r`
(`ω ∈ Metric.sphere (0 : ℂ) 1`, `α ∈ Metric.ball (0 : ℂ) 1`, `0 < r < 1`) satisfy
`f z = (c : ℂ) * g z` on `Metric.ball (0 : ℂ) 1` for some `c : Circle`. -/
theorem eq_circle_mul_of_eqOn_norm_infinite_subset_psiOmegaAlpha_sphere_diskHardyOne
    (f g : Complex.DiskHardySpace 1) {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {X : Set ℂ} (hX_sub : X ⊆ psiOmegaAlpha ω α '' Metric.sphere (0 : ℂ) r) (hX_inf : X.Infinite)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ‖)
    (hX_norm : ∀ z ∈ X, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z := by
  obtain ⟨c, hc⟩ := eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_diskHardyOne
    (compPsiOmegaAlphaDiskHardyOne hω hα f) (compPsiOmegaAlphaDiskHardyOne hω hα g) hr
    Set.inter_subset_right (preimage_psiOmegaAlpha_inter_sphere_infinite hX_sub hX_inf)
    (ae_norm_boundaryLp_one_compPsiOmegaAlpha_eq hω hα hbdry)
    (fun w hw ↦ by
      have hb := sphere_subset_ball_of_lt_one hr.2 hw.2
      rw [compPsiOmegaAlphaDiskHardyOne_apply_of_mem hω hα f hb,
        compPsiOmegaAlphaDiskHardyOne_apply_of_mem hω hα g hb]; exact hX_norm _ hw.1)
  refine ⟨c, fun z hz ↦ ?_⟩
  obtain ⟨w, hb, hw_eq⟩ := (bijOn_psiOmegaAlpha_ball hω hα).surjOn hz
  have h1 := hc w hb; rwa [compPsiOmegaAlphaDiskHardyOne_apply_of_mem hω hα f hb,
    compPsiOmegaAlphaDiskHardyOne_apply_of_mem hω hα g hb, hw_eq] at h1

/-- Nevanlinna-class off-centre circle form of Corollary 2.9: equal boundary modulus a.e. on
$\mathbb{T}$ and equal modulus on an infinite subset
`X ⊆ psiOmegaAlpha ω α '' Metric.sphere (0 : ℂ) r` for `f, g : IsInNevanlinnaClass` imply
`f z = (c : ℂ) * g z` on `Metric.ball (0 : ℂ) 1` for some `c : Circle`. -/
theorem eq_circle_mul_of_eqOn_norm_infinite_subset_psiOmegaAlpha_sphere_nevanlinna {f g : ℂ → ℂ}
    (hf : IsInNevanlinnaClass f) (hg : IsInNevanlinnaClass g)
    {ω α : ℂ} (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {X : Set ℂ} (hX_sub : X ⊆ psiOmegaAlpha ω α '' Metric.sphere (0 : ℂ) r) (hX_inf : X.Infinite)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖hf.nevanlinnaBoundaryMap θ‖ = ‖hg.nevanlinnaBoundaryMap θ‖)
    (hX_norm : ∀ z ∈ X, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z := by
  refine eq_circle_mul_of_inner_reduction
    (exists_inner_reduction_nevanlinna hf hg (fun z hzX ↦ by
      obtain ⟨w, hw_sph, rfl⟩ := hX_sub hzX
      exact mapsTo_psiOmegaAlpha_ball hω hα (sphere_subset_ball_of_lt_one hr.2 hw_sph))
      hbdry hX_norm) fun hI₁ hI₂ hI_norm ↦ ?_
  obtain ⟨c, hc⟩ := eq_circle_mul_of_isInnerFunction_eqOn_infinite_subset_sphere
    (hI₁.comp (isInnerFunction_psiOmegaAlpha hω hα))
    (hI₂.comp (isInnerFunction_psiOmegaAlpha hω hα))
    hr Set.inter_subset_right (preimage_psiOmegaAlpha_inter_sphere_infinite hX_sub hX_inf)
    (fun w hw ↦ hI_norm _ hw.1)
  refine ⟨c, fun z hz ↦ ?_⟩
  obtain ⟨w, hb, hw_eq⟩ := (bijOn_psiOmegaAlpha_ball hω hα).surjOn hz
  rw [← hw_eq]; exact hc w hb

/-- For every `ω ∈ Metric.sphere (0 : ℂ) 1`, every Euclidean circle `Metric.sphere c R` strictly
inside `Metric.ball (0 : ℂ) 1` (`0 < R`, `‖c‖ + R < 1`) equals
`psiOmegaAlpha ω α '' Metric.sphere (0 : ℂ) r` for some `α ∈ Metric.ball (0 : ℂ) 1` and
`r ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem exists_psiOmegaAlpha_image_sphere_eq_sphere_general {ω c : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) {R : ℝ} (hR0 : 0 < R) (hcR : ‖c‖ + R < 1) :
    ∃ α ∈ Metric.ball (0 : ℂ) 1, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      psiOmegaAlpha ω α '' Metric.sphere (0 : ℂ) r = Metric.sphere c R := by
  have hω_norm : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω
  have hω_unit : ω * starRingEnd ℂ ω = 1 := by rw [mul_conj', hω_norm]; norm_num
  obtain ⟨α, hα, r, hr, himg⟩ := exists_psiOmegaAlpha_image_sphere_eq_sphere hR0
    (by rwa [norm_mul, norm_conj, hω_norm, one_mul] : ‖starRingEnd ℂ ω * c‖ + R < 1)
  refine ⟨α, hα, r, hr, ?_⟩; ext z; constructor
  · rintro ⟨w, hw, rfl⟩
    have hmem : psiOmegaAlpha 1 α w ∈ sphere (starRingEnd ℂ ω * c) R := himg ▸ ⟨w, hw, rfl⟩
    rw [mem_sphere_iff_norm] at hmem ⊢
    have hdiff : psiOmegaAlpha ω α w - c = ω * (psiOmegaAlpha 1 α w - starRingEnd ℂ ω * c) := by
      calc psiOmegaAlpha ω α w - c
          = ω * psiOmegaAlpha 1 α w - (ω * starRingEnd ℂ ω) * c := by
            rw [hω_unit, one_mul]; simp only [psiOmegaAlpha_apply]; ring
        _ = ω * (psiOmegaAlpha 1 α w - starRingEnd ℂ ω * c) := by ring
    rw [hdiff, norm_mul, hω_norm, one_mul]
    exact hmem
  · intro hz; have hmem : starRingEnd ℂ ω * z ∈ sphere (starRingEnd ℂ ω * c) R := by
      rw [mem_sphere_iff_norm] at hz ⊢; rwa [← mul_sub, norm_mul, norm_conj, hω_norm, one_mul]
    rw [← himg] at hmem; obtain ⟨w, hw, hw_eq⟩ := hmem
    refine ⟨w, hw, ?_⟩
    rw [show psiOmegaAlpha ω α w = ω * psiOmegaAlpha 1 α w by simp only [psiOmegaAlpha_apply]; ring,
      hw_eq, ← mul_assoc, hω_unit, one_mul]

/-- Euclidean-circle form of Corollary 2.9 in `Complex.DiskHardySpace 1`: equal boundary modulus
a.e. on $\mathbb{T}$ and equal modulus on an infinite subset `X ⊆ Metric.sphere c R`
(`0 < R`, `‖c‖ + R < 1`) imply `f z = (u : ℂ) * g z` on `Metric.ball (0 : ℂ) 1` for some
`u : Circle`. -/
theorem eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_in_ball_diskHardyOne
    (f g : Complex.DiskHardySpace 1) {c : ℂ} {R : ℝ} (hR0 : 0 < R) (hcR : ‖c‖ + R < 1)
    {X : Set ℂ} (hX_sub : X ⊆ Metric.sphere c R) (hX_inf : X.Infinite)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ‖)
    (hX_norm : ∀ z ∈ X, ‖f z‖ = ‖g z‖) :
    ∃ u : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (u : ℂ) * g z := by
  obtain ⟨α, hα, r, hr, himg⟩ := exists_psiOmegaAlpha_image_sphere_eq_sphere hR0 hcR
  exact eq_circle_mul_of_eqOn_norm_infinite_subset_psiOmegaAlpha_sphere_diskHardyOne
    f g (by simp) hα hr (himg ▸ hX_sub) hX_inf hbdry hX_norm

/-- Euclidean-circle form of Corollary 2.9 in `IsInNevanlinnaClass`: equal boundary modulus a.e. on
$\mathbb{T}$ and equal modulus on an infinite subset `X ⊆ Metric.sphere c R` (`0 < R`,
`‖c‖ + R < 1`) for `f, g : IsInNevanlinnaClass` imply `f z = (u : ℂ) * g z` on
`Metric.ball (0 : ℂ) 1` for some `u : Circle`. -/
theorem eq_circle_mul_of_eqOn_norm_infinite_subset_sphere_in_ball_nevanlinna {f g : ℂ → ℂ}
    (hf : IsInNevanlinnaClass f) (hg : IsInNevanlinnaClass g)
    {c : ℂ} {R : ℝ} (hR0 : 0 < R) (hcR : ‖c‖ + R < 1)
    {X : Set ℂ} (hX_sub : X ⊆ Metric.sphere c R) (hX_inf : X.Infinite)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖hf.nevanlinnaBoundaryMap θ‖ = ‖hg.nevanlinnaBoundaryMap θ‖)
    (hX_norm : ∀ z ∈ X, ‖f z‖ = ‖g z‖) :
    ∃ u : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (u : ℂ) * g z := by
  obtain ⟨α, hα, r, hr, himg⟩ := exists_psiOmegaAlpha_image_sphere_eq_sphere hR0 hcR
  exact eq_circle_mul_of_eqOn_norm_infinite_subset_psiOmegaAlpha_sphere_nevanlinna
    hf hg (by simp) hα hr (himg ▸ hX_sub) hX_inf hbdry hX_norm

private lemma isInnerFunction_diskInner_mul {B u : ℂ → ℂ}
    (hB : IsDiskInner B) (hu : IsInnerFunction u) : IsInnerFunction (fun z ↦ B z * u z) := by
  have hm := hB.mul (isDiskInner_of_isInnerFunction hu)
  refine ⟨hm.differentiableOn, fun z hz ↦ ?_, hm.ae_radial_limit⟩; rw [mem_ball_zero_iff, norm_mul]
  exact (mul_le_mul_of_nonneg_right (hB.norm_le_one hz) (norm_nonneg _)).trans_lt
    (by simpa using mem_ball_zero_iff.mp (hu.mapsTo hz))

/-- For any nonempty finite subset `X : Finset ℂ` of `Metric.sphere (0 : ℂ) r` (`0 < r < 1`), any
`α ∈ Metric.ball (0 : ℂ) 1`, and any inner functions `u, v` not differing by a unimodular constant,
the compositions `f = psiOmegaAlpha 1 α ∘ (B * u)` and `g = psiOmegaAlpha 1 α ∘ (B * v)` (with `B`
the finite Blaschke product of `X`) are inner functions satisfying `f z = α = g z` on `X` that do
not differ by a unimodular constant. -/
theorem finite_subset_inner_counterexample_of_inner {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (X : Finset ℂ) (hX_sub : (X : Set ℂ) ⊆ Metric.sphere (0 : ℂ) r) (hX_ne : X.Nonempty)
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    {u v : ℂ → ℂ} (hu : Complex.IsInnerFunction u) (hv : Complex.IsInnerFunction v)
    (huv : ∀ c : Circle, ∃ z ∈ Metric.ball (0 : ℂ) 1, u z ≠ (c : ℂ) * v z) :
    ∃ f g : ℂ → ℂ, Complex.IsInnerFunction f ∧ Complex.IsInnerFunction g ∧
      (∀ z ∈ X, f z = α ∧ g z = α) ∧
      ∀ c : Circle, ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ (c : ℂ) * g z := by
  have hX_z : IsUnitDiscBlaschkeZeros X.val := fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm.mp (hX_sub (Finset.mem_def.mpr hx))]; exact hr.2
  let B : ℂ → ℂ := blaschkeProduct 1 X.val
  have hBu := isInnerFunction_diskInner_mul (isDiskInner_blaschkeProduct 1 hX_z) hu
  have hBv := isInnerFunction_diskInner_mul (isDiskInner_blaschkeProduct 1 hX_z) hv
  have hBx0 : ∀ x ∈ X, B x = 0 := fun x hx ↦ (blaschkeProduct_eq_zero_iff 1 hX_z
    (sphere_subset_ball_of_lt_one hr.2 (hX_sub hx))).2 (Finset.mem_def.mpr hx)
  refine ⟨fun z ↦ psiOmegaAlpha 1 α (B z * u z), fun z ↦ psiOmegaAlpha 1 α (B z * v z),
    (isInnerFunction_psiOmegaAlpha (by simp) hα).comp hBu,
    (isInnerFunction_psiOmegaAlpha (by simp) hα).comp hBv,
    fun x hx ↦ by simp [psiOmegaAlpha_apply, hBx0 x hx], fun c ↦ ?_⟩
  by_contra! hall; obtain ⟨z₀, hz₀, huv_z₀⟩ := huv c
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hc1_or_α0 : c = 1 ∨ α = 0 := by
    by_cases hα0 : α = 0
    · exact Or.inr hα0
    · left; have h1 := hall x₀ (sphere_subset_ball_of_lt_one hr.2 (hX_sub hx₀))
      simp only [psiOmegaAlpha_apply, hBx0 x₀ hx₀, zero_mul, sub_zero, mul_zero, div_one,
        one_mul] at h1
      exact Subtype.ext (mul_right_cancel₀ hα0 (h1.symm.trans (one_mul α).symm))
  have hBu_eq : ∀ z ∈ ball (0 : ℂ) 1, B z * u z = (c : ℂ) * (B z * v z) := fun z hz ↦ by
    have h1 := hall z hz
    rcases hc1_or_α0 with rfl | rfl
    · simp only [Circle.coe_one, one_mul] at h1 ⊢; have h2 := congrArg (psiOmegaAlpha 1 α) h1
      rwa [psiOmegaAlpha_one_involutive hα (ball_subset_closedBall (hBu.mapsTo hz)),
        psiOmegaAlpha_one_involutive hα (ball_subset_closedBall (hBv.mapsTo hz))] at h2
    · simp only [psiOmegaAlpha_apply, one_mul, zero_sub, map_zero, zero_mul, sub_zero,
        div_one] at h1
      linear_combination -h1
  obtain ⟨w₀, hw₀, hw₀X⟩ := infinite_ball_zero_one.exists_notMem_finset X
  have hev : u =ᶠ[𝓝 w₀] fun z ↦ (c : ℂ) * v z := by
    filter_upwards [isOpen_ball.mem_nhds hw₀,
      ((analyticOnNhd_blaschkeProduct_closedBall 1 hX_z).mono ball_subset_closedBall
        w₀ hw₀).continuousAt.eventually_ne (fun h0 ↦ hw₀X (Finset.mem_def.mpr
          ((blaschkeProduct_eq_zero_iff 1 hX_z hw₀).1 h0)))] with z hz hBz
    exact mul_left_cancel₀ hBz ((hBu_eq z hz).trans (by ring))
  exact huv_z₀
    ((hu.differentiableOn.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (fun z hz ↦ (analyticAt_const (v := (c : ℂ))).mul
        (hv.differentiableOn.analyticOnNhd isOpen_ball z hz))
      (convex_ball (0 : ℂ) 1).isPreconnected hw₀ hev hz₀)

/-- For every finite subset `X : Finset ℂ` of `Metric.sphere (0 : ℂ) r` (`0 < r < 1`), there exist
inner functions `f, g` vanishing on `X` that do not differ by a unimodular constant factor. -/
theorem finite_subset_inner_counterexample {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (X : Finset ℂ) (hX_sub : (X : Set ℂ) ⊆ Metric.sphere (0 : ℂ) r) :
    ∃ f g : ℂ → ℂ, Complex.IsInnerFunction f ∧ Complex.IsInnerFunction g ∧
      (∀ z ∈ X, f z = 0 ∧ g z = 0) ∧
      ∀ c : Circle, ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ (c : ℂ) * g z := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · refine ⟨id, fun z ↦ z ^ 2, isInnerFunction_id, isInnerFunction_pow (by norm_num : 1 ≤ 2),
      by simp, fun c ↦ ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num, fun h ↦ ?_⟩⟩
    have hn := congrArg norm h
    simp only [id_eq, norm_div, norm_one, norm_ofNat, norm_mul, Circle.norm_coe, one_mul,
      norm_pow] at hn
    norm_num at hn
  · refine finite_subset_inner_counterexample_of_inner hr X hX_sub hX_ne
      (mem_ball_self zero_lt_one) isInnerFunction_id (isInnerFunction_pow (by norm_num : 1 ≤ 2))
      fun c ↦ ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num, fun h ↦ ?_⟩
    have hn := congrArg norm h
    simp only [id_eq, norm_div, norm_one, norm_ofNat, norm_mul, Circle.norm_coe, one_mul,
      norm_pow] at hn
    norm_num at hn

end InfiniteSubsetsAndOffCentreCircles

/-! ### Finite Blaschke Products Agreeing at $2N + 2M$ Points -/

section FiniteBlaschkePointwiseUniqueness

private noncomputable def blaschkePolySubScaled (A : Multiset ℂ) (c : ℂ) : ℂ[X] :=
  (A.map fun a ↦ X - C (c * a)).prod

private noncomputable def blaschkePolyReflScaled (A : Multiset ℂ) (d : ℂ) : ℂ[X] :=
  (A.map fun a ↦ C d - C (starRingEnd ℂ a) * X).prod

private lemma natDegree_mul_le_and_coeff_add {P Q : ℂ[X]} {m n : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    (P * Q).natDegree ≤ m + n ∧ (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hP hQ), ?_⟩; rw [coeff_mul]
  refine Finset.sum_eq_single (m, n) (fun ij hij hne ↦ ?_) (fun hnot ↦ absurd (by simp) hnot)
  rw [Finset.mem_antidiagonal] at hij
  rcases show m < ij.1 ∨ n < ij.2 by
      by_contra! hle; exact hne (Prod.ext (by omega) (by omega)) with h1 | h2
  · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt h1), zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt h2), mul_zero]

private lemma blaschkePolySubScaled_deg_coeff (A : Multiset ℂ) (c : ℂ) :
    (blaschkePolySubScaled A c).natDegree ≤ A.card ∧
      (blaschkePolySubScaled A c).coeff A.card = 1 := by
  dsimp [blaschkePolySubScaled]; induction A using Multiset.induction_on with
  | empty => simp | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_comm s.card 1]
    have hstep := natDegree_mul_le_and_coeff_add (natDegree_X_sub_C_le (c * a)) ih.1
    exact ⟨hstep.1, by rw [hstep.2, ih.2, mul_one]; simp⟩

private lemma blaschkePolyReflScaled_deg_coeff (A : Multiset ℂ) (d : ℂ) :
    (blaschkePolyReflScaled A d).natDegree ≤ A.card ∧
      (blaschkePolyReflScaled A d).coeff A.card = (A.map fun a ↦ -starRingEnd ℂ a).prod := by
  dsimp [blaschkePolyReflScaled]; induction A using Multiset.induction_on with
  | empty => simp | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_comm s.card 1]
    have hlin : (C d - C (starRingEnd ℂ a) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C d).trans_le (Nat.zero_le 1))
        ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    have hstep := natDegree_mul_le_and_coeff_add hlin ih.1
    exact ⟨hstep.1, by rw [hstep.2, ih.2]; simp⟩

private lemma eval_blaschkePoly_sphere_r (A : Multiset ℂ) {r : ℝ} {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) r) :
    (blaschkePolySubScaled A 1 * blaschkePolyReflScaled A ((r ^ 2 : ℝ) : ℂ)).eval z =
      z ^ A.card * (((A.map fun a ↦ ‖z - a‖).prod : ℝ) : ℂ) ^ 2 ∧
    (blaschkePolyReflScaled A 1 * blaschkePolySubScaled A ((r ^ 2 : ℝ) : ℂ)).eval z =
      z ^ A.card * (((A.map fun a ↦ ‖1 - starRingEnd ℂ a * z‖).prod : ℝ) : ℂ) ^ 2 := by
  have hzz : z * starRingEnd ℂ z = ((r ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj', mem_sphere_zero_iff_norm.mp hz, ofReal_pow]
  refine ⟨?_, ?_⟩
  · dsimp [blaschkePolySubScaled, blaschkePolyReflScaled]; rw [eval_mul]
    induction A using Multiset.induction_on with | empty => simp | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
        Multiset.card_cons]
      rw [mul_mul_mul_comm, show (z - 1 * a) * (((r ^ 2 : ℝ) : ℂ) - starRingEnd ℂ a * z) =
          z * (((‖z - a‖ : ℝ) : ℂ) ^ 2) by
        rw [norm_sq_ofReal_eq_mul_conj, ← hzz, map_sub]; ring, ih]
      simp only [ofReal_mul, pow_succ']; ring
  · dsimp [blaschkePolyReflScaled, blaschkePolySubScaled]; rw [eval_mul]
    induction A using Multiset.induction_on with | empty => simp | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
        Multiset.card_cons]
      rw [mul_mul_mul_comm, show ((1 : ℂ) - starRingEnd ℂ a * z) * (z - ((r ^ 2 : ℝ) : ℂ) * a) =
          z * (((‖1 - starRingEnd ℂ a * z‖ : ℝ) : ℂ) ^ 2) by
        rw [norm_sq_ofReal_eq_mul_conj, ← hzz, map_sub, map_one, map_mul, starRingEnd_self_apply]
        ring, ih]; simp only [ofReal_mul, pow_succ']; ring

/-- If finite Blaschke products `Complex.blaschkeProduct u₁ A₁` and `Complex.blaschkeProduct u₂ A₂`
of degrees `A₁.card` and `A₂.card` have equal modulus on a finite subset `S : Finset ℂ` of
`Metric.sphere (0 : ℂ) r` (`0 < r < 1`) with `2 * A₁.card + 2 * A₂.card ≤ S.card`, then
`Complex.blaschkeProduct u₂ A₂ z = (c : ℂ) * Complex.blaschkeProduct u₁ A₁ z` on
`Metric.ball (0 : ℂ) 1` for some `c : Circle`. -/
theorem eq_circle_mul_blaschkeProduct_of_eqOn_norm_sphere (u₁ u₂ : Circle) {A₁ A₂ : Multiset ℂ}
    (hA₁ : Complex.IsUnitDiscBlaschkeZeros A₁) (hA₂ : Complex.IsUnitDiscBlaschkeZeros A₂)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {S : Finset ℂ} (hS_sub : (S : Set ℂ) ⊆ Metric.sphere (0 : ℂ) r)
    (hS_card : 2 * A₁.card + 2 * A₂.card ≤ S.card)
    (hS_norm : ∀ z ∈ S, ‖Complex.blaschkeProduct u₁ A₁ z‖ = ‖Complex.blaschkeProduct u₂ A₂ z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.blaschkeProduct u₂ A₂ z = (c : ℂ) * Complex.blaschkeProduct u₁ A₁ z := by
  have hzero_contra : ∀ (v₁ v₂ : Circle) (M : Multiset ℂ), IsUnitDiscBlaschkeZeros M → M ≠ 0 →
      2 * M.card ≤ S.card → (∀ z ∈ S, ‖blaschkeProduct v₁ 0 z‖ = ‖blaschkeProduct v₂ M z‖) →
      False := fun v₁ v₂ M hM hM0 hcard hnorm ↦ by
    have := Multiset.card_pos.mpr hM0
    obtain ⟨z₀, hz₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h1 := hnorm z₀ hz₀S; rw [blaschkeProduct_zero, Circle.norm_coe] at h1
    linarith [mem_ball_zero_iff.mp ((isInnerFunction_blaschkeProduct v₂ hM hM0).mapsTo
      (sphere_subset_ball_of_lt_one hr.2 (hS_sub hz₀S)))]
  by_cases hA₁0 : A₁ = 0
  · subst hA₁0; by_cases hA₂0 : A₂ = 0
    · subst hA₂0; exact ⟨u₂ * u₁⁻¹, fun z _ ↦ by
        simp only [blaschkeProduct_zero, Circle.coe_mul, Circle.coe_inv]
        field_simp [Circle.coe_ne_zero u₁]⟩
    · exact False.elim (hzero_contra u₁ u₂ A₂ hA₂ hA₂0 (by simpa using hS_card) hS_norm)
  · by_cases hA₂0 : A₂ = 0
    · subst hA₂0; exact False.elim (hzero_contra u₂ u₁ A₁ hA₁ hA₁0 (by simpa using hS_card)
        fun z hz ↦ (hS_norm z hz).symm)
    · let P : Multiset ℂ → Multiset ℂ → ℂ[X] := fun M N ↦
        (blaschkePolySubScaled M 1 * blaschkePolyReflScaled M ((r ^ 2 : ℝ) : ℂ)) *
          (blaschkePolyReflScaled N 1 * blaschkePolySubScaled N ((r ^ 2 : ℝ) : ℂ))
      have hP_deg : ∀ M N : Multiset ℂ, (P M N).natDegree ≤ 2 * M.card + 2 * N.card ∧
          (P M N).coeff (2 * M.card + 2 * N.card) =
            (M.map fun a ↦ -starRingEnd ℂ a).prod * (N.map fun b ↦ -starRingEnd ℂ b).prod := by
        intro M N
        have h1 := natDegree_mul_le_and_coeff_add (blaschkePolySubScaled_deg_coeff M 1).1
          (blaschkePolyReflScaled_deg_coeff M ((r ^ 2 : ℝ) : ℂ)).1
        have h2 := natDegree_mul_le_and_coeff_add (blaschkePolyReflScaled_deg_coeff N 1).1
          (blaschkePolySubScaled_deg_coeff N ((r ^ 2 : ℝ) : ℂ)).1
        have h3 := natDegree_mul_le_and_coeff_add h1.1 h2.1
        rw [show (M.card + M.card) + (N.card + N.card) = 2 * M.card + 2 * N.card by omega] at h3
        refine ⟨h3.1, h3.2.trans ?_⟩
        rw [h1.2, h2.2, (blaschkePolySubScaled_deg_coeff M 1).2,
          (blaschkePolyReflScaled_deg_coeff M ((r ^ 2 : ℝ) : ℂ)).2,
          (blaschkePolyReflScaled_deg_coeff N 1).2,
          (blaschkePolySubScaled_deg_coeff N ((r ^ 2 : ℝ) : ℂ)).2]; ring
      let L : ℂ[X] := P A₁ A₂; let R : ℂ[X] := P A₂ A₁
      have hL_deg := hP_deg A₁ A₂
      have hR_deg : R.natDegree ≤ 2 * A₁.card + 2 * A₂.card ∧
          R.coeff (2 * A₁.card + 2 * A₂.card) =
            (A₁.map fun a ↦ -starRingEnd ℂ a).prod * (A₂.map fun b ↦ -starRingEnd ℂ b).prod := by
        simpa [add_comm, mul_comm] using hP_deg A₂ A₁
      have heval_iff : ∀ z ∈ sphere (0 : ℂ) r, (L - R).eval z = 0 ↔
            ‖blaschkeProduct u₁ A₁ z‖ = ‖blaschkeProduct u₂ A₂ z‖ := fun z hz ↦ by
        have hnormB : ∀ (u : Circle) (A : Multiset ℂ), IsUnitDiscBlaschkeZeros A →
            ‖blaschkeProduct u A z‖ =
              (A.map fun a ↦ ‖z - a‖).prod / (A.map fun a ↦ ‖1 - starRingEnd ℂ a * z‖).prod := by
          intro u A hA; rw [blaschkeProduct_def, norm_mul, Circle.norm_coe, one_mul,
            norm_multiset_prod_map]
          induction A using Multiset.induction_on with | empty => simp | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons, blaschkeFactor_def, norm_div] at *
            rw [ih fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb), div_mul_div_comm]
        have hden_ne : ∀ {A : Multiset ℂ}, IsUnitDiscBlaschkeZeros A →
            (A.map fun a ↦ ‖1 - starRingEnd ℂ a * z‖).prod ≠ 0 := fun hA ↦
          Multiset.prod_ne_zero fun h0 ↦ by
            rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩
            exact one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA ha
              (ball_subset_closedBall (sphere_subset_ball_of_lt_one hr.2 hz)) (norm_eq_zero.mp ha0)
        let pNorm (M N : Multiset ℂ) : ℝ :=
          (M.map fun a ↦ ‖z - a‖).prod * (N.map fun b ↦ ‖1 - starRingEnd ℂ b * z‖).prod
        have hevL : L.eval z = z ^ (A₁.card + A₂.card) * ((pNorm A₁ A₂ : ℝ) : ℂ) ^ 2 := by
          dsimp [L, P, pNorm]; rw [eval_mul, (eval_blaschkePoly_sphere_r A₁ hz).1,
            (eval_blaschkePoly_sphere_r A₂ hz).2, pow_add]; push_cast; ring
        have hevR : R.eval z = z ^ (A₁.card + A₂.card) * ((pNorm A₂ A₁ : ℝ) : ℂ) ^ 2 := by
          dsimp [R, P, pNorm]; rw [eval_mul, (eval_blaschkePoly_sphere_r A₂ hz).1,
            (eval_blaschkePoly_sphere_r A₁ hz).2, add_comm A₁.card A₂.card, pow_add]
          push_cast; ring
        rw [eval_sub, sub_eq_zero, hevL, hevR,
          mul_right_inj' (pow_ne_zero _ fun h0 ↦ by
            rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hr.1.ne hz),
          sq_eq_sq_iff_eq_or_eq_neg, hnormB u₁ A₁ hA₁, hnormB u₂ A₂ hA₂,
          div_eq_div_iff (hden_ne hA₁) (hden_ne hA₂)]
        refine ⟨?_, fun heq ↦ Or.inl (congrArg (fun x : ℝ ↦ (x : ℂ)) heq)⟩
        rintro (hpos | hneg)
        · exact ofReal_inj.mp hpos
        · have hreal := congrArg Complex.re hneg; simp only [ofReal_re, neg_re] at hreal
          have hp : ∀ M N : Multiset ℂ, 0 ≤ pNorm M N := fun _ _ ↦ mul_nonneg
            (Multiset.prod_nonneg fun _ hx ↦ by
              rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)
            (Multiset.prod_nonneg fun _ hx ↦ by
              rcases Multiset.mem_map.mp hx with ⟨b, _, rfl⟩; positivity)
          linarith [hp A₁ A₂, hp A₂ A₁]
      have hLR_eq : L - R = 0 := by
        by_contra hne
        have hdeg_lt : (L - R).natDegree < 2 * A₁.card + 2 * A₂.card :=
          lt_of_le_of_ne ((natDegree_sub_le L R).trans (max_le hL_deg.1 hR_deg.1)) fun heq ↦ by
            have hlc := leadingCoeff_ne_zero.mpr hne
            rw [leadingCoeff, heq, coeff_sub, hL_deg.2, hR_deg.2, sub_self] at hlc; exact hlc rfl
        have hcard_le := (Multiset.card_le_card
          ((Multiset.le_iff_subset S.nodup).mpr fun z hz ↦ by
            have hzS : z ∈ S := Finset.mem_def.mpr hz
            rw [mem_roots hne, IsRoot.def, heval_iff z (hS_sub hzS)]
            exact hS_norm z hzS)).trans (card_roots' (L - R))
        rw [Finset.card_def] at hS_card; omega
      exact eq_circle_mul_of_isInnerFunction_eqOn_norm_sphere
        (isInnerFunction_blaschkeProduct u₂ hA₂ hA₂0)
        (isInnerFunction_blaschkeProduct u₁ hA₁ hA₁0) hr fun z hz ↦
          ((heval_iff z hz).mp (by rw [hLR_eq, eval_zero])).symm

/-- If `f, g : Complex.DiskHardySpace 1` have finite Blaschke inner factors
`Complex.blaschkeProduct u₁ A₁` and `Complex.blaschkeProduct u₂ A₂` (`f = B₁ * U₁`, `g = B₂ * U₂`
on `Metric.ball (0 : ℂ) 1` with outer factors `U₁, U₂`), equal boundary modulus almost everywhere on
$\mathbb{T}$, and equal modulus on a finite subset `S : Finset ℂ` of `Metric.sphere (0 : ℂ) r`
(`0 < r < 1`) with `2 * A₁.card + 2 * A₂.card ≤ S.card`, then `f z = (c : ℂ) * g z` on
`Metric.ball (0 : ℂ) 1` for some unimodular constant `c : Circle` (`phase_mar27.tex`, ll. 435–436,
Theorem 2.11). -/
theorem eq_circle_mul_of_eqOn_norm_finset_sphere_diskHardyOne
    (f g : Complex.DiskHardySpace 1) (u₁ u₂ : Circle) {A₁ A₂ : Multiset ℂ}
    (hA₁ : Complex.IsUnitDiscBlaschkeZeros A₁) (hA₂ : Complex.IsUnitDiscBlaschkeZeros A₂)
    {U₁ U₂ : Complex.DiskHardySpace 1}
    (hU₁ : IsOuterDiskHardyOne U₁) (hU₂ : IsOuterDiskHardyOne U₂)
    (hf_fac : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.blaschkeProduct u₁ A₁ z * U₁ z)
    (hg_fac : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = Complex.blaschkeProduct u₂ A₂ z * U₂ z)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {S : Finset ℂ} (hS_sub : (S : Set ℂ) ⊆ Metric.sphere (0 : ℂ) r)
    (hS_card : 2 * A₁.card + 2 * A₂.card ≤ S.card)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ‖)
    (hS_norm : ∀ z ∈ S, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z := by
  have hB₁ : IsDiskInner (Complex.blaschkeProduct u₁ A₁) := isDiskInner_blaschkeProduct u₁ hA₁
  have hB₂ : IsDiskInner (Complex.blaschkeProduct u₂ A₂) := isDiskInner_blaschkeProduct u₂ hA₂
  have hU_bdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U₁ : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ U₂ : AddCircle (1 : ℝ) → ℂ) θ‖ := by
    filter_upwards [ae_norm_boundaryLp_one_mul_diskInner hB₁ hf_fac,
      ae_norm_boundaryLp_one_mul_diskInner hB₂ hg_fac, hbdry] with θ h1 h2 hfg
    rw [← h1, ← h2, hfg]
  have hU_eq : U₁ = U₂ := hU₁.eq_of_ae_norm_boundaryLp_eq hU₂ hU_bdry
  subst hU_eq
  have hB_norm : ∀ z ∈ S,
      ‖Complex.blaschkeProduct u₁ A₁ z‖ = ‖Complex.blaschkeProduct u₂ A₂ z‖ := by
    intro z hzS
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      sphere_subset_ball_of_lt_one hr.2 (hS_sub hzS)
    have h1 := hS_norm z hzS
    rw [hf_fac z hz_ball, hg_fac z hz_ball, norm_mul, norm_mul] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (hU₁.ne_zero_on_ball hz_ball)) h1
  obtain ⟨c, hc⟩ :=
    eq_circle_mul_blaschkeProduct_of_eqOn_norm_sphere u₁ u₂ hA₁ hA₂ hr hS_sub hS_card hB_norm
  refine ⟨c⁻¹, fun z hz ↦ ?_⟩
  rw [hf_fac z hz, hg_fac z hz, hc z hz, Circle.coe_inv]
  have hc0 : (c : ℂ) ≠ 0 := Circle.coe_ne_zero c
  field_simp [hc0]

end FiniteBlaschkePointwiseUniqueness

end Papers.arxiv_2403_16255
