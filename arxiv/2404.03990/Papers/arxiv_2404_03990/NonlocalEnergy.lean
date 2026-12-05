module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rainey Lyons, Grigor Nika, Adrian Muntean,
   "A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation",
   arXiv:2404.03990, https://arxiv.org/abs/2404.03990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Interaction Kernels, 2D Radial Witness, and Continuous Nonlocal Free Energy

This module formalizes the interaction kernel hypotheses `(J1)-(J3)`, a concrete $C^2$ radially
symmetric compactly supported unit-mass 2D kernel witness, the continuous nonlocal Cahn-Hilliard
free-energy functional $\mathcal{E}(\rho)$, its quadratic convolution expansion, and its Gâteaux
first variation (chemical potential) from Section 2 of Rainey Lyons, Grigor Nika, and Adrian
Muntean, *A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation*
(`arXiv:2404.03990`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_03990.IsInteractionKernel`: standing kernel hypotheses `(J1)-(J3)` on
  $\mathbb{R}^d$, with continuity, symmetry, compact support, integrability, and boundedness API.
- `Papers.arxiv_2404_03990.stdRadialKernel2D`, `isInteractionKernel_stdRadialKernel2D`: explicit
  $C^2$ cubic-spline radial unit-mass kernel on $\mathbb{R}^2$ satisfying `IsInteractionKernel 2`.
- `Papers.arxiv_2404_03990.periodicDomain`, `nonlocalFreeEnergy`, `continuousConv`,
  `continuousChemPot`: periodic box domain $\Omega = [0, L)^d$, continuous nonlocal free energy
  $\mathcal{E}(\rho)$, spatial convolution $J * \rho$, and chemical potential
  $w = f'(\rho) + 2\rho - 2 J * \rho$.
- `Papers.arxiv_2404_03990.nonlocalFreeEnergy_eq_sub_conv`: quadratic convolution expansion of
  $\mathcal{E}(\rho)$.
- `Papers.arxiv_2404_03990.hasDerivAt_nonlocalFreeEnergy`: Gâteaux first variation of
  $\mathcal{E}(\rho)$ identifying $\delta \mathcal{E} / \delta \rho = w$.

## Source correspondence

- Section 2, kernel hypotheses `(J1)-(J3)` (`lines 248-252`): `IsInteractionKernel`,
  `stdRadialKernel2D`, `isInteractionKernel_stdRadialKernel2D`.
- Section 2, Eqs. (5), (7), (8) (`\label{Eq:Free_Energy}`, `lines 227, 258, 263`):
  `nonlocalFreeEnergy`, `continuousConv`, `continuousChemPot`,
  `nonlocalFreeEnergy_eq_sub_conv`, `hasDerivAt_nonlocalFreeEnergy`.

## Formalization Notes

None in the kernel hypotheses or free-energy identities. Note that expanding
$\frac{1}{2}\iint_{\Omega \times \Omega} J(x - x')[\rho(x) - \rho(x')]^2\,\mathrm{d}x'\,\mathrm{d}x$
into $\int_\Omega \rho^2\,\mathrm{d}x - \iint_{\Omega \times \Omega} J(x - x')\rho(x')\rho(x)\,
\mathrm{d}x'\,\mathrm{d}x$ uses the boundary-free unit-mass condition
$\int_\Omega J(x - x')\,\mathrm{d}x' = 1$ for every $x \in \Omega$, which holds on the periodic
torus $\Omega = [0, L)^d$ with periodized unit-mass kernel $J$.
-/

public section

open MeasureTheory
open scoped Topology

namespace Papers.arxiv_2404_03990

/-! ### Section 2: Interaction Kernels `(J1)-(J3)` and Concrete 2D Radial Witness -/

/-- Standing kernel hypotheses on $\mathbb{R}^d$: $J \in C^2(\mathbb{R}^d)$ is nonnegative,
vanishes outside the open unit ball, integrates to $1$, and is radially symmetric. -/
structure IsInteractionKernel (d : ℕ) (J : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 J
  nonneg : ∀ x, 0 ≤ J x
  support_subset : ∀ x, 1 ≤ ‖x‖ → J x = 0
  integral_eq_one : ∫ x, J x = 1
  radial : ∃ g : ℝ → ℝ, ∀ x, J x = g ‖x‖

/-- An interaction kernel is continuous on $\mathbb{R}^d$. -/
theorem IsInteractionKernel.continuous {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ : IsInteractionKernel d J) : Continuous J :=
  hJ.contDiff.continuous

/-- Radial symmetry implies equal values on points of equal Euclidean norm. -/
theorem IsInteractionKernel.eq_of_norm_eq {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ : IsInteractionKernel d J) {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x‖ = ‖y‖) :
    J x = J y := by
  rcases hJ.radial with ⟨g, hg⟩
  rw [hg x, hg y, hxy]

/-- Radial symmetry implies reflection symmetry $J(-x) = J(x)$. -/
theorem IsInteractionKernel.even {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ : IsInteractionKernel d J) (x : EuclideanSpace ℝ (Fin d)) :
    J (-x) = J x :=
  hJ.eq_of_norm_eq (norm_neg x)

/-- The topological support of an interaction kernel is contained in the closed unit ball. -/
theorem IsInteractionKernel.tsupport_subset_closedBall {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ : IsInteractionKernel d J) :
    tsupport J ⊆ Metric.closedBall 0 1 := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hx (hJ.support_subset x (le_of_not_ge hlt))

/-- Every interaction kernel has compact topological support in $\mathbb{R}^d$. -/
theorem IsInteractionKernel.hasCompactSupport {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ : IsInteractionKernel d J) : HasCompactSupport J :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (isClosed_tsupport J) hJ.tsupport_subset_closedBall

/-- Every interaction kernel is Lebesgue integrable on $\mathbb{R}^d$. -/
theorem IsInteractionKernel.integrable {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ : IsInteractionKernel d J) : Integrable J :=
  hJ.continuous.integrable_of_hasCompactSupport hJ.hasCompactSupport

/-- Every interaction kernel is globally bounded above by a nonnegative constant. -/
theorem IsInteractionKernel.bounded {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ : IsInteractionKernel d J) : ∃ M ≥ 0, ∀ x, J x ≤ M := by
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn hne
      hJ.continuous.continuousOn
  refine ⟨J x₀, hJ.nonneg x₀, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx
    exact hx₀ hmem
  · rw [hJ.support_subset x (le_of_not_ge hx)]
    exact hJ.nonneg x₀

/-! #### Elementary $C^2$ Gluing and 2D Box Helpers for `stdRadialKernel2D` -/

private theorem continuous_if_le {f g : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f c = g c) : Continuous (fun u ↦ if u ≤ c then f u else g u) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u c with hlt | rfl | hgt
  · refine (hf.continuousAt).congr (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ ?_)
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hx) h).symm
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine hf.continuousAt.continuousWithinAt.congr
        (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h) (by simp)
    · refine (hg.continuousAt.continuousWithinAt.congr (fun x hx ↦ ?_) ?_)
      · rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
        · simp [hfg]
        · exact ite_eq_right_iff.mpr fun hle ↦ absurd hlt (not_lt_of_ge hle)
      · simp [hfg]
  · refine (hg.continuousAt).congr (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ ?_)
    exact (ite_eq_right_iff.mpr fun hle ↦ absurd (Set.mem_Ioi.mp hx) (not_lt_of_ge hle)).symm

private theorem hasDerivAt_if_le {f g f' g' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u) (hg : ∀ u, HasDerivAt g (g' u) u)
    (h0 : f c = g c) (h1 : f' c = g' c) (u : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ c then f x else g x) (if u ≤ c then f' u else g' u) u := by
  rcases lt_trichotomy u c with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    refine (hf u).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ ?_)
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hx).le h
  · have hleft : HasDerivWithinAt (fun x ↦ if x ≤ u then f x else g x) (f' u) (Set.Iic u) u :=
      (hf u).hasDerivWithinAt.congr (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h)
        (by simp)
    simp only [le_refl, ↓reduceIte]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    refine hleft.union ?_
    · rw [h1]
      refine (hg u).hasDerivWithinAt.congr (fun x hx ↦ ?_) (by simp [h0])
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
      · simp [h0]
      · exact ite_eq_right_iff.mpr fun hle ↦ absurd hlt (not_lt_of_ge hle)
  · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hgt (not_lt_of_ge hle)]
    refine (hg u).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ ?_)
    exact ite_eq_right_iff.mpr fun hle ↦ absurd (Set.mem_Ioi.mp hx) (not_lt_of_ge hle)

private theorem contDiff_two_if_le {f g f' g' f'' g'' : ℝ → ℝ} {c : ℝ}
    (hf1 : ∀ u, HasDerivAt f (f' u) u) (hg1 : ∀ u, HasDerivAt g (g' u) u)
    (hf2 : ∀ u, HasDerivAt f' (f'' u) u) (hg2 : ∀ u, HasDerivAt g' (g'' u) u)
    (hf2_cont : Continuous f'') (hg2_cont : Continuous g'')
    (h0 : f c = g c) (h1 : f' c = g' c) (h2 : f'' c = g'' c) :
    ContDiff ℝ 2 (fun u ↦ if u ≤ c then f u else g u) := by
  have hd1 := hasDerivAt_if_le hf1 hg1 h0 h1
  have hd2 := hasDerivAt_if_le hf2 hg2 h1 h2
  have hderiv1 : deriv (fun u ↦ if u ≤ c then f u else g u) =
      fun u ↦ if u ≤ c then f' u else g' u :=
    funext fun u ↦ (hd1 u).deriv
  have hderiv2 : deriv (fun u ↦ if u ≤ c then f' u else g' u) =
      fun u ↦ if u ≤ c then f'' u else g'' u :=
    funext fun u ↦ (hd2 u).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hd1 u).differentiableAt, by simp, ?_⟩
  rw [hderiv1, contDiff_one_iff_deriv, hderiv2]
  exact ⟨fun u ↦ (hd2 u).differentiableAt, continuous_if_le hf2_cont hg2_cont h2⟩

private noncomputable def euclid2EquivProdN : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euclid2EquivProdN :
    MeasureTheory.MeasurePreserving euclid2EquivProdN volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

private def closedBox2D (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc (-r) r ∧ y 1 ∈ Set.Icc (-r) r}

private theorem measurableSet_closedBox2D (r : ℝ) : MeasurableSet (closedBox2D r) :=
  euclid2EquivProdN.measurable (measurableSet_Icc.prod measurableSet_Icc)

private theorem volume_closedBox2D {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBox2D r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  have hpre : closedBox2D r = euclid2EquivProdN ⁻¹' (Set.Icc (-r) r ×ˢ Set.Icc (-r) r) := rfl
  rw [hpre,
    measurePreserving_euclid2EquivProdN.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (Measure.prod volume volume) (Set.Icc (-r) r ×ˢ Set.Icc (-r) r) = _
  rw [Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
    ← ENNReal.ofReal_mul (by positivity), sq]

private theorem norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def stdRadialProfile (u : ℝ) : ℝ :=
  if u ≤ 1 then (1 - u) ^ 3 else 0

private noncomputable def stdRadialUnnorm2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stdRadialProfile (‖x‖ ^ 2)

private theorem contDiff_stdRadialProfile : ContDiff ℝ 2 stdRadialProfile := by
  refine contDiff_two_if_le (f' := fun u ↦ -3 * (1 - u) ^ 2) (g' := fun _ ↦ 0)
    (f'' := fun u ↦ 6 * (1 - u)) (g'' := fun _ ↦ 0) ?_ (fun u ↦ hasDerivAt_const u 0)
    ?_ (fun u ↦ hasDerivAt_const u 0) (by fun_prop) continuous_const
    (by norm_num) (by norm_num) (by norm_num)
  · intro u
    have h0 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) _ u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow 3
    convert h0 using 1
    dsimp only [Pi.sub_apply, id_eq]
    ring
  · intro u
    have h0 : HasDerivAt (fun x : ℝ ↦ -3 * (1 - x) ^ 2) _ u :=
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow 2).const_mul (-3)
    convert h0 using 1
    dsimp only [Pi.sub_apply, id_eq]
    ring

private theorem contDiff_stdRadialUnnorm2D : ContDiff ℝ 2 stdRadialUnnorm2D :=
  contDiff_stdRadialProfile.comp (contDiff_norm_sq ℝ)

private theorem stdRadialUnnorm2D_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ stdRadialUnnorm2D x := by
  simp only [stdRadialUnnorm2D, stdRadialProfile]
  split_ifs with h
  · exact pow_nonneg (by linarith) 3
  · exact le_refl 0

private theorem stdRadialUnnorm2D_eq_zero_of_one_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 1 ≤ ‖x‖) : stdRadialUnnorm2D x = 0 := by
  simp only [stdRadialUnnorm2D, stdRadialProfile]
  split_ifs with h
  · have h1 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    have heq : ‖x‖ ^ 2 = 1 := le_antisymm h h1
    rw [heq]
    norm_num
  · rfl

private theorem integrable_stdRadialUnnorm2D : Integrable stdRadialUnnorm2D := by
  refine contDiff_stdRadialUnnorm2D.continuous.integrable_of_hasCompactSupport ?_
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (isClosed_tsupport _) (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall)
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hx (stdRadialUnnorm2D_eq_zero_of_one_le (le_of_not_ge hlt))

private theorem integral_stdRadialUnnorm2D_pos : 0 < ∫ y, stdRadialUnnorm2D y := by
  let B := closedBox2D (1 / 2)
  have hB_meas : MeasurableSet B := measurableSet_closedBox2D (1 / 2)
  have hB_vol : volume B = 1 := by
    rw [volume_closedBox2D (by norm_num)]
    norm_num
  have hB_fin : volume B ≠ ⊤ := by rw [hB_vol]; exact ENNReal.one_ne_top
  have h_ind_le : ∀ y, B.indicator (fun _ ↦ (1 / 8 : ℝ)) y ≤ stdRadialUnnorm2D y := by
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      rcases hy with ⟨⟨hy0_lo, hy0_hi⟩, ⟨hy1_lo, hy1_hi⟩⟩
      have hsq0 : (y 0) ^ 2 ≤ 1 / 4 := by nlinarith
      have hsq1 : (y 1) ^ 2 ≤ 1 / 4 := by nlinarith
      have hnorm_sq : ‖y‖ ^ 2 ≤ 1 / 2 := by
        rw [norm_sq_fin2]
        linarith
      have hle1 : stdRadialUnnorm2D y = (1 - ‖y‖ ^ 2) ^ 3 := by
        simp only [stdRadialUnnorm2D, stdRadialProfile, ite_eq_left (by linarith : ‖y‖ ^ 2 ≤ 1)]
      rw [hle1]
      have hbase : (1 / 2 : ℝ) ≤ 1 - ‖y‖ ^ 2 := by linarith
      calc
        (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
        _ ≤ (1 - ‖y‖ ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hbase 3
    · rw [Set.indicator_of_notMem hy]
      exact stdRadialUnnorm2D_nonneg y
  have h_ind_int : Integrable (B.indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 8 : ℝ)) :=
    (integrableOn_const (hs := hB_fin)).integrable_indicator hB_meas
  have h_le : (1 / 8 : ℝ) ≤ ∫ y, stdRadialUnnorm2D y := by
    have hint := integral_mono h_ind_int integrable_stdRadialUnnorm2D h_ind_le
    rw [integral_indicator hB_meas, setIntegral_const, Measure.real, hB_vol] at hint
    simpa using hint
  linarith

/-- Concrete 2D cubic-spline radial interaction kernel
$J(x) = Z_1^{-1} (1 - \|x\|^2)_+^3$ on $\mathbb{R}^2$, normalized to unit Lebesgue integral. -/
noncomputable def stdRadialKernel2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (if ‖x‖ ^ 2 ≤ 1 then (1 - ‖x‖ ^ 2) ^ 3 else 0) /
    ∫ y : EuclideanSpace ℝ (Fin 2), if ‖y‖ ^ 2 ≤ 1 then (1 - ‖y‖ ^ 2) ^ 3 else 0

theorem stdRadialKernel2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    stdRadialKernel2D x =
      (if ‖x‖ ^ 2 ≤ 1 then (1 - ‖x‖ ^ 2) ^ 3 else 0) /
        ∫ y : EuclideanSpace ℝ (Fin 2), if ‖y‖ ^ 2 ≤ 1 then (1 - ‖y‖ ^ 2) ^ 3 else 0 := by
  delta stdRadialKernel2D; rfl

/-- The explicit 2D cubic-spline kernel `stdRadialKernel2D` satisfies all kernel hypotheses
`(J1)-(J3)`. -/
theorem isInteractionKernel_stdRadialKernel2D : IsInteractionKernel 2 stdRadialKernel2D := by
  set Z : ℝ := ∫ y, stdRadialUnnorm2D y
  have hZ_pos : 0 < Z := integral_stdRadialUnnorm2D_pos
  have heq_fn : stdRadialKernel2D = fun x ↦ stdRadialUnnorm2D x / Z := by
    ext x
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq_fn]
    exact contDiff_stdRadialUnnorm2D.div_const Z
  · intro x
    rw [heq_fn]
    exact div_nonneg (stdRadialUnnorm2D_nonneg x) hZ_pos.le
  · intro x hx
    rw [heq_fn]
    simp only [stdRadialUnnorm2D_eq_zero_of_one_le hx, zero_div]
  · rw [heq_fn, integral_div, div_self hZ_pos.ne']
  · refine ⟨fun r ↦ stdRadialProfile (r ^ 2) / Z, fun x ↦ ?_⟩
    rw [heq_fn]
    rfl

/-! ### Section 2: Continuous Nonlocal Free Energy and First Variation -/

/-- Periodic box domain $\Omega = [0, L)^d \subset \mathbb{R}^d$. -/
def periodicDomain (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ico 0 L}

theorem periodicDomain_def (d : ℕ) (L : ℝ) :
    periodicDomain d L = {x | ∀ i : Fin d, x i ∈ Set.Ico 0 L} := by
  delta periodicDomain; rfl

theorem measurableSet_periodicDomain (d : ℕ) (L : ℝ) : MeasurableSet (periodicDomain d L) := by
  have heq : periodicDomain d L =
      (WithLp.ofLp) ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) L) := by
    ext x
    simp [periodicDomain_def]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

/-- Continuous nonlocal Cahn-Hilliard free energy functional
$\mathcal{E}(\rho) = \int_\Omega f(\rho(x))\,\mathrm{d}x +
\frac{1}{2} \iint_{\Omega \times \Omega} J(x - x')[\rho(x) - \rho(x')]^2\,
\mathrm{d}x'\,\mathrm{d}x$. -/
noncomputable def nonlocalFreeEnergy (d : ℕ) (L : ℝ) (f : ℝ → ℝ)
    (J ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in periodicDomain d L, f (ρ x)) +
    (1 / 2 : ℝ) * ∫ x in periodicDomain d L, ∫ x' in periodicDomain d L,
      J (x - x') * (ρ x - ρ x') ^ 2

/-- Spatial convolution $(J * \rho)(x) = \int_\Omega J(x - x') \rho(x')\,\mathrm{d}x'$ on
$\Omega = [0, L)^d$. -/
noncomputable def continuousConv (d : ℕ) (L : ℝ)
    (J ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x' in periodicDomain d L, J (x - x') * ρ x'

/-- Continuum chemical potential
$w(x) = \frac{\delta \mathcal{E}}{\delta \rho}(x) = f'(\rho(x)) + 2\rho(x) - 2(J * \rho)(x)$. -/
noncomputable def continuousChemPot (d : ℕ) (L : ℝ) (f' : ℝ → ℝ)
    (J ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f' (ρ x) + 2 * ρ x - 2 * continuousConv d L J ρ x

theorem nonlocalFreeEnergy_def (d : ℕ) (L : ℝ) (f : ℝ → ℝ)
    (J ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalFreeEnergy d L f J ρ =
      (∫ x in periodicDomain d L, f (ρ x)) +
        (1 / 2 : ℝ) * ∫ x in periodicDomain d L, ∫ x' in periodicDomain d L,
          J (x - x') * (ρ x - ρ x') ^ 2 := by
  delta nonlocalFreeEnergy; rfl

theorem continuousConv_def (d : ℕ) (L : ℝ)
    (J ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    continuousConv d L J ρ x = ∫ x' in periodicDomain d L, J (x - x') * ρ x' := by
  delta continuousConv; rfl

theorem continuousChemPot_def (d : ℕ) (L : ℝ) (f' : ℝ → ℝ)
    (J ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    continuousChemPot d L f' J ρ x = f' (ρ x) + 2 * ρ x - 2 * continuousConv d L J ρ x := by
  delta continuousChemPot; rfl

/-- Quadratic convolution expansion (Section 2, Eq. (7)):
$\mathcal{E}(\rho) = \int_\Omega f(\rho(x))\,\mathrm{d}x + \int_\Omega \rho(x)^2\,\mathrm{d}x -
\int_\Omega (J * \rho)(x)\,\rho(x)\,\mathrm{d}x$ for an even kernel $J$ normalized to
$\int_\Omega J(x - x')\,\mathrm{d}x' = 1$ on $\Omega$. -/
theorem nonlocalFreeEnergy_eq_sub_conv {d : ℕ} {L : ℝ} (f : ℝ → ℝ)
    {J ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ_even : ∀ z, J (-z) = J z)
    (hJ_mass : ∀ x ∈ periodicDomain d L, ∫ x' in periodicDomain d L, J (x - x') = 1)
    (hInt1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      J (p.1 - p.2) * (ρ p.1) ^ 2) (periodicDomain d L ×ˢ periodicDomain d L))
    (hInt2 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      J (p.1 - p.2) * (ρ p.2) ^ 2) (periodicDomain d L ×ˢ periodicDomain d L))
    (hInt12 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      J (p.1 - p.2) * ρ p.2 * ρ p.1) (periodicDomain d L ×ˢ periodicDomain d L)) :
    nonlocalFreeEnergy d L f J ρ =
      (∫ x in periodicDomain d L, f (ρ x)) +
        (∫ x in periodicDomain d L, (ρ x) ^ 2) -
        ∫ x in periodicDomain d L, continuousConv d L J ρ x * ρ x := by
  set Ω := periodicDomain d L
  have hΩ : MeasurableSet Ω := measurableSet_periodicDomain d L
  set μ := volume.restrict Ω
  have hsplit_fn : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      J (p.1 - p.2) * (ρ p.1 - ρ p.2) ^ 2) =
      (fun p ↦ J (p.1 - p.2) * (ρ p.1) ^ 2 + J (p.1 - p.2) * (ρ p.2) ^ 2) -
        (fun p ↦ 2 * (J (p.1 - p.2) * ρ p.2 * ρ p.1)) := by
    ext p
    dsimp only [Pi.sub_apply]
    ring
  have hInt1_μ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      J (p.1 - p.2) * (ρ p.1) ^ 2) (μ.prod μ) := by
    have h := hInt1
    change Integrable _ ((volume.prod volume).restrict (Ω ×ˢ Ω)) at h
    rw [← Measure.prod_restrict] at h
    exact h
  have hInt2_μ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      J (p.1 - p.2) * (ρ p.2) ^ 2) (μ.prod μ) := by
    have h := hInt2
    change Integrable _ ((volume.prod volume).restrict (Ω ×ˢ Ω)) at h
    rw [← Measure.prod_restrict] at h
    exact h
  have hInt12_μ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      J (p.1 - p.2) * ρ p.2 * ρ p.1) (μ.prod μ) := by
    have h := hInt12
    change Integrable _ ((volume.prod volume).restrict (Ω ×ˢ Ω)) at h
    rw [← Measure.prod_restrict] at h
    exact h
  have hI1 : ∫ p, J (p.1 - p.2) * (ρ p.1) ^ 2 ∂(μ.prod μ) = ∫ x in Ω, (ρ x) ^ 2 := by
    rw [integral_prod _ hInt1_μ]
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    dsimp only
    rw [integral_mul_const, hJ_mass x hx, one_mul]
  have hI2 : ∫ p, J (p.1 - p.2) * (ρ p.2) ^ 2 ∂(μ.prod μ) = ∫ x in Ω, (ρ x) ^ 2 := by
    rw [integral_prod_symm _ hInt2_μ]
    refine setIntegral_congr_fun hΩ fun x' hx' ↦ ?_
    dsimp only
    have hev : (fun x ↦ J (x - x') * (ρ x') ^ 2) = fun x ↦ J (x' - x) * (ρ x') ^ 2 := by
      ext x
      rw [← neg_sub x' x, hJ_even]
    rw [hev, integral_mul_const, hJ_mass x' hx', one_mul]
  have hI12 : ∫ p, J (p.1 - p.2) * ρ p.2 * ρ p.1 ∂(μ.prod μ) =
      ∫ x in Ω, continuousConv d L J ρ x * ρ x := by
    rw [integral_prod _ hInt12_μ]
    refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
    dsimp only
    rw [continuousConv_def, ← integral_mul_const]
  have hprod_int : (∫ x in Ω, ∫ x' in Ω, J (x - x') * (ρ x - ρ x') ^ 2) =
      ∫ p, J (p.1 - p.2) * (ρ p.1 - ρ p.2) ^ 2 ∂(μ.prod μ) := by
    rw [integral_prod _ (by rw [hsplit_fn]; exact (hInt1_μ.add hInt2_μ).sub (hInt12_μ.const_mul 2))]
  have hsub_int : ∫ p, J (p.1 - p.2) * (ρ p.1 - ρ p.2) ^ 2 ∂(μ.prod μ) =
      (∫ p, J (p.1 - p.2) * (ρ p.1) ^ 2 ∂(μ.prod μ) +
        ∫ p, J (p.1 - p.2) * (ρ p.2) ^ 2 ∂(μ.prod μ)) -
      2 * ∫ p, J (p.1 - p.2) * ρ p.2 * ρ p.1 ∂(μ.prod μ) := by
    let f1 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      J (p.1 - p.2) * (ρ p.1) ^ 2
    let f2 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      J (p.1 - p.2) * (ρ p.2) ^ 2
    let f12 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (J (p.1 - p.2) * ρ p.2 * ρ p.1)
    have hf1_int : Integrable f1 (μ.prod μ) := hInt1_μ
    have hf2_int : Integrable f2 (μ.prod μ) := hInt2_μ
    have h12_int : Integrable f12 (μ.prod μ) := hInt12_μ.const_mul 2
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        J (p.1 - p.2) * (ρ p.1 - ρ p.2) ^ 2) = (f1 + f2) - f12 := by
      ext p
      dsimp only [f1, f2, f12, Pi.add_apply, Pi.sub_apply]
      ring
    rw [heq]
    change ∫ p, (f1 + f2) p - f12 p ∂(μ.prod μ) = _
    rw [integral_sub (hf1_int.add hf2_int) h12_int]
    dsimp only [Pi.add_apply]
    rw [integral_add hf1_int hf2_int]
    dsimp only [f1, f2, f12]
    rw [integral_const_mul]
  rw [nonlocalFreeEnergy_def, hprod_int, hsub_int, hI1, hI2, hI12]
  ring

/-- Gâteaux first variation of the continuous nonlocal free energy along a perturbation
$\eta$: $\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon=0}
\mathcal{E}(\rho + \varepsilon \eta) = \int_\Omega w(x)\,\eta(x)\,\mathrm{d}x$, where
$w = f'(\rho) + 2\rho - 2 J * \rho$. -/
theorem hasDerivAt_nonlocalFreeEnergy {d : ℕ} {L : ℝ} {f f' : ℝ → ℝ}
    {J ρ η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ_even : ∀ z, J (-z) = J z)
    {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ))
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : ∀ᶠ ε in 𝓝 (0 : ℝ),
      IntegrableOn (fun x ↦ f (ρ x + ε * η x)) (periodicDomain d L))
    (hf'_int : IntegrableOn (fun x ↦ f' (ρ x) * η x) (periodicDomain d L))
    (hbound_int : IntegrableOn bound (periodicDomain d L))
    (hf_dom : ∀ᵐ x ∂(volume.restrict (periodicDomain d L)), ∀ ε ∈ s,
      ‖f' (ρ x + ε * η x) * η x‖ ≤ bound x)
    (hf_diff_ae : ∀ᵐ x ∂(volume.restrict (periodicDomain d L)), ∀ ε ∈ s,
      HasDerivAt (fun t ↦ f (ρ x + t * η x)) (f' (ρ x + ε * η x) * η x) ε)
    (hInt_ρ : IntegrableOn (fun x ↦ (ρ x) ^ 2) (periodicDomain d L))
    (hInt_η : IntegrableOn (fun x ↦ (η x) ^ 2) (periodicDomain d L))
    (hInt_ρη : IntegrableOn (fun x ↦ ρ x * η x) (periodicDomain d L))
    (hInt_conv_ρ : IntegrableOn (fun x ↦ continuousConv d L J ρ x * ρ x) (periodicDomain d L))
    (hInt_conv_η : IntegrableOn (fun x ↦ continuousConv d L J η x * η x) (periodicDomain d L))
    (hInt_conv_ρη : IntegrableOn (fun x ↦ continuousConv d L J ρ x * η x) (periodicDomain d L))
    (hInt_conv_ηρ : IntegrableOn (fun x ↦ continuousConv d L J η x * ρ x) (periodicDomain d L))
    (hFubini_ρη : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      J (p.1 - p.2) * η p.2 * ρ p.1) (periodicDomain d L ×ˢ periodicDomain d L))
    (hExpand : ∀ ε : ℝ,
      nonlocalFreeEnergy d L f J (fun x ↦ ρ x + ε * η x) =
        (∫ x in periodicDomain d L, f (ρ x + ε * η x)) +
          (∫ x in periodicDomain d L, (ρ x + ε * η x) ^ 2) -
          ∫ x in periodicDomain d L,
            continuousConv d L J (fun y ↦ ρ y + ε * η y) x * (ρ x + ε * η x))
    (hConv_lin : ∀ (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      continuousConv d L J (fun y ↦ ρ y + ε * η y) x =
        continuousConv d L J ρ x + ε * continuousConv d L J η x) :
    HasDerivAt (fun ε : ℝ ↦ nonlocalFreeEnergy d L f J (fun x ↦ ρ x + ε * η x))
      (∫ x in periodicDomain d L, continuousChemPot d L f' J ρ x * η x) 0 := by
  set Ω := periodicDomain d L
  have hΩ : MeasurableSet Ω := measurableSet_periodicDomain d L
  set μ := volume.restrict Ω
  have hf0 : Integrable (fun x ↦ f (ρ x + 0 * η x)) μ := by
    simpa [IntegrableOn, μ] using hf_int.self_of_nhds
  have h_loc := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun ε x ↦ f (ρ x + ε * η x))
    (F' := fun ε x ↦ f' (ρ x + ε * η x) * η x) (bound := bound) (x₀ := 0) (μ := μ)
    hs
    (hf_int.mono fun _ h ↦ h.aestronglyMeasurable)
    hf0
    (by simpa using hf'_int.aestronglyMeasurable)
    hf_dom
    hbound_int
    hf_diff_ae).2
  simp only [zero_mul, add_zero] at h_loc
  dsimp only [μ] at h_loc
  have h_quad : HasDerivAt
      (fun ε : ℝ ↦ ∫ x in Ω, (ρ x + ε * η x) ^ 2)
      (∫ x in Ω, 2 * ρ x * η x) 0 := by
    have hpoly : (fun ε : ℝ ↦ ∫ x in Ω, (ρ x + ε * η x) ^ 2) =
        fun ε : ℝ ↦ (∫ x in Ω, (ρ x) ^ 2) +
          ε * (∫ x in Ω, 2 * ρ x * η x) + ε ^ 2 * (∫ x in Ω, (η x) ^ 2) := by
      ext ε
      let g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (ρ x) ^ 2
      let g2 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ε * (2 * ρ x * η x)
      let g3 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ε ^ 2 * (η x) ^ 2
      have hg1_int : Integrable g1 μ := hInt_ρ
      have hInt_mid : Integrable g2 μ := by
        have hfn_mid : g2 = fun x ↦ (2 * ε) * (ρ x * η x) := funext fun x ↦ by dsimp only [g2]; ring
        rw [hfn_mid]
        exact hInt_ρη.const_mul (2 * ε)
      have hInt_top : Integrable g3 μ := hInt_η.const_mul (ε ^ 2)
      have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦ (ρ x + ε * η x) ^ 2) = (g1 + g2) + g3 := by
        ext x; dsimp only [g1, g2, g3, Pi.add_apply]; ring
      change ∫ x, (ρ x + ε * η x) ^ 2 ∂μ = _
      rw [hfn]
      change ∫ x, (g1 + g2) x + g3 x ∂μ = _
      rw [integral_add (hg1_int.add hInt_mid) hInt_top]
      dsimp only [Pi.add_apply]
      rw [integral_add hg1_int hInt_mid]
      dsimp only [g1, g2, g3, μ]
      rw [integral_const_mul, integral_const_mul]
    rw [hpoly]
    have hd := (((hasDerivAt_const (0 : ℝ) (∫ x in Ω, (ρ x) ^ 2)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (∫ x in Ω, 2 * ρ x * η x))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (∫ x in Ω, (η x) ^ 2)))
    convert hd using 1
    · ext ε
      dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]
    · simp
  have h_conv : HasDerivAt
      (fun ε : ℝ ↦ ∫ x in Ω, continuousConv d L J (fun y ↦ ρ y + ε * η y) x * (ρ x + ε * η x))
      (∫ x in Ω, (continuousConv d L J ρ x * η x + continuousConv d L J η x * ρ x)) 0 := by
    have hpoly : (fun ε : ℝ ↦
        ∫ x in Ω, continuousConv d L J (fun y ↦ ρ y + ε * η y) x * (ρ x + ε * η x)) =
        fun ε : ℝ ↦ (∫ x in Ω, continuousConv d L J ρ x * ρ x) +
          ε * (∫ x in Ω, (continuousConv d L J ρ x * η x + continuousConv d L J η x * ρ x)) +
          ε ^ 2 * (∫ x in Ω, continuousConv d L J η x * η x) := by
      ext ε
      let g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ continuousConv d L J ρ x * ρ x
      let g2 : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun x ↦ ε * (continuousConv d L J ρ x * η x + continuousConv d L J η x * ρ x)
      let g3 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ε ^ 2 * (continuousConv d L J η x * η x)
      have hg1_int : Integrable g1 μ := hInt_conv_ρ
      have hInt_mid : Integrable g2 μ :=
        (hInt_conv_ρη.add hInt_conv_ηρ).const_mul ε
      have hInt_top : Integrable g3 μ :=
        hInt_conv_η.const_mul (ε ^ 2)
      have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦
          continuousConv d L J (fun y ↦ ρ y + ε * η y) x * (ρ x + ε * η x)) = (g1 + g2) + g3 := by
        ext x
        dsimp only [g1, g2, g3, Pi.add_apply]
        rw [hConv_lin ε x]
        ring
      change ∫ x, continuousConv d L J (fun y ↦ ρ y + ε * η y) x * (ρ x + ε * η x) ∂μ = _
      rw [hfn]
      change ∫ x, (g1 + g2) x + g3 x ∂μ = _
      rw [integral_add (hg1_int.add hInt_mid) hInt_top]
      dsimp only [Pi.add_apply]
      rw [integral_add hg1_int hInt_mid]
      dsimp only [g1, g2, g3, μ]
      rw [integral_const_mul, integral_const_mul]
    rw [hpoly]
    have hd := (((hasDerivAt_const (0 : ℝ) (∫ x in Ω, continuousConv d L J ρ x * ρ x)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const
        (∫ x in Ω, (continuousConv d L J ρ x * η x + continuousConv d L J η x * ρ x)))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (∫ x in Ω, continuousConv d L J η x * η x)))
    convert hd using 1
    · ext ε
      dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]
    · simp
  have h_symm_conv : (∫ x in Ω, continuousConv d L J η x * ρ x) =
      ∫ x in Ω, continuousConv d L J ρ x * η x := by
    have hFubini_μ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        J (p.1 - p.2) * η p.2 * ρ p.1) (μ.prod μ) := by
      have h := hFubini_ρη
      change Integrable _ ((volume.prod volume).restrict (Ω ×ˢ Ω)) at h
      rw [← Measure.prod_restrict] at h
      exact h
    have h1 : (∫ x in Ω, continuousConv d L J η x * ρ x) =
        ∫ p, J (p.1 - p.2) * η p.2 * ρ p.1 ∂(μ.prod μ) := by
      rw [integral_prod _ hFubini_μ]
      refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
      dsimp only
      rw [continuousConv_def, ← integral_mul_const]
    have h2 : (∫ x in Ω, continuousConv d L J ρ x * η x) =
        ∫ p, J (p.1 - p.2) * η p.2 * ρ p.1 ∂(μ.prod μ) := by
      rw [integral_prod_symm _ hFubini_μ]
      refine setIntegral_congr_fun hΩ fun x' _ ↦ ?_
      dsimp only
      rw [continuousConv_def, ← integral_mul_const]
      refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
      rw [← neg_sub x' x, hJ_even]
      ring
    rw [h1, h2]
  have h_tot' : HasDerivAt (fun ε : ℝ ↦ (∫ x in Ω, f (ρ x + ε * η x)) +
      (∫ x in Ω, (ρ x + ε * η x) ^ 2) -
      ∫ x in Ω, continuousConv d L J (fun y ↦ ρ y + ε * η y) x * (ρ x + ε * η x))
      ((∫ x in Ω, f' (ρ x) * η x) + (∫ x in Ω, 2 * ρ x * η x) -
        ∫ x in Ω, (continuousConv d L J ρ x * η x + continuousConv d L J η x * ρ x)) 0 :=
    (h_loc.add h_quad).sub h_conv
  have h_fn_eq : (fun ε : ℝ ↦ (∫ x in Ω, f (ρ x + ε * η x)) +
      (∫ x in Ω, (ρ x + ε * η x) ^ 2) -
      ∫ x in Ω, continuousConv d L J (fun y ↦ ρ y + ε * η y) x * (ρ x + ε * η x)) =
      fun ε : ℝ ↦ nonlocalFreeEnergy d L f J (fun x ↦ ρ x + ε * η x) :=
    funext fun ε ↦ (hExpand ε).symm
  have h_val_eq : (∫ x in Ω, f' (ρ x) * η x) + (∫ x in Ω, 2 * ρ x * η x) -
      (∫ x in Ω, (continuousConv d L J ρ x * η x + continuousConv d L J η x * ρ x)) =
      ∫ x in Ω, continuousChemPot d L f' J ρ x * η x := by
    have hInt_2ρη : IntegrableOn (fun x ↦ 2 * ρ x * η x) Ω := by
      have hfn_2ρη : (fun x ↦ 2 * ρ x * η x) = fun x ↦ 2 * (ρ x * η x) :=
        funext fun x ↦ by ring
      rw [hfn_2ρη]
      exact hInt_ρη.const_mul 2
    have hInt_2conv : IntegrableOn (fun x ↦ 2 * (continuousConv d L J ρ x * η x)) Ω :=
      hInt_conv_ρη.const_mul 2
    have h1 : (∫ x in Ω, f' (ρ x) * η x) + (∫ x in Ω, 2 * ρ x * η x) =
        ∫ x in Ω, (f' (ρ x) * η x + 2 * ρ x * η x) :=
      (integral_add hf'_int hInt_2ρη).symm
    have h2 : (∫ x in Ω, (continuousConv d L J ρ x * η x + continuousConv d L J η x * ρ x)) =
        ∫ x in Ω, 2 * (continuousConv d L J ρ x * η x) := by
      rw [integral_add hInt_conv_ρη hInt_conv_ηρ, h_symm_conv, ← two_mul, ← integral_const_mul]
    rw [h1, h2, ← integral_sub (f := fun x ↦ f' (ρ x) * η x + 2 * ρ x * η x)
        (g := fun x ↦ 2 * (continuousConv d L J ρ x * η x))
        (hf'_int.add hInt_2ρη) hInt_2conv]
    refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
    rw [continuousChemPot_def]
    ring
  rwa [h_fn_eq, h_val_eq] at h_tot'

end Papers.arxiv_2404_03990
