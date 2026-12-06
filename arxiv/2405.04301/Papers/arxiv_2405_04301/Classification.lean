module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04301.Asymptotics
public import Papers.arxiv_2405_04301.Monotonicity
public import Papers.arxiv_2405_04301.PeriodicQuadrature
public import Papers.arxiv_2405_04301.Rigidity

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification, Multiplicity, Geometric Reconstruction, and Figure Summaries

Proofs of the main classification and non-uniqueness theorems of `arXiv:2405.04301` under standard
Lean axioms: Problem 1.1 and Problem 1.3 geometric reconstruction equivalences, Theorem 1.2
(`theorem_1_2_i`, `theorem_1_2_ii`, `theorem_1_2_iii`, `theorem_1_2`), Theorem 1.3
(`theorem_1_3_ii`, `theorem_1_3`), Theorem 1.4 (`theorem_1_4` with $j$-fold symmetric $h$-convex
curves and bodies in $\mathbb{H}^2$), Figure 1 and Figure 2 regime classifications, and joint
non-vacuity witnesses.

## Main declarations

* `geom_reconstruction_of_weightedSol`, `prob_1_3_isotropic_sol_iff`,
  `prob_1_1_isotropic_sol_iff`: reconstruction of smooth uniformly $h$-convex bounded domains
  `planarHoroBody φ` and curves `planarHoroCurve φ` solving Problems 1.1 and 1.3 ($n = 1$,
  $f \equiv \gamma$).
* `gammaThresholdPQL_eq_weightedConstLHS`, `gammaThresholdPQL_pos`: algebraic identity and
  positivity for $\gamma_{p, q, l}$.
* `theorem_1_4`: multiplicity ($\ge l + 1$ solutions) and $j$-fold symmetric $h$-convex curves
  and bodies for $l \ge 1$, $p < -1$, $q \ge 1$, $q - p > 2(l + 1)^2$, and $\gamma >
  \gamma_{p, q, l}$.
* `theorem_1_3_ii`, `theorem_1_3`: complete uniqueness classification for the $q$-weighted
  isotropic horospherical $p$-Minkowski problem.
* `theorem_1_2_i`, `theorem_1_2_ii`, `theorem_1_2_iii`, `theorem_1_2`: complete uniqueness
  ($-7 \le p < -1$) and multiplicity ($p < -7$) classification for the unweighted problem.
* `fig_1_classification`, `fig_2_weighted_dichotomy`: Figure 1 and Figure 2 parameter-plane
  solution-count and dichotomy summaries.
* `nonvacuity_theorem_1_2_i`, `nonvacuity_theorem_1_2_iii`, `nonvacuity_theorem_1_3`,
  `nonvacuity_theorem_1_4`: explicit joint parameter witnesses.

## Source correspondence

* `main.tex` (`arXiv:2405.04301`) — Problem 1.1
  (`\label{prob-horospherical p-Minkowski problem}`, lines 154–176), Problem 1.3
  (`\label{prob q-weighted-horospherical p-Minkowski problem}`, lines 259–276), Theorem 1.2
  (`\label{Thm1.2}`, lines 200–214 and Section 5 lines 711–733), Figure 1 (`\label{fig-1}`,
  lines 216–249), Theorem 1.3 (`\label{Thm1.3}`, lines 278–288, Section 6.1 lines 741–770, and
  Section 6.4 lines 1130–1140), Theorem 1.4 (`\label{Thm1.4}`, lines 291–301 and Section 6.4
  lines 1144–1153), and Figure 2 (`\label{fig-2}`, lines 303–325).

## Formalization Notes

See `README.md#formalization-notes` and `Rigidity.lean` for Theorem 1.1(4) Eq. (1.3) and
`AndrewsMonotonicity.lean` for Proposition 6.11. Theorems 1.2, 1.3, and 1.4 are proved without
modification.
-/

public section

open ConvexBody Hyperboloid MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2405_04301

private lemma rpow_neg_two_eq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

/-! ### Part 1: Geometric Reconstruction for Isotropic Minkowski Problems -/

/-- Every smooth $2\pi$-periodic positive solution `φ` of `IsWeightedHoroMinkowskiSol p q γ φ`
($\gamma > 0$) is an admissible planar horospherical support function whose reconstructed
$h$-convex body `planarHoroBody φ` is bounded, uniformly $h$-convex, and recovers `φ` as its
exponential horospherical support function on both `planarHoroBody φ` and the boundary curve
`Set.range (planarHoroCurve φ _)`. -/
theorem geom_reconstruction_of_weightedSol {p q γ : ℝ} {φ : ℝ → ℝ} (hγ : 0 < γ)
    (hsol : IsWeightedHoroMinkowskiSol p q γ φ) :
    IsPlanarHoroSupportFun φ ∧
      TauCeti.Hyperboloid.IsHConvexBody (planarHoroBody φ) ∧
      (∀ θ, TauCeti.Hyperboloid.horoExpSupport (planarHoroBody φ) (planarUnitVec θ) = φ θ) ∧
      (∀ θ, TauCeti.Hyperboloid.horoExpSupport
        (Set.range (planarHoroCurve φ (hsol.isPlanarHoroSupportFun hγ).pos))
        (planarUnitVec θ) = φ θ) := by
  have hadm := hsol.isPlanarHoroSupportFun hγ
  exact ⟨hadm, isHConvexBody_planarHoroBody hadm,
    fun θ ↦ horoExpSupport_planarHoroBody hadm θ,
    fun θ ↦ horoExpSupport_range_planarHoroCurve hadm θ⟩

/-- Geometric equivalence for the isotropic $q$-weighted horospherical $p$-Minkowski ODE ($n = 1$,
constant density $\gamma > 0$): `φ` solves `IsWeightedHoroMinkowskiSol p q γ φ` if and only if
`φ` is a smooth admissible support function reconstructing a smooth uniformly $h$-convex bounded
domain `planarHoroBody φ` with support function `φ` solving the weighted curvature ODE. -/
theorem prob_1_3_isotropic_sol_iff {p q γ : ℝ} {φ : ℝ → ℝ} (hγ : 0 < γ) :
    IsWeightedHoroMinkowskiSol p q γ φ ↔
      ContDiff ℝ ∞ φ ∧ IsPlanarHoroSupportFun φ ∧
        TauCeti.Hyperboloid.IsHConvexBody (planarHoroBody φ) ∧
        (∀ θ, TauCeti.Hyperboloid.horoExpSupport (planarHoroBody φ) (planarUnitVec θ) = φ θ) ∧
        ∀ θ, (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) * planarHoroCurvOp φ θ = γ := by
  refine ⟨fun hsol ↦ ?_, fun ⟨hc, hadm, _, _, hode⟩ ↦
    ⟨hc, hadm.periodic, hadm.pos, hode⟩⟩
  obtain ⟨hadm, hbody, hsup, _⟩ := geom_reconstruction_of_weightedSol hγ hsol
  exact ⟨hsol.1, hadm, hbody, hsup, hsol.2.2.2⟩

/-- Geometric equivalence for the isotropic unweighted horospherical $p$-Minkowski ODE ($n = 1$,
constant density $\gamma > 0$): `φ` solves `IsHoroMinkowskiSol p γ φ` if and only if `φ` is a
smooth admissible support function reconstructing a smooth uniformly $h$-convex bounded domain
`planarHoroBody φ` with support function `φ` solving $\varphi^{-p} A[\varphi] = \gamma$. -/
theorem prob_1_1_isotropic_sol_iff {p γ : ℝ} {φ : ℝ → ℝ} (hγ : 0 < γ) :
    IsHoroMinkowskiSol p γ φ ↔
      ContDiff ℝ ∞ φ ∧ IsPlanarHoroSupportFun φ ∧
        TauCeti.Hyperboloid.IsHConvexBody (planarHoroBody φ) ∧
        (∀ θ, TauCeti.Hyperboloid.horoExpSupport (planarHoroBody φ) (planarUnitVec θ) = φ θ) ∧
        ∀ θ, (φ θ) ^ (-p) * planarHoroCurvOp φ θ = γ := by
  rw [← isWeightedHoroMinkowskiSol_one_iff, prob_1_3_isotropic_sol_iff hγ]
  simp only [sub_self, Real.rpow_zero, mul_one]

/-! ### Part 2: Threshold Identities and Multiplicity for Weighted Solutions -/

/-- Exact algebraic identity $\gamma_{p, q, l} = \mathrm{weightedConstLHS}(p, q, u_{p, q, l}^2)$
whenever $p < -1$, $q \ge 1$, $l \ge 1$, and $q - p > 2(l + 1)^2$. -/
theorem gammaThresholdPQL_eq_weightedConstLHS {p q : ℝ} {l : ℕ}
    (hp : p < -1) (hq : 1 ≤ q) (hl : 1 ≤ l) (hqp : 2 * ((l : ℝ) + 1) ^ 2 < q - p) :
    gammaThresholdPQL p q l = weightedConstLHS p q ((uThresholdPQL p q l) ^ 2) := by
  set u := uThresholdPQL p q l
  have hu_pos : 0 < u := zero_lt_one.trans (uThresholdPQL_spec hp hq hl hqp).1
  have hu2_inv : (u ^ 2)⁻¹ = u ^ (-2 : ℝ) := (rpow_neg_two_eq hu_pos).symm
  have hw_pos : 0 < u ^ 2 + u ^ (-2 : ℝ) := by rw [← hu2_inv]; positivity
  have hp_fac : (u ^ 2) ^ (-p) = u ^ (-2 * p) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; congr 1; push_cast; ring
  have h1 : u ^ (-2 * p) * u ^ 2 = u ^ (2 - 2 * p) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; congr 1; push_cast; ring
  have h2 : u ^ (-2 * p) * u ^ (-2 : ℝ) = u ^ (-2 - 2 * p) := by
    rw [← Real.rpow_add hu_pos]; congr 1; ring
  have h2q : (2 : ℝ) ^ (-q) = ((2 : ℝ) ^ (q - 1))⁻¹ * 2⁻¹ := by
    rw [← Real.rpow_neg_one 2, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
    congr 1; ring
  rw [gammaThresholdPQL_def, weightedConstLHS_def]
  change 2 ^ (-q) * (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) *
      (u ^ (2 - 2 * p) - u ^ (-2 - 2 * p)) =
    (u ^ 2) ^ (-p) * ((u ^ 2 + (u ^ 2)⁻¹) / 2) ^ (q - 1) * ((u ^ 2 - (u ^ 2)⁻¹) / 2)
  rw [hu2_inv, Real.div_rpow hw_pos.le zero_le_two, hp_fac, h2q, ← h1, ← h2]
  ring

/-- Strict positivity $0 < \gamma_{p, q, l}$ for $p < -1$, $q \ge 1$, $l \ge 1$, and
$q - p > 2(l + 1)^2$. -/
theorem gammaThresholdPQL_pos {p q : ℝ} {l : ℕ}
    (hp : p < -1) (hq : 1 ≤ q) (hl : 1 ≤ l) (hqp : 2 * ((l : ℝ) + 1) ^ 2 < q - p) :
    0 < gammaThresholdPQL p q l := by
  rw [gammaThresholdPQL_eq_weightedConstLHS hp hq hl hqp]
  have hu_gt1 := (uThresholdPQL_spec hp hq hl hqp).1
  have h0 : weightedConstLHS p q 1 = 0 := by simp [weightedConstLHS_def]
  exact h0 ▸ strictMonoOn_weightedConstLHS (by linarith : p ≤ 0) hq le_rfl
    (one_le_pow₀ hu_gt1.le) (one_lt_pow₀ hu_gt1 two_ne_zero)

private lemma exists_energy_period_eq_pi_div_two_mul {p q γ : ℝ} {l j : ℕ}
    (hp : p < -1) (hq : 1 ≤ q) (hl : 1 ≤ l) (hqp : 2 * ((l : ℝ) + 1) ^ 2 < q - p)
    (hγ : gammaThresholdPQL p q l < γ) (hj_lo : 2 ≤ j) (hj_hi : j ≤ l + 1) :
    ∃ E > minEnergyPQ p q γ, periodThetaPQ p q γ E = Real.pi / (2 * (j : ℝ)) := by
  have hγ_pos : 0 < γ := (gammaThresholdPQL_pos hp hq hl hqp).trans hγ
  have hp_neg : p < 0 := hp.trans (by norm_num)
  set uγ := uCritPQ p q γ
  have hu_thr_gt1 := (uThresholdPQL_spec hp hq hl hqp).1
  have huγ_gt1 := (uCritPQ_spec hp_neg hq hγ_pos).1
  have hmono_lhs : weightedConstLHS p q ((uThresholdPQL p q l) ^ 2) <
      weightedConstLHS p q (uγ ^ 2) := by
    rw [← gammaThresholdPQL_eq_weightedConstLHS hp hq hl hqp,
      weightedConstLHS_uCritPQ_sq_eq hp_neg hq hγ_pos]
    exact hγ
  have hu_sq_lt : (uThresholdPQL p q l) ^ 2 < uγ ^ 2 := by
    by_contra! hge
    linarith [(strictMonoOn_weightedConstLHS (by linarith : p ≤ 0) hq).monotoneOn
      (one_le_pow₀ huγ_gt1.le) (one_le_pow₀ hu_thr_gt1.le) hge]
  have hu_lt : uThresholdPQL p q l < uγ := by
    nlinarith [zero_lt_one.trans hu_thr_gt1, zero_lt_one.trans huγ_gt1]
  have hpsi_lt : 2 * ((l : ℝ) + 1) ^ 2 < psiEq15 p q uγ := by
    rw [← (uThresholdPQL_spec hp hq hl hqp).2]
    exact strictMonoOn_psiEq15 hp hq hu_thr_gt1 huγ_gt1 hu_lt
  have hR_eq : (2 - 2 * p) + (2 + 2 * p) * uγ ^ (-4 : ℝ) +
      (2 * q - 2) * (1 - uγ ^ (-4 : ℝ)) ^ 2 / (1 + uγ ^ (-4 : ℝ)) = 2 * psiEq15 p q uγ := by
    rw [psiEq15_def]; ring
  have hj_real : (j : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hj_hi
  have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
  have hR_gt : (2 * (j : ℝ)) ^ 2 < (2 - 2 * p) + (2 + 2 * p) * uγ ^ (-4 : ℝ) +
      (2 * q - 2) * (1 - uγ ^ (-4 : ℝ)) ^ 2 / (1 + uγ ^ (-4 : ℝ)) := by
    rw [hR_eq]
    have h1 : (2 * (j : ℝ)) ^ 2 ≤ (2 * ((l : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  have hlim_lt : Real.pi / Real.sqrt ((2 - 2 * p) + (2 + 2 * p) * uγ ^ (-4 : ℝ) +
      (2 * q - 2) * (1 - uγ ^ (-4 : ℝ)) ^ 2 / (1 + uγ ^ (-4 : ℝ))) <
      Real.pi / (2 * (j : ℝ)) :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) ((Real.lt_sqrt (by positivity)).mpr hR_gt)
  have htarget_lt : Real.pi / (2 * (j : ℝ)) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
  have hlim := tendsto_periodThetaPQ_E_nhdsGT_minEnergy hp.le hq hγ_pos
  dsimp only at hlim
  obtain ⟨E₁, hE₁_lt, hE₁_gt⟩ :=
    ((hlim.eventually (Iio_mem_nhds hlim_lt)).and self_mem_nhdsWithin).exists
  have hE₁_mem : minEnergyPQ p q γ < E₁ := hE₁_gt
  obtain ⟨E₂, hE₂_gt, hE₂_ge⟩ :=
    (((tendsto_periodThetaPQ_E_atTop hp.le hq hγ_pos).eventually
      (Ioi_mem_nhds htarget_lt)).and (Ici_mem_atTop (E₁ + 1))).exists
  have hE₁₂ : E₁ ≤ E₂ := by linarith [mem_Ici.mp hE₂_ge]
  have hcont_E : ContinuousOn (fun E ↦ periodThetaPQ p q γ E) (Icc E₁ E₂) :=
    (continuousOn_periodThetaPQ hp.le hq).comp (f := fun E : ℝ ↦ (γ, E))
      (t := periodDomainBarD1 p q) (continuous_const.prodMk continuous_id).continuousOn
      fun E hE ↦ ⟨hγ_pos, hE₁_mem.trans_le hE.1⟩
  obtain ⟨E, hE_mem, hE_eq⟩ := intermediate_value_Icc hE₁₂ hcont_E
    ⟨(mem_Iio.mp hE₁_lt).le, (mem_Ioi.mp hE₂_gt).le⟩
  exact ⟨E, hE₁_mem.trans_le hE_mem.1, hE_eq⟩

/-- Multiplicity and $j$-fold rotational symmetry for integer $l \ge 1$ and parameters $p < -1$,
$q \ge 1$, $q - p > 2(l + 1)^2$, and $\gamma > \gamma_{p, q, l}$: there exist at least $l + 1$
distinct smooth $2\pi$-periodic positive solutions of `IsWeightedHoroMinkowskiSol p q γ`, and for
every integer $2 \le j \le l + 1$, there exists a non-constant solution `φ` with minimal positive
period $2\pi / j$ whose reconstructed $h$-convex curve and body in $\mathbb{H}^2$ have exact
$j$-fold rotational symmetry. -/
theorem theorem_1_4 {p q γ : ℝ} {l : ℕ}
    (hl : 1 ≤ l) (hp : p < -1) (hq : 1 ≤ q) (hqp : 2 * ((l : ℝ) + 1) ^ 2 < q - p)
    (hγ : gammaThresholdPQL p q l < γ) :
    (∃ Φ : Fin (l + 1) → (ℝ → ℝ), Function.Injective Φ ∧
        ∀ i, IsWeightedHoroMinkowskiSol p q γ (Φ i)) ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ l + 1 →
        ∃ (φ : ℝ → ℝ) (hpos : ∀ θ, 0 < φ θ),
          IsWeightedHoroMinkowskiSol p q γ φ ∧
          (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧
          Function.Periodic φ (2 * Real.pi / (j : ℝ)) ∧
          (∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)), ¬ Function.Periodic φ t) ∧
          TauCeti.Hyperboloid.IsHConvexBody (planarHoroBody φ) ∧
          (∀ θ, TauCeti.Hyperboloid.horoExpSupport (planarHoroBody φ) (planarUnitVec θ) = φ θ) ∧
          (planarHyperboloidRot (2 * Real.pi / (j : ℝ)) ''
              Set.range (planarHoroCurve φ hpos) =
            Set.range (planarHoroCurve φ hpos) ∧
            ∀ α ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)),
              planarHyperboloidRot α '' Set.range (planarHoroCurve φ hpos) ≠
                Set.range (planarHoroCurve φ hpos)) ∧
          (planarHyperboloidRot (2 * Real.pi / (j : ℝ)) '' planarHoroBody φ = planarHoroBody φ ∧
            ∀ α ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)),
              planarHyperboloidRot α '' planarHoroBody φ ≠ planarHoroBody φ) := by
  have hγ_pos : 0 < γ := (gammaThresholdPQL_pos hp hq hl hqp).trans hγ
  have hbranch : ∀ j : ℕ, 2 ≤ j → j ≤ l + 1 →
      ∃ (φ : ℝ → ℝ) (hpos : ∀ θ, 0 < φ θ),
        IsWeightedHoroMinkowskiSol p q γ φ ∧
        (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧
        Function.Periodic φ (2 * Real.pi / (j : ℝ)) ∧
        (∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)), ¬ Function.Periodic φ t) ∧
        TauCeti.Hyperboloid.IsHConvexBody (planarHoroBody φ) ∧
        (∀ θ, TauCeti.Hyperboloid.horoExpSupport (planarHoroBody φ) (planarUnitVec θ) = φ θ) ∧
        (planarHyperboloidRot (2 * Real.pi / (j : ℝ)) ''
            Set.range (planarHoroCurve φ hpos) =
          Set.range (planarHoroCurve φ hpos) ∧
          ∀ α ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)),
            planarHyperboloidRot α '' Set.range (planarHoroCurve φ hpos) ≠
              Set.range (planarHoroCurve φ hpos)) ∧
        (planarHyperboloidRot (2 * Real.pi / (j : ℝ)) '' planarHoroBody φ = planarHoroBody φ ∧
          ∀ α ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)),
            planarHyperboloidRot α '' planarHoroBody φ ≠ planarHoroBody φ) := by
    intro j hj_lo hj_hi
    obtain ⟨E, hE, hΘ⟩ :=
      exists_energy_period_eq_pi_div_two_mul hp hq hl hqp hγ hj_lo hj_hi
    obtain ⟨φ, hsol, hnc, _, hper, hmin, _⟩ :=
      exists_periodic_nonconst_weightedSol_with_minimalPeriod hp.le hq hγ_pos hE (by omega) hΘ
    have hadm := hsol.isPlanarHoroSupportFun hγ_pos
    have hrot_curve :=
      image_planarHyperboloidRot_range_planarHoroCurve_eq_self_iff hadm (2 * Real.pi / (j : ℝ))
    have hrot_body :=
      image_planarHyperboloidRot_planarHoroBody_eq_self_iff hadm (2 * Real.pi / (j : ℝ))
    refine ⟨φ, hadm.pos, hsol, hnc, hper, hmin, isHConvexBody_planarHoroBody hadm,
      fun θ ↦ horoExpSupport_planarHoroBody hadm θ, ⟨hrot_curve.mpr hper, fun α hα ↦ ?_⟩,
      ⟨hrot_body.mpr hper, fun α hα ↦ ?_⟩⟩
    · rw [ne_eq, image_planarHyperboloidRot_range_planarHoroCurve_eq_self_iff hadm α]
      exact hmin α hα
    · rw [ne_eq, image_planarHyperboloidRot_planarHoroBody_eq_self_iff hadm α]
      exact hmin α hα
  have hbranch' := hbranch
  choose φj _hposj hsolj hncj hperj hminj _ _ _ _ using hbranch'
  obtain ⟨c₀, ⟨hc₀_pos, hc₀_eq⟩, _⟩ := existsUnique_pos_root_weighted_const_ode hp.le hq hγ_pos
  let Φ : Fin (l + 1) → (ℝ → ℝ) := fun i ↦
    if h0 : (i : ℕ) = 0 then (fun _ ↦ c₀)
    else φj (i + 1) (by omega) (by omega)
  have hΦ_sol : ∀ i, IsWeightedHoroMinkowskiSol p q γ (Φ i) := fun i ↦ by
    dsimp [Φ]; split_ifs with h0
    · exact (isWeightedHoroMinkowskiSol_const_iff hc₀_pos).mpr hc₀_eq
    · exact hsolj (i + 1) (by omega) (by omega)
  have hlt_ne : ∀ a b : Fin (l + 1), (a : ℕ) < (b : ℕ) → Φ a ≠ Φ b := fun a b hab hEq ↦ by
    by_cases h0₁ : (a : ℕ) = 0
    · have h0₂ : (b : ℕ) ≠ 0 := by omega
      have hnc := hncj (b + 1) (by omega) (by omega)
      dsimp [Φ] at hEq; simp only [h0₁, ↓reduceDIte, h0₂] at hEq
      exact hnc ⟨c₀, fun θ ↦ congrFun hEq.symm θ⟩
    · have h0₂ : (b : ℕ) ≠ 0 := by omega
      dsimp [Φ] at hEq; simp only [h0₁, ↓reduceDIte, h0₂] at hEq
      exact ne_of_minimalPeriod_of_lt (m₁ := (a : ℕ) + 1) (m₂ := (b : ℕ) + 1)
        (by omega) (by omega) (hminj (a + 1) (by omega) (by omega))
        (hperj (b + 1) (by omega) (by omega)) hEq
  have hΦ_inj : Function.Injective Φ := fun i₁ i₂ hEq ↦ by
    rcases lt_trichotomy (i₁ : ℕ) (i₂ : ℕ) with hlt | heq | hgt
    · exact False.elim (hlt_ne i₁ i₂ hlt hEq)
    · exact Fin.ext heq
    · exact False.elim (hlt_ne i₂ i₁ hgt hEq.symm)
  exact ⟨⟨Φ, hΦ_inj, hΦ_sol⟩, hbranch⟩

/-! ### Part 3: Uniqueness and Multiplicity Classifications -/

/-- For $p < -1$, $q \ge 1$, $q - p \le 8$, and $\gamma > 0$, every smooth $2\pi$-periodic positive
solution to `IsWeightedHoroMinkowskiSol p q γ` is a positive constant solving the algebraic
equation, and the solution is unique. -/
theorem theorem_1_3_ii {p q γ : ℝ} (hp : p < -1) (hq : 1 ≤ q) (hqp : q - p ≤ 8) (hγ : 0 < γ) :
    (∀ φ, IsWeightedHoroMinkowskiSol p q γ φ →
        ∃ c > 0, (∀ θ, φ θ = c) ∧
          c ^ (-p) * ((c + c⁻¹) / 2) ^ (q - 1) * ((c - c⁻¹) / 2) = γ) ∧
      ∃! φ, IsWeightedHoroMinkowskiSol p q γ φ := by
  have hΘ : ∀ E > minEnergyPQ p q γ,
      Real.pi / 4 < periodThetaPQ p q γ E ∧ periodThetaPQ p q γ E < Real.pi / 2 := fun E hE ↦ by
    obtain ⟨hlo, hhi⟩ := periodThetaPQ_mem_Ioo hp hq ⟨hγ, hE⟩
    have hsqrt : Real.sqrt (2 * q - 2 * p) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hq_lt : Real.pi / 4 ≤ Real.pi / Real.sqrt (2 * q - 2 * p) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr (by linarith)) hsqrt
    exact ⟨hq_lt.trans_lt hlo, hhi⟩
  obtain ⟨hconst, φ₀, hφ₀, huniq⟩ := lemma_6_2_i hp.le hq hγ hΘ
  refine ⟨fun φ hφ ↦ ?_, ⟨φ₀, hφ₀, huniq⟩⟩
  obtain ⟨c, hc_pos, hc_eq⟩ := hconst φ hφ
  have hfun : φ = fun _ ↦ c := funext hc_eq
  exact ⟨c, hc_pos, hc_eq, (isWeightedHoroMinkowskiSol_const_iff hc_pos).mp (hfun ▸ hφ)⟩

/-- Complete uniqueness classification for the $q$-weighted isotropic horospherical
$p$-Minkowski ODE when either $p \ge -1$, $q \le 1$ with at least one inequality strict, or
$p < -1$, $q \ge 1$, and $q - p \le 8$: every solution is a positive constant solving
$c^{-p} ((c + c^{-1})/2)^{q - 1} ((c - c^{-1})/2) = \gamma$ (with a unique solution in the second
regime). -/
theorem theorem_1_3 {p q γ : ℝ} (hγ : 0 < γ)
    (hpq : (-1 ≤ p ∧ q ≤ 1 ∧ (-1 < p ∨ q < 1)) ∨ (p < -1 ∧ 1 ≤ q ∧ q - p ≤ 8)) :
    (∀ φ, IsWeightedHoroMinkowskiSol p q γ φ →
        ∃ c > 0, (∀ θ, φ θ = c) ∧
          c ^ (-p) * ((c + c⁻¹) / 2) ^ (q - 1) * ((c - c⁻¹) / 2) = γ) ∧
      (p < -1 ∧ 1 ≤ q ∧ q - p ≤ 8 → ∃! φ, IsWeightedHoroMinkowskiSol p q γ φ) := by
  refine ⟨?_, fun ⟨hp, hq, hqp⟩ ↦ (theorem_1_3_ii hp hq hqp hγ).2⟩
  rcases hpq with ⟨hp, hq, hstrict⟩ | ⟨hp, hq, hqp⟩
  · exact fun φ hsol ↦ theorem_1_3_i hp hq hstrict hγ hsol
  · exact (theorem_1_3_ii hp hq hqp hγ).1

/-- For $-7 \le p < -1$ and $\gamma > 0$, the unique solution to `IsHoroMinkowskiSol p γ` is the
constant $\varphi \equiv c$ solving $c^{1 - p} - c^{-1 - p} = 2\gamma$. -/
theorem theorem_1_2_i {p γ : ℝ} (hp_lo : -7 ≤ p) (hp_hi : p < -1) (hγ : 0 < γ) :
    (∀ φ, IsHoroMinkowskiSol p γ φ →
        ∃ c > 0, (∀ θ, φ θ = c) ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ) ∧
      ∃! φ, IsHoroMinkowskiSol p γ φ := by
  obtain ⟨hconst, φ₀, hφ₀, huniq⟩ := theorem_1_3_ii hp_hi le_rfl (by linarith) hγ
  refine ⟨fun φ hφ ↦ ?_, φ₀, isWeightedHoroMinkowskiSol_one_iff.mp hφ₀, fun φ hφ ↦
    huniq φ (isWeightedHoroMinkowskiSol_one_iff.mpr hφ)⟩
  obtain ⟨c, hc_pos, hc_eq, _⟩ := hconst φ (isWeightedHoroMinkowskiSol_one_iff.mpr hφ)
  have hfun : φ = fun _ ↦ c := funext hc_eq
  exact ⟨c, hc_pos, hc_eq, (isHoroMinkowskiSol_const_iff hc_pos).mp (hfun ▸ hφ)⟩

/-- General multiplicity for the unweighted horospherical $p$-Minkowski ODE ($p < -1$,
$2(l + 1)^2 < 1 - p$, and $\gamma > \gamma_{p, l}$), yielding at least $l + 1$ solutions and
$j$-fold symmetric non-constant $h$-convex curves and bodies for $2 \le j \le l + 1$. -/
theorem multiplicity_of_lt_neg_seven {p γ : ℝ} {l : ℕ}
    (hl : 1 ≤ l) (hp : p < -1) (hqp : 2 * ((l : ℝ) + 1) ^ 2 < 1 - p)
    (hγ : gammaThresholdPL p l < γ) :
    (∃ Φ : Fin (l + 1) → (ℝ → ℝ), Function.Injective Φ ∧
        ∀ i, IsHoroMinkowskiSol p γ (Φ i)) ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ l + 1 →
        ∃ (φ : ℝ → ℝ) (hpos : ∀ θ, 0 < φ θ),
          IsHoroMinkowskiSol p γ φ ∧
          (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧
          Function.Periodic φ (2 * Real.pi / (j : ℝ)) ∧
          (∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)), ¬ Function.Periodic φ t) ∧
          TauCeti.Hyperboloid.IsHConvexBody (planarHoroBody φ) ∧
          (∀ θ, TauCeti.Hyperboloid.horoExpSupport (planarHoroBody φ) (planarUnitVec θ) = φ θ) ∧
          (planarHyperboloidRot (2 * Real.pi / (j : ℝ)) ''
              Set.range (planarHoroCurve φ hpos) =
            Set.range (planarHoroCurve φ hpos) ∧
            ∀ α ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)),
              planarHyperboloidRot α '' Set.range (planarHoroCurve φ hpos) ≠
                Set.range (planarHoroCurve φ hpos)) ∧
          (planarHyperboloidRot (2 * Real.pi / (j : ℝ)) '' planarHoroBody φ = planarHoroBody φ ∧
            ∀ α ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)),
              planarHyperboloidRot α '' planarHoroBody φ ≠ planarHoroBody φ) := by
  have hγ' : gammaThresholdPQL p 1 l < γ := by
    rwa [gammaThresholdPQL_one_eq_gammaThresholdPL hp hl hqp]
  obtain ⟨⟨Φ, hΦ_inj, hΦ_sol⟩, hbranch⟩ := theorem_1_4 hl hp le_rfl hqp hγ'
  refine ⟨⟨Φ, hΦ_inj, fun i ↦ isWeightedHoroMinkowskiSol_one_iff.mp (hΦ_sol i)⟩,
    fun j hj_lo hj_hi ↦ ?_⟩
  obtain ⟨φ, hpos, hsol, hnc, hper, hmin, hbody, hsup, hcurv, hrotb⟩ := hbranch j hj_lo hj_hi
  exact ⟨φ, hpos, isWeightedHoroMinkowskiSol_one_iff.mp hsol, hnc, hper, hmin, hbody, hsup,
    hcurv, hrotb⟩

/-- Multiplicity and $j$-fold rotational symmetry for integers $1 \le l < k$,
$1 - 2(k + 1)^2 \le p < 1 - 2k^2$, and $\gamma > \gamma_{p, l}$: there exist at least $l + 1$
solutions to `IsHoroMinkowskiSol p γ`, and for every integer $2 \le j \le l + 1$ there exists a
non-constant solution corresponding to an $h$-convex curve with $j$-fold symmetry in
$\mathbb{H}^2$. -/
theorem theorem_1_2_iii {p γ : ℝ} {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l < k) (_hp_lo : 1 - 2 * ((k : ℝ) + 1) ^ 2 ≤ p)
    (hp_hi : p < 1 - 2 * (k : ℝ) ^ 2) (hγ : gammaThresholdPL p l < γ) :
    (∃ Φ : Fin (l + 1) → (ℝ → ℝ), Function.Injective Φ ∧
        ∀ i, IsHoroMinkowskiSol p γ (Φ i)) ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ l + 1 →
        ∃ (φ : ℝ → ℝ) (hpos : ∀ θ, 0 < φ θ),
          IsHoroMinkowskiSol p γ φ ∧
          (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧
          Function.Periodic φ (2 * Real.pi / (j : ℝ)) ∧
          (∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)), ¬ Function.Periodic φ t) ∧
          TauCeti.Hyperboloid.IsHConvexBody (planarHoroBody φ) ∧
          (∀ θ, TauCeti.Hyperboloid.horoExpSupport (planarHoroBody φ) (planarUnitVec θ) = φ θ) ∧
          (planarHyperboloidRot (2 * Real.pi / (j : ℝ)) ''
              Set.range (planarHoroCurve φ hpos) =
            Set.range (planarHoroCurve φ hpos) ∧
            ∀ α ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)),
              planarHyperboloidRot α '' Set.range (planarHoroCurve φ hpos) ≠
                Set.range (planarHoroCurve φ hpos)) ∧
          (planarHyperboloidRot (2 * Real.pi / (j : ℝ)) '' planarHoroBody φ = planarHoroBody φ ∧
            ∀ α ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)),
              planarHyperboloidRot α '' planarHoroBody φ ≠ planarHoroBody φ) := by
  have hlk_le : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlk
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
  have hqp : 2 * ((l : ℝ) + 1) ^ 2 < 1 - p := by
    have hsq : ((l : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hlk_le 2
    linarith
  have hp_lt : p < -1 := by nlinarith
  exact multiplicity_of_lt_neg_seven hl hp_lt hqp hγ

/-- For $-17 \le p < -7$ and $\gamma > \gamma_p$, there exist at least two distinct solutions to
`IsHoroMinkowskiSol p γ`. -/
theorem theorem_1_2_ii {p γ : ℝ} (hp_lo : -17 ≤ p) (hp_hi : p < -7)
    (hγ : gammaThresholdP p < γ) :
    ∃ φ₁ φ₂ : ℝ → ℝ, φ₁ ≠ φ₂ ∧ IsHoroMinkowskiSol p γ φ₁ ∧ IsHoroMinkowskiSol p γ φ₂ := by
  have hγ' : gammaThresholdPL p 1 < γ := by rwa [gammaThresholdPL_one]
  obtain ⟨⟨Φ, hΦ_inj, hΦ_sol⟩, _⟩ :=
    theorem_1_2_iii (k := 2) (l := 1) le_rfl (by omega) (by norm_num; linarith)
      (by norm_num; linarith) hγ'
  exact ⟨Φ 0, Φ 1, hΦ_inj.ne (by decide), hΦ_sol 0, hΦ_sol 1⟩

/-- Complete uniqueness and non-uniqueness classification for `IsHoroMinkowskiSol p γ` when
$p < -1$ and $\gamma > 0$. -/
theorem theorem_1_2 :
    (∀ {p γ : ℝ}, -7 ≤ p → p < -1 → 0 < γ →
        (∀ φ, IsHoroMinkowskiSol p γ φ →
            ∃ c > 0, (∀ θ, φ θ = c) ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ) ∧
          ∃! φ, IsHoroMinkowskiSol p γ φ) ∧
      (∀ {p γ : ℝ}, -17 ≤ p → p < -7 → gammaThresholdP p < γ →
        ∃ φ₁ φ₂ : ℝ → ℝ, φ₁ ≠ φ₂ ∧ IsHoroMinkowskiSol p γ φ₁ ∧ IsHoroMinkowskiSol p γ φ₂) ∧
      (∀ {p γ : ℝ} {k l : ℕ}, 1 ≤ l → l < k →
        1 - 2 * ((k : ℝ) + 1) ^ 2 ≤ p → p < 1 - 2 * (k : ℝ) ^ 2 → gammaThresholdPL p l < γ →
        (∃ Φ : Fin (l + 1) → (ℝ → ℝ), Function.Injective Φ ∧
            ∀ i, IsHoroMinkowskiSol p γ (Φ i)) ∧
          ∀ j : ℕ, 2 ≤ j → j ≤ l + 1 →
            ∃ φ : ℝ → ℝ, IsHoroMinkowskiSol p γ φ ∧
              (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧ Function.Periodic φ (2 * Real.pi / (j : ℝ)) ∧
              (∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (j : ℝ)), ¬ Function.Periodic φ t)) := by
  refine ⟨fun hp_lo hp_hi hγ ↦ theorem_1_2_i hp_lo hp_hi hγ,
    fun hp_lo hp_hi hγ ↦ theorem_1_2_ii hp_lo hp_hi hγ,
    fun hl hlk hp_lo hp_hi hγ ↦ ?_⟩
  obtain ⟨hmult, hbranch⟩ := theorem_1_2_iii hl hlk hp_lo hp_hi hγ
  refine ⟨hmult, fun j hj_lo hj_hi ↦ ?_⟩
  obtain ⟨φ, _, hsol, hnc, hper, hmin, _⟩ := hbranch j hj_lo hj_hi
  exact ⟨φ, hsol, hnc, hper, hmin⟩

/-! ### Part 4: Parameter-Plane Classifications and Joint Non-Vacuity Witnesses -/

/-- Full solution-count partition of the upper half-plane $\{(p, \gamma) \mid \gamma > 0\}$ for
`IsHoroMinkowskiSol p γ`, including the repaired geodesic-ball parameterization at $p = -1$. -/
theorem fig_1_classification {p γ : ℝ} (hγ : 0 < γ) :
    (1 < p → (γ < gammaZero p → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
        ∀ φ, IsHoroMinkowskiSol p γ φ ↔ φ = (fun _ ↦ c₁) ∨ φ = (fun _ ↦ c₂)) ∧
      (γ = gammaZero p → ∃! φ, IsHoroMinkowskiSol p γ φ) ∧
      (gammaZero p < γ → ¬ ∃ φ, IsHoroMinkowskiSol p γ φ)) ∧
    (p = 1 → (γ < 1 / 2 → ∃! φ, IsHoroMinkowskiSol 1 γ φ) ∧
      (1 / 2 ≤ γ → ¬ ∃ φ, IsHoroMinkowskiSol 1 γ φ)) ∧
    (-1 < p → p < 1 → ∃! φ, IsHoroMinkowskiSol p γ φ) ∧
    (p = -1 → Set.Infinite {φ | IsHoroMinkowskiSol (-1) γ φ} ∧
      ∀ φ, IsHoroMinkowskiSol (-1) γ φ ↔
        ∃ α θ₀ : ℝ, φ = planarGeodesicBallSupport α θ₀ (Real.sqrt (1 + 2 * γ + α ^ 2))) ∧
    (-7 ≤ p → p < -1 → ∃! φ, IsHoroMinkowskiSol p γ φ) ∧
    (p < -7 → (∃ c > 0, IsHoroMinkowskiSol p γ (fun _ ↦ c)) ∧
      (gammaThresholdP p < γ →
        ∃ φ₁ φ₂ : ℝ → ℝ, φ₁ ≠ φ₂ ∧ IsHoroMinkowskiSol p γ φ₁ ∧ IsHoroMinkowskiSol p γ φ₂) ∧
      ∀ l : ℕ, 1 ≤ l → 2 * ((l : ℝ) + 1) ^ 2 < 1 - p → gammaThresholdPL p l < γ →
        ∃ Φ : Fin (l + 1) → (ℝ → ℝ), Function.Injective Φ ∧
          ∀ i, IsHoroMinkowskiSol p γ (Φ i)) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_, fun hp_lo hp_hi ↦ ?_, fun hp ↦ ?_, fun hp_lo hp_hi ↦ ?_,
    fun hp ↦ ?_⟩
  · obtain ⟨_, h2, h1, h0⟩ := theorem_1_1_one hp hγ
    refine ⟨fun hlt ↦ ?_, fun heq ↦ (h1 heq).2, fun hgt ↦ (h0 hgt).2⟩
    obtain ⟨c₁, c₂, hc₁, hc₁₂, _, _, _, hiff⟩ := h2 hlt
    exact ⟨c₁, c₂, hc₁, hc₁₂, hiff⟩
  · subst hp
    obtain ⟨_, h1, h0⟩ := theorem_1_1_two hγ
    exact ⟨fun hlt ↦ (h1 hlt).2, fun hge ↦ (h0 hge).2⟩
  · exact (theorem_1_1_three hp_lo hp_hi hγ).2.2
  · subst hp
    exact ⟨infinite_isHoroMinkowskiSol_neg_one hγ, (theorem_1_1_four_repaired hγ).1⟩
  · exact (theorem_1_2_i hp_lo hp_hi hγ).2
  · obtain ⟨c, ⟨hc_pos, hc_eq⟩, _⟩ :=
      existsUnique_pos_root_const_ode_of_lt_one (by linarith : p < 1) hγ
    refine ⟨⟨c, hc_pos, (isHoroMinkowskiSol_const_iff hc_pos).mpr hc_eq⟩, fun hγp ↦ ?_,
      fun l hl hqp hγpl ↦ (multiplicity_of_lt_neg_seven hl (by linarith) hqp hγpl).1⟩
    have hγ1 : gammaThresholdPL p 1 < γ := by rwa [gammaThresholdPL_one]
    obtain ⟨⟨Φ, hΦ_inj, hΦ_sol⟩, _⟩ :=
      multiplicity_of_lt_neg_seven le_rfl (by linarith) (by norm_num; linarith) hγ1
    exact ⟨Φ 0, Φ 1, hΦ_inj.ne (by decide), hΦ_sol 0, hΦ_sol 1⟩

/-- Uniqueness-versus-nonuniqueness dichotomy across the $(p, q)$ plane for
`IsWeightedHoroMinkowskiSol p q γ` when $\gamma > 0$. -/
theorem fig_2_weighted_dichotomy {p q γ : ℝ} (hγ : 0 < γ) :
    (((-1 ≤ p ∧ q ≤ 1 ∧ (-1 < p ∨ q < 1)) ∨ (p < -1 ∧ 1 ≤ q ∧ q - p ≤ 8)) →
        ∀ φ, IsWeightedHoroMinkowskiSol p q γ φ → ∃ c > 0, ∀ θ, φ θ = c) ∧
      ((p < -1 ∧ 1 ≤ q ∧ 8 < q - p) →
        (gammaThresholdPQL p q 1 < γ →
          ∃ φ₁ φ₂ : ℝ → ℝ, φ₁ ≠ φ₂ ∧ IsWeightedHoroMinkowskiSol p q γ φ₁ ∧
            IsWeightedHoroMinkowskiSol p q γ φ₂) ∧
        ∀ l : ℕ, 1 ≤ l → 2 * ((l : ℝ) + 1) ^ 2 < q - p → gammaThresholdPQL p q l < γ →
          ∃ Φ : Fin (l + 1) → (ℝ → ℝ), Function.Injective Φ ∧
            ∀ i, IsWeightedHoroMinkowskiSol p q γ (Φ i)) := by
  refine ⟨fun hpq φ hsol ↦ ?_, fun ⟨hp, hq, hqp8⟩ ↦ ⟨fun hγ1 ↦ ?_, fun l hl hqp hγl ↦ ?_⟩⟩
  · obtain ⟨c, hc_pos, hc_eq, _⟩ := (theorem_1_3 hγ hpq).1 φ hsol
    exact ⟨c, hc_pos, hc_eq⟩
  · obtain ⟨⟨Φ, hΦ_inj, hΦ_sol⟩, _⟩ :=
      theorem_1_4 le_rfl hp hq (by norm_num; linarith) hγ1
    exact ⟨Φ 0, Φ 1, hΦ_inj.ne (by decide), hΦ_sol 0, hΦ_sol 1⟩
  · exact (theorem_1_4 hl hp hq hqp hγl).1

/-- Joint non-vacuity witness for uniqueness at $(p, \gamma) = (-4, 1)$. -/
theorem nonvacuity_theorem_1_2_i :
    (-7 : ℝ) ≤ -4 ∧ (-4 : ℝ) < -1 ∧ (0 : ℝ) < 1 ∧
      ∃! φ : ℝ → ℝ, IsHoroMinkowskiSol (-4) 1 φ :=
  ⟨by norm_num, by norm_num, by norm_num, (theorem_1_2_i (by norm_num) (by norm_num) one_pos).2⟩

/-- Joint non-vacuity witness for unweighted multiplicity at $k = 2$, $l = 1$, $p = -9$, and
$\gamma = \gamma_{-9} + 1$. -/
theorem nonvacuity_theorem_1_2_iii :
    let γ : ℝ := gammaThresholdP (-9) + 1
    (1 : ℕ) ≤ 1 ∧ (1 : ℕ) < 2 ∧
      1 - 2 * ((2 : ℝ) + 1) ^ 2 ≤ -9 ∧ (-9 : ℝ) < 1 - 2 * (2 : ℝ) ^ 2 ∧
      gammaThresholdPL (-9) 1 < γ ∧
      ∃ φ₁ φ₂ : ℝ → ℝ, φ₁ ≠ φ₂ ∧ IsHoroMinkowskiSol (-9) γ φ₁ ∧ IsHoroMinkowskiSol (-9) γ φ₂ := by
  intro γ
  have hγ_pl : gammaThresholdPL (-9) 1 < γ := by rw [gammaThresholdPL_one]; dsimp [γ]; linarith
  refine ⟨le_rfl, by omega, by norm_num, by norm_num, hγ_pl,
    theorem_1_2_ii (by norm_num) (by norm_num) (by dsimp [γ]; linarith)⟩

/-- Joint non-vacuity witness for weighted uniqueness at $(p, q, \gamma) = (0, 0, 1)$ and
$(-3, 2, 1)$. -/
theorem nonvacuity_theorem_1_3 :
    ((-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (-1 < (0 : ℝ) ∨ (0 : ℝ) < 1)) ∧
      ((-3 : ℝ) < -1 ∧ (1 : ℝ) ≤ 2 ∧ (2 : ℝ) - (-3) ≤ 8 ∧ (0 : ℝ) < 1 ∧
        ∃! φ : ℝ → ℝ, IsWeightedHoroMinkowskiSol (-3) 2 1 φ) :=
  ⟨⟨by norm_num, by norm_num, Or.inl (by norm_num)⟩,
    by norm_num, by norm_num, by norm_num, one_pos,
    (theorem_1_3_ii (by norm_num) (by norm_num) (by norm_num) one_pos).2⟩

/-- Joint non-vacuity witness for weighted multiplicity at $l = 1$, $p = -6$, $q = 3$, and
$\gamma = \gamma_{-6, 3, 1} + 1$. -/
theorem nonvacuity_theorem_1_4 :
    let γ : ℝ := gammaThresholdPQL (-6) 3 1 + 1
    (1 : ℕ) ≤ 1 ∧ (-6 : ℝ) < -1 ∧ (1 : ℝ) ≤ 3 ∧
      2 * ((1 : ℝ) + 1) ^ 2 < 3 - (-6) ∧ gammaThresholdPQL (-6) 3 1 < γ ∧
      ∃ Φ : Fin 2 → (ℝ → ℝ), Function.Injective Φ ∧
        ∀ i, IsWeightedHoroMinkowskiSol (-6) 3 γ (Φ i) := by
  intro γ
  exact ⟨le_rfl, by norm_num, by norm_num, by norm_num, by dsimp [γ]; linarith,
    (theorem_1_4 le_rfl (by norm_num) (by norm_num) (by norm_num) (by dsimp [γ]; linarith)).1⟩

end Papers.arxiv_2405_04301
