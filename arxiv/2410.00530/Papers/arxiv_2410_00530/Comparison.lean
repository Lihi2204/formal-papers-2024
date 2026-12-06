module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2410_00530.SeriesSolution

import Mathlib.SetTheory.Cardinal.Aleph
import Papers.arxiv_2410_00530.Variational

/-!
# Metric Completeness Characterization, Comparison Principles, and Uniqueness

This module formalizes Section 3.3 of Lê and Tapia-García (`arXiv:2410.00530v1`) under standard
Lean axioms: the global-Eikonal characterization of metric completeness via point-indicator data,
pointwise boundedness and Lipschitz regularity of discounted subsolutions under bounded data, the
compact-space comparison principle via rescaled supersolutions `v̄ = (1 + ε) v`, and the general
complete-space comparison principle via universe-polymorphic transfinite recursion on `Ordinal.{0}`.

## Main declarations

- `Papers.«arxiv-2410.00530».pointIndicatorData`,
  `Papers.«arxiv-2410.00530».isRealSolution_zero_dist_pointIndicatorData`,
  `Papers.«arxiv-2410.00530».completeSpace_iff_unique_isRealSolution_pointIndicatorData`,
  `Papers.«arxiv-2410.00530».completeSpace_iff_existsUnique_isRealSolution_pointIndicatorData`:
  characterization of metric completeness via uniqueness for point-indicator Eikonal data.
- `Papers.«arxiv-2410.00530».le_div_of_isRealSubsolution`,
  `Papers.«arxiv-2410.00530».bddAbove_of_isRealSubsolution`,
  `Papers.«arxiv-2410.00530».lipschitzWith_of_isRealSubsolution`: boundedness and Lipschitz
  regularity of discounted subsolutions under bounded data.
- `Papers.«arxiv-2410.00530».comparison_compact`,
  `Papers.«arxiv-2410.00530».isRealSolution_eq_of_isRealSolution_compact`: comparison principle and
  uniqueness on compact metric spaces.
- `Papers.«arxiv-2410.00530».comparison_complete`,
  `Papers.«arxiv-2410.00530».le_of_isSubsolution_of_isSupersolution`,
  `Papers.«arxiv-2410.00530».isRealSolution_eq_of_isRealSolution_complete`: transfinite comparison
  principle and uniqueness on complete metric spaces.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`):
- Section 3.3 (`\label{sec: uni}`): Corollary `\label{cor: characterization}`, Proposition
  `\label{prop.CP.compact}`, Theorem `\label{thm.CP}`, and the uniqueness and regularity clauses of
  Corollary `\label{cor: uniqueness lambda}`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section PrivateHelpers

variable {X : Type*} [MetricSpace X]

private lemma lowerSemicontinuous_coe_real {u : X → ℝ} (hu : LowerSemicontinuous u) :
    LowerSemicontinuous (fun y ↦ (u y : EReal)) := by
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  induction a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x)) r
      (EReal.coe_lt_coe_iff.1 ha)] with y hy
    exact EReal.coe_lt_coe_iff.2 hy

private lemma dist_le_sum_range (z : ℕ → X) (m : ℕ) :
    dist (z 0) (z m) ≤ ∑ k ∈ Finset.range m, dist (z k) (z (k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; linarith [ih, dist_triangle (z 0) (z m) (z (m + 1))]

private lemma sum_range_sub (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f k - f (k + 1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma one_le_globalSlope_of_eq_dist {w : X → ℝ} {x x₀ : X} (hx : x ≠ x₀)
    (hwx : w x = dist x x₀) (hwx₀ : w x₀ = 0) :
    1 ≤ globalSlope (fun z ↦ (w z : EReal)) x := by
  have hquot := div_edist_le_globalSlope (fun z ↦ (w z : EReal)) (Ne.symm hx)
  have heq : ((w x : EReal) - (w x₀ : EReal)).toENNReal / edist x x₀ = 1 := by
    rw [hwx, hwx₀, ← EReal.coe_sub, sub_zero, EReal.real_coe_toENNReal, ← edist_dist]
    exact ENNReal.div_self (edist_pos.2 hx).ne' (edist_ne_top x x₀)
  exact heq ▸ hquot

private lemma subsolution_pointwise_step {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hu : IsRealSubsolution lam ℓ u) {x y : X} (hyx : y ≠ x) (hℓx : 0 ≤ ℓ x) :
    lam * u x + max (u x - u y) 0 / dist x y ≤ ℓ x := by
  have hux : 0 ≤ lam * u x := mul_nonneg hlam (hu.nonneg x)
  have hdist : 0 < dist x y := dist_pos.2 hyx.symm
  have hdiv_nonneg : 0 ≤ max (u x - u y) 0 / dist x y := div_nonneg (le_max_right _ _) hdist.le
  have hquot : ENNReal.ofReal (max (u x - u y) 0 / dist x y) ≤
      globalSlope (fun z ↦ (u z : EReal)) x := by
    have heq : ENNReal.ofReal (max (u x - u y) 0 / dist x y) =
        ((u x : EReal) - (u y : EReal)).toENNReal / edist x y := by
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, ENNReal.ofReal_div_of_pos hdist,
        ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    exact heq ▸ div_edist_le_globalSlope (fun z ↦ (u z : EReal)) hyx
  have hsum : ENNReal.ofReal (lam * u x + max (u x - u y) 0 / dist x y) ≤
      ENNReal.ofReal (ℓ x) := by
    rw [ENNReal.ofReal_add hux hdiv_nonneg]
    exact (add_le_add le_rfl hquot).trans ((isRealSubsolution_iff.1 hu).2 x)
  exact (ENNReal.ofReal_le_ofReal_iff hℓx).1 hsum

private lemma exists_strict_slope_witness {f : X → ℝ} {x : X} {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hab : a + c < b)
    (hle : ENNReal.ofReal b ≤ ENNReal.ofReal a + globalSlope (fun z ↦ (f z : EReal)) x) :
    ∃ y : X, y ≠ x ∧ f y < f x ∧ c < (f x - f y) / dist x y := by
  have hb_pos : 0 < b := (add_pos_of_nonneg_of_pos ha hc).trans hab
  have hlt_add : ENNReal.ofReal a + ENNReal.ofReal c <
      ENNReal.ofReal a + globalSlope (fun z ↦ (f z : EReal)) x := by
    rw [← ENNReal.ofReal_add ha hc.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff hb_pos).2 hab).trans_le hle
  have hsl_gt : ENNReal.ofReal c < globalSlope (fun z ↦ (f z : EReal)) x := by
    by_contra! hge; exact (not_lt_of_ge (add_le_add le_rfl hge)) hlt_add
  rw [globalSlope_coe, lt_iSup_iff] at hsl_gt; obtain ⟨y, hsl_gt'⟩ := hsl_gt
  rw [lt_iSup_iff] at hsl_gt'; obtain ⟨hyx, hquot_gt⟩ := hsl_gt'
  have hd_pos : 0 < dist x y := dist_pos.2 hyx.symm
  have hfy_lt : f y < f x := by
    by_contra! hge
    rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 hge), ENNReal.zero_div] at hquot_gt
    exact not_lt_bot hquot_gt
  rw [edist_dist, ← ENNReal.ofReal_div_of_pos hd_pos,
    ENNReal.ofReal_lt_ofReal_iff (div_pos (sub_pos.2 hfy_lt) hd_pos)] at hquot_gt
  exact ⟨y, hyx, hfy_lt, hquot_gt⟩

private lemma not_strictMono_ordinal_real (f : Ordinal.{0} → ℝ) : ¬ StrictMono f := by
  intro hf
  let T := Iio (Ordinal.omega 1 : Ordinal.{0})
  have hrat (s : T) : ∃ q : ℚ, f s.1 < q ∧ (q : ℝ) < f (Order.succ s.1) :=
    exists_rat_btwn (hf (Order.lt_succ s.1))
  choose q hq₁ hq₂ using hrat
  have hq_inj : Function.Injective q := fun s t hst ↦ by
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · linarith [hf.monotone (Order.succ_le_of_lt hlt), hq₂ s, hq₁ t,
        show (q s : ℝ) = q t by rw [hst]]
    · rfl
    · linarith [hf.monotone (Order.succ_le_of_lt hgt), hq₂ t, hq₁ s,
        show (q s : ℝ) = q t by rw [hst]]
  have hcnt : Countable (Ordinal.omega 1 : Ordinal.{0}).ToType :=
    Ordinal.ToType.mk.toEquiv.countable_iff.1 hq_inj.countable
  have hle : Cardinal.aleph.{0} 1 ≤ Cardinal.aleph0.{0} := by
    simpa using Cardinal.mk_le_aleph0_iff.2 hcnt
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hle

end PrivateHelpers

section CompletenessCharacterization

/-! ### Characterization of metric completeness -/

section PointIndicatorDefs

variable {X : Type*}

/-- Point-indicator data `ℓ(x₀) = 0` and `ℓ(x) = 1` for `x ≠ x₀`, used to characterize metric
completeness via uniqueness for the undiscounted global Eikonal equation. -/
noncomputable def pointIndicatorData (x₀ x : X) : ℝ :=
  ({x₀}ᶜ : Set X).indicator (fun _ ↦ 1) x

theorem pointIndicatorData_def (x₀ x : X) :
    pointIndicatorData x₀ x = ({x₀}ᶜ : Set X).indicator (fun _ ↦ 1) x := by rfl

@[simp]
theorem pointIndicatorData_self (x₀ : X) : pointIndicatorData x₀ x₀ = 0 := by
  simp [pointIndicatorData_def]

theorem pointIndicatorData_of_ne {x₀ x : X} (hx : x ≠ x₀) : pointIndicatorData x₀ x = 1 :=
  indicator_of_mem (mem_compl_singleton_iff.2 hx) _

theorem pointIndicatorData_nonneg (x₀ x : X) : 0 ≤ pointIndicatorData x₀ x := by
  by_cases hx : x = x₀; exacts [hx ▸ (pointIndicatorData_self x₀).ge,
    (pointIndicatorData_of_ne hx).symm ▸ zero_le_one]

theorem pointIndicatorData_le_one (x₀ x : X) : pointIndicatorData x₀ x ≤ 1 := by
  by_cases hx : x = x₀; exacts [hx ▸ (pointIndicatorData_self x₀).le.trans zero_le_one,
    (pointIndicatorData_of_ne hx).le]

/-- `pointIndicatorData x₀` has greatest lower bound `0` on every type. -/
theorem isGLB_pointIndicatorData (x₀ : X) : IsGLB (range (pointIndicatorData x₀)) 0 :=
  ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ pointIndicatorData_nonneg x₀ x,
    fun _ hb ↦ by simpa using hb (mem_range_self x₀)⟩

end PointIndicatorDefs

variable {X : Type*} [MetricSpace X]

/-- `pointIndicatorData x₀` is lower semicontinuous on every metric space. -/
theorem lowerSemicontinuous_pointIndicatorData (x₀ : X) :
    LowerSemicontinuous (pointIndicatorData x₀) :=
  isOpen_compl_singleton.lowerSemicontinuous_indicator zero_le_one

/-- `pointIndicatorData x₀` satisfies `HasCriticalDecaySeq` via the constant sequence at `x₀`. -/
theorem hasCriticalDecaySeq_pointIndicatorData (x₀ : X) :
    HasCriticalDecaySeq (pointIndicatorData x₀) :=
  HasCriticalDecaySeq.of_exists_eq_zero ⟨x₀, pointIndicatorData_self x₀⟩

/-- On any metric space `X`, `x ↦ dist x x₀` is a finite real-valued solution of the undiscounted
global Eikonal equation with data `pointIndicatorData x₀`. -/
theorem isRealSolution_zero_dist_pointIndicatorData (x₀ : X) :
    IsRealSolution 0 (pointIndicatorData x₀) (fun x ↦ dist x x₀) := by
  rw [isRealSolution_iff_eq]
  refine ⟨(continuous_id.dist continuous_const).lowerSemicontinuous,
    ⟨by rintro _ ⟨y, rfl⟩; exact dist_nonneg,
      fun _ hb ↦ by simpa using hb (mem_range_self x₀)⟩, fun x ↦ ?_⟩
  simp only [zero_mul, ENNReal.ofReal_zero, zero_add]
  by_cases hx : x = x₀
  · subst hx; rw [pointIndicatorData_self, ENNReal.ofReal_zero, globalSlope_coe_eq_zero_iff]
    intro y; simp
  · rw [pointIndicatorData_of_ne hx, ENNReal.ofReal_one]
    refine le_antisymm ?_ (one_le_globalSlope_of_eq_dist hx rfl (dist_self x₀))
    rw [← ENNReal.ofReal_one, globalSlope_coe_le_iff zero_le_one]
    intro y; linarith [dist_triangle x y x₀]

/-- On any metric space `X`, the explicit path-series value function `seriesSolution` for
`pointIndicatorData x₀` equals `x ↦ dist x x₀`. -/
theorem seriesSolution_pointIndicatorData (x₀ x : X) :
    seriesSolution (pointIndicatorData x₀) x = dist x x₀ := by
  have h0 := pointIndicatorData_nonneg x₀
  have hH := hasCriticalDecaySeq_pointIndicatorData x₀
  refine le_antisymm ?_ (le_seriesSolution_of_isRealSubsolution h0 hH
    (isRealSolution_iff.1 (isRealSolution_zero_dist_pointIndicatorData x₀)).1 x)
  rw [seriesSolution_bellman h0 hH x]
  refine (ciInf_le ⟨0, fun _ ⟨y, hy⟩ ↦ hy ▸ add_nonneg (seriesSolution_nonneg _ y)
    (mul_nonneg (h0 x) dist_nonneg)⟩ x₀).trans ?_
  rw [seriesSolution_eq_zero_of_eq_zero (pointIndicatorData_self x₀), zero_add]
  simpa using mul_le_mul_of_nonneg_right (pointIndicatorData_le_one x₀ x) dist_nonneg

/-- On a complete metric space, `x ↦ dist x x₀` is the unique real-valued solution of the
undiscounted global Eikonal equation with data `pointIndicatorData x₀`. -/
theorem eq_dist_of_isRealSolution_pointIndicatorData [CompleteSpace X] {x₀ : X} {u : X → ℝ}
    (hu : IsRealSolution 0 (pointIndicatorData x₀) u) : u = fun x ↦ dist x x₀ := by
  classical
  obtain ⟨hu_sub, _⟩ := isRealSolution_iff.1 hu
  obtain ⟨hu_lsc, _, hu_eq⟩ := isRealSolution_iff_eq.1 hu
  have hux₀ : u x₀ = 0 := hu_sub.eq_zero_of_eq_zero (pointIndicatorData_self x₀)
  have hslope (y : X) :
      globalSlope (fun z ↦ (u z : EReal)) y = ENNReal.ofReal (pointIndicatorData x₀ y) := by
    simpa using hu_eq y
  funext x; refine le_antisymm ?_ ?_
  · have hle1 : globalSlope (fun z ↦ (u z : EReal)) x ≤ ENNReal.ofReal 1 :=
      (hslope x).le.trans (ENNReal.ofReal_le_ofReal (pointIndicatorData_le_one x₀ x))
    linarith [(globalSlope_coe_le_iff zero_le_one).1 hle1 x₀]
  · by_cases hx : x = x₀
    · subst hx; simp [hux₀]
    · by_contra! hlt
      have hd_pos : 0 < dist x x₀ := dist_pos.2 hx
      let σ : ℝ := (dist x x₀ - u x) / (2 * dist x x₀)
      have hσ0 : 0 < σ := div_pos (sub_pos.2 hlt) (by positivity)
      have hσ1 : σ < 1 := (div_lt_one (by positivity)).2 (by linarith [hu_sub.nonneg x])
      obtain ⟨z, hz0, _, _, hz_lim, _, _, hz_dissip⟩ :=
        exists_ekeland_descent_seq (lowerSemicontinuous_coe_real hu_lsc)
          ⟨0, fun y ↦ EReal.coe_nonneg.2 (hu_sub.nonneg y)⟩ hσ0 hσ1
          (hslope x ▸ ENNReal.ofReal_ne_top)
      have hex : ∃ n, z n = x₀ := by
        obtain ⟨n, hn⟩ := (hz_lim.eventually (gt_mem_nhds zero_lt_one)).exists
        refine ⟨n, by_contra fun hzn ↦ lt_irrefl (1 : ℝ≥0∞) ?_⟩
        rwa [hslope (z n), pointIndicatorData_of_ne hzn, ENNReal.ofReal_one] at hn
      let M := Nat.find hex; have hzM : z M = x₀ := Nat.find_spec hex
      have hk_step (k : ℕ) (hk : k < M) :
          (1 - σ) * dist (z k) (z (k + 1)) ≤ u (z k) - u (z (k + 1)) := by
        have hslk : (globalSlope (fun y ↦ (u y : EReal)) (z k)).toReal = 1 := by
          rw [hslope (z k), pointIndicatorData_of_ne (Nat.find_min hex hk),
            ENNReal.ofReal_one, ENNReal.toReal_one]
        simpa [hslk] using hz_dissip k
      have htele : (1 - σ) * dist x x₀ ≤ u x :=
        calc (1 - σ) * dist x x₀ = (1 - σ) * dist (z 0) (z M) := by rw [hz0, hzM]
          _ ≤ ∑ k ∈ Finset.range M, (1 - σ) * dist (z k) (z (k + 1)) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (dist_le_sum_range z M) (by linarith)
          _ ≤ ∑ k ∈ Finset.range M, (u (z k) - u (z (k + 1))) :=
              Finset.sum_le_sum fun k hk ↦ hk_step k (Finset.mem_range.1 hk)
          _ = u x := by rw [sum_range_sub, hz0, hzM, hux₀, sub_zero]
      have hcalc : (1 - σ) * dist x x₀ = (dist x x₀ + u x) / 2 := by
        change (1 - (dist x x₀ - u x) / (2 * dist x x₀)) * dist x x₀ = _
        field_simp [hd_pos.ne']; ring
      linarith

/-- A metric space `X` with basepoint `x₀` is complete if and only if every real-valued solution
`u` of the undiscounted global Eikonal equation with data `pointIndicatorData x₀` equals
`x ↦ dist x x₀`. -/
theorem completeSpace_iff_unique_isRealSolution_pointIndicatorData (x₀ : X) :
    CompleteSpace X ↔
      ∀ u : X → ℝ, IsRealSolution 0 (pointIndicatorData x₀) u → u = fun x ↦ dist x x₀ := by
  refine ⟨fun _ u hu ↦ eq_dist_of_isRealSolution_pointIndicatorData hu, fun huniq ↦ ?_⟩
  refine Metric.complete_of_cauchySeq_tendsto fun y hy ↦ ?_
  by_contra hno
  have hc_ex (x : X) : ∃ l : ℝ, Tendsto (fun n ↦ dist x (y n)) atTop (𝓝 l) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq, dist_comm x (y m), dist_comm x (y n)]
    exact (abs_dist_sub_le (y m) (y n) x).trans_lt (hN m hm n hn)
  choose c hc_lim using hc_ex
  have hc_nonneg (x : X) : 0 ≤ c x := ge_of_tendsto' (hc_lim x) fun _ ↦ dist_nonneg
  have hc_pos (x : X) : 0 < c x := by
    refine lt_of_le_of_ne (hc_nonneg x) fun h0 ↦ hno ⟨x, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    simpa only [dist_comm, ← h0] using hc_lim x
  have hc_lip (x z : X) : c x - c z ≤ dist x z :=
    le_of_tendsto' ((hc_lim x).sub (hc_lim z)) fun n ↦ by linarith [dist_triangle x z (y n)]
  have hc_cont : Continuous c :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x z ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
      exact ⟨by linarith [hc_lip z x, dist_comm x z], hc_lip x z⟩).continuous
  have hc_tendsto_zero : Tendsto (c ∘ y) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hle := le_of_tendsto (hc_lim (y m))
      (eventually_atTop.2 ⟨N, fun n hn ↦ (hN m hm n hn).le⟩)
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hc_nonneg (y m))]; linarith
  let v : X → ℝ := fun x ↦ min (dist x x₀) (c x)
  have hv_cont : Continuous v := (continuous_id.dist continuous_const).min hc_cont
  have hv_nonneg (x : X) : 0 ≤ v x := le_min dist_nonneg (hc_nonneg x)
  have hv_x₀ : v x₀ = 0 := by simp [v, le_of_lt (hc_pos x₀)]
  have hv_sol : IsRealSolution 0 (pointIndicatorData x₀) v := by
    rw [isRealSolution_iff_eq]
    refine ⟨hv_cont.lowerSemicontinuous,
      ⟨by rintro _ ⟨z, rfl⟩; exact hv_nonneg z,
        fun _ hb ↦ by simpa [hv_x₀] using hb (mem_range_self x₀)⟩, fun x ↦ ?_⟩
    simp only [zero_mul, ENNReal.ofReal_zero, zero_add]
    by_cases hx : x = x₀
    · subst hx; rw [pointIndicatorData_self, ENNReal.ofReal_zero, globalSlope_coe_eq_zero_iff]
      intro z; simpa [hv_x₀] using hv_nonneg z
    · rw [pointIndicatorData_of_ne hx, ENNReal.ofReal_one]; refine le_antisymm ?_ ?_
      · rw [← ENNReal.ofReal_one, globalSlope_coe_le_iff zero_le_one]
        intro z; simp only [v, one_mul]
        rcases le_total (dist z x₀) (c z) with hz | hz
        · rw [min_eq_left hz]; linarith [min_le_left (dist x x₀) (c x), dist_triangle x z x₀]
        · rw [min_eq_right hz]; linarith [min_le_right (dist x x₀) (c x), hc_lip x z]
      · rcases le_total (dist x x₀) (c x) with hxc | hxc
        · exact one_le_globalSlope_of_eq_dist hx (min_eq_left hxc) hv_x₀
        · have hvx : v x = c x := min_eq_right hxc
          refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
          by_cases hr0 : r ≤ 0
          · exact (nonpos_iff_eq_zero.1 hr0).symm ▸ bot_le
          · push Not at hr0
            have hne : r ≠ ⊤ := (hr.trans_le le_top).ne_top
            have hr1 : r.toReal < 1 :=
              ENNReal.ofReal_lt_one.1 ((ENNReal.ofReal_toReal hne).symm ▸ hr)
            have hlim_quot : Tendsto (fun n ↦ (c x - c (y n)) / dist x (y n)) atTop (𝓝 1) := by
              have hdiv := ((tendsto_const_nhds (x := c x)).sub hc_tendsto_zero).div
                (hc_lim x) (hc_pos x).ne'
              rwa [sub_zero, div_self (hc_pos x).ne'] at hdiv
            obtain ⟨n, hqn, hdn⟩ := ((hlim_quot.eventually (lt_mem_nhds hr1)).and
              ((hc_lim x).eventually (lt_mem_nhds (hc_pos x)))).exists
            have hyx : y n ≠ x := fun heq ↦ by rw [heq, dist_self] at hdn; exact lt_irrefl 0 hdn
            have hsub_ge : c x - c (y n) ≤ v x - v (y n) := by
              linarith [hvx, min_le_right (dist (y n) x₀) (c (y n))]
            have hdiv_le : r.toReal ≤ (v x - v (y n)) / dist x (y n) :=
              hqn.le.trans (div_le_div_of_nonneg_right hsub_ge hdn.le)
            have hquot := div_edist_le_globalSlope (fun z ↦ (v z : EReal)) hyx
            rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
              ← ENNReal.ofReal_div_of_pos hdn] at hquot
            exact (ENNReal.ofReal_toReal hne) ▸ (ENNReal.ofReal_le_ofReal hdiv_le).trans hquot
  have heq := congrFun (huniq v hv_sol)
  obtain ⟨n, hn1, hn2⟩ := ((hc_tendsto_zero.eventually (gt_mem_nhds (half_pos (hc_pos x₀)))).and
    ((hc_lim x₀).eventually (lt_mem_nhds (half_lt_self (hc_pos x₀))))).exists
  rw [dist_comm] at hn2
  exact ((min_le_right (dist (y n) x₀) (c (y n))).trans_lt (hn1.trans hn2)).ne (heq (y n))

/-- A metric space `X` with basepoint `x₀` is complete if and only if the undiscounted global
Eikonal equation with data `pointIndicatorData x₀` admits a unique real-valued solution. -/
theorem completeSpace_iff_existsUnique_isRealSolution_pointIndicatorData (x₀ : X) :
    CompleteSpace X ↔ ∃! u : X → ℝ, IsRealSolution 0 (pointIndicatorData x₀) u := by
  rw [completeSpace_iff_unique_isRealSolution_pointIndicatorData x₀]
  refine ⟨fun h ↦ ⟨fun x ↦ dist x x₀, isRealSolution_zero_dist_pointIndicatorData x₀, h⟩, ?_⟩
  rintro ⟨_, _, huniq⟩ v hv
  exact (huniq v hv).trans (huniq _ (isRealSolution_zero_dist_pointIndicatorData x₀)).symm

end CompletenessCharacterization

section SubsolutionRegularity

variable {X : Type*} [MetricSpace X]

/-! ### Pointwise boundedness and Lipschitz regularity of discounted subsolutions -/

/-- Any real-valued subsolution of `lam * u + G[u] = ℓ` with `lam > 0` satisfies
`u x ≤ max (ℓ x) 0 / lam` everywhere. -/
theorem le_max_zero_div_of_isRealSubsolution {lam : ℝ} (hlam : 0 < lam) {ℓ u : X → ℝ}
    (hu : IsRealSubsolution lam ℓ u) (x : X) : u x ≤ max (ℓ x) 0 / lam := by
  have hle : ENNReal.ofReal (lam * u x) ≤ ENNReal.ofReal (max (ℓ x) 0) :=
    (le_self_add.trans ((isRealSubsolution_iff.1 hu).2 x)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  exact (le_div_iff₀' hlam).2 ((ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 hle)

/-- Any real-valued subsolution of `lam * u + G[u] = ℓ` with `lam > 0` and nonnegative `ℓ`
satisfies `u x ≤ ℓ x / lam` everywhere. -/
theorem le_div_of_isRealSubsolution {lam : ℝ} (hlam : 0 < lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : IsRealSubsolution lam ℓ u) (x : X) : u x ≤ ℓ x / lam := by
  simpa only [max_eq_left (hℓ x)] using le_max_zero_div_of_isRealSubsolution hlam hu x

/-- If `lam > 0` and `ℓ` is bounded above, then every real-valued subsolution of
`lam * u + G[u] = ℓ` is bounded above. -/
theorem bddAbove_of_isRealSubsolution {lam : ℝ} (hlam : 0 < lam) {ℓ u : X → ℝ}
    (hℓ_bdd : BddAbove (range ℓ)) (hu : IsRealSubsolution lam ℓ u) : BddAbove (range u) := by
  obtain ⟨M, hM⟩ := hℓ_bdd
  refine ⟨max M 0 / lam, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  exact (le_max_zero_div_of_isRealSubsolution hlam hu x).trans
    (div_le_div_of_nonneg_right (max_le_max_right 0 (hM (mem_range_self x))) hlam.le)

/-- If `ℓ ≤ M` everywhere, then every real-valued subsolution of `lam * u + G[u] = ℓ` is
`M.toNNReal`-Lipschitz. -/
theorem lipschitzWith_of_isRealSubsolution {lam M : ℝ} {ℓ u : X → ℝ}
    (hM : ∀ x, ℓ x ≤ M) (hu : IsRealSubsolution lam ℓ u) : LipschitzWith M.toNNReal u :=
  lipschitzWith_of_globalSlope_le fun x ↦
    (le_add_self.trans ((isRealSubsolution_iff.1 hu).2 x)).trans
      (ENNReal.ofReal_le_ofReal (hM x))

/-- If `ℓ` is bounded above, then every real-valued subsolution of `lam * u + G[u] = ℓ` is globally
Lipschitz. -/
theorem lipschitz_of_isRealSubsolution {lam : ℝ} {ℓ u : X → ℝ}
    (hℓ_bdd : BddAbove (range ℓ)) (hu : IsRealSubsolution lam ℓ u) :
    ∃ K : ℝ≥0, LipschitzWith K u :=
  let ⟨M, hM⟩ := hℓ_bdd
  ⟨M.toNNReal, lipschitzWith_of_isRealSubsolution (fun x ↦ hM (mem_range_self x)) hu⟩

/-- If `ℓ` is bounded above, then every real-valued subsolution of `lam * u + G[u] = ℓ` is
continuous. -/
theorem continuous_of_isRealSubsolution {lam : ℝ} {ℓ u : X → ℝ}
    (hℓ_bdd : BddAbove (range ℓ)) (hu : IsRealSubsolution lam ℓ u) : Continuous u :=
  let ⟨_, hK⟩ := lipschitz_of_isRealSubsolution hℓ_bdd hu
  hK.continuous

end SubsolutionRegularity

section CompactComparison

variable {X : Type*} [MetricSpace X]

/-! ### Comparison principle and uniqueness on compact metric spaces -/

/-- On a compact metric space, if `0 < lam`, `ℓ` is bounded above, `u` is a real-valued
subsolution, and `v` is a bounded-above real-valued supersolution of `lam * w + G[w] = ℓ`, then
`u ≤ v` everywhere. -/
theorem comparison_compact [CompactSpace X] {lam : ℝ} (hlam : 0 < lam) {ℓ u v : X → ℝ}
    (hℓ_bdd : BddAbove (range ℓ)) (hu : IsRealSubsolution lam ℓ u)
    (hv : IsRealSupersolution lam ℓ v) (hv_bdd : BddAbove (range v)) : u ≤ v := by
  have : Nonempty X := hu.nonempty
  obtain ⟨hv_lsc, hv_glb, hv_ineq⟩ := isRealSupersolution_iff.1 hv
  have hv_nonneg (x : X) : 0 ≤ v x := hv_glb.1 (mem_range_self x)
  obtain ⟨B_u, hBu⟩ := bddAbove_of_isRealSubsolution hlam hℓ_bdd hu
  obtain ⟨B_v₀, hBv₀⟩ := hv_bdd
  let B_v : ℝ := max B_v₀ 0
  have hv_le (x : X) : v x ≤ B_v := (hBv₀ (mem_range_self x)).trans (le_max_left _ _)
  have hdiff_bdd : BddAbove (range fun x ↦ u x - v x) :=
    ⟨B_u, by rintro _ ⟨x, rfl⟩; linarith [hBu (mem_range_self x), hv_nonneg x]⟩
  set M := sSup (range fun x ↦ u x - v x)
  suffices hM_le : M ≤ 0 by intro x; linarith [le_csSup hdiff_bdd (mem_range_self x)]
  by_contra! hM_pos
  have hBv_pos : 0 < B_v + 1 := by have : 0 ≤ B_v := le_max_right _ _; positivity
  let ε : ℝ := M / (2 * (B_v + 1))
  have hε_pos : 0 < ε := div_pos hM_pos (by positivity)
  have h1ε_pos : 0 < 1 + ε := by linarith
  let vBar : X → ℝ := fun x ↦ (1 + ε) * v x
  have hvBar_lsc : LowerSemicontinuous vBar :=
    (continuous_const.mul continuous_id).comp_lowerSemicontinuous hv_lsc
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h h1ε_pos.le
  have hphi_lsc : LowerSemicontinuous (fun x ↦ vBar x - u x) := by
    simpa [sub_eq_add_neg] using
      hvBar_lsc.add (continuous_of_isRealSubsolution hℓ_bdd hu).neg.lowerSemicontinuous
  obtain ⟨xBar, _, hxBar_min⟩ :=
    (hphi_lsc.lowerSemicontinuousOn univ).exists_isMinOn univ_nonempty isCompact_univ
  have hxBar_max (y : X) : u y - vBar y ≤ u xBar - vBar xBar := by
    have h := hxBar_min (mem_univ y); change vBar xBar - u xBar ≤ vBar y - u y at h; linarith
  let MBar : ℝ := u xBar - vBar xBar
  have hMBar_pos : 0 < MBar := by
    obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ :=
      (lt_csSup_iff hdiff_bdd (range_nonempty _)).1 (show 3 * M / 4 < M by linarith)
    have hε_Bv : ε * v x₁ ≤ M / 2 :=
      calc ε * v x₁ ≤ ε * (B_v + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hv_le x₁]) hε_pos.le
        _ = M / 2 := by change (M / (2 * (B_v + 1))) * (B_v + 1) = M / 2; field_simp [hBv_pos.ne']
    have hx₁_le := hxBar_max x₁; dsimp [vBar, MBar] at hx₁_le ⊢; linarith
  have hvBar_nonneg : 0 ≤ vBar xBar := mul_nonneg h1ε_pos.le (hv_nonneg xBar)
  have huxBar_pos : 0 < u xBar := by dsimp [MBar] at hMBar_pos; linarith
  have hℓxBar_pos : 0 < ℓ xBar :=
    ENNReal.ofReal_pos.1 ((ENNReal.ofReal_pos.2 (mul_pos hlam huxBar_pos)).trans_le
      (le_self_add.trans ((isRealSubsolution_iff.1 hu).2 xBar)))
  have hlam_u_le : lam * u xBar ≤ ℓ xBar :=
    (ENNReal.ofReal_le_ofReal_iff hℓxBar_pos.le).1
      (le_self_add.trans ((isRealSubsolution_iff.1 hu).2 xBar))
  have hvBar_super : ENNReal.ofReal ((1 + ε) * ℓ xBar) ≤
      ENNReal.ofReal (lam * vBar xBar) + globalSlope (fun z ↦ (vBar z : EReal)) xBar := by
    calc ENNReal.ofReal ((1 + ε) * ℓ xBar)
        = ENNReal.ofReal (1 + ε) * ENNReal.ofReal (ℓ xBar) := ENNReal.ofReal_mul h1ε_pos.le
      _ ≤ ENNReal.ofReal (1 + ε) *
            (ENNReal.ofReal (lam * v xBar) + globalSlope (fun z ↦ (v z : EReal)) xBar) :=
          mul_le_mul_of_nonneg_left (hv_ineq xBar) zero_le
      _ = ENNReal.ofReal (lam * vBar xBar) + globalSlope (fun z ↦ (vBar z : EReal)) xBar := by
          rw [mul_add, ← ENNReal.ofReal_mul h1ε_pos.le, ← globalSlope_const_mul h1ε_pos.le v xBar]
          congr 2; ring
  have hgap_pos : 0 < ℓ xBar - lam * vBar xBar := by nlinarith
  obtain ⟨yBar, hyBar_ne, _, hquot_gt⟩ := exists_strict_slope_witness
    (mul_nonneg hlam.le hvBar_nonneg) hgap_pos (by nlinarith) hvBar_super
  have hd_pos : 0 < dist xBar yBar := dist_pos.2 (Ne.symm hyBar_ne)
  have hu_step := subsolution_pointwise_step hlam.le hu hyBar_ne hℓxBar_pos.le
  have hcomb : lam * MBar + (max (u xBar - u yBar) 0 - (vBar xBar - vBar yBar)) / dist xBar yBar <
      0 := by rw [sub_div]; dsimp [MBar]; nlinarith
  have hmul_lt : lam * MBar * dist xBar yBar +
      (max (u xBar - u yBar) 0 - (vBar xBar - vBar yBar)) < 0 := by
    have := mul_lt_mul_of_pos_right hcomb hd_pos
    rwa [zero_mul, add_mul, div_mul_cancel₀ _ hd_pos.ne'] at this
  have hpos_prod : 0 < lam * MBar * dist xBar yBar := mul_pos (mul_pos hlam hMBar_pos) hd_pos
  have hmax_le := hxBar_max yBar; dsimp [MBar] at hmul_lt hpos_prod
  linarith [le_max_left (u xBar - u yBar) 0]

/-- On a compact metric space, for `0 < lam` and bounded-above `ℓ`, real-valued solutions of
`lam * u + G[u] = ℓ` are unique. -/
theorem isRealSolution_eq_of_isRealSolution_compact [CompactSpace X] {lam : ℝ} (hlam : 0 < lam)
    {ℓ u v : X → ℝ} (hℓ_bdd : BddAbove (range ℓ)) (hu : IsRealSolution lam ℓ u)
    (hv : IsRealSolution lam ℓ v) : u = v := by
  obtain ⟨hu_sub, hu_sup⟩ := isRealSolution_iff.1 hu
  obtain ⟨hv_sub, hv_sup⟩ := isRealSolution_iff.1 hv
  exact le_antisymm
    (comparison_compact hlam hℓ_bdd hu_sub hv_sup
      (bddAbove_of_isRealSubsolution hlam hℓ_bdd hv_sub))
    (comparison_compact hlam hℓ_bdd hv_sub hu_sup
      (bddAbove_of_isRealSubsolution hlam hℓ_bdd hu_sub))

end CompactComparison

section CompleteComparison

variable {X : Type*} [MetricSpace X]

/-! ### Transfinite comparison principle and uniqueness on complete metric spaces -/

private lemma exists_transfinite_succ_step {lam : ℝ} (hlam : 0 < lam) {ℓ u v : X → ℝ}
    (hu : IsRealSubsolution lam ℓ u) (hv : IsRealSupersolution lam ℓ v) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {z : X} (hz : m₀ ≤ u z - v z) :
    ∃ y : X, v y < v z ∧ u z - v z < u y - v y ∧
      (lam * m₀ / 2) * dist z y ≤ (u y - v y) - (u z - v z) := by
  obtain ⟨_, hv_glb, hv_ineq⟩ := isRealSupersolution_iff.1 hv
  have hvz_nonneg : 0 ≤ v z := hv_glb.1 (mem_range_self z)
  have huz_pos : 0 < u z := by linarith
  have hℓz_pos : 0 < ℓ z :=
    ENNReal.ofReal_pos.1 ((ENNReal.ofReal_pos.2 (mul_pos hlam huz_pos)).trans_le
      (le_self_add.trans ((isRealSubsolution_iff.1 hu).2 z)))
  have hlam_uz_le : lam * u z ≤ ℓ z :=
    (ENNReal.ofReal_le_ofReal_iff hℓz_pos.le).1
      (le_self_add.trans ((isRealSubsolution_iff.1 hu).2 z))
  have hc_pos : 0 < lam * m₀ / 2 := div_pos (mul_pos hlam hm₀) zero_lt_two
  have hlam_m : lam * m₀ ≤ lam * (u z - v z) := mul_le_mul_of_nonneg_left hz hlam.le
  have hgap_pos : 0 < ℓ z - lam * m₀ / 2 - lam * v z := by linarith
  obtain ⟨y, hyz, hvy_lt, hquot_gt⟩ := exists_strict_slope_witness
    (mul_nonneg hlam.le hvz_nonneg) hgap_pos (by linarith) (hv_ineq z)
  have hd_pos : 0 < dist z y := dist_pos.2 (Ne.symm hyz)
  have hu_step := subsolution_pointwise_step hlam.le hu hyz hℓz_pos.le
  have hmul_v : (ℓ z - lam * m₀ / 2 - lam * v z) * dist z y < v z - v y :=
    (lt_div_iff₀ hd_pos).1 hquot_gt
  have hmul_u : lam * u z * dist z y + (u z - u y) ≤ ℓ z * dist z y := by
    have h1 : lam * u z + (u z - u y) / dist z y ≤ ℓ z := by
      linarith [div_le_div_of_nonneg_right (le_max_left (u z - u y) 0) hd_pos.le]
    have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
    rwa [add_mul, div_mul_cancel₀ _ hd_pos.ne'] at h2
  have hmul_m : lam * m₀ * dist z y ≤ lam * (u z - v z) * dist z y :=
    mul_le_mul_of_nonneg_right hlam_m hd_pos.le
  have hstep_lt : (lam * m₀ / 2) * dist z y < (u y - v y) - (u z - v z) := by linarith
  exact ⟨y, hvy_lt, by linarith [mul_pos hc_pos hd_pos], hstep_lt.le⟩

/-- On a complete metric space, if `0 < lam`, `ℓ` is bounded above, `u` is a real-valued
subsolution, and `v` is a real-valued supersolution of `lam * w + G[w] = ℓ`, then `u ≤ v`
everywhere. -/
theorem comparison_complete [CompleteSpace X] {lam : ℝ} (hlam : 0 < lam) {ℓ u v : X → ℝ}
    (hℓ_bdd : BddAbove (range ℓ)) (hu : IsRealSubsolution lam ℓ u)
    (hv : IsRealSupersolution lam ℓ v) : u ≤ v := by
  classical
  by_contra hnot_le
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, v x₀ < u x₀ := by simpa [Pi.le_def] using hnot_le
  let m : X → ℝ := fun z ↦ u z - v z
  let m₀ : ℝ := m x₀; have hm₀ : 0 < m₀ := sub_pos.2 hx₀
  let c : ℝ := lam * m₀ / 2; have hc_pos : 0 < c := div_pos (mul_pos hlam hm₀) zero_lt_two
  obtain ⟨hv_lsc, hv_glb, _⟩ := isRealSupersolution_iff.1 hv
  have hv_nonneg (z : X) : 0 ≤ v z := hv_glb.1 (mem_range_self z)
  obtain ⟨B_u, hBu⟩ := bddAbove_of_isRealSubsolution hlam hℓ_bdd hu
  have hm_le_Bu (z : X) : m z ≤ B_u := by dsimp [m]; linarith [hBu (mem_range_self z), hv_nonneg z]
  have hu_cont : Continuous u := continuous_of_isRealSubsolution hℓ_bdd hu
  let succStep : X → X := fun z ↦
    if hz : m₀ ≤ m z then (exists_transfinite_succ_step hlam hu hv hm₀ hz).choose else x₀
  let limStep : ∀ α : Ordinal.{0}, Order.IsSuccLimit α → (∀ κ < α, X) → X := fun α _ rec ↦
    if hc : CauchySeq (fun s : {κ : Ordinal.{0} // κ < α} ↦ rec s.1 s.2) then
      (cauchySeq_tendsto_of_complete hc).choose else x₀
  let x : Ordinal.{0} → X := fun α ↦
    SuccOrder.limitRecOn α (fun _ _ ↦ x₀) (fun _ _ z ↦ succStep z) limStep
  have hx_zero : x 0 = x₀ := SuccOrder.limitRecOn_isMin _ _ _ isMin_bot
  have hx_succ (ξ : Ordinal.{0}) : x (Order.succ ξ) = succStep (x ξ) :=
    SuccOrder.limitRecOn_succ _ _ _ ξ
  have hx_lim (α : Ordinal.{0}) (hα : Order.IsSuccLimit α) :
      x α = limStep α hα (fun κ _ ↦ x κ) := SuccOrder.limitRecOn_of_isSuccLimit _ _ _ hα
  let Inv : Ordinal.{0} → Prop := fun α ↦
    (∀ κ ξ, κ < ξ → ξ ≤ α → v (x ξ) < v (x κ)) ∧ (∀ κ ξ, κ < ξ → ξ ≤ α → m (x κ) < m (x ξ)) ∧
    (∀ κ ξ, κ ≤ ξ → ξ ≤ α → c * dist (x κ) (x ξ) ≤ m (x ξ) - m (x κ))
  have hInv : ∀ α : Ordinal.{0}, Inv α := fun α ↦ by
    refine SuccOrder.limitRecOn α ?_ ?_ ?_
    · intro a ha; rcases ha.eq_bot with rfl
      refine ⟨fun _ _ hlt hξ ↦ absurd (hlt.trans_le hξ) (not_lt_of_ge zero_le),
        fun _ _ hlt hξ ↦ absurd (hlt.trans_le hξ) (not_lt_of_ge zero_le), fun _ _ hle hξ ↦ ?_⟩
      rw [nonpos_iff_eq_zero.1 hξ, nonpos_iff_eq_zero.1 (hle.trans hξ)]; simp
    · intro β _ ⟨ih1, ih2, ih3⟩
      have hmβ : m₀ ≤ m (x β) := by
        rcases eq_or_lt_of_le (zero_le : 0 ≤ β) with rfl | hpos
        · rw [hx_zero]
        · have h := (ih2 0 β hpos le_rfl).le; rwa [hx_zero] at h
      have hsucc_eq : x (Order.succ β) =
          (exists_transfinite_succ_step hlam hu hv hm₀ hmβ).choose := by
        rw [hx_succ β]; exact dite_eq_left hmβ
      obtain ⟨hstep_v, hstep_m, hstep_d⟩ :=
        hsucc_eq ▸ (exists_transfinite_succ_step hlam hu hv hm₀ hmβ).choose_spec
      refine ⟨fun κ ξ hlt hξ ↦ ?_, fun κ ξ hlt hξ ↦ ?_, fun κ ξ hle hξ ↦ ?_⟩
      · rcases eq_or_lt_of_le hξ with rfl | hξ_lt
        · rcases eq_or_lt_of_le (Order.lt_succ_iff.1 hlt) with rfl | hκ_lt
          exacts [hstep_v, hstep_v.trans (ih1 κ β hκ_lt le_rfl)]
        · exact ih1 κ ξ hlt (Order.lt_succ_iff.1 hξ_lt)
      · rcases eq_or_lt_of_le hξ with rfl | hξ_lt
        · rcases eq_or_lt_of_le (Order.lt_succ_iff.1 hlt) with rfl | hκ_lt
          exacts [hstep_m, (ih2 κ β hκ_lt le_rfl).trans hstep_m]
        · exact ih2 κ ξ hlt (Order.lt_succ_iff.1 hξ_lt)
      · rcases eq_or_lt_of_le hξ with rfl | hξ_lt
        · rcases eq_or_lt_of_le hle with rfl | hκ_lt
          · simp
          · calc c * dist (x κ) (x (Order.succ β))
                ≤ c * (dist (x κ) (x β) + dist (x β) (x (Order.succ β))) :=
                  mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hc_pos.le
              _ ≤ (m (x β) - m (x κ)) + (m (x (Order.succ β)) - m (x β)) := by
                  rw [mul_add]
                  exact add_le_add (ih3 κ β (Order.lt_succ_iff.1 hκ_lt) le_rfl) hstep_d
              _ = m (x (Order.succ β)) - m (x κ) := by ring
        · exact ih3 κ ξ hle (Order.lt_succ_iff.1 hξ_lt)
    · intro γ hγ ih
      have hγ_pos : 0 < γ := lt_of_le_of_ne zero_le fun h0 ↦ hγ.not_isMin (h0 ▸ isMin_bot)
      let S := {κ : Ordinal.{0} // κ < γ}; have : Nonempty S := ⟨⟨0, hγ_pos⟩⟩
      have h_sub_v {κ ξ : Ordinal.{0}} (hlt : κ < ξ) (hξ : ξ < γ) : v (x ξ) < v (x κ) :=
        (ih ξ hξ).1 κ ξ hlt le_rfl
      have h_sub_m {κ ξ : Ordinal.{0}} (hlt : κ < ξ) (hξ : ξ < γ) : m (x κ) < m (x ξ) :=
        (ih ξ hξ).2.1 κ ξ hlt le_rfl
      have h_sub_d {κ ξ : Ordinal.{0}} (hle : κ ≤ ξ) (hξ : ξ < γ) :
          c * dist (x κ) (x ξ) ≤ m (x ξ) - m (x κ) := (ih ξ hξ).2.2 κ ξ hle le_rfl
      let μ : S → ℝ := fun s ↦ m (x s.1)
      have hμ_mono : Monotone μ := fun s t hst ↦ by
        rcases eq_or_lt_of_le hst with rfl | hlt; exacts [le_rfl, (h_sub_m hlt t.2).le]
      have hμ_cauchy : CauchySeq μ :=
        (tendsto_atTop_ciSup hμ_mono ⟨B_u, fun _ ⟨s, hs⟩ ↦ hs ▸ hm_le_Bu (x s.1)⟩).cauchySeq
      have hx_cauchy : CauchySeq (fun s : S ↦ x s.1) := by
        refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hμ_cauchy (c * ε) (mul_pos hc_pos hε)
        refine ⟨N, fun s hs t ht ↦ lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ (hN s hs t ht))
          hc_pos.le⟩
        rw [Real.dist_eq]; rcases le_total s t with hst | hts
        · exact (h_sub_d hst t.2).trans (by linarith [neg_le_abs (μ s - μ t)])
        · rw [dist_comm]; exact (h_sub_d hts s.2).trans (le_abs_self (μ s - μ t))
      have hxγ_eq : x γ = (cauchySeq_tendsto_of_complete hx_cauchy).choose := by
        rw [hx_lim γ hγ]; exact dite_eq_left hx_cauchy
      have hx_tendsto : Tendsto (fun s : S ↦ x s.1) atTop (𝓝 (x γ)) :=
        hxγ_eq ▸ (cauchySeq_tendsto_of_complete hx_cauchy).choose_spec
      have hlim_v {κ : Ordinal.{0}} (hκ : κ < γ) : v (x γ) < v (x κ) := by
        have hsucc_lt : Order.succ κ < γ := hγ.succ_lt hκ
        have hv_le_succ : v (x γ) ≤ v (x (Order.succ κ)) := by
          by_contra! hgt
          have hev1 := hx_tendsto.eventually
            ((lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hv_lsc (x γ))) _ hgt)
          have hev2 : ∀ᶠ t : S in atTop, v (x t.1) ≤ v (x (Order.succ κ)) :=
            eventually_atTop.2 ⟨⟨Order.succ κ, hsucc_lt⟩, fun t ht ↦ by
              rcases eq_or_lt_of_le ht with rfl | hlt; exacts [le_rfl, (h_sub_v hlt t.2).le]⟩
          obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists; exact (not_lt_of_ge ht2) ht1
        exact hv_le_succ.trans_lt (h_sub_v (Order.lt_succ κ) hsucc_lt)
      have hlim_d {κ : Ordinal.{0}} (hκ : κ < γ) :
          c * dist (x κ) (x γ) ≤ m (x γ) - m (x κ) := by
        suffices hv_le : v (x γ) ≤ u (x γ) - m (x κ) - c * dist (x κ) (x γ) by dsimp [m]; linarith
        by_contra! hgt
        let R : ℝ := u (x γ) - m (x κ) - c * dist (x κ) (x γ)
        have hev1 := hx_tendsto.eventually ((lowerSemicontinuousAt_iff.1
          (lowerSemicontinuous_iff.1 hv_lsc (x γ))) ((R + v (x γ)) / 2) (by linarith))
        have hcont_rhs : Continuous (fun z : X ↦ u z - m (x κ) - c * dist (x κ) z) :=
          (hu_cont.sub continuous_const).sub
            (continuous_const.mul (continuous_const.dist continuous_id))
        have hev2 := ((hcont_rhs.tendsto (x γ)).comp hx_tendsto).eventually
          (gt_mem_nhds (show R < (R + v (x γ)) / 2 by linarith))
        have hev3 : ∀ᶠ t : S in atTop, v (x t.1) ≤ u (x t.1) - m (x κ) - c * dist (x κ) (x t.1) :=
          eventually_atTop.2 ⟨⟨κ, hκ⟩, fun t ht ↦ by
            have hd := h_sub_d ht t.2; dsimp [m] at hd; linarith⟩
        obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hev1.and hev2).and hev3).exists
        dsimp only [Function.comp_apply] at ht2; linarith
      have hlim_m {κ : Ordinal.{0}} (hκ : κ < γ) : m (x κ) < m (x γ) := by
        have hsucc_lt : Order.succ κ < γ := hγ.succ_lt hκ
        have hd_succ := hlim_d hsucc_lt
        have hnn : 0 ≤ c * dist (x (Order.succ κ)) (x γ) := mul_nonneg hc_pos.le dist_nonneg
        exact (h_sub_m (Order.lt_succ κ) hsucc_lt).trans_le (by linarith)
      refine ⟨fun κ ξ hlt hξ ↦ ?_, fun κ ξ hlt hξ ↦ ?_, fun κ ξ hle hξ ↦ ?_⟩
      · rcases eq_or_lt_of_le hξ with rfl | hξ_lt; exacts [hlim_v hlt, h_sub_v hlt hξ_lt]
      · rcases eq_or_lt_of_le hξ with rfl | hξ_lt; exacts [hlim_m hlt, h_sub_m hlt hξ_lt]
      · rcases eq_or_lt_of_le hξ with rfl | hξ_lt
        · rcases eq_or_lt_of_le hle with rfl | hlt; exacts [by simp, hlim_d hlt]
        · exact h_sub_d hle hξ_lt
  exact not_strictMono_ordinal_real (fun α ↦ m (x α)) fun α β hlt ↦ (hInv β).2.1 α β hlt le_rfl

/-- Extended-nonnegative comparison principle on complete metric spaces: for `lam > 0` and
bounded-above `ℓ : X → ℝ`, every `ℝ≥0∞`-valued subsolution is pointwise bounded above by every
`ℝ≥0∞`-valued supersolution. -/
theorem le_of_isSubsolution_of_isSupersolution [CompleteSpace X] {lam : ℝ} (hlam : 0 < lam)
    {ℓ : X → ℝ} {u v : X → ℝ≥0∞} (hℓ_bdd : BddAbove (range ℓ)) (hu : IsSubsolution lam ℓ u)
    (hv : IsSupersolution lam ℓ v) : u ≤ v := by
  have : Nonempty X := hu.nonempty
  rcases hℓ_bdd with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0; have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hℓ_le (x : X) : ℓ x ≤ M := (hM₀ (mem_range_self x)).trans (le_max_left _ _)
  let C : ℝ := M / lam + 1; have hC_pos : 0 < C := by positivity
  let uR : X → ℝ := fun x ↦ (u x).toReal
  have huR : IsRealSubsolution lam ℓ uR := hu.isRealSubsolution_toReal hlam.le
  obtain ⟨hv_lsc, hv_inf, hv_ineq⟩ := isSupersolution_iff.1 hv
  let w : X → ℝ := fun x ↦ (min (v x) (ENNReal.ofReal C)).toReal
  have hw_nonneg (x : X) : 0 ≤ w x := ENNReal.toReal_nonneg
  have hw_ofReal (x : X) : ENNReal.ofReal (w x) = min (v x) (ENNReal.ofReal C) :=
    ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have hw_lsc : LowerSemicontinuous w := by
    rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
    by_cases ha0 : a < 0
    · exact Eventually.of_forall fun y ↦ ha0.trans_le (hw_nonneg y)
    · push Not at ha0
      obtain ⟨ha_lt_vx, ha_lt_C⟩ := lt_min_iff.1
        (hw_ofReal x ▸ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).2 ha)
      filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hv_lsc x))
        (ENNReal.ofReal a) ha_lt_vx] with y hy
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).1 ((hw_ofReal y).symm ▸ lt_min hy ha_lt_C)
  have hw_glb : IsGLB (range w) 0 := by
    refine ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ hw_nonneg x, fun b hb ↦ by_contra fun hb0 ↦ ?_⟩
    have hle_v : ENNReal.ofReal (min b C) ≤ ⨅ x, v x := le_iInf fun x ↦
      (ENNReal.ofReal_le_ofReal ((min_le_left b C).trans (hb (mem_range_self x)))).trans
        ((hw_ofReal x).le.trans (min_le_left _ _))
    exact (not_le_of_gt (ENNReal.ofReal_pos.2 (lt_min (not_le.1 hb0) hC_pos))) (hv_inf ▸ hle_v)
  have hw_super : IsRealSupersolution lam ℓ w := by
    rw [isRealSupersolution_iff]; refine ⟨hw_lsc, hw_glb, fun x ↦ ?_⟩
    rcases le_or_gt (v x) (ENNReal.ofReal C) with hvx | hvx
    · have hwx_eq : ENNReal.ofReal (w x) = v x := (hw_ofReal x).trans (min_eq_left hvx)
      have hsl_le : globalSlopeENN v x ≤ globalSlope (fun y ↦ (w y : EReal)) x := by
        rw [← globalSlopeENN_ofReal hw_nonneg x]
        exact globalSlopeENN_le_of_eq_and_le
          (fun y ↦ (hw_ofReal y).le.trans (min_le_left _ _)) hwx_eq
      rw [ENNReal.ofReal_mul hlam.le, hwx_eq]; exact (hv_ineq x).trans (add_le_add le_rfl hsl_le)
    · have hwx_C : w x = C := by
        have := congrArg ENNReal.toReal (hw_ofReal x)
        rwa [ENNReal.toReal_ofReal (hw_nonneg x), min_eq_right hvx.le,
          ENNReal.toReal_ofReal hC_pos.le] at this
      have hlam_C : ℓ x ≤ lam * w x := by
        rw [hwx_C]; have : lam * (M / lam + 1) = M + lam := by field_simp [hlam.ne']
        linarith [hℓ_le x]
      exact (ENNReal.ofReal_le_ofReal hlam_C).trans le_self_add
  have huR_le_w : uR ≤ w :=
    comparison_complete hlam ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ hℓ_le x⟩ huR hw_super
  intro x
  calc u x = ENNReal.ofReal (uR x) := (ENNReal.ofReal_toReal (hu.ne_top x)).symm
    _ ≤ ENNReal.ofReal (w x) := ENNReal.ofReal_le_ofReal (huR_le_w x)
    _ ≤ v x := (hw_ofReal x).le.trans (min_le_left _ _)

/-- On a complete metric space, for `0 < lam` and bounded-above `ℓ`, real-valued solutions of
`lam * u + G[u] = ℓ` are unique. -/
theorem isRealSolution_eq_of_isRealSolution_complete [CompleteSpace X] {lam : ℝ} (hlam : 0 < lam)
    {ℓ u v : X → ℝ} (hℓ_bdd : BddAbove (range ℓ)) (hu : IsRealSolution lam ℓ u)
    (hv : IsRealSolution lam ℓ v) : u = v :=
  le_antisymm
    (comparison_complete hlam hℓ_bdd (isRealSolution_iff.1 hu).1 (isRealSolution_iff.1 hv).2)
    (comparison_complete hlam hℓ_bdd (isRealSolution_iff.1 hv).1 (isRealSolution_iff.1 hu).2)

/-- Extended-nonnegative uniqueness on complete metric spaces: for `lam > 0` and bounded-above
`ℓ : X → ℝ`, `ℝ≥0∞`-valued solutions of `lam * u + G[u] = ℓ` are unique. -/
theorem isSolution_eq_of_isSolution_complete [CompleteSpace X] {lam : ℝ} (hlam : 0 < lam)
    {ℓ : X → ℝ} {u v : X → ℝ≥0∞} (hℓ_bdd : BddAbove (range ℓ)) (hu : IsSolution lam ℓ u)
    (hv : IsSolution lam ℓ v) : u = v :=
  le_antisymm (le_of_isSubsolution_of_isSupersolution hlam hℓ_bdd (isSolution_iff.1 hu).1
      (isSolution_iff.1 hv).2)
    (le_of_isSubsolution_of_isSupersolution hlam hℓ_bdd (isSolution_iff.1 hv).1
      (isSolution_iff.1 hu).2)

end CompleteComparison

end Papers.arxiv_2410_00530
