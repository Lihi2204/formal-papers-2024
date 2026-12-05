module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2402_18323.CoveringEnvironments
public import Papers.arxiv_2402_18323.MeasurableSignalMetric

/-!
# Control Space Structure, Geodesics, Lifting, and Circle Example for $\mathcal{U}_M$

Equips $\mathcal{U}_M$ with `ControlSpace` and `ClosedUnderAppend`, proves continuity of
projections (`lemma:ProjectionsContinuous`), constructs piecewise measurable geodesics proving
path-connectedness and local path-connectedness (`prop:UUMpclpc`), specializes covering lifting
(`cor:Lift`), and formalizes `ex:CircleAdvanced` under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2402.18323v1`)

- `\label{lemma:ProjectionsContinuous}` (lines 686–727):
  `MeasurableSignal.lipschitzWith_duration`, `MeasurableSignal.continuous_duration`,
  `MeasurableSignal.dist_take_take_le`, `MeasurableSignal.dist_take_take_le_of_diam_le_two`,
  `MeasurableSignal.continuous_take`.
- `\label{ex:CircleAdvanced}` (lines 1277–1319): `TwoSignControl`, `circleActionIntegral`,
  `circleAction`, `lineAction`, `isPointedCoveringMap_circleExp`, `circleEnv`, `lineEnv`,
  `lineAction_eq_liftInitPathAction`, `circleEnv_homomorphism`, `circleEnv_iEquiv`,
  `circleEnv_histEquiv`.
- `\label{prop:UUMpclpc}` (lines 1664–1705): `MeasurableSignal.geodesicPath`,
  `MeasurableSignal.geodesicPath_dist_add`, `MeasurableSignal.isPathConnected_ball`,
  `MeasurableSignal.instPathConnectedSpace`, `MeasurableSignal.instLocallyPathConnectedSpace`.
- `\label{cor:Lift}` (lines 1707–1715): `cor_lift_measurableSignal`.

## Formalization notes

- In `\label{lemma:ProjectionsContinuous}` (`main.tex` line 721),
  $|\min(|\bar u|, t) - \min(|\bar v|, s)| \le ||\bar u| - |\bar v| + t - s|$ fails in general
  (e.g. $|\bar u| = 5$, $t = 1$, $|\bar v| = 4$, $s = 2$ gives $1 \le 0$). Using
  $|\min a t - \min b s| \le \max |a - b| |t - s| \le |a - b| + |t - s|$ yields
  `MeasurableSignal.dist_take_take_le` and the 1-Lipschitz bound for $\mathrm{diam}(U) \le 2$.
- In `\label{prop:UUMpclpc}` (`main.tex` line 1682), $t < T_0 s$ or $t > T_0$ omits $t = T_0$
  (Lebesgue null set); we assign $\bar u_1$ on $[0, s T_0) \cup [T_0, T_0 + (T_1 - T_0) s)$.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2402_18323

private lemma setIntegral_split_Ico {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf1 : IntegrableOn f (Set.Ico a b) volume) (hf2 : IntegrableOn f (Set.Ico b c) volume) :
    (∫ t in Set.Ico a c, f t) = (∫ t in Set.Ico a b, f t) + ∫ t in Set.Ico b c, f t := by
  rw [← setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico hf1 hf2,
    Set.Ico_union_Ico_eq_Ico hab hbc]

namespace MeasurableSignal

/-! ### 1. Continuity of projections (`lemma:ProjectionsContinuous`) -/

section Projections

variable {U : Type*} [MetricSpace U] [BoundedSpace U]

private lemma abs_min_sub_min_le (a b t s : ℝ) :
    |min a t - min b s| ≤ max |a - b| |t - s| := by
  set d : ℝ := max |a - b| |t - s|
  have ha : a ≤ b + d := by linarith [le_abs_self (a - b), le_max_left |a - b| |t - s|]
  have ht : t ≤ s + d := by linarith [le_abs_self (t - s), le_max_right |a - b| |t - s|]
  have hb : b ≤ a + d := by linarith [neg_le_abs (a - b), le_max_left |a - b| |t - s|]
  have hs : s ≤ t + d := by linarith [neg_le_abs (t - s), le_max_right |a - b| |t - s|]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · rcases le_total b s with h | h
    · linarith [min_le_left a t, min_eq_left h]
    · linarith [min_le_right a t, min_eq_right h]
  · rcases le_total a t with h | h
    · linarith [min_le_left b s, min_eq_left h]
    · linarith [min_le_right b s, min_eq_right h]

/-- Duration $\tau_1 : \bar u \mapsto |\bar u|$ is $1$-Lipschitz on `MeasurableSignal U`. -/
theorem lipschitzWith_duration :
    LipschitzWith 1 (duration : MeasurableSignal U → ℝ≥0) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, NNReal.dist_eq, dist_eq]
  have hint : 0 ≤ ∫ t in Set.Ico (0 : ℝ) ((min u₁.duration u₂.duration : ℝ≥0) : ℝ),
      dist ((u₁.toAEEqFun : ℝ → U) t) ((u₂.toAEEqFun : ℝ → U) t) :=
    setIntegral_nonneg measurableSet_Ico fun _ _ ↦ dist_nonneg
  nlinarith [one_le_durationWeight U, abs_nonneg ((u₁.duration : ℝ) - u₂.duration)]

/-- Continuity of duration $\tau_1 : \bar u \mapsto |\bar u|$ (`lemma:ProjectionsContinuous`). -/
@[fun_prop] theorem continuous_duration :
    Continuous (duration : MeasurableSignal U → ℝ≥0) :=
  lipschitzWith_duration.continuous

/-- Sharp Lipschitz estimate for initial restriction $\tau_2(\bar u, t) = \bar u_{< t}$. -/
theorem dist_take_take_le (u v : MeasurableSignal U) (t s : ℝ≥0) :
    dist (u.take t) (v.take s) ≤ dist u v + durationWeight U * |(t : ℝ) - s| := by
  rw [dist_eq, dist_eq]
  set M₁ : ℝ := ((min (u.take t).duration (v.take s).duration : ℝ≥0) : ℝ)
  set M₂ : ℝ := ((min u.duration v.duration : ℝ≥0) : ℝ)
  have hM₁_u : M₁ ≤ ((min t u.duration : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.2 (by rw [← duration_take u t]; exact min_le_left _ _)
  have hM₁_v : M₁ ≤ ((min s v.duration : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.2 (by rw [← duration_take v s]; exact min_le_right _ _)
  have hM₁₂ : M₁ ≤ M₂ := NNReal.coe_le_coe.2 <| by
    simp only [duration_take]; exact min_le_min (min_le_right _ _) (min_le_right _ _)
  have hae : ∀ᵐ z ∂volume.restrict (Set.Ico (0 : ℝ) M₁),
      dist (((u.take t).toAEEqFun : ℝ → U) z) (((v.take s).toAEEqFun : ℝ → U) z) =
        dist ((u.toAEEqFun : ℝ → U) z) ((v.toAEEqFun : ℝ → U) z) := by
    rw [ae_restrict_iff' measurableSet_Ico]
    filter_upwards [coeFn_take u t, coeFn_take v s] with z hzu hzv hz
    rw [hzu (Set.Ico_subset_Ico_right hM₁_u hz), hzv (Set.Ico_subset_Ico_right hM₁_v hz)]
  have hint : (∫ z in Set.Ico (0 : ℝ) M₁,
        dist (((u.take t).toAEEqFun : ℝ → U) z) (((v.take s).toAEEqFun : ℝ → U) z)) ≤
      ∫ z in Set.Ico (0 : ℝ) M₂, dist ((u.toAEEqFun : ℝ → U) z) ((v.toAEEqFun : ℝ → U) z) := by
    rw [integral_congr_ae hae]
    exact setIntegral_mono_set (integrableOn_dist_toAEEqFun u v le_rfl le_rfl)
      (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.of_forall (Set.Ico_subset_Ico_right hM₁₂))
  have hdur_abs : |((u.take t).duration : ℝ) - (v.take s).duration| ≤
      |(u.duration : ℝ) - v.duration| + |(t : ℝ) - s| := by
    rw [duration_take, duration_take, NNReal.coe_min, NNReal.coe_min]
    exact (abs_min_sub_min_le _ _ _ _).trans <| max_le
      (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hdur_abs (durationWeight_pos U).le]

/-- When $\mathrm{diam}(U) \le 2$, initial restriction $\tau_2(\bar u, t) = \bar u_{< t}$
satisfies the exact $1$-Lipschitz inequality of `lemma:ProjectionsContinuous`. -/
theorem dist_take_take_le_of_diam_le_two (h : Metric.diam (Set.univ : Set U) ≤ 2)
    (u v : MeasurableSignal U) (t s : ℝ≥0) :
    dist (u.take t) (v.take s) ≤ dist u v + |(t : ℝ) - s| := by
  simpa [durationWeight_eq_one_of_diam_le_two h] using dist_take_take_le u v t s

/-- Joint Lipschitz continuity of `Function.uncurry take` on `MeasurableSignal U × ℝ≥0`. -/
theorem lipschitzWith_take :
    LipschitzWith ⟨1 + durationWeight U, by linarith [durationWeight_pos U]⟩
      (Function.uncurry (take : MeasurableSignal U → ℝ≥0 → MeasurableSignal U)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  have h1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h2 : |(p.2 : ℝ) - q.2| ≤ dist p q := by rw [← NNReal.dist_eq]; exact le_max_right _ _
  calc dist (p.1.take p.2) (q.1.take q.2)
      ≤ dist p.1 q.1 + durationWeight U * |(p.2 : ℝ) - q.2| := dist_take_take_le p.1 q.1 p.2 q.2
    _ ≤ dist p q + durationWeight U * dist p q :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (durationWeight_pos U).le)
    _ = (1 + durationWeight U) * dist p q := by ring

/-- Joint continuity of initial restriction $\tau_2 : (\bar u, t) \mapsto \bar u_{< t}$
(`lemma:ProjectionsContinuous`). -/
@[fun_prop] theorem continuous_take :
    Continuous (Function.uncurry (take : MeasurableSignal U → ℝ≥0 → MeasurableSignal U)) :=
  lipschitzWith_take.continuous

end Projections

/-! ### 2. `ControlSpace` and `ClosedUnderAppend` instances on `MeasurableSignal U` -/

section ControlSpaceInstance

variable {U : Type*} [MetricSpace U] [BoundedSpace U] [Nonempty U]

noncomputable instance instControlSpace : ControlSpace (MeasurableSignal U) where
  empty := empty; duration := duration; take := take; drop := drop
  duration_empty := duration_empty; eq_empty_of_duration_eq_zero := eq_empty_of_duration_eq_zero
  duration_take := duration_take; duration_drop := duration_drop; drop_zero := drop_zero
  take_of_ge := take_of_ge; take_take := take_take
  exists_extension u := by
    obtain ⟨u₁, hpre, hlen⟩ := exists_strictPrefix u
    exact ⟨u₁, hlen, ((isStrictPrefix_def u u₁).1 hpre).2⟩
  continuous_duration := continuous_duration; continuous_take := continuous_take

noncomputable instance instClosedUnderAppend : ClosedUnderAppend (MeasurableSignal U) where
  append := append; duration_append := duration_append
  take_append_left := take_append_left; drop_append_left := drop_append_left
  take_append_drop := take_append_drop

theorem controlSpace_empty_eq : (ControlSpace.empty : MeasurableSignal U) = empty := rfl
theorem controlSpace_duration_eq (u : MeasurableSignal U) :
    ControlSpace.duration u = u.duration := rfl
theorem controlSpace_take_eq (u : MeasurableSignal U) (t : ℝ≥0) :
    ControlSpace.take u t = u.take t := rfl
theorem controlSpace_drop_eq (u : MeasurableSignal U) (t : ℝ≥0) :
    ControlSpace.drop u t = u.drop t := rfl
theorem closedUnderAppend_append_eq (u₁ u₂ : MeasurableSignal U) :
    ClosedUnderAppend.append u₁ u₂ = u₁.append u₂ := rfl

end ControlSpaceInstance

/-! ### 3. Geodesic path-connectedness and local path-connectedness (`prop:UUMpclpc`) -/

section GeodesicPath

private noncomputable def durLe (T₀ T₁ : ℝ≥0) (s : I) : ℝ≥0 :=
  T₀ + (T₁ - T₀) * Real.toNNReal s.1

private lemma coe_durLe {T₀ T₁ : ℝ≥0} (hle : T₀ ≤ T₁) (s : I) :
    (durLe T₀ T₁ s : ℝ) = (T₀ : ℝ) + ((T₁ : ℝ) - T₀) * (s : ℝ) := by
  rw [durLe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hle, Real.coe_toNNReal s.1 s.2.1]

private lemma durLe_zero (T₀ T₁ : ℝ≥0) : durLe T₀ T₁ 0 = T₀ := by ext; simp [durLe]

private lemma durLe_one {T₀ T₁ : ℝ≥0} (hle : T₀ ≤ T₁) : durLe T₀ T₁ 1 = T₁ := by
  ext; rw [coe_durLe hle]; simp

private lemma le_durLe (T₀ T₁ : ℝ≥0) (s : I) : T₀ ≤ durLe T₀ T₁ s := le_self_add

private lemma durLe_le {T₀ T₁ : ℝ≥0} (hle : T₀ ≤ T₁) (s : I) : durLe T₀ T₁ s ≤ T₁ := by
  rw [← NNReal.coe_le_coe, coe_durLe hle]
  nlinarith [sub_nonneg.2 (NNReal.coe_le_coe.2 hle), s.2.1, s.2.2]

private lemma durLe_mono {T₀ T₁ : ℝ≥0} (hle : T₀ ≤ T₁) {s₁ s₂ : I}
    (hs : (s₁ : ℝ) ≤ s₂) : durLe T₀ T₁ s₁ ≤ durLe T₀ T₁ s₂ := by
  rw [← NNReal.coe_le_coe, coe_durLe hle, coe_durLe hle]
  nlinarith [sub_nonneg.2 (NNReal.coe_le_coe.2 hle)]

section

variable {U : Type*} [MetricSpace U]

private noncomputable def geodesicPathLeFun (u₀ u₁ : MeasurableSignal U) (s : I) : ℝ → U := by
  classical
  exact (Set.Ico ((s : ℝ) * u₀.duration) u₀.duration).piecewise
    (u₀.toAEEqFun : ℝ → U) (u₁.toAEEqFun : ℝ → U)

private lemma geodesicPathLeFun_of_mem {u₀ u₁ : MeasurableSignal U} {s : I} {t : ℝ}
    (ht : t ∈ Set.Ico ((s : ℝ) * u₀.duration) u₀.duration) :
    geodesicPathLeFun u₀ u₁ s t = (u₀.toAEEqFun : ℝ → U) t := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ ht

private lemma geodesicPathLeFun_of_notMem {u₀ u₁ : MeasurableSignal U} {s : I} {t : ℝ}
    (ht : t ∉ Set.Ico ((s : ℝ) * u₀.duration) u₀.duration) :
    geodesicPathLeFun u₀ u₁ s t = (u₁.toAEEqFun : ℝ → U) t := by
  classical
  exact Set.piecewise_eq_of_notMem _ _ _ ht

private lemma aestronglyMeasurable_geodesicPathLeFun (u₀ u₁ : MeasurableSignal U)
    (hle : u₀.duration ≤ u₁.duration) (s : I) :
    AEStronglyMeasurable (geodesicPathLeFun u₀ u₁ s)
      (volume.restrict (Set.Ico (0 : ℝ) (durLe u₀.duration u₁.duration s))) := by
  classical
  refine AEStronglyMeasurable.piecewise measurableSet_Ico.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Ico]
    refine u₀.toAEEqFun.aestronglyMeasurable.mono_measure (Measure.restrict_mono ?_ le_rfl)
    rintro t ⟨ht_l, ht_r⟩; exact ⟨(Set.mem_Ico.1 ht_r).1, (Set.mem_Ico.1 ht_l).2⟩
  · rw [Measure.restrict_restrict measurableSet_Ico.compl]
    refine u₁.toAEEqFun.aestronglyMeasurable.mono_measure (Measure.restrict_mono ?_ le_rfl)
    rintro t ⟨_, ht_r⟩
    exact Set.Ico_subset_Ico_right (NNReal.coe_le_coe.2 (durLe_le hle s)) ht_r

private noncomputable def geodesicPathLeVal (u₀ u₁ : MeasurableSignal U)
    (hle : u₀.duration ≤ u₁.duration) (s : I) : MeasurableSignal U :=
  mkOfAEStronglyMeasurable (durLe u₀.duration u₁.duration s) (geodesicPathLeFun u₀ u₁ s)
    (aestronglyMeasurable_geodesicPathLeFun u₀ u₁ hle s)

private lemma coeFn_geodesicPathLeVal (u₀ u₁ : MeasurableSignal U)
    (hle : u₀.duration ≤ u₁.duration) (s : I) :
    ∀ᵐ t ∂volume, t ∈ Set.Ico (0 : ℝ) (durLe u₀.duration u₁.duration s) →
      ((geodesicPathLeVal u₀ u₁ hle s).toAEEqFun : ℝ → U) t = geodesicPathLeFun u₀ u₁ s t :=
  coeFn_mkOfAEStronglyMeasurable _ _ _

private lemma geodesicPathLeFun_eq_of_notMem {u₀ u₁ : MeasurableSignal U} {s₁ s₂ : I}
    (hs : (s₁ : ℝ) ≤ s₂) {t : ℝ}
    (ht : t ∉ Set.Ico ((s₁ : ℝ) * u₀.duration) ((s₂ : ℝ) * u₀.duration)) :
    geodesicPathLeFun u₀ u₁ s₁ t = geodesicPathLeFun u₀ u₁ s₂ t := by
  rcases lt_or_ge t ((s₁ : ℝ) * u₀.duration) with hlt | hge
  · have hlt2 : t < (s₂ : ℝ) * u₀.duration :=
      lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hs (NNReal.coe_nonneg _))
    rw [geodesicPathLeFun_of_notMem fun hm ↦ not_lt.2 (Set.mem_Ico.1 hm).1 hlt,
      geodesicPathLeFun_of_notMem fun hm ↦ not_lt.2 (Set.mem_Ico.1 hm).1 hlt2]
  · have hge2 : (s₂ : ℝ) * u₀.duration ≤ t := by
      by_contra hnot; exact ht ⟨hge, lt_of_not_ge hnot⟩
    by_cases htu : t < u₀.duration
    · rw [geodesicPathLeFun_of_mem (Set.mem_Ico.2 ⟨hge, htu⟩),
        geodesicPathLeFun_of_mem (Set.mem_Ico.2 ⟨hge2, htu⟩)]
    · rw [geodesicPathLeFun_of_notMem fun hm ↦ htu (Set.mem_Ico.1 hm).2,
        geodesicPathLeFun_of_notMem fun hm ↦ htu (Set.mem_Ico.1 hm).2]

variable [BoundedSpace U]

private lemma dist_geodesicPathLeVal_le (u₀ u₁ : MeasurableSignal U)
    (hle : u₀.duration ≤ u₁.duration) (s₁ s₂ : I) :
    dist (geodesicPathLeVal u₀ u₁ hle s₁) (geodesicPathLeVal u₀ u₁ hle s₂) ≤
      (Metric.diam (Set.univ : Set U) * u₀.duration +
        durationWeight U * ((u₁.duration : ℝ) - u₀.duration)) * dist s₁ s₂ := by
  have hle_case : ∀ {a b : I}, (a : ℝ) ≤ b →
      dist (geodesicPathLeVal u₀ u₁ hle a) (geodesicPathLeVal u₀ u₁ hle b) ≤
        (Metric.diam (Set.univ : Set U) * u₀.duration +
          durationWeight U * ((u₁.duration : ℝ) - u₀.duration)) * ((b : ℝ) - a) := by
    intro a b hab
    set d₁ := durLe u₀.duration u₁.duration a; set d₂ := durLe u₀.duration u₁.duration b
    set w₁ := geodesicPathLeVal u₀ u₁ hle a; set w₂ := geodesicPathLeVal u₀ u₁ hle b
    have hd₁₂ : d₁ ≤ d₂ := durLe_mono hle hab
    have hw₁ : w₁.duration = d₁ := duration_mkOfAEStronglyMeasurable _ _ _
    have hw₂ : w₂.duration = d₂ := duration_mkOfAEStronglyMeasurable _ _ _
    have hmin : min w₁.duration w₂.duration = d₁ := by rw [hw₁, hw₂, min_eq_left hd₁₂]
    have hdur_eq : |(w₁.duration : ℝ) - w₂.duration| = |(d₁ : ℝ) - d₂| := by rw [hw₁, hw₂]
    rw [dist_eq w₁ w₂, hmin, hdur_eq]
    set J : Set ℝ := Set.Ico ((a : ℝ) * u₀.duration) ((b : ℝ) * u₀.duration)
    set M : ℝ := Metric.diam (Set.univ : Set U)
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) d₁),
        dist ((w₁.toAEEqFun : ℝ → U) t) ((w₂.toAEEqFun : ℝ → U) t) =
          dist (geodesicPathLeFun u₀ u₁ a t) (geodesicPathLeFun u₀ u₁ b t) := by
      rw [ae_restrict_iff' measurableSet_Ico]
      filter_upwards [coeFn_geodesicPathLeVal u₀ u₁ hle a,
        coeFn_geodesicPathLeVal u₀ u₁ hle b] with t ht1 ht2 hmem
      rw [ht1 hmem, ht2 (Set.Ico_subset_Ico_right (NNReal.coe_le_coe.2 hd₁₂) hmem)]
    have hint_le : (∫ t in Set.Ico (0 : ℝ) d₁,
        dist (geodesicPathLeFun u₀ u₁ a t) (geodesicPathLeFun u₀ u₁ b t)) ≤
        M * u₀.duration * ((b : ℝ) - a) := by
      have hint1 := (integrableOn_dist_toAEEqFun w₁ w₂ le_rfl
        (NNReal.coe_le_coe.2 (le_min hw₁.ge (hw₂.ge.trans' hd₁₂)))).congr hae
      have hint_J : Integrable (J.indicator fun _ ↦ M) volume :=
        (integrableOn_const (C := M) measure_Ico_lt_top.ne).integrable_indicator
          measurableSet_Ico
      calc ∫ t in Set.Ico (0 : ℝ) d₁,
            dist (geodesicPathLeFun u₀ u₁ a t) (geodesicPathLeFun u₀ u₁ b t)
          ≤ ∫ t in Set.Ico (0 : ℝ) d₁, J.indicator (fun _ ↦ M) t :=
              setIntegral_mono_on hint1 hint_J.integrableOn measurableSet_Ico fun t _ ↦ by
                by_cases htJ : t ∈ J
                · rw [Set.indicator_of_mem htJ]
                  exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ
                    (mem_univ _) (mem_univ _)
                · rw [Set.indicator_of_notMem htJ, geodesicPathLeFun_eq_of_notMem hab htJ,
                    dist_self]
        _ ≤ ∫ t, J.indicator (fun _ ↦ M) t := setIntegral_le_integral hint_J
              (Eventually.of_forall fun t ↦ Set.indicator_nonneg (fun _ _ ↦ Metric.diam_nonneg) t)
        _ = ∫ _ in J, M := integral_indicator measurableSet_Ico
        _ = M * u₀.duration * ((b : ℝ) - a) := by
              rw [setIntegral_const, Real.volume_real_Ico_of_le
                (mul_le_mul_of_nonneg_right hab (NNReal.coe_nonneg _)), smul_eq_mul]; ring
    have hdur : durationWeight U * |(d₁ : ℝ) - d₂| =
        durationWeight U * ((u₁.duration : ℝ) - u₀.duration) * ((b : ℝ) - a) := by
      rw [show (d₁ : ℝ) - d₂ = -(((u₁.duration : ℝ) - u₀.duration) * ((b : ℝ) - a)) by
            rw [coe_durLe hle, coe_durLe hle]; ring,
        abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hle))
          (sub_nonneg.2 hab))]
      ring
    rw [integral_congr_ae hae]; linarith
  rcases le_total (s₁ : ℝ) (s₂ : ℝ) with h | h
  · rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact hle_case h
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), dist_comm]
    exact hle_case h

private noncomputable def geodesicPathLe (u₀ u₁ : MeasurableSignal U)
    (hle : u₀.duration ≤ u₁.duration) : C(I, MeasurableSignal U) where
  toFun := geodesicPathLeVal u₀ u₁ hle
  continuous_toFun := by
    have hnn : 0 ≤ Metric.diam (Set.univ : Set U) * u₀.duration +
        durationWeight U * ((u₁.duration : ℝ) - u₀.duration) :=
      add_nonneg (mul_nonneg Metric.diam_nonneg (NNReal.coe_nonneg _))
        (mul_nonneg (durationWeight_pos U).le (sub_nonneg.2 (NNReal.coe_le_coe.2 hle)))
    exact (LipschitzWith.of_dist_le_mul (K := ⟨_, hnn⟩)
      (dist_geodesicPathLeVal_le u₀ u₁ hle)).continuous

private lemma geodesicPathLe_zero (u₀ u₁ : MeasurableSignal U)
    (hle : u₀.duration ≤ u₁.duration) : geodesicPathLe u₀ u₁ hle 0 = u₀ := by
  change geodesicPathLeVal u₀ u₁ hle 0 = u₀
  have hd : (geodesicPathLeVal u₀ u₁ hle 0).duration = u₀.duration := by
    simp [geodesicPathLeVal, durLe_zero]
  refine ext_ae hd ?_
  filter_upwards [coeFn_geodesicPathLeVal u₀ u₁ hle 0] with t ht ht_mem
  have ht_u₀ : t ∈ Set.Ico (0 : ℝ) u₀.duration := hd ▸ ht_mem
  rw [ht (by simpa [durLe_zero] using ht_u₀)]
  exact geodesicPathLeFun_of_mem (by simpa using ht_u₀)

private lemma geodesicPathLe_one (u₀ u₁ : MeasurableSignal U)
    (hle : u₀.duration ≤ u₁.duration) : geodesicPathLe u₀ u₁ hle 1 = u₁ := by
  change geodesicPathLeVal u₀ u₁ hle 1 = u₁
  have hd : (geodesicPathLeVal u₀ u₁ hle 1).duration = u₁.duration := by
    simp [geodesicPathLeVal, durLe_one hle]
  refine ext_ae hd ?_
  filter_upwards [coeFn_geodesicPathLeVal u₀ u₁ hle 1] with t ht ht_mem
  have ht_u₁ : t ∈ Set.Ico (0 : ℝ) u₁.duration := hd ▸ ht_mem
  rw [ht (by simpa [durLe_one hle] using ht_u₁)]; exact geodesicPathLeFun_of_notMem (by simp)

private lemma geodesicPathLe_dist_add (u₀ u₁ : MeasurableSignal U)
    (hle : u₀.duration ≤ u₁.duration) (s : I) :
    dist (geodesicPathLe u₀ u₁ hle s) u₀ + dist (geodesicPathLe u₀ u₁ hle s) u₁ = dist u₀ u₁ := by
  change dist (geodesicPathLeVal u₀ u₁ hle s) u₀ +
    dist (geodesicPathLeVal u₀ u₁ hle s) u₁ = dist u₀ u₁
  set w := geodesicPathLeVal u₀ u₁ hle s; set d := durLe u₀.duration u₁.duration s
  have hwd : w.duration = d := duration_mkOfAEStronglyMeasurable _ _ _
  have hTd : u₀.duration ≤ d := le_durLe u₀.duration u₁.duration s
  have hdT : d ≤ u₁.duration := durLe_le hle s
  have hTdR : (u₀.duration : ℝ) ≤ d := NNReal.coe_le_coe.2 hTd
  have hmin0 : min w.duration u₀.duration = u₀.duration := by rw [hwd, min_eq_right hTd]
  have hmin1 : min w.duration u₁.duration = d := by rw [hwd, min_eq_left hdT]
  have hmin0R : (u₀.duration : ℝ) = ((min w.duration u₀.duration : ℝ≥0) : ℝ) := by rw [hmin0]
  have hmin1R : (d : ℝ) = ((min w.duration u₁.duration : ℝ≥0) : ℝ) := by rw [hmin1]
  have hmin01R : (u₀.duration : ℝ) = ((min u₀.duration u₁.duration : ℝ≥0) : ℝ) := by
    rw [min_eq_left hle]
  have hs0 : (0 : ℝ) ≤ (s : ℝ) * u₀.duration := mul_nonneg s.2.1 (NNReal.coe_nonneg _)
  have hsT : (s : ℝ) * u₀.duration ≤ u₀.duration :=
    mul_le_of_le_one_left (NNReal.coe_nonneg _) s.2.2
  have hae_w := coeFn_geodesicPathLeVal u₀ u₁ hle s
  have hint_w0 : (∫ t in Set.Ico (0 : ℝ) u₀.duration,
        dist ((w.toAEEqFun : ℝ → U) t) ((u₀.toAEEqFun : ℝ → U) t)) =
      ∫ t in Set.Ico (0 : ℝ) ((s : ℝ) * u₀.duration),
        dist ((u₀.toAEEqFun : ℝ → U) t) ((u₁.toAEEqFun : ℝ → U) t) := by
    have hae1 : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) ((s : ℝ) * u₀.duration)),
        dist ((w.toAEEqFun : ℝ → U) t) ((u₀.toAEEqFun : ℝ → U) t) =
          dist ((u₀.toAEEqFun : ℝ → U) t) ((u₁.toAEEqFun : ℝ → U) t) := by
      rw [ae_restrict_iff' measurableSet_Ico]; filter_upwards [hae_w] with t ht hm
      rw [ht ⟨hm.1, hm.2.trans_le (hsT.trans hTdR)⟩,
        geodesicPathLeFun_of_notMem fun h ↦ not_lt.2 (Set.mem_Ico.1 h).1 hm.2, dist_comm]
    have hae2 : ∀ᵐ t ∂volume.restrict (Set.Ico ((s : ℝ) * u₀.duration) u₀.duration),
        dist ((w.toAEEqFun : ℝ → U) t) ((u₀.toAEEqFun : ℝ → U) t) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ico]; filter_upwards [hae_w] with t ht hm
      rw [ht ⟨hs0.trans hm.1, hm.2.trans_le hTdR⟩, geodesicPathLeFun_of_mem hm, dist_self]
    rw [setIntegral_split_Ico hs0 hsT
        (integrableOn_dist_toAEEqFun w u₀ le_rfl (hsT.trans_eq hmin0R))
        (integrableOn_dist_toAEEqFun w u₀ hs0 hmin0R.le),
      integral_congr_ae hae1, integral_congr_ae hae2, integral_zero, add_zero]
  have hint_w1 : (∫ t in Set.Ico (0 : ℝ) d,
        dist ((w.toAEEqFun : ℝ → U) t) ((u₁.toAEEqFun : ℝ → U) t)) =
      ∫ t in Set.Ico ((s : ℝ) * u₀.duration) u₀.duration,
        dist ((u₀.toAEEqFun : ℝ → U) t) ((u₁.toAEEqFun : ℝ → U) t) := by
    have hae_r : ∀ᵐ t ∂volume.restrict (Set.Ico (u₀.duration : ℝ) d),
        dist ((w.toAEEqFun : ℝ → U) t) ((u₁.toAEEqFun : ℝ → U) t) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ico]; filter_upwards [hae_w] with t ht hm
      rw [ht ⟨(NNReal.coe_nonneg _).trans hm.1, hm.2⟩,
        geodesicPathLeFun_of_notMem fun h ↦ not_lt.2 hm.1 (Set.mem_Ico.1 h).2, dist_self]
    have hae_l1 : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) ((s : ℝ) * u₀.duration)),
        dist ((w.toAEEqFun : ℝ → U) t) ((u₁.toAEEqFun : ℝ → U) t) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ico]; filter_upwards [hae_w] with t ht hm
      rw [ht ⟨hm.1, hm.2.trans_le (hsT.trans hTdR)⟩,
        geodesicPathLeFun_of_notMem fun h ↦ not_lt.2 (Set.mem_Ico.1 h).1 hm.2, dist_self]
    have hae_l2 : ∀ᵐ t ∂volume.restrict (Set.Ico ((s : ℝ) * u₀.duration) u₀.duration),
        dist ((w.toAEEqFun : ℝ → U) t) ((u₁.toAEEqFun : ℝ → U) t) =
          dist ((u₀.toAEEqFun : ℝ → U) t) ((u₁.toAEEqFun : ℝ → U) t) := by
      rw [ae_restrict_iff' measurableSet_Ico]; filter_upwards [hae_w] with t ht hm
      rw [ht ⟨hs0.trans hm.1, hm.2.trans_le hTdR⟩, geodesicPathLeFun_of_mem hm]
    rw [setIntegral_split_Ico (NNReal.coe_nonneg u₀.duration) hTdR
        (integrableOn_dist_toAEEqFun w u₁ le_rfl (hTdR.trans_eq hmin1R))
        (integrableOn_dist_toAEEqFun w u₁ (NNReal.coe_nonneg u₀.duration) hmin1R.le),
      setIntegral_split_Ico hs0 hsT
        (integrableOn_dist_toAEEqFun w u₁ le_rfl ((hsT.trans hTdR).trans_eq hmin1R))
        (integrableOn_dist_toAEEqFun w u₁ hs0 (hTdR.trans_eq hmin1R)),
      integral_congr_ae hae_l1, integral_congr_ae hae_l2, integral_congr_ae hae_r,
      integral_zero, integral_zero, zero_add, add_zero]
  have hint_sum := (setIntegral_split_Ico hs0 hsT
    (integrableOn_dist_toAEEqFun u₀ u₁ le_rfl (hsT.trans_eq hmin01R))
    (integrableOn_dist_toAEEqFun u₀ u₁ hs0 hmin01R.le)).symm
  have hdur_id : |(d : ℝ) - u₀.duration| + |(d : ℝ) - u₁.duration| =
      |(u₀.duration : ℝ) - u₁.duration| := by
    rw [abs_of_nonneg (sub_nonneg.2 hTdR), abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hdT)),
      abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hle))]; ring
  have hdur0 : |(w.duration : ℝ) - u₀.duration| = |(d : ℝ) - u₀.duration| := by rw [hwd]
  have hdur1 : |(w.duration : ℝ) - u₁.duration| = |(d : ℝ) - u₁.duration| := by rw [hwd]
  rw [dist_eq w u₀, dist_eq w u₁, dist_eq u₀ u₁, hmin0, hmin1, min_eq_left hle, hdur0, hdur1,
    hint_w0, hint_w1]
  linear_combination hint_sum + durationWeight U * hdur_id

private def symmI : C(I, I) where
  toFun s := ⟨1 - s.1, Set.mem_Icc.2 ⟨sub_nonneg.2 s.2.2, sub_le_self _ s.2.1⟩⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

private lemma symmI_zero : symmI 0 = 1 := by ext; simp [symmI]
private lemma symmI_one : symmI 1 = 0 := by ext; simp [symmI]

/-- Explicit piecewise measurable geodesic path between `u₀, u₁ : MeasurableSignal U`
(`prop:UUMpclpc`). -/
noncomputable def geodesicPath (u₀ u₁ : MeasurableSignal U) : C(I, MeasurableSignal U) :=
  if h : u₀.duration ≤ u₁.duration then geodesicPathLe u₀ u₁ h
  else (geodesicPathLe u₁ u₀ (le_of_lt (lt_of_not_ge h))).comp symmI

@[simp] theorem geodesicPath_zero (u₀ u₁ : MeasurableSignal U) :
    geodesicPath u₀ u₁ 0 = u₀ := by
  dsimp only [geodesicPath]; split_ifs with h
  · exact geodesicPathLe_zero u₀ u₁ h
  · change geodesicPathLe u₁ u₀ (le_of_lt (lt_of_not_ge h)) (symmI 0) = u₀
    rw [symmI_zero]; exact geodesicPathLe_one u₁ u₀ _

@[simp] theorem geodesicPath_one (u₀ u₁ : MeasurableSignal U) :
    geodesicPath u₀ u₁ 1 = u₁ := by
  dsimp only [geodesicPath]; split_ifs with h
  · exact geodesicPathLe_one u₀ u₁ h
  · change geodesicPathLe u₁ u₀ (le_of_lt (lt_of_not_ge h)) (symmI 1) = u₁
    rw [symmI_one]; exact geodesicPathLe_zero u₁ u₀ _

/-- Every point on `geodesicPath u₀ u₁` lies on a metric geodesic between `u₀` and `u₁`
(`prop:UUMpclpc`). -/
theorem geodesicPath_dist_add (u₀ u₁ : MeasurableSignal U) (s : I) :
    dist (geodesicPath u₀ u₁ s) u₀ + dist (geodesicPath u₀ u₁ s) u₁ = dist u₀ u₁ := by
  dsimp only [geodesicPath]; split_ifs with h
  · exact geodesicPathLe_dist_add u₀ u₁ h s
  · rw [add_comm, dist_comm u₀ u₁]
    exact geodesicPathLe_dist_add u₁ u₀ (le_of_lt (lt_of_not_ge h)) (symmI s)

/-- Every geodesic segment starting at `u₀` and ending in `Metric.ball u₀ r` stays in
`Metric.ball u₀ r`. -/
theorem geodesicPath_mem_ball {u₀ u₁ : MeasurableSignal U} {r : ℝ}
    (h : u₁ ∈ Metric.ball u₀ r) (s : I) : geodesicPath u₀ u₁ s ∈ Metric.ball u₀ r := by
  rw [Metric.mem_ball] at h ⊢
  have hle : dist (geodesicPath u₀ u₁ s) u₀ ≤ dist u₀ u₁ := by
    linarith [geodesicPath_dist_add u₀ u₁ s, dist_nonneg (x := geodesicPath u₀ u₁ s) (y := u₁)]
  exact hle.trans_lt (dist_comm u₁ u₀ ▸ h)

/-- Every nonempty open metric ball in `MeasurableSignal U` is path-connected
(`prop:UUMpclpc`). -/
theorem isPathConnected_ball (u₀ : MeasurableSignal U) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball u₀ r) :=
  ⟨u₀, Metric.mem_ball_self hr, fun u₁ hu₁ ↦
    ⟨⟨geodesicPath u₀ u₁, geodesicPath_zero u₀ u₁, geodesicPath_one u₀ u₁⟩,
      geodesicPath_mem_ball hu₁⟩⟩

noncomputable instance instPathConnectedSpace [Nonempty U] :
    PathConnectedSpace (MeasurableSignal U) where
  nonempty := ⟨empty⟩
  joined u₀ u₁ := ⟨⟨geodesicPath u₀ u₁, geodesicPath_zero u₀ u₁, geodesicPath_one u₀ u₁⟩⟩

noncomputable instance instLocallyPathConnectedSpace :
    LocallyPathConnectedSpace (MeasurableSignal U) :=
  LocallyPathConnectedSpace.of_bases (fun _ ↦ Metric.nhds_basis_ball) fun u _ hr ↦
    isPathConnected_ball u hr

end

end GeodesicPath

end MeasurableSignal

/-! ### 4. Covering-space lifting corollary for $\mathcal{U}_M$ (`cor:Lift`) -/

section LiftingCorollary

universe u₁ u₂

/-- Specialization of `thm:Lift` (`exists_liftEnvironment_histEquiv`) to $\mathcal{U}_M$, which is
automatically contractible and locally path-connected (`cor:Lift`). -/
theorem cor_lift_measurableSignal {U : Type*} {Y : Type*} [MetricSpace U] [BoundedSpace U]
    [Nonempty U] [MeasurableSpace Y] (E : Environment.{u₁} (MeasurableSignal U) Y)
    {X' : Type u₂} [TopologicalSpace X'] [PolishSpace X'] [MeasurableSpace X'] [BorelSpace X']
    (x'₀ : X') (f : X' → E.X) (hf : IsPointedCoveringMap f x'₀ E.x₀) :
    ∃ (h' : X' → Y) (hh' : Measurable h') (p' : InitPathAction (MeasurableSignal U) X' x'₀),
      HistEquiv E (Environment.ofStructure x'₀ ⟨h', hh', p'⟩) :=
  exists_liftEnvironment_histEquiv E x'₀ f hf

/-- $\mathcal{I}$-equivalence variant of `cor_lift_measurableSignal` (`cor:Lift`). -/
theorem cor_lift_measurableSignal_iEquiv {U : Type*} {Y : Type*} [MetricSpace U]
    [BoundedSpace U] [Nonempty U] [MeasurableSpace Y]
    (E : Environment.{u₁} (MeasurableSignal U) Y) {X' : Type u₂} [TopologicalSpace X']
    [PolishSpace X'] [MeasurableSpace X'] [BorelSpace X'] (x'₀ : X') (f : X' → E.X)
    (hf : IsPointedCoveringMap f x'₀ E.x₀) :
    ∃ (h' : X' → Y) (hh' : Measurable h') (p' : InitPathAction (MeasurableSignal U) X' x'₀),
      IEquiv E (Environment.ofStructure x'₀ ⟨h', hh', p'⟩) := by
  obtain ⟨h', hh', p', hHist⟩ := cor_lift_measurableSignal E x'₀ f hf
  exact ⟨h', hh', p', (equivEquiv _ _).2 hHist⟩

end LiftingCorollary

/-! ### 5. Circle vs. line covering example (`ex:CircleAdvanced`) -/

section CircleExample

/-- Binary control space $U = \{-1, 1\} \subset \mathbb{R}$ (`ex:CircleAdvanced`). -/
@[ext]
structure TwoSignControl where
  /-- Underlying real control velocity in `{-1, 1}`. -/
  val : ℝ
  /-- Membership in `{-1, 1}`. -/
  eq_neg_one_or_one : val = -1 ∨ val = 1

namespace TwoSignControl

/-- The control value `-1`. -/
def negOne : TwoSignControl := ⟨-1, Or.inl rfl⟩

/-- The control value `1`. -/
def one : TwoSignControl := ⟨1, Or.inr rfl⟩

instance instNonempty : Nonempty TwoSignControl := ⟨one⟩

instance instMetricSpace : MetricSpace TwoSignControl :=
  MetricSpace.induced TwoSignControl.val (fun _ _ h ↦ TwoSignControl.ext h) inferInstance

@[simp] theorem dist_eq (x y : TwoSignControl) : dist x y = |x.val - y.val| :=
  Real.dist_eq x.val y.val

@[simp] theorem abs_val (x : TwoSignControl) : |x.val| = 1 := by
  rcases x.eq_neg_one_or_one with h | h <;> simp [h]

theorem dist_le_two (x y : TwoSignControl) : dist x y ≤ 2 := by
  rw [dist_eq]
  rcases x.eq_neg_one_or_one with hx | hx <;>
    rcases y.eq_neg_one_or_one with hy | hy <;> simp [hx, hy] <;> norm_num

instance instBoundedSpace : BoundedSpace TwoSignControl where
  bounded_univ := Metric.isBounded_iff.2 ⟨2, fun x _ y _ ↦ dist_le_two x y⟩

theorem diam_le_two : Metric.diam (Set.univ : Set TwoSignControl) ≤ 2 :=
  Metric.diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ dist_le_two x y

@[simp] theorem durationWeight_eq_one : MeasurableSignal.durationWeight TwoSignControl = 1 :=
  MeasurableSignal.durationWeight_eq_one_of_diam_le_two diam_le_two

instance instPolishSpace : PolishSpace TwoSignControl := by
  have hr : Set.range TwoSignControl.val = ({(-1 : ℝ), 1} : Set ℝ) := by
    ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.eq_neg_one_or_one,
      by rintro (rfl | rfl); exacts [⟨negOne, rfl⟩, ⟨one, rfl⟩]⟩
  exact ({ toIsEmbedding := Isometry.isEmbedding (Isometry.of_dist_eq fun _ _ ↦ rfl)
           isClosed_range := hr ▸ (Set.toFinite _).isClosed } :
    Topology.IsClosedEmbedding TwoSignControl.val).polishSpace

end TwoSignControl

private lemma integrableOn_twoSignControl (u : MeasurableSignal TwoSignControl) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ u.duration) :
    IntegrableOn (fun t ↦ ((u.toAEEqFun : ℝ → TwoSignControl) t).val)
      (Set.Ico a b) volume := by
  rcases le_or_gt b a with hba | _
  · simp [Set.Ico_eq_empty_of_le hba]
  · refine (integrableOn_const (C := (1 : ℝ)) measure_Ico_lt_top.ne).mono' ?_ ?_
    · exact continuous_induced_dom.comp_aestronglyMeasurable
        (u.toAEEqFun.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Set.Ico_subset_Ico ha hb) le_rfl))
    · exact Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs, TwoSignControl.abs_val]

/-- Accumulated angular displacement $\theta(\bar u) = \int_0^{|\bar u|} \bar u(t)\,dt$
(`ex:CircleAdvanced`). -/
noncomputable def circleActionIntegral (u : MeasurableSignal TwoSignControl) : ℝ :=
  ∫ t in Set.Ico (0 : ℝ) u.duration, ((u.toAEEqFun : ℝ → TwoSignControl) t).val

@[simp] theorem circleActionIntegral_empty :
    circleActionIntegral MeasurableSignal.empty = 0 := by simp [circleActionIntegral]

/-- $\theta : \mathcal{U}_M \to \mathbb{R}$ is $1$-Lipschitz. -/
theorem lipschitzWith_circleActionIntegral :
    LipschitzWith 1 circleActionIntegral := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hle_case : ∀ a b : MeasurableSignal TwoSignControl, a.duration ≤ b.duration →
      |circleActionIntegral a - circleActionIntegral b| ≤ dist a b := by
    intro a b hab
    have habR : (a.duration : ℝ) ≤ b.duration := NNReal.coe_le_coe.2 hab
    have hb1 := integrableOn_twoSignControl b le_rfl habR
    have hsplit := setIntegral_split_Ico (NNReal.coe_nonneg a.duration) habR hb1
      (integrableOn_twoSignControl b (NNReal.coe_nonneg a.duration) le_rfl)
    have hdiff : circleActionIntegral a - circleActionIntegral b =
        (∫ t in Set.Ico (0 : ℝ) a.duration,
          (((a.toAEEqFun : ℝ → TwoSignControl) t).val -
            ((b.toAEEqFun : ℝ → TwoSignControl) t).val)) -
        ∫ t in Set.Ico (a.duration : ℝ) b.duration,
          ((b.toAEEqFun : ℝ → TwoSignControl) t).val := by
      rw [circleActionIntegral, circleActionIntegral, hsplit, sub_add_eq_sub_sub,
        integral_sub (integrableOn_twoSignControl a le_rfl le_rfl) hb1]
    have hnorm1 : ‖∫ t in Set.Ico (0 : ℝ) a.duration,
          (((a.toAEEqFun : ℝ → TwoSignControl) t).val -
            ((b.toAEEqFun : ℝ → TwoSignControl) t).val)‖ ≤
        ∫ t in Set.Ico (0 : ℝ) ((min a.duration b.duration : ℝ≥0) : ℝ),
          dist ((a.toAEEqFun : ℝ → TwoSignControl) t)
            ((b.toAEEqFun : ℝ → TwoSignControl) t) := by
      rw [min_eq_left hab]
      exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
        (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [Real.norm_eq_abs, TwoSignControl.dist_eq]))
    have hnorm2 : ‖∫ t in Set.Ico (a.duration : ℝ) b.duration,
          ((b.toAEEqFun : ℝ → TwoSignControl) t).val‖ ≤ |(a.duration : ℝ) - b.duration| := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [show (∫ t in Set.Ico (a.duration : ℝ) b.duration,
            ‖((b.toAEEqFun : ℝ → TwoSignControl) t).val‖) =
          ∫ _ in Set.Ico (a.duration : ℝ) b.duration, (1 : ℝ) from
          integral_congr_ae (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [Real.norm_eq_abs, TwoSignControl.abs_val]),
        setIntegral_const, Real.volume_real_Ico_of_le habR, smul_eq_mul, mul_one,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 habR)]
    rw [← Real.norm_eq_abs, hdiff, MeasurableSignal.dist_eq, TwoSignControl.durationWeight_eq_one,
      one_mul]
    exact (norm_sub_le _ _).trans (add_le_add hnorm1 hnorm2)
  rcases le_total u₁.duration u₂.duration with h | h
  · exact hle_case u₁ u₂ h
  · rw [abs_sub_comm, dist_comm]; exact hle_case u₂ u₁ h

@[fun_prop] theorem continuous_circleActionIntegral : Continuous circleActionIntegral :=
  lipschitzWith_circleActionIntegral.continuous

/-- Circle initialized path action $p(\bar u) = e^{i\theta(\bar u)}$ (`ex:CircleAdvanced`). -/
@[expose] noncomputable def circleAction :
    InitPathAction (MeasurableSignal TwoSignControl) Circle 1 where
  toFun u := Circle.exp (circleActionIntegral u)
  continuous_toFun := Circle.exp.continuous.comp continuous_circleActionIntegral
  map_empty := by
    rw [MeasurableSignal.controlSpace_empty_eq, circleActionIntegral_empty, Circle.exp_zero]

@[simp] theorem circleAction_apply (u : MeasurableSignal TwoSignControl) :
    circleAction u = Circle.exp (circleActionIntegral u) := rfl

/-- Line initialized path action $p'(\bar u) = \theta(\bar u)$ (`ex:CircleAdvanced`). -/
@[expose] noncomputable def lineAction :
    InitPathAction (MeasurableSignal TwoSignControl) ℝ 0 where
  toFun := circleActionIntegral
  continuous_toFun := continuous_circleActionIntegral
  map_empty := by rw [MeasurableSignal.controlSpace_empty_eq, circleActionIntegral_empty]

@[simp] theorem lineAction_apply (u : MeasurableSignal TwoSignControl) :
    lineAction u = circleActionIntegral u := rfl

/-- The exponential map $t \mapsto e^{it}$ is a pointed covering map
$(\mathbb{R}, 0) \to (S^1, 1)$ (`ex:CircleAdvanced`). -/
theorem isPointedCoveringMap_circleExp : IsPointedCoveringMap ⇑Circle.exp (0 : ℝ) (1 : Circle) :=
  IsPointedCoveringMap.mk Circle.isCoveringMap_exp Circle.exp_zero

/-- `Circle` is a Polish space (closed unit sphere in $\mathbb{C}$). -/
theorem polishSpace_circle : PolishSpace Circle := by
  have hr : Set.range (fun z : Circle ↦ (z : ℂ)) = Metric.sphere (0 : ℂ) 1 := by
    ext z; simp only [Set.mem_range, Metric.mem_sphere, dist_zero_right]
    exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.norm_coe, fun hz ↦ ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  exact ({ toIsEmbedding := Isometry.isEmbedding (Isometry.of_dist_eq fun _ _ ↦ rfl)
           isClosed_range := hr ▸ Metric.isClosed_sphere } :
    Topology.IsClosedEmbedding (fun z : Circle ↦ (z : ℂ))).polishSpace

/-- Circle environment $E = (S^1, 1, h, p)$ (`ex:CircleAdvanced`). -/
@[expose] noncomputable def circleEnv {Y : Type*} [MeasurableSpace Y]
    (h : Circle → Y) (hh : Measurable h) : Environment (MeasurableSignal TwoSignControl) Y where
  X := Circle; instPolish := polishSpace_circle; x₀ := 1
  h := h; measurable_h := hh; p := circleAction

/-- Lifted line environment $E' = (\mathbb{R}, 0, h \circ \exp, p')$ (`ex:CircleAdvanced`). -/
@[expose] noncomputable def lineEnv {Y : Type*} [MeasurableSpace Y]
    (h : Circle → Y) (hh : Measurable h) : Environment (MeasurableSignal TwoSignControl) Y where
  X := ℝ; x₀ := 0; h := h ∘ Circle.exp
  measurable_h := hh.comp Circle.exp.continuous.measurable; p := lineAction

theorem circleEnv_X {Y : Type*} [MeasurableSpace Y] (h : Circle → Y) (hh : Measurable h) :
    (circleEnv h hh).X = Circle := rfl
theorem circleEnv_x₀ {Y : Type*} [MeasurableSpace Y] (h : Circle → Y) (hh : Measurable h) :
    (circleEnv h hh).x₀ = (1 : Circle) := rfl
theorem circleEnv_h {Y : Type*} [MeasurableSpace Y] (h : Circle → Y) (hh : Measurable h) :
    (circleEnv h hh).h = h := rfl
theorem circleEnv_p {Y : Type*} [MeasurableSpace Y] (h : Circle → Y) (hh : Measurable h) :
    (circleEnv h hh).p = circleAction := rfl

theorem lineEnv_X {Y : Type*} [MeasurableSpace Y] (h : Circle → Y) (hh : Measurable h) :
    (lineEnv h hh).X = ℝ := rfl
theorem lineEnv_x₀ {Y : Type*} [MeasurableSpace Y] (h : Circle → Y) (hh : Measurable h) :
    (lineEnv h hh).x₀ = (0 : ℝ) := rfl
theorem lineEnv_h {Y : Type*} [MeasurableSpace Y] (h : Circle → Y) (hh : Measurable h) :
    (lineEnv h hh).h = h ∘ Circle.exp := rfl
theorem lineEnv_p {Y : Type*} [MeasurableSpace Y] (h : Circle → Y) (hh : Measurable h) :
    (lineEnv h hh).p = lineAction := rfl

/-- Commutativity of the covering lift diagram `Circle.exp ∘ lineAction = circleAction`
(`eq:Commutative1`). -/
theorem circleExp_comp_lineAction : ⇑Circle.exp ∘ lineAction = circleAction := rfl

/-- `lineAction` coincides with the unique canonical covering lift of `circleEnv h hh`
(`ex:CircleAdvanced`). -/
theorem lineAction_eq_liftInitPathAction {Y : Type*} [MeasurableSpace Y]
    (h : Circle → Y) (hh : Measurable h) :
    lineAction = liftInitPathAction (circleEnv h hh) (0 : ℝ) ⇑Circle.exp
      isPointedCoveringMap_circleExp :=
  liftInitPathAction_unique (circleEnv h hh) (0 : ℝ) ⇑Circle.exp
    isPointedCoveringMap_circleExp lineAction fun _ ↦ rfl

/-- Pointed exponential covering map as an environment homomorphism
`lineEnv h hh → circleEnv h hh` (`ex:CircleAdvanced`). -/
noncomputable def circleEnv_homomorphism {Y : Type*} [MeasurableSpace Y]
    (h : Circle → Y) (hh : Measurable h) :
    EnvHomomorphism (lineEnv h hh) (circleEnv h hh) where
  toFun := Circle.exp; continuous_toFun := Circle.exp.continuous
  map_init := Circle.exp_zero; map_act _ := rfl; map_sensor _ := rfl

/-- Circle and line environments are historically equivalent (`ex:CircleAdvanced`). -/
theorem circleEnv_histEquiv {Y : Type*} [MeasurableSpace Y] (h : Circle → Y) (hh : Measurable h) :
    HistEquiv (circleEnv h hh) (lineEnv h hh) := (circleEnv_homomorphism h hh).histEquiv

/-- Circle and line environments are $\mathcal{I}$-equivalent (`ex:CircleAdvanced`). -/
theorem circleEnv_iEquiv {Y : Type*} [MeasurableSpace Y] (h : Circle → Y) (hh : Measurable h) :
    IEquiv (circleEnv h hh) (lineEnv h hh) := (circleEnv_homomorphism h hh).iEquiv

/-- Continuous sensor version of `circleEnv_histEquiv` for Polish Borel observation spaces
(`ex:CircleAdvanced`). -/
theorem circleEnv_histEquiv_of_continuous {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (h : Circle → Y) (hc : Continuous h) :
    HistEquiv (circleEnv h hc.measurable) (lineEnv h hc.measurable) :=
  circleEnv_histEquiv h hc.measurable

/-- Continuous sensor version of `circleEnv_iEquiv` for Borel observation spaces
(`ex:CircleAdvanced`). -/
theorem circleEnv_iEquiv_of_continuous {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (h : Circle → Y) (hc : Continuous h) :
    IEquiv (circleEnv h hc.measurable) (lineEnv h hc.measurable) :=
  circleEnv_iEquiv h hc.measurable

end CircleExample

end Papers.arxiv_2402_18323
