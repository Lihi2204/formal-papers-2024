module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. R. Olimov, U. A. Rozikov, "Dynamical
   systems of an infinite-dimensional non-linear operator", arXiv:2402.15479,
   https://arxiv.org/abs/2402.15479v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoint.MonotoneMap.DancerHess
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder
public import Papers.arxiv_2402_15479.DiagDynamics
public import Papers.arxiv_2402_15479.FixedPoints
public import Papers.arxiv_2402_15479.OffDiagDynamics

import Mathlib.Order.Zorn

/-!
# Limit Points, Monotone Order Intervals, and South-East Comparison

Formalization of the first half of Section 3.4.4 (`arXiv:2402.15479v1`, lines 899–996) of
U. R. Olimov and U. A. Rozikov, *Dynamical systems of an infinite-dimensional non-linear operator*,
proved under standard Lean axioms (the nullcline characterization and basin classification in lines
1007–1542 continue in `Papers.arxiv-2402.15479.BasinClassification`):

- Relative stability (`IsRelativelyStableFixedPt`, `IsRelativelyAsymptoticallyStableFixedPt`),
  the Kulenović–Merino order-interval theorem (`theorem4_part1`–`theorem4_part4` and planar
  South-East specializations), and the Dancer–Hess basin trichotomy
  (`proposition4_orthant`, `proposition4_southEast`).
- South-East monotonicity of $W$ (`opWSym_sub_factor`, `lemma8_isCompetitiveOn`,
  `lemma8_strictSouthEast`, Lemma 8 `\label{se}`) and South-East/North-East cone comparison
  around fixed points (`opWSym_sub_fixedPt_factor`, `proposition5_part1`–`proposition5_part4c'`,
  Proposition 5 `\label{hamma}`).
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function PaperLib

/-! ### Relative Stability and Kulenović–Merino Order-Interval Theorem -/

section RelativeStabilityAndTheorem4

/-- A fixed point `xBar ∈ R'` of `T : X → X` is stable relative to `R'` if it is Lyapunov-stable
for the restriction of `T` to `R'` (Section 3.4.4, lines 907–908). -/
@[expose] def IsRelativelyStableFixedPt {X : Type*} [TopologicalSpace X]
    (T : X → X) (R' : Set X) (xBar : X) : Prop :=
  xBar ∈ R' ∧ IsFixedPt T xBar ∧
    ∀ U ∈ nhds xBar, ∃ V ∈ nhds xBar, ∀ x ∈ R' ∩ V, ∀ n : ℕ, T^[n] x ∈ U

theorem isRelativelyStableFixedPt_def {X : Type*} [TopologicalSpace X]
    (T : X → X) (R' : Set X) (xBar : X) :
    IsRelativelyStableFixedPt T R' xBar =
      (xBar ∈ R' ∧ IsFixedPt T xBar ∧
        ∀ U ∈ nhds xBar, ∃ V ∈ nhds xBar, ∀ x ∈ R' ∩ V, ∀ n : ℕ, T^[n] x ∈ U) :=
  rfl

@[simp]
theorem isRelativelyStableFixedPt_iff {X : Type*} [TopologicalSpace X]
    {T : X → X} {R' : Set X} {xBar : X} :
    IsRelativelyStableFixedPt T R' xBar ↔
      xBar ∈ R' ∧ IsFixedPt T xBar ∧
        ∀ U ∈ nhds xBar, ∃ V ∈ nhds xBar, ∀ x ∈ R' ∩ V, ∀ n : ℕ, T^[n] x ∈ U :=
  Iff.rfl

/-- A fixed point `xBar ∈ R'` of `T : X → X` is asymptotically stable relative to `R'` if it is
relatively stable and attracts all points in `R' ∩ W` for some neighborhood `W` of `xBar`
(Section 3.4.4, lines 907–908). -/
@[expose] def IsRelativelyAsymptoticallyStableFixedPt {X : Type*} [TopologicalSpace X]
    (T : X → X) (R' : Set X) (xBar : X) : Prop :=
  IsRelativelyStableFixedPt T R' xBar ∧
    ∃ W ∈ nhds xBar, ∀ x ∈ R' ∩ W, Tendsto (fun n ↦ T^[n] x) atTop (nhds xBar)

theorem isRelativelyAsymptoticallyStableFixedPt_def {X : Type*} [TopologicalSpace X]
    (T : X → X) (R' : Set X) (xBar : X) :
    IsRelativelyAsymptoticallyStableFixedPt T R' xBar =
      (IsRelativelyStableFixedPt T R' xBar ∧
        ∃ W ∈ nhds xBar, ∀ x ∈ R' ∩ W, Tendsto (fun n ↦ T^[n] x) atTop (nhds xBar)) :=
  rfl

@[simp]
theorem isRelativelyAsymptoticallyStableFixedPt_iff {X : Type*} [TopologicalSpace X]
    {T : X → X} {R' : Set X} {xBar : X} :
    IsRelativelyAsymptoticallyStableFixedPt T R' xBar ↔
      IsRelativelyStableFixedPt T R' xBar ∧
        ∃ W ∈ nhds xBar, ∀ x ∈ R' ∩ W, Tendsto (fun n ↦ T^[n] x) atTop (nhds xBar) :=
  Iff.rfl

private def orthantFlipHomeomorph {n : ℕ} (σ : Fin n → Bool) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun v i := Dynamics.orthantSign (σ i) * v i
  invFun v i := Dynamics.orthantSign (σ i) * v i
  left_inv v := by
    ext i
    simp [← mul_assoc, Dynamics.orthantSign_mul_self]
  right_inv v := by
    ext i
    simp [← mul_assoc, Dynamics.orthantSign_mul_self]
  continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private lemma orthantFlipHomeomorph_apply {n : ℕ} (σ : Fin n → Bool)
    (v : Fin n → ℝ) (i : Fin n) :
    orthantFlipHomeomorph σ v i = Dynamics.orthantSign (σ i) * v i :=
  rfl

private lemma orthantFlipHomeomorph_involutive {n : ℕ} (σ : Fin n → Bool) (v : Fin n → ℝ) :
    orthantFlipHomeomorph σ (orthantFlipHomeomorph σ v) = v :=
  (orthantFlipHomeomorph σ).left_inv v

private lemma orthantLE_iff_flip_le {n : ℕ} {σ : Fin n → Bool} {x y : Fin n → ℝ} :
    Dynamics.OrthantLE σ x y ↔ orthantFlipHomeomorph σ x ≤ orthantFlipHomeomorph σ y := by
  simp only [Dynamics.orthantLE_iff, Pi.le_def, orthantFlipHomeomorph_apply]

private lemma orthantStrongLT_iff_flip_lt {n : ℕ} {σ : Fin n → Bool} {x y : Fin n → ℝ} :
    Dynamics.OrthantStrongLT σ x y ↔
      ∀ i, orthantFlipHomeomorph σ x i < orthantFlipHomeomorph σ y i := by
  simp only [Dynamics.orthantStrongLT_iff, orthantFlipHomeomorph_apply]

private lemma mem_orthantInterval_iff_flip_mem_Icc {n : ℕ} {σ : Fin n → Bool}
    {a b x : Fin n → ℝ} :
    x ∈ Dynamics.orthantInterval σ a b ↔
      orthantFlipHomeomorph σ x ∈
        Set.Icc (orthantFlipHomeomorph σ a) (orthantFlipHomeomorph σ b) := by
  simp only [Dynamics.mem_orthantInterval_iff, Set.mem_Icc, orthantLE_iff_flip_le]

private lemma isFixedPt_of_tendsto_Icc {n : ℕ} {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Set.Icc a b)) {x p : Fin n → ℝ}
    (hmem : ∀ k, T^[k] x ∈ Set.Icc a b) (hp : p ∈ Set.Icc a b)
    (htend : Tendsto (fun k ↦ T^[k] x) atTop (nhds p)) :
    IsFixedPt T p := by
  have hwithin : Tendsto (fun k ↦ T^[k] x) atTop (nhdsWithin p (Set.Icc a b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hmem)
  have hT : Tendsto (fun k ↦ T (T^[k] x)) atTop (nhds (T p)) := (hcont p hp).tendsto.comp hwithin
  have hshift : Tendsto (fun k ↦ T (T^[k] x)) atTop (nhds p) := by
    simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr htend
  exact tendsto_nhds_unique hT hshift

private lemma continuousAt_iterate_within_Icc {n : ℕ} {a b p : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Set.Icc a b))
    (hmaps : MapsTo T (Set.Icc a b) (Set.Icc a b)) (hp : p ∈ Set.Icc a b)
    (_hfix : IsFixedPt T p) (k : ℕ) :
    ContinuousWithinAt (T^[k]) (Set.Icc a b) p := by
  induction k with
  | zero => exact continuousWithinAt_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (hcont (T^[k] p) (hmaps.iterate k hp)).comp ih fun x hx ↦ hmaps.iterate k hx

private lemma monotoneOn_iterate_Icc {n : ℕ} {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hmaps : MapsTo T (Set.Icc a b) (Set.Icc a b))
    (hmono : MonotoneOn T (Set.Icc a b)) (k : ℕ) :
    MonotoneOn (T^[k]) (Set.Icc a b) := by
  induction k with
  | zero => intro x _ y _ hxy; exact hxy
  | succ k ih =>
    intro x hx y hy hxy
    simp only [Function.iterate_succ_apply']
    exact hmono (hmaps.iterate k hx) (hmaps.iterate k hy) (ih hx hy hxy)

private lemma isRelativelyStableFixedPt_Icc_of_traps {n : ℕ} {a b p : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Set.Icc a b))
    (hmaps : MapsTo T (Set.Icc a b) (Set.Icc a b)) (hp : p ∈ Set.Icc a b) (hfix : IsFixedPt T p)
    (htrap : ∀ ε > 0, ∃ (K : ℕ) (z w : ℕ → Fin n → ℝ),
      (∀ k ≥ K, dist (z k) p < ε) ∧ (∀ k ≥ K, dist (w k) p < ε) ∧
      ∃ V ∈ nhds p, ∀ x ∈ Set.Icc a b ∩ V, ∀ k ≥ K, z k ≤ T^[k] x ∧ T^[k] x ≤ w k) :
    IsRelativelyStableFixedPt T (Set.Icc a b) p := by
  refine ⟨hp, hfix, fun U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
  obtain ⟨K, z, w, hz_dist, hw_dist, V₀, hV₀, htrap_V₀⟩ := htrap (ε / 2) (half_pos hε)
  have hfin : ∀ j : {j // j ∈ Finset.range K},
      ∃ Vj ∈ nhds p, ∀ x ∈ Set.Icc a b ∩ Vj, T^[j.1] x ∈ Metric.ball p ε := by
    rintro ⟨j, _⟩
    have hc := continuousAt_iterate_within_Icc hcont hmaps hp hfix j
    have hpre : (T^[j]) ⁻¹' Metric.ball p ε ∈ nhdsWithin p (Set.Icc a b) :=
      hc (by rw [hfix.iterate j]; exact Metric.ball_mem_nhds p hε)
    rw [mem_nhdsWithin] at hpre
    obtain ⟨Oj, hOj_open, hpOj, hOj_sub⟩ := hpre
    exact ⟨Oj, hOj_open.mem_nhds hpOj, fun x hx ↦ hOj_sub ⟨hx.2, hx.1⟩⟩
  choose Vj hVj_nhds hVj_mem using hfin
  let V : Set (Fin n → ℝ) := V₀ ∩ ⋂ j : {j // j ∈ Finset.range K}, Vj j
  have hV_nhds : V ∈ nhds p :=
    Filter.inter_mem hV₀ (Filter.iInter_mem.mpr hVj_nhds)
  refine ⟨V, hV_nhds, fun x hx k ↦ hball ?_⟩
  by_cases hk : k < K
  · have hx_mem : x ∈ Set.Icc a b ∩ Vj ⟨k, Finset.mem_range.mpr hk⟩ :=
      ⟨hx.1, Set.mem_iInter.mp hx.2.2 _⟩
    exact hVj_mem ⟨k, Finset.mem_range.mpr hk⟩ x hx_mem
  · push Not at hk
    obtain ⟨hzk, hwk⟩ := htrap_V₀ x ⟨hx.1, hx.2.1⟩ k hk
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, abs_lt]
    have hzi := abs_lt.mp ((dist_le_pi_dist (z k) p i).trans_lt (hz_dist k hk))
    have hwi := abs_lt.mp ((dist_le_pi_dist (w k) p i).trans_lt (hw_dist k hk))
    exact ⟨by linarith [hzk i], by linarith [hwk i]⟩

private lemma exists_lower_trap_of_sub {n : ℕ} {a b p z : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hmaps : MapsTo T (Set.Icc a b) (Set.Icc a b))
    (hmono : MonotoneOn T (Set.Icc a b)) (hp : p ∈ Set.Icc a b)
    (hz_mem : z ∈ Set.Icc a p) (hz_le : z ≤ T z) (hz_lt : ∀ i, z i < p i) :
    ∃ V ∈ nhds p, ∀ x ∈ Set.Icc a b ∩ V, ∀ k : ℕ, z ≤ T^[k] x := by
  have hz_Icc : z ∈ Set.Icc a b := ⟨hz_mem.1, hz_mem.2.trans hp.2⟩
  have hmono_iter := monotoneOn_iterate_Icc hmaps hmono
  have hz_sub : ∀ k : ℕ, z ≤ T^[k] z := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact ih.trans (by
        simpa only [Function.iterate_succ_apply] using hmono_iter k hz_Icc (hmaps hz_Icc) hz_le)
  let V : Set (Fin n → ℝ) := ⋂ i : Fin n, {x | z i < x i}
  have hV_open : IsOpen V :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  refine ⟨V, hV_open.mem_nhds (Set.mem_iInter.mpr hz_lt), fun x ⟨hx_Icc, hx_V⟩ k ↦ ?_⟩
  exact (hz_sub k).trans (hmono_iter k hz_Icc hx_Icc fun i ↦ (Set.mem_iInter.mp hx_V i).le)

private lemma exists_upper_trap_of_sup {n : ℕ} {a b p w : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hmaps : MapsTo T (Set.Icc a b) (Set.Icc a b))
    (hmono : MonotoneOn T (Set.Icc a b)) (hp : p ∈ Set.Icc a b)
    (hw_mem : w ∈ Set.Icc p b) (hw_ge : T w ≤ w) (hw_gt : ∀ i, p i < w i) :
    ∃ V ∈ nhds p, ∀ x ∈ Set.Icc a b ∩ V, ∀ k : ℕ, T^[k] x ≤ w := by
  have hw_Icc : w ∈ Set.Icc a b := ⟨hp.1.trans hw_mem.1, hw_mem.2⟩
  have hmono_iter := monotoneOn_iterate_Icc hmaps hmono
  have hw_sup : ∀ k : ℕ, T^[k] w ≤ w := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hstep : T^[k + 1] w ≤ T^[k] w := by
        simpa only [Function.iterate_succ_apply] using hmono_iter k (hmaps hw_Icc) hw_Icc hw_ge
      exact hstep.trans ih
  let V : Set (Fin n → ℝ) := ⋂ i : Fin n, {x | x i < w i}
  have hV_open : IsOpen V :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
  refine ⟨V, hV_open.mem_nhds (Set.mem_iInter.mpr hw_gt), fun x ⟨hx_Icc, hx_V⟩ k ↦ ?_⟩
  exact (hmono_iter k hx_Icc hw_Icc fun i ↦ (Set.mem_iInter.mp hx_V i).le).trans (hw_sup k)

private lemma theorem4_monotoneOn_Icc_aux {n : ℕ} {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Set.Icc a b))
    (hmono : MonotoneOn T (Set.Icc a b)) (hab : a ≤ b)
    (ha : a ≤ T a) (hb : T b ≤ b) :
    MapsTo T (Set.Icc a b) (Set.Icc a b) ∧
      (∃ p ∈ Set.Icc a b, IsFixedPt T p) ∧
      ((∀ ⦃x⦄, x ∈ Set.Icc a b → ∀ ⦃y⦄, y ∈ Set.Icc a b → x ≤ y → x ≠ y →
          ∀ i, T x i < T y i) →
        ∃ p ∈ Set.Icc a b, IsRelativelyStableFixedPt T (Set.Icc a b) p) ∧
      ((∃! pStar, pStar ∈ Set.Icc a b ∧ IsFixedPt T pStar) →
        ∃ pStar ∈ Set.Icc a b, IsFixedPt T pStar ∧
          IsRelativelyAsymptoticallyStableFixedPt T (Set.Icc a b) pStar ∧
          ∀ z ∈ Set.Icc a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar)) := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hmaps : MapsTo T (Set.Icc a b) (Set.Icc a b) := fun z hz ↦
    ⟨ha.trans (hmono ha_mem hz hz.1), (hmono hz hb_mem hz.2).trans hb⟩
  have hmono_iter := monotoneOn_iterate_Icc hmaps hmono
  have hu_mem : ∀ k, T^[k] a ∈ Set.Icc a b := fun k ↦ hmaps.iterate k ha_mem
  have hv_mem : ∀ k, T^[k] b ∈ Set.Icc a b := fun k ↦ hmaps.iterate k hb_mem
  have hu_mono : Monotone (fun k ↦ T^[k] a) := monotone_nat_of_le_succ fun k ↦ by
    simpa only [Function.iterate_succ_apply] using hmono_iter k ha_mem (hmaps ha_mem) ha
  have hv_anti : Antitone (fun k ↦ T^[k] b) := antitone_nat_of_succ_le fun k ↦ by
    simpa only [Function.iterate_succ_apply] using hmono_iter k (hmaps hb_mem) hb_mem hb
  let pMin : Fin n → ℝ := fun i ↦ ⨆ k : ℕ, T^[k] a i
  have hu_tend : Tendsto (fun k ↦ T^[k] a) atTop (nhds pMin) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup (fun k m hkm ↦ hu_mono hkm i)
      ⟨b i, by rintro _ ⟨k, rfl⟩; exact (hu_mem k).2 i⟩
  have hpMin_mem : pMin ∈ Set.Icc a b :=
    isClosed_Icc.mem_of_tendsto hu_tend (Eventually.of_forall hu_mem)
  have hpMin_fix : IsFixedPt T pMin := isFixedPt_of_tendsto_Icc hcont hu_mem hpMin_mem hu_tend
  have hpart4 : (∃! pStar, pStar ∈ Set.Icc a b ∧ IsFixedPt T pStar) →
      ∃ pStar ∈ Set.Icc a b, IsFixedPt T pStar ∧
        IsRelativelyAsymptoticallyStableFixedPt T (Set.Icc a b) pStar ∧
        ∀ z ∈ Set.Icc a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar) := by
    rintro ⟨pStar, ⟨hpStar_mem, hpStar_fix⟩, huniq⟩
    have huniq' : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b,
        IsFixedPt T p → IsFixedPt T q → p = q := fun p hp q hq hfp hfq ↦
      (huniq p ⟨hp, hfp⟩).trans (huniq q ⟨hq, hfq⟩).symm
    obtain ⟨zStar, ⟨hzStar_mem, hzStar_fix, hzStar_tend⟩, _⟩ :=
      Dynamics.existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc hab hcont hmaps hmono huniq'
    have hzeq : zStar = pStar := huniq zStar ⟨hzStar_mem, hzStar_fix⟩
    subst hzeq
    have hstab : IsRelativelyStableFixedPt T (Set.Icc a b) zStar := by
      refine isRelativelyStableFixedPt_Icc_of_traps hcont hmaps hzStar_mem hzStar_fix fun ε hε ↦ ?_
      obtain ⟨Ka, hKa⟩ := Metric.tendsto_atTop.mp (hzStar_tend a ha_mem) ε hε
      obtain ⟨Kb, hKb⟩ := Metric.tendsto_atTop.mp (hzStar_tend b hb_mem) ε hε
      let K := max Ka Kb
      refine ⟨K, fun _ ↦ T^[K] a, fun _ ↦ T^[K] b,
        fun _ _ ↦ hKa K (le_max_left _ _), fun _ _ ↦ hKb K (le_max_right _ _),
        Set.univ, Filter.univ_mem, fun x ⟨hx_Icc, _⟩ k hk ↦ ?_⟩
      exact ⟨(hu_mono hk).trans (hmono_iter k ha_mem hx_Icc hx_Icc.1),
        (hmono_iter k hx_Icc hb_mem hx_Icc.2).trans (hv_anti hk)⟩
    exact ⟨zStar, hzStar_mem, hzStar_fix,
      ⟨hstab, Set.univ, Filter.univ_mem, fun z hz ↦ hzStar_tend z hz.1⟩, hzStar_tend⟩
  refine ⟨hmaps, ⟨pMin, hpMin_mem, hpMin_fix⟩, fun hstrong ↦ ?_, hpart4⟩
  let LowStab : (Fin n → ℝ) → Prop := fun r ↦
    r ∈ Set.Icc a b ∧ IsFixedPt T r ∧
      ∀ ε > 0, ∃ (K : ℕ) (z : Fin n → ℝ), dist z r < ε ∧
        ∃ V ∈ nhds r, ∀ x ∈ Set.Icc a b ∩ V, ∀ k ≥ K, z ≤ T^[k] x
  have hpMin_low : LowStab pMin := by
    refine ⟨hpMin_mem, hpMin_fix, fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu_tend ε hε
    exact ⟨K, T^[K] a, hK K le_rfl, Set.univ, Filter.univ_mem,
      fun x ⟨hx_Icc, _⟩ k hk ↦ (hu_mono hk).trans (hmono_iter k ha_mem hx_Icc hx_Icc.1)⟩
  have hzorn : ∃ rStar, Maximal LowStab rStar := by
    suffices h : ∃ rStar, pMin ≤ rStar ∧ Maximal (fun x ↦ x ∈ {r | LowStab r}) rStar by
      obtain ⟨rStar, _, hrStar_max⟩ := h
      exact ⟨rStar, hrStar_max⟩
    refine zorn_le_nonempty₀ {r | LowStab r} (fun C hC hchain y hy ↦ ?_) pMin hpMin_low
    have hC_ne : C.Nonempty := ⟨y, hy⟩
    have : Nonempty C := ⟨⟨y, hy⟩⟩
    let rSup : Fin n → ℝ := fun i ↦ ⨆ r : C, r.1 i
    have hrSup_bdd : ∀ i, BddAbove (range fun r : C ↦ r.1 i) := fun i ↦
      ⟨b i, by rintro _ ⟨⟨r, hr⟩, rfl⟩; exact (hC hr).1.2 i⟩
    have hrSup_mem : rSup ∈ Set.Icc a b := ⟨fun i ↦
      (hC hy).1.1 i |>.trans (le_ciSup (hrSup_bdd i) ⟨y, hy⟩),
      fun i ↦ ciSup_le fun (r : C) ↦ (hC r.2).1.2 i⟩
    have happrox : ∀ ε > 0, ∃ r ∈ C, r ≤ rSup ∧ dist r rSup < ε := by
      intro ε hε
      rcases isEmpty_or_nonempty (Fin n) with hempty | hne
      · refine ⟨y, hy, fun i ↦ False.elim (hempty.false i), ?_⟩
        rw [dist_pi_lt_iff hε]
        intro i
        exact False.elim (hempty.false i)
      · obtain ⟨i₀⟩ := hne
        have hcoord : ∀ i : Fin n, ∃ ri ∈ C, rSup i - ε / 2 < ri i := by
          intro i
          have hlt : rSup i - ε / 2 < ⨆ r : C, r.1 i := sub_lt_self _ (half_pos hε)
          obtain ⟨⟨r, hr⟩, hri⟩ := exists_lt_of_lt_ciSup hlt
          exact ⟨r, hr, hri⟩
        choose ri hri_mem hri_lt using hcoord
        have hfin : (Finset.univ.image ri).Nonempty :=
          ⟨ri i₀, Finset.mem_image_of_mem ri (Finset.mem_univ i₀)⟩
        have hex_fin : ∀ S : Finset (Fin n), ∃ r ∈ C, ∀ j ∈ S, ri j ≤ r := by
          intro S
          induction S using Finset.induction_on with
          | empty => exact ⟨y, hy, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
          | @insert i S _ ih =>
            obtain ⟨r₀, hr₀C, hr₀_ge⟩ := ih
            obtain ⟨r, hrC, hri_r, hr₀_r⟩ := hchain.directedOn (ri i) (hri_mem i) r₀ hr₀C
            refine ⟨r, hrC, fun j hj ↦ ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · exact hri_r
            · exact (hr₀_ge j hjS).trans hr₀_r
        obtain ⟨r, hrC, hr_max⟩ := hex_fin Finset.univ
        have hr_le : r ≤ rSup := fun i ↦ le_ciSup (hrSup_bdd i) ⟨r, hrC⟩
        refine ⟨r, hrC, hr_le, ?_⟩
        rw [dist_pi_lt_iff hε]
        intro i
        rw [Real.dist_eq, abs_lt]
        have hri_le : ri i ≤ r := hr_max i (Finset.mem_univ i)
        exact ⟨by linarith [hri_lt i, hri_le i], by linarith [hr_le i]⟩
    have hrSup_fix : IsFixedPt T rSup := by
      rw [IsFixedPt, ← dist_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
      rw [zero_add]
      obtain ⟨δ₁, hδ₁, hcont_δ₁⟩ :=
        Metric.continuousOn_iff.mp hcont rSup hrSup_mem (ε / 2) (half_pos hε)
      obtain ⟨r, hrC, _, hr_dist⟩ := happrox (min δ₁ (ε / 2)) (lt_min hδ₁ (half_pos hε))
      have hr_fix : T r = r := (hC hrC).2.1
      have hd1 : dist (T r) (T rSup) < ε / 2 :=
        hcont_δ₁ r (hC hrC).1 (hr_dist.trans_le (min_le_left _ _))
      have hd2 : dist r rSup < ε / 2 := hr_dist.trans_le (min_le_right _ _)
      calc
        dist (T rSup) rSup ≤ dist (T rSup) (T r) + dist (T r) rSup := dist_triangle _ _ _
        _ = dist (T r) (T rSup) + dist r rSup := by rw [dist_comm (T rSup), hr_fix]
        _ ≤ ε / 2 + ε / 2 := add_le_add hd1.le hd2.le
        _ = ε := add_halves ε
    refine ⟨rSup, ⟨hrSup_mem, hrSup_fix, fun ε hε ↦ ?_⟩, fun r hrC i ↦
      le_ciSup (hrSup_bdd i) ⟨r, hrC⟩⟩
    obtain ⟨r, hrC, hr_le, hr_dist⟩ := happrox (ε / 2) (half_pos hε)
    obtain ⟨K, z, hz_dist, V₀, hV₀, htrap_V₀⟩ := (hC hrC).2.2 (ε / 2) (half_pos hε)
    let infR : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ min (x i) (r i)
    have hinf_cont : Continuous infR :=
      continuous_pi fun i ↦ (continuous_apply i).min continuous_const
    have hinf_at : infR rSup = r := by
      ext i
      exact min_eq_right (hr_le i)
    have hV_nhds : infR ⁻¹' V₀ ∈ nhds rSup :=
      hinf_cont.continuousAt (hinf_at ▸ hV₀)
    refine ⟨K, z, (dist_triangle z r rSup).trans_lt (by linarith), infR ⁻¹' V₀, hV_nhds,
      fun x ⟨hx_Icc, hx_V⟩ k hk ↦ ?_⟩
    have hinf_Icc : infR x ∈ Set.Icc a b :=
      ⟨fun i ↦ le_min (hx_Icc.1 i) ((hC hrC).1.1 i), fun i ↦ min_le_of_left_le (hx_Icc.2 i)⟩
    exact (htrap_V₀ (infR x) ⟨hinf_Icc, hx_V⟩ k hk).trans
      (hmono_iter k hinf_Icc hx_Icc fun i ↦ min_le_left _ _)
  obtain ⟨rStar, hrStar_low, hrStar_max⟩ := hzorn
  obtain ⟨hrStar_mem, hrStar_fix, hrStar_trap⟩ := hrStar_low
  refine ⟨rStar, hrStar_mem, ?_⟩
  by_cases hr_eq_b : rStar = b
  · subst hr_eq_b
    refine isRelativelyStableFixedPt_Icc_of_traps hcont hmaps hrStar_mem hrStar_fix fun ε hε ↦ ?_
    obtain ⟨K, z, hz_dist, V₀, hV₀, htrap_V₀⟩ := hrStar_trap ε hε
    exact ⟨K, fun _ ↦ z, fun _ ↦ rStar, fun _ _ ↦ hz_dist,
      fun _ _ ↦ by rw [dist_self (x := rStar)]; exact hε,
      V₀, hV₀, fun x hx k hk ↦ ⟨htrap_V₀ x hx k hk, (hmaps.iterate k hx.1).2⟩⟩
  · have hrb_strong : ∀ i, rStar i < b i := by
      have hlt := hstrong hrStar_mem hb_mem hrStar_mem.2 hr_eq_b
      rw [hrStar_fix] at hlt
      exact fun i ↦ (hlt i).trans_le (hb i)
    let I : Set (Fin n → ℝ) := {y ∈ Set.Icc rStar b | T y ≤ y ∧ ∀ i, rStar i < y i}
    have hbI : b ∈ I := ⟨⟨hrStar_mem.2, le_rfl⟩, hb, hrb_strong⟩
    have : Nonempty I := ⟨⟨b, hbI⟩⟩
    have hI_min : ∀ y₁ ∈ I, ∀ y₂ ∈ I, (fun i ↦ min (y₁ i) (y₂ i)) ∈ I := by
      rintro y₁ ⟨hy₁_mem, hy₁_sup, hy₁_gt⟩ y₂ ⟨hy₂_mem, hy₂_sup, hy₂_gt⟩
      have hmin_Icc : (fun i ↦ min (y₁ i) (y₂ i)) ∈ Set.Icc a b :=
        ⟨fun i ↦ hrStar_mem.1 i |>.trans (le_min (hy₁_mem.1 i) (hy₂_mem.1 i)),
         fun i ↦ min_le_of_left_le (hy₁_mem.2 i)⟩
      have hy₁_Icc : y₁ ∈ Set.Icc a b := ⟨hrStar_mem.1.trans hy₁_mem.1, hy₁_mem.2⟩
      have hy₂_Icc : y₂ ∈ Set.Icc a b := ⟨hrStar_mem.1.trans hy₂_mem.1, hy₂_mem.2⟩
      refine ⟨⟨fun i ↦ le_min (hy₁_mem.1 i) (hy₂_mem.1 i), fun i ↦ min_le_of_left_le (hy₁_mem.2 i)⟩,
        fun i ↦ le_min ((hmono hmin_Icc hy₁_Icc (fun j ↦ min_le_left _ _)) i |>.trans (hy₁_sup i))
          ((hmono hmin_Icc hy₂_Icc (fun j ↦ min_le_right _ _)) i |>.trans (hy₂_sup i)),
        fun i ↦ lt_min (hy₁_gt i) (hy₂_gt i)⟩
    let cStar : Fin n → ℝ := fun i ↦ ⨅ y : I, y.1 i
    have hcStar_bdd : ∀ i, BddBelow (range fun w : I ↦ w.1 i) := fun i ↦
      ⟨rStar i, by rintro _ ⟨⟨w, hw⟩, rfl⟩; exact hw.1.1 i⟩
    have hcStar_mem : cStar ∈ Set.Icc rStar b := ⟨fun i ↦
      le_ciInf fun y ↦ y.2.1.1 i,
      fun i ↦ (ciInf_le (hcStar_bdd i) ⟨b, hbI⟩).trans le_rfl⟩
    have hcStar_Icc : cStar ∈ Set.Icc a b := ⟨hrStar_mem.1.trans hcStar_mem.1, hcStar_mem.2⟩
    have hcStar_sup : T cStar ≤ cStar := fun i ↦ le_ciInf fun y ↦ by
      have hy_Icc : y.1 ∈ Set.Icc a b := ⟨hrStar_mem.1.trans y.2.1.1, y.2.1.2⟩
      have hcy : cStar ≤ y.1 := fun j ↦ ciInf_le (hcStar_bdd j) y
      exact (hmono hcStar_Icc hy_Icc hcy i).trans (y.2.2.1 i)
    by_cases hc_eq_r : cStar = rStar
    · refine isRelativelyStableFixedPt_Icc_of_traps hcont hmaps hrStar_mem hrStar_fix fun ε hε ↦ ?_
      obtain ⟨K, z, hz_dist, V₁, hV₁, htrap_V₁⟩ := hrStar_trap ε hε
      have hy_ex : ∃ y ∈ I, dist y rStar < ε := by
        rcases isEmpty_or_nonempty (Fin n) with hempty | hne
        · exact ⟨b, hbI, by rw [dist_pi_lt_iff hε]; intro i; exact False.elim (hempty.false i)⟩
        · obtain ⟨i₀⟩ := hne
          have hcoord : ∀ i : Fin n, ∃ yi ∈ I, yi i < rStar i + ε / 2 := by
            intro i
            have hlt : ⨅ y : I, y.1 i < rStar i + ε / 2 := by
              rw [show (⨅ y : I, y.1 i) = cStar i from rfl, hc_eq_r]
              exact lt_add_of_pos_right _ (half_pos hε)
            obtain ⟨⟨yi, hyi⟩, hyi_lt⟩ := exists_lt_of_ciInf_lt hlt
            exact ⟨yi, hyi, hyi_lt⟩
          choose yi hyi_mem hyi_lt using hcoord
          let y : Fin n → ℝ := fun j ↦ (Finset.univ : Finset (Fin n)).inf'
            ⟨i₀, Finset.mem_univ i₀⟩ fun i ↦ yi i j
          have hyI : y ∈ I := by
            classical
            have hset : ∀ S : Finset (Fin n), ∀ hS : S.Nonempty,
                (fun j ↦ S.inf' hS fun i ↦ yi i j) ∈ I := by
              intro S
              induction S using Finset.induction_on with
              | empty => intro hS; exact False.elim (Finset.not_nonempty_empty hS)
              | @insert i S hi ih =>
                intro _
                rcases S.eq_empty_or_nonempty with rfl | hS
                · simpa using hyi_mem i
                · convert hI_min (yi i) (hyi_mem i) (fun j ↦ S.inf' hS fun k ↦ yi k j) (ih hS)
                    using 1
                  ext j
                  exact Finset.inf'_insert hS (fun k ↦ yi k j)
            exact hset Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
          refine ⟨y, hyI, ?_⟩
          rw [dist_pi_lt_iff hε]
          intro i
          rw [Real.dist_eq, abs_lt]
          have hyi_le : y i ≤ yi i i := Finset.inf'_le (fun k ↦ yi k i) (Finset.mem_univ i)
          exact ⟨by linarith [hyI.1.1 i], by linarith [hyi_le, hyi_lt i]⟩
      obtain ⟨y, hyI, hy_dist⟩ := hy_ex
      obtain ⟨V₂, hV₂, htrap_V₂⟩ :=
        exists_upper_trap_of_sup hmaps hmono hrStar_mem hyI.1 hyI.2.1 hyI.2.2
      exact ⟨K, fun _ ↦ z, fun _ ↦ y, fun _ _ ↦ hz_dist, fun _ _ ↦ hy_dist,
        V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, fun x ⟨hx_Icc, hx_V₁, hx_V₂⟩ k hk ↦
          ⟨htrap_V₁ x ⟨hx_Icc, hx_V₁⟩ k hk, htrap_V₂ x ⟨hx_Icc, hx_V₂⟩ k⟩⟩
    · have hrc_strong : ∀ i, rStar i < cStar i := by
        have hlt := hstrong hrStar_mem hcStar_Icc hcStar_mem.1 (Ne.symm hc_eq_r)
        rw [hrStar_fix] at hlt
        exact fun i ↦ (hlt i).trans_le (hcStar_sup i)
      have hcStar_fix : IsFixedPt T cStar := by
        by_contra hne_fix
        have hlt_c : T cStar ≤ cStar ∧ T cStar ≠ cStar := ⟨hcStar_sup, hne_fix⟩
        have hTc_strong := hstrong (hmaps hcStar_Icc) hcStar_Icc hlt_c.1 hlt_c.2
        have hTc_gt : ∀ i, rStar i < T cStar i := fun i ↦ by
          have := hstrong hrStar_mem hcStar_Icc hcStar_mem.1 (Ne.symm hc_eq_r) i
          rwa [hrStar_fix] at this
        have hTcI : T cStar ∈ I := ⟨⟨fun i ↦ (hTc_gt i).le, (hmaps hcStar_Icc).2⟩,
          fun i ↦ (hTc_strong i).le, hTc_gt⟩
        have hle_all : cStar ≤ T cStar := fun i ↦ ciInf_le (hcStar_bdd i) ⟨T cStar, hTcI⟩
        exact hne_fix (le_antisymm hcStar_sup hle_all)
      have hno_inter : ∀ z ∈ Dynamics.orthantInterval (fun _ ↦ true) rStar cStar,
          IsFixedPt T z → z = rStar ∨ z = cStar := by
        intro z hz hfixz
        rw [Dynamics.orthantInterval_true_eq_Icc] at hz
        by_cases hzr : z = rStar
        · exact Or.inl hzr
        · right
          have hz_gt : ∀ i, rStar i < z i := fun i ↦ by
            have := hstrong hrStar_mem ⟨hrStar_mem.1.trans hz.1, hz.2.trans hcStar_mem.2⟩ hz.1
              (Ne.symm hzr) i
            rwa [hrStar_fix, hfixz] at this
          have hzI : z ∈ I := ⟨⟨hz.1, hz.2.trans hcStar_mem.2⟩, hfixz.le, hz_gt⟩
          exact le_antisymm hz.2 fun i ↦ ciInf_le (hcStar_bdd i) ⟨z, hzI⟩
      have hdich := Dynamics.interior_orthantInterval_subset_discreteBasin_or (fun _ ↦ true)
        (Dynamics.orthantLE_true_iff.mpr hcStar_mem.1)
        (hcont.mono fun z hz ↦ by
          rw [Dynamics.orthantInterval_true_eq_Icc] at hz
          exact ⟨hrStar_mem.1.trans hz.1, hz.2.trans hcStar_mem.2⟩)
        (Dynamics.isOrthantMonotoneOn_true_iff.mpr (hmono.mono fun z hz ↦ by
          rw [Dynamics.orthantInterval_true_eq_Icc] at hz
          exact ⟨hrStar_mem.1.trans hz.1, hz.2.trans hcStar_mem.2⟩))
        hrStar_fix hcStar_fix hno_inter
      rw [Dynamics.orthantInterval_true_eq_Icc] at hdich
      let boxOpen : Set (Fin n → ℝ) := ⋂ i : Fin n, {x | rStar i < x i ∧ x i < cStar i}
      have hbox_sub_int : boxOpen ⊆ interior (Set.Icc rStar cStar) :=
        (isOpen_iInter_of_finite fun i ↦ (isOpen_lt continuous_const (continuous_apply i)).inter
          (isOpen_lt (continuous_apply i) continuous_const)).subset_interior_iff.mpr
          fun x hx ↦ ⟨fun i ↦ (Set.mem_iInter.mp hx i).1.le,
            fun i ↦ (Set.mem_iInter.mp hx i).2.le⟩
      let mid : Fin n → ℝ := fun i ↦ (rStar i + cStar i) / 2
      have hmid_box : mid ∈ boxOpen := Set.mem_iInter.mpr fun i ↦
        ⟨by dsimp [mid]; linarith [hrc_strong i], by dsimp [mid]; linarith [hrc_strong i]⟩
      have hmid_int : mid ∈ interior (Set.Icc rStar cStar) := hbox_sub_int hmid_box
      have hmid_Icc : mid ∈ Set.Icc a b :=
        ⟨hrStar_mem.1.trans (interior_subset hmid_int).1,
          (interior_subset hmid_int).2.trans hcStar_mem.2⟩
      rcases hdich with hbas_r | hbas_c
      · have hmid_tend : Tendsto (fun k ↦ T^[k] mid) atTop (nhds rStar) :=
          Dynamics.mem_discreteBasin_iff.mp (hbas_r hmid_int)
        refine isRelativelyStableFixedPt_Icc_of_traps
          hcont hmaps hrStar_mem hrStar_fix fun ε hε ↦ ?_
        obtain ⟨K₁, z, hz_dist, V₁, hV₁, htrap_V₁⟩ := hrStar_trap ε hε
        obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hmid_tend ε hε
        let V₂ : Set (Fin n → ℝ) := ⋂ i : Fin n, {x | x i < mid i}
        have hV₂_open : IsOpen V₂ :=
          isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
        exact ⟨max K₁ K₂, fun _ ↦ z, fun k ↦ T^[k] mid,
          fun _ _ ↦ hz_dist, fun k hk ↦ hK₂ k ((le_max_right _ _).trans hk),
          V₁ ∩ V₂, Filter.inter_mem hV₁
            (hV₂_open.mem_nhds (Set.mem_iInter.mpr fun i ↦ (Set.mem_iInter.mp hmid_box i).1)),
          fun x ⟨hx_Icc, hx_V₁, hx_V₂⟩ k hk ↦
            ⟨htrap_V₁ x ⟨hx_Icc, hx_V₁⟩ k ((le_max_left _ _).trans hk),
             hmono_iter k hx_Icc hmid_Icc fun i ↦ (Set.mem_iInter.mp hx_V₂ i).le⟩⟩
      · have hmid_tend : Tendsto (fun k ↦ T^[k] mid) atTop (nhds cStar) :=
          Dynamics.mem_discreteBasin_iff.mp (hbas_c hmid_int)
        have hmid_lt_c : ∀ j : ℕ, ∀ i, (T^[j] mid) i < cStar i := by
          rcases isEmpty_or_nonempty (Fin n) with hempty | hne
          · exact fun _ i ↦ False.elim (hempty.false i)
          · obtain ⟨i₀⟩ := hne
            intro j
            induction j with
            | zero => exact fun i ↦ (Set.mem_iInter.mp hmid_box i).2
            | succ j ih =>
              have hne_j : T^[j] mid ≠ cStar := fun h ↦ by
                have := congr_fun h i₀; linarith [ih i₀]
              have hlt := hstrong (hmaps.iterate j hmid_Icc) hcStar_Icc (fun i ↦ (ih i).le) hne_j
              intro i
              simpa only [Function.iterate_succ_apply', hcStar_fix.eq] using hlt i
        have hcStar_low : LowStab cStar := by
          refine ⟨hcStar_Icc, hcStar_fix, fun ε hε ↦ ?_⟩
          obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hmid_tend ε hε
          have hev_m : ∀ᶠ k in atTop, ∀ i, mid i < (T^[k] mid) i :=
            eventually_all.mpr fun i ↦
              ((continuous_apply i).tendsto cStar |>.comp hmid_tend).eventually
                (lt_mem_nhds (Set.mem_iInter.mp hmid_box i).2)
          obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hev_m
          let m := max m₀ m₁
          have hev_K : ∀ᶠ k in atTop, ∀ i, (T^[m] mid) i < (T^[k] mid) i :=
            eventually_all.mpr fun i ↦
              ((continuous_apply i).tendsto cStar |>.comp hmid_tend).eventually
                (lt_mem_nhds (hmid_lt_c m i))
          obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_K
          let K := max 1 K₀
          have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
          let w : Fin n → ℝ := fun i ↦
            (Finset.range K).sup'
              (Finset.nonempty_range_iff.mpr hK_pos.ne') fun j ↦ (T^[m + j] mid) i
          have hw_mem_le : ∀ j ∈ Finset.range K, T^[m + j] mid ≤ w := fun j hj i ↦
            Finset.le_sup' (fun l ↦ (T^[m + l] mid) i) hj
          have hw_Icc : w ∈ Set.Icc a b :=
            ⟨fun i ↦ ((hmaps.iterate (m + 0) hmid_Icc).1 i).trans
               (hw_mem_le 0 (Finset.mem_range.mpr hK_pos) i),
             fun i ↦ Finset.sup'_le _ _ fun j _ ↦ (hmaps.iterate (m + j) hmid_Icc).2 i⟩
          have hw_le_T : w ≤ T w := fun i ↦ by
            refine Finset.sup'_le _ _ fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            cases j with
            | zero =>
              have hstepK : (T^[m + K] mid) i ≤ T w i := by
                have hidx : m + (K - 1) + 1 = m + K := by omega
                rw [← hidx, Function.iterate_succ_apply']
                exact hmono (hmaps.iterate (m + (K - 1)) hmid_Icc) hw_Icc
                  (hw_mem_le (K - 1) (Finset.mem_range.mpr (by omega))) i
              exact ((hK₀ (m + K) ((le_max_right _ _).trans (Nat.le_add_left K m)) i).le).trans
                hstepK
            | succ j' =>
              rw [Nat.add_succ, Function.iterate_succ_apply']
              exact hmono (hmaps.iterate (m + j') hmid_Icc) hw_Icc
                (hw_mem_le j' (Finset.mem_range.mpr (by omega))) i
          have hw_lt : ∀ i, w i < cStar i := fun i ↦ by
            obtain ⟨j, _, hwi_eq⟩ := Finset.exists_mem_eq_sup'
              (Finset.nonempty_range_iff.mpr hK_pos.ne') (fun l ↦ (T^[m + l] mid) i)
            rw [show w i = (Finset.range K).sup'
              (Finset.nonempty_range_iff.mpr hK_pos.ne') (fun l ↦ (T^[m + l] mid) i) from rfl,
              hwi_eq]
            exact hmid_lt_c (m + j) i
          have hw_dist : dist w cStar < ε := by
            rw [dist_pi_lt_iff hε]
            intro i
            obtain ⟨j, hj, hwi_eq⟩ := Finset.exists_mem_eq_sup'
              (Finset.nonempty_range_iff.mpr hK_pos.ne') (fun l ↦ (T^[m + l] mid) i)
            rw [show w i = (Finset.range K).sup'
              (Finset.nonempty_range_iff.mpr hK_pos.ne') (fun l ↦ (T^[m + l] mid) i) from rfl,
              hwi_eq]
            exact (dist_le_pi_dist (T^[m + j] mid) cStar i).trans_lt
              (hm₀ (m + j) ((le_max_left _ _).trans (Nat.le_add_right m j)))
          obtain ⟨V, hV, htrap_V⟩ := exists_lower_trap_of_sub hmaps hmono hcStar_Icc
            (z := w) ⟨hw_Icc.1, fun i ↦ (hw_lt i).le⟩ hw_le_T hw_lt
          exact ⟨0, w, hw_dist, V, hV, fun x hx k _ ↦ htrap_V x hx k⟩
        have hle_max : cStar ≤ rStar := hrStar_max hcStar_low hcStar_mem.1
        exact False.elim (hc_eq_r (le_antisymm hle_max hcStar_mem.1))

private lemma theorem4_orthant_bundle {n : ℕ} (σ : Fin n → Bool) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Dynamics.orthantInterval σ a b))
    (hmono : Dynamics.IsOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b))
    (_hab : Dynamics.OrthantLT σ a b) (ha : Dynamics.OrthantLE σ a (T a))
    (hb : Dynamics.OrthantLE σ (T b) b) :
    IsInvariantSet T (Dynamics.orthantInterval σ a b) ∧
      (∃ p ∈ Dynamics.orthantInterval σ a b, IsFixedPt T p) ∧
      (Dynamics.IsStronglyOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b) →
        ∃ p ∈ Dynamics.orthantInterval σ a b,
          IsRelativelyStableFixedPt T (Dynamics.orthantInterval σ a b) p) ∧
      ((∃! pStar, pStar ∈ Dynamics.orthantInterval σ a b ∧ IsFixedPt T pStar) →
        ∃ pStar ∈ Dynamics.orthantInterval σ a b, IsFixedPt T pStar ∧
          IsRelativelyAsymptoticallyStableFixedPt T (Dynamics.orthantInterval σ a b) pStar ∧
          ∀ z ∈ Dynamics.orthantInterval σ a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar)) := by
  let Φ := orthantFlipHomeomorph σ
  let a' := Φ a
  let b' := Φ b
  let T' : (Fin n → ℝ) → (Fin n → ℝ) := Φ ∘ T ∘ Φ
  have himg : Φ '' Dynamics.orthantInterval σ a b = Set.Icc a' b' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_orthantInterval_iff_flip_mem_Icc.mp hx
    · intro hy
      refine ⟨Φ y, mem_orthantInterval_iff_flip_mem_Icc.mpr ?_,
        orthantFlipHomeomorph_involutive σ y⟩
      simpa [Φ, a', b', orthantFlipHomeomorph_involutive] using hy
  have hcont' : ContinuousOn T' (Set.Icc a' b') :=
    Φ.continuous.comp_continuousOn (hcont.comp Φ.continuous.continuousOn fun y hy ↦ by
      rw [← himg] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa [Φ, orthantFlipHomeomorph_involutive] using hx)
  have hmono' : MonotoneOn T' (Set.Icc a' b') := fun x hx y hy hxy ↦ by
    have hx' : Φ x ∈ Dynamics.orthantInterval σ a b := mem_orthantInterval_iff_flip_mem_Icc.mpr
      (by simpa [Φ, a', b', orthantFlipHomeomorph_involutive] using hx)
    have hy' : Φ y ∈ Dynamics.orthantInterval σ a b := mem_orthantInterval_iff_flip_mem_Icc.mpr
      (by simpa [Φ, a', b', orthantFlipHomeomorph_involutive] using hy)
    have hle : Dynamics.OrthantLE σ (Φ x) (Φ y) :=
      orthantLE_iff_flip_le.mpr (by simpa [Φ, orthantFlipHomeomorph_involutive] using hxy)
    exact orthantLE_iff_flip_le.mp (hmono hx' hy' hle)
  have hab' : a' ≤ b' := orthantLE_iff_flip_le.mp _hab.orthantLE
  have ha' : a' ≤ T' a' := by
    have : T' a' = Φ (T a) := by simp [T', a', Φ, orthantFlipHomeomorph_involutive]
    rw [this]
    exact orthantLE_iff_flip_le.mp ha
  have hb' : T' b' ≤ b' := by
    have : T' b' = Φ (T b) := by simp [T', b', Φ, orthantFlipHomeomorph_involutive]
    rw [this]
    exact orthantLE_iff_flip_le.mp hb
  have hsemiconj : Function.Semiconj Φ T T' := fun x ↦ by
    simp [T', Φ, orthantFlipHomeomorph_involutive]
  obtain ⟨hmaps', hp', hstab', hasymp'⟩ :=
    theorem4_monotoneOn_Icc_aux hcont' hmono' hab' ha' hb'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isInvariantSet_iff]
    intro x hx
    rw [mem_orthantInterval_iff_flip_mem_Icc]
    simpa [T', Φ, orthantFlipHomeomorph_involutive] using
      hmaps' (mem_orthantInterval_iff_flip_mem_Icc.mp hx)
  · obtain ⟨p', hp'_mem, hp'_fix⟩ := hp'
    refine ⟨Φ p', mem_orthantInterval_iff_flip_mem_Icc.mpr
      (by simpa [Φ, a', b', orthantFlipHomeomorph_involutive] using hp'_mem), ?_⟩
    have h1 := congr_arg Φ hp'_fix.eq
    simpa [T', Φ, IsFixedPt, orthantFlipHomeomorph_involutive] using h1
  · intro hstrong
    have hstrong' : ∀ ⦃x⦄, x ∈ Set.Icc a' b' → ∀ ⦃y⦄, y ∈ Set.Icc a' b' →
        x ≤ y → x ≠ y → ∀ i, T' x i < T' y i := fun x hx y hy hxy hne ↦ by
      have hx' : Φ x ∈ Dynamics.orthantInterval σ a b := mem_orthantInterval_iff_flip_mem_Icc.mpr
        (by simpa [Φ, a', b', orthantFlipHomeomorph_involutive] using hx)
      have hy' : Φ y ∈ Dynamics.orthantInterval σ a b := mem_orthantInterval_iff_flip_mem_Icc.mpr
        (by simpa [Φ, a', b', orthantFlipHomeomorph_involutive] using hy)
      have hlt : Dynamics.OrthantLT σ (Φ x) (Φ y) :=
        ⟨orthantLE_iff_flip_le.mpr (by simpa [Φ, orthantFlipHomeomorph_involutive] using hxy),
         fun e ↦ hne (Φ.injective e)⟩
      exact orthantStrongLT_iff_flip_lt.mp (hstrong hx' hy' hlt)
    obtain ⟨p', hp'_mem, hp'_stab⟩ := hstab' hstrong'
    refine ⟨Φ p', mem_orthantInterval_iff_flip_mem_Icc.mpr
      (by simpa [Φ, a', b', orthantFlipHomeomorph_involutive] using hp'_mem), ?_⟩
    refine ⟨mem_orthantInterval_iff_flip_mem_Icc.mpr
      (by simpa [Φ, a', b', orthantFlipHomeomorph_involutive] using hp'_mem), ?_, ?_⟩
    · have h1 := congr_arg Φ hp'_stab.2.1.eq
      simpa [T', Φ, IsFixedPt, orthantFlipHomeomorph_involutive] using h1
    · intro U hU
      have hU' : Φ ⁻¹' U ∈ nhds p' := Φ.continuous.continuousAt (by simpa [Φ] using hU)
      obtain ⟨V', hV', hV'_sub⟩ := hp'_stab.2.2 (Φ ⁻¹' U) hU'
      refine ⟨Φ ⁻¹' V', Φ.continuous.continuousAt
        (by simpa [Φ, orthantFlipHomeomorph_involutive] using hV'), fun x hx k ↦ ?_⟩
      have hx' : Φ x ∈ Set.Icc a' b' ∩ V' := ⟨mem_orthantInterval_iff_flip_mem_Icc.mp hx.1, hx.2⟩
      have hk := hV'_sub (Φ x) hx' k
      have hiter : Φ (T^[k] x) = T'^[k] (Φ x) := hsemiconj.iterate_right k x
      rw [Set.mem_preimage, ← hiter] at hk
      simpa [Φ, orthantFlipHomeomorph_involutive] using hk
  · rintro ⟨pStar, ⟨hpStar_mem, hpStar_fix⟩, huniq⟩
    have huniq' : ∃! q', q' ∈ Set.Icc a' b' ∧ IsFixedPt T' q' := by
      refine ⟨Φ pStar, ⟨mem_orthantInterval_iff_flip_mem_Icc.mp hpStar_mem, ?_⟩, ?_⟩
      · simpa [T', Φ, IsFixedPt, orthantFlipHomeomorph_involutive] using congr_arg Φ hpStar_fix.eq
      · rintro q' ⟨hq'_mem, hq'_fix⟩
        have hq_mem : Φ q' ∈ Dynamics.orthantInterval σ a b :=
          mem_orthantInterval_iff_flip_mem_Icc.mpr
            (by simpa [Φ, a', b', orthantFlipHomeomorph_involutive] using hq'_mem)
        have hq_fix : IsFixedPt T (Φ q') := by
          simpa [T', Φ, IsFixedPt, orthantFlipHomeomorph_involutive] using congr_arg Φ hq'_fix.eq
        have heq := huniq (Φ q') ⟨hq_mem, hq_fix⟩
        simpa [Φ, orthantFlipHomeomorph_involutive] using congr_arg Φ heq
    obtain ⟨qStar, hqStar_mem, hqStar_fix, hqStar_asymp, hqStar_tend⟩ := hasymp' huniq'
    have hq_eq : Φ qStar = pStar := huniq (Φ qStar)
      ⟨mem_orthantInterval_iff_flip_mem_Icc.mpr
        (by simpa [Φ, a', b', orthantFlipHomeomorph_involutive] using hqStar_mem),
       by simpa [T', Φ, IsFixedPt, orthantFlipHomeomorph_involutive] using
         congr_arg Φ hqStar_fix.eq⟩
    refine ⟨pStar, hpStar_mem, hpStar_fix, ⟨⟨hpStar_mem, hpStar_fix, fun U hU ↦ ?_⟩,
      Set.univ, Filter.univ_mem, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
    · have hU' : Φ ⁻¹' U ∈ nhds qStar :=
        Φ.continuous.continuousAt (by rw [hq_eq]; exact hU)
      obtain ⟨V', hV', hV'_sub⟩ := hqStar_asymp.1.2.2 (Φ ⁻¹' U) hU'
      refine ⟨Φ ⁻¹' V', Φ.continuous.continuousAt
        (by rw [← hq_eq, orthantFlipHomeomorph_involutive]; exact hV'), fun x hx k ↦ ?_⟩
      have hk := hV'_sub (Φ x) ⟨mem_orthantInterval_iff_flip_mem_Icc.mp hx.1, hx.2⟩ k
      have hiter : Φ (T^[k] x) = T'^[k] (Φ x) := hsemiconj.iterate_right k x
      rw [Set.mem_preimage, ← hiter] at hk
      simpa [Φ, orthantFlipHomeomorph_involutive] using hk
    · have ht := (Φ.continuous.tendsto qStar).comp
        (hqStar_tend (Φ z) (mem_orthantInterval_iff_flip_mem_Icc.mp hz.1))
      have hiter : (fun k ↦ Φ (T'^[k] (Φ z))) = fun k ↦ T^[k] z := funext fun k ↦ by
        rw [← hsemiconj.iterate_right k z, orthantFlipHomeomorph_involutive]
      have ht' : Tendsto (fun k ↦ Φ (T'^[k] (Φ z))) atTop (nhds (Φ qStar)) := ht
      rwa [hiter, hq_eq] at ht'
    · have ht := (Φ.continuous.tendsto qStar).comp
        (hqStar_tend (Φ z) (mem_orthantInterval_iff_flip_mem_Icc.mp hz))
      have hiter : (fun k ↦ Φ (T'^[k] (Φ z))) = fun k ↦ T^[k] z := funext fun k ↦ by
        rw [← hsemiconj.iterate_right k z, orthantFlipHomeomorph_involutive]
      have ht' : Tendsto (fun k ↦ Φ (T'^[k] (Φ z))) atTop (nhds (Φ qStar)) := ht
      rwa [hiter, hq_eq] at ht'

/-- Theorem 4(i) (`\label{tK}`, line 913): under the Kulenović–Merino hypotheses for an orthant
ordering `Dynamics.OrthantLE σ` on `Fin n → ℝ`, the order interval `orthantInterval σ a b` is
forward-invariant under `T`. -/
theorem theorem4_part1 {n : ℕ} (σ : Fin n → Bool) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Dynamics.orthantInterval σ a b))
    (hmono : Dynamics.IsOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b))
    (hab : Dynamics.OrthantLT σ a b) (ha : Dynamics.OrthantLE σ a (T a))
    (hb : Dynamics.OrthantLE σ (T b) b) :
    IsInvariantSet T (Dynamics.orthantInterval σ a b) :=
  (theorem4_orthant_bundle σ hcont hmono hab ha hb).1

/-- Theorem 4(ii) (`\label{tK}`, line 914): `T` admits at least one fixed point in
`Dynamics.orthantInterval σ a b`. -/
theorem theorem4_part2 {n : ℕ} (σ : Fin n → Bool) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Dynamics.orthantInterval σ a b))
    (hmono : Dynamics.IsOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b))
    (hab : Dynamics.OrthantLT σ a b) (ha : Dynamics.OrthantLE σ a (T a))
    (hb : Dynamics.OrthantLE σ (T b) b) :
    ∃ p ∈ Dynamics.orthantInterval σ a b, IsFixedPt T p :=
  (theorem4_orthant_bundle σ hcont hmono hab ha hb).2.1

/-- Theorem 4(iii) (`\label{tK}`, line 915): if `T` is strongly `σ`-order-preserving on
`Dynamics.orthantInterval σ a b`, then there exists a fixed point in `orthantInterval σ a b`
that is stable relative to `orthantInterval σ a b`. -/
theorem theorem4_part3 {n : ℕ} (σ : Fin n → Bool) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Dynamics.orthantInterval σ a b))
    (hstrong : Dynamics.IsStronglyOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b))
    (hab : Dynamics.OrthantLT σ a b) (ha : Dynamics.OrthantLE σ a (T a))
    (hb : Dynamics.OrthantLE σ (T b) b) :
    ∃ p ∈ Dynamics.orthantInterval σ a b,
      IsRelativelyStableFixedPt T (Dynamics.orthantInterval σ a b) p :=
  (theorem4_orthant_bundle σ hcont hstrong.isOrthantMonotoneOn hab ha hb).2.2.1 hstrong

/-- Theorem 4(iv) (`\label{tK}`, line 916): if `T` has a unique fixed point `pStar` in
`Dynamics.orthantInterval σ a b`, then `pStar` is asymptotically stable relative to
`orthantInterval σ a b` and attracts every point of `orthantInterval σ a b`. -/
theorem theorem4_part4 {n : ℕ} (σ : Fin n → Bool) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Dynamics.orthantInterval σ a b))
    (hmono : Dynamics.IsOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b))
    (hab : Dynamics.OrthantLT σ a b) (ha : Dynamics.OrthantLE σ a (T a))
    (hb : Dynamics.OrthantLE σ (T b) b)
    (huniq : ∃! pStar, pStar ∈ Dynamics.orthantInterval σ a b ∧ IsFixedPt T pStar) :
    ∃ pStar ∈ Dynamics.orthantInterval σ a b, IsFixedPt T pStar ∧
      IsRelativelyAsymptoticallyStableFixedPt T (Dynamics.orthantInterval σ a b) pStar ∧
      ∀ z ∈ Dynamics.orthantInterval σ a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar) :=
  (theorem4_orthant_bundle σ hcont hmono hab ha hb).2.2.2 huniq

private lemma theorem4_southEast_bundle {a b : ℝ × ℝ} {T : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn T (Dynamics.southEastInterval a b))
    (hcomp : Dynamics.IsCompetitiveOn T (Dynamics.southEastInterval a b))
    (hab_le : Dynamics.SouthEastLE a b) (hab_ne : a ≠ b)
    (ha : Dynamics.SouthEastLE a (T a)) (hb : Dynamics.SouthEastLE (T b) b) :
    IsInvariantSet T (Dynamics.southEastInterval a b) ∧
      (∃ p ∈ Dynamics.southEastInterval a b, IsFixedPt T p) ∧
      ((∃! pStar, pStar ∈ Dynamics.southEastInterval a b ∧ IsFixedPt T pStar) →
        ∃ pStar ∈ Dynamics.southEastInterval a b, IsFixedPt T pStar ∧
          IsRelativelyAsymptoticallyStableFixedPt T (Dynamics.southEastInterval a b) pStar ∧
          ∀ z ∈ Dynamics.southEastInterval a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar)) := by
  let Φ := Dynamics.planarVecEquiv
  let aVec : Fin 2 → ℝ := Φ.symm a
  let bVec : Fin 2 → ℝ := Φ.symm b
  let TVec : (Fin 2 → ℝ) → (Fin 2 → ℝ) := Φ.symm ∘ T ∘ Φ
  have himg : Φ '' Dynamics.orthantInterval ![true, false] aVec bVec =
      Dynamics.southEastInterval a b := by
    rw [Dynamics.planarVecEquiv_image_orthantInterval_true_false, Φ.apply_symm_apply,
      Φ.apply_symm_apply]
  have hmaps_to : MapsTo Φ (Dynamics.orthantInterval ![true, false] aVec bVec)
      (Dynamics.southEastInterval a b) :=
    himg ▸ Set.mapsTo_image Φ _
  have hcontVec : ContinuousOn TVec (Dynamics.orthantInterval ![true, false] aVec bVec) :=
    Φ.symm.continuous.comp_continuousOn (hcont.comp Φ.continuous.continuousOn hmaps_to)
  have hmonoVec : Dynamics.IsOrthantMonotoneOn ![true, false] TVec
      (Dynamics.orthantInterval ![true, false] aVec bVec) := fun u hu v hv huv ↦ by
    exact Dynamics.southEastLE_iff_orthantLE_true_false.mp
      (hcomp (hmaps_to hu) (hmaps_to hv) (Dynamics.orthantLE_true_false_iff_southEastLE.mp huv))
  have habVec : Dynamics.OrthantLT ![true, false] aVec bVec :=
    ⟨Dynamics.southEastLE_iff_orthantLE_true_false.mp hab_le,
     fun h ↦ hab_ne (Φ.symm.injective h)⟩
  have haVec : Dynamics.OrthantLE ![true, false] aVec (TVec aVec) := by
    simpa [TVec, aVec, Φ] using Dynamics.southEastLE_iff_orthantLE_true_false.mp ha
  have hbVec : Dynamics.OrthantLE ![true, false] (TVec bVec) bVec := by
    simpa [TVec, bVec, Φ] using Dynamics.southEastLE_iff_orthantLE_true_false.mp hb
  have hsemiconj : Function.Semiconj Φ TVec T := fun v ↦ by simp [TVec, Φ]
  obtain ⟨hinv', hp', _, hasymp'⟩ :=
    theorem4_orthant_bundle ![true, false] hcontVec hmonoVec habVec haVec hbVec
  refine ⟨?_, ?_, ?_⟩
  · rw [isInvariantSet_iff] at hinv'
    rw [isInvariantSet_iff]
    intro z hz
    rw [← himg] at hz ⊢
    rcases hz with ⟨v, hv, rfl⟩
    exact ⟨TVec v, hinv' v hv, (hsemiconj v).symm⟩
  · obtain ⟨pVec, hpVec_mem, hpVec_fix⟩ := hp'
    refine ⟨Φ pVec, hmaps_to hpVec_mem, ?_⟩
    simpa [Function.IsFixedPt] using (hsemiconj pVec).symm.trans (congr_arg Φ hpVec_fix.eq)
  · rintro ⟨pStar, ⟨hpStar_mem, hpStar_fix⟩, huniq⟩
    have huniqVec : ∃! vStar,
        vStar ∈ Dynamics.orthantInterval ![true, false] aVec bVec ∧ IsFixedPt TVec vStar := by
      refine ⟨Φ.symm pStar, ⟨?_, ?_⟩, ?_⟩
      · rw [Dynamics.mem_orthantInterval_iff, Dynamics.orthantLE_true_false_iff_southEastLE,
          Dynamics.orthantLE_true_false_iff_southEastLE, Φ.apply_symm_apply]
        exact hpStar_mem
      · change Φ.symm (T (Φ (Φ.symm pStar))) = Φ.symm pStar
        rw [Φ.apply_symm_apply, hpStar_fix.eq]
      · rintro v ⟨hv_mem, hv_fix⟩
        have hv_fix' : IsFixedPt T (Φ v) := by
          simpa [Function.IsFixedPt] using (hsemiconj v).symm.trans (congr_arg Φ hv_fix.eq)
        have heq := huniq (Φ v) ⟨hmaps_to hv_mem, hv_fix'⟩
        exact Φ.injective (heq.trans (Φ.apply_symm_apply pStar).symm)
    obtain ⟨vStar, hvStar_mem, hvStar_fix, hvStar_asymp, hvStar_tend⟩ := hasymp' huniqVec
    have hv_eq : Φ vStar = pStar := huniq (Φ vStar) ⟨hmaps_to hvStar_mem,
      by simpa [Function.IsFixedPt] using (hsemiconj vStar).symm.trans (congr_arg Φ hvStar_fix.eq)⟩
    refine ⟨pStar, hpStar_mem, hpStar_fix, ⟨⟨hpStar_mem, hpStar_fix, fun U hU ↦ ?_⟩,
      Set.univ, Filter.univ_mem, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
    · have hU' : Φ ⁻¹' U ∈ nhds vStar := Φ.continuous.continuousAt (by rw [hv_eq]; exact hU)
      obtain ⟨V', hV', hV'_sub⟩ := hvStar_asymp.1.2.2 (Φ ⁻¹' U) hU'
      refine ⟨Φ.symm ⁻¹' V', Φ.symm.continuous.continuousAt
        (by rw [← hv_eq, Φ.symm_apply_apply]; exact hV'), fun z hz k ↦ ?_⟩
      have hv_mem : Φ.symm z ∈ Dynamics.orthantInterval ![true, false] aVec bVec := by
        rw [Dynamics.mem_orthantInterval_iff, Dynamics.orthantLE_true_false_iff_southEastLE,
          Dynamics.orthantLE_true_false_iff_southEastLE, Φ.apply_symm_apply]
        exact hz.1
      have hk := hV'_sub (Φ.symm z) ⟨hv_mem, hz.2⟩ k
      have hiter : T^[k] z = Φ (TVec^[k] (Φ.symm z)) := by
        simpa using (hsemiconj.iterate_right k (Φ.symm z)).symm
      rwa [Set.mem_preimage, ← hiter] at hk
    · have ht := (Φ.continuous.tendsto vStar).comp (hvStar_tend (Φ.symm z) (by
        rw [Dynamics.mem_orthantInterval_iff, Dynamics.orthantLE_true_false_iff_southEastLE,
          Dynamics.orthantLE_true_false_iff_southEastLE, Φ.apply_symm_apply]
        exact hz.1))
      have hiter : (fun k ↦ Φ (TVec^[k] (Φ.symm z))) = fun k ↦ T^[k] z := funext fun k ↦ by
        rw [hsemiconj.iterate_right k (Φ.symm z), Φ.apply_symm_apply]
      have ht' : Tendsto (fun k ↦ Φ (TVec^[k] (Φ.symm z))) atTop (nhds (Φ vStar)) := ht
      rwa [hiter, hv_eq] at ht'
    · have ht := (Φ.continuous.tendsto vStar).comp (hvStar_tend (Φ.symm z) (by
        rw [Dynamics.mem_orthantInterval_iff, Dynamics.orthantLE_true_false_iff_southEastLE,
          Dynamics.orthantLE_true_false_iff_southEastLE, Φ.apply_symm_apply]
        exact hz))
      have hiter : (fun k ↦ Φ (TVec^[k] (Φ.symm z))) = fun k ↦ T^[k] z := funext fun k ↦ by
        rw [hsemiconj.iterate_right k (Φ.symm z), Φ.apply_symm_apply]
      have ht' : Tendsto (fun k ↦ Φ (TVec^[k] (Φ.symm z))) atTop (nhds (Φ vStar)) := ht
      rwa [hiter, hv_eq] at ht'

/-- Planar South-East specialization of Theorem 4(i): forward-invariance of `southEastInterval a b`
under a competitive planar map `T` with `a ≤_se T a` and `T b ≤_se b`. -/
theorem theorem4_southEast_part1 {a b : ℝ × ℝ} {T : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn T (Dynamics.southEastInterval a b))
    (hcomp : Dynamics.IsCompetitiveOn T (Dynamics.southEastInterval a b))
    (hab_le : Dynamics.SouthEastLE a b) (hab_ne : a ≠ b)
    (ha : Dynamics.SouthEastLE a (T a)) (hb : Dynamics.SouthEastLE (T b) b) :
    IsInvariantSet T (Dynamics.southEastInterval a b) :=
  (theorem4_southEast_bundle hcont hcomp hab_le hab_ne ha hb).1

/-- Planar South-East specialization of Theorem 4(ii): existence of a fixed point in
`southEastInterval a b`. -/
theorem theorem4_southEast_part2 {a b : ℝ × ℝ} {T : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn T (Dynamics.southEastInterval a b))
    (hcomp : Dynamics.IsCompetitiveOn T (Dynamics.southEastInterval a b))
    (hab_le : Dynamics.SouthEastLE a b) (hab_ne : a ≠ b)
    (ha : Dynamics.SouthEastLE a (T a)) (hb : Dynamics.SouthEastLE (T b) b) :
    ∃ p ∈ Dynamics.southEastInterval a b, IsFixedPt T p :=
  (theorem4_southEast_bundle hcont hcomp hab_le hab_ne ha hb).2.1

/-- Planar South-East specialization of Theorem 4(iv): global attraction and relative asymptotic
stability on `southEastInterval a b` when the fixed point in `southEastInterval a b` is unique. -/
theorem theorem4_southEast_part4 {a b : ℝ × ℝ} {T : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn T (Dynamics.southEastInterval a b))
    (hcomp : Dynamics.IsCompetitiveOn T (Dynamics.southEastInterval a b))
    (hab_le : Dynamics.SouthEastLE a b) (hab_ne : a ≠ b)
    (ha : Dynamics.SouthEastLE a (T a)) (hb : Dynamics.SouthEastLE (T b) b)
    (huniq : ∃! pStar, pStar ∈ Dynamics.southEastInterval a b ∧ IsFixedPt T pStar) :
    ∃ pStar ∈ Dynamics.southEastInterval a b, IsFixedPt T pStar ∧
      IsRelativelyAsymptoticallyStableFixedPt T (Dynamics.southEastInterval a b) pStar ∧
      ∀ z ∈ Dynamics.southEastInterval a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar) :=
  (theorem4_southEast_bundle hcont hcomp hab_le hab_ne ha hb).2.2 huniq

end RelativeStabilityAndTheorem4

/-! ### Proposition 4: Dancer–Hess Order-Interval Trichotomy -/

section Proposition4DancerHess

/-- Proposition 4 (`\label{bas}`, lines 923–924), generalized-quadrant form: if `T` is continuous
and `σ`-order-preserving on `orthantInterval σ u₁ u₂` with no fixed points in
`orthantInterval σ u₁ u₂` other than `u₁` and `u₂`, then `interior (orthantInterval σ u₁ u₂)`
lies in `discreteBasin T u₁` or in `discreteBasin T u₂`. -/
theorem proposition4_orthant {n : ℕ} (σ : Fin n → Bool) {u₁ u₂ : Fin n → ℝ}
    (hle : Dynamics.OrthantLE σ u₁ u₂) {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (Dynamics.orthantInterval σ u₁ u₂))
    (hmono : Dynamics.IsOrthantMonotoneOn σ T (Dynamics.orthantInterval σ u₁ u₂))
    (hu₁ : IsFixedPt T u₁) (hu₂ : IsFixedPt T u₂)
    (hfix : ∀ z ∈ Dynamics.orthantInterval σ u₁ u₂, IsFixedPt T z → z = u₁ ∨ z = u₂) :
    interior (Dynamics.orthantInterval σ u₁ u₂) ⊆ Dynamics.discreteBasin T u₁ ∨
      interior (Dynamics.orthantInterval σ u₁ u₂) ⊆ Dynamics.discreteBasin T u₂ :=
  Dynamics.interior_orthantInterval_subset_discreteBasin_or σ hle hcont hmono hu₁ hu₂ hfix

/-- Proposition 4 (`\label{bas}`, lines 923–924), planar South-East form: if `T` is continuous
and competitive on `southEastInterval u₁ u₂` with no fixed points in `southEastInterval u₁ u₂`
other than `u₁` and `u₂`, then `interior (southEastInterval u₁ u₂)` lies in `discreteBasin T u₁`
or in `discreteBasin T u₂`. -/
theorem proposition4_southEast {u₁ u₂ : ℝ × ℝ}
    (hle : Dynamics.SouthEastLE u₁ u₂) {T : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn T (Dynamics.southEastInterval u₁ u₂))
    (hcomp : Dynamics.IsCompetitiveOn T (Dynamics.southEastInterval u₁ u₂))
    (hu₁ : IsFixedPt T u₁) (hu₂ : IsFixedPt T u₂)
    (hfix : ∀ z ∈ Dynamics.southEastInterval u₁ u₂, IsFixedPt T z → z = u₁ ∨ z = u₂) :
    interior (Dynamics.southEastInterval u₁ u₂) ⊆ Dynamics.discreteBasin T u₁ ∨
      interior (Dynamics.southEastInterval u₁ u₂) ⊆ Dynamics.discreteBasin T u₂ :=
  Dynamics.interior_southEastInterval_subset_discreteBasin_or hle hcont hcomp hu₁ hu₂ hfix

end Proposition4DancerHess

/-! ### Lemma 8 and Proposition 5 -/

section Lemma8AndProposition5

/-- Algebraic difference factorization `\eqref{XY}` (lines 940–945) for `opWSym θ L` on
`ℝ²≥₀`. -/
theorem opWSym_sub_factor {θ L x₁ y₁ x₂ y₂ : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (h1 : (x₁, y₁) ∈ R2Nonneg) (h2 : (x₂, y₂) ∈ R2Nonneg) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (opWSym θ L (x₁, y₁)).1 - (opWSym θ L (x₂, y₂)).1 =
        A * ((θ + y₂) * (x₁ - x₂) + (1 + x₂) * (y₂ - y₁)) ∧
      (opWSym θ L (x₁, y₁)).2 - (opWSym θ L (x₂, y₂)).2 =
        B * ((1 + y₂) * (x₂ - x₁) + (θ + x₂) * (y₁ - y₂)) := by
  rw [mem_r2Nonneg_iff] at h1 h2
  let D₁ := 1 + θ + x₁ + y₁
  let D₂ := 1 + θ + x₂ + y₂
  have hD₁ : 0 < D₁ := by dsimp [D₁]; linarith [h1.1, h1.2]
  have hD₂ : 0 < D₂ := by dsimp [D₂]; linarith [h2.1, h2.2]
  let A := (L / (D₁ * D₂)) * ((1 + x₁) / D₁ + (1 + x₂) / D₂)
  let B := (L / (D₁ * D₂)) * ((1 + y₁) / D₁ + (1 + y₂) / D₂)
  have hA : 0 < A := mul_pos (div_pos hL (mul_pos hD₁ hD₂))
    (add_pos (div_pos (by linarith [h1.1]) hD₁) (div_pos (by linarith [h2.1]) hD₂))
  have hB : 0 < B := mul_pos (div_pos hL (mul_pos hD₁ hD₂))
    (add_pos (div_pos (by linarith [h1.2]) hD₁) (div_pos (by linarith [h2.2]) hD₂))
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · simp only [opWSym_fst, div_pow]
    dsimp [A, D₁, D₂]
    field_simp [show 1 + θ + x₁ + y₁ ≠ 0 from hD₁.ne', show 1 + θ + x₂ + y₂ ≠ 0 from hD₂.ne']
    ring
  · simp only [opWSym_snd, div_pow]
    dsimp [B, D₁, D₂]
    field_simp [show 1 + θ + x₁ + y₁ ≠ 0 from hD₁.ne', show 1 + θ + x₂ + y₂ ≠ 0 from hD₂.ne']
    ring

/-- Lemma 8 (`\label{se}`, lines 930–932): for `θ > 0` and `L > 0`, `opWSym θ L` is competitive
(monotone with respect to the South-East ordering) on `R2Nonneg`. -/
theorem lemma8_isCompetitiveOn_r2Nonneg {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    Dynamics.IsCompetitiveOn (opWSym θ L) R2Nonneg := by
  rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hse
  obtain ⟨A, B, hA, hB, hX, hY⟩ := @opWSym_sub_factor θ L x₁ y₁ x₂ y₂ hθ hL h1 h2
  rw [mem_r2Nonneg_iff] at h2
  rw [Dynamics.southEastLE_iff] at hse ⊢
  have h1' : (θ + y₂) * (x₁ - x₂) + (1 + x₂) * (y₂ - y₁) ≤ 0 := by
    nlinarith [h2.1, h2.2, hse.1, hse.2]
  have h2' : 0 ≤ (1 + y₂) * (x₂ - x₁) + (θ + x₂) * (y₁ - y₂) := by
    nlinarith [h2.1, h2.2, hse.1, hse.2]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Lemma 8 (`\label{se}`, lines 930–932) on `R2Pos`: `opWSym θ L` is competitive on `R2Pos`. -/
theorem lemma8_isCompetitiveOn {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    Dynamics.IsCompetitiveOn (opWSym θ L) R2Pos := by
  intro z₁ h1 z₂ h2 hse
  rw [mem_r2Pos_iff] at h1 h2
  exact lemma8_isCompetitiveOn_r2Nonneg hθ hL
    ((mem_r2Nonneg_iff _).mpr ⟨h1.1.le, h1.2.le⟩)
    ((mem_r2Nonneg_iff _).mpr ⟨h2.1.le, h2.2.le⟩) hse

/-- Strict South-East monotonicity of `opWSym θ L` on `R2Pos`: if `z₁ ≤_se z₂` and `z₁ ≠ z₂`,
then `(W z₁).1 < (W z₂).1` and `(W z₂).2 < (W z₁).2`. -/
theorem lemma8_strictSouthEast {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {z₁ z₂ : ℝ × ℝ} (h1 : z₁ ∈ R2Pos) (h2 : z₂ ∈ R2Pos)
    (hse : Dynamics.SouthEastLE z₁ z₂) (hne : z₁ ≠ z₂) :
    (opWSym θ L z₁).1 < (opWSym θ L z₂).1 ∧ (opWSym θ L z₂).2 < (opWSym θ L z₁).2 := by
  rcases z₁ with ⟨x₁, y₁⟩
  rcases z₂ with ⟨x₂, y₂⟩
  rw [mem_r2Pos_iff] at h1 h2
  obtain ⟨A, B, hA, hB, hX, hY⟩ := @opWSym_sub_factor θ L x₁ y₁ x₂ y₂ hθ hL
    ((mem_r2Nonneg_iff _).mpr ⟨h1.1.le, h1.2.le⟩)
    ((mem_r2Nonneg_iff _).mpr ⟨h2.1.le, h2.2.le⟩)
  rw [Dynamics.southEastLE_iff] at hse
  have hstrict : x₁ < x₂ ∨ y₂ < y₁ := by
    by_contra hall
    push Not at hall
    exact hne (Prod.ext (le_antisymm hse.1 hall.1) (le_antisymm hall.2 hse.2))
  rcases hstrict with hx | hy
  · have h1' : (θ + y₂) * (x₁ - x₂) + (1 + x₂) * (y₂ - y₁) < 0 := by nlinarith [h2.1, h2.2, hse.2]
    have h2' : 0 < (1 + y₂) * (x₂ - x₁) + (θ + x₂) * (y₁ - y₂) := by nlinarith [h2.1, h2.2, hse.2]
    exact ⟨by nlinarith, by nlinarith⟩
  · have h1' : (θ + y₂) * (x₁ - x₂) + (1 + x₂) * (y₂ - y₁) < 0 := by nlinarith [h2.1, h2.2, hse.1]
    have h2' : 0 < (1 + y₂) * (x₂ - x₁) + (θ + x₂) * (y₁ - y₂) := by nlinarith [h2.1, h2.2, hse.1]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Fixed-point difference factorization `\eqref{AB}` (lines 999–1003) for `opWSym θ L`. -/
theorem opWSym_sub_fixedPt_factor {θ L a b x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (opWSym θ L (x, y)).1 - a = A * ((θ + b) * (x - a) + (1 + a) * (b - y)) ∧
      (opWSym θ L (x, y)).2 - b = -B * ((1 + b) * (x - a) + (θ + a) * (b - y)) := by
  rw [mem_r2Pos_iff] at hab hxy
  obtain ⟨A, B, hA, hB, hX, hY⟩ := @opWSym_sub_factor θ L x y a b hθ hL
    ((mem_r2Nonneg_iff _).mpr ⟨hxy.1.le, hxy.2.le⟩)
    ((mem_r2Nonneg_iff _).mpr ⟨hab.1.le, hab.2.le⟩)
  rw [congr_arg Prod.fst hfix] at hX
  rw [congr_arg Prod.snd hfix] at hY
  refine ⟨A, B, hA, hB, hX, ?_⟩
  linear_combination hY

/-- Sharp diagonal fixed-point difference factorization for `opWSym θ L`: at a diagonal fixed
point `(x₁, x₁) ∈ R2Pos`, the positive multipliers `A, B` satisfy `A < B` whenever `x < y`. -/
theorem opWSym_sub_diag_fixedPt_factor {θ L x₁ x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hx₁ : 0 < x₁) (hfix : IsFixedPt (opWSym θ L) (x₁, x₁)) (hxy : (x, y) ∈ R2Pos) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ (x < y → A < B) ∧
      (opWSym θ L (x, y)).1 - x₁ = A * ((θ + x₁) * (x - x₁) - (1 + x₁) * (y - x₁)) ∧
      (opWSym θ L (x, y)).2 - x₁ = B * ((θ + x₁) * (y - x₁) - (1 + x₁) * (x - x₁)) := by
  rw [mem_r2Pos_iff] at hxy
  generalize hD₁_eq : 1 + θ + x + y = D₁
  generalize hD₂_eq : 1 + θ + x₁ + x₁ = D₂
  have hD₁ : 0 < D₁ := by linarith [hxy.1, hxy.2]
  have hD₂ : 0 < D₂ := by linarith
  let A := (L / (D₁ * D₂)) * ((1 + x) / D₁ + (1 + x₁) / D₂)
  let B := (L / (D₁ * D₂)) * ((1 + y) / D₁ + (1 + x₁) / D₂)
  have hA : 0 < A := mul_pos (div_pos hL (mul_pos hD₁ hD₂))
    (add_pos (div_pos (by linarith [hxy.1]) hD₁) (div_pos (by linarith) hD₂))
  have hB : 0 < B := mul_pos (div_pos hL (mul_pos hD₁ hD₂))
    (add_pos (div_pos (by linarith [hxy.2]) hD₁) (div_pos (by linarith) hD₂))
  have hAB : x < y → A < B := fun hlt ↦
    mul_lt_mul_of_pos_left
      (add_lt_add_left (div_lt_div_of_pos_right (show 1 + x < 1 + y by linarith) hD₁)
        ((1 + x₁) / D₂))
      (div_pos hL (mul_pos hD₁ hD₂))
  refine ⟨A, B, hA, hB, hAB, ?_, ?_⟩
  · rw [show (opWSym θ L (x, y)).1 - x₁ =
        (opWSym θ L (x, y)).1 - (opWSym θ L (x₁, x₁)).1 by rw [congr_arg Prod.fst hfix]]
    simp only [opWSym_fst, hD₁_eq, hD₂_eq, div_pow]
    dsimp [A]
    field_simp [hD₁.ne', hD₂.ne']
    rw [← hD₁_eq, ← hD₂_eq]
    ring
  · rw [show (opWSym θ L (x, y)).2 - x₁ =
        (opWSym θ L (x, y)).2 - (opWSym θ L (x₁, x₁)).2 by rw [congr_arg Prod.snd hfix]]
    simp only [opWSym_snd, hD₁_eq, hD₂_eq, div_pow]
    dsimp [B]
    field_simp [hD₁.ne', hD₂.ne']
    rw [← hD₁_eq, ← hD₂_eq]
    ring

private lemma slope_ge_of_ge_one {θ a b : ℝ} (hθ0 : 0 < θ) (hθ1 : 1 ≤ θ)
    (ha : 0 < a) (hb : 0 < b) :
    (1 + b) / (θ + a) ≤ (θ + b) / (1 + a) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma slope_lt_of_lt_one {θ a b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ha : 0 < a) (hb : 0 < b) :
    (θ + b) / (1 + a) < (1 + b) / (θ + a) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Proposition 5(1) (`\label{hamma}`, line 955). -/
theorem proposition5_part1 {θ L a b x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hse : Dynamics.SouthEastLE (x, y) (a, b)) :
    Dynamics.SouthEastLE (opWSym θ L (x, y)) (a, b) := by
  simpa only [hfix.eq] using lemma8_isCompetitiveOn hθ hL hxy hab hse

/-- Proposition 5(2) (`\label{hamma}`, line 956). -/
theorem proposition5_part2 {θ L a b x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hse : Dynamics.SouthEastLE (a, b) (x, y)) :
    Dynamics.SouthEastLE (a, b) (opWSym θ L (x, y)) := by
  simpa only [hfix.eq] using lemma8_isCompetitiveOn hθ hL hab hxy hse

/-- Proposition 5(3a) (`\label{hamma}`, lines 959–960). -/
theorem proposition5_part3a {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (_hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hlo : b - (θ + b) / (1 + a) * (a - x) ≤ y)
    (hhi : y ≤ b - (1 + b) / (θ + a) * (a - x)) :
    Dynamics.NorthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨A, B, hA, hB, hX, hY⟩ := opWSym_sub_fixedPt_factor (by linarith) hL hab hfix hxy
  rw [mem_r2Pos_iff] at hab
  rw [Dynamics.northEastLE_iff]
  have hd1 : b - y ≤ (θ + b) / (1 + a) * (a - x) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  have hd2 : (1 + b) / (θ + a) * (a - x) ≤ b - y := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma opWSym_fixedPt_ge_one_setup {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos) :
    0 < a ∧ 0 < b ∧ (1 + b) / (θ + a) ≤ (θ + b) / (1 + a) ∧
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
        (opWSym θ L (x, y)).1 - a = A * ((θ + b) * (x - a) + (1 + a) * (b - y)) ∧
        (opWSym θ L (x, y)).2 - b = -B * ((1 + b) * (x - a) + (θ + a) * (b - y)) := by
  have hθ0 : 0 < θ := by linarith
  obtain ⟨ha, hb⟩ := (mem_r2Pos_iff _).mp hab
  exact ⟨ha, hb, slope_ge_of_ge_one hθ0 hθ ha hb,
    opWSym_sub_fixedPt_factor hθ0 hL hab hfix hxy⟩

/-- Proposition 5(3b) (`\label{hamma}`, lines 961–963). -/
theorem proposition5_part3b {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hlo : y ≤ b - (θ + b) / (1 + a) * (a - x)) :
    Dynamics.SouthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_ge_one_setup hθ hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd1 : (θ + b) / (1 + a) * (a - x) ≤ b - y := by linarith
  have hd2 : (1 + b) / (θ + a) * (a - x) ≤ b - y := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(3c) (`\label{hamma}`, lines 964–966). -/
theorem proposition5_part3c {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hhi : b - (1 + b) / (θ + a) * (a - x) ≤ y) :
    Dynamics.SouthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_ge_one_setup hθ hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd2 : b - y ≤ (1 + b) / (θ + a) * (a - x) := by linarith
  have hd1 : b - y ≤ (θ + b) / (1 + a) * (a - x) := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(3a') (`\label{hamma}`, lines 967–968). -/
theorem proposition5_part3a' {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (_hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hlo : b + (1 + b) / (θ + a) * (x - a) ≤ y)
    (hhi : y ≤ b + (θ + b) / (1 + a) * (x - a)) :
    Dynamics.NorthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨A, B, hA, hB, hX, hY⟩ := opWSym_sub_fixedPt_factor (by linarith) hL hab hfix hxy
  rw [mem_r2Pos_iff] at hab
  rw [Dynamics.northEastLE_iff]
  have hd1 : y - b ≤ (θ + b) / (1 + a) * (x - a) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  have hd2 : (1 + b) / (θ + a) * (x - a) ≤ y - b := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(3b') (`\label{hamma}`, lines 969–971). -/
theorem proposition5_part3b' {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hlo : y ≤ b + (1 + b) / (θ + a) * (x - a)) :
    Dynamics.SouthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_ge_one_setup hθ hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd2 : y - b ≤ (1 + b) / (θ + a) * (x - a) := by linarith
  have hd1 : y - b ≤ (θ + b) / (1 + a) * (x - a) := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(3c') (`\label{hamma}`, lines 972–974). -/
theorem proposition5_part3c' {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hhi : b + (θ + b) / (1 + a) * (x - a) ≤ y) :
    Dynamics.SouthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_ge_one_setup hθ hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd1 : (θ + b) / (1 + a) * (x - a) ≤ y - b := by linarith
  have hd2 : (1 + b) / (θ + a) * (x - a) ≤ y - b := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(4a) (`\label{hamma}`, lines 978–979). -/
theorem proposition5_part4a {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (_hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hlo : b - (1 + b) / (θ + a) * (a - x) ≤ y)
    (hhi : y ≤ b - (θ + b) / (1 + a) * (a - x)) :
    Dynamics.NorthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨A, B, hA, hB, hX, hY⟩ := opWSym_sub_fixedPt_factor hθ0 hL hab hfix hxy
  rw [mem_r2Pos_iff] at hab
  rw [Dynamics.northEastLE_iff]
  have hd1 : (θ + b) / (1 + a) * (a - x) ≤ b - y := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  have hd2 : b - y ≤ (1 + b) / (θ + a) * (a - x) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma opWSym_fixedPt_lt_one_setup {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hL : 0 < L) (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b))
    (hxy : (x, y) ∈ R2Pos) :
    0 < a ∧ 0 < b ∧ (θ + b) / (1 + a) < (1 + b) / (θ + a) ∧
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
        (opWSym θ L (x, y)).1 - a = A * ((θ + b) * (x - a) + (1 + a) * (b - y)) ∧
        (opWSym θ L (x, y)).2 - b = -B * ((1 + b) * (x - a) + (θ + a) * (b - y)) := by
  obtain ⟨ha, hb⟩ := (mem_r2Pos_iff _).mp hab
  exact ⟨ha, hb, slope_lt_of_lt_one hθ0 hθ1 ha hb,
    opWSym_sub_fixedPt_factor hθ0 hL hab hfix hxy⟩

/-- Proposition 5(4b) (`\label{hamma}`, lines 980–982). -/
theorem proposition5_part4b {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hlo : y ≤ b - (1 + b) / (θ + a) * (a - x)) :
    Dynamics.SouthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_lt_one_setup hθ0 hθ1 hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd2 : (1 + b) / (θ + a) * (a - x) ≤ b - y := by linarith
  have hd1 : (θ + b) / (1 + a) * (a - x) ≤ b - y := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(4c) (`\label{hamma}`, lines 983–985). -/
theorem proposition5_part4c {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hhi : b - (θ + b) / (1 + a) * (a - x) ≤ y) :
    Dynamics.SouthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_lt_one_setup hθ0 hθ1 hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd1 : b - y ≤ (θ + b) / (1 + a) * (a - x) := by linarith
  have hd2 : b - y ≤ (1 + b) / (θ + a) * (a - x) := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(4a') (`\label{hamma}`, lines 986–987). -/
theorem proposition5_part4a' {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (_hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hlo : b + (θ + b) / (1 + a) * (x - a) ≤ y)
    (hhi : y ≤ b + (1 + b) / (θ + a) * (x - a)) :
    Dynamics.NorthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨A, B, hA, hB, hX, hY⟩ := opWSym_sub_fixedPt_factor hθ0 hL hab hfix hxy
  rw [mem_r2Pos_iff] at hab
  rw [Dynamics.northEastLE_iff]
  have hd1 : (θ + b) / (1 + a) * (x - a) ≤ y - b := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  have hd2 : y - b ≤ (1 + b) / (θ + a) * (x - a) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(4b') (`\label{hamma}`, lines 988–990). -/
theorem proposition5_part4b' {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hlo : y ≤ b + (θ + b) / (1 + a) * (x - a)) :
    Dynamics.SouthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_lt_one_setup hθ0 hθ1 hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd1 : y - b ≤ (θ + b) / (1 + a) * (x - a) := by linarith
  have hd2 : y - b ≤ (1 + b) / (θ + a) * (x - a) := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(4c') (`\label{hamma}`, lines 991–993). -/
theorem proposition5_part4c' {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hhi : b + (1 + b) / (θ + a) * (x - a) ≤ y) :
    Dynamics.SouthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_lt_one_setup hθ0 hθ1 hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd2 : (1 + b) / (θ + a) * (x - a) ≤ y - b := by linarith
  have hd1 : (θ + b) / (1 + a) * (x - a) ≤ y - b := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

end Lemma8AndProposition5

end Papers.arxiv_2402_15479
