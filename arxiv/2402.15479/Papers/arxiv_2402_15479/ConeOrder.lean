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

public import Mathlib.Analysis.Convex.Cone.Basic
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder
public import Papers.arxiv_2402_15479.Defs

import Mathlib.Order.Zorn
import PaperLib.Dynamics.FixedPoints.EuclideanDegree
import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Cone-Induced Partial Orders, Relative Stability, and the Kulenović–Merino Bundle

Supporting definitions and proofs for Section 3.4.4 (`arXiv:2402.15479v1`, lines 907–918) of
U. R. Olimov and U. A. Rozikov, *Dynamical systems of an infinite-dimensional non-linear operator*,
proved under standard Lean axioms:

- Relative Lyapunov and asymptotic stability (`IsRelativelyStableFixedPt`,
  `IsRelativelyAsymptoticallyStableFixedPt`).
- Partial orders and order intervals induced by a closed pointed convex cone
  `P : ProperCone ℝ (Fin n → ℝ)` (`ConeLE`, `ConeLT`, `ConeStrongLT`, `coneInterval`,
  `IsConeMonotoneOn`, `IsStronglyConeMonotoneOn`), together with the generalized orthant cone
  `orthantProperCone`.
- The general closed-salient-cone Kulenović–Merino order-interval theorem bundle
  (`theorem4_cone_bundle`), instantiated in `Papers.arxiv_2402_15479.LimitPoints`.
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function PaperLib

section RelativeStabilityAndConeOrder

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

theorem isRelativelyAsymptoticallyStableFixedPt_iff {X : Type*} [TopologicalSpace X]
    {T : X → X} {R' : Set X} {xBar : X} :
    IsRelativelyAsymptoticallyStableFixedPt T R' xBar ↔
      IsRelativelyStableFixedPt T R' xBar ∧
        ∃ W ∈ nhds xBar, ∀ x ∈ R' ∩ W, Tendsto (fun n ↦ T^[n] x) atTop (nhds xBar) :=
  Iff.rfl

/-- Partial order induced by a closed pointed convex cone `P` on `Fin n → ℝ`:
`x ≤_P y ↔ y - x ∈ P`. -/
@[expose] def ConeLE {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (x y : Fin n → ℝ) : Prop :=
  y - x ∈ P

/-- Strict partial order induced by `P`: `x <_P y ↔ x ≤_P y ∧ x ≠ y`. -/
@[expose] def ConeLT {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (x y : Fin n → ℝ) : Prop :=
  ConeLE P x y ∧ x ≠ y

/-- Strong cone order induced by `P`: `x ≪_P y ↔ y - x ∈ interior (P : Set (Fin n → ℝ))`. -/
@[expose] def ConeStrongLT {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (x y : Fin n → ℝ) : Prop :=
  y - x ∈ interior (P : Set (Fin n → ℝ))

/-- Closed order interval `[[a, b]] = {z | a ≤_P z ∧ z ≤_P b}` in `(Fin n → ℝ, ≤_P)`. -/
@[expose] def coneInterval {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ))
    (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z : Fin n → ℝ | ConeLE P a z ∧ ConeLE P z b}

/-- `T` is `P`-order-preserving (monotone) on `s` if `x ≤_P y → T x ≤_P T y` on `s`. -/
@[expose] def IsConeMonotoneOn {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ))
    (T : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ConeLE P x y → ConeLE P (T x) (T y)

/-- `T` is strongly `P`-order-preserving on `s` if `x <_P y → T x ≪_P T y` on `s`. -/
@[expose] def IsStronglyConeMonotoneOn {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ))
    (T : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ConeLT P x y → ConeStrongLT P (T x) (T y)

@[simp]
lemma mem_coneInterval_iff {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (a b z : Fin n → ℝ) :
    z ∈ coneInterval P a b ↔ ConeLE P a z ∧ ConeLE P z b :=
  Iff.rfl

lemma coneLE_refl {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    ConeLE P x x := by
  change x - x ∈ (P : Set (Fin n → ℝ))
  rw [sub_self]
  exact P.zero_mem

lemma coneLE_trans {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)} {x y z : Fin n → ℝ}
    (hxy : ConeLE P x y) (hyz : ConeLE P y z) : ConeLE P x z := by
  change z - x ∈ P
  have h : z - x = (z - y) + (y - x) := by abel
  rw [h]
  exact P.add_mem hyz hxy

lemma coneLE_antisymm {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    (hsal : ∀ x ∈ P, -x ∈ P → x = 0) {x y : Fin n → ℝ}
    (hxy : ConeLE P x y) (hyx : ConeLE P y x) : x = y := by
  change x - y ∈ (P : Set (Fin n → ℝ)) at hyx
  have hneg : -(y - x) ∈ (P : Set (Fin n → ℝ)) := by rwa [neg_sub]
  exact (sub_eq_zero.mp (hsal (y - x) hxy hneg)).symm

lemma coneStrongLT_coneLE {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)} {x y : Fin n → ℝ}
    (h : ConeStrongLT P x y) : ConeLE P x y :=
  interior_subset h

lemma coneStrongLT_ne {n : ℕ} (hn : n ≠ 0) {P : ProperCone ℝ (Fin n → ℝ)}
    (hsal : ∀ x ∈ P, -x ∈ P → x = 0) {x y : Fin n → ℝ}
    (h : ConeStrongLT P x y) : x ≠ y := by
  intro heq
  subst heq
  have h0 : (0 : Fin n → ℝ) ∈ interior (P : Set (Fin n → ℝ)) := by
    simpa only [ConeStrongLT, sub_self] using h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let v : Fin n → ℝ := Pi.single i₀ (r / 2)
  have hv_norm : ‖v‖ < r := by
    simp only [v, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hv_mem : v ∈ (P : Set (Fin n → ℝ)) := interior_subset (hball (by simpa using hv_norm))
  have hnv_mem : -v ∈ (P : Set (Fin n → ℝ)) :=
    interior_subset (hball (by simpa [norm_neg] using hv_norm))
  have hv0 : v = 0 := hsal v hv_mem hnv_mem
  have : v i₀ = 0 := congrFun hv0 i₀
  simp only [v, Pi.single_eq_same] at this
  linarith

lemma IsStronglyConeMonotoneOn.isConeMonotoneOn {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (h : IsStronglyConeMonotoneOn P T s) : IsConeMonotoneOn P T s := fun x hx y hy hxy ↦ by
  by_cases heq : x = y
  · subst heq; exact coneLE_refl P (T x)
  · exact coneStrongLT_coneLE (h hx hy ⟨hxy, heq⟩)

/-- Generalized orthant `Dynamics.orthantCone σ` packaged as a `ProperCone ℝ (Fin n → ℝ)`. -/
@[expose] def orthantProperCone {n : ℕ} (σ : Fin n → Bool) : ProperCone ℝ (Fin n → ℝ) where
  carrier := Dynamics.orthantCone σ
  add_mem' := Dynamics.add_mem_orthantCone
  zero_mem' := Dynamics.zero_mem_orthantCone σ
  smul_mem' c _ hx := Dynamics.smul_mem_orthantCone c.2 hx
  isClosed' := Dynamics.isClosed_orthantCone σ

lemma orthantProperCone_salient {n : ℕ} (σ : Fin n → Bool) :
    ∀ x ∈ orthantProperCone σ, -x ∈ orthantProperCone σ → x = 0 := by
  intro x hx hnx
  change x ∈ Dynamics.orthantCone σ at hx
  change -x ∈ Dynamics.orthantCone σ at hnx
  have h1 : Dynamics.OrthantLE σ 0 x := by
    change x - 0 ∈ Dynamics.orthantCone σ
    rwa [sub_zero]
  have h2 : Dynamics.OrthantLE σ x 0 := by
    change 0 - x ∈ Dynamics.orthantCone σ
    rwa [zero_sub]
  exact (Dynamics.OrthantLE.antisymm h1 h2).symm

private lemma isClosed_coneInterval {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (a b : Fin n → ℝ) :
    IsClosed (coneInterval P a b) := by
  have heq : coneInterval P a b =
      (fun z ↦ z - a) ⁻¹' (P : Set (Fin n → ℝ)) ∩
        (fun z ↦ b - z) ⁻¹' (P : Set (Fin n → ℝ)) := rfl
  rw [heq]
  exact (P.isClosed.preimage (continuous_id.sub continuous_const)).inter
    (P.isClosed.preimage (continuous_const.sub continuous_id))

private lemma convex_coneInterval {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (a b : Fin n → ℝ) :
    Convex ℝ (coneInterval P a b) := by
  intro x hx y hy u v hu hv huv
  refine ⟨?_, ?_⟩
  · change (u • x + v • y) - a ∈ P
    have h : (u • x + v • y) - a = u • (x - a) + v • (y - a) := by
      calc
        u • x + v • y - a = u • x + v • y - (u + v) • a := by rw [huv, one_smul]
        _ = u • (x - a) + v • (y - a) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [h]
    exact P.add_mem (P.smul_mem hx.1 hu) (P.smul_mem hy.1 hv)
  · change b - (u • x + v • y) ∈ P
    have h : b - (u • x + v • y) = u • (b - x) + v • (b - y) := by
      calc
        b - (u • x + v • y) = (u + v) • b - (u • x + v • y) := by rw [huv, one_smul]
        _ = u • (b - x) + v • (b - y) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [h]
    exact P.add_mem (P.smul_mem hx.2 hu) (P.smul_mem hy.2 hv)

private lemma isCompact_coneInterval {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    (hsal : ∀ x ∈ P, -x ∈ P → x = 0) (a b : Fin n → ℝ) :
    IsCompact (coneInterval P a b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_coneInterval P a b) ?_
  by_contra hnb
  have hseq : ∀ m : ℕ, ∃ z ∈ coneInterval P a b, (m : ℝ) + 1 ≤ ‖z - a‖ := by
    intro m
    rw [Metric.isBounded_iff_subset_closedBall a] at hnb
    push Not at hnb
    obtain ⟨z, hz, hlt⟩ := Set.not_subset.mp (hnb ((m : ℝ) + 1))
    have hgt : (m : ℝ) + 1 < ‖z - a‖ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hlt
    exact ⟨z, hz, hgt.le⟩
  choose z hz_mem hz_norm using hseq
  let r : ℕ → ℝ := fun m ↦ ‖z m - a‖
  have hr_pos : ∀ m, 0 < r m := fun m ↦ lt_of_lt_of_le (by positivity) (hz_norm m)
  let u : ℕ → Fin n → ℝ := fun m ↦ (r m)⁻¹ • (z m - a)
  have hu_sphere : ∀ m, u m ∈ Metric.sphere (0 : Fin n → ℝ) 1 := fun m ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hr_pos m))]
    exact inv_mul_cancel₀ (hr_pos m).ne'
  obtain ⟨uStar, huStar_sphere, φ, hφ_strict, hu_tend⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq hu_sphere
  have huStar_P : uStar ∈ (P : Set (Fin n → ℝ)) :=
    P.isClosed.mem_of_tendsto hu_tend (Eventually.of_forall fun m ↦
      P.smul_mem (hz_mem (φ m)).1 (inv_pos.mpr (hr_pos (φ m))).le)
  have hinv_tend : Tendsto (fun m ↦ (r (φ m))⁻¹) atTop (nhds 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    rw [tendsto_atTop_atTop]
    intro C
    obtain ⟨M, hM⟩ := exists_nat_gt C
    refine ⟨M, fun m hm ↦ ?_⟩
    have hm_le : (M : ℝ) ≤ (φ m : ℝ) + 1 :=
      (Nat.cast_le.mpr (hm.trans (hφ_strict.id_le m))).trans (le_add_of_nonneg_right zero_le_one)
    exact (le_of_lt hM).trans (hm_le.trans (hz_norm (φ m)))
  have hneg_seq : ∀ m, (r (φ m))⁻¹ • (b - a) - u (φ m) ∈ (P : Set (Fin n → ℝ)) := fun m ↦ by
    have h : (r (φ m))⁻¹ • (b - a) - u (φ m) = (r (φ m))⁻¹ • (b - z (φ m)) := by
      simp only [u, ← smul_sub]
      congr 1
      abel
    rw [h]
    exact P.smul_mem (hz_mem (φ m)).2 (inv_pos.mpr (hr_pos (φ m))).le
  have hneg_tend : Tendsto (fun m ↦ (r (φ m))⁻¹ • (b - a) - u (φ m)) atTop (nhds (-uStar)) := by
    have hu_tend' : Tendsto (fun m ↦ u (φ m)) atTop (nhds uStar) := hu_tend
    simpa only [zero_smul, zero_sub] using (hinv_tend.smul_const (b - a)).sub hu_tend'
  have hnuStar_P : -uStar ∈ (P : Set (Fin n → ℝ)) :=
    P.isClosed.mem_of_tendsto hneg_tend (Eventually.of_forall hneg_seq)
  have huStar_zero : uStar = 0 := hsal uStar huStar_P hnuStar_P
  simp only [Metric.mem_sphere, dist_zero_right, huStar_zero, norm_zero] at huStar_sphere
  linarith

private lemma cone_sandwich_ball {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    (hsal : ∀ x ∈ P, -x ∈ P → x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z y w : Fin n → ℝ, dist z 0 < δ → dist w 0 < δ →
      ConeLE P z y → ConeLE P y w → dist y 0 < ε := by
  by_contra hno
  push Not at hno
  have hseq : ∀ m : ℕ, ∃ z y w : Fin n → ℝ, dist z 0 < ((m : ℝ) + 1)⁻¹ ∧
      dist w 0 < ((m : ℝ) + 1)⁻¹ ∧ ConeLE P z y ∧ ConeLE P y w ∧ ε ≤ dist y 0 :=
    fun m ↦ hno ((m : ℝ) + 1)⁻¹ (by positivity)
  choose z y w hz hw hzy hyw hy_eps using hseq
  let r : ℕ → ℝ := fun m ↦ ‖y m‖
  have hr_ge : ∀ m, ε ≤ r m := fun m ↦ by simpa [r, dist_zero_right] using hy_eps m
  have hr_pos : ∀ m, 0 < r m := fun m ↦ hε.trans_le (hr_ge m)
  let u : ℕ → Fin n → ℝ := fun m ↦ (r m)⁻¹ • y m
  have hu_sphere : ∀ m, u m ∈ Metric.sphere (0 : Fin n → ℝ) 1 := fun m ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hr_pos m))]
    exact inv_mul_cancel₀ (hr_pos m).ne'
  obtain ⟨uStar, huStar_sphere, φ, hφ_strict, hu_tend⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq hu_sphere
  have hinv_z : Tendsto (fun m ↦ (r (φ m))⁻¹ • z (φ m)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun m : ℕ ↦ ε⁻¹ * ((φ m : ℝ) + 1)⁻¹)
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr_pos (φ m)))]
      exact mul_le_mul (inv_anti₀ hε (hr_ge (φ m)))
        (by simpa [dist_zero_right] using (hz (φ m)).le) (norm_nonneg _) (by positivity)
    · have h0 : Tendsto (fun m : ℕ ↦ ε⁻¹ * ((φ m : ℝ) + 1)⁻¹) atTop (nhds (ε⁻¹ * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp
            hφ_strict.tendsto_atTop)))
      simpa using h0
  have hinv_w : Tendsto (fun m ↦ (r (φ m))⁻¹ • w (φ m)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun m : ℕ ↦ ε⁻¹ * ((φ m : ℝ) + 1)⁻¹)
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr_pos (φ m)))]
      exact mul_le_mul (inv_anti₀ hε (hr_ge (φ m)))
        (by simpa [dist_zero_right] using (hw (φ m)).le) (norm_nonneg _) (by positivity)
    · have h0 : Tendsto (fun m : ℕ ↦ ε⁻¹ * ((φ m : ℝ) + 1)⁻¹) atTop (nhds (ε⁻¹ * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp
            hφ_strict.tendsto_atTop)))
      simpa using h0
  have huStar_P : uStar ∈ (P : Set (Fin n → ℝ)) := by
    have ht : Tendsto (fun m ↦ u (φ m) - (r (φ m))⁻¹ • z (φ m)) atTop (nhds (uStar - 0)) :=
      hu_tend.sub hinv_z
    rw [sub_zero] at ht
    exact P.isClosed.mem_of_tendsto ht (Eventually.of_forall fun m ↦ by
      have h : u (φ m) - (r (φ m))⁻¹ • z (φ m) = (r (φ m))⁻¹ • (y (φ m) - z (φ m)) := by
        simp only [u, ← smul_sub]
      rw [h]
      exact P.smul_mem (hzy (φ m)) (inv_pos.mpr (hr_pos (φ m))).le)
  have hnuStar_P : -uStar ∈ (P : Set (Fin n → ℝ)) := by
    have ht : Tendsto (fun m ↦ (r (φ m))⁻¹ • w (φ m) - u (φ m)) atTop (nhds (0 - uStar)) :=
      hinv_w.sub hu_tend
    rw [zero_sub] at ht
    exact P.isClosed.mem_of_tendsto ht (Eventually.of_forall fun m ↦ by
      have h : (r (φ m))⁻¹ • w (φ m) - u (φ m) = (r (φ m))⁻¹ • (w (φ m) - y (φ m)) := by
        simp only [u, ← smul_sub]
      rw [h]
      exact P.smul_mem (hyw (φ m)) (inv_pos.mpr (hr_pos (φ m))).le)
  have huStar_zero : uStar = 0 := hsal uStar huStar_P hnuStar_P
  simp only [Metric.mem_sphere, dist_zero_right, huStar_zero, norm_zero] at huStar_sphere
  linarith

private lemma tendsto_of_coneLE_mono_bdd {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    (hsal : ∀ x ∈ P, -x ∈ P → x = 0) {a b : Fin n → ℝ} {u : ℕ → Fin n → ℝ}
    (hmem : ∀ k, u k ∈ coneInterval P a b)
    (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → ConeLE P (u k) (u m)) :
    ∃ p ∈ coneInterval P a b, Tendsto u atTop (nhds p) ∧ ∀ k, ConeLE P (u k) p := by
  obtain ⟨p, hp_mem, φ, hφ, hu_tend⟩ := (isCompact_coneInterval hsal a b).tendsto_subseq hmem
  have hle_p : ∀ k, ConeLE P (u k) p := fun k ↦ by
    have ht : Tendsto (fun m ↦ u (φ m) - u k) atTop (nhds (p - u k)) :=
      hu_tend.sub tendsto_const_nhds
    refine P.isClosed.mem_of_tendsto ht ?_
    rw [eventually_atTop]
    refine ⟨k, fun m hm ↦ hmono (hm.trans (hφ.id_le m))⟩
  refine ⟨p, hp_mem, ?_, hle_p⟩
  rw [Metric.tendsto_atTop]
  by_contra hnt
  push Not at hnt
  obtain ⟨ε, hε, hfreq⟩ := hnt
  choose ψ hψ_ge hψ_dist using fun N : ℕ ↦ hfreq N
  let α : ℕ → ℕ := Nat.rec (ψ 0) (fun _ k ↦ ψ (k + 1))
  have hα_strict : StrictMono α := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (hψ_ge (α k + 1))
  have hα_dist : ∀ k, ε ≤ dist (u (α k)) p := fun k ↦ by
    cases k with
    | zero => exact hψ_dist 0
    | succ k => exact hψ_dist (α k + 1)
  obtain ⟨q, _, γ, hγ, hq_tend⟩ :=
    (isCompact_coneInterval hsal a b).tendsto_subseq (fun k ↦ hmem (α k))
  have hqp_dist : ε ≤ dist q p := by
    have hlim : Tendsto (fun k ↦ dist (u (α (γ k))) p) atTop (nhds (dist q p)) :=
      hq_tend.dist tendsto_const_nhds
    exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hα_dist (γ k))
  have hpq : ConeLE P p q := by
    have hsub : ∀ k, ConeLE P (u (φ k)) q := fun k ↦ by
      have ht : Tendsto (fun m ↦ u (α (γ m)) - u (φ k)) atTop (nhds (q - u (φ k))) :=
        hq_tend.sub tendsto_const_nhds
      refine P.isClosed.mem_of_tendsto ht ?_
      have hev : ∀ᶠ m in atTop, φ k ≤ α (γ m) :=
        (hα_strict.comp hγ).tendsto_atTop.eventually_ge_atTop (φ k)
      exact hev.mono fun m hm ↦ hmono hm
    have ht : Tendsto (fun k ↦ q - u (φ k)) atTop (nhds (q - p)) :=
      tendsto_const_nhds.sub hu_tend
    exact P.isClosed.mem_of_tendsto ht (Eventually.of_forall hsub)
  have hqp : ConeLE P q p := by
    have ht : Tendsto (fun k ↦ p - u (α (γ k))) atTop (nhds (p - q)) :=
      tendsto_const_nhds.sub hq_tend
    exact P.isClosed.mem_of_tendsto ht (Eventually.of_forall fun k ↦ hle_p (α (γ k)))
  have heq : p = q := coneLE_antisymm hsal hpq hqp
  rw [heq, dist_self] at hqp_dist
  linarith

private lemma tendsto_of_coneLE_anti_bdd {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    (hsal : ∀ x ∈ P, -x ∈ P → x = 0) {a b : Fin n → ℝ} {v : ℕ → Fin n → ℝ}
    (hmem : ∀ k, v k ∈ coneInterval P a b)
    (hanti : ∀ ⦃k m : ℕ⦄, k ≤ m → ConeLE P (v m) (v k)) :
    ∃ q ∈ coneInterval P a b, Tendsto v atTop (nhds q) ∧ ∀ k, ConeLE P q (v k) := by
  have hmem' : ∀ k, -v k ∈ coneInterval P (-b) (-a) := fun k ↦ by
    refine ⟨?_, ?_⟩
    · change -v k - (-b) ∈ P
      simpa only [ConeLE, neg_sub_neg] using (hmem k).2
    · change -a - (-v k) ∈ P
      simpa only [ConeLE, neg_sub_neg] using (hmem k).1
  have hmono' : ∀ ⦃k m : ℕ⦄, k ≤ m → ConeLE P (-v k) (-v m) := fun k m hkm ↦ by
    change -v m - (-v k) ∈ P
    simpa only [ConeLE, neg_sub_neg] using hanti hkm
  obtain ⟨p, hp_mem, hp_tend, hp_ge⟩ := tendsto_of_coneLE_mono_bdd hsal hmem' hmono'
  refine ⟨-p, ⟨?_, ?_⟩, ?_, fun k ↦ ?_⟩
  · change -p - a ∈ P
    have h : -p - a = -a - p := by abel
    rw [h]; exact hp_mem.2
  · change b - (-p) ∈ P
    have h : b - (-p) = p - (-b) := by abel
    rw [h]; exact hp_mem.1
  · have h : Tendsto (fun k ↦ -(-v k)) atTop (nhds (-p)) := hp_tend.neg
    simpa only [neg_neg] using h
  · change v k - (-p) ∈ P
    have h : v k - (-p) = p - (-v k) := by abel
    rw [h]; exact hp_ge k

private lemma isFixedPt_of_tendsto_coneInterval {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    {a b : Fin n → ℝ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (coneInterval P a b)) {x p : Fin n → ℝ}
    (hmem : ∀ k, T^[k] x ∈ coneInterval P a b) (hp : p ∈ coneInterval P a b)
    (htend : Tendsto (fun k ↦ T^[k] x) atTop (nhds p)) :
    IsFixedPt T p := by
  have hwithin : Tendsto (fun k ↦ T^[k] x) atTop (nhdsWithin p (coneInterval P a b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hmem)
  have hT : Tendsto (fun k ↦ T (T^[k] x)) atTop (nhds (T p)) := (hcont p hp).tendsto.comp hwithin
  have hshift : Tendsto (fun k ↦ T (T^[k] x)) atTop (nhds p) := by
    simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr htend
  exact tendsto_nhds_unique hT hshift

private lemma continuousAt_iterate_within_coneInterval {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    {a b p : Fin n → ℝ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (coneInterval P a b))
    (hmaps : MapsTo T (coneInterval P a b) (coneInterval P a b)) (hp : p ∈ coneInterval P a b)
    (_hfix : IsFixedPt T p) (k : ℕ) :
    ContinuousWithinAt (T^[k]) (coneInterval P a b) p := by
  induction k with
  | zero => exact continuousWithinAt_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (hcont (T^[k] p) (hmaps.iterate k hp)).comp ih fun x hx ↦ hmaps.iterate k hx

private lemma isConeMonotoneOn_iterate {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    {a b : Fin n → ℝ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hmaps : MapsTo T (coneInterval P a b) (coneInterval P a b))
    (hmono : IsConeMonotoneOn P T (coneInterval P a b)) (k : ℕ) :
    IsConeMonotoneOn P (T^[k]) (coneInterval P a b) := by
  induction k with
  | zero => intro x _ y _ hxy; exact hxy
  | succ k ih =>
    intro x hx y hy hxy
    simp only [Function.iterate_succ_apply']
    exact hmono (hmaps.iterate k hx) (hmaps.iterate k hy) (ih hx hy hxy)

private lemma isRelativelyStableFixedPt_coneInterval_of_traps {n : ℕ}
    {P : ProperCone ℝ (Fin n → ℝ)} (hsal : ∀ x ∈ P, -x ∈ P → x = 0)
    {a b p : Fin n → ℝ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (coneInterval P a b))
    (hmaps : MapsTo T (coneInterval P a b) (coneInterval P a b))
    (hp : p ∈ coneInterval P a b) (hfix : IsFixedPt T p)
    (htrap : ∀ δ > 0, ∃ (K : ℕ) (z w : ℕ → Fin n → ℝ),
      (∀ k ≥ K, dist (z k) p < δ) ∧ (∀ k ≥ K, dist (w k) p < δ) ∧
      ∃ V ∈ nhds p, ∀ x ∈ coneInterval P a b ∩ V, ∀ k ≥ K,
        ConeLE P (z k) (T^[k] x) ∧ ConeLE P (T^[k] x) (w k)) :
    IsRelativelyStableFixedPt T (coneInterval P a b) p := by
  refine ⟨hp, hfix, fun U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
  obtain ⟨δ, hδ, hsand⟩ := cone_sandwich_ball hsal hε
  obtain ⟨K, z, w, hz_dist, hw_dist, V₀, hV₀, htrap_V₀⟩ := htrap δ hδ
  have hfin : ∀ j : {j // j ∈ Finset.range K},
      ∃ Vj ∈ nhds p, ∀ x ∈ coneInterval P a b ∩ Vj, T^[j.1] x ∈ Metric.ball p ε := by
    rintro ⟨j, _⟩
    have hc := continuousAt_iterate_within_coneInterval hcont hmaps hp hfix j
    have hpre : (T^[j]) ⁻¹' Metric.ball p ε ∈ nhdsWithin p (coneInterval P a b) :=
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
  · have hx_mem : x ∈ coneInterval P a b ∩ Vj ⟨k, Finset.mem_range.mpr hk⟩ :=
      ⟨hx.1, Set.mem_iInter.mp hx.2.2 _⟩
    exact hVj_mem ⟨k, Finset.mem_range.mpr hk⟩ x hx_mem
  · push Not at hk
    obtain ⟨hzk, hwk⟩ := htrap_V₀ x ⟨hx.1, hx.2.1⟩ k hk
    have hzd : dist (z k - p) 0 < δ := by simpa [dist_zero_right, dist_eq_norm] using hz_dist k hk
    have hwd : dist (w k - p) 0 < δ := by simpa [dist_zero_right, dist_eq_norm] using hw_dist k hk
    have hzy : ConeLE P (z k - p) (T^[k] x - p) := by
      change (T^[k] x - p) - (z k - p) ∈ P
      simpa only [ConeLE, sub_sub_sub_cancel_right] using hzk
    have hyw : ConeLE P (T^[k] x - p) (w k - p) := by
      change (w k - p) - (T^[k] x - p) ∈ P
      simpa only [ConeLE, sub_sub_sub_cancel_right] using hwk
    have hres := hsand (z k - p) (T^[k] x - p) (w k - p) hzd hwd hzy hyw
    simpa [Metric.mem_ball, dist_eq_norm] using hres

private lemma coneStrongLT_of_coneStrongLT_of_coneLE {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    {x y z : Fin n → ℝ} (hxy : ConeStrongLT P x y) (hyz : ConeLE P y z) :
    ConeStrongLT P x z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (y - x) hxy
  refine mem_interior.mpr ⟨Metric.ball (z - x) r, fun w hw ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr⟩
  have hwy : w - (z - y) ∈ Metric.ball (y - x) r := by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have h : w - (z - y) - (y - x) = w - (z - x) := by abel
    rwa [h]
  have h1 : w - (z - y) ∈ (P : Set (Fin n → ℝ)) := interior_subset (hball hwy)
  have h2 : w = (z - y) + (w - (z - y)) := by abel
  rw [h2]
  exact P.add_mem hyz h1

private lemma isOpen_coneStrongLT_left {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (w : Fin n → ℝ) :
    IsOpen {x : Fin n → ℝ | ConeStrongLT P x w} :=
  isOpen_interior.preimage (continuous_const.sub continuous_id)

private lemma isOpen_coneStrongLT_right {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (w : Fin n → ℝ) :
    IsOpen {x : Fin n → ℝ | ConeStrongLT P w x} :=
  isOpen_interior.preimage (continuous_id.sub continuous_const)

private lemma isIterateAdmissibleHomotopy_one_ball {n : ℕ} (c : Fin n → ℝ) {δ : ℝ} (_hδ : 0 < δ)
    {H : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ H p.1 p.2))
    (hbdry : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.closedBall c δ,
      H t x = x → x ∈ Metric.ball c δ) :
    _root_.Dynamics.IsIterateAdmissibleHomotopy 1 H (Metric.ball c δ) := by
  let U : Set (Fin n → ℝ) := Metric.ball c δ
  have hcl_sub : closure U ⊆ Metric.closedBall c δ := Metric.closure_ball_subset_closedBall
  have hcl_compact : IsCompact (closure U) :=
    (isCompact_closedBall c δ).of_isClosed_subset isClosed_closure hcl_sub
  have hloc_closed : IsClosed (_root_.Dynamics.homotopyIterateFixedLocus 1 H U) := by
    have heq : _root_.Dynamics.homotopyIterateFixedLocus 1 H U =
        (Set.Icc 0 1 ×ˢ closure U) ∩ {p : ℝ × (Fin n → ℝ) | H p.1 p.2 = p.2} := by
      ext p
      simp only [_root_.Dynamics.mem_homotopyIterateFixedLocus, Function.iterate_one,
        Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    exact (isClosed_Icc.prod isClosed_closure).inter (isClosed_eq hcont continuous_snd)
  rw [_root_.Dynamics.isIterateAdmissibleHomotopy_iff]
  refine ⟨Metric.isOpen_ball, ?_, ?_, ?_⟩
  · simpa only [Function.iterate_one] using hcont.continuousOn
  · intro p hp
    rcases (_root_.Dynamics.mem_homotopyIterateFixedLocus 1 H U p).mp hp with ⟨ht, hx_cl, hfix⟩
    rw [Function.iterate_one] at hfix
    exact ⟨ht, hbdry p.1 ht p.2 (hcl_sub hx_cl) hfix⟩
  · refine ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).prod hcl_compact).of_isClosed_subset
      hloc_closed fun p hp ↦ ?_
    rcases (_root_.Dynamics.mem_homotopyIterateFixedLocus 1 H U p).mp hp with ⟨ht, hx_cl, -⟩
    exact ⟨ht, hx_cl⟩

private lemma coneInterval_retraction {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ))
    {a b : Fin n → ℝ} (hab : ConeLE P a b) :
    ∃ ρ : (Fin n → ℝ) → (Fin n → ℝ),
      Continuous ρ ∧ (∀ x, ρ x ∈ coneInterval P a b) ∧
        (∀ x ∈ coneInterval P a b, ρ x = x) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let K : Set (Fin n → ℝ) := coneInterval P a b
  let K' : Set (EuclideanSpace ℝ (Fin n)) := e ⁻¹' K
  have hne' : K'.Nonempty := ⟨e.symm a, by
    simpa [K', K] using And.intro (coneLE_refl P a) hab⟩
  have hcl' : IsClosed K' := (isClosed_coneInterval P a b).preimage e.continuous
  have hconv' : Convex ℝ K' := (convex_coneInterval P a b).linear_preimage e.toLinearMap
  let proj := GameTheory.hilbertProjection K' hne' hcl'.isComplete hconv'
  refine ⟨fun x ↦ e (proj (e.symm x)),
    e.continuous.comp ((GameTheory.continuous_hilbertProjection K' hne' hcl'.isComplete hconv').comp
      e.symm.continuous),
    fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hmem : proj (e.symm x) ∈ K' :=
      GameTheory.hilbertProjection_mem K' hne' hcl'.isComplete hconv' (e.symm x)
    exact hmem
  · have hx' : e.symm x ∈ K' := hx
    dsimp only [proj]
    rw [GameTheory.hilbertProjection_eq_self hne' hcl'.isComplete hconv' hx', e.apply_symm_apply]

private lemma exists_chain_sup_coneInterval {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    (hsal : ∀ x ∈ P, -x ∈ P → x = 0) {a b : Fin n → ℝ} {C : Set (Fin n → ℝ)}
    (hC_sub : C ⊆ coneInterval P a b) (hC_ne : C.Nonempty)
    (hchain : ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → ConeLE P u v ∨ ConeLE P v u) :
    ∃ (rSup : Fin n → ℝ) (c : ℕ → Fin n → ℝ),
      rSup ∈ coneInterval P a b ∧ (∀ k, c k ∈ C) ∧ Tendsto c atTop (nhds rSup) ∧
        (∀ k, ConeLE P (c k) rSup) ∧ (∀ r ∈ C, ConeLE P r rSup) := by
  classical
  have : Nonempty C := hC_ne.to_subtype
  obtain ⟨s, hs_dense⟩ := TopologicalSpace.exists_dense_seq C
  let cSub : ℕ → C := Nat.rec (s 0) fun k ck ↦
    if ConeLE P ck.1 (s (k + 1)).1 then s (k + 1) else ck
  have hs_le_c : ∀ k, ConeLE P (s k).1 (cSub k).1 := fun k ↦ by
    cases k with
    | zero => exact coneLE_refl P _
    | succ k =>
      dsimp only [cSub]
      split_ifs with h
      · exact coneLE_refl P _
      · exact (hchain (cSub k).2 (s (k + 1)).2).resolve_left h
  have hc_succ : ∀ k, ConeLE P (cSub k).1 (cSub (k + 1)).1 := fun k ↦ by
    dsimp only [cSub]
    split_ifs with h
    · exact h
    · exact coneLE_refl P _
  have hc_mono : ∀ ⦃k m : ℕ⦄, k ≤ m → ConeLE P (cSub k).1 (cSub m).1 := by
    intro k m hkm
    induction hkm with
    | refl => exact coneLE_refl P _
    | @step m' _ ih => exact coneLE_trans ih (hc_succ m')
  obtain ⟨rSup, hrSup_mem, hc_tend, hc_le_sup⟩ :=
    tendsto_of_coneLE_mono_bdd hsal (fun k ↦ hC_sub (cSub k).2) hc_mono
  refine ⟨rSup, fun k ↦ (cSub k).1, hrSup_mem, fun k ↦ (cSub k).2, hc_tend, hc_le_sup,
    fun r hr ↦ ?_⟩
  by_cases hex : ∃ k, ConeLE P r (cSub k).1
  · obtain ⟨k, hk⟩ := hex
    exact coneLE_trans hk (hc_le_sup k)
  · push Not at hex
    have hall : ∀ k, ConeLE P (cSub k).1 r := fun k ↦
      (hchain hr (cSub k).2).resolve_left (hex k)
    have hsup_le_r : ConeLE P rSup r := by
      have ht : Tendsto (fun k ↦ r - (cSub k).1) atTop (nhds (r - rSup)) :=
        tendsto_const_nhds.sub hc_tend
      exact P.isClosed.mem_of_tendsto ht (Eventually.of_forall hall)
    have hr_mem_cl : (⟨r, hr⟩ : C) ∈ closure (range s) := hs_dense.closure_range ▸ trivial
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hr_mem_cl
    choose φ hφ using hu_mem
    have hφ_val : Tendsto (fun j ↦ (s (φ j)).1) atTop (nhds r) := by
      have ht : Tendsto (fun j ↦ (u j).1) atTop (nhds r) :=
        continuous_subtype_val.continuousAt.tendsto.comp hu_tend
      simpa only [hφ] using ht
    have hr_le_sup : ConeLE P r rSup := by
      have ht : Tendsto (fun j ↦ rSup - (s (φ j)).1) atTop (nhds (rSup - r)) :=
        tendsto_const_nhds.sub hφ_val
      exact P.isClosed.mem_of_tendsto ht (Eventually.of_forall fun j ↦
        coneLE_trans (hs_le_c (φ j)) (hc_le_sup (φ j)))
    rw [coneLE_antisymm hsal hr_le_sup hsup_le_r]
    exact coneLE_refl P rSup

private lemma exists_chain_inf_coneInterval {n : ℕ} {P : ProperCone ℝ (Fin n → ℝ)}
    (hsal : ∀ x ∈ P, -x ∈ P → x = 0) {a b : Fin n → ℝ} {C : Set (Fin n → ℝ)}
    (hC_sub : C ⊆ coneInterval P a b) (hC_ne : C.Nonempty)
    (hchain : ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → ConeLE P u v ∨ ConeLE P v u) :
    ∃ (rInf : Fin n → ℝ) (c : ℕ → Fin n → ℝ),
      rInf ∈ coneInterval P a b ∧ (∀ k, c k ∈ C) ∧ Tendsto c atTop (nhds rInf) ∧
        (∀ k, ConeLE P rInf (c k)) ∧ (∀ r ∈ C, ConeLE P rInf r) := by
  let C' : Set (Fin n → ℝ) := Neg.neg '' C
  have hC'_sub : C' ⊆ coneInterval P (-b) (-a) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · change -x - (-b) ∈ P; simpa only [ConeLE, neg_sub_neg] using (hC_sub hx).2
    · change -a - (-x) ∈ P; simpa only [ConeLE, neg_sub_neg] using (hC_sub hx).1
  obtain ⟨y, hy⟩ := hC_ne
  have hC'_ne : C'.Nonempty := ⟨-y, y, hy, rfl⟩
  have hchain' : ∀ ⦃u⦄, u ∈ C' → ∀ ⦃v⦄, v ∈ C' → ConeLE P u v ∨ ConeLE P v u := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rcases hchain hu hv with huv | hvu
    · right; change -u - (-v) ∈ P; simpa only [ConeLE, neg_sub_neg] using huv
    · left; change -v - (-u) ∈ P; simpa only [ConeLE, neg_sub_neg] using hvu
  obtain ⟨sSup, c', hsSup_mem, hc'_mem, hc'_tend, hc'_le, hall'⟩ :=
    exists_chain_sup_coneInterval hsal hC'_sub hC'_ne hchain'
  refine ⟨-sSup, fun k ↦ -c' k, ⟨?_, ?_⟩, fun k ↦ ?_, ?_, fun k ↦ ?_, fun r hr ↦ ?_⟩
  · change -sSup - a ∈ P
    have h : -sSup - a = -a - sSup := by abel
    rw [h]; exact hsSup_mem.2
  · change b - (-sSup) ∈ P
    have h : b - (-sSup) = sSup - (-b) := by abel
    rw [h]; exact hsSup_mem.1
  · obtain ⟨x, hx, hxc⟩ := hc'_mem k
    dsimp only
    rwa [← hxc, neg_neg]
  · simpa only [neg_neg] using hc'_tend.neg
  · change -c' k - (-sSup) ∈ P
    simpa only [ConeLE, neg_sub_neg] using hc'_le k
  · change r - (-sSup) ∈ P
    have h : r - (-sSup) = sSup - (-r) := by abel
    rw [h]
    exact hall' (-r) ⟨r, hr, rfl⟩

/-- Combined Kulenović–Merino order-interval theorem bundle for a closed salient pointed convex
cone `P : ProperCone ℝ (Fin n → ℝ)`. -/
theorem theorem4_cone_bundle {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ))
    (hsal : ∀ x ∈ P, -x ∈ P → x = 0) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (coneInterval P a b))
    (hmono : IsConeMonotoneOn P T (coneInterval P a b))
    (hab : ConeLT P a b) (ha : ConeLE P a (T a)) (hb : ConeLE P (T b) b) :
    IsInvariantSet T (coneInterval P a b) ∧
      (∃ p ∈ coneInterval P a b, IsFixedPt T p) ∧
      (IsStronglyConeMonotoneOn P T (coneInterval P a b) →
        ∃ p ∈ coneInterval P a b, IsRelativelyStableFixedPt T (coneInterval P a b) p) ∧
      ((∃! pStar, pStar ∈ coneInterval P a b ∧ IsFixedPt T pStar) →
        ∃ pStar ∈ coneInterval P a b, IsFixedPt T pStar ∧
          IsRelativelyAsymptoticallyStableFixedPt T (coneInterval P a b) pStar ∧
          ∀ z ∈ coneInterval P a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar)) := by
  have ha_mem : a ∈ coneInterval P a b := ⟨coneLE_refl P a, hab.1⟩
  have hb_mem : b ∈ coneInterval P a b := ⟨hab.1, coneLE_refl P b⟩
  have hmaps : MapsTo T (coneInterval P a b) (coneInterval P a b) := fun z hz ↦
    ⟨coneLE_trans ha (hmono ha_mem hz hz.1), coneLE_trans (hmono hz hb_mem hz.2) hb⟩
  have hmono_iter := isConeMonotoneOn_iterate hmaps hmono
  have hu_mem : ∀ k, T^[k] a ∈ coneInterval P a b := fun k ↦ hmaps.iterate k ha_mem
  have hv_mem : ∀ k, T^[k] b ∈ coneInterval P a b := fun k ↦ hmaps.iterate k hb_mem
  have hu_mono : ∀ ⦃k m : ℕ⦄, k ≤ m → ConeLE P (T^[k] a) (T^[m] a) := by
    intro k m hkm
    induction hkm with
    | refl => exact coneLE_refl P _
    | @step m' _ ih =>
      exact coneLE_trans ih (by
        simpa only [Function.iterate_succ_apply] using hmono_iter m' ha_mem (hmaps ha_mem) ha)
  have hv_anti : ∀ ⦃k m : ℕ⦄, k ≤ m → ConeLE P (T^[m] b) (T^[k] b) := by
    intro k m hkm
    induction hkm with
    | refl => exact coneLE_refl P _
    | @step m' _ ih =>
      exact coneLE_trans (by
        simpa only [Function.iterate_succ_apply] using hmono_iter m' (hmaps hb_mem) hb_mem hb) ih
  obtain ⟨pMin, hpMin_mem, hu_tend, _⟩ := tendsto_of_coneLE_mono_bdd hsal hu_mem hu_mono
  have hpMin_fix : IsFixedPt T pMin :=
    isFixedPt_of_tendsto_coneInterval hcont hu_mem hpMin_mem hu_tend
  have hpart4 : (∃! pStar, pStar ∈ coneInterval P a b ∧ IsFixedPt T pStar) →
      ∃ pStar ∈ coneInterval P a b, IsFixedPt T pStar ∧
        IsRelativelyAsymptoticallyStableFixedPt T (coneInterval P a b) pStar ∧
        ∀ z ∈ coneInterval P a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar) := by
    rintro ⟨pStar, ⟨hpStar_mem, hpStar_fix⟩, huniq⟩
    obtain ⟨qMax, hqMax_mem, hv_tend, _⟩ := tendsto_of_coneLE_anti_bdd hsal hv_mem hv_anti
    have hqMax_fix : IsFixedPt T qMax :=
      isFixedPt_of_tendsto_coneInterval hcont hv_mem hqMax_mem hv_tend
    have hp_eq : pMin = pStar := huniq pMin ⟨hpMin_mem, hpMin_fix⟩
    have hq_eq : qMax = pStar := huniq qMax ⟨hqMax_mem, hqMax_fix⟩
    subst hp_eq
    rw [hq_eq] at hv_tend
    have hstab : IsRelativelyStableFixedPt T (coneInterval P a b) pMin := by
      refine isRelativelyStableFixedPt_coneInterval_of_traps
        hsal hcont hmaps hpMin_mem hpMin_fix fun δ hδ ↦ ?_
      obtain ⟨Ka, hKa⟩ := Metric.tendsto_atTop.mp hu_tend δ hδ
      obtain ⟨Kb, hKb⟩ := Metric.tendsto_atTop.mp hv_tend δ hδ
      let K := max Ka Kb
      refine ⟨K, fun _ ↦ T^[K] a, fun _ ↦ T^[K] b,
        fun _ _ ↦ hKa K (le_max_left _ _), fun _ _ ↦ hKb K (le_max_right _ _),
        Set.univ, Filter.univ_mem, fun x ⟨hx_mem, _⟩ k hk ↦ ?_⟩
      exact ⟨coneLE_trans (hu_mono hk) (hmono_iter k ha_mem hx_mem hx_mem.1),
        coneLE_trans (hmono_iter k hx_mem hb_mem hx_mem.2) (hv_anti hk)⟩
    have hconv : ∀ z ∈ coneInterval P a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pMin) := by
      intro z hz
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hsand⟩ := cone_sandwich_ball hsal hε
      obtain ⟨Ka, hKa⟩ := Metric.tendsto_atTop.mp hu_tend δ hδ
      obtain ⟨Kb, hKb⟩ := Metric.tendsto_atTop.mp hv_tend δ hδ
      refine ⟨max Ka Kb, fun k hk ↦ ?_⟩
      have hzd : dist (T^[k] a - pMin) 0 < δ := by
        simpa [dist_zero_right, dist_eq_norm] using hKa k ((le_max_left _ _).trans hk)
      have hwd : dist (T^[k] b - pMin) 0 < δ := by
        simpa [dist_zero_right, dist_eq_norm] using hKb k ((le_max_right _ _).trans hk)
      have hzy : ConeLE P (T^[k] a - pMin) (T^[k] z - pMin) := by
        change (T^[k] z - pMin) - (T^[k] a - pMin) ∈ P
        simpa only [ConeLE, sub_sub_sub_cancel_right] using hmono_iter k ha_mem hz hz.1
      have hyw : ConeLE P (T^[k] z - pMin) (T^[k] b - pMin) := by
        change (T^[k] b - pMin) - (T^[k] z - pMin) ∈ P
        simpa only [ConeLE, sub_sub_sub_cancel_right] using hmono_iter k hz hb_mem hz.2
      have hres := hsand (T^[k] a - pMin) (T^[k] z - pMin) (T^[k] b - pMin) hzd hwd hzy hyw
      simpa [dist_zero_right, dist_eq_norm] using hres
    exact ⟨pMin, hpMin_mem, hpMin_fix, ⟨hstab, Set.univ, Filter.univ_mem, fun z hz ↦ hconv z hz.1⟩,
      hconv⟩
  refine ⟨(isInvariantSet_iff _ _).mpr hmaps, ⟨pMin, hpMin_mem, hpMin_fix⟩,
    fun hstrong ↦ ?_, hpart4⟩
  have hn : n ≠ 0 := by
    rintro rfl
    exact hab.2 (Subsingleton.elim a b)
  let po : Preorder (Fin n → ℝ) :=
    { le := ConeLE P
      lt := fun x y ↦ ConeLE P x y ∧ ¬ConeLE P y x
      le_refl := coneLE_refl P
      le_trans := fun _ _ _ ↦ coneLE_trans
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
  let LowStab : (Fin n → ℝ) → Prop := fun r ↦
    r ∈ coneInterval P a b ∧ IsFixedPt T r ∧
      ∀ ε > 0, ∃ (K : ℕ) (z : Fin n → ℝ), dist z r < ε ∧
        ∃ V ∈ nhds r, ∀ x ∈ coneInterval P a b ∩ V, ∀ k ≥ K, ConeLE P z (T^[k] x)
  have hpMin_low : LowStab pMin := by
    refine ⟨hpMin_mem, hpMin_fix, fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu_tend ε hε
    exact ⟨K, T^[K] a, hK K le_rfl, Set.univ, Filter.univ_mem,
      fun x ⟨hx_mem, _⟩ k hk ↦
        coneLE_trans (hu_mono hk) (hmono_iter k ha_mem hx_mem hx_mem.1)⟩
  have hzorn : ∃ rStar, LowStab rStar ∧ ∀ z, LowStab z → ConeLE P rStar z → z = rStar := by
    obtain ⟨rStar, _, hrStar_max⟩ :=
      @zorn_le_nonempty₀ (Fin n → ℝ) po {r | LowStab r}
        (fun C hC hchain y hy ↦ by
          obtain ⟨rSup, c, hrSup_mem, hc_mem, hc_tend, _, hall_le⟩ :=
            exists_chain_sup_coneInterval hsal (fun r hr ↦ (hC hr).1) ⟨y, hy⟩
              fun u hu v hv ↦ hchain.total hu hv
          have hrSup_fix : IsFixedPt T rSup := by
            have hwithin : Tendsto c atTop (nhdsWithin rSup (coneInterval P a b)) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc_tend
                (Eventually.of_forall fun k ↦ (hC (hc_mem k)).1)
            have hT : Tendsto (fun k ↦ T (c k)) atTop (nhds (T rSup)) :=
              (hcont rSup hrSup_mem).tendsto.comp hwithin
            have hTc : (fun k ↦ T (c k)) = c := funext fun k ↦ (hC (hc_mem k)).2.1.eq
            rw [hTc] at hT
            exact tendsto_nhds_unique hT hc_tend
          have hrSup_low : LowStab rSup := by
            refine ⟨hrSup_mem, hrSup_fix, fun ε hε ↦ ?_⟩
            by_cases hmem_c : ∃ k, c k = rSup
            · obtain ⟨k, hck⟩ := hmem_c
              rw [← hck]
              exact (hC (hc_mem k)).2.2 ε hε
            · push Not at hmem_c
              obtain ⟨k, hk_dist⟩ := Metric.tendsto_atTop.mp hc_tend ε hε
              have hck_lt : ConeLT P (c k) rSup :=
                ⟨hall_le (c k) (hc_mem k), hmem_c k⟩
              have hck_strong : ConeStrongLT P (c k) rSup := by
                have hs := hstrong (hC (hc_mem k)).1 hrSup_mem hck_lt
                rwa [(hC (hc_mem k)).2.1.eq, hrSup_fix.eq] at hs
              let V : Set (Fin n → ℝ) := {x | ConeStrongLT P (c k) x}
              have hV_nhds : V ∈ nhds rSup :=
                (isOpen_coneStrongLT_right P (c k)).mem_nhds hck_strong
              refine ⟨0, c k, hk_dist k le_rfl, V, hV_nhds, fun x ⟨hx_mem, hx_V⟩ m _ ↦ ?_⟩
              have hle : ConeLE P (c k) x := coneStrongLT_coneLE hx_V
              have hiter := hmono_iter m (hC (hc_mem k)).1 hx_mem hle
              rwa [(hC (hc_mem k)).2.1.iterate m] at hiter
          exact ⟨rSup, hrSup_low, fun r hr ↦ hall_le r hr⟩)
        pMin hpMin_low
    exact ⟨rStar, hrStar_max.1, fun z hz hrz ↦
      coneLE_antisymm hsal (hrStar_max.2 hz hrz) hrz⟩
  obtain ⟨rStar, hrStar_low, hrStar_max⟩ := hzorn
  obtain ⟨hrStar_mem, hrStar_fix, hrStar_trap⟩ := hrStar_low
  refine ⟨rStar, hrStar_mem, ?_⟩
  by_cases hr_eq_b : rStar = b
  · subst hr_eq_b
    refine isRelativelyStableFixedPt_coneInterval_of_traps
      hsal hcont hmaps hrStar_mem hrStar_fix fun δ hδ ↦ ?_
    obtain ⟨K, z, hz_dist, V₀, hV₀, htrap_V₀⟩ := hrStar_trap δ hδ
    exact ⟨K, fun _ ↦ z, fun _ ↦ rStar, fun _ _ ↦ hz_dist,
      fun _ _ ↦ by simpa only [dist_self] using hδ,
      V₀, hV₀, fun x hx k hk ↦ ⟨htrap_V₀ x hx k hk, (hmaps.iterate k hx.1).2⟩⟩
  · have hrb_strong : ConeStrongLT P rStar b := by
      have hs := hstrong hrStar_mem hb_mem ⟨hrStar_mem.2, hr_eq_b⟩
      rw [hrStar_fix.eq] at hs
      exact coneStrongLT_of_coneStrongLT_of_coneLE hs hb
    by_cases hsup_near : ∀ δ > 0, ∃ w ∈ coneInterval P rStar b,
        ConeStrongLT P rStar w ∧ dist w rStar < δ ∧ ConeLE P (T w) w
    · refine isRelativelyStableFixedPt_coneInterval_of_traps
        hsal hcont hmaps hrStar_mem hrStar_fix fun δ hδ ↦ ?_
      obtain ⟨K, z, hz_dist, V₁, hV₁, htrap_V₁⟩ := hrStar_trap δ hδ
      obtain ⟨w, hw_int, hw_strong, hw_dist, hw_sup⟩ := hsup_near δ hδ
      have hw_mem : w ∈ coneInterval P a b := ⟨coneLE_trans hrStar_mem.1 hw_int.1, hw_int.2⟩
      have hw_anti : ∀ k : ℕ, ConeLE P (T^[k] w) w := fun k ↦ by
        induction k with
        | zero => exact coneLE_refl P w
        | succ k ih =>
          have hstep : ConeLE P (T^[k + 1] w) (T^[k] w) := by
            simpa only [Function.iterate_succ_apply] using hmono_iter k (hmaps hw_mem) hw_mem hw_sup
          exact coneLE_trans hstep ih
      let V₂ : Set (Fin n → ℝ) := {x | ConeStrongLT P x w}
      have hV₂ : V₂ ∈ nhds rStar := (isOpen_coneStrongLT_left P w).mem_nhds hw_strong
      exact ⟨K, fun _ ↦ z, fun _ ↦ w, fun _ _ ↦ hz_dist, fun _ _ ↦ hw_dist,
        V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, fun x ⟨hx_mem, hx_V₁, hx_V₂⟩ k hk ↦
          ⟨htrap_V₁ x ⟨hx_mem, hx_V₁⟩ k hk,
           coneLE_trans (hmono_iter k hx_mem hw_mem (coneStrongLT_coneLE hx_V₂)) (hw_anti k)⟩⟩
    · push Not at hsup_near
      obtain ⟨δ₀, hδ₀_pos, hno_sup⟩ := hsup_near
      let F_rest : Set (Fin n → ℝ) := {p ∈ coneInterval P rStar b | IsFixedPt T p ∧ p ≠ rStar}
      have hisol : ∀ p ∈ F_rest, δ₀ ≤ dist p rStar := by
        intro p ⟨hp_int, hp_fix, hp_ne⟩
        by_contra hlt
        push Not at hlt
        have hp_strong : ConeStrongLT P rStar p := by
          have hs := hstrong hrStar_mem ⟨coneLE_trans hrStar_mem.1 hp_int.1, hp_int.2⟩
            ⟨hp_int.1, hp_ne.symm⟩
          rwa [hrStar_fix.eq, hp_fix.eq] at hs
        exact hno_sup p hp_int hp_strong hlt (by rw [hp_fix.eq]; exact coneLE_refl P p)
      by_cases hF_empty : F_rest = ∅
      · have huniq_rb : ∃! pStar, pStar ∈ coneInterval P rStar b ∧ IsFixedPt T pStar := by
          refine ⟨rStar, ⟨⟨coneLE_refl P rStar, hrStar_mem.2⟩, hrStar_fix⟩, ?_⟩
          rintro p ⟨hp_int, hp_fix⟩
          by_contra hp_ne
          have hmem : p ∈ F_rest := ⟨hp_int, hp_fix, hp_ne⟩
          rw [hF_empty] at hmem
          exact hmem
        have hcont_rb : ContinuousOn T (coneInterval P rStar b) :=
          hcont.mono fun x hx ↦ ⟨coneLE_trans hrStar_mem.1 hx.1, hx.2⟩
        have hmono_rb : IsConeMonotoneOn P T (coneInterval P rStar b) :=
          fun x hx y hy hxy ↦ hmono ⟨coneLE_trans hrStar_mem.1 hx.1, hx.2⟩
            ⟨coneLE_trans hrStar_mem.1 hy.1, hy.2⟩ hxy
        have hmaps_rb : MapsTo T (coneInterval P rStar b) (coneInterval P rStar b) :=
          fun x hx ↦ ⟨coneLE_trans (by rw [hrStar_fix.eq]; exact coneLE_refl P rStar)
            (hmono_rb ⟨coneLE_refl P rStar, hrStar_mem.2⟩ hx hx.1),
            coneLE_trans (hmono_rb hx ⟨hrStar_mem.2, coneLE_refl P b⟩ hx.2) hb⟩
        have hv_mem_rb : ∀ k, T^[k] b ∈ coneInterval P rStar b :=
          fun k ↦ hmaps_rb.iterate k ⟨hrStar_mem.2, coneLE_refl P b⟩
        obtain ⟨qMax, hqMax_mem, hrb_tend, _⟩ :=
          tendsto_of_coneLE_anti_bdd hsal hv_mem_rb hv_anti
        have hqMax_fix : IsFixedPt T qMax :=
          isFixedPt_of_tendsto_coneInterval hcont_rb hv_mem_rb hqMax_mem hrb_tend
        have hq_eq : qMax = rStar := huniq_rb.unique ⟨hqMax_mem, hqMax_fix⟩
          ⟨⟨coneLE_refl P rStar, hrStar_mem.2⟩, hrStar_fix⟩
        rw [hq_eq] at hrb_tend
        refine isRelativelyStableFixedPt_coneInterval_of_traps
          hsal hcont hmaps hrStar_mem hrStar_fix fun δ hδ ↦ ?_
        obtain ⟨K₁, z, hz_dist, V₁, hV₁, htrap_V₁⟩ := hrStar_trap δ hδ
        obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hrb_tend δ hδ
        let V₂ : Set (Fin n → ℝ) := {x | ConeStrongLT P x b}
        have hV₂ : V₂ ∈ nhds rStar := (isOpen_coneStrongLT_left P b).mem_nhds hrb_strong
        refine ⟨max K₁ K₂, fun _ ↦ z, fun k ↦ T^[k] b,
          fun _ _ ↦ hz_dist, fun k hk ↦ hK₂ k ((le_max_right _ _).trans hk),
          V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, fun x ⟨hx_mem, hx_V₁, hx_V₂⟩ k hk ↦
            ⟨htrap_V₁ x ⟨hx_mem, hx_V₁⟩ k ((le_max_left _ _).trans hk),
             hmono_iter k hx_mem hb_mem (coneStrongLT_coneLE hx_V₂)⟩⟩
      · have hF_ne : F_rest.Nonempty := Set.nonempty_iff_ne_empty.mpr hF_empty
        have hF_closed : IsClosed F_rest := by
          have heq : F_rest = (coneInterval P rStar b ∩ (fun p ↦ T p - p) ⁻¹' {0}) ∩
              {p | δ₀ ≤ dist p rStar} := by
            ext p
            refine ⟨fun ⟨hp_int, hp_fix, hp_ne⟩ ↦
              ⟨⟨hp_int, by simp only [Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero,
                hp_fix.eq]⟩, hisol p ⟨hp_int, hp_fix, hp_ne⟩⟩,
              fun ⟨⟨hp_int, hp_sub⟩, hdist⟩ ↦ ⟨hp_int,
                by simpa only [IsFixedPt, Set.mem_preimage, Set.mem_singleton_iff,
                  sub_eq_zero] using hp_sub,
                fun heq ↦ ?_⟩⟩
            change δ₀ ≤ dist p rStar at hdist
            rw [heq, dist_self] at hdist
            linarith
          rw [heq]
          have hsub : coneInterval P rStar b ⊆ coneInterval P a b :=
            fun x hx ↦ ⟨coneLE_trans hrStar_mem.1 hx.1, hx.2⟩
          have hfix_closed : IsClosed (coneInterval P rStar b ∩ (fun p ↦ T p - p) ⁻¹' {0}) :=
            ((hcont.mono hsub).sub continuousOn_id).preimage_isClosed_of_isClosed
              (isClosed_coneInterval P rStar b) isClosed_singleton
          exact hfix_closed.inter
            (isClosed_le continuous_const (continuous_id.dist continuous_const))
        let cStar_ex : ∃ cStar ∈ F_rest, ∀ z ∈ F_rest, ConeLE P z cStar → z = cStar := by
          obtain ⟨cStar, _, hcStar_min⟩ :=
            @zorn_ge_nonempty₀ (Fin n → ℝ) po F_rest
              (fun C hC hchain y hy ↦ by
                obtain ⟨rInf, _, hrInf_int, hc_mem, hc_tend, _, hall_ge⟩ :=
                  exists_chain_inf_coneInterval hsal (fun r hr ↦ (hC hr).1) ⟨y, hy⟩
                    fun u hu v hv ↦ or_comm.mp (hchain.total hu hv)
                have hrInf_F : rInf ∈ F_rest :=
                  hF_closed.mem_of_tendsto hc_tend (Eventually.of_forall fun k ↦ hC (hc_mem k))
                exact ⟨rInf, hrInf_F, fun r hr ↦ hall_ge r hr⟩)
              hF_ne.some hF_ne.some_mem
          exact ⟨cStar, hcStar_min.1, fun z hz hzc ↦
            coneLE_antisymm hsal hzc (hcStar_min.2 hz hzc)⟩
        obtain ⟨cStar, ⟨hcStar_int, hcStar_fix, hcStar_ne⟩, hcStar_min⟩ := cStar_ex
        have hcStar_ab : cStar ∈ coneInterval P a b :=
          ⟨coneLE_trans hrStar_mem.1 hcStar_int.1, hcStar_int.2⟩
        have hrc_strong : ConeStrongLT P rStar cStar := by
          have hs := hstrong hrStar_mem hcStar_ab ⟨hcStar_int.1, hcStar_ne.symm⟩
          rwa [hrStar_fix.eq, hcStar_fix.eq] at hs
        have hno_other : ∀ z ∈ coneInterval P rStar cStar, IsFixedPt T z →
            z = rStar ∨ z = cStar := by
          intro z hz hfixz
          by_cases hzr : z = rStar
          · exact Or.inl hzr
          · right
            have hz_rb : z ∈ coneInterval P rStar b :=
              ⟨hz.1, coneLE_trans hz.2 hcStar_int.2⟩
            exact hcStar_min z ⟨hz_rb, hfixz, hzr⟩ hz.2
        let K := coneInterval P rStar cStar
        have hK_sub : K ⊆ coneInterval P a b :=
          fun x hx ↦ ⟨coneLE_trans hrStar_mem.1 hx.1, coneLE_trans hx.2 hcStar_int.2⟩
        have hK_maps : MapsTo T K K := fun x hx ↦
          ⟨by rw [← hrStar_fix.eq]; exact hmono hrStar_mem (hK_sub hx) hx.1,
           by rw [← hcStar_fix.eq]; exact hmono (hK_sub hx) hcStar_ab hx.2⟩
        have hK_mono : IsConeMonotoneOn P T K := fun x hx y hy hxy ↦
          hmono (hK_sub hx) (hK_sub hy) hxy
        have hK_mono_iter := isConeMonotoneOn_iterate hK_maps hK_mono
        obtain ⟨ρ, hρ_cont, hρ_mem, hρ_self⟩ := coneInterval_retraction P hcStar_int.1
        let Ttilde : (Fin n → ℝ) → (Fin n → ℝ) := T ∘ ρ
        have hTtilde_cont : Continuous Ttilde :=
          (hcont.mono hK_sub).comp_continuous hρ_cont hρ_mem
        obtain ⟨rBall, hrBall_pos, hrBall_sub⟩ :=
          Metric.isOpen_iff.mp isOpen_interior (cStar - rStar) hrc_strong
        have hK_bdd : Bornology.IsBounded K := (isCompact_coneInterval hsal rStar cStar).isBounded
        obtain ⟨R, hR_sub⟩ := hK_bdd.subset_ball (0 : Fin n → ℝ)
        have hR_pos : 0 < R := by
          have hr_in : rStar ∈ Metric.ball (0 : Fin n → ℝ) R :=
            hR_sub ⟨coneLE_refl P rStar, hcStar_int.1⟩
          exact dist_nonneg.trans_lt hr_in
        let δ₁ : ℝ := min (rBall / 2) (dist rStar cStar / 3)
        have hδ₁_pos : 0 < δ₁ :=
          lt_min (half_pos hrBall_pos) (div_pos (dist_pos.mpr hcStar_ne.symm) (by norm_num))
        let Ubig : Set (Fin n → ℝ) := Metric.ball (0 : Fin n → ℝ) (R + δ₁ + 1)
        have hdich : (∃ x ∈ K, x ≠ rStar ∧ dist x rStar ≤ δ₁ ∧ ConeLE P x (T x)) ∨
            (∀ δ' > 0, δ' ≤ δ₁ → ∃ y ∈ K, y ≠ cStar ∧ dist y cStar ≤ δ' ∧ ConeLE P (T y) y) := by
          by_contra hboth
          push Not at hboth
          rcases hboth with ⟨hno_sub, δ', hδ'_pos, hδ'_le, hno_sup'⟩
          let U₀ : Set (Fin n → ℝ) := Metric.ball rStar δ₁
          let U₁ : Set (Fin n → ℝ) := Metric.ball cStar δ'
          have hadm_big : _root_.Dynamics.IsIterateAdmissibleHomotopy 1
              (fun t x ↦ (1 - t) • rStar + t • Ttilde x) Ubig := by
            refine isIterateAdmissibleHomotopy_one_ball 0 (by positivity)
              (((continuous_const.sub continuous_fst).smul continuous_const).add
                (continuous_fst.smul (hTtilde_cont.comp continuous_snd)))
              fun t ht x _ hfix ↦ ?_
            have hconv_mem : (1 - t) • rStar + t • Ttilde x ∈ K :=
              convex_coneInterval P rStar cStar
                ⟨coneLE_refl P rStar, hcStar_int.1⟩ (hK_maps (hρ_mem x))
                (sub_nonneg.mpr ht.2) ht.1 (by ring)
            rw [hfix] at hconv_mem
            have h1 : dist x 0 < R := hR_sub hconv_mem
            rw [Metric.mem_ball]
            linarith
          have hind_big : _root_.Dynamics.fixedPointIndex Ttilde Ubig = 1 := by
            have hhom := (_root_.Dynamics.instIsFixedPointIndex (X := Fin n → ℝ)).homotopy hadm_big
            have h0 : (fun x : Fin n → ℝ ↦ (1 - (0 : ℝ)) • rStar + (0 : ℝ) • Ttilde x) =
                fun _ ↦ rStar := by ext x; simp
            have h1 : (fun x : Fin n → ℝ ↦ (1 - (1 : ℝ)) • rStar + (1 : ℝ) • Ttilde x) =
                Ttilde := by ext x; simp
            rw [h0, h1] at hhom
            rw [← hhom]
            refine (_root_.Dynamics.instIsFixedPointIndex (X := Fin n → ℝ)).norm
              Metric.isOpen_ball ?_
            have hr_in : rStar ∈ Metric.ball (0 : Fin n → ℝ) R :=
              hR_sub ⟨coneLE_refl P rStar, hcStar_int.1⟩
            rw [Metric.mem_ball] at hr_in ⊢
            linarith
          have hadm_0 : _root_.Dynamics.IsIterateAdmissibleHomotopy 1
              (fun t x ↦ (1 - t) • rStar + t • Ttilde x) U₀ := by
            refine isIterateAdmissibleHomotopy_one_ball rStar hδ₁_pos
              (((continuous_const.sub continuous_fst).smul continuous_const).add
                (continuous_fst.smul (hTtilde_cont.comp continuous_snd)))
              fun t ht x hx_cl hfix ↦ ?_
            by_cases ht0 : t = 0
            · subst ht0; simp only [sub_zero, one_smul, zero_smul, add_zero] at hfix
              rw [← hfix]; exact Metric.mem_ball_self hδ₁_pos
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have hx_sub : ConeLE P rStar x := by
                change x - rStar ∈ P
                have hsub : x - rStar = t • (Ttilde x - rStar) := by
                  conv_lhs => rw [← hfix]
                  module
                rw [hsub]
                exact P.smul_mem (hK_maps (hρ_mem x)).1 ht_pos.le
              have hx_sup : ConeLE P x cStar := by
                change cStar - x ∈ P
                have hball : dist (cStar - x) (cStar - rStar) < rBall := by
                  rw [dist_eq_norm]
                  have h1 : cStar - x - (cStar - rStar) = -(x - rStar) := by abel
                  rw [h1, norm_neg, ← dist_eq_norm]
                  have hx_le : dist x rStar ≤ δ₁ := Metric.mem_closedBall.mp hx_cl
                  exact hx_le.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrBall_pos))
                exact interior_subset (hrBall_sub hball)
              have hx_K : x ∈ K := ⟨hx_sub, hx_sup⟩
              have hTx : Ttilde x = T x := by
                simp only [Ttilde, Function.comp_apply, hρ_self x hx_K]
              by_cases hxr : x = rStar
              · rw [hxr]; exact Metric.mem_ball_self hδ₁_pos
              · exfalso
                have hx_le_Tx : ConeLE P x (T x) := by
                  change T x - x ∈ P
                  have hsub : T x - x = (1 - t) • (T x - rStar) := by
                    conv_lhs => rhs; rw [← hfix, hTx]
                    module
                  rw [hsub]
                  exact P.smul_mem (hK_maps hx_K).1 (sub_nonneg.mpr ht.2)
                exact hno_sub x hx_K hxr (Metric.mem_closedBall.mp hx_cl) hx_le_Tx
          have hind_0 : _root_.Dynamics.fixedPointIndex Ttilde U₀ = 1 := by
            have hhom := (_root_.Dynamics.instIsFixedPointIndex (X := Fin n → ℝ)).homotopy hadm_0
            have h0 : (fun x : Fin n → ℝ ↦ (1 - (0 : ℝ)) • rStar + (0 : ℝ) • Ttilde x) =
                fun _ ↦ rStar := by ext x; simp
            have h1 : (fun x : Fin n → ℝ ↦ (1 - (1 : ℝ)) • rStar + (1 : ℝ) • Ttilde x) =
                Ttilde := by ext x; simp
            rw [h0, h1] at hhom
            rw [← hhom]
            exact (_root_.Dynamics.instIsFixedPointIndex (X := Fin n → ℝ)).norm
              Metric.isOpen_ball (Metric.mem_ball_self hδ₁_pos)
          have hadm_1 : _root_.Dynamics.IsIterateAdmissibleHomotopy 1
              (fun t y ↦ (1 - t) • cStar + t • Ttilde y) U₁ := by
            refine isIterateAdmissibleHomotopy_one_ball cStar hδ'_pos
              (((continuous_const.sub continuous_fst).smul continuous_const).add
                (continuous_fst.smul (hTtilde_cont.comp continuous_snd)))
              fun t ht y hy_cl hfix ↦ ?_
            by_cases ht0 : t = 0
            · subst ht0; simp only [sub_zero, one_smul, zero_smul, add_zero] at hfix
              rw [← hfix]; exact Metric.mem_ball_self hδ'_pos
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have hy_sup : ConeLE P y cStar := by
                change cStar - y ∈ P
                have hsub : cStar - y = t • (cStar - Ttilde y) := by
                  conv_lhs => rw [← hfix]
                  module
                rw [hsub]
                exact P.smul_mem (hK_maps (hρ_mem y)).2 ht_pos.le
              have hy_sub : ConeLE P rStar y := by
                change y - rStar ∈ P
                have hball : dist (y - rStar) (cStar - rStar) < rBall := by
                  rw [dist_eq_norm]
                  have h1 : y - rStar - (cStar - rStar) = y - cStar := by abel
                  rw [h1, ← dist_eq_norm]
                  have hy_le : dist y cStar ≤ δ' := Metric.mem_closedBall.mp hy_cl
                  exact (hy_le.trans hδ'_le).trans_lt
                    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrBall_pos))
                exact interior_subset (hrBall_sub hball)
              have hy_K : y ∈ K := ⟨hy_sub, hy_sup⟩
              have hTy : Ttilde y = T y := by
                simp only [Ttilde, Function.comp_apply, hρ_self y hy_K]
              by_cases hyc : y = cStar
              · rw [hyc]; exact Metric.mem_ball_self hδ'_pos
              · exfalso
                have hTy_le_y : ConeLE P (T y) y := by
                  change y - T y ∈ P
                  have hsub : y - T y = (1 - t) • (cStar - T y) := by
                    conv_lhs => lhs; rw [← hfix, hTy]
                    module
                  rw [hsub]
                  exact P.smul_mem (hK_maps hy_K).2 (sub_nonneg.mpr ht.2)
                exact hno_sup' y hy_K hyc (Metric.mem_closedBall.mp hy_cl) hTy_le_y
          have hind_1 : _root_.Dynamics.fixedPointIndex Ttilde U₁ = 1 := by
            have hhom := (_root_.Dynamics.instIsFixedPointIndex (X := Fin n → ℝ)).homotopy hadm_1
            have h0 : (fun y : Fin n → ℝ ↦ (1 - (0 : ℝ)) • cStar + (0 : ℝ) • Ttilde y) =
                fun _ ↦ cStar := by ext y; simp
            have h1 : (fun y : Fin n → ℝ ↦ (1 - (1 : ℝ)) • cStar + (1 : ℝ) • Ttilde y) =
                Ttilde := by ext y; simp
            rw [h0, h1] at hhom
            rw [← hhom]
            exact (_root_.Dynamics.instIsFixedPointIndex (X := Fin n → ℝ)).norm
              Metric.isOpen_ball (Metric.mem_ball_self hδ'_pos)
          have hsub₀ : U₀ ⊆ Ubig := fun x hx ↦ by
            have hr_in : dist rStar 0 < R := hR_sub ⟨coneLE_refl P rStar, hcStar_int.1⟩
            rw [Metric.mem_ball] at hx ⊢
            exact (dist_triangle x rStar 0).trans_lt (by linarith)
          have hsub₁ : U₁ ⊆ Ubig := fun x hx ↦ by
            have hc_in : dist cStar 0 < R := hR_sub ⟨hcStar_int.1, coneLE_refl P cStar⟩
            rw [Metric.mem_ball] at hx ⊢
            exact (dist_triangle x cStar 0).trans_lt (by linarith)
          have hdisj : Disjoint U₀ U₁ := by
            rw [Set.disjoint_left]
            intro x hx₀ hx₁
            rw [Metric.mem_ball] at hx₀ hx₁
            have h1 : dist rStar cStar ≤ dist rStar x + dist x cStar := dist_triangle _ _ _
            have h2 : δ₁ ≤ dist rStar cStar / 3 := min_le_right _ _
            linarith [dist_comm x rStar]
          have hcov : _root_.Dynamics.iterateFixedLocus 1 Ttilde Ubig ⊆ U₀ ∪ U₁ := by
            intro x hx
            rcases (_root_.Dynamics.mem_iterateFixedLocus 1 Ttilde Ubig x).mp hx with ⟨hx_fix, _⟩
            rw [Function.iterate_one] at hx_fix
            have hx_K : x ∈ K := hx_fix ▸ hK_maps (hρ_mem x)
            have hx_T : IsFixedPt T x := by
              rw [IsFixedPt]
              simpa only [Ttilde, Function.comp_apply, hρ_self x hx_K] using hx_fix
            rcases hno_other x hx_K hx_T with rfl | rfl
            · exact Or.inl (Metric.mem_ball_self hδ₁_pos)
            · exact Or.inr (Metric.mem_ball_self hδ'_pos)
          have hadd := (_root_.Dynamics.instIsFixedPointIndex
            (X := Fin n → ℝ)).additivity_of_iterateFixedLocus_subset
            (by simpa only [one_smul, zero_smul, sub_self, zero_add] using hadm_big.at_one)
            Metric.isOpen_ball Metric.isOpen_ball hsub₀ hsub₁ hdisj hcov
          rw [hind_big, hind_0, hind_1] at hadd
          norm_num at hadd
        rcases hdich with ⟨x, hx_K, hx_ne_r, hx_dist, hx_sub⟩ | hsup_all
        · exfalso
          have hx_ne_c : x ≠ cStar := fun heq ↦ by
            rw [heq] at hx_dist
            have h2 : δ₁ ≤ dist rStar cStar / 3 := min_le_right _ _
            have hpos : 0 < dist rStar cStar := dist_pos.mpr hcStar_ne.symm
            rw [dist_comm] at hx_dist
            linarith
          have hx_mono : ∀ ⦃k m : ℕ⦄, k ≤ m → ConeLE P (T^[k] x) (T^[m] x) := by
            intro k m hkm
            induction hkm with
            | refl => exact coneLE_refl P _
            | @step m' _ ih =>
              exact coneLE_trans ih (by
                simpa only [Function.iterate_succ_apply] using
                  hK_mono_iter m' hx_K (hK_maps hx_K) hx_sub)
          obtain ⟨q, hq_K, hxq_tend, hxq_le⟩ :=
            tendsto_of_coneLE_mono_bdd hsal (fun k ↦ hK_maps.iterate k hx_K) hx_mono
          have hq_fix : IsFixedPt T q :=
            isFixedPt_of_tendsto_coneInterval (hcont.mono hK_sub)
              (fun k ↦ hK_maps.iterate k hx_K) hq_K hxq_tend
          have hq_ne_r : q ≠ rStar := fun hqr ↦ by
            have hx_le_q : ConeLE P x q := by simpa using hxq_le 0
            rw [hqr] at hx_le_q
            exact hx_ne_r (coneLE_antisymm hsal hx_le_q hx_K.1)
          have hq_c : q = cStar := (hno_other q hq_K hq_fix).resolve_left hq_ne_r
          subst hq_c
          have hxk_ne : ∀ k, T^[k] x ≠ q := fun k ↦ by
            induction k with
            | zero => exact hx_ne_c
            | succ k ih =>
              have hs := hstrong (hK_sub (hK_maps.iterate k hx_K)) hcStar_ab
                ⟨(hK_maps.iterate k hx_K).2, ih⟩
              rw [hcStar_fix.eq, ← Function.iterate_succ_apply' T k x] at hs
              exact coneStrongLT_ne hn hsal hs
          have hxk_strong : ∀ k, ConeStrongLT P (T^[k + 1] x) q := fun k ↦ by
            have hs := hstrong (hK_sub (hK_maps.iterate k hx_K)) hcStar_ab
              ⟨(hK_maps.iterate k hx_K).2, hxk_ne k⟩
            rwa [hcStar_fix.eq, ← Function.iterate_succ_apply' T k x] at hs
          have hxq_shift : Tendsto (fun k ↦ T^[k + 1] x) atTop (nhds q) :=
            (tendsto_add_atTop_iff_nat 1).mpr hxq_tend
          have hcStar_low : LowStab q := by
            refine ⟨hcStar_ab, hcStar_fix, fun ε hε ↦ ?_⟩
            obtain ⟨k, hk_dist⟩ := Metric.tendsto_atTop.mp hxq_shift ε hε
            let w := T^[k + 1] x
            let V : Set (Fin n → ℝ) := {z | ConeStrongLT P w z}
            have hV_nhds : V ∈ nhds q := (isOpen_coneStrongLT_right P w).mem_nhds (hxk_strong k)
            refine ⟨0, w, hk_dist k le_rfl, V, hV_nhds, fun z ⟨hz_mem, hz_V⟩ m _ ↦ ?_⟩
            have hw_le_m : ConeLE P w (T^[m] w) := by
              rw [← Function.iterate_add_apply]
              exact hx_mono (Nat.le_add_left _ _)
            exact coneLE_trans hw_le_m (hmono_iter m (hK_sub (hK_maps.iterate (k + 1) hx_K))
              hz_mem (coneStrongLT_coneLE hz_V))
          exact hcStar_ne (hrStar_max q hcStar_low hcStar_int.1)
        · have hc_nhds : {y : Fin n → ℝ | ConeStrongLT P rStar y} ∈ nhds cStar :=
            (isOpen_coneStrongLT_right P rStar).mem_nhds hrc_strong
          obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hc_nhds
          let δ₂ := min δ' δ₁
          have hδ₂_pos : 0 < δ₂ := lt_min hδ'_pos hδ₁_pos
          obtain ⟨y, hy_K, hy_ne_c, hy_dist, hy_sup⟩ := hsup_all δ₂ hδ₂_pos (min_le_right _ _)
          have hy_strong : ConeStrongLT P rStar y :=
            hδ'_sub (hy_dist.trans (min_le_left _ _))
          have hy_anti : ∀ ⦃k m : ℕ⦄, k ≤ m → ConeLE P (T^[m] y) (T^[k] y) := by
            intro k m hkm
            induction hkm with
            | refl => exact coneLE_refl P _
            | @step m' _ ih =>
              exact coneLE_trans (by
                simpa only [Function.iterate_succ_apply] using
                  hK_mono_iter m' (hK_maps hy_K) hy_K hy_sup) ih
          obtain ⟨p, hp_K, hy_tend, hp_le⟩ :=
            tendsto_of_coneLE_anti_bdd hsal (fun k ↦ hK_maps.iterate k hy_K) hy_anti
          have hp_fix : IsFixedPt T p :=
            isFixedPt_of_tendsto_coneInterval (hcont.mono hK_sub)
              (fun k ↦ hK_maps.iterate k hy_K) hp_K hy_tend
          have hp_ne_c : p ≠ cStar := fun hpc ↦ by
            have hp_le_y : ConeLE P p y := by simpa using hp_le 0
            rw [hpc] at hp_le_y
            exact hy_ne_c (coneLE_antisymm hsal hy_K.2 hp_le_y)
          have hp_r : p = rStar := (hno_other p hp_K hp_fix).resolve_right hp_ne_c
          rw [hp_r] at hy_tend
          refine isRelativelyStableFixedPt_coneInterval_of_traps
            hsal hcont hmaps hrStar_mem hrStar_fix fun δ hδ ↦ ?_
          obtain ⟨K₁, z, hz_dist, V₁, hV₁, htrap_V₁⟩ := hrStar_trap δ hδ
          obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hy_tend δ hδ
          let V₂ : Set (Fin n → ℝ) := {x | ConeStrongLT P x y}
          have hV₂ : V₂ ∈ nhds rStar := (isOpen_coneStrongLT_left P y).mem_nhds hy_strong
          exact ⟨max K₁ K₂, fun _ ↦ z, fun k ↦ T^[k] y,
            fun _ _ ↦ hz_dist, fun k hk ↦ hK₂ k ((le_max_right _ _).trans hk),
            V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, fun x ⟨hx_mem, hx_V₁, hx_V₂⟩ k hk ↦
              ⟨htrap_V₁ x ⟨hx_mem, hx_V₁⟩ k ((le_max_left _ _).trans hk),
               hmono_iter k hx_mem (hK_sub hy_K) (coneStrongLT_coneLE hx_V₂)⟩⟩

end RelativeStabilityAndConeOrder

end Papers.arxiv_2402_15479
