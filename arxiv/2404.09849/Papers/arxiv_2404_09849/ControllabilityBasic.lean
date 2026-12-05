module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Susana N. Gomes,
   Marie-Therese Wolfram, "Steering opinion dynamics through control of social networks",
   arXiv:2404.09849 (v1), https://arxiv.org/abs/2404.09849. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Papers.arxiv_2404_09849.ModelFormulation

/-!
# Controllability Foundations, Uncontrollability, and Displacement Bounds (`arXiv:2404.09849v1`)

This module formalizes Definition 3.1, Proposition 3.1, Lemma 3.1, memory-weight ODE solutions,
piecewise trajectory concatenation, and exponential tracking bounds from Section 3.1
(`main.tex` lines 177–370) of Nugent, Gomes, and Wolfram (`arXiv:2404.09849v1`) under standard
Lean axioms.

## Source correspondence

- `main.tex` lines 181–215 (Proposition 3.1): `exists_uncontrollable_initial`.
- `main.tex` lines 221–223 (Definition 3.1): `IsEmptyNetwork`, `IsNonEmptyNetwork`,
  `IsEmptyNetwork.inDegree_eq_one`.
- `main.tex` lines 281–305 (Lemma 3.1): `abs_sub_le_of_erase_control`,
  `abs_sub_lt_of_erase_control`, `lemma31_strict_ineq_counterexample`.
- `main.tex` lines 225–269, 309–370, 595–758: `isControlledODESolution_concat`,
  `twoAgent_gap_exp_bound`, `scalar_track_exp_bound`, `agent_track_node_exp_bound`.

## Formalization notes

- **Lemma 3.1 (bounds on distance travelled, `main.tex` lines 281–291)**: the
  statement asserts strict `<` without `D(t_0) > 0` and `k_i(t_0) > 1` (while line 303 concludes
  `\leq`). When `k_i(t_0) = 1` or `D(t_0) = 0`, both sides vanish; we prove unconditional `\leq`
  (`abs_sub_le_of_erase_control`), strict `<` under `0 < opinionDiameter x t₀` and
  `1 < inDegree (w t₀) i` (`abs_sub_lt_of_erase_control`), and
  `lemma31_strict_ineq_counterexample`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

/-! ### 1. Definition 3.1: Empty and Non-Empty Networks (`main.tex` lines 221–223) -/

/-- A network `w : Fin N → Fin N → ℝ` is *empty* if `w_{ij} = 0` for all `i ≠ j`. -/
def IsEmptyNetwork {N : ℕ} (w : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → w i j = 0

@[simp] theorem isEmptyNetwork_iff {N : ℕ} {w : Fin N → Fin N → ℝ} :
    IsEmptyNetwork w ↔ ∀ i j : Fin N, i ≠ j → w i j = 0 := by rfl

/-- A network `w : Fin N → Fin N → ℝ` is *non-empty* if there exist `i ≠ j` with `w_{ij} > 0`. -/
def IsNonEmptyNetwork {N : ℕ} (w : Fin N → Fin N → ℝ) : Prop :=
  ∃ i j : Fin N, i ≠ j ∧ 0 < w i j

@[simp] theorem isNonEmptyNetwork_iff {N : ℕ} {w : Fin N → Fin N → ℝ} :
    IsNonEmptyNetwork w ↔ ∃ i j : Fin N, i ≠ j ∧ 0 < w i j := by rfl

/-- Every agent in an empty valid network has in-degree `k_i = 1`. -/
theorem IsEmptyNetwork.inDegree_eq_one {N : ℕ} {w : Fin N → Fin N → ℝ}
    (hw : IsNetworkWeight w) (hemp : IsEmptyNetwork w) (i : Fin N) : inDegree w i = 1 := by
  rw [inDegree_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hw.diag i,
    Finset.sum_eq_zero fun j hj ↦ hemp i j (Finset.ne_of_mem_erase hj).symm, add_zero]

/-! ### 2. Explicit Memory-Weight ODE Solutions and Piecewise Concatenation -/

private lemma hasDerivAt_exp_mul_sub (a t₀ t : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (a * (r - t₀))) (a * Real.exp (a * (t - t₀))) t := by
  simpa [mul_comm] using (show HasDerivAt (fun r ↦ a * (r - t₀)) a t by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul a).exp

/-- Closed-form solution `w(t) = ℓ(u₀) + (w₀ - ℓ(u₀)) exp(-s(u₀)(t - t₀))` of the memory weight
ODE `w'(t) = s(u₀)(ℓ(u₀) - w(t))` starting from `w(t₀) = w₀`. -/
noncomputable def constMemoryWeight (s ℓ : ℝ → ℝ) (u₀ w₀ t₀ t : ℝ) : ℝ :=
  ℓ u₀ + (w₀ - ℓ u₀) * Real.exp (-s u₀ * (t - t₀))

theorem constMemoryWeight_def (s ℓ : ℝ → ℝ) (u₀ w₀ t₀ : ℝ) :
    constMemoryWeight s ℓ u₀ w₀ t₀ =
      fun t ↦ ℓ u₀ + (w₀ - ℓ u₀) * Real.exp (-s u₀ * (t - t₀)) := by rfl

@[simp] theorem constMemoryWeight_apply (s ℓ : ℝ → ℝ) (u₀ w₀ t₀ t : ℝ) :
    constMemoryWeight s ℓ u₀ w₀ t₀ t =
      ℓ u₀ + (w₀ - ℓ u₀) * Real.exp (-s u₀ * (t - t₀)) := by rfl

theorem constMemoryWeight_self (s ℓ : ℝ → ℝ) (u₀ w₀ t₀ : ℝ) :
    constMemoryWeight s ℓ u₀ w₀ t₀ t₀ = w₀ := by simp [constMemoryWeight_apply]

theorem constMemoryWeight_zero (s ℓ : ℝ → ℝ) (w₀ t₀ t : ℝ) (hs0 : s 0 = 0) :
    constMemoryWeight s ℓ 0 w₀ t₀ t = w₀ := by simp [constMemoryWeight_apply, hs0]

theorem constMemoryWeight_mem_Icc {s ℓ : ℝ → ℝ} {u₀ w₀ t₀ t : ℝ}
    (hs : 0 ≤ s u₀) (hℓ : ℓ u₀ ∈ Icc (0 : ℝ) 1) (hw₀ : w₀ ∈ Icc (0 : ℝ) 1) (ht : t₀ ≤ t) :
    constMemoryWeight s ℓ u₀ w₀ t₀ t ∈ Icc (0 : ℝ) 1 := by
  rw [constMemoryWeight_apply]; set e : ℝ := Real.exp (-s u₀ * (t - t₀))
  have he : e ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
  rw [show ℓ u₀ + (w₀ - ℓ u₀) * e = (1 - e) * ℓ u₀ + e * w₀ by ring]
  exact ⟨by nlinarith [hℓ.1, hw₀.1, he.1, he.2], by nlinarith [hℓ.2, hw₀.2, he.1, he.2]⟩

theorem hasDerivAt_constMemoryWeight (s ℓ : ℝ → ℝ) (u₀ w₀ t₀ t : ℝ) :
    HasDerivAt (constMemoryWeight s ℓ u₀ w₀ t₀)
      (memoryControl s ℓ u₀ (constMemoryWeight s ℓ u₀ w₀ t₀ t)) t := by
  rw [constMemoryWeight_def]
  refine (((hasDerivAt_exp_mul_sub (-s u₀) t₀ t).const_mul (w₀ - ℓ u₀)).const_add
    (ℓ u₀)).congr_deriv (by rw [memoryControl_apply]; ring)

theorem constMemoryWeight_comp (s ℓ : ℝ → ℝ) (u₀ w₀ t₀ t₁ t₂ : ℝ) :
    constMemoryWeight s ℓ u₀ (constMemoryWeight s ℓ u₀ w₀ t₀ t₁) t₁ t₂ =
      constMemoryWeight s ℓ u₀ w₀ t₀ t₂ := by
  simp only [constMemoryWeight_apply, add_sub_cancel_left, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Mean-value upper bound on `[a, b]` using `HasDerivWithinAt ... (Ici 0)` at interior points. -/
theorem sub_le_mul_of_hasDerivWithinAt_Ici {g g' : ℝ → ℝ} {a b C : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ r ∈ Ioo a b, HasDerivWithinAt g (g' r) (Ici 0) r)
    (hg_le : ∀ r ∈ Ioo a b, g' r ≤ C) : g b - g a ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont fun r hr ↦
    ((hg_deriv r hr).mono fun _ (hy : _ ∈ Icc a b) ↦ ha.trans hy.1).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hg_le c hc)

/-- Mean-value lower bound on `[a, b]` using `HasDerivWithinAt ... (Ici 0)` at interior points. -/
theorem mul_le_sub_of_hasDerivWithinAt_Ici {g g' : ℝ → ℝ} {a b C : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ r ∈ Ioo a b, HasDerivWithinAt g (g' r) (Ici 0) r)
    (hg_ge : ∀ r ∈ Ioo a b, C ≤ g' r) : C * (b - a) ≤ g b - g a := by
  linarith [sub_le_mul_of_hasDerivWithinAt_Ici (g := fun r ↦ -g r) (g' := fun r ↦ -g' r)
    (C := -C) ha hab hg_cont.neg (fun r hr ↦ (hg_deriv r hr).neg)
    (fun r hr ↦ neg_le_neg (hg_ge r hr))]

/-- Piecewise-differentiable trajectory on `[0, ∞)` with finitely many break points `bpts`
satisfies interval integrability and the integral equation on `[0, t]`. -/
theorem intervalIntegrable_and_eq_integral_of_piecewise_hasDerivAt
    {g g' : ℝ → ℝ} {bpts : List ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (hg_deriv : ∀ r ≥ 0, r ∉ bpts → HasDerivAt g (g' r) r)
    (hg'_bdd : ∃ C : ℝ, ∀ r ≥ 0, |g' r| ≤ C)
    (hg'_cont : ∀ a b, (∀ r ∈ Ioo a b, r ∉ bpts) → ContinuousOn g' (Ioo a b))
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable g' volume 0 t ∧ g t = g 0 + ∫ s in (0 : ℝ)..t, g' s := by
  classical
  have hmain : ∀ (L : List ℝ) (a b : ℝ), 0 ≤ a → a ≤ b → (∀ r ∈ Ioo a b, r ∈ bpts → r ∈ L) →
      IntervalIntegrable g' volume a b ∧ g b = g a + ∫ s in a..b, g' s := by
    intro L; induction L with
    | nil =>
      intro a b ha hab hno; rcases eq_or_lt_of_le hab with rfl | hlt
      · exact ⟨IntervalIntegrable.refl, by simp⟩
      have hno' : ∀ r ∈ Ioo a b, r ∉ bpts := fun r hr hrb ↦ by simpa using hno r hr hrb
      obtain ⟨C, hC⟩ := hg'_bdd
      have hint : IntervalIntegrable g' volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr <|
          IntegrableOn.of_bound measure_Ioo_lt_top ((hg'_cont a b hno').aestronglyMeasurable
            measurableSet_Ioo) C ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
              simpa [Real.norm_eq_abs] using hC s (ha.trans hs.1.le))
      refine ⟨hint, ?_⟩
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt
        (fun r hr ↦ hg_deriv r (ha.trans hr.1.le) (hno' r hr)) hint
        (by rw [← nhdsWithin_Ioo_eq_nhdsGT hlt]
            exact (hg_cont a ha).mono fun _ z ↦ ha.trans z.1.le)
        (by rw [← nhdsWithin_Ioo_eq_nhdsLT hlt]
            exact (hg_cont b (ha.trans hlt.le)).mono fun _ z ↦ ha.trans z.1.le)]
    | cons p rest ih =>
      intro a b ha hab hcov; by_cases hp : p ∈ Ioo a b
      · have h1 := ih a p ha hp.1.le fun r hr hrb ↦
          (List.mem_cons.mp (hcov r ⟨hr.1, hr.2.trans hp.2⟩ hrb)).resolve_left hr.2.ne
        have h2 := ih p b (ha.trans hp.1.le) hp.2.le fun r hr hrb ↦
          (List.mem_cons.mp (hcov r ⟨hp.1.trans hr.1, hr.2⟩ hrb)).resolve_left hr.1.ne'
        exact ⟨h1.1.trans h2.1, by
          rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1]
          linarith [h1.2, h2.2]⟩
      · exact ih a b ha hab fun r hr hrb ↦
          (List.mem_cons.mp (hcov r hr hrb)).resolve_left fun hEq ↦ hp (hEq ▸ hr)
  exact hmain bpts 0 t le_rfl ht fun _ _ hr ↦ hr

/-- Along any solution of the memory-weight ODE, if `u_{ij}(r) = u_const` throughout `[t₀, t₁]`,
then `w_{ij}(t) = constMemoryWeight s ℓ u_const (w_{ij}(t₀)) t₀ t` for all `t ∈ [t₀, t₁]`. -/
theorem weight_eq_constMemoryWeight_of_const_control {N : ℕ} {φ : ℝ → ℝ} {s ℓ : ℝ → ℝ}
    {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ (memoryControl s ℓ) u x w)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) {i j : Fin N} (hij : i ≠ j)
    {u_const : ℝ} (hu : ∀ r ∈ Icc t₀ t₁, u r i j = u_const) :
    ∀ t ∈ Icc t₀ t₁, w t i j = constMemoryWeight s ℓ u_const (w t₀ i j) t₀ t := by
  let S := s u_const; let L := ℓ u_const; let g_ext : ℝ → ℝ := fun r ↦ -S * (w (max 0 r) i j - L)
  have hg_c : Continuous g_ext := continuous_const.mul (((hsol.cont_w i j).comp_continuous
    (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)).sub continuous_const)
  have hw_int : ∀ t ∈ Icc t₀ t₁, w t i j - L = (w t₀ i j - L) + ∫ r in t₀..t, g_ext r := by
    intro t ht; obtain ⟨h1, e1⟩ := hsol.weight_int t (ht₀.trans ht.1) i j hij
    obtain ⟨h0, e0⟩ := hsol.weight_int t₀ ht₀ i j hij
    have hcg : ∫ r in t₀..t, memoryControl s ℓ (u r i j) (w r i j) = ∫ r in t₀..t, g_ext r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le ht.1] at hr; simp only [g_ext, S, L, hu r ⟨hr.1, hr.2.trans ht.2⟩,
          max_eq_right (ht₀.trans hr.1), memoryControl_apply]; ring
    linarith [(intervalIntegral.integral_add_adjacent_intervals h0 (h0.symm.trans h1)).symm]
  let h : ℝ → ℝ := fun r ↦ (w r i j - L) * Real.exp (S * (r - t₀))
  have hh_c : ContinuousOn h (Icc t₀ t₁) := (((hsol.cont_w i j).mono fun _ (hr : _ ∈ Icc t₀ t₁) ↦
    ht₀.trans hr.1).sub continuousOn_const).mul (Continuous.continuousOn (by fun_prop))
  have hh_d : ∀ r ∈ Ioo t₀ t₁, HasDerivWithinAt h 0 (Ici 0) r := fun r hr ↦ by
    have hwd : HasDerivAt (fun τ ↦ w τ i j - L) (-S * (w r i j - L)) r := by
      simpa only [g_ext, max_eq_right (ht₀.trans hr.1.le)] using
        ((intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable t₀ r)
          (hg_c.stronglyMeasurableAtFilter volume (𝓝 r)) hg_c.continuousAt).const_add
          (w t₀ i j - L)).congr_of_eventuallyEq
          (eventually_of_mem (Icc_mem_nhds hr.1 hr.2) hw_int)
    refine (hwd.mul (hasDerivAt_exp_mul_sub S t₀ r)).hasDerivWithinAt.congr_deriv ?_; ring
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | hlt; · simp
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) hlt
    (hh_c.mono (Icc_subset_Icc_right ht.2)) fun r hr ↦ ((hh_d r ⟨hr.1, hr.2.trans_le ht.2⟩).mono
      fun _ (hy : _ ∈ Icc t₀ t) ↦ ht₀.trans hy.1).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have heq : (w t i j - L) * Real.exp (S * (t - t₀)) = w t₀ i j - L := by
    simpa [h, sub_eq_zero] using (div_eq_zero_iff.mp hc.symm).resolve_right (sub_pos.mpr hlt).ne'
  rw [constMemoryWeight_apply, neg_mul, Real.exp_neg]
  linarith [(eq_mul_inv_iff_mul_eq₀ (Real.exp_pos (S * (t - t₀))).ne').mpr heq]

/-- Under an edge-erasure control `u_{ij}(r) = u^-` (`s(u^-) = S`, `ℓ(u^-) = 0`) for all `r ≥ t₀`,
an off-diagonal weight decays exponentially as `w_{ij}(t) = w_{ij}(t₀) exp(-S(t - t₀))`. -/
theorem weight_eq_mul_exp_of_erase_control {N : ℕ} {φ : ℝ → ℝ} {s ℓ : ℝ → ℝ}
    {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ (memoryControl s ℓ) u x w)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {i j : Fin N} (hij : i ≠ j)
    {u_minus S : ℝ} (hS : s u_minus = S) (hℓ : ℓ u_minus = 0)
    (hu : ∀ r ≥ t₀, u r i j = u_minus) :
    ∀ t ≥ t₀, w t i j = w t₀ i j * Real.exp (-S * (t - t₀)) := fun t ht ↦ by
  rw [weight_eq_constMemoryWeight_of_const_control hsol ht₀ hij
    (fun r hr ↦ hu r hr.1) t ⟨ht, le_rfl⟩, constMemoryWeight_apply, hℓ, hS]; ring

/-- A time-independent control matrix `u₀` induces an explicit global controlled ODE solution
via `constMemoryWeight` and `opinionTrajectory`. -/
theorem isControlledODESolution_const_control {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ}
    {x₀ : Fin N → ℝ} (hx₀ : IsBoundedOpinion x₀)
    {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀)
    (u₀ : Fin N → Fin N → ℝ) (hs : ∀ i j : Fin N, 0 ≤ s (u₀ i j))
    (hℓ : ∀ i j : Fin N, ℓ (u₀ i j) ∈ Icc (0 : ℝ) 1) :
    let w : ℝ → Fin N → Fin N → ℝ :=
      fun t i j ↦ if i = j then 1 else constMemoryWeight s ℓ (u₀ i j) (w₀ i j) 0 t
    IsControlledODESolution φ (memoryControl s ℓ) (fun _ ↦ u₀) (opinionTrajectory φ w x₀) w := by
  intro w
  have hcm : ∀ i j, Continuous (constMemoryWeight s ℓ (u₀ i j) (w₀ i j) 0) := fun i j ↦
    continuous_iff_continuousAt.mpr fun r ↦
      (hasDerivAt_constMemoryWeight _ _ _ _ _ r).continuousAt
  refine isControlledODESolution_opinionTrajectory hφ (memoryControl s ℓ) hx₀ ?_ ?_ ?_
  · refine fun t ht ↦ isNetworkWeight_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ by simp [w]⟩
    by_cases h : i = j <;> simp only [w, h, ↓reduceIte]
    exacts [⟨zero_le_one, le_rfl⟩,
      constMemoryWeight_mem_Icc (hs i j) (hℓ i j) ((isNetworkWeight_iff.mp hw₀).1 i j) ht]
  · intro i j; by_cases h : i = j <;> simp only [w, h, ↓reduceIte]
    exacts [continuousOn_const, (hcm i j).continuousOn]
  · intro t _ i j hij
    have hc : Continuous fun r ↦
        memoryControl s ℓ (u₀ i j) (constMemoryWeight s ℓ (u₀ i j) (w₀ i j) 0 r) := by
      simp only [memoryControl_apply]; exact continuous_const.mul (continuous_const.sub (hcm i j))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦
      hasDerivAt_constMemoryWeight s ℓ (u₀ i j) (w₀ i j) 0 r) (hc.intervalIntegrable 0 t)
    simp only [w, hij, ↓reduceIte, constMemoryWeight_self] at hftc ⊢
    exact ⟨hc.intervalIntegrable 0 t, by linarith⟩

/-- Piecewise concatenation of two control trajectories at switching time `T`. -/
noncomputable def concatControl {N : ℕ} (T : ℝ) (u₁ u₂ : ℝ → Fin N → Fin N → ℝ) (t : ℝ) :
    Fin N → Fin N → ℝ := if t ≤ T then u₁ t else u₂ (t - T)

theorem concatControl_def {N : ℕ} (T : ℝ) (u₁ u₂ : ℝ → Fin N → Fin N → ℝ) :
    concatControl T u₁ u₂ = fun t ↦ if t ≤ T then u₁ t else u₂ (t - T) := by rfl

@[simp] theorem concatControl_apply {N : ℕ} (T : ℝ) (u₁ u₂ : ℝ → Fin N → Fin N → ℝ) (t : ℝ) :
    concatControl T u₁ u₂ t = if t ≤ T then u₁ t else u₂ (t - T) := by rfl

theorem concatControl_of_le {N : ℕ} {T t : ℝ} (ht : t ≤ T) (u₁ u₂ : ℝ → Fin N → Fin N → ℝ) :
    concatControl T u₁ u₂ t = u₁ t := by simp [concatControl_apply, ht]

theorem concatControl_of_gt {N : ℕ} {T t : ℝ} (ht : T < t) (u₁ u₂ : ℝ → Fin N → Fin N → ℝ) :
    concatControl T u₁ u₂ t = u₂ (t - T) := by simp [concatControl_apply, not_le.mpr ht]

/-- Piecewise concatenation of two weight trajectories at switching time `T`. -/
noncomputable def concatWeight {N : ℕ} (T : ℝ) (w₁ w₂ : ℝ → Fin N → Fin N → ℝ) (t : ℝ) :
    Fin N → Fin N → ℝ := if t ≤ T then w₁ t else w₂ (t - T)

theorem concatWeight_def {N : ℕ} (T : ℝ) (w₁ w₂ : ℝ → Fin N → Fin N → ℝ) :
    concatWeight T w₁ w₂ = fun t ↦ if t ≤ T then w₁ t else w₂ (t - T) := by rfl

@[simp] theorem concatWeight_apply {N : ℕ} (T : ℝ) (w₁ w₂ : ℝ → Fin N → Fin N → ℝ) (t : ℝ) :
    concatWeight T w₁ w₂ t = if t ≤ T then w₁ t else w₂ (t - T) := by rfl

theorem concatWeight_of_le {N : ℕ} {T t : ℝ} (ht : t ≤ T) (w₁ w₂ : ℝ → Fin N → Fin N → ℝ) :
    concatWeight T w₁ w₂ t = w₁ t := by simp [concatWeight_apply, ht]

theorem concatWeight_of_gt {N : ℕ} {T t : ℝ} (ht : T < t) (w₁ w₂ : ℝ → Fin N → Fin N → ℝ) :
    concatWeight T w₁ w₂ t = w₂ (t - T) := by simp [concatWeight_apply, not_le.mpr ht]

/-- Concatenating two compatible controlled ODE solutions at `T ≥ 0` yields a controlled ODE
solution under `concatControl T u₁ u₂` and `concatWeight T w₁ w₂` whose opinion trajectory
matches `x₁` on `[0, T]` and `x₂ (· - T)` on `[T, ∞)`. -/
theorem isControlledODESolution_concat {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {f : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {u₁ u₂ w₁ w₂ : ℝ → Fin N → Fin N → ℝ} {x₁ x₂ : ℝ → Fin N → ℝ}
    (hsol₁ : IsControlledODESolution φ f u₁ x₁ w₁)
    (hsol₂ : IsControlledODESolution φ f u₂ x₂ w₂)
    (hx_match : x₂ 0 = x₁ T) (hw_match : w₂ 0 = w₁ T) :
    IsControlledODESolution φ f (concatControl T u₁ u₂)
        (opinionTrajectory φ (concatWeight T w₁ w₂) (x₁ 0)) (concatWeight T w₁ w₂) ∧
      (∀ t ∈ Icc (0 : ℝ) T, opinionTrajectory φ (concatWeight T w₁ w₂) (x₁ 0) t = x₁ t) ∧
      (∀ t ≥ T, opinionTrajectory φ (concatWeight T w₁ w₂) (x₁ 0) t = x₂ (t - T)) := by
  let u_cat := concatControl T u₁ u₂; let w_cat := concatWeight T w₁ w₂
  let x_cat := opinionTrajectory φ w_cat (x₁ 0)
  have hw_valid : ∀ t ≥ 0, IsNetworkWeight (w_cat t) := fun t ht ↦ (le_or_gt t T).elim
    (fun h ↦ by simpa only [w_cat, concatWeight_of_le h] using hsol₁.valid_w t ht)
    (fun h ↦ by
      simpa only [w_cat, concatWeight_of_gt h] using hsol₂.valid_w (t - T) (by linarith))
  have hw_cont : ∀ i j : Fin N, ContinuousOn (fun t ↦ w_cat t i j) (Ici 0) := fun i j ↦
    (((hsol₁.cont_w i j).mono Icc_subset_Ici_self).congr
      (fun t ht ↦ by simp only [w_cat, concatWeight_of_le ht.2])).union_of_isClosed
      (((hsol₂.cont_w i j).comp (continuous_id.sub continuous_const).continuousOn
        fun _ ht ↦ sub_nonneg.mpr ht).congr fun t ht ↦ by
          dsimp only [Function.comp_def, Pi.sub_apply, id_eq]
          exact (eq_or_lt_of_le ht).elim (fun h ↦ by simp [w_cat, h, hw_match])
            (fun h ↦ by dsimp only [w_cat]; rw [concatWeight_of_gt h]))
      isClosed_Icc isClosed_Ici |>.mono fun t ht ↦ (le_or_gt t T).imp (⟨ht, ·⟩) le_of_lt
  have hw_int : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j →
      IntervalIntegrable (fun s ↦ f (u_cat s i j) (w_cat s i j)) volume 0 t ∧
        w_cat t i j = w_cat 0 i j + ∫ s in (0 : ℝ)..t, f (u_cat s i j) (w_cat s i j) := by
    intro t ht i j hij; let Fw : ℝ → ℝ := fun s ↦ f (u_cat s i j) (w_cat s i j)
    have hw0 : w_cat 0 i j = w₁ 0 i j := by simp only [w_cat, concatWeight_of_le hT]
    have hcon₁ : ∀ {b}, 0 ≤ b → b ≤ T →
        EqOn Fw (fun s ↦ f (u₁ s i j) (w₁ s i j)) (uIoc 0 b) := fun hb hbT s hs ↦ by
      rw [uIoc_of_le hb] at hs; simp only [Fw, u_cat, w_cat,
        concatControl_of_le (hs.2.trans hbT), concatWeight_of_le (hs.2.trans hbT)]
    have hceq : ∀ a b g, EqOn Fw g (uIoc a b) → ∫ s in a..b, Fw s = ∫ s in a..b, g s :=
      fun _ _ _ h ↦ intervalIntegral.integral_congr_ae (ae_of_all _ h)
    by_cases htT : t ≤ T
    · obtain ⟨hint₁, heq₁⟩ := hsol₁.weight_int t ht i j hij; have hc := hcon₁ ht htT
      refine ⟨hint₁.congr hc.symm, ?_⟩
      change w_cat t i j = w_cat 0 i j + ∫ s in (0 : ℝ)..t, Fw s
      rw [hw0, hceq _ _ _ hc, ← heq₁]; simp [w_cat, htT]
    · have hTt : T < t := not_le.mp htT
      obtain ⟨hint₁, heq₁⟩ := hsol₁.weight_int T hT i j hij
      obtain ⟨hint₂, heq₂⟩ := hsol₂.weight_int (t - T) (sub_nonneg.mpr hTt.le) i j hij
      have hc2 : EqOn Fw (fun s ↦ f (u₂ (s - T) i j) (w₂ (s - T) i j)) (uIoc T t) :=
        fun s hs ↦ by rw [uIoc_of_le hTt.le] at hs; simp only [Fw, u_cat, w_cat,
          concatControl_of_gt hs.1, concatWeight_of_gt hs.1]
      have hi1 := hint₁.congr (hcon₁ hT le_rfl).symm
      have hi2 := (by simpa only [zero_add, sub_add_cancel] using hint₂.comp_sub_right T :
        IntervalIntegrable _ volume T t).congr hc2.symm
      exact ⟨hi1.trans hi2, by
        change w_cat t i j = w_cat 0 i j + ∫ s in (0 : ℝ)..t, Fw s
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hceq _ _ _
          (hcon₁ hT le_rfl), hceq _ _ _ hc2, intervalIntegral.integral_comp_sub_right
          (fun s ↦ f (u₂ s i j) (w₂ s i j)) T, sub_self, hw0]
        linarith [show w_cat t i j = w₂ (t - T) i j from
            congrFun (congrFun (concatWeight_of_gt hTt w₁ w₂) i) j,
          congrFun (congrFun hw_match i) j]⟩
  have hsol_cat := isControlledODESolution_opinionTrajectory hφ f (hsol₁.valid_x 0 le_rfl)
    hw_valid hw_cont hw_int
  have hFc := continuous_uncurry_clampedOpinionField hφ hw_valid hw_cont
  have hFl := norm_clampedOpinionField_sub_le hφ hw_valid
  have hflow_sol : ∀ {a b : ℝ} {uy wy} {y : ℝ → Fin N → ℝ}, 0 ≤ a → a ≤ b →
      IsControlledODESolution φ f uy y wy → (∀ s ∈ Icc a b, wy s = w_cat s) →
      ∀ t ∈ Icc a b, y t = ODE.nonautFlow (clampedOpinionField φ w_cat) a b a (y a) t :=
    fun {a b _ _ y} ha hab hy hwy ↦ ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hab⟩
      hFc.continuousOn (fun s _ ↦ hFl s) (continuousOn_pi.mpr fun i ↦ (hy.cont_x i).mono
        fun _ hr ↦ ha.trans hr.1) rfl fun s hs ↦ by
          rw [clampedOpinionField_of_isBoundedOpinion φ _ (ha.trans hs.1)
            (hy.valid_x s (ha.trans hs.1)), ← hwy s hs, hasDerivWithinAt_pi]
          exact fun i ↦ (hy.deriv_x s (ha.trans hs.1) i).mono fun _ hr ↦ ha.trans hr.1
  have hx_seg1 : ∀ t ∈ Icc (0 : ℝ) T, x_cat t = x₁ t := fun t ht ↦ by
    dsimp only [x_cat]; rw [opinionTrajectory_def,
      ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hT⟩ ht hFc.continuousOn fun s _ ↦ hFl s]
    exact (hflow_sol le_rfl hT hsol₁
      (fun s hs ↦ by dsimp only [w_cat]; rw [concatWeight_of_le hs.2]) t ht).symm
  refine ⟨hsol_cat, hx_seg1, fun t ht ↦ ?_⟩
  let γ : ℝ → Fin N → ℝ := fun s ↦ x₂ (s - T)
  have hγ : ∀ s ∈ Icc T t, HasDerivWithinAt γ
      (clampedOpinionField φ w_cat s (γ s)) (Icc T t) s := fun s hs ↦ by
    have hs0 : 0 ≤ s - T := sub_nonneg.mpr hs.1
    have hws : w_cat s = w₂ (s - T) := (eq_or_lt_of_le hs.1).elim
      (fun h ↦ by subst h; simp [w_cat, hw_match]) (fun h ↦ concatWeight_of_gt h _ _)
    rw [clampedOpinionField_of_isBoundedOpinion φ _ (hT.trans hs.1) (hsol₂.valid_x _ hs0),
      hws, hasDerivWithinAt_pi]
    have hsub : HasDerivWithinAt (fun r : ℝ ↦ r - T) 1 (Icc T t) s := by
      simpa using (hasDerivWithinAt_id s (Icc T t)).sub_const T
    exact fun i ↦ by simpa only [γ, Function.comp_def, mul_one] using
      (hsol₂.deriv_x (s - T) hs0 i).comp s hsub fun _ hr ↦ sub_nonneg.mpr hr.1
  refine (hflow_sol hT ht hsol_cat (fun _ _ ↦ rfl) t ⟨ht, le_rfl⟩).trans
    (ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, ht⟩ hFc.continuousOn (fun s _ ↦ hFl s)
      (continuousOn_pi.mpr fun i ↦ (hsol₂.cont_x i).comp (continuous_id.sub
        continuous_const).continuousOn fun _ hs ↦ sub_nonneg.mpr hs.1)
      (by change x₂ (T - T) = _; rw [sub_self, hx_match, ← hx_seg1 T ⟨hT, le_rfl⟩])
      hγ ⟨ht, le_rfl⟩).symm

/-! ### 3. Proposition 3.1: Uncontrollability -/

private lemma abs_sub_mem_Icc_two {N : ℕ} {x : Fin N → ℝ} (hx : IsBoundedOpinion x)
    (i j : Fin N) : |x j - x i| ∈ Icc (0 : ℝ) 2 :=
  have hx' := isBoundedOpinion_iff.mp hx
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hx' j).1, (hx' i).2],
    by linarith [(hx' j).2, (hx' i).1]⟩⟩

private lemma abs_inv_inDegree_mul_sum_le {N : ℕ} {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (i : Fin N) (S : Finset (Fin N)) (g : Fin N → ℝ) {B : Fin N → ℝ}
    (hg : ∀ j ∈ S, |g j| ≤ B j) : |(1 / inDegree w i) * ∑ j ∈ S, g j| ≤ ∑ j ∈ S, B j := by
  have hk : 1 / inDegree w i ≤ 1 := (div_le_iff₀ (hw.inDegree_pos i)).mpr <| by
    simpa [one_mul] using hw.one_le_inDegree i
  rw [abs_mul, abs_of_pos (one_div_pos.mpr (hw.inDegree_pos i))]
  exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hg))

private lemma phi_ge_and_abs_opinionDrift_le {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {f : ℝ → ℝ → ℝ}
    {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ f u x w)
    (hD0 : opinionDiameter x 0 ≤ (3 / 4 : ℝ) * rStar φ)
    {c : ℝ} (hc_lb : ∀ r ∈ Icc (0 : ℝ) ((3 / 4 : ℝ) * rStar φ), c ≤ φ r) :
    (∀ t ≥ 0, ∀ i j : Fin N, c ≤ φ |x t j - x t i|) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |opinionDrift φ (w t) (x t) i| ≤ N * rStar φ) := by
  have hdiam_le : ∀ t ≥ 0, ∀ i j : Fin N, |x t j - x t i| ≤ (3 / 4 : ℝ) * rStar φ :=
    fun t ht i j ↦ (abs_sub_le_opinionDiameter x t j i).trans
      ((antitoneOn_opinionDiameter hφ hsol le_rfl ht ht).trans hD0)
  refine ⟨fun t ht i j ↦ hc_lb _ ⟨abs_nonneg _, hdiam_le t ht i j⟩, fun t ht i ↦ ?_⟩
  have hwt := hsol.valid_w t ht; rw [opinionDrift_apply]
  refine (abs_inv_inDegree_mul_sum_le hwt i Finset.univ _ (B := fun _ ↦ rStar φ)
    fun j _ ↦ ?_).trans (by simp)
  have hdist := abs_sub_mem_Icc_two (hsol.valid_x t ht) i j
  rw [abs_mul, abs_mul, abs_of_nonneg (hwt.nonneg i j), abs_of_nonneg (hφ.nonneg hdist)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (hφ.nonneg hdist) (hwt.le_one i j)).trans (hφ.le_one hdist))).trans
    ((hdiam_le t ht i j).trans (by linarith [rStar_pos hφ]))

/-- **Proposition 3.1 (`\label{Proposition: Uncontrollability}`, `main.tex` lines 181–215)**:
For every `N > 1`, interaction function `φ`, control function `f`, and interior target
`x^* ∈ (-1, 1)`, there exist admissible initial opinions `x₀` and network weights `w₀` for which
no controlled ODE solution `(x, w)` can reach consensus at `x^*`. -/
theorem exists_uncontrollable_initial {N : ℕ} (hN : 1 < N)
    {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    {f : ℝ → ℝ → ℝ} {S_max : ℝ} (hf : IsControlFunction f S_max)
    {x_star : ℝ} (hx_star : x_star ∈ Ioo (-1 : ℝ) 1) :
    ∃ x₀ : Fin N → ℝ, ∃ w₀ : Fin N → Fin N → ℝ,
      IsAdmissibleInitial φ x₀ x_star ∧ IsNetworkWeight w₀ ∧
      ∀ (u w : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ), x 0 = x₀ → w 0 = w₀ →
        IsControlledODESolution φ f u x w → ¬ ReachesConsensusAt x x_star := by
  have : NeZero N := ⟨by omega⟩; obtain ⟨_, _, _, hS_pos, hf_bdd⟩ := isControlFunction_iff.mp hf
  have hr_pos := rStar_pos hφ; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_sub_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  obtain ⟨c, hc_pos, hc_lb⟩ := exists_pos_lower_bound_of_lt_rStar hφ (by positivity)
    (by linarith : (3 / 4 : ℝ) * rStar φ < rStar φ)
  set ν := min (1 - x_star) (rStar φ / 2); set τ := min (1 / (4 * S_max)) (ν / (4 * N * rStar φ))
  have hν_pos : 0 < ν := lt_min (by linarith [hx_star.2]) (half_pos hr_pos)
  have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
  set slopeLB := (c * ν / 16) * (((N : ℝ) - 1) / N)
  have hslope_pos : 0 < slopeLB := by positivity
  set ε := min ((1 + x_star) / 2) (min (rStar φ / 4) (slopeLB * τ / 2))
  have hε_pos : 0 < ε := lt_min (by linarith [hx_star.1]) (lt_min (by positivity) (by positivity))
  have hε_h : ε ≤ (1 + x_star) / 2 := min_le_left _ _
  have hν_s : ν ≤ 1 - x_star := min_le_left _ _
  have hε_r : ε ≤ rStar φ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hν_r : ν ≤ rStar φ / 2 := min_le_right _ _
  let x₀ : Fin N → ℝ := fun i ↦ if i = 0 then x_star - ε else x_star + ν / 2
  let w₀ : Fin N → Fin N → ℝ := fun i j ↦ if i = j then 1 else if i = 0 then 1 / 2 else 0
  have hx₀_adm : IsAdmissibleInitial φ x₀ x_star := isAdmissibleInitial_iff.mpr ⟨
    isBoundedOpinion_iff.mpr fun i ↦ by
      by_cases hi : i = 0 <;> simp only [x₀, hi, ↓reduceIte, mem_Icc] <;>
        exact ⟨by linarith [hx_star.1], by linarith [hx_star.2]⟩,
    isOrderedOpinion_iff.mpr fun i j hij ↦ by
      by_cases hi : i = 0; · subst hi; simp only [x₀, ↓reduceIte]; split_ifs <;> linarith
      by_cases hj : j = 0; · subst hj; exact absurd (Fin.ext (Nat.le_zero.mp hij)) hi
      simp only [x₀, hi, hj, ↓reduceIte, le_rfl],
    ⟨by linarith [vecMin_le x₀ 0, show x₀ 0 = x_star - ε by simp [x₀]],
     by linarith [le_vecMax x₀ ⟨1, hN⟩,
       show x₀ ⟨1, hN⟩ = x_star + ν / 2 by simp [x₀, show (⟨1, hN⟩ : Fin N) ≠ 0 by simp]]⟩,
    isRChain_iff.mpr ⟨hr_pos, fun i hi ↦ by
      by_cases hi0 : i = 0
      · subst hi0; simp only [x₀, show (⟨0, Nat.lt_of_succ_lt hi⟩ : Fin N) = 0 from rfl,
          ↓reduceIte, show (⟨1, hi⟩ : Fin N) ≠ 0 by simp [Fin.ext_iff]]
        rw [abs_of_pos (by linarith)]; linarith
      · simp only [x₀, show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N) ≠ 0 by simp [Fin.ext_iff, hi0],
          ↓reduceIte, show (⟨i + 1, hi⟩ : Fin N) ≠ 0 by simp [Fin.ext_iff], sub_self, abs_zero]
        exact hr_pos⟩⟩
  have hw₀_valid : IsNetworkWeight w₀ := isNetworkWeight_iff.mpr ⟨fun i j ↦ by
    dsimp only [w₀]; split_ifs <;> constructor <;> norm_num, fun i ↦ by simp [w₀]⟩
  refine ⟨x₀, w₀, hx₀_adm, hw₀_valid, fun u w x hx_init hw_init hsol hcons ↦ ?_⟩
  have hD0_le : opinionDiameter x 0 ≤ (3 / 4 : ℝ) * rStar φ := by
    have hm : x_star - ε ≤ minOpinion x 0 := le_minOpinion_iff.mpr fun i ↦ by
      rw [hx_init]; by_cases hi : i = 0 <;> simp [x₀, hi]; linarith
    have hM : maxOpinion x 0 ≤ x_star + ν / 2 := maxOpinion_le_iff.mpr fun i ↦ by
      rw [hx_init]; by_cases hi : i = 0 <;> simp [x₀, hi]; linarith
    rw [opinionDiameter_eq_sub]; linarith
  have hw_lb : ∀ t ∈ Icc (0 : ℝ) τ, ∀ j : Fin N, (1 / 4 : ℝ) ≤ w t 0 j := fun t ht j ↦ by
    by_cases hj : (0 : Fin N) = j; · subst hj; rw [(hsol.valid_w t ht.1).diag 0]; norm_num
    obtain ⟨_, heq⟩ := hsol.weight_int t ht.1 0 j hj
    have hbnd : ∀ s ∈ uIoc 0 t, ‖f (u s 0 j) (w s 0 j)‖ ≤ S_max := fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs; simpa [Real.norm_eq_abs] using
        hf_bdd (u s 0 j) (w s 0 j) ((isNetworkWeight_iff.mp (hsol.valid_w s hs.1.le)).1 0 j)
    have habs : |∫ s in (0 : ℝ)..t, f (u s 0 j) (w s 0 j)| ≤ S_max * t := by
      simpa [Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    linarith [(abs_le.mp habs).1, show w 0 0 j = 1 / 2 by rw [hw_init]; simp [w₀, hj],
      (mul_le_mul_of_nonneg_left (ht.2.trans (min_le_left _ _)) hS_pos.le).trans_eq
        (by field_simp [hS_pos.ne'] : S_max * (1 / (4 * S_max)) = 1 / 4)]
  obtain ⟨hphi_lb, hdrift_abs⟩ := phi_ge_and_abs_opinionDrift_le hφ hsol hD0_le hc_lb
  have hx_ge : ∀ t ∈ Icc (0 : ℝ) τ, ∀ i : Fin N, i ≠ 0 → x_star + ν / 4 ≤ x t i :=
    fun t ht i hi ↦ by
      linarith [mul_le_sub_of_hasDerivWithinAt_Ici (g := fun r ↦ x r i)
          (g' := fun r ↦ opinionDrift φ (w r) (x r) i) (C := -(N * rStar φ)) le_rfl ht.1
          ((hsol.cont_x i).mono fun _ hr ↦ hr.1) (fun r hr ↦ hsol.deriv_x r hr.1.le i)
          (fun r hr ↦ (abs_le.mp (hdrift_abs r hr.1.le i)).1),
        show x 0 i = x_star + ν / 2 by rw [hx_init]; simp [x₀, hi],
        (mul_le_mul_of_nonneg_left (ht.2.trans (min_le_right _ _)) (by positivity)).trans_eq
          (by field_simp [hN_pos.ne', hr_pos.ne'] : (N : ℝ) * rStar φ * _ = ν / 4)]
  have hx0_le : ∀ t ∈ Icc (0 : ℝ) τ, x t 0 ≤ x_star := fun t ht ↦ by
    obtain ⟨im, him⟩ := exists_eq_minOpinion x t
    have hmin := ((reachesConsensusAt_iff_mem_Icc hφ hsol hcons.reachesConsensus x_star).mp
      hcons t ht.1).1
    rcases eq_or_ne im 0 with rfl | him0 <;> [linarith; linarith [hx_ge t ht im him0]]
  have hx0_dlb : ∀ t ∈ Icc (0 : ℝ) τ, slopeLB ≤ opinionDrift φ (w t) (x t) 0 := fun t ht ↦ by
    have hw0t := hsol.valid_w t ht.1
    have hsum : ((N : ℝ) - 1) * ((1 / 4 : ℝ) * c * (ν / 4)) ≤
        ∑ j ∈ Finset.univ.erase (0 : Fin N), w t 0 j * φ |x t j - x t 0| * (x t j - x t 0) :=
      (by simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ N)] :
        ((N : ℝ) - 1) * ((1 / 4 : ℝ) * c * (ν / 4)) =
          ∑ _j ∈ Finset.univ.erase (0 : Fin N), (1 / 4 : ℝ) * c * (ν / 4)).trans_le
        (Finset.sum_le_sum fun j hj ↦ mul_le_mul (mul_le_mul (hw_lb t ht j)
            (hphi_lb t ht.1 0 j) hc_pos.le (hw0t.nonneg 0 j))
          (by linarith [hx_ge t ht j (Finset.ne_of_mem_erase hj), hx0_le t ht]) (by positivity)
          (mul_nonneg (hw0t.nonneg 0 j) (hc_pos.le.trans (hphi_lb t ht.1 0 j))))
    rw [opinionDrift_eq_sum_erase]
    exact le_trans (le_of_eq (by dsimp only [slopeLB]; ring :
        slopeLB = (1 / N : ℝ) * (((N : ℝ) - 1) * ((1 / 4 : ℝ) * c * (ν / 4)))))
      (mul_le_mul ((one_div_le_one_div hN_pos (hw0t.inDegree_pos 0)).mpr
        (hw0t.inDegree_le_card 0)) hsum (by positivity)
        (one_div_nonneg.mpr (hw0t.inDegree_pos 0).le))
  linarith [mul_le_sub_of_hasDerivWithinAt_Ici (g := fun r ↦ x r 0)
      (g' := fun r ↦ opinionDrift φ (w r) (x r) 0) (C := slopeLB) le_rfl hτ_pos.le
      ((hsol.cont_x 0).mono fun _ hr ↦ hr.1) (fun r hr ↦ hsol.deriv_x r hr.1.le 0)
      (fun r hr ↦ hx0_dlb r (Ioo_subset_Icc_self hr)), hx0_le τ ⟨hτ_pos.le, le_rfl⟩,
    show x 0 0 = x_star - ε by rw [hx_init]; simp [x₀],
    ((min_le_right _ _).trans (min_le_right _ _) : ε ≤ slopeLB * τ / 2)]

/-! ### 4. Lemma 3.1: Distance-Travelled Bound Under Edge Erasure (`main.tex` lines 281–305) -/

private lemma abs_sub_le_mul_one_sub_exp_of_erase_control {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hsol : IsControlledODESolution φ (memoryControl s ℓ) u x w)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (i : Fin N)
    {u_minus S : ℝ} (hS_pos : 0 < S) (hS_eq : s u_minus = S) (hℓ_eq : ℓ u_minus = 0)
    (hu : ∀ r ≥ t₀, ∀ j : Fin N, j ≠ i → u r i j = u_minus) {t : ℝ} (ht : t₀ ≤ t) :
    |x t i - x t₀ i| ≤
      (opinionDiameter x t₀ * (inDegree (w t₀) i - 1) / S) * (1 - Real.exp (-S * (t - t₀))) := by
  let M : ℝ := opinionDiameter x t₀ * (inDegree (w t₀) i - 1)
  have hdrift : ∀ r ∈ Ioo t₀ t,
      |opinionDrift φ (w r) (x r) i| ≤ M * Real.exp (-S * (r - t₀)) := fun r hr ↦ by
    have hr0 : 0 ≤ r := ht₀.trans hr.1.le; have hwt := hsol.valid_w r hr0
    rw [opinionDrift_eq_sum_erase]
    refine (abs_inv_inDegree_mul_sum_le hwt i _ _
      (B := fun j ↦ opinionDiameter x t₀ * (w t₀ i j * Real.exp (-S * (r - t₀))))
      fun j hj ↦ ?_).trans_eq ?_
    · have hji := Finset.ne_of_mem_erase hj
      have hdist := abs_sub_mem_Icc_two (hsol.valid_x r hr0) i j
      rw [abs_mul, abs_mul, abs_of_nonneg (hwt.nonneg i j), abs_of_nonneg (hφ.nonneg hdist)]
      exact (mul_le_mul (mul_le_of_le_one_right (hwt.nonneg i j) (hφ.le_one hdist))
        ((abs_sub_le_opinionDiameter x r j i).trans
          (antitoneOn_opinionDiameter hφ hsol ht₀ hr0 hr.1.le)) (abs_nonneg _)
        (hwt.nonneg i j)).trans_eq (by rw [weight_eq_mul_exp_of_erase_control hsol ht₀ hji.symm
          hS_eq hℓ_eq (fun r' hr' ↦ hu r' hr' j hji) r hr.1.le]; ring)
    · rw [← Finset.mul_sum, ← Finset.sum_mul,
        (hsol.valid_w t₀ ht₀).sum_erase_eq_inDegree_sub_one i]; dsimp only [M]; ring
  let g : ℝ → ℝ := fun r ↦ (M / S) * (1 - Real.exp (-S * (r - t₀)))
  have hbnd : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * (x t i - x t₀ i) ≤ g t := fun σ hσ ↦ by
    have hm := sub_le_mul_of_hasDerivWithinAt_Ici (g := fun r ↦ σ * x r i - g r)
      (g' := fun r ↦ σ * opinionDrift φ (w r) (x r) i - M * Real.exp (-S * (r - t₀))) (C := 0)
      ht₀ ht ((continuousOn_const.mul ((hsol.cont_x i).mono fun _ (hr : _ ∈ Icc t₀ t) ↦
        ht₀.trans hr.1)).sub (Continuous.continuousOn (by fun_prop)))
      (fun r hr ↦ ((hsol.deriv_x r (ht₀.trans hr.1.le) i).const_mul σ).sub
        ((((hasDerivAt_exp_mul_sub (-S) t₀ r).const_sub 1).const_mul (M / S)).congr_deriv
          (by field_simp [hS_pos.ne'])).hasDerivWithinAt)
      (fun r hr ↦ by have ha := abs_le.mp (hdrift r hr); rcases hσ with rfl | rfl <;> linarith)
    linarith [show g t₀ = 0 by simp [g]]
  exact abs_le.mpr ⟨by linarith [hbnd (-1) (Or.inr rfl)], by linarith [hbnd 1 (Or.inl rfl)]⟩

/-- **Lemma 3.1 (`\label{Lemma: bounds on distance travelled}`, non-strict form)**: if all
off-diagonal incoming controls of agent `i` are set to `u^-` (`s(u^-) = S > 0`, `ℓ(u^-) = 0`)
for all `r ≥ t₀`, then `|x_i(t) - x_i(t₀)| ≤ D(t₀)(k_i(t₀) - 1) / S` for `t ≥ t₀`. -/
theorem abs_sub_le_of_erase_control {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hsol : IsControlledODESolution φ (memoryControl s ℓ) u x w)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (i : Fin N)
    {u_minus S : ℝ} (hS_pos : 0 < S) (hS_eq : s u_minus = S) (hℓ_eq : ℓ u_minus = 0)
    (hu : ∀ r ≥ t₀, ∀ j : Fin N, j ≠ i → u r i j = u_minus) {t : ℝ} (ht : t₀ ≤ t) :
    |x t i - x t₀ i| ≤ opinionDiameter x t₀ * (inDegree (w t₀) i - 1) / S :=
  (abs_sub_le_mul_one_sub_exp_of_erase_control hφ hsol ht₀ i hS_pos hS_eq hℓ_eq hu ht).trans
    (mul_le_of_le_one_right (div_nonneg (mul_nonneg (opinionDiameter_nonneg x t₀)
      (sub_nonneg.mpr ((hsol.valid_w t₀ ht₀).one_le_inDegree i))) hS_pos.le)
      (by linarith [Real.exp_pos (-S * (t - t₀))]))

/-- **Lemma 3.1 (`\label{Lemma: bounds on distance travelled}`, strict inequality)**: when
`D(t₀) > 0` and `k_i(t₀) > 1`, the displacement bound under edge erasure holds strictly. -/
theorem abs_sub_lt_of_erase_control {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hsol : IsControlledODESolution φ (memoryControl s ℓ) u x w)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (i : Fin N)
    {u_minus S : ℝ} (hS_pos : 0 < S) (hS_eq : s u_minus = S) (hℓ_eq : ℓ u_minus = 0)
    (hu : ∀ r ≥ t₀, ∀ j : Fin N, j ≠ i → u r i j = u_minus)
    (hD_pos : 0 < opinionDiameter x t₀) (hk_gt : 1 < inDegree (w t₀) i)
    {t : ℝ} (ht : t₀ ≤ t) :
    |x t i - x t₀ i| < opinionDiameter x t₀ * (inDegree (w t₀) i - 1) / S :=
  (abs_sub_le_mul_one_sub_exp_of_erase_control hφ hsol ht₀ i hS_pos hS_eq hℓ_eq hu ht).trans_lt
    (mul_lt_of_lt_one_right (div_pos (mul_pos hD_pos (sub_pos.mpr hk_gt)) hS_pos)
      (by linarith [Real.exp_pos (-S * (t - t₀))]))

/-- Sharpness witness for Lemma 3.1 (`main.tex` line 289): on `N = 2` with `x₀ = ![-1, 1]` and
empty initial network `w₀`, `D(0) = 2 > 0` and `k₀(0) = 1`, so strict inequality fails. -/
theorem lemma31_strict_ineq_counterexample :
    ∃ (φ s ℓ : ℝ → ℝ) (L_φ : ℝ≥0) (S_max u_minus S : ℝ)
      (u w : ℝ → Fin 2 → Fin 2 → ℝ) (x : ℝ → Fin 2 → ℝ),
      IsInteractionFunction φ L_φ ∧ IsControlFunction (memoryControl s ℓ) S_max ∧
      IsControlledODESolution φ (memoryControl s ℓ) u x w ∧
      x 0 = ![-1, 1] ∧ w 0 = (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0) ∧
      0 < S ∧ s u_minus = S ∧ ℓ u_minus = 0 ∧
      (∀ r ≥ 0, ∀ j : Fin 2, j ≠ 0 → u r 0 j = u_minus) ∧
      0 < opinionDiameter x 0 ∧ inDegree (w 0) 0 = 1 ∧
      ∀ t ≥ 0, |x t 0 - x 0 0| = opinionDiameter x 0 * (inDegree (w 0) 0 - 1) / S ∧
        ¬ (|x t 0 - x 0 0| < opinionDiameter x 0 * (inDegree (w 0) 0 - 1) / S) := by
  let s : ℝ → ℝ := fun r ↦ min 1 (r ^ 2); let ℓ : ℝ → ℝ := fun r ↦ max 0 (min 1 ((r + 1) / 2))
  let x₀ : Fin 2 → ℝ := ![-1, 1]; let w₀ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  let u : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ -1
  let w : ℝ → Fin 2 → Fin 2 → ℝ := fun _ ↦ w₀; let x : ℝ → Fin 2 → ℝ := fun _ ↦ x₀
  have hx₀_v : IsBoundedOpinion x₀ := by
    rw [isBoundedOpinion_iff, Fin.forall_fin_two]; norm_num [x₀]
  have hw₀_v : IsNetworkWeight w₀ := isNetworkWeight_iff.mpr
    ⟨fun i j ↦ by dsimp only [w₀]; split_ifs <;> constructor <;> norm_num, fun i ↦ by simp [w₀]⟩
  have hsol : IsControlledODESolution expInteraction (memoryControl s ℓ) u x w :=
    ⟨fun _ _ ↦ hx₀_v, fun _ _ ↦ hw₀_v, fun _ ↦ continuousOn_const, fun _ _ ↦ continuousOn_const,
     fun t _ i ↦ (hasDerivAt_const t (x₀ i)).hasDerivWithinAt.congr_deriv (by
       rw [opinionDrift_eq_sum_erase, Finset.sum_eq_zero fun j hj ↦ by
         simp [w, w₀, (Finset.ne_of_mem_erase hj).symm], mul_zero]),
     fun _ _ _ _ hij ↦ by simp [w, w₀, hij, u, s, ℓ]⟩
  have hD0_pos : 0 < opinionDiameter x 0 := by
    have hle := abs_sub_le_opinionDiameter x 0 1 0; rw [opinionDiameter_apply]
    simp only [x, x₀] at hle ⊢; norm_num at hle; linarith
  have hk0 : inDegree (w 0) 0 = 1 := by simp [inDegree_apply, w, w₀]
  refine ⟨expInteraction, s, ℓ, 1, 1, -1, 1, u, w, x, isInteractionFunction_expInteraction,
    isControlFunction_memoryControl (by simp [s]) (fun r ↦ le_min zero_le_one (sq_nonneg r))
      (fun r ↦ min_le_left 1 (r ^ 2)) zero_lt_one
      (fun r ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩),
    hsol, rfl, rfl, zero_lt_one, by norm_num [s], by norm_num [ℓ], fun _ _ _ _ ↦ rfl,
    hD0_pos, hk0, fun t _ ↦ by rw [hk0]; simp [x]⟩

/-! ### 5. Exponential Decay and Target-Tracking Lemmas -/

private lemma opinionDrift_two_diff (φ : ℝ → ℝ) (w : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    opinionDrift φ w x 1 - opinionDrift φ w x 0 =
      -(w 0 1 / inDegree w 0 + w 1 0 / inDegree w 1) * φ |x 1 - x 0| * (x 1 - x 0) := by
  simp only [opinionDrift_apply, Fin.sum_univ_two, Fin.isValue, sub_self, mul_zero, zero_add,
    add_zero, abs_sub_comm (x 0) (x 1)]; ring

/-- Exponential convergence of a 2-agent gap `z(t) = x₁(t) - x₀(t)` when
`w₀₁(t) / k₀(t) + w₁₀(t) / k₁(t) ≥ ω₀ > 0` for all `t ≥ τ`, `0 ≤ z(τ) ≤ D`, and `φ ≥ c₀ > 0` on
`[0, D]`. -/
theorem twoAgent_gap_exp_bound {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    {s ℓ : ℝ → ℝ} {u w : ℝ → Fin 2 → Fin 2 → ℝ} {x : ℝ → Fin 2 → ℝ}
    (hsol : IsControlledODESolution φ (memoryControl s ℓ) u x w)
    {τ D c₀ ω₀ : ℝ} (hτ : 0 ≤ τ) (hgap_τ : x τ 1 - x τ 0 ≤ D) (hord_τ : x τ 0 ≤ x τ 1)
    (hc_pos : 0 < c₀) (hc_lb : ∀ r ∈ Icc (0 : ℝ) D, c₀ ≤ φ r) (hω_pos : 0 < ω₀)
    (hω_lb : ∀ t ≥ τ, ω₀ ≤ w t 0 1 / inDegree (w t) 0 + w t 1 0 / inDegree (w t) 1) :
    ∀ t ≥ τ, 0 ≤ x t 1 - x t 0 ∧
      x t 1 - x t 0 ≤ (x τ 1 - x τ 0) * Real.exp (-(ω₀ * c₀) * (t - τ)) := by
  have hord : ∀ t ≥ τ, x t 0 ≤ x t 1 := fun t ht ↦ sub_nonpos.mp <|
    finite_barrier_le_zero (ι := Unit) (δ := 1) zero_lt_one (g := fun _ r ↦ x r 0 - x r 1)
      (t₁ := τ) (T := t) (fun _ ↦ ((hsol.cont_x 0).sub (hsol.cont_x 1)).mono fun _ hr ↦
        hτ.trans hr.1) (fun _ ↦ sub_nonpos.mpr hord_τ) (fun r hr _ _ _ _ ↦ by
        have hr0 : 0 ≤ r := hτ.trans hr.1.le; have hwt := hsol.valid_w r hr0
        refine ⟨opinionDrift φ (w r) (x r) 0 - opinionDrift φ (w r) (x r) 1, ?_,
          ((hsol.deriv_x r hr0 0).sub (hsol.deriv_x r hr0 1)).mono fun _ hs ↦ hτ.trans hs.1⟩
        rw [← neg_sub (opinionDrift φ (w r) (x r) 1), opinionDrift_two_diff]
        nlinarith [mul_nonneg (add_nonneg (div_nonneg (hwt.nonneg 0 1) (hwt.inDegree_pos 0).le)
            (div_nonneg (hwt.nonneg 1 0) (hwt.inDegree_pos 1).le))
          (hφ.nonneg (abs_sub_mem_Icc_two (hsol.valid_x r hr0) 0 1))]) t ⟨ht, le_rfl⟩ ()
  have hgap_le_D : ∀ t ≥ τ, x t 1 - x t 0 ≤ D := fun t ht ↦ by
    have hm := le_minOpinion_iff.mpr (Fin.forall_fin_two.mpr ⟨le_rfl, hord_τ⟩)
    have hM := maxOpinion_le_iff.mpr (Fin.forall_fin_two.mpr ⟨hord_τ, le_rfl⟩)
    have hD_τ := (opinionDiameter_eq_sub x τ).trans_le (sub_le_sub hM hm)
    linarith [antitoneOn_opinionDiameter hφ hsol hτ (hτ.trans ht) ht,
      le_trans (le_abs_self _) (abs_sub_le_opinionDiameter x t 1 0)]
  intro t ht; refine ⟨sub_nonneg.mpr (hord t ht), ?_⟩
  let z : ℝ → ℝ := fun s ↦ (x s 1 - x s 0) * Real.exp ((ω₀ * c₀) * (s - τ))
  have hz_le := sub_le_mul_of_hasDerivWithinAt_Ici (g := z)
    (g' := fun s ↦ ((opinionDrift φ (w s) (x s) 1 - opinionDrift φ (w s) (x s) 0) +
      (ω₀ * c₀) * (x s 1 - x s 0)) * Real.exp ((ω₀ * c₀) * (s - τ))) (C := 0) hτ ht
    ((((hsol.cont_x 1).sub (hsol.cont_x 0)).mono fun _ (hs : _ ∈ Icc τ t) ↦ hτ.trans hs.1).mul
      (Continuous.continuousOn (by fun_prop)))
    (fun s hs ↦ (((hsol.deriv_x s (hτ.trans hs.1.le) 1).sub
      (hsol.deriv_x s (hτ.trans hs.1.le) 0)).mul
        (hasDerivAt_exp_mul_sub (ω₀ * c₀) τ s).hasDerivWithinAt).congr_deriv (by dsimp; ring))
    (fun s hs ↦ by
      have hz_nn : 0 ≤ x s 1 - x s 0 := sub_nonneg.mpr (hord s hs.1.le)
      have hdist : |x s 1 - x s 0| ∈ Icc (0 : ℝ) D :=
        (abs_of_nonneg hz_nn).symm ▸ ⟨hz_nn, hgap_le_D s hs.1.le⟩
      have hprod := mul_le_mul (hω_lb s hs.1.le) (hc_lb _ hdist) hc_pos.le
        (hω_pos.le.trans (hω_lb s hs.1.le))
      rw [opinionDrift_two_diff]; exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (Real.exp_pos _).le)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simp only [z, sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul] at hz_le; linarith

/-- General scalar Grönwall decay bound for `α₀ > 0` and `μ ≥ 0`: if `z` is continuous on
`[τ, ∞)` with one-sided bounds `z'(s) ≤ -α₀ z(s) + B exp(-μ(s - τ)) + η` (for `z(s) ≥ 0`)
and `z'(s) ≥ -α₀ z(s) - B exp(-μ(s - τ)) - η` (for `z(s) ≤ 0`), then
`|z(t)| ≤ |z(τ)| exp(-α₀(t - τ)) + (2B / α₀) exp(-min(α₀ / 2, μ)(t - τ)) + η / α₀`. -/
theorem scalar_track_exp_bound {z : ℝ → ℝ} {τ α₀ μ B η : ℝ}
    (hα : 0 < α₀) (hμ₀ : 0 ≤ μ) (hB : 0 ≤ B) (hη : 0 ≤ η) (hz_cont : ContinuousOn z (Ici τ))
    (hz_deriv : ∀ s > τ, ∃ dz : ℝ, HasDerivWithinAt z dz (Ioi τ) s ∧
      (0 ≤ z s → dz ≤ -α₀ * z s + B * Real.exp (-μ * (s - τ)) + η) ∧
      (z s ≤ 0 → -α₀ * z s - (B * Real.exp (-μ * (s - τ)) + η) ≤ dz)) :
    ∀ t ≥ τ, |z t| ≤ |z τ| * Real.exp (-α₀ * (t - τ)) +
        (2 * B / α₀) * Real.exp (-min (α₀ / 2) μ * (t - τ)) + η / α₀ := by
  let γ := min (α₀ / 2) μ; have hγ₀ : 0 ≤ γ := le_min (by positivity) hμ₀
  have hγα : γ < α₀ := (min_le_left _ _).trans_lt (half_lt_self hα)
  have hdiff_pos : 0 < α₀ - γ := sub_pos.mpr hγα
  let u : ℝ → ℝ := fun s ↦ |z τ| * Real.exp (-α₀ * (s - τ)) +
    (B / (α₀ - γ)) * (Real.exp (-γ * (s - τ)) - Real.exp (-α₀ * (s - τ))) +
    (η / α₀) * (1 - Real.exp (-α₀ * (s - τ)))
  have hu_d : ∀ s, HasDerivAt u (-α₀ * u s + B * Real.exp (-γ * (s - τ)) + η) s := fun s ↦ by
    have he1 := hasDerivAt_exp_mul_sub (-α₀) τ s; have he2 := hasDerivAt_exp_mul_sub (-γ) τ s
    refine (((he1.const_mul |z τ|).add ((he2.sub he1).const_mul (B / (α₀ - γ)))).add
      ((he1.const_sub 1).const_mul (η / α₀))).congr_deriv ?_
    dsimp only [u]; field_simp [hα.ne', hdiff_pos.ne']; ring
  have hu_nn : ∀ s ≥ τ, 0 ≤ u s := fun s hs ↦ add_nonneg (add_nonneg (by positivity) (mul_nonneg
      (div_nonneg hB hdiff_pos.le) (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (by nlinarith [hγα, sub_nonneg.mpr hs])))))
    (mul_nonneg (div_nonneg hη hα.le) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))))
  intro t ht
  have hbar : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * z t - u t ≤ 0 := fun σ hσ ↦
    finite_barrier_le_zero (ι := Unit) (δ := 1) zero_lt_one (g := fun _ s ↦ σ * z s - u s)
      (t₁ := τ) (T := t) (fun _ ↦ (continuousOn_const.mul
        (hz_cont.mono Icc_subset_Ici_self)).sub (Continuous.continuousOn (by fun_prop)))
      (fun _ ↦ by rw [show u τ = |z τ| by simp [u]]; rcases hσ with rfl | rfl <;>
        simp [le_abs_self, neg_le_abs])
      (fun s hs _ _ _ _ ↦ by
        obtain ⟨dz, hdz, hdz_ub, hdz_lb⟩ := hz_deriv s hs.1
        have hu_s := hu_nn s hs.1.le
        have hBe : B * Real.exp (-μ * (s - τ)) ≤ B * Real.exp (-γ * (s - τ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith [min_le_right (α₀ / 2) μ, sub_nonneg.mpr hs.1.le])) hB
        refine ⟨σ * dz - (-α₀ * u s + B * Real.exp (-γ * (s - τ)) + η), ?_,
          (((hdz.hasDerivAt (Ioi_mem_nhds hs.1)).const_mul σ).sub (hu_d s)).hasDerivWithinAt⟩
        rcases hσ with rfl | rfl <;>
          [have := hdz_ub (by linarith); have := hdz_lb (by linarith)] <;> nlinarith)
      t ⟨ht, le_rfl⟩ ()
  have hcoeff : B / (α₀ - γ) ≤ 2 * B / α₀ := by
    rw [div_le_div_iff₀ hdiff_pos hα]; nlinarith [min_le_left (α₀ / 2) μ]
  have h2 := (mul_le_mul_of_nonneg_left (sub_le_self (Real.exp (-γ * (t - τ)))
    (Real.exp_pos (-α₀ * (t - τ))).le) (div_nonneg hB hdiff_pos.le)).trans
    (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
  have h3 := mul_le_of_le_one_right (div_nonneg hη hα.le)
    (sub_le_self 1 (Real.exp_pos (-α₀ * (t - τ))).le)
  have hup := hbar 1 (Or.inl rfl); have hlo := hbar (-1) (Or.inr rfl)
  dsimp only [u] at hup hlo; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Target-tracking bound for agent `i` coupled to `k`: if `w_{ik}(s) ≥ w_min > 0`,
`φ(|x_k(s) - x_i(s)|) ≥ c₀ > 0`, other `w_{im}(s)` (`m ≠ i, k`) satisfy
`w_{im}(s) ≤ B_w exp(-μ(s - τ)) + δ`, and `|x_k(s) - c| ≤ B_k exp(-μ(s - τ)) + ε_k` for
`s ≥ τ`, then with `α₀ = w_min * c₀ / N` we obtain an explicit bound on `|x_i(t) - c|`. -/
theorem agent_track_node_exp_bound {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hsol : IsControlledODESolution φ f u x w)
    {τ w_min c₀ μ B_w δ B_k ε_k c : ℝ} (hτ : 0 ≤ τ) (hw_pos : 0 < w_min) (hc_pos : 0 < c₀)
    (hμ : 0 ≤ μ) (hBw : 0 ≤ B_w) (hδ : 0 ≤ δ) (hBk : 0 ≤ B_k) (hεk : 0 ≤ ε_k)
    {i k : Fin N} (hw_ik : ∀ s ≥ τ, w_min ≤ w s i k) (hphi_ik : ∀ s ≥ τ, c₀ ≤ φ |x s k - x s i|)
    (hw_other : ∀ s ≥ τ, ∀ m : Fin N, m ≠ i → m ≠ k →
      w s i m ≤ B_w * Real.exp (-μ * (s - τ)) + δ)
    (hx_k : ∀ s ≥ τ, |x s k - c| ≤ B_k * Real.exp (-μ * (s - τ)) + ε_k) :
    ∀ t ≥ τ,
      let α₀ := w_min * c₀ / N
      |x t i - c| ≤ |x τ i - c| * Real.exp (-α₀ * (t - τ)) +
        (2 * (B_k + 2 * N * B_w) / α₀) * Real.exp (-min (α₀ / 2) μ * (t - τ)) +
        (ε_k + 2 * N * δ) / α₀ := by
  intro t ht α₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  have hα_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  have hα1 : α₀ ≤ 1 := by
    have h1 := mul_le_mul ((hw_ik τ le_rfl).trans ((hsol.valid_w τ hτ).le_one i k))
      ((hphi_ik τ le_rfl).trans (hφ.le_one (abs_sub_mem_Icc_two (hsol.valid_x τ hτ) i k)))
      hc_pos.le zero_le_one
    dsimp only [α₀]; rw [div_le_iff₀ hN_pos]
    nlinarith [(Nat.one_le_cast.mpr (Fin.pos i) : (1 : ℝ) ≤ N)]
  by_cases hik : i = k
  · subst hik
    have h1 : B_k ≤ 2 * (B_k + 2 * N * B_w) / α₀ := (le_div_iff₀ hα_pos).mpr (by nlinarith)
    have h2 : ε_k ≤ (ε_k + 2 * N * δ) / α₀ := (le_div_iff₀ hα_pos).mpr (by nlinarith)
    have hexp : -μ * (t - τ) ≤ -min (α₀ / 2) μ * (t - τ) := by
      nlinarith [min_le_right (α₀ / 2) μ, sub_nonneg.mpr ht]
    have h3 := mul_le_mul h1 (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
    linarith [hx_k t ht, show 0 ≤ |x τ i - c| * Real.exp (-α₀ * (t - τ)) by positivity]
  · refine scalar_track_exp_bound (z := fun s ↦ x s i - c) hα_pos hμ (by positivity)
      (by positivity) (((hsol.cont_x i).mono fun _ (hs : _ ∈ Ici τ) ↦ hτ.trans hs).sub
        continuousOn_const) (fun s hs ↦ ?_) t ht
    have hs0 : 0 ≤ s := hτ.trans hs.le; have hwt := hsol.valid_w s hs0
    let a := w s i k * φ |x s k - x s i| / inDegree (w s) i
    let rest := (Finset.univ.erase i).erase k
    let R := (1 / inDegree (w s) i) * ∑ j ∈ rest, w s i j * φ |x s j - x s i| * (x s j - x s i)
    have hsplit : opinionDrift φ (w s) (x s) i = -a * (x s i - c) + a * (x s k - c) + R := by
      rw [opinionDrift_eq_sum_erase, ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)]
      dsimp only [a, R, rest]; ring
    have ha_lb : α₀ ≤ a := by
      dsimp only [α₀, a]; rw [div_le_div_iff₀ hN_pos (hwt.inDegree_pos i)]
      exact mul_le_mul (mul_le_mul (hw_ik s hs.le) (hphi_ik s hs.le) hc_pos.le (hwt.nonneg i k))
        (hwt.inDegree_le_card i) (hwt.inDegree_pos i).le
        (mul_nonneg (hwt.nonneg i k) (hc_pos.le.trans (hphi_ik s hs.le)))
    have ha_ub : a ≤ 1 := by
      have hwk : w s i k ≤ inDegree (w s) i := inDegree_apply (w s) i ▸
        Finset.single_le_sum (fun j _ ↦ hwt.nonneg i j) (Finset.mem_univ k)
      have hdist := abs_sub_mem_Icc_two (hsol.valid_x s hs0) i k
      dsimp only [a]; rw [div_le_one (hwt.inDegree_pos i)]
      nlinarith [hwt.nonneg i k, hφ.nonneg hdist, hφ.le_one hdist]
    have hR_abs : |R| ≤ 2 * N * (B_w * Real.exp (-μ * (s - τ)) + δ) := by
      refine (abs_inv_inDegree_mul_sum_le hwt i rest _
        (B := fun _ ↦ 2 * (B_w * Real.exp (-μ * (s - τ)) + δ)) fun j hj ↦ ?_).trans ?_
      · have hdist := abs_sub_mem_Icc_two (hsol.valid_x s hs0) i j
        rw [abs_mul, abs_mul, abs_of_nonneg (hwt.nonneg i j), abs_of_nonneg (hφ.nonneg hdist)]
        exact (mul_le_mul ((mul_le_of_le_one_right (hwt.nonneg i j) (hφ.le_one hdist)).trans
          (hw_other s hs.le j (Finset.ne_of_mem_erase (Finset.mem_erase.mp hj).2)
            (Finset.ne_of_mem_erase hj))) hdist.2 (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      · rw [Finset.sum_const, nsmul_eq_mul]; nlinarith [show (rest.card : ℝ) ≤ N from
          Nat.cast_le.mpr ((Finset.card_le_univ rest).trans_eq (Fintype.card_fin N)),
          show 0 ≤ B_w * Real.exp (-μ * (s - τ)) + δ by positivity]
    have hpert : |a * (x s k - c) + R| ≤
        (B_k + 2 * N * B_w) * Real.exp (-μ * (s - τ)) + (ε_k + 2 * N * δ) := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg (hα_pos.le.trans ha_lb)]
      linarith [mul_le_mul ha_ub (hx_k s hs.le) (abs_nonneg _) zero_le_one]
    refine ⟨opinionDrift φ (w s) (x s) i, by simpa using
        ((hsol.deriv_x s hs0 i).mono fun _ (hr : _ ∈ Ioi τ) ↦ hτ.trans hr.le).sub_const c,
      fun hz_nn ↦ ?_, fun hz_np ↦ ?_⟩ <;> rw [hsplit]
    · linarith [(abs_le.mp hpert).2, show -a * (x s i - c) ≤ -α₀ * (x s i - c) by nlinarith]
    · linarith [(abs_le.mp hpert).1, show -α₀ * (x s i - c) ≤ -a * (x s i - c) by nlinarith]

end Papers.arxiv_2404_09849
