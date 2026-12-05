module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing, Hyers--Ulam stability and hyperbolicity for nonautonomous linear delay
   differential equations", arXiv:2401.10764, https://arxiv.org/abs/2401.10764, DOI:
   https://doi.org/10.1142/s0219199724500123. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10764.PerronAndSplitting

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Dichotomy Estimates and Uniform Projection Bounds (`arXiv:2401.10764`, Section 3)

This module formalizes Claims `C`, `exp est stable`, `C-U`, `exp est unstable`, and
`Claim: projectionsbounded` (`[MRS, Lemma 4.2]`) from Section 3 of Backes, Dragičević, and Pituk
(`arXiv:2401.10764`), together with the combined forward and backward operator-norm exponential
estimates `exists_dichotomyProj_exp_estimates` for the splitting projections `dichotomyProj`.

All proofs rely strictly on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2401_10764

section CubicRampAndHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def cubicRamp (s τ : ℝ) : ℝ :=
  if τ ≤ s then 0
  else if τ ≤ s + 1 then 3 * (τ - s) ^ 2 - 2 * (τ - s) ^ 3
  else 1

private noncomputable def cubicRampDeriv (s τ : ℝ) : ℝ :=
  if s ≤ τ ∧ τ ≤ s + 1 then 6 * (τ - s) * (s + 1 - τ) else 0

private lemma cubicRamp_of_le (s : ℝ) {τ : ℝ} (hτ : τ ≤ s) : cubicRamp s τ = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hτ h

private lemma cubicRamp_of_ge (s : ℝ) {τ : ℝ} (hτ : s + 1 ≤ τ) : cubicRamp s τ = 1 := by
  rw [cubicRamp, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
  split_ifs with h1
  · rw [le_antisymm h1 hτ]; norm_num
  · rfl

private lemma cubicRamp_eq_poly (s : ℝ) {τ : ℝ} (hs : s ≤ τ) (h1 : τ ≤ s + 1) :
    cubicRamp s τ = 3 * (τ - s) ^ 2 - 2 * (τ - s) ^ 3 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [cubicRamp_of_le _ le_rfl]; norm_num
  · simp [cubicRamp, not_le.mpr hlt, h1]

private lemma cubicRamp_nonneg (s τ : ℝ) : 0 ≤ cubicRamp s τ := by
  rw [cubicRamp]; split_ifs with h1 h2
  · exact le_rfl
  · nlinarith [sq_nonneg (τ - s), (by linarith : 0 ≤ τ - s), (by linarith : 0 ≤ s + 1 - τ)]
  · exact zero_le_one

private lemma cubicRamp_le_one (s τ : ℝ) : cubicRamp s τ ≤ 1 := by
  rw [cubicRamp]; split_ifs with h1 h2
  · exact zero_le_one
  · have hfac : 1 - (3 * (τ - s) ^ 2 - 2 * (τ - s) ^ 3) =
        (s + 1 - τ) ^ 2 * (1 + 2 * (τ - s)) := by ring
    linarith [mul_nonneg (sq_nonneg (s + 1 - τ)) (by linarith : 0 ≤ 1 + 2 * (τ - s))]
  · exact le_rfl

private lemma cubicRampDeriv_of_le (s : ℝ) {τ : ℝ} (hτ : τ ≤ s) : cubicRampDeriv s τ = 0 := by
  rw [cubicRampDeriv]; split_ifs with h
  · rw [le_antisymm hτ h.1]; norm_num
  · rfl

private lemma cubicRampDeriv_of_ge (s : ℝ) {τ : ℝ} (hτ : s + 1 ≤ τ) :
    cubicRampDeriv s τ = 0 := by
  rw [cubicRampDeriv]; split_ifs with h
  · rw [le_antisymm h.2 hτ]; norm_num
  · rfl

private lemma abs_cubicRampDeriv_le_two (s τ : ℝ) : |cubicRampDeriv s τ| ≤ 2 := by
  rw [cubicRampDeriv]; split_ifs with h
  · rw [abs_of_nonneg (by nlinarith [h.1, h.2])]
    nlinarith [sq_nonneg (τ - s - 1 / 2), h.1, h.2]
  · simp

private lemma continuous_of_Iic_Ici {X : Type*} [TopologicalSpace X] {f : ℝ → X} {a : ℝ}
    (h1 : ContinuousOn f (Set.Iic a)) (h2 : ContinuousOn f (Set.Ici a)) : Continuous f := by
  have huniv := h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  rw [Set.Iic_union_Ici] at huniv; exact continuousOn_univ.mp huniv

private lemma continuous_of_Iic_Icc_Ici {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    {a b : ℝ} (h1 : ContinuousOn f (Set.Iic a)) (h2 : ContinuousOn f (Set.Icc a b))
    (h3 : ContinuousOn f (Set.Ici b)) : Continuous f := by
  have huniv : (Set.Iic a ∪ Set.Icc a b) ∪ Set.Ici b = Set.univ := Set.eq_univ_iff_forall.mpr
    fun τ ↦ by rcases le_total τ a with h | h <;> [exact Or.inl (Or.inl h);
      rcases le_total τ b with h' | h' <;> [exact Or.inl (Or.inr ⟨h, h'⟩); exact Or.inr h']]
  exact continuousOn_univ.mp (huniv ▸ ((h1.union_of_isClosed h2 isClosed_Iic
    isClosed_Icc).union_of_isClosed h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici))

private lemma continuous_cubicRampDeriv (s : ℝ) : Continuous (cubicRampDeriv s) :=
  continuous_of_Iic_Icc_Ici
    (continuous_zero.continuousOn.congr fun τ hτ ↦ cubicRampDeriv_of_le s hτ)
    ((by fun_prop : Continuous (fun τ ↦ 6 * (τ - s) * (s + 1 - τ))).continuousOn.congr
      fun τ hτ ↦ by simp [cubicRampDeriv, hτ.1, hτ.2])
    (continuous_zero.continuousOn.congr fun τ hτ ↦ cubicRampDeriv_of_ge s hτ)

private lemma hasDerivAt_cubicRamp (s τ : ℝ) :
    HasDerivAt (cubicRamp s) (cubicRampDeriv s τ) τ := by
  let q : ℝ → ℝ := fun ξ ↦ 3 * (ξ - s) ^ 2 - 2 * (ξ - s) ^ 3
  let dq : ℝ → ℝ := fun ξ ↦ 6 * (ξ - s) * (s + 1 - ξ)
  have hq : ∀ u, HasDerivAt q (dq u) u := fun u ↦ by
    have hd1 : HasDerivAt (fun ξ ↦ ξ - s) 1 u := (hasDerivAt_id u).sub_const s
    convert ((hd1.pow 2).const_mul 3).sub ((hd1.pow 3).const_mul 2) using 1
    norm_num; ring
  rcases lt_trichotomy τ s with hlt | hteq | hgt
  · rw [cubicRampDeriv_of_le s hlt.le]
    exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt) fun ξ hξ ↦ cubicRamp_of_le s hξ.le)
  · rw [hteq]
    have hleft : HasDerivWithinAt (cubicRamp s) 0 (Set.Iic s) s :=
      (hasDerivWithinAt_const s (Set.Iic s) (0 : ℝ)).congr
        (fun ξ hξ ↦ cubicRamp_of_le s hξ) (cubicRamp_of_le s le_rfl)
    have hright : HasDerivWithinAt (cubicRamp s) 0 (Set.Ici s) s :=
      (by simpa [dq] using (hq s).hasDerivWithinAt : HasDerivWithinAt q 0 (Set.Ici s) s)
        |>.congr_of_eventuallyEq (eventually_of_mem
          (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Iio (s + 1),
            Iio_mem_nhds (by linarith), fun ξ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩ :
              Set.Icc s (s + 1) ∈ 𝓝[Set.Ici s] s)
          fun ξ hξ ↦ cubicRamp_eq_poly s hξ.1 hξ.2) (cubicRamp_eq_poly s le_rfl (by linarith))
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [cubicRampDeriv_of_le s le_rfl] using hunion
  · rcases lt_trichotomy τ (s + 1) with hlt1 | hteq1 | hgt1
    · rw [show cubicRampDeriv s τ = dq τ by simp [dq, cubicRampDeriv, hgt.le, hlt1.le]]
      exact (hq τ).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt hlt1)
        fun ξ hξ ↦ cubicRamp_eq_poly s hξ.1.le hξ.2.le)
    · rw [hteq1]
      have hleft : HasDerivWithinAt (cubicRamp s) 0 (Set.Iic (s + 1)) (s + 1) :=
        (by simpa [dq] using (hq (s + 1)).hasDerivWithinAt :
            HasDerivWithinAt q 0 (Set.Iic (s + 1)) (s + 1)).congr_of_eventuallyEq
          (eventually_of_mem (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Ioi s,
            Ioi_mem_nhds (by linarith), fun ξ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩ :
              Set.Icc s (s + 1) ∈ 𝓝[Set.Iic (s + 1)] (s + 1))
            fun ξ hξ ↦ cubicRamp_eq_poly s hξ.1 hξ.2) (cubicRamp_eq_poly s (by linarith) le_rfl)
      have hright : HasDerivWithinAt (cubicRamp s) 0 (Set.Ici (s + 1)) (s + 1) :=
        (hasDerivWithinAt_const (s + 1) (Set.Ici (s + 1)) (1 : ℝ)).congr
          (fun ξ hξ ↦ cubicRamp_of_ge s hξ) (cubicRamp_of_ge s le_rfl)
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [cubicRampDeriv_of_ge s le_rfl] using hunion
    · rw [cubicRampDeriv_of_ge s hgt1.le]
      exact (hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hgt1) fun ξ hξ ↦ cubicRamp_of_ge s hξ.le)

private lemma continuous_cubicRamp (s : ℝ) : Continuous (cubicRamp s) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_cubicRamp s τ).continuousAt

private lemma integral_eq_zero_of_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ τ ∈ Set.uIcc a b, f τ = 0) : ∫ τ in a..b, f τ = 0 := by
  rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ ↦ (0 : ℝ)) hf,
    intervalIntegral.integral_zero]

private lemma integral_sub_eq_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    (∫ τ in a..c, f τ) - (∫ τ in a..b, f τ) = ∫ τ in b..c, f τ := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)
  linarith

private abbrev PerronPropOn (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E)
    (U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)) (A : ℝ) : Prop :=
  ∀ (z : ℝ → E) (M_z : ℝ), ContinuousOn z (Set.Ici 0) → (∀ t ≥ 0, ‖z t‖ ≤ M_z) →
    (∃ x : ℝ → E, ODE.IsNonhomDelaySolOn r L z 0 x ∧ ODE.historySlice r x 0 ∈ U₀ ∧
      ∀ t ≥ -r, ‖x t‖ ≤ A * M_z) ∧
    (∀ x₁ x₂ : ℝ → E,
      ODE.IsNonhomDelaySolOn r L z 0 x₁ → ODE.historySlice r x₁ 0 ∈ U₀ →
      (∃ K₁ : ℝ, ∀ t ≥ -r, ‖x₁ t‖ ≤ K₁) →
      ODE.IsNonhomDelaySolOn r L z 0 x₂ → ODE.historySlice r x₂ 0 ∈ U₀ →
      (∃ K₂ : ℝ, ∀ t ≥ -r, ‖x₂ t‖ ≤ K₂) → EqOn x₁ x₂ (Set.Ici (-r)))

private lemma norm_le_of_isNonhomDelaySolOn_mem_compl {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)} {A : ℝ}
    (hperron : PerronPropOn r L U₀ A)
    {z x : ℝ → E} {M_z : ℝ} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hz_bdd : ∀ t ≥ 0, ‖z t‖ ≤ M_z) (hx_sol : ODE.IsNonhomDelaySolOn r L z 0 x)
    (hx_init : ODE.historySlice r x 0 ∈ U₀) (hx_bdd : ∃ K : ℝ, ∀ t ≥ -r, ‖x t‖ ≤ K) :
    ∀ t ≥ -r, ‖x t‖ ≤ A * M_z := by
  obtain ⟨⟨x', hx'_sol, hx'_init, hx'_bdd⟩, huniq⟩ := hperron z M_z hz_cont hz_bdd
  have heq := huniq x x' hx_sol hx_init hx_bdd hx'_sol hx'_init ⟨A * M_z, hx'_bdd⟩
  intro t ht
  rw [heq ht]
  exact hx'_bdd t ht

private lemma cutoff_forcing_mid_le {r s τ M K a : ℝ} (hr : 0 ≤ r) (hτs : s ≤ τ)
    (hM0 : 0 ≤ M) (hK_pos : 0 < K)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hLτ : ‖L τ‖ ≤ M)
    {u x : ℝ → E} (hu_cont : ContinuousOn u (Set.Ici (s - r)))
    (hx_cont : ContinuousOn x (Set.Ici (s - r)))
    (hx_le_u : ∀ ξ ≥ s - r, ‖x ξ‖ ≤ ‖u ξ‖)
    {c ψ normφ : ℝ} (hc_bd : |c| ≤ 2) (hc_hi : s + 1 ≤ τ → c = 0)
    (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1)
    (hu_bd_mid : ‖ODE.historySlice r u τ‖ ≤ K * Real.exp (a * (r + 1)) * normφ)
    (hu_bd_1 : τ ≤ s + 1 → ‖ODE.historySlice r u τ‖ ≤ K * Real.exp a * normφ) :
    ‖c • u τ + ψ • L τ (ODE.historySlice r u τ) - L τ (ODE.historySlice r x τ)‖ ≤
      (2 * K * Real.exp a + 2 * M * K * Real.exp (a * (r + 1))) * normφ := by
  have hnormφ : 0 ≤ normφ := by
    have hke : 0 < K * Real.exp (a * (r + 1)) := by positivity
    nlinarith [norm_nonneg (ODE.historySlice r u τ), hu_bd_mid]
  have hu_icc : ContinuousOn u (Set.Icc (τ - r) τ) :=
    hu_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))
  have hx_icc : ContinuousOn x (Set.Icc (τ - r) τ) :=
    hx_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))
  have hx_slice_le : ‖ODE.historySlice r x τ‖ ≤ ‖ODE.historySlice r u τ‖ :=
    ODE.norm_historySlice_le (norm_nonneg _) hx_icc fun ξ hξ ↦
      (hx_le_u ξ (by linarith [hξ.1])).trans (ODE.norm_mem_Icc_le_norm_historySlice hu_icc hξ)
  have hterm1 : ‖c • u τ‖ ≤ 2 * K * Real.exp a * normφ := by
    rcases le_or_gt (s + 1) τ with hge1 | hlt1
    · rw [hc_hi hge1, zero_smul, norm_zero]; positivity
    · have hslice_u : ‖u τ‖ ≤ ‖ODE.historySlice r u τ‖ :=
        ODE.norm_eval_le_norm_historySlice hr hu_icc
      rw [norm_smul, Real.norm_eq_abs]
      calc |c| * ‖u τ‖ ≤ 2 * ‖u τ‖ := mul_le_mul_of_nonneg_right hc_bd (norm_nonneg _)
        _ ≤ 2 * (K * Real.exp a * normφ) :=
            mul_le_mul_of_nonneg_left (hslice_u.trans (hu_bd_1 hlt1.le)) zero_le_two
        _ = 2 * K * Real.exp a * normφ := by ring
  have hterm2 : ‖ψ • L τ (ODE.historySlice r u τ)‖ ≤
      M * K * Real.exp (a * (r + 1)) * normφ := by
    rw [norm_smul, Real.norm_of_nonneg hψ0]
    calc ψ * ‖L τ (ODE.historySlice r u τ)‖
        ≤ 1 * (‖L τ‖ * ‖ODE.historySlice r u τ‖) :=
          mul_le_mul hψ1 ((L τ).le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ M * (K * Real.exp (a * (r + 1)) * normφ) := by
          rw [one_mul]; exact mul_le_mul hLτ hu_bd_mid (norm_nonneg _) hM0
      _ = M * K * Real.exp (a * (r + 1)) * normφ := by ring
  have hterm3 : ‖L τ (ODE.historySlice r x τ)‖ ≤ M * K * Real.exp (a * (r + 1)) * normφ :=
    (((L τ).le_opNorm _).trans (mul_le_mul hLτ hx_slice_le (norm_nonneg _) hM0)).trans
      ((mul_le_mul_of_nonneg_left hu_bd_mid hM0).trans_eq (by ring))
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq (by ring)))

private lemma isNonhomDelaySolOn_cutoff_mul_homDelaySol {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    {φ φ' : ℝ → ℝ} (hφ_deriv : ∀ τ, HasDerivAt φ (φ' τ) τ)
    (hφ_cont' : Continuous φ') (hφ_zero : ∀ τ ≤ s, φ τ = 0) (hφ'_zero : φ' s = 0)
    {u : ℝ → E} (hu_sol : ODE.IsHomDelaySolOn r L s u) :
    let x : ℝ → E := fun τ ↦ if s - r ≤ τ then φ τ • u τ else 0
    let z : ℝ → E := fun τ ↦ if s ≤ τ then
      φ' τ • u τ + φ τ • L τ (ODE.historySlice r u τ) - L τ (ODE.historySlice r x τ) else 0
    Continuous x ∧ Continuous z ∧ ODE.historySlice r x 0 = 0 ∧
      ODE.IsNonhomDelaySolOn r L z 0 x := by
  intro x z
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hφ_deriv τ).continuousAt
  have hu_s : ContinuousOn u (Set.Ici s) :=
    hu_sol.1.mono (Set.Ici_subset_Ici.mpr (by linarith [hr] : s - r ≤ s))
  have hx_le : ∀ τ ≤ s, x τ = 0 := fun τ hτ ↦ by
    dsimp [x]; split_ifs with h
    · rw [hφ_zero τ hτ, zero_smul]
    · rfl
  have hx_cont : Continuous x := continuous_of_Iic_Ici
    (continuous_zero.continuousOn.congr fun τ hτ ↦ hx_le τ hτ)
    ((hφ_cont.continuousOn.smul hu_s).congr fun τ hτ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [Set.mem_Ici.mp hτ, hr]) h)
  have hx_slice_le : ∀ τ ≤ s, ODE.historySlice r x τ = 0 := fun τ hτ ↦ by
    rw [← ODE.historySlice_zero r τ]
    exact ODE.historySlice_congr fun ξ hξ ↦ hx_le ξ (le_trans hξ.2 hτ)
  have hz_at_s : z s = 0 := by
    simp only [z, le_rfl, ite_true, hφ'_zero, zero_smul, hφ_zero s le_rfl, zero_add,
      hx_slice_le s le_rfl, map_zero, sub_self]
  have hz_le : ∀ τ ≤ s, z τ = 0 := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ with rfl | hlt
    · exact hz_at_s
    · simp [z, not_le.mpr hlt]
  have hz_cont : Continuous z := by
    have hLs : ContinuousOn L (Set.Ici s) := hL.mono (Set.Ici_subset_Ici.mpr hs)
    exact continuous_of_Iic_Ici (continuous_zero.continuousOn.congr fun τ hτ ↦ hz_le τ hτ)
      ((((hφ_cont'.continuousOn.smul hu_s).add (hφ_cont.continuousOn.smul
          (hLs.clm_apply (ODE.historySlice_continuousOn hu_sol.1 le_rfl)))).sub
        (hLs.clm_apply (ODE.historySlice_continuous r hx_cont).continuousOn)).congr
        fun τ hτ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ h)
  have hx_sol : ODE.IsNonhomDelaySolOn r L z 0 x := by
    refine ⟨hx_cont.continuousOn, fun t ht ↦ ?_⟩
    rcases lt_trichotomy t s with hlt | rfl | hgt
    · rw [show L t (ODE.historySlice r x t) + z t = 0 by
        rw [hx_slice_le t hlt.le, map_zero, hz_le t hlt.le, add_zero]]
      exact ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hlt) fun τ hτ ↦ hx_le τ hτ.le)).hasDerivWithinAt
    · rw [show L t (ODE.historySlice r x t) + z t = 0 by
        rw [hx_slice_le t le_rfl, map_zero, hz_at_s, add_zero]]
      have hright : HasDerivWithinAt x (0 : E) (Set.Ici t) t := by
        have hsmul : HasDerivWithinAt (fun τ ↦ φ τ • u τ)
            (φ' t • u t + φ t • L t (ODE.historySlice r u t)) (Set.Ici t) t := by
          rw [add_comm]
          exact (hφ_deriv t).hasDerivWithinAt.fun_smul (hu_sol.hasDerivWithinAt le_rfl)
        simpa [hφ'_zero, hφ_zero t le_rfl] using hsmul.congr
          (fun τ hτ ↦ by
            dsimp [x]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [Set.mem_Ici.mp hτ, hr]) h)
          (by dsimp [x]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hr]) h)
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact hright
      · have hunion := ((hasDerivWithinAt_const t (Set.Iic t) (0 : E)).congr
          (fun τ hτ ↦ hx_le τ hτ) (hx_le t le_rfl)).union hright
        rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        exact hunion.hasDerivWithinAt
    · have heq_rhs : L t (ODE.historySlice r x t) + z t =
          φ' t • u t + φ t • L t (ODE.historySlice r u t) := by
        simp only [z, hgt.le, ite_true]; abel
      rw [heq_rhs]
      have hder : HasDerivAt (fun τ ↦ φ τ • u τ)
          (φ' t • u t + φ t • L t (ODE.historySlice r u t)) t := by
        rw [add_comm]; exact (hφ_deriv t).fun_smul (hu_sol.hasDerivAt hgt)
      exact (hder.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hgt) fun τ hτ ↦ by
        dsimp [x]
        exact ite_eq_left_iff.mpr fun h ↦
          absurd (by linarith [Set.mem_Ioi.mp hτ, hr]) h)).hasDerivWithinAt
  exact ⟨hx_cont, hz_cont, hx_slice_le 0 hs, hx_sol⟩

end CubicRampAndHelpers

section StableEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma homDelaySol_bdd_of_stable {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    {φ : C(Set.Icc (-r) (0 : ℝ), E)} (hφ : φ ∈ stableSubspace r L s) :
    ∃ M_u : ℝ, 0 ≤ M_u ∧ ∀ τ ≥ s - r, ‖ODE.homDelaySol r L s φ τ‖ ≤ M_u := by
  have hLs : ContinuousOn L (Set.Ici s) := hL.mono (Set.Ici_subset_Ici.mpr hs)
  obtain ⟨hu_sol, _⟩ := ODE.homDelaySol_spec hr hLs φ
  obtain ⟨M_S, hM_S⟩ := mem_stableSubspace_iff.mp hφ
  refine ⟨max M_S 0, le_max_right _ _, fun τ hτ ↦ ?_⟩
  let w := max s τ
  have hsw : s ≤ w := le_max_left s τ
  have hmem : τ ∈ Set.Icc (w - r) w := ⟨by
    rcases le_total τ s with h | h
    · dsimp [w]; rw [max_eq_left h]; exact hτ
    · dsimp [w]; rw [max_eq_right h]; linarith, le_max_right s τ⟩
  have hslice_le := ODE.norm_mem_Icc_le_norm_historySlice (hu_sol.1.mono
    (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith [hsw])))) hmem
  rw [← ODE.delayEvolOp_apply hr hsw hLs φ] at hslice_le
  exact hslice_le.trans ((hM_S w hsw).trans (le_max_left _ _))

/-- **Uniform bound on the stable subspaces** (`Claim \ref{C}`): under uniform boundedness of $L$
and shadowing, there exists $Q > 0$ such that $\|T(t, s)\phi\| \le Q \|\phi\|$ for all
$0 \le s \le t$ and $\phi \in \mathcal{S}(s)$. -/
theorem exists_stable_uniform_bound {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L) (hshad : IsShadowable r L)
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀)
    (hU₀ : IsClosed (U₀ : Set C(Set.Icc (-r) (0 : ℝ), E))) :
    ∃ Q : ℝ, 0 < Q ∧
      ∀ ⦃t s : ℝ⦄, 0 ≤ s → s ≤ t → ∀ φ ∈ stableSubspace r L s,
        ‖ODE.delayEvolOp r L t s φ‖ ≤ Q * ‖φ‖ := by
  obtain ⟨M, hM0, hLM⟩ := hUb.exists_nonneg
  obtain ⟨K, a, hK_pos, ha_pos, hT_exp⟩ := ODE.exists_exp_bound_delayEvolOp hr hL hLM
  obtain ⟨A, hA_pos, hperron⟩ :=
    perron_unique_bounded_sol_and_bound_on hr hL hshad hcompl hU₀
  let Q : ℝ := max (K * Real.exp (a * (r + 1)))
    (2 * A * (K * Real.exp a + M * K * Real.exp (a * (r + 1))))
  have hQ_pos : 0 < Q := lt_of_lt_of_le (mul_pos hK_pos (Real.exp_pos _)) (le_max_left _ _)
  refine ⟨Q, hQ_pos, fun {t s} hs hst φ hφ ↦ ?_⟩
  rcases le_total t (s + r + 1) with hle | hge
  · have h1 := (ODE.delayEvolOp r L t s).le_opNorm φ
    have h2 : ‖ODE.delayEvolOp r L t s‖ ≤ K * Real.exp (a * (r + 1)) :=
      (hT_exp hs hst).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ha_pos.le)) hK_pos.le)
    exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) (norm_nonneg φ))
  · have hLs : ContinuousOn L (Set.Ici s) := hL.mono (Set.Ici_subset_Ici.mpr hs)
    let u := ODE.homDelaySol r L s φ
    obtain ⟨hu_sol, _⟩ := ODE.homDelaySol_spec hr hLs φ
    let x : ℝ → E := fun τ ↦ if s - r ≤ τ then cubicRamp s τ • u τ else 0
    let z : ℝ → E := fun τ ↦ if s ≤ τ then
      cubicRampDeriv s τ • u τ + cubicRamp s τ • L τ (ODE.historySlice r u τ) -
        L τ (ODE.historySlice r x τ) else 0
    obtain ⟨hx_cont, hz_cont, hx_init0, hx_sol⟩ :=
      isNonhomDelaySolOn_cutoff_mul_homDelaySol hr hs hL (hasDerivAt_cubicRamp s)
        (continuous_cubicRampDeriv s) (fun τ hτ ↦ cubicRamp_of_le s hτ)
        (cubicRampDeriv_of_le s le_rfl) hu_sol
    have hx_init : ODE.historySlice r x 0 ∈ U₀ := by rw [hx_init0]; exact U₀.zero_mem
    obtain ⟨M_u, hM_u0, hu_bdd⟩ := homDelaySol_bdd_of_stable hr hs hL hφ
    have hx_le_u : ∀ ξ ≥ s - r, ‖x ξ‖ ≤ ‖u ξ‖ := fun ξ hξ ↦ by
      dsimp [x]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hξ h, norm_smul,
        Real.norm_of_nonneg (cubicRamp_nonneg s ξ)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cubicRamp_le_one s ξ)
    have hx_bdd : ∃ K_x : ℝ, ∀ τ ≥ -r, ‖x τ‖ ≤ K_x := ⟨M_u, fun τ _ ↦ by
      by_cases h : s - r ≤ τ
      · exact (hx_le_u τ h).trans (hu_bdd τ h)
      · simp only [x, ite_eq_right_iff.mpr fun h' ↦ absurd h' h, norm_zero]; exact hM_u0⟩
    let M_z : ℝ := (2 * K * Real.exp a + 2 * M * K * Real.exp (a * (r + 1))) * ‖φ‖
    have hz_bdd : ∀ τ ≥ 0, ‖z τ‖ ≤ M_z := fun τ hτ ↦ by
      have hM_z0 : 0 ≤ M_z := by positivity
      rcases lt_or_ge τ s with hlt | hsτ
      · simp [z, not_le.mpr hlt, hM_z0]
      · rcases le_or_gt (s + r + 1) τ with hlarge | hmid
        · have hx_sl : ODE.historySlice r x τ = ODE.historySlice r u τ :=
            ODE.historySlice_congr fun ξ hξ ↦ by
              dsimp [x]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hξ.1, hlarge]) h,
                cubicRamp_of_ge s (by linarith [hξ.1, hlarge]), one_smul]
          rw [show z τ = 0 by
            dsimp [z]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hsτ h,
              cubicRampDeriv_of_ge s (by linarith), zero_smul, zero_add,
              cubicRamp_of_ge s (by linarith), one_smul, hx_sl, sub_self], norm_zero]
          exact hM_z0
        · simp only [z, hsτ, ite_true]
          have hT_bd : ∀ d : ℝ, τ - s ≤ d →
              ‖ODE.historySlice r u τ‖ ≤ K * Real.exp (a * d) * ‖φ‖ := fun d hd ↦ by
            rw [← ODE.delayEvolOp_apply hr hsτ hLs φ]
            exact ((ODE.delayEvolOp r L τ s).le_opNorm φ).trans (mul_le_mul_of_nonneg_right
              ((hT_exp hs hsτ).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd ha_pos.le)) hK_pos.le))
              (norm_nonneg φ))
          exact cutoff_forcing_mid_le hr hsτ hM0 hK_pos (hLM τ hτ) hu_sol.1
            hx_cont.continuousOn hx_le_u (abs_cubicRampDeriv_le_two s τ)
            (cubicRampDeriv_of_ge s) (cubicRamp_nonneg s τ) (cubicRamp_le_one s τ)
            (hT_bd (r + 1) (by linarith)) fun _ ↦ by
              simpa [mul_one] using hT_bd 1 (by linarith)
    have hx_bound := norm_le_of_isNonhomDelaySolOn_mem_compl hperron hz_cont.continuousOn hz_bdd
      hx_sol hx_init hx_bdd
    have hux_slice : ODE.historySlice r u t = ODE.historySlice r x t :=
      ODE.historySlice_congr fun ξ hξ ↦ by
        dsimp [x]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hξ.1, hge]) h,
          cubicRamp_of_ge s (by linarith [hξ.1, hge]), one_smul]
    rw [ODE.delayEvolOp_apply hr hst hLs φ, hux_slice]
    have hnorm := ODE.norm_historySlice_le (r := r) (t := t)
      (mul_nonneg hA_pos.le (by positivity))
      hx_cont.continuousOn fun ξ hξ ↦ hx_bound ξ (by linarith [hξ.1, hs, hst])
    calc ‖ODE.historySlice r x t‖
        ≤ A * M_z := hnorm
      _ = 2 * A * (K * Real.exp a + M * K * Real.exp (a * (r + 1))) * ‖φ‖ := by
          dsimp [M_z]; ring
      _ ≤ Q * ‖φ‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg φ)

private noncomputable def trapezoidCutoff (a b τ : ℝ) : ℝ :=
  max 0 (min 1 (min (4 * (τ - a)) (4 * (b - τ))))

private lemma continuous_trapezoidCutoff (a b : ℝ) : Continuous (trapezoidCutoff a b) := by
  unfold trapezoidCutoff; fun_prop

private lemma trapezoidCutoff_nonneg (a b τ : ℝ) : 0 ≤ trapezoidCutoff a b τ := le_max_left _ _

private lemma trapezoidCutoff_le_one (a b τ : ℝ) : trapezoidCutoff a b τ ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trapezoidCutoff_of_le (a b : ℝ) {τ : ℝ} (hτ : τ ≤ a) :
    trapezoidCutoff a b τ = 0 := by
  unfold trapezoidCutoff
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith)))

private lemma trapezoidCutoff_of_ge (a b : ℝ) {τ : ℝ} (hτ : b ≤ τ) :
    trapezoidCutoff a b τ = 0 := by
  unfold trapezoidCutoff
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))

private lemma trapezoidCutoff_of_mem {a b τ : ℝ} (ha : a + 1 / 4 ≤ τ) (hb : τ ≤ b - 1 / 4) :
    trapezoidCutoff a b τ = 1 := by
  unfold trapezoidCutoff
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

private lemma stable_step_contraction {r M A Q : ℝ} (hr : 0 ≤ r) (hM0 : 0 ≤ M) (hA : 0 < A)
    (hQ : 0 < Q) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hLM : ∀ t ≥ 0, ‖L t‖ ≤ M) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hQ_bd : ∀ ⦃t s : ℝ⦄, 0 ≤ s → s ≤ t → ∀ φ ∈ stableSubspace r L s,
      ‖ODE.delayEvolOp r L t s φ‖ ≤ Q * ‖φ‖)
    (hperron : PerronPropOn r L U₀ A)
    {s t₀ : ℝ} (hs : 0 ≤ s)
    (ht₀ : s + (Real.exp 1 * A * Q * (M * Q * r + 1) + r + 1) ≤ t₀)
    {φ : C(Set.Icc (-r) (0 : ℝ), E)} (hφ : φ ∈ stableSubspace r L s) :
    ‖ODE.delayEvolOp r L t₀ s φ‖ ≤ (1 / Real.exp 1) * ‖φ‖ := by
  by_contra! hlow
  have hprod_nn : 0 ≤ Real.exp 1 * A * Q * (M * Q * r + 1) := by positivity
  have hs_r1_le : s + r + 1 ≤ t₀ := by linarith
  have hsr_le : s ≤ t₀ - r := by linarith
  have hst₀ : s ≤ t₀ := by linarith
  let u := ODE.homDelaySol r L s φ
  have hLs : ContinuousOn L (Set.Ici s) := hL.mono (Set.Ici_subset_Ici.mpr hs)
  obtain ⟨hu_sol, _⟩ := ODE.homDelaySol_spec hr hLs φ
  have hφ_pos : 0 < ‖φ‖ := by
    by_contra! hφ0
    have hφ_eq0 : φ = 0 := norm_eq_zero.mp (le_antisymm hφ0 (norm_nonneg _))
    rw [hφ_eq0, map_zero, norm_zero] at hlow
    linarith [mul_nonneg (by positivity) (norm_nonneg φ)]
  have hu_lowup : ∀ τ ∈ Set.Icc s t₀,
      (1 / Real.exp 1) * ‖φ‖ < Q * ‖ODE.historySlice r u τ‖ := by
    intro τ hτ
    have hτ_st : ODE.historySlice r u τ ∈ stableSubspace r L τ := by
      rw [← ODE.delayEvolOp_apply hr hτ.1 hLs φ]
      exact delayEvolOp_mem_stableSubspace hr hs hτ.1 hL hφ
    have hcomp := DFunLike.congr_fun (ODE.delayEvolOp_comp hr hτ.1 hτ.2 hLs) φ
    rw [ContinuousLinearMap.comp_apply, ODE.delayEvolOp_apply hr hτ.1 hLs φ] at hcomp
    have hbd := hQ_bd (le_trans hs hτ.1) hτ.2 _ hτ_st
    rw [hcomp] at hbd; exact hlow.trans_le hbd
  have hu_pos : ∀ τ ∈ Set.Icc s t₀, 0 < ‖ODE.historySlice r u τ‖ := fun τ hτ ↦ by
    have h1 := hu_lowup τ hτ
    nlinarith [mul_nonneg (one_div_nonneg.mpr (Real.exp_pos 1).le) (norm_nonneg φ)]
  let ψ := trapezoidCutoff s (t₀ - r)
  let g : ℝ → ℝ := fun τ ↦ if s ≤ τ ∧ τ ≤ t₀ then ψ τ * ‖ODE.historySlice r u τ‖⁻¹ else 0
  have hg_zero_le : ∀ τ ≤ s, g τ = 0 := fun τ hτ ↦ by
    dsimp [g]; split_ifs with h
    · rw [le_antisymm hτ h.1]; simp [ψ, trapezoidCutoff_of_le s (t₀ - r) le_rfl]
    · rfl
  have hg_zero_ge : ∀ τ, t₀ - r ≤ τ → g τ = 0 := fun τ hτ ↦ by
    dsimp [g]; split_ifs <;> simp [ψ, trapezoidCutoff_of_ge s (t₀ - r) hτ]
  have hg_cont : Continuous g := by
    have hslice_cont : ContinuousOn (fun τ ↦ ODE.historySlice r u τ) (Set.Icc s t₀) :=
      (ODE.historySlice_continuousOn hu_sol.1 le_rfl).mono Set.Icc_subset_Ici_self
    refine continuous_of_Iic_Icc_Ici
      (continuous_zero.continuousOn.congr fun τ hτ ↦ hg_zero_le τ hτ)
      (((continuous_trapezoidCutoff s (t₀ - r)).continuousOn.mul
        (hslice_cont.norm.inv₀ fun τ hτ ↦ (hu_pos τ hτ).ne')).congr fun τ hτ ↦ by
          dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd hτ h)
      (continuous_zero.continuousOn.congr fun τ hτ ↦
        hg_zero_ge τ (by linarith [Set.mem_Ici.mp hτ]))
  have hg_nonneg : ∀ τ, 0 ≤ g τ := fun τ ↦ by
    dsimp [g]; split_ifs
    · exact mul_nonneg (trapezoidCutoff_nonneg _ _ _) (inv_nonneg.mpr (norm_nonneg _))
    · exact le_rfl
  let χ : ℝ → ℝ := fun t ↦ ∫ τ in s..t, g τ
  have hχ_deriv : ∀ τ, HasDerivAt χ (g τ) τ := fun τ ↦
    (hg_cont.integral_hasStrictDerivAt s τ).hasDerivAt
  have hχ_zero : ∀ τ ≤ s, χ τ = 0 := fun τ hτ ↦ by
    dsimp [χ]; rw [intervalIntegral.integral_symm, neg_eq_zero]
    exact integral_eq_zero_of_Icc fun ξ hξ ↦ hg_zero_le ξ ((Set.uIcc_of_le hτ ▸ hξ).2)
  let x : ℝ → E := fun τ ↦ if s - r ≤ τ then χ τ • u τ else 0
  let z : ℝ → E := fun τ ↦ if s ≤ τ then
    g τ • u τ + χ τ • L τ (ODE.historySlice r u τ) - L τ (ODE.historySlice r x τ) else 0
  obtain ⟨hx_cont, hz_cont, hx_init0, hx_sol⟩ :=
    isNonhomDelaySolOn_cutoff_mul_homDelaySol hr hs hL hχ_deriv hg_cont hχ_zero
      (hg_zero_le s le_rfl) hu_sol
  have hx_init : ODE.historySlice r x 0 ∈ U₀ := by rw [hx_init0]; exact U₀.zero_mem
  have hχ_const_large : ∀ τ ≥ t₀ - r, χ τ = χ (t₀ - r) := fun τ hτ ↦ by
    have h0 : ∫ ξ in (t₀ - r)..τ, g ξ = 0 :=
      integral_eq_zero_of_Icc fun ξ hξ ↦ hg_zero_ge ξ ((Set.uIcc_of_le hτ ▸ hξ).1)
    have hsub := integral_sub_eq_of_continuous hg_cont s (t₀ - r) τ
    dsimp [χ]; linarith
  have hχ_nn_end : 0 ≤ χ (t₀ - r) :=
    intervalIntegral.integral_nonneg (μ := volume) hsr_le fun ξ _ ↦ hg_nonneg ξ
  have hχ_bdd : ∀ τ, |χ τ| ≤ χ (t₀ - r) := fun τ ↦ by
    rcases le_total τ s with h1 | h1
    · rw [hχ_zero τ h1, abs_zero]; exact hχ_nn_end
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg (μ := volume) h1 fun ξ _ ↦ hg_nonneg ξ)]
      rcases le_total τ (t₀ - r) with h2 | h2
      · have hsub := integral_sub_eq_of_continuous hg_cont s τ (t₀ - r)
        have hnn := intervalIntegral.integral_nonneg (μ := volume) h2 fun ξ _ ↦ hg_nonneg ξ
        dsimp [χ] at *; linarith
      · exact (hχ_const_large τ h2).le
  obtain ⟨M_u, hM_u0, hu_bdd⟩ := homDelaySol_bdd_of_stable hr hs hL hφ
  have hx_bdd : ∃ K_x : ℝ, ∀ τ ≥ -r, ‖x τ‖ ≤ K_x := ⟨χ (t₀ - r) * M_u, fun τ _ ↦ by
    by_cases h : s - r ≤ τ
    · rw [show x τ = χ τ • u τ from ite_eq_left_iff.mpr fun h' ↦ absurd h h',
        norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hχ_bdd τ) (hu_bdd τ h) (norm_nonneg _) hχ_nn_end
    · simp only [x, ite_eq_right_iff.mpr fun h' ↦ absurd h' h, norm_zero]
      exact mul_nonneg hχ_nn_end hM_u0⟩
  have hz_bdd : ∀ t ≥ 0, ‖z t‖ ≤ M * Q * r + 1 := fun t _ ↦ by
    rcases lt_or_ge t s with hts | hst
    · simp only [z, not_le.mpr hts, ite_false, norm_zero]; positivity
    · have hu_icc_t : ContinuousOn u (Set.Icc (t - r) t) :=
        hu_sol.1.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr (by linarith [hst] : s - r ≤ t - r)))
      rcases le_or_gt t₀ t with ht₀t | htt₀
      · have hgt0 : g t = 0 := hg_zero_ge t (by linarith)
        have hx_sl : ODE.historySlice r x t = χ (t₀ - r) • ODE.historySlice r u t := by
          ext θ
          rw [ODE.historySlice_apply (hx_cont.continuousOn.mono Set.Icc_subset_Ici_self),
            ContinuousMap.smul_apply, ODE.historySlice_apply hu_icc_t]
          change (if s - r ≤ t + θ then χ (t + θ) • u (t + θ) else 0) = χ (t₀ - r) • u (t + θ)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [θ.2.1, ht₀t, hsr_le]) h,
            hχ_const_large (t + θ) (by linarith [θ.2.1, ht₀t])]
        rw [show z t = 0 by
          dsimp [z]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hst h, hgt0, zero_smul, zero_add,
            hχ_const_large t (by linarith), hx_sl, map_smul, sub_self], norm_zero]
        positivity
      · have hcomm_norm : ‖χ t • ODE.historySlice r u t - ODE.historySlice r x t‖ ≤ Q * r := by
          rw [ContinuousMap.norm_le _ (mul_nonneg hQ.le hr)]
          intro θ
          rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ODE.historySlice_apply hu_icc_t,
            ODE.historySlice_apply (hx_cont.continuousOn.mono Set.Icc_subset_Ici_self)]
          let a := max s (t + θ)
          have hsa : s ≤ a := le_max_left s (t + θ)
          have hat : a ≤ t := max_le hst (by linarith [θ.2.2])
          have hsub_eq : χ t • u (t + θ) - x (t + θ) = (χ t - χ a) • u (t + θ) := by
            dsimp [x, a]; split_ifs with hsr
            · rcases le_total s (t + θ) with h | h
              · rw [max_eq_right h, sub_smul]
              · rw [max_eq_left h, hχ_zero _ h, hχ_zero _ le_rfl, sub_zero, zero_smul, sub_zero]
            · rw [max_eq_left (by linarith : t + θ ≤ s), hχ_zero _ le_rfl, sub_zero, sub_zero]
          have hχ_diff : χ t - χ a = ∫ τ in a..t, g τ :=
            integral_sub_eq_of_continuous hg_cont s a t
          have hχ_nn : 0 ≤ χ t - χ a := by
            rw [hχ_diff]
            exact intervalIntegral.integral_nonneg (μ := volume) hat fun τ _ ↦ hg_nonneg τ
          rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ_nn, hχ_diff]
          have hmono : ∫ τ in a..t, ‖u (t + θ)‖ * g τ ≤ ∫ τ in a..t, Q := by
            refine intervalIntegral.integral_mono_on hat
              ((continuous_const.mul hg_cont).intervalIntegrable _ _)
              intervalIntegrable_const fun τ hτ ↦ ?_
            have hτs : s ≤ τ := le_trans hsa hτ.1
            have hτt₀ : τ ≤ t₀ := le_trans hτ.2 htt₀.le
            have hutau_st : ODE.historySlice r u τ ∈ stableSubspace r L τ := by
              rw [← ODE.delayEvolOp_apply hr hτs hLs φ]
              exact delayEvolOp_mem_stableSubspace hr hs hτs hL hφ
            have hut_bd : ‖u (t + θ)‖ ≤ Q * ‖ODE.historySlice r u τ‖ := by
              have h1 : ‖u (t + θ)‖ ≤ ‖ODE.historySlice r u t‖ :=
                ODE.norm_mem_Icc_le_norm_historySlice hu_icc_t
                  ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩
              have hcomp := DFunLike.congr_fun (ODE.delayEvolOp_comp hr hτs hτ.2 hLs) φ
              rw [ContinuousLinearMap.comp_apply, ODE.delayEvolOp_apply hr hτs hLs φ,
                ODE.delayEvolOp_apply hr hst hLs φ] at hcomp
              have hbd := hQ_bd (le_trans hs hτs) hτ.2 _ hutau_st
              rw [hcomp] at hbd; exact h1.trans hbd
            rw [show g τ = ψ τ * ‖ODE.historySlice r u τ‖⁻¹ by simp [g, hτs, hτt₀]]
            calc ‖u (t + θ)‖ * (ψ τ * ‖ODE.historySlice r u τ‖⁻¹)
                ≤ ‖u (t + θ)‖ * (1 * ‖ODE.historySlice r u τ‖⁻¹) := by
                  gcongr; exact trapezoidCutoff_le_one _ _ _
              _ = ‖u (t + θ)‖ / ‖ODE.historySlice r u τ‖ := by rw [one_mul, div_eq_mul_inv]
              _ ≤ Q := (div_le_iff₀ (hu_pos τ ⟨hτs, hτt₀⟩)).mpr hut_bd
          calc (∫ τ in a..t, g τ) * ‖u (t + θ)‖
              = ∫ τ in a..t, ‖u (t + θ)‖ * g τ := by
                rw [mul_comm, ← intervalIntegral.integral_const_mul]
            _ ≤ ∫ τ in a..t, Q := hmono
            _ = (t - a) * Q := by simp [smul_eq_mul]
            _ ≤ Q * r := (mul_le_mul_of_nonneg_right
                (by linarith [le_max_right s (t + θ), θ.2.1]) hQ.le).trans_eq (mul_comm _ _)
        have hgt_le : ‖g t • u t‖ ≤ 1 := by
          have hut_le := ODE.norm_eval_le_norm_historySlice hr hu_icc_t
          rw [norm_smul, Real.norm_of_nonneg (hg_nonneg t),
            show g t = ψ t * ‖ODE.historySlice r u t‖⁻¹ by simp [g, hst, htt₀.le]]
          calc ψ t * ‖ODE.historySlice r u t‖⁻¹ * ‖u t‖
              ≤ 1 * ‖ODE.historySlice r u t‖⁻¹ * ‖ODE.historySlice r u t‖ := by
                gcongr; exact trapezoidCutoff_le_one _ _ _
            _ = 1 := by rw [one_mul, inv_mul_cancel₀ (hu_pos t ⟨hst, htt₀.le⟩).ne']
        have hLz_le : ‖L t (χ t • ODE.historySlice r u t - ODE.historySlice r x t)‖ ≤
            M * Q * r :=
          ((L t).le_opNorm _).trans ((mul_le_mul (hLM t (le_trans hs hst)) hcomm_norm
            (norm_nonneg _) hM0).trans_eq (by ring))
        rw [show z t = g t • u t + L t (χ t • ODE.historySlice r u t -
            ODE.historySlice r x t) by simp only [z, hst, ite_true, map_sub, map_smul]; abel]
        exact (norm_add_le _ _).trans (by linarith)
  have hx_bound := norm_le_of_isNonhomDelaySolOn_mem_compl hperron hz_cont.continuousOn hz_bdd
    hx_sol hx_init hx_bdd
  have hx_t₀_slice : ODE.historySlice r x t₀ = χ (t₀ - r) • ODE.historySlice r u t₀ := by
    ext θ
    rw [ODE.historySlice_apply (hx_cont.continuousOn.mono Set.Icc_subset_Ici_self),
      ContinuousMap.smul_apply, ODE.historySlice_apply (hu_sol.1.mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith [hsr_le]))))]
    change (if s - r ≤ t₀ + θ then χ (t₀ + θ) • u (t₀ + θ) else 0) = χ (t₀ - r) • u (t₀ + θ)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [θ.2.1, hsr_le]) h,
      hχ_const_large (t₀ + θ) (by linarith [θ.2.1])]
  have hx_t₀_norm : ‖ODE.historySlice r x t₀‖ ≤ A * (M * Q * r + 1) :=
    ODE.norm_historySlice_le (r := r) (t := t₀) (mul_nonneg hA.le (by positivity))
      (hx_cont.continuousOn.mono Set.Icc_subset_Ici_self) fun ξ hξ ↦
        hx_bound ξ (by linarith [hξ.1, hsr_le])
  have hχ_low : (t₀ - r - s - 1 / 2) / (Q * ‖φ‖) ≤ χ (t₀ - r) := by
    let a₁ : ℝ := s + 1 / 4
    let b₁ : ℝ := t₀ - r - 1 / 4
    have ha₁s : s ≤ a₁ := by dsimp [a₁]; linarith
    have hab₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
    have hb₁t : b₁ ≤ t₀ - r := by dsimp [b₁]; linarith
    have hsub : ∫ τ in a₁..b₁, g τ ≤ χ (t₀ - r) := by
      have h1 := integral_sub_eq_of_continuous hg_cont s a₁ b₁
      have h2 := integral_sub_eq_of_continuous hg_cont s b₁ (t₀ - r)
      have hn1 := intervalIntegral.integral_nonneg (μ := volume) ha₁s fun τ _ ↦ hg_nonneg τ
      have hn2 := intervalIntegral.integral_nonneg (μ := volume) hb₁t fun τ _ ↦ hg_nonneg τ
      dsimp [χ]; linarith
    have hmono : (b₁ - a₁) * (Q * ‖φ‖)⁻¹ ≤ ∫ τ in a₁..b₁, g τ := by
      rw [show (b₁ - a₁) * (Q * ‖φ‖)⁻¹ = ∫ _ in a₁..b₁, (Q * ‖φ‖)⁻¹ by simp [smul_eq_mul]; ring]
      refine intervalIntegral.integral_mono_on (μ := volume) hab₁ intervalIntegrable_const
        (hg_cont.intervalIntegrable a₁ b₁) fun τ hτ ↦ ?_
      have hτs : s ≤ τ := le_trans ha₁s hτ.1
      have hτt₀ : τ ≤ t₀ := le_trans hτ.2 (by linarith)
      have hu_bd : ‖ODE.historySlice r u τ‖ ≤ Q * ‖φ‖ := by
        rw [← ODE.delayEvolOp_apply hr hτs hLs φ]; exact hQ_bd hs hτs φ hφ
      rw [show g τ = ‖ODE.historySlice r u τ‖⁻¹ by
        simp [g, hτs, hτt₀, ψ, trapezoidCutoff_of_mem hτ.1 hτ.2]]
      exact (inv_le_inv₀ (mul_pos hQ hφ_pos) (hu_pos τ ⟨hτs, hτt₀⟩)).mpr hu_bd
    rw [show b₁ - a₁ = t₀ - r - s - 1 / 2 by dsimp [a₁, b₁]; ring, ← div_eq_mul_inv] at hmono
    exact hmono.trans hsub
  have hprod_lt : (t₀ - r - s - 1 / 2) / (Real.exp 1 * Q) < ‖ODE.historySlice r x t₀‖ := by
    rw [hx_t₀_slice, norm_smul, Real.norm_of_nonneg hχ_nn_end,
      show ODE.historySlice r u t₀ = ODE.delayEvolOp r L t₀ s φ from
        (ODE.delayEvolOp_apply hr hst₀ hLs φ).symm]
    have hpos_χ : 0 < (t₀ - r - s - 1 / 2) / (Q * ‖φ‖) :=
      div_pos (by linarith) (mul_pos hQ hφ_pos)
    have h1 := (mul_lt_mul_of_pos_right hlow hpos_χ).trans_le
      (mul_le_mul_of_nonneg_left hχ_low (norm_nonneg _))
    have hid : (1 / Real.exp 1) * ‖φ‖ * ((t₀ - r - s - 1 / 2) / (Q * ‖φ‖)) =
        (t₀ - r - s - 1 / 2) / (Real.exp 1 * Q) := by
      field_simp [hφ_pos.ne', (Real.exp_pos 1).ne', hQ.ne']
    linarith [hid, mul_comm (χ (t₀ - r)) ‖ODE.delayEvolOp r L t₀ s φ‖]
  have hmul := (div_lt_iff₀ (mul_pos (Real.exp_pos 1) hQ)).mp (lt_of_lt_of_le hprod_lt hx_t₀_norm)
  linarith [show A * (M * Q * r + 1) * (Real.exp 1 * Q) =
    Real.exp 1 * A * Q * (M * Q * r + 1) by ring]

/-- **Exponential decay on the stable subspaces** (`Claim \ref{exp est stable}`): there exist
$D, \lambda > 0$ such that $\|T(t, s)\phi\| \le D e^{-\lambda (t - s)} \|\phi\|$ for all
$0 \le s \le t$ and $\phi \in \mathcal{S}(s)$. -/
theorem exists_stable_exp_decay {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L) (hshad : IsShadowable r L)
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀)
    (hU₀ : IsClosed (U₀ : Set C(Set.Icc (-r) (0 : ℝ), E))) :
    ∃ D lam : ℝ, 0 < D ∧ 0 < lam ∧
      ∀ ⦃t s : ℝ⦄, 0 ≤ s → s ≤ t → ∀ φ ∈ stableSubspace r L s,
        ‖ODE.delayEvolOp r L t s φ‖ ≤ D * Real.exp (-lam * (t - s)) * ‖φ‖ := by
  obtain ⟨M, hM0, hLM⟩ := hUb.exists_nonneg
  obtain ⟨A, hA_pos, hperron⟩ :=
    perron_unique_bounded_sol_and_bound_on hr hL hshad hcompl hU₀
  obtain ⟨Q, hQ_pos, hQ_bd⟩ := exists_stable_uniform_bound hr hL hUb hshad hcompl hU₀
  let N : ℝ := Real.exp 1 * A * Q * (M * Q * r + 1) + r + 1
  have hN_pos : 0 < N := by positivity
  have hstep : ∀ (k : ℕ) {s : ℝ} (hs : 0 ≤ s) {φ : C(Set.Icc (-r) (0 : ℝ), E)},
      φ ∈ stableSubspace r L s →
      ‖ODE.delayEvolOp r L (s + k * N) s φ‖ ≤ Real.exp (-(k : ℝ)) * ‖φ‖ := by
    intro k
    induction k with
    | zero => intro s hs φ _; simp [ODE.delayEvolOp_self hr (hL.mono (Set.Ici_subset_Ici.mpr hs))]
    | succ k ih =>
      intro s hs φ hφ
      have hkN_nn : 0 ≤ (k : ℝ) * N := mul_nonneg (Nat.cast_nonneg k) hN_pos.le
      have hcomp := DFunLike.congr_fun
        (ODE.delayEvolOp_comp hr (by linarith : s ≤ s + k * N)
          (by push_cast; linarith : s + k * N ≤ s + (k + 1 : ℕ) * N)
          (hL.mono (Set.Ici_subset_Ici.mpr hs))) φ
      rw [ContinuousLinearMap.comp_apply] at hcomp; rw [← hcomp]
      have h1 := stable_step_contraction hr hM0 hA_pos hQ_pos hL hLM hQ_bd hperron
        (by linarith : 0 ≤ s + (k : ℝ) * N)
        (by push_cast; linarith : s + k * N + N ≤ s + (k + 1 : ℕ) * N)
        (delayEvolOp_mem_stableSubspace hr hs (by linarith) hL hφ)
      have h2 := ih hs hφ
      calc ‖ODE.delayEvolOp r L (s + (k + 1 : ℕ) * N) (s + k * N)
              (ODE.delayEvolOp r L (s + k * N) s φ)‖
          ≤ (1 / Real.exp 1) * ‖ODE.delayEvolOp r L (s + k * N) s φ‖ := h1
        _ ≤ (1 / Real.exp 1) * (Real.exp (-(k : ℝ)) * ‖φ‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp (-((k + 1 : ℕ) : ℝ)) * ‖φ‖ := by
            push_cast; simp only [neg_add, Real.exp_add, Real.exp_neg, one_div]; ring
  refine ⟨Real.exp 1 * Q, 1 / N, mul_pos (Real.exp_pos 1) hQ_pos, div_pos zero_lt_one hN_pos,
    fun {t s} hs hst φ hφ ↦ ?_⟩
  let k : ℕ := Nat.floor ((t - s) / N)
  have hkn : (k : ℝ) * N ≤ t - s :=
    (le_div_iff₀ hN_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hst) hN_pos.le))
  have hlt : (t - s) / N < (k : ℝ) + 1 := Nat.lt_floor_add_one ((t - s) / N)
  have hkN_nn : 0 ≤ (k : ℝ) * N := mul_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hcomp := DFunLike.congr_fun
    (ODE.delayEvolOp_comp hr (by linarith : s ≤ s + k * N) (by linarith : s + k * N ≤ t)
      (hL.mono (Set.Ici_subset_Ici.mpr hs))) φ
  rw [ContinuousLinearMap.comp_apply] at hcomp; rw [← hcomp]
  have h1 := hQ_bd (by linarith) (by linarith : s + k * N ≤ t) _
    (delayEvolOp_mem_stableSubspace hr hs (by linarith) hL hφ)
  have h2 := hstep k hs hφ
  have hexp_k : Real.exp (-(k : ℝ)) ≤ Real.exp 1 * Real.exp (-(1 / N) * (t - s)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [show -(1 / N) * (t - s) = -((t - s) / N) by ring])
  calc ‖ODE.delayEvolOp r L t (s + k * N) (ODE.delayEvolOp r L (s + k * N) s φ)‖
      ≤ Q * ‖ODE.delayEvolOp r L (s + k * N) s φ‖ := h1
    _ ≤ Q * (Real.exp (-(k : ℝ)) * ‖φ‖) := mul_le_mul_of_nonneg_left h2 hQ_pos.le
    _ ≤ Q * (Real.exp 1 * Real.exp (-(1 / N) * (t - s)) * ‖φ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_k (norm_nonneg φ)) hQ_pos.le
    _ = Real.exp 1 * Q * Real.exp (-(1 / N) * (t - s)) * ‖φ‖ := by ring

end StableEstimates

section UnstableEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Backward bound on the unstable subspaces** (`Claim \ref{C-U}`): under uniform boundedness of
$L$ and shadowing, there exists $Q' > 0$ such that
$\|T(t, 0)\phi_0\| \le Q' \|T(s, 0)\phi_0\|$ for $0 \le t \le s$ and $\phi_0 \in \mathcal{U}_0$.
-/
theorem exists_unstable_backward_bound {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L) (hshad : IsShadowable r L)
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀)
    (hU₀ : IsClosed (U₀ : Set C(Set.Icc (-r) (0 : ℝ), E))) :
    ∃ Q' : ℝ, 0 < Q' ∧
      ∀ ⦃t s : ℝ⦄, 0 ≤ t → t ≤ s → ∀ φ₀ ∈ U₀,
        ‖ODE.delayEvolOp r L t 0 φ₀‖ ≤ Q' * ‖ODE.delayEvolOp r L s 0 φ₀‖ := by
  obtain ⟨M, hM0, hLM⟩ := hUb.exists_nonneg
  obtain ⟨K, a, hK_pos, ha_pos, hT_exp⟩ := ODE.exists_exp_bound_delayEvolOp hr hL hLM
  obtain ⟨A, hA_pos, hperron⟩ :=
    perron_unique_bounded_sol_and_bound_on hr hL hshad hcompl hU₀
  let Q' : ℝ := 2 * A * (K * Real.exp a + M * K * Real.exp (a * (r + 1)))
  have hQ'_pos : 0 < Q' := by positivity
  refine ⟨Q', hQ'_pos, fun {t s} ht hts φ₀ hφ₀ ↦ ?_⟩
  let u := ODE.homDelaySol r L 0 φ₀
  obtain ⟨hu_sol, hu_init⟩ := ODE.homDelaySol_spec hr hL φ₀
  let ψ : ℝ → ℝ := fun τ ↦ 1 - cubicRamp s τ
  let x : ℝ → E := fun τ ↦ ψ τ • u τ
  let z : ℝ → E := fun τ ↦
    (-cubicRampDeriv s τ) • u τ + ψ τ • L τ (ODE.historySlice r u τ) -
      L τ (ODE.historySlice r x τ)
  have hψ_cont : Continuous ψ := continuous_const.sub (continuous_cubicRamp s)
  have hψ_nonneg : ∀ τ, 0 ≤ ψ τ := fun τ ↦ sub_nonneg.mpr (cubicRamp_le_one s τ)
  have hψ_le_one : ∀ τ, ψ τ ≤ 1 := fun τ ↦ sub_le_self 1 (cubicRamp_nonneg s τ)
  have hψ_of_le : ∀ {τ}, τ ≤ s → ψ τ = 1 := fun hτ ↦ by simp [ψ, cubicRamp_of_le s hτ]
  have hψ_of_ge : ∀ {τ}, s + 1 ≤ τ → ψ τ = 0 := fun hτ ↦ by simp [ψ, cubicRamp_of_ge s hτ]
  have hx_cont : ContinuousOn x (Set.Ici (0 - r)) := hψ_cont.continuousOn.smul hu_sol.1
  have hz_cont : ContinuousOn z (Set.Ici 0) := by
    have hu0 : ContinuousOn u (Set.Ici 0) :=
      hu_sol.1.mono (Set.Ici_subset_Ici.mpr (by linarith [hr] : 0 - r ≤ 0))
    have hu_sl : ContinuousOn (fun τ ↦ ODE.historySlice r u τ) (Set.Ici 0) :=
      ODE.historySlice_continuousOn (s := 0) hu_sol.1 le_rfl
    have hx_sl : ContinuousOn (fun τ ↦ ODE.historySlice r x τ) (Set.Ici 0) :=
      ODE.historySlice_continuousOn (s := 0) hx_cont le_rfl
    exact (((continuous_cubicRampDeriv s).neg.continuousOn).smul hu0 |>.add
      (hψ_cont.continuousOn.smul (hL.clm_apply hu_sl))).sub (hL.clm_apply hx_sl)
  have hx_init : ODE.historySlice r x 0 ∈ U₀ := by
    have heq : ODE.historySlice r x 0 = ODE.historySlice r u 0 :=
      ODE.historySlice_congr fun ξ hξ ↦ by
        dsimp [x]; rw [hψ_of_le (by linarith [hξ.2, ht, hts]), one_smul]
    rwa [heq, hu_init]
  have hx_bdd : ∃ K_x : ℝ, ∀ τ ≥ -r, ‖x τ‖ ≤ K_x := by
    obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.image_of_continuousOn
      (hx_cont.mono (by simpa only [zero_sub] using Set.Icc_subset_Ici_self)).norm :
        IsCompact (_ '' Set.Icc (-r) (s + 1))).bddAbove
    refine ⟨max K₀ 0, fun τ hτ ↦ ?_⟩
    rcases le_total τ (s + 1) with hle | hge
    · exact (hK₀ ⟨τ, ⟨hτ, hle⟩, rfl⟩).trans (le_max_left _ _)
    · simp only [x, hψ_of_ge hge, zero_smul, norm_zero]; exact le_max_right _ _
  have hx_sol : ODE.IsNonhomDelaySolOn r L z 0 x := by
    refine ⟨hx_cont, fun τ hτ ↦ ?_⟩
    have hd : HasDerivWithinAt x
        ((0 - cubicRampDeriv s τ) • u τ + ψ τ • L τ (ODE.historySlice r u τ))
        (Set.Ici 0) τ := by
      rw [add_comm]
      exact ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_cubicRamp s τ)).hasDerivWithinAt
        |>.fun_smul (hu_sol.hasDerivWithinAt hτ)
    have hderiv_eq : (0 - cubicRampDeriv s τ) • u τ + ψ τ • L τ (ODE.historySlice r u τ) =
        L τ (ODE.historySlice r x τ) + z τ := by dsimp [z]; rw [zero_sub]; abel
    rwa [hderiv_eq] at hd
  let φ := ODE.delayEvolOp r L s 0 φ₀
  have hs0 : 0 ≤ s := le_trans ht hts
  have hx_le_u : ∀ ξ ≥ s - r, ‖x ξ‖ ≤ ‖u ξ‖ := fun ξ _ ↦ by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (hψ_nonneg ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ_le_one ξ)
  let M_z : ℝ := (2 * K * Real.exp a + 2 * M * K * Real.exp (a * (r + 1))) * ‖φ‖
  have hz_bdd : ∀ τ ≥ 0, ‖z τ‖ ≤ M_z := fun τ hτ ↦ by
    have hM_z0 : 0 ≤ M_z := by positivity
    rcases le_or_gt τ s with hle | hsτ
    · have hxu : ODE.historySlice r x τ = ODE.historySlice r u τ :=
        ODE.historySlice_congr fun ξ hξ ↦ by
          dsimp [x]; rw [hψ_of_le (le_trans hξ.2 hle), one_smul]
      rw [show z τ = 0 by
        dsimp [z]
        rw [cubicRampDeriv_of_le s hle, neg_zero, zero_smul, zero_add, hψ_of_le hle, one_smul,
          hxu, sub_self], norm_zero]
      exact hM_z0
    · rcases le_or_gt (s + r + 1) τ with hlarge | hmid
      · have hx0 : ODE.historySlice r x τ = 0 := by
          rw [← ODE.historySlice_zero r τ]
          exact ODE.historySlice_congr fun ξ hξ ↦ by
            dsimp [x]; rw [hψ_of_ge (by linarith [hξ.1, hlarge] : s + 1 ≤ ξ), zero_smul]
        rw [show z τ = 0 by
          dsimp [z]
          rw [cubicRampDeriv_of_ge s (by linarith : s + 1 ≤ τ), neg_zero, zero_smul, zero_add,
            hψ_of_ge (by linarith : s + 1 ≤ τ), zero_smul, hx0, map_zero, sub_self], norm_zero]
        exact hM_z0
      · have hT_bd : ∀ d : ℝ, τ - s ≤ d →
            ‖ODE.historySlice r u τ‖ ≤ K * Real.exp (a * d) * ‖φ‖ := fun d hd ↦ by
          have hcomp := DFunLike.congr_fun (ODE.delayEvolOp_comp hr hs0 hsτ.le hL) φ₀
          rw [ContinuousLinearMap.comp_apply, ODE.delayEvolOp_apply hr hτ hL φ₀] at hcomp
          rw [← hcomp]
          exact ((ODE.delayEvolOp r L τ s).le_opNorm φ).trans (mul_le_mul_of_nonneg_right
            ((hT_exp hs0 hsτ.le).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd ha_pos.le)) hK_pos.le))
            (norm_nonneg φ))
        refine cutoff_forcing_mid_le hr hsτ.le hM0 hK_pos (hLM τ hτ)
          (hu_sol.1.mono (Set.Ici_subset_Ici.mpr (by linarith [hr] : 0 - r ≤ s - r)))
          (hx_cont.mono (Set.Ici_subset_Ici.mpr (by linarith [hr] : 0 - r ≤ s - r))) hx_le_u
          (by simpa [abs_neg] using abs_cubicRampDeriv_le_two s τ)
          (fun h ↦ by rw [cubicRampDeriv_of_ge s h, neg_zero]) (hψ_nonneg τ) (hψ_le_one τ)
          (hT_bd (r + 1) (by linarith)) fun _ ↦ by
            simpa [mul_one] using hT_bd 1 (by linarith)
  have hx_bound := norm_le_of_isNonhomDelaySolOn_mem_compl hperron hz_cont hz_bdd hx_sol
    hx_init hx_bdd
  have hux_slice : ODE.historySlice r u t = ODE.historySlice r x t :=
    ODE.historySlice_congr fun ξ hξ ↦ by dsimp [x]; rw [hψ_of_le (le_trans hξ.2 hts), one_smul]
  rw [ODE.delayEvolOp_apply hr ht hL φ₀, hux_slice]
  have hnorm := ODE.norm_historySlice_le (r := r) (t := t) (mul_nonneg hA_pos.le (by positivity))
    (hx_cont.mono (Set.Icc_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by linarith [ht] : 0 - r ≤ t - r))))
    fun ξ hξ ↦ hx_bound ξ (by linarith [hξ.1, ht])
  exact hnorm.trans (le_of_eq (by dsimp [M_z, Q']; ring))

private noncomputable def rightDecayCutoff (s τ : ℝ) : ℝ := max 0 (min 1 (s + 1 - τ))

private lemma continuous_rightDecayCutoff (s : ℝ) : Continuous (rightDecayCutoff s) := by
  unfold rightDecayCutoff; fun_prop

private lemma rightDecayCutoff_nonneg (s τ : ℝ) : 0 ≤ rightDecayCutoff s τ := le_max_left _ _

private lemma rightDecayCutoff_le_one (s τ : ℝ) : rightDecayCutoff s τ ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma rightDecayCutoff_of_le (s : ℝ) {τ : ℝ} (hτ : τ ≤ s) :
    rightDecayCutoff s τ = 1 := by
  unfold rightDecayCutoff; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma rightDecayCutoff_of_ge (s : ℝ) {τ : ℝ} (hτ : s + 1 ≤ τ) :
    rightDecayCutoff s τ = 0 := by
  unfold rightDecayCutoff; exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

private lemma unstable_step_contraction {r M A Q' : ℝ} (hr : 0 ≤ r) (hM0 : 0 ≤ M) (hA : 0 < A)
    (hQ' : 0 < Q') {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hLM : ∀ t ≥ 0, ‖L t‖ ≤ M) {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hQ'_bd : ∀ ⦃t s : ℝ⦄, 0 ≤ t → t ≤ s → ∀ φ₀ ∈ U₀,
      ‖ODE.delayEvolOp r L t 0 φ₀‖ ≤ Q' * ‖ODE.delayEvolOp r L s 0 φ₀‖)
    (hperron : PerronPropOn r L U₀ A)
    {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hts : t₀ + (Real.exp 1 * A * Q' * (M * Q' * r + 1) + 1) ≤ s)
    {φ₀ : C(Set.Icc (-r) (0 : ℝ), E)} (hφ₀ : φ₀ ∈ U₀) :
    ‖ODE.delayEvolOp r L t₀ 0 φ₀‖ ≤ (1 / Real.exp 1) * ‖ODE.delayEvolOp r L s 0 φ₀‖ := by
  by_contra! hlow
  have hprod_nn : 0 ≤ Real.exp 1 * A * Q' * (M * Q' * r + 1) := by positivity
  have hts_le : t₀ ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  let u := ODE.homDelaySol r L 0 φ₀
  obtain ⟨hu_sol, hu_init⟩ := ODE.homDelaySol_spec hr hL φ₀
  have hu_t₀_pos : 0 < ‖ODE.historySlice r u t₀‖ := by
    rw [← ODE.delayEvolOp_apply hr ht₀ hL φ₀]
    exact lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hlow
  have hu_pos : ∀ τ ≥ 0, 0 < ‖ODE.historySlice r u τ‖ := fun τ hτ ↦ by
    rw [← ODE.delayEvolOp_apply hr hτ hL φ₀]
    rcases le_total τ t₀ with hle | hge
    · by_contra! hle0
      have h0 : ODE.delayEvolOp r L τ 0 φ₀ = 0 :=
        norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
      have hcomp := DFunLike.congr_fun (ODE.delayEvolOp_comp hr hτ hle hL) φ₀
      rw [ContinuousLinearMap.comp_apply, h0, map_zero,
        ODE.delayEvolOp_apply hr ht₀ hL φ₀] at hcomp
      rw [← hcomp, norm_zero] at hu_t₀_pos; exact lt_irrefl 0 hu_t₀_pos
    · have hbd := hQ'_bd ht₀ hge φ₀ hφ₀
      rw [ODE.delayEvolOp_apply hr ht₀ hL φ₀] at hbd
      nlinarith
  let ψ := rightDecayCutoff s
  let h₀ : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then ψ τ * ‖ODE.historySlice r u τ‖⁻¹ else
    ψ 0 * ‖ODE.historySlice r u 0‖⁻¹
  have hh₀_cont : Continuous h₀ := continuous_of_Iic_Ici
    (continuous_const.continuousOn.congr fun τ hτ ↦ by
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hτ) with h0 | hlt
      · dsimp [h₀]; rw [h0, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      · dsimp [h₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)])
    (((continuous_rightDecayCutoff s).continuousOn.mul ((ODE.historySlice_continuousOn
        hu_sol.1 le_rfl).norm.inv₀ fun τ hτ ↦ (hu_pos τ hτ).ne')).congr
      fun τ hτ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ h)
  have hh₀_nonneg : ∀ τ, 0 ≤ h₀ τ := fun τ ↦ by
    dsimp [h₀]; split_ifs <;>
      exact mul_nonneg (rightDecayCutoff_nonneg _ _) (inv_nonneg.mpr (norm_nonneg _))
  have hh₀_zero_ge : ∀ τ ≥ s + 1, h₀ τ = 0 := fun τ hτ ↦ by
    simp [h₀, (by linarith : 0 ≤ τ), ψ, rightDecayCutoff_of_ge s hτ]
  let F : ℝ → ℝ := fun t ↦ ∫ τ in 0..t, h₀ τ
  have hF_deriv : ∀ t, HasDerivAt F (h₀ t) t := fun t ↦
    (hh₀_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  let χ : ℝ → ℝ := fun t ↦ F (s + 1) - F (max t 0)
  have hχ_zero_ge : ∀ {t : ℝ}, s + 1 ≤ t → χ t = 0 := fun {t} ht ↦ by
    dsimp [χ, F]; rw [max_eq_left (by linarith)]
    have hsub := integral_sub_eq_of_continuous hh₀_cont 0 (s + 1) t
    have h0 : ∫ τ in (s + 1)..t, h₀ τ = 0 :=
      integral_eq_zero_of_Icc fun τ hτ ↦ hh₀_zero_ge τ (Set.uIcc_of_le ht ▸ hτ).1
    linarith
  have hχ_nonneg : ∀ t, 0 ≤ χ t := fun t ↦ by
    rcases le_or_gt (max t 0) (s + 1) with hle | hge
    · have hsub := integral_sub_eq_of_continuous hh₀_cont 0 (max t 0) (s + 1)
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hle fun τ _ ↦ hh₀_nonneg τ
      dsimp [χ, F]; linarith
    · rw [hχ_zero_ge (by rcases max_choice t 0 with h | h <;> linarith)]
  have hχ_le : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → χ t₂ ≤ χ t₁ := fun {t₁ t₂} h12 ↦ by
    have hsub := integral_sub_eq_of_continuous hh₀_cont 0 (max t₁ 0) (max t₂ 0)
    have hnn := intervalIntegral.integral_nonneg (μ := volume) (max_le_max_right 0 h12)
      fun τ _ ↦ hh₀_nonneg τ
    dsimp [χ, F]; linarith
  have hχ_of_le_zero : ∀ {t : ℝ}, t ≤ 0 → χ t = χ 0 := fun ht ↦ by simp [χ, max_eq_right ht]
  have hχ_cont : Continuous χ := continuous_const.sub
    ((continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t).continuousAt).comp
      (continuous_id.max continuous_const))
  let x : ℝ → E := fun t ↦ χ t • u t
  let z : ℝ → E := fun t ↦
    L t (χ t • ODE.historySlice r u t - ODE.historySlice r x t) - h₀ t • u t
  have hx_cont : ContinuousOn x (Set.Ici (-r)) :=
    hχ_cont.continuousOn.smul (by simpa only [zero_sub] using hu_sol.1)
  have hx_init : ODE.historySlice r x 0 ∈ U₀ := by
    have heq : ODE.historySlice r x 0 = χ 0 • φ₀ := by
      ext θ
      rw [ODE.historySlice_apply (hx_cont.mono (by rw [zero_sub]; exact Set.Icc_subset_Ici_self)),
        ContinuousMap.smul_apply, ← hu_init, ODE.historySlice_apply
          (by simpa only [zero_sub] using hu_sol.1.mono Set.Icc_subset_Ici_self)]
      dsimp [x, u]; rw [zero_add, hχ_of_le_zero θ.2.2]
    rw [heq]; exact U₀.smul_mem _ hφ₀
  have hx_bdd : ∃ K_x : ℝ, ∀ t ≥ -r, ‖x t‖ ≤ K_x := by
    obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.image_of_continuousOn
      (hx_cont.mono Set.Icc_subset_Ici_self).norm :
        IsCompact (_ '' Set.Icc (-r) (s + 1))).bddAbove
    refine ⟨max K₀ 0, fun t ht ↦ ?_⟩
    rcases le_total t (s + 1) with hle | hge
    · exact (hK₀ ⟨t, ⟨ht, hle⟩, rfl⟩).trans (le_max_left _ _)
    · simp only [x, hχ_zero_ge hge, zero_smul, norm_zero]; exact le_max_right _ _
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    (hL.clm_apply ((hχ_cont.continuousOn.smul (ODE.historySlice_continuousOn hu_sol.1 le_rfl)).sub
      (ODE.historySlice_continuousOn (by simpa only [zero_sub] using hx_cont) le_rfl))).sub
      (hh₀_cont.continuousOn.smul (hu_sol.1.mono (Set.Ici_subset_Ici.mpr (by linarith [hr] :
        0 - r ≤ 0))))
  have hx_sol : ODE.IsNonhomDelaySolOn r L z 0 x := by
    refine ⟨by simpa only [zero_sub] using hx_cont, fun t ht ↦ ?_⟩
    have hχ_d : HasDerivWithinAt χ (-h₀ t) (Set.Ici 0) t := by
      have h1 : HasDerivWithinAt (fun τ ↦ F (s + 1) - F τ) (-h₀ t) (Set.Ici 0) t := by
        simpa using ((hasDerivAt_const t (F (s + 1))).fun_sub (hF_deriv t)).hasDerivWithinAt
      exact h1.congr (fun τ hτ ↦ by dsimp [χ]; rw [max_eq_left (Set.mem_Ici.mp hτ)])
        (by dsimp [χ]; rw [max_eq_left ht])
    convert hχ_d.fun_smul (hu_sol.hasDerivWithinAt ht) using 1
    dsimp [z, u]; simp only [map_sub, map_smul]; module
  have hz_bdd : ∀ t ≥ 0, ‖z t‖ ≤ M * Q' * r + 1 := fun t ht ↦ by
    have hu_icc_t : ContinuousOn u (Set.Icc (t - r) t) :=
      hu_sol.1.mono (Set.Icc_subset_Ici_self.trans
        (Set.Ici_subset_Ici.mpr (by linarith [ht] : 0 - r ≤ t - r)))
    have hcomm_norm : ‖χ t • ODE.historySlice r u t - ODE.historySlice r x t‖ ≤ Q' * r := by
      rw [ContinuousMap.norm_le _ (mul_nonneg hQ'.le hr)]
      intro θ
      rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ODE.historySlice_apply hu_icc_t,
        ODE.historySlice_apply (hx_cont.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr (by linarith [ht] : -r ≤ t - r))))]
      have hsub_eq : χ t • u (t + θ) - x (t + θ) = (χ t - χ (t + θ)) • u (t + θ) := by
        dsimp [x]; rw [← sub_smul]
      rw [hsub_eq, norm_smul, Real.norm_eq_abs]
      let a := max 0 (t + θ)
      have ha0 : 0 ≤ a := le_max_left 0 (t + θ)
      have hat : a ≤ t := max_le ht (by linarith [θ.2.2])
      have hdiff_eq : χ (t + θ) - χ t = ∫ τ in a..t, h₀ τ := by
        dsimp [χ, F]; rw [max_eq_left ht, max_comm]
        have hsub := integral_sub_eq_of_continuous hh₀_cont 0 a t; linarith
      have hneg_nn : 0 ≤ χ (t + θ) - χ t := by
        rw [hdiff_eq]
        exact intervalIntegral.integral_nonneg (μ := volume) hat fun τ _ ↦ hh₀_nonneg τ
      rw [abs_sub_comm, abs_of_nonneg hneg_nn, hdiff_eq]
      have hmono : ∫ τ in a..t, ‖u (t + θ)‖ * h₀ τ ≤ ∫ τ in a..t, Q' := by
        refine intervalIntegral.integral_mono_on hat
          ((continuous_const.mul hh₀_cont).intervalIntegrable _ _)
          intervalIntegrable_const fun τ hτ ↦ ?_
        have hτ0 : 0 ≤ τ := le_trans ha0 hτ.1
        have hut_bd : ‖u (t + θ)‖ ≤ Q' * ‖ODE.historySlice r u τ‖ := by
          have h1 : ‖u (t + θ)‖ ≤ ‖ODE.historySlice r u a‖ := by
            rcases le_total 0 (t + θ) with h | h
            · rw [show a = t + θ from max_eq_right h]
              exact ODE.norm_eval_le_norm_historySlice hr (hu_sol.1.mono
                (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))))
            · rw [show a = 0 from max_eq_left h]
              exact ODE.norm_mem_Icc_le_norm_historySlice
                (by simpa only [zero_sub] using hu_sol.1.mono Set.Icc_subset_Ici_self)
                ⟨by linarith [θ.2.1, ht], h⟩
          have hbd := hQ'_bd ha0 hτ.1 φ₀ hφ₀
          rw [ODE.delayEvolOp_apply hr ha0 hL φ₀, ODE.delayEvolOp_apply hr hτ0 hL φ₀] at hbd
          exact h1.trans hbd
        rw [show h₀ τ = ψ τ * ‖ODE.historySlice r u τ‖⁻¹ by simp [h₀, hτ0]]
        calc ‖u (t + θ)‖ * (ψ τ * ‖ODE.historySlice r u τ‖⁻¹)
            ≤ ‖u (t + θ)‖ * (1 * ‖ODE.historySlice r u τ‖⁻¹) := by
              gcongr; exact rightDecayCutoff_le_one s τ
          _ = ‖u (t + θ)‖ / ‖ODE.historySlice r u τ‖ := by rw [one_mul, div_eq_mul_inv]
          _ ≤ Q' := (div_le_iff₀ (hu_pos τ hτ0)).mpr hut_bd
      calc (∫ τ in a..t, h₀ τ) * ‖u (t + θ)‖
          = ∫ τ in a..t, ‖u (t + θ)‖ * h₀ τ := by
            rw [mul_comm, ← intervalIntegral.integral_const_mul]
        _ ≤ ∫ τ in a..t, Q' := hmono
        _ = (t - a) * Q' := by simp [smul_eq_mul]
        _ ≤ Q' * r := (mul_le_mul_of_nonneg_right
            (by linarith [le_max_right 0 (t + θ), θ.2.1]) hQ'.le).trans_eq (mul_comm _ _)
    have hht_le : ‖h₀ t • u t‖ ≤ 1 := by
      have hut_le := ODE.norm_eval_le_norm_historySlice hr hu_icc_t
      rw [norm_smul, Real.norm_of_nonneg (hh₀_nonneg t),
        show h₀ t = ψ t * ‖ODE.historySlice r u t‖⁻¹ by simp [h₀, ht]]
      calc ψ t * ‖ODE.historySlice r u t‖⁻¹ * ‖u t‖
          ≤ 1 * ‖ODE.historySlice r u t‖⁻¹ * ‖ODE.historySlice r u t‖ := by
            gcongr; exact rightDecayCutoff_le_one s t
        _ = 1 := by rw [one_mul, inv_mul_cancel₀ (hu_pos t ht).ne']
    have hLz_le : ‖L t (χ t • ODE.historySlice r u t - ODE.historySlice r x t)‖ ≤ M * Q' * r :=
      ((L t).le_opNorm _).trans
        ((mul_le_mul (hLM t ht) hcomm_norm (norm_nonneg _) hM0).trans_eq (by ring))
    exact (norm_sub_le _ _).trans (add_le_add hLz_le hht_le)
  have hx_bound := norm_le_of_isNonhomDelaySolOn_mem_compl hperron hz_cont hz_bdd hx_sol
    hx_init hx_bdd
  have hx_t₀_norm : ‖ODE.historySlice r x t₀‖ ≤ A * (M * Q' * r + 1) :=
    ODE.norm_historySlice_le (r := r) (t := t₀) (mul_nonneg hA.le (by positivity))
      (hx_cont.mono (Set.Icc_subset_Ici_self.trans
        (Set.Ici_subset_Ici.mpr (by linarith [ht₀] : -r ≤ t₀ - r))))
      fun ξ hξ ↦ hx_bound ξ (by linarith [hξ.1, ht₀])
  have hχ_u_le_x : χ t₀ * ‖ODE.historySlice r u t₀‖ ≤ ‖ODE.historySlice r x t₀‖ := by
    have hu_icc_t₀ : ContinuousOn u (Set.Icc (t₀ - r) t₀) := hu_sol.1.mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith [ht₀])))
    have hx_icc_t₀ : ContinuousOn x (Set.Icc (t₀ - r) t₀) := hx_cont.mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith [ht₀] : -r ≤ t₀ - r)))
    rw [← Real.norm_of_nonneg (hχ_nonneg t₀), ← norm_smul,
      ContinuousMap.norm_le _ (norm_nonneg _)]
    intro θ
    rw [ContinuousMap.smul_apply, ODE.historySlice_apply hu_icc_t₀, norm_smul,
      Real.norm_of_nonneg (hχ_nonneg t₀)]
    calc χ t₀ * ‖u (t₀ + θ)‖
        ≤ χ (t₀ + θ) * ‖u (t₀ + θ)‖ :=
          mul_le_mul_of_nonneg_right (hχ_le (by linarith [θ.2.2])) (norm_nonneg _)
      _ = ‖ODE.historySlice r x t₀ θ‖ := by
          rw [← Real.norm_of_nonneg (hχ_nonneg (t₀ + θ)), ← norm_smul,
            ODE.historySlice_apply hx_icc_t₀]
      _ ≤ ‖ODE.historySlice r x t₀‖ := ContinuousMap.norm_coe_le_norm _ θ
  have hs_pos : 0 < ‖ODE.historySlice r u s‖ := hu_pos s hs0
  have hχ_low : (s - t₀) / (Q' * ‖ODE.historySlice r u s‖) ≤ χ t₀ := by
    have hsub : ∫ τ in t₀..s, h₀ τ ≤ χ t₀ := by
      dsimp [χ, F]; rw [max_eq_left ht₀]
      have h1 := integral_sub_eq_of_continuous hh₀_cont 0 t₀ (s + 1)
      have h2 := integral_sub_eq_of_continuous hh₀_cont t₀ s (s + 1)
      have hnn := intervalIntegral.integral_nonneg (μ := volume)
        (by linarith : s ≤ s + 1) fun τ _ ↦ hh₀_nonneg τ
      linarith
    have hmono : (s - t₀) * (Q' * ‖ODE.historySlice r u s‖)⁻¹ ≤ ∫ τ in t₀..s, h₀ τ := by
      rw [show (s - t₀) * (Q' * ‖ODE.historySlice r u s‖)⁻¹ =
          ∫ _ in t₀..s, (Q' * ‖ODE.historySlice r u s‖)⁻¹ by simp [smul_eq_mul]; ring]
      refine intervalIntegral.integral_mono_on (μ := volume) hts_le intervalIntegrable_const
        (hh₀_cont.intervalIntegrable t₀ s) fun τ hτ ↦ ?_
      have hτ0 : 0 ≤ τ := le_trans ht₀ hτ.1
      have hu_bd : ‖ODE.historySlice r u τ‖ ≤ Q' * ‖ODE.historySlice r u s‖ := by
        have h := hQ'_bd hτ0 hτ.2 φ₀ hφ₀
        rwa [ODE.delayEvolOp_apply hr hτ0 hL φ₀, ODE.delayEvolOp_apply hr hs0 hL φ₀] at h
      rw [show h₀ τ = ‖ODE.historySlice r u τ‖⁻¹ by
        simp [h₀, hτ0, ψ, rightDecayCutoff_of_le s hτ.2]]
      exact (inv_le_inv₀ (mul_pos hQ' hs_pos) (hu_pos τ hτ0)).mpr hu_bd
    rw [div_eq_mul_inv]; exact hmono.trans hsub
  have hprod_lt : (s - t₀) / (Real.exp 1 * Q') < ‖ODE.historySlice r x t₀‖ := by
    rw [ODE.delayEvolOp_apply hr ht₀ hL φ₀, ODE.delayEvolOp_apply hr hs0 hL φ₀] at hlow
    have hpos_χ : 0 < (s - t₀) / (Q' * ‖ODE.historySlice r u s‖) :=
      div_pos (by linarith) (mul_pos hQ' hs_pos)
    have h1 := (mul_lt_mul_of_pos_right hlow hpos_χ).trans_le
      (mul_le_mul_of_nonneg_left hχ_low (norm_nonneg _))
    have hid : (1 / Real.exp 1) * ‖ODE.historySlice r u s‖ *
        ((s - t₀) / (Q' * ‖ODE.historySlice r u s‖)) = (s - t₀) / (Real.exp 1 * Q') := by
      field_simp [hs_pos.ne', (Real.exp_pos 1).ne', hQ'.ne']
    linarith [hid, mul_comm (χ t₀) ‖ODE.historySlice r u t₀‖, hχ_u_le_x]
  have hmul := (div_lt_iff₀ (mul_pos (Real.exp_pos 1) hQ')).mp
    (lt_of_lt_of_le hprod_lt hx_t₀_norm)
  linarith [show A * (M * Q' * r + 1) * (Real.exp 1 * Q') =
    Real.exp 1 * A * Q' * (M * Q' * r + 1) by ring]

/-- **Exponential decay backward along the unstable subspaces** (`Claim \ref{exp est unstable}`):
there exist $D', \lambda' > 0$ such that
$\|T(t, 0)\phi_0\| \le D' e^{-\lambda' (s - t)} \|T(s, 0)\phi_0\|$ for all $0 \le t \le s$ and
$\phi_0 \in \mathcal{U}_0$. -/
theorem exists_unstable_exp_decay {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L) (hshad : IsShadowable r L)
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀)
    (hU₀ : IsClosed (U₀ : Set C(Set.Icc (-r) (0 : ℝ), E))) :
    ∃ D' lam' : ℝ, 0 < D' ∧ 0 < lam' ∧
      ∀ ⦃t s : ℝ⦄, 0 ≤ t → t ≤ s → ∀ φ₀ ∈ U₀,
        ‖ODE.delayEvolOp r L t 0 φ₀‖ ≤ D' * Real.exp (-lam' * (s - t)) *
          ‖ODE.delayEvolOp r L s 0 φ₀‖ := by
  obtain ⟨M, hM0, hLM⟩ := hUb.exists_nonneg
  obtain ⟨A, hA_pos, hperron⟩ :=
    perron_unique_bounded_sol_and_bound_on hr hL hshad hcompl hU₀
  obtain ⟨Q', hQ'_pos, hQ'_bd⟩ := exists_unstable_backward_bound hr hL hUb hshad hcompl hU₀
  let N' : ℝ := Real.exp 1 * A * Q' * (M * Q' * r + 1) + 1
  have hN'_pos : 0 < N' := by positivity
  have hstep : ∀ (k : ℕ) {t : ℝ} (ht : 0 ≤ t) {φ₀ : C(Set.Icc (-r) (0 : ℝ), E)}, φ₀ ∈ U₀ →
      ‖ODE.delayEvolOp r L t 0 φ₀‖ ≤ Real.exp (-(k : ℝ)) *
        ‖ODE.delayEvolOp r L (t + k * N') 0 φ₀‖ := by
    intro k
    induction k with
    | zero => intro t _ φ₀ _; simp
    | succ k ih =>
      intro t ht φ₀ hφ₀
      have hkN_nn : 0 ≤ (k : ℝ) * N' := mul_nonneg (Nat.cast_nonneg k) hN'_pos.le
      have h1 := ih ht hφ₀
      have h2 := unstable_step_contraction hr hM0 hA_pos hQ'_pos hL hLM hQ'_bd hperron
        (by linarith : 0 ≤ t + k * N')
        (by push_cast; linarith : t + k * N' + N' ≤ t + (k + 1 : ℕ) * N') hφ₀
      calc ‖ODE.delayEvolOp r L t 0 φ₀‖
          ≤ Real.exp (-(k : ℝ)) * ‖ODE.delayEvolOp r L (t + k * N') 0 φ₀‖ := h1
        _ ≤ Real.exp (-(k : ℝ)) *
            ((1 / Real.exp 1) * ‖ODE.delayEvolOp r L (t + (k + 1 : ℕ) * N') 0 φ₀‖) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp (-((k + 1 : ℕ) : ℝ)) *
            ‖ODE.delayEvolOp r L (t + (k + 1 : ℕ) * N') 0 φ₀‖ := by
            push_cast; simp only [neg_add, Real.exp_add, Real.exp_neg, one_div]; ring
  refine ⟨Real.exp 1 * Q', 1 / N', mul_pos (Real.exp_pos 1) hQ'_pos, div_pos zero_lt_one hN'_pos,
    fun {t s} ht hts φ₀ hφ₀ ↦ ?_⟩
  let k : ℕ := Nat.floor ((s - t) / N')
  have hkn : (k : ℝ) * N' ≤ s - t :=
    (le_div_iff₀ hN'_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hts) hN'_pos.le))
  have hlt : (s - t) / N' < (k : ℝ) + 1 := Nat.lt_floor_add_one ((s - t) / N')
  have h1 := hstep k ht hφ₀
  have h2 := hQ'_bd (by linarith [mul_nonneg (Nat.cast_nonneg k) hN'_pos.le] : 0 ≤ t + k * N')
    (by linarith : t + k * N' ≤ s) φ₀ hφ₀
  have hexp_k : Real.exp (-(k : ℝ)) ≤ Real.exp 1 * Real.exp (-(1 / N') * (s - t)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [show -(1 / N') * (s - t) = -((s - t) / N') by ring])
  calc ‖ODE.delayEvolOp r L t 0 φ₀‖
      ≤ Real.exp (-(k : ℝ)) * ‖ODE.delayEvolOp r L (t + k * N') 0 φ₀‖ := h1
    _ ≤ Real.exp (-(k : ℝ)) * (Q' * ‖ODE.delayEvolOp r L s 0 φ₀‖) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ ≤ Real.exp 1 * Real.exp (-(1 / N') * (s - t)) * (Q' * ‖ODE.delayEvolOp r L s 0 φ₀‖) :=
        mul_le_mul_of_nonneg_right hexp_k (mul_nonneg hQ'_pos.le (norm_nonneg _))
    _ = Real.exp 1 * Q' * Real.exp (-(1 / N') * (s - t)) * ‖ODE.delayEvolOp r L s 0 φ₀‖ := by
        ring

end UnstableEstimates

section ProjectionBoundsAndDichotomyEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Uniform boundedness of splitting projections** (`Claim \ref{Claim: projectionsbounded}`,
following `[MRS, Lemma 4.2]`): there exists $C_P > 0$ such that $\|P(t)\| \le C_P$ for all
$t \ge 0$. -/
theorem exists_uniform_bound_dichotomyProj {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L) (hshad : IsShadowable r L)
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀_fd : FiniteDimensional ℝ U₀) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ t ≥ 0, ‖dichotomyProj r L U₀ t‖ ≤ C_P := by
  obtain ⟨M, _, hLM⟩ := hUb.exists_nonneg
  obtain ⟨K, a, hK_pos, ha_pos, hT_exp⟩ := ODE.exists_exp_bound_delayEvolOp hr hL hLM
  have hU₀_closed : IsClosed (U₀ : Set C(Set.Icc (-r) (0 : ℝ), E)) :=
    U₀.isClosed_of_finiteDimensional
  obtain ⟨D, lam, hD_pos, hlam_pos, hS_exp⟩ :=
    exists_stable_exp_decay hr hL hUb hshad hcompl hU₀_closed
  obtain ⟨D', lam', hD'_pos, hlam'_pos, hU_exp⟩ :=
    exists_unstable_exp_decay hr hL hUb hshad hcompl hU₀_closed
  let h₀ : ℝ := max 0 (Real.log (D' * (D + 1)) / lam')
  have hh₀_nonneg : 0 ≤ h₀ := le_max_left _ _
  have hgap : 1 ≤ (1 / D') * Real.exp (lam' * h₀) - D * Real.exp (-lam * h₀) := by
    have hexp1 : D' * (D + 1) ≤ Real.exp (lam' * h₀) := by
      rw [← Real.exp_log (by positivity : 0 < D' * (D + 1))]
      exact Real.exp_le_exp.mpr (((div_le_iff₀ hlam'_pos).mp (le_max_right _ _)).trans_eq
        (mul_comm _ _))
    have hterm1 : D + 1 ≤ (1 / D') * Real.exp (lam' * h₀) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hD'_pos]; nlinarith
    have hterm2 : D * Real.exp (-lam * h₀) ≤ D :=
      mul_le_of_le_one_right hD_pos.le (Real.exp_le_one_iff.mpr (by nlinarith))
    linarith
  let C_P : ℝ := 1 + K * Real.exp (a * h₀) + D * Real.exp (-lam * h₀)
  have hC_P_pos : 0 < C_P := by positivity
  refine ⟨C_P, hC_P_pos, fun t ht ↦
    ContinuousLinearMap.opNorm_le_bound _ hC_P_pos.le fun φ ↦ ?_⟩
  let p := dichotomyProj r L U₀ t φ
  let q := φ - p
  have hp_mem : p ∈ stableSubspace r L t :=
    dichotomyProj_apply_mem_stableSubspace hr hL hshad hcompl hU₀_fd ht φ
  have hq_mem : q ∈ unstableSubspace r L U₀ t := by
    simpa [q, p] using sub_dichotomyProj_apply_mem_unstableSubspace hr hL hshad hcompl hU₀_fd ht φ
  obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := mem_unstableSubspace_iff.mp hq_mem
  have hTp : ‖ODE.delayEvolOp r L (t + h₀) t p‖ ≤ D * Real.exp (-lam * h₀) * ‖p‖ := by
    simpa [add_sub_cancel_left] using hS_exp (t := t + h₀) (s := t) ht (by linarith) p hp_mem
  have hTq : (1 / D') * Real.exp (lam' * h₀) * ‖q‖ ≤ ‖ODE.delayEvolOp r L (t + h₀) t q‖ := by
    have hcomp := DFunLike.congr_fun
      (ODE.delayEvolOp_comp hr ht (by linarith : t ≤ t + h₀) hL) q₀
    rw [ContinuousLinearMap.comp_apply, hq₀_eq] at hcomp
    have hUbd := hU_exp (t := t) (s := t + h₀) ht (by linarith) q₀ hq₀_mem
    rw [hq₀_eq, ← hcomp, add_sub_cancel_left] at hUbd
    calc (1 / D') * Real.exp (lam' * h₀) * ‖q‖
        ≤ (1 / D') * Real.exp (lam' * h₀) *
            (D' * Real.exp (-lam' * h₀) * ‖ODE.delayEvolOp r L (t + h₀) t q‖) := by gcongr
      _ = ‖ODE.delayEvolOp r L (t + h₀) t q‖ := by
          rw [neg_mul, Real.exp_neg]; field_simp [hD'_pos.ne', (Real.exp_pos _).ne']
  have hTφ : ‖ODE.delayEvolOp r L (t + h₀) t φ‖ ≤ K * Real.exp (a * h₀) * ‖φ‖ :=
    ((ODE.delayEvolOp r L (t + h₀) t).le_opNorm φ).trans (mul_le_mul_of_nonneg_right
      (by simpa [add_sub_cancel_left] using hT_exp (t := t + h₀) (s := t) ht (by linarith))
      (norm_nonneg φ))
  have htri : ‖ODE.delayEvolOp r L (t + h₀) t q‖ - ‖ODE.delayEvolOp r L (t + h₀) t p‖ ≤
      ‖ODE.delayEvolOp r L (t + h₀) t φ‖ := by
    have hsub : ODE.delayEvolOp r L (t + h₀) t q =
        ODE.delayEvolOp r L (t + h₀) t φ - ODE.delayEvolOp r L (t + h₀) t p := by
      rw [show φ = q + p by dsimp [q]; abel, map_add, add_sub_cancel_right]
    have hns := norm_sub_le (ODE.delayEvolOp r L (t + h₀) t φ) (ODE.delayEvolOp r L (t + h₀) t p)
    rw [← hsub] at hns; linarith
  have hp_le : ‖p‖ ≤ ‖φ‖ + ‖q‖ := by
    rw [show p = φ - q by dsimp [q]; abel]; exact norm_sub_le φ q
  have hq_le : ‖q‖ ≤ (K * Real.exp (a * h₀) + D * Real.exp (-lam * h₀)) * ‖φ‖ := by
    have h1 := mul_le_mul_of_nonneg_left hp_le
      (mul_nonneg hD_pos.le (Real.exp_pos (-lam * h₀)).le)
    exact (le_mul_of_one_le_left (norm_nonneg q) hgap).trans (by linarith)
  calc ‖p‖ ≤ ‖φ‖ + ‖q‖ := hp_le
    _ ≤ ‖φ‖ + (K * Real.exp (a * h₀) + D * Real.exp (-lam * h₀)) * ‖φ‖ := by gcongr
    _ = C_P * ‖φ‖ := by dsimp [C_P]; ring

/-- **Combined forward and backward exponential dichotomy estimates** for `dichotomyProj r L U₀`:
combines Claims `exp est stable`, `exp est unstable`, and `Claim: projectionsbounded` into
uniform exponential bounds for both $T(t, s) P(s)$ ($s \le t$) and
$T_{\mathrm{back}}(t, s) (\mathrm{Id} - P(s))$ ($t \le s$). -/
theorem exists_dichotomyProj_exp_estimates {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hUb : IsUniformlyBounded L) (hshad : IsShadowable r L)
    {U₀ : Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E)}
    (hcompl : IsCompl (stableSubspace r L 0) U₀) (hU₀_fd : FiniteDimensional ℝ U₀) :
    ∃ D lam : ℝ, 0 < D ∧ 0 < lam ∧
      (∀ ⦃t s : ℝ⦄, 0 ≤ s → s ≤ t →
        ‖(ODE.delayEvolOp r L t s).comp (dichotomyProj r L U₀ s)‖ ≤
          D * Real.exp (-lam * (t - s))) ∧
      (∀ ⦃t s : ℝ⦄, 0 ≤ t → t ≤ s →
        ‖(Dynamics.contEvolBack (ODE.delayEvolOp r L) (dichotomyProj r L U₀) t s).comp
            (ContinuousLinearMap.id ℝ _ - dichotomyProj r L U₀ s)‖ ≤
          D * Real.exp (-lam * (s - t))) := by
  have hU₀_closed : IsClosed (U₀ : Set C(Set.Icc (-r) (0 : ℝ), E)) :=
    U₀.isClosed_of_finiteDimensional
  obtain ⟨D₁, lam₁, hD₁_pos, hlam₁_pos, hS_exp⟩ :=
    exists_stable_exp_decay hr hL hUb hshad hcompl hU₀_closed
  obtain ⟨D₂, lam₂, hD₂_pos, hlam₂_pos, hU_exp⟩ :=
    exists_unstable_exp_decay hr hL hUb hshad hcompl hU₀_closed
  obtain ⟨C_P, hC_P_pos, hP_bd⟩ :=
    exists_uniform_bound_dichotomyProj hr hL hUb hshad hcompl hU₀_fd
  let D := max (D₁ * C_P) (D₂ * (1 + C_P))
  let lam := min lam₁ lam₂
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos hD₁_pos hC_P_pos) (le_max_left _ _)
  have hlam_pos : 0 < lam := lt_min hlam₁_pos hlam₂_pos
  refine ⟨D, lam, hD_pos, hlam_pos, fun {t s} hs hst ↦ ?_, fun {t s} ht hts ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD_pos.le (Real.exp_pos _).le)
      fun φ ↦ ?_
    rw [ContinuousLinearMap.comp_apply]
    have hPφ := dichotomyProj_apply_mem_stableSubspace hr hL hshad hcompl hU₀_fd hs φ
    have h2 : ‖dichotomyProj r L U₀ s φ‖ ≤ C_P * ‖φ‖ :=
      ((dichotomyProj r L U₀ s).le_opNorm φ).trans
        (mul_le_mul_of_nonneg_right (hP_bd s hs) (norm_nonneg φ))
    have hexp : Real.exp (-lam₁ * (t - s)) ≤ Real.exp (-lam * (t - s)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left lam₁ lam₂, sub_nonneg.mpr hst])
    calc ‖ODE.delayEvolOp r L t s (dichotomyProj r L U₀ s φ)‖
        ≤ D₁ * Real.exp (-lam₁ * (t - s)) * ‖dichotomyProj r L U₀ s φ‖ := hS_exp hs hst _ hPφ
      _ ≤ D₁ * Real.exp (-lam₁ * (t - s)) * (C_P * ‖φ‖) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hD₁_pos.le (Real.exp_pos _).le)
      _ = (D₁ * C_P) * Real.exp (-lam₁ * (t - s)) * ‖φ‖ := by ring
      _ ≤ D * Real.exp (-lam * (t - s)) * ‖φ‖ := by gcongr; exact le_max_left _ _
  · have hs : 0 ≤ s := le_trans ht hts
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD_pos.le (Real.exp_pos _).le)
      fun φ ↦ ?_
    rw [ContinuousLinearMap.comp_apply]
    let q :=
      (ContinuousLinearMap.id ℝ C(Set.Icc (-r) (0 : ℝ), E) - dichotomyProj r L U₀ s) φ
    let w := Dynamics.contEvolBack (ODE.delayEvolOp r L) (dichotomyProj r L U₀) t s q
    have hw_ker : w ∈ unstableSubspace r L U₀ t := by
      rw [← ker_dichotomyProj hr hL hshad hcompl hU₀_fd ht]
      exact Dynamics.contEvolBack_apply_mem_ker _ _ t s q
    obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := mem_unstableSubspace_iff.mp hw_ker
    have hw_fwd : ODE.delayEvolOp r L s t w = q := by
      have h1 := Dynamics.apply_contEvolBack (isIdempotentElem_dichotomyProj r L U₀ s)
        (restrictsToKerEquiv_delayEvolOp_dichotomyProj hr hL hshad hcompl hU₀_fd ht hts) q
      have hPq : dichotomyProj r L U₀ s q = 0 := LinearMap.mem_ker.mp <| by
        rw [ker_dichotomyProj hr hL hshad hcompl hU₀_fd hs]
        simpa [q] using
          sub_dichotomyProj_apply_mem_unstableSubspace hr hL hshad hcompl hU₀_fd hs φ
      simpa [hPq] using h1
    have hcomp := DFunLike.congr_fun (ODE.delayEvolOp_comp hr ht hts hL) w₀
    rw [ContinuousLinearMap.comp_apply, hw₀_eq, hw_fwd] at hcomp
    have hUbd := hU_exp ht hts w₀ hw₀_mem
    rw [hw₀_eq, ← hcomp] at hUbd
    have hq_norm : ‖q‖ ≤ (1 + C_P) * ‖φ‖ := by
      change ‖φ - dichotomyProj r L U₀ s φ‖ ≤ (1 + C_P) * ‖φ‖
      calc ‖φ - dichotomyProj r L U₀ s φ‖
          ≤ ‖φ‖ + ‖dichotomyProj r L U₀ s φ‖ := norm_sub_le _ _
        _ ≤ ‖φ‖ + C_P * ‖φ‖ := add_le_add le_rfl (((dichotomyProj r L U₀ s).le_opNorm φ).trans
            (mul_le_mul_of_nonneg_right (hP_bd s hs) (norm_nonneg φ)))
        _ = (1 + C_P) * ‖φ‖ := by ring
    have hexp : Real.exp (-lam₂ * (s - t)) ≤ Real.exp (-lam * (s - t)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right lam₁ lam₂, sub_nonneg.mpr hts])
    calc ‖w‖
        ≤ D₂ * Real.exp (-lam₂ * (s - t)) * ‖q‖ := hUbd
      _ ≤ D₂ * Real.exp (-lam₂ * (s - t)) * ((1 + C_P) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left hq_norm (mul_nonneg hD₂_pos.le (Real.exp_pos _).le)
      _ = (D₂ * (1 + C_P)) * Real.exp (-lam₂ * (s - t)) * ‖φ‖ := by ring
      _ ≤ D * Real.exp (-lam * (s - t)) * ‖φ‖ := by gcongr; exact le_max_right _ _

end ProjectionBoundsAndDichotomyEstimates

end Papers.arxiv_2401_10764

end
