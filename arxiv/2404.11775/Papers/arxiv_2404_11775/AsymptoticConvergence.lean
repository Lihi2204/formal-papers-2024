module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11775.ConservationLaws
public import Papers.arxiv_2404_11775.RelaxationMatching

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Minimum-Temperature Monotonicity and Asymptotic Equilibrium Convergence

Positivity of `mixtureTheta` under physical bounds, minimum-temperature derivative nonnegativity,
interval monotonicity of `min_i T_i(t)` and uniform lower temperature bounds, and exponential
convergence of species bulk velocities $\mathbf{u}_i(t) \to \mathbf{u}^\infty$ and temperatures
$T_i(t) \to T^\infty$ as $t \to \infty$ (`arXiv:2404.11775v1`, Section 3, Remark 3.8).

## Main declarations

* `Papers.arxiv_2404_11775.mixtureTheta_pos_of_admissible`: strict positivity of `mixtureTheta`
  under `IsPhysicallyAdmissibleParams`.
* `Papers.arxiv_2404_11775.derivWithin_temperature_min_nonneg`: nonnegativity of the time
  derivative of the instantaneously coolest species temperature.
* `Papers.arxiv_2404_11775.minTemperature_monotoneOn` and
  `Papers.arxiv_2404_11775.temperature_ge_min_initial`: monotonicity of `min_i T_i(t)` and
  uniform lower bound `min_j T_j(t₀) ≤ T_i(t)` on convex time intervals (Remark 3.8).
* `Papers.arxiv_2404_11775.tendsto_moments_equilibrium` and
  `Papers.arxiv_2404_11775.coulomb_mlb_tendsto_equilibrium`: global exponential convergence of
  $\mathbf{u}_i(t) \to \mathbf{u}^\infty$ and $T_i(t) \to T^\infty$ as $t \to \infty$ on
  `Set.Ici t₀` (for uniformly coupled symmetric M-LB trajectories and Coulomb M-LB trajectories).

## Source correspondence

* `main.tex` (`arXiv:2404.11775v1`), Section 3, Remark 3.8
  (lines 571–574).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775

open EuclideanSpace Filter InnerProductSpace MeasureTheory Real Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Mixture Positivity and Minimum-Temperature Monotonicity (Remark 3.8) -/

section MinimumTemperatureMonotonicity
variable {d N : ℕ}

/-- Under `0 < d`, `0 < m k`, admissible densities, and physical parameter bounds
`IsPhysicallyAdmissibleParams α β γ`, every mixture temperature `T_{i,j}` and thermal speed
`θ_{i,j} = T_{i,j} / m_i` is strictly positive. -/
theorem mixtureTheta_pos_of_admissible (hd : 0 < d) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {α β γ : Fin N → Fin N → ℝ} (hadm : IsPhysicallyAdmissibleParams α β γ)
    {g : Fin N → Vel d → ℝ} (hg : ∀ k, IsAdmissibleVelocityDensity d (g k)) (i j : Fin N) :
    let u := fun k ↦ bulkVelocity (m k) (g k)
    let T := fun k ↦ temperature d (m k) (g k)
    0 < mixtureTheta (m i) (mixtureTemperature d β γ u T i j) := by
  intro u T
  obtain ⟨_, ⟨hβ0, hβ1⟩, hγ0⟩ := (isPhysicallyAdmissibleParams_iff α β γ).mp hadm i j
  have hTi : 0 < T i := (hg i).temperature_pos hd (hm i)
  have hTj : 0 < T j := (hg j).temperature_pos hd (hm j)
  have hTij : 0 < mixtureTemperature d β γ u T i j := by
    rw [mixtureTemperature_def]
    have h1 : min (T i) (T j) * β i j ≤ T i * β i j :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hβ0
    have h2 : min (T i) (T j) * (1 - β i j) ≤ T j * (1 - β i j) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hβ1)
    have h3 : 0 ≤ (1 / (d : ℝ)) * γ i j * ‖u i - u j‖ ^ 2 := by positivity
    linarith [lt_min hTi hTj]
  rw [mixtureTheta_def]; exact div_pos hTij (hm i)

private lemma hasDerivWithinAt_temperature_of_admissible {I : Set ℝ}
    {f : Fin N → ℝ → Vel d → ℝ} {m : Fin N → ℝ} {lam α β γ : ℝ → Fin N → Fin N → ℝ}
    (hf_smooth : IsSmoothTimeEvolution d N I f) (hsol : IsMLBSolution I m lam α β γ f)
    (hd : 0 < d) (hm : ∀ i, 0 < m i)
    (hadm : ∀ s ∈ I, IsPhysicallyAdmissibleParams (α s) (β s) (γ s)) (i : Fin N)
    {t : ℝ} (ht_mem : t ∈ I) :
    let rhs : ℝ := (d : ℝ) * ∑ j : Fin N, numberDensity (f i t) * lam t i j * (1 - β t i j) *
        (temperature d (m j) (f j t) - temperature d (m i) (f i t)) +
      ∑ j : Fin N, numberDensity (f i t) * lam t i j * γ t i j *
        ‖bulkVelocity (m i) (f i t) - bulkVelocity (m j) (f j t)‖ ^ 2
    HasDerivWithinAt (fun s ↦ temperature d (m i) (f i s))
      (rhs / (((d : ℝ) / 2) * numberDensity (f i t))) I t := by
  have hθ : ∀ a b, ∀ s ∈ I, 0 < mixtureTheta (m a) (mixtureTemperature d (β s) (γ s)
      (fun k ↦ bulkVelocity (m k) (f k s)) (fun k ↦ temperature d (m k) (f k s)) a b) :=
    fun a b s hs ↦ mixtureTheta_pos_of_admissible hd hm (hadm s hs)
      (fun k ↦ hf_smooth.admissible k s hs) a b
  exact hasDerivWithinAt_temperature hf_smooth hsol hθ hd hm i ht_mem

/-- Minimum-temperature derivative nonnegativity (Remark 3.8): along a smooth admissible M-LB
solution on `I` under nonnegative collision rates and `IsPhysicallyAdmissibleParams`, any species
`i₀` attaining the instantaneous minimum temperature has
`0 ≤ derivWithin (fun s ↦ temperature d (m i₀) (f i₀ s)) I t`. -/
theorem derivWithin_temperature_min_nonneg {I : Set ℝ} {f : Fin N → ℝ → Vel d → ℝ}
    {m : Fin N → ℝ} {lam α β γ : ℝ → Fin N → Fin N → ℝ}
    (hf_smooth : IsSmoothTimeEvolution d N I f) (hsol : IsMLBSolution I m lam α β γ f)
    (hd : 0 < d) (hm : ∀ i, 0 < m i) {t : ℝ} (ht_mem : t ∈ I) (ht : UniqueDiffWithinAt ℝ I t)
    (hlam : ∀ i j, 0 ≤ lam t i j)
    (hadm : ∀ s ∈ I, IsPhysicallyAdmissibleParams (α s) (β s) (γ s)) {i₀ : Fin N}
    (hmin : ∀ j, temperature d (m i₀) (f i₀ t) ≤ temperature d (m j) (f j t)) :
    let rhs : ℝ := (d : ℝ) * ∑ j : Fin N, numberDensity (f i₀ t) * lam t i₀ j * (1 - β t i₀ j) *
        (temperature d (m j) (f j t) - temperature d (m i₀) (f i₀ t)) +
      ∑ j : Fin N, numberDensity (f i₀ t) * lam t i₀ j * γ t i₀ j *
        ‖bulkVelocity (m i₀) (f i₀ t) - bulkVelocity (m j) (f j t)‖ ^ 2
    HasDerivWithinAt (fun s ↦ temperature d (m i₀) (f i₀ s))
      (rhs / (((d : ℝ) / 2) * numberDensity (f i₀ t))) I t ∧
      0 ≤ derivWithin (fun s ↦ temperature d (m i₀) (f i₀ s)) I t := by
  intro rhs
  have hderiv :=
    hasDerivWithinAt_temperature_of_admissible hf_smooth hsol hd hm hadm i₀ ht_mem
  have hc_pos : 0 < ((d : ℝ) / 2) * numberDensity (f i₀ t) :=
    mul_pos (div_pos (Nat.cast_pos.mpr hd) zero_lt_two)
      (hf_smooth.admissible i₀ t ht_mem).numberDensity_pos
  have hrhs_nonneg : 0 ≤ rhs := by
    have hadm' := (isPhysicallyAdmissibleParams_iff (α t) (β t) (γ t)).mp (hadm t ht_mem) i₀
    have hn0 : 0 ≤ numberDensity (f i₀ t) :=
      (hf_smooth.admissible i₀ t ht_mem).numberDensity_pos.le
    refine add_nonneg (mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun j _ ↦ ?_))
      (Finset.sum_nonneg fun j _ ↦ ?_)
    · have h1β : 0 ≤ 1 - β t i₀ j := sub_nonneg.mpr (hadm' j).2.1.2
      have hTj : 0 ≤ temperature d (m j) (f j t) - temperature d (m i₀) (f i₀ t) :=
        sub_nonneg.mpr (hmin j)
      exact mul_nonneg (mul_nonneg (mul_nonneg hn0 (hlam i₀ j)) h1β) hTj
    · exact mul_nonneg (mul_nonneg (mul_nonneg hn0 (hlam i₀ j)) (hadm' j).2.2) (sq_nonneg _)
  exact ⟨hderiv, (hderiv.derivWithin ht).symm ▸ div_nonneg hrhs_nonneg hc_pos.le⟩

private lemma continuousOn_finset_inf' {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {K : Set ℝ} {φ : ι → ℝ → ℝ} (hcont : ∀ i ∈ S, ContinuousOn (φ i) K) :
    ContinuousOn (fun t ↦ S.inf' hS (fun i ↦ φ i t)) K := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa using hcont a (Finset.mem_insert_self a ∅)
    · have h_eq : (fun t ↦ (insert a s).inf' hS (fun i ↦ φ i t)) =
          fun t ↦ φ a t ⊓ s.inf' hs_ne (fun i ↦ φ i t) := by
        ext t; exact Finset.inf'_insert hs_ne (f := fun i ↦ φ i t)
      rw [h_eq]
      exact (hcont a (Finset.mem_insert_self a s)).inf
        (ih hs_ne fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))

private lemma monotoneOn_finset_inf'_of_min_hasDerivWithinAt_nonneg {I : Set ℝ}
    (hI : Convex ℝ I) (hN : 0 < N) {T T' : Fin N → ℝ → ℝ}
    (hderiv : ∀ i, ∀ s ∈ I, HasDerivWithinAt (T i) (T' i s) I s)
    (hmin_nonneg : ∀ s ∈ I, ∀ i, (∀ j, T i s ≤ T j s) → 0 ≤ T' i s) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    MonotoneOn (fun s ↦ Finset.univ.inf' hne (fun i ↦ T i s)) I := by
  intro hne a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  let φ : ℝ → ℝ := fun s ↦ Finset.univ.inf' hne (fun i ↦ T i s)
  have hIcc : Icc a b ⊆ I := hI.ordConnected.out ha hb
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    continuousOn_finset_inf' Finset.univ hne fun i _ s hs ↦
      (hderiv i s (hIcc hs)).continuousWithinAt.mono hIcc
  have h_eps : ∀ ε : ℝ, 0 < ε → φ a ≤ φ b + ε * (b - a) := by
    intro ε hε
    let g : ℝ → ℝ := fun s ↦ φ s + ε * (s - a)
    have hg_cont : ContinuousOn g (Icc a b) :=
      hφ_cont.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    obtain ⟨s₀, hs₀, hs₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hg_cont
    have hs₀_eq : s₀ = a := by
      by_contra hne_a
      have has₀ : a < s₀ := lt_of_le_of_ne hs₀.1 (Ne.symm hne_a)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (fun i ↦ T i s₀)
      have hmin_i₀ : ∀ j, T i₀ s₀ ≤ T j s₀ := fun j ↦
        hi₀ ▸ Finset.inf'_le (f := fun k ↦ T k s₀) (Finset.mem_univ j)
      have hT'_nonneg : 0 ≤ T' i₀ s₀ := hmin_nonneg s₀ (hIcc hs₀) i₀ hmin_i₀
      let h : ℝ → ℝ := fun s ↦ T i₀ s + ε * (s - a)
      have hh_deriv : HasDerivWithinAt h (T' i₀ s₀ + ε) I s₀ := by
        have hlin : HasDerivWithinAt (fun s ↦ ε * (s - a)) (ε * 1) I s₀ :=
          ((hasDerivWithinAt_id s₀ I).sub_const a).const_mul ε
        exact ((hderiv i₀ s₀ (hIcc hs₀)).fun_add hlin).congr_deriv (by ring)
      have hle_filt : 𝓝[<] s₀ ≤ 𝓝[I \ {s₀}] s₀ :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT has₀) fun s hs ↦
          ⟨hIcc ⟨hs.1.le, hs.2.le.trans hs₀.2⟩, hs.2.ne⟩)
      have htend : Tendsto (slope h s₀) (𝓝[<] s₀) (𝓝 (T' i₀ s₀ + ε)) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hh_deriv).mono_left hle_filt
      have hslope_le : ∀ᶠ s in 𝓝[<] s₀, slope h s₀ s ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT has₀] with s hs
        have hs_mem : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans hs₀.2⟩
        have hg_ge : g s₀ ≤ g s := hs₀_min hs_mem
        have hT_ge : φ s ≤ T i₀ s := Finset.inf'_le (f := fun k ↦ T k s) (Finset.mem_univ i₀)
        have hh_ge : h s₀ ≤ h s := by
          change φ s₀ + ε * (s₀ - a) ≤ φ s + ε * (s - a) at hg_ge
          dsimp [h]; linarith [hi₀]
        rw [slope_def_field]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh_ge) (sub_neg.mpr hs.2).le
      have h_le0 : T' i₀ s₀ + ε ≤ 0 := le_of_tendsto htend hslope_le
      linarith
    have hgb : g a ≤ g b := hs₀_eq ▸ hs₀_min ⟨hab, le_rfl⟩
    dsimp [g] at hgb; linarith
  by_contra hlt
  have hlt' : φ b < φ a := lt_of_not_ge hlt
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  have he := h_eps ((φ a - φ b) / (2 * (b - a))) (by positivity)
  have hcancel : (φ a - φ b) / (2 * (b - a)) * (b - a) = (φ a - φ b) / 2 := by
    field_simp [hba.ne']
  linarith

/-- Remark 3.8 (interval monotonicity of minimum temperature): along any smooth admissible M-LB
solution on a convex time set `I`, the minimum species temperature $t \mapsto \min_i T_i(t)$ is
monotone nondecreasing on `I`. -/
theorem minTemperature_monotoneOn {I : Set ℝ} (hI : Convex ℝ I) {f : Fin N → ℝ → Vel d → ℝ}
    {m : Fin N → ℝ} {lam α β γ : ℝ → Fin N → Fin N → ℝ}
    (hf_smooth : IsSmoothTimeEvolution d N I f) (hsol : IsMLBSolution I m lam α β γ f)
    (hd : 0 < d) (hN : 0 < N) (hm : ∀ i, 0 < m i) (hlam : ∀ s ∈ I, ∀ i j, 0 ≤ lam s i j)
    (hadm : ∀ s ∈ I, IsPhysicallyAdmissibleParams (α s) (β s) (γ s)) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    MonotoneOn (fun t ↦ Finset.univ.inf' hne (fun i ↦ temperature d (m i) (f i t))) I := by
  intro hne
  let T : Fin N → ℝ → ℝ := fun i s ↦ temperature d (m i) (f i s)
  let T' : Fin N → ℝ → ℝ := fun i s ↦
    ((d : ℝ) * ∑ j : Fin N, numberDensity (f i s) * lam s i j * (1 - β s i j) *
        (temperature d (m j) (f j s) - temperature d (m i) (f i s)) +
      ∑ j : Fin N, numberDensity (f i s) * lam s i j * γ s i j *
        ‖bulkVelocity (m i) (f i s) - bulkVelocity (m j) (f j s)‖ ^ 2) /
      (((d : ℝ) / 2) * numberDensity (f i s))
  refine monotoneOn_finset_inf'_of_min_hasDerivWithinAt_nonneg hI hN (T := T) (T' := T')
    (fun i s hs ↦ hasDerivWithinAt_temperature_of_admissible hf_smooth hsol hd hm hadm i hs)
    fun s hs i₀ hmin ↦ ?_
  have hc_pos : 0 < ((d : ℝ) / 2) * numberDensity (f i₀ s) :=
    mul_pos (div_pos (Nat.cast_pos.mpr hd) zero_lt_two)
      (hf_smooth.admissible i₀ s hs).numberDensity_pos
  have hadm' := (isPhysicallyAdmissibleParams_iff (α s) (β s) (γ s)).mp (hadm s hs) i₀
  have hn0 : 0 ≤ numberDensity (f i₀ s) := (hf_smooth.admissible i₀ s hs).numberDensity_pos.le
  refine div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun j _ ↦ ?_))
    (Finset.sum_nonneg fun j _ ↦ ?_)) hc_pos.le
  · exact mul_nonneg (mul_nonneg (mul_nonneg hn0 (hlam s hs i₀ j))
      (sub_nonneg.mpr (hadm' j).2.1.2)) (sub_nonneg.mpr (hmin j))
  · exact mul_nonneg (mul_nonneg (mul_nonneg hn0 (hlam s hs i₀ j)) (hadm' j).2.2) (sq_nonneg _)

/-- Uniform lower temperature bound (Remark 3.8): for any `t₀ ≤ t` in a convex time set `I`, every
species temperature satisfies $\min_j T_j(t_0) \le T_i(t)$. -/
theorem temperature_ge_min_initial {I : Set ℝ} (hI : Convex ℝ I) {f : Fin N → ℝ → Vel d → ℝ}
    {m : Fin N → ℝ} {lam α β γ : ℝ → Fin N → Fin N → ℝ}
    (hf_smooth : IsSmoothTimeEvolution d N I f) (hsol : IsMLBSolution I m lam α β γ f)
    (hd : 0 < d) (hN : 0 < N) (hm : ∀ i, 0 < m i) (hlam : ∀ s ∈ I, ∀ i j, 0 ≤ lam s i j)
    (hadm : ∀ s ∈ I, IsPhysicallyAdmissibleParams (α s) (β s) (γ s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hle : t₀ ≤ t) (i : Fin N) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    Finset.univ.inf' hne (fun j ↦ temperature d (m j) (f j t₀)) ≤ temperature d (m i) (f i t) :=
  (minTemperature_monotoneOn hI hf_smooth hsol hd hN hm hlam hadm ht₀ ht hle).trans
    (Finset.inf'_le (f := fun j ↦ temperature d (m j) (f j t)) (Finset.mem_univ i))

end MinimumTemperatureMonotonicity

/-! ### 2. Global Exponential Convergence to Equilibrium (Remark 3.8) -/

section AsymptoticEquilibriumConvergence
variable {d N : ℕ}

private lemma gronwall_exp_decay_nonneg {t₀ : ℝ} (k : ℝ) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Ici t₀, HasDerivWithinAt f (f' t) (Ici t₀) t)
    (h_ineq : ∀ t ∈ Ici t₀, f' t ≤ -k * f t) {t : ℝ} (ht : t ∈ Ici t₀) :
    f t ≤ f t₀ * Real.exp (-k * (t - t₀)) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (k * (s - t₀)) * f s
  have hg_deriv : ∀ s ∈ Ici t₀,
      HasDerivWithinAt g (Real.exp (k * (s - t₀)) * (k * f s + f' s)) (Ici t₀) s :=
    fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (k * (r - t₀)))
          (Real.exp (k * (s - t₀)) * (k * 1)) (Ici t₀) s :=
        (((hasDerivWithinAt_id s (Ici t₀)).sub_const t₀).const_mul k).exp
      exact (hexp.fun_mul (hf s hs)).congr_deriv (by ring)
  have hg_cont : ContinuousOn g (Ici t₀) := fun s hs ↦ (hg_deriv s hs).continuousWithinAt
  have hg_anti : AntitoneOn g (Ici t₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) hg_cont
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [h_ineq s (interior_subset hs)]))
  have hle : g t ≤ g t₀ := hg_anti (mem_Ici.mpr le_rfl) ht ht
  have hgt0 : g t₀ = f t₀ := by simp [g]
  rw [hgt0] at hle
  have hexp_pos : 0 < Real.exp (-k * (t - t₀)) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_right hle hexp_pos.le
  calc f t = g t * Real.exp (-k * (t - t₀)) := by
        dsimp [g]
        rw [mul_comm, ← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ f t₀ * Real.exp (-k * (t - t₀)) := this

private lemma tendsto_of_nonneg_le_exp_decay {t₀ C k : ℝ} (hk : 0 < k) {φ : ℝ → ℝ}
    (h_nonneg : ∀ t ∈ Ici t₀, 0 ≤ φ t)
    (h_bound : ∀ t ∈ Ici t₀, φ t ≤ C * Real.exp (-k * (t - t₀))) :
    Tendsto φ atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ k * t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨max 0 (B / k), fun t ht ↦ by
      have ht1 : B / k ≤ t := (le_max_right 0 (B / k)).trans ht
      calc B = k * (B / k) := by field_simp [hk.ne']
        _ ≤ k * t := mul_le_mul_of_nonneg_left ht1 hk.le⟩
  have hexp : Tendsto (fun t : ℝ ↦ (C * Real.exp (k * t₀)) * Real.exp (-(k * t))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).const_mul (C * Real.exp (k * t₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact h_nonneg t ht
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    refine (h_bound t ht).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma inner_sub_add_inner_sub_eq_neg_norm_sq (a b c : Vel d) :
    ⟪a - c, b - a⟫ + ⟪b - c, a - b⟫ = -‖a - b‖ ^ 2 := by
  have hb : b - c = (a - c) + (b - a) := by abel
  have ha : a - b = -(b - a) := by abel
  rw [hb, ha, inner_add_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_neg]
  ring

private lemma sum_sum_mul_norm_sub_sq_eq {ρ : Fin N → ℝ} {u : Fin N → Vel d} {u_inf : Vel d}
    (hmom : ∑ i : Fin N, ρ i • (u i - u_inf) = 0) :
    ∑ i : Fin N, ∑ j : Fin N, ρ i * ρ j * ‖u i - u j‖ ^ 2 =
      2 * (∑ k : Fin N, ρ k) * ∑ i : Fin N, ρ i * ‖u i - u_inf‖ ^ 2 := by
  have hid (i j : Fin N) : ρ i * ρ j * ‖u i - u j‖ ^ 2 =
      ρ j * (ρ i * ‖u i - u_inf‖ ^ 2) + ρ i * (ρ j * ‖u j - u_inf‖ ^ 2) -
        2 * ⟪ρ i • (u i - u_inf), ρ j • (u j - u_inf)⟫ := by
    rw [show u i - u j = (u i - u_inf) - (u j - u_inf) by abel, norm_sub_sq_real,
      real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show (∑ i : Fin N, ∑ j : Fin N, ρ j * (ρ i * ‖u i - u_inf‖ ^ 2)) =
      (∑ j : Fin N, ρ j) * ∑ i : Fin N, ρ i * ‖u i - u_inf‖ ^ 2 by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]]
  rw [show (∑ i : Fin N, ∑ j : Fin N, ρ i * (ρ j * ‖u j - u_inf‖ ^ 2)) =
      (∑ i : Fin N, ρ i) * ∑ j : Fin N, ρ j * ‖u j - u_inf‖ ^ 2 by
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]]
  have hinner0 : ∑ i : Fin N, ∑ j : Fin N,
      2 * ⟪ρ i • (u i - u_inf), ρ j • (u j - u_inf)⟫ = 0 := by
    simp_rw [← Finset.mul_sum, ← inner_sum, hmom, inner_zero_right, Finset.sum_const_zero,
      mul_zero]
  rw [hinner0, sub_zero]; ring

private lemma sum_sum_mul_sub_sq_eq (n T : Fin N → ℝ) (T_inf : ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, n i * n j * (T i - T j) ^ 2 =
      2 * (∑ k : Fin N, n k) * (∑ i : Fin N, n i * (T i - T_inf) ^ 2) -
        2 * (∑ i : Fin N, n i * (T i - T_inf)) ^ 2 := by
  have hid (i j : Fin N) : n i * n j * (T i - T j) ^ 2 =
      n j * (n i * (T i - T_inf) ^ 2) + n i * (n j * (T j - T_inf) ^ 2) -
        2 * (n i * (T i - T_inf)) * (n j * (T j - T_inf)) := by ring
  simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show (∑ i : Fin N, ∑ j : Fin N, n j * (n i * (T i - T_inf) ^ 2)) =
      (∑ j : Fin N, n j) * ∑ i : Fin N, n i * (T i - T_inf) ^ 2 by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]]
  rw [show (∑ i : Fin N, ∑ j : Fin N, n i * (n j * (T j - T_inf) ^ 2)) =
      (∑ i : Fin N, n i) * ∑ j : Fin N, n j * (T j - T_inf) ^ 2 by
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]]
  rw [show (∑ i : Fin N, ∑ j : Fin N, 2 * (n i * (T i - T_inf)) * (n j * (T j - T_inf))) =
      2 * (∑ i : Fin N, n i * (T i - T_inf)) ^ 2 by
    have hs : ∀ i : Fin N, ∑ j : Fin N, 2 * (n i * (T i - T_inf)) * (n j * (T j - T_inf)) =
        2 * (n i * (T i - T_inf)) * ∑ j : Fin N, n j * (T j - T_inf) := fun i ↦ by
      rw [← Finset.mul_sum]
    simp_rw [hs]; rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, sq]]
  ring

private lemma sum_symm_inner_sub {δ : Fin N → Fin N → ℝ} (hδ : ∀ i j, δ i j = δ j i)
    (u : Fin N → Vel d) (u_inf : Vel d) :
    2 * ∑ i : Fin N, ∑ j : Fin N, δ i j * ⟪u i - u_inf, u j - u i⟫ =
      -∑ i : Fin N, ∑ j : Fin N, δ i j * ‖u i - u j‖ ^ 2 := by
  have h1 : ∑ i : Fin N, ∑ j : Fin N, δ i j * ⟪u i - u_inf, u j - u i⟫ =
      ∑ i : Fin N, ∑ j : Fin N, δ i j * ⟪u j - u_inf, u i - u j⟫ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hδ j i]
  calc 2 * ∑ i : Fin N, ∑ j : Fin N, δ i j * ⟪u i - u_inf, u j - u i⟫
      = (∑ i : Fin N, ∑ j : Fin N, δ i j * ⟪u i - u_inf, u j - u i⟫) +
          ∑ i : Fin N, ∑ j : Fin N, δ i j * ⟪u j - u_inf, u i - u j⟫ := by
        nth_rw 1 [two_mul]; exact congrArg (_ + ·) h1
    _ = ∑ i : Fin N, ∑ j : Fin N,
          δ i j * (⟪u i - u_inf, u j - u i⟫ + ⟪u j - u_inf, u i - u j⟫) := by
        simp_rw [← Finset.sum_add_distrib, ← mul_add]
    _ = -∑ i : Fin N, ∑ j : Fin N, δ i j * ‖u i - u j‖ ^ 2 := by
        simp_rw [inner_sub_add_inner_sub_eq_neg_norm_sq, mul_neg, Finset.sum_neg_distrib]

private lemma sum_symm_mul_sub {b : Fin N → Fin N → ℝ} (hb : ∀ i j, b i j = b j i)
    (T : Fin N → ℝ) (T_inf : ℝ) :
    2 * ∑ i : Fin N, ∑ j : Fin N, b i j * (T i - T_inf) * (T j - T i) =
      -∑ i : Fin N, ∑ j : Fin N, b i j * (T i - T j) ^ 2 := by
  have h1 : ∑ i : Fin N, ∑ j : Fin N, b i j * (T i - T_inf) * (T j - T i) =
      ∑ i : Fin N, ∑ j : Fin N, b i j * (T j - T_inf) * (T i - T j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb j i]
  calc 2 * ∑ i : Fin N, ∑ j : Fin N, b i j * (T i - T_inf) * (T j - T i)
      = (∑ i : Fin N, ∑ j : Fin N, b i j * (T i - T_inf) * (T j - T i)) +
          ∑ i : Fin N, ∑ j : Fin N, b i j * (T j - T_inf) * (T i - T j) := by
        nth_rw 1 [two_mul]; exact congrArg (_ + ·) h1
    _ = -∑ i : Fin N, ∑ j : Fin N, b i j * (T i - T j) ^ 2 := by
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring

private lemma mul_lam_gamma_le_deltaParam {m n : Fin N → ℝ} {lam α β γ : Fin N → Fin N → ℝ}
    (hsym : IsModelSymmetric m n lam α β γ) (hn : ∀ k, 0 ≤ n k) (hlam : ∀ a b, 0 ≤ lam a b)
    (hadm : IsPhysicallyAdmissibleParams α β γ) (i j : Fin N) :
    n i * lam i j * γ i j ≤ deltaParam m n lam α i j := by
  have h1 := hsym.gamma_symm i j
  have h2 := hsym.delta_symm i j
  have h3 : 0 ≤ n j * lam j i * γ j i :=
    mul_nonneg (mul_nonneg (hn j) (hlam j i))
      ((isPhysicallyAdmissibleParams_iff _ _ _).mp hadm j i).2.2
  linarith

/-- Global exponential convergence of macroscopic bulk velocities and temperatures to equilibrium
`(u^∞, T^∞)` on `Set.Ici t₀` for any smooth admissible symmetric M-LB trajectory with uniformly
positive off-diagonal momentum coupling `c_δ ≤ δ_{i,j}(t)` and thermal coupling
`c_β ≤ n_i λ_{i,j}(t) (1 - β_{i,j}(t))` (Remark 3.8). -/
theorem tendsto_moments_equilibrium {t₀ : ℝ} {f : Fin N → ℝ → Vel d → ℝ} {m : Fin N → ℝ}
    {lam α β γ : ℝ → Fin N → Fin N → ℝ} (hd : 0 < d) (hN : 0 < N) (hm : ∀ i, 0 < m i)
    (hf_smooth : IsSmoothTimeEvolution d N (Ici t₀) f)
    (hsol : IsMLBSolution (Ici t₀) m lam α β γ f)
    (hadm : ∀ s ∈ Ici t₀, IsPhysicallyAdmissibleParams (α s) (β s) (γ s))
    (hsym : ∀ s ∈ Ici t₀, IsModelSymmetric m (fun k ↦ numberDensity (f k s))
      (lam s) (α s) (β s) (γ s))
    (hlam_nonneg : ∀ s ∈ Ici t₀, ∀ i j, 0 ≤ lam s i j) {c_δ c_β : ℝ} (hc_δ : 0 < c_δ)
    (hc_β : 0 < c_β)
    (hδ_lb : ∀ s ∈ Ici t₀, ∀ i j, i ≠ j →
      c_δ ≤ deltaParam m (fun k ↦ numberDensity (f k s)) (lam s) (α s) i j)
    (hβ_lb : ∀ s ∈ Ici t₀, ∀ i j, i ≠ j →
      c_β ≤ numberDensity (f i s) * lam s i j * (1 - β s i j)) :
    (∀ i, Tendsto (fun t ↦ bulkVelocity (m i) (f i t)) atTop
      (𝓝 (equilibriumVelocity m (fun k ↦ f k t₀)))) ∧
    (∀ i, Tendsto (fun t ↦ temperature d (m i) (f i t)) atTop
      (𝓝 (equilibriumTemperature d m (fun k ↦ f k t₀)))) := by
  have hθ : ∀ i j, ∀ s ∈ Ici t₀, 0 < mixtureTheta (m i) (mixtureTemperature d (β s) (γ s)
      (fun k ↦ bulkVelocity (m k) (f k s)) (fun k ↦ temperature d (m k) (f k s)) i j) :=
    fun i j s hs ↦ mixtureTheta_pos_of_admissible hd hm (hadm s hs)
      (fun k ↦ hf_smooth.admissible k s hs) i j
  have ht₀ : t₀ ∈ Ici t₀ := mem_Ici.mpr le_rfl
  let n₀ : Fin N → ℝ := fun i ↦ numberDensity (f i t₀)
  let ρ₀ : Fin N → ℝ := fun i ↦ m i * n₀ i
  let u_inf : Vel d := equilibriumVelocity m (fun k ↦ f k t₀)
  let T_inf : ℝ := equilibriumTemperature d m (fun k ↦ f k t₀)
  let u (i : Fin N) (s : ℝ) : Vel d := bulkVelocity (m i) (f i s)
  let T (i : Fin N) (s : ℝ) : ℝ := temperature d (m i) (f i s)
  have hn_eq : ∀ s ∈ Ici t₀, ∀ i, numberDensity (f i s) = n₀ i := fun s hs i ↦
    numberDensity_eq hf_smooth hsol hθ (convex_Ici t₀) i ht₀ hs
  have hρ_eq : ∀ s ∈ Ici t₀, ∀ i, massDensity (m i) (f i s) = ρ₀ i := fun s hs i ↦ by
    rw [massDensity_def, hn_eq s hs i]
  have hn_pos : ∀ i, 0 < n₀ i := fun i ↦ (hf_smooth.admissible i t₀ ht₀).numberDensity_pos
  have hρ_pos : ∀ i, 0 < ρ₀ i := fun i ↦ mul_pos (hm i) (hn_pos i)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hn_tot_pos : 0 < ∑ i : Fin N, n₀ i := Finset.sum_pos (fun i _ ↦ hn_pos i) hne
  have hρ_tot_pos : 0 < ∑ i : Fin N, ρ₀ i := Finset.sum_pos (fun i _ ↦ hρ_pos i) hne
  have hT_inf_pos : 0 < T_inf :=
    equilibriumTemperature_pos hd hN hm fun k ↦ hf_smooth.admissible k t₀ ht₀
  have hu_inf_eq : ∀ s ∈ Ici t₀, equilibriumVelocity m (fun k ↦ f k s) = u_inf := fun s hs ↦
    equilibriumVelocity_eq hf_smooth hsol hθ (convex_Ici t₀) hm hsym ht₀ hs
  have hE_tot_eq : ∀ s ∈ Ici t₀, ∑ i, kineticEnergyDensity (m i) (f i s) =
      ∑ i, kineticEnergyDensity (m i) (f i t₀) := fun s hs ↦
    totalKineticEnergy_eq hf_smooth hsol hθ (convex_Ici t₀) hd hm hsym ht₀ hs
  let Φ : ℝ → ℝ := fun s ↦ ∑ i : Fin N, ρ₀ i * ‖u i s - u_inf‖ ^ 2
  let Φ' : ℝ → ℝ := fun s ↦ -∑ i : Fin N, ∑ j : Fin N,
    deltaParam m n₀ (lam s) (α s) i j * ‖u i s - u j s‖ ^ 2
  let Ψ : ℝ → ℝ := fun s ↦ ((d : ℝ) / 4) * ∑ i : Fin N, n₀ i * (T i s - T_inf) ^ 2
  let k_u : ℝ := 2 * c_δ / (∑ k : Fin N, ρ₀ k)
  have hk_u_pos : 0 < k_u := by positivity
  have hΦ_nonneg : ∀ s, 0 ≤ Φ s := fun s ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hρ_pos i).le (sq_nonneg _)
  have hΨ_nonneg : ∀ s, 0 ≤ Ψ s := fun s ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg d) (by norm_num))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hn_pos i).le (sq_nonneg _))
  have hΦ_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt Φ (Φ' s) (Ici t₀) s := fun s hs ↦ by
    have hu_d (i : Fin N) : HasDerivWithinAt (u i)
        ((ρ₀ i)⁻¹ • ∑ j : Fin N, deltaParam m n₀ (lam s) (α s) i j • (u j s - u i s))
        (Ici t₀) s := by
      have hm_d := hasDerivWithinAt_speciesMomentum hf_smooth hsol hθ hm i hs
      refine ((hm_d.const_smul (ρ₀ i)⁻¹).congr_of_mem (fun r hr ↦ ?_) hs).congr_deriv ?_
      · dsimp only [u]
        rw [Pi.smul_apply, hρ_eq r hr i, smul_smul, inv_mul_cancel₀ (hρ_pos i).ne', one_smul]
      · simp_rw [hn_eq s hs]; rfl
    have hnorm_d (i : Fin N) : HasDerivWithinAt (fun r ↦ ρ₀ i * ‖u i r - u_inf‖ ^ 2)
        (2 * ∑ j : Fin N,
          deltaParam m n₀ (lam s) (α s) i j * ⟪u i s - u_inf, u j s - u i s⟫)
        (Ici t₀) s := by
      have hn1 := ((hu_d i).sub_const u_inf).norm_sq.const_mul (ρ₀ i)
      refine hn1.congr_deriv ?_
      simp_rw [real_inner_smul_right, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_right]
        field_simp [(hρ_pos i).ne']
    refine (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hnorm_d i).congr_deriv ?_
    dsimp only [Φ']
    rw [← Finset.mul_sum]
    refine sum_symm_inner_sub (fun i j ↦ ?_) (fun k ↦ u k s) u_inf
    have hds := (hsym s hs).delta_symm i j
    simpa only [hn_eq s hs] using hds
  have hΦ_ineq : ∀ s ∈ Ici t₀, Φ' s ≤ -k_u * Φ s := fun s hs ↦ by
    have hmom : ∑ i : Fin N, ρ₀ i • (u i s - u_inf) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have h_eq : u_inf = (∑ i, ρ₀ i)⁻¹ • ∑ i, ρ₀ i • u i s := by
        rw [← hu_inf_eq s hs, equilibriumVelocity_def]
        have h1 : (∑ i : Fin N, massDensity (m i) (f i s)) = ∑ i, ρ₀ i :=
          Finset.sum_congr rfl fun i _ ↦ hρ_eq s hs i
        have h2 : (∑ i : Fin N, massDensity (m i) (f i s) • bulkVelocity (m i) (f i s)) =
            ∑ i, ρ₀ i • u i s :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hρ_eq s hs i]
        rw [h1, h2]
      rw [h_eq, smul_smul, mul_inv_cancel₀ hρ_tot_pos.ne', one_smul, sub_self]
    have hvar := sum_sum_mul_norm_sub_sq_eq hmom
    have hρ_le : ∀ i, ρ₀ i ≤ ∑ k : Fin N, ρ₀ k := fun i ↦
      Finset.single_le_sum (fun k _ ↦ (hρ_pos k).le) (Finset.mem_univ i)
    have hpair_le : ∑ i : Fin N, ∑ j : Fin N,
        (c_δ / (∑ k, ρ₀ k) ^ 2) * (ρ₀ i * ρ₀ j * ‖u i s - u j s‖ ^ 2) ≤
        ∑ i : Fin N, ∑ j : Fin N, deltaParam m n₀ (lam s) (α s) i j * ‖u i s - u j s‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rcases eq_or_ne i j with rfl | hij
      · simp
      · have hδij : c_δ ≤ deltaParam m n₀ (lam s) (α s) i j := by
          simpa only [hn_eq s hs] using hδ_lb s hs i j hij
        have hρij : ρ₀ i * ρ₀ j ≤ (∑ k : Fin N, ρ₀ k) ^ 2 := by
          rw [sq]; exact mul_le_mul (hρ_le i) (hρ_le j) (hρ_pos j).le hρ_tot_pos.le
        have hfrac : (c_δ / (∑ k, ρ₀ k) ^ 2) * (ρ₀ i * ρ₀ j) ≤ c_δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hρ_tot_pos)]
          exact mul_le_mul_of_nonneg_left hρij hc_δ.le
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hfrac.trans hδij) (sq_nonneg _)
    simp_rw [← Finset.mul_sum] at hpair_le
    rw [hvar] at hpair_le
    have hk_eq : k_u * Φ s =
        (c_δ / (∑ k : Fin N, ρ₀ k) ^ 2) * (2 * (∑ k : Fin N, ρ₀ k) * Φ s) := by
      dsimp only [k_u, Φ]; field_simp [hρ_tot_pos.ne']
    dsimp only [Φ']; linarith
  have hΦ_decay : ∀ s ∈ Ici t₀, Φ s ≤ Φ t₀ * Real.exp (-k_u * (s - t₀)) := fun s hs ↦
    gronwall_exp_decay_nonneg k_u hΦ_deriv hΦ_ineq hs
  have hΦ_le_t₀ : ∀ s ∈ Ici t₀, Φ s ≤ Φ t₀ := fun s hs ↦
    (hΦ_decay s hs).trans (mul_le_of_le_one_right (hΦ_nonneg t₀)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk_u_pos.le)
        (sub_nonneg.mpr hs))))
  have hu_tendsto : ∀ i, Tendsto (fun t ↦ u i t) atTop (𝓝 u_inf) := fun i ↦ by
    have hnorm_tend : Tendsto (fun t ↦ ‖u i t - u_inf‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_nonneg_le_exp_decay hk_u_pos (t₀ := t₀) (C := Φ t₀ / ρ₀ i)
        (fun _ _ ↦ sq_nonneg _) fun s hs ↦ by
          have hsingle : ρ₀ i * ‖u i s - u_inf‖ ^ 2 ≤ Φ s :=
            Finset.single_le_sum (f := fun j ↦ ρ₀ j * ‖u j s - u_inf‖ ^ 2)
              (fun j _ ↦ mul_nonneg (hρ_pos j).le (sq_nonneg _)) (Finset.mem_univ i)
          rw [div_mul_eq_mul_div, le_div_iff₀ (hρ_pos i), mul_comm]
          exact hsingle.trans (hΦ_decay s hs)
    have hnorm1 : Tendsto (fun t ↦ ‖u i t - u_inf‖) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t ↦ √(‖u i t - u_inf‖ ^ 2)) atTop (𝓝 √0) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_tend
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm1
  let E_tot : ℝ := ∑ i : Fin N, kineticEnergyDensity (m i) (f i t₀)
  have hE_nonneg : 0 ≤ E_tot := Finset.sum_nonneg fun i _ ↦ by
    have hke := kineticEnergyDensity_eq (hm i).ne' hd.ne'
      (hf_smooth.admissible i t₀ ht₀).integrable
      (hf_smooth.admissible i t₀ ht₀).integrable_smul_id
      (hf_smooth.admissible i t₀ ht₀).integrable_norm_sq (hn_pos i).ne'
    have hTp := (hf_smooth.admissible i t₀ ht₀).temperature_pos hd (hm i)
    have hmd : 0 ≤ massDensity (m i) (f i t₀) :=
      (massDensity_def (m i) (f i t₀) ▸ mul_pos (hm i) (hn_pos i)).le
    have h1 : 0 ≤ massDensity (m i) (f i t₀) * ‖bulkVelocity (m i) (f i t₀)‖ ^ 2 :=
      mul_nonneg hmd (sq_nonneg _)
    have h2 : 0 ≤ (d : ℝ) * n₀ i * temperature d (m i) (f i t₀) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (hn_pos i).le) hTp.le
    rw [hke]; dsimp only [n₀] at h2; linarith
  let M_T : ℝ := T_inf + (2 * E_tot / (d : ℝ)) * ∑ k : Fin N, (n₀ k)⁻¹
  have hM_T_nonneg : 0 ≤ M_T :=
    add_nonneg hT_inf_pos.le
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hE_nonneg) (Nat.cast_nonneg d))
        (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (hn_pos _).le))
  have hT_bound : ∀ s ∈ Ici t₀, ∀ i, |T i s - T_inf| ≤ M_T := fun s hs i ↦ by
    have h2E : (∑ k, ρ₀ k * ‖u k s‖ ^ 2) + (d : ℝ) * ∑ k, n₀ k * T k s = 2 * E_tot := by
      nth_rw 1 [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      have heq := hE_tot_eq s hs
      calc ∑ k : Fin N, (ρ₀ k * ‖u k s‖ ^ 2 + (d : ℝ) * (n₀ k * T k s))
          = ∑ k : Fin N, 2 * kineticEnergyDensity (m k) (f k s) :=
            Finset.sum_congr rfl fun k _ ↦ by
              have hke := kineticEnergyDensity_eq (hm k).ne' hd.ne'
                (hf_smooth.admissible k s hs).integrable
                (hf_smooth.admissible k s hs).integrable_smul_id
                (hf_smooth.admissible k s hs).integrable_norm_sq
                (hf_smooth.admissible k s hs).numberDensity_pos.ne'
              rw [hke, ← hρ_eq s hs k, ← hn_eq s hs k]; dsimp only [u, T]; ring
        _ = 2 * E_tot := by rw [← Finset.mul_sum, heq]
    have hT_pos : ∀ k, 0 < T k s := fun k ↦
      (hf_smooth.admissible k s hs).temperature_pos hd (hm k)
    have hsum_u : 0 ≤ ∑ k : Fin N, ρ₀ k * ‖u k s‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hρ_pos k).le (sq_nonneg _)
    have hsingle : (d : ℝ) * (n₀ i * T i s) ≤ (d : ℝ) * ∑ k : Fin N, n₀ k * T k s := by
      rw [Finset.mul_sum]
      exact Finset.single_le_sum (fun k _ ↦ mul_nonneg (Nat.cast_nonneg d)
        (mul_nonneg (hn_pos k).le (hT_pos k).le)) (Finset.mem_univ i)
    have hT_le : T i s ≤ (2 * E_tot / (d : ℝ)) * (n₀ i)⁻¹ := by
      have hdn : 0 < (d : ℝ) * n₀ i := mul_pos (Nat.cast_pos.mpr hd) (hn_pos i)
      have h_eq : (2 * E_tot / (d : ℝ)) * (n₀ i)⁻¹ = (2 * E_tot) / ((d : ℝ) * n₀ i) := by
        field_simp [(Nat.cast_pos.mpr hd).ne', (hn_pos i).ne']
      rw [h_eq, le_div_iff₀ hdn]
      nlinarith
    have hinv_le : (n₀ i)⁻¹ ≤ ∑ k : Fin N, (n₀ k)⁻¹ :=
      Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (hn_pos k).le) (Finset.mem_univ i)
    have hT_le_M : T i s ≤ (2 * E_tot / (d : ℝ)) * ∑ k : Fin N, (n₀ k)⁻¹ :=
      hT_le.trans (mul_le_mul_of_nonneg_left hinv_le
        (div_nonneg (mul_nonneg zero_le_two hE_nonneg) (Nat.cast_nonneg d)))
    rw [abs_le]
    exact ⟨by linarith [hT_pos i], by linarith⟩
  have hΨ_sum_T : ∀ s ∈ Ici t₀, (d : ℝ) * ∑ i : Fin N, n₀ i * (T i s - T_inf) = -Φ s := by
    intro s hs
    have h2E : (∑ k, ρ₀ k * ‖u k s‖ ^ 2) + (d : ℝ) * ∑ k, n₀ k * T k s = 2 * E_tot := by
      nth_rw 1 [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      calc ∑ k : Fin N, (ρ₀ k * ‖u k s‖ ^ 2 + (d : ℝ) * (n₀ k * T k s))
          = ∑ k : Fin N, 2 * kineticEnergyDensity (m k) (f k s) :=
            Finset.sum_congr rfl fun k _ ↦ by
              have hke := kineticEnergyDensity_eq (hm k).ne' hd.ne'
                (hf_smooth.admissible k s hs).integrable
                (hf_smooth.admissible k s hs).integrable_smul_id
                (hf_smooth.admissible k s hs).integrable_norm_sq
                (hf_smooth.admissible k s hs).numberDensity_pos.ne'
              rw [hke, ← hρ_eq s hs k, ← hn_eq s hs k]; dsimp only [u, T]; ring
        _ = 2 * E_tot := by rw [← Finset.mul_sum, hE_tot_eq s hs]
    have h2E0 : (∑ k, ρ₀ k * ‖u k t₀‖ ^ 2) + (d : ℝ) * ∑ k, n₀ k * T k t₀ = 2 * E_tot := by
      nth_rw 1 [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      calc ∑ k : Fin N, (ρ₀ k * ‖u k t₀‖ ^ 2 + (d : ℝ) * (n₀ k * T k t₀))
          = ∑ k : Fin N, 2 * kineticEnergyDensity (m k) (f k t₀) :=
            Finset.sum_congr rfl fun k _ ↦ by
              have hke := kineticEnergyDensity_eq (hm k).ne' hd.ne'
                (hf_smooth.admissible k t₀ ht₀).integrable
                (hf_smooth.admissible k t₀ ht₀).integrable_smul_id
                (hf_smooth.admissible k t₀ ht₀).integrable_norm_sq (hn_pos k).ne'
              rw [hke, massDensity_def]; dsimp only [ρ₀, n₀, u, T]; ring
        _ = 2 * E_tot := by rw [← Finset.mul_sum]
    have hmom_u : ∑ k : Fin N, ρ₀ k • u k s = (∑ k, ρ₀ k) • u_inf := by
      have h_eq : u_inf = (∑ i, ρ₀ i)⁻¹ • ∑ i, ρ₀ i • u i s := by
        rw [← hu_inf_eq s hs, equilibriumVelocity_def]
        have h1 : (∑ i : Fin N, massDensity (m i) (f i s)) = ∑ i, ρ₀ i :=
          Finset.sum_congr rfl fun i _ ↦ hρ_eq s hs i
        have h2 : (∑ i : Fin N, massDensity (m i) (f i s) • bulkVelocity (m i) (f i s)) =
            ∑ i, ρ₀ i • u i s :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hρ_eq s hs i]
        rw [h1, h2]
      rw [h_eq, smul_smul, mul_inv_cancel₀ hρ_tot_pos.ne', one_smul]
    have hmom_u0 : ∑ k : Fin N, ρ₀ k • u k t₀ = (∑ k, ρ₀ k) • u_inf := by
      have h_eq : u_inf = (∑ i, ρ₀ i)⁻¹ • ∑ i, ρ₀ i • u i t₀ := by
        dsimp only [u_inf]; rw [equilibriumVelocity_def]; rfl
      rw [h_eq, smul_smul, mul_inv_cancel₀ hρ_tot_pos.ne', one_smul]
    have hΦ_eq : Φ s = (∑ k, ρ₀ k * ‖u k s‖ ^ 2) - (∑ k, ρ₀ k) * ‖u_inf‖ ^ 2 := by
      have hexp (k : Fin N) : ρ₀ k * ‖u k s - u_inf‖ ^ 2 =
          ρ₀ k * ‖u k s‖ ^ 2 - 2 * ⟪ρ₀ k • u k s, u_inf⟫ + ρ₀ k * ‖u_inf‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_left]; ring
      simp_rw [Φ, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← sum_inner, hmom_u, real_inner_smul_left, real_inner_self_eq_norm_sq, ← Finset.sum_mul]
      ring
    have hT_inf_eq : (d : ℝ) * (∑ k, n₀ k) * T_inf =
        (d : ℝ) * (∑ k, n₀ k * T k t₀) +
          ((∑ k, ρ₀ k * ‖u k t₀‖ ^ 2) - (∑ k, ρ₀ k) * ‖u_inf‖ ^ 2) := by
      dsimp only [T_inf]
      rw [equilibriumTemperature_def]
      have hne0 : (∑ k : Fin N, numberDensity (f k t₀)) ≠ 0 := hn_tot_pos.ne'
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hquad : ∑ k : Fin N, ρ₀ k * (‖u k t₀‖ ^ 2 - ‖u_inf‖ ^ 2) =
          (∑ k, ρ₀ k * ‖u k t₀‖ ^ 2) - (∑ k, ρ₀ k) * ‖u_inf‖ ^ 2 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [← hquad]
      dsimp only [n₀, ρ₀, u, T, u_inf]
      simp_rw [massDensity_def]
      field_simp [hne0, hd0]
    have h1 : ∑ i : Fin N, n₀ i * (T i s - T_inf) =
        (∑ i, n₀ i * T i s) - (∑ i, n₀ i) * T_inf := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h1, mul_sub, ← mul_assoc]
    linarith [h2E, h2E0, hΦ_eq, hT_inf_eq]
  let k_T : ℝ := 4 * c_β / (∑ k : Fin N, n₀ k)
  let C_1 : ℝ := c_β / ((d : ℝ) * (∑ k : Fin N, n₀ k) ^ 2)
  let A : ℝ := 2 * (C_1 * Φ t₀) / k_u + M_T
  let B : ℝ := M_T + A
  let k : ℝ := min k_T (k_u / 2)
  have hk_T_pos : 0 < k_T := div_pos (mul_pos (by norm_num) hc_β) hn_tot_pos
  have hk_pos : 0 < k := lt_min hk_T_pos (half_pos hk_u_pos)
  have hC1_nonneg : 0 ≤ C_1 :=
    div_nonneg hc_β.le (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _))
  have hA_nonneg : 0 ≤ A :=
    add_nonneg (div_nonneg (mul_nonneg zero_le_two (mul_nonneg hC1_nonneg (hΦ_nonneg t₀)))
      hk_u_pos.le) hM_T_nonneg
  have hB_nonneg : 0 ≤ B := add_nonneg hM_T_nonneg hA_nonneg
  let W : ℝ → ℝ := fun s ↦ Ψ s + B * Φ s
  let W' : ℝ → ℝ := fun s ↦
    ((d : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        n₀ i * lam s i j * (1 - β s i j) * (T i s - T_inf) * (T j s - T i s) +
      ∑ i : Fin N, ∑ j : Fin N,
        (T i s - T_inf) * (n₀ i * lam s i j * γ s i j) * ‖u i s - u j s‖ ^ 2) + B * Φ' s
  have hW_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt W (W' s) (Ici t₀) s := fun s hs ↦ by
    have hT_d (i : Fin N) :
        HasDerivWithinAt (fun r ↦ ((d : ℝ) / 4) * (n₀ i * (T i r - T_inf) ^ 2))
          ((T i s - T_inf) *
            ((d : ℝ) * ∑ j : Fin N, n₀ i * lam s i j * (1 - β s i j) * (T j s - T i s) +
              ∑ j : Fin N, n₀ i * lam s i j * γ s i j * ‖u i s - u j s‖ ^ 2)) (Ici t₀) s := by
      have hbase := hasDerivWithinAt_temperature hf_smooth hsol hθ hd hm i hs
      have hsq := (((hbase.sub_const T_inf).pow 2).const_mul (n₀ i)).const_mul ((d : ℝ) / 4)
      refine hsq.congr_deriv ?_
      have hdn0 : (d : ℝ) ≠ 0 ∧ n₀ i ≠ 0 := ⟨Nat.cast_ne_zero.mpr hd.ne', (hn_pos i).ne'⟩
      simp_rw [hn_eq s hs]
      change ((d : ℝ) / 4) * (n₀ i * (2 * (T i s - T_inf) ^ (2 - 1) *
        ((_ : ℝ) / (((d : ℝ) / 2) * n₀ i)))) = _
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      dsimp only [u, T]
      field_simp [hdn0.1, hdn0.2]; ring
    have hΨ_d : HasDerivWithinAt Ψ
        ((d : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            n₀ i * lam s i j * (1 - β s i j) * (T i s - T_inf) * (T j s - T i s) +
          ∑ i : Fin N, ∑ j : Fin N,
            (T i s - T_inf) * (n₀ i * lam s i j * γ s i j) * ‖u i s - u j s‖ ^ 2) (Ici t₀) s := by
      have hsum : HasDerivWithinAt Ψ
          (∑ i : Fin N, (T i s - T_inf) *
            ((d : ℝ) * ∑ j : Fin N, n₀ i * lam s i j * (1 - β s i j) * (T j s - T i s) +
              ∑ j : Fin N, n₀ i * lam s i j * γ s i j * ‖u i s - u j s‖ ^ 2)) (Ici t₀) s :=
        (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hT_d i).congr_of_mem
          (fun r _ ↦ by dsimp only [Ψ]; rw [Finset.mul_sum]) hs
      refine hsum.congr_deriv ?_
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hΨ_d.fun_add ((hΦ_deriv s hs).const_mul B)
  have hW_ineq : ∀ s ∈ Ici t₀, W' s ≤ -k * W s := fun s hs ↦ by
    have hb_symm : ∀ i j, n₀ i * lam s i j * (1 - β s i j) = n₀ j * lam s j i * (1 - β s j i) :=
      fun i j ↦ by
        have h := (hsym s hs).beta_symm i j
        simpa only [hn_eq s hs] using h
    have hterm1_eq : (d : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        n₀ i * lam s i j * (1 - β s i j) * (T i s - T_inf) * (T j s - T i s) =
        -((d : ℝ) / 2) * ∑ i : Fin N, ∑ j : Fin N,
          n₀ i * lam s i j * (1 - β s i j) * (T i s - T j s) ^ 2 := by
      have hs1 := sum_symm_mul_sub hb_symm (fun k ↦ T k s) T_inf
      calc (d : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
              n₀ i * lam s i j * (1 - β s i j) * (T i s - T_inf) * (T j s - T i s)
          = ((d : ℝ) / 2) * (2 * ∑ i : Fin N, ∑ j : Fin N,
              n₀ i * lam s i j * (1 - β s i j) * (T i s - T_inf) * (T j s - T i s)) := by ring
        _ = ((d : ℝ) / 2) * (-∑ i : Fin N, ∑ j : Fin N,
              n₀ i * lam s i j * (1 - β s i j) * (T i s - T j s) ^ 2) := by rw [hs1]
        _ = -((d : ℝ) / 2) * ∑ i : Fin N, ∑ j : Fin N,
              n₀ i * lam s i j * (1 - β s i j) * (T i s - T j s) ^ 2 := by ring
    have hvarT : ∑ i : Fin N, ∑ j : Fin N, n₀ i * n₀ j * (T i s - T j s) ^ 2 =
        (8 * (∑ k : Fin N, n₀ k) / (d : ℝ)) * Ψ s - (2 / (d : ℝ) ^ 2) * Φ s ^ 2 := by
      have h1 := sum_sum_mul_sub_sq_eq n₀ (fun k ↦ T k s) T_inf
      have h2 := hΨ_sum_T s hs
      have h3 : ∑ i : Fin N, n₀ i * (T i s - T_inf) = -Φ s / (d : ℝ) := by
        rw [← h2]; field_simp [Nat.cast_ne_zero.mpr hd.ne']
      rw [h1, h3]
      dsimp only [Ψ]
      field_simp [Nat.cast_ne_zero.mpr hd.ne']
      ring
    have hn_le : ∀ i, n₀ i ≤ ∑ k : Fin N, n₀ k := fun i ↦
      Finset.single_le_sum (fun k _ ↦ (hn_pos k).le) (Finset.mem_univ i)
    have hpair_T : ∑ i : Fin N, ∑ j : Fin N,
        (c_β / (∑ k : Fin N, n₀ k) ^ 2) * (n₀ i * n₀ j * (T i s - T j s) ^ 2) ≤
        ∑ i : Fin N, ∑ j : Fin N, n₀ i * lam s i j * (1 - β s i j) * (T i s - T j s) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rcases eq_or_ne i j with rfl | hij
      · simp
      · have hβij : c_β ≤ n₀ i * lam s i j * (1 - β s i j) := by
          simpa only [hn_eq s hs] using hβ_lb s hs i j hij
        have hnij : n₀ i * n₀ j ≤ (∑ k : Fin N, n₀ k) ^ 2 := by
          rw [sq]; exact mul_le_mul (hn_le i) (hn_le j) (hn_pos j).le hn_tot_pos.le
        have hfrac : (c_β / (∑ k, n₀ k) ^ 2) * (n₀ i * n₀ j) ≤ c_β := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hn_tot_pos)]
          exact mul_le_mul_of_nonneg_left hnij hc_β.le
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hfrac.trans hβij) (sq_nonneg _)
    simp_rw [← Finset.mul_sum] at hpair_T
    rw [hvarT] at hpair_T
    have hterm1_bd : (d : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        n₀ i * lam s i j * (1 - β s i j) * (T i s - T_inf) * (T j s - T i s) ≤
        -k_T * Ψ s + C_1 * Φ s ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hpair_T (div_nonneg (Nat.cast_nonneg d) zero_le_two)
      have h_alg1 : ((d : ℝ) / 2) *
          (c_β / (∑ k : Fin N, n₀ k) ^ 2 * (8 * (∑ k : Fin N, n₀ k) / (d : ℝ) * Ψ s -
            2 / (d : ℝ) ^ 2 * Φ s ^ 2)) = k_T * Ψ s - C_1 * Φ s ^ 2 := by
        dsimp only [k_T, C_1]
        field_simp [Nat.cast_ne_zero.mpr hd.ne', hn_tot_pos.ne']
        ring
      linarith [hterm1_eq, hmul, h_alg1]
    have hterm2_bd : ∑ i : Fin N, ∑ j : Fin N,
        (T i s - T_inf) * (n₀ i * lam s i j * γ s i j) * ‖u i s - u j s‖ ^ 2 ≤
        M_T * (-Φ' s) := by
      have h_sum_le : ∑ i : Fin N, ∑ j : Fin N,
          (T i s - T_inf) * (n₀ i * lam s i j * γ s i j) * ‖u i s - u j s‖ ^ 2 ≤
          ∑ i : Fin N, ∑ j : Fin N,
            M_T * (deltaParam m n₀ (lam s) (α s) i j * ‖u i s - u j s‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hγ_nonneg : 0 ≤ n₀ i * lam s i j * γ s i j :=
          mul_nonneg (mul_nonneg (hn_pos i).le (hlam_nonneg s hs i j))
            ((isPhysicallyAdmissibleParams_iff _ _ _).mp (hadm s hs) i j).2.2
        have hγ_le_δ : n₀ i * lam s i j * γ s i j ≤ deltaParam m n₀ (lam s) (α s) i j := by
          have hsym' := hsym s hs
          simp_rw [hn_eq s hs] at hsym'
          exact mul_lam_gamma_le_deltaParam hsym' (fun r ↦ (hn_pos r).le) (hlam_nonneg s hs)
            (hadm s hs) i j
        have hTi_le : T i s - T_inf ≤ M_T := (le_abs_self _).trans (hT_bound s hs i)
        calc (T i s - T_inf) * (n₀ i * lam s i j * γ s i j) * ‖u i s - u j s‖ ^ 2
            ≤ (M_T * (n₀ i * lam s i j * γ s i j)) * ‖u i s - u j s‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTi_le hγ_nonneg) (sq_nonneg _)
          _ ≤ M_T * (deltaParam m n₀ (lam s) (α s) i j * ‖u i s - u j s‖ ^ 2) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hγ_le_δ (sq_nonneg _)) hM_T_nonneg
      simp_rw [← Finset.mul_sum] at h_sum_le
      simpa only [Φ', neg_neg] using h_sum_le
    have hΦ_sq : C_1 * Φ s ^ 2 ≤ (C_1 * Φ t₀) * Φ s := by
      calc C_1 * Φ s ^ 2 = C_1 * (Φ s * Φ s) := by ring
        _ ≤ C_1 * (Φ t₀ * Φ s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hΦ_le_t₀ s hs) (hΦ_nonneg s))
            hC1_nonneg
        _ = (C_1 * Φ t₀) * Φ s := by ring
    have hA_ineq : A * Φ' s ≤ -A * k_u * Φ s := by
      have := mul_le_mul_of_nonneg_left (hΦ_ineq s hs) hA_nonneg
      linarith
    have hk_T_le : k * Ψ s ≤ k_T * Ψ s :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (hΨ_nonneg s)
    have hk_B_le : k * B * Φ s ≤ (A * k_u - C_1 * Φ t₀) * Φ s := by
      have hk_half : k ≤ k_u / 2 := min_le_right _ _
      have hB_eq : (k_u / 2) * B = A * k_u - C_1 * Φ t₀ := by
        dsimp only [B, A]
        field_simp [hk_u_pos.ne']; ring
      have h1 : k * B ≤ A * k_u - C_1 * Φ t₀ :=
        (mul_le_mul_of_nonneg_right hk_half hB_nonneg).trans_eq hB_eq
      exact mul_le_mul_of_nonneg_right h1 (hΦ_nonneg s)
    dsimp only [W', W]
    have hB_split : B * Φ' s = M_T * Φ' s + A * Φ' s := by dsimp [B]; ring
    linarith [hterm1_bd, hterm2_bd, hΦ_sq, hA_ineq, hk_T_le, hk_B_le, hB_split]
  have hW_decay : ∀ s ∈ Ici t₀, W s ≤ W t₀ * Real.exp (-k * (s - t₀)) := fun s hs ↦
    gronwall_exp_decay_nonneg k hW_deriv hW_ineq hs
  have hT_tendsto : ∀ i, Tendsto (fun t ↦ T i t) atTop (𝓝 T_inf) := fun i ↦ by
    have hsq_tend : Tendsto (fun t ↦ (T i t - T_inf) ^ 2) atTop (𝓝 0) :=
      tendsto_of_nonneg_le_exp_decay hk_pos (t₀ := t₀) (C := W t₀ / (((d : ℝ) / 4) * n₀ i))
        (fun _ _ ↦ sq_nonneg _) fun s hs ↦ by
          have hc : 0 < ((d : ℝ) / 4) * n₀ i :=
            mul_pos (div_pos (Nat.cast_pos.mpr hd) (by norm_num)) (hn_pos i)
          have hsingle : ((d : ℝ) / 4) * n₀ i * (T i s - T_inf) ^ 2 ≤ Ψ s := by
            dsimp only [Ψ]; rw [Finset.mul_sum, mul_assoc]
            exact Finset.single_le_sum (f := fun j ↦ ((d : ℝ) / 4) * (n₀ j * (T j s - T_inf) ^ 2))
              (fun j _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg d) (by norm_num))
                (mul_nonneg (hn_pos j).le (sq_nonneg _))) (Finset.mem_univ i)
          have hΨ_le_W : Ψ s ≤ W s := le_add_of_nonneg_right (mul_nonneg hB_nonneg (hΦ_nonneg s))
          rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
          exact hsingle.trans (hΨ_le_W.trans (hW_decay s hs))
    have habs_tend : Tendsto (fun t ↦ |T i t - T_inf|) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t ↦ √((T i t - T_inf) ^ 2)) atTop (𝓝 √0) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
      simpa [Real.sqrt_sq_eq_abs] using hsq
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs_tend)
  exact ⟨hu_tendsto, hT_tendsto⟩

/-- Remark 3.8 convergence for the Boltzmann-Coulomb M-LB model: for any smooth admissible
trajectory solving the M-LB system on `Set.Ici t₀` with Boltzmann-Coulomb collision frequencies
`lam t = proposedCollisionFreq n kappa (coulombXi ... T(t))` and matched `(α, β, γ)`,
`min_i T_i(t₀) ≤ T_i(t)` and total energy conservation bound `coulombXi` uniformly away from `0`,
yielding exponential convergence `u_i(t) → u^∞` and `T_i(t) → T^∞` as `t → ∞`. -/
theorem coulomb_mlb_tendsto_equilibrium (hd : 0 < d) (hN : 0 < N) {eps0 t₀ : ℝ}
    {logLambda : Fin N → Fin N → ℝ} {q m : Fin N → ℝ} {kappa : Fin N → Fin N → ℝ}
    {f : Fin N → ℝ → Vel d → ℝ}
    (heps0 : eps0 ≠ 0) (hlog_symm : ∀ i j, |logLambda i j| = |logLambda j i|)
    (hlog_ne : ∀ i j, logLambda i j ≠ 0) (hq : ∀ i, q i ≠ 0) (hm : ∀ i, 0 < m i)
    (hkappa : ∀ i j, massThresholdMu m i j ≤ kappa i j)
    (hf_smooth : IsSmoothTimeEvolution d N (Ici t₀) f)
    (hsol : let n := fun s k ↦ numberDensity (f k s)
      let T := fun s k ↦ temperature d (m k) (f k s)
      let xi := fun s ↦ coulombXi eps0 logLambda q m (n s) (T s)
      let lam := fun s ↦ proposedCollisionFreq (n s) kappa (xi s)
      let α := fun s ↦ matchedAlpha m (n s) (xi s) (lam s)
      let β := fun s ↦ matchedBeta (n s) (xi s) (lam s)
      let γ := fun s ↦ matchedGamma m (n s) (xi s) (lam s) (α s)
      IsMLBSolution (Ici t₀) m lam α β γ f) :
    (∀ i, Tendsto (fun t ↦ bulkVelocity (m i) (f i t)) atTop
      (𝓝 (equilibriumVelocity m (fun k ↦ f k t₀)))) ∧
    (∀ i, Tendsto (fun t ↦ temperature d (m i) (f i t)) atTop
      (𝓝 (equilibriumTemperature d m (fun k ↦ f k t₀)))) := by
  let n : ℝ → Fin N → ℝ := fun s k ↦ numberDensity (f k s)
  let T : ℝ → Fin N → ℝ := fun s k ↦ temperature d (m k) (f k s)
  let xi : ℝ → Fin N → Fin N → ℝ := fun s ↦ coulombXi eps0 logLambda q m (n s) (T s)
  let lam : ℝ → Fin N → Fin N → ℝ := fun s ↦ proposedCollisionFreq (n s) kappa (xi s)
  let α : ℝ → Fin N → Fin N → ℝ := fun s ↦ matchedAlpha m (n s) (xi s) (lam s)
  let β : ℝ → Fin N → Fin N → ℝ := fun s ↦ matchedBeta (n s) (xi s) (lam s)
  let γ : ℝ → Fin N → Fin N → ℝ := fun s ↦ matchedGamma m (n s) (xi s) (lam s) (α s)
  have hmatch : ∀ s ∈ Ici t₀, (∀ i j, 0 < xi s i j ∧ 0 < lam s i j) ∧
      IsPhysicallyAdmissibleParams (α s) (β s) (γ s) ∧
      (∀ i j, α s i j < 1 ∧ β s i j < 1 ∧ 0 < γ s i j) ∧
      IsModelSymmetric m (n s) (lam s) (α s) (β s) (γ s) ∧
      ∀ (d' : ℕ) (i j : Fin N), IsRateMatchedPair d' m (n s) (xi s) (lam s) (α s) (β s) (γ s) i j :=
    fun s hs ↦ coulombXi_proposedCollisionFreq_matching heps0 hlog_symm hlog_ne hq hm
      (fun i ↦ (hf_smooth.admissible i s hs).numberDensity_pos)
      (fun i ↦ (hf_smooth.admissible i s hs).temperature_pos hd (hm i)) hkappa
  have hadm : ∀ s ∈ Ici t₀, IsPhysicallyAdmissibleParams (α s) (β s) (γ s) :=
    fun s hs ↦ (hmatch s hs).2.1
  have hsym : ∀ s ∈ Ici t₀, IsModelSymmetric m (n s) (lam s) (α s) (β s) (γ s) :=
    fun s hs ↦ (hmatch s hs).2.2.2.1
  have hlam_nonneg : ∀ s ∈ Ici t₀, ∀ i j, 0 ≤ lam s i j :=
    fun s hs i j ↦ ((hmatch s hs).1 i j).2.le
  have hθ : ∀ i j, ∀ s ∈ Ici t₀, 0 < mixtureTheta (m i) (mixtureTemperature d (β s) (γ s)
      (fun k ↦ bulkVelocity (m k) (f k s)) (T s) i j) :=
    fun i j s hs ↦ mixtureTheta_pos_of_admissible hd hm (hadm s hs)
      (fun k ↦ hf_smooth.admissible k s hs) i j
  have ht₀ : t₀ ∈ Ici t₀ := mem_Ici.mpr le_rfl
  have hn_eq : ∀ s ∈ Ici t₀, ∀ i, n s i = n t₀ i := fun s hs i ↦
    numberDensity_eq hf_smooth hsol hθ (convex_Ici t₀) i ht₀ hs
  have hE_eq : ∀ s ∈ Ici t₀, ∑ i, kineticEnergyDensity (m i) (f i s) =
      ∑ i, kineticEnergyDensity (m i) (f i t₀) := fun s hs ↦
    totalKineticEnergy_eq hf_smooth hsol hθ (convex_Ici t₀) hd hm hsym ht₀ hs
  let E_tot : ℝ := ∑ i : Fin N, kineticEnergyDensity (m i) (f i t₀)
  have hE_pos : 0 < E_tot := by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    refine Finset.sum_pos (fun i _ ↦ ?_) hne
    have hke := kineticEnergyDensity_eq (hm i).ne' hd.ne'
      (hf_smooth.admissible i t₀ ht₀).integrable
      (hf_smooth.admissible i t₀ ht₀).integrable_smul_id
      (hf_smooth.admissible i t₀ ht₀).integrable_norm_sq
      (hf_smooth.admissible i t₀ ht₀).numberDensity_pos.ne'
    have hTp := (hf_smooth.admissible i t₀ ht₀).temperature_pos hd (hm i)
    have hn0 := (hf_smooth.admissible i t₀ ht₀).numberDensity_pos
    have hmd : 0 ≤ massDensity (m i) (f i t₀) :=
      (massDensity_def (m i) (f i t₀) ▸ mul_pos (hm i) hn0).le
    have h1 : 0 ≤ massDensity (m i) (f i t₀) * ‖bulkVelocity (m i) (f i t₀)‖ ^ 2 :=
      mul_nonneg hmd (sq_nonneg _)
    have h2 : 0 < (d : ℝ) * numberDensity (f i t₀) * temperature d (m i) (f i t₀) :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hd) hn0) hTp
    rw [hke]; linarith
  let T_ub : Fin N → ℝ := fun k ↦ (2 * E_tot) / ((d : ℝ) * n t₀ k)
  have hT_ub_pos : ∀ k, 0 < T_ub k := fun k ↦ by
    have := (hf_smooth.admissible k t₀ ht₀).numberDensity_pos
    positivity
  have hT_ub_le : ∀ s ∈ Ici t₀, ∀ k, T s k ≤ T_ub k := fun s hs k ↦ by
    have h2E : (∑ i, massDensity (m i) (f i s) * ‖bulkVelocity (m i) (f i s)‖ ^ 2) +
        (d : ℝ) * ∑ i, n s i * T s i = 2 * E_tot := by
      nth_rw 1 [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      calc ∑ i : Fin N, (massDensity (m i) (f i s) * ‖bulkVelocity (m i) (f i s)‖ ^ 2 +
            (d : ℝ) * (n s i * T s i))
          = ∑ i : Fin N, 2 * kineticEnergyDensity (m i) (f i s) :=
            Finset.sum_congr rfl fun i _ ↦ by
              have hke := kineticEnergyDensity_eq (hm i).ne' hd.ne'
                (hf_smooth.admissible i s hs).integrable
                (hf_smooth.admissible i s hs).integrable_smul_id
                (hf_smooth.admissible i s hs).integrable_norm_sq
                (hf_smooth.admissible i s hs).numberDensity_pos.ne'
              rw [hke]; dsimp only [n, T]; ring
        _ = 2 * E_tot := by rw [← Finset.mul_sum, hE_eq s hs]
    have hsum_u : 0 ≤ ∑ i, massDensity (m i) (f i s) * ‖bulkVelocity (m i) (f i s)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (massDensity_def (m i) (f i s) ▸
        mul_pos (hm i) (hf_smooth.admissible i s hs).numberDensity_pos).le (sq_nonneg _)
    have hsingle : (d : ℝ) * (n s k * T s k) ≤ (d : ℝ) * ∑ i, n s i * T s i := by
      rw [Finset.mul_sum]
      exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg d)
        (mul_nonneg (hf_smooth.admissible i s hs).numberDensity_pos.le
          ((hf_smooth.admissible i s hs).temperature_pos hd (hm i)).le)) (Finset.mem_univ k)
    have hdn : 0 < (d : ℝ) * n t₀ k :=
      mul_pos (Nat.cast_pos.mpr hd) (hf_smooth.admissible k t₀ ht₀).numberDensity_pos
    rw [hn_eq s hs k] at hsingle
    dsimp only [T_ub]
    rw [le_div_iff₀ hdn]
    nlinarith
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let hne₂ : ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  let xi_ub : Fin N → Fin N → ℝ := coulombXi eps0 logLambda q m (n t₀) T_ub
  have hxi_ub_pos : ∀ i j, 0 < xi_ub i j := fun i j ↦
    coulombXi_pos heps0 (hlog_ne i j) (hq i) (hq j) (hm i) (hm j)
      (hf_smooth.admissible i t₀ ht₀).numberDensity_pos
      (hf_smooth.admissible j t₀ ht₀).numberDensity_pos (hT_ub_pos i) (hT_ub_pos j)
  let c_ξ : ℝ := (Finset.univ ×ˢ Finset.univ).inf' hne₂ fun p ↦ xi_ub p.1 p.2
  have hc_ξ_pos : 0 < c_ξ := by
    rw [Finset.lt_inf'_iff]; intro p _; exact hxi_ub_pos p.1 p.2
  have hxi_lb : ∀ s ∈ Ici t₀, ∀ i j, c_ξ ≤ xi s i j := fun s hs i j ↦ by
    have h1 : c_ξ ≤ xi_ub i j := by
      dsimp only [c_ξ]
      exact Finset.inf'_le (f := fun p : Fin N × Fin N ↦ xi_ub p.1 p.2)
        (s := Finset.univ ×ˢ Finset.univ) (b := (i, j))
        (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
    have h2 : xi_ub i j ≤ xi s i j := by
      dsimp only [xi_ub, xi]
      rw [coulombXi_def, coulombXi_def, hn_eq s hs i, hn_eq s hs j]
      have hTi_pos := (hf_smooth.admissible i s hs).temperature_pos hd (hm i)
      have hTj_pos := (hf_smooth.admissible j s hs).temperature_pos hd (hm j)
      have hTsum_pos : 0 < T s i / m i + T s j / m j :=
        add_pos (div_pos hTi_pos (hm i)) (div_pos hTj_pos (hm j))
      have hden_pos : 0 < m i * m j * (T s i / m i + T s j / m j) ^ ((3 : ℝ) / 2) :=
        mul_pos (mul_pos (hm i) (hm j)) (Real.rpow_pos_of_pos hTsum_pos _)
      have hden_le : m i * m j * (T s i / m i + T s j / m j) ^ ((3 : ℝ) / 2) ≤
          m i * m j * (T_ub i / m i + T_ub j / m j) ^ ((3 : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hTsum_pos.le ?_ (by norm_num))
          (mul_nonneg (hm i).le (hm j).le)
        exact add_le_add (div_le_div_of_nonneg_right (hT_ub_le s hs i) (hm i).le)
          (div_le_div_of_nonneg_right (hT_ub_le s hs j) (hm j).le)
      have hnum_nonneg : 0 ≤ (2 / (3 * (2 * π) ^ ((3 : ℝ) / 2) * eps0 ^ 2)) *
          (|logLambda i j| * (q i * q j) ^ 2 * n t₀ i * n t₀ j) := by
        have hni : 0 ≤ n t₀ i := (hf_smooth.admissible i t₀ ht₀).numberDensity_pos.le
        have hnj : 0 ≤ n t₀ j := (hf_smooth.admissible j t₀ ht₀).numberDensity_pos.le
        have hpi : 0 ≤ 3 * (2 * π) ^ ((3 : ℝ) / 2) * eps0 ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
            (sq_nonneg _)
        exact mul_nonneg (div_nonneg zero_le_two hpi)
          (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hni) hnj)
      exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    exact h1.trans h2
  let m_min : ℝ := Finset.univ.inf' hne m
  have hm_min_pos : 0 < m_min := by rw [Finset.lt_inf'_iff]; intro i _; exact hm i
  let c_δ : ℝ := c_ξ * m_min
  let c_β : ℝ := c_ξ / 2
  have hc_δ_pos : 0 < c_δ := mul_pos hc_ξ_pos hm_min_pos
  have hc_β_pos : 0 < c_β := half_pos hc_ξ_pos
  refine tendsto_moments_equilibrium hd hN hm hf_smooth hsol hadm hsym hlam_nonneg
    hc_δ_pos hc_β_pos (fun s hs i j _ ↦ ?_) (fun s hs i j _ ↦ ?_)
  · have hκ_pos : kappa i j ≠ 0 :=
      (lt_of_lt_of_le (massThresholdMu_pos (hm i) (hm j)) (hkappa i j)).ne'
    have hδ_eq := deltaParam_proposedCollisionFreq (n := n s) (hm i).ne'
      (hf_smooth.admissible i s hs).numberDensity_pos.ne' ((hmatch s hs).1 i j).1.ne' hκ_pos
    change c_δ ≤ deltaParam m (n s) (lam s) (α s) i j
    rw [hδ_eq]
    have hm_le : m_min ≤ (m i + m j) / 2 := by
      have hi : m_min ≤ m i := Finset.inf'_le m (Finset.mem_univ i)
      have hj : m_min ≤ m j := Finset.inf'_le m (Finset.mem_univ j)
      linarith
    exact mul_le_mul (hxi_lb s hs i j) hm_le hm_min_pos.le ((hmatch s hs).1 i j).1.le
  · have hκ_pos : kappa i j ≠ 0 :=
      (lt_of_lt_of_le (massThresholdMu_pos (hm i) (hm j)) (hkappa i j)).ne'
    have hβ_eq := mul_one_sub_matchedBeta_proposedCollisionFreq (n := n s)
      (hf_smooth.admissible i s hs).numberDensity_pos.ne' ((hmatch s hs).1 i j).1.ne' hκ_pos
    change c_β ≤ n s i * lam s i j * (1 - β s i j)
    rw [hβ_eq]
    exact div_le_div_of_nonneg_right (hxi_lb s hs i j) zero_le_two

end AsymptoticEquilibriumConvergence
end Papers.arxiv_2404_11775
