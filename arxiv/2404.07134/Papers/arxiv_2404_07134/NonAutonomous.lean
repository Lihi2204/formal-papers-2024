module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Smith, Anvaya Shiney-Ajay,
   Emmanuel Fleurantin, Ivo Pasmans, "Investigating Ocean Circulation Dynamics Through Data
   Assimilation: A Mathematical Study Using the Stommel Box Model with Rapid Oscillatory
   Forcings", arXiv:2404.07134v2, https://arxiv.org/abs/2404.07134v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2404_07134.StommelModel

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Non-Autonomous Stommel Box Model and Autonomous Flow Uniqueness

Formalization of Section 2.2 (`The Non-Autonomous Stommel Model`, equations `\eqref{eq:eta1_B}`–
`\eqref{eq:nonaut}`) of Smith, Shiney-Ajay, Fleurantin, and Pasmans (`arXiv:2404.07134v2`,
`main_resubmit.tex`), together with the local Lipschitz and Grönwall
uniqueness properties of the autonomous Stommel vector field:

1. **Seasonal oscillatory forcing and `(Ψ, T)` reformulation** (`\eqref{eq:eta1_B}`–
   `\eqref{eq:nonaut}`): exact equivalence between the non-autonomous `(T, S)` system with
   sinusoidal surface forcing `\eta_1(t) = \eta_{1,\mathrm{auto}} + B\sin(\Omega t)`,
   `\eta_2(t) = \eta_{2,\mathrm{auto}} + \hat{B}\sin(\Omega t)` and the `(Ψ, T)` system with
   differential forcing amplitude `A = B - \hat{B}`.
2. **Bounded-set Lipschitz continuity and uniqueness of autonomous solutions**: explicit Lipschitz
   constant `1 + \eta_3 + 4 R` for `stommelVectorField \eta_1 \eta_2 \eta_3` on
   `Metric.closedBall (0 : ℝ × ℝ) R`, forward uniqueness on compact intervals via
   `dist_le_of_trajectories_ODE_of_mem`, and global uniqueness on `ℝ` for autonomous solutions.

## Main declarations

* `forcingEta1`, `forcingEta2`, `forcingDiffAmp`: seasonal forcing functions and difference
  amplitude `A = B - \hat{B}` (`\eqref{eq:eta1_B}`, `\eqref{eq:eta2_Bhat}`).
* `nonautPsiRHS`, `nonautTempRHS`, `nonaut_TS_equiv_PsiT`: non-autonomous `(Ψ, T)` system
  (`\eqref{eq:nonaut}`) and equivalence with the forced `(T, S)` system.
* `stommelVectorField_lipschitzOnWith_closedBall`: explicit Lipschitz constant on closed balls.
* `stommel_solution_unique_Icc`, `stommel_solution_unique_real`: uniqueness of trajectories of the
  autonomous Stommel ODE system.

## Source correspondence

* `main_resubmit.tex`, Section 2.2, equations `\eqref{eq:eta1_B}`–
  `\eqref{eq:nonaut}`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2404_07134

/-! ### 1. Seasonal Forcing & Equivalence with the `(Ψ, T)` System (`\eqref{eq:nonaut}`) -/

/-- Time-periodic thermal forcing parameter `\eta_1(t) = \eta_{1,\mathrm{auto}} + B\sin(\Omega t)`
(`\eqref{eq:eta1_B}`). -/
noncomputable def forcingEta1 (η₁_auto B Ω t : ℝ) : ℝ :=
  η₁_auto + B * Real.sin (Ω * t)

/-- Time-periodic haline forcing parameter
`\eta_2(t) = \eta_{2,\mathrm{auto}} + \hat{B}\sin(\Omega t)` (`\eqref{eq:eta2_Bhat}`). -/
noncomputable def forcingEta2 (η₂_auto B_hat Ω t : ℝ) : ℝ :=
  η₂_auto + B_hat * Real.sin (Ω * t)

/-- Differential seasonal forcing amplitude `A = B - \hat{B}`. -/
def forcingDiffAmp (B B_hat : ℝ) : ℝ :=
  B - B_hat

/-- Right-hand side of the transport equation in the non-autonomous `(Ψ, T)` system
(`\eqref{eq:nonaut}`). -/
noncomputable def nonautPsiRHS (η₁_auto η₂_auto η₃ A Ω t Ψ T : ℝ) : ℝ :=
  η₁_auto - η₂_auto + (T - Ψ) * η₃ - T - Ψ * |Ψ| + A * Real.sin (Ω * t)

/-- Right-hand side of the temperature equation in the non-autonomous `(Ψ, T)` system
(`\eqref{eq:nonaut}`). -/
noncomputable def nonautTempRHS (η₁_auto B Ω t Ψ T : ℝ) : ℝ :=
  η₁_auto + B * Real.sin (Ω * t) - T * (1 + |Ψ|)

private lemma stommelFieldF_sub_stommelFieldG_eq_nonautPsiRHS
    (η₁_auto η₂_auto η₃ B B_hat Ω t T S : ℝ) :
    stommelFieldF (forcingEta1 η₁_auto B Ω t) T S -
      stommelFieldG (forcingEta2 η₂_auto B_hat Ω t) η₃ T S =
      nonautPsiRHS η₁_auto η₂_auto η₃ (forcingDiffAmp B B_hat) Ω t (T - S) T := by
  simp only [stommelFieldF_def, stommelFieldG_def, forcingEta1, forcingEta2, nonautPsiRHS,
    forcingDiffAmp]
  ring

private lemma stommelFieldF_eq_nonautTempRHS (η₁_auto B Ω t T S : ℝ) :
    stommelFieldF (forcingEta1 η₁_auto B Ω t) T S =
      nonautTempRHS η₁_auto B Ω t (T - S) T := by
  simp only [stommelFieldF_def, forcingEta1, nonautTempRHS]

/-- **Equivalence of forced `(T, S)` and `(Ψ, T)` systems (`\eqref{eq:nonaut}`)**:
with `\Psi(t) = T(t) - S(t)` and `A = B - \hat{B}`, the non-autonomous `(T, S)` ODE system with
oscillatory `\eta_1(t), \eta_2(t)` holds at `t` if and only if the `(Ψ, T)` ODE system
`\eqref{eq:nonaut}` holds at `t`. -/
theorem nonaut_TS_equiv_PsiT {η₁_auto η₂_auto η₃ B B_hat Ω t : ℝ} {T S : ℝ → ℝ} :
    (HasDerivAt T (stommelFieldF (forcingEta1 η₁_auto B Ω t) (T t) (S t)) t ∧
      HasDerivAt S (stommelFieldG (forcingEta2 η₂_auto B_hat Ω t) η₃ (T t) (S t)) t) ↔
    (HasDerivAt (fun s ↦ T s - S s)
      (nonautPsiRHS η₁_auto η₂_auto η₃ (forcingDiffAmp B B_hat) Ω t (T t - S t) (T t)) t ∧
      HasDerivAt T (nonautTempRHS η₁_auto B Ω t (T t - S t) (T t)) t) := by
  constructor
  · rintro ⟨hT, hS⟩
    refine ⟨(hT.sub hS).congr_deriv ?_, hT.congr_deriv ?_⟩
    · exact stommelFieldF_sub_stommelFieldG_eq_nonautPsiRHS
        η₁_auto η₂_auto η₃ B B_hat Ω t (T t) (S t)
    · exact stommelFieldF_eq_nonautTempRHS η₁_auto B Ω t (T t) (S t)
  · rintro ⟨hΨ, hT⟩
    have hS_eq : S = fun s ↦ T s - (T s - S s) := by ext s; ring
    refine ⟨hT.congr_deriv (stommelFieldF_eq_nonautTempRHS η₁_auto B Ω t (T t) (S t)).symm, ?_⟩
    rw [hS_eq]
    refine (hT.sub hΨ).congr_deriv ?_
    simp only [nonautTempRHS, nonautPsiRHS, stommelFieldG_def, forcingEta2, forcingDiffAmp]
    have hinner : T t - (T t - (T t - S t)) = T t - S t := by ring
    rw [hinner]
    ring

/-- At zero seasonal forcing (`B = \hat{B} = 0`), the non-autonomous forcing parameters reduce to
their autonomous baseline values `\eta_{1,\mathrm{auto}}` and `\eta_{2,\mathrm{auto}}`. -/
theorem nonaut_zero_forcing_reduction (η₁_auto η₂_auto η₃ Ω t Ψ T : ℝ) :
    forcingEta1 η₁_auto 0 Ω t = η₁_auto ∧
      forcingEta2 η₂_auto 0 Ω t = η₂_auto ∧
      forcingDiffAmp 0 0 = 0 ∧
      nonautPsiRHS η₁_auto η₂_auto η₃ 0 Ω t Ψ T =
        stommelFieldF η₁_auto T (T - Ψ) - stommelFieldG η₂_auto η₃ T (T - Ψ) ∧
      nonautTempRHS η₁_auto 0 Ω t Ψ T = stommelFieldF η₁_auto T (T - Ψ) := by
  refine ⟨by simp [forcingEta1], by simp [forcingEta2], by simp [forcingDiffAmp], ?_, ?_⟩
  · simp only [nonautPsiRHS, stommelFieldF_def, stommelFieldG_def]
    have hsub : T - (T - Ψ) = Ψ := by ring
    rw [hsub]
    ring
  · simp only [nonautTempRHS, stommelFieldF_def]
    have hsub : T - (T - Ψ) = Ψ := by ring
    rw [hsub]
    ring

/-! ### 2. Bounded-Ball Lipschitz Continuity & Uniqueness of Autonomous Solutions -/

private lemma abs_diff_abs_sub_le (p q : ℝ × ℝ) :
    |(|p.1 - p.2| - |q.1 - q.2|)| ≤ 2 * ‖p - q‖ := by
  have h1 : |(|p.1 - p.2| - |q.1 - q.2|)| ≤ |(p.1 - p.2) - (q.1 - q.2)| :=
    abs_abs_sub_abs_le_abs_sub _ _
  have h2 : |(p.1 - p.2) - (q.1 - q.2)| ≤ |p.1 - q.1| + |p.2 - q.2| := by
    rw [show (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) by ring]
    exact abs_sub _ _
  have hp1 : |p.1 - q.1| ≤ ‖p - q‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_fst_le (p - q))
  have hp2 : |p.2 - q.2| ≤ ‖p - q‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_snd_le (p - q))
  linarith

/-- On `Metric.closedBall (0 : ℝ × ℝ) R` (`0 ≤ R`), the autonomous Stommel vector field
`stommelVectorField \eta_1 \eta_2 \eta_3` is Lipschitz with constant `1 + \eta_3 + 4 R`. -/
theorem stommelVectorField_lipschitzOnWith_closedBall {η₁ η₂ η₃ R : ℝ}
    (hη₃ : 0 ≤ η₃) (hR : 0 ≤ R) :
    LipschitzOnWith ⟨1 + η₃ + 4 * R, by positivity⟩
      (stommelVectorField η₁ η₂ η₃) (Metric.closedBall (0 : ℝ × ℝ) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hp hq
  have hp1 : |p.1| ≤ R := (Real.norm_eq_abs _).symm.trans_le ((norm_fst_le p).trans hp)
  have hp2 : |p.2| ≤ R := (Real.norm_eq_abs _).symm.trans_le ((norm_snd_le p).trans hp)
  have hq1 : |q.1| ≤ R := (Real.norm_eq_abs _).symm.trans_le ((norm_fst_le q).trans hq)
  have hq2 : |q.2| ≤ R := (Real.norm_eq_abs _).symm.trans_le ((norm_snd_le q).trans hq)
  have hdp1 : |p.1 - q.1| ≤ ‖p - q‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_fst_le (p - q))
  have hdp2 : |p.2 - q.2| ≤ ‖p - q‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_snd_le (p - q))
  have habs_p : |p.1 - p.2| ≤ 2 * R := by
    calc |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub _ _
      _ ≤ R + R := add_le_add hp1 hp2
      _ = 2 * R := by ring
  have hdiff_abs := abs_diff_abs_sub_le p q
  have hf_bound : |stommelFieldF η₁ p.1 p.2 - stommelFieldF η₁ q.1 q.2| ≤
      (1 + η₃ + 4 * R) * ‖p - q‖ := by
    have hid : stommelFieldF η₁ p.1 p.2 - stommelFieldF η₁ q.1 q.2 =
        -(p.1 - q.1) - ((p.1 - q.1) * |p.1 - p.2| + q.1 * (|p.1 - p.2| - |q.1 - q.2|)) := by
      simp only [stommelFieldF_def]; ring
    have htri1 := abs_sub (-(p.1 - q.1))
      ((p.1 - q.1) * |p.1 - p.2| + q.1 * (|p.1 - p.2| - |q.1 - q.2|))
    have htri2 := abs_add_le ((p.1 - q.1) * |p.1 - p.2|) (q.1 * (|p.1 - p.2| - |q.1 - q.2|))
    have hneg : |-(p.1 - q.1)| = |p.1 - q.1| := abs_neg _
    have hm1 : |p.1 - q.1| * |p.1 - p.2| ≤ ‖p - q‖ * (2 * R) :=
      mul_le_mul hdp1 habs_p (abs_nonneg _) (norm_nonneg _)
    have hm2 : |q.1| * |(|p.1 - p.2| - |q.1 - q.2|)| ≤ R * (2 * ‖p - q‖) :=
      mul_le_mul hq1 hdiff_abs (abs_nonneg _) hR
    rw [abs_mul, abs_mul, abs_abs] at htri2
    have hnonneg_norm : 0 ≤ η₃ * ‖p - q‖ := mul_nonneg hη₃ (norm_nonneg _)
    have hgoal : |-(p.1 - q.1) - ((p.1 - q.1) * |p.1 - p.2| + q.1 * (|p.1 - p.2| - |q.1 - q.2|))| ≤
        (1 + η₃ + 4 * R) * ‖p - q‖ := by linarith
    simpa only [← hid] using hgoal
  have hg_bound : |stommelFieldG η₂ η₃ p.1 p.2 - stommelFieldG η₂ η₃ q.1 q.2| ≤
      (1 + η₃ + 4 * R) * ‖p - q‖ := by
    have hid : stommelFieldG η₂ η₃ p.1 p.2 - stommelFieldG η₂ η₃ q.1 q.2 =
        -η₃ * (p.2 - q.2) - ((p.2 - q.2) * |p.1 - p.2| + q.2 * (|p.1 - p.2| - |q.1 - q.2|)) := by
      simp only [stommelFieldG_def]; ring
    have htri1 := abs_sub (-η₃ * (p.2 - q.2))
      ((p.2 - q.2) * |p.1 - p.2| + q.2 * (|p.1 - p.2| - |q.1 - q.2|))
    have htri2 := abs_add_le ((p.2 - q.2) * |p.1 - p.2|) (q.2 * (|p.1 - p.2| - |q.1 - q.2|))
    have hneg : |-η₃ * (p.2 - q.2)| = η₃ * |p.2 - q.2| := by
      rw [abs_mul, abs_neg, abs_of_nonneg hη₃]
    have hlin : η₃ * |p.2 - q.2| ≤ η₃ * ‖p - q‖ := mul_le_mul_of_nonneg_left hdp2 hη₃
    have hm1 : |p.2 - q.2| * |p.1 - p.2| ≤ ‖p - q‖ * (2 * R) :=
      mul_le_mul hdp2 habs_p (abs_nonneg _) (norm_nonneg _)
    have hm2 : |q.2| * |(|p.1 - p.2| - |q.1 - q.2|)| ≤ R * (2 * ‖p - q‖) :=
      mul_le_mul hq2 hdiff_abs (abs_nonneg _) hR
    rw [abs_mul, abs_mul, abs_abs] at htri2
    have hnonneg_norm : 0 ≤ ‖p - q‖ := norm_nonneg _
    have hgoal :
        |-η₃ * (p.2 - q.2) - ((p.2 - q.2) * |p.1 - p.2| + q.2 * (|p.1 - p.2| - |q.1 - q.2|))| ≤
          (1 + η₃ + 4 * R) * ‖p - q‖ := by
      linarith
    simpa only [← hid] using hgoal
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · change |stommelFieldF η₁ p.1 p.2 - stommelFieldF η₁ q.1 q.2| ≤ (1 + η₃ + 4 * R) * ‖p - q‖
    exact hf_bound
  · change |stommelFieldG η₂ η₃ p.1 p.2 - stommelFieldG η₂ η₃ q.1 q.2| ≤ (1 + η₃ + 4 * R) * ‖p - q‖
    exact hg_bound

/-- Forward uniqueness on compact intervals `[a, b]` for solutions of the autonomous Stommel
ODE system (`\eqref{eq:dimensionless}`) with `\eta_3 \ge 0`. -/
theorem stommel_solution_unique_Icc {η₁ η₂ η₃ a b : ℝ} (hη₃ : 0 ≤ η₃)
    {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hγ₁ : ∀ t ∈ Set.Icc a b, HasDerivAt γ₁ (stommelVectorField η₁ η₂ η₃ (γ₁ t)) t)
    (hγ₂ : ∀ t ∈ Set.Icc a b, HasDerivAt γ₂ (stommelVectorField η₁ η₂ η₃ (γ₂ t)) t)
    (ha : γ₁ a = γ₂ a) :
    ∀ t ∈ Set.Icc a b, γ₁ t = γ₂ t := by
  by_cases hab : a ≤ b
  · have hcont₁ : ContinuousOn γ₁ (Set.Icc a b) :=
      fun t ht ↦ (hγ₁ t ht).continuousAt.continuousWithinAt
    have hcont₂ : ContinuousOn γ₂ (Set.Icc a b) :=
      fun t ht ↦ (hγ₂ t ht).continuousAt.continuousWithinAt
    obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁
    obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₂
    let R : ℝ := max (max R₁ R₂) 0
    have hR : 0 ≤ R := le_max_right _ _
    have hlip := stommelVectorField_lipschitzOnWith_closedBall (η₁ := η₁) (η₂ := η₂) hη₃ hR
    have hdist := dist_le_of_trajectories_ODE_of_mem
      (δ := 0)
      (v := fun _ ↦ stommelVectorField η₁ η₂ η₃)
      (s := fun _ ↦ Metric.closedBall (0 : ℝ × ℝ) R)
      (fun _ _ ↦ hlip)
      hcont₁
      (fun t ht ↦ (hγ₁ t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hR₁ t (Set.Ico_subset_Icc_self ht)).trans
          ((le_max_left R₁ R₂).trans (le_max_left _ _)))
      hcont₂
      (fun t ht ↦ (hγ₂ t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hR₂ t (Set.Ico_subset_Icc_self ht)).trans
          ((le_max_right R₁ R₂).trans (le_max_left _ _)))
      (by simp [ha])
    intro t ht
    have h0 := hdist t ht
    rw [zero_mul] at h0
    exact dist_le_zero.mp h0
  · intro t ht
    linarith [ht.1, ht.2]

/-- Global uniqueness on `ℝ` for solutions of the autonomous Stommel ODE system
(`\eqref{eq:dimensionless}`) with `\eta_3 \ge 0`. -/
theorem stommel_solution_unique_real {η₁ η₂ η₃ t₀ : ℝ} (hη₃ : 0 ≤ η₃)
    {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hγ₁ : ∀ t, HasDerivAt γ₁ (stommelVectorField η₁ η₂ η₃ (γ₁ t)) t)
    (hγ₂ : ∀ t, HasDerivAt γ₂ (stommelVectorField η₁ η₂ η₃ (γ₂ t)) t)
    (ht₀ : γ₁ t₀ = γ₂ t₀) (t : ℝ) :
    γ₁ t = γ₂ t := by
  by_cases hle : t₀ ≤ t
  · exact stommel_solution_unique_Icc hη₃ (fun s _ ↦ hγ₁ s) (fun s _ ↦ hγ₂ s) ht₀ t ⟨hle, le_rfl⟩
  · have hlt : t < t₀ := lt_of_not_ge hle
    let ψ₁ : ℝ → ℝ × ℝ := fun s ↦ γ₁ (-s)
    let ψ₂ : ℝ → ℝ × ℝ := fun s ↦ γ₂ (-s)
    have hcont₁ : ContinuousOn ψ₁ (Set.Icc (-t₀) (-t)) :=
      fun s _ ↦ ((hγ₁ (-s)).continuousAt.comp continuous_neg.continuousAt).continuousWithinAt
    have hcont₂ : ContinuousOn ψ₂ (Set.Icc (-t₀) (-t)) :=
      fun s _ ↦ ((hγ₂ (-s)).continuousAt.comp continuous_neg.continuousAt).continuousWithinAt
    obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁
    obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₂
    let R : ℝ := max (max R₁ R₂) 0
    have hR : 0 ≤ R := le_max_right _ _
    have hlip := (stommelVectorField_lipschitzOnWith_closedBall (η₁ := η₁) (η₂ := η₂) hη₃ hR).neg
    have hderiv_rev : ∀ (ψ : ℝ → ℝ × ℝ),
        (∀ s, HasDerivAt ψ (stommelVectorField η₁ η₂ η₃ (ψ s)) s) →
        ∀ s, HasDerivAt (fun u ↦ ψ (-u)) (-stommelVectorField η₁ η₂ η₃ (ψ (-s))) s := by
      intro ψ hψ s
      refine ((hψ (-s)).scomp s (hasDerivAt_id s).neg).congr_deriv ?_
      simp
    have hdist := dist_le_of_trajectories_ODE_of_mem
      (δ := 0)
      (v := fun _ ↦ -stommelVectorField η₁ η₂ η₃)
      (s := fun _ ↦ Metric.closedBall (0 : ℝ × ℝ) R)
      (fun _ _ ↦ hlip)
      hcont₁
      (fun s _ ↦ (hderiv_rev γ₁ hγ₁ s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hR₁ s (Set.Ico_subset_Icc_self hs)).trans
          ((le_max_left R₁ R₂).trans (le_max_left _ _)))
      hcont₂
      (fun s _ ↦ (hderiv_rev γ₂ hγ₂ s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hR₂ s (Set.Ico_subset_Icc_self hs)).trans
          ((le_max_right R₁ R₂).trans (le_max_left _ _)))
      (by simp [ψ₁, ψ₂, ht₀])
    have h0 := hdist (-t) ⟨by linarith, le_rfl⟩
    rw [zero_mul] at h0
    have heq := dist_le_zero.mp h0
    simpa [ψ₁, ψ₂] using heq

end Papers.arxiv_2404_07134
