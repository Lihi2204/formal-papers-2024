module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cicolani, Elisa Continelli, Cristina
   Pignotti, "First and second-order Cucker-Smale models with non-universal interaction, time
   delay and communication failures", arXiv:2407.06647, https://arxiv.org/abs/2407.06647, DOI:
   https://doi.org/10.1007/s10884-025-10452-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06647.SecondOrderBounds

/-!
# Second-Order Cucker–Smale Contraction and Minimal Delayed Influence

Asymptotic flocking predicate (`Definition \ref{unflock}`), running spatial diameter maximum,
minimal delayed influence function `\tilde\phi` (`\eqref{weightlowerbound}`), step-wise shrinkage
constants (`\Gamma_1`, `\Gamma_{n+1}`, `C^*`), and directional velocity contraction estimates for
Carathéodory solutions of the delayed non-universal second-order Cucker–Smale system.

## Main declarations

- **Asymptotic flocking predicate**: `CuckerSmaleNonUniversal.soExhibitsAsymptoticFlocking`,
  `CuckerSmaleNonUniversal.soExhibitsAsymptoticFlocking_iff`,
  `CuckerSmaleNonUniversal.soExhibitsAsymptoticFlocking_iff_sSup`.
- **Running spatial diameter and influence lower bound**:
  `CuckerSmaleNonUniversal.soRunningMaxPosDiam`,
  `CuckerSmaleNonUniversal.soRunningMaxPosDiam_nonneg`,
  `CuckerSmaleNonUniversal.agentDiameter_le_soRunningMaxPosDiam`,
  `CuckerSmaleNonUniversal.soRunningMaxPosDiam_mono`,
  `CuckerSmaleNonUniversal.soInfRadius_nonneg`,
  `CuckerSmaleNonUniversal.soInfInfluenceAt`, `CuckerSmaleNonUniversal.soInfInfluenceAt_pos`,
  `CuckerSmaleNonUniversal.soInfInfluenceAt_le_influenceSup`,
  `CuckerSmaleNonUniversal.soInfInfluenceAt_anti`,
  `CuckerSmaleNonUniversal.soInfInfluenceAt_le_psi_delayed`,
  `CuckerSmaleNonUniversal.soInfInfluenceAt_le_commRateSO`.
- **Shrinkage constants and velocity contraction**: `CuckerSmaleNonUniversal.soCoeffStar`,
  `CuckerSmaleNonUniversal.soCoeffStar_pos`, `CuckerSmaleNonUniversal.soShrinkage`,
  `CuckerSmaleNonUniversal.soShrinkage_eq_formula`,
  `CuckerSmaleNonUniversal.soShrinkage_eq_coeffStar_mul`,
  `CuckerSmaleNonUniversal.soShrinkage_mem_Ioo`,
  `CuckerSmaleNonUniversal.so_vel_inner_contraction_step`,
  `CuckerSmaleNonUniversal.so_vel_inner_contraction_zero`,
  `CuckerSmaleNonUniversal.so_vel_inner_osc_contraction`,
  `CuckerSmaleNonUniversal.soVelPeriodDiam_succ_le_shrink`.

## Source correspondence

- C. Cicolani, E. Continelli, C. Pignotti, *First and second-order Cucker-Smale models with
  non-universal interaction, time delay and communication failures* (2024), Section 3 and
  Subsection 3.2: Definition `\ref{unflock}`, `\tilde\phi` and `\eqref{weightlowerbound}`,
  Proposition `\ref{lemma 3cs}` (`\eqref{Bcs}`, `\eqref{Gammacs}`), Proposition `\ref{lemma3'cs}`
  (`\eqref{B'cs}`, `\eqref{Gammancs}`), `\eqref{claim1}`, `\eqref{claim1eq}`, `\eqref{F_n}`,
  `\eqref{F_neq}`, `\eqref{gammaneq}`, and `C^*`.

## Formalization Notes

Section 3 of the manuscript writes `K` instead of `\tilde K := \lVert \tilde\psi \rVert_\infty`
in `\eqref{Gammacs}`, `\eqref{Gammancs}`, and the definition of `C^*`; `soCoeffStar` and
`soShrinkage` use the second-order supremum `influenceSup ψtilde` (`\tilde K`).
-/

@[expose] public section

namespace CuckerSmaleNonUniversal

open Filter MeasureTheory Set
open scoped InnerProductSpace

/-! ### Asymptotic flocking definition -/

section FlockingDef

/-- Asymptotic flocking for a second-order trajectory `(x, v)`: the position diameter stays
uniformly bounded on `[-τMax, ∞)` by a positive constant `dStar`, and the velocity diameter
tends to `0` as `t → ∞`. -/
def soExhibitsAsymptoticFlocking {V : Type*} {d : ℕ}
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) : Prop :=
  (∃ dStar : ℝ, 0 < dStar ∧ ∀ t : ℝ, -τMax ≤ t → agentDiameter x t ≤ dStar) ∧
    Filter.Tendsto (agentDiameter v) Filter.atTop (nhds 0)

/-- Definitional unfolding of `soExhibitsAsymptoticFlocking`. -/
lemma soExhibitsAsymptoticFlocking_def {V : Type*} {d : ℕ}
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    soExhibitsAsymptoticFlocking x v τMax =
      ((∃ dStar : ℝ, 0 < dStar ∧ ∀ t : ℝ, -τMax ≤ t → agentDiameter x t ≤ dStar) ∧
        Filter.Tendsto (agentDiameter v) Filter.atTop (nhds 0)) := rfl

@[simp, grind =]
theorem soExhibitsAsymptoticFlocking_iff {V : Type*} {d : ℕ}
    {x v : V → ℝ → EuclideanSpace ℝ (Fin d)} {τMax : ℝ} :
    soExhibitsAsymptoticFlocking x v τMax ↔
      (∃ dStar : ℝ, 0 < dStar ∧ ∀ t : ℝ, -τMax ≤ t → agentDiameter x t ≤ dStar) ∧
        Filter.Tendsto (agentDiameter v) Filter.atTop (nhds 0) := .rfl

/-- Equivalence between pointwise spatial diameter boundedness and boundedness of the supremum
`sSup (agentDiameter x '' Set.Ici (-τMax))` when `0 ≤ τMax`. -/
theorem soExhibitsAsymptoticFlocking_iff_sSup {V : Type*} {d : ℕ}
    {x v : V → ℝ → EuclideanSpace ℝ (Fin d)} {τMax : ℝ} (hτMax : 0 ≤ τMax) :
    soExhibitsAsymptoticFlocking x v τMax ↔
      (∃ dStar : ℝ, 0 < dStar ∧ BddAbove (agentDiameter x '' Set.Ici (-τMax)) ∧
          sSup (agentDiameter x '' Set.Ici (-τMax)) ≤ dStar) ∧
        Filter.Tendsto (agentDiameter v) Filter.atTop (nhds 0) := by
  rw [soExhibitsAsymptoticFlocking_iff]
  refine and_congr_left' (exists_congr fun dStar ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · have hbdd : BddAbove (agentDiameter x '' Set.Ici (-τMax)) :=
      ⟨dStar, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h t ht⟩
    refine ⟨hbdd, csSup_le ⟨agentDiameter x 0, 0, Set.mem_Ici.mpr (by linarith), rfl⟩ ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  · intro t ht
    exact (le_csSup h.1 ⟨t, ht, rfl⟩).trans h.2

end FlockingDef

/-! ### Running spatial diameter and minimal delayed influence -/

section RunningInfluence

variable {V : Type*} {d : ℕ}

private lemma continuousOn_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ s.sup' hs fun i ↦ f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hc_a : ContinuousOn (f a) S := hf a (Finset.mem_insert_self a s)
      have hc_s : ContinuousOn (fun t ↦ s.sup' hne fun i ↦ f i t) S :=
        ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun t ↦ (insert a s).sup' hs fun i ↦ f i t) =
          (fun t ↦ f a t) ⊔ (fun t ↦ s.sup' hne fun i ↦ f i t) := by
        ext t; exact Finset.sup'_insert hne (fun i ↦ f i t)
      rw [heq]
      exact hc_a.sup hc_s

private lemma agentDiameter_eq_sup' [Fintype V] [Nonempty V]
    (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    agentDiameter y t =
      Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ ‖y p.1 t - y p.2 t‖ := by
  refine le_antisymm ?_ ?_
  · exact agentDiameter_le fun i j ↦ Finset.le_sup' (f := fun p : V × V ↦ ‖y p.1 t - y p.2 t‖)
      (Finset.mem_univ (i, j))
  · exact Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ norm_sub_le_agentDiameter y t p.1 p.2

private lemma continuousOn_agentDiameter [Fintype V] (hN : 2 ≤ Fintype.card V)
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {S : Set ℝ}
    (hy : ∀ i : V, ContinuousOn (y i) S) :
    ContinuousOn (agentDiameter y) S := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have heq : agentDiameter y =
      fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ ‖y p.1 t - y p.2 t‖ := by
    ext t; exact agentDiameter_eq_sup' y t
  rw [heq]
  exact continuousOn_finset_sup' Finset.univ Finset.univ_nonempty fun p _ ↦
    ((hy p.1).sub (hy p.2)).norm

/-- Running maximum of the spatial diameter `max_{s ∈ [-τMax, t]} d_X(s)`. -/
noncomputable def soRunningMaxPosDiam (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (τMax t : ℝ) : ℝ :=
  maxOnIcc (agentDiameter x) (-τMax) t

/-- Definitional unfolding of `soRunningMaxPosDiam`. -/
lemma soRunningMaxPosDiam_def (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax t : ℝ) :
    soRunningMaxPosDiam x τMax t = maxOnIcc (agentDiameter x) (-τMax) t := rfl

/-- Nonnegativity of `soRunningMaxPosDiam`. -/
theorem soRunningMaxPosDiam_nonneg (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax t : ℝ) :
    0 ≤ soRunningMaxPosDiam x τMax t := by
  rw [soRunningMaxPosDiam_def, maxOnIcc_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ agentDiameter_nonneg x _

/-- Pointwise bound `d_X(s) ≤ soRunningMaxPosDiam x τMax t` for `s ∈ [-τMax, t]`. -/
theorem agentDiameter_le_soRunningMaxPosDiam [Fintype V] (hN : 2 ≤ Fintype.card V)
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} {τMax t s : ℝ}
    (hx : ∀ i : V, ContinuousOn (x i) (Set.Ici (-τMax))) (hs : s ∈ Set.Icc (-τMax) t) :
    agentDiameter x s ≤ soRunningMaxPosDiam x τMax t := by
  rw [soRunningMaxPosDiam_def]
  exact le_maxOnIcc ((continuousOn_agentDiameter hN hx).mono Set.Icc_subset_Ici_self) hs

/-- Monotonicity of `soRunningMaxPosDiam x τMax` in `t`. -/
theorem soRunningMaxPosDiam_mono [Fintype V] (hN : 2 ≤ Fintype.card V)
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} {τMax t₁ t₂ : ℝ}
    (hx : ∀ i : V, ContinuousOn (x i) (Set.Ici (-τMax)))
    (ht₁ : -τMax ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    soRunningMaxPosDiam x τMax t₁ ≤ soRunningMaxPosDiam x τMax t₂ := by
  rw [soRunningMaxPosDiam_def, soRunningMaxPosDiam_def]
  exact maxOnIcc_mono_interval ht₁ le_rfl ht₁₂
    ((continuousOn_agentDiameter hN hx).mono Set.Icc_subset_Ici_self)

/-- Minimal influence threshold
`φ̃(t) = min { ψ̃(r) | r ∈ [0, τMax * C₀^V + M₀^X + max_{s ∈ [-τMax, t]} d_X(s)] }`. -/
noncomputable def soInfInfluenceAt (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax t : ℝ) : ℝ :=
  minOnIcc ψtilde 0
    (τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax + soRunningMaxPosDiam x τMax t)

/-- Definitional unfolding of `soInfInfluenceAt`. -/
lemma soInfInfluenceAt_def (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax t : ℝ) :
    soInfInfluenceAt ψtilde x v τMax t = minOnIcc ψtilde 0
      (τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax + soRunningMaxPosDiam x τMax t) :=
  rfl

/-- Nonnegativity of the upper radius `τMax * C₀^V + M₀^X + max_{s ∈ [-τMax, t]} d_X(s)`. -/
theorem soInfRadius_nonneg (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) {τMax : ℝ}
    (hτMax : 0 ≤ τMax) (t : ℝ) :
    0 ≤ τMax * soVelInitNormBound v τMax + soPosInitOsc x τMax + soRunningMaxPosDiam x τMax t :=
  add_nonneg (add_nonneg (mul_nonneg hτMax (soVelInitNormBound_nonneg v τMax))
    (soPosInitOsc_nonneg x τMax)) (soRunningMaxPosDiam_nonneg x τMax t)

/-- Positivity of `soInfInfluenceAt ψtilde x v τMax t` for all `t : ℝ` (when `0 ≤ τMax`,
`ψtilde` is continuous and positive). -/
theorem soInfInfluenceAt_pos {ψtilde : ℝ → ℝ} (hψ_cont : Continuous ψtilde)
    (hψ_pos : ∀ r : ℝ, 0 < ψtilde r) (x v : V → ℝ → EuclideanSpace ℝ (Fin d))
    {τMax : ℝ} (hτMax : 0 ≤ τMax) (t : ℝ) :
    0 < soInfInfluenceAt ψtilde x v τMax t := by
  rw [soInfInfluenceAt_def]
  obtain ⟨r, _, hr⟩ := exists_mem_Icc_eq_minOnIcc (soInfRadius_nonneg x v hτMax t)
    hψ_cont.continuousOn
  exact hr ▸ hψ_pos r

/-- Upper bound `soInfInfluenceAt ψtilde x v τMax t ≤ influenceSup ψtilde`. -/
theorem soInfInfluenceAt_le_influenceSup {ψtilde : ℝ → ℝ} (hψ_cont : Continuous ψtilde)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (x v : V → ℝ → EuclideanSpace ℝ (Fin d))
    {τMax : ℝ} (hτMax : 0 ≤ τMax) (t : ℝ) :
    soInfInfluenceAt ψtilde x v τMax t ≤ influenceSup ψtilde := by
  rw [soInfInfluenceAt_def]
  exact (minOnIcc_le hψ_cont.continuousOn
    (Set.left_mem_Icc.mpr (soInfRadius_nonneg x v hτMax t))).trans (le_influenceSup hψ_bdd 0)

/-- Antitonicity of `soInfInfluenceAt ψtilde x v τMax` in `t`. -/
theorem soInfInfluenceAt_anti [Fintype V] (hN : 2 ≤ Fintype.card V)
    {ψtilde : ℝ → ℝ} (hψ_cont : Continuous ψtilde)
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (v : V → ℝ → EuclideanSpace ℝ (Fin d))
    {τMax t₁ t₂ : ℝ} (hτMax : 0 ≤ τMax)
    (hx : ∀ i : V, ContinuousOn (x i) (Set.Ici (-τMax)))
    (ht₁ : -τMax ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    soInfInfluenceAt ψtilde x v τMax t₂ ≤ soInfInfluenceAt ψtilde x v τMax t₁ := by
  rw [soInfInfluenceAt_def, soInfInfluenceAt_def]
  exact minOnIcc_anti_interval (soInfRadius_nonneg x v hτMax t₁) le_rfl
    (add_le_add_right (soRunningMaxPosDiam_mono hN hx ht₁ ht₁₂) _) hψ_cont.continuousOn

/-- Delayed influence lower bound `φ̃(t) ≤ ψ̃(‖xᵢ(t) - xⱼ(t - τᵢⱼ(t))‖)` for `t ≥ 0`. -/
theorem soInfInfluenceAt_le_psi_delayed [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} {α : V → V → ℝ → ℝ} {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ}
    {τMax : ℝ} {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ_cont : Continuous ψtilde) (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde))
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hτMax : 0 ≤ τMax) {i j : V} {t : ℝ} (ht : 0 ≤ t) :
    soInfInfluenceAt ψtilde x v τMax t ≤ ψtilde ‖x i t - x j (t - τ i j t)‖ := by
  have hx_cont := (isSecondOrderSolution_iff.mp hsol).1
  have hdist := so_norm_pos_sub_delayed_le hN hsol hα hτ hψ_nonneg hψ_bdd i j t ht
  have hdiam := agentDiameter_le_soRunningMaxPosDiam hN hx_cont (s := t) ⟨by linarith, le_rfl⟩
  rw [soInfInfluenceAt_def]
  exact minOnIcc_le hψ_cont.continuousOn ⟨norm_nonneg _, by linarith⟩

/-- Uniform communication-weight lower bound
`φ̃(t) / (N - 1) ≤ commRateSO ψtilde τ x i j t` for all `t ≥ 0`. -/
theorem soInfInfluenceAt_le_commRateSO [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} {α : V → V → ℝ → ℝ} {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ}
    {τMax : ℝ} {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ_cont : Continuous ψtilde) (hψ_nonneg : ∀ r : ℝ, 0 ≤ ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde))
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hτMax : 0 ≤ τMax) {i j : V} {t : ℝ} (ht : 0 ≤ t) :
    soInfInfluenceAt ψtilde x v τMax t / ((Fintype.card V : ℝ) - 1) ≤
      commRateSO ψtilde τ x i j t :=
  le_commRateSO hN
    (soInfInfluenceAt_le_psi_delayed hN hψ_cont hψ_nonneg hψ_bdd hsol hα hτ hτMax ht)

end RunningInfluence

/-! ### Shrinkage constants and directional velocity contraction -/

section ShrinkageAndContraction

variable {V : Type*} {d : ℕ} [Fintype V]

/-- Constant prefactor `C^* = exp(-Ktilde * ((1/2 * (γ^2 + 3γ))(T + τ) + τ)) * (α̃ / (N - 1))^γ`. -/
noncomputable def soCoeffStar (D : Digraph V) (T τMax αTilde Ktilde : ℝ) : ℝ :=
  Real.exp (-Ktilde * ((1 / 2 * ((D.diam : ℝ) ^ 2 + 3 * (D.diam : ℝ))) * (T + τMax) + τMax)) *
    (αTilde / ((Fintype.card V : ℝ) - 1)) ^ D.diam

/-- Definitional unfolding of `soCoeffStar`. -/
lemma soCoeffStar_def (D : Digraph V) (T τMax αTilde Ktilde : ℝ) :
    soCoeffStar D T τMax αTilde Ktilde =
      Real.exp (-Ktilde *
          ((1 / 2 * ((D.diam : ℝ) ^ 2 + 3 * (D.diam : ℝ))) * (T + τMax) + τMax)) *
        (αTilde / ((Fintype.card V : ℝ) - 1)) ^ D.diam := rfl

/-- Positivity of `soCoeffStar` when `N ≥ 2` and `0 < αTilde`. -/
theorem soCoeffStar_pos (hN : 2 ≤ Fintype.card V) (D : Digraph V) (T τMax Ktilde : ℝ)
    {αTilde : ℝ} (hα : 0 < αTilde) : 0 < soCoeffStar D T τMax αTilde Ktilde := by
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
    linarith
  rw [soCoeffStar_def]
  exact mul_pos (Real.exp_pos _) (pow_pos (div_pos hα hden) D.diam)

/-- Step-`n` directional velocity shrinkage constant `Γ_n` (for `n ≥ 1`, `Γ_{n+1}` is at index
`n + 1`, and `Γ_1` is at index `1`). -/
noncomputable def soShrinkage (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) (n : ℕ) : ℝ :=
  stepShrinkage (Fintype.card V) (influenceSup ψtilde)
    (soInfInfluenceAt ψtilde x v τMax ((n : ℝ) * timePeriod D T τMax))
    T τMax αTilde D.diam D.diam

/-- Definitional unfolding of `soShrinkage`. -/
lemma soShrinkage_def (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) (n : ℕ) :
    soShrinkage D ψtilde x v T τMax αTilde n =
      stepShrinkage (Fintype.card V) (influenceSup ψtilde)
        (soInfInfluenceAt ψtilde x v τMax ((n : ℝ) * timePeriod D T τMax))
        T τMax αTilde D.diam D.diam := rfl

/-- Closed-form expression for the step-`n` directional velocity shrinkage factor
`soShrinkage D ψtilde x v T τMax αTilde n`. -/
theorem soShrinkage_eq_formula (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) (n : ℕ) :
    soShrinkage D ψtilde x v T τMax αTilde n =
      Real.exp (-influenceSup ψtilde *
          ((1 / 2 * ((D.diam : ℝ) ^ 2 + 3 * (D.diam : ℝ))) * (T + τMax) + τMax)) *
        (soInfInfluenceAt ψtilde x v τMax ((n : ℝ) * timePeriod D T τMax) *
          αTilde / ((Fintype.card V : ℝ) - 1)) ^ D.diam := by
  rw [soShrinkage_def, stepShrinkage_def]
  congr 3
  ring

/-- Factorization identity `Γ_n = C^* * φ̃(n L)^γ` separating the constant prefactor `soCoeffStar`
from the minimal delayed influence power. -/
theorem soShrinkage_eq_coeffStar_mul (D : Digraph V) (ψtilde : ℝ → ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (T τMax αTilde : ℝ) (n : ℕ) :
    soShrinkage D ψtilde x v T τMax αTilde n =
      soCoeffStar D T τMax αTilde (influenceSup ψtilde) *
        (soInfInfluenceAt ψtilde x v τMax ((n : ℝ) * timePeriod D T τMax)) ^ D.diam := by
  rw [soShrinkage_eq_formula, soCoeffStar_def, mul_div_right_comm, mul_pow]
  ring

/-- Under `(PE)` on a strongly connected digraph (`N ≥ 2`), positive bounded continuous `ψtilde`,
and `0 < τMax`, every `soShrinkage ... n` lies strictly in `(0, 1)`. -/
theorem soShrinkage_mem_Ioo {D : Digraph V} {α : V → V → ℝ → ℝ} {ψtilde : ℝ → ℝ}
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) {T τMax αTilde : ℝ}
    (hN : 2 ≤ Fintype.card V) (hD : D.IsStronglyConnected) (hτMax : 0 < τMax)
    (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1) (n : ℕ) :
    soShrinkage D ψtilde x v T τMax αTilde n ∈ Set.Ioo 0 1 := by
  have hc₀_pos := soInfInfluenceAt_pos hψ_cont hψ_pos x v hτMax.le ((n : ℝ) * timePeriod D T τMax)
  have hc₀_le :=
    soInfInfluenceAt_le_influenceSup hψ_cont hψ_bdd x v hτMax.le ((n : ℝ) * timePeriod D T τMax)
  have hdiam := one_le_diam_of_stronglyConnected hN hD
  have hαT := hPE.le_duration hN hD hα_meas hα_bdd
  rw [soShrinkage_def]
  exact stepShrinkage_gamma_mem_Ioo hN hdiam hc₀_pos hc₀_le hPE.2.1 hαT hτMax

/-- Step-wise directional velocity contraction: for all `n : ℕ`, `w : ℝ^d`, `t ∈ I_{n+1}`, and
`i : V`, directional projections of `vᵢ(t)` contract inside `[rₙ^w, Rₙ^w]` with shrinkage factor
`Γ_{n+1} = soShrinkage D ψtilde x v T τMax αTilde (n + 1)`. -/
theorem so_vel_inner_contraction_step {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v) :
    ∀ w : EuclideanSpace ℝ (Fin d), ∀ n : ℕ, ∀ t ∈ periodInterval D T τMax (n + 1), ∀ i : V,
      soInnerMin D T τMax v w n +
          soShrinkage D ψtilde x v T τMax αTilde (n + 1) *
            (soInnerMaxAt D T τMax v w n - soInnerMin D T τMax v w n) ≤
        ⟪v i t, w⟫_ℝ ∧
        ⟪v i t, w⟫_ℝ ≤ soInnerMax D T τMax v w n -
          soShrinkage D ψtilde x v T τMax αTilde (n + 1) *
            (soInnerMax D T τMax v w n - soInnerMinAt D T τMax v w n) := by
  obtain ⟨hx_cont, hv_cont, _, hv_ac, _, _, hv_ode⟩ := isSecondOrderSolution_iff.mp hsol
  have hψ_nn : ∀ r : ℝ, 0 ≤ ψtilde r := fun r ↦ (hψ_pos r).le
  have hL_nn : 0 ≤ timePeriod D T τMax := hτMax.le.trans (τMax_le_timePeriod D hPE.1.le hτMax.le)
  intro w n t ht i
  let t₀ : ℝ := (n : ℝ) * timePeriod D T τMax
  let t₁ : ℝ := ((n + 1 : ℕ) : ℝ) * timePeriod D T τMax
  have ht₀ : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg n) hL_nn
  have ht₁_eq : t₁ = t₀ + timePeriod D T τMax := by
    dsimp only [t₀, t₁]; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  let c₀ : ℝ := soInfInfluenceAt ψtilde x v τMax t₁
  have hc₀_pos : 0 < c₀ := soInfInfluenceAt_pos hψ_cont hψ_pos x v hτMax.le t₁
  have hc₀_le : c₀ ≤ influenceSup ψtilde :=
    soInfInfluenceAt_le_influenceSup hψ_cont hψ_bdd x v hτMax.le t₁
  have hy_cont : ∀ j : V, ContinuousOn (v j) (Set.Ici (t₀ - τMax)) :=
    fun j ↦ (hv_cont j).mono (Set.Ici_subset_Ici.mpr (by linarith))
  have hy_ac : ∀ j : V, ∀ b : ℝ, t₀ ≤ b → AbsolutelyContinuousOnInterval (v j) t₀ b :=
    fun j b htb ↦ (hv_ac j b (ht₀.trans htb)).mono (by
      rw [Set.uIcc_of_le htb, Set.uIcc_of_le (ht₀.trans htb)]
      exact Set.Icc_subset_Icc_left ht₀)
  have hy_ode : ∀ j : V, ∀ᵐ s, t₀ < s →
      HasDerivAt (v j) (alignmentRHS D α (commRateSO ψtilde τ x) τ v j s) s := fun j ↦ by
    filter_upwards [hv_ode j] with s hs hlt
    rw [← cuckerSmaleVelRHS_def]
    exact hs (ht₀.trans_lt hlt)
  have hc_win : ∀ a b : V, ∀ s ∈ Set.Icc t₀ (t₀ + timePeriod D T τMax),
      c₀ / ((Fintype.card V : ℝ) - 1) ≤ commRateSO ψtilde τ x a b s ∧
        commRateSO ψtilde τ x a b s ≤ influenceSup ψtilde / ((Fintype.card V : ℝ) - 1) := by
    intro a b s hs
    have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
      linarith
    have hanti : c₀ ≤ soInfInfluenceAt ψtilde x v τMax s := by
      dsimp only [c₀]
      rw [ht₁_eq]
      exact soInfInfluenceAt_anti hN hψ_cont v hτMax.le hx_cont
        (by linarith [ht₀.trans hs.1]) hs.2
    have hlow := (div_le_div_of_nonneg_right hanti hden.le).trans
      (soInfInfluenceAt_le_commRateSO (i := a) (j := b) hN hψ_cont hψ_nn hψ_bdd hsol hα_bdd hτ
        hτMax.le (ht₀.trans hs.1))
    exact ⟨hlow, commRateSO_le hN (le_influenceSup hψ_bdd) τ x a b s⟩
  have hc_ge : ∀ a b : V, ∀ s : ℝ, t₀ ≤ s →
      0 ≤ commRateSO ψtilde τ x a b s ∧
        commRateSO ψtilde τ x a b s ≤ influenceSup ψtilde / ((Fintype.card V : ℝ) - 1) :=
    fun a b s _ ↦ ⟨commRateSO_nonneg hN hψ_nn τ x a b s,
      commRateSO_le hN (le_influenceSup hψ_bdd) τ x a b s⟩
  rw [mem_periodInterval] at ht
  have ht_mem : t ∈ Set.Icc (t₀ + timePeriod D T τMax - τMax) (t₀ + timePeriod D T τMax) := by
    rw [← ht₁_eq]; exact ht
  have hlow := alignment_path_contraction_lower hN hL hD ht₀ hτMax hc₀_pos hc₀_le hPE
    hα_meas hα_bdd hτ hc_win hc_ge hy_cont hy_ac hy_ode w t ht_mem i
  have hup := alignment_path_contraction_upper hN hL hD ht₀ hτMax hc₀_pos hc₀_le hPE
    hα_meas hα_bdd hτ hc_win hc_ge hy_cont hy_ac hy_ode w t ht_mem i
  rw [soInnerMin_def, soInnerMax_def, soInnerMinAt_def, soInnerMaxAt_def, soShrinkage_def]
  exact ⟨hlow, hup⟩

/-- Initial-step directional velocity contraction on `I₁ = [γ(T + τ), γ(T + τ) + τ]`. -/
theorem so_vel_inner_contraction_zero {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v) :
    ∀ w : EuclideanSpace ℝ (Fin d), ∀ t ∈ periodInterval D T τMax 1, ∀ i : V,
      soInnerMin D T τMax v w 0 +
          soShrinkage D ψtilde x v T τMax αTilde 1 *
            (soInnerMaxAt D T τMax v w 0 - soInnerMin D T τMax v w 0) ≤
        ⟪v i t, w⟫_ℝ ∧
        ⟪v i t, w⟫_ℝ ≤ soInnerMax D T τMax v w 0 -
          soShrinkage D ψtilde x v T τMax αTilde 1 *
            (soInnerMax D T τMax v w 0 - soInnerMinAt D T τMax v w 0) :=
  fun w t ht i ↦
    so_vel_inner_contraction_step hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd hτ
      hsol w 0 t ht i

/-- Step-wise contraction of directional velocity oscillation:
`R_{n+1}^w - r_{n+1}^w ≤ (1 - Γ_{n+1}) (R_n^w - r_n^w)`. -/
theorem so_vel_inner_osc_contraction {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    (w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    soInnerMax D T τMax v w (n + 1) - soInnerMin D T τMax v w (n + 1) ≤
      (1 - soShrinkage D ψtilde x v T τMax αTilde (n + 1)) *
        (soInnerMax D T τMax v w n - soInnerMin D T τMax v w n) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hv_cont := (isSecondOrderSolution_iff.mp hsol).2.1
  have hv_icc : ∀ i : V, ContinuousOn (v i)
      (Set.Icc (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax - τMax)
        (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax)) :=
    fun i ↦ (hv_cont i).mono (by
      simpa only [periodInterval_def] using periodInterval_subset_Ici D hPE.1.le hτMax.le (n + 1))
  obtain ⟨i, s, hs, his⟩ := exists_eq_agentInnerMax w (by linarith) hv_icc
  obtain ⟨j, t, ht, hjt⟩ := exists_eq_agentInnerMin w (by linarith) hv_icc
  have hstep_i := (so_vel_inner_contraction_step hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas
    hα_bdd hτ hsol w n s (mem_periodInterval.mpr hs) i).2
  have hstep_j := (so_vel_inner_contraction_step hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas
    hα_bdd hτ hsol w n t (mem_periodInterval.mpr ht) j).1
  have hΓ := soShrinkage_mem_Ioo x v hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd (n + 1)
  have hmM := soInnerMinAt_le_soInnerMaxAt hN D T τMax v w n
  rw [soInnerMax_def, soInnerMin_def, ← his, ← hjt]
  nlinarith [hΓ.1, hstep_i, hstep_j, hmM]

/-- One-step contraction of the period velocity diameter: `F_{n+1} ≤ (1 - Γ_{n+1}) F_n`. -/
theorem soVelPeriodDiam_succ_le_shrink {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v) (n : ℕ) :
    soVelPeriodDiam D T τMax v (n + 1) ≤
      (1 - soShrinkage D ψtilde x v T τMax αTilde (n + 1)) * soVelPeriodDiam D T τMax v n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hv_cont := (isSecondOrderSolution_iff.mp hsol).2.1
  have hΓ := soShrinkage_mem_Ioo x v hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd (n + 1)
  have hv_icc_n : ∀ i : V, ContinuousOn (v i)
      (Set.Icc ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)) :=
    fun i ↦ (hv_cont i).mono
      (by simpa only [periodInterval_def] using periodInterval_subset_Ici D hPE.1.le hτMax.le n)
  have hv_icc_succ : ∀ i : V, ContinuousOn (v i)
      (Set.Icc (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax - τMax)
        (((n + 1 : ℕ) : ℝ) * timePeriod D T τMax)) :=
    fun i ↦ (hv_cont i).mono (by
      simpa only [periodInterval_def] using periodInterval_subset_Ici D hPE.1.le hτMax.le (n + 1))
  rw [soVelPeriodDiam_def, soVelPeriodDiam_def]
  refine agentIntervalDiam_le_mul_of_inner_osc hv_icc_n (by linarith) (by linarith)
    (sub_nonneg.mpr hΓ.2.le) (fun w _ ↦ ?_) hv_icc_succ
  simpa only [← soInnerMax_def, ← soInnerMin_def] using
    so_vel_inner_osc_contraction hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd hτ
      hsol w n

end ShrinkageAndContraction

end CuckerSmaleNonUniversal
