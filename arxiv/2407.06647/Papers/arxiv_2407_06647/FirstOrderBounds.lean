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

public import Papers.arxiv_2407_06647.Models

/-!
# First-Order Hegselmann–Krause Bounds and Invariant Estimates

Initial uniform norm and influence bounds (`C₀`, `ψ₀`), per-step inner-product extrema
(`mₙᵛ`, `Mₙᵛ`, `m̃ₙᵛ`, `M̃ₙᵛ`), period diameters (`Dₙ`), and invariant interval/box/norm/influence
estimates for Carathéodory solutions of the delayed non-universal first-order alignment model.

## Main declarations

- **Initial bounds**: `CuckerSmaleNonUniversal.foInitNormBound`,
  `CuckerSmaleNonUniversal.foInitNormBound_nonneg`,
  `CuckerSmaleNonUniversal.foInitInfluenceMin`,
  `CuckerSmaleNonUniversal.foInitInfluenceMin_pos`.
- **Per-step inner-product extrema**: `CuckerSmaleNonUniversal.foInnerMin`,
  `CuckerSmaleNonUniversal.foInnerMax`, `CuckerSmaleNonUniversal.foInnerMinAt`,
  `CuckerSmaleNonUniversal.foInnerMaxAt`, `CuckerSmaleNonUniversal.foInnerMin_le_foInnerMax`,
  `CuckerSmaleNonUniversal.foInnerMin_le_foInnerMinAt`,
  `CuckerSmaleNonUniversal.foInnerMaxAt_le_foInnerMax`,
  `CuckerSmaleNonUniversal.foInnerMinAt_le_foInnerMaxAt`.
- **Period diameters**: `CuckerSmaleNonUniversal.foPeriodDiam`,
  `CuckerSmaleNonUniversal.foPeriodDiam_zero_eq`, `CuckerSmaleNonUniversal.foPeriodDiam_nonneg`,
  `CuckerSmaleNonUniversal.exists_eq_foPeriodDiam`.
- **Invariant solution estimates**: `CuckerSmaleNonUniversal.fo_inner_bounds_from_step`,
  `CuckerSmaleNonUniversal.fo_inner_bounds_zero`,
  `CuckerSmaleNonUniversal.fo_norm_sub_le_periodDiam`,
  `CuckerSmaleNonUniversal.fo_agentDiameter_le_periodDiam`,
  `CuckerSmaleNonUniversal.foPeriodDiam_succ_le`,
  `CuckerSmaleNonUniversal.fo_norm_le_initNormBound`,
  `CuckerSmaleNonUniversal.foInitInfluenceMin_le_psi`.

## Source correspondence

- C. Cicolani, E. Continelli, C. Pignotti, *First and second-order Cucker-Smale models with
  non-universal interaction, time delay and communication failures* (2024): `\eqref{M0}`,
  `\eqref{psi0}`, `\label{L1}` / `\eqref{scalpronoff}`,
  `\label{L1onoff}` / `\eqref{scalprn}`, `\label{lemmadiamonoff}` /
  `\eqref{diamonoff}`, `\eqref{diamonoff2}`, `\label{L3onoff}` / `\eqref{boundsolonoff}`,
  `\label{R1onoff}` / `\eqref{stima_psionoff}`, and `D_{n+1} \le D_n`.

## Formalization Notes

None.
-/

@[expose] public section

namespace CuckerSmaleNonUniversal

open scoped InnerProductSpace

/-! ### Initial norm and influence bounds -/

section InitialBounds

variable {V : Type*} {d : ℕ}

/-- Initial uniform norm bound `C₀ = maxᵢ max_{s ∈ [-τMax, 0]} ‖xᵢ(s)‖`. -/
noncomputable def foInitNormBound (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) : ℝ :=
  agentNormBoundOn x (-τMax) 0

/-- Definitional unfolding of `foInitNormBound`. -/
lemma foInitNormBound_def (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    foInitNormBound x τMax = agentNormBoundOn x (-τMax) 0 := rfl

/-- Nonnegativity of `foInitNormBound`. -/
theorem foInitNormBound_nonneg (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    0 ≤ foInitNormBound x τMax := agentNormBoundOn_nonneg x (-τMax) 0

/-- Initial influence lower bound `ψ₀ = min_{‖y‖, ‖z‖ ≤ C₀} ψ(y, z)`. -/
noncomputable def foInitInfluenceMin
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) : ℝ :=
  influenceMinOnBall ψ (foInitNormBound x τMax)

/-- Definitional unfolding of `foInitInfluenceMin`. -/
lemma foInitInfluenceMin_def
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    foInitInfluenceMin ψ x τMax = influenceMinOnBall ψ (foInitNormBound x τMax) := rfl

/-- Positivity of `foInitInfluenceMin` when `ψ` is continuous and strictly positive. -/
theorem foInitInfluenceMin_pos
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous ψ) (hpos : ∀ p, 0 < ψ p)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    0 < foInitInfluenceMin ψ x τMax :=
  influenceMinOnBall_pos hψ hpos (foInitNormBound_nonneg x τMax)

end InitialBounds

/-! ### Per-step inner-product extrema -/

section InnerBounds

variable {V : Type*} {d : ℕ}

/-- Step-`n` minimum inner product `mₙᵛ` over `i : V` and `s ∈ Iₙ`. -/
noncomputable def foInnerMin (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) : ℝ :=
  agentInnerMin x v ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)

/-- Definitional unfolding of `foInnerMin`. -/
lemma foInnerMin_def (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) :
    foInnerMin D x v T τMax n =
      agentInnerMin x v ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax) :=
  rfl

/-- Step-`n` maximum inner product `Mₙᵛ` over `j : V` and `s ∈ Iₙ`. -/
noncomputable def foInnerMax (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) : ℝ :=
  agentInnerMax x v ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)

/-- Definitional unfolding of `foInnerMax`. -/
lemma foInnerMax_def (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) :
    foInnerMax D x v T τMax n =
      agentInnerMax x v ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax) :=
  rfl

/-- Instantaneous step-`n` minimum inner product `m̃ₙᵛ` at `n * timePeriod D T τMax`. -/
noncomputable def foInnerMinAt (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) : ℝ :=
  agentInnerMinAt x v ((n : ℝ) * timePeriod D T τMax)

/-- Definitional unfolding of `foInnerMinAt`. -/
lemma foInnerMinAt_def (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) :
    foInnerMinAt D x v T τMax n = agentInnerMinAt x v ((n : ℝ) * timePeriod D T τMax) := rfl

/-- Instantaneous step-`n` maximum inner product `M̃ₙᵛ` at `n * timePeriod D T τMax`. -/
noncomputable def foInnerMaxAt (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) : ℝ :=
  agentInnerMaxAt x v ((n : ℝ) * timePeriod D T τMax)

/-- Definitional unfolding of `foInnerMaxAt`. -/
lemma foInnerMaxAt_def (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) :
    foInnerMaxAt D x v T τMax n = agentInnerMaxAt x v ((n : ℝ) * timePeriod D T τMax) := rfl

@[simp] theorem foInnerMin_zero (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) :
    foInnerMin D x v T τMax 0 = agentInnerMin x v (-τMax) 0 := by simp [foInnerMin_def]

@[simp] theorem foInnerMax_zero (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) :
    foInnerMax D x v T τMax 0 = agentInnerMax x v (-τMax) 0 := by simp [foInnerMax_def]

@[simp] theorem foInnerMinAt_zero (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) :
    foInnerMinAt D x v T τMax 0 = agentInnerMinAt x v 0 := by simp [foInnerMinAt_def]

@[simp] theorem foInnerMaxAt_zero (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) :
    foInnerMaxAt D x v T τMax 0 = agentInnerMaxAt x v 0 := by simp [foInnerMaxAt_def]

/-- Sign-reversal identity `mₙ^{-v} = -Mₙᵛ`. -/
theorem foInnerMin_neg (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) :
    foInnerMin D x (-v) T τMax n = -foInnerMax D x v T τMax n :=
  agentInnerMin_neg x v _ _

/-- Sign-reversal identity `Mₙ^{-v} = -mₙᵛ`. -/
theorem foInnerMax_neg (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) :
    foInnerMax D x (-v) T τMax n = -foInnerMin D x v T τMax n :=
  agentInnerMax_neg x v _ _

/-- Sign-reversal identity `m̃ₙ^{-v} = -M̃ₙᵛ`. -/
theorem foInnerMinAt_neg (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) :
    foInnerMinAt D x (-v) T τMax n = -foInnerMaxAt D x v T τMax n :=
  agentInnerMinAt_neg x v _

/-- Sign-reversal identity `M̃ₙ^{-v} = -m̃ₙᵛ`. -/
theorem foInnerMaxAt_neg (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) :
    foInnerMaxAt D x (-v) T τMax n = -foInnerMinAt D x v T τMax n :=
  agentInnerMaxAt_neg x v _

private lemma continuousOn_periodInterval_endpoints {D : Digraph V}
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} {T τMax : ℝ} (hT : 0 ≤ T) (hτMax : 0 ≤ τMax)
    (hx : ∀ i, ContinuousOn (x i) (Set.Ici (-τMax))) (n : ℕ) :
    ∀ i, ContinuousOn (x i)
      (Set.Icc ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)) :=
  fun i ↦ (hx i).mono
    (by simpa only [periodInterval_def] using periodInterval_subset_Ici D hT hτMax n)

/-- Ordering `mₙᵛ ≤ Mₙᵛ` on the period interval `Iₙ`. -/
theorem foInnerMin_le_foInnerMax [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} {x : V → ℝ → EuclideanSpace ℝ (Fin d)} {T τMax : ℝ}
    (hT : 0 ≤ T) (hτMax : 0 ≤ τMax) (hx : ∀ i, ContinuousOn (x i) (Set.Ici (-τMax)))
    (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    foInnerMin D x v T τMax n ≤ foInnerMax D x v T τMax n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact agentInnerMin_le_agentInnerMax v (by linarith)
    (continuousOn_periodInterval_endpoints hT hτMax hx n)

/-- Ordering `mₙᵛ ≤ m̃ₙᵛ` between the interval minimum and right-endpoint minimum. -/
theorem foInnerMin_le_foInnerMinAt [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} {x : V → ℝ → EuclideanSpace ℝ (Fin d)} {T τMax : ℝ}
    (hT : 0 ≤ T) (hτMax : 0 ≤ τMax) (hx : ∀ i, ContinuousOn (x i) (Set.Ici (-τMax)))
    (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    foInnerMin D x v T τMax n ≤ foInnerMinAt D x v T τMax n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact agentInnerMin_le_agentInnerMinAt (continuousOn_periodInterval_endpoints hT hτMax hx n)
    v (Set.right_mem_Icc.mpr (by linarith))

/-- Ordering `M̃ₙᵛ ≤ Mₙᵛ` between the right-endpoint maximum and interval maximum. -/
theorem foInnerMaxAt_le_foInnerMax [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} {x : V → ℝ → EuclideanSpace ℝ (Fin d)} {T τMax : ℝ}
    (hT : 0 ≤ T) (hτMax : 0 ≤ τMax) (hx : ∀ i, ContinuousOn (x i) (Set.Ici (-τMax)))
    (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    foInnerMaxAt D x v T τMax n ≤ foInnerMax D x v T τMax n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact agentInnerMaxAt_le_agentInnerMax (continuousOn_periodInterval_endpoints hT hτMax hx n)
    v (Set.right_mem_Icc.mpr (by linarith))

/-- Instantaneous ordering `m̃ₙᵛ ≤ M̃ₙᵛ`. -/
theorem foInnerMinAt_le_foInnerMaxAt [Fintype V] (hN : 2 ≤ Fintype.card V)
    (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (T τMax : ℝ) (n : ℕ) :
    foInnerMinAt D x v T τMax n ≤ foInnerMaxAt D x v T τMax n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact agentInnerMinAt_le_agentInnerMaxAt x v _

end InnerBounds

/-! ### Period diameters -/

section PeriodDiam

variable {V : Type*} {d : ℕ}

/-- Step-`n` interval diameter `Dₙ = max_{i, j} max_{r, s ∈ Iₙ} ‖xᵢ(r) - xⱼ(s)‖`. -/
noncomputable def foPeriodDiam (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (T τMax : ℝ) (n : ℕ) : ℝ :=
  agentIntervalDiam x ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)

/-- Definitional unfolding of `foPeriodDiam`. -/
lemma foPeriodDiam_def (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (T τMax : ℝ) (n : ℕ) :
    foPeriodDiam D x T τMax n =
      agentIntervalDiam x ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax) :=
  rfl

@[simp] theorem foPeriodDiam_zero_eq (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (T τMax : ℝ) :
    foPeriodDiam D x T τMax 0 = agentIntervalDiam x (-τMax) 0 := by simp [foPeriodDiam_def]

/-- Nonnegativity of `foPeriodDiam`. -/
theorem foPeriodDiam_nonneg (D : Digraph V) (x : V → ℝ → EuclideanSpace ℝ (Fin d))
    (T τMax : ℝ) (n : ℕ) : 0 ≤ foPeriodDiam D x T τMax n :=
  agentIntervalDiam_nonneg x _ _

/-- Attainment of the period diameter `Dₙ` by some pair of agents and times in `Iₙ`. -/
theorem exists_eq_foPeriodDiam [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} {x : V → ℝ → EuclideanSpace ℝ (Fin d)} {T τMax : ℝ}
    (hT : 0 ≤ T) (hτMax : 0 ≤ τMax) (hx : ∀ i, ContinuousOn (x i) (Set.Ici (-τMax)))
    (n : ℕ) :
    ∃ i j : V, ∃ r ∈ periodInterval D T τMax n, ∃ s ∈ periodInterval D T τMax n,
      ‖x i r - x j s‖ = foPeriodDiam D x T τMax n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  simpa only [← periodInterval_def, ← foPeriodDiam_def] using
    exists_eq_agentIntervalDiam (by linarith)
      (continuousOn_periodInterval_endpoints hT hτMax hx n)

end PeriodDiam

/-! ### Invariant bounds along first-order solutions -/

section SolutionEstimates

variable {V : Type*} {d : ℕ} [Fintype V]

private lemma fo_inner_bounds_from_nonneg {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {τMax : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hτMax : 0 ≤ τMax)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ p, 0 ≤ ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∀ v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, t₀ - τMax ≤ t → ∀ i : V,
      agentInnerMin x v (t₀ - τMax) t₀ ≤ ⟪x i t, v⟫_ℝ ∧
        ⟪x i t, v⟫_ℝ ≤ agentInnerMax x v (t₀ - τMax) t₀ := by
  obtain ⟨hx_cont, hx_ac, _, hx_ode⟩ := isFirstOrderSolution_iff.mp hsol
  have hy_cont : ∀ i : V, ContinuousOn (x i) (Set.Ici (t₀ - τMax)) :=
    fun i ↦ (hx_cont i).mono (Set.Ici_subset_Ici.mpr (by linarith))
  have hy_ac : ∀ i : V, ∀ b : ℝ, t₀ ≤ b → AbsolutelyContinuousOnInterval (x i) t₀ b :=
    fun i b htb ↦ (hx_ac i b (ht₀.trans htb)).mono (by
      rw [Set.uIcc_of_le htb, Set.uIcc_of_le (ht₀.trans htb)]
      exact Set.Icc_subset_Icc_left ht₀)
  have hy_ode : ∀ i : V, ∀ᵐ t, t₀ < t →
      HasDerivAt (x i) (alignmentRHS D α (commRateFO ψ τ x) τ x i t) t := by
    intro i
    filter_upwards [hx_ode i] with t ht hlt
    rw [← hegselmannKrauseRHS_def]
    exact ht (ht₀.trans_lt hlt)
  have hc : ∀ i j : V, ∀ t : ℝ, t₀ ≤ t →
      0 ≤ commRateFO ψ τ x i j t ∧
        commRateFO ψ τ x i j t ≤ influenceSup ψ / ((Fintype.card V : ℝ) - 1) :=
    fun i j t _ ↦ ⟨commRateFO_nonneg hN hψ_nonneg τ x i j t,
      commRateFO_le hN (le_influenceSup hψ_bdd) τ x i j t⟩
  intro v t ht i
  exact ⟨alignment_barrier_lower hN ht₀ hτMax hy_cont hy_ac hy_ode hα hτ hc v t ht i,
    alignment_barrier_upper hN ht₀ hτMax hy_cont hy_ac hy_ode hα hτ hc v t ht i⟩

/-- Uniform inner-product invariance from step `n`: for every `n : ℕ`, direction `v`, agent `i`,
and `t ≥ n * timePeriod D T τMax - τMax`, we have `mₙᵛ ≤ ⟪xᵢ(t), v⟫ ≤ Mₙᵛ`. -/
theorem fo_inner_bounds_from_step {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hT : 0 ≤ T) (hτMax : 0 ≤ τMax)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ p, 0 ≤ ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) :
    ∀ n : ℕ, ∀ v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      (n : ℝ) * timePeriod D T τMax - τMax ≤ t → ∀ i : V,
      foInnerMin D x v T τMax n ≤ ⟪x i t, v⟫_ℝ ∧
        ⟪x i t, v⟫_ℝ ≤ foInnerMax D x v T τMax n := by
  intro n
  have ht₀ : 0 ≤ (n : ℝ) * timePeriod D T τMax :=
    mul_nonneg (Nat.cast_nonneg n) (hτMax.trans (τMax_le_timePeriod D hT hτMax))
  simpa only [foInnerMin_def, foInnerMax_def] using
    fo_inner_bounds_from_nonneg hN hτMax hα hτ hψ_nonneg hψ_bdd hsol ht₀

/-- Initial inner-product invariance: for every direction `v`, agent `i`, and `t ≥ -τMax`,
we have `m₀ᵛ ≤ ⟪xᵢ(t), v⟫ ≤ M₀ᵛ`. -/
theorem fo_inner_bounds_zero {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {τMax : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hτMax : 0 ≤ τMax)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ p, 0 ≤ ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) (T : ℝ) :
    ∀ v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, -τMax ≤ t → ∀ i : V,
      foInnerMin D x v T τMax 0 ≤ ⟪x i t, v⟫_ℝ ∧
        ⟪x i t, v⟫_ℝ ≤ foInnerMax D x v T τMax 0 := by
  simpa only [foInnerMin_zero, foInnerMax_zero, zero_sub] using
    fo_inner_bounds_from_nonneg hN hτMax hα hτ hψ_nonneg hψ_bdd hsol le_rfl

/-- Two-time difference bound: `‖xᵢ(s) - xⱼ(t)‖ ≤ Dₙ` for all
`s, t ≥ n * timePeriod D T τMax - τMax`. -/
theorem fo_norm_sub_le_periodDiam {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hT : 0 ≤ T) (hτMax : 0 ≤ τMax)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ p, 0 ≤ ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x)
    (n : ℕ) (i j : V) {s t : ℝ}
    (hs : (n : ℝ) * timePeriod D T τMax - τMax ≤ s)
    (ht : (n : ℝ) * timePeriod D T τMax - τMax ≤ t) :
    ‖x i s - x j t‖ ≤ foPeriodDiam D x T τMax n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hx_cont := (isFirstOrderSolution_iff.mp hsol).1
  have hbounds := fo_inner_bounds_from_step hN hT hτMax hα hτ hψ_nonneg hψ_bdd hsol
  simpa only [one_mul, ← foPeriodDiam_def] using
    norm_sub_le_mul_agentIntervalDiam_of_inner_osc
      (continuousOn_periodInterval_endpoints hT hτMax hx_cont n) (by linarith) zero_le_one
      fun w _ ↦ by
        have h1 := (hbounds n w s hs i).2
        have h2 := (hbounds n w t ht j).1
        rw [foInnerMax_def] at h1
        rw [foInnerMin_def] at h2
        rw [inner_sub_left, one_mul]
        linarith

/-- Instantaneous diameter bound `d(t) ≤ Dₙ` for all `t ≥ n * timePeriod D T τMax - τMax`. -/
theorem fo_agentDiameter_le_periodDiam {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hT : 0 ≤ T) (hτMax : 0 ≤ τMax)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ p, 0 ≤ ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x)
    (n : ℕ) {t : ℝ} (ht : (n : ℝ) * timePeriod D T τMax - τMax ≤ t) :
    agentDiameter x t ≤ foPeriodDiam D x T τMax n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact agentDiameter_le fun i j ↦
    fo_norm_sub_le_periodDiam hN hT hτMax hα hτ hψ_nonneg hψ_bdd hsol n i j ht ht

/-- Monotonicity of period diameters: `D_{n + 1} ≤ Dₙ` for all `n : ℕ`. -/
theorem foPeriodDiam_succ_le {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {T τMax : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hT : 0 ≤ T) (hτMax : 0 ≤ τMax)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ p, 0 ≤ ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x) (n : ℕ) :
    foPeriodDiam D x T τMax (n + 1) ≤ foPeriodDiam D x T τMax n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hL : 0 ≤ timePeriod D T τMax := hτMax.trans (τMax_le_timePeriod D hT hτMax)
  rw [foPeriodDiam_def]
  refine agentIntervalDiam_le (by linarith) fun i j r hr s hs ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hr hs
  exact fo_norm_sub_le_periodDiam hN hT hτMax hα hτ hψ_nonneg hψ_bdd hsol n i j
    (by linarith [hr.1]) (by linarith [hs.1])

/-- Uniform norm bound `‖xᵢ(t)‖ ≤ C₀` for all `i : V` and `t ≥ -τMax`. -/
theorem fo_norm_le_initNormBound {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {τMax : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hτMax : 0 ≤ τMax)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ p, 0 ≤ ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x)
    (i : V) {t : ℝ} (ht : -τMax ≤ t) :
    ‖x i t‖ ≤ foInitNormBound x τMax := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hx_cont := (isFirstOrderSolution_iff.mp hsol).1
  rw [foInitNormBound_def]
  refine norm_le_agentNormBoundOn_of_inner_box
    (fun j ↦ (hx_cont j).mono Set.Icc_subset_Ici_self) (by linarith) fun w _ ↦ ?_
  simpa only [foInnerMax_zero] using
    (fo_inner_bounds_zero hN hτMax hα hτ hψ_nonneg hψ_bdd hsol 0 w t ht i).2

/-- Lower bound `ψ₀ ≤ ψ(xᵢ(t), xⱼ(t - τᵢⱼ(t)))` for all `t ≥ 0` and `i, j : V`. -/
theorem foInitInfluenceMin_le_psi {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {τMax : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hτMax : 0 ≤ τMax)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ p, 0 ≤ ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x)
    {i j : V} {t : ℝ} (ht : 0 ≤ t) :
    foInitInfluenceMin ψ x τMax ≤ ψ (x i t, x j (t - τ i j t)) := by
  have h1 : -τMax ≤ t := by linarith
  have h2 : -τMax ≤ t - τ i j t := by linarith [(hτ i j t ht).2]
  rw [foInitInfluenceMin_def]
  exact influenceMinOnBall_le hψ_cont
    (fo_norm_le_initNormBound hN hτMax hα hτ hψ_nonneg hψ_bdd hsol i h1)
    (fo_norm_le_initNormBound hN hτMax hα hτ hψ_nonneg hψ_bdd hsol j h2)

end SolutionEstimates

end CuckerSmaleNonUniversal
