module
/- Source paper attribution (adapted work):
   Adapted from Chiara Cicolani et al. (https://arxiv.org/abs/2407.06647); copyright (c) 2024
   the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2407_06647/README.md. -/
public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
/-!
# Shared Digraph, Delay-Weight, and Alignment ODE Engine

Shared analytical, graph-theoretic, and Carathéodory ODE infrastructure for first-order
Hegselmann–Krause and second-order Cucker–Smale alignment models with non-universal interaction
topology, heterogeneous time-varying delays, and persistent-excitation communication weights.

## Main declarations

- **Compact-interval extrema and period intervals**: `CuckerSmaleNonUniversal.maxOnIcc`,
  `CuckerSmaleNonUniversal.minOnIcc`, `CuckerSmaleNonUniversal.timePeriod`,
  `CuckerSmaleNonUniversal.periodInterval`.
- **Finite-agent observables and inner-box estimates**: `CuckerSmaleNonUniversal.agentInnerMin`,
  `CuckerSmaleNonUniversal.agentInnerMax`, `CuckerSmaleNonUniversal.agentInnerMinAt`,
  `CuckerSmaleNonUniversal.agentInnerMaxAt`, `CuckerSmaleNonUniversal.agentDiameter`,
  `CuckerSmaleNonUniversal.agentIntervalDiam`, `CuckerSmaleNonUniversal.agentNormBoundOn`,
  `CuckerSmaleNonUniversal.agentSelfOscOn`, `CuckerSmaleNonUniversal.agentDiameter_le_of_inner_box`,
  `CuckerSmaleNonUniversal.norm_le_agentNormBoundOn_of_inner_box`,
  `CuckerSmaleNonUniversal.norm_sub_le_mul_agentIntervalDiam_of_inner_osc`,
  `CuckerSmaleNonUniversal.agentIntervalDiam_le_mul_of_inner_osc`.
- **Digraph adjacency indicator and connectivity**: `CuckerSmaleNonUniversal.chiIndicator`,
  `CuckerSmaleNonUniversal.one_le_diam_of_stronglyConnected`,
  `CuckerSmaleNonUniversal.diam_le_card_sub_one`,
  `CuckerSmaleNonUniversal.outDegree_le_card_sub_one`,
  `CuckerSmaleNonUniversal.sum_chiIndicator_ne_eq_outDegree`,
  `CuckerSmaleNonUniversal.sum_chiIndicator_ne_le_card_sub_one`,
  `CuckerSmaleNonUniversal.exists_adj_of_stronglyConnected`,
  `CuckerSmaleNonUniversal.exists_reverse_chain_le_diam`.
- **Persistence Excitation, influence bounds, and Carathéodory ODE models**:
  `CuckerSmaleNonUniversal.PersistenceExcitation`, `CuckerSmaleNonUniversal.influenceSup`,
  `CuckerSmaleNonUniversal.influenceMinOnBall`, `CuckerSmaleNonUniversal.alignmentRHS`,
  `CuckerSmaleNonUniversal.commRateFO`, `CuckerSmaleNonUniversal.hegselmannKrauseRHS`,
  `CuckerSmaleNonUniversal.IsFirstOrderSolution`, `CuckerSmaleNonUniversal.commRateSO`,
  `CuckerSmaleNonUniversal.cuckerSmaleVelRHS`, `CuckerSmaleNonUniversal.IsSecondOrderSolution`.
- **AC exponential Grönwall and unified alignment contraction engine**:
  `CuckerSmaleNonUniversal.exp_gronwall_le_of_ac`, `CuckerSmaleNonUniversal.stepShrinkage`,
  `CuckerSmaleNonUniversal.alignment_barrier_upper`,
  `CuckerSmaleNonUniversal.alignment_barrier_lower`,
  `CuckerSmaleNonUniversal.alignment_path_contraction_upper`,
  `CuckerSmaleNonUniversal.alignment_path_contraction_lower`.

## Source correspondence

- C. Cicolani, E. Continelli, C. Pignotti, *First and second-order Cucker-Smale models with
  non-universal interaction, time delay and communication failures* (2024): `\eqref{chiij}`,
  `\eqref{N_i}`, `\eqref{cardN_i}`, `\eqref{gamma}`, `\eqref{PE}`, `\eqref{psi0}`, `\eqref{weight}`,
  `\eqref{onoff}`, `\eqref{incond}`, `\eqref{weightcs}`, `\eqref{csp}`, Definition
  `\ref{quantonoff}`, Definition `\ref{quantcs}`, `\eqref{M0}`, `\eqref{MX}`, `\eqref{C0}`, `I_n`,
  and Propositions `\ref{lemma 3onoff}` and `\ref{lemma 3cs}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace CuckerSmaleNonUniversal

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### Compact-interval extrema, period intervals, and finite-agent observables -/

section ExtremaAndObservables

/-- Supremum (maximum when continuous on a nonempty interval) of `f : ℝ → ℝ` on `[a, b]`. -/
noncomputable def maxOnIcc (f : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (f '' Set.Icc a b)
lemma maxOnIcc_def (f : ℝ → ℝ) (a b : ℝ) : maxOnIcc f a b = sSup (f '' Set.Icc a b) := rfl

/-- Infimum (minimum when continuous on a nonempty interval) of `f : ℝ → ℝ` on `[a, b]`. -/
noncomputable def minOnIcc (f : ℝ → ℝ) (a b : ℝ) : ℝ := sInf (f '' Set.Icc a b)
lemma minOnIcc_def (f : ℝ → ℝ) (a b : ℝ) : minOnIcc f a b = sInf (f '' Set.Icc a b) := rfl

theorem le_maxOnIcc {f : ℝ → ℝ} {a b x : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) : f x ≤ maxOnIcc f a b :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf).bddAbove ⟨x, hx, rfl⟩

theorem maxOnIcc_le {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hf : ∀ x ∈ Set.Icc a b, f x ≤ C) :
    maxOnIcc f a b ≤ C :=
  csSup_le ((Set.nonempty_Icc.mpr hab).image f) fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hf x hx

theorem exists_mem_Icc_eq_maxOnIcc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : ∃ x ∈ Set.Icc a b, f x = maxOnIcc f a b :=
  (isCompact_Icc.image_of_continuousOn hf).sSup_mem ((Set.nonempty_Icc.mpr hab).image f)

theorem maxOnIcc_mono_interval {f : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁)
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hf : ContinuousOn f (Set.Icc a₂ b₂)) :
    maxOnIcc f a₁ b₁ ≤ maxOnIcc f a₂ b₂ :=
  maxOnIcc_le h₁ fun _ hx ↦ le_maxOnIcc hf (Set.Icc_subset_Icc ha hb hx)

theorem minOnIcc_le {f : ℝ → ℝ} {a b x : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) : minOnIcc f a b ≤ f x :=
  csInf_le (isCompact_Icc.image_of_continuousOn hf).bddBelow ⟨x, hx, rfl⟩

theorem le_minOnIcc {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hf : ∀ x ∈ Set.Icc a b, C ≤ f x) :
    C ≤ minOnIcc f a b :=
  le_csInf ((Set.nonempty_Icc.mpr hab).image f) fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hf x hx

theorem exists_mem_Icc_eq_minOnIcc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : ∃ x ∈ Set.Icc a b, f x = minOnIcc f a b :=
  (isCompact_Icc.image_of_continuousOn hf).sInf_mem ((Set.nonempty_Icc.mpr hab).image f)

private lemma sInf_neg_eq_neg_sSup {α : Type*} (S : Set α) (f : α → ℝ) :
    sInf ((fun x ↦ -f x) '' S) = -sSup (f '' S) := by
  rw [← Real.sInf_neg]; congr 1; ext y; simp only [Set.mem_neg, Set.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sSup_neg_eq_neg_sInf {α : Type*} (S : Set α) (f : α → ℝ) :
    sSup ((fun x ↦ -f x) '' S) = -sInf (f '' S) := by
  rw [← Real.sSup_neg]; congr 1; ext y; simp only [Set.mem_neg, Set.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem minOnIcc_neg_eq_neg_maxOnIcc (f : ℝ → ℝ) (a b : ℝ) :
    minOnIcc (fun x ↦ -f x) a b = -maxOnIcc f a b := sInf_neg_eq_neg_sSup (Set.Icc a b) f

theorem maxOnIcc_neg_eq_neg_minOnIcc (f : ℝ → ℝ) (a b : ℝ) :
    maxOnIcc (fun x ↦ -f x) a b = -minOnIcc f a b := sSup_neg_eq_neg_sInf (Set.Icc a b) f

theorem minOnIcc_anti_interval {f : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁)
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hf : ContinuousOn f (Set.Icc a₂ b₂)) :
    minOnIcc f a₂ b₂ ≤ minOnIcc f a₁ b₁ :=
  le_minOnIcc h₁ fun _ hx ↦ minOnIcc_le hf (Set.Icc_subset_Icc ha hb hx)

/-- Fundamental time step `γ (T + τ) + τ`, where `γ = D.diam`. -/
noncomputable def timePeriod {V : Type*} (D : Digraph V) (T τMax : ℝ) : ℝ :=
  (D.diam : ℝ) * (T + τMax) + τMax
lemma timePeriod_def {V : Type*} (D : Digraph V) (T τMax : ℝ) :
    timePeriod D T τMax = (D.diam : ℝ) * (T + τMax) + τMax := rfl

theorem timePeriod_pos {V : Type*} (D : Digraph V) {T τMax : ℝ} (hT : 0 ≤ T) (hτ : 0 < τMax) :
    0 < timePeriod D T τMax := by
  have : 0 ≤ (D.diam : ℝ) * (T + τMax) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [timePeriod_def]; linarith

theorem τMax_le_timePeriod {V : Type*} (D : Digraph V) {T τMax : ℝ} (hT : 0 ≤ T) (hτ : 0 ≤ τMax) :
    τMax ≤ timePeriod D T τMax := by
  have : 0 ≤ (D.diam : ℝ) * (T + τMax) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [timePeriod_def]; linarith

theorem add_τMax_le_timePeriod {V : Type*} {D : Digraph V} (hdiam : 1 ≤ D.diam) {T τMax : ℝ}
    (hT : 0 ≤ T) (hτ : 0 ≤ τMax) : T + τMax ≤ timePeriod D T τMax := by
  have h1 : (1 : ℝ) ≤ D.diam := by exact_mod_cast hdiam
  have hmul : T + τMax ≤ (D.diam : ℝ) * (T + τMax) := le_mul_of_one_le_left (by linarith) h1
  rw [timePeriod_def]; linarith

/-- The `n`-th delay-window interval `Iₙ = [n L - τ, n L]`, where `L = timePeriod D T τMax`. -/
noncomputable def periodInterval {V : Type*} (D : Digraph V) (T τMax : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax)
lemma periodInterval_def {V : Type*} (D : Digraph V) (T τMax : ℝ) (n : ℕ) :
    periodInterval D T τMax n =
      Set.Icc ((n : ℝ) * timePeriod D T τMax - τMax) ((n : ℝ) * timePeriod D T τMax) := rfl

@[simp, grind =]
theorem mem_periodInterval {V : Type*} {D : Digraph V} {T τMax : ℝ} {n : ℕ} {t : ℝ} :
    t ∈ periodInterval D T τMax n ↔
      (n : ℝ) * timePeriod D T τMax - τMax ≤ t ∧ t ≤ (n : ℝ) * timePeriod D T τMax := .rfl

theorem periodInterval_nonempty {V : Type*} (D : Digraph V) (T : ℝ) {τMax : ℝ} (hτ : 0 ≤ τMax)
    (n : ℕ) : (periodInterval D T τMax n).Nonempty := Set.nonempty_Icc.mpr (by linarith)

@[simp] theorem periodInterval_zero {V : Type*} (D : Digraph V) (T τMax : ℝ) :
    periodInterval D T τMax 0 = Set.Icc (-τMax) 0 := by simp [periodInterval_def]

theorem periodInterval_subset_Ici {V : Type*} (D : Digraph V) {T τMax : ℝ} (hT : 0 ≤ T)
    (hτ : 0 ≤ τMax) (n : ℕ) : periodInterval D T τMax n ⊆ Set.Ici (-τMax) := fun _ ht ↦ by
  rw [mem_periodInterval] at ht
  have : 0 ≤ (n : ℝ) * timePeriod D T τMax :=
    mul_nonneg (Nat.cast_nonneg n) (hτ.trans (τMax_le_timePeriod D hT hτ))
  exact show -τMax ≤ _ by linarith

theorem periodInterval_succ_subset_Ici {V : Type*} (D : Digraph V) {T τMax : ℝ} (hT : 0 ≤ T)
    (hτ : 0 ≤ τMax) (n : ℕ) : periodInterval D T τMax (n + 1) ⊆ Set.Ici 0 := fun _ ht ↦ by
  rw [mem_periodInterval] at ht
  have : 0 ≤ (n : ℝ) * timePeriod D T τMax :=
    mul_nonneg (Nat.cast_nonneg n) (hτ.trans (τMax_le_timePeriod D hT hτ))
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at ht
  have hL := τMax_le_timePeriod D hT hτ; exact show 0 ≤ _ by linarith

section AgentObservables

variable {V : Type*} {d : ℕ}

/-- Minimum inner product `mᵥ` of `yᵢ(s)` with `v` over `i : V` and `s ∈ [a, b]`. -/
noncomputable def agentInnerMin (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (a b : ℝ) : ℝ :=
  sInf ((fun p : V × ℝ ↦ ⟪y p.1 p.2, v⟫_ℝ) '' (Set.univ ×ˢ Set.Icc a b))
lemma agentInnerMin_def (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (a b : ℝ) : agentInnerMin y v a b =
      sInf ((fun p : V × ℝ ↦ ⟪y p.1 p.2, v⟫_ℝ) '' (Set.univ ×ˢ Set.Icc a b)) := rfl

/-- Maximum inner product `Mᵥ` of `yᵢ(s)` with `v` over `i : V` and `s ∈ [a, b]`. -/
noncomputable def agentInnerMax (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (a b : ℝ) : ℝ :=
  sSup ((fun p : V × ℝ ↦ ⟪y p.1 p.2, v⟫_ℝ) '' (Set.univ ×ˢ Set.Icc a b))
lemma agentInnerMax_def (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (a b : ℝ) : agentInnerMax y v a b =
      sSup ((fun p : V × ℝ ↦ ⟪y p.1 p.2, v⟫_ℝ) '' (Set.univ ×ˢ Set.Icc a b)) := rfl

/-- Instantaneous minimum inner product `m̃ᵥ` of `yᵢ(t)` with `v` over `i : V`. -/
noncomputable def agentInnerMinAt (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ := sInf (Set.range fun i : V ↦ ⟪y i t, v⟫_ℝ)
lemma agentInnerMinAt_def (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))
    (t : ℝ) : agentInnerMinAt y v t = sInf (Set.range fun i : V ↦ ⟪y i t, v⟫_ℝ) := rfl

/-- Instantaneous maximum inner product `M̃ᵥ` of `yᵢ(t)` with `v` over `i : V`. -/
noncomputable def agentInnerMaxAt (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ := sSup (Set.range fun i : V ↦ ⟪y i t, v⟫_ℝ)
lemma agentInnerMaxAt_def (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))
    (t : ℝ) : agentInnerMaxAt y v t = sSup (Set.range fun i : V ↦ ⟪y i t, v⟫_ℝ) := rfl

/-- Instantaneous diameter `max_{i, j} ‖yᵢ(t) - yⱼ(t)‖`. -/
noncomputable def agentDiameter (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  sSup (Set.range fun p : V × V ↦ ‖y p.1 t - y p.2 t‖)
lemma agentDiameter_def (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    agentDiameter y t = sSup (Set.range fun p : V × V ↦ ‖y p.1 t - y p.2 t‖) := rfl

/-- Interval diameter `max_{i, j} max_{r, s ∈ [a, b]} ‖yᵢ(r) - yⱼ(s)‖`. -/
noncomputable def agentIntervalDiam (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : ℝ :=
  sSup ((fun p : (V × V) × (ℝ × ℝ) ↦ ‖y p.1.1 p.2.1 - y p.1.2 p.2.2‖) ''
    (Set.univ ×ˢ (Set.Icc a b ×ˢ Set.Icc a b)))
lemma agentIntervalDiam_def (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    agentIntervalDiam y a b =
      sSup ((fun p : (V × V) × (ℝ × ℝ) ↦ ‖y p.1.1 p.2.1 - y p.1.2 p.2.2‖) ''
        (Set.univ ×ˢ (Set.Icc a b ×ˢ Set.Icc a b))) := rfl

/-- Uniform norm bound `max_i max_{s ∈ [a, b]} ‖yᵢ(s)‖`. -/
noncomputable def agentNormBoundOn (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : ℝ :=
  sSup ((fun p : V × ℝ ↦ ‖y p.1 p.2‖) '' (Set.univ ×ˢ Set.Icc a b))
lemma agentNormBoundOn_def (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    agentNormBoundOn y a b =
      sSup ((fun p : V × ℝ ↦ ‖y p.1 p.2‖) '' (Set.univ ×ˢ Set.Icc a b)) := rfl

/-- Uniform self-oscillation `max_i max_{r, s ∈ [a, b]} ‖yᵢ(r) - yᵢ(s)‖`. -/
noncomputable def agentSelfOscOn (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : ℝ :=
  sSup ((fun p : V × (ℝ × ℝ) ↦ ‖y p.1 p.2.1 - y p.1 p.2.2‖) ''
    (Set.univ ×ˢ (Set.Icc a b ×ˢ Set.Icc a b)))
lemma agentSelfOscOn_def (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    agentSelfOscOn y a b = sSup ((fun p : V × (ℝ × ℝ) ↦ ‖y p.1 p.2.1 - y p.1 p.2.2‖) ''
      (Set.univ ×ˢ (Set.Icc a b ×ˢ Set.Icc a b))) := rfl

private lemma isCompact_univ_prod_Icc {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {f : ι → ℝ → X} {a b : ℝ} (hf : ∀ i, ContinuousOn (f i) (Set.Icc a b)) :
    IsCompact ((fun p : ι × ℝ ↦ f p.1 p.2) '' (Set.univ ×ˢ Set.Icc a b)) := by
  rw [show (fun p : ι × ℝ ↦ f p.1 p.2) '' (Set.univ ×ˢ Set.Icc a b) =
    ⋃ i : ι, (fun t ↦ f i t) '' Set.Icc a b by ext z; simp [Set.mem_iUnion]]
  exact isCompact_iUnion fun i ↦ isCompact_Icc.image_of_continuousOn (hf i)

private lemma isCompact_univ_prod_Icc_sq {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {f : ι → ℝ × ℝ → X} {a b : ℝ} (hf : ∀ i, ContinuousOn (f i) (Set.Icc a b ×ˢ Set.Icc a b)) :
    IsCompact
      ((fun p : ι × (ℝ × ℝ) ↦ f p.1 p.2) '' (Set.univ ×ˢ (Set.Icc a b ×ˢ Set.Icc a b))) := by
  rw [show (fun p : ι × (ℝ × ℝ) ↦ f p.1 p.2) '' (Set.univ ×ˢ (Set.Icc a b ×ˢ Set.Icc a b)) =
    ⋃ i : ι, (fun q ↦ f i q) '' (Set.Icc a b ×ˢ Set.Icc a b) by ext z; simp [Set.mem_iUnion]]
  exact isCompact_iUnion fun i ↦ (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hf i)

private lemma cont_inner_c {f : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hf : ContinuousOn f s) (v : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t ↦ ⟪f t, v⟫_ℝ) s := hf.inner continuousOn_const

private lemma cont_norm_sub {f g : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ‖f q.1 - g q.2‖) (Set.Icc a b ×ˢ Set.Icc a b) :=
  ((hf.comp continuousOn_fst fun _ hq ↦ (Set.mem_prod.mp hq).1).sub
    (hg.comp continuousOn_snd fun _ hq ↦ (Set.mem_prod.mp hq).2)).norm

theorem agentInnerMin_neg (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    agentInnerMin y (-v) a b = -agentInnerMax y v a b := by
  simpa only [agentInnerMin_def, agentInnerMax_def, inner_neg_right] using
    sInf_neg_eq_neg_sSup (Set.univ ×ˢ Set.Icc a b) fun p : V × ℝ ↦ ⟪y p.1 p.2, v⟫_ℝ

theorem agentInnerMax_neg (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    agentInnerMax y (-v) a b = -agentInnerMin y v a b := by
  simpa only [agentInnerMax_def, agentInnerMin_def, inner_neg_right] using
    sSup_neg_eq_neg_sInf (Set.univ ×ˢ Set.Icc a b) fun p : V × ℝ ↦ ⟪y p.1 p.2, v⟫_ℝ

theorem le_agentInnerMax [Finite V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (v : EuclideanSpace ℝ (Fin d)) (i : V)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : ⟪y i t, v⟫_ℝ ≤ agentInnerMax y v a b :=
  le_csSup (isCompact_univ_prod_Icc fun j ↦ cont_inner_c (hy j) v).bddAbove
    ⟨(i, t), ⟨Set.mem_univ i, ht⟩, rfl⟩

theorem agentInnerMax_le [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ i : V, ∀ t ∈ Set.Icc a b, ⟪y i t, v⟫_ℝ ≤ C) : agentInnerMax y v a b ≤ C :=
  csSup_le ⟨⟪y (Classical.arbitrary V) a, v⟫_ℝ, (Classical.arbitrary V, a),
    ⟨Set.mem_univ _, Set.left_mem_Icc.mpr hab⟩, rfl⟩ fun _ ⟨⟨i, t⟩, ⟨_, ht⟩, hEq⟩ ↦ hEq ▸ h i t ht

theorem exists_eq_agentInnerMax [Finite V] [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (v : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b)
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) :
    ∃ i : V, ∃ t ∈ Set.Icc a b, ⟪y i t, v⟫_ℝ = agentInnerMax y v a b := by
  rcases (isCompact_univ_prod_Icc fun j ↦ cont_inner_c (hy j) v).sSup_mem
    ⟨⟪y (Classical.arbitrary V) a, v⟫_ℝ, (Classical.arbitrary V, a),
      ⟨Set.mem_univ _, Set.left_mem_Icc.mpr hab⟩, rfl⟩ with ⟨⟨i, t⟩, ⟨_, ht⟩, hEq⟩
  exact ⟨i, t, ht, hEq⟩

theorem agentInnerMin_le [Finite V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (v : EuclideanSpace ℝ (Fin d)) (i : V)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : agentInnerMin y v a b ≤ ⟪y i t, v⟫_ℝ := by
  have h := le_agentInnerMax hy (-v) i ht; rw [inner_neg_right, agentInnerMax_neg] at h; linarith

theorem le_agentInnerMin [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ i : V, ∀ t ∈ Set.Icc a b, C ≤ ⟪y i t, v⟫_ℝ) : C ≤ agentInnerMin y v a b := by
  have hmax := agentInnerMax_le (v := -v) (C := -C) hab fun i t ht ↦ by
    rw [inner_neg_right]; linarith [h i t ht]
  rw [agentInnerMax_neg] at hmax; linarith

theorem exists_eq_agentInnerMin [Finite V] [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (v : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b)
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) :
    ∃ i : V, ∃ t ∈ Set.Icc a b, ⟪y i t, v⟫_ℝ = agentInnerMin y v a b := by
  obtain ⟨i, t, ht, hEq⟩ := exists_eq_agentInnerMax (-v) hab hy
  rw [inner_neg_right, agentInnerMax_neg] at hEq; exact ⟨i, t, ht, by linarith⟩

theorem agentInnerMin_le_agentInnerMax [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} (v : EuclideanSpace ℝ (Fin d)) {a b : ℝ}
    (hab : a ≤ b) (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) :
    agentInnerMin y v a b ≤ agentInnerMax y v a b :=
  (agentInnerMin_le hy v (Classical.arbitrary V) (Set.left_mem_Icc.mpr hab)).trans
    (le_agentInnerMax hy v (Classical.arbitrary V) (Set.left_mem_Icc.mpr hab))

theorem agentInnerMax_mono_interval [Finite V] [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (v : EuclideanSpace ℝ (Fin d)) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a₂ b₂)) :
    agentInnerMax y v a₁ b₁ ≤ agentInnerMax y v a₂ b₂ :=
  agentInnerMax_le h₁ fun i _ ht ↦ le_agentInnerMax hy v i (Set.Icc_subset_Icc ha hb ht)

theorem agentInnerMin_anti_interval [Finite V] [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (v : EuclideanSpace ℝ (Fin d)) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a₂ b₂)) :
    agentInnerMin y v a₂ b₂ ≤ agentInnerMin y v a₁ b₁ :=
  le_agentInnerMin h₁ fun i _ ht ↦ agentInnerMin_le hy v i (Set.Icc_subset_Icc ha hb ht)

theorem agentInnerMinAt_neg (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : agentInnerMinAt y (-v) t = -agentInnerMaxAt y v t :=
  by simpa only [agentInnerMinAt_def, agentInnerMaxAt_def, Set.image_univ, inner_neg_right] using
    sInf_neg_eq_neg_sSup (Set.univ : Set V) fun i : V ↦ ⟪y i t, v⟫_ℝ

theorem agentInnerMaxAt_neg (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : agentInnerMaxAt y (-v) t = -agentInnerMinAt y v t :=
  by simpa only [agentInnerMaxAt_def, agentInnerMinAt_def, Set.image_univ, inner_neg_right] using
    sSup_neg_eq_neg_sInf (Set.univ : Set V) fun i : V ↦ ⟪y i t, v⟫_ℝ

theorem agentInnerMinAt_le [Finite V] (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : V) : agentInnerMinAt y v t ≤ ⟪y i t, v⟫_ℝ :=
  csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩

theorem le_agentInnerMinAt [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {t C : ℝ} (h : ∀ i : V, C ≤ ⟪y i t, v⟫_ℝ) :
    C ≤ agentInnerMinAt y v t := le_csInf (Set.range_nonempty _) fun _ ⟨i, hEq⟩ ↦ hEq ▸ h i

theorem exists_eq_agentInnerMinAt [Finite V] [Nonempty V] (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ∃ i : V, ⟪y i t, v⟫_ℝ = agentInnerMinAt y v t :=
  (Set.finite_range _).isCompact.sInf_mem (Set.range_nonempty _)

theorem le_agentInnerMaxAt [Finite V] (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : V) : ⟪y i t, v⟫_ℝ ≤ agentInnerMaxAt y v t :=
  le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

theorem agentInnerMaxAt_le [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {t C : ℝ} (h : ∀ i : V, ⟪y i t, v⟫_ℝ ≤ C) :
    agentInnerMaxAt y v t ≤ C := csSup_le (Set.range_nonempty _) fun _ ⟨i, hEq⟩ ↦ hEq ▸ h i

theorem exists_eq_agentInnerMaxAt [Finite V] [Nonempty V] (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ∃ i : V, ⟪y i t, v⟫_ℝ = agentInnerMaxAt y v t :=
  (Set.finite_range _).isCompact.sSup_mem (Set.range_nonempty _)

theorem agentInnerMin_le_agentInnerMinAt [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b t : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (v : EuclideanSpace ℝ (Fin d))
    (ht : t ∈ Set.Icc a b) : agentInnerMin y v a b ≤ agentInnerMinAt y v t :=
  le_agentInnerMinAt fun i ↦ agentInnerMin_le hy v i ht

theorem agentInnerMaxAt_le_agentInnerMax [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b t : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (v : EuclideanSpace ℝ (Fin d))
    (ht : t ∈ Set.Icc a b) : agentInnerMaxAt y v t ≤ agentInnerMax y v a b :=
  agentInnerMaxAt_le fun i ↦ le_agentInnerMax hy v i ht

theorem agentInnerMinAt_le_agentInnerMaxAt [Finite V] [Nonempty V]
    (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    agentInnerMinAt y v t ≤ agentInnerMaxAt y v t :=
  (agentInnerMinAt_le y v t (Classical.arbitrary V)).trans
    (le_agentInnerMaxAt y v t (Classical.arbitrary V))

theorem norm_sub_le_agentDiameter [Finite V] (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i j : V) : ‖y i t - y j t‖ ≤ agentDiameter y t :=
  le_csSup (Set.finite_range _).bddAbove ⟨(i, j), rfl⟩

theorem agentDiameter_le [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {t C : ℝ}
    (h : ∀ i j : V, ‖y i t - y j t‖ ≤ C) : agentDiameter y t ≤ C :=
  csSup_le (Set.range_nonempty _) fun _ ⟨⟨i, j⟩, hEq⟩ ↦ hEq ▸ h i j

theorem agentDiameter_nonneg (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ agentDiameter y t := Real.sSup_nonneg fun _ ⟨_, hEq⟩ ↦ hEq ▸ norm_nonneg _

theorem exists_eq_agentDiameter [Finite V] [Nonempty V] (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ∃ i j : V, ‖y i t - y j t‖ = agentDiameter y t :=
  let ⟨⟨i, j⟩, hEq⟩ := (Set.finite_range fun q : V × V ↦
    ‖y q.1 t - y q.2 t‖).isCompact.sSup_mem (Set.range_nonempty _)
  ⟨i, j, hEq⟩

theorem norm_sub_le_agentIntervalDiam [Finite V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (i j : V) {r s : ℝ}
    (hr : r ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) : ‖y i r - y j s‖ ≤ agentIntervalDiam y a b :=
  le_csSup (isCompact_univ_prod_Icc_sq (ι := V × V) (a := a) (b := b)
    (f := fun p q ↦ ‖y p.1 q.1 - y p.2 q.2‖) fun p ↦ cont_norm_sub (hy p.1) (hy p.2)).bddAbove
    ⟨((i, j), (r, s)), ⟨Set.mem_univ _, ⟨hr, hs⟩⟩, rfl⟩

theorem agentIntervalDiam_le [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ i j : V, ∀ r ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖y i r - y j s‖ ≤ C) :
    agentIntervalDiam y a b ≤ C :=
  csSup_le ⟨0, ((Classical.arbitrary V, Classical.arbitrary V), (a, a)),
    ⟨Set.mem_univ _, ⟨Set.left_mem_Icc.mpr hab, Set.left_mem_Icc.mpr hab⟩⟩, by simp⟩
    fun _ ⟨⟨⟨i, j⟩, ⟨r, s⟩⟩, ⟨_, ⟨hr, hs⟩⟩, hEq⟩ ↦ hEq ▸ h i j r hr s hs

theorem agentIntervalDiam_nonneg (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    0 ≤ agentIntervalDiam y a b := Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ norm_nonneg _

theorem exists_eq_agentIntervalDiam [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hab : a ≤ b)
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) :
    ∃ i j : V, ∃ r ∈ Set.Icc a b, ∃ s ∈ Set.Icc a b,
      ‖y i r - y j s‖ = agentIntervalDiam y a b :=
  let ⟨⟨⟨i, j⟩, ⟨r, s⟩⟩, ⟨_, ⟨hr, hs⟩⟩, hEq⟩ :=
    (isCompact_univ_prod_Icc_sq (ι := V × V) (a := a) (b := b)
      (f := fun p q ↦ ‖y p.1 q.1 - y p.2 q.2‖) fun p ↦ cont_norm_sub (hy p.1) (hy p.2)).sSup_mem
      ⟨0, ((Classical.arbitrary V, Classical.arbitrary V), (a, a)),
        ⟨Set.mem_univ _, ⟨Set.left_mem_Icc.mpr hab, Set.left_mem_Icc.mpr hab⟩⟩, by simp⟩
  ⟨i, j, r, hr, s, hs, hEq⟩

theorem agentDiameter_le_agentIntervalDiam [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b t : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    agentDiameter y t ≤ agentIntervalDiam y a b :=
  agentDiameter_le fun i j ↦ norm_sub_le_agentIntervalDiam hy i j ht ht

theorem agentIntervalDiam_mono_interval [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁)
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hy : ∀ i, ContinuousOn (y i) (Set.Icc a₂ b₂)) :
    agentIntervalDiam y a₁ b₁ ≤ agentIntervalDiam y a₂ b₂ :=
  agentIntervalDiam_le h₁ fun i j _ hr _ hs ↦
    norm_sub_le_agentIntervalDiam hy i j (Set.Icc_subset_Icc ha hb hr) (Set.Icc_subset_Icc ha hb hs)

theorem norm_le_agentNormBoundOn [Finite V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (i : V) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : ‖y i t‖ ≤ agentNormBoundOn y a b :=
  le_csSup (isCompact_univ_prod_Icc (ι := V) (a := a) (b := b) (f := fun j s ↦ ‖y j s‖)
    fun j ↦ (hy j).norm).bddAbove ⟨(i, t), ⟨Set.mem_univ i, ht⟩, rfl⟩

theorem agentNormBoundOn_le [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b C : ℝ} (hab : a ≤ b) (h : ∀ i : V, ∀ t ∈ Set.Icc a b, ‖y i t‖ ≤ C) :
    agentNormBoundOn y a b ≤ C :=
  csSup_le ⟨‖y (Classical.arbitrary V) a‖, (Classical.arbitrary V, a),
    ⟨Set.mem_univ _, Set.left_mem_Icc.mpr hab⟩, rfl⟩ fun _ ⟨⟨i, t⟩, ⟨_, ht⟩, hEq⟩ ↦ hEq ▸ h i t ht

theorem agentNormBoundOn_nonneg (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    0 ≤ agentNormBoundOn y a b := Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ norm_nonneg _

theorem exists_eq_agentNormBoundOn [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hab : a ≤ b)
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) :
    ∃ i : V, ∃ t ∈ Set.Icc a b, ‖y i t‖ = agentNormBoundOn y a b :=
  let ⟨⟨i, t⟩, ⟨_, ht⟩, hEq⟩ :=
    (isCompact_univ_prod_Icc (ι := V) (a := a) (b := b) (f := fun j s ↦ ‖y j s‖)
      fun j ↦ (hy j).norm).sSup_mem ⟨‖y (Classical.arbitrary V) a‖, (Classical.arbitrary V, a),
        ⟨Set.mem_univ _, Set.left_mem_Icc.mpr hab⟩, rfl⟩
  ⟨i, t, ht, hEq⟩

theorem norm_sub_self_le_agentSelfOscOn [Finite V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (i : V) {r s : ℝ}
    (hr : r ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) : ‖y i r - y i s‖ ≤ agentSelfOscOn y a b :=
  le_csSup (isCompact_univ_prod_Icc_sq (ι := V) (a := a) (b := b)
    (f := fun j q ↦ ‖y j q.1 - y j q.2‖) fun j ↦ cont_norm_sub (hy j) (hy j)).bddAbove
    ⟨(i, (r, s)), ⟨Set.mem_univ i, ⟨hr, hs⟩⟩, rfl⟩

theorem agentSelfOscOn_le [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b C : ℝ}
    (hab : a ≤ b) (h : ∀ i : V, ∀ r ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖y i r - y i s‖ ≤ C) :
    agentSelfOscOn y a b ≤ C :=
  csSup_le ⟨0, (Classical.arbitrary V, (a, a)),
    ⟨Set.mem_univ _, ⟨Set.left_mem_Icc.mpr hab, Set.left_mem_Icc.mpr hab⟩⟩, by simp⟩
    fun _ ⟨⟨i, ⟨r, s⟩⟩, ⟨_, ⟨hr, hs⟩⟩, hEq⟩ ↦ hEq ▸ h i r hr s hs

theorem agentSelfOscOn_nonneg (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    0 ≤ agentSelfOscOn y a b := Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ norm_nonneg _

theorem exists_eq_agentSelfOscOn [Finite V] [Nonempty V] {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hab : a ≤ b) (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) :
    ∃ i : V, ∃ r ∈ Set.Icc a b, ∃ s ∈ Set.Icc a b, ‖y i r - y i s‖ = agentSelfOscOn y a b :=
  let ⟨⟨i, ⟨r, s⟩⟩, ⟨_, ⟨hr, hs⟩⟩, hEq⟩ :=
    (isCompact_univ_prod_Icc_sq (ι := V) (a := a) (b := b)
      (f := fun j q ↦ ‖y j q.1 - y j q.2‖) fun j ↦ cont_norm_sub (hy j) (hy j)).sSup_mem
      ⟨0, (Classical.arbitrary V, (a, a)),
        ⟨Set.mem_univ _, ⟨Set.left_mem_Icc.mpr hab, Set.left_mem_Icc.mpr hab⟩⟩, by simp⟩
  ⟨i, r, hr, s, hs, hEq⟩

theorem agentInnerMax_sub_agentInnerMin_le_agentIntervalDiam [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (hab : a ≤ b)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1) :
    agentInnerMax y w a b - agentInnerMin y w a b ≤ agentIntervalDiam y a b := by
  obtain ⟨k, r, hr, hkr⟩ := exists_eq_agentInnerMax w hab hy
  obtain ⟨l, s, hs, hls⟩ := exists_eq_agentInnerMin w hab hy
  rw [← hkr, ← hls, ← inner_sub_left]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    ((mul_le_mul (norm_sub_le_agentIntervalDiam hy k l hr hs) hw (norm_nonneg _)
      (agentIntervalDiam_nonneg y a b)).trans_eq (mul_one _))

private lemma exists_unit_inner_eq_norm {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ ‖z‖ = ⟪z, w⟫_ℝ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨(‖z‖⁻¹) • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
      mul_div_cancel_left₀ _ hn.ne']

theorem norm_le_agentNormBoundOn_of_inner_box [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (hab : a ≤ b) {z : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 → ⟪z, w⟫_ℝ ≤ agentInnerMax y w a b) :
    ‖z‖ ≤ agentNormBoundOn y a b := by
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; exact agentNormBoundOn_nonneg y a b
  · obtain ⟨w, hw, hzw⟩ := exists_unit_inner_eq_norm hz0
    refine (hzw.trans_le (hz w hw)).trans (agentInnerMax_le hab fun j s hs ↦ ?_)
    exact (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans_eq
      (by rw [hw, mul_one])).trans (norm_le_agentNormBoundOn hy j hs)

theorem norm_sub_le_mul_agentIntervalDiam_of_inner_osc [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b C : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (hab : a ≤ b) (hC : 0 ≤ C)
    {z₁ z₂ : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 →
      ⟪z₁ - z₂, w⟫_ℝ ≤ C * (agentInnerMax y w a b - agentInnerMin y w a b)) :
    ‖z₁ - z₂‖ ≤ C * agentIntervalDiam y a b := by
  by_cases h0 : z₁ - z₂ = 0
  · rw [h0, norm_zero]; exact mul_nonneg hC (agentIntervalDiam_nonneg y a b)
  · obtain ⟨w, hw, hzw⟩ := exists_unit_inner_eq_norm h0
    exact (hzw.trans_le (hz w hw)).trans (mul_le_mul_of_nonneg_left
      (agentInnerMax_sub_agentInnerMin_le_agentIntervalDiam hy hab hw.le) hC)

theorem agentDiameter_le_of_inner_box [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b t : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (hab : a ≤ b)
    (ht : ∀ i : V, ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 →
      agentInnerMin y w a b ≤ ⟪y i t, w⟫_ℝ ∧ ⟪y i t, w⟫_ℝ ≤ agentInnerMax y w a b) :
    agentDiameter y t ≤ agentIntervalDiam y a b :=
  agentDiameter_le fun i j ↦ by
    simpa only [one_mul] using norm_sub_le_mul_agentIntervalDiam_of_inner_osc hy hab zero_le_one
      fun w hw ↦ by rw [inner_sub_left, one_mul]; linarith [(ht i w hw).2, (ht j w hw).1]

theorem agentIntervalDiam_le_mul_of_inner_osc [Finite V] [Nonempty V]
    {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {a b a' b' C : ℝ}
    (hy : ∀ i, ContinuousOn (y i) (Set.Icc a b)) (hab : a ≤ b) (hab' : a' ≤ b') (hC : 0 ≤ C)
    (hosc : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 →
      agentInnerMax y w a' b' - agentInnerMin y w a' b' ≤
        C * (agentInnerMax y w a b - agentInnerMin y w a b))
    (hy' : ∀ i, ContinuousOn (y i) (Set.Icc a' b')) :
    agentIntervalDiam y a' b' ≤ C * agentIntervalDiam y a b :=
  agentIntervalDiam_le hab' fun i j _ hr _ hs ↦
    norm_sub_le_mul_agentIntervalDiam_of_inner_osc hy hab hC fun w hw ↦ by
      rw [inner_sub_left]
      exact (sub_le_sub (le_agentInnerMax hy' w i hr)
        (agentInnerMin_le hy' w j hs)).trans (hosc w hw)

end AgentObservables

end ExtremaAndObservables

/-! ### Digraph adjacency indicator and connectivity -/

section DigraphSetup

/-- `0/1` adjacency indicator `χᵢⱼ` of a digraph `D`. -/
noncomputable def chiIndicator {V : Type*} (D : Digraph V) (i j : V) : ℝ :=
  @ite ℝ (D.Adj i j) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `chiIndicator`. -/
lemma chiIndicator_def {V : Type*} (D : Digraph V) (i j : V) :
    chiIndicator D i j = @ite ℝ (D.Adj i j) (Classical.propDecidable _) 1 0 := rfl

@[simp] theorem chiIndicator_of_adj {V : Type*} {D : Digraph V} {i j : V} (h : D.Adj i j) :
    chiIndicator D i j = 1 := by rw [chiIndicator_def]; split_ifs; rfl

@[simp] theorem chiIndicator_of_not_adj {V : Type*} {D : Digraph V} {i j : V} (h : ¬ D.Adj i j) :
    chiIndicator D i j = 0 := by rw [chiIndicator_def]; split_ifs; rfl

theorem chiIndicator_nonneg {V : Type*} (D : Digraph V) (i j : V) : 0 ≤ chiIndicator D i j := by
  by_cases h : D.Adj i j <;> simp [h]

theorem chiIndicator_le_one {V : Type*} (D : Digraph V) (i j : V) : chiIndicator D i j ≤ 1 := by
  by_cases h : D.Adj i j <;> simp [h]

theorem chiIndicator_self_of_isLoopless {V : Type*} {D : Digraph V} (hL : D.IsLoopless) (i : V) :
    chiIndicator D i i = 0 := chiIndicator_of_not_adj (hL.not_adj_self i)

/-- A strongly connected digraph on at least two vertices has positive diameter (`1 ≤ D.diam`). -/
theorem one_le_diam_of_stronglyConnected {V : Type*} [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} (hD : D.IsStronglyConnected) : 1 ≤ D.diam := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact Nat.succ_le_of_lt ((hD.dist_pos_of_ne huv).trans_le (hD.dist_le_diam u v))

/-- The diameter of a strongly connected finite nonempty digraph is at most `#V - 1`. -/
theorem diam_le_card_sub_one {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : D.diam ≤ Fintype.card V - 1 := by
  obtain ⟨u, v, huv⟩ := hD.exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := hD.exists_isPath_length_eq_dist u v
  rw [TauCeti.ArrowWalk.isPath_def] at hp
  have hle : p.vertices.length ≤ Fintype.card V := hp.length_le_card
  have hlenv : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
  omega

theorem outDegree_le_card_sub_one {V : Type*} [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (i : V) : D.outDegree i ≤ Fintype.card V - 1 := by
  classical
  rw [D.outDegree_eq_card_filter i]
  exact (Finset.card_le_card fun w hw ↦ Finset.mem_erase.mpr
    ⟨(hL.ne_of_adj (Finset.mem_filter.mp hw).2).symm, Finset.mem_univ w⟩).trans_eq
    (Finset.card_erase_of_mem (Finset.mem_univ i))

/-- Sum of off-diagonal adjacency indicators equals the digraph out-degree in a loopless digraph. -/
theorem sum_chiIndicator_ne_eq_outDegree {V : Type*} [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (i : V) :
    (∑ j : V, @ite ℝ (j ≠ i) (Classical.dec _) (chiIndicator D i j) 0) = (D.outDegree i : ℝ) := by
  classical
  rw [D.outDegree_eq_card_filter i, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp [hL.not_adj_self j]
  · by_cases hadj : D.Adj i j <;> simp [hji, hadj]

theorem sum_chiIndicator_ne_le_card_sub_one {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    (∑ j : V, @ite ℝ (j ≠ i) (Classical.dec _) (chiIndicator D i j) 0) ≤
      (Fintype.card V : ℝ) - 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    show @ite ℝ (i ≠ i) (Classical.dec _) (chiIndicator D i i) 0 = 0 by simp, zero_add]
  refine (Finset.sum_le_sum fun j hj ↦ by
    simpa [(Finset.mem_erase.mp hj).1] using chiIndicator_le_one D i j).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]

/-- A strongly connected finite digraph on at least two vertices has at least one arc. -/
theorem exists_adj_of_stronglyConnected {V : Type*} [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} (hD : D.IsStronglyConnected) : ∃ u v : V, D.Adj u v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  rcases Relation.ReflTransGen.cases_head (hD u v) with rfl | ⟨w, huw, _⟩
  · exact absurd rfl huv
  · exact ⟨u, w, huw⟩

/-- Between any `u, v : V` in a strongly connected finite digraph `D`, there is a simple
vertex chain `l` from `u` to `v` of length at most `D.diam + 1` whose consecutive pairs `(a, b)`
satisfy `D.Adj b a`. -/
theorem exists_reverse_chain_le_diam {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u v : V) :
    ∃ l : List V, l.head? = some u ∧ l.getLast? = some v ∧ l.Nodup ∧
      l.IsChain (fun a b ↦ D.Adj b a) ∧ l.length ≤ D.diam + 1 := by
  have hD_rev : D.reverse.IsStronglyConnected := fun x y ↦
    Digraph.reflTransGen_reverse_iff.mpr (hD y x)
  obtain ⟨p, hp, hlen⟩ := hD_rev.exists_isPath_length_eq_dist u v
  rw [TauCeti.ArrowWalk.isPath_def] at hp
  refine ⟨p.vertices, @Quiver.Path.vertices_head? V ⟨D.reverse.AdjHom⟩ u v p,
    p.vertices_getLast?, hp, (D.reverse.isChain_vertices p).imp fun {a b} h ↦
      (D.reverse_adj a b).mp h, ?_⟩
  have hlenv : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.reverse.AdjHom⟩ u v p
  have hdist : D.reverse.dist u v ≤ D.diam := by
    simpa only [D.diam_reverse] using hD_rev.dist_le_diam u v
  omega

end DigraphSetup

/-! ### Persistence Excitation, influence bounds, and Carathéodory ODE models -/

section ModelsAndPE

/-- Persistence Excitation condition **(PE)**: `0 < T`, `0 < αTilde`, and for every arc
`D.Adj i j` and every `t ≥ 0`, `αTilde ≤ ∫ s in t..(t + T), α i j s`. -/
def PersistenceExcitation {V : Type*} (D : Digraph V) (α : V → V → ℝ → ℝ)
    (T αTilde : ℝ) : Prop :=
  0 < T ∧ 0 < αTilde ∧ ∀ ⦃i j : V⦄, D.Adj i j → ∀ t : ℝ, 0 ≤ t →
    αTilde ≤ ∫ s in t..(t + T), α i j s

/-- Definitional unfolding of `PersistenceExcitation`. -/
lemma persistenceExcitation_def {V : Type*} (D : Digraph V) (α : V → V → ℝ → ℝ) (T αTilde : ℝ) :
    PersistenceExcitation D α T αTilde = (0 < T ∧ 0 < αTilde ∧
      ∀ ⦃i j : V⦄, D.Adj i j → ∀ t : ℝ, 0 ≤ t → αTilde ≤ ∫ s in t..(t + T), α i j s) := rfl

@[simp, grind =]
theorem persistenceExcitation_iff {V : Type*} {D : Digraph V} {α : V → V → ℝ → ℝ}
    {T αTilde : ℝ} : PersistenceExcitation D α T αTilde ↔ (0 < T ∧ 0 < αTilde ∧
      ∀ ⦃i j : V⦄, D.Adj i j → ∀ t : ℝ, 0 ≤ t → αTilde ≤ ∫ s in t..(t + T), α i j s) := .rfl

theorem intervalIntegrable_of_aestronglyMeasurable_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ici 0)))
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have hsub : Set.uIoc a b ⊆ Set.Ici 0 := fun t ht ↦ by
    rcases le_total a b with hab | hba
    · rw [Set.uIoc_of_le hab] at ht; exact ha.trans ht.1.le
    · rw [Set.uIoc_of_ge hba] at ht; exact hb.trans ht.1.le
  refine Integrable.mono' (intervalIntegrable_iff.mp (intervalIntegrable_const (c := C)))
    (hf_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht; exact hf_bdd t (hsub ht)

private lemma intervalIntegrable_of_unit_bounded {V : Type*}
    {α : V → V → ℝ → ℝ}
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (i j : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (α i j) volume a b :=
  intervalIntegrable_of_aestronglyMeasurable_bounded (C := 1) ha hb (hα_meas i j) fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hα_bdd i j t ht).1]; exact (hα_bdd i j t ht).2

theorem PersistenceExcitation.le_duration {V : Type*} [Fintype V] (hN : 2 ≤ Fintype.card V)
    {D : Digraph V} (hD : D.IsStronglyConnected) {α : V → V → ℝ → ℝ} {T αTilde : ℝ}
    (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1) : αTilde ≤ T := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_stronglyConnected hN hD
  have h1 := by simpa only [zero_add] using hPE.2.2 huv 0 le_rfl
  have h2 : ∫ s in (0 : ℝ)..T, α u v s ≤ ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hPE.1.le
      (intervalIntegrable_of_unit_bounded hα_meas hα_bdd u v le_rfl hPE.1.le)
      intervalIntegrable_const fun s hs ↦ (hα_bdd u v s hs.1).2
  simpa using h1.trans h2

/-- Global supremum `K` of an influence function `ψ : E → ℝ`. -/
noncomputable def influenceSup {E : Type*} (ψ : E → ℝ) : ℝ := sSup (Set.range ψ)

/-- Definitional unfolding of `influenceSup`. -/
lemma influenceSup_def {E : Type*} (ψ : E → ℝ) : influenceSup ψ = sSup (Set.range ψ) := rfl

theorem le_influenceSup {E : Type*} {ψ : E → ℝ} (hB : BddAbove (Set.range ψ)) (x : E) :
    ψ x ≤ influenceSup ψ := le_csSup hB ⟨x, rfl⟩

theorem influenceSup_le {E : Type*} [Nonempty E] {ψ : E → ℝ} {K : ℝ} (hK : ∀ x, ψ x ≤ K) :
    influenceSup ψ ≤ K := csSup_le (Set.range_nonempty ψ) fun _ ⟨x, hEq⟩ ↦ hEq ▸ hK x

theorem influenceSup_pos {E : Type*} [Nonempty E] {ψ : E → ℝ} (hpos : ∀ x, 0 < ψ x)
    (hB : BddAbove (Set.range ψ)) : 0 < influenceSup ψ :=
  (hpos (Classical.arbitrary E)).trans_le (le_influenceSup hB (Classical.arbitrary E))

/-- Minimum of `ψ` on `closedBall 0 r ×ˢ closedBall 0 r` (`ψ₀`). -/
noncomputable def influenceMinOnBall {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : ℝ :=
  sInf (ψ '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r))

/-- Definitional unfolding of `influenceMinOnBall`. -/
lemma influenceMinOnBall_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    influenceMinOnBall ψ r = sInf (ψ '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)) := rfl

theorem influenceMinOnBall_le {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ)
    {r : ℝ} {y z : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r) :
    influenceMinOnBall ψ r ≤ ψ (y, z) :=
  csInf_le (((isCompact_closedBall 0 r).prod (isCompact_closedBall 0 r)).image hψ).bddBelow
    ⟨(y, z), ⟨by simpa, by simpa⟩, rfl⟩

theorem le_influenceMinOnBall {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {r c : ℝ} (hr : 0 ≤ r)
    (hc : ∀ y z : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ r → ‖z‖ ≤ r → c ≤ ψ (y, z)) :
    c ≤ influenceMinOnBall ψ r :=
  le_csInf ⟨ψ (0, 0), (0, 0), by simp [hr], rfl⟩ fun _ ⟨⟨y, z⟩, ⟨hy, hz⟩, hEq⟩ ↦
    hEq ▸ hc y z (by simpa using hy) (by simpa using hz)

theorem influenceMinOnBall_pos {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ)
    (hpos : ∀ p, 0 < ψ p) {r : ℝ} (hr : 0 ≤ r) : 0 < influenceMinOnBall ψ r :=
  let ⟨p, _, hp⟩ := (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).prod
    (isCompact_closedBall 0 r)).image hψ).sInf_mem ⟨ψ (0, 0), (0, 0), by simp [hr], rfl⟩
  influenceMinOnBall_def ψ r ▸ hp ▸ hpos p

theorem influenceMinOnBall_le_influenceSup {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ)
    {r : ℝ} (hr : 0 ≤ r) (hB : BddAbove (Set.range ψ)) :
    influenceMinOnBall ψ r ≤ influenceSup ψ :=
  (influenceMinOnBall_le hψ (by simpa using hr) (by simpa using hr)).trans
    (le_influenceSup hB (0, 0))

private lemma card_sub_one_pos {V : Type*} [Fintype V] (hN : 2 ≤ Fintype.card V) :
    (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
  have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  linarith

section ModelDefs

variable {V : Type*} {d : ℕ} [Fintype V]

/-- General non-universal delayed alignment right-hand side
`∑_{j ≠ i} χᵢⱼ αᵢⱼ(t) cᵢⱼ(t) (yⱼ(t - τᵢⱼ(t)) - yᵢ(t))`. -/
noncomputable def alignmentRHS (D : Digraph V) (α c τ : V → V → ℝ → ℝ)
    (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (i : V) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : V, @ite (EuclideanSpace ℝ (Fin d)) (j ≠ i) (Classical.dec _)
    ((chiIndicator D i j * α i j t * c i j t) • (y j (t - τ i j t) - y i t)) 0
lemma alignmentRHS_def (D : Digraph V) (α c τ : V → V → ℝ → ℝ)
    (y : V → ℝ → EuclideanSpace ℝ (Fin d)) (i : V) (t : ℝ) : alignmentRHS D α c τ y i t =
      ∑ j : V, @ite (EuclideanSpace ℝ (Fin d)) (j ≠ i) (Classical.dec _)
        ((chiIndicator D i j * α i j t * c i j t) • (y j (t - τ i j t) - y i t)) 0 := rfl

/-- Normalized first-order communication weight `bᵢⱼ(t) = ψ(xᵢ(t), xⱼ(t - τᵢⱼ(t))) / (N - 1)`. -/
noncomputable def commRateFO (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) : ℝ :=
  ψ (x i t, x j (t - τ i j t)) / ((Fintype.card V : ℝ) - 1)
lemma commRateFO_def (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) :
    commRateFO ψ τ x i j t = ψ (x i t, x j (t - τ i j t)) / ((Fintype.card V : ℝ) - 1) := rfl

theorem commRateFO_nonneg (hN : 2 ≤ Fintype.card V)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ∀ p, 0 ≤ ψ p)
    (τ : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) :
    0 ≤ commRateFO ψ τ x i j t := div_nonneg (hψ _) (card_sub_one_pos hN).le

theorem commRateFO_le (hN : 2 ≤ Fintype.card V)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hψ : ∀ p, ψ p ≤ K)
    (τ : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) :
    commRateFO ψ τ x i j t ≤ K / ((Fintype.card V : ℝ) - 1) :=
  div_le_div_of_nonneg_right (hψ _) (card_sub_one_pos hN).le

theorem le_commRateFO (hN : 2 ≤ Fintype.card V)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {c₀ : ℝ}
    {τ : V → V → ℝ → ℝ} {x : V → ℝ → EuclideanSpace ℝ (Fin d)} {i j : V} {t : ℝ}
    (h : c₀ ≤ ψ (x i t, x j (t - τ i j t))) :
    c₀ / ((Fintype.card V : ℝ) - 1) ≤ commRateFO ψ τ x i j t :=
  div_le_div_of_nonneg_right h (card_sub_one_pos hN).le

/-- Right-hand side of the delayed non-universal first-order Hegselmann–Krause alignment system.
-/
noncomputable def hegselmannKrauseRHS (D : Digraph V) (α : V → V → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (τ : V → V → ℝ → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i : V) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  alignmentRHS D α (commRateFO ψ τ x) τ x i t
lemma hegselmannKrauseRHS_def (D : Digraph V) (α : V → V → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (τ : V → V → ℝ → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i : V) (t : ℝ) :
    hegselmannKrauseRHS D α ψ τ x i t = alignmentRHS D α (commRateFO ψ τ x) τ x i t := rfl

/-- Carathéodory / a.e.-differentiable solution predicate for the delayed non-universal
first-order Hegselmann–Krause system with initial history `x₀` on `[-τMax, 0]`. -/
def IsFirstOrderSolution (D : Digraph V) (α : V → V → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (τ : V → V → ℝ → ℝ)
    (τMax : ℝ) (x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : V, ContinuousOn (x i) (Set.Ici (-τMax))) ∧
  (∀ i : V, ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval (x i) 0 b) ∧
  (∀ i : V, ∀ t ∈ Set.Icc (-τMax) 0, x i t = x₀ i t) ∧
  (∀ i : V, ∀ᵐ t, 0 < t → HasDerivAt (x i) (hegselmannKrauseRHS D α ψ τ x i t) t)
lemma isFirstOrderSolution_def (D : Digraph V) (α : V → V → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (τ : V → V → ℝ → ℝ)
    (τMax : ℝ) (x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderSolution D α ψ τ τMax x₀ x =
      ((∀ i : V, ContinuousOn (x i) (Set.Ici (-τMax))) ∧
       (∀ i : V, ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval (x i) 0 b) ∧
       (∀ i : V, ∀ t ∈ Set.Icc (-τMax) 0, x i t = x₀ i t) ∧
       (∀ i : V, ∀ᵐ t, 0 < t → HasDerivAt (x i) (hegselmannKrauseRHS D α ψ τ x i t) t)) := rfl

@[simp, grind =]
theorem isFirstOrderSolution_iff {D : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {τ : V → V → ℝ → ℝ}
    {τMax : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsFirstOrderSolution D α ψ τ τMax x₀ x ↔
      (∀ i : V, ContinuousOn (x i) (Set.Ici (-τMax))) ∧
      (∀ i : V, ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval (x i) 0 b) ∧
      (∀ i : V, ∀ t ∈ Set.Icc (-τMax) 0, x i t = x₀ i t) ∧
      (∀ i : V, ∀ᵐ t, 0 < t → HasDerivAt (x i) (hegselmannKrauseRHS D α ψ τ x i t) t) := .rfl

/-- Normalized second-order communication weight
`cᵢⱼ(t) = ψ̃(‖xᵢ(t) - xⱼ(t - τᵢⱼ(t))‖) / (N - 1)`. -/
noncomputable def commRateSO (ψtilde : ℝ → ℝ) (τ : V → V → ℝ → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) : ℝ :=
  ψtilde ‖x i t - x j (t - τ i j t)‖ / ((Fintype.card V : ℝ) - 1)
lemma commRateSO_def (ψtilde : ℝ → ℝ) (τ : V → V → ℝ → ℝ)
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) : commRateSO ψtilde τ x i j t =
      ψtilde ‖x i t - x j (t - τ i j t)‖ / ((Fintype.card V : ℝ) - 1) := rfl

theorem commRateSO_nonneg (hN : 2 ≤ Fintype.card V) {ψtilde : ℝ → ℝ} (hψ : ∀ r, 0 ≤ ψtilde r)
    (τ : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) :
    0 ≤ commRateSO ψtilde τ x i j t := div_nonneg (hψ _) (card_sub_one_pos hN).le

theorem commRateSO_le (hN : 2 ≤ Fintype.card V) {ψtilde : ℝ → ℝ} {K : ℝ} (hψ : ∀ r, ψtilde r ≤ K)
    (τ : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) :
    commRateSO ψtilde τ x i j t ≤ K / ((Fintype.card V : ℝ) - 1) :=
  div_le_div_of_nonneg_right (hψ _) (card_sub_one_pos hN).le

theorem le_commRateSO (hN : 2 ≤ Fintype.card V) {ψtilde : ℝ → ℝ} {c₀ : ℝ}
    {τ : V → V → ℝ → ℝ} {x : V → ℝ → EuclideanSpace ℝ (Fin d)} {i j : V} {t : ℝ}
    (h : c₀ ≤ ψtilde ‖x i t - x j (t - τ i j t)‖) :
    c₀ / ((Fintype.card V : ℝ) - 1) ≤ commRateSO ψtilde τ x i j t :=
  div_le_div_of_nonneg_right h (card_sub_one_pos hN).le

/-- Right-hand side of the delayed non-universal second-order Cucker–Smale velocity equation. -/
noncomputable def cuckerSmaleVelRHS (D : Digraph V) (α : V → V → ℝ → ℝ) (ψtilde : ℝ → ℝ)
    (τ : V → V → ℝ → ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (i : V) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := alignmentRHS D α (commRateSO ψtilde τ x) τ v i t
lemma cuckerSmaleVelRHS_def (D : Digraph V) (α : V → V → ℝ → ℝ) (ψtilde : ℝ → ℝ)
    (τ : V → V → ℝ → ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (i : V) (t : ℝ) :
    cuckerSmaleVelRHS D α ψtilde τ x v i t =
      alignmentRHS D α (commRateSO ψtilde τ x) τ v i t := rfl

/-- Carathéodory / a.e.-differentiable solution predicate for the delayed non-universal
second-order Cucker–Smale system with initial histories `x₀, v₀` on `[-τMax, 0]`. -/
def IsSecondOrderSolution (D : Digraph V) (α : V → V → ℝ → ℝ) (ψtilde : ℝ → ℝ)
    (τ : V → V → ℝ → ℝ) (τMax : ℝ) (x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : V, ContinuousOn (x i) (Set.Ici (-τMax))) ∧
  (∀ i : V, ContinuousOn (v i) (Set.Ici (-τMax))) ∧
  (∀ i : V, ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval (x i) 0 b) ∧
  (∀ i : V, ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval (v i) 0 b) ∧
  (∀ i : V, ∀ t ∈ Set.Icc (-τMax) 0, x i t = x₀ i t ∧ v i t = v₀ i t) ∧
  (∀ i : V, ∀ᵐ t, 0 < t → HasDerivAt (x i) (v i t) t) ∧
  (∀ i : V, ∀ᵐ t, 0 < t → HasDerivAt (v i) (cuckerSmaleVelRHS D α ψtilde τ x v i t) t)
lemma isSecondOrderSolution_def (D : Digraph V) (α : V → V → ℝ → ℝ) (ψtilde : ℝ → ℝ)
    (τ : V → V → ℝ → ℝ) (τMax : ℝ) (x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v =
      ((∀ i : V, ContinuousOn (x i) (Set.Ici (-τMax))) ∧
       (∀ i : V, ContinuousOn (v i) (Set.Ici (-τMax))) ∧
       (∀ i : V, ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval (x i) 0 b) ∧
       (∀ i : V, ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval (v i) 0 b) ∧
       (∀ i : V, ∀ t ∈ Set.Icc (-τMax) 0, x i t = x₀ i t ∧ v i t = v₀ i t) ∧
       (∀ i : V, ∀ᵐ t, 0 < t → HasDerivAt (x i) (v i t) t) ∧
       (∀ i : V, ∀ᵐ t, 0 < t → HasDerivAt (v i) (cuckerSmaleVelRHS D α ψtilde τ x v i t) t)) := rfl

@[simp, grind =]
theorem isSecondOrderSolution_iff {D : Digraph V} {α : V → V → ℝ → ℝ} {ψtilde : ℝ → ℝ}
    {τ : V → V → ℝ → ℝ} {τMax : ℝ} {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v ↔
      (∀ i : V, ContinuousOn (x i) (Set.Ici (-τMax))) ∧
      (∀ i : V, ContinuousOn (v i) (Set.Ici (-τMax))) ∧
      (∀ i : V, ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval (x i) 0 b) ∧
      (∀ i : V, ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval (v i) 0 b) ∧
      (∀ i : V, ∀ t ∈ Set.Icc (-τMax) 0, x i t = x₀ i t ∧ v i t = v₀ i t) ∧
      (∀ i : V, ∀ᵐ t, 0 < t → HasDerivAt (x i) (v i t) t) ∧
      (∀ i : V, ∀ᵐ t, 0 < t → HasDerivAt (v i) (cuckerSmaleVelRHS D α ψtilde τ x v i t) t) := .rfl

end ModelDefs

end ModelsAndPE

/-! ### AC Exponential Grönwall & Unified Alignment Contraction Engine -/

section AlignmentEngine

/-- **AC Exponential Grönwall inequality**: if `g` is absolutely continuous on `[a, b]` with
a.e. derivative `g'` satisfying `g' t + c * g t ≤ rhs t` on `(a, b]`, then
`g b ≤ Real.exp (-c * (b - a)) * g a + ∫ s in a..b, Real.exp (-c * (b - s)) * rhs s`. -/
theorem exp_gronwall_le_of_ac {g g' rhs : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b) (hrhs : IntervalIntegrable rhs volume a b)
    (hg' : ∀ᵐ t, t ∈ Set.Ioc a b → HasDerivAt g (g' t) t)
    (hineq : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), g' t + c * g t ≤ rhs t) :
    g b ≤ Real.exp (-c * (b - a)) * g a + ∫ s in a..b, Real.exp (-c * (b - s)) * rhs s := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (c * t) * g t
  have hF : AbsolutelyContinuousOnInterval F a b :=
    ((LipschitzWith.id.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
      |>.comp_of_contDiffAt (φ := fun t : ℝ ↦ Real.exp (c * t))
        fun _ _ ↦ (contDiff_const.mul contDiff_id).exp.contDiffAt).mul hg
  have hF' : ∀ᵐ t, t ∈ Set.uIoc a b → HasDerivAt F (Real.exp (c * t) * (g' t + c * g t)) t := by
    rw [Set.uIoc_of_le hab]; filter_upwards [hg'] with t ht hmem
    have h1 : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    have hmul : HasDerivAt F (Real.exp (c * t) * c * g t + Real.exp (c * t) * g' t) t :=
      h1.mul (ht hmem)
    simpa [show Real.exp (c * t) * c * g t + Real.exp (c * t) * g' t =
      Real.exp (c * t) * (g' t + c * g t) by ring] using hmul
  have hmono : F b - F a ≤ ∫ s in a..b, Real.exp (c * s) * rhs s := by
    rw [← hF.integral_eq_sub_of_ae_hasDerivAt hF']
    refine intervalIntegral.integral_mono_ae_restrict hab
      (hF.intervalIntegrable_of_ae_hasDerivAt hF') (hrhs.continuousOn_mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hineq] with s hs; exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
  have hscaled := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (-c * b)).le
  have hlhs : Real.exp (-c * b) * (F b - F a) = g b - Real.exp (-c * (b - a)) * g a := by
    dsimp only [F]; rw [mul_sub, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show -c * b + c * b = 0 by ring, show -c * b + c * a = -c * (b - a) by ring,
      Real.exp_zero, one_mul]
  have hrhs_eq : Real.exp (-c * b) * ∫ s in a..b, Real.exp (c * s) * rhs s =
      ∫ s in a..b, Real.exp (-c * (b - s)) * rhs s := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; exact congrArg (· * rhs s) (congrArg Real.exp (by ring))
  rw [hlhs, hrhs_eq] at hscaled; linarith

/-- Path-contraction constant at graph distance `k` along a path of length at most `γ`. -/
noncomputable def stepShrinkage (N : ℕ) (K c₀ T τMax αTilde : ℝ) (γ k : ℕ) : ℝ :=
  Real.exp (-K * ((((k : ℝ) + 1) * (γ : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2) * (T + τMax) +
    τMax)) * (c₀ * αTilde / ((N : ℝ) - 1)) ^ k

/-- Definitional unfolding of `stepShrinkage`. -/
lemma stepShrinkage_def (N : ℕ) (K c₀ T τMax αTilde : ℝ) (γ k : ℕ) :
    stepShrinkage N K c₀ T τMax αTilde γ k =
      Real.exp (-K * ((((k : ℝ) + 1) * (γ : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2) * (T + τMax) +
        τMax)) * (c₀ * αTilde / ((N : ℝ) - 1)) ^ k := rfl

@[simp] theorem stepShrinkage_zero (N : ℕ) (K c₀ T τMax αTilde : ℝ) (γ : ℕ) :
    stepShrinkage N K c₀ T τMax αTilde γ 0 =
      Real.exp (-K * ((γ : ℝ) * (T + τMax) + τMax)) := by simp [stepShrinkage_def]

theorem stepShrinkage_succ (N : ℕ) (K c₀ T τMax αTilde : ℝ) (γ k : ℕ) :
    Real.exp (-K * (((γ : ℝ) - (k : ℝ)) * (T + τMax))) * (c₀ * αTilde / ((N : ℝ) - 1)) *
        stepShrinkage N K c₀ T τMax αTilde γ k =
      stepShrinkage N K c₀ T τMax αTilde γ (k + 1) := by
  rw [stepShrinkage_def, stepShrinkage_def, pow_succ]; push_cast
  calc _ = (Real.exp (-K * (((γ : ℝ) - (k : ℝ)) * (T + τMax))) *
          Real.exp (-K * ((((k : ℝ) + 1) * (γ : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2) *
            (T + τMax) + τMax))) *
          ((c₀ * αTilde / ((N : ℝ) - 1)) ^ k * (c₀ * αTilde / ((N : ℝ) - 1))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 3; ring

theorem stepShrinkage_nonneg {N : ℕ} (hN : 2 ≤ N) (K : ℝ) {c₀ T τMax αTilde : ℝ}
    (hc₀ : 0 ≤ c₀) (hα : 0 ≤ αTilde) (γ k : ℕ) : 0 ≤ stepShrinkage N K c₀ T τMax αTilde γ k :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg (mul_nonneg hc₀ hα)
    (sub_nonneg.mpr (by exact_mod_cast Nat.le_of_succ_le hN))) k)

theorem stepShrinkage_pos {N : ℕ} (hN : 2 ≤ N) (K : ℝ) {c₀ T τMax αTilde : ℝ}
    (hc₀ : 0 < c₀) (hα : 0 < αTilde) (γ k : ℕ) : 0 < stepShrinkage N K c₀ T τMax αTilde γ k :=
  mul_pos (Real.exp_pos _) (pow_pos (div_pos (mul_pos hc₀ hα)
    (sub_pos.mpr (by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hN))) k)

theorem stepShrinkage_succ_le {N : ℕ} (hN : 2 ≤ N) {γ k : ℕ} (hk : k < γ)
    {K c₀ T τMax αTilde : ℝ} (hc₀ : 0 < c₀) (hcK : c₀ ≤ K) (hα : 0 < αTilde)
    (hαT : αTilde ≤ T) (hτ : 0 < τMax) :
    stepShrinkage N K c₀ T τMax αTilde γ (k + 1) ≤ stepShrinkage N K c₀ T τMax αTilde γ k := by
  rw [← stepShrinkage_succ]
  have hden : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hγk : (1 : ℝ) ≤ (γ : ℝ) - (k : ℝ) := by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ γ := by exact_mod_cast hk
    rw [Nat.cast_add, Nat.cast_one] at hk1; linarith
  set u : ℝ := K * (((γ : ℝ) - (k : ℝ)) * (T + τMax))
  have hK : 0 < K := hc₀.trans_le hcK
  have h2 : c₀ * αTilde ≤ K * (T + τMax) := mul_le_mul hcK (by linarith) hα.le hK.le
  have h3 : K * (T + τMax) ≤ u := by
    dsimp only [u]; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK.le hγk) (by linarith)
  have hratio : Real.exp (-u) * (c₀ * αTilde / ((N : ℝ) - 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (((div_le_self (mul_nonneg hc₀.le hα.le) hden).trans
      (h2.trans h3)).trans (le_trans (by linarith) (Real.add_one_le_exp u)))
      (Real.exp_pos _).le).trans_eq (by rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'])
  simpa [u, mul_assoc] using mul_le_mul_of_nonneg_right hratio
    (stepShrinkage_nonneg hN K hc₀.le hα.le γ k)

theorem stepShrinkage_gamma_le {N : ℕ} (hN : 2 ≤ N) {γ r : ℕ} (hr : r ≤ γ)
    {K c₀ T τMax αTilde : ℝ} (hc₀ : 0 < c₀) (hcK : c₀ ≤ K) (hα : 0 < αTilde)
    (hαT : αTilde ≤ T) (hτ : 0 < τMax) :
    stepShrinkage N K c₀ T τMax αTilde γ γ ≤ stepShrinkage N K c₀ T τMax αTilde γ r := by
  have hstep : ∀ m : ℕ, r + m ≤ γ →
      stepShrinkage N K c₀ T τMax αTilde γ (r + m) ≤ stepShrinkage N K c₀ T τMax αTilde γ r := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih => intro hm; have h1 : r + m < γ := by omega
                   exact (stepShrinkage_succ_le hN h1 hc₀ hcK hα hαT hτ).trans (ih h1.le)
  have heq : r + (γ - r) = γ := Nat.add_sub_cancel' hr
  simpa only [heq] using hstep (γ - r) heq.le

theorem stepShrinkage_gamma_mem_Ioo {N : ℕ} (hN : 2 ≤ N) {γ : ℕ} (hγ : 1 ≤ γ)
    {K c₀ T τMax αTilde : ℝ} (hc₀ : 0 < c₀) (hcK : c₀ ≤ K) (hα : 0 < αTilde)
    (hαT : αTilde ≤ T) (hτ : 0 < τMax) :
    stepShrinkage N K c₀ T τMax αTilde γ γ ∈ Set.Ioo 0 1 := by
  refine ⟨stepShrinkage_pos hN K hc₀ hα γ γ, ?_⟩
  have hle := stepShrinkage_gamma_le hN (Nat.zero_le γ) hc₀ hcK hα hαT hτ
  rw [stepShrinkage_zero] at hle
  have hγ1 : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hpos := mul_pos (hc₀.trans_le hcK) (show 0 < (γ : ℝ) * (T + τMax) + τMax by nlinarith)
  exact hle.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))

private lemma ac_inner_const {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (w : EuclideanSpace ℝ (Fin d)) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪f t, w⟫_ℝ) a b := by
  rw [show (fun t ↦ ⟪f t, w⟫_ℝ) = (innerSL ℝ w) ∘ f by ext t; exact real_inner_comm w (f t)]
  exact (innerSL ℝ w).lipschitzWith.comp_absolutelyContinuousOnInterval hf

private lemma hasDerivAt_inner_const {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' w : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ⟪f s, w⟫_ℝ) ⟪f', w⟫_ℝ t := by
  convert (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t hf using 1
  · ext s; exact real_inner_comm w (f s)
  · exact real_inner_comm w f'

private lemma inner_alignmentRHS {V : Type*} {d : ℕ} [Fintype V] (D : Digraph V)
    {α c τ : V → V → ℝ → ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {i : V} {t : ℝ}
    (w : EuclideanSpace ℝ (Fin d)) : ⟪alignmentRHS D α c τ y i t, w⟫_ℝ =
      ∑ j : V, @ite ℝ (j ≠ i) (Classical.dec _)
        (chiIndicator D i j * α i j t * c i j t * (⟪y j (t - τ i j t), w⟫_ℝ - ⟪y i t, w⟫_ℝ)) 0 := by
  rw [alignmentRHS_def, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i <;> simp [hji, real_inner_smul_left, inner_sub_left]

private lemma inner_alignmentRHS_le_defect {V : Type*} {d : ℕ} [Fintype V] (D : Digraph V)
    {α c τ : V → V → ℝ → ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {i u : V} {s K M δ defect : ℝ}
    (hN : 2 ≤ Fintype.card V) (hK : 0 ≤ K) (w : EuclideanSpace ℝ (Fin d))
    (hs_le : ⟪y i s, w⟫_ℝ ≤ M) (hdef_bound : defect ≤ @ite ℝ (u ≠ i) (Classical.dec _)
      (chiIndicator D i u * α i u s * c i u s * δ) 0)
    (hdel : ∀ j : V, ⟪y j (s - τ i j s), w⟫_ℝ ≤ M) (hdel_u : ⟪y u (s - τ i u s), w⟫_ℝ ≤ M - δ)
    (hα : ∀ j : V, α i j s ∈ Set.Icc 0 1)
    (hc : ∀ j : V, 0 ≤ c i j s ∧ c i j s ≤ K / ((Fintype.card V : ℝ) - 1)) :
    ⟪alignmentRHS D α c τ y i s, w⟫_ℝ ≤ K * (M - ⟪y i s, w⟫_ℝ) - defect := by
  classical
  rw [inner_alignmentRHS D w]
  have hden := card_sub_one_pos hN; have hM : 0 ≤ M - ⟪y i s, w⟫_ℝ := by linarith
  have hterm : ∀ j : V, @ite ℝ (j ≠ i) (Classical.dec _)
      (chiIndicator D i j * α i j s * c i j s * (⟪y j (s - τ i j s), w⟫_ℝ - ⟪y i s, w⟫_ℝ)) 0 ≤
      @ite ℝ (j ≠ i) (Classical.dec _) (chiIndicator D i j) 0 *
        (K / ((Fintype.card V : ℝ) - 1) * (M - ⟪y i s, w⟫_ℝ)) -
      if j = u then defect else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; by_cases hju : j = u
      · subst hju; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hdef_bound ⊢; linarith
      · simp [hju]
    · have hcoef1 : 0 ≤ chiIndicator D i j * α i j s * c i j s :=
        mul_nonneg (mul_nonneg (chiIndicator_nonneg D i j) (hα j).1) (hc j).1
      have h2 : chiIndicator D i j * α i j s * c i j s ≤
          chiIndicator D i j * (K / ((Fintype.card V : ℝ) - 1)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul (hα j).2 (hc j).2 (hc j).1 zero_le_one).trans_eq (one_mul _))
          (chiIndicator_nonneg D i j)
      by_cases hju : j = u
      · subst hju; simp only [hji, ne_eq, not_false_eq_true, ↓reduceIte] at hdef_bound ⊢
        have h1 := mul_le_mul_of_nonneg_left (show ⟪y j (s - τ i j s), w⟫_ℝ - ⟪y i s, w⟫_ℝ ≤
          (M - ⟪y i s, w⟫_ℝ) - δ by linarith) hcoef1
        have h3 := mul_le_mul_of_nonneg_right h2 hM; linarith
      · simp only [hji, hju, ne_eq, not_false_eq_true, ↓reduceIte, sub_zero]
        exact (mul_le_mul_of_nonneg_left (show ⟪y j (s - τ i j s), w⟫_ℝ - ⟪y i s, w⟫_ℝ ≤
          M - ⟪y i s, w⟫_ℝ by linarith [hdel j]) hcoef1).trans
          ((mul_le_mul_of_nonneg_right h2 hM).trans_eq (mul_assoc _ _ _))
  have hsum : (∑ j : V, @ite ℝ (j ≠ i) (Classical.dec _) (chiIndicator D i j * α i j s * c i j s *
        (⟪y j (s - τ i j s), w⟫_ℝ - ⟪y i s, w⟫_ℝ)) 0) ≤
      (∑ j : V, @ite ℝ (j ≠ i) (Classical.dec _) (chiIndicator D i j) 0) *
        (K / ((Fintype.card V : ℝ) - 1) * (M - ⟪y i s, w⟫_ℝ)) - defect :=
    (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ u]; simp)
  have hbound := mul_le_mul_of_nonneg_right (sum_chiIndicator_ne_le_card_sub_one D i)
    (mul_nonneg (div_nonneg hK hden.le) hM)
  exact hsum.trans (sub_le_sub_right (hbound.trans_eq (by field_simp [hden.ne'])) defect)

private lemma integral_exp_neg_mul_sub {f : ℝ → ℝ} {a b K M coeff : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∫ s in a..b, Real.exp (-K * (b - s)) * (K * M - f s * coeff) =
      M * (1 - Real.exp (-K * (b - a))) - coeff * ∫ s in a..b, Real.exp (-K * (b - s)) * f s := by
  have hce : ContinuousOn (fun s ↦ Real.exp (-K * (b - s))) (Set.uIcc a b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hconst : ∫ s in a..b, Real.exp (-K * (b - s)) * (K * M) =
      M * (1 - Real.exp (-K * (b - a))) := by
    have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun t ↦ M * Real.exp (-K * (b - t)))
        (Real.exp (-K * (b - s)) * (K * M)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun t ↦ -K * (b - t)) K s := by
        simpa using ((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul (-K)
      convert h1.exp.const_mul M using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hce.mul continuousOn_const).intervalIntegrable]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; ring
  have h1 : ∫ s in a..b, Real.exp (-K * (b - s)) * (K * M - f s * coeff) =
      ∫ s in a..b, (Real.exp (-K * (b - s)) * (K * M) -
        Real.exp (-K * (b - s)) * (f s * coeff)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hsub : ∫ s in a..b, (Real.exp (-K * (b - s)) * (K * M) -
        Real.exp (-K * (b - s)) * (f s * coeff)) =
      (∫ s in a..b, Real.exp (-K * (b - s)) * (K * M)) -
        ∫ s in a..b, Real.exp (-K * (b - s)) * (f s * coeff) :=
    intervalIntegral.integral_sub (hce.mul continuousOn_const).intervalIntegrable
      ((hf.mul_const coeff).continuousOn_mul hce)
  have h2 : ∫ s in a..b, Real.exp (-K * (b - s)) * (f s * coeff) =
      coeff * ∫ s in a..b, Real.exp (-K * (b - s)) * f s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [h1, hsub, h2, hconst]

private lemma alignment_gronwall_const {V : Type*} {d : ℕ} [Fintype V] (D : Digraph V)
    {α c τ : V → V → ℝ → ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {t₀ b K A : ℝ} {i : V} (w : EuclideanSpace ℝ (Fin d))
    (hN : 2 ≤ Fintype.card V) (ht₀b : t₀ ≤ b) (hK : 0 ≤ K)
    (hy_ac : AbsolutelyContinuousOnInterval (y i) t₀ b)
    (hy_ode : ∀ᵐ t, t₀ < t → HasDerivAt (y i) (alignmentRHS D α c τ y i t) t)
    (hα : ∀ j : V, ∀ s ∈ Set.Ioc t₀ b, α i j s ∈ Set.Icc 0 1)
    (hc : ∀ j : V, ∀ s ∈ Set.Ioc t₀ b, 0 ≤ c i j s ∧ c i j s ≤ K / ((Fintype.card V : ℝ) - 1))
    (hself : ∀ᵐ s ∂volume.restrict (Set.Ioc t₀ b), ⟪y i s, w⟫_ℝ ≤ A)
    (hdel : ∀ᵐ s ∂volume.restrict (Set.Ioc t₀ b), ∀ j : V, ⟪y j (s - τ i j s), w⟫_ℝ ≤ A) :
    ⟪y i b, w⟫_ℝ ≤ Real.exp (-K * (b - t₀)) * ⟪y i t₀, w⟫_ℝ +
      A * (1 - Real.exp (-K * (b - t₀))) := by
  have hgr := exp_gronwall_le_of_ac (rhs := fun _ ↦ K * A) (c := K) ht₀b (ac_inner_const hy_ac w)
    intervalIntegrable_const
    (by filter_upwards [hy_ode] with s hs hmem; exact hasDerivAt_inner_const (hs hmem.1))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc, hself, hdel] with s hs hsi hdj
        have hle := inner_alignmentRHS_le_defect D (u := i) (δ := 0) (defect := 0) hN hK w
          hsi (by simp) hdj (by simpa using hdj i) (fun j ↦ hα j s hs) (fun j ↦ hc j s hs)
        linarith)
  have hint0 : ∫ s in t₀..b, Real.exp (-K * (b - s)) * (K * A) =
      A * (1 - Real.exp (-K * (b - t₀))) := by
    simpa only [zero_mul, sub_zero] using integral_exp_neg_mul_sub (f := fun _ ↦ (0 : ℝ))
      (a := t₀) (b := b) (K := K) (M := A) (coeff := 0) intervalIntegrable_const
  rwa [hint0] at hgr

/-- **Uniform upper inner-product barrier**: along any continuous/AC solution of the delayed
alignment ODE with `0 ≤ cᵢⱼ(t) ≤ K / (N - 1)` for `t ≥ t₀`, every inner product `⟪yᵢ(t), w⟫`
for `t ≥ t₀ - τMax` stays bounded above by `agentInnerMax y w (t₀ - τMax) t₀`. -/
theorem alignment_barrier_upper {V : Type*} {d : ℕ} [Fintype V] {D : Digraph V}
    {α c τ : V → V → ℝ → ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {t₀ τMax K : ℝ}
    (hN : 2 ≤ Fintype.card V) (ht₀ : 0 ≤ t₀) (hτMax : 0 ≤ τMax)
    (hy_cont : ∀ i : V, ContinuousOn (y i) (Set.Ici (t₀ - τMax)))
    (hy_ac : ∀ i : V, ∀ b : ℝ, t₀ ≤ b → AbsolutelyContinuousOnInterval (y i) t₀ b)
    (hy_ode : ∀ i : V, ∀ᵐ t, t₀ < t → HasDerivAt (y i) (alignmentRHS D α c τ y i t) t)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hc : ∀ i j : V, ∀ t : ℝ, t₀ ≤ t → 0 ≤ c i j t ∧ c i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (w : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℝ, t₀ - τMax ≤ t → ∀ i : V, ⟪y i t, w⟫_ℝ ≤ agentInnerMax y w (t₀ - τMax) t₀ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hy_icc : ∀ i : V, ContinuousOn (y i) (Set.Icc (t₀ - τMax) t₀) :=
    fun i ↦ (hy_cont i).mono Set.Icc_subset_Ici_self
  let M : ℝ := agentInnerMax y w (t₀ - τMax) t₀
  have hK : 0 ≤ K := by
    have hc0 := hc (Classical.arbitrary V) (Classical.arbitrary V) t₀ le_rfl
    exact (div_nonneg_iff.mp (hc0.1.trans hc0.2)).elim (·.1)
      fun h ↦ False.elim (not_lt.mpr h.2 (card_sub_one_pos hN))
  have h_eps : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, t₀ ≤ t → ∀ i : V, ⟪y i t, w⟫_ℝ < M + ε := by
    intro ε hε; by_contra hbad; push Not at hbad
    let Bad : Set ℝ := {t ∈ Set.Ici t₀ | ∃ i : V, M + ε ≤ ⟪y i t, w⟫_ℝ}
    have hBad_closed : IsClosed Bad := by
      rw [show Bad = ⋃ i : V, Set.Ici t₀ ∩ (fun t ↦ ⟪y i t, w⟫_ℝ) ⁻¹' Set.Ici (M + ε) by
        ext t; simp [Bad]]
      exact isClosed_iUnion_of_finite fun i ↦ (cont_inner_c ((hy_cont i).mono
        (Set.Ici_subset_Ici.mpr (by linarith))) w).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_Ici
    let S : ℝ := sInf Bad
    have hS_mem : S ∈ Bad := hBad_closed.csInf_mem (let ⟨t, ht, i, hi⟩ := hbad; ⟨t, ht, i, hi⟩)
      ⟨t₀, fun _ hx ↦ hx.1⟩
    obtain ⟨i, hiS⟩ := hS_mem.2
    have h_lt_before : ∀ j : V, ∀ s ∈ Set.Ico (t₀ - τMax) S, ⟪y j s, w⟫_ℝ < M + ε := by
      intro j s hs; by_cases hst₀ : s ≤ t₀
      · linarith [le_agentInnerMax hy_icc w j ⟨hs.1, hst₀⟩]
      · by_contra hge; push Not at hge
        exact (notMem_of_lt_csInf hs.2 ⟨t₀, fun _ hx ↦ hx.1⟩) ⟨le_of_not_ge hst₀, j, hge⟩
    have hnotS : ∀ᵐ s : ℝ, s ≠ S := by rw [ae_iff]; simp
    have hgr := alignment_gronwall_const D w hN hS_mem.1 hK (hy_ac i S hS_mem.1) (hy_ode i)
      (fun j s hs ↦ hα i j s (ht₀.trans hs.1.le)) (fun j s hs ↦ hc i j s hs.1.le)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hnotS] with s hs hsne
          exact (h_lt_before i s ⟨by linarith [hs.1], lt_of_le_of_ne hs.2 hsne⟩).le)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hnotS] with s hs hsne j
        have hs0 := ht₀.trans hs.1.le
        exact (h_lt_before j _ ⟨by linarith [hs.1, (hτ i j s hs0).2],
          by linarith [lt_of_le_of_ne hs.2 hsne, (hτ i j s hs0).1]⟩).le)
    have hgt₀ := le_agentInnerMax hy_icc w i (Set.right_mem_Icc.mpr (by linarith))
    exact absurd (show ⟪y i S, w⟫_ℝ < M + ε by have hexp := Real.exp_pos (-K * (S - t₀)); nlinarith)
      (not_lt_of_ge hiS)
  intro t ht i; by_cases hle : t ≤ t₀
  · exact le_agentInnerMax hy_icc w i ⟨ht, hle⟩
  · exact le_of_forall_pos_le_add fun ε hε ↦ (h_eps ε hε t (le_of_not_ge hle) i).le

/-- **Uniform lower inner-product barrier**: along any continuous/AC solution of the delayed
alignment ODE with `0 ≤ cᵢⱼ(t) ≤ K / (N - 1)` for `t ≥ t₀`, every inner product `⟪yᵢ(t), w⟫`
for `t ≥ t₀ - τMax` stays bounded below by `agentInnerMin y w (t₀ - τMax) t₀`. -/
theorem alignment_barrier_lower {V : Type*} {d : ℕ} [Fintype V] {D : Digraph V}
    {α c τ : V → V → ℝ → ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {t₀ τMax K : ℝ}
    (hN : 2 ≤ Fintype.card V) (ht₀ : 0 ≤ t₀) (hτMax : 0 ≤ τMax)
    (hy_cont : ∀ i : V, ContinuousOn (y i) (Set.Ici (t₀ - τMax)))
    (hy_ac : ∀ i : V, ∀ b : ℝ, t₀ ≤ b → AbsolutelyContinuousOnInterval (y i) t₀ b)
    (hy_ode : ∀ i : V, ∀ᵐ t, t₀ < t → HasDerivAt (y i) (alignmentRHS D α c τ y i t) t)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hc : ∀ i j : V, ∀ t : ℝ, t₀ ≤ t → 0 ≤ c i j t ∧ c i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (w : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℝ, t₀ - τMax ≤ t → ∀ i : V, agentInnerMin y w (t₀ - τMax) t₀ ≤ ⟪y i t, w⟫_ℝ :=
  fun t ht i ↦ by
  have hup := alignment_barrier_upper hN ht₀ hτMax hy_cont hy_ac hy_ode hα hτ hc (-w) t ht i
  rw [inner_neg_right, agentInnerMax_neg] at hup; linarith

private lemma alignment_path_step {V : Type*} {d : ℕ} [Fintype V] {D : Digraph V}
    {α c τ : V → V → ℝ → ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {t₀ T τMax αTilde c₀ K M mTilde : ℝ} {k : ℕ} {u v : V}
    (w : EuclideanSpace ℝ (Fin d))
    (hN : 2 ≤ Fintype.card V) (ht₀ : 0 ≤ t₀) (hc₀ : 0 < c₀) (hcK : c₀ ≤ K)
    (hvu : D.Adj v u) (huv : u ≠ v) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hc_win : ∀ i j : V, ∀ t ∈ Set.Icc t₀ (t₀ + timePeriod D T τMax),
      c₀ / ((Fintype.card V : ℝ) - 1) ≤ c i j t ∧ c i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hy_ac : ∀ i : V, ∀ b : ℝ, t₀ ≤ b → AbsolutelyContinuousOnInterval (y i) t₀ b)
    (hy_ode : ∀ i : V, ∀ᵐ t, t₀ < t → HasDerivAt (y i) (alignmentRHS D α c τ y i t) t)
    (hmM : mTilde ≤ M) (hbar : ∀ t : ℝ, t₀ - τMax ≤ t → ∀ i : V, ⟪y i t, w⟫_ℝ ≤ M)
    (h_ih : ∀ t ∈ Set.Icc (t₀ + (k : ℝ) * (T + τMax)) (t₀ + timePeriod D T τMax),
      ⟪y u t, w⟫_ℝ ≤
        M - stepShrinkage (Fintype.card V) K c₀ T τMax αTilde D.diam k * (M - mTilde)) :
    ∀ t ∈ Set.Icc (t₀ + ((k + 1 : ℕ) : ℝ) * (T + τMax)) (t₀ + timePeriod D T τMax),
      ⟪y v t, w⟫_ℝ ≤ M -
        stepShrinkage (Fintype.card V) K c₀ T τMax αTilde D.diam (k + 1) * (M - mTilde) := by
  intro t ht
  let ak := t₀ + (k : ℝ) * (T + τMax) + τMax
  let Sk := stepShrinkage (Fintype.card V) K c₀ T τMax αTilde D.diam k
  have hK := hc₀.trans_le hcK
  have hSk_nn : 0 ≤ Sk := stepShrinkage_nonneg hN K hc₀.le hPE.2.1.le D.diam k
  have hτ0 : 0 ≤ τMax := (hτ v u 0 le_rfl).1.trans (hτ v u 0 le_rfl).2
  have ht₀_ak : t₀ ≤ ak :=
    by have : 0 ≤ (k : ℝ) * (T + τMax) := mul_nonneg (Nat.cast_nonneg k) (by linarith [hPE.1])
       linarith
  have hak_T : ak + T = t₀ + ((k + 1 : ℕ) : ℝ) * (T + τMax) := by
    rw [Nat.cast_add, Nat.cast_one]; dsimp only [ak]; ring
  have hak_t : ak ≤ t := by have h1 := ht.1; rw [← hak_T] at h1; linarith [hPE.1]
  have hak_nn := ht₀.trans ht₀_ak; have ht_nn := hak_nn.trans hak_t
  let coeff : ℝ := c₀ / ((Fintype.card V : ℝ) - 1) * Sk * (M - mTilde)
  have hden := card_sub_one_pos hN
  have hcoeff_nn : 0 ≤ coeff :=
    mul_nonneg (mul_nonneg (div_nonneg hc₀.le hden.le) hSk_nn) (by linarith)
  have hint_α := intervalIntegrable_of_unit_bounded hα_meas hα_bdd v u hak_nn ht_nn
  have hgr := exp_gronwall_le_of_ac (rhs := fun s ↦ K * M - α v u s * coeff) (c := K) hak_t
    (ac_inner_const ((hy_ac v t (ht₀_ak.trans hak_t)).mono (by
      rw [Set.uIcc_of_le hak_t, Set.uIcc_of_le (ht₀_ak.trans hak_t)]
      exact Set.Icc_subset_Icc_left ht₀_ak)) w)
    (intervalIntegrable_const.sub (hint_α.mul_const coeff))
    (by filter_upwards [hy_ode v] with s hs hmem
        exact hasDerivAt_inner_const (hs (ht₀_ak.trans_lt hmem.1)))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs_win : s ∈ Set.Icc t₀ (t₀ + timePeriod D T τMax) :=
          ⟨ht₀_ak.trans hs.1.le, hs.2.trans ht.2⟩
        have hs0 := ht₀.trans hs_win.1
        have hdef_b : α v u s * coeff ≤ @ite ℝ (u ≠ v) (Classical.dec _)
            (chiIndicator D v u * α v u s * c v u s * (Sk * (M - mTilde))) 0 := by
          simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, chiIndicator_of_adj hvu, one_mul]
          rw [show α v u s * coeff = (α v u s * (c₀ / ((Fintype.card V : ℝ) - 1))) *
              (Sk * (M - mTilde)) by dsimp only [coeff]; ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hc_win v u s hs_win).1 (hα_bdd v u s hs0).1)
            (mul_nonneg hSk_nn (by linarith))
        have hle := inner_alignmentRHS_le_defect D (u := u) hN hK.le w
          (hbar s (by linarith [hs_win.1]) v) hdef_b
          (fun j ↦ hbar _ (by linarith [hs_win.1, (hτ v j s hs0).2]) j)
          (h_ih _ ⟨by dsimp only [ak] at hs; linarith [hs.1, (hτ v u s hs0).2],
            by linarith [hs_win.2, (hτ v u s hs0).1]⟩)
          (fun j ↦ hα_bdd v j s hs0)
          (fun j ↦ ⟨(div_nonneg hc₀.le hden.le).trans (hc_win v j s hs_win).1,
            (hc_win v j s hs_win).2⟩)
        linarith)
  rw [integral_exp_neg_mul_sub hint_α] at hgr
  have h_alpha_int : Real.exp (-K * (((D.diam : ℝ) - k) * (T + τMax))) * αTilde ≤
      ∫ s in ak..t, Real.exp (-K * (t - s)) * α v u s := by
    have h1 : ∫ s in ak..t, Real.exp (-K * (((D.diam : ℝ) - k) * (T + τMax))) * α v u s ≤
        ∫ s in ak..t, Real.exp (-K * (t - s)) * α v u s := by
      refine intervalIntegral.integral_mono_on hak_t (hint_α.const_mul _)
        (hint_α.continuousOn_mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn) fun s hs ↦ ?_
      have ht_le : t ≤ t₀ + ((D.diam : ℝ) * (T + τMax) + τMax) := by
        simpa only [timePeriod_def] using ht.2
      have hts : t - s ≤ ((D.diam : ℝ) - k) * (T + τMax) := by
        dsimp only [ak] at hs; linarith [hs.1]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
        (hα_bdd v u s (hak_nn.trans hs.1)).1
    have hakT_nn : 0 ≤ ak + T := by linarith [hPE.1]
    have h2 : αTilde ≤ ∫ s in ak..t, α v u s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_unit_bounded hα_meas hα_bdd v u hak_nn hakT_nn)
        (intervalIntegrable_of_unit_bounded hα_meas hα_bdd v u hakT_nn ht_nn)]
      have htail : 0 ≤ ∫ s in (ak + T)..t, α v u s := intervalIntegral.integral_nonneg
        (hak_T ▸ ht.1) fun s hs ↦ (hα_bdd v u s (hakT_nn.trans hs.1)).1
      linarith [hPE.2.2 hvu ak hak_nn]
    rw [intervalIntegral.integral_const_mul] at h1
    exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h1
  have hfinal_prod := (show stepShrinkage (Fintype.card V) K c₀ T τMax αTilde D.diam (k + 1) *
      (M - mTilde) = coeff * (Real.exp (-K * (((D.diam : ℝ) - k) * (T + τMax))) * αTilde) by
    rw [← stepShrinkage_succ]; dsimp only [coeff, Sk]; ring).trans_le
    (mul_le_mul_of_nonneg_left h_alpha_int hcoeff_nn)
  have hga := hbar ak (by linarith [ht₀_ak]) v
  have hexp_nn := (Real.exp_pos (-K * (t - ak))).le; nlinarith

/-- **Uniform upper path-contraction estimate**: along any continuous/AC solution of the delayed
alignment ODE with `c₀ / (N - 1) ≤ cᵢⱼ(t) ≤ K / (N - 1)` on `[t₀, t₀ + L]` and
`L = timePeriod D T τMax`, for all `t ∈ [t₀ + L - τMax, t₀ + L]` and all `i : V`,
`⟪yᵢ(t), w⟫ ≤ M - Γ * (M - m̃)` where `Γ = stepShrinkage N K c₀ T τMax αTilde D.diam D.diam`. -/
theorem alignment_path_contraction_upper {V : Type*} {d : ℕ} [Fintype V] {D : Digraph V}
    {α c τ : V → V → ℝ → ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {t₀ T τMax αTilde c₀ K : ℝ}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (ht₀ : 0 ≤ t₀) (hτMax : 0 < τMax) (hc₀ : 0 < c₀) (hcK : c₀ ≤ K)
    (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hc_win : ∀ i j : V, ∀ t ∈ Set.Icc t₀ (t₀ + timePeriod D T τMax),
      c₀ / ((Fintype.card V : ℝ) - 1) ≤ c i j t ∧ c i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hc_ge : ∀ i j : V, ∀ t : ℝ, t₀ ≤ t → 0 ≤ c i j t ∧ c i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hy_cont : ∀ i : V, ContinuousOn (y i) (Set.Ici (t₀ - τMax)))
    (hy_ac : ∀ i : V, ∀ b : ℝ, t₀ ≤ b → AbsolutelyContinuousOnInterval (y i) t₀ b)
    (hy_ode : ∀ i : V, ∀ᵐ t, t₀ < t → HasDerivAt (y i) (alignmentRHS D α c τ y i t) t)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∀ t ∈ Set.Icc (t₀ + timePeriod D T τMax - τMax) (t₀ + timePeriod D T τMax), ∀ i : V,
      ⟪y i t, w⟫_ℝ ≤ agentInnerMax y w (t₀ - τMax) t₀ -
        stepShrinkage (Fintype.card V) K c₀ T τMax αTilde D.diam D.diam *
          (agentInnerMax y w (t₀ - τMax) t₀ - agentInnerMinAt y w t₀) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let L := timePeriod D T τMax; let M := agentInnerMax y w (t₀ - τMax) t₀
  let mTilde := agentInnerMinAt y w t₀
  have hK := hc₀.trans_le hcK; have hαT := hPE.le_duration hN hD hα_meas hα_bdd
  have hmM : mTilde ≤ M := (agentInnerMinAt_le y w t₀ (Classical.arbitrary V)).trans
    (le_agentInnerMax (fun i ↦ (hy_cont i).mono Set.Icc_subset_Ici_self) w
      (Classical.arbitrary V) (Set.right_mem_Icc.mpr (by linarith)))
  have hbar := alignment_barrier_upper hN ht₀ hτMax.le hy_cont hy_ac hy_ode hα_bdd hτ hc_ge w
  obtain ⟨i₀, hi₀⟩ := exists_eq_agentInnerMinAt y w t₀
  have hbase : ∀ t ∈ Set.Icc t₀ (t₀ + L), ⟪y i₀ t, w⟫_ℝ ≤
      M - stepShrinkage (Fintype.card V) K c₀ T τMax αTilde D.diam 0 * (M - mTilde) := fun t ht ↦ by
    rw [stepShrinkage_zero,
      show (D.diam : ℝ) * (T + τMax) + τMax = L from (timePeriod_def D T τMax).symm]
    have hgr := alignment_gronwall_const D w hN ht.1 hK.le (hy_ac i₀ t ht.1) (hy_ode i₀)
      (fun j s hs ↦ hα_bdd i₀ j s (ht₀.trans hs.1.le)) (fun j s hs ↦ hc_ge i₀ j s hs.1.le)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hbar s (by linarith [hs.1]) i₀)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs j
          exact hbar _ (by linarith [hs.1, (hτ i₀ j s (ht₀.trans hs.1.le)).2]) j)
    have hexp_le := Real.exp_le_exp.mpr (show -K * L ≤ -K * (t - t₀) by nlinarith [ht.2])
    rw [hi₀] at hgr; nlinarith
  intro t ht i
  obtain ⟨l, hhead, hlast, _, hchain, hlen⟩ := exists_reverse_chain_le_diam hD i₀ i
  have hl_ne : l ≠ [] := fun hnil ↦ by simp [hnil] at hhead
  have hstep_chain : ∀ k : ℕ, (hk : k < l.length) →
      ∀ s ∈ Set.Icc (t₀ + (k : ℝ) * (T + τMax)) (t₀ + L), ⟪y l[k] s, w⟫_ℝ ≤
        M - stepShrinkage (Fintype.card V) K c₀ T τMax αTilde D.diam k * (M - mTilde) := fun k ↦ by
    induction k with
    | zero =>
      intro hk s hs; have hl0 : l[0] = i₀ := by
        rcases List.exists_cons_of_ne_nil hl_ne with ⟨x, xs, hxs⟩
        subst hxs; exact Option.some.inj hhead
      rw [hl0]; simp only [Nat.cast_zero, zero_mul, add_zero] at hs; exact hbase s hs
    | succ k ih =>
      intro hk; have hadj : D.Adj l[k + 1] l[k] := (List.isChain_iff_getElem.mp hchain) k hk
      exact alignment_path_step w hN ht₀ hc₀ hcK hadj (hL.ne_of_adj hadj).symm hPE
        hα_meas hα_bdd hτ hc_win hy_ac hy_ode hmM hbar (ih (Nat.lt_of_succ_lt hk))
  let r : ℕ := l.length - 1
  have hr_lt : r < l.length := Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one
  have hlr : l[r] = i :=
    Option.some.inj ((by rw [List.getLast?_eq_getElem?]; simp [r, hr_lt] :
      l.getLast? = some l[r]).symm.trans hlast)
  have hr_diam : r ≤ D.diam := by omega
  have ht_mem : t ∈ Set.Icc (t₀ + (r : ℝ) * (T + τMax)) (t₀ + L) := ⟨(show t₀ +
    (r : ℝ) * (T + τMax) ≤ t₀ + L - τMax by
      have : (r : ℝ) ≤ D.diam := by exact_mod_cast hr_diam
      dsimp only [L]; rw [timePeriod_def]; nlinarith [hPE.1]).trans ht.1, ht.2⟩
  have hbound_r := hstep_chain r hr_lt t ht_mem; rw [hlr] at hbound_r
  have hshr := stepShrinkage_gamma_le hN hr_diam hc₀ hcK hPE.2.1 hαT hτMax
  nlinarith

/-- **Uniform lower path-contraction estimate**: along any continuous/AC solution of the delayed
alignment ODE with `c₀ / (N - 1) ≤ cᵢⱼ(t) ≤ K / (N - 1)` on `[t₀, t₀ + L]` and
`L = timePeriod D T τMax`, for all `t ∈ [t₀ + L - τMax, t₀ + L]` and all `i : V`,
`m + Γ * (M̃ - m) ≤ ⟪yᵢ(t), w⟫` where `Γ = stepShrinkage N K c₀ T τMax αTilde D.diam D.diam`. -/
theorem alignment_path_contraction_lower {V : Type*} {d : ℕ} [Fintype V] {D : Digraph V}
    {α c τ : V → V → ℝ → ℝ} {y : V → ℝ → EuclideanSpace ℝ (Fin d)}
    {t₀ T τMax αTilde c₀ K : ℝ}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (ht₀ : 0 ≤ t₀) (hτMax : 0 < τMax) (hc₀ : 0 < c₀) (hcK : c₀ ≤ K)
    (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hc_win : ∀ i j : V, ∀ t ∈ Set.Icc t₀ (t₀ + timePeriod D T τMax),
      c₀ / ((Fintype.card V : ℝ) - 1) ≤ c i j t ∧ c i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hc_ge : ∀ i j : V, ∀ t : ℝ, t₀ ≤ t → 0 ≤ c i j t ∧ c i j t ≤ K / ((Fintype.card V : ℝ) - 1))
    (hy_cont : ∀ i : V, ContinuousOn (y i) (Set.Ici (t₀ - τMax)))
    (hy_ac : ∀ i : V, ∀ b : ℝ, t₀ ≤ b → AbsolutelyContinuousOnInterval (y i) t₀ b)
    (hy_ode : ∀ i : V, ∀ᵐ t, t₀ < t → HasDerivAt (y i) (alignmentRHS D α c τ y i t) t)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∀ t ∈ Set.Icc (t₀ + timePeriod D T τMax - τMax) (t₀ + timePeriod D T τMax), ∀ i : V,
      agentInnerMin y w (t₀ - τMax) t₀ +
        stepShrinkage (Fintype.card V) K c₀ T τMax αTilde D.diam D.diam *
          (agentInnerMaxAt y w t₀ - agentInnerMin y w (t₀ - τMax) t₀) ≤ ⟪y i t, w⟫_ℝ := by
  intro t ht i
  have hup := alignment_path_contraction_upper hN hL hD ht₀ hτMax hc₀ hcK hPE hα_meas hα_bdd
    hτ hc_win hc_ge hy_cont hy_ac hy_ode (-w) t ht i
  rw [inner_neg_right, agentInnerMax_neg, agentInnerMinAt_neg] at hup; linarith

end AlignmentEngine

end CuckerSmaleNonUniversal
