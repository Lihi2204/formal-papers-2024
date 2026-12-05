module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Genis Mendoza, Pablo R.
   Baldivieso-Monasterios, Dario Bauso, George Konstantopoulos, "A Coalitional Game for
   Demand-Side Management in a Low-Voltage Resistive Micro-Grid with Multiple Electricity
   Retailers", arXiv:2407.10144v1, https://arxiv.org/abs/2407.10144. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10144.PermConvexCore
public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Risk Sharing and Reduction of Statistical Dispersion (`arXiv:2407.10144` Section IV)

This module formalizes Section IV of Genis Mendoza, Baldivieso-Monasterios, Bauso, and
Konstantopoulos (`arXiv:2407.10144v1`) under standard Lean axioms:

* **Stochastic coalition quantities (`root.tex:543-566`)**: aggregate coalition demand
  `coalitionDemand`, instantaneous demand CDF `demandCDF`, vector demand CDF `jointDemandCDF`,
  time-averaged CDF `timeAvgCDF`, lifted Shapley subsidies `coalitionSubsidy`, total coalition
  consumer profit `coalitionConsumerProfit`, and expected coalition profit
  `expectedCoalitionProfit`.
* **Proposition 1 (`p4eq:almoststonchs`, `root.tex:568-577`)**: pointwise, almost-sure,
  and expectation-form profit dominance of coalition membership over standalone `{r, b}`
  participation (`proposition1_coalitionProfit_le`, `proposition1_coalitionProfit_ae`,
  `expectedCoalitionProfit_ge_sum_standalone`), together with general monotone-subsidy, literal
  pair-subsidy, and full-network partition variants (`proposition1_coalitionProfit_ae_of_le`,
  `proposition1_coalitionProfit_pair_ae`, `proposition1_networkCoalitionProfit_ae`).
* **CVaR deviation and dispersion reduction (`root.tex:579`)**: the lower-tail CVaR shortfall
  deviation `cvarDeviation` written via the Rockafellar–Uryasev reflection identity
  `E[X] - E[X | X ≤ F_X^{-1}(q)] = E[X] + CVaR_{1-q}(-X)` (proved equal to the conditional
  expectation form at `cvarDeviation_eq_sub_condExp_of_measure_eq`), nonnegativity, subadditivity,
  nonnegativity of `coalitionDispersionReduction` (`Δ_{S_r} ≥ 0`), and a strict dispersion
  reduction witness on `Fin 2`.

## Main declarations

* `Papers.arxiv_2407_10144.coalitionDemand`, `Papers.arxiv_2407_10144.demandCDF`,
  `Papers.arxiv_2407_10144.jointDemandCDF`, `Papers.arxiv_2407_10144.timeAvgCDF`.
* `Papers.arxiv_2407_10144.coalitionSubsidy`,
  `Papers.arxiv_2407_10144.coalitionConsumerProfit`,
  `Papers.arxiv_2407_10144.expectedCoalitionProfit`.
* `Papers.arxiv_2407_10144.proposition1_coalitionProfit_le`,
  `Papers.arxiv_2407_10144.proposition1_coalitionProfit_ae`,
  `Papers.arxiv_2407_10144.expectedCoalitionProfit_ge_sum_standalone`,
  `Papers.arxiv_2407_10144.proposition1_coalitionProfit_ae_of_le`,
  `Papers.arxiv_2407_10144.proposition1_coalitionProfit_pair_ae`.
* `Papers.arxiv_2407_10144.cvarDeviation`,
  `Papers.arxiv_2407_10144.coalitionDispersionReduction`,
  `Papers.arxiv_2407_10144.cvarDeviation_eq_sub_condExp_of_measure_eq`,
  `Papers.arxiv_2407_10144.cvarDeviation_nonneg`,
  `Papers.arxiv_2407_10144.coalitionDispersionReduction_nonneg`,
  `Papers.arxiv_2407_10144.exists_strict_coalitionDispersionReduction_fin2`.

## Source correspondence

* `root.tex`: Section IV (`p4sec:stats`, lines 537–580),
  Equations (`p4eq:prob`, `p4eq:integral`, `p4eq:expected`), Proposition 1 (`p4eq:almoststonchs`),
  and CVaR dispersion reduction `Δ_{S_r} ≥ 0` (`root.tex:579`).
-/

public section

open Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2407_10144

section StochasticDemandAndProfits

variable {N Ω : Type*}

/-- Aggregate coalition power demand `P^d_{S_r}(ω) = ∑ b ∈ B_r, P^d_b(ω)` for consumer set `B_r`
(`root.tex:550`). -/
def coalitionDemand (B_r : Finset N) (P_d : N → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ b ∈ B_r, P_d b ω

lemma coalitionDemand_def (B_r : Finset N) (P_d : N → Ω → ℝ) :
    coalitionDemand B_r P_d = fun ω ↦ ∑ b ∈ B_r, P_d b ω := by rfl

@[simp]
lemma coalitionDemand_apply (B_r : Finset N) (P_d : N → Ω → ℝ) (ω : Ω) :
    coalitionDemand B_r P_d ω = ∑ b ∈ B_r, P_d b ω := by rfl

/-- If each individual demand `P_d b ω` lies in `[P_min b, P_max b]`, then `coalitionDemand`
lies in `[∑ P_min, ∑ P_max]` (`root.tex:550`). -/
theorem coalitionDemand_mem_Icc {B_r : Finset N} {P_d : N → Ω → ℝ} {P_min P_max : N → ℝ} {ω : Ω}
    (hmem : ∀ b ∈ B_r, P_d b ω ∈ Set.Icc (P_min b) (P_max b)) :
    coalitionDemand B_r P_d ω ∈ Set.Icc (∑ b ∈ B_r, P_min b) (∑ b ∈ B_r, P_max b) :=
  ⟨Finset.sum_le_sum fun b hb ↦ (hmem b hb).1, Finset.sum_le_sum fun b hb ↦ (hmem b hb).2⟩

/-- Instantaneous cumulative distribution function `Φ(q; t) = ℙ{X(t) ≤ q}` of a stochastic
process `X : ℝ → Ω → ℝ` (`p4eq:prob`, `root.tex:546`). -/
noncomputable def demandCDF [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ)
    (q t : ℝ) : ℝ :=
  P.real {ω | X t ω ≤ q}

lemma demandCDF_def [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ) (q : ℝ) :
    demandCDF P X q = fun t ↦ P.real {ω | X t ω ≤ q} := by rfl

@[simp]
lemma demandCDF_apply [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ) (q t : ℝ) :
    demandCDF P X q t = P.real {ω | X t ω ≤ q} := by rfl

/-- Nonnegativity of `demandCDF`. -/
theorem demandCDF_nonneg [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ) (q t : ℝ) :
    0 ≤ demandCDF P X q t :=
  measureReal_nonneg

/-- Upper bound `demandCDF ≤ 1` on a probability space. -/
theorem demandCDF_le_one [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ) (q t : ℝ) : demandCDF P X q t ≤ 1 :=
  measureReal_le_one

/-- Monotonicity of `demandCDF` in the threshold `q`. -/
theorem demandCDF_mono [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ → Ω → ℝ) (t : ℝ) : Monotone (fun q ↦ demandCDF P X q t) := by
  intro q₁ q₂ hq
  exact measureReal_mono (fun _ hω ↦ le_trans hω hq)

/-- Joint cumulative distribution function `Φ(Q^d; t) = ℙ{P^d(t) ≤ Q^d}` of the consumer
demand vector process `P_d : N → ℝ → Ω → ℝ` (`p4eq:prob`, `root.tex:546`). -/
noncomputable def jointDemandCDF [MeasurableSpace Ω] (P : Measure Ω) (B : Finset N)
    (P_d : N → ℝ → Ω → ℝ) (Q_d : N → ℝ) (t : ℝ) : ℝ :=
  P.real {ω | ∀ b ∈ B, P_d b t ω ≤ Q_d b}

lemma jointDemandCDF_def [MeasurableSpace Ω] (P : Measure Ω) (B : Finset N)
    (P_d : N → ℝ → Ω → ℝ) (Q_d : N → ℝ) :
    jointDemandCDF P B P_d Q_d = fun t ↦ P.real {ω | ∀ b ∈ B, P_d b t ω ≤ Q_d b} := by rfl

@[simp]
lemma jointDemandCDF_apply [MeasurableSpace Ω] (P : Measure Ω) (B : Finset N)
    (P_d : N → ℝ → Ω → ℝ) (Q_d : N → ℝ) (t : ℝ) :
    jointDemandCDF P B P_d Q_d t = P.real {ω | ∀ b ∈ B, P_d b t ω ≤ Q_d b} := by rfl

/-- Nonnegativity of `jointDemandCDF`. -/
theorem jointDemandCDF_nonneg [MeasurableSpace Ω] (P : Measure Ω) (B : Finset N)
    (P_d : N → ℝ → Ω → ℝ) (Q_d : N → ℝ) (t : ℝ) :
    0 ≤ jointDemandCDF P B P_d Q_d t :=
  measureReal_nonneg

/-- Upper bound `jointDemandCDF ≤ 1` on a probability space. -/
theorem jointDemandCDF_le_one [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Finset N) (P_d : N → ℝ → Ω → ℝ) (Q_d : N → ℝ) (t : ℝ) :
    jointDemandCDF P B P_d Q_d t ≤ 1 :=
  measureReal_le_one

/-- Monotonicity of `jointDemandCDF` in the threshold vector `Q_d`. -/
theorem jointDemandCDF_mono [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (B : Finset N) (P_d : N → ℝ → Ω → ℝ) (t : ℝ) :
    Monotone (fun Q_d ↦ jointDemandCDF P B P_d Q_d t) := fun _ _ hQ ↦
  measureReal_mono fun _ hω b hb ↦ le_trans (hω b hb) (hQ b)

/-- Time-averaged cumulative distribution function `F(q) = (t_f - t_0)⁻¹ ∫_{t_0}^{t_f} Φ(q, t) dt`
(`p4eq:integral`, `root.tex:553`). -/
noncomputable def timeAvgCDF (Φ : ℝ → ℝ → ℝ) (t₀ tf q : ℝ) : ℝ :=
  (tf - t₀)⁻¹ * ∫ t in Set.Ioc t₀ tf, Φ q t

lemma timeAvgCDF_def (Φ : ℝ → ℝ → ℝ) (t₀ tf : ℝ) :
    timeAvgCDF Φ t₀ tf = fun q ↦ (tf - t₀)⁻¹ * ∫ t in Set.Ioc t₀ tf, Φ q t := by rfl

@[simp]
lemma timeAvgCDF_apply (Φ : ℝ → ℝ → ℝ) (t₀ tf q : ℝ) :
    timeAvgCDF Φ t₀ tf q = (tf - t₀)⁻¹ * ∫ t in Set.Ioc t₀ tf, Φ q t := by rfl

/-- Nonnegativity of `timeAvgCDF` when `t₀ ≤ tf` and `Φ q` is nonnegative on `Set.Ioc t₀ tf`. -/
theorem timeAvgCDF_nonneg {Φ : ℝ → ℝ → ℝ} {t₀ tf q : ℝ} (ht : t₀ ≤ tf)
    (hΦ : ∀ t ∈ Set.Ioc t₀ tf, 0 ≤ Φ q t) :
    0 ≤ timeAvgCDF Φ t₀ tf q := by
  rw [timeAvgCDF_apply]
  refine mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht)) ?_
  exact setIntegral_nonneg measurableSet_Ioc hΦ

/-- Upper bound `timeAvgCDF ≤ 1` when `t₀ < tf` and `Φ q ≤ 1` on `Set.Ioc t₀ tf`. -/
theorem timeAvgCDF_le_one {Φ : ℝ → ℝ → ℝ} {t₀ tf q : ℝ} (ht : t₀ < tf)
    (hΦ : ∀ t ∈ Set.Ioc t₀ tf, Φ q t ≤ 1) :
    timeAvgCDF Φ t₀ tf q ≤ 1 := by
  rw [timeAvgCDF_apply]
  by_cases hint : IntegrableOn (Φ q) (Set.Ioc t₀ tf)
  · have hle : ∫ t in Set.Ioc t₀ tf, Φ q t ≤ ∫ _ in Set.Ioc t₀ tf, (1 : ℝ) :=
      setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc hΦ
    have hconst : ∫ _ in Set.Ioc t₀ tf, (1 : ℝ) = tf - t₀ := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_pos.mpr ht).le, smul_eq_mul, mul_one]
    rw [hconst] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (sub_pos.mpr ht).le)
    rwa [inv_mul_cancel₀ (sub_pos.mpr ht).ne'] at hmul
  · rw [integral_undef hint, mul_zero]
    exact zero_le_one

/-- Monotonicity of `timeAvgCDF` in the threshold `q` on integrable CDFs. -/
theorem timeAvgCDF_mono {Φ : ℝ → ℝ → ℝ} {t₀ tf q₁ q₂ : ℝ} (ht : t₀ ≤ tf)
    (h₁ : IntegrableOn (Φ q₁) (Set.Ioc t₀ tf)) (h₂ : IntegrableOn (Φ q₂) (Set.Ioc t₀ tf))
    (hΦ : ∀ t ∈ Set.Ioc t₀ tf, Φ q₁ t ≤ Φ q₂ t) :
    timeAvgCDF Φ t₀ tf q₁ ≤ timeAvgCDF Φ t₀ tf q₂ := by
  rw [timeAvgCDF_apply, timeAvgCDF_apply]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on h₁ h₂ measurableSet_Ioc hΦ)
    (inv_nonneg.mpr (sub_nonneg.mpr ht))

/-- Lifting `retailerShapleySubsidy` from the consumer subtype `{v : ↥(S r : Set N) // v.1 ≠ r}`
to `N → ℝ`, assigning `0` outside `(S r).erase r`. -/
noncomputable def coalitionSubsidy [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω_net : N → Sym2 N → ℝ) (S : N → Finset N) (r b : N) : ℝ :=
  if hb : b ∈ (S r).erase r then
    retailerShapleySubsidy G_net ω_net S r
      ⟨⟨b, Finset.mem_coe.mpr (Finset.mem_of_mem_erase hb)⟩, Finset.ne_of_mem_erase hb⟩
  else 0

lemma coalitionSubsidy_def [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω_net : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) :
    coalitionSubsidy G_net ω_net S r = fun b ↦
      if hb : b ∈ (S r).erase r then
        retailerShapleySubsidy G_net ω_net S r
          ⟨⟨b, Finset.mem_coe.mpr (Finset.mem_of_mem_erase hb)⟩, Finset.ne_of_mem_erase hb⟩
      else 0 := by rfl

@[simp]
lemma coalitionSubsidy_apply [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω_net : N → Sym2 N → ℝ) (S : N → Finset N) (r b : N) :
    coalitionSubsidy G_net ω_net S r b =
      if hb : b ∈ (S r).erase r then
        retailerShapleySubsidy G_net ω_net S r
          ⟨⟨b, Finset.mem_coe.mpr (Finset.mem_of_mem_erase hb)⟩, Finset.ne_of_mem_erase hb⟩
      else 0 := by rfl

lemma coalitionSubsidy_apply_of_mem [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω_net : N → Sym2 N → ℝ) (S : N → Finset N) {r b : N} (hb : b ∈ (S r).erase r) :
    coalitionSubsidy G_net ω_net S r b =
      retailerShapleySubsidy G_net ω_net S r
        ⟨⟨b, Finset.mem_coe.mpr (Finset.mem_of_mem_erase hb)⟩, Finset.ne_of_mem_erase hb⟩ := by
  simp [coalitionSubsidy_apply, hb]

lemma coalitionSubsidy_apply_of_notMem [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω_net : N → Sym2 N → ℝ) (S : N → Finset N) {r b : N} (hb : b ∉ (S r).erase r) :
    coalitionSubsidy G_net ω_net S r b = 0 := by simp [coalitionSubsidy_apply, hb]

/-- Nonnegativity of `coalitionSubsidy` for every `b : N` whenever `r` is adjacent in `G_net r`
to every other member of `S r`. -/
theorem coalitionSubsidy_nonneg [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω_net : N → Sym2 N → ℝ) (S : N → Finset N) (r : N)
    (hadj : ∀ u ∈ S r, u ≠ r → (G_net r).Adj r u) (b : N) :
    0 ≤ coalitionSubsidy G_net ω_net S r b := by
  by_cases hb : b ∈ (S r).erase r
  · rw [coalitionSubsidy_apply_of_mem G_net ω_net S hb]
    exact retailerShapleySubsidy_nonneg G_net ω_net S r hadj _
  · rw [coalitionSubsidy_apply_of_notMem G_net ω_net S hb]

/-- Efficiency of `coalitionSubsidy`: subsidies over `(S r).erase r` sum to the grand-coalition
savings `retailerSavingsGame G_net ω_net S r Finset.univ`. -/
theorem sum_coalitionSubsidy_eq_savings [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω_net : N → Sym2 N → ℝ) (S : N → Finset N) (r : N) :
    ∑ b ∈ (S r).erase r, coalitionSubsidy G_net ω_net S r b =
      retailerSavingsGame G_net ω_net S r Finset.univ := by
  rw [← sum_retailerShapleySubsidy_eq_savings G_net ω_net S r]
  refine Finset.sum_bij
    (fun b hb ↦ ⟨⟨b, Finset.mem_coe.mpr (Finset.mem_of_mem_erase hb)⟩, Finset.ne_of_mem_erase hb⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg (fun x : {v : ↥(S r : Set N) // v.1 ≠ r} ↦ x.1.1) h) ?_ ?_
  · rintro ⟨⟨b, hbS⟩, hbr⟩ _
    exact ⟨b, Finset.mem_erase.mpr ⟨hbr, Finset.mem_coe.mp hbS⟩, rfl⟩
  · intro b hb
    exact coalitionSubsidy_apply_of_mem G_net ω_net S hb

/-- Efficiency of `coalitionSubsidy` in terms of `microgridGame`: under viable coalitions,
consumer Shapley subsidies over `(S r).erase r` sum to `microgridGame R G_net ω_net (S r)`. -/
theorem sum_coalitionSubsidy_eq [DecidableEq N] {R : Finset N} (G_net : N → SimpleGraph N)
    (ω_net : N → Sym2 N → ℝ) {S : N → Finset N} (hv : IsViableCoalitions R S) {r : N}
    (hr : r ∈ R) :
    ∑ b ∈ (S r).erase r, coalitionSubsidy G_net ω_net S r b =
      microgridGame R G_net ω_net (S r) := by
  rw [sum_coalitionSubsidy_eq_savings,
    retailerSavingsGame_univ_eq_microgridGame G_net ω_net hv hr]

/-- Standalone two-player coalition `{r, b}` has zero Shapley subsidy whenever `(G_net r).Adj r b`
(`root.tex:565-566`). -/
theorem coalitionSubsidy_pair_eq_zero [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω_net : N → Sym2 N → ℝ) {r b : N} (hadj : (G_net r).Adj r b) :
    coalitionSubsidy G_net ω_net (fun _ ↦ {r, b}) r b = 0 := by
  have hne : b ≠ r := hadj.ne.symm
  have herase : ({r, b} : Finset N).erase r = {b} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxr, rfl | rfl⟩
      · exact absurd rfl hxr
      · rfl
    · rintro rfl
      exact ⟨hne, Or.inr rfl⟩
  have hsum := sum_coalitionSubsidy_eq_savings G_net ω_net (fun _ ↦ {r, b}) r
  rw [herase, Finset.sum_singleton] at hsum
  rw [hsum, retailerSavingsGame_apply, retailerRootedCost_apply]
  have hsing_eq :
      (Finset.univ : Finset {v : ↥(({r, b} : Finset N) : Set N) // v.1 ≠ r}).map
        ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)) = {b} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coe_trans,
      Function.Embedding.coe_subtype, Function.comp_apply, true_and, Subtype.exists,
      Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, hyr, rfl⟩
      · exact absurd rfl hyr
      · rfl
    · rintro rfl
      exact ⟨x, Or.inr rfl, hne, rfl⟩
  rw [hsing_eq]
  have hsum_edge :
      (∑ x : {v : ↥(({r, b} : Finset N) : Set N) // v.1 ≠ r}, ω_net r s(r, x.1.1)) =
        ω_net r s(r, b) := by
    rw [← Finset.sum_singleton (fun x ↦ ω_net r s(r, x)) b]
    refine Finset.sum_bij (fun x _ ↦ x.1.1)
      (fun x _ ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.1.2) with hx | hx
        · exact absurd hx x.2
        · exact hx)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
      (fun y hy ↦ by
        rw [Finset.mem_singleton] at hy
        subst hy
        exact ⟨⟨⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩,
          hne⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_edge, SimpleGraph.mcstCost_pair (G_net r) (ω_net r) hadj, sub_self]

/-- Total coalition consumer profit `Π_{S_r}(P^d, r) = ∑ b ∈ B_r, Π_b(P^d_b, r)` for consumer
set `B_r` (`root.tex:558`). -/
def coalitionConsumerProfit (U_b : N → ℝ → N → ℝ) (lam P_d : N → ℝ) (r : N)
    (B_r : Finset N) : ℝ :=
  ∑ b ∈ B_r, consumerProfit (U_b b) (P_d b) (lam r) r

lemma coalitionConsumerProfit_def (U_b : N → ℝ → N → ℝ) (lam P_d : N → ℝ) (r : N) :
    coalitionConsumerProfit U_b lam P_d r =
      fun B_r ↦ ∑ b ∈ B_r, consumerProfit (U_b b) (P_d b) (lam r) r := by rfl

@[simp]
lemma coalitionConsumerProfit_apply (U_b : N → ℝ → N → ℝ) (lam P_d : N → ℝ) (r : N)
    (B_r : Finset N) :
    coalitionConsumerProfit U_b lam P_d r B_r =
      ∑ b ∈ B_r, consumerProfit (U_b b) (P_d b) (lam r) r := by rfl

/-- Expected coalition consumer profit `J_{S_r}(r) = 𝔼[Π_{S_r}(P^d_{S_r}, r)]`, allowing random
utility parameters via `U_b : Ω → N → ℝ → N → ℝ` (`p4eq:expected`, `root.tex:561`). -/
noncomputable def expectedCoalitionProfit [MeasurableSpace Ω] (P : Measure Ω)
    (U_b : Ω → N → ℝ → N → ℝ) (lam : N → ℝ) (P_d : N → Ω → ℝ) (r : N) (B_r : Finset N) : ℝ :=
  ∫ ω, coalitionConsumerProfit (U_b ω) lam (fun b ↦ P_d b ω) r B_r ∂P

lemma expectedCoalitionProfit_def [MeasurableSpace Ω] (P : Measure Ω)
    (U_b : Ω → N → ℝ → N → ℝ) (lam : N → ℝ) (P_d : N → Ω → ℝ) (r : N) :
    expectedCoalitionProfit P U_b lam P_d r =
      fun B_r ↦ ∫ ω, coalitionConsumerProfit (U_b ω) lam (fun b ↦ P_d b ω) r B_r ∂P := by rfl

@[simp]
lemma expectedCoalitionProfit_apply [MeasurableSpace Ω] (P : Measure Ω)
    (U_b : Ω → N → ℝ → N → ℝ) (lam : N → ℝ) (P_d : N → Ω → ℝ) (r : N) (B_r : Finset N) :
    expectedCoalitionProfit P U_b lam P_d r B_r =
      ∫ ω, coalitionConsumerProfit (U_b ω) lam (fun b ↦ P_d b ω) r B_r ∂P := by rfl

end StochasticDemandAndProfits

section Proposition1

variable {N Ω : Type*}

/-- General monotone-subsidy form of Proposition 1 (`p4eq:almoststonchs`, `root.tex:568-577`):
if coalition utility dominates standalone utility almost surely on `B_r`, then total coalition
consumer profit almost surely dominates the sum of standalone consumer profits. -/
theorem proposition1_coalitionProfit_ae_of_le [MeasurableSpace Ω] {P : Measure Ω}
    {U_single U_coal : Ω → N → ℝ → N → ℝ} {lam : N → ℝ} {P_d : N → Ω → ℝ}
    {r : N} {B_r : Finset N}
    (hU : ∀ᵐ ω ∂P, ∀ b ∈ B_r, U_single ω b (P_d b ω) r ≤ U_coal ω b (P_d b ω) r) :
    ∀ᵐ ω ∂P,
      ∑ b ∈ B_r, consumerProfit (U_single ω b) (P_d b ω) (lam r) r ≤
        coalitionConsumerProfit (U_coal ω) lam (fun b ↦ P_d b ω) r B_r := by
  filter_upwards [hU] with ω hω
  rw [coalitionConsumerProfit_apply]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  simp only [consumerProfit_apply]
  exact sub_le_sub_right (hω b hb) (lam r * P_d b ω)

/-- Pointwise Proposition 1 (`p4eq:almoststonchs`, `root.tex:568-577`) for Equation (4b)
utilities with random preference parameters `α_b : N → Ω → ℝ` and Shapley subsidy
`δ := coalitionSubsidy G_net ω_net S r` (standalone `{r, b}` having subsidy `0`). -/
theorem proposition1_coalitionProfit_le [DecidableEq N] (G_net : N → SimpleGraph N)
    (ω_net : N → Sym2 N → ℝ) (ω_wt : N → N → ℝ) (S : N → Finset N) (r : N) {κ_r : ℝ}
    (α_b : N → Ω → ℝ) (lam : N → ℝ) (P_d : N → Ω → ℝ)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) (hκ : 0 ≤ κ_r) (ω : Ω) :
    ∑ b ∈ (S r).erase r,
        consumerProfit (fun ζ r' ↦ consumerPowerUtil (α_b b ω) 0 0 ω_wt ζ r' b)
          (P_d b ω) (lam r) r ≤
      coalitionConsumerProfit
        (fun b ζ r' ↦
          consumerPowerUtil (α_b b ω) κ_r (coalitionSubsidy G_net ω_net S r b) ω_wt ζ r' b)
        lam (fun b ↦ P_d b ω) r ((S r).erase r) := by
  rw [coalitionConsumerProfit_apply]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  simp only [consumerProfit_apply, consumerPowerUtil_apply, mul_zero, add_zero]
  have hsub_nonneg : 0 ≤ κ_r * coalitionSubsidy G_net ω_net S r b :=
    mul_nonneg hκ (coalitionSubsidy_nonneg G_net ω_net S r hadj b)
  linarith

/-- Almost-sure Proposition 1 (`p4eq:almoststonchs`, `root.tex:568-577`) for Equation (4b)
utilities with random preference parameters `α_b : N → Ω → ℝ` and Shapley subsidies. -/
theorem proposition1_coalitionProfit_ae [DecidableEq N] [MeasurableSpace Ω] (P : Measure Ω)
    (G_net : N → SimpleGraph N) (ω_net : N → Sym2 N → ℝ) (ω_wt : N → N → ℝ) (S : N → Finset N)
    (r : N) {κ_r : ℝ} (α_b : N → Ω → ℝ) (lam : N → ℝ) (P_d : N → Ω → ℝ)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) (hκ : 0 ≤ κ_r) :
    ∀ᵐ ω ∂P,
      ∑ b ∈ (S r).erase r,
          consumerProfit (fun ζ r' ↦ consumerPowerUtil (α_b b ω) 0 0 ω_wt ζ r' b)
            (P_d b ω) (lam r) r ≤
        coalitionConsumerProfit
          (fun b ζ r' ↦
            consumerPowerUtil (α_b b ω) κ_r (coalitionSubsidy G_net ω_net S r b) ω_wt ζ r' b)
          lam (fun b ↦ P_d b ω) r ((S r).erase r) :=
  Filter.Eventually.of_forall
    (proposition1_coalitionProfit_le G_net ω_net ω_wt S r α_b lam P_d hadj hκ)

/-- Expectation form of Proposition 1 (`p4eq:expected`, `p4eq:almoststonchs`, `root.tex:561-577`):
under explicit integrability of standalone and coalition consumer profits, expected coalition
profit is at least the sum of expected standalone profits. -/
theorem expectedCoalitionProfit_ge_sum_standalone [DecidableEq N] [MeasurableSpace Ω]
    (P : Measure Ω) (G_net : N → SimpleGraph N) (ω_net : N → Sym2 N → ℝ) (ω_wt : N → N → ℝ)
    (S : N → Finset N) (r : N) {κ_r : ℝ} (α_b : N → Ω → ℝ) (lam : N → ℝ) (P_d : N → Ω → ℝ)
    (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) (hκ : 0 ≤ κ_r)
    (h_int_single : ∀ b ∈ (S r).erase r,
      Integrable (fun ω ↦
        consumerProfit (fun ζ r' ↦ consumerPowerUtil (α_b b ω) 0 0 ω_wt ζ r' b)
          (P_d b ω) (lam r) r) P)
    (h_int_coal :
      Integrable (fun ω ↦
        coalitionConsumerProfit
          (fun b ζ r' ↦
            consumerPowerUtil (α_b b ω) κ_r (coalitionSubsidy G_net ω_net S r b) ω_wt ζ r' b)
          lam (fun b ↦ P_d b ω) r ((S r).erase r)) P) :
    (∑ b ∈ (S r).erase r,
      ∫ ω, consumerProfit (fun ζ r' ↦ consumerPowerUtil (α_b b ω) 0 0 ω_wt ζ r' b)
        (P_d b ω) (lam r) r ∂P) ≤
      expectedCoalitionProfit P
        (fun ω b ζ r' ↦
          consumerPowerUtil (α_b b ω) κ_r (coalitionSubsidy G_net ω_net S r b) ω_wt ζ r' b)
        lam P_d r ((S r).erase r) := by
  rw [expectedCoalitionProfit_apply, ← integral_finsetSum _ h_int_single]
  refine integral_mono_ae (integrable_finsetSum _ h_int_single) h_int_coal ?_
  exact proposition1_coalitionProfit_ae P G_net ω_net ω_wt S r α_b lam P_d hadj hκ

/-- Under a retailer-consumer partition and repaired Assumption 2 (`IsViableCoalitions`),
`S r ∩ B = (S r).erase r` for every retailer `r ∈ R`. -/
lemma inter_consumers_eq_erase [Fintype N] [DecidableEq N] {R B : Finset N} {S : N → Finset N}
    (hpart : IsRetailerConsumerPartition R B) (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R) :
    S r ∩ B = (S r).erase r := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro ⟨hxS, hxB⟩
    have hxr : x ≠ r :=
      fun h ↦ Finset.disjoint_left.mp (isRetailerConsumerPartition_iff.mp hpart).2 (h ▸ hr) hxB
    exact ⟨hxr, hxS⟩
  · rintro ⟨hxr, hxS⟩
    refine ⟨hxS, ?_⟩
    have hxU : x ∈ R ∪ B := (isRetailerConsumerPartition_iff.mp hpart).1 ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hxU with hxR | hxB
    · exact absurd ((hv.retailer_mem_iff hr hxR).mp hxS) hxr
    · exact hxB

/-- Proposition 1 indexed directly by `b ∈ S r ∩ B` (`root.tex:571`) under a retailer-consumer
partition and repaired Assumption 2 (`IsViableCoalitions`). -/
theorem proposition1_coalitionProfit_inter_ae [Fintype N] [DecidableEq N] [MeasurableSpace Ω]
    (P : Measure Ω) {R B : Finset N} (G_net : N → SimpleGraph N) (ω_net : N → Sym2 N → ℝ)
    (ω_wt : N → N → ℝ) {S : N → Finset N} (hpart : IsRetailerConsumerPartition R B)
    (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R) {κ_r : ℝ} (α_b : N → Ω → ℝ)
    (lam : N → ℝ) (P_d : N → Ω → ℝ) (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b)
    (hκ : 0 ≤ κ_r) :
    ∀ᵐ ω ∂P,
      ∑ b ∈ S r ∩ B,
          consumerProfit (fun ζ r' ↦ consumerPowerUtil (α_b b ω) 0 0 ω_wt ζ r' b)
            (P_d b ω) (lam r) r ≤
        coalitionConsumerProfit
          (fun b ζ r' ↦
            consumerPowerUtil (α_b b ω) κ_r (coalitionSubsidy G_net ω_net S r b) ω_wt ζ r' b)
          lam (fun b ↦ P_d b ω) r (S r ∩ B) := by
  rw [inter_consumers_eq_erase hpart hv hr]
  exact proposition1_coalitionProfit_ae P G_net ω_net ω_wt S r α_b lam P_d hadj hκ

/-- Network-wide Proposition 1 under repaired Assumptions 1 and 2 (`IsCoalitionCovering` and
`IsViableCoalitions`): summing coalition consumer profits over all retailers `r ∈ R` almost surely
dominates the standalone profits over all consumers `b ∈ B` (where each consumer's standalone
price is taken from its unique covering retailer). -/
theorem proposition1_networkCoalitionProfit_ae [Fintype N] [DecidableEq N] [MeasurableSpace Ω]
    (P : Measure Ω) {R B : Finset N} (G_net : N → SimpleGraph N) (ω_net : N → Sym2 N → ℝ)
    (ω_wt : N → N → ℝ) {S : N → Finset N} (hpart : IsRetailerConsumerPartition R B)
    (hcov : IsCoalitionCovering R S) (hv : IsViableCoalitions R S) (κ : N → ℝ)
    (α_b : N → Ω → ℝ) (lam : N → ℝ) (P_d : N → Ω → ℝ)
    (hadj : ∀ r ∈ R, ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b) (hκ : ∀ r ∈ R, 0 ≤ κ r) :
    ∀ᵐ ω ∂P,
      (∑ r ∈ R, ∑ b ∈ S r ∩ B,
          consumerProfit (fun ζ r' ↦ consumerPowerUtil (α_b b ω) 0 0 ω_wt ζ r' b)
            (P_d b ω) (lam r) r) ≤
        ∑ r ∈ R,
          coalitionConsumerProfit
            (fun b ζ r' ↦
              consumerPowerUtil (α_b b ω) (κ r) (coalitionSubsidy G_net ω_net S r b) ω_wt ζ r' b)
            lam (fun b ↦ P_d b ω) r (S r ∩ B) ∧
        (R.biUnion (fun r ↦ S r ∩ B) = B ∧
          Set.PairwiseDisjoint (R : Set N) (fun r ↦ S r ∩ B)) := by
  have hpart_B : R.biUnion (fun r ↦ S r ∩ B) = B ∧
      Set.PairwiseDisjoint (R : Set N) (fun r ↦ S r ∩ B) := by
    refine ⟨?_, fun r hr s hs hrs ↦ ?_⟩
    · ext b
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, _, hbB⟩
        exact hbB
      · intro hbB
        obtain ⟨r, hr, hbS⟩ := hcov.exists_retailer_mem b
        exact ⟨r, hr, hbS, hbB⟩
    · exact ((isViableCoalitions_iff.mp hv).2 r hr s hs hrs).mono
        Finset.inter_subset_left Finset.inter_subset_left
  refine Filter.Eventually.of_forall fun ω ↦ ⟨?_, hpart_B⟩
  refine Finset.sum_le_sum fun r hr ↦ ?_
  rw [inter_consumers_eq_erase hpart hv hr]
  exact proposition1_coalitionProfit_le G_net ω_net ω_wt S r α_b lam P_d
    (hadj r hr) (hκ r hr) ω

/-- Literal pair-subsidy form of Proposition 1 (`p4eq:almoststonchs`, `root.tex:571`): evaluates
the standalone profit `Π_{{r, b}}` directly with `coalitionSubsidy G_net ω_net (fun _ ↦ {r, b}) r b`
(which vanishes by `coalitionSubsidy_pair_eq_zero`). -/
theorem proposition1_coalitionProfit_pair_ae [Fintype N] [DecidableEq N] [MeasurableSpace Ω]
    (P : Measure Ω) {R B : Finset N} (G_net : N → SimpleGraph N) (ω_net : N → Sym2 N → ℝ)
    (ω_wt : N → N → ℝ) {S : N → Finset N} (hpart : IsRetailerConsumerPartition R B)
    (hv : IsViableCoalitions R S) {r : N} (hr : r ∈ R) {κ_r : ℝ} (α_b : N → Ω → ℝ)
    (lam : N → ℝ) (P_d : N → Ω → ℝ) (hadj : ∀ b ∈ S r, b ≠ r → (G_net r).Adj r b)
    (hκ : 0 ≤ κ_r) :
    ∀ᵐ ω ∂P,
      ∑ b ∈ S r ∩ B,
          consumerProfit
            (fun ζ r' ↦ consumerPowerUtil (α_b b ω) κ_r
              (coalitionSubsidy G_net ω_net (fun _ ↦ {r, b}) r b) ω_wt ζ r' b)
            (P_d b ω) (lam r) r ≤
        coalitionConsumerProfit
          (fun b ζ r' ↦
            consumerPowerUtil (α_b b ω) κ_r (coalitionSubsidy G_net ω_net S r b) ω_wt ζ r' b)
          lam (fun b ↦ P_d b ω) r (S r ∩ B) := by
  filter_upwards [proposition1_coalitionProfit_inter_ae P G_net ω_net ω_wt hpart hv hr α_b lam P_d
    hadj hκ] with ω hω
  refine le_trans (Finset.sum_le_sum fun b hb ↦ ?_) hω
  have hbr : b ≠ r := by
    rw [inter_consumers_eq_erase hpart hv hr] at hb
    exact Finset.ne_of_mem_erase hb
  have hsub : b ∈ S r := (Finset.mem_inter.mp hb).1
  rw [coalitionSubsidy_pair_eq_zero G_net ω_net (hadj b hsub hbr)]
  simp [consumerProfit_apply, consumerPowerUtil_apply]

end Proposition1

section CVaRDispersion

variable {N Ω : Type*}

/-- **CVaR deviation** (coalitional shortfall deviation, `root.tex:579`):
`D_q(X) = 𝔼[X] + CVaR_{1-q}(-X)`, representing `𝔼[X] - 𝔼[X | X ≤ F_X^{-1}(q)]` via the
Rockafellar–Uryasev reflection identity. -/
noncomputable def cvarDeviation [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ) (X : Ω → ℝ) : ℝ :=
  (∫ ω, X ω ∂P) + ProbabilityTheory.rvExpectedShortfall P (1 - q) (-X)

lemma cvarDeviation_def [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ) :
    cvarDeviation P q =
      fun X ↦ (∫ ω, X ω ∂P) + ProbabilityTheory.rvExpectedShortfall P (1 - q) (-X) := by rfl

@[simp]
lemma cvarDeviation_apply [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ) (X : Ω → ℝ) :
    cvarDeviation P q X =
      (∫ ω, X ω ∂P) + ProbabilityTheory.rvExpectedShortfall P (1 - q) (-X) := by rfl

/-- **Coalition dispersion reduction** `Δ_{S_r} = ∑ b ∈ S_c, D_q(P^d_b) - D_q(∑ b ∈ S_c, P^d_b)`
(`root.tex:579`). -/
noncomputable def coalitionDispersionReduction [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ)
    (S_c : Finset N) (P_d : N → Ω → ℝ) : ℝ :=
  (∑ b ∈ S_c, cvarDeviation P q (P_d b)) - cvarDeviation P q (fun ω ↦ ∑ b ∈ S_c, P_d b ω)

lemma coalitionDispersionReduction_def [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ)
    (S_c : Finset N) :
    coalitionDispersionReduction P q S_c = fun P_d ↦
      (∑ b ∈ S_c, cvarDeviation P q (P_d b)) -
        cvarDeviation P q (fun ω ↦ ∑ b ∈ S_c, P_d b ω) := by rfl

@[simp]
lemma coalitionDispersionReduction_apply [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ)
    (S_c : Finset N) (P_d : N → Ω → ℝ) :
    coalitionDispersionReduction P q S_c P_d =
      (∑ b ∈ S_c, cvarDeviation P q (P_d b)) -
        cvarDeviation P q (fun ω ↦ ∑ b ∈ S_c, P_d b ω) := by rfl

/-- Exact conditional-expectation identification for `cvarDeviation` (`root.tex:579`):
when `P` attains probability `q ∈ (0, 1)` on the lower quantile sublevel set
`{ω | X ω ≤ t}` at `t = -ProbabilityTheory.rvValueAtRisk P (1 - q) (-X)`, `cvarDeviation P q X`
equals `𝔼[X] - 𝔼[X | X ≤ t] = (∫ ω, X ω ∂P) - q⁻¹ * ∫ ω in {ω | X ω ≤ t}, X ω ∂P`. -/
theorem cvarDeviation_eq_sub_condExp_of_measure_eq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℝ} (hq : q ∈ Set.Ioo 0 1) {X : Ω → ℝ}
    (hX : Integrable X P)
    (hmeas : P.real {ω | X ω ≤ -ProbabilityTheory.rvValueAtRisk P (1 - q) (-X)} = q) :
    cvarDeviation P q X =
      (∫ ω, X ω ∂P) -
        q⁻¹ * ∫ ω in {ω | X ω ≤ -ProbabilityTheory.rvValueAtRisk P (1 - q) (-X)}, X ω ∂P := by
  let t : ℝ := -ProbabilityTheory.rvValueAtRisk P (1 - q) (-X)
  let S : Set Ω := {ω | X ω ≤ t}
  have hβ : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  have hnegX : Integrable (-X) P := hX.neg
  have hprob : IsProbabilityMeasure (P.map (-X)) :=
    (Measure.isProbabilityMeasure_map_iff hnegX.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map (-X)) :=
    (integrable_map_measure aestronglyMeasurable_id hnegX.aemeasurable).mpr hnegX
  have hru := ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hid hβ
  have h_es : ProbabilityTheory.rvExpectedShortfall P (1 - q) (-X) =
      -t + q⁻¹ * ∫ ω, max (t - X ω) 0 ∂P := by
    rw [ProbabilityTheory.rvExpectedShortfall_apply, ← hru,
      ProbabilityTheory.rockafellarUryasevObj_apply,
      integral_map hnegX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      ← ProbabilityTheory.rvValueAtRisk_apply P (1 - q) (-X),
      show (1 - (1 - q))⁻¹ = q⁻¹ by ring,
      show ProbabilityTheory.rvValueAtRisk P (1 - q) (-X) = -t from (neg_neg _).symm]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.neg_apply, sub_neg_eq_add]
    ring_nf
  have hSm : NullMeasurableSet S P :=
    hX.aestronglyMeasurable.nullMeasurableSet_le aestronglyMeasurable_const
  have hind : (fun ω ↦ max (t - X ω) 0) = S.indicator (fun ω ↦ t - X ω) := by
    ext ω
    by_cases hω : ω ∈ S
    · have hle : X ω ≤ t := hω
      simp [S, hω, sub_nonneg.mpr hle]
    · have hlt : t < X ω := not_le.mp hω
      simp [S, hω, (sub_neg.mpr hlt).le]
  have hint_S : ∫ ω, max (t - X ω) 0 ∂P = q * t - ∫ ω in S, X ω ∂P := by
    rw [hind, integral_indicator₀ hSm,
      integral_sub (integrableOn_const (by simp)) hX.integrableOn,
      setIntegral_const, smul_eq_mul, hmeas]
  rw [cvarDeviation_apply, h_es, hint_S]
  have hq0 : q ≠ 0 := hq.1.ne'
  field_simp [hq0]
  ring

/-- Nonnegativity of `cvarDeviation` for integrable random variables on a probability space
(`q ∈ (0, 1)`). -/
theorem cvarDeviation_nonneg [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    0 ≤ cvarDeviation P q X := by
  have hβ : 1 - q ∈ Set.Ico (0 : ℝ) 1 := ⟨(sub_pos.mpr hq.2).le, sub_lt_self 1 hq.1⟩
  have hnegX : Integrable (-X) P := hX.neg
  have hprob : IsProbabilityMeasure (P.map (-X)) :=
    (Measure.isProbabilityMeasure_map_iff hnegX.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map (-X)) :=
    (integrable_map_measure aestronglyMeasurable_id hnegX.aemeasurable).mpr hnegX
  have hle := ProbabilityTheory.integral_le_expectedShortfall hid hβ
  have hint_map : ∫ x, x ∂(P.map (-X)) = - ∫ ω, X ω ∂P := by
    change ∫ x, id x ∂(P.map (-X)) = - ∫ ω, X ω ∂P
    rw [integral_map hnegX.aemeasurable aestronglyMeasurable_id]
    simp [integral_neg]
  rw [hint_map] at hle
  rw [cvarDeviation_apply, ProbabilityTheory.rvExpectedShortfall_apply]
  linarith

/-- On a probability space, `cvarDeviation P q 0 = 0` for `q ∈ (0, 1)`. -/
theorem cvarDeviation_zero [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    cvarDeviation P q 0 = 0 := by
  have hβ : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  have hneg0 : -(0 : Ω → ℝ) = 0 := neg_zero
  rw [cvarDeviation_apply, hneg0, ProbabilityTheory.rvExpectedShortfall_zero hβ, add_zero]
  exact integral_zero Ω ℝ

/-- On a probability space, a deterministic constant demand has zero CVaR deviation. -/
theorem cvarDeviation_const [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (c : ℝ) :
    cvarDeviation P q (fun _ ↦ c) = 0 := by
  have hβ : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  have hneg : (-(fun _ : Ω ↦ c)) = fun _ ↦ -c := rfl
  rw [cvarDeviation_apply, integral_const, probReal_univ, one_smul, hneg,
    ProbabilityTheory.rvExpectedShortfall_const hβ (-c), add_neg_cancel]

/-- Shift invariance of `cvarDeviation` under constant translations. -/
theorem cvarDeviation_add_const [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    cvarDeviation P q (fun ω ↦ X ω + c) = cvarDeviation P q X := by
  have hβ : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  have hneg : (-(fun ω ↦ X ω + c)) = fun ω ↦ (-X) ω + (-c) := by
    ext ω
    simp only [Pi.neg_apply]
    ring
  rw [cvarDeviation_apply, cvarDeviation_apply,
    integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul, hneg,
    ProbabilityTheory.rvExpectedShortfall_add_const hβ hX.neg (-c)]
  ring

/-- Subadditivity of `cvarDeviation` for integrable random variables (`q ∈ (0, 1)`). -/
theorem cvarDeviation_add_le [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    cvarDeviation P q (X + Y) ≤ cvarDeviation P q X + cvarDeviation P q Y := by
  have hβ : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  have hadd_int : ∫ ω, (X + Y) ω ∂P = (∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P := integral_add hX hY
  have hneg_add : -(X + Y) = (-X) + (-Y) := by
    ext ω
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  have hes_le := ProbabilityTheory.rvExpectedShortfall_add_le hβ hX.neg hY.neg
  rw [cvarDeviation_apply, cvarDeviation_apply, cvarDeviation_apply, hadd_int, hneg_add]
  linarith

/-- Finite-sum subadditivity of `cvarDeviation` for integrable coalition demands. -/
theorem cvarDeviation_sum_le [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (S_c : Finset N) {P_d : N → Ω → ℝ}
    (hP_d : ∀ b ∈ S_c, Integrable (P_d b) P) :
    cvarDeviation P q (fun ω ↦ ∑ b ∈ S_c, P_d b ω) ≤ ∑ b ∈ S_c, cvarDeviation P q (P_d b) := by
  classical
  induction S_c using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change cvarDeviation P q 0 ≤ 0
    rw [cvarDeviation_zero hq]
  | @insert b s hbs ih =>
    have hb_int : Integrable (P_d b) P := hP_d b (Finset.mem_insert_self b s)
    have hs_int : ∀ i ∈ s, Integrable (P_d i) P :=
      fun i hi ↦ hP_d i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, P_d i ω) P :=
      integrable_finsetSum s hs_int
    have hfn : (fun ω ↦ ∑ i ∈ insert b s, P_d i ω) =
        P_d b + (fun ω ↦ ∑ i ∈ s, P_d i ω) := by
      ext ω
      simp [Finset.sum_insert hbs]
    rw [hfn, Finset.sum_insert hbs]
    exact (cvarDeviation_add_le hq hb_int hsum_int).trans (add_le_add (le_refl _) (ih hs_int))

/-- Nonnegativity of coalition dispersion reduction (`Δ_{S_r} ≥ 0`, `root.tex:579`). -/
theorem coalitionDispersionReduction_nonneg [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (S_c : Finset N)
    {P_d : N → Ω → ℝ} (hP_d : ∀ b ∈ S_c, Integrable (P_d b) P) :
    0 ≤ coalitionDispersionReduction P q S_c P_d := by
  rw [coalitionDispersionReduction_apply, sub_nonneg]
  exact cvarDeviation_sum_le hq S_c hP_d

/-- Strict dispersion-reduction witness on `Fin 2` under the uniform probability measure at
`q = 1 / 2`: two anti-correlated nonnegative demands `![0, 2]` and `![2, 0]` each have positive
CVaR deviation while their sum is constant (`2`) with zero CVaR deviation, giving
`0 < coalitionDispersionReduction P (1 / 2) Finset.univ X`. -/
theorem exists_strict_coalitionDispersionReduction_fin2 :
    ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P) (X : Fin 2 → Fin 2 → ℝ),
      (∀ b ω, 0 ≤ X b ω) ∧ 0 < coalitionDispersionReduction P (1 / 2) Finset.univ X := by
  let P : Measure (Fin 2) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))
  have hP : IsProbabilityMeasure P := inferInstance
  let X : Fin 2 → Fin 2 → ℝ := ![ ![0, 2], ![2, 0] ]
  refine ⟨P, hP, X, ?_, ?_⟩
  · intro b ω
    fin_cases b <;> fin_cases ω <;> norm_num [X]
  · have hq : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
    have hintP : ∀ f : Fin 2 → ℝ, ∫ ω, f ω ∂P = (1 / 2 : ℝ) * (f 0 + f 1) := by
      intro f
      rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two,
        smul_eq_mul]
      norm_num
    have h_es_nonneg : ∀ i : Fin 2,
        0 ≤ ProbabilityTheory.rvExpectedShortfall P (1 - (1 / 2 : ℝ)) (-X i) := by
      intro i
      have hneg : Integrable (-X i) P := Integrable.of_finite
      have hprob : IsProbabilityMeasure (P.map (-X i)) :=
        (Measure.isProbabilityMeasure_map_iff hneg.aemeasurable).mpr hP
      have hid : Integrable id (P.map (-X i)) :=
        (integrable_map_measure aestronglyMeasurable_id hneg.aemeasurable).mpr hneg
      let t : ℝ := ProbabilityTheory.valueAtRisk (P.map (-X i)) (1 / 2 : ℝ)
      have hru := ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hid hq
      have h_eq : ProbabilityTheory.rvExpectedShortfall P (1 - (1 / 2 : ℝ)) (-X i) =
          t + 2 * ∫ ω, max ((-X i) ω - t) 0 ∂P := by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
          ProbabilityTheory.rvExpectedShortfall_apply,
          ← hru, ProbabilityTheory.rockafellarUryasevObj_apply,
          integral_map hneg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
          show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num]
      rw [h_eq, hintP]
      fin_cases i
      · have h0 : (-X 0) 0 = 0 := by norm_num [X]
        have h1 : (-X 0) 1 = -2 := by norm_num [X]
        change 0 ≤ t + 2 * (1 / 2 * (max ((-X 0) 0 - t) 0 + max ((-X 0) 1 - t) 0))
        rw [h0, h1]
        linarith [le_max_left (0 - t) 0, le_max_right (-2 - t) 0]
      · have h0 : (-X 1) 0 = -2 := by norm_num [X]
        have h1 : (-X 1) 1 = 0 := by norm_num [X]
        change 0 ≤ t + 2 * (1 / 2 * (max ((-X 1) 0 - t) 0 + max ((-X 1) 1 - t) 0))
        rw [h0, h1]
        linarith [le_max_left (0 - t) 0, le_max_right (-2 - t) 0]
    have hcvar0 : 1 ≤ cvarDeviation P (1 / 2) (X 0) := by
      rw [cvarDeviation_apply, hintP]
      have hX0 : X 0 0 + X 0 1 = 2 := by norm_num [X]
      linarith [h_es_nonneg 0]
    have hcvar1 : 1 ≤ cvarDeviation P (1 / 2) (X 1) := by
      rw [cvarDeviation_apply, hintP]
      have hX1 : X 1 0 + X 1 1 = 2 := by norm_num [X]
      linarith [h_es_nonneg 1]
    have hsum_const : (fun ω ↦ ∑ b : Fin 2, X b ω) = fun _ ↦ (2 : ℝ) := by
      ext ω
      fin_cases ω <;> norm_num [Fin.sum_univ_two, X]
    rw [coalitionDispersionReduction_apply, Fin.sum_univ_two, hsum_const,
      cvarDeviation_const hq 2, sub_zero]
    linarith

end CVaRDispersion

end Papers.arxiv_2407_10144
