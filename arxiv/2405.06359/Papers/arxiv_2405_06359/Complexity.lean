module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Bin Xu, Zhu-Jun Zheng, Zheng Zheng,
   "Quantum Krylov-Subspace Method Based Linear Solver", arXiv:2405.06359,
   https://arxiv.org/abs/2405.06359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Query Complexity, Gate Complexity, and Term-Count Analysis for `arXiv:2405.06359`

This module formalizes the asymptotic complexity derivations from Rui-Bin Xu, Zhu-Jun Zheng,
and Zheng Zheng, *Quantum Krylov-Subspace Method Based Linear Solver* (`arXiv:2405.06359`):
the Fourier-approach term-count remark (`main.tex:65,131-133`), the LCU query complexity
(`main.tex:204-221`, Eq. (15)), and the LCU gate complexity (`main.tex:223-268`, Eqs. (16)–(19)
and Table 1).

## Main definitions

* `Papers.arxiv_2405_06359.simQueryCost`: single-simulation query cost
  $d t \log(t / \epsilon')$ (`main.tex:212`).
* `Papers.arxiv_2405_06359.lcuQueryCost`: total LCU query cost $R \cdot d \tau_{\max}
  \log(\tau_{\max} / \epsilon')$ (`main.tex:219`).
* `Papers.arxiv_2405_06359.binaryEvolutionSum`: geometric sum
  $\sum_{r=0}^{m-1} (d \cdot 2^r \tau + 1)$ of controlled-evolution weights (`main.tex:226,255`).
* `Papers.arxiv_2405_06359.simGateCost` and `Papers.arxiv_2405_06359.selectGateCost`:
  single-simulation and summed controlled-evolution gate cost (`main.tex:229,255-260`).

## Main results

* `Papers.arxiv_2405_06359.fourier_term_count_bounds` and
  `Papers.arxiv_2405_06359.fourier_term_count_isTheta`: the Fourier approximation sum uses
  $J(2K + 1) = \Theta((\kappa^2/\epsilon)\log^2(\kappa/\epsilon))$ terms (`main.tex:65,132`).
* `Papers.arxiv_2405_06359.lcuQueryCost_general_bound` and
  `Papers.arxiv_2405_06359.lcuQueryCost_of_unit_l1_bound`: general $c$-parametric and
  $c = O(1)$ query complexity bounds, recovering $O(d \kappa \log(1/\epsilon)\log(\kappa/\epsilon))$
  (`main.tex:219`).
* `Papers.arxiv_2405_06359.binaryEvolutionSum_eq` and
  `Papers.arxiv_2405_06359.selectGateCost_intermediate_bound`: exact geometric summation
  yielding the intermediate gate bound (`main.tex:260`).
* `Papers.arxiv_2405_06359.gate_complexity_repaired_bound`: sharp substituted gate complexity
  $O(d \kappa \log(1/\epsilon)\log(\kappa/\epsilon)(\log N + \log^{2.5}(\kappa/\epsilon)))$.
* `Papers.arxiv_2405_06359.gate_complexity_dropped_kappa_counterexample`: refutes dropping
  $\kappa$ from $\log(\tau_{\max}/\bar{\epsilon})$ in `main.tex:265` and Table 1.
-/

public section

namespace Papers.arxiv_2405_06359

section Definitions

/-- Single-simulation query cost `d * t * log (t / ε')` from Berry et al. after normalizing
`‖H‖_max ≤ ‖H‖ ≤ 1` (`main.tex:212`). -/
noncomputable def simQueryCost (d t ε' : ℝ) : ℝ :=
  d * t * Real.log (t / ε')

/-- Total LCU query cost across `R` amplitude-amplification repetitions using upper bound `τMax`
and per-simulation error `ε'` (`main.tex:216-219`). -/
noncomputable def lcuQueryCost (R d τMax ε' : ℝ) : ℝ :=
  R * simQueryCost d τMax ε'

/-- Sum `∑_{r=0}^{m-1} (d * 2^r * τ + 1)` over the `m` binary-controlled evolutions
`{c-e^{-i H 2^r τ}}_{r=0}^{m-1}` (`main.tex:226,255-260`). -/
noncomputable def binaryEvolutionSum (d τ : ℝ) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range m, (d * ((2 : ℝ) ^ r * τ) + 1)

/-- Single-simulation gate cost `(d * t + 1) * (log N + log^{5/2}(τMax / εBar)) * log(τMax / εBar)`
(`main.tex:229,255`). -/
noncomputable def simGateCost (N d t τMax εBar : ℝ) : ℝ :=
  (d * t + 1) *
    (Real.log N + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) *
    Real.log (τMax / εBar)

/-- Total gate cost of implementing `U` by summing `simGateCost` over `t = 2^r τ`
for `r = 0, ..., m - 1` (`main.tex:257-260`). -/
noncomputable def selectGateCost (N d τ : ℝ) (m : ℕ) (τMax εBar : ℝ) : ℝ :=
  ∑ r ∈ Finset.range m, simGateCost N d ((2 : ℝ) ^ r * τ) τMax εBar

/-- Intermediate gate complexity expression before substituting `τMax` and `εBar`
(`main.tex:260`). -/
noncomputable def intermediateGateExpr (N d κ ε τMax εBar : ℝ) : ℝ :=
  (d * κ * Real.log (1 / ε)) *
    (Real.log N + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) *
    Real.log (τMax / εBar)

/-- Paper's stated final gate complexity expression with `κ` dropped from the inner logarithms
(`main.tex:265`, Table 1). -/
noncomputable def paperStatedGateExpr (N d κ ε : ℝ) : ℝ :=
  (d * κ * (Real.log (1 / ε)) ^ 2) *
    (Real.log N + (Real.log (1 / ε)) ^ ((5 : ℝ) / 2))

end Definitions

section FourierTermCount

/-- Two-sided explicit bound on the number of terms `J * (2 * K + 1)` in the Fourier approach
Eq. (1) (`main.tex:65,132`). -/
theorem fourier_term_count_bounds {κ ε J K cJ₁ cJ₂ cK₁ cK₂ : ℝ}
    (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcJ₁ : 0 < cJ₁) (hcK₁ : 0 < cK₁) (hK1 : 1 ≤ K)
    (hJlo : cJ₁ * ((κ / ε) * Real.log (κ / ε)) ≤ J)
    (hJhi : J ≤ cJ₂ * ((κ / ε) * Real.log (κ / ε)))
    (hKlo : cK₁ * (κ * Real.log (κ / ε)) ≤ K)
    (hKhi : K ≤ cK₂ * (κ * Real.log (κ / ε))) :
    (2 * cJ₁ * cK₁) * ((κ ^ 2 / ε) * (Real.log (κ / ε)) ^ 2) ≤ J * (2 * K + 1) ∧
    J * (2 * K + 1) ≤ (3 * cJ₂ * cK₂) * ((κ ^ 2 / ε) * (Real.log (κ / ε)) ^ 2) := by
  have hratio : 1 < κ / ε := (one_lt_div hε0).mpr (lt_of_lt_of_le hε1 hκ)
  have hlog_pos : 0 < Real.log (κ / ε) := Real.log_pos hratio
  have hJpos : 0 ≤ J := by
    have : 0 < cJ₁ * ((κ / ε) * Real.log (κ / ε)) := by positivity
    linarith
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hlo : (2 * cJ₁ * cK₁) * ((κ ^ 2 / ε) * (Real.log (κ / ε)) ^ 2) ≤ J * (2 * K + 1) := by
    have h1 : 2 * (cK₁ * (κ * Real.log (κ / ε))) ≤ 2 * K + 1 := by linarith
    have h2 : cJ₁ * ((κ / ε) * Real.log (κ / ε)) * (2 * (cK₁ * (κ * Real.log (κ / ε)))) ≤
        J * (2 * K + 1) := by
      gcongr
    calc
      (2 * cJ₁ * cK₁) * ((κ ^ 2 / ε) * (Real.log (κ / ε)) ^ 2)
        = cJ₁ * ((κ / ε) * Real.log (κ / ε)) * (2 * (cK₁ * (κ * Real.log (κ / ε)))) := by ring
      _ ≤ J * (2 * K + 1) := h2
  have hhi : J * (2 * K + 1) ≤ (3 * cJ₂ * cK₂) * ((κ ^ 2 / ε) * (Real.log (κ / ε)) ^ 2) := by
    have h1 : 2 * K + 1 ≤ 3 * (cK₂ * (κ * Real.log (κ / ε))) := by linarith
    have hJhi_nonneg : 0 ≤ cJ₂ * ((κ / ε) * Real.log (κ / ε)) := hJpos.trans hJhi
    have h2 : J * (2 * K + 1) ≤
        (cJ₂ * ((κ / ε) * Real.log (κ / ε))) * (3 * (cK₂ * (κ * Real.log (κ / ε)))) := by
      gcongr
    calc
      J * (2 * K + 1)
        ≤ (cJ₂ * ((κ / ε) * Real.log (κ / ε))) * (3 * (cK₂ * (κ * Real.log (κ / ε)))) := h2
      _ = (3 * cJ₂ * cK₂) * ((κ ^ 2 / ε) * (Real.log (κ / ε)) ^ 2) := by ring
  exact ⟨hlo, hhi⟩

/-- Asymptotic `Θ` formulation of the Fourier-approach term count `J * (2 * K + 1)`
(`main.tex:65,132`). -/
theorem fourier_term_count_isTheta {α : Type*} {l : Filter α}
    {κ ε J K : α → ℝ}
    (hJ : J =Θ[l] fun a ↦ (κ a / ε a) * Real.log (κ a / ε a))
    (hK : K =Θ[l] fun a ↦ κ a * Real.log (κ a / ε a))
    (hK1 : ∀ᶠ a in l, 1 ≤ K a) :
    (fun a ↦ J a * (2 * K a + 1)) =Θ[l]
      fun a ↦ (κ a ^ 2 / ε a) * (Real.log (κ a / ε a)) ^ 2 := by
  have h2K1 : (fun a ↦ 2 * K a + 1) =Θ[l] K := by
    refine ⟨Asymptotics.IsBigOWith.isBigO (c := 3) ?_,
      Asymptotics.IsBigOWith.isBigO (c := (2 : ℝ)⁻¹) ?_⟩
    · rw [Asymptotics.isBigOWith_iff]
      filter_upwards [hK1] with a ha
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [Asymptotics.isBigOWith_iff]
      filter_upwards [hK1] with a ha
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      linarith
  have hprod := hJ.mul (h2K1.trans hK)
  have heq : (fun a ↦ (κ a / ε a) * Real.log (κ a / ε a) * (κ a * Real.log (κ a / ε a))) =
      fun a ↦ (κ a ^ 2 / ε a) * (Real.log (κ a / ε a)) ^ 2 := by
    funext a
    ring
  rwa [heq] at hprod

end FourierTermCount

section LogHelpers

/-- Elementary bound `log x ≤ x` for all `x > 0`. -/
private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- For `κ ≥ 1` and `0 < ε ≤ e⁻¹`, we have `1 ≤ log (1 / ε) ≤ log (κ / ε)`. -/
private lemma one_le_log_inv_le_log_div {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε)
    (hεe : ε ≤ Real.exp (-1)) :
    1 ≤ Real.log (1 / ε) ∧ Real.log (1 / ε) ≤ Real.log (κ / ε) := by
  have hinv_ge : Real.exp 1 ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    have hmul : Real.exp 1 * ε ≤ Real.exp 1 * Real.exp (-1) :=
      mul_le_mul_of_nonneg_left hεe (Real.exp_pos 1).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have h1 : 1 ≤ Real.log (1 / ε) := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 1) hinv_ge
  have h2 : Real.log (1 / ε) ≤ Real.log (κ / ε) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hκ hε0.le)
  exact ⟨h1, h2⟩

/-- Bound `log (A * (κ * log (1 / ε)) / ε) ≤ (log A + 2) * log (κ / ε)` for `A ≥ 1`, `κ ≥ 1`,
and `0 < ε ≤ e⁻¹`. -/
private lemma log_mul_kappa_log_inv_div_le {A κ ε : ℝ}
    (hA : 1 ≤ A) (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hεe : ε ≤ Real.exp (-1)) :
    Real.log (A * (κ * Real.log (1 / ε)) / ε) ≤ (Real.log A + 2) * Real.log (κ / ε) := by
  have ⟨hlog1, hlog1_le⟩ := one_le_log_inv_le_log_div hκ hε0 hεe
  have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le zero_lt_one hlog1
  have hlogκ_ge1 : 1 ≤ Real.log (κ / ε) := le_trans hlog1 hlog1_le
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hsplit : A * (κ * Real.log (1 / ε)) / ε = A * ((κ / ε) * Real.log (1 / ε)) := by ring
  rw [hsplit, Real.log_mul hApos.ne' (by positivity),
    Real.log_mul (by positivity) hlog_pos.ne']
  have hloglog : Real.log (Real.log (1 / ε)) ≤ Real.log (κ / ε) :=
    (log_le_self_of_pos hlog_pos).trans hlog1_le
  have hlogA_nonneg : 0 ≤ Real.log A := Real.log_nonneg hA
  nlinarith

end LogHelpers

section QueryComplexity

/-- General `c`- and `R`-parametric query complexity upper bound derived from Berry et al.'s
Hamiltonian-simulation bound `O(d t log(t / ε'))` (`main.tex:212-219`). -/
theorem lcuQueryCost_general_bound {R c d κ ε τMax ε' Cτ Cε : ℝ}
    (hR : 0 < R) (hc : 1 ≤ c) (hd : 0 < d) (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hεe : ε ≤ Real.exp (-1))
    (hCτ : 1 ≤ Cτ) (hCε0 : 0 < Cε) (hCε1 : Cε ≤ 1)
    (hτpos : 0 < τMax) (hτhi : τMax ≤ Cτ * (κ * Real.log (1 / ε)))
    (hε'pos : 0 < ε') (hε'lo : Cε * (ε / c) ≤ ε') :
    lcuQueryCost R d τMax ε' ≤
      Cτ * (Real.log (Cτ / Cε) + 2) *
        (R * d * κ * Real.log (1 / ε) * (Real.log (κ / ε) + Real.log c)) := by
  have ⟨hlog1, hlog1_le⟩ := one_le_log_inv_le_log_div hκ hε0 hεe
  have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le zero_lt_one hlog1
  have hlogκ_ge1 : 1 ≤ Real.log (κ / ε) := le_trans hlog1 hlog1_le
  have hCτ_div_Cε : 1 ≤ Cτ / Cε := (one_le_div hCε0).mpr (le_trans hCε1 hCτ)
  have hratio_le : τMax / ε' ≤ ((Cτ / Cε) * c) * (κ * Real.log (1 / ε)) / ε := by
    have h1 : τMax / ε' ≤ (Cτ * (κ * Real.log (1 / ε))) / (Cε * (ε / c)) :=
      div_le_div₀ (by positivity) hτhi (by positivity) hε'lo
    have h2 : (Cτ * (κ * Real.log (1 / ε))) / (Cε * (ε / c)) =
        ((Cτ / Cε) * c) * (κ * Real.log (1 / ε)) / ε := by
      field_simp [hCε0.ne', hε0.ne', (lt_of_lt_of_le zero_lt_one hc).ne']
    linarith
  have hlog_le : Real.log (τMax / ε') ≤
      (Real.log (Cτ / Cε) + 2) * (Real.log (κ / ε) + Real.log c) := by
    have h1 : Real.log (τMax / ε') ≤ Real.log (((Cτ / Cε) * c) * (κ * Real.log (1 / ε)) / ε) :=
      Real.log_le_log (by positivity) hratio_le
    have hsplit : ((Cτ / Cε) * c) * (κ * Real.log (1 / ε)) / ε =
        c * ((Cτ / Cε) * (κ * Real.log (1 / ε)) / ε) := by ring
    rw [hsplit, Real.log_mul (by positivity) (by positivity)] at h1
    have h2 := log_mul_kappa_log_inv_div_le hCτ_div_Cε hκ hε0 hεe
    have hlogC : 0 ≤ Real.log (Cτ / Cε) := Real.log_nonneg hCτ_div_Cε
    have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
    nlinarith
  have hlog_rhs_nonneg : 0 ≤ (Real.log (Cτ / Cε) + 2) * (Real.log (κ / ε) + Real.log c) := by
    have hlogC : 0 ≤ Real.log (Cτ / Cε) := Real.log_nonneg hCτ_div_Cε
    have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
    positivity
  unfold lcuQueryCost simQueryCost
  calc
    R * (d * τMax * Real.log (τMax / ε'))
      ≤ R * (d * τMax * ((Real.log (Cτ / Cε) + 2) * (Real.log (κ / ε) + Real.log c))) := by
        gcongr
    _ ≤ R * (d * (Cτ * (κ * Real.log (1 / ε))) *
          ((Real.log (Cτ / Cε) + 2) * (Real.log (κ / ε) + Real.log c))) := by
        gcongr
    _ = Cτ * (Real.log (Cτ / Cε) + 2) *
          (R * d * κ * Real.log (1 / ε) * (Real.log (κ / ε) + Real.log c)) := by
        ring

/-- Query complexity `O(d κ log(1/ε) log(κ/ε))` (Eq. (15), `main.tex:219`) under the paper's
bounded-`c` regime `c ≤ Cc` and `R ≤ CR * c`. -/
theorem lcuQueryCost_of_unit_l1_bound {R c d κ ε τMax ε' Cτ Cε Cc CR : ℝ}
    (hR : 0 < R) (hc1 : 1 ≤ c) (hchi : c ≤ Cc) (hRhi : R ≤ CR * c)
    (hd : 0 < d) (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hεe : ε ≤ Real.exp (-1))
    (hCτ : 1 ≤ Cτ) (hCε0 : 0 < Cε) (hCε1 : Cε ≤ 1)
    (hτpos : 0 < τMax) (hτhi : τMax ≤ Cτ * (κ * Real.log (1 / ε)))
    (hε'pos : 0 < ε') (hε'lo : Cε * (ε / c) ≤ ε') :
    lcuQueryCost R d τMax ε' ≤
      (CR * Cc * Cτ * (Real.log (Cτ / Cε) + 2) * (1 + Real.log Cc)) *
        (d * κ * Real.log (1 / ε) * Real.log (κ / ε)) := by
  have hgen := lcuQueryCost_general_bound hR hc1 hd hκ hε0 hεe hCτ hCε0 hCε1 hτpos hτhi hε'pos hε'lo
  have ⟨hlog1, hlog1_le⟩ := one_le_log_inv_le_log_div hκ hε0 hεe
  have hlogκ_ge1 : 1 ≤ Real.log (κ / ε) := le_trans hlog1 hlog1_le
  have hCc_ge1 : 1 ≤ Cc := le_trans hc1 hchi
  have hCR_pos : 0 < CR := by
    have : 0 < CR * c := lt_of_lt_of_le hR hRhi
    have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
    nlinarith
  have hR_le : R ≤ CR * Cc := hRhi.trans (mul_le_mul_of_nonneg_left hchi hCR_pos.le)
  have hlogc_le : Real.log c ≤ Real.log Cc := Real.log_le_log (by positivity) hchi
  have hsum_le : Real.log (κ / ε) + Real.log c ≤ (1 + Real.log Cc) * Real.log (κ / ε) := by
    have hlogCc_nonneg : 0 ≤ Real.log Cc := Real.log_nonneg hCc_ge1
    nlinarith
  have hCτ_div_Cε : 1 ≤ Cτ / Cε := (one_le_div hCε0).mpr (le_trans hCε1 hCτ)
  have hcoeff_nonneg : 0 ≤ Cτ * (Real.log (Cτ / Cε) + 2) := by
    have : 0 ≤ Real.log (Cτ / Cε) := Real.log_nonneg hCτ_div_Cε
    positivity
  calc
    lcuQueryCost R d τMax ε'
      ≤ Cτ * (Real.log (Cτ / Cε) + 2) *
          (R * d * κ * Real.log (1 / ε) * (Real.log (κ / ε) + Real.log c)) := hgen
    _ ≤ Cτ * (Real.log (Cτ / Cε) + 2) *
          ((CR * Cc) * d * κ * Real.log (1 / ε) * ((1 + Real.log Cc) * Real.log (κ / ε))) := by
        have hpos1 : 0 ≤ d * κ * Real.log (1 / ε) := by positivity
        have hpos2 : 0 ≤ Real.log (κ / ε) + Real.log c := by
          have : 0 ≤ Real.log c := Real.log_nonneg hc1
          linarith
        have h1 : R * (d * κ * Real.log (1 / ε)) * (Real.log (κ / ε) + Real.log c) ≤
            (CR * Cc) * (d * κ * Real.log (1 / ε)) * ((1 + Real.log Cc) * Real.log (κ / ε)) := by
          gcongr
        have h2 : R * d * κ * Real.log (1 / ε) * (Real.log (κ / ε) + Real.log c) ≤
            (CR * Cc) * d * κ * Real.log (1 / ε) * ((1 + Real.log Cc) * Real.log (κ / ε)) := by
          linarith [show R * (d * κ * Real.log (1 / ε)) * (Real.log (κ / ε) + Real.log c) =
              R * d * κ * Real.log (1 / ε) * (Real.log (κ / ε) + Real.log c) by ring,
            show (CR * Cc) * (d * κ * Real.log (1 / ε)) * ((1 + Real.log Cc) * Real.log (κ / ε)) =
              (CR * Cc) * d * κ * Real.log (1 / ε) * ((1 + Real.log Cc) * Real.log (κ / ε)) by ring]
        exact mul_le_mul_of_nonneg_left h2 hcoeff_nonneg
    _ = (CR * Cc * Cτ * (Real.log (Cτ / Cε) + 2) * (1 + Real.log Cc)) *
          (d * κ * Real.log (1 / ε) * Real.log (κ / ε)) := by
        ring

end QueryComplexity

section GateComplexity

/-- Exact geometric summation `∑_{r=0}^{m-1} (d * 2^r * τ + 1) = d * (2^m - 1) * τ + m`
(`main.tex:255-260`). -/
theorem binaryEvolutionSum_eq (d τ : ℝ) (m : ℕ) :
    binaryEvolutionSum d τ m = d * (((2 : ℝ) ^ m - 1) * τ) + (m : ℝ) := by
  unfold binaryEvolutionSum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  congr 1
  have hgeom : ∑ r ∈ Finset.range m, (2 : ℝ) ^ r = (2 : ℝ) ^ m - 1 := by
    have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) m
    linarith
  calc
    ∑ r ∈ Finset.range m, d * ((2 : ℝ) ^ r * τ)
      = d * ((∑ r ∈ Finset.range m, (2 : ℝ) ^ r) * τ) := by
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = d * (((2 : ℝ) ^ m - 1) * τ) := by rw [hgeom]

/-- Exact factored form of `selectGateCost` (`main.tex:257-260`). -/
theorem selectGateCost_eq (N d τ : ℝ) (m : ℕ) (τMax εBar : ℝ) :
    selectGateCost N d τ m τMax εBar =
      (d * (((2 : ℝ) ^ m - 1) * τ) + (m : ℝ)) *
        (Real.log N + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) *
        Real.log (τMax / εBar) := by
  unfold selectGateCost simGateCost
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  change binaryEvolutionSum d τ m * _ * _ = _
  rw [binaryEvolutionSum_eq]

/-- Intermediate gate complexity bound (Eq. (18), `main.tex:260`) obtained by summing
Eq. (17) over the `m` binary-controlled evolutions. -/
theorem selectGateCost_intermediate_bound {N d κ ε τ τMax εBar Cτ Cm : ℝ} {m : ℕ}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hεe : ε ≤ Real.exp (-1))
    (hCm : 0 ≤ Cm)
    (hτMax_eq : ((2 : ℝ) ^ m - 1) * τ = τMax)
    (hτhi : τMax ≤ Cτ * (κ * Real.log (1 / ε)))
    (hmhi : (m : ℝ) ≤ Cm * Real.log (κ * Real.log (1 / ε)))
    (hratio : 1 ≤ τMax / εBar) :
    selectGateCost N d τ m τMax εBar ≤
      (Cτ + Cm) * intermediateGateExpr N d κ ε τMax εBar := by
  have ⟨hlog1, _⟩ := one_le_log_inv_le_log_div hκ hε0 hεe
  have hκlog_pos : 0 < κ * Real.log (1 / ε) := by positivity
  have hm_le : (m : ℝ) ≤ Cm * (d * κ * Real.log (1 / ε)) := by
    have h1 : Real.log (κ * Real.log (1 / ε)) ≤ κ * Real.log (1 / ε) :=
      log_le_self_of_pos hκlog_pos
    have h2 : κ * Real.log (1 / ε) ≤ d * κ * Real.log (1 / ε) := by
      have : 1 * (κ * Real.log (1 / ε)) ≤ d * (κ * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_right hd hκlog_pos.le
      linarith
    exact hmhi.trans (mul_le_mul_of_nonneg_left (h1.trans h2) hCm)
  have hsum_le : d * τMax + (m : ℝ) ≤ (Cτ + Cm) * (d * κ * Real.log (1 / ε)) := by
    have h1 : d * τMax ≤ Cτ * (d * κ * Real.log (1 / ε)) := by
      have := mul_le_mul_of_nonneg_left hτhi (by linarith : (0 : ℝ) ≤ d)
      linarith
    linarith
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlogr_nonneg : 0 ≤ Real.log (τMax / εBar) := Real.log_nonneg hratio
  have hfactor_nonneg :
      0 ≤ (Real.log N + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar) := by
    positivity
  rw [selectGateCost_eq, hτMax_eq]
  unfold intermediateGateExpr
  calc
    (d * τMax + (m : ℝ)) *
        (Real.log N + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar)
      = (d * τMax + (m : ℝ)) *
          ((Real.log N + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar)) := by
        ring
    _ ≤ ((Cτ + Cm) * (d * κ * Real.log (1 / ε))) *
          ((Real.log N + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar)) := by
        exact mul_le_mul_of_nonneg_right hsum_le hfactor_nonneg
    _ = (Cτ + Cm) *
          ((d * κ * Real.log (1 / ε)) *
            (Real.log N + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar)) := by
        ring

/-- Repaired substituted gate complexity bound (`main.tex:260,265`, Formalization Note 4):
substituting `τMax ≤ Cτ κ log(1/ε)` and `εBar ≥ CεBar ε / (c * max 1 (log(κ log(1/ε))))`
into `intermediateGateExpr` preserves `log(κ/ε)` in both inner logarithmic factors. -/
theorem gate_complexity_repaired_bound {N d κ ε τMax εBar c Cτ CεBar Cc : ℝ}
    (hN : 1 ≤ N) (hd : 0 < d) (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hεe : ε ≤ Real.exp (-1))
    (hc1 : 1 ≤ c) (hchi : c ≤ Cc)
    (hCτ : 1 ≤ Cτ) (hCεBar0 : 0 < CεBar) (hCεBar1 : CεBar ≤ 1)
    (hτpos : 0 < τMax) (hτhi : τMax ≤ Cτ * (κ * Real.log (1 / ε)))
    (hεBarpos : 0 < εBar)
    (hεBarlo : CεBar * (ε / (c * max 1 (Real.log (κ * Real.log (1 / ε))))) ≤ εBar)
    (hratio : 1 ≤ τMax / εBar) :
    ∃ K > 0, K = (Real.log (2 * Cτ * Cc / CεBar) + 3) ^ ((7 : ℝ) / 2) ∧
      intermediateGateExpr N d κ ε τMax εBar ≤
        K * ((d * κ * Real.log (1 / ε) * Real.log (κ / ε)) *
          (Real.log N + (Real.log (κ / ε)) ^ ((5 : ℝ) / 2))) := by
  have ⟨hlog1, hlog1_le⟩ := one_le_log_inv_le_log_div hκ hε0 hεe
  have hlogκ_ge1 : 1 ≤ Real.log (κ / ε) := le_trans hlog1 hlog1_le
  have hCc_ge1 : 1 ≤ Cc := le_trans hc1 hchi
  have hlog_κlog_le : max 1 (Real.log (κ * Real.log (1 / ε))) ≤ 2 * Real.log (κ / ε) := by
    refine max_le (by linarith) ?_
    have hsplit : Real.log (κ * Real.log (1 / ε)) =
        Real.log κ + Real.log (Real.log (1 / ε)) :=
      Real.log_mul (by positivity) (by positivity)
    have h1 : Real.log κ ≤ Real.log (κ / ε) := by
      refine Real.log_le_log (by positivity) ?_
      rw [le_div_iff₀ hε0]
      have hεlt1 : ε ≤ 1 := hεe.trans (by rw [Real.exp_le_one_iff]; linarith)
      nlinarith
    have h2 : Real.log (Real.log (1 / ε)) ≤ Real.log (κ / ε) :=
      (log_le_self_of_pos (by positivity)).trans hlog1_le
    linarith
  have hL_ge1 : 1 ≤ Real.log (2 * Cτ * Cc / CεBar) + 3 := by
    have harg : 1 ≤ 2 * Cτ * Cc / CεBar := by
      rw [one_le_div hCεBar0]
      nlinarith
    linarith [Real.log_nonneg harg]
  set L : ℝ := Real.log (2 * Cτ * Cc / CεBar) + 3
  have hlog_ratio_le : Real.log (τMax / εBar) ≤ L * Real.log (κ / ε) := by
    have hmax_pos : 0 < max 1 (Real.log (κ * Real.log (1 / ε))) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hfrac : τMax / εBar ≤
        (2 * Cτ * Cc / CεBar) * ((κ / ε) * Real.log (1 / ε) * Real.log (κ / ε)) := by
      have h1 : τMax / εBar ≤
          (Cτ * (κ * Real.log (1 / ε))) /
            (CεBar * (ε / (c * max 1 (Real.log (κ * Real.log (1 / ε)))))) :=
        div_le_div₀ (by positivity) hτhi (by positivity) hεBarlo
      have h2 : (Cτ * (κ * Real.log (1 / ε))) /
            (CεBar * (ε / (c * max 1 (Real.log (κ * Real.log (1 / ε)))))) =
          (Cτ / CεBar) * (c * max 1 (Real.log (κ * Real.log (1 / ε)))) *
            ((κ / ε) * Real.log (1 / ε)) := by
        field_simp [hCεBar0.ne', hε0.ne', (lt_of_lt_of_le zero_lt_one hc1).ne', hmax_pos.ne']
      have h3 : c * max 1 (Real.log (κ * Real.log (1 / ε))) ≤ Cc * (2 * Real.log (κ / ε)) := by
        gcongr
      have h4 : (Cτ / CεBar) * (c * max 1 (Real.log (κ * Real.log (1 / ε)))) *
            ((κ / ε) * Real.log (1 / ε)) ≤
          (Cτ / CεBar) * (Cc * (2 * Real.log (κ / ε))) * ((κ / ε) * Real.log (1 / ε)) := by
        gcongr
      calc
        τMax / εBar ≤ _ := h1
        _ = _ := h2
        _ ≤ _ := h4
        _ = (2 * Cτ * Cc / CεBar) * ((κ / ε) * Real.log (1 / ε) * Real.log (κ / ε)) := by ring
    have hlog1' := Real.log_le_log (by positivity) hfrac
    have hlog_expand :
        Real.log ((2 * Cτ * Cc / CεBar) * ((κ / ε) * Real.log (1 / ε) * Real.log (κ / ε))) =
        Real.log (2 * Cτ * Cc / CεBar) + Real.log (κ / ε) +
          Real.log (Real.log (1 / ε)) + Real.log (Real.log (κ / ε)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hlog_expand] at hlog1'
    have hb1 : Real.log (Real.log (1 / ε)) ≤ Real.log (κ / ε) :=
      (log_le_self_of_pos (by positivity)).trans hlog1_le
    have hb2 : Real.log (Real.log (κ / ε)) ≤ Real.log (κ / ε) :=
      log_le_self_of_pos (by positivity)
    have hlog_const_nonneg : 0 ≤ Real.log (2 * Cτ * Cc / CεBar) := by
      apply Real.log_nonneg
      rw [one_le_div hCεBar0]
      nlinarith
    change Real.log (τMax / εBar) ≤ (Real.log (2 * Cτ * Cc / CεBar) + 3) * Real.log (κ / ε)
    nlinarith
  refine ⟨L ^ ((7 : ℝ) / 2), by positivity, rfl, ?_⟩
  have hlogr_nonneg : 0 ≤ Real.log (τMax / εBar) := Real.log_nonneg hratio
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg hN
  have hpow52 : (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2) ≤
      L ^ ((5 : ℝ) / 2) * (Real.log (κ / ε)) ^ ((5 : ℝ) / 2) := by
    calc
      (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)
        ≤ (L * Real.log (κ / ε)) ^ ((5 : ℝ) / 2) :=
          Real.rpow_le_rpow hlogr_nonneg hlog_ratio_le (by norm_num)
      _ = L ^ ((5 : ℝ) / 2) * (Real.log (κ / ε)) ^ ((5 : ℝ) / 2) :=
          Real.mul_rpow (by linarith) (by linarith)
  have hL52_ge1 : 1 ≤ L ^ ((5 : ℝ) / 2) := Real.one_le_rpow hL_ge1 (by norm_num)
  have hinner : Real.log N + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2) ≤
      L ^ ((5 : ℝ) / 2) * (Real.log N + (Real.log (κ / ε)) ^ ((5 : ℝ) / 2)) := by
    have : Real.log N ≤ L ^ ((5 : ℝ) / 2) * Real.log N := by nlinarith
    linarith
  have hL_rpow : L ^ ((5 : ℝ) / 2) * L = L ^ ((7 : ℝ) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add (by linarith)]
    norm_num
  unfold intermediateGateExpr
  have hpref_nonneg : 0 ≤ d * κ * Real.log (1 / ε) := by positivity
  calc
    (d * κ * Real.log (1 / ε)) *
        (Real.log N + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar)
      ≤ (d * κ * Real.log (1 / ε)) *
          (L ^ ((5 : ℝ) / 2) * (Real.log N + (Real.log (κ / ε)) ^ ((5 : ℝ) / 2))) *
          (L * Real.log (κ / ε)) := by
        gcongr
    _ = (L ^ ((5 : ℝ) / 2) * L) *
          ((d * κ * Real.log (1 / ε) * Real.log (κ / ε)) *
            (Real.log N + (Real.log (κ / ε)) ^ ((5 : ℝ) / 2))) := by
        ring
    _ = L ^ ((7 : ℝ) / 2) *
          ((d * κ * Real.log (1 / ε) * Real.log (κ / ε)) *
            (Real.log N + (Real.log (κ / ε)) ^ ((5 : ℝ) / 2))) := by
        rw [hL_rpow]

/-- Counterexample showing that dropping `κ` from `log(τMax / εBar)` in `main.tex:265` and
Table 1 fails uniformly in `κ` at fixed `d = 1`, `N = 2`, `ε = 1/4` (Formalization Note 4). -/
theorem gate_complexity_dropped_kappa_counterexample :
    ¬ ∃ C : ℝ, ∀ κ : ℝ, 1 ≤ κ →
      let d : ℝ := 1
      let N : ℝ := 2
      let ε : ℝ := (1 : ℝ) / 4
      let τMax : ℝ := κ * Real.log (1 / ε)
      let εBar : ℝ := ε / max 1 (Real.log (κ * Real.log (1 / ε)))
      intermediateGateExpr N d κ ε τMax εBar ≤ C * paperStatedGateExpr N d κ ε := by
  rintro ⟨C, hC⟩
  set ε : ℝ := (1 : ℝ) / 4
  have hlog4_pos : 0 < Real.log (1 / ε) := by
    apply Real.log_pos
    norm_num [ε]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B : ℝ := max 0 C * (Real.log (1 / ε) * (Real.log 2 + (Real.log (1 / ε)) ^ ((5 : ℝ) / 2)))
  set κ : ℝ := max 1 (Real.exp (B / Real.log 2 + 1))
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκ_exp : Real.exp (B / Real.log 2 + 1) ≤ κ := le_max_right _ _
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hspec := hC κ hκ1
  dsimp only at hspec
  set τMax : ℝ := κ * Real.log (1 / ε)
  set εBar : ℝ := ε / max 1 (Real.log (κ * Real.log (1 / ε)))
  have hmax_ge1 : 1 ≤ max 1 (Real.log (κ * Real.log (1 / ε))) := le_max_left _ _
  have hlog4_gt1 : 1 < Real.log (1 / ε) := by
    have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      have h1 : (2 : ℝ) / 3 ≤ Real.exp (-(1 / 3 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) h1
      rw [inv_inv] at h2
      linarith
    have hexp1_lt4 : Real.exp 1 < 4 := by
      have hcube : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hcube]
      have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_third 3
      linarith [show (3 / 2 : ℝ) ^ 3 < 4 by norm_num]
    have h1 : (1 : ℝ) / ε = 4 := by norm_num [ε]
    rw [h1, ← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt4
  have hratio_ge_κ : κ ≤ τMax / εBar := by
    have hεpos : 0 < ε := by norm_num [ε]
    have hcalc : τMax / εBar =
        κ * (Real.log (1 / ε) * max 1 (Real.log (κ * Real.log (1 / ε))) / ε) := by
      simp only [τMax, εBar]
      field_simp [hεpos.ne', (lt_of_lt_of_le zero_lt_one hmax_ge1).ne']
    rw [hcalc]
    have hfac : 1 ≤ Real.log (1 / ε) * max 1 (Real.log (κ * Real.log (1 / ε))) / ε := by
      rw [one_le_div hεpos]
      have hprod : 1 ≤ Real.log (1 / ε) * max 1 (Real.log (κ * Real.log (1 / ε))) := by
        nlinarith
      linarith [show ε ≤ 1 by norm_num [ε]]
    nlinarith
  have hlog_ratio_gt : B / Real.log 2 + 1 ≤ Real.log (τMax / εBar) := by
    calc
      B / Real.log 2 + 1 = Real.log (Real.exp (B / Real.log 2 + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log κ := Real.log_le_log (Real.exp_pos _) hκ_exp
      _ ≤ Real.log (τMax / εBar) := Real.log_le_log hκ_pos hratio_ge_κ
  have hlog_ratio_nonneg : 0 ≤ Real.log (τMax / εBar) :=
    Real.log_nonneg (le_trans hκ1 hratio_ge_κ)
  have hpref_pos : 0 < 1 * κ * Real.log (1 / ε) := by positivity
  have hlhs_gt : B <
      (Real.log 2 + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar) := by
    have hrpow_nonneg : 0 ≤ (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2) :=
      Real.rpow_nonneg hlog_ratio_nonneg _
    have h1 : Real.log 2 * (B / Real.log 2 + 1) ≤
        (Real.log 2 + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ratio_gt hlog2_pos.le
      nlinarith
    have h2 : Real.log 2 * (B / Real.log 2 + 1) = B + Real.log 2 := by
      field_simp [hlog2_pos.ne']
    linarith
  unfold intermediateGateExpr paperStatedGateExpr at hspec
  have hrhs_le : C * ((1 * κ * Real.log (1 / ε) ^ 2) *
      (Real.log 2 + Real.log (1 / ε) ^ ((5 : ℝ) / 2))) ≤
      (1 * κ * Real.log (1 / ε)) * B := by
    have hpos : 0 ≤ Real.log (1 / ε) * (Real.log 2 + Real.log (1 / ε) ^ ((5 : ℝ) / 2)) := by
      positivity
    have hCle : C ≤ max 0 C := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hCle (mul_nonneg hpref_pos.le hpos)
    have hEq1 : C * ((1 * κ * Real.log (1 / ε) ^ 2) *
        (Real.log 2 + Real.log (1 / ε) ^ ((5 : ℝ) / 2))) =
        C * ((1 * κ * Real.log (1 / ε)) *
          (Real.log (1 / ε) * (Real.log 2 + Real.log (1 / ε) ^ ((5 : ℝ) / 2)))) := by ring
    have hEq2 : max 0 C * ((1 * κ * Real.log (1 / ε)) *
        (Real.log (1 / ε) * (Real.log 2 + Real.log (1 / ε) ^ ((5 : ℝ) / 2)))) =
        (1 * κ * Real.log (1 / ε)) * B := by
      simp only [B]
      ring
    linarith
  have hstrict : (1 * κ * Real.log (1 / ε)) * B <
      (1 * κ * Real.log (1 / ε)) *
        ((Real.log 2 + (Real.log (τMax / εBar)) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar)) :=
    mul_lt_mul_of_pos_left hlhs_gt hpref_pos
  have hlhs_assoc : (1 * κ * Real.log (1 / ε)) *
      (Real.log 2 + Real.log (τMax / εBar) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar) =
      (1 * κ * Real.log (1 / ε)) *
        ((Real.log 2 + Real.log (τMax / εBar) ^ ((5 : ℝ) / 2)) * Real.log (τMax / εBar)) := by
    ring
  linarith

end GateComplexity

end Papers.arxiv_2405_06359
