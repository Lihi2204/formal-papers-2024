module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "A Decentralized Market Mechanism for Energy Communities under
   Operating Envelopes", arXiv:2402.17201 (v1), https://arxiv.org/abs/2402.17201v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17201.Model
public import Papers.arxiv_2402_17201.UtilityCalculus

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Community Demand Maps and Aggregate Renewable Thresholds

Unconstrained price-responsive member and aggregate demand maps, continuity and antitonicity,
strong-concavity unique optimality for uniform volumetric prices, and the four aggregate
renewable thresholds `σ_1 ≤ σ_2 ≤ σ_3 ≤ σ_4`, formalizing the demand-curve layer of Section III-A
of `arXiv:2402.17201v1` (`MktMech.tex`).

## Main declarations

- `EnergyCommunity.memberDemand`, `EnergyCommunity.aggDemand`: optimal clamped member and
  aggregate demand maps as functions of scalar volumetric price `μ`.
- `EnergyCommunity.isMaxOn_memberDemand`, `EnergyCommunity.eq_memberDemand_of_isMaxOn`:
  uniqueness and optimality of `memberDemand` on `𝒟_i`.
- `EnergyCommunity.maxMarg`: finite upper price saturating `aggDemand` at `aggDLo`.
- `EnergyCommunity.sigma1`, `EnergyCommunity.sigma2`, `EnergyCommunity.sigma3`,
  `EnergyCommunity.sigma4`: the four aggregate renewable thresholds.

## Source correspondence

- `MktMech.tex` §III-A (`\eqref{eq:PricingMechanism}`, thresholds `σ_1..σ_4`) and
  `appendixB_v2/MemberLem_v2.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_17201

open Set
open scoped Topology

namespace EnergyCommunity

section DemandAndThresholds

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

private lemma continuous_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun μ ↦ ∑ a ∈ s, f a μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hadd : Continuous (fun μ ↦ f a μ + ∑ b ∈ s, f b μ) := h1.add h2
    simpa only [Finset.sum_insert ha] using hadd

/-- Optimal member device bundle `[f_i(1 * μ)]_{d̲_i}^{d̄_i}` in `EuclideanSpace ℝ κ` at uniform
volumetric price `μ`. -/
noncomputable def memberDemand (i : ι) (μ : ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun k ↦ clampedInv (P.margUtil i k) (P.dLo i k) (P.dHi i k) μ

theorem memberDemand_def (i : ι) (μ : ℝ) :
    P.memberDemand i μ =
      WithLp.toLp 2 fun k ↦ clampedInv (P.margUtil i k) (P.dLo i k) (P.dHi i k) μ := by
  unfold memberDemand; rfl

@[simp, grind =]
theorem memberDemand_apply (i : ι) (μ : ℝ) (k : κ) :
    P.memberDemand i μ k = clampedInv (P.margUtil i k) (P.dLo i k) (P.dHi i k) μ := by
  rw [memberDemand_def]

theorem memberDemand_mem_memberBox (i : ι) (μ : ℝ) :
    P.memberDemand i μ ∈ P.memberBox i := by
  rw [mem_memberBox_iff]
  intro k
  rw [memberDemand_apply]
  exact clampedInv_mem_Icc (P.dLo_le_dHi i k)

theorem memberDemand_antitone_coord (i : ι) (k : κ) :
    Antitone (fun μ ↦ P.memberDemand i μ k) := by
  intro μ₁ μ₂ hμ
  dsimp only
  rw [memberDemand_apply, memberDemand_apply]
  exact clampedInv_antitone (P.margUtil i k) (P.dLo i k) (P.dHi i k) hμ

theorem totalCons_memberDemand_antitone (i : ι) :
    Antitone (fun μ ↦ totalCons (P.memberDemand i μ)) := by
  intro μ₁ μ₂ hμ
  dsimp only
  rw [totalCons_def, totalCons_def]
  exact Finset.sum_le_sum fun k _ ↦ P.memberDemand_antitone_coord i k hμ

theorem continuous_memberDemand_coord (i : ι) (k : κ) :
    Continuous (fun μ ↦ P.memberDemand i μ k) := by
  have heq : (fun μ ↦ P.memberDemand i μ k) =
      clampedInv (P.margUtil i k) (P.dLo i k) (P.dHi i k) := by
    ext μ; exact P.memberDemand_apply i μ k
  rw [heq]
  exact continuous_clampedInv (P.dLo_le_dHi i k) (P.modulus_pos i k)
    (P.strongConcaveOn_utility i k) (P.hasDerivAt_utility i k) (P.continuousOn_margUtil i k)

theorem continuous_totalCons_memberDemand (i : ι) :
    Continuous (fun μ ↦ totalCons (P.memberDemand i μ)) := by
  have heq : (fun μ ↦ totalCons (P.memberDemand i μ)) =
      fun μ ↦ ∑ k, P.memberDemand i μ k := by
    ext μ; exact totalCons_def _
  rw [heq]
  exact continuous_finset_sum_real Finset.univ _ fun k _ ↦ P.continuous_memberDemand_coord i k

/-- Strong-concavity quadratic gap at `P.memberDemand i μ` for `d ↦ U_i(d) - μ * 1ᵀ d` on
`𝒟_i`. -/
theorem sub_linear_le_sub_of_memberDemand {i : ι} {μ : ℝ} {d : EuclideanSpace ℝ κ}
    (hd : d ∈ P.memberBox i) :
    P.memberUtility i d - μ * totalCons d +
        ∑ k, P.modulus i k / 2 * (d k - P.memberDemand i μ k) ^ 2 ≤
      P.memberUtility i (P.memberDemand i μ) - μ * totalCons (P.memberDemand i μ) := by
  rw [mem_memberBox_iff] at hd
  have hsum : ∀ k, P.utility i k (d k) - μ * d k +
        P.modulus i k / 2 * (d k - P.memberDemand i μ k) ^ 2 ≤
      P.utility i k (P.memberDemand i μ k) - μ * P.memberDemand i μ k := by
    intro k
    rw [memberDemand_apply]
    exact sub_linear_le_sub_of_clampedInv (P.dLo_le_dHi i k) (P.modulus_pos i k)
      (P.strongConcaveOn_utility i k) (P.hasDerivAt_utility i k)
      (P.continuousOn_margUtil i k) (hd k)
  have htot := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hsum k
  simpa only [memberUtility_def, totalCons_def, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] using htot

/-- Optimality of `P.memberDemand i μ` for maximizing `d ↦ U_i(d) - μ * 1ᵀ d` over `𝒟_i`. -/
theorem isMaxOn_memberDemand (i : ι) (μ : ℝ) :
    IsMaxOn (fun d ↦ P.memberUtility i d - μ * totalCons d)
      (P.memberBox i) (P.memberDemand i μ) := by
  intro d hd
  have hgap := P.sub_linear_le_sub_of_memberDemand (μ := μ) hd
  have hsq : 0 ≤ ∑ k, P.modulus i k / 2 * (d k - P.memberDemand i μ k) ^ 2 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hm := (P.modulus_pos i k).le
    positivity
  change P.memberUtility i d - μ * totalCons d ≤
    P.memberUtility i (P.memberDemand i μ) - μ * totalCons (P.memberDemand i μ)
  linarith

/-- Uniqueness of the maximizer of `d ↦ U_i(d) - μ * 1ᵀ d` over `𝒟_i`. -/
theorem eq_memberDemand_of_isMaxOn {i : ι} {μ : ℝ} {d : EuclideanSpace ℝ κ}
    (hd : d ∈ P.memberBox i)
    (hmax : IsMaxOn (fun x ↦ P.memberUtility i x - μ * totalCons x) (P.memberBox i) d) :
    d = P.memberDemand i μ := by
  have hgap := P.sub_linear_le_sub_of_memberDemand (μ := μ) hd
  have hle : P.memberUtility i (P.memberDemand i μ) - μ * totalCons (P.memberDemand i μ) ≤
      P.memberUtility i d - μ * totalCons d :=
    hmax (P.memberDemand_mem_memberBox i μ)
  have hsum0 : ∑ k, P.modulus i k / 2 * (d k - P.memberDemand i μ k) ^ 2 ≤ 0 := by linarith
  have hterm0 : ∀ k, P.modulus i k / 2 * (d k - P.memberDemand i μ k) ^ 2 = 0 := by
    have hnonneg : ∀ k ∈ (Finset.univ : Finset κ),
        0 ≤ P.modulus i k / 2 * (d k - P.memberDemand i μ k) ^ 2 := fun k _ ↦ by
      have hm := (P.modulus_pos i k).le
      positivity
    intro k
    have hle_k := Finset.single_le_sum hnonneg (Finset.mem_univ k)
    exact le_antisymm (hle_k.trans hsum0) (hnonneg k (Finset.mem_univ k))
  ext k
  have hk := hterm0 k
  have hpos : 0 < P.modulus i k / 2 := half_pos (P.modulus_pos i k)
  have hsq : (d k - P.memberDemand i μ k) ^ 2 = 0 :=
    (mul_eq_zero.mp hk).resolve_left hpos.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Community aggregate demand `∑ i, 1ᵀ [f_i(1 * μ)]_{d̲_i}^{d̄_i}` at uniform price `μ`. -/
noncomputable def aggDemand (μ : ℝ) : ℝ := ∑ i, totalCons (P.memberDemand i μ)

theorem aggDemand_def (μ : ℝ) : P.aggDemand μ = ∑ i, totalCons (P.memberDemand i μ) := by
  unfold aggDemand; rfl

theorem aggDemand_mem_Icc (μ : ℝ) : P.aggDemand μ ∈ Set.Icc P.aggDLo P.aggDHi := by
  rw [aggDemand_def, aggDLo_def, aggDHi_def]
  exact ⟨Finset.sum_le_sum fun i _ ↦
      (P.totalCons_mem_Icc_of_mem_memberBox (P.memberDemand_mem_memberBox i μ)).1,
    Finset.sum_le_sum fun i _ ↦
      (P.totalCons_mem_Icc_of_mem_memberBox (P.memberDemand_mem_memberBox i μ)).2⟩

theorem aggDemand_antitone : Antitone P.aggDemand := by
  intro μ₁ μ₂ hμ
  rw [aggDemand_def, aggDemand_def]
  exact Finset.sum_le_sum fun i _ ↦ P.totalCons_memberDemand_antitone i hμ

theorem continuous_aggDemand : Continuous P.aggDemand := by
  have heq : P.aggDemand = fun μ ↦ ∑ i, totalCons (P.memberDemand i μ) := by
    ext μ; exact P.aggDemand_def μ
  rw [heq]
  exact continuous_finset_sum_real Finset.univ _ fun i _ ↦ P.continuous_totalCons_memberDemand i

/-- Because `U_{ik}` is non-decreasing on `[0, ∞)`, every `μ ≤ 0` saturates demand at
`aggDHi`. -/
theorem aggDemand_eq_aggDHi_of_nonpos {μ : ℝ} (hμ : μ ≤ 0) : P.aggDemand μ = P.aggDHi := by
  rw [aggDemand_def, aggDHi_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [totalCons_def, memberDHi_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [memberDemand_apply]
  have h0 : 0 ≤ P.margUtil i k (P.dHi i k) :=
    P.margUtil_nonneg ⟨P.dLo_le_dHi i k, le_rfl⟩
  exact clampedInv_eq_right_of_le (P.dLo_le_dHi i k) (hμ.trans h0)

/-- Finite upper bound on all left-endpoint marginal utilities and `π⁺`, guaranteeing lower
clamping `aggDemand maxMarg = aggDLo`. -/
noncomputable def maxMarg : ℝ :=
  max P.buyRate (∑ p : ι × κ, |P.margUtil p.1 p.2 (P.dLo p.1 p.2)|)

theorem maxMarg_def :
    P.maxMarg = max P.buyRate (∑ p : ι × κ, |P.margUtil p.1 p.2 (P.dLo p.1 p.2)|) := by
  unfold maxMarg; rfl

theorem buyRate_le_maxMarg : P.buyRate ≤ P.maxMarg := by
  rw [maxMarg_def]; exact le_max_left _ _

theorem margUtil_dLo_le_maxMarg (i : ι) (k : κ) : P.margUtil i k (P.dLo i k) ≤ P.maxMarg := by
  rw [maxMarg_def]
  have h1 : P.margUtil i k (P.dLo i k) ≤ |P.margUtil i k (P.dLo i k)| := le_abs_self _
  have h2 : |P.margUtil i k (P.dLo i k)| ≤ ∑ p : ι × κ, |P.margUtil p.1 p.2 (P.dLo p.1 p.2)| :=
    Finset.single_le_sum (f := fun p : ι × κ ↦ |P.margUtil p.1 p.2 (P.dLo p.1 p.2)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, k))
  exact (h1.trans h2).trans (le_max_right _ _)

theorem aggDemand_maxMarg : P.aggDemand P.maxMarg = P.aggDLo := by
  rw [aggDemand_def, aggDLo_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [totalCons_def, memberDLo_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [memberDemand_apply]
  have hanti := margUtil_strictAntiOn (P.modulus_pos i k) (P.strongConcaveOn_utility i k)
    (P.hasDerivAt_utility i k)
  exact clampedInv_eq_left_of_ge (P.dLo_le_dHi i k) hanti (P.margUtil_dLo_le_maxMarg i k)

/-- Threshold `σ_2 = ∑ i, 1ᵀ [f_i(1 π⁺)]_{d̲_i}^{d̄_i}`. -/
noncomputable def sigma2 : ℝ := P.aggDemand P.buyRate

theorem sigma2_def : P.sigma2 = P.aggDemand P.buyRate := by
  unfold sigma2; rfl

/-- Threshold `σ_1 = σ_2 - z̄_𝒩`. -/
noncomputable def sigma1 : ℝ := P.sigma2 - P.aggZHi

theorem sigma1_def : P.sigma1 = P.sigma2 - P.aggZHi := by
  unfold sigma1; rfl

/-- Threshold `σ_3 = ∑ i, 1ᵀ [f_i(1 π⁻)]_{d̲_i}^{d̄_i}`. -/
noncomputable def sigma3 : ℝ := P.aggDemand P.sellRate

theorem sigma3_def : P.sigma3 = P.aggDemand P.sellRate := by
  unfold sigma3; rfl

/-- Threshold `σ_4 = σ_3 - z̲_𝒩`. -/
noncomputable def sigma4 : ℝ := P.sigma3 - P.aggZLo

theorem sigma4_def : P.sigma4 = P.sigma3 - P.aggZLo := by
  unfold sigma4; rfl

theorem sigma1_le_sigma2 : P.sigma1 ≤ P.sigma2 := by
  rw [sigma1_def]; linarith [P.aggZHi_nonneg]

theorem sigma2_le_sigma3 : P.sigma2 ≤ P.sigma3 := by
  rw [sigma2_def, sigma3_def]; exact P.aggDemand_antitone P.sell_le_buy

theorem sigma3_le_sigma4 : P.sigma3 ≤ P.sigma4 := by
  rw [sigma4_def]; linarith [P.aggZLo_nonpos]

theorem aggDLo_le_sigma2 : P.aggDLo ≤ P.sigma2 := by
  rw [sigma2_def]; exact (P.aggDemand_mem_Icc P.buyRate).1

theorem sigma3_le_aggDHi : P.sigma3 ≤ P.aggDHi := by
  rw [sigma3_def]; exact (P.aggDemand_mem_Icc P.sellRate).2

end DemandAndThresholds

end EnergyCommunity

section AntitoneSolvers

/-- Lowermost solution `sInf` in `[a, b]` to `f μ = B` for a continuous antitone function `f`
with `f b ≤ B ≤ f a`. -/
theorem sInf_antitone_solve {f : ℝ → ℝ} (hf : Continuous f) (hf_anti : Antitone f)
    {a b B : ℝ} (hab : a ≤ b) (hlo : f b ≤ B) (hhi : B ≤ f a) :
    let S := {μ ∈ Set.Icc a b | f μ ≤ B} ∪ {b}
    sInf S ∈ Set.Icc a b ∧ f (sInf S) = B := by
  intro S
  have hb_mem : b ∈ {μ ∈ Set.Icc a b | f μ ≤ B} := ⟨⟨hab, le_rfl⟩, hlo⟩
  have hSeq : S = {μ ∈ Set.Icc a b | f μ ≤ B} := by
    ext μ
    constructor
    · rintro (h | rfl)
      · exact h
      · exact hb_mem
    · exact Or.inl
  rw [hSeq]
  have hclosed : IsClosed {μ ∈ Set.Icc a b | f μ ≤ B} :=
    isClosed_Icc.inter (isClosed_Iic.preimage hf)
  have hne : ({μ ∈ Set.Icc a b | f μ ≤ B}).Nonempty := ⟨b, hb_mem⟩
  have hbdd : BddBelow {μ ∈ Set.Icc a b | f μ ≤ B} := ⟨a, fun μ hμ ↦ hμ.1.1⟩
  have hmem : sInf {μ ∈ Set.Icc a b | f μ ≤ B} ∈ {μ ∈ Set.Icc a b | f μ ≤ B} :=
    hclosed.csInf_mem hne hbdd
  have himg : Set.Icc (f b) (f a) ⊆ f '' Set.Icc a b :=
    intermediate_value_Icc' hab hf.continuousOn
  obtain ⟨μ₀, hμ₀, hfμ₀⟩ := himg ⟨hlo, hhi⟩
  have hμ₀_S : μ₀ ∈ {μ ∈ Set.Icc a b | f μ ≤ B} := ⟨hμ₀, hfμ₀.le⟩
  have hle_μ₀ : sInf {μ ∈ Set.Icc a b | f μ ≤ B} ≤ μ₀ := csInf_le hbdd hμ₀_S
  have hge_B : B ≤ f (sInf {μ ∈ Set.Icc a b | f μ ≤ B}) :=
    hfμ₀.symm.trans_le (hf_anti hle_μ₀)
  exact ⟨hmem.1, le_antisymm hmem.2 hge_B⟩

/-- Uppermost solution `sSup` in `[a, b]` to `f μ = B` for a continuous antitone function `f`
with `f b ≤ B ≤ f a`. -/
theorem sSup_antitone_solve {f : ℝ → ℝ} (hf : Continuous f) (hf_anti : Antitone f)
    {a b B : ℝ} (hab : a ≤ b) (hlo : f b ≤ B) (hhi : B ≤ f a) :
    let S := {μ ∈ Set.Icc a b | B ≤ f μ} ∪ {a}
    sSup S ∈ Set.Icc a b ∧ f (sSup S) = B := by
  intro S
  have ha_mem : a ∈ {μ ∈ Set.Icc a b | B ≤ f μ} := ⟨⟨le_rfl, hab⟩, hhi⟩
  have hSeq : S = {μ ∈ Set.Icc a b | B ≤ f μ} := by
    ext μ
    constructor
    · rintro (h | rfl)
      · exact h
      · exact ha_mem
    · exact Or.inl
  rw [hSeq]
  have hclosed : IsClosed {μ ∈ Set.Icc a b | B ≤ f μ} :=
    isClosed_Icc.inter (isClosed_Ici.preimage hf)
  have hne : ({μ ∈ Set.Icc a b | B ≤ f μ}).Nonempty := ⟨a, ha_mem⟩
  have hbdd : BddAbove {μ ∈ Set.Icc a b | B ≤ f μ} := ⟨b, fun μ hμ ↦ hμ.1.2⟩
  have hmem : sSup {μ ∈ Set.Icc a b | B ≤ f μ} ∈ {μ ∈ Set.Icc a b | B ≤ f μ} :=
    hclosed.csSup_mem hne hbdd
  have himg : Set.Icc (f b) (f a) ⊆ f '' Set.Icc a b :=
    intermediate_value_Icc' hab hf.continuousOn
  obtain ⟨μ₀, hμ₀, hfμ₀⟩ := himg ⟨hlo, hhi⟩
  have hμ₀_S : μ₀ ∈ {μ ∈ Set.Icc a b | B ≤ f μ} := ⟨hμ₀, hfμ₀.ge⟩
  have hμ₀_le : μ₀ ≤ sSup {μ ∈ Set.Icc a b | B ≤ f μ} := le_csSup hbdd hμ₀_S
  have hle_B : f (sSup {μ ∈ Set.Icc a b | B ≤ f μ}) ≤ B :=
    (hf_anti hμ₀_le).trans_eq hfμ₀
  exact ⟨hmem.1, le_antisymm hle_B hmem.2⟩

end AntitoneSolvers

end Papers.arxiv_2402_17201
