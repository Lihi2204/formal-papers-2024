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

public import Papers.arxiv_2402_17201.CostCausationAndEquilibrium

/-!
# Member-Level Operating Envelopes Pricing Policy (D-NEM, Appendix A) & Theorem 2

Threshold-based one-part D-NEM pricing policy `\pi^{DNEM}(r)` under member-level operating
envelopes `z_i ∈ [z̲_i, z̄_i]`, thresholds `Θ_1(r) ≤ Θ_2(r)`, optimal constrained member
consumption `d_i^{*,DNEM}`, maximum member surplus `S_i^{*,DNEM}`, and Theorem 2's three-tier
surplus dominance chain `S_i^{NEM*} ≤ S_i^{*,DNEM} ≤ S_i^{χ*}`, formalizing
`appendixA/appendixA.tex`, `VoC.tex:65-73`, and
`appendixB_v2/SurplusLem.tex:1-51` of `arXiv:2402.17201v1`.

## Main declarations

- `EnergyCommunity.dnemMemberCap`, `EnergyCommunity.theta1`, `EnergyCommunity.theta2`:
  clamped individual consumption caps and D-NEM aggregate thresholds `Θ_1(r) ≤ Θ_2(r)`.
- `EnergyCommunity.dnemPiZero`, `EnergyCommunity.dnemPrice`, `EnergyCommunity.dnemPolicy`:
  interior clearing price `π^z(r) ∈ [π⁻, π⁺]`, 2-threshold price `π^{DNEM}(r)`, and one-part
  member-level policy.
- `EnergyCommunity.dnemMemberShadowPrice`, `EnergyCommunity.dnemMemberCons`,
  `EnergyCommunity.dnemOptCons`, `EnergyCommunity.dnemOptSurplus`: optimal member-level-OE
  response and surplus, with `benchOptSurplus_le_dnemOptSurplus`.
- `EnergyCommunity.memberSurplus_dnemOpt_le_oesAwarePolicy`,
  `EnergyCommunity.surplusOrder_chain`: Theorem 2 (`thm:AgglevelVSMemLevel`) and the full
  surplus order `S_i^{NEM*} ≤ S_i^{*,DNEM} ≤ S_i^{χ*}`.

## Source correspondence

- `appendixA/appendixA.tex:2-27` (`\eqref{eq:MemberLevelPricingMechanism}`).
- `VoC.tex:65-73` and `appendixB_v2/SurplusLem.tex:1-51`.

## Formalization Notes

- `main_arXiv1.tex:127` specializes `K = 1` and `d̲_i = 0` in the appendices; all results here
  are formalized for arbitrary finite device bundles `κ` and closed boxes `[d̲_i, d̄_i]`.
-/

public section

namespace Papers.arxiv_2402_17201

open Set

namespace EnergyCommunity

section MemberLevelOEsPolicy

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

private lemma continuous_finset_sum_real' {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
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

/-- Clamped member consumption target `[1ᵀ d_i(μ)]_{z̲_i + r_i}^{z̄_i + r_i}` under
member-level operating envelopes. -/
noncomputable def dnemMemberCap (i : ι) (r_i μ : ℝ) : ℝ :=
  (Set.projIcc (P.zLo i + r_i) (P.zHi i + r_i)
    (by linarith [P.zLo_nonpos i, P.zHi_nonneg i]) (totalCons (P.memberDemand i μ)) : ℝ)

theorem dnemMemberCap_def (i : ι) (r_i μ : ℝ) :
    P.dnemMemberCap i r_i μ =
      (Set.projIcc (P.zLo i + r_i) (P.zHi i + r_i)
        (by linarith [P.zLo_nonpos i, P.zHi_nonneg i])
        (totalCons (P.memberDemand i μ)) : ℝ) := by
  unfold dnemMemberCap; rfl

theorem dnemMemberCap_eq_max_min (i : ι) (r_i μ : ℝ) :
    P.dnemMemberCap i r_i μ =
      max (P.zLo i + r_i) (min (P.zHi i + r_i) (totalCons (P.memberDemand i μ))) := by
  rw [dnemMemberCap_def, Set.coe_projIcc]

theorem dnemMemberCap_mem_Icc (i : ι) (r_i μ : ℝ) :
    P.dnemMemberCap i r_i μ ∈ Set.Icc (P.zLo i + r_i) (P.zHi i + r_i) :=
  (Set.projIcc (P.zLo i + r_i) (P.zHi i + r_i)
    (by linarith [P.zLo_nonpos i, P.zHi_nonneg i]) _).2

theorem dnemMemberCap_antitone (i : ι) (r_i : ℝ) : Antitone (P.dnemMemberCap i r_i) := by
  intro μ₁ μ₂ hμ
  rw [dnemMemberCap_eq_max_min, dnemMemberCap_eq_max_min]
  have hle : totalCons (P.memberDemand i μ₂) ≤ totalCons (P.memberDemand i μ₁) :=
    P.totalCons_memberDemand_antitone i hμ
  exact max_le_max le_rfl (min_le_min le_rfl hle)

theorem continuous_dnemMemberCap (i : ι) (r_i : ℝ) : Continuous (P.dnemMemberCap i r_i) := by
  have heq : P.dnemMemberCap i r_i = fun μ ↦
      max (P.zLo i + r_i) (min (P.zHi i + r_i) (totalCons (P.memberDemand i μ))) :=
    funext (P.dnemMemberCap_eq_max_min i r_i)
  rw [heq]
  exact continuous_const.max (continuous_const.min (P.continuous_totalCons_memberDemand i))

/-- Aggregate D-NEM clamped demand `∑ i, [D_i^z(μ)]_{z̲_i + r_i}^{z̄_i + r_i}`. -/
noncomputable def dnemAggCap (r : ι → ℝ) (μ : ℝ) : ℝ :=
  ∑ i, P.dnemMemberCap i (r i) μ

theorem dnemAggCap_def (r : ι → ℝ) (μ : ℝ) :
    P.dnemAggCap r μ = ∑ i, P.dnemMemberCap i (r i) μ := by
  unfold dnemAggCap; rfl

theorem dnemAggCap_antitone (r : ι → ℝ) : Antitone (P.dnemAggCap r) := by
  intro μ₁ μ₂ hμ
  rw [dnemAggCap_def, dnemAggCap_def]
  exact Finset.sum_le_sum fun i _ ↦ P.dnemMemberCap_antitone i (r i) hμ

theorem continuous_dnemAggCap (r : ι → ℝ) : Continuous (P.dnemAggCap r) := by
  have heq : P.dnemAggCap r = fun μ ↦ ∑ i, P.dnemMemberCap i (r i) μ :=
    funext (P.dnemAggCap_def r)
  rw [heq]
  exact continuous_finset_sum_real' Finset.univ _ fun i _ ↦ P.continuous_dnemMemberCap i (r i)

/-- Lower D-NEM threshold `Θ_1(r) = ∑ i, [D_i^+]_{z̲_i + r_i}^{z̄_i + r_i}`. -/
noncomputable def theta1 (r : ι → ℝ) : ℝ := P.dnemAggCap r P.buyRate

theorem theta1_def (r : ι → ℝ) : P.theta1 r = P.dnemAggCap r P.buyRate := by
  unfold theta1; rfl

/-- Upper D-NEM threshold `Θ_2(r) = ∑ i, [D_i^-]_{z̲_i + r_i}^{z̄_i + r_i}`. -/
noncomputable def theta2 (r : ι → ℝ) : ℝ := P.dnemAggCap r P.sellRate

theorem theta2_def (r : ι → ℝ) : P.theta2 r = P.dnemAggCap r P.sellRate := by
  unfold theta2; rfl

theorem theta1_le_theta2 (r : ι → ℝ) : P.theta1 r ≤ P.theta2 r := by
  rw [theta1_def, theta2_def]
  exact P.dnemAggCap_antitone r P.sell_le_buy

/-- D-NEM interior balancing price `π^z(r) ∈ [π⁻, π⁺]` solving `dnemAggCap r μ = r_𝒩` on
`[Θ_1(r), Θ_2(r)]`. -/
noncomputable def dnemPiZero (r : ι → ℝ) : ℝ :=
  sInf ({μ ∈ Set.Icc P.sellRate P.buyRate | P.dnemAggCap r μ ≤ rTotal r} ∪ {P.buyRate})

theorem dnemPiZero_def (r : ι → ℝ) :
    P.dnemPiZero r =
      sInf ({μ ∈ Set.Icc P.sellRate P.buyRate | P.dnemAggCap r μ ≤ rTotal r} ∪ {P.buyRate}) := by
  unfold dnemPiZero; rfl

theorem dnemPiZero_mem_Icc (r : ι → ℝ) : P.dnemPiZero r ∈ Set.Icc P.sellRate P.buyRate := by
  rw [dnemPiZero_def]
  have hne : ({μ ∈ Set.Icc P.sellRate P.buyRate |
      P.dnemAggCap r μ ≤ rTotal r} ∪ {P.buyRate}).Nonempty := ⟨P.buyRate, Or.inr rfl⟩
  have hlo : ∀ μ ∈ {μ ∈ Set.Icc P.sellRate P.buyRate |
      P.dnemAggCap r μ ≤ rTotal r} ∪ {P.buyRate}, P.sellRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.sell_le_buy
  exact ⟨le_csInf hne hlo, csInf_le ⟨P.sellRate, hlo⟩ (Or.inr rfl)⟩

theorem dnemAggCap_dnemPiZero_eq {r : ι → ℝ} (hr : rTotal r ∈ Set.Icc (P.theta1 r) (P.theta2 r)) :
    P.dnemAggCap r (P.dnemPiZero r) = rTotal r := by
  rw [dnemPiZero_def]
  have hlo : P.dnemAggCap r P.buyRate ≤ rTotal r := by rw [← P.theta1_def r]; exact hr.1
  have hhi : rTotal r ≤ P.dnemAggCap r P.sellRate := by rw [← P.theta2_def r]; exact hr.2
  exact (sInf_antitone_solve (P.continuous_dnemAggCap r) (P.dnemAggCap_antitone r)
    P.sell_le_buy hlo hhi).2

/-- Two-threshold D-NEM community volumetric price `π^{DNEM}(r)` under member-level operating
envelopes. -/
noncomputable def dnemPrice (r : ι → ℝ) : ℝ :=
  if rTotal r < P.theta1 r then P.buyRate
  else if rTotal r ≤ P.theta2 r then P.dnemPiZero r
  else P.sellRate

theorem dnemPrice_def (r : ι → ℝ) :
    P.dnemPrice r =
      if rTotal r < P.theta1 r then P.buyRate
      else if rTotal r ≤ P.theta2 r then P.dnemPiZero r
      else P.sellRate := by
  unfold dnemPrice; rfl

theorem dnemPrice_of_lt_theta1 {r : ι → ℝ} (h1 : rTotal r < P.theta1 r) :
    P.dnemPrice r = P.buyRate := by
  rw [dnemPrice_def, ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]

theorem dnemPrice_of_mem_Icc {r : ι → ℝ} (h1 : P.theta1 r ≤ rTotal r)
    (h2 : rTotal r ≤ P.theta2 r) : P.dnemPrice r = P.dnemPiZero r := by
  rw [dnemPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h1),
    ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]

theorem dnemPrice_of_gt_theta2 {r : ι → ℝ} (h2 : P.theta2 r < rTotal r) :
    P.dnemPrice r = P.sellRate := by
  have h1 : P.theta1 r ≤ rTotal r := (P.theta1_le_theta2 r).trans h2.le
  rw [dnemPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h1),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h2)]

theorem dnemPrice_mem_Icc (r : ι → ℝ) : P.dnemPrice r ∈ Set.Icc P.sellRate P.buyRate := by
  rw [dnemPrice_def]
  split_ifs
  · exact ⟨P.sell_le_buy, le_rfl⟩
  · exact P.dnemPiZero_mem_Icc r
  · exact ⟨le_rfl, P.sell_le_buy⟩

/-- One-part D-NEM pricing policy under member-level operating envelopes with zero non-volumetric
charge. -/
noncomputable def dnemPolicy : PricingPolicy ι where
  volumetric := fun r _ z ↦ P.dnemPrice r * z
  nonVolumetric := fun _ _ ↦ 0

@[simp, grind =]
theorem dnemPolicy_payment (r : ι → ℝ) (i : ι) (z : ℝ) :
    P.dnemPolicy.payment r i z = P.dnemPrice r * z := by
  rw [PricingPolicy.payment_def]
  unfold dnemPolicy
  simp

/-- Shadow price inducing member `i`'s optimal member-level-OE response under uniform price
`μ ∈ [0, maxMarg]`. -/
noncomputable def dnemMemberShadowPrice (i : ι) (r_i μ : ℝ) : ℝ :=
  if r_i + P.zHi i < totalCons (P.memberDemand i μ) then
    sInf ({ν ∈ Set.Icc μ P.maxMarg |
      totalCons (P.memberDemand i ν) ≤ r_i + P.zHi i} ∪ {P.maxMarg})
  else if totalCons (P.memberDemand i μ) < r_i + P.zLo i then
    sSup ({ν ∈ Set.Icc 0 μ |
      r_i + P.zLo i ≤ totalCons (P.memberDemand i ν)} ∪ {0})
  else μ

theorem dnemMemberShadowPrice_def (i : ι) (r_i μ : ℝ) :
    P.dnemMemberShadowPrice i r_i μ =
      if r_i + P.zHi i < totalCons (P.memberDemand i μ) then
        sInf ({ν ∈ Set.Icc μ P.maxMarg |
          totalCons (P.memberDemand i ν) ≤ r_i + P.zHi i} ∪ {P.maxMarg})
      else if totalCons (P.memberDemand i μ) < r_i + P.zLo i then
        sSup ({ν ∈ Set.Icc 0 μ |
          r_i + P.zLo i ≤ totalCons (P.memberDemand i ν)} ∪ {0})
      else μ := by
  unfold dnemMemberShadowPrice; rfl

/-- Member `i`'s optimal consumption schedule under member-level OEs and price `μ`. -/
noncomputable def dnemMemberCons (i : ι) (r_i μ : ℝ) : EuclideanSpace ℝ κ :=
  P.memberDemand i (P.dnemMemberShadowPrice i r_i μ)

theorem dnemMemberCons_def (i : ι) (r_i μ : ℝ) :
    P.dnemMemberCons i r_i μ = P.memberDemand i (P.dnemMemberShadowPrice i r_i μ) := by
  unfold dnemMemberCons; rfl

theorem totalCons_dnemMemberCons_eq_cap {i : ι} {r_i μ : ℝ} (hr : P.MemberRealizable i r_i)
    (hmu : μ ∈ Set.Icc 0 P.maxMarg) :
    totalCons (P.dnemMemberCons i r_i μ) = P.dnemMemberCap i r_i μ := by
  rw [memberRealizable_iff] at hr
  rw [dnemMemberCons_def, dnemMemberShadowPrice_def, P.dnemMemberCap_eq_max_min i r_i μ]
  by_cases hhi : r_i + P.zHi i < totalCons (P.memberDemand i μ)
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hhi hn]
    have hlo_solve : totalCons (P.memberDemand i P.maxMarg) ≤ r_i + P.zHi i := by
      rw [P.totalCons_memberDemand_maxMarg i]; linarith
    have heq := (sInf_antitone_solve (P.continuous_totalCons_memberDemand i)
      (P.totalCons_memberDemand_antitone i) hmu.2 hlo_solve hhi.le).2
    have hle_z : P.zLo i + r_i ≤ P.zHi i + r_i := by
      linarith [P.zLo_nonpos i, P.zHi_nonneg i]
    rw [heq, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hhi]
    have hle_hi : totalCons (P.memberDemand i μ) ≤ P.zHi i + r_i := by linarith [not_lt.mp hhi]
    by_cases hlo : totalCons (P.memberDemand i μ) < r_i + P.zLo i
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlo hn]
      have hhi_solve : r_i + P.zLo i ≤ totalCons (P.memberDemand i 0) := by
        rw [P.totalCons_memberDemand_eq_memberDHi_of_nonpos i le_rfl]; linarith
      have heq := (sSup_antitone_solve (P.continuous_totalCons_memberDemand i)
        (P.totalCons_memberDemand_antitone i) hmu.1 hlo.le hhi_solve).2
      rw [heq, min_eq_right hle_hi, max_eq_left (by linarith)]
      ring
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hlo]
      have hge_lo : P.zLo i + r_i ≤ totalCons (P.memberDemand i μ) := by linarith [not_lt.mp hlo]
      rw [min_eq_right hle_hi, max_eq_right hge_lo]

theorem dnemMemberCons_isBenchmarkFeasible {i : ι} {r_i μ : ℝ} (hr : P.MemberRealizable i r_i)
    (hmu : μ ∈ Set.Icc 0 P.maxMarg) :
    P.IsBenchmarkFeasible i r_i (P.dnemMemberCons i r_i μ) := by
  rw [isBenchmarkFeasible_iff]
  refine ⟨P.memberDemand_mem_memberBox i _, ?_⟩
  rw [netCons_def, P.totalCons_dnemMemberCons_eq_cap hr hmu]
  have hmem := P.dnemMemberCap_mem_Icc i r_i μ
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Member `i`'s D-NEM consumption `dnemMemberCons i r_i μ` maximizes `U_i(d) - μ (1ᵀ d - r_i)`
over all member-level-OE feasible bundles `d ∈ 𝒟_i`, `1ᵀ d - r_i ∈ [z̲_i, z̄_i]`. -/
theorem isMaxOn_dnemMemberCons {i : ι} {r_i μ : ℝ} (hr : P.MemberRealizable i r_i)
    (hmu : μ ∈ Set.Icc 0 P.maxMarg) :
    IsMaxOn (fun d ↦ P.memberUtility i d - μ * netCons d r_i)
      {d | P.IsBenchmarkFeasible i r_i d} (P.dnemMemberCons i r_i μ) := by
  intro db hdb
  change P.IsBenchmarkFeasible i r_i db at hdb
  rw [isBenchmarkFeasible_iff] at hdb
  change P.memberUtility i db - μ * netCons db r_i ≤
    P.memberUtility i (P.dnemMemberCons i r_i μ) -
      μ * netCons (P.dnemMemberCons i r_i μ) r_i
  have hgap := P.sub_linear_le_sub_of_memberDemand (μ := P.dnemMemberShadowPrice i r_i μ) hdb.1
  have hsq : 0 ≤ ∑ k, P.modulus i k / 2 *
      (db k - P.memberDemand i (P.dnemMemberShadowPrice i r_i μ) k) ^ 2 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hm := (P.modulus_pos i k).le
    positivity
  have hlin : P.memberUtility i db - P.dnemMemberShadowPrice i r_i μ * totalCons db ≤
      P.memberUtility i (P.dnemMemberCons i r_i μ) -
        P.dnemMemberShadowPrice i r_i μ * totalCons (P.dnemMemberCons i r_i μ) := by
    rw [dnemMemberCons_def]; linarith
  have hc_cap := P.totalCons_dnemMemberCons_eq_cap hr hmu
  rw [memberRealizable_iff] at hr
  rw [netCons_def, netCons_def]
  by_cases hhi : r_i + P.zHi i < totalCons (P.memberDemand i μ)
  · have hsolve := sInf_antitone_solve (P.continuous_totalCons_memberDemand i)
      (P.totalCons_memberDemand_antitone i) hmu.2
      (by rw [P.totalCons_memberDemand_maxMarg i]; linarith) hhi.le
    have hν : μ ≤ P.dnemMemberShadowPrice i r_i μ := by
      rw [dnemMemberShadowPrice_def, ite_eq_left_iff.mpr fun hn ↦ absurd hhi hn]
      exact hsolve.1.1
    have hcap : P.dnemMemberCap i r_i μ = r_i + P.zHi i := by
      rw [P.dnemMemberCap_eq_max_min, min_eq_left (by linarith),
        max_eq_right (by linarith [P.zLo_nonpos i, P.zHi_nonneg i])]
      ring
    have hdb_hi : totalCons db ≤ r_i + P.zHi i := by
      have hz := hdb.2.2; rw [netCons_def] at hz; linarith
    have hprod : 0 ≤ (P.dnemMemberShadowPrice i r_i μ - μ) *
        (totalCons (P.dnemMemberCons i r_i μ) - totalCons db) :=
      mul_nonneg (sub_nonneg.mpr hν) (sub_nonneg.mpr (by rw [hc_cap, hcap]; exact hdb_hi))
    nlinarith
  · have hle_hi : totalCons (P.memberDemand i μ) ≤ r_i + P.zHi i := not_lt.mp hhi
    by_cases hlo : totalCons (P.memberDemand i μ) < r_i + P.zLo i
    · have hsolve := sSup_antitone_solve (P.continuous_totalCons_memberDemand i)
        (P.totalCons_memberDemand_antitone i) hmu.1 hlo.le
        (by rw [P.totalCons_memberDemand_eq_memberDHi_of_nonpos i le_rfl]; linarith)
      have hν : P.dnemMemberShadowPrice i r_i μ ≤ μ := by
        rw [dnemMemberShadowPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy hhi,
          ite_eq_left_iff.mpr fun hn ↦ absurd hlo hn]
        exact hsolve.1.2
      have hcap : P.dnemMemberCap i r_i μ = r_i + P.zLo i := by
        rw [P.dnemMemberCap_eq_max_min, min_eq_right (by linarith),
          max_eq_left (by linarith)]
        ring
      have hdb_lo : r_i + P.zLo i ≤ totalCons db := by
        have hz := hdb.2.1; rw [netCons_def] at hz; linarith
      have hprod : 0 ≤ (P.dnemMemberShadowPrice i r_i μ - μ) *
          (totalCons (P.dnemMemberCons i r_i μ) - totalCons db) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hν)
          (sub_nonpos.mpr (by rw [hc_cap, hcap]; exact hdb_lo))
      nlinarith
    · have hν : P.dnemMemberShadowPrice i r_i μ = μ := by
        rw [dnemMemberShadowPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy hhi,
          ite_eq_right_iff.mpr fun hy ↦ absurd hy hlo]
      rw [hν] at hlin
      linarith

/-- Optimal member consumption `d_i^{*,DNEM}(r)` under member-level OEs. -/
noncomputable def dnemOptCons (i : ι) (r : ι → ℝ) : EuclideanSpace ℝ κ :=
  P.dnemMemberCons i (r i) (P.dnemPrice r)

theorem dnemOptCons_def (i : ι) (r : ι → ℝ) :
    P.dnemOptCons i r = P.dnemMemberCons i (r i) (P.dnemPrice r) := by
  unfold dnemOptCons; rfl

/-- Optimal member surplus `S_i^{*,DNEM}(r)` under member-level OEs. -/
noncomputable def dnemOptSurplus (i : ι) (r : ι → ℝ) : ℝ :=
  P.memberSurplus P.dnemPolicy r i (P.dnemOptCons i r)

theorem dnemOptSurplus_def (i : ι) (r : ι → ℝ) :
    P.dnemOptSurplus i r = P.memberSurplus P.dnemPolicy r i (P.dnemOptCons i r) := by
  unfold dnemOptSurplus; rfl

theorem dnemPrice_mem_zero_maxMarg (r : ι → ℝ) : P.dnemPrice r ∈ Set.Icc 0 P.maxMarg :=
  have hp := P.dnemPrice_mem_Icc r
  ⟨P.sell_nonneg.trans hp.1, hp.2.trans P.buyRate_le_maxMarg⟩

theorem dnemOptCons_isBenchmarkFeasible {i : ι} {r : ι → ℝ} (hr : P.MemberRealizable i (r i)) :
    P.IsBenchmarkFeasible i (r i) (P.dnemOptCons i r) := by
  rw [dnemOptCons_def]
  exact P.dnemMemberCons_isBenchmarkFeasible hr (P.dnemPrice_mem_zero_maxMarg r)

/-- Optimality of `dnemOptCons i r` for maximizing member `i`'s surplus under `dnemPolicy` over
all member-level-OE feasible bundles. -/
theorem isMaxOn_dnemOptCons {i : ι} {r : ι → ℝ} (hr : P.MemberRealizable i (r i)) :
    IsMaxOn (P.memberSurplus P.dnemPolicy r i) {d | P.IsBenchmarkFeasible i (r i) d}
      (P.dnemOptCons i r) := by
  intro db hdb
  change P.memberSurplus P.dnemPolicy r i db ≤
    P.memberSurplus P.dnemPolicy r i (P.dnemOptCons i r)
  simp only [memberSurplus_def, dnemPolicy_payment]
  rw [dnemOptCons_def]
  exact P.isMaxOn_dnemMemberCons hr (P.dnemPrice_mem_zero_maxMarg r) hdb

/-- Every realizable member's optimal surplus under member-level-OE D-NEM is at least its optimal
standalone benchmark surplus: `S_i^{NEM*}(r_i) ≤ S_i^{*,DNEM}(r)`. -/
theorem benchOptSurplus_le_dnemOptSurplus {i : ι} {r : ι → ℝ}
    (hr : P.MemberRealizable i (r i)) :
    P.benchOptSurplus i (r i) ≤ P.dnemOptSurplus i r := by
  rw [benchOptSurplus_def, benchmarkSurplus_def, dnemOptSurplus_def, memberSurplus_def,
    dnemPolicy_payment]
  have hnem := P.mul_le_nemPayment_of_mem_Icc (P.dnemPrice_mem_Icc r)
    (netCons (P.benchOptCons i (r i)) (r i))
  have hmax := P.isMaxOn_dnemOptCons hr (P.benchOptCons_isBenchmarkFeasible hr)
  change P.memberSurplus P.dnemPolicy r i (P.benchOptCons i (r i)) ≤
    P.memberSurplus P.dnemPolicy r i (P.dnemOptCons i r) at hmax
  simp only [memberSurplus_def, dnemPolicy_payment] at hmax
  linarith

end MemberLevelOEsPolicy

section TheoremAggVsMemberLevel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Whenever both aggregate-level and member-level operating-envelope communities are
simultaneously in the net-consuming zone (`r_𝒩 < σ_2` and `r_𝒩 < Θ_1(r)`) or the net-producing zone
(`r_𝒩 > σ_3` and `r_𝒩 > Θ_2(r)`), every realizable member achieves at least as high surplus under
aggregate-level operating envelopes (`oesAwarePolicy`) as under member-level operating envelopes
(`dnemPolicy`). -/
theorem memberSurplus_dnemOpt_le_oesAwarePolicy {i : ι} {r : ι → ℝ}
    (hr : P.MemberRealizable i (r i))
    (hzone : (rTotal r < P.sigma2 ∧ rTotal r < P.theta1 r) ∨
      (P.sigma3 < rTotal r ∧ P.theta2 r < rTotal r)) :
    P.dnemOptSurplus i r ≤ P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) := by
  have hfeas := P.dnemOptCons_isBenchmarkFeasible hr
  rw [isBenchmarkFeasible_iff] at hfeas
  have hdecomp := P.benchmarkSurplus_le_memberSurplus_oesAwarePolicy_with_slack (r := r) hfeas.1
  have h2 : 0 ≤ P.oeAllocationSlack i (rTotal r) (netCons (P.dnemOptCons i r) (r i)) :=
    P.oeAllocationSlack_nonneg hfeas.2
  have h3 : 0 ≤ ∑ k, P.modulus i k / 2 *
      (P.dnemOptCons i r k - P.optMemberCons i r k) ^ 2 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hm := (P.modulus_pos i k).le
    positivity
  rcases hzone with ⟨hs2, ht1⟩ | ⟨hs3, ht2⟩
  · have hdnem : P.dnemOptSurplus i r = P.memberUtility i (P.dnemOptCons i r) -
        P.buyRate * netCons (P.dnemOptCons i r) (r i) := by
      rw [dnemOptSurplus_def, memberSurplus_def, dnemPolicy_payment, P.dnemPrice_of_lt_theta1 ht1]
    have heff : P.effRegimePrice (rTotal r) = P.buyRate := by
      rw [effRegimePrice_def]
      by_cases h1 : rTotal r ≤ P.sigma1
      · exact ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn
      · have h1gt : P.sigma1 < rTotal r := lt_of_not_ge h1
        have h4lt : rTotal r < P.sigma4 :=
          hs2.trans_le (P.sigma2_le_sigma3.trans P.sigma3_le_sigma4)
        rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1,
          ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h4lt),
          P.optPrice_of_mem_Ioo_12 h1gt hs2]
    rw [heff, benchmarkSurplus_def] at hdecomp
    linarith
  · have hdnem : P.dnemOptSurplus i r = P.memberUtility i (P.dnemOptCons i r) -
        P.sellRate * netCons (P.dnemOptCons i r) (r i) := by
      rw [dnemOptSurplus_def, memberSurplus_def, dnemPolicy_payment, P.dnemPrice_of_gt_theta2 ht2]
    have heff : P.effRegimePrice (rTotal r) = P.sellRate := by
      have h1gt : P.sigma1 < rTotal r := (P.sigma1_le_sigma2.trans P.sigma2_le_sigma3).trans_lt hs3
      rw [effRegimePrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1gt)]
      by_cases h4 : P.sigma4 ≤ rTotal r
      · exact ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h4,
          P.optPrice_of_mem_Ioo_34 hs3 (lt_of_not_ge h4)]
    rw [heff, benchmarkSurplus_def] at hdecomp
    linarith

/-- Complete three-tier surplus dominance chain comparing standalone benchmark surplus,
member-level operating-envelope surplus, and aggregate-level operating-envelope surplus:
`S_i^{NEM*}(r_i) ≤ S_i^{*,DNEM}(r) ≤ S_i^{χ*}(d_i*(r) | r)`. -/
theorem surplusOrder_chain {i : ι} {r : ι → ℝ} (hr : P.MemberRealizable i (r i))
    (hzone : (rTotal r < P.sigma2 ∧ rTotal r < P.theta1 r) ∨
      (P.sigma3 < rTotal r ∧ P.theta2 r < rTotal r)) :
    P.benchOptSurplus i (r i) ≤ P.dnemOptSurplus i r ∧
      P.dnemOptSurplus i r ≤ P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) :=
  ⟨P.benchOptSurplus_le_dnemOptSurplus hr, P.memberSurplus_dnemOpt_le_oesAwarePolicy hr hzone⟩

end TheoremAggVsMemberLevel

end EnergyCommunity

end Papers.arxiv_2402_17201
