module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "A Decentralized Market Mechanism for Energy Communities under
   Operating Envelopes", arXiv:2402.17201 (v3), https://arxiv.org/abs/2402.17201v3. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17201.PricingPolicy

/-!
# Community Member Optimal Decisions and Benchmark Prosumer Optimal Policy

Optimal community member response under the two-part OEs-aware pricing policy `χ*` (Lemma 1)
and the optimal response and maximum surplus of the standalone benchmark prosumer under the
DSO's NEM X tariff and member-level operating envelopes (Lemma 4 / Appendix B), formalizing
Section III-B (`MktMech.tex`), `appendixB_v2/MemberLem_v2.tex`, and
`appendixB_v2/BenchmarkLem_v2.tex` of `arXiv:2402.17201v3`.

## Main declarations

- `EnergyCommunity.optMemberCons`, `EnergyCommunity.isMaxOn_optMemberCons`,
  `EnergyCommunity.optAggNetCons_eq`: Lemma 1 (`lem:OptSchedule`, `eq:MemberOptz`, `eq:AggOptz`).
- `EnergyCommunity.delta1`, `EnergyCommunity.delta2`, `EnergyCommunity.delta3`,
  `EnergyCommunity.delta4`: benchmark prosumer renewable thresholds `Δ_1^i ≤ Δ_2^i ≤ Δ_3^i ≤ Δ_4^i`.
- `EnergyCommunity.benchMuPlus`, `EnergyCommunity.benchMuZero`, `EnergyCommunity.benchMuMinus`,
  `EnergyCommunity.benchPrice`: benchmark dual shadow prices and 4-threshold price map.
- `EnergyCommunity.benchOptCons`, `EnergyCommunity.benchOptSurplus`,
  `EnergyCommunity.isMaxOn_benchOptCons`, `EnergyCommunity.benchOptSurplus_pieces`:
  Lemma 4 (`lem:BenchmarkSur`, `eq:OptConsStandalone`, `eq:OptSStandalone`).

## Source correspondence

- `MktMech.tex:172-192` (`\label{lem:OptSchedule}`, `\eqref{eq:MemberOptz}`, `\eqref{eq:AggOptz}`)
  and `appendixB_v2/MemberLem_v2.tex` (`\eqref{eq:OptdiMember}`).
- `appendixB_v2/BenchmarkLem_v2.tex:2-40` (`\label{lem:BenchmarkSur}`,
  `\eqref{eq:OptConsStandalone}`, `\eqref{eq:OptSStandalone}`).

## Formalization Notes

- `appendixB_v2/BenchmarkLem_v2.tex:27` states the dual-price chain
  `μ^+(r_i) ≥ π^+ ≥ μ^o(r_i) ≥ π^- ≥ μ^-(r_i)` without clamping/active-regime qualifiers;
  the clamped `sInf`/`sSup` shadow prices satisfy this ordering globally, and each active regime
  recovers the defining inverse equations (`totalCons_memberDemand_benchMuPlus`,
  `totalCons_memberDemand_benchMuZero`, `totalCons_memberDemand_benchMuMinus`).
- `main_arXiv1.tex:127` specializes `K = 1` and `d̲_i = 0` in the appendices for brevity; all
  results here are proved for arbitrary finite device bundles `κ` and closed boxes `[d̲_i, d̄_i]`.
-/

public section

namespace Papers.arxiv_2402_17201

open Set

namespace EnergyCommunity

section MemberOptimalSchedule

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Optimal member device consumption schedule `d_i^{ψ*}(r) = [f_i(1 π*(r_𝒩))]_{d̲_i}^{d̄_i}`
under `oesAwarePolicy`. -/
noncomputable def optMemberCons (i : ι) (r : ι → ℝ) : EuclideanSpace ℝ κ :=
  P.memberDemand i (P.optPrice (rTotal r))

theorem optMemberCons_def (i : ι) (r : ι → ℝ) :
    P.optMemberCons i r = P.memberDemand i (P.optPrice (rTotal r)) := by
  unfold optMemberCons; rfl

theorem optMemberCons_mem_memberBox (i : ι) (r : ι → ℝ) :
    P.optMemberCons i r ∈ P.memberBox i :=
  P.memberDemand_mem_memberBox i (P.optPrice (rTotal r))

/-- Member surplus under `oesAwarePolicy` splits into the price-linear utility objective minus
a consumption-independent term `π*(r_𝒩) * r_i + A_i*(r_𝒩)`. -/
theorem memberSurplus_oesAwarePolicy_eq (i : ι) (r : ι → ℝ) (d : EuclideanSpace ℝ κ) :
    P.memberSurplus P.oesAwarePolicy r i d =
      (P.memberUtility i d - P.optPrice (rTotal r) * totalCons d) +
        (P.optPrice (rTotal r) * r i + P.nonVolReward i (rTotal r)) := by
  rw [memberSurplus_def, oesAwarePolicy_payment, netCons_def]
  ring

/-- Strong-concavity quadratic gap for `memberSurplus` under `oesAwarePolicy` on `𝒟_i`. -/
theorem memberSurplus_le_opt_with_gap {i : ι} {r : ι → ℝ} {d : EuclideanSpace ℝ κ}
    (hd : d ∈ P.memberBox i) :
    P.memberSurplus P.oesAwarePolicy r i d +
        ∑ k, P.modulus i k / 2 * (d k - P.optMemberCons i r k) ^ 2 ≤
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) := by
  have hgap := P.sub_linear_le_sub_of_memberDemand (μ := P.optPrice (rTotal r)) hd
  rw [P.memberSurplus_oesAwarePolicy_eq i r d,
    P.memberSurplus_oesAwarePolicy_eq i r (P.optMemberCons i r), optMemberCons_def]
  linarith

/-- Follower optimality: `P.optMemberCons i r` maximizes `P.memberSurplus P.oesAwarePolicy r i`
over the device box `𝒟_i`. -/
theorem isMaxOn_optMemberCons (i : ι) (r : ι → ℝ) :
    IsMaxOn (P.memberSurplus P.oesAwarePolicy r i) (P.memberBox i) (P.optMemberCons i r) := by
  intro d hd
  have hgap := P.memberSurplus_le_opt_with_gap (r := r) hd
  have hsq : 0 ≤ ∑ k, P.modulus i k / 2 * (d k - P.optMemberCons i r k) ^ 2 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hm := (P.modulus_pos i k).le
    positivity
  change P.memberSurplus P.oesAwarePolicy r i d ≤
    P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r)
  linarith

/-- Uniqueness of the follower optimum: any maximizer of member `i`'s surplus under
`oesAwarePolicy` on `𝒟_i` equals `P.optMemberCons i r`. -/
theorem eq_optMemberCons_of_isMaxOn {i : ι} {r : ι → ℝ} {d : EuclideanSpace ℝ κ}
    (hd : d ∈ P.memberBox i)
    (hmax : IsMaxOn (P.memberSurplus P.oesAwarePolicy r i) (P.memberBox i) d) :
    d = P.optMemberCons i r := by
  refine P.eq_memberDemand_of_isMaxOn hd fun x hx ↦ ?_
  have h := hmax hx
  change P.memberSurplus P.oesAwarePolicy r i x ≤ P.memberSurplus P.oesAwarePolicy r i d at h
  rw [P.memberSurplus_oesAwarePolicy_eq i r x, P.memberSurplus_oesAwarePolicy_eq i r d] at h
  change P.memberUtility i x - P.optPrice (rTotal r) * totalCons x ≤
    P.memberUtility i d - P.optPrice (rTotal r) * totalCons d
  linarith

/-- Five-regime piecewise formula for the optimal member device bundle `optMemberCons`. -/
theorem optMemberCons_pieces (i : ι) (r : ι → ℝ) :
    P.optMemberCons i r =
      if rTotal r ≤ P.sigma1 then P.memberDemand i (P.chiPlus (rTotal r))
      else if rTotal r < P.sigma2 then P.memberDemand i P.buyRate
      else if rTotal r ≤ P.sigma3 then P.memberDemand i (P.chiZero (rTotal r))
      else if rTotal r < P.sigma4 then P.memberDemand i P.sellRate
      else P.memberDemand i (P.chiMinus (rTotal r)) := by
  rw [optMemberCons_def, optPrice_def]
  split_ifs <;> rfl

/-- Coordinatewise monotonicity of `optMemberCons` in the renewable realization vector `r`. -/
theorem optMemberCons_monotone_coord (i : ι) (k : κ) :
    Monotone (fun r : ι → ℝ ↦ P.optMemberCons i r k) := by
  intro r₁ r₂ hr
  dsimp only
  rw [optMemberCons_def, optMemberCons_def]
  have hrN : rTotal r₁ ≤ rTotal r₂ := by
    rw [rTotal_def, rTotal_def]
    exact Finset.sum_le_sum fun j _ ↦ hr j
  exact P.memberDemand_antitone_coord i k (P.optPrice_antitone hrN)

/-- Optimal aggregate consumption equals `P.aggDemand (P.optPrice (rTotal r))`. -/
theorem aggCons_optMemberCons (r : ι → ℝ) :
    aggCons (fun i ↦ P.optMemberCons i r) = P.aggDemand (P.optPrice (rTotal r)) := by
  rw [aggCons_def, P.aggDemand_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [optMemberCons_def]

/-- Optimal aggregate net consumption `z_𝒩*(r)`: five-regime characterization under
`CommunityRealizable P r`. -/
theorem optAggNetCons_eq {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    aggNetCons (fun i ↦ P.optMemberCons i r) r =
      if rTotal r ≤ P.sigma1 then P.aggZHi
      else if rTotal r < P.sigma2 then P.aggDemand P.buyRate - rTotal r
      else if rTotal r ≤ P.sigma3 then 0
      else if rTotal r < P.sigma4 then P.aggDemand P.sellRate - rTotal r
      else P.aggZLo := by
  rw [aggNetCons_eq_sub, P.aggCons_optMemberCons]
  have hlo : P.aggDLo ≤ rTotal r + P.aggZHi := P.aggDLo_le_rTotal_add_aggZHi hr
  have hhi : rTotal r + P.aggZLo ≤ P.aggDHi := P.rTotal_add_aggZLo_le_aggDHi hr
  by_cases h1 : rTotal r ≤ P.sigma1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
      P.aggDemand_optPrice_of_le_sigma1 h1 hlo]
    ring
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
    have h1gt : P.sigma1 < rTotal r := lt_of_not_ge h1
    by_cases h2 : rTotal r < P.sigma2
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
        P.aggDemand_optPrice_of_mem_Ioo_12 h1gt h2, P.sigma2_def]
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h2]
      have h2ge : P.sigma2 ≤ rTotal r := not_lt.mp h2
      by_cases h3 : rTotal r ≤ P.sigma3
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn,
          P.aggDemand_optPrice_of_mem_Icc_23 h2ge h3, sub_self]
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h3]
        have h3gt : P.sigma3 < rTotal r := lt_of_not_ge h3
        by_cases h4 : rTotal r < P.sigma4
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn,
            P.aggDemand_optPrice_of_mem_Ioo_34 h3gt h4, P.sigma3_def]
        · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h4,
            P.aggDemand_optPrice_of_ge_sigma4 (not_lt.mp h4) hhi]
          ring

/-- Optimal aggregate net consumption lies in `[z̲_𝒩, z̄_𝒩]` whenever
`CommunityRealizable P r`. -/
theorem optAggNetCons_mem_Icc {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    aggNetCons (fun i ↦ P.optMemberCons i r) r ∈ Set.Icc P.aggZLo P.aggZHi := by
  rw [aggNetCons_eq_sub, P.aggCons_optMemberCons]
  exact P.aggDemand_optPrice_sub_mem_Icc (P.aggDLo_le_rTotal_add_aggZHi hr)
    (P.rTotal_add_aggZLo_le_aggDHi hr)

end MemberOptimalSchedule

section BenchmarkPolicy

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Benchmark prosumer upper retail-demand threshold `Δ_2^i = 1ᵀ [f_i(1 π⁺)]_{d̲_i}^{d̄_i}`. -/
noncomputable def delta2 (i : ι) : ℝ := totalCons (P.memberDemand i P.buyRate)

theorem delta2_def (i : ι) : P.delta2 i = totalCons (P.memberDemand i P.buyRate) := by
  unfold delta2; rfl

/-- Benchmark prosumer import-OE threshold `Δ_1^i = Δ_2^i - z̄_i`. -/
noncomputable def delta1 (i : ι) : ℝ := P.delta2 i - P.zHi i

theorem delta1_def (i : ι) : P.delta1 i = P.delta2 i - P.zHi i := by
  unfold delta1; rfl

/-- Benchmark prosumer export-rate demand threshold `Δ_3^i = 1ᵀ [f_i(1 π⁻)]_{d̲_i}^{d̄_i}`. -/
noncomputable def delta3 (i : ι) : ℝ := totalCons (P.memberDemand i P.sellRate)

theorem delta3_def (i : ι) : P.delta3 i = totalCons (P.memberDemand i P.sellRate) := by
  unfold delta3; rfl

/-- Benchmark prosumer export-OE threshold `Δ_4^i = Δ_3^i - z̲_i`. -/
noncomputable def delta4 (i : ι) : ℝ := P.delta3 i - P.zLo i

theorem delta4_def (i : ι) : P.delta4 i = P.delta3 i - P.zLo i := by
  unfold delta4; rfl

theorem delta1_le_delta2 (i : ι) : P.delta1 i ≤ P.delta2 i := by
  rw [delta1_def]; linarith [P.zHi_nonneg i]

theorem delta2_le_delta3 (i : ι) : P.delta2 i ≤ P.delta3 i := by
  rw [delta2_def, delta3_def]; exact P.totalCons_memberDemand_antitone i P.sell_le_buy

theorem delta3_le_delta4 (i : ι) : P.delta3 i ≤ P.delta4 i := by
  rw [delta4_def]; linarith [P.zLo_nonpos i]

theorem totalCons_memberDemand_eq_memberDHi_of_nonpos (i : ι) {μ : ℝ} (hμ : μ ≤ 0) :
    totalCons (P.memberDemand i μ) = P.memberDHi i := by
  rw [totalCons_def, memberDHi_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [memberDemand_apply]
  have h0 : 0 ≤ P.margUtil i k (P.dHi i k) :=
    P.margUtil_nonneg ⟨P.dLo_le_dHi i k, le_rfl⟩
  exact clampedInv_eq_right_of_le (P.dLo_le_dHi i k) (hμ.trans h0)

theorem totalCons_memberDemand_maxMarg (i : ι) :
    totalCons (P.memberDemand i P.maxMarg) = P.memberDLo i := by
  rw [totalCons_def, memberDLo_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [memberDemand_apply]
  have hanti := margUtil_strictAntiOn (P.modulus_pos i k) (P.strongConcaveOn_utility i k)
    (P.hasDerivAt_utility i k)
  exact clampedInv_eq_left_of_ge (P.dLo_le_dHi i k) hanti (P.margUtil_dLo_le_maxMarg i k)

/-- Benchmark import-OE shadow price `μ^+(r_i)` solving `1ᵀ d_i(μ) = r_i + z̄_i` for
`r_i ≤ Δ_1^i`. -/
noncomputable def benchMuPlus (i : ι) (r_i : ℝ) : ℝ :=
  sInf ({μ ∈ Set.Icc P.buyRate P.maxMarg |
    totalCons (P.memberDemand i μ) ≤ r_i + P.zHi i} ∪ {P.maxMarg})

theorem benchMuPlus_def (i : ι) (r_i : ℝ) :
    P.benchMuPlus i r_i =
      sInf ({μ ∈ Set.Icc P.buyRate P.maxMarg |
        totalCons (P.memberDemand i μ) ≤ r_i + P.zHi i} ∪ {P.maxMarg}) := by
  unfold benchMuPlus; rfl

theorem benchMuPlus_mem_Icc (i : ι) (r_i : ℝ) :
    P.benchMuPlus i r_i ∈ Set.Icc P.buyRate P.maxMarg := by
  rw [benchMuPlus_def]
  have hne : ({μ ∈ Set.Icc P.buyRate P.maxMarg |
      totalCons (P.memberDemand i μ) ≤ r_i + P.zHi i} ∪ {P.maxMarg}).Nonempty :=
    ⟨P.maxMarg, Or.inr rfl⟩
  have hlo : ∀ μ ∈ {μ ∈ Set.Icc P.buyRate P.maxMarg |
      totalCons (P.memberDemand i μ) ≤ r_i + P.zHi i} ∪ {P.maxMarg}, P.buyRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.buyRate_le_maxMarg
  exact ⟨le_csInf hne hlo, csInf_le ⟨P.buyRate, hlo⟩ (Or.inr rfl)⟩

theorem buyRate_le_benchMuPlus (i : ι) (r_i : ℝ) : P.buyRate ≤ P.benchMuPlus i r_i :=
  (P.benchMuPlus_mem_Icc i r_i).1

theorem benchMuPlus_antitone (i : ι) : Antitone (P.benchMuPlus i) := by
  intro r₁ r₂ hr
  rw [benchMuPlus_def, benchMuPlus_def]
  refine csInf_le_csInf ⟨P.buyRate, fun μ hμ ↦ ?_⟩ ⟨P.maxMarg, Or.inr rfl⟩ fun μ hμ ↦ ?_
  · rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.buyRate_le_maxMarg
  · rcases hμ with ⟨hI, hle⟩ | hmem
    · exact Or.inl ⟨hI, by linarith⟩
    · exact Or.inr hmem

theorem totalCons_memberDemand_benchMuPlus {i : ι} {r_i : ℝ} (hr1 : r_i ≤ P.delta1 i)
    (hfeas : P.memberDLo i - r_i ≤ P.zHi i) :
    totalCons (P.memberDemand i (P.benchMuPlus i r_i)) = r_i + P.zHi i := by
  rw [benchMuPlus_def]
  have hlo : totalCons (P.memberDemand i P.maxMarg) ≤ r_i + P.zHi i := by
    rw [P.totalCons_memberDemand_maxMarg i]; linarith
  have hhi : r_i + P.zHi i ≤ totalCons (P.memberDemand i P.buyRate) := by
    rw [← P.delta2_def i]; rw [P.delta1_def i] at hr1; linarith
  exact (sInf_antitone_solve (P.continuous_totalCons_memberDemand i)
    (P.totalCons_memberDemand_antitone i) P.buyRate_le_maxMarg hlo hhi).2

theorem benchMuPlus_delta1 (i : ι) : P.benchMuPlus i (P.delta1 i) = P.buyRate := by
  rw [benchMuPlus_def]
  have hmem : P.buyRate ∈ {μ ∈ Set.Icc P.buyRate P.maxMarg |
      totalCons (P.memberDemand i μ) ≤ P.delta1 i + P.zHi i} ∪ {P.maxMarg} := by
    refine Or.inl ⟨⟨le_rfl, P.buyRate_le_maxMarg⟩, ?_⟩
    rw [delta1_def, ← delta2_def]; linarith
  have hle : ∀ μ ∈ {μ ∈ Set.Icc P.buyRate P.maxMarg |
      totalCons (P.memberDemand i μ) ≤ P.delta1 i + P.zHi i} ∪ {P.maxMarg}, P.buyRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.buyRate_le_maxMarg
  exact le_antisymm (csInf_le ⟨P.buyRate, hle⟩ hmem) (le_csInf ⟨P.buyRate, hmem⟩ hle)

/-- Benchmark self-consumption shadow price `μ^o(r_i)` solving `1ᵀ d_i(μ) = r_i` for
`r_i ∈ [Δ_2^i, Δ_3^i]`. -/
noncomputable def benchMuZero (i : ι) (r_i : ℝ) : ℝ :=
  sInf ({μ ∈ Set.Icc P.sellRate P.buyRate | totalCons (P.memberDemand i μ) ≤ r_i} ∪ {P.buyRate})

theorem benchMuZero_def (i : ι) (r_i : ℝ) :
    P.benchMuZero i r_i =
      sInf ({μ ∈ Set.Icc P.sellRate P.buyRate |
        totalCons (P.memberDemand i μ) ≤ r_i} ∪ {P.buyRate}) := by
  unfold benchMuZero; rfl

theorem benchMuZero_mem_Icc (i : ι) (r_i : ℝ) :
    P.benchMuZero i r_i ∈ Set.Icc P.sellRate P.buyRate := by
  rw [benchMuZero_def]
  have hne : ({μ ∈ Set.Icc P.sellRate P.buyRate |
      totalCons (P.memberDemand i μ) ≤ r_i} ∪ {P.buyRate}).Nonempty := ⟨P.buyRate, Or.inr rfl⟩
  have hlo : ∀ μ ∈ {μ ∈ Set.Icc P.sellRate P.buyRate |
      totalCons (P.memberDemand i μ) ≤ r_i} ∪ {P.buyRate}, P.sellRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.sell_le_buy
  exact ⟨le_csInf hne hlo, csInf_le ⟨P.sellRate, hlo⟩ (Or.inr rfl)⟩

theorem benchMuZero_antitone (i : ι) : Antitone (P.benchMuZero i) := by
  intro r₁ r₂ hr
  rw [benchMuZero_def, benchMuZero_def]
  refine csInf_le_csInf ⟨P.sellRate, fun μ hμ ↦ ?_⟩ ⟨P.buyRate, Or.inr rfl⟩ fun μ hμ ↦ ?_
  · rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.sell_le_buy
  · rcases hμ with ⟨hI, hle⟩ | hmem
    · exact Or.inl ⟨hI, hle.trans hr⟩
    · exact Or.inr hmem

theorem totalCons_memberDemand_benchMuZero {i : ι} {r_i : ℝ}
    (hr : r_i ∈ Set.Icc (P.delta2 i) (P.delta3 i)) :
    totalCons (P.memberDemand i (P.benchMuZero i r_i)) = r_i := by
  rw [benchMuZero_def]
  have hlo : totalCons (P.memberDemand i P.buyRate) ≤ r_i := by
    rw [← P.delta2_def i]; exact hr.1
  have hhi : r_i ≤ totalCons (P.memberDemand i P.sellRate) := by
    rw [← P.delta3_def i]; exact hr.2
  exact (sInf_antitone_solve (P.continuous_totalCons_memberDemand i)
    (P.totalCons_memberDemand_antitone i) P.sell_le_buy hlo hhi).2

theorem benchMuZero_delta3 (i : ι) : P.benchMuZero i (P.delta3 i) = P.sellRate := by
  rw [benchMuZero_def]
  have hmem : P.sellRate ∈ {μ ∈ Set.Icc P.sellRate P.buyRate |
      totalCons (P.memberDemand i μ) ≤ P.delta3 i} ∪ {P.buyRate} := by
    refine Or.inl ⟨⟨le_rfl, P.sell_le_buy⟩, ?_⟩
    rw [delta3_def]
  have hle : ∀ μ ∈ {μ ∈ Set.Icc P.sellRate P.buyRate |
      totalCons (P.memberDemand i μ) ≤ P.delta3 i} ∪ {P.buyRate}, P.sellRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.sell_le_buy
  exact le_antisymm (csInf_le ⟨P.sellRate, hle⟩ hmem) (le_csInf ⟨P.sellRate, hmem⟩ hle)

/-- Benchmark export-OE shadow price `μ^-(r_i)` solving `1ᵀ d_i(μ) = r_i + z̲_i` for
`r_i ≥ Δ_4^i`. -/
noncomputable def benchMuMinus (i : ι) (r_i : ℝ) : ℝ :=
  sSup ({μ ∈ Set.Icc 0 P.sellRate | r_i + P.zLo i ≤ totalCons (P.memberDemand i μ)} ∪ {0})

theorem benchMuMinus_def (i : ι) (r_i : ℝ) :
    P.benchMuMinus i r_i =
      sSup ({μ ∈ Set.Icc 0 P.sellRate |
        r_i + P.zLo i ≤ totalCons (P.memberDemand i μ)} ∪ {0}) := by
  unfold benchMuMinus; rfl

theorem benchMuMinus_mem_Icc (i : ι) (r_i : ℝ) :
    P.benchMuMinus i r_i ∈ Set.Icc 0 P.sellRate := by
  rw [benchMuMinus_def]
  have hne : ({μ ∈ Set.Icc 0 P.sellRate |
      r_i + P.zLo i ≤ totalCons (P.memberDemand i μ)} ∪ {0}).Nonempty := ⟨0, Or.inr rfl⟩
  have hhi : ∀ μ ∈ {μ ∈ Set.Icc 0 P.sellRate |
      r_i + P.zLo i ≤ totalCons (P.memberDemand i μ)} ∪ {0}, μ ≤ P.sellRate := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.2
    · exact P.sell_nonneg
  exact ⟨le_csSup ⟨P.sellRate, hhi⟩ (Or.inr rfl), csSup_le hne hhi⟩

theorem benchMuMinus_le_sellRate (i : ι) (r_i : ℝ) : P.benchMuMinus i r_i ≤ P.sellRate :=
  (P.benchMuMinus_mem_Icc i r_i).2

theorem benchMuMinus_antitone (i : ι) : Antitone (P.benchMuMinus i) := by
  intro r₁ r₂ hr
  rw [benchMuMinus_def, benchMuMinus_def]
  refine csSup_le_csSup ⟨P.sellRate, fun μ hμ ↦ ?_⟩ ⟨0, Or.inr rfl⟩ fun μ hμ ↦ ?_
  · rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.2
    · exact P.sell_nonneg
  · rcases hμ with ⟨hI, hge⟩ | hmem
    · exact Or.inl ⟨hI, by linarith⟩
    · exact Or.inr hmem

theorem totalCons_memberDemand_benchMuMinus {i : ι} {r_i : ℝ} (hr4 : P.delta4 i ≤ r_i)
    (hfeas : P.zLo i ≤ P.memberDHi i - r_i) :
    totalCons (P.memberDemand i (P.benchMuMinus i r_i)) = r_i + P.zLo i := by
  rw [benchMuMinus_def]
  have hlo : totalCons (P.memberDemand i P.sellRate) ≤ r_i + P.zLo i := by
    rw [← P.delta3_def i]; rw [P.delta4_def i] at hr4; linarith
  have hhi : r_i + P.zLo i ≤ totalCons (P.memberDemand i 0) := by
    rw [P.totalCons_memberDemand_eq_memberDHi_of_nonpos i le_rfl]; linarith
  exact (sSup_antitone_solve (P.continuous_totalCons_memberDemand i)
    (P.totalCons_memberDemand_antitone i) P.sell_nonneg hlo hhi).2

theorem benchMuMinus_delta4 (i : ι) : P.benchMuMinus i (P.delta4 i) = P.sellRate := by
  rw [benchMuMinus_def]
  have hmem : P.sellRate ∈ {μ ∈ Set.Icc 0 P.sellRate |
      P.delta4 i + P.zLo i ≤ totalCons (P.memberDemand i μ)} ∪ {0} := by
    refine Or.inl ⟨⟨P.sell_nonneg, le_rfl⟩, ?_⟩
    rw [delta4_def, ← delta3_def]; linarith
  have hhi : ∀ μ ∈ {μ ∈ Set.Icc 0 P.sellRate |
      P.delta4 i + P.zLo i ≤ totalCons (P.memberDemand i μ)} ∪ {0}, μ ≤ P.sellRate := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.2
    · exact P.sell_nonneg
  exact le_antisymm (csSup_le ⟨P.sellRate, hmem⟩ hhi) (le_csSup ⟨P.sellRate, hhi⟩ hmem)

/-- Four-threshold benchmark marginal shadow price `μ^{NEM*}(r_i)`. -/
noncomputable def benchPrice (i : ι) (r_i : ℝ) : ℝ :=
  if r_i ≤ P.delta1 i then P.benchMuPlus i r_i
  else if r_i < P.delta2 i then P.buyRate
  else if r_i ≤ P.delta3 i then P.benchMuZero i r_i
  else if r_i < P.delta4 i then P.sellRate
  else P.benchMuMinus i r_i

theorem benchPrice_def (i : ι) (r_i : ℝ) :
    P.benchPrice i r_i =
      if r_i ≤ P.delta1 i then P.benchMuPlus i r_i
      else if r_i < P.delta2 i then P.buyRate
      else if r_i ≤ P.delta3 i then P.benchMuZero i r_i
      else if r_i < P.delta4 i then P.sellRate
      else P.benchMuMinus i r_i := by
  unfold benchPrice; rfl

theorem benchPrice_of_le_delta1 {i : ι} {r_i : ℝ} (h1 : r_i ≤ P.delta1 i) :
    P.benchPrice i r_i = P.benchMuPlus i r_i := by
  rw [benchPrice_def, ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]

theorem benchPrice_of_mem_Ioo_12 {i : ι} {r_i : ℝ} (h1 : P.delta1 i < r_i)
    (h2 : r_i < P.delta2 i) : P.benchPrice i r_i = P.buyRate := by
  rw [benchPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]

theorem benchPrice_of_mem_Icc_23 {i : ι} {r_i : ℝ} (h1 : P.delta1 i < r_i)
    (h2 : P.delta2 i ≤ r_i) (h3 : r_i ≤ P.delta3 i) :
    P.benchPrice i r_i = P.benchMuZero i r_i := by
  rw [benchPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h2),
    ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn]

theorem benchPrice_of_mem_Ioo_34 {i : ι} {r_i : ℝ} (h3 : P.delta3 i < r_i)
    (h4 : r_i < P.delta4 i) : P.benchPrice i r_i = P.sellRate := by
  have h1 : P.delta1 i < r_i := ((P.delta1_le_delta2 i).trans (P.delta2_le_delta3 i)).trans_lt h3
  have h2 : P.delta2 i ≤ r_i := (P.delta2_le_delta3 i).trans h3.le
  rw [benchPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h2),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h3),
    ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn]

theorem benchPrice_of_ge_delta4_of_gt {i : ι} {r_i : ℝ} (h3 : P.delta3 i < r_i)
    (h4 : P.delta4 i ≤ r_i) : P.benchPrice i r_i = P.benchMuMinus i r_i := by
  have h1 : P.delta1 i < r_i := ((P.delta1_le_delta2 i).trans (P.delta2_le_delta3 i)).trans_lt h3
  have h2 : P.delta2 i ≤ r_i := (P.delta2_le_delta3 i).trans h3.le
  rw [benchPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h2),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h3),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h4)]

/-- Optimal standalone benchmark prosumer consumption `d_i^{NEM*}(r_i)` induced by the
four-threshold shadow price `benchPrice`. -/
noncomputable def benchOptCons (i : ι) (r_i : ℝ) : EuclideanSpace ℝ κ :=
  P.memberDemand i (P.benchPrice i r_i)

theorem benchOptCons_def (i : ι) (r_i : ℝ) :
    P.benchOptCons i r_i = P.memberDemand i (P.benchPrice i r_i) := by
  unfold benchOptCons; rfl

/-- Optimal benchmark prosumer surplus `S_i^{NEM*}(r_i)`. -/
noncomputable def benchOptSurplus (i : ι) (r_i : ℝ) : ℝ :=
  P.benchmarkSurplus i r_i (P.benchOptCons i r_i)

theorem benchOptSurplus_def (i : ι) (r_i : ℝ) :
    P.benchOptSurplus i r_i = P.benchmarkSurplus i r_i (P.benchOptCons i r_i) := by
  unfold benchOptSurplus; rfl

theorem totalCons_benchOptCons_of_le_delta1 {i : ι} {r_i : ℝ} (h1 : r_i ≤ P.delta1 i)
    (hfeas : P.memberDLo i - r_i ≤ P.zHi i) :
    totalCons (P.benchOptCons i r_i) = r_i + P.zHi i := by
  rw [benchOptCons_def, P.benchPrice_of_le_delta1 h1]
  exact P.totalCons_memberDemand_benchMuPlus h1 hfeas

theorem totalCons_benchOptCons_of_mem_Icc_23 {i : ι} {r_i : ℝ} (h2 : P.delta2 i ≤ r_i)
    (h3 : r_i ≤ P.delta3 i) :
    totalCons (P.benchOptCons i r_i) = r_i := by
  rw [benchOptCons_def]
  by_cases h1 : P.delta1 i < r_i
  · rw [P.benchPrice_of_mem_Icc_23 h1 h2 h3]
    exact P.totalCons_memberDemand_benchMuZero ⟨h2, h3⟩
  · have hr1 : r_i ≤ P.delta1 i := not_lt.mp h1
    have e1 : r_i = P.delta1 i := le_antisymm hr1 ((P.delta1_le_delta2 i).trans h2)
    have e2 : r_i = P.delta2 i := le_antisymm (hr1.trans (P.delta1_le_delta2 i)) h2
    rw [P.benchPrice_of_le_delta1 hr1]
    have hmu : P.benchMuPlus i r_i = P.buyRate := by
      calc
        P.benchMuPlus i r_i = P.benchMuPlus i (P.delta1 i) := by rw [e1]
        _ = P.buyRate := P.benchMuPlus_delta1 i
    rw [hmu, ← P.delta2_def i, ← e2]

theorem totalCons_benchOptCons_of_ge_delta4 {i : ι} {r_i : ℝ} (h4 : P.delta4 i ≤ r_i)
    (hfeas : P.zLo i ≤ P.memberDHi i - r_i) :
    totalCons (P.benchOptCons i r_i) = r_i + P.zLo i := by
  rw [benchOptCons_def]
  by_cases h3 : P.delta3 i < r_i
  · rw [P.benchPrice_of_ge_delta4_of_gt h3 h4]
    exact P.totalCons_memberDemand_benchMuMinus h4 hfeas
  · have hr3 : r_i ≤ P.delta3 i := not_lt.mp h3
    have e3 : r_i = P.delta3 i := le_antisymm hr3 ((P.delta3_le_delta4 i).trans h4)
    have e4 : r_i = P.delta4 i := le_antisymm (hr3.trans (P.delta3_le_delta4 i)) h4
    have hz0 : P.zLo i = 0 := by rw [P.delta4_def i] at e4; linarith
    by_cases h1 : P.delta1 i < r_i
    · rw [P.benchPrice_of_mem_Icc_23 h1 ((P.delta2_le_delta3 i).trans e3.ge) hr3]
      have hmu : P.benchMuZero i r_i = P.sellRate := by
        calc
          P.benchMuZero i r_i = P.benchMuZero i (P.delta3 i) := by rw [e3]
          _ = P.sellRate := P.benchMuZero_delta3 i
      rw [hmu, ← P.delta3_def i, ← e3, hz0, add_zero]
    · have hr1 : r_i ≤ P.delta1 i := not_lt.mp h1
      have e1 : r_i = P.delta1 i :=
        le_antisymm hr1 (((P.delta1_le_delta2 i).trans (P.delta2_le_delta3 i)).trans e3.ge)
      have e2 : r_i = P.delta2 i :=
        le_antisymm (hr1.trans (P.delta1_le_delta2 i)) ((P.delta2_le_delta3 i).trans e3.ge)
      rw [P.benchPrice_of_le_delta1 hr1]
      have hmu : P.benchMuPlus i r_i = P.buyRate := by
        calc
          P.benchMuPlus i r_i = P.benchMuPlus i (P.delta1 i) := by rw [e1]
          _ = P.buyRate := P.benchMuPlus_delta1 i
      rw [hmu, ← P.delta2_def i, ← e2, hz0, add_zero]

/-- Benchmark feasibility of `P.benchOptCons i r_i` under `P.MemberRealizable i r_i`. -/
theorem benchOptCons_isBenchmarkFeasible {i : ι} {r_i : ℝ} (hr : P.MemberRealizable i r_i) :
    P.IsBenchmarkFeasible i r_i (P.benchOptCons i r_i) := by
  rw [isBenchmarkFeasible_iff]
  refine ⟨P.memberDemand_mem_memberBox i _, ?_⟩
  rw [netCons_def]
  rw [memberRealizable_iff] at hr
  by_cases h1 : r_i ≤ P.delta1 i
  · rw [P.totalCons_benchOptCons_of_le_delta1 h1 hr.2.1]
    exact ⟨by linarith [P.zLo_nonpos i, P.zHi_nonneg i], by linarith⟩
  · have h1gt : P.delta1 i < r_i := lt_of_not_ge h1
    by_cases h2 : r_i < P.delta2 i
    · rw [benchOptCons_def, P.benchPrice_of_mem_Ioo_12 h1gt h2, ← P.delta2_def i]
      rw [P.delta1_def i] at h1gt
      exact ⟨by linarith [P.zLo_nonpos i], by linarith⟩
    · have h2ge : P.delta2 i ≤ r_i := not_lt.mp h2
      by_cases h3 : r_i ≤ P.delta3 i
      · rw [P.totalCons_benchOptCons_of_mem_Icc_23 h2ge h3, sub_self]
        exact ⟨P.zLo_nonpos i, P.zHi_nonneg i⟩
      · have h3gt : P.delta3 i < r_i := lt_of_not_ge h3
        by_cases h4 : r_i < P.delta4 i
        · rw [benchOptCons_def, P.benchPrice_of_mem_Ioo_34 h3gt h4, ← P.delta3_def i]
          rw [P.delta4_def i] at h4
          exact ⟨by linarith, by linarith [P.zHi_nonneg i]⟩
        · rw [P.totalCons_benchOptCons_of_ge_delta4 (not_lt.mp h4) hr.2.2]
          exact ⟨by linarith, by linarith [P.zLo_nonpos i, P.zHi_nonneg i]⟩

/-- Strong-concavity quadratic gap at `P.benchOptCons i r_i` over all benchmark-feasible bundles
`db`. -/
theorem benchmarkSurplus_le_opt_with_gap {i : ι} {r_i : ℝ} (hr : P.MemberRealizable i r_i)
    {db : EuclideanSpace ℝ κ} (hdb : P.IsBenchmarkFeasible i r_i db) :
    P.benchmarkSurplus i r_i db +
        ∑ k, P.modulus i k / 2 * (db k - P.benchOptCons i r_i k) ^ 2 ≤
      P.benchOptSurplus i r_i := by
  rw [isBenchmarkFeasible_iff] at hdb
  rw [memberRealizable_iff] at hr
  rw [benchOptSurplus_def, benchmarkSurplus_def, benchmarkSurplus_def, benchOptCons_def]
  have hgap := P.sub_linear_le_sub_of_memberDemand (μ := P.benchPrice i r_i) hdb.1
  by_cases h1 : r_i ≤ P.delta1 i
  · rw [P.benchPrice_of_le_delta1 h1] at hgap ⊢
    have hc : totalCons (P.memberDemand i (P.benchMuPlus i r_i)) = r_i + P.zHi i :=
      P.totalCons_memberDemand_benchMuPlus h1 hr.2.1
    have hnet : netCons (P.memberDemand i (P.benchMuPlus i r_i)) r_i = P.zHi i := by
      rw [netCons_def, hc]; ring
    have hnem_star : P.nemPayment (netCons (P.memberDemand i (P.benchMuPlus i r_i)) r_i) =
        P.buyRate * P.zHi i := by
      rw [hnet, P.nemPayment_of_nonneg (P.zHi_nonneg i)]
    have hnem_db : P.buyRate * netCons db r_i ≤ P.nemPayment (netCons db r_i) :=
      P.mul_le_nemPayment_of_mem_Icc ⟨P.sell_le_buy, le_rfl⟩ (netCons db r_i)
    have hmu : 0 ≤ P.benchMuPlus i r_i - P.buyRate :=
      sub_nonneg.mpr (P.buyRate_le_benchMuPlus i r_i)
    have hzb : totalCons db ≤ r_i + P.zHi i := by
      have hz := hdb.2.2; rw [netCons_def] at hz; linarith
    have hprod : 0 ≤ (P.benchMuPlus i r_i - P.buyRate) * (r_i + P.zHi i - totalCons db) :=
      mul_nonneg hmu (sub_nonneg.mpr hzb)
    rw [hc] at hgap
    rw [hnem_star]
    rw [netCons_def] at hnem_db ⊢
    nlinarith
  · have h1gt : P.delta1 i < r_i := lt_of_not_ge h1
    by_cases h2 : r_i < P.delta2 i
    · rw [P.benchPrice_of_mem_Ioo_12 h1gt h2] at hgap ⊢
      have hz0 : 0 ≤ netCons (P.memberDemand i P.buyRate) r_i := by
        rw [netCons_def, ← P.delta2_def i]; rw [P.delta1_def i] at h1gt; linarith
      have hnem_star : P.nemPayment (netCons (P.memberDemand i P.buyRate) r_i) =
          P.buyRate * netCons (P.memberDemand i P.buyRate) r_i :=
        P.nemPayment_of_nonneg hz0
      have hnem_db : P.buyRate * netCons db r_i ≤ P.nemPayment (netCons db r_i) :=
        P.mul_le_nemPayment_of_mem_Icc ⟨P.sell_le_buy, le_rfl⟩ (netCons db r_i)
      simp only [netCons_def] at hnem_star hnem_db ⊢
      rw [hnem_star]
      linarith
    · have h2ge : P.delta2 i ≤ r_i := not_lt.mp h2
      by_cases h3 : r_i ≤ P.delta3 i
      · rw [P.benchPrice_of_mem_Icc_23 h1gt h2ge h3] at hgap ⊢
        have hc : totalCons (P.memberDemand i (P.benchMuZero i r_i)) = r_i :=
          P.totalCons_memberDemand_benchMuZero ⟨h2ge, h3⟩
        have hnet : netCons (P.memberDemand i (P.benchMuZero i r_i)) r_i = 0 := by
          rw [netCons_def, hc, sub_self]
        have hnem_star : P.nemPayment (netCons (P.memberDemand i (P.benchMuZero i r_i)) r_i) =
            0 := by
          rw [hnet, P.nemPayment_zero]
        have hnem_db : P.benchMuZero i r_i * netCons db r_i ≤ P.nemPayment (netCons db r_i) :=
          P.mul_le_nemPayment_of_mem_Icc (P.benchMuZero_mem_Icc i r_i) (netCons db r_i)
        rw [hc] at hgap
        rw [hnem_star]
        rw [netCons_def] at hnem_db ⊢
        nlinarith
      · have h3gt : P.delta3 i < r_i := lt_of_not_ge h3
        by_cases h4 : r_i < P.delta4 i
        · rw [P.benchPrice_of_mem_Ioo_34 h3gt h4] at hgap ⊢
          have hz0 : netCons (P.memberDemand i P.sellRate) r_i ≤ 0 := by
            rw [netCons_def, ← P.delta3_def i]; linarith
          have hnem_star : P.nemPayment (netCons (P.memberDemand i P.sellRate) r_i) =
              P.sellRate * netCons (P.memberDemand i P.sellRate) r_i :=
            P.nemPayment_of_nonpos hz0
          have hnem_db : P.sellRate * netCons db r_i ≤ P.nemPayment (netCons db r_i) :=
            P.mul_le_nemPayment_of_mem_Icc ⟨le_rfl, P.sell_le_buy⟩ (netCons db r_i)
          simp only [netCons_def] at hnem_star hnem_db ⊢
          rw [hnem_star]
          linarith
        · have h4ge : P.delta4 i ≤ r_i := not_lt.mp h4
          rw [P.benchPrice_of_ge_delta4_of_gt h3gt h4ge] at hgap ⊢
          have hc : totalCons (P.memberDemand i (P.benchMuMinus i r_i)) = r_i + P.zLo i :=
            P.totalCons_memberDemand_benchMuMinus h4ge hr.2.2
          have hnet : netCons (P.memberDemand i (P.benchMuMinus i r_i)) r_i = P.zLo i := by
            rw [netCons_def, hc]; ring
          have hnem_star : P.nemPayment (netCons (P.memberDemand i (P.benchMuMinus i r_i)) r_i) =
              P.sellRate * P.zLo i := by
            rw [hnet, P.nemPayment_of_nonpos (P.zLo_nonpos i)]
          have hnem_db : P.sellRate * netCons db r_i ≤ P.nemPayment (netCons db r_i) :=
            P.mul_le_nemPayment_of_mem_Icc ⟨le_rfl, P.sell_le_buy⟩ (netCons db r_i)
          have hmu : P.benchMuMinus i r_i - P.sellRate ≤ 0 :=
            sub_nonpos.mpr (P.benchMuMinus_le_sellRate i r_i)
          have hzb : r_i + P.zLo i ≤ totalCons db := by
            have hz := hdb.2.1; rw [netCons_def] at hz; linarith
          have hprod : 0 ≤ (P.benchMuMinus i r_i - P.sellRate) *
              (r_i + P.zLo i - totalCons db) :=
            mul_nonneg_of_nonpos_of_nonpos hmu (sub_nonpos.mpr hzb)
          rw [hc] at hgap
          rw [hnem_star]
          rw [netCons_def] at hnem_db ⊢
          nlinarith

/-- Standalone benchmark optimality: `P.benchOptCons i r_i` maximizes `P.benchmarkSurplus i r_i`
over all benchmark-feasible consumption schedules. -/
theorem isMaxOn_benchOptCons {i : ι} {r_i : ℝ} (hr : P.MemberRealizable i r_i) :
    IsMaxOn (P.benchmarkSurplus i r_i) {d | P.IsBenchmarkFeasible i r_i d}
      (P.benchOptCons i r_i) := by
  intro db hdb
  have hgap := P.benchmarkSurplus_le_opt_with_gap hr hdb
  have hsq : 0 ≤ ∑ k, P.modulus i k / 2 * (db k - P.benchOptCons i r_i k) ^ 2 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hm := (P.modulus_pos i k).le
    positivity
  change P.benchmarkSurplus i r_i db ≤ P.benchOptSurplus i r_i
  linarith

/-- Uniqueness of the optimal benchmark schedule `P.benchOptCons i r_i`. -/
theorem eq_benchOptCons_of_isMaxOn {i : ι} {r_i : ℝ} (hr : P.MemberRealizable i r_i)
    {db : EuclideanSpace ℝ κ} (hdb : P.IsBenchmarkFeasible i r_i db)
    (hmax : IsMaxOn (P.benchmarkSurplus i r_i) {d | P.IsBenchmarkFeasible i r_i d} db) :
    db = P.benchOptCons i r_i := by
  have hgap := P.benchmarkSurplus_le_opt_with_gap hr hdb
  have hle : P.benchOptSurplus i r_i ≤ P.benchmarkSurplus i r_i db := by
    rw [benchOptSurplus_def]
    exact hmax (P.benchOptCons_isBenchmarkFeasible hr)
  have hsum0 : ∑ k, P.modulus i k / 2 * (db k - P.benchOptCons i r_i k) ^ 2 ≤ 0 := by linarith
  have hterm0 : ∀ k, P.modulus i k / 2 * (db k - P.benchOptCons i r_i k) ^ 2 = 0 := by
    have hnonneg : ∀ k ∈ (Finset.univ : Finset κ),
        0 ≤ P.modulus i k / 2 * (db k - P.benchOptCons i r_i k) ^ 2 := fun k _ ↦ by
      have hm := (P.modulus_pos i k).le
      positivity
    intro k
    have hle_k := Finset.single_le_sum hnonneg (Finset.mem_univ k)
    exact le_antisymm (hle_k.trans hsum0) (hnonneg k (Finset.mem_univ k))
  ext k
  have hk := hterm0 k
  have hpos : 0 < P.modulus i k / 2 := half_pos (P.modulus_pos i k)
  have hsq : (db k - P.benchOptCons i r_i k) ^ 2 = 0 :=
    (mul_eq_zero.mp hk).resolve_left hpos.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Five-regime piecewise formula for the maximum standalone benchmark surplus `S_i^{NEM*}(r_i)`
under `P.MemberRealizable i r_i`. -/
theorem benchOptSurplus_pieces {i : ι} {r_i : ℝ} (hr : P.MemberRealizable i r_i) :
    P.benchOptSurplus i r_i =
      if r_i ≤ P.delta1 i then
        P.memberUtility i (P.memberDemand i (P.benchMuPlus i r_i)) - P.buyRate * P.zHi i
      else if r_i < P.delta2 i then
        P.memberUtility i (P.memberDemand i P.buyRate) -
          P.buyRate * (totalCons (P.memberDemand i P.buyRate) - r_i)
      else if r_i ≤ P.delta3 i then
        P.memberUtility i (P.benchOptCons i r_i)
      else if r_i < P.delta4 i then
        P.memberUtility i (P.memberDemand i P.sellRate) -
          P.sellRate * (totalCons (P.memberDemand i P.sellRate) - r_i)
      else
        P.memberUtility i (P.benchOptCons i r_i) - P.sellRate * P.zLo i := by
  rw [memberRealizable_iff] at hr
  rw [benchOptSurplus_def, benchmarkSurplus_def]
  by_cases h1 : r_i ≤ P.delta1 i
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, benchOptCons_def,
      P.benchPrice_of_le_delta1 h1]
    have hc := P.totalCons_memberDemand_benchMuPlus h1 hr.2.1
    rw [netCons_def, hc, show r_i + P.zHi i - r_i = P.zHi i by ring,
      P.nemPayment_of_nonneg (P.zHi_nonneg i)]
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
    have h1gt : P.delta1 i < r_i := lt_of_not_ge h1
    by_cases h2 : r_i < P.delta2 i
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn, benchOptCons_def,
        P.benchPrice_of_mem_Ioo_12 h1gt h2, netCons_def, P.nemPayment_of_nonneg]
      rw [← P.delta2_def i]; rw [P.delta1_def i] at h1gt; linarith
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h2]
      have h2ge : P.delta2 i ≤ r_i := not_lt.mp h2
      by_cases h3 : r_i ≤ P.delta3 i
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn, netCons_def,
          P.totalCons_benchOptCons_of_mem_Icc_23 h2ge h3, sub_self, P.nemPayment_zero, sub_zero]
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h3]
        have h3gt : P.delta3 i < r_i := lt_of_not_ge h3
        by_cases h4 : r_i < P.delta4 i
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn, benchOptCons_def,
            P.benchPrice_of_mem_Ioo_34 h3gt h4, netCons_def, P.nemPayment_of_nonpos]
          rw [← P.delta3_def i]; linarith
        · have h4ge : P.delta4 i ≤ r_i := not_lt.mp h4
          rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h4, netCons_def,
            P.totalCons_benchOptCons_of_ge_delta4 h4ge hr.2.2,
            show r_i + P.zLo i - r_i = P.zLo i by ring,
            P.nemPayment_of_nonpos (P.zLo_nonpos i)]

end BenchmarkPolicy

end EnergyCommunity

end Papers.arxiv_2402_17201
