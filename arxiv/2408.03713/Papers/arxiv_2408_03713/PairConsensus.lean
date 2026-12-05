module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li,
   "Mixed Hegselmann-Krause Dynamics on infinite graphs", arXiv:2408.03713 (v1),
   https://arxiv.org/abs/2408.03713. Original paper copyright (c) 2024 Hsin-Lun Li, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2408_03713.EnergyConsensus
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Pair-Interaction Consensus on Connected Countable Graphs

Formalization of deterministic and almost-sure asymptotic consensus under pair interaction on
connected locally finite graphs, combining
repaired countable `ℓ²` energy dissipation with subsequential recurrence and Borel–Cantelli.

## Main declarations

- `tendsto_subseq_norm_sub_mixedHKTrajectory_pair_of_frequently`: subsequential edge consensus
  whenever an edge `(i, j)` is selected infinitely often with non-stubborn rates bounded away from
  `1`.
- `tendsto_norm_sub_mixedHKTrajectory_pair_of_connected`: deterministic pathwise consensus on
  connected graphs when every social edge is selected within uniformly bounded time windows.
- `ae_frequently_edge_and_subseq_tendsto_norm_sub_pair`: second Borel–Cantelli almost-sure edge
  recurrence and subsequential edge consensus under i.i.d. pair interactions.
- `ae_tendsto_norm_sub_mixedHKTrajectory_pair_of_iIndep`: full almost-sure consensus
  `‖x_i(t) - x_j(t)‖ → 0` for all vertices `i, j` on countable locally finite connected graphs.

## Source correspondence

- `main.tex` (`arXiv:2408.03713v1`), lines 113–115, 243–245: consensus on connected social graphs
  under pair interaction via Borel–Cantelli.
-/

public section

namespace Papers.arxiv_2408_03713

/-! ### Pair-interaction consensus on connected graphs -/

section PairConsensus

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sub_step_pair_ge_of_adj {G : SimpleGraph V} [G.LocallyFinite]
    {U : SimpleGraph V} (hU : IsEdgeMatching U) (ε : ℝ) {α : V → ℝ}
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) {x : V → E} {i j : V} (hG : G.Adj i j)
    (hUadj : U.Adj i j) (hdist : ‖x i - x j‖ ≤ ε) {αbar : ℝ} (hα_le : α i ≤ αbar) :
    ((1 - αbar) / 2) * ‖x i - x j‖ ≤ ‖x i - mixedHKStep G (U ⊓ G) ε α x i‖ := by
  rw [mixedHKStep_pair_of_adj hU hG hUadj hdist]
  have hvec : x i - (x i + ((1 - α i) / 2 : ℝ) • (x j - x i)) =
      ((1 - α i) / 2 : ℝ) • (x i - x j) := by
    rw [smul_sub, smul_sub]; abel
  rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith [(hα i).2] : 0 ≤ (1 - α i) / 2)]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Subsequential edge consensus under pair interaction: whenever edge `(i, j)` is selected
infinitely often with non-stubborn rates bounded away from `1` by `αbar < 1`, there is a strictly
increasing sequence of times `(s k)` along which `‖x (s k) i - x (s k) j‖ → 0`. -/
theorem tendsto_subseq_norm_sub_mixedHKTrajectory_pair_of_frequently {G : SimpleGraph V}
    [G.LocallyFinite] {U : ℕ → SimpleGraph V} (hU : ∀ t, IsEdgeMatching (U t)) (ε : ℝ)
    {α : ℕ → V → ℝ} (hα_mem : ∀ t i, α t i ∈ Set.Icc (0 : ℝ) 1) {x₀ : V → E}
    (hα_eq : ∀ t i j, G.Adj i j → (U t).Adj i j →
      ‖mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ t i -
        mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ t j‖ ≤ ε → α t i = α t j)
    (hα_sup : ∃ αbar < 1, ∀ t i, α t i < 1 → α t i ≤ αbar)
    (hx₀_triv : IsHKDeltaTrivial ε x₀)
    (hx₀_sum : ∃ c : E, Summable (fun i : V ↦ ‖x₀ i - c‖ ^ 2))
    {i j : V} (hG : G.Adj i j)
    (hfreq : ∃ᶠ t in Filter.atTop, (U t).Adj i j ∧ (α t i < 1 ∨ α t j < 1)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      Filter.Tendsto
        (fun k ↦ ‖mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ (s k) i -
          mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ (s k) j‖)
        Filter.atTop (nhds 0) := by
  let x := mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀
  obtain ⟨c, hc⟩ := hx₀_sum
  obtain ⟨αbar, hαbar_lt, hαbar⟩ := hα_sup
  have htriv : ∀ t, IsHKDeltaTrivial ε (x t) :=
    hx₀_triv.mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε hα_mem
  have hdiff_tendsto : Filter.Tendsto (fun t : ℕ ↦ ‖x t i - x (t + 1) i‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      ((tendsto_mixedHKTrajectory_sub_succ_pair hU ε hα_mem hα_eq hc).2 i)
  obtain ⟨s₀, hs₀_tendsto, hs₀_adj⟩ := Filter.frequently_iff_seq_forall.mp hfreq
  have hex : ∀ m : ℕ, ∃ n : ℕ, m ≤ s₀ n := fun m ↦
    (Filter.tendsto_atTop.mp hs₀_tendsto m).exists
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hex (s₀ prev + 1)))
  have hφ_strict : StrictMono (s₀ ∘ φ) := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (s₀ (φ k) + 1)))
  refine ⟨s₀ ∘ φ, hφ_strict, ?_⟩
  set γ : ℝ := (1 - αbar) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hbound : ∀ k : ℕ, ‖x (s₀ (φ k)) i - x (s₀ (φ k)) j‖ ≤
      (1 / γ) * ‖x (s₀ (φ k)) i - x (s₀ (φ k) + 1) i‖ := by
    intro k
    set t := s₀ (φ k)
    obtain ⟨hUt, hact⟩ := hs₀_adj (φ k)
    have hdist : ‖x t i - x t j‖ ≤ ε := (isHKDeltaTrivial_iff.mp (htriv t)) i j
    have hαi_lt : α t i < 1 := by
      rcases hact with h1 | h2
      · exact h1
      · rwa [hα_eq t i j hG hUt hdist]
    have hstep := norm_sub_step_pair_ge_of_adj (hU t) ε (hα_mem t) hG hUt hdist
      (hαbar t i hαi_lt)
    have hx_succ : x (t + 1) i = mixedHKStep G (U t ⊓ G) ε (α t) (x t) i :=
      congr_fun (mixedHKTrajectory_succ G (fun r ↦ U r ⊓ G) ε α x₀ t) i
    rw [hx_succ]
    calc ‖x t i - x t j‖ = (1 / γ) * (γ * ‖x t i - x t j‖) := by
          rw [one_div, inv_mul_cancel_left₀ hγ_pos.ne']
      _ ≤ (1 / γ) * ‖x t i - mixedHKStep G (U t ⊓ G) ε (α t) (x t) i‖ :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
  have hcomp : Filter.Tendsto (fun k : ℕ ↦ (1 / γ) * ‖x (s₀ (φ k)) i - x (s₀ (φ k) + 1) i‖)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ ‖x (s₀ (φ k)) i - x (s₀ (φ k) + 1) i‖)
        Filter.atTop (nhds 0) := hdiff_tendsto.comp hφ_strict.tendsto_atTop
    simpa using h0.const_mul (1 / γ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
    (fun _ ↦ norm_nonneg _) hbound

/-- Pathwise consensus under pair interaction on a connected locally finite graph `G` when every
social edge is selected within uniformly bounded time windows (`∃ L, ∀ t, ∃ s ∈ [t, t + L], ...`),
active pairs share equal rates, and non-stubborn rates are bounded away from `1`. -/
theorem tendsto_norm_sub_mixedHKTrajectory_pair_of_connected {G : SimpleGraph V}
    [G.LocallyFinite] (hG_conn : G.Connected) {U : ℕ → SimpleGraph V}
    (hU : ∀ t, IsEdgeMatching (U t))
    (hU_gap : ∀ i j, G.Adj i j → ∃ L : ℕ, ∀ t : ℕ, ∃ s ∈ Finset.Icc t (t + L), (U s).Adj i j)
    (ε : ℝ) {α : ℕ → V → ℝ} (hα_mem : ∀ t i, α t i ∈ Set.Icc (0 : ℝ) 1) {x₀ : V → E}
    (hα_eq : ∀ t i j, G.Adj i j → (U t).Adj i j →
      ‖mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ t i -
        mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ t j‖ ≤ ε → α t i = α t j)
    (hα_active : ∀ t i j, G.Adj i j → (U t).Adj i j → α t i < 1 ∨ α t j < 1)
    (hα_sup : ∃ αbar < 1, ∀ t i, α t i < 1 → α t i ≤ αbar)
    (hx₀_triv : IsHKDeltaTrivial ε x₀)
    (hx₀_sum : ∃ c : E, Summable (fun i : V ↦ ‖x₀ i - c‖ ^ 2)) (i j : V) :
    Filter.Tendsto
      (fun t ↦ ‖mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ t i -
        mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ t j‖)
      Filter.atTop (nhds 0) := by
  let x := mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀
  obtain ⟨c, hc⟩ := hx₀_sum
  obtain ⟨αbar, hαbar_lt, hαbar⟩ := hα_sup
  have htriv : ∀ t, IsHKDeltaTrivial ε (x t) :=
    hx₀_triv.mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε hα_mem
  have hdiff_tendsto : ∀ u : V,
      Filter.Tendsto (fun t : ℕ ↦ ‖x t u - x (t + 1) u‖) Filter.atTop (nhds 0) := fun u ↦
    tendsto_zero_iff_norm_tendsto_zero.mp
      ((tendsto_mixedHKTrajectory_sub_succ_pair hU ε hα_mem hα_eq hc).2 u)
  set γ : ℝ := (1 - αbar) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hwalk : ∀ (a b : ℕ), a ≤ b → ∀ (w : V),
      ‖x a w - x b w‖ ≤ ∑ r ∈ Finset.Ico a b, ‖x r w - x (r + 1) w‖ := by
    intro a b hab w
    have htele : x a w - x b w = ∑ r ∈ Finset.Ico a b, (x r w - x (r + 1) w) := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ m ham ih => rw [Finset.sum_Ico_succ_top ham, ← ih]; abel
    rw [htele]; exact norm_sum_le _ _
  have hedge : ∀ u v : V, G.Adj u v →
      Filter.Tendsto (fun t : ℕ ↦ ‖x t u - x t v‖) Filter.atTop (nhds 0) := by
    intro u v huv
    obtain ⟨L, hL⟩ := hU_gap u v huv
    rw [Metric.tendsto_atTop]
    intro η hη
    set C : ℝ := 2 * (L : ℝ) + 1 / γ
    have hC_pos : 0 < C := by dsimp [C]; positivity
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (hdiff_tendsto u) (η / C) (div_pos hη hC_pos)
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp (hdiff_tendsto v) (η / C) (div_pos hη hC_pos)
    refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    obtain ⟨s, hs_mem, hs_adj⟩ := hL t
    rw [Finset.mem_Icc] at hs_mem
    have hw_bound : ∀ (w : V) (Tw : ℕ),
        (∀ r ≥ Tw, dist ‖x r w - x (r + 1) w‖ 0 < η / C) → Tw ≤ t →
        ‖x t w - x s w‖ ≤ (L : ℝ) * (η / C) := by
      intro w Tw hTw htw
      have hcard : ((Finset.Ico t s).card : ℝ) ≤ (L : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : s - t ≤ L)
      calc ‖x t w - x s w‖ ≤ ∑ r ∈ Finset.Ico t s, ‖x r w - x (r + 1) w‖ := hwalk t s hs_mem.1 w
        _ ≤ ∑ _ ∈ Finset.Ico t s, (η / C) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hd := hTw r (htw.trans (Finset.mem_Ico.mp hr).1)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
            exact hd.le
        _ = ((Finset.Ico t s).card : ℝ) * (η / C) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (η / C) := mul_le_mul_of_nonneg_right hcard (div_nonneg hη.le hC_pos.le)
    have hu_bound := hw_bound u T₁ hT₁ ((le_max_left T₁ T₂).trans ht)
    have hv_bound : ‖x s v - x t v‖ ≤ (L : ℝ) * (η / C) := by
      rw [norm_sub_rev]; exact hw_bound v T₂ hT₂ ((le_max_right T₁ T₂).trans ht)
    have hs_bound : ‖x s u - x s v‖ < (1 / γ) * (η / C) := by
      have hdist : ‖x s u - x s v‖ ≤ ε := (isHKDeltaTrivial_iff.mp (htriv s)) u v
      have hαu_lt : α s u < 1 := by
        rcases hα_active s u v huv hs_adj with h1 | h2
        · exact h1
        · rwa [hα_eq s u v huv hs_adj hdist]
      have hstep := norm_sub_step_pair_ge_of_adj (hU s) ε (hα_mem s) huv hs_adj hdist
        (hαbar s u hαu_lt)
      have hs_ge : T₁ ≤ s := (le_max_left T₁ T₂).trans (ht.trans hs_mem.1)
      have hd := hT₁ s hs_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
      dsimp only [x] at hd
      rw [congr_fun (mixedHKTrajectory_succ G (fun r ↦ U r ⊓ G) ε α x₀ s) u] at hd
      calc ‖x s u - x s v‖ = (1 / γ) * (γ * ‖x s u - x s v‖) := by
            rw [one_div, inv_mul_cancel_left₀ hγ_pos.ne']
        _ ≤ (1 / γ) * ‖x s u - mixedHKStep G (U s ⊓ G) ε (α s) (x s) u‖ :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ < (1 / γ) * (η / C) := mul_lt_mul_of_pos_left hd (by positivity)
    have htri : ‖x t u - x t v‖ ≤ ‖x t u - x s u‖ + ‖x s u - x s v‖ + ‖x s v - x t v‖ := by
      have heq : x t u - x t v = (x t u - x s u) + (x s u - x s v) + (x s v - x t v) := by abel
      rw [heq]
      linarith [norm_add_le (x t u - x s u + (x s u - x s v)) (x s v - x t v),
        norm_add_le (x t u - x s u) (x s u - x s v)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hsum_lt : ‖x t u - x t v‖ < (2 * (L : ℝ) + 1 / γ) * (η / C) := by linarith
    have hcancel : (2 * (L : ℝ) + 1 / γ) * (η / C) = η := by
      dsimp [C]; exact mul_div_cancel₀ η hC_pos.ne'
    linarith
  obtain ⟨w⟩ := hG_conn i j
  induction w with
  | nil => simp
  | @cons u v w huv p ih =>
    have htri : ∀ t : ℕ, ‖x t u - x t w‖ ≤ ‖x t u - x t v‖ + ‖x t v - x t w‖ := fun t ↦ by
      calc ‖x t u - x t w‖ = ‖(x t u - x t v) + (x t v - x t w)‖ := by congr 1; abel
        _ ≤ ‖x t u - x t v‖ + ‖x t v - x t w‖ := norm_add_le _ _
    have hadd : Filter.Tendsto (fun t : ℕ ↦ ‖x t u - x t v‖ + ‖x t v - x t w‖)
        Filter.atTop (nhds 0) := by
      simpa using (hedge u v huv).add ih
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
      (fun _ ↦ norm_nonneg _) htri

private theorem ae_frequently_edge_of_iIndep {Ω V : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] [Countable V]
    (G : SimpleGraph V) (U : ℕ → Ω → SimpleGraph V) (α : ℕ → Ω → V → ℝ)
    (hs_meas : ∀ i j, G.Adj i j → ∀ t, MeasurableSet {ω | (U t ω).Adj i j ∧ α t ω i < 1})
    (hs_indep : ∀ i j, G.Adj i j →
      ProbabilityTheory.iIndepSet (fun t ↦ {ω | (U t ω).Adj i j ∧ α t ω i < 1}) P)
    (hs_prob : ∀ i j, G.Adj i j →
      ∀ t, P {ω | (U t ω).Adj i j ∧ α t ω i < 1} = P {ω | (U 0 ω).Adj i j ∧ α 0 ω i < 1})
    (hs_pos : ∀ i j, G.Adj i j → 0 < P {ω | (U 0 ω).Adj i j ∧ α 0 ω i < 1}) :
    ∀ᵐ ω ∂P, ∀ i j : V, G.Adj i j → ∃ᶠ t in Filter.atTop, (U t ω).Adj i j ∧ α t ω i < 1 := by
  have hae_edge : ∀ e : {p : V × V // G.Adj p.1 p.2},
      ∀ᵐ ω ∂P, ∃ᶠ t in Filter.atTop, (U t ω).Adj e.1.1 e.1.2 ∧ α t ω e.1.1 < 1 := by
    rintro ⟨⟨i, j⟩, hij⟩
    let s : ℕ → Set Ω := fun t ↦ {ω | (U t ω).Adj i j ∧ α t ω i < 1}
    have htsum : (∑' t : ℕ, P (s t)) = ⊤ := by
      dsimp [s]
      simp_rw [hs_prob i j hij]
      rw [ENNReal.tsum_const, ENat.card_eq_top_of_infinite, ENat.toENNReal_top,
        ENNReal.top_mul (hs_pos i j hij).ne']
    have hlim1 : P (Filter.limsup s Filter.atTop) = 1 :=
      ProbabilityTheory.measure_limsup_eq_one (hs_meas i j hij) (hs_indep i j hij) htsum
    have hmeas_lim : MeasurableSet (Filter.limsup s Filter.atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦
        MeasurableSet.iUnion fun _ ↦ hs_meas i j hij m
    have hcompl0 : P (Filter.limsup s Filter.atTop)ᶜ = 0 :=
      (MeasureTheory.prob_compl_eq_zero_iff hmeas_lim).mpr hlim1
    rw [MeasureTheory.ae_iff]
    convert hcompl0 using 2
    ext ω
    simp [s, Filter.limsup_eq_iInf_iSup_of_nat, Filter.frequently_atTop]
  rw [← MeasureTheory.ae_all_iff] at hae_edge
  filter_upwards [hae_edge] with ω hω i j hij
  exact hω ⟨⟨i, j⟩, hij⟩

/-- Second Borel–Cantelli almost-sure edge recurrence and subsequential edge consensus under
i.i.d. pair interactions on a countable locally finite graph `G`. -/
theorem ae_frequently_edge_and_subseq_tendsto_norm_sub_pair {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] [Countable V]
    {G : SimpleGraph V} [G.LocallyFinite] (U : ℕ → Ω → SimpleGraph V) (ε : ℝ)
    (α : ℕ → Ω → V → ℝ) (x₀ : V → E)
    (hs_meas : ∀ i j, G.Adj i j → ∀ t, MeasurableSet {ω | (U t ω).Adj i j ∧ α t ω i < 1})
    (hs_indep : ∀ i j, G.Adj i j →
      ProbabilityTheory.iIndepSet (fun t ↦ {ω | (U t ω).Adj i j ∧ α t ω i < 1}) P)
    (hs_prob : ∀ i j, G.Adj i j →
      ∀ t, P {ω | (U t ω).Adj i j ∧ α t ω i < 1} = P {ω | (U 0 ω).Adj i j ∧ α 0 ω i < 1})
    (hs_pos : ∀ i j, G.Adj i j → 0 < P {ω | (U 0 ω).Adj i j ∧ α 0 ω i < 1})
    (hU_match : ∀ ω t, IsEdgeMatching (U t ω))
    (hα_mem : ∀ ω t i, α t ω i ∈ Set.Icc (0 : ℝ) 1)
    (hα_eq : ∀ ω t i j, G.Adj i j → (U t ω).Adj i j →
      ‖mixedHKTrajectory G (fun t ↦ U t ω ⊓ G) ε (fun t ↦ α t ω) x₀ t i -
        mixedHKTrajectory G (fun t ↦ U t ω ⊓ G) ε (fun t ↦ α t ω) x₀ t j‖ ≤ ε →
      α t ω i = α t ω j)
    (hα_sup : ∀ ω, ∃ αbar < 1, ∀ t i, α t ω i < 1 → α t ω i ≤ αbar)
    (hx₀_triv : IsHKDeltaTrivial ε x₀)
    (hx₀_sum : ∃ c : E, Summable (fun i : V ↦ ‖x₀ i - c‖ ^ 2)) :
    ∀ᵐ ω ∂P, ∀ i j : V, G.Adj i j →
      (∃ᶠ t in Filter.atTop, (U t ω).Adj i j ∧ α t ω i < 1) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        Filter.Tendsto
          (fun k ↦ ‖mixedHKTrajectory G (fun t ↦ U t ω ⊓ G) ε (fun t ↦ α t ω) x₀ (s k) i -
            mixedHKTrajectory G (fun t ↦ U t ω ⊓ G) ε (fun t ↦ α t ω) x₀ (s k) j‖)
          Filter.atTop (nhds 0) := by
  have hae := ae_frequently_edge_of_iIndep P G U α hs_meas hs_indep hs_prob hs_pos
  filter_upwards [hae] with ω hω i j hij
  have hfreq := hω i j hij
  exact ⟨hfreq, tendsto_subseq_norm_sub_mixedHKTrajectory_pair_of_frequently (hU_match ω) ε
    (hα_mem ω) (hα_eq ω) (hα_sup ω) hx₀_triv hx₀_sum hij
    (hfreq.mono fun _ h ↦ ⟨h.1, Or.inl h.2⟩)⟩

/-- Theorem `\label{Thm: consensus of mHK under pair interaction}`: on a countable, locally finite,
connected social graph `G`, under i.i.d. pair interactions selecting every social edge with positive
probability and non-stubborn rates uniformly bounded away from `1`, `‖x t i - x t j‖ → 0` as
`t → ∞` for all agents `i, j : V` almost surely. -/
theorem ae_tendsto_norm_sub_mixedHKTrajectory_pair_of_iIndep {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] [Countable V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG_conn : G.Connected)
    (U : ℕ → Ω → SimpleGraph V) (ε : ℝ) (α : ℕ → Ω → V → ℝ) (x₀ : V → E)
    (hs_meas : ∀ i j, G.Adj i j → ∀ t, MeasurableSet {ω | (U t ω).Adj i j ∧ α t ω i < 1})
    (hs_indep : ∀ i j, G.Adj i j →
      ProbabilityTheory.iIndepSet (fun t ↦ {ω | (U t ω).Adj i j ∧ α t ω i < 1}) P)
    (hs_prob : ∀ i j, G.Adj i j →
      ∀ t, P {ω | (U t ω).Adj i j ∧ α t ω i < 1} = P {ω | (U 0 ω).Adj i j ∧ α 0 ω i < 1})
    (hs_pos : ∀ i j, G.Adj i j → 0 < P {ω | (U 0 ω).Adj i j ∧ α 0 ω i < 1})
    (h_past_indep : ∀ i j, G.Adj i j → ∀ t,
      ProbabilityTheory.IndepFun
        (fun ω ↦ ‖mixedHKTrajectory G (fun s ↦ U s ω ⊓ G) ε (fun s ↦ α s ω) x₀ t i -
          mixedHKTrajectory G (fun s ↦ U s ω ⊓ G) ε (fun s ↦ α s ω) x₀ t j‖ ^ 2)
        ({ω | (U t ω).Adj i j ∧ α t ω i < 1}.indicator (fun _ ↦ (1 : ℝ))) P)
    (h_meas_dist : ∀ i j, G.Adj i j → ∀ t,
      Measurable (fun ω ↦ ‖mixedHKTrajectory G (fun s ↦ U s ω ⊓ G) ε (fun s ↦ α s ω) x₀ t i -
        mixedHKTrajectory G (fun s ↦ U s ω ⊓ G) ε (fun s ↦ α s ω) x₀ t j‖ ^ 2))
    (h_meas_Z : ∀ c : E, ∀ t,
      Measurable (fun ω ↦ ∑' k : V,
        ‖mixedHKTrajectory G (fun s ↦ U s ω ⊓ G) ε (fun s ↦ α s ω) x₀ t k - c‖ ^ 2))
    (hU_match : ∀ ω t, IsEdgeMatching (U t ω))
    (hα_mem : ∀ ω t i, α t ω i ∈ Set.Icc (0 : ℝ) 1)
    (hα_eq : ∀ ω t i j, G.Adj i j → (U t ω).Adj i j →
      ‖mixedHKTrajectory G (fun t ↦ U t ω ⊓ G) ε (fun t ↦ α t ω) x₀ t i -
        mixedHKTrajectory G (fun t ↦ U t ω ⊓ G) ε (fun t ↦ α t ω) x₀ t j‖ ≤ ε →
      α t ω i = α t ω j)
    (hα_sup : ∃ αbar < 1, ∀ ω t i, α t ω i < 1 → α t ω i ≤ αbar)
    (hx₀_triv : IsHKDeltaTrivial ε x₀)
    (hx₀_sum : ∃ c : E, Summable (fun i : V ↦ ‖x₀ i - c‖ ^ 2)) :
    ∀ᵐ ω ∂P, ∀ i j : V,
      Filter.Tendsto
        (fun t ↦ ‖mixedHKTrajectory G (fun t ↦ U t ω ⊓ G) ε (fun t ↦ α t ω) x₀ t i -
          mixedHKTrajectory G (fun t ↦ U t ω ⊓ G) ε (fun t ↦ α t ω) x₀ t j‖)
        Filter.atTop (nhds 0) := by
  classical
  let x : Ω → ℕ → V → E := fun ω ↦ mixedHKTrajectory G (fun t ↦ U t ω ⊓ G) ε (fun t ↦ α t ω) x₀
  obtain ⟨c, hc⟩ := hx₀_sum
  obtain ⟨αbar, hαbar_lt, hαbar⟩ := hα_sup
  set γ : ℝ := (1 - αbar) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  let Z : ℕ → Ω → ℝ := fun t ω ↦ 4 * ∑' k : V, ‖x ω t k - c‖ ^ 2
  set Z0_const : ℝ := 4 * ∑' k : V, ‖x₀ k - c‖ ^ 2
  have hZ_lyap : ∀ ω t,
      0 ≤ Z t ω ∧ Z (t + 1) ω + 4 * ∑' k : V, ‖x ω t k - x ω (t + 1) k‖ ^ 2 ≤ Z t ω :=
    fun ω t ↦
      ⟨(countablePairEnergy_lyapunov (hU_match ω) ε (hα_mem ω) (hα_eq ω) hc).2.2.1 t,
       (countablePairEnergy_lyapunov (hU_match ω) ε (hα_mem ω) (hα_eq ω) hc).2.2.2 t⟩
  have hZ_le_Z0 : ∀ ω t, Z t ω ≤ Z0_const := fun ω t ↦ by
    induction t with
    | zero => simp [Z, x, Z0_const]
    | succ t ih =>
      have hstep := (hZ_lyap ω t).2
      have hnonneg : 0 ≤ 4 * ∑' k : V, ‖x ω t k - x ω (t + 1) k‖ ^ 2 :=
        mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ sq_nonneg _)
      linarith
  have hZ_int : ∀ t, MeasureTheory.Integrable (Z t) P := fun t ↦
    MeasureTheory.Integrable.of_bound ((h_meas_Z c t).const_mul 4).aestronglyMeasurable
      Z0_const (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hZ_lyap ω t).1]; exact hZ_le_Z0 ω t)
  have hae_bc := ae_frequently_edge_of_iIndep P G U α hs_meas hs_indep hs_prob hs_pos
  have hae_edge : ∀ e : {p : V × V // G.Adj p.1 p.2},
      ∀ᵐ ω ∂P, Filter.Tendsto (fun t ↦ ‖x ω t e.1.1 - x ω t e.1.2‖) Filter.atTop (nhds 0) := by
    rintro ⟨⟨i, j⟩, hij⟩
    let s : ℕ → Set Ω := fun t ↦ {ω | (U t ω).Adj i j ∧ α t ω i < 1}
    let D : ℕ → Ω → ℝ := fun t ω ↦ ‖x ω t i - x ω t j‖ ^ 2
    have hD_bound : ∀ ω t, D t ω ≤ ε ^ 2 := fun ω t ↦
      pow_le_pow_left₀ (norm_nonneg _) ((isHKDeltaTrivial_iff.mp
        (hx₀_triv.mixedHKTrajectory G (fun r ↦ U r ω ⊓ G) ε (hα_mem ω) t)) i j) 2
    have hD_int : ∀ t, MeasureTheory.Integrable (D t) P := fun t ↦
      MeasureTheory.Integrable.of_bound (h_meas_dist i j hij t).aestronglyMeasurable (ε ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD_bound ω t)
    have hInd_int : ∀ t, MeasureTheory.Integrable ((s t).indicator (fun _ ↦ (1 : ℝ))) P := fun t ↦
      MeasureTheory.Integrable.of_bound
        ((measurable_const.indicator (hs_meas i j hij t)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s t <;> simp [hω])
    have hprod_int : ∀ t, MeasureTheory.Integrable
        (fun ω ↦ D t ω * (s t).indicator (fun _ ↦ (1 : ℝ)) ω) P := fun t ↦
      MeasureTheory.Integrable.of_bound
        (((h_meas_dist i j hij t).mul
          (measurable_const.indicator (hs_meas i j hij t))).aestronglyMeasurable)
        (ε ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          by_cases hω : ω ∈ s t
          · simp only [hω, Set.indicator_of_mem, abs_one, mul_one]; exact hD_bound ω t
          · simp only [hω, not_false_eq_true, Set.indicator_of_notMem, abs_zero, mul_zero]
            exact sq_nonneg _)
    have hpointwise : ∀ ω t,
        8 * γ ^ 2 * (D t ω * (s t).indicator (fun _ ↦ (1 : ℝ)) ω) ≤ Z t ω - Z (t + 1) ω := by
      intro ω t
      by_cases hω : ω ∈ s t
      · simp only [hω, Set.indicator_of_mem, mul_one]
        obtain ⟨hUt, hαi_lt⟩ := hω
        have hdist : ‖x ω t i - x ω t j‖ ≤ ε := (isHKDeltaTrivial_iff.mp
          (hx₀_triv.mixedHKTrajectory G (fun r ↦ U r ω ⊓ G) ε (hα_mem ω) t)) i j
        have hdist_ji : ‖x ω t j - x ω t i‖ ≤ ε := by rw [norm_sub_rev]; exact hdist
        have hαj_lt : α t ω j < 1 := by rwa [← hα_eq ω t i j hij hUt hdist]
        have hstep_i := norm_sub_step_pair_ge_of_adj (hU_match ω t) ε (hα_mem ω t) hij hUt hdist
          (hαbar ω t i hαi_lt)
        have hstep_j := norm_sub_step_pair_ge_of_adj (hU_match ω t) ε (hα_mem ω t) hij.symm
          hUt.symm hdist_ji (hαbar ω t j hαj_lt)
        rw [norm_sub_rev] at hstep_j
        have h2 := (countablePairEnergy_lyapunov (hU_match ω) ε (hα_mem ω) (hα_eq ω) hc).2.1 t
          |>.sum_le_tsum ({i, j} : Finset V) fun _ _ ↦ sq_nonneg _
        rw [Finset.sum_pair (G.ne_of_adj hij)] at h2
        have hsq_step : ∀ k : V,
            γ * ‖x ω t i - x ω t j‖ ≤ ‖x ω t k - mixedHKStep G (U t ω ⊓ G) ε (α t ω) (x ω t) k‖ →
            γ ^ 2 * D t ω ≤ ‖x ω t k - x ω (t + 1) k‖ ^ 2 := fun k hk ↦ by
          dsimp only [D, x]
          rw [congr_fun (mixedHKTrajectory_succ G (fun r ↦ U r ω ⊓ G) ε (fun r ↦ α r ω) x₀ t) k,
            ← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg hγ_pos.le (norm_nonneg _)) hk 2
        have hsq_i := hsq_step i hstep_i
        have hsq_j := hsq_step j hstep_j
        linarith [(hZ_lyap ω t).2]
      · simp only [hω, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
        have hts : 0 ≤ ∑' k : V, ‖x ω t k - x ω (t + 1) k‖ ^ 2 :=
          tsum_nonneg fun k ↦ sq_nonneg _
        linarith [(hZ_lyap ω t).2]
    set p0 : ℝ := P.real (s 0)
    have hp0_pos : 0 < p0 :=
      ENNReal.toReal_pos (hs_pos i j hij).ne' (MeasureTheory.measure_ne_top P _)
    have hint_step : ∀ t : ℕ,
        8 * γ ^ 2 * p0 * (∫ ω, D t ω ∂P) ≤ (∫ ω, Z t ω ∂P) - (∫ ω, Z (t + 1) ω ∂P) := by
      intro t
      have h1 := MeasureTheory.integral_mono ((hprod_int t).const_mul (8 * γ ^ 2))
        ((hZ_int t).sub (hZ_int (t + 1))) (fun ω ↦ hpointwise ω t)
      simp only [Pi.sub_apply] at h1
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub (hZ_int t) (hZ_int (t + 1))] at h1
      have hind := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
        (h_past_indep i j hij t) (hD_int t).aestronglyMeasurable (hInd_int t).aestronglyMeasurable
      change ∫ ω, D t ω * (s t).indicator 1 ω ∂P =
        (∫ ω, D t ω ∂P) * ∫ ω, (s t).indicator 1 ω ∂P at hind
      rw [MeasureTheory.integral_indicator_one (hs_meas i j hij t),
        show P.real (s t) = p0 by dsimp [p0, MeasureTheory.Measure.real]; rw [hs_prob i j hij t],
        show (1 : Ω → ℝ) = fun _ ↦ 1 from rfl] at hind
      rw [hind] at h1
      linarith
    have hsum_int : Summable (fun t : ℕ ↦ ∫ ω, D t ω ∂P) := by
      refine summable_of_sum_le (c := Z0_const / (8 * γ ^ 2 * p0))
        (fun t ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) fun F ↦ ?_
      obtain ⟨N, hN⟩ := F.exists_nat_subset_range
      have htele : ∀ n : ℕ, 8 * γ ^ 2 * p0 * ∑ t ∈ Finset.range n, ∫ ω, D t ω ∂P ≤
          (∫ ω, Z 0 ω ∂P) - (∫ ω, Z n ω ∂P) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add]; linarith [hint_step n]
      have hleN : ∑ t ∈ F, ∫ ω, D t ω ∂P ≤ ∑ t ∈ Finset.range N, ∫ ω, D t ω ∂P :=
        Finset.sum_le_sum_of_subset_of_nonneg hN
          fun _ _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
      have hZ0_int : ∫ ω, Z 0 ω ∂P ≤ Z0_const := by
        calc ∫ ω, Z 0 ω ∂P ≤ ∫ _ : Ω, Z0_const ∂P :=
              MeasureTheory.integral_mono (hZ_int 0) (MeasureTheory.integrable_const Z0_const)
                (fun ω ↦ hZ_le_Z0 ω 0)
          _ = Z0_const := by simp
      have hZN_nonneg : 0 ≤ ∫ ω, Z N ω ∂P :=
        MeasureTheory.integral_nonneg fun ω ↦ (hZ_lyap ω N).1
      have hc_pos : 0 < 8 * γ ^ 2 * p0 := by positivity
      have hboundN := htele N
      rw [le_div_iff₀ hc_pos]; nlinarith
    have hlint : ∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (D t ω) ∂P ≠ ⊤ := by
      rw [MeasureTheory.lintegral_tsum (f := fun t ω ↦ ENNReal.ofReal (D t ω))
        fun t ↦ (ENNReal.measurable_ofReal.comp (h_meas_dist i j hij t)).aemeasurable]
      have heq : ∀ t : ℕ, ∫⁻ ω, ENNReal.ofReal (D t ω) ∂P = ENNReal.ofReal (∫ ω, D t ω ∂P) :=
        fun t ↦ (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hD_int t)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      dsimp [D] at heq ⊢
      simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun t ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) hsum_int]
      exact ENNReal.ofReal_ne_top
    have hae_fin : ∀ᵐ ω ∂P, ∑' t : ℕ, ENNReal.ofReal (D t ω) < ⊤ :=
      MeasureTheory.ae_lt_top
        (Measurable.tsum fun t ↦ ENNReal.measurable_ofReal.comp (h_meas_dist i j hij t)) hlint
    filter_upwards [hae_fin] with ω hω
    have hsum_ω : Summable (fun t : ℕ ↦ D t ω) := by
      refine summable_of_sum_le (c := (∑' t : ℕ, ENNReal.ofReal (D t ω)).toReal)
        (fun _ ↦ sq_nonneg _) fun F ↦ ?_
      have hle1 : ∑ t ∈ F, ENNReal.ofReal (D t ω) ≤ ∑' t : ℕ, ENNReal.ofReal (D t ω) :=
        sum_le_tsum F
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hle1
      exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp hle1
    have hsq_tendsto : Filter.Tendsto (fun t : ℕ ↦ D t ω) Filter.atTop (nhds 0) :=
      hsum_ω.tendsto_atTop_zero
    have habs : Filter.Tendsto (fun t : ℕ ↦ |‖x ω t i - x ω t j‖|) Filter.atTop (nhds 0) := by
      simpa [D, Real.sqrt_sq_eq_abs] using hsq_tendsto.sqrt
    simpa [abs_of_nonneg (norm_nonneg _)] using habs
  rw [← MeasureTheory.ae_all_iff] at hae_edge
  filter_upwards [hae_bc, hae_edge] with ω _ hω i j
  obtain ⟨w⟩ := hG_conn i j
  induction w with
  | nil => simp
  | @cons u v w huv p ih =>
    have htri : ∀ t : ℕ,
        ‖x ω t u - x ω t w‖ ≤ ‖x ω t u - x ω t v‖ + ‖x ω t v - x ω t w‖ := fun t ↦ by
      calc ‖x ω t u - x ω t w‖ = ‖(x ω t u - x ω t v) + (x ω t v - x ω t w)‖ := by congr 1; abel
        _ ≤ ‖x ω t u - x ω t v‖ + ‖x ω t v - x ω t w‖ := norm_add_le _ _
    have hadd : Filter.Tendsto (fun t : ℕ ↦ ‖x ω t u - x ω t v‖ + ‖x ω t v - x ω t w‖)
        Filter.atTop (nhds 0) := by
      simpa using (hω ⟨⟨u, v⟩, huv⟩).add ih
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
      (fun _ ↦ norm_nonneg _) htri

end PairConsensus

end Papers.arxiv_2408_03713
