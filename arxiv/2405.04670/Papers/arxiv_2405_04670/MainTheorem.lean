module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Lenoir, "Isomorphisms between random
   $d$-hypergraphs", arXiv:2405.04670 (v1), https://arxiv.org/abs/2405.04670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2405_04670.SecondMoment

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two-Point Concentration and Induced-Subhypergraph Phase Transition for Random $d$-Hypergraphs

This module completes the proof of the main theorem and sharpness remark of Théo Lenoir,
*Isomorphisms between random $d$-hypergraphs*, `arXiv:2405.04670v1`, under standard Lean axioms,
together with concrete non-vacuity and separation benchmarks across all asymptotic regimes:

1. **Induced-subhypergraph monotonicity (`pairMeasure_real_isInducedEmbed_antitone_right`)**:
   coupling a uniform random $d$-hypergraph on `Fin M` to `Fin N₂` ($N_2 \le M$) via restriction
   along `Fin.castLEOrderEmb` shows that the probability of admitting an induced embedding into
   $\Gamma_1$ is antitone in the smaller vertex count.
2. **Product-measure two-point concentration and phase transition**:
   - Extended-real `Filter.liminf` positivity characterization
     `exists_pos_eventually_le_of_ereal_liminf_pos` avoiding real `ConditionallyCompleteLinearOrder`
     junk values on unbounded ratios such as $N_2(N_1) = N_1$.
   - Supercritical/comparable regime
     `tendsto_prob_largestCommonInducedSize_two_point_of_liminf_pos`: two-point concentration of
     `largestCommonInducedSize` at $\lfloor x_{N_1} \mp (\log_2 N_1)^{-1/d}\rfloor$ when
     $\liminf \frac{\log_2 N_2(N_1)}{(\log_2 N_1)^{1 - 1/(d - 1)}} > 0$.
   - Subcritical two-point regime
     `exists_tendsto_prob_largestCommonInducedSize_two_point_of_isLittleO`: two-point
     concentration at $\lfloor y_{N_1} \mp \mu_{N_1}\rfloor$ for a positive sequence
     $\mu_{N_1} \to 0$ when $\log_2 N_2 = o((\log_2 N_1)^{1 - 1/(d - 1)})$ and
     $N_2(N_1) > \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$ eventually.
   - Subcritical induced-inclusion regime `isLittleO_logb_of_eventually_le_floor`,
     `tendsto_prob_isInducedEmbed_of_eventually_le`, and combined `grosthm_part2`: high-probability
     induced embeddability of $\Gamma_2$ into $\Gamma_1$ when
     $N_2(N_1) \le \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$ eventually.
3. **Random-variable formulation (`grosthm_rv_part1`, `grosthm_rv_part2a`, `grosthm_rv_part2b`,
   `grosthm_rv`)**:
   transferring all regimes to arbitrary sequences of probability spaces $(\Omega_{N_1}, P_{N_1})$
   and independent uniform random $d$-hypergraphs $(\Gamma_1, \Gamma_2)$ via `HasLaw` and
   `IndepFun`.
4. **Sharpness at the inclusion threshold
   (`tendsto_prob_not_isInducedEmbed_at_threshold_add_two`)**:
   at $N_2(N_1) = \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor + 2$, with probability tending to
   $1$, $\Gamma_2$ does not embed as an induced subhypergraph into $\Gamma_1$.
5. **Intended-domain benchmark and non-vacuity witnesses**:
   explicit non-isomorphic $3$-uniform hypergraphs on `Fin 4` with largest common induced size $3$,
   the Chatterjee–Diaconis diagonal regime $N_2(N_1) = N_1$ for all $d \ge 3$, an unboundedly
   growing subcritical non-inclusion sequence, and an unboundedly growing subcritical inclusion
   sequence.

## Main declarations

- `Papers.arxiv_2405_04670.pairMeasure_real_isInducedEmbed_antitone_right`
- `Papers.arxiv_2405_04670.exists_pos_eventually_le_of_ereal_liminf_pos`
- `Papers.arxiv_2405_04670.tendsto_prob_largestCommonInducedSize_two_point_of_liminf_pos`
- `Papers.arxiv_2405_04670.exists_tendsto_prob_largestCommonInducedSize_two_point_of_isLittleO`
- `Papers.arxiv_2405_04670.isLittleO_logb_of_eventually_le_floor`,
  `tendsto_prob_isInducedEmbed_of_eventually_le`, `grosthm_part2`
- `Papers.arxiv_2405_04670.grosthm_rv_part1`, `grosthm_rv_part2a`, `grosthm_rv_part2b`,
  `grosthm_rv`
- `Papers.arxiv_2405_04670.tendsto_prob_not_isInducedEmbed_at_threshold_add_two`
- `Papers.arxiv_2405_04670.exists_nonIso_three_uniform_largestCommonInducedSize_eq_three`,
  `diagonal_regime_two_point_concentration`,
  `exists_subcritical_two_point_and_non_inclusion_regime`,
  `exists_growing_subcritical_inclusion_regime`

## Source correspondence

- `main.tex`:
  - Lines 131–143 (`\label{grosthm}`, Eqs. `\label{defx}`) and
    lines 432–457 (proof of Theorem 1.1):
    - Item 1 (lines 135–137, 434–440): `exists_pos_eventually_le_of_ereal_liminf_pos`,
      `tendsto_prob_largestCommonInducedSize_two_point_of_liminf_pos`, `grosthm_rv_part1`.
    - Item 2a (lines 138–139, 444–452):
      `exists_tendsto_prob_largestCommonInducedSize_two_point_of_isLittleO`, `grosthm_rv_part2a`.
    - Item 2b and monotonicity coupling (lines 140–141, 454–456):
      `pairMeasure_real_isInducedEmbed_antitone_right`,
      `isLittleO_logb_of_eventually_le_floor`, `tendsto_prob_isInducedEmbed_of_eventually_le`,
      `grosthm_part2`, `grosthm_rv_part2b`, `grosthm_rv`.
  - Line 145 (sharpness remark at $\lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor + 2$):
    `tendsto_prob_not_isInducedEmbed_at_threshold_add_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04670

open Asymptotics Bornology Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### 1. Induced-subhypergraph monotonicity under uniform random hypergraph restriction -/

/-- Monotonicity of induced embeddability in the smaller random hypergraph size: for $N_2 \le M$,
the probability that $\Gamma_2'$ (on `Fin M`) embeds as an induced subhypergraph into $\Gamma_1$
(on `Fin N₁`) is at most the probability that $\Gamma_2$ (on `Fin N₂`) embeds as an induced
subhypergraph into $\Gamma_1$. -/
theorem pairMeasure_real_isInducedEmbed_antitone_right {d N₁ N₂ M : ℕ} (h : N₂ ≤ M) :
    (pairMeasure d N₁ M).real
      {p | ∃ f : Fin M → Fin N₁, p.2.IsInducedEmbed p.1 f} ≤
    (pairMeasure d N₁ N₂).real
      {p | ∃ f : Fin N₂ → Fin N₁, p.2.IsInducedEmbed p.1 f} := by
  rw [pairMeasure_real_eq_integral_fst, pairMeasure_real_eq_integral_fst]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun G₁ ↦ ?_
  dsimp only
  let ι : Fin N₂ ↪ Fin M := (Fin.castLEOrderEmb h).toEmbedding
  rw [← map_induceTuple_uniformHypergraphMeasure ι,
    map_measureReal_apply Measurable.of_discrete
      (DiscreteMeasurableSpace.forall_measurableSet _)]
  refine measureReal_mono fun H hH ↦ ?_
  change ∃ f : Fin N₂ → Fin N₁, (induceTuple H ι).IsInducedEmbed G₁ f
  rw [← exists_induceTuple_eq_iff_exists_isInducedEmbed]
  rcases exists_induceTuple_eq_iff_exists_isInducedEmbed.mpr hH with ⟨I, hI⟩
  exact ⟨ι.trans I, by rw [← induceTuple_trans, hI]⟩

/-! ### 2. Asymptotic, integer-floor, and high-probability intersection helpers -/

/-- Extended-real lower limit positivity characterization: for any sequence $f : \mathbb{N} \to
\mathbb{R}$, the `EReal`-valued `Filter.liminf` along `Filter.atTop` is strictly positive iff $f$
is eventually bounded below by some positive real constant $c > 0$. -/
theorem exists_pos_eventually_le_of_ereal_liminf_pos {f : ℕ → ℝ} :
    (0 : EReal) < Filter.liminf (fun n ↦ (f n : EReal)) Filter.atTop ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ f n := by
  rw [Filter.liminf_eq, lt_sSup_iff]
  constructor
  · rintro ⟨a, ha, h0a⟩
    induction a using EReal.rec with
    | bot => exact absurd h0a not_lt_bot
    | coe r =>
      exact ⟨r, by exact_mod_cast h0a, ha.mono fun _ hn ↦ EReal.coe_le_coe_iff.mp hn⟩
    | top =>
      refine ⟨1, one_pos, ha.mono fun _ hn ↦ ?_⟩
      exact EReal.coe_le_coe_iff.mp (le_top.trans hn)
  · rintro ⟨c, hc, hcf⟩
    exact ⟨(c : EReal), hcf.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn, by exact_mod_cast hc⟩

private theorem floor_eq_or_eq_of_two_mul_lt_one {x ε : ℝ} {z : ℤ}
    (hε : 2 * ε < 1) (hlo : ⌊x - ε⌋ ≤ z) (hhi : z ≤ ⌊x + ε⌋) :
    z = ⌊x - ε⌋ ∨ z = ⌊x + ε⌋ := by
  have hgt : x - ε - 1 < (⌊x - ε⌋ : ℝ) := Int.sub_one_lt_floor (x - ε)
  have hle : (⌊x + ε⌋ : ℝ) ≤ x + ε := Int.floor_le (x + ε)
  have hlt_real : (⌊x + ε⌋ : ℝ) < ((⌊x - ε⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlt_int : ⌊x + ε⌋ < ⌊x - ε⌋ + 2 := Int.cast_lt.mp hlt_real
  omega

private theorem tendsto_prob_of_eventually_inter_subset {d : ℕ} {N₂ : ℕ → ℕ}
    {A B C : ∀ N₁,
      Set (TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin (N₂ N₁)))}
    (hA : Tendsto (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real (A N₁)) atTop (𝓝 1))
    (hB : Tendsto (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real (B N₁)) atTop (𝓝 1))
    (hsub : ∀ᶠ N₁ in atTop, A N₁ ∩ B N₁ ⊆ C N₁) :
    Tendsto (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real (C N₁)) atTop (𝓝 1) := by
  have hlow : Tendsto
      (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real (A N₁) +
        (pairMeasure d N₁ (N₂ N₁)).real (B N₁) - 1)
      atTop (𝓝 1) := by
    simpa using (hA.add hB).sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hsub] with N₁ hN₁
  let μ := pairMeasure d N₁ (N₂ N₁)
  have hcompl_inter : 1 - μ.real (A N₁ ∩ B N₁) = μ.real ((A N₁ ∩ B N₁)ᶜ) :=
    (probReal_compl_eq_one_sub (DiscreteMeasurableSpace.forall_measurableSet _)).symm
  have hunion : μ.real ((A N₁ ∩ B N₁)ᶜ) ≤ μ.real (A N₁)ᶜ + μ.real (B N₁)ᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le (A N₁)ᶜ (B N₁)ᶜ
  have hcomplA : μ.real (A N₁)ᶜ = 1 - μ.real (A N₁) :=
    probReal_compl_eq_one_sub (DiscreteMeasurableSpace.forall_measurableSet _)
  have hcomplB : μ.real (B N₁)ᶜ = 1 - μ.real (B N₁) :=
    probReal_compl_eq_one_sub (DiscreteMeasurableSpace.forall_measurableSet _)
  have hinter_le : μ.real (A N₁ ∩ B N₁) ≤ μ.real (C N₁) := measureReal_mono hN₁
  linarith

private theorem isBounded_range_of_tendsto_zero {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) : IsBounded (Set.range g) := by
  rcases (Metric.tendsto_atTop.mp hg) 1 one_pos with ⟨N₀, hN₀⟩
  let S : Finset ℝ := (Finset.range (N₀ + 1)).image (fun n ↦ |g n|)
  have hS_ne : S.Nonempty := ⟨|g 0|, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
  let M : ℝ := max 1 (S.max' hS_ne)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Real.norm_eq_abs]
  rcases lt_or_ge n N₀ with hlt | hge
  · have hmem : |g n| ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    exact (Finset.le_max' S |g n| hmem).trans (le_max_right 1 _)
  · have hd : |g n| < 1 := by simpa [Real.dist_eq] using hN₀ n hge
    exact hd.le.trans (le_max_left 1 _)

private theorem tendsto_logb_two_natCast_atTop :
    Tendsto (fun N₁ : ℕ ↦ Real.logb 2 (N₁ : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun N₁ : ℕ ↦ Real.log (N₁ : ℝ) / Real.log 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos one_lt_two)
  exact hlog.congr fun _ ↦ Real.log_div_log.symm

private theorem tendsto_rpow_neg_inv_logb_zero {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun N₁ : ℕ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (div_pos one_pos (Nat.cast_pos.mpr (by omega : 0 < d)))).comp
    tendsto_logb_two_natCast_atTop

private theorem tendsto_rpow_neg_inv_div_log_log_atTop {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) :
    Tendsto
      (fun N₁ : ℕ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) /
        (Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) /
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))))
      atTop atTop := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let δ : ℝ := 1 / ((d : ℝ) - 1) - 1 / (d : ℝ)
  have hδ_pos : 0 < δ :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  have hlog_atTop := tendsto_log_geomMeanSize_atTop hN₂_pos
  have hdiv_nhdsGT : Tendsto (fun x : ℝ ↦ Real.log x / x ^ δ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) δ)
  have hinv_atTop :
      Tendsto (fun N₁ ↦ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ δ /
        Real.log (Real.log (geomMeanSize N₁ (N₂ N₁)))) atTop atTop :=
    ((Tendsto.inv_tendsto_nhdsGT_zero hdiv_nhdsGT).comp hlog_atTop).congr fun _ ↦ inv_div _ _
  let c₀ : ℝ := (2 / Real.log 2) ^ (-(1 / (d : ℝ)))
  have hc₀_pos : 0 < c₀ :=
    Real.rpow_pos_of_pos (div_pos two_pos (Real.log_pos one_lt_two)) _
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hc₀_pos hinv_atTop)
  filter_upwards [eventually_ge_atTop 2,
    hlog_atTop.eventually_gt_atTop (1 : ℝ)] with N₁ hN1_2 hL_gt1
  have hN1_1 : 1 ≤ N₁ := by omega
  let L := Real.log (geomMeanSize N₁ (N₂ N₁))
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hlogL_pos : 0 < Real.log L := Real.log_pos hL_gt1
  have hlogb_pos : 0 < Real.logb 2 (N₁ : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < N₁))
  have hsqrt_le : Real.log (N₁ : ℝ) / 2 ≤ L := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1_1))
      (geomMeanSize_ge_sqrt_left N₁ (hN₂_pos N₁ hN1_1))
    rwa [Real.log_sqrt (Nat.cast_nonneg N₁)] at h
  have hlogb_le : Real.logb 2 (N₁ : ℝ) ≤ (2 / Real.log 2) * L := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    calc Real.log (N₁ : ℝ) ≤ 2 * L := by linarith
      _ = (2 / Real.log 2) * L * Real.log 2 := by field_simp [hlog2_pos.ne']
  have hneg_exp : -(1 / (d : ℝ)) ≤ 0 := by
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith
  have hrpow_ge :
      c₀ * L ^ (-(1 / (d : ℝ))) ≤ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) := by
    rw [← Real.mul_rpow (div_pos two_pos (Real.log_pos one_lt_two)).le hL_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hlogb_pos hlogb_le hneg_exp
  have hrpow_combine : L ^ (-(1 / (d : ℝ))) * L ^ (1 / ((d : ℝ) - 1)) = L ^ δ := by
    rw [← Real.rpow_add hL_pos]; dsimp only [δ]; ring_nf
  have hrpow_d1_pos : 0 < L ^ (1 / ((d : ℝ) - 1)) := Real.rpow_pos_of_pos hL_pos _
  calc c₀ * (L ^ δ / Real.log L)
      = (c₀ * L ^ (-(1 / (d : ℝ)))) * L ^ (1 / ((d : ℝ) - 1)) / Real.log L := by
          rw [mul_assoc, hrpow_combine, mul_div_assoc]
    _ ≤ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) *
          L ^ (1 / ((d : ℝ) - 1)) / Real.log L := by gcongr
    _ = (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) /
          (Real.log L / L ^ (1 / ((d : ℝ) - 1))) := by rw [div_div_eq_mul_div]

private theorem tendsto_div_rpow_neg_of_div_log_log {d : ℕ} {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) {ε : ℕ → ℝ}
    (hgg : Tendsto
      (fun N₁ ↦ ε N₁ /
        (Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) /
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))))
      atTop atTop) :
    Tendsto
      (fun N₁ ↦ ε N₁ / (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (-(1 / ((d : ℝ) - 1))))
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hgg
  filter_upwards [hgg.eventually_ge_atTop 0,
    (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop (Real.exp 1)] with N₁ h0 hLe
  let L := Real.log (geomMeanSize N₁ (N₂ N₁))
  have hL_pos : 0 < L := (Real.exp_pos 1).trans_le hLe
  have hlogL1 : 1 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 1) hLe; rwa [Real.log_exp] at h
  have hrpow_pos : 0 < L ^ (1 / ((d : ℝ) - 1)) := Real.rpow_pos_of_pos hL_pos _
  have hdenom_pos : 0 < Real.log L / L ^ (1 / ((d : ℝ) - 1)) :=
    div_pos (zero_lt_one.trans_le hlogL1) hrpow_pos
  have hε0 : 0 ≤ ε N₁ :=
    (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le_of_gt hdenom_pos))
  calc ε N₁ / (Real.log L / L ^ (1 / ((d : ℝ) - 1)))
      = (ε N₁ * L ^ (1 / ((d : ℝ) - 1))) / Real.log L := div_div_eq_mul_div _ _ _
    _ ≤ ε N₁ * L ^ (1 / ((d : ℝ) - 1)) := div_le_self (mul_nonneg hε0 hrpow_pos.le) hlogL1
    _ = ε N₁ / L ^ (-(1 / ((d : ℝ) - 1))) := by rw [Real.rpow_neg hL_pos.le, div_inv_eq_mul]

private theorem targetX_sub_targetY_nonneg {d N₁ N₂ : ℕ} (hd : 3 ≤ d)
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    0 ≤ targetX d N₁ N₂ - targetY d N₁ := by
  rw [targetX_def, targetY_def]
  have hlogb1 : 0 ≤ Real.logb 2 (N₁ : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hN₁)
  have hlogb_le : Real.logb 2 (N₁ : ℝ) ≤ Real.logb 2 ((N₁ : ℝ) * (N₂ : ℝ)) :=
    Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hN₁)
      (le_mul_of_one_le_right (Nat.cast_nonneg N₁) (by exact_mod_cast hN₂))
  have hexp0 : 0 ≤ 1 / ((d : ℝ) - 1) := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    exact div_nonneg zero_le_one (by linarith)
  have hrpow := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hlogb1)
    (mul_le_mul_of_nonneg_left hlogb_le (Nat.cast_nonneg d.factorial)) hexp0
  linarith

private theorem tendsto_targetX_sub_targetY_zero {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁)
    (ho : (fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[atTop]
      (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1)))) :
    Tendsto (fun N₁ ↦ targetX d N₁ (N₂ N₁) - targetY d N₁) atTop (𝓝 0) := by
  let p : ℝ := 1 / ((d : ℝ) - 1)
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_le_one : p ≤ 1 := by dsimp only [p]; rw [div_le_iff₀ (by linarith)]; linarith
  have hdiv_zero : Tendsto
      (fun N₁ ↦ (d.factorial : ℝ) ^ p *
        (Real.logb 2 (N₂ N₁ : ℝ) / (Real.logb 2 (N₁ : ℝ)) ^ (1 - p)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul ho.tendsto_div_nhds_zero
  refine squeeze_zero' ?_ ?_ hdiv_zero
  · filter_upwards [eventually_ge_atTop 1] with N₁ hN1
    exact targetX_sub_targetY_nonneg hd hN1 (hN₂_pos N₁ hN1)
  · filter_upwards [eventually_ge_atTop 2] with N₁ hN1_2
    have hN1_1 : 1 ≤ N₁ := by omega
    have hN2_1 : 1 ≤ N₂ N₁ := hN₂_pos N₁ hN1_1
    let L₁ := Real.logb 2 (N₁ : ℝ)
    let L₂ := Real.logb 2 (N₂ N₁ : ℝ)
    have hL₁_pos : 0 < L₁ := Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < N₁))
    have hL₂_nn : 0 ≤ L₂ := Real.logb_nonneg one_lt_two (by exact_mod_cast hN2_1)
    let t : ℝ := L₂ / L₁
    have ht_nn : 0 ≤ t := div_nonneg hL₂_nn hL₁_pos.le
    have hlogb_mul : Real.logb 2 ((N₁ : ℝ) * (N₂ N₁ : ℝ)) = L₁ * (1 + t) := by
      rw [Real.logb_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
      change L₁ + L₂ = L₁ * (1 + L₂ / L₁)
      rw [mul_add, mul_one, mul_div_cancel₀ _ hL₁_pos.ne']
    have hrpow_1t : (1 + t) ^ p - 1 ≤ t := by
      have hle := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + t) hp_le_one
      rw [Real.rpow_one] at hle; linarith
    have hdf_nn : 0 ≤ (d.factorial : ℝ) := Nat.cast_nonneg _
    have hdiff_eq :
        targetX d N₁ (N₂ N₁) - targetY d N₁ =
          (d.factorial : ℝ) ^ p * L₁ ^ p * ((1 + t) ^ p - 1) := by
      rw [targetX_def, targetY_def, hlogb_mul]
      change ((d.factorial : ℝ) * (L₁ * (1 + t))) ^ p + (d : ℝ) / 2 -
          (((d.factorial : ℝ) * L₁) ^ p + (d : ℝ) / 2) = _
      rw [← mul_assoc, Real.mul_rpow (mul_nonneg hdf_nn hL₁_pos.le) (by linarith),
        Real.mul_rpow hdf_nn hL₁_pos.le]
      ring
    have hexp_ident : L₁ ^ p * (L₂ / L₁) = L₂ / L₁ ^ (1 - p) := by
      have h1 : L₁ ^ p / L₁ = (L₁ ^ (1 - p))⁻¹ := by
        calc L₁ ^ p / L₁ = L₁ ^ p / L₁ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = L₁ ^ (p - 1) := (Real.rpow_sub hL₁_pos p 1).symm
          _ = L₁ ^ (-(1 - p)) := by congr 1; ring
          _ = (L₁ ^ (1 - p))⁻¹ := Real.rpow_neg hL₁_pos.le (1 - p)
      calc L₁ ^ p * (L₂ / L₁) = L₂ * (L₁ ^ p / L₁) := by ring
        _ = L₂ * (L₁ ^ (1 - p))⁻¹ := by rw [h1]
        _ = L₂ / L₁ ^ (1 - p) := div_eq_mul_inv L₂ _
    rw [hdiff_eq]
    calc (d.factorial : ℝ) ^ p * L₁ ^ p * ((1 + t) ^ p - 1)
        ≤ (d.factorial : ℝ) ^ p * L₁ ^ p * t :=
          mul_le_mul_of_nonneg_left hrpow_1t (by positivity)
      _ = (d.factorial : ℝ) ^ p * (L₁ ^ p * (L₂ / L₁)) := by dsimp only [t]; ring
      _ = (d.factorial : ℝ) ^ p * (L₂ / L₁ ^ (1 - p)) := by rw [hexp_ident]

private theorem eventually_targetY_add_le_self {d : ℕ} (hd : 3 ≤ d) (C : ℝ) :
    ∀ᶠ N₁ in atTop, targetY d N₁ + C ≤ (N₁ : ℝ) := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_little :
      (fun x : ℝ ↦ (Real.log x) ^ (1 / ((d : ℝ) - 1))) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (1 / ((d : ℝ) - 1)) one_pos
  have hdiv_zero :
      Tendsto (fun N₁ : ℕ ↦ (Real.log (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) / (N₁ : ℝ))
        atTop (𝓝 0) := by
    refine (hlog_little.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N₁ _
    dsimp only [Function.comp_def]
    rw [Real.rpow_one]
  let K : ℝ := ((d.factorial : ℝ) / Real.log 2) ^ (1 / ((d : ℝ) - 1))
  have hK_half : ∀ᶠ N₁ : ℕ in atTop,
      K * ((Real.log (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) / (N₁ : ℝ)) < 1 / 2 := by
    have hlim : Tendsto
        (fun N₁ : ℕ ↦ K * ((Real.log (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) / (N₁ : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hdiv_zero
    exact hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hN_large : ∀ᶠ N₁ : ℕ in atTop, 2 * ((d : ℝ) / 2 + C) ≤ (N₁ : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ((d : ℝ) / 2 + C))
  filter_upwards [eventually_ge_atTop 2, hK_half, hN_large] with N₁ hN1_2 hKh hNl
  have hN1_pos : 0 < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (N₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₁))
  have hterm :
      ((d.factorial : ℝ) * Real.logb 2 (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) =
        K * (Real.log (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) := by
    rw [Real.logb]
    have hmul : (d.factorial : ℝ) * (Real.log (N₁ : ℝ) / Real.log 2) =
        ((d.factorial : ℝ) / Real.log 2) * Real.log (N₁ : ℝ) := by ring
    rw [hmul, Real.mul_rpow (div_pos (Nat.cast_pos.mpr d.factorial_pos)
      (Real.log_pos one_lt_two)).le hlog_nn]
  have h1 : K * (Real.log (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) < (1 / 2 : ℝ) * (N₁ : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hKh hN1_pos
    have hsimp : K * ((Real.log (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) / (N₁ : ℝ)) * (N₁ : ℝ) =
        K * (Real.log (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) := by field_simp [hN1_pos.ne']
    rwa [hsimp] at hmul
  rw [targetY_def, hterm]
  linarith

private theorem isLittleO_logb_of_eventually_le_targetY_add {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) {C : ℝ}
    (h_ub : ∀ᶠ N₁ in atTop, (N₂ N₁ : ℝ) ≤ targetY d N₁ + C) :
    (fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[atTop]
      (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let q : ℝ := 1 - 1 / ((d : ℝ) - 1)
  have hq_pos : 0 < q := by dsimp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hp_le_one : 1 / ((d : ℝ) - 1) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  let M : ℝ := (d.factorial : ℝ) ^ (1 / ((d : ℝ) - 1)) + (d : ℝ) + |C| + 2
  have hM_gt1 : 1 < M := by
    dsimp only [M]
    have h1 : 0 ≤ (d.factorial : ℝ) ^ (1 / ((d : ℝ) - 1)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2 : 0 ≤ |C| := abs_nonneg C
    linarith
  have hcomp_little :
      (fun N₁ : ℕ ↦ Real.log (Real.logb 2 (N₁ : ℝ))) =o[atTop]
        (fun N₁ : ℕ ↦ (Real.logb 2 (N₁ : ℝ)) ^ q) :=
    (isLittleO_log_rpow_atTop hq_pos).comp_tendsto tendsto_logb_two_natCast_atTop
  refine IsBigO.trans_isLittleO ?_ hcomp_little
  refine IsBigO.of_bound ((Real.log M + 1) / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2, h_ub,
    tendsto_logb_two_natCast_atTop.eventually_ge_atTop (Real.exp 1)] with N₁ hN1_2 hub hL_exp
  have hN1_1 : 1 ≤ N₁ := by omega
  have hN2_1 : 1 ≤ N₂ N₁ := hN₂_pos N₁ hN1_1
  let x := Real.logb 2 (N₁ : ℝ)
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hL_exp
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hL_exp
    rwa [Real.log_exp] at h
  have hlogb_N2_nn : 0 ≤ Real.logb 2 (N₂ N₁ : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hN2_1)
  have hrpow_le_x :
      ((d.factorial : ℝ) * x) ^ (1 / ((d : ℝ) - 1)) ≤
        (d.factorial : ℝ) ^ (1 / ((d : ℝ) - 1)) * x := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) hx_pos.le]
    have hx_rpow : x ^ (1 / ((d : ℝ) - 1)) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx_ge1 hp_le_one
    exact mul_le_mul_of_nonneg_left hx_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hN2_le_Mx : (N₂ N₁ : ℝ) ≤ M * x := by
    have hC_le : C ≤ |C| := le_abs_self C
    have hd_half : (d : ℝ) / 2 + C ≤ ((d : ℝ) + |C| + 2) * x := by
      calc (d : ℝ) / 2 + C
          ≤ (d : ℝ) + |C| + 2 := by linarith
        _ ≤ ((d : ℝ) + |C| + 2) * x := le_mul_of_one_le_right (by positivity) hx_ge1
    rw [targetY_def] at hub
    change (N₂ N₁ : ℝ) ≤ ((d.factorial : ℝ) * x) ^ (1 / ((d : ℝ) - 1)) + (d : ℝ) / 2 + C at hub
    dsimp only [M]
    linarith
  have hlogb_ub :
      Real.logb 2 (N₂ N₁ : ℝ) ≤ ((Real.log M + 1) / Real.log 2) * Real.log x := by
    rw [Real.logb]
    refine (div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le).trans_eq
      (div_mul_eq_mul_div _ _ _).symm
    calc Real.log (N₂ N₁ : ℝ)
        ≤ Real.log (M * x) := Real.log_le_log (Nat.cast_pos.mpr hN2_1) hN2_le_Mx
      _ = Real.log M + Real.log x := Real.log_mul (zero_lt_one.trans hM_gt1).ne' hx_pos.ne'
      _ ≤ Real.log M * Real.log x + Real.log x :=
          add_le_add_left (le_mul_of_one_le_right (Real.log_pos hM_gt1).le hlogx_ge1) _
      _ = (Real.log M + 1) * Real.log x := by ring
  rw [Real.norm_of_nonneg hlogb_N2_nn, Real.norm_of_nonneg (zero_le_one.trans hlogx_ge1)]
  exact hlogb_ub

/-! ### 3. Two-point concentration and induced-inclusion phase transition on `pairMeasure` -/

/-- **Two-point concentration in the supercritical/comparable regime**: let $d \ge 3$ and
$1 \le N_2(N_1) \le N_1$ for all $N_1 \ge 1$. If
$\liminf_{N_1 \to \infty} \frac{\log_2 N_2(N_1)}{(\log_2 N_1)^{1 - 1/(d - 1)}} > 0$ in `EReal`,
then with probability tending to $1$ under `pairMeasure d N₁ (N₂ N₁)`, the largest common induced
subhypergraph has size either $\lfloor x_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$ or
$\lfloor x_{N_1} + (\log_2 N_1)^{-1/d}\rfloor$. -/
theorem tendsto_prob_largestCommonInducedSize_two_point_of_liminf_pos {d : ℕ} (hd : 3 ≤ d)
    {N₂ : ℕ → ℕ} (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    (hliminf : (0 : EReal) < Filter.liminf
      (fun N₁ ↦ (((Real.logb 2 (N₂ N₁ : ℝ) /
        (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) : ℝ) : EReal))
      Filter.atTop) :
    Filter.Tendsto
      (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
        {p | (largestCommonInducedSize p.1 p.2 : ℤ) =
            ⌊targetX d N₁ (N₂ N₁) - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ ∨
          (largestCommonInducedSize p.1 p.2 : ℤ) =
            ⌊targetX d N₁ (N₂ N₁) + (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋})
      Filter.atTop (nhds 1) := by
  rcases exists_pos_eventually_le_of_ereal_liminf_pos.mp hliminf with ⟨c, hc_pos, hc_ev⟩
  let ε : ℕ → ℝ := fun N₁ ↦ if N₁ ≤ 1 then 1 else (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))
  have hε_eq : ε =ᶠ[atTop] fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with N₁ hN1
    dsimp only [ε]; rw [ite_eq_right (by omega : ¬ N₁ ≤ 1)]
  have hε_zero : Tendsto ε atTop (𝓝 0) :=
    (tendsto_rpow_neg_inv_logb_zero hd).congr' hε_eq.symm
  have hε_bdd : IsBounded (Set.range ε) := isBounded_range_of_tendsto_zero hε_zero
  have hε_gg_lower : Tendsto
      (fun N₁ ↦ ε N₁ /
        (Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) /
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))))
      atTop atTop :=
    (tendsto_rpow_neg_inv_div_log_log_atTop hd hN₂_pos).congr'
      (hε_eq.mono fun _ h ↦ by dsimp only; rw [h])
  have hε_gg_upper := tendsto_div_rpow_neg_of_div_log_log hN₂_pos hε_gg_lower
  have hN₂_ge : ∀ᶠ N₁ in atTop, ⌊targetX d N₁ (N₂ N₁) - ε N₁⌋ ≤ (N₂ N₁ : ℤ) := by
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    let q : ℝ := 1 - 1 / ((d : ℝ) - 1)
    have hq_pos : 0 < q := by dsimp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hp_le_q : 1 / ((d : ℝ) - 1) ≤ q := by
      dsimp only [q]; rw [le_sub_iff_add_le, ← two_mul, mul_one_div, div_le_one (by linarith)]
      linarith
    let u : ℕ → ℝ := fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ q
    have hu_atTop : Tendsto u atTop atTop :=
      (tendsto_rpow_atTop hq_pos).comp tendsto_logb_two_natCast_atTop
    let K₁ : ℝ := (2 * (d.factorial : ℝ)) ^ (1 / ((d : ℝ) - 1)) + (d : ℝ) / 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hcL_pos : 0 < (c * Real.log 2) ^ 2 / 4 := by positivity
    filter_upwards [eventually_ge_atTop 2, hc_ev,
      hu_atTop.eventually_ge_atTop (max 1 (K₁ / ((c * Real.log 2) ^ 2 / 4)))] with
      N₁ hN1_2 hcN hu_ge
    have hN1_1 : 1 ≤ N₁ := by omega
    have hN2_1 : 1 ≤ N₂ N₁ := hN₂_pos N₁ hN1_1
    have hN2_le_N1 : N₂ N₁ ≤ N₁ := hN₂_le N₁ hN1_1
    have hlogb_ge1 : 1 ≤ Real.logb 2 (N₁ : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ ≤ Real.logb 2 (N₁ : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast hN1_2)
    have hu_pos : 0 < u N₁ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hlogb_ge1) q
    have hcu_le : c * u N₁ ≤ Real.logb 2 (N₂ N₁ : ℝ) := (le_div_iff₀ hu_pos).mp hcN
    have hexp_le_N2 : Real.exp (c * Real.log 2 * u N₁) ≤ (N₂ N₁ : ℝ) := by
      have hlog_ge : c * Real.log 2 * u N₁ ≤ Real.log (N₂ N₁ : ℝ) := by
        rw [Real.logb] at hcu_le
        have h := mul_le_mul_of_nonneg_right hcu_le hlog2_pos.le
        rw [div_mul_cancel₀ _ hlog2_pos.ne'] at h; linarith
      exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log (Nat.cast_pos.mpr hN2_1))
    have hquad_le_exp :
        ((c * Real.log 2) ^ 2 / 4) * (u N₁) ^ 2 ≤ Real.exp (c * Real.log 2 * u N₁) := by
      let x : ℝ := c * Real.log 2 * u N₁ / 2
      have hsq : x ^ 2 ≤ (Real.exp x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) 2
      have hexp2 : (Real.exp x) ^ 2 = Real.exp (c * Real.log 2 * u N₁) := by
        rw [sq, ← Real.exp_add]; dsimp only [x]; ring_nf
      rw [hexp2] at hsq
      calc ((c * Real.log 2) ^ 2 / 4) * (u N₁) ^ 2 = x ^ 2 := by dsimp only [x]; ring
        _ ≤ Real.exp (c * Real.log 2 * u N₁) := hsq
    have htx_le_K1u : targetX d N₁ (N₂ N₁) ≤ K₁ * u N₁ := by
      have hprod_le : (N₁ : ℝ) * (N₂ N₁ : ℝ) ≤ (N₁ : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN2_le_N1) (Nat.cast_nonneg N₁)
      have hlogb_prod : Real.logb 2 ((N₁ : ℝ) * (N₂ N₁ : ℝ)) ≤ 2 * Real.logb 2 (N₁ : ℝ) := by
        calc Real.logb 2 ((N₁ : ℝ) * (N₂ N₁ : ℝ))
            ≤ Real.logb 2 ((N₁ : ℝ) ^ 2) :=
              Real.logb_le_logb_of_le one_lt_two
                (mul_pos (Nat.cast_pos.mpr hN1_1) (Nat.cast_pos.mpr hN2_1)) hprod_le
          _ = 2 * Real.logb 2 (N₁ : ℝ) := by
              rw [← Real.rpow_natCast (N₁ : ℝ) 2, Real.logb_rpow_eq_mul_logb_of_pos
                (Nat.cast_pos.mpr hN1_1)]
              norm_num
      have hexp0 : 0 ≤ 1 / ((d : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      have hmul_prod :
          (d.factorial : ℝ) * Real.logb 2 ((N₁ : ℝ) * (N₂ N₁ : ℝ)) ≤
            2 * (d.factorial : ℝ) * Real.logb 2 (N₁ : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hlogb_prod (Nat.cast_nonneg d.factorial)
        linarith
      have hrpow_prod :
          ((d.factorial : ℝ) * Real.logb 2 ((N₁ : ℝ) * (N₂ N₁ : ℝ))) ^ (1 / ((d : ℝ) - 1)) ≤
            (2 * (d.factorial : ℝ)) ^ (1 / ((d : ℝ) - 1)) * u N₁ := by
        calc ((d.factorial : ℝ) * Real.logb 2 ((N₁ : ℝ) * (N₂ N₁ : ℝ))) ^ (1 / ((d : ℝ) - 1))
            ≤ (2 * (d.factorial : ℝ) * Real.logb 2 (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) :=
              Real.rpow_le_rpow
                (mul_nonneg (Nat.cast_nonneg _)
                  (Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.mul_pos hN1_1 hN2_1)))
                hmul_prod hexp0
          _ = (2 * (d.factorial : ℝ)) ^ (1 / ((d : ℝ) - 1)) *
                (Real.logb 2 (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) :=
              Real.mul_rpow (by positivity) (zero_le_one.trans hlogb_ge1)
          _ ≤ (2 * (d.factorial : ℝ)) ^ (1 / ((d : ℝ) - 1)) * u N₁ :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hlogb_ge1 hp_le_q) (by positivity)
      have hu1 : 1 ≤ u N₁ := (le_max_left _ _).trans hu_ge
      rw [targetX_def]; dsimp only [K₁]
      linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (d : ℝ) / 2) hu1]
    have hK1_le_quad : K₁ * u N₁ ≤ ((c * Real.log 2) ^ 2 / 4) * (u N₁) ^ 2 := by
      have hu_div : K₁ / ((c * Real.log 2) ^ 2 / 4) ≤ u N₁ := (le_max_right _ _).trans hu_ge
      have hK1 : K₁ ≤ ((c * Real.log 2) ^ 2 / 4) * u N₁ := by
        linarith [(div_le_iff₀ hcL_pos).mp hu_div]
      calc K₁ * u N₁ ≤ (((c * Real.log 2) ^ 2 / 4) * u N₁) * u N₁ :=
            mul_le_mul_of_nonneg_right hK1 hu_pos.le
        _ = ((c * Real.log 2) ^ 2 / 4) * (u N₁) ^ 2 := by ring
    have hε_nn : 0 ≤ ε N₁ := by
      dsimp only [ε]; rw [ite_eq_right (by omega : ¬ N₁ ≤ 1)]
      exact Real.rpow_nonneg (zero_le_one.trans hlogb_ge1) _
    exact Int.floor_le_iff.mpr ((by linarith : targetX d N₁ (N₂ N₁) - ε N₁ ≤ (N₂ N₁ : ℝ)).trans_lt
      (lt_add_one _))
  have hlo := tendsto_prob_largestCommonInducedSize_ge_floor_sub hd hN₂_pos hN₂_le
    hε_bdd hε_gg_lower hN₂_ge
  have hhi := tendsto_prob_largestCommonInducedSize_le_floor_add hd hN₂_pos hN₂_le
    hε_bdd hε_gg_upper
  have h2ε_lt : ∀ᶠ N₁ in atTop, 2 * ε N₁ < 1 := by
    have hlim : Tendsto (fun N₁ ↦ 2 * ε N₁) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hε_zero
    exact hlim.eventually (gt_mem_nhds one_pos)
  refine tendsto_prob_of_eventually_inter_subset hlo hhi ?_
  filter_upwards [hε_eq, h2ε_lt] with N₁ hεN h2ε p ⟨hp_lo, hp_hi⟩
  simp only [Set.mem_ofPred_eq] at hp_lo hp_hi ⊢
  rw [← hεN]
  exact floor_eq_or_eq_of_two_mul_lt_one h2ε hp_lo hp_hi

/-- **Two-point concentration in the subcritical regime above the inclusion threshold**: let
$d \ge 3$ and $1 \le N_2(N_1) \le N_1$ for all $N_1 \ge 1$. Assume
$\log_2 N_2(N_1) = o((\log_2 N_1)^{1 - 1/(d - 1)})$ and eventually
$N_2(N_1) > \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$. Then there exists a sequence
$\mu : \mathbb{N} \to \mathbb{R}$ with $\mu_{N_1} > 0$ for all $N_1 \ge 1$ and $\mu_{N_1} \to 0$
such that with probability tending to $1$ under `pairMeasure d N₁ (N₂ N₁)`, the largest common
induced subhypergraph has size either $\lfloor y_{N_1} - \mu_{N_1}\rfloor$ or
$\lfloor y_{N_1} + \mu_{N_1}\rfloor$. -/
theorem exists_tendsto_prob_largestCommonInducedSize_two_point_of_isLittleO {d : ℕ} (hd : 3 ≤ d)
    {N₂ : ℕ → ℕ} (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    (ho : (fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[Filter.atTop]
      (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))))
    (hcond : ∀ᶠ N₁ in Filter.atTop,
      ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ < (N₂ N₁ : ℤ)) :
    ∃ μ : ℕ → ℝ,
      (∀ N₁, 1 ≤ N₁ → 0 < μ N₁) ∧
      Filter.Tendsto μ Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
          {p | (largestCommonInducedSize p.1 p.2 : ℤ) = ⌊targetY d N₁ - μ N₁⌋ ∨
            (largestCommonInducedSize p.1 p.2 : ℤ) = ⌊targetY d N₁ + μ N₁⌋})
        Filter.atTop (nhds 1) := by
  let a₁ : ℕ → ℝ := fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))
  let δ : ℕ → ℝ := fun N₁ ↦ targetX d N₁ (N₂ N₁) - targetY d N₁
  let a₃ : ℕ → ℝ := fun N₁ ↦
    Real.log (Real.log (geomMeanSize N₁ (N₂ N₁))) /
      (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))
  let u : ℕ → ℝ := fun N₁ ↦
    if N₁ ≤ 1 then 1 else max (a₁ N₁) (max (δ N₁) |a₃ N₁|)
  let μ : ℕ → ℝ := fun N₁ ↦ Real.sqrt (u N₁)
  have hu_pos : ∀ N₁, 0 < u N₁ := fun N₁ ↦ by
    dsimp only [u]
    split_ifs with h1
    · exact one_pos
    · have hgt1 : (1 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 1 < N₁)
      have ha₁_pos : 0 < a₁ N₁ :=
        Real.rpow_pos_of_pos (Real.logb_pos one_lt_two hgt1) _
      exact ha₁_pos.trans_le (le_max_left _ _)
  have hμ_pos : ∀ N₁, 0 < μ N₁ := fun N₁ ↦ Real.sqrt_pos.mpr (hu_pos N₁)
  have ha₁_zero : Tendsto a₁ atTop (𝓝 0) := tendsto_rpow_neg_inv_logb_zero hd
  have hδ_zero : Tendsto δ atTop (𝓝 0) := tendsto_targetX_sub_targetY_zero hd hN₂_pos ho
  have ha₃_zero : Tendsto a₃ atTop (𝓝 0) := by
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hp_pos : 0 < 1 / ((d : ℝ) - 1) := div_pos one_pos (by linarith)
    exact (isLittleO_log_rpow_atTop hp_pos).tendsto_div_nhds_zero.comp
      (tendsto_log_geomMeanSize_atTop hN₂_pos)
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hmax : Tendsto (fun N₁ ↦ max (a₁ N₁) (max (δ N₁) |a₃ N₁|)) atTop (𝓝 0) := by
      simpa using ha₁_zero.max (hδ_zero.max ha₃_zero.abs)
    refine hmax.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N₁ hN1
    have hnot : ¬ N₁ ≤ 1 := by omega
    dsimp only [u]
    rw [ite_eq_right hnot]
  have hμ_zero : Tendsto μ atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hu_zero
    rwa [Real.sqrt_zero] at hcomp
  have hμ_nhdsGT : Tendsto μ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hμ_zero
      (Eventually.of_forall hμ_pos)
  have hμ_inv_atTop : Tendsto (fun N₁ ↦ (μ N₁)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero hμ_nhdsGT
  let ε_sub : ℕ → ℝ := fun N₁ ↦ μ N₁ + δ N₁
  let ε_add : ℕ → ℝ := fun N₁ ↦ μ N₁ - δ N₁
  have hε_sub_bdd : IsBounded (Set.range ε_sub) :=
    isBounded_range_of_tendsto_zero (by simpa [ε_sub] using hμ_zero.add hδ_zero)
  have hε_add_bdd : IsBounded (Set.range ε_add) :=
    isBounded_range_of_tendsto_zero (by simpa [ε_add] using hμ_zero.sub hδ_zero)
  have hlog_atTop := tendsto_log_geomMeanSize_atTop hN₂_pos
  have hε_sub_gg : Tendsto (fun N₁ ↦ ε_sub N₁ / a₃ N₁) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hμ_inv_atTop
    filter_upwards [eventually_ge_atTop 2,
      hlog_atTop.eventually_ge_atTop (Real.exp 1)] with N₁ hN1_2 hLe
    have hN1_1 : 1 ≤ N₁ := by omega
    have hδ_nn : 0 ≤ δ N₁ := targetX_sub_targetY_nonneg hd hN1_1 (hN₂_pos N₁ hN1_1)
    let L := Real.log (geomMeanSize N₁ (N₂ N₁))
    have hL_pos : 0 < L := (Real.exp_pos 1).trans_le hLe
    have hlogL1 : 1 ≤ Real.log L := by
      have h := Real.log_le_log (Real.exp_pos 1) hLe; rwa [Real.log_exp] at h
    have ha₃_pos : 0 < a₃ N₁ :=
      div_pos (zero_lt_one.trans_le hlogL1) (Real.rpow_pos_of_pos hL_pos _)
    have ha₃_le_u : a₃ N₁ ≤ u N₁ := by
      dsimp only [u]; rw [ite_eq_right (by omega : ¬ N₁ ≤ 1)]
      exact (le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hu_sq : u N₁ = (μ N₁) ^ 2 := (Real.sq_sqrt (hu_pos N₁).le).symm
    have hμ_ne : μ N₁ ≠ 0 := (hμ_pos N₁).ne'
    calc (μ N₁)⁻¹
        = μ N₁ / (μ N₁) ^ 2 := by field_simp [hμ_ne]
      _ = μ N₁ / u N₁ := by rw [hu_sq]
      _ ≤ μ N₁ / a₃ N₁ := div_le_div_of_nonneg_left (hμ_pos N₁).le ha₃_pos ha₃_le_u
      _ ≤ (μ N₁ + δ N₁) / a₃ N₁ := div_le_div_of_nonneg_right (by linarith) ha₃_pos.le
  have hε_add_gg : Tendsto
      (fun N₁ ↦ ε_add N₁ / (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (-(1 / ((d : ℝ) - 1))))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hμ_inv_atTop)
    filter_upwards [eventually_ge_atTop 2,
      hμ_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlog_atTop.eventually_ge_atTop (Real.exp 1)] with N₁ hN1_2 hμ_half hLe
    let L := Real.log (geomMeanSize N₁ (N₂ N₁))
    have hL_pos : 0 < L := (Real.exp_pos 1).trans_le hLe
    have hlogL1 : 1 ≤ Real.log L := by
      have h := Real.log_le_log (Real.exp_pos 1) hLe; rwa [Real.log_exp] at h
    have hrpow_pos : 0 < L ^ (-(1 / ((d : ℝ) - 1))) := Real.rpow_pos_of_pos hL_pos _
    have hu_sq : u N₁ = (μ N₁) ^ 2 := (Real.sq_sqrt (hu_pos N₁).le).symm
    have hδ_le_u : δ N₁ ≤ u N₁ := by
      dsimp only [u]; rw [ite_eq_right (by omega : ¬ N₁ ≤ 1)]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hδ_le_half_μ : δ N₁ ≤ (1 / 2 : ℝ) * μ N₁ := by
      calc δ N₁ ≤ u N₁ := hδ_le_u
        _ = μ N₁ * μ N₁ := by rw [hu_sq, sq]
        _ ≤ (1 / 2 : ℝ) * μ N₁ := mul_le_mul_of_nonneg_right hμ_half.le (hμ_pos N₁).le
    have hε_add_ge : (1 / 2 : ℝ) * μ N₁ ≤ ε_add N₁ := by dsimp only [ε_add]; linarith
    have hrpow_le_u : L ^ (-(1 / ((d : ℝ) - 1))) ≤ u N₁ := by
      have ha₃_ge : L ^ (-(1 / ((d : ℝ) - 1))) ≤ a₃ N₁ := by
        dsimp only [a₃]; rw [Real.rpow_neg hL_pos.le, ← one_div]
        exact div_le_div_of_nonneg_right hlogL1 (Real.rpow_nonneg hL_pos.le _)
      dsimp only [u]; rw [ite_eq_right (by omega : ¬ N₁ ≤ 1)]
      exact ha₃_ge.trans ((le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hμ_ne : μ N₁ ≠ 0 := (hμ_pos N₁).ne'
    calc (1 / 2 : ℝ) * (μ N₁)⁻¹
        = ((1 / 2 : ℝ) * μ N₁) / (μ N₁) ^ 2 := by field_simp [hμ_ne]
      _ = ((1 / 2 : ℝ) * μ N₁) / u N₁ := by rw [hu_sq]
      _ ≤ ((1 / 2 : ℝ) * μ N₁) / L ^ (-(1 / ((d : ℝ) - 1))) :=
          div_le_div_of_nonneg_left (by positivity) hrpow_pos hrpow_le_u
      _ ≤ ε_add N₁ / L ^ (-(1 / ((d : ℝ) - 1))) :=
          div_le_div_of_nonneg_right hε_add_ge hrpow_pos.le
  have hN₂_ge_sub : ∀ᶠ N₁ in atTop, ⌊targetX d N₁ (N₂ N₁) - ε_sub N₁⌋ ≤ (N₂ N₁ : ℤ) := by
    filter_upwards [eventually_ge_atTop 2,
      hu_zero.eventually (gt_mem_nhds one_pos), hcond] with N₁ hN1_2 hu_lt1 hcN
    have ha₁_le_u : a₁ N₁ ≤ u N₁ := by
      dsimp only [u]; rw [ite_eq_right (by omega : ¬ N₁ ≤ 1)]; exact le_max_left _ _
    have hu_le_μ : u N₁ ≤ μ N₁ := by
      have hμ_le1 : μ N₁ ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hu_lt1.le
      calc u N₁ = μ N₁ * μ N₁ := by rw [← sq, Real.sq_sqrt (hu_pos N₁).le]
        _ ≤ 1 * μ N₁ := mul_le_mul_of_nonneg_right hμ_le1 (hμ_pos N₁).le
        _ = μ N₁ := one_mul _
    have hid_sub : targetX d N₁ (N₂ N₁) - ε_sub N₁ = targetY d N₁ - μ N₁ := by
      dsimp only [ε_sub, δ]; ring
    rw [hid_sub]
    exact (Int.floor_mono (by linarith : targetY d N₁ - μ N₁ ≤ targetY d N₁ - a₁ N₁)).trans hcN.le
  have hlo := tendsto_prob_largestCommonInducedSize_ge_floor_sub hd hN₂_pos hN₂_le
    hε_sub_bdd hε_sub_gg hN₂_ge_sub
  have hhi := tendsto_prob_largestCommonInducedSize_le_floor_add hd hN₂_pos hN₂_le
    hε_add_bdd hε_add_gg
  have h2μ_lt : ∀ᶠ N₁ in atTop, 2 * μ N₁ < 1 := by
    have hlim : Tendsto (fun N₁ ↦ 2 * μ N₁) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hμ_zero
    exact hlim.eventually (gt_mem_nhds one_pos)
  refine ⟨μ, fun N₁ _ ↦ hμ_pos N₁, hμ_zero, ?_⟩
  refine tendsto_prob_of_eventually_inter_subset hlo hhi ?_
  filter_upwards [h2μ_lt] with N₁ h2μ p ⟨hp_lo, hp_hi⟩
  simp only [Set.mem_ofPred_eq] at hp_lo hp_hi ⊢
  have hid_sub : targetX d N₁ (N₂ N₁) - ε_sub N₁ = targetY d N₁ - μ N₁ := by
    dsimp only [ε_sub, δ]; ring
  have hid_add : targetX d N₁ (N₂ N₁) + ε_add N₁ = targetY d N₁ + μ N₁ := by
    dsimp only [ε_add, δ]; ring
  rw [hid_sub] at hp_lo; rw [hid_add] at hp_hi
  exact floor_eq_or_eq_of_two_mul_lt_one h2μ hp_lo hp_hi

/-- Any positive sequence $N_2(N_1)$ eventually bounded above by
$\lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$ automatically lies in the subcritical regime
$\log_2 N_2(N_1) = o((\log_2 N_1)^{1 - 1/(d - 1)})$ for $d \ge 3$. -/
theorem isLittleO_logb_of_eventually_le_floor {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁)
    (hnot_cond : ∀ᶠ N₁ in Filter.atTop,
      (N₂ N₁ : ℤ) ≤ ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋) :
    (fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[Filter.atTop]
      (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) := by
  refine isLittleO_logb_of_eventually_le_targetY_add hd hN₂_pos (C := 0) ?_
  filter_upwards [eventually_ge_atTop 2, hnot_cond] with N₁ _ hle
  have hcast : (N₂ N₁ : ℝ) ≤ (⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ : ℝ) := by
    exact_mod_cast hle
  have hfl := Int.floor_le (targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))))
  have hrpow_nn : 0 ≤ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) :=
    Real.rpow_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ N₁))) _
  linarith

/-- **Subcritical induced-inclusion theorem**: let $d \ge 3$ and $0 < N_2(N_1)$ for all
$N_1 \ge 1$. If eventually $N_2(N_1) \le \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$, then with
probability tending to $1$ under `pairMeasure d N₁ (N₂ N₁)`, $\Gamma_2$ embeds as an induced
subhypergraph into $\Gamma_1$. -/
theorem tendsto_prob_isInducedEmbed_of_eventually_le {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁)
    (hnot_cond : ∀ᶠ N₁ in Filter.atTop,
      (N₂ N₁ : ℤ) ≤ ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋) :
    Filter.Tendsto
      (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
        {p | ∃ f : Fin (N₂ N₁) → Fin N₁, p.2.IsInducedEmbed p.1 f})
      Filter.atTop (nhds 1) := by
  let f_thr : ℕ → ℤ := fun N₁ ↦ ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋
  have hf_le_self : ∀ᶠ N₁ in atTop, f_thr N₁ ≤ (N₁ : ℤ) := by
    filter_upwards [eventually_ge_atTop 2, eventually_targetY_add_le_self hd 0] with N₁ _ hty
    have hrpow_nn : 0 ≤ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) :=
      Real.rpow_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ N₁))) _
    exact Int.floor_le_iff.mpr
      ((by linarith : targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) ≤ (N₁ : ℝ)).trans_lt
        (lt_add_one _))
  let M : ℕ → ℕ := fun N₁ ↦
    if 1 ≤ N₁ ∧ (N₂ N₁ : ℤ) ≤ f_thr N₁ ∧ f_thr N₁ ≤ (N₁ : ℤ) then (f_thr N₁).toNat else 1
  have hM_pos : ∀ N₁, 1 ≤ N₁ → 0 < M N₁ := fun N₁ hN1 ↦ by
    dsimp only [M]; split_ifs with h
    · have := hN₂_pos N₁ hN1; omega
    · exact one_pos
  have hM_le : ∀ N₁, 1 ≤ N₁ → M N₁ ≤ N₁ := fun N₁ hN1 ↦ by
    dsimp only [M]; split_ifs with h
    · have hN2 := hN₂_pos N₁ hN1
      have hcast : ((f_thr N₁).toNat : ℤ) = f_thr N₁ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hcast.trans_le h.2.2
    · exact hN1
  have hM_ev : ∀ᶠ N₁ in atTop, (M N₁ : ℤ) = f_thr N₁ ∧ N₂ N₁ ≤ M N₁ := by
    filter_upwards [eventually_ge_atTop 1, hnot_cond, hf_le_self] with N₁ hN1 hnot hf_le
    have hcond_M : 1 ≤ N₁ ∧ (N₂ N₁ : ℤ) ≤ f_thr N₁ ∧ f_thr N₁ ≤ (N₁ : ℤ) := ⟨hN1, hnot, hf_le⟩
    have hN2 := hN₂_pos N₁ hN1
    have hM_eq : M N₁ = (f_thr N₁).toNat := by dsimp only [M]; rw [ite_eq_left hcond_M]
    have hM_int : (M N₁ : ℤ) = f_thr N₁ := hM_eq ▸ Int.toNat_of_nonneg (by omega)
    exact ⟨hM_int, by exact_mod_cast hnot.trans_eq hM_int.symm⟩
  have ho_M : (fun N₁ ↦ Real.logb 2 (M N₁ : ℝ)) =o[atTop]
      (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) :=
    isLittleO_logb_of_eventually_le_floor hd hM_pos (hM_ev.mono fun _ h ↦ h.1.le)
  let δ_M : ℕ → ℝ := fun N₁ ↦ targetX d N₁ (M N₁) - targetY d N₁
  have hδ_M_zero : Tendsto δ_M atTop (𝓝 0) := tendsto_targetX_sub_targetY_zero hd hM_pos ho_M
  let ε_base : ℕ → ℝ := fun N₁ ↦ if N₁ ≤ 1 then 1 else (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))
  let ε_M : ℕ → ℝ := fun N₁ ↦ ε_base N₁ + δ_M N₁
  have hε_base_zero : Tendsto ε_base atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_inv_logb_zero hd).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N₁ hN1
    dsimp only [ε_base]; rw [ite_eq_right (by omega : ¬ N₁ ≤ 1)]
  have hε_M_bdd : IsBounded (Set.range ε_M) :=
    isBounded_range_of_tendsto_zero (by simpa [ε_M] using hε_base_zero.add hδ_M_zero)
  have hε_M_gg : Tendsto
      (fun N₁ ↦ ε_M N₁ /
        (Real.log (Real.log (geomMeanSize N₁ (M N₁))) /
          (Real.log (geomMeanSize N₁ (M N₁))) ^ (1 / ((d : ℝ) - 1))))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_rpow_neg_inv_div_log_log_atTop hd hM_pos)
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_log_geomMeanSize_atTop hM_pos).eventually_gt_atTop (1 : ℝ)] with N₁ hN1_2 hL_gt1
    have hnot : ¬ N₁ ≤ 1 := by omega
    have hδ_nn : 0 ≤ δ_M N₁ := targetX_sub_targetY_nonneg hd (by omega) (hM_pos N₁ (by omega))
    let L := Real.log (geomMeanSize N₁ (M N₁))
    have hdenom_pos : 0 < Real.log L / L ^ (1 / ((d : ℝ) - 1)) :=
      div_pos (Real.log_pos hL_gt1) (Real.rpow_pos_of_pos (zero_lt_one.trans hL_gt1) _)
    have hbase : ε_base N₁ = (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) := by
      dsimp only [ε_base]
      rw [ite_eq_right hnot]
    dsimp only [ε_M]
    rw [hbase]
    exact div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
  have hM_ge_floor : ∀ᶠ N₁ in atTop, ⌊targetX d N₁ (M N₁) - ε_M N₁⌋ ≤ (M N₁ : ℤ) := by
    filter_upwards [eventually_ge_atTop 2, hM_ev] with N₁ hN1_2 ⟨hM_int, _⟩
    have hnot : ¬ N₁ ≤ 1 := by omega
    have hid : targetX d N₁ (M N₁) - ε_M N₁ =
        targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) := by
      dsimp only [ε_M, ε_base, δ_M]
      rw [ite_eq_right hnot]
      ring
    rw [hid, hM_int]
  have hM_prob := tendsto_prob_largestCommonInducedSize_ge_floor_sub hd hM_pos hM_le
    hε_M_bdd hε_M_gg hM_ge_floor
  have hM_embed : Tendsto
      (fun N₁ ↦ (pairMeasure d N₁ (M N₁)).real
        {p | ∃ f : Fin (M N₁) → Fin N₁, p.2.IsInducedEmbed p.1 f})
      atTop (𝓝 1) := by
    refine hM_prob.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hM_ev] with N₁ hN1_2 ⟨hM_int, _⟩
    have hnot : ¬ N₁ ≤ 1 := by omega
    have hid : targetX d N₁ (M N₁) - ε_M N₁ =
        targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) := by
      dsimp only [ε_M, ε_base, δ_M]
      rw [ite_eq_right hnot]
      ring
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, hid]
    change f_thr N₁ ≤ (largestCommonInducedSize p.1 p.2 : ℤ) ↔ _
    rw [← hM_int, ← largestCommonInducedSize_eq_right_iff_isInducedEmbed (by omega : 1 ≤ d)]
    have hle_right : largestCommonInducedSize p.1 p.2 ≤ M N₁ := by
      simpa using largestCommonInducedSize_le_right (G₁ := p.1) (G₂ := p.2) (by omega : 1 ≤ d)
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hM_embed tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hM_ev] with N₁ ⟨_, hN2_le_M⟩
  exact pairMeasure_real_isInducedEmbed_antitone_right hN2_le_M

/-- **Combined subcritical dichotomy on `pairMeasure`**: under $d \ge 3$, $1 \le N_2(N_1) \le N_1$,
and $\log_2 N_2(N_1) = o((\log_2 N_1)^{1 - 1/(d - 1)})$, either $N_2(N_1)$ eventually exceeds
$\lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$ and `largestCommonInducedSize` concentrates on two
points around $y_{N_1}$, or $N_2(N_1) \le \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$ eventually
and $\Gamma_2$ embeds as an induced subhypergraph into $\Gamma_1$ with high probability. -/
theorem grosthm_part2 {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    (ho : (fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[Filter.atTop]
      (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1)))) :
    ((∀ᶠ N₁ in Filter.atTop,
        ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ < (N₂ N₁ : ℤ)) →
      ∃ μ : ℕ → ℝ,
        (∀ N₁, 1 ≤ N₁ → 0 < μ N₁) ∧
        Filter.Tendsto μ Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
            {p | (largestCommonInducedSize p.1 p.2 : ℤ) = ⌊targetY d N₁ - μ N₁⌋ ∨
              (largestCommonInducedSize p.1 p.2 : ℤ) = ⌊targetY d N₁ + μ N₁⌋})
          Filter.atTop (nhds 1)) ∧
    ((∀ᶠ N₁ in Filter.atTop,
        (N₂ N₁ : ℤ) ≤ ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋) →
      Filter.Tendsto
        (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
          {p | ∃ f : Fin (N₂ N₁) → Fin N₁, p.2.IsInducedEmbed p.1 f})
        Filter.atTop (nhds 1)) :=
  ⟨exists_tendsto_prob_largestCommonInducedSize_two_point_of_isLittleO hd hN₂_pos hN₂_le ho,
    tendsto_prob_isInducedEmbed_of_eventually_le hd hN₂_pos⟩

/-! ### 4. Random-variable formulation via `HasLaw` and `IndepFun` -/

/-- **Supercritical/comparable two-point concentration for independent random $d$-hypergraphs**:
random-variable formulation on arbitrary probability spaces $(\Omega_{N_1}, P_{N_1})$ when
$\liminf_{N_1 \to \infty} \frac{\log_2 N_2(N_1)}{(\log_2 N_1)^{1 - 1/(d - 1)}} > 0$. -/
theorem grosthm_rv_part1 {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {Ω : ℕ → Type*} [∀ N₁, MeasurableSpace (Ω N₁)] {P : ∀ N₁, MeasureTheory.Measure (Ω N₁)}
    {Γ₁ : ∀ N₁, Ω N₁ → TauCeti.UniformHypergraph d (Fin N₁)}
    {Γ₂ : ∀ N₁, Ω N₁ → TauCeti.UniformHypergraph d (Fin (N₂ N₁))}
    (hΓ₁ : ∀ N₁, 1 ≤ N₁ →
      ProbabilityTheory.HasLaw (Γ₁ N₁) (uniformHypergraphMeasure d (Fin N₁)) (P N₁))
    (hΓ₂ : ∀ N₁, 1 ≤ N₁ →
      ProbabilityTheory.HasLaw (Γ₂ N₁) (uniformHypergraphMeasure d (Fin (N₂ N₁))) (P N₁))
    (hind : ∀ N₁, 1 ≤ N₁ → ProbabilityTheory.IndepFun (Γ₁ N₁) (Γ₂ N₁) (P N₁))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun N₁ ↦ (((Real.logb 2 (N₂ N₁ : ℝ) /
        (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) : ℝ) : EReal))
      Filter.atTop) :
    Filter.Tendsto
      (fun N₁ ↦ (P N₁).real
        {ω | (largestCommonInducedSize (Γ₁ N₁ ω) (Γ₂ N₁ ω) : ℤ) =
            ⌊targetX d N₁ (N₂ N₁) - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ ∨
          (largestCommonInducedSize (Γ₁ N₁ ω) (Γ₂ N₁ ω) : ℤ) =
            ⌊targetX d N₁ (N₂ N₁) + (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋})
      Filter.atTop (nhds 1) := by
  refine (tendsto_prob_largestCommonInducedSize_two_point_of_liminf_pos hd hN₂_pos hN₂_le
    hliminf).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N₁ hN1
  exact (measureReal_pair_eq_of_indepFun (hΓ₁ N₁ hN1) (hΓ₂ N₁ hN1) (hind N₁ hN1) _).symm

/-- **Subcritical two-point concentration for independent random $d$-hypergraphs**:
random-variable formulation on arbitrary probability spaces $(\Omega_{N_1}, P_{N_1})$ when
$\log_2 N_2(N_1) = o((\log_2 N_1)^{1 - 1/(d - 1)})$ and eventually
$N_2(N_1) > \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$. -/
theorem grosthm_rv_part2a {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {Ω : ℕ → Type*} [∀ N₁, MeasurableSpace (Ω N₁)] {P : ∀ N₁, MeasureTheory.Measure (Ω N₁)}
    {Γ₁ : ∀ N₁, Ω N₁ → TauCeti.UniformHypergraph d (Fin N₁)}
    {Γ₂ : ∀ N₁, Ω N₁ → TauCeti.UniformHypergraph d (Fin (N₂ N₁))}
    (hΓ₁ : ∀ N₁, 1 ≤ N₁ →
      ProbabilityTheory.HasLaw (Γ₁ N₁) (uniformHypergraphMeasure d (Fin N₁)) (P N₁))
    (hΓ₂ : ∀ N₁, 1 ≤ N₁ →
      ProbabilityTheory.HasLaw (Γ₂ N₁) (uniformHypergraphMeasure d (Fin (N₂ N₁))) (P N₁))
    (hind : ∀ N₁, 1 ≤ N₁ → ProbabilityTheory.IndepFun (Γ₁ N₁) (Γ₂ N₁) (P N₁))
    (ho : (fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[Filter.atTop]
      (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))))
    (hcond : ∀ᶠ N₁ in Filter.atTop,
      ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ < (N₂ N₁ : ℤ)) :
    ∃ μ : ℕ → ℝ,
      (∀ N₁, 1 ≤ N₁ → 0 < μ N₁) ∧
      Filter.Tendsto μ Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun N₁ ↦ (P N₁).real
          {ω | (largestCommonInducedSize (Γ₁ N₁ ω) (Γ₂ N₁ ω) : ℤ) = ⌊targetY d N₁ - μ N₁⌋ ∨
            (largestCommonInducedSize (Γ₁ N₁ ω) (Γ₂ N₁ ω) : ℤ) = ⌊targetY d N₁ + μ N₁⌋})
        Filter.atTop (nhds 1) := by
  rcases exists_tendsto_prob_largestCommonInducedSize_two_point_of_isLittleO hd hN₂_pos hN₂_le
    ho hcond with ⟨μ, hμ_pos, hμ_zero, hprob⟩
  refine ⟨μ, hμ_pos, hμ_zero, hprob.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N₁ hN1
  exact (measureReal_pair_eq_of_indepFun (hΓ₁ N₁ hN1) (hΓ₂ N₁ hN1) (hind N₁ hN1) _).symm

/-- **Subcritical induced-inclusion theorem for independent random $d$-hypergraphs**:
random-variable formulation on arbitrary probability spaces $(\Omega_{N_1}, P_{N_1})$ when
eventually $N_2(N_1) \le \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$. -/
theorem grosthm_rv_part2b {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁)
    {Ω : ℕ → Type*} [∀ N₁, MeasurableSpace (Ω N₁)] {P : ∀ N₁, MeasureTheory.Measure (Ω N₁)}
    {Γ₁ : ∀ N₁, Ω N₁ → TauCeti.UniformHypergraph d (Fin N₁)}
    {Γ₂ : ∀ N₁, Ω N₁ → TauCeti.UniformHypergraph d (Fin (N₂ N₁))}
    (hΓ₁ : ∀ N₁, 1 ≤ N₁ →
      ProbabilityTheory.HasLaw (Γ₁ N₁) (uniformHypergraphMeasure d (Fin N₁)) (P N₁))
    (hΓ₂ : ∀ N₁, 1 ≤ N₁ →
      ProbabilityTheory.HasLaw (Γ₂ N₁) (uniformHypergraphMeasure d (Fin (N₂ N₁))) (P N₁))
    (hind : ∀ N₁, 1 ≤ N₁ → ProbabilityTheory.IndepFun (Γ₁ N₁) (Γ₂ N₁) (P N₁))
    (hnot_cond : ∀ᶠ N₁ in Filter.atTop,
      (N₂ N₁ : ℤ) ≤ ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋) :
    Filter.Tendsto
      (fun N₁ ↦ (P N₁).real
        {ω | ∃ f : Fin (N₂ N₁) → Fin N₁, (Γ₂ N₁ ω).IsInducedEmbed (Γ₁ N₁ ω) f})
      Filter.atTop (nhds 1) := by
  refine (tendsto_prob_isInducedEmbed_of_eventually_le hd hN₂_pos hnot_cond).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N₁ hN1
  exact (measureReal_pair_eq_of_indepFun (hΓ₁ N₁ hN1) (hΓ₂ N₁ hN1) (hind N₁ hN1) _).symm

/-- **Complete bundled two-point concentration and induced-inclusion phase transition for
independent uniform random $d$-hypergraphs**: for $d \ge 3$, positive vertex counts
$1 \le N_2(N_1) \le N_1$, and independent uniform random $d$-hypergraphs $\Gamma_1, \Gamma_2$ on
`Fin N₁` and `Fin (N₂ N₁)`, characterizes both the supercritical two-point concentration around
$x_{N_1}$ and the subcritical phase transition around $y_{N_1}$. -/
theorem grosthm_rv {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {Ω : ℕ → Type*} [∀ N₁, MeasurableSpace (Ω N₁)] {P : ∀ N₁, MeasureTheory.Measure (Ω N₁)}
    {Γ₁ : ∀ N₁, Ω N₁ → TauCeti.UniformHypergraph d (Fin N₁)}
    {Γ₂ : ∀ N₁, Ω N₁ → TauCeti.UniformHypergraph d (Fin (N₂ N₁))}
    (hΓ₁ : ∀ N₁, 1 ≤ N₁ →
      ProbabilityTheory.HasLaw (Γ₁ N₁) (uniformHypergraphMeasure d (Fin N₁)) (P N₁))
    (hΓ₂ : ∀ N₁, 1 ≤ N₁ →
      ProbabilityTheory.HasLaw (Γ₂ N₁) (uniformHypergraphMeasure d (Fin (N₂ N₁))) (P N₁))
    (hind : ∀ N₁, 1 ≤ N₁ → ProbabilityTheory.IndepFun (Γ₁ N₁) (Γ₂ N₁) (P N₁)) :
    ((0 : EReal) < Filter.liminf
        (fun N₁ ↦ (((Real.logb 2 (N₂ N₁ : ℝ) /
          (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) : ℝ) : EReal))
        Filter.atTop →
      Filter.Tendsto
        (fun N₁ ↦ (P N₁).real
          {ω | (largestCommonInducedSize (Γ₁ N₁ ω) (Γ₂ N₁ ω) : ℤ) =
              ⌊targetX d N₁ (N₂ N₁) - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ ∨
            (largestCommonInducedSize (Γ₁ N₁ ω) (Γ₂ N₁ ω) : ℤ) =
              ⌊targetX d N₁ (N₂ N₁) + (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋})
        Filter.atTop (nhds 1)) ∧
    (((fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[Filter.atTop]
        (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1)))) →
      ((∀ᶠ N₁ in Filter.atTop,
          ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ < (N₂ N₁ : ℤ)) →
        ∃ μ : ℕ → ℝ,
          (∀ N₁, 1 ≤ N₁ → 0 < μ N₁) ∧
          Filter.Tendsto μ Filter.atTop (nhds 0) ∧
          Filter.Tendsto
            (fun N₁ ↦ (P N₁).real
              {ω | (largestCommonInducedSize (Γ₁ N₁ ω) (Γ₂ N₁ ω) : ℤ) = ⌊targetY d N₁ - μ N₁⌋ ∨
                (largestCommonInducedSize (Γ₁ N₁ ω) (Γ₂ N₁ ω) : ℤ) = ⌊targetY d N₁ + μ N₁⌋})
            Filter.atTop (nhds 1)) ∧
      ((∀ᶠ N₁ in Filter.atTop,
          (N₂ N₁ : ℤ) ≤ ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋) →
        Filter.Tendsto
          (fun N₁ ↦ (P N₁).real
            {ω | ∃ f : Fin (N₂ N₁) → Fin N₁, (Γ₂ N₁ ω).IsInducedEmbed (Γ₁ N₁ ω) f})
          Filter.atTop (nhds 1))) :=
  ⟨grosthm_rv_part1 hd hN₂_pos hN₂_le hΓ₁ hΓ₂ hind, fun ho ↦
    ⟨grosthm_rv_part2a hd hN₂_pos hN₂_le hΓ₁ hΓ₂ hind ho,
      grosthm_rv_part2b hd hN₂_pos hΓ₁ hΓ₂ hind⟩⟩

/-! ### 5. Near-sharpness of the subcritical induced-inclusion threshold -/

/-- **Near-sharpness of the subcritical induced-inclusion threshold**: for $d \ge 3$ and
$1 \le N_2(N_1) \le N_1$, if eventually
$N_2(N_1) = \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor + 2$, then with probability tending to
$1$ under `pairMeasure d N₁ (N₂ N₁)`, $\Gamma_2$ does not embed as an induced subhypergraph into
$\Gamma_1$. -/
theorem tendsto_prob_not_isInducedEmbed_at_threshold_add_two {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    (hN₂_eq : ∀ᶠ N₁ in Filter.atTop,
      (N₂ N₁ : ℤ) = ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ + 2) :
    Filter.Tendsto
      (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
        {p | ¬ ∃ f : Fin (N₂ N₁) → Fin N₁, p.2.IsInducedEmbed p.1 f})
      Filter.atTop (nhds 1) := by
  have ho : (fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[atTop]
      (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) := by
    refine isLittleO_logb_of_eventually_le_targetY_add hd hN₂_pos (C := 2) ?_
    filter_upwards [eventually_ge_atTop 2, hN₂_eq] with N₁ _ hEq
    have hcast : (N₂ N₁ : ℝ) =
        (⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ : ℝ) + 2 := by
      exact_mod_cast hEq
    have hfl := Int.floor_le (targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))))
    have hrpow_nn : 0 ≤ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) :=
      Real.rpow_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ N₁))) _
    linarith
  have hcond : ∀ᶠ N₁ in atTop,
      ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ < (N₂ N₁ : ℤ) :=
    hN₂_eq.mono fun _ hEq ↦ by omega
  rcases exists_tendsto_prob_largestCommonInducedSize_two_point_of_isLittleO hd hN₂_pos hN₂_le
    ho hcond with ⟨μ, hμ_pos, hμ_zero, htwo⟩
  have hsum_lt1 : ∀ᶠ N₁ in atTop,
      μ N₁ + (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) < 1 := by
    have hlim : Tendsto
        (fun N₁ ↦ μ N₁ + (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))) atTop (𝓝 0) := by
      simpa using hμ_zero.add (tendsto_rpow_neg_inv_logb_zero hd)
    exact hlim.eventually (gt_mem_nhds one_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htwo tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1, hN₂_eq, hsum_lt1] with N₁ hN1 hEq hlt1
  refine measureReal_mono fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq] at hp ⊢
  rw [← largestCommonInducedSize_eq_right_iff_isInducedEmbed (by omega : 1 ≤ d)]
  let a₁ := (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))
  have hfl_gt : targetY d N₁ - a₁ - 1 < (⌊targetY d N₁ - a₁⌋ : ℝ) :=
    Int.sub_one_lt_floor (targetY d N₁ - a₁)
  have hfl_add_le : (⌊targetY d N₁ + μ N₁⌋ : ℝ) ≤ targetY d N₁ + μ N₁ :=
    Int.floor_le (targetY d N₁ + μ N₁)
  have hlt_real : (⌊targetY d N₁ + μ N₁⌋ : ℝ) < ((⌊targetY d N₁ - a₁⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    change (⌊targetY d N₁ + μ N₁⌋ : ℝ) < (⌊targetY d N₁ - a₁⌋ : ℝ) + 2
    have hsum : μ N₁ + a₁ < 1 := hlt1
    linarith
  have hlt_int : ⌊targetY d N₁ + μ N₁⌋ < (N₂ N₁ : ℤ) := hEq ▸ Int.cast_lt.mp hlt_real
  have hsub_le_add : ⌊targetY d N₁ - μ N₁⌋ ≤ ⌊targetY d N₁ + μ N₁⌋ :=
    Int.floor_mono (by linarith [hμ_pos N₁ hN1])
  intro hsz_eq
  rcases hp with h1 | h2 <;> omega

/-! ### 6. Concrete intended-domain benchmark and non-vacuity witnesses -/

/-- **Explicit finite $3$-uniform separation witness on `Fin 4`**: the $3$-uniform hypergraph $G_1$
with single hyperedge $\{0, 1, 2\}$ and the $3$-uniform hypergraph $G_2$ with hyperedges
$\{0, 1, 2\}$ and $\{0, 1, 3\}$ are non-isomorphic, yet their largest common induced subhypergraph
has order $3$. -/
theorem exists_nonIso_three_uniform_largestCommonInducedSize_eq_three :
    ∃ G₁ G₂ : TauCeti.UniformHypergraph 3 (Fin 4),
      G₁.edges = {{0, 1, 2}} ∧
      G₂.edges = {{0, 1, 2}, {0, 1, 3}} ∧
      ¬ G₁.IsIso G₂ ∧
      largestCommonInducedSize G₁ G₂ = 3 := by
  let G₁ : TauCeti.UniformHypergraph 3 (Fin 4) := ⟨{{0, 1, 2}}, by decide⟩
  let G₂ : TauCeti.UniformHypergraph 3 (Fin 4) := ⟨{{0, 1, 2}, {0, 1, 3}}, by decide⟩
  have hcard₁ : #G₁.edges = 1 := by decide
  have hcard₂ : #G₂.edges = 2 := by decide
  have hnonIso : ¬ G₁.IsIso G₂ := by
    rw [TauCeti.UniformHypergraph.isIso_iff]
    rintro ⟨φ⟩
    have hce := φ.card_edges_eq
    omega
  refine ⟨G₁, G₂, rfl, rfl, hnonIso, ?_⟩
  have hle4 : largestCommonInducedSize G₁ G₂ ≤ 4 := by
    simpa using largestCommonInducedSize_le_right (G₁ := G₁) (G₂ := G₂) (by decide : 1 ≤ 3)
  have hne4 : largestCommonInducedSize G₁ G₂ ≠ 4 := by
    intro h4
    rcases (largestCommonInducedSize_eq_right_iff_isInducedEmbed (by decide : 1 ≤ 3)).mp h4 with
      ⟨f, hf⟩
    rcases TauCeti.UniformHypergraph.isInducedEmbed_iff.mp hf with ⟨hfinj, hfiff⟩
    let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    let ψ : G₂.Iso G₁ :=
      { toEquiv := e
        mem_edges_iff := fun s hs ↦ by
          rw [Finset.map_eq_image, Equiv.coe_toEmbedding, Equiv.coe_ofBijective]
          exact hfiff hs }
    exact hnonIso (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨ψ.symm⟩)
  have hge3 : 3 ≤ largestCommonInducedSize G₁ G₂ := by
    rw [le_largestCommonInducedSize_iff (by decide : 1 ≤ 3), hasCommonInducedSubgraph_iff]
    let I : Fin 3 ↪ Fin 4 := (Fin.castLEOrderEmb (by decide : 3 ≤ 4)).toEmbedding
    refine ⟨I, I, induceTuple_eq_iff.mpr fun K hK ↦ ?_⟩
    have hK_univ : K = Finset.univ := Finset.eq_univ_of_card K (by simpa using hK)
    subst hK_univ
    decide
  omega

/-- **Chatterjee–Diaconis diagonal-regime benchmark ($N_2(N_1) = N_1$, $d \ge 3$)**: on the
product space $\Omega_{N_1} = \mathrm{UniformHypergraph}\,d\,(\mathrm{Fin}\,N_1)^2$ equipped with
`pairMeasure d N₁ N₁` and coordinate projections `Prod.fst`, `Prod.snd`, all marginal `HasLaw`,
`IndepFun`, and extended-real `Filter.liminf = ⊤` hypotheses hold simultaneously, yielding
two-point concentration of `largestCommonInducedSize` around
$(d! \log_2(N_1^2))^{1/(d - 1)} + d / 2$. -/
theorem diagonal_regime_two_point_concentration {d : ℕ} (hd : 3 ≤ d) :
    (∀ N₁, 1 ≤ N₁ →
      ProbabilityTheory.HasLaw
        (Prod.fst : TauCeti.UniformHypergraph d (Fin N₁) ×
          TauCeti.UniformHypergraph d (Fin N₁) → TauCeti.UniformHypergraph d (Fin N₁))
        (uniformHypergraphMeasure d (Fin N₁)) (pairMeasure d N₁ N₁) ∧
      ProbabilityTheory.HasLaw
        (Prod.snd : TauCeti.UniformHypergraph d (Fin N₁) ×
          TauCeti.UniformHypergraph d (Fin N₁) → TauCeti.UniformHypergraph d (Fin N₁))
        (uniformHypergraphMeasure d (Fin N₁)) (pairMeasure d N₁ N₁) ∧
      ProbabilityTheory.IndepFun
        (Prod.fst : TauCeti.UniformHypergraph d (Fin N₁) ×
          TauCeti.UniformHypergraph d (Fin N₁) → TauCeti.UniformHypergraph d (Fin N₁))
        (Prod.snd : TauCeti.UniformHypergraph d (Fin N₁) ×
          TauCeti.UniformHypergraph d (Fin N₁) → TauCeti.UniformHypergraph d (Fin N₁))
        (pairMeasure d N₁ N₁)) ∧
    Filter.liminf
      (fun N₁ : ℕ ↦ (((Real.logb 2 (N₁ : ℝ) /
        (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) : ℝ) : EReal))
      Filter.atTop = ⊤ ∧
    Filter.Tendsto
      (fun N₁ ↦ (pairMeasure d N₁ N₁).real
        {p | (largestCommonInducedSize p.1 p.2 : ℤ) =
            ⌊((d.factorial : ℝ) * Real.logb 2 ((N₁ : ℝ) ^ 2)) ^ (1 / ((d : ℝ) - 1)) +
              (d : ℝ) / 2 - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ ∨
          (largestCommonInducedSize p.1 p.2 : ℤ) =
            ⌊((d.factorial : ℝ) * Real.logb 2 ((N₁ : ℝ) ^ 2)) ^ (1 / ((d : ℝ) - 1)) +
              (d : ℝ) / 2 + (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋})
      Filter.atTop (nhds 1) := by
  have hprob : ∀ N₁, 1 ≤ N₁ →
      HasLaw
        (Prod.fst : TauCeti.UniformHypergraph d (Fin N₁) ×
          TauCeti.UniformHypergraph d (Fin N₁) → TauCeti.UniformHypergraph d (Fin N₁))
        (uniformHypergraphMeasure d (Fin N₁)) (pairMeasure d N₁ N₁) ∧
      HasLaw
        (Prod.snd : TauCeti.UniformHypergraph d (Fin N₁) ×
          TauCeti.UniformHypergraph d (Fin N₁) → TauCeti.UniformHypergraph d (Fin N₁))
        (uniformHypergraphMeasure d (Fin N₁)) (pairMeasure d N₁ N₁) ∧
      IndepFun
        (Prod.fst : TauCeti.UniformHypergraph d (Fin N₁) ×
          TauCeti.UniformHypergraph d (Fin N₁) → TauCeti.UniformHypergraph d (Fin N₁))
        (Prod.snd : TauCeti.UniformHypergraph d (Fin N₁) ×
          TauCeti.UniformHypergraph d (Fin N₁) → TauCeti.UniformHypergraph d (Fin N₁))
        (pairMeasure d N₁ N₁) := fun N₁ _ ↦ by
    rw [pairMeasure_def]
    let μ := uniformHypergraphMeasure d (Fin N₁)
    refine ⟨⟨measurable_fst.aemeasurable, Measure.fst_prod⟩,
      ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩, ?_⟩
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change (μ.prod μ).map id = (μ.prod μ).fst.prod (μ.prod μ).snd
    rw [Measure.map_id, Measure.fst_prod, Measure.snd_prod]
  have hliminf_top :
      Filter.liminf
        (fun N₁ : ℕ ↦ (((Real.logb 2 (N₁ : ℝ) /
          (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) : ℝ) : EReal))
        Filter.atTop = ⊤ := by
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hp_pos : 0 < 1 / ((d : ℝ) - 1) := div_pos one_pos (by linarith)
    have hratio_atTop : Tendsto
        (fun N₁ : ℕ ↦ Real.logb 2 (N₁ : ℝ) /
          (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1)))
        atTop atTop := by
      refine ((tendsto_rpow_atTop hp_pos).comp tendsto_logb_two_natCast_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N₁ hN1_2
      let L := Real.logb 2 (N₁ : ℝ)
      have hL_pos : 0 < L := Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < N₁))
      calc L ^ (1 / ((d : ℝ) - 1))
          = L ^ ((1 : ℝ) - (1 - 1 / ((d : ℝ) - 1))) := by congr 1; ring
        _ = L ^ (1 : ℝ) / L ^ (1 - 1 / ((d : ℝ) - 1)) :=
            Real.rpow_sub hL_pos 1 (1 - 1 / ((d : ℝ) - 1))
        _ = L / L ^ (1 - 1 / ((d : ℝ) - 1)) := by rw [Real.rpow_one]
    have hge_all : ∀ M : ℝ, (M : EReal) ≤
        Filter.liminf
          (fun N₁ : ℕ ↦ (((Real.logb 2 (N₁ : ℝ) /
            (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) : ℝ) : EReal))
          Filter.atTop := fun M ↦ by
      rw [Filter.liminf_eq]
      refine le_sSup ?_
      filter_upwards [hratio_atTop.eventually_ge_atTop M] with N₁ hN1
      exact EReal.coe_le_coe_iff.mpr hN1
    generalize hL_eq :
      Filter.liminf
        (fun N₁ : ℕ ↦ (((Real.logb 2 (N₁ : ℝ) /
          (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) : ℝ) : EReal))
        Filter.atTop = L at hge_all
    induction L using EReal.rec with
    | bot => exact absurd (hge_all 0) (not_le_of_gt EReal.bot_lt_zero)
    | coe r => linarith [EReal.coe_le_coe_iff.mp (hge_all (r + 1))]
    | top => rfl
  have hrv := grosthm_rv_part1 hd (N₂ := fun N₁ ↦ N₁)
    (fun N₁ hN1 ↦ hN1) (fun _ _ ↦ le_rfl)
    (fun N₁ hN1 ↦ (hprob N₁ hN1).1)
    (fun N₁ hN1 ↦ (hprob N₁ hN1).2.1)
    (fun N₁ hN1 ↦ (hprob N₁ hN1).2.2)
    (by rw [hliminf_top]; exact EReal.zero_lt_top)
  refine ⟨hprob, hliminf_top, hrv.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N₁ _
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, targetX_def, sq]

/-- **Joint non-vacuity of subcritical two-point concentration and threshold sharpness ($d \ge
3$)**: constructs an explicit sequence $N_2 : \mathbb{N} \to \mathbb{N}$ with $N_2(N_1) \to
+\infty$, $1 \le N_2(N_1) \le N_1$ for all $N_1 \ge 1$,
$\log_2 N_2(N_1) = o((\log_2 N_1)^{1 - 1/(d - 1)})$, and eventually
$N_2(N_1) > \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$, on which both two-point concentration
around $y_{N_1}$ and high-probability non-embeddability of $\Gamma_2$ into $\Gamma_1$ hold
simultaneously. -/
theorem exists_subcritical_two_point_and_non_inclusion_regime {d : ℕ} (hd : 3 ≤ d) :
    ∃ N₂ : ℕ → ℕ,
      Filter.Tendsto N₂ Filter.atTop Filter.atTop ∧
      (∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁ ∧ N₂ N₁ ≤ N₁) ∧
      ((fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[Filter.atTop]
        (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1)))) ∧
      (∀ᶠ N₁ in Filter.atTop,
        ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ < (N₂ N₁ : ℤ)) ∧
      (∃ μ : ℕ → ℝ,
        (∀ N₁, 1 ≤ N₁ → 0 < μ N₁) ∧
        Filter.Tendsto μ Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
            {p | (largestCommonInducedSize p.1 p.2 : ℤ) = ⌊targetY d N₁ - μ N₁⌋ ∨
              (largestCommonInducedSize p.1 p.2 : ℤ) = ⌊targetY d N₁ + μ N₁⌋})
          Filter.atTop (nhds 1)) ∧
      Filter.Tendsto
        (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
          {p | ¬ ∃ f : Fin (N₂ N₁) → Fin N₁, p.2.IsInducedEmbed p.1 f})
        Filter.atTop (nhds 1) := by
  let f_thr : ℕ → ℤ := fun N₁ ↦ ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋
  let N₂ : ℕ → ℕ := fun N₁ ↦ min N₁ (max 1 ((f_thr N₁).toNat + 2))
  have hbounds : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁ ∧ N₂ N₁ ≤ N₁ := fun N₁ hN1 ↦
    ⟨lt_min hN1 (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), min_le_left _ _⟩
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_pos : 0 < 1 / ((d : ℝ) - 1) := div_pos one_pos (by linarith)
  have hty_atTop : Tendsto (fun N₁ ↦ targetY d N₁) atTop atTop := by
    have hmain : Tendsto
        (fun N₁ : ℕ ↦ ((d.factorial : ℝ) * Real.logb 2 (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)))
        atTop atTop :=
      (tendsto_rpow_atTop hp_pos).comp
        (Tendsto.const_mul_atTop (Nat.cast_pos.mpr d.factorial_pos) tendsto_logb_two_natCast_atTop)
    exact (tendsto_atTop_add_const_right atTop ((d : ℝ) / 2) hmain).congr fun N₁ ↦
      (targetY_def d N₁).symm
  have hsub_atTop :
      Tendsto (fun N₁ ↦ targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))))
        atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) hty_atTop)
    filter_upwards [(tendsto_rpow_neg_inv_logb_zero hd).eventually (gt_mem_nhds one_pos)] with
      N₁ hr
    linarith
  have hN₂_eq : ∀ᶠ N₁ in atTop, (N₂ N₁ : ℤ) = f_thr N₁ + 2 := by
    filter_upwards [eventually_ge_atTop 2, hsub_atTop.eventually_ge_atTop 0,
      eventually_targetY_add_le_self hd 2] with N₁ hN1_2 hnn hty2
    have hf_nn : 0 ≤ f_thr N₁ := Int.floor_nonneg.mpr hnn
    have hrpow_nn : 0 ≤ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) :=
      Real.rpow_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ N₁))) _
    have hf2_le : f_thr N₁ + 2 ≤ (N₁ : ℤ) := by
      have hfl : (f_thr N₁ : ℝ) ≤ targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) :=
        Int.floor_le _
      have hreal : ((f_thr N₁ + 2 : ℤ) : ℝ) ≤ (N₁ : ℝ) := by push_cast; linarith
      exact Int.cast_le.mp hreal
    have htoNat : ((f_thr N₁).toNat : ℤ) = f_thr N₁ := Int.toNat_of_nonneg hf_nn
    have hmax_eq : max 1 ((f_thr N₁).toNat + 2) = (f_thr N₁).toNat + 2 :=
      max_eq_right (by omega)
    have hmin_eq : N₂ N₁ = (f_thr N₁).toNat + 2 := by
      dsimp only [N₂]
      rw [hmax_eq]
      exact min_eq_right (by omega)
    rw [hmin_eq]
    omega
  have hN₂_atTop : Tendsto N₂ atTop atTop := by
    have hreal : Tendsto (fun N₁ ↦ (N₂ N₁ : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hsub_atTop
      filter_upwards [hN₂_eq] with N₁ hEq
      have hgt : targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) - 1 < (f_thr N₁ : ℝ) :=
        Int.sub_one_lt_floor _
      have hcast : (N₂ N₁ : ℝ) = (f_thr N₁ : ℝ) + 2 := by exact_mod_cast hEq
      linarith
    exact tendsto_natCast_atTop_iff.mp hreal
  have hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁ := fun N₁ hN1 ↦ (hbounds N₁ hN1).1
  have hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁ := fun N₁ hN1 ↦ (hbounds N₁ hN1).2
  have ho : (fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[atTop]
      (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1))) := by
    refine isLittleO_logb_of_eventually_le_targetY_add hd hN₂_pos (C := 2) ?_
    filter_upwards [eventually_ge_atTop 2, hN₂_eq] with N₁ _ hEq
    have hcast : (N₂ N₁ : ℝ) = (f_thr N₁ : ℝ) + 2 := by exact_mod_cast hEq
    have hfl : (f_thr N₁ : ℝ) ≤ targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) :=
      Int.floor_le _
    have hrpow_nn : 0 ≤ (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) :=
      Real.rpow_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ N₁))) _
    linarith
  have hcond : ∀ᶠ N₁ in atTop, f_thr N₁ < (N₂ N₁ : ℤ) := hN₂_eq.mono fun _ hEq ↦ by omega
  exact ⟨N₂, hN₂_atTop, hbounds, ho, hcond,
    exists_tendsto_prob_largestCommonInducedSize_two_point_of_isLittleO hd hN₂_pos hN₂_le ho hcond,
    tendsto_prob_not_isInducedEmbed_at_threshold_add_two hd hN₂_pos hN₂_le hN₂_eq⟩

/-- **Joint non-vacuity of subcritical induced inclusion with unboundedly growing $N_2(N_1) \to
+\infty$ ($d \ge 3$)**: constructs an explicit sequence $N_2 : \mathbb{N} \to \mathbb{N}$ satisfying
$N_2(N_1) \to +\infty$, $1 \le N_2(N_1) \le N_1$ for all $N_1 \ge 1$,
$\log_2 N_2(N_1) = o((\log_2 N_1)^{1 - 1/(d - 1)})$, and eventually
$N_2(N_1) \le \lfloor y_{N_1} - (\log_2 N_1)^{-1/d}\rfloor$, on which $\Gamma_2$ embeds as an
induced subhypergraph into $\Gamma_1$ with probability tending to $1$. -/
theorem exists_growing_subcritical_inclusion_regime {d : ℕ} (hd : 3 ≤ d) :
    ∃ N₂ : ℕ → ℕ,
      Filter.Tendsto N₂ Filter.atTop Filter.atTop ∧
      (∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁ ∧ N₂ N₁ ≤ N₁) ∧
      ((fun N₁ ↦ Real.logb 2 (N₂ N₁ : ℝ)) =o[Filter.atTop]
        (fun N₁ ↦ (Real.logb 2 (N₁ : ℝ)) ^ (1 - 1 / ((d : ℝ) - 1)))) ∧
      (∀ᶠ N₁ in Filter.atTop,
        (N₂ N₁ : ℤ) ≤ ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋) ∧
      Filter.Tendsto
        (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
          {p | ∃ f : Fin (N₂ N₁) → Fin N₁, p.2.IsInducedEmbed p.1 f})
        Filter.atTop (nhds 1) := by
  let A : ℕ → ℝ := fun N₁ ↦ ((d.factorial : ℝ) * Real.logb 2 (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1))
  let N₂ : ℕ → ℕ := fun N₁ ↦ min N₁ (max 1 ⌊A N₁ / 2⌋.toNat)
  have hbounds : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁ ∧ N₂ N₁ ≤ N₁ := fun N₁ hN1 ↦
    ⟨lt_min hN1 (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), min_le_left _ _⟩
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_pos : 0 < 1 / ((d : ℝ) - 1) := div_pos one_pos (by linarith)
  have hA_atTop : Tendsto A atTop atTop :=
    (tendsto_rpow_atTop hp_pos).comp
      (Tendsto.const_mul_atTop (Nat.cast_pos.mpr d.factorial_pos) tendsto_logb_two_natCast_atTop)
  have hN₂_ev : ∀ᶠ N₁ in atTop,
      (N₂ N₁ : ℤ) = ⌊A N₁ / 2⌋ ∧
      (N₂ N₁ : ℤ) ≤ ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ := by
    filter_upwards [hA_atTop.eventually_ge_atTop 4,
      eventually_targetY_add_le_self hd 0,
      (tendsto_rpow_neg_inv_logb_zero hd).eventually (gt_mem_nhds one_pos)] with
      N₁ hA4 hty_le hrpow_lt1
    have hfl_ge2 : (2 : ℤ) ≤ ⌊A N₁ / 2⌋ := Int.le_floor.mpr (by norm_num; linarith)
    have htoNat : (⌊A N₁ / 2⌋.toNat : ℤ) = ⌊A N₁ / 2⌋ := Int.toNat_of_nonneg (by omega)
    have hmax_eq : max 1 ⌊A N₁ / 2⌋.toNat = ⌊A N₁ / 2⌋.toNat := max_eq_right (by omega)
    have hA2_le_ty : A N₁ / 2 ≤ targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ))) := by
      rw [targetY_def]
      change A N₁ / 2 ≤ A N₁ + (d : ℝ) / 2 - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))
      linarith
    have hfl_le_N1 : ⌊A N₁ / 2⌋ ≤ (N₁ : ℤ) := by
      have h1 : (⌊A N₁ / 2⌋ : ℝ) ≤ (N₁ : ℝ) := by
        have hfl := Int.floor_le (A N₁ / 2)
        rw [targetY_def] at hty_le
        change A N₁ + (d : ℝ) / 2 + 0 ≤ (N₁ : ℝ) at hty_le
        linarith
      exact Int.cast_le.mp h1
    have hmin_eq : N₂ N₁ = ⌊A N₁ / 2⌋.toNat := by
      dsimp only [N₂]
      rw [hmax_eq]
      exact min_eq_right (by omega)
    have hN2_int : (N₂ N₁ : ℤ) = ⌊A N₁ / 2⌋ := by rw [hmin_eq, htoNat]
    exact ⟨hN2_int, hN2_int.le.trans (Int.floor_mono hA2_le_ty)⟩
  have hN₂_atTop : Tendsto N₂ atTop atTop := by
    have hhalf_atTop : Tendsto (fun N₁ ↦ A N₁ / 2 - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) (hA_atTop.atTop_div_const two_pos)
    have hreal : Tendsto (fun N₁ ↦ (N₂ N₁ : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hhalf_atTop
      filter_upwards [hN₂_ev] with N₁ ⟨hEq, _⟩
      have hcast : (N₂ N₁ : ℝ) = (⌊A N₁ / 2⌋ : ℝ) := by exact_mod_cast hEq
      linarith [Int.sub_one_lt_floor (A N₁ / 2)]
    exact tendsto_natCast_atTop_iff.mp hreal
  have hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁ := fun N₁ hN1 ↦ (hbounds N₁ hN1).1
  have hnot_cond : ∀ᶠ N₁ in atTop,
      (N₂ N₁ : ℤ) ≤ ⌊targetY d N₁ - (Real.logb 2 (N₁ : ℝ)) ^ (-(1 / (d : ℝ)))⌋ :=
    hN₂_ev.mono fun _ h ↦ h.2
  exact ⟨N₂, hN₂_atTop, hbounds,
    isLittleO_logb_of_eventually_le_floor hd hN₂_pos hnot_cond,
    hnot_cond,
    tendsto_prob_isInducedEmbed_of_eventually_le hd hN₂_pos hnot_cond⟩

end Papers.arxiv_2405_04670
