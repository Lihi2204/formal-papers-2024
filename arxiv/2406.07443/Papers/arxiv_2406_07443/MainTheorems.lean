module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "Constructions of Turán
   systems that are tight up to a multiplicative constant", arXiv:2406.07443,
   https://arxiv.org/abs/2406.07443, DOI: https://doi.org/10.1016/j.aim.2025.110148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CoveringSystem
public import Papers.arxiv_2406_07443.AsymptoticRoot
public import Papers.arxiv_2406_07443.MainLemma

import PaperLib.Combinatorics.Hypergraph.CoveringSystemBounds
import PaperLib.Combinatorics.Hypergraph.CoveringSystemGraph
import Papers.arxiv_2406_07443.GeneralLemma

/-!
# Main Asymptotic and Explicit Turán System Theorems (arXiv:2406.07443)

Top-level main theorems, asymptotic corollaries, de Caen comparison bounds, open-question
formulations, and active non-vacuity witnesses for Oleg Pikhurko, *Constructions of Turán systems
that are tight up to a multiplicative constant* (`main.tex`):

1. **General fixed-`R` asymptotic upper bound**:
   for every `R ≥ 1`, instantiating the general recursive construction at `(betaOpt R, cZero R,
   muOpt R)` gives an explicit `D > 0` with
   `t(r + R, r) ≤ (muOpt R + D / Real.log (r + 3)) / (r + R).choose R`, hence the `(μ + o(1))`
   bound and `Filter.limsup (fun r ↦ t(r + R, r) * (r + R).choose R) atTop ≤ muOpt R` (guarded
   by explicit `IsBoundedUnder` and `IsCoboundedUnder` witnesses).
2. **Asymptotic `4.911 / (r + 1)` bound and combined `\label{th:main}`**:
   combining `\label{th:New}` at `R = 1` with `muOpt 1 < 4911 / 1000` (and generalizing to all
   `n, r : ℕ`) gives `r₀ ≥ 1` such that `T(n, r + 1, r) ≤ (4911 / 1000) / (r + 1) * n.choose r`
   and `t(r + 1, r) ≤ (4911 / 1000) / (r + 1)` for all `r ≥ r₀`, paired with the unconditional
   `6.239 / (r + 1)` bound from `Papers.arxiv_2406_07443.MainLemma`.
3. **Asymptotic growth `\label{cr:General}`**:
   combining `Filter.limsup ≤ muOpt R` with `exists_muOpt_lt` gives `R₀ ≥ 3` such that for all
   `R ≥ R₀`, `Filter.limsup (fun r ↦ t(r + R, r) * (r + R).choose R) atTop < R * log R +
   3 * R * log (log R)` (and in particular `≤`).
4. **De Caen sandwiches, open problem, and active witnesses**:
   explicit lower/upper sandwiches `1 ≤ r * t(r + 1, r) ≤ 6239 / 1000` for `r ≥ 1`, asymptotic
   `[1, 4911 / 1000]` `limsup` enclosure, `DeCaenConjecture` / `not_deCaenConjecture`, the
   Section 3 open question `TuranSuccAsympQuestion`, and concrete `R = 1, 2` witnesses.

## Main declarations

- `Papers.arxiv_2406_07443.exists_isTuranSystem_add_le_muOpt`
- `Papers.arxiv_2406_07443.exists_turanSystemNumber_add_le_muOpt`
- `Papers.arxiv_2406_07443.exists_turanSystemDensity_add_le_muOpt`
- `Papers.arxiv_2406_07443.exists_turanSystemDensity_add_mul_choose_le_muOpt`
- `Papers.arxiv_2406_07443.one_le_turanSystemDensity_add_mul_choose`
- `Papers.arxiv_2406_07443.isBoundedUnder_ge_turanSystemDensity_add_mul_choose`
- `Papers.arxiv_2406_07443.isCoboundedUnder_le_turanSystemDensity_add_mul_choose`
- `Papers.arxiv_2406_07443.isBoundedUnder_le_turanSystemDensity_add_mul_choose`
- `Papers.arxiv_2406_07443.eventually_turanSystemDensity_add_le_muOpt`
- `Papers.arxiv_2406_07443.eventually_turanSystemDensity_add_mul_choose_le_muOpt`
- `Papers.arxiv_2406_07443.limsup_turanSystemDensity_add_mul_choose_le_muOpt`
- `Papers.arxiv_2406_07443.turanSystemDensity_add_asymp_new`
- `Papers.arxiv_2406_07443.exists_isTuranSystem_succ_mainPartTwo`
- `Papers.arxiv_2406_07443.turanSystemNumber_succ_le_mainPartTwo`
- `Papers.arxiv_2406_07443.turanSystemDensity_succ_le_mainPartTwo`
- `Papers.arxiv_2406_07443.turanSystemNumber_main`
- `Papers.arxiv_2406_07443.exists_limsup_turanSystemDensity_add_mul_choose_lt`
- `Papers.arxiv_2406_07443.exists_limsup_turanSystemDensity_add_mul_choose_le`
- `Papers.arxiv_2406_07443.exists_eventually_turanSystemDensity_add_mul_choose_lt`
- `Papers.arxiv_2406_07443.turanSystemDensity_add_general_corollary`
- `Papers.arxiv_2406_07443.inv_natCast_le_turanSystemDensity_succ`
- `Papers.arxiv_2406_07443.one_le_mul_turanSystemDensity_succ`
- `Papers.arxiv_2406_07443.mul_turanSystemDensity_succ_bounds`
- `Papers.arxiv_2406_07443.limsup_mul_turanSystemDensity_succ_bounds`
- `Papers.arxiv_2406_07443.DeCaenConjecture`, `deCaenConjecture_def`, `deCaenConjecture_iff`,
  `not_deCaenConjecture`
- `Papers.arxiv_2406_07443.TuranSuccAsympQuestion`, `turanSuccAsympQuestion_def`,
  `turanSuccAsympQuestion_iff`, `turanSuccAsympQuestion_iff_limsup_le_one`
- `Papers.arxiv_2406_07443.mainTheorems_active_witnesses`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{th:New}` (`\label{eq:new}`, lines 175–181, proof lines 380–412):
  `exists_isTuranSystem_add_le_muOpt`, `exists_turanSystemNumber_add_le_muOpt`,
  `exists_turanSystemDensity_add_le_muOpt`, `eventually_turanSystemDensity_add_le_muOpt`,
  `limsup_turanSystemDensity_add_mul_choose_le_muOpt`, `turanSystemDensity_add_asymp_new`.
- `\label{th:main}` (lines 157–160, proof of second part lines 415–416):
  `exists_isTuranSystem_succ_mainPartTwo`, `turanSystemNumber_succ_le_mainPartTwo`,
  `turanSystemDensity_succ_le_mainPartTwo`, `turanSystemNumber_main`.
- `\label{cr:General}` (`\label{eq:cr:General}`, lines 186–191, proof lines 421–451):
  `exists_limsup_turanSystemDensity_add_mul_choose_lt`,
  `exists_limsup_turanSystemDensity_add_mul_choose_le`,
  `exists_eventually_turanSystemDensity_add_mul_choose_lt`,
  `turanSystemDensity_add_general_corollary`.
- Section 1 (`lines 101–104, 142, 147–152, 163–166`) & Section 3 open question (`line 474`):
  `inv_natCast_le_turanSystemDensity_succ`, `one_le_mul_turanSystemDensity_succ`,
  `mul_turanSystemDensity_succ_bounds`, `limsup_mul_turanSystemDensity_succ_bounds`,
  `DeCaenConjecture`, `not_deCaenConjecture`, `TuranSuccAsympQuestion`,
  `turanSuccAsympQuestion_iff_limsup_le_one`.

## Formalization Notes

None.
-/

public section

open Filter Finset TauCeti TauCeti.UniformHypergraph PaperLib.UniformHypergraph

namespace Papers.arxiv_2406_07443

/-! ### 1. Asymptotic Upper Bound for Fixed `R ≥ 1` -/

section TheoremNew

private lemma tendsto_div_log_natCast_add_three_zero (D : ℝ) :
    Tendsto (fun r : ℕ ↦ D / Real.log ((r : ℝ) + 3)) atTop (nhds 0) := by
  have hnat : Tendsto (fun r : ℕ ↦ (r : ℝ) + 3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hnat)

private lemma log_three_le_log_natCast_add_three (r : ℕ) :
    Real.log 3 ≤ Real.log ((r : ℝ) + 3) := by
  refine Real.log_le_log (by norm_num) ?_
  linarith [Nat.cast_nonneg (α := ℝ) r]

private lemma log_natCast_add_three_pos (r : ℕ) : 0 < Real.log ((r : ℝ) + 3) :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_three_le_log_natCast_add_three r)

/-- Explicit finite-`n` hypergraph construction for `muOpt R` (`R ≥ 1`): there exists `D > 0`
such that for all `n, r : ℕ`, there is a Turán `(r + R, r)`-system on `Fin n` with edge count at
most `(muOpt R + D / Real.log (r + 3)) / (r + R).choose R * n.choose r`. -/
theorem exists_isTuranSystem_add_le_muOpt {R : ℕ} (hR : 1 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ n r : ℕ, ∃ H : UniformHypergraph r (Fin n),
      H.IsTuranSystem (r + R) ∧
        (#H.edges : ℝ) ≤
          (muOpt R + D / Real.log ((r : ℝ) + 3)) / ((r + R).choose R : ℝ) * (n.choose r : ℝ) := by
  obtain ⟨D, hDpos, hD⟩ := exists_isTuranSystem_add_card_edges_le hR
    (betaOpt_pos hR) (betaOpt_lt_one hR) (cZero_pos hR) (muOpt_pos hR)
    (exp_neg_cZero_lt_one_sub_betaOpt_pow hR)
    (cZero_div_betaOpt_pow_add_exp_neg_mul_muOpt_le hR)
  refine ⟨D, hDpos, fun n r ↦ ?_⟩
  obtain ⟨H, hHT, hHcard⟩ := hD n r
  refine ⟨H, hHT, ?_⟩
  simpa only [div_eq_mul_inv] using hHcard

/-- Quantitative Turán covering number bound for `muOpt R` (`R ≥ 1`): there exists `D > 0` such
that for all `n, r : ℕ`,
`turanSystemNumber (r + R) r n ≤ (muOpt R + D / Real.log (r + 3)) / (r + R).choose R * n.choose r`.
-/
theorem exists_turanSystemNumber_add_le_muOpt {R : ℕ} (hR : 1 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ n r : ℕ,
      (turanSystemNumber (r + R) r n : ℝ) ≤
        (muOpt R + D / Real.log ((r : ℝ) + 3)) / ((r + R).choose R : ℝ) * (n.choose r : ℝ) := by
  obtain ⟨D, hDpos, hD⟩ := exists_isTuranSystem_add_le_muOpt hR
  refine ⟨D, hDpos, fun n r ↦ ?_⟩
  obtain ⟨H, hHT, hHcard⟩ := hD n r
  exact (Nat.cast_le.mpr (turanSystemNumber_le_card_edges hHT)).trans hHcard

/-- Quantitative Turán density bound for `muOpt R` (`R ≥ 1`): there exists `D > 0` such that
for all `r : ℕ`,
`turanSystemDensity (r + R) r ≤ (muOpt R + D / Real.log (r + 3)) / (r + R).choose R`. -/
theorem exists_turanSystemDensity_add_le_muOpt {R : ℕ} (hR : 1 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ,
      turanSystemDensity (r + R) r ≤
        (muOpt R + D / Real.log ((r : ℝ) + 3)) / ((r + R).choose R : ℝ) := by
  obtain ⟨D, hDpos, hD⟩ := exists_turanSystemNumber_add_le_muOpt hR
  exact ⟨D, hDpos, fun r ↦
    turanSystemDensity_le_of_eventually_le (Eventually.of_forall fun n ↦ hD n r)⟩

/-- Normalized quantitative Turán density bound for `muOpt R` (`R ≥ 1`): there exists `D > 0`
such that for all `r : ℕ`,
`turanSystemDensity (r + R) r * (r + R).choose R ≤ muOpt R + D / Real.log (r + 3)`. -/
theorem exists_turanSystemDensity_add_mul_choose_le_muOpt {R : ℕ} (hR : 1 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ,
      turanSystemDensity (r + R) r * ((r + R).choose R : ℝ) ≤
        muOpt R + D / Real.log ((r : ℝ) + 3) := by
  obtain ⟨D, hDpos, hD⟩ := exists_turanSystemDensity_add_le_muOpt hR
  refine ⟨D, hDpos, fun r ↦ ?_⟩
  have hch_pos : (0 : ℝ) < ((r + R).choose R : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left R r))
  exact (le_div_iff₀ hch_pos).mp (hD r)

/-- Trivial normalized lower bound `1 ≤ turanSystemDensity (r + R) r * (r + R).choose R`, valid
for all `R, r : ℕ`. -/
theorem one_le_turanSystemDensity_add_mul_choose (R r : ℕ) :
    (1 : ℝ) ≤ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ) := by
  have hch_eq : ((r + R).choose R : ℝ) = ((r + R).choose r : ℝ) := by
    have hnat : (r + R).choose r = (r + R).choose R := by
      rw [← Nat.choose_symm (Nat.le_add_right r R), Nat.add_sub_cancel_left]
    exact_mod_cast hnat.symm
  have hch_pos : (0 : ℝ) < ((r + R).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right r R))
  have hinv := inv_choose_le_turanSystemDensity (r + R) r (Nat.le_add_right r R)
  rw [hch_eq, ← div_le_iff₀ hch_pos]
  exact hinv

/-- Lower boundedness guard for `fun r ↦ turanSystemDensity (r + R) r * (r + R).choose R`. -/
theorem isBoundedUnder_ge_turanSystemDensity_add_mul_choose (R : ℕ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) :=
  Filter.isBoundedUnder_of_eventually_ge
    (Eventually.of_forall fun r ↦ one_le_turanSystemDensity_add_mul_choose R r)

/-- Coboundedness guard ensuring `Filter.limsup` of
`fun r ↦ turanSystemDensity (r + R) r * (r + R).choose R` does not degenerate below `1`. -/
theorem isCoboundedUnder_le_turanSystemDensity_add_mul_choose (R : ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le atTop
    (fun r ↦ one_le_turanSystemDensity_add_mul_choose R r)

/-- Upper boundedness guard ensuring `Filter.limsup` of
`fun r ↦ turanSystemDensity (r + R) r * (r + R).choose R` is finite (`1 ≤ R`). -/
theorem isBoundedUnder_le_turanSystemDensity_add_mul_choose {R : ℕ} (hR : 1 ≤ R) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) := by
  obtain ⟨D, hDpos, hD⟩ := exists_turanSystemDensity_add_mul_choose_le_muOpt hR
  refine Filter.isBoundedUnder_of_eventually_le (a := muOpt R + D / Real.log 3)
    (Eventually.of_forall fun r ↦ ?_)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hdiv : D / Real.log ((r : ℝ) + 3) ≤ D / Real.log 3 :=
    div_le_div_of_nonneg_left hDpos.le hlog3 (log_three_le_log_natCast_add_three r)
  exact (hD r).trans (add_le_add_right hdiv (muOpt R))

/-- Asymptotic `(μ + o(1))` density bound: for every `R ≥ 1` and `ε > 0`, eventually as `r → ∞`,
`turanSystemDensity (r + R) r ≤ (muOpt R + ε) / (r + R).choose R`. -/
theorem eventually_turanSystemDensity_add_le_muOpt {R : ℕ} (hR : 1 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      turanSystemDensity (r + R) r ≤ (muOpt R + ε) / ((r + R).choose R : ℝ) := by
  obtain ⟨D, _, hD⟩ := exists_turanSystemDensity_add_le_muOpt hR
  have hlim := tendsto_div_log_natCast_add_three_zero D
  filter_upwards [(hlim.eventually_lt_const hε).mono fun _ h ↦ h.le] with r hr
  have hch_pos : (0 : ℝ) < ((r + R).choose R : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left R r))
  exact (hD r).trans (div_le_div_of_nonneg_right (add_le_add_right hr (muOpt R)) hch_pos.le)

/-- Normalized `(μ + o(1))` bound: for every `R ≥ 1` and `ε > 0`, eventually as `r → ∞`,
`turanSystemDensity (r + R) r * (r + R).choose R ≤ muOpt R + ε`. -/
theorem eventually_turanSystemDensity_add_mul_choose_le_muOpt {R : ℕ} (hR : 1 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      turanSystemDensity (r + R) r * ((r + R).choose R : ℝ) ≤ muOpt R + ε := by
  filter_upwards [eventually_turanSystemDensity_add_le_muOpt hR hε] with r hr
  have hch_pos : (0 : ℝ) < ((r + R).choose R : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left R r))
  exact (le_div_iff₀ hch_pos).mp hr

/-- Guarded `limsup` upper bound: for every `R ≥ 1`,
`Filter.limsup (fun r ↦ turanSystemDensity (r + R) r * (r + R).choose R) atTop ≤ muOpt R`. -/
theorem limsup_turanSystemDensity_add_mul_choose_le_muOpt {R : ℕ} (hR : 1 ≤ R) :
    Filter.limsup
      (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) atTop ≤ muOpt R := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact Filter.limsup_le_of_le (isCoboundedUnder_le_turanSystemDensity_add_mul_choose R)
    (eventually_turanSystemDensity_add_mul_choose_le_muOpt hR hε)

/-- **Combined fixed-`R` asymptotic Turán density theorem**: for every `R ≥ 1`, `cZero R` is the
largest real root of `Real.exp c = (c + 1) ^ (R + 1)`, `muOpt R = (cZero R + 1) ^ (R + 1) /
cZero R ^ R`, the normalized sequence `r ↦ t(r + R, r) * (r + R).choose R` is bounded above and
cobounded above with `limsup ≤ muOpt R`, and `t(r + R, r) ≤ (muOpt R + ε) / (r + R).choose R`
eventually for every `ε > 0`. -/
theorem turanSystemDensity_add_asymp_new {R : ℕ} (hR : 1 ≤ R) :
    IsGreatest {c : ℝ | Real.exp c = (c + 1) ^ (R + 1)} (cZero R) ∧
      muOpt R = (cZero R + 1) ^ (R + 1) / cZero R ^ R ∧
      IsBoundedUnder (· ≤ ·) atTop
        (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) ∧
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) atTop ≤ muOpt R ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
        turanSystemDensity (r + R) r ≤ (muOpt R + ε) / ((r + R).choose R : ℝ)) :=
  ⟨isGreatest_root_cZero hR, muOpt_def R,
    isBoundedUnder_le_turanSystemDensity_add_mul_choose hR,
    isCoboundedUnder_le_turanSystemDensity_add_mul_choose R,
    limsup_turanSystemDensity_add_mul_choose_le_muOpt hR,
    fun _ hε ↦ eventually_turanSystemDensity_add_le_muOpt hR hε⟩

end TheoremNew

/-! ### 2. Asymptotic `4.911 / (r + 1)` Bound and Combined `\label{th:main}` -/

section TheoremMain

/-- Asymptotic Turán `(r + 1, r)`-system construction: there exists `r₀ ≥ 1` such that for all
`r ≥ r₀` and all `n : ℕ`, there is a Turán `(r + 1, r)`-system on `Fin n` with at most
`(4911 / 1000) / (r + 1) * n.choose r` hyperedges. -/
theorem exists_isTuranSystem_succ_mainPartTwo :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → ∀ n : ℕ,
      ∃ G : UniformHypergraph r (Fin n), G.IsTuranSystem (r + 1) ∧
        (#G.edges : ℝ) ≤ (4911 / 1000 : ℝ) / ((r : ℝ) + 1) * (n.choose r : ℝ) := by
  obtain ⟨D, _, hD⟩ := exists_isTuranSystem_add_le_muOpt (R := 1) le_rfl
  have hε : 0 < (4911 / 1000 : ℝ) - muOpt 1 := sub_pos.mpr muOpt_one_lt
  have hlim := tendsto_div_log_natCast_add_three_zero D
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 1).and ((hlim.eventually_lt_const hε).mono fun _ h ↦ h.le))
  refine ⟨r₀, (hr₀ r₀ le_rfl).1, fun r hr n ↦ ?_⟩
  obtain ⟨H, hHT, hHcard⟩ := hD n r
  refine ⟨H, hHT, hHcard.trans ?_⟩
  have hDle : D / Real.log ((r : ℝ) + 3) ≤ 4911 / 1000 - muOpt 1 := (hr₀ r hr).2
  have hmu_le : muOpt 1 + D / Real.log ((r : ℝ) + 3) ≤ 4911 / 1000 := by linarith
  have hch : ((r + 1).choose 1 : ℝ) = (r : ℝ) + 1 := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  rw [hch]
  gcongr

/-- Asymptotic Turán covering number bound: there exists `r₀ ≥ 1` such that for all `r ≥ r₀` and
all `n : ℕ`, `T(n, r + 1, r) ≤ (4911 / 1000) / (r + 1) * n.choose r`. -/
theorem turanSystemNumber_succ_le_mainPartTwo :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → ∀ n : ℕ,
      (turanSystemNumber (r + 1) r n : ℝ) ≤
        (4911 / 1000 : ℝ) / ((r : ℝ) + 1) * (n.choose r : ℝ) := by
  obtain ⟨r₀, hr₀, hG⟩ := exists_isTuranSystem_succ_mainPartTwo
  refine ⟨r₀, hr₀, fun r hr n ↦ ?_⟩
  obtain ⟨G, hGT, hGcard⟩ := hG r hr n
  exact (Nat.cast_le.mpr (turanSystemNumber_le_card_edges hGT)).trans hGcard

/-- Asymptotic Turán density bound: there exists `r₀ ≥ 1` such that for all `r ≥ r₀`,
`turanSystemDensity (r + 1) r ≤ (4911 / 1000) / (r + 1)`. -/
theorem turanSystemDensity_succ_le_mainPartTwo :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      turanSystemDensity (r + 1) r ≤ (4911 / 1000 : ℝ) / ((r : ℝ) + 1) := by
  obtain ⟨r₀, hr₀, hT⟩ := turanSystemNumber_succ_le_mainPartTwo
  exact ⟨r₀, hr₀, fun r hr ↦
    turanSystemDensity_le_of_eventually_le (Eventually.of_forall fun n ↦ hT r hr n)⟩

/-- **Combined explicit and asymptotic Turán `(n, r + 1, r)` covering number bounds**:
1. For all `n, r : ℕ`, `T(n, r + 1, r) ≤ (6239 / 1000) / (r + 1) * n.choose r`.
2. There exists `r₀ ≥ 1` such that for all `r ≥ r₀` and all `n : ℕ`,
   `T(n, r + 1, r) ≤ (4911 / 1000) / (r + 1) * n.choose r`. -/
theorem turanSystemNumber_main :
    (∀ n r : ℕ,
      (turanSystemNumber (r + 1) r n : ℝ) ≤
        (6239 / 1000 : ℝ) / ((r : ℝ) + 1) * (n.choose r : ℝ)) ∧
    (∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → ∀ n : ℕ,
      (turanSystemNumber (r + 1) r n : ℝ) ≤
        (4911 / 1000 : ℝ) / ((r : ℝ) + 1) * (n.choose r : ℝ)) :=
  ⟨turanSystemNumber_succ_le_mainPartOne, turanSystemNumber_succ_le_mainPartTwo⟩

end TheoremMain

/-! ### 3. Asymptotic Growth in `R` -/

section CorollaryGeneral

/-- Strict `limsup` asymptotic growth bound: there exists `R₀ ≥ 3` such that for every `R ≥ R₀`,
`Filter.limsup (fun r ↦ turanSystemDensity (r + R) r * (r + R).choose R) atTop <
  R * Real.log R + 3 * R * Real.log (Real.log R)`. -/
theorem exists_limsup_turanSystemDensity_add_mul_choose_lt :
    ∃ R₀ : ℕ, 3 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) atTop <
          (R : ℝ) * Real.log R + 3 * R * Real.log (Real.log R) := by
  obtain ⟨R₀, hR₀3, hmu⟩ := exists_muOpt_lt
  refine ⟨R₀, hR₀3, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := (by decide : 1 ≤ 3).trans (hR₀3.trans hR)
  exact (limsup_turanSystemDensity_add_mul_choose_le_muOpt hR1).trans_lt (hmu R hR)

/-- Non-strict `limsup` asymptotic growth bound: there exists `R₀ ≥ 3` such that for every
`R ≥ R₀`,
`Filter.limsup (fun r ↦ turanSystemDensity (r + R) r * (r + R).choose R) atTop ≤
  R * Real.log R + 3 * R * Real.log (Real.log R)`. -/
theorem exists_limsup_turanSystemDensity_add_mul_choose_le :
    ∃ R₀ : ℕ, 3 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) atTop ≤
          (R : ℝ) * Real.log R + 3 * R * Real.log (Real.log R) := by
  obtain ⟨R₀, hR₀3, hlt⟩ := exists_limsup_turanSystemDensity_add_mul_choose_lt
  exact ⟨R₀, hR₀3, fun R hR ↦ (hlt R hR).le⟩

/-- Eventually-as-`r → ∞` asymptotic growth bound: there exists `R₀ ≥ 3` such that for every
`R ≥ R₀`, eventually as `r → ∞`,
`turanSystemDensity (r + R) r * (r + R).choose R < R * Real.log R + 3 * R * Real.log (Real.log R)`.
-/
theorem exists_eventually_turanSystemDensity_add_mul_choose_lt :
    ∃ R₀ : ℕ, 3 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      ∀ᶠ r : ℕ in atTop,
        turanSystemDensity (r + R) r * ((r + R).choose R : ℝ) <
          (R : ℝ) * Real.log R + 3 * R * Real.log (Real.log R) := by
  obtain ⟨R₀, hR₀3, hmu⟩ := exists_muOpt_lt
  refine ⟨R₀, hR₀3, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := (by decide : 1 ≤ 3).trans (hR₀3.trans hR)
  let M : ℝ := (R : ℝ) * Real.log R + 3 * R * Real.log (Real.log R)
  have hgap : 0 < (M - muOpt R) / 2 := half_pos (sub_pos.mpr (hmu R hR))
  filter_upwards [eventually_turanSystemDensity_add_mul_choose_le_muOpt hR1 hgap] with r hr
  dsimp [M] at hr hgap ⊢
  linarith

/-- Guarded general growth corollary: there exists `R₀ ≥ 3` such that for every `R ≥ R₀`, the
normalized density sequence is bounded and cobounded above with
`Filter.limsup ≤ R * Real.log R + 3 * R * Real.log (Real.log R)`. -/
theorem turanSystemDensity_add_general_corollary :
    ∃ R₀ : ℕ, 3 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      IsBoundedUnder (· ≤ ·) atTop
        (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) ∧
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) atTop ≤
          (R : ℝ) * Real.log R + 3 * R * Real.log (Real.log R) := by
  obtain ⟨R₀, hR₀3, hlt⟩ := exists_limsup_turanSystemDensity_add_mul_choose_lt
  refine ⟨R₀, hR₀3, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := (by decide : 1 ≤ 3).trans (hR₀3.trans hR)
  exact ⟨isBoundedUnder_le_turanSystemDensity_add_mul_choose hR1,
    isCoboundedUnder_le_turanSystemDensity_add_mul_choose R, (hlt R hR).le⟩

end CorollaryGeneral

/-! ### 4. De Caen Sandwiches, Open Problem, and Active Non-Vacuity Witnesses -/

section RemarksAndWitnesses

/-- De Caen's lower bound specialized to `s = r + 1`: `1 / r ≤ t(r + 1, r)` for all `1 ≤ r`. -/
theorem inv_natCast_le_turanSystemDensity_succ {r : ℕ} (hr : 1 ≤ r) :
    1 / (r : ℝ) ≤ turanSystemDensity (r + 1) r := by
  have hdc := deCaen_turanSystemDensity_lower_bound (k := r + 1) (r := r) hr (Nat.le_succ r)
  have hch : r.choose (r - 1) = r := by
    rw [← Nat.choose_symm (Nat.sub_le r 1), Nat.sub_sub_self hr, Nat.choose_one_right]
  simpa [Nat.add_sub_cancel, hch] using hdc

/-- Linearized de Caen lower bound `1 ≤ r * t(r + 1, r)` for all `1 ≤ r`. -/
theorem one_le_mul_turanSystemDensity_succ {r : ℕ} (hr : 1 ≤ r) :
    (1 : ℝ) ≤ (r : ℝ) * turanSystemDensity (r + 1) r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hinv := inv_natCast_le_turanSystemDensity_succ hr
  rw [one_div] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv hr_pos.le
  rwa [mul_inv_cancel₀ hr_pos.ne'] at hmul

/-- Two-sided de Caen and Pikhurko sandwich `1 ≤ r * t(r + 1, r) ≤ 6239 / 1000` for all `1 ≤ r`.
-/
theorem mul_turanSystemDensity_succ_bounds {r : ℕ} (hr : 1 ≤ r) :
    (1 : ℝ) ≤ (r : ℝ) * turanSystemDensity (r + 1) r ∧
      (r : ℝ) * turanSystemDensity (r + 1) r ≤ 6239 / 1000 :=
  ⟨one_le_mul_turanSystemDensity_succ hr, mul_turanSystemDensity_succ_le_mainPartOne r⟩

/-- Guarded asymptotic two-sided enclosure `Filter.limsup (fun r ↦ r * t(r + 1, r)) atTop ∈
[1, 4911 / 1000]`. -/
theorem limsup_mul_turanSystemDensity_succ_bounds :
    IsBoundedUnder (· ≤ ·) atTop (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) ∧
      (1 : ℝ) ≤
        Filter.limsup (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop ∧
      Filter.limsup (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop ≤
        (4911 / 1000 : ℝ) := by
  let u : ℕ → ℝ := fun r ↦ (r : ℝ) * turanSystemDensity (r + 1) r
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u :=
    Filter.isBoundedUnder_of_eventually_le (a := 6239 / 1000)
      (Eventually.of_forall mul_turanSystemDensity_succ_le_mainPartOne)
  have hcob_le : IsCoboundedUnder (· ≤ ·) atTop u :=
    Filter.isCoboundedUnder_le_of_le atTop fun r ↦
      mul_nonneg (Nat.cast_nonneg r) (turanSystemDensity_nonneg _ _)
  have hlo : (1 : ℝ) ≤ Filter.limsup u atTop := by
    refine Filter.le_limsup_of_le hbdd_le fun b hb ↦ ?_
    obtain ⟨r, hr⟩ := ((Filter.eventually_ge_atTop 1).and hb).exists
    exact (one_le_mul_turanSystemDensity_succ hr.1).trans hr.2
  have hhi : Filter.limsup u atTop ≤ (4911 / 1000 : ℝ) := by
    obtain ⟨r₀, _, hr₀⟩ := turanSystemDensity_succ_le_mainPartTwo
    refine Filter.limsup_le_of_le hcob_le ?_
    filter_upwards [Filter.eventually_ge_atTop r₀] with r hr
    have hmul : (r : ℝ) * turanSystemDensity (r + 1) r ≤
        (r : ℝ) * ((4911 / 1000 : ℝ) / ((r : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hr₀ r hr) (Nat.cast_nonneg r)
    have hr_div : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc
      (r : ℝ) * turanSystemDensity (r + 1) r
          ≤ (r : ℝ) * ((4911 / 1000 : ℝ) / ((r : ℝ) + 1)) := hmul
      _ = (4911 / 1000 : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) := by ring
      _ ≤ (4911 / 1000 : ℝ) * 1 := mul_le_mul_of_nonneg_left hr_div (by norm_num)
      _ = (4911 / 1000 : ℝ) := mul_one _
  exact ⟨hbdd_le, hcob_le, hlo, hhi⟩

/-- **De Caen's conjecture** (`r · t(r + 1, r) → ∞` as `r → ∞`). -/
def DeCaenConjecture : Prop :=
  Tendsto (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop atTop

/-- Definitional characterization of `DeCaenConjecture`. -/
lemma deCaenConjecture_def :
    DeCaenConjecture =
      Tendsto (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop atTop := by
  rfl

/-- Equivalence characterization of `DeCaenConjecture`. -/
@[simp, grind =] lemma deCaenConjecture_iff :
    DeCaenConjecture ↔
      Tendsto (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop atTop :=
  Iff.rfl

/-- **Disproof of de Caen's conjecture**. -/
theorem not_deCaenConjecture : ¬ DeCaenConjecture :=
  not_tendsto_mul_turanSystemDensity_succ_atTop

/-- **Concluding open question**: whether `t(r + 1, r) = (1 + o(1)) / r`, equivalently
`r · t(r + 1, r) → 1` as `r → ∞`. -/
def TuranSuccAsympQuestion : Prop :=
  Tendsto (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop (nhds 1)

/-- Definitional characterization of `TuranSuccAsympQuestion`. -/
lemma turanSuccAsympQuestion_def :
    TuranSuccAsympQuestion =
      Tendsto (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop (nhds 1) := by
  rfl

/-- Equivalence characterization of `TuranSuccAsympQuestion`. -/
@[simp, grind =] lemma turanSuccAsympQuestion_iff :
    TuranSuccAsympQuestion ↔
      Tendsto (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop (nhds 1) :=
  Iff.rfl

/-- Because `r · t(r + 1, r) ≥ 1` for all `r ≥ 1` by de Caen's lower bound, the asymptotic question
`TuranSuccAsympQuestion` holds if and only if
`Filter.limsup (fun r ↦ r * t(r + 1, r)) atTop ≤ 1`. -/
theorem turanSuccAsympQuestion_iff_limsup_le_one :
    TuranSuccAsympQuestion ↔
      Filter.limsup (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop ≤ 1 := by
  let u : ℕ → ℝ := fun r ↦ (r : ℝ) * turanSystemDensity (r + 1) r
  constructor
  · intro ht
    rw [turanSuccAsympQuestion_iff] at ht
    exact ht.limsup_eq.le
  · intro hsup
    rw [turanSuccAsympQuestion_iff]
    have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u :=
      Filter.isBoundedUnder_of_eventually_le (a := 6239 / 1000)
        (Eventually.of_forall mul_turanSystemDensity_succ_le_mainPartOne)
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u :=
      Filter.isBoundedUnder_of_eventually_ge (a := 0)
        (Eventually.of_forall fun r ↦
          mul_nonneg (Nat.cast_nonneg r) (turanSystemDensity_nonneg _ _))
    have hinf : (1 : ℝ) ≤ Filter.liminf u atTop := by
      refine Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with r hr
      exact one_le_mul_turanSystemDensity_succ hr
    exact tendsto_of_le_liminf_of_limsup_le hinf hsup hbdd_le hbdd_ge

/-- Active non-vacuity and sharpness witnesses exercising `R = 1` and `R = 2` in
`turanSystemDensity_add_asymp_new`, the sharp graph equality `2 * t(3, 2) = 1`, and the
asymptotic `limsup` enclosures. -/
theorem mainTheorems_active_witnesses :
    ((2 : ℝ) * turanSystemDensity 3 2 = 1 ∧
      Filter.limsup (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop ≤
        (4911 / 1000 : ℝ)) ∧
    ((1 : ℝ) ≤
        Filter.limsup
          (fun r : ℕ ↦ turanSystemDensity (r + 1) r * ((r + 1).choose 1 : ℝ)) atTop ∧
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + 1) r * ((r + 1).choose 1 : ℝ)) atTop <
          (4911 / 1000 : ℝ)) ∧
    ((1 : ℝ) ≤
        Filter.limsup
          (fun r : ℕ ↦ turanSystemDensity (r + 2) r * ((r + 2).choose 2 : ℝ)) atTop ∧
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + 2) r * ((r + 2).choose 2 : ℝ)) atTop ≤
          muOpt 2) ∧
    (∃ R₀ : ℕ, 3 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + R) r * ((r + R).choose R : ℝ)) atTop <
          (R : ℝ) * Real.log R + 3 * R * Real.log (Real.log R)) := by
  have h23 : (2 : ℝ) * turanSystemDensity 3 2 = 1 := by
    rw [turanSystemDensity_two (by decide)]
    norm_num
  have hbdd1 := isBoundedUnder_le_turanSystemDensity_add_mul_choose (R := 1) le_rfl
  have h1_lo : (1 : ℝ) ≤
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + 1) r * ((r + 1).choose 1 : ℝ)) atTop := by
    refine Filter.le_limsup_of_le hbdd1 fun b hb ↦ ?_
    obtain ⟨r, hr⟩ := hb.exists
    exact (one_le_turanSystemDensity_add_mul_choose 1 r).trans hr
  have h1_hi :
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + 1) r * ((r + 1).choose 1 : ℝ)) atTop <
          (4911 / 1000 : ℝ) :=
    (limsup_turanSystemDensity_add_mul_choose_le_muOpt (R := 1) le_rfl).trans_lt muOpt_one_lt
  have hbdd2 := isBoundedUnder_le_turanSystemDensity_add_mul_choose (R := 2) (by decide)
  have h2_lo : (1 : ℝ) ≤
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + 2) r * ((r + 2).choose 2 : ℝ)) atTop := by
    refine Filter.le_limsup_of_le hbdd2 fun b hb ↦ ?_
    obtain ⟨r, hr⟩ := hb.exists
    exact (one_le_turanSystemDensity_add_mul_choose 2 r).trans hr
  have h2_hi :
      Filter.limsup
        (fun r : ℕ ↦ turanSystemDensity (r + 2) r * ((r + 2).choose 2 : ℝ)) atTop ≤
          muOpt 2 :=
    limsup_turanSystemDensity_add_mul_choose_le_muOpt (R := 2) (by decide)
  exact ⟨⟨h23, limsup_mul_turanSystemDensity_succ_bounds.2.2.2⟩,
    ⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩, exists_limsup_turanSystemDensity_add_mul_choose_lt⟩

end RemarksAndWitnesses

end Papers.arxiv_2406_07443
