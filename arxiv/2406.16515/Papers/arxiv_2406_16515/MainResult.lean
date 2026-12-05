module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuldeep S. Meel, Alexis de Colnet, "An
   FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs",
   arXiv:2406.16515, https://arxiv.org/abs/2406.16515. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16515.Concentration
public import Papers.arxiv_2406_16515.MakeComplete
public import CslibFrontier.Foundations.Data.Finset.Median
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Estimator, Full FPRAS, Runtime Bounds, and Non-Vacuity Witness (Lemma 7 & Theorem 1)

Combines normalization (`MakeComplete.lean`, Lemma 1) and concentration (`Concentration.lean`,
Repaired Lemmas 8–9) to prove:

1. **Repaired Lemma 7 (`lemma:main_result_core`, `main.tex:522-527`)**: for every `NormalNFBDD n`,
   `ε > 0`, `κ = ε / (1 + ε)`, and sharp parameters `n_s`, `n_t`, `θ`, the repaired core estimator
   `approxMCnFBDDcoreLayered` succeeds within `(1 ± ε) |B⁻¹(1)|` with probability at least `3 / 4`
   (in fact `≥ 7 / 8`; `repaired_lemma7_accuracy`) in explicit polynomial time
   (`coreLayeredSteps_le`).
2. **Repaired Theorem 1 (`theorem:main_result`, `main.tex:140-146`)**: for every `n : ℕ`, every
   free `NBDD n` (`B.IsFree`), every `ε > 0`, and every `δ > 0`, the full layer-partitioned FPRAS
   `approxMCnFBDDLayered` (using `B.isLive B.source` for exact unsatisfiability detection,
   `makeComplete` normalization, `pmfIID`, and `Cslib.median` over `m = max 1 ⌈8 ln(1/δ)⌉₊`
   independent core runs) returns an `(ε, δ)`-approximation to `B.modelCount`
   (`repaired_theorem1_accuracy`) in explicit polynomial time in `n`, `|B|`, `1 / ε`, and
   `log(1 / δ)` (`repaired_theorem1_runtime`, combined in `repaired_theorem1_fpras`).
3. **Concrete Intended-Domain Joint Non-Vacuity Witness**: `witnessOrNBDD` / `witnessOrNormal`
   (a 2-variable overlapping-`∨` nFBDD computing `x₀ ∨ x₁` with `modelCount = 3`) explicitly
   instantiating both Repaired Lemma 7 and Repaired Theorem 1.

## Main definitions

* `Papers.arxiv_2406_16515.NormalNFBDD.coreLayeredSteps`: explicit operation count for
  `approxMCnFBDDcoreLayered`.
* `Papers.arxiv_2406_16515.NBDD.approxMCnFBDDLayered`: full repaired FPRAS for all free `NBDD n`.
* `Papers.arxiv_2406_16515.NBDD.approxMCnFBDDLayeredSteps`: explicit operation count for
  `approxMCnFBDDLayered`.
* `Papers.arxiv_2406_16515.witnessOrNormal`: concrete 2-variable overlapping-`∨` `NormalNFBDD 2`
  witness with `modelCount = 3`.

## Main results

* `Papers.arxiv_2406_16515.NormalNFBDD.repaired_lemma7_accuracy`
* `Papers.arxiv_2406_16515.NBDD.repaired_theorem1_accuracy`
* `Papers.arxiv_2406_16515.NBDD.repaired_theorem1_runtime`
* `Papers.arxiv_2406_16515.NBDD.repaired_theorem1_fpras`
* `Papers.arxiv_2406_16515.witness_repaired_theorem1`
-/

public section

namespace Papers.arxiv_2406_16515

open Finset
open scoped unitInterval ENNReal

/-! ### Complement law for arbitrary-type `PMF`s -/

/-- For any `PMF α` (not necessarily finite) and any event `E`,
`(p.toOuterMeasure E).toReal + (p.toOuterMeasure Eᶜ).toReal = 1`. -/
theorem toOuterMeasure_toReal_add_compl_any {α : Type*} (p : PMF α) (E : Set α) :
    (p.toOuterMeasure E).toReal + (p.toOuterMeasure Eᶜ).toReal = 1 := by
  have hsum : p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    have hpt : (fun a => E.indicator p a + Eᶜ.indicator p a) = fun a => p a := by
      funext a
      by_cases ha : a ∈ E <;> simp [Set.indicator, ha]
    rw [hpt, p.tsum_coe]
  have h1 := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (toOuterMeasure_apply_ne_top p E) (toOuterMeasure_apply_ne_top p Eᶜ),
    ENNReal.toReal_one] at h1
  exact h1

namespace NormalNFBDD

variable {n : ℕ}

/-! ### Repaired Lemma 7 (`lemma:main_result_core`, `main.tex:522-527`) -/

/-- **Repaired Lemma 7 — Accuracy (`lemma:main_result_core`, `main.tex:522-527`)**: for any
`NormalNFBDD n`, `ε > 0`, `κ = ε / (1 + ε)`, and sharp parameters
`n_s ≥ 4 (2n + 1) (1 + κ)² / (κ² (1 - κ))`, `n_t ≥ max 1 (8 ln(16 |B|))`, and
`θ ≥ 16 n n_t n_s (1 + κ) |B|`, the repaired core estimator `approxMCnFBDDcoreLayered` fails to
approximate `B.modelCount` within `(1 ± ε)` with probability at most `1 / 8` (hence `≤ 1 / 4`). -/
theorem repaired_lemma7_fail_le (B : NormalNFBDD n) {ε : ℝ} (hε : 0 < ε)
    {n_t n_s θ : ℕ} (hnt_pos : 0 < n_t) (hθ_pos : 0 < θ)
    (hns : let κ := ε / (1 + ε)
      4 * (2 * (n : ℝ) + 1) * (1 + κ) ^ 2 / (κ ^ 2 * (1 - κ)) ≤ (n_s : ℝ))
    (hnt : 8 * Real.log (16 * (B.size : ℝ)) ≤ (n_t : ℝ))
    (hθ : let κ := ε / (1 + ε)
      16 * (n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) * (B.size : ℝ) ≤ (θ : ℝ)) :
    ((B.approxMCnFBDDcoreLayered n_t n_s θ).toOuterMeasure
      {est | ¬ ((1 - ε) * (B.modelCount : ℝ) ≤ est ∧
        est ≤ (1 + ε) * (B.modelCount : ℝ))}).toReal ≤ 1 / 4 := by
  set κ : ℝ := ε / (1 + ε)
  have h1e : 0 < 1 + ε := by linarith
  have hκ0 : 0 < κ := div_pos hε h1e
  have hκ1 : κ < 1 := by
    dsimp only [κ]; rw [div_lt_one h1e]; linarith
  have h1m : 0 < 1 - κ := by linarith
  have h1p : 0 < 1 + κ := by linarith
  rw [B.approxMCnFBDDcoreLayered_toOuterMeasure]
  have hsub : ∀ st ∈ (B.layeredRun n_t n_s θ n 0).support,
      st ∈ (fun state : (Fin B.numNodes → ℚ) × Bool ×
          (Fin 0 → Fin n_t × Fin n_s → SampleState B) =>
        if state.2.1 then (0 : ℝ) else ((state.1 B.source : ℝ)⁻¹)) ⁻¹'
        {est | ¬ ((1 - ε) * (B.modelCount : ℝ) ≤ est ∧
          est ≤ (1 + ε) * (B.modelCount : ℝ))} →
      st ∈ {st | st.2.1 = true ∨ ¬ B.GoodTable κ st.1} := by
    intro st _ hbad
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbad ⊢
    by_cases hov : st.2.1 = true
    · exact Or.inl hov
    · right
      intro hG
      simp only [hov, Bool.false_eq_true, ↓reduceIte] at hbad
      have hsrc_l : B.layer B.source ≤ 2 * n := B.layer_le_two_mul_n B.source
      obtain ⟨hlo, hhi⟩ := hG B.source B.source_ne_zeroSink hsrc_l
      rw [B.card_mods_source] at hlo hhi
      have hMpos : (0 : ℝ) < (B.modelCount : ℝ) := Nat.cast_pos.mpr B.modelCount_pos
      have hh_pos : (0 : ℝ) < (st.1 B.source : ℝ) := lt_of_lt_of_le (div_pos h1m hMpos) hlo
      have hinv_lo : (B.modelCount : ℝ) / (1 + κ) ≤ (st.1 B.source : ℝ)⁻¹ := by
        have := (inv_le_inv₀ (div_pos h1p hMpos) hh_pos).mpr hhi
        rwa [inv_div] at this
      have hinv_hi : (st.1 B.source : ℝ)⁻¹ ≤ (B.modelCount : ℝ) / (1 - κ) := by
        have := (inv_le_inv₀ hh_pos (div_pos h1m hMpos)).mpr hlo
        rwa [inv_div] at this
      have hlow_eq : (1 - ε) * (B.modelCount : ℝ) ≤ (B.modelCount : ℝ) / (1 + κ) := by
        have hcoeff : 1 - ε ≤ 1 / (1 + κ) := by
          rw [le_div_iff₀ h1p]
          dsimp only [κ]
          have h1 : (1 - ε) * (1 + ε / (1 + ε)) = 1 - 2 * ε ^ 2 / (1 + ε) := by
            field_simp [h1e.ne']; ring
          rw [h1]
          have hsq : 0 ≤ 2 * ε ^ 2 / (1 + ε) := by positivity
          linarith
        calc (1 - ε) * (B.modelCount : ℝ)
            ≤ (1 / (1 + κ)) * (B.modelCount : ℝ) := mul_le_mul_of_nonneg_right hcoeff hMpos.le
          _ = (B.modelCount : ℝ) / (1 + κ) := by ring
      have hhi_eq : (B.modelCount : ℝ) / (1 - κ) = (1 + ε) * (B.modelCount : ℝ) := by
        dsimp only [κ]
        field_simp [h1e.ne']
        ring
      exact hbad ⟨hlow_eq.trans hinv_lo, hinv_hi.trans_eq hhi_eq⟩
  have h1 := (toOuterMeasure_mono_support_any (B.layeredRun n_t n_s θ n 0) hsub).trans
    (B.repaired_lemma9_bad_or_overflow hκ0 hκ1 hnt_pos hθ_pos hns hnt hθ)
  linarith

/-- **Repaired Lemma 7 — Success probability (`lemma:main_result_core`)**:
`approxMCnFBDDcoreLayered` returns an estimate in `(1 ± ε) |B⁻¹(1)|` with probability at least
`3 / 4`. -/
theorem repaired_lemma7_accuracy (B : NormalNFBDD n) {ε : ℝ} (hε : 0 < ε)
    {n_t n_s θ : ℕ} (hnt_pos : 0 < n_t) (hθ_pos : 0 < θ)
    (hns : let κ := ε / (1 + ε)
      4 * (2 * (n : ℝ) + 1) * (1 + κ) ^ 2 / (κ ^ 2 * (1 - κ)) ≤ (n_s : ℝ))
    (hnt : 8 * Real.log (16 * (B.size : ℝ)) ≤ (n_t : ℝ))
    (hθ : let κ := ε / (1 + ε)
      16 * (n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) * (B.size : ℝ) ≤ (θ : ℝ)) :
    (3 / 4 : ℝ) ≤ ((B.approxMCnFBDDcoreLayered n_t n_s θ).toOuterMeasure
      {est | (1 - ε) * (B.modelCount : ℝ) ≤ est ∧ est ≤ (1 + ε) * (B.modelCount : ℝ)}).toReal := by
  have hfail := B.repaired_lemma7_fail_le hε hnt_pos hθ_pos hns hnt hθ
  have hadd := toOuterMeasure_toReal_add_compl_any (B.approxMCnFBDDcoreLayered n_t n_s θ)
    {est | (1 - ε) * (B.modelCount : ℝ) ≤ est ∧ est ≤ (1 + ε) * (B.modelCount : ℝ)}
  have hcompl_eq : ({est : ℝ | (1 - ε) * (B.modelCount : ℝ) ≤ est ∧
      est ≤ (1 + ε) * (B.modelCount : ℝ)})ᶜ =
      {est : ℝ | ¬ ((1 - ε) * (B.modelCount : ℝ) ≤ est ∧
        est ≤ (1 + ε) * (B.modelCount : ℝ))} := rfl
  rw [hcompl_eq] at hadd
  linarith

/-- Explicit worst-case step count for one call to `approxMCnFBDDcoreLayered B n_t n_s θ`:
across `n` layer pairs with at most `n` active groups of `n_t * n_s` states, each active sample
set is interrupted before reaching cardinality `θ`, so processing all nodes/edges costs
`O(n · n_t · n_s · θ · |B|²)` plus `O(n_t · (n_s + n_t) · |B|)` for computing the medians. -/
@[expose]
def coreLayeredSteps (B : NormalNFBDD n) (n_t n_s θ : ℕ) : ℕ :=
  n * n_t * n_s * (θ + 1) * (B.size + 1) ^ 2 + n_t * (n_s + n_t) * (B.size + 1)

end NormalNFBDD

namespace NBDD

variable {n : ℕ}

/-! ### Full Repaired FPRAS (`approxMCnFBDDLayered`) and Repaired Theorem 1 -/

/-- Effective accuracy parameter `ε' = min ε (1 / 2)` ensuring `κ' = ε' / (1 + ε') ≤ 1 / 3` and
`(1 + κ')² / (1 - κ') ≤ 8 / 3 ≤ 3`. -/
@[expose]
noncomputable def effEps (ε : ℝ) : ℝ := min ε (1 / 2)

/-- Effective `κ' = ε' / (1 + ε')`. -/
@[expose]
noncomputable def effKappa (ε : ℝ) : ℝ := effEps ε / (1 + effEps ε)

/-- Explicit batch size `n_s = max 1 ⌈12 (2n + 1) / κ'²⌉₊` for `approxMCnFBDDLayered`. -/
@[expose]
noncomputable def fprasNs (n : ℕ) (ε : ℝ) : ℕ :=
  max 1 ⌈12 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2⌉₊

/-- Explicit number of median batches `n_t = max 1 ⌈8 ln(16 |B'|)⌉₊` for `approxMCnFBDDLayered`. -/
@[expose]
noncomputable def fprasNt (sizeB' : ℕ) : ℕ :=
  max 1 ⌈8 * Real.log (16 * (sizeB' : ℝ))⌉₊

/-- Explicit interruption threshold `θ = max 1 ⌈16 n n_t n_s (1 + κ') |B'|⌉₊`. -/
@[expose]
noncomputable def fprasTheta (n sizeB' : ℕ) (ε : ℝ) : ℕ :=
  max 1 ⌈16 * (n : ℝ) * (fprasNt sizeB' : ℝ) * (fprasNs n ε : ℝ) *
    (1 + effKappa ε) * (sizeB' : ℝ)⌉₊

/-- Explicit outer repetition count `m = max 1 ⌈8 ln(1 / δ)⌉₊`. -/
@[expose]
noncomputable def fprasReps (δ : ℝ) : ℕ :=
  max 1 ⌈8 * Real.log (1 / δ)⌉₊

/-- Full repaired FPRAS `approxMCnFBDDLayered` for `#nFBDD` (repaired Algorithm 6,
`main.tex:360-366`), handling every free `NBDD n` (`B.IsFree`):
1. If `B.isLive B.source = false` (linear-time exact unsatisfiability check), returns `0`.
2. Else if `n = 0`, returns `1` (exact unique empty assignment).
3. Else normalizes `B` via `B.makeComplete` (Lemma 1), runs `m = fprasReps δ` independent copies
   of `approxMCnFBDDcoreLayered` with sharp parameters `(fprasNt, fprasNs, fprasTheta)`, and
   aggregates them using `Cslib.median`. -/
@[expose] noncomputable def approxMCnFBDDLayered (B : NBDD n) (hfree : B.IsFree) (ε δ : ℝ) :
    PMF ℝ :=
  if hlive : B.isLive B.source = false then
    PMF.pure 0
  else if hn : n = 0 then
    PMF.pure 1
  else
    have hpos : 0 < B.modelCount := by
      have htr : B.isLive B.source = true := Bool.eq_true_of_not_eq_false hlive
      obtain ⟨α, hα⟩ := (B.isLive_eq_true_iff hfree B.source).mp htr
      exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
    let B' := B.makeComplete (Nat.pos_of_ne_zero hn) hfree hpos
    let n_s := fprasNs n ε
    let n_t := fprasNt B'.size
    let θ := fprasTheta n B'.size ε
    let m := fprasReps δ
    (pmfIID m (B'.approxMCnFBDDcoreLayered n_t n_s θ)).map Cslib.median

/-- Explicit worst-case step count of `approxMCnFBDDLayered B hfree ε δ`. -/
@[expose] noncomputable def approxMCnFBDDLayeredSteps (B : NBDD n) (hfree : B.IsFree) (ε δ : ℝ) :
    ℕ :=
  if hlive : B.isLive B.source = false then
    B.size + 1
  else if hn : n = 0 then
    B.size + 1
  else
    have hpos : 0 < B.modelCount := by
      have htr : B.isLive B.source = true := Bool.eq_true_of_not_eq_false hlive
      obtain ⟨α, hα⟩ := (B.isLive_eq_true_iff hfree B.source).mp htr
      exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
    let B' := B.makeComplete (Nat.pos_of_ne_zero hn) hfree hpos
    (B.size + 1) + B.makeCompleteSteps (Nat.pos_of_ne_zero hn) hfree hpos +
      fprasReps δ * B'.coreLayeredSteps (fprasNt B'.size) (fprasNs n ε) (fprasTheta n B'.size ε)

private theorem effEps_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < effEps ε ∧ effEps ε ≤ ε ∧ effEps ε ≤ 1 / 2 :=
  ⟨lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩

private theorem effKappa_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < effKappa ε ∧ effKappa ε ≤ 1 / 3 ∧
    (1 + effKappa ε) ^ 2 / (1 - effKappa ε) ≤ 3 ∧
    1 / effKappa ε ≤ 1 / ε + 3 := by
  obtain ⟨he0, _, hehalf⟩ := effEps_bounds hε
  have h1e : 0 < 1 + effEps ε := by linarith
  have hk0 : 0 < effKappa ε := div_pos he0 h1e
  have hk13 : effKappa ε ≤ 1 / 3 := by
    dsimp only [effKappa]
    rw [div_le_div_iff₀ h1e (by norm_num)]
    linarith
  have hratio : (1 + effKappa ε) ^ 2 / (1 - effKappa ε) ≤ 3 := by
    have h1m : 0 < 1 - effKappa ε := by linarith
    rw [div_le_iff₀ h1m]
    nlinarith
  have hinv : 1 / effKappa ε ≤ 1 / ε + 3 := by
    have heq : 1 / effKappa ε = 1 / effEps ε + 1 := by
      dsimp only [effKappa]
      field_simp [he0.ne', h1e.ne']
    rw [heq]
    rcases le_total ε (1 / 2) with hle | hge
    · have : effEps ε = ε := min_eq_left hle
      rw [this]; linarith
    · have : effEps ε = 1 / 2 := min_eq_right hge
      rw [this]
      have : 0 < 1 / ε := by positivity
      linarith
  exact ⟨hk0, hk13, hratio, hinv⟩

/-- Median amplification of any real-valued `PMF` with single-run failure probability `≤ 1 / 4`. -/
private theorem prob_median_iid_fail_le {p : PMF ℝ} {lo hi : ℝ}
    (hfail : (p.toOuterMeasure {x | ¬ (lo ≤ x ∧ x ≤ hi)}).toReal ≤ 1 / 4)
    {m : ℕ} (hm : 0 < m) :
    (((pmfIID m p).map Cslib.median).toOuterMeasure {x | ¬ (lo ≤ x ∧ x ≤ hi)}).toReal ≤
      Real.exp (-(m : ℝ) / 8) := by
  classical
  let isBad : ℝ → Bool := fun x => decide (¬ (lo ≤ x ∧ x ≤ hi))
  let score : Fin m → Bool → ℝ := fun _ b => if b then 1 else 0
  rw [toOuterMeasure_map_apply_toReal]
  have hsub : ∀ xs ∈ (pmfIID m p).support,
      xs ∈ Cslib.median ⁻¹' {x | ¬ (lo ≤ x ∧ x ≤ hi)} →
      xs ∈ (fun xs : Fin m → ℝ => fun i => isBad (xs i)) ⁻¹'
        {bs : Fin m → Bool |
          (∑ i : Fin m, ∑ b : Bool, ((p.map isBad) b).toReal * score i b) +
            (Fintype.card (Fin m) : ℝ) * (1 / 4 : ℝ) ≤ ∑ i : Fin m, score i (bs i)} := by
    intro xs _ hbad
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbad ⊢
    have hmean_each : ∀ i : Fin m,
        ∑ b : Bool, ((p.map isBad) b).toReal * score i b ≤ 1 / 4 := by
      intro i
      have h1 : ∑ b : Bool, ((p.map isBad) b).toReal * score i b =
          ((p.map isBad).toOuterMeasure {b | b = true}).toReal := by
        rw [toOuterMeasure_pred_toReal]
      rw [h1, toOuterMeasure_map_apply_toReal]
      have hpre : isBad ⁻¹' {b | b = true} = {x | ¬ (lo ≤ x ∧ x ≤ hi)} := by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, isBad, decide_eq_true_eq]
      rw [hpre]
      exact hfail
    have hmean_sum : ∑ i : Fin m, ∑ b : Bool, ((p.map isBad) b).toReal * score i b ≤
        (m : ℝ) / 4 := by
      calc ∑ i : Fin m, ∑ b : Bool, ((p.map isBad) b).toReal * score i b
          ≤ ∑ _i : Fin m, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => hmean_each i
        _ = (m : ℝ) / 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hge_half : (m : ℝ) / 2 ≤ ∑ i : Fin m, score i (isBad (xs i)) := by
      by_contra hlt
      push Not at hlt
      have hsum_card : ∑ i : Fin m, score i (isBad (xs i)) =
          (#{i : Fin m | ¬ (lo ≤ xs i ∧ xs i ≤ hi)} : ℝ) := by
        simp only [score, isBad, decide_eq_true_eq, Finset.sum_boole]
      rw [hsum_card] at hlt
      have hbad_lt : 2 * #{i : Fin m | ¬ (lo ≤ xs i ∧ xs i ≤ hi)} < m := by
        have h2 : (2 * (#{i : Fin m | ¬ (lo ≤ xs i ∧ xs i ≤ hi)} : ℝ)) < (m : ℝ) := by linarith
        exact_mod_cast h2
      have hcompl : #{i : Fin m | lo ≤ xs i ∧ xs i ≤ hi} +
          #{i : Fin m | ¬ (lo ≤ xs i ∧ xs i ≤ hi)} = m := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun i : Fin m => lo ≤ xs i ∧ xs i ≤ hi)
        simpa [Finset.card_univ, Fintype.card_fin] using h
      have hmaj : Fintype.card (Fin m) < 2 * #{i : Fin m | lo ≤ xs i ∧ xs i ≤ hi} := by
        rw [Fintype.card_fin]; omega
      have hlo_cnt : #{i : Fin m | lo ≤ xs i ∧ xs i ≤ hi} ≤ #{i : Fin m | lo ≤ xs i} :=
        Finset.card_le_card fun i hi' =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2.1⟩
      have hhi_cnt : #{i : Fin m | lo ≤ xs i ∧ xs i ≤ hi} ≤ #{i : Fin m | xs i ≤ hi} :=
        Finset.card_le_card fun i hi' =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2.2⟩
      exact hbad ⟨Cslib.le_median (by omega), Cslib.median_le (by omega)⟩
    rw [Fintype.card_fin]
    linarith
  have h1 := toOuterMeasure_mono_support_any (pmfIID m p) hsub
  rw [← toOuterMeasure_map_apply_toReal (pmfIID m p) (fun xs i => isBad (xs i)),
    pmfIID_map_eq_pi m p isBad] at h1
  have hscore_icc : ∀ (i : Fin m) (b : Bool), b ∈ (p.map isBad).support →
      score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _; dsimp only [score]; split_ifs <;> norm_num
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin m => p.map isBad)
    score hscore_icc (γ := 1 / 4) (by norm_num)
  have hexp_eq : -2 * (Fintype.card (Fin m) : ℝ) * (1 / 4 : ℝ) ^ 2 = -(m : ℝ) / 8 := by
    rw [Fintype.card_fin]; ring
  rw [hexp_eq] at hhoeff
  have _ := hm
  exact h1.trans hhoeff

/-- **Repaired Theorem 1 — Accuracy (`theorem:main_result`, `main.tex:140-146`)**: for every
`n : ℕ`, every free `B : NBDD n`, every `ε > 0`, and every `δ > 0`, `approxMCnFBDDLayered`
returns an estimate in `(1 ± ε) |B⁻¹(1)|` with probability at least `1 - δ`. -/
theorem repaired_theorem1_accuracy (B : NBDD n) (hfree : B.IsFree) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ ((B.approxMCnFBDDLayered hfree ε δ).toOuterMeasure
      {est | (1 - ε) * (B.modelCount : ℝ) ≤ est ∧ est ≤ (1 + ε) * (B.modelCount : ℝ)}).toReal := by
  classical
  unfold approxMCnFBDDLayered
  split_ifs with hlive hn
  · have hmc0 : B.modelCount = 0 := by
      by_contra hnz
      obtain ⟨α, hα⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hnz)
      have htr : B.isLive B.source = true :=
        (B.isLive_eq_true_iff hfree B.source).mpr ⟨α, (Finset.mem_filter.mp hα).2⟩
      rw [hlive] at htr; cases htr
    rw [toOuterMeasure_pure_apply_toReal]
    simp only [Set.mem_ofPred_eq, hmc0, Nat.cast_zero, mul_zero, le_refl, and_self, ↓reduceIte]
    linarith
  · subst hn
    have htr : B.isLive B.source = true := Bool.eq_true_of_not_eq_false hlive
    obtain ⟨α, hα⟩ := (B.isLive_eq_true_iff hfree B.source).mp htr
    have hpos : 0 < B.modelCount :=
      Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
    have hle1 : B.modelCount ≤ 1 := by simpa using B.modelCount_le_two_pow
    have hmc1 : B.modelCount = 1 := by omega
    have hmem : (1 : ℝ) ∈ {est | (1 - ε) * (B.modelCount : ℝ) ≤ est ∧
        est ≤ (1 + ε) * (B.modelCount : ℝ)} := by
      rw [hmc1]; simp only [Set.mem_ofPred_eq, Nat.cast_one, mul_one]
      exact ⟨by linarith, by linarith⟩
    rw [toOuterMeasure_pure_apply_toReal]
    simp only [hmem, ↓reduceIte]
    linarith
  · by_cases hδ1 : 1 ≤ δ
    · exact (by linarith : 1 - δ ≤ 0).trans ENNReal.toReal_nonneg
    · push Not at hδ1
      have hpos : 0 < B.modelCount := by
        have htr : B.isLive B.source = true := Bool.eq_true_of_not_eq_false hlive
        obtain ⟨α, hα⟩ := (B.isLive_eq_true_iff hfree B.source).mp htr
        exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
      set B' := B.makeComplete (Nat.pos_of_ne_zero hn) hfree hpos
      have hmc_eq : B'.modelCount = B.modelCount :=
        B.modelCount_makeComplete (Nat.pos_of_ne_zero hn) hfree hpos
      obtain ⟨he0, he_le, _⟩ := effEps_bounds hε
      obtain ⟨hk0, hk13, hratio, _⟩ := effKappa_bounds hε
      have hns_ok : 4 * (2 * (n : ℝ) + 1) * (1 + effKappa ε) ^ 2 /
          ((effKappa ε) ^ 2 * (1 - effKappa ε)) ≤ (fprasNs n ε : ℝ) := by
        have h1 : 4 * (2 * (n : ℝ) + 1) * (1 + effKappa ε) ^ 2 /
            ((effKappa ε) ^ 2 * (1 - effKappa ε)) =
            4 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2 *
              ((1 + effKappa ε) ^ 2 / (1 - effKappa ε)) := by
          have h1m : 1 - effKappa ε ≠ 0 := by linarith
          field_simp [hk0.ne', h1m]
        have h2 : 4 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2 *
            ((1 + effKappa ε) ^ 2 / (1 - effKappa ε)) ≤
            12 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2 := by
          calc 4 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2 *
                ((1 + effKappa ε) ^ 2 / (1 - effKappa ε))
              ≤ 4 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2 * 3 :=
                mul_le_mul_of_nonneg_left hratio (by positivity)
            _ = 12 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2 := by ring
        have h3 : 12 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2 ≤ (fprasNs n ε : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
        linarith
      have hnt_pos : 0 < fprasNt B'.size := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hnt_ok : 8 * Real.log (16 * (B'.size : ℝ)) ≤ (fprasNt B'.size : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hθ_pos : 0 < fprasTheta n B'.size ε := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hθ_ok : 16 * (n : ℝ) * (fprasNt B'.size : ℝ) * (fprasNs n ε : ℝ) *
          (1 + effKappa ε) * (B'.size : ℝ) ≤ (fprasTheta n B'.size ε : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hcore_eff := B'.repaired_lemma7_fail_le he0 hnt_pos hθ_pos hns_ok hnt_ok hθ_ok
      have hcore_eps :
          ((B'.approxMCnFBDDcoreLayered (fprasNt B'.size) (fprasNs n ε)
            (fprasTheta n B'.size ε)).toOuterMeasure
            {est | ¬ ((1 - ε) * (B.modelCount : ℝ) ≤ est ∧
              est ≤ (1 + ε) * (B.modelCount : ℝ))}).toReal ≤ 1 / 4 := by
        refine (toOuterMeasure_mono_support_any _ fun est _ hnot => ?_).trans hcore_eff
        simp only [Set.mem_ofPred_eq] at hnot ⊢
        rw [hmc_eq]
        intro ⟨hlo, hhi⟩
        have hM0 : (0 : ℝ) ≤ (B.modelCount : ℝ) := Nat.cast_nonneg _
        exact hnot ⟨by nlinarith, by nlinarith⟩
      have hm_pos : 0 < fprasReps δ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hmed_fail := prob_median_iid_fail_le hcore_eps hm_pos
      have hm_ok : 8 * Real.log (1 / δ) ≤ (fprasReps δ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hexp_le : Real.exp (-(fprasReps δ : ℝ) / 8) ≤ δ := by
        have harg : -(fprasReps δ : ℝ) / 8 ≤ -Real.log (1 / δ) := by linarith
        calc Real.exp (-(fprasReps δ : ℝ) / 8)
            ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr harg
          _ = (Real.exp (Real.log (1 / δ)))⁻¹ := Real.exp_neg _
          _ = (1 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
          _ = δ := by field_simp [hδ.ne']
      have hfail_le : (((pmfIID (fprasReps δ) (B'.approxMCnFBDDcoreLayered
            (fprasNt B'.size) (fprasNs n ε) (fprasTheta n B'.size ε))).map
            Cslib.median).toOuterMeasure
            {est | ¬ ((1 - ε) * (B.modelCount : ℝ) ≤ est ∧
              est ≤ (1 + ε) * (B.modelCount : ℝ))}).toReal ≤ δ :=
        hmed_fail.trans hexp_le
      have hadd := toOuterMeasure_toReal_add_compl_any
        ((pmfIID (fprasReps δ) (B'.approxMCnFBDDcoreLayered
          (fprasNt B'.size) (fprasNs n ε) (fprasTheta n B'.size ε))).map Cslib.median)
        {est | (1 - ε) * (B.modelCount : ℝ) ≤ est ∧ est ≤ (1 + ε) * (B.modelCount : ℝ)}
      have hcompl_eq : ({est : ℝ | (1 - ε) * (B.modelCount : ℝ) ≤ est ∧
          est ≤ (1 + ε) * (B.modelCount : ℝ)})ᶜ =
          {est : ℝ | ¬ ((1 - ε) * (B.modelCount : ℝ) ≤ est ∧
            est ≤ (1 + ε) * (B.modelCount : ℝ))} := rfl
      rw [hcompl_eq] at hadd
      linarith

/-- Upper bound on `max 1 ⌈x⌉₊` for `0 ≤ x`: `(max 1 ⌈x⌉₊ : ℝ) ≤ x + 1`. -/
private theorem nat_max_one_ceil_le {x : ℝ} (hx : 0 ≤ x) :
    ((max 1 ⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := by
  by_cases h : 1 ≤ ⌈x⌉₊
  · rw [max_eq_right h]
    exact (Nat.ceil_lt_add_one hx).le
  · rw [max_eq_left (by omega)]
    push_cast; linarith

/-- Pure real arithmetic core for `repaired_theorem1_runtime` (kept free of DAG terms). -/
private theorem runtime_arith_bound {N S E L D nR sB' mk ns nt th m : ℝ}
    (hN : 1 ≤ N) (hS : 1 ≤ S) (hE : 3 ≤ E) (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hn0 : 0 ≤ nR) (hn_le : nR ≤ N)
    (hs0 : 0 ≤ sB') (hs_le : sB' ≤ 18 * N * S ^ 2)
    (hmk : mk ≤ 20 * N * S ^ 2)
    (hns0 : 0 ≤ ns) (hns : ns ≤ 25 * N * E ^ 2)
    (hnt0 : 0 ≤ nt) (hnt : nt ≤ 8 * L)
    (hth0 : 0 ≤ th) (hth : th + 1 ≤ 120000 * N ^ 3 * S ^ 2 * E ^ 2 * L)
    (hm : m ≤ 8 * D) :
    S + mk + m * (nR * nt * ns * (th + 1) * (sB' + 1) ^ 2 + nt * (ns + nt) * (sB' + 1)) ≤
      (10 ^ 11 : ℝ) * (N ^ 7 * S ^ 6 * E ^ 4 * L ^ 2 * D) := by
  set Q : ℝ := N ^ 7 * S ^ 6 * E ^ 4 * L ^ 2
  set P : ℝ := Q * D
  have hQ0 : 0 ≤ Q := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hNS2 : 1 ≤ N * S ^ 2 := by nlinarith only [hN, hS]
  have hs1 : sB' + 1 ≤ 19 * N * S ^ 2 := by linarith only [hs_le, hNS2]
  have hs1_sq : (sB' + 1) ^ 2 ≤ (19 * N * S ^ 2) ^ 2 := by nlinarith only [hs1, hs0]
  have hN17 : N ≤ N ^ 7 := by
    calc N = N * 1 := (mul_one N).symm
      _ ≤ N * N ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ hN) (by linarith only [hN])
      _ = N ^ 7 := by ring
  have hN27 : N ^ 2 ≤ N ^ 7 := by
    calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
      _ ≤ N ^ 2 * N ^ 5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hN) (by positivity)
      _ = N ^ 7 := by ring
  have hS26 : S ^ 2 ≤ S ^ 6 := by
    calc S ^ 2 = S ^ 2 * 1 := (mul_one _).symm
      _ ≤ S ^ 2 * S ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hS) (by positivity)
      _ = S ^ 6 := by ring
  have hE24 : E ^ 2 ≤ E ^ 4 := by
    calc E ^ 2 = E ^ 2 * 1 := (mul_one _).symm
      _ ≤ E ^ 2 * E ^ 2 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [hE])) (by positivity)
      _ = E ^ 4 := by ring
  have hE4 : 1 ≤ E ^ 4 := one_le_pow₀ (by linarith only [hE])
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hmono_base : N * S ^ 2 ≤ P := by
    have h1 : N * S ^ 2 ≤ N ^ 7 * S ^ 6 := mul_le_mul hN17 hS26 (by positivity) (by positivity)
    have h2 : 1 ≤ E ^ 4 * L ^ 2 * D := by
      have ha : 1 ≤ E ^ 4 * L ^ 2 := by nlinarith only [hE4, hL2]
      nlinarith only [ha, hD]
    calc N * S ^ 2 ≤ N ^ 7 * S ^ 6 := h1
      _ = (N ^ 7 * S ^ 6) * 1 := (mul_one _).symm
      _ ≤ (N ^ 7 * S ^ 6) * (E ^ 4 * L ^ 2 * D) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = P := by dsimp only [P, Q]; ring
  have hterm1 : nR * nt * ns * (th + 1) * (sB' + 1) ^ 2 ≤ 8664000000 * Q := by
    have h1 : nR * nt ≤ N * (8 * L) := mul_le_mul hn_le hnt hnt0 (by positivity)
    have h2 : nR * nt * ns ≤ (N * (8 * L)) * (25 * N * E ^ 2) :=
      mul_le_mul h1 hns hns0 (by positivity)
    have h3 : nR * nt * ns * (th + 1) ≤
        ((N * (8 * L)) * (25 * N * E ^ 2)) * (120000 * N ^ 3 * S ^ 2 * E ^ 2 * L) :=
      mul_le_mul h2 hth (by linarith only [hth0]) (by positivity)
    have h4 : nR * nt * ns * (th + 1) * (sB' + 1) ^ 2 ≤
        (((N * (8 * L)) * (25 * N * E ^ 2)) * (120000 * N ^ 3 * S ^ 2 * E ^ 2 * L)) *
          (19 * N * S ^ 2) ^ 2 :=
      mul_le_mul h3 hs1_sq (by positivity) (by positivity)
    have h4_eq : (((N * (8 * L)) * (25 * N * E ^ 2)) *
        (120000 * N ^ 3 * S ^ 2 * E ^ 2 * L)) * (19 * N * S ^ 2) ^ 2 = 8664000000 * Q := by
      dsimp only [Q]; ring
    linarith only [h4, h4_eq]
  have hterm2 : nt * (ns + nt) * (sB' + 1) ≤ 5016 * Q := by
    have hsum : ns + nt ≤ 33 * N * E ^ 2 * L := by
      have ha : 25 * N * E ^ 2 ≤ 25 * N * E ^ 2 * L := by
        have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 25 * N * E ^ 2)
        linarith only [this]
      have hb : 8 * L ≤ 8 * N * E ^ 2 * L := by
        have hNE : 1 ≤ N * E ^ 2 := by nlinarith only [hN, hE]
        have := mul_le_mul_of_nonneg_right hNE (by positivity : (0 : ℝ) ≤ 8 * L)
        linarith only [this]
      linarith only [hns, hnt, ha, hb]
    have hA : nt * (ns + nt) ≤ (8 * L) * (33 * N * E ^ 2 * L) :=
      mul_le_mul hnt hsum (by linarith only [hns0, hnt0]) (by positivity)
    have hB : nt * (ns + nt) * (sB' + 1) ≤ ((8 * L) * (33 * N * E ^ 2 * L)) * (19 * N * S ^ 2) :=
      mul_le_mul hA hs1 (by linarith only [hs0]) (by positivity)
    have hC : ((8 * L) * (33 * N * E ^ 2 * L)) * (19 * N * S ^ 2) =
        5016 * (N ^ 2 * S ^ 2 * E ^ 2) * L ^ 2 := by ring
    have hpow : N ^ 2 * S ^ 2 * E ^ 2 ≤ N ^ 7 * S ^ 6 * E ^ 4 :=
      mul_le_mul (mul_le_mul hN27 hS26 (by positivity) (by positivity)) hE24
        (by positivity) (by positivity)
    have hD2 : 5016 * (N ^ 2 * S ^ 2 * E ^ 2) * L ^ 2 ≤ 5016 * Q := by
      have h5016 := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 5016)
      have hL2mul := mul_le_mul_of_nonneg_right h5016 (by positivity : (0 : ℝ) ≤ L ^ 2)
      have hQeq : 5016 * (N ^ 7 * S ^ 6 * E ^ 4) * L ^ 2 = 5016 * Q := by dsimp only [Q]; ring
      linarith only [hL2mul, hQeq]
    linarith only [hB, hC, hD2]
  have hcore : nR * nt * ns * (th + 1) * (sB' + 1) ^ 2 + nt * (ns + nt) * (sB' + 1) ≤
      9000000000 * Q := by linarith only [hterm1, hterm2, hQ0]
  have hrep : m * (nR * nt * ns * (th + 1) * (sB' + 1) ^ 2 + nt * (ns + nt) * (sB' + 1)) ≤
      72000000000 * P := by
    have h1 := mul_le_mul hm hcore (by positivity) (by positivity)
    have hPQ : (8 * D) * (9000000000 * Q) = 72000000000 * P := by dsimp only [P]; ring
    linarith only [h1, hPQ]
  have hpre : S + mk ≤ 21 * P := by
    have hS_le : S ≤ N * S ^ 2 := by nlinarith only [hN, hS]
    linarith only [hS_le, hmk, hmono_base]
  have hcoeff : (72000000000 : ℝ) + 21 ≤ (10 ^ 11 : ℝ) := by norm_num
  have htotal : S + mk +
      m * (nR * nt * ns * (th + 1) * (sB' + 1) ^ 2 + nt * (ns + nt) * (sB' + 1)) ≤
      ((72000000000 : ℝ) + 21) * P := by linarith only [hpre, hrep]
  exact htotal.trans (mul_le_mul_of_nonneg_right hcoeff hP0)

private theorem one_le_mul_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  simpa only [one_mul] using mul_le_mul ha hb zero_le_one (le_trans zero_le_one ha)

private theorem fprasNs_le (n : ℕ) {ε N E : ℝ} (hε : 0 < ε)
    (hN : 1 ≤ N) (hE : 3 ≤ E) (hn : (n : ℝ) + 1 ≤ N) (hEε : 1 / ε + 3 ≤ E) :
    (fprasNs n ε : ℝ) ≤ 25 * N * E ^ 2 := by
  obtain ⟨hk0, _, _, hkinv⟩ := effKappa_bounds hε
  have h1 := nat_max_one_ceil_le (x := 12 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2)
    (by positivity)
  have ha : 12 * (2 * (n : ℝ) + 1) ≤ 24 * N := by linarith
  have hinv' : (effKappa ε)⁻¹ ≤ E := by rw [← one_div]; linarith
  have hinv2 : (effKappa ε)⁻¹ ^ 2 ≤ E ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hk0.le) hinv' 2
  have hdiv : 12 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2 ≤ 24 * N * E ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul ha hinv2 (sq_nonneg _) (by linarith)
  have hNE : 1 ≤ N * E ^ 2 := one_le_mul_of_one_le hN (one_le_pow₀ (by linarith))
  have hstep : (fprasNs n ε : ℝ) ≤ 12 * (2 * (n : ℝ) + 1) / (effKappa ε) ^ 2 + 1 := h1
  linarith only [hstep, hdiv, hNE]

private theorem fprasNt_le {sizeB' : ℕ} {N S L : ℝ}
    (h1 : 1 ≤ sizeB') (hB' : (sizeB' : ℝ) ≤ 18 * N * S ^ 2)
    (hL : Real.log (288 * N * S ^ 2) + 1 ≤ L) :
    (fprasNt sizeB' : ℝ) ≤ 8 * L := by
  have hs1 : (1 : ℝ) ≤ (sizeB' : ℝ) := by exact_mod_cast h1
  have h16 : (1 : ℝ) ≤ 16 * (sizeB' : ℝ) := by linarith
  have hlog0 : 0 ≤ 8 * Real.log (16 * (sizeB' : ℝ)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg h16)
  have hup : (fprasNt sizeB' : ℝ) ≤ 8 * Real.log (16 * (sizeB' : ℝ)) + 1 :=
    nat_max_one_ceil_le hlog0
  have hlog_le : Real.log (16 * (sizeB' : ℝ)) ≤ Real.log (288 * N * S ^ 2) :=
    Real.log_le_log (by linarith) (by linarith)
  linarith only [hup, hlog_le, hL]

private theorem fprasTheta_add_one_le (n sizeB' : ℕ) {ε N S E L : ℝ} (hε : 0 < ε)
    (hN : 1 ≤ N) (hS : 1 ≤ S) (hE : 3 ≤ E) (hL : 1 ≤ L)
    (hn : (n : ℝ) ≤ N) (hB' : (sizeB' : ℝ) ≤ 18 * N * S ^ 2)
    (hns : (fprasNs n ε : ℝ) ≤ 25 * N * E ^ 2)
    (hnt : (fprasNt sizeB' : ℝ) ≤ 8 * L) :
    (fprasTheta n sizeB' ε : ℝ) + 1 ≤ 120000 * N ^ 3 * S ^ 2 * E ^ 2 * L := by
  obtain ⟨hk0, hk13, _, _⟩ := effKappa_bounds hε
  set ntR : ℝ := (fprasNt sizeB' : ℝ)
  set nsR : ℝ := (fprasNs n ε : ℝ)
  set kR : ℝ := effKappa ε
  have hnt0 : 0 ≤ ntR := Nat.cast_nonneg _
  have hns0 : 0 ≤ nsR := Nat.cast_nonneg _
  have h1k0 : 0 ≤ 1 + kR := by linarith only [hk0]
  have h1k : 1 + kR ≤ 2 := by linarith only [hk13]
  have harg0 : 0 ≤ 16 * (n : ℝ) * ntR * nsR * (1 + kR) * (sizeB' : ℝ) := by
    have h1 : 0 ≤ 16 * (n : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have h2 : 0 ≤ 16 * (n : ℝ) * ntR := mul_nonneg h1 hnt0
    have h3 : 0 ≤ 16 * (n : ℝ) * ntR * nsR := mul_nonneg h2 hns0
    have h4 : 0 ≤ 16 * (n : ℝ) * ntR * nsR * (1 + kR) := mul_nonneg h3 h1k0
    exact mul_nonneg h4 (Nat.cast_nonneg _)
  have hup : (fprasTheta n sizeB' ε : ℝ) ≤
      16 * (n : ℝ) * ntR * nsR * (1 + kR) * (sizeB' : ℝ) + 1 :=
    nat_max_one_ceil_le harg0
  have hN0 : 0 ≤ N := le_trans zero_le_one hN
  have hE20 : 0 ≤ E ^ 2 := sq_nonneg E
  have hprod1 : 16 * (n : ℝ) * ntR ≤ (16 * N) * (8 * L) :=
    mul_le_mul (by linarith only [hn]) hnt hnt0 (by linarith only [hN0])
  have hprod2 : nsR * (1 + kR) ≤ (25 * N * E ^ 2) * 2 :=
    mul_le_mul hns h1k h1k0 (mul_nonneg (mul_nonneg (by norm_num) hN0) hE20)
  have hA : (16 * (n : ℝ) * ntR) * (nsR * (1 + kR)) ≤
      ((16 * N) * (8 * L)) * ((25 * N * E ^ 2) * 2) :=
    mul_le_mul hprod1 hprod2 (mul_nonneg hns0 h1k0)
      (mul_nonneg (mul_nonneg (by norm_num) hN0)
        (mul_nonneg (by norm_num) (le_trans zero_le_one hL)))
  have hB : ((16 * (n : ℝ) * ntR) * (nsR * (1 + kR))) * (sizeB' : ℝ) ≤
      (((16 * N) * (8 * L)) * ((25 * N * E ^ 2) * 2)) * (18 * N * S ^ 2) :=
    mul_le_mul hA hB' (Nat.cast_nonneg _)
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hN0)
          (mul_nonneg (by norm_num) (le_trans zero_le_one hL)))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN0) hE20) (by norm_num)))
  have hC : (((16 * N) * (8 * L)) * ((25 * N * E ^ 2) * 2)) * (18 * N * S ^ 2) =
      115200 * N ^ 3 * S ^ 2 * E ^ 2 * L := by ring
  have hEq : 16 * (n : ℝ) * ntR * nsR * (1 + kR) * (sizeB' : ℝ) =
      ((16 * (n : ℝ) * ntR) * (nsR * (1 + kR))) * (sizeB' : ℝ) := by ring
  have hone : (1 : ℝ) ≤ N ^ 3 * S ^ 2 * E ^ 2 * L :=
    one_le_mul_of_one_le
      (one_le_mul_of_one_le (one_le_mul_of_one_le (one_le_pow₀ hN) (one_le_pow₀ hS))
        (one_le_pow₀ (by linarith only [hE])))
      hL
  have harg_le : 16 * (n : ℝ) * ntR * nsR * (1 + kR) * (sizeB' : ℝ) ≤
      115200 * N ^ 3 * S ^ 2 * E ^ 2 * L := by
    rw [hEq, ← hC]; exact hB
  linarith only [hup, harg_le, hone]

private theorem fprasReps_le (δ : ℝ) :
    (fprasReps δ : ℝ) ≤ 8 * (max 0 (Real.log (1 / δ)) + 1) := by
  have hceil_le : ⌈8 * Real.log (1 / δ)⌉₊ ≤ ⌈8 * max 0 (Real.log (1 / δ))⌉₊ :=
    Nat.ceil_mono (by linarith [le_max_right (0 : ℝ) (Real.log (1 / δ))])
  have hmax_le : max 1 ⌈8 * Real.log (1 / δ)⌉₊ ≤ max 1 ⌈8 * max 0 (Real.log (1 / δ))⌉₊ :=
    max_le_max le_rfl hceil_le
  have hup := nat_max_one_ceil_le (x := 8 * max 0 (Real.log (1 / δ)))
    (mul_nonneg (by norm_num) (le_max_left _ _))
  have hcast : (fprasReps δ : ℝ) ≤ ((max 1 ⌈8 * max 0 (Real.log (1 / δ))⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr hmax_le
  linarith only [hup, hcast]

private theorem base_runtime_le {N S E L D : ℝ}
    (hN : 1 ≤ N) (hS : 1 ≤ S) (hE : 3 ≤ E) (hL : 1 ≤ L) (hD : 1 ≤ D) :
    S ≤ (10 ^ 11 : ℝ) * N ^ 7 * S ^ 6 * E ^ 4 * L ^ 2 * D := by
  have hS16 : S ≤ S ^ 6 := by
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * S ^ 5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hS) (le_trans zero_le_one hS)
      _ = S ^ 6 := by ring
  have hrest : (1 : ℝ) ≤ (10 ^ 11 : ℝ) * N ^ 7 * E ^ 4 * L ^ 2 * D :=
    one_le_mul_of_one_le
      (one_le_mul_of_one_le
        (one_le_mul_of_one_le
          (one_le_mul_of_one_le (by norm_num) (one_le_pow₀ hN))
          (one_le_pow₀ (by linarith only [hE])))
        (one_le_pow₀ hL))
      hD
  calc S ≤ S ^ 6 := hS16
    _ = 1 * S ^ 6 := (one_mul _).symm
    _ ≤ ((10 ^ 11 : ℝ) * N ^ 7 * E ^ 4 * L ^ 2 * D) * S ^ 6 :=
        mul_le_mul_of_nonneg_right hrest (pow_nonneg (le_trans zero_le_one hS) 6)
    _ = (10 ^ 11 : ℝ) * N ^ 7 * S ^ 6 * E ^ 4 * L ^ 2 * D := by ring

private theorem runtime_step_bound (n sizeB sizeB' mkNat : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    (hB'one : 1 ≤ sizeB')
    (hB'size_nat : sizeB' ≤ 18 * n * (sizeB + 1) ^ 2)
    (hmk_nat : mkNat ≤ 20 * n * (sizeB + 1) ^ 2) :
    (((sizeB + 1) + mkNat +
        fprasReps δ *
          (n * fprasNt sizeB' * fprasNs n ε * (fprasTheta n sizeB' ε + 1) * (sizeB' + 1) ^ 2 +
            fprasNt sizeB' * (fprasNs n ε + fprasNt sizeB') * (sizeB' + 1)) : ℕ) : ℝ) ≤
      (10 ^ 11 : ℝ) * ((n : ℝ) + 1) ^ 7 * ((sizeB : ℝ) + 1) ^ 6 *
        (1 / ε + 3) ^ 4 *
        (Real.log (288 * ((n : ℝ) + 1) * ((sizeB : ℝ) + 1) ^ 2) + 1) ^ 2 *
        (max 0 (Real.log (1 / δ)) + 1) := by
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hS : (1 : ℝ) ≤ (sizeB : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) sizeB]
  have hE : (3 : ℝ) ≤ 1 / ε + 3 := by linarith [show (0 : ℝ) < 1 / ε by positivity]
  have hL : (1 : ℝ) ≤ Real.log (288 * ((n : ℝ) + 1) * ((sizeB : ℝ) + 1) ^ 2) + 1 := by
    have h288 : (1 : ℝ) ≤ 288 * ((n : ℝ) + 1) * ((sizeB : ℝ) + 1) ^ 2 := by
      have hNS2 : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((sizeB : ℝ) + 1) ^ 2 :=
        one_le_mul_of_one_le hN (one_le_pow₀ hS)
      linarith only [hNS2]
    linarith [Real.log_nonneg h288]
  have hD : (1 : ℝ) ≤ max 0 (Real.log (1 / δ)) + 1 := by
    linarith [le_max_left (0 : ℝ) (Real.log (1 / δ))]
  have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith only []
  have hB'size : (sizeB' : ℝ) ≤ 18 * ((n : ℝ) + 1) * ((sizeB : ℝ) + 1) ^ 2 := by
    have h1 : (sizeB' : ℝ) ≤ 18 * (n : ℝ) * ((sizeB : ℝ) + 1) ^ 2 := by
      exact_mod_cast hB'size_nat
    have h2 : 18 * (n : ℝ) * ((sizeB : ℝ) + 1) ^ 2 ≤
        18 * ((n : ℝ) + 1) * ((sizeB : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hn_le]) (sq_nonneg _)
    exact le_trans h1 h2
  have hmk_steps : (mkNat : ℝ) ≤ 20 * ((n : ℝ) + 1) * ((sizeB : ℝ) + 1) ^ 2 := by
    have h1 : (mkNat : ℝ) ≤ 20 * (n : ℝ) * ((sizeB : ℝ) + 1) ^ 2 := by
      exact_mod_cast hmk_nat
    have h2 : 20 * (n : ℝ) * ((sizeB : ℝ) + 1) ^ 2 ≤
        20 * ((n : ℝ) + 1) * ((sizeB : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hn_le]) (sq_nonneg _)
    exact le_trans h1 h2
  have hns_le := fprasNs_le n hε hN hE le_rfl le_rfl
  have hnt_le := fprasNt_le hB'one hB'size le_rfl
  have hθ_le := fprasTheta_add_one_le n sizeB' hε hN hS hE hL hn_le hB'size hns_le hnt_le
  have hm_le := fprasReps_le δ
  have hbound := runtime_arith_bound hN hS hE hL hD
    (Nat.cast_nonneg _) hn_le (Nat.cast_nonneg _) hB'size hmk_steps
    (Nat.cast_nonneg _) hns_le (Nat.cast_nonneg _) hnt_le
    (Nat.cast_nonneg _) hθ_le hm_le
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
  simpa only [mul_assoc] using hbound

/-- **Repaired Theorem 1 — Polynomial Runtime (`theorem:main_result`, `main.tex:140-146`)**:
for every `n : ℕ`, every free `B : NBDD n`, every `ε > 0`, and every `δ > 0`, the explicit step
count `approxMCnFBDDLayeredSteps` is bounded by an explicit polynomial in
`n + 1`, `B.size + 1`, `1 / ε + 1`, and `max 0 (Real.log (1 / δ)) + 1` (with explicit
logarithmic factors `(Real.log (288 * (n + 1) * (B.size + 1)²) + 1)²` in place of `log |B'|`). -/
theorem repaired_theorem1_runtime (B : NBDD n) (hfree : B.IsFree) {ε δ : ℝ}
    (hε : 0 < ε) (_hδ : 0 < δ) :
    (B.approxMCnFBDDLayeredSteps hfree ε δ : ℝ) ≤
      (10 ^ 11 : ℝ) * ((n : ℝ) + 1) ^ 7 * ((B.size : ℝ) + 1) ^ 6 *
        (1 / ε + 3) ^ 4 *
        (Real.log (288 * ((n : ℝ) + 1) * ((B.size : ℝ) + 1) ^ 2) + 1) ^ 2 *
        (max 0 (Real.log (1 / δ)) + 1) := by
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hS : (1 : ℝ) ≤ (B.size : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) B.size]
  have hE : (3 : ℝ) ≤ 1 / ε + 3 := by linarith [show (0 : ℝ) < 1 / ε by positivity]
  have hL : (1 : ℝ) ≤ Real.log (288 * ((n : ℝ) + 1) * ((B.size : ℝ) + 1) ^ 2) + 1 := by
    have h288 : (1 : ℝ) ≤ 288 * ((n : ℝ) + 1) * ((B.size : ℝ) + 1) ^ 2 := by
      have hNS2 : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((B.size : ℝ) + 1) ^ 2 :=
        one_le_mul_of_one_le hN (one_le_pow₀ hS)
      linarith only [hNS2]
    linarith [Real.log_nonneg h288]
  have hD : (1 : ℝ) ≤ max 0 (Real.log (1 / δ)) + 1 := by
    linarith [le_max_left (0 : ℝ) (Real.log (1 / δ))]
  by_cases hlive : B.isLive B.source = false
  · rw [approxMCnFBDDLayeredSteps, dite_eq_left hlive]
    simp only [Nat.cast_add, Nat.cast_one]
    exact base_runtime_le hN hS hE hL hD
  · by_cases hn : n = 0
    · rw [approxMCnFBDDLayeredSteps, dite_eq_right hlive, dite_eq_left hn]
      simp only [Nat.cast_add, Nat.cast_one]
      exact base_runtime_le hN hS hE hL hD
    · have hpos : 0 < B.modelCount := by
        have htr : B.isLive B.source = true := Bool.eq_true_of_not_eq_false hlive
        obtain ⟨α, hα⟩ := (B.isLive_eq_true_iff hfree B.source).mp htr
        exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
      rw [approxMCnFBDDLayeredSteps, dite_eq_right hlive, dite_eq_right hn]
      exact runtime_step_bound n B.size
        (B.makeComplete (Nat.pos_of_ne_zero hn) hfree hpos).size
        (B.makeCompleteSteps (Nat.pos_of_ne_zero hn) hfree hpos)
        hε
        (B.makeComplete (Nat.pos_of_ne_zero hn) hfree hpos).one_le_size
        (B.size_makeComplete_le (Nat.pos_of_ne_zero hn) hfree hpos)
        (B.makeCompleteSteps_le (Nat.pos_of_ne_zero hn) hfree hpos)

/-- **Repaired Theorem 1 (`theorem:main_result`, `main.tex:140-146`)**: combined FPRAS guarantee
for `#nFBDD` — for every `n : ℕ`, every free `B : NBDD n`, `ε > 0`, and `δ > 0`,
`approxMCnFBDDLayered` achieves both `(ε, δ)`-approximation accuracy and explicit polynomial
runtime in `n`, `|B|`, `1 / ε`, and `log(1 / δ)`. -/
theorem repaired_theorem1_fpras (B : NBDD n) (hfree : B.IsFree) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ ((B.approxMCnFBDDLayered hfree ε δ).toOuterMeasure
      {est | (1 - ε) * (B.modelCount : ℝ) ≤ est ∧ est ≤ (1 + ε) * (B.modelCount : ℝ)}).toReal ∧
    (B.approxMCnFBDDLayeredSteps hfree ε δ : ℝ) ≤
      (10 ^ 11 : ℝ) * ((n : ℝ) + 1) ^ 7 * ((B.size : ℝ) + 1) ^ 6 *
        (1 / ε + 3) ^ 4 *
        (Real.log (288 * ((n : ℝ) + 1) * ((B.size : ℝ) + 1) ^ 2) + 1) ^ 2 *
        (max 0 (Real.log (1 / δ)) + 1) :=
  ⟨B.repaired_theorem1_accuracy hfree hε hδ, B.repaired_theorem1_runtime hfree hε hδ⟩

end NBDD

/-! ### Concrete non-degenerate intended-domain joint non-vacuity witness (`x₀ ∨ x₁`) -/

/-- Underlying 9-node 2-variable non-deterministic free BDD computing `x₀ ∨ x₁` with genuine
overlapping `∨`-children at the source (`source = orNode [6, 7]` where both children accept
`(true, true)`):
`0 = sink0`, `1 = sink1`, `2 = dec x₀ 1 0`, `3 = or [2]`, `4 = dec x₀ 1 1`, `5 = or [4]`,
`6 = dec x₁ 3 3` (`x₀ = true`), `7 = dec x₁ 5 0` (`x₁ = true`), `8 = or [6, 7]` (`x₀ ∨ x₁`). -/
@[expose]
def witnessOrNBDD : NBDD 2 where
  numNodes := 9
  kind
    | ⟨0, _⟩ => .sink0
    | ⟨1, _⟩ => .sink1
    | ⟨2, _⟩ => .decision ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    | ⟨3, _⟩ => .orNode [⟨2, by decide⟩]
    | ⟨4, _⟩ => .decision ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
    | ⟨5, _⟩ => .orNode [⟨4, by decide⟩]
    | ⟨6, _⟩ => .decision ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩
    | ⟨7, _⟩ => .decision ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨0, by decide⟩
    | ⟨8, _⟩ => .orNode [⟨6, by decide⟩, ⟨7, by decide⟩]
  zeroSink := ⟨0, by decide⟩
  oneSink := ⟨1, by decide⟩
  source := ⟨8, by decide⟩
  sink0_iff := by intro q; fin_cases q <;> simp
  sink1_iff := by intro q; fin_cases q <;> simp
  isDag := by
    intro q c hc
    fin_cases q
    · cases hc
    · cases hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · decide
        · cases hc''
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · cases hc'
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · decide
        · cases hc''
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · cases hc'
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · decide
        · cases hc''
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · decide
        · cases hc''
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · decide
        · cases hc''

/-- `witnessOrNBDD` packaged as a `NormalNFBDD 2` (free, `0`-reduced, alternating, `1`-complete). -/
@[expose]
def witnessOrNormal : NormalNFBDD 2 where
  toNBDD := witnessOrNBDD
  n_pos := by decide
  isFree := by
    have hv0 : witnessOrNBDD.var ⟨0, by decide⟩ = ∅ := witnessOrNBDD.var_zeroSink
    have hv1 : witnessOrNBDD.var ⟨1, by decide⟩ = ∅ := witnessOrNBDD.var_oneSink
    have hv2 : witnessOrNBDD.var ⟨2, by decide⟩ = {⟨0, by decide⟩} := by
      have h := witnessOrNBDD.var_decision (q := ⟨2, by decide⟩) (x := ⟨0, by decide⟩)
        (q1 := ⟨1, by decide⟩) (q0 := ⟨0, by decide⟩) rfl
      rw [h, hv1, hv0]; simp
    have hv3 : witnessOrNBDD.var ⟨3, by decide⟩ = {⟨0, by decide⟩} := by
      have h := witnessOrNBDD.var_orNode (q := ⟨3, by decide⟩) (cs := [⟨2, by decide⟩]) rfl
      rw [h]; simp [hv2]
    have hv4 : witnessOrNBDD.var ⟨4, by decide⟩ = {⟨0, by decide⟩} := by
      have h := witnessOrNBDD.var_decision (q := ⟨4, by decide⟩) (x := ⟨0, by decide⟩)
        (q1 := ⟨1, by decide⟩) (q0 := ⟨1, by decide⟩) rfl
      rw [h, hv1]; simp
    have hv5 : witnessOrNBDD.var ⟨5, by decide⟩ = {⟨0, by decide⟩} := by
      have h := witnessOrNBDD.var_orNode (q := ⟨5, by decide⟩) (cs := [⟨4, by decide⟩]) rfl
      rw [h]; simp [hv4]
    intro q x q1 q0 hk
    fin_cases q <;> cases hk
    · change ⟨0, by decide⟩ ∉ witnessOrNBDD.var ⟨1, by decide⟩ ∧
        ⟨0, by decide⟩ ∉ witnessOrNBDD.var ⟨0, by decide⟩
      simp [hv1, hv0]
    · change ⟨0, by decide⟩ ∉ witnessOrNBDD.var ⟨1, by decide⟩ ∧
        ⟨0, by decide⟩ ∉ witnessOrNBDD.var ⟨1, by decide⟩
      simp [hv1]
    · change ⟨1, by decide⟩ ∉ witnessOrNBDD.var ⟨3, by decide⟩ ∧
        ⟨1, by decide⟩ ∉ witnessOrNBDD.var ⟨3, by decide⟩
      rw [hv3]; simp
    · change ⟨1, by decide⟩ ∉ witnessOrNBDD.var ⟨5, by decide⟩ ∧
        ⟨1, by decide⟩ ∉ witnessOrNBDD.var ⟨0, by decide⟩
      rw [hv5, hv0]; simp
  isZeroReduced := by
    refine ⟨?_, ?_⟩
    · intro q x q1 q0 hk
      fin_cases q <;> cases hk <;> simp [witnessOrNBDD]
    · intro q cs hk
      fin_cases q <;> cases hk
      · simp only [witnessOrNBDD, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        intro h; exact absurd (congrArg Fin.val (List.mem_singleton.mp h)) (by decide)
      · simp only [witnessOrNBDD, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        intro h; exact absurd (congrArg Fin.val (List.mem_singleton.mp h)) (by decide)
      · simp only [witnessOrNBDD, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        intro h
        rcases List.mem_cons.mp h with h6 | h7
        · exact absurd (congrArg Fin.val h6) (by decide)
        · exact absurd (congrArg Fin.val (List.mem_singleton.mp h7)) (by decide)
  isAlternating := by
    refine ⟨rfl, ?_, ?_⟩
    · intro q cs hk c hc
      fin_cases q <;> cases hk
      · rcases List.mem_cons.mp hc with rfl | hc'
        · rfl
        · cases hc'
      · rcases List.mem_cons.mp hc with rfl | hc'
        · rfl
        · cases hc'
      · rcases List.mem_cons.mp hc with rfl | hc'
        · rfl
        · rcases List.mem_cons.mp hc' with rfl | hc''
          · rfl
          · cases hc''
    · intro q x q1 q0 hk
      fin_cases q <;> cases hk <;> decide
  isOneComplete := by
    have hv0 : witnessOrNBDD.var ⟨0, by decide⟩ = ∅ := witnessOrNBDD.var_zeroSink
    have hv1 : witnessOrNBDD.var ⟨1, by decide⟩ = ∅ := witnessOrNBDD.var_oneSink
    have hv2 : witnessOrNBDD.var ⟨2, by decide⟩ = {⟨0, by decide⟩} := by
      have h := witnessOrNBDD.var_decision (q := ⟨2, by decide⟩) (x := ⟨0, by decide⟩)
        (q1 := ⟨1, by decide⟩) (q0 := ⟨0, by decide⟩) rfl
      rw [h, hv1, hv0]; simp
    have hv3 : witnessOrNBDD.var ⟨3, by decide⟩ = {⟨0, by decide⟩} := by
      have h := witnessOrNBDD.var_orNode (q := ⟨3, by decide⟩) (cs := [⟨2, by decide⟩]) rfl
      rw [h]; simp [hv2]
    have hv4 : witnessOrNBDD.var ⟨4, by decide⟩ = {⟨0, by decide⟩} := by
      have h := witnessOrNBDD.var_decision (q := ⟨4, by decide⟩) (x := ⟨0, by decide⟩)
        (q1 := ⟨1, by decide⟩) (q0 := ⟨1, by decide⟩) rfl
      rw [h, hv1]; simp
    have hv5 : witnessOrNBDD.var ⟨5, by decide⟩ = {⟨0, by decide⟩} := by
      have h := witnessOrNBDD.var_orNode (q := ⟨5, by decide⟩) (cs := [⟨4, by decide⟩]) rfl
      rw [h]; simp [hv4]
    have hv6 : witnessOrNBDD.var ⟨6, by decide⟩ = Finset.univ := by
      have h := witnessOrNBDD.var_decision (q := ⟨6, by decide⟩) (x := ⟨1, by decide⟩)
        (q1 := ⟨3, by decide⟩) (q0 := ⟨3, by decide⟩) rfl
      rw [h, hv3]; ext y; fin_cases y <;> simp
    have hv7 : witnessOrNBDD.var ⟨7, by decide⟩ = Finset.univ := by
      have h := witnessOrNBDD.var_decision (q := ⟨7, by decide⟩) (x := ⟨1, by decide⟩)
        (q1 := ⟨5, by decide⟩) (q0 := ⟨0, by decide⟩) rfl
      rw [h, hv5, hv0]; ext y; fin_cases y <;> simp
    have hv8 : witnessOrNBDD.var ⟨8, by decide⟩ = Finset.univ := by
      have h := witnessOrNBDD.var_orNode (q := ⟨8, by decide⟩)
        (cs := [⟨6, by decide⟩, ⟨7, by decide⟩]) rfl
      rw [h]; simp [hv6, hv7]
    refine ⟨hv8, ?_, ?_⟩
    · intro q x q1 q0 hk
      fin_cases q <;> cases hk
      · refine ⟨fun _ => ?_, fun h0 => absurd rfl h0⟩
        ext y; fin_cases y <;> simp [show witnessOrNBDD.var (1 : Fin 9) = ∅ from hv1, hv2]
      · constructor <;> intro _ <;>
          (ext y; fin_cases y <;> simp [show witnessOrNBDD.var (1 : Fin 9) = ∅ from hv1, hv4])
      · constructor <;> intro _ <;>
          (ext y; fin_cases y <;>
            simp [show witnessOrNBDD.var (3 : Fin 9) = {⟨0, by decide⟩} from hv3, hv6])
      · refine ⟨fun _ => ?_, fun h0 => absurd rfl h0⟩
        ext y; fin_cases y <;>
          simp [show witnessOrNBDD.var (5 : Fin 9) = {⟨0, by decide⟩} from hv5, hv7]
    · intro q cs hk c hc
      fin_cases q <;> cases hk
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hv2.trans hv3.symm
        · cases hc'
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hv4.trans hv5.symm
        · cases hc'
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hv6.trans hv8.symm
        · rcases List.mem_cons.mp hc' with rfl | hc''
          · exact hv7.trans hv8.symm
          · cases hc''

/-- `witnessOrNBDD` evaluates to `α 0 || α 1` on every assignment `α : Fin 2 → Bool`. -/
theorem witnessOrNBDD_eval (α : Fin 2 → Bool) :
    witnessOrNBDD.eval α = (α ⟨0, by decide⟩ || α ⟨1, by decide⟩) := by
  have he0 : witnessOrNBDD.evalNode ⟨0, by decide⟩ α = false := witnessOrNBDD.evalNode_zeroSink α
  have he1 : witnessOrNBDD.evalNode ⟨1, by decide⟩ α = true := witnessOrNBDD.evalNode_oneSink α
  have he2 : witnessOrNBDD.evalNode ⟨2, by decide⟩ α = α ⟨0, by decide⟩ := by
    rw [witnessOrNBDD.evalNode_decision (q := ⟨2, by decide⟩) (x := ⟨0, by decide⟩)
      (q1 := ⟨1, by decide⟩) (q0 := ⟨0, by decide⟩) rfl, he1, he0]
    cases α ⟨0, by decide⟩ <;> rfl
  have he3 : witnessOrNBDD.evalNode ⟨3, by decide⟩ α = α ⟨0, by decide⟩ := by
    rw [witnessOrNBDD.evalNode_orNode (q := ⟨3, by decide⟩) (cs := [⟨2, by decide⟩]) rfl]
    simp [he2]
  have he4 : witnessOrNBDD.evalNode ⟨4, by decide⟩ α = true := by
    rw [witnessOrNBDD.evalNode_decision (q := ⟨4, by decide⟩) (x := ⟨0, by decide⟩)
      (q1 := ⟨1, by decide⟩) (q0 := ⟨1, by decide⟩) rfl, he1]
    cases α ⟨0, by decide⟩ <;> rfl
  have he5 : witnessOrNBDD.evalNode ⟨5, by decide⟩ α = true := by
    rw [witnessOrNBDD.evalNode_orNode (q := ⟨5, by decide⟩) (cs := [⟨4, by decide⟩]) rfl]
    simp [he4]
  have he6 : witnessOrNBDD.evalNode ⟨6, by decide⟩ α = α ⟨0, by decide⟩ := by
    rw [witnessOrNBDD.evalNode_decision (q := ⟨6, by decide⟩) (x := ⟨1, by decide⟩)
      (q1 := ⟨3, by decide⟩) (q0 := ⟨3, by decide⟩) rfl, he3]
    cases α ⟨1, by decide⟩ <;> rfl
  have he7 : witnessOrNBDD.evalNode ⟨7, by decide⟩ α = α ⟨1, by decide⟩ := by
    rw [witnessOrNBDD.evalNode_decision (q := ⟨7, by decide⟩) (x := ⟨1, by decide⟩)
      (q1 := ⟨5, by decide⟩) (q0 := ⟨0, by decide⟩) rfl, he5, he0]
    cases α ⟨1, by decide⟩ <;> rfl
  change witnessOrNBDD.evalNode ⟨8, by decide⟩ α = _
  rw [witnessOrNBDD.evalNode_orNode (q := ⟨8, by decide⟩)
    (cs := [⟨6, by decide⟩, ⟨7, by decide⟩]) rfl]
  simp [he6, he7]

/-- Exact model count of `witnessOrNBDD`: `|witnessOrNBDD⁻¹(1)| = 3`. -/
theorem witnessOrNBDD_modelCount : witnessOrNBDD.modelCount = 3 := by
  rw [witnessOrNBDD.modelCount_eq_card_filter_of_eval witnessOrNBDD_eval]; decide

/-- **Joint non-vacuity witness for Repaired Theorem 1**: on the non-degenerate overlapping-`∨`
nFBDD `witnessOrNBDD` (`n = 2`, `modelCount = 3`) with concrete `ε = 1 / 2` and `δ = 1 / 4`,
`approxMCnFBDDLayered` returns an estimate in `[3 / 2, 9 / 2]` with probability at least `3 / 4`. -/
theorem witness_repaired_theorem1 :
    (3 / 4 : ℝ) ≤ ((witnessOrNBDD.approxMCnFBDDLayered witnessOrNormal.isFree (1 / 2)
      (1 / 4)).toOuterMeasure {est | (3 / 2 : ℝ) ≤ est ∧ est ≤ 9 / 2}).toReal := by
  have h := witnessOrNBDD.repaired_theorem1_accuracy witnessOrNormal.isFree
    (ε := 1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num)
  rw [witnessOrNBDD_modelCount] at h
  norm_num at h
  exact h

end Papers.arxiv_2406_16515

