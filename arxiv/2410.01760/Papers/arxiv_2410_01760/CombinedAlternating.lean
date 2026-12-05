module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01760.MainResult
public import Papers.arxiv_2410_01760.BlindOracleBounds
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Behavioral `AlternatingOracle` Strategy, Combined Marking Bound, and Non-Vacuity Witnesses

This module completes the Section 3 (`Sect:Contribution`, `main.tex:217`) online realization of
Algorithm 1 (`AlternatingOracle`) as a genuine `Cslib.DataStructure.Online.BehavioralStrategy`
for `Cslib.DataStructure.Paging.problem α k` and combines it with
`Cslib.DataStructure.Paging.markingStrategy` via Theorem 2.2 (`theorem_combining_stohastic`):

* `AlternatingOracleMem` and `alternatingOracleStrategy`: strictly online `BehavioralStrategy`
  implementing Algorithms 1–2 (`BlindOracle`, uniform-on-cache `RandomAlg` via
  `Cslib.Probability.PMF.uniformOfFinset`, and `Corrector`), with deterministic arrival-time
  tie-breaking independent of the unknown sequence length `T`.
* `alternatingOracleStrategy_expectedCost_eq`: exact identity
  `(alternatingOracleStrategy k hk ωExt).expectedCost ∅ (List.ofFn σ) =
    ENNReal.ofReal (alternatingOracleExpectedCost hk σ ω)`.
* `alternatingOracle_combined_marking` (`main.tex:217`): combining `markingStrategy` and
  `alternatingOracleStrategy` via Theorem 2.2 gives competitive ratio
  `O(min{√(η / (k · OPT)), H_k})` for all `k ≥ 1` and `γ ∈ (0, 1/4)`.
* Concrete non-degenerate joint-hypothesis non-vacuity witnesses
  (`witness_blindOracle_evictionGraph` at `k = 2, T = 6` with `OBJ_B = 6 > 3 = OPT` and non-empty
  eviction graphs, and `witness_alternatingOracle_k10` at `k = 10, T = 12` with `10 ≤ k`,
  `0 < OPT`, `0 < η`, and `0 < E[OBJ_B]`).

## Main definitions

* `Papers.arxiv_2410_01760.AlternatingOracleMem`: online controller memory for Algorithm 1.
* `Papers.arxiv_2410_01760.alternatingOracleStrategy`: online `BehavioralStrategy` for
  `AlternatingOracle`.

## Main results

* `Papers.arxiv_2410_01760.alternatingOracleStrategy_expectedCost_eq`: exact agreement between
  the behavioral online strategy expected cost and `alternatingOracleExpectedCost`.
* `Papers.arxiv_2410_01760.alternatingOracle_combined_marking`: Section 3 combined randomized
  bound `O(min{√(η / (k · OPT)), H_k})` via Theorem 2.2 and `markingStrategy`.
* `Papers.arxiv_2410_01760.witness_blindOracle_evictionGraph`,
  `Papers.arxiv_2410_01760.witness_alternatingOracle_k10`: concrete non-degenerate joint
  non-vacuity witnesses.
-/

open Cslib.DataStructure.Online Cslib.DataStructure.Paging Cslib.Probability.PMF
open scoped ENNReal

public section

namespace Papers.arxiv_2410_01760

/-! ### Accumulator shift and nonnegativity of `alternatingOracleWeightExpFrom` -/

section WeightExpHelpers

variable {α : Type*} [DecidableEq α] {k T : ℕ}

/-- Shifting the accumulator `acc` by `c` shifts `alternatingOracleWeightExpFrom` by `c`. -/
theorem alternatingOracleWeightExpFrom_add_acc (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (wCold wBO wRA wCorr : ℝ) :
    ∀ (rem m : ℕ) (hrem : m + rem = T) (idxSet : Finset (Fin T)) (hcard : idxSet.card ≤ k)
      (lastMode : α → Option EvictMode) (acc c : ℝ),
      alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem m hrem idxSet hcard
          lastMode (acc + c) =
        c + alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem m hrem idxSet hcard
          lastMode acc
  | 0, _, _, _, _, _, acc, c => by
    rw [alternatingOracleWeightExpFrom_zero, alternatingOracleWeightExpFrom_zero]; ring
  | rem + 1, m, hrem, idxSet, hcard, lastMode, acc, c => by
    classical
    rw [alternatingOracleWeightExpFrom_succ, alternatingOracleWeightExpFrom_succ]
    dsimp only
    by_cases hhit : ∃ j ∈ idxSet, σ j = σ ⟨m, by omega⟩
    · simp only [hhit, ↓reduceDIte]
      exact alternatingOracleWeightExpFrom_add_acc hk σ ω wCold wBO wRA wCorr rem (m + 1)
        (by omega) _ _ lastMode acc c
    · simp only [hhit, ↓reduceDIte]
      by_cases hlt : idxSet.card < k
      · simp only [hlt, ↓reduceDIte]
        rw [show acc + c + wCold = (acc + wCold) + c by ring]
        exact alternatingOracleWeightExpFrom_add_acc hk σ ω wCold wBO wRA wCorr rem (m + 1)
          (by omega) _ _ lastMode (acc + wCold) c
      · simp only [hlt, ↓reduceDIte]
        cases hmode : EvictMode.ofLast (lastMode (σ ⟨m, by omega⟩)) with
        | blindOracle =>
          dsimp only
          rw [show acc + c + wBO = (acc + wBO) + c by ring]
          exact alternatingOracleWeightExpFrom_add_acc hk σ ω wCold wBO wRA wCorr rem (m + 1)
            (by omega) _ _ _ (acc + wBO) c
        | corrector =>
          dsimp only
          rw [show acc + c + wCorr = (acc + wCorr) + c by ring]
          exact alternatingOracleWeightExpFrom_add_acc hk σ ω wCold wBO wRA wCorr rem (m + 1)
            (by omega) _ _ _ (acc + wCorr) c
        | randomAlg =>
          dsimp only
          have hcard_pos : (0 : ℝ) < (idxSet.card : ℝ) := by
            exact_mod_cast (show 0 < idxSet.card by omega)
          have hcard_er : ∀ j : {x // x ∈ idxSet},
              (insert (⟨m, by omega⟩ : Fin T) (idxSet.erase j.1)).card ≤ k := fun j ↦ by
            have h1 := Finset.card_insert_le (⟨m, by omega⟩ : Fin T) (idxSet.erase j.1)
            have h2 := Finset.card_erase_add_one j.2
            omega
          have hsum :
              ∑ j ∈ idxSet.attach,
                alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
                  (insert ⟨m, by omega⟩ (idxSet.erase j.1)) (hcard_er j)
                  (Function.update lastMode (σ j.1) (some .randomAlg)) (acc + c + wRA) =
              (idxSet.card : ℝ) * c +
                ∑ j ∈ idxSet.attach,
                  alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
                    (insert ⟨m, by omega⟩ (idxSet.erase j.1)) (hcard_er j)
                    (Function.update lastMode (σ j.1) (some .randomAlg)) (acc + wRA) := by
            trans ∑ j ∈ idxSet.attach, (c +
              alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
                (insert ⟨m, by omega⟩ (idxSet.erase j.1)) (hcard_er j)
                (Function.update lastMode (σ j.1) (some .randomAlg)) (acc + wRA))
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [show acc + c + wRA = (acc + wRA) + c by ring]
              exact alternatingOracleWeightExpFrom_add_acc hk σ ω wCold wBO wRA wCorr rem (m + 1)
                (by omega) _ _ _ (acc + wRA) c
            · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          rw [hsum, mul_add]
          have hne : (idxSet.card : ℝ) ≠ 0 := hcard_pos.ne'
          field_simp [hne]

/-- Nonnegativity of `alternatingOracleWeightExpFrom` for nonnegative weights and accumulator. -/
theorem alternatingOracleWeightExpFrom_nonneg (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    {wCold wBO wRA wCorr : ℝ} (hw1 : 0 ≤ wCold) (hw2 : 0 ≤ wBO) (hw3 : 0 ≤ wRA)
    (hw4 : 0 ≤ wCorr) :
    ∀ (rem m : ℕ) (hrem : m + rem = T) (idxSet : Finset (Fin T)) (hcard : idxSet.card ≤ k)
      (lastMode : α → Option EvictMode) {acc : ℝ} (_ : 0 ≤ acc),
      0 ≤ alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem m hrem idxSet hcard
        lastMode acc
  | 0, _, _, _, _, _, _, hacc => hacc
  | rem + 1, m, hrem, idxSet, hcard, lastMode, acc, hacc => by
    classical
    rw [alternatingOracleWeightExpFrom_succ]
    dsimp only
    by_cases hhit : ∃ j ∈ idxSet, σ j = σ ⟨m, by omega⟩
    · simp only [hhit, ↓reduceDIte]
      exact alternatingOracleWeightExpFrom_nonneg hk σ ω hw1 hw2 hw3 hw4 rem (m + 1) (by omega)
        _ _ lastMode hacc
    · simp only [hhit, ↓reduceDIte]
      by_cases hlt : idxSet.card < k
      · simp only [hlt, ↓reduceDIte]
        exact alternatingOracleWeightExpFrom_nonneg hk σ ω hw1 hw2 hw3 hw4 rem (m + 1) (by omega)
          _ _ lastMode (add_nonneg hacc hw1)
      · simp only [hlt, ↓reduceDIte]
        cases EvictMode.ofLast (lastMode (σ ⟨m, by omega⟩)) with
        | blindOracle =>
          dsimp only
          exact alternatingOracleWeightExpFrom_nonneg hk σ ω hw1 hw2 hw3 hw4 rem (m + 1) (by omega)
            _ _ _ (add_nonneg hacc hw2)
        | corrector =>
          dsimp only
          exact alternatingOracleWeightExpFrom_nonneg hk σ ω hw1 hw2 hw3 hw4 rem (m + 1) (by omega)
            _ _ _ (add_nonneg hacc hw4)
        | randomAlg =>
          dsimp only
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
          exact alternatingOracleWeightExpFrom_nonneg hk σ ω hw1 hw2 hw3 hw4 rem (m + 1) (by omega)
            _ _ _ (add_nonneg hacc hw3)

end WeightExpHelpers

/-! ### Online `BehavioralStrategy` for `AlternatingOracle` (Algorithms 1 & 2) -/

section OnlineBehavioral

variable {α : Type} [DecidableEq α]

/-- Controller memory for an online `BehavioralStrategy` realization of `AlternatingOracle`
(Algorithm 1) receiving step-indexed predictions `ω : ℕ → ℝ`. -/
structure AlternatingOracleMem (α : Type) where
  /-- Current cache contents. -/
  cache : Finset α
  /-- Latest arrival step recorded for each page currently in `cache`. -/
  lastSeen : α → ℕ
  /-- Last eviction mode recorded for each previously evicted page. -/
  lastMode : α → Option EvictMode
  /-- Current request step counter. -/
  step : ℕ

/-- Deterministic online `BlindOracle` choice on a nonempty cache `C`, maximizing `ω (lastSeen q)`
and breaking ties by smallest `lastSeen q`. -/
private noncomputable def cacheBlindOracleChoice (ω : ℕ → ℝ) (lastSeen : α → ℕ)
    (C : Finset α) (hne : C.Nonempty) : α := by
  classical
  let M := C.filter fun q ↦ ∀ r ∈ C, ω (lastSeen r) ≤ ω (lastSeen q)
  have hM : M.Nonempty := by
    obtain ⟨q, hq, hmax⟩ := C.exists_max_image (fun q ↦ ω (lastSeen q)) hne
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hmax⟩⟩
  let tMin := (M.image lastSeen).min' (hM.image lastSeen)
  exact Classical.choose (Finset.mem_image.mp (Finset.min'_mem (M.image lastSeen)
    (hM.image lastSeen)))

omit [DecidableEq α] in
private theorem cacheBlindOracleChoice_spec (ω : ℕ → ℝ) (lastSeen : α → ℕ)
    (C : Finset α) (hne : C.Nonempty) :
    let ev := cacheBlindOracleChoice ω lastSeen C hne
    ev ∈ C ∧ (∀ r ∈ C, ω (lastSeen r) ≤ ω (lastSeen ev)) ∧
      ∀ r ∈ C, (∀ s ∈ C, ω (lastSeen s) ≤ ω (lastSeen r)) → lastSeen ev ≤ lastSeen r := by
  classical
  let M := C.filter fun q ↦ ∀ r ∈ C, ω (lastSeen r) ≤ ω (lastSeen q)
  have hM : M.Nonempty := by
    obtain ⟨q, hq, hmax⟩ := C.exists_max_image (fun q ↦ ω (lastSeen q)) hne
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hmax⟩⟩
  have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem (M.image lastSeen)
    (hM.image lastSeen)))
  have hev_M : cacheBlindOracleChoice ω lastSeen C hne ∈ M := hspec.1
  have hev_ls : lastSeen (cacheBlindOracleChoice ω lastSeen C hne) =
      (M.image lastSeen).min' (hM.image lastSeen) := hspec.2
  have hM_mem := Finset.mem_filter.mp hev_M
  refine ⟨hM_mem.1, hM_mem.2, fun r hr hmax ↦ ?_⟩
  rw [hev_ls]
  exact Finset.min'_le (M.image lastSeen) (lastSeen r)
    (Finset.mem_image_of_mem lastSeen (Finset.mem_filter.mpr ⟨hr, hmax⟩))

/-- Deterministic online `Corrector` choice (Algorithm 2) on a nonempty cache `C`: among cached
pages with expired prediction `ω (lastSeen q) < step`, minimizes `ω (lastSeen q)` breaking ties by
smallest `lastSeen q`; falls back to `cacheBlindOracleChoice` if no prediction is expired. -/
private noncomputable def cacheCorrectorChoice (ω : ℕ → ℝ) (lastSeen : α → ℕ) (step : ℕ)
    (C : Finset α) (hne : C.Nonempty) : α := by
  classical
  let W := C.filter fun q ↦ ω (lastSeen q) < (step : ℝ)
  exact if hW : W.Nonempty then
    let M := W.filter fun q ↦ ∀ r ∈ W, ω (lastSeen q) ≤ ω (lastSeen r)
    have hM : M.Nonempty := by
      obtain ⟨q, hq, hmin⟩ := W.exists_min_image (fun q ↦ ω (lastSeen q)) hW
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hmin⟩⟩
    Classical.choose (Finset.mem_image.mp (Finset.min'_mem (M.image lastSeen)
      (hM.image lastSeen)))
  else cacheBlindOracleChoice ω lastSeen C hne

omit [DecidableEq α] in
private theorem cacheCorrectorChoice_mem (ω : ℕ → ℝ) (lastSeen : α → ℕ) (step : ℕ)
    (C : Finset α) (hne : C.Nonempty) :
    cacheCorrectorChoice ω lastSeen step C hne ∈ C := by
  classical
  unfold cacheCorrectorChoice
  dsimp only
  split_ifs with hW
  · let W := C.filter fun q ↦ ω (lastSeen q) < (step : ℝ)
    let M := W.filter fun q ↦ ∀ r ∈ W, ω (lastSeen q) ≤ ω (lastSeen r)
    have hM : M.Nonempty := by
      obtain ⟨q, hq, hmin⟩ := W.exists_min_image (fun q ↦ ω (lastSeen q)) hW
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hmin⟩⟩
    have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem (M.image lastSeen)
      (hM.image lastSeen)))).1
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
  · exact (cacheBlindOracleChoice_spec ω lastSeen C hne).1

private theorem cacheBlindOracleChoice_eq {T : ℕ} {σ : Fin T → α} {ω : Fin T → ℝ}
    {ωExt : ℕ → ℝ} (hω : ∀ i : Fin T, ωExt i.val = ω i)
    {idxSet : Finset (Fin T)} {C : Finset α} {lastSeen : α → ℕ}
    (hC : idxSet.image σ = C) (hls : ∀ i ∈ idxSet, lastSeen (σ i) = i.val)
    (hneC : C.Nonempty) (hneI : idxSet.Nonempty) :
    cacheBlindOracleChoice ωExt lastSeen C hneC = σ (blindOracleChoice ω idxSet hneI) := by
  have hspec := cacheBlindOracleChoice_spec ωExt lastSeen C hneC
  dsimp only at hspec
  obtain ⟨hev_C, hev_max, hev_min⟩ := hspec
  have hev_img : cacheBlindOracleChoice ωExt lastSeen C hneC ∈ idxSet.image σ := hC.symm ▸ hev_C
  obtain ⟨j, hj, hσj⟩ := Finset.mem_image.mp hev_img
  set j₀ := blindOracleChoice ω idxSet hneI
  have hj₀ : j₀ ∈ idxSet := blindOracleChoice_mem ω idxSet hneI
  have hle1 : j₀ ≤ j := by
    refine blindOracleChoice_le_of_max ω idxSet hneI hj fun a ha ↦ ?_
    have h1 := hev_max (σ a) (hC ▸ Finset.mem_image_of_mem σ ha)
    rw [hls a ha, ← hσj, hls j hj, hω a, hω j] at h1
    exact h1
  have hle2 : j ≤ j₀ := by
    have h1 : lastSeen (cacheBlindOracleChoice ωExt lastSeen C hneC) ≤ lastSeen (σ j₀) := by
      refine hev_min (σ j₀) (hC ▸ Finset.mem_image_of_mem σ hj₀) fun s hs ↦ ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hC.symm ▸ hs)
      rw [hls a ha, hls j₀ hj₀, hω a, hω j₀]
      exact le_blindOracleChoice ω idxSet hneI ha
    rw [← hσj, hls j hj, hls j₀ hj₀] at h1
    exact Fin.le_iff_val_le_val.mpr h1
  rw [← hσj, le_antisymm hle2 hle1]

private theorem cacheCorrectorChoice_eq {T : ℕ} {σ : Fin T → α} {ω : Fin T → ℝ}
    {ωExt : ℕ → ℝ} (hω : ∀ i : Fin T, ωExt i.val = ω i) {t : Fin T}
    {idxSet : Finset (Fin T)} {C : Finset α} {lastSeen : α → ℕ}
    (hC : idxSet.image σ = C) (hls : ∀ i ∈ idxSet, lastSeen (σ i) = i.val)
    (hneC : C.Nonempty) (hneI : idxSet.Nonempty) :
    cacheCorrectorChoice ωExt lastSeen t.val C hneC = σ (correctorChoice ω t idxSet hneI) := by
  classical
  by_cases hex : ∃ a ∈ idxSet, ω a < (t.val : ℝ)
  · let W := C.filter fun q ↦ ωExt (lastSeen q) < (t.val : ℝ)
    have hW : W.Nonempty := by
      obtain ⟨a, ha, hlt⟩ := hex
      refine ⟨σ a, Finset.mem_filter.mpr ⟨hC ▸ Finset.mem_image_of_mem σ ha, ?_⟩⟩
      rwa [hls a ha, hω a]
    let M := W.filter fun q ↦ ∀ r ∈ W, ωExt (lastSeen q) ≤ ωExt (lastSeen r)
    have hM : M.Nonempty := by
      obtain ⟨q, hq, hmin⟩ := W.exists_min_image (fun q ↦ ωExt (lastSeen q)) hW
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hmin⟩⟩
    have hev_eq : cacheCorrectorChoice ωExt lastSeen t.val C hneC =
        Classical.choose (Finset.mem_image.mp (Finset.min'_mem (M.image lastSeen)
          (hM.image lastSeen))) := by
      unfold cacheCorrectorChoice; dsimp only; simp only [W, hW, ↓reduceDIte]
    have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem (M.image lastSeen)
      (hM.image lastSeen)))
    set ev := cacheCorrectorChoice ωExt lastSeen t.val C hneC
    have hev_M : ev ∈ M := hev_eq ▸ hspec.1
    have hev_ls : lastSeen ev = (M.image lastSeen).min' (hM.image lastSeen) := hev_eq ▸ hspec.2
    have hev_W : ev ∈ W := (Finset.mem_filter.mp hev_M).1
    have hev_min : ∀ r ∈ W, ωExt (lastSeen ev) ≤ ωExt (lastSeen r) :=
      (Finset.mem_filter.mp hev_M).2
    have hev_C : ev ∈ C := (Finset.mem_filter.mp hev_W).1
    have hev_lt : ωExt (lastSeen ev) < (t.val : ℝ) := (Finset.mem_filter.mp hev_W).2
    obtain ⟨j, hj, hσj⟩ := Finset.mem_image.mp (hC.symm ▸ hev_C)
    set j₀ := correctorChoice ω t idxSet hneI
    have hj₀ : j₀ ∈ idxSet := correctorChoice_mem ω t idxSet hneI
    have hj_lt : ω j < (t.val : ℝ) := by rwa [← hσj, hls j hj, hω j] at hev_lt
    have hle1 : j₀ ≤ j := by
      refine correctorChoice_le_of_min ω t idxSet hneI hj hj_lt fun a ha hlt_a ↦ ?_
      have haW : σ a ∈ W := by
        refine Finset.mem_filter.mpr ⟨hC ▸ Finset.mem_image_of_mem σ ha, ?_⟩
        rwa [hls a ha, hω a]
      have h1 := hev_min (σ a) haW
      rw [← hσj, hls j hj, hls a ha, hω j, hω a] at h1
      exact h1
    have hle2 : j ≤ j₀ := by
      have hj₀_W : σ j₀ ∈ W := by
        refine Finset.mem_filter.mpr ⟨hC ▸ Finset.mem_image_of_mem σ hj₀, ?_⟩
        rw [hls j₀ hj₀, hω j₀]
        exact correctorChoice_lt_of_exists ω t idxSet hneI hex
      have hj₀_M : σ j₀ ∈ M := by
        refine Finset.mem_filter.mpr ⟨hj₀_W, fun r hr ↦ ?_⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hC.symm ▸ (Finset.mem_filter.mp hr).1)
        have hlt_a : ω a < (t.val : ℝ) := by
          have h1 := (Finset.mem_filter.mp hr).2; rwa [hls a ha, hω a] at h1
        rw [hls j₀ hj₀, hls a ha, hω j₀, hω a]
        exact correctorChoice_le_of_lt ω t idxSet hneI ha hlt_a
      have h1 : lastSeen ev ≤ lastSeen (σ j₀) := by
        rw [hev_ls]
        exact Finset.min'_le (M.image lastSeen) (lastSeen (σ j₀))
          (Finset.mem_image_of_mem lastSeen hj₀_M)
      rw [← hσj, hls j hj, hls j₀ hj₀] at h1
      exact Fin.le_iff_val_le_val.mpr h1
    rw [← hσj, le_antisymm hle2 hle1]
  · let W := C.filter fun q ↦ ωExt (lastSeen q) < (t.val : ℝ)
    have hW : ¬W.Nonempty := by
      rintro ⟨q, hq⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hC.symm ▸ (Finset.mem_filter.mp hq).1)
      have hlt : ω a < (t.val : ℝ) := by
        have h1 := (Finset.mem_filter.mp hq).2; rwa [hls a ha, hω a] at h1
      exact hex ⟨a, ha, hlt⟩
    rw [correctorChoice_eq_blindOracle_of_not_exists ω t idxSet hneI hex]
    unfold cacheCorrectorChoice; dsimp only; simp only [W, hW, ↓reduceDIte]
    exact cacheBlindOracleChoice_eq hω hC hls hneC hneI

/-- Single-step randomized transition of Algorithm 1 (`AlternatingOracle`). -/
private noncomputable def alternatingOracleStep (k : ℕ) (hk : 0 < k) (ω : ℕ → ℝ)
    (m : AlternatingOracleMem α) (p : α) : PMF (AlternatingOracleMem α) :=
  let ls' := Function.update m.lastSeen p m.step
  if p ∈ m.cache then
    PMF.pure ⟨m.cache, ls', m.lastMode, m.step + 1⟩
  else if hlt : m.cache.card < k then
    PMF.pure ⟨insert p m.cache, ls', m.lastMode, m.step + 1⟩
  else
    let hne : m.cache.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk (Nat.le_of_not_lt hlt))
    match EvictMode.ofLast (m.lastMode p) with
    | .blindOracle =>
      let ev := cacheBlindOracleChoice ω m.lastSeen m.cache hne
      PMF.pure ⟨insert p (m.cache.erase ev), ls',
        Function.update m.lastMode ev (some .blindOracle), m.step + 1⟩
    | .corrector =>
      let ev := cacheCorrectorChoice ω m.lastSeen m.step m.cache hne
      PMF.pure ⟨insert p (m.cache.erase ev), ls',
        Function.update m.lastMode ev (some .corrector), m.step + 1⟩
    | .randomAlg =>
      (uniformOfFinset m.cache hne).map fun ev ↦
        ⟨insert p (m.cache.erase ev), ls',
          Function.update m.lastMode ev (some .randomAlg), m.step + 1⟩

/-- **Algorithm 1 (`AlternatingOracle`, `main.tex:274–308`)** as a strictly online
`Cslib.DataStructure.Online.BehavioralStrategy` for `Cslib.DataStructure.Paging.problem α k`,
receiving step-indexed predictions `ω : ℕ → ℝ` and using `Cslib.Probability.PMF.uniformOfFinset`
for `RandomAlg` evictions. -/
noncomputable def alternatingOracleStrategy (k : ℕ) (hk : 0 < k) (ω : ℕ → ℝ) :
    BehavioralStrategy (problem α k) where
  Mem := AlternatingOracleMem α
  ValidMem m := m.cache.card ≤ k
  project m := m.cache
  init s₀ := ⟨s₀, fun _ ↦ 0, fun _ ↦ none, 0⟩
  step := alternatingOracleStep k hk ω
  valid_init {s₀} hs₀ := ⟨hs₀, rfl⟩
  valid_step {m} p hm m' hm' := by
    dsimp only [alternatingOracleStep] at hm' ⊢
    by_cases hp : p ∈ m.cache
    · simp only [hp, ↓reduceIte, PMF.mem_support_pure_iff] at hm'
      subst hm'
      exact ⟨hm, validStep_hit hm hp⟩
    · simp only [hp, ↓reduceIte] at hm'
      by_cases hlt : m.cache.card < k
      · simp only [hlt, ↓reduceDIte, PMF.mem_support_pure_iff] at hm'
        subst hm'
        have hst := validStep_insert hlt hp
        exact ⟨hst.2.1, hst⟩
      · simp only [hlt, ↓reduceDIte] at hm'
        cases hmode : EvictMode.ofLast (m.lastMode p) with
        | blindOracle =>
          simp only [hmode, PMF.mem_support_pure_iff] at hm'
          subst hm'
          have hne : m.cache.Nonempty := Finset.card_pos.mp (by omega)
          have hev := (cacheBlindOracleChoice_spec ω m.lastSeen m.cache hne).1
          have hst := validStep_replace hm hp hev
          exact ⟨hst.2.1, hst⟩
        | corrector =>
          simp only [hmode, PMF.mem_support_pure_iff] at hm'
          subst hm'
          have hne : m.cache.Nonempty := Finset.card_pos.mp (by omega)
          have hev := cacheCorrectorChoice_mem ω m.lastSeen m.step m.cache hne
          have hst := validStep_replace hm hp hev
          exact ⟨hst.2.1, hst⟩
        | randomAlg =>
          simp only [hmode, PMF.mem_support_map_iff, mem_support_uniformOfFinset_iff] at hm'
          obtain ⟨ev, hev, rfl⟩ := hm'
          have hst := validStep_replace hm hp hev
          exact ⟨hst.2.1, hst⟩

private theorem image_erase_of_injOn {T : ℕ} {σ : Fin T → α} {I : Finset (Fin T)}
    (hinj : Set.InjOn σ (I : Set (Fin T))) {j : Fin T} (hj : j ∈ I) :
    (I.erase j).image σ = (I.image σ).erase (σ j) := by
  ext q
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨i, ⟨hne, hi⟩, rfl⟩
    exact ⟨fun h ↦ hne (hinj hi hj h), i, hi, rfl⟩
  · rintro ⟨hne, i, hi, rfl⟩
    exact ⟨i, ⟨fun h ↦ hne (congrArg σ h), hi⟩, rfl⟩

private theorem tsum_pmf_pure_mul {β : Type*} (a : β) (g : β → ℝ≥0∞) :
    (∑' x, PMF.pure a x * g x) = g a := by
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [PMF.pure_apply, hx]

/-- Exact equivalence between `alternatingOracleStrategy.expectedCostFrom` and
`ENNReal.ofReal (alternatingOracleWeightExpFrom ... 1 1 1 1 ...)`. -/
private theorem alternatingOracleStrategy_expectedCostFrom_eq {k T : ℕ} (hk : 0 < k)
    (σ : Fin T → α) (ω : Fin T → ℝ) :
    let ωExt : ℕ → ℝ := fun t ↦ if h : t < T then ω ⟨t, h⟩ else 0
    let S := alternatingOracleStrategy (α := α) k hk ωExt
    ∀ (rem m : ℕ) (hrem : m + rem = T) (idxSet : Finset (Fin T)) (hcard : idxSet.card ≤ k)
      (mem : AlternatingOracleMem α),
      mem.cache = idxSet.image σ →
      mem.step = m →
      Set.InjOn σ (idxSet : Set (Fin T)) →
      (∀ i ∈ idxSet, i.val < m ∧ mem.lastSeen (σ i) = i.val) →
      S.expectedCostFrom mem
          (List.ofFn fun i : Fin rem ↦ σ ⟨m + i.val, by omega⟩) =
        ENNReal.ofReal (alternatingOracleWeightExpFrom hk σ ω 1 1 1 1 rem m hrem idxSet hcard
          mem.lastMode 0) := by
  classical
  intro ωExt S rem
  have hω : ∀ i : Fin T, ωExt i.val = ω i := fun i ↦ by simp [ωExt, i.isLt]
  induction rem with
  | zero =>
    intro m hrem idxSet hcard mem _ _ _ _
    have h0 : S.expectedCostFrom mem [] = 0 := rfl
    simpa [alternatingOracleWeightExpFrom_zero] using h0
  | succ rem ih =>
    intro m hrem idxSet hcard mem hcache hstep hinj hls
    let t : Fin T := ⟨m, by omega⟩
    have hlist : (List.ofFn fun i : Fin (rem + 1) ↦ σ ⟨m + i.val, by omega⟩) =
        σ t :: List.ofFn fun i : Fin rem ↦ σ ⟨(m + 1) + i.val, by omega⟩ := by
      refine List.ext_getElem (by simp) fun n h1 h2 ↦ ?_
      cases n with
      | zero => simp [t]
      | succ n =>
        simp only [List.getElem_ofFn, List.getElem_cons_succ]
        congr 1; ext; dsimp; omega
    rw [hlist]
    change ∑' m' : AlternatingOracleMem α, alternatingOracleStep k hk ωExt mem (σ t) m' *
        ((stepCost mem.cache (σ t) m'.cache : ℝ≥0∞) +
          S.expectedCostFrom m' (List.ofFn fun i : Fin rem ↦ σ ⟨(m + 1) + i.val, by omega⟩)) = _
    have hcard_cache : mem.cache.card = idxSet.card := by
      rw [hcache, Finset.card_image_of_injOn hinj]
    have hmem_iff : σ t ∈ mem.cache ↔ ∃ j ∈ idxSet, σ j = σ t := by
      rw [hcache, Finset.mem_image]
    by_cases hhit : ∃ j ∈ idxSet, σ j = σ t
    · have hp : σ t ∈ mem.cache := hmem_iff.mpr hhit
      let j := Classical.choose hhit
      have hj_spec := Classical.choose_spec hhit
      have hj : j ∈ idxSet := hj_spec.1
      have hσj : σ j = σ t := hj_spec.2
      let idx' := insert t (idxSet.erase j)
      have hcard' : idx'.card ≤ k := by
        dsimp only [idx']
        have h1 := Finset.card_insert_le t (idxSet.erase j)
        have h2 := Finset.card_erase_add_one hj
        omega
      let mem' : AlternatingOracleMem α :=
        ⟨mem.cache, Function.update mem.lastSeen (σ t) mem.step, mem.lastMode, mem.step + 1⟩
      have hSstep : alternatingOracleStep k hk ωExt mem (σ t) = PMF.pure mem' := by
        unfold alternatingOracleStep
        simp only [hp, ↓reduceIte, mem']
      rw [hSstep, tsum_pmf_pure_mul, stepCost_of_mem hp, Nat.cast_zero, zero_add]
      have hcache' : mem'.cache = idx'.image σ := by
        dsimp only [mem', idx']
        rw [Finset.image_insert, image_erase_of_injOn hinj hj, ← hcache, hσj,
          Finset.insert_erase hp]
      have hinj' : Set.InjOn σ (idx' : Set (Fin T)) := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · rfl
        · exact absurd (hinj (Finset.mem_of_mem_erase hy') hj (hxy.symm.trans hσj.symm))
            (Finset.ne_of_mem_erase hy')
        · exact absurd (hinj (Finset.mem_of_mem_erase hx') hj (hxy.trans hσj.symm))
            (Finset.ne_of_mem_erase hx')
        · exact hinj (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy
      have hls' : ∀ i ∈ idx', i.val < m + 1 ∧ mem'.lastSeen (σ i) = i.val := by
        intro i hi
        dsimp only [mem']
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact ⟨by simp [t], by simp [t, hstep]⟩
        · have hi_m := Finset.mem_of_mem_erase hi'
          have hne_j := Finset.ne_of_mem_erase hi'
          have hne_σ : σ i ≠ σ t := fun h ↦ hne_j (hinj hi_m hj (h.trans hσj.symm))
          have hprev := hls i hi_m
          exact ⟨by omega, by rw [Function.update_of_ne hne_σ]; exact hprev.2⟩
      have hih := ih (m + 1) (by omega) idx' hcard' mem' hcache' (by simp [mem', hstep]) hinj' hls'
      rw [hih]
      congr 1
      have hhit' : ∃ j ∈ idxSet, σ j = σ ⟨m, by omega⟩ := hhit
      conv_rhs => rw [alternatingOracleWeightExpFrom_succ]; dsimp only
      simp only [hhit', ↓reduceDIte]
      rfl
    · have hp : σ t ∉ mem.cache := fun h ↦ hhit (hmem_iff.mp h)
      by_cases hlt : idxSet.card < k
      · have hlt_c : mem.cache.card < k := hcard_cache ▸ hlt
        let idx' := insert t idxSet
        have hcard' : idx'.card ≤ k := by
          dsimp only [idx']
          have h1 := Finset.card_insert_le t idxSet; omega
        let mem' : AlternatingOracleMem α :=
          ⟨insert (σ t) mem.cache, Function.update mem.lastSeen (σ t) mem.step,
            mem.lastMode, mem.step + 1⟩
        have hSstep : alternatingOracleStep k hk ωExt mem (σ t) = PMF.pure mem' := by
          unfold alternatingOracleStep
          simp only [hp, ↓reduceIte, hlt_c, ↓reduceDIte, mem']
        rw [hSstep, tsum_pmf_pure_mul, stepCost_of_notMem hp, Nat.cast_one]
        have hcache' : mem'.cache = idx'.image σ := by
          dsimp only [mem', idx']; rw [Finset.image_insert, hcache]
        have hinj' : Set.InjOn σ (idx' : Set (Fin T)) := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · rfl
          · exact absurd ⟨y, hy', hxy.symm⟩ hhit
          · exact absurd ⟨x, hx', hxy⟩ hhit
          · exact hinj hx' hy' hxy
        have hls' : ∀ i ∈ idx', i.val < m + 1 ∧ mem'.lastSeen (σ i) = i.val := by
          intro i hi
          dsimp only [mem']
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact ⟨by simp [t], by simp [t, hstep]⟩
          · have hne_σ : σ i ≠ σ t := fun h ↦ hhit ⟨i, hi', h⟩
            have hprev := hls i hi'
            exact ⟨by omega, by rw [Function.update_of_ne hne_σ]; exact hprev.2⟩
        have hih := ih (m + 1) (by omega) idx' hcard' mem' hcache' (by simp [mem', hstep])
          hinj' hls'
        rw [hih, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (alternatingOracleWeightExpFrom_nonneg hk σ ω zero_le_one zero_le_one zero_le_one
            zero_le_one rem (m + 1) (by omega) idx' hcard' mem'.lastMode le_rfl)]
        congr 1
        have hhit' : ¬∃ j ∈ idxSet, σ j = σ ⟨m, by omega⟩ := hhit
        conv_rhs => rw [alternatingOracleWeightExpFrom_succ]; dsimp only
        simp only [hhit', hlt, ↓reduceDIte]
        have hshift := alternatingOracleWeightExpFrom_add_acc hk σ ω 1 1 1 1 rem (m + 1)
          (by omega) idx' hcard' mem.lastMode 0 1
        exact hshift.symm
      · have hnlt_c : ¬mem.cache.card < k := by omega
        have hneI : idxSet.Nonempty := Finset.card_pos.mp (by omega)
        have hneC : mem.cache.Nonempty := Finset.card_pos.mp (by omega)
        have hls_eq : ∀ i ∈ idxSet, mem.lastSeen (σ i) = i.val := fun i hi ↦ (hls i hi).2
        have hstep_ev : ∀ (j : Fin T) (hj : j ∈ idxSet) (mode : EvictMode),
            let idx' := insert t (idxSet.erase j)
            let hcard' : idx'.card ≤ k := by
              dsimp only [idx']
              have h1 := Finset.card_insert_le t (idxSet.erase j)
              have h2 := Finset.card_erase_add_one hj; omega
            let mem' : AlternatingOracleMem α :=
              ⟨insert (σ t) (mem.cache.erase (σ j)),
                Function.update mem.lastSeen (σ t) mem.step,
                Function.update mem.lastMode (σ j) (some mode), mem.step + 1⟩
            (1 : ℝ≥0∞) + S.expectedCostFrom mem'
                (List.ofFn fun i : Fin rem ↦ σ ⟨(m + 1) + i.val, by omega⟩) =
              ENNReal.ofReal (alternatingOracleWeightExpFrom hk σ ω 1 1 1 1 rem (m + 1)
                (by omega) idx' hcard' (Function.update mem.lastMode (σ j) (some mode))
                (0 + 1)) := by
          intro j hj mode idx' hcard' mem'
          have hcache' : mem'.cache = idx'.image σ := by
            dsimp only [mem', idx']
            rw [Finset.image_insert, image_erase_of_injOn hinj hj, hcache]
          have hinj' : Set.InjOn σ (idx' : Set (Fin T)) := by
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · rfl
            · exact absurd ⟨y, Finset.mem_of_mem_erase hy', hxy.symm⟩ hhit
            · exact absurd ⟨x, Finset.mem_of_mem_erase hx', hxy⟩ hhit
            · exact hinj (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy
          have hls' : ∀ i ∈ idx', i.val < m + 1 ∧ mem'.lastSeen (σ i) = i.val := by
            intro i hi
            dsimp only [mem']
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact ⟨by simp [t], by simp [t, hstep]⟩
            · have hi_m := Finset.mem_of_mem_erase hi'
              have hne_σ : σ i ≠ σ t := fun h ↦ hhit ⟨i, hi_m, h⟩
              have hprev := hls i hi_m
              exact ⟨by omega, by rw [Function.update_of_ne hne_σ]; exact hprev.2⟩
          have hih := ih (m + 1) (by omega) idx' hcard' mem' hcache' (by simp [mem', hstep])
            hinj' hls'
          rw [hih, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
            (alternatingOracleWeightExpFrom_nonneg hk σ ω zero_le_one zero_le_one zero_le_one
              zero_le_one rem (m + 1) (by omega) idx' hcard' mem'.lastMode le_rfl)]
          congr 1
          exact (alternatingOracleWeightExpFrom_add_acc hk σ ω 1 1 1 1 rem (m + 1) (by omega)
            idx' hcard' (Function.update mem.lastMode (σ j) (some mode)) 0 1).symm
        cases hmode : EvictMode.ofLast (mem.lastMode (σ t)) with
        | blindOracle =>
          set j := blindOracleChoice ω idxSet hneI
          have hj : j ∈ idxSet := blindOracleChoice_mem ω idxSet hneI
          have hev_eq : cacheBlindOracleChoice ωExt mem.lastSeen mem.cache hneC = σ j :=
            cacheBlindOracleChoice_eq hω hcache.symm hls_eq hneC hneI
          let mem' : AlternatingOracleMem α :=
            ⟨insert (σ t) (mem.cache.erase (σ j)),
              Function.update mem.lastSeen (σ t) mem.step,
              Function.update mem.lastMode (σ j) (some .blindOracle), mem.step + 1⟩
          have hSstep : alternatingOracleStep k hk ωExt mem (σ t) = PMF.pure mem' := by
            unfold alternatingOracleStep
            simp only [hp, ↓reduceIte, hnlt_c, ↓reduceDIte, hmode, hev_eq, mem']
          rw [hSstep, tsum_pmf_pure_mul, stepCost_of_notMem hp, Nat.cast_one,
            hstep_ev j hj .blindOracle]
          congr 1
          have hhit' : ¬∃ j ∈ idxSet, σ j = σ ⟨m, by omega⟩ := hhit
          have hmode' : EvictMode.ofLast (mem.lastMode (σ ⟨m, by omega⟩)) = .blindOracle := hmode
          conv_rhs => rw [alternatingOracleWeightExpFrom_succ]; dsimp only
          simp only [hhit', hlt, ↓reduceDIte, hmode']
          rfl
        | corrector =>
          set j := correctorChoice ω t idxSet hneI
          have hj : j ∈ idxSet := correctorChoice_mem ω t idxSet hneI
          have hev_eq : cacheCorrectorChoice ωExt mem.lastSeen mem.step mem.cache hneC = σ j := by
            rw [hstep]
            exact cacheCorrectorChoice_eq (t := t) hω hcache.symm hls_eq hneC hneI
          let mem' : AlternatingOracleMem α :=
            ⟨insert (σ t) (mem.cache.erase (σ j)),
              Function.update mem.lastSeen (σ t) mem.step,
              Function.update mem.lastMode (σ j) (some .corrector), mem.step + 1⟩
          have hSstep : alternatingOracleStep k hk ωExt mem (σ t) = PMF.pure mem' := by
            unfold alternatingOracleStep
            simp only [hp, ↓reduceIte, hnlt_c, ↓reduceDIte, hmode, hev_eq, mem']
          rw [hSstep, tsum_pmf_pure_mul, stepCost_of_notMem hp, Nat.cast_one,
            hstep_ev j hj .corrector]
          congr 1
          have hhit' : ¬∃ j ∈ idxSet, σ j = σ ⟨m, by omega⟩ := hhit
          have hmode' : EvictMode.ofLast (mem.lastMode (σ ⟨m, by omega⟩)) = .corrector := hmode
          conv_rhs => rw [alternatingOracleWeightExpFrom_succ]; dsimp only
          simp only [hhit', hlt, ↓reduceDIte, hmode']
          rfl
        | randomAlg =>
          let f : α → AlternatingOracleMem α := fun ev ↦
            ⟨insert (σ t) (mem.cache.erase ev),
              Function.update mem.lastSeen (σ t) mem.step,
              Function.update mem.lastMode ev (some .randomAlg), mem.step + 1⟩
          have hSstep : alternatingOracleStep k hk ωExt mem (σ t) =
              (uniformOfFinset mem.cache hneC).map f := by
            unfold alternatingOracleStep
            simp only [hp, ↓reduceIte, hnlt_c, ↓reduceDIte, hmode, f]
          rw [hSstep, tsum_map_mul]
          rw [tsum_eq_sum (s := mem.cache) (fun ev hev ↦ by
            simp [uniformOfFinset_apply, hev])]
          have hsum1 :
              ∑ ev ∈ mem.cache, uniformOfFinset mem.cache hneC ev *
                ((stepCost mem.cache (σ t) (f ev).cache : ℝ≥0∞) +
                  S.expectedCostFrom (f ev)
                    (List.ofFn fun i : Fin rem ↦ σ ⟨(m + 1) + i.val, by omega⟩)) =
              (idxSet.card : ℝ≥0∞)⁻¹ *
                ∑ j ∈ idxSet.attach,
                  ENNReal.ofReal (alternatingOracleWeightExpFrom hk σ ω 1 1 1 1 rem (m + 1)
                    (by omega) (insert t (idxSet.erase j.1))
                    (by
                      have h1 := Finset.card_insert_le t (idxSet.erase j.1)
                      have h2 := Finset.card_erase_add_one j.2; omega)
                    (Function.update mem.lastMode (σ j.1) (some .randomAlg)) (0 + 1)) := by
            have hcongr : ∀ ev ∈ mem.cache,
                uniformOfFinset mem.cache hneC ev *
                  ((stepCost mem.cache (σ t) (f ev).cache : ℝ≥0∞) +
                    S.expectedCostFrom (f ev)
                      (List.ofFn fun i : Fin rem ↦ σ ⟨(m + 1) + i.val, by omega⟩)) =
                (idxSet.card : ℝ≥0∞)⁻¹ *
                  ((1 : ℝ≥0∞) + S.expectedCostFrom (f ev)
                    (List.ofFn fun i : Fin rem ↦ σ ⟨(m + 1) + i.val, by omega⟩)) := by
              intro ev hev
              simp only [uniformOfFinset_apply, hev, ↓reduceIte, hcard_cache, stepCost_of_notMem hp,
                Nat.cast_one]
            rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hcache,
              Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h)]
            congr 1
            rw [← Finset.sum_attach (s := idxSet)]
            refine Finset.sum_congr rfl fun j _ ↦ hstep_ev j.1 j.2 .randomAlg
          rw [hsum1]
          have hcard_pos : (0 : ℝ) < (idxSet.card : ℝ) := by
            exact_mod_cast (show 0 < idxSet.card by omega)
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
            alternatingOracleWeightExpFrom_nonneg hk σ ω zero_le_one zero_le_one zero_le_one
              zero_le_one rem (m + 1) (by omega) _ _ _ (by norm_num))]
          have hinv : (idxSet.card : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (idxSet.card : ℝ)) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast]
          rw [hinv, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hhit' : ¬∃ j ∈ idxSet, σ j = σ ⟨m, by omega⟩ := hhit
          have hmode' : EvictMode.ofLast (mem.lastMode (σ ⟨m, by omega⟩)) = .randomAlg := hmode
          conv_rhs => rw [alternatingOracleWeightExpFrom_succ]; dsimp only
          simp only [hhit', hlt, ↓reduceDIte, hmode']
          rfl

/-- **Exact online expected-cost agreement**: running the online behavioral strategy
`alternatingOracleStrategy k hk ωExt` from the empty cache on `List.ofFn σ` has expected cost
literally equal to `ENNReal.ofReal (alternatingOracleExpectedCost hk σ ω)`. -/
theorem alternatingOracleStrategy_expectedCost_eq {k T : ℕ} (hk : 0 < k) (σ : Fin T → α)
    (ω : Fin T → ℝ) :
    let ωExt : ℕ → ℝ := fun t ↦ if h : t < T then ω ⟨t, h⟩ else 0
    (alternatingOracleStrategy (α := α) k hk ωExt).expectedCost ∅ (List.ofFn σ) =
      ENNReal.ofReal (alternatingOracleExpectedCost hk σ ω) := by
  intro ωExt
  have h := alternatingOracleStrategy_expectedCostFrom_eq hk σ ω T 0 (Nat.zero_add T) ∅
    (Nat.zero_le k) ((alternatingOracleStrategy (α := α) k hk ωExt).init ∅)
    (by simp [alternatingOracleStrategy]) rfl
    (fun _ hx ↦ absurd hx (Finset.notMem_empty _))
    (fun _ hx ↦ absurd hx (Finset.notMem_empty _))
  have hlist : (List.ofFn fun i : Fin T ↦ σ ⟨0 + i.val, by omega⟩) = List.ofFn σ := by
    refine List.ext_getElem (by simp) fun n h1 h2 ↦ by simp
  rw [hlist] at h
  exact h

/-- **Section 3 Combined Randomized Bound (`main.tex:217`)**:
Combining `alternatingOracleStrategy` with `Cslib.DataStructure.Paging.markingStrategy` via
Theorem 2.2 (`theorem_combining_stohastic`) yields universal constants `C₁, C₂ > 0` such that for
every cache capacity `k ≥ 1`, `γ ∈ (0, 1/4)`, request sequence `σ`, and predictions `ω`, there
exists a behavioral randomized paging strategy `B` with expected cost at most
`(1 + γ) · min(2 H_k · OPT, C₁ · OPT + C₂ · √(η · OPT / k)) + 4 γ⁻¹ k`. -/
theorem alternatingOracle_combined_marking :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {α : Type} [DecidableEq α] {k T : ℕ} (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
        {γ : ℝ}, 0 < γ → γ < 1 / 4 →
        ∃ B : BehavioralStrategy (problem α k),
          B.expectedCost ∅ (List.ofFn σ) ≤
            ENNReal.ofReal ((1 + γ) *
              min (2 * (harmonic k : ℝ) * (opt hk σ : ℝ))
                (C₁ * (opt hk σ : ℝ) +
                  C₂ * Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)))) +
              ENNReal.ofReal (4 * γ⁻¹ * (k : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hmain⟩ := theorem_mainResult.{0}
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro α _ k T hk σ ω γ hγ0 hγ4
  let ωExt : ℕ → ℝ := fun t ↦ if h : t < T then ω ⟨t, h⟩ else 0
  obtain ⟨B, hB⟩ := theorem_combining_stohastic
    (markingStrategy (α := α) k hk)
    (alternatingOracleStrategy (α := α) k hk ωExt) hγ0 hγ4
  refine ⟨B, ?_⟩
  have hcomb := hB ∅ (validCache_empty k) (List.ofFn σ)
  have hmark : (markingStrategy (α := α) k hk).expectedCost ∅ (List.ofFn σ) ≤
      ENNReal.ofReal (2 * (harmonic k : ℝ) * (opt hk σ : ℝ)) := by
    have hv := (beladyTrace hk σ).validSchedule_pages
    have hle := markingStrategy_expectedCost_le hk (validCache_empty k) hv
    rw [(beladyTrace hk σ).scheduleCost_pages, ← opt_eq] at hle
    have hhk : (0 : ℝ) ≤ (harmonic k : ℝ) := by
      have : (0 : ℚ) ≤ harmonic k := by
        unfold harmonic; exact Finset.sum_nonneg fun i _ ↦ by positivity
      exact_mod_cast this
    refine hle.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have halt : (alternatingOracleStrategy (α := α) k hk ωExt).expectedCost ∅ (List.ofFn σ) ≤
      ENNReal.ofReal (C₁ * (opt hk σ : ℝ) +
        C₂ * Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ))) := by
    rw [alternatingOracleStrategy_expectedCost_eq hk σ ω]
    exact ENNReal.ofReal_le_ofReal (hmain hk σ ω)
  have hmin : min ((markingStrategy (α := α) k hk).expectedCost ∅ (List.ofFn σ))
      ((alternatingOracleStrategy (α := α) k hk ωExt).expectedCost ∅ (List.ofFn σ)) ≤
      ENNReal.ofReal (min (2 * (harmonic k : ℝ) * (opt hk σ : ℝ))
        (C₁ * (opt hk σ : ℝ) + C₂ * Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)))) := by
    refine le_trans (min_le_min hmark halt) ?_
    rcases le_total (2 * (harmonic k : ℝ) * (opt hk σ : ℝ))
        (C₁ * (opt hk σ : ℝ) + C₂ * Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)))
      with h | h
    · rw [min_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right h, min_eq_right (ENNReal.ofReal_le_ofReal h)]
  refine hcomb.trans ?_
  calc ENNReal.ofReal (1 + γ) * min _ _ + ENNReal.ofReal (4 * γ⁻¹ * (k : ℝ))
      ≤ ENNReal.ofReal (1 + γ) * ENNReal.ofReal _ + ENNReal.ofReal (4 * γ⁻¹ * (k : ℝ)) := by
        gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by linarith)]

end OnlineBehavioral

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate witness (`k = 2`, `T = 6`, `σ = ![0, 1, 2, 0, 2, 0]`,
`ω = ![100, 1, 100, 100, 100, 100]`): `BlindOracle` incurs `OBJ_B = 6 > 3 = OPT`, with positive
total prediction error `η > 0` and nonempty `EvictionGraph` and `ColoredEvictionGraph`
(jointly witnessing `IsBlindOracle`, `IsBelady`, `EvictionGraph`, `ColoredEvictionGraph`,
`cor_1`, and `cor_2`). -/
theorem witness_blindOracle_evictionGraph :
    ∃ (σ : Fin 6 → ℕ) (ω : Fin 6 → ℝ) (tr : CacheTrace 2 σ)
      (G : EvictionGraph tr) (H : ColoredEvictionGraph tr),
      IsBlindOracle ω tr ∧ opt (by decide : 0 < 2) σ < tr.obj ∧
      0 < totalLoss σ ω ∧ 0 < G.edges.card ∧ 0 < H.edges.card := by
  let σ : Fin 6 → ℕ := ![0, 1, 2, 0, 2, 0]
  let ω : Fin 6 → ℝ := ![100, 1, 100, 100, 100, 100]
  have hk : 0 < 2 := by decide
  let tr := blindOracleTrace hk σ ω
  have hB : IsBlindOracle ω tr := isBlindOracle_blindOracleTrace hk σ ω
  obtain ⟨G, hG_le⟩ := lemma_errorGraphExistence hk tr
  obtain ⟨H, _, _, hH_le⟩ := lemma_coloredErrorGraphExistence1 hk tr
  -- Build an explicit 3-miss trace witnessing `opt hk σ ≤ 3`
  let optIdx : Fin 7 → Finset (Fin 6) :=
    ![∅, {0}, {0, 1}, {0, 2}, {3, 2}, {3, 4}, {5, 4}]
  let optEv : Fin 6 → Option (Fin 6) :=
    ![none, none, some 1, none, none, none]
  let optTr : CacheTrace 2 σ :=
    { idxSet := optIdx
      evicted := optEv
      idxSet_zero := rfl
      step_hit := by decide
      step_insert := by decide
      step_evict := by decide }
  have hopt_le3 : opt hk σ ≤ 3 := by
    have h1 : opt hk σ ≤ optTr.obj := opt_le_obj hk optTr
    have h2 : optTr.obj = 3 := by decide
    omega
  -- Show `tr.obj ≥ 4` (since `t = 0, 1, 2` are initial misses and `t = 3` misses because
  -- `BlindOracle` evicted `0` at `t = 2` where `ω 0 = 100 > 1 = ω 1`)
  have hidx1 : tr.idxSet 1 = {0} := by
    have h := tr.step_insert 0 (by simp [tr.idxSet_zero]) (by simp [tr.idxSet_zero])
    change tr.idxSet (0 : Fin 6).succ = {0}
    rw [h.2, show (0 : Fin 6).castSucc = 0 by rfl, tr.idxSet_zero]
    rfl
  have hidx2 : tr.idxSet 2 = {0, 1} := by
    have h := tr.step_insert 1 (by simp [hidx1, σ]) (by simp [hidx1])
    change tr.idxSet (1 : Fin 6).succ = {0, 1}
    rw [h.2, show (1 : Fin 6).castSucc = 1 by rfl, hidx1]
    ext x; simp [or_comm]
  have hev2_eq : tr.evicted 2 = some 0 := by
    have hmiss2 : ∀ j ∈ tr.idxSet (2 : Fin 6).castSucc, σ j ≠ σ 2 := by simp [hidx2, σ]
    have hge2 : 2 ≤ (tr.idxSet (2 : Fin 6).castSucc).card := by simp [hidx2]
    obtain ⟨j, hj, hev, _⟩ := tr.step_evict 2 hmiss2 hge2
    have hle := hB 2 j hev 0 (by simp [hidx2])
    have hj_mem : j = 0 ∨ j = 1 := by simpa [hidx2] using hj
    rcases hj_mem with rfl | rfl
    · exact hev
    · exfalso; norm_num [ω] at hle
  have hidx3 : tr.idxSet 3 = {1, 2} := by
    have hmiss2 : ∀ j ∈ tr.idxSet (2 : Fin 6).castSucc, σ j ≠ σ 2 := by simp [hidx2, σ]
    have hge2 : 2 ≤ (tr.idxSet (2 : Fin 6).castSucc).card := by simp [hidx2]
    obtain ⟨j, _, hev, hupd⟩ := tr.step_evict 2 hmiss2 hge2
    have hj0 : j = 0 := Option.some.inj (hev.symm.trans hev2_eq)
    subst hj0
    change tr.idxSet (2 : Fin 6).succ = {1, 2}
    rw [hupd, show (2 : Fin 6).castSucc = 2 by rfl, hidx2]; decide
  have hm0 : tr.isMiss 0 := (tr.isMiss_iff 0).mpr (by simp [tr.idxSet_zero])
  have hm1 : tr.isMiss 1 := (tr.isMiss_iff 1).mpr (by simp [hidx1, σ])
  have hm2 : tr.isMiss 2 := (tr.isMiss_iff 2).mpr (by simp [hidx2, σ])
  have hm3 : tr.isMiss 3 := (tr.isMiss_iff 3).mpr (by simp [hidx3, σ])
  have hobj_ge4 : 4 ≤ tr.obj := by
    have hsub : ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ Finset.univ.filter tr.isMiss := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({0, 1, 2, 3} : Finset (Fin 6)).card = 4 := by decide
    exact hcard ▸ Finset.card_le_card hsub
  have hlt_opt : opt hk σ < tr.obj := by omega
  have hG_pos : 0 < G.edges.card := by rw [opt_eq] at hlt_opt; omega
  have hH_pos : 0 < H.edges.card := by rw [opt_eq] at hlt_opt; omega
  have hη_pos : 0 < totalLoss σ ω := by
    have hcor := cor_1 hk hB
    have hltR : (opt hk σ : ℝ) < (tr.obj : ℝ) := by exact_mod_cast hlt_opt
    linarith
  exact ⟨σ, ω, tr, G, H, hB, hlt_opt, hη_pos, hG_pos, hH_pos⟩

/-- Concrete non-degenerate witness at `k = 10`, `T = 12` (`σ t = t % 11`, `ω _ = 0`), jointly
satisfying `10 ≤ k`, `0 < opt hk σ`, `0 < totalLoss σ ω`, and
`0 < alternatingOracleExpectedCost hk σ ω` for `lemma_mainResult`, `theorem_mainResult`,
`theorem_mainResult_ratio`, and `alternatingOracle_combined_marking`. -/
theorem witness_alternatingOracle_k10 :
    ∃ (k T : ℕ) (hk10 : 10 ≤ k) (σ : Fin T → ℕ) (ω : Fin T → ℝ),
      0 < T ∧ 0 < opt (Nat.lt_of_lt_of_le (by decide) hk10) σ ∧
      0 < totalLoss σ ω ∧
      0 < alternatingOracleExpectedCost (Nat.lt_of_lt_of_le (by decide) hk10) σ ω := by
  let σ : Fin 12 → ℕ := fun t ↦ t.val % 11
  let ω : Fin 12 → ℝ := fun _ ↦ 0
  have hk10 : 10 ≤ 10 := le_rfl
  have hk : 0 < 10 := Nat.lt_of_lt_of_le (by decide) hk10
  have hopt_pos : 0 < opt hk σ := by
    rw [opt_eq, CacheTrace.obj_eq_card_filter]
    refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [CacheTrace.isMiss_iff]; simp [(beladyTrace hk σ).idxSet_zero]
  have hη_pos : 0 < totalLoss σ ω := by
    have hν0 : nextReq σ 0 = 11 := by
      have hle : nextReq σ 0 ≤ 11 :=
        nextReq_le_of_eq (σ := σ) (t := (0 : Fin 12)) (s := (11 : Fin 12)) (by decide) (by decide)
      have hlt : nextReq σ 0 < 12 := by omega
      have hgt : (0 : Fin 12).val < nextReq σ 0 := lt_nextReq σ 0
      have hσ : σ ⟨nextReq σ 0, hlt⟩ = σ 0 := sigma_nextReq hlt
      have hval : nextReq σ 0 % 11 = 0 := by simpa [σ] using hσ
      omega
    have hl0 : (11 : ℝ) ≤ leftLoss σ ω 0 := by
      have h1 := sub_le_leftLoss σ ω 0
      rw [hν0] at h1
      norm_num [ω] at h1
      exact h1
    have hsum_left : leftLoss σ ω 0 ≤ ∑ t : Fin 12, leftLoss σ ω t :=
      Finset.single_le_sum (fun i _ ↦ leftLoss_nonneg σ ω i) (Finset.mem_univ 0)
    have hsum_right : 0 ≤ ∑ t : Fin 12, rightLoss σ ω t :=
      Finset.sum_nonneg fun i _ ↦ rightLoss_nonneg σ ω i
    have htot := sum_rightLoss_add_sum_leftLoss σ ω
    linarith
  have hexp_pos : 0 < alternatingOracleExpectedCost hk σ ω := by
    rw [alternatingOracleExpectedCost_eq_tape]
    let : Nonempty (Fin 12 → Fin 10) := ⟨fun _ ↦ 0⟩
    have hge1 : ∀ q : Fin 12 → Fin 10, (1 : ℝ) ≤ ((alternatingOracleTrace hk σ ω q).obj : ℝ) := by
      intro q
      have h1 : 1 ≤ (alternatingOracleTrace hk σ ω q).obj := by
        rw [CacheTrace.obj_eq_card_filter]
        refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [CacheTrace.isMiss_iff]; simp [(alternatingOracleTrace hk σ ω q).idxSet_zero]
      exact_mod_cast h1
    have hsum : (1 : ℝ) ≤ expectedReal (rankTapePMF hk 12)
        (fun q ↦ ((alternatingOracleTrace hk σ ω q).obj : ℝ)) := by
      rw [expectedReal_eq_sum]
      have h1 : ∑ q : Fin 12 → Fin 10, ((rankTapePMF hk 12) q).toReal * (1 : ℝ) ≤
          ∑ q : Fin 12 → Fin 10, ((rankTapePMF hk 12) q).toReal *
            ((alternatingOracleTrace hk σ ω q).obj : ℝ) :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hge1 q) ENNReal.toReal_nonneg
      have h2 : ∑ q : Fin 12 → Fin 10, ((rankTapePMF hk 12) q).toReal * (1 : ℝ) = 1 := by
        simp only [rankTapePMF_apply_toReal, mul_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
        norm_num
      linarith
    linarith
  exact ⟨10, 12, hk10, σ, ω, by decide, hopt_pos, hη_pos, hexp_pos⟩

end NonVacuityWitnesses

end Papers.arxiv_2410_01760
