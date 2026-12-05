module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kang, Michael Missethan, Dominik
   Schmid, "Bootstrap Percolation on the High-Dimensional Hamming Graph", arXiv:2406.13341,
   https://arxiv.org/abs/2406.13341v1, DOI: https://doi.org/10.1137/24m1670937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13341.LowerBound
public import Papers.arxiv_2406_13341.UpperBound

/-!
# Main Threshold Theorem, Critical Probability Bounds, and Concluding Problems

Combines the lower and upper threshold theorems from `LowerBound.lean` and `UpperBound.lean` to
formalize the full threshold statement, critical probability bounds, figure verification, joint
non-vacuity, and Section 6 open problems/conjecture from Kang, Missethan, and Schmid
(*Bootstrap percolation on the high-dimensional Hamming graph*, `arXiv:2406.13341v1`):

- `thm_main_threshold_uniform` and `thm_main_threshold`
- `critProb_uniformHammingGraph_bounds` (`eq:KMS`)
- `OpenProblem_SharpThresholdHamming`, `OpenProblem_GeneralProductGraphThreshold`,
  `OpenProblem_ThreeNeighborHamming`, and `Conjecture_HigherInfectionHammingThreshold`
  (Section 6 `\label{sec:Discussion}`)
- `fig_seqspanseq_Q4_extensions`
- `joint_nonvacuity_threshold`
-/

public section

open Finset Filter Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators Topology

namespace Papers.arxiv_2406_13341

section MainThresholdAndCritProb

private lemma pLower_pos_and_pUpper_lt_one {n k : ℕ} (hn : 4000000 ≤ n) (hk : 2 ≤ k) :
    0 < pLower n k ∧ pUpper n k < 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (by omega : 1 ≤ n))
  have hpos : 0 < pLower n k := by rw [pLower_def]; positivity
  have hk_pow_le : (k : ℝ) ^ (-2 * Real.sqrt n + 1) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)).trans_eq (Real.rpow_zero _)
  have hn_sq : (200 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith [show (4000000 : ℝ) ≤ n by exact_mod_cast hn]
  have hn_pow_lt : 200 * (n : ℝ) ^ (-2 : ℝ) < 1 := by
    rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact hn_sq
  have hpU_lt : pUpper n k < 1 := by
    rw [pUpper_def, pLower_def]
    calc
      200 * ((n : ℝ) ^ (-2 : ℝ) * (k : ℝ) ^ (-2 * Real.sqrt n + 1))
        = (200 * (n : ℝ) ^ (-2 : ℝ)) * (k : ℝ) ^ (-2 * Real.sqrt n + 1) := by ring
      _ ≤ (200 * (n : ℝ) ^ (-2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hk_pow_le (by positivity)
      _ < 1 * 1 := by linarith
      _ = 1 := mul_one 1
  exact ⟨hpos, hpU_lt⟩

/-- **Uniform `ε`-`N` form of Theorem**:
for every `ε > 0`, there is `N` such that for all `n ≥ N` and `2 ≤ k ≤ 2 ^ √n`,
percolation probability is `≤ ε` whenever `p ≤ pLower n k` and `≥ 1 - ε` whenever
`pUpper n k ≤ p`. -/
theorem thm_main_threshold_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n →
      (∀ p : unitInterval, (p : ℝ) ≤ pLower n k → percolatesProb n k p ≤ ε) ∧
      (∀ p : unitInterval, pUpper n k ≤ (p : ℝ) → 1 - ε ≤ percolatesProb n k p) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_errLower.eventually (gt_mem_nhds hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_errUpper.eventually (gt_mem_nhds hε))
  refine ⟨max (max N₁ N₂) 4000000, fun n hn k hk hk_ub ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
  · have h4m : 4000000 ≤ n := (le_max_right _ _).trans hn
    have h1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hn
    exact (percolatesProb_le_of_pLower h4m hk hk_ub hp).trans (hN₁ n h1).le
  · have h100k : 100000 ≤ n := by have := (le_max_right (max N₁ N₂) 4000000).trans hn; omega
    have h2 : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hn
    have hge := percolatesProb_ge_of_pUpper h100k hk hp
    linarith [hN₂ n h2]

/-- **Main Threshold Theorem**:
for any sequence satisfying `2 ≤ k n ≤ 2 ^ √n` eventually in `n`,
`percolatesProb n (k n) (p n) → 0` whenever `(p n : ℝ) ≤ pLower n (k n)` eventually in `n`, and
`percolatesProb n (k n) (p n) → 1` whenever `pUpper n (k n) ≤ (p n : ℝ)` eventually in `n`. -/
theorem thm_main_threshold (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 2 ≤ k n)
    (hk_ub : ∀ᶠ n in atTop, (k n : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n) :
    (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, (p n : ℝ) ≤ pLower n (k n)) →
      Tendsto (fun n ↦ percolatesProb n (k n) (p n)) atTop (𝓝 0)) ∧
    (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, pUpper n (k n) ≤ (p n : ℝ)) →
      Tendsto (fun n ↦ percolatesProb n (k n) (p n)) atTop (𝓝 1)) :=
  ⟨fun p hp ↦ thm_main_threshold_lower k p hk hk_ub hp,
    fun _ hp ↦ thm_main_threshold_upper hk hp⟩

/-- **Critical Probability Bounds (`eq:KMS`)**:
for all sufficiently large `n` and `2 ≤ k ≤ 2 ^ √n`, the critical probability
`critProb (uniformHammingGraph n k) 2` is sandwiched between `pLower n k` and `pUpper n k`. -/
theorem critProb_uniformHammingGraph_bounds :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n →
      pLower n k ≤ critProb (uniformHammingGraph n k) 2 ∧
        critProb (uniformHammingGraph n k) 2 ≤ pUpper n k := by
  obtain ⟨N₀, hN₀⟩ := thm_main_threshold_uniform (1 / 4) (by norm_num)
  refine ⟨max N₀ 4000000, fun n hn k hk hk_ub ↦ ?_⟩
  have hN : N₀ ≤ n := (le_max_left N₀ 4000000).trans hn
  have h4m : 4000000 ≤ n := (le_max_right N₀ 4000000).trans hn
  obtain ⟨hpL_pos, hpU_lt⟩ := pLower_pos_and_pUpper_lt_one h4m hk
  have hpU_pos : 0 < pUpper n k := by rw [pUpper_def]; positivity
  have hpU_unit : pUpper n k ∈ unitInterval := ⟨hpU_pos.le, hpU_lt.le⟩
  obtain ⟨hlo, hhi⟩ := hN₀ n hN k hk hk_ub
  let S : Set ℝ :=
    {x : ℝ | 0 < x ∧ x < 1 ∧ ∃ hx : x ∈ unitInterval,
      (1 / 2 : ℝ) ≤ (bernoulliHomMeasure (Fin n → Fin k) ⟨x, hx⟩).real
        (percolatesEvent (uniformHammingGraph n k) 2)}
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
  have hpU_mem : pUpper n k ∈ S := by
    refine ⟨hpU_pos, hpU_lt, hpU_unit, ?_⟩
    rw [← percolatesProb_def]
    linarith [hhi ⟨pUpper n k, hpU_unit⟩ le_rfl]
  have hS_ne : S.Nonempty := ⟨pUpper n k, hpU_mem⟩
  rw [critProb_def]
  refine ⟨le_csInf hS_ne fun x hx ↦ ?_, csInf_le hS_bdd hpU_mem⟩
  rcases hx with ⟨_, _, hx_unit, hprob⟩
  by_contra hnot
  have hle : (⟨x, hx_unit⟩ : unitInterval).1 ≤ pLower n k := (not_le.mp hnot).le
  have hperc_le := hlo ⟨x, hx_unit⟩ hle
  rw [percolatesProb_def] at hperc_le
  linarith

end MainThresholdAndCritProb

section Section6OpenProblemsAndConjecture

/-- **Section 6, Problem 1**: determine a sharp threshold `pSharp : ℕ → ℝ` for
`critProb (uniformHammingGraph n k) 2` for any `k ≥ 3`. -/
def OpenProblem_SharpThresholdHamming : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ pSharp : ℕ → ℝ,
    (∀ n, 0 < pSharp n ∧ pSharp n < 1) ∧
    Tendsto (fun n ↦ critProb (uniformHammingGraph n k) 2 / pSharp n) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, (p n : ℝ) ≤ (1 - ε) * pSharp n) →
        Tendsto (fun n ↦ percolatesProb n k (p n)) atTop (𝓝 0)) ∧
      (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, (1 + ε) * pSharp n ≤ (p n : ℝ)) →
        Tendsto (fun n ↦ percolatesProb n k (p n)) atTop (𝓝 1))

/-- Characterization of `OpenProblem_SharpThresholdHamming`. -/
theorem openProblem_SharpThresholdHamming_iff :
    OpenProblem_SharpThresholdHamming ↔
      ∀ k : ℕ, 3 ≤ k → ∃ pSharp : ℕ → ℝ,
        (∀ n, 0 < pSharp n ∧ pSharp n < 1) ∧
        Tendsto (fun n ↦ critProb (uniformHammingGraph n k) 2 / pSharp n) atTop (𝓝 1) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, (p n : ℝ) ≤ (1 - ε) * pSharp n) →
            Tendsto (fun n ↦ percolatesProb n k (p n)) atTop (𝓝 0)) ∧
          (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, (1 + ε) * pSharp n ≤ (p n : ℝ)) →
            Tendsto (fun n ↦ percolatesProb n k (p n)) atTop (𝓝 1)) :=
  Iff.rfl

/-- **Section 6, Problem 2**: determine `critProb (SimpleGraph.piBoxProd (G n)) 2` up to
multiplicative constant factors for general classes of high-dimensional Cartesian product graphs
`SimpleGraph.piBoxProd`. -/
def OpenProblem_GeneralProductGraphThreshold
    {V : ℕ → ℕ → Type*} [∀ n i, Fintype (V n i)] [∀ n i, DecidableEq (V n i)]
    (G : ∀ n (i : Fin n), SimpleGraph (V n i)) : Prop :=
  ∃ (pThresh : ℕ → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
    (∀ n, 0 < pThresh n ∧ pThresh n < 1) ∧
    (∀ᶠ n in atTop,
      c₁ * pThresh n ≤ critProb (SimpleGraph.piBoxProd (G n)) 2 ∧
      critProb (SimpleGraph.piBoxProd (G n)) 2 ≤ c₂ * pThresh n) ∧
    (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, (p n : ℝ) ≤ c₁ * pThresh n) →
      Tendsto (fun n ↦ (bernoulliHomMeasure (∀ i : Fin n, V n i) (p n)).real
        (percolatesEvent (SimpleGraph.piBoxProd (G n)) 2)) atTop (𝓝 0)) ∧
    (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, c₂ * pThresh n ≤ (p n : ℝ)) →
      Tendsto (fun n ↦ (bernoulliHomMeasure (∀ i : Fin n, V n i) (p n)).real
        (percolatesEvent (SimpleGraph.piBoxProd (G n)) 2)) atTop (𝓝 1))

/-- Characterization of `OpenProblem_GeneralProductGraphThreshold`. -/
theorem openProblem_GeneralProductGraphThreshold_iff
    {V : ℕ → ℕ → Type*} [∀ n i, Fintype (V n i)] [∀ n i, DecidableEq (V n i)]
    (G : ∀ n (i : Fin n), SimpleGraph (V n i)) :
    OpenProblem_GeneralProductGraphThreshold G ↔
      ∃ (pThresh : ℕ → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
        (∀ n, 0 < pThresh n ∧ pThresh n < 1) ∧
        (∀ᶠ n in atTop,
          c₁ * pThresh n ≤ critProb (SimpleGraph.piBoxProd (G n)) 2 ∧
          critProb (SimpleGraph.piBoxProd (G n)) 2 ≤ c₂ * pThresh n) ∧
        (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, (p n : ℝ) ≤ c₁ * pThresh n) →
          Tendsto (fun n ↦ (bernoulliHomMeasure (∀ i : Fin n, V n i) (p n)).real
            (percolatesEvent (SimpleGraph.piBoxProd (G n)) 2)) atTop (𝓝 0)) ∧
        (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, c₂ * pThresh n ≤ (p n : ℝ)) →
          Tendsto (fun n ↦ (bernoulliHomMeasure (∀ i : Fin n, V n i) (p n)).real
            (percolatesEvent (SimpleGraph.piBoxProd (G n)) 2)) atTop (𝓝 1)) :=
  Iff.rfl

/-- **Section 6, Problem 3**: determine `critProb (uniformHammingGraph n k) 3` up to
multiplicative constant factors for arbitrary `k ≥ 2`. -/
def OpenProblem_ThreeNeighborHamming : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ (pThresh : ℕ → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
    (∀ n, 0 < pThresh n ∧ pThresh n < 1) ∧
    (∀ᶠ n in atTop,
      c₁ * pThresh n ≤ critProb (uniformHammingGraph n k) 3 ∧
      critProb (uniformHammingGraph n k) 3 ≤ c₂ * pThresh n) ∧
    (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, (p n : ℝ) ≤ c₁ * pThresh n) →
      Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Fin k) (p n)).real
        (percolatesEvent (uniformHammingGraph n k) 3)) atTop (𝓝 0)) ∧
    (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, c₂ * pThresh n ≤ (p n : ℝ)) →
      Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Fin k) (p n)).real
        (percolatesEvent (uniformHammingGraph n k) 3)) atTop (𝓝 1))

/-- Characterization of `OpenProblem_ThreeNeighborHamming`. -/
theorem openProblem_ThreeNeighborHamming_iff :
    OpenProblem_ThreeNeighborHamming ↔
      ∀ k : ℕ, 2 ≤ k → ∃ (pThresh : ℕ → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
        (∀ n, 0 < pThresh n ∧ pThresh n < 1) ∧
        (∀ᶠ n in atTop,
          c₁ * pThresh n ≤ critProb (uniformHammingGraph n k) 3 ∧
          critProb (uniformHammingGraph n k) 3 ≤ c₂ * pThresh n) ∧
        (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, (p n : ℝ) ≤ c₁ * pThresh n) →
          Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Fin k) (p n)).real
            (percolatesEvent (uniformHammingGraph n k) 3)) atTop (𝓝 0)) ∧
        (∀ p : ℕ → unitInterval, (∀ᶠ n in atTop, c₂ * pThresh n ≤ (p n : ℝ)) →
          Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Fin k) (p n)).real
            (percolatesEvent (uniformHammingGraph n k) 3)) atTop (𝓝 1)) :=
  Iff.rfl

/-- **Section 6, Conjecture**: for arbitrary `r ≥ 3` and `k ≥ 2`,
`-\log_k p_c(□_{i=1}^n K_k, r) = Θ(n ^ (1 / 2 ^ (r - 1)))`. -/
def Conjecture_HigherInfectionHammingThreshold : Prop :=
  ∀ r k : ℕ, 3 ≤ r → 2 ≤ k → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (r - 1)) ≤
        -(Real.log (critProb (uniformHammingGraph n k) r) / Real.log k) ∧
      -(Real.log (critProb (uniformHammingGraph n k) r) / Real.log k) ≤
        c₂ * (n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (r - 1))

/-- Characterization of `Conjecture_HigherInfectionHammingThreshold`. -/
theorem conjecture_HigherInfectionHammingThreshold_iff :
    Conjecture_HigherInfectionHammingThreshold ↔
      ∀ r k : ℕ, 3 ≤ r → 2 ≤ k → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ᶠ n : ℕ in atTop,
          c₁ * (n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (r - 1)) ≤
            -(Real.log (critProb (uniformHammingGraph n k) r) / Real.log k) ∧
          -(Real.log (critProb (uniformHammingGraph n k) r) / Real.log k) ≤
            c₂ * (n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ (r - 1)) :=
  Iff.rfl

end Section6OpenProblemsAndConjecture

section FigureAndNonVacuity

private lemma fin_two_ne_zero_iff {a : Fin 2} : a ≠ 0 ↔ a = 1 :=
  ⟨fun h ↦ Fin.ext (by have := a.isLt; have := Fin.val_ne_of_ne h; omega),
    fun h ↦ by rw [h]; decide⟩

/-- **Figure** in `Q_4 = uniformHammingGraph 4 2`:
`u = ![u₀, u₁]` with `u₀ = ![0, 0, 0, 0]` (`v1`) and `u₁ = ![1, 1, 0, 0]` (`v4`) lies in
`seqSpanSet 4 2 1`, its closure is the 2-dimensional projection
`projSubcube ({0, 1} : Finset (Fin 4)) u₀` (`{v1, v2, v3, v4}`), and its valid one-step
extensions to `seqSpanSet 4 2 2` are the `4 = seqSpanConst 4 2 2` vertices
`{![0, 0, 1, 1], ![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1]}` (the three highlighted square
`candvertex` vertices `w5, w6, w7` together with the occluded back-face vertex
`![0, 0, 1, 1]`). -/
theorem fig_seqspanseq_Q4_extensions :
    let u₀ : Fin 4 → Fin 2 := ![0, 0, 0, 0]
    let u₁ : Fin 4 → Fin 2 := ![1, 1, 0, 0]
    let u : Fin 2 → (Fin 4 → Fin 2) := ![u₀, u₁]
    let extSet : Finset (Fin 4 → Fin 2) :=
      Finset.univ.filter fun w ↦ Fin.snoc u w ∈ seqSpanSet 4 2 2
    u ∈ seqSpanSet 4 2 1 ∧
      bpClosure (uniformHammingGraph 4 2) 2 (seqVertices u) =
        projSubcube ({0, 1} : Finset (Fin 4)) u₀ ∧
      projDim (projSubcube ({0, 1} : Finset (Fin 4)) u₀) = 2 ∧
      extSet = {![0, 0, 1, 1], ![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1]} ∧
      extSet.card = 4 ∧ extSet.card = seqSpanConst 4 2 2 := by
  dsimp only
  let u₀ : Fin 4 → Fin 2 := ![0, 0, 0, 0]
  let u₁ : Fin 4 → Fin 2 := ![1, 1, 0, 0]
  let u : Fin 2 → (Fin 4 → Fin 2) := ![u₀, u₁]
  let extSet : Finset (Fin 4 → Fin 2) :=
    Finset.univ.filter fun w ↦ Fin.snoc u w ∈ seqSpanSet 4 2 2
  have hu₀₁ : vertexSetDist (uniformHammingGraph 4 2) {u₀} {u₁} = 2 := by
    rw [vertexSetDist_singleton, dist_uniformHammingGraph]
    decide
  have hpref1 : seqPrefix u 1 = {u₀} := by
    ext x
    simp only [mem_seqPrefix, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
      subst hj0
      rfl
    · rintro rfl
      exact ⟨0, by simp, rfl⟩
  have hu_seq : IsSeqSpanningSeq u := by
    rw [isSeqSpanningSeq_iff]
    intro i hi
    fin_cases i
    · exact absurd hi (by decide)
    · dsimp
      rw [hpref1, isBpClosed_iff.mp (lem_projclosed (isProjection_singleton u₀))]
      change vertexSetDist (uniformHammingGraph 4 2) {u₀} {u₁} = 2
      exact hu₀₁
  have hu_mem : u ∈ seqSpanSet 4 2 1 := mem_seqSpanSet.mpr hu_seq
  have hverts : seqVertices u = {u₀} ∪ {u₁} := by
    ext x
    simp only [mem_seqVertices, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hsing : ({u₀} : Finset (Fin 4 → Fin 2)) = projSubcube ∅ u₀ := by
    ext x
    simp [funext_iff]
  have hcl : bpClosure (uniformHammingGraph 4 2) 2 (seqVertices u) =
      projSubcube ({0, 1} : Finset (Fin 4)) u₀ := by
    have hdist : vertexSetDist (uniformHammingGraph 4 2) {u₁} (projSubcube ∅ u₀) ≤ 2 := by
      rw [← hsing, vertexSetDist_comm]
      exact hu₀₁.le
    rw [hverts, hsing, bpClosure_projSubcube_union_singleton_eq u₁ ∅ u₀ hdist]
    rfl
  have hext_iff : ∀ w : Fin 4 → Fin 2,
      Fin.snoc u w ∈ seqSpanSet 4 2 2 ↔ w 2 = 1 ∧ w 3 = 1 := by
    intro w
    rw [mem_seqSpanSet, IsSeqSpanningSeq.snoc_iff, hcl, vertexSetDist_comm,
      vertexSetDist_singleton_projSubcube, and_iff_right hu_seq]
    let diff := Finset.univ.filter fun i : Fin 4 ↦
      i ∉ ({0, 1} : Finset (Fin 4)) ∧ w i ≠ u₀ i
    have hdiff_sub : diff ⊆ ({2, 3} : Finset (Fin 4)) := by
      intro i hi
      simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      fin_cases i
      · exact absurd (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hi.1
      · exact absurd (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hi.1
      · decide
      · decide
    have h2_mem : (2 : Fin 4) ∈ diff ↔ w 2 = 1 := by
      simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnot : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
      have hu02 : u₀ 2 = 0 := rfl
      rw [and_iff_right hnot, hu02]
      exact fin_two_ne_zero_iff
    have h3_mem : (3 : Fin 4) ∈ diff ↔ w 3 = 1 := by
      simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnot : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
      have hu03 : u₀ 3 = 0 := rfl
      rw [and_iff_right hnot, hu03]
      exact fin_two_ne_zero_iff
    constructor
    · intro hcard
      have heq : diff = {2, 3} :=
        Finset.eq_of_subset_of_card_le hdiff_sub (by rw [hcard]; decide)
      exact ⟨h2_mem.mp (heq ▸ by decide), h3_mem.mp (heq ▸ by decide)⟩
    · rintro ⟨hw2, hw3⟩
      have hsup : ({2, 3} : Finset (Fin 4)) ⊆ diff := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact h2_mem.mpr hw2
        · exact h3_mem.mpr hw3
      change diff.card = 2
      rw [Finset.Subset.antisymm hdiff_sub hsup]
      decide
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  have hext : extSet = {![0, 0, 1, 1], ![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1]} := by
    ext w
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, hext_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw2, hw3⟩
      rcases hfin2 (w 0) with hw0 | hw0 <;> rcases hfin2 (w 1) with hw1 | hw1
      · exact Or.inl (by ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3])
      · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3])))
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3]))
      · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3])))
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩
  have hcard_const : extSet.card = seqSpanConst 4 2 2 :=
    card_seqSpan_extensions (by norm_num) (by rw [lCrit_def]) hu_mem
  have hconst_4 : seqSpanConst 4 2 2 = 4 := by
    rw [seqSpanConst_def]
    norm_num
  have hdim : projDim (projSubcube ({0, 1} : Finset (Fin 4)) u₀) = 2 := by
    rw [projDim_projSubcube (by norm_num)]
    decide
  exact ⟨hu_mem, hcl, hdim, hext, hcard_const.trans hconst_4, hcard_const⟩

/-- **Joint non-vacuity witness** for the main threshold theorem:
explicitly exhibits `n ≥ 4000000`, `2 ≤ k ≤ 2 ^ √n`, `0 < pLower n k`, `pUpper n k < 1`,
and `unitInterval` elements `pL = pLower n k` and `pU = pUpper n k` with
`percolatesProb n k pL < 1 / 2 < percolatesProb n k pU`. -/
theorem joint_nonvacuity_threshold :
    ∃ n k : ℕ, 4000000 ≤ n ∧ 2 ≤ k ∧ (k : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n ∧
      0 < pLower n k ∧ pUpper n k < 1 ∧
      (∃ pL : unitInterval, (pL : ℝ) = pLower n k ∧ percolatesProb n k pL < 1 / 2) ∧
      (∃ pU : unitInterval, (pU : ℝ) = pUpper n k ∧ 1 / 2 < percolatesProb n k pU) := by
  obtain ⟨N, hN⟩ := thm_main_threshold_uniform (1 / 4) (by norm_num)
  let n : ℕ := max N 4000000
  let k : ℕ := 2
  have hn4m : 4000000 ≤ n := le_max_right N 4000000
  have hnN : N ≤ n := le_max_left N 4000000
  have hk2 : 2 ≤ k := le_rfl
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (by omega : 1 ≤ n))
  have hk_ub : (k : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n := by
    dsimp only [k]
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsqrt1
  obtain ⟨hpL_pos, hpU_lt⟩ := pLower_pos_and_pUpper_lt_one hn4m hk2
  have hpU_pos : 0 < pUpper n k := by rw [pUpper_def]; positivity
  have hpL_lt : pLower n k < 1 := by
    have : pLower n k ≤ pUpper n k := by rw [pUpper_def]; linarith
    exact this.trans_lt hpU_lt
  have hpL_unit : pLower n k ∈ unitInterval := ⟨hpL_pos.le, hpL_lt.le⟩
  have hpU_unit : pUpper n k ∈ unitInterval := ⟨hpU_pos.le, hpU_lt.le⟩
  obtain ⟨hlo, hhi⟩ := hN n hnN k hk2 hk_ub
  refine ⟨n, k, hn4m, hk2, hk_ub, hpL_pos, hpU_lt,
    ⟨⟨pLower n k, hpL_unit⟩, rfl, ?_⟩, ⟨⟨pUpper n k, hpU_unit⟩, rfl, ?_⟩⟩
  · linarith [hlo ⟨pLower n k, hpL_unit⟩ le_rfl]
  · linarith [hhi ⟨pUpper n k, hpU_unit⟩ le_rfl]

end FigureAndNonVacuity

end Papers.arxiv_2406_13341
