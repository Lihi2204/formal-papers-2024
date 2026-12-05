module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.PolyTime

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Non-Vacuity Witnesses

Constructs concrete, non-degenerate instances on a 4-vertex, 5-edge loopless **non-bipartite
multigraph** (`K_3` odd cycle `0–1–2–0` together with a genuine parallel edge between `0` and `1`
and a pendant edge `2–3`) and verifies joint-hypothesis inhabitation for:

- `GammaEnc.Valid`, Lemma 1 (`lemma1_exists_optimal_halfMatching_gammaStable_unconditional`),
  Theorem 1 (`thm_maxsrti`), and `algMaxGammaSRTI_sound` (with genuine preference ties and
  `0 < γ < δ`).
- `WeakEnc.Valid`, Theorem 2 (`thm_maxsrtisimple`), and `algMaxSRTI_sound` (with genuine ties).
- `StrictEnc.Valid`, Tan's theorem (`exists_stable_halfMatching`, `tanList_sound`), Theorem 3
  (`thm_maxpri`), and `algMaxPRI_sound`.
- `CritEnc` with `|C| = 2`, explicit critical matching `witnessCritN₀`, Theorem 4 (`thm_popcrit`),
  `algCritPRI_isSome_iff`, and `algCritPRI_sound`.
- `WeightedStrictEnc` with nontrivial integer weights `[5, 3, 4, 4, 2]`, `hungarianHalfDual`,
  Corollary 1 (`corollary1_maxWeight_popular`), and `algMaxWeightPRI_sound`.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

/-! ### Concrete Non-Bipartite Multigraph Encodings -/

/-- Concrete 4-vertex, 5-edge `Max-γ-fSRTI` instance on a non-bipartite multigraph with parallel
edges (`e₀, e₁` on `{0, 1}`), an odd cycle (`0–1–2–0`), a pendant edge (`2–3`), genuine preference
ties (`p(0, e₀) = p(0, e₁) = 5` and `p(2, e₂) = p(2, e₃) = 4`), and separated thresholds
`0 < γ < δ`. -/
@[expose] def witnessGammaEnc : GammaEnc :=
  (4, [
    ((0, 1), ((5, 4), ((1, 1), (2, 2)))),
    ((0, 1), ((5, 2), ((1, 1), (3, 3)))),
    ((1, 2), ((6, 4), ((1, 1), (2, 2)))),
    ((0, 2), ((3, 4), ((1, 1), (3, 3)))),
    ((2, 3), ((2, 7), ((1, 1), (2, 2))))
  ])

/-- Concrete 4-vertex, 5-edge `Max-fSRTI` instance on the same non-bipartite multigraph with
genuine preference ties. -/
@[expose] def witnessWeakEnc : WeakEnc :=
  (4, [
    ((0, 1), (5, 4)),
    ((0, 1), (5, 2)),
    ((1, 2), (6, 4)),
    ((0, 2), (3, 4)),
    ((2, 3), (2, 7))
  ])

/-- Concrete 4-vertex, 5-edge strict roommates instance on the same non-bipartite multigraph with
parallel edges (`e₀, e₁` on `{0, 1}`), odd cycle (`0–1–2–0`), pendant edge (`2–3`), and strictly
distinct positive preferences at every vertex. -/
@[expose] def witnessStrictEnc : StrictEnc :=
  (4, [
    ((0, 1), (5, 4)),
    ((0, 1), (3, 2)),
    ((1, 2), (6, 5)),
    ((0, 2), (4, 3)),
    ((2, 3), (2, 7))
  ])

/-- Concrete `Crit-fPRI` instance on `witnessStrictEnc` with critical vertex set `C = {0, 1}`. -/
@[expose] def witnessCritEnc : CritEnc :=
  (witnessStrictEnc, [true, true, false, false])

/-- Concrete `MaxW-fPRI` instance on `witnessStrictEnc` with nontrivial integer edge weights
`[5, 3, 4, 4, 2]`. -/
@[expose] def witnessWeightedEnc : WeightedStrictEnc :=
  (witnessStrictEnc, [5, 3, 4, 4, 2])

/-! ### Validity & Non-Degeneracy Proofs -/

/-- `witnessGammaEnc` is a valid `Max-γ-fSRTI` encoding. -/
theorem witnessGammaEnc_valid : witnessGammaEnc.Valid := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    (fin_cases i <;> decide)

/-- `witnessWeakEnc` is a valid `Max-fSRTI` encoding. -/
theorem witnessWeakEnc_valid : witnessWeakEnc.Valid := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    (fin_cases i <;> decide)

/-- `witnessStrictEnc` is a valid `StrictEnc` encoding. -/
theorem witnessStrictEnc_valid : witnessStrictEnc.Valid := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun w i j hi hj hne => ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases w <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hne | (revert hi hj; decide)

/-- The underlying multigraph of `witnessStrictEnc` is genuinely a non-bipartite multigraph:
1. edges `0` and `1` are distinct parallel edges linking `{0, 1}`;
2. no 2-coloring `c : Fin witnessStrictEnc.1 → Bool` properly colors all edges (due to the odd
   3-cycle `0–1–2–0`). -/
theorem witnessStrictEnc_nonbipartite_multigraph :
    let G := (witnessStrictEnc.toInstance witnessStrictEnc_valid).graph
    let e₀ : Fin witnessStrictEnc.2.length := ⟨0, by decide⟩
    let e₁ : Fin witnessStrictEnc.2.length := ⟨1, by decide⟩
    let v₀ : Fin witnessStrictEnc.1 := ⟨0, by decide⟩
    let v₁ : Fin witnessStrictEnc.1 := ⟨1, by decide⟩
    e₀ ≠ e₁ ∧
    G.IsLink e₀ v₀ v₁ ∧
    G.IsLink e₁ v₀ v₁ ∧
    ¬ ∃ c : Fin witnessStrictEnc.1 → Bool, ∀ e u v, G.IsLink e u v → c u ≠ c v := by
  let G := (witnessStrictEnc.toInstance witnessStrictEnc_valid).graph
  let e₀ : Fin witnessStrictEnc.2.length := ⟨0, by decide⟩
  let e₁ : Fin witnessStrictEnc.2.length := ⟨1, by decide⟩
  let e₂ : Fin witnessStrictEnc.2.length := ⟨2, by decide⟩
  let e₃ : Fin witnessStrictEnc.2.length := ⟨3, by decide⟩
  let v₀ : Fin witnessStrictEnc.1 := ⟨0, by decide⟩
  let v₁ : Fin witnessStrictEnc.1 := ⟨1, by decide⟩
  let v₂ : Fin witnessStrictEnc.1 := ⟨2, by decide⟩
  have h0 : G.IsLink e₀ v₀ v₁ := witnessStrictEnc.toInstance_isLink witnessStrictEnc_valid e₀
  have h1 : G.IsLink e₁ v₀ v₁ := witnessStrictEnc.toInstance_isLink witnessStrictEnc_valid e₁
  have h2 : G.IsLink e₂ v₁ v₂ := witnessStrictEnc.toInstance_isLink witnessStrictEnc_valid e₂
  have h3 : G.IsLink e₃ v₀ v₂ := witnessStrictEnc.toInstance_isLink witnessStrictEnc_valid e₃
  refine ⟨by decide, h0, h1, ?_⟩
  rintro ⟨c, hc⟩
  have h01 : c v₀ ≠ c v₁ := hc e₀ v₀ v₁ h0
  have h12 : c v₁ ≠ c v₂ := hc e₂ v₁ v₂ h2
  have h02 : c v₀ ≠ c v₂ := hc e₃ v₀ v₂ h3
  cases hc0 : c v₀ <;> cases hc1 : c v₁ <;> cases hc2 : c v₂ <;> simp_all

/-- `witnessCritEnc` has nontrivial critical set `C = {0, 1}` of cardinality `2`. -/
theorem witnessCritEnc_critSet_card : witnessCritEnc.toCritSet.card = 2 := by
  decide

/-- Concrete critical matching `N₀` assigning weight `1` to edge `e₀ = (0, 1)` and `0` to all
other edges, saturating both critical vertices `{0, 1}`. -/
noncomputable def witnessCritN₀ : Fin witnessStrictEnc.2.length → ℝ :=
  fun i => if i.val = 0 then 1 else 0

/-- `witnessCritN₀` is a genuine critical fractional-matching for `witnessCritEnc`. -/
theorem witnessCritN₀_isCritical :
    IsCriticalMatching (witnessStrictEnc.toInstance witnessStrictEnc_valid).graph
      witnessCritEnc.toCritSet witnessCritN₀ := by
  let G := (witnessStrictEnc.toInstance witnessStrictEnc_valid).graph
  let e₀ : Fin witnessStrictEnc.2.length := ⟨0, by decide⟩
  have hload : ∀ v : Fin witnessStrictEnc.1, vertexLoad G witnessCritN₀ v =
      if v.val = 0 ∨ v.val = 1 then 1 else 0 := by
    intro v
    rw [vertexLoad_eq]
    have hinc0 : G.Inc e₀ v ↔ v.val = 0 ∨ v.val = 1 := by
      rw [witnessStrictEnc.toInstance_inc_iff witnessStrictEnc_valid e₀ v]
      change (0 == v.val || 1 == v.val) = true ↔ _
      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
      exact ⟨fun h => by omega, fun h => by omega⟩
    by_cases hv : v.val = 0 ∨ v.val = 1
    · have hmem0 : e₀ ∈ incEdges G v := (mem_incEdges G).mpr (hinc0.mpr hv)
      rw [Finset.sum_eq_single e₀]
      · simp [witnessCritN₀, e₀, hv]
      · intro b _ hne
        have hbn : b.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [witnessCritN₀, hbn]
      · intro hnot; exact absurd hmem0 hnot
    · simp only [hv, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb => ?_
      by_cases hb0 : b.val = 0
      · have hbe : b = e₀ := Fin.ext hb0
        subst hbe; exact absurd (hinc0.mp ((mem_incEdges G).mp hb)) hv
      · simp [witnessCritN₀, hb0]
  refine ⟨⟨fun i => by unfold witnessCritN₀; split_ifs <;> norm_num, fun v => ?_⟩, fun v hv => ?_⟩
  · change vertexLoad G witnessCritN₀ v ≤ 1
    rw [hload v]; split_ifs <;> norm_num
  · rw [isSaturated_iff]
    change vertexLoad G witnessCritN₀ v = 1
    rw [hload v]
    have hv01 : v.val = 0 ∨ v.val = 1 := by
      have hmem : witnessCritEnc.2.getD v.val false = true := (Finset.mem_filter.mp hv).2
      have hvlt : v.val < 4 := v.isLt
      interval_cases v.val <;> simp [witnessCritEnc] at hmem ⊢
    simp [hv01]

/-! ### Joint-Hypothesis Non-Vacuity Instantiations -/

/-- Joint non-vacuity witness for Lemma 1, Theorem 1 (`thm_maxsrti`), and `algMaxGammaSRTI`:
the polynomial-time algorithm produces a half-integral `γ`-stable `3/2`-approximate matching on
the concrete non-bipartite multigraph `witnessGammaEnc` with ties and `0 < γ < δ`. -/
theorem witness_maxGammaSRTI_inhabited :
    let I := witnessGammaEnc.toInstance witnessGammaEnc_valid
    let M := decodeHalfMatching witnessGammaEnc.2.length (algMaxGammaSRTI witnessGammaEnc)
    IsHalfMatching I.graph M ∧
    I.IsGammaStable M ∧
    (∀ N, I.IsGammaStable N → matchingSize N ≤ (3 / 2 : ℝ) * matchingSize M) ∧
    (∃ H, IsHalfMatching I.graph H ∧ I.IsGammaStable H ∧
      ∀ N, I.IsGammaStable N → matchingSize N ≤ matchingSize H) :=
  let h := algMaxGammaSRTI_sound witnessGammaEnc witnessGammaEnc_valid
  ⟨h.1, h.2.1, h.2.2,
    lemma1_exists_optimal_halfMatching_gammaStable_unconditional
      (witnessGammaEnc.toInstance witnessGammaEnc_valid)⟩

/-- Joint non-vacuity witness for Theorem 2 (`thm_maxsrtisimple`) and `algMaxSRTI` on the concrete
non-bipartite multigraph `witnessWeakEnc` with preference ties. -/
theorem witness_maxSRTI_inhabited :
    let I := witnessWeakEnc.toInstance witnessWeakEnc_valid
    let M := decodeHalfMatching witnessWeakEnc.2.length (algMaxSRTI witnessWeakEnc)
    IsHalfMatching I.graph M ∧
    I.IsWeaklyStable M ∧
    ∀ N, I.IsWeaklyStable N → matchingSize N ≤ (3 / 2 : ℝ) * matchingSize M :=
  algMaxSRTI_sound witnessWeakEnc witnessWeakEnc_valid

/-- Joint non-vacuity witness for Theorem 3 (`thm_maxpri`), Remark 3, and `algMaxPRI` on the
concrete non-bipartite multigraph `witnessStrictEnc`. -/
theorem witness_maxPRI_inhabited :
    let I := witnessStrictEnc.toInstance witnessStrictEnc_valid
    let M := decodeHalfMatching witnessStrictEnc.2.length (algMaxPRI witnessStrictEnc)
    IsHalfMatching I.graph M ∧
    I.IsExtraPopularNoSens4 M ∧
    I.IsExtraPopular M ∧
    I.IsPopularFractionalMatching M ∧
    I.IsPopularMixedMatching M ∧
    ∀ N, I.IsBarelyDefendableNoSens3 N → matchingSize N ≤ matchingSize M :=
  algMaxPRI_sound witnessStrictEnc witnessStrictEnc_valid

/-- Joint non-vacuity witness for Theorem 4 (`thm_popcrit`) and `algCritPRI` on `witnessCritEnc`
(`|C| = 2`): certifies that `algCritPRI witnessCritEnc` succeeds (`some out`) and decodes to a
half-integral extra-popular (hence popular) critical fractional-matching. -/
theorem witness_critPRI_inhabited :
    let I := witnessStrictEnc.toInstance witnessStrictEnc_valid
    let C := witnessCritEnc.toCritSet
    ∃ out : List ℕ,
      algCritPRI witnessCritEnc = some out ∧
      let M := decodeHalfMatching witnessStrictEnc.2.length out
      IsHalfMatching I.graph M ∧
      I.IsExtraPopularCritical C M ∧
      I.IsPopularCritical C M := by
  have hsome : (algCritPRI witnessCritEnc).isSome = true :=
    (algCritPRI_isSome_iff witnessCritEnc witnessStrictEnc_valid).mpr
      ⟨witnessCritN₀, witnessCritN₀_isCritical⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨out, hout⟩
  exact ⟨out, hout, algCritPRI_sound witnessCritEnc witnessStrictEnc_valid hout⟩

/-- Joint non-vacuity witness for Corollary 1 (`MaxW-fPRI`) and `algMaxWeightPRI` on the concrete
weighted non-bipartite multigraph `witnessWeightedEnc`. -/
theorem witness_maxWeightPRI_inhabited :
    let I := witnessStrictEnc.toInstance witnessStrictEnc_valid
    let ω := witnessWeightedEnc.toWeightR
    let M := decodeHalfMatching witnessStrictEnc.2.length (algMaxWeightPRI witnessWeightedEnc)
    IsHalfMatching I.graph M ∧
    I.IsExtraPopularMaxWeight ω M ∧
    I.IsPopularMaxWeight ω M :=
  algMaxWeightPRI_sound witnessWeightedEnc witnessStrictEnc_valid

end Papers.arxiv_2409_16173
