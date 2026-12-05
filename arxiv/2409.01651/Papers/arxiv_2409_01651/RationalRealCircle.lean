module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.RationalRealIntervals

import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values

/-!
# Real Circle Identification in `realComponentRG`

Identifies the eastward real darts `srcEastDart r` along `ℝP¹` inside `(realFullRG Φ).D`, proves
that both endpoints of every real interval match `Φ.vertexTarget` (for both `StrictMono` and
`StrictAnti` real covering sections), shows that all `srcEastDart r` form a single cyclic chain
inside one connected component `realComponentRG Φ (Φ.srcEastDart 0)`, and proves that every
`conjD`-fixed upper dart of `realComponentRG Φ (Φ.srcEastDart 0)` equals `srcEastDart r` for a
unique `r : Fin (Φ.numSrcCrits + 1)` (`arXiv:2409.01651v1`, Section 3), under standard Lean
axioms.
-/

public noncomputable section

namespace Papers.arxiv_2409_01651

open Complex Equiv Equiv.Perm Filter Finset Function Metric OnePoint Set Topology TauCeti
open TauCeti.RiemannSurface

namespace RealHolomorphicCover

variable (Φ : RealHolomorphicCover)

/-! ### 1. Eastward Real Darts and Source Endpoint Limits -/

/-- Canonical eastward real dart in `realFullRG Φ` corresponding to source interval
`srcIntervalSet r`. -/
@[expose] def srcEastDart (r : Fin (Φ.numSrcCrits + 1)) : (realFullRG Φ).D :=
  ⟨((Φ.inUpperSheet (Φ.srcTargetSheet r), Φ.srcTargetSheet r, .real (Φ.srcTargetIdx r)) :
    Φ.slitSphereRG.D), rfl⟩

theorem srcEastDart_def (r : Fin (Φ.numSrcCrits + 1)) :
    Φ.srcEastDart r =
      ⟨((Φ.inUpperSheet (Φ.srcTargetSheet r), Φ.srcTargetSheet r, .real (Φ.srcTargetIdx r)) :
        Φ.slitSphereRG.D), rfl⟩ := rfl

theorem slitConjD_srcEastDart (r : Fin (Φ.numSrcCrits + 1)) :
    Φ.slitConjD (Φ.srcEastDart r).1 = (Φ.srcEastDart r).1 :=
  (Φ.slitConjD_eq_self_iff _ _ _).mpr ⟨Φ.srcTargetIdx r, rfl, Φ.realGluePerm_srcTarget r⟩

theorem slitInUpper_srcEastDart (r : Fin (Φ.numSrcCrits + 1)) :
    Φ.slitInUpper (Φ.srcEastDart r).1 = true := by
  change (if Φ.inUpperSheet (Φ.srcTargetSheet r) then Φ.inUpperSheet (Φ.srcTargetSheet r)
    else !Φ.inUpperSheet (Φ.srcTargetSheet r)) = true
  cases Φ.inUpperSheet (Φ.srcTargetSheet r) <;> rfl

/-- Left endpoint on `OnePoint ℂ` of the source interval `srcIntervalSet r`. -/
@[expose] def srcLeftEndpoint (r : Fin (Φ.numSrcCrits + 1)) : OnePoint ℂ :=
  if _ : r.1 = 0 then ∞ else (((Φ.srcVal ⟨r.1 - 1, by omega⟩).1 : ℂ) : OnePoint ℂ)

/-- Right endpoint on `OnePoint ℂ` of the source interval `srcIntervalSet r`. -/
@[expose] def srcRightEndpoint (r : Fin (Φ.numSrcCrits + 1)) : OnePoint ℂ :=
  if hK : r.1 < Φ.numSrcCrits then (((Φ.srcVal ⟨r.1, hK⟩).1 : ℂ) : OnePoint ℂ) else ∞

theorem srcLeftEndpoint_zero : Φ.srcLeftEndpoint 0 = ∞ := by simp [srcLeftEndpoint]

theorem srcLeftEndpoint_succ (k : Fin Φ.numSrcCrits) :
    Φ.srcLeftEndpoint ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩ =
      (((Φ.srcVal k).1 : ℂ) : OnePoint ℂ) := by
  simp [srcLeftEndpoint]

theorem srcRightEndpoint_lt {r : Fin (Φ.numSrcCrits + 1)} (hK : r.1 < Φ.numSrcCrits) :
    Φ.srcRightEndpoint r = (((Φ.srcVal ⟨r.1, hK⟩).1 : ℂ) : OnePoint ℂ) := by
  simp [srcRightEndpoint, hK]

theorem srcRightEndpoint_last :
    Φ.srcRightEndpoint ⟨Φ.numSrcCrits, Nat.lt_add_one _⟩ = ∞ := by
  simp [srcRightEndpoint]

private theorem realIntervalSet_tendsto_left_endpoints (j : Fin (Φ.numRealVals + 1)) :
    (j.1 = 0 → ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ Φ.realIntervalSet 0) ∧
      (∀ t, g t = -t⁻¹) ∧ Tendsto g (𝓝[>] 0) atBot) ∧
    (∀ m : Fin Φ.numRealVals, j.1 = m.1 + 1 →
      ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ Φ.realIntervalSet j) ∧
        (∀ t, g t = (Φ.realVal m).1 + t) ∧ Tendsto g (𝓝[>] 0) (𝓝[>] (Φ.realVal m).1)) := by
  refine ⟨fun _ ↦ ⟨fun t ↦ -t⁻¹, ?_, fun _ ↦ rfl, ?_⟩, fun m hm ↦ ⟨fun t ↦ (Φ.realVal m).1 + t,
    ?_, fun _ ↦ rfl, ?_⟩⟩
  · let x₀ := (Φ.realVal ⟨0, by have := Φ.two_le_numRealVals; omega⟩).1
    obtain ⟨δ, hδ, hlt⟩ : ∃ δ > (0 : ℝ), δ < (|x₀| + 1)⁻¹ :=
      ⟨(|x₀| + 1)⁻¹ / 2, by positivity, half_lt_self (inv_pos.mpr (by positivity))⟩
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [Φ.realIntervalSet_def, dite_eq_left (Fin.val_zero _), Set.mem_Iio]
    have hi : |x₀| + 1 < t⁻¹ := (lt_inv_comm₀ ht.1 (by positivity)).mp (ht.2.trans hlt)
    linarith [neg_abs_le x₀]
  · rw [tendsto_atBot]; intro b
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (by positivity : 0 < |b| + 1))] with t ht
    have hi : |b| + 1 < t⁻¹ := (lt_inv_comm₀ ht.1 (by positivity)).mp ht.2
    linarith [neg_abs_le b]
  · let gap : ℝ := if h : m.1 + 1 < Φ.numRealVals then
      (Φ.realVal ⟨m.1 + 1, h⟩).1 - (Φ.realVal m).1 else 1
    have hgap : 0 < gap := by
      dsimp only [gap]; split_ifs with h
      · exact sub_pos.mpr (Φ.realVal.strictMono (Fin.mk_lt_mk.mpr (by omega)))
      · norm_num
    filter_upwards [Ioo_mem_nhdsGT hgap] with t ht
    rw [Φ.realIntervalSet_def, dite_eq_right (by omega)]
    by_cases hK : j.1 < Φ.numRealVals
    · rw [dite_eq_left hK]
      have hg_eq : gap = (Φ.realVal ⟨j.1, hK⟩).1 - (Φ.realVal m).1 := by
        dsimp only [gap]; rw [dite_eq_left (by omega : m.1 + 1 < Φ.numRealVals)]
        exact congrArg (fun k : Fin Φ.numRealVals ↦ (Φ.realVal k).1 - (Φ.realVal m).1)
          (Fin.ext (by dsimp only; omega))
      have hm_eq : (⟨j.1 - 1, by omega⟩ : Fin Φ.numRealVals) = m := Fin.ext (by dsimp only; omega)
      rw [hm_eq]; exact ⟨by linarith [ht.1], by linarith [ht.2, hg_eq]⟩
    · rw [dite_eq_right hK, Set.mem_Ioi,
        show (⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩ : Fin Φ.numRealVals) = m
          from Fin.ext (by dsimp only; have := m.2; omega)]
      linarith [ht.1]
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun t : ℝ ↦ (Φ.realVal m).1 + t) 0 :=
        continuousAt_const.add continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
        show (Φ.realVal m).1 < (Φ.realVal m).1 + t by linarith

private theorem realIntervalSet_tendsto_right_endpoints (j : Fin (Φ.numRealVals + 1)) :
    (∀ m : Fin Φ.numRealVals, j.1 = m.1 →
      ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ Φ.realIntervalSet j) ∧
        (∀ t, g t = (Φ.realVal m).1 - t) ∧ Tendsto g (𝓝[>] 0) (𝓝[<] (Φ.realVal m).1)) ∧
    (j.1 = Φ.numRealVals → ∃ g : ℝ → ℝ,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ Φ.realIntervalSet j) ∧
      (∀ t, g t = t⁻¹) ∧ Tendsto g (𝓝[>] 0) atTop) := by
  refine ⟨fun m hm ↦ ⟨fun t ↦ (Φ.realVal m).1 - t, ?_, fun _ ↦ rfl, ?_⟩,
    fun hj ↦ ⟨fun t ↦ t⁻¹, ?_, fun _ ↦ rfl, ?_⟩⟩
  · let gap : ℝ := if h : 0 < m.1 then (Φ.realVal m).1 - (Φ.realVal ⟨m.1 - 1, by omega⟩).1 else 1
    have hgap : 0 < gap := by
      dsimp only [gap]; split_ifs with h
      · exact sub_pos.mpr (Φ.realVal.strictMono (Fin.mk_lt_mk.mpr (by omega)))
      · norm_num
    filter_upwards [Ioo_mem_nhdsGT hgap] with t ht
    rw [Φ.realIntervalSet_def]; by_cases h0 : j.1 = 0
    · rw [dite_eq_left h0, Set.mem_Iio,
        show (⟨0, by have := Φ.two_le_numRealVals; omega⟩ : Fin Φ.numRealVals) = m
          from Fin.ext (by dsimp only; omega)]
      linarith [ht.1]
    · rw [dite_eq_right h0, dite_eq_left (by omega : j.1 < Φ.numRealVals)]
      have hg_eq : gap = (Φ.realVal m).1 - (Φ.realVal ⟨j.1 - 1, by omega⟩).1 := by
        dsimp only [gap]; rw [dite_eq_left (by omega : 0 < m.1)]
        exact congrArg (fun k : Fin Φ.numRealVals ↦ (Φ.realVal m).1 - (Φ.realVal k).1)
          (Fin.ext (by dsimp only; omega))
      have hm_eq : (⟨j.1, by omega⟩ : Fin Φ.numRealVals) = m := Fin.ext hm
      rw [hm_eq]; exact ⟨by linarith [ht.2, hg_eq], by linarith [ht.1]⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun t : ℝ ↦ (Φ.realVal m).1 - t) 0 :=
        continuousAt_const.sub continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
        show (Φ.realVal m).1 - t < (Φ.realVal m).1 by linarith
  · let x₀ := (Φ.realVal ⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩).1
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (by positivity : 0 < |x₀| + 1))] with t ht
    rw [Φ.realIntervalSet_def, dite_eq_right (by have := Φ.two_le_numRealVals; omega),
      dite_eq_right (by omega), Set.mem_Ioi]
    have hi : |x₀| + 1 < t⁻¹ := (lt_inv_comm₀ ht.1 (by positivity)).mp ht.2
    linarith [le_abs_self x₀]
  · exact tendsto_inv_nhdsGT_zero

private theorem tendsto_srcLeftEndpoint_of_hsmall {r : Fin (Φ.numSrcCrits + 1)}
    (G : ℝ → OnePoint ℂ)
    (hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u ∈ Φ.srcIntervalSet r, G t = (((u : ℝ) : ℂ) : OnePoint ℂ))
    (hsmall : ∀ x ∈ Φ.srcIntervalSet r, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ u ∈ Φ.srcIntervalSet r, u < x ∧ G t = (((u : ℝ) : ℂ) : OnePoint ℂ)) :
    Tendsto G (𝓝[>] 0) (𝓝 (Φ.srcLeftEndpoint r)) := by
  rw [srcLeftEndpoint]; split_ifs with h0
  · rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    intro C ⟨_, hC⟩
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : ℂ)
    let x₀ : ℝ := min ((Φ.srcVal ⟨0, by have := Φ.two_le_numSrcCrits; omega⟩).1 - 1) (-|R| - 1)
    have hx₀ : x₀ ∈ Φ.srcIntervalSet r := by
      rw [Φ.srcIntervalSet_def, dite_eq_left h0, Set.mem_Iio]
      linarith [min_le_left
        ((Φ.srcVal ⟨0, by have := Φ.two_le_numSrcCrits; omega⟩).1 - 1) (-|R| - 1)]
    filter_upwards [hsmall x₀ hx₀] with t ⟨u, _, hlt, hGt⟩
    rw [hGt]; refine Or.inl ⟨(u : ℂ), fun hCmem ↦ ?_, rfl⟩
    have hnorm : ‖((u : ℝ) : ℂ)‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hCmem
    have hu_lt : u < -|R| - 1 := lt_of_lt_of_le hlt (min_le_right _ _)
    have habs : |R| + 1 < |u| := by linarith [neg_le_abs u]
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm; linarith [le_abs_self R]
  · let a := (Φ.srcVal ⟨r.1 - 1, by omega⟩).1
    let uFun (t : ℝ) : ℝ := (OnePoint.affineChart (G t)).re
    have hre : Tendsto uFun (𝓝[>] 0) (𝓝 a) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let x₀ : ℝ := if hK : r.1 < Φ.numSrcCrits then min (a + ε / 2)
        ((a + (Φ.srcVal ⟨r.1, hK⟩).1) / 2) else a + ε / 2
      have hx₀ : x₀ ∈ Φ.srcIntervalSet r := by
        dsimp only [x₀]; split_ifs with hK
        · rw [Φ.srcIntervalSet_def, dite_eq_right h0, dite_eq_left hK]
          have hlt : a < (Φ.srcVal ⟨r.1, hK⟩).1 :=
            Φ.srcVal.strictMono (Fin.mk_lt_mk.mpr (by omega))
          exact ⟨lt_min (by linarith) (by linarith),
            lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
        · have hr_eq : (⟨r.1 - 1, by omega⟩ : Fin Φ.numSrcCrits) =
              ⟨Φ.numSrcCrits - 1, by have := Φ.two_le_numSrcCrits; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [Φ.srcIntervalSet_def, dite_eq_right h0, dite_eq_right hK, Set.mem_Ioi, ← hr_eq]
          change a < a + ε / 2; linarith
      filter_upwards [hsmall x₀ hx₀] with t ⟨u, huI, hlt, hGt⟩
      have hu_eq : uFun t = u := by simp [uFun, hGt]
      have ha_lt : a < u := by
        rw [Φ.srcIntervalSet_def, dite_eq_right h0] at huI
        by_cases hK : r.1 < Φ.numSrcCrits
        · rw [dite_eq_left hK] at huI; exact huI.1
        · have hr_eq : (⟨r.1 - 1, by omega⟩ : Fin Φ.numSrcCrits) =
              ⟨Φ.numSrcCrits - 1, by have := Φ.two_le_numSrcCrits; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [dite_eq_right hK, Set.mem_Ioi, ← hr_eq] at huI; exact huI
      have hx₀_le : x₀ ≤ a + ε / 2 := by
        dsimp only [x₀]; split_ifs; exacts [min_le_left _ _, le_rfl]
      rw [Real.dist_eq, hu_eq, abs_of_pos (sub_pos.mpr ha_lt)]; linarith
    have hcomp :=
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.comp hre
    refine hcomp.congr' ?_
    filter_upwards [hmem] with t ⟨u, _, hGt⟩
    have hu_eq : uFun t = u := by simp [uFun, hGt]
    simp only [Function.comp_apply, hu_eq, hGt]

private theorem tendsto_srcRightEndpoint_of_hbig {r : Fin (Φ.numSrcCrits + 1)}
    (G : ℝ → OnePoint ℂ)
    (hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u ∈ Φ.srcIntervalSet r, G t = (((u : ℝ) : ℂ) : OnePoint ℂ))
    (hbig : ∀ x ∈ Φ.srcIntervalSet r, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ u ∈ Φ.srcIntervalSet r, x < u ∧ G t = (((u : ℝ) : ℂ) : OnePoint ℂ)) :
    Tendsto G (𝓝[>] 0) (𝓝 (Φ.srcRightEndpoint r)) := by
  rw [srcRightEndpoint]; split_ifs with hK
  · let b := (Φ.srcVal ⟨r.1, hK⟩).1
    let uFun (t : ℝ) : ℝ := (OnePoint.affineChart (G t)).re
    have hre : Tendsto uFun (𝓝[>] 0) (𝓝 b) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let x₀ : ℝ := if h0 : r.1 = 0 then max (b - ε / 2) (b - 1) else
        max (b - ε / 2) (((Φ.srcVal ⟨r.1 - 1, by omega⟩).1 + b) / 2)
      have hx₀ : x₀ ∈ Φ.srcIntervalSet r := by
        dsimp only [x₀]; split_ifs with h0
        · rw [Φ.srcIntervalSet_def, dite_eq_left h0, Set.mem_Iio,
            show (⟨0, by have := Φ.two_le_numSrcCrits; omega⟩ : Fin Φ.numSrcCrits) = ⟨r.1, hK⟩
              from Fin.ext (by dsimp only; omega)]
          exact max_lt (by linarith) (by linarith)
        · have hlt : (Φ.srcVal ⟨r.1 - 1, by omega⟩).1 < b :=
            Φ.srcVal.strictMono (Fin.mk_lt_mk.mpr (by omega))
          rw [Φ.srcIntervalSet_def, dite_eq_right h0, dite_eq_left hK]
          exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
            max_lt (by linarith) (by linarith)⟩
      filter_upwards [hbig x₀ hx₀] with t ⟨u, huI, hlt, hGt⟩
      have hu_eq : uFun t = u := by simp [uFun, hGt]
      have hub_lt : u < b := by
        rw [Φ.srcIntervalSet_def] at huI; by_cases h0 : r.1 = 0
        · rw [dite_eq_left h0, Set.mem_Iio] at huI
          rwa [show (⟨0, by have := Φ.two_le_numSrcCrits; omega⟩ : Fin Φ.numSrcCrits) = ⟨r.1, hK⟩
            from Fin.ext (by dsimp only; omega)] at huI
        · rw [dite_eq_right h0, dite_eq_left hK] at huI; exact huI.2
      have hx₀_ge : b - ε / 2 ≤ x₀ := by
        dsimp only [x₀]; split_ifs <;> exact le_max_left _ _
      rw [Real.dist_eq, hu_eq, abs_of_neg (sub_neg.mpr hub_lt)]; linarith
    have hcomp :=
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.comp hre
    refine hcomp.congr' ?_
    filter_upwards [hmem] with t ⟨u, _, hGt⟩
    have hu_eq : uFun t = u := by simp [uFun, hGt]
    simp only [Function.comp_apply, hu_eq, hGt]
  · rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    intro C ⟨_, hC⟩
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : ℂ)
    let x₀ : ℝ := max
      ((Φ.srcVal ⟨Φ.numSrcCrits - 1, by have := Φ.two_le_numSrcCrits; omega⟩).1 + 1) (|R| + 1)
    have h0r : r.1 ≠ 0 := by have := Φ.two_le_numSrcCrits; omega
    have hx₀ : x₀ ∈ Φ.srcIntervalSet r := by
      rw [Φ.srcIntervalSet_def, dite_eq_right h0r, dite_eq_right hK, Set.mem_Ioi]
      linarith [le_max_left
        ((Φ.srcVal ⟨Φ.numSrcCrits - 1, by have := Φ.two_le_numSrcCrits; omega⟩).1 + 1) (|R| + 1)]
    filter_upwards [hbig x₀ hx₀] with t ⟨u, _, hlt, hGt⟩
    rw [hGt]; refine Or.inl ⟨(u : ℂ), fun hCmem ↦ ?_, rfl⟩
    have hnorm : ‖((u : ℝ) : ℂ)‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hCmem
    have hu_gt : |R| + 1 < u := lt_of_le_of_lt (le_max_right _ _) hlt
    have habs : |R| + 1 < |u| := lt_of_lt_of_le hu_gt (le_abs_self _)
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm; linarith [le_abs_self R]

private theorem hsmall_of_left_mono {r : Fin (Φ.numSrcCrits + 1)}
    (hm : Φ.inUpperSheet (Φ.srcTargetSheet r) = true) {g₀ : ℝ → ℝ} (G : ℝ → OnePoint ℂ)
    (hg_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r))
    (hG_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r),
      G t = (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ))
    (hg_left : (Tendsto g₀ (𝓝[>] 0) atBot) ∨
      (∃ a : ℝ, (∀ y : Φ.realIntervalSet (Φ.srcTargetIdx r), a < y.1) ∧
        Tendsto g₀ (𝓝[>] 0) (𝓝[>] a))) :
    ∀ x ∈ Φ.srcIntervalSet r, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ u ∈ Φ.srcIntervalSet r, u < x ∧ G t = (((u : ℝ) : ℂ) : OnePoint ℂ) := fun x hx ↦ by
  obtain ⟨y₀, rfl⟩ := (Φ.liftSrcInterval_surj_and_mono r).1 x hx
  have hmono := (Φ.liftSrcInterval_surj_and_mono r).2.1 hm
  rcases hg_left with hbot | ⟨a, ha_lt, ha_tend⟩
  · filter_upwards [hg_mem, hG_eq, hbot.eventually_lt_atBot y₀.1] with t ht hGt hlt
    exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
      hmono (Subtype.mk_lt_mk.mpr hlt), hGt ht⟩
  · filter_upwards [hg_mem, hG_eq, ha_tend.eventually (Ioo_mem_nhdsGT (ha_lt y₀))]
      with t ht hGt hlt
    exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
      hmono (Subtype.mk_lt_mk.mpr hlt.2), hGt ht⟩

private theorem hbig_of_right_mono {r : Fin (Φ.numSrcCrits + 1)}
    (hm : Φ.inUpperSheet (Φ.srcTargetSheet r) = true) {g₀ : ℝ → ℝ} (G : ℝ → OnePoint ℂ)
    (hg_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r))
    (hG_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r),
      G t = (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ))
    (hg_right : (Tendsto g₀ (𝓝[>] 0) atTop) ∨
      (∃ b : ℝ, (∀ y : Φ.realIntervalSet (Φ.srcTargetIdx r), y.1 < b) ∧
        Tendsto g₀ (𝓝[>] 0) (𝓝[<] b))) :
    ∀ x ∈ Φ.srcIntervalSet r, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ u ∈ Φ.srcIntervalSet r, x < u ∧ G t = (((u : ℝ) : ℂ) : OnePoint ℂ) := fun x hx ↦ by
  obtain ⟨y₀, rfl⟩ := (Φ.liftSrcInterval_surj_and_mono r).1 x hx
  have hmono := (Φ.liftSrcInterval_surj_and_mono r).2.1 hm
  rcases hg_right with htop | ⟨b, hb_gt, hb_tend⟩
  · filter_upwards [hg_mem, hG_eq, htop.eventually_gt_atTop y₀.1] with t ht hGt hgt
    exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
      hmono (Subtype.mk_lt_mk.mpr hgt), hGt ht⟩
  · filter_upwards [hg_mem, hG_eq, hb_tend.eventually (Ioo_mem_nhdsLT (hb_gt y₀))]
      with t ht hGt hgt
    exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
      hmono (Subtype.mk_lt_mk.mpr hgt.1), hGt ht⟩

private theorem hsmall_of_right_anti {r : Fin (Φ.numSrcCrits + 1)}
    (ha : Φ.inUpperSheet (Φ.srcTargetSheet r) = false) {g₀ : ℝ → ℝ} (G : ℝ → OnePoint ℂ)
    (hg_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r))
    (hG_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r),
      G t = (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ))
    (hg_right : (Tendsto g₀ (𝓝[>] 0) atTop) ∨
      (∃ b : ℝ, (∀ y : Φ.realIntervalSet (Φ.srcTargetIdx r), y.1 < b) ∧
        Tendsto g₀ (𝓝[>] 0) (𝓝[<] b))) :
    ∀ x ∈ Φ.srcIntervalSet r, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ u ∈ Φ.srcIntervalSet r, u < x ∧ G t = (((u : ℝ) : ℂ) : OnePoint ℂ) := fun x hx ↦ by
  obtain ⟨y₀, rfl⟩ := (Φ.liftSrcInterval_surj_and_mono r).1 x hx
  have hanti := (Φ.liftSrcInterval_surj_and_mono r).2.2 ha
  rcases hg_right with htop | ⟨b, hb_gt, hb_tend⟩
  · filter_upwards [hg_mem, hG_eq, htop.eventually_gt_atTop y₀.1] with t ht hGt hgt
    exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
      hanti (Subtype.mk_lt_mk.mpr hgt), hGt ht⟩
  · filter_upwards [hg_mem, hG_eq, hb_tend.eventually (Ioo_mem_nhdsLT (hb_gt y₀))]
      with t ht hGt hgt
    exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
      hanti (Subtype.mk_lt_mk.mpr hgt.1), hGt ht⟩

private theorem hbig_of_left_anti {r : Fin (Φ.numSrcCrits + 1)}
    (ha : Φ.inUpperSheet (Φ.srcTargetSheet r) = false) {g₀ : ℝ → ℝ} (G : ℝ → OnePoint ℂ)
    (hg_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r))
    (hG_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r),
      G t = (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ))
    (hg_left : (Tendsto g₀ (𝓝[>] 0) atBot) ∨
      (∃ a : ℝ, (∀ y : Φ.realIntervalSet (Φ.srcTargetIdx r), a < y.1) ∧
        Tendsto g₀ (𝓝[>] 0) (𝓝[>] a))) :
    ∀ x ∈ Φ.srcIntervalSet r, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ u ∈ Φ.srcIntervalSet r, x < u ∧ G t = (((u : ℝ) : ℂ) : OnePoint ℂ) := fun x hx ↦ by
  obtain ⟨y₀, rfl⟩ := (Φ.liftSrcInterval_surj_and_mono r).1 x hx
  have hanti := (Φ.liftSrcInterval_surj_and_mono r).2.2 ha
  rcases hg_left with hbot | ⟨a, ha_lt, ha_tend⟩
  · filter_upwards [hg_mem, hG_eq, hbot.eventually_lt_atBot y₀.1] with t ht hGt hlt
    exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
      hanti (Subtype.mk_lt_mk.mpr hlt), hGt ht⟩
  · filter_upwards [hg_mem, hG_eq, ha_tend.eventually (Ioo_mem_nhdsGT (ha_lt y₀))]
      with t ht hGt hlt
    exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
      hanti (Subtype.mk_lt_mk.mpr hlt.2), hGt ht⟩

private theorem lowerBound_of_realIntervalSet_eq_succ {j : Fin (Φ.numRealVals + 1)}
    {m : Fin Φ.numRealVals} (hm : j.1 = m.1 + 1) (y : Φ.realIntervalSet j) :
    (Φ.realVal m).1 < y.1 := by
  let v : ℝ := y.1
  have hv : v ∈ Φ.realIntervalSet j := y.2
  rw [Φ.realIntervalSet_def, dite_eq_right (by omega)] at hv
  by_cases hK : j.1 < Φ.numRealVals
  · rw [dite_eq_left hK] at hv
    rw [show m = ⟨j.1 - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hv.1
  · rw [dite_eq_right hK, Set.mem_Ioi] at hv
    rw [show m = ⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩
      from Fin.ext (by dsimp only; have := m.2; omega)]
    exact hv

private theorem upperBound_of_realIntervalSet_eq {j : Fin (Φ.numRealVals + 1)}
    {m : Fin Φ.numRealVals} (hm : j.1 = m.1) (y : Φ.realIntervalSet j) :
    y.1 < (Φ.realVal m).1 := by
  let v : ℝ := y.1
  have hv : v ∈ Φ.realIntervalSet j := y.2
  rw [Φ.realIntervalSet_def] at hv; by_cases h0 : j.1 = 0
  · rw [dite_eq_left h0, Set.mem_Iio] at hv
    rw [show m = ⟨0, by have := Φ.two_le_numRealVals; omega⟩
      from Fin.ext (by dsimp only; omega)]
    exact hv
  · rw [dite_eq_right h0, dite_eq_left (by omega : j.1 < Φ.numRealVals)] at hv
    rw [show m = ⟨j.1, by omega⟩ from Fin.ext hm.symm]; exact hv.2

private theorem tendsto_realDart_true (r : Fin (Φ.numSrcCrits + 1)) :
    ∃ g : ℝ → OnePoint ℂ,
      Tendsto g (𝓝[>] 0) (𝓝 (Φ.vertexTarget (Φ.slitSphereRG.vertexOf
        ((true, Φ.srcTargetSheet r, .real (Φ.srcTargetIdx r)) : Φ.slitSphereRG.D)))) ∧
      (Φ.inUpperSheet (Φ.srcTargetSheet r) = true →
        Tendsto g (𝓝[>] 0) (𝓝 (Φ.srcLeftEndpoint r))) ∧
      (Φ.inUpperSheet (Φ.srcTargetSheet r) = false →
        Tendsto g (𝓝[>] 0) (𝓝 (Φ.srcRightEndpoint r))) := by
  classical
  let j := Φ.srcTargetIdx r; let s := Φ.srcTargetSheet r
  by_cases h0 : j.1 = 0
  · obtain ⟨g₀, hg₀_mem, hg_eq, hg_bot⟩ := (realIntervalSet_tendsto_left_endpoints Φ j).1 h0
    have hj0 : Φ.srcTargetIdx r = 0 := Fin.ext h0
    have hg_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r) := by
      rw [hj0]; exact hg₀_mem
    let g : ℝ → OnePoint ℂ := fun t ↦ if ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r) then
      (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ) else ∞
    have hg_dite : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r),
        g t = (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ) :=
      Filter.Eventually.of_forall fun t ht ↦ by dsimp only [g]; rw [dite_eq_left ht]
    have hg_pt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ u ∈ Φ.srcIntervalSet r, g t = (((u : ℝ) : ℂ) : OnePoint ℂ) := by
      filter_upwards [hg_mem] with t ht
      exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
        by dsimp only [g]; rw [dite_eq_left ht]⟩
    have hg_lift : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ hr : -t⁻¹ ∈ Φ.realIntervalSet 0,
        g t = Φ.liftRealStrip 0 s ⟨((-t⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩ := by
      filter_upwards [hg_mem] with t ht
      have hr : -t⁻¹ ∈ Φ.realIntervalSet 0 := by rw [← hg_eq t, ← hj0]; exact ht
      refine ⟨hr, ?_⟩
      dsimp only [g]; rw [dite_eq_left ht]
      rw [← (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).1]
      have hsub : ∀ (k : Fin (Φ.numRealVals + 1)) (_ : k = 0)
          (ht' : g₀ t ∈ Φ.realIntervalSet k),
          Φ.liftRealStrip k s ⟨(g₀ t : ℂ), Φ.coe_mem_realStrip_of_mem ht'⟩ =
          Φ.liftRealStrip 0 s ⟨((-t⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩ := by
        rintro k rfl ht'
        exact congrArg (Φ.liftRealStrip 0 s) (Subtype.ext (by simp [hg_eq t]))
      exact hsub (Φ.srcTargetIdx r) hj0 ht
    refine ⟨g, (Φ.vertexTarget_tendsto_of_realDart_true (s := s) (j := j)).1 h0 g hg_lift,
      fun hm ↦ tendsto_srcLeftEndpoint_of_hsmall Φ g hg_pt
        (hsmall_of_left_mono Φ hm g hg_mem hg_dite (Or.inl hg_bot)),
      fun ha ↦ tendsto_srcRightEndpoint_of_hbig Φ g hg_pt
        (hbig_of_left_anti Φ ha g hg_mem hg_dite (Or.inl hg_bot))⟩
  · let m : Fin Φ.numRealVals := ⟨j.1 - 1, by omega⟩
    have hm_eq : j.1 = m.1 + 1 := by dsimp [m]; omega
    obtain ⟨g₀, hg₀_mem, hg_eq, hg_nhds⟩ := (realIntervalSet_tendsto_left_endpoints Φ j).2 m hm_eq
    have hg_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r) := hg₀_mem
    let g : ℝ → OnePoint ℂ := fun t ↦ if ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r) then
      (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ) else ∞
    have hg_dite : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r),
        g t = (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ) :=
      Filter.Eventually.of_forall fun t ht ↦ by dsimp only [g]; rw [dite_eq_left ht]
    have hg_pt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ u ∈ Φ.srcIntervalSet r, g t = (((u : ℝ) : ℂ) : OnePoint ℂ) := by
      filter_upwards [hg_mem] with t ht
      exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
        by dsimp only [g]; rw [dite_eq_left ht]⟩
    have hg_lift : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ hr : (Φ.realVal m).1 + t ∈ Φ.realIntervalSet j,
          g t = Φ.liftRealStrip j s
            ⟨(((Φ.realVal m).1 + t : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩ := by
      filter_upwards [hg_mem] with t ht
      have hr : (Φ.realVal m).1 + t ∈ Φ.realIntervalSet j := by rw [← hg_eq t]; exact ht
      refine ⟨hr, ?_⟩
      dsimp only [g]; rw [dite_eq_left ht]
      rw [← (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).1]
      exact congrArg (Φ.liftRealStrip j s) (Subtype.ext (by simp [hg_eq t]))
    have hleft : (Tendsto g₀ (𝓝[>] 0) atBot) ∨
        (∃ a : ℝ, (∀ y : Φ.realIntervalSet (Φ.srcTargetIdx r), a < y.1) ∧
          Tendsto g₀ (𝓝[>] 0) (𝓝[>] a)) :=
      Or.inr ⟨(Φ.realVal m).1,
        fun y ↦ lowerBound_of_realIntervalSet_eq_succ Φ hm_eq y, hg_nhds⟩
    refine ⟨g, (Φ.vertexTarget_tendsto_of_realDart_true (s := s) (j := j)).2 m hm_eq g hg_lift,
      fun hm ↦ tendsto_srcLeftEndpoint_of_hsmall Φ g hg_pt
        (hsmall_of_left_mono Φ hm g hg_mem hg_dite hleft),
      fun ha ↦ tendsto_srcRightEndpoint_of_hbig Φ g hg_pt
        (hbig_of_left_anti Φ ha g hg_mem hg_dite hleft)⟩

private theorem tendsto_realDart_false (r : Fin (Φ.numSrcCrits + 1)) :
    ∃ g : ℝ → OnePoint ℂ,
      Tendsto g (𝓝[>] 0) (𝓝 (Φ.vertexTarget (Φ.slitSphereRG.vertexOf
        ((false, Φ.srcTargetSheet r, .real (Φ.srcTargetIdx r)) : Φ.slitSphereRG.D)))) ∧
      (Φ.inUpperSheet (Φ.srcTargetSheet r) = true →
        Tendsto g (𝓝[>] 0) (𝓝 (Φ.srcRightEndpoint r))) ∧
      (Φ.inUpperSheet (Φ.srcTargetSheet r) = false →
        Tendsto g (𝓝[>] 0) (𝓝 (Φ.srcLeftEndpoint r))) := by
  classical
  let j := Φ.srcTargetIdx r; let s := Φ.srcTargetSheet r
  have hgl := Φ.realGluePerm_srcTarget r
  by_cases hK : j.1 < Φ.numRealVals
  · let m : Fin Φ.numRealVals := ⟨j.1, hK⟩
    have hm_eq : j.1 = m.1 := rfl
    obtain ⟨g₀, hg₀_mem, hg_eq, hg_nhds⟩ := (realIntervalSet_tendsto_right_endpoints Φ j).1 m hm_eq
    have hg_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r) := hg₀_mem
    let g : ℝ → OnePoint ℂ := fun t ↦ if ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r) then
      (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ) else ∞
    have hg_dite : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r),
        g t = (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ) :=
      Filter.Eventually.of_forall fun t ht ↦ by dsimp only [g]; rw [dite_eq_left ht]
    have hg_pt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ u ∈ Φ.srcIntervalSet r, g t = (((u : ℝ) : ℂ) : OnePoint ℂ) := by
      filter_upwards [hg_mem] with t ht
      exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
        by dsimp only [g]; rw [dite_eq_left ht]⟩
    have hg_lift : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ hr : (Φ.realVal m).1 - t ∈ Φ.realIntervalSet j,
          g t = Φ.liftRealStrip j s
            ⟨(((Φ.realVal m).1 - t : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩ := by
      filter_upwards [hg_mem] with t ht
      have hr : (Φ.realVal m).1 - t ∈ Φ.realIntervalSet j := by rw [← hg_eq t]; exact ht
      refine ⟨hr, ?_⟩
      dsimp only [g]; rw [dite_eq_left ht]
      rw [← (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).1]
      exact congrArg (Φ.liftRealStrip j s) (Subtype.ext (by simp [hg_eq t]))
    have hright : (Tendsto g₀ (𝓝[>] 0) atTop) ∨
        (∃ b : ℝ, (∀ y : Φ.realIntervalSet (Φ.srcTargetIdx r), y.1 < b) ∧
          Tendsto g₀ (𝓝[>] 0) (𝓝[<] b)) :=
      Or.inr ⟨(Φ.realVal m).1,
        fun y ↦ upperBound_of_realIntervalSet_eq Φ hm_eq y, hg_nhds⟩
    refine ⟨g, (Φ.vertexTarget_tendsto_of_realDart_false hgl).1 m hm_eq g hg_lift,
      fun hm ↦ tendsto_srcRightEndpoint_of_hbig Φ g hg_pt
        (hbig_of_right_mono Φ hm g hg_mem hg_dite hright),
      fun ha ↦ tendsto_srcLeftEndpoint_of_hsmall Φ g hg_pt
        (hsmall_of_right_anti Φ ha g hg_mem hg_dite hright)⟩
  · have hj_eq : j.1 = Φ.numRealVals := by have := j.2; omega
    obtain ⟨g₀, hg₀_mem, hg_eq, hg_top⟩ := (realIntervalSet_tendsto_right_endpoints Φ j).2 hj_eq
    have hg_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r) := hg₀_mem
    let g : ℝ → OnePoint ℂ := fun t ↦ if ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r) then
      (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ) else ∞
    have hg_dite : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : g₀ t ∈ Φ.realIntervalSet (Φ.srcTargetIdx r),
        g t = (((Φ.liftSrcInterval r ⟨g₀ t, ht⟩ : ℝ) : ℂ) : OnePoint ℂ) :=
      Filter.Eventually.of_forall fun t ht ↦ by dsimp only [g]; rw [dite_eq_left ht]
    have hg_pt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ u ∈ Φ.srcIntervalSet r, g t = (((u : ℝ) : ℂ) : OnePoint ℂ) := by
      filter_upwards [hg_mem] with t ht
      exact ⟨Φ.liftSrcInterval r ⟨g₀ t, ht⟩, (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).2.1,
        by dsimp only [g]; rw [dite_eq_left ht]⟩
    have hg_lift : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ hr : t⁻¹ ∈ Φ.realIntervalSet j,
        g t = Φ.liftRealStrip j s ⟨((t⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩ := by
      filter_upwards [hg_mem] with t ht
      have hr : t⁻¹ ∈ Φ.realIntervalSet j := by rw [← hg_eq t]; exact ht
      refine ⟨hr, ?_⟩
      dsimp only [g]; rw [dite_eq_left ht]
      rw [← (Φ.liftSrcInterval_props r ⟨g₀ t, ht⟩).1]
      exact congrArg (Φ.liftRealStrip j s) (Subtype.ext (by simp [hg_eq t]))
    refine ⟨g, (Φ.vertexTarget_tendsto_of_realDart_false hgl).2 hj_eq g hg_lift,
      fun hm ↦ tendsto_srcRightEndpoint_of_hbig Φ g hg_pt
        (hbig_of_right_mono Φ hm g hg_mem hg_dite (Or.inl hg_top)),
      fun ha ↦ tendsto_srcLeftEndpoint_of_hsmall Φ g hg_pt
        (hsmall_of_right_anti Φ ha g hg_mem hg_dite (Or.inl hg_top))⟩

theorem vertexTarget_vertexOf_srcEastDart (r : Fin (Φ.numSrcCrits + 1)) :
    Φ.vertexTarget (Φ.slitSphereRG.vertexOf (Φ.srcEastDart r).1) = Φ.srcLeftEndpoint r := by
  have heq : (Φ.srcEastDart r).1 =
      ((Φ.inUpperSheet (Φ.srcTargetSheet r), Φ.srcTargetSheet r,
        .real (Φ.srcTargetIdx r)) : Φ.slitSphereRG.D) := rfl
  rw [heq]
  cases h : Φ.inUpperSheet (Φ.srcTargetSheet r)
  · obtain ⟨g, hg₁, _, hg₂⟩ := tendsto_realDart_false Φ r
    exact tendsto_nhds_unique hg₁ (hg₂ h)
  · obtain ⟨g, hg₁, hg₂, _⟩ := tendsto_realDart_true Φ r
    exact tendsto_nhds_unique hg₁ (hg₂ h)

theorem vertexTarget_vertexOf_edgeRev_srcEastDart (r : Fin (Φ.numSrcCrits + 1)) :
    Φ.vertexTarget (Φ.slitSphereRG.vertexOf ((realFullRG Φ).edgeRev (Φ.srcEastDart r)).1) =
      Φ.srcRightEndpoint r := by
  have hrev : ((realFullRG Φ).edgeRev (Φ.srcEastDart r)).1 =
      ((!Φ.inUpperSheet (Φ.srcTargetSheet r), Φ.srcTargetSheet r,
        .real (Φ.srcTargetIdx r)) : Φ.slitSphereRG.D) := by
    change Φ.slitEdgeRev (Φ.inUpperSheet (Φ.srcTargetSheet r), Φ.srcTargetSheet r,
      .real (Φ.srcTargetIdx r)) = _
    rw [Φ.slitEdgeRev_real, Φ.realGluePerm_srcTarget r]
  rw [hrev]
  cases h : Φ.inUpperSheet (Φ.srcTargetSheet r)
  · obtain ⟨g, hg₁, _, hg₂⟩ := tendsto_realDart_true Φ r
    exact tendsto_nhds_unique hg₁ (hg₂ h)
  · obtain ⟨g, hg₁, hg₂, _⟩ := tendsto_realDart_false Φ r
    exact tendsto_nhds_unique hg₁ (hg₂ h)

/-! ### 2. Single Real Circle and Component Membership -/

theorem slitSphereRG_vertexOf_edgeRev_srcEastDart_succ (k : Fin Φ.numSrcCrits) :
    Φ.slitSphereRG.vertexOf
        ((realFullRG Φ).edgeRev (Φ.srcEastDart ⟨k.1, Nat.lt_succ_of_lt k.2⟩)).1 =
      Φ.slitSphereRG.vertexOf
        (Φ.srcEastDart ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩).1 :=
  Φ.vertexTarget_injective (by
    rw [Φ.vertexTarget_vertexOf_edgeRev_srcEastDart, Φ.vertexTarget_vertexOf_srcEastDart,
      Φ.srcRightEndpoint_lt k.2, Φ.srcLeftEndpoint_succ k])

theorem slitSphereRG_vertexOf_edgeRev_srcEastDart_last :
    Φ.slitSphereRG.vertexOf
        ((realFullRG Φ).edgeRev (Φ.srcEastDart ⟨Φ.numSrcCrits, Nat.lt_add_one _⟩)).1 =
      Φ.slitSphereRG.vertexOf (Φ.srcEastDart 0).1 :=
  Φ.vertexTarget_injective (by
    rw [Φ.vertexTarget_vertexOf_edgeRev_srcEastDart, Φ.vertexTarget_vertexOf_srcEastDart,
      Φ.srcRightEndpoint_last, Φ.srcLeftEndpoint_zero])

theorem componentOf_srcEastDart_eq (r : Fin (Φ.numSrcCrits + 1)) :
    (realFullRG Φ).componentOf (Φ.srcEastDart r) =
      (realFullRG Φ).componentOf (Φ.srcEastDart 0) := by
  obtain ⟨m, hm⟩ := r
  induction m with
  | zero => exact congrArg (realFullRG Φ).componentOf (congrArg Φ.srcEastDart (Fin.ext rfl))
  | succ m ih =>
    have hm' : m < Φ.numSrcCrits := by omega
    have h1 := ih (Nat.lt_succ_of_lt hm')
    have h2 : (realFullRG Φ).componentOf (Φ.srcEastDart ⟨m, Nat.lt_succ_of_lt hm'⟩) =
        (realFullRG Φ).componentOf
          ((realFullRG Φ).edgeRev (Φ.srcEastDart ⟨m, Nat.lt_succ_of_lt hm'⟩)) :=
      ((realFullRG Φ).componentOf_edgeRev _).symm
    have hsc : (realFullRG Φ).rot.SameCycle
        ((realFullRG Φ).edgeRev (Φ.srcEastDart ⟨m, Nat.lt_succ_of_lt hm'⟩))
        (Φ.srcEastDart ⟨m + 1, hm⟩) :=
      (Equiv.Perm.sameCycle_firstReturn_iff Φ.slitSphereRG.rot
        (fun d ↦ Φ.isRealDart d = true)).mpr
        (Φ.slitSphereRG.vertexOf_eq_vertexOf_iff.mp
          (Φ.slitSphereRG_vertexOf_edgeRev_srcEastDart_succ ⟨m, hm'⟩))
    obtain ⟨k, hk⟩ := hsc
    have h3 : (realFullRG Φ).componentOf (Φ.srcEastDart ⟨m + 1, hm⟩) =
        (realFullRG Φ).componentOf
          ((realFullRG Φ).edgeRev (Φ.srcEastDart ⟨m, Nat.lt_succ_of_lt hm'⟩)) :=
      (realFullRG Φ).componentOf_eq_componentOf_iff.mpr
        ⟨⟨(realFullRG Φ).rot ^ k, zpow_mem (realFullRG Φ).rot_mem_monodromyGroup k⟩, hk⟩
    exact h3.trans (h2.symm.trans h1)

/-- Lift `Φ.srcEastDart r` into the connected component `realComponentRG Φ (Φ.srcEastDart 0)`. -/
@[expose] def liftSrcEastDart (r : Fin (Φ.numSrcCrits + 1)) :
    (Φ.realComponentRG (Φ.srcEastDart 0)).D :=
  ⟨Φ.srcEastDart r, Φ.componentOf_srcEastDart_eq r⟩

theorem liftSrcEastDart_val (r : Fin (Φ.numSrcCrits + 1)) :
    (Φ.liftSrcEastDart r).1 = Φ.srcEastDart r := rfl

theorem eq_srcEastDart_of_slitConjD_of_slitInUpper (x : (realFullRG Φ).D)
    (hconj : Φ.slitConjD x.1 = x.1) (hup : Φ.slitInUpper x.1 = true) :
    ∃! r : Fin (Φ.numSrcCrits + 1), x = Φ.srcEastDart r := by
  obtain ⟨j, hj_eq⟩ := (Φ.isRealDart_eq_true_iff x.1).mp x.2
  rcases hxd : x.1 with ⟨b, s, t⟩
  rw [hxd] at hj_eq
  dsimp only at hj_eq
  subst hj_eq
  obtain ⟨j', hj', hglue⟩ := (Φ.slitConjD_eq_self_iff b s (.real j)).mp (hxd ▸ hconj)
  cases hj'
  have hb_eq : b = Φ.inUpperSheet s := by
    have hu := hxd ▸ hup
    cases b <;> cases hiu : Φ.inUpperSheet s <;> simp [hiu] at hu ⊢
  let p₀ := Φ.liftRealStrip j s ⟨(Φ.realSample j : ℂ), Φ.coe_realSample_mem_realStrip j⟩
  have hp₀_real : p₀ ∈ RealDessin.realProjLine :=
    (Φ.realGluePerm_eq_self_iff j (Φ.realSample_mem j) s).mp hglue
  have hp₀_ne : p₀ ≠ ∞ := fun hinf ↦ by
    have hm := Φ.map_liftRealStrip j s ⟨(Φ.realSample j : ℂ), Φ.coe_realSample_mem_realStrip j⟩
    change Φ.map p₀ = _ at hm
    rw [hinf] at hm
    rcases Φ.infty_mem_preimage_realCritSet with h1 | ⟨v, hv, hveq⟩
    · exact OnePoint.coe_ne_infty _ (hm.symm.trans h1)
    · have hv_eq : v = Φ.realSample j := by
        simpa using congrArg Complex.re (OnePoint.coe_injective (hveq.trans hm))
      exact Φ.realIntervalSet_notMem_realValueFinset (Φ.realSample_mem j) (hv_eq ▸ hv)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, p₀ = (w : OnePoint ℂ) := by
    lift p₀ to ℂ using hp₀_ne with w; exact ⟨w, rfl⟩
  have hw_im : w.im = 0 := (RealDessin.coe_mem_realProjLine_iff w).mp (hw ▸ hp₀_real)
  let x₀ := w.re
  have hx₀_eq : p₀ = ((x₀ : ℂ) : OnePoint ℂ) := by
    rw [hw]; congr 1; exact Complex.ext rfl (by simp [x₀, hw_im])
  have hx₀_nc : x₀ ∉ Φ.srcCritFinset := fun hmem ↦ by
    have hm : Φ.map p₀ = ((Φ.realSample j : ℂ) : OnePoint ℂ) :=
      Φ.map_liftRealStrip j s ⟨(Φ.realSample j : ℂ), Φ.coe_realSample_mem_realStrip j⟩
    rw [hx₀_eq] at hm
    rcases (Φ.mem_srcCritFinset_iff x₀).mp hmem with h1 | ⟨v, hv, hveq⟩
    · exact OnePoint.coe_ne_infty _ (hm.symm.trans h1)
    · have hv_eq : v = Φ.realSample j := by
        simpa using congrArg Complex.re (OnePoint.coe_injective (hveq.trans hm))
      exact Φ.realIntervalSet_notMem_realValueFinset (Φ.realSample_mem j) (hv_eq ▸ hv)
  obtain ⟨r, hr⟩ := Φ.exists_srcIntervalSet_of_notMem hx₀_nc
  have heval_x₀ : Φ.evalRealMap x₀ = Φ.realSample j := by
    have hm : Φ.map ((x₀ : ℂ) : OnePoint ℂ) = ((Φ.realSample j : ℂ) : OnePoint ℂ) :=
      hx₀_eq ▸ Φ.map_liftRealStrip j s ⟨(Φ.realSample j : ℂ), Φ.coe_realSample_mem_realStrip j⟩
    change (OnePoint.affineChart (Φ.map ((x₀ : ℂ) : OnePoint ℂ))).re = Φ.realSample j
    rw [hm, OnePoint.affineChart_coe, Complex.ofReal_re]
  have hj_eq_tgt : Φ.srcTargetIdx r = j :=
    Φ.realIntervalSet_eq_of_mem (heval_x₀ ▸ Φ.evalRealMap_mem_srcTargetIdx hr) (Φ.realSample_mem j)
  have hs_eq_tgt : Φ.srcTargetSheet r = s := by
    have hl := Φ.liftRealStrip_srcTarget hr (Φ.evalRealMap_mem_srcTargetIdx hr)
    let w₀ : Φ.realStrip j := ⟨(Φ.realSample j : ℂ), Φ.coe_realSample_mem_realStrip j⟩
    apply (Φ.realStripEquiv j w₀).injective; apply Subtype.ext
    rw [Φ.realStripEquiv_apply_val, Φ.realStripEquiv_apply_val]
    have hl' : Φ.liftRealStrip j (Φ.srcTargetSheet r) w₀ = p₀ := by
      have hsub : Φ.liftRealStrip (Φ.srcTargetIdx r) (Φ.srcTargetSheet r)
          ⟨(Φ.evalRealMap x₀ : ℂ), Φ.coe_mem_realStrip_of_mem (Φ.evalRealMap_mem_srcTargetIdx hr)⟩ =
          Φ.liftRealStrip j (Φ.srcTargetSheet r) w₀ := by
        subst hj_eq_tgt; exact congrArg (Φ.liftRealStrip _ _) (Subtype.ext (by simp [w₀, heval_x₀]))
      exact hsub.symm.trans (hl.trans hx₀_eq.symm)
    exact hl'
  refine ⟨r, Subtype.ext (by rw [hxd, srcEastDart_def, hj_eq_tgt, hs_eq_tgt, hb_eq]), ?_⟩
  rintro r' hr'
  have h1 : Φ.srcTargetIdx r' = j := by
    have hmem := congrArg (fun z : (realFullRG Φ).D ↦ z.1.2.2) hr'
    rw [hxd, srcEastDart_def] at hmem; exact TargetPerim.real.inj hmem.symm
  have h2 : Φ.srcTargetSheet r' = s := by
    have hmem := congrArg (fun z : (realFullRG Φ).D ↦ z.1.2.1) hr'
    rw [hxd, srcEastDart_def] at hmem; exact hmem.symm
  let w₀ : Φ.realStrip j := ⟨(Φ.realSample j : ℂ), Φ.coe_realSample_mem_realStrip j⟩
  have hl' : Φ.liftRealStrip (Φ.srcTargetIdx r') (Φ.srcTargetSheet r')
      ⟨(Φ.realSample j : ℂ), Φ.coe_mem_realStrip_of_mem (by rw [h1]; exact Φ.realSample_mem j)⟩ =
      p₀ := by
    subst h1 h2; rfl
  have hl_eq : Φ.liftSrcInterval r'
      ⟨Φ.realSample j, by rw [h1]; exact Φ.realSample_mem j⟩ = x₀ := by
    apply Complex.ofReal_injective; apply OnePoint.coe_injective
    exact (Φ.liftSrcInterval_props r' _).1.symm.trans (hl'.trans hx₀_eq)
  exact Φ.srcIntervalSet_eq_of_mem
    (hl_eq ▸ (Φ.liftSrcInterval_props r' _).2.1) hr

theorem liftSrcEastDart_injective : Function.Injective Φ.liftSrcEastDart := by
  intro r₁ r₂ h
  have h1 : Φ.srcEastDart r₁ = Φ.srcEastDart r₂ := congrArg Subtype.val h
  exact (Φ.eq_srcEastDart_of_slitConjD_of_slitInUpper (Φ.srcEastDart r₁)
    (Φ.slitConjD_srcEastDart r₁) (Φ.slitInUpper_srcEastDart r₁)).unique rfl h1

end RealHolomorphicCover

end Papers.arxiv_2409_01651
