module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.TwoSquareInvariance

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous-Time Equidistribution and Theorem 1 (`thm1`)

Part 3 of the proof of Theorem 1 of `arXiv:2404.00078` (*Irreversible and dissipative systems*,
J. Beck, W. W. L. Chen, Y. Yang) for the modified 2-square torus `twoSquareSystem B hB`:

- **Continuous-time uniform distribution (`thm1 (ii)`–`(iii)`, Step 5)**:
  `uniformDistribution_jordanMeasurable` and `uniformDistribution_continuous` proving
  `(1 / T) * ∫ t in 0..T, ...` converges to the `phaseMeasure` integral over `P.recurrentSet α`.
- **Main theorem (`thm1`)**: bundled statement combining parts `(i)`–`(iii)` of Theorem 1.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-! ### Part 5: Continuous-Time Equidistribution and Theorem 1 (`thm1`) -/

section ContinuousEquidistribution

private lemma measurable_dissipativeFlow {Sq : Type*} [Countable Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (α : ℝ) (p : P.PhaseSpace) :
    Measurable (fun t : ℝ ↦ P.dissipativeFlow α t p) := by
  rw [show (fun t : ℝ ↦ P.dissipativeFlow α t p) =
      fun t : ℝ ↦ flowWithHoriz P.origami P.edgeTarget α (t / √(1 + α ^ 2)) p from rfl]
  have hm_h : Measurable (fun t : ℝ ↦ t / √(1 + α ^ 2)) := measurable_id.div_const _
  have hm_cond : MeasurableSet { t : ℝ | p.2.1 + t / √(1 + α ^ 2) < 1 } :=
    measurableSet_lt (measurable_const.add hm_h) measurable_const
  let y₁_tot := p.2.2 + α * (1 - p.2.1)
  let c₁_edge := (P.origami.σb ^ ⌊y₁_tot⌋.toNat) p.1
  let y₁ := Int.fract y₁_tot
  let startEdge : Sq × ℝ := (P.edgeTarget c₁_edge y₁, y₁)
  have hm_k : Measurable (fun t : ℝ ↦ ⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat) :=
    (measurable_of_countable (α := ℤ) Int.toNat).comp
      (Int.measurable_floor.comp (measurable_const.add hm_h))
  have hm_after : Measurable (fun t : ℝ ↦
      (edgeMapWith P.origami P.edgeTarget α)^[⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1] startEdge) :=
    (measurable_of_countable (α := ℕ)
      fun n ↦ (edgeMapWith P.origami P.edgeTarget α)^[n - 1] startEdge).comp hm_k
  have hm_x' : Measurable (fun t : ℝ ↦ Int.fract (p.2.1 + t / √(1 + α ^ 2))) :=
    measurable_fract.comp (measurable_const.add hm_h)
  have hm_y' : Measurable (fun t : ℝ ↦
      ((edgeMapWith P.origami P.edgeTarget α)^[⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1] startEdge).2 +
        α * Int.fract (p.2.1 + t / √(1 + α ^ 2))) :=
    (measurable_snd.comp hm_after).add (measurable_const.mul hm_x')
  have hm_then : Measurable (fun t : ℝ ↦
      ((P.origami.σb ^ ⌊p.2.2 + α * (t / √(1 + α ^ 2))⌋.toNat) p.1,
        p.2.1 + t / √(1 + α ^ 2), Int.fract (p.2.2 + α * (t / √(1 + α ^ 2))))) :=
    ((measurable_of_countable (α := ℕ) fun n ↦ (P.origami.σb ^ n) p.1).comp
      ((measurable_of_countable (α := ℤ) Int.toNat).comp
        (Int.measurable_floor.comp (measurable_const.add (measurable_const.mul hm_h))))).prodMk
      ((measurable_const.add hm_h).prodMk
        (measurable_fract.comp (measurable_const.add (measurable_const.mul hm_h))))
  have hm_else : Measurable (fun t : ℝ ↦
      ((P.origami.σb ^ ⌊((edgeMapWith P.origami P.edgeTarget α)^[⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat
          - 1] startEdge).2 + α * Int.fract (p.2.1 + t / √(1 + α ^ 2))⌋.toNat)
          ((edgeMapWith P.origami P.edgeTarget α)^[⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1]
            startEdge).1,
        Int.fract (p.2.1 + t / √(1 + α ^ 2)),
        Int.fract (((edgeMapWith P.origami P.edgeTarget α)^[⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1]
          startEdge).2 + α * Int.fract (p.2.1 + t / √(1 + α ^ 2))))) :=
    ((measurable_of_countable (α := Sq × ℕ)
      fun z ↦ (P.origami.σb ^ z.2) z.1).comp ((measurable_fst.comp hm_after).prodMk
        ((measurable_of_countable (α := ℤ) Int.toNat).comp
          (Int.measurable_floor.comp hm_y')))).prodMk
      (hm_x'.prodMk (measurable_fract.comp hm_y'))
  exact Measurable.ite hm_cond hm_then hm_else

private lemma twoSquare_syncSheet_of_mem_openSyncCore (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) {q : (twoSquareSystem B hB).SystemDomain} (hq : q ∈ openSyncCore B hB α) :
    q.1.1 = syncSheet B α q.1.2.1 q.1.2.2 := by
  classical
  rcases hq with ⟨_, k, hc, hy, hj⟩
  have hhit : ∃ k : ℕ, Int.fract (q.1.2.2 - α * q.1.2.1 - (k : ℝ) * α) ∈ interior B :=
    ⟨k, by
      rw [(twoSquareSystem B hB).openBarrierSet_def, twoSquare_backwardHit_eq'] at hy; exact hy⟩
  have hk_eq : Nat.find hhit = k := by
    refine le_antisymm (Nat.find_le (by rw [twoSquare_backwardHit_eq',
      (twoSquareSystem B hB).openBarrierSet_def] at hy; exact hy)) ?_
    by_contra! hlt
    have hbad := (hj (Nat.find hhit) hlt).2
    rw [twoSquare_backwardHit_eq'] at hbad
    exact hbad (subset_closure (interior_subset (Nat.find_spec hhit)))
  rw [syncSheet_def, dite_eq_left hhit, hk_eq]
  rw [twoSquare_backwardHit_eq'] at hc
  change ((twoSquareRegion.toOrigami.σa⁻¹) ^ k) q.1.1 = twoSq0 at hc
  by_cases hev : Even k
  · rw [ite_eq_left hev]; rwa [← (twoSquare_σa_inv_pow_eq_self k q.1.1).mpr hev]
  · rw [ite_eq_right hev]
    have hne := (twoSquare_σa_inv_pow_ne_self k q.1.1).mpr (Nat.not_even_iff_odd.mp hev)
    rw [hc] at hne
    rcases twoSquare_cases q.1.1 with h | h <;> rw [h] at hne ⊢
    · exact False.elim (twoSq0_ne_twoSq1 (hne.trans twoSquare_σa_inv_twoSq0))

private lemma measurable_syncSheet (B : Set ℝ) (α : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ syncSheet B α q.1 q.2) := by
  classical
  let A (k : ℕ) : Set (ℝ × ℝ) :=
    { q | Int.fract (q.2 - α * q.1 - (k : ℝ) * α) ∈ interior B }
  have hAm (k : ℕ) : MeasurableSet (A k) := isOpen_interior.measurableSet.preimage
    (measurable_fract.comp ((measurable_snd.sub (measurable_const.mul measurable_fst)).sub
      measurable_const))
  let firstHit (k : ℕ) : Set (ℝ × ℝ) := A k ∩ ⋂ j ∈ Finset.range k, (A j)ᶜ
  let U₁ : Set (ℝ × ℝ) := ⋃ k : ℕ, if Odd k then firstHit k else ∅
  have hU₁m : MeasurableSet U₁ := MeasurableSet.iUnion fun k ↦ by
    by_cases ho : Odd k
    · rw [ite_eq_left ho]
      exact (hAm k).inter (MeasurableSet.biInter (Finset.countable_toSet (Finset.range k))
        fun j _ ↦ (hAm j).compl)
    · rw [ite_eq_right ho]; exact MeasurableSet.empty
  have hpre₁ : (fun q : ℝ × ℝ ↦ syncSheet B α q.1 q.2) ⁻¹' {twoSq1} = U₁ := by
    ext q; simp only [mem_preimage, mem_singleton_iff, U₁, mem_iUnion]
    constructor
    · intro hq; rw [syncSheet_def] at hq
      by_cases h : ∃ k : ℕ, Int.fract (q.2 - α * q.1 - (k : ℝ) * α) ∈ interior B
      · rw [dite_eq_left h] at hq
        refine ⟨Nat.find h, ?_⟩
        have ho : Odd (Nat.find h) := Nat.not_even_iff_odd.mp fun hev ↦ by
          rw [ite_eq_left hev] at hq; exact twoSq0_ne_twoSq1 hq
        rw [ite_eq_left ho]
        exact ⟨Nat.find_spec h, mem_iInter₂.mpr fun j hj ↦ Nat.find_min h (Finset.mem_range.mp hj)⟩
      · rw [dite_eq_right h] at hq; exact (twoSq0_ne_twoSq1 hq).elim
    · rintro ⟨k, hk⟩
      by_cases ho : Odd k
      · rw [ite_eq_left ho] at hk
        have hhit : ∃ n : ℕ, Int.fract (q.2 - α * q.1 - (n : ℝ) * α) ∈ interior B := ⟨k, hk.1⟩
        have hfk : Nat.find hhit = k := le_antisymm (Nat.find_le hk.1) (by
          by_contra! hlt
          exact mem_iInter₂.mp hk.2 _ (Finset.mem_range.mpr hlt) (Nat.find_spec hhit))
        rw [syncSheet_def, dite_eq_left hhit, hfk, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
      · rw [ite_eq_right ho] at hk; exact hk.elim
  intro s _
  have hs_eq : (fun q : ℝ × ℝ ↦ syncSheet B α q.1 q.2) ⁻¹' s =
      (if twoSq0 ∈ s then U₁ᶜ else ∅) ∪ (if twoSq1 ∈ s then U₁ else ∅) := by
    ext q
    have hq1 : q ∈ U₁ ↔ syncSheet B α q.1 q.2 = twoSq1 := by
      rw [← hpre₁]; exact Iff.rfl
    rcases twoSquare_cases (syncSheet B α q.1 q.2) with h | h
    · have hq0 : q ∉ U₁ := fun hU ↦ twoSq0_ne_twoSq1 (h.symm.trans (hq1.mp hU))
      simp only [mem_preimage, h, mem_union]
      split_ifs <;> simp [mem_compl_iff, mem_empty_iff_false] <;> tauto
    · have hq0 : q ∈ U₁ := hq1.mpr h
      simp only [mem_preimage, h, mem_union]
      split_ifs <;> simp [mem_compl_iff, mem_empty_iff_false] <;> tauto
  rw [hs_eq]
  refine MeasurableSet.union ?_ ?_ <;> split_ifs <;>
    first | exact hU₁m.compl | exact hU₁m | exact MeasurableSet.empty

private noncomputable def syncCircle (B : Set ℝ) (α x : ℝ) (z : AddCircle (1 : ℝ)) :
    twoSquareRegion.squares :=
  syncSheet B α x (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)

private lemma coe_fract_addCircle (x : ℝ) :
    (↑(Int.fract x) : AddCircle (1 : ℝ)) = (↑x : AddCircle (1 : ℝ)) := by
  rw [Int.fract, sub_eq_add_neg, AddCircle.coe_add, ← Int.cast_neg, ← zsmul_one,
    AddCircle.coe_zsmul, AddCircle.coe_period 1, smul_zero, add_zero]

private lemma coe_equivIco_fract_sub (x : ℝ) (j : ℕ) (α : ℝ) (z : AddCircle (1 : ℝ)) :
    Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) - α * x - (j : ℝ) * α) =
      (AddCircle.equivIco (1 : ℝ) 0 (z - (↑(α * x + (j : ℝ) * α) : AddCircle (1 : ℝ))) : ℝ) := by
  have h1 : (↑(Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) - α * x - (j : ℝ) * α)) :
      AddCircle (1 : ℝ)) = z - (↑(α * x + (j : ℝ) * α) : AddCircle (1 : ℝ)) := by
    rw [coe_fract_addCircle, AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_equivIco,
      AddCircle.coe_add, sub_sub]
  have h2 : (↑(AddCircle.equivIco (1 : ℝ) 0
      (z - (↑(α * x + (j : ℝ) * α) : AddCircle (1 : ℝ))) : ℝ) : AddCircle (1 : ℝ)) =
      z - (↑(α * x + (j : ℝ) * α) : AddCircle (1 : ℝ)) :=
    AddCircle.coe_equivIco (y := _)
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).trans_eq (zero_add 1).symm⟩
    (AddCircle.equivIco (1 : ℝ) 0 _).2).mp (h1.trans h2.symm)

private lemma syncCircle_frontier_eq_zero (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (x : ℝ) (c : twoSquareRegion.squares) :
    AddCircle.haarAddCircle (frontier { z : AddCircle (1 : ℝ) | syncCircle B α x z = c }) = 0 := by
  classical
  obtain ⟨N₀, _, hN₀_back, _⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
  let badPts : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' insert 0 (frontier B)
  let F : Set (AddCircle (1 : ℝ)) :=
    ⋃ j ∈ Finset.range (N₀ + 1),
      (fun z ↦ z - (↑(α * x + (j : ℝ) * α) : AddCircle (1 : ℝ))) ⁻¹' badPts
  have hF_fin : F.Finite := by
    refine (Finset.finite_toSet _).biUnion fun j _ ↦ ?_
    have hbad_fin : badPts.Finite := (hB.finite_frontier.insert 0).image _
    exact hbad_fin.preimage (fun a _ b _ hab ↦ sub_left_inj.mp hab)
  refine measure_mono_null (t := F) (fun z hz_fr ↦ ?_) (by
    rw [← Set.biUnion_of_singleton F]
    exact (measure_biUnion_null_iff hF_fin.countable).mpr fun z _ ↦ haarAddCircle_singleton z)
  by_contra hz_notF
  have h_loc (j : ℕ) (hj : j ≤ N₀) : ∀ᶠ z' in 𝓝 z,
      (Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z' : ℝ) - α * x - (j : ℝ) * α) ∈ interior B ↔
       Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) - α * x - (j : ℝ) * α) ∈ interior B) := by
    let w : AddCircle (1 : ℝ) := z - ↑(α * x + (j : ℝ) * α)
    have hw_ne0 : w ≠ 0 := fun hw0 ↦
      hz_notF (mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        ⟨0, Or.inl rfl, by rw [AddCircle.coe_zero]; exact hw0.symm⟩)
    have hw_nfr : (AddCircle.equivIco (1 : ℝ) 0 w : ℝ) ∉ frontier B := fun hfr ↦
      hz_notF (mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        ⟨(AddCircle.equivIco (1 : ℝ) 0 w : ℝ), Or.inr hfr, AddCircle.coe_equivIco (y := w)⟩)
    have hcont : ContinuousAt
        (fun z' ↦ Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z' : ℝ) - α * x - (j : ℝ) * α)) z := by
      rw [show (fun z' ↦ Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z' : ℝ) - α * x - (j : ℝ) * α)) =
          fun z' ↦ (AddCircle.equivIco (1 : ℝ) 0 (z' - ↑(α * x + (j : ℝ) * α)) : ℝ) from
        funext (coe_equivIco_fract_sub x j α)]
      exact continuousAt_subtype_val.comp ((AddCircle.continuousAt_equivIco 1 0 hw_ne0).comp
        (continuousAt_id.sub continuousAt_const))
    by_cases hin : (AddCircle.equivIco (1 : ℝ) 0 w : ℝ) ∈ interior B
    · have hin' : Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) - α * x - (j : ℝ) * α) ∈
          interior B := by rwa [coe_equivIco_fract_sub]
      exact Filter.Eventually.mono (hcont.preimage_mem_nhds (isOpen_interior.mem_nhds hin'))
        fun z' hz' ↦ ⟨fun _ ↦ hin', fun _ ↦ hz'⟩
    · have hnout : (AddCircle.equivIco (1 : ℝ) 0 w : ℝ) ∈ (closure B)ᶜ := fun hcl ↦
        hw_nfr ⟨hcl, hin⟩
      have hnout' : Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) - α * x - (j : ℝ) * α) ∈
          (closure B)ᶜ := by rwa [coe_equivIco_fract_sub]
      exact Filter.Eventually.mono
        (hcont.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hnout'))
        fun z' hz' ↦ ⟨fun h' ↦ False.elim (hz' (subset_closure (interior_subset h'))),
          fun h ↦ False.elim (hnout' (subset_closure (interior_subset h)))⟩
  have h_all_nhds : ∀ᶠ z' in 𝓝 z, ∀ j ≤ N₀,
      (Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z' : ℝ) - α * x - (j : ℝ) * α) ∈ interior B ↔
       Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) - α * x - (j : ℝ) * α) ∈ interior B) := by
    have hev := (eventually_all_finset (Finset.range (N₀ + 1))).mpr fun j hj ↦
      h_loc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact hev.mono fun z' hz' j hj ↦ hz' j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hev_eq : ∀ᶠ z' in 𝓝 z, syncCircle B α x z' = syncCircle B α x z := by
    refine h_all_nhds.mono fun z' hz' ↦ ?_
    obtain ⟨k₀, hk₀_le, hk₀_int⟩ := hN₀_back ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) - α * x)
    have hhit_z : ∃ k : ℕ, Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) - α * x - (k : ℝ) * α) ∈
        interior B := ⟨k₀, hk₀_int⟩
    have hhit_z' : ∃ k : ℕ,
        Int.fract ((AddCircle.equivIco (1 : ℝ) 0 z' : ℝ) - α * x - (k : ℝ) * α) ∈ interior B :=
      ⟨k₀, (hz' k₀ hk₀_le).mpr hk₀_int⟩
    have hfind_z : Nat.find hhit_z ≤ N₀ := (Nat.find_le hk₀_int).trans hk₀_le
    have hfind_eq : Nat.find hhit_z' = Nat.find hhit_z := by
      refine le_antisymm (Nat.find_le ((hz' _ hfind_z).mpr (Nat.find_spec hhit_z))) ?_
      have hfind_z' : Nat.find hhit_z' ≤ N₀ :=
        (Nat.find_le ((hz' k₀ hk₀_le).mpr hk₀_int)).trans hk₀_le
      exact Nat.find_le ((hz' _ hfind_z').mp (Nat.find_spec hhit_z'))
    simp only [syncCircle, syncSheet_def, dite_eq_left hhit_z, dite_eq_left hhit_z', hfind_eq]
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := eventually_nhds_iff.mp hev_eq
  by_cases hzc : syncCircle B α x z = c
  · exact hz_fr.2 (interior_maximal (fun z' hz' ↦ (hU_sub z' hz').trans hzc) hU_open hzU)
  · exact hz_fr.1 |> fun hcl ↦ by
      obtain ⟨z', hz'U, hz'c⟩ := mem_closure_iff.mp hcl U hU_open hzU
      exact hzc ((hU_sub z' hz'U).symm.trans hz'c)

private lemma frontier_preimage_mk_subset (S : Set (ℝ × ℝ)) (x : ℝ) :
    frontier (Prod.mk x ⁻¹' S) ⊆ Prod.mk x ⁻¹' frontier S :=
  Continuous.frontier_preimage_subset (continuous_const.prodMk continuous_id) S

private noncomputable def circleSliceSet (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) (S : Set (twoSquareSystem B hB).SystemDomain) (x : ℝ) : Set (AddCircle (1 : ℝ)) :=
  ⋃ c : twoSquareRegion.squares,
    { z | syncCircle B α x z = c } ∩
      { z | (c, x, (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) ∈ Subtype.val '' S }

private lemma circleSliceSet_frontier_null (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (S : Set (twoSquareSystem B hB).SystemDomain)
    (hS_bd : ∀ c : twoSquareRegion.squares,
      (volume : Measure (ℝ × ℝ)) (frontier { q : ℝ × ℝ | (c, q) ∈ Subtype.val '' S }) = 0) :
    ∀ᵐ x : ℝ ∂(volume.restrict (Ico (0 : ℝ) 1)),
      AddCircle.haarAddCircle (frontier (circleSliceSet B hB α S x)) = 0 := by
  have hslice_null (c : twoSquareRegion.squares) :
      ∀ᵐ x : ℝ, (volume : Measure ℝ)
        (Prod.mk x ⁻¹' frontier { q : ℝ × ℝ | (c, q) ∈ Subtype.val '' S }) = 0 := by
    have h0 := hS_bd c
    rw [Measure.volume_eq_prod, Measure.prod_apply isClosed_frontier.measurableSet] at h0
    exact (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left isClosed_frontier.measurableSet)).mp h0
  filter_upwards [ae_restrict_of_ae (hslice_null twoSq0), ae_restrict_of_ae (hslice_null twoSq1)]
    with x hx0 hx1
  rw [show circleSliceSet B hB α S x =
      ({ z | syncCircle B α x z = twoSq0 } ∩
        { z | (twoSq0, x, (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) ∈ Subtype.val '' S }) ∪
      ({ z | syncCircle B α x z = twoSq1 } ∩
        { z | (twoSq1, x, (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) ∈ Subtype.val '' S }) by
    ext z; simp only [circleSliceSet, mem_iUnion, mem_union]
    exact ⟨fun ⟨c, hc⟩ ↦ (twoSquare_cases c).elim (fun h ↦ Or.inl (h ▸ hc))
        (fun h ↦ Or.inr (h ▸ hc)),
      fun h ↦ h.elim (fun h0 ↦ ⟨twoSq0, h0⟩) (fun h1 ↦ ⟨twoSq1, h1⟩)⟩]
  have hbranch (c : twoSquareRegion.squares)
      (hc_null : (volume : Measure ℝ)
        (Prod.mk x ⁻¹' frontier { q : ℝ × ℝ | (c, q) ∈ Subtype.val '' S }) = 0) :
      AddCircle.haarAddCircle (frontier ({ z | syncCircle B α x z = c } ∩
        { z | (c, x, (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) ∈ Subtype.val '' S })) = 0 := by
    refine measure_mono_null
      ((frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
      (measure_union_null (syncCircle_frontier_eq_zero B hB hB_ne hα0 hα x c) ?_)
    let A_c : Set ℝ := { y : ℝ | (c, x, y) ∈ Subtype.val '' S }
    let U_c : Set (AddCircle (1 : ℝ)) := { z | (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) ∈ A_c }
    have hfr_sub : frontier U_c ⊆ {0} ∪
        { z : AddCircle (1 : ℝ) | (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) ∈ frontier A_c } := by
      intro z hz_fr
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      · right; by_contra hnot
        have hcont : ContinuousAt
            (fun w : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 w : ℝ)) z :=
          continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 0 hz0)
        by_cases hin : (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) ∈ interior A_c
        · obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.mp
            (Filter.Eventually.mono (hcont.preimage_mem_nhds (isOpen_interior.mem_nhds hin))
              fun _ hw ↦ interior_subset hw)
          exact hz_fr.2 (interior_maximal (fun w hw ↦ hV w hw) hVo hzV)
        · have hcl_compl : (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) ∈ (closure A_c)ᶜ :=
            fun hcl ↦ hnot ⟨hcl, hin⟩
          obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.mp
            (Filter.Eventually.mono
              (hcont.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hcl_compl))
              fun _ hw_out hwA ↦ hw_out (subset_closure hwA))
          obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp hz_fr.1 V hVo hzV
          exact hV w hwV hwU
    refine measure_mono_null hfr_sub (measure_union_null (haarAddCircle_singleton 0) ?_)
    have hm_pre : (volume : Measure ℝ) (frontier A_c) = 0 :=
      measure_mono_null (frontier_preimage_mk_subset { q : ℝ × ℝ | (c, q) ∈ Subtype.val '' S } x)
        hc_null
    have hpre_eq : { z : AddCircle (1 : ℝ) | (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) ∈ frontier A_c } =
        (fun z : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) ⁻¹' frontier A_c := rfl
    rw [hpre_eq, measurePreserving_equivIco_coe.measure_preimage
        isClosed_frontier.measurableSet.nullMeasurableSet,
      Measure.restrict_apply isClosed_frontier.measurableSet]
    exact measure_mono_null inter_subset_left hm_pre
  exact measure_mono_null
    ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null (hbranch twoSq0 hx0) (hbranch twoSq1 hx1))

private lemma tendsto_timeAverage_unit_split {f : ℝ → ℝ} {L sq : ℝ} (hsq : 0 < sq)
    (hf_int : ∀ T : ℝ, IntervalIntegrable f volume 0 T)
    (hf_bd : ∀ t ≥ 0, |f t| ≤ L) {M : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) * sq)) * ∫ t in (0 : ℝ)..((N : ℝ) * sq), f t)
      atTop (𝓝 M)) :
    Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 M) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
  have hL0 : 0 ≤ L := (abs_nonneg (f 0)).trans (hf_bd 0 le_rfl)
  let T₀ := max ((N₁ : ℝ) * sq + sq) (4 * (L * sq + 1) / ε)
  refine eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩
  have hNsq0 : 0 ≤ (N₁ : ℝ) * sq := mul_nonneg (Nat.cast_nonneg N₁) hsq.le
  have hT_ge1 : (N₁ : ℝ) * sq + sq ≤ T := (le_max_left _ _).trans hT
  have hT_ge2 : 4 * (L * sq + 1) / ε ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := (by positivity : 0 < (N₁ : ℝ) * sq + sq).trans_le hT_ge1
  let N : ℕ := ⌊T / sq⌋.toNat
  have hN_ge : N₁ ≤ N := by
    have h1 : (N₁ : ℝ) ≤ T / sq := (le_div_iff₀ hsq).mpr (by linarith)
    have h2 : (N₁ : ℤ) ≤ ⌊T / sq⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
    omega
  have hN_pos : 0 < N := by
    have h1 : 1 ≤ T / sq := (one_le_div hsq).mpr (by linarith)
    have h2 : (1 : ℤ) ≤ ⌊T / sq⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
    omega
  have hN_le : (N : ℝ) * sq ≤ T := by
    have hfl_nn : 0 ≤ ⌊T / sq⌋ := Int.floor_nonneg.mpr (div_nonneg hT_pos.le hsq.le)
    rw [show (N : ℝ) = (⌊T / sq⌋ : ℝ) by exact_mod_cast Int.toNat_of_nonneg hfl_nn]
    exact (mul_le_mul_of_nonneg_right (Int.floor_le (T / sq)) hsq.le).trans_eq
      (div_mul_cancel₀ T hsq.ne')
  have hT_lt : T < ((N : ℝ) + 1) * sq := by
    have hfl_nn : 0 ≤ ⌊T / sq⌋ := Int.floor_nonneg.mpr (div_nonneg hT_pos.le hsq.le)
    rw [show (N : ℝ) = (⌊T / sq⌋ : ℝ) by exact_mod_cast Int.toNat_of_nonneg hfl_nn]
    calc T = (T / sq) * sq := (div_mul_cancel₀ T hsq.ne').symm
      _ < ((⌊T / sq⌋ : ℝ) + 1) * sq := mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hsq
  have hdiff_tail : |∫ t in ((N : ℝ) * sq)..T, f t| ≤ L * sq := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (N : ℝ) * sq) (b := T)
      (C := L) fun t ht ↦ by
        rw [Real.norm_eq_abs]; rw [uIoc_of_le hN_le] at ht
        exact hf_bd t ((mul_nonneg (Nat.cast_nonneg N) hsq.le).trans ht.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hN_le)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) hL0)
  have hsplit : ∫ t in (0 : ℝ)..T, f t =
      (∫ t in (0 : ℝ)..((N : ℝ) * sq), f t) + ∫ t in ((N : ℝ) * sq)..T, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hf_int _)
      ((hf_int _).symm.trans (hf_int _))).symm
  have hI_N_bd : |∫ t in (0 : ℝ)..((N : ℝ) * sq), f t| ≤ L * ((N : ℝ) * sq) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (N : ℝ) * sq)
      (C := L) fun t ht ↦ by
        rw [Real.norm_eq_abs]; rw [uIoc_of_le (by positivity)] at ht
        exact hf_bd t ht.1.le
    rw [Real.norm_eq_abs, sub_zero,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hsq.le)] at hle
    exact hle
  have hN1 := hN₁ N hN_ge
  rw [Real.dist_eq] at hN1 ⊢
  have hNsq_pos : 0 < (N : ℝ) * sq := mul_pos (Nat.cast_pos.mpr hN_pos) hsq
  have hratio_bd : |(1 / T - 1 / ((N : ℝ) * sq)) * ∫ t in (0 : ℝ)..((N : ℝ) * sq), f t| ≤
      L * sq / T := by
    have hsub : 1 / T - 1 / ((N : ℝ) * sq) = -((T - (N : ℝ) * sq) / (T * ((N : ℝ) * sq))) := by
      field_simp [hT_pos.ne', hNsq_pos.ne']; ring
    rw [abs_mul, hsub, abs_neg,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hN_le) (mul_pos hT_pos hNsq_pos).le)]
    calc ((T - (N : ℝ) * sq) / (T * ((N : ℝ) * sq))) * |∫ t in (0 : ℝ)..((N : ℝ) * sq), f t|
        ≤ ((T - (N : ℝ) * sq) / (T * ((N : ℝ) * sq))) * (L * ((N : ℝ) * sq)) :=
          mul_le_mul_of_nonneg_left hI_N_bd
            (div_nonneg (sub_nonneg.mpr hN_le) (mul_pos hT_pos hNsq_pos).le)
      _ = L * (T - (N : ℝ) * sq) / T := by field_simp [hNsq_pos.ne']
      _ ≤ L * sq / T := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hL0) hT_pos.le
  have htail_div : |(1 / T) * ∫ t in ((N : ℝ) * sq)..T, f t| ≤ L * sq / T := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hT_pos), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hdiff_tail hT_pos.le
  have hLsq_lt : 2 * (L * sq / T) < ε / 2 := by
    rw [show 2 * (L * sq / T) = (4 * (L * sq)) / (2 * T) by ring, div_lt_div_iff₀ (by positivity)
      zero_lt_two]
    have h1 := (div_le_iff₀ hε).mp hT_ge2
    linarith
  have hdecomp : (1 / T) * (∫ t in (0 : ℝ)..T, f t) - M =
      ((1 / ((N : ℝ) * sq)) * (∫ t in (0 : ℝ)..((N : ℝ) * sq), f t) - M) +
      ((1 / T - 1 / ((N : ℝ) * sq)) * ∫ t in (0 : ℝ)..((N : ℝ) * sq), f t) +
      ((1 / T) * ∫ t in ((N : ℝ) * sq)..T, f t) := by
    rw [hsplit]; ring
  calc |(1 / T) * (∫ t in (0 : ℝ)..T, f t) - M|
      ≤ |((1 / ((N : ℝ) * sq)) * (∫ t in (0 : ℝ)..((N : ℝ) * sq), f t) - M) +
          (1 / T - 1 / ((N : ℝ) * sq)) * ∫ t in (0 : ℝ)..((N : ℝ) * sq), f t| +
        |(1 / T) * ∫ t in ((N : ℝ) * sq)..T, f t| := by rw [hdecomp]; exact abs_add_le _ _
    _ ≤ |(1 / ((N : ℝ) * sq)) * (∫ t in (0 : ℝ)..((N : ℝ) * sq), f t) - M| +
          |(1 / T - 1 / ((N : ℝ) * sq)) * ∫ t in (0 : ℝ)..((N : ℝ) * sq), f t| +
        |(1 / T) * ∫ t in ((N : ℝ) * sq)..T, f t| := add_le_add (abs_add_le _ _) le_rfl
    _ < ε / 2 + L * sq / T + L * sq / T := by linarith
    _ < ε := by linarith

/-- **Theorem 1 (ii)–(iii)** continuous-time uniform distribution for Jordan-measurable subsets:
for every `p : P.SystemDomain` and every measurable `S ⊆ P.SystemDomain` whose square projections
have Lebesgue-null boundary, `(1 / T) * ∫ t in 0..T, 1_S(T_α^{(t)} p) → phaseMeasure (S ∩ R(P; α))`.
-/
theorem uniformDistribution_jordanMeasurable (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (p : (twoSquareSystem B hB).SystemDomain)
    (S : Set (twoSquareSystem B hB).SystemDomain) (hSm : MeasurableSet S)
    (hS_bd : ∀ c : twoSquareRegion.squares,
      (volume : Measure (ℝ × ℝ)) (frontier { q : ℝ × ℝ | (c, q) ∈ Subtype.val '' S }) = 0) :
    Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
        (Subtype.val '' S).indicator (fun _ ↦ (1 : ℝ))
          ((twoSquareSystem B hB).dissipativeFlow α t p.1))
      atTop
      (𝓝 (((twoSquareSystem B hB).phaseMeasure
        (S ∩ (twoSquareSystem B hB).recurrentSet α)).toReal)) :=
  by
  classical
  let P := twoSquareSystem B hB
  let sq := √(1 + α ^ 2)
  have hsq : 0 < sq := Real.sqrt_pos.mpr (by positivity)
  let f : ℝ → ℝ := fun t ↦
    (Subtype.val '' S).indicator (fun _ ↦ (1 : ℝ)) (P.dissipativeFlow α t p.1)
  have hme : MeasurableEmbedding (Subtype.val : P.SystemDomain → P.PhaseSpace) :=
    MeasurableEmbedding.subtype_coe
      (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
  have hSm_img : MeasurableSet (Subtype.val '' S) := hme.measurableSet_image.mpr hSm
  have hf_meas : Measurable f := (measurable_const.indicator hSm_img).comp
    (measurable_dissipativeFlow P α p.1)
  have hf_bd : ∀ t : ℝ, |f t| ≤ 1 := fun t ↦ by
    dsimp only [f]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hf_int : ∀ T : ℝ, IntervalIntegrable f volume 0 T := fun T ↦
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hf_bd t)
  refine tendsto_timeAverage_unit_split hsq hf_int (fun t _ ↦ hf_bd t) ?_
  let F (N : ℕ) (s : ℝ) : ℝ := (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, f (((k : ℝ) + s) * sq)
  have hF_meas (N : ℕ) : Measurable (F N) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      hf_meas.comp ((measurable_const.add measurable_id).mul_const sq))
  have hF_bd (N : ℕ) (hN : 1 ≤ N) (s : ℝ) : ‖F N s‖ ≤ 1 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
    calc (1 / (N : ℝ)) * |∑ k ∈ Finset.range N, f (((k : ℝ) + s) * sq)|
        ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, |f (((k : ℝ) + s) * sq)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _k ∈ Finset.range N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hf_bd _) (by positivity)
      _ = 1 := by simp [hNpos.ne']
  have h_eq_int (N : ℕ) (hN : 1 ≤ N) :
      (1 / ((N : ℝ) * sq)) * ∫ t in (0 : ℝ)..((N : ℝ) * sq), f t = ∫ s in Ico (0 : ℝ) 1, F N s := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hmul : ∫ t in (0 : ℝ)..((N : ℝ) * sq), f t = sq * ∫ u in (0 : ℝ)..(N : ℝ), f (u * sq) := by
      have h1 := intervalIntegral.integral_comp_mul_right (f := f)
        (a := (0 : ℝ)) (b := (N : ℝ)) hsq.ne'
      rw [zero_mul, smul_eq_mul] at h1
      calc ∫ t in (0 : ℝ)..((N : ℝ) * sq), f t
          = sq * (sq⁻¹ * ∫ t in (0 : ℝ)..((N : ℝ) * sq), f t) :=
            by rw [← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]
        _ = sq * ∫ u in (0 : ℝ)..(N : ℝ), f (u * sq) := by rw [← h1]
    have hsum_k : ∫ u in (0 : ℝ)..(N : ℝ), f (u * sq) =
        ∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..1, f (((k : ℝ) + s) * sq) := by
      have hint_k : ∀ k : ℕ,
          IntervalIntegrable (fun u ↦ f (u * sq)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        fun k ↦ (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
          (hf_meas.comp (measurable_id.mul_const sq)).aestronglyMeasurable
          (Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hf_bd _)
      have h_adj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
        (n := N) (fun k _ ↦ hint_k k)
      rw [Nat.cast_zero] at h_adj; rw [← h_adj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hs := intervalIntegral.integral_comp_add_right (f := fun u ↦ f (u * sq)) (a := (0 : ℝ))
        (b := 1) (k : ℝ)
      rw [zero_add, add_comm (1 : ℝ) (k : ℝ), ← Nat.cast_succ] at hs
      rw [← hs]
      refine intervalIntegral.integral_congr fun s _ ↦ by rw [add_comm s (k : ℝ)]
    have hint_s (k : ℕ) : IntervalIntegrable (fun s ↦ f (((k : ℝ) + s) * sq)) volume 0 1 :=
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
        (hf_meas.comp ((measurable_const.add measurable_id).mul_const sq)).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hf_bd _)
    have hint_sum (n : ℕ) :
        IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.range n, f (((k : ℝ) + s) * sq)) volume 0 1 := by
      induction n with
      | zero => simp
      | succ n ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hint_s n)
    have hsum_int (n : ℕ) : (∫ s in (0 : ℝ)..1, ∑ k ∈ Finset.range n, f (((k : ℝ) + s) * sq)) =
        ∑ k ∈ Finset.range n, ∫ s in (0 : ℝ)..1, f (((k : ℝ) + s) * sq) := by
      induction n with
      | zero => simp
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        rw [intervalIntegral.integral_add (hint_sum n) (hint_s n), ih]
    rw [hmul, show (1 / ((N : ℝ) * sq)) * (sq * ∫ u in (0 : ℝ)..(N : ℝ), f (u * sq)) =
        (1 / (N : ℝ)) * ∫ u in (0 : ℝ)..(N : ℝ), f (u * sq) by field_simp [hNpos.ne', hsq.ne'],
      hsum_k, ← hsum_int N, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  have hmp_x₀ : MeasurePreserving (fun s : ℝ ↦ Int.fract (p.1.2.1 + s))
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := by
    simpa only [add_comm p.1.2.1] using measurePreserving_fract_add p.1.2.1
  have hx_pos_ae : ∀ᵐ s : ℝ ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 < Int.fract (p.1.2.1 + s) := by
    have hx0 : ∀ᵐ x : ℝ ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 < x := by
      have hm_notpos : MeasurableSet { a : ℝ | ¬ 0 < a } :=
        (measurableSet_lt measurable_const measurable_id).compl
      have hsub_le : { a : ℝ | ¬ 0 < a } ∩ Ico 0 1 ⊆ {0} :=
        fun x ⟨hx1, hx2⟩ ↦ le_antisymm (not_lt.mp hx1) hx2.1
      rw [ae_iff, Measure.restrict_apply hm_notpos]
      exact measure_mono_null hsub_le Real.volume_singleton
    exact hmp_x₀.quasiMeasurePreserving.ae hx0
  have hfr_ae : ∀ᵐ s : ℝ ∂(volume.restrict (Ico (0 : ℝ) 1)),
      AddCircle.haarAddCircle (frontier (circleSliceSet B hB α S (Int.fract (p.1.2.1 + s)))) = 0 :=
    hmp_x₀.quasiMeasurePreserving.ae (circleSliceSet_frontier_null B hB hB_ne hα0 hα S hS_bd)
  obtain ⟨t₁, _, hsync⟩ := twoSquare_flow_eventual_sync B hB hB_ne hα0 hα p
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (t₁ / sq)
  have hpt_ae : ∀ᵐ s : ℝ ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun N ↦ F N s) atTop
        (𝓝 ((AddCircle.haarAddCircle
          (circleSliceSet B hB α S (Int.fract (p.1.2.1 + s)))).toReal)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hx_pos_ae, hfr_ae]
      with s hs_Ico hx_pos hfr_null
    let x_s := Int.fract (p.1.2.1 + s)
    let C_s := circleSliceSet B hB α S x_s
    let E_s : Set (PUnit × AddCircle (1 : ℝ)) := univ ×ˢ C_s
    let p_s : PUnit × AddCircle (1 : ℝ) := ((), (↑(p.1.2.2 + α * s) : AddCircle (1 : ℝ)))
    have hE_bdry : origamiEdgeCircleMeasure PUnit (frontier E_s) = 0 := by
      rw [show frontier E_s = univ ×ˢ frontier C_s by
        rw [frontier_prod_eq, frontier_univ, empty_prod, union_empty, closure_univ],
        origamiEdgeCircleMeasure_def, smul_apply, smul_eq_mul, Measure.prod_prod, hfr_null,
        mul_zero, mul_zero]
    have hE_real : (origamiEdgeCircleMeasure PUnit).real E_s =
        (AddCircle.haarAddCircle C_s).toReal := by
      rw [Measure.real_def, origamiEdgeCircleMeasure_def, smul_apply, smul_eq_mul,
        Measure.prod_prod, Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
        Fintype.card_punit, Nat.cast_one, inv_one, one_mul, one_mul]
    have h_ces := tendsto_cesaro_null_frontier_origamiEdgeMapCircle
      Dynamics.Origami.trivial Dynamics.Origami.isConnected_trivial hα0 hα hE_bdry p_s
    rw [hE_real] at h_ces
    have h_match : ∀ k ≥ K₀, f (((k : ℝ) + s) * sq) =
        (E_s.indicator 1) ((origamiEdgeMapCircle Dynamics.Origami.trivial α)^[k] p_s) := by
      intro k hk
      have ht_nn : 0 ≤ ((k : ℝ) + s) * sq :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg k) hs_Ico.1) hsq.le
      have ht_ge : t₁ ≤ ((k : ℝ) + s) * sq := by
        have h1 : t₁ ≤ (k : ℝ) * sq :=
          ((div_lt_iff₀ hsq).mp (hK₀.trans_le (by exact_mod_cast hk))).le
        nlinarith [hs_Ico.1]
      let qk := P.dissipativeFlowDom α (((k : ℝ) + s) * sq) ht_nn p
      have htor := toUnitTorus_flowWithHoriz P.origami P.edgeTarget (α := α)
        (h := (((k : ℝ) + s) * sq) / sq) (div_nonneg ht_nn hsq.le)
        ⟨(DissipativeSystem.mem_systemDomain_iff.mp p.2).1,
         (DissipativeSystem.mem_systemDomain_iff.mp p.2).2.1⟩
      have hq_dom := DissipativeSystem.mem_systemDomain_iff.mp qk.2
      have hqx : qk.1.2.1 = x_s := by
        have h1 := congrArg Prod.fst htor
        change Int.fract qk.1.2.1 = Int.fract (p.1.2.1 + (((k : ℝ) + s) * sq) / sq) at h1
        rw [mul_div_cancel_right₀ _ hsq.ne', Int.fract_eq_self.mpr ⟨hq_dom.1, hq_dom.2.1⟩,
          show p.1.2.1 + ((k : ℝ) + s) = (p.1.2.1 + s) + ((k : ℤ) : ℝ) by push_cast; ring,
          Int.fract_add_intCast] at h1
        exact h1
      have hqy : qk.1.2.2 = Int.fract (p.1.2.2 + α * s + (k : ℝ) * α) := by
        have h1 := congrArg Prod.snd htor
        change Int.fract qk.1.2.2 = Int.fract (p.1.2.2 + α * ((((k : ℝ) + s) * sq) / sq)) at h1
        rw [mul_div_cancel_right₀ _ hsq.ne',
          Int.fract_eq_self.mpr ⟨hq_dom.2.2.1, hq_dom.2.2.2⟩] at h1
        rw [h1]; congr 1; ring
      have hqk_sync := (hsync _ ht_ge ht_nn).1 (hqx ▸ hx_pos)
      have hqk_c := twoSquare_syncSheet_of_mem_openSyncCore B hB α hqk_sync
      rw [hqx] at hqk_c
      have hz_it : ((origamiEdgeMapCircle Dynamics.Origami.trivial α)^[k] p_s).2 =
          (↑(qk.1.2.2) : AddCircle (1 : ℝ)) := by
        have hit_snd (n : ℕ) :
            ((origamiEdgeMapCircle Dynamics.Origami.trivial α)^[n] p_s).2 =
              (↑(p.1.2.2 + α * s + (n : ℝ) * α) : AddCircle (1 : ℝ)) := by
          induction n with
          | zero => simp [p_s]
          | succ n ihn =>
            rw [Function.iterate_succ_apply', origamiEdgeMapCircle_def]
            dsimp only; rw [ihn, ← AddCircle.coe_add]
            congr 1; push_cast; ring
        rw [hit_snd k, hqy, coe_fract_addCircle]
      have hiff : qk.1 ∈ Subtype.val '' S ↔
          (origamiEdgeMapCircle Dynamics.Origami.trivial α)^[k] p_s ∈ E_s := by
        have hcoe : (AddCircle.equivIco (1 : ℝ) 0 ((origamiEdgeMapCircle
            Dynamics.Origami.trivial α)^[k] p_s).2 : ℝ) = qk.1.2.2 := by
          rw [hz_it, AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0)
            ⟨hq_dom.2.2.1, hq_dom.2.2.2.trans_eq (zero_add 1).symm⟩]
        dsimp only [E_s, C_s, circleSliceSet]
        simp only [mem_prod, mem_univ, true_and, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
          syncCircle, hcoe]
        constructor
        · intro hqS
          refine ⟨qk.1.1, hqk_c.symm, ?_⟩
          rw [← hqx]; exact hqS
        · rintro ⟨c, hc, hmem⟩
          change (qk.1.1, qk.1.2.1, qk.1.2.2) ∈ Subtype.val '' S
          rw [hqx, hqk_c, hc]; exact hmem
      dsimp only [f]; change (Subtype.val '' S).indicator (fun _ ↦ (1 : ℝ)) qk.1 = _
      simp only [Set.indicator_apply, Pi.one_apply, hiff]
    rw [Metric.tendsto_nhds] at h_ces ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h_ces (ε / 2) (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * (K₀ : ℝ) / ε)
    refine eventually_atTop.mpr ⟨max (max N₁ N₂) (K₀ + 1), fun N hN ↦ ?_⟩
    have hN_ge1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have hN_ge2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hN_pos : 0 < N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hdiff : |F N s - birkhoffAverage ℝ (origamiEdgeMapCircle Dynamics.Origami.trivial α)
        (E_s.indicator 1) N p_s| ≤ 2 * (K₀ : ℝ) / (N : ℝ) := by
      dsimp only [F, birkhoffAverage, birkhoffSum]
      rw [smul_eq_mul, one_div, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hNpos),
        ← Finset.sum_sub_distrib]
      have h_le : |∑ k ∈ Finset.range N, (f (((k : ℝ) + s) * sq) -
          (E_s.indicator 1) ((origamiEdgeMapCircle Dynamics.Origami.trivial α)^[k] p_s))| ≤
          ∑ k ∈ Finset.range (min N K₀), (2 : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsub : ∀ k ∈ Finset.range N, |f (((k : ℝ) + s) * sq) -
            (E_s.indicator 1) ((origamiEdgeMapCircle Dynamics.Origami.trivial α)^[k] p_s)| ≤
            if k < K₀ then (2 : ℝ) else 0 := fun k _ ↦ by
          by_cases hk : k < K₀
          · rw [ite_eq_left hk]
            have h1 : |f (((k : ℝ) + s) * sq)| ≤ 1 := hf_bd _
            have h2 : |(E_s.indicator (1 : (PUnit × AddCircle (1 : ℝ)) → ℝ))
                ((origamiEdgeMapCircle Dynamics.Origami.trivial α)^[k] p_s)| ≤ 1 := by
              rw [Set.indicator_apply]; split_ifs <;> norm_num
            linarith [abs_sub (f (((k : ℝ) + s) * sq))
              ((E_s.indicator (1 : (PUnit × AddCircle (1 : ℝ)) → ℝ))
                ((origamiEdgeMapCircle Dynamics.Origami.trivial α)^[k] p_s))]
          · rw [ite_eq_right hk, h_match k (not_lt.mp hk), sub_self, abs_zero]
        refine (Finset.sum_le_sum hsub).trans ?_
        rw [← Finset.sum_filter, show (Finset.range N).filter (· < K₀) = Finset.range (min N K₀)
          from by ext k; simp [Finset.mem_filter, Finset.mem_range, lt_min_iff]]
      refine (mul_le_mul_of_nonneg_left h_le (inv_nonneg.mpr hNpos.le)).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right N K₀) zero_le_two).trans_eq
          (mul_comm _ 2)) hNpos.le
    have hK_lt : 2 * (K₀ : ℝ) / (N : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hNpos zero_lt_two]
      have h1 : 4 * (K₀ : ℝ) / ε < (N : ℝ) := hN₂.trans_le (by exact_mod_cast hN_ge2)
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    have hces_lt := hN₁ N hN_ge1
    rw [Real.dist_eq] at hces_lt ⊢
    linarith [abs_sub_le (F N s) (birkhoffAverage ℝ
      (origamiEdgeMapCircle Dynamics.Origami.trivial α) (E_s.indicator 1) N p_s)
      ((AddCircle.haarAddCircle C_s).toReal)]
  let g : ℝ → ℝ := fun x ↦ (AddCircle.haarAddCircle (circleSliceSet B hB α S x)).toReal
  let W : Set (ℝ × AddCircle (1 : ℝ)) :=
    { q | (syncCircle B α q.1 q.2, q.1, (AddCircle.equivIco (1 : ℝ) 0 q.2 : ℝ)) ∈
        Subtype.val '' S }
  have hWm : MeasurableSet W := by
    have hmΦ : Measurable (fun q : ℝ × AddCircle (1 : ℝ) ↦
        (q.1, (AddCircle.equivIco (1 : ℝ) 0 q.2 : ℝ))) :=
      measurable_fst.prodMk (measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco 1 0).measurable.comp measurable_snd))
    exact ((measurable_syncSheet B α).prodMk measurable_id |>.comp hmΦ) hSm_img
  have hg_eq : g = fun x ↦ (AddCircle.haarAddCircle (Prod.mk x ⁻¹' W)).toReal := funext fun x ↦
    congrArg ENNReal.toReal (congrArg AddCircle.haarAddCircle (by
      ext z; simp only [circleSliceSet, W, syncCircle, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
        mem_preimage]
      exact ⟨fun ⟨_, hc, hmem⟩ ↦ hc ▸ hmem, fun hmem ↦ ⟨_, rfl, hmem⟩⟩))
  have hg_meas : Measurable g := by
    rw [hg_eq]
    exact (measurable_measure_prodMk_left (ν := AddCircle.haarAddCircle) hWm).ennreal_toReal
  have hF_dom : Tendsto (fun N : ℕ ↦ ∫ s in Ico (0 : ℝ) 1, F N s) atTop
      (𝓝 (∫ s in Ico (0 : ℝ) 1, g (Int.fract (p.1.2.1 + s)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (hF_meas N).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ico_lt_top.ne)) ?_ hpt_ae
    intro N; refine Eventually.of_forall fun s ↦ ?_
    cases N with
    | zero => simp [F]
    | succ n => exact hF_bd (n + 1) (Nat.succ_pos n) s
  have hF_lim : Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) * sq)) * ∫ t in (0 : ℝ)..((N : ℝ) * sq), f t)
      atTop (𝓝 (∫ s in Ico (0 : ℝ) 1, g (Int.fract (p.1.2.1 + s)))) :=
    Tendsto.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ (h_eq_int N hN).symm) hF_dom
  let W₀ : Set (ℝ × ℝ) := { q | (syncSheet B α q.1 q.2, q) ∈ Subtype.val '' S }
  have hW₀m : MeasurableSet W₀ := ((measurable_syncSheet B α).prodMk measurable_id) hSm_img
  let Φ : ℝ × AddCircle (1 : ℝ) → ℝ × ℝ := fun q ↦ (q.1, (AddCircle.equivIco (1 : ℝ) 0 q.2 : ℝ))
  have hΦ_mp : MeasurePreserving Φ ((volume.restrict (Ico (0 : ℝ) 1)).prod AddCircle.haarAddCircle)
      (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (MeasurePreserving.id _).prod measurePreserving_equivIco_coe
  have h_int_val : ∫ s in Ico (0 : ℝ) 1, g (Int.fract (p.1.2.1 + s)) =
      (P.phaseMeasure (S ∩ P.recurrentSet α)).toReal := by
    have h1 : ∫ s in Ico (0 : ℝ) 1, g (Int.fract (p.1.2.1 + s)) = ∫ x in Ico (0 : ℝ) 1, g x := by
      conv_rhs => rw [← hmp_x₀.map_eq]
      rw [integral_map hmp_x₀.measurable.aemeasurable hg_meas.aestronglyMeasurable]
    have h2 : ∫ x in Ico (0 : ℝ) 1, g x =
        ((volume.restrict (Ico (0 : ℝ) 1)).prod AddCircle.haarAddCircle W).toReal := by
      rw [hg_eq, integral_toReal (measurable_measure_prodMk_left hWm).aemeasurable
        (Eventually.of_forall fun _ ↦ measure_lt_top _ _), ← Measure.prod_apply hWm]
    have h3 : ((volume.restrict (Ico (0 : ℝ) 1)).prod AddCircle.haarAddCircle) W =
        (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)) W₀ := by
      rw [show W = Φ ⁻¹' W₀ from rfl, hΦ_mp.measure_preimage hW₀m.nullMeasurableSet]
    have h4 : P.phaseMeasure (S ∩ P.recurrentSet α) =
        (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)) W₀ := by
      have h_rec : P.phaseMeasure (S ∩ P.recurrentSet α) =
          P.phaseMeasure (S ∩ openSyncCore B hB α) :=
        measure_congr ((openSyncCore_ae_eq_recurrentSet B hB hB_ne hα0 hα).symm.mono
          fun _ hp ↦ and_congr_right fun _ ↦ hp)
      rw [h_rec, P.phaseMeasure_apply,
        Measure.prod_apply (hme.measurableSet_image.mpr
          (hSm.inter (measurableSet_openSyncCore B hB α))),
        lintegral_count, tsum_fintype]
      obtain ⟨N₀, _, hN₀_back, _⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
      have hbranch (c : twoSquareRegion.squares) :
          volume (Prod.mk c ⁻¹' (Subtype.val '' (S ∩ openSyncCore B hB α))) =
            (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))
              (W₀ ∩ { q | syncSheet B α q.1 q.2 = c }) := by
        have hsub : Prod.mk c ⁻¹' (Subtype.val '' (S ∩ openSyncCore B hB α)) ⊆
            Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
          rintro q ⟨⟨⟨c', x', y'⟩, hdom⟩, _, h_eq⟩
          have hd := DissipativeSystem.mem_systemDomain_iff.mp hdom
          have hq_eq : (x', y') = q := congrArg Prod.snd h_eq
          rw [← hq_eq]
          exact ⟨⟨hd.1, hd.2.1⟩, ⟨hd.2.2.1, hd.2.2.2⟩⟩
        rw [← inter_eq_left.mpr hsub, ← Measure.restrict_apply
          (measurable_prodMk_left (hme.measurableSet_image.mpr
            (hSm.inter (measurableSet_openSyncCore B hB α))))]
        refine measure_congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico),
          twoSquare_ae_clean B hB α] with q hqI ⟨hx_pos, hclean⟩
        let qd : P.SystemDomain := ⟨(c, q), DissipativeSystem.mem_systemDomain_iff.mpr
          ⟨hqI.1.1, hqI.1.2, hqI.2.1, hqI.2.2⟩⟩
        obtain ⟨k, _, hk_int⟩ := hN₀_back (q.2 - α * q.1)
        have hiff_sync := (openSyncCore_iff_swap_mem_reverseFlowZone B hB α qd hclean ⟨k, hk_int⟩
          hx_pos).1
        refine ⟨?_, ?_⟩
        · rintro ⟨p', ⟨hpS, hp_sync⟩, hp_eq⟩
          have hp_d : p' = qd := Subtype.ext hp_eq
          have hsc : qd.1.1 = syncSheet B α q.1 q.2 := hiff_sync.mp (hp_d ▸ hp_sync)
          refine ⟨⟨p', hpS, ?_⟩, hsc.symm⟩
          change p'.1 = (syncSheet B α q.1 q.2, q)
          rw [hp_eq, ← hsc]
        · rintro ⟨hqW, hsc⟩
          have hmemS : qd ∈ S := by
            obtain ⟨p', hpS, hp_eq⟩ := hqW
            have hp_d : p' = qd := Subtype.ext (by change p'.1 = (c, q); rw [hp_eq, hsc])
            exact hp_d ▸ hpS
          exact ⟨qd, ⟨hmemS, hiff_sync.mpr hsc.symm⟩, rfl⟩
      rw [show (∑ c : twoSquareRegion.squares,
            volume (Prod.mk c ⁻¹' (Subtype.val '' (S ∩ openSyncCore B hB α)))) =
          ∑ c : twoSquareRegion.squares, (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))
            (W₀ ∩ { q | syncSheet B α q.1 q.2 = c }) from
        Finset.sum_congr rfl fun c _ ↦ hbranch c]
      have hsum2 : (∑ c : twoSquareRegion.squares,
          (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))
            (W₀ ∩ { q | syncSheet B α q.1 q.2 = c })) =
          (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))
            (W₀ ∩ { q | syncSheet B α q.1 q.2 = twoSq0 }) +
          (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))
            (W₀ ∩ { q | syncSheet B α q.1 q.2 = twoSq1 }) := by
        rw [Fintype.sum_eq_add twoSq0 twoSq1 twoSq0_ne_twoSq1 fun x hx ↦
          (twoSquare_cases x).elim (fun h ↦ False.elim (hx.1 h))
            (fun h ↦ False.elim (hx.2 h))]
      change (∑ c : twoSquareRegion.squares,
        (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))
          (W₀ ∩ { q | syncSheet B α q.1 q.2 = c })) = _
      have hdisj : Disjoint (W₀ ∩ { q | syncSheet B α q.1 q.2 = twoSq0 })
          (W₀ ∩ { q | syncSheet B α q.1 q.2 = twoSq1 }) :=
        disjoint_left.mpr fun q h0 h1 ↦ twoSq0_ne_twoSq1 (h0.2.symm.trans h1.2)
      rw [hsum2, ← measure_union hdisj
          (hW₀m.inter ((measurable_syncSheet B α) (measurableSet_singleton twoSq1)))]
      congr 1; ext q; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ h0.1) (fun h1 ↦ h1.1), fun hqW ↦
        (twoSquare_cases (syncSheet B α q.1 q.2)).elim (fun h0 ↦ Or.inl ⟨hqW, h0⟩)
          (fun h1 ↦ Or.inr ⟨hqW, h1⟩)⟩
    rw [h1, h2, h3, h4]
  exact h_int_val ▸ hF_lim

/-- **Theorem 1 (ii)–(iii)** continuous-time uniform distribution for square-wise continuous
observables `φ : twoSquareRegion.squares → C(ℝ × ℝ, ℝ)`. -/
theorem uniformDistribution_continuous (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (p : (twoSquareSystem B hB).SystemDomain)
    (φ : twoSquareRegion.squares → C(ℝ × ℝ, ℝ)) :
    Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
        φ ((twoSquareSystem B hB).dissipativeFlow α t p.1).1
          ((twoSquareSystem B hB).dissipativeFlow α t p.1).2)
      atTop
      (𝓝 (∫ q in (twoSquareSystem B hB).recurrentSet α, φ q.1.1 q.1.2
        ∂(twoSquareSystem B hB).phaseMeasure)) := by
  classical
  let P := twoSquareSystem B hB
  let φ' : twoSquareRegion.squares → C(ℝ × ℝ, ℝ) := φ
  change Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
      φ' (P.dissipativeFlow α t p.1).1 (P.dissipativeFlow α t p.1).2)
    atTop (𝓝 (∫ q in P.recurrentSet α, φ' q.1.1 q.1.2 ∂P.phaseMeasure))
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let Mφ : ℝ := max (sSup ((fun q ↦ |φ' twoSq0 q|) '' K)) (sSup ((fun q ↦ |φ' twoSq1 q|) '' K))
  have hMφ : ∀ c : twoSquareRegion.squares, ∀ q ∈ K, |φ' c q| ≤ Mφ := fun c q hq ↦ by
    rcases twoSquare_cases c with h | h <;> rw [h]
    · exact (le_csSup (hK.image (φ' twoSq0).continuous.abs).bddAbove ⟨q, hq, rfl⟩).trans
        (le_max_left _ _)
    · exact (le_csSup (hK.image (φ' twoSq1).continuous.abs).bddAbove ⟨q, hq, rfl⟩).trans
        (le_max_right _ _)
  have hφ_meas : Measurable (fun q : P.PhaseSpace ↦ φ' q.1 q.2) := by
    rw [show (fun q : P.PhaseSpace ↦ φ' q.1 q.2) = fun q : P.PhaseSpace ↦
        if (q.1 : twoSquareRegion.squares) = twoSq0 then φ twoSq0 q.2 else φ twoSq1 q.2 from
        funext fun q ↦ by
      dsimp only [φ', P]
      split_ifs with h0
      · rw [h0]
      · rw [(twoSquare_cases q.1).resolve_left h0]]
    exact Measurable.ite
      (measurable_fst (measurableSet_singleton (twoSq0 : twoSquareRegion.squares)))
      ((φ twoSq0).continuous.measurable.comp measurable_snd)
      ((φ twoSq1).continuous.measurable.comp measurable_snd)
  have hφ_int_dom : IntegrableOn (fun q : P.SystemDomain ↦ φ' q.1.1 q.1.2)
      (P.recurrentSet α) P.phaseMeasure := by
    have : IsFiniteMeasure (P.phaseMeasure.restrict (P.recurrentSet α)) :=
      ⟨by rw [Measure.restrict_apply_univ, phaseMeasure_recurrentSet B hB hB_ne hα0 hα]
          exact ENNReal.one_lt_top⟩
    refine Integrable.of_bound (hφ_meas.comp measurable_subtype_coe).aestronglyMeasurable Mφ
      (Eventually.of_forall fun q ↦ ?_)
    have hq_dom := DissipativeSystem.mem_systemDomain_iff.mp q.2
    rw [Real.norm_eq_abs]
    exact hMφ q.1.1 q.1.2 ⟨⟨hq_dom.1, hq_dom.2.1.le⟩, ⟨hq_dom.2.2.1, hq_dom.2.2.2.le⟩⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, huc₀⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (φ' twoSq0).continuous.continuousOn) (ε / 4) (by linarith)
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (φ' twoSq1).continuous.continuousOn) (ε / 4) (by linarith)
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  let G (c : twoSquareRegion.squares) (i j : Fin m) : Set P.SystemDomain :=
    { q | q.1.1 = c ∧ q.1.2.1 ∈ Ico ((i : ℝ) / m) (((i : ℝ) + 1) / m) ∧
      q.1.2.2 ∈ Ico ((j : ℝ) / m) (((j : ℝ) + 1) / m) }
  have hG_m (c : twoSquareRegion.squares) (i j : Fin m) : MeasurableSet (G c i j) :=
    ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton c)).inter
      (((measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)) measurableSet_Ico).inter
        ((measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)) measurableSet_Ico))
  have hG_bd (c : twoSquareRegion.squares) (i j : Fin m) (c' : twoSquareRegion.squares) :
      (volume : Measure (ℝ × ℝ))
        (frontier { q : ℝ × ℝ | (c', q) ∈ Subtype.val '' G c i j }) = 0 := by
    by_cases hcc : c' = c
    · subst hcc
      have hi1 : (i : ℝ) / m < ((i : ℝ) + 1) / m :=
        div_lt_div_of_pos_right (by linarith) hm_pos
      have hj1 : (j : ℝ) / m < ((j : ℝ) + 1) / m :=
        div_lt_div_of_pos_right (by linarith) hm_pos
      have hset : { q : ℝ × ℝ | (c', q) ∈ Subtype.val '' G c' i j } =
          Ico ((i : ℝ) / m) (((i : ℝ) + 1) / m) ×ˢ Ico ((j : ℝ) / m) (((j : ℝ) + 1) / m) := by
        ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_image, Subtype.exists, G, mem_prod, mem_Ico]
        constructor
        · rintro ⟨_, _, ⟨_, hx, hy⟩, h_eq⟩
          have h1x := congrArg (fun z : P.PhaseSpace ↦ z.2.1) h_eq
          have h1y := congrArg (fun z : P.PhaseSpace ↦ z.2.2) h_eq
          dsimp only at h1x h1y; rw [← h1x, ← h1y]; exact ⟨hx, hy⟩
        · rintro ⟨hx, hy⟩
          have hi_lt : ((i : ℝ) + 1) / m ≤ 1 := (div_le_one hm_pos).mpr
            (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
          have hj_lt : ((j : ℝ) + 1) / m ≤ 1 := (div_le_one hm_pos).mpr
            (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
          have hdom : (c', x, y) ∈ P.systemDomain := DissipativeSystem.mem_systemDomain_iff.mpr
            ⟨(div_nonneg (Nat.cast_nonneg i) hm_pos.le).trans hx.1, hx.2.trans_le hi_lt,
             (div_nonneg (Nat.cast_nonneg j) hm_pos.le).trans hy.1, hy.2.trans_le hj_lt⟩
          exact ⟨(c', x, y), hdom, ⟨rfl, hx, hy⟩, rfl⟩
      rw [hset, frontier_prod_eq, frontier_Ico hi1, frontier_Ico hj1]
      have hfr1 : (volume : Measure ℝ) {(i : ℝ) / m, ((i : ℝ) + 1) / m} = 0 :=
        measure_union_null Real.volume_singleton Real.volume_singleton
      have hfr2 : (volume : Measure ℝ) {(j : ℝ) / m, ((j : ℝ) + 1) / m} = 0 :=
        measure_union_null Real.volume_singleton Real.volume_singleton
      rw [Measure.volume_eq_prod]
      exact measure_union_null (by rw [Measure.prod_prod, hfr2, mul_zero])
        (by rw [Measure.prod_prod, hfr1, zero_mul])
    · have hset : { q : ℝ × ℝ | (c', q) ∈ Subtype.val '' G c i j } = ∅ := by
        ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_image, Subtype.exists, G, mem_empty_iff_false,
          iff_false, not_exists, not_and]
        rintro _ _ ⟨rfl, _⟩ h_eq; exact hcc (congrArg Prod.fst h_eq).symm
      rw [hset, frontier_empty, measure_empty]
  let idx : ℝ → Fin m := fun x ↦ ⟨min (⌊x * m⌋.toNat) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hidx_mem {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
      x ∈ Ico ((idx x : ℝ) / m) (((idx x : ℝ) + 1) / m) := by
    have hxm_lt : x * m < m := (mul_lt_iff_lt_one_left hm_pos).mpr hx.2
    have hfl_lt : ⌊x * m⌋ < (m : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hxm_lt)
    have hfl_nn : 0 ≤ ⌊x * m⌋ := Int.floor_nonneg.mpr (mul_nonneg hx.1 hm_pos.le)
    have htoNat : ⌊x * m⌋.toNat ≤ n := by omega
    have hidx_eq : (idx x : ℕ) = ⌊x * m⌋.toNat := min_eq_left htoNat
    rw [hidx_eq,
      show (⌊x * m⌋.toNat : ℝ) = (⌊x * m⌋ : ℝ) by exact_mod_cast Int.toNat_of_nonneg hfl_nn]
    exact ⟨(div_le_iff₀ hm_pos).mpr (Int.floor_le (x * m)),
      (lt_div_iff₀ hm_pos).mpr (Int.lt_floor_add_one (x * m))⟩
  have hG_uniq (q : P.SystemDomain) : ∃! t : twoSquareRegion.squares × Fin m × Fin m,
      q ∈ G t.1 t.2.1 t.2.2 := by
    have hqd := DissipativeSystem.mem_systemDomain_iff.mp q.2
    refine ⟨(q.1.1, idx q.1.2.1, idx q.1.2.2),
      ⟨rfl, hidx_mem ⟨hqd.1, hqd.2.1⟩, hidx_mem ⟨hqd.2.2.1, hqd.2.2.2⟩⟩, ?_⟩
    rintro ⟨c, i, j⟩ ⟨hc, hi, hj⟩
    have hfin_eq {u : ℝ} {k₁ k₂ : Fin m} (hk₁ : u ∈ Ico ((k₁ : ℝ) / m) (((k₁ : ℝ) + 1) / m))
        (hk₂ : u ∈ Ico ((k₂ : ℝ) / m) (((k₂ : ℝ) + 1) / m)) : k₁ = k₂ := by
      ext; by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : ((k₁ : ℝ) + 1) / m ≤ (k₂ : ℝ) / m :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hm_pos.le
        linarith [hk₁.2, hk₂.1]
      · have hle : ((k₂ : ℝ) + 1) / m ≤ (k₁ : ℝ) / m :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hm_pos.le
        linarith [hk₂.2, hk₁.1]
    exact Prod.ext hc.symm (Prod.ext (hfin_eq hi (hidx_mem ⟨hqd.1, hqd.2.1⟩))
      (hfin_eq hj (hidx_mem ⟨hqd.2.2.1, hqd.2.2.2⟩)))
  let ψ (x : P.PhaseSpace) : ℝ :=
    ∑ t ∈ (Finset.univ : Finset (twoSquareRegion.squares × Fin m × Fin m)),
      φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) * (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 x
  have hψ_close (q : P.SystemDomain) : |φ' q.1.1 q.1.2 - ψ q.1| < ε / 4 := by
    obtain ⟨t₀, ht₀_mem, ht₀_uniq⟩ := hG_uniq q
    have h_ind (t : twoSquareRegion.squares × Fin m × Fin m) :
        (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : P.PhaseSpace → ℝ) q.1 =
          if t = t₀ then 1 else 0 := by
      by_cases h : t = t₀
      · subst h
        rw [ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim)]
        exact Set.indicator_of_mem
          (s := Subtype.val '' G t.1 t.2.1 t.2.2) (a := q.1) ⟨q, ht₀_mem, rfl⟩ _
      · rw [ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)]
        exact Set.indicator_of_notMem
          (s := Subtype.val '' G t.1 t.2.1 t.2.2) (a := q.1)
          (fun ⟨q', hq', hqq⟩ ↦ h (ht₀_uniq t (Subtype.ext hqq ▸ hq'))) _
    have hψ_val : ψ q.1 = φ' t₀.1 ((t₀.2.1 : ℝ) / m, (t₀.2.2 : ℝ) / m) := by
      dsimp only [ψ]
      simp_rw [h_ind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hψ_val, ← ht₀_mem.1]
    have hq_dom := DissipativeSystem.mem_systemDomain_iff.mp q.2
    have hqK : q.1.2 ∈ K := ⟨⟨hq_dom.1, hq_dom.2.1.le⟩, ⟨hq_dom.2.2.1, hq_dom.2.2.2.le⟩⟩
    have hgK : (((t₀.2.1 : ℝ) / m, (t₀.2.2 : ℝ) / m) : ℝ × ℝ) ∈ K :=
      ⟨⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        (div_le_one hm_pos).mpr (by exact_mod_cast t₀.2.1.isLt.le)⟩,
       ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        (div_le_one hm_pos).mpr (by exact_mod_cast t₀.2.2.isLt.le)⟩⟩
    have hdist : dist q.1.2 ((t₀.2.1 : ℝ) / m, (t₀.2.2 : ℝ) / m) < δ := by
      have h1 : |q.1.2.1 - (t₀.2.1 : ℝ) / m| < 1 / (m : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht₀_mem.2.1.1)]
        have := ht₀_mem.2.1.2
        rw [add_div] at this; linarith
      have h2 : |q.1.2.2 - (t₀.2.2 : ℝ) / m| < 1 / (m : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht₀_mem.2.2.1)]
        have := ht₀_mem.2.2.2
        rw [add_div] at this; linarith
      exact (max_lt h1 h2).trans (by exact_mod_cast hn)
    rcases twoSquare_cases q.1.1 with hc | hc <;> rw [hc]
    · exact huc₀ q.1.2 hqK _ hgK (hdist.trans_le (min_le_left _ _))
    · exact huc₁ q.1.2 hqK _ hgK (hdist.trans_le (min_le_right _ _))
  have hme : MeasurableEmbedding (Subtype.val : P.SystemDomain → P.PhaseSpace) :=
    MeasurableEmbedding.subtype_coe
      (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
  have h_term_int (t : twoSquareRegion.squares × Fin m × Fin m) :
      IntegrableOn (fun q : P.SystemDomain ↦
        φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
          (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 q.1)
        (P.recurrentSet α) P.phaseMeasure := by
    have hm_t := hme.measurableSet_image.mpr (hG_m t.1 t.2.1 t.2.2)
    have : IsFiniteMeasure (P.phaseMeasure.restrict (P.recurrentSet α)) :=
      ⟨by rw [Measure.restrict_apply_univ, phaseMeasure_recurrentSet B hB hB_ne hα0 hα]
          exact ENNReal.one_lt_top⟩
    refine Integrable.const_mul (Integrable.of_bound ((measurable_const.indicator hm_t).comp
      measurable_subtype_coe).aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ ?_)) _
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, Set.indicator_apply]
    change |if _ then (1 : ℝ) else 0| ≤ 1
    split_ifs <;> norm_num
  have hψ_dom_int : IntegrableOn (fun q : P.SystemDomain ↦ ψ q.1)
      (P.recurrentSet α) P.phaseMeasure := by
    change IntegrableOn (fun q : P.SystemDomain ↦ ∑ t ∈ Finset.univ, _) _ _
    refine Finset.induction_on (Finset.univ : Finset (twoSquareRegion.squares × Fin m × Fin m))
      (by simp only [Finset.sum_empty]; exact integrableOn_zero) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (h_term_int a).add ih
  have h_int_ψ : ∫ q in P.recurrentSet α, ψ q.1 ∂P.phaseMeasure =
      ∑ t ∈ (Finset.univ : Finset (twoSquareRegion.squares × Fin m × Fin m)),
        φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
          (P.phaseMeasure (G t.1 t.2.1 t.2.2 ∩ P.recurrentSet α)).toReal := by
    dsimp only [ψ]
    have hsum_int_aux : ∀ s : Finset (twoSquareRegion.squares × Fin m × Fin m),
        IntegrableOn (fun q : P.SystemDomain ↦
          ∑ t ∈ s, φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
            (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 q.1)
          (P.recurrentSet α) P.phaseMeasure := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
      | @insert b s' hb ih' => simp_rw [Finset.sum_insert hb]; exact (h_term_int b).add ih'
    have hsum_int : ∀ s : Finset (twoSquareRegion.squares × Fin m × Fin m),
        ∫ q in P.recurrentSet α, (∑ t ∈ s, φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
            (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 q.1) ∂P.phaseMeasure =
          ∑ t ∈ s, ∫ q in P.recurrentSet α, φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
            (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 q.1 ∂P.phaseMeasure := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty, integral_zero]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (h_term_int a) (hsum_int_aux s), ih]
    rw [hsum_int]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hpre : (fun q : P.SystemDomain ↦
        (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : P.PhaseSpace → ℝ) q.1) =
        (G t.1 t.2.1 t.2.2).indicator (1 : P.SystemDomain → ℝ) := funext fun q ↦ by
      simp only [Set.indicator_apply, mem_image, Subtype.exists]
      refine if_congr ⟨fun ⟨q', hdom, hq', h_eq⟩ ↦
          (show (⟨q', hdom⟩ : P.SystemDomain) = q from Subtype.ext h_eq) ▸ hq',
        fun hq ↦ ⟨q.1, q.2, hq, rfl⟩⟩ rfl rfl
    rw [hpre, setIntegral_indicator (hG_m t.1 t.2.1 t.2.2)]
    change ∫ _ in P.recurrentSet α ∩ G t.1 t.2.1 t.2.2, (1 : ℝ) ∂P.phaseMeasure = _
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, inter_comm]
  have h_int_diff : |∫ q in P.recurrentSet α, φ' q.1.1 q.1.2 ∂P.phaseMeasure -
      ∫ q in P.recurrentSet α, ψ q.1 ∂P.phaseMeasure| ≤ ε / 4 := by
    rw [← integral_sub hφ_int_dom hψ_dom_int]
    have : IsFiniteMeasure (P.phaseMeasure.restrict (P.recurrentSet α)) :=
      ⟨by rw [Measure.restrict_apply_univ, phaseMeasure_recurrentSet B hB hB_ne hα0 hα]
          exact ENNReal.one_lt_top⟩
    have hle := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := P.phaseMeasure.restrict (P.recurrentSet α))
      (f := fun q : P.SystemDomain ↦ φ' q.1.1 q.1.2 - ψ q.1) (C := ε / 4)
      (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact (hψ_close q).le)
    rw [Real.norm_eq_abs, Measure.real_def, Measure.restrict_apply_univ,
      phaseMeasure_recurrentSet B hB hB_ne hα0 hα, ENNReal.toReal_one, mul_one] at hle
    exact hle
  have h_term (t : twoSquareRegion.squares × Fin m × Fin m) :
      Tendsto (fun T : ℝ ↦ φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
          ((1 / T) * ∫ s in (0 : ℝ)..T,
            (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 (P.dissipativeFlow α s p.1)))
        atTop (𝓝 (φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
          (P.phaseMeasure (G t.1 t.2.1 t.2.2 ∩ P.recurrentSet α)).toReal)) :=
    (uniformDistribution_jordanMeasurable B hB hB_ne hα0 hα p (G t.1 t.2.1 t.2.2)
      (hG_m t.1 t.2.1 t.2.2) (hG_bd t.1 t.2.1 t.2.2)).const_mul _
  have h_sum_lim : Tendsto (fun T : ℝ ↦ (1 / T) * ∫ s in (0 : ℝ)..T, ψ (P.dissipativeFlow α s p.1))
      atTop (𝓝 (∫ q in P.recurrentSet α, ψ q.1 ∂P.phaseMeasure)) := by
    rw [h_int_ψ]
    have h_ev : ∀ᶠ T : ℝ in atTop, (1 / T) * ∫ s in (0 : ℝ)..T, ψ (P.dissipativeFlow α s p.1) =
        ∑ t ∈ (Finset.univ : Finset (twoSquareRegion.squares × Fin m × Fin m)),
          φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
            ((1 / T) * ∫ s in (0 : ℝ)..T,
              (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 (P.dissipativeFlow α s p.1)) :=
      Eventually.of_forall fun T ↦ by
        dsimp only [ψ]
        have hint_t (t : twoSquareRegion.squares × Fin m × Fin m) :
            IntervalIntegrable (fun s ↦ φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
              (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : P.PhaseSpace → ℝ)
                (P.dissipativeFlow α s p.1)) volume 0 T := by
          have hm_t := hme.measurableSet_image.mpr (hG_m t.1 t.2.1 t.2.2)
          refine (intervalIntegrable_const
            (c := |φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m)|)).mono_fun'
            ((measurable_const.mul ((measurable_const.indicator hm_t).comp
              (measurable_dissipativeFlow P α p.1))).aestronglyMeasurable)
            (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, Set.indicator_apply]
          split_ifs <;> simp [abs_nonneg]
        have hsum_int_t : ∀ s : Finset (twoSquareRegion.squares × Fin m × Fin m),
            IntervalIntegrable (fun u ↦ ∑ t ∈ s, φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
              (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : P.PhaseSpace → ℝ)
                (P.dissipativeFlow α u p.1)) volume 0 T := fun s ↦ by
          induction s using Finset.induction with
          | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
          | @insert b s' hb ih' => simp_rw [Finset.sum_insert hb]; exact (hint_t b).add ih'
        have hsum_int : ∫ s in (0 : ℝ)..T,
              ∑ t : twoSquareRegion.squares × Fin m × Fin m,
                φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
                  (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : P.PhaseSpace → ℝ)
                    (P.dissipativeFlow α s p.1) =
            ∑ t : twoSquareRegion.squares × Fin m × Fin m,
              ∫ s in (0 : ℝ)..T, φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
                (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : P.PhaseSpace → ℝ)
                  (P.dissipativeFlow α s p.1) := by
          refine Finset.induction_on
            (Finset.univ : Finset (twoSquareRegion.squares × Fin m × Fin m))
            (by simp only [Finset.sum_empty, intervalIntegral.integral_zero]) (fun a s ha ih ↦ ?_)
          simp_rw [Finset.sum_insert ha]
          rw [intervalIntegral.integral_add (hint_t a) (hsum_int_t s), ih]
        rw [hsum_int, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, mul_left_comm]
    have h_sum_t : Tendsto (fun T : ℝ ↦ ∑ t ∈ (Finset.univ : Finset
        (twoSquareRegion.squares × Fin m × Fin m)),
        φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
          ((1 / T) * ∫ s in (0 : ℝ)..T,
            (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 (P.dissipativeFlow α s p.1)))
        atTop (𝓝 (∑ t ∈ (Finset.univ : Finset (twoSquareRegion.squares × Fin m × Fin m)),
          φ' t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
            (P.phaseMeasure (G t.1 t.2.1 t.2.2 ∩ P.recurrentSet α)).toReal)) := by
      refine Finset.induction_on (Finset.univ : Finset (twoSquareRegion.squares × Fin m × Fin m))
        (by simp only [Finset.sum_empty]; exact tendsto_const_nhds) fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (h_term a).add ih
    exact h_sum_t.congr' (h_ev.mono fun _ h ↦ h.symm)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h_sum_lim (ε / 4) (by linarith))
  refine eventually_atTop.mpr ⟨max T₁ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT)
  have hT1 := hT₁ T ((le_max_left _ _).trans hT)
  rw [Real.dist_eq] at hT1 ⊢
  let Iφ := (1 / T) * ∫ t in (0 : ℝ)..T,
      φ' (P.dissipativeFlow α t p.1).1 (P.dissipativeFlow α t p.1).2
  let Iψ := (1 / T) * ∫ s in (0 : ℝ)..T, ψ (P.dissipativeFlow α s p.1)
  let Jφ := ∫ q in P.recurrentSet α, φ' q.1.1 q.1.2 ∂P.phaseMeasure
  let Jψ := ∫ q in P.recurrentSet α, ψ q.1 ∂P.phaseMeasure
  have h_time_diff : |Iφ - Iψ| ≤ ε / 4 := by
    have hφ_flow_int : IntervalIntegrable (fun s ↦ φ' (P.dissipativeFlow α s p.1).1
        (P.dissipativeFlow α s p.1).2) volume 0 T :=
      (intervalIntegrable_const (c := Mφ)).mono_fun'
        (hφ_meas.comp (measurable_dissipativeFlow P α p.1)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
          rw [uIoc_of_le hT_pos.le] at hs
          have hmem := DissipativeSystem.mem_systemDomain_iff.mp
            (P.dissipativeFlow_mem_systemDomain α hs.1.le p.2)
          dsimp only; rw [Real.norm_eq_abs]
          exact hMφ _ _ ⟨⟨hmem.1, hmem.2.1.le⟩, ⟨hmem.2.2.1, hmem.2.2.2.le⟩⟩)
    have hψ_flow_int : IntervalIntegrable (fun s ↦ ψ (P.dissipativeFlow α s p.1)) volume 0 T := by
      have hm_ψ : Measurable ψ := Finset.measurable_sum _ fun t _ ↦
        measurable_const.mul
          (measurable_const.indicator (hme.measurableSet_image.mpr (hG_m t.1 t.2.1 t.2.2)))
      exact (intervalIntegrable_const (c := Mφ + ε / 4)).mono_fun'
        (hm_ψ.comp (measurable_dissipativeFlow P α p.1)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
          rw [uIoc_of_le hT_pos.le] at hs
          let q : P.SystemDomain := ⟨P.dissipativeFlow α s p.1,
            P.dissipativeFlow_mem_systemDomain α hs.1.le p.2⟩
          have hmem := DissipativeSystem.mem_systemDomain_iff.mp q.2
          have h1 := hMφ q.1.1 q.1.2 ⟨⟨hmem.1, hmem.2.1.le⟩, ⟨hmem.2.2.1, hmem.2.2.2.le⟩⟩
          have h2 := hψ_close q
          have h3 : |ψ (P.dissipativeFlow α s p.1)| ≤
              |φ' q.1.1 q.1.2| + |φ' q.1.1 q.1.2 - ψ q.1| := calc
            |ψ (P.dissipativeFlow α s p.1)|
                = |φ' q.1.1 q.1.2 - (φ' q.1.1 q.1.2 - ψ q.1)| :=
                  congrArg abs (by change ψ q.1 = _; ring)
            _ ≤ |φ' q.1.1 q.1.2| + |φ' q.1.1 q.1.2 - ψ q.1| := abs_sub _ _
          dsimp only; rw [Real.norm_eq_abs]; linarith)
    dsimp only [Iφ, Iψ]
    rw [← mul_sub (1 / T), ← intervalIntegral.integral_sub hφ_flow_int hψ_flow_int, abs_mul,
      abs_of_pos (one_div_pos.mpr hT_pos)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ φ' (P.dissipativeFlow α s p.1).1 (P.dissipativeFlow α s p.1).2 -
        ψ (P.dissipativeFlow α s p.1))
      (a := 0) (b := T) (C := ε / 4) fun s hs ↦ by
        rw [uIoc_of_le hT_pos.le] at hs
        let q : P.SystemDomain := ⟨P.dissipativeFlow α s p.1,
          P.dissipativeFlow_mem_systemDomain α hs.1.le p.2⟩
        rw [Real.norm_eq_abs]; exact (hψ_close q).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT_pos] at hle
    calc (1 / T) * |∫ s in (0 : ℝ)..T, (φ' (P.dissipativeFlow α s p.1).1
            (P.dissipativeFlow α s p.1).2 - ψ (P.dissipativeFlow α s p.1))|
        ≤ (1 / T) * (ε / 4 * T) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 4 := by field_simp [hT_pos.ne']
  change |Iφ - Jφ| < ε
  have hT1' : |Iψ - Jψ| < ε / 4 := hT1
  have h_id' : |Jψ - Jφ| ≤ ε / 4 := by rw [abs_sub_comm]; exact h_int_diff
  linarith [abs_sub_le Iφ Iψ Jφ, abs_sub_le Iψ Jψ Jφ]

/-- **Theorem 1** (`thm1` of `arXiv:2404.00078`, Section 2): complete decomposition, invariance,
eventual capture, and continuous-time uniform distribution on the modified 2-square torus
`twoSquareSystem B hB` for any finite interval union `B` with nonempty interior and irrational
slope `α > 0`. -/
theorem thm1 (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    ((twoSquareSystem B hB).IsSlopePolygonUnion α ((twoSquareSystem B hB).recurrentSet α) ∧
      (twoSquareSystem B hB).phaseMeasure ((twoSquareSystem B hB).recurrentSet α) = 1) ∧
    ((twoSquareSystem B hB).IsSlopePolygonUnion α ((twoSquareSystem B hB).transientSet α) ∧
      (twoSquareSystem B hB).phaseMeasure ((twoSquareSystem B hB).transientSet α) = 1) ∧
    (∀ p ∈ (twoSquareSystem B hB).recurrentSet α, ∀ t : ℝ, ∀ ht : 0 ≤ t,
      (twoSquareSystem B hB).dissipativeFlowDom α t ht p ∈
        (twoSquareSystem B hB).reverseFlowComplement α) ∧
    (∀ᵐ p ∂(twoSquareSystem B hB).phaseMeasure,
      p ∈ (twoSquareSystem B hB).recurrentSet α → ∀ t : ℝ, ∀ ht : 0 ≤ t,
        (twoSquareSystem B hB).dissipativeFlowDom α t ht p ∈
          (twoSquareSystem B hB).recurrentSet α) ∧
    (∀ p : (twoSquareSystem B hB).SystemDomain, ∃ t₁ : ℝ, 0 ≤ t₁ ∧
      ∀ t ≥ t₁, ∀ ht : 0 ≤ t,
        (twoSquareSystem B hB).dissipativeFlowDom α t ht p ∈
          (twoSquareSystem B hB).recurrentSet α) ∧
    (∀ (p : (twoSquareSystem B hB).SystemDomain)
        (S : Set (twoSquareSystem B hB).SystemDomain), MeasurableSet S →
      (∀ c : twoSquareRegion.squares,
        (volume : Measure (ℝ × ℝ)) (frontier { q : ℝ × ℝ | (c, q) ∈ Subtype.val '' S }) = 0) →
      Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
          (Subtype.val '' S).indicator (fun _ ↦ (1 : ℝ))
            ((twoSquareSystem B hB).dissipativeFlow α t p.1))
        atTop
        (𝓝 (((twoSquareSystem B hB).phaseMeasure
          (S ∩ (twoSquareSystem B hB).recurrentSet α)).toReal))) :=
  ⟨recurrentSet_isSlopePolygonUnion B hB hB_ne hα0 hα,
   transientSet_isSlopePolygonUnion B hB hB_ne hα0 hα,
   fun _ hp _ ht ↦ reverseFlowComplement_mapsTo_of_recurrentSet B hB hα0.le ht hp,
   recurrentSet_mapsTo_ae B hB hB_ne hα0 hα,
   eventual_mem_recurrentSet B hB hB_ne hα0 hα,
   fun p S hSm hS_bd ↦ uniformDistribution_jordanMeasurable B hB hB_ne hα0 hα p S hSm hS_bd⟩

end ContinuousEquidistribution

end Papers.arxiv_2404_00078
