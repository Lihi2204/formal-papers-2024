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

public import Papers.arxiv_2404_00078.PolysquareExamples

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 3 Cyclic `(n - 1)`-Barrier `n`-Square Torus Theorem (`cyclicBarrier_thm`)

This module completes Section 3 (`paper-ids-bcy.tex:1174–1205`) of `arXiv:2404.00078`
(*Irreversible and dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang) for the `n`-square
horizontal street torus `nSquareTorusRegion n` modified by `n - 1` identical one-sided barriers `B`
on the vertical edges outside square `0`:

- **Transient slope-polygonality** (`cyclicTransientSet_isCyclicSlopePolygonUnion`):
  `cyclicTransientSet n hn B α` is a finite union of slope-`α` polygons up to null sets.
- **Eventual capture** (`cyclicBarrierFlow_eventual_mem_cyclicRecurrentSet`): every trajectory
  `cyclicBarrierFlowDom n hn B α t ht p` enters and remains in `cyclicRecurrentSet n hn B α` after a
  finite threshold `t₁ ≥ 0`.
- **Continuous-time uniform distribution** (`cyclicUniformDistribution_jordanMeasurable`,
  `cyclicUniformDistribution_continuous`): for every starting point `p : CyclicDomain n`, time
  averages converge to the Lebesgue space integral over `cyclicRecurrentSet n hn B α`.
- **Bundled Section 3 theorem** (`cyclicBarrier_thm`).
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section CyclicCaptureAndPolygonality

/-- Eventual capture into `cyclicRecurrentSet` (`paper-ids-bcy.tex:1199–1200`): for every starting
point `p : CyclicDomain n`, there exists `t₁ ≥ 0` such that `cyclicBarrierFlowDom n hn B α t ht p`
lies in `cyclicRecurrentSet n hn B α` for all `t ≥ t₁`. -/
theorem cyclicBarrierFlow_eventual_mem_cyclicRecurrentSet (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (p : CyclicDomain n) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∀ t ≥ t₁, ∀ ht : 0 ≤ t,
      cyclicBarrierFlowDom n hn B α t ht p ∈ cyclicRecurrentSet n hn B α := by
  obtain ⟨t₁, ht₁, hsync⟩ := cyclicBarrierFlow_eventual_sync_core n hn B hB hB_ne hα0 hα p
  refine ⟨t₁, ht₁, fun t ht_ge ht ↦ ?_⟩
  let q := cyclicBarrierFlowDom n hn B α t ht p
  by_cases hqx : 0 < q.1.2.1
  · exact cyclicOpenSyncCore_subset_cyclicRecurrentSet n hn B hB hB_ne hα0 hα
      ((hsync t ht_ge ht).1 hqx).1
  · have hqx0 : q.1.2.1 = 0 := le_antisymm (not_lt.mp hqx) (mem_cyclicDomain_iff.mp q.2).1
    exact mem_cyclicRecurrentSet_of_forall_ball hB hB_ne hα0 hα ((hsync t ht_ge ht).2 hqx0)

private lemma cyclicSheetShift_bijective (n j : ℕ) :
    Function.Bijective (cyclicSheetShift n j) := by
  let σ := (nSquareTorusRegion n).toOrigami.σa ^ j
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
  · have h1 := σ.injective (congrArg (fun z : CyclicDomain n ↦ z.1.1) hab)
    have h2 := congrArg (fun z : CyclicDomain n ↦ z.1.2) hab
    exact Subtype.ext (Prod.ext h1 h2)
  · refine ⟨⟨(σ⁻¹ b.1.1, b.1.2), mem_cyclicDomain_iff.mpr (mem_cyclicDomain_iff.mp b.2)⟩, ?_⟩
    exact Subtype.ext (Prod.ext (σ.apply_symm_apply b.1.1) rfl)

private lemma cyclicSheetShift_image_cyclicSlopeStrip (n j : ℕ) (α : ℝ)
    (c : (nSquareTorusRegion n).squares) (Ix Iy : Set ℝ) :
    cyclicSheetShift n j '' cyclicSlopeStrip n α c Ix Iy =
      cyclicSlopeStrip n α (((nSquareTorusRegion n).toOrigami.σa ^ j) c) Ix Iy := by
  let σ := (nSquareTorusRegion n).toOrigami.σa ^ j
  have hbw (q : CyclicDomain n) :
      origamiBackwardStep (nSquareTorusRegion n).toOrigami α q.1 =
        (q.1.1, Int.fract (q.1.2.2 - α * q.1.2.1)) := by
    rw [origamiBackwardStep_def, nSquareTorusRegion_toOrigami_σb_eq_one, one_pow, inv_one,
      Equiv.Perm.one_apply]
  ext p
  simp only [mem_image]
  refine ⟨fun ⟨q, ⟨hqx, hqc, hqy⟩, hqp⟩ ↦ ?_, fun ⟨hpx, hpc, hpy⟩ ↦ ?_⟩
  · rw [hbw] at hqc hqy
    refine ⟨by rw [← hqp]; exact hqx, ?_, ?_⟩
    · rw [← hqp, hbw]; exact congrArg σ hqc
    · rw [← hqp, hbw]; exact hqy
  · rw [hbw] at hpc hpy
    refine ⟨⟨(σ⁻¹ p.1.1, p.1.2), mem_cyclicDomain_iff.mpr (mem_cyclicDomain_iff.mp p.2)⟩,
      ⟨hpx, ?_, ?_⟩, Subtype.ext (Prod.ext (σ.apply_symm_apply p.1.1) rfl)⟩
    · rw [hbw]; dsimp only; rw [hpc]; exact σ.symm_apply_apply c
    · rw [hbw]; exact hpy

private lemma isCyclicSlopePolygonUnion_empty (n : ℕ) (α : ℝ) :
    IsCyclicSlopePolygonUnion n α ∅ :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, by simp⟩

private lemma isCyclicSlopePolygonUnion_union {n : ℕ} {α : ℝ} {A B : Set (CyclicDomain n)}
    (hA : IsCyclicSlopePolygonUnion n α A) (hB : IsCyclicSlopePolygonUnion n α B) :
    IsCyclicSlopePolygonUnion n α (A ∪ B) := by
  rcases hA with ⟨m₁, c₁, Ix₁, Iy₁, hord₁, hae₁⟩
  rcases hB with ⟨m₂, c₂, Ix₂, Iy₂, hord₂, hae₂⟩
  let c_u (k : Fin (m₁ + m₂)) :=
    if h : k.1 < m₁ then c₁ ⟨k.1, h⟩ else c₂ ⟨k.1 - m₁, by omega⟩
  let Ix_u (k : Fin (m₁ + m₂)) :=
    if h : k.1 < m₁ then Ix₁ ⟨k.1, h⟩ else Ix₂ ⟨k.1 - m₁, by omega⟩
  let Iy_u (k : Fin (m₁ + m₂)) :=
    if h : k.1 < m₁ then Iy₁ ⟨k.1, h⟩ else Iy₂ ⟨k.1 - m₁, by omega⟩
  refine ⟨m₁ + m₂, c_u, Ix_u, Iy_u, fun k ↦ by
      by_cases h : k.1 < m₁
      · simp only [Ix_u, Iy_u, h, ↓reduceDIte]; exact hord₁ ⟨k.1, h⟩
      · simp only [Ix_u, Iy_u, h, ↓reduceDIte]; exact hord₂ ⟨k.1 - m₁, by omega⟩,
    (hae₁.union hae₂).trans (Filter.EventuallyEqSet.of_eq ?_)⟩
  ext p
  simp only [mem_union, mem_iUnion]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · refine ⟨⟨i.1, by omega⟩, ?_⟩
      simp only [c_u, Ix_u, Iy_u, i.2, ↓reduceDIte]; exact hi
    · refine ⟨⟨m₁ + j.1, by omega⟩, ?_⟩
      have hnot : ¬ (m₁ + j.1 < m₁) := by omega
      simp only [c_u, Ix_u, Iy_u, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]; exact hj
  · by_cases h : k.1 < m₁
    · simp only [c_u, Ix_u, Iy_u, h, ↓reduceDIte] at hk
      exact Or.inl ⟨⟨k.1, h⟩, hk⟩
    · simp only [c_u, Ix_u, Iy_u, h, ↓reduceDIte] at hk
      exact Or.inr ⟨⟨k.1 - m₁, by omega⟩, hk⟩

private lemma cyclicTransientPart_isCyclicSlopePolygonUnion (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (j : ℕ) :
    IsCyclicSlopePolygonUnion n α (cyclicTransientPart n hn B α j) := by
  obtain ⟨m, c, Ix, Iy, hord, hrec_ae⟩ :=
    cyclicRecurrentSet_isCyclicSlopePolygonUnion n hn B hB hB_ne hα0 hα
  have hcore_ae : cyclicOpenSyncCore n hn B α =ᵐ[cyclicPhaseMeasure n]
      ⋃ k, cyclicSlopeStrip n α (c k) (Ix k) (Iy k) :=
    (cyclicOpenSyncCore_ae_eq_cyclicRecurrentSet hn B hB hB_ne hα0 hα).trans hrec_ae
  let σ := (nSquareTorusRegion n).toOrigami.σa ^ j
  refine ⟨m, fun k ↦ σ (c k), Ix, Iy, hord, ?_⟩
  have himg_eq : (⋃ k, cyclicSlopeStrip n α (σ (c k)) (Ix k) (Iy k)) =
      cyclicSheetShift n j '' ⋃ k, cyclicSlopeStrip n α (c k) (Ix k) (Iy k) := by
    rw [image_iUnion]
    exact iUnion_congr fun k ↦
      (cyclicSheetShift_image_cyclicSlopeStrip n j α (c k) (Ix k) (Iy k)).symm
  rw [himg_eq]
  change (cyclicSheetShift n j '' cyclicOpenSyncCore n hn B α : Set _) =ᵐ[cyclicPhaseMeasure n] _
  have hbij := cyclicSheetShift_bijective n j
  have hsd_eq : symmDiff (cyclicSheetShift n j '' cyclicOpenSyncCore n hn B α)
      (cyclicSheetShift n j '' ⋃ k, cyclicSlopeStrip n α (c k) (Ix k) (Iy k)) =
      cyclicSheetShift n j '' symmDiff (cyclicOpenSyncCore n hn B α)
        (⋃ k, cyclicSlopeStrip n α (c k) (Ix k) (Iy k)) := by
    ext p
    obtain ⟨q, rfl⟩ := hbij.2 p
    simp only [mem_symmDiff, hbij.1.mem_set_image]
  refine measure_symmDiff_eq_zero_iff.mp ?_
  rw [hsd_eq]
  have hpre : cyclicSheetShift n j '' symmDiff (cyclicOpenSyncCore n hn B α)
      (⋃ k, cyclicSlopeStrip n α (c k) (Ix k) (Iy k)) =
      (Equiv.ofBijective _ hbij).symm ⁻¹' symmDiff (cyclicOpenSyncCore n hn B α)
        (⋃ k, cyclicSlopeStrip n α (c k) (Ix k) (Iy k)) := by
    ext p
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ by
        have hq_eq : (Equiv.ofBijective _ hbij).symm p = q :=
          (Equiv.ofBijective _ hbij).injective
            ((Equiv.ofBijective _ hbij).apply_symm_apply p |>.trans hqp.symm)
        rwa [hq_eq],
      fun h ↦ ⟨(Equiv.ofBijective _ hbij).symm p, h, (Equiv.ofBijective _ hbij).apply_symm_apply p⟩⟩
  have hmp_inv : MeasurePreserving (Equiv.ofBijective _ hbij).symm
      (cyclicPhaseMeasure n) (cyclicPhaseMeasure n) := by
    have heq_fn : ((Equiv.ofBijective (cyclicSheetShift n j) hbij).symm :
        CyclicDomain n → CyclicDomain n) = cyclicSheetShift n (n - j % n) := by
      funext p
      apply (Equiv.ofBijective (cyclicSheetShift n j) hbij).injective
      rw [(Equiv.ofBijective (cyclicSheetShift n j) hbij).apply_symm_apply]
      symm
      change cyclicSheetShift n j (cyclicSheetShift n (n - j % n) p) = p
      apply Subtype.ext; apply Prod.ext
      · change (((nSquareTorusRegion n).toOrigami.σa ^ j)
          (((nSquareTorusRegion n).toOrigami.σa ^ (n - j % n)) p.1.1)) = p.1.1
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        have hdiv : j + (n - j % n) = n * (j / n + 1) := by
          have hlt : j % n < n := Nat.mod_lt j (by omega)
          have h1 := Nat.div_add_mod j n
          rw [Nat.mul_succ]
          omega
        rw [hdiv, pow_mul]
        have hpow_n_zero :
            ((nSquareTorusRegion n).toOrigami.σa ^ n) (nSquareZero n hn) = nSquareZero n hn := by
          have heq_p : (nSquareTorusRegion n).toOrigami.σa ^ n =
              (nSquareTorusRegion n).toOrigami.σa ^ ((n - 1) + 1) :=
            congrArg _ (by omega)
          rw [heq_p, pow_succ', Equiv.Perm.mul_apply, pow_σa_nSquareZero hn (n - 1) (by omega),
            nSquareTorusRegion_toOrigami_σa_pred hn]
        have hord_n : ((nSquareTorusRegion n).toOrigami.σa ^ n) = 1 := by
          ext c : 1
          have hc_mem := mem_squares_nSquareTorusRegion_iff.mp c.2
          let k := c.1.1.toNat
          have hk_lt : k < n := by omega
          have hc_eq : c = ((nSquareTorusRegion n).toOrigami.σa ^ k) (nSquareZero n hn) := by
            rw [pow_σa_nSquareZero hn k hk_lt]
            exact Subtype.ext (Prod.ext (by dsimp only [coe_nSquareCell, k]; omega)
              hc_mem.2.2)
          rw [hc_eq, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply,
            hpow_n_zero]
          rfl
        rw [hord_n, one_pow, Equiv.Perm.one_apply]
      · rfl
    rw [heq_fn]
    exact cyclicSheetShift_measurePreserving n (n - j % n)
  have hnull := measure_symmDiff_eq_zero_iff.mpr hcore_ae
  obtain ⟨M, hsubM, hMm, hM0⟩ := exists_measurable_superset_of_null hnull
  refine measure_mono_null (hpre ▸ preimage_mono hsubM) ?_
  rw [hmp_inv.measure_preimage hMm.nullMeasurableSet]
  exact hM0

/-- Slope-`α` polygonality of `cyclicTransientSet` (`paper-ids-bcy.tex:1196–1198`): the transient
set `cyclicTransientSet n hn B α` is a finite union of polygons with vertical or slope-`α` boundary
edges. -/
theorem cyclicTransientSet_isCyclicSlopePolygonUnion (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    IsCyclicSlopePolygonUnion n α (cyclicTransientSet n hn B α) := by
  have hfin : ∀ s : Finset ℕ,
      IsCyclicSlopePolygonUnion n α (⋃ j ∈ s, cyclicTransientPart n hn B α j) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using isCyclicSlopePolygonUnion_empty n α
    | insert j s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact isCyclicSlopePolygonUnion_union
        (cyclicTransientPart_isCyclicSlopePolygonUnion n hn B hB hB_ne hα0 hα j) ih
  rcases hfin (Finset.Ico 1 n) with ⟨m, c, Ix, Iy, hord, hae⟩
  exact ⟨m, c, Ix, Iy, hord,
    (cyclicTransientParts_ae_eq_cyclicTransientSet hn B hB hB_ne hα0 hα).symm.trans hae⟩

end CyclicCaptureAndPolygonality

section CyclicUniformDistribution

private lemma measurable_cyclicSyncSheet (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ cyclicSyncSheet n hn B α q.1 q.2) := by
  classical
  let A (k : ℕ) : Set (ℝ × ℝ) :=
    { q | Int.fract (q.2 - α * q.1 - (k : ℝ) * α) ∈ interior B }
  have hAm (k : ℕ) : MeasurableSet (A k) := isOpen_interior.measurableSet.preimage
    (measurable_fract.comp ((measurable_snd.sub (measurable_const.mul measurable_fst)).sub
      measurable_const))
  let firstHit (k : ℕ) : Set (ℝ × ℝ) := A k ∩ ⋂ j : Fin k, (A j.1)ᶜ
  have hfm (k : ℕ) : MeasurableSet (firstHit k) :=
    (hAm k).inter (MeasurableSet.iInter fun j : Fin k ↦ (hAm j.1).compl)
  let σ := (nSquareTorusRegion n).toOrigami.σa
  let c₀ := nSquareZero n hn
  refine measurable_to_countable' fun c ↦ ?_
  have hpre : (fun q : ℝ × ℝ ↦ cyclicSyncSheet n hn B α q.1 q.2) ⁻¹' {c} =
      (⋃ k : ℕ, if (σ ^ k) c₀ = c then firstHit k else ∅) ∪
        (if c₀ = c then ⋂ k : ℕ, (A k)ᶜ else ∅) := by
    ext q
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion]
    by_cases h : ∃ k : ℕ, Int.fract (q.2 - α * q.1 - (k : ℝ) * α) ∈ interior B
    · constructor
      · intro hcs
        rw [cyclicSyncSheet_def, dite_eq_left h] at hcs
        refine Or.inl ⟨Nat.find h, ?_⟩
        rw [ite_eq_left hcs]
        exact ⟨Nat.find_spec h, mem_iInter.mpr fun j ↦ Nat.find_min h j.2⟩
      · rintro (⟨k, hk⟩ | hnone)
        · by_cases hkc : (σ ^ k) c₀ = c
          · rw [ite_eq_left hkc] at hk
            have hfk : Nat.find h = k := le_antisymm (Nat.find_le hk.1) (by
              by_contra! hlt
              exact (mem_iInter.mp hk.2 ⟨Nat.find h, hlt⟩) (Nat.find_spec h))
            rw [cyclicSyncSheet_def, dite_eq_left h, hfk, hkc]
          · rw [ite_eq_right hkc] at hk; exact hk.elim
        · obtain ⟨k, hk⟩ := h
          by_cases hc0 : c₀ = c
          · rw [ite_eq_left hc0] at hnone
            exact (mem_iInter.mp hnone k hk).elim
          · rw [ite_eq_right hc0] at hnone; exact hnone.elim
    · constructor
      · intro hcs
        rw [cyclicSyncSheet_def, dite_eq_right h] at hcs
        refine Or.inr ?_
        rw [ite_eq_left hcs]
        exact mem_iInter.mpr fun k hk ↦ h ⟨k, hk⟩
      · rintro (⟨k, hk⟩ | hnone)
        · by_cases hkc : (σ ^ k) c₀ = c
          · rw [ite_eq_left hkc] at hk; exact (h ⟨k, hk.1⟩).elim
          · rw [ite_eq_right hkc] at hk; exact hk.elim
        · by_cases hc0 : c₀ = c
          · rw [cyclicSyncSheet_def, dite_eq_right h]; exact hc0
          · rw [ite_eq_right hc0] at hnone; exact hnone.elim
  rw [hpre]
  refine (MeasurableSet.iUnion fun k ↦ ?_).union ?_
  · split_ifs
    · exact hfm k
    · exact MeasurableSet.empty
  · split_ifs
    · exact MeasurableSet.iInter fun k ↦ (hAm k).compl
    · exact MeasurableSet.empty

private lemma volume_affine_line_zero (α r : ℝ) :
    (volume : Measure (ℝ × ℝ)) { q : ℝ × ℝ | q.2 - α * q.1 = r } = 0 := by
  have hm : MeasurableSet { q : ℝ × ℝ | q.2 - α * q.1 = r } :=
    (isClosed_eq (continuous_snd.sub (continuous_const.mul continuous_fst))
      continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hslice (x : ℝ) :
      (volume : Measure ℝ) (Prod.mk x ⁻¹' { q : ℝ × ℝ | q.2 - α * q.1 = r }) = 0 := by
    rw [show Prod.mk x ⁻¹' { q : ℝ × ℝ | q.2 - α * q.1 = r } = {α * x + r} from by
      ext y; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]; constructor <;> intro h <;>
        linarith]
    exact Real.volume_singleton
  simp_rw [hslice, lintegral_zero]

private lemma frontier_cyclicSyncSheet_null (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (c : (nSquareTorusRegion n).squares) :
    (volume : Measure (ℝ × ℝ))
      (frontier { q ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 | cyclicSyncSheet n hn B α q.1 q.2 = c }) =
        0 := by
  classical
  obtain ⟨N₀, _, hN₀_back, _⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
  let F_pts : Finset ℝ := (hB.finite_frontier.insert 0).toFinset
  let M_lo : ℤ := -((N₀ : ℤ) * (⌈α⌉ + 1) + (⌈α⌉ + 3))
  let M_hi : ℤ := 2
  let lineSet (j : ℕ) (y₀ : ℝ) (m : ℤ) : Set (ℝ × ℝ) :=
    { q | q.2 - α * q.1 = (j : ℝ) * α + y₀ + (m : ℝ) }
  let Lines : Set (ℝ × ℝ) :=
    ⋃ (j : Fin (N₀ + 1)) (y₀ : F_pts) (m : Finset.Icc M_lo M_hi), lineSet j.1 y₀.1 m.1
  have hLines_null : (volume : Measure (ℝ × ℝ)) Lines = 0 :=
    measure_iUnion_null fun j ↦
      measure_iUnion_null fun y₀ ↦
        measure_iUnion_null fun m ↦
          volume_affine_line_zero α _
  let Box : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hBox_fr_null : (volume : Measure (ℝ × ℝ)) (frontier Box) = 0 := by
    dsimp only [Box]
    rw [frontier_prod_eq, frontier_Ico zero_lt_one]
    have h01 : (volume : Measure ℝ) {(0 : ℝ), 1} = 0 :=
      measure_union_null Real.volume_singleton Real.volume_singleton
    rw [Measure.volume_eq_prod]
    exact measure_union_null (by rw [Measure.prod_prod, h01, mul_zero])
      (by rw [Measure.prod_prod, h01, zero_mul])
  let Bad : Set (ℝ × ℝ) := frontier Box ∪ Lines
  have hBad_null : (volume : Measure (ℝ × ℝ)) Bad = 0 :=
    measure_union_null hBox_fr_null hLines_null
  refine measure_mono_null (fun q hq_fr ↦ ?_) hBad_null
  by_contra hq_good
  have hq_cl : q ∈ closure Box :=
    closure_mono
      (show { q' ∈ Box | cyclicSyncSheet n hn B α q'.1 q'.2 = c } ⊆ Box from fun _ h ↦ h.1)
      hq_fr.1
  have hq_not_frBox : q ∉ frontier Box := fun h ↦ hq_good (Or.inl h)
  have hq_not_Lines : q ∉ Lines := fun h ↦ hq_good (Or.inr h)
  have hq_intBox : q ∈ interior Box := by_contra fun hni ↦ hq_not_frBox ⟨hq_cl, hni⟩
  have hq_Ioo : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rwa [show interior Box = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 by
      dsimp only [Box]; rw [interior_prod_eq, interior_Ico]] at hq_intBox
  have hloc_j : ∀ j ≤ N₀, ∀ᶠ q' : ℝ × ℝ in 𝓝 q,
      (Int.fract (q'.2 - α * q'.1 - (j : ℝ) * α) ∈ interior B ↔
       Int.fract (q.2 - α * q.1 - (j : ℝ) * α) ∈ interior B) := fun j hj ↦ by
    let g (p : ℝ × ℝ) : ℝ := p.2 - α * p.1 - (j : ℝ) * α
    have hg_cont : Continuous g :=
      (continuous_snd.sub (continuous_const.mul continuous_fst)).sub continuous_const
    have hfl_mem : ⌊g q⌋ ∈ Finset.Icc M_lo M_hi := by
      rw [Finset.mem_Icc]
      have hceil : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
      have hj_r : (j : ℝ) ≤ N₀ := Nat.cast_le.mpr hj
      have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hgq_lo : ((M_lo : ℤ) : ℝ) ≤ g q := by
        dsimp only [M_lo, g]
        push_cast
        nlinarith [hq_Ioo.1.1, hq_Ioo.1.2, hq_Ioo.2.1, hα0, hceil, hj_r, hj_nn]
      have hgq_hi : g q < ((M_hi + 1 : ℤ) : ℝ) := by
        dsimp only [M_hi, g]
        push_cast
        nlinarith [hq_Ioo.1.1, hq_Ioo.2.2, hα0, hj_nn]
      exact ⟨Int.le_floor.mpr hgq_lo, by have := Int.floor_lt.mpr hgq_hi; omega⟩
    have hnot_F : Int.fract (g q) ∉ insert (0 : ℝ) (frontier B) := fun hmem ↦ by
      have hyF : Int.fract (g q) ∈ F_pts := (hB.finite_frontier.insert 0).mem_toFinset.mpr hmem
      refine hq_not_Lines (mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩,
        mem_iUnion.mpr ⟨⟨Int.fract (g q), hyF⟩,
          mem_iUnion.mpr ⟨⟨⌊g q⌋, hfl_mem⟩, ?_⟩⟩⟩)
      change q.2 - α * q.1 = (j : ℝ) * α + Int.fract (g q) + (⌊g q⌋ : ℝ)
      have h1 := Int.fract_add_floor (g q)
      dsimp only [g] at h1 ⊢
      linarith
    have hfr_pos : 0 < Int.fract (g q) :=
      lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦ hnot_F (Or.inl h0.symm)
    have hfr_nfr : Int.fract (g q) ∉ frontier B := fun hfr ↦ hnot_F (Or.inr hfr)
    have hgq_Ioo : g q ∈ Ioo (⌊g q⌋ : ℝ) ((⌊g q⌋ : ℝ) + 1) := by
      have h1 := Int.fract_add_floor (g q)
      exact ⟨by linarith [hfr_pos], by linarith [Int.fract_lt_one (g q)]⟩
    have hfr_eq (x : ℝ) : Int.fract x = x - (⌊x⌋ : ℝ) := by
      linarith [Int.fract_add_floor x]
    have hfr_cont_ev : ∀ᶠ q' in 𝓝 q, Int.fract (g q') = g q' - (⌊g q⌋ : ℝ) :=
      Filter.mem_of_superset (hg_cont.tendsto q (isOpen_Ioo.mem_nhds hgq_Ioo)) fun q' hq' ↦ by
        rw [mem_ofPred_eq, hfr_eq (g q'), Int.floor_eq_iff.mpr ⟨hq'.1.le, hq'.2⟩]
    have hcont_at : ContinuousAt (fun q' ↦ g q' - (⌊g q⌋ : ℝ)) q :=
      (hg_cont.sub continuous_const).continuousAt
    by_cases hin : Int.fract (g q) ∈ interior B
    · have hin' : g q - (⌊g q⌋ : ℝ) ∈ interior B := by rwa [← hfr_eq (g q)]
      refine (hfr_cont_ev.and (hcont_at.preimage_mem_nhds (isOpen_interior.mem_nhds hin'))).mono
        fun q' ⟨heq, hmem⟩ ↦ ?_
      rw [heq]; exact ⟨fun _ ↦ hin, fun _ ↦ hmem⟩
    · have hnout : Int.fract (g q) ∈ (closure B)ᶜ := fun hcl ↦ hfr_nfr ⟨hcl, hin⟩
      have hnout' : g q - (⌊g q⌋ : ℝ) ∈ (closure B)ᶜ := by rwa [← hfr_eq (g q)]
      refine (hfr_cont_ev.and
        (hcont_at.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hnout'))).mono
        fun q' ⟨heq, hmem⟩ ↦ ?_
      rw [heq]
      exact ⟨fun h ↦ (hmem (subset_closure (interior_subset h))).elim, fun h ↦ (hin h).elim⟩
  have hall_ev : ∀ᶠ q' in 𝓝 q, ∀ j ∈ Finset.range (N₀ + 1),
      (Int.fract (q'.2 - α * q'.1 - (j : ℝ) * α) ∈ interior B ↔
       Int.fract (q.2 - α * q.1 - (j : ℝ) * α) ∈ interior B) :=
    Filter.eventually_all_finset (Finset.range (N₀ + 1)) |>.mpr fun j hj ↦
      hloc_j j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hbox_ev : ∀ᶠ q' in 𝓝 q, q' ∈ Box :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq_Ioo) fun q' hq' ↦
      ⟨Ioo_subset_Ico_self hq'.1, Ioo_subset_Ico_self hq'.2⟩
  have hsheet_ev : ∀ᶠ q' in 𝓝 q, q' ∈ Box ∧
      cyclicSyncSheet n hn B α q'.1 q'.2 = cyclicSyncSheet n hn B α q.1 q.2 := by
    refine (hbox_ev.and hall_ev).mono fun q' ⟨hq'B, heqv⟩ ↦ ⟨hq'B, ?_⟩
    obtain ⟨k₀, hk₀_le, hk₀_in⟩ := hN₀_back (q.2 - α * q.1)
    have hhit_q : ∃ k : ℕ, Int.fract (q.2 - α * q.1 - (k : ℝ) * α) ∈ interior B := ⟨k₀, hk₀_in⟩
    have hfq_le : Nat.find hhit_q ≤ N₀ := (Nat.find_le hk₀_in).trans hk₀_le
    have hhit_q' : ∃ k : ℕ, Int.fract (q'.2 - α * q'.1 - (k : ℝ) * α) ∈ interior B :=
      ⟨Nat.find hhit_q,
        (heqv _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hfq_le))).mpr (Nat.find_spec hhit_q)⟩
    have hfind_eq : Nat.find hhit_q' = Nat.find hhit_q := by
      refine le_antisymm
        (Nat.find_le ((heqv _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hfq_le))).mpr
          (Nat.find_spec hhit_q))) ?_
      by_contra! hlt
      have hlt_N₀ : Nat.find hhit_q' ≤ N₀ := hlt.le.trans hfq_le
      exact Nat.find_min hhit_q hlt
        ((heqv _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hlt_N₀))).mp (Nat.find_spec hhit_q'))
    rw [cyclicSyncSheet_def, cyclicSyncSheet_def, dite_eq_left hhit_q', dite_eq_left hhit_q,
      hfind_eq]
  let TargetSet : Set (ℝ × ℝ) :=
    { q' ∈ Box | cyclicSyncSheet n hn B α q'.1 q'.2 = c }
  by_cases hqc : cyclicSyncSheet n hn B α q.1 q.2 = c
  · have hin_int : q ∈ interior TargetSet := mem_interior_iff_mem_nhds.mpr
      (hsheet_ev.mono fun q' ⟨hq'B, heq⟩ ↦ ⟨hq'B, heq.trans hqc⟩)
    exact hq_fr.2 hin_int
  · obtain ⟨U, hU_sub, hUo, hqU⟩ := mem_nhds_iff.mp hsheet_ev
    obtain ⟨w, hwU, hwT⟩ := mem_closure_iff.mp hq_fr.1 U hUo hqU
    exact hqc ((hU_sub hwU).2.symm.trans hwT.2)

private lemma measurable_cyclicBarrierFlow (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (α : ℝ) (p : cyclicPhaseSpace n) :
    Measurable (fun t : ℝ ↦ cyclicBarrierFlow n hn B α t p) := by
  let O := (nSquareTorusRegion n).toOrigami
  let et := cyclicBarrierEdgeTarget n hn B
  rw [show (fun t : ℝ ↦ cyclicBarrierFlow n hn B α t p) =
      fun t : ℝ ↦ flowWithHoriz O et α (t / √(1 + α ^ 2)) p from rfl]
  have hm_et : ∀ c : (nSquareTorusRegion n).squares, Measurable (et c) := fun c ↦ by
    classical
    by_cases hc : c.1.1 < (n : ℤ) - 1
    · rw [show et c = fun y ↦ if y ∈ B then nSquareZero n hn else O.σa c from funext fun y ↦ by
        dsimp only [et]
        rw [cyclicBarrierEdgeTarget_def]
        by_cases hy : y ∈ B
        · rw [ite_eq_left ⟨hc, hy⟩, ite_eq_left hy]
        · rw [ite_eq_right fun h ↦ hy h.2, ite_eq_right hy]]
      exact Measurable.ite hB.measurableSet measurable_const measurable_const
    · rw [show et c = fun _ ↦ O.σa c from funext fun y ↦ by
        dsimp only [et]
        rw [cyclicBarrierEdgeTarget_def, ite_eq_right fun h ↦ hc h.1]]
      exact measurable_const
  have hm_edge : Measurable (edgeMapWith O et α) := by
    refine Measurable.prodMk ?_ (measurable_fract.comp (measurable_snd.add_const α))
    refine measurable_to_countable' fun d ↦ ?_
    have hpre : ((fun a : (nSquareTorusRegion n).squares × ℝ ↦
        et ((O.σb ^ ⌊a.2 + α⌋.toNat) a.1) (Int.fract (a.2 + α))) ⁻¹' {d}) =
        ⋃ c : (nSquareTorusRegion n).squares,
          {c} ×ˢ ((fun y ↦ et ((O.σb ^ ⌊y + α⌋.toNat) c) (Int.fract (y + α))) ⁻¹' {d}) := by
      ext ⟨c, y⟩
      exact ⟨fun h ↦ mem_iUnion.mpr ⟨c, rfl, h⟩,
        fun h ↦ by obtain ⟨c', rfl, hm⟩ := mem_iUnion.mp h; exact hm⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun c ↦ (measurableSet_singleton c).prod ?_
    have hm_fn : Measurable (fun y : ℝ ↦ et ((O.σb ^ ⌊y + α⌋.toNat) c) (Int.fract (y + α))) := by
      rw [show (fun y : ℝ ↦ et ((O.σb ^ ⌊y + α⌋.toNat) c) (Int.fract (y + α))) =
          fun y : ℝ ↦ et c (Int.fract (y + α)) from funext fun y ↦ by
        dsimp only [O]; rw [nSquareTorusRegion_toOrigami_σb_eq_one, one_pow, Equiv.Perm.one_apply]]
      exact (hm_et c).comp (measurable_fract.comp (measurable_id.add_const α))
    exact hm_fn (measurableSet_singleton d)
  have hm_h : Measurable (fun t : ℝ ↦ t / √(1 + α ^ 2)) := measurable_id.div_const _
  have hm_cond : MeasurableSet { t : ℝ | p.2.1 + t / √(1 + α ^ 2) < 1 } :=
    measurableSet_lt (measurable_const.add hm_h) measurable_const
  let y₁_tot := p.2.2 + α * (1 - p.2.1)
  let c₁_edge := (O.σb ^ ⌊y₁_tot⌋.toNat) p.1
  let y₁ := Int.fract y₁_tot
  let startEdge : (nSquareTorusRegion n).squares × ℝ := (et c₁_edge y₁, y₁)
  have hm_k : Measurable (fun t : ℝ ↦ ⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat) :=
    (measurable_of_countable (α := ℤ) Int.toNat).comp
      (Int.measurable_floor.comp (measurable_const.add hm_h))
  have hm_after : Measurable (fun t : ℝ ↦
      (edgeMapWith O et α)^[⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1] startEdge) :=
    (measurable_of_countable (α := ℕ) fun m ↦ (edgeMapWith O et α)^[m - 1] startEdge).comp hm_k
  have hm_x' : Measurable (fun t : ℝ ↦ Int.fract (p.2.1 + t / √(1 + α ^ 2))) :=
    measurable_fract.comp (measurable_const.add hm_h)
  have hm_y' : Measurable (fun t : ℝ ↦
      ((edgeMapWith O et α)^[⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1] startEdge).2 +
        α * Int.fract (p.2.1 + t / √(1 + α ^ 2))) :=
    (measurable_snd.comp hm_after).add (measurable_const.mul hm_x')
  have hm_then : Measurable (fun t : ℝ ↦
      ((O.σb ^ ⌊p.2.2 + α * (t / √(1 + α ^ 2))⌋.toNat) p.1,
        p.2.1 + t / √(1 + α ^ 2), Int.fract (p.2.2 + α * (t / √(1 + α ^ 2))))) :=
    ((measurable_of_countable (α := ℕ) fun m ↦ (O.σb ^ m) p.1).comp
      ((measurable_of_countable (α := ℤ) Int.toNat).comp
        (Int.measurable_floor.comp (measurable_const.add (measurable_const.mul hm_h))))).prodMk
      ((measurable_const.add hm_h).prodMk
        (measurable_fract.comp (measurable_const.add (measurable_const.mul hm_h))))
  have hm_else : Measurable (fun t : ℝ ↦
      ((O.σb ^ ⌊((edgeMapWith O et α)^[⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1] startEdge).2 +
          α * Int.fract (p.2.1 + t / √(1 + α ^ 2))⌋.toNat)
          ((edgeMapWith O et α)^[⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1] startEdge).1,
        Int.fract (p.2.1 + t / √(1 + α ^ 2)),
        Int.fract (((edgeMapWith O et α)^[⌊p.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1] startEdge).2 +
          α * Int.fract (p.2.1 + t / √(1 + α ^ 2))))) :=
    ((measurable_of_countable (α := (nSquareTorusRegion n).squares × ℕ)
      fun z ↦ (O.σb ^ z.2) z.1).comp ((measurable_fst.comp hm_after).prodMk
        ((measurable_of_countable (α := ℤ) Int.toNat).comp
          (Int.measurable_floor.comp hm_y')))).prodMk
      (hm_x'.prodMk (measurable_fract.comp hm_y'))
  exact Measurable.ite hm_cond hm_then hm_else

/-- Continuous-time Jordan-measurable equidistribution on `CyclicDomain n`
(`paper-ids-bcy.tex:1200–1202`): for every starting point `p : CyclicDomain n` and every measurable
`S ⊆ CyclicDomain n` whose square slices have null boundary, the proportion of time in `[0, T]`
spent in `S` converges to `(cyclicPhaseMeasure n (S ∩ cyclicRecurrentSet n hn B α)).toReal`. -/
theorem cyclicUniformDistribution_jordanMeasurable (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (p : CyclicDomain n) (S : Set (CyclicDomain n)) (hSm : MeasurableSet S)
    (hS_bd : ∀ c : (nSquareTorusRegion n).squares,
      (volume : Measure (ℝ × ℝ))
        (frontier { q : ℝ × ℝ | (c, q) ∈ Subtype.val '' S }) = 0) :
    Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
        (Subtype.val '' S).indicator 1 (cyclicBarrierFlow n hn B α t p.1))
      atTop
      (𝓝 ((cyclicPhaseMeasure n (S ∩ cyclicRecurrentSet n hn B α)).toReal)) := by
  classical
  let Box : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hme_cyc : MeasurableEmbedding (Subtype.val : CyclicDomain n → cyclicPhaseSpace n) :=
    MeasurableEmbedding.subtype_coe
      (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
  have hSm_img : MeasurableSet (Subtype.val '' S) := hme_cyc.measurableSet_image.mpr hSm
  let E_c (c : (nSquareTorusRegion n).squares) : Set (ℝ × ℝ) :=
    { q : ℝ × ℝ | (c, q) ∈ Subtype.val '' S } ∩
      { q ∈ Box | cyclicSyncSheet n hn B α q.1 q.2 = c }
  let E_S : Set (ℝ × ℝ) := ⋃ c : (nSquareTorusRegion n).squares, E_c c
  have hEc_m (c : (nSquareTorusRegion n).squares) : MeasurableSet (E_c c) :=
    (measurable_prodMk_left hSm_img).inter
      ((measurableSet_Ico.prod measurableSet_Ico).inter
        ((measurable_cyclicSyncSheet n hn B α) (measurableSet_singleton c)))
  have hES_m : MeasurableSet E_S := MeasurableSet.iUnion hEc_m
  have hES_sub : E_S ⊆ Box := iUnion_subset fun c _ hq ↦ hq.2.1
  have hES_fr : (volume : Measure (ℝ × ℝ)) (frontier E_S) = 0 := by
    have hEc_fr (c : (nSquareTorusRegion n).squares) :
        (volume : Measure (ℝ × ℝ)) (frontier (E_c c)) = 0 :=
      measure_mono_null (fun _ hx ↦ (frontier_inter_subset _ _ hx).elim
        (fun h ↦ Or.inl h.1) fun h ↦ Or.inr h.2)
        (measure_union_null (hS_bd c) (frontier_cyclicSyncSheet_null n hn B hB hB_ne hα0 hα c))
    have hfin_eq : E_S = ⋃ c ∈ (Finset.univ : Finset (nSquareTorusRegion n).squares), E_c c := by
      ext q
      exact ⟨fun h ↦ by
          obtain ⟨c, hc⟩ := mem_iUnion.mp h
          exact mem_iUnion₂.mpr ⟨c, Finset.mem_univ c, hc⟩,
        fun h ↦ by
          obtain ⟨c, _, hc⟩ := mem_iUnion₂.mp h
          exact mem_iUnion.mpr ⟨c, hc⟩⟩
    have hfin_fr : ∀ s : Finset (nSquareTorusRegion n).squares,
        (volume : Measure (ℝ × ℝ)) (frontier (⋃ c ∈ s, E_c c)) = 0 := fun s ↦ by
      induction s using Finset.induction with
      | empty =>
        have hemp : (⋃ c ∈ (∅ : Finset (nSquareTorusRegion n).squares), E_c c) = ∅ :=
          eq_empty_of_forall_notMem fun x hx ↦ by
            obtain ⟨c, hc, _⟩ := mem_iUnion₂.mp hx
            exact Finset.notMem_empty c hc
        rw [hemp, frontier_empty, measure_empty]
      | insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact measure_mono_null (fun _ hx ↦ (frontier_union_subset _ _ hx).elim
          (fun h ↦ Or.inl h.1) fun h ↦ Or.inr h.2) (measure_union_null (hEc_fr a) ih)
    rw [hfin_eq]; exact hfin_fr Finset.univ
  let P₂ := twoSquareSystem B hB
  have hp_dom := mem_cyclicDomain_iff.mp p.2
  let p₂ : P₂.SystemDomain := ⟨(twoSq0, p.1.2), DissipativeSystem.mem_systemDomain_iff.mpr
    ⟨hp_dom.1, hp_dom.2.1, hp_dom.2.2.1, hp_dom.2.2.2⟩⟩
  let S₂ : Set P₂.SystemDomain := { q | q.1.2 ∈ E_S }
  have hS₂_m : MeasurableSet S₂ := hES_m.preimage (measurable_snd.comp measurable_subtype_coe)
  have hS₂_bd (c₂ : twoSquareRegion.squares) :
      (volume : Measure (ℝ × ℝ)) (frontier { q : ℝ × ℝ | (c₂, q) ∈ Subtype.val '' S₂ }) = 0 := by
    have hset : { q : ℝ × ℝ | (c₂, q) ∈ Subtype.val '' S₂ } = E_S := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_image, Subtype.exists, S₂]
      refine ⟨fun ⟨_, _, hmem, heq⟩ ↦ ?_, fun hmem ↦ ?_⟩
      · have hxy : (x, y) = _ := (congrArg Prod.snd heq).symm
        rwa [hxy]
      · have hbox := hES_sub hmem
        exact ⟨(c₂, x, y), DissipativeSystem.mem_systemDomain_iff.mpr
          ⟨hbox.1.1, hbox.1.2, hbox.2.1, hbox.2.2⟩, hmem, rfl⟩
    rw [hset]; exact hES_fr
  have htwo_tendsto := uniformDistribution_jordanMeasurable B hB hB_ne hα0 hα p₂ S₂ hS₂_m hS₂_bd
  have hmeas_eq : P₂.phaseMeasure (S₂ ∩ P₂.recurrentSet α) =
      cyclicPhaseMeasure n (S ∩ cyclicRecurrentSet n hn B α) := by
    have hP₂_val : P₂.phaseMeasure (S₂ ∩ P₂.recurrentSet α) = volume E_S := by
      have h_rec : P₂.phaseMeasure (S₂ ∩ P₂.recurrentSet α) =
          P₂.phaseMeasure (S₂ ∩ openSyncCore B hB α) :=
        measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl
          (openSyncCore_ae_eq_recurrentSet B hB hB_ne hα0 hα).symm)
      have hme₂ : MeasurableEmbedding (Subtype.val : P₂.SystemDomain → P₂.PhaseSpace) :=
        MeasurableEmbedding.subtype_coe
          (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
      rw [h_rec, P₂.phaseMeasure_apply,
        Measure.prod_apply (hme₂.measurableSet_image.mpr
          (hS₂_m.inter (measurableSet_openSyncCore B hB α))),
        lintegral_count, tsum_fintype]
      obtain ⟨N₀, _, hN₀_back, _⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
      have hbr (c₂ : twoSquareRegion.squares) :
          volume (Prod.mk c₂ ⁻¹' (Subtype.val '' (S₂ ∩ openSyncCore B hB α))) =
            (volume.restrict Box) (E_S ∩ { q | syncSheet B α q.1 q.2 = c₂ }) := by
        have hsub : Prod.mk c₂ ⁻¹' (Subtype.val '' (S₂ ∩ openSyncCore B hB α)) ⊆ Box := by
          rintro q ⟨⟨⟨_, x', y'⟩, hdom⟩, _, h_eq⟩
          have hd := DissipativeSystem.mem_systemDomain_iff.mp hdom
          have hxy : q = (x', y') := (congrArg Prod.snd h_eq).symm
          rw [hxy]
          exact ⟨⟨hd.1, hd.2.1⟩, ⟨hd.2.2.1, hd.2.2.2⟩⟩
        rw [← inter_eq_left.mpr hsub, ← Measure.restrict_apply
          (measurable_prodMk_left (hme₂.measurableSet_image.mpr
            (hS₂_m.inter (measurableSet_openSyncCore B hB α))))]
        refine measure_congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico),
          twoSquare_ae_clean B hB α] with q hqI ⟨hx_pos, hclean⟩
        let qd : P₂.SystemDomain := ⟨(c₂, q), DissipativeSystem.mem_systemDomain_iff.mpr
          ⟨hqI.1.1, hqI.1.2, hqI.2.1, hqI.2.2⟩⟩
        obtain ⟨k, _, hk_int⟩ := hN₀_back (q.2 - α * q.1)
        have hiff_sync : qd ∈ openSyncCore B hB α ↔ qd.1.1 = syncSheet B α q.1 q.2 := by
          refine ⟨fun hq_s ↦ ?_, fun hsc ↦ ?_⟩
          · rcases hq_s with ⟨_, k₁, hc₁, hy₁, hj₁⟩
            have hh : ∃ m : ℕ, Int.fract (q.2 - α * q.1 - (m : ℝ) * α) ∈ interior B :=
              ⟨k₁, by rw [P₂.openBarrierSet_def, twoSquare_backwardHit_eq'] at hy₁; exact hy₁⟩
            have hfk : Nat.find hh = k₁ := le_antisymm
              (Nat.find_le (by
                rw [P₂.openBarrierSet_def, twoSquare_backwardHit_eq'] at hy₁; exact hy₁))
              (by
                by_contra! hlt
                have hb := (hj₁ (Nat.find hh) hlt).2
                rw [twoSquare_backwardHit_eq'] at hb
                exact hb (subset_closure (interior_subset (Nat.find_spec hh))))
            rw [syncSheet_def, dite_eq_left hh, hfk]
            rw [twoSquare_backwardHit_eq'] at hc₁
            change ((twoSquareRegion.toOrigami.σa⁻¹) ^ k₁) c₂ = twoSq0 at hc₁
            change c₂ = if Even k₁ then twoSq0 else twoSq1
            by_cases hev : Even k₁
            · rw [ite_eq_left hev]; rwa [← (twoSquare_σa_inv_pow_eq_self k₁ c₂).mpr hev]
            · rw [ite_eq_right hev]
              have hne := (twoSquare_σa_inv_pow_ne_self k₁ c₂).mpr (Nat.not_even_iff_odd.mp hev)
              rw [hc₁] at hne
              rcases twoSquare_cases c₂ with h | h
              · rw [h] at hne
                exact False.elim (twoSq0_ne_twoSq1 (hne.trans twoSquare_σa_inv_twoSq0))
              · exact h
          · have hh : ∃ m : ℕ, Int.fract (q.2 - α * q.1 - (m : ℝ) * α) ∈ interior B := ⟨k, hk_int⟩
            let k₁ := Nat.find hh
            rw [syncSheet_def, dite_eq_left hh] at hsc
            refine ⟨hx_pos, k₁, ?_, ?_, fun j hjk ↦ ?_⟩
            · rw [twoSquare_backwardHit_eq']
              change ((twoSquareRegion.toOrigami.σa⁻¹) ^ k₁) qd.1.1 = twoSq0
              rw [hsc]
              by_cases hev : Even k₁
              · rw [ite_eq_left hev]; exact (twoSquare_σa_inv_pow_eq_self k₁ twoSq0).mpr hev
              · rw [ite_eq_right hev]
                exact ((twoSquare_σa_inv_pow_ne_self k₁ twoSq1).mpr
                  (Nat.not_even_iff_odd.mp hev)).trans twoSquare_σa_inv_twoSq1
            · rw [P₂.openBarrierSet_def, twoSquare_backwardHit_eq']
              exact Nat.find_spec hh
            · rw [twoSquare_backwardHit_eq']
              exact ⟨(hclean j).1, fun hcl ↦ (hclean j).2 ⟨hcl, Nat.find_min hh hjk⟩⟩
        refine ⟨fun ⟨p', ⟨hpS₂, hp_sync⟩, hp_eq⟩ ↦ ?_, fun ⟨hqES, hsc⟩ ↦ ?_⟩
        · have hp_d : p' = qd := Subtype.ext hp_eq
          have hq_eq : q = p'.1.2 := (congrArg Prod.snd hp_eq).symm
          exact ⟨hq_eq ▸ hpS₂, (hiff_sync.mp (hp_d ▸ hp_sync)).symm⟩
        · exact ⟨qd, ⟨hqES, hiff_sync.mpr hsc.symm⟩, rfl⟩
      simp_rw [hbr]
      have hsum2 : (∑ c₂ : twoSquareRegion.squares,
          (volume.restrict Box) (E_S ∩ { q | syncSheet B α q.1 q.2 = c₂ })) =
          (volume.restrict Box) (E_S ∩ { q | syncSheet B α q.1 q.2 = twoSq0 }) +
          (volume.restrict Box) (E_S ∩ { q | syncSheet B α q.1 q.2 = twoSq1 }) := by
        rw [Fintype.sum_eq_add twoSq0 twoSq1 twoSq0_ne_twoSq1 fun x hx ↦
          (twoSquare_cases x).elim (fun h ↦ False.elim (hx.1 h))
            (fun h ↦ False.elim (hx.2 h))]
      change (∑ c₂ : twoSquareRegion.squares,
        (volume.restrict Box) (E_S ∩ { q | syncSheet B α q.1 q.2 = c₂ })) = _
      have hdisj : Disjoint (E_S ∩ { q | syncSheet B α q.1 q.2 = twoSq0 })
          (E_S ∩ { q | syncSheet B α q.1 q.2 = twoSq1 }) :=
        disjoint_left.mpr fun _ h0 h1 ↦ twoSq0_ne_twoSq1 (h0.2.symm.trans h1.2)
      have hm_s1 : MeasurableSet { q : ℝ × ℝ | syncSheet B α q.1 q.2 = twoSq1 } := by
        have hA (k : ℕ) : MeasurableSet { q : ℝ × ℝ |
            Int.fract (q.2 - α * q.1 - (k : ℝ) * α) ∈ interior B } :=
          isOpen_interior.measurableSet.preimage (measurable_fract.comp
            ((measurable_snd.sub (measurable_const.mul measurable_fst)).sub measurable_const))
        have hpre1 : { q : ℝ × ℝ | syncSheet B α q.1 q.2 = twoSq1 } =
            ⋃ k : ℕ, if Odd k then
              { q | Int.fract (q.2 - α * q.1 - (k : ℝ) * α) ∈ interior B } ∩
                ⋂ j : Fin k,
                  { q | Int.fract (q.2 - α * q.1 - (j.1 : ℝ) * α) ∈ interior B }ᶜ
            else ∅ := by
          ext q; simp only [mem_ofPred_eq, mem_iUnion]
          by_cases hh : ∃ k : ℕ, Int.fract (q.2 - α * q.1 - (k : ℝ) * α) ∈ interior B
          · rw [syncSheet_def, dite_eq_left hh]
            constructor
            · intro hq
              have ho : Odd (Nat.find hh) := Nat.not_even_iff_odd.mp fun hev ↦ by
                rw [ite_eq_left hev] at hq; exact twoSq0_ne_twoSq1 hq
              exact ⟨Nat.find hh, by rw [ite_eq_left ho]; exact ⟨Nat.find_spec hh,
                mem_iInter.mpr fun j ↦ Nat.find_min hh j.2⟩⟩
            · rintro ⟨k, hk⟩
              by_cases ho : Odd k
              · rw [ite_eq_left ho] at hk
                have hfk : Nat.find hh = k := le_antisymm (Nat.find_le hk.1) (by
                  by_contra! hlt
                  exact (mem_iInter.mp hk.2 ⟨Nat.find hh, hlt⟩) (Nat.find_spec hh))
                rw [hfk, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
              · rw [ite_eq_right ho] at hk; exact hk.elim
          · rw [syncSheet_def, dite_eq_right hh]
            refine ⟨fun h ↦ (twoSq0_ne_twoSq1 h).elim, fun ⟨k, hk⟩ ↦ ?_⟩
            by_cases ho : Odd k
            · rw [ite_eq_left ho] at hk; exact (hh ⟨k, hk.1⟩).elim
            · rw [ite_eq_right ho] at hk; exact hk.elim
        rw [hpre1]
        refine MeasurableSet.iUnion fun k ↦ ?_
        split_ifs
        · exact (hA k).inter (MeasurableSet.iInter fun j : Fin k ↦ (hA j.1).compl)
        · exact MeasurableSet.empty
      rw [hsum2, ← measure_union hdisj (hES_m.inter hm_s1)]
      have hunion_eq : (E_S ∩ { q | syncSheet B α q.1 q.2 = twoSq0 }) ∪
          (E_S ∩ { q | syncSheet B α q.1 q.2 = twoSq1 }) = E_S := by
        ext q; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hq ↦
          (twoSquare_cases (syncSheet B α q.1 q.2)).elim (fun h0 ↦ Or.inl ⟨hq, h0⟩)
            fun h1 ↦ Or.inr ⟨hq, h1⟩⟩
      rw [hunion_eq, Measure.restrict_apply hES_m, inter_eq_left.mpr hES_sub]
    have hCyc_val : cyclicPhaseMeasure n (S ∩ cyclicRecurrentSet n hn B α) = volume E_S := by
      have hm_core : MeasurableSet (cyclicOpenSyncCore n hn B α) :=
        measurableSet_cyclicSyncFiber n B α _
      have h_rec : cyclicPhaseMeasure n (S ∩ cyclicRecurrentSet n hn B α) =
          cyclicPhaseMeasure n (S ∩ cyclicOpenSyncCore n hn B α) :=
        measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl
          (cyclicOpenSyncCore_ae_eq_cyclicRecurrentSet hn B hB hB_ne hα0 hα).symm)
      rw [h_rec, cyclicPhaseMeasure_apply,
        Measure.prod_apply (hme_cyc.measurableSet_image.mpr (hSm.inter hm_core)),
        lintegral_count]
      obtain ⟨_, _, hN₀_back, _⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
      have hbr_c (c : (nSquareTorusRegion n).squares) :
          volume (Prod.mk c ⁻¹' (Subtype.val '' (S ∩ cyclicOpenSyncCore n hn B α))) =
            volume (E_c c) := by
        have hsub : Prod.mk c ⁻¹' (Subtype.val '' (S ∩ cyclicOpenSyncCore n hn B α)) ⊆ Box := by
          rintro q ⟨⟨⟨_, x', y'⟩, hdom⟩, _, h_eq⟩
          have hd := mem_cyclicDomain_iff.mp hdom
          have hxy : q = (x', y') := (congrArg Prod.snd h_eq).symm
          rw [hxy]
          exact ⟨⟨hd.1, hd.2.1⟩, ⟨hd.2.2.1, hd.2.2.2⟩⟩
        rw [← inter_eq_left.mpr hsub, ← Measure.restrict_apply
            (measurable_prodMk_left (hme_cyc.measurableSet_image.mpr (hSm.inter hm_core))),
          ← inter_eq_left.mpr (fun _ h ↦ h.2.1 : E_c c ⊆ Box),
          ← Measure.restrict_apply (hEc_m c)]
        refine measure_congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico),
          twoSquare_ae_clean B hB α] with q hqI ⟨hx_pos, hclean⟩
        let qd : CyclicDomain n := ⟨(c, q), mem_cyclicDomain_iff.mpr
          ⟨hqI.1.1, hqI.1.2, hqI.2.1, hqI.2.2⟩⟩
        obtain ⟨k, _, hk_int⟩ := hN₀_back (q.2 - α * q.1)
        have hiff_c : qd ∈ cyclicOpenSyncCore n hn B α ↔
            cyclicSyncSheet n hn B α q.1 q.2 = c := by
          refine ⟨fun ⟨_, k₁, hc₁, hy₁, hj₁⟩ ↦ ?_, fun hsc ↦ ?_⟩
          · have hh : ∃ m : ℕ, Int.fract (q.2 - α * q.1 - (m : ℝ) * α) ∈ interior B := ⟨k₁, hy₁⟩
            have hfk : Nat.find hh = k₁ := le_antisymm (Nat.find_le hy₁) (by
              by_contra! hlt
              exact (hj₁ (Nat.find hh) hlt).2 (subset_closure (interior_subset (Nat.find_spec hh))))
            rw [cyclicSyncSheet_def, dite_eq_left hh, hfk]
            exact ((inv_pow ((nSquareTorusRegion n).toOrigami.σa) k₁ ▸ hc₁ :
              (((nSquareTorusRegion n).toOrigami.σa ^ k₁)⁻¹) c = nSquareZero n hn) |>
              Equiv.Perm.inv_eq_iff_eq.mp).symm
          · have hh : ∃ m : ℕ, Int.fract (q.2 - α * q.1 - (m : ℝ) * α) ∈ interior B := ⟨k, hk_int⟩
            let k₁ := Nat.find hh
            rw [cyclicSyncSheet_def, dite_eq_left hh] at hsc
            refine ⟨hx_pos, k₁, ?_, Nat.find_spec hh, fun j hjk ↦ ?_⟩
            · change (((nSquareTorusRegion n).toOrigami.σa⁻¹) ^ k₁) c = nSquareZero n hn
              rw [← hsc, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
            · exact ⟨(hclean j).1, fun hcl ↦ (hclean j).2 ⟨hcl, Nat.find_min hh hjk⟩⟩
        refine ⟨fun ⟨p', ⟨hpS, hp_sync⟩, hp_eq⟩ ↦ ?_, fun ⟨hqS, _, hsc⟩ ↦ ?_⟩
        · have hp_d : p' = qd := Subtype.ext hp_eq
          exact ⟨⟨p', hpS, hp_eq⟩, hqI, hiff_c.mp (hp_d ▸ hp_sync)⟩
        · obtain ⟨p', hpS, hp_eq⟩ := hqS
          have hp_d : p' = qd := Subtype.ext hp_eq
          exact ⟨qd, ⟨hp_d ▸ hpS, hiff_c.mpr hsc⟩, rfl⟩
      simp_rw [hbr_c]
      have hdisj_Ec : Pairwise fun c₁ c₂ ↦ Disjoint (E_c c₁) (E_c c₂) := fun c₁ c₂ hne ↦
        disjoint_left.mpr fun _ (h1 : _ ∧ _ ∧ _) (h2 : _ ∧ _ ∧ _) ↦ hne (h1.2.2.symm.trans h2.2.2)
      rw [← measure_iUnion hdisj_Ec hEc_m]
    exact hP₂_val.trans hCyc_val.symm
  rw [← hmeas_eq]
  obtain ⟨t₁, ht₁, hsync⟩ := cyclicBarrierFlow_eventual_sync_core n hn B hB hB_ne hα0 hα p
  let f₁ (t : ℝ) : ℝ := (Subtype.val '' S).indicator 1 (cyclicBarrierFlow n hn B α t p.1)
  let f₂ (t : ℝ) : ℝ := (Subtype.val '' S₂).indicator 1 (P₂.dissipativeFlow α t p₂.1)
  have hf₁_m : Measurable f₁ :=
    (measurable_const.indicator hSm_img).comp (measurable_cyclicBarrierFlow n hn B hB α p.1)
  have hf₂_m : Measurable f₂ := by
    have hme₂ : MeasurableEmbedding (Subtype.val : P₂.SystemDomain → P₂.PhaseSpace) :=
      MeasurableEmbedding.subtype_coe
        (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
    have hm_f2 : Measurable (fun t : ℝ ↦ (P₂.dissipativeFlow α t p₂.1).2) := by
      have htor_eq : ∀ t : ℝ, 0 ≤ t → (P₂.dissipativeFlow α t p₂.1).2 =
          (Int.fract (p.1.2.1 + t / √(1 + α ^ 2)),
           Int.fract (p.1.2.2 + α * (t / √(1 + α ^ 2)))) := fun t ht ↦ by
        have hd := P₂.dissipativeFlow_mem_systemDomain α ht p₂.2
        have hd' := DissipativeSystem.mem_systemDomain_iff.mp hd
        have htor := toUnitTorus_flowWithHoriz P₂.origami P₂.edgeTarget (α := α) (p := p₂.1)
          (h := t / √(1 + α ^ 2)) (div_nonneg ht (Real.sqrt_nonneg _)) ⟨hp_dom.1, hp_dom.2.1⟩
        change (Int.fract (P₂.dissipativeFlow α t p₂.1).2.1,
            Int.fract (P₂.dissipativeFlow α t p₂.1).2.2) = _ at htor
        rw [Int.fract_eq_self.mpr ⟨hd'.1, hd'.2.1⟩,
          Int.fract_eq_self.mpr ⟨hd'.2.2.1, hd'.2.2.2⟩] at htor
        exact htor
      let g_pos (t : ℝ) : ℝ × ℝ :=
        (Int.fract (p.1.2.1 + t / √(1 + α ^ 2)),
         Int.fract (p.1.2.2 + α * (t / √(1 + α ^ 2))))
      have hg_m : Measurable g_pos :=
        (measurable_fract.comp (measurable_const.add (measurable_id.div_const _))).prodMk
          (measurable_fract.comp (measurable_const.add
            (measurable_const.mul (measurable_id.div_const _))))
      have hg_neg : Measurable (fun t : ℝ ↦ (P₂.dissipativeFlow α t p₂.1).2) := by
        have hneg_eq : ∀ t < (0 : ℝ), (P₂.dissipativeFlow α t p₂.1).2 =
            (p.1.2.1 + t / √(1 + α ^ 2), Int.fract (p.1.2.2 + α * (t / √(1 + α ^ 2)))) :=
          fun t ht ↦ by
            have hlt1 : p.1.2.1 + t / √(1 + α ^ 2) < 1 := by
              have hdiv_neg : t / √(1 + α ^ 2) < 0 :=
                div_neg_of_neg_of_pos ht (Real.sqrt_pos.mpr (by positivity))
              linarith [hp_dom.2.1]
            change (flowWithHoriz P₂.origami P₂.edgeTarget α (t / √(1 + α ^ 2)) p₂.1).2 = _
            rw [flowWithHoriz_def, ite_eq_left hlt1]
        have hm_n : Measurable (fun t : ℝ ↦
            (p.1.2.1 + t / √(1 + α ^ 2), Int.fract (p.1.2.2 + α * (t / √(1 + α ^ 2))))) :=
          (measurable_const.add (measurable_id.div_const _)).prodMk
            (measurable_fract.comp (measurable_const.add
              (measurable_const.mul (measurable_id.div_const _))))
        rw [show (fun t : ℝ ↦ (P₂.dissipativeFlow α t p₂.1).2) =
            fun t : ℝ ↦ if 0 ≤ t then g_pos t else
              (p.1.2.1 + t / √(1 + α ^ 2), Int.fract (p.1.2.2 + α * (t / √(1 + α ^ 2)))) from
          funext fun t ↦ by
            by_cases ht : 0 ≤ t
            · rw [ite_eq_left ht]; exact htor_eq t ht
            · rw [ite_eq_right ht]; exact hneg_eq t (not_le.mp ht)]
        exact Measurable.ite (measurableSet_le measurable_const measurable_id) hg_m hm_n
      exact hg_neg
    have hf₂_eq : ∀ t : ℝ, 0 ≤ t → f₂ t = E_S.indicator 1 (P₂.dissipativeFlow α t p₂.1).2 :=
      fun t ht ↦ by
        dsimp only [f₂]
        have hd := P₂.dissipativeFlow_mem_systemDomain α ht p₂.2
        simp only [Set.indicator_apply, Pi.one_apply, mem_image, Subtype.exists, S₂, mem_ofPred_eq]
        refine if_congr ⟨fun ⟨_, _, hES, heq⟩ ↦ (congrArg Prod.snd heq) ▸ hES,
          fun hES ↦ ⟨_, hd, hES, rfl⟩⟩ rfl rfl
    let f₂_alt (t : ℝ) : ℝ :=
      if 0 ≤ t then E_S.indicator 1 (P₂.dissipativeFlow α t p₂.1).2
      else (Subtype.val '' S₂).indicator 1
        ((P₂.origami.σb ^ ⌊p.1.2.2 + α * (t / √(1 + α ^ 2))⌋.toNat) p₂.1.1,
          p.1.2.1 + t / √(1 + α ^ 2), Int.fract (p.1.2.2 + α * (t / √(1 + α ^ 2))))
    have hf₂_alt_eq : f₂ = f₂_alt := funext fun t ↦ by
      dsimp only [f₂_alt]
      by_cases ht : 0 ≤ t
      · rw [ite_eq_left ht]; exact hf₂_eq t ht
      · rw [ite_eq_right ht]
        have hlt1 : p.1.2.1 + t / √(1 + α ^ 2) < 1 := by
          have hdiv_neg : t / √(1 + α ^ 2) < 0 :=
            div_neg_of_neg_of_pos (not_le.mp ht) (Real.sqrt_pos.mpr (by positivity))
          linarith [hp_dom.2.1]
        dsimp only [f₂]
        change (Subtype.val '' S₂).indicator 1
          (flowWithHoriz P₂.origami P₂.edgeTarget α (t / √(1 + α ^ 2)) p₂.1) = _
        rw [flowWithHoriz_def, ite_eq_left hlt1]
    rw [hf₂_alt_eq]
    refine Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_const.indicator hES_m).comp hm_f2) ?_
    have hm_neg_pt : Measurable (fun t : ℝ ↦
        ((P₂.origami.σb ^ ⌊p.1.2.2 + α * (t / √(1 + α ^ 2))⌋.toNat) p₂.1.1,
          p.1.2.1 + t / √(1 + α ^ 2), Int.fract (p.1.2.2 + α * (t / √(1 + α ^ 2))))) :=
      ((measurable_of_countable (α := ℕ) fun m ↦ (P₂.origami.σb ^ m) p₂.1.1).comp
        ((measurable_of_countable (α := ℤ) Int.toNat).comp
          (Int.measurable_floor.comp (measurable_const.add
            (measurable_const.mul (measurable_id.div_const _)))))).prodMk
        ((measurable_const.add (measurable_id.div_const _)).prodMk
          (measurable_fract.comp (measurable_const.add
            (measurable_const.mul (measurable_id.div_const _)))))
    exact (measurable_const.indicator (hme₂.measurableSet_image.mpr hS₂_m)).comp hm_neg_pt
  have hf₁_bd (t : ℝ) : |f₁ t| ≤ 1 := by
    dsimp only [f₁]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hf₂_bd (t : ℝ) : |f₂ t| ≤ 1 := by
    dsimp only [f₂]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hf₁_int (a b : ℝ) : IntervalIntegrable f₁ volume a b :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hf₁_m.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hf₁_bd t)
  have hf₂_int (a b : ℝ) : IntervalIntegrable f₂ volume a b :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hf₂_m.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hf₂_bd t)
  let sq : ℝ := √(1 + α ^ 2)
  have hsq : 0 < sq := Real.sqrt_pos.mpr (by positivity)
  let Z_zero : Set ℝ := Set.range fun m : ℤ ↦ ((m : ℝ) - p.1.2.1) * sq
  have hZ_null : (volume : Measure ℝ) Z_zero = 0 :=
    (Set.countable_range _).measure_zero volume
  have hae_eq_after : ∀ T ≥ t₁,
      ∫ t in t₁..T, f₁ t = ∫ t in t₁..T, f₂ t := fun T hT ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    have hae_notZ : ∀ᵐ t : ℝ ∂volume, t ∉ Z_zero := ae_iff.mpr (by simpa using hZ_null)
    refine hae_notZ.mono fun t ht_nZ ht_mem ↦ ?_
    rw [uIoc_of_le hT] at ht_mem
    have ht0 : 0 ≤ t := ht₁.trans ht_mem.1.le
    let q₁ := cyclicBarrierFlowDom n hn B α t ht0 p
    let q₂ := P₂.dissipativeFlowDom α t ht0 p₂
    have hq₁d := mem_cyclicDomain_iff.mp q₁.2
    have hq₂d := DissipativeSystem.mem_systemDomain_iff.mp q₂.2
    have htor₁ := toUnitTorus_flowWithHoriz (nSquareTorusRegion n).toOrigami
      (cyclicBarrierEdgeTarget n hn B) (α := α) (p := p.1)
      (h := t / sq) (div_nonneg ht0 hsq.le) ⟨hp_dom.1, hp_dom.2.1⟩
    have htor₂ := toUnitTorus_flowWithHoriz P₂.origami P₂.edgeTarget (α := α) (p := p₂.1)
      (h := t / sq) (div_nonneg ht0 hsq.le) ⟨hp_dom.1, hp_dom.2.1⟩
    change (Int.fract q₁.1.2.1, Int.fract q₁.1.2.2) = _ at htor₁
    change (Int.fract q₂.1.2.1, Int.fract q₂.1.2.2) = _ at htor₂
    rw [Int.fract_eq_self.mpr ⟨hq₁d.1, hq₁d.2.1⟩,
      Int.fract_eq_self.mpr ⟨hq₁d.2.2.1, hq₁d.2.2.2⟩] at htor₁
    rw [Int.fract_eq_self.mpr ⟨hq₂d.1, hq₂d.2.1⟩,
      Int.fract_eq_self.mpr ⟨hq₂d.2.2.1, hq₂d.2.2.2⟩] at htor₂
    have hxy_eq : q₁.1.2 = q₂.1.2 := htor₁.trans htor₂.symm
    have hqx_pos : 0 < q₁.1.2.1 := by
      refine lt_of_le_of_ne hq₁d.1 fun hx0 ↦ ht_nZ ?_
      have hfr0 : Int.fract (p.1.2.1 + t / sq) = 0 := (congrArg Prod.fst htor₁).symm.trans hx0.symm
      obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp hfr0
      refine ⟨m, ?_⟩
      have h1 : t / sq = (m : ℝ) - p.1.2.1 := by linarith
      exact (div_eq_iff hsq.ne').mp h1 |>.symm
    have hq₁_sheet : q₁.1.1 = cyclicSyncSheet n hn B α q₁.1.2.1 q₁.1.2.2 :=
      ((hsync t ht_mem.1.le ht0).1 hqx_pos).2
    have hiff : q₁.1 ∈ Subtype.val '' S ↔ q₂.1 ∈ Subtype.val '' S₂ := by
      constructor
      · intro hmem1
        refine ⟨q₂, ?_, rfl⟩
        change q₂.1.2 ∈ E_S
        rw [← hxy_eq]
        exact mem_iUnion.mpr ⟨q₁.1.1, hmem1,
          ⟨⟨hq₁d.1, hq₁d.2.1⟩, ⟨hq₁d.2.2.1, hq₁d.2.2.2⟩⟩, hq₁_sheet.symm⟩
      · rintro ⟨q₂', hq₂'S, hq₂'_eq⟩
        have hES_mem : q₁.1.2 ∈ E_S := by
          rw [hxy_eq, ← (congrArg Prod.snd hq₂'_eq : q₂'.1.2 = q₂.1.2)]; exact hq₂'S
        obtain ⟨c, hc_mem, _, hc_sheet⟩ := mem_iUnion.mp hES_mem
        have hc_eq : c = q₁.1.1 := hc_sheet.symm.trans hq₁_sheet.symm
        subst hc_eq
        exact hc_mem
    dsimp only [f₁, f₂]
    change (Subtype.val '' S).indicator 1 q₁.1 = (Subtype.val '' S₂).indicator 1 q₂.1
    simp only [Set.indicator_apply, Pi.one_apply, hiff]
  rw [Metric.tendsto_nhds] at htwo_tendsto ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htwo_tendsto (ε / 2) (half_pos hε))
  refine eventually_atTop.mpr ⟨max (max T₀ (t₁ + 1)) (4 * (t₁ + 1) / ε), fun T hT ↦ ?_⟩
  have hT_ge0 : T₀ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT_t1 : t₁ + 1 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT_eps : 4 * (t₁ + 1) / ε ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := by linarith
  have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf₁_int 0 t₁) (hf₁_int t₁ T)
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf₂_int 0 t₁) (hf₂_int t₁ T)
  have hint_diff : (∫ t in (0 : ℝ)..T, f₁ t) - (∫ t in (0 : ℝ)..T, f₂ t) =
      ∫ t in (0 : ℝ)..t₁, (f₁ t - f₂ t) := by
    rw [← hsplit₁, ← hsplit₂, hae_eq_after T (by linarith),
      add_sub_add_right_eq_sub, intervalIntegral.integral_sub (hf₁_int 0 t₁) (hf₂_int 0 t₁)]
  have hbd_init : |(1 / T) * (∫ t in (0 : ℝ)..T, f₁ t) -
      (1 / T) * (∫ t in (0 : ℝ)..T, f₂ t)| < ε / 2 := by
    rw [← mul_sub, hint_diff, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ f₁ t - f₂ t) (a := 0) (b := t₁) (C := 2) fun t _ ↦ by
        rw [Real.norm_eq_abs]
        linarith [abs_sub (f₁ t) (f₂ t), hf₁_bd t, hf₂_bd t]
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht₁] at hle
    have h1 : (1 / T) * |∫ t in (0 : ℝ)..t₁, (f₁ t - f₂ t)| ≤ 2 * t₁ / T := by
      calc (1 / T) * |∫ t in (0 : ℝ)..t₁, (f₁ t - f₂ t)|
          ≤ (1 / T) * (2 * t₁) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * t₁ / T := by ring
    have h2 : 2 * t₁ / T < ε / 2 := by
      rw [div_lt_div_iff₀ hT_pos zero_lt_two]
      have hmul := (div_le_iff₀ hε).mp hT_eps
      linarith
    exact h1.trans_lt h2
  have hclose₂ := hT₀ T hT_ge0
  rw [Real.dist_eq] at hclose₂ ⊢
  have htri := abs_sub_le ((1 / T) * (∫ t in (0 : ℝ)..T, f₁ t))
    ((1 / T) * (∫ t in (0 : ℝ)..T, f₂ t))
    ((P₂.phaseMeasure (S₂ ∩ P₂.recurrentSet α)).toReal)
  dsimp only [f₁, f₂, p₂, P₂] at hbd_init hclose₂ htri ⊢
  simp only [Pi.one_def] at hbd_init hclose₂ htri ⊢
  linarith [htri, hbd_init, hclose₂]

/-- Continuous-time uniform distribution for square-wise continuous observables on `CyclicDomain n`
(`paper-ids-bcy.tex:1200–1202`). -/
theorem cyclicUniformDistribution_continuous (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (p : CyclicDomain n)
    (φ : (nSquareTorusRegion n).squares → C(ℝ × ℝ, ℝ)) :
    Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
        φ (cyclicBarrierFlow n hn B α t p.1).1 (cyclicBarrierFlow n hn B α t p.1).2)
      atTop
      (𝓝 (∫ q in cyclicRecurrentSet n hn B α, φ q.1.1 q.1.2 ∂(cyclicPhaseMeasure n))) := by
  classical
  let Sq := (nSquareTorusRegion n).squares
  have hSq_ne : (Finset.univ : Finset Sq).Nonempty := ⟨nSquareZero n hn, Finset.mem_univ _⟩
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let Mφ : ℝ := (Finset.univ : Finset Sq).sup' hSq_ne
    fun c ↦ sSup ((fun q ↦ |φ c q|) '' K)
  have hMφ : ∀ c : Sq, ∀ q ∈ K, |φ c q| ≤ Mφ := fun c q hq ↦
    (le_csSup (hK.image (φ c).continuous.abs).bddAbove ⟨q, hq, rfl⟩).trans
      (Finset.le_sup' (fun d ↦ sSup ((fun r ↦ |φ d r|) '' K)) (Finset.mem_univ c))
  have hφ_meas : Measurable (fun q : cyclicPhaseSpace n ↦ φ q.1 q.2) := by
    have hsum_eq : (fun q : cyclicPhaseSpace n ↦ φ q.1 q.2) =
        fun q ↦ ∑ c ∈ (Finset.univ : Finset Sq), (if q.1 = c then φ c q.2 else 0) :=
      funext fun q ↦ by rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rw [hsum_eq]
    refine Finset.measurable_sum _ fun c _ ↦
      Measurable.ite (measurable_fst (measurableSet_singleton c))
        ((φ c).continuous.measurable.comp measurable_snd) measurable_const
  have hφ_int_dom : IntegrableOn (fun q : CyclicDomain n ↦ φ q.1.1 q.1.2)
      (cyclicRecurrentSet n hn B α) (cyclicPhaseMeasure n) := by
    have : IsFiniteMeasure ((cyclicPhaseMeasure n).restrict (cyclicRecurrentSet n hn B α)) :=
      ⟨by rw [Measure.restrict_apply_univ,
            cyclicPhaseMeasure_cyclicRecurrentSet hn B hB hB_ne hα0 hα]
          exact ENNReal.one_lt_top⟩
    refine Integrable.of_bound (hφ_meas.comp measurable_subtype_coe).aestronglyMeasurable Mφ
      (Eventually.of_forall fun q ↦ ?_)
    have hqd := mem_cyclicDomain_iff.mp q.2
    rw [Real.norm_eq_abs]
    exact hMφ q.1.1 q.1.2 ⟨⟨hqd.1, hqd.2.1.le⟩, ⟨hqd.2.2.1, hqd.2.2.2.le⟩⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc_ex : ∀ c : Sq, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → |φ c x - φ c y| < ε / 4 :=
    fun c ↦ Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous (φ c).continuous.continuousOn) (ε / 4) (by linarith)
  choose δ_fn hδ_pos huc using huc_ex
  let δ : ℝ := (Finset.univ : Finset Sq).inf' hSq_ne δ_fn
  have hδ : 0 < δ := (Finset.lt_inf'_iff hSq_ne).mpr fun c _ ↦ hδ_pos c
  obtain ⟨k_grid, hk_grid⟩ := exists_nat_one_div_lt hδ
  let m : ℕ := k_grid + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  let G (c : Sq) (i j : Fin m) : Set (CyclicDomain n) :=
    { q | q.1.1 = c ∧ q.1.2.1 ∈ Ico ((i : ℝ) / m) (((i : ℝ) + 1) / m) ∧
      q.1.2.2 ∈ Ico ((j : ℝ) / m) (((j : ℝ) + 1) / m) }
  have hG_m (c : Sq) (i j : Fin m) : MeasurableSet (G c i j) :=
    ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton c)).inter
      (((measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)) measurableSet_Ico).inter
        ((measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)) measurableSet_Ico))
  have hG_bd (c : Sq) (i j : Fin m) (c' : Sq) :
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
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_image, Subtype.exists, G, mem_prod, mem_Ico]
        constructor
        · rintro ⟨_, _, ⟨_, hx, hy⟩, h_eq⟩
          have h1x := congrArg (fun z : cyclicPhaseSpace n ↦ z.2.1) h_eq
          have h1y := congrArg (fun z : cyclicPhaseSpace n ↦ z.2.2) h_eq
          dsimp only at h1x h1y; rw [← h1x, ← h1y]; exact ⟨hx, hy⟩
        · rintro ⟨hx, hy⟩
          have hi_lt : ((i : ℝ) + 1) / m ≤ 1 := (div_le_one hm_pos).mpr
            (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
          have hj_lt : ((j : ℝ) + 1) / m ≤ 1 := (div_le_one hm_pos).mpr
            (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
          exact ⟨(c', x, y), mem_cyclicDomain_iff.mpr
            ⟨(div_nonneg (Nat.cast_nonneg i) hm_pos.le).trans hx.1, hx.2.trans_le hi_lt,
             (div_nonneg (Nat.cast_nonneg j) hm_pos.le).trans hy.1, hy.2.trans_le hj_lt⟩,
            ⟨rfl, hx, hy⟩, rfl⟩
      rw [hset, frontier_prod_eq, frontier_Ico hi1, frontier_Ico hj1]
      have hfr1 : (volume : Measure ℝ) {(i : ℝ) / m, ((i : ℝ) + 1) / m} = 0 :=
        measure_union_null Real.volume_singleton Real.volume_singleton
      have hfr2 : (volume : Measure ℝ) {(j : ℝ) / m, ((j : ℝ) + 1) / m} = 0 :=
        measure_union_null Real.volume_singleton Real.volume_singleton
      rw [Measure.volume_eq_prod]
      exact measure_union_null (by rw [Measure.prod_prod, hfr2, mul_zero])
        (by rw [Measure.prod_prod, hfr1, zero_mul])
    · have hset : { q : ℝ × ℝ | (c', q) ∈ Subtype.val '' G c i j } = ∅ := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_image, Subtype.exists, G, mem_empty_iff_false,
          iff_false, not_exists, not_and]
        rintro _ _ ⟨rfl, _⟩ h_eq; exact hcc (congrArg Prod.fst h_eq).symm
      rw [hset, frontier_empty, measure_empty]
  let idx : ℝ → Fin m :=
    fun x ↦ ⟨min (⌊x * m⌋.toNat) k_grid, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hidx_mem {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
      x ∈ Ico ((idx x : ℝ) / m) (((idx x : ℝ) + 1) / m) := by
    have hxm_lt : x * m < m := (mul_lt_iff_lt_one_left hm_pos).mpr hx.2
    have hfl_lt : ⌊x * m⌋ < (m : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hxm_lt)
    have hfl_nn : 0 ≤ ⌊x * m⌋ := Int.floor_nonneg.mpr (mul_nonneg hx.1 hm_pos.le)
    have htoNat : ⌊x * m⌋.toNat ≤ k_grid := by omega
    have hidx_eq : (idx x : ℕ) = ⌊x * m⌋.toNat := min_eq_left htoNat
    rw [hidx_eq,
      show (⌊x * m⌋.toNat : ℝ) = (⌊x * m⌋ : ℝ) by exact_mod_cast Int.toNat_of_nonneg hfl_nn]
    exact ⟨(div_le_iff₀ hm_pos).mpr (Int.floor_le (x * m)),
      (lt_div_iff₀ hm_pos).mpr (Int.lt_floor_add_one (x * m))⟩
  have hG_uniq (q : CyclicDomain n) : ∃! t : Sq × Fin m × Fin m, q ∈ G t.1 t.2.1 t.2.2 := by
    have hqd := mem_cyclicDomain_iff.mp q.2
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
  let ψ (x : cyclicPhaseSpace n) : ℝ :=
    ∑ t ∈ (Finset.univ : Finset (Sq × Fin m × Fin m)),
      φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
        (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 x
  have hψ_close (q : CyclicDomain n) : |φ q.1.1 q.1.2 - ψ q.1| < ε / 4 := by
    obtain ⟨t₀, ht₀_mem, ht₀_uniq⟩ := hG_uniq q
    have h_ind (t : Sq × Fin m × Fin m) :
        (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : cyclicPhaseSpace n → ℝ) q.1 =
          if t = t₀ then 1 else 0 := by
      by_cases h : t = t₀
      · subst h
        rw [ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim)]
        exact Set.indicator_of_mem (s := Subtype.val '' G t.1 t.2.1 t.2.2) (a := q.1)
          ⟨q, ht₀_mem, rfl⟩ 1
      · rw [ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)]
        exact Set.indicator_of_notMem (s := Subtype.val '' G t.1 t.2.1 t.2.2) (a := q.1)
          (by rintro ⟨q', hq', hqq⟩; exact h (ht₀_uniq t (Subtype.ext hqq ▸ hq'))) 1
    have hψ_val : ψ q.1 = φ t₀.1 ((t₀.2.1 : ℝ) / m, (t₀.2.2 : ℝ) / m) := by
      dsimp only [ψ]
      simp_rw [h_ind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hψ_val, ← ht₀_mem.1]
    have hqd := mem_cyclicDomain_iff.mp q.2
    have hqK : q.1.2 ∈ K := ⟨⟨hqd.1, hqd.2.1.le⟩, ⟨hqd.2.2.1, hqd.2.2.2.le⟩⟩
    have hgK : (((t₀.2.1 : ℝ) / m, (t₀.2.2 : ℝ) / m) : ℝ × ℝ) ∈ K :=
      ⟨⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        (div_le_one hm_pos).mpr (by exact_mod_cast t₀.2.1.isLt.le)⟩,
       ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        (div_le_one hm_pos).mpr (by exact_mod_cast t₀.2.2.isLt.le)⟩⟩
    have hdist : dist q.1.2 ((t₀.2.1 : ℝ) / m, (t₀.2.2 : ℝ) / m) < δ := by
      have h1 : |q.1.2.1 - (t₀.2.1 : ℝ) / m| < 1 / (m : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht₀_mem.2.1.1)]
        have := ht₀_mem.2.1.2; rw [add_div] at this; linarith
      have h2 : |q.1.2.2 - (t₀.2.2 : ℝ) / m| < 1 / (m : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht₀_mem.2.2.1)]
        have := ht₀_mem.2.2.2; rw [add_div] at this; linarith
      exact (max_lt h1 h2).trans (by exact_mod_cast hk_grid)
    exact huc q.1.1 q.1.2 hqK _ hgK
      (hdist.trans_le (Finset.inf'_le δ_fn (Finset.mem_univ q.1.1)))
  have hme : MeasurableEmbedding (Subtype.val : CyclicDomain n → cyclicPhaseSpace n) :=
    MeasurableEmbedding.subtype_coe
      (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
  have h_term_int (t : Sq × Fin m × Fin m) :
      IntegrableOn (fun q : CyclicDomain n ↦
        φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
          (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 q.1)
        (cyclicRecurrentSet n hn B α) (cyclicPhaseMeasure n) := by
    have hm_t := hme.measurableSet_image.mpr (hG_m t.1 t.2.1 t.2.2)
    have : IsFiniteMeasure ((cyclicPhaseMeasure n).restrict (cyclicRecurrentSet n hn B α)) :=
      ⟨by rw [Measure.restrict_apply_univ,
            cyclicPhaseMeasure_cyclicRecurrentSet hn B hB hB_ne hα0 hα]
          exact ENNReal.one_lt_top⟩
    refine Integrable.const_mul (Integrable.of_bound ((measurable_const.indicator hm_t).comp
      measurable_subtype_coe).aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ ?_)) _
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, Set.indicator_apply]
    change |if _ then (1 : ℝ) else 0| ≤ 1
    split_ifs <;> norm_num
  have hψ_dom_int : IntegrableOn (fun q : CyclicDomain n ↦ ψ q.1)
      (cyclicRecurrentSet n hn B α) (cyclicPhaseMeasure n) := by
    change IntegrableOn (fun q : CyclicDomain n ↦ ∑ t ∈ Finset.univ, _) _ _
    refine Finset.induction_on (Finset.univ : Finset (Sq × Fin m × Fin m))
      (by simp) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (h_term_int a).add ih
  have h_int_ψ : ∫ q in cyclicRecurrentSet n hn B α, ψ q.1 ∂(cyclicPhaseMeasure n) =
      ∑ t ∈ (Finset.univ : Finset (Sq × Fin m × Fin m)),
        φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
          (cyclicPhaseMeasure n (G t.1 t.2.1 t.2.2 ∩ cyclicRecurrentSet n hn B α)).toReal := by
    dsimp only [ψ]
    have hsum_int_aux : ∀ s : Finset (Sq × Fin m × Fin m),
        IntegrableOn (fun q : CyclicDomain n ↦
          ∑ t ∈ s, φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
            (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 q.1)
          (cyclicRecurrentSet n hn B α) (cyclicPhaseMeasure n) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert b s' hb ih' => simp_rw [Finset.sum_insert hb]; exact (h_term_int b).add ih'
    have hsum_int : ∀ s : Finset (Sq × Fin m × Fin m),
        ∫ q in cyclicRecurrentSet n hn B α, (∑ t ∈ s, φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
            (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 q.1) ∂(cyclicPhaseMeasure n) =
          ∑ t ∈ s, ∫ q in cyclicRecurrentSet n hn B α, φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
            (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1 q.1 ∂(cyclicPhaseMeasure n) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (h_term_int a) (hsum_int_aux s), ih]
    rw [hsum_int]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hpre : (fun q : CyclicDomain n ↦
        (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : cyclicPhaseSpace n → ℝ) q.1) =
        (G t.1 t.2.1 t.2.2).indicator (1 : CyclicDomain n → ℝ) := funext fun q ↦ by
      simp only [Set.indicator_apply, mem_image, Subtype.exists]
      refine if_congr ⟨fun ⟨q', hdom, hq', h_eq⟩ ↦
          (show (⟨q', hdom⟩ : CyclicDomain n) = q from Subtype.ext h_eq) ▸ hq',
        fun hq ↦ ⟨q.1, q.2, hq, rfl⟩⟩ rfl rfl
    rw [hpre, setIntegral_indicator (hG_m t.1 t.2.1 t.2.2)]
    change ∫ _ in cyclicRecurrentSet n hn B α ∩ G t.1 t.2.1 t.2.2,
      (1 : ℝ) ∂(cyclicPhaseMeasure n) = _
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, inter_comm]
  have h_int_diff : |∫ q in cyclicRecurrentSet n hn B α, φ q.1.1 q.1.2 ∂(cyclicPhaseMeasure n) -
      ∫ q in cyclicRecurrentSet n hn B α, ψ q.1 ∂(cyclicPhaseMeasure n)| ≤ ε / 4 := by
    rw [← integral_sub hφ_int_dom hψ_dom_int]
    have : IsFiniteMeasure ((cyclicPhaseMeasure n).restrict (cyclicRecurrentSet n hn B α)) :=
      ⟨by rw [Measure.restrict_apply_univ,
            cyclicPhaseMeasure_cyclicRecurrentSet hn B hB hB_ne hα0 hα]
          exact ENNReal.one_lt_top⟩
    have hle := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := (cyclicPhaseMeasure n).restrict (cyclicRecurrentSet n hn B α))
      (f := fun q : CyclicDomain n ↦ φ q.1.1 q.1.2 - ψ q.1) (C := ε / 4)
      (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact (hψ_close q).le)
    rw [Real.norm_eq_abs, Measure.real_def, Measure.restrict_apply_univ,
      cyclicPhaseMeasure_cyclicRecurrentSet hn B hB hB_ne hα0 hα, ENNReal.toReal_one,
      mul_one] at hle
    exact hle
  have h_term (t : Sq × Fin m × Fin m) :
      Tendsto (fun T : ℝ ↦ φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
          ((1 / T) * ∫ s in (0 : ℝ)..T,
            (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1
              (cyclicBarrierFlow n hn B α s p.1)))
        atTop (𝓝 (φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
          (cyclicPhaseMeasure n (G t.1 t.2.1 t.2.2 ∩ cyclicRecurrentSet n hn B α)).toReal)) :=
    (cyclicUniformDistribution_jordanMeasurable n hn B hB hB_ne hα0 hα p (G t.1 t.2.1 t.2.2)
      (hG_m t.1 t.2.1 t.2.2) (hG_bd t.1 t.2.1 t.2.2)).const_mul _
  have h_sum_lim : Tendsto (fun T : ℝ ↦ (1 / T) * ∫ s in (0 : ℝ)..T,
        ψ (cyclicBarrierFlow n hn B α s p.1))
      atTop (𝓝 (∫ q in cyclicRecurrentSet n hn B α, ψ q.1 ∂(cyclicPhaseMeasure n))) := by
    rw [h_int_ψ]
    have h_ev : ∀ᶠ T : ℝ in atTop,
        (1 / T) * ∫ s in (0 : ℝ)..T, ψ (cyclicBarrierFlow n hn B α s p.1) =
        ∑ t ∈ (Finset.univ : Finset (Sq × Fin m × Fin m)),
          φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
            ((1 / T) * ∫ s in (0 : ℝ)..T,
              (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1
                (cyclicBarrierFlow n hn B α s p.1)) :=
      Eventually.of_forall fun T ↦ by
        dsimp only [ψ]
        have hint_t (t : Sq × Fin m × Fin m) :
            IntervalIntegrable (fun s ↦ φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
              (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : cyclicPhaseSpace n → ℝ)
                (cyclicBarrierFlow n hn B α s p.1)) volume 0 T := by
          have hm_t := hme.measurableSet_image.mpr (hG_m t.1 t.2.1 t.2.2)
          refine (intervalIntegrable_const
            (c := |φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m)|)).mono_fun'
            ((measurable_const.mul ((measurable_const.indicator hm_t).comp
              (measurable_cyclicBarrierFlow n hn B hB α p.1))).aestronglyMeasurable)
            (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, Set.indicator_apply]
          split_ifs <;> simp [abs_nonneg]
        have hsum_int_t : ∀ s : Finset (Sq × Fin m × Fin m),
            IntervalIntegrable (fun u ↦ ∑ t ∈ s, φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
              (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : cyclicPhaseSpace n → ℝ)
                (cyclicBarrierFlow n hn B α u p.1)) volume 0 T := fun s ↦ by
          induction s using Finset.induction with
          | empty => simp
          | @insert b s' hb ih' => simp_rw [Finset.sum_insert hb]; exact (hint_t b).add ih'
        have hsum_int : ∫ s in (0 : ℝ)..T,
              ∑ t : Sq × Fin m × Fin m,
                φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
                  (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : cyclicPhaseSpace n → ℝ)
                    (cyclicBarrierFlow n hn B α s p.1) =
            ∑ t : Sq × Fin m × Fin m,
              ∫ s in (0 : ℝ)..T, φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
                (Subtype.val '' G t.1 t.2.1 t.2.2).indicator (1 : cyclicPhaseSpace n → ℝ)
                  (cyclicBarrierFlow n hn B α s p.1) := by
          refine Finset.induction_on (Finset.univ : Finset (Sq × Fin m × Fin m))
            (by simp) (fun a s ha ih ↦ ?_)
          simp_rw [Finset.sum_insert ha]
          rw [intervalIntegral.integral_add (hint_t a) (hsum_int_t s), ih]
        rw [hsum_int, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, mul_left_comm]
    have h_sum_t : Tendsto (fun T : ℝ ↦ ∑ t ∈ (Finset.univ : Finset (Sq × Fin m × Fin m)),
        φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
          ((1 / T) * ∫ s in (0 : ℝ)..T,
            (Subtype.val '' G t.1 t.2.1 t.2.2).indicator 1
              (cyclicBarrierFlow n hn B α s p.1)))
        atTop (𝓝 (∑ t ∈ (Finset.univ : Finset (Sq × Fin m × Fin m)),
          φ t.1 ((t.2.1 : ℝ) / m, (t.2.2 : ℝ) / m) *
            (cyclicPhaseMeasure n (G t.1 t.2.1 t.2.2 ∩ cyclicRecurrentSet n hn B α)).toReal)) := by
      refine Finset.induction_on (Finset.univ : Finset (Sq × Fin m × Fin m))
        (by simp) fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (h_term a).add ih
    exact h_sum_t.congr' (h_ev.mono fun _ h ↦ h.symm)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h_sum_lim (ε / 4) (by linarith))
  refine eventually_atTop.mpr ⟨max T₁ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT)
  have hT1 := hT₁ T ((le_max_left _ _).trans hT)
  rw [Real.dist_eq] at hT1 ⊢
  let Iφ := (1 / T) * ∫ t in (0 : ℝ)..T,
      φ (cyclicBarrierFlow n hn B α t p.1).1 (cyclicBarrierFlow n hn B α t p.1).2
  let Iψ := (1 / T) * ∫ s in (0 : ℝ)..T, ψ (cyclicBarrierFlow n hn B α s p.1)
  let Jφ := ∫ q in cyclicRecurrentSet n hn B α, φ q.1.1 q.1.2 ∂(cyclicPhaseMeasure n)
  let Jψ := ∫ q in cyclicRecurrentSet n hn B α, ψ q.1 ∂(cyclicPhaseMeasure n)
  have h_time_diff : |Iφ - Iψ| ≤ ε / 4 := by
    have hφ_flow_int : IntervalIntegrable (fun s ↦ φ (cyclicBarrierFlow n hn B α s p.1).1
        (cyclicBarrierFlow n hn B α s p.1).2) volume 0 T :=
      (intervalIntegrable_const (c := Mφ)).mono_fun'
        (hφ_meas.comp (measurable_cyclicBarrierFlow n hn B hB α p.1)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
          rw [uIoc_of_le hT_pos.le] at hs
          have hmem := mem_cyclicDomain_iff.mp
            (cyclicBarrierFlow_mem_cyclicDomain n hn B α hs.1.le p.2)
          dsimp only; rw [Real.norm_eq_abs]
          exact hMφ _ _ ⟨⟨hmem.1, hmem.2.1.le⟩, ⟨hmem.2.2.1, hmem.2.2.2.le⟩⟩)
    have hψ_flow_int : IntervalIntegrable (fun s ↦
        ψ (cyclicBarrierFlow n hn B α s p.1)) volume 0 T := by
      have hm_ψ : Measurable ψ := Finset.measurable_sum _ fun t _ ↦
        measurable_const.mul
          (measurable_const.indicator (hme.measurableSet_image.mpr (hG_m t.1 t.2.1 t.2.2)))
      exact (intervalIntegrable_const (c := Mφ + ε / 4)).mono_fun'
        (hm_ψ.comp (measurable_cyclicBarrierFlow n hn B hB α p.1)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
          rw [uIoc_of_le hT_pos.le] at hs
          let q : CyclicDomain n := ⟨cyclicBarrierFlow n hn B α s p.1,
            cyclicBarrierFlow_mem_cyclicDomain n hn B α hs.1.le p.2⟩
          have hmem := mem_cyclicDomain_iff.mp q.2
          have h1 := hMφ q.1.1 q.1.2 ⟨⟨hmem.1, hmem.2.1.le⟩, ⟨hmem.2.2.1, hmem.2.2.2.le⟩⟩
          have h2 := hψ_close q
          have h3 : |ψ (cyclicBarrierFlow n hn B α s p.1)| ≤
              |φ q.1.1 q.1.2| + |φ q.1.1 q.1.2 - ψ q.1| := calc
            |ψ (cyclicBarrierFlow n hn B α s p.1)|
                = |φ q.1.1 q.1.2 - (φ q.1.1 q.1.2 - ψ q.1)| :=
                  congrArg abs (by change ψ q.1 = _; ring)
            _ ≤ |φ q.1.1 q.1.2| + |φ q.1.1 q.1.2 - ψ q.1| := abs_sub _ _
          dsimp only; rw [Real.norm_eq_abs]; linarith)
    dsimp only [Iφ, Iψ]
    rw [← mul_sub (1 / T), ← intervalIntegral.integral_sub hφ_flow_int hψ_flow_int, abs_mul,
      abs_of_pos (one_div_pos.mpr hT_pos)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ φ (cyclicBarrierFlow n hn B α s p.1).1
        (cyclicBarrierFlow n hn B α s p.1).2 - ψ (cyclicBarrierFlow n hn B α s p.1))
      (a := 0) (b := T) (C := ε / 4) fun s hs ↦ by
        rw [uIoc_of_le hT_pos.le] at hs
        let q : CyclicDomain n := ⟨cyclicBarrierFlow n hn B α s p.1,
          cyclicBarrierFlow_mem_cyclicDomain n hn B α hs.1.le p.2⟩
        rw [Real.norm_eq_abs]; exact (hψ_close q).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT_pos] at hle
    calc (1 / T) * |∫ s in (0 : ℝ)..T, (φ (cyclicBarrierFlow n hn B α s p.1).1
            (cyclicBarrierFlow n hn B α s p.1).2 - ψ (cyclicBarrierFlow n hn B α s p.1))|
        ≤ (1 / T) * (ε / 4 * T) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 4 := by field_simp [hT_pos.ne']
  change |Iφ - Jφ| < ε
  have hT1' : |Iψ - Jψ| < ε / 4 := hT1
  have h_id' : |Jψ - Jφ| ≤ ε / 4 := by rw [abs_sub_comm]; exact h_int_diff
  linarith [abs_sub_le Iφ Iψ Jφ, abs_sub_le Iψ Jψ Jφ]

/-- **Section 3 Cyclic `(n - 1)`-Barrier `n`-Square Torus Theorem** (`paper-ids-bcy.tex:1193–1202`):
for the `n`-square horizontal street torus (`1 ≤ n`) with `n - 1` identical one-sided barriers `B`
on the vertical edges outside square `0` and positive irrational slope `α`:
1. `cyclicRecurrentSet n hn B α` has area `1`, `cyclicTransientSet n hn B α` has area `n - 1` and
   decomposes a.e. into `n - 1` pairwise disjoint sheet-shifted parts of area `1` each, and both
   are finite unions of slope-`α` polygons;
2. `cyclicRecurrentSet n hn B α` is forward-invariant a.e., every trajectory enters and remains in
   `cyclicRecurrentSet n hn B α` in finite time, and every trajectory is uniformly distributed over
   `cyclicRecurrentSet n hn B α` for both Jordan-measurable sets and continuous observables. -/
theorem cyclicBarrier_thm (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (cyclicPhaseMeasure n (cyclicRecurrentSet n hn B α) = 1 ∧
     cyclicPhaseMeasure n (cyclicTransientSet n hn B α) = (n - 1 : ℕ) ∧
     (⋃ j ∈ Finset.Ico 1 n, cyclicTransientPart n hn B α j) =ᵐ[cyclicPhaseMeasure n]
       cyclicTransientSet n hn B α ∧
     (∀ j ∈ Finset.Ico 1 n, cyclicPhaseMeasure n (cyclicTransientPart n hn B α j) = 1) ∧
     IsCyclicSlopePolygonUnion n α (cyclicRecurrentSet n hn B α) ∧
     IsCyclicSlopePolygonUnion n α (cyclicTransientSet n hn B α)) ∧
    ((∀ᵐ p : CyclicDomain n ∂(cyclicPhaseMeasure n),
        p ∈ cyclicRecurrentSet n hn B α →
          ∀ t : ℝ, ∀ ht : 0 ≤ t,
            cyclicBarrierFlowDom n hn B α t ht p ∈ cyclicRecurrentSet n hn B α) ∧
     (∀ p : CyclicDomain n, ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∀ t ≥ t₁, ∀ ht : 0 ≤ t,
        cyclicBarrierFlowDom n hn B α t ht p ∈ cyclicRecurrentSet n hn B α) ∧
     (∀ (p : CyclicDomain n) (S : Set (CyclicDomain n)), MeasurableSet S →
        (∀ c : (nSquareTorusRegion n).squares,
          (volume : Measure (ℝ × ℝ)) (frontier { q : ℝ × ℝ | (c, q) ∈ Subtype.val '' S }) = 0) →
        Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
            (Subtype.val '' S).indicator 1 (cyclicBarrierFlow n hn B α t p.1))
          atTop
          (𝓝 ((cyclicPhaseMeasure n (S ∩ cyclicRecurrentSet n hn B α)).toReal))) ∧
     (∀ (p : CyclicDomain n) (φ : (nSquareTorusRegion n).squares → C(ℝ × ℝ, ℝ)),
        Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
            φ (cyclicBarrierFlow n hn B α t p.1).1 (cyclicBarrierFlow n hn B α t p.1).2)
          atTop
          (𝓝 (∫ q in cyclicRecurrentSet n hn B α, φ q.1.1 q.1.2 ∂(cyclicPhaseMeasure n))))) :=
  ⟨⟨cyclicPhaseMeasure_cyclicRecurrentSet hn B hB hB_ne hα0 hα,
    cyclicPhaseMeasure_cyclicTransientSet hn B hB hB_ne hα0 hα,
    cyclicTransientParts_ae_eq_cyclicTransientSet hn B hB hB_ne hα0 hα,
    fun j _ ↦ cyclicPhaseMeasure_cyclicTransientPart hn B hB hB_ne hα0 hα j,
    cyclicRecurrentSet_isCyclicSlopePolygonUnion n hn B hB hB_ne hα0 hα,
    cyclicTransientSet_isCyclicSlopePolygonUnion n hn B hB hB_ne hα0 hα⟩,
   ⟨cyclicRecurrentSet_mapsTo_ae n hn B hB hB_ne hα0 hα,
    cyclicBarrierFlow_eventual_mem_cyclicRecurrentSet n hn B hB hB_ne hα0 hα,
    cyclicUniformDistribution_jordanMeasurable n hn B hB hB_ne hα0 hα,
    cyclicUniformDistribution_continuous n hn B hB hB_ne hα0 hα⟩⟩

end CyclicUniformDistribution

end Papers.arxiv_2404_00078
