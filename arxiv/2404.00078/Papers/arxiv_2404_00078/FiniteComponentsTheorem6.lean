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

public import Papers.arxiv_2404_00078.FiniteComponentsLift

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 6.3 and Theorem 6: Finite Zig-Zag Construction of Open-Containing Components

Building on `FiniteComponentsLift` (`IsMultOne`, `liftPsi`, `liftPhi`, `compSeq`, `collYSet`),
this module formalizes Lemma 6.3 (`lem63_assertionB`, `lem63_assertionA`, `lem63_good`,
`exists_compSeq_null`) and Theorem 6 (`thm6`, eqs. `(6.8)`–`(6.10)`) of Section 6 of
`arXiv:2404.00078` (*Irreversible and dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang):

- **Disjointness along `infSkyscraper` (`lem63_assertionB`, `lem63_assertionA`, `lem63_good`,
  `exists_compSeq_null`)**: pairwise disjointness of `liftPsi P α (compSeq P α I₀ j)` on a
  full-measure invariant `y`-trace and pigeonhole termination at some `1 ≤ j* ≤ |Sq|`.
- **Theorem 6 (`thm6`, eq. `(6.10)`)**: any component of `P.recurrentSet α` containing a nonempty
  open set `G` contains an invariant exact finite slope-`α` polygon union `C` built in `j* ≤ |Sq|`
  zig-zag stages of area `j*`, positively intersecting `G`, with `interior C ⊆ P.recurrentSet α`
  and `C ≤ᵐ[P.phaseMeasure] R₀` for every forward-invariant set `R₀ ⊇ G`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section Lemma63

private lemma goodY_iterate_iff {α : ℝ} {GoodY : Set ℝ}
    (hfwd : MapsTo (circleRot α) GoodY GoodY) (hbwd : MapsTo (circleRotInv α) GoodY GoodY) :
    ∀ k : ℕ, ∀ {y : ℝ}, y ∈ Ico 0 1 → ((circleRot α)^[k] y ∈ GoodY ↔ y ∈ GoodY)
  | 0, _, _ => Iff.rfl
  | k + 1, y, hy => by
    rw [Function.iterate_succ_apply']
    refine ⟨fun hk1 ↦ (goodY_iterate_iff hfwd hbwd k hy).mp <|
      circleRotInv_circleRot α (circleRot_iterate_mem_Ico α k hy) ▸ hbwd hk1,
      fun hyG ↦ hfwd ((goodY_iterate_iff hfwd hbwd k hy).mpr hyG)⟩

private lemma exists_invariant_goodY {α : ℝ} {N : Set ℝ} (hN : volume N = 0) :
    ∃ GoodY : Set ℝ, MeasurableSet GoodY ∧ GoodY ⊆ Ico 0 1 ∧ volume (Ico 0 1 \ GoodY) = 0 ∧
      MapsTo (circleRot α) GoodY GoodY ∧ MapsTo (circleRotInv α) GoodY GoodY ∧
      Disjoint GoodY N := by
  obtain ⟨M, hNM, hMm, hM0⟩ := exists_measurable_superset_of_null hN
  let BadY : Set ℝ := (⋃ k : ℕ, (circleRot α)^[k] ⁻¹' M ∩ Ico 0 1) ∪
    (⋃ k : ℕ, (circleRotInv α)^[k] ⁻¹' M ∩ Ico 0 1)
  have hm_rotInv : Measurable (circleRotInv α) := by
    rw [show circleRotInv α = fun y ↦ Int.fract (y - α) from funext fun y ↦ circleRotInv_def α y]
    exact measurable_fract.comp (measurable_id.sub_const α)
  have hpre_null {f : ℝ → ℝ} (hfm : Measurable f) (hmp : MeasurePreserving f
      (volume.restrict (Ico 0 1)) (volume.restrict (Ico 0 1))) :
      volume (f ⁻¹' M ∩ Ico 0 1) = 0 := by
    rw [← Measure.restrict_apply (hMm.preimage hfm), hmp.measure_preimage hMm.nullMeasurableSet,
      Measure.restrict_apply hMm]
    exact measure_mono_null inter_subset_left hM0
  refine ⟨Ico 0 1 \ BadY, measurableSet_Ico.diff
      ((MeasurableSet.iUnion fun k ↦ (hMm.preimage ((measurable_circleRot α).iterate k)).inter
          measurableSet_Ico).union
        (MeasurableSet.iUnion fun k ↦ (hMm.preimage (hm_rotInv.iterate k)).inter
          measurableSet_Ico)),
    sdiff_subset,
    measure_mono_null (fun _ ⟨hyI, hnot⟩ ↦ by_contra fun h ↦ hnot ⟨hyI, h⟩) <|
      measure_union_null
        (measure_iUnion_null fun k ↦ hpre_null ((measurable_circleRot α).iterate k)
          ((measurePreserving_circleRot α).iterate k))
        (measure_iUnion_null fun k ↦ hpre_null (hm_rotInv.iterate k)
          ((measurePreserving_circleRotInv α).iterate k)),
    fun y hy ↦ ⟨circleRot_mem_Ico α y, fun hr ↦ hy.2 <| by
      simp only [BadY, mem_union, mem_iUnion, mem_inter_iff, mem_preimage] at hr ⊢
      rcases hr with ⟨k, hk, _⟩ | ⟨_ | m, hm, _⟩
      · exact Or.inl ⟨k + 1, by rwa [Function.iterate_succ_apply], hy.1⟩
      · exact Or.inl ⟨1, by rwa [Function.iterate_one], hy.1⟩
      · rw [Function.iterate_succ_apply, circleRotInv_circleRot α hy.1] at hm
        exact Or.inr ⟨m, hm, hy.1⟩⟩,
    fun y hy ↦ ⟨circleRotInv_mem_Ico α y, fun hr ↦ hy.2 <| by
      simp only [BadY, mem_union, mem_iUnion, mem_inter_iff, mem_preimage] at hr ⊢
      rcases hr with ⟨_ | m, hm, _⟩ | ⟨k, hk, _⟩
      · exact Or.inr ⟨1, by rwa [Function.iterate_one], hy.1⟩
      · rw [Function.iterate_succ_apply, circleRot_circleRotInv α hy.1] at hm
        exact Or.inl ⟨m, hm, hy.1⟩
      · exact Or.inr ⟨k + 1, by rwa [Function.iterate_succ_apply], hy.1⟩⟩,
    disjoint_left.mpr fun y hy hyN ↦ hy.2 (Or.inl (mem_iUnion.mpr ⟨0, hNM hyN, hy.1⟩))⟩

private lemma iterate_injOn_of_mapsTo {X : Type*} {f : X → X} {S : Set X}
    (hmaps : MapsTo f S S) (hinj : Set.InjOn f S) :
    ∀ k : ℕ, ∀ {x₁ x₂ : X}, x₁ ∈ S → x₂ ∈ S → f^[k] x₁ = f^[k] x₂ → x₁ = x₂
  | 0, _, _, _, _, heq => heq
  | k + 1, x₁, x₂, hx₁, hx₂, heq => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at heq
    exact hinj hx₁ hx₂ (iterate_injOn_of_mapsTo hmaps hinj k (hmaps hx₁) (hmaps hx₂) heq)

private structure GoodCtx {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (I₀ : Set (Sq × ℝ)) (GoodY : Set ℝ) : Prop where
  hα0 : 0 < α
  hα : Irrational α
  hne : P.openBarrierSet.Nonempty
  mult : IsMultOne I₀
  fib : HasFiniteIntervalUnionFibers P I₀
  fwd : MapsTo (circleRot α) GoodY GoodY
  bwd : MapsTo (circleRotInv α) GoodY GoodY
  coll : Disjoint GoodY (collYSet P α)
  sky : Disjoint GoodY (yCoord (I₀ \ infSkyscraper P α))

private lemma GoodCtx.mapsTo_good {Sq : Type*} [Finite Sq] {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} {GoodY : Set ℝ} (ctx : GoodCtx P α I₀ GoodY) :
    MapsTo (P.dissipativeEdgeMap α) (infSkyscraper P α ∩ (univ ×ˢ GoodY))
      (infSkyscraper P α ∩ (univ ×ˢ GoodY)) := fun _ ⟨hq_sky, _, hqG⟩ ↦
  ⟨mapsTo_dissipativeEdgeMap_infSkyscraper P ctx.hα0 ctx.hα ctx.hne hq_sky, trivial,
    by rw [dissipativeEdgeMap_snd_eq]; exact ctx.fwd hqG⟩

private lemma GoodCtx.iterate_mem_sky {Sq : Type*} [Finite Sq] {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} {GoodY : Set ℝ} (ctx : GoodCtx P α I₀ GoodY)
    {q : Sq × ℝ} (hq : q ∈ I₀) (hqG : q.2 ∈ GoodY) (m : ℕ) :
    (P.dissipativeEdgeMap α)^[m] q ∈ infSkyscraper P α ∩ (univ ×ˢ GoodY) :=
  ctx.mapsTo_good.iterate m ⟨by_contra fun hnot ↦
    disjoint_left.mp ctx.sky hqG (mem_yCoord_iff.mpr ⟨q.1, ⟨hq, hnot⟩⟩), trivial, hqG⟩

private lemma GoodCtx.iterate_y0_eq {Sq : Type*} [Finite Sq] {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} {GoodY : Set ℝ} (ctx : GoodCtx P α I₀ GoodY)
    {q₁ q₂ : Sq × ℝ} (hq₁ : q₁ ∈ I₀) (hq₂ : q₂ ∈ I₀)
    (hq₁G : q₁.2 ∈ GoodY) (hq₂G : q₂.2 ∈ GoodY) (m n k : ℕ)
    (heq : (P.dissipativeEdgeMap α)^[k] ((P.dissipativeEdgeMap α)^[m] q₁) =
      (P.dissipativeEdgeMap α)^[k] ((P.dissipativeEdgeMap α)^[n] q₂)) :
    (P.dissipativeEdgeMap α)^[m] q₁ = (P.dissipativeEdgeMap α)^[n] q₂ :=
  iterate_injOn_of_mapsTo ctx.mapsTo_good
    (injOn_dissipativeEdgeMap_infSkyscraper_inter P ctx.hα0 ctx.hα ctx.hne ctx.fwd ctx.coll) k
    (ctx.iterate_mem_sky hq₁ hq₁G m) (ctx.iterate_mem_sky hq₂ hq₂G n) heq

private lemma chain_prefix_sum_eq {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {y : ℕ → Sq × ℝ} {h : ℕ → ℕ} {ℓ : ℕ}
    (hy_step : ∀ j < ℓ, y (j + 1) = (P.dissipativeEdgeMap α)^[h j] (y j)) :
    ∀ k ≤ ℓ, y k = (P.dissipativeEdgeMap α)^[∑ j ∈ Finset.range k, h j] (y 0)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Finset.sum_range_succ, Nat.add_comm _ (h k), Function.iterate_add_apply,
      ← chain_prefix_sum_eq hy_step k (by omega), hy_step k hk]

private lemma chain_step_index_of_lt {h : ℕ → ℕ} :
    ∀ ℓ : ℕ, (∀ j ≤ ℓ, 1 ≤ h j) → ∀ m : ℕ, 1 ≤ m →
      m < ∑ j ∈ Finset.range (ℓ + 1), h j → ∃ j ≤ ℓ, ∃ t : ℕ,
        1 ≤ t ∧ t ≤ h j ∧ ¬ (j = ℓ ∧ t = h ℓ) ∧ m = (∑ i ∈ Finset.range j, h i) + t
  | 0, _, m, hm1, hm_lt =>
    ⟨0, le_rfl, m, hm1, by simpa using hm_lt.le, by simpa using hm_lt.ne, by simp⟩
  | k + 1, hh, m, hm1, hm_lt => by
    rw [Finset.sum_range_succ] at hm_lt
    rcases lt_trichotomy m (∑ j ∈ Finset.range (k + 1), h j) with hlt | heq | hgt
    · obtain ⟨j, hj, t, ht1, hth, _, hmeq⟩ :=
        chain_step_index_of_lt k (fun j hj ↦ hh j (by omega)) m hm1 hlt
      exact ⟨j, by omega, t, ht1, hth, fun ⟨hjk, _⟩ ↦ by omega, hmeq⟩
    · exact ⟨k, by omega, h k, hh k (by omega), le_rfl, fun ⟨hjk, _⟩ ↦ by omega,
        by rw [heq, Finset.sum_range_succ]⟩
    · refine ⟨k + 1, le_rfl, m - ∑ j ∈ Finset.range (k + 1), h j, by omega, by omega,
        fun ⟨_, ht⟩ ↦ by omega, by omega⟩

private structure CompChain {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (I₀ : Set (Sq × ℝ))
    (ℓ : ℕ) (r : Sq × ℝ) where
  y : ℕ → Sq × ℝ
  h : ℕ → ℕ
  mem : ∀ j ≤ ℓ, y j ∈ compSeq P α I₀ j
  pos : ∀ j ≤ ℓ, 1 ≤ h j
  fr : ∀ j < ℓ, h j = firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ j)) (y j).2
  top : h ℓ ≤ firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ ℓ)) (y ℓ).2
  step : ∀ j < ℓ, y (j + 1) = (P.dissipativeEdgeMap α)^[h j] (y j)
  end_eq : r = (P.dissipativeEdgeMap α)^[h ℓ] (y ℓ)

private def CompChain.Avoids {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {I₀ : Set (Sq × ℝ)}
    {ℓ : ℕ} {r : Sq × ℝ} (c : CompChain P α I₀ ℓ r) : Prop :=
  ∀ j ≤ ℓ, ∀ t : ℕ, 1 ≤ t → t ≤ c.h j → ¬ (j = ℓ ∧ t = c.h ℓ) →
    (P.dissipativeEdgeMap α)^[t] (c.y j) ∉ I₀

private def CompChain.total {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {I₀ : Set (Sq × ℝ)}
    {ℓ : ℕ} {r : Sq × ℝ} (c : CompChain P α I₀ ℓ r) : ℕ :=
  ∑ j ∈ Finset.range (ℓ + 1), c.h j

private lemma CompChain.end_eq_total {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} {ℓ : ℕ} {r : Sq × ℝ}
    (c : CompChain P α I₀ ℓ r) : r = (P.dissipativeEdgeMap α)^[c.total] (c.y 0) := by
  rw [CompChain.total, Finset.sum_range_succ, Nat.add_comm _ (c.h ℓ),
    Function.iterate_add_apply, ← chain_prefix_sum_eq c.step ℓ le_rfl, ← c.end_eq]

private lemma CompChain.y0_mem {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {I₀ : Set (Sq × ℝ)}
    {ℓ : ℕ} {r : Sq × ℝ} (c : CompChain P α I₀ ℓ r) : c.y 0 ∈ I₀ := by
  have h := c.mem 0 (Nat.zero_le _); rwa [compSeq_zero] at h

private lemma CompChain.y0_goodY {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} (hI₀ : I₀ ⊆ univ ×ˢ Ico 0 1) {GoodY : Set ℝ}
    (hfwd : MapsTo (circleRot α) GoodY GoodY) (hbwd : MapsTo (circleRotInv α) GoodY GoodY)
    {ℓ : ℕ} {r : Sq × ℝ} (hrG : r.2 ∈ GoodY) (c : CompChain P α I₀ ℓ r) : (c.y 0).2 ∈ GoodY :=
  (goodY_iterate_iff hfwd hbwd c.total (hI₀ c.y0_mem).2).mp
    (by rw [← dissipativeEdgeMap_iterate_snd_eq, ← c.end_eq_total]; exact hrG)

private lemma CompChain.total_pos {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} {ℓ : ℕ} {r : Sq × ℝ}
    (c : CompChain P α I₀ ℓ r) : 1 ≤ c.total :=
  (c.pos 0 (Nat.zero_le _)).trans
    (by rw [CompChain.total, Finset.sum_range_succ']; exact Nat.le_add_left _ _)

private lemma compChain_total_lt_absurd {Sq : Type*} [Finite Sq] {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} {GoodY : Set ℝ} (ctx : GoodCtx P α I₀ GoodY)
    {r : Sq × ℝ} (hrG : r.2 ∈ GoodY) {ℓ₁ ℓ₂ : ℕ} (c₁ : CompChain P α I₀ ℓ₁ r)
    (c₂ : CompChain P α I₀ ℓ₂ r) (ha₂ : c₂.Avoids) (hlt : c₁.total < c₂.total) : False := by
  have hy_eq := ctx.iterate_y0_eq c₁.y0_mem c₂.y0_mem
    (c₁.y0_goodY ctx.fib.subset_Ico ctx.fwd ctx.bwd hrG)
    (c₂.y0_goodY ctx.fib.subset_Ico ctx.fwd ctx.bwd hrG) 0 (c₂.total - c₁.total) c₁.total (by
      rw [Function.iterate_zero_apply, ← Function.iterate_add_apply,
        Nat.add_sub_cancel' hlt.le, ← c₁.end_eq_total, ← c₂.end_eq_total])
  obtain ⟨j, hj, t, ht1, hth, hnot, hmeq⟩ := chain_step_index_of_lt ℓ₂ c₂.pos
    (c₂.total - c₁.total) (by omega) (by have := c₁.total_pos; rw [← CompChain.total]; omega)
  rw [Function.iterate_zero_apply, hmeq, Nat.add_comm _ t, Function.iterate_add_apply,
    ← chain_prefix_sum_eq c₂.step j hj] at hy_eq
  exact ha₂ j hj t ht1 hth hnot (hy_eq ▸ c₁.y0_mem)

private lemma compChain_len_lt_absurd {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} {ℓ₁ ℓ₂ : ℕ} {r : Sq × ℝ}
    (c₁ : CompChain P α I₀ ℓ₁ r) (c₂ : CompChain P α I₀ ℓ₂ r) (hlt : ℓ₁ < ℓ₂)
    (hagree_y : c₁.y ℓ₁ = c₂.y ℓ₁) (hsum_eq : c₁.total = c₂.total)
    (hpref : ∑ j ∈ Finset.range ℓ₁, c₁.h j = ∑ j ∈ Finset.range ℓ₁, c₂.h j) : False := by
  have hsplit := (Finset.sum_range_add_sum_Ico c₂.h (by omega : ℓ₁ ≤ ℓ₂ + 1)).symm
  have hsum_ico : c₁.h ℓ₁ = ∑ j ∈ Finset.Ico ℓ₁ (ℓ₂ + 1), c₂.h j := Nat.add_left_cancel <| calc
    (∑ j ∈ Finset.range ℓ₁, c₂.h j) + c₁.h ℓ₁ = c₁.total := by
      rw [← hpref, ← Finset.sum_range_succ]; rfl
    _ = c₂.total := hsum_eq
    _ = (∑ j ∈ Finset.range ℓ₁, c₂.h j) + ∑ j ∈ Finset.Ico ℓ₁ (ℓ₂ + 1), c₂.h j := hsplit
  have hsub : c₂.h ℓ₁ < c₁.h ℓ₁ := by
    rw [hsum_ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : ℓ₁ < ℓ₂ + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : ℓ₁ + 1 < ℓ₂ + 1)]
    have := c₂.pos (ℓ₁ + 1) (by omega); omega
  exact not_mem_of_lt_firstReturnTime (c₂.pos ℓ₁ hlt.le) (hsub.trans_le c₁.top) <| by
    rw [← dissipativeEdgeMap_iterate_snd_eq, hagree_y, ← c₂.step ℓ₁ hlt]
    exact yCoord_compSeq_succ_subset P α I₀ ℓ₁ (mem_yCoord_iff.mpr ⟨_, c₂.mem (ℓ₁ + 1) hlt⟩)

private lemma compChain_eq_of_end_eq {Sq : Type*} [Finite Sq] {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} {GoodY : Set ℝ} (ctx : GoodCtx P α I₀ GoodY)
    {r : Sq × ℝ} (hrG : r.2 ∈ GoodY) {ℓ₁ ℓ₂ : ℕ}
    (c₁ : CompChain P α I₀ ℓ₁ r) (ha₁ : c₁.Avoids) (c₂ : CompChain P α I₀ ℓ₂ r) (ha₂ : c₂.Avoids) :
    ℓ₁ = ℓ₂ ∧ (∀ j ≤ ℓ₁, c₁.y j = c₂.y j ∧ c₁.h j = c₂.h j) := by
  have hM_eq : c₁.total = c₂.total := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
    (compChain_total_lt_absurd ctx hrG c₁ c₂ ha₂) (compChain_total_lt_absurd ctx hrG c₂ c₁ ha₁)
  have hy0 : c₁.y 0 = c₂.y 0 := ctx.iterate_y0_eq c₁.y0_mem c₂.y0_mem
    (c₁.y0_goodY ctx.fib.subset_Ico ctx.fwd ctx.bwd hrG)
    (c₂.y0_goodY ctx.fib.subset_Ico ctx.fwd ctx.bwd hrG) 0 0 c₁.total (by
      simp only [Function.iterate_zero_apply]; rw [← c₁.end_eq_total, hM_eq, ← c₂.end_eq_total])
  have hy : ∀ j ≤ min ℓ₁ ℓ₂, c₁.y j = c₂.y j := fun j hj ↦ by
    induction j with
    | zero => exact hy0
    | succ k ih =>
      have hk := ih (by omega); have hkl : k < min ℓ₁ ℓ₂ := by omega
      rw [c₁.step k (hkl.trans_le (min_le_left _ _)), c₂.step k (hkl.trans_le (min_le_right _ _)),
        hk, c₁.fr k (hkl.trans_le (min_le_left _ _)), c₂.fr k (hkl.trans_le (min_le_right _ _)), hk]
  have hh (j : ℕ) (hj : j < min ℓ₁ ℓ₂) : c₁.h j = c₂.h j := by
    rw [c₁.fr j (hj.trans_le (min_le_left _ _)), c₂.fr j (hj.trans_le (min_le_right _ _)),
      hy j hj.le]
  have hpref (m : ℕ) (hm : m ≤ min ℓ₁ ℓ₂) := Finset.sum_congr (s₁ := Finset.range m) rfl
    fun j hj ↦ hh j ((Finset.mem_range.mp hj).trans_le hm)
  have hℓ_eq : ℓ₁ = ℓ₂ := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
    (fun h ↦ compChain_len_lt_absurd c₁ c₂ h (hy ℓ₁ (le_min le_rfl h.le)) hM_eq
      (hpref ℓ₁ (le_min le_rfl h.le)))
    (fun h ↦ compChain_len_lt_absurd c₂ c₁ h (hy ℓ₂ (le_min h.le le_rfl)).symm hM_eq.symm
      (hpref ℓ₂ (le_min h.le le_rfl)).symm)
  subst hℓ_eq; refine ⟨rfl, fun j hj ↦ ⟨hy j (le_min hj hj), ?_⟩⟩
  rcases lt_or_eq_of_le hj with hlt | rfl; · exact hh j (lt_min hlt hlt)
  have h1 := hpref j (le_min le_rfl le_rfl)
  exact Nat.add_left_cancel <| calc
    (∑ i ∈ Finset.range j, c₂.h i) + c₁.h j = c₁.total := by
      rw [← h1, ← Finset.sum_range_succ]; rfl
    _ = c₂.total := hM_eq
    _ = (∑ i ∈ Finset.range j, c₂.h i) + c₂.h j := Finset.sum_range_succ _ _

private lemma mem_liftPhi_of_mem_I₀_not_mem_compSeq {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) {I₀ : Set (Sq × ℝ)}
    (hI₀_mult : IsMultOne I₀) (hI₀_fib : HasFiniteIntervalUnionFibers P I₀) {m : ℕ}
    (hpos : ∀ j < m, 0 < volume (yCoord (compSeq P α I₀ j))) {q : Sq × ℝ}
    (hq : q ∈ I₀) (hnot : q.2 ∉ yCoord (compSeq P α I₀ m)) :
    ∃ κ < m, q ∈ liftPhi P α (compSeq P α I₀ κ) := by
  classical
  have hex : ∃ k : ℕ, q.2 ∉ yCoord (compSeq P α I₀ k) := ⟨m, hnot⟩
  have hk_spec := Nat.find_spec hex; have hk_le : Nat.find hex ≤ m := Nat.find_min' hex hnot
  have hne0 : Nat.find hex ≠ 0 := fun h0 ↦ hk_spec
    (by rw [h0, compSeq_zero]; exact mem_yCoord_iff.mpr ⟨q.1, hq⟩)
  obtain ⟨κ, hκ_eq⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hκ_lt : κ < m := by omega
  have hqκ : q.2 ∈ yCoord (compSeq P α I₀ κ) :=
    by_contra fun h ↦ by have := Nat.find_min' hex h; omega
  have hfib_κ := hasFiniteIntervalUnionFibers_compSeq P hα0 hα hI₀_fib κ fun j hj ↦
    hpos j (hj.trans hκ_lt)
  rw [← yCoord_liftPhi_eq P hα0 hα hfib_κ
    ((yCoord_isFiniteIntervalUnion P hfib_κ).volume_pos_iff_interior_nonempty.mp
      (hpos κ hκ_lt))] at hqκ
  obtain ⟨c_z, hz_phi⟩ := mem_yCoord_iff.mp hqκ
  have hz_eq : (c_z, q.2) = q := hI₀_mult.eq_of_snd_eq
    (by_contra fun hz_not ↦ hk_spec (mem_yCoord_iff.mpr
      ⟨c_z, by rw [hκ_eq, compSeq_succ]; exact ⟨hz_phi, hz_not⟩⟩)) hq rfl
  exact ⟨κ, hκ_lt, hz_eq ▸ hz_phi⟩

private lemma lem63_compChain_exists {Sq : Type*} (P : DissipativeSystem Sq) {α : ℝ}
    {I₀ : Set (Sq × ℝ)} (hI₀_sub : I₀ ⊆ univ ×ˢ Ico 0 1) (hI₀_mult : IsMultOne I₀) :
    ∀ ℓ : ℕ, ∀ {r : Sq × ℝ}, r ∈ liftPsi P α (compSeq P α I₀ ℓ) →
      Nonempty (CompChain P α I₀ ℓ r)
  | 0, _, hr => by
    rw [compSeq_zero] at hr; obtain ⟨y₀, hy₀, k, hk1, hkn, rfl⟩ := mem_liftPsi_iff.mp hr
    exact ⟨⟨fun _ ↦ y₀, fun _ ↦ k, fun j hj ↦ by rw [Nat.le_zero.mp hj, compSeq_zero]; exact hy₀,
      fun _ _ ↦ hk1, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
      by simpa only [compSeq_zero] using hkn,
      fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, rfl⟩⟩
  | i + 1, _, hr => by
    obtain ⟨y_top, hy_top, h_top, hh1, hh_le, rfl⟩ := mem_liftPsi_iff.mp hr
    rw [compSeq_succ] at hy_top
    obtain ⟨c_p⟩ := lem63_compChain_exists P hI₀_sub hI₀_mult i
      (liftPhi_subset_liftPsi P α _ hy_top.1)
    have hh_pi : c_p.h i =
        firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ i)) (c_p.y i).2 := by
      obtain ⟨z, hz, hnz1, hzeq⟩ := mem_liftPhi_iff.mp hy_top.1
      obtain ⟨heq_t, heq_p⟩ := liftPsi_rep_unique P (compSeq_subset_Ico P α hI₀_sub i)
        (hI₀_mult.compSeq P α hI₀_sub i) (c_p.mem i le_rfl) hz (c_p.pos i le_rfl) c_p.top hnz1
        le_rfl (by rw [← c_p.end_eq, hzeq])
      rw [heq_t, heq_p]
    exact ⟨⟨fun j ↦ if j ≤ i then c_p.y j else y_top, fun j ↦ if j ≤ i then c_p.h j else h_top,
      fun j hj ↦ by
        split_ifs with hji; · exact c_p.mem j hji
        rw [show j = i + 1 by omega, compSeq_succ]; exact hy_top,
      fun j hj ↦ by split_ifs with hji; exacts [c_p.pos j hji, hh1],
      fun j hj ↦ by
        have hji : j ≤ i := by omega
        simpa only [hji, ↓reduceIte] using (lt_or_eq_of_le hji).elim (c_p.fr j) (· ▸ hh_pi),
      by simpa only [show ¬ (i + 1 ≤ i) by omega, ↓reduceIte] using hh_le,
      fun j hj ↦ by
        have hji : j ≤ i := by omega
        simp only [hji, ↓reduceIte]; rcases lt_or_eq_of_le hji with hjlt | rfl
        · simpa only [show j + 1 ≤ i by omega, ↓reduceIte] using c_p.step j hjlt
        · rw [ite_eq_right (fun h ↦ by omega)]; exact c_p.end_eq,
      by simp [show ¬ (i + 1 ≤ i) by omega]⟩⟩

private lemma compChain_top_avoids_of_prev {Sq : Type*} [Finite Sq] {P : DissipativeSystem Sq}
    {α : ℝ} {I₀ : Set (Sq × ℝ)} {GoodY : Set ℝ} (ctx : GoodCtx P α I₀ GoodY)
    {m : ℕ} (hpos : ∀ j < m, 0 < volume (yCoord (compSeq P α I₀ j)))
    {r : Sq × ℝ} (c : CompChain P α I₀ m r) (hy_mG : (c.y m).2 ∈ GoodY)
    (hprev : ∀ j < m, ∀ t : ℕ, 1 ≤ t → t ≤ c.h j → (P.dissipativeEdgeMap α)^[t] (c.y j) ∉ I₀)
    (ih : ∀ κ < m, ∀ r' ∈ liftPsi P α (compSeq P α I₀ κ) ∩ (univ ×ˢ GoodY),
      ∀ c' : CompChain P α I₀ κ r', c'.Avoids) :
    ∀ t : ℕ, 1 ≤ t → t < c.h m → (P.dissipativeEdgeMap α)^[t] (c.y m) ∉ I₀ := by
  classical
  intro t ht1 ht_lt hmem_I₀
  have hex : ∃ s : ℕ, 1 ≤ s ∧ s < c.h m ∧ (P.dissipativeEdgeMap α)^[s] (c.y m) ∈ I₀ :=
    ⟨t, ht1, ht_lt, hmem_I₀⟩
  let t_min := Nat.find hex; have ht_spec := Nat.find_spec hex
  let y' := (P.dissipativeEdgeMap α)^[t_min] (c.y m)
  have hy'_G : y'.2 ∈ GoodY := by
    dsimp only [y']; rw [dissipativeEdgeMap_iterate_snd_eq]; exact ctx.fwd.iterate t_min hy_mG
  obtain ⟨κ, hκ_lt, hy'_phi⟩ := mem_liftPhi_of_mem_I₀_not_mem_compSeq P ctx.hα0 ctx.hα ctx.mult
    ctx.fib hpos ht_spec.2.2 (by rw [dissipativeEdgeMap_iterate_snd_eq]; exact
      not_mem_of_lt_firstReturnTime ht_spec.1 (ht_spec.2.1.trans_le c.top))
  obtain ⟨c_B⟩ := lem63_compChain_exists P ctx.fib.subset_Ico ctx.mult κ
    (liftPhi_subset_liftPsi P α _ hy'_phi)
  let c_A : CompChain P α I₀ m y' := ⟨c.y, fun j ↦ if j < m then c.h j else t_min, c.mem,
    fun j hj ↦ by split_ifs; exacts [c.pos j hj, ht_spec.1],
    fun j hj ↦ by simpa only [hj, ↓reduceIte] using c.fr j hj,
    by simpa only [lt_irrefl m, ↓reduceIte] using ht_spec.2.1.le.trans c.top,
    fun j hj ↦ by simpa only [hj, ↓reduceIte] using c.step j hj,
    by simp only [lt_irrefl m, ↓reduceIte]; rfl⟩
  have hcA_avoid : c_A.Avoids := fun j hj s hs1 hsh hnot' ↦ by
    by_cases hjm : j < m
    · dsimp only [c_A] at hsh ⊢; simp only [hjm, ↓reduceIte] at hsh; exact hprev j hjm s hs1 hsh
    · obtain rfl : j = m := by omega
      dsimp only [c_A] at hsh hnot' ⊢; rw [ite_eq_right (fun h ↦ lt_irrefl _ h)] at hsh hnot'
      have hs_lt : s < t_min := lt_of_le_of_ne hsh fun hseq ↦ hnot' ⟨rfl, hseq⟩
      exact fun hmem ↦ Nat.find_min hex hs_lt ⟨hs1, hs_lt.trans ht_spec.2.1, hmem⟩
  have heq := compChain_eq_of_end_eq ctx hy'_G c_A hcA_avoid c_B
    (ih κ hκ_lt y' ⟨liftPhi_subset_liftPsi P α _ hy'_phi, trivial, hy'_G⟩ c_B)
  omega

private lemma lem63_compChain_avoid {Sq : Type*} [Finite Sq] {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} {GoodY : Set ℝ} (ctx : GoodCtx P α I₀ GoodY) :
    ∀ ℓ : ℕ, (∀ j < ℓ, 0 < volume (yCoord (compSeq P α I₀ j))) →
      ∀ {r : Sq × ℝ}, r.2 ∈ GoodY → ∀ c : CompChain P α I₀ ℓ r, c.Avoids := by
  intro ℓ; induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro hpos r hrG c
    have hy_G : ∀ j ≤ ℓ, (c.y j).2 ∈ GoodY := fun j hj ↦ by
      rw [chain_prefix_sum_eq c.step j hj, dissipativeEdgeMap_iterate_snd_eq]
      exact ctx.fwd.iterate _ (c.y0_goodY ctx.fib.subset_Ico ctx.fwd ctx.bwd hrG)
    have hstep : ∀ m ≤ ℓ, ∀ j ≤ m, ∀ t : ℕ, 1 ≤ t → t ≤ c.h j → ¬ (j = ℓ ∧ t = c.h ℓ) →
        (P.dissipativeEdgeMap α)^[t] (c.y j) ∉ I₀ := fun m hm ↦ by
      induction m with
      | zero =>
        intro j hj t ht1 hth hnot; obtain rfl : j = 0 := Nat.le_zero.mp hj
        by_cases hlast : 0 < ℓ ∧ t = c.h 0
        · rw [hlast.2, ← c.step 0 hlast.1]; exact (compSeq_succ P α I₀ 0 ▸ c.mem 1 hlast.1).2
        · have ht_lt : t < c.h 0 := lt_of_le_of_ne hth fun h ↦
            (Nat.eq_zero_or_pos ℓ).elim (fun h0 ↦ by subst h0; exact hnot ⟨rfl, h⟩)
              (fun h0 ↦ hlast ⟨h0, h⟩)
          have htop := (Nat.eq_zero_or_pos ℓ).elim (fun h0 ↦ h0 ▸ c.top) (fun h0 ↦ (c.fr 0 h0).le)
          exact fun hm ↦ not_mem_of_lt_firstReturnTime ht1 (ht_lt.trans_le htop) <| by
            rw [compSeq_zero, ← dissipativeEdgeMap_iterate_snd_eq]; exact mem_yCoord_iff.mpr ⟨_, hm⟩
      | succ m ihm =>
        have hprev : ∀ j < m + 1, ∀ t : ℕ, 1 ≤ t → t ≤ c.h j →
            (P.dissipativeEdgeMap α)^[t] (c.y j) ∉ I₀ := fun j hj t ht1 hth ↦
          ihm (by omega) j (by omega) t ht1 hth fun ⟨hjl, _⟩ ↦ by omega
        let c_m : CompChain P α I₀ (m + 1)
            ((P.dissipativeEdgeMap α)^[c.h (m + 1)] (c.y (m + 1))) :=
          ⟨c.y, c.h, fun j hj ↦ c.mem j (hj.trans hm), fun j hj ↦ c.pos j (hj.trans hm),
            fun j hj ↦ c.fr j (hj.trans_le hm),
            (lt_or_eq_of_le hm).elim (fun h ↦ (c.fr (m + 1) h).le) (fun h ↦ h ▸ c.top),
            fun j hj ↦ c.step j (hj.trans_le hm), rfl⟩
        have htop_avoid := compChain_top_avoids_of_prev ctx (fun j hj ↦ hpos j (hj.trans_le hm))
          c_m (hy_G (m + 1) hm) hprev fun κ hκ r' hr' c' ↦
            ih κ (hκ.trans_le hm) (fun j hj ↦ hpos j (hj.trans (hκ.trans_le hm))) hr'.2.2 c'
        intro j hj t ht1 hth hnot
        rcases lt_or_eq_of_le hj with hjlt | rfl; · exact hprev j hjlt t ht1 hth
        by_cases hlast : m + 1 < ℓ ∧ t = c.h (m + 1)
        · rw [hlast.2, ← c.step (m + 1) hlast.1]
          exact (compSeq_succ P α I₀ (m + 1) ▸ c.mem (m + 2) hlast.1).2
        · exact htop_avoid t ht1 <| lt_of_le_of_ne hth fun h ↦
            (lt_or_eq_of_le hm).elim (fun hlt ↦ hlast ⟨hlt, h⟩)
              (fun heq ↦ by subst heq; exact hnot ⟨rfl, h⟩)
    exact hstep ℓ le_rfl

/-- **Lemma 6.3 (Assertion B)**: for every `ℓ` (with positive `y`-measure up to `ℓ - 1`) and every
`r ∈ Ψ(I_ℓ) ∩ (univ ×ˢ GoodY)`, there exists a chain `(y_0, h_0), ..., (y_ℓ, h_ℓ)` whose
intermediate iterates avoid `I₀`. -/
theorem lem63_assertionB {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {I₀ : Set (Sq × ℝ)}
    (hI₀_mult : IsMultOne I₀) (hI₀_fib : HasFiniteIntervalUnionFibers P I₀)
    {GoodY : Set ℝ} (hGood_fwd : MapsTo (circleRot α) GoodY GoodY)
    (hGood_bwd : MapsTo (circleRotInv α) GoodY GoodY)
    (hGood_coll : Disjoint GoodY (collYSet P α))
    (hGood_sky : Disjoint GoodY (yCoord (I₀ \ infSkyscraper P α))) :
    ∀ ℓ : ℕ, (∀ j < ℓ, 0 < volume (yCoord (compSeq P α I₀ j))) →
      ∀ r ∈ liftPsi P α (compSeq P α I₀ ℓ) ∩ (univ ×ˢ GoodY),
        ∃ (y : ℕ → Sq × ℝ) (h : ℕ → ℕ),
          (∀ j ≤ ℓ, y j ∈ compSeq P α I₀ j) ∧
          (∀ j ≤ ℓ, 1 ≤ h j) ∧
          (∀ j < ℓ,
            h j = firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ j)) (y j).2) ∧
          h ℓ ≤ firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ ℓ)) (y ℓ).2 ∧
          (∀ j < ℓ, y (j + 1) = (P.dissipativeEdgeMap α)^[h j] (y j)) ∧
          r = (P.dissipativeEdgeMap α)^[h ℓ] (y ℓ) ∧
          (∀ j ≤ ℓ, ∀ t : ℕ, 1 ≤ t → t ≤ h j → ¬ (j = ℓ ∧ t = h ℓ) →
            (P.dissipativeEdgeMap α)^[t] (y j) ∉ I₀) := fun ℓ hpos r hr ↦ by
  let ctx : GoodCtx P α I₀ GoodY :=
    ⟨hα0, hα, hne, hI₀_mult, hI₀_fib, hGood_fwd, hGood_bwd, hGood_coll, hGood_sky⟩
  obtain ⟨c⟩ := lem63_compChain_exists P hI₀_fib.subset_Ico hI₀_mult ℓ hr.1
  exact ⟨c.y, c.h, c.mem, c.pos, c.fr, c.top, c.step, c.end_eq,
    lem63_compChain_avoid ctx ℓ hpos hr.2.2 c⟩

/-- **Lemma 6.3 (good-trace disjointness)**: for `j' ≠ j''`, the lifted skyscrapers
`liftPsi P α (compSeq P α I₀ j')` and `liftPsi P α (compSeq P α I₀ j'')` are disjoint on
`univ ×ˢ GoodY`. -/
theorem lem63_good {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {I₀ : Set (Sq × ℝ)}
    (hI₀_mult : IsMultOne I₀) (hI₀_fib : HasFiniteIntervalUnionFibers P I₀)
    {GoodY : Set ℝ} (hGood_fwd : MapsTo (circleRot α) GoodY GoodY)
    (hGood_bwd : MapsTo (circleRotInv α) GoodY GoodY)
    (hGood_coll : Disjoint GoodY (collYSet P α))
    (hGood_sky : Disjoint GoodY (yCoord (I₀ \ infSkyscraper P α)))
    {j' j'' : ℕ} (hneq : j' ≠ j'')
    (hpos : ∀ j < max j' j'', 0 < volume (yCoord (compSeq P α I₀ j))) :
    Disjoint (liftPsi P α (compSeq P α I₀ j') ∩ (univ ×ˢ GoodY))
      (liftPsi P α (compSeq P α I₀ j'') ∩ (univ ×ˢ GoodY)) := by
  let ctx : GoodCtx P α I₀ GoodY :=
    ⟨hα0, hα, hne, hI₀_mult, hI₀_fib, hGood_fwd, hGood_bwd, hGood_coll, hGood_sky⟩
  rw [disjoint_left]; intro r hr₁ hr₂
  obtain ⟨c₁⟩ := lem63_compChain_exists P hI₀_fib.subset_Ico hI₀_mult j' hr₁.1
  obtain ⟨c₂⟩ := lem63_compChain_exists P hI₀_fib.subset_Ico hI₀_mult j'' hr₂.1
  have ha₁ := lem63_compChain_avoid ctx j'
    (fun j hj ↦ hpos j (hj.trans_le (le_max_left _ _))) hr₁.2.2 c₁
  have ha₂ := lem63_compChain_avoid ctx j''
    (fun j hj ↦ hpos j (hj.trans_le (le_max_right _ _))) hr₂.2.2 c₂
  exact hneq (compChain_eq_of_end_eq ctx hr₁.2.2 c₁ ha₁ c₂ ha₂).1

/-- **Lemma 6.3 (Assertion A)**: existence and uniqueness of the chain `(y_0, h_0), ..., (y_ℓ, h_ℓ)`
for every `r ∈ Ψ(I_ℓ) ∩ (univ ×ˢ GoodY)`. -/
theorem lem63_assertionA {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {I₀ : Set (Sq × ℝ)}
    (hI₀_mult : IsMultOne I₀) (hI₀_fib : HasFiniteIntervalUnionFibers P I₀)
    {GoodY : Set ℝ} (hGood_fwd : MapsTo (circleRot α) GoodY GoodY)
    (hGood_bwd : MapsTo (circleRotInv α) GoodY GoodY)
    (hGood_coll : Disjoint GoodY (collYSet P α))
    (hGood_sky : Disjoint GoodY (yCoord (I₀ \ infSkyscraper P α)))
    {ℓ : ℕ} (hpos : ∀ j < ℓ, 0 < volume (yCoord (compSeq P α I₀ j)))
    {r : Sq × ℝ} (hr : r ∈ liftPsi P α (compSeq P α I₀ ℓ) ∩ (univ ×ˢ GoodY)) :
    ∃ (y : ℕ → Sq × ℝ) (h : ℕ → ℕ),
      ((∀ j ≤ ℓ, y j ∈ compSeq P α I₀ j) ∧
       (∀ j ≤ ℓ, 1 ≤ h j) ∧
       (∀ j < ℓ, h j = firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ j)) (y j).2) ∧
       h ℓ ≤ firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ ℓ)) (y ℓ).2 ∧
       (∀ j < ℓ, y (j + 1) = (P.dissipativeEdgeMap α)^[h j] (y j)) ∧
       r = (P.dissipativeEdgeMap α)^[h ℓ] (y ℓ)) ∧
      (∀ (y' : ℕ → Sq × ℝ) (h' : ℕ → ℕ),
        (∀ j ≤ ℓ, y' j ∈ compSeq P α I₀ j) → (∀ j ≤ ℓ, 1 ≤ h' j) →
        (∀ j < ℓ,
          h' j = firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ j)) (y' j).2) →
        h' ℓ ≤ firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ ℓ)) (y' ℓ).2 →
        (∀ j < ℓ, y' (j + 1) = (P.dissipativeEdgeMap α)^[h' j] (y' j)) →
        r = (P.dissipativeEdgeMap α)^[h' ℓ] (y' ℓ) →
        ∀ j ≤ ℓ, y' j = y j ∧ h' j = h j) := by
  let ctx : GoodCtx P α I₀ GoodY :=
    ⟨hα0, hα, hne, hI₀_mult, hI₀_fib, hGood_fwd, hGood_bwd, hGood_coll, hGood_sky⟩
  obtain ⟨c⟩ := lem63_compChain_exists P hI₀_fib.subset_Ico hI₀_mult ℓ hr.1
  refine ⟨c.y, c.h, ⟨c.mem, c.pos, c.fr, c.top, c.step, c.end_eq⟩,
    fun y' h' hy'_m hh'_p hh'_f hh'_t hy'_s hy'_e ↦ ?_⟩
  let c' : CompChain P α I₀ ℓ r := ⟨y', h', hy'_m, hh'_p, hh'_f, hh'_t, hy'_s, hy'_e⟩
  exact (compChain_eq_of_end_eq ctx hr.2.2 c' (lem63_compChain_avoid ctx ℓ hpos hr.2.2 c')
    c (lem63_compChain_avoid ctx ℓ hpos hr.2.2 c)).2

private lemma count_prod_biUnion_liftPsi_good {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {P : DissipativeSystem Sq} {α : ℝ}
    {I₀ : Set (Sq × ℝ)} {GoodY : Set ℝ} (ctx : GoodCtx P α I₀ GoodY)
    (hGm : MeasurableSet GoodY) (hGfull : volume (Ico 0 1 \ GoodY) = 0) {n : ℕ}
    (hpos : ∀ j < n, 0 < volume (yCoord (compSeq P α I₀ j))) :
    (Measure.count.prod volume)
      (⋃ j ∈ Finset.range n, liftPsi P α (compSeq P α I₀ j) ∩ (univ ×ˢ GoodY)) = n := by
  have hfib_of (j : ℕ) (hj : j < n) := hasFiniteIntervalUnionFibers_compSeq P ctx.hα0 ctx.hα
    ctx.fib j fun k hk ↦ hpos k (hk.trans hj)
  have hne_of (j : ℕ) (hj : j < n) :=
    (yCoord_isFiniteIntervalUnion P (hfib_of j hj)).volume_pos_iff_interior_nonempty.mp (hpos j hj)
  rw [measure_biUnion_finset
      (fun j' hj' j'' hj'' hneq ↦ lem63_good P ctx.hα0 ctx.hα ctx.hne ctx.mult ctx.fib
        ctx.fwd ctx.bwd ctx.coll ctx.sky hneq fun j hj ↦ hpos j (by
          have := Finset.mem_range.mp hj'; have := Finset.mem_range.mp hj''; omega))
      fun j hj ↦ (hasFiniteIntervalUnionFibers_liftPsi P ctx.hα0 ctx.hα
        (hfib_of j (Finset.mem_range.mp hj))
        (hne_of j (Finset.mem_range.mp hj))).measurableSet.inter (MeasurableSet.univ.prod hGm),
    Finset.sum_congr rfl fun j hj ↦
      (count_prod_inter_goodY_eq P (liftPsi_subset_Ico P α _) hGm hGfull).trans
        (count_prod_liftPsi_eq_one P ctx.hα0 ctx.hα (ctx.mult.compSeq P α ctx.fib.subset_Ico j)
          (hfib_of j (Finset.mem_range.mp hj)) (hne_of j (Finset.mem_range.mp hj)))]
  simp

/-- Pigeonhole termination of `compSeq P α I₀`: if `yCoord (I₀ \ infSkyscraper P α)` is null,
then some `j* ≤ |Sq|` satisfies `volume (yCoord (compSeq P α I₀ j*)) = 0`. -/
theorem exists_compSeq_null {Sq : Type*} [Fintype Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {I₀ : Set (Sq × ℝ)}
    (hI₀_mult : IsMultOne I₀) (hI₀_fib : HasFiniteIntervalUnionFibers P I₀)
    (hnull : volume (yCoord (I₀ \ infSkyscraper P α)) = 0) :
    ∃ j_star : ℕ, j_star ≤ Fintype.card Sq ∧
      volume (yCoord (compSeq P α I₀ j_star)) = 0 ∧
      (∀ j < j_star, 0 < volume (yCoord (compSeq P α I₀ j))) := by
  let _ : MeasurableSpace Sq := ⊤
  have : DiscreteMeasurableSpace Sq := ⟨fun _ ↦ trivial⟩
  classical
  let s := Fintype.card Sq
  have hex : ∃ j : ℕ, volume (yCoord (compSeq P α I₀ j)) = 0 ∧ j ≤ s := by
    by_contra! hpos_all
    obtain ⟨GoodY, hGood_m, hGood_Ico, hGood_full, hGood_fwd, hGood_bwd, hGood_disj⟩ :=
      exists_invariant_goodY (α := α)
        (measure_union_null (volume_collYSet_eq_zero P hα0 hα hne) hnull)
    let ctx : GoodCtx P α I₀ GoodY := ⟨hα0, hα, hne, hI₀_mult, hI₀_fib, hGood_fwd, hGood_bwd,
      hGood_disj.mono_right subset_union_left, hGood_disj.mono_right subset_union_right⟩
    have hle : (Measure.count.prod volume) (⋃ j ∈ Finset.range (s + 1),
          liftPsi P α (compSeq P α I₀ j) ∩ (univ ×ˢ GoodY)) ≤
        (Measure.count.prod volume) (univ ×ˢ Ico (0 : ℝ) 1) := measure_mono
      (iUnion₂_subset fun _ _ ↦ inter_subset_right.trans (Set.prod_mono Subset.rfl hGood_Ico))
    rw [count_prod_biUnion_liftPsi_good ctx hGood_m hGood_full
        fun j hj ↦ pos_iff_ne_zero.mpr fun h ↦
          (hpos_all j h).not_ge (Nat.lt_succ_iff.mp hj),
      Measure.prod_prod,
      Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, Real.volume_Ico,
      sub_zero, ENNReal.ofReal_one, mul_one] at hle
    have hlt : s + 1 ≤ s := by exact_mod_cast hle
    omega
  obtain ⟨j₀, hj₀_0, hj₀_le⟩ := hex
  have hex' : ∃ j : ℕ, volume (yCoord (compSeq P α I₀ j)) = 0 := ⟨j₀, hj₀_0⟩
  exact ⟨Nat.find hex', (Nat.find_min' hex' hj₀_0).trans hj₀_le, Nat.find_spec hex',
    fun j hj ↦ pos_iff_ne_zero.mpr (Nat.find_min hex' hj)⟩

end Lemma63

section Theorem6

private lemma exists_rect_subset_open {Sq : Type*} (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    {G : Set P.SystemDomain} (hG_open : IsOpen G) (hG_ne : G.Nonempty) :
    ∃ (c_back : Sq) (u₀ v₀ x_a x_b : ℝ),
      u₀ < v₀ ∧ Ioo u₀ v₀ ⊆ Ioo 0 1 ∧ x_a < x_b ∧ Ioo x_a x_b ⊆ Ioo 0 1 ∧
      ∀ q ∈ ({c_back} : Set _) ×ˢ Ioo u₀ v₀, ∀ x ∈ Ioo x_a x_b,
        flowUnstraighten P α (q, x) ∈ Subtype.val '' G := by
  obtain ⟨p, hpG⟩ := hG_ne
  obtain ⟨r, hr, hsub⟩ := (isOpen_systemDomain_iff.mp hG_open) p hpG
  let r₀ := min r (1 / 4); have hr₀ : 0 < r₀ := lt_min hr (by norm_num)
  have hr₀_le : r₀ ≤ 1 / 4 := min_le_right _ _
  have hp_dom := DissipativeSystem.mem_systemDomain_iff.mp p.2
  have hmid {a : ℝ} (ha : a ∈ Ico 0 1) : ∃ m ∈ Ioo (0 : ℝ) 1, |m - a| = r₀ / 4 := by
    refine ⟨if a < 3 / 4 then a + r₀ / 4 else a - r₀ / 4, ?_, ?_⟩
    · split_ifs <;> exact ⟨by linarith [ha.1, hr₀_le], by linarith [ha.2, hr₀_le]⟩
    · split_ifs <;> simp [abs_of_pos (show 0 < r₀ / 4 by positivity)]
  obtain ⟨x_m, hx_m, hdx⟩ := hmid ⟨hp_dom.1, hp_dom.2.1⟩
  obtain ⟨y_m, hy_m, hdy⟩ := hmid ⟨hp_dom.2.2.1, hp_dom.2.2.2⟩
  let δ₀ := min (r₀ / 4) (min (min x_m (1 - x_m)) (min y_m (1 - y_m)))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity)
    (lt_min (lt_min hx_m.1 (sub_pos.mpr hx_m.2)) (lt_min hy_m.1 (sub_pos.mpr hy_m.2)))
  have hδ₀_b : δ₀ ≤ r₀ / 4 ∧ δ₀ ≤ x_m ∧ δ₀ ≤ 1 - x_m ∧ δ₀ ≤ y_m ∧ δ₀ ≤ 1 - y_m := by
    simp only [δ₀, min_le_iff, le_refl, true_or, or_true, and_self]
  have hsq_sub : ∀ x ∈ Ioo (x_m - δ₀ / 2) (x_m + δ₀ / 2),
      ∀ y ∈ Ioo (y_m - δ₀ / 2) (y_m + δ₀ / 2), (p.1.1, x, y) ∈ Subtype.val '' G := by
    intro x hx y hy
    have hd {z z_m a : ℝ} (hz : z ∈ Ioo (z_m - δ₀ / 2) (z_m + δ₀ / 2)) (hd0 : |z_m - a| = r₀ / 4) :
        dist z a < r₀ * (3 / 8) := by
      have h1 : |z - z_m| < δ₀ / 2 := abs_sub_lt_iff.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [Real.dist_eq]; linarith [abs_sub_le z z_m a, h1, hd0, hδ₀_b.1]
    exact ⟨⟨(p.1.1, x, y), DissipativeSystem.mem_systemDomain_iff.mpr
      ⟨by linarith [hx.1, hδ₀_b.2.1], by linarith [hx.2, hδ₀_b.2.2.1],
       by linarith [hy.1, hδ₀_b.2.2.2.1], by linarith [hy.2, hδ₀_b.2.2.2.2]⟩⟩,
      hsub (Or.inl ⟨rfl, (max_lt (hd hx hdx) (hd hy hdy)).trans_le
        (by linarith [min_le_left r (1 / 4)])⟩), rfl⟩
  let y_c := if Int.fract (y_m - α * x_m) = 0 then y_m + δ₀ / 4 else y_m
  have hy_c_mem : y_c ∈ Ioo (y_m - δ₀ / 2) (y_m + δ₀ / 2) := by
    dsimp only [y_c]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  let y_b := Int.fract (y_c - α * x_m)
  have hy_b_01 : y_b ∈ Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm ?_), Int.fract_lt_one _⟩
    dsimp only [y_b, y_c]; split_ifs with h0
    · have hfl : (⌊y_m - α * x_m⌋ : ℝ) = y_m - α * x_m := by
        linarith [Int.floor_add_fract (y_m - α * x_m)]
      rw [show y_m + δ₀ / 4 - α * x_m = δ₀ / 4 + (⌊y_m - α * x_m⌋ : ℝ) by linarith,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith [hr₀_le, hδ₀_b.1]⟩]
      linarith
    · exact h0
  let m := ⌊y_c - α * x_m⌋; let k : ℕ := (-m).toNat
  have hm_le : m ≤ 0 := Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by
    have := mul_pos hα0 hx_m.1; push_cast; linarith [hy_c_mem.2, hδ₀_b.2.2.2.2, hy_m.2]))
  have hyb_eq : y_b + α * x_m = y_c + (k : ℝ) := by
    have hk : (k : ℝ) = -(m : ℝ) := by
      dsimp only [k]; rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; simp
    dsimp only [y_b, m]; rw [Int.fract, hk]; ring
  let ε_y := min (y_c - (y_m - δ₀ / 2)) ((y_m + δ₀ / 2) - y_c)
  let δ := min (δ₀ / 2) (min (min y_b (1 - y_b)) (ε_y / (1 + α)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (lt_min hy_b_01.1 (sub_pos.mpr hy_b_01.2))
    (div_pos (lt_min (sub_pos.mpr hy_c_mem.1) (sub_pos.mpr hy_c_mem.2)) (by positivity)))
  have hδ_b : δ ≤ δ₀ / 2 ∧ δ ≤ y_b ∧ δ ≤ 1 - y_b ∧ δ ≤ ε_y / (1 + α) := by
    simp only [δ, min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨(P.origami.σb ^ k)⁻¹ p.1.1, y_b - δ, y_b + δ, x_m - δ, x_m + δ, by linarith,
    fun _ hy ↦ ⟨by linarith [hy.1, hδ_b.2.1], by linarith [hy.2, hδ_b.2.2.1]⟩, by linarith,
    fun _ hx ↦ ⟨by linarith [hx.1, hδ_b.1, hδ₀_b.2.1], by linarith [hx.2, hδ_b.1, hδ₀_b.2.2.1]⟩,
    fun q ⟨hcq, hy⟩ x hx ↦ ?_⟩
  let y' := q.2 + α * x - (k : ℝ)
  have hy'_dist : |y' - y_c| < ε_y := by
    have hq2 : |q.2 - y_b| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hx2 : |x - x_m| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [show y' - y_c = (q.2 - y_b) + α * (x - x_m) by dsimp only [y']; linarith [hyb_eq]]
    calc |(q.2 - y_b) + α * (x - x_m)| ≤ |q.2 - y_b| + α * |x - x_m| := by
          simpa only [abs_mul, abs_of_pos hα0] using abs_add_le (q.2 - y_b) (α * (x - x_m))
      _ < (1 + α) * δ := by linarith [mul_lt_mul_of_pos_left hx2 hα0]
      _ ≤ ε_y := (mul_le_mul_of_nonneg_left hδ_b.2.2.2 (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
  have hy'_mem : y' ∈ Ioo (y_m - δ₀ / 2) (y_m + δ₀ / 2) := by
    rw [abs_sub_lt_iff] at hy'_dist
    exact ⟨by linarith [hy'_dist.2, min_le_left (y_c - (y_m - δ₀ / 2)) (y_m + δ₀ / 2 - y_c)],
      by linarith [hy'_dist.1, min_le_right (y_c - (y_m - δ₀ / 2)) (y_m + δ₀ / 2 - y_c)]⟩
  have hfl : ⌊q.2 + α * x⌋ = (k : ℤ) := Int.floor_eq_iff.mpr
    ⟨by push_cast; dsimp only [y'] at hy'_mem; linarith [hy'_mem.1, hδ₀_b.2.2.2.1],
     by push_cast; dsimp only [y'] at hy'_mem; linarith [hy'_mem.2, hδ₀_b.2.2.2.2]⟩
  rw [flowUnstraighten_def,
    show (P.origami.σb ^ ⌊q.2 + α * x⌋.toNat) q.1 = p.1.1 by
      rw [hfl, Int.toNat_natCast, mem_singleton_iff.mp hcq, ← Equiv.Perm.mul_apply,
        mul_inv_cancel, Equiv.Perm.one_apply],
    show Int.fract (q.2 + α * x) = y' by rw [Int.fract, hfl]; push_cast; rfl]
  exact hsq_sub x ⟨by linarith [hx.1, hδ_b.1], by linarith [hx.2, hδ_b.1]⟩ y' hy'_mem

/-- **Theorem 6** (`eq6.8`–`eq6.10`): if a component of `P.recurrentSet α` contains a nonempty
open set `G`, then there exists an invariant exact finite slope-`α` polygon union `C` generated
from an initial left-edge interval `I₀` by `j* ≤ |Sq|` zig-zag stages `liftPsi`, with area
`j*`, positively intersecting `G`, satisfying `interior C ⊆ P.recurrentSet α`, and contained a.e.
in every forward-invariant set `R₀ ⊇ G`. -/
theorem thm6 {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) {G : Set P.SystemDomain} (hG_open : IsOpen G)
    (hG_ne : G.Nonempty) (hG_sub : G ⊆ P.recurrentSet α) :
    ∃ (C : Set P.SystemDomain) (I₀ : Set (Sq × ℝ)) (j_star : ℕ)
      (N_star : ℕ → ℕ),
      1 ≤ j_star ∧ j_star ≤ Fintype.card Sq ∧
      IsMultOne I₀ ∧ HasFiniteIntervalUnionFibers P I₀ ∧
      (∀ j < j_star, 1 ≤ N_star j ∧
        ∀ x ∈ Ico (0 : ℝ) 1,
          1 ≤ firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ j)) x ∧
          firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ j)) x ≤ N_star j) ∧
      C = { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈
        ⋃ j ∈ Finset.range j_star, liftPsi P α (compSeq P α I₀ j) } ∧
      P.IsExactSlopePolygonUnion α C ∧ P.IsSlopePolygonUnion α C ∧
      C ≤ᵐ[P.phaseMeasure] P.recurrentSet α ∧ interior C ⊆ P.recurrentSet α ∧
      0 < P.phaseMeasure (G ∩ C) ∧ P.phaseMeasure C = (j_star : ℝ≥0∞) ∧
      (∀ t : ℝ, ∀ ht : 0 ≤ t, MeasurePreserving (P.dissipativeFlowDom α t ht)
        (P.phaseMeasure.restrict C) (P.phaseMeasure.restrict C)) ∧
      (∀ R₀ : Set P.SystemDomain, G ⊆ R₀ →
        (∀ t : ℝ, ∀ ht : 0 ≤ t, MapsTo (P.dissipativeFlowDom α t ht) R₀ R₀) →
        C ≤ᵐ[P.phaseMeasure] R₀) := by
  classical
  obtain ⟨c_back, u₀, v₀, x_a, x_b, huv, hu₀_01, hxab, hxa_01, hrect_sub⟩ :=
    exists_rect_subset_open P hα0 hG_open hG_ne
  let I₀ : Set (Sq × ℝ) := {c_back} ×ˢ Ioo u₀ v₀
  have hI₀_mult : IsMultOne I₀ := isMultOne_singleton_prod c_back (Ioo u₀ v₀)
  have hI₀_fib : HasFiniteIntervalUnionFibers P I₀ := HasFiniteIntervalUnionFibers.singleton_prod
    c_back (IsFiniteIntervalUnion.single ordConnected_Ioo (hu₀_01.trans Ioo_subset_Ico_self))
  let G₀ : Set P.SystemDomain := flowCoord P α ⁻¹' (I₀ ×ˢ Ioo x_a x_b)
  have hG₀_sub : G₀ ⊆ G := fun p hp ↦ by
    obtain ⟨q, hqG, hqp⟩ := hrect_sub (flowCoord P α p).1 hp.1 (flowCoord P α p).2 hp.2
    rw [flowUnstraighten_flowCoord P α p] at hqp; exact (Subtype.ext hqp.symm) ▸ hqG
  have hI₀_null : volume (yCoord (I₀ \ infSkyscraper P α)) = 0 := by
    have hdiff0 : P.phaseMeasure (G₀ \ infStrip P α) = 0 := measure_mono_null
      (fun p ⟨hp1, hp2⟩ ↦ Or.inl ⟨hG_sub (hG₀_sub hp1), hp2⟩) (measure_symmDiff_eq_zero_iff.mpr <|
        by have h := (thm4 P hα0 hα hne).1; rwa [infStrip_def, infEdgeA_def])
    rw [show G₀ \ infStrip P α = flowCoord P α ⁻¹' ((I₀ \ infSkyscraper P α) ×ˢ Ioo x_a x_b)
        from by ext p; simp only [G₀, Set.mem_sdiff, mem_preimage, mem_prod,
          infStrip_eq_preimage_infSkyscraper P hα0 hα hne, mem_univ, and_true]; tauto,
      (measurePreserving_flowCoord P hα0.le).measure_preimage
        ((hI₀_fib.measurableSet.diff (measurableSet_infSkyscraper P hα0 hα hne)).prod
          measurableSet_Ioo).nullMeasurableSet,
      Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (hxa_01.trans Ioo_subset_Ico_self)] at hdiff0
    rcases mul_eq_zero.mp hdiff0 with h0 | h0
    · have h1 := (count_prod_eq_restrict_Ico
        (hI₀_fib.measurableSet.diff (measurableSet_infSkyscraper P hα0 hα hne))
        (sdiff_subset.trans hI₀_fib.subset_Ico)).trans h0
      rw [show I₀ \ infSkyscraper P α = {c_back} ×ˢ yCoord (I₀ \ infSkyscraper P α) from by
        ext ⟨c, y⟩; simp only [Set.mem_sdiff, mem_prod, mem_singleton_iff, mem_yCoord_iff, I₀]
        exact ⟨fun ⟨⟨hc, hy⟩, hn⟩ ↦ ⟨hc, c, ⟨hc, hy⟩, hn⟩,
          fun ⟨hc, _, ⟨⟨hc', hy'⟩, hn'⟩⟩ ↦ by subst hc hc'; exact ⟨⟨rfl, hy'⟩, hn'⟩⟩,
        count_prod_singleton_prod P] at h1; exact h1
    · rw [Real.volume_Ioo] at h0; exact absurd h0 (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxab)).ne'
  obtain ⟨j_star, hj_le, hj_null, hj_pos⟩ :=
    exists_compSeq_null P hα0 hα hne hI₀_mult hI₀_fib hI₀_null
  have hj_pos1 : 1 ≤ j_star := by
    by_contra! h0; rw [show j_star = 0 by omega, compSeq_zero] at hj_null
    rw [show yCoord I₀ = Ioo u₀ v₀ from by ext y; simp [I₀, mem_yCoord_iff],
      Real.volume_Ioo] at hj_null
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne' hj_null
  have hfib_of (j : ℕ) (hj : j < j_star) :=
    hasFiniteIntervalUnionFibers_compSeq P hα0 hα hI₀_fib j fun k hk ↦ hj_pos k (hk.trans hj)
  have hne_of (j : ℕ) (hj : j < j_star) :=
    (yCoord_isFiniteIntervalUnion P (hfib_of j hj)).volume_pos_iff_interior_nonempty.mp
      (hj_pos j hj)
  let N_star (j : ℕ) : ℕ := if hj : j < j_star then
    (circleRot_uniform_hitting_of_interior_nonempty hα0 hα
      (yCoord_isFiniteIntervalUnion P (hfib_of j hj)).subset_Ico (hne_of j hj)).choose else 1
  have hN_spec (j : ℕ) (hj : j < j_star) : 1 ≤ N_star j ∧ ∀ x ∈ Ico (0 : ℝ) 1,
      1 ≤ firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ j)) x ∧
      firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ j)) x ≤ N_star j := by
    have hsp := (circleRot_uniform_hitting_of_interior_nonempty hα0 hα
      (yCoord_isFiniteIntervalUnion P (hfib_of j hj)).subset_Ico (hne_of j hj)).choose_spec
    simp only [N_star, hj, ↓reduceDIte]
    exact ⟨hsp.1, fun x hx ↦ ⟨(hsp.2.1 x hx).1, (hsp.2.1 x hx).2.1⟩⟩
  obtain ⟨GoodY2, hGood_m, hGood_Ico, hGood_full, hGood_fwd, hGood_bwd, hGood_disj⟩ :=
    exists_invariant_goodY (α := α) (measure_union_null
      (measure_union_null (volume_collYSet_eq_zero P hα0 hα hne) hI₀_null) hj_null)
  have hGood_coll := hGood_disj.mono_right (subset_union_left.trans subset_union_left)
  have hGood_sky := hGood_disj.mono_right (subset_union_right.trans subset_union_left)
  have hGood_last := hGood_disj.mono_right subset_union_right
  let U : Set (Sq × ℝ) := ⋃ j ∈ Finset.range j_star, liftPsi P α (compSeq P α I₀ j)
  let U_good := U ∩ (univ ×ˢ GoodY2)
  let C : Set P.SystemDomain := { p | origamiBackwardStep P.origami α p.1 ∈ U }
  let C_good : Set P.SystemDomain := { p | origamiBackwardStep P.origami α p.1 ∈ U_good }
  have hU_fib : HasFiniteIntervalUnionFibers P U := HasFiniteIntervalUnionFibers.biUnion_finset
    (Finset.range j_star) fun j hj ↦ hasFiniteIntervalUnionFibers_liftPsi P hα0 hα
      (hfib_of j (Finset.mem_range.mp hj)) (hne_of j (Finset.mem_range.mp hj))
  have hU_good_m : MeasurableSet U_good :=
    hU_fib.measurableSet.inter (MeasurableSet.univ.prod hGood_m)
  have hI₀_good_U : I₀ ∩ (univ ×ˢ GoodY2) ⊆ U := fun q ⟨hqI₀, _, hqG⟩ ↦ by
    obtain ⟨j, hj_lt, hq_phi⟩ := mem_liftPhi_of_mem_I₀_not_mem_compSeq P hα0 hα hI₀_mult hI₀_fib
      hj_pos hqI₀ (disjoint_left.mp hGood_last hqG)
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, liftPhi_subset_liftPsi P α _ hq_phi⟩
  have hU_good_sky : U_good ⊆ infSkyscraper P α := fun r ⟨hrU, _, hrG⟩ ↦ by
    obtain ⟨j, _, hr_psi⟩ := mem_iUnion₂.mp hrU
    obtain ⟨c⟩ := lem63_compChain_exists P hI₀_fib.subset_Ico hI₀_mult j hr_psi
    rw [c.end_eq_total]
    exact ((⟨hα0, hα, hne, hI₀_mult, hI₀_fib, hGood_fwd, hGood_bwd, hGood_coll, hGood_sky⟩ :
      GoodCtx P α I₀ GoodY2).iterate_mem_sky c.y0_mem
        (c.y0_goodY hI₀_fib.subset_Ico hGood_fwd hGood_bwd hrG) c.total).1
  have hU_good_maps : MapsTo (P.dissipativeEdgeMap α) U_good U_good := by
    rintro r ⟨hrU, _, hrG⟩
    refine ⟨?_, trivial, by rw [dissipativeEdgeMap_snd_eq]; exact hGood_fwd hrG⟩
    obtain ⟨j, hj, hr_psi⟩ := mem_iUnion₂.mp hrU
    obtain ⟨p, hp, k, hk1, hkn, rfl⟩ := mem_liftPsi_iff.mp hr_psi
    rcases lt_or_eq_of_le hkn with hlt | rfl
    · exact mem_iUnion₂.mpr ⟨j, hj, mem_liftPsi_iff.mpr
        ⟨p, hp, k + 1, by omega, hlt, (Function.iterate_succ_apply' _ k p).symm⟩⟩
    · set z := (P.dissipativeEdgeMap α)^[
        firstReturnTime (circleRot α) (yCoord (compSeq P α I₀ j)) p.2] p
      by_cases hzI₀ : z ∈ I₀
      · refine mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hj_pos1, mem_liftPsi_iff.mpr ⟨z,
          by simpa only [compSeq_zero] using hzI₀, 1, le_rfl,
          by simpa only [compSeq_zero] using
            ((hN_spec 0 hj_pos1).2 z.2 (hI₀_fib.subset_Ico hzI₀).2).1,
          rfl⟩⟩
      · have hz_succ : z ∈ compSeq P α I₀ (j + 1) := by
          rw [compSeq_succ]; exact ⟨mem_liftPhi_iff.mpr ⟨p, hp, hk1.trans hkn, rfl⟩, hzI₀⟩
        have hj1_ne : j + 1 ≠ j_star := fun heq ↦
          disjoint_left.mp hGood_last hrG (mem_yCoord_iff.mpr ⟨z.1, heq ▸ hz_succ⟩)
        have hj1_lt : j + 1 < j_star := by have := Finset.mem_range.mp hj; omega
        exact mem_iUnion₂.mpr ⟨j + 1, Finset.mem_range.mpr hj1_lt, mem_liftPsi_iff.mpr ⟨z, hz_succ,
          1, le_rfl, ((hN_spec (j + 1) hj1_lt).2 z.2
            (compSeq_subset_Ico P α hI₀_fib.subset_Ico (j + 1) hz_succ).2).1, rfl⟩⟩
  have hU_good_bij : BijOn (P.dissipativeEdgeMap α) U_good U_good := by
    refine ⟨hU_good_maps, (injOn_dissipativeEdgeMap_infSkyscraper_inter P hα0 hα hne hGood_fwd
      hGood_coll).mono (subset_inter hU_good_sky inter_subset_right), fun w ⟨hwU, _, hwG⟩ ↦ ?_⟩
    obtain ⟨j, hj, hw_psi⟩ := mem_iUnion₂.mp hwU; have hj' := Finset.mem_range.mp hj
    obtain ⟨p, hp, k, hk1, hkn, rfl⟩ := mem_liftPsi_iff.mp hw_psi
    have hpG : p.2 ∈ GoodY2 := (goodY_iterate_iff hGood_fwd hGood_bwd k
      (compSeq_subset_Ico P α hI₀_fib.subset_Ico j hp).2).mp
        (by rw [← dissipativeEdgeMap_iterate_snd_eq]; exact hwG)
    rcases Nat.lt_or_eq_of_le hk1 with hgt | rfl
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      refine ⟨(P.dissipativeEdgeMap α)^[m] p, ⟨mem_iUnion₂.mpr
          ⟨j, hj, mem_liftPsi_iff.mpr ⟨p, hp, m, by omega, by omega, rfl⟩⟩, trivial,
          by rw [dissipativeEdgeMap_iterate_snd_eq]; exact hGood_fwd.iterate m hpG⟩,
        by subst hm; rw [Function.iterate_succ_apply']⟩
    · rw [Function.iterate_one]; refine ⟨p, ⟨?_, trivial, hpG⟩, rfl⟩
      cases j with
      | zero => rw [compSeq_zero] at hp; exact hI₀_good_U ⟨hp, trivial, hpG⟩
      | succ m =>
        rw [compSeq_succ] at hp
        exact mem_iUnion₂.mpr
          ⟨m, Finset.mem_range.mpr (by omega), liftPhi_subset_liftPsi P α _ hp.1⟩
  have hmp_edge : MeasurePreserving (P.dissipativeEdgeMap α)
      ((Measure.count.prod volume).restrict U_good)
      ((Measure.count.prod volume).restrict U_good) := by
    refine ⟨measurable_dissipativeEdgeMap P α, Measure.ext fun A hAm ↦ ?_⟩
    have hpre_eq : P.dissipativeEdgeMap α ⁻¹' A ∩ U_good =
        P.dissipativeEdgeMap α ⁻¹' (A ∩ U_good) ∩ infSkyscraper P α := by
      ext q; refine ⟨fun ⟨hqA, hqU⟩ ↦ ⟨⟨hqA, hU_good_maps hqU⟩, hU_good_sky hqU⟩,
        fun ⟨⟨hqA, hfqU⟩, hq_sky⟩ ↦ ?_⟩
      obtain ⟨r, hrU, hr_eq⟩ := hU_good_bij.surjOn hfqU
      exact ⟨hqA, (dissipativeEdgeMap_injOn_of_not_mem_coll P hα0 hα hne (hU_good_sky hrU)
        hq_sky (hr_eq ▸ disjoint_left.mp hGood_coll hfqU.2.2) hr_eq) ▸ hrU⟩
    have hmp_inf :=
      (measurePreserving_dissipativeEdgeMap_infSkyscraper P hα0 hα hne).measure_preimage
        (hAm.inter hU_good_m).nullMeasurableSet
    rw [Measure.restrict_apply ((hAm.inter hU_good_m).preimage (measurable_dissipativeEdgeMap P α)),
      Measure.restrict_apply (hAm.inter hU_good_m)] at hmp_inf
    rw [Measure.map_apply (measurable_dissipativeEdgeMap P α) hAm,
      Measure.restrict_apply (hAm.preimage (measurable_dissipativeEdgeMap P α)),
      Measure.restrict_apply hAm, hpre_eq, hmp_inf, inter_assoc, inter_eq_left.mpr hU_good_sky]
  have hC_ae : C_good =ᵐ[P.phaseMeasure] C := measure_symmDiff_eq_zero_iff.mp <|
    measure_mono_null (t := C \ C_good)
      (fun p hp ↦ hp.elim (fun h ↦ absurd h.1.1 h.2) fun h ↦ ⟨h.1, (h.2 ·)⟩) <| by
      rw [show C \ C_good = { p | origamiBackwardStep P.origami α p.1 ∈ U \ U_good } from rfl,
        phaseMeasure_backwardStep_preimage P hα0.le (hU_fib.measurableSet.diff hU_good_m)
          (sdiff_subset.trans hU_fib.subset_Ico),
        count_prod_sdiff_goodY_eq_zero P hU_fib.subset_Ico hGood_full]
  have hC_m : MeasurableSet C := by
    rw [show C = flowCoord P α ⁻¹' (U ×ˢ univ) from by ext p; simp [C, flowCoord_def]]
    exact (hU_fib.measurableSet.prod MeasurableSet.univ).preimage (measurable_flowCoord P α)
  have hmp_C : ∀ t : ℝ, ∀ ht : 0 ≤ t, MeasurePreserving (P.dissipativeFlowDom α t ht)
      (P.phaseMeasure.restrict C) (P.phaseMeasure.restrict C) := fun t ht ↦ by
    rw [Measure.restrict_congr_set hC_ae.symm]
    exact measurePreserving_dissipativeFlowDom_backwardPreimage P hα0 ht hU_good_m
      (inter_subset_left.trans hU_fib.subset_Ico) hmp_edge
  have hC_le_rec : C ≤ᵐ[P.phaseMeasure] P.recurrentSet α := by
    have hae := ae_mem_recurrentSet_of_flow_invariant_measurePreserving P hα0.le hC_m hmp_C
    rw [ae_restrict_iff' hC_m, ae_iff] at hae; refine ae_subset.mpr ?_
    convert hae using 2; ext p; simp
  have hint_C : interior C ⊆ P.recurrentSet α := fun p hp ↦ by_contra fun hnot ↦
    (phaseMeasure_pos_of_isOpen_nonempty
      (isOpen_interior.inter (P.recurrentSet_isClosed α).isOpen_compl) ⟨p, hp, hnot⟩).ne'
      (measure_mono_null (inter_subset_inter_left _ interior_subset) (ae_subset.mp hC_le_rec))
  have hC_meas : P.phaseMeasure C = (j_star : ℝ≥0∞) := by
    have hU_good_eq : U_good =
        ⋃ j ∈ Finset.range j_star, liftPsi P α (compSeq P α I₀ j) ∩ (univ ×ˢ GoodY2) := by
      ext r; simp only [U_good, U, mem_inter_iff, mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨j, hj, hr⟩, hrG⟩ ↦ ⟨j, hj, hr, hrG⟩, fun ⟨j, hj, hr, hrG⟩ ↦ ⟨⟨j, hj, hr⟩, hrG⟩⟩
    dsimp only [C]; rw [phaseMeasure_backwardStep_preimage P hα0.le hU_fib.measurableSet
        hU_fib.subset_Ico, ← count_prod_inter_goodY_eq P hU_fib.subset_Ico hGood_m hGood_full,
      show U ∩ (univ ×ˢ GoodY2) = U_good from rfl, hU_good_eq,
      count_prod_biUnion_liftPsi_good ⟨hα0, hα, hne, hI₀_mult, hI₀_fib, hGood_fwd, hGood_bwd,
        hGood_coll, hGood_sky⟩ hGood_m hGood_full hj_pos]
  have hGC_pos : 0 < P.phaseMeasure (G ∩ C) := by
    let G₀_good : Set P.SystemDomain := G₀ ∩ flowCoord P α ⁻¹' ((univ ×ˢ GoodY2) ×ˢ univ)
    have hdiff_null : P.phaseMeasure (G₀ \ G₀_good) = 0 := by
      refine measure_mono_null
        (t := flowCoord P α ⁻¹' ((univ ×ˢ (Ico 0 1 \ GoodY2)) ×ˢ univ))
        (fun _ ⟨hp1, hp2⟩ ↦ ⟨⟨trivial, (hI₀_fib.subset_Ico hp1.1).2,
          fun hG ↦ hp2 ⟨hp1, ⟨⟨trivial, hG⟩, trivial⟩⟩⟩, trivial⟩) ?_
      rw [(measurePreserving_flowCoord P hα0.le).measure_preimage
          ((MeasurableSet.univ.prod (measurableSet_Ico.diff hGood_m)).prod
            MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, Measure.prod_prod,
        Measure.restrict_apply (measurableSet_Ico.diff hGood_m),
        inter_eq_left.mpr sdiff_subset, hGood_full, mul_zero, zero_mul]
    have hG₀_pos : 0 < P.phaseMeasure G₀ := by
      dsimp only [G₀]; rw [(measurePreserving_flowCoord P hα0.le).measure_preimage
          ((hI₀_fib.measurableSet).prod measurableSet_Ioo).nullMeasurableSet,
        Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (hxa_01.trans Ioo_subset_Ico_self),
        ← count_prod_eq_restrict_Ico hI₀_fib.measurableSet hI₀_fib.subset_Ico,
        show I₀ = {c_back} ×ˢ Ioo u₀ v₀ from rfl, count_prod_singleton_prod P,
        Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne'
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxab)).ne'
    have hsplit := measure_inter_add_sdiff (μ := P.phaseMeasure) G₀
      (((MeasurableSet.univ.prod hGood_m).prod MeasurableSet.univ).preimage
        (measurable_flowCoord P α))
    rw [show G₀ ∩ flowCoord P α ⁻¹' ((univ ×ˢ GoodY2) ×ˢ univ) = G₀_good from rfl,
      show G₀ \ flowCoord P α ⁻¹' ((univ ×ˢ GoodY2) ×ˢ univ) = G₀ \ G₀_good
        from by ext p; simp [G₀_good], hdiff_null, add_zero] at hsplit
    refine hG₀_pos.trans_le (hsplit ▸ measure_mono fun p ⟨hpG₀, hpG⟩ ↦ ⟨hG₀_sub hpG₀, ?_⟩)
    change origamiBackwardStep P.origami α p.1 ∈ U
    have h1 : origamiBackwardStep P.origami α p.1 = (flowCoord P α p).1 := by rw [flowCoord_def]
    exact h1 ▸ hI₀_good_U ⟨hpG₀.1, (mem_preimage.mp hpG).1⟩
  have hC_inv : ∀ R₀ : Set P.SystemDomain, G ⊆ R₀ →
      (∀ t : ℝ, ∀ ht : 0 ≤ t, MapsTo (P.dissipativeFlowDom α t ht) R₀ R₀) →
      C ≤ᵐ[P.phaseMeasure] R₀ := fun R₀ hGR₀ hR₀_inv ↦ by
    have hC_good_sub : C_good ⊆ R₀ := fun p ⟨hpU, _, _⟩ ↦ by
      obtain ⟨j, _, hr_psi⟩ := mem_iUnion₂.mp hpU
      obtain ⟨c⟩ := lem63_compChain_exists P hI₀_fib.subset_Ico hI₀_mult j hr_psi
      let x₀ : ℝ := (x_a + x_b) / 2
      have hx₀ : x₀ ∈ Ioo x_a x_b := ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
      obtain ⟨p₀, hp₀G, hp₀_val⟩ := hrect_sub (c.y 0) c.y0_mem x₀ hx₀
      have hfc_p₀ : flowCoord P α p₀ = (c.y 0, x₀) := by
        have hdom : flowUnstraighten P α (c.y 0, x₀) ∈ P.systemDomain := hp₀_val ▸ p₀.2
        have h1 := flowCoord_flowUnstraighten P α (hI₀_fib.subset_Ico c.y0_mem).2 hdom
        rwa [show (⟨flowUnstraighten P α (c.y 0, x₀), hdom⟩ : P.SystemDomain) = p₀
          from Subtype.ext hp₀_val.symm] at h1
      have hp_dom := DissipativeSystem.mem_systemDomain_iff.mp p.2
      let t : ℝ := ((c.total : ℝ) - x₀ + p.1.2.1) * √(1 + α ^ 2)
      have ht : 0 ≤ t := mul_nonneg (by
        have hHc : (1 : ℝ) ≤ (c.total : ℝ) := by exact_mod_cast c.total_pos
        have hx₀_lt : x₀ < 1 := (hxa_01 hx₀).2; linarith [hp_dom.1]) (Real.sqrt_nonneg _)
      have harg : p₀.1.2.1 + t / √(1 + α ^ 2) = (c.total : ℝ) + p.1.2.1 := by
        have hp₀_x : p₀.1.2.1 = x₀ := by simpa only [flowCoord_def] using congrArg Prod.snd hfc_p₀
        rw [hp₀_x, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']; ring
      have hfl : ⌊p₀.1.2.1 + t / √(1 + α ^ 2)⌋ = (c.total : ℤ) := by
        rw [harg]; exact Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [hp_dom.1], by push_cast; linarith [hp_dom.2.1]⟩
      have hfc_eq : flowCoord P α (P.dissipativeFlowDom α t ht p₀) = flowCoord P α p := by
        rw [flowCoord_dissipativeFlowDom P hα0.le ht p₀, hfl, Int.toNat_natCast,
          show Int.fract (p₀.1.2.1 + t / √(1 + α ^ 2)) = p.1.2.1 by
            rw [harg, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨hp_dom.1, hp_dom.2.1⟩],
          hfc_p₀]; dsimp only; rw [← c.end_eq_total, flowCoord_def]
      have hp_eq : P.dissipativeFlowDom α t ht p₀ = p := Subtype.ext <| by
        have h := congrArg (flowUnstraighten P α) hfc_eq
        rwa [flowUnstraighten_flowCoord, flowUnstraighten_flowCoord] at h
      exact hp_eq ▸ hR₀_inv t ht (hGR₀ hp₀G)
    exact ae_subset.mpr (measure_mono_null (fun p ⟨hpC, hpR⟩ ↦
      Or.inr ⟨hpC, fun hCg ↦ hpR (hC_good_sub hCg)⟩) (measure_symmDiff_eq_zero_iff.mpr hC_ae))
  exact ⟨C, I₀, j_star, N_star, hj_pos1, hj_le, hI₀_mult, hI₀_fib, hN_spec, rfl,
    isExactSlopePolygonUnion_backwardStep_preimage P α hU_fib,
    (isExactSlopePolygonUnion_backwardStep_preimage P α hU_fib).isSlopePolygonUnion,
    hC_le_rec, hint_C, hGC_pos, hC_meas, hmp_C, hC_inv⟩

end Theorem6

end Papers.arxiv_2404_00078
