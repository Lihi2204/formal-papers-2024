module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "Characterization of weakly
   porous sets via dyadic coverings", arXiv:2407.03675v1, https://arxiv.org/abs/2407.03675.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03675.DyadicCube
public import Papers.arxiv_2407_03675.SummationAndEntropy
public import Papers.arxiv_2407_03675.WeakPorosity
public import Papers.arxiv_2407_03675.WeakPorosityBLO
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dyadic Covering Characterizations of Weakly Porous Sets

This module formalizes Vasin's dyadic covering characterizations of weakly porous sets in
`EuclideanSpace ℝ (Fin d)` ($d \ge 1$) from `main.tex`
(`arXiv:2407.03675v1`, Sections 1.4 and 2.4: Theorem 6 / `t_main` and Remark 3), proved under
standard Lean axioms. The characterizations of uniformly porous sets (Theorem 7 / `cor3`) and the
Carleson embedding corollaries (Corollary 8 / `cor4`) live in
`Papers/arxiv-2407.03675/PorosityCarleson.lean`.

## Main declarations

- `Cube.dyadicHitZero`: the restricted hit subfamily $\mathcal{D}_0(R, E) =
  \{Q \in \mathcal{D}(R, E) : |Q| \le |M|\}$.
- `WeakPorosityCondI`, `WeakPorosityCondII`, `WeakPorosityCondIII`: the three dyadic covering
  conditions for weak porosity (Theorem 6).
- `weakPorosityCondI_iff_II`, `weakPorosityCondII_iff_III`, `weakPorosityCondI_iff_III`: exact
  constant-preserving equivalences among conditions (i)–(iii) (Remark 3).
- `isWeaklyPorous_iff_condI`, `isWeaklyPorous_iff_condII`, `isWeaklyPorous_iff_condIII`,
  `isWeaklyPorous_dyadic_equiv`: **Theorem 6** (`t_main`).

## Source correspondence

- `main.tex` (`arXiv:2407.03675v1`, Sections 1.4 and 2.4:
  Theorem 6 / `\label{t_main}` and Remark 3).

## Formalization notes

See `README.md#formalization-notes`: `WeakPorosityCondI` restricts to cubes meeting $E$ and
carries $|\overline{E}| = 0$, while `WeakPorosityCondII` and `WeakPorosityCondIII` require genuine
summability (which already implies $|\overline{E}| = 0$).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2407_03675

section DyadicHitZeroAndIdentities

variable {d : ℕ} [NeZero d]

/-- The subfamily $\mathcal{D}_0(R, E) = \{Q \in \mathcal{D}(R, E) : |Q| \le |M|\}$ of hit dyadic
subcubes of $R$ with volume at most $|M|$. -/
def Cube.dyadicHitZero (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) (M : Cube d) :
    Set (Cube d) :=
  {Q ∈ R.dyadicHit E | Q.vol ≤ M.vol}

lemma Cube.dyadicHitZero_def (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) (M : Cube d) :
    R.dyadicHitZero E M = {Q ∈ R.dyadicHit E | Q.vol ≤ M.vol} :=
  rfl

@[simp, grind =]
lemma Cube.mem_dyadicHitZero {R M Q : Cube d} {E : Set (EuclideanSpace ℝ (Fin d))} :
    Q ∈ R.dyadicHitZero E M ↔ Q ∈ R.dyadicHit E ∧ Q.vol ≤ M.vol :=
  Iff.rfl

lemma Cube.dyadicHitZero_congr_largestFree {R M₁ M₂ : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : R.IsLargestFreeCube E M₁) (h₂ : R.IsLargestFreeCube E M₂) :
    R.dyadicHitZero E M₁ = R.dyadicHitZero E M₂ := by
  ext Q
  simp only [Cube.mem_dyadicHitZero, Cube.vol_eq_of_isLargestFreeCube h₁ h₂]

lemma Cube.countable_dyadicHitZero (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) (M : Cube d) :
    (R.dyadicHitZero E M).Countable :=
  (R.countable_dyadicHit E).mono fun _ h ↦ h.1

private lemma two_sqrt_pos : (0 : ℝ) < 2 * √(d : ℝ) := by
  have hd : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  positivity

private lemma sqrt_ge_one : (1 : ℝ) ≤ √(d : ℝ) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  simpa using Real.sqrt_le_sqrt hd

omit [NeZero d] in
private lemma measurable_logb_div_infDist (c : ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (c / Metric.infDist x s) :=
  (Real.measurable_log.comp (measurable_const.div
    (Metric.continuous_infDist_pt s).measurable)).div_const (Real.log 2)

omit [NeZero d] in
private lemma infDist_pos_of_notMem_closure {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE_ne : E.Nonempty) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closure E) :
    0 < Metric.infDist x E := by
  simpa [Metric.infDist_closure] using (isClosed_closure.notMem_iff_infDist_pos hE_ne.closure).mp hx

private lemma summable_iff_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Summable f ↔ ∑' x, ENNReal.ofReal (f x) ≠ ⊤ := by
  rw [show (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ (Real.toNNReal (f x) : ℝ≥0∞) from rfl,
    ENNReal.tsum_coe_ne_top_iff_summable]
  exact ⟨fun h ↦ h.toNNReal,
    fun h ↦ (NNReal.summable_coe.mpr h).congr fun x ↦ Real.coe_toNNReal (f x) (hf x)⟩

omit [NeZero d] in
lemma side_le_of_mem_dyadicDecomp {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp) :
    Q.side ≤ R.side :=
  (Cube.side_eq_of_mem_dyadicDecomp hQ).symm ▸ div_le_self R.side_pos.le (one_le_pow₀ one_le_two)

lemma mem_dyadicDecomp_of_subset {R P Q : Cube d}
    (hP : P ∈ R.dyadicDecomp) (hQ : Q ∈ R.dyadicDecomp)
    (hQP : (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ P) : Q ∈ P.dyadicDecomp := by
  obtain ⟨k₀, hk₀⟩ := Cube.mem_dyadicLevel_dyadicLevelOf hP
  obtain ⟨k₁, hk₁⟩ := Cube.mem_dyadicLevel_dyadicLevelOf hQ
  let j₀ := R.dyadicLevelOf P; let j₁ := R.dyadicLevelOf Q; let m := j₁ - j₀
  have hj₁ : j₀ + m = j₁ := Nat.add_sub_of_le (Cube.dyadicLevelOf_le_of_subset hQ hP hQP)
  have hs₁ : 0 < R.side / 2 ^ j₁ := div_pos R.side_pos (pow_pos zero_lt_two j₁)
  have hs_rel : R.side / 2 ^ j₀ = (2 : ℝ) ^ m * (R.side / 2 ^ j₁) := by
    rw [show (2 : ℝ) ^ j₁ = (2 : ℝ) ^ j₀ * (2 : ℝ) ^ m by rw [← pow_add, hj₁]]; field_simp
  have hb : ∀ i : Fin d,
      (k₀ i : ℕ) * 2 ^ m ≤ (k₁ i : ℕ) ∧ (k₁ i : ℕ) < ((k₀ i : ℕ) + 1) * 2 ^ m := fun i ↦ by
    have hci := Cube.mem_coe_iff.mp (hQP Q.center_mem) i; rw [← hk₀, ← hk₁] at hci
    simp only [Cube.center_apply, Cube.subcube_origin, Cube.subcube_side] at hci
    have hlo : (k₀ i : ℝ) * (2 : ℝ) ^ m ≤ (k₁ i : ℝ) + 1 / 2 :=
      le_of_mul_le_mul_right (by rw [mul_assoc, ← hs_rel]; linarith [hci.1]) hs₁
    have hhi : (k₁ i : ℝ) + 1 / 2 < ((k₀ i : ℝ) + 1) * (2 : ℝ) ^ m :=
      lt_of_mul_lt_mul_right (by rw [mul_assoc, ← hs_rel]; linarith [hci.2]) hs₁.le
    constructor <;> by_contra hbad <;> push Not at hbad
    · have : ((k₁ i : ℕ) : ℝ) + 1 ≤ ((k₀ i : ℕ) : ℝ) * (2 : ℝ) ^ m := by exact_mod_cast hbad
      linarith
    · have : (((k₀ i : ℕ) : ℝ) + 1) * (2 : ℝ) ^ m ≤ ((k₁ i : ℕ) : ℝ) := by exact_mod_cast hbad
      linarith
  let k' : Fin d → Fin (2 ^ m) := fun i ↦ ⟨(k₁ i : ℕ) - (k₀ i : ℕ) * 2 ^ m,
    Nat.sub_lt_left_of_lt_add (hb i).1 (by linarith [(hb i).2])⟩
  refine Cube.mem_dyadicDecomp_iff.mpr ⟨m, k', ?_⟩; rw [← hk₀, ← hk₁]; ext i
  · simp only [Cube.subcube_origin, Cube.subcube_side]
    have hcast : ((k' i : ℕ) : ℝ) = (k₁ i : ℝ) - (k₀ i : ℝ) * (2 : ℝ) ^ m := by
      change (((k₁ i : ℕ) - (k₀ i : ℕ) * 2 ^ m : ℕ) : ℝ) = _
      rw [Nat.cast_sub (hb i).1, Nat.cast_mul, Nat.cast_pow]; simp
    rw [show (R.side / 2 ^ j₀) / 2 ^ m = R.side / 2 ^ j₁ by rw [div_div, ← pow_add, hj₁],
      hcast, sub_mul, mul_assoc, hs_rel]; ring
  · simp only [Cube.subcube_side, div_div, ← pow_add]
    change R.side / 2 ^ (j₀ + m) = R.side / 2 ^ j₁; rw [hj₁]

private lemma cube_interior_subset (Q : Cube d) :
    (⋂ i : Fin d, {z : EuclideanSpace ℝ (Fin d) | z i ∈ Ioo (Q.origin i) (Q.origin i + Q.side)})
      ⊆ interior (Q : Set (EuclideanSpace ℝ (Fin d))) :=
  interior_maximal (fun z hz i ↦ by
    have hzi := (mem_iInter.mp hz i : z i ∈ Ioo _ _)
    exact ⟨hzi.1.le, hzi.2⟩)
    (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i))

private lemma volume_frontier_cube_eq_zero (Q : Cube d) :
    volume (frontier (Q : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | ∀ i : Fin d, Q.origin i ≤ z i ∧ z i ≤ Q.origin i + Q.side}
  have hB_closed : IsClosed B := by
    have heq : B = ⋂ i : Fin d, {z | z i ∈ Icc (Q.origin i) (Q.origin i + Q.side)} := by
      ext z; simp [B, mem_Icc]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  have hcl_sub : closure (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ B :=
    closure_minimal (fun z hz i ↦ ⟨(Cube.mem_coe_iff.mp hz i).1,
      (Cube.mem_coe_iff.mp hz i).2.le⟩) hB_closed
  have hfr_sub : frontier (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ i : Fin d, ({z | z i = Q.origin i} ∪ {z | z i = Q.origin i + Q.side}) := by
    intro z hz
    have hzB := hcl_sub hz.1
    rw [mem_iUnion]
    by_contra hnone
    push Not at hnone
    apply hz.2
    apply cube_interior_subset Q
    rw [mem_iInter]
    intro i
    have hi := hnone i
    simp only [mem_union, mem_ofPred_eq, not_or] at hi
    exact ⟨lt_of_le_of_ne (hzB i).1 (Ne.symm hi.1), lt_of_le_of_ne (hzB i).2 hi.2⟩
  refine measure_mono_null hfr_sub (measure_iUnion_null fun i ↦ ?_)
  have hyp : ∀ c : ℝ, volume {z : EuclideanSpace ℝ (Fin d) | z i = c} = 0 := fun c ↦ by
    have hm : MeasurableSet {y : Fin d → ℝ | y i = c} :=
      (measurableSet_singleton c).preimage (measurable_pi_apply i)
    rw [← show e ⁻¹' {y : Fin d → ℝ | y i = c} =
        {z : EuclideanSpace ℝ (Fin d) | z i = c} from rfl,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
        hm.nullMeasurableSet, volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin d ↦ (volume : Measure ℝ)) i c
  exact measure_union_null (hyp _) (hyp _)

lemma volume_closure_eq_zero_of_forall_summable_dyadicHit
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hsum : ∀ R : Cube d, Summable (fun Q : R.dyadicHit E ↦ Q.1.vol)) :
    volume (closure E) = 0 := by
  classical
  let unitAt (m : Fin d → ℤ) : Cube d :=
    { origin := fun i ↦ (m i : ℝ), side := 1, side_pos := zero_lt_one }
  have huniv : (univ : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ m : Fin d → ℤ, (unitAt m : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [mem_univ, mem_iUnion, true_iff]
    refine ⟨fun i ↦ ⌊x i⌋, fun i ↦ ?_⟩
    change (⌊x i⌋ : ℝ) ≤ x i ∧ x i < (⌊x i⌋ : ℝ) + 1
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  rw [show closure E = ⋃ m : Fin d → ℤ,
      closure E ∩ (unitAt m : Set (EuclideanSpace ℝ (Fin d))) by
    rw [← inter_iUnion, ← huniv, inter_univ]]
  refine measure_iUnion_null fun m ↦ ?_
  set R : Cube d := unitAt m
  by_contra hpos
  have hlt_top : volume (closure E ∩ (R : Set (EuclideanSpace ℝ (Fin d)))) < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt R.volume_ne_top.lt_top
  let ε : ℝ := (volume (closure E ∩ (R : Set (EuclideanSpace ℝ (Fin d))))).toReal
  have hε_pos : 0 < ε := ENNReal.toReal_pos hpos hlt_top.ne
  let Fj (j : ℕ) : Finset (Cube d) :=
    (R.dyadicLevelFinset j).filter fun Q ↦ ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty
  have hlevel_lb : ∀ j : ℕ, ε ≤ ∑ Q ∈ Fj j, Q.vol := fun j ↦ by
    let Nset : Set (EuclideanSpace ℝ (Fin d)) :=
      ⋃ Q ∈ R.dyadicLevelFinset j, frontier (Q : Set (EuclideanSpace ℝ (Fin d)))
    have hN_null : volume Nset = 0 :=
      (measure_biUnion_null_iff (R.dyadicLevelFinset j).countable_toSet).mpr
        fun Q _ ↦ volume_frontier_cube_eq_zero Q
    have hcov : closure E ∩ (R : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (⋃ Q ∈ Fj j, (Q : Set (EuclideanSpace ℝ (Fin d)))) ∪ Nset := by
      rintro x ⟨hxcl, hxR⟩
      let Q := R.subcube j (R.dyadicIndex j x)
      have hQL : Q ∈ R.dyadicLevelFinset j := (R.mem_dyadicLevelFinset j Q).mpr ⟨_, rfl⟩
      have hxQ : x ∈ (Q : Set (EuclideanSpace ℝ (Fin d))) := R.mem_subcube_dyadicIndex j hxR
      by_cases hxint : x ∈ interior (Q : Set (EuclideanSpace ℝ (Fin d)))
      · refine .inl (mem_biUnion (Finset.mem_filter.mpr ⟨hQL, ?_⟩) hxQ)
        obtain ⟨e, he_int, heE⟩ := mem_closure_iff_nhds.mp hxcl
          (interior (Q : Set (EuclideanSpace ℝ (Fin d)))) (isOpen_interior.mem_nhds hxint)
        exact ⟨e, interior_subset he_int, heE⟩
      · exact .inr (mem_biUnion hQL ⟨subset_closure hxQ, hxint⟩)
    have hmeas_le : volume (closure E ∩ (R : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ∑ Q ∈ Fj j, volume (Q : Set (EuclideanSpace ℝ (Fin d))) := by
      calc volume (closure E ∩ (R : Set (EuclideanSpace ℝ (Fin d))))
        _ ≤ volume ((⋃ Q ∈ Fj j, (Q : Set (EuclideanSpace ℝ (Fin d)))) ∪ Nset) :=
            measure_mono hcov
        _ ≤ volume (⋃ Q ∈ Fj j, (Q : Set (EuclideanSpace ℝ (Fin d)))) + volume Nset :=
            measure_union_le _ _
        _ = volume (⋃ Q ∈ Fj j, (Q : Set (EuclideanSpace ℝ (Fin d)))) := by rw [hN_null, add_zero]
        _ ≤ ∑ Q ∈ Fj j, volume (Q : Set (EuclideanSpace ℝ (Fin d))) :=
            measure_biUnion_finset_le _ _
    simp_rw [Cube.volume_eq] at hmeas_le
    rw [← ENNReal.ofReal_sum_of_nonneg fun Q _ ↦ Q.vol_pos.le,
      ← ENNReal.ofReal_toReal hlt_top.ne] at hmeas_le
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun Q _ ↦ Q.vol_pos.le)).mp hmeas_le
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑' Q : R.dyadicHit E, Q.1.vol) / ε)
  let FjSub (j : ℕ) : Finset (R.dyadicHit E) :=
    (Fj j).attach.map
      ⟨fun (Q : ↥(Fj j)) ↦
        let hQ : Q.1 ∈ R.dyadicLevelFinset j ∧
            ((Q.1 : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty :=
          Finset.mem_filter.mp Q.2
        ⟨Q.1, Cube.mem_dyadicDecomp_iff.mpr ⟨j, (R.mem_dyadicLevelFinset j Q.1).mp hQ.1⟩, hQ.2⟩,
       fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hdisj_sub : (Finset.range N : Set ℕ).PairwiseDisjoint FjSub := by
    intro j₁ _ j₂ _ hne
    change Disjoint (FjSub j₁) (FjSub j₂)
    rw [Finset.disjoint_left]
    intro Q h1 h2
    obtain ⟨a₁, _, ha₁⟩ := Finset.mem_map.mp h1
    obtain ⟨a₂, _, ha₂⟩ := Finset.mem_map.mp h2
    have hL₁ : R.dyadicLevelOf Q.1 = j₁ := by
      rcases (R.mem_dyadicLevelFinset j₁ a₁.1).mp (Finset.mem_filter.mp a₁.2).1 with ⟨k₁, hk₁⟩
      rw [show Q.1 = a₁.1 from congrArg (fun q : R.dyadicHit E ↦ q.1) ha₁.symm, ← hk₁]
      exact R.dyadicLevelOf_subcube j₁ k₁
    have hL₂ : R.dyadicLevelOf Q.1 = j₂ := by
      rcases (R.mem_dyadicLevelFinset j₂ a₂.1).mp (Finset.mem_filter.mp a₂.2).1 with ⟨k₂, hk₂⟩
      rw [show Q.1 = a₂.1 from congrArg (fun q : R.dyadicHit E ↦ q.1) ha₂.symm, ← hk₂]
      exact R.dyadicLevelOf_subcube j₂ k₂
    exact hne (hL₁.symm.trans hL₂)
  let S : Finset (R.dyadicHit E) := (Finset.range N).biUnion FjSub
  have hS_sum : (N : ℝ) * ε ≤ ∑ Q ∈ S, Q.1.vol := by
    rw [Finset.sum_biUnion hdisj_sub]
    calc (N : ℝ) * ε = ∑ _j ∈ Finset.range N, ε := by simp
      _ ≤ ∑ j ∈ Finset.range N, ∑ Q ∈ Fj j, Q.vol :=
          Finset.sum_le_sum fun j _ ↦ hlevel_lb j
      _ = ∑ j ∈ Finset.range N, ∑ Q ∈ FjSub j, Q.1.vol := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_map]
          exact (Finset.sum_attach (Fj j) (fun Q ↦ Q.vol)).symm
  have hS_le : ∑ Q ∈ S, Q.1.vol ≤ ∑' Q : R.dyadicHit E, Q.1.vol :=
    (hsum R).sum_le_tsum S fun Q _ ↦ Q.1.vol_pos.le
  have hN_mul : ∑' Q : R.dyadicHit E, Q.1.vol < (N : ℝ) * ε :=
    (div_lt_iff₀ hε_pos).mp hN
  linarith

private lemma mem_dyadicHitZero_iff_level {R M Q : Cube d} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hM : R.IsLargestFreeCube E M) (hQ : Q ∈ R.dyadicHit E) :
    Q ∈ R.dyadicHitZero E M ↔ R.dyadicLevelOf M ≤ R.dyadicLevelOf Q := by
  rw [Cube.mem_dyadicHitZero, and_iff_right hQ, Cube.vol_def, Cube.vol_def,
    pow_le_pow_iff_left₀ Q.side_pos.le M.side_pos.le (NeZero.ne d),
    Cube.side_eq_of_mem_dyadicDecomp hQ.1, Cube.side_eq_of_mem_dyadicDecomp hM.1,
    div_le_div_iff₀ (pow_pos zero_lt_two _) (pow_pos zero_lt_two _),
    mul_le_mul_iff_right₀ R.side_pos,
    pow_le_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)]

lemma summable_dyadicHit_iff_dyadicHitZero (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} {M : Cube d} (hM : R.IsLargestFreeCube E M) :
    (Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) ↔
      Summable (fun Q : R.dyadicHitZero E M ↦ Q.1.vol)) ∧
    (Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) →
      ∑' Q : R.dyadicHit E, Q.1.vol =
        Real.logb 2 (R.side / M.side) * R.vol + ∑' Q : R.dyadicHitZero E M, Q.1.vol) := by
  classical
  let j₀ := R.dyadicLevelOf M
  let mkHit (j : Fin j₀) (Q : ↥(R.dyadicLevelFinset j.1)) : R.dyadicHit E :=
    ⟨Q.1, Cube.mem_dyadicDecomp_iff.mpr ⟨j.1, (R.mem_dyadicLevelFinset j.1 Q.1).mp Q.2⟩, by
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
      have hQD := Cube.mem_dyadicDecomp_iff.mpr ⟨j.1, (R.mem_dyadicLevelFinset j.1 Q.1).mp Q.2⟩
      have hside := hM.2.2 Q.1 hQD hnot
      rw [Cube.side_eq_of_mem_dyadicDecomp hQD, Cube.side_eq_of_mem_dyadicDecomp hM.1,
        show R.dyadicLevelOf Q.1 = j.1 from by
          rcases (R.mem_dyadicLevelFinset j.1 Q.1).mp Q.2 with ⟨k, hk⟩
          rw [← hk]; exact R.dyadicLevelOf_subcube j.1 k] at hside
      have hpow : (2 : ℝ) ^ j₀ ≤ (2 : ℝ) ^ j.1 := by
        have := div_le_div_iff₀ (pow_pos zero_lt_two j.1) (pow_pos zero_lt_two j₀) |>.mp hside
        exact le_of_mul_le_mul_left this R.side_pos
      have hj_le : j₀ ≤ j.1 := (pow_le_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).mp
        (by exact_mod_cast hpow)
      omega⟩
  let levelSub (j : Fin j₀) : Finset (R.dyadicHit E) :=
    (R.dyadicLevelFinset j.1).attach.map
      ⟨mkHit j, fun _ _ h ↦ Subtype.ext (congrArg (fun q : R.dyadicHit E ↦ q.1) h)⟩
  let s_lt : Finset (R.dyadicHit E) := Finset.univ.biUnion levelSub
  have hs_lt_mem : ∀ Q : R.dyadicHit E, Q ∈ s_lt ↔ R.dyadicLevelOf Q.1 < j₀ := fun Q ↦ by
    constructor
    · intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hj
      rcases (R.mem_dyadicLevelFinset j.1 a.1).mp a.2 with ⟨k, hk⟩
      have heq : R.dyadicLevelOf Q.1 = j.1 := by
        rw [show Q.1 = a.1 from congrArg (fun q : R.dyadicHit E ↦ q.1) ha.symm, ← hk]
        exact R.dyadicLevelOf_subcube j.1 k
      rw [heq]; exact j.2
    · intro hlt
      exact Finset.mem_biUnion.mpr ⟨⟨R.dyadicLevelOf Q.1, hlt⟩, Finset.mem_univ _,
        Finset.mem_map.mpr ⟨⟨Q.1, (R.mem_dyadicLevelFinset _ _).mpr
          (Cube.mem_dyadicLevel_dyadicLevelOf Q.2.1)⟩, Finset.mem_attach _ _,
          Subtype.ext rfl⟩⟩
  let eCompl : (↥(s_lt : Set (R.dyadicHit E))ᶜ) ≃ R.dyadicHitZero E M :=
    { toFun := fun Q ↦ ⟨Q.1.1, (mem_dyadicHitZero_iff_level hM Q.1.2).mpr
        (not_lt.mp fun hlt ↦ Q.2 ((hs_lt_mem Q.1).mpr hlt))⟩
      invFun := fun Q ↦ ⟨⟨Q.1, Q.2.1⟩, fun hmem ↦
        (not_le.mpr ((hs_lt_mem ⟨Q.1, Q.2.1⟩).mp hmem))
          ((mem_dyadicHitZero_iff_level hM Q.2.1).mp Q.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdisj : ((Finset.univ : Finset (Fin j₀)) : Set (Fin j₀)).PairwiseDisjoint levelSub := by
    intro j₁ _ j₂ _ hne
    change Disjoint (levelSub j₁) (levelSub j₂)
    rw [Finset.disjoint_left]
    intro Q h1 h2
    obtain ⟨a₁, _, ha₁⟩ := Finset.mem_map.mp h1
    obtain ⟨a₂, _, ha₂⟩ := Finset.mem_map.mp h2
    have hL₁ : R.dyadicLevelOf Q.1 = j₁.1 := by
      rcases (R.mem_dyadicLevelFinset j₁.1 a₁.1).mp a₁.2 with ⟨k₁, hk₁⟩
      rw [show Q.1 = a₁.1 from congrArg (fun q : R.dyadicHit E ↦ q.1) ha₁.symm, ← hk₁]
      exact R.dyadicLevelOf_subcube j₁.1 k₁
    have hL₂ : R.dyadicLevelOf Q.1 = j₂.1 := by
      rcases (R.mem_dyadicLevelFinset j₂.1 a₂.1).mp a₂.2 with ⟨k₂, hk₂⟩
      rw [show Q.1 = a₂.1 from congrArg (fun q : R.dyadicHit E ↦ q.1) ha₂.symm, ← hk₂]
      exact R.dyadicLevelOf_subcube j₂.1 k₂
    exact hne (Fin.ext (hL₁.symm.trans hL₂))
  have hs_sum : ∑ Q ∈ s_lt, Q.1.vol = Real.logb 2 (R.side / M.side) * R.vol := by
    rw [show s_lt = Finset.univ.biUnion levelSub from rfl,
      Finset.sum_biUnion hdisj]
    have hsub : ∀ j : Fin j₀, ∑ Q ∈ levelSub j, Q.1.vol = R.vol := fun j ↦ by
      rw [Finset.sum_map]
      trans ∑ x ∈ (R.dyadicLevelFinset j.1).attach, x.1.vol
      · exact Finset.sum_congr rfl fun _ _ ↦ rfl
      · rw [Finset.sum_attach (R.dyadicLevelFinset j.1) (fun Q ↦ Q.vol)]
        exact R.sum_vol_dyadicLevel j.1
    rw [Finset.sum_congr rfl fun j _ ↦ hsub j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Cube.side_eq_of_mem_dyadicDecomp hM.1, show R.side / (R.side / 2 ^ j₀) = (2 : ℝ) ^ j₀ by
      field_simp [R.side_pos.ne'], Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have heq_f : (fun Q : R.dyadicHitZero E M ↦ Q.1.vol) ∘ eCompl =
      fun Q : ↥(s_lt : Set (R.dyadicHit E))ᶜ ↦ Q.1.1.vol := rfl
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [← s_lt.summable_compl_iff, ← eCompl.summable_iff]
    rfl
  · rw [← h.sum_add_tsum_compl (s := s_lt), hs_sum,
      ← eCompl.tsum_eq (fun Q : R.dyadicHitZero E M ↦ Q.1.vol)]
    rfl

private lemma summable_maximalFree_entropy_iff_dyadicHitZero (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_vol : volume (closure E) = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    {M : Cube d} (hM : R.IsLargestFreeCube E M) :
    (Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ↔
      Summable (fun Q : R.dyadicHitZero E M ↦ Q.1.vol)) ∧
    (Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) →
      ∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side) =
        Real.logb 2 (1 / M.side) * R.vol + ∑' Q : R.dyadicHitZero E M, Q.1.vol) := by
  have hvol_sum : Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol) := by
    rw [summable_iff_tsum_ofReal_ne_top fun Q' ↦ Q'.1.vol_pos.le]
    simp_rw [← Cube.volume_eq]
    rw [R.tsum_volume_maximalFree hRE hE_vol]
    exact R.volume_ne_top
  have htsum_vol : ∑' Q' : R.maximalFree E, Q'.1.vol = R.vol := by
    have h1 := R.tsum_volume_maximalFree hRE hE_vol
    simp_rw [Cube.volume_eq] at h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun Q' ↦ Q'.1.vol_pos.le) hvol_sum] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun Q' ↦ Q'.1.vol_pos.le) R.vol_pos.le).mp h1
  have hsplit : (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side)) =
      fun Q' ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side) + Q'.1.vol * Real.logb 2 R.side := by
    ext Q'
    rw [Real.logb_div R.side_pos.ne' Q'.1.side_pos.ne',
      Real.logb_div one_ne_zero Q'.1.side_pos.ne', Real.logb_one]
    ring
  have hscaled_iff : Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ↔
      Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side)) := by
    rw [hsplit]
    have hcs := hvol_sum.mul_right (Real.logb 2 R.side)
    exact ⟨fun h ↦ h.add hcs, fun h ↦ by simpa using h.sub hcs⟩
  have hsplit_dy := summable_dyadicHit_iff_dyadicHitZero R hM
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [hscaled_iff, ← summable_dyadicHit_vol_iff R hE_vol, hsplit_dy.1]
  · have h_scaled := hscaled_iff.mp h
    have h_dy : Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) :=
      (summable_dyadicHit_vol_iff R hE_vol).mpr h_scaled
    have hid := summation_identity_real R hE_vol h_dy
    rw [hsplit, h.tsum_add (hvol_sum.mul_right (Real.logb 2 R.side)), tsum_mul_right, htsum_vol,
      hsplit_dy.2 h_dy] at hid
    have hlog : Real.logb 2 (1 / M.side) = Real.logb 2 (R.side / M.side) - Real.logb 2 R.side := by
      rw [Real.logb_div R.side_pos.ne' M.side_pos.ne',
        Real.logb_div one_ne_zero M.side_pos.ne', Real.logb_one]; ring
    rw [hlog]; linarith

end DyadicHitZeroAndIdentities

/-! ### Theorem 6 (`t_main`) and Remark 3: Dyadic Characterizations of Weak Porosity -/

section DyadicWeakPorosityEquiv

variable {d : ℕ} [NeZero d]

/-- First dyadic covering condition for weak porosity: $E$ is nonempty with $|\overline{E}| = 0$,
and for every cube $R$ meeting $E$, $\sum_{Q' \in \mathcal{F}(R, E)} |Q'| \log_2(1/\ell(Q')) \le
(\log_2(1/\ell(M(R))) + C) |R|$. -/
def WeakPorosityCondI (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  E.Nonempty ∧ volume (closure E) = 0 ∧
    ∀ R : Cube d, ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty →
      ∃ M : Cube d, R.IsLargestFreeCube E M ∧
        Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ∧
        (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤
          (Real.logb 2 (1 / M.side) + C) * R.vol

/-- Second dyadic covering condition for weak porosity: $E$ is nonempty, and for every cube $R$,
$\sum_{Q \in \mathcal{D}(R, E)} |Q| \le (\log_2(\ell(R)/\ell(M(R))) + C) |R|$. -/
def WeakPorosityCondII (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  E.Nonempty ∧ ∀ R : Cube d,
    ∃ M : Cube d, R.IsLargestFreeCube E M ∧
      Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) ∧
      (∑' Q : R.dyadicHit E, Q.1.vol) ≤
        (Real.logb 2 (R.side / M.side) + C) * R.vol

/-- Third dyadic covering condition for weak porosity: $E$ is nonempty, and for every cube $R$,
$\sum_{Q \in \mathcal{D}_0(R, E)} |Q| \le C |R|$. -/
def WeakPorosityCondIII (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  E.Nonempty ∧ ∀ R : Cube d,
    ∃ M : Cube d, R.IsLargestFreeCube E M ∧
      Summable (fun Q : R.dyadicHitZero E M ↦ Q.1.vol) ∧
      (∑' Q : R.dyadicHitZero E M, Q.1.vol) ≤ C * R.vol

lemma weakPorosityCondI_def (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    WeakPorosityCondI E C =
      (E.Nonempty ∧ volume (closure E) = 0 ∧
        ∀ R : Cube d, ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty →
          ∃ M : Cube d, R.IsLargestFreeCube E M ∧
            Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ∧
            (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤
              (Real.logb 2 (1 / M.side) + C) * R.vol) :=
  rfl

@[simp, grind =]
lemma weakPorosityCondI_iff {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ} :
    WeakPorosityCondI E C ↔
      E.Nonempty ∧ volume (closure E) = 0 ∧
        ∀ R : Cube d, ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty →
          ∃ M : Cube d, R.IsLargestFreeCube E M ∧
            Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ∧
            (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤
              (Real.logb 2 (1 / M.side) + C) * R.vol :=
  Iff.rfl

lemma weakPorosityCondII_def (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    WeakPorosityCondII E C =
      (E.Nonempty ∧ ∀ R : Cube d,
        ∃ M : Cube d, R.IsLargestFreeCube E M ∧
          Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) ∧
          (∑' Q : R.dyadicHit E, Q.1.vol) ≤
            (Real.logb 2 (R.side / M.side) + C) * R.vol) :=
  rfl

@[simp, grind =]
lemma weakPorosityCondII_iff {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ} :
    WeakPorosityCondII E C ↔
      E.Nonempty ∧ ∀ R : Cube d,
        ∃ M : Cube d, R.IsLargestFreeCube E M ∧
          Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) ∧
          (∑' Q : R.dyadicHit E, Q.1.vol) ≤
            (Real.logb 2 (R.side / M.side) + C) * R.vol :=
  Iff.rfl

lemma weakPorosityCondIII_def (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    WeakPorosityCondIII E C =
      (E.Nonempty ∧ ∀ R : Cube d,
        ∃ M : Cube d, R.IsLargestFreeCube E M ∧
          Summable (fun Q : R.dyadicHitZero E M ↦ Q.1.vol) ∧
          (∑' Q : R.dyadicHitZero E M, Q.1.vol) ≤ C * R.vol) :=
  rfl

@[simp, grind =]
lemma weakPorosityCondIII_iff {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ} :
    WeakPorosityCondIII E C ↔
      E.Nonempty ∧ ∀ R : Cube d,
        ∃ M : Cube d, R.IsLargestFreeCube E M ∧
          Summable (fun Q : R.dyadicHitZero E M ↦ Q.1.vol) ∧
          (∑' Q : R.dyadicHitZero E M, Q.1.vol) ≤ C * R.vol :=
  Iff.rfl

/-- `WeakPorosityCondII E C` and `WeakPorosityCondIII E C` are equivalent with the exact same
constant $C$. -/
theorem weakPorosityCondII_iff_III (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    WeakPorosityCondII E C ↔ WeakPorosityCondIII E C := by
  refine ⟨fun ⟨hE, h⟩ ↦ ⟨hE, fun R ↦ ?_⟩, fun ⟨hE, h⟩ ↦ ⟨hE, fun R ↦ ?_⟩⟩
  · obtain ⟨M, hM, hsum, hle⟩ := h R
    have hsp := summable_dyadicHit_iff_dyadicHitZero R hM
    refine ⟨M, hM, hsp.1.mp hsum, ?_⟩
    rw [hsp.2 hsum] at hle
    linarith
  · obtain ⟨M, hM, hsum, hle⟩ := h R
    have hsp := summable_dyadicHit_iff_dyadicHitZero R hM
    have hsum' := hsp.1.mpr hsum
    refine ⟨M, hM, hsum', ?_⟩
    rw [hsp.2 hsum']
    linarith

private lemma pos_const_of_weakPorosityCondIII {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (h : WeakPorosityCondIII E C) : 0 < C := by
  obtain ⟨⟨e, he⟩, hR⟩ := h
  let R : Cube d := { origin := fun i ↦ e i, side := 1, side_pos := zero_lt_one }
  have heR : e ∈ (R : Set (EuclideanSpace ℝ (Fin d))) := fun i ↦ by
    change e i ≤ e i ∧ e i < e i + 1; exact ⟨le_rfl, by linarith⟩
  obtain ⟨M, hM, hsum, hle⟩ := hR R
  let j₀ := R.dyadicLevelOf M
  let Q₀ := R.subcube j₀ (R.dyadicIndex j₀ e)
  have hQ₀_D : Q₀ ∈ R.dyadicDecomp := R.subcube_mem_dyadicDecomp j₀ _
  have hQ₀_hit : Q₀ ∈ R.dyadicHit E := ⟨hQ₀_D, e, R.mem_subcube_dyadicIndex j₀ heR, he⟩
  have hQ₀_vol : Q₀.vol = M.vol := by
    rw [Cube.vol_def, Cube.vol_def, Cube.side_eq_of_mem_dyadicDecomp hQ₀_D,
      Cube.side_eq_of_mem_dyadicDecomp hM.1, R.dyadicLevelOf_subcube]
  have hQ₀_mem : Q₀ ∈ R.dyadicHitZero E M := ⟨hQ₀_hit, hQ₀_vol.le⟩
  have hpos_term : 0 < ∑' Q : R.dyadicHitZero E M, Q.1.vol :=
    lt_of_lt_of_le Q₀.vol_pos
      (hsum.le_tsum ⟨Q₀, hQ₀_mem⟩ fun Q _ ↦ Q.1.vol_pos.le)
  have hC_vol : 0 < C * R.vol := hpos_term.trans_le hle
  exact (mul_pos_iff_of_pos_right R.vol_pos).mp hC_vol

/-- `WeakPorosityCondI E C` and `WeakPorosityCondIII E C` are equivalent with the exact same
constant $C$. -/
theorem weakPorosityCondI_iff_III (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    WeakPorosityCondI E C ↔ WeakPorosityCondIII E C := by
  constructor
  · rintro ⟨hE_ne, hE_vol, h⟩
    have hC_pos : 0 < C := by
      obtain ⟨e, he⟩ := hE_ne
      let R : Cube d := { origin := fun i ↦ e i, side := 1, side_pos := zero_lt_one }
      have hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty :=
        ⟨e, fun _ ↦ ⟨le_rfl, by linarith⟩, he⟩
      obtain ⟨M, hM, hsum, hle⟩ := h R hRE
      have hsp := summable_maximalFree_entropy_iff_dyadicHitZero R hE_vol hRE hM
      have hsum0 := hsp.1.mp hsum
      have heq := hsp.2 hsum
      let Q₀ := R.subcube (R.dyadicLevelOf M) (R.dyadicIndex (R.dyadicLevelOf M) e)
      have hQ₀_hit : Q₀ ∈ R.dyadicHit E :=
        ⟨R.subcube_mem_dyadicDecomp _ _, e,
          R.mem_subcube_dyadicIndex _ (fun _ ↦ ⟨le_rfl, by linarith⟩), he⟩
      have hQ₀_mem : Q₀ ∈ R.dyadicHitZero E M := ⟨hQ₀_hit, by
        rw [Cube.vol_def, Cube.vol_def, Cube.side_eq_of_mem_dyadicDecomp hQ₀_hit.1,
          Cube.side_eq_of_mem_dyadicDecomp hM.1, R.dyadicLevelOf_subcube]⟩
      have hpos : 0 < ∑' Q : R.dyadicHitZero E M, Q.1.vol :=
        lt_of_lt_of_le Q₀.vol_pos (hsum0.le_tsum ⟨Q₀, hQ₀_mem⟩ fun Q _ ↦ Q.1.vol_pos.le)
      have hC_vol : 0 < C * R.vol := by linarith
      exact (mul_pos_iff_of_pos_right R.vol_pos).mp hC_vol
    refine ⟨hE_ne, fun R ↦ ?_⟩
    by_cases hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty
    · obtain ⟨M, hM, hsum, hle⟩ := h R hRE
      have hsp := summable_maximalFree_entropy_iff_dyadicHitZero R hE_vol hRE hM
      refine ⟨M, hM, hsp.1.mp hsum, ?_⟩
      rw [hsp.2 hsum] at hle
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hRE
      have hRdisj : Disjoint (R : Set (EuclideanSpace ℝ (Fin d))) E :=
        Set.disjoint_iff_inter_eq_empty.mpr hRE
      have hM : R.IsLargestFreeCube E R :=
        ⟨R.self_mem_dyadicDecomp, hRdisj, fun Q hQD _ ↦ side_le_of_mem_dyadicDecomp hQD⟩
      have h_empty : IsEmpty (R.dyadicHitZero E R) := ⟨fun Q ↦ by
        obtain ⟨x, hxQ, hxE⟩ := Q.2.1.2
        exact Set.disjoint_left.mp hRdisj (Cube.subset_of_mem_dyadicDecomp Q.2.1.1 hxQ) hxE⟩
      refine ⟨R, hM, summable_empty, ?_⟩
      rw [tsum_empty]
      exact mul_nonneg hC_pos.le R.vol_pos.le
  · intro hIII
    have hII := (weakPorosityCondII_iff_III E C).mpr hIII
    have hE_vol : volume (closure E) = 0 :=
      volume_closure_eq_zero_of_forall_summable_dyadicHit fun R ↦ (hII.2 R).choose_spec.2.1
    refine ⟨hIII.1, hE_vol, fun R hRE ↦ ?_⟩
    obtain ⟨M, hM, hsum0, hle0⟩ := hIII.2 R
    have hsp := summable_maximalFree_entropy_iff_dyadicHitZero R hE_vol hRE hM
    have hsum := hsp.1.mpr hsum0
    refine ⟨M, hM, hsum, ?_⟩
    rw [hsp.2 hsum]
    linarith

/-- `WeakPorosityCondI E C` and `WeakPorosityCondII E C` are equivalent with the exact same
constant $C$. -/
theorem weakPorosityCondI_iff_II (E : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    WeakPorosityCondI E C ↔ WeakPorosityCondII E C :=
  (weakPorosityCondI_iff_III E C).trans (weakPorosityCondII_iff_III E C).symm

/-- Every weakly porous set satisfies `WeakPorosityCondI E C` for some $C \in \mathbb{R}$. -/
theorem IsWeaklyPorous.weakPorosityCondI {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsWeaklyPorous E) : ∃ C : ℝ, WeakPorosityCondI E C := by
  obtain ⟨hE_ne, hE_vol, C_blo, hblo⟩ := hE.memBLOLogInvDist
  refine ⟨C_blo + entropyBoundConst d + essInfBoundConst d, hE_ne, hE_vol, fun R hRE ↦ ?_⟩
  obtain ⟨M, hM⟩ := R.isLargestFreeCube_of_volume_closure_eq_zero hE_vol
  obtain ⟨hint, havg⟩ := hblo R
  have hsum := (summable_maximalFree_entropy_iff_integrableOn R hE_vol hRE).mpr hint
  have hent := (abs_lt.mp (entropy_sum_dist_abs_lt R hE_vol hRE hint)).2
  have hess := (abs_lt.mp (largestFree_logb_sub_essInf_abs_lt R hE_vol hRE hM)).1
  have hint_le : ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))),
      Real.logb 2 (1 / Metric.infDist x E) ≤
      (essInf (fun x ↦ Real.logb 2 (1 / Metric.infDist x E))
        (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) + C_blo) * R.vol := by
    rw [setAverage_eq, Measure.real_def, R.toReal_volume_eq, smul_eq_mul] at havg
    calc ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), Real.logb 2 (1 / Metric.infDist x E)
      _ = R.vol * (R.vol⁻¹ * ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))),
            Real.logb 2 (1 / Metric.infDist x E)) := by
          rw [← mul_assoc, mul_inv_cancel₀ R.vol_ne_zero, one_mul]
      _ ≤ R.vol * (essInf _ _ + C_blo) := mul_le_mul_of_nonneg_left havg R.vol_pos.le
      _ = _ := mul_comm _ _
  have hess_mul : essInf (fun x ↦ Real.logb 2 (1 / Metric.infDist x E))
      (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) * R.vol <
      (Real.logb 2 (1 / M.side) + essInfBoundConst d) * R.vol :=
    mul_lt_mul_of_pos_right (by linarith) R.vol_pos
  refine ⟨M, hM, hsum, ?_⟩
  linarith [show (Real.logb 2 (1 / M.side) + (C_blo + entropyBoundConst d + essInfBoundConst d)) *
      R.vol = (Real.logb 2 (1 / M.side) + essInfBoundConst d) * R.vol +
      C_blo * R.vol + entropyBoundConst d * R.vol by ring]

private lemma le_essInf_of_ae_le_of_integrableOn {R : Cube d}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hint : IntegrableOn f (R : Set (EuclideanSpace ℝ (Fin d))) volume)
    (hL : ∀ᵐ x ∂(volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))), L ≤ f x) :
    L ≤ essInf f (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))
  refine le_essInf_of_ae_le L hL (IsCoboundedUnder.of_frequently_le
    (a := (⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x) + 1) ?_)
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hle : ((⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x) + 1) * R.vol ≤
      ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x := by
    calc ((⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x) + 1) * R.vol
      _ = ∫ _ in (R : Set (EuclideanSpace ℝ (Fin d))),
            ((⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x) + 1) := by
          rw [setIntegral_const, Measure.real_def, R.toReal_volume_eq, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x :=
          integral_mono_ae (integrableOn_const R.volume_ne_top) hint
            (hnot.mono fun _ h ↦ (not_le.mp h).le)
  rw [setAverage_eq, Measure.real_def, R.toReal_volume_eq, smul_eq_mul] at hle
  have hid : R.vol⁻¹ * (∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x) * R.vol =
      ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x := by
    rw [mul_assoc, mul_comm (∫ x in _, f x) R.vol, ← mul_assoc,
      inv_mul_cancel₀ R.vol_ne_zero, one_mul]
  linarith [R.vol_pos]

private lemma blo_on_hit_cube_of_condI {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hE_vol : volume (closure E) = 0)
    (hI : ∀ R : Cube d, ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty →
      ∃ M : Cube d, R.IsLargestFreeCube E M ∧
        Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ∧
        (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤
          (Real.logb 2 (1 / M.side) + C) * R.vol)
    {R : Cube d} (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    IntegrableOn (fun x ↦ Real.logb 2 (1 / Metric.infDist x E))
      (R : Set (EuclideanSpace ℝ (Fin d))) volume ∧
    (⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))),
      Real.logb 2 (1 / Metric.infDist x E)) ≤
      essInf (fun x ↦ Real.logb 2 (1 / Metric.infDist x E))
        (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) +
        (C + entropyBoundConst d + essInfBoundConst d) := by
  obtain ⟨M, hM, hsum, hle⟩ := hI R hRE
  have hint := (summable_maximalFree_entropy_iff_integrableOn R hE_vol hRE).mp hsum
  have hent := (abs_lt.mp (entropy_sum_dist_abs_lt R hE_vol hRE hint)).1
  have hess := (abs_lt.mp (largestFree_logb_sub_essInf_abs_lt R hE_vol hRE hM)).2
  have hint_le : ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))),
      Real.logb 2 (1 / Metric.infDist x E) ≤
      (Real.logb 2 (1 / M.side) + C + entropyBoundConst d) * R.vol := by
    have : (Real.logb 2 (1 / M.side) + C + entropyBoundConst d) * R.vol =
        (Real.logb 2 (1 / M.side) + C) * R.vol + entropyBoundConst d * R.vol := by ring
    linarith
  have havg_le : ⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))),
      Real.logb 2 (1 / Metric.infDist x E) ≤
      Real.logb 2 (1 / M.side) + C + entropyBoundConst d := by
    rw [setAverage_eq, Measure.real_def, R.toReal_volume_eq, smul_eq_mul]
    calc R.vol⁻¹ * ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))),
          Real.logb 2 (1 / Metric.infDist x E)
      _ ≤ R.vol⁻¹ * ((Real.logb 2 (1 / M.side) + C + entropyBoundConst d) * R.vol) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr R.vol_pos.le)
      _ = _ := by field_simp [R.vol_ne_zero]
  exact ⟨hint, by linarith⟩

/-- `WeakPorosityCondI E C` implies `MemBLOLogInvDist E`. -/
theorem WeakPorosityCondI.memBLOLogInvDist {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hI : WeakPorosityCondI E C) : MemBLOLogInvDist E := by
  obtain ⟨hE_ne, hE_vol, hcond⟩ := hI
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hd_ge1 : (1 : ℝ) ≤ √(d : ℝ) := sqrt_ge_one
  let m : ℕ := Nat.ceil √(d : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ m := hd_ge1.trans (Nat.le_ceil _)
  have hm_ge_sqrt : √(d : ℝ) ≤ m := Nat.le_ceil _
  let K_d : ℕ := 2 * m + 2
  have hKd_ge2 : (2 : ℝ) ≤ K_d := by exact_mod_cast (by omega : 2 ≤ K_d)
  let C₁ : ℝ := C + entropyBoundConst d
  let C_far : ℝ := Real.logb 2 (2 * √(d : ℝ)) +
    (K_d : ℝ) ^ d * (Real.logb 2 (4 * (d : ℝ) * (K_d : ℝ)) + C₁)
  let C_blo : ℝ := max (max (C + entropyBoundConst d + essInfBoundConst d) 2) C_far
  refine ⟨hE_ne, hE_vol, C_blo, fun R ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.logb 2 (1 / Metric.infDist x E)
  by_cases hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty
  · obtain ⟨hint, havg⟩ := blo_on_hit_cube_of_condI hE_vol hcond hRE
    have hC1 : C + entropyBoundConst d + essInfBoundConst d ≤ C_blo :=
      (le_max_left _ _).trans (le_max_left _ _)
    exact ⟨hint, havg.trans (by linarith)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hRE
    have hRdisj : Disjoint (R : Set (EuclideanSpace ℝ (Fin d))) E :=
      Set.disjoint_iff_inter_eq_empty.mpr hRE
    by_cases hfar : ∀ x ∈ (R : Set (EuclideanSpace ℝ (Fin d))),
        √(d : ℝ) * R.side ≤ Metric.infDist x E
    · let m₀ := Metric.infDist R.center E
      have hm₀_ge : √(d : ℝ) * R.side ≤ m₀ := hfar R.center R.center_mem
      have hm₀_pos : 0 < m₀ := lt_of_lt_of_le (mul_pos hd_pos R.side_pos) hm₀_ge
      have hbounds : ∀ x ∈ (R : Set (EuclideanSpace ℝ (Fin d))),
          Real.logb 2 (1 / m₀) - 1 ≤ f x ∧ f x ≤ Real.logb 2 (1 / m₀) + 1 := fun x hxR ↦ by
        have hx_pos : 0 < Metric.infDist x E :=
          lt_of_lt_of_le (mul_pos hd_pos R.side_pos) (hfar x hxR)
        have hlo_d : m₀ / 2 ≤ Metric.infDist x E := by
          have htri := Metric.infDist_le_infDist_add_dist (x := R.center) (y := x) (s := E)
          have hdx := (R.dist_lt_of_mem R.center_mem hxR).le
          have hxx := hfar x hxR
          linarith
        have hhi_d : Metric.infDist x E ≤ 2 * m₀ := by
          have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := R.center) (s := E)
          have hdx := (R.dist_lt_of_mem hxR R.center_mem).le
          linarith
        have hlog2 : Real.logb 2 (2 / m₀) = Real.logb 2 (1 / m₀) + 1 := by
          rw [Real.logb_div two_ne_zero hm₀_pos.ne', Real.logb_div one_ne_zero hm₀_pos.ne',
            Real.logb_one, Real.logb_self_eq_one one_lt_two]; ring
        have hlog2' : Real.logb 2 (1 / (2 * m₀)) = Real.logb 2 (1 / m₀) - 1 := by
          rw [Real.logb_div one_ne_zero (mul_pos zero_lt_two hm₀_pos).ne',
            Real.logb_div one_ne_zero hm₀_pos.ne', Real.logb_mul zero_lt_two.ne' hm₀_pos.ne',
            Real.logb_one, Real.logb_self_eq_one one_lt_two]; ring
        refine ⟨hlog2' ▸ Real.logb_le_logb_of_le one_lt_two
          (one_div_pos.mpr (mul_pos zero_lt_two hm₀_pos))
          (one_div_le_one_div_of_le hx_pos hhi_d), ?_⟩
        rw [← hlog2]
        refine Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr hx_pos) ?_
        rw [div_le_div_iff₀ hx_pos hm₀_pos]
        linarith
      have hint : IntegrableOn f (R : Set (EuclideanSpace ℝ (Fin d))) volume := by
        have _ : IsFiniteMeasure (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact R.volume_ne_top.lt_top⟩
        refine Integrable.of_bound (measurable_logb_div_infDist 1 E).aestronglyMeasurable
          (|Real.logb 2 (1 / m₀)| + 1) ?_
        filter_upwards [ae_restrict_mem R.measurableSet] with x hxR
        obtain ⟨hlo, hhi⟩ := hbounds x hxR
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [neg_abs_le (Real.logb 2 (1 / m₀))],
          by linarith [le_abs_self (Real.logb 2 (1 / m₀))]⟩
      refine ⟨hint, ?_⟩
      have havg_le : ⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x ≤
          Real.logb 2 (1 / m₀) + 1 := by
        rw [setAverage_eq, Measure.real_def, R.toReal_volume_eq, smul_eq_mul]
        have hint_le : ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x ≤
            (Real.logb 2 (1 / m₀) + 1) * R.vol := by
          calc ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x
            _ ≤ ∫ _ in (R : Set (EuclideanSpace ℝ (Fin d))), (Real.logb 2 (1 / m₀) + 1) :=
                setIntegral_mono_on hint (integrableOn_const R.volume_ne_top) R.measurableSet
                  fun x hxR ↦ (hbounds x hxR).2
            _ = (Real.logb 2 (1 / m₀) + 1) * R.vol := by
                rw [setIntegral_const, Measure.real_def, R.toReal_volume_eq, smul_eq_mul, mul_comm]
        calc R.vol⁻¹ * ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x
          _ ≤ R.vol⁻¹ * ((Real.logb 2 (1 / m₀) + 1) * R.vol) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr R.vol_pos.le)
          _ = Real.logb 2 (1 / m₀) + 1 := by field_simp [R.vol_ne_zero]
      have hess_ge : Real.logb 2 (1 / m₀) - 1 ≤
          essInf f (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) :=
        le_essInf_of_ae_le_of_integrableOn hint ((ae_restrict_mem R.measurableSet).mono
          fun x hxR ↦ (hbounds x hxR).1)
      have hC_ge2 : 2 ≤ C_blo :=
        (le_max_right _ _).trans (le_max_left _ _)
      linarith
    · push Not at hfar
      obtain ⟨x₀, hx₀R, hx₀_lt⟩ := hfar
      obtain ⟨e, heE, he_dist⟩ := (Metric.infDist_lt_iff hE_ne).mp hx₀_lt
      let R_big : Cube d :=
        { origin := fun i ↦ R.origin i - (m : ℝ) * R.side
          side := (K_d : ℝ) * R.side
          side_pos := mul_pos (by linarith) R.side_pos }
      have hKd_cast : (K_d : ℝ) = 2 * (m : ℝ) + 2 := by dsimp [K_d]; push_cast; ring
      have hKside : (K_d : ℝ) * R.side = 2 * ((m : ℝ) * R.side) + 2 * R.side := by
        rw [hKd_cast]; ring
      have hR_sub : (R : Set (EuclideanSpace ℝ (Fin d))) ⊆
          (R_big : Set (EuclideanSpace ℝ (Fin d))) := fun x hx i ↦ by
        have hxi := Cube.mem_coe_iff.mp hx i
        change R.origin i - (m : ℝ) * R.side ≤ x i ∧
          x i < R.origin i - (m : ℝ) * R.side + (K_d : ℝ) * R.side
        constructor
        · nlinarith [R.side_pos]
        · nlinarith [R.side_pos]
      have he_big : e ∈ (R_big : Set (EuclideanSpace ℝ (Fin d))) := fun i ↦ by
        have hx₀i := Cube.mem_coe_iff.mp hx₀R i
        have hcoord : |e i - x₀ i| < √(d : ℝ) * R.side :=
          (show |e i - x₀ i| ≤ dist e x₀ by
            rw [dist_eq_norm]
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e - x₀) i).trans_lt
            (by simpa [dist_comm] using he_dist)
        have hbd := abs_lt.mp hcoord
        have hlt_m : √(d : ℝ) * R.side ≤ (m : ℝ) * R.side :=
          mul_le_mul_of_nonneg_right hm_ge_sqrt R.side_pos.le
        change R.origin i - (m : ℝ) * R.side ≤ e i ∧
          e i < R.origin i - (m : ℝ) * R.side + (K_d : ℝ) * R.side
        constructor <;> linarith [hx₀i.1, hx₀i.2, hbd.1, hbd.2, R.side_pos, hKside]
      have hRE_big : ((R_big : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty := ⟨e, he_big, heE⟩
      obtain ⟨M_big, hM_big, hsum_big, hle_big⟩ := hcond R_big hRE_big
      have hint_big : IntegrableOn f (R_big : Set (EuclideanSpace ℝ (Fin d))) volume :=
        (summable_maximalFree_entropy_iff_integrableOn R_big hE_vol hRE_big).mp hsum_big
      have hint_R : IntegrableOn f (R : Set (EuclideanSpace ℝ (Fin d))) volume :=
        hint_big.mono_set hR_sub
      refine ⟨hint_R, ?_⟩
      have hM_side_lb : R.side / (4 * √(d : ℝ)) ≤ M_big.side := by
        obtain ⟨Qfree, hQfree_D, _, hQfree_ball, hQfree_side⟩ :=
          R_big.exists_subcube_subset_ball (hR_sub R.center_mem) (half_pos R.side_pos)
        have hQfree_disj : Disjoint (Qfree : Set (EuclideanSpace ℝ (Fin d))) E :=
          hRdisj.mono_left (hQfree_ball.trans R.ball_center_subset)
        have hle_M := hQfree_side.trans (hM_big.2.2 Qfree hQfree_D hQfree_disj)
        have hmin1 : R.side / (4 * √(d : ℝ)) ≤ R_big.side := by
          change R.side / (4 * √(d : ℝ)) ≤ (K_d : ℝ) * R.side
          calc R.side / (4 * √(d : ℝ)) ≤ R.side :=
                div_le_self R.side_pos.le (by linarith)
            _ ≤ (K_d : ℝ) * R.side := le_mul_of_one_le_left R.side_pos.le (by linarith)
        have hmin2 : R.side / (4 * √(d : ℝ)) ≤ (R.side / 2) / (2 * √(d : ℝ)) := by
          rw [div_div, show 2 * (2 * √(d : ℝ)) = 4 * √(d : ℝ) by ring]
        exact (le_min hmin1 hmin2).trans hle_M
      let L_big : ℝ := Real.logb 2 (1 / (√(d : ℝ) * R_big.side))
      have hL_big_ae : ∀ᵐ x ∂(volume.restrict (R_big : Set (EuclideanSpace ℝ (Fin d)))),
          L_big ≤ f x := by
        refine (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_vol)).mp
          ((ae_restrict_mem R_big.measurableSet).mono fun x hx hxcl ↦ ?_)
        have hinf_pos : 0 < Metric.infDist x E := infDist_pos_of_notMem_closure hE_ne hxcl
        have hinf_lt : Metric.infDist x E < √(d : ℝ) * R_big.side :=
          (Metric.infDist_le_dist_of_mem heE).trans_lt (R_big.dist_lt_of_mem hx he_big)
        exact Real.logb_le_logb_of_le one_lt_two
          (one_div_pos.mpr (mul_pos hd_pos R_big.side_pos))
          (one_div_le_one_div_of_le hinf_pos hinf_lt.le)
      have hent_big := (abs_lt.mp (entropy_sum_dist_abs_lt R_big hE_vol hRE_big hint_big)).1
      have hbig_int_le : ∫ x in (R_big : Set (EuclideanSpace ℝ (Fin d))), (f x - L_big) ≤
          (Real.logb 2 (1 / M_big.side) + C₁ - L_big) * R_big.vol := by
        rw [integral_sub hint_big (integrableOn_const R_big.volume_ne_top), setIntegral_const,
          Measure.real_def, R_big.toReal_volume_eq, smul_eq_mul]
        have h1 : ∫ x in (R_big : Set (EuclideanSpace ℝ (Fin d))), f x ≤
            (Real.logb 2 (1 / M_big.side) + C₁) * R_big.vol := by
          dsimp [C₁]; linarith
        linarith
      have hlog_ratio : Real.logb 2 (1 / M_big.side) - L_big ≤
          Real.logb 2 (4 * (d : ℝ) * (K_d : ℝ)) := by
        dsimp [L_big]
        rw [← Real.logb_div (one_div_pos.mpr M_big.side_pos).ne'
          (one_div_pos.mpr (mul_pos hd_pos R_big.side_pos)).ne',
          show (1 / M_big.side) / (1 / (√(d : ℝ) * R_big.side)) =
            √(d : ℝ) * R_big.side / M_big.side from by field_simp]
        refine Real.logb_le_logb_of_le one_lt_two
          (div_pos (mul_pos hd_pos R_big.side_pos) M_big.side_pos) ?_
        change √(d : ℝ) * ((K_d : ℝ) * R.side) / M_big.side ≤ 4 * (d : ℝ) * (K_d : ℝ)
        rw [div_le_iff₀ M_big.side_pos]
        have hM_mul : R.side ≤ 4 * √(d : ℝ) * M_big.side :=
          (div_le_iff₀' (by positivity : 0 < 4 * √(d : ℝ))).mp hM_side_lb
        calc √(d : ℝ) * ((K_d : ℝ) * R.side)
          _ ≤ √(d : ℝ) * ((K_d : ℝ) * (4 * √(d : ℝ) * M_big.side)) := by gcongr
          _ = 4 * (√(d : ℝ) * √(d : ℝ)) * (K_d : ℝ) * M_big.side := by ring
          _ = 4 * (d : ℝ) * (K_d : ℝ) * M_big.side := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
      have hR_int_sub : ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), (f x - L_big) ≤
          ∫ x in (R_big : Set (EuclideanSpace ℝ (Fin d))), (f x - L_big) :=
        setIntegral_mono_set (hint_big.sub (integrableOn_const R_big.volume_ne_top))
          (hL_big_ae.mono fun _ hx ↦ sub_nonneg.mpr hx) hR_sub.eventuallySubset
      have hR_vol_rel : R_big.vol = (K_d : ℝ) ^ d * R.vol := by
        change ((K_d : ℝ) * R.side) ^ d = (K_d : ℝ) ^ d * R.side ^ d
        rw [mul_pow]
      have hR_int_f : ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x ≤
          (L_big + (K_d : ℝ) ^ d * (Real.logb 2 (4 * (d : ℝ) * (K_d : ℝ)) + C₁)) * R.vol := by
        have hsub_R : ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), (f x - L_big) =
            (∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x) - L_big * R.vol := by
          rw [integral_sub hint_R (integrableOn_const R.volume_ne_top), setIntegral_const,
            Measure.real_def, R.toReal_volume_eq, smul_eq_mul, mul_comm]
        have hbig_bound : (Real.logb 2 (1 / M_big.side) + C₁ - L_big) * R_big.vol ≤
            (Real.logb 2 (4 * (d : ℝ) * (K_d : ℝ)) + C₁) * ((K_d : ℝ) ^ d * R.vol) := by
          rw [hR_vol_rel]
          exact mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) R.vol_pos.le)
        linarith
      have hL_big_le : L_big ≤ Real.logb 2 (1 / R.side) := by
        dsimp [L_big]
        refine Real.logb_le_logb_of_le one_lt_two
          (one_div_pos.mpr (mul_pos hd_pos R_big.side_pos))
          (one_div_le_one_div_of_le R.side_pos ?_)
        change R.side ≤ √(d : ℝ) * ((K_d : ℝ) * R.side)
        calc R.side ≤ (K_d : ℝ) * R.side :=
              le_mul_of_one_le_left R.side_pos.le (by linarith [hKd_ge2])
          _ ≤ √(d : ℝ) * ((K_d : ℝ) * R.side) :=
              le_mul_of_one_le_left (mul_pos (by linarith [hKd_ge2]) R.side_pos).le hd_ge1
      have hR_avg_le : ⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x ≤
          Real.logb 2 (1 / R.side) +
            (K_d : ℝ) ^ d * (Real.logb 2 (4 * (d : ℝ) * (K_d : ℝ)) + C₁) := by
        rw [setAverage_eq, Measure.real_def, R.toReal_volume_eq, smul_eq_mul]
        calc R.vol⁻¹ * ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x
          _ ≤ R.vol⁻¹ * ((L_big + (K_d : ℝ) ^ d *
                (Real.logb 2 (4 * (d : ℝ) * (K_d : ℝ)) + C₁)) * R.vol) :=
              mul_le_mul_of_nonneg_left hR_int_f (inv_nonneg.mpr R.vol_pos.le)
          _ = L_big + (K_d : ℝ) ^ d * (Real.logb 2 (4 * (d : ℝ) * (K_d : ℝ)) + C₁) := by
              field_simp [R.vol_ne_zero]
          _ ≤ _ := by linarith
      have hess_lb : Real.logb 2 (1 / R.side) - Real.logb 2 (2 * √(d : ℝ)) ≤
          essInf f (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) := by
        refine le_essInf_of_ae_le_of_integrableOn hint_R ?_
        refine (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_vol)).mp
          ((ae_restrict_mem R.measurableSet).mono fun x hxR hxcl ↦ ?_)
        have hinf_pos : 0 < Metric.infDist x E := infDist_pos_of_notMem_closure hE_ne hxcl
        have hinf_lt : Metric.infDist x E < 2 * √(d : ℝ) * R.side := by
          have htri := Metric.infDist_le_dist_of_mem (x := x) heE
          have hdx := R.dist_lt_of_mem hxR hx₀R
          have htri2 := dist_triangle x x₀ e
          linarith
        have hlog := Real.logb_le_logb_of_le one_lt_two
          (one_div_pos.mpr (mul_pos two_sqrt_pos R.side_pos))
          (one_div_le_one_div_of_le hinf_pos hinf_lt.le)
        rwa [show Real.logb 2 (1 / (2 * √(d : ℝ) * R.side)) =
            Real.logb 2 (1 / R.side) - Real.logb 2 (2 * √(d : ℝ)) from by
          rw [Real.logb_div one_ne_zero (mul_pos two_sqrt_pos R.side_pos).ne',
            Real.logb_div one_ne_zero R.side_pos.ne',
            Real.logb_mul two_sqrt_pos.ne' R.side_pos.ne', Real.logb_one]; ring] at hlog
      have hC_far : C_far ≤ C_blo := le_max_right _ _
      linarith

/-- `WeakPorosityCondI E C` implies `IsWeaklyPorous E`. -/
theorem WeakPorosityCondI.isWeaklyPorous {E : Set (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    (hI : WeakPorosityCondI E C) : IsWeaklyPorous E :=
  hI.memBLOLogInvDist.isWeaklyPorous

/-- A set $E \subseteq \mathbb{R}^d$ is weakly porous if and only if `WeakPorosityCondI E C` holds
for some $C \in \mathbb{R}$. -/
theorem isWeaklyPorous_iff_condI {E : Set (EuclideanSpace ℝ (Fin d))} :
    IsWeaklyPorous E ↔ ∃ C : ℝ, WeakPorosityCondI E C :=
  ⟨IsWeaklyPorous.weakPorosityCondI, fun ⟨_, h⟩ ↦ h.isWeaklyPorous⟩

/-- A set $E \subseteq \mathbb{R}^d$ is weakly porous if and only if `WeakPorosityCondII E C`
holds for some $C \in \mathbb{R}$. -/
theorem isWeaklyPorous_iff_condII {E : Set (EuclideanSpace ℝ (Fin d))} :
    IsWeaklyPorous E ↔ ∃ C : ℝ, WeakPorosityCondII E C :=
  isWeaklyPorous_iff_condI.trans
    ⟨fun ⟨C, h⟩ ↦ ⟨C, (weakPorosityCondI_iff_II E C).mp h⟩,
     fun ⟨C, h⟩ ↦ ⟨C, (weakPorosityCondI_iff_II E C).mpr h⟩⟩

/-- A set $E \subseteq \mathbb{R}^d$ is weakly porous if and only if `WeakPorosityCondIII E C`
holds for some $C \in \mathbb{R}$. -/
theorem isWeaklyPorous_iff_condIII {E : Set (EuclideanSpace ℝ (Fin d))} :
    IsWeaklyPorous E ↔ ∃ C : ℝ, WeakPorosityCondIII E C :=
  isWeaklyPorous_iff_condI.trans
    ⟨fun ⟨C, h⟩ ↦ ⟨C, (weakPorosityCondI_iff_III E C).mp h⟩,
     fun ⟨C, h⟩ ↦ ⟨C, (weakPorosityCondI_iff_III E C).mpr h⟩⟩

/-- Combined equivalence of weak porosity on $E \subseteq \mathbb{R}^d$ with the three dyadic
covering characterizations `WeakPorosityCondI`, `WeakPorosityCondII`, and
`WeakPorosityCondIII`. -/
theorem isWeaklyPorous_dyadic_equiv (E : Set (EuclideanSpace ℝ (Fin d))) :
    (IsWeaklyPorous E ↔ ∃ C : ℝ, WeakPorosityCondI E C) ∧
    (IsWeaklyPorous E ↔ ∃ C : ℝ, WeakPorosityCondII E C) ∧
    (IsWeaklyPorous E ↔ ∃ C : ℝ, WeakPorosityCondIII E C) :=
  ⟨isWeaklyPorous_iff_condI, isWeaklyPorous_iff_condII, isWeaklyPorous_iff_condIII⟩

end DyadicWeakPorosityEquiv

end Papers.arxiv_2407_03675
