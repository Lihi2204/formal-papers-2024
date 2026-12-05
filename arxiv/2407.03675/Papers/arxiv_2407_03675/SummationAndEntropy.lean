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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Dyadic Summation Identity, Distribution Integral, and Entropy Bounds

Formalizes the dyadic summation identity, distribution-function logarithmic integral identity,
boundary-distance logarithmic integral, and finite-entropy and essential-infimum comparison bounds
under standard Lean axioms (`main.tex`, `arXiv:2407.03675v1`,
Sections 1.2 and 2.1–2.2: Proposition 1, Remarks 1–2, Proposition 2, and Lemma 9). The
Meyer–Coifman Carleson lemma and logarithmic Carleson inequality live in
`Papers/arxiv-2407.03675/CarlesonLog.lean`.

## Main declarations

- `summation_identity_ennreal`, `summable_dyadicHit_vol_iff`, `summation_identity_real`
- `distribution_integral_ennreal`, `distribution_integral_real`,
  `distribution_integral_real_of_closed`, `distribution_integral_logb_real`
- `boundaryLogConst`, `integrableOn_logb_infDist_frontier`, `average_logb_infDist_frontier_eq`
- `entropy_sum_dist_ennreal_le`, `dist_entropy_sum_ennreal_le`,
  `summable_maximalFree_entropy_iff_integrableOn`, `entropy_sum_dist_abs_lt`,
  `largestFree_logb_sub_essInf_abs_lt`, `largestFree_logb_sub_sInf_abs_lt`,
  `largestFree_logb_sub_logb_inv_sSup_abs_lt`

## Source correspondence

- `main.tex` (`arXiv:2407.03675v1`, Sections 1.2 and 2.1–2.2:
  Proposition 1 / `p_id`, Remarks 1–2, Proposition 2 / `p_en` with Equations (5)–(6), and
  Lemma 9 / `l_ele`).

## Formalization notes

Proposition 2 omits $R \cap E \neq \emptyset$ and finite entropy over $R$, and Remark 1 omits
$\mathrm{dist}(x, E) \le 1$ on $R$ (and finite entropy for the finite real integral; see
`README.md#formalization-notes`). For the infimum comparison in Proposition 2, `essInf`,
`sInf` on $R \setminus \overline{E}$, and $\log_2(1 / \sup_{x \in R} \mathrm{dist}(x, E))$ are all
provided (guarding Lean's real totalization `Real.logb 2 (1 / 0) = 0` at points of
$R \cap \overline{E}$).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2407_03675

section Helpers

variable {d : ℕ}

private lemma side_le_of_mem_dyadicDecomp {R Q : Cube d} (hQ : Q ∈ R.dyadicDecomp) :
    Q.side ≤ R.side :=
  (Cube.side_eq_of_mem_dyadicDecomp hQ).symm ▸ div_le_self R.side_pos.le (one_le_pow₀ one_le_two)

private lemma measurable_logb_div_infDist (c : ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (c / Metric.infDist x s) :=
  (Real.measurable_log.comp (measurable_const.div
    (Metric.continuous_infDist_pt s).measurable)).div_const (Real.log 2)

private lemma maximalFree_disjoint [NeZero d] {R Q' : Cube d} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hQ' : Q' ∈ R.maximalFree E) : Disjoint (Q' : Set (EuclideanSpace ℝ (Fin d))) E := hQ'.2.2.1

private lemma maximalFree_parent_nonempty [NeZero d] {R Q' : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hQ' : Q' ∈ R.maximalFree E) :
    ((R.dyadicParent Q' : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty := hQ'.2.2.2

private lemma summable_iff_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Summable f ↔ ∑' x, ENNReal.ofReal (f x) ≠ ⊤ := by
  rw [show (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ (Real.toNNReal (f x) : ℝ≥0∞) from rfl,
    ENNReal.tsum_coe_ne_top_iff_summable]
  exact ⟨fun h ↦ h.toNNReal,
    fun h ↦ (NNReal.summable_coe.mpr h).congr fun x ↦ Real.coe_toNNReal (f x) (hf x)⟩

/-- Summability of the cube volumes in $\mathcal{F}(R, E)$. -/
lemma summable_vol_maximalFree [NeZero d] (R : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : volume (closure E) = 0) (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol) := by
  rw [summable_iff_tsum_ofReal_ne_top fun Q' ↦ Q'.1.vol_pos.le]; simp_rw [← Cube.volume_eq]
  rw [R.tsum_volume_maximalFree hRE hE]; exact R.volume_ne_top

/-- Total real volume of the maximal $E$-free cubes in $\mathcal{F}(R, E)$ equals $|R|$. -/
lemma tsum_vol_maximalFree [NeZero d] (R : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : volume (closure E) = 0) (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    ∑' Q' : R.maximalFree E, Q'.1.vol = R.vol := by
  have h1 := R.tsum_volume_maximalFree hRE hE; simp_rw [Cube.volume_eq] at h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun Q' ↦ Q'.1.vol_pos.le)
    (summable_vol_maximalFree R hE hRE)] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun Q' ↦ Q'.1.vol_pos.le) R.vol_pos.le).mp h1

/-- When $|\overline{E}| = 0$ and $R \cap E \neq \emptyset$, the maximal $E$-free dyadic cubes
cover $R$ up to a Lebesgue null set. -/
lemma maximalFree_ae_eq_cube [NeZero d] (R : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : volume (closure E) = 0) (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    (R : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      (⋃ Q' : R.maximalFree E, (Q'.1 : Set (EuclideanSpace ℝ (Fin d)))) :=
  ae_eq_set.mpr ⟨measure_mono_null (fun x ⟨hxR, hxU⟩ ↦ by
      by_contra hxcl; obtain ⟨Q', hQ'F, hxQ'⟩ :=
        mem_iUnion₂.mp (R.sdiff_closure_subset_iUnion_maximalFree hRE ⟨hxR, hxcl⟩)
      exact hxU (mem_iUnion.mpr ⟨⟨Q', hQ'F⟩, hxQ'⟩)) hE,
    measure_mono_null (Set.sdiff_eq_empty.mpr (iUnion_subset fun Q' ↦
      Cube.subset_of_mem_dyadicDecomp Q'.2.1)).subset measure_empty⟩

private lemma ae_notMem_frontier_cube [NeZero d] (Q : Cube d) :
    ∀ᵐ x ∂(volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))),
      x ∉ frontier (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  let Qint : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ i : Fin d, {x | x i ∈ Ioo (Q.origin i) (Q.origin i + Q.side)}
  have hQint : Qint ⊆ interior (Q : Set _) := interior_maximal (fun x hx i ↦ by
      have hxi := (mem_iInter.mp hx i : x i ∈ Ioo _ _); exact ⟨hxi.1.le, hxi.2⟩)
    (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i))
  have hsub : (Q : Set _) \ Qint ⊆ ⋃ i : Fin d, {x | x i = Q.origin i} := fun x ⟨hxQ, hxint⟩ ↦ by
    rw [mem_iUnion]; by_contra hnone; push Not at hnone; apply hxint; rw [mem_iInter]
    exact fun i ↦ ⟨lt_of_le_of_ne (Cube.mem_coe_iff.mp hxQ i).1 (Ne.symm (hnone i)),
      (Cube.mem_coe_iff.mp hxQ i).2⟩
  have hnull : volume ((Q : Set _) \ Qint) = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun i ↦ by
      let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      have hm : MeasurableSet {y : Fin d → ℝ | y i = Q.origin i} :=
        (measurableSet_singleton (Q.origin i)).preimage (measurable_pi_apply i)
      rw [← show e ⁻¹' {y : Fin d → ℝ | y i = Q.origin i} =
          {x : EuclideanSpace ℝ (Fin d) | x i = Q.origin i} from rfl,
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
          hm.nullMeasurableSet, volume_pi]
      exact Measure.pi_hyperplane (fun _ : Fin d ↦ (volume : Measure ℝ)) i (Q.origin i))
  have hae : ∀ᵐ x ∂(volume.restrict (Q : Set _)), x ∈ Qint := by
    rw [ae_restrict_iff' Q.measurableSet]; filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hxQ
    by_contra hnot; exact hx ⟨hxQ, hnot⟩
  filter_upwards [hae] with x hx hfr; exact hfr.2 (hQint hx)

private lemma infDist_pos_of_notMem_closure {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE_ne : E.Nonempty) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closure E) :
    0 < Metric.infDist x E := by
  simpa [Metric.infDist_closure] using (isClosed_closure.notMem_iff_infDist_pos hE_ne.closure).mp hx

private lemma ae_infDist_pos [NeZero d] (R : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : volume (closure E) = 0) (hE_ne : E.Nonempty) :
    ∀ᵐ x ∂(volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))), 0 < Metric.infDist x E :=
  (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE)).mono fun _ hxcl ↦
    infDist_pos_of_notMem_closure hE_ne hxcl

private lemma logb_div_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.logb 2 (a / b) = Real.logb 2 a + Real.logb 2 (1 / b) := by
  rw [Real.logb_div ha hb, Real.logb_div one_ne_zero hb, Real.logb_one]; ring

end Helpers

/-! ### Proposition 1 (`p_id`): Dyadic Summation Identity -/

section SummationIdentity

variable {d : ℕ}

private lemma measure_eq_tsum_inter_maximalFree [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    (hE : volume (closure E) = 0) {Q : Cube d} (hQ : Q ∈ R.dyadicHit E) :
    volume (Q : Set (EuclideanSpace ℝ (Fin d))) =
      ∑' Q' : R.maximalFree E, volume ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ Q'.1) := by
  let cs (P : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := P
  have _ : Countable (R.maximalFree E) := (R.countable_maximalFree E).to_subtype
  have hdisj : Pairwise (fun Q₁ Q₂ : R.maximalFree E ↦ Disjoint (cs Q ∩ cs Q₁.1)
      (cs Q ∩ cs Q₂.1)) := fun Q₁ Q₂ hne ↦ (R.pairwiseDisjoint_maximalFree E Q₁.2 Q₂.2
    (fun h ↦ hne (Subtype.ext h))).mono inter_subset_right inter_subset_right
  rw [← measure_iUnion hdisj fun Q' ↦ Q.measurableSet.inter Q'.1.measurableSet]
  refine le_antisymm ?_ (measure_mono (iUnion_subset fun _ ↦ inter_subset_left))
  calc volume (cs Q)
    _ ≤ volume (cs Q \ closure E ∪ closure E) :=
        measure_mono fun x hx ↦ by by_cases h : x ∈ closure E <;> simp [hx, h]
    _ ≤ volume (cs Q \ closure E) + volume (closure E) := measure_union_le _ _
    _ ≤ volume (⋃ Q' : R.maximalFree E, cs Q ∩ cs Q'.1) := by
        rw [hE, add_zero]; exact measure_mono fun x ⟨hxQ, hxcl⟩ ↦ by
          obtain ⟨Q', hQ'F, hxQ'⟩ := mem_iUnion₂.mp (R.sdiff_closure_subset_iUnion_maximalFree hRE
            ⟨Cube.subset_of_mem_dyadicDecomp hQ.1 hxQ, hxcl⟩)
          exact mem_iUnion.mpr ⟨⟨Q', hQ'F⟩, hxQ, hxQ'⟩

private noncomputable def ancestorEquiv [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} {Q' : Cube d} (hQ' : Q' ∈ R.maximalFree E) :
    Fin (R.dyadicLevelOf Q') ≃
      ({Q : R.dyadicHit E | (Q' : Set (EuclideanSpace ℝ (Fin d))) ⊆ Q.1} : Set (R.dyadicHit E)) :=
  let anc (j : ℕ) := R.subcube j (R.dyadicIndex j Q'.center)
  let hcm : Q'.center ∈ (R : Set (EuclideanSpace ℝ (Fin d))) :=
    Cube.subset_of_mem_dyadicDecomp hQ'.1 Q'.center_mem
  { toFun := fun j ↦ ⟨⟨anc j.1, R.subcube_mem_dyadicDecomp j.1 _, by
      have hpar := Cube.subset_of_mem_dyadicDecomp_inter (R.dyadicParent_mem_dyadicDecomp Q')
        (R.subcube_mem_dyadicDecomp j.1 _) (by
          rw [Cube.side_eq_of_mem_dyadicDecomp (R.dyadicParent_mem_dyadicDecomp Q'),
            Cube.subcube_side, Cube.dyadicParent_dyadicLevelOf]
          exact div_le_div_of_nonneg_left R.side_pos.le (pow_pos zero_lt_two _)
            (pow_le_pow_right₀ one_le_two (Nat.le_pred_of_lt j.2)))
        ⟨Q'.center, R.subset_dyadicParent hQ'.1 Q'.center_mem, R.mem_subcube_dyadicIndex j.1 hcm⟩
      obtain ⟨e, he_par, heE⟩ := maximalFree_parent_nonempty hQ'; exact ⟨e, hpar he_par, heE⟩⟩,
      Cube.subset_of_mem_dyadicDecomp_inter hQ'.1 (R.subcube_mem_dyadicDecomp j.1 _) (by
        rw [Cube.side_eq_of_mem_dyadicDecomp hQ'.1, Cube.subcube_side]
        exact div_le_div_of_nonneg_left R.side_pos.le (pow_pos zero_lt_two _)
          (pow_le_pow_right₀ one_le_two j.2.le))
        ⟨Q'.center, Q'.center_mem, R.mem_subcube_dyadicIndex j.1 hcm⟩⟩
    invFun := fun Q ↦ ⟨R.dyadicLevelOf Q.1.1, Cube.dyadicLevelOf_lt_of_ssubset hQ'.1 Q.1.2.1
      ((Q.2 : (Q' : Set (EuclideanSpace ℝ (Fin d))) ≤ Q.1.1).ssubset_of_ne fun heq ↦ by
        obtain ⟨e, heQ, heE⟩ := Q.1.2.2; rw [← heq] at heQ
        exact Set.disjoint_left.mp (maximalFree_disjoint hQ') heQ heE)⟩
    left_inv := fun j ↦ by ext; exact R.dyadicLevelOf_subcube j.1 (R.dyadicIndex j.1 Q'.center)
    right_inv := fun Q ↦ by
      apply Subtype.ext; apply Subtype.ext; set j := R.dyadicLevelOf Q.1.1
      obtain ⟨k, hk⟩ := Cube.mem_dyadicLevel_dyadicLevelOf Q.1.2.1
      have hidx : R.dyadicIndex j Q'.center = k := by
        by_contra hne
        exact Set.disjoint_left.mp (R.disjoint_subcube_of_ne j hne)
          (R.mem_subcube_dyadicIndex j hcm) (hk ▸ Q.2 Q'.center_mem)
      dsimp [anc]; rw [hidx, hk] }

/-- Dyadic summation identity in `ℝ≥0∞`: for a set $E$ with $|\overline{E}| = 0$, the total
volume of dyadic subcubes in $\mathcal{D}(R, E)$ equals $\sum_{Q' \in \mathcal{F}(R, E)}
|Q'| \log_2(\ell(R)/\ell(Q'))$. -/
theorem summation_identity_ennreal [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0) :
    ∑' Q : R.dyadicHit E, volume (Q.1 : Set (EuclideanSpace ℝ (Fin d))) =
      ∑' Q' : R.maximalFree E,
        volume (Q'.1 : Set (EuclideanSpace ℝ (Fin d))) *
          ENNReal.ofReal (Real.logb 2 (R.side / Q'.1.side)) := by
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  by_cases hRE : (cs R ∩ E).Nonempty
  · classical
    rw [tsum_congr fun Q ↦ measure_eq_tsum_inter_maximalFree R hRE hE Q.2, tsum_comm]
    refine tsum_congr fun Q' ↦ ?_
    simp_rw [fun Q : R.dyadicHit E ↦
        show volume ((Q.1 : Set (EuclideanSpace ℝ (Fin d))) ∩ Q'.1) =
          if cs Q'.1 ⊆ cs Q.1 then volume (cs Q'.1) else 0 from by
      split_ifs with hsub
      · rw [inter_eq_right.mpr hsub]
      · have hdisj : Disjoint (cs Q.1) (cs Q'.1) := by
          by_contra hnot; exact hsub (Cube.subset_of_inter_dyadicHit_maximalFree Q.2 Q'.2
            (Set.not_disjoint_iff.mp hnot))
        rw [hdisj.inter_eq, measure_empty]]
    rw [show (∑' Q : R.dyadicHit E, if cs Q'.1 ⊆ cs Q.1 then volume (cs Q'.1) else 0) =
        ∑' _ : ({Q : R.dyadicHit E | cs Q'.1 ⊆ cs Q.1} : Set (R.dyadicHit E)),
          volume (cs Q'.1) from by
      rw [tsum_subtype {Q : R.dyadicHit E | cs Q'.1 ⊆ cs Q.1} (fun _ ↦ volume (cs Q'.1))]
      exact tsum_congr fun Q ↦ by simp [Set.indicator],
      ← (ancestorEquiv R Q'.2).tsum_eq (fun _ ↦ volume (cs Q'.1)),
      tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]; congr 1
    rw [show R.side / Q'.1.side = (2 : ℝ) ^ (R.dyadicLevelOf Q'.1) from by
        rw [Cube.side_eq_of_mem_dyadicDecomp Q'.2.1]; field_simp [R.side_pos.ne'],
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, ENNReal.ofReal_natCast]
  · have _ : IsEmpty (R.dyadicHit E) := ⟨fun Q ↦ hRE (by
      obtain ⟨e, heQ, heE⟩ := Q.2.2; exact ⟨e, Cube.subset_of_mem_dyadicDecomp Q.2.1 heQ, heE⟩)⟩
    have _ : IsEmpty (R.maximalFree E) := ⟨fun Q' ↦ hRE (by
      obtain ⟨e, he_par, heE⟩ := maximalFree_parent_nonempty Q'.2
      exact ⟨e, Cube.subset_of_mem_dyadicDecomp (R.dyadicParent_mem_dyadicDecomp Q'.1) he_par,
        heE⟩)⟩
    simp [tsum_empty]

private lemma logb_side_ratio_nonneg [NeZero d] {R Q' : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hQ' : Q' ∈ R.maximalFree E) :
    0 ≤ Real.logb 2 (R.side / Q'.side) :=
  Real.logb_nonneg one_lt_two ((one_le_div Q'.side_pos).mpr (side_le_of_mem_dyadicDecomp hQ'.1))

/-- Summability equivalence between the dyadic hit volume sum and the maximal-free entropy sum. -/
theorem summable_dyadicHit_vol_iff [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0) :
    Summable (fun Q : R.dyadicHit E ↦ Q.1.vol) ↔
      Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side)) := by
  rw [summable_iff_tsum_ofReal_ne_top (fun Q ↦ Q.1.vol_pos.le), summable_iff_tsum_ofReal_ne_top
    (fun Q' ↦ mul_nonneg Q'.1.vol_pos.le (logb_side_ratio_nonneg Q'.2))]
  have hid := summation_identity_ennreal R hE; simp_rw [Cube.volume_eq] at hid
  rw [hid.trans (tsum_congr fun Q' ↦ (ENNReal.ofReal_mul Q'.1.vol_pos.le).symm)]

/-- Real-valued dyadic summation identity when the hit volume sum is summable. -/
theorem summation_identity_real [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hsum : Summable (fun Q : R.dyadicHit E ↦ Q.1.vol)) :
    ∑' Q : R.dyadicHit E, Q.1.vol =
      ∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (R.side / Q'.1.side) := by
  have hg : ∀ Q' : R.maximalFree E, 0 ≤ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side) :=
    fun Q' ↦ mul_nonneg Q'.1.vol_pos.le (logb_side_ratio_nonneg Q'.2)
  have hid := summation_identity_ennreal R hE; simp_rw [Cube.volume_eq] at hid
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun Q ↦ Q.1.vol_pos.le) (tsum_nonneg hg)).mp
    (by rw [ENNReal.ofReal_tsum_of_nonneg (fun Q ↦ Q.1.vol_pos.le) hsum,
          ENNReal.ofReal_tsum_of_nonneg hg ((summable_dyadicHit_vol_iff R hE).mp hsum), hid]
        exact tsum_congr fun Q' ↦ (ENNReal.ofReal_mul Q'.1.vol_pos.le).symm)

end SummationIdentity

/-! ### Remarks 1–2: Distribution-Function Logarithmic Integral Identity -/

section DistributionIntegral

variable {d : ℕ}

private lemma lintegral_ofReal_one_div_Ioo {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioo (0 : ℝ) 1,
        (if a < t then ENNReal.ofReal (1 / t) else 0) ∂volume =
      ENNReal.ofReal (Real.log (1 / a)) := by
  by_cases ha1 : 1 ≤ a
  · have hzero : ∫⁻ t in Ioo (0 : ℝ) 1,
        (if a < t then ENNReal.ofReal (1 / t) else 0) ∂volume = 0 :=
      (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        simp [not_lt_of_ge (ht.2.le.trans ha1)]).trans lintegral_zero
    have hnonpos : Real.log (1 / a) ≤ 0 :=
      Real.log_nonpos (one_div_nonneg.mpr ha.le) ((div_le_one ha).mpr ha1)
    rw [hzero, ENNReal.ofReal_of_nonpos hnonpos]
  · push Not at ha1
    have hsub : {t : ℝ | a < t} ∩ Ioo (0 : ℝ) 1 = Ioo a 1 := by
      ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ha.trans h1, h2⟩⟩
    have hsplit : ∫⁻ t in Ioo (0 : ℝ) 1,
          (if a < t then ENNReal.ofReal (1 / t) else 0) ∂volume =
        ∫⁻ t in Ioo a 1, ENNReal.ofReal (1 / t) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo,
        show (Ioo (0 : ℝ) 1).indicator (fun t ↦ if a < t then ENNReal.ofReal (1 / t) else 0) =
          (Ioo a 1).indicator (fun t ↦ ENNReal.ofReal (1 / t)) from by
            ext t; rw [← hsub]; by_cases h1 : t ∈ Ioo (0 : ℝ) 1 <;>
              by_cases h2 : a < t <;> simp [h1, h2],
        lintegral_indicator measurableSet_Ioo]
    have hint_Icc : IntegrableOn (fun t : ℝ ↦ 1 / t) (Icc a 1) volume :=
      (continuousOn_const.div continuousOn_id
        fun t (ht : t ∈ Icc a 1) ↦ (ha.trans_le ht.1).ne').integrableOn_Icc
    have hint_Ioo : IntegrableOn (fun t : ℝ ↦ 1 / t) (Ioo a 1) volume :=
      hint_Icc.mono_set Ioo_subset_Icc_self
    have hnn_Ioo : 0 ≤ᵐ[volume.restrict (Ioo a 1)] fun t : ℝ ↦ 1 / t :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        one_div_nonneg.mpr (ha.trans ht.1).le
    rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal hint_Ioo hnn_Ioo]
    congr 1
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha1.le,
      integral_one_div_of_pos ha zero_lt_one]

/-- Distribution-function logarithmic integral identity in `ℝ≥0∞`: for a nonempty set $E$ with
$|\overline{E}| = 0$ and any cube $R$,
$\int_0^1 \frac{|\{x \in R : \mathrm{dist}(x, E) < \lambda\}|}{\lambda}\,d\lambda =
\int_R \ln^+ \frac{1}{\mathrm{dist}(x, E)}\,dx$. -/
theorem distribution_integral_ennreal [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_ne : E.Nonempty) (hE : volume (closure E) = 0) :
    ∫⁻ t in Ioo (0 : ℝ) 1,
        volume ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | Metric.infDist x E < t}) /
          ENNReal.ofReal t ∂volume =
      ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        ENNReal.ofReal (Real.log (1 / Metric.infDist x E)) ∂volume := by
  let μR : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))
  let μI : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have _ : IsFiniteMeasure μR := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr R.volume_ne_top⟩
  have _ : IsFiniteMeasure μI := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞ :=
    fun x t ↦ if Metric.infDist x E < t then ENNReal.ofReal (1 / t) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    change Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      if Metric.infDist p.1 E < p.2 then ENNReal.ofReal (1 / p.2) else 0
    exact Measurable.ite
      (measurableSet_lt ((Metric.continuous_infDist_pt E).measurable.comp measurable_fst)
        measurable_snd)
      (ENNReal.measurable_ofReal.comp (measurable_const.div measurable_snd)) measurable_const
  have hswap := lintegral_lintegral_swap (μ := μR) (ν := μI) hF_meas.aemeasurable
  have hL : ∫⁻ t, (∫⁻ x, F x t ∂μR) ∂μI = ∫⁻ t in Ioo (0 : ℝ) 1,
      volume ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | Metric.infDist x E < t}) /
        ENNReal.ofReal t ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | Metric.infDist x E < t} :=
      measurableSet_lt (Metric.continuous_infDist_pt E).measurable measurable_const
    rw [show (fun x ↦ F x t) = {x | Metric.infDist x E < t}.indicator
        (fun _ ↦ ENNReal.ofReal (1 / t)) from funext fun x ↦ by
          by_cases hx : Metric.infDist x E < t <;> simp [F, hx],
      lintegral_indicator hm, lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply hm, Set.inter_comm,
      one_div, ENNReal.ofReal_inv_of_pos ht.1, div_eq_mul_inv, mul_comm]
  have hR : ∫⁻ x, (∫⁻ t, F x t ∂μI) ∂μR = ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
      ENNReal.ofReal (Real.log (1 / Metric.infDist x E)) ∂volume :=
    lintegral_congr_ae ((ae_infDist_pos R hE hE_ne).mono fun x hx ↦
      lintegral_ofReal_one_div_Ioo hx)
  rw [← hL, ← hR, hswap]

/-- Real-valued distribution-function logarithmic integral identity: when $E$ is nonempty with
$|\overline{E}| = 0$, $\mathrm{dist}(x, E) \le 1$ on $R$, and $\ln(1/\mathrm{dist}(\cdot, E))$
is integrable over $R$, the distribution integrand $\mu(\lambda)/\lambda$ is integrable on
$(0, 1)$ and $\int_0^1 (\mu(\lambda)/\lambda)\,d\lambda =
\int_R \ln(1/\mathrm{dist}(x, E))\,dx$. -/
theorem distribution_integral_real [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_ne : E.Nonempty) (hE : volume (closure E) = 0)
    (hdist : ∀ x ∈ (R : Set (EuclideanSpace ℝ (Fin d))), Metric.infDist x E ≤ 1)
    (hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 / Metric.infDist x E))
      (R : Set (EuclideanSpace ℝ (Fin d))) volume) :
    IntegrableOn
        (fun t : ℝ ↦
          volume.real ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | Metric.infDist x E < t}) / t)
        (Ioo (0 : ℝ) 1) volume ∧
      ∫ t in (0 : ℝ)..1,
          volume.real ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | Metric.infDist x E < t}) / t =
        ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), Real.log (1 / Metric.infDist x E) := by
  let μfun : ℝ → ℝ := fun t ↦
    volume.real ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | Metric.infDist x E < t})
  have hmono : Monotone μfun := fun s t hst ↦ ENNReal.toReal_mono
    (ne_top_of_le_ne_top R.volume_ne_top (measure_mono inter_subset_left))
    (measure_mono (inter_subset_inter_right _ fun _ hx ↦ lt_of_lt_of_le hx hst))
  have hmeas : Measurable (fun t ↦ μfun t / t) := hmono.measurable.div measurable_id
  have hnn_Ioo : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ μfun t / t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦
      div_nonneg ENNReal.toReal_nonneg ht.1.le
  have hcongr_Ioo : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (μfun t / t) ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        volume ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | Metric.infDist x E < t}) /
          ENNReal.ofReal t ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hne : volume ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | Metric.infDist x E < t}) ≠ ⊤ :=
      ne_top_of_le_ne_top R.volume_ne_top (measure_mono inter_subset_left)
    rw [ENNReal.ofReal_div_of_pos ht.1,
      show μfun t = (volume ((R : Set (EuclideanSpace ℝ (Fin d))) ∩
        {x | Metric.infDist x E < t})).toReal from rfl,
      ENNReal.ofReal_toReal hne]
  have hnn_R : 0 ≤ᵐ[volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ Real.log (1 / Metric.infDist x E) :=
    (ae_infDist_pos R hE hE_ne).mp ((ae_restrict_mem R.measurableSet).mono fun x hxR hpos ↦
      Real.log_nonneg ((one_le_div hpos).mpr (hdist x hxR)))
  have hlin_eq : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (μfun t / t) ∂volume =
      ENNReal.ofReal (∫ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        Real.log (1 / Metric.infDist x E)) := by
    rw [hcongr_Ioo, distribution_integral_ennreal R hE_ne hE,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn_R]
  have hint_Ioo : IntegrableOn (fun t ↦ μfun t / t) (Ioo (0 : ℝ) 1) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_congr_ae (hnn_Ioo.mono fun t ht ↦
      (Real.eNorm_eq_ofReal_abs _).trans (congrArg ENNReal.ofReal (abs_of_nonneg ht))), hlin_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_Ioo, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_Ioo)
    (integral_nonneg_of_ae hnn_R)).mp (by
      rw [ofReal_integral_eq_lintegral_ofReal hint_Ioo hnn_Ioo, hlin_eq])

/-- Distribution-function logarithmic integral identity specialized to a closed null set $E$ and a
cube $R$ meeting $E$ with diameter $\sqrt{d}\,\ell(R) \le 1$. -/
theorem distribution_integral_real_of_closed [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_closed : IsClosed E) (hE_vol : volume E = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    (hdiam : √(d : ℝ) * R.side ≤ 1)
    (hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 / Metric.infDist x E))
      (R : Set (EuclideanSpace ℝ (Fin d))) volume) :
    IntegrableOn
        (fun t : ℝ ↦
          volume.real ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | Metric.infDist x E < t}) / t)
        (Ioo (0 : ℝ) 1) volume ∧
      ∫ t in (0 : ℝ)..1,
          volume.real ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | Metric.infDist x E < t}) / t =
        ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), Real.log (1 / Metric.infDist x E) := by
  obtain ⟨y, hyR, hyE⟩ := hRE
  refine distribution_integral_real R ⟨y, hyE⟩ (by rwa [hE_closed.closure_eq])
    (fun x hxR ↦ ?_) hint
  exact (Metric.infDist_le_dist_of_mem hyE).trans
    ((R.dist_lt_of_mem hxR hyR).le.trans hdiam)

/-- Base-2 logarithmic form of the distribution-function integral identity. -/
theorem distribution_integral_logb_real [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_ne : E.Nonempty) (hE : volume (closure E) = 0)
    (hdist : ∀ x ∈ (R : Set (EuclideanSpace ℝ (Fin d))), Metric.infDist x E ≤ 1)
    (hint : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E))
      (R : Set (EuclideanSpace ℝ (Fin d))) volume) :
    ∫ t in (0 : ℝ)..1,
        volume.real ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | Metric.infDist x E < t}) / t =
      Real.log 2 *
        ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), Real.logb 2 (1 / Metric.infDist x E) := by
  have hint_ln : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 / Metric.infDist x E))
      (R : Set (EuclideanSpace ℝ (Fin d))) volume :=
    IntegrableOn.congr_fun_ae (hint.const_mul (Real.log 2)) (ae_of_all _ fun _ ↦ by
      dsimp only; rw [← Real.log_div_log, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne'])
  rw [(distribution_integral_real R hE_ne hE hdist hint_ln).2, ← integral_const_mul]
  refine setIntegral_congr_fun R.measurableSet fun x _ ↦ ?_
  rw [← Real.log_div_log, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']

end DistributionIntegral

/-! ### Lemma 9 (`l_ele`): Boundary-Distance Logarithmic Integral on a Cube -/

section BoundaryLogIntegral

variable {d : ℕ}

/-- Boundary-distance logarithmic constant on $[0, 1)^d$. -/
noncomputable def boundaryLogConst (d : ℕ) [NeZero d] : ℝ :=
  ∫ x in (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))),
    Real.logb 2 (1 / Metric.infDist x (frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))))

lemma boundaryLogConst_def (d : ℕ) [NeZero d] :
    boundaryLogConst d = ∫ x in (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))),
      Real.logb 2
        (1 / Metric.infDist x (frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))))) := rfl

private lemma dist_replaceCoord (x : EuclideanSpace ℝ (Fin d)) (i₀ : Fin d) (a : ℝ) :
    dist (WithLp.toLp 2 (fun i ↦ if i = i₀ then a else x i)) x = |a - x i₀| := by
  rw [EuclideanSpace.dist_eq, Finset.sum_eq_single i₀ (fun _ _ h ↦ by simp [h])
    (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  dsimp only; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma mem_frontier_unit_of_replace_one [NeZero d]
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))))
    (i₀ : Fin d) :
    WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else x i) ∈
      frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))) := by
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else x i)
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun n ↦ WithLp.toLp 2 (fun i ↦
      if i = i₀ then 1 - 1 / ((n : ℝ) + 2) else x i), fun n i ↦ ?_, ?_⟩,
    fun hy ↦ by have hi := (Cube.mem_coe_iff.mp (interior_subset hy) i₀).2; simp at hi⟩
  · simp only; split_ifs
    · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
      simp only [Cube.unit_origin, Cube.unit_side, Pi.zero_apply, zero_add]
      exact ⟨by linarith, by linarith [(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))]⟩
    · exact Cube.mem_coe_iff.mp hx i
  · rw [tendsto_iff_norm_sub_tendsto_zero, show (fun n : ℕ ↦
        ‖WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 - 1 / ((n : ℝ) + 2) else x i) - y‖) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 2) from funext fun n ↦ by
      rw [← dist_eq_norm, dist_comm, EuclideanSpace.dist_eq, Finset.sum_eq_single i₀
        (fun _ _ h ↦ by dsimp [y]; simp [h]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      dsimp [y]; simp [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma frontier_unit_nonempty [NeZero d] :
    (frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))).Nonempty :=
  ⟨_, mem_frontier_unit_of_replace_one (Cube.unit d).center_mem ⟨0, NeZero.pos d⟩⟩

private lemma infDist_frontier_unit_le_one [NeZero d] {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))) :
    Metric.infDist x (frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))) ≤ 1 := by
  have hxi := Cube.mem_coe_iff.mp hx ⟨0, NeZero.pos d⟩
  simp only [Cube.unit_origin, Cube.unit_side, Pi.zero_apply, zero_add] at hxi
  exact (Metric.infDist_le_dist_of_mem
    (mem_frontier_unit_of_replace_one hx ⟨0, NeZero.pos d⟩)).trans
    (by rw [dist_comm, dist_replaceCoord, abs_of_nonneg (by linarith)]; linarith)

private lemma coordMin_le_infDist_frontier_unit [NeZero d] {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (x i) (1 - x i)) ≤
      Metric.infDist x (frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))) := by
  let r := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (x i) (1 - x i))
  by_cases hr : 0 < r
  · have hball : Metric.ball x r ⊆ (Cube.unit d : Set _) := fun z hz i ↦ by
      have hi : |z i - x i| < r := (show |z i - x i| ≤ dist z x by
        rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) i).trans_lt
        (mem_ball.mp hz)
      have hmin := le_min_iff.mp (Finset.inf'_le _ (Finset.mem_univ i) : r ≤ min (x i) (1 - x i))
      rw [abs_sub_lt_iff] at hi; simp only [Cube.unit_origin, Cube.unit_side, Pi.zero_apply,
        zero_add]; exact ⟨by linarith, by linarith⟩
    refine (Metric.le_infDist frontier_unit_nonempty).mpr fun y hy ↦ ?_
    by_contra hlt; push Not at hlt
    exact hy.2 (interior_maximal hball isOpen_ball (by rw [Metric.mem_ball, dist_comm]; exact hlt))
  · push Not at hr
    have hr0 : 0 ≤ r := Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
      have hxi := Cube.mem_coe_iff.mp hx i; simp only [Cube.unit_origin, Cube.unit_side,
        Pi.zero_apply, zero_add] at hxi; exact le_min hxi.1 (by linarith)
    change r ≤ _; rw [le_antisymm hr hr0]; exact Metric.infDist_nonneg

private lemma logb_infDist_frontier_unit_nonneg [NeZero d] {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))) :
    0 ≤ Real.logb 2
      (1 / Metric.infDist x (frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))))) := by
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x)
      (s := frontier (Cube.unit d : Set _))) with h0 | hpos
  · simp [← h0]
  · exact Real.logb_nonneg one_lt_two ((one_le_div hpos).mpr (infDist_frontier_unit_le_one hx))

private lemma logb_infDist_frontier_unit_le_sum [NeZero d] {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))) :
    Real.logb 2 (1 / Metric.infDist x
        (frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))))) ≤
      ∑ i : Fin d, (|Real.logb 2 (x i)| + |Real.logb 2 (1 - x i)|) := by
  let r := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (x i) (1 - x i))
  have hr_nn : 0 ≤ r := Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
    have hxi := Cube.mem_coe_iff.mp hx i; simp only [Cube.unit_origin, Cube.unit_side,
      Pi.zero_apply, zero_add] at hxi; exact le_min hxi.1 (by linarith)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i ↦ min (x i) (1 - x i))
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · have hxi₀ := Cube.mem_coe_iff.mp hx i₀
    simp only [Cube.unit_origin, Cube.unit_side, Pi.zero_apply, zero_add] at hxi₀
    have hx0 : x i₀ = 0 := by
      rcases min_cases (x i₀) (1 - x i₀) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        [exact h ▸ hi₀.symm.trans hr0.symm; linarith [hi₀.symm.trans hr0.symm]]
    have hx_nint : x ∉ interior (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))) := fun hint ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      have hz := (Cube.mem_coe_iff.mp (hball (by rw [Metric.mem_ball, dist_replaceCoord, hx0,
        sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith)) i₀).1
      simp only [↓reduceIte, Cube.unit_origin, Pi.zero_apply] at hz; linarith
    rw [Metric.infDist_zero_of_mem (s := frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))))
      ⟨subset_closure hx, hx_nint⟩, div_zero, Real.logb_zero]
    exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  · have hle_dist := coordMin_le_infDist_frontier_unit hx
    have hterm : Real.logb 2 (1 / r) ≤ |Real.logb 2 (x i₀)| + |Real.logb 2 (1 - x i₀)| := by
      rcases min_cases (x i₀) (1 - x i₀) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        [rw [show r = x i₀ from hi₀.trans h, one_div, Real.logb_inv];
         rw [show r = 1 - x i₀ from hi₀.trans h, one_div, Real.logb_inv]] <;>
        linarith [neg_le_abs (Real.logb 2 (x i₀)), neg_le_abs (Real.logb 2 (1 - x i₀)),
          abs_nonneg (Real.logb 2 (x i₀)), abs_nonneg (Real.logb 2 (1 - x i₀))]
    exact (Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr (hr_pos.trans_le hle_dist))
      (one_div_le_one_div_of_le hr_pos hle_dist)).trans (hterm.trans (Finset.single_le_sum
      (f := fun i : Fin d ↦ |Real.logb 2 (x i)| + |Real.logb 2 (1 - x i)|)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i₀)))

private lemma integrableOn_coord_abs_logb [NeZero d] (i : Fin d) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ |Real.logb 2 (x i)|)
      (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))) volume ∧
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ |Real.logb 2 (1 - x i)|)
      (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))) volume := by
  have hIcc : IntegrableOn (fun t : ℝ ↦ |Real.log t|) (Icc (0 : ℝ) 1) volume :=
    IntegrableOn.congr_fun ((TauCeti.locallyIntegrable_log_norm.integrableOn_isCompact
      isCompact_Icc).norm) (fun t ht ↦ by rw [Real.norm_eq_abs, Real.norm_of_nonneg ht.1])
      measurableSet_Icc
  let e_sub : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft (1 : ℝ)).toMeasurableEquiv
  have hIco_sub : IntegrableOn (fun t : ℝ ↦ |Real.log (1 - t)|) (Ico (0 : ℝ) 1) volume := by
    have hpre : e_sub ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
      ext t; simp only [e_sub, mem_preimage, Homeomorph.toMeasurableEquiv_coe,
        Homeomorph.coe_subLeft, mem_Icc]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    exact (by simpa [e_sub, hpre, Function.comp_def] using
      ((Measure.measurePreserving_sub_left volume 1).integrableOn_comp_preimage
        e_sub.measurableEmbedding (s := Icc (0 : ℝ) 1)).mpr hIcc :
      IntegrableOn (fun t : ℝ ↦ |Real.log (1 - t)|) (Icc (0 : ℝ) 1) volume).mono_set
      Ico_subset_Icc_self
  let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one]⟩
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he_pre : e ⁻¹' (Set.univ.pi fun _ ↦ Ico (0 : ℝ) 1) = (Cube.unit d : Set _) := by
    ext x; simp only [e, mem_preimage, mem_univ_pi, mem_Ico, Cube.mem_coe_iff, Cube.unit_origin,
      Cube.unit_side, Pi.zero_apply, zero_add]; rfl
  have hlift : ∀ g : ℝ → ℝ, IntegrableOn g (Ico (0 : ℝ) 1) volume →
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ g (x i))
        (Cube.unit d : Set _) volume := fun g hg ↦ by
    have hpi : IntegrableOn (fun x : Fin d → ℝ ↦ g (x i)) (Set.univ.pi fun _ ↦ Ico (0 : ℝ) 1)
        volume := by
      rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
      exact ((measurePreserving_eval (fun _ : Fin d ↦ μ) i).integrable_comp
        hg.aestronglyMeasurable).mpr hg
    rw [← he_pre]; exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin d)).integrableOn_comp_preimage e.measurableEmbedding
      (s := Set.univ.pi fun _ ↦ Ico (0 : ℝ) 1)).mpr hpi
  have hlog2 := Real.log_pos one_lt_two
  exact ⟨hlift _ (IntegrableOn.congr_fun ((hIcc.mono_set Ico_subset_Icc_self).div_const
      (Real.log 2)) (fun t _ ↦ by rw [← abs_of_pos hlog2, ← abs_div, Real.log_div_log])
      measurableSet_Ico),
    hlift _ (IntegrableOn.congr_fun (hIco_sub.div_const (Real.log 2))
      (fun t _ ↦ by rw [← abs_of_pos hlog2, ← abs_div, Real.log_div_log]) measurableSet_Ico)⟩

private lemma integrableOn_logb_infDist_frontier_unit [NeZero d] :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2
        (1 / Metric.infDist x (frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))))))
      (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))) volume := by
  let fr := frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))
  refine (integrable_finsetSum Finset.univ fun i _ ↦ (integrableOn_coord_abs_logb i).1.add
    (integrableOn_coord_abs_logb i).2).mono'
    (measurable_logb_div_infDist 1 fr).aestronglyMeasurable ?_
  rw [ae_restrict_iff' (Cube.unit d).measurableSet]; filter_upwards with x hx
  rw [Real.norm_of_nonneg (logb_infDist_frontier_unit_nonneg hx)]
  exact logb_infDist_frontier_unit_le_sum hx

lemma boundaryLogConst_nonneg (d : ℕ) [NeZero d] : 0 ≤ boundaryLogConst d :=
  boundaryLogConst_def d ▸ setIntegral_nonneg (Cube.unit d).measurableSet
    fun _ hx ↦ logb_infDist_frontier_unit_nonneg hx

private noncomputable def unitToCubeHomeo (Q : Cube d) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  (Homeomorph.smul (Units.mk0 Q.side Q.side_pos.ne')).trans
    (Homeomorph.addRight (WithLp.toLp 2 Q.origin))

private lemma unitToCubeHomeo_apply (Q : Cube d) (x : EuclideanSpace ℝ (Fin d)) :
    unitToCubeHomeo Q x = Q.side • x + WithLp.toLp 2 Q.origin := rfl

private lemma unitToCubeHomeo_image_unit [NeZero d] (Q : Cube d) :
    unitToCubeHomeo Q '' (Cube.unit d : Set (EuclideanSpace ℝ (Fin d))) =
      (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  ext y; rw [mem_image]; constructor
  · rintro ⟨x, hx, rfl⟩ i; have hxi := Cube.mem_coe_iff.mp hx i
    simp only [Cube.unit_origin, Cube.unit_side, Pi.zero_apply, zero_add] at hxi
    rw [unitToCubeHomeo_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by linarith [mul_nonneg Q.side_pos.le hxi.1],
      by linarith [mul_lt_mul_of_pos_left hxi.2 Q.side_pos]⟩
  · intro hy; refine ⟨WithLp.toLp 2 fun i ↦ (y i - Q.origin i) / Q.side, fun i ↦ ?_, ?_⟩
    · have hyi := Cube.mem_coe_iff.mp hy i
      simp only [Cube.unit_origin, Cube.unit_side, Pi.zero_apply, zero_add]
      exact ⟨div_nonneg (by linarith) Q.side_pos.le, (div_lt_one Q.side_pos).mpr (by linarith)⟩
    · ext i; rw [unitToCubeHomeo_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change Q.side * ((y i - Q.origin i) / Q.side) + Q.origin i = y i
      rw [mul_div_cancel₀ _ Q.side_pos.ne']; ring

private lemma ae_infDist_frontier_pos [NeZero d] (Q : Cube d) :
    ∀ᵐ x ∂(volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))),
      0 < Metric.infDist x (frontier (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
  (ae_notMem_frontier_cube Q).mono fun _ hx ↦ (isClosed_frontier.notMem_iff_infDist_pos (by
    rw [← unitToCubeHomeo_image_unit Q, ← (unitToCubeHomeo Q).image_frontier]
    exact frontier_unit_nonempty.image _)).mp hx

private lemma infDist_frontier_cube_unitToCube [NeZero d] (Q : Cube d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist (unitToCubeHomeo Q x) (frontier (Q : Set (EuclideanSpace ℝ (Fin d)))) =
      Q.side * Metric.infDist x (frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hdist (z y : EuclideanSpace ℝ (Fin d)) :
      dist (unitToCubeHomeo Q z) (unitToCubeHomeo Q y) = Q.side * dist z y := by
    rw [unitToCubeHomeo_apply, unitToCubeHomeo_apply, dist_add_right, dist_eq_norm, ← smul_sub,
      norm_smul, Real.norm_of_nonneg Q.side_pos.le, ← dist_eq_norm]
  rw [← unitToCubeHomeo_image_unit Q, ← (unitToCubeHomeo Q).image_frontier]
  refine le_antisymm ?_ ((Metric.le_infDist (frontier_unit_nonempty.image _)).mpr
    fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ (hdist x y) ▸ mul_le_mul_of_nonneg_left
      (Metric.infDist_le_dist_of_mem hy) Q.side_pos.le)
  have _ : Nonempty (frontier (Cube.unit d : Set (EuclideanSpace ℝ (Fin d)))) :=
    frontier_unit_nonempty.to_subtype
  conv_rhs => rw [Metric.infDist_eq_iInf]
  rw [Real.mul_iInf_of_nonneg Q.side_pos.le]
  exact le_ciInf fun y ↦ (hdist x y.1) ▸ Metric.infDist_le_dist_of_mem (mem_image_of_mem _ y.2)

private lemma integrableOn_and_setIntegral_logb_infDist_frontier [NeZero d] (Q : Cube d) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.logb 2 (1 / Metric.infDist x (frontier (Q : Set (EuclideanSpace ℝ (Fin d))))))
      (Q : Set (EuclideanSpace ℝ (Fin d))) volume ∧
    ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
        Real.logb 2 (1 / Metric.infDist x (frontier (Q : Set (EuclideanSpace ℝ (Fin d))))) =
      Q.vol * (Real.logb 2 (1 / Q.side) + boundaryLogConst d) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := Cube.unit d
  let S : Set (EuclideanSpace ℝ (Fin d)) := Q
  let o : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 Q.origin
  let f := fun y : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist y (frontier S))
  have hQ_eq : S = (fun z ↦ z + o) '' (Q.side • U) := by
    rw [show S = (Q : Set _) from rfl, ← unitToCubeHomeo_image_unit Q]; ext y
    simp only [mem_image, unitToCubeHomeo_apply]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨Q.side • x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  let e_add := (Homeomorph.addRight o).toMeasurableEquiv
  let e_smul : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smul (Units.mk0 Q.side Q.side_pos.ne')).toMeasurableEquiv
  have hcongr : (fun x ↦ f (Q.side • x + o)) =ᵐ[volume.restrict U]
      fun x ↦ Real.logb 2 (1 / Q.side) + Real.logb 2 (1 / Metric.infDist x (frontier U)) := by
    filter_upwards [ae_infDist_frontier_pos (Cube.unit d)] with x hpos
    change Real.logb 2 (1 / Metric.infDist (unitToCubeHomeo Q x) (frontier S)) = _
    rw [show S = (Q : Set _) from rfl, infDist_frontier_cube_unitToCube Q x, one_div, mul_inv,
      Real.logb_mul (inv_ne_zero Q.side_pos.ne') (inv_ne_zero hpos.ne'), one_div, one_div]
  have hconst : IntegrableOn (fun _ ↦ Real.logb 2 (1 / Q.side)) U volume :=
    integrableOn_const (Cube.unit d).volume_ne_top
  refine ⟨?_, ?_⟩
  · change IntegrableOn f S volume
    rw [hQ_eq, (measurePreserving_add_right volume o).integrableOn_image e_add.measurableEmbedding
        (s := Q.side • U) (f := f)]
    have hsmul_pre : e_smul ⁻¹' (Q.side • U) = U := by
      ext x; simp only [e_smul, mem_preimage, mem_smul_set_iff_inv_smul_mem₀ Q.side_pos.ne']
      change Q.side⁻¹ • (Q.side • x) ∈ U ↔ x ∈ U
      rw [smul_smul, inv_mul_cancel₀ Q.side_pos.ne', one_smul]
    have hres := congrArg (Measure.restrict · (Q.side • U)) (Measure.map_addHaar_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) Q.side_pos.ne')
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ Q.side • x) = ⇑e_smul from rfl,
      e_smul.measurableEmbedding.restrict_map, hsmul_pre, Measure.restrict_smul] at hres
    have hne : ENNReal.ofReal |(Q.side ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos]; exact inv_ne_zero (pow_ne_zero _
        Q.side_pos.ne')
    change IntegrableOn (fun z ↦ f (z + o)) (Q.side • U) volume
    rw [IntegrableOn, ← integrable_smul_measure hne ENNReal.ofReal_ne_top, ← hres,
      e_smul.measurableEmbedding.integrable_map_iff]
    exact (hconst.add integrableOn_logb_infDist_frontier_unit).congr_fun_ae hcongr.symm
  · change ∫ y in S, f y = _
    have h1 : ∫ y in S, f y = ∫ z in Q.side • U, f (z + o) := by
      conv_lhs => rw [hQ_eq]
      exact (measurePreserving_add_right volume o).setIntegral_image_emb
        e_add.measurableEmbedding f _
    have hs := Measure.setIntegral_comp_smul_of_pos volume (fun z ↦ f (z + o)) U Q.side_pos
    rw [finrank_euclideanSpace_fin] at hs
    rw [h1, show ∫ z in Q.side • U, f (z + o) = Q.vol * ∫ x in U, f (Q.side • x + o) from by
        rw [hs, smul_eq_mul, ← Cube.vol_def, mul_inv_cancel_left₀ Q.vol_ne_zero],
      integral_congr_ae hcongr, integral_add hconst integrableOn_logb_infDist_frontier_unit]
    simp only [U, setIntegral_const, Measure.real_def, (Cube.unit d).toReal_volume_eq,
      Cube.unit_vol, smul_eq_mul, one_mul, boundaryLogConst_def]

/-- Integrability of $\log_2(1 / \mathrm{dist}(x, \partial Q))$ over any cube $Q$. -/
theorem integrableOn_logb_infDist_frontier [NeZero d] (Q : Cube d) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.logb 2 (1 / Metric.infDist x (frontier (Q : Set (EuclideanSpace ℝ (Fin d))))))
      (Q : Set (EuclideanSpace ℝ (Fin d))) volume :=
  (integrableOn_and_setIntegral_logb_infDist_frontier Q).1

/-- Exact integral of $\log_2(1 / \mathrm{dist}(x, \partial Q))$ over a cube $Q$. -/
lemma setIntegral_logb_infDist_frontier_eq [NeZero d] (Q : Cube d) :
    ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
        Real.logb 2 (1 / Metric.infDist x (frontier (Q : Set (EuclideanSpace ℝ (Fin d))))) =
      Q.vol * (Real.logb 2 (1 / Q.side) + boundaryLogConst d) :=
  (integrableOn_and_setIntegral_logb_infDist_frontier Q).2

/-- Average of $\log_2(1 / \mathrm{dist}(x, \partial Q))$ over a cube $Q$. -/
theorem average_logb_infDist_frontier_eq [NeZero d] (Q : Cube d) :
    (⨍ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
      Real.logb 2 (1 / Metric.infDist x (frontier (Q : Set (EuclideanSpace ℝ (Fin d)))))) =
        Real.logb 2 (1 / Q.side) + boundaryLogConst d := by
  rw [setAverage_eq, Measure.real_def, Q.toReal_volume_eq, setIntegral_logb_infDist_frontier_eq Q,
    smul_eq_mul, inv_mul_cancel_left₀ Q.vol_ne_zero]

private lemma setIntegral_logb_div_infDist_frontier [NeZero d] (Q : Cube d) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.logb 2 (c / Metric.infDist x (frontier (Q : Set (EuclideanSpace ℝ (Fin d))))))
      (Q : Set (EuclideanSpace ℝ (Fin d))) volume ∧
    ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
        Real.logb 2 (c / Metric.infDist x (frontier (Q : Set (EuclideanSpace ℝ (Fin d))))) =
      Q.vol * (Real.logb 2 (c / Q.side) + boundaryLogConst d) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Q; let fr := frontier S
  have h1 : IntegrableOn (fun _ ↦ Real.logb 2 c) S volume := integrableOn_const Q.volume_ne_top
  have h2 := integrableOn_logb_infDist_frontier Q
  have hcongr : (fun x ↦ Real.logb 2 (c / Metric.infDist x fr)) =ᵐ[volume.restrict S]
      fun x ↦ Real.logb 2 c + Real.logb 2 (1 / Metric.infDist x fr) :=
    (ae_infDist_frontier_pos Q).mono fun _ hpos ↦ logb_div_eq hc.ne' hpos.ne'
  refine ⟨(h1.add h2).congr_fun_ae hcongr.symm, ?_⟩
  rw [integral_congr_ae hcongr, integral_add h1 h2, setIntegral_const, Measure.real_def,
    Q.toReal_volume_eq, smul_eq_mul, setIntegral_logb_infDist_frontier_eq Q,
    logb_div_eq hc.ne' Q.side_pos.ne']; ring

/-- Any point in a cube $Q$ lies within distance $\ell(Q)$ of the boundary $\partial Q$. -/
lemma infDist_frontier_cube_le_side [NeZero d] {Q : Cube d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (Q : Set (EuclideanSpace ℝ (Fin d)))) :
    Metric.infDist x (frontier (Q : Set (EuclideanSpace ℝ (Fin d)))) ≤ Q.side := by
  obtain ⟨x₀, hx₀, rfl⟩ := (unitToCubeHomeo_image_unit Q).symm ▸ hx
  rw [infDist_frontier_cube_unitToCube]
  exact mul_le_of_le_one_right Q.side_pos.le (infDist_frontier_unit_le_one hx₀)

end BoundaryLogIntegral

/-! ### Proposition 2 (`p_en`): Entropy and Essential-Infimum Bounds -/

section EntropyAndEssInf

variable {d : ℕ}

private lemma infDist_lt_two_sqrt_mul_side [NeZero d] {R Q' : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hQ' : Q' ∈ R.maximalFree E)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Q' : Set (EuclideanSpace ℝ (Fin d)))) :
    Metric.infDist x E < 2 * √(d : ℝ) * Q'.side := by
  obtain ⟨y, hy_par, hyE⟩ := maximalFree_parent_nonempty hQ'
  have hdist := (R.dyadicParent Q').dist_lt_of_mem (R.subset_dyadicParent hQ'.1 hx) hy_par
  rw [R.dyadicParent_side hQ'.1 hQ'.2.1] at hdist
  exact (Metric.infDist_le_dist_of_mem hyE).trans_lt
    ((by ring : √(d : ℝ) * (2 * Q'.side) = 2 * √(d : ℝ) * Q'.side) ▸ hdist)

private lemma infDist_frontier_le_infDist [NeZero d] {Q' : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_ne : E.Nonempty)
    (hdisj : Disjoint (Q' : Set (EuclideanSpace ℝ (Fin d))) E)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Q' : Set (EuclideanSpace ℝ (Fin d)))) :
    Metric.infDist x (frontier (Q' : Set (EuclideanSpace ℝ (Fin d)))) ≤ Metric.infDist x E := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Q'
  by_cases hx_fr : x ∈ frontier S
  · change Metric.infDist x (frontier S) ≤ _; rw [Metric.infDist_zero_of_mem hx_fr]
    exact Metric.infDist_nonneg
  · refine (Metric.le_infDist hE_ne).mpr fun y hyE ↦ ?_
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • y
    have hconn : IsConnected (γ '' Icc (0 : ℝ) 1) := (isConnected_Icc zero_le_one).image γ
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
    have hmeet : ((γ '' Icc (0 : ℝ) 1) ∩ frontier S).Nonempty := by
      by_contra hnot; rw [Set.not_nonempty_iff_eq_empty] at hnot
      rcases hconn.isPreconnected.subset_or_subset isOpen_interior
          (isOpen_compl_iff.mpr isClosed_closure) (Set.disjoint_left.mpr fun _ hi he ↦
            he (subset_closure (interior_subset hi))) (fun z hz ↦ by
              by_contra hnu; simp only [mem_union, mem_compl_iff, not_or, not_not] at hnu
              exact hnot.subset ⟨hz, hnu.2, hnu.1⟩) with hL | hR
      · have h1 := hL ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
        simp only [γ, sub_self, zero_smul, one_smul, zero_add] at h1
        exact Set.disjoint_right.mp hdisj hyE (interior_subset h1)
      · have h1 := hR ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
        simp only [γ, sub_zero, one_smul, zero_smul, add_zero] at h1; exact h1 (subset_closure hx)
    obtain ⟨_, ⟨t, ht, rfl⟩, hz_fr⟩ := hmeet
    refine (Metric.infDist_le_dist_of_mem hz_fr).trans ?_
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x (γ t),
      show γ t - x = t • (y - x) from by simp only [γ]; module,
      norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm, dist_comm]
    exact mul_le_of_le_one_left dist_nonneg ht.2

private lemma two_sqrt_pos [NeZero d] : 0 < 2 * √(d : ℝ) :=
  mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))

private lemma logb_two_sqrt_ge_one [NeZero d] : 1 ≤ Real.logb 2 (2 * √(d : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have hsq : (1 : ℝ) ≤ √(d : ℝ) := by simpa using Real.sqrt_le_sqrt hd1
  rw [← Real.logb_self_eq_one one_lt_two]; exact Real.logb_le_logb_of_le one_lt_two two_pos
    (by linarith)

private lemma ae_logb_scaled_nonneg [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    0 ≤ᵐ[volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E) := by
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hE), ae_restrict_mem R.measurableSet]
    with x hxcl hxR
  obtain ⟨Q', hQ'F, hxQ'⟩ := mem_iUnion₂.mp (R.sdiff_closure_subset_iUnion_maximalFree hRE
    ⟨hxR, hxcl⟩)
  exact Real.logb_nonneg one_lt_two ((one_le_div (infDist_pos_of_notMem_closure
    ⟨hRE.choose, hRE.choose_spec.2⟩ hxcl)).mpr ((infDist_lt_two_sqrt_mul_side hQ'F hxQ').le.trans
      (mul_le_mul_of_nonneg_left (side_le_of_mem_dyadicDecomp hQ'F.1) (by positivity))))

/-- Upper `ℝ≥0∞` bound on the maximal-free entropy sum in terms of $\log_2(2\sqrt{d}\,\ell(R) /
\mathrm{dist}(x, E))$. -/
theorem entropy_sum_dist_ennreal_le [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    ∑' Q' : R.maximalFree E,
        volume (Q'.1 : Set (EuclideanSpace ℝ (Fin d))) *
          ENNReal.ofReal (Real.logb 2 (R.side / Q'.1.side)) ≤
      ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        ENNReal.ofReal (Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E)) ∂volume := by
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  have _ : Countable (R.maximalFree E) := (R.countable_maximalFree E).to_subtype
  have hterm : ∀ Q' : R.maximalFree E, volume (cs Q'.1) * ENNReal.ofReal
      (Real.logb 2 (R.side / Q'.1.side)) ≤ ∫⁻ x in cs Q'.1,
        ENNReal.ofReal (Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E)) ∂volume := by
    intro Q'
    rw [mul_comm, ← setLIntegral_const (cs Q'.1) _, show ∫⁻ _ in cs Q'.1,
        ENNReal.ofReal (Real.logb 2 (R.side / Q'.1.side)) ∂volume = ∫⁻ _ in cs Q'.1 \ closure E,
          ENNReal.ofReal (Real.logb 2 (R.side / Q'.1.side)) ∂volume from
      (setLIntegral_congr (ae_eq_set.mpr ⟨by simp, measure_mono_null (fun x hx ↦ by
        by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩) hE⟩)).symm]
    refine le_trans (setLIntegral_mono' (Q'.1.measurableSet.diff measurableSet_closure)
      fun x ⟨hxQ', hxcl⟩ ↦ ENNReal.ofReal_le_ofReal (Real.logb_le_logb_of_le one_lt_two
        (div_pos R.side_pos Q'.1.side_pos) (by
          rw [div_le_div_iff₀ Q'.1.side_pos (infDist_pos_of_notMem_closure
            ⟨hRE.choose, hRE.choose_spec.2⟩ hxcl)]
          exact (mul_le_mul_of_nonneg_left (infDist_lt_two_sqrt_mul_side Q'.2 hxQ').le
            R.side_pos.le).trans_eq (by ring)))) (lintegral_mono_set Set.sdiff_subset)
  calc ∑' Q' : R.maximalFree E, volume (cs Q'.1) * ENNReal.ofReal (Real.logb 2 (R.side / Q'.1.side))
    _ ≤ ∑' Q' : R.maximalFree E, ∫⁻ x in cs Q'.1,
          ENNReal.ofReal (Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E)) ∂volume :=
        tsum_le_tsum hterm
    _ = ∫⁻ x in ⋃ Q' : R.maximalFree E, cs Q'.1,
          ENNReal.ofReal (Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E)) ∂volume :=
        (lintegral_iUnion (fun Q' ↦ Q'.1.measurableSet) (fun (Q₁ Q₂ : R.maximalFree E) hne ↦
          R.pairwiseDisjoint_maximalFree E Q₁.2 Q₂.2 (fun h ↦ hne (Subtype.ext h))) _).symm
    _ ≤ ∫⁻ x in cs R,
          ENNReal.ofReal (Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E)) ∂volume :=
        lintegral_mono_set (iUnion_subset fun Q' ↦ Cube.subset_of_mem_dyadicDecomp Q'.2.1)

/-- Cube-wise `ℝ≥0∞` upper bound on the integral of $\log_2(c/\mathrm{dist}(x, E))$ over an
$E$-free cube $Q'$. -/
lemma lintegral_logb_div_infDist_cube_le [NeZero d] {Q' : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_ne : E.Nonempty)
    (hdisj : Disjoint (Q' : Set (EuclideanSpace ℝ (Fin d))) E) {c : ℝ} (hc : 0 < c)
    (hle : ∀ x ∈ (Q' : Set (EuclideanSpace ℝ (Fin d))),
      Metric.infDist x (frontier (Q' : Set (EuclideanSpace ℝ (Fin d)))) ≤ c) :
    ∫⁻ x in (Q' : Set (EuclideanSpace ℝ (Fin d))),
        ENNReal.ofReal (Real.logb 2 (c / Metric.infDist x E)) ∂volume ≤
      volume (Q' : Set (EuclideanSpace ℝ (Fin d))) * ENNReal.ofReal (Real.logb 2 (c / Q'.side)) +
        ENNReal.ofReal (boundaryLogConst d) * volume (Q' : Set (EuclideanSpace ℝ (Fin d))) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Q'; let fr := frontier S
  have hle_ae : (fun x ↦ ENNReal.ofReal (Real.logb 2 (c / Metric.infDist x E))) ≤ᵐ[
        volume.restrict S] fun x ↦ ENNReal.ofReal (Real.logb 2 (c / Metric.infDist x fr)) :=
    (ae_infDist_frontier_pos Q').mp ((ae_restrict_mem Q'.measurableSet).mono fun x hxQ' hpos ↦
      ENNReal.ofReal_le_ofReal (Real.logb_le_logb_of_le one_lt_two (div_pos hc (hpos.trans_le
        (infDist_frontier_le_infDist hE_ne hdisj hxQ'))) (div_le_div_of_nonneg_left hc.le hpos
          (infDist_frontier_le_infDist hE_ne hdisj hxQ'))))
  have hnn_fr : 0 ≤ᵐ[volume.restrict S] fun x ↦ Real.logb 2 (c / Metric.infDist x fr) :=
    (ae_infDist_frontier_pos Q').mp ((ae_restrict_mem Q'.measurableSet).mono fun x hxQ' hpos ↦
      Real.logb_nonneg one_lt_two ((one_le_div hpos).mpr (hle x hxQ')))
  have hint_eq := setIntegral_logb_div_infDist_frontier Q' hc
  refine (lintegral_mono_ae hle_ae).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_eq.1 hnn_fr, hint_eq.2,
    ENNReal.ofReal_mul Q'.vol_pos.le, Cube.volume_eq Q']
  by_cases hlog : 0 ≤ Real.logb 2 (c / Q'.side)
  · rw [ENNReal.ofReal_add hlog (boundaryLogConst_nonneg d), mul_add,
      mul_comm (ENNReal.ofReal Q'.vol) (ENNReal.ofReal (boundaryLogConst d))]
  · push Not at hlog; rw [ENNReal.ofReal_of_nonpos hlog.le, mul_zero, zero_add,
      mul_comm (ENNReal.ofReal (boundaryLogConst d))]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- Lower `ℝ≥0∞` bound on the integral of $\log_2(2\sqrt{d}\,\ell(R)/\mathrm{dist}(x, E))$
in terms of the maximal-free entropy sum. -/
theorem dist_entropy_sum_ennreal_le [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        ENNReal.ofReal (Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E)) ∂volume ≤
      (∑' Q' : R.maximalFree E, volume (Q'.1 : Set (EuclideanSpace ℝ (Fin d))) *
          ENNReal.ofReal (Real.logb 2 (R.side / Q'.1.side))) +
        ENNReal.ofReal (Real.logb 2 (2 * √(d : ℝ)) + boundaryLogConst d) *
          volume (R : Set (EuclideanSpace ℝ (Fin d))) := by
  let cs (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) := Q
  have hE_ne : E.Nonempty := ⟨hRE.choose, hRE.choose_spec.2⟩
  have _ : Countable (R.maximalFree E) := (R.countable_maximalFree E).to_subtype
  rw [show (R : Set _) = cs R from rfl, setLIntegral_congr (maximalFree_ae_eq_cube R hE hRE),
    lintegral_iUnion (fun Q' ↦ Q'.1.measurableSet) fun (Q₁ Q₂ : R.maximalFree E) hne ↦
      R.pairwiseDisjoint_maximalFree E Q₁.2 Q₂.2 (fun h ↦ hne (Subtype.ext h))]
  have hterm : ∀ Q' : R.maximalFree E, ∫⁻ x in cs Q'.1, ENNReal.ofReal
      (Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E)) ∂volume ≤
      volume (cs Q'.1) * ENNReal.ofReal (Real.logb 2 (R.side / Q'.1.side)) + ENNReal.ofReal
        (Real.logb 2 (2 * √(d : ℝ)) + boundaryLogConst d) * volume (cs Q'.1) := fun Q' ↦ by
    have hle := lintegral_logb_div_infDist_cube_le hE_ne (maximalFree_disjoint Q'.2)
      (mul_pos two_sqrt_pos R.side_pos) fun x hxQ' ↦
        (infDist_frontier_le_infDist hE_ne (maximalFree_disjoint Q'.2) hxQ').trans
          ((infDist_lt_two_sqrt_mul_side Q'.2 hxQ').le.trans
            (mul_le_mul_of_nonneg_left (side_le_of_mem_dyadicDecomp Q'.2.1) (by positivity)))
    rw [show Real.logb 2 (2 * √(d : ℝ) * R.side / Q'.1.side) = Real.logb 2 (R.side / Q'.1.side)
        + Real.logb 2 (2 * √(d : ℝ)) from by
          rw [Real.logb_div (mul_pos two_sqrt_pos R.side_pos).ne' Q'.1.side_pos.ne',
            Real.logb_mul two_sqrt_pos.ne' R.side_pos.ne', Real.logb_div R.side_pos.ne'
              Q'.1.side_pos.ne']; ring,
      ENNReal.ofReal_add (logb_side_ratio_nonneg Q'.2) (zero_le_one.trans logb_two_sqrt_ge_one),
      mul_add, add_assoc] at hle
    refine hle.trans_eq ?_; congr 1
    rw [ENNReal.ofReal_add (zero_le_one.trans logb_two_sqrt_ge_one) (boundaryLogConst_nonneg d),
      add_mul, mul_comm (volume (cs Q'.1)) _]
  calc ∑' Q' : R.maximalFree E, ∫⁻ x in cs Q'.1,
          ENNReal.ofReal (Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E)) ∂volume
    _ ≤ ∑' Q' : R.maximalFree E, (volume (cs Q'.1) * ENNReal.ofReal (Real.logb 2 (R.side /
          Q'.1.side)) + ENNReal.ofReal (Real.logb 2 (2 * √(d : ℝ)) + boundaryLogConst d) *
          volume (cs Q'.1)) := tsum_le_tsum hterm
    _ = (∑' Q' : R.maximalFree E, volume (cs Q'.1) * ENNReal.ofReal (Real.logb 2 (R.side /
          Q'.1.side))) + ENNReal.ofReal (Real.logb 2 (2 * √(d : ℝ)) + boundaryLogConst d) *
          volume (cs R) := by rw [tsum_add, ENNReal.tsum_mul_left, R.tsum_volume_maximalFree hRE hE]

private lemma ae_logb_scaled_eq [NeZero d] (R : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : volume (closure E) = 0) (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E)) =ᵐ[
        volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ Real.logb 2 (2 * √(d : ℝ) * R.side) + Real.logb 2 (1 / Metric.infDist x E) :=
  (ae_infDist_pos R hE ⟨hRE.choose, hRE.choose_spec.2⟩).mono fun _ hpos ↦
    logb_div_eq (mul_pos two_sqrt_pos R.side_pos).ne' hpos.ne'

private lemma integrableOn_logb_scaled_iff [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E))
        (R : Set (EuclideanSpace ℝ (Fin d))) volume ↔
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
          Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E))
        (R : Set (EuclideanSpace ℝ (Fin d))) volume := by
  have hconst : IntegrableOn (fun _ ↦ Real.logb 2 (2 * √(d : ℝ) * R.side))
      (R : Set (EuclideanSpace ℝ (Fin d))) volume := integrableOn_const R.volume_ne_top
  have hae := ae_logb_scaled_eq R hE hRE
  exact ⟨fun hint ↦ (hconst.add hint).congr_fun_ae hae.symm,
    fun hint ↦ (hint.sub hconst).congr_fun_ae (hae.mono fun x hx ↦ by
      change Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E) -
        Real.logb 2 (2 * √(d : ℝ) * R.side) = Real.logb 2 (1 / Metric.infDist x E); linarith)⟩

private lemma maximalFree_scaled_split [NeZero d] (R : Cube d)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side)) =
      fun Q' ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side) + Q'.1.vol * Real.logb 2 R.side := by
  ext Q'; rw [logb_div_eq R.side_pos.ne' Q'.1.side_pos.ne']; ring

/-- Equivalence between summability of the maximal-free entropy series and integrability of
$\log_2(1 / \mathrm{dist}(x, E))$ over $R$. -/
theorem summable_maximalFree_entropy_iff_integrableOn [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty) :
    Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ↔
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E))
        (R : Set (EuclideanSpace ℝ (Fin d))) volume := by
  have hcs := (summable_vol_maximalFree R hE hRE).mul_right (Real.logb 2 R.side)
  have hiff : Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ↔
      Summable (fun Q' : R.maximalFree E ↦ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side)) := by
    rw [maximalFree_scaled_split R E]; exact ⟨fun h ↦ h.add hcs, fun h ↦ by simpa using h.sub hcs⟩
  rw [hiff, integrableOn_logb_scaled_iff R hE hRE, summable_iff_tsum_ofReal_ne_top
    (fun Q' ↦ mul_nonneg Q'.1.vol_pos.le (logb_side_ratio_nonneg Q'.2))]
  have hsum_enn : (∑' Q' : R.maximalFree E, ENNReal.ofReal (Q'.1.vol * Real.logb 2
      (R.side / Q'.1.side))) = ∑' Q' : R.maximalFree E, volume (Q'.1 : Set
        (EuclideanSpace ℝ (Fin d))) * ENNReal.ofReal (Real.logb 2 (R.side / Q'.1.side)) :=
    tsum_congr fun Q' ↦ by rw [ENNReal.ofReal_mul Q'.1.vol_pos.le, Cube.volume_eq]
  have hint_enn : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2
        (2 * √(d : ℝ) * R.side / Metric.infDist x E)) (R : Set _) volume ↔
      (∫⁻ x in (R : Set _), ENNReal.ofReal (Real.logb 2
        (2 * √(d : ℝ) * R.side / Metric.infDist x E)) ∂volume) < ⊤ := by
    have hnn := ae_logb_scaled_nonneg R hE hRE
    refine ⟨fun hg ↦ (ofReal_integral_eq_lintegral_ofReal hg hnn ▸ ENNReal.ofReal_lt_top),
      fun hlt ↦ ⟨(measurable_logb_div_infDist _ E).aestronglyMeasurable, by
        rw [hasFiniteIntegral_def, lintegral_congr_ae (hnn.mono fun x hx ↦
          (Real.eNorm_eq_ofReal_abs _).trans (congrArg ENNReal.ofReal (abs_of_nonneg hx)))]
        exact hlt⟩⟩
  rw [hsum_enn, hint_enn]
  exact ⟨fun hne ↦ (dist_entropy_sum_ennreal_le R hE hRE).trans_lt (ENNReal.add_lt_top.mpr
    ⟨lt_top_iff_ne_top.mpr hne, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr R.volume_ne_top)⟩),
    fun hlt ↦ ((entropy_sum_dist_ennreal_le R hE hRE).trans_lt hlt).ne⟩

/-- Dimension-dependent constant for the finite-entropy comparison bound. -/
noncomputable def entropyBoundConst (d : ℕ) [NeZero d] : ℝ :=
  max (Real.logb 2 (2 * √(d : ℝ))) (boundaryLogConst d) + 1

lemma entropyBoundConst_def (d : ℕ) [NeZero d] :
    entropyBoundConst d = max (Real.logb 2 (2 * √(d : ℝ))) (boundaryLogConst d) + 1 := rfl

lemma entropyBoundConst_pos (d : ℕ) [NeZero d] : 0 < entropyBoundConst d := by
  have h1 := logb_two_sqrt_ge_one.trans (le_max_left (Real.logb 2 (2 * √(d : ℝ)))
    (boundaryLogConst d)); rw [entropyBoundConst_def]; linarith

/-- Two-sided finite-entropy comparison between the maximal-free dyadic entropy sum and the
integral of $\log_2(1/\mathrm{dist}(x, E))$ over $R$. -/
lemma entropy_sum_dist_two_sided [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    (hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E))
      (R : Set (EuclideanSpace ℝ (Fin d))) volume) :
    (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) -
        (∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), Real.logb 2 (1 / Metric.infDist x E)) ≤
      Real.logb 2 (2 * √(d : ℝ)) * R.vol ∧
    (∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), Real.logb 2 (1 / Metric.infDist x E)) -
        (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤
      boundaryLogConst d * R.vol := by
  have hsum := (summable_maximalFree_entropy_iff_integrableOn R hE hRE).mpr hint
  have hsum_vol := summable_vol_maximalFree R hE hRE
  have hsum_eq : ∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (R.side / Q'.1.side) =
      (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) +
        R.vol * Real.logb 2 R.side := by
    rw [maximalFree_scaled_split R E, hsum.tsum_add (hsum_vol.mul_right _),
      tsum_mul_right, tsum_vol_maximalFree R hE hRE]
  have hint_eq : ∫ x in (R : Set _), Real.logb 2 (2 * √(d : ℝ) * R.side / Metric.infDist x E) =
      R.vol * Real.logb 2 (2 * √(d : ℝ) * R.side) +
        ∫ x in (R : Set _), Real.logb 2 (1 / Metric.infDist x E) := by
    rw [integral_congr_ae (ae_logb_scaled_eq R hE hRE), integral_add
      (integrableOn_const R.volume_ne_top) hint, setIntegral_const, Measure.real_def,
      R.toReal_volume_eq, smul_eq_mul]
  have hnn := ae_logb_scaled_nonneg R hE hRE
  have htnn : ∀ Q' : R.maximalFree E, 0 ≤ Q'.1.vol * Real.logb 2 (R.side / Q'.1.side) :=
    fun Q' ↦ mul_nonneg Q'.1.vol_pos.le (logb_side_ratio_nonneg Q'.2)
  have hsum_enn : (∑' Q' : R.maximalFree E, volume (Q'.1 : Set (EuclideanSpace ℝ (Fin d))) *
        ENNReal.ofReal (Real.logb 2 (R.side / Q'.1.side))) =
      ENNReal.ofReal (∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (R.side / Q'.1.side)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg htnn
      ((maximalFree_scaled_split R E) ▸ hsum.add (hsum_vol.mul_right _))]
    exact tsum_congr fun Q' ↦ by rw [Cube.volume_eq, ENNReal.ofReal_mul Q'.1.vol_pos.le]
  have hint_enn := (ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_logb_scaled_iff R hE hRE).mp hint) hnn).symm
  have hc_nn : 0 ≤ Real.logb 2 (2 * √(d : ℝ)) + boundaryLogConst d :=
    add_nonneg (zero_le_one.trans logb_two_sqrt_ge_one) (boundaryLogConst_nonneg d)
  have hup := entropy_sum_dist_ennreal_le R hE hRE
  rw [hsum_enn, hint_enn, ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn)] at hup
  have hlo := dist_entropy_sum_ennreal_le R hE hRE
  rw [hsum_enn, hint_enn, Cube.volume_eq, ← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_add
    (tsum_nonneg htnn) (mul_nonneg hc_nn R.vol_pos.le), ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (tsum_nonneg htnn) (mul_nonneg hc_nn R.vol_pos.le))] at hlo
  rw [hsum_eq, hint_eq, Real.logb_mul two_sqrt_pos.ne' R.side_pos.ne', mul_add] at hup hlo
  rw [add_mul, mul_comm (Real.logb 2 (2 * √(d : ℝ))) R.vol,
    mul_comm (boundaryLogConst d) R.vol] at hlo; exact ⟨by linarith, by linarith⟩

/-- Quantitative finite-entropy comparison between the maximal-free entropy sum and the
integral of $\log_2(1/\mathrm{dist}(x, E))$ over $R$. -/
theorem entropy_sum_dist_abs_lt [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    (hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E))
      (R : Set (EuclideanSpace ℝ (Fin d))) volume) :
    |(∑' Q' : R.maximalFree E, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) -
        ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), Real.logb 2 (1 / Metric.infDist x E)| <
      entropyBoundConst d * R.vol := by
  obtain ⟨hup, hlo⟩ := entropy_sum_dist_two_sided R hE hRE hint
  have := mul_le_mul_of_nonneg_right (le_max_right (Real.logb 2 (2 * √(d : ℝ)))
    (boundaryLogConst d)) R.vol_pos.le
  have := mul_le_mul_of_nonneg_right (le_max_left (Real.logb 2 (2 * √(d : ℝ)))
    (boundaryLogConst d)) R.vol_pos.le
  rw [entropyBoundConst_def]; exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt
    (mul_lt_mul_of_pos_right (lt_add_one _) R.vol_pos)

/-- Dimension-dependent constant for the essential-infimum comparison bound. -/
noncomputable def essInfBoundConst (d : ℕ) : ℝ :=
  max (Real.logb 2 (2 * √(d : ℝ))) 2 + 1

lemma essInfBoundConst_def (d : ℕ) :
    essInfBoundConst d = max (Real.logb 2 (2 * √(d : ℝ))) 2 + 1 := rfl

lemma essInfBoundConst_pos (d : ℕ) : 0 < essInfBoundConst d := by
  rw [essInfBoundConst_def]; linarith [le_max_right (Real.logb 2 (2 * √(d : ℝ))) 2]

private lemma largestFree_lower_bound_on_sdiff [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    {M : Cube d} (hM : R.IsLargestFreeCube E M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (R : Set (EuclideanSpace ℝ (Fin d))) \ closure E) :
    Real.logb 2 (1 / M.side) - Real.logb 2 (2 * √(d : ℝ)) ≤
      Real.logb 2 (1 / Metric.infDist x E) := by
  obtain ⟨Q', hQ'F, hxQ'⟩ := mem_iUnion₂.mp (R.sdiff_closure_subset_iUnion_maximalFree hRE hx)
  have hlog := Real.logb_le_logb_of_le one_lt_two
    (one_div_pos.mpr (mul_pos two_sqrt_pos M.side_pos)) (one_div_le_one_div_of_le
      (infDist_pos_of_notMem_closure ⟨hRE.choose, hRE.choose_spec.2⟩ hx.2)
      ((infDist_lt_two_sqrt_mul_side hQ'F hxQ').le.trans
        (mul_le_mul_of_nonneg_left (R.maximalFree_subset_largestFree_side hM hQ'F)
          (by positivity))))
  rwa [show Real.logb 2 (1 / (2 * √(d : ℝ) * M.side)) = Real.logb 2 (1 / M.side) -
    Real.logb 2 (2 * √(d : ℝ)) from by rw [Real.logb_div one_ne_zero (mul_pos two_sqrt_pos
      M.side_pos).ne', Real.logb_div one_ne_zero M.side_pos.ne',
      Real.logb_mul two_sqrt_pos.ne' M.side_pos.ne', Real.logb_one]; ring] at hlog

private lemma ball_center_logb_le [NeZero d] {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE_ne : E.Nonempty) {M : Cube d} (hdisj : Disjoint (M : Set (EuclideanSpace ℝ (Fin d))) E)
    {x : EuclideanSpace ℝ (Fin d)} (hxB : x ∈ Metric.ball M.center (M.side / 4)) :
    Real.logb 2 (1 / Metric.infDist x E) ≤ Real.logb 2 (1 / M.side) + 2 := by
  have hc : M.side / 2 ≤ Metric.infDist M.center E := (Metric.le_infDist hE_ne).mpr fun y hyE ↦ by
    by_contra hlt; push Not at hlt; exact Set.disjoint_right.mp hdisj hyE
      (M.ball_center_subset (by rw [Metric.mem_ball, dist_comm]; exact hlt))
  have hdist : M.side / 4 ≤ Metric.infDist x E := (Metric.le_infDist hE_ne).mpr fun y hyE ↦ by
    have hy := hc.trans (Metric.infDist_le_dist_of_mem hyE)
    have hx : dist M.center x < M.side / 4 := by simpa [Metric.mem_ball, dist_comm] using hxB
    linarith [dist_triangle M.center x y]
  have hinv : 1 / Metric.infDist x E ≤ 4 / M.side := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by linarith [M.side_pos]) hdist) M.side_pos]; linarith
  exact (Real.logb_le_logb_of_le one_lt_two
    (one_div_pos.mpr (lt_of_lt_of_le (by linarith [M.side_pos]) hdist)) hinv).trans_eq (by
      rw [Real.logb_div (by norm_num) M.side_pos.ne', show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one, one_div,
        Real.logb_inv]; ring)

private lemma abs_sub_lt_essInfBoundConst {a b : ℝ}
    (hlo : a - Real.logb 2 (2 * √(d : ℝ)) ≤ b) (hhi : b ≤ a + 2) :
    |a - b| < essInfBoundConst d := by
  have h1 := le_max_right (Real.logb 2 (2 * √(d : ℝ))) 2
  rw [essInfBoundConst_def]; exact (abs_le.mpr ⟨by linarith,
    (by linarith : a - b ≤ Real.logb 2 (2 * √(d : ℝ))).trans (le_max_left _ _)⟩).trans_lt
      (lt_add_one _)

/-- Quantitative comparison between $\log_2(1/\ell(M(R)))$ and
$\mathrm{essinf}_R \log_2(1/\mathrm{dist}(x, E))$ when $R \cap E \neq \emptyset$. -/
theorem largestFree_logb_sub_essInf_abs_lt [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    {M : Cube d} (hM : R.IsLargestFreeCube E M) :
    |Real.logb 2 (1 / M.side) -
        essInf (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E))
          (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d))))| <
      essInfBoundConst d := by
  let f := fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E)
  let μ := volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))
  let L := Real.logb 2 (1 / M.side) - Real.logb 2 (2 * √(d : ℝ))
  have hL_mem : μ {x | f x < L} = 0 := by
    have hae : ∀ᵐ x ∂μ, L ≤ f x :=
      (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE)).mp ((ae_restrict_mem R.measurableSet).mono
        fun _ hxR hxcl ↦ largestFree_lower_bound_on_sdiff R hRE hM ⟨hxR, hxcl⟩)
    rw [ae_iff] at hae; convert hae using 2; ext x; simp [not_le]
  have hB_pos : 0 < μ (Metric.ball M.center (M.side / 4)) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left fun _ hx ↦
      Cube.subset_of_mem_dyadicDecomp hM.1 (M.ball_center_subset
        (Metric.ball_subset_ball (by linarith [M.side_pos]) hx))]
    exact Metric.measure_ball_pos volume M.center (by linarith [M.side_pos])
  have hS_bdd : ∀ a ∈ {a : ℝ | μ {x | f x < a} = 0}, a ≤ Real.logb 2 (1 / M.side) + 2 :=
    fun a ha ↦ by
      by_contra hlt; push Not at hlt
      exact (hB_pos.trans_le (measure_mono fun x hx ↦ (ball_center_logb_le ⟨hRE.choose,
        hRE.choose_spec.2⟩ hM.2.1 hx).trans_lt hlt)).ne' ha
  exact abs_sub_lt_essInfBoundConst ((essInf_eq_sSup μ f).symm ▸ le_csSup ⟨_, hS_bdd⟩ hL_mem)
    ((essInf_eq_sSup μ f).symm ▸ csSup_le ⟨L, hL_mem⟩ hS_bdd)

/-- Variant of the infimum comparison using pointwise $\inf_{R \setminus \overline{E}}$. -/
theorem largestFree_logb_sub_sInf_abs_lt [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : volume (closure E) = 0)
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    {M : Cube d} (hM : R.IsLargestFreeCube E M) :
    |Real.logb 2 (1 / M.side) -
        sInf ((fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E)) ''
          ((R : Set (EuclideanSpace ℝ (Fin d))) \ closure E))| <
      essInfBoundConst d := by
  let f := fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (1 / Metric.infDist x E)
  let T : Set ℝ := f '' ((R : Set (EuclideanSpace ℝ (Fin d))) \ closure E)
  have hdiff_ne : ((R : Set (EuclideanSpace ℝ (Fin d))) \ closure E).Nonempty := by
    by_contra hnot; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hnot
    exact R.volume_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hnot).trans_eq hE))
  have hMc_mem : M.center ∈ (R : Set (EuclideanSpace ℝ (Fin d))) \ closure E := by
    refine ⟨Cube.subset_of_mem_dyadicDecomp hM.1 M.center_mem, fun hcl ↦ ?_⟩
    obtain ⟨y, hy1, hy2⟩ := Metric.mem_closure_iff.mp hcl (M.side / 2) (half_pos M.side_pos)
    exact Set.disjoint_left.mp hM.2.1 (M.ball_center_subset
      (by rw [Metric.mem_ball, dist_comm]; exact hy2)) hy1
  have hT_bdd : BddBelow T := ⟨Real.logb 2 (1 / M.side) - Real.logb 2 (2 * √(d : ℝ)),
    fun _ ⟨_, hx, hfx⟩ ↦ hfx ▸ largestFree_lower_bound_on_sdiff R hRE hM hx⟩
  exact abs_sub_lt_essInfBoundConst (le_csInf (hdiff_ne.image f) fun _ ⟨_, hx, hfx⟩ ↦
      hfx ▸ largestFree_lower_bound_on_sdiff R hRE hM hx)
    ((csInf_le hT_bdd (mem_image_of_mem f hMc_mem)).trans (ball_center_logb_le ⟨hRE.choose,
      hRE.choose_spec.2⟩ hM.2.1 (Metric.mem_ball_self (by linarith [M.side_pos]))))

/-- Full-cube supremum-distance form of the largest-free-cube logarithmic comparison:
$\left|\log_2(1/\ell(M(R))) - \log_2(1/\sup_{x \in R} \mathrm{dist}(x, E))\right| < C(d)$. -/
theorem largestFree_logb_sub_logb_inv_sSup_abs_lt [NeZero d] (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    {M : Cube d} (hM : R.IsLargestFreeCube E M) :
    |Real.logb 2 (1 / M.side) -
        Real.logb 2 (1 / sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist x E) ''
          (R : Set (EuclideanSpace ℝ (Fin d)))))| <
      essInfBoundConst d := by
  let D : Set ℝ := (fun x : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist x E) ''
    (R : Set (EuclideanSpace ℝ (Fin d)))
  have hE_ne : E.Nonempty := ⟨hRE.choose, hRE.choose_spec.2⟩
  have hMc_ge : M.side / 2 ≤ Metric.infDist M.center E := (Metric.le_infDist hE_ne).mpr
    fun y hyE ↦ by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_right.mp hM.2.1 hyE
        (M.ball_center_subset (by rw [Metric.mem_ball, dist_comm]; exact hlt))
  have hD_le : ∀ b ∈ D, b ≤ 2 * √(d : ℝ) * M.side := by
    rintro _ ⟨x, hxR, rfl⟩
    dsimp only
    by_cases hxcl : x ∈ closure E
    · rw [(Metric.mem_closure_iff_infDist_zero hE_ne).mp hxcl]
      exact mul_nonneg two_sqrt_pos.le M.side_pos.le
    · obtain ⟨Q', hQ'F, hxQ'⟩ :=
        mem_iUnion₂.mp (R.sdiff_closure_subset_iUnion_maximalFree hRE ⟨hxR, hxcl⟩)
      exact (infDist_lt_two_sqrt_mul_side hQ'F hxQ').le.trans
        (mul_le_mul_of_nonneg_left (R.maximalFree_subset_largestFree_side hM hQ'F)
          two_sqrt_pos.le)
  have hD_bdd : BddAbove D := ⟨2 * √(d : ℝ) * M.side, hD_le⟩
  have hsup_lo : M.side / 2 ≤ sSup D := hMc_ge.trans (le_csSup hD_bdd
    (mem_image_of_mem _ (Cube.subset_of_mem_dyadicDecomp hM.1 M.center_mem)))
  have hsup_pos : 0 < sSup D := lt_of_lt_of_le (half_pos M.side_pos) hsup_lo
  have hsup_hi : sSup D ≤ 2 * √(d : ℝ) * M.side := csSup_le (R.nonempty.image _) hD_le
  have hlo : Real.logb 2 (1 / M.side) - Real.logb 2 (2 * √(d : ℝ)) ≤
      Real.logb 2 (1 / sSup D) := by
    have hlog := Real.logb_le_logb_of_le one_lt_two
      (one_div_pos.mpr (mul_pos two_sqrt_pos M.side_pos))
      (one_div_le_one_div_of_le hsup_pos hsup_hi)
    rwa [show Real.logb 2 (1 / (2 * √(d : ℝ) * M.side)) = Real.logb 2 (1 / M.side) -
      Real.logb 2 (2 * √(d : ℝ)) from by
        rw [Real.logb_div one_ne_zero (mul_pos two_sqrt_pos M.side_pos).ne',
          Real.logb_div one_ne_zero M.side_pos.ne',
          Real.logb_mul two_sqrt_pos.ne' M.side_pos.ne', Real.logb_one]; ring] at hlog
  have hhi : Real.logb 2 (1 / sSup D) ≤ Real.logb 2 (1 / M.side) + 2 := by
    have hinv : 1 / sSup D ≤ 4 / M.side := by
      rw [div_le_div_iff₀ hsup_pos M.side_pos]; linarith [M.side_pos]
    exact (Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr hsup_pos) hinv).trans_eq (by
      rw [Real.logb_div (by norm_num) M.side_pos.ne', show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one, one_div,
        Real.logb_inv]; ring)
  exact abs_sub_lt_essInfBoundConst hlo hhi

end EntropyAndEssInf

end Papers.arxiv_2407_03675
