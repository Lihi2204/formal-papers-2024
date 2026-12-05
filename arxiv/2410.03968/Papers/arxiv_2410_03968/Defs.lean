module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sijin Chen, Omar Hagrass, Jason M.
   Klusowski, "Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies",
   arXiv:2410.03968 (v1), https://arxiv.org/abs/2410.03968. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Probability Simplex, Total Variation, and Extended Payoffs (`arXiv:2410.03968v1`)

This module establishes the finite probability simplex, total-variation neighborhood, and
`EReal`-valued one-step payoff primitives for *Decoding Game: On Minimax Optimality of Heuristic
Text Generation Strategies* by Sijin Chen, Omar Hagrass, and Jason M. Klusowski
(`arXiv:2410.03968v1`).

## Main declarations

- `Papers.arxiv_2410_03968.stdSimplexEquivPMF`: canonical equivalence between
  `Convexity.StdSimplex ℝ ι` and `PMF ι` on a finite vocabulary.
- `Papers.arxiv_2410_03968.tvDist`, `Papers.arxiv_2410_03968.tvBall`: total variation
  distance $\frac{1}{2}\|\bm p - \bm q\|_1$ and its closed $\epsilon$-neighborhood $N(\hat{\bm p})$
  on `Convexity.StdSimplex ℝ ι`, bridged to `MeasureTheory.tvDist`.
- `Papers.arxiv_2410_03968.extLog`, `Papers.arxiv_2410_03968.oneStepLogPayoff`,
  `Papers.arxiv_2410_03968.oneStepWorstCase`, `Papers.arxiv_2410_03968.oneStepGameValue`:
  extended log-likelihood payoff in `EReal` (bridged to `InformationTheory.pmfCrossEntropy`)
  and one-step Decoding Game values.
- `Papers.arxiv_2410_03968.extObjVal`, `Papers.arxiv_2410_03968.oneStepObjPayoff`,
  `Papers.arxiv_2410_03968.oneStepObjWorstCase`,
  `Papers.arxiv_2410_03968.oneStepObjGameValue`:
  general $f$-Decoding Game payoffs and minimax values.

## Source correspondence

- `formulation.tex:3–23`: simplex, TV
  distance, cross-entropy identity, and one-step Decoding Game `(ODG)`.
- `theory.tex:68–72`: general one-step objective `(f-ODG)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide formalization notes.
-/

public section

namespace Papers.arxiv_2410_03968

open Convexity Finset Filter MeasureTheory Set
open scoped ENNReal Topology

lemma stdSimplex_ext {ι : Type*} {p q : StdSimplex ℝ ι}
    (h : ∀ i : ι, p.weights i = q.weights i) : p = q := by
  ext i
  exact h i

section SimplexAndTV

variable {ι : Type*} [Fintype ι]

/-- Construct an element of `StdSimplex ℝ ι` on a finite index type from a nonnegative weight
function summing to `1`. -/
noncomputable def mkStdSimplex (w : ι → ℝ) (h0 : ∀ i : ι, 0 ≤ w i)
    (hsum : ∑ i : ι, w i = 1) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using h0 i
  total := by simpa [Finsupp.sum_fintype] using hsum

@[simp]
lemma mkStdSimplex_weights_apply (w : ι → ℝ) (h0 : ∀ i : ι, 0 ≤ w i)
    (hsum : ∑ i : ι, w i = 1) (i : ι) :
    (mkStdSimplex w h0 hsum).weights i = w i := by
  simp [mkStdSimplex]

/-- Convert a probability vector in `StdSimplex ℝ ι` to a `PMF ι`. -/
noncomputable def simplexToPMF (p : StdSimplex ℝ ι) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p.weights i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i), p.total_of_fintype,
      ENNReal.ofReal_one])

lemma simplexToPMF_def (p : StdSimplex ℝ ι) :
    simplexToPMF p = PMF.ofFintype (fun i ↦ ENNReal.ofReal (p.weights i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i), p.total_of_fintype,
        ENNReal.ofReal_one]) := by
  rfl

@[simp]
lemma simplexToPMF_apply (p : StdSimplex ℝ ι) (i : ι) :
    simplexToPMF p i = ENNReal.ofReal (p.weights i) :=
  PMF.ofFintype_apply _ i

/-- Convert a `PMF ι` on a finite type to a probability vector in `StdSimplex ℝ ι`. -/
noncomputable def pmfToSimplex (μ : PMF ι) : StdSimplex ℝ ι :=
  mkStdSimplex (fun i ↦ (μ i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one μ)

lemma pmfToSimplex_def (μ : PMF ι) :
    (pmfToSimplex μ).weights = Finsupp.equivFunOnFinite.symm (fun i ↦ (μ i).toReal) := by
  rfl

@[simp]
lemma pmfToSimplex_weights_apply (μ : PMF ι) (i : ι) :
    (pmfToSimplex μ).weights i = (μ i).toReal := by
  simp [pmfToSimplex]

/-- Canonical equivalence between `StdSimplex ℝ ι` and `PMF ι` on a finite type. -/
noncomputable def stdSimplexEquivPMF : StdSimplex ℝ ι ≃ PMF ι where
  toFun := simplexToPMF
  invFun := pmfToSimplex
  left_inv p := by
    apply stdSimplex_ext
    intro i
    simp [p.weights_nonneg i]
  right_inv μ := by
    ext i
    simp [ENNReal.ofReal_toReal (μ.apply_ne_top i)]

@[simp]
lemma stdSimplexEquivPMF_apply (p : StdSimplex ℝ ι) : stdSimplexEquivPMF p = simplexToPMF p := by
  rfl

@[simp]
lemma stdSimplexEquivPMF_symm_apply (μ : PMF ι) :
    stdSimplexEquivPMF.symm μ = pmfToSimplex μ := by
  rfl

/-- Total variation distance $d_{\mathrm{TV}}(p, q) = \frac{1}{2} \sum_i |p_i - q_i|$ between
probability vectors in `StdSimplex ℝ ι` (`formulation.tex:3`). -/
noncomputable def tvDist (p q : StdSimplex ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, |p.weights i - q.weights i|

lemma tvDist_def (p q : StdSimplex ℝ ι) :
    tvDist p q = (1 / 2 : ℝ) * ∑ i : ι, |p.weights i - q.weights i| := by
  rfl

@[simp]
lemma tvDist_self (p : StdSimplex ℝ ι) : tvDist p p = 0 := by
  simp [tvDist]

lemma tvDist_comm (p q : StdSimplex ℝ ι) : tvDist p q = tvDist q p := by
  simp only [tvDist, abs_sub_comm]

lemma tvDist_nonneg (p q : StdSimplex ℝ ι) : 0 ≤ tvDist p q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp]
lemma tvDist_eq_zero_iff (p q : StdSimplex ℝ ι) : tvDist p q = 0 ↔ p = q := by
  rw [tvDist, mul_eq_zero, or_iff_right (by norm_num)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine ⟨fun h ↦ stdSimplex_ext fun i ↦ sub_eq_zero.mp (abs_eq_zero.mp (h i (mem_univ i))),
    fun h _ _ ↦ by simp [h]⟩

lemma tvDist_triangle (p q r : StdSimplex ℝ ι) : tvDist p r ≤ tvDist p q + tvDist q r := by
  simp only [tvDist, ← mul_add]
  gcongr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le (p.weights i) (q.weights i) (r.weights i)

/-- On the probability simplex, $d_{\mathrm{TV}}(p, q)$ equals the sum of positive parts
$\sum_i \max(p_i - q_i, 0)$. -/
theorem tvDist_eq_sum_pos_part (p q : StdSimplex ℝ ι) :
    tvDist p q = ∑ i : ι, max (p.weights i - q.weights i) 0 := by
  have hsum : ∑ i : ι, (p.weights i - q.weights i) = 0 := by
    rw [Finset.sum_sub_distrib, p.total_of_fintype, q.total_of_fintype, sub_self]
  have hpoint : ∀ i : ι,
      |p.weights i - q.weights i| =
        2 * max (p.weights i - q.weights i) 0 - (p.weights i - q.weights i) := by
    intro i
    rcases le_total 0 (p.weights i - q.weights i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
  calc
    tvDist p q =
        (1 / 2 : ℝ) * ∑ i : ι,
          (2 * max (p.weights i - q.weights i) 0 - (p.weights i - q.weights i)) := by
      simp only [tvDist, hpoint]
    _ = (1 / 2 : ℝ) * (2 * ∑ i : ι, max (p.weights i - q.weights i) 0 -
          ∑ i : ι, (p.weights i - q.weights i)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ i : ι, max (p.weights i - q.weights i) 0 := by
      rw [hsum]
      ring

/-- Symmetrically, $d_{\mathrm{TV}}(p, q) = \sum_i \max(q_i - p_i, 0)$. -/
theorem tvDist_eq_sum_neg_part (p q : StdSimplex ℝ ι) :
    tvDist p q = ∑ i : ι, max (q.weights i - p.weights i) 0 := by
  rw [tvDist_comm, tvDist_eq_sum_pos_part]

/-- Every coordinate difference on `StdSimplex ℝ ι` is bounded by `tvDist p q`. -/
theorem abs_sub_le_tvDist (p q : StdSimplex ℝ ι) (i : ι) :
    |p.weights i - q.weights i| ≤ tvDist p q := by
  rcases le_total (q.weights i) (p.weights i) with h | h
  · have h0 : 0 ≤ p.weights i - q.weights i := sub_nonneg.mpr h
    rw [abs_of_nonneg h0, tvDist_eq_sum_pos_part]
    calc
      p.weights i - q.weights i = max (p.weights i - q.weights i) 0 := (max_eq_left h0).symm
      _ ≤ ∑ k : ι, max (p.weights k - q.weights k) 0 :=
        Finset.single_le_sum (f := fun k ↦ max (p.weights k - q.weights k) 0)
          (fun _ _ ↦ le_max_right _ _) (mem_univ i)
  · have h0 : 0 ≤ q.weights i - p.weights i := sub_nonneg.mpr h
    rw [abs_sub_comm, abs_of_nonneg h0, tvDist_eq_sum_neg_part]
    calc
      q.weights i - p.weights i = max (q.weights i - p.weights i) 0 := (max_eq_left h0).symm
      _ ≤ ∑ k : ι, max (q.weights k - p.weights k) 0 :=
        Finset.single_le_sum (f := fun k ↦ max (q.weights k - p.weights k) 0)
          (fun _ _ ↦ le_max_right _ _) (mem_univ i)

theorem tvDist_le_one (p q : StdSimplex ℝ ι) : tvDist p q ≤ 1 := by
  rw [tvDist_eq_sum_pos_part]
  calc
    ∑ i : ι, max (p.weights i - q.weights i) 0 ≤ ∑ i : ι, p.weights i := by
      refine Finset.sum_le_sum fun i _ ↦ max_le ?_ (p.weights_nonneg i)
      linarith [q.weights_nonneg i]
    _ = 1 := p.total_of_fintype

theorem continuous_tvDist :
    Continuous fun x : StdSimplex ℝ ι × StdSimplex ℝ ι ↦ tvDist x.1 x.2 := by
  unfold tvDist
  fun_prop

/-- Bridge to `MeasureTheory.tvDist`: `tvDist p q` is half the signed-measure total variation
norm between the discrete probability measures associated to `p` and `q`. -/
theorem tvDist_eq_half_measure_tvDist [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p q : StdSimplex ℝ ι) :
    tvDist p q = (1 / 2 : ℝ) * MeasureTheory.tvDist (simplexToPMF p).toMeasure
      (simplexToPMF q).toMeasure := by
  classical
  have hreal : ∀ (r : StdSimplex ℝ ι) (s : Set ι),
      (simplexToPMF r).toMeasure.real s = ∑ i ∈ s.toFinset, r.weights i := by
    intro r s
    rw [Measure.real, PMF.toMeasure_apply_fintype]
    have hsum : ∑ x : ι, s.indicator (simplexToPMF r) x =
        ∑ i ∈ s.toFinset, ENNReal.ofReal (r.weights i) := by
      rw [← Finset.sum_indicator_subset _ (Finset.subset_univ s.toFinset)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ s <;> simp [hi, simplexToPMF_apply]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ r.weights_nonneg i),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ r.weights_nonneg i)]
  have hpart_le : ∀ Q : Finpartition (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := ι))),
      ∑ part ∈ Q.parts, |(simplexToPMF p).toMeasure.real part.1 -
        (simplexToPMF q).toMeasure.real part.1| ≤ ∑ i : ι, |p.weights i - q.weights i| := by
    intro Q
    calc
      ∑ part ∈ Q.parts, |(simplexToPMF p).toMeasure.real part.1 -
          (simplexToPMF q).toMeasure.real part.1|
        ≤ ∑ part ∈ Q.parts, ∑ i ∈ part.1.toFinset, |p.weights i - q.weights i| := by
          refine Finset.sum_le_sum fun part _ ↦ ?_
          simp only [hreal, ← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, |p.weights i - q.weights i| := by
          rw [← Finset.sum_biUnion]
          · exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
          · intro u hu v hv huv
            change Disjoint u.1.toFinset v.1.toFinset
            rw [Finset.disjoint_left]
            intro x hxu hxv
            have hbot := Q.disjoint hu hv huv
            exact hbot.le_bot ⟨Set.mem_toFinset.mp hxu, Set.mem_toFinset.mp hxv⟩
  have hle : MeasureTheory.tvDist (simplexToPMF p).toMeasure (simplexToPMF q).toMeasure ≤
      ∑ i : ι, |p.weights i - q.weights i| := by
    rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
    exact ciSup_le hpart_le
  have hreal_finset : ∀ (r : StdSimplex ℝ ι) (t : Finset ι),
      (simplexToPMF r).toMeasure.real (t : Set ι) = ∑ i ∈ t, r.weights i := by
    intro r t
    rw [hreal]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp
  have hge : ∑ i : ι, |p.weights i - q.weights i| ≤
      MeasureTheory.tvDist (simplexToPMF p).toMeasure (simplexToPMF q).toMeasure := by
    let sPos : Finset ι := Finset.univ.filter fun i ↦ q.weights i ≤ p.weights i
    let sNeg : Finset ι := Finset.univ.filter fun i ↦ p.weights i < q.weights i
    by_cases hpos : sPos = ∅
    · have hpq : p = q := by
        rcases isEmpty_or_nonempty ι with hI | _
        · exact stdSimplex_ext fun i ↦ False.elim (IsEmpty.false i)
        · have : ∑ k : ι, p.weights k < ∑ k : ι, q.weights k :=
            Finset.sum_lt_sum_of_nonempty univ_nonempty fun k _ ↦ by
              by_contra hle'
              have hmem : k ∈ sPos := Finset.mem_filter.mpr ⟨mem_univ k, not_lt.mp hle'⟩
              rw [hpos] at hmem
              exact Finset.notMem_empty k hmem
          linarith [p.total_of_fintype, q.total_of_fintype]
      subst hpq
      simp only [sub_self, abs_zero, Finset.sum_const_zero, MeasureTheory.tvDist_self, le_refl]
    · by_cases hneg : sNeg = ∅
      · have hpq : p = q := by
          have hge_all : ∀ k : ι, q.weights k ≤ p.weights k := fun k ↦ by
            by_contra hlt
            have hmem : k ∈ sNeg := Finset.mem_filter.mpr ⟨mem_univ k, not_le.mp hlt⟩
            rw [hneg] at hmem
            exact Finset.notMem_empty k hmem
          have hsum_eq : ∑ k : ι, (p.weights k - q.weights k) = 0 := by
            rw [Finset.sum_sub_distrib, p.total_of_fintype, q.total_of_fintype, sub_self]
          have hzero := (Finset.sum_eq_zero_iff_of_nonneg
            (fun k _ ↦ sub_nonneg.mpr (hge_all k))).mp hsum_eq
          exact stdSimplex_ext fun i ↦ sub_eq_zero.mp (hzero i (mem_univ i))
        subst hpq
        simp only [sub_self, abs_zero, Finset.sum_const_zero, MeasureTheory.tvDist_self, le_refl]
      · let aSub : Subtype (MeasurableSet (α := ι)) := ⟨(sPos : Set ι), MeasurableSet.of_discrete⟩
        let bSub : Subtype (MeasurableSet (α := ι)) := ⟨(sNeg : Set ι), MeasurableSet.of_discrete⟩
        have hab_ne : aSub ≠ bSub := by
          intro heq
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hpos
          have hset : (sPos : Set ι) = (sNeg : Set ι) := Subtype.ext_iff.mp heq
          have hx_neg : x ∈ (sNeg : Set ι) := hset ▸ Finset.mem_coe.mpr hx
          exact (not_lt_of_ge (Finset.mem_filter.mp hx).2)
            (Finset.mem_filter.mp (Finset.mem_coe.mp hx_neg)).2
        let P : Finpartition (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := ι))) :=
          { parts := {aSub, bSub}
            supIndep := by
              rw [Finset.supIndep_iff_pairwiseDisjoint]
              intro x hx y hy hxy
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (hxy rfl).elim
              · intro z hza hzb t ht
                have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp (hza ht))).2
                have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp (hzb ht))).2
                exact (not_lt_of_ge h1 h2).elim
              · intro z hzb hza t ht
                have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp (hza ht))).2
                have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp (hzb ht))).2
                exact (not_lt_of_ge h1 h2).elim
              · exact (hxy rfl).elim
            sup_parts := by
              rw [Finset.sup_insert, Finset.sup_singleton]
              ext x
              refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
              simpa [aSub, bSub, sPos, sNeg] using le_or_gt (q.weights x) (p.weights x)
            bot_notMem := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h ↦ hpos ?_, fun h ↦ hneg ?_⟩
              · exact Finset.coe_eq_empty.mp (Subtype.ext_iff.mp h).symm
              · exact Finset.coe_eq_empty.mp (Subtype.ext_iff.mp h).symm }
        have hbdd : BddAbove (Set.range fun Q :
            Finpartition (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := ι))) ↦
            ∑ part ∈ Q.parts, |(simplexToPMF p).toMeasure.real part.1 -
              (simplexToPMF q).toMeasure.real part.1|) := by
          refine ⟨∑ i : ι, |p.weights i - q.weights i|, ?_⟩
          rintro _ ⟨Q, rfl⟩
          exact hpart_le Q
        rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
        refine le_trans ?_ (le_ciSup hbdd P)
        change ∑ i : ι, |p.weights i - q.weights i| ≤ ∑ part ∈ ({aSub, bSub} : Finset _), _
        rw [Finset.sum_pair hab_ne]
        have ha : |(simplexToPMF p).toMeasure.real aSub.1 -
            (simplexToPMF q).toMeasure.real aSub.1| =
            ∑ i ∈ sPos, |p.weights i - q.weights i| := by
          change |(simplexToPMF p).toMeasure.real (sPos : Set ι) -
            (simplexToPMF q).toMeasure.real (sPos : Set ι)| = _
          rw [hreal_finset, hreal_finset, ← Finset.sum_sub_distrib, abs_of_nonneg]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            exact (abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)).symm
          · exact Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (Finset.mem_filter.mp hi).2
        have hb : |(simplexToPMF p).toMeasure.real bSub.1 -
            (simplexToPMF q).toMeasure.real bSub.1| =
            ∑ i ∈ sNeg, |p.weights i - q.weights i| := by
          change |(simplexToPMF p).toMeasure.real (sNeg : Set ι) -
            (simplexToPMF q).toMeasure.real (sNeg : Set ι)| = _
          rw [hreal_finset, hreal_finset, ← Finset.sum_sub_distrib, ← abs_neg,
            ← Finset.sum_neg_distrib, abs_of_nonneg]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' : p.weights i < q.weights i := (Finset.mem_filter.mp hi).2
            rw [neg_sub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi'.le)]
          · refine Finset.sum_nonneg fun i hi ↦ ?_
            have hi' : p.weights i < q.weights i := (Finset.mem_filter.mp hi).2
            linarith
        rw [ha, hb, ← Finset.sum_union]
        · have huniv : sPos ∪ sNeg = Finset.univ := by
            ext i
            simpa [sPos, sNeg] using le_or_gt (q.weights i) (p.weights i)
          rw [huniv]
        · rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact not_lt_of_ge (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
  rw [le_antisymm hle hge, tvDist_def]

/-- Closed $\epsilon$-ball $N(\hat{\bm p}) = \{p \in \Delta(\mathcal V) :
d_{\mathrm{TV}}(p, \hat{\bm p}) \le \epsilon\}$ around `pHat` on `StdSimplex ℝ ι`
(`formulation.tex:19`). -/
def tvBall (pHat : StdSimplex ℝ ι) (ε : ℝ) : Set (StdSimplex ℝ ι) :=
  {p | tvDist p pHat ≤ ε}

lemma tvBall_def (pHat : StdSimplex ℝ ι) (ε : ℝ) :
    tvBall pHat ε = {p | tvDist p pHat ≤ ε} := by
  rfl

@[simp]
lemma mem_tvBall_iff {p pHat : StdSimplex ℝ ι} {ε : ℝ} :
    p ∈ tvBall pHat ε ↔ tvDist p pHat ≤ ε := by
  rfl

lemma self_mem_tvBall (pHat : StdSimplex ℝ ι) {ε : ℝ} (hε : 0 ≤ ε) :
    pHat ∈ tvBall pHat ε := by
  simp [hε]

lemma tvBall_nonempty (pHat : StdSimplex ℝ ι) {ε : ℝ} (hε : 0 ≤ ε) :
    (tvBall pHat ε).Nonempty :=
  ⟨pHat, self_mem_tvBall pHat hε⟩

theorem isClosed_tvBall (pHat : StdSimplex ℝ ι) (ε : ℝ) : IsClosed (tvBall pHat ε) :=
  isClosed_le (continuous_tvDist.comp (continuous_id.prodMk continuous_const)) continuous_const

theorem isCompact_tvBall (pHat : StdSimplex ℝ ι) (ε : ℝ) : IsCompact (tvBall pHat ε) :=
  (isClosed_tvBall pHat ε).isCompact

end SimplexAndTV

section OneStepPayoffs

variable {ι : Type*} [Fintype ι]

/-- Extended natural logarithm valued in `EReal`: `(Real.log x : EReal)` for `x > 0` and `⊥`
($-\infty$) for `x ≤ 0`, avoiding the `Real.log 0 = 0` totalization. -/
noncomputable def extLog (x : ℝ) : EReal :=
  if 0 < x then (Real.log x : EReal) else ⊥

lemma extLog_def (x : ℝ) : extLog x = if 0 < x then (Real.log x : EReal) else ⊥ := by
  rfl

@[simp]
lemma extLog_of_pos {x : ℝ} (hx : 0 < x) : extLog x = (Real.log x : EReal) := by
  simp [extLog, hx]

@[simp]
lemma extLog_of_nonpos {x : ℝ} (hx : x ≤ 0) : extLog x = ⊥ := by
  simp [extLog, not_lt.mpr hx]

lemma extLog_le_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : extLog x ≤ 0 := by
  by_cases hpos : 0 < x
  · rw [extLog_of_pos hpos]
    exact EReal.coe_le_coe_iff.mpr (Real.log_nonpos hpos.le hx)
  · rw [extLog_of_nonpos (not_lt.mp hpos)]
    exact bot_le

/-- Extended scalar evaluation of a general one-step objective `f : ℝ → ℝ` on `[0, ∞)`:
`(f x : EReal)` for `x > 0`, and the right-hand infimum `⨅ y > 0, (f y : EReal)` at `x ≤ 0`
(which equals `⊥` whenever $\lim_{x \downarrow 0} f(x) = -\infty$). -/
noncomputable def extObjVal (f : ℝ → ℝ) (x : ℝ) : EReal :=
  if 0 < x then (f x : EReal) else ⨅ y > (0 : ℝ), (f y : EReal)

lemma extObjVal_def (f : ℝ → ℝ) (x : ℝ) :
    extObjVal f x = if 0 < x then (f x : EReal) else ⨅ y > (0 : ℝ), (f y : EReal) := by
  rfl

@[simp]
lemma extObjVal_of_pos (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    extObjVal f x = (f x : EReal) := by
  simp [extObjVal, hx]

lemma extObjVal_of_nonpos_of_tendsto_atBot {f : ℝ → ℝ}
    (hbot : Tendsto f (𝓝[>] 0) atBot) {x : ℝ} (hx : x ≤ 0) :
    extObjVal f x = ⊥ := by
  rw [extObjVal, ite_eq_right_iff.mpr fun hpos ↦ (not_lt.mpr hx hpos).elim]
  generalize hz : (⨅ y > (0 : ℝ), (f y : EReal)) = z
  induction z with
  | bot => rfl
  | top =>
    have h1 : ⨅ y > (0 : ℝ), (f y : EReal) ≤ (f 1 : EReal) :=
      iInf₂_le (f := fun (y : ℝ) (_ : y > 0) ↦ (f y : EReal)) 1 zero_lt_one
    rw [hz] at h1
    exact (not_le_of_gt (EReal.coe_lt_top (f 1)) h1).elim
  | coe r =>
    rw [Filter.tendsto_atBot] at hbot
    have hev := hbot (r - 1)
    rw [eventually_nhdsWithin_iff] at hev
    rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    have hhalf : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]
      exact half_lt_self hδ
    have hfr : f (δ / 2) ≤ r - 1 := hball hhalf (half_pos hδ)
    have hle : ⨅ y > (0 : ℝ), (f y : EReal) ≤ (f (δ / 2) : EReal) :=
      iInf₂_le (f := fun (y : ℝ) (_ : y > 0) ↦ (f y : EReal)) (δ / 2) (half_pos hδ)
    rw [hz] at hle
    have hreal : r ≤ f (δ / 2) := EReal.coe_le_coe_iff.mp hle
    linarith

@[simp]
theorem extObjVal_log (x : ℝ) : extObjVal Real.log x = extLog x := by
  by_cases hx : 0 < x
  · simp [hx]
  · rw [extLog_of_nonpos (not_lt.mp hx)]
    exact extObjVal_of_nonpos_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero (not_lt.mp hx)

/-- Expected one-step log-likelihood $\bm q^\top \log \bm p$ in `EReal` (`formulation.tex:21`).
Zero-weight coordinates contribute `0`, while `q.weights i > 0` with `p.weights i = 0`
yields `⊥`. -/
noncomputable def oneStepLogPayoff (q p : StdSimplex ℝ ι) : EReal :=
  ∑ i : ι, if q.weights i = 0 then 0 else (q.weights i : EReal) * extLog (p.weights i)

lemma oneStepLogPayoff_def (q p : StdSimplex ℝ ι) :
    oneStepLogPayoff q p =
      ∑ i : ι, if q.weights i = 0 then 0 else (q.weights i : EReal) * extLog (p.weights i) := by
  rfl

/-- Expected one-step $f$-objective $\bm q^\top f(\bm p)$ in `EReal` (`theory.tex:70`). -/
noncomputable def oneStepObjPayoff (f : ℝ → ℝ) (q p : StdSimplex ℝ ι) : EReal :=
  ∑ i : ι, if q.weights i = 0 then 0 else (q.weights i : EReal) * extObjVal f (p.weights i)

lemma oneStepObjPayoff_def (f : ℝ → ℝ) (q p : StdSimplex ℝ ι) :
    oneStepObjPayoff f q p =
      ∑ i : ι,
        if q.weights i = 0 then 0 else (q.weights i : EReal) * extObjVal f (p.weights i) := by
  rfl

@[simp]
theorem oneStepObjPayoff_log (q p : StdSimplex ℝ ι) :
    oneStepObjPayoff Real.log q p = oneStepLogPayoff q p := by
  simp [oneStepObjPayoff, oneStepLogPayoff]

theorem oneStepObjPayoff_eq_sum_real (f : ℝ → ℝ) (q p : StdSimplex ℝ ι)
    (hpos : ∀ i : ι, q.weights i ≠ 0 → 0 < p.weights i) :
    oneStepObjPayoff f q p = Real.toEReal (∑ i : ι, q.weights i * f (p.weights i)) := by
  rw [oneStepObjPayoff, ← Real.coe_toERealAddHom, map_sum, Real.coe_toERealAddHom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hqi : q.weights i = 0
  · simp [hqi]
  · simp [hqi, extObjVal_of_pos f (hpos i hqi), EReal.coe_mul]

theorem oneStepLogPayoff_eq_sum_real (q p : StdSimplex ℝ ι)
    (hpos : ∀ i : ι, q.weights i ≠ 0 → 0 < p.weights i) :
    oneStepLogPayoff q p = Real.toEReal (∑ i : ι, q.weights i * Real.log (p.weights i)) := by
  rw [← oneStepObjPayoff_log]
  exact oneStepObjPayoff_eq_sum_real Real.log q p hpos

private lemma mul_extLog_nonpos {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (a : EReal) * extLog b ≤ 0 := by
  by_cases hb0 : 0 < b
  · rw [extLog_of_pos hb0, ← EReal.coe_mul]
    exact EReal.coe_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos hb0.le hb))
  · rw [extLog_of_nonpos (not_lt.mp hb0)]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp
    · rw [EReal.coe_mul_bot_of_pos ha_pos]
      exact bot_le

theorem oneStepLogPayoff_le_zero (q p : StdSimplex ℝ ι) : oneStepLogPayoff q p ≤ 0 := by
  rw [oneStepLogPayoff]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  by_cases hqi : q.weights i = 0
  · simp [hqi]
  · simp only [hqi, ↓reduceIte]
    exact mul_extLog_nonpos (q.weights_nonneg i) (p.weights_apply_le_one i)

theorem oneStepLogPayoff_eq_bot_iff (q p : StdSimplex ℝ ι) :
    oneStepLogPayoff q p = ⊥ ↔ ∃ i : ι, q.weights i ≠ 0 ∧ p.weights i = 0 := by
  classical
  constructor
  · intro hbot
    by_contra! hpos
    have hgt : ∀ i : ι, q.weights i ≠ 0 → 0 < p.weights i := fun i hqi ↦
      lt_of_le_of_ne (p.weights_nonneg i) (Ne.symm (hpos i hqi))
    rw [oneStepLogPayoff_eq_sum_real q p hgt] at hbot
    exact EReal.coe_ne_bot _ hbot
  · rintro ⟨i₀, hqi₀, hpi₀⟩
    rw [oneStepLogPayoff]
    have hterm : (if q.weights i₀ = 0 then (0 : EReal)
        else (q.weights i₀ : EReal) * extLog (p.weights i₀)) = ⊥ := by
      have hpos_q : 0 < q.weights i₀ := lt_of_le_of_ne (q.weights_nonneg i₀) (Ne.symm hqi₀)
      simp [hqi₀, hpi₀, EReal.coe_mul_bot_of_pos hpos_q]
    rw [← Finset.add_sum_erase _ _ (mem_univ i₀), hterm, EReal.bot_add]

/-- Bridge to `InformationTheory.pmfCrossEntropy`: when `q` is supported inside `p`,
`oneStepLogPayoff q p` is minus the finite Shannon cross-entropy. -/
theorem oneStepLogPayoff_eq_neg_pmfCrossEntropy (q p : StdSimplex ℝ ι)
    (hsupp : (simplexToPMF q).support ⊆ (simplexToPMF p).support) :
    oneStepLogPayoff q p = -Real.toEReal ((InformationTheory.pmfCrossEntropy (simplexToPMF q)
      (simplexToPMF p)).toReal) := by
  have hpos : ∀ i : ι, q.weights i ≠ 0 → 0 < p.weights i := by
    intro i hqi
    have hq_pos : 0 < q.weights i := lt_of_le_of_ne (q.weights_nonneg i) (Ne.symm hqi)
    have hmem_q : i ∈ (simplexToPMF q).support := by
      rw [PMF.mem_support_iff, simplexToPMF_apply]
      exact (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hmem_p := hsupp hmem_q
    rw [PMF.mem_support_iff, simplexToPMF_apply] at hmem_p
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hmem_p)
  rw [oneStepLogPayoff_eq_sum_real q p hpos, InformationTheory.pmfCrossEntropy_fintype hsupp]
  have hnonneg : 0 ≤ ∑ x : ι, -(simplexToPMF q x).toReal * Real.log (simplexToPMF p x).toReal := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    simp only [simplexToPMF_apply, ENNReal.toReal_ofReal (q.weights_nonneg x),
      ENNReal.toReal_ofReal (p.weights_nonneg x)]
    have hlog : Real.log (p.weights x) ≤ 0 := by
      by_cases hpx : 0 < p.weights x
      · exact Real.log_nonpos hpx.le (p.weights_apply_le_one x)
      · rw [le_antisymm (not_lt.mp hpx) (p.weights_nonneg x), Real.log_zero]
    nlinarith [q.weights_nonneg x]
  rw [ENNReal.toReal_ofReal hnonneg, ← EReal.coe_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [simplexToPMF_apply, ENNReal.toReal_ofReal (q.weights_nonneg x),
    ENNReal.toReal_ofReal (p.weights_nonneg x)]
  ring

/-- Worst-case one-step log-likelihood
$\mathcal M(\bm q, \hat{\bm p}) = \inf_{\bm p \in N(\hat{\bm p})} \bm q^\top \log \bm p$
(`appendix.tex:3`). -/
noncomputable def oneStepWorstCase (q pHat : StdSimplex ℝ ι) (ε : ℝ) : EReal :=
  ⨅ p ∈ tvBall pHat ε, oneStepLogPayoff q p

lemma oneStepWorstCase_def (q pHat : StdSimplex ℝ ι) (ε : ℝ) :
    oneStepWorstCase q pHat ε = ⨅ p ∈ tvBall pHat ε, oneStepLogPayoff q p := by
  rfl

/-- Minimax value
$\overline{\mathcal M}(\hat{\bm p}) =
\sup_{\bm q \in \Delta(\mathcal V)} \mathcal M(\bm q, \hat{\bm p})$
of the one-step Decoding Game (`formulation.tex:21`). -/
noncomputable def oneStepGameValue (pHat : StdSimplex ℝ ι) (ε : ℝ) : EReal :=
  ⨆ q : StdSimplex ℝ ι, oneStepWorstCase q pHat ε

lemma oneStepGameValue_def (pHat : StdSimplex ℝ ι) (ε : ℝ) :
    oneStepGameValue pHat ε = ⨆ q : StdSimplex ℝ ι, oneStepWorstCase q pHat ε := by
  rfl

/-- Worst-case one-step $f$-objective $\inf_{\bm p \in N(\hat{\bm p})} \bm q^\top f(\bm p)$
(`theory.tex:70`). -/
noncomputable def oneStepObjWorstCase (f : ℝ → ℝ) (q pHat : StdSimplex ℝ ι) (ε : ℝ) : EReal :=
  ⨅ p ∈ tvBall pHat ε, oneStepObjPayoff f q p

lemma oneStepObjWorstCase_def (f : ℝ → ℝ) (q pHat : StdSimplex ℝ ι) (ε : ℝ) :
    oneStepObjWorstCase f q pHat ε = ⨅ p ∈ tvBall pHat ε, oneStepObjPayoff f q p := by
  rfl

/-- Minimax value
$\sup_{\bm q \in \Delta(\mathcal V)} \inf_{\bm p \in N(\hat{\bm p})} \bm q^\top f(\bm p)$
of the general $f$-Decoding Game (`theory.tex:70`). -/
noncomputable def oneStepObjGameValue (f : ℝ → ℝ) (pHat : StdSimplex ℝ ι) (ε : ℝ) : EReal :=
  ⨆ q : StdSimplex ℝ ι, oneStepObjWorstCase f q pHat ε

lemma oneStepObjGameValue_def (f : ℝ → ℝ) (pHat : StdSimplex ℝ ι) (ε : ℝ) :
    oneStepObjGameValue f pHat ε = ⨆ q : StdSimplex ℝ ι, oneStepObjWorstCase f q pHat ε := by
  rfl

@[simp]
theorem oneStepObjWorstCase_log (q pHat : StdSimplex ℝ ι) (ε : ℝ) :
    oneStepObjWorstCase Real.log q pHat ε = oneStepWorstCase q pHat ε := by
  simp [oneStepObjWorstCase, oneStepWorstCase]

@[simp]
theorem oneStepObjGameValue_log (pHat : StdSimplex ℝ ι) (ε : ℝ) :
    oneStepObjGameValue Real.log pHat ε = oneStepGameValue pHat ε := by
  simp [oneStepObjGameValue, oneStepGameValue]

end OneStepPayoffs

end Papers.arxiv_2410_03968
