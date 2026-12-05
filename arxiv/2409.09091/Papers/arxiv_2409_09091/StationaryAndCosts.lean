module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.KingmanBound
public import PaperLib.Probability.Queueing.PollaczekKhinchin
public import Papers.arxiv_2409_09091.FiltrationConditional

import PaperLib.Probability.LevyProcess.BallotSpitzer
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Stationary Backlog Behavior, Heavy-Traffic Bounds, ULAE Allocation, and Cost Convexity

Formalizes Sections 2.2 and 3 (`Backlog_v5.tex:246-375`) of Lindskog and Wüthrich,
*Claims processing and costs under capacity constraints* (`arXiv:2409.09091v1`), under standard
Lean axioms:

1. **Unrolled Lindley max & cell-level i.i.d. aggregation** (`L250`, `L255-259`): explicit
   running-maximum representation of `B_{t+1}` and i.i.d. aggregation of `R_n` and `R_n - C_n`
   from independent cell arrays when `i₀ ≤ -J`.
2. **A.s. negative drift, convergence in distribution, and Spitzer series** (`L260-271`): almost
   sure divergence of `∑ (R_s - C_s)` to `-∞`, `TendstoInDistribution` to `lindleyAllTimeSup`, and
   `HasSum` / `tsum` Spitzer representation for the stationary mean backlog.
3. **Scaled Lindley recursion, heavy-traffic approximations, M/G/1 Pollaczek–Khinchin, and
   Kingman Poisson remark** (`L275-304`): `heavyTrafficApprox` equivalence in `D/G/1` and `M/G/1`,
   connection to `mg1StationaryWait`, and Remark `rem:poisson_backlog`.
4. **ULAE allocation, delay-adjusted cost models, Harel-type convexity, and explicit optimal
   capacity** (`L317-374`): index-swap over `ulaeIndexSet`, `linearPeriodCost` and
   `inflatedPeriodCost`, `ConvexOn` for stationary D/G/1 and scaled-capacity expectations and
   total linear cost, and unique closed-form minimization of the heavy-traffic linear cost.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory Filter Function TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ## Section 2.2: Stationary Behavior, Spitzer Series, and Heavy-Traffic Bounds -/

private lemma reportedAgg_eq_sum_fin {Ω : Type*} (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (t : ℤ) :
    reportedAgg J R t = fun ω ↦ ∑ j : Fin (J + 1), R (t - (j : ℤ)) j ω := by
  ext ω
  rw [reportedAgg_apply, ← Fin.sum_univ_eq_sum_range]

section UnrolledAndCellIID

variable {Ω : Type*} [MeasurableSpace Ω] {i₀ : ℤ} {J : ℕ}
  {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}

/-- Unrolled Lindley supremum representation of `B_{t₀ + t + 1}` (`Backlog_v5.tex:250`). -/
theorem backlogAgg_unrolled_eq_sup' (hAx : IsClaimsRunoff i₀ J B R P C)
    {t₀ : ℤ} (ht₀ : i₀ ≤ t₀) (ω : Ω) (t : ℕ) :
    backlogAgg i₀ B (t₀ + ((t + 1 : ℕ) : ℤ)) ω =
      (Finset.range (t + 2)).sup' Finset.nonempty_range_add_one fun u ↦
        (if u = 0 then backlogAgg i₀ B t₀ ω else 0) +
          ∑ s ∈ Finset.Ico u (t + 1),
            (reportedAgg J R (t₀ + (s : ℤ)) ω - C (t₀ + (s : ℤ)) ω) := by
  rw [backlogAgg_eq_lindleyWait hAx ht₀ ω (t + 1), lindleyWait_eq_sup'_partialSum]
  refine Finset.sup'_congr Finset.nonempty_range_add_one rfl fun u _ ↦ ?_
  rw [lindleyPartialSum_def]

/-- Split unrolled Lindley maximum separating the `B_{t₀}` tail (`Backlog_v5.tex:250`). -/
theorem backlogAgg_unrolled_eq_max_sup' (hAx : IsClaimsRunoff i₀ J B R P C)
    {t₀ : ℤ} (ht₀ : i₀ ≤ t₀) (ω : Ω) (t : ℕ) :
    backlogAgg i₀ B (t₀ + ((t + 1 : ℕ) : ℤ)) ω =
      max (backlogAgg i₀ B t₀ ω +
          ∑ s ∈ Finset.range (t + 1), (reportedAgg J R (t₀ + (s : ℤ)) ω - C (t₀ + (s : ℤ)) ω))
        ((Finset.range (t + 2)).sup' Finset.nonempty_range_add_one fun u ↦
          ∑ s ∈ Finset.Ico u (t + 1),
            (reportedAgg J R (t₀ + (s : ℤ)) ω - C (t₀ + (s : ℤ)) ω)) := by
  rw [backlogAgg_eq_lindleyWait hAx ht₀ ω (t + 1),
    lindleyWait_eq_max_sup'_partialSum (backlogAgg_nonneg hAx t₀ ω),
    lindleyWait_zero_eq_sup'_partialSum]
  simp_rw [lindleyPartialSum_def, Nat.Ico_zero_eq_range]

private lemma iIndepFun_sumElim {ι κ α : Type*} [MeasurableSpace α]
    {μ : Measure Ω} {X : ι → Ω → α} {Y : κ → Ω → α}
    (hX : iIndepFun X μ) (hY : iIndepFun Y μ)
    (hXY : Indep (⨆ i, MeasurableSpace.comap (X i) inferInstance)
      (⨆ j, MeasurableSpace.comap (Y j) inferInstance) μ) :
    iIndepFun (Sum.elim X Y) μ := by
  classical
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  rw [iIndepFun_iff_iIndep, iIndep_iff]
  intro S s hs
  let S₁ : Finset ι := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset κ := S.preimage Sum.inr Sum.inr_injective.injOn
  have hS_eq : S = S₁.image Sum.inl ∪ S₂.image Sum.inr := by
    ext x
    rcases x with i | j <;> simp [S₁, S₂]
  have hdisj : Disjoint (S₁.image Sum.inl) (S₂.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨i, _, rfl⟩
    rcases hx₂ with ⟨j, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have hinter :
      (⋂ x ∈ S, s x) = (⋂ i ∈ S₁, s (Sum.inl i)) ∩ (⋂ j ∈ S₂, s (Sum.inr j)) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_preimage, S₁, S₂]
    constructor
    · intro h
      exact ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩
    · rintro ⟨h₁, h₂⟩ x hx
      rcases x with i | j
      · exact h₁ i hx
      · exact h₂ j hx
  have hm₁ : MeasurableSet[⨆ i, MeasurableSpace.comap (X i) inferInstance]
      (⋂ i ∈ S₁, s (Sum.inl i)) := by
    refine Finset.measurableSet_biInter S₁ fun i hi ↦ ?_
    have hiS : Sum.inl i ∈ S := Finset.mem_preimage.mp hi
    exact le_iSup (fun k ↦ MeasurableSpace.comap (X k) inferInstance) i _ (hs _ hiS)
  have hm₂ : MeasurableSet[⨆ j, MeasurableSpace.comap (Y j) inferInstance]
      (⋂ j ∈ S₂, s (Sum.inr j)) := by
    refine Finset.measurableSet_biInter S₂ fun j hj ↦ ?_
    have hjS : Sum.inr j ∈ S := Finset.mem_preimage.mp hj
    exact le_iSup (fun k ↦ MeasurableSpace.comap (Y k) inferInstance) j _ (hs _ hjS)
  have hprod_split :
      ∏ x ∈ S, μ (s x) = (∏ i ∈ S₁, μ (s (Sum.inl i))) * ∏ j ∈ S₂, μ (s (Sum.inr j)) := by
    conv_lhs => rw [hS_eq, Finset.prod_union hdisj]
    rw [Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr_injective h)]
  have h1 : μ (⋂ i ∈ S₁, s (Sum.inl i)) = ∏ i ∈ S₁, μ (s (Sum.inl i)) :=
    hX.iIndep.meas_biInter fun i hi ↦ hs (Sum.inl i) (Finset.mem_preimage.mp hi)
  have h2 : μ (⋂ j ∈ S₂, s (Sum.inr j)) = ∏ j ∈ S₂, μ (s (Sum.inr j)) :=
    hY.iIndep.meas_biInter fun j hj ↦ hs (Sum.inr j) (Finset.mem_preimage.mp hj)
  rw [hinter, (hXY.indepSet_of_measurableSet hm₁ hm₂).measure_inter_eq_mul, h1, h2, hprod_split]

private lemma iIndep_blockSigma_of_disjoint {ι κ α : Type*} [MeasurableSpace α]
    {μ : Measure Ω} {Z : κ → Ω → α}
    (hZ : iIndepFun Z μ) (hZ_meas : ∀ k, Measurable (Z k))
    {blk : ι → Set κ} (hdisj : Pairwise (Disjoint on blk)) :
    iIndep (fun i ↦ TauCeti.Probability.blockSigma Z (blk i)) μ := by
  classical
  have _ : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rw [iIndep_iff]
  intro S s hs
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha_disj : Disjoint (blk a) (⋃ i ∈ S, blk i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj (fun h ↦ ha (by subst h; exact hi))
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas ha_disj
    have hm_a : MeasurableSet[TauCeti.Probability.blockSigma Z (blk a)] (s a) :=
      hs a (Finset.mem_insert_self a S)
    have hm_S : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ S, blk i)]
        (⋂ i ∈ S, s i) :=
      Finset.measurableSet_biInter S fun i hi ↦
        (TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi)) _
          (hs i (Finset.mem_insert_of_mem hi))
    have hrec := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      (hind.indepSet_of_measurableSet hm_a hm_S).measure_inter_eq_mul, hrec]

private def cellBlock (i₀ : ℤ) (J : ℕ) (hi₀ : i₀ ≤ -(J : ℤ)) (n : ℕ) :
    Set {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} :=
  Set.range fun j : Fin (J + 1) ↦
    ⟨((n : ℤ) - (j : ℤ), j), by have := j.isLt; omega⟩

private lemma pairwise_disjoint_cellBlock (i₀ : ℤ) (J : ℕ) (hi₀ : i₀ ≤ -(J : ℤ)) :
    Pairwise (Disjoint on cellBlock i₀ J hi₀) := by
  intro m n hmn
  change Disjoint (cellBlock i₀ J hi₀ m) (cellBlock i₀ J hi₀ n)
  rw [Set.disjoint_left]
  rintro x ⟨j₁, rfl⟩ ⟨j₂, hx⟩
  have hj : j₁ = j₂ := (congrArg (fun z : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ↦ z.1.2) hx).symm
  have hi : (m : ℤ) - (j₁ : ℤ) = (n : ℤ) - (j₂ : ℤ) :=
    (congrArg (fun z : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ↦ z.1.1) hx).symm
  subst hj
  exact hmn (by omega)

/-- When `i₀ ≤ -J` and cell reportings `(R_{i,j})_{i ≥ i₀, j ≤ J}` are mutually independent, the
aggregate calendar reportings `(reportedAgg J R n)_{n : ℕ}` are mutually independent
(`Backlog_v5.tex:255-256`). -/
theorem reportedAgg_iIndepFun_of_cell {μ : Measure Ω} (hi₀ : i₀ ≤ -(J : ℤ))
    (hR_meas : ∀ i ≥ i₀, ∀ j : Fin (J + 1), Measurable (R i j))
    (hR_indep : iIndepFun (fun p : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ↦ R p.1.1 p.1.2) μ) :
    iIndepFun (fun n : ℕ ↦ reportedAgg J R (n : ℤ)) μ := by
  let Z : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} → Ω → ℝ := fun p ↦ R p.1.1 p.1.2
  have hZ_meas : ∀ p, Measurable (Z p) := fun p ↦ hR_meas p.1.1 p.2 p.1.2
  have hblk := iIndep_blockSigma_of_disjoint hR_indep hZ_meas
    (pairwise_disjoint_cellBlock i₀ J hi₀)
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le hblk fun n ↦ ?_
  rw [← measurable_iff_comap_le, reportedAgg_eq_sum_fin]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact TauCeti.Probability.measurable_blockSigma_of_mem
    (i := ⟨((n : ℤ) - (j : ℤ), j), by have := j.isLt; omega⟩) (Z := Z) ⟨j, rfl⟩

/-- When `i₀ ≤ -J` and cell reportings are mutually independent and identically distributed across
occurrence periods `i ≥ i₀`, all `(reportedAgg J R n)_{n : ℕ}` are identically distributed
(`Backlog_v5.tex:255-256`). -/
theorem reportedAgg_identDistrib_of_cell {μ : Measure Ω} (hi₀ : i₀ ≤ -(J : ℤ))
    (hR_indep : iIndepFun (fun p : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ↦ R p.1.1 p.1.2) μ)
    (hR_ident : ∀ i ≥ i₀, ∀ j : Fin (J + 1), IdentDistrib (R i j) (R 0 j) μ μ)
    (n : ℕ) :
    IdentDistrib (reportedAgg J R (n : ℤ)) (reportedAgg J R 0) μ μ := by
  let f : Fin (J + 1) → {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} :=
    fun j ↦ ⟨((n : ℤ) - (j : ℤ), j), by have := j.isLt; omega⟩
  let g : Fin (J + 1) → {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} :=
    fun j ↦ ⟨(-(j : ℤ), j), by have := j.isLt; omega⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    congrArg (fun z : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ↦ z.1.2) h
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦
    congrArg (fun z : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ↦ z.1.2) h
  have hpi : IdentDistrib
      (fun ω (j : Fin (J + 1)) ↦ R ((n : ℤ) - (j : ℤ)) j ω)
      (fun ω (j : Fin (J + 1)) ↦ R (-(j : ℤ)) j ω) μ μ :=
    IdentDistrib.pi
      (fun j ↦ (hR_ident ((n : ℤ) - (j : ℤ)) (by have := j.isLt; omega) j).trans
        (hR_ident (-(j : ℤ)) (by have := j.isLt; omega) j).symm)
      (hR_indep.precomp hf_inj) (hR_indep.precomp hg_inj)
  have hΦ : Measurable (fun v : Fin (J + 1) → ℝ ↦ ∑ j : Fin (J + 1), v j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hcomp := hpi.comp hΦ
  convert hcomp using 1
  · exact reportedAgg_eq_sum_fin J R (n : ℤ)
  · ext ω
    simp only [reportedAgg_apply, zero_sub]
    rw [← Fin.sum_univ_eq_sum_range]
    rfl

/-- When `i₀ ≤ -J` and the `R`-cell array (`i ≥ i₀`) and `C`-sequence (`ℕ`) are independent
mutually-independent families, `(reportedAgg J R n - C n)_{n : ℕ}` is mutually independent
(`Backlog_v5.tex:255-256`). -/
theorem reportedAgg_sub_capacity_iIndepFun_of_cell {μ : Measure Ω} (hi₀ : i₀ ≤ -(J : ℤ))
    (hR_meas : ∀ i ≥ i₀, ∀ j : Fin (J + 1), Measurable (R i j))
    (hR_indep : iIndepFun (fun p : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ↦ R p.1.1 p.1.2) μ)
    (hC_meas : ∀ t : ℕ, Measurable (C (t : ℤ)))
    (hC_indep : iIndepFun (fun t : ℕ ↦ C (t : ℤ)) μ)
    (hRC_indep : Indep
      (⨆ p : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1},
        MeasurableSpace.comap (R p.1.1 p.1.2) inferInstance)
      (⨆ t : ℕ, MeasurableSpace.comap (C (t : ℤ)) inferInstance) μ) :
    iIndepFun (fun n : ℕ ↦ fun ω ↦ reportedAgg J R (n : ℤ) ω - C (n : ℤ) ω) μ := by
  let Z : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ⊕ ℕ → Ω → ℝ :=
    Sum.elim (fun p ↦ R p.1.1 p.1.2) (fun t ↦ C (t : ℤ))
  have hZ_meas : ∀ k, Measurable (Z k) := Sum.rec (fun p ↦ hR_meas p.1.1 p.2 p.1.2) hC_meas
  have hZ_indep : iIndepFun Z μ := iIndepFun_sumElim hR_indep hC_indep hRC_indep
  let blk : ℕ → Set ({p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ⊕ ℕ) :=
    fun n ↦ Sum.inl '' cellBlock i₀ J hi₀ n ∪ {Sum.inr n}
  have hblk_disj : Pairwise (Disjoint on blk) := by
    intro m n hmn
    have hd := pairwise_disjoint_cellBlock i₀ J hi₀ hmn
    change Disjoint (blk m) (blk n)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hx₁ with ⟨p, hp, rfl⟩ | hx₁
    · rcases hx₂ with ⟨q, hq, h⟩ | hx₂
      · exact Set.disjoint_left.mp hd hp (Sum.inl.inj h ▸ hq)
      · exact Sum.inl_ne_inr hx₂
    · simp only [Set.mem_singleton_iff] at hx₁
      subst hx₁
      rcases hx₂ with ⟨q, _, h⟩ | hx₂
      · exact Sum.inl_ne_inr h
      · exact hmn (Sum.inr.inj hx₂)
  have hblk := iIndep_blockSigma_of_disjoint hZ_indep hZ_meas hblk_disj
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le hblk fun n ↦ ?_
  rw [← measurable_iff_comap_le]
  have hR_m : Measurable[TauCeti.Probability.blockSigma Z (blk n)]
      (reportedAgg J R (n : ℤ)) := by
    rw [reportedAgg_eq_sum_fin]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact TauCeti.Probability.measurable_blockSigma_of_mem
      (i := Sum.inl ⟨((n : ℤ) - (j : ℤ), j), by have := j.isLt; omega⟩) (Z := Z)
      (Or.inl ⟨⟨((n : ℤ) - (j : ℤ), j), by have := j.isLt; omega⟩, ⟨j, rfl⟩, rfl⟩)
  have hC_m : Measurable[TauCeti.Probability.blockSigma Z (blk n)] (C (n : ℤ)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (i := Sum.inr n) (Z := Z) (Or.inr rfl)
  exact hR_m.sub hC_m

/-- Under the cell-level i.i.d. assumptions with `i₀ ≤ -J`, all increments `R_n - C_n` (`n : ℕ`)
are identically distributed (`Backlog_v5.tex:255-256`). -/
theorem reportedAgg_sub_capacity_identDistrib_of_cell {μ : Measure Ω} (hi₀ : i₀ ≤ -(J : ℤ))
    (hR_indep : iIndepFun (fun p : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ↦ R p.1.1 p.1.2) μ)
    (hR_ident : ∀ i ≥ i₀, ∀ j : Fin (J + 1), IdentDistrib (R i j) (R 0 j) μ μ)
    (hC_ident : ∀ t : ℕ, IdentDistrib (C (t : ℤ)) (C 0) μ μ)
    (hRC_indep : Indep
      (⨆ p : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1},
        MeasurableSpace.comap (R p.1.1 p.1.2) inferInstance)
      (⨆ t : ℕ, MeasurableSpace.comap (C (t : ℤ)) inferInstance) μ)
    (n : ℕ) :
    IdentDistrib (fun ω ↦ reportedAgg J R (n : ℤ) ω - C (n : ℤ) ω)
      (fun ω ↦ reportedAgg J R 0 ω - C 0 ω) μ μ := by
  have _ : IsProbabilityMeasure μ := hR_indep.isProbabilityMeasure
  have h_ind (m : ℕ) : reportedAgg J R (m : ℤ) ⟂ᵢ[μ] C (m : ℤ) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le hRC_indep ?_ ?_
    · rw [← measurable_iff_comap_le, reportedAgg_eq_sum_fin]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      let p : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} :=
        ⟨((m : ℤ) - (j : ℤ), j), by have := j.isLt; omega⟩
      exact (measurable_iff_comap_le.mpr
        (le_iSup (fun q : {p : ℤ × Fin (J + 1) // i₀ ≤ p.1} ↦
          MeasurableSpace.comap (R q.1.1 q.1.2) inferInstance) p))
    · rw [← measurable_iff_comap_le]
      exact measurable_iff_comap_le.mpr
        (le_iSup (fun t : ℕ ↦ MeasurableSpace.comap (C (t : ℤ)) inferInstance) m)
  have hidR : IdentDistrib (reportedAgg J R (n : ℤ)) (reportedAgg J R 0) μ μ :=
    reportedAgg_identDistrib_of_cell hi₀ hR_indep hR_ident n
  have hpair := hidR.prodMk (hC_ident n) (h_ind n) (h_ind 0)
  have hsub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  simpa only [Function.comp_def] using hpair.comp hsub

/-- Expected period reportings as the sum of expected cell reportings (`Backlog_v5.tex:259`). -/
theorem integral_reportedAgg_eq_sum_cell {μ : Measure Ω}
    (hR_ident : ∀ i ≥ i₀, ∀ j : Fin (J + 1), IdentDistrib (R i j) (R 0 j) μ μ)
    {t i : ℤ} (ht : i₀ + (J : ℤ) ≤ t) (hi : i₀ ≤ i)
    (hInt : ∀ j : Fin (J + 1), Integrable (R i j) μ) :
    (∫ ω, reportedAgg J R t ω ∂μ) = ∑ j ∈ Finset.range (J + 1), ∫ ω, R i j ω ∂μ := by
  have hcell : ∀ j ∈ Finset.range (J + 1),
      Integrable (R (t - (j : ℤ)) j) μ ∧
        (∫ ω, R (t - (j : ℤ)) j ω ∂μ) = ∫ ω, R i j ω ∂μ := by
    intro j hj
    have hjlt : j < J + 1 := Finset.mem_range.mp hj
    have hid : IdentDistrib (R (t - (j : ℤ)) j) (R i j) μ μ :=
      (hR_ident (t - (j : ℤ)) (by omega) ⟨j, hjlt⟩).trans
        (hR_ident i hi ⟨j, hjlt⟩).symm
    exact ⟨hid.integrable_iff.mpr (hInt ⟨j, hjlt⟩), hid.integral_eq⟩
  simp_rw [reportedAgg_apply]
  rw [integral_finsetSum _ fun j hj ↦ (hcell j hj).1]
  exact Finset.sum_congr rfl fun j hj ↦ (hcell j hj).2

end UnrolledAndCellIID

section StationaryTrajectory

variable {Ω : Type*} [MeasurableSpace Ω] {i₀ : ℤ} {J : ℕ}
  {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ : Measure Ω} {μ_dev : ℕ → ℝ}

/-- Under `IsClaimsRunoff` and `IsStationaryClaimsRunoff`, the net increments
`n ↦ reportedAgg J R (t₀ + n) - C (t₀ + n)` are mutually independent for `t₀ ≥ i₀ + J`. -/
theorem IsStationaryClaimsRunoff.reportedAgg_sub_capacity_iIndepFun
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ : ℤ} (ht₀ : i₀ + (J : ℤ) ≤ t₀) :
    iIndepFun (fun n : ℕ ↦ fun ω ↦
      reportedAgg J R (t₀ + (n : ℤ)) ω - C (t₀ + (n : ℤ)) ω) μ := by
  let k₀ : ℕ := (t₀ - (i₀ + (J : ℤ))).toNat
  let Z : ℕ ⊕ ℕ → Ω → ℝ := Sum.elim
    (fun m ↦ reportedAgg J R (i₀ + (J : ℤ) + (m : ℤ)))
    (fun m ↦ C (i₀ + (J : ℤ) + (m : ℤ)))
  have hZ_meas : ∀ x, Measurable (Z x) := Sum.rec
    (fun m ↦ measurable_reportedAgg hAx _) (fun m ↦ hAx.measurable_C _)
  have hZ_indep : iIndepFun Z μ :=
    iIndepFun_sumElim hStat.reported_iid hStat.capacity_iid hStat.indep_reported_capacity
  let blk : ℕ → Set (ℕ ⊕ ℕ) := fun n ↦ {Sum.inl (k₀ + n), Sum.inr (k₀ + n)}
  have hblk_disj : Pairwise (Disjoint on blk) := by
    intro m n hmn
    change Disjoint (blk m) (blk n)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [blk, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hmn (by have := Sum.inl.inj h; omega)
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact hmn (by have := Sum.inr.inj h; omega)
  have hblk := iIndep_blockSigma_of_disjoint hZ_indep hZ_meas hblk_disj
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le hblk fun n ↦ ?_
  rw [← measurable_iff_comap_le]
  have hshift : t₀ + (n : ℤ) = i₀ + (J : ℤ) + ((k₀ + n : ℕ) : ℤ) := by omega
  rw [hshift]
  have hR_m : Measurable[TauCeti.Probability.blockSigma Z (blk n)]
      (reportedAgg J R (i₀ + (J : ℤ) + ((k₀ + n : ℕ) : ℤ))) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (i := Sum.inl (k₀ + n)) (Z := Z)
      (Set.mem_insert _ _)
  have hC_m : Measurable[TauCeti.Probability.blockSigma Z (blk n)]
      (C (i₀ + (J : ℤ) + ((k₀ + n : ℕ) : ℤ))) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (i := Sum.inr (k₀ + n)) (Z := Z)
      (Set.mem_insert_of_mem _ rfl)
  exact hR_m.sub hC_m

/-- Under `IsClaimsRunoff` and `IsStationaryClaimsRunoff`, every shifted increment
`reportedAgg J R (t₀ + n) - C (t₀ + n)` has law `μ.map (reportedAgg J R t₀ - C t₀)`. -/
theorem IsStationaryClaimsRunoff.hasLaw_reportedAgg_sub_capacity [IsProbabilityMeasure μ]
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ : ℤ} (ht₀ : i₀ + (J : ℤ) ≤ t₀) (n : ℕ) :
    HasLaw (fun ω ↦ reportedAgg J R (t₀ + (n : ℤ)) ω - C (t₀ + (n : ℤ)) ω)
      (μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω)) μ := by
  have hind (t : ℤ) (ht : i₀ + (J : ℤ) ≤ t) :
      reportedAgg J R t ⟂ᵢ[μ] C t := by
    let k : ℕ := (t - (i₀ + (J : ℤ))).toNat
    have hshift : t = i₀ + (J : ℤ) + (k : ℤ) := by omega
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le hStat.indep_reported_capacity ?_ ?_ <;>
      rw [← measurable_iff_comap_le, hshift]
    · exact measurable_iff_comap_le.mpr
        (le_iSup (fun m : ℕ ↦
          MeasurableSpace.comap (reportedAgg J R (i₀ + (J : ℤ) + (m : ℤ))) inferInstance) k)
    · exact measurable_iff_comap_le.mpr
        (le_iSup (fun m : ℕ ↦
          MeasurableSpace.comap (C (i₀ + (J : ℤ) + (m : ℤ))) inferInstance) k)
  have hidR : IdentDistrib (reportedAgg J R (t₀ + (n : ℤ))) (reportedAgg J R t₀) μ μ :=
    (hStat.identDistrib_reportedAgg (by omega)).trans (hStat.identDistrib_reportedAgg ht₀).symm
  have hidC : IdentDistrib (C (t₀ + (n : ℤ))) (C t₀) μ μ :=
    (hStat.identDistrib_capacity (by omega)).trans (hStat.identDistrib_capacity ht₀).symm
  have hpair := hidR.prodMk hidC (hind _ (by omega)) (hind _ ht₀)
  have hsub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  have hid_sub : IdentDistrib
      (fun ω ↦ reportedAgg J R (t₀ + (n : ℤ)) ω - C (t₀ + (n : ℤ)) ω)
      (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω) μ μ := by
    simpa only [Function.comp_def] using hpair.comp hsub
  exact ⟨hid_sub.aemeasurable_fst, hid_sub.map_eq⟩

private lemma isProbabilityMeasure_reportedAgg_sub_capacity [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (t₀ : ℤ) :
    IsProbabilityMeasure (μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω)) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_reportedAgg hAx t₀).sub (hAx.measurable_C t₀)).aemeasurable).mpr
    inferInstance

private lemma hasLaw_reportedAgg_sub_capacity_walkStepLaw [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ : ℤ} (ht₀ : i₀ + (J : ℤ) ≤ t₀) :
    HasLaw (fun ω (n : ℕ) ↦ reportedAgg J R (t₀ + (n : ℤ)) ω - C (t₀ + (n : ℤ)) ω)
      (walkStepLaw (μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω))) μ := by
  have _ := isProbabilityMeasure_reportedAgg_sub_capacity (μ := μ) hAx t₀
  rw [walkStepLaw_def]
  exact (hStat.reportedAgg_sub_capacity_iIndepFun hAx ht₀).hasLaw_infinitePi
    (hStat.hasLaw_reportedAgg_sub_capacity ht₀)
    (aemeasurable_pi_iff.mpr fun n ↦
      (hStat.hasLaw_reportedAgg_sub_capacity ht₀ n).aemeasurable)

private lemma IsStationaryClaimsRunoff.integrable_and_neg_incrementLaw
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ : ℤ} (ht₀ : i₀ + (J : ℤ) ≤ t₀) :
    let μZ := μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω)
    Integrable id μZ ∧ ∫ z, z ∂μZ < 0 := by
  have hR_int : Integrable (reportedAgg J R t₀) μ := hStat.integrable_reported_all t₀ (by omega)
  have hC_int : Integrable (C t₀) μ := hStat.integrable_capacity_of_ge ht₀
  have hZ_meas : Measurable (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω) :=
    (measurable_reportedAgg hAx t₀).sub (hAx.measurable_C t₀)
  refine ⟨?_, ?_⟩
  · exact (integrable_map_measure aestronglyMeasurable_id hZ_meas.aemeasurable).mpr
      (hR_int.sub hC_int)
  · rw [integral_map hZ_meas.aemeasurable (f := fun z : ℝ ↦ z) aestronglyMeasurable_id,
      integral_sub hR_int hC_int, (hStat.identDistrib_reportedAgg ht₀).integral_eq,
      (hStat.identDistrib_capacity ht₀).integral_eq]
    exact sub_lt_zero.mpr hStat.reported_mean_lt_capacity

/-- Almost sure divergence of net-claim partial sums `∑ (R_s - C_s)` to `-∞`
(`Backlog_v5.tex:264`). -/
theorem IsStationaryClaimsRunoff.ae_tendsto_sum_reportedAgg_sub_capacity_atBot
    [IsProbabilityMeasure μ] (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ : ℤ} (ht₀ : i₀ + (J : ℤ) ≤ t₀) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
        ∑ s ∈ Finset.range n, (reportedAgg J R (t₀ + (s : ℤ)) ω - C (t₀ + (s : ℤ)) ω))
      atTop atBot := by
  have _ := isProbabilityMeasure_reportedAgg_sub_capacity (μ := μ) hAx t₀
  obtain ⟨hint, hneg⟩ := hStat.integrable_and_neg_incrementLaw hAx ht₀
  have hlaw_pi := hasLaw_reportedAgg_sub_capacity_walkStepLaw hAx hStat ht₀
  have hmeas_bot : MeasurableSet
      {z : WalkStepSpace | Tendsto (fun n : ℕ ↦ walkPartialSum n z) atTop atBot} :=
    measurableSet_tendsto atBot (fun n ↦ measurable_walkPartialSum n)
  have hbot : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ walkPartialSum n
        (fun s ↦ reportedAgg J R (t₀ + (s : ℤ)) ω - C (t₀ + (s : ℤ)) ω)) atTop atBot :=
    (ae_map_iff hlaw_pi.aemeasurable hmeas_bot).mp
      (hlaw_pi.map_eq.symm ▸ ae_tendsto_walkPartialSum_atBot hint hneg)
  filter_upwards [hbot] with ω hω
  simpa only [walkPartialSum_def] using hω

/-- Convergence in distribution of `backlogAgg i₀ B (t₀ + n)` to the all-time supremum
`lindleyAllTimeSup` under `walkStepLaw μZ` (`Backlog_v5.tex:260-263`). -/
theorem IsStationaryClaimsRunoff.tendstoInDistribution_backlogAgg [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ : ℤ} (ht₀ : i₀ + (J : ℤ) ≤ t₀) :
    let μZ := μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω)
    TendstoInDistribution (fun (n : ℕ) ω ↦ backlogAgg i₀ B (t₀ + (n : ℤ)) ω)
      atTop lindleyAllTimeSup (fun _ ↦ μ) (walkStepLaw μZ) := by
  intro μZ
  have _ : IsProbabilityMeasure μZ :=
    isProbabilityMeasure_reportedAgg_sub_capacity (μ := μ) hAx t₀
  obtain ⟨hint, hneg⟩ := hStat.integrable_and_neg_incrementLaw hAx ht₀
  have htraj : (fun (n : ℕ) ω ↦ backlogAgg i₀ B (t₀ + (n : ℤ)) ω) =
      fun n ω ↦ lindleyWait (backlogAgg i₀ B t₀ ω)
        (fun k ↦ reportedAgg J R (t₀ + (k : ℤ)) ω) (fun k ↦ C (t₀ + (k : ℤ)) ω) n := by
    ext n ω
    exact backlogAgg_eq_lindleyWait hAx (by omega) ω n
  rw [htraj]
  exact tendstoInDistribution_lindleyWait (measurable_backlogAgg hAx t₀).aemeasurable
    (Filter.Eventually.of_forall (backlogAgg_nonneg hAx t₀))
    (hStat.reportedAgg_sub_capacity_iIndepFun hAx ht₀)
    (hStat.hasLaw_reportedAgg_sub_capacity ht₀) hint hneg

/-- Spitzer's `HasSum` series for the stationary expected backlog (`Backlog_v5.tex:268-271`). -/
theorem IsStationaryClaimsRunoff.hasSum_spitzer_stationary [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ : ℤ} (ht₀ : i₀ + (J : ℤ) ≤ t₀)
    (h2 : MemLp id 2 (μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω))) :
    let μZ := μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω)
    HasSum (fun k : ℕ ↦ (1 / ((k + 1 : ℕ) : ℝ)) *
        ∫ ω, max 0 (∑ s ∈ Finset.range (k + 1),
          (reportedAgg J R (t₀ + (s : ℤ)) ω - C (t₀ + (s : ℤ)) ω)) ∂μ)
      (∫ w, w ∂(lindleyStationaryMeasure μZ)) := by
  intro μZ
  have _ : IsProbabilityMeasure μZ :=
    isProbabilityMeasure_reportedAgg_sub_capacity (μ := μ) hAx t₀
  obtain ⟨hint, hneg⟩ := hStat.integrable_and_neg_incrementLaw hAx ht₀
  have hstat_int : Integrable id (lindleyStationaryMeasure μZ) :=
    integrable_id_lindleyStationaryMeasure h2 hneg
  have hspitz := hasSum_spitzer_lindleyStationaryMeasure hint hneg hstat_int
  have hlaw_pi := hasLaw_reportedAgg_sub_capacity_walkStepLaw hAx hStat ht₀
  refine hspitz.congr_fun fun k ↦ ?_
  congr 1
  have hmeas_pos :
      Measurable (fun z : WalkStepSpace ↦ max (0 : ℝ) (walkPartialSum (k + 1) z)) :=
    measurable_const.max (measurable_walkPartialSum (k + 1))
  rw [← hlaw_pi.map_eq, integral_map hlaw_pi.aemeasurable hmeas_pos.aestronglyMeasurable]
  simp only [walkPartialSum_def]

/-- Spitzer's `tsum` formula for the stationary expected backlog (`Backlog_v5.tex:270-271`). -/
theorem IsStationaryClaimsRunoff.integral_id_stationary_eq_tsum_spitzer [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ : ℤ} (ht₀ : i₀ + (J : ℤ) ≤ t₀)
    (h2 : MemLp id 2 (μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω))) :
    let μZ := μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω)
    (∫ w, w ∂(lindleyStationaryMeasure μZ)) =
      ∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ)) *
        ∫ ω, max 0 (∑ s ∈ Finset.range (k + 1),
          (reportedAgg J R (t₀ + (s : ℤ)) ω - C (t₀ + (s : ℤ)) ω)) ∂μ :=
  (hStat.hasSum_spitzer_stationary hAx ht₀ h2).tsum_eq.symm

end StationaryTrajectory

section HeavyTrafficAndMG1

variable {Ω : Type*} [MeasurableSpace Ω] {i₀ : ℤ} {J : ℕ}
  {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}

/-- Scaled Lindley recursion `B_{t+1}/cBar = max(B_t/cBar + R_t/cBar - C_t/cBar, 0)` for
`cBar > 0` (`Backlog_v5.tex:277-279`). -/
theorem backlogAgg_div_add_one_eq_max (hAx : IsClaimsRunoff i₀ J B R P C)
    {t : ℤ} (ht : i₀ ≤ t) {cBar : ℝ} (hcBar : 0 < cBar) (ω : Ω) :
    backlogAgg i₀ B (t + 1) ω / cBar =
      max (backlogAgg i₀ B t ω / cBar + reportedAgg J R t ω / cBar - C t ω / cBar) 0 := by
  rw [backlogAgg_add_one_eq_max hAx ht ω, ← max_div_div_right hcBar.le, zero_div]
  congr 1
  ring

/-- Heavy-traffic approximation for stationary expected backlog (`Backlog_v5.tex:283`, eq.
`HTA`). -/
def heavyTrafficApprox (μR varR c varC : ℝ) : ℝ :=
  c * ((μR / c) ^ 2 / (2 * (1 - μR / c))) * (varR / μR ^ 2 + varC / c ^ 2)

/-- Unapplied definitional equation for `heavyTrafficApprox`. -/
theorem heavyTrafficApprox_def :
    heavyTrafficApprox = fun μR varR c varC ↦
      c * ((μR / c) ^ 2 / (2 * (1 - μR / c))) * (varR / μR ^ 2 + varC / c ^ 2) := by rfl

@[simp, grind =]
theorem heavyTrafficApprox_apply (μR varR c varC : ℝ) :
    heavyTrafficApprox μR varR c varC =
      c * ((μR / c) ^ 2 / (2 * (1 - μR / c))) * (varR / μR ^ 2 + varC / c ^ 2) := by rfl

/-- Ratio form `heavyTrafficApprox / c` matching `\eqref{eq:HTA}` (`Backlog_v5.tex:283`). -/
theorem heavyTrafficApprox_div_eq (μR varR : ℝ) {c : ℝ} (hc : c ≠ 0) (varC : ℝ) :
    heavyTrafficApprox μR varR c varC / c =
      ((μR / c) ^ 2 / (2 * (1 - μR / c))) * (varR / μR ^ 2 + varC / c ^ 2) := by
  rw [heavyTrafficApprox_apply]
  field_simp [hc]

/-- Bridge between `heavyTrafficApprox` and `ProbabilityTheory.kingmanWaitingApprox`. -/
theorem heavyTrafficApprox_eq_kingmanWaitingApprox (μR varR : ℝ) {c : ℝ} (hc : c ≠ 0)
    (varC : ℝ) :
    heavyTrafficApprox μR varR c varC =
      kingmanWaitingApprox (μR / c) (varR / μR ^ 2) (varC / c ^ 2) μR := by
  rw [heavyTrafficApprox_apply, kingmanWaitingApprox_def]
  field_simp [hc]

/-- `D/G/1` heavy-traffic reduction when `varC = 0` (`Backlog_v5.tex:288`). -/
theorem heavyTrafficApprox_dg1_eq {μR : ℝ} (hμR : μR ≠ 0) (varR : ℝ) {c : ℝ}
    (hc : c ≠ 0) (hcμ : c ≠ μR) :
    heavyTrafficApprox μR varR c 0 = (μR / (c - μR)) * (varR / (2 * μR)) := by
  have hsub : c - μR ≠ 0 := sub_ne_zero.mpr hcμ
  rw [heavyTrafficApprox_apply, zero_div, add_zero]
  field_simp [hμR, hc, hsub]

/-- `M/G/1` heavy-traffic reduction when `varC = c ^ 2` (`Backlog_v5.tex:293`). -/
theorem heavyTrafficApprox_mg1_eq {μR : ℝ} (hμR : μR ≠ 0) (varR : ℝ) {c : ℝ}
    (hc : c ≠ 0) (hcμ : c ≠ μR) :
    heavyTrafficApprox μR varR c (c ^ 2) =
      (μR / (c - μR)) * ((varR + μR ^ 2) / (2 * μR)) := by
  have hsub : c - μR ≠ 0 := sub_ne_zero.mpr hcμ
  rw [heavyTrafficApprox_apply, div_self (pow_ne_zero 2 hc)]
  field_simp [hμR, hc, hsub]

/-- Exact `M/G/1` Pollaczek–Khinchin formula equals `heavyTrafficApprox` when `C ~ Exp(c⁻¹)`
(`Backlog_v5.tex:291-295`). -/
theorem integral_id_mg1StationaryWait_eq_heavyTrafficApprox {μR : Measure ℝ}
    [IsProbabilityMeasure μR] (hsupp : μR (Set.Iio 0) = 0)
    (hR2 : MemLp id 2 μR) (hpos : 0 < ∫ r, r ∂μR) {c : ℝ} (hlt : (∫ r, r ∂μR) < c) :
    (∫ w, w ∂(mg1StationaryWait c⁻¹ μR)) =
      heavyTrafficApprox (∫ r, r ∂μR) (variance id μR) c (variance id (expMeasure c⁻¹)) := by
  have hc_pos : 0 < c := hpos.trans hlt
  have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hrho : mg1TrafficIntensity c⁻¹ μR < 1 := by
    rw [mg1TrafficIntensity_def]
    exact (inv_mul_lt_one₀ hc_pos).mpr hlt
  rw [integral_id_mg1StationaryWait hsupp hc_inv_pos hR2 hrho, mg1MeanWaitFormula_def,
    mg1TrafficIntensity_def, variance_id_expMeasure hc_inv_pos, inv_pow, inv_inv,
    heavyTrafficApprox_mg1_eq hpos.ne' _ hc_pos.ne' (ne_of_gt hlt)]
  have hvar : variance id μR + (∫ r, r ∂μR) ^ 2 = ∫ r, r ^ 2 ∂μR := by
    have hv := variance_eq_sub hR2
    simp only [Pi.pow_apply, id_eq] at hv
    linarith
  have hsub : c - ∫ r, r ∂μR ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  rw [hvar]
  field_simp [hc_pos.ne', hpos.ne', hsub]

/-- Under `IsClaimsRunoff` and `IsStationaryClaimsRunoff`, if `C (i₀ + J)` is exponentially
distributed with mean `c`, the stationary backlog mean equals the `M/G/1` Pollaczek–Khinchin
formula and `heavyTrafficApprox` (`Backlog_v5.tex:291-295`). -/
theorem IsStationaryClaimsRunoff.integral_id_stationary_eq_mg1
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {c : ℝ} (hc_pos : 0 < c) (hC_law : HasLaw (C (i₀ + (J : ℤ))) (expMeasure c⁻¹) μ)
    (hR2 : MemLp (reportedAgg J R (i₀ + (J : ℤ))) 2 μ) :
    let t₀ := i₀ + (J : ℤ)
    let μR := μ.map (reportedAgg J R t₀)
    let μZ := μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω)
    (∫ w, w ∂(lindleyStationaryMeasure μZ)) =
      heavyTrafficApprox (∫ r, r ∂μR) (variance id μR) c (variance id (expMeasure c⁻¹)) := by
  let t₀ := i₀ + (J : ℤ)
  let μR := μ.map (reportedAgg J R t₀)
  let μZ := μ.map (fun ω ↦ reportedAgg J R t₀ ω - C t₀ ω)
  have hR_meas : Measurable (reportedAgg J R t₀) := measurable_reportedAgg hAx t₀
  have hprobR : IsProbabilityMeasure μR :=
    (Measure.isProbabilityMeasure_map_iff hR_meas.aemeasurable).mpr inferInstance
  have hsuppR : μR (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hR_meas measurableSet_Iio]
    have hempty : reportedAgg J R t₀ ⁻¹' Set.Iio 0 = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact reportedAgg_nonneg hAx t₀ ω
    rw [hempty, measure_empty]
  have hR2' : MemLp id 2 μR :=
    (memLp_map_measure_iff aestronglyMeasurable_id hR_meas.aemeasurable).mpr hR2
  have hmeanR : ∫ r, r ∂μR = ∫ ω, reportedAgg J R t₀ ω ∂μ :=
    integral_map hR_meas.aemeasurable (f := fun r : ℝ ↦ r) aestronglyMeasurable_id
  have hmeanC : ∫ ω, C t₀ ω ∂μ = c := by
    dsimp only [t₀]
    rw [hC_law.integral_eq, integral_id_expMeasure (inv_pos.mpr hc_pos), inv_inv]
  have hind : reportedAgg J R t₀ ⟂ᵢ[μ] C t₀ := by
    have hshift : t₀ = i₀ + (J : ℤ) + ((0 : ℕ) : ℤ) := by simp [t₀]
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le hStat.indep_reported_capacity ?_ ?_ <;>
      rw [← measurable_iff_comap_le, hshift]
    · exact measurable_iff_comap_le.mpr
        (le_iSup (fun m : ℕ ↦
          MeasurableSpace.comap (reportedAgg J R (i₀ + (J : ℤ) + (m : ℤ))) inferInstance) 0)
    · exact measurable_iff_comap_le.mpr
        (le_iSup (fun m : ℕ ↦
          MeasurableSpace.comap (C (i₀ + (J : ℤ) + (m : ℤ))) inferInstance) 0)
  have hμZ_eq : μZ = mg1IncrementLaw c⁻¹ μR := by
    have hpair := hind.map_prod_eq_prod_map_map hR_meas.aemeasurable hC_law.aemeasurable
    rw [hC_law.map_eq] at hpair
    have hpair' : μ.map (fun ω ↦ (reportedAgg J R t₀ ω, C t₀ ω)) = μR.prod (expMeasure c⁻¹) :=
      hpair
    change μ.map ((fun p : ℝ × ℝ ↦ p.1 - p.2) ∘
        fun ω ↦ (reportedAgg J R t₀ ω, C t₀ ω)) = _
    rw [← Measure.map_map (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2)
        (hR_meas.prodMk (hAx.measurable_C t₀)),
      hpair', mg1IncrementLaw_def]
  change ∫ w, w ∂(lindleyStationaryMeasure μZ) = _
  rw [hμZ_eq, ← mg1StationaryWait_def]
  exact integral_id_mg1StationaryWait_eq_heavyTrafficApprox hsuppR hR2'
    (by rw [hmeanR]; exact hStat.reported_mean_pos)
    (by rw [hmeanR, ← hmeanC]; exact hStat.reported_mean_lt_capacity)

/-- Kingman `D/G/1` bound in ratio form `c = η * 𝔼[R]` (`Backlog_v5.tex:298-302`, Remark
`rem:poisson_backlog`). -/
theorem integral_id_lindleyStationaryMeasure_map_sub_le_ratio
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX2 : MemLp X 2 μ)
    (hpos : 0 < ∫ ω, X ω ∂μ) {η : ℝ} (hη : 1 < η) :
    let μR := μ.map X
    let c := η * ∫ ω, X ω ∂μ
    (∫ w, w ∂(lindleyStationaryMeasure (μR.map (fun r ↦ r - c)))) ≤
      (1 / (η - 1)) * (variance X μ / (2 * ∫ ω, X ω ∂μ)) := by
  let μR := μ.map X
  have hX_meas : AEMeasurable X μ := hX2.aestronglyMeasurable.aemeasurable
  have hprobR : IsProbabilityMeasure μR :=
    (Measure.isProbabilityMeasure_map_iff hX_meas).mpr inferInstance
  have hR2 : MemLp id 2 μR :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_meas).mpr hX2
  have hmean : ∫ r, r ∂μR = ∫ ω, X ω ∂μ :=
    integral_map hX_meas (f := fun r : ℝ ↦ r) aestronglyMeasurable_id
  have hvar : variance id μR = variance X μ := variance_id_map hX_meas
  have hlt : (∫ r, r ∂μR) < η * ∫ ω, X ω ∂μ := by
    rw [hmean]
    nlinarith
  have hbound := integral_id_lindleyStationaryMeasure_map_sub_le hR2 hlt
  rw [hvar, hmean] at hbound
  refine hbound.trans_eq ?_
  have hη1 : η - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hη)
  have heq : η * (∫ ω, X ω ∂μ) - ∫ ω, X ω ∂μ = (η - 1) * ∫ ω, X ω ∂μ := by ring
  rw [heq]
  field_simp [hη1, hpos.ne']

/-- Poisson specialization of Remark `rem:poisson_backlog`: when `Var[X] = 𝔼[X]`, the bound
reduces to `1 / (2 * (η - 1))` (`Backlog_v5.tex:302`). -/
theorem poisson_backlog_bound_ratio
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX2 : MemLp X 2 μ)
    (hpos : 0 < ∫ ω, X ω ∂μ) (hpois : variance X μ = ∫ ω, X ω ∂μ) {η : ℝ} (hη : 1 < η) :
    let μR := μ.map X
    let c := η * ∫ ω, X ω ∂μ
    (∫ w, w ∂(lindleyStationaryMeasure (μR.map (fun r ↦ r - c)))) ≤ 1 / (2 * (η - 1)) := by
  refine (integral_id_lindleyStationaryMeasure_map_sub_le_ratio hX2 hpos hη).trans_eq ?_
  rw [hpois]
  have hη1 : η - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hη)
  field_simp [hpos.ne', hη1]

/-- Specialization of Remark `rem:poisson_backlog` to `reportedAgg J R t₀`
(`Backlog_v5.tex:298-301`). -/
theorem IsStationaryClaimsRunoff.stationary_dg1_bound_ratio
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_dev : ℕ → ℝ}
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ : ℤ} (ht₀ : i₀ + (J : ℤ) ≤ t₀)
    (hR2 : MemLp (reportedAgg J R t₀) 2 μ) {η : ℝ} (hη : 1 < η) :
    let μR := μ.map (reportedAgg J R t₀)
    let E_R := ∫ ω, reportedAgg J R t₀ ω ∂μ
    (∫ w, w ∂(lindleyStationaryMeasure (μR.map (fun r ↦ r - η * E_R)))) ≤
      (1 / (η - 1)) * (variance (reportedAgg J R t₀) μ / (2 * E_R)) := by
  have hpos : 0 < ∫ ω, reportedAgg J R t₀ ω ∂μ := by
    rw [(hStat.identDistrib_reportedAgg ht₀).integral_eq]
    exact hStat.reported_mean_pos
  exact integral_id_lindleyStationaryMeasure_map_sub_le_ratio hR2 hpos hη

end HeavyTrafficAndMG1

/-! ## Section 3: ULAE Allocation, Cost Models, Convexity, and Optimization -/

section ULAEAllocation

/-- Index set `ℐ` of pairs `(i, j)` active during periods `τ, ..., τ + J_P - 1`
(`Backlog_v5.tex:318`). -/
def ulaeIndexSet (τ : ℤ) (J_P : ℕ) : Finset (ℤ × ℕ) :=
  (Finset.Icc (τ - (J_P : ℤ) + 1) (τ + (J_P : ℤ) - 1) ×ˢ Finset.range J_P).filter
    fun p ↦ τ ≤ p.1 + (p.2 : ℤ) ∧ p.1 + (p.2 : ℤ) ≤ τ + (J_P : ℤ) - 1

/-- Unapplied definitional equation for `ulaeIndexSet`. -/
theorem ulaeIndexSet_def (τ : ℤ) (J_P : ℕ) :
    ulaeIndexSet τ J_P =
      (Finset.Icc (τ - (J_P : ℤ) + 1) (τ + (J_P : ℤ) - 1) ×ˢ Finset.range J_P).filter
        fun p ↦ τ ≤ p.1 + (p.2 : ℤ) ∧ p.1 + (p.2 : ℤ) ≤ τ + (J_P : ℤ) - 1 := by rfl

@[simp, grind =]
theorem mem_ulaeIndexSet_iff (τ : ℤ) (J_P : ℕ) (p : ℤ × ℕ) :
    p ∈ ulaeIndexSet τ J_P ↔
      τ ≤ p.1 + (p.2 : ℤ) ∧ p.1 + (p.2 : ℤ) ≤ τ + (J_P : ℤ) - 1 ∧ p.2 < J_P := by
  simp only [ulaeIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range]
  omega

/-- Summing over `ulaeIndexSet` equals the calendar-diagonal sum (`Backlog_v5.tex:322`). -/
theorem sum_ulaeIndexSet_eq_sum_diag (f : ℤ → ℕ → ℝ) (τ : ℤ) (J_P : ℕ) :
    ∑ p ∈ ulaeIndexSet τ J_P, f p.1 p.2 =
      ∑ k ∈ Finset.range J_P,
        ∑ i ∈ Finset.Icc (τ + (k : ℤ) - (J_P : ℤ) + 1) (τ + (k : ℤ)),
          f i (τ + (k : ℤ) - i).toNat := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : ℤ × ℕ ↦ (⟨(p.1 + (p.2 : ℤ) - τ).toNat, p.1⟩ : (k : ℕ) × ℤ))
    (fun q : (k : ℕ) × ℤ ↦ (q.2, (τ + (q.1 : ℤ) - q.2).toNat))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_ulaeIndexSet_iff] at hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
    rw [mem_ulaeIndexSet_iff]
    dsimp only
    omega
  · intro p hp
    rw [mem_ulaeIndexSet_iff] at hp
    exact Prod.ext rfl (by dsimp only; omega)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
    exact Sigma.ext (by dsimp only; omega) HEq.rfl
  · intro p hp
    rw [mem_ulaeIndexSet_iff] at hp
    dsimp only
    have hto : (τ + ((p.1 + (p.2 : ℤ) - τ).toNat : ℤ) - p.1).toNat = p.2 := by omega
    rw [hto]

/-- Under row-stationarity `∀ i i' j, f i j = f i' j`, `∑_{p ∈ ℐ} f p = J_P * ∑_{j<J_P} f τ j`
(`Backlog_v5.tex:322-323`). -/
theorem sum_ulaeIndexSet_eq_mul_row (f : ℤ → ℕ → ℝ) (τ : ℤ) (J_P : ℕ)
    (hStat : ∀ i i' j, f i j = f i' j) :
    ∑ p ∈ ulaeIndexSet τ J_P, f p.1 p.2 = (J_P : ℝ) * ∑ j ∈ Finset.range J_P, f τ j := by
  have hgroup : ∑ p ∈ ulaeIndexSet τ J_P, f p.1 p.2 =
      ∑ j ∈ Finset.range J_P,
        ∑ i ∈ Finset.Icc (τ - (j : ℤ)) (τ + (J_P : ℤ) - 1 - (j : ℤ)), f i j := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : ℤ × ℕ ↦ (⟨p.2, p.1⟩ : (j : ℕ) × ℤ))
      (fun q : (j : ℕ) × ℤ ↦ (q.2, q.1))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_ulaeIndexSet_iff] at hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
      rw [mem_ulaeIndexSet_iff]
      omega
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  rw [hgroup]
  by_cases hJ : J_P = 0
  · subst hJ; simp
  have hinner : ∀ j ∈ Finset.range J_P,
      ∑ i ∈ Finset.Icc (τ - (j : ℤ)) (τ + (J_P : ℤ) - 1 - (j : ℤ)), f i j =
        (J_P : ℝ) * f τ j := by
    intro j _
    rw [Finset.sum_congr rfl fun i _ ↦ hStat i τ j, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : (τ + (J_P : ℤ) - 1 - (j : ℤ) + 1 - (τ - (j : ℤ))).toNat = J_P := by omega
    rw [hcard]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- Full ULAE index-swap equality chain (`Backlog_v5.tex:322-323`). -/
theorem sum_ulaeIndexSet_chain (f : ℤ → ℕ → ℝ) (τ : ℤ) (J_P : ℕ)
    (hStat : ∀ i i' j, f i j = f i' j) :
    ∑ p ∈ ulaeIndexSet τ J_P, f p.1 p.2 =
      ∑ k ∈ Finset.range J_P,
        ∑ i ∈ Finset.Icc (τ + (k : ℤ) - (J_P : ℤ) + 1) (τ + (k : ℤ)),
          f i (τ + (k : ℤ) - i).toNat ∧
    ∑ k ∈ Finset.range J_P,
        ∑ i ∈ Finset.Icc (τ + (k : ℤ) - (J_P : ℤ) + 1) (τ + (k : ℤ)),
          f i (τ + (k : ℤ) - i).toNat =
      ∑ i ∈ Finset.Icc τ (τ + (J_P : ℤ) - 1), ∑ j ∈ Finset.range J_P, f i j ∧
    ∑ i ∈ Finset.Icc τ (τ + (J_P : ℤ) - 1), ∑ j ∈ Finset.range J_P, f i j =
      (J_P : ℝ) * ∑ j ∈ Finset.range J_P, f τ j := by
  have hdiag := sum_ulaeIndexSet_eq_sum_diag f τ J_P
  have hmul := sum_ulaeIndexSet_eq_mul_row f τ J_P hStat
  have hrect : ∑ i ∈ Finset.Icc τ (τ + (J_P : ℤ) - 1), ∑ j ∈ Finset.range J_P, f i j =
      (J_P : ℝ) * ∑ j ∈ Finset.range J_P, f τ j := by
    by_cases hJ : J_P = 0
    · subst hJ; simp
    have hcon : ∑ i ∈ Finset.Icc τ (τ + (J_P : ℤ) - 1), ∑ j ∈ Finset.range J_P, f i j =
        ∑ _i ∈ Finset.Icc τ (τ + (J_P : ℤ) - 1), ∑ j ∈ Finset.range J_P, f τ j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hStat i τ j
    rw [hcon, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : (τ + (J_P : ℤ) - 1 + 1 - τ).toNat = J_P := by omega
    rw [hcard]
  exact ⟨hdiag, hdiag.symm.trans (hmul.trans hrect.symm), hrect⟩

/-- Cancellation of `1 / J_P` against `J_P` in stationary ULAE allocation
(`Backlog_v5.tex:325`). -/
theorem ulae_period_cost_cancel {J_P : ℕ} (hJ : 1 ≤ J_P) (c_unit : ℝ) :
    (1 / (J_P : ℝ)) * ((J_P : ℝ) * c_unit) = c_unit := by
  have hne : (J_P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

/-- Application of the ULAE index-swap identity to stationary expected processed claims
`f i j = ∫ ω, P i j ω ∂μ`. -/
theorem sum_ulaeIndexSet_integral_P {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ℤ → ℕ → Ω → ℝ) (τ : ℤ) (J_P : ℕ)
    (hP_stat : ∀ i i' j, (∫ ω, P i j ω ∂μ) = ∫ ω, P i' j ω ∂μ) :
    ∑ p ∈ ulaeIndexSet τ J_P, (∫ ω, P p.1 p.2 ω ∂μ) =
      (J_P : ℝ) * ∑ j ∈ Finset.range J_P, ∫ ω, P τ j ω ∂μ :=
  sum_ulaeIndexSet_eq_mul_row (fun i j ↦ ∫ ω, P i j ω ∂μ) τ J_P hP_stat

end ULAEAllocation

section CostModels

/-- Linearly delay-adjusted total expected period cost `μ_i^(ℓ)` (`Backlog_v5.tex:354`,
`\eqref{eq:linear_cost_case}`). -/
def linearPeriodCost (κ_g κ_b κ_c E_R E_B E_C : ℝ) : ℝ :=
  κ_g * E_R + κ_b * E_B + κ_c * (E_C - E_R)

/-- Unapplied definitional equation for `linearPeriodCost`. -/
theorem linearPeriodCost_def :
    linearPeriodCost = fun κ_g κ_b κ_c E_R E_B E_C ↦
      κ_g * E_R + κ_b * E_B + κ_c * (E_C - E_R) := by rfl

@[simp, grind =]
theorem linearPeriodCost_apply (κ_g κ_b κ_c E_R E_B E_C : ℝ) :
    linearPeriodCost κ_g κ_b κ_c E_R E_B E_C =
      κ_g * E_R + κ_b * E_B + κ_c * (E_C - E_R) := by rfl

/-- Non-linearly delay-inflated total expected period cost `μ_i^(ι)` (`Backlog_v5.tex:358-359`,
`\eqref{eq:inflating_cost_case}`). -/
noncomputable def inflatedPeriodCost (κ_g lam_b κ_c E_R E_C : ℝ) (B_exp R_exp : ℕ → ℝ) : ℝ :=
  κ_g * (∑' j : ℕ, lam_b ^ j * (B_exp j + R_exp j - B_exp (j + 1))) + κ_c * (E_C - E_R)

/-- Unapplied definitional equation for `inflatedPeriodCost`. -/
theorem inflatedPeriodCost_def :
    inflatedPeriodCost = fun κ_g lam_b κ_c E_R E_C B_exp R_exp ↦
      κ_g * (∑' j : ℕ, lam_b ^ j * (B_exp j + R_exp j - B_exp (j + 1))) + κ_c * (E_C - E_R) := by
  rfl

@[simp, grind =]
theorem inflatedPeriodCost_apply (κ_g lam_b κ_c E_R E_C : ℝ) (B_exp R_exp : ℕ → ℝ) :
    inflatedPeriodCost κ_g lam_b κ_c E_R E_C B_exp R_exp =
      κ_g * (∑' j : ℕ, lam_b ^ j * (B_exp j + R_exp j - B_exp (j + 1))) + κ_c * (E_C - E_R) := by
  rfl

/-- Ground-up expected claims cost identity `κ_g ∑_{j=0}^J 𝔼[R_{i,j}] = κ_g 𝔼[R_t]`
(`Backlog_v5.tex:331`). -/
theorem IsStationaryClaimsRunoff.groundUpCost_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {i₀ : ℤ} {J : ℕ}
    {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    (κ_g : ℝ) {i t : ℤ} (hi : i₀ + (J : ℤ) ≤ i) (ht : i₀ + (J : ℤ) ≤ t) :
    κ_g * (∑ j ∈ Finset.range (J + 1), ∫ ω, R i j ω ∂μ) =
      κ_g * (∑ j ∈ Finset.range (J + 1), ∫ ω, R (t - (j : ℤ)) j ω ∂μ) ∧
    κ_g * (∑ j ∈ Finset.range (J + 1), ∫ ω, R (t - (j : ℤ)) j ω ∂μ) =
      κ_g * ∫ ω, reportedAgg J R t ω ∂μ := by
  have h1 : ∀ j ∈ Finset.range (J + 1), ∫ ω, R i j ω ∂μ = μ_dev j :=
    fun j _ ↦ hStat.integral_R_eq hAx (by omega) (by omega)
  have h2 : ∀ j ∈ Finset.range (J + 1), ∫ ω, R (t - (j : ℤ)) j ω ∂μ = μ_dev j := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact hStat.integral_R_eq hAx (by omega) (by omega)
  have hsum :
      ∫ ω, reportedAgg J R t ω ∂μ = ∑ j ∈ Finset.range (J + 1), ∫ ω, R (t - (j : ℤ)) j ω ∂μ := by
    simp_rw [reportedAgg_apply]
    exact integral_finsetSum _ fun j _ ↦ hStat.integrable_R hAx (t - (j : ℤ)) j
  refine ⟨?_, by rw [hsum]⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]

/-- Infinite-series backlog expectation across diagonals equals `∫ backlogAgg`
(`Backlog_v5.tex:335`). -/
theorem integral_backlogAgg_eq_tsum_cell {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hInt : ∀ s ≥ i₀, Integrable (reportedAgg J R s) μ) {t : ℤ} (ht : i₀ ≤ t) :
    (∫ ω, backlogAgg i₀ B t ω ∂μ) = ∑' j : ℕ, ∫ ω, B (t - (j : ℤ)) j ω ∂μ := by
  have hzero : ∀ j ∉ Finset.range ((t - i₀).toNat + 1), (∫ ω, B (t - (j : ℤ)) j ω ∂μ) = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hB0 : (fun ω ↦ B (t - (j : ℤ)) j ω) = 0 :=
      funext fun ω ↦ (hAx.zero_before_i₀ (t - (j : ℤ)) (by omega) j ω).2.1
    simp [hB0]
  rw [tsum_eq_sum hzero]
  simp_rw [backlogAgg_eq_sum_range B _ ht]
  exact integral_finsetSum _ fun j _ ↦
    integrable_B_of_integrable_reportedAgg hAx hInt (t - (j : ℤ)) j

/-- Linear cost derivation from cell-level backlog expectations (`Backlog_v5.tex:335`, `354`). -/
theorem linearPeriodCost_eq_tsum_backlog {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hInt : ∀ s ≥ i₀, Integrable (reportedAgg J R s) μ)
    (κ_g κ_b κ_c E_R E_C : ℝ) {t : ℤ} (ht : i₀ ≤ t) :
    κ_g * E_R + (∑' j : ℕ, κ_b * ∫ ω, B (t - (j : ℤ)) j ω ∂μ) + κ_c * (E_C - E_R) =
      linearPeriodCost κ_g κ_b κ_c E_R (∫ ω, backlogAgg i₀ B t ω ∂μ) E_C := by
  rw [tsum_mul_left, ← integral_backlogAgg_eq_tsum_cell hAx hInt ht, linearPeriodCost_apply]

/-- Under `IsClaimsRunoff` and `IsStationaryClaimsRunoff`, the delay-inflated processed cost
equals `inflatedPeriodCost` (`Backlog_v5.tex:343-345`, `358-359`). -/
theorem IsStationaryClaimsRunoff.inflatedPeriodCost_eq_tsum_P {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    {μ_dev : ℕ → ℝ} (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    (κ_g lam_b κ_c E_R E_C : ℝ) (i : ℤ) :
    κ_g * (∑' j : ℕ, lam_b ^ j * ∫ ω, P i j ω ∂μ) + κ_c * (E_C - E_R) =
      inflatedPeriodCost κ_g lam_b κ_c E_R E_C
        (fun j ↦ ∫ ω, B i j ω ∂μ) (fun j ↦ ∫ ω, R i j ω ∂μ) := by
  rw [inflatedPeriodCost_apply]
  congr 2
  refine tsum_congr fun j ↦ ?_
  have hB : Integrable (B i j) μ := hStat.integrable_B hAx i j
  have hR : Integrable (R i j) μ := hStat.integrable_R hAx i j
  have hB1 : Integrable (B i (j + 1)) μ := hStat.integrable_B hAx i (j + 1)
  have hdyn : P i j = fun ω ↦ B i j ω + R i j ω - B i (j + 1) ω := by
    ext ω; linarith [hAx.backlog_dynamics_all i j ω]
  rw [hdyn, integral_sub (show Integrable (fun ω ↦ B i j ω + R i j ω) μ from hB.add hR) hB1,
    integral_add hB hR]

end CostModels

section CostConvexity

open PaperLib.Probability in
/-- **Harel-type convexity of stationary mean backlog** for scaled i.i.d. capacity `c * U`
with unit-mean `U` (`Backlog_v5.tex:362`). -/
theorem convexOn_integral_lindleyStationaryMeasure_prod_mul {μR μU : Measure ℝ}
    [IsProbabilityMeasure μR] [IsProbabilityMeasure μU]
    (hR2 : MemLp id 2 μR) (hU2 : MemLp id 2 μU) (hU_mean : ∫ u, u ∂μU = 1) :
    ConvexOn ℝ (Set.Ioi (∫ r, r ∂μR)) fun c : ℝ ↦
      ∫ w, w ∂(lindleyStationaryMeasure ((μR.prod μU).map (fun p : ℝ × ℝ ↦ p.1 - c * p.2))) := by
  refine ⟨convex_Ioi _, fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
  let c := a * c₁ + b * c₂
  have hc : ∫ r, r ∂μR < c := convex_Ioi (∫ r, r ∂μR) hc₁ hc₂ ha hb hab
  let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μR.prod μU
  let W : ℝ → ℕ → (ℕ → ℝ × ℝ) → ℝ := fun t n ω ↦
    lindleyWait 0 (fun j ↦ (ω j).1) (fun j ↦ t * (ω j).2) n
  have hmp (j : ℕ) : MeasurePreserving (Function.eval j) P (μR.prod μU) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μR.prod μU) j
  have hf2 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (μR.prod μU) :=
    hR2.comp_measurePreserving measurePreserving_fst
  have hg2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (μR.prod μU) :=
    hU2.comp_measurePreserving measurePreserving_snd
  have hF_int (t : ℝ) (n : ℕ) : Integrable (W t n) P :=
    integrable_lindleyWait_zero
      (fun j _ ↦ (hf2.comp_measurePreserving (hmp j)).integrable one_le_two)
      (fun j _ ↦ ((hg2.comp_measurePreserving (hmp j)).integrable one_le_two).const_mul t)
  have hW_conv (n : ℕ) (ω : ℕ → ℝ × ℝ) :
      W c n ω ≤ a * W c₁ n ω + b * W c₂ n ω := by
    have hle := lindleyWait_convex_le ha hb 0 0
      (fun j ↦ (ω j).1) (fun j ↦ (ω j).1)
      (fun j ↦ c₁ * (ω j).2) (fun j ↦ c₂ * (ω j).2) n
    have h0 : a * (0 : ℝ) + b * 0 = 0 := by ring
    have hS : (a • fun j ↦ (ω j).1) + (b • fun j ↦ (ω j).1) = fun j ↦ (ω j).1 := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (ω j).1 * hab
    have hA : (a • fun j ↦ c₁ * (ω j).2) + (b • fun j ↦ c₂ * (ω j).2) =
        fun j ↦ c * (ω j).2 := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]; ring
    rwa [h0, hS, hA] at hle
  have hInt_conv (n : ℕ) :
      (∫ ω, W c n ω ∂P) ≤ a * (∫ ω, W c₁ n ω ∂P) + b * (∫ ω, W c₂ n ω ∂P) := by
    have hRHS_int : Integrable (fun ω ↦ a * W c₁ n ω + b * W c₂ n ω) P :=
      ((hF_int c₁ n).const_mul a).add ((hF_int c₂ n).const_mul b)
    refine (integral_mono (hF_int c n) hRHS_int (hW_conv n)).trans_eq ?_
    rw [integral_add ((hF_int c₁ n).const_mul a) ((hF_int c₂ n).const_mul b),
      integral_const_mul, integral_const_mul]
  have hlim (t : ℝ) (ht : ∫ r, r ∂μR < t) :
      Tendsto (fun n : ℕ ↦ ∫ ω, W t n ω ∂P) atTop
        (𝓝 (∫ w, w ∂(lindleyStationaryMeasure
          ((μR.prod μU).map (fun p : ℝ × ℝ ↦ p.1 - t * p.2))))) := by
    let diff : ℝ × ℝ → ℝ := fun p ↦ p.1 - t * p.2
    let μZ := (μR.prod μU).map diff
    have hdiff_meas : Measurable diff := measurable_fst.sub (measurable_const.mul measurable_snd)
    have hprobZ : IsProbabilityMeasure μZ :=
      (Measure.isProbabilityMeasure_map_iff hdiff_meas.aemeasurable).mpr inferInstance
    have hZ2 : MemLp id 2 μZ :=
      (memLp_map_measure_iff aestronglyMeasurable_id hdiff_meas.aemeasurable).mpr
        (hf2.sub (hg2.const_mul t))
    have hmeanZ : ∫ z, z ∂μZ = (∫ r, r ∂μR) - t := by
      rw [integral_map hdiff_meas.aemeasurable (f := fun z : ℝ ↦ z) aestronglyMeasurable_id,
        integral_sub (hf2.integrable one_le_two) ((hg2.integrable one_le_two).const_mul t),
        integral_const_mul]
      have h1 : ∫ p : ℝ × ℝ, p.1 ∂(μR.prod μU) = ∫ r, r ∂μR := by
        conv_rhs => rw [← (measurePreserving_fst (μ := μR) (ν := μU)).map_eq]
        exact (integral_map measurable_fst.aemeasurable
          (f := fun r : ℝ ↦ r) aestronglyMeasurable_id).symm
      have h2 : ∫ p : ℝ × ℝ, p.2 ∂(μR.prod μU) = ∫ u, u ∂μU := by
        conv_rhs => rw [← (measurePreserving_snd (μ := μR) (ν := μU)).map_eq]
        exact (integral_map measurable_snd.aemeasurable
          (f := fun u : ℝ ↦ u) aestronglyMeasurable_id).symm
      rw [h1, h2, hU_mean, mul_one]
    have hneg : ∫ z, z ∂μZ < 0 := by linarith
    have hintZ : Integrable id μZ := hZ2.integrable one_le_two
    have hstat_int : Integrable id (lindleyStationaryMeasure μZ) :=
      integrable_id_lindleyStationaryMeasure hZ2 hneg
    have hsup_int : Integrable lindleyAllTimeSup (walkStepLaw μZ) :=
      (integrable_map_measure aestronglyMeasurable_id
        measurable_lindleyAllTimeSup.aemeasurable).mp (by rwa [← lindleyStationaryMeasure_def])
    have hlaw_Φ : HasLaw (fun ω (j : ℕ) ↦ diff (ω j)) (walkStepLaw μZ) P := by
      rw [walkStepLaw_def]
      have hind_coord : iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ × ℝ) ↦ ω j) P :=
        iIndepFun_infinitePi fun _ ↦ measurable_id
      have hind_diff : iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ × ℝ) ↦ diff (ω j)) P :=
        hind_coord.comp (fun _ ↦ diff) (fun _ ↦ hdiff_meas)
      have hlaw_j : ∀ j : ℕ, HasLaw (fun ω : ℕ → ℝ × ℝ ↦ diff (ω j)) μZ P := fun j ↦
        ⟨(hdiff_meas.comp (measurable_pi_apply j)).aemeasurable, by
          change P.map (diff ∘ fun ω : ℕ → ℝ × ℝ ↦ ω j) = μZ
          rw [← Measure.map_map hdiff_meas (measurable_pi_apply j),
            Measure.infinitePi_map_eval (fun _ : ℕ ↦ μR.prod μU) j]⟩
      exact hind_diff.hasLaw_infinitePi hlaw_j
        (aemeasurable_pi_iff.mpr fun j ↦ (hlaw_j j).aemeasurable)
    have heq_n (n : ℕ) : (∫ ω, W t n ω ∂P) =
        ∫ z, walkMax (fun k (u : WalkStepSpace) ↦ u k) n z ∂(walkStepLaw μZ) := by
      have hW_eq : W t n =
          fun ω ↦ lindleyWait 0 (fun j ↦ diff (ω j)) (fun _ ↦ 0) n := by
        ext ω
        dsimp only [W, diff]
        simpa only [sub_add_cancel, zero_add] using
          lindleyWait_add_const 0 (fun j ↦ (ω j).1 - t * (ω j).2) (fun _ ↦ 0)
            (fun j ↦ t * (ω j).2) n
      have hmeas_w : Measurable (fun u : WalkStepSpace ↦ lindleyWait 0 u (fun _ ↦ 0) n) :=
        measurable_lindleyWait measurable_const (fun k _ ↦ measurable_pi_apply k)
          (fun _ _ ↦ measurable_const)
      rw [hW_eq, ← integral_map hlaw_Φ.aemeasurable hmeas_w.aestronglyMeasurable,
        hlaw_Φ.map_eq, (identDistrib_lindleyWait_zero_walkMax μZ n).integral_eq]
    simp_rw [heq_n]
    have hstat_eq : ∫ w, w ∂(lindleyStationaryMeasure μZ) =
        ∫ z, lindleyAllTimeSup z ∂(walkStepLaw μZ) := by
      rw [lindleyStationaryMeasure_def]
      exact integral_map measurable_lindleyAllTimeSup.aemeasurable
        (f := fun w : ℝ ↦ w) aestronglyMeasurable_id
    rw [hstat_eq]
    have hmeas_walkMax (n : ℕ) :
        Measurable (walkMax (fun k (u : WalkStepSpace) ↦ u k) n) := by
      induction n with
      | zero =>
        rw [show walkMax (fun k (u : WalkStepSpace) ↦ u k) 0 = fun _ ↦ 0 by ext u; simp]
        exact measurable_const
      | succ m ih =>
        have hsucc : walkMax (fun k (u : WalkStepSpace) ↦ u k) (m + 1) =
            fun u ↦ max (walkMax (fun k (z : WalkStepSpace) ↦ z k) m u)
              (walkPartialSum (m + 1) u) := by
          ext u; rw [walkMax_succ, walkPartialSum_eq_walkSum]
        rw [hsucc]
        exact ih.max (measurable_walkPartialSum (m + 1))
    refine tendsto_integral_of_dominated_convergence lindleyAllTimeSup
      (fun n ↦ (hmeas_walkMax n).aestronglyMeasurable) hsup_int (fun n ↦ ?_)
      (ae_tendsto_walkMax_lindleyAllTimeSup hintZ hneg)
    filter_upwards [ae_bddAbove_range_walkPartialSum hintZ hneg] with u hbdd
    rw [Real.norm_eq_abs, abs_of_nonneg (walkMax_nonneg _ n u), walkMax_def,
      lindleyAllTimeSup_def]
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    rw [← walkPartialSum_eq_walkSum]
    exact le_ciSup hbdd k
  exact le_of_tendsto_of_tendsto (hlim c hc) ((tendsto_const_nhds.mul (hlim c₁ hc₁)).add
    (tendsto_const_nhds.mul (hlim c₂ hc₂))) (Filter.Eventually.of_forall hInt_conv)

/-- **Convexity of `D/G/1` stationary expected backlog** as a function of deterministic capacity
`c ∈ (𝔼[R], ∞)` (`Backlog_v5.tex:362`). -/
theorem convexOn_integral_lindleyStationaryMeasure_map_sub {μR : Measure ℝ}
    [IsProbabilityMeasure μR] (hR2 : MemLp id 2 μR) :
    ConvexOn ℝ (Set.Ioi (∫ r, r ∂μR)) fun c : ℝ ↦
      ∫ w, w ∂(lindleyStationaryMeasure (μR.map (fun r ↦ r - c))) := by
  have hU2 : MemLp id 2 (Measure.dirac (1 : ℝ)) :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr
      (integrable_dirac (by simp))
  have hU_mean : ∫ u, u ∂(Measure.dirac (1 : ℝ)) = 1 := integral_dirac (fun u ↦ u) 1
  have hconv := convexOn_integral_lindleyStationaryMeasure_prod_mul hR2 hU2 hU_mean
  have hmap (c : ℝ) :
      (μR.prod (Measure.dirac (1 : ℝ))).map (fun p : ℝ × ℝ ↦ p.1 - c * p.2) =
        μR.map (fun r ↦ r - c) := by
    rw [Measure.prod_dirac, Measure.map_map
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - c * p.2)
      (by fun_prop : Measurable fun r : ℝ ↦ (r, (1 : ℝ)))]
    congr 1; ext r; simp
  simpa only [hmap] using hconv

/-- Generic convexity of `linearPeriodCost` whenever `E_B` is convex and `0 ≤ κ_b`
(`Backlog_v5.tex:362`). -/
theorem convexOn_linearPeriodCost (κ_g κ_b κ_c E_R : ℝ) (hκb : 0 ≤ κ_b) {S : Set ℝ}
    {E_B : ℝ → ℝ} (hE_B : ConvexOn ℝ S E_B) :
    ConvexOn ℝ S fun c : ℝ ↦ linearPeriodCost κ_g κ_b κ_c E_R (E_B c) c := by
  refine ⟨hE_B.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [linearPeriodCost_apply, smul_eq_mul]
  have hB := hE_B.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hB
  have hlin : κ_g * E_R + κ_b * (a * E_B x + b * E_B y) + κ_c * (a * x + b * y - E_R) =
      a * (κ_g * E_R + κ_b * E_B x + κ_c * (x - E_R)) +
        b * (κ_g * E_R + κ_b * E_B y + κ_c * (y - E_R)) := by
    calc κ_g * E_R + κ_b * (a * E_B x + b * E_B y) + κ_c * (a * x + b * y - E_R)
        = (a + b) * (κ_g * E_R) + κ_b * (a * E_B x + b * E_B y) +
            κ_c * (a * x + b * y - (a + b) * E_R) := by simp only [hab, one_mul]
      _ = a * (κ_g * E_R + κ_b * E_B x + κ_c * (x - E_R)) +
            b * (κ_g * E_R + κ_b * E_B y + κ_c * (y - E_R)) := by ring
  linarith [mul_le_mul_of_nonneg_left hB hκb, hlin]

/-- Convexity of linear total expected cost `μ_i^(ℓ)` in mean capacity `c > 𝔼[R]` for scaled
capacity `c * U` (`Backlog_v5.tex:362`). -/
theorem convexOn_linearPeriodCost_prod_mul {μR μU : Measure ℝ} [IsProbabilityMeasure μR]
    [IsProbabilityMeasure μU] (hR2 : MemLp id 2 μR) (hU2 : MemLp id 2 μU)
    (hU_mean : ∫ u, u ∂μU = 1) (κ_g κ_b κ_c : ℝ) (hκb : 0 ≤ κ_b) :
    ConvexOn ℝ (Set.Ioi (∫ r, r ∂μR)) fun c : ℝ ↦
      linearPeriodCost κ_g κ_b κ_c (∫ r, r ∂μR)
        (∫ w, w ∂(lindleyStationaryMeasure ((μR.prod μU).map (fun p : ℝ × ℝ ↦ p.1 - c * p.2))))
        c :=
  convexOn_linearPeriodCost κ_g κ_b κ_c (∫ r, r ∂μR) hκb
    (convexOn_integral_lindleyStationaryMeasure_prod_mul hR2 hU2 hU_mean)

/-- Convexity of linear total expected cost `μ_i^(ℓ)` in deterministic capacity `c > 𝔼[R]`
(`Backlog_v5.tex:362`). -/
theorem convexOn_linearPeriodCost_dg1 {μR : Measure ℝ} [IsProbabilityMeasure μR]
    (hR2 : MemLp id 2 μR) (κ_g κ_b κ_c : ℝ) (hκb : 0 ≤ κ_b) :
    ConvexOn ℝ (Set.Ioi (∫ r, r ∂μR)) fun c : ℝ ↦
      linearPeriodCost κ_g κ_b κ_c (∫ r, r ∂μR)
        (∫ w, w ∂(lindleyStationaryMeasure (μR.map (fun r ↦ r - c)))) c :=
  convexOn_linearPeriodCost κ_g κ_b κ_c (∫ r, r ∂μR) hκb
    (convexOn_integral_lindleyStationaryMeasure_map_sub hR2)

end CostConvexity

section OptimalCapacityExample

/-- Exact square-completion identity for the heavy-traffic linear period cost
(`Backlog_v5.tex:370-372`). -/
theorem hta_linearCost_eq_sub_sq {κ_g κ_b κ_c α μR c : ℝ}
    (hκb : 0 < κ_b) (hκc : 0 < κ_c) (hα : 0 < α) (hμR : 0 < μR) (hc : μR < c) :
    κ_g * μR + κ_b * (α * μR / (c - μR)) + κ_c * (c - μR) =
      (κ_g * μR + 2 * Real.sqrt (α * κ_b * κ_c * μR)) +
        (Real.sqrt (κ_b * α * μR / (c - μR)) - Real.sqrt (κ_c * (c - μR))) ^ 2 := by
  have hx : 0 < c - μR := sub_pos.mpr hc
  have h1 : 0 ≤ κ_b * α * μR / (c - μR) := by positivity
  have h2 : 0 ≤ κ_c * (c - μR) := by positivity
  have hmul : (κ_b * α * μR / (c - μR)) * (κ_c * (c - μR)) = α * κ_b * κ_c * μR := by
    field_simp [hx.ne']
  rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc 2, ← Real.sqrt_mul h1, hmul]
  ring

/-- Unique exact minimization of the heavy-traffic linear cost on `(μR, ∞)`
(`Backlog_v5.tex:370-372`). -/
theorem hta_linearCost_isMinOn_and_unique {κ_g κ_b κ_c α μR : ℝ}
    (hκb : 0 < κ_b) (hκc : 0 < κ_c) (hα : 0 < α) (hμR : 0 < μR) :
    let f : ℝ → ℝ := fun c ↦ κ_g * μR + κ_b * (α * μR / (c - μR)) + κ_c * (c - μR)
    let cOpt : ℝ := μR + Real.sqrt (α * μR * κ_b / κ_c)
    let vOpt : ℝ := κ_g * μR + 2 * Real.sqrt (α * κ_b * κ_c * μR)
    cOpt ∈ Set.Ioi μR ∧ f cOpt = vOpt ∧ IsMinOn f (Set.Ioi μR) cOpt ∧
      ∀ c ∈ Set.Ioi μR, f c = vOpt ↔ c = cOpt := by
  intro f cOpt vOpt
  have hrad : 0 < α * μR * κ_b / κ_c := by positivity
  have hs_pos : 0 < Real.sqrt (α * μR * κ_b / κ_c) := Real.sqrt_pos.mpr hrad
  have hcOpt_mem : cOpt ∈ Set.Ioi μR := by simp [cOpt, hs_pos]
  have hf_ge : ∀ c ∈ Set.Ioi μR, vOpt ≤ f c ∧ (f c = vOpt ↔ c = cOpt) := by
    intro c hc
    have hc' : μR < c := Set.mem_Ioi.mp hc
    have hx : 0 < c - μR := sub_pos.mpr hc'
    have hid := hta_linearCost_eq_sub_sq (κ_g := κ_g) hκb hκc hα hμR hc'
    have hf_eq : f c = vOpt + (Real.sqrt (κ_b * α * μR / (c - μR)) -
        Real.sqrt (κ_c * (c - μR))) ^ 2 := hid
    refine ⟨by linarith [sq_nonneg (Real.sqrt (κ_b * α * μR / (c - μR)) -
      Real.sqrt (κ_c * (c - μR)))], ?_⟩
    rw [hf_eq]
    constructor
    · intro heq
      have hsq0 : Real.sqrt (κ_b * α * μR / (c - μR)) - Real.sqrt (κ_c * (c - μR)) = 0 :=
        sq_eq_zero_iff.mp (by linarith)
      have hsqrt_eq : Real.sqrt (κ_b * α * μR / (c - μR)) = Real.sqrt (κ_c * (c - μR)) :=
        sub_eq_zero.mp hsq0
      have hsq_eq := congrArg (· ^ 2) hsqrt_eq
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq_eq
      have hcx : (c - μR) ^ 2 = α * μR * κ_b / κ_c := by
        field_simp [hx.ne', hκc.ne'] at hsq_eq ⊢
        linarith
      have hcx_sqrt : c - μR = Real.sqrt (α * μR * κ_b / κ_c) := by
        rw [← hcx, Real.sqrt_sq hx.le]
      linarith
    · rintro rfl
      have hs_eq : cOpt - μR = Real.sqrt (α * μR * κ_b / κ_c) := by simp [cOpt]
      have h1 : κ_b * α * μR / (cOpt - μR) = κ_c * (cOpt - μR) := by
        have hsq : (cOpt - μR) ^ 2 = α * μR * κ_b / κ_c := by
          rw [hs_eq, Real.sq_sqrt hrad.le]
        field_simp [hs_pos.ne', hκc.ne'] at hsq ⊢
        linarith
      rw [h1, sub_self, sq, mul_zero, add_zero]
  refine ⟨hcOpt_mem, (hf_ge cOpt hcOpt_mem).2.mpr rfl, ?_, fun c hc ↦ (hf_ge c hc).2⟩
  intro c hc
  rw [(hf_ge cOpt hcOpt_mem).2.mpr rfl]
  exact (hf_ge c hc).1

/-- `D/G/1` specialization `α = varR / (2 * μR)` (`Backlog_v5.tex:373`). -/
theorem hta_linearCost_dg1_isMinOn_and_unique {κ_g κ_b κ_c varR μR : ℝ}
    (hκb : 0 < κ_b) (hκc : 0 < κ_c) (hvar : 0 < varR) (hμR : 0 < μR) :
    let f : ℝ → ℝ := fun c ↦
      linearPeriodCost κ_g κ_b κ_c μR (heavyTrafficApprox μR varR c 0) c
    let cOpt : ℝ := μR + Real.sqrt (varR * κ_b / (2 * κ_c))
    let vOpt : ℝ := κ_g * μR + Real.sqrt (2 * κ_b * κ_c * varR)
    cOpt ∈ Set.Ioi μR ∧ f cOpt = vOpt ∧ IsMinOn f (Set.Ioi μR) cOpt ∧
      ∀ c ∈ Set.Ioi μR, f c = vOpt ↔ c = cOpt := by
  intro f cOpt vOpt
  let α : ℝ := varR / (2 * μR)
  have hα : 0 < α := by positivity
  have hc_rad : α * μR * κ_b / κ_c = varR * κ_b / (2 * κ_c) := by
    dsimp only [α]; field_simp [hμR.ne', hκc.ne']
  have hv_rad : 2 * Real.sqrt (α * κ_b * κ_c * μR) = Real.sqrt (2 * κ_b * κ_c * varR) := by
    conv_lhs =>
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq zero_le_two).symm,
        ← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp only [α]
    field_simp [hμR.ne']
  have hf_eq : Set.EqOn f
      (fun c ↦ κ_g * μR + κ_b * (α * μR / (c - μR)) + κ_c * (c - μR)) (Set.Ioi μR) := by
    intro c hc
    have hc' : μR < c := Set.mem_Ioi.mp hc
    have hc_pos : 0 < c := hμR.trans hc'
    dsimp only [f]
    rw [linearPeriodCost_apply,
      heavyTrafficApprox_dg1_eq hμR.ne' varR hc_pos.ne' (ne_of_gt hc')]
    dsimp only [α]
    have hsub : c - μR ≠ 0 := sub_ne_zero.mpr (ne_of_gt hc')
    field_simp [hμR.ne', hsub]
  have hbase := hta_linearCost_isMinOn_and_unique (κ_g := κ_g) hκb hκc hα hμR
  dsimp only at hbase
  rw [hc_rad, hv_rad] at hbase
  rcases hbase with ⟨hmem, heval, hmin, huniq⟩
  refine ⟨hmem, (hf_eq hmem).trans heval, ?_, ?_⟩
  · intro c hc
    change f cOpt ≤ f c
    rw [hf_eq hc, hf_eq hmem]
    exact hmin hc
  · intro c hc
    rw [hf_eq hc]
    exact huniq c hc

end OptimalCapacityExample

end Papers.arxiv_2409_09091

end
