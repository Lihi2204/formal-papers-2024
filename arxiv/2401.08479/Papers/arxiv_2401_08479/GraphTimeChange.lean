module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08479.GraphVariationBound
public import Papers.arxiv_2401_08479.PicardTheorem
public import Papers.arxiv_2401_08479.VariationContent

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Time-Change Variational Principle for Circle Graphs and Real Trees

Formalization of Section 5 Theorem 5.3 and Corollary 5.4 from Gröger and Troscheit (*On
continuum real trees of circle maps and
their graphs*, `arXiv:2401.08479`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_08479.upperBoxDim_circleGraph_timeChange_le`,
  `Papers.arxiv_2401_08479.one_le_upperBoxDim_circleGraph`: universal upper bound
  $\overline{\dim}_{\mathrm{B}} \Gamma(f \circ \tau) \le 2 - (\overline{\dim}_{\mathrm{B}}
  \mathcal{T}(f))^{-1}$ and lower bound $1 \le \overline{\dim}_{\mathrm{B}} \Gamma(f)$.
- `Papers.arxiv_2401_08479.exists_timeChange_upperBoxDim_circleGraph_eq`,
  `upperBoxDim_circleTree_eq_iSup_timeChange`: Theorem 5.3, existence of $\overline{\tau} \in
  \mathrm{Homeo}(\mathbb{S}^1)$
  attaining $2 - (\overline{\dim}_{\mathrm{B}} \mathcal{T}(f))^{-1} = 2 - I(f)^{-1}$ and the
  `iSup` variational principle.
- `Papers.arxiv_2401_08479.one_le_modifiedUpperBoxDim_circleTree_univ`,
  `Papers.arxiv_2401_08479.exists_timeChange_modifiedUpperBoxDim_le_upperBoxDim_circleGraph`:
  Corollary 5.4, $1 \le \overline{\dim}_{\mathrm{MB}} \mathcal{T}(f)$
  and existence of $\underline{\tau}$ with $\overline{\dim}_{\mathrm{B}} \Gamma(f \circ
  \underline{\tau}) \ge 2 - (\overline{\dim}_{\mathrm{MB}} \mathcal{T}(f))^{-1}$.

## Source correspondence

- `ContinuumTreeDuals.tex` (`arXiv:2401.08479`, Section 5):
  - Time-change upper bound (lines 1261–1276): `upperBoxDim_circleGraph_timeChange_le`.
  - Theorem 5.3 (`\label{thm:shmerkin}`, lines 1279–1293, proof lines 1322–1500):
    `exists_timeChange_upperBoxDim_circleGraph_eq`, `upperBoxDim_circleTree_eq_iSup_timeChange`.
  - Corollary 5.4 (`\label{thm:modified}`, lines 1301–1308, proof lines 1513–1539):
    `one_le_modifiedUpperBoxDim_circleTree_univ`,
    `exists_timeChange_modifiedUpperBoxDim_le_upperBoxDim_circleGraph`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 1. Time-Change Upper Bound and Graph Dimension Lower Bound -/

/-- For every non-constant continuous circle map $f \in C(\mathbb{S}^1)$ and every homeomorphism
$\tau \in \mathrm{Homeo}(\mathbb{S}^1)$,
$\overline{\dim}_{\mathrm{B}} \Gamma(f \circ \tau) \le 2 -
(\overline{\dim}_{\mathrm{B}} \mathcal{T}(f))^{-1}$. -/
theorem upperBoxDim_circleGraph_timeChange_le {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) (τ : UnitAddCircle ≃ₜ UnitAddCircle) :
    Metric.upperBoxDim (circleGraph (f.comp ⟨τ, τ.continuous⟩)) ≤
      2 - (Metric.upperBoxDim (univ : Set (CircleTree f)))⁻¹ := by
  let g : C(UnitAddCircle, ℝ) := f.comp ⟨τ, τ.continuous⟩
  have hg : ∃ x y : UnitAddCircle, g x ≠ g y := by
    obtain ⟨x, y, hxy⟩ := hf; exact ⟨τ.symm x, τ.symm y, by simpa [g] using hxy⟩
  let e : CircleTree g ≃ᵢ CircleTree f := circleTree_timeChange_isometry f τ
  have himg : e '' (univ : Set (CircleTree g)) = univ := by
    rw [image_univ]; exact e.surjective.range_eq
  have hdim : Metric.upperBoxDim (univ : Set (CircleTree g)) =
      Metric.upperBoxDim (univ : Set (CircleTree f)) := by
    rw [← himg]; exact e.isometry.biLipschitzWith.biLipschitzOnWith.upperBoxDim_image.symm
  rw [← hdim, picard_upperBoxDim_eq_max_one_variationIndex hg]
  exact upperBoxDim_circleGraph_le_variationIndex g

/-- Every continuous circle map $f \in C(\mathbb{S}^1)$ satisfies
$1 \le \overline{\dim}_{\mathrm{B}} \Gamma(f)$. -/
theorem one_le_upperBoxDim_circleGraph (f : C(UnitAddCircle, ℝ)) :
    1 ≤ Metric.upperBoxDim (circleGraph f) := by
  rw [upperBoxDim_circleGraph_eq]
  let g : ℝ → ℝ := fun t ↦ f (t : UnitAddCircle)
  have hfst_img : Prod.fst '' intervalGraph g = Icc (0 : ℝ) 1 := by
    ext t
    refine ⟨?_, fun ht ↦ ⟨(t, g t), mem_intervalGraph.mpr ⟨ht, rfl⟩, rfl⟩⟩
    rintro ⟨⟨x, _⟩, hx, rfl⟩; exact (mem_intervalGraph.mp hx).1
  have hfst_lip : LipschitzOnWith 1 Prod.fst (intervalGraph g) := fun p _ q _ ↦ by
    rw [ENNReal.coe_one, one_mul]; exact le_max_left (edist p.1 q.1) (edist p.2 q.2)
  have hIcc_le : Metric.upperBoxDim (Icc (0 : ℝ) 1) ≤ Metric.upperBoxDim (intervalGraph g) := by
    rw [Metric.upperBoxDim_def]
    refine le_iInf₂ fun s ⟨C, hC⟩ ↦ Metric.upperBoxDim_le_of_hasBoxScaling (C := C) (s := s)
      ⟨isBounded_Icc 0 1, fun ε h0 h1 ↦ ?_⟩
    have hcov :
        Metric.coveringNumber ε (Icc (0 : ℝ) 1) ≤ Metric.coveringNumber ε (intervalGraph g) := by
      rw [← hfst_img]
      simpa using Metric.coveringNumber_image_le_of_lipschitzOnWith (ε := ε) hfst_lip
    exact (ENat.toENNReal_mono hcov).trans (hC.2 h0 h1)
  exact Metric.upperBoxDim_Icc_zero_one.symm.trans_le hIcc_le

/-! ### 2. Gluing Endpoint-Fixing Interval Homeomorphisms onto $\mathbb{S}^1$ -/

private noncomputable def circleMapOfIccHomeo (φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1)
    (u : UnitAddCircle) : UnitAddCircle :=
  let t := AddCircle.equivIco (1 : ℝ) 0 u
  ((φ ⟨t.1, Ico_subset_Icc_self (by simpa using t.2)⟩).1 : UnitAddCircle)

private lemma circleMapOfIccHomeo_coe (φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1)
    (hφ0 : φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hφ1 : φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    circleMapOfIccHomeo φ (t : UnitAddCircle) = ((φ ⟨t, ht⟩).1 : UnitAddCircle) := by
  dsimp [circleMapOfIccHomeo]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simp
    have h0 : (AddCircle.equivIco (1 : ℝ) 0 ((0 : ℝ) : UnitAddCircle)).1 = 0 :=
      AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by norm_num)
    have harg : (⟨(AddCircle.equivIco (1 : ℝ) 0 ((0 : ℝ) : UnitAddCircle)).1,
        Ico_subset_Icc_self (by simpa using (AddCircle.equivIco (1 : ℝ) 0 _).2)⟩ :
        Icc (0 : ℝ) 1) = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext h0
    rw [h10, harg, hφ0,
      show (⟨1, ht⟩ : Icc (0 : ℝ) 1) = ⟨1, right_mem_Icc.mpr zero_le_one⟩ from rfl, hφ1]
    exact h10.symm
  · have ht_ico : (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle)).1 = t :=
      AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) ⟨ht.1, by linarith⟩
    exact congrArg (fun z : Icc (0 : ℝ) 1 ↦ ((φ z).1 : UnitAddCircle)) (Subtype.ext ht_ico)

private noncomputable def homeoUnitAddCircleOfIccHomeo
    (φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1)
    (hφ0 : φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hφ1 : φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
    UnitAddCircle ≃ₜ UnitAddCircle := by
  have hs0 : φ.symm ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
    φ.symm_apply_eq.mpr hφ0.symm
  have hs1 : φ.symm ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
    φ.symm_apply_eq.mpr hφ1.symm
  let q : Icc (0 : ℝ) 1 → UnitAddCircle := fun t ↦ (t.1 : UnitAddCircle)
  have hqc : Continuous q := (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  have hqs : Function.Surjective q := fun u ↦ by
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) u
    exact ⟨⟨t, Ico_subset_Icc_self ht⟩, rfl⟩
  have hqq : Topology.IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  have hcont : ∀ (ψ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1),
      ψ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ →
      ψ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ →
      Continuous (circleMapOfIccHomeo ψ) := fun ψ h0 h1 ↦ by
    rw [hqq.continuous_iff,
      show circleMapOfIccHomeo ψ ∘ q = fun t : Icc (0 : ℝ) 1 ↦ ((ψ t).1 : UnitAddCircle) from
        funext fun t ↦ circleMapOfIccHomeo_coe ψ h0 h1 t.2]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp ψ.continuous)
  exact
    { toFun := circleMapOfIccHomeo φ
      invFun := circleMapOfIccHomeo φ.symm
      left_inv := fun u ↦ by
        obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) u
        rw [circleMapOfIccHomeo_coe φ hφ0 hφ1 (Ico_subset_Icc_self ht),
          circleMapOfIccHomeo_coe φ.symm hs0 hs1 (φ ⟨t, Ico_subset_Icc_self ht⟩).2]
        simp
      right_inv := fun u ↦ by
        obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) u
        rw [circleMapOfIccHomeo_coe φ.symm hs0 hs1 (Ico_subset_Icc_self ht),
          circleMapOfIccHomeo_coe φ hφ0 hφ1 (φ.symm ⟨t, Ico_subset_Icc_self ht⟩).2]
        simp
      continuous_toFun := hcont φ hφ0 hφ1
      continuous_invFun := hcont φ.symm hs0 hs1 }

private lemma homeoUnitAddCircleOfIccHomeo_symm_coe
    (φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1)
    (hφ0 : φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hφ1 : φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (homeoUnitAddCircleOfIccHomeo φ hφ0 hφ1).symm (s : UnitAddCircle) =
      ((φ.symm ⟨s, hs⟩).1 : UnitAddCircle) :=
  circleMapOfIccHomeo_coe φ.symm (φ.symm_apply_eq.mpr hφ0.symm) (φ.symm_apply_eq.mpr hφ1.symm) hs

/-! ### 3. Partition Ramps, Infinite-Series Time Change, and Graph Separation -/

private lemma bddAbove_separatedCardSet_local {X : Type*} [MetricSpace X]
    {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    BddAbove {n : ℕ | ∃ A : Finset X, (A : Set X) ⊆ S ∧
      IsStrictSeparated r (A : Set X) ∧ A.card = n} := by
  obtain ⟨U, hU_cov, hU_diam⟩ :=
    Metric.hasDiamCover_diamCoveringNumber_of_totallyBounded hS (half_pos hr)
  refine ⟨Metric.diamCoveringNumber (r / 2) S, ?_⟩
  rintro _ ⟨A, hAS, hAsep, rfl⟩
  choose φ hφ using fun a : A ↦ mem_iUnion.mp (hU_cov (hAS a.2))
  have hinj : Function.Injective φ := fun a b hab ↦ by
    by_contra hne
    have hlt := hAsep a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hne)
    have hle :=
      (Metric.dist_le_diam_of_mem (hU_diam (φ a)).1 (hφ a) (hab ▸ hφ b)).trans (hU_diam (φ a)).2
    linarith
  simpa using Fintype.card_le_of_injective φ hinj

private noncomputable def partitionRamp {m : ℕ} (x : Fin (m + 1) → Icc (0 : ℝ) 1)
    (t : ℝ) : ℝ :=
  (∑ i : Fin m,
    max 0 (min 1 ((t - (x i.castSucc).1) / ((x i.succ).1 - (x i.castSucc).1)))) / (m : ℝ)

private lemma continuous_partitionRamp {m : ℕ} (x : Fin (m + 1) → Icc (0 : ℝ) 1) :
    Continuous (partitionRamp x) := by
  unfold partitionRamp; fun_prop

private lemma partitionRamp_mono {m : ℕ} (x : Fin (m + 1) → Icc (0 : ℝ) 1)
    (hx : StrictMono x) : Monotone (partitionRamp x) := fun _ _ hst ↦ by
  unfold partitionRamp
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg m)
  exact max_le_max_left 0 (min_le_min_left 1 (div_le_div_of_nonneg_right
    (sub_le_sub_right hst _) (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hx Fin.castSucc_lt_succ))).le))

private lemma partitionRamp_mem_Icc {m : ℕ} (hm : 0 < m) (x : Fin (m + 1) → Icc (0 : ℝ) 1)
    (t : ℝ) : partitionRamp x t ∈ Icc (0 : ℝ) 1 := by
  unfold partitionRamp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) hm_pos.le,
    (div_le_one hm_pos).mpr ?_⟩
  refine (Finset.sum_le_sum fun _ _ ↦ max_le zero_le_one (min_le_left _ _)).trans_eq ?_
  simp

private lemma partitionRamp_step_ge {m : ℕ} (hm : 0 < m) (x : Fin (m + 1) → Icc (0 : ℝ) 1)
    (hx : StrictMono x) (i₀ : Fin m) :
    1 / (m : ℝ) ≤ partitionRamp x (x i₀.succ).1 - partitionRamp x (x i₀.castSucc).1 := by
  let term : Fin m → ℝ → ℝ := fun i t ↦
    max 0 (min 1 ((t - (x i.castSucc).1) / ((x i.succ).1 - (x i.castSucc).1)))
  have hle_step : (x i₀.castSucc).1 ≤ (x i₀.succ).1 :=
    Subtype.coe_le_coe.mpr (hx.monotone (Fin.castSucc_le_succ i₀))
  have hden : 0 < (x i₀.succ).1 - (x i₀.castSucc).1 :=
    sub_pos.mpr (Subtype.coe_lt_coe.mpr (hx Fin.castSucc_lt_succ))
  have hsingle := Finset.single_le_sum (f := fun i : Fin m ↦
    term i (x i₀.succ).1 - term i (x i₀.castSucc).1) (fun i _ ↦ sub_nonneg.mpr (max_le_max_left 0
      (min_le_min_left 1 (div_le_div_of_nonneg_right (sub_le_sub_right hle_step _)
        (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hx Fin.castSucc_lt_succ))).le))))
    (Finset.mem_univ i₀)
  have hi0 : term i₀ (x i₀.succ).1 - term i₀ (x i₀.castSucc).1 = 1 := by
    simp [term, div_self hden.ne']
  rw [hi0, Finset.sum_sub_distrib] at hsingle
  unfold partitionRamp; rw [← sub_div]
  exact div_le_div_of_nonneg_right hsingle (Nat.cast_pos.mpr hm).le

private lemma exists_homeo_of_partitionSeq {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (x : ∀ n, Fin (m n + 1) → Icc (0 : ℝ) 1) (hx : ∀ n, StrictMono (x n)) :
    ∃ φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1,
      StrictMono φ ∧
      φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∧
      φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∧
      ∀ (n : ℕ) (i : Fin (m n)),
        (1 / 2 : ℝ) ^ (n + 2) / (m n : ℝ) ≤ (φ (x n i.succ)).1 - (φ (x n i.castSucc)).1 := by
  let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 2)
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by positivity
  have hweq : w = fun n ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := funext fun n ↦ by dsimp [w]; ring
  have hw_sum : Summable w := hweq ▸ summable_geometric_two.mul_left (1 / 4)
  have hw_tsum : ∑' n, w n = 1 / 2 := by rw [hweq, tsum_mul_left, tsum_geometric_two]; norm_num
  let term : ℕ → ℝ → ℝ := fun n t ↦ w n * partitionRamp (x n) t
  have hterm_sum : ∀ t : ℝ, Summable (fun n ↦ term n t) := fun t ↦
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hw0 n) (partitionRamp_mem_Icc (hm n) (x n) t).1)
      (fun n ↦ mul_le_of_le_one_right (hw0 n) (partitionRamp_mem_Icc (hm n) (x n) t).2) hw_sum
  let φ_raw : ℝ → ℝ := fun t ↦ t / 2 + ∑' n, term n t
  have hφ_cont : Continuous φ_raw := by
    refine (continuous_id.div_const 2).add (continuous_tsum
      (fun n ↦ continuous_const.mul (continuous_partitionRamp (x n))) hw_sum fun n t ↦ ?_)
    dsimp [term]
    rw [abs_mul, abs_of_nonneg (hw0 n), abs_of_nonneg (partitionRamp_mem_Icc (hm n) (x n) t).1]
    exact mul_le_of_le_one_right (hw0 n) (partitionRamp_mem_Icc (hm n) (x n) t).2
  have hφ_strict : StrictMono φ_raw := fun s t hst ↦ by
    have htsum_le : ∑' n, term n s ≤ ∑' n, term n t := (hterm_sum s).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (partitionRamp_mono (x n) (hx n) hst.le) (hw0 n))
      (hterm_sum t)
    dsimp [φ_raw]; linarith
  have hramp0 : ∀ n, partitionRamp (x n) 0 = 0 := fun n ↦ by
    unfold partitionRamp
    have hterm : ∀ i : Fin (m n), max (0 : ℝ) (min 1
        ((0 - (x n i.castSucc).1) / ((x n i.succ).1 - (x n i.castSucc).1))) = 0 := fun i ↦
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (by linarith [(x n i.castSucc).2.1])
        (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hx n Fin.castSucc_lt_succ))).le))
    simp only [Finset.sum_eq_zero fun i _ ↦ hterm i, zero_div]
  have hramp1 : ∀ n, partitionRamp (x n) 1 = 1 := fun n ↦ by
    unfold partitionRamp
    have hterm : ∀ i : Fin (m n), max (0 : ℝ) (min 1
        ((1 - (x n i.castSucc).1) / ((x n i.succ).1 - (x n i.castSucc).1))) = 1 := fun i ↦ by
      have hden : 0 < (x n i.succ).1 - (x n i.castSucc).1 :=
        sub_pos.mpr (Subtype.coe_lt_coe.mpr (hx n Fin.castSucc_lt_succ))
      rw [min_eq_left ((one_le_div hden).mpr (sub_le_sub_right (x n i.succ).2.2 _)),
        max_eq_right zero_le_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (hm n).ne')
  have hφ0 : φ_raw 0 = 0 := by
    simp [φ_raw, show (fun n ↦ term n 0) = fun _ ↦ 0 from funext fun n ↦ by simp [term, hramp0 n]]
  have hφ1 : φ_raw 1 = 1 := by
    have ho : (fun n ↦ term n 1) = w := funext fun n ↦ by simp [term, hramp1 n]
    dsimp [φ_raw]; rw [ho, hw_tsum]; norm_num
  let φ₀ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t ↦ ⟨φ_raw t.1,
    le_trans (le_of_eq hφ0.symm) (hφ_strict.monotone t.2.1),
    le_trans (hφ_strict.monotone t.2.2) (le_of_eq hφ1)⟩
  have hφ₀_cont : Continuous φ₀ := (hφ_cont.comp continuous_subtype_val).subtype_mk _
  have hφ₀_inj : Function.Injective φ₀ :=
    fun _ _ hst ↦ Subtype.ext (hφ_strict.injective (congrArg Subtype.val hst))
  have hφ₀_surj : Function.Surjective φ₀ := fun y ↦ by
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn
      (by rw [hφ0, hφ1]; exact y.2)
    exact ⟨⟨t, ht⟩, Subtype.ext hft⟩
  let φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 :=
    hφ₀_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ₀ ⟨hφ₀_inj, hφ₀_surj⟩)
  refine ⟨φ, fun _ _ hst ↦ Subtype.coe_lt_coe.mp (hφ_strict hst),
    Subtype.ext hφ0, Subtype.ext hφ1, fun n i ↦ ?_⟩
  let u := (x n i.castSucc).1; let v := (x n i.succ).1
  have huv : u ≤ v := Subtype.coe_le_coe.mpr ((hx n).monotone (Fin.castSucc_le_succ i))
  have hstep_n : w n / (m n : ℝ) ≤ term n v - term n u := by
    dsimp [term]; rw [← mul_sub, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (partitionRamp_step_ge (hm n) (x n) (hx n) i) (hw0 n)
  have hsum_le : w n / (m n : ℝ) ≤ (∑' k, term k v) - ∑' k, term k u :=
    hstep_n.trans ((((hterm_sum v).sub (hterm_sum u)).le_tsum n fun k _ ↦ sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (partitionRamp_mono (x k) (hx k) huv) (hw0 k))).trans_eq
      ((hterm_sum v).tsum_sub (hterm_sum u)))
  change (1 / 2 : ℝ) ^ (n + 2) / (m n : ℝ) ≤ φ_raw v - φ_raw u
  dsimp [φ_raw, u, v, w] at hsum_le ⊢; linarith

private noncomputable def unitClamp (s : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma unitClamp_coe {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : unitClamp s = ⟨s, hs⟩ := by
  ext; dsimp [unitClamp]; rw [min_eq_right hs.2, max_eq_right hs.1]

private lemma upperBoxDim_circleGraph_timeChange_eq_intervalGraph (f : C(UnitAddCircle, ℝ))
    (φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1)
    (hφ0 : φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hφ1 : φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
    let a₀ := circleMinPoint f
    let Φ₀ := homeoUnitAddCircleOfIccHomeo φ hφ0 hφ1
    let τ : UnitAddCircle ≃ₜ UnitAddCircle :=
      (Homeomorph.addLeft (-a₀)).trans (Φ₀.symm.trans (Homeomorph.addLeft a₀))
    Metric.upperBoxDim (circleGraph (f.comp ⟨τ, τ.continuous⟩)) =
      Metric.upperBoxDim (intervalGraph (fun s ↦ circleExcursion f (φ.symm (unitClamp s)).1)) := by
  intro a₀ Φ₀ τ
  let f' : C(UnitAddCircle, ℝ) := f.comp ⟨τ, τ.continuous⟩
  let f_shift : C(UnitAddCircle, ℝ) :=
    ⟨fun v ↦ f' (a₀ + v) - f a₀,
      (f'.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩
  let T : UnitAddCircle × ℝ → UnitAddCircle × ℝ := fun p ↦ (p.1 - a₀, p.2 - f a₀)
  have hT_isom : Isometry T := Isometry.of_dist_eq fun p q ↦ by
    change max (dist (p.1 - a₀) (q.1 - a₀)) (dist (p.2 - f a₀) (q.2 - f a₀)) =
      max (dist p.1 q.1) (dist p.2 q.2)
    rw [dist_sub_right, dist_sub_right]
  have hT_img : T '' circleGraph f' = circleGraph f_shift := by
    ext ⟨v, z⟩; simp only [mem_image, mem_circleGraph, T, f_shift, ContinuousMap.coe_mk]
    constructor
    · rintro ⟨⟨u, y⟩, hy, hT⟩
      rcases Prod.ext_iff.mp hT with ⟨h1, h2⟩; dsimp at hy h1 h2
      rw [← h2, hy, ← h1, add_sub_cancel]
    · intro hz; exact ⟨(a₀ + v, f' (a₀ + v)), rfl, Prod.ext (add_sub_cancel_left a₀ v) hz.symm⟩
  have hdim_shift :
      Metric.upperBoxDim (circleGraph f') = Metric.upperBoxDim (circleGraph f_shift) := by
    rw [← hT_img]; exact hT_isom.biLipschitzWith.biLipschitzOnWith.upperBoxDim_image.symm
  rw [hdim_shift, upperBoxDim_circleGraph_eq]
  congr 1; ext ⟨s, y⟩; simp only [mem_intervalGraph]
  refine and_congr_right fun hs ↦ ?_
  have hτ_val : τ (a₀ + (s : UnitAddCircle)) = a₀ + ((φ.symm ⟨s, hs⟩).1 : UnitAddCircle) := by
    simp only [τ, Homeomorph.trans_apply, Homeomorph.coe_addLeft]
    rw [neg_add_cancel_left, homeoUnitAddCircleOfIccHomeo_symm_coe φ hφ0 hφ1 hs]
  dsimp [f_shift, f']; rw [hτ_val, unitClamp_coe hs, circleExcursion_def]

private lemma separatedCardNumber_intervalGraph_ge {g : ℝ → ℝ} (hg : Continuous g)
    {r : ℝ} (hr : 0 < r) {m n : ℕ} (hm2 : 2 ≤ m)
    {x : Fin (m + 1) → Icc (0 : ℝ) 1} (hx_mono : StrictMono x)
    (hx_step : ∀ i : Fin m, |g (x i.succ).1 - g (x i.castSucc).1| = r)
    (φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1) (hφ_mono : Monotone φ)
    (hgap : ∀ i : Fin m,
      (1 / 2 : ℝ) ^ (n + 2) / (m : ℝ) ≤ (φ (x i.succ)).1 - (φ (x i.castSucc)).1) :
    let ρ : ℝ := (1 / 2 : ℝ) ^ (n + 3) / (m : ℝ)
    let h : ℝ → ℝ := fun s ↦ g (φ.symm (unitClamp s)).1
    r * (m : ℝ) ^ 2 ≤ (separatedCardNumber ρ (intervalGraph h) : ℝ) := by
  intro ρ h
  have hm_pos : (0 : ℝ) < m := by positivity
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have h2ρ : 2 * ρ = (1 / 2 : ℝ) ^ (n + 2) / (m : ℝ) := by dsimp [ρ]; ring
  have hh_cont : Continuous h := hg.comp (continuous_subtype_val.comp
    (φ.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)))
  have hh_val : ∀ j : Fin (m + 1), h (φ (x j)).1 = g (x j).1 := fun j ↦ by
    dsimp [h]; rw [unitClamp_coe (φ (x j)).2, φ.symm_apply_apply]
  let idx0 (k : Fin (m / 2)) : Fin (m + 1) := ⟨2 * k.1, by omega⟩
  let idx1 (k : Fin (m / 2)) : Fin (m + 1) := ⟨2 * k.1 + 1, by omega⟩
  let sgn (k : Fin (m / 2)) : ℝ := if g (x (idx0 k)).1 ≤ g (x (idx1 k)).1 then 1 else -1
  let L : ℕ := ⌊r / (2 * ρ)⌋₊
  have hex_pt : ∀ (k : Fin (m / 2)) (l : Fin (L + 1)),
      ∃ t ∈ Icc (φ (x (idx0 k))).1 (φ (x (idx1 k))).1,
        h t = g (x (idx0 k)).1 + sgn k * ((l.1 : ℝ) * (2 * ρ)) := fun k l ↦ by
    let i₀ : Fin m := ⟨2 * k.1, by omega⟩
    have hi0 : i₀.castSucc = idx0 k := Fin.ext rfl
    have hi1 : i₀.succ = idx1 k := Fin.ext rfl
    have hgap_k := hgap i₀; rw [hi0, hi1] at hgap_k
    have hstep := hx_step i₀; rw [hi0, hi1] at hstep
    let s₀ : ℝ := (φ (x (idx0 k))).1; let s₁ : ℝ := (φ (x (idx1 k))).1
    have hs₀₁ : s₀ ≤ s₁ := by
      have : 0 ≤ (1 / 2 : ℝ) ^ (n + 2) / (m : ℝ) := by positivity
      linarith
    have hl_le : (l.1 : ℝ) * (2 * ρ) ≤ r := by
      have hl1 : (l.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.le_of_lt_succ l.2
      exact (mul_le_mul_of_nonneg_right (hl1.trans (Nat.floor_le (by positivity)))
        (by linarith)).trans_eq (div_mul_cancel₀ r (by linarith))
    have h2ρ_pos : 0 ≤ 2 * ρ := by linarith
    have hl2ρ_nonneg : 0 ≤ (l.1 : ℝ) * (2 * ρ) := mul_nonneg (Nat.cast_nonneg _) h2ρ_pos
    rcases le_total (g (x (idx0 k)).1) (g (x (idx1 k)).1) with hle | hge
    · have hdiff : g (x (idx1 k)).1 - g (x (idx0 k)).1 = r := by
        rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hstep
      have hmem : g (x (idx0 k)).1 + (l.1 : ℝ) * (2 * ρ) ∈ Icc (h s₀) (h s₁) := by
        rw [hh_val (idx0 k), hh_val (idx1 k)]; constructor <;> linarith
      obtain ⟨t, ht_mem, hht⟩ := intermediate_value_Icc hs₀₁ hh_cont.continuousOn hmem
      exact ⟨t, ht_mem, by simp [sgn, hle, hht]⟩
    · have hdiff : g (x (idx0 k)).1 - g (x (idx1 k)).1 = r := by
        rwa [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub] at hstep
      have hnot : ¬ g (x (idx0 k)).1 ≤ g (x (idx1 k)).1 :=
        not_le.mpr (lt_of_le_of_ne hge fun heq ↦ by linarith)
      have hmem : g (x (idx0 k)).1 - (l.1 : ℝ) * (2 * ρ) ∈ Icc (h s₁) (h s₀) := by
        rw [hh_val (idx0 k), hh_val (idx1 k)]; constructor <;> linarith
      obtain ⟨t, ht_mem, hht⟩ := intermediate_value_Icc' hs₀₁ hh_cont.continuousOn hmem
      exact ⟨t, ht_mem, by simp [sgn, hnot]; linarith⟩
  choose pt hpt_mem hpt_val using hex_pt
  let P : Fin (m / 2) × Fin (L + 1) → ℝ × ℝ := fun p ↦ (pt p.1 p.2, h (pt p.1 p.2))
  have hρ_lt_2ρ : ρ < 2 * ρ := by linarith
  have hP_dist : ∀ p q : Fin (m / 2) × Fin (L + 1), p ≠ q → ρ < dist (P p) (P q) := by
    intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ hpq
    rw [show dist (P (k₁, l₁)) (P (k₂, l₂)) =
      max (dist (pt k₁ l₁) (pt k₂ l₂)) (dist (h (pt k₁ l₁)) (h (pt k₂ l₂))) from rfl]
    by_cases hk : k₁ = k₂
    · subst hk
      have hl_ne : l₁.1 ≠ l₂.1 := Fin.val_ne_of_ne fun h ↦ hpq (by rw [h])
      have hdiff_l : (1 : ℝ) ≤ |(l₁.1 : ℝ) - (l₂.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hl_ne with h12 | h21
        · have : (l₁.1 : ℝ) + 1 ≤ l₂.1 := by exact_mod_cast Nat.succ_le_of_lt h12
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : (l₂.1 : ℝ) + 1 ≤ l₁.1 := by exact_mod_cast Nat.succ_le_of_lt h21
          rw [abs_of_nonneg (by linarith)]; linarith
      have hy_diff : 2 * ρ ≤ dist (h (pt k₁ l₁)) (h (pt k₁ l₂)) := by
        rw [Real.dist_eq, hpt_val k₁ l₁, hpt_val k₁ l₂]
        have hfac : (g (x (idx0 k₁)).1 + sgn k₁ * ((l₁.1 : ℝ) * (2 * ρ))) -
            (g (x (idx0 k₁)).1 + sgn k₁ * ((l₂.1 : ℝ) * (2 * ρ))) =
            sgn k₁ * (((l₁.1 : ℝ) - l₂.1) * (2 * ρ)) := by ring
        have hsgn : |sgn k₁| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        rw [hfac, abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * ρ)]
        nlinarith
      exact hρ_lt_2ρ.trans_le (hy_diff.trans (le_max_right _ _))
    · wlog hk_lt : k₁.1 < k₂.1 generalizing k₁ l₁ k₂ l₂
      · rw [max_comm (dist (pt k₁ l₁) (pt k₂ l₂)), dist_comm (pt k₁ l₁),
          dist_comm (h (pt k₁ l₁)), max_comm]
        exact this k₂ l₂ k₁ l₁ (fun h ↦ hpq h.symm) (Ne.symm hk)
          (by have := Fin.val_ne_of_ne hk; omega)
      let j_mid : Fin m := ⟨2 * k₁.1 + 1, by omega⟩
      have hmono_phi : (φ (x j_mid.succ)).1 ≤ (φ (x (idx0 k₂))).1 :=
        Subtype.coe_le_coe.mpr (hφ_mono (hx_mono.monotone (Fin.mk_le_mk.mpr (by omega))))
      have hx_diff : 2 * ρ ≤ dist (pt k₁ l₁) (pt k₂ l₂) := by
        have h1 := (hpt_mem k₁ l₁).2
        rw [show idx1 k₁ = j_mid.castSucc from Fin.ext rfl] at h1
        have h2 := hmono_phi.trans (hpt_mem k₂ l₂).1
        have hgap_mid : 2 * ρ ≤ (φ (x j_mid.succ)).1 - (φ (x j_mid.castSucc)).1 :=
          h2ρ ▸ hgap j_mid
        rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]; linarith
      exact hρ_lt_2ρ.trans_le (hx_diff.trans (le_max_left _ _))
  have hP_inj : Function.Injective P := fun p q hpq ↦ by
    by_contra hne
    have hlt := hP_dist p q hne; rw [hpq, dist_self] at hlt; exact hlt.not_ge hρ_pos.le
  have hcard_le : (m / 2) * (L + 1) ≤ separatedCardNumber ρ (intervalGraph h) := by
    rw [separatedCardNumber_def]
    refine le_csSup
      (bddAbove_separatedCardSet_local (intervalGraph_totallyBounded hh_cont.continuousOn) hρ_pos)
      ⟨Finset.univ.image P, ?_, ?_, ?_⟩
    · rintro _ hmem; rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨p, _, rfl⟩
      exact mem_intervalGraph.mpr ⟨⟨(φ (x (idx0 p.1))).2.1.trans (hpt_mem p.1 p.2).1,
        (hpt_mem p.1 p.2).2.trans (φ (x (idx1 p.1))).2.2⟩, rfl⟩
    · rintro _ hxA _ hyA hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hxA) with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hyA) with ⟨q, _, rfl⟩
      exact hP_dist p q fun hpq ↦ hxy (congrArg P hpq)
    · rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
  have hm3 : (m : ℝ) / 3 ≤ ((m / 2 : ℕ) : ℝ) := by
    have : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * (m / 2))
    linarith
  have hL_gt : r * (m : ℝ) * (2 : ℝ) ^ (n + 2) ≤ ((L + 1 : ℕ) : ℝ) := by
    have hdiv_eq : r / (2 * ρ) = r * (m : ℝ) * (2 : ℝ) ^ (n + 2) := by
      rw [h2ρ, one_div, inv_pow, div_div_eq_mul_div, mul_comm r (m : ℝ), div_eq_mul_inv, inv_inv]
    rw [← hdiv_eq]
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (r / (2 * ρ))).le
  have hpow_ge : (3 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h4; linarith
  calc r * (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (n + 2) / 3) * (r * (m : ℝ) ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
    _ = ((m : ℝ) / 3) * (r * (m : ℝ) * (2 : ℝ) ^ (n + 2)) := by ring
    _ ≤ ((m / 2 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) :=
        mul_le_mul hm3 hL_gt (by positivity) (by positivity)
    _ ≤ (separatedCardNumber ρ (intervalGraph h) : ℝ) := by exact_mod_cast hcard_le

/-! ### 4. Theorem 5.3: Maximizing Time Change & Variational Principle -/

/-- **Theorem 5.3**: for every non-constant continuous circle map
$f \in C(\mathbb{S}^1)$, there exists $\overline{\tau} \in \mathrm{Homeo}(\mathbb{S}^1)$ such that
$$\overline{\dim}_{\mathrm{B}} \Gamma(f \circ \overline{\tau}) =
  2 - \frac{1}{\overline{\dim}_{\mathrm{B}} \mathcal{T}(f)} =
  2 - \frac{1}{\max(1, I(f))}.$$ -/
theorem exists_timeChange_upperBoxDim_circleGraph_eq {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    ∃ τ : UnitAddCircle ≃ₜ UnitAddCircle,
      Metric.upperBoxDim (circleGraph (f.comp ⟨τ, τ.continuous⟩)) =
        2 - (Metric.upperBoxDim (univ : Set (CircleTree f)))⁻¹ ∧
      Metric.upperBoxDim (circleGraph (f.comp ⟨τ, τ.continuous⟩)) =
        2 - (max 1 (variationIndex f))⁻¹ := by
  let D : ℝ≥0∞ := Metric.upperBoxDim (univ : Set (CircleTree f))
  have hD_pic : D = max 1 (variationIndex f) := picard_upperBoxDim_eq_max_one_variationIndex hf
  have h1D : 1 ≤ D := one_le_upperBoxDim_circleTree_univ hf
  by_cases hD1 : D = 1
  · refine ⟨Homeomorph.refl UnitAddCircle, ?_⟩
    have hcomp :
        f.comp ⟨Homeomorph.refl UnitAddCircle, (Homeomorph.refl UnitAddCircle).continuous⟩ = f :=
      ContinuousMap.ext fun _ ↦ rfl
    have h21 : (2 : ℝ≥0∞) - (1 : ℝ≥0∞)⁻¹ = 1 := by
      simp [show (2 : ENNReal) = 1 + 1 from one_add_one_eq_two.symm]
    have hle := upperBoxDim_circleGraph_timeChange_le hf (Homeomorph.refl UnitAddCircle)
    rw [hcomp] at hle ⊢
    change Metric.upperBoxDim (circleGraph f) ≤ 2 - D⁻¹ at hle
    have heq : Metric.upperBoxDim (circleGraph f) = 1 :=
      le_antisymm (hle.trans_eq (by rw [hD1, h21])) (one_le_upperBoxDim_circleGraph f)
    refine ⟨by change Metric.upperBoxDim (circleGraph f) = 2 - D⁻¹; rw [hD1, h21]; exact heq,
      by rw [← hD_pic, hD1, h21]; exact heq⟩
  · have hD_gt1 : 1 < D := lt_of_le_of_ne h1D (Ne.symm hD1)
    have hD_idx : D = upperVariationIndex f := by
      have hvar_not_le : ¬ variationIndex f ≤ 1 := fun hle ↦ hD1 (by rw [hD_pic, max_eq_left hle])
      rw [hD_pic, max_eq_right (le_of_not_ge hvar_not_le), upperVariationIndex_eq_variationIndex]
    let p : ℕ → ℝ := fun n ↦
      if D = ⊤ then (n : ℝ) + 2 else D.toReal - (D.toReal - 1) / ((n : ℝ) + 2)
    have hp_gt1 : ∀ n, 1 < p n := fun n ↦ by
      dsimp [p]; split_ifs with htop
      · linarith
      · have h1 : 1 < D.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hD_gt1
        linarith [div_lt_self (sub_pos.mpr h1) (by linarith : (1 : ℝ) < (n : ℝ) + 2)]
    have hp_lt_idx : ∀ n, ENNReal.ofReal (p n) < upperVariationIndex f := fun n ↦ by
      rw [← hD_idx]; dsimp [p]; split_ifs with htop
      · rw [htop]; exact ENNReal.ofReal_lt_top
      · have h1 : 1 < D.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hD_gt1
        conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by linarith [div_pos (sub_pos.mpr h1) (by positivity : (0 : ℝ) < (n : ℝ) + 2)])
    have htop_content : ∀ n, upperVariationContent (p n) f = ⊤ := fun n ↦ by
      have hp0 : 0 ≤ p n := by linarith [hp_gt1 n]
      have h1p : 1 ≤ ENNReal.ofReal (p n) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hp_gt1 n).le
      simpa [ENNReal.toReal_ofReal hp0] using
        upperVariationContent_eq_top_of_lt_index h1p (hp_lt_idx n)
    have hex_r : ∀ n : ℕ, ∃ r : ℝ,
        (1 : ℝ≥0∞) < ENNReal.ofReal (discretisedPVariation (p n) r f) ∧
          r ∈ Ioo (0 : ℝ) (((2 : ℝ) ^ ((n + 4) ^ 2))⁻¹) := fun n ↦ by
      have hfreq : ∃ᶠ r in 𝓝[>] 0,
          (1 : ℝ≥0∞) < ENNReal.ofReal (discretisedPVariation (p n) r f) := by
        refine frequently_lt_of_lt_limsup (by isBoundedDefault) ?_
        rw [← upperVariationContent_def, htop_content n]; exact ENNReal.one_lt_top
      exact (hfreq.and_eventually (Ioo_mem_nhdsGT (by positivity))).exists
    choose r hr_var hr_Ioo using hex_r
    let g := circleExcursion f
    have hg_cont : Continuous g := continuous_circleExcursion f
    let m : ℕ → ℕ := fun n ↦ discretisedStepCount (r n) g
    have hr_pos : ∀ n, 0 < r n := fun n ↦ (hr_Ioo n).1
    have hr_lt_bound : ∀ n, r n < ((2 : ℝ) ^ ((n + 4) ^ 2))⁻¹ := fun n ↦ (hr_Ioo n).2
    have hr_lt1 : ∀ n, r n < 1 := fun n ↦
      (hr_lt_bound n).trans (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by positivity)))
    have hvar_gt1 : ∀ n, 1 < (m n : ℝ) * (r n) ^ (p n) := fun n ↦ by
      have h1 := hr_var n; rw [← ENNReal.ofReal_one] at h1
      simpa [discretisedPVariation_def, discretisedPVariationOn_def, m, g] using
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp h1
    have hm_gt_pow : ∀ n, (2 : ℝ) ^ ((n + 4) ^ 2) < (m n : ℝ) := fun n ↦ by
      have hrpow_lt : (r n) ^ (p n) < r n := by
        simpa using Real.rpow_lt_rpow_of_exponent_gt (hr_pos n) (hr_lt1 n) (hp_gt1 n)
      have hm_pos : 0 < (m n : ℝ) := by
        by_contra hle
        have h0 : (m n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
        have := hvar_gt1 n; rw [h0, zero_mul] at this; linarith
      have hinv_lt : (r n)⁻¹ < (m n : ℝ) := by
        rw [inv_lt_iff_one_lt_mul₀ (hr_pos n)]
        exact (hvar_gt1 n).trans (mul_lt_mul_of_pos_left hrpow_lt hm_pos)
      exact (lt_inv_of_lt_inv₀ (hr_pos n) (hr_lt_bound n)).trans hinv_lt
    have hm2 : ∀ n, 2 ≤ m n := fun n ↦ by
      exact_mod_cast ((le_self_pow₀ one_le_two (by positivity)).trans_lt (hm_gt_pow n)).le
    have hm_pos_nat : ∀ n, 0 < m n := fun n ↦ by have := hm2 n; omega
    have hex_part : ∀ n, ∃ x : Fin (m n + 1) → Icc (0 : ℝ) 1,
        StrictMono x ∧ ∀ i : Fin (m n), |g (x i.succ).1 - g (x i.castSucc).1| = r n := fun n ↦ by
      simpa only [hasDiscretisedStepPartition_iff] using
        exists_hasDiscretisedStepPartition_of_continuousOn (hr_pos n) hg_cont.continuousOn
    choose x hx_mono hx_step using hex_part
    obtain ⟨φ, hφ_mono, hφ0, hφ1, hgap⟩ := exists_homeo_of_partitionSeq hm_pos_nat x hx_mono
    let a₀ := circleMinPoint f
    let Φ₀ := homeoUnitAddCircleOfIccHomeo φ hφ0 hφ1
    let τ : UnitAddCircle ≃ₜ UnitAddCircle :=
      (Homeomorph.addLeft (-a₀)).trans (Φ₀.symm.trans (Homeomorph.addLeft a₀))
    let h : ℝ → ℝ := fun s ↦ g (φ.symm (unitClamp s)).1
    have hh_cont : Continuous h := hg_cont.comp (continuous_subtype_val.comp
      (φ.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)))
    have hdim_eq : Metric.upperBoxDim (circleGraph (f.comp ⟨τ, τ.continuous⟩)) =
        Metric.upperBoxDim (intervalGraph h) :=
      upperBoxDim_circleGraph_timeChange_eq_intervalGraph f φ hφ0 hφ1
    let ρ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 3) / (m n : ℝ)
    have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ by have := hm_pos_nat n; dsimp [ρ]; positivity
    have hρ_lt1 : ∀ n, ρ n < 1 := fun n ↦
      (div_le_self (by positivity) (by exact_mod_cast (by have := hm2 n; omega : 1 ≤ m n))).trans_lt
        (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    have hρ_lim : Tendsto ρ atTop (𝓝 0) := by
      have hpow_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 3)) atTop (𝓝 0) := by
        rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 3)) = fun n ↦ (1 / 2 : ℝ) ^ n * (1 / 8 : ℝ) from
          funext fun n ↦ by ring]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 8 : ℝ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
        (fun n ↦ (hρ_pos n).le) (fun n ↦ div_le_self (by positivity)
          (by exact_mod_cast (by have := hm2 n; omega : 1 ≤ m n)))
    have hρ_within : Tendsto ρ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hρ_lim, Eventually.of_forall hρ_pos⟩
    let q : ℕ → ℝ := fun n ↦ (2 - (p n)⁻¹) / (1 + 1 / ((n : ℝ) + 4))
    let F : ℝ → ℝ≥0∞ := fun t ↦
      ENNReal.ofReal (Real.log (separatedCardNumber t (intervalGraph h) : ℝ) / (-Real.log t))
    have hq_le : ∀ n : ℕ, ENNReal.ofReal (q n) ≤ F (ρ n) := fun n ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hm_real_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr (hm_pos_nat n)
      have hm_gt1 : (1 : ℝ) < m n := by exact_mod_cast (by have := hm2 n; omega : 1 < m n)
      have hlog_m_pos : 0 < Real.log (m n : ℝ) := Real.log_pos hm_gt1
      have hp_pos : 0 < p n := by linarith [hp_gt1 n]
      have hpow_lt_r : (m n : ℝ) ^ (-1 / p n) < r n := by
        have hinv_lt : (m n : ℝ)⁻¹ < (r n) ^ (p n) := by
          rw [inv_lt_iff_one_lt_mul₀ hm_real_pos, mul_comm]; exact hvar_gt1 n
        have hrpow :=
          Real.rpow_lt_rpow (inv_nonneg.mpr hm_real_pos.le) hinv_lt (one_div_pos.mpr hp_pos)
        rwa [Real.inv_rpow hm_real_pos.le, ← Real.rpow_neg hm_real_pos.le,
          ← Real.rpow_mul (hr_pos n).le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          ← neg_div] at hrpow
      have hsep_ge :
          (m n : ℝ) ^ (2 - 1 / p n) < (separatedCardNumber (ρ n) (intervalGraph h) : ℝ) := by
        have hcard := separatedCardNumber_intervalGraph_ge hg_cont (hr_pos n) (hm2 n) (hx_mono n)
          (hx_step n) φ hφ_mono.monotone (hgap n)
        rw [show (2 : ℝ) - 1 / p n = 2 + (-1 / p n) by ring, Real.rpow_add hm_real_pos,
          Real.rpow_two, mul_comm]
        exact (mul_lt_mul_of_pos_right hpow_lt_r (sq_pos_of_pos hm_real_pos)).trans_le hcard
      have hnum_ge : (2 - (p n)⁻¹) * Real.log (m n : ℝ) ≤
          Real.log (separatedCardNumber (ρ n) (intervalGraph h) : ℝ) := by
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hm_real_pos _) hsep_ge.le
        rwa [Real.log_rpow hm_real_pos, one_div] at hlog
      have hden_pos : 0 < -Real.log (ρ n) := neg_pos.mpr (Real.log_neg (hρ_pos n) (hρ_lt1 n))
      have hden_le : -Real.log (ρ n) ≤ (1 + 1 / ((n : ℝ) + 4)) * Real.log (m n : ℝ) := by
        have hnlog : -Real.log (ρ n) = Real.log (m n : ℝ) + ((n + 3 : ℕ) : ℝ) * Real.log 2 := by
          have hρ_inv : (ρ n)⁻¹ = (m n : ℝ) * (2 : ℝ) ^ (n + 3) := by
            dsimp [ρ]; rw [inv_div, one_div, inv_pow, div_inv_eq_mul]
          rw [← Real.log_inv, hρ_inv, Real.log_mul hm_real_pos.ne' (pow_pos zero_lt_two _).ne',
            Real.log_pow]
        have hlog_pow : (((n + 4 : ℕ) ^ 2 : ℕ) : ℝ) * Real.log 2 < Real.log (m n : ℝ) := by
          simpa [Real.log_pow] using Real.log_lt_log (pow_pos zero_lt_two _) (hm_gt_pow n)
        have h34 : ((n + 3 : ℕ) : ℝ) * ((n : ℝ) + 4) ≤ (((n + 4 : ℕ) ^ 2 : ℕ) : ℝ) := by
          push_cast; nlinarith
        have hn3_le :
            ((n + 3 : ℕ) : ℝ) * Real.log 2 ≤ (1 / ((n : ℝ) + 4)) * Real.log (m n : ℝ) := by
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 4),
            mul_right_comm]
          exact (mul_le_mul_of_nonneg_right h34 (Real.log_pos one_lt_two).le).trans hlog_pow.le
        linarith
      have h2p_pos : 0 ≤ 2 - (p n)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ (hp_gt1 n)]
      have hq_eq : q n = ((2 - (p n)⁻¹) * Real.log (m n : ℝ)) /
          ((1 + 1 / ((n : ℝ) + 4)) * Real.log (m n : ℝ)) := by
        dsimp [q]; field_simp [hlog_m_pos.ne']
      exact hq_eq ▸ div_le_div₀
        ((mul_nonneg h2p_pos hlog_m_pos.le).trans hnum_ge) hnum_ge hden_pos hden_le
    have hq_lim : Tendsto (fun n ↦ ENNReal.ofReal (q n)) atTop (𝓝 (2 - D⁻¹)) := by
      have h0_den : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hden_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 4)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0_den
      by_cases htop : D = ⊤
      · have hp_lim : Tendsto p atTop atTop := by
          rw [show p = fun n : ℕ ↦ (n : ℝ) + 2 from
            funext fun n ↦ ite_eq_left_iff.mpr fun h ↦ absurd htop h]
          exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have hq_real : Tendsto q atTop (𝓝 2) := by
          simpa [q, Pi.div_def] using
            (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hp_lim)).div hden_lim one_ne_zero
        rw [show 2 - D⁻¹ = ENNReal.ofReal 2 by rw [htop, ENNReal.inv_top, tsub_zero]; norm_num]
        exact (ENNReal.continuous_ofReal.tendsto 2).comp hq_real
      · have h0_p : Tendsto (fun n : ℕ ↦ (D.toReal - 1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hp_real_lim : Tendsto p atTop (𝓝 D.toReal) := by
          rw [show p = fun n : ℕ ↦ D.toReal - (D.toReal - 1) / ((n : ℝ) + 2) from
            funext fun n ↦ ite_eq_right_iff.mpr fun h ↦ absurd h htop]
          simpa using (tendsto_const_nhds (x := D.toReal)).sub h0_p
        have hD_pos : 0 < D.toReal := by
          have h1D' := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hD_gt1
          simpa using zero_lt_one.trans h1D'
        have hq_real : Tendsto q atTop (𝓝 (2 - (D.toReal)⁻¹)) := by
          simpa [q, Pi.div_def] using
            (tendsto_const_nhds.sub (hp_real_lim.inv₀ hD_pos.ne')).div hden_lim one_ne_zero
        have htarget : 2 - D⁻¹ = ENNReal.ofReal (2 - (D.toReal)⁻¹) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal htop]
          rw [← ENNReal.ofReal_inv_of_pos hD_pos, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_sub 2 (inv_nonneg.mpr hD_pos.le)]
        rw [htarget]
        exact (ENNReal.continuous_ofReal.tendsto _).comp hq_real
    have hge : 2 - D⁻¹ ≤ Metric.upperBoxDim (circleGraph (f.comp ⟨τ, τ.continuous⟩)) := by
      rw [hdim_eq, upperBoxDim_eq_limsup_separatedCardNumber
        (intervalGraph_totallyBounded hh_cont.continuousOn)]
      refine le_of_forall_lt fun b hb ↦ ?_
      obtain ⟨c, hbc, hc⟩ := exists_between hb
      have hfreq : ∃ᶠ r in 𝓝[>] 0, c < F r := hρ_within.frequently (p := fun r ↦ c < F r)
        (((hq_lim.eventually (lt_mem_nhds hc)).mono fun n hn ↦ hn.trans_le (hq_le n)).frequently)
      exact hbc.trans_le (le_limsup_of_frequently_le' (hfreq.mono fun _ hx ↦ hx.le))
    have heq_main : Metric.upperBoxDim (circleGraph (f.comp ⟨τ, τ.continuous⟩)) = 2 - D⁻¹ :=
      le_antisymm (upperBoxDim_circleGraph_timeChange_le hf τ) hge
    exact ⟨τ, heq_main, heq_main.trans (by rw [← hD_pic])⟩

/-- **Theorem 5.3** (`\label{thm:shmerkin}`, variational principle): for every non-constant
continuous circle map $f \in C(\mathbb{S}^1)$,
$$\overline{\dim}_{\mathrm{B}} \mathcal{T}(f) =
  \sup_{\tau \in \mathrm{Homeo}(\mathbb{S}^1)}
    \frac{1}{2 - \overline{\dim}_{\mathrm{B}} \Gamma(f \circ \tau)}.$$ -/
theorem upperBoxDim_circleTree_eq_iSup_timeChange {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    Metric.upperBoxDim (univ : Set (CircleTree f)) =
      ⨆ τ : UnitAddCircle ≃ₜ UnitAddCircle,
        (2 - Metric.upperBoxDim (circleGraph (f.comp ⟨τ, τ.continuous⟩)))⁻¹ := by
  let D := Metric.upperBoxDim (univ : Set (CircleTree f))
  have h1D : 1 ≤ D := one_le_upperBoxDim_circleTree_univ hf
  have hcancel : (2 : ℝ≥0∞) - (2 - D⁻¹) = D⁻¹ :=
    ENNReal.sub_sub_cancel (by norm_num) ((ENNReal.inv_le_one.mpr h1D).trans (by norm_num))
  refine le_antisymm ?_ (iSup_le fun τ ↦ ?_)
  · obtain ⟨τ₀, hτ₀, _⟩ := exists_timeChange_upperBoxDim_circleGraph_eq hf
    refine le_iSup_of_le τ₀ ?_; rw [hτ₀, hcancel, inv_inv]
  · have hsub : D⁻¹ ≤ 2 - Metric.upperBoxDim (circleGraph (f.comp ⟨τ, τ.continuous⟩)) :=
      hcancel.symm.trans_le (tsub_le_tsub_left (upperBoxDim_circleGraph_timeChange_le hf τ) 2)
    simpa only [inv_inv] using ENNReal.inv_le_inv' hsub

/-! ### 5. Corollary 5.4: Modified Upper Box Dimension Bound -/

private lemma exists_isometry_Icc_circleTree {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    ∃ M : ℝ, 0 < M ∧ ∃ γ : Icc (0 : ℝ) M → CircleTree f, Isometry γ := by
  let g := circleExcursion f; have hg := isExcursion_circleExcursion f
  obtain ⟨s₀, hs₀, t₀, ht₀, hst⟩ := (nontrivial_circleExcursion_iff f).mp hf
  obtain ⟨t₁, ht₁, hgt₁⟩ : ∃ t₁ ∈ Icc (0 : ℝ) 1, 0 < g t₁ := by
    by_cases hs : 0 < g s₀
    · exact ⟨s₀, hs₀, hs⟩
    · exact ⟨t₀, ht₀, lt_of_le_of_ne (hg.nonneg ht₀) fun ht0 ↦
        hst (by dsimp only [g] at hs ht0; linarith [hg.nonneg hs₀])⟩
  let M := g t₁; let F : Icc (0 : ℝ) M → Set ℝ := fun h ↦ {t ∈ Icc (0 : ℝ) t₁ | g t ≤ h.1}
  have hF_ne : ∀ h, (F h).Nonempty :=
    fun h ↦ ⟨0, ⟨le_rfl, ht₁.1⟩, by simpa [g, hg.zero_eq] using h.2.1⟩
  have hF_comp : ∀ h, IsCompact (F h) :=
    fun h ↦ isCompact_Icc.inter_right (isClosed_le (continuous_circleExcursion f) continuous_const)
  let σ : Icc (0 : ℝ) M → ℝ := fun h ↦ sSup (F h)
  have hσ_mem : ∀ h, σ h ∈ F h := fun h ↦ (hF_comp h).sSup_mem (hF_ne h)
  have hσ_Icc : ∀ h, σ h ∈ Icc (0 : ℝ) 1 := fun h ↦ ⟨(hσ_mem h).1.1, (hσ_mem h).1.2.trans ht₁.2⟩
  have hσ_gt : ∀ h, ∀ z ∈ Ioc (σ h) t₁, h.1 < g z := fun h z hz ↦ by
    by_contra hle
    exact hz.1.not_ge (le_csSup (hF_comp h).bddAbove
      ⟨⟨(hσ_mem h).1.1.trans hz.1.le, hz.2⟩, not_lt.mp hle⟩)
  have hσ_val : ∀ h, g (σ h) = h.1 := fun h ↦ by
    refine le_antisymm (hσ_mem h).2 ?_; by_contra hlt; rw [not_le] at hlt
    have hσ_lt : σ h < t₁ := lt_of_le_of_ne (hσ_mem h).1.2 fun heq ↦
      hlt.not_ge (by rw [heq]; exact h.2.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp (continuous_circleExcursion f) (σ h)
      (h.1 - g (σ h)) (sub_pos.mpr hlt)
    have hz_gt : σ h < min t₁ (σ h + δ / 2) := lt_min hσ_lt (by linarith)
    have hz_dist : dist (min t₁ (σ h + δ / 2)) (σ h) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]; linarith [min_le_right t₁ (σ h + δ / 2)]
    have hgz_lt : g (min t₁ (σ h + δ / 2)) < h.1 := by
      have := hball _ hz_dist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    exact (hσ_gt h _ ⟨hz_gt, min_le_left _ _⟩).not_ge hgz_lt.le
  have hσ_mono : Monotone σ := fun h₁ h₂ h12 ↦
    csSup_le_csSup (hF_comp h₂).bddAbove (hF_ne h₁) fun _ ht ↦ ⟨ht.1, ht.2.trans h12⟩
  refine ⟨M, hgt₁, fun h ↦ circleTreeProj f ⟨σ h, hσ_Icc h⟩, Isometry.of_dist_eq fun h₁ h₂ ↦ ?_⟩
  wlog h12 : h₁ ≤ h₂ generalizing h₁ h₂
  · rw [dist_comm, this h₂ h₁ (le_of_not_ge h12), dist_comm]
  have hσ12 : σ h₁ ≤ σ h₂ := hσ_mono h12
  have hinf : Metric.contourInf g (σ h₁) (σ h₂) = h₁.1 := by
    refine le_antisymm ?_ (Metric.le_contourInf fun z hz ↦ ?_)
    · simpa [g, hσ_val h₁] using Metric.contourInf_le_left hg.continuousOn (hσ_Icc h₁) (hσ_Icc h₂)
    · rw [min_eq_left hσ12, max_eq_right hσ12] at hz
      rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
      · rw [hσ_val h₁]
      · exact (hσ_gt h₁ z ⟨hz_gt, hz.2.trans (hσ_mem h₂).1.2⟩).le
  rw [dist_circleTreeProj, Metric.contourDist_def, Subtype.dist_eq, Real.dist_eq]
  dsimp only [g] at hσ_val hinf ⊢
  rw [hσ_val h₁, hσ_val h₂, hinf, abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr h12))]; ring

/-- For every non-constant continuous circle map $f \in C(\mathbb{S}^1)$, the modified upper
box-counting dimension satisfies $1 \le \overline{\dim}_{\mathrm{MB}} \mathcal{T}(f)$. -/
theorem one_le_modifiedUpperBoxDim_circleTree_univ {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    1 ≤ Metric.modifiedUpperBoxDim (univ : Set (CircleTree f)) := by
  obtain ⟨M, hM_pos, γ, hγ_isom⟩ := exists_isometry_Icc_circleTree hf
  have himg_coe : (Subtype.val : Icc (0 : ℝ) M → ℝ) '' univ = Icc (0 : ℝ) M := by ext t; simp
  calc (1 : ℝ≥0∞)
      = dimH (segment ℝ (0 : ℝ) M) := (Real.dimH_segment hM_pos.ne).symm
    _ = dimH ((Subtype.val : Icc (0 : ℝ) M → ℝ) '' univ) := by
        rw [segment_eq_Icc hM_pos.le, himg_coe]
    _ = dimH (univ : Set (Icc (0 : ℝ) M)) := isometry_subtype_coe.dimH_image univ
    _ = dimH (γ '' univ) := (hγ_isom.dimH_image univ).symm
    _ ≤ dimH (univ : Set (CircleTree f)) := dimH_mono (subset_univ _)
    _ ≤ Metric.modifiedUpperBoxDim (univ : Set (CircleTree f)) :=
        Metric.dimH_le_modifiedUpperBoxDim _

/-- **Corollary 5.4**: for every non-constant continuous circle map
$f \in C(\mathbb{S}^1)$, there exists a time change
$\underline{\tau} \in \mathrm{Homeo}(\mathbb{S}^1)$ such that
$$\overline{\dim}_{\mathrm{B}} \Gamma(f \circ \underline{\tau}) \ge
  2 - \frac{1}{\overline{\dim}_{\mathrm{MB}} \mathcal{T}(f)}.$$ -/
theorem exists_timeChange_modifiedUpperBoxDim_le_upperBoxDim_circleGraph
    {f : C(UnitAddCircle, ℝ)} (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    ∃ τ : UnitAddCircle ≃ₜ UnitAddCircle,
      2 - (Metric.modifiedUpperBoxDim (univ : Set (CircleTree f)))⁻¹ ≤
        Metric.upperBoxDim (circleGraph (f.comp ⟨τ, τ.continuous⟩)) := by
  obtain ⟨τ, hτ, _⟩ := exists_timeChange_upperBoxDim_circleGraph_eq hf
  exact ⟨τ,
    hτ ▸ tsub_le_tsub_left (ENNReal.inv_le_inv' (Metric.modifiedUpperBoxDim_le_upperBoxDim _)) 2⟩

end Papers.arxiv_2401_08479
