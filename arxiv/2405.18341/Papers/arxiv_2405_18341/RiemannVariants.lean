module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Papers.arxiv_2405_18341.ModifiedRiemann

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Alpha-Mesh Ross-Riemann-Stieltjes Integral and Equivalence with RDS and RPS

This module defines the `α`-mesh size of a partition, proves existence of partitions with
arbitrarily small `α`-mesh, formalizes Ross's `α`-mesh Riemann-Stieltjes (`RRS`) integral, and
proves equivalence of `RDS`, `RPS`, and `RRS` for monotone integrators on `[a, b]`, following
Section 9 of David Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral*
(`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.IntervalPartition.alphaMesh`,
  `Papers.arxiv_2405_18341.exists_alphaMesh_lt`, `Papers.arxiv_2405_18341.HasRRSIntegral`,
  `Papers.arxiv_2405_18341.RRSIntegrableOn`, `Papers.arxiv_2405_18341.rrsIntegral`:
  `α`-mesh size and the Ross-Riemann-Stieltjes integral.
* `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_rpsIntegrableOn`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_rpsIntegral`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_rrsIntegrableOn`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_rrsIntegral`: equivalences `RDS ↔ RPS` and `RDS ↔ RRS`.

## Source correspondence

* Section 9, Theorem 9.11: `rdsIntegrableOn_iff_rpsIntegrableOn`,
  `rdsIntegral_eq_rpsIntegral`.
* Section 9, Definitions 9.12–9.13 and Theorem 9.14: `IntervalPartition.alphaMesh`,
  `exists_alphaMesh_lt`,
  `HasRRSIntegral`, `RRSIntegrableOn`, `rrsIntegral`, `rdsIntegrableOn_iff_rrsIntegrableOn`,
  `rdsIntegral_eq_rrsIntegral`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology

/-! ### Private partition and boundedness helpers -/

private lemma exists_uniform_mesh_lt {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ P : IntervalPartition a b, P.mesh < δ := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hN_gt; exact (div_pos (sub_pos.mpr hab) hδ).not_gt hN_gt
  refine ⟨IntervalPartition.uniform hab N hN, ?_⟩; rw [IntervalPartition.mesh_uniform]
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hN)).mpr (((div_lt_iff₀ hδ).mp hN_gt).trans_eq (mul_comm ..))

private lemma boundedVariationOn_of_monotoneOn_Icc {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr
      ⟨((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
          (hα (Set.left_mem_Icc.mpr hab) hx hx.1),
        (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

private lemma exists_pos_abs_bound {a b : ℝ} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : ∃ M > 0, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf
  exact ⟨max C 1, by positivity, fun x hx ↦ by
    simpa [Real.dist_eq] using (Metric.mem_closedBall.mp (hC ⟨x, hx, rfl⟩)).trans (le_max_left C 1)⟩

private lemma eq_of_abs_sub_lt_half {A₁ A₂ S : ℝ}
    (h₁ : |S - A₁| < |A₁ - A₂| / 2) (h₂ : |S - A₂| < |A₁ - A₂| / 2) : False := by
  have htri : |A₁ - A₂| ≤ |S - A₁| + |S - A₂| := by
    calc |A₁ - A₂| = |(A₁ - S) + (S - A₂)| := by ring_nf
      _ ≤ |A₁ - S| + |S - A₂| := abs_add_le _ _
      _ = |S - A₁| + |S - A₂| := by rw [abs_sub_comm]
  linarith


/-! ### Alpha-mesh and the Ross-Riemann-Stieltjes integral -/

namespace IntervalPartition

/-- The `α`-mesh size `max_j μ_α(I_j)` of a partition `P` of `[a, b]`. -/
def alphaMesh {a b : ℝ} (P : IntervalPartition a b) (α : ℝ → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.hn⟩⟩)
    fun j : Fin P.n ↦ alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ)

theorem alphaMesh_def {a b : ℝ} (P : IntervalPartition a b) (α : ℝ → ℝ) :
    P.alphaMesh α = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.hn⟩⟩)
      fun j : Fin P.n ↦ alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ) := rfl

/-- Every open partition cell has `α`-length at most `P.alphaMesh α`. -/
theorem alphaLengthIoo_le_alphaMesh {a b : ℝ} (P : IntervalPartition a b) (α : ℝ → ℝ)
    (j : Fin P.n) :
    alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ) ≤ P.alphaMesh α :=
  Finset.le_sup' (fun i : Fin P.n ↦ alphaLengthIoo a b α (P.pts i.castSucc) (P.pts i.succ))
    (Finset.mem_univ j)

@[simp, grind =]
theorem alphaMesh_lt_iff {a b : ℝ} {P : IntervalPartition a b} {α : ℝ → ℝ} {δ : ℝ} :
    P.alphaMesh α < δ ↔
      ∀ j : Fin P.n, alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ) < δ := by
  simp [alphaMesh_def, Finset.sup'_lt_iff]

/-- Passing to a refinement does not increase the `α`-mesh size when `α` is monotone on `[a, b]`. -/
theorem alphaMesh_le_of_isRefinement {a b : ℝ} {Q P : IntervalPartition a b} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hQP : Q.IsRefinement P) :
    Q.alphaMesh α ≤ P.alphaMesh α := by
  have hab : a ≤ b := P.lt_endpoints.le
  rw [alphaMesh_def]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  obtain ⟨i, h1, h2⟩ := hQP.exists_pts_le j
  have hdec := alphaLengthIoc_add_Ioo_add_Ico a b α
    (P.pts i.castSucc) (Q.pts j.castSucc) (Q.pts j.succ) (P.pts i.succ)
  have hnn1 := alphaLengthIoc_nonneg hab hα h1
  have hnn2 := alphaLengthIco_nonneg hab hα h2
  linarith [P.alphaLengthIoo_le_alphaMesh α i]

end IntervalPartition

/-- For any `a < b`, `α` monotone on `[a, b]`, and `δ > 0`, there exists a partition of `[a, b]`
whose `α`-mesh size is strictly less than `δ`. -/
theorem exists_alphaMesh_lt {a b δ : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hδ : 0 < δ) :
    ∃ P : IntervalPartition a b, P.alphaMesh α < δ := by
  classical
  have hbv : BoundedVariationOn α (Set.Icc a b) := boundedVariationOn_of_monotoneOn_Icc hα
  let g := iccExtendFun a b α
  have hg_mono : Monotone g := monotone_iccExtendFun hab.le hα
  have hloc : ∀ z : ℝ, ∃ η > 0,
      (∀ y ∈ Set.Ioo (z - η) z, leftLimIcc a b α z - δ / 2 < g y) ∧
      (∀ y ∈ Set.Ioo z (z + η), g y < rightLimIcc a b α z + δ / 2) := fun z ↦ by
    obtain ⟨η₁, hη₁, hl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_iccExtendFun_leftLimIcc hab.le hbv z) (δ / 2) (half_pos hδ)
    obtain ⟨η₂, hη₂, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_iccExtendFun_rightLimIcc hab.le hbv z) (δ / 2) (half_pos hδ)
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hd : dist y z < η₁ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
        linarith [hy.1, min_le_left η₁ η₂]
      have hgy := hl hy.2 hd
      rw [Real.dist_eq, abs_lt] at hgy; linarith
    · have hd : dist y z < η₂ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
        linarith [hy.2, min_le_right η₁ η₂]
      have hgy := hr hy.1 hd
      rw [Real.dist_eq, abs_lt] at hgy; linarith
  choose η hη_pos hη_left hη_right using hloc
  obtain ⟨T, hT_cov⟩ := (isCompact_Icc (a := a) (b := b)).elim_finite_subcover
    (fun z : ℝ ↦ Set.Ioo (z - η z) (z + η z)) (fun _ ↦ isOpen_Ioo)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, by linarith [hη_pos z], by linarith [hη_pos z]⟩)
  let cand : Finset ℝ :=
    {a, b} ∪ T ∪ T.image (fun z ↦ z - η z) ∪ T.image (fun z ↦ z + η z)
  let S : Finset ℝ := cand.filter (fun x ↦ a ≤ x ∧ x ≤ b)
  have hS : (S : Set ℝ) ⊆ Set.Icc a b := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have ha : a ∈ S := Finset.mem_filter.mpr ⟨by simp [cand], le_rfl, hab.le⟩
  have hb : b ∈ S := Finset.mem_filter.mpr ⟨by simp [cand], hab.le, le_rfl⟩
  let P := IntervalPartition.ofFinset hab S hS ha hb
  have hnot_open : ∀ x ∈ cand, ∀ j : Fin P.n, x ∉ P.openCell j := fun x hx j hxj ↦ by
    have hxIcc : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hxj)
    have hxS : x ∈ P.pointSet := by
      rw [IntervalPartition.pointSet_ofFinset]
      exact Finset.mem_filter.mpr ⟨hx, hxIcc⟩
    exact P.notMem_openCell_of_mem_pointSet hxS j hxj
  refine ⟨P, IntervalPartition.alphaMesh_lt_iff.mpr fun j ↦ ?_⟩
  let c := P.pts j.castSucc; let d := P.pts j.succ
  have hcd : c < d := P.pts_castSucc_lt_succ j
  have hm_cell : P.cellMid j ∈ P.openCell j := P.cellMid_mem_openCell j
  have hm_Icc : P.cellMid j ∈ Set.Icc a b :=
    Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hm_cell)
  obtain ⟨z, hzT, hzm⟩ := Set.mem_iUnion₂.mp (hT_cov hm_Icc)
  have hz_cand : z ∈ cand :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hzT))
  have hz_not : z ∉ P.openCell j := hnot_open z hz_cand j
  have hz_cases : d ≤ z ∨ z ≤ c := by
    by_contra h; push Not at h; exact hz_not ⟨h.2, h.1⟩
  rcases hz_cases with hdz | hzc_le
  · have hzm_cand : z - η z ∈ cand :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hzT))
    have hzc_not : z - η z ∉ P.openCell j := hnot_open (z - η z) hzm_cand j
    have hzc_le : z - η z ≤ c := not_lt.mp fun hlt ↦ hzc_not ⟨hlt, hzm.1.trans hm_cell.2⟩
    have hc_lim : leftLimIcc a b α z - δ / 2 ≤ rightLimIcc a b α c := by
      refine ge_of_tendsto (tendsto_iccExtendFun_rightLimIcc hab.le hbv c) ?_
      filter_upwards [Ioo_mem_nhdsGT hcd] with y hy
      exact (hη_left z y ⟨hzc_le.trans_lt hy.1, hy.2.trans_le hdz⟩).le
    have hd_lim : leftLimIcc a b α d ≤ leftLimIcc a b α z := by
      rw [leftLimIcc_def, leftLimIcc_def]; exact hg_mono.leftLim hdz
    rw [alphaLengthIoo_def]; linarith
  · have hzp_cand : z + η z ∈ cand :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hzT)
    have hzd_not : z + η z ∉ P.openCell j := hnot_open (z + η z) hzp_cand j
    have hdz_le : d ≤ z + η z := not_lt.mp fun hlt ↦ hzd_not ⟨hm_cell.1.trans hzm.2, hlt⟩
    have hd_lim : leftLimIcc a b α d ≤ rightLimIcc a b α z + δ / 2 := by
      refine le_of_tendsto (tendsto_iccExtendFun_leftLimIcc hab.le hbv d) ?_
      filter_upwards [Ioo_mem_nhdsLT hcd] with y hy
      exact (hη_right z y ⟨hzc_le.trans_lt hy.1, hy.2.trans_le hdz_le⟩).le
    have hc_lim : rightLimIcc a b α z ≤ rightLimIcc a b α c := by
      rw [rightLimIcc_def, rightLimIcc_def]; exact hg_mono.rightLim hzc_le
    rw [alphaLengthIoo_def]; linarith

section RossRiemannStieltjes

variable {a b : ℝ}

/-- `f` has Ross-Riemann-Stieltjes integral `A` with respect to `α` on `[a, b]`. -/
def HasRRSIntegral (f α : ℝ → ℝ) (a b A : ℝ) : Prop :=
  a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ P : IntervalPartition a b, P.alphaMesh α < δ →
      ∀ r ∈ riemannStepSet P f, |rdsStepIntegral a b r α - A| < ε

theorem hasRRSIntegral_def (f α : ℝ → ℝ) (a b A : ℝ) :
    HasRRSIntegral f α a b A =
      (a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ P : IntervalPartition a b, P.alphaMesh α < δ →
          ∀ r ∈ riemannStepSet P f, |rdsStepIntegral a b r α - A| < ε) := rfl

/-- Uniqueness of the Ross-Riemann-Stieltjes integral value for monotone integrators. -/
theorem HasRRSIntegral.unique_of_monotoneOn {f α : ℝ → ℝ} {A₁ A₂ : ℝ}
    (hα : MonotoneOn α (Set.Icc a b))
    (h₁ : HasRRSIntegral f α a b A₁) (h₂ : HasRRSIntegral f α a b A₂) : A₁ = A₂ := by
  by_contra hne
  have hε : 0 < |A₁ - A₂| / 2 := half_pos (abs_sub_pos.mpr hne)
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁.2.2.2 _ hε; obtain ⟨δ₂, hδ₂, H₂⟩ := h₂.2.2.2 _ hε
  obtain ⟨P, hP⟩ := exists_alphaMesh_lt h₁.1 hα (lt_min hδ₁ hδ₂)
  obtain ⟨r, hr⟩ := riemannStepSet_nonempty P f
  exact eq_of_abs_sub_lt_half (H₁ P (hP.trans_le (min_le_left _ _)) r hr)
    (H₂ P (hP.trans_le (min_le_right _ _)) r hr)

/-- Ross-Riemann-Stieltjes integrability of `f` with respect to `α` on `[a, b]`. -/
def RRSIntegrableOn (f α : ℝ → ℝ) (a b : ℝ) : Prop := ∃ A : ℝ, HasRRSIntegral f α a b A

theorem rrsIntegrableOn_def (f α : ℝ → ℝ) (a b : ℝ) :
    RRSIntegrableOn f α a b = ∃ A : ℝ, HasRRSIntegral f α a b A := rfl

/-- Ross-Riemann-Stieltjes integral `(RRS) ∫_a^b f dα`, equal to `0` when not integrable. -/
def rrsIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  dite (h := Classical.propDecidable _) (RRSIntegrableOn f α a b) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem rrsIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    rrsIntegral a b f α = dite (h := Classical.propDecidable _) (RRSIntegrableOn f α a b)
      (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Any `HasRRSIntegral` witness establishes `RRSIntegrableOn`. -/
theorem HasRRSIntegral.rrsIntegrableOn {f α : ℝ → ℝ} {A : ℝ} (h : HasRRSIntegral f α a b A) :
    RRSIntegrableOn f α a b := ⟨A, h⟩

/-- When `f` is Ross-Riemann-Stieltjes integrable, `rrsIntegral` satisfies `HasRRSIntegral`. -/
theorem RRSIntegrableOn.hasRRSIntegral {f α : ℝ → ℝ} (h : RRSIntegrableOn f α a b) :
    HasRRSIntegral f α a b (rrsIntegral a b f α) := by
  classical simp only [rrsIntegral_def, h, ↓reduceDIte]; exact h.choose_spec

/-- Evaluation of `rrsIntegral` from a `HasRRSIntegral` witness for monotone integrators. -/
theorem HasRRSIntegral.rrsIntegral_eq_of_monotoneOn {f α : ℝ → ℝ} {A : ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (h : HasRRSIntegral f α a b A) :
    rrsIntegral a b f α = A :=
  h.rrsIntegrableOn.hasRRSIntegral.unique_of_monotoneOn hα h

/-- When `f` is not Ross-Riemann-Stieltjes integrable on `[a, b]`, `rrsIntegral` is `0`. -/
theorem rrsIntegral_of_not_rrsIntegrableOn {f α : ℝ → ℝ} (h : ¬ RRSIntegrableOn f α a b) :
    rrsIntegral a b f α = 0 := by classical simp [rrsIntegral_def, h]

end RossRiemannStieltjes

/-! ### Equivalence of RDS, RPS, and RRS integrals for monotone integrators -/

section Equivalence

variable {a b : ℝ}

private lemma card_closedCell_containing_le_two (P : IntervalPartition a b) (y : ℝ) :
    (Finset.univ.filter fun j : Fin P.n ↦ P.pts j.castSucc ≤ y ∧ y ≤ P.pts j.succ).card ≤ 2 := by
  let F := Finset.univ.filter fun j : Fin P.n ↦ P.pts j.castSucc ≤ y ∧ y ≤ P.pts j.succ
  rcases F.eq_empty_or_nonempty with h0 | hne
  · simp [F, h0]
  · let j₀ := F.min' hne
    let R : Finset (Fin P.n) :=
      insert j₀ (if h : j₀.val + 1 < P.n then {⟨j₀.val + 1, h⟩} else ∅)
    have hsub : F ⊆ R := fun j hj ↦ by
      rcases (F.min'_le j hj).eq_or_lt with hjeq | hlt
      · exact hjeq ▸ Finset.mem_insert_self j₀ _
      · have hj₀_mem := (Finset.mem_filter.mp (F.min'_mem hne)).2
        have hj_mem := (Finset.mem_filter.mp hj).2
        have hle := P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        have heq_pts : P.pts j₀.succ = P.pts j.castSucc := by linarith
        have heq_fin : j₀.succ = j.castSucc := P.strictMono.injective heq_pts
        have hval : j₀.val + 1 = j.val := congrArg Fin.val heq_fin
        have hlt_n : j₀.val + 1 < P.n := hval ▸ j.isLt
        refine Finset.mem_insert_of_mem ?_
        simp only [hlt_n, ↓reduceDIte, Finset.mem_singleton]
        exact Fin.ext hval.symm
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_insert_le _ _).trans ?_
    split_ifs <;> simp

private lemma exists_openCell_superset_closedCell {P₀ P : IntervalPartition a b} {j : Fin P.n}
    (hdisj : ∀ y ∈ P₀.pointSet, ¬ (P.pts j.castSucc ≤ y ∧ y ≤ P.pts j.succ)) :
    ∃ i : Fin P₀.n, P.closedCell j ⊆ P₀.openCell i := by
  have hmid_cell : P.cellMid j ∈ P.openCell j := P.cellMid_mem_openCell j
  have hmid_closed : P.cellMid j ∈ P.closedCell j := P.openCell_subset_closedCell j hmid_cell
  have hmid_Icc : P.cellMid j ∈ Set.Icc a b := P.closedCell_subset_Icc j hmid_closed
  have hmid_notMem : P.cellMid j ∉ P₀.pointSet :=
    fun hm ↦ hdisj _ hm ⟨hmid_closed.1, hmid_closed.2⟩
  obtain ⟨i, hi, -⟩ := P₀.existsUnique_mem_openCell_of_notMem_pointSet hmid_Icc hmid_notMem
  rw [P₀.mem_openCell] at hi
  have hleft : P₀.pts i.castSucc < P.pts j.castSucc := by
    by_contra hle
    exact hdisj _ (P₀.pts_mem_pointSet i.castSucc) ⟨not_lt.mp hle, hi.1.le.trans hmid_closed.2⟩
  have hright : P.pts j.succ < P₀.pts i.succ := by
    by_contra hle
    exact hdisj _ (P₀.pts_mem_pointSet i.succ) ⟨hmid_closed.1.trans hi.2.le, not_lt.mp hle⟩
  exact ⟨i, fun x hx ↦ ⟨hleft.trans_le hx.1, hx.2.trans_lt hright⟩⟩

private lemma rdsStepIntegral_le_of_good_cells {P₀ P : IntervalPartition a b} {g α : ℝ → ℝ}
    {M δ : ℝ} (hα : MonotoneOn α (Set.Icc a b)) (hM : 0 ≤ M) (hmesh : P.alphaMesh α ≤ δ)
    (hg_step : IsStepFun a b g) (hg_bdd : ∀ x ∈ Set.Icc a b, g x ≤ 2 * M)
    (hg_pts : ∀ x ∈ P.pointSet, g x ≤ 0) (hg_good : ∀ (j : Fin P.n) (i : Fin P₀.n),
      P.closedCell j ⊆ P₀.openCell i → ∀ x ∈ P.openCell j, g x ≤ 0) :
    rdsStepIntegral a b g α ≤ 4 * M * (P₀.n + 1 : ℝ) * δ := by
  classical
  have hbv := boundedVariationOn_of_monotoneOn_Icc hα
  have hδ : 0 ≤ δ := (alphaLengthIoo_nonneg hα (P.pts_mem_Icc _) (P.pts_mem_Icc _)
    (P.pts_castSucc_lt_succ ⟨0, P.hn⟩)).trans
      ((P.alphaLengthIoo_le_alphaMesh α ⟨0, P.hn⟩).trans hmesh)
  let bad : Finset (Fin P.n) := Finset.univ.filter fun j : Fin P.n ↦
    ∃ y ∈ P₀.pointSet, P.pts j.castSucc ≤ y ∧ y ≤ P.pts j.succ
  let B := P.mkStep (fun _ ↦ 0) (fun j ↦ if j ∈ bad then 2 * M else 0)
  have hB_part : IsStepOnPartition P B := P.isStepOnPartition_mkStep _ _
  have hB_step : IsStepFun a b B := isStepFun_iff_exists_partition.mpr ⟨P, hB_part⟩
  have hgB : ∀ x ∈ Set.Icc a b, g x ≤ B x := fun x hx ↦ by
    rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j, hj, -⟩
    · obtain ⟨k, rfl⟩ := IntervalPartition.mem_pointSet.mp hxP
      simpa [B] using hg_pts (P.pts k) hxP
    · dsimp only [B]; rw [P.mkStep_of_mem_openCell _ _ hj]; split_ifs with hjbad
      · exact hg_bdd x hx
      · have hdisj : ∀ y ∈ P₀.pointSet, ¬ (P.pts j.castSucc ≤ y ∧ y ≤ P.pts j.succ) :=
          fun y hy hmem ↦ hjbad (Finset.mem_filter.mpr ⟨Finset.mem_univ j, y, hy, hmem⟩)
        obtain ⟨i, hi⟩ := exists_openCell_superset_closedCell hdisj
        exact hg_good j i hi x hj
  have hmono := rdsStepIntegral_mono hα hB_step hg_step hgB
  have hB_int : rdsStepIntegral a b B α ≤ (bad.card : ℝ) * (2 * M * δ) := by
    rw [rdsStepIntegral_eq_with hbv hB_part, rdsStepIntegralWith_def]
    have hpts0 : (∑ k : Fin (P.n + 1), B (P.pts k) * alphaLengthSingleton a b α (P.pts k)) = 0 := by
      simp [B]
    rw [hpts0, zero_add]
    calc
      (∑ j : Fin P.n, P.cellVal B j * alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ))
        = ∑ j ∈ bad, 2 * M * alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ) := by
          simp only [B, P.cellVal_mkStep, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero,
            add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ∑ _ ∈ bad, 2 * M * δ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            ((P.alphaLengthIoo_le_alphaMesh α j).trans hmesh) (by positivity)
      _ = (bad.card : ℝ) * (2 * M * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : bad.card ≤ 2 * (P₀.n + 1) := by
    let F : ℝ → Finset (Fin P.n) := fun y ↦
      Finset.univ.filter fun j : Fin P.n ↦ P.pts j.castSucc ≤ y ∧ y ≤ P.pts j.succ
    have hsub : bad ⊆ P₀.pointSet.biUnion F := fun j hj ↦ by
      obtain ⟨_, y, hy, hmem⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩⟩
    calc
      bad.card ≤ (P₀.pointSet.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ P₀.pointSet, (F y).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ P₀.pointSet, 2 := Finset.sum_le_sum fun y _ ↦ card_closedCell_containing_le_two P y
      _ = 2 * (P₀.n + 1) := by rw [Finset.sum_const, P₀.card_pointSet, smul_eq_mul, mul_comm]
  have hcard_real : (bad.card : ℝ) ≤ 2 * (P₀.n + 1 : ℝ) := by exact_mod_cast hcard
  calc
    rdsStepIntegral a b g α ≤ (bad.card : ℝ) * (2 * M * δ) := hmono.trans hB_int
    _ ≤ (2 * (P₀.n + 1 : ℝ)) * (2 * M * δ) :=
        mul_le_mul_of_nonneg_right hcard_real (by positivity)
    _ = 4 * M * (P₀.n + 1 : ℝ) * δ := by ring

private lemma rdsIntegrableOn_hasRRSIntegral {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    (hf : RDSIntegrableOn f α a b) : HasRRSIntegral f α a b (rdsIntegral a b f α) := by
  have hab := hf.lt_endpoints; have hbdd := hf.isBounded_image; have hbv := hf.boundedVariationOn
  refine ⟨hab, hbdd, hbv, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM, hfM⟩ := exists_pos_abs_bound hbdd
  obtain ⟨u, v, hu, hv, hbr, huv_int⟩ :=
    hf.exists_stepBracket_bdd hα hfM (ε / 2) (half_pos hε)
  have huv : IsStepBracket a b f u v :=
    ⟨⟨hu, fun x hx ↦ (hbr x hx).2.2.1⟩, ⟨hv, fun x hx ↦ (hbr x hx).2.1⟩⟩
  obtain ⟨hv_le, hu_ge⟩ := rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hα hf huv
  rw [rdsStepIntegral_sub hbv hu hv] at huv_int
  obtain ⟨P₀, huP₀, hvP₀⟩ := hu.exists_common_partition hv
  let δ := ε / (16 * M * (P₀.n + 1 : ℝ))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun P hPδ r hr ↦ ?_⟩
  rw [mem_riemannStepSet, isRiemannStep_def] at hr
  obtain ⟨hr_step, tags, htags, hr_cell, hr_pts⟩ := hr
  have hr_abs : ∀ x ∈ Set.Icc a b, |r x| ≤ M := fun x hx ↦ by
    rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j, hj, -⟩
    · obtain ⟨k, rfl⟩ := IntervalPartition.mem_pointSet.mp hxP
      rw [hr_pts k]; exact hfM _ (P.pts_mem_Icc k)
    · rw [hr_cell j x hj]; exact hfM _ (P.closedCell_subset_Icc j (htags j))
  have h_ru : rdsStepIntegral a b (r - u) α ≤ 4 * M * (P₀.n + 1 : ℝ) * δ :=
    rdsStepIntegral_le_of_good_cells hα hM.le hPδ.le (hr_step.sub hu)
      (fun x hx ↦ by simp only [Pi.sub_apply]; linarith [(abs_le.mp (hr_abs x hx)).2,
        (hbr x hx).1, (hbr x hx).2.1, (hbr x hx).2.2.1])
      (fun x hxP ↦ by
        obtain ⟨k, rfl⟩ := IntervalPartition.mem_pointSet.mp hxP
        simp only [Pi.sub_apply, hr_pts k]; linarith [(hbr _ (P.pts_mem_Icc k)).2.2.1])
      (fun j i hsub x hx ↦ by
        have ht_open : tags j ∈ P₀.openCell i := hsub (htags j)
        have hx_open : x ∈ P₀.openCell i := hsub (P.openCell_subset_closedCell j hx)
        have ht_Icc := Set.Ioo_subset_Icc_self (P₀.openCell_subset_Ioo i ht_open)
        have hu_eq : u x = u (tags j) := (huP₀ i x hx_open).trans (huP₀ i (tags j) ht_open).symm
        simp only [Pi.sub_apply, hr_cell j x hx, hu_eq]; linarith [(hbr _ ht_Icc).2.2.1])
  have h_vr : rdsStepIntegral a b (v - r) α ≤ 4 * M * (P₀.n + 1 : ℝ) * δ :=
    rdsStepIntegral_le_of_good_cells hα hM.le hPδ.le (hv.sub hr_step)
      (fun x hx ↦ by simp only [Pi.sub_apply]; linarith [(abs_le.mp (hr_abs x hx)).1,
        (hbr x hx).2.1, (hbr x hx).2.2.1, (hbr x hx).2.2.2])
      (fun x hxP ↦ by
        obtain ⟨k, rfl⟩ := IntervalPartition.mem_pointSet.mp hxP
        simp only [Pi.sub_apply, hr_pts k]
        linarith [(hbr _ (P.pts_mem_Icc k)).2.1])
      (fun j i hsub x hx ↦ by
        have ht_open : tags j ∈ P₀.openCell i := hsub (htags j)
        have hx_open : x ∈ P₀.openCell i := hsub (P.openCell_subset_closedCell j hx)
        have ht_Icc : tags j ∈ Set.Icc a b :=
          Set.Ioo_subset_Icc_self (P₀.openCell_subset_Ioo i ht_open)
        have hv_eq : v x = v (tags j) := (hvP₀ i x hx_open).trans (hvP₀ i (tags j) ht_open).symm
        simp only [Pi.sub_apply, hr_cell j x hx, hv_eq]
        linarith [(hbr _ ht_Icc).2.1])
  have hmul : 4 * M * (P₀.n + 1 : ℝ) * δ = ε / 4 := by
    dsimp only [δ]
    have hne : 16 * M * (P₀.n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring
  rw [rdsStepIntegral_sub hbv hr_step hu, hmul] at h_ru
  rw [rdsStepIntegral_sub hbv hv hr_step, hmul] at h_vr
  rw [abs_lt]; constructor <;> linarith

private lemma HasRRSIntegral.hasRPSIntegral {f α : ℝ → ℝ} {A : ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (h : HasRRSIntegral f α a b A) :
    HasRPSIntegral f α a b A := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hP⟩ := h.2.2.2 ε hε
  obtain ⟨P₀, hP₀⟩ := exists_alphaMesh_lt h.1 hα hδ
  exact ⟨P₀, fun Q hQP₀ r hr ↦ hP Q ((Q.alphaMesh_le_of_isRefinement hα hQP₀).trans_lt hP₀) r hr⟩

private lemma HasRPSIntegral.rdsIntegrableOn {f α : ℝ → ℝ} {A : ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (h : HasRPSIntegral f α a b A) :
    RDSIntegrableOn f α a b := by
  obtain ⟨hab, hf, hbv, hlim⟩ := h
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  rcases (hα ha_mem hb_mem hab.le).eq_or_lt with hconst | hlt
  · exact rdsIntegrableOn_of_eqOn_const hab hf fun x hx ↦
      le_antisymm ((hα hx hb_mem hx.2).trans_eq hconst.symm) (hα ha_mem hx hx.1)
  · have hμ_pos : 0 < α b - α a := sub_pos.mpr hlt
    refine (rdsIntegrableOn_iff_exists_stepBracket hab hα hf).mpr fun ε hε ↦ ?_
    obtain ⟨P, hP⟩ := hlim (ε / 4) (by positivity)
    have hP_refl := hP P P.isRefinement_refl
    let η := ε / (8 * (P.n : ℝ) * (α b - α a))
    have hPn_pos : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn
    have hη : 0 < η := by positivity
    have hy_ex : ∀ j : Fin P.n, ∃ y ∈ P.openCell j, sSup (f '' P.openCell j) - η < f y := fun j ↦ by
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt_y⟩ := exists_lt_of_lt_csSup
        ((P.openCell_nonempty j).image f) (by linarith : sSup (f '' P.openCell j) - η < _)
      exact ⟨y, hy, hlt_y⟩
    have hz_ex : ∀ j : Fin P.n, ∃ z ∈ P.openCell j, f z < sInf (f '' P.openCell j) + η := fun j ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hlt_z⟩ := exists_lt_of_csInf_lt
        ((P.openCell_nonempty j).image f) (by linarith : _ < sInf (f '' P.openCell j) + η)
      exact ⟨z, hz, hlt_z⟩
    choose y hy_mem hy_lt using hy_ex
    choose z hz_mem hz_lt using hz_ex
    let ru := P.riemannStep f y
    let rv := P.riemannStep f z
    have hru_mem : ru ∈ riemannStepSet P f :=
      P.riemannStep_mem_riemannStepSet f fun j ↦ P.openCell_subset_closedCell j (hy_mem j)
    have hrv_mem : rv ∈ riemannStepSet P f :=
      P.riemannStep_mem_riemannStepSet f fun j ↦ P.openCell_subset_closedCell j (hz_mem j)
    have hru_A := hP_refl ru hru_mem
    have hrv_A := hP_refl rv hrv_mem
    have hcell_le : ∀ j : Fin P.n,
        alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ) ≤ α b - α a := fun j ↦ by
      have hc := P.pts_mem_Icc j.castSucc; have hd := P.pts_mem_Icc j.succ
      have h1 := (leftLimIcc_le_self hα hd).trans (hα hd hb_mem hd.2)
      have h2 := (hα ha_mem hc hc.1).trans (self_le_rightLimIcc hα hc)
      rw [alphaLengthIoo_def]; linarith
    have hu_diff : rdsStepIntegral a b (bestFitUpper P f - ru) α ≤ ε / 8 := by
      have hpart := (isStepOnPartition_bestFitUpper P f).sub (P.isStepOnPartition_riemannStep f y)
      rw [rdsStepIntegral_eq_with hbv hpart, rdsStepIntegralWith_def]
      have hpts0 : (∑ k : Fin (P.n + 1),
          (bestFitUpper P f - ru) (P.pts k) * alphaLengthSingleton a b α (P.pts k)) = 0 := by
        simp [ru]
      rw [hpts0, zero_add]
      calc
        (∑ j : Fin P.n, P.cellVal (bestFitUpper P f - ru) j *
            alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ))
          ≤ ∑ _ : Fin P.n, η * (α b - α a) := Finset.sum_le_sum fun j _ ↦ by
            have hval : P.cellVal (bestFitUpper P f - ru) j ≤ η := by
              change bestFitUpper P f (P.cellMid j) - P.riemannStep f y (P.cellMid j) ≤ η
              rw [bestFitUpper_of_mem_openCell P f (P.cellMid_mem_openCell j),
                P.riemannStep_of_mem_openCell f y (P.cellMid_mem_openCell j)]
              linarith [hy_lt j]
            have hnn := alphaLengthIoo_nonneg hα (P.pts_mem_Icc _) (P.pts_mem_Icc _)
              (P.pts_castSucc_lt_succ j)
            exact (mul_le_mul_of_nonneg_right hval hnn).trans
              (mul_le_mul_of_nonneg_left (hcell_le j) hη.le)
        _ = ε / 8 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
          have hne : 8 * (P.n : ℝ) * (α b - α a) ≠ 0 := by positivity
          field_simp [hne]
    have hv_diff : rdsStepIntegral a b (rv - bestFitLower P f) α ≤ ε / 8 := by
      have hpart := (P.isStepOnPartition_riemannStep f z).sub (isStepOnPartition_bestFitLower P f)
      rw [rdsStepIntegral_eq_with hbv hpart, rdsStepIntegralWith_def]
      have hpts0 : (∑ k : Fin (P.n + 1),
          (rv - bestFitLower P f) (P.pts k) * alphaLengthSingleton a b α (P.pts k)) = 0 := by
        simp [rv]
      rw [hpts0, zero_add]
      calc
        (∑ j : Fin P.n, P.cellVal (rv - bestFitLower P f) j *
            alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ))
          ≤ ∑ _ : Fin P.n, η * (α b - α a) := Finset.sum_le_sum fun j _ ↦ by
            have hval : P.cellVal (rv - bestFitLower P f) j ≤ η := by
              change P.riemannStep f z (P.cellMid j) - bestFitLower P f (P.cellMid j) ≤ η
              rw [P.riemannStep_of_mem_openCell f z (P.cellMid_mem_openCell j),
                bestFitLower_of_mem_openCell P f (P.cellMid_mem_openCell j)]
              linarith [hz_lt j]
            have hnn := alphaLengthIoo_nonneg hα (P.pts_mem_Icc _) (P.pts_mem_Icc _)
              (P.pts_castSucc_lt_succ j)
            exact (mul_le_mul_of_nonneg_right hval hnn).trans
              (mul_le_mul_of_nonneg_left (hcell_le j) hη.le)
        _ = ε / 8 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
          have hne : 8 * (P.n : ℝ) * (α b - α a) ≠ 0 := by positivity
          field_simp [hne]
    rw [rdsStepIntegral_sub hbv (isStepFun_bestFitUpper P f) hru_mem.1] at hu_diff
    rw [rdsStepIntegral_sub hbv hrv_mem.1 (isStepFun_bestFitLower P f)] at hv_diff
    rw [abs_lt] at hru_A hrv_A
    refine ⟨bestFitUpper P f, bestFitLower P f, isStepBracket_bestFit P hf, ?_⟩
    rw [rdsStepIntegral_sub hbv (isStepFun_bestFitUpper P f) (isStepFun_bestFitLower P f)]
    linarith

/-- For `α` monotone on `[a, b]`, `f` is Ross-Darboux-Stieltjes integrable on `[a, b]` with respect
to `α` if and only if `f` is Ross-Pollard-Stieltjes integrable on `[a, b]` with respect to `α`. -/
theorem rdsIntegrableOn_iff_rpsIntegrableOn {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔ RPSIntegrableOn f α a b :=
  ⟨fun hf ↦ ((rdsIntegrableOn_hasRRSIntegral hα hf).hasRPSIntegral hα).rpsIntegrableOn,
    fun ⟨_, hA⟩ ↦ hA.rdsIntegrableOn hα⟩

/-- For `α` monotone on `[a, b]`, the Ross-Darboux-Stieltjes and Ross-Pollard-Stieltjes integrals
agree. -/
theorem rdsIntegral_eq_rpsIntegral {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) :
    rdsIntegral a b f α = rpsIntegral a b f α := by
  by_cases hf : RDSIntegrableOn f α a b
  · exact (((rdsIntegrableOn_hasRRSIntegral hα hf).hasRPSIntegral hα).rpsIntegral_eq).symm
  · have hnot : ¬ RPSIntegrableOn f α a b := mt (rdsIntegrableOn_iff_rpsIntegrableOn hα).mpr hf
    rw [rpsIntegral_of_not_rpsIntegrableOn hnot, rdsIntegral_def]; classical simp [hf]

/-- For `α` monotone on `[a, b]`, `f` is Ross-Darboux-Stieltjes integrable on `[a, b]` with respect
to `α` if and only if `f` is Ross-Riemann-Stieltjes integrable on `[a, b]` with respect to `α`. -/
theorem rdsIntegrableOn_iff_rrsIntegrableOn {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔ RRSIntegrableOn f α a b :=
  ⟨fun hf ↦ (rdsIntegrableOn_hasRRSIntegral hα hf).rrsIntegrableOn,
    fun ⟨_, hA⟩ ↦ (hA.hasRPSIntegral hα).rdsIntegrableOn hα⟩

/-- For `α` monotone on `[a, b]`, the Ross-Darboux-Stieltjes and Ross-Riemann-Stieltjes integrals
agree. -/
theorem rdsIntegral_eq_rrsIntegral {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) :
    rdsIntegral a b f α = rrsIntegral a b f α := by
  by_cases hf : RDSIntegrableOn f α a b
  · exact ((rdsIntegrableOn_hasRRSIntegral hα hf).rrsIntegral_eq_of_monotoneOn hα).symm
  · have hnot : ¬ RRSIntegrableOn f α a b := mt (rdsIntegrableOn_iff_rrsIntegrableOn hα).mpr hf
    rw [rrsIntegral_of_not_rrsIntegrableOn hnot, rdsIntegral_def]; classical simp [hf]

end Equivalence


end Papers.arxiv_2405_18341
