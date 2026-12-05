module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2410_09214.CauchyFluxBasic
public import Papers.arxiv_2410_09214.CubeSkeleton
public import Papers.arxiv_2410_09214.LevelDisintegration
import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Level-Set Disintegration of Collar Limits and Hausdorff Area Bounds for Cauchy Fluxes

This module formalizes Section 7.1 (Lemma 7.4 and Remark 7.5) of Gui-Qiang G. Chen, Christopher
Irving, and Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy
Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Parallel-set semigroup, exterior collars, and half-spaces** (Lemma 7.4, lines 2670–2749):
  `frontierDist_parallelSet`, `parallelSet_parallelSet`, `parallelSet_inter`,
  `infEDist_frontier_compl_closure`, `openCollar_compl_closure_eq`, `collarLimInf_compl_closure_eq`,
  `collarLimSup_compl_closure_eq`, `parallelSet_neg_parallelSet_sdiff_closure_subset`,
  `frontierDist_coordHalfSpacePos`, `frontierDist_coordHalfSpaceNeg`,
  `parallelSet_coordHalfSpacePos`, `parallelSet_coordHalfSpaceNeg`,
  `compl_closure_parallelSet_coordHalfSpacePos`, `exteriorCollar_parallelSet_coordHalfSpacePos_eq`.
- **Level-set disintegration of collar weak-* limits** (`\label{lem:disint_flux}`, lines 2670–2749):
  `mem_globalStrongAdaptedOpenClass_of_tendstoWeakStarOn`,
  `mem_strongAdaptedOpenClass_of_tendstoWeakStarOn`,
  `ae_tendstoWeakStarOn_parallelSet_of_disintegration`, `exists_ae_collarWeakStarLimit_parallelSet`,
  `ae_tendstoWeakStarOn_coordHalfSpace`, `exists_complement_collarWeakStarLimit_ne_slice`.
- **Hausdorff area bounds** (Remark 7.5, `\label{rem:eta_bound_lp}`, lines 2751–2768):
  `abs_cauchyFlux_le_setIntegral_hausdorff`,
  `ae_abs_cauchyFlux_parallelSet_le_setIntegral_hausdorff`.

## Formalization notes

- In Lemma 7.4 (`arXiv:2410.09214v1`, Section 7.1, lines 2688 and 2746, `\label{lem:disint_flux}`),
  the proof identifies the exterior collar of $\overline{U^t}$ with
  $U^{t-\varepsilon} \setminus \overline{U^t}$. In general, the open $\varepsilon$-collar of
  $(\overline{U^t})^{\mathrm{c}}$ equals $(U^t)^{-\varepsilon} \setminus \overline{U^t} \subseteq
  U^{t-\varepsilon} \setminus \overline{U^t}$ (`parallelSet_neg_parallelSet_sdiff_closure_subset`),
  with equality for half-spaces (`exteriorCollar_parallelSet_coordHalfSpacePos_eq`). For a.e.
  $t > 0$, $(\overline{U^t})^{\mathrm{c}} \in \widetilde{\mathcal{O}}_\mu$ and every collar weak-*
  limit $\nu$ of $(\overline{U^t})^{\mathrm{c}}$ satisfies $\nu \le \mu_t$
  (`exists_ae_collarWeakStarLimit_parallelSet`), with strict inequality witnessed on a square
  diagonal by `exists_complement_collarWeakStarLimit_ne_slice`.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal Topology MeasureTheory CompactlySupported

local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Parallel-set semigroup, exterior collar geometry, and coordinate half-spaces -/

section ParallelSetAndExteriorCollar

variable {n : ℕ}

private lemma nonempty_frontier_of_nonempty_of_ne_univ {U : Set (Euc (Fin n))}
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) : (frontier U).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun hfr ↦
    (isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hfr)).elim hU_ne.ne_empty hU_univ

/-- For an open set `U ≠ Set.univ`, `0 < t`, and `x ∈ parallelSet U t`, the boundary distance to
`parallelSet U t` satisfies `frontierDist (parallelSet U t) x = frontierDist U x - t`. -/
theorem frontierDist_parallelSet {U : Set (Euc (Fin n))} (hU : IsOpen U) (hU_univ : U ≠ Set.univ)
    {t : ℝ} (ht : 0 < t) {x : Euc (Fin n)} (hx : x ∈ parallelSet U t) :
    frontierDist (parallelSet U t) x = frontierDist U x - t := by
  have hxU : x ∈ U := parallelSet_subset_self U ht.le hx
  have hfrU := nonempty_frontier_of_nonempty_of_ne_univ ⟨x, hxU⟩ hU_univ
  have hpar_univ : parallelSet U t ≠ Set.univ := fun heq ↦
    hU_univ (Set.eq_univ_of_univ_subset (heq ▸ parallelSet_subset_self U ht.le))
  have hfrUt := nonempty_frontier_of_nonempty_of_ne_univ ⟨x, hx⟩ hpar_univ
  apply le_antisymm
  · suffices ∀ y ∈ frontier U, frontierDist (parallelSet U t) x + t ≤ dist x y by
      linarith [(Metric.le_infDist hfrU).mpr this, frontierDist_def U x]
    intro y hy; let γ : ℝ → Euc (Fin n) := AffineMap.lineMap x y
    have hγ_cont : Continuous γ := AffineMap.lineMap_continuous
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | γ s ∉ parallelSet U t}
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter ((isOpen_parallelSet hU t).isClosed_compl.preimage hγ_cont)
    have hy_notU : y ∉ U := fun hyU ↦ hy.2 (hU.interior_eq.symm ▸ hyU)
    have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, fun hmem ↦
      hy_notU (parallelSet_subset_self U ht.le (by simpa [γ] using hmem))⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S; have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem ⟨1, h1S⟩ hS_bdd
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun h0 ↦
      hs₀_mem.2 (by simpa [γ, ← h0] using hx)
    have hγ_cl : γ s₀ ∈ closure (parallelSet U t) := Metric.mem_closure_iff.mpr fun r hr ↦ by
      obtain ⟨δ, hδ, hseg⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt r hr
      let m := min (s₀ / 2) (δ / 2); have hm_pos : 0 < m := lt_min (half_pos hs₀_pos) (half_pos hδ)
      have hs_lt : s₀ - m < s₀ := sub_lt_self s₀ hm_pos
      refine ⟨γ (s₀ - m), by_contra fun hn ↦ notMem_of_lt_csInf hs_lt hS_bdd
        ⟨⟨by linarith [min_le_left (s₀ / 2) (δ / 2)], hs_lt.le.trans hs₀_mem.1.2⟩, hn⟩, ?_⟩
      rw [dist_comm]; exact hseg <| by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hm_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hγ_fr : γ s₀ ∈ frontier (parallelSet U t) :=
      (isOpen_parallelSet hU t).frontier_eq.symm ▸ ⟨hγ_cl, hs₀_mem.2⟩
    have hd_s₀ := (frontier_parallelSet_subset_levelSet hU ⟨x, hxU⟩ hU_univ ht hγ_fr).2
    have hdist_left : dist x (γ s₀) = s₀ * dist x y := by
      simp only [γ, AffineMap.lineMap_apply_module, dist_eq_norm]
      rw [show x - ((1 - s₀) • x + s₀ • y) = s₀ • (x - y) by module, norm_smul,
        Real.norm_of_nonneg hs₀_pos.le]
    have hdist_right : dist (γ s₀) y = (1 - s₀) * dist x y := by
      simp only [γ, AffineMap.lineMap_apply_module, dist_eq_norm]
      rw [show ((1 - s₀) • x + s₀ • y) - y = (1 - s₀) • (x - y) by module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hs₀_mem.1.2)]
    have hle₁ := (frontierDist_def _ x).trans_le (Metric.infDist_le_dist_of_mem hγ_fr)
    have hle₂ : t ≤ dist (γ s₀) y :=
      hd_s₀ ▸ (frontierDist_def U (γ s₀)).trans_le (Metric.infDist_le_dist_of_mem hy)
    nlinarith
  · rw [frontierDist_def (parallelSet U t) x, Metric.le_infDist hfrUt]; intro z hz
    have hdz := (frontier_parallelSet_subset_levelSet hU ⟨x, hxU⟩ hU_univ ht hz).2
    have hlip := (lipschitzWith_frontierDist U).dist_le_mul x z
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    linarith [le_abs_self (frontierDist U x - frontierDist U z), hdz]

/-- **Semigroup property of interior parallel sets**: for any open set `U ⊆ ℝ^n` and `0 < t`,
`0 < ε`, `parallelSet (parallelSet U t) ε = parallelSet U (t + ε)`. -/
theorem parallelSet_parallelSet {U : Set (Euc (Fin n))} (hU : IsOpen U) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) : parallelSet (parallelSet U t) ε = parallelSet U (t + ε) := by
  by_cases hU_univ : U = Set.univ; · simp [hU_univ]
  by_cases hUt_emp : parallelSet U t = ∅
  · rw [hUt_emp, parallelSet_empty]
    exact (Set.subset_empty_iff.mp (hUt_emp ▸ parallelSet_antitone U (by linarith))).symm
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hUt_emp
  have hfrU := nonempty_frontier_of_nonempty_of_ne_univ ⟨x₀, parallelSet_subset_self U ht.le hx₀⟩
    hU_univ
  have hpar_univ : parallelSet U t ≠ Set.univ := fun heq ↦
    hU_univ (Set.eq_univ_of_univ_subset (heq ▸ parallelSet_subset_self U ht.le))
  have hfrUt := nonempty_frontier_of_nonempty_of_ne_univ ⟨x₀, hx₀⟩ hpar_univ
  ext x; rw [parallelSet_eq_setOf_frontierDist_gt hε hfrUt,
    parallelSet_eq_setOf_frontierDist_gt (add_pos ht hε) hfrU]; simp only [Set.mem_sep_iff]
  refine ⟨fun ⟨hxUt, hgt⟩ ↦ ?_, fun ⟨hxU, hgt⟩ ↦ ?_⟩
  · rw [frontierDist_parallelSet hU hU_univ ht hxUt] at hgt
    exact ⟨parallelSet_subset_self U ht.le hxUt, by linarith⟩
  · have hxUt : x ∈ parallelSet U t :=
      (parallelSet_eq_setOf_frontierDist_gt ht hfrU).symm ▸ ⟨hxU, by linarith⟩
    exact ⟨hxUt, by rw [frontierDist_parallelSet hU hU_univ ht hxUt]; linarith⟩

/-- Interior `r`-parallel sets commute with binary intersections of open sets for `0 < r`. -/
theorem parallelSet_inter {A B : Set (Euc (Fin n))} (hA : IsOpen A) (hB : IsOpen B)
    {r : ℝ} (hr : 0 < r) : parallelSet (A ∩ B) r = parallelSet A r ∩ parallelSet B r := by
  ext x; simp only [parallelSet_of_pos _ hr, Set.mem_sep_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨⟨hxA, hxB⟩, hd⟩ ↦ ?_, fun ⟨⟨hxA, hdA⟩, ⟨hxB, hdB⟩⟩ ↦ ⟨⟨hxA, hxB⟩, ?_⟩⟩ <;>
    rw [infEDist_frontier_eq_infEDist_compl (hA.inter hB) ⟨hxA, hxB⟩, Set.compl_inter,
      Metric.infEDist_union, lt_min_iff, ← infEDist_frontier_eq_infEDist_compl hA hxA,
      ← infEDist_frontier_eq_infEDist_compl hB hxB] at *
  · exact ⟨⟨hxA, hd.1⟩, ⟨hxB, hd.2⟩⟩
  · exact ⟨hdA, hdB⟩

/-- For `x ∈ (closure V)ᶜ`, `Metric.infEDist x (frontier (closure V)ᶜ) = Metric.infEDist x V`. -/
theorem infEDist_frontier_compl_closure {V : Set (Euc (Fin n))} {x : Euc (Fin n)}
    (hx : x ∈ (closure V)ᶜ) : Metric.infEDist x (frontier (closure V)ᶜ) = Metric.infEDist x V := by
  rw [infEDist_frontier_eq_infEDist_compl isClosed_closure.isOpen_compl hx, compl_compl,
    Metric.infEDist_closure]

/-- Open `ε`-collar of `(closure V)ᶜ` equals `parallelSet V (-ε) \ closure V` (`0 < ε`). -/
theorem openCollar_compl_closure_eq (V : Set (Euc (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    {x ∈ (closure V)ᶜ | Metric.infEDist x (frontier (closure V)ᶜ) < ENNReal.ofReal ε} =
      parallelSet V (-ε) \ closure V := by
  ext x; rw [parallelSet_of_neg V (neg_lt_zero.mpr hε), neg_neg, Set.mem_sep_iff, Set.mem_sdiff,
    Set.mem_compl_iff, Metric.mem_thickening_iff_infEDist_lt]
  exact ⟨fun ⟨hxnot, hlt⟩ ↦ ⟨infEDist_frontier_compl_closure hxnot ▸ hlt, hxnot⟩,
    fun ⟨hlt, hxnot⟩ ↦ ⟨hxnot, (infEDist_frontier_compl_closure hxnot).symm ▸ hlt⟩⟩

/-- Exterior-collar formula for `collarLimInf μ (closure V)ᶜ`. -/
theorem collarLimInf_compl_closure_eq (μ : Measure (Euc (Fin n))) (V : Set (Euc (Fin n))) :
    collarLimInf μ (closure V)ᶜ = Filter.liminf
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ (parallelSet V (-ε) \ closure V)) (𝓝[>] 0) :=
  (collarLimInf_def μ _).trans <| Filter.liminf_congr (eventually_nhdsWithin_iff.mpr
    (Eventually.of_forall fun _ hε ↦ by rw [openCollar_compl_closure_eq V hε]))

/-- Exterior-collar formula for `collarLimSup μ (closure V)ᶜ`. -/
theorem collarLimSup_compl_closure_eq (μ : Measure (Euc (Fin n))) (V : Set (Euc (Fin n))) :
    collarLimSup μ (closure V)ᶜ = Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ (parallelSet V (-ε) \ closure V)) (𝓝[>] 0) :=
  (collarLimSup_def μ _).trans <| Filter.limsup_congr (eventually_nhdsWithin_iff.mpr
    (Eventually.of_forall fun _ hε ↦ by rw [openCollar_compl_closure_eq V hε]))

private lemma ball_frontierDist_subset_open {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_univ : U ≠ Set.univ) {z : Euc (Fin n)} (hz : z ∈ U) :
    Metric.ball z (frontierDist U z) ⊆ U := by
  classical
  have hfr := nonempty_frontier_of_nonempty_of_ne_univ ⟨z, hz⟩ hU_univ
  have hr : 0 < frontierDist U z := frontierDist_pos_of_mem_open hU hfr hz
  have hcov : Metric.ball z (frontierDist U z) ⊆ U ∪ (closure U)ᶜ := fun x hx ↦
    if hxU : x ∈ U then Or.inl hxU else Or.inr fun hxcl ↦ by
      have hxfr : x ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hxcl, hxU⟩
      linarith [Metric.mem_ball.mp hx, dist_comm x z,
        (frontierDist_def U z).trans_le (Metric.infDist_le_dist_of_mem hxfr)]
  exact (convex_ball z (frontierDist U z)).isPreconnected.subset_left_of_subset_union hU
    isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr fun _ hxU hxnot ↦ hxnot (subset_closure hxU)) hcov
    ⟨z, Metric.mem_ball_self hr, hz⟩

/-- **Inclusion of exterior parallel-set collars into level-set collars** (`0 < ε < t`). -/
theorem parallelSet_neg_parallelSet_sdiff_closure_subset {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {t ε : ℝ} (hε : 0 < ε) (hεt : ε < t) :
    parallelSet (parallelSet U t) (-ε) \ closure (parallelSet U t) ⊆
      parallelSet U (t - ε) \ closure (parallelSet U t) := by
  have ht : 0 < t := hε.trans hεt
  rintro x ⟨hx_thick, hx_not_cl⟩
  by_cases hU_univ : U = Set.univ; · simp [hU_univ] at hx_not_cl
  rw [parallelSet_of_neg _ (neg_lt_zero.mpr hε), neg_neg, Metric.mem_thickening_iff] at hx_thick
  obtain ⟨z, hzUt, hxz⟩ := hx_thick
  have hzU : z ∈ U := parallelSet_subset_self U ht.le hzUt
  have hfrU := nonempty_frontier_of_nonempty_of_ne_univ ⟨z, hzU⟩ hU_univ
  have hdz : t < frontierDist U z := ((parallelSet_eq_setOf_frontierDist_gt ht hfrU) ▸ hzUt).2
  have hxU : x ∈ U := ball_frontierDist_subset_open hU hU_univ hzU
    (Metric.mem_ball.mpr (hxz.trans (hεt.trans hdz)))
  have hlip := (lipschitzWith_frontierDist U).dist_le_mul z x
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  refine ⟨(parallelSet_eq_setOf_frontierDist_gt (sub_pos.mpr hεt) hfrU).symm ▸ ⟨hxU, ?_⟩, hx_not_cl⟩
  linarith [le_abs_self (frontierDist U z - frontierDist U x), dist_comm x z]

private lemma closedCollar_compl_closure_parallelSet_subset {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {t ε r : ℝ} (hε : 0 < ε) (hr : 1 < r) (hrε : r * ε < t) :
    (closure (parallelSet U t))ᶜ \ closure (parallelSet (closure (parallelSet U t))ᶜ ε) ⊆
      parallelSet U (t - r * ε) \ closure (parallelSet U t) := by
  let W : Set (Euc (Fin n)) := (closure (parallelSet U t))ᶜ
  have hr_pos : 0 < r * ε := mul_pos (zero_lt_one.trans hr) hε
  intro x ⟨hxW, hx_not_cl⟩
  have hle : Metric.infEDist x (frontier W) ≤ ENNReal.ofReal ε := by
    by_contra! hgt; exact hx_not_cl (subset_closure ((parallelSet_of_pos W hε).symm ▸ ⟨hxW, hgt⟩))
  have hlt := hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (lt_mul_of_one_lt_left hε hr))
  exact parallelSet_neg_parallelSet_sdiff_closure_subset hU hr_pos hrε
    ((openCollar_compl_closure_eq (parallelSet U t) hr_pos) ▸ ⟨hxW, hlt⟩)

/-- Distance to the boundary of `coordHalfSpacePos i a` equals `|x i - a|`. -/
@[simp] theorem frontierDist_coordHalfSpacePos (i : Fin n) (a : ℝ) (x : Euc (Fin n)) :
    frontierDist (coordHalfSpacePos i a) x = |x i - a| := by
  rw [frontierDist_def, frontier_coordHalfSpacePos]
  let p : Euc (Fin n) := x + (a - x i) • EuclideanSpace.single i 1
  have hp : p ∈ coordHyperplane i a := by rw [mem_coordHyperplane]; simp [p]
  have hdist_p : dist x p = |x i - a| := by
    rw [dist_eq_norm, show x - p = (x i - a) • EuclideanSpace.single i 1 by dsimp [p]; module,
      norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hp).trans_eq hdist_p)
    ((Metric.le_infDist ⟨p, hp⟩).mpr fun y hy ↦ ?_)
  rw [mem_coordHyperplane] at hy
  exact (by rw [PiLp.sub_apply, hy, Real.norm_eq_abs] : |x i - a| = ‖(x - y) i‖).trans_le
    ((PiLp.norm_apply_le (x - y) i).trans_eq (dist_eq_norm x y).symm)

/-- Distance to the boundary of `coordHalfSpaceNeg i a` equals `|x i - a|`. -/
@[simp] theorem frontierDist_coordHalfSpaceNeg (i : Fin n) (a : ℝ) (x : Euc (Fin n)) :
    frontierDist (coordHalfSpaceNeg i a) x = |x i - a| := by
  rw [frontierDist_def, frontier_coordHalfSpaceNeg, ← frontier_coordHalfSpacePos,
    ← frontierDist_def, frontierDist_coordHalfSpacePos]

/-- `parallelSet (coordHalfSpacePos i a) ε = coordHalfSpacePos i (a + ε)`. -/
@[simp] theorem parallelSet_coordHalfSpacePos (i : Fin n) (a ε : ℝ) :
    parallelSet (coordHalfSpacePos i a) ε = coordHalfSpacePos i (a + ε) := by
  let e : Euc (Fin n) := EuclideanSpace.single i 1
  have hfr : (frontier (coordHalfSpacePos i a)).Nonempty :=
    ⟨a • e, by rw [frontier_coordHalfSpacePos, mem_coordHyperplane]; simp [e]⟩
  rcases lt_trichotomy 0 ε with hpos | rfl | hneg
  · rw [parallelSet_eq_setOf_frontierDist_gt hpos hfr]; ext x
    simp only [mem_coordHalfSpacePos, frontierDist_coordHalfSpacePos]
    exact ⟨fun ⟨h1, h2⟩ ↦ by rwa [abs_of_pos (sub_pos.mpr h1), lt_sub_iff_add_lt'] at h2,
      fun h ↦ ⟨by linarith, by rw [abs_of_pos (by linarith)]; linarith⟩⟩
  · simp
  · rw [parallelSet_of_neg _ hneg]; ext x; rw [Metric.mem_thickening_iff, mem_coordHalfSpacePos]
    refine ⟨fun ⟨z, hz, hxz⟩ ↦ ?_, fun hx ↦ ?_⟩
    · linarith [mem_coordHalfSpacePos.mp hz, (abs_lt.mp ((by
        simpa [PiLp.sub_apply, Real.norm_eq_abs, dist_eq_norm] using
          PiLp.norm_apply_le (x - z) i : |x i - z i| ≤ dist x z).trans_lt hxz)).1]
    · let s : ℝ := -ε - min ((-ε) / 2) ((x i - (a + ε)) / 2)
      have hs : 0 < s := sub_pos.mpr ((min_le_left _ _).trans_lt (by linarith))
      refine ⟨x + s • e, mem_coordHalfSpacePos.mpr ?_, ?_⟩
      · have : (x + s • e) i = x i + s := by simp [e]
        linarith [min_le_right ((-ε) / 2) ((x i - (a + ε)) / 2)]
      · rw [dist_eq_norm, show x - (x + s • e) = -(s • e) by abel, norm_neg, norm_smul,
          PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hs.le]
        linarith [lt_min (show 0 < (-ε) / 2 by linarith) (show 0 < (x i - (a + ε)) / 2 by linarith)]

/-- `parallelSet (coordHalfSpaceNeg i a) ε = coordHalfSpaceNeg i (a - ε)`. -/
@[simp] theorem parallelSet_coordHalfSpaceNeg (i : Fin n) (a ε : ℝ) :
    parallelSet (coordHalfSpaceNeg i a) ε = coordHalfSpaceNeg i (a - ε) := by
  have hfr : (frontier (coordHalfSpaceNeg i a)).Nonempty := ⟨a • EuclideanSpace.single i 1,
    by rw [frontier_coordHalfSpaceNeg, mem_coordHyperplane]; simp⟩
  rcases lt_trichotomy 0 ε with hpos | rfl | hneg
  · rw [parallelSet_eq_setOf_frontierDist_gt hpos hfr]; ext x
    simp only [mem_coordHalfSpaceNeg, frontierDist_coordHalfSpaceNeg]
    exact ⟨fun ⟨h1, h2⟩ ↦ by rw [abs_of_neg (sub_neg.mpr h1)] at h2; linarith,
      fun h ↦ ⟨by linarith, by rw [abs_of_neg (by linarith)]; linarith⟩⟩
  · simp
  · ext x; have hpos := Set.ext_iff.mp (parallelSet_coordHalfSpacePos i (-a) ε) (-x)
    simp only [parallelSet_of_neg _ hneg, Metric.mem_thickening_iff, mem_coordHalfSpacePos,
      mem_coordHalfSpaceNeg, PiLp.neg_apply] at hpos ⊢
    exact ⟨fun ⟨z, hz, hd⟩ ↦ by
        linarith [hpos.mp ⟨-z, by simp; linarith, by simpa [dist_neg_neg] using hd⟩],
      fun hx ↦ let ⟨z, hz, hd⟩ := hpos.mpr (by linarith);
        ⟨-z, by simp at hz ⊢; linarith, by rw [dist_eq_norm, ← norm_neg]; simpa [dist_eq_norm,
          sub_eq_add_neg, add_comm] using hd⟩⟩

/-- `(closure (parallelSet (coordHalfSpacePos i a) t))ᶜ = coordHalfSpaceNeg i (a + t)`. -/
theorem compl_closure_parallelSet_coordHalfSpacePos (i : Fin n) (a t : ℝ) :
    (closure (parallelSet (coordHalfSpacePos i a) t))ᶜ = coordHalfSpaceNeg i (a + t) := by
  rw [parallelSet_coordHalfSpacePos, compl_closure_coordHalfSpacePos]

/-- Exact equality between the exterior collar of `parallelSet (coordHalfSpacePos i a) t` and the
level-set collar `parallelSet (coordHalfSpacePos i a) (t - ε) \ closure (...)`. -/
theorem exteriorCollar_parallelSet_coordHalfSpacePos_eq (i : Fin n) (a t ε : ℝ) :
    (closure (parallelSet (coordHalfSpacePos i a) t))ᶜ \
        closure (parallelSet (closure (parallelSet (coordHalfSpacePos i a) t))ᶜ ε) =
      parallelSet (coordHalfSpacePos i a) (t - ε) \
        closure (parallelSet (coordHalfSpacePos i a) t) := by
  rw [compl_closure_parallelSet_coordHalfSpacePos, parallelSet_coordHalfSpaceNeg,
    parallelSet_coordHalfSpacePos, parallelSet_coordHalfSpacePos,
    closure_coordHalfSpaceNeg, closure_coordHalfSpacePos]
  ext x; rw [Set.mem_sdiff, Set.mem_sdiff, mem_coordHalfSpaceNeg, mem_coordHalfSpacePos]
  change (x i < a + t ∧ ¬ (x i ≤ a + t - ε)) ↔ (a + (t - ε) < x i ∧ ¬ (a + t ≤ x i))
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

end ParallelSetAndExteriorCollar

/-! ### 2. Level-set disintegration of collar weak-* limits -/

section DisintegrationOfCollarLimits

variable {n : ℕ}

private lemma tendsto_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul c :
      Tendsto (fun ε : ℝ ↦ c * ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hε ↦ mul_pos hc hε))

private lemma ae_tendsto_one_sided_average {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in Set.Ioo t (t + ε), f s ∂volume) (𝓝[>] 0) (𝓝 (f t)) ∧
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in Set.Ioo (t - ε) t, f s ∂volume) (𝓝[>] 0) (𝓝 (f t)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure ℝ))
    hf.locallyIntegrable 1] with t ht
  let δ : ℝ → ℝ := fun ε ↦ 2⁻¹ * ε
  have hδ : Tendsto δ (𝓝[>] 0) (𝓝[>] 0) := tendsto_mul_nhdsGT (by positivity)
  have hside (w a b : ℝ → ℝ) (hmem : ∀ ε > 0, t ∈ Metric.closedBall (w ε) (1 * δ ε))
      (hcb : ∀ ε > 0, Metric.closedBall (w ε) (δ ε) = Set.Icc (a ε) (b ε))
      (hlen : ∀ ε > 0, b ε - a ε = ε) :
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in Set.Ioo (a ε) (b ε), f s ∂volume) (𝓝[>] 0) (𝓝 (f t)) :=
    (ht w δ hδ (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hmem))).congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε (hε : 0 < ε) ↦ by
        rw [hcb ε hε, MeasureTheory.setAverage_eq, Real.volume_real_Icc_of_le
          (by linarith [hlen ε hε]), hlen ε hε, MeasureTheory.integral_Icc_eq_integral_Ioo,
          smul_eq_mul]))
  exact ⟨hside (fun ε ↦ t + ε / 2) (fun _ ↦ t) (fun ε ↦ t + ε)
      (fun ε hε ↦ by rw [Metric.mem_closedBall, Real.dist_eq, show t - (t + ε / 2) = -(ε / 2) by
        ring, abs_neg, abs_of_pos (half_pos hε)]; dsimp [δ]; linarith)
      (fun ε _ ↦ by rw [Real.closedBall_eq_Icc]; congr 1 <;> (dsimp [δ]; ring)) (fun _ _ ↦ by ring),
    hside (fun ε ↦ t - ε / 2) (fun ε ↦ t - ε) (fun _ ↦ t)
      (fun ε hε ↦ by rw [Metric.mem_closedBall, Real.dist_eq, show t - (t - ε / 2) = ε / 2 by ring,
        abs_of_pos (half_pos hε)]; dsimp [δ]; linarith)
      (fun ε _ ↦ by rw [Real.closedBall_eq_Icc]; congr 1 <;> (dsimp [δ]; ring)) (fun _ _ ↦ by ring)⟩

private lemma ae_tendsto_singular_div_zero (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν_sing : ν ⟂ₘ (volume : Measure ℝ)) : ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * ν.real (Set.Ioo (t - 2 * ε) (t + 2 * ε))) (𝓝[>] 0) (𝓝 0) := by
  have hsp := (realSingularMeasurePart_eq_singularPart volume ν).trans
    (Measure.singularPart_eq_self.mpr hν_sing)
  filter_upwards [ae_tendsto_realSingularMeasurePart_Ioo_div_zero ν] with t ht; rw [hsp] at ht
  have hmul := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ht.comp (tendsto_mul_nhdsGT (c := 2) two_pos))).const_mul (4 : ℝ)
  simp only [ENNReal.toReal_zero, Function.comp_def, mul_zero] at hmul
  refine hmul.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε (hε : 0 < ε) ↦ ?_))
  dsimp only
  have hlen : (volume : Measure ℝ) (Set.Ioo (t - 2 * ε) (t + 2 * ε)) = ENNReal.ofReal (4 * ε) := by
    rw [Real.volume_Ioo]; congr 1; ring
  rw [hlen, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), measureReal_def]; field_simp

private lemma collar_integral_approx_of_disintegration {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) {μ₀ : Measure (Euc (Fin n))} [IsFiniteMeasure μ₀]
    {τSing : Measure ℝ} {μAc μSing : ℝ → Measure (Euc (Fin n))}
    (hfin : ∀ r, IsFiniteMeasure (μAc r) ∧ IsFiniteMeasure (μSing r))
    (hmeas : ∀ B, MeasurableSet B → Measurable (fun r ↦ μAc r B) ∧ Measurable (fun r ↦ μSing r B))
    (hconc : ∀ r > 0, IsMeasureConcentratedOn (μAc r) {x ∈ U | frontierDist U x = r} ∧
      IsMeasureConcentratedOn (μSing r) {x ∈ U | frontierDist U x = r})
    (hset : ∀ B, MeasurableSet B →
      μ₀ B = ∫⁻ r in Set.Ioi 0, μAc r B ∂volume + ∫⁻ r in Set.Ioi 0, μSing r B ∂τSing)
    (hint : ∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x ∈ U, |φ x| ≤ C) →
      ∫ x in U, φ x ∂μ₀ = ∫ r in Set.Ioi 0, (∫ x, φ x ∂(μAc r)) ∂volume +
        ∫ r in Set.Ioi 0, (∫ x, φ x ∂(μSing r)) ∂τSing)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {φ : Euc (Fin n) → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hφ_bdd : ∀ x, |φ x| ≤ M) :
    |∫ x in parallelSet U a \ closure (parallelSet U b), φ x ∂μ₀ -
        ∫ r in Set.Ioo a b, (∫ x, φ x ∂(μAc r)) ∂volume| ≤
      M * ((τSing.restrict (Set.Ioi 0)).withDensity (fun r ↦ μSing r Set.univ)).real
        (Set.Ioc a b) := by
  let A : Set (Euc (Fin n)) := parallelSet U a \ closure (parallelSet U b)
  have hA_sub_U : A ⊆ U := Set.sdiff_subset.trans (parallelSet_subset_self U ha.le)
  have hA_meas : MeasurableSet A := ((isOpen_parallelSet hU a).sdiff isClosed_closure).measurableSet
  have hIoo_sub := setOf_frontierDist_Ioo_subset_parallelSet_diff_closure hU hU_ne hU_univ ha hab
  have hA_sub_Ioc := parallelSet_diff_closure_subset_setOf_frontierDist_Ioc hU hU_ne hU_univ ha hab
  let ψ : Euc (Fin n) → ℝ := A.indicator φ
  have hψ_bdd : ∀ x, |ψ x| ≤ M := fun x ↦ by by_cases hx : x ∈ A <;> simp [ψ, hx, hφ_bdd x, hM_nn]
  have hzero_out {r : ℝ} {ρ : Measure (Euc (Fin n))} (hr_out : r ∉ Set.Ioc a b)
      (hρ : IsMeasureConcentratedOn ρ {x ∈ U | frontierDist U x = r}) : ∫ x, ψ x ∂ρ = 0 :=
    integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.mp
      (isMeasureConcentratedOn_iff.mp hρ)).mono fun x hxnot ↦ by
        have hxL : x ∈ {y ∈ U | frontierDist U y = r} := by_contra fun hn ↦ hxnot hn
        simp [ψ, show x ∉ A from fun hxA ↦ hr_out ⟨hxL.2 ▸ (hA_sub_Ioc hxA).2.1,
          hxL.2 ▸ (hA_sub_Ioc hxA).2.2⟩])
  have hway := hint ψ (hφ.indicator hA_meas) ⟨M, fun x _ ↦ hψ_bdd x⟩
  rw [integral_indicator hA_meas, Measure.restrict_restrict_of_subset hA_sub_U] at hway
  have hac_eq : ∫ r in Set.Ioi 0, (∫ x, ψ x ∂(μAc r)) ∂volume =
      ∫ r in Set.Ioo a b, (∫ x, φ x ∂(μAc r)) ∂volume := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ((Ioo_ae_eq_Ioc (a := a) (b := b)).mono fun r hr_eq ↦ ?_)
    by_cases hr_Ioo : r ∈ Set.Ioo a b
    · have hr_pos : 0 < r := ha.trans hr_Ioo.1
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr_pos), Set.indicator_of_mem hr_Ioo]
      refine integral_congr_ae ((measure_eq_zero_iff_ae_notMem.mp
        (isMeasureConcentratedOn_iff.mp (hconc r hr_pos).1)).mono fun x hxnot ↦ ?_)
      have hxL : x ∈ {y ∈ U | frontierDist U y = r} := by_contra fun hn ↦ hxnot hn
      exact Set.indicator_of_mem (hIoo_sub ⟨hxL.1, hxL.2.symm ▸ hr_Ioo.1, hxL.2.symm ▸ hr_Ioo.2⟩) φ
    · rw [Set.indicator_of_notMem hr_Ioo]
      by_cases hr_pos : 0 < r
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr_pos)]
        exact hzero_out (fun hm ↦ hr_Ioo (hr_eq.mpr hm)) (hconc r hr_pos).1
      · simp [Set.mem_Ioi, hr_pos]
  have hdiff : ∫ x in A, φ x ∂μ₀ - ∫ r in Set.Ioo a b, (∫ x, φ x ∂(μAc r)) ∂volume =
      ∫ r in Set.Ioi 0, (∫ x, ψ x ∂(μSing r)) ∂τSing := by linarith [hac_eq ▸ hway]
  let νSing : Measure ℝ := (τSing.restrict (Set.Ioi 0)).withDensity (fun r ↦ μSing r Set.univ)
  have hν_lt_top : νSing (Set.Ioc a b) < ⊤ := (measure_mono (Set.subset_univ _)).trans_lt <| by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    exact (le_add_self.trans_eq (hset Set.univ .univ).symm).trans_lt (measure_lt_top _ _)
  have hen_le : ‖∫ r in Set.Ioi 0, (∫ x, ψ x ∂(μSing r)) ∂τSing‖ₑ ≤
      ENNReal.ofReal M * νSing (Set.Ioc a b) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_mono' measurableSet_Ioi
      (g := (Set.Ioc a b).indicator fun s ↦ ENNReal.ofReal M * μSing s Set.univ)
      fun r (hr : 0 < r) ↦ ?_).trans_eq ?_)
    · by_cases hr_Ioc : r ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hr_Ioc, Real.eNorm_eq_ofReal_abs]; let _ := (hfin r).2
        have hb : |∫ x, ψ x ∂(μSing r)| ≤ M * (μSing r).real Set.univ := by
          simpa [Real.norm_eq_abs, Measure.real, mul_comm] using norm_integral_le_of_norm_le_const
            (μ := μSing r) (ae_of_all _ fun x ↦ (Real.norm_eq_abs (ψ x)).trans_le (hψ_bdd x))
        exact (ENNReal.ofReal_le_ofReal hb).trans_eq (by rw [ENNReal.ofReal_mul hM_nn, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top (μSing r) Set.univ)])
      · simp [Set.indicator_of_notMem hr_Ioc, hzero_out hr_Ioc (hconc r hr).2]
    · rw [lintegral_indicator measurableSet_Ioc,
        lintegral_const_mul _ (hmeas Set.univ MeasurableSet.univ).2,
        withDensity_apply _ measurableSet_Ioc]
  rw [hdiff]
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν_lt_top).ne hen_le
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hM_nn] at htoReal

private lemma slice_integral_integrable_on_Ioi {μ₀ : Measure (Euc (Fin n))} [IsFiniteMeasure μ₀]
    {τSing : Measure ℝ} {μAc μSing : ℝ → Measure (Euc (Fin n))}
    (hfin : ∀ r, IsFiniteMeasure (μAc r) ∧ IsFiniteMeasure (μSing r))
    (hmeas : ∀ B, MeasurableSet B → Measurable (fun r ↦ μAc r B) ∧ Measurable (fun r ↦ μSing r B))
    (hset : ∀ B, MeasurableSet B →
      μ₀ B = ∫⁻ r in Set.Ioi 0, μAc r B ∂volume + ∫⁻ r in Set.Ioi 0, μSing r B ∂τSing)
    {φ : Euc (Fin n) → ℝ} (hφ : Measurable φ) {M : ℝ} (hM_nn : 0 ≤ M) (hφ_bdd : ∀ x, |φ x| ≤ M) :
    Integrable (Set.Ioi (0 : ℝ) |>.indicator fun r ↦ ∫ x, φ x ∂(μAc r)) volume := by
  let κ : ProbabilityTheory.Kernel ℝ (Euc (Fin n)) :=
    ⟨μAc, Measure.measurable_of_measurable_coe _ fun B hB ↦ (hmeas B hB).1⟩
  have hg_meas : Measurable fun r ↦ ∫ x, φ x ∂(μAc r) :=
    (hφ.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hmass_lint : ∫⁻ r in Set.Ioi 0, μAc r Set.univ ∂volume < ⊤ :=
    (le_self_add.trans_eq (hset Set.univ MeasurableSet.univ).symm).trans_lt (measure_lt_top μ₀ _)
  refine ⟨(hg_meas.indicator measurableSet_Ioi).aestronglyMeasurable, ?_⟩
  refine ((lintegral_mono (g := (Set.Ioi (0 : ℝ)).indicator fun s ↦
      ENNReal.ofReal M * μAc s Set.univ) fun r ↦ ?_).trans_eq ?_).trans_lt
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := M)) hmass_lint)
  · by_cases hr : 0 < r
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr), Set.indicator_of_mem (Set.mem_Ioi.mpr hr),
        Real.eNorm_eq_ofReal_abs]; let _ := (hfin r).1
      have hnorm_le : |∫ x, φ x ∂(μAc r)| ≤ M * (μAc r).real Set.univ := by
        simpa [Real.norm_eq_abs, Measure.real, mul_comm] using norm_integral_le_of_norm_le_const
          (μ := μAc r) (ae_of_all _ fun x ↦ (Real.norm_eq_abs (φ x)).trans_le (hφ_bdd x))
      exact (ENNReal.ofReal_le_ofReal hnorm_le).trans_eq (by rw [ENNReal.ofReal_mul hM_nn,
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top (μAc r) Set.univ)])
    · simp [Set.mem_Ioi, hr]
  · rw [lintegral_indicator measurableSet_Ioi,
      lintegral_const_mul _ (hmeas Set.univ MeasurableSet.univ).1]

private lemma tendstoWeakStarOn_univ_of_denseSeq_and_mass {Ω : Set (Euc (Fin n))}
    {l : Filter ℝ} {μs : ℝ → Measure (Euc (Fin n))} {ν : Measure (Euc (Fin n))} [IsFiniteMeasure ν]
    (hνΩ : IsMeasureConcentratedOn ν Ω) {g : ℕ → C_c(Euc (Fin n), ℝ)}
    (hg : MeasureTheory.IsInductiveLimitDenseSeq g) (hfin_ev : ∀ᶠ ε in l, IsFiniteMeasure (μs ε))
    (hmass : Tendsto (fun ε ↦ (μs ε).real Set.univ) l (𝓝 (ν.real Set.univ)))
    (hdense : ∀ j : ℕ, Tendsto (fun ε ↦ ∫ x, g j x ∂(μs ε)) l (𝓝 (∫ x, g j x ∂ν))) :
    TendstoWeakStarOn Set.univ l μs ν ∧ TendstoWeakStarOn Ω l μs ν := by
  have huniv : TendstoWeakStarOn Set.univ l μs ν := by
    refine tendstoWeakStarOn_iff.mpr ⟨isMeasureConcentratedOn_univ ν, inferInstance,
      fun φ hφ hc _ ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
    let C : ℝ := ν.real Set.univ + 1; have hC_pos : 0 < C := by positivity
    let η : ℝ := δ / (3 * C); have hη_pos : 0 < η := div_pos hδ (by positivity)
    obtain ⟨_, _, happrox⟩ := hg.exists_tsupport_subset_and_forall_norm_sub_lt ⟨⟨φ, hφ⟩, hc⟩
    obtain ⟨j, _, hj_dist⟩ := happrox η hη_pos
    have hdiff (ρ : Measure (Euc (Fin n))) [IsFiniteMeasure ρ] (hρ : ρ.real Set.univ ≤ C) :
        |∫ x, φ x ∂ρ - ∫ x, g j x ∂ρ| ≤ η * C := by
      rw [← integral_sub (hφ.integrable_of_hasCompactSupport hc)
        ((map_continuous (g j)).integrable_of_hasCompactSupport (g j).hasCompactSupport),
        ← Real.norm_eq_abs]
      have h1 := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun x ↦ φ x - g j x) (C := η)
        (ae_of_all _ fun x ↦ by rw [norm_sub_rev]; exact (hj_dist x).le)
      nlinarith [hη_pos.le]
    have hmass_ev : ∀ᶠ ε in l, (μs ε).real Set.univ ≤ C :=
      ((tendsto_order.mp hmass).2 C (by dsimp [C]; linarith)).mono fun _ ↦ le_of_lt
    have hj_ev : ∀ᶠ ε in l, |∫ x, g j x ∂(μs ε) - ∫ x, g j x ∂ν| < δ / 3 := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hdense j)) (δ / 3) (by linarith)
    filter_upwards [hfin_ev, hmass_ev, hj_ev] with ε hε_fin hε_mass hε_j; let _ := hε_fin
    have hηC : η * C = δ / 3 := by dsimp [η]; field_simp
    have hνdiff := abs_sub_comm (∫ x, φ x ∂ν) (∫ x, g j x ∂ν) ▸
      hdiff ν (by dsimp [C]; linarith)
    rw [Real.dist_eq]; linarith [hdiff (μs ε) hε_mass,
      abs_sub_le (∫ x, φ x ∂(μs ε)) (∫ x, g j x ∂(μs ε)) (∫ x, φ x ∂ν),
      abs_sub_le (∫ x, g j x ∂(μs ε)) (∫ x, g j x ∂ν) (∫ x, φ x ∂ν)]
  exact ⟨huniv, tendstoWeakStarOn_iff.mpr ⟨hνΩ, inferInstance,
    fun _ hφ hc _ ↦ huniv.tendsto_integral hφ hc (Set.subset_univ _)⟩⟩

private lemma collar_integral_tendsto_of_lebesgue_point {Ω U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ]
    (hμΩ : IsMeasureConcentratedOn μ Ω) (hΩ : IsOpen Ω)
    {τSing : Measure ℝ} {μAc μSing : ℝ → Measure (Euc (Fin n))}
    (hfin : ∀ r, IsFiniteMeasure (μAc r) ∧ IsFiniteMeasure (μSing r))
    (hmeas : ∀ B, MeasurableSet B → Measurable (fun r ↦ μAc r B) ∧ Measurable (fun r ↦ μSing r B))
    (hconc : ∀ r > 0, IsMeasureConcentratedOn (μAc r) {x ∈ U | frontierDist U x = r} ∧
      IsMeasureConcentratedOn (μSing r) {x ∈ U | frontierDist U x = r})
    (hset : ∀ B, MeasurableSet B →
      (μ.restrict U) B = ∫⁻ r in Set.Ioi 0, μAc r B ∂volume + ∫⁻ r in Set.Ioi 0, μSing r B ∂τSing)
    (hint : ∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x ∈ U, |φ x| ≤ C) →
      ∫ x in U, φ x ∂(μ.restrict U) = ∫ r in Set.Ioi 0, (∫ x, φ x ∂(μAc r)) ∂volume +
        ∫ r in Set.Ioi 0, (∫ x, φ x ∂(μSing r)) ∂τSing)
    {t : ℝ} (ht_pos : 0 < t)
    (ht_sing : Tendsto (fun ε : ℝ ↦
      ε⁻¹ * ((τSing.restrict (Set.Ioi 0)).withDensity (fun r ↦ μSing r Set.univ)).real
        (Set.Ioo (t - 2 * ε) (t + 2 * ε))) (𝓝[>] 0) (𝓝 0))
    {φ : Euc (Fin n) → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x, |φ x| ≤ M)
    (hF_right : Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in Set.Ioo t (t + ε),
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ ∫ x, φ x ∂(μAc r)) s ∂volume) (𝓝[>] 0)
      (𝓝 ((Set.Ioi (0 : ℝ)).indicator (fun r ↦ ∫ x, φ x ∂(μAc r)) t)))
    (hF_left : Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in Set.Ioo (t - ε) t,
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ ∫ x, φ x ∂(μAc r)) s ∂volume) (𝓝[>] 0)
      (𝓝 ((Set.Ioi (0 : ℝ)).indicator (fun r ↦ ∫ x, φ x ∂(μAc r)) t))) :
    Tendsto (fun ε ↦ ∫ x, φ x ∂(ENNReal.ofReal ε⁻¹ •
      μ.restrict (Ω ∩ (parallelSet U t \ closure (parallelSet U (t + ε)))))) (𝓝[>] 0)
      (𝓝 (∫ x, φ x ∂(μAc t))) ∧
    Tendsto (fun ε ↦ ∫ x, φ x ∂(ENNReal.ofReal ε⁻¹ •
      μ.restrict (Ω ∩ (parallelSet U (t - ε) \ closure (parallelSet U t))))) (𝓝[>] 0)
      (𝓝 (∫ x, φ x ∂(μAc t))) := by
  let νSing : Measure ℝ := (τSing.restrict (Set.Ioi 0)).withDensity (fun r ↦ μSing r Set.univ)
  have hνSing_fin : IsFiniteMeasure νSing := ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    exact (le_add_self.trans_eq (hset Set.univ .univ).symm).trans_lt (measure_lt_top _ _)⟩
  have hrestrict_eq : ∀ {A : Set (Euc (Fin n))}, MeasurableSet A → A ⊆ U →
      (μ.restrict U).restrict A = μ.restrict (Ω ∩ A) := fun {A} hAm hAU ↦ by
    rw [Measure.restrict_restrict hAm, Set.inter_eq_left.mpr hAU]
    conv_lhs => rw [← (isMeasureConcentratedOn_iff_restrict_eq_self hΩ.measurableSet).mp hμΩ,
      Measure.restrict_restrict hAm, Set.inter_comm]
  rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht_pos)] at hF_right hF_left
  have herr_lim : Tendsto (fun ε : ℝ ↦ M * (ε⁻¹ * νSing.real (Set.Ioo (t - 2 * ε) (t + 2 * ε))))
      (𝓝[>] 0) (𝓝 0) := by simpa using ht_sing.const_mul M
  have hstep : ∀ {a b ε : ℝ}, 0 < ε → 0 < a → a < b →
      Set.Ioc a b ⊆ Set.Ioo (t - 2 * ε) (t + 2 * ε) →
      ‖∫ x, φ x ∂(ENNReal.ofReal ε⁻¹ •
          μ.restrict (Ω ∩ (parallelSet U a \ closure (parallelSet U b)))) - ∫ x, φ x ∂(μAc t)‖ ≤
      ‖(ε⁻¹ * ∫ s in Set.Ioo a b,
          (Set.Ioi (0 : ℝ)).indicator (fun r ↦ ∫ x, φ x ∂(μAc r)) s ∂volume) -
          ∫ x, φ x ∂(μAc t)‖ + M * (ε⁻¹ * νSing.real (Set.Ioo (t - 2 * ε) (t + 2 * ε))) := by
    intro a b ε hε ha hab hIoc
    have h_int_eq : ∫ x, φ x ∂(ENNReal.ofReal ε⁻¹ •
        μ.restrict (Ω ∩ (parallelSet U a \ closure (parallelSet U b)))) =
        ε⁻¹ * ∫ x in parallelSet U a \ closure (parallelSet U b), φ x ∂(μ.restrict U) := by
      simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le),
        hrestrict_eq (((isOpen_parallelSet hU a).sdiff isClosed_closure).measurableSet)
          (Set.sdiff_subset.trans (parallelSet_subset_self U ha.le))]
    have hF_Ioo : ∫ s in Set.Ioo a b,
        (Set.Ioi (0 : ℝ)).indicator (fun r ↦ ∫ x, φ x ∂(μAc r)) s ∂volume =
        ∫ s in Set.Ioo a b, (∫ x, φ x ∂(μAc s)) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        Set.indicator_of_mem (Set.mem_Ioi.mpr (ha.trans hs.1)) _
    have happrox := collar_integral_approx_of_disintegration hU hU_ne hU_univ hfin hmeas hconc
      hset hint ha hab hφ hM hbdd
    have hν_le : νSing.real (Set.Ioc a b) ≤ νSing.real (Set.Ioo (t - 2 * ε) (t + 2 * ε)) :=
      ENNReal.toReal_mono (measure_ne_top νSing _) (measure_mono hIoc)
    rw [h_int_eq, Real.norm_eq_abs, Real.norm_eq_abs, hF_Ioo]
    have h1 : |ε⁻¹ * ∫ x in parallelSet U a \ closure (parallelSet U b), φ x ∂(μ.restrict U) -
        ε⁻¹ * ∫ s in Set.Ioo a b, (∫ x, φ x ∂(μAc s)) ∂volume| ≤
        M * (ε⁻¹ * νSing.real (Set.Ioo (t - 2 * ε) (t + 2 * ε))) := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hε)]
      exact (mul_le_mul_of_nonneg_left (happrox.trans (mul_le_mul_of_nonneg_left hν_le hM))
        (inv_nonneg.mpr hε.le)).trans_eq (by ring)
    linarith [abs_sub_le
      (ε⁻¹ * ∫ x in parallelSet U a \ closure (parallelSet U b), φ x ∂(μ.restrict U))
      (ε⁻¹ * ∫ s in Set.Ioo a b, (∫ x, φ x ∂(μAc s)) ∂volume) (∫ x, φ x ∂(μAc t))]
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε (hε : 0 < ε) ↦
        hstep hε ht_pos (by linarith) fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hF_right).add herr_lim)),
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε ⟨hε, hεt⟩
          exact hstep hε (sub_pos.mpr hεt) (by linarith)
            fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hF_left).add herr_lim))⟩

private lemma limsup_lt_top_of_tendsto_smul_real {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] {A B : ℝ → Set (Euc (Fin n))}
    (hB_meas : ∀ᶠ ε : ℝ in 𝓝[>] 0, MeasurableSet (B ε))
    (hsub : ∀ᶠ ε : ℝ in 𝓝[>] 0, A ε ⊆ B ε) {c : ℝ}
    (htend : Tendsto (fun ε : ℝ ↦ (ENNReal.ofReal ε⁻¹ • μ.restrict (Ω ∩ B ε)).real Set.univ)
      (𝓝[>] 0) (𝓝 c)) :
    Filter.limsup (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * (μ.restrict Ω) (A ε)) (𝓝[>] 0) < ⊤ := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ENNReal.ofReal ε⁻¹ * (μ.restrict Ω) (A ε) ≤ ENNReal.ofReal (c + 1) := by
    filter_upwards [(tendsto_order.mp htend).2 (c + 1) (by linarith), hB_meas, hsub]
      with ε hlt hm hs
    let mε := ENNReal.ofReal ε⁻¹ • μ.restrict (Ω ∩ B ε)
    have hne : mε Set.univ ≠ ⊤ := by
      dsimp [mε]; rw [smul_apply, smul_eq_mul]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne
    have hmε_eq : ENNReal.ofReal ε⁻¹ * (μ.restrict Ω) (B ε) = mε Set.univ := by
      dsimp [mε]; rw [Measure.restrict_apply hm, Set.inter_comm, smul_apply, smul_eq_mul,
        Measure.restrict_apply_univ]
    exact (mul_le_mul_right (measure_mono hs) _).trans (hmε_eq.trans_le
      ((ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal hlt.le)))
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt ENNReal.ofReal_lt_top

/-- If `collarScaledMeasure Ω μ U` converges weakly-* on `Ω` along `𝓝[>] 0`, then on every subset
`W ⋐ Ω` one has `U ∈ globalStrongAdaptedOpenClass W μ`. -/
theorem mem_globalStrongAdaptedOpenClass_of_tendstoWeakStarOn {Ω W U : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) {μ ν : Measure (Euc (Fin n))} [IsFiniteMeasure μ]
    (hWΩ : IsCompactlyContained W Ω) (hU : IsOpen U)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν) :
    U ∈ globalStrongAdaptedOpenClass W μ := by
  rw [mem_globalStrongAdaptedOpenClass, collarLimSup_eq_limsup_sdiff_closure_parallelSet]
  refine ⟨hU, ?_⟩
  obtain ⟨χ, hχ1, hχc, hχsupp, hχr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hWΩ.isCompact_closure hΩ hWΩ.closure_subset
  let c : ℝ := |∫ x, χ x ∂ν| + 1
  have hc_ev := (tendsto_order.mp (htend.tendsto_integral χ.continuous hχc hχsupp)).2 c
    (by dsimp [c]; linarith [le_abs_self (∫ x, χ x ∂ν)])
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal ε⁻¹ *
      (μ.restrict W) (U \ closure (parallelSet U ε)) ≤ ENNReal.ofReal c := by
    filter_upwards [hc_ev] with ε hlt
    let Cε : Set (Euc (Fin n)) := U \ closure (parallelSet U ε)
    have hCε_meas : MeasurableSet Cε := (hU.sdiff isClosed_closure).measurableSet
    have hKC_meas : MeasurableSet (closure W ∩ Cε) := isClosed_closure.measurableSet.inter hCε_meas
    let mε := collarScaledMeasure Ω μ U ε
    have hmε_fin : IsFiniteMeasure mε := ⟨by
      dsimp only [mε]; rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hreal_le : mε.real (closure W ∩ Cε) ≤ c := by
      classical
      rw [← integral_indicator_one hKC_meas]
      refine (integral_mono ((integrable_const (1 : ℝ)).indicator hKC_meas)
        (χ.continuous.integrable_of_hasCompactSupport hχc) fun x ↦ ?_).trans hlt.le
      exact if hx : x ∈ closure W ∩ Cε then by simp [hx, hχ1 hx.1] else by simp [hx, (hχr x).1]
    have hmε_eq : ENNReal.ofReal ε⁻¹ * (μ.restrict (closure W)) Cε = mε (closure W ∩ Cε) := by
      dsimp only [mε]
      rw [collarScaledMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hKC_meas,
        Measure.restrict_apply hCε_meas, show (closure W ∩ Cε) ∩ (Ω ∩ Cε) = Cε ∩ closure W by
          ext x; simp only [Set.mem_inter_iff]
          exact ⟨fun h ↦ ⟨h.1.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1⟩, hWΩ.closure_subset h.2, h.1⟩⟩]
    exact (mul_le_mul_right (Measure.restrict_mono subset_closure le_rfl Cε) _).trans
      (hmε_eq.trans_le ((ENNReal.ofReal_toReal (measure_ne_top mε _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hreal_le)))
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt ENNReal.ofReal_lt_top

/-- If `U ⋐ Ω` is open and `collarScaledMeasure Ω μ U` converges weakly-* on `Ω` along `𝓝[>] 0`,
then `U ∈ strongAdaptedOpenClass Ω μ`. -/
theorem mem_strongAdaptedOpenClass_of_tendstoWeakStarOn {Ω U : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ ν : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U Ω)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν) :
    U ∈ strongAdaptedOpenClass Ω μ := by
  have hglU := mem_globalStrongAdaptedOpenClass_of_tendstoWeakStarOn hΩ hUΩ hU htend
  rw [mem_strongAdaptedOpenClass_iff_global, mem_globalStrongAdaptedOpenClass,
    collarLimSup_eq_limsup_sdiff_closure_parallelSet]
  refine ⟨hUΩ, hU, ?_⟩
  have heq : ∀ ε : ℝ, (μ.restrict Ω) (U \ closure (parallelSet U ε)) =
      (μ.restrict U) (U \ closure (parallelSet U ε)) := fun ε ↦ by
    have hm := (hU.sdiff (isClosed_closure (s := parallelSet U ε))).measurableSet
    rw [Measure.restrict_apply hm, Measure.restrict_apply hm,
      Set.inter_eq_left.mpr (Set.sdiff_subset.trans hUΩ.subset), Set.inter_eq_left.mpr sdiff_subset]
  simpa only [heq, ← collarLimSup_eq_limsup_sdiff_closure_parallelSet] using
    (mem_globalStrongAdaptedOpenClass.mp hglU).2

private lemma adapted_and_exterior_le_of_collar_tendsto {Ω U : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (hU : IsOpen U) {μ νSlice : Measure (Euc (Fin n))} [IsFiniteMeasure μ] [IsFiniteMeasure νSlice]
    {t : ℝ} (ht_pos : 0 < t)
    (hmass_plus : Tendsto (fun ε : ℝ ↦ (ENNReal.ofReal ε⁻¹ •
      μ.restrict (Ω ∩ (parallelSet U t \ closure (parallelSet U (t + ε))))).real Set.univ)
      (𝓝[>] 0) (𝓝 (νSlice.real Set.univ)))
    (hmass_minus : Tendsto (fun ε : ℝ ↦ (ENNReal.ofReal ε⁻¹ •
      μ.restrict (Ω ∩ (parallelSet U (t - ε) \ closure (parallelSet U t)))).real Set.univ)
      (𝓝[>] 0) (𝓝 (νSlice.real Set.univ)))
    (hminus_Ω : TendstoWeakStarOn Ω (𝓝[>] 0) (fun ε ↦ ENNReal.ofReal ε⁻¹ •
      μ.restrict (Ω ∩ (parallelSet U (t - ε) \ closure (parallelSet U t)))) νSlice) :
    parallelSet U t ∈ globalStrongAdaptedOpenClass Ω μ ∧
    (closure (parallelSet U t))ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧
    ∀ ν, IsCollarWeakStarLimit Ω μ (closure (parallelSet U t))ᶜ ν → ν ≤ νSlice := by
  have hUt_global : parallelSet U t ∈ globalStrongAdaptedOpenClass Ω μ := by
    rw [mem_globalStrongAdaptedOpenClass, collarLimSup_eq_limsup_sdiff_closure_parallelSet]
    exact ⟨isOpen_parallelSet hU t, limsup_lt_top_of_tendsto_smul_real
      (Eventually.of_forall fun _ ↦
        ((isOpen_parallelSet hU t).sdiff isClosed_closure).measurableSet)
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hε ↦ by
        rw [parallelSet_parallelSet hU ht_pos hε])) hmass_plus⟩
  have hWt_global : (closure (parallelSet U t))ᶜ ∈ globalStrongAdaptedOpenClass Ω μ := by
    rw [mem_globalStrongAdaptedOpenClass, collarLimSup_compl_closure_eq]
    exact ⟨isClosed_closure.isOpen_compl, limsup_lt_top_of_tendsto_smul_real
      (Eventually.of_forall fun ε ↦
        ((isOpen_parallelSet hU (t - ε)).sdiff isClosed_closure).measurableSet)
      (Filter.Eventually.mono (Ioo_mem_nhdsGT ht_pos) fun _ ⟨hε, hεt⟩ ↦
        parallelSet_neg_parallelSet_sdiff_closure_subset hU hε hεt) hmass_minus⟩
  refine ⟨hUt_global, hWt_global, fun ν hν ↦ ?_⟩
  obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hν
  let _ := hweak.isFiniteMeasure; refine (measure_le_restrict_of_forall_nonneg_integral_le hΩ
    hweak.isMeasureConcentratedOn fun φ hφ hc hs hφ_nn ↦ ?_).trans Measure.restrict_le_self
  have hφ_int : Integrable φ μ := hφ.integrable_of_hasCompactSupport hc
  have hscale : ∀ r : ℝ, 1 < r → ∫ x, φ x ∂ν ≤ r * ∫ x, φ x ∂νSlice := fun r hr ↦ by
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hr_lim : Tendsto (fun k ↦ r * ε k) atTop (𝓝 0) := by simpa using hε_lim.const_mul r
    have hrε_nhds : Tendsto (fun k ↦ r * ε k) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
        (Eventually.of_forall fun k ↦ mul_pos hr_pos (hε_pos k))
    refine le_of_tendsto_of_tendsto (hweak.tendsto_integral hφ hc hs)
      (((hminus_Ω.comp_tendsto hrε_nhds).tendsto_integral hφ hc hs).const_mul r) ?_
    filter_upwards [(tendsto_order.mp hr_lim).2 t ht_pos] with k hrk_lt
    have hsub := closedCollar_compl_closure_parallelSet_subset hU (hε_pos k) hr hrk_lt
    simp only [collarScaledMeasure_def, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (hε_pos k).le),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_pos hr_pos (hε_pos k)).le)]
    rw [← mul_assoc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hφ_int.integrableOn
      (ae_of_all _ hφ_nn) (Eventually.of_forall (Set.inter_subset_inter_right Ω hsub)))
      (inv_nonneg.mpr (hε_pos k).le)
  have htend_one : Tendsto (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) * ∫ x, φ x ∂νSlice)
      atTop (𝓝 (∫ x, φ x ∂νSlice)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const _
  exact ge_of_tendsto htend_one (Eventually.of_forall fun m ↦
    hscale (1 + 1 / ((m : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]))

/-- **Collar weak-* limits from level-set disintegration** (Lemma 7.4). -/
theorem ae_tendstoWeakStarOn_parallelSet_of_disintegration {Ω U : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ]
    (hμΩ : IsMeasureConcentratedOn μ Ω) (hU : IsOpen U) (hU_ne : U.Nonempty)
    (hU_univ : U ≠ Set.univ) {τSing : Measure ℝ} {μAc μSing : ℝ → Measure (Euc (Fin n))}
    (hτ_sing : τSing ⟂ₘ (volume : Measure ℝ))
    (hfin : ∀ r, IsFiniteMeasure (μAc r) ∧ IsFiniteMeasure (μSing r))
    (hmeas : ∀ B, MeasurableSet B → Measurable (fun r ↦ μAc r B) ∧ Measurable (fun r ↦ μSing r B))
    (hconc : ∀ r > 0, IsMeasureConcentratedOn (μAc r) {x ∈ U | frontierDist U x = r} ∧
      IsMeasureConcentratedOn (μSing r) {x ∈ U | frontierDist U x = r})
    (hset : ∀ B, MeasurableSet B →
      (μ.restrict U) B = ∫⁻ r in Set.Ioi 0, μAc r B ∂volume + ∫⁻ r in Set.Ioi 0, μSing r B ∂τSing)
    (hint : ∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x ∈ U, |φ x| ≤ C) →
      ∫ x in U, φ x ∂(μ.restrict U) = ∫ r in Set.Ioi 0, (∫ x, φ x ∂(μAc r)) ∂volume +
        ∫ r in Set.Ioi 0, (∫ x, φ x ∂(μSing r)) ∂τSing) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      IsMeasureConcentratedOn (μAc t) (Ω ∩ frontier (parallelSet U t)) ∧
      TendstoWeakStarOn Set.univ (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet U t)) (μAc t) ∧
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet U t)) (μAc t) ∧
      TendstoWeakStarOn Set.univ (𝓝[>] 0) (fun ε ↦ ENNReal.ofReal ε⁻¹ •
        μ.restrict (Ω ∩ (parallelSet U t \ closure (parallelSet U (t + ε))))) (μAc t) ∧
      TendstoWeakStarOn Ω (𝓝[>] 0) (fun ε ↦ ENNReal.ofReal ε⁻¹ •
        μ.restrict (Ω ∩ (parallelSet U t \ closure (parallelSet U (t + ε))))) (μAc t) ∧
      TendstoWeakStarOn Set.univ (𝓝[>] 0) (fun ε ↦ ENNReal.ofReal ε⁻¹ •
        μ.restrict (Ω ∩ (parallelSet U (t - ε) \ closure (parallelSet U t)))) (μAc t) ∧
      TendstoWeakStarOn Ω (𝓝[>] 0) (fun ε ↦ ENNReal.ofReal ε⁻¹ •
        μ.restrict (Ω ∩ (parallelSet U (t - ε) \ closure (parallelSet U t)))) (μAc t) ∧
      μ (Ω ∩ frontier (parallelSet U t)) = 0 ∧
      parallelSet U t ∈ globalStrongAdaptedOpenClass Ω μ ∧
      (closure (parallelSet U t))ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧
      (∀ ν, IsCollarWeakStarLimit Ω μ (closure (parallelSet U t))ᶜ ν → ν ≤ μAc t) ∧
      (IsCompactlyContained U Ω → parallelSet U t ∈ strongAdaptedOpenClass Ω μ ∧
        ∀ ν, IsCollarWeakStarLimit Ω μ (parallelSet U t) ν ↔ ν = μAc t) := by
  have hae_conc_Ω : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Set.Ioi 0 → IsMeasureConcentratedOn (μAc t) Ω := by
    have hlint0 : ∫⁻ r in Set.Ioi 0, μAc r Ωᶜ ∂volume = 0 := nonpos_iff_eq_zero.mp
      (le_self_add.trans_eq ((hset Ωᶜ hΩ.measurableSet.compl).symm.trans
        ((Measure.restrict_apply hΩ.measurableSet.compl).trans
          (measure_mono_null Set.inter_subset_left (isMeasureConcentratedOn_iff.mp hμΩ)))))
    rw [← ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [(lintegral_eq_zero_iff (hmeas Ωᶜ hΩ.measurableSet.compl).1).mp hlint0]
      with t ht using isMeasureConcentratedOn_iff.mpr ht
  have hae_fr_eq : ∀ᵐ t ∂(volume : Measure ℝ), 0 < t →
      frontier (parallelSet U t) = {x ∈ U | frontierDist U x = t} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (volume_frontier_parallelSet_ne_levelSet hU hU_ne hU_univ)] with t htnot htpos
      using by_contra fun hne ↦ htnot ⟨htpos, hne⟩
  have hae_fr_null : ∀ᵐ t ∂(volume : Measure ℝ), 0 < t →
      μ (Ω ∩ frontier (parallelSet U t)) = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      ((countable_frontier_parallelSet_measure_ne_zero hU hU_ne hU_univ
        (μ.restrict Ω)).measure_zero volume)] with t htnot htpos using
      by_contra fun hne ↦ htnot ⟨htpos,
        by rwa [Measure.restrict_apply isClosed_frontier.measurableSet, Set.inter_comm]⟩
  let νSing : Measure ℝ := (τSing.restrict (Set.Ioi 0)).withDensity (fun r ↦ μSing r Set.univ)
  have hνSing_fin : IsFiniteMeasure νSing := ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    exact (le_add_self.trans_eq (hset Set.univ .univ).symm).trans_lt (measure_lt_top _ _)⟩
  have hνSing_sing : νSing ⟂ₘ (volume : Measure ℝ) :=
    hτ_sing.mono_ac ((withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)) .rfl
  obtain ⟨g, hg_dense⟩ := MeasureTheory.exists_isInductiveLimitDenseSeq (Euc (Fin n)) ℝ
  have hf₀_int := slice_integral_integrable_on_Ioi hfin hmeas hset
    (φ := fun _ ↦ (1 : ℝ)) measurable_const zero_le_one (fun _ ↦ by norm_num)
  have hfg_int (j : ℕ) := slice_integral_integrable_on_Ioi hfin hmeas hset
    (g j).continuous.measurable (norm_nonneg _) fun x ↦ (Real.norm_eq_abs _).symm.trans_le
      (BoundedContinuousFunction.norm_coe_le_norm (g j).toBoundedContinuousFunction x)
  rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards [hae_conc_Ω, hae_fr_eq, hae_fr_null,
    ae_tendsto_singular_div_zero νSing hνSing_sing, ae_tendsto_one_sided_average hf₀_int,
    ae_all_iff.mpr fun j ↦ ae_tendsto_one_sided_average (hfg_int j)]
    with t ht_Ω ht_fr_eq ht_fr_null ht_sing ht_f₀ ht_fg (ht_pos : 0 < t)
  let _ := (hfin t).1; have hconc_Ω : IsMeasureConcentratedOn (μAc t) Ω := ht_Ω ht_pos
  have hconc_inter : IsMeasureConcentratedOn (μAc t) (Ω ∩ frontier (parallelSet U t)) :=
    isMeasureConcentratedOn_iff.mpr <| (Set.compl_inter _ _) ▸ measure_union_null
      (isMeasureConcentratedOn_iff.mp hconc_Ω)
      (ht_fr_eq ht_pos ▸ isMeasureConcentratedOn_iff.mp (hconc t ht_pos).1)
  have hmass_both := collar_integral_tendsto_of_lebesgue_point hU hU_ne hU_univ hμΩ hΩ hfin hmeas
    hconc hset hint ht_pos ht_sing measurable_const zero_le_one (fun _ ↦ by norm_num)
    ht_f₀.1 ht_f₀.2
  simp only [integral_const, smul_eq_mul, mul_one] at hmass_both
  have hfg_both (j : ℕ) := collar_integral_tendsto_of_lebesgue_point hU hU_ne hU_univ hμΩ hΩ hfin
    hmeas hconc hset hint ht_pos ht_sing (g j).continuous.measurable (norm_nonneg _)
    (fun x ↦ (Real.norm_eq_abs _).symm.trans_le
      (BoundedContinuousFunction.norm_coe_le_norm (g j).toBoundedContinuousFunction x))
    (ht_fg j).1 (ht_fg j).2
  have hfin_smul (S : ℝ → Set (Euc (Fin n))) (ε : ℝ) :
      IsFiniteMeasure (ENNReal.ofReal ε⁻¹ • μ.restrict (S ε)) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  obtain ⟨hplus_univ, hplus_Ω⟩ := tendstoWeakStarOn_univ_of_denseSeq_and_mass hconc_Ω hg_dense
    (Eventually.of_forall (hfin_smul _)) hmass_both.1 (fun j ↦ (hfg_both j).1)
  obtain ⟨hminus_univ, hminus_Ω⟩ := tendstoWeakStarOn_univ_of_denseSeq_and_mass hconc_Ω hg_dense
    (Eventually.of_forall (hfin_smul _)) hmass_both.2 (fun j ↦ (hfg_both j).2)
  have hcol_eq_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, collarScaledMeasure Ω μ (parallelSet U t) ε =
      ENNReal.ofReal ε⁻¹ • μ.restrict (Ω ∩ (parallelSet U t \ closure (parallelSet U (t + ε)))) :=
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε (hε : 0 < ε) ↦ by
      rw [collarScaledMeasure_def, parallelSet_parallelSet hU ht_pos hε])
  have hcol_univ : TendstoWeakStarOn Set.univ _ (collarScaledMeasure Ω μ (parallelSet U t)) _ :=
    tendstoWeakStarOn_iff.mpr ⟨hplus_univ.isMeasureConcentratedOn, hplus_univ.isFiniteMeasure,
      fun _ hφ hc hs ↦ (hplus_univ.tendsto_integral hφ hc hs).congr'
        (hcol_eq_ev.mono fun _ hε ↦ by dsimp only; rw [hε])⟩
  have hcol_Ω : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet U t)) (μAc t) :=
    tendstoWeakStarOn_iff.mpr ⟨hconc_Ω, hcol_univ.isFiniteMeasure,
      fun _ hφ hc _ ↦ hcol_univ.tendsto_integral hφ hc (Set.subset_univ _)⟩
  obtain ⟨hUt_global, hWt_global, hWt_le⟩ :=
    adapted_and_exterior_le_of_collar_tendsto hΩ hU ht_pos hmass_both.1 hmass_both.2 hminus_Ω
  refine ⟨hconc_inter, hcol_univ, hcol_Ω, hplus_univ, hplus_Ω, hminus_univ, hminus_Ω,
    ht_fr_null ht_pos, hUt_global, hWt_global, hWt_le, fun hUΩ ↦
      ⟨mem_strongAdaptedOpenClass_iff_global.mpr
        ⟨hUΩ.mono_left (parallelSet_subset_self U ht_pos.le), hUt_global⟩, fun ν ↦ ⟨fun hν ↦ ?_,
          fun h ↦ h ▸ .of_tendstoWeakStarOn_nhdsWithin hcol_Ω⟩⟩⟩
  obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hν
  exact tendstoWeakStarOn_unique hΩ hweak (hcol_Ω.comp_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
      (Eventually.of_forall hε_pos)))

/-- **Unconditional a.e. collar weak-* limits for parallel sets** (Lemma 7.4). -/
theorem exists_ae_collarWeakStarLimit_parallelSet {Ω U : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (hU : IsOpen U) :
    ∃ μAc : ℝ → Measure (Euc (Fin n)), (∀ t, IsFiniteMeasure (μAc t)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        IsMeasureConcentratedOn (μAc t) (Ω ∩ frontier (parallelSet U t)) ∧
        TendstoWeakStarOn Set.univ (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet U t)) (μAc t) ∧
        TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet U t)) (μAc t) ∧
        μ (Ω ∩ frontier (parallelSet U t)) = 0 ∧
        parallelSet U t ∈ globalStrongAdaptedOpenClass Ω μ ∧
        (closure (parallelSet U t))ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧
        (∀ ν, IsCollarWeakStarLimit Ω μ (closure (parallelSet U t))ᶜ ν → ν ≤ μAc t) ∧
        (IsCompactlyContained U Ω → parallelSet U t ∈ strongAdaptedOpenClass Ω μ ∧
          ∀ ν, IsCollarWeakStarLimit Ω μ (parallelSet U t) ν ↔ ν = μAc t) := by
  by_cases htrivial : U = ∅ ∨ U = Set.univ
  · refine ⟨fun _ ↦ 0, fun _ ↦ inferInstance, ae_of_all _ fun t ↦ ?_⟩
    have hcz {V : Set (Euc (Fin n))} (hV : V = ∅ ∨ V = Set.univ) : collarScaledMeasure Ω μ V = 0 :=
      funext fun _ ↦ by rcases hV with rfl | rfl <;> simp [collarScaledMeasure_def]
    have hwz (S : Set (Euc (Fin n))) : TendstoWeakStarOn S (𝓝[>] 0) (0 : ℝ → _) 0 :=
      tendstoWeakStarOn_iff.mpr ⟨isMeasureConcentratedOn_zero _, inferInstance,
        fun _ _ _ _ ↦ by simp⟩
    have hun {V : Set (Euc (Fin n))} (hV : V = ∅ ∨ V = Set.univ) (ν : Measure (Euc (Fin n)))
        (hν : IsCollarWeakStarLimit Ω μ V ν) : ν = 0 := by
      obtain ⟨ε, hp, hl, hs⟩ := isCollarWeakStarLimit_iff.mp hν
      exact tendstoWeakStarOn_unique hΩ hs ((hcz hV ▸ hwz Ω).comp_tendsto
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hl (Eventually.of_forall hp)))
    have hW : (closure U)ᶜ = ∅ ∨ (closure U)ᶜ = Set.univ := by
      rcases htrivial with rfl | rfl <;> simp
    have hgl {V : Set (Euc (Fin n))} (hV : V = ∅ ∨ V = Set.univ) :
        V ∈ globalStrongAdaptedOpenClass Ω μ := by rcases hV with rfl | rfl <;> simp
    rw [show parallelSet U t = U by rcases htrivial with rfl | rfl <;> simp,
      show frontier U = ∅ by rcases htrivial with rfl | rfl <;> simp]
    simp only [Set.inter_empty, measure_empty, isMeasureConcentratedOn_zero]
    refine ⟨trivial, hcz htrivial ▸ hwz _, hcz htrivial ▸ hwz _, trivial, hgl htrivial, hgl hW,
      fun ν hν ↦ (hun hW ν hν).le, fun hUΩ ↦ ?_⟩
    exact ⟨mem_strongAdaptedOpenClass_iff_global.mpr ⟨hUΩ, hgl htrivial⟩, fun ν ↦
      ⟨hun htrivial ν, fun h ↦ h ▸ .of_tendstoWeakStarOn_nhdsWithin (hcz htrivial ▸ hwz _)⟩⟩
  · push Not at htrivial; obtain ⟨hU_ne, hU_univ⟩ := htrivial
    obtain ⟨τSing, μAc, μSing, _, _, hτ_sing, _, _, hfin, hmeas, hconc, _, hset, hint⟩ :=
      exists_nonneg_levelSetDisintegration_decomp hU hU_ne hU_univ (μ.restrict U)
        (isMeasureConcentratedOn_restrict_self μ hU.measurableSet)
    refine ⟨μAc, fun t ↦ (hfin t).1, ?_⟩; filter_upwards [
      ae_tendstoWeakStarOn_parallelSet_of_disintegration hΩ hμΩ hU hU_ne hU_univ
        hτ_sing hfin hmeas hconc hset hint] with t ht using
      ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1,
        ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Simultaneous two-sided collar weak-* limits on coordinate half-spaces** (Lemma 7.4). -/
theorem ae_tendstoWeakStarOn_coordHalfSpace {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (i : Fin n) :
    ∀ᵐ s ∂(volume : Measure ℝ), ∃ ν : Measure (Euc (Fin n)),
      IsFiniteMeasure ν ∧ IsMeasureConcentratedOn ν (Ω ∩ coordHyperplane i s) ∧
      TendstoWeakStarOn Set.univ (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpacePos i s)) ν ∧
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpacePos i s)) ν ∧
      TendstoWeakStarOn Set.univ (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpaceNeg i s)) ν ∧
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (coordHalfSpaceNeg i s)) ν ∧
      μ (Ω ∩ coordHyperplane i s) = 0 ∧
      coordHalfSpacePos i s ∈ globalStrongAdaptedOpenClass Ω μ ∧
      coordHalfSpaceNeg i s ∈ globalStrongAdaptedOpenClass Ω μ := by
  suffices hper_M : ∀ M : ℕ, ∀ᵐ s ∂(volume : Measure ℝ), -(M : ℝ) < s → _ by
    filter_upwards [ae_all_iff.mpr hper_M] with s hs
    obtain ⟨M, hM⟩ := exists_nat_gt (-s); exact hs M (by linarith)
  intro M; let U : Set (Euc (Fin n)) := coordHalfSpacePos i (-(M : ℝ))
  let e : Euc (Fin n) := EuclideanSpace.single i 1
  have hU : IsOpen U := isOpen_coordHalfSpacePos i (-(M : ℝ))
  have hU_ne : U.Nonempty := ⟨(-(M : ℝ) + 1) • e, by simp [U, e]⟩
  have hU_univ : U ≠ Set.univ := fun huniv ↦ by
    have hmem : (-(M : ℝ) - 1) • e ∈ U := huniv ▸ Set.mem_univ _; simp [U, e] at hmem; linarith
  obtain ⟨τSing, μAc, μSing, _, _, hτ_sing, _, _, hfin, hmeas, hconc, _, hset, hint⟩ :=
    exists_nonneg_levelSetDisintegration_decomp hU hU_ne hU_univ (μ.restrict U)
      (isMeasureConcentratedOn_restrict_self μ hU.measurableSet)
  have hae := (ae_restrict_iff' measurableSet_Ioi).mp
    (ae_tendstoWeakStarOn_parallelSet_of_disintegration hΩ hμΩ hU hU_ne hU_univ
      hτ_sing hfin hmeas hconc hset hint)
  filter_upwards [(measurePreserving_add_right volume (M : ℝ)).quasiMeasurePreserving.ae hae]
    with s hs hsM
  obtain ⟨hconc_s, hpos_univ, hpos_Ω, _, _, hmin_univ, hmin_Ω, hnull_s, hpos_gl, hneg_gl, -⟩ :=
    hs (Set.mem_Ioi.mpr (by linarith))
  have hpar_eq : parallelSet U (s + (M : ℝ)) = coordHalfSpacePos i s := by simp [U]
  have hcompl_eq : (closure (parallelSet U (s + (M : ℝ))))ᶜ = coordHalfSpaceNeg i s := by simp [U]
  have hneg_col_eq : ∀ ε : ℝ, collarScaledMeasure Ω μ (coordHalfSpaceNeg i s) ε =
      ENNReal.ofReal ε⁻¹ • μ.restrict (Ω ∩ (parallelSet U (s + (M : ℝ) - ε) \
        closure (parallelSet U (s + (M : ℝ))))) := fun ε ↦ by
    rw [← hcompl_eq, collarScaledMeasure_def,
      exteriorCollar_parallelSet_coordHalfSpacePos_eq i (-(M : ℝ)) (s + (M : ℝ)) ε]
  rw [hpar_eq, frontier_coordHalfSpacePos] at hconc_s hnull_s
  rw [hpar_eq] at hpos_univ hpos_Ω hpos_gl; rw [hcompl_eq] at hneg_gl
  exact ⟨μAc (s + (M : ℝ)), (hfin _).1, hconc_s, hpos_univ, hpos_Ω,
    by simpa [funext hneg_col_eq] using hmin_univ, by simpa [funext hneg_col_eq] using hmin_Ω,
    hnull_s, hpos_gl, hneg_gl⟩

end DisintegrationOfCollarLimits

/-! ### 3. Counterexample for exterior parallel-set collars on a square diagonal -/

section SquareDiagonalCounterexample

private lemma parallelSet_unitSquare_eq {r : ℝ} (hr0 : 0 < r) :
    parallelSet (openCube (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (2 : ℝ))) r =
      openCube (fun _ : Fin 2 ↦ r) (fun _ : Fin 2 ↦ 2 - r) := by
  have hcube (a b : ℝ) : openCube (fun _ : Fin 2 ↦ a) (fun _ : Fin 2 ↦ b) =
      (coordHalfSpacePos 0 a ∩ coordHalfSpaceNeg 0 b) ∩
        (coordHalfSpacePos 1 a ∩ coordHalfSpaceNeg 1 b) := by
    ext x; simp only [mem_openCube, Fin.forall_fin_two, Set.mem_Ioo, Set.mem_inter_iff,
      mem_coordHalfSpacePos, mem_coordHalfSpaceNeg]
  rw [hcube 0 2, hcube r (2 - r),
    parallelSet_inter ((isOpen_coordHalfSpacePos _ _).inter (isOpen_coordHalfSpaceNeg _ _))
      ((isOpen_coordHalfSpacePos _ _).inter (isOpen_coordHalfSpaceNeg _ _)) hr0,
    parallelSet_inter (isOpen_coordHalfSpacePos _ _) (isOpen_coordHalfSpaceNeg _ _) hr0,
    parallelSet_inter (isOpen_coordHalfSpacePos _ _) (isOpen_coordHalfSpaceNeg _ _) hr0]; simp

private lemma tendsto_continuous_interval_avg {g : ℝ → ℝ} {t : ℝ} (hg : Continuous g)
    {a b : ℝ → ℝ} (hab : ∀ ε > 0, a ε ≤ t ∧ t ≤ b ε ∧ b ε - a ε = ε) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in Set.Ioo (a ε) (b ε), g s ∂volume) (𝓝[>] 0) (𝓝 (g t)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg.continuousAt (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε ⟨hε_pos, hε_lt⟩
  obtain ⟨hat, htb, hlen⟩ := hab ε hε_pos
  have hvol : (volume : Measure ℝ).real (Set.Ioo (a ε) (b ε)) = ε :=
    (Real.volume_real_Ioo_of_le (hat.trans htb)).trans hlen
  have hlt : (volume : Measure ℝ) (Set.Ioo (a ε) (b ε)) < ⊤ := by simp [Real.volume_Ioo]
  rw [Real.dist_eq, show g t = ε⁻¹ * ∫ _ in Set.Ioo (a ε) (b ε), g t ∂volume by
      rw [setIntegral_const, smul_eq_mul, hvol, inv_mul_cancel_left₀ hε_pos.ne'], ← mul_sub,
    ← integral_sub (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (integrableOn_const hlt.ne), abs_mul, abs_of_pos (inv_pos.mpr hε_pos)]
  have hbd := norm_setIntegral_le_of_norm_le_const (s := Set.Ioo (a ε) (b ε))
    (f := fun s ↦ g s - g t) (C := δ / 2) hlt fun s (hs : s ∈ Set.Ioo (a ε) (b ε)) ↦
      le_of_lt (by simpa [Real.dist_eq] using hr (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  rw [Real.norm_eq_abs, hvol, mul_comm] at hbd
  linarith [mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hε_pos.le),
    inv_mul_cancel_left₀ hε_pos.ne' (δ / 2)]

/-- **Counterexample for exterior parallel-set collars**: on `Ω = Metric.ball 0 4 ⊂ ℝ^2`,
`U = (0, 2)^2 ⋐ Ω`, `μ = μH[1].restrict {(s, s) : s ∈ (0, 1)}`, and the zero Cauchy flux, for each
`t ∈ (0, 1)` the interior collar limit of `parallelSet U t` is `√2 • Measure.dirac (t, t)` whereas
the exterior collar limit of `(closure (parallelSet U t))ᶜ` is `Measure.dirac (t, t)`. -/
theorem exists_complement_collarWeakStarLimit_ne_slice :
    ∃ (Ω U : Set (Euc (Fin 2))) (σ : SignedMeasure (Euc (Fin 2))) (μ : Measure (Euc (Fin 2)))
      (ℱ : Set (Euc (Fin 2)) → Set (Euc (Fin 2)) → ℝ),
      IsCauchyFlux Ω σ μ ℱ ∧ IsOpen U ∧ IsCompactlyContained U Ω ∧
      μ = (μH[1] : Measure (Euc (Fin 2))).restrict
        ((fun s : ℝ ↦ s • WithLp.toLp 2 ![1, 1]) '' Set.Ioo 0 1) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ (νInt νExt : Measure (Euc (Fin 2))),
        TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet U t)) νInt ∧
        TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (closure (parallelSet U t))ᶜ) νExt ∧
        νInt = ENNReal.ofReal (Real.sqrt 2) • Measure.dirac (t • WithLp.toLp 2 ![1, 1]) ∧
        νExt = Measure.dirac (t • WithLp.toLp 2 ![1, 1]) ∧ νExt < νInt ∧ νExt ≠ νInt := by
  let sqDiagVec : Euc (Fin 2) := WithLp.toLp 2 ![1, 1]
  let sqDiag : ℝ → Euc (Fin 2) := fun s ↦ s • sqDiagVec
  have hsq (s : ℝ) (i : Fin 2) : sqDiag s i = s := by fin_cases i <;> simp [sqDiag, sqDiagVec]
  have hnorm_vec : ‖sqDiagVec‖ = Real.sqrt 2 := by
    rw [PiLp.norm_eq_of_L2]; simp [sqDiagVec, Fin.sum_univ_two]; norm_num
  have hsq_cont : Continuous sqDiag := continuous_id.smul continuous_const
  let Ω : Set (Euc (Fin 2)) := Metric.ball 0 4; let Γ : Set (Euc (Fin 2)) := sqDiag '' Set.Ioo 0 1
  let U : Set (Euc (Fin 2)) := openCube (fun _ ↦ 0) (fun _ ↦ 2)
  let μ : Measure (Euc (Fin 2)) := (μH[1] : Measure (Euc (Fin 2))).restrict Γ
  have hΩ : IsOpen Ω := Metric.isOpen_ball; have hU : IsOpen U := isOpen_openCube _ _
  have hU_cc : IsCompactlyContained U Ω := by
    rw [isCompactlyContained_iff, closure_openCube (fun _ ↦ by norm_num)]
    refine ⟨isCompact_closedCube _ _, fun x hx ↦ ?_⟩; have hx' := mem_closedCube.mp hx
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; exact (Real.sqrt_lt' (by norm_num)).mpr
      (by nlinarith [(hx' 0).1, (hx' 0).2, (hx' 1).1, (hx' 1).2])
  have hΓ_sub_Ω : Γ ⊆ Ω := (show Γ ⊆ U from by
    rintro _ ⟨s, hs, rfl⟩; exact mem_openCube.mpr fun i ↦ by
      rw [hsq s i]; exact ⟨hs.1, hs.2.trans_le (by norm_num)⟩).trans hU_cc.subset
  have hμ_eq_map : μ = ENNReal.ofReal (Real.sqrt 2) •
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map sqDiag) := by
    ext B hB; rw [Measure.restrict_apply hB, smul_apply, smul_eq_mul,
      Measure.map_apply hsq_cont.measurable hB, Measure.restrict_apply (hsq_cont.measurable hB),
      show B ∩ Γ = (fun r : ℝ ↦ r • sqDiagVec) '' (sqDiag ⁻¹' B ∩ Set.Ioo 0 1) by
        ext y; simp only [Γ, Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨hyB, s, hs, hys⟩ ↦ ⟨s, ⟨hys ▸ hyB, hs⟩, hys⟩,
          fun ⟨s, ⟨hsB, hs⟩, hys⟩ ↦ ⟨hys ▸ hsB, s, hs, hys⟩⟩,
      hausdorffMeasure_smul_right_image, hausdorffMeasure_real, ENNReal.smul_def, smul_eq_mul,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hnorm_vec]
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [hμ_eq_map, smul_apply, smul_eq_mul, Measure.map_apply hsq_cont.measurable .univ,
      Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hμ_conc : IsMeasureConcentratedOn μ Ω := isMeasureConcentratedOn_iff.mpr <| by
    rw [Measure.restrict_apply hΩ.measurableSet.compl,
      show Ωᶜ ∩ Γ = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hn, hΓ⟩ ↦ hn (hΓ_sub_Ω hΓ),
      measure_empty]
  have hflux : IsCauchyFlux Ω 0 μ (fun _ _ ↦ 0) :=
    isCauchyFlux_iff.mpr ⟨hΩ, isConcentratedOn_zero _, hμ_conc, hμ_fin, fun _ _ _ ↦ by simp,
      fun _ _ _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ ↦ rfl,
      fun _ _ _ _ _ _ _ ↦ by simp [Measure.real]⟩
  have hint_A (A : Set (Euc (Fin 2))) (hA : MeasurableSet A) (ε : ℝ) (hε : 0 < ε)
      (φ : Euc (Fin 2) → ℝ) (hφ : Continuous φ) :
      ∫ x, φ x ∂(ENNReal.ofReal ε⁻¹ • μ.restrict A) =
        ε⁻¹ * (Real.sqrt 2 * ∫ s in Set.Ioo 0 1 ∩ sqDiag ⁻¹' A, (φ ∘ sqDiag) s ∂volume) := by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le),
      hμ_eq_map, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg 2),
      setIntegral_map hA hφ.aestronglyMeasurable hsq_cont.aemeasurable,
      Measure.restrict_restrict (hsq_cont.measurable hA), Set.inter_comm]; rfl
  refine ⟨Ω, U, 0, μ, fun _ _ ↦ 0, hflux, hU, hU_cc, rfl, fun t ht ↦ ?_⟩
  have hdirac_conc : IsMeasureConcentratedOn (Measure.dirac (sqDiag t)) Ω := by
    rw [isMeasureConcentratedOn_iff, Measure.dirac_apply' _ hΩ.measurableSet.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hΓ_sub_Ω ⟨t, ht, rfl⟩))]
  let νInt : Measure (Euc (Fin 2)) := ENNReal.ofReal (Real.sqrt 2) • Measure.dirac (sqDiag t)
  let νExt : Measure (Euc (Fin 2)) := Measure.dirac (sqDiag t)
  have hνInt_fin : IsFiniteMeasure νInt := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ]; simp [ENNReal.ofReal_lt_top]⟩
  have hint_lim :
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet U t)) νInt := by
    refine tendstoWeakStarOn_iff.mpr ⟨hdirac_conc.smul _, hνInt_fin, fun φ hφ _ _ ↦ ?_⟩
    have havg := (tendsto_continuous_interval_avg (hφ.comp hsq_cont) (a := fun _ ↦ t)
      (b := fun ε ↦ t + ε) (fun ε hε ↦ ⟨le_rfl, by linarith, by ring⟩)).const_mul (Real.sqrt 2)
    rw [show Real.sqrt 2 * (φ ∘ sqDiag) t = ∫ x, φ x ∂νInt by
      simp [νInt, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)]] at havg
    refine havg.congr' ?_; filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with ε ⟨hε_pos, hε_lt⟩
    have hte_lt : t + ε < 1 := by linarith
    have hpar_te : parallelSet (parallelSet U t) ε =
        openCube (fun _ ↦ t + ε) (fun _ ↦ 2 - (t + ε)) := by
      rw [parallelSet_parallelSet hU ht.1 hε_pos, parallelSet_unitSquare_eq (add_pos ht.1 hε_pos)]
    let A : Set (Euc (Fin 2)) := Ω ∩ (parallelSet U t \ closure (parallelSet (parallelSet U t) ε))
    have hA_meas : MeasurableSet A :=
      hΩ.measurableSet.inter ((isOpen_parallelSet hU t).sdiff isClosed_closure).measurableSet
    have hpre_A : Set.Ioo (0 : ℝ) 1 ∩ sqDiag ⁻¹' A = Set.Ioo t (t + ε) := by
      dsimp only [A]; rw [hpar_te, parallelSet_unitSquare_eq ht.1,
        closure_openCube (fun _ : Fin 2 ↦ show t + ε < 2 - (t + ε) by linarith)]
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage, Set.mem_sdiff,
        mem_openCube, mem_closedCube, Set.mem_Icc, hsq]
      exact ⟨fun ⟨_, _, hgt, hnc⟩ ↦ ⟨(hgt 0).1,
          by by_contra! hge; exact hnc fun _ ↦ ⟨hge, by linarith⟩⟩,
        fun ⟨hst, hste⟩ ↦ ⟨⟨ht.1.trans hst, hste.trans hte_lt⟩,
          hΓ_sub_Ω ⟨s, ⟨ht.1.trans hst, hste.trans hte_lt⟩, rfl⟩,
          fun _ ↦ ⟨hst, by linarith⟩, fun hcl ↦ by linarith [(hcl 0).1]⟩⟩
    rw [collarScaledMeasure_def, hint_A A hA_meas ε hε_pos φ hφ, hpre_A]; ring
  have hext_lim : TendstoWeakStarOn Ω (𝓝[>] 0)
      (collarScaledMeasure Ω μ (closure (parallelSet U t))ᶜ) νExt := by
    refine tendstoWeakStarOn_iff.mpr ⟨hdirac_conc, inferInstance, fun φ hφ _ _ ↦ ?_⟩
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hscale : Tendsto (fun ε : ℝ ↦ ε / Real.sqrt 2) (𝓝[>] 0) (𝓝[>] 0) := by
      simpa [div_eq_inv_mul] using tendsto_mul_nhdsGT (inv_pos.mpr hsqrt2_pos)
    have havg := (tendsto_continuous_interval_avg (hφ.comp hsq_cont) (a := fun δ ↦ t - δ)
      (b := fun _ ↦ t) (fun δ hδ ↦ ⟨by linarith, le_rfl, by ring⟩)).comp hscale
    rw [show (φ ∘ sqDiag) t = ∫ x, φ x ∂νExt by simp [νExt]] at havg; refine havg.congr' ?_
    let K : Set (Euc (Fin 2)) := closedCube (fun _ ↦ t) (fun _ ↦ 2 - t)
    let W : Set (Euc (Fin 2)) := (closure (parallelSet U t))ᶜ
    have hcl_eq : closure (parallelSet U t) = K := by
      rw [parallelSet_unitSquare_eq ht.1, closure_openCube (fun _ ↦ by linarith [ht.2])]
    have hW_eq : W = Kᶜ := congrArg compl hcl_eq
    have htK : sqDiag t ∈ K := mem_closedCube.mpr fun i ↦ by
      rw [hsq t i]; exact ⟨le_rfl, by linarith [ht.2]⟩
    filter_upwards [Ioo_mem_nhdsGT (mul_pos ht.1 hsqrt2_pos)] with ε ⟨hε_pos, hε_lt⟩
    let δ : ℝ := ε / Real.sqrt 2; have hδ_lt : δ < t := (div_lt_iff₀ hsqrt2_pos).mpr hε_lt
    let B : Set (Euc (Fin 2)) := Ω ∩ (W \ closure (parallelSet W ε))
    have hB_meas : MeasurableSet B :=
      hΩ.measurableSet.inter (isClosed_closure.isOpen_compl.sdiff isClosed_closure).measurableSet
    let P : Set ℝ := Set.Ioo 0 1 ∩ sqDiag ⁻¹' B
    have hcl_par_sub : closure (parallelSet W ε) ⊆ (Metric.ball (sqDiag t) ε)ᶜ :=
      closure_minimal (fun z hz ↦ by
        obtain ⟨hzW, hd⟩ := (parallelSet_of_pos W hε_pos) ▸ hz
        rw [infEDist_frontier_compl_closure hzW, ← Metric.infEDist_closure, hcl_eq] at hd
        have hlt := hd.trans_le (Metric.infEDist_le_edist_of_mem htK); rw [edist_dist] at hlt
        simpa [Metric.mem_ball, dist_comm] using
          ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε_pos.le).mp hlt).le)
        Metric.isOpen_ball.isClosed_compl
    have hsub1 : Set.Ioo (t - δ) t ⊆ P := fun s hs ↦ by
      have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans ht.2⟩
      have hdist_st : dist (sqDiag s) (sqDiag t) < ε := by
        rw [dist_eq_norm, show sqDiag s - sqDiag t = (s - t) • sqDiagVec by simp [sqDiag, sub_smul],
          norm_smul, Real.norm_eq_abs, hnorm_vec, abs_of_neg (sub_neg.mpr hs.2)]
        simpa [δ, div_mul_cancel₀ _ hsqrt2_pos.ne'] using
          mul_lt_mul_of_pos_right (show t - s < δ by linarith [hs.1]) hsqrt2_pos
      refine ⟨hs01, hΓ_sub_Ω ⟨s, hs01, rfl⟩, ?_, fun hcl ↦ hcl_par_sub hcl hdist_st⟩
      rw [hW_eq, Set.mem_compl_iff]; intro hsK; have h0 := (mem_closedCube.mp hsK 0).1
      rw [hsq s 0] at h0; linarith [hs.2]
    have hsub2 : P ⊆ Set.Icc (t - δ) t := fun s ⟨hs01, _, hsW, hs_ncl⟩ ↦ by
      have hst : s < t := by
        by_contra! hge; exact (hW_eq ▸ hsW) (mem_closedCube.mpr fun i ↦ by
          rw [hsq s i]; exact ⟨hge, by linarith [hs01.2, ht.2]⟩)
      have hle_edist : Metric.infEDist (sqDiag s) K ≤ ENNReal.ofReal ε := by
        by_contra! hgt; apply hs_ncl (subset_closure ?_); rw [parallelSet_of_pos W hε_pos]
        exact ⟨hsW, by rwa [infEDist_frontier_compl_closure hsW, ← Metric.infEDist_closure, hcl_eq]⟩
      have hlb : ENNReal.ofReal ((t - s) * Real.sqrt 2) ≤ Metric.infEDist (sqDiag s) K := by
        refine le_iInf₂ fun y hy ↦ ?_; rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
        have hy' := mem_closedCube.mp hy; rw [dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, hsq, Real.norm_eq_abs, sq_abs]
        have hsq2 : ((t - s) * Real.sqrt 2) ^ 2 = 2 * (t - s) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
        exact Real.le_sqrt_of_sq_le (by nlinarith [(hy' 0).1, (hy' 1).1])
      have hts : t - s ≤ δ := (le_div_iff₀ hsqrt2_pos).mpr
        ((ENNReal.ofReal_le_ofReal_iff hε_pos.le).mp (hlb.trans hle_edist))
      exact ⟨by linarith, hst.le⟩
    have hP_ae : P =ᵐ[volume] Set.Ioo (t - δ) t := ae_eq_set.mpr
      ⟨measure_mono_null (Set.sdiff_subset_sdiff hsub2 Subset.rfl)
        (ae_eq_set.mp Ioo_ae_eq_Icc.symm).1, by simp [Set.sdiff_eq_empty.mpr hsub1]⟩
    simp only [Function.comp_apply, collarScaledMeasure_def]
    rw [hint_A B hB_meas ε hε_pos φ hφ, setIntegral_congr_set hP_ae]
    simp only [Function.comp_apply, δ]; field_simp [hsqrt2_pos.ne']
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hle : νExt ≤ νInt := fun S ↦ by
    simpa [νExt, νInt, mul_comm] using mul_le_mul_right
      (ENNReal.one_le_ofReal.mpr h1_lt_sqrt2.le) (Measure.dirac (sqDiag t) S)
  have hne : νExt ≠ νInt := fun heq ↦ by
    have hu := congrArg (fun m : Measure (Euc (Fin 2)) ↦ (m Set.univ).toReal) heq
    simp only [νExt, νInt, smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ,
      Set.indicator_univ, Pi.one_apply, mul_one, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)] at hu; linarith
  exact ⟨νInt, νExt, hint_lim, hext_lim, rfl, rfl, lt_of_le_of_ne hle hne, hne⟩

end SquareDiagonalCounterexample

/-! ### 4. Hausdorff area bounds for Cauchy fluxes -/

section HausdorffAreaBounds

variable {n : ℕ}

/-- **Hausdorff area bound for a Cauchy flux** (Remark 7.5, `\label{rem:eta_bound_lp}`). -/
theorem abs_cauchyFlux_le_setIntegral_hausdorff {Ω V S : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ ν : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} {h : Euc (Fin n) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (hV : V ∈ adaptedOpenClass Ω μ)
    (hν : IsCollarWeakStarLimit Ω μ V ν)
    (hν_le : ν ≤ ((μH[(n : ℝ) - 1]).restrict (frontier V)).withDensity
      (fun x ↦ ENNReal.ofReal (h x)))
    (hS : MeasurableSet S) (hSV : S ⊆ frontier V) (hh_nn : ∀ x ∈ S, 0 ≤ h x)
    (hh_int : IntegrableOn h S (μH[(n : ℝ) - 1])) :
    |ℱ V S| ≤ ∫ x in S, h x ∂(μH[(n : ℝ) - 1]) := by
  have hflux_le := hℱ.abs_le_collarWeakStarLimit hV hν hS hSV
  have hS_le : ν S ≤ ∫⁻ x in S, ENNReal.ofReal (h x) ∂(μH[(n : ℝ) - 1]) :=
    (hν_le S).trans_eq <| (withDensity_apply _ hS).trans <| by
      rw [Measure.restrict_restrict hS, Set.inter_eq_left.mpr hSV]
  have hlint_lt : ∫⁻ x in S, ENNReal.ofReal (h x) ∂(μH[(n : ℝ) - 1]) < ⊤ :=
    (setLIntegral_mono' hS fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn x hx)]).trans_lt hh_int.hasFiniteIntegral
  have hint_eq := integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' hS).mpr (ae_of_all _ hh_nn)) hh_int.aestronglyMeasurable
  exact hflux_le.trans ((ENNReal.toReal_mono hlint_lt.ne hS_le).trans_eq hint_eq.symm)

/-- **Almost-everywhere Hausdorff area bound on parallel sets** (Remark 7.5). -/
theorem ae_abs_cauchyFlux_parallelSet_le_setIntegral_hausdorff {Ω U : Set (Euc (Fin n))}
    {σ : SignedMeasure (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} {h : Euc (Fin n) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U) (hUΩ : IsCompactlyContained U Ω)
    (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hslice : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (parallelSet U t))
        (((μH[(n : ℝ) - 1]).restrict (frontier (parallelSet U t))).withDensity
          (fun x ↦ ENNReal.ofReal (h x)))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      parallelSet U t ∈ strongAdaptedOpenClass Ω μ ∧
      IntegrableOn h (frontier (parallelSet U t)) (μH[(n : ℝ) - 1]) ∧
      ∀ S, MeasurableSet S → S ⊆ frontier (parallelSet U t) →
        |ℱ (parallelSet U t) S| ≤ ∫ x in S, h x ∂(μH[(n : ℝ) - 1]) := by
  let _ := hℱ.isFiniteMeasure_mu
  rw [ae_restrict_iff' measurableSet_Ioi] at hslice ⊢
  filter_upwards [hslice] with t ht ht_pos; have hweak := ht ht_pos
  have hUt_str := mem_strongAdaptedOpenClass_of_tendstoWeakStarOn hℱ.isOpen_domain
    (isOpen_parallelSet hU t) (hUΩ.mono_left (parallelSet_subset_self U ht_pos.le)) hweak
  have hlint_lt :
      ∫⁻ x in frontier (parallelSet U t), ENNReal.ofReal (h x) ∂(μH[(n : ℝ) - 1]) < ⊤ := by
    have hu := hweak.isFiniteMeasure.measure_univ_lt_top
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hint_fr : IntegrableOn h (frontier (parallelSet U t)) (μH[(n : ℝ) - 1]) :=
    ⟨hh_meas.aestronglyMeasurable, (lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn x)]).trans_lt hlint_lt⟩
  exact ⟨hUt_str, hint_fr, fun S hS hSU ↦ abs_cauchyFlux_le_setIntegral_hausdorff hℱ
    (strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ hUt_str)
    (.of_tendstoWeakStarOn_nhdsWithin hweak) le_rfl hS hSU (fun x _ ↦ hh_nn x)
    (hint_fr.mono_set hSU)⟩

end HausdorffAreaBounds

end Papers.arxiv_2410_09214
