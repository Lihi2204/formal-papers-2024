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

public import Papers.arxiv_2405_18341.DarbouxStieltjes
public import Papers.arxiv_2405_18341.Properties
public import Papers.arxiv_2405_18341.SaltusDecomposition

import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Convergence Theorems, Continuous Agreements, and Reduced Saltus Integrators

This module formalizes uniform convergence in the integrand and `BV`-norm convergence in the
integrator (Section 6), integrability of continuous functions and agreement between `RDS` and
interior `DS` for continuous integrators or integrands (Sections 4 and 7), and point-mass
evaluation of the RDS integral against Heaviside and reduced saltus integrators (Section 7),
following David Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral*
(`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.rdsIntegrableOn_of_tendstoUniformlyOn`,
  `Papers.arxiv_2405_18341.tendsto_rdsIntegral_of_tendstoUniformlyOn`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_of_tendstoBVNorm`,
  `Papers.arxiv_2405_18341.tendsto_rdsIntegral_of_tendstoBVNorm`: uniform and `BV`-norm
  convergence theorems.
* `Papers.arxiv_2405_18341.rdsIntegrableOn_of_continuousOn`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_dsIntegrableOn_of_continuousOn_integrator`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_dsIntegral_of_continuousOn_integrator`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_dsIntegrableOn_of_continuousOn_integrand`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_dsIntegral_of_continuousOn_integrand`: continuity
  theorems and agreement with interior `DS`.
* `Papers.arxiv_2405_18341.rdsIntegral_heavisideFun_sub_of_mem_Ioo`,
  `Papers.arxiv_2405_18341.rdsIntegral_heavisideFun_sub_endpoint`,
  `Papers.arxiv_2405_18341.SaltusSet.rdsIntegral_saltusFun`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_dirichletFun_of_isReducedSaltusFun`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_continuousPart`: Heaviside and saltus integrators.

## Source correspondence

* Section 4, `\label{thm:RDSiffDSintegrand}`: continuous
  integrator and integrand agreement between `RDS` and interior `DS`.
* Section 6, `\label{thm:convintegrator}`: uniform and `BV`-norm
  convergence theorems.
* Section 7, `\label{lem:RDSGalpha}`: continuous integrands, Heaviside and
  reduced saltus integrators, Dirichlet integrability, and `Gα` reduction.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology ENNReal NNReal

private lemma boundedVariationOn_of_monotoneOn_Icc {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr
      ⟨((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
          (hα (Set.left_mem_Icc.mpr hab) hx hx.1),
        (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)
private lemma boundedVariationOn_const_mul_Icc {a b : ℝ} (r : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    BoundedVariationOn (fun x ↦ r * α x) (Set.Icc a b) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |r|) fun x y ↦ by
    simp [Real.dist_eq, ← mul_sub, abs_mul]).comp_boundedVariationOn hα
private lemma exists_pos_abs_bound {a b : ℝ} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : ∃ M > 0, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf
  exact ⟨max C 1, by positivity, fun x hx ↦ by
    simpa [Real.dist_eq] using (Metric.mem_closedBall.mp (hC ⟨x, hx, rfl⟩)).trans (le_max_left C 1)⟩
private lemma exists_uniform_mesh_lt {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ P : IntervalPartition a b, P.mesh < δ := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hN_gt; exact (div_pos (sub_pos.mpr hab) hδ).not_gt hN_gt
  refine ⟨IntervalPartition.uniform hab N hN, ?_⟩; rw [IntervalPartition.mesh_uniform]
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hN)).mpr (((div_lt_iff₀ hδ).mp hN_gt).trans_eq (mul_comm ..))
private lemma sum_fin_sub_castSucc : ∀ (m : ℕ) (u : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (u i.succ - u i.castSucc) = u (Fin.last m) - u 0
  | 0, _ => by simp
  | m + 1, u => by
    rw [Fin.sum_univ_castSucc]; have ih := sum_fin_sub_castSucc m (fun j ↦ u j.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero, Fin.succ_last] at ih ⊢; linarith
private lemma sum_pts_sub_local {a b : ℝ} (P : IntervalPartition a b) (g : ℝ → ℝ) :
    ∑ i : Fin P.n, (g (P.pts i.succ) - g (P.pts i.castSucc)) = g b - g a := by
  simpa using sum_fin_sub_castSucc P.n (g ∘ P.pts)
private lemma mkStep_mem_stepSets {a b : ℝ} (P : IntervalPartition a b) (f : ℝ → ℝ)
    {hi lo : Fin P.n → ℝ} (hhi : ∀ j, ∀ x ∈ P.openCell j, f x ≤ hi j)
    (hlo : ∀ j, ∀ x ∈ P.openCell j, lo j ≤ f x) :
    P.mkStep (fun i ↦ f (P.pts i)) hi ∈ upperStepSet a b f ∧
      P.mkStep (fun i ↦ f (P.pts i)) lo ∈ lowerStepSet a b f := by
  refine ⟨⟨isStepFun_iff_exists_partition.mpr ⟨P, P.isStepOnPartition_mkStep _ _⟩, fun x hx ↦ ?_⟩,
    ⟨isStepFun_iff_exists_partition.mpr ⟨P, P.isStepOnPartition_mkStep _ _⟩, fun x hx ↦ ?_⟩⟩
  · rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j, hj, -⟩
    · obtain ⟨i, rfl⟩ := IntervalPartition.mem_pointSet.mp hxP; simp
    · rw [P.mkStep_of_mem_openCell _ _ hj]; exact hhi j x hj
  · rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j, hj, -⟩
    · obtain ⟨i, rfl⟩ := IntervalPartition.mem_pointSet.mp hxP; simp
    · rw [P.mkStep_of_mem_openCell _ _ hj]; exact hlo j x hj
private lemma rdsIntegrableOn_and_eq_of_bracket_mono {a b I : ℝ} {f α : ℝ → ℝ} (hab : a < b)
    (hα : MonotoneOn α (Set.Icc a b))
    (h : ∀ ε > 0, ∃ u v : ℝ → ℝ, IsStepBracket a b f u v ∧ rdsStepIntegral a b (u - v) α < ε ∧
      rdsStepIntegral a b v α ≤ I ∧ I ≤ rdsStepIntegral a b u α) :
    RDSIntegrableOn f α a b ∧ rdsIntegral a b f α = I := by
  have hbv := boundedVariationOn_of_monotoneOn_Icc hα; obtain ⟨_, _, huv₀, -⟩ := h 1 zero_lt_one
  have hint := (rdsIntegrableOn_iff_exists_stepBracket hab hα huv₀.isBounded_image).mpr
    fun ε hε ↦ let ⟨u, v, huv, hlt, _⟩ := h ε hε; ⟨u, v, huv, hlt⟩
  refine ⟨hint, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  obtain ⟨u, v, huv, hlt, hlo, hhi⟩ := h ε hε
  have hs := rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hα hint huv
  rw [rdsStepIntegral_sub hbv huv.1.1 huv.2.1] at hlt; rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Section 6: Uniform and bounded-variation norm convergence theorems -/

private lemma rdsIntegrableOn_of_tendstoUniformlyOn_mono {a b : ℝ} {fseq : ℕ → ℝ → ℝ}
    {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) (hint : ∀ k, RDSIntegrableOn (fseq k) α a b)
    (hunif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) : RDSIntegrableOn f α a b := by
  have hab := (hint 0).lt_endpoints; have hbv := boundedVariationOn_of_monotoneOn_Icc hα
  obtain ⟨K₀, hK₀⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif 1 zero_lt_one).exists
  obtain ⟨M₀, _, hM₀⟩ := exists_pos_abs_bound (hint K₀).isBounded_image
  have hf_bdd : Bornology.IsBounded (f '' Set.Icc a b) :=
    Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M₀ + 1).subset fun _ ⟨x, hx, hfx⟩ ↦ by
      have hd : |f x - fseq K₀ x| < 1 := by simpa [Real.dist_eq] using hK₀ x hx
      have htri : |f x| ≤ |f x - fseq K₀ x| + |fseq K₀ x| := by
        simpa using abs_add_le (f x - fseq K₀ x) (fseq K₀ x)
      rw [← hfx, Metric.mem_closedBall, Real.dist_eq, sub_zero]; linarith [hM₀ x hx]
  rcases (sub_nonneg.mpr (hα ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)).eq_or_lt with hz | hpos
  · exact rdsIntegrableOn_of_eqOn_const hab hf_bdd fun x hx ↦
      le_antisymm ((hα hx ⟨hab.le, le_rfl⟩ hx.2).trans (by linarith))
        (hα ⟨le_rfl, hab.le⟩ hx hx.1)
  · refine (rdsIntegrableOn_iff_exists_stepBracket hab hα hf_bdd).mpr fun ε hε ↦ ?_
    let δ := ε / (3 * (α b - α a)); have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨K, hK⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif δ hδ).exists
    obtain ⟨uK, vK, ⟨huK, hvK⟩, hltK⟩ := (rdsIntegrableOn_iff_exists_stepBracket hab hα
      (hint K).isBounded_image).mp (hint K) (ε / 3) (by positivity)
    have hcδ := isStepFun_const hab δ
    refine ⟨uK + fun _ ↦ δ, vK - fun _ ↦ δ,
      ⟨⟨huK.1.add hcδ, fun x hx ↦ by
          have hd : |f x - fseq K x| < δ := by simpa [Real.dist_eq] using hK x hx
          simp only [Pi.add_apply]; linarith [(abs_lt.mp hd).2, huK.2 x hx]⟩,
        ⟨hvK.1.sub hcδ, fun x hx ↦ by
          have hd : |f x - fseq K x| < δ := by simpa [Real.dist_eq] using hK x hx
          simp only [Pi.sub_apply]; linarith [(abs_lt.mp hd).1, hvK.2 x hx]⟩⟩, ?_⟩
    rw [show (uK + fun _ ↦ δ) - (vK - fun _ ↦ δ) = (uK - vK) + fun _ ↦ 2 * δ by ext x; simp; ring,
      rdsStepIntegral_add hbv (huK.1.sub hvK.1) (isStepFun_const hab (2 * δ)),
      rdsStepIntegral_const_eq_mul_sub hab hbv (2 * δ)]
    have hcancel : 2 * δ * (α b - α a) = 2 * ε / 3 := by dsimp [δ]; field_simp
    linarith
/-- Uniform convergence on `[a, b]` of RDS-integrable functions preserves `RDSIntegrableOn`. -/
theorem rdsIntegrableOn_of_tendstoUniformlyOn {a b : ℝ} {fseq : ℕ → ℝ → ℝ} {f α : ℝ → ℝ}
    (hint : ∀ k, RDSIntegrableOn (fseq k) α a b)
    (hunif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) : RDSIntegrableOn f α a b := by
  have hab := (hint 0).lt_endpoints.le; have hα := (hint 0).boundedVariationOn
  exact (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mpr
    ⟨rdsIntegrableOn_of_tendstoUniformlyOn_mono (monotoneOn_posVariationFun hab hα)
        (fun k ↦ ((rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp (hint k)).1)
        hunif,
      rdsIntegrableOn_of_tendstoUniformlyOn_mono (monotoneOn_negVariationFun hab hα)
        (fun k ↦ ((rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp (hint k)).2)
        hunif⟩
/-- Uniform convergence of RDS-integrable integrands implies convergence of RDS integrals. -/
theorem tendsto_rdsIntegral_of_tendstoUniformlyOn {a b : ℝ} {fseq : ℕ → ℝ → ℝ} {f α : ℝ → ℝ}
    (hint : ∀ k, RDSIntegrableOn (fseq k) α a b)
    (hunif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    Filter.Tendsto (fun k ↦ rdsIntegral a b (fseq k) α) Filter.atTop
      (nhds (rdsIntegral a b f α)) := by
  have hf := rdsIntegrableOn_of_tendstoUniformlyOn hint hunif; have hab := hf.lt_endpoints.le
  let V := variationFun a b α b
  have hV_nn : 0 ≤ V := by
    simpa [V, variationFun_left] using
      monotoneOn_variationFun hab hf.boundedVariationOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let η := ε / (V + 1); have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif η hη] with k hk
  rw [Real.dist_eq, ← rdsIntegral_sub (hint k) hf]
  have hbd : ∀ x ∈ Set.Icc a b, |(fseq k - f) x| ≤ η := fun x hx ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using (hk x hx).le
  refine (abs_rdsIntegral_le_mul_variation ((hint k).sub hf) hbd).trans_lt ?_
  rw [show η * V = ε * (V / (V + 1)) by dsimp [η]; ring]
  exact mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).mpr (by linarith))

private lemma rdsIntegrableOn_of_tendstoBVNorm_mono {a b : ℝ} {f : ℝ → ℝ} {βseq : ℕ → ℝ → ℝ}
    {β : ℝ → ℝ} (hβ : MonotoneOn β (Set.Icc a b))
    (hβseq : ∀ k, MonotoneOn (βseq k) (Set.Icc a b)) (hconv : TendstoBVNorm a b βseq β)
    (hint : ∀ k, RDSIntegrableOn f (βseq k) a b) : RDSIntegrableOn f β a b := by
  have hab := (hint 0).lt_endpoints; have hf_bdd := (hint 0).isBounded_image
  obtain ⟨M, _, hfM⟩ := exists_pos_abs_bound hf_bdd
  obtain ⟨hbvβ, hlim⟩ := (tendstoBVNorm_def a b βseq β).mp hconv
  refine (rdsIntegrableOn_iff_exists_stepBracket hab hβ hf_bdd).mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε / (3 * M)) (div_pos hε (by positivity))
  have hbvK : bvNorm a b (βseq K - β) < ε / (3 * M) := by
    simpa [Real.dist_eq, abs_of_nonneg (bvNorm_nonneg hab.le _)] using hK K le_rfl
  obtain ⟨u, v, hu, hv, hbd, hstepK⟩ :=
    (hint K).exists_stepBracket_bdd (hβseq K) hfM (ε / 3) (by positivity)
  refine ⟨u, v, ⟨⟨hu, fun x hx ↦ (hbd x hx).2.2.1⟩, ⟨hv, fun x hx ↦ (hbd x hx).2.1⟩⟩, ?_⟩
  have huv := hu.sub hv; have hbvK_on := (hint K).boundedVariationOn
  have hbv_diff := hbvβ.sub hbvK_on
  have hsplit : rdsStepIntegral a b (u - v) β =
      rdsStepIntegral a b (u - v) (βseq K) + rdsStepIntegral a b (u - v) (β - βseq K) :=
    (rdsStepIntegral_congr (Set.eqOn_refl (u - v) _) (fun x _ ↦ by simp)).trans
      (rdsStepIntegral_integrator_add hbvK_on hbv_diff huv)
  have hdiff_bdd : ∀ x ∈ Set.Icc a b, |(u - v) x| ≤ 2 * M := fun x hx ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hbd x hx; simp only [Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have herr : |rdsStepIntegral a b (u - v) (β - βseq K)| ≤ 2 * M * bvNorm a b (βseq K - β) := by
    rw [rdsStepIntegral_eq_rdsIntegral hbv_diff huv]
    refine (abs_rdsIntegral_le_mul_variation (huv.rdsIntegrableOn hbv_diff) hdiff_bdd).trans ?_
    rw [variationFun_right hab.le]
    exact mul_le_mul_of_nonneg_left
      ((toReal_eVariationOn_le_bvNorm hab.le _).trans_eq (bvNorm_sub_comm a b β (βseq K)))
      (by positivity)
  have hmul : 2 * M * bvNorm a b (βseq K - β) < 2 * ε / 3 :=
    (mul_lt_mul_of_pos_left hbvK (by positivity)).trans_eq (by field_simp)
  linarith [le_abs_self (rdsStepIntegral a b (u - v) (β - βseq K))]
/-- Convergence of integrators in `bvNorm` preserves `RDSIntegrableOn`. -/
theorem rdsIntegrableOn_of_tendstoBVNorm {a b : ℝ} {f : ℝ → ℝ} {αseq : ℕ → ℝ → ℝ} {α : ℝ → ℝ}
    (hconv : TendstoBVNorm a b αseq α) (hint : ∀ k, RDSIntegrableOn f (αseq k) a b) :
    RDSIntegrableOn f α a b := by
  have hab := (hint 0).lt_endpoints.le
  have hseq_bv : ∀ k, BoundedVariationOn (αseq k) (Set.Icc a b) :=
    fun k ↦ (hint k).boundedVariationOn
  have hα := ((tendstoBVNorm_def a b αseq α).mp hconv).1
  exact (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mpr
    ⟨rdsIntegrableOn_of_tendstoBVNorm_mono (monotoneOn_posVariationFun hab hα)
        (fun k ↦ monotoneOn_posVariationFun hab (hseq_bv k)) (hconv.posVariationFun hab hseq_bv)
        (fun k ↦ ((rdsIntegrableOn_iff_posVariationFun_and_negVariationFun (hseq_bv k)).mp
          (hint k)).1),
      rdsIntegrableOn_of_tendstoBVNorm_mono (monotoneOn_negVariationFun hab hα)
        (fun k ↦ monotoneOn_negVariationFun hab (hseq_bv k)) (hconv.negVariationFun hab hseq_bv)
        (fun k ↦ ((rdsIntegrableOn_iff_posVariationFun_and_negVariationFun (hseq_bv k)).mp
          (hint k)).2)⟩
/-- Convergence of integrators in `bvNorm` implies convergence of RDS integrals. -/
theorem tendsto_rdsIntegral_of_tendstoBVNorm {a b : ℝ} {f : ℝ → ℝ} {αseq : ℕ → ℝ → ℝ} {α : ℝ → ℝ}
    (hconv : TendstoBVNorm a b αseq α) (hint : ∀ k, RDSIntegrableOn f (αseq k) a b) :
    Filter.Tendsto (fun k ↦ rdsIntegral a b f (αseq k)) Filter.atTop
      (nhds (rdsIntegral a b f α)) := by
  have hlim := rdsIntegrableOn_of_tendstoBVNorm hconv hint; have hab := hlim.lt_endpoints.le
  obtain ⟨M, hM_pos, hfM⟩ := exists_pos_abs_bound hlim.isBounded_image
  obtain ⟨_, hbv_lim⟩ := (tendstoBVNorm_def a b αseq α).mp hconv
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp hbv_lim (ε / M) (div_pos hε hM_pos)] with k hk
  rw [Real.dist_eq, ← rdsIntegral_integrator_sub (hint k) hlim]
  have hk' : bvNorm a b (αseq k - α) < ε / M := by
    simpa [Real.dist_eq, abs_of_nonneg (bvNorm_nonneg hab _)] using hk
  have hle := abs_rdsIntegral_le_mul_variation ((hint k).integrator_sub hlim) hfM
  rw [variationFun_right hab] at hle
  exact (hle.trans (mul_le_mul_of_nonneg_left
    (toReal_eVariationOn_le_bvNorm hab _) hM_pos.le)).trans_lt
    ((mul_lt_mul_of_pos_left hk' hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne'))

/-! ### Continuous integrands/integrators and agreement with the interior DS integral -/

private lemma rdsStepIntegral_mkStep_le_ds {a b : ℝ} (P : IntervalPartition a b) (f : ℝ → ℝ)
    {c : Fin P.n → ℝ} {β : ℝ → ℝ} (hβ : MonotoneOn β (Set.Icc a b))
    (hc : ∀ j : Fin P.n, f (P.pts j.castSucc) ≤ c j ∧ f (P.pts j.succ) ≤ c j) :
    rdsStepIntegral a b (P.mkStep (fun i ↦ f (P.pts i)) c) β ≤
      dsStepIntegral a b (P.mkStep (fun i ↦ f (P.pts i)) c) β := by
  have hab := P.lt_endpoints.le; have hbv := boundedVariationOn_of_monotoneOn_Icc hβ
  have huP := P.isStepOnPartition_mkStep (fun i ↦ f (P.pts i)) c
  have hsplit : ∑ i : Fin (P.n + 1), f (P.pts i) * alphaLengthSingleton a b β (P.pts i) =
      (∑ j : Fin P.n,
        f (P.pts j.castSucc) * (rightLimIcc a b β (P.pts j.castSucc) - β (P.pts j.castSucc))) +
      ∑ j : Fin P.n, f (P.pts j.succ) * (β (P.pts j.succ) - leftLimIcc a b β (P.pts j.succ)) := by
    have h1 : (∑ i : Fin (P.n + 1), f (P.pts i) * alphaLengthSingleton a b β (P.pts i)) =
        (∑ i : Fin (P.n + 1), f (P.pts i) * (rightLimIcc a b β (P.pts i) - β (P.pts i))) +
        ∑ i : Fin (P.n + 1), f (P.pts i) * (β (P.pts i) - leftLimIcc a b β (P.pts i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [alphaLengthSingleton_def]; ring
    rw [h1, Fin.sum_univ_castSucc, P.pts_last, rightLimIcc_right hab β, sub_self, mul_zero,
      add_zero, Fin.sum_univ_succ, P.pts_zero, leftLimIcc_left hab β, sub_self, mul_zero, zero_add]
  rw [rdsStepIntegral_eq_with hbv huP, dsStepIntegral_eq_with huP β,
    rdsStepIntegralWith_def, dsStepIntegralWith_def]
  simp only [P.mkStep_pts, P.cellVal_mkStep]
  rw [hsplit, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle1 := mul_le_mul_of_nonneg_right (hc j).1
    (sub_nonneg.mpr (self_le_rightLimIcc hβ (P.pts_mem_Icc j.castSucc)))
  have hle2 := mul_le_mul_of_nonneg_right (hc j).2
    (sub_nonneg.mpr (leftLimIcc_le_self hβ (P.pts_mem_Icc j.succ)))
  rw [alphaLengthIoo_def, classicalAlphaLength_def]; linarith
private theorem continuousOn_rds_and_eq_ds_mono {a b : ℝ} (hab : a < b) {f β : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hβ : MonotoneOn β (Set.Icc a b)) :
    RDSIntegrableOn f β a b ∧ rdsIntegral a b f β = dsIntegral a b f β := by
  have hf_bdd := (isCompact_Icc.image_of_continuousOn hf).isBounded
  have hucont := isCompact_Icc.uniformContinuousOn_of_continuous hf
  have hbvβ := boundedVariationOn_of_monotoneOn_Icc hβ
  have hds := (dsIntegrableOn_iff_dsIntegrableMono hβ).mp
    (dsIntegrableOn_of_continuousOn hab hf hbvβ)
  rcases (sub_nonneg.mpr (hβ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)).eq_or_lt with hz | hpos
  · have hEq : Set.EqOn β (fun _ ↦ β a) (Set.Icc a b) := fun x hx ↦
      le_antisymm ((hβ hx ⟨hab.le, le_rfl⟩ hx.2).trans (by linarith))
        (hβ ⟨le_rfl, hab.le⟩ hx hx.1)
    exact ⟨rdsIntegrableOn_of_eqOn_const hab hf_bdd hEq, by
      rw [rdsIntegral_eq_zero_of_eqOn_const hEq, dsIntegral_congr_integrator f hEq,
        dsIntegral_integrator_const]⟩
  · have hex : ∀ ε > 0, ∃ u v : ℝ → ℝ, IsStepBracket a b f u v ∧
        rdsStepIntegral a b u β ≤ dsStepIntegral a b u β ∧
        dsStepIntegral a b v β ≤ rdsStepIntegral a b v β ∧
        dsStepIntegral a b u β - dsStepIntegral a b v β < ε := fun ε hε ↦ by
      let η := ε / (2 * (β b - β a)); have hη : 0 < η := div_pos hε (by positivity)
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hucont η hη
      obtain ⟨P, hP⟩ := exists_uniform_mesh_lt hab hδ
      have hcl : ∀ j : Fin P.n, Bornology.IsBounded (f '' P.closedCell j) :=
        fun j ↦ hf_bdd.subset (Set.image_mono (P.closedCell_subset_Icc j))
      obtain ⟨hu_mem, hv_mem⟩ := mkStep_mem_stepSets P f
        (hi := fun j ↦ sSup (f '' P.closedCell j)) (lo := fun j ↦ sInf (f '' P.closedCell j))
        (fun j x hx ↦ le_csSup (hcl j).bddAbove ⟨x, P.openCell_subset_closedCell j hx, rfl⟩)
        (fun j x hx ↦ csInf_le (hcl j).bddBelow ⟨x, P.openCell_subset_closedCell j hx, rfl⟩)
      have hu_le := rdsStepIntegral_mkStep_le_ds P f hβ fun j ↦
        ⟨le_csSup (hcl j).bddAbove ⟨_, ⟨le_rfl, (P.pts_castSucc_lt_succ j).le⟩, rfl⟩,
          le_csSup (hcl j).bddAbove ⟨_, ⟨(P.pts_castSucc_lt_succ j).le, le_rfl⟩, rfl⟩⟩
      have hv_neg := rdsStepIntegral_mkStep_le_ds P (-f)
        (c := fun j ↦ -sInf (f '' P.closedCell j)) hβ fun j ↦
        ⟨neg_le_neg (csInf_le (hcl j).bddBelow ⟨_, ⟨le_rfl, (P.pts_castSucc_lt_succ j).le⟩, rfl⟩),
          neg_le_neg (csInf_le (hcl j).bddBelow ⟨_, ⟨(P.pts_castSucc_lt_succ j).le, le_rfl⟩, rfl⟩)⟩
      have hmk_neg : P.mkStep (fun i ↦ (-f) (P.pts i)) (fun j ↦ -sInf (f '' P.closedCell j)) =
          fun x ↦ (-1 : ℝ) * P.mkStep (fun i ↦ f (P.pts i))
            (fun j ↦ sInf (f '' P.closedCell j)) x := by
        ext x; rw [P.mkStep_def, P.mkStep_def]; split_ifs <;> simp
      rw [hmk_neg, rdsStepIntegral_const_mul hbvβ hv_mem.1 (-1),
        dsStepIntegral_const_mul (-1) hv_mem.1] at hv_neg
      refine ⟨_, _, ⟨hu_mem, hv_mem⟩, hu_le, by linarith, ?_⟩
      rw [dsStepIntegral_eq_with (P.isStepOnPartition_mkStep _ _) β,
        dsStepIntegral_eq_with (P.isStepOnPartition_mkStep _ _) β,
        dsStepIntegralWith_def, dsStepIntegralWith_def, ← Finset.sum_sub_distrib]
      simp only [P.cellVal_mkStep, classicalAlphaLength_def]
      have hosc : ∀ j : Fin P.n, sSup (f '' P.closedCell j) - sInf (f '' P.closedCell j) ≤ η := by
        intro j; rw [sub_le_iff_le_add]
        refine csSup_le ((P.closedCell_nonempty j).image f) fun _ ⟨x, hx, hfx⟩ ↦ ?_
        rw [← hfx, ← sub_le_iff_le_add']
        refine le_csInf ((P.closedCell_nonempty j).image f) fun _ ⟨y, hy, hfy⟩ ↦ ?_
        have hxy : |x - y| ≤ P.pts j.succ - P.pts j.castSucc :=
          abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
        have hfxy := huc x (P.closedCell_subset_Icc j hx) y (P.closedCell_subset_Icc j hy)
          ((Real.dist_eq x y).trans_lt (hxy.trans_lt ((P.sub_le_mesh j).trans_lt hP)))
        rw [Real.dist_eq] at hfxy; rw [← hfy]; linarith [(abs_lt.mp hfxy).2]
      have hsum_le := calc
        ∑ j : Fin P.n, (sSup (f '' P.closedCell j) * (β (P.pts j.succ) - β (P.pts j.castSucc)) -
            sInf (f '' P.closedCell j) * (β (P.pts j.succ) - β (P.pts j.castSucc)))
          = ∑ j : Fin P.n, (sSup (f '' P.closedCell j) - sInf (f '' P.closedCell j)) *
              (β (P.pts j.succ) - β (P.pts j.castSucc)) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j : Fin P.n, η * (β (P.pts j.succ) - β (P.pts j.castSucc)) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hosc j)
              (sub_nonneg.mpr (hβ (P.pts_mem_Icc j.castSucc) (P.pts_mem_Icc j.succ)
                (P.pts_castSucc_lt_succ j).le))
        _ = η * (β b - β a) := by rw [← Finset.mul_sum, sum_pts_sub_local P β]
      have hhalf : η * (β b - β a) = ε / 2 := by dsimp [η]; field_simp
      linarith
    have hrds := (rdsIntegrableOn_iff_exists_stepBracket hab hβ hf_bdd).mpr fun ε hε ↦ by
      obtain ⟨u, v, huv, hu_le, hv_le, hgap⟩ := hex ε hε
      exact ⟨u, v, huv, by rw [rdsStepIntegral_sub hbvβ huv.1.1 huv.2.1]; linarith⟩
    refine ⟨hrds, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
    obtain ⟨u, v, huv, hu_le, hv_le, hgap⟩ := hex ε hε
    have hs_rds := rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hβ hrds huv
    have hd_lo := (dsStepIntegral_le_dsLowerIntegral hf_bdd hβ huv.2).trans_eq
      hds.dsIntegral_eq_lower.symm
    have hd_hi := hds.dsIntegral_eq_upper.trans_le
      (dsUpperIntegral_le_dsStepIntegral hf_bdd hβ huv.1)
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
/-- Every continuous function on `[a, b]` (`a < b`) belongs to `RDS_α[a, b]` for `α ∈ BV[a, b]`. -/
theorem rdsIntegrableOn_of_continuousOn {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hα : BoundedVariationOn α (Set.Icc a b)) :
    RDSIntegrableOn f α a b :=
  (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mpr
    ⟨(continuousOn_rds_and_eq_ds_mono hab hf (monotoneOn_posVariationFun hab.le hα)).1,
      (continuousOn_rds_and_eq_ds_mono hab hf (monotoneOn_negVariationFun hab.le hα)).1⟩

private lemma rdsLower_and_upper_eq_ds_of_continuousOn {a b : ℝ} (f : ℝ → ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hcont : ContinuousOn α (Set.Icc a b)) :
    rdsLowerIntegral a b f α = dsLowerIntegral a b f α ∧
      rdsUpperIntegral a b f α = dsUpperIntegral a b f α := by
  have hstep : ∀ {u : ℝ → ℝ}, IsStepFun a b u → rdsStepIntegral a b u α = dsStepIntegral a b u α :=
    fun ⟨_, P, hPu⟩ ↦ by
      rw [rdsStepIntegral_eq_with hα hPu, dsStepIntegral_eq_with hPu α, rdsStepIntegralWith_def,
        dsStepIntegralWith_def, Finset.sum_eq_zero fun i _ ↦ by
          rw [alphaLengthSingleton_eq_zero_of_continuousWithinAt hα (P.pts_mem_Icc i)
            (hcont _ (P.pts_mem_Icc i)), mul_zero], zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [alphaLengthIoo_eq_classicalAlphaLength_of_continuousOn hα hcont
          (P.pts_mem_Icc j.castSucc) (P.pts_mem_Icc j.succ)]
  rw [rdsLowerIntegral_def, dsLowerIntegral_def, rdsUpperIntegral_def, dsUpperIntegral_def]
  exact ⟨congrArg sSup (Set.image_congr fun _ hv ↦ hstep hv.1),
    congrArg sInf (Set.image_congr fun _ hu ↦ hstep hu.1)⟩
/-- For continuous `α ∈ BV[a, b]`, `RDSIntegrableOn` is equivalent to `DSIntegrableOn`. -/
theorem rdsIntegrableOn_iff_dsIntegrableOn_of_continuousOn_integrator {a b : ℝ} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hcont : ContinuousOn α (Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔ DSIntegrableOn f α a b := by
  have hmono_iff : ∀ {β : ℝ → ℝ}, BoundedVariationOn β (Set.Icc a b) →
      ContinuousOn β (Set.Icc a b) → MonotoneOn β (Set.Icc a b) →
      (RDSIntegrableOn f β a b ↔ DSIntegrableMono f β a b) := fun hbvβ hcontβ hmβ ↦ by
    obtain ⟨hL, hU⟩ := rdsLower_and_upper_eq_ds_of_continuousOn f hbvβ hcontβ
    rw [rdsIntegrableOn_iff_rdsIntegrableMono hmβ, rdsIntegrableMono_def, dsIntegrableMono_def,
      hL, hU]
  by_cases hab : a < b
  · rw [rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα, dsIntegrableOn_iff_pos_neg hα,
      hmono_iff (boundedVariationOn_posVariationFun hα) (continuousOn_posVariationFun hα hcont)
        (monotoneOn_posVariationFun hab.le hα),
      hmono_iff (boundedVariationOn_negVariationFun hα) (continuousOn_negVariationFun hα hcont)
        (monotoneOn_negVariationFun hab.le hα)]
  · refine iff_of_false (fun h ↦ hab h.lt_endpoints) (fun h ↦ hab ?_)
    rw [dsIntegrableOn_def] at h; exact h.1
/-- For a continuous integrator `α ∈ BV[a, b]`, `rdsIntegral` equals `dsIntegral`. -/
theorem rdsIntegral_eq_dsIntegral_of_continuousOn_integrator {a b : ℝ} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hcont : ContinuousOn α (Set.Icc a b)) :
    rdsIntegral a b f α = dsIntegral a b f α := by
  by_cases hf : RDSIntegrableOn f α a b
  · have hds := (rdsIntegrableOn_iff_dsIntegrableOn_of_continuousOn_integrator hα hcont).mp hf
    have hab := hf.lt_endpoints.le
    obtain ⟨hrP, hrN⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hf
    obtain ⟨hdP, hdN⟩ := (dsIntegrableOn_iff_pos_neg hα).mp hds
    rw [rdsIntegral_eq_posVariationFun_sub_negVariationFun hf, dsIntegral_eq_pos_sub_neg hds,
      rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn (monotoneOn_posVariationFun hab hα) hrP,
      rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn (monotoneOn_negVariationFun hab hα) hrN,
      hdP.dsIntegral_eq_lower, hdN.dsIntegral_eq_lower,
      (rdsLower_and_upper_eq_ds_of_continuousOn f (boundedVariationOn_posVariationFun hα)
        (continuousOn_posVariationFun hα hcont)).1,
      (rdsLower_and_upper_eq_ds_of_continuousOn f (boundedVariationOn_negVariationFun hα)
        (continuousOn_negVariationFun hα hcont)).1]
  · have hnot : ¬ DSIntegrableOn f α a b :=
      fun hd ↦ hf ((rdsIntegrableOn_iff_dsIntegrableOn_of_continuousOn_integrator hα hcont).mpr hd)
    classical rw [rdsIntegral_def, dsIntegral_of_not_dsIntegrableOn hnot]; simp [hf]
/-- For continuous `f` on `[a, b]` and `α ∈ BV[a, b]`, `RDSIntegrableOn` iff `DSIntegrableOn`. -/
theorem rdsIntegrableOn_iff_dsIntegrableOn_of_continuousOn_integrand {a b : ℝ} {f α : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hα : BoundedVariationOn α (Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔ DSIntegrableOn f α a b := by
  by_cases hab : a < b
  · exact iff_of_true (rdsIntegrableOn_of_continuousOn hab hf hα)
      (dsIntegrableOn_of_continuousOn hab hf hα)
  · refine iff_of_false (fun h ↦ hab h.lt_endpoints) (fun h ↦ hab ?_)
    rw [dsIntegrableOn_def] at h; exact h.1
/-- For continuous `f` on `[a, b]` and `α ∈ BV[a, b]`, `rdsIntegral` equals `dsIntegral`. -/
theorem rdsIntegral_eq_dsIntegral_of_continuousOn_integrand {a b : ℝ} {f α : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hα : BoundedVariationOn α (Set.Icc a b)) :
    rdsIntegral a b f α = dsIntegral a b f α := by
  by_cases hab : a < b
  · rw [rdsIntegral_eq_posVariationFun_sub_negVariationFun
        (rdsIntegrableOn_of_continuousOn hab hf hα),
      dsIntegral_eq_pos_sub_neg (dsIntegrableOn_of_continuousOn hab hf hα),
      (continuousOn_rds_and_eq_ds_mono hab hf (monotoneOn_posVariationFun hab.le hα)).2,
      (continuousOn_rds_and_eq_ds_mono hab hf (monotoneOn_negVariationFun hab.le hα)).2]
  · have hnotR : ¬ RDSIntegrableOn f α a b := fun h ↦ hab h.lt_endpoints
    have hnotD : ¬ DSIntegrableOn f α a b := fun h ↦ hab <| by
      rw [dsIntegrableOn_def] at h; exact h.1
    classical rw [rdsIntegral_def, dsIntegral_of_not_dsIntegrableOn hnotD]; simp [hnotR]

/-! ### Section 7: Heaviside and reduced saltus integrators -/

private lemma rdsIntegrableOn_and_eq_of_dirac_partition {a b x₀ : ℝ} (P : IntervalPartition a b)
    (hx₀ : x₀ ∈ P.pointSet) {f η : ℝ → ℝ} (hmη : MonotoneOn η (Set.Icc a b))
    (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (heval : ∀ g, IsStepOnPartition P g → rdsStepIntegral a b g η = g x₀) :
    RDSIntegrableOn f η a b ∧ rdsIntegral a b f η = f x₀ := by
  obtain ⟨M, _, hfM⟩ := exists_pos_abs_bound hf
  obtain ⟨i₀, hi₀⟩ := IntervalPartition.mem_pointSet.mp hx₀
  obtain ⟨hu, hv⟩ := mkStep_mem_stepSets P f (hi := fun _ ↦ M) (lo := fun _ ↦ -M)
    (fun j x hx ↦ (abs_le.mp (hfM x (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hx)))).2)
    (fun j x hx ↦ (abs_le.mp (hfM x (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hx)))).1)
  have hu_eq : rdsStepIntegral a b (P.mkStep (fun i ↦ f (P.pts i)) (fun _ ↦ M)) η = f x₀ := by
    rw [heval _ (P.isStepOnPartition_mkStep _ _), ← hi₀]; simp
  have hv_eq : rdsStepIntegral a b (P.mkStep (fun i ↦ f (P.pts i)) (fun _ ↦ -M)) η = f x₀ := by
    rw [heval _ (P.isStepOnPartition_mkStep _ _), ← hi₀]; simp
  exact rdsIntegrableOn_and_eq_of_bracket_mono P.lt_endpoints hmη fun ε hε ↦
    ⟨_, _, ⟨hu, hv⟩, by
      rw [rdsStepIntegral_sub (boundedVariationOn_of_monotoneOn_Icc hmη) hu.1 hv.1, hu_eq, hv_eq,
        sub_self]; exact hε, hv_eq.le, hu_eq.ge⟩
private theorem rdsIntegrableOn_and_rdsIntegral_heavisideFun_sub_of_mem_Ioo {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (c : ℝ) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f (fun x ↦ heavisideFun c (x - x₀)) a b ∧
      rdsIntegral a b f (fun x ↦ heavisideFun c (x - x₀)) = f x₀ := by
  have hmono : ∀ {d : ℝ}, 0 ≤ d → d ≤ 1 →
      RDSIntegrableOn f (fun x ↦ heavisideFun d (x - x₀)) a b ∧
        rdsIntegral a b f (fun x ↦ heavisideFun d (x - x₀)) = f x₀ := fun hd0 hd1 ↦
    let P := (IntervalPartition.trivial (hx₀.1.trans hx₀.2)).insertPt x₀
      (Set.Ioo_subset_Icc_self hx₀)
    rdsIntegrableOn_and_eq_of_dirac_partition P (by simp [P])
      (fun _ _ _ _ hxy ↦ monotone_heavisideFun hd0 hd1 (sub_le_sub_right hxy x₀)) hf
      fun g hPg ↦ rdsStepIntegral_heavisideFun_sub_of_mem_Ioo
        (isStepFun_iff_exists_partition.mpr ⟨P, hPg⟩) hx₀
  obtain ⟨hi0, hv0⟩ := hmono le_rfl zero_le_one; obtain ⟨hi1, hv1⟩ := hmono zero_le_one le_rfl
  have hcomb : Set.EqOn (fun x ↦ (1 - c) * heavisideFun 0 (x - x₀) + c * heavisideFun 1 (x - x₀))
      (fun x ↦ heavisideFun c (x - x₀)) (Set.Icc a b) := fun x _ ↦ by
    simp only [heavisideFun_def]; split_ifs <;> ring
  refine ⟨(hi0.linear_integrator hi1 (1 - c) c).congr (Set.eqOn_refl f _) hcomb, ?_⟩
  rw [← rdsIntegral_congr (Set.eqOn_refl f _) hcomb,
    rdsIntegral_linear_integrator hi0 hi1 (1 - c) c, hv0, hv1]; ring
/-- Every bounded function `f` on `[a, b]` belongs to `RDS_{H_c(· - x₀)}[a, b]` for `x₀ ∈ (a, b)`.
-/
theorem rdsIntegrableOn_heavisideFun_sub_of_mem_Ioo {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (c : ℝ) {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f (fun x ↦ heavisideFun c (x - x₀)) a b :=
  (rdsIntegrableOn_and_rdsIntegral_heavisideFun_sub_of_mem_Ioo hx₀ c hf).1
/-- Integrating bounded `f` on `[a, b]` against `x ↦ heavisideFun c (x - x₀)` (`x₀ ∈ (a, b)`) gives
`f x₀`. -/
theorem rdsIntegral_heavisideFun_sub_of_mem_Ioo {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (c : ℝ) {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    rdsIntegral a b f (fun x ↦ heavisideFun c (x - x₀)) = f x₀ :=
  (rdsIntegrableOn_and_rdsIntegral_heavisideFun_sub_of_mem_Ioo hx₀ c hf).2

private lemma rdsStepIntegralWith_trivial_heaviside_endpoint {a b x₀ c : ℝ} (hab : a < b)
    (hend : (x₀ = a ∧ c = 0) ∨ (x₀ = b ∧ c = 1)) (g : ℝ → ℝ) :
    rdsStepIntegralWith (IntervalPartition.trivial hab) g (fun x ↦ heavisideFun c (x - x₀)) =
      g x₀ := by
  let P := IntervalPartition.trivial hab; let η : ℝ → ℝ := fun x ↦ heavisideFun c (x - x₀)
  let j₀ : Fin P.n := ⟨0, P.hn⟩
  have huniv : (Finset.univ : Finset (Fin P.n)) = {j₀} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by
      have hlt := j.isLt; simp only [P, IntervalPartition.trivial_n] at hlt; dsimp [j₀]; omega)
  have h0 : (IntervalPartition.trivial hab).pts j₀.castSucc = a :=
    (congrArg P.pts (Fin.ext rfl)).trans P.pts_zero
  have h1 : (IntervalPartition.trivial hab).pts j₀.succ = b :=
    (congrArg P.pts (Fin.ext (by simp [j₀, P]))).trans P.pts_last
  rw [rdsStepIntegralWith_def, ← Finset.sum_image (f := fun x ↦ g x * alphaLengthSingleton a b η x)
      (fun _ _ _ _ h ↦ P.strictMono.injective h), ← P.pointSet_def,
    IntervalPartition.pointSet_trivial hab, Finset.sum_pair hab.ne, huniv, Finset.sum_singleton,
    h0, h1]
  rcases hend with ⟨hx₀, hc⟩ | ⟨hx₀, hc⟩ <;> (dsimp only [η]; rw [hx₀, hc])
  · rw [alphaLengthSingleton_def, alphaLengthSingleton_def, alphaLengthIoo_def,
      leftLimIcc_heavisideFun_sub_left hab.le 0, rightLimIcc_heavisideFun_sub_left hab 0,
      (leftLimIcc_heavisideFun_sub_of_ne ⟨hab.le, le_rfl⟩ hab.ne').trans
        (heavisideFun_of_pos (sub_pos.mpr hab)),
      (rightLimIcc_right hab.le (fun x ↦ heavisideFun 0 (x - a))).trans
        (heavisideFun_of_pos (sub_pos.mpr hab))]; ring
  · rw [alphaLengthSingleton_def, alphaLengthSingleton_def, alphaLengthIoo_def,
      leftLimIcc_heavisideFun_sub_right hab 1, rightLimIcc_heavisideFun_sub_right hab.le 1,
      (leftLimIcc_left hab.le (fun x ↦ heavisideFun 1 (x - b))).trans
        (heavisideFun_of_neg (sub_neg.mpr hab)),
      (rightLimIcc_heavisideFun_sub_of_ne ⟨le_rfl, hab.le⟩ hab.ne).trans
        (heavisideFun_of_neg (sub_neg.mpr hab))]; ring
private theorem rdsIntegrableOn_and_rdsIntegral_heavisideFun_sub_endpoint {a b x₀ c : ℝ}
    (hab : a < b) (hend : (x₀ = a ∧ c = 0) ∨ (x₀ = b ∧ c = 1)) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f (fun x ↦ heavisideFun c (x - x₀)) a b ∧
      rdsIntegral a b f (fun x ↦ heavisideFun c (x - x₀)) = f x₀ := by
  have hc01 : 0 ≤ c ∧ c ≤ 1 := by
    rcases hend with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by norm_num, by norm_num⟩
  have hmη : MonotoneOn (fun x ↦ heavisideFun c (x - x₀)) (Set.Icc a b) :=
    fun _ _ _ _ hxy ↦ monotone_heavisideFun hc01.1 hc01.2 (sub_le_sub_right hxy x₀)
  refine rdsIntegrableOn_and_eq_of_dirac_partition (IntervalPartition.trivial hab) ?_ hmη hf
    fun g hPg ↦ (rdsStepIntegral_eq_with (boundedVariationOn_of_monotoneOn_Icc hmη) hPg).trans
      (rdsStepIntegralWith_trivial_heaviside_endpoint hab hend g)
  rw [IntervalPartition.pointSet_trivial hab]; rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
/-- Every bounded function `f` on `[a, b]` (`a < b`) is RDS-integrable against
`x ↦ heavisideFun c (x - x₀)` when `(x₀, c) = (a, 0)` or `(b, 1)`. -/
theorem rdsIntegrableOn_heavisideFun_sub_endpoint {a b x₀ c : ℝ} (hab : a < b)
    (hend : (x₀ = a ∧ c = 0) ∨ (x₀ = b ∧ c = 1)) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f (fun x ↦ heavisideFun c (x - x₀)) a b :=
  (rdsIntegrableOn_and_rdsIntegral_heavisideFun_sub_endpoint hab hend hf).1
/-- Integrating bounded `f` on `[a, b]` (`a < b`) against `x ↦ heavisideFun c (x - x₀)` with
`(x₀, c) = (a, 0)` or `(b, 1)` evaluates `f` at `x₀`. -/
theorem rdsIntegral_heavisideFun_sub_endpoint {a b x₀ c : ℝ} (hab : a < b)
    (hend : (x₀ = a ∧ c = 0) ∨ (x₀ = b ∧ c = 1)) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    rdsIntegral a b f (fun x ↦ heavisideFun c (x - x₀)) = f x₀ :=
  (rdsIntegrableOn_and_rdsIntegral_heavisideFun_sub_endpoint hab hend hf).2

private lemma rdsIntegrableOn_and_rdsIntegral_partialSum {a b c : ℝ} (hab : a < b)
    {S : SaltusSet a b} (hred : S.IsReduced c) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (F : Finset S.pts) :
    RDSIntegrableOn f (S.partialSum F c) a b ∧
      rdsIntegral a b f (S.partialSum F c) = ∑ p ∈ F, S.weight p * f p.1 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [show S.partialSum ∅ c = fun _ ↦ 0 by ext x; simp, Finset.sum_empty]
    exact ⟨rdsIntegrableOn_integrator_const hab hf 0, rdsIntegral_integrator_const a b f 0⟩
  | @insert p F hp ih =>
    have hp_each : RDSIntegrableOn f (fun x ↦ heavisideFun c (x - p.1)) a b ∧
        rdsIntegral a b f (fun x ↦ heavisideFun c (x - p.1)) = f p.1 := by
      rcases hred.cases_mem p with hioo | hend
      · exact ⟨rdsIntegrableOn_heavisideFun_sub_of_mem_Ioo hioo c hf,
          rdsIntegral_heavisideFun_sub_of_mem_Ioo hioo c hf⟩
      · exact ⟨rdsIntegrableOn_heavisideFun_sub_endpoint hab hend hf,
          rdsIntegral_heavisideFun_sub_endpoint hab hend hf⟩
    have hsum_eq : S.partialSum (insert p F) c =
        (fun x ↦ S.weight p * heavisideFun c (x - p.1)) + S.partialSum F c := by
      ext x; simp only [Pi.add_apply, SaltusSet.partialSum_def, Finset.sum_insert hp]
    have hterm := hp_each.1.integrator_const_mul (S.weight p)
    rw [hsum_eq, Finset.sum_insert hp]
    exact ⟨hterm.integrator_add ih.1, by
      rw [rdsIntegral_integrator_add hterm ih.1,
        rdsIntegral_integrator_const_mul hp_each.1 (S.weight p), hp_each.2, ih.2]⟩
/-- Every bounded function `f` on `[a, b]` (`a < b`) is RDS-integrable against `S.saltusFun c` for
any reduced pair `(S, c)`. -/
theorem SaltusSet.rdsIntegrableOn_saltusFun {a b c : ℝ} (hab : a < b) {S : SaltusSet a b}
    (hred : S.IsReduced c) {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f (S.saltusFun c) a b :=
  rdsIntegrableOn_of_tendstoBVNorm (S.tendstoBVNorm_approxFun hab.le c) fun k ↦ by
    rw [show S.approxFun c k = S.partialSum (S.approxFinset k) c by ext x; exact S.approxFun_def ..]
    exact (rdsIntegrableOn_and_rdsIntegral_partialSum hab hred hf (S.approxFinset k)).1
/-- The RDS integral of bounded `f` on `[a, b]` (`a < b`) against a reduced saltus function
`S.saltusFun c` equals `∑' p : S.pts, S.weight p * f p.1`. -/
theorem SaltusSet.rdsIntegral_saltusFun {a b c : ℝ} (hab : a < b) {S : SaltusSet a b}
    (hred : S.IsReduced c) {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    rdsIntegral a b f (S.saltusFun c) = ∑' p : S.pts, S.weight p * f p.1 := by
  have hseq : ∀ k, RDSIntegrableOn f (S.approxFun c k) a b ∧
      rdsIntegral a b f (S.approxFun c k) = ∑ p ∈ S.approxFinset k, S.weight p * f p.1 := fun k ↦ by
    rw [show S.approxFun c k = S.partialSum (S.approxFinset k) c by ext x; exact S.approxFun_def ..]
    exact rdsIntegrableOn_and_rdsIntegral_partialSum hab hred hf (S.approxFinset k)
  exact tendsto_nhds_unique
    (tendsto_rdsIntegral_of_tendstoBVNorm (S.tendstoBVNorm_approxFun hab.le c) fun k ↦ (hseq k).1)
    ((S.tendsto_sum_approxFinset_mul hf).congr fun k ↦ ((hseq k).2).symm)
/-- Every bounded function `f` on `[a, b]` (`a < b`) is RDS-integrable against any reduced saltus
function `α` on `[a, b]`. -/
theorem IsReducedSaltusFun.rdsIntegrableOn {a b : ℝ} (hab : a < b) {α f : ℝ → ℝ}
    (hα : IsReducedSaltusFun a b α) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f α a b := by
  obtain ⟨S, c, hred, hEq⟩ := (isReducedSaltusFun_iff a b α).mp hα
  exact (S.rdsIntegrableOn_saltusFun hab hred hf).congr (Set.eqOn_refl f _)
    fun x hx ↦ (hEq x hx).symm
/-- The Dirichlet function `dirichletFun` is RDS-integrable on `[a, b]` (`a < b`) against every
reduced saltus function `α` on `[a, b]`. -/
theorem rdsIntegrableOn_dirichletFun_of_isReducedSaltusFun {a b : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hα : IsReducedSaltusFun a b α) : RDSIntegrableOn dirichletFun α a b :=
  hα.rdsIntegrableOn hab (isBounded_dirichletFun (Set.Icc a b))
/-- For `α ∈ BV[a, b]`, `f` belongs to `RDS_α[a, b]` iff `f` belongs to `RDS_{Gα}[a, b]`. -/
theorem rdsIntegrableOn_iff_continuousPart {a b : ℝ} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔ RDSIntegrableOn f (continuousPart a b α) a b := by
  refine ⟨fun hf ↦ ?_, fun hg ↦ ?_⟩
  · have hL := (isReducedSaltusFun_leftSaltus a b α).rdsIntegrableOn hf.lt_endpoints
      hf.isBounded_image
    have hR := (isReducedSaltusFun_rightSaltus a b α).rdsIntegrableOn hf.lt_endpoints
      hf.isBounded_image
    exact ((hf.integrator_sub hL).integrator_sub hR).congr (Set.eqOn_refl f _)
      fun x _ ↦ (continuousPart_def a b α x).symm
  · have hL := (isReducedSaltusFun_leftSaltus a b α).rdsIntegrableOn hg.lt_endpoints
      hg.isBounded_image
    have hR := (isReducedSaltusFun_rightSaltus a b α).rdsIntegrableOn hg.lt_endpoints
      hg.isBounded_image
    obtain ⟨_, _, _, α₁, α₂, hm₁, hm₂, hdec, hi₁, hi₂⟩ :=
      (rdsIntegrableOn_def _ _ a b).mp ((hg.integrator_add hL).integrator_add hR)
    exact (rdsIntegrableOn_def f α a b).mpr ⟨hg.lt_endpoints, hg.isBounded_image, hα, α₁, α₂,
      hm₁, hm₂, fun x hx ↦ (saltus_decomposition_eq a b α x).trans (hdec x hx), hi₁, hi₂⟩


end Papers.arxiv_2405_18341
