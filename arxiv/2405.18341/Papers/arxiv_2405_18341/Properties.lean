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

public import Papers.arxiv_2405_18341.ClassicalIntegrals
public import Papers.arxiv_2405_18341.StepAndRDS

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Ross Equivalence and Algebraic, Order, and Variation Properties of the RDS Integral

This module proves the equivalence between the step-function RDS integral and Ross's original
upper/lower-sum integral, and establishes the Section 5 properties of the RDS integral: linearity
in the integrand and integrator, adjacent-interval additivity, monotonicity, lattice closure
(`f⁺, f⁻, |f|, max, min`), and total-variation triangle bounds, following Sections 4 and 5 of
David Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral*
(`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_rossDSIntegrableOn`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_rossDSIntegral`: equivalence with Ross's original
  upper/lower-sum integral.
* `Papers.arxiv_2405_18341.rdsIntegral_linear`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_add_adjacent`,
  `Papers.arxiv_2405_18341.rdsIntegral_add_adjacent`,
  `Papers.arxiv_2405_18341.rdsIntegral_mono`,
  `Papers.arxiv_2405_18341.rdsIntegral_linear_integrator`: linearity, additivity, monotonicity.
* `Papers.arxiv_2405_18341.RDSIntegrableOn.max_zero`, `RDSIntegrableOn.abs`,
  `RDSIntegrableOn.variationFun`, `Papers.arxiv_2405_18341.abs_rdsIntegral_le_variationFun`,
  `Papers.arxiv_2405_18341.abs_rdsIntegral_le_mul_variation`: lattice and variation bounds.

## Source correspondence

* Section 4, `\label{cor:bestfitRDScrit}` & Section 1, `\label{def: RossIntegral}`:
  `rdsStepIntegral_bestFitUpper_eq_rossUpperSum`, `rdsStepIntegral_bestFitLower_eq_rossLowerSum`,
  `rdsIntegrableOn_iff_rossDSIntegrableOn`, `rdsIntegral_eq_rossDSIntegral`.
* Section 5,
  `\label{lem:triangleineq}`: integrand/integrator linearity, interval additivity, monotonicity,
  lattice closure, and total-variation triangle inequality.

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
private lemma rdsIntegrableOn_and_eq_of_mono_decomp {a b : ℝ} {f γ γ₁ γ₂ : ℝ → ℝ}
    (hbv : BoundedVariationOn γ (Set.Icc a b)) (hm₁ : MonotoneOn γ₁ (Set.Icc a b))
    (hm₂ : MonotoneOn γ₂ (Set.Icc a b)) (hdec : ∀ x ∈ Set.Icc a b, γ x = γ₁ x - γ₂ x)
    (hi₁ : RDSIntegrableOn f γ₁ a b) (hi₂ : RDSIntegrableOn f γ₂ a b) :
    RDSIntegrableOn f γ a b ∧
      rdsIntegral a b f γ = rdsIntegral a b f γ₁ - rdsIntegral a b f γ₂ := by
  have hm_i₁ := (rdsIntegrableOn_iff_rdsIntegrableMono hm₁).mp hi₁
  have hm_i₂ := (rdsIntegrableOn_iff_rdsIntegrableMono hm₂).mp hi₂
  refine ⟨(rdsIntegrableOn_def f γ a b).mpr ⟨hi₁.lt_endpoints, hi₁.isBounded_image, hbv,
    γ₁, γ₂, hm₁, hm₂, hdec, hm_i₁, hm_i₂⟩, ?_⟩
  rw [rdsIntegral_eq_of_decomp hdec hm_i₁ hm_i₂,
    rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hm₁ hi₁,
    rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hm₂ hi₂]

/-! ### Best-fit step functions and agreement with Ross's integral -/

private lemma rdsStepIntegralWith_insertPt_any {a b : ℝ} {R : IntervalPartition a b} {y : ℝ}
    (hy : y ∈ Set.Ioo a b) (hyR : y ∉ R.pointSet) {f : ℝ → ℝ} (hR : IsStepOnPartition R f)
    (α : ℝ → ℝ) : rdsStepIntegralWith (R.insertPt y (Set.Ioo_subset_Icc_self hy)) f α =
      rdsStepIntegralWith R f α := by
  have hyIcc := Set.Ioo_subset_Icc_self hy
  obtain ⟨ℓ, hyℓ, -⟩ := R.existsUnique_mem_openCell_of_notMem_pointSet hyIcc hyR
  let Q := R.insertPt y hyIcc
  have hpts := R.sum_insertPt_pts hyIcc hyR (fun x ↦ f x * alphaLengthSingleton a b α x)
  let Φ : ℝ → ℝ → ℝ := fun c d ↦ f ((c + d) / 2) * alphaLengthIoo a b α c d
  have hcell_eq : ∀ (S : IntervalPartition a b) (j : Fin S.n),
      S.cellVal f j * alphaLengthIoo a b α (S.pts j.castSucc) (S.pts j.succ) =
        Φ (S.pts j.castSucc) (S.pts j.succ) := fun S j ↦ by rw [S.cellVal_apply, S.cellMid_def]
  have hcells := R.sum_insertPt_openCell hyℓ Φ
  have hmid₁ : (R.pts ℓ.castSucc + y) / 2 ∈ R.openCell ℓ := by
    rw [R.mem_openCell] at hyℓ ⊢; constructor <;> linarith
  have hmid₂ : (y + R.pts ℓ.succ) / 2 ∈ R.openCell ℓ := by
    rw [R.mem_openCell] at hyℓ ⊢; constructor <;> linarith
  rw [← hcell_eq R ℓ, show Φ (R.pts ℓ.castSucc) y =
      R.cellVal f ℓ * alphaLengthIoo a b α (R.pts ℓ.castSucc) y by
        dsimp only [Φ]; rw [hR ℓ _ hmid₁],
    show Φ y (R.pts ℓ.succ) = R.cellVal f ℓ * alphaLengthIoo a b α y (R.pts ℓ.succ) by
      dsimp only [Φ]; rw [hR ℓ _ hmid₂]] at hcells
  change rdsStepIntegralWith Q f α = rdsStepIntegralWith R f α
  rw [rdsStepIntegralWith_def, rdsStepIntegralWith_def, hpts, hR ℓ y hyℓ,
    Finset.sum_congr rfl fun j _ ↦ hcell_eq Q j, Finset.sum_congr rfl fun i _ ↦ hcell_eq R i]
  linarith [congrArg (R.cellVal f ℓ * ·)
    (alphaLengthIoo_split a b α (R.pts ℓ.castSucc) y (R.pts ℓ.succ))]
private lemma rdsStepIntegral_eq_with_any {a b : ℝ} {P : IntervalPartition a b} {f : ℝ → ℝ}
    (hf : IsStepOnPartition P f) (α : ℝ → ℝ) :
    rdsStepIntegral a b f α = rdsStepIntegralWith P f α := by
  have href : ∀ {R S : IntervalPartition a b}, S.IsRefinement R → IsStepOnPartition R f →
      rdsStepIntegralWith S f α = rdsStepIntegralWith R f α := fun hSR hRf ↦
    hSR.induction_insert (motive := fun T ↦ rdsStepIntegralWith T f α = rdsStepIntegralWith _ f α)
      rfl fun T y hy hTR _ _ hyT ih ↦
        (rdsStepIntegralWith_insertPt_any hy hyT (hRf.mono_refinement hTR) α).trans ih
  classical rw [rdsStepIntegral_def]; split_ifs with hex
  · have hc := hex.choose.isCommonRefinement_commonRefinement P
    exact (href hc.1 hex.choose_spec).symm.trans (href hc.2 hf)
  · exact (hex ⟨P, hf⟩).elim
/-- The RDS step-function integral of `bestFitUpper P f` equals `rossUpperSum P f α`. -/
theorem rdsStepIntegral_bestFitUpper_eq_rossUpperSum {a b : ℝ} (P : IntervalPartition a b)
    (f α : ℝ → ℝ) : rdsStepIntegral a b (bestFitUpper P f) α = rossUpperSum P f α := by
  rw [rdsStepIntegral_eq_with_any (isStepOnPartition_bestFitUpper P f) α,
    rdsStepIntegralWith_def, rossUpperSum_def, rossJumpSum_def]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [bestFitUpper_pts])
    (Finset.sum_congr rfl fun j _ ↦ by rw [cellVal_bestFitUpper])
/-- The RDS step-function integral of `bestFitLower P f` equals `rossLowerSum P f α`. -/
theorem rdsStepIntegral_bestFitLower_eq_rossLowerSum {a b : ℝ} (P : IntervalPartition a b)
    (f α : ℝ → ℝ) : rdsStepIntegral a b (bestFitLower P f) α = rossLowerSum P f α := by
  rw [rdsStepIntegral_eq_with_any (isStepOnPartition_bestFitLower P f) α,
    rdsStepIntegralWith_def, rossLowerSum_def, rossJumpSum_def]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [bestFitLower_pts])
    (Finset.sum_congr rfl fun j _ ↦ by rw [cellVal_bestFitLower])
/-- For monotone `α` on `[a, b]`, `RDSIntegrableOn` is equivalent to `RossDSIntegrableOn`. -/
theorem rdsIntegrableOn_iff_rossDSIntegrableOn {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : RDSIntegrableOn f α a b ↔ RossDSIntegrableOn f α a b := by
  by_cases hdom : a < b ∧ Bornology.IsBounded (f '' Set.Icc a b)
  · obtain ⟨hab, hf⟩ := hdom; have hbv := boundedVariationOn_of_monotoneOn_Icc hα
    rw [rdsIntegrableOn_iff_exists_bestFit hab hα hf, rossDSIntegrableOn_iff_eps hab hf hα]
    refine forall₂_congr fun ε _ ↦ exists_congr fun P ↦ ?_
    rw [rdsStepIntegral_sub hbv (isStepFun_bestFitUpper P f) (isStepFun_bestFitLower P f),
      rdsStepIntegral_bestFitUpper_eq_rossUpperSum, rdsStepIntegral_bestFitLower_eq_rossLowerSum]
  · refine iff_of_false (fun h ↦ hdom ⟨h.lt_endpoints, h.isBounded_image⟩) (fun h ↦ hdom ?_)
    rw [rossDSIntegrableOn_def] at h; exact ⟨h.1, h.2.1⟩
/-- For an integrator `α` monotone on `[a, b]`, `rdsIntegral` agrees with `rossDSIntegral`. -/
theorem rdsIntegral_eq_rossDSIntegral {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : rdsIntegral a b f α = rossDSIntegral a b f α := by
  by_cases hf : RDSIntegrableOn f α a b
  · have hross := (rdsIntegrableOn_iff_rossDSIntegrableOn hα).mp hf
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨P, hP⟩ := (rossDSIntegrableOn_iff_eps hf.lt_endpoints hf.isBounded_image hα).mp
      hross ε hε
    have hr := hross.rossLowerSum_le_and_le_rossUpperSum P
    have hs := rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hα hf
      (isStepBracket_bestFit P hf.isBounded_image)
    rw [rdsStepIntegral_bestFitLower_eq_rossLowerSum,
      rdsStepIntegral_bestFitUpper_eq_rossUpperSum] at hs
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
  · have hnot : ¬ RossDSIntegrableOn f α a b :=
      fun hr ↦ hf ((rdsIntegrableOn_iff_rossDSIntegrableOn hα).mpr hr)
    classical rw [rdsIntegral_def, rossDSIntegral_of_not_rossDSIntegrableOn hnot]; simp [hf]

/-! ### Section 5: Integrand linearity, interval additivity, and monotonicity -/

private theorem rdsIntegrableOn_and_rdsIntegral_add_mono {a b : ℝ} {f g α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b)
    (hg : RDSIntegrableOn g α a b) : RDSIntegrableOn (f + g) α a b ∧
      rdsIntegral a b (f + g) α = rdsIntegral a b f α + rdsIntegral a b g α := by
  have hab := hf.lt_endpoints; have hbv := boundedVariationOn_of_monotoneOn_Icc hα
  refine rdsIntegrableOn_and_eq_of_bracket_mono hab hα fun ε hε ↦ ?_
  obtain ⟨uf, vf, hbf, hltf⟩ := (rdsIntegrableOn_iff_exists_stepBracket hab hα
    hf.isBounded_image).mp hf (ε / 2) (half_pos hε)
  obtain ⟨ug, vg, hbg, hltg⟩ := (rdsIntegrableOn_iff_exists_stepBracket hab hα
    hg.isBounded_image).mp hg (ε / 2) (half_pos hε)
  have hsf := rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hα hf hbf
  have hsg := rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hα hg hbg
  refine ⟨uf + ug, vf + vg,
    ⟨⟨hbf.1.1.add hbg.1.1, fun x hx ↦ add_le_add (hbf.1.2 x hx) (hbg.1.2 x hx)⟩,
      ⟨hbf.2.1.add hbg.2.1, fun x hx ↦ add_le_add (hbf.2.2 x hx) (hbg.2.2 x hx)⟩⟩, ?_,
    by rw [rdsStepIntegral_add hbv hbf.2.1 hbg.2.1]; linarith,
    by rw [rdsStepIntegral_add hbv hbf.1.1 hbg.1.1]; linarith⟩
  rw [show (uf + ug) - (vf + vg) = (uf - vf) + (ug - vg) by ext x; simp; ring,
    rdsStepIntegral_add hbv (hbf.1.1.sub hbf.2.1) (hbg.1.1.sub hbg.2.1)]; linarith
private theorem rdsIntegrableOn_and_rdsIntegral_add {a b : ℝ} {f g α : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) (hg : RDSIntegrableOn g α a b) :
    RDSIntegrableOn (f + g) α a b ∧
      rdsIntegral a b (f + g) α = rdsIntegral a b f α + rdsIntegral a b g α := by
  have hab := hf.lt_endpoints.le; have hα := hf.boundedVariationOn
  obtain ⟨hfp, hfn⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hf
  obtain ⟨hgp, hgn⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hg
  obtain ⟨hip, eqp⟩ :=
    rdsIntegrableOn_and_rdsIntegral_add_mono (monotoneOn_posVariationFun hab hα) hfp hgp
  obtain ⟨hin, eqn⟩ :=
    rdsIntegrableOn_and_rdsIntegral_add_mono (monotoneOn_negVariationFun hab hα) hfn hgn
  have hint := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mpr ⟨hip, hin⟩
  refine ⟨hint, ?_⟩; rw [rdsIntegral_eq_posVariationFun_sub_negVariationFun hint,
    rdsIntegral_eq_posVariationFun_sub_negVariationFun hf,
    rdsIntegral_eq_posVariationFun_sub_negVariationFun hg, eqp, eqn]; ring
/-- Addition closure of `RDSIntegrableOn` in the integrand. -/
theorem RDSIntegrableOn.add {a b : ℝ} {f g α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b)
    (hg : RDSIntegrableOn g α a b) : RDSIntegrableOn (f + g) α a b :=
  (rdsIntegrableOn_and_rdsIntegral_add hf hg).1
/-- Additivity of `rdsIntegral` in the integrand. -/
theorem rdsIntegral_add {a b : ℝ} {f g α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b)
    (hg : RDSIntegrableOn g α a b) :
    rdsIntegral a b (f + g) α = rdsIntegral a b f α + rdsIntegral a b g α :=
  (rdsIntegrableOn_and_rdsIntegral_add hf hg).2
private theorem rdsIntegrableOn_and_rdsIntegral_neg {a b : ℝ} {f α : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) :
    RDSIntegrableOn (-f) α a b ∧ rdsIntegral a b (-f) α = -rdsIntegral a b f α := by
  have hmono : ∀ {β : ℝ → ℝ}, MonotoneOn β (Set.Icc a b) → RDSIntegrableOn f β a b →
      RDSIntegrableOn (-f) β a b ∧ rdsIntegral a b (-f) β = -rdsIntegral a b f β := fun hβ hfβ ↦ by
    have hab := hfβ.lt_endpoints; have hbv := boundedVariationOn_of_monotoneOn_Icc hβ
    refine rdsIntegrableOn_and_eq_of_bracket_mono hab hβ fun ε hε ↦ ?_
    obtain ⟨u, v, ⟨hu, hv⟩, hlt⟩ := (rdsIntegrableOn_iff_exists_stepBracket hab hβ
      hfβ.isBounded_image).mp hfβ ε hε
    have hsf := rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hβ hfβ ⟨hu, hv⟩
    refine ⟨-v, -u, ⟨⟨hv.1.neg, fun x hx ↦ neg_le_neg (hv.2 x hx)⟩,
      ⟨hu.1.neg, fun x hx ↦ neg_le_neg (hu.2 x hx)⟩⟩,
      by rwa [show -v - -u = u - v by ext x; simp; ring],
      by rw [rdsStepIntegral_neg hbv hu.1]; linarith,
      by rw [rdsStepIntegral_neg hbv hv.1]; linarith⟩
  have hab := hf.lt_endpoints.le; have hα := hf.boundedVariationOn
  obtain ⟨hfp, hfn⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hf
  obtain ⟨hip, eqp⟩ := hmono (monotoneOn_posVariationFun hab hα) hfp
  obtain ⟨hin, eqn⟩ := hmono (monotoneOn_negVariationFun hab hα) hfn
  have hint := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mpr ⟨hip, hin⟩
  refine ⟨hint, ?_⟩; rw [rdsIntegral_eq_posVariationFun_sub_negVariationFun hint,
    rdsIntegral_eq_posVariationFun_sub_negVariationFun hf, eqp, eqn]; ring
/-- Negation closure of `RDSIntegrableOn` in the integrand. -/
theorem RDSIntegrableOn.neg {a b : ℝ} {f α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b) :
    RDSIntegrableOn (-f) α a b := (rdsIntegrableOn_and_rdsIntegral_neg hf).1
/-- Negation linearity of `rdsIntegral` in the integrand. -/
theorem rdsIntegral_neg {a b : ℝ} {f α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b) :
    rdsIntegral a b (-f) α = -rdsIntegral a b f α := (rdsIntegrableOn_and_rdsIntegral_neg hf).2
private theorem rdsIntegrableOn_and_rdsIntegral_const_mul {a b : ℝ} {f α : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) (c : ℝ) : RDSIntegrableOn (fun x ↦ c * f x) α a b ∧
      rdsIntegral a b (fun x ↦ c * f x) α = c * rdsIntegral a b f α := by
  have hnn : ∀ {r : ℝ}, 0 ≤ r → ∀ {g : ℝ → ℝ}, RDSIntegrableOn g α a b →
      RDSIntegrableOn (fun x ↦ r * g x) α a b ∧
        rdsIntegral a b (fun x ↦ r * g x) α = r * rdsIntegral a b g α := fun {r} hr {g} hg ↦ by
    have hm : ∀ {β : ℝ → ℝ}, MonotoneOn β (Set.Icc a b) → RDSIntegrableOn g β a b →
        RDSIntegrableOn (fun x ↦ r * g x) β a b ∧
          rdsIntegral a b (fun x ↦ r * g x) β = r * rdsIntegral a b g β := fun hβ hgβ ↦ by
      have hab := hgβ.lt_endpoints; have hbv := boundedVariationOn_of_monotoneOn_Icc hβ
      rcases hr.eq_or_lt with rfl | hr_pos
      · rw [show (fun x ↦ (0 : ℝ) * g x) = 0 by ext x; simp, zero_mul]
        exact ⟨(isStepFun_const hab 0).rdsIntegrableOn hbv, rdsIntegral_zero a b _⟩
      · refine rdsIntegrableOn_and_eq_of_bracket_mono hab hβ fun ε hε ↦ ?_
        obtain ⟨u, v, ⟨hu, hv⟩, hlt⟩ := (rdsIntegrableOn_iff_exists_stepBracket hab hβ
          hgβ.isBounded_image).mp hgβ (ε / r) (div_pos hε hr_pos)
        have hsg := rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hβ hgβ ⟨hu, hv⟩
        refine ⟨fun x ↦ r * u x, fun x ↦ r * v x,
          ⟨⟨hu.1.const_mul r, fun x hx ↦ mul_le_mul_of_nonneg_left (hu.2 x hx) hr_pos.le⟩,
            ⟨hv.1.const_mul r, fun x hx ↦ mul_le_mul_of_nonneg_left (hv.2 x hx) hr_pos.le⟩⟩, ?_,
          by rw [rdsStepIntegral_const_mul hbv hv.1 r]
             exact mul_le_mul_of_nonneg_left hsg.1 hr_pos.le,
          by rw [rdsStepIntegral_const_mul hbv hu.1 r]
             exact mul_le_mul_of_nonneg_left hsg.2 hr_pos.le⟩
        rw [show ((fun x ↦ r * u x) - fun x ↦ r * v x) = fun x ↦ r * (u - v) x by ext x; simp; ring,
          rdsStepIntegral_const_mul hbv (hu.1.sub hv.1) r]
        exact (lt_div_iff₀' hr_pos).mp hlt
    have hab := hg.lt_endpoints.le; have hα := hg.boundedVariationOn
    obtain ⟨hgp, hgn⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hg
    obtain ⟨hip, eqp⟩ := hm (monotoneOn_posVariationFun hab hα) hgp
    obtain ⟨hin, eqn⟩ := hm (monotoneOn_negVariationFun hab hα) hgn
    have hint := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mpr ⟨hip, hin⟩
    refine ⟨hint, ?_⟩; rw [rdsIntegral_eq_posVariationFun_sub_negVariationFun hint,
      rdsIntegral_eq_posVariationFun_sub_negVariationFun hg, eqp, eqn]; ring
  rcases le_or_gt 0 c with hc | hc
  · exact hnn hc hf
  · obtain ⟨hi, heq⟩ := hnn (neg_nonneg.mpr hc.le) hf.neg
    have hfun : (fun x ↦ -c * (-f) x) = fun x ↦ c * f x := by ext x; simp
    exact ⟨hfun ▸ hi, by rw [← hfun, heq, rdsIntegral_neg hf]; ring⟩
/-- Scalar multiplication closure of `RDSIntegrableOn` in the integrand. -/
theorem RDSIntegrableOn.const_mul {a b : ℝ} {f α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b)
    (c : ℝ) : RDSIntegrableOn (fun x ↦ c * f x) α a b :=
  (rdsIntegrableOn_and_rdsIntegral_const_mul hf c).1
/-- Scalar multiplication linearity of `rdsIntegral` in the integrand. -/
theorem rdsIntegral_const_mul {a b : ℝ} {f α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b) (c : ℝ) :
    rdsIntegral a b (fun x ↦ c * f x) α = c * rdsIntegral a b f α :=
  (rdsIntegrableOn_and_rdsIntegral_const_mul hf c).2
/-- Subtraction closure of `RDSIntegrableOn` in the integrand. -/
theorem RDSIntegrableOn.sub {a b : ℝ} {f g α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b)
    (hg : RDSIntegrableOn g α a b) : RDSIntegrableOn (f - g) α a b := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
/-- Subtraction linearity of `rdsIntegral` in the integrand. -/
theorem rdsIntegral_sub {a b : ℝ} {f g α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b)
    (hg : RDSIntegrableOn g α a b) :
    rdsIntegral a b (f - g) α = rdsIntegral a b f α - rdsIntegral a b g α := by
  rw [sub_eq_add_neg, rdsIntegral_add hf hg.neg, rdsIntegral_neg hg, sub_eq_add_neg]
/-- Linear combination closure of `RDSIntegrableOn` in the integrand. -/
theorem RDSIntegrableOn.linear {a b : ℝ} {f g α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b)
    (hg : RDSIntegrableOn g α a b) (r₁ r₂ : ℝ) :
    RDSIntegrableOn (fun x ↦ r₁ * f x + r₂ * g x) α a b := (hf.const_mul r₁).add (hg.const_mul r₂)
/-- Linearity of `rdsIntegral` in the integrand. -/
theorem rdsIntegral_linear {a b : ℝ} {f g α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b)
    (hg : RDSIntegrableOn g α a b) (r₁ r₂ : ℝ) :
    rdsIntegral a b (fun x ↦ r₁ * f x + r₂ * g x) α =
      r₁ * rdsIntegral a b f α + r₂ * rdsIntegral a b g α := by
  change rdsIntegral a b ((fun x ↦ r₁ * f x) + (fun x ↦ r₂ * g x)) α = _
  rw [rdsIntegral_add (hf.const_mul r₁) (hg.const_mul r₂),
    rdsIntegral_const_mul hf r₁, rdsIntegral_const_mul hg r₂]

private lemma rdsIntegrableOn_add_adjacent_mono {a b m : ℝ} (hm : m ∈ Set.Ioo a b) (f : ℝ → ℝ)
    {α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) :
    (RDSIntegrableOn f α a b ↔ RDSIntegrableOn f α a m ∧ RDSIntegrableOn f α m b) ∧
      (RDSIntegrableOn f α a b →
        rdsIntegral a m f α + rdsIntegral m b f α = rdsIntegral a b f α) := by
  have hab : a < b := hm.1.trans hm.2; have hbv := boundedVariationOn_of_monotoneOn_Icc hα
  have hm₁ := hα.mono (Set.Icc_subset_Icc_right hm.2.le)
  have hm₂ := hα.mono (Set.Icc_subset_Icc_left hm.1.le)
  have hfwd : RDSIntegrableOn f α a b → RDSIntegrableOn f α a m ∧ RDSIntegrableOn f α m b := by
    intro hf
    have hbdd₁ := hf.isBounded_image.subset (Set.image_mono (Set.Icc_subset_Icc_right hm.2.le))
    have hbdd₂ := hf.isBounded_image.subset (Set.image_mono (Set.Icc_subset_Icc_left hm.1.le))
    refine ⟨(rdsIntegrableOn_iff_exists_stepBracket hm.1 hm₁ hbdd₁).mpr fun ε hε ↦ ?_,
      (rdsIntegrableOn_iff_exists_stepBracket hm.2 hm₂ hbdd₂).mpr fun ε hε ↦ ?_⟩
    · obtain ⟨u, v, ⟨hu, hv⟩, hlt⟩ := (rdsIntegrableOn_iff_exists_stepBracket hab hα
        hf.isBounded_image).mp hf ε hε
      have hsplit := rdsStepIntegral_add_adjacent hbv (hu.1.sub hv.1) hm
      have hnn := rdsStepIntegral_nonneg hm₂ ((hu.1.sub hv.1).restrictRight hm) fun x hx ↦
        sub_nonneg.mpr ((hv.2 x ⟨hm.1.le.trans hx.1, hx.2⟩).trans
          (hu.2 x ⟨hm.1.le.trans hx.1, hx.2⟩))
      exact ⟨u, v, ⟨⟨hu.1.restrictLeft hm, fun x hx ↦ hu.2 x ⟨hx.1, hx.2.trans hm.2.le⟩⟩,
        ⟨hv.1.restrictLeft hm, fun x hx ↦ hv.2 x ⟨hx.1, hx.2.trans hm.2.le⟩⟩⟩, by linarith⟩
    · obtain ⟨u, v, ⟨hu, hv⟩, hlt⟩ := (rdsIntegrableOn_iff_exists_stepBracket hab hα
        hf.isBounded_image).mp hf ε hε
      have hsplit := rdsStepIntegral_add_adjacent hbv (hu.1.sub hv.1) hm
      have hnn := rdsStepIntegral_nonneg hm₁ ((hu.1.sub hv.1).restrictLeft hm) fun x hx ↦
        sub_nonneg.mpr ((hv.2 x ⟨hx.1, hx.2.trans hm.2.le⟩).trans
          (hu.2 x ⟨hx.1, hx.2.trans hm.2.le⟩))
      exact ⟨u, v, ⟨⟨hu.1.restrictRight hm, fun x hx ↦ hu.2 x ⟨hm.1.le.trans hx.1, hx.2⟩⟩,
        ⟨hv.1.restrictRight hm, fun x hx ↦ hv.2 x ⟨hm.1.le.trans hx.1, hx.2⟩⟩⟩, by linarith⟩
  have hbwd_and_eq : RDSIntegrableOn f α a m → RDSIntegrableOn f α m b →
      RDSIntegrableOn f α a b ∧
        rdsIntegral a b f α = rdsIntegral a m f α + rdsIntegral m b f α := fun hf₁ hf₂ ↦
    rdsIntegrableOn_and_eq_of_bracket_mono hab hα fun ε hε ↦ by
      obtain ⟨u₁, v₁, ⟨hu₁, hv₁⟩, hlt₁⟩ := (rdsIntegrableOn_iff_exists_stepBracket hm.1 hm₁
        hf₁.isBounded_image).mp hf₁ (ε / 2) (half_pos hε)
      obtain ⟨u₂, v₂, ⟨hu₂, hv₂⟩, hlt₂⟩ := (rdsIntegrableOn_iff_exists_stepBracket hm.2 hm₂
        hf₂.isBounded_image).mp hf₂ (ε / 2) (half_pos hε)
      obtain ⟨hu, huL, huR⟩ := glueStepFun_mem_upperStepSet hu₁ hu₂
      obtain ⟨hv, hvL, hvR⟩ := glueStepFun_mem_lowerStepSet hv₁ hv₂
      have hs₁ := rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hm₁ hf₁
        ⟨⟨hu.1.restrictLeft hm, fun x hx ↦ hu.2 x ⟨hx.1, hx.2.trans hm.2.le⟩⟩,
          ⟨hv.1.restrictLeft hm, fun x hx ↦ hv.2 x ⟨hx.1, hx.2.trans hm.2.le⟩⟩⟩
      have hs₂ := rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral hm₂ hf₂
        ⟨⟨hu.1.restrictRight hm, fun x hx ↦ hu.2 x ⟨hm.1.le.trans hx.1, hx.2⟩⟩,
          ⟨hv.1.restrictRight hm, fun x hx ↦ hv.2 x ⟨hm.1.le.trans hx.1, hx.2⟩⟩⟩
      have hle₁ := rdsStepIntegral_mono hm₁ (hu₁.1.sub hv₁.1) ((hu.1.sub hv.1).restrictLeft hm)
        fun x hx ↦ sub_le_sub (huL x hx) (hvL x hx)
      have hle₂ := rdsStepIntegral_mono hm₂ (hu₂.1.sub hv₂.1) ((hu.1.sub hv.1).restrictRight hm)
        fun x hx ↦ sub_le_sub (huR x hx) (hvR x hx)
      refine ⟨_, _, ⟨hu, hv⟩, ?_,
        by rw [← rdsStepIntegral_add_adjacent hbv hv.1 hm]; linarith,
        by rw [← rdsStepIntegral_add_adjacent hbv hu.1 hm]; linarith⟩
      rw [← rdsStepIntegral_add_adjacent hbv (hu.1.sub hv.1) hm]; linarith
  exact ⟨⟨hfwd, fun ⟨h1, h2⟩ ↦ (hbwd_and_eq h1 h2).1⟩,
    fun hf ↦ ((hbwd_and_eq (hfwd hf).1 (hfwd hf).2).2).symm⟩
private lemma rdsSubinterval_shift_iff_and_eq {p q c : ℝ} {f g g' : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc p q, g' x = g x - c) :
    (RDSIntegrableOn f g' p q ↔ RDSIntegrableOn f g p q) ∧
      rdsIntegral p q f g' = rdsIntegral p q f g :=
  ⟨⟨fun hg' ↦ (hg'.add_const_integrator c).congr (Set.eqOn_refl f _) fun x hx ↦ by
      linarith [h x hx],
    fun hg ↦ (hg.add_const_integrator (-c)).congr (Set.eqOn_refl f _) fun x hx ↦ by
      linarith [h x hx]⟩,
   (rdsIntegral_congr (Set.eqOn_refl f _) h).trans (rdsIntegral_sub_const_integrator p q f g c)⟩
/-- Interval additivity of `RDSIntegrableOn` across `m ∈ (a, b)` for `α ∈ BV[a, b]`. -/
theorem rdsIntegrableOn_iff_add_adjacent {a b m : ℝ} (hm : m ∈ Set.Ioo a b) {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔ RDSIntegrableOn f α a m ∧ RDSIntegrableOn f α m b := by
  have hab : a ≤ b := (hm.1.trans hm.2).le; have hmIcc : m ∈ Set.Icc a b := ⟨hm.1.le, hm.2.le⟩
  have hP := (rdsIntegrableOn_add_adjacent_mono hm f (monotoneOn_posVariationFun hab hα)).1
  have hN := (rdsIntegrableOn_add_adjacent_mono hm f (monotoneOn_negVariationFun hab hα)).1
  have hPL := (rdsSubinterval_shift_iff_and_eq (f := f) (c := 0) fun x (hx : x ∈ Set.Icc a m) ↦ by
    simpa using posVariationFun_subinterval_left hmIcc hx α).1
  have hNL := (rdsSubinterval_shift_iff_and_eq (f := f) (c := 0) fun x (hx : x ∈ Set.Icc a m) ↦ by
    simpa using negVariationFun_subinterval_left hmIcc hx α).1
  have hPR := (rdsSubinterval_shift_iff_and_eq (f := f)
    (fun x hx ↦ posVariationFun_subinterval_right hα hmIcc hx)).1
  have hNR := (rdsSubinterval_shift_iff_and_eq (f := f)
    (fun x hx ↦ negVariationFun_subinterval_right hα hmIcc hx)).1
  rw [rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα,
    rdsIntegrableOn_iff_posVariationFun_and_negVariationFun
      (hα.mono (Set.Icc_subset_Icc_right hm.2.le)),
    rdsIntegrableOn_iff_posVariationFun_and_negVariationFun
      (hα.mono (Set.Icc_subset_Icc_left hm.1.le)), hP, hN, hPL, hNL, hPR, hNR]
  exact ⟨fun ⟨⟨p1, p2⟩, ⟨n1, n2⟩⟩ ↦ ⟨⟨p1, n1⟩, ⟨p2, n2⟩⟩,
    fun ⟨⟨p1, n1⟩, ⟨p2, n2⟩⟩ ↦ ⟨⟨p1, p2⟩, ⟨n1, n2⟩⟩⟩
/-- Interval additivity `∫_a^m f dα + ∫_m^b f dα = ∫_a^b f dα` across `m ∈ (a, b)`. -/
theorem rdsIntegral_add_adjacent {a b m : ℝ} (hm : m ∈ Set.Ioo a b) {f α : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) :
    rdsIntegral a m f α + rdsIntegral m b f α = rdsIntegral a b f α := by
  have hab := hf.lt_endpoints.le; have hα := hf.boundedVariationOn
  have hmIcc : m ∈ Set.Icc a b := ⟨hm.1.le, hm.2.le⟩
  obtain ⟨hf₁, hf₂⟩ := (rdsIntegrableOn_iff_add_adjacent hm hα).mp hf
  obtain ⟨hp, hn⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hf
  have hP := (rdsIntegrableOn_add_adjacent_mono hm f (monotoneOn_posVariationFun hab hα)).2 hp
  have hN := (rdsIntegrableOn_add_adjacent_mono hm f (monotoneOn_negVariationFun hab hα)).2 hn
  have hPL := (rdsSubinterval_shift_iff_and_eq (f := f) (g := posVariationFun a b α)
    (g' := posVariationFun a m α) (c := 0) fun x hx ↦ by
      simpa using posVariationFun_subinterval_left hmIcc hx α).2
  have hNL := (rdsSubinterval_shift_iff_and_eq (f := f) (g := negVariationFun a b α)
    (g' := negVariationFun a m α) (c := 0) fun x hx ↦ by
      simpa using negVariationFun_subinterval_left hmIcc hx α).2
  have hPR := (rdsSubinterval_shift_iff_and_eq (f := f) (g := posVariationFun a b α)
    (g' := posVariationFun m b α) (fun x hx ↦ posVariationFun_subinterval_right hα hmIcc hx)).2
  have hNR := (rdsSubinterval_shift_iff_and_eq (f := f) (g := negVariationFun a b α)
    (g' := negVariationFun m b α) (fun x hx ↦ negVariationFun_subinterval_right hα hmIcc hx)).2
  rw [rdsIntegral_eq_posVariationFun_sub_negVariationFun hf₁,
    rdsIntegral_eq_posVariationFun_sub_negVariationFun hf₂,
    rdsIntegral_eq_posVariationFun_sub_negVariationFun hf, hPL, hNL, hPR, hNR]; linarith
/-- Nonnegativity of `rdsIntegral` for nonnegative integrands and monotone integrators. -/
theorem rdsIntegral_nonneg {a b : ℝ} {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    (hf : RDSIntegrableOn f α a b) (hf0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    0 ≤ rdsIntegral a b f α := by
  rw [rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hα hf]
  exact (rdsStepIntegral_zero a b α).symm.trans_le (rdsStepIntegral_le_rdsLowerIntegral hα
    hf.isBounded_image ⟨isStepFun_const hf.lt_endpoints 0, hf0⟩)
/-- Monotonicity of `rdsIntegral` on `[a, b]` when the integrator `α` is monotone on `[a, b]`. -/
theorem rdsIntegral_mono {a b : ℝ} {f g α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    (hf : RDSIntegrableOn f α a b) (hg : RDSIntegrableOn g α a b)
    (hfg : ∀ x ∈ Set.Icc a b, f x ≤ g x) : rdsIntegral a b f α ≤ rdsIntegral a b g α := by
  have hsub := rdsIntegral_nonneg hα (hg.sub hf) fun x hx ↦ sub_nonneg.mpr (hfg x hx)
  rw [rdsIntegral_sub hg hf] at hsub; linarith

/-! ### Section 5: Integrator linearity, lattice closure, and variation triangle inequality -/

private theorem rdsIntegrableOn_and_rdsIntegral_integrator_add {a b : ℝ} {f α β : ℝ → ℝ}
    (hα : RDSIntegrableOn f α a b) (hβ : RDSIntegrableOn f β a b) :
    RDSIntegrableOn f (α + β) a b ∧
      rdsIntegral a b f (α + β) = rdsIntegral a b f α + rdsIntegral a b f β := by
  have hab := hα.lt_endpoints.le; have hbvα := hα.boundedVariationOn
  have hbvβ := hβ.boundedVariationOn
  obtain ⟨hPα, hNα⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hbvα).mp hα
  obtain ⟨hPβ, hNβ⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hbvβ).mp hβ
  have hmPα := monotoneOn_posVariationFun hab hbvα; have hmNα := monotoneOn_negVariationFun hab hbvα
  have hmPβ := monotoneOn_posVariationFun hab hbvβ; have hmNβ := monotoneOn_negVariationFun hab hbvβ
  let γ₁ : ℝ → ℝ := fun x ↦ (1 * posVariationFun a b α x + 1 * posVariationFun a b β x) +
    (α a + β a)
  let γ₂ : ℝ → ℝ := fun x ↦ 1 * negVariationFun a b α x + 1 * negVariationFun a b β x
  have hm₁ : MonotoneOn γ₁ (Set.Icc a b) := fun _ hx _ hy hxy ↦
    add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (hmPα hx hy hxy) zero_le_one)
      (mul_le_mul_of_nonneg_left (hmPβ hx hy hxy) zero_le_one)) _
  have hm₂ : MonotoneOn γ₂ (Set.Icc a b) := fun _ hx _ hy hxy ↦
    add_le_add (mul_le_mul_of_nonneg_left (hmNα hx hy hxy) zero_le_one)
      (mul_le_mul_of_nonneg_left (hmNβ hx hy hxy) zero_le_one)
  obtain ⟨hint, heq⟩ := rdsIntegrableOn_and_eq_of_mono_decomp (hbvα.add hbvβ) hm₁ hm₂
    (fun x _ ↦ by dsimp only [γ₁, γ₂, Pi.add_apply]; linarith [jordan_decomposition_eq a b α x,
      jordan_decomposition_eq a b β x])
    ((RDSIntegrableOn.linear_integrator_nonneg hmPα hmPβ hPα hPβ zero_le_one
      zero_le_one).add_const_integrator _)
    (RDSIntegrableOn.linear_integrator_nonneg hmNα hmNβ hNα hNβ zero_le_one zero_le_one)
  refine ⟨hint, heq.trans ?_⟩
  rw [rdsIntegral_add_const_integrator,
    rdsIntegral_linear_integrator_nonneg hmPα hmPβ hPα hPβ zero_le_one zero_le_one,
    rdsIntegral_linear_integrator_nonneg hmNα hmNβ hNα hNβ zero_le_one zero_le_one,
    rdsIntegral_eq_posVariationFun_sub_negVariationFun hα,
    rdsIntegral_eq_posVariationFun_sub_negVariationFun hβ]; ring
/-- Addition closure of `RDSIntegrableOn` in the integrator. -/
theorem RDSIntegrableOn.integrator_add {a b : ℝ} {f α β : ℝ → ℝ} (hα : RDSIntegrableOn f α a b)
    (hβ : RDSIntegrableOn f β a b) : RDSIntegrableOn f (α + β) a b :=
  (rdsIntegrableOn_and_rdsIntegral_integrator_add hα hβ).1
/-- Additivity of `rdsIntegral` in the integrator. -/
theorem rdsIntegral_integrator_add {a b : ℝ} {f α β : ℝ → ℝ} (hα : RDSIntegrableOn f α a b)
    (hβ : RDSIntegrableOn f β a b) :
    rdsIntegral a b f (α + β) = rdsIntegral a b f α + rdsIntegral a b f β :=
  (rdsIntegrableOn_and_rdsIntegral_integrator_add hα hβ).2
private theorem rdsIntegrableOn_and_rdsIntegral_integrator_neg {a b : ℝ} {f α : ℝ → ℝ}
    (hα : RDSIntegrableOn f α a b) :
    RDSIntegrableOn f (-α) a b ∧ rdsIntegral a b f (-α) = -rdsIntegral a b f α := by
  have hab := hα.lt_endpoints.le; have hbv := hα.boundedVariationOn
  obtain ⟨hP, hN⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hbv).mp hα
  have hbv_neg : BoundedVariationOn (-α) (Set.Icc a b) :=
    (show (-α) = fun x ↦ (-1 : ℝ) * α x by ext x; simp) ▸ boundedVariationOn_const_mul_Icc (-1) hbv
  obtain ⟨hint, heq⟩ := rdsIntegrableOn_and_eq_of_mono_decomp hbv_neg
    (monotoneOn_negVariationFun hab hbv)
    (fun _ hx _ hy hxy ↦ add_le_add_left (monotoneOn_posVariationFun hab hbv hx hy hxy) (α a))
    (fun x _ ↦ by simp only [Pi.neg_apply]; linarith [jordan_decomposition_eq a b α x])
    hN (hP.add_const_integrator (α a))
  refine ⟨hint, heq.trans ?_⟩
  rw [rdsIntegral_add_const_integrator, rdsIntegral_eq_posVariationFun_sub_negVariationFun hα]; ring
/-- Negation closure of `RDSIntegrableOn` in the integrator. -/
theorem RDSIntegrableOn.integrator_neg {a b : ℝ} {f α : ℝ → ℝ} (hα : RDSIntegrableOn f α a b) :
    RDSIntegrableOn f (-α) a b := (rdsIntegrableOn_and_rdsIntegral_integrator_neg hα).1
/-- Negation linearity of `rdsIntegral` in the integrator. -/
theorem rdsIntegral_integrator_neg {a b : ℝ} {f α : ℝ → ℝ} (hα : RDSIntegrableOn f α a b) :
    rdsIntegral a b f (-α) = -rdsIntegral a b f α :=
  (rdsIntegrableOn_and_rdsIntegral_integrator_neg hα).2
private theorem rdsIntegrableOn_and_rdsIntegral_integrator_const_mul {a b : ℝ} {f α : ℝ → ℝ}
    (hα : RDSIntegrableOn f α a b) (c : ℝ) : RDSIntegrableOn f (fun x ↦ c * α x) a b ∧
      rdsIntegral a b f (fun x ↦ c * α x) = c * rdsIntegral a b f α := by
  have hnn : ∀ {r : ℝ}, 0 ≤ r → ∀ {g : ℝ → ℝ}, RDSIntegrableOn f g a b →
      RDSIntegrableOn f (fun x ↦ r * g x) a b ∧
        rdsIntegral a b f (fun x ↦ r * g x) = r * rdsIntegral a b f g := fun {r} hr {g} hg ↦ by
    have hab := hg.lt_endpoints.le; have hbv := hg.boundedVariationOn
    obtain ⟨hP, hN⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hbv).mp hg
    have hmP := monotoneOn_posVariationFun hab hbv; have hmN := monotoneOn_negVariationFun hab hbv
    obtain ⟨hint, heq⟩ := rdsIntegrableOn_and_eq_of_mono_decomp
      (boundedVariationOn_const_mul_Icc r hbv)
      (fun _ hx _ hy hxy ↦
        add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (hmP hx hy hxy) hr) (by simp)) _)
      (fun _ hx _ hy hxy ↦ add_le_add (mul_le_mul_of_nonneg_left (hmN hx hy hxy) hr) (by simp))
      (fun x _ ↦ by linarith [congrArg (r * ·) (jordan_decomposition_eq a b g x)])
      ((RDSIntegrableOn.linear_integrator_nonneg hmP hmP hP hP hr le_rfl).add_const_integrator
        (r * g a))
      (RDSIntegrableOn.linear_integrator_nonneg hmN hmN hN hN hr le_rfl)
    refine ⟨hint, heq.trans ?_⟩
    rw [rdsIntegral_add_const_integrator,
      rdsIntegral_linear_integrator_nonneg hmP hmP hP hP hr le_rfl,
      rdsIntegral_linear_integrator_nonneg hmN hmN hN hN hr le_rfl,
      rdsIntegral_eq_posVariationFun_sub_negVariationFun hg]; ring
  rcases le_or_gt 0 c with hc | hc
  · exact hnn hc hα
  · obtain ⟨hi, heq⟩ := hnn (neg_nonneg.mpr hc.le) hα.integrator_neg
    have hfun : (fun x ↦ -c * (-α) x) = fun x ↦ c * α x := by ext x; simp
    exact ⟨hfun ▸ hi, by rw [← hfun, heq, rdsIntegral_integrator_neg hα]; ring⟩
/-- Scalar multiplication closure of `RDSIntegrableOn` in the integrator. -/
theorem RDSIntegrableOn.integrator_const_mul {a b : ℝ} {f α : ℝ → ℝ}
    (hα : RDSIntegrableOn f α a b) (c : ℝ) : RDSIntegrableOn f (fun x ↦ c * α x) a b :=
  (rdsIntegrableOn_and_rdsIntegral_integrator_const_mul hα c).1
/-- Scalar multiplication linearity of `rdsIntegral` in the integrator. -/
theorem rdsIntegral_integrator_const_mul {a b : ℝ} {f α : ℝ → ℝ} (hα : RDSIntegrableOn f α a b)
    (c : ℝ) : rdsIntegral a b f (fun x ↦ c * α x) = c * rdsIntegral a b f α :=
  (rdsIntegrableOn_and_rdsIntegral_integrator_const_mul hα c).2
/-- Subtraction closure of `RDSIntegrableOn` in the integrator. -/
theorem RDSIntegrableOn.integrator_sub {a b : ℝ} {f α β : ℝ → ℝ} (hα : RDSIntegrableOn f α a b)
    (hβ : RDSIntegrableOn f β a b) : RDSIntegrableOn f (α - β) a b := by
  simpa [sub_eq_add_neg] using hα.integrator_add hβ.integrator_neg
/-- Subtraction linearity of `rdsIntegral` in the integrator. -/
theorem rdsIntegral_integrator_sub {a b : ℝ} {f α β : ℝ → ℝ} (hα : RDSIntegrableOn f α a b)
    (hβ : RDSIntegrableOn f β a b) :
    rdsIntegral a b f (α - β) = rdsIntegral a b f α - rdsIntegral a b f β := by
  rw [sub_eq_add_neg, rdsIntegral_integrator_add hα hβ.integrator_neg,
    rdsIntegral_integrator_neg hβ, sub_eq_add_neg]
/-- Linear combination closure of `RDSIntegrableOn` in the integrator. -/
theorem RDSIntegrableOn.linear_integrator {a b : ℝ} {f α β : ℝ → ℝ}
    (hα : RDSIntegrableOn f α a b) (hβ : RDSIntegrableOn f β a b) (r₁ r₂ : ℝ) :
    RDSIntegrableOn f (fun x ↦ r₁ * α x + r₂ * β x) a b :=
  (hα.integrator_const_mul r₁).integrator_add (hβ.integrator_const_mul r₂)
/-- Linearity of `rdsIntegral` in the integrator. -/
theorem rdsIntegral_linear_integrator {a b : ℝ} {f α β : ℝ → ℝ} (hα : RDSIntegrableOn f α a b)
    (hβ : RDSIntegrableOn f β a b) (r₁ r₂ : ℝ) :
    rdsIntegral a b f (fun x ↦ r₁ * α x + r₂ * β x) =
      r₁ * rdsIntegral a b f α + r₂ * rdsIntegral a b f β := by
  change rdsIntegral a b f ((fun x ↦ r₁ * α x) + (fun x ↦ r₂ * β x)) = _
  rw [rdsIntegral_integrator_add (hα.integrator_const_mul r₁) (hβ.integrator_const_mul r₂),
    rdsIntegral_integrator_const_mul hα r₁, rdsIntegral_integrator_const_mul hβ r₂]

private lemma rdsIntegrableOn_max_zero_mono {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b) :
    RDSIntegrableOn (fun x ↦ max (f x) 0) α a b := by
  have hab := hf.lt_endpoints
  have hbr : ∀ ε > 0, ∃ u v : ℝ → ℝ, IsStepBracket a b (fun x ↦ max (f x) 0) u v ∧
      rdsStepIntegral a b (u - v) α < ε := fun ε hε ↦ by
    obtain ⟨u, v, ⟨hu, hv⟩, hlt⟩ := (rdsIntegrableOn_iff_exists_stepBracket hab hα
      hf.isBounded_image).mp hf ε hε
    have h0 := isStepFun_const hab 0
    have hu' := hu.1.max h0; have hv' := hv.1.max h0
    refine ⟨_, _, ⟨⟨hu', fun x hx ↦ max_le_max_right 0 (hu.2 x hx)⟩,
      ⟨hv', fun x hx ↦ max_le_max_right 0 (hv.2 x hx)⟩⟩,
      (rdsStepIntegral_mono hα (hu.1.sub hv.1) (hu'.sub hv') fun x hx ↦ ?_).trans_lt hlt⟩
    have hvu : v x ≤ u x := (hv.2 x hx).trans (hu.2 x hx); dsimp only [Pi.sub_apply]
    rcases le_total (u x) 0 with hu0 | hu0
    · rw [max_eq_right hu0, max_eq_right (hvu.trans hu0)]; linarith
    · rw [max_eq_left hu0]; exact sub_le_sub_left (le_max_left (v x) 0) (u x)
  obtain ⟨_, _, huv₀, -⟩ := hbr 1 zero_lt_one
  exact (rdsIntegrableOn_iff_exists_stepBracket hab hα huv₀.isBounded_image).mpr hbr
/-- Positive-part closure `x ↦ max (f x) 0` of `RDSIntegrableOn`. -/
theorem RDSIntegrableOn.max_zero {a b : ℝ} {f α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b) :
    RDSIntegrableOn (fun x ↦ max (f x) 0) α a b := by
  have hab := hf.lt_endpoints.le; have hα := hf.boundedVariationOn
  obtain ⟨hfp, hfn⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hf
  exact (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mpr
    ⟨rdsIntegrableOn_max_zero_mono (monotoneOn_posVariationFun hab hα) hfp,
      rdsIntegrableOn_max_zero_mono (monotoneOn_negVariationFun hab hα) hfn⟩
/-- Negative-part closure `x ↦ max (-f x) 0` of `RDSIntegrableOn`. -/
theorem RDSIntegrableOn.neg_max_zero {a b : ℝ} {f α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b) :
    RDSIntegrableOn (fun x ↦ max (-f x) 0) α a b := hf.neg.max_zero
/-- Pointwise maximum closure of `RDSIntegrableOn`. -/
theorem RDSIntegrableOn.max {a b : ℝ} {f g α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b)
    (hg : RDSIntegrableOn g α a b) : RDSIntegrableOn (fun x ↦ max (f x) (g x)) α a b := by
  refine (hg.add (hf.sub hg).max_zero).congr (fun x _ ↦ ?_) (Set.eqOn_refl α _)
  simp only [Pi.add_apply, Pi.sub_apply]; rcases le_total (f x) (g x) with hle | hge
  · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_right hle, add_zero]
  · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_left hge]; ring
/-- Pointwise minimum closure of `RDSIntegrableOn`. -/
theorem RDSIntegrableOn.min {a b : ℝ} {f g α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b)
    (hg : RDSIntegrableOn g α a b) : RDSIntegrableOn (fun x ↦ min (f x) (g x)) α a b := by
  refine (hf.sub (hf.sub hg).max_zero).congr (fun x _ ↦ ?_) (Set.eqOn_refl α _)
  simp only [Pi.sub_apply]; rcases le_total (f x) (g x) with hle | hge
  · rw [max_eq_right (sub_nonpos.mpr hle), min_eq_left hle, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr hge), min_eq_right hge]; ring
/-- Absolute-value closure `x ↦ |f x|` of `RDSIntegrableOn`. -/
theorem RDSIntegrableOn.abs {a b : ℝ} {f α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b) :
    RDSIntegrableOn (fun x ↦ |f x|) α a b := by
  refine (hf.max_zero.add hf.neg_max_zero).congr (fun x _ ↦ ?_) (Set.eqOn_refl α _)
  simp only [Pi.add_apply]; rcases le_total (f x) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), abs_of_nonpos hle, zero_add]
  · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), abs_of_nonneg hge, add_zero]
/-- Integrability of `f ∈ RDS_α[a, b]` against `variationFun a b α`. -/
theorem RDSIntegrableOn.variationFun {a b : ℝ} {f α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b) :
    RDSIntegrableOn f (Papers.arxiv_2405_18341.variationFun a b α) a b := by
  obtain ⟨hp, hn⟩ :=
    (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hf.boundedVariationOn).mp hf
  exact (hp.integrator_add hn).congr (Set.eqOn_refl f _)
    fun x _ ↦ posVariationFun_add_negVariationFun a b α x
private lemma abs_rdsIntegral_le_of_monotoneOn {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b) :
    |rdsIntegral a b f α| ≤ rdsIntegral a b (fun x ↦ |f x|) α := by
  refine abs_le.mpr ⟨?_, rdsIntegral_mono hα hf hf.abs fun x _ ↦ le_abs_self (f x)⟩
  rw [← rdsIntegral_neg hf.abs]; exact rdsIntegral_mono hα hf.abs.neg hf fun x _ ↦ neg_abs_le (f x)
/-- Triangle inequality `|∫_a^b f dα| ≤ ∫_a^b |f| d(Vα)` for the RDS integral. -/
theorem abs_rdsIntegral_le_variationFun {a b : ℝ} {f α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b) :
    |rdsIntegral a b f α| ≤ rdsIntegral a b (fun x ↦ |f x|) (variationFun a b α) := by
  have hab := hf.lt_endpoints.le; have hα := hf.boundedVariationOn
  obtain ⟨hp, hn⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hf
  have h1 := abs_rdsIntegral_le_of_monotoneOn (monotoneOn_posVariationFun hab hα) hp
  have h2 := abs_rdsIntegral_le_of_monotoneOn (monotoneOn_negVariationFun hab hα) hn
  rw [rdsIntegral_eq_posVariationFun_sub_negVariationFun hf,
    rdsIntegral_congr (Set.eqOn_refl _ _) (β := posVariationFun a b α + negVariationFun a b α)
      (fun x _ ↦ (posVariationFun_add_negVariationFun a b α x).symm),
    rdsIntegral_integrator_add hp.abs hn.abs]
  exact (abs_sub _ _).trans (add_le_add h1 h2)
/-- Bound `|∫_a^b f dα| ≤ M * Vα(b)` when `f ∈ RDS_α[a, b]` satisfies `|f x| ≤ M` on `[a, b]`. -/
theorem abs_rdsIntegral_le_mul_variation {a b M : ℝ} {f α : ℝ → ℝ} (hf : RDSIntegrableOn f α a b)
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : |rdsIntegral a b f α| ≤ M * variationFun a b α b := by
  have hab := hf.lt_endpoints; have hα := hf.boundedVariationOn
  have hmV := monotoneOn_variationFun hab.le hα; have hbvV := boundedVariationOn_variationFun hα
  have hc := isStepFun_const hab M
  refine (abs_rdsIntegral_le_variationFun hf).trans
    ((rdsIntegral_mono hmV hf.abs.variationFun (hc.rdsIntegrableOn hbvV) hM).trans_eq ?_)
  rw [← rdsStepIntegral_eq_rdsIntegral hbvV hc, rdsStepIntegral_const_eq_mul_sub hab hbvV M,
    variationFun_left, sub_zero]


end Papers.arxiv_2405_18341
