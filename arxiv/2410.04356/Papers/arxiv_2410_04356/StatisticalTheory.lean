module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Zhao, Aaron J. Molstad, Adam J.
   Rothman, "Subspace decompositions for association structure learning in multivariate
   categorical response regression", arXiv:2410.04356 (v1), https://arxiv.org/abs/2410.04356.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04356.FiberAndTarget
public import Papers.arxiv_2410_04356.BregmanCurvature
public import TauCeti.Probability.Distributions.Categorical.Basic

/-!
# High-Dimensional Statistical Error Bounds (Theorem 2 and Corollary 1)

Formalization of Section 6 (`\label{sec:stat_prop}`) main estimation bounds of `arXiv:2410.04356v1`
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.04356».thm_main_1_poisson`: non-asymptotic Frobenius estimation error bound
  for the group-lasso penalized Poisson categorical response estimator (`\label{thm:main_1}`(i))
  under unit weights `w_g = 1` and `(√Λ)`-scaled regularity conditions.
* `Papers.«arxiv-2410.04356».thm_main_1_multinomial`: non-asymptotic Frobenius estimation error
  bound for the single-trial multinomial group-lasso estimator (`\label{thm:main_1}`(ii)) under
  unit weights `w_g = 1`.
* `Papers.«arxiv-2410.04356».corol_1_global`, `Papers.«arxiv-2410.04356».corol_1_local`:
  specializations of Theorem 2(ii) (Corollary 1) to global (`t = 1`) and local (`t ≥ 2`)
  association learning with explicit parameter-count and group-cardinality bounds.

## Source correspondence

Corresponds to `arXivDraft_main.tex` (`arXiv:2410.04356v1`) Section 6
(`\label{thm:main_1}`, Corollary 1).

## Formalization notes

In `arXivDraft_main.tex:936-938` (Theorem 2(i)), the Poisson rate upper bound `Λ` from Assumption 3'
appears inside the tuning parameter `λ = ξ B C (√(Λ m / n) + √(Λ log|G| / n))` (`L936`) but was
omitted from the displayed Frobenius error bound (`L938`) and regularity conditions (`L936`).
`thm_main_1_poisson` includes the required `√Λ` factor on the RHS and `(√Λ, Λ)` scaling in
`hreg1`/`hreg2`, and `MainResultsAndErrata` provides explicit counterexamples to the unscaled
Poisson RHS (`L938`) and unscaled Poisson regularity condition (`L936`).
-/

public section

namespace Papers.arxiv_2410_04356

open MeasureTheory Optimization ProbabilityTheory Real
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators ENNReal NNReal

section Theorem2AndCorollary1

private lemma measureReal_inter_ge_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E₁ E₂ : Set Ω} {p₁ p₂ : ℝ}
    (hE₁ : NullMeasurableSet E₁ P) (hE₂ : NullMeasurableSet E₂ P)
    (hp₁ : 1 - p₁ ≤ P.real E₁) (hp₂ : 1 - p₂ ≤ P.real E₂) :
    1 - (p₁ + p₂) ≤ P.real (E₁ ∩ E₂) := by
  have h1 : P.real E₁ᶜ ≤ p₁ := by linarith [probReal_compl_eq_one_sub₀ hE₁]
  have h2 : P.real E₂ᶜ ≤ p₂ := by linarith [probReal_compl_eq_one_sub₀ hE₂]
  have hu : P.real (E₁ᶜ ∪ E₂ᶜ) ≤ p₁ + p₂ := (measureReal_union_le E₁ᶜ E₂ᶜ).trans (add_le_add h1 h2)
  have hnm : NullMeasurableSet (E₁ ∩ E₂) P := hE₁.inter hE₂
  rw [← Set.compl_inter] at hu
  linarith [probReal_compl_eq_one_sub₀ hnm]

private lemma card_assocSpace_le_sum_choose (q d : ℕ) :
    (assocSpace q d).card ≤ ∑ l ∈ Finset.range (d + 1), Nat.choose q l := by
  rw [assocSpace_eq_biUnion_assocOrderSpace]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [assocOrderSpace_def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_assocGroup_le (q d t : ℕ) :
    Fintype.card ({S // S ∈ assocSpace q d} × Fin t) ≤
      t * ∑ l ∈ Finset.range (d + 1), Nat.choose q l := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left t (card_assocSpace_le_sum_choose q d)

/-- Theorem 2(i) (`\label{thm:main_1}`): high-probability Frobenius error bound for the
group-lasso penalized Poisson categorical response estimator under unit weights `w_g = 1`,
predictor scaling, bounded log-means, and high-probability RSC. -/
theorem thm_main_1_poisson {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (hn : 0 < n) (ht : 0 < t)
    {pBlk : Fin t → ℕ} (hp : ∀ j, 0 < pBlk j)
    {C Λ R A kappaPois B B' xi : ℝ}
    (hC : 0 < C) (hΛ : 0 < Λ) (hR : 0 < R) (hkappa : 0 < kappaPois)
    (hB : 24 ≤ B) (hB' : B' ≤ 2) (hxi : 1 ≤ xi)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ)
    (Y : Fin n → Ω → Fin (∏ k, J k) → ℝ)
    (Y_nat : Fin n → Ω → Fin (∏ k, J k) → ℕ)
    (hY_cast : ∀ ω i k, Y i ω k = (Y_nat i ω k : ℝ))
    (BHat : Ω → Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    (p_rsc : ℝ)
    (hx : HasPredictorScaling (q := q) (d := d) pBlk (fun _ _ ↦ 1) C x)
    (hpois_bd : ∀ i : Fin n, ∀ k : Fin (∏ l, J l),
      poissonMean (thetaDag 1 θStar *ᵥ x i) k ≤ Λ)
    (hindep : iIndepFun (fun ik : Fin n × Fin (∏ l, J l) ↦ fun ω ↦ Y_nat ik.1 ω ik.2) P)
    (hlaw : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), HasLaw (fun ω ↦ Y_nat i ω k)
      (poissonMeasure ⟨poissonMean (thetaDag 1 θStar *ᵥ x i) k,
        (poissonMean_pos _ _).le⟩) P)
    (hrsc_prob : 1 - p_rsc ≤ P.real {ω | SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1) 1
      (poissonLoss x (fun i ↦ Y i ω)) (poissonLossGrad x (fun i ↦ Y i ω))
      (thetaDag 1 θStar) R A C kappaPois})
    (hmin : ∀ ω, IsMinOn (fun B_cand ↦ reparamPoissonLoss J U x (fun i ↦ Y i ω) B_cand +
      (xi * B * C * (Real.sqrt (Λ * ((Finset.univ.sup fun g :
          {S // S ∈ assocSpace q d} × Fin t ↦ interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) /
          (n : ℝ)) + Real.sqrt (Λ * Real.log (Fintype.card
          ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ)))) *
        groupLassoPenalty J pBlk (fun _ _ ↦ 1) (betaSlice B_cand)) Set.univ (BHat ω))
    (hd : trueMaxOrder J pBlk (betaDag J U 1 θStar) ≤ d)
    (hreg1 : (xi - 1) * (Real.sqrt (((Finset.univ.sup fun g :
        {S // S ∈ assocSpace q d} × Fin t ↦ interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) /
        (n : ℝ)) + Real.sqrt (Real.log (Fintype.card
        ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ))) ≤ (1 / 8 : ℝ) * Real.sqrt Λ)
    (hreg2 : ((Finset.univ.sup fun g :
        {S // S ∈ assocSpace q d} × Fin t ↦ interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) /
        (n : ℝ) + Real.log (Fintype.card
        ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ) ≤ (1 / 128 : ℝ) * Λ)
    (hlam_le : (xi * B * C * (Real.sqrt (Λ * ((Finset.univ.sup fun g :
          {S // S ∈ assocSpace q d} × Fin t ↦ interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) /
          (n : ℝ)) + Real.sqrt (Λ * Real.log (Fintype.card
          ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ)))) *
        Real.sqrt ((groupSupport J pBlk (betaDag J U 1 θStar)).card : ℝ) ≤
      R * kappaPois / 6)
    (hcompat : 96 * max (A * C ^ 2 * (Real.log (Fintype.card
        ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ) +
      ((Finset.univ.sup fun g : {S // S ∈ assocSpace q d} × Fin t ↦
        interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) / (n : ℝ))) 0 *
      ((groupSupport J pBlk (betaDag J U 1 θStar)).card : ℝ) ≤ kappaPois) :
    let G := {S // S ∈ assocSpace q d} × Fin t
    let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
    let SCard : ℕ := (groupSupport J pBlk (betaDag J U 1 θStar)).card
    let θDag := thetaDag 1 θStar
    let bDag := betaDag J U 1 θStar
    1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) ≤
      P.real {ω |
        ‖stackedBasis J U d * BHat ω - θDag‖ = ‖embedBeta (BHat ω) - bDag‖ ∧
        ‖embedBeta (BHat ω) - bDag‖ ≤
          (6 * xi * B * C * Real.sqrt (SCard : ℝ) / kappaPois) *
            (Real.sqrt (Λ * (m : ℝ) / (n : ℝ)) +
              Real.sqrt (Λ * Real.log (Fintype.card G : ℝ) / (n : ℝ)))} := by
  intro G m SCard θDag bDag
  have _ : Nonempty G := nonempty_assocGroup ht
  let w : Finset (Fin q) → Fin t → ℝ := fun _ _ ↦ 1
  have hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j := fun _ _ _ ↦ zero_lt_one
  have hH_orth : ∀ S ∈ assocSpace q d, (interactionBasis J U S).IsOrthonormalCols :=
    fun S _ ↦ isOrthonormalCols_interactionBasis hU S
  have hm_le : ∀ g : G, interactionParamCount J g.1.1 * pBlk g.2 ≤ m :=
    fun g ↦ Finset.le_sup (f := fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2)
      (Finset.mem_univ g)
  have hm_pos : 0 < m := lt_of_lt_of_le (by simpa [interactionParamCount_empty] using hp ⟨0, ht⟩)
    (hm_le ⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, ⟨0, ht⟩⟩)
  let lam : ℝ := xi * B * C *
    (Real.sqrt (Λ * (m : ℝ) / (n : ℝ)) + Real.sqrt (Λ * Real.log (Fintype.card G : ℝ) / (n : ℝ)))
  have hlam_pos : 0 < lam := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_m : 0 < Real.sqrt (Λ * (m : ℝ) / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_G : 0 ≤ Real.sqrt (Λ * Real.log (Fintype.card G : ℝ) / (n : ℝ)) :=
      Real.sqrt_nonneg _
    have hxi_pos : 0 < xi := lt_of_lt_of_le zero_lt_one hxi
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) hB
    positivity
  have hscore := probReal_poissonScore_matrix_dualNorm_le (q := q) (d := d) (t := t) (m := m)
    (n := n) (J := J) (U := U) (pBlk := pBlk) (x := x) (θDag := θDag) (Y := Y_nat) (w := w)
    (C := C) (Λ := Λ) (B := B) (B' := B') (xi := xi)
    hm_le hn hC hΛ hw hB hB' hxi hH_orth
    (fun i S hS j ↦ hasPredictorScaling_iff.mp hx i j S hS) hpois_bd hindep hlaw hreg1 hreg2
  dsimp only at hscore
  let E₁ : Set Ω := {ω | SatisfiesRSC (n := n) J U d pBlk w 1
    (poissonLoss x (fun i ↦ Y i ω)) (poissonLossGrad x (fun i ↦ Y i ω)) θDag R A C kappaPois}
  let E₂ : Set Ω := {ω | groupLassoDualNorm (G := G) (fun g ↦ w g.1.1 g.2)
    (scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag *ᵥ x i))
      (fun i k ↦ (Y_nat i ω k : ℝ))) ≤ lam / 2}
  have hE₁_meas : NullMeasurableSet E₁ P := by
    let P_rsc : Prop :=
      SatisfiesRSC (n := n) J U d pBlk w 1 (poissonLoss x (fun _ _ ↦ 0))
        (poissonLossGrad x (fun _ _ ↦ 0)) θDag R A C kappaPois
    have hcongr : ∀ ω, ω ∈ E₁ ↔ P_rsc := fun ω ↦
      satisfiesRSC_poisson_congr (fun i ↦ Y i ω) (fun _ _ ↦ 0)
    classical
    rw [show E₁ = if P_rsc then Set.univ else ∅ by
      ext ω; split_ifs with h
      · exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ (hcongr ω).mpr h⟩
      · exact ⟨fun hω ↦ h ((hcongr ω).mp hω), False.elim⟩]
    split_ifs <;> simp
  have hE₂_meas : NullMeasurableSet E₂ P := by
    have hae : ∀ g : G, AEMeasurable (fun ω ↦ ‖poissonScoreVec J U pBlk x θDag Y_nat ω g‖) P :=
      fun g ↦ by
        have hY_meas : ∀ i k, AEMeasurable (fun ω ↦ (Y_nat i ω k : ℝ)) P :=
          fun i k ↦ measurable_from_nat.comp_aemeasurable (hlaw i k).aemeasurable
        rw [show (fun ω ↦ ‖poissonScoreVec J U pBlk x θDag Y_nat ω g‖) =
            fun ω ↦ Real.sqrt (∑ idx, (poissonScoreVec J U pBlk x θDag Y_nat ω g idx) ^ 2) from
          funext fun ω ↦ by
            rw [EuclideanSpace.norm_eq]; congr 1
            exact Finset.sum_congr rfl fun idx _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
        refine continuous_sqrt.measurable.comp_aemeasurable
          (Finset.aemeasurable_fun_sum Finset.univ fun idx _ ↦ AEMeasurable.pow_const ?_ 2)
        have hexpr : (fun ω ↦ poissonScoreVec J U pBlk x θDag Y_nat ω g idx) =
            fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k : Fin (∏ l, J l),
              (interactionBasis J U g.1.1) k (finProdFinEquiv.symm idx).1 *
                (poissonMean (θDag *ᵥ x i) k - (Y_nat i ω k : ℝ))) *
              predSubvec pBlk (x i) g.2 (finProdFinEquiv.symm idx).2 := funext fun ω ↦ by
          simp only [poissonScoreVec_apply, scoreBlockMatrix_apply, Matrix.mulVec,
            Matrix.transpose_apply, dotProduct, Pi.sub_apply]
        rw [hexpr]
        refine .const_mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_) _
        exact (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
          .const_mul (.const_sub (hY_meas i k) _) _).mul_const _
    have hE₂_eq : E₂ = (⋃ g : G, {ω | (lam / 2) * w g.1.1 g.2 <
        ‖poissonScoreVec J U pBlk x θDag Y_nat ω g‖})ᶜ := by
      ext ω; simp only [E₂, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
        not_lt]
      rw [show (scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag *ᵥ x i))
          (fun i k ↦ (Y_nat i ω k : ℝ))) =
          fun g ↦ scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag *ᵥ x i))
            (fun i k ↦ (Y_nat i ω k : ℝ)) g from rfl,
        groupLassoDualNorm_scoreBlock_eq, groupLassoDualNorm_le_iff (fun g ↦ hw g.1.1 g.1.2 g.2)]
      simp_rw [← poissonScoreVec_def]; exact Iff.rfl
    rw [hE₂_eq]
    exact (NullMeasurableSet.iUnion fun g ↦
      (hae g).nullMeasurable measurableSet_Ioi).compl
  have hinter := measureReal_inter_ge_of_compl_le hE₁_meas hE₂_meas hrsc_prob hscore
  have hΨ_eq :
      groupCompatibility (groupSupport J pBlk bDag)
        (fun g : {S // S ∈ assocSpace q q} × Fin t ↦ w g.1.1 g.2) =
      Real.sqrt (SCard : ℝ) := by
    rw [groupCompatibility_ones (fun _ _ ↦ rfl)]
  refine hinter.trans (measureReal_mono fun ω ⟨hω_rsc, hω_dual⟩ ↦ ?_)
  have hY_eq : (fun i ↦ Y i ω) = fun i k ↦ (Y_nat i ω k : ℝ) :=
    funext fun i ↦ funext fun k ↦ hY_cast ω i k
  have hcompat' : 96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) +
      ((Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) /
        (n : ℝ))) 0 *
      groupCompatibility (groupSupport J pBlk bDag)
        (fun g : {S // S ∈ assocSpace q q} × Fin t ↦ w g.1.1 g.2) ^ 2 ≤ kappaPois := by
    rw [hΨ_eq, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcompat
  have hsmall' : lam *
      groupCompatibility (groupSupport J pBlk bDag)
        (fun g : {S // S ∈ assocSpace q q} × Fin t ↦ w g.1.1 g.2) ≤
      R * kappaPois / 6 := by
    rw [hΨ_eq]; exact hlam_le
  have hω_dual' :
      have : Nonempty ({S // S ∈ assocSpace q d} × Fin t) := nonempty_assocGroup ht
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t) (fun g ↦ w g.1.1 g.2)
        (scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag *ᵥ x i))
          (fun i ↦ Y i ω)) ≤ lam / 2 := by
    change groupLassoDualNorm (G := G) (fun g ↦ w g.1.1 g.2)
      (scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag *ᵥ x i))
        (fun i k ↦ (Y_nat i ω k : ℝ))) ≤ lam / 2 at hω_dual
    rw [← hY_eq] at hω_dual; exact hω_dual
  have horacle := oracle_bound_poisson_deterministic hU ht pBlk hw x (fun i ↦ Y i ω) θStar
    hR hkappa hlam_pos hd hcompat' hsmall' hω_rsc hω_dual' (hmin ω)
  refine ⟨horacle.1, horacle.2.trans_eq ?_⟩
  rw [hΨ_eq]; dsimp only [lam]; ring

/-- Theorem 2(ii) (`\label{thm:main_1}`): high-probability Frobenius error bound for the
single-trial multinomial group-lasso estimator under unit weights `w_g = 1`, predictor scaling,
and high-probability RSC. -/
theorem thm_main_1_multinomial {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (hn : 0 < n) (ht : 0 < t)
    {pBlk : Fin t → ℕ} (hp : ∀ j, 0 < pBlk j)
    {C R A kappaMult B B' xi : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hkappa : 0 < kappaMult)
    (hB : 6 ≤ B) (hB' : B' ≤ 2) (hxi : 1 ≤ xi)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ)
    (Y : Fin n → Ω → Fin (∏ k, J k) → ℝ)
    (Y_nat : Fin n → Ω → Fin (∏ k, J k) → ℕ)
    (hY_cast : ∀ ω i k, Y i ω k = (Y_nat i ω k : ℝ))
    (hY_sum : ∀ ω i, (∑ k : Fin (∏ l, J l), Y i ω k) = 1)
    (BHat : Ω → Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    (p_rsc : ℝ)
    (hx : HasPredictorScaling (q := q) (d := d) pBlk (fun _ _ ↦ 1) C x)
    (hindep : iIndepFun Y_nat P)
    (hlaw : ∀ i : Fin n, HasLaw (Y_nat i) (TauCeti.Probability.multinomialMeasure 1
      (multinomialSimplex (Finset.prod_pos fun k _ ↦ (hU k).pos)
        (thetaDag (identifiabilityProj (∏ k, J k)) θStar *ᵥ x i))) P)
    (hrsc_prob : 1 - p_rsc ≤ P.real {ω | SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1)
      (identifiabilityProj (∏ k, J k))
      (multinomialLoss x (fun i ↦ Y i ω)) (multinomialLossGrad x (fun i ↦ Y i ω))
      (thetaDag (identifiabilityProj (∏ k, J k)) θStar) R A C kappaMult})
    (hmin : ∀ ω, IsMinOn (fun B_cand ↦ reparamMultinomialLoss J U x (fun i ↦ Y i ω) B_cand +
      (xi * B * C * (Real.sqrt (((Finset.univ.sup fun g :
          {S // S ∈ assocSpace q d} × Fin t ↦ interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) /
          (n : ℝ)) + Real.sqrt (Real.log (Fintype.card
          ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ)))) *
        groupLassoPenalty J pBlk (fun _ _ ↦ 1) (betaSlice B_cand)) Set.univ (BHat ω))
    (hd : trueMaxOrder J pBlk
      (betaDag J U (identifiabilityProj (∏ k, J k)) θStar) ≤ d)
    (hlam_le : (xi * B * C * (Real.sqrt (((Finset.univ.sup fun g :
          {S // S ∈ assocSpace q d} × Fin t ↦ interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) /
          (n : ℝ)) + Real.sqrt (Real.log (Fintype.card
          ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ)))) *
        Real.sqrt ((groupSupport J pBlk
          (betaDag J U (identifiabilityProj (∏ k, J k)) θStar)).card : ℝ) ≤
      R * kappaMult / 6)
    (hcompat : 96 * max (A * C ^ 2 * (Real.log (Fintype.card
        ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ) +
      ((Finset.univ.sup fun g : {S // S ∈ assocSpace q d} × Fin t ↦
        interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) / (n : ℝ))) 0 *
      ((groupSupport J pBlk
        (betaDag J U (identifiabilityProj (∏ k, J k)) θStar)).card : ℝ) ≤ kappaMult) :
    let G := {S // S ∈ assocSpace q d} × Fin t
    let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
    let P_V := identifiabilityProj (∏ k, J k)
    let θDag := thetaDag P_V θStar
    let bDag := betaDag J U P_V θStar
    let SCard : ℕ := (groupSupport J pBlk bDag).card
    1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) ≤
      P.real {ω |
        ‖stackedBasis J U d * BHat ω - θDag‖ = ‖embedBeta (BHat ω) - bDag‖ ∧
        ‖embedBeta (BHat ω) - bDag‖ ≤
          (6 * xi * B * C * Real.sqrt (SCard : ℝ) / kappaMult) *
            (Real.sqrt ((m : ℝ) / (n : ℝ)) +
              Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)))} := by
  intro G m P_V θDag bDag SCard
  have _ : Nonempty G := nonempty_assocGroup ht
  have hK : 0 < ∏ k, J k := Finset.prod_pos fun k _ ↦ (hU k).pos
  let w : Finset (Fin q) → Fin t → ℝ := fun _ _ ↦ 1
  have hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j := fun _ _ _ ↦ zero_lt_one
  have hH_orth : ∀ S ∈ assocSpace q d, (interactionBasis J U S).IsOrthonormalCols :=
    fun S _ ↦ isOrthonormalCols_interactionBasis hU S
  have hm_le : ∀ g : G, interactionParamCount J g.1.1 * pBlk g.2 ≤ m :=
    fun g ↦ Finset.le_sup (f := fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2)
      (Finset.mem_univ g)
  let lam : ℝ := xi * B * C *
    (Real.sqrt ((m : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)))
  have hlam_pos : 0 < lam := by
    have hm_pos : 0 < m := lt_of_lt_of_le (by simpa [interactionParamCount_empty] using hp ⟨0, ht⟩)
      (hm_le ⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, ⟨0, ht⟩⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_m : 0 < Real.sqrt ((m : ℝ) / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_G : 0 ≤ Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)) := Real.sqrt_nonneg _
    have hxi_pos : 0 < xi := lt_of_lt_of_le zero_lt_one hxi
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) hB
    positivity
  have hscore := probReal_multinomialScore_matrix_dualNorm_le (q := q) (d := d) (t := t) (m := m)
    (n := n) (J := J) (U := U) (pBlk := pBlk) (x := x) (θDag := θDag) (Y := Y_nat) (w := w)
    (C := C) (B := B) (B' := B') (xi := xi)
    hm_le hn hK hC hw hB hB' hxi hH_orth
    (fun i S hS j ↦ hasPredictorScaling_iff.mp hx i j S hS) hindep hlaw
  dsimp only at hscore
  let E₁ : Set Ω := {ω | SatisfiesRSC (n := n) J U d pBlk w P_V
    (multinomialLoss x (fun i ↦ Y i ω))
      (multinomialLossGrad x (fun i ↦ Y i ω)) θDag R A C kappaMult}
  let E₂ : Set Ω := {ω | groupLassoDualNorm (G := G) (fun g ↦ w g.1.1 g.2)
    (scoreBlockMatrix J U pBlk x (fun i ↦ softmaxProb (θDag *ᵥ x i))
      (fun i k ↦ (Y_nat i ω k : ℝ))) ≤ lam / 2}
  have hE₁_meas : NullMeasurableSet E₁ P := by
    let y₀ : Fin n → Fin (∏ k, J k) → ℝ :=
      fun _ k ↦ if (k : ℕ) = 0 then 1 else 0
    have hy₀ : ∀ i, (∑ k : Fin (∏ l, J l), y₀ i k) = 1 := fun i ↦ by
      rw [Finset.sum_eq_single ⟨0, hK⟩]
      · simp [y₀]
      · intro k _ hk
        have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [y₀, hk0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    let P_rsc : Prop :=
      SatisfiesRSC (n := n) J U d pBlk w P_V (multinomialLoss x y₀) (multinomialLossGrad x y₀)
        θDag R A C kappaMult
    classical
    have hcongr : ∀ ω, ω ∈ E₁ ↔ P_rsc := fun ω ↦
      satisfiesRSC_multinomial_congr (fun i ↦ by rw [hY_sum ω i, hy₀ i])
    rw [show E₁ = if P_rsc then Set.univ else ∅ by
      ext ω; split_ifs with h
      · exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ (hcongr ω).mpr h⟩
      · exact ⟨fun hω ↦ h ((hcongr ω).mp hω), False.elim⟩]
    split_ifs <;> simp
  have hE₂_meas : NullMeasurableSet E₂ P := by
    have hae : ∀ g : G, AEMeasurable (fun ω ↦ ‖multinomialScoreVec J U pBlk x θDag Y_nat ω g‖) P :=
      fun g ↦ by
        have hY_meas : ∀ i (k : Fin (∏ l, J l)), AEMeasurable (fun ω ↦ (Y_nat i ω k : ℝ)) P :=
          fun i k ↦ (measurable_from_nat.comp (measurable_pi_apply k)).comp_aemeasurable
            (hlaw i).aemeasurable
        rw [show (fun ω ↦ ‖multinomialScoreVec J U pBlk x θDag Y_nat ω g‖) =
            fun ω ↦ Real.sqrt (∑ idx, (multinomialScoreVec J U pBlk x θDag Y_nat ω g idx) ^ 2) from
          funext fun ω ↦ by
            rw [EuclideanSpace.norm_eq]; congr 1
            exact Finset.sum_congr rfl fun idx _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
        refine continuous_sqrt.measurable.comp_aemeasurable
          (Finset.aemeasurable_fun_sum Finset.univ fun idx _ ↦ AEMeasurable.pow_const ?_ 2)
        have hexpr : (fun ω ↦ multinomialScoreVec J U pBlk x θDag Y_nat ω g idx) =
            fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k : Fin (∏ l, J l),
              (interactionBasis J U g.1.1) k (finProdFinEquiv.symm idx).1 *
                (softmaxProb (θDag *ᵥ x i) k - (Y_nat i ω k : ℝ))) *
              predSubvec pBlk (x i) g.2 (finProdFinEquiv.symm idx).2 := funext fun ω ↦ by
          simp only [multinomialScoreVec_apply, scoreBlockMatrix_apply, Matrix.mulVec,
            Matrix.transpose_apply, dotProduct, Pi.sub_apply]
        rw [hexpr]
        refine .const_mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_) _
        exact (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
          .const_mul (.const_sub (hY_meas i k) _) _).mul_const _
    have hE₂_eq : E₂ = (⋃ g : G, {ω | (lam / 2) * w g.1.1 g.2 <
        ‖multinomialScoreVec J U pBlk x θDag Y_nat ω g‖})ᶜ := by
      ext ω; simp only [E₂, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
        not_lt]
      rw [show (scoreBlockMatrix J U pBlk x (fun i ↦ softmaxProb (θDag *ᵥ x i))
          (fun i k ↦ (Y_nat i ω k : ℝ))) =
          fun g ↦ scoreBlockMatrix J U pBlk x (fun i ↦ softmaxProb (θDag *ᵥ x i))
            (fun i k ↦ (Y_nat i ω k : ℝ)) g from rfl,
        groupLassoDualNorm_scoreBlock_eq, groupLassoDualNorm_le_iff (fun g ↦ hw g.1.1 g.1.2 g.2)]
      simp_rw [← multinomialScoreVec_def]; exact Iff.rfl
    rw [hE₂_eq]
    exact (NullMeasurableSet.iUnion fun g ↦
      (hae g).nullMeasurable measurableSet_Ioi).compl
  have hinter := measureReal_inter_ge_of_compl_le hE₁_meas hE₂_meas hrsc_prob hscore
  have hΨ_eq :
      groupCompatibility (groupSupport J pBlk bDag)
        (fun g : {S // S ∈ assocSpace q q} × Fin t ↦ w g.1.1 g.2) =
      Real.sqrt (SCard : ℝ) := by
    rw [groupCompatibility_ones (fun _ _ ↦ rfl)]
  refine hinter.trans (measureReal_mono fun ω ⟨hω_rsc, hω_dual⟩ ↦ ?_)
  have hY_eq : (fun i ↦ Y i ω) = fun i k ↦ (Y_nat i ω k : ℝ) :=
    funext fun i ↦ funext fun k ↦ hY_cast ω i k
  have hcompat' : 96 * max (A * C ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) +
      ((Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) /
        (n : ℝ))) 0 *
      groupCompatibility (groupSupport J pBlk bDag)
        (fun g : {S // S ∈ assocSpace q q} × Fin t ↦ w g.1.1 g.2) ^ 2 ≤ kappaMult := by
    rw [hΨ_eq, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcompat
  have hsmall' : lam *
      groupCompatibility (groupSupport J pBlk bDag)
        (fun g : {S // S ∈ assocSpace q q} × Fin t ↦ w g.1.1 g.2) ≤
      R * kappaMult / 6 := by
    rw [hΨ_eq]; exact hlam_le
  have hω_dual' :
      have : Nonempty ({S // S ∈ assocSpace q d} × Fin t) := nonempty_assocGroup ht
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t) (fun g ↦ w g.1.1 g.2)
        (scoreBlockMatrix J U pBlk x (fun i ↦ softmaxProb (θDag *ᵥ x i))
          (fun i ↦ Y i ω)) ≤ lam / 2 := by
    change groupLassoDualNorm (G := G) (fun g ↦ w g.1.1 g.2)
      (scoreBlockMatrix J U pBlk x (fun i ↦ softmaxProb (θDag *ᵥ x i))
        (fun i k ↦ (Y_nat i ω k : ℝ))) ≤ lam / 2 at hω_dual
    rw [← hY_eq] at hω_dual; exact hω_dual
  have horacle := oracle_bound_multinomial_deterministic hU ht pBlk hw x (hY_sum ω)
    θStar hR hkappa hlam_pos hd hcompat' hsmall' hω_rsc hω_dual' (hmin ω)
  refine ⟨horacle.1, horacle.2.trans_eq ?_⟩
  rw [hΨ_eq]; dsimp only [lam]; ring

private lemma prod_fin_le_prod_antitone {q d : ℕ} {f : Fin q → ℕ} (hf : Antitone f)
    (hf_pos : ∀ k, 1 ≤ f k) (hd : d ≤ q) (S : Finset (Fin q)) (hS : S.card ≤ d) :
    ∏ k ∈ S, f k ≤ ∏ l : Fin d, f ⟨l.1, by omega⟩ := by
  let g : ℕ → ℕ := fun i ↦ if hi : i < q then f ⟨i, hi⟩ else 0
  have hg : AntitoneOn g (Finset.range q) := fun a ha b hb hab ↦ by
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [g, ha, hb, ↓reduceDIte]
    exact hf (Fin.mk_le_mk.mpr hab)
  let S' : Finset ℕ := S.image Fin.val
  have hS'_sub : S' ⊆ Finset.range q := fun x hx ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr k.isLt
  have hS'_card : S'.card = S.card :=
    Finset.card_image_of_injective S Fin.val_injective
  have hprod1 : ∏ k ∈ S, f k = ∏ x ∈ S', g x := by
    rw [Finset.prod_image (fun a _ b _ h ↦ Fin.val_injective h)]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [g, k.isLt]
  have hprod2 : ∏ l : Fin d, f ⟨l.1, by omega⟩ = ∏ x ∈ Finset.range d, g x := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun l _ ↦ by
      have hl : l.1 < q := by omega
      simp [g, hl]
  rw [hprod1, hprod2]
  have hstep1 : ∀ (k : ℕ) (T : Finset ℕ), T.card = k → T ⊆ Finset.range q →
      ∏ x ∈ T, g x ≤ ∏ x ∈ Finset.range k, g x := by
    intro k
    induction k with
    | zero =>
      intro T hT _
      obtain rfl : T = ∅ := Finset.card_eq_zero.mp hT
      simp
    | succ k ih =>
      intro T hT hTsub
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      let x₀ := T.max' hTne
      have hx₀_mem : x₀ ∈ T := T.max'_mem hTne
      have hx₀_ge : ∀ x ∈ T, x ≤ x₀ := fun x hx ↦ T.le_max' x hx
      have hm_le : k ≤ x₀ := by
        by_contra hlt; push Not at hlt
        have hsub : T ⊆ Finset.range k := fun x hx ↦
          Finset.mem_range.mpr (lt_of_le_of_lt (hx₀_ge x hx) hlt)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, hT] at hle; omega
      have hcard_erase : (T.erase x₀).card = k := by
        rw [Finset.card_erase_of_mem hx₀_mem, hT, Nat.add_sub_cancel]
      have hsub_erase : T.erase x₀ ⊆ Finset.range q :=
        (Finset.erase_subset x₀ T).trans hTsub
      have hrec := ih (T.erase x₀) hcard_erase hsub_erase
      have hk_lt_q : k < q := lt_of_le_of_lt hm_le (Finset.mem_range.mp (hTsub hx₀_mem))
      have hgx : g x₀ ≤ g k := hg (Finset.mem_range.mpr hk_lt_q) (hTsub hx₀_mem) hm_le
      rw [← Finset.mul_prod_erase T g hx₀_mem, Finset.range_add_one,
        Finset.prod_insert Finset.notMem_range_self]
      exact Nat.mul_le_mul hgx hrec
  have hstep2 : ∏ x ∈ Finset.range S'.card, g x ≤ ∏ x ∈ Finset.range d, g x := by
    have hsplit : Finset.range d = Finset.range S'.card ∪
        (Finset.range d \ Finset.range S'.card) :=
      (Finset.union_sdiff_of_subset
        (Finset.range_subset.mpr fun _ hx ↦ Finset.mem_range.mpr (by omega))).symm
    rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
    have hge1 : 1 ≤ ∏ x ∈ Finset.range d \ Finset.range S'.card, g x :=
      Finset.one_le_prod fun x hx ↦ by
        have hx_lt : x < q := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1) hd
        simp only [g, hx_lt, ↓reduceDIte]
        exact hf_pos ⟨x, hx_lt⟩
    exact Nat.le_mul_of_pos_right _ hge1
  exact (hstep1 S'.card S' rfl hS'_sub).trans hstep2

private lemma interactionParamCount_le_prod_antitone {q d : ℕ} (J : Fin q → ℕ)
    (hJ : ∀ k, 2 ≤ J k) (hd : d ≤ q) (σ : Fin q ≃ Fin q)
    (hanti : Antitone fun l : Fin q ↦ J (σ l) - 1)
    {S : Finset (Fin q)} (hS : S ∈ assocSpace q d) :
    interactionParamCount J S ≤ ∏ l : Fin d, (J (σ ⟨l.1, by omega⟩) - 1) := by
  rw [interactionParamCount_eq_prod_mem]
  let T : Finset (Fin q) := S.image σ.symm
  have hprod : ∏ k ∈ S, (J k - 1) = ∏ l ∈ T, (J (σ l) - 1) := by
    rw [Finset.prod_image (fun a _ b _ h ↦ σ.symm.injective h)]
    exact Finset.prod_congr rfl fun k _ ↦ by simp
  rw [hprod]
  exact prod_fin_le_prod_antitone hanti (fun l ↦ by have := hJ (σ l); omega) hd T
    ((Finset.card_image_le).trans (mem_assocSpace.mp hS))

/-- Corollary 1(1) (`\label{thm:main_1}` Corollary 1, global association learning): high-probability
Frobenius error bound for the global single-trial multinomial group-lasso estimator (`t = 1`,
`pBlk = ![p]`, `w_g = 1`) with explicit parameter-count bound `p ∏_{l=1}^d (J_{(l)} - 1)` and
group-count bound `∑_{l=0}^d choose q l`. -/
theorem corol_1_global {q d p n : ℕ} (hd : d ≤ q) (hp : 0 < p) (hn : 0 < n)
    {J : Fin q → ℕ} (hJ : ∀ k, 2 ≤ J k)
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k))
    (σ : Fin q ≃ Fin q) (hanti : Antitone fun l : Fin q ↦ J (σ l) - 1)
    {C R A kappaMult B B' xi : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hkappa : 0 < kappaMult)
    (hB : 6 ≤ B) (hB' : B' ≤ 2) (hxi : 1 ≤ xi)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Fin n → Fin (∑ _ : Fin 1, p) → ℝ)
    (Y : Fin n → Ω → Fin (∏ k, J k) → ℝ)
    (Y_nat : Fin n → Ω → Fin (∏ k, J k) → ℕ)
    (hY_cast : ∀ ω i k, Y i ω k = (Y_nat i ω k : ℝ))
    (hY_sum : ∀ ω i, (∑ k : Fin (∏ l, J l), Y i ω k) = 1)
    (BHat : Ω → Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ _ : Fin 1, p)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ _ : Fin 1, p)) ℝ)
    (p_rsc : ℝ)
    (hx : HasPredictorScaling (q := q) (d := d) ![p] (fun _ _ ↦ 1) C x)
    (hindep : iIndepFun Y_nat P)
    (hlaw : ∀ i : Fin n, HasLaw (Y_nat i) (TauCeti.Probability.multinomialMeasure 1
      (multinomialSimplex (Finset.prod_pos fun k _ ↦ (hU k).pos)
        (thetaDag (identifiabilityProj (∏ k, J k)) θStar *ᵥ x i))) P)
    (hrsc_prob : 1 - p_rsc ≤ P.real {ω | SatisfiesRSC (n := n) J U d ![p] (fun _ _ ↦ 1)
      (identifiabilityProj (∏ k, J k))
      (multinomialLoss x (fun i ↦ Y i ω)) (multinomialLossGrad x (fun i ↦ Y i ω))
      (thetaDag (identifiabilityProj (∏ k, J k)) θStar) R A C kappaMult})
    (hmin : ∀ ω, IsMinOn (fun B_cand ↦ reparamMultinomialLoss J U x (fun i ↦ Y i ω) B_cand +
      (xi * B * C * (Real.sqrt (((Finset.univ.sup fun g :
          {S // S ∈ assocSpace q d} × Fin 1 ↦
            interactionParamCount J g.1.1 * (![p] : Fin 1 → ℕ) g.2 : ℕ) : ℝ) / (n : ℝ)) +
        Real.sqrt (Real.log (Fintype.card
          ({S // S ∈ assocSpace q d} × Fin 1) : ℝ) / (n : ℝ)))) *
        groupLassoPenalty J ![p] (fun _ _ ↦ 1) (betaSlice B_cand)) Set.univ (BHat ω))
    (hd_true : trueMaxOrder J ![p]
      (betaDag J U (identifiabilityProj (∏ k, J k)) θStar) ≤ d)
    (hlam_le : (xi * B * C * (Real.sqrt (((Finset.univ.sup fun g :
          {S // S ∈ assocSpace q d} × Fin 1 ↦
            interactionParamCount J g.1.1 * (![p] : Fin 1 → ℕ) g.2 : ℕ) : ℝ) / (n : ℝ)) +
        Real.sqrt (Real.log (Fintype.card
          ({S // S ∈ assocSpace q d} × Fin 1) : ℝ) / (n : ℝ)))) *
        Real.sqrt ((groupSupport J ![p]
          (betaDag J U (identifiabilityProj (∏ k, J k)) θStar)).card : ℝ) ≤
      R * kappaMult / 6)
    (hcompat : 96 * max (A * C ^ 2 * (Real.log (Fintype.card
        ({S // S ∈ assocSpace q d} × Fin 1) : ℝ) / (n : ℝ) +
      ((Finset.univ.sup fun g : {S // S ∈ assocSpace q d} × Fin 1 ↦
        interactionParamCount J g.1.1 * (![p] : Fin 1 → ℕ) g.2 : ℕ) : ℝ) / (n : ℝ))) 0 *
      ((groupSupport J ![p]
        (betaDag J U (identifiabilityProj (∏ k, J k)) θStar)).card : ℝ) ≤ kappaMult) :
    let G := {S // S ∈ assocSpace q d} × Fin 1
    let m : ℕ :=
      Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * (![p] : Fin 1 → ℕ) g.2
    let P_V := identifiabilityProj (∏ k, J k)
    let θDag := thetaDag P_V θStar
    let bDag := betaDag J U P_V θStar
    let SCard : ℕ := (groupSupport J ![p] bDag).card
    1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) ≤
      P.real {ω |
        ‖stackedBasis J U d * BHat ω - θDag‖ = ‖embedBeta (BHat ω) - bDag‖ ∧
        ‖embedBeta (BHat ω) - bDag‖ ≤
          (6 * xi * B * C * Real.sqrt (SCard : ℝ) / kappaMult) *
            (Real.sqrt (((p * ∏ l : Fin d, (J (σ ⟨l.1, by omega⟩) - 1) : ℕ) : ℝ) / (n : ℝ)) +
              Real.sqrt (Real.log ((∑ l ∈ Finset.range (d + 1), Nat.choose q l : ℕ) : ℝ) /
                (n : ℝ)))} := by
  intro G m P_V θDag bDag SCard
  have hmain := thm_main_1_multinomial hU hn Nat.one_pos (pBlk := ![p])
    (fun j ↦ by fin_cases j; exact hp) hC hR hkappa hB hB' hxi x Y Y_nat hY_cast hY_sum
    BHat θStar p_rsc hx hindep hlaw hrsc_prob hmin hd_true hlam_le hcompat
  dsimp only at hmain
  refine hmain.trans (measureReal_mono fun ω ⟨h1, h2⟩ ↦ ⟨h1, h2.trans ?_⟩)
  have hm_le : m ≤ p * ∏ l : Fin d, (J (σ ⟨l.1, by omega⟩) - 1) := by
    refine Finset.sup_le fun g _ ↦ ?_
    have hj0 : g.2 = 0 := Fin.ext (by omega)
    rw [hj0, Matrix.cons_val_zero, mul_comm p]
    exact Nat.mul_le_mul_right p (interactionParamCount_le_prod_antitone J hJ hd σ hanti g.1.2)
  have hG_le : Fintype.card G ≤ ∑ l ∈ Finset.range (d + 1), Nat.choose q l := by
    simpa [G] using card_assocGroup_le q d 1
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (@Fintype.card_pos G _
    (nonempty_assocGroup Nat.one_pos))
  have hpref_nn : 0 ≤ 6 * xi * B * C * Real.sqrt (SCard : ℝ) / kappaMult := by positivity
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hpref_nn
  · refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm_le)
      (Nat.cast_nonneg n))
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (Real.log_le_log hG_pos (Nat.cast_le.mpr hG_le)) (Nat.cast_nonneg n))

/-- Corollary 1(2) (`\label{thm:main_1}` Corollary 1, local association learning for `t ≥ 2`):
high-probability Frobenius error bound with explicit group cardinality upper bound
`log t + log ∑_{l=0}^d choose q l`. -/
theorem corol_1_local {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (hn : 0 < n) (ht : 2 ≤ t)
    {pBlk : Fin t → ℕ} (hp : ∀ j, 0 < pBlk j)
    {C R A kappaMult B B' xi : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hkappa : 0 < kappaMult)
    (hB : 6 ≤ B) (hB' : B' ≤ 2) (hxi : 1 ≤ xi)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ)
    (Y : Fin n → Ω → Fin (∏ k, J k) → ℝ)
    (Y_nat : Fin n → Ω → Fin (∏ k, J k) → ℕ)
    (hY_cast : ∀ ω i k, Y i ω k = (Y_nat i ω k : ℝ))
    (hY_sum : ∀ ω i, (∑ k : Fin (∏ l, J l), Y i ω k) = 1)
    (BHat : Ω → Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    (p_rsc : ℝ)
    (hx : HasPredictorScaling (q := q) (d := d) pBlk (fun _ _ ↦ 1) C x)
    (hindep : iIndepFun Y_nat P)
    (hlaw : ∀ i : Fin n, HasLaw (Y_nat i) (TauCeti.Probability.multinomialMeasure 1
      (multinomialSimplex (Finset.prod_pos fun k _ ↦ (hU k).pos)
        (thetaDag (identifiabilityProj (∏ k, J k)) θStar *ᵥ x i))) P)
    (hrsc_prob : 1 - p_rsc ≤ P.real {ω | SatisfiesRSC (n := n) J U d pBlk (fun _ _ ↦ 1)
      (identifiabilityProj (∏ k, J k))
      (multinomialLoss x (fun i ↦ Y i ω)) (multinomialLossGrad x (fun i ↦ Y i ω))
      (thetaDag (identifiabilityProj (∏ k, J k)) θStar) R A C kappaMult})
    (hmin : ∀ ω, IsMinOn (fun B_cand ↦ reparamMultinomialLoss J U x (fun i ↦ Y i ω) B_cand +
      (xi * B * C * (Real.sqrt (((Finset.univ.sup fun g :
          {S // S ∈ assocSpace q d} × Fin t ↦ interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) /
          (n : ℝ)) + Real.sqrt (Real.log (Fintype.card
          ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ)))) *
        groupLassoPenalty J pBlk (fun _ _ ↦ 1) (betaSlice B_cand)) Set.univ (BHat ω))
    (hd : trueMaxOrder J pBlk
      (betaDag J U (identifiabilityProj (∏ k, J k)) θStar) ≤ d)
    (hlam_le : (xi * B * C * (Real.sqrt (((Finset.univ.sup fun g :
          {S // S ∈ assocSpace q d} × Fin t ↦ interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) /
          (n : ℝ)) + Real.sqrt (Real.log (Fintype.card
          ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ)))) *
        Real.sqrt ((groupSupport J pBlk
          (betaDag J U (identifiabilityProj (∏ k, J k)) θStar)).card : ℝ) ≤
      R * kappaMult / 6)
    (hcompat : 96 * max (A * C ^ 2 * (Real.log (Fintype.card
        ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ) +
      ((Finset.univ.sup fun g : {S // S ∈ assocSpace q d} × Fin t ↦
        interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) / (n : ℝ))) 0 *
      ((groupSupport J pBlk
        (betaDag J U (identifiabilityProj (∏ k, J k)) θStar)).card : ℝ) ≤ kappaMult) :
    let G := {S // S ∈ assocSpace q d} × Fin t
    let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
    let P_V := identifiabilityProj (∏ k, J k)
    let θDag := thetaDag P_V θStar
    let bDag := betaDag J U P_V θStar
    let SCard : ℕ := (groupSupport J pBlk bDag).card
    1 - (p_rsc + Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) ≤
      P.real {ω |
        ‖stackedBasis J U d * BHat ω - θDag‖ = ‖embedBeta (BHat ω) - bDag‖ ∧
        ‖embedBeta (BHat ω) - bDag‖ ≤
          (6 * xi * B * C * Real.sqrt (SCard : ℝ) / kappaMult) *
            (Real.sqrt ((m : ℝ) / (n : ℝ)) +
              Real.sqrt ((Real.log (t : ℝ) +
                Real.log ((∑ l ∈ Finset.range (d + 1), Nat.choose q l : ℕ) : ℝ)) / (n : ℝ)))} := by
  intro G m P_V θDag bDag SCard
  have ht_pos : 0 < t := lt_of_lt_of_le (by decide : 0 < 2) ht
  have hmain := thm_main_1_multinomial hU hn ht_pos hp hC hR hkappa hB hB' hxi x Y Y_nat
    hY_cast hY_sum BHat θStar p_rsc hx hindep hlaw hrsc_prob hmin hd hlam_le hcompat
  dsimp only at hmain
  refine hmain.trans (measureReal_mono fun ω ⟨h1, h2⟩ ↦ ⟨h1, h2.trans ?_⟩)
  have hG_le : Fintype.card G ≤ t * ∑ l ∈ Finset.range (d + 1), Nat.choose q l :=
    card_assocGroup_le q d t
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (@Fintype.card_pos G _
    (nonempty_assocGroup ht_pos))
  have hsum_pos : 0 < ∑ l ∈ Finset.range (d + 1), Nat.choose q l :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d), by simp⟩
  have hlog_eq : Real.log ((t * ∑ l ∈ Finset.range (d + 1), Nat.choose q l : ℕ) : ℝ) =
      Real.log (t : ℝ) + Real.log ((∑ l ∈ Finset.range (d + 1), Nat.choose q l : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ht_pos.ne')
      (Nat.cast_ne_zero.mpr hsum_pos.ne')]
  have hpref_nn : 0 ≤ 6 * xi * B * C * Real.sqrt (SCard : ℝ) / kappaMult := by positivity
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hpref_nn
  rw [← hlog_eq]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (Real.log_le_log hG_pos (Nat.cast_le.mpr hG_le)) (Nat.cast_nonneg n))

end Theorem2AndCorollary1

end Papers.arxiv_2410_04356
