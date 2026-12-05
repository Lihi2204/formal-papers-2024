module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Approximation of Secrecy Capacity",
   arXiv:2403.13345 (v1), https://arxiv.org/abs/2403.13345v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13345.LagrangianDuality

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples to Unguarded Dual Boundedness and KKT Nullspace Claims

Constructive 3-ary wiretap counterexamples demonstrating the exact sharpness boundaries of the
Lagrangian duality and KKT claims in Section IV of `arXiv:2403.13345v1`:

1. `exists_wiretap_posSemidef_kMatrix_not_bddBelow`: on a physically degraded wiretap channel with
   `0 ≤ ν`, `0 ≤ ρ`, `0 < rBound`, `0 < θBound`, `(kMatrix V Λ ν ρ).PosSemidef`, and
   `kMatrix V Λ ν ρ ≠ 0`, the Lagrangian is unbounded below and the dual function is `≤ 0`
   (refuting `0 < G < ∞` whenever `K ⪰ 0` at `manath_LIC.tex:636`).
2. `exists_degraded_wiretap_primal_dual_optimal_kMatrix_mulVec_ne_zero`: strict duality gap on a
   strictly positive physically degraded wiretap instance causes `K L* ≠ 0` at every dual optimum.
3. `exists_zero_gap_zero_weight_kMatrix_mulVec_ne_zero`: even with zero duality gap, `P_U(u) = 0`
   decouples `L*_u` from `K L*_u = 0`.

## Source correspondence

In `manath_LIC.tex` (`arXiv:2403.13345v1`, Section IV):
- Line 636 (`0 < \mathcal{G} < \infty` when `K \succeq 0`):
  `exists_wiretap_posSemidef_kMatrix_not_bddBelow`.
- , Eq. (22)  (line 641):
  `exists_degraded_wiretap_primal_dual_optimal_kMatrix_mulVec_ne_zero`,
  `exists_zero_gap_zero_weight_kMatrix_mulVec_ne_zero`.

## Formalization Notes

All three main theorems in this module provide compiling witnesses to compiled source
discrepancies in
Section IV (line 636 and Theorem 1 Eq. (22)); see `README.md#formalization-notes`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory

namespace Papers.arxiv_2403_13345

section Counterexamples

private abbrev unif3 : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
private def vHalf : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, -1 / 2, 0]
private def vNegHalf : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1 / 2, 1 / 2, 0]
private def vE2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, -2]

private def sProb (c₁ c₂ : ℝ) (x y : Fin 3) : ℝ :=
  if x = 2 ∧ y = 2 then 1 / 3 + 2 * c₂ / 3 else if x = 2 ∨ y = 2 then 1 / 3 - c₂ / 3
  else if x = y then 1 / 3 + c₁ / 2 + c₂ / 6 else 1 / 3 - c₁ / 2 + c₂ / 6

private lemma sProb_nn {c₁ c₂ : ℝ} (h : -2 / 3 ≤ c₁ ∧ c₁ ≤ 2 / 3 ∧ 0 ≤ c₂ ∧ c₂ ≤ 1)
    (x y : Fin 3) : 0 ≤ sProb c₁ c₂ x y := by
  fin_cases x <;> fin_cases y <;> simp only [sProb] <;> split_ifs <;> linarith

private def sChan (c₁ c₂ : ℝ) (h : -2 / 3 ≤ c₁ ∧ c₁ ≤ 2 / 3 ∧ 0 ≤ c₂ ∧ c₂ ≤ 1) :
    DiscreteChannel (Fin 3) (Fin 3) := fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal
  (sProb c₁ c₂ x y)) (by rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ sProb_nn h x y),
    show ∑ y : Fin 3, sProb c₁ c₂ x y = 1 by fin_cases x <;> simp [Fin.sum_univ_three, sProb] <;>
      ring, ENNReal.ofReal_one])

private lemma comp_sChan_toReal {c₁ c₂ d₁ d₂ : ℝ}
    (hc : -2 / 3 ≤ c₁ ∧ c₁ ≤ 2 / 3 ∧ 0 ≤ c₂ ∧ c₂ ≤ 1)
    (hd : -2 / 3 ≤ d₁ ∧ d₁ ≤ 2 / 3 ∧ 0 ≤ d₂ ∧ d₂ ≤ 1) (x z : Fin 3) :
    (channelComp (sChan c₁ c₂ hc) (sChan d₁ d₂ hd) x z).toReal = sProb (c₁ * d₁) (c₂ * d₂) x z := by
  rw [toReal_channelComp_apply, Fin.sum_univ_three]
  have h1 : ∀ y : Fin 3, (sChan c₁ c₂ hc x y).toReal = sProb c₁ c₂ x y := fun y ↦ by
    rw [show sChan c₁ c₂ hc x y = ENNReal.ofReal (sProb c₁ c₂ x y) from rfl,
      ENNReal.toReal_ofReal (sProb_nn hc x y)]
  have h2 : ∀ y : Fin 3, (sChan d₁ d₂ hd y z).toReal = sProb d₁ d₂ y z := fun y ↦ by
    rw [show sChan d₁ d₂ hd y z = ENNReal.ofReal (sProb d₁ d₂ y z) from rfl,
      ENNReal.toReal_ofReal (sProb_nn hd y z)]
  simp_rw [h1, h2]
  fin_cases x <;> fin_cases z <;> simp [sProb] <;> ring

private lemma sChan_out_unif {W : DiscreteChannel (Fin 3) (Fin 3)} {c₁ c₂ : ℝ}
    (hW : ∀ x y, (W x y).toReal = sProb c₁ c₂ x y) : channelOutputPMF unif3 W = unif3 := by
  ext y; have hcol : ∑ x : Fin 3, (W x y).toReal = 1 := by
    simp_rw [hW]; fin_cases y <;> simp [Fin.sum_univ_three, sProb] <;> ring
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ y)).mp ?_
  have hmul : (∑ x : Fin 3, (unif3 x).toReal * (W x y).toReal) =
      (1 / 3 : ℝ) * ∑ x : Fin 3, (W x y).toReal := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [unif3, PMF.uniformFintype_apply]
  rw [toReal_channelOutputPMF_apply, hmul, hcol, mul_one]
  simp [unif3, PMF.uniformFintype_apply]

private lemma quad_sChan {W : DiscreteChannel (Fin 3) (Fin 3)} {c₁ c₂ : ℝ}
    (hW : ∀ x y, (W x y).toReal = sProb c₁ c₂ x y) (v : EuclideanSpace ℝ (Fin 3)) :
    quadFormVal (dtmGramMatrix unif3 W) v = (v 0 + v 1 + v 2) ^ 2 / 3 +
      c₁ ^ 2 * ((v 0 - v 1) ^ 2 / 2) + c₂ ^ 2 * ((v 0 + v 1 - 2 * v 2) ^ 2 / 6) := by
  have hdtm : divergenceTransferMatrix unif3 W = channelMatrix W := by
    ext y x; rw [divergenceTransferMatrix_apply, sChan_out_unif hW, channelMatrix_apply]
    simp [unif3, PMF.uniformFintype_apply]
  rw [quadFormVal_def, dotProduct_dtmGramMatrix_mulVec, hdtm, Fin.sum_univ_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, channelMatrix_apply, hW, sProb]
  norm_num; ring

private lemma inner_sqrt3_eq_zero_iff (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (sqrtPMF unif3) v = 0 ↔ v 0 + v 1 + v 2 = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  have hc : ∀ i : Fin 3, sqrtPMF unif3 i = sqrtPMF unif3 0 := fun _ ↦ by
    simp [unif3, PMF.uniformFintype_apply]
  simp only [RCLike.inner_apply, conj_trivial, hc, ← add_mul, mul_eq_zero]
  exact or_iff_left (isStrictlyPositivePMF_uniformFintype.sqrtPMF_apply_pos (0 : Fin 3)).ne'

private lemma quad_k_sChan {Wm We : DiscreteChannel (Fin 3) (Fin 3)} {c₁ c₂ d₁ ν ρ : ℝ}
    (hWm : ∀ x y, (Wm x y).toReal = sProb c₁ c₂ x y)
    (hWe : ∀ x y, (We x y).toReal = sProb d₁ 0 x y) (v : EuclideanSpace ℝ (Fin 3)) :
    quadFormVal (kMatrix (dtmGramMatrix unif3 Wm) (dtmGramMatrix unif3 We) ν ρ) v =
      (ν + ρ - 1) * ((v 0 + v 1 + v 2) ^ 2 / 3) + (ν * d₁ ^ 2 + ρ - c₁ ^ 2) *
        ((v 0 - v 1) ^ 2 / 2) + (ρ - c₂ ^ 2) * ((v 0 + v 1 - 2 * v 2) ^ 2 / 6) := by
  rw [quadFormVal_kMatrix, quad_sChan hWm, quad_sChan hWe]
  simp only [dotProduct, Fin.sum_univ_three]; ring

private lemma psd_k_sChan {Wm We : DiscreteChannel (Fin 3) (Fin 3)} {c₁ c₂ d₁ ν ρ : ℝ}
    (hWm : ∀ x y, (Wm x y).toReal = sProb c₁ c₂ x y) (hWe : ∀ x y, (We x y).toReal = sProb d₁ 0 x y)
    (h0 : 1 ≤ ν + ρ) (h1 : c₁ ^ 2 ≤ ν * d₁ ^ 2 + ρ) (h2 : c₂ ^ 2 ≤ ρ) :
    (kMatrix (dtmGramMatrix unif3 Wm) (dtmGramMatrix unif3 We) ν ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_kMatrix (isSymm_dtmGramMatrix _ _) (isSymm_dtmGramMatrix _ _) _ _) fun v ↦ ?_
  rw [star_trivial, show v ⬝ᵥ _ *ᵥ v = quadFormVal _ (WithLp.toLp 2 v) from by rw [quadFormVal_def],
    quad_k_sChan hWm hWe]
  nlinarith [sq_nonneg (v 0 + v 1 + v 2), sq_nonneg (v 0 - v 1), sq_nonneg (v 0 + v 1 - 2 * v 2)]

private lemma feas_cost_vHalf {U : Type*} [Fintype U] {Wm We : DiscreteChannel (Fin 3) (Fin 3)}
    {c₂ d₁ : ℝ} (hWm : ∀ x y, (Wm x y).toReal = sProb (1 / 2) c₂ x y)
    (hWe : ∀ x y, (We x y).toReal = sProb d₁ 0 x y) (θ : ℝ) (hd : d₁ ^ 2 / 2 ≤ θ) (pU : PMF U)
    (L : U → EuclideanSpace ℝ (Fin 3)) (u₀ u₁ : U) (hu : u₀ ≠ u₁) (hp0 : (pU u₀).toReal = 1 / 2)
    (hp1 : (pU u₁).toReal = 1 / 2) (hp_other : ∀ u, u ≠ u₀ → u ≠ u₁ → (pU u).toReal = 0)
    (hL0 : L u₀ = vHalf) (hL1 : L u₁ = vNegHalf) (hL_sum : ∀ u, L u 0 + L u 1 + L u 2 = 0) :
    IsQCQPFeasible (dtmGramMatrix unif3 We) unif3 (1 / 2) θ pU L ∧
      qcqpCost (dtmGramMatrix unif3 Wm) pU L = -(1 / 8 : ℝ) := by
  classical
  have hs2 : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, (∑ u : U, (pU u).toReal * f (L u)) = (1 / 2) *
      f vHalf + (1 / 2) * f vNegHalf := fun f ↦ by
    have hz : ∀ u ∈ Finset.univ, u ∉ ({u₀, u₁} : Finset U) → (pU u).toReal * f (L u) = 0 :=
      fun u _ hu' ↦ by rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
                       simp [hp_other u hu'.1 hu'.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_pair hu, hp0, hp1, hL0, hL1]
  rw [isQCQPFeasible_def]; refine ⟨⟨?_, ?_, fun u ↦ (inner_sqrt3_eq_zero_iff _).mpr (hL_sum u),
    fun x ↦ ?_⟩, ?_⟩
  · rw [hs2 (fun v ↦ dotProduct v.ofLp v.ofLp)]
    simp [dotProduct, Fin.sum_univ_three, vHalf, vNegHalf]; norm_num
  · rw [hs2 (quadFormVal (dtmGramMatrix unif3 We)), quad_sChan hWe, quad_sChan hWe]
    simp only [vHalf, vNegHalf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · rw [hs2 (fun v ↦ √(unif3 x).toReal * v.ofLp x)]
    fin_cases x <;> simp [vHalf, vNegHalf] <;> ring
  · rw [qcqpCost_def, hs2 (quadFormVal (dtmGramMatrix unif3 Wm)), quad_sChan hWm, quad_sChan hWm]
    simp only [vHalf, vNegHalf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-- Constructive witness to both failures of Section IV line 636 (`0 < \mathcal{G} < \infty` when
`K \succeq 0`): on a strictly positive physically degraded 3-ary wiretap channel with `(ν, ρ) =
(0, 1)`, `K` is nonzero and positive semidefinite, yet `qcqpLagrangian` is unbounded below for
`(ξ, μ) = (fun _ ↦ 1, 0)`, and the dual function is `≤ 0` (strictly `< 0` when `(ξ, μ) = (0, 0)`).
-/
theorem exists_wiretap_posSemidef_kMatrix_not_bddBelow :
    ∃ (pX : PMF (Fin 3)) (pU : PMF (Fin 2)) (Wm Wzy We : DiscreteChannel (Fin 3) (Fin 3))
      (ν ρ : ℝ) (ξ : Fin 2 → ℝ) (μ : EuclideanSpace ℝ (Fin 3)),
      IsStrictlyPositivePMF pX ∧ IsStrictlyPositivePMF pU ∧ We = channelComp Wm Wzy ∧
        0 ≤ ν ∧ 0 ≤ ρ ∧ (kMatrix (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) ν ρ).PosSemidef ∧
        kMatrix (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) ν ρ ≠ 0 ∧
        ¬BddBelow (Set.range fun L ↦ qcqpLagrangian (dtmGramMatrix pX Wm) (dtmGramMatrix pX We)
          pX pU (1 / 2) (1 / 4) L ν ρ ξ μ) ∧
        qcqpDualFunction (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) pX pU (1 / 2) (1 / 4)
          ν ρ 0 0 < 0 := by
  let Wm := sChan (1 / 2) 0 (by norm_num)
  let Wzy := sChan (1 / 2) 0 (by norm_num)
  let We := channelComp Wm Wzy
  let pU := PMF.uniformFintype (Fin 2)
  let V := dtmGramMatrix unif3 Wm
  let Λ := dtmGramMatrix unif3 We
  have hWm_r : ∀ x y, (Wm x y).toReal = sProb (1 / 2) 0 x y := fun x y ↦ by
    rw [show Wm x y = ENNReal.ofReal (sProb (1 / 2) 0 x y) from rfl,
      ENNReal.toReal_ofReal (sProb_nn (by norm_num) x y)]
  have hWe_r : ∀ x z, (We x z).toReal = sProb (1 / 4) 0 x z := fun x z ↦ by
    rw [comp_sChan_toReal _ _ x z]; congr 1 <;> norm_num
  have hKp : (kMatrix V Λ 0 1).PosSemidef :=
    psd_k_sChan hWm_r hWe_r (by norm_num) (by norm_num) (by norm_num)
  have hKne : kMatrix V Λ 0 1 ≠ 0 := fun h0 ↦ by
    have hq := quad_k_sChan hWm_r hWe_r (ν := 0) (ρ := 1) vHalf
    rw [h0, quadFormVal_def, Matrix.zero_mulVec, dotProduct_zero] at hq
    simp only [vHalf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hq
    norm_num at hq
  have hpY : IsStrictlyPositivePMF (channelOutputPMF unif3 Wm) :=
    (sChan_out_unif hWm_r).symm ▸ isStrictlyPositivePMF_uniformFintype
  have hKv : kMatrix V Λ 0 1 *ᵥ (sqrtPMF unif3).ofLp = 0 := by
    rw [kMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, zero_smul, add_zero, one_smul, Matrix.one_mulVec,
      dtmGramMatrix_mulVec_sqrtPMF hpY, neg_add_cancel]
  have hDom := isDualDomain_zero_of_posSemidef V Λ unif3 pU (1 / 2) (1 / 4)
    le_rfl zero_le_one hKp
  refine ⟨unif3, pU, Wm, Wzy, We, 0, 1, fun _ ↦ 1, 0, isStrictlyPositivePMF_uniformFintype,
    isStrictlyPositivePMF_uniformFintype, rfl, le_rfl, zero_le_one, hKp, hKne, ?_, ?_⟩
  · refine not_bddBelow_qcqpLagrangian_of_ker V Λ unif3 pU (1 / 2) (1 / 4) 0 1
      (fun _ ↦ 1) 0 (u₀ := 0) hKv ?_
    simp
  · rw [hDom.2]; norm_num

/-- Constructive 3-ary physically degraded wiretap counterexample showing that the unguarded
nullspace conclusion $K(\nu^\star, \rho^\star) L^\star_u = 0$ fails for every dual optimal
solution when the non-convex QCQP exhibits a strict duality gap, even when $P_X$, $P_U$, $P_Y$,
and $P_Z$ are all strictly positive and $0 < \Theta < R$. -/
theorem exists_degraded_wiretap_primal_dual_optimal_kMatrix_mulVec_ne_zero :
    ∃ (pX : PMF (Fin 3)) (pU : PMF (Fin 2)) (Wm Wzy We : DiscreteChannel (Fin 3) (Fin 3))
      (LStar : Fin 2 → EuclideanSpace ℝ (Fin 3)) (νStar ρStar : ℝ) (ξStar : Fin 2 → ℝ)
      (μStar : EuclideanSpace ℝ (Fin 3)), IsStrictlyPositivePMF pX ∧ IsStrictlyPositivePMF pU ∧
        IsStrictlyPositivePMF (channelOutputPMF pX Wm) ∧
        IsStrictlyPositivePMF (channelOutputPMF pX We) ∧ We = channelComp Wm Wzy ∧
        IsPrimalOptimal (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) pX (1 / 2) (1 / 4) pU LStar ∧
        IsDualOptimal (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) pX pU (1 / 2) (1 / 4)
          νStar ρStar ξStar μStar ∧ (∀ ν ρ ξ μ, IsDualOptimal (dtmGramMatrix pX Wm)
          (dtmGramMatrix pX We) pX pU (1 / 2) (1 / 4) ν ρ ξ μ → ∃ u : Fin 2, kMatrix
          (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) ν ρ *ᵥ (LStar u).ofLp ≠ 0) ∧
        kMatrix (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) νStar ρStar *ᵥ (LStar 0).ofLp ≠ 0 := by
  let Wm := sChan (1 / 2) (9 / 20) (by norm_num); let Wzy := sChan (3 / 5) 0 (by norm_num)
  let We := channelComp Wm Wzy; let pU := PMF.uniformFintype (Fin 2)
  let V := dtmGramMatrix unif3 Wm; let Λ := dtmGramMatrix unif3 We
  let LStar : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun u ↦ if u = 0 then vHalf else vNegHalf
  have hWm_r : ∀ x y, (Wm x y).toReal = sProb (1 / 2) (9 / 20) x y := fun x y ↦ by
    rw [show Wm x y = ENNReal.ofReal (sProb (1 / 2) (9 / 20) x y) from rfl,
      ENNReal.toReal_ofReal (sProb_nn (by norm_num) x y)]
  have hWe_r : ∀ x z, (We x z).toReal = sProb (3 / 10) 0 x z := fun x z ↦ by
    rw [comp_sChan_toReal _ _ x z]; congr 1 <;> norm_num
  obtain ⟨hFeas, hCost⟩ := feas_cost_vHalf hWm_r hWe_r (1 / 4) (by norm_num) pU LStar 0 1
    (by decide) (by simp [pU, PMF.uniformFintype_apply]) (by simp [pU, PMF.uniformFintype_apply])
    (fun u h0 h1 ↦ by fin_cases u <;> contradiction) rfl rfl
    (fun u ↦ by fin_cases u <;> simp [LStar, vHalf, vNegHalf] <;> norm_num)
  have hPrimal : IsPrimalOptimal V Λ unif3 (1 / 2) (1 / 4) pU LStar := by
    rw [isPrimalOptimal_def]
    refine ⟨hFeas, fun L hL ↦ ?_⟩; rw [isQCQPFeasible_def] at hL; rw [hCost, qcqpCost_def]
    have hsum : (∑ u : Fin 2, (pU u).toReal * quadFormVal V (L u)) ≤
        (1 / 4 : ℝ) * ∑ u : Fin 2, (pU u).toReal * dotProduct (L u).ofLp (L u).ofLp := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
      have hVu : quadFormVal V (L u) ≤ (1 / 4 : ℝ) * dotProduct (L u).ofLp (L u).ofLp := by
        rw [quad_sChan hWm_r, (inner_sqrt3_eq_zero_iff _).mp (hL.2.2.1 u)]
        simp only [dotProduct, Fin.sum_univ_three]
        have hid : L u 0 * L u 0 + L u 1 * L u 1 + L u 2 * L u 2 =
            (L u 0 + L u 1 + L u 2) ^ 2 / 3 + (L u 0 - L u 1) ^ 2 / 2 +
              (L u 0 + L u 1 - 2 * L u 2) ^ 2 / 6 := by ring
        nlinarith [sq_nonneg (L u 0 + L u 1 - 2 * L u 2),
          (inner_sqrt3_eq_zero_iff _).mp (hL.2.2.1 u), hid]
      linarith [mul_le_mul_of_nonneg_left hVu (ENNReal.toReal_nonneg (a := pU u))]
    linarith [hL.1]
  have hDom := isDualDomain_zero_of_posSemidef V Λ unif3 pU (1 / 2) (1 / 4)
    (by norm_num : (0 : ℝ) ≤ 319 / 400) (by norm_num : (0 : ℝ) ≤ 81 / 400)
    (psd_k_sChan hWm_r hWe_r (by norm_num) (by norm_num) (by norm_num))
  have hpsd_b : ∀ ν ρ, (kMatrix V Λ ν ρ).PosSemidef → 1 ≤ ν + ρ ∧ 81 / 400 ≤ ρ := fun ν ρ hKp ↦ by
    have he0 : 0 ≤ quadFormVal (kMatrix V Λ ν ρ) (WithLp.toLp 2 ![1, 1, 1]) := by
      simpa [quadFormVal_def] using hKp.dotProduct_mulVec_nonneg ![1, 1, 1]
    have he2 : 0 ≤ quadFormVal (kMatrix V Λ ν ρ) vE2 := by
      simpa [quadFormVal_def] using hKp.dotProduct_mulVec_nonneg vE2.ofLp
    rw [quad_k_sChan hWm_r hWe_r] at he0 he2
    simp only [vE2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he0 he2
    norm_num at he0 he2; exact ⟨by linarith, by linarith⟩
  have hDual : IsDualOptimal V Λ unif3 pU (1 / 2) (1 / 4) (319 / 400) (81 / 400) 0 0 := by
    rw [isDualOptimal_def]
    refine ⟨hDom.1, fun ν ρ ξ μ hD ↦ ?_⟩
    have hD_bdd := ((isDualDomain_def V Λ unif3 pU (1 / 2) (1 / 4) ν ρ ξ μ).mp hD).2.2
    obtain ⟨h1, h2⟩ := hpsd_b ν ρ (posSemidef_kMatrix_of_bddBelow (isSymm_dtmGramMatrix _ _)
      (isSymm_dtmGramMatrix _ _) unif3 pU (1 / 2) (1 / 4) ν ρ ξ μ hD_bdd)
    have hle : qcqpDualFunction V Λ unif3 pU (1 / 2) (1 / 4) ν ρ ξ μ ≤ -ν * (1 / 4) - ρ * (1 / 2) :=
      by rw [qcqpDualFunction_def]
         exact (csInf_le hD_bdd ⟨0, rfl⟩).trans (by dsimp only; rw [qcqpLagrangian_zero])
    rw [hDom.2]; linarith
  have hne : ∀ ν ρ, 1 ≤ ν + ρ → 81 / 400 ≤ ρ → ν * (1 / 4) + ρ * (1 / 2) ≤ 481 / 1600 →
      kMatrix V Λ ν ρ *ᵥ (LStar 0).ofLp ≠ 0 := fun ν ρ h1 h2 h3 hzero ↦ by
    have hq0 : quadFormVal (kMatrix V Λ ν ρ) (LStar 0) = 0 := by
      rw [quadFormVal_def, hzero, dotProduct_zero]
    rw [quad_k_sChan hWm_r hWe_r] at hq0
    simp only [LStar, ↓reduceIte, vHalf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hq0; norm_num at hq0; linarith
  refine ⟨unif3, pU, Wm, Wzy, We, LStar, 319 / 400, 81 / 400, 0, 0,
    isStrictlyPositivePMF_uniformFintype, isStrictlyPositivePMF_uniformFintype,
    (sChan_out_unif hWm_r).symm ▸ isStrictlyPositivePMF_uniformFintype,
    (sChan_out_unif hWe_r).symm ▸ isStrictlyPositivePMF_uniformFintype, rfl, hPrimal, hDual,
    fun ν ρ ξ μ hOpt ↦ ⟨0, ?_⟩, hne _ _ (by norm_num) (by norm_num) (by norm_num)⟩
  have hOpt' := (isDualOptimal_def V Λ unif3 pU (1 / 2) (1 / 4) ν ρ ξ μ).mp hOpt
  have hOpt_bdd := ((isDualDomain_def V Λ unif3 pU (1 / 2) (1 / 4) ν ρ ξ μ).mp hOpt'.1).2.2
  obtain ⟨h1, h2⟩ := hpsd_b ν ρ (posSemidef_kMatrix_of_bddBelow (isSymm_dtmGramMatrix _ _)
    (isSymm_dtmGramMatrix _ _) unif3 pU (1 / 2) (1 / 4) ν ρ ξ μ hOpt_bdd)
  have hge := hOpt'.2 (319 / 400) (81 / 400) 0 0 hDom.1
  rw [hDom.2, qcqpDualFunction_eq_of_isDualOptimal (isSymm_dtmGramMatrix _ _)
    (isSymm_dtmGramMatrix _ _) unif3 pU (1 / 2) (1 / 4) ν ρ ξ μ hOpt] at hge
  exact hne ν ρ h1 h2 (by linarith)

/-- Support-positivity sharpness counterexample: even under zero duality gap, if `pU 2 = 0`,
there exist primal-optimal `LStar` and dual-optimal `(νStar, ρStar, 0, 0)` with zero duality gap
such that `kMatrix V Λ νStar ρStar *ᵥ (LStar 2).ofLp ≠ 0`. -/
theorem exists_zero_gap_zero_weight_kMatrix_mulVec_ne_zero :
    ∃ (pX : PMF (Fin 3)) (pU : PMF (Fin 3)) (Wm We : DiscreteChannel (Fin 3) (Fin 3))
      (LStar : Fin 3 → EuclideanSpace ℝ (Fin 3)) (νStar ρStar : ℝ),
      IsStrictlyPositivePMF pX ∧ pU 2 = 0 ∧
        IsPrimalOptimal (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) pX (1 / 2) (1 / 32) pU LStar ∧
        IsDualOptimal (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) pX pU (1 / 2) (1 / 32)
          νStar ρStar 0 0 ∧ qcqpDualFunction (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) pX pU
          (1 / 2) (1 / 32) νStar ρStar 0 0 = qcqpCost (dtmGramMatrix pX Wm) pU LStar ∧
        kMatrix (dtmGramMatrix pX Wm) (dtmGramMatrix pX We) νStar ρStar *ᵥ (LStar 2).ofLp ≠ 0 := by
  let Wm := sChan (1 / 2) 0 (by norm_num); let We := channelComp Wm Wm
  let pU : PMF (Fin 3) := PMF.ofFintype
    (fun u : Fin 3 ↦ if u = 2 then (0 : ℝ≥0∞) else (2 : ℝ≥0∞)⁻¹) (by
      rw [Fin.sum_univ_three]; simp [ENNReal.inv_two_add_inv_two])
  let V := dtmGramMatrix unif3 Wm; let Λ := dtmGramMatrix unif3 We
  let LStar : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun u ↦
    if u = 0 then vHalf else if u = 1 then vNegHalf else vE2
  have hWm_r : ∀ x y, (Wm x y).toReal = sProb (1 / 2) 0 x y := fun x y ↦ by
    rw [show Wm x y = ENNReal.ofReal (sProb (1 / 2) 0 x y) from rfl,
      ENNReal.toReal_ofReal (sProb_nn (by norm_num) x y)]
  have hWe_r : ∀ x z, (We x z).toReal = sProb (1 / 4) 0 x z := fun x z ↦ by
    rw [comp_sChan_toReal _ _ x z]; congr 1 <;> norm_num
  have hpX : IsStrictlyPositivePMF unif3 := isStrictlyPositivePMF_uniformFintype
  obtain ⟨hFeas, hCost⟩ := feas_cost_vHalf hWm_r hWe_r (1 / 32) (by norm_num) pU LStar 0 1
    (by decide) (by simp [pU]) (by simp [pU]) (fun u h0 h1 ↦ by fin_cases u <;> simp_all [pU])
    rfl rfl (fun u ↦ by fin_cases u <;> simp [LStar, vHalf, vNegHalf, vE2] <;> norm_num)
  have hDom := isDualDomain_zero_of_posSemidef V Λ unif3 pU (1 / 2) (1 / 32)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (psd_k_sChan hWm_r hWe_r (by norm_num) (by norm_num) (by norm_num))
  have hDualVal : qcqpDualFunction V Λ unif3 pU (1 / 2) (1 / 32) 2 (1 / 8) 0 0 = -(1 / 8 : ℝ) := by
    rw [hDom.2]; norm_num
  refine ⟨unif3, pU, Wm, We, LStar, 2, 1 / 8, hpX, by simp [pU],
    (isPrimalOptimal_def V Λ unif3 (1 / 2) (1 / 32) pU LStar).mpr
      ⟨hFeas, fun L hL ↦ hCost ▸ hDualVal ▸ qcqpWeakDuality V Λ hpX pU hL hDom.1⟩,
    (isDualOptimal_def V Λ unif3 pU (1 / 2) (1 / 32) 2 (1 / 8) 0 0).mpr
      ⟨hDom.1, fun ν ρ ξ μ hD ↦ hDualVal ▸ hCost ▸ qcqpWeakDuality V Λ hpX pU hFeas hD⟩,
    hDualVal.trans hCost.symm, fun hzero ↦ ?_⟩
  have hq0 : quadFormVal (kMatrix V Λ 2 (1 / 8)) (LStar 2) = 0 := by
    rw [quadFormVal_def, hzero, dotProduct_zero]
  rw [quad_k_sChan hWm_r hWe_r] at hq0
  simp only [LStar, Fin.reduceEq, ↓reduceIte, vE2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hq0; norm_num at hq0

end Counterexamples
end Papers.arxiv_2403_13345
end
