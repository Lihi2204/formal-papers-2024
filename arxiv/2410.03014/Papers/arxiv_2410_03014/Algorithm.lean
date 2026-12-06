module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Yang, Trevor Hastie, "A Fast
   Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified
   Sparse Regression Framework", arXiv:2410.03014 (v1), https://arxiv.org/abs/2410.03014.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03014.Defs

/-!
# Coordinate Descent Algorithm for BVLS and NNLS

Formalization of the active-set coordinate descent algorithm for extended-real bounded-variable
least squares (`ℓ, u : p → EReal`, covering finite boxes, mixed half-infinite boxes, and NNLS
`ℓ = 0, u = ⊤`) under standard Lean axioms, establishing:

- **Quadratic objective identities**: directional expansion `leastSquaresLoss_add`, difference
  formula `leastSquaresLoss_sub_eq`, and single-coordinate update `leastSquaresLoss_update`.
- **Extended-real and specialized KKT optimality**: directional KKT characterization
  `isExtBVLSSol_iff_kkt`, vanishing KKT violation equivalence
  `isExtBVLSSol_iff_violations_eq_zero`, strict-bound piecewise KKT form
  `isExtBVLSSol_iff_piecewise_kkt`, together with finite-box (`isBVLSSol_iff_kkt`,
  `isBVLSSol_iff_violations_eq_zero`, `isBVLSSol_iff_piecewise_kkt`) and NNLS
  (`isNNLSSol_iff_kkt`) specializations.
- **Exact coordinate update**: box feasibility `extBvlsCoordUpdate_mem_Icc`, 1D global optimality
  `extBvlsCoordUpdate_minimizes`, fixed-point characterization `extBvlsCoordUpdate_eq_self_iff`,
  strict objective decrease `leastSquaresLoss_extBvlsCoordUpdate_lt`, and finite-box counterparts.
- **Vertex initialization**: box feasibility `extBvlsInit_mem_Icc`, vertex membership
  `extBvlsInit_isVertex`, minimum-magnitude property `extBvlsInit_min_abs`, and finite-box
  counterparts.
- **Working-set outer loop**: complementary violation existence
  `exists_compl_violation_of_ext_subproblem_optimal`, full working-set optimality
  `isExtBVLSSol_of_workingSet_eq_univ`, finite-box counterparts, and worst-case chain length bound
  `workingSet_strictly_increasing_chain_bound`.

## Main declarations

- `Papers.arxiv_2410_03014.leastSquaresLoss_add`,
  `Papers.arxiv_2410_03014.leastSquaresLoss_sub_eq`,
  `Papers.arxiv_2410_03014.leastSquaresLoss_update`.
- `Papers.arxiv_2410_03014.isExtBVLSSol_iff_kkt`,
  `Papers.arxiv_2410_03014.isExtBVLSSol_iff_violations_eq_zero`,
  `Papers.arxiv_2410_03014.isExtBVLSSol_iff_piecewise_kkt`,
  `Papers.arxiv_2410_03014.isBVLSSol_iff_kkt`,
  `Papers.arxiv_2410_03014.isBVLSSol_iff_violations_eq_zero`,
  `Papers.arxiv_2410_03014.isBVLSSol_iff_piecewise_kkt`,
  `Papers.arxiv_2410_03014.isNNLSSol_iff_kkt`.
- `Papers.arxiv_2410_03014.extBvlsCoordUpdate_mem_Icc`,
  `Papers.arxiv_2410_03014.extBvlsCoordUpdate_minimizes`,
  `Papers.arxiv_2410_03014.extBvlsCoordUpdate_eq_self_iff`,
  `Papers.arxiv_2410_03014.leastSquaresLoss_extBvlsCoordUpdate_lt`,
  `Papers.arxiv_2410_03014.bvlsCoordUpdate_mem_Icc`,
  `Papers.arxiv_2410_03014.bvlsCoordUpdate_minimizes`,
  `Papers.arxiv_2410_03014.bvlsCoordUpdate_eq_self_iff`,
  `Papers.arxiv_2410_03014.leastSquaresLoss_bvlsCoordUpdate_lt`.
- `Papers.arxiv_2410_03014.extBvlsInit_mem_Icc`,
  `Papers.arxiv_2410_03014.extBvlsInit_isVertex`,
  `Papers.arxiv_2410_03014.extBvlsInit_min_abs`,
  `Papers.arxiv_2410_03014.bvlsInit_mem_Icc`,
  `Papers.arxiv_2410_03014.bvlsInit_isVertex`,
  `Papers.arxiv_2410_03014.bvlsInit_min_abs`.
- `Papers.arxiv_2410_03014.exists_compl_violation_of_ext_subproblem_optimal`,
  `Papers.arxiv_2410_03014.isExtBVLSSol_of_workingSet_eq_univ`,
  `Papers.arxiv_2410_03014.exists_compl_violation_of_subproblem_optimal`,
  `Papers.arxiv_2410_03014.isBVLSSol_of_workingSet_eq_univ`,
  `Papers.arxiv_2410_03014.workingSet_strictly_increasing_chain_bound`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_03014

/-! ### Quadratic loss and directional gradient identities -/

section QuadraticLoss

private lemma bvlsGrad_dotProduct {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β d : p → ℝ) :
    bvlsGrad X y β ⬝ᵥ d = -∑ i : n, (y i - (X *ᵥ β) i) * (X *ᵥ d) i := by
  rw [bvlsGrad_def, neg_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  simp [dotProduct]

/-- Directional Taylor expansion of the half squared-error objective `leastSquaresLoss X y`. -/
theorem leastSquaresLoss_add {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β d : p → ℝ) :
    leastSquaresLoss X y (β + d) =
      leastSquaresLoss X y β + (bvlsGrad X y β ⬝ᵥ d) + (1 / 2 : ℝ) * l2NormSq (X *ᵥ d) := by
  rw [leastSquaresLoss_apply, leastSquaresLoss_apply, bvlsGrad_dotProduct, l2NormSq_eq_sum]
  have hterm :
      ∀ i : n, (y i - (X *ᵥ (β + d)) i) ^ 2 =
        (y i - (X *ᵥ β) i) ^ 2 - 2 * ((y i - (X *ᵥ β) i) * (X *ᵥ d) i) + (X *ᵥ d) i ^ 2 := by
    intro i
    rw [Matrix.mulVec_add, Pi.add_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Quadratic difference identity for `leastSquaresLoss X y` between two coefficient vectors. -/
theorem leastSquaresLoss_sub_eq {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β β' : p → ℝ) :
    leastSquaresLoss X y β' - leastSquaresLoss X y β =
      (bvlsGrad X y β ⬝ᵥ (β' - β)) + (1 / 2 : ℝ) * l2NormSq (X *ᵥ (β' - β)) := by
  have h := leastSquaresLoss_add X y β (β' - β)
  rw [add_sub_cancel] at h
  linarith

private lemma dotProduct_update_sub {p : Type*} [Fintype p] [DecidableEq p]
    (v β : p → ℝ) (k : p) (t : ℝ) :
    v ⬝ᵥ (Function.update β k t - β) = v k * (t - β k) := by
  rw [dotProduct]
  refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · simp [Function.update_of_ne hj]
  · simp

private lemma mulVec_update_sub {n p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (β : p → ℝ) (k : p) (t : ℝ) (i : n) :
    (X *ᵥ (Function.update β k t - β)) i = X i k * (t - β k) := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · simp [Function.update_of_ne hj]
  · simp

/-- Exact quadratic expansion of `leastSquaresLoss X y` under a single-coordinate update. -/
theorem leastSquaresLoss_update {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) (k : p) (t : ℝ) :
    leastSquaresLoss X y (Function.update β k t) =
      leastSquaresLoss X y β + bvlsGrad X y β k * (t - β k) +
        (1 / 2 : ℝ) * (∑ i : n, X i k ^ 2) * (t - β k) ^ 2 := by
  have h := leastSquaresLoss_sub_eq X y β (Function.update β k t)
  rw [dotProduct_update_sub, l2NormSq_eq_sum] at h
  have hnorm :
      (∑ i : n, (X *ᵥ (Function.update β k t - β)) i ^ 2) =
        (∑ i : n, X i k ^ 2) * (t - β k) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_update_sub]
    ring
  rw [hnorm] at h
  linarith

end QuadraticLoss

/-! ### KKT optimality and violation equivalences -/

section KKTConditions

private lemma grad_dot_sub_nonneg_of_ext_kkt {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} {β β' : p → ℝ}
    (hkkt : ∀ i : p, ((β i : EReal) < u i → 0 ≤ bvlsGrad X y β i) ∧
      (ℓ i < (β i : EReal) → bvlsGrad X y β i ≤ 0))
    (hβ' : ∀ i : p, ℓ i ≤ (β' i : EReal) ∧ (β' i : EReal) ≤ u i) :
    0 ≤ bvlsGrad X y β ⬝ᵥ (β' - β) := by
  rw [dotProduct]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Pi.sub_apply]
  rcases le_total (β i) (β' i) with hle | hle
  · rcases hle.eq_or_lt with heq | hlt
    · simp [heq]
    · have hlt' : (β i : EReal) < (β' i : EReal) := EReal.coe_lt_coe_iff.mpr hlt
      exact mul_nonneg ((hkkt i).1 (hlt'.trans_le (hβ' i).2)) (sub_nonneg.mpr hle)
  · rcases hle.eq_or_lt with heq | hlt
    · simp [heq]
    · have hlt' : (β' i : EReal) < (β i : EReal) := EReal.coe_lt_coe_iff.mpr hlt
      exact mul_nonneg_of_nonpos_of_nonpos
        ((hkkt i).2 ((hβ' i).1.trans_lt hlt')) (sub_nonpos.mpr hle)

private lemma exists_pos_add_le_ereal {a : ℝ} {b : EReal} (hab : (a : EReal) < b) :
    ∃ m : ℝ, 0 < m ∧ ((a + m : ℝ) : EReal) ≤ b := by
  cases b with
  | bot => exact False.elim ((not_lt_of_ge bot_le) hab)
  | top => exact ⟨1, one_pos, le_top⟩
  | coe r =>
    have har : a < r := EReal.coe_lt_coe_iff.mp hab
    refine ⟨r - a, sub_pos.mpr har, ?_⟩
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma exists_pos_ereal_le_sub {a : EReal} {b : ℝ} (hab : a < (b : EReal)) :
    ∃ m : ℝ, 0 < m ∧ a ≤ ((b - m : ℝ) : EReal) := by
  cases a with
  | bot => exact ⟨1, one_pos, bot_le⟩
  | top => exact False.elim ((not_lt_of_ge le_top) hab)
  | coe r =>
    have hrb : r < b := EReal.coe_lt_coe_iff.mp hab
    refine ⟨b - r, sub_pos.mpr hrb, ?_⟩
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma quad_step_neg {c a m : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ m ∧ -a * ε + (1 / 2 : ℝ) * c * ε ^ 2 < 0 := by
  set ε : ℝ := min m (a / (c + 1))
  have hε_pos : 0 < ε := lt_min hm (div_pos ha (by linarith))
  have hu_nonneg : 0 ≤ a / (c + 1) := div_nonneg ha.le (by linarith)
  have hu : (c + 1) * (a / (c + 1)) = a := mul_div_cancel₀ a (by linarith)
  have hcε : c * ε ≤ c * (a / (c + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc
  have hhalf : (1 / 2 : ℝ) * c * ε ≤ a / 2 := by linarith
  have hquad : (1 / 2 : ℝ) * c * ε ^ 2 ≤ (a / 2) * ε := by
    calc (1 / 2 : ℝ) * c * ε ^ 2
        = ((1 / 2 : ℝ) * c * ε) * ε := by ring
      _ ≤ (a / 2) * ε := mul_le_mul_of_nonneg_right hhalf hε_pos.le
  have hpos : 0 < a * ε := mul_pos ha hε_pos
  exact ⟨ε, hε_pos, min_le_left _ _, by linarith⟩

private lemma ext_kkt_coord_of_update_le {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} {β : p → ℝ} (i : p)
    (hfeas : ℓ i ≤ (β i : EReal) ∧ (β i : EReal) ≤ u i)
    (hopt : ∀ t : ℝ, ℓ i ≤ (t : EReal) → (t : EReal) ≤ u i →
      leastSquaresLoss X y β ≤ leastSquaresLoss X y (Function.update β i t)) :
    ((β i : EReal) < u i → 0 ≤ bvlsGrad X y β i) ∧
      (ℓ i < (β i : EReal) → bvlsGrad X y β i ≤ 0) := by
  set c : ℝ := ∑ j : n, X j i ^ 2
  have hc : 0 ≤ c := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  refine ⟨fun hbu ↦ ?_, fun hℓb ↦ ?_⟩
  · by_contra! hneg
    obtain ⟨m, hm, hmu⟩ := exists_pos_add_le_ereal hbu
    rcases quad_step_neg hc (neg_pos.mpr hneg) hm with ⟨ε, hε, hεm, hstrict⟩
    have hℓ_le : ℓ i ≤ ((β i + ε : ℝ) : EReal) :=
      hfeas.1.trans (EReal.coe_le_coe_iff.mpr (by linarith))
    have hu_le : ((β i + ε : ℝ) : EReal) ≤ u i :=
      (EReal.coe_le_coe_iff.mpr (by linarith)).trans hmu
    have hloss := hopt (β i + ε) hℓ_le hu_le
    rw [leastSquaresLoss_update, add_sub_cancel_left] at hloss
    change leastSquaresLoss X y β ≤
      leastSquaresLoss X y β + bvlsGrad X y β i * ε + (1 / 2 : ℝ) * c * ε ^ 2 at hloss
    linarith
  · by_contra! hpos
    obtain ⟨m, hm, hmℓ⟩ := exists_pos_ereal_le_sub hℓb
    rcases quad_step_neg hc hpos hm with ⟨ε, hε, hεm, hstrict⟩
    have hℓ_le : ℓ i ≤ ((β i - ε : ℝ) : EReal) :=
      hmℓ.trans (EReal.coe_le_coe_iff.mpr (by linarith))
    have hu_le : ((β i - ε : ℝ) : EReal) ≤ u i :=
      (EReal.coe_le_coe_iff.mpr (by linarith)).trans hfeas.2
    have hloss := hopt (β i - ε) hℓ_le hu_le
    rw [leastSquaresLoss_update, sub_sub_cancel_left] at hloss
    change leastSquaresLoss X y β ≤
      leastSquaresLoss X y β + bvlsGrad X y β i * (-ε) + (1 / 2 : ℝ) * c * (-ε) ^ 2 at hloss
    have hsq : (-ε) ^ 2 = ε ^ 2 := neg_sq ε
    rw [hsq] at hloss
    linarith

/-- First-order KKT optimality conditions for extended-real BVLS (`ℓ, u : p → EReal`) on a
feasible point `β ∈ [ℓ, u]`. -/
theorem isExtBVLSSol_iff_kkt {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} {β : p → ℝ}
    (hfeas : ∀ i : p, ℓ i ≤ (β i : EReal) ∧ (β i : EReal) ≤ u i) :
    IsExtBVLSSol X y ℓ u β ↔
      ∀ i : p, ((β i : EReal) < u i → 0 ≤ bvlsGrad X y β i) ∧
        (ℓ i < (β i : EReal) → bvlsGrad X y β i ≤ 0) := by
  classical
  rw [isExtBVLSSol_iff, and_iff_right hfeas]
  refine ⟨fun hopt i ↦ ext_kkt_coord_of_update_le X y i (hfeas i) ?_,
      fun hkkt β' hβ' ↦ ?_⟩
  · intro t htℓ htu
    refine hopt (Function.update β i t) fun j ↦ ?_
    rw [Function.update_apply]
    split_ifs with hj
    · exact ⟨hj ▸ htℓ, hj ▸ htu⟩
    · exact hfeas j
  · have hsub := leastSquaresLoss_sub_eq X y β β'
    have hdot := grad_dot_sub_nonneg_of_ext_kkt X y hkkt hβ'
    have hnorm : 0 ≤ (1 / 2 : ℝ) * l2NormSq (X *ᵥ (β' - β)) := by
      rw [l2NormSq_eq_sum]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith

/-- Equivalence between extended-real BVLS optimality and vanishing coordinatewise KKT
violations. -/
theorem isExtBVLSSol_iff_violations_eq_zero {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} {β : p → ℝ}
    (hfeas : ∀ i : p, ℓ i ≤ (β i : EReal) ∧ (β i : EReal) ≤ u i) :
    IsExtBVLSSol X y ℓ u β ↔ ∀ i : p, extBvlsViolation X y ℓ u β i = 0 := by
  rw [isExtBVLSSol_iff_kkt X y hfeas]
  simp_rw [← extBvlsViolation_eq_zero_iff]

/-- Piecewise KKT optimality characterization for extended-real BVLS under strict box bounds
`ℓ < u`. -/
theorem isExtBVLSSol_iff_piecewise_kkt {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} {β : p → ℝ}
    (hℓu : ∀ i : p, ℓ i < u i)
    (hfeas : ∀ i : p, ℓ i ≤ (β i : EReal) ∧ (β i : EReal) ≤ u i) :
    IsExtBVLSSol X y ℓ u β ↔
      ∀ i : p,
        if (β i : EReal) = ℓ i then 0 ≤ bvlsGrad X y β i
        else if (β i : EReal) = u i then bvlsGrad X y β i ≤ 0
        else bvlsGrad X y β i = 0 := by
  rw [isExtBVLSSol_iff_kkt X y hfeas]
  refine forall_congr' fun i ↦ ?_
  have hℓi : ℓ i ≤ (β i : EReal) := (hfeas i).1
  have hiu : (β i : EReal) ≤ u i := (hfeas i).2
  have hstrict : ℓ i < u i := hℓu i
  by_cases h1 : (β i : EReal) = ℓ i
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h1 nh]
    exact ⟨fun h ↦ h.1 (h1 ▸ hstrict),
      fun h ↦ ⟨fun _ ↦ h, fun hlt ↦ False.elim (lt_irrefl (ℓ i) (h1 ▸ hlt))⟩⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    have hℓlt : ℓ i < (β i : EReal) := lt_of_le_of_ne hℓi (Ne.symm h1)
    by_cases h2 : (β i : EReal) = u i
    · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h2 nh]
      exact ⟨fun h ↦ h.2 hℓlt,
        fun h ↦ ⟨fun hlt ↦ False.elim (lt_irrefl (u i) (h2 ▸ hlt)), fun _ ↦ h⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      have hult : (β i : EReal) < u i := lt_of_le_of_ne hiu h2
      refine ⟨fun h ↦ le_antisymm (h.2 hℓlt) (h.1 hult), fun h ↦ ?_⟩
      rw [h]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- First-order KKT optimality conditions for BVLS on a feasible point `β ∈ [ℓ, u]`. -/
theorem isBVLSSol_iff_kkt {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ}
    (hfeas : ℓ ≤ β ∧ β ≤ u) :
    IsBVLSSol X y ℓ u β ↔
      ∀ i : p, (β i < u i → 0 ≤ bvlsGrad X y β i) ∧
        (ℓ i < β i → bvlsGrad X y β i ≤ 0) := by
  have hfeas' : ∀ i : p, (ℓ i : EReal) ≤ (β i : EReal) ∧ (β i : EReal) ≤ (u i : EReal) :=
    fun i ↦ ⟨EReal.coe_le_coe_iff.mpr (hfeas.1 i), EReal.coe_le_coe_iff.mpr (hfeas.2 i)⟩
  rw [← isExtBVLSSol_coe_iff, isExtBVLSSol_iff_kkt X y hfeas']
  simp only [EReal.coe_lt_coe_iff]

/-- Equivalence between BVLS optimality and vanishing coordinatewise KKT violations. -/
theorem isBVLSSol_iff_violations_eq_zero {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ}
    (hfeas : ℓ ≤ β ∧ β ≤ u) :
    IsBVLSSol X y ℓ u β ↔ ∀ i : p, bvlsViolation X y ℓ u β i = 0 := by
  rw [isBVLSSol_iff_kkt X y hfeas]
  simp_rw [← bvlsViolation_eq_zero_iff]

/-- Piecewise KKT optimality characterization for BVLS under strict box bounds `ℓ < u`. -/
theorem isBVLSSol_iff_piecewise_kkt {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ}
    (hℓu : ∀ i : p, ℓ i < u i) (hfeas : ℓ ≤ β ∧ β ≤ u) :
    IsBVLSSol X y ℓ u β ↔
      ∀ i : p,
        if β i = ℓ i then 0 ≤ bvlsGrad X y β i
        else if β i = u i then bvlsGrad X y β i ≤ 0
        else bvlsGrad X y β i = 0 := by
  have hfeas' : ∀ i : p, (ℓ i : EReal) ≤ (β i : EReal) ∧ (β i : EReal) ≤ (u i : EReal) :=
    fun i ↦ ⟨EReal.coe_le_coe_iff.mpr (hfeas.1 i), EReal.coe_le_coe_iff.mpr (hfeas.2 i)⟩
  have hℓu' : ∀ i : p, (ℓ i : EReal) < (u i : EReal) :=
    fun i ↦ EReal.coe_lt_coe_iff.mpr (hℓu i)
  rw [← isExtBVLSSol_coe_iff, isExtBVLSSol_iff_piecewise_kkt X y hℓu' hfeas']
  simp only [EReal.coe_eq_coe_iff]

/-- First-order KKT optimality conditions for NNLS on a non-negative vector `0 ≤ β`, obtained
as the `ℓ = 0, u = ⊤` specialization of `isExtBVLSSol_iff_kkt`. -/
theorem isNNLSSol_iff_kkt {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {β : p → ℝ} (hβ : 0 ≤ β) :
    IsNNLSSol X y β ↔
      ∀ i : p, 0 ≤ bvlsGrad X y β i ∧ (0 < β i → bvlsGrad X y β i = 0) := by
  have hfeas : ∀ i : p, (0 : EReal) ≤ (β i : EReal) ∧ (β i : EReal) ≤ ⊤ :=
    fun i ↦ ⟨EReal.coe_nonneg.mpr (hβ i), le_top⟩
  rw [← isExtBVLSSol_nnls_iff, isExtBVLSSol_iff_kkt X y (ℓ := 0) (u := fun _ ↦ ⊤) hfeas]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.zero_apply, EReal.coe_lt_top, true_implies, EReal.coe_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hpos ↦ le_antisymm (h2 hpos) h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun hpos ↦ (h2 hpos).le⟩⟩

end KKTConditions

/-! ### Exact closed-form 1D coordinate update -/

section CoordinateUpdate

private lemma clampEReal_coe {a b : EReal} (ha : a < ⊤) (hb : ⊥ < b) (s : ℝ) :
    ((max a (min b (s : EReal))).toReal : EReal) = max a (min b (s : EReal)) := by
  refine EReal.coe_toReal ?_ ?_
  · exact (max_lt ha ((min_le_right _ _).trans_lt (EReal.coe_lt_top s))).ne
  · exact ((lt_min hb (EReal.bot_lt_coe s)).trans_le (le_max_right _ _)).ne'

private lemma clampEReal_mem_Icc {a b : EReal} (ha : a < ⊤) (hb : ⊥ < b) (hab : a ≤ b) (s : ℝ) :
    a ≤ ((max a (min b (s : EReal))).toReal : EReal) ∧
      ((max a (min b (s : EReal))).toReal : EReal) ≤ b := by
  rw [clampEReal_coe ha hb s]
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma ext_proj_diff_mul_nonneg {a b : EReal} (ha : a < ⊤) (hb : ⊥ < b) (hab : a ≤ b)
    (s₀ t : ℝ) (hta : a ≤ (t : EReal)) (htb : (t : EReal) ≤ b) :
    0 ≤ ((max a (min b (s₀ : EReal))).toReal - s₀) *
      (t - (max a (min b (s₀ : EReal))).toReal) := by
  set p : ℝ := (max a (min b (s₀ : EReal))).toReal
  have hp_coe : (p : EReal) = max a (min b (s₀ : EReal)) := clampEReal_coe ha hb s₀
  rcases le_total (s₀ : EReal) a with hsa | has
  · have hmax : max a (min b (s₀ : EReal)) = a := max_eq_left ((min_le_right _ _).trans hsa)
    have hpa : (p : EReal) = a := hp_coe.trans hmax
    have hs_le_p : s₀ ≤ p := EReal.coe_le_coe_iff.mp (hsa.trans hpa.symm.le)
    have hp_le_t : p ≤ t := EReal.coe_le_coe_iff.mp (hpa.le.trans hta)
    exact mul_nonneg (sub_nonneg.mpr hs_le_p) (sub_nonneg.mpr hp_le_t)
  · rcases le_total b (s₀ : EReal) with hbs | hsb
    · have hmax : max a (min b (s₀ : EReal)) = b := by
        rw [min_eq_left hbs, max_eq_right hab]
      have hpb : (p : EReal) = b := hp_coe.trans hmax
      have hp_le_s : p ≤ s₀ := EReal.coe_le_coe_iff.mp (hpb.le.trans hbs)
      have ht_le_p : t ≤ p := EReal.coe_le_coe_iff.mp (htb.trans hpb.symm.le)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp_le_s) (sub_nonpos.mpr ht_le_p)
    · have hmax : max a (min b (s₀ : EReal)) = (s₀ : EReal) := by
        rw [min_eq_right hsb, max_eq_right has]
      have hps : p = s₀ := EReal.coe_injective (hp_coe.trans hmax)
      rw [hps]
      simp

private lemma loss_update_sub_eq {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) (k : p)
    (hd : ∑ i : n, X i k ^ 2 ≠ 0) (s t : ℝ) :
    leastSquaresLoss X y (Function.update β k t) -
      leastSquaresLoss X y (Function.update β k s) =
      (1 / 2 : ℝ) * (∑ i : n, X i k ^ 2) * (t - s) ^ 2 +
        (∑ i : n, X i k ^ 2) *
          (s - (β k - bvlsGrad X y β k / ∑ i : n, X i k ^ 2)) * (t - s) := by
  set d : ℝ := ∑ i : n, X i k ^ 2
  set g : ℝ := bvlsGrad X y β k
  set s₀ : ℝ := β k - g / d
  rw [leastSquaresLoss_update X y β k t, leastSquaresLoss_update X y β k s]
  change leastSquaresLoss X y β + g * (t - β k) + (1 / 2 : ℝ) * d * (t - β k) ^ 2 -
      (leastSquaresLoss X y β + g * (s - β k) + (1 / 2 : ℝ) * d * (s - β k) ^ 2) =
    (1 / 2 : ℝ) * d * (t - s) ^ 2 + d * (s - s₀) * (t - s)
  have hg : g = d * (β k - s₀) := by
    have hdiv : d * (g / d) = g := mul_div_cancel₀ g hd
    dsimp only [s₀]
    linarith
  rw [hg]
  ring

private lemma grad_eq_zero_of_col_sum_sq_eq_zero {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) (k : p)
    (hd : ∑ i : n, X i k ^ 2 = 0) :
    bvlsGrad X y β k = 0 := by
  rw [bvlsGrad_apply]
  have hzero : ∀ i ∈ (Finset.univ : Finset n), X i k ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (X i k)).mp hd
  have hcol : ∀ i : n, X i k = 0 := fun i ↦ sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i))
  simp [hcol]

/-- Box feasibility of the exact single-coordinate extended-real BVLS update
`extBvlsCoordUpdate`. -/
theorem extBvlsCoordUpdate_mem_Icc {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} (β : p → ℝ) (k : p)
    (hℓ : ℓ k < ⊤) (hu : ⊥ < u k) (hℓu : ℓ k ≤ u k) :
    ℓ k ≤ (extBvlsCoordUpdate X y ℓ u β k : EReal) ∧
      (extBvlsCoordUpdate X y ℓ u β k : EReal) ≤ u k := by
  rw [extBvlsCoordUpdate_apply]
  exact clampEReal_mem_Icc hℓ hu hℓu _

/-- Exact 1D global optimality of `extBvlsCoordUpdate` over
`{t : ℝ | ℓ k ≤ (t : EReal) ∧ (t : EReal) ≤ u k}`. -/
theorem extBvlsCoordUpdate_minimizes {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} (β : p → ℝ) (k : p)
    (hℓ : ℓ k < ⊤) (hu : ⊥ < u k) (hℓu : ℓ k ≤ u k)
    {t : ℝ} (htℓ : ℓ k ≤ (t : EReal)) (htu : (t : EReal) ≤ u k) :
    leastSquaresLoss X y (Function.update β k (extBvlsCoordUpdate X y ℓ u β k)) ≤
      leastSquaresLoss X y (Function.update β k t) := by
  set d : ℝ := ∑ i : n, X i k ^ 2
  by_cases hd0 : d = 0
  · have hg0 : bvlsGrad X y β k = 0 := grad_eq_zero_of_col_sum_sq_eq_zero X y β k hd0
    simp only [leastSquaresLoss_update]
    change leastSquaresLoss X y β + bvlsGrad X y β k * (extBvlsCoordUpdate X y ℓ u β k - β k) +
        (1 / 2 : ℝ) * d * (extBvlsCoordUpdate X y ℓ u β k - β k) ^ 2 ≤
      leastSquaresLoss X y β + bvlsGrad X y β k * (t - β k) + (1 / 2 : ℝ) * d * (t - β k) ^ 2
    rw [hd0, hg0]
    simp
  · have hdpos : 0 < d := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hd0)
    have hdiff := loss_update_sub_eq X y β k hd0 (extBvlsCoordUpdate X y ℓ u β k) t
    have hupd : extBvlsCoordUpdate X y ℓ u β k =
        (max (ℓ k) (min (u k) ((β k - bvlsGrad X y β k / d : ℝ) : EReal))).toReal := by
      rw [extBvlsCoordUpdate_apply]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0]
    have hproj : 0 ≤ d * (extBvlsCoordUpdate X y ℓ u β k - (β k - bvlsGrad X y β k / d)) *
        (t - extBvlsCoordUpdate X y ℓ u β k) := by
      rw [mul_assoc, hupd]
      exact mul_nonneg hdpos.le (ext_proj_diff_mul_nonneg hℓ hu hℓu _ t htℓ htu)
    have hquad : 0 ≤ (1 / 2 : ℝ) * d * (t - extBvlsCoordUpdate X y ℓ u β k) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) hdpos.le) (sq_nonneg _)
    change leastSquaresLoss X y (Function.update β k t) -
        leastSquaresLoss X y (Function.update β k (extBvlsCoordUpdate X y ℓ u β k)) =
      (1 / 2 : ℝ) * d * (t - extBvlsCoordUpdate X y ℓ u β k) ^ 2 +
        d * (extBvlsCoordUpdate X y ℓ u β k - (β k - bvlsGrad X y β k / d)) *
          (t - extBvlsCoordUpdate X y ℓ u β k) at hdiff
    linarith

/-- Fixed-point characterization: `extBvlsCoordUpdate` leaves `β k` unchanged iff its extended-real
KKT violation vanishes. -/
theorem extBvlsCoordUpdate_eq_self_iff {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} {β : p → ℝ} (k : p)
    (hfeas : ℓ k ≤ (β k : EReal) ∧ (β k : EReal) ≤ u k)
    (hd : 0 < ∑ i : n, X i k ^ 2) :
    extBvlsCoordUpdate X y ℓ u β k = β k ↔ extBvlsViolation X y ℓ u β k = 0 := by
  set d : ℝ := ∑ i : n, X i k ^ 2
  set g : ℝ := bvlsGrad X y β k
  have hℓ : ℓ k ≤ (β k : EReal) := hfeas.1
  have hu : (β k : EReal) ≤ u k := hfeas.2
  have hℓ_top : ℓ k < ⊤ := hℓ.trans_lt (EReal.coe_lt_top (β k))
  have hu_bot : ⊥ < u k := (EReal.bot_lt_coe (β k)).trans_le hu
  rw [extBvlsCoordUpdate_apply, extBvlsViolation_eq_zero_iff]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne']
  have hcoe_eq : ((max (ℓ k) (min (u k) ((β k - g / d : ℝ) : EReal))).toReal = β k) ↔
      max (ℓ k) (min (u k) ((β k - g / d : ℝ) : EReal)) = (β k : EReal) := by
    rw [← EReal.coe_eq_coe_iff, clampEReal_coe hℓ_top hu_bot]
  rw [hcoe_eq]
  have hdiv_nonneg : ∀ {x : ℝ}, 0 ≤ x / d ↔ 0 ≤ x := fun {x} ↦ by
    have hmul : d * (x / d) = x := mul_div_cancel₀ x hd.ne'
    exact ⟨fun h ↦ by nlinarith, fun h ↦ div_nonneg h hd.le⟩
  have hdiv_nonpos : ∀ {x : ℝ}, x / d ≤ 0 ↔ x ≤ 0 := fun {x} ↦ by
    have hmul : d * (x / d) = x := mul_div_cancel₀ x hd.ne'
    exact ⟨fun h ↦ by nlinarith, fun h ↦ div_nonpos_of_nonpos_of_nonneg h hd.le⟩
  constructor
  · intro hmax
    have hmin_le : min (u k) ((β k - g / d : ℝ) : EReal) ≤ (β k : EReal) :=
      le_trans (le_max_right (ℓ k) _) hmax.le
    refine ⟨fun hbu ↦ ?_, fun hℓb ↦ ?_⟩
    · rcases le_total (u k) ((β k - g / d : ℝ) : EReal) with h | h
      · rw [min_eq_left h] at hmin_le
        exact False.elim (lt_irrefl _ (hbu.trans_le hmin_le))
      · rw [min_eq_right h] at hmin_le
        exact hdiv_nonneg.mp (by linarith [EReal.coe_le_coe_iff.mp hmin_le])
    · have hmin_eq : min (u k) ((β k - g / d : ℝ) : EReal) = (β k : EReal) := by
        rcases le_total (min (u k) ((β k - g / d : ℝ) : EReal)) (ℓ k) with h | h
        · rw [max_eq_left h] at hmax
          exact False.elim (lt_irrefl _ (hℓb.trans_le hmax.symm.le))
        · rwa [max_eq_right h] at hmax
      have hle_sub : (β k : EReal) ≤ ((β k - g / d : ℝ) : EReal) :=
        hmin_eq.symm.trans_le (min_le_right _ _)
      exact hdiv_nonpos.mp (by linarith [EReal.coe_le_coe_iff.mp hle_sub])
  · rintro ⟨h1, h2⟩
    have hmin_le : min (u k) ((β k - g / d : ℝ) : EReal) ≤ (β k : EReal) := by
      by_cases hbu : (β k : EReal) < u k
      · have hg : 0 ≤ g / d := hdiv_nonneg.mpr (h1 hbu)
        exact (min_le_right _ _).trans (EReal.coe_le_coe_iff.mpr (by linarith))
      · exact (min_le_left _ _).trans (le_of_not_gt hbu)
    by_cases hℓb : ℓ k < (β k : EReal)
    · have hg : g / d ≤ 0 := hdiv_nonpos.mpr (h2 hℓb)
      have hmin_eq : min (u k) ((β k - g / d : ℝ) : EReal) = (β k : EReal) :=
        le_antisymm hmin_le (le_min hu (EReal.coe_le_coe_iff.mpr (by linarith)))
      rw [hmin_eq, max_eq_right hℓ]
    · have hℓeq : ℓ k = (β k : EReal) := le_antisymm hℓ (le_of_not_gt hℓb)
      rw [max_eq_left (hmin_le.trans_eq hℓeq.symm), hℓeq]

/-- Strict objective decrease under `extBvlsCoordUpdate` when coordinate `k` violates KKT. -/
theorem leastSquaresLoss_extBvlsCoordUpdate_lt {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} {β : p → ℝ} (k : p)
    (hfeas : ℓ k ≤ (β k : EReal) ∧ (β k : EReal) ≤ u k)
    (hd : 0 < ∑ i : n, X i k ^ 2)
    (hviol : 0 < extBvlsViolation X y ℓ u β k) :
    leastSquaresLoss X y (Function.update β k (extBvlsCoordUpdate X y ℓ u β k)) <
      leastSquaresLoss X y β := by
  set d : ℝ := ∑ i : n, X i k ^ 2
  have hℓ_top : ℓ k < ⊤ := hfeas.1.trans_lt (EReal.coe_lt_top (β k))
  have hu_bot : ⊥ < u k := (EReal.bot_lt_coe (β k)).trans_le hfeas.2
  have hne : extBvlsCoordUpdate X y ℓ u β k ≠ β k := by
    intro heq
    have hv0 := (extBvlsCoordUpdate_eq_self_iff X y k hfeas hd).mp heq
    linarith
  have hdiff := loss_update_sub_eq X y β k hd.ne' (extBvlsCoordUpdate X y ℓ u β k) (β k)
  rw [Function.update_eq_self] at hdiff
  have hupd : extBvlsCoordUpdate X y ℓ u β k =
      (max (ℓ k) (min (u k) ((β k - bvlsGrad X y β k / d : ℝ) : EReal))).toReal := by
    rw [extBvlsCoordUpdate_apply]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne']
  have hproj : 0 ≤ d * (extBvlsCoordUpdate X y ℓ u β k - (β k - bvlsGrad X y β k / d)) *
      (β k - extBvlsCoordUpdate X y ℓ u β k) := by
    rw [mul_assoc, hupd]
    exact mul_nonneg hd.le
      (ext_proj_diff_mul_nonneg hℓ_top hu_bot (hfeas.1.trans hfeas.2) _ (β k) hfeas.1 hfeas.2)
  have hquad : 0 < (1 / 2 : ℝ) * d * (β k - extBvlsCoordUpdate X y ℓ u β k) ^ 2 :=
    mul_pos (mul_pos (by positivity) hd) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
  change leastSquaresLoss X y β -
      leastSquaresLoss X y (Function.update β k (extBvlsCoordUpdate X y ℓ u β k)) =
    (1 / 2 : ℝ) * d * (β k - extBvlsCoordUpdate X y ℓ u β k) ^ 2 +
      d * (extBvlsCoordUpdate X y ℓ u β k - (β k - bvlsGrad X y β k / d)) *
        (β k - extBvlsCoordUpdate X y ℓ u β k) at hdiff
  linarith

/-- Box feasibility of the exact single-coordinate BVLS update `bvlsCoordUpdate`. -/
theorem bvlsCoordUpdate_mem_Icc {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → ℝ} (β : p → ℝ) (k : p)
    (hℓu : ℓ k ≤ u k) :
    ℓ k ≤ bvlsCoordUpdate X y ℓ u β k ∧ bvlsCoordUpdate X y ℓ u β k ≤ u k := by
  rw [bvlsCoordUpdate_apply]
  dsimp only
  split_ifs
  · exact ⟨le_rfl, hℓu⟩
  · exact ⟨le_max_left _ _, max_le hℓu (min_le_left _ _)⟩

/-- Exact 1D global optimality of `bvlsCoordUpdate` over `t ∈ [ℓ k, u k]`. -/
theorem bvlsCoordUpdate_minimizes {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → ℝ} (β : p → ℝ) (k : p)
    (hℓu : ℓ k ≤ u k) {t : ℝ} (htℓ : ℓ k ≤ t) (htu : t ≤ u k) :
    leastSquaresLoss X y (Function.update β k (bvlsCoordUpdate X y ℓ u β k)) ≤
      leastSquaresLoss X y (Function.update β k t) := by
  by_cases hd0 : ∑ i : n, X i k ^ 2 = 0
  · have hg0 : bvlsGrad X y β k = 0 := grad_eq_zero_of_col_sum_sq_eq_zero X y β k hd0
    simp only [leastSquaresLoss_update]
    rw [hd0, hg0]
    simp
  · rw [← extBvlsCoordUpdate_coe_of_ne_zero X y ℓ u β k hd0]
    exact extBvlsCoordUpdate_minimizes X y β k (EReal.coe_lt_top _) (EReal.bot_lt_coe _)
      (EReal.coe_le_coe_iff.mpr hℓu) (EReal.coe_le_coe_iff.mpr htℓ)
      (EReal.coe_le_coe_iff.mpr htu)

/-- Fixed-point characterization: `bvlsCoordUpdate` leaves `β k` unchanged iff its KKT
violation vanishes. -/
theorem bvlsCoordUpdate_eq_self_iff {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ} (k : p)
    (hfeas : ℓ k ≤ β k ∧ β k ≤ u k) (hd : 0 < ∑ i : n, X i k ^ 2) :
    bvlsCoordUpdate X y ℓ u β k = β k ↔ bvlsViolation X y ℓ u β k = 0 := by
  have hfeas' : (ℓ k : EReal) ≤ (β k : EReal) ∧ (β k : EReal) ≤ (u k : EReal) :=
    ⟨EReal.coe_le_coe_iff.mpr hfeas.1, EReal.coe_le_coe_iff.mpr hfeas.2⟩
  rw [← extBvlsCoordUpdate_coe_of_ne_zero X y ℓ u β k hd.ne',
    ← extBvlsViolation_coe X y ℓ u β k]
  exact extBvlsCoordUpdate_eq_self_iff X y k hfeas' hd

/-- Strict objective decrease under `bvlsCoordUpdate` when coordinate `k` violates KKT. -/
theorem leastSquaresLoss_bvlsCoordUpdate_lt {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ} (k : p)
    (hfeas : ℓ k ≤ β k ∧ β k ≤ u k) (hd : 0 < ∑ i : n, X i k ^ 2)
    (hviol : 0 < bvlsViolation X y ℓ u β k) :
    leastSquaresLoss X y (Function.update β k (bvlsCoordUpdate X y ℓ u β k)) <
      leastSquaresLoss X y β := by
  have hfeas' : (ℓ k : EReal) ≤ (β k : EReal) ∧ (β k : EReal) ≤ (u k : EReal) :=
    ⟨EReal.coe_le_coe_iff.mpr hfeas.1, EReal.coe_le_coe_iff.mpr hfeas.2⟩
  rw [← extBvlsCoordUpdate_coe_of_ne_zero X y ℓ u β k hd.ne']
  rw [← extBvlsViolation_coe X y ℓ u β k] at hviol
  exact leastSquaresLoss_extBvlsCoordUpdate_lt X y k hfeas' hd hviol

end CoordinateUpdate

/-! ### Vertex initialization -/

section Initialization

/-- Box feasibility of the extended-real minimum-magnitude initialization `extBvlsInit ℓ u`. -/
theorem extBvlsInit_mem_Icc {p : Type*} {ℓ u : p → EReal}
    (hℓ : ∀ i, ℓ i < ⊤) (hu : ∀ i, ⊥ < u i) (hℓu : ℓ ≤ u) :
    ∀ i : p, ℓ i ≤ (extBvlsInit ℓ u i : EReal) ∧ (extBvlsInit ℓ u i : EReal) ≤ u i := by
  intro i
  rw [extBvlsInit_apply]
  split_ifs with hboth hlt
  · exact ⟨hboth.1 ▸ bot_le, hboth.2 ▸ le_top⟩
  · have hℓ_bot : ℓ i ≠ ⊥ := by
      intro hbot
      rw [hbot, erealAbs_bot] at hlt
      exact (not_lt_of_ge le_top) hlt
    have hcoe : ((ℓ i).toReal : EReal) = ℓ i := EReal.coe_toReal (hℓ i).ne hℓ_bot
    rw [hcoe]
    exact ⟨le_rfl, hℓu i⟩
  · have hu_top : u i ≠ ⊤ := by
      intro htop
      by_cases hℓ_bot : ℓ i = ⊥
      · exact hboth ⟨hℓ_bot, htop⟩
      · have hlt' : erealAbs (ℓ i) < erealAbs (u i) := by
          rw [htop, erealAbs_top]
          exact erealAbs_lt_top_iff.mpr ⟨hℓ_bot, (hℓ i).ne⟩
        exact hlt hlt'
    have hcoe : ((u i).toReal : EReal) = u i := EReal.coe_toReal hu_top (hu i).ne'
    rw [hcoe]
    exact ⟨hℓu i, le_rfl⟩

/-- Whenever at least one extended-real bound is finite (`ℓ i ≠ ⊥ ∨ u i ≠ ⊤`) and the interval is
nonempty in `ℝ`, `extBvlsInit ℓ u i` equals the finite boundary `ℓ i` or `u i`. -/
theorem extBvlsInit_isVertex {p : Type*} (ℓ u : p → EReal) (i : p)
    (hℓ : ℓ i < ⊤) (hu : ⊥ < u i) (hbd : ℓ i ≠ ⊥ ∨ u i ≠ ⊤) :
    (extBvlsInit ℓ u i : EReal) = ℓ i ∨ (extBvlsInit ℓ u i : EReal) = u i := by
  rw [extBvlsInit_apply]
  have hnot : ¬ (ℓ i = ⊥ ∧ u i = ⊤) := fun ⟨h1, h2⟩ ↦ hbd.elim (fun h ↦ h h1) (fun h ↦ h h2)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  split_ifs with hlt
  · left
    have hℓ_bot : ℓ i ≠ ⊥ := by
      intro hbot
      rw [hbot, erealAbs_bot] at hlt
      exact (not_lt_of_ge le_top) hlt
    exact EReal.coe_toReal hℓ.ne hℓ_bot
  · right
    have hu_top : u i ≠ ⊤ := by
      intro htop
      have hℓ_bot : ℓ i ≠ ⊥ := hbd.resolve_right (not_not.mpr htop)
      have hlt' : erealAbs (ℓ i) < erealAbs (u i) := by
        rw [htop, erealAbs_top]
        exact erealAbs_lt_top_iff.mpr ⟨hℓ_bot, hℓ.ne⟩
      exact hlt hlt'
    exact EReal.coe_toReal hu_top hu.ne'

/-- Whenever at least one extended-real bound is finite (`ℓ i ≠ ⊥ ∨ u i ≠ ⊤`),
`extBvlsInit ℓ u i` achieves `min (erealAbs (ℓ i)) (erealAbs (u i))`. -/
theorem extBvlsInit_min_abs {p : Type*} (ℓ u : p → EReal) (i : p)
    (hℓ : ℓ i < ⊤) (hu : ⊥ < u i) (hbd : ℓ i ≠ ⊥ ∨ u i ≠ ⊤) :
    erealAbs (extBvlsInit ℓ u i : EReal) = min (erealAbs (ℓ i)) (erealAbs (u i)) := by
  rw [extBvlsInit_apply]
  have hnot : ¬ (ℓ i = ⊥ ∧ u i = ⊤) := fun ⟨h1, h2⟩ ↦ hbd.elim (fun h ↦ h h1) (fun h ↦ h h2)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  split_ifs with hlt
  · have hℓ_bot : ℓ i ≠ ⊥ := by
      intro hbot
      rw [hbot, erealAbs_bot] at hlt
      exact (not_lt_of_ge le_top) hlt
    rw [EReal.coe_toReal hℓ.ne hℓ_bot, (min_eq_left hlt.le)]
  · have hu_top : u i ≠ ⊤ := by
      intro htop
      have hℓ_bot : ℓ i ≠ ⊥ := hbd.resolve_right (not_not.mpr htop)
      have hlt' : erealAbs (ℓ i) < erealAbs (u i) := by
        rw [htop, erealAbs_top]
        exact erealAbs_lt_top_iff.mpr ⟨hℓ_bot, hℓ.ne⟩
      exact hlt hlt'
    rw [EReal.coe_toReal hu_top hu.ne', (min_eq_right (le_of_not_gt hlt))]

/-- Box feasibility of the minimum-magnitude vertex initialization `bvlsInit ℓ u`. -/
theorem bvlsInit_mem_Icc {p : Type*} {ℓ u : p → ℝ} (hℓu : ℓ ≤ u) :
    ℓ ≤ bvlsInit ℓ u ∧ bvlsInit ℓ u ≤ u := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rw [bvlsInit_apply] <;> split_ifs
  · exact le_rfl
  · exact hℓu i
  · exact hℓu i
  · exact le_rfl

/-- Every coordinate of `bvlsInit ℓ u` equals either `ℓ i` or `u i`. -/
theorem bvlsInit_isVertex {p : Type*} (ℓ u : p → ℝ) (i : p) :
    bvlsInit ℓ u i = ℓ i ∨ bvlsInit ℓ u i = u i := by
  rw [bvlsInit_apply]
  split_ifs <;> simp

/-- Every coordinate of `bvlsInit ℓ u` achieves the minimum absolute value `min |ℓ i| |u i|`. -/
theorem bvlsInit_min_abs {p : Type*} (ℓ u : p → ℝ) (i : p) :
    |bvlsInit ℓ u i| = min |ℓ i| |u i| := by
  rw [bvlsInit_apply]
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (le_of_not_gt h)).symm

end Initialization

/-! ### Working-set outer loop and finite termination -/

section WorkingSet

/-- If `β` satisfies extended-real KKT optimality on the working set `S` but is not globally
optimal for extended-real BVLS, there exists a violating coordinate outside `S`. -/
theorem exists_compl_violation_of_ext_subproblem_optimal {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} {β : p → ℝ} (S : Finset p)
    (hfeas : ∀ i : p, ℓ i ≤ (β i : EReal) ∧ (β i : EReal) ≤ u i)
    (hS : ∀ i ∈ S, extBvlsViolation X y ℓ u β i = 0)
    (hnot : ¬ IsExtBVLSSol X y ℓ u β) :
    ∃ i : p, i ∉ S ∧ 0 < extBvlsViolation X y ℓ u β i := by
  rw [isExtBVLSSol_iff_violations_eq_zero X y hfeas, not_forall] at hnot
  rcases hnot with ⟨i, hi⟩
  refine ⟨i, fun hiS ↦ hi (hS i hiS), ?_⟩
  exact lt_of_le_of_ne (extBvlsViolation_nonneg X y ℓ u β i) (Ne.symm hi)

/-- If every coordinate in `Finset.univ` has zero extended-real KKT violation, then `β` is
extended-real BVLS-optimal. -/
theorem isExtBVLSSol_of_workingSet_eq_univ {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal} {β : p → ℝ}
    (hfeas : ∀ i : p, ℓ i ≤ (β i : EReal) ∧ (β i : EReal) ≤ u i)
    (hS : ∀ i ∈ (Finset.univ : Finset p), extBvlsViolation X y ℓ u β i = 0) :
    IsExtBVLSSol X y ℓ u β :=
  (isExtBVLSSol_iff_violations_eq_zero X y hfeas).mpr fun i ↦ hS i (Finset.mem_univ i)

/-- If `β` satisfies KKT optimality on the working set `S` but is not globally optimal for BVLS,
there exists a violating coordinate outside `S`. -/
theorem exists_compl_violation_of_subproblem_optimal {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ} (S : Finset p)
    (hfeas : ℓ ≤ β ∧ β ≤ u)
    (hS : ∀ i ∈ S, bvlsViolation X y ℓ u β i = 0)
    (hnot : ¬ IsBVLSSol X y ℓ u β) :
    ∃ i : p, i ∉ S ∧ 0 < bvlsViolation X y ℓ u β i := by
  have hfeas' : ∀ i : p, (ℓ i : EReal) ≤ (β i : EReal) ∧ (β i : EReal) ≤ (u i : EReal) :=
    fun i ↦ ⟨EReal.coe_le_coe_iff.mpr (hfeas.1 i), EReal.coe_le_coe_iff.mpr (hfeas.2 i)⟩
  simp_rw [← extBvlsViolation_coe X y ℓ u β] at hS ⊢
  rw [← isExtBVLSSol_coe_iff] at hnot
  exact exists_compl_violation_of_ext_subproblem_optimal X y S hfeas' hS hnot

/-- If every coordinate in `Finset.univ` has zero KKT violation, then `β` is BVLS-optimal. -/
theorem isBVLSSol_of_workingSet_eq_univ {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ}
    (hfeas : ℓ ≤ β ∧ β ≤ u)
    (hS : ∀ i ∈ (Finset.univ : Finset p), bvlsViolation X y ℓ u β i = 0) :
    IsBVLSSol X y ℓ u β :=
  (isBVLSSol_iff_violations_eq_zero X y hfeas).mpr fun i ↦ hS i (Finset.mem_univ i)

/-- Any strictly increasing chain of working sets `S 0 ⊂ S 1 ⊂ ... ⊂ S k` in `Finset p` has
length `k ≤ Fintype.card p`. -/
theorem workingSet_strictly_increasing_chain_bound {p : Type*} [Fintype p]
    (S : ℕ → Finset p) (k : ℕ) (hinc : ∀ t < k, S t ⊂ S (t + 1)) :
    k ≤ Fintype.card p := by
  have hk : ∀ m ≤ k, m ≤ (S m).card := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      exact Nat.succ_le_of_lt
        ((ih (Nat.le_of_succ_le hm)).trans_lt (Finset.card_lt_card (hinc m hm)))
  exact (hk k le_rfl).trans (Finset.card_le_univ (S k))

end WorkingSet

end Papers.arxiv_2410_03014
