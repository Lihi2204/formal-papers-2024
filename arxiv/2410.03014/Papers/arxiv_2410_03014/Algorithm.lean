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

Formalization of the active-set coordinate descent algorithm for bounded-variable least squares
(BVLS) and non-negative least squares (NNLS) under standard Lean axioms, establishing:

- **Quadratic objective identities**: directional expansion `leastSquaresLoss_add`, difference
  formula `leastSquaresLoss_sub_eq`, and single-coordinate update `leastSquaresLoss_update`.
- **KKT optimality and violation equivalences**: directional KKT characterization
  `isBVLSSol_iff_kkt`, vanishing KKT violation equivalence `isBVLSSol_iff_violations_eq_zero`,
  strict-bound piecewise KKT form `isBVLSSol_iff_piecewise_kkt`, and NNLS KKT characterization
  `isNNLSSol_iff_kkt`.
- **Exact coordinate update**: feasibility `bvlsCoordUpdate_mem_Icc`, 1D global optimality
  `bvlsCoordUpdate_minimizes`, fixed-point characterization `bvlsCoordUpdate_eq_self_iff`, and
  strict objective decrease `leastSquaresLoss_bvlsCoordUpdate_lt`.
- **Vertex initialization**: box feasibility `bvlsInit_mem_Icc`, vertex membership
  `bvlsInit_isVertex`, and minimum-magnitude property `bvlsInit_min_abs`.
- **Working-set outer loop**: complementary violation existence
  `exists_compl_violation_of_subproblem_optimal`, full working-set optimality
  `isBVLSSol_of_workingSet_eq_univ`, and worst-case chain length bound
  `workingSet_strictly_increasing_chain_bound`.

## Main declarations

- `Papers.arxiv_2410_03014.leastSquaresLoss_add`,
  `Papers.arxiv_2410_03014.leastSquaresLoss_sub_eq`,
  `Papers.arxiv_2410_03014.leastSquaresLoss_update`.
- `Papers.arxiv_2410_03014.isBVLSSol_iff_kkt`,
  `Papers.arxiv_2410_03014.isBVLSSol_iff_violations_eq_zero`,
  `Papers.arxiv_2410_03014.isBVLSSol_iff_piecewise_kkt`,
  `Papers.arxiv_2410_03014.isNNLSSol_iff_kkt`.
- `Papers.arxiv_2410_03014.bvlsCoordUpdate_mem_Icc`,
  `Papers.arxiv_2410_03014.bvlsCoordUpdate_minimizes`,
  `Papers.arxiv_2410_03014.bvlsCoordUpdate_eq_self_iff`,
  `Papers.arxiv_2410_03014.leastSquaresLoss_bvlsCoordUpdate_lt`.
- `Papers.arxiv_2410_03014.bvlsInit_mem_Icc`,
  `Papers.arxiv_2410_03014.bvlsInit_isVertex`,
  `Papers.arxiv_2410_03014.bvlsInit_min_abs`.
- `Papers.arxiv_2410_03014.exists_compl_violation_of_subproblem_optimal`,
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

private lemma grad_dot_sub_nonneg_of_kkt {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β β' : p → ℝ}
    (hkkt : ∀ i : p, (β i < u i → 0 ≤ bvlsGrad X y β i) ∧
      (ℓ i < β i → bvlsGrad X y β i ≤ 0))
    (hβ'ℓ : ℓ ≤ β') (hβ'u : β' ≤ u) :
    0 ≤ bvlsGrad X y β ⬝ᵥ (β' - β) := by
  rw [dotProduct]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Pi.sub_apply]
  rcases le_total (β i) (β' i) with hle | hle
  · rcases hle.eq_or_lt with heq | hlt
    · simp [heq]
    · exact mul_nonneg ((hkkt i).1 (hlt.trans_le (hβ'u i))) (sub_nonneg.mpr hle)
  · rcases hle.eq_or_lt with heq | hlt
    · simp [heq]
    · exact mul_nonneg_of_nonpos_of_nonpos
        ((hkkt i).2 ((hβ'ℓ i).trans_lt hlt)) (sub_nonpos.mpr hle)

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

private lemma kkt_coord_of_update_le {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ} (i : p)
    (hfeas : ℓ i ≤ β i ∧ β i ≤ u i)
    (hopt : ∀ t : ℝ, ℓ i ≤ t → t ≤ u i →
      leastSquaresLoss X y β ≤ leastSquaresLoss X y (Function.update β i t)) :
    (β i < u i → 0 ≤ bvlsGrad X y β i) ∧ (ℓ i < β i → bvlsGrad X y β i ≤ 0) := by
  set c : ℝ := ∑ j : n, X j i ^ 2
  have hc : 0 ≤ c := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  refine ⟨fun hbu ↦ ?_, fun hℓb ↦ ?_⟩
  · by_contra! hneg
    rcases quad_step_neg hc (neg_pos.mpr hneg) (sub_pos.mpr hbu) with ⟨ε, hε, hεm, hstrict⟩
    have hloss := hopt (β i + ε) (by linarith [hfeas.1]) (by linarith)
    rw [leastSquaresLoss_update, add_sub_cancel_left] at hloss
    change leastSquaresLoss X y β ≤
      leastSquaresLoss X y β + bvlsGrad X y β i * ε + (1 / 2 : ℝ) * c * ε ^ 2 at hloss
    linarith
  · by_contra! hpos
    rcases quad_step_neg hc hpos (sub_pos.mpr hℓb) with ⟨ε, hε, hεm, hstrict⟩
    have hloss := hopt (β i - ε) (by linarith) (by linarith [hfeas.2])
    rw [leastSquaresLoss_update, sub_sub_cancel_left] at hloss
    change leastSquaresLoss X y β ≤
      leastSquaresLoss X y β + bvlsGrad X y β i * (-ε) + (1 / 2 : ℝ) * c * (-ε) ^ 2 at hloss
    have hsq : (-ε) ^ 2 = ε ^ 2 := neg_sq ε
    rw [hsq] at hloss
    linarith

/-- First-order KKT optimality conditions for BVLS on a feasible point `β ∈ [ℓ, u]`. -/
theorem isBVLSSol_iff_kkt {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ}
    (hfeas : ℓ ≤ β ∧ β ≤ u) :
    IsBVLSSol X y ℓ u β ↔
      ∀ i : p, (β i < u i → 0 ≤ bvlsGrad X y β i) ∧
        (ℓ i < β i → bvlsGrad X y β i ≤ 0) := by
  classical
  rw [isBVLSSol_iff, and_iff_right hfeas]
  refine ⟨fun hopt i ↦ kkt_coord_of_update_le X y i ⟨hfeas.1 i, hfeas.2 i⟩ ?_,
      fun hkkt β' hβ'ℓ hβ'u ↦ ?_⟩
  · intro t htℓ htu
    refine hopt (Function.update β i t) (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [Function.update_apply]
      split_ifs with hj
      · exact hj ▸ htℓ
      · exact hfeas.1 j
    · rw [Function.update_apply]
      split_ifs with hj
      · exact hj ▸ htu
      · exact hfeas.2 j
  · have hsub := leastSquaresLoss_sub_eq X y β β'
    have hdot := grad_dot_sub_nonneg_of_kkt X y hkkt hβ'ℓ hβ'u
    have hnorm : 0 ≤ (1 / 2 : ℝ) * l2NormSq (X *ᵥ (β' - β)) := by
      rw [l2NormSq_eq_sum]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith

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
  rw [isBVLSSol_iff_kkt X y hfeas]
  refine forall_congr' fun i ↦ ?_
  have hℓi : ℓ i ≤ β i := hfeas.1 i
  have hiu : β i ≤ u i := hfeas.2 i
  have hstrict : ℓ i < u i := hℓu i
  by_cases h1 : β i = ℓ i
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h1 nh]
    exact ⟨fun h ↦ h.1 (h1 ▸ hstrict),
      fun h ↦ ⟨fun _ ↦ h, fun hlt ↦ False.elim (lt_irrefl (ℓ i) (h1 ▸ hlt))⟩⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    have hℓlt : ℓ i < β i := lt_of_le_of_ne hℓi (Ne.symm h1)
    by_cases h2 : β i = u i
    · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h2 nh]
      exact ⟨fun h ↦ h.2 hℓlt,
        fun h ↦ ⟨fun hlt ↦ False.elim (lt_irrefl (u i) (h2 ▸ hlt)), fun _ ↦ h⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      have hult : β i < u i := lt_of_le_of_ne hiu h2
      refine ⟨fun h ↦ le_antisymm (h.2 hℓlt) (h.1 hult), fun h ↦ ?_⟩
      rw [h]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- First-order KKT optimality conditions for NNLS on a non-negative vector `0 ≤ β`. -/
theorem isNNLSSol_iff_kkt {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {β : p → ℝ} (hβ : 0 ≤ β) :
    IsNNLSSol X y β ↔
      ∀ i : p, 0 ≤ bvlsGrad X y β i ∧ (0 < β i → bvlsGrad X y β i = 0) := by
  rw [isNNLSSol_iff, and_iff_right hβ]
  refine ⟨fun hopt i ↦ ?_, fun hkkt β' hβ' ↦ ?_⟩
  · set u : p → ℝ := fun j ↦ β j + 1
    have hfeas : (0 : p → ℝ) ≤ β ∧ β ≤ u := ⟨hβ, fun j ↦ by simp [u]⟩
    have hbvls : IsBVLSSol X y 0 u β :=
      (isBVLSSol_iff (X := X) (y := y) (ℓ := 0) (u := u) (βhat := β)).mpr
        ⟨hfeas, fun β' h0 _ ↦ hopt β' h0⟩
    have hkkt := (isBVLSSol_iff_kkt X y hfeas).mp hbvls i
    have hnonneg : 0 ≤ bvlsGrad X y β i := hkkt.1 (by simp [u])
    exact ⟨hnonneg, fun hpos ↦ le_antisymm (hkkt.2 hpos) hnonneg⟩
  · set u : p → ℝ := fun j ↦ max (β j) (β' j)
    have hfeas : (0 : p → ℝ) ≤ β ∧ β ≤ u := ⟨hβ, fun j ↦ le_max_left _ _⟩
    have hbvls : IsBVLSSol X y 0 u β :=
      (isBVLSSol_iff_kkt X y hfeas).mpr
        (fun i ↦ ⟨fun _ ↦ (hkkt i).1, fun hpos ↦ ((hkkt i).2 hpos).le⟩)
    exact ((isBVLSSol_iff (X := X) (y := y) (ℓ := 0) (u := u) (βhat := β)).mp hbvls).2
      β' hβ' (fun j ↦ le_max_right _ _)

end KKTConditions

/-! ### Exact closed-form 1D coordinate update -/

section CoordinateUpdate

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

private lemma proj_diff_mul_nonneg {a b s₀ t : ℝ} (hab : a ≤ b) (hta : a ≤ t) (htb : t ≤ b) :
    0 ≤ (max a (min b s₀) - s₀) * (t - max a (min b s₀)) := by
  rcases le_total s₀ a with hsa | has
  · have hmax : max a (min b s₀) = a := max_eq_left ((min_le_right _ _).trans hsa)
    rw [hmax]
    exact mul_nonneg (sub_nonneg.mpr hsa) (sub_nonneg.mpr hta)
  · rcases le_total b s₀ with hbs | hsb
    · have hmax : max a (min b s₀) = b := by
        rw [min_eq_left hbs, max_eq_right hab]
      rw [hmax]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hbs) (sub_nonpos.mpr htb)
    · have hmax : max a (min b s₀) = s₀ := by
        rw [min_eq_right hsb, max_eq_right has]
      rw [hmax]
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

/-- Exact 1D global optimality of `bvlsCoordUpdate` over `t ∈ [ℓ k, u k]`. -/
theorem bvlsCoordUpdate_minimizes {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → ℝ} (β : p → ℝ) (k : p)
    (hℓu : ℓ k ≤ u k) {t : ℝ} (htℓ : ℓ k ≤ t) (htu : t ≤ u k) :
    leastSquaresLoss X y (Function.update β k (bvlsCoordUpdate X y ℓ u β k)) ≤
      leastSquaresLoss X y (Function.update β k t) := by
  set d : ℝ := ∑ i : n, X i k ^ 2
  by_cases hd0 : d = 0
  · have hg0 : bvlsGrad X y β k = 0 := grad_eq_zero_of_col_sum_sq_eq_zero X y β k hd0
    simp only [leastSquaresLoss_update]
    change leastSquaresLoss X y β + bvlsGrad X y β k * (bvlsCoordUpdate X y ℓ u β k - β k) +
        (1 / 2 : ℝ) * d * (bvlsCoordUpdate X y ℓ u β k - β k) ^ 2 ≤
      leastSquaresLoss X y β + bvlsGrad X y β k * (t - β k) + (1 / 2 : ℝ) * d * (t - β k) ^ 2
    rw [hd0, hg0]
    simp
  · have hdpos : 0 < d := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hd0)
    have hdiff := loss_update_sub_eq X y β k hd0 (bvlsCoordUpdate X y ℓ u β k) t
    have hupd : bvlsCoordUpdate X y ℓ u β k =
        max (ℓ k) (min (u k) (β k - bvlsGrad X y β k / d)) := by
      rw [bvlsCoordUpdate_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hd0
    have hproj : 0 ≤ d * (bvlsCoordUpdate X y ℓ u β k - (β k - bvlsGrad X y β k / d)) *
        (t - bvlsCoordUpdate X y ℓ u β k) := by
      rw [mul_assoc, hupd]
      exact mul_nonneg hdpos.le (proj_diff_mul_nonneg hℓu htℓ htu)
    have hquad : 0 ≤ (1 / 2 : ℝ) * d * (t - bvlsCoordUpdate X y ℓ u β k) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) hdpos.le) (sq_nonneg _)
    change leastSquaresLoss X y (Function.update β k t) -
        leastSquaresLoss X y (Function.update β k (bvlsCoordUpdate X y ℓ u β k)) =
      (1 / 2 : ℝ) * d * (t - bvlsCoordUpdate X y ℓ u β k) ^ 2 +
        d * (bvlsCoordUpdate X y ℓ u β k - (β k - bvlsGrad X y β k / d)) *
          (t - bvlsCoordUpdate X y ℓ u β k) at hdiff
    linarith

/-- Fixed-point characterization: `bvlsCoordUpdate` leaves `β k` unchanged iff its KKT
violation vanishes. -/
theorem bvlsCoordUpdate_eq_self_iff {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ} (k : p)
    (hfeas : ℓ k ≤ β k ∧ β k ≤ u k) (hd : 0 < ∑ i : n, X i k ^ 2) :
    bvlsCoordUpdate X y ℓ u β k = β k ↔ bvlsViolation X y ℓ u β k = 0 := by
  set d : ℝ := ∑ i : n, X i k ^ 2
  set g : ℝ := bvlsGrad X y β k
  rw [bvlsCoordUpdate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne',
    bvlsViolation_eq_zero_iff]
  change max (ℓ k) (min (u k) (β k - g / d)) = β k ↔ (β k < u k → 0 ≤ g) ∧ (ℓ k < β k → g ≤ 0)
  have hℓ : ℓ k ≤ β k := hfeas.1
  have hu : β k ≤ u k := hfeas.2
  have hdiv_nonneg : ∀ {x : ℝ}, 0 ≤ x / d ↔ 0 ≤ x := fun {x} ↦ by
    have hmul : d * (x / d) = x := mul_div_cancel₀ x hd.ne'
    exact ⟨fun h ↦ by nlinarith, fun h ↦ div_nonneg h hd.le⟩
  have hdiv_nonpos : ∀ {x : ℝ}, x / d ≤ 0 ↔ x ≤ 0 := fun {x} ↦ by
    have hmul : d * (x / d) = x := mul_div_cancel₀ x hd.ne'
    exact ⟨fun h ↦ by nlinarith, fun h ↦ div_nonpos_of_nonpos_of_nonneg h hd.le⟩
  constructor
  · intro hmax
    have hmin_le : min (u k) (β k - g / d) ≤ β k :=
      le_trans (le_max_right (ℓ k) _) hmax.le
    refine ⟨fun hbu ↦ ?_, fun hℓb ↦ ?_⟩
    · rcases le_total (u k) (β k - g / d) with h | h
      · rw [min_eq_left h] at hmin_le
        linarith
      · rw [min_eq_right h] at hmin_le
        exact hdiv_nonneg.mp (by linarith)
    · have hmin_eq : min (u k) (β k - g / d) = β k := by
        rcases le_total (min (u k) (β k - g / d)) (ℓ k) with h | h
        · rw [max_eq_left h] at hmax
          linarith
        · rwa [max_eq_right h] at hmax
      have hle_sub : β k ≤ β k - g / d := hmin_eq.symm.trans_le (min_le_right _ _)
      exact hdiv_nonpos.mp (by linarith)
  · rintro ⟨h1, h2⟩
    have hmin_le : min (u k) (β k - g / d) ≤ β k := by
      by_cases hbu : β k < u k
      · have hg : 0 ≤ g / d := hdiv_nonneg.mpr (h1 hbu)
        exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_left _ _).trans (le_of_not_gt hbu)
    by_cases hℓb : ℓ k < β k
    · have hg : g / d ≤ 0 := hdiv_nonpos.mpr (h2 hℓb)
      have hmin_eq : min (u k) (β k - g / d) = β k :=
        le_antisymm hmin_le (le_min hu (by linarith))
      rw [hmin_eq, max_eq_right hℓ]
    · have hℓeq : ℓ k = β k := le_antisymm hℓ (le_of_not_gt hℓb)
      rw [max_eq_left (hmin_le.trans_eq hℓeq.symm), hℓeq]

/-- Strict objective decrease under `bvlsCoordUpdate` when coordinate `k` violates KKT. -/
theorem leastSquaresLoss_bvlsCoordUpdate_lt {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ} (k : p)
    (hfeas : ℓ k ≤ β k ∧ β k ≤ u k) (hd : 0 < ∑ i : n, X i k ^ 2)
    (hviol : 0 < bvlsViolation X y ℓ u β k) :
    leastSquaresLoss X y (Function.update β k (bvlsCoordUpdate X y ℓ u β k)) <
      leastSquaresLoss X y β := by
  set d : ℝ := ∑ i : n, X i k ^ 2
  have hne : bvlsCoordUpdate X y ℓ u β k ≠ β k := by
    intro heq
    have hv0 := (bvlsCoordUpdate_eq_self_iff X y k hfeas hd).mp heq
    linarith
  have hdiff := loss_update_sub_eq X y β k hd.ne' (bvlsCoordUpdate X y ℓ u β k) (β k)
  rw [Function.update_eq_self] at hdiff
  have hupd : bvlsCoordUpdate X y ℓ u β k =
      max (ℓ k) (min (u k) (β k - bvlsGrad X y β k / d)) := by
    rw [bvlsCoordUpdate_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne'
  have hproj : 0 ≤ d * (bvlsCoordUpdate X y ℓ u β k - (β k - bvlsGrad X y β k / d)) *
      (β k - bvlsCoordUpdate X y ℓ u β k) := by
    rw [mul_assoc, hupd]
    exact mul_nonneg hd.le (proj_diff_mul_nonneg (hfeas.1.trans hfeas.2) hfeas.1 hfeas.2)
  have hquad : 0 < (1 / 2 : ℝ) * d * (β k - bvlsCoordUpdate X y ℓ u β k) ^ 2 :=
    mul_pos (mul_pos (by positivity) hd) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
  change leastSquaresLoss X y β -
      leastSquaresLoss X y (Function.update β k (bvlsCoordUpdate X y ℓ u β k)) =
    (1 / 2 : ℝ) * d * (β k - bvlsCoordUpdate X y ℓ u β k) ^ 2 +
      d * (bvlsCoordUpdate X y ℓ u β k - (β k - bvlsGrad X y β k / d)) *
        (β k - bvlsCoordUpdate X y ℓ u β k) at hdiff
  linarith

end CoordinateUpdate

/-! ### Vertex initialization -/

section Initialization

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

/-- If `β` satisfies KKT optimality on the working set `S` but is not globally optimal for BVLS,
there exists a violating coordinate outside `S`. -/
theorem exists_compl_violation_of_subproblem_optimal {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u β : p → ℝ} (S : Finset p)
    (hfeas : ℓ ≤ β ∧ β ≤ u)
    (hS : ∀ i ∈ S, bvlsViolation X y ℓ u β i = 0)
    (hnot : ¬ IsBVLSSol X y ℓ u β) :
    ∃ i : p, i ∉ S ∧ 0 < bvlsViolation X y ℓ u β i := by
  rw [isBVLSSol_iff_violations_eq_zero X y hfeas, not_forall] at hnot
  rcases hnot with ⟨i, hi⟩
  refine ⟨i, fun hiS ↦ hi (hS i hiS), ?_⟩
  exact lt_of_le_of_ne (bvlsViolation_nonneg X y ℓ u β i) (Ne.symm hi)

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
