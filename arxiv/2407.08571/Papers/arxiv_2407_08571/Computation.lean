module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oesterling, Claudio Mayrink Verdun,
   Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina Cardone,
   Flavio P. Calmon, "Multi-Group Proportional Representation in Retrieval", arXiv:2407.08571
   (NeurIPS 2024 camera-ready), https://arxiv.org/abs/2407.08571. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2407_08571.Metric

/-!
# Computing MPR via Correlation, MSE Minimization, and Singular Value Decomposition

Formalizes Sections 3.2–3.3 (`4.statisticaltheory.tex`) and Appendix C (`appendixA.tex`) of Alex
Oesterling, Claudio Mayrink Verdun, Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani
Vithana, Martina Cardone, and Flavio P. Calmon, *Multi-Group Proportional Representation in
Retrieval* (`arXiv:2407.08571`, NeurIPS 2024 camera-ready):

- Item concatenation (`concatItems`) and signed retrieval/curation weight vector (`tildeVec`),
  correlation reformulation (`empiricalMpr_eq_sup_abs_dotProduct`, corresponding to Equation (4)),
  and exact squared-norm identity `sum_sq_tildeVec_eq` (`1/k + 1/m`).
- Repaired binary MSE identity (`sum_sq_sub_eq_of_mem_pm_one`,
  `sInf_mse_eq_add_sub_two_mul_sSup_of_mem_pm_one`, repairing Equation (5)) and absolute-value
  recovery via negated regression target (`sSup_abs_dotProduct_eq_max`).
- Normalized class `normalizedClass`, boundedness (`empiricalMpr_normalizedClass_le_one`,
  `0 ≤ MPR ≤ 1`), and repaired MSE-to-MPR equivalence
  (`mse_minimizer_sum_sq_pos_of_exists_inner_ne_zero`, `mse_minimizer_normalize_mem_argsup`,
  repairing Proposition 3).
- Closed-form linear-class MPR via `Matrix.CompactSVD` and `Matrix.FullSVD`: general rank-`r`
  SVD theorem (`sSup_abs_dotProduct_normalizedLinearClass_eq_rank_svd`,
  `empiricalMpr_normalizedLinearClass_eq_rank_svd`) and full-column-rank specializations
  (`empiricalMpr_normalizedLinearClass_eq_thinSVD`,
  `empiricalMpr_normalizedLinearClass_eq_fullSVD`,
  repairing Proposition 4 / Equation (8)).

## Formalization notes

- Equation (5) (`4.statisticaltheory.tex:53`): writes `+ 2 sup ...` instead of `- 2 sup ...` on
  the right-hand side.
- Proposition 3 (`4.statisticaltheory.tex:60-70`): omits the nonzero-evaluation guard
  `c^*(X) ≠ 0` (equivalently `0 < MPR`), under which normalizing by `‖c^*(X)‖_2` produces
  `0 ∉ C'` when `MPR = 0`.
- Proposition 4 (`4.statisticaltheory.tex:75-82`): states `w ∈ ℝ^k` instead of `w ∈ ℝ^l` and
  assumes only `l < m + n` without `rank(X) = l` (so nullspace left singular vectors among the
  top `l` columns can strictly exceed true MPR).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2407_08571

/-! ### 1. Item Concatenation, Signed Weight Vector, and Correlation Form (Equation (4)) -/

section Correlation

/-- Concatenation `[xR_1, ..., xR_n, xC_1, ..., xC_m]` of retrieval and curated datasets. -/
def concatItems {α : Type*} {n m : ℕ} (xR : Fin n → α) (xC : Fin m → α) : Fin (n + m) → α :=
  Fin.addCases xR xC

lemma concatItems_def {α : Type*} {n m : ℕ} (xR : Fin n → α) (xC : Fin m → α) :
    concatItems xR xC = Fin.addCases xR xC := rfl

@[simp]
theorem concatItems_castAdd {α : Type*} {n m : ℕ} (xR : Fin n → α) (xC : Fin m → α)
    (i : Fin n) : concatItems xR xC (Fin.castAdd m i) = xR i :=
  Fin.addCases_left i

@[simp]
theorem concatItems_natAdd {α : Type*} {n m : ℕ} (xR : Fin n → α) (xC : Fin m → α)
    (j : Fin m) : concatItems xR xC (Fin.natAdd n j) = xC j :=
  Fin.addCases_right j

/-- Signed discrepancy weight vector `tildeVec a k m` with entries `a_i / k` on the first `n`
retrieval indices and `-1 / m` on the last `m` curated indices. -/
def tildeVec {n : ℕ} (a : Fin n → ℝ) (k m : ℕ) : Fin (n + m) → ℝ :=
  Fin.addCases (fun i ↦ a i / (k : ℝ)) (fun _ ↦ -(1 / (m : ℝ)))

lemma tildeVec_def {n : ℕ} (a : Fin n → ℝ) (k m : ℕ) :
    tildeVec a k m = Fin.addCases (fun i ↦ a i / (k : ℝ)) (fun _ ↦ -(1 / (m : ℝ))) := rfl

@[simp]
theorem tildeVec_castAdd {n : ℕ} (a : Fin n → ℝ) (k m : ℕ) (i : Fin n) :
    tildeVec a k m (Fin.castAdd m i) = a i / (k : ℝ) :=
  Fin.addCases_left i

@[simp]
theorem tildeVec_natAdd {n : ℕ} (a : Fin n → ℝ) (k m : ℕ) (j : Fin m) :
    tildeVec a k m (Fin.natAdd n j) = -(1 / (m : ℝ)) :=
  Fin.addCases_right j

/-- Indicator vector `a_i = 1_{i ∈ R}` in `{0, 1}^n` associated with a retrieved index subset
`R : Finset (Fin n)`. -/
def subsetIndicator {n : ℕ} (R : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ R then 1 else 0

lemma subsetIndicator_def {n : ℕ} (R : Finset (Fin n)) :
    subsetIndicator R = fun i ↦ if i ∈ R then 1 else 0 := rfl

@[simp]
theorem subsetIndicator_apply {n : ℕ} (R : Finset (Fin n)) (i : Fin n) :
    subsetIndicator R i = if i ∈ R then 1 else 0 := rfl

/-- Inner product identity: `∑ i, c (concatItems xR xC i) * tildeVec (subsetIndicator R) k m i`
equals `empiricalExpectation (fun i : ↥R ↦ xR i.1) c - empiricalExpectation xC c` when
`R.card = k`. -/
theorem sum_mul_tildeVec_eq_sub {α : Type*} {n m k : ℕ} {R : Finset (Fin n)} (hR : R.card = k)
    (xR : Fin n → α) (xC : Fin m → α) (c : α → ℝ) :
    ∑ i : Fin (n + m), c (concatItems xR xC i) * tildeVec (subsetIndicator R) k m i =
      empiricalExpectation (fun i : ↥R ↦ xR i.1) c - empiricalExpectation xC c := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin n, c (concatItems xR xC (Fin.castAdd m i)) *
      tildeVec (subsetIndicator R) k m (Fin.castAdd m i)) =
      empiricalExpectation (fun i : ↥R ↦ xR i.1) c := by
    simp only [concatItems_castAdd, tildeVec_castAdd, subsetIndicator_apply, ite_div,
      zero_div, mul_ite, mul_zero, mul_one_div, Finset.sum_ite_mem, Finset.univ_inter]
    rw [empiricalExpectation_def, Fintype.card_coe, hR, ← Finset.sum_div, div_eq_inv_mul,
      Finset.univ_eq_attach, Finset.sum_attach R (fun i ↦ c (xR i))]
  have h2 : (∑ j : Fin m, c (concatItems xR xC (Fin.natAdd n j)) *
      tildeVec (subsetIndicator R) k m (Fin.natAdd n j)) = -empiricalExpectation xC c := by
    simp only [concatItems_natAdd, tildeVec_natAdd, mul_neg, Finset.sum_neg_distrib, mul_one_div]
    rw [empiricalExpectation_def, Fintype.card_fin, ← Finset.sum_div, div_eq_inv_mul]
  rw [h1, h2, sub_eq_add_neg]

/-- Correlation reformulation (Equation (4)): `empiricalMpr` equals
`sup_{c ∈ C} |∑ i, c (concatItems xR xC i) * tildeVec (subsetIndicator R) k m i|`. -/
theorem empiricalMpr_eq_sup_abs_dotProduct {α : Type*} {n m k : ℕ} {R : Finset (Fin n)}
    (hR : R.card = k) (C : Set (α → ℝ)) (xR : Fin n → α) (xC : Fin m → α) :
    empiricalMpr C (fun i : ↥R ↦ xR i.1) xC =
      sSup ((fun c ↦ |∑ i : Fin (n + m),
        c (concatItems xR xC i) * tildeVec (subsetIndicator R) k m i|) '' C) := by
  rw [empiricalMpr_def]
  congr 1
  ext y
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  dsimp only
  rw [sum_mul_tildeVec_eq_sub hR xR xC c]

/-- Exact squared norm `‖tildeVec (subsetIndicator R) k m‖_2^2 = 1 / k + 1 / m` when `R.card = k`,
`0 < k`, and `0 < m`. -/
theorem sum_sq_tildeVec_eq {n m k : ℕ} (hk : 0 < k) (hm : 0 < m) {R : Finset (Fin n)}
    (hR : R.card = k) :
    ∑ i : Fin (n + m), tildeVec (subsetIndicator R) k m i ^ 2 =
      (1 : ℝ) / (k : ℝ) + (1 : ℝ) / (m : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin n, tildeVec (subsetIndicator R) k m (Fin.castAdd m i) ^ 2) =
      (1 : ℝ) / (k : ℝ) := by
    simp only [tildeVec_castAdd, subsetIndicator_apply]
    have hterm : ∀ i : Fin n, ((if i ∈ R then (1 : ℝ) else 0) / (k : ℝ)) ^ 2 =
        if i ∈ R then ((k : ℝ) ^ 2)⁻¹ else 0 := fun i ↦ by
      by_cases hi : i ∈ R <;> simp [hi]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hR]
    field_simp
  have h2 : (∑ j : Fin m, tildeVec (subsetIndicator R) k m (Fin.natAdd n j) ^ 2) =
      (1 : ℝ) / (m : ℝ) := by
    simp only [tildeVec_natAdd, neg_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  rw [h1, h2]

/-- Harmonic sum identity: `(1 / k + 1 / m)⁻¹ = (m * k) / (m + k)` for `0 < k`, `0 < m`. -/
theorem inv_one_div_add_one_div {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ((1 : ℝ) / (k : ℝ) + (1 : ℝ) / (m : ℝ))⁻¹ = ((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hkm_ne : (m : ℝ) + (k : ℝ) ≠ 0 := by positivity
  field_simp

end Correlation

/-! ### 2. Binary MSE Identity (Equation (5), repaired) -/

section BinaryMSE

/-- Pointwise quadratic expansion for `{-1, 1}`-valued vectors:
`∑ i, (v i - a i)^2 = N + ∑ i, a i ^ 2 - 2 * ∑ i, v i * a i`. -/
theorem sum_sq_sub_eq_of_mem_pm_one {N : ℕ} {v : Fin N → ℝ} (hv : ∀ i, v i = 1 ∨ v i = -1)
    (a : Fin N → ℝ) :
    ∑ i : Fin N, (v i - a i) ^ 2 =
      (N : ℝ) + (∑ i : Fin N, a i ^ 2) - 2 * ∑ i : Fin N, v i * a i := by
  have hsq : ∀ i : Fin N, v i ^ 2 = 1 := fun i ↦ by
    rcases hv i with h | h <;> simp [h]
  have hterm : ∀ i : Fin N, (v i - a i) ^ 2 = 1 + a i ^ 2 - 2 * (v i * a i) := fun i ↦ by
    have hi := hsq i
    linarith [show (v i - a i) ^ 2 = v i ^ 2 + a i ^ 2 - 2 * (v i * a i) by ring]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]

/-- Repaired Equation (5): for a nonempty class `C` of `{-1, 1}`-valued
functions,
`inf_{c ∈ C} ∑ i, (c (xX i) - a i)^2 = N + ∑ i, a i ^ 2 - 2 * sup_{c ∈ C} ∑ i, c (xX i) * a i`. -/
theorem sInf_mse_eq_add_sub_two_mul_sSup_of_mem_pm_one {α : Type*} {N : ℕ} {C : Set (α → ℝ)}
    (hC : C.Nonempty) (hbin : ∀ c ∈ C, ∀ x, c x = 1 ∨ c x = -1)
    (xX : Fin N → α) (a : Fin N → ℝ) :
    sInf ((fun c ↦ ∑ i : Fin N, (c (xX i) - a i) ^ 2) '' C) =
      (N : ℝ) + (∑ i : Fin N, a i ^ 2) -
        2 * sSup ((fun c ↦ ∑ i : Fin N, c (xX i) * a i) '' C) := by
  let S₀ : ℝ := (N : ℝ) + ∑ i : Fin N, a i ^ 2
  have hbdd_sup : BddAbove ((fun c ↦ ∑ i : Fin N, c (xX i) * a i) '' C) := by
    refine ⟨∑ i : Fin N, |a i|, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases hbin c hc (xX i) with h | h <;> simp [h, le_abs_self, neg_le_abs]
  have hbdd_inf : BddBelow ((fun c ↦ ∑ i : Fin N, (c (xX i) - a i) ^ 2) '' C) :=
    ⟨0, fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le']
    have hinf_le : sInf ((fun c ↦ ∑ i : Fin N, (c (xX i) - a i) ^ 2) '' C) ≤
        S₀ - 2 * (sSup ((fun c ↦ ∑ i : Fin N, c (xX i) * a i) '' C)) ↔
        2 * sSup ((fun c ↦ ∑ i : Fin N, c (xX i) * a i) '' C) ≤
          S₀ - sInf ((fun c ↦ ∑ i : Fin N, (c (xX i) - a i) ^ 2) '' C) := by
      constructor <;> intro h <;> linarith
    have h2 : 2 * sSup ((fun c ↦ ∑ i : Fin N, c (xX i) * a i) '' C) ≤
        S₀ - sInf ((fun c ↦ ∑ i : Fin N, (c (xX i) - a i) ^ 2) '' C) := by
      have hdiv : sSup ((fun c ↦ ∑ i : Fin N, c (xX i) * a i) '' C) ≤
          (S₀ - sInf ((fun c ↦ ∑ i : Fin N, (c (xX i) - a i) ^ 2) '' C)) / 2 := by
        refine csSup_le (hC.image _) ?_
        rintro _ ⟨c, hc, rfl⟩
        have hexp := sum_sq_sub_eq_of_mem_pm_one (fun i ↦ hbin c hc (xX i)) a
        have hle := csInf_le hbdd_inf ⟨c, hc, rfl⟩
        dsimp [S₀] at hexp ⊢
        linarith
      linarith
    linarith
  · refine le_csInf (hC.image _) ?_
    rintro _ ⟨c, hc, rfl⟩
    have hexp := sum_sq_sub_eq_of_mem_pm_one (fun i ↦ hbin c hc (xX i)) a
    have hle := le_csSup hbdd_sup ⟨c, hc, rfl⟩
    linarith

/-- Recovering the absolute value supremum by taking the maximum over `a` and `-a`
(`4.statisticaltheory.tex:55`). -/
theorem sSup_abs_dotProduct_eq_max {α : Type*} {N : ℕ} {C : Set (α → ℝ)} (hC : C.Nonempty)
    (xX : Fin N → α) (a : Fin N → ℝ)
    {M : ℝ} (hbdd : ∀ c ∈ C, |∑ i : Fin N, c (xX i) * a i| ≤ M) :
    sSup ((fun c ↦ |∑ i : Fin N, c (xX i) * a i|) '' C) =
      max (sSup ((fun c ↦ ∑ i : Fin N, c (xX i) * a i) '' C))
        (sSup ((fun c ↦ ∑ i : Fin N, c (xX i) * (-a i)) '' C)) := by
  have hb₁ : BddAbove ((fun c ↦ ∑ i : Fin N, c (xX i) * a i) '' C) :=
    ⟨M, fun _ ⟨c, hc, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans (hbdd c hc)⟩
  have hb₂ : BddAbove ((fun c ↦ ∑ i : Fin N, c (xX i) * (-a i)) '' C) := by
    refine ⟨M, fun _ ⟨c, hc, hEq⟩ ↦ ?_⟩
    rw [← hEq]
    simpa [mul_neg, Finset.sum_neg_distrib] using (neg_le_abs _).trans (hbdd c hc)
  refine le_antisymm (csSup_le (hC.image _) ?_) (max_le ?_ ?_)
  · rintro _ ⟨c, hc, rfl⟩
    dsimp only
    rcases le_total 0 (∑ i : Fin N, c (xX i) * a i) with h | h
    · rw [abs_of_nonneg h]
      exact (le_csSup hb₁ ⟨c, hc, rfl⟩).trans (le_max_left _ _)
    · rw [abs_of_nonpos h]
      have hneg : -(∑ i : Fin N, c (xX i) * a i) = ∑ i : Fin N, c (xX i) * (-a i) := by
        simp [mul_neg, Finset.sum_neg_distrib]
      rw [hneg]
      exact (le_csSup hb₂ ⟨c, hc, rfl⟩).trans (le_max_right _ _)
  · refine csSup_le (hC.image _) ?_
    rintro _ ⟨c, hc, rfl⟩
    exact (le_abs_self _).trans (le_csSup ⟨M, fun _ ⟨c', hc', hEq⟩ ↦ hEq ▸ hbdd c' hc'⟩
      ⟨c, hc, rfl⟩)
  · refine csSup_le (hC.image _) ?_
    rintro _ ⟨c, hc, rfl⟩
    dsimp only
    have hneg : ∑ i : Fin N, c (xX i) * (-a i) = -(∑ i : Fin N, c (xX i) * a i) := by
      simp [mul_neg, Finset.sum_neg_distrib]
    rw [hneg]
    exact (neg_le_abs _).trans (le_csSup ⟨M, fun _ ⟨c', hc', hEq⟩ ↦ hEq ▸ hbdd c' hc'⟩
      ⟨c, hc, rfl⟩)

end BinaryMSE

/-! ### 3. Normalized Class and MSE-to-MPR Equivalence (Proposition 3, repaired) -/

section EquivalenceMSE

/-- Norm-constrained function class `{c ∈ C | ∑ i, c (xX i)^2 = Δ}`. -/
def normalizedClass {α : Type*} {N : ℕ} (C : Set (α → ℝ)) (xX : Fin N → α) (Δ : ℝ) :
    Set (α → ℝ) :=
  {c ∈ C | ∑ i : Fin N, c (xX i) ^ 2 = Δ}

lemma normalizedClass_def {α : Type*} {N : ℕ} (C : Set (α → ℝ)) (xX : Fin N → α) (Δ : ℝ) :
    normalizedClass C xX Δ = {c ∈ C | ∑ i : Fin N, c (xX i) ^ 2 = Δ} := rfl

@[simp]
theorem mem_normalizedClass_iff {α : Type*} {N : ℕ} {C : Set (α → ℝ)} {xX : Fin N → α} {Δ : ℝ}
    {c : α → ℝ} :
    c ∈ normalizedClass C xX Δ ↔ c ∈ C ∧ ∑ i : Fin N, c (xX i) ^ 2 = Δ :=
  Iff.rfl

/-- Proposition 3 (Part 1): for `Δ = (m * k) / (m + k)`, `0 < k`, `0 < m`,
and `R.card = k`, `0 ≤ empiricalMpr C' ... ≤ 1`. -/
theorem empiricalMpr_normalizedClass_le_one {α : Type*} {n m k : ℕ} (hk : 0 < k) (hm : 0 < m)
    {R : Finset (Fin n)} (hR : R.card = k) (C : Set (α → ℝ)) (xR : Fin n → α) (xC : Fin m → α) :
    let C' := normalizedClass C (concatItems xR xC) (((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ)))
    0 ≤ empiricalMpr C' (fun i : ↥R ↦ xR i.1) xC ∧
      empiricalMpr C' (fun i : ↥R ↦ xR i.1) xC ≤ 1 := by
  intro C'
  refine ⟨empiricalMpr_nonneg _ _ _, ?_⟩
  rw [empiricalMpr_eq_sup_abs_dotProduct hR]
  rcases C'.eq_empty_or_nonempty with hEmp | hNe
  · rw [hEmp, Set.image_empty, Real.sSup_empty]
    exact zero_le_one
  refine csSup_le (hNe.image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin (n + m) ↦ c (concatItems xR xC i))
    (tildeVec (subsetIndicator R) k m)
  rw [hc.2, sum_sq_tildeVec_eq hk hm hR] at hcs
  have hprod : (((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ))) *
      ((1 : ℝ) / (k : ℝ) + (1 : ℝ) / (m : ℝ)) = 1 := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hkm_ne : (m : ℝ) + (k : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hprod] at hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by simpa only [one_pow] using hcs) zero_le_one)

private lemma mse_minimizer_inner_eq_sum_sq {α : Type*} {N : ℕ} {C : Set (α → ℝ)}
    (hClosed : ∀ c ∈ C, ∀ lam : ℝ, (fun x ↦ lam * c x) ∈ C)
    {xX : Fin N → α} {a : Fin N → ℝ} {cStar : α → ℝ} (hcStar_mem : cStar ∈ C)
    (hcStar_min : ∀ c ∈ C, ∑ i, (cStar (xX i) - a i) ^ 2 ≤ ∑ i, (c (xX i) - a i) ^ 2) :
    ∑ i, cStar (xX i) ^ 2 = ∑ i, cStar (xX i) * a i := by
  let A : ℝ := ∑ i, cStar (xX i) ^ 2
  let B : ℝ := ∑ i, cStar (xX i) * a i
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * (A - B) := by
    intro t
    have hle := hcStar_min (fun x ↦ (1 + t) * cStar x) (hClosed cStar hcStar_mem (1 + t))
    have hexp : ∑ i, ((1 + t) * cStar (xX i) - a i) ^ 2 - ∑ i, (cStar (xX i) - a i) ^ 2 =
        t ^ 2 * A + 2 * t * (A - B) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i, (((1 + t) * cStar (xX i) - a i) ^ 2 - (cStar (xX i) - a i) ^ 2) =
          t ^ 2 * cStar (xX i) ^ 2 + 2 * t * (cStar (xX i) ^ 2 - cStar (xX i) * a i) :=
        fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      dsimp [A, B]
    linarith
  by_contra hne
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hA_eq : A = 0 := hA0.symm
    have hB0 : B = 0 := by
      have hlin : ∀ t : ℝ, 0 ≤ 2 * t * (0 - B) := fun t ↦ by simpa [hA_eq] using hquad t
      linarith [hlin 1, hlin (-1)]
    exact hne (hA_eq.trans hB0.symm)
  · have hsmall := hquad (-(A - B) / A)
    have hid : (-(A - B) / A) ^ 2 * A + 2 * (-(A - B) / A) * (A - B) = -(A - B) ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hid] at hsmall
    have hneg : (A - B) ^ 2 ≤ 0 := by
      have := mul_nonneg hsmall hApos.le
      rw [div_mul_cancel₀ _ hApos.ne'] at this
      linarith
    exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hneg (sq_nonneg _))))

/-- If `C` is closed under scalar multiplication, `cStar ∈ C` minimizes MSE, and some `c ∈ C`
has nonzero correlation `∑ i, c (xX i) * a i ≠ 0`, then `0 < ∑ i, cStar (xX i) ^ 2`. -/
theorem mse_minimizer_sum_sq_pos_of_exists_inner_ne_zero {α : Type*} {N : ℕ} {C : Set (α → ℝ)}
    (hClosed : ∀ c ∈ C, ∀ lam : ℝ, (fun x ↦ lam * c x) ∈ C)
    {xX : Fin N → α} {a : Fin N → ℝ} {cStar : α → ℝ} (hcStar_mem : cStar ∈ C)
    (hcStar_min : ∀ c ∈ C, ∑ i, (cStar (xX i) - a i) ^ 2 ≤ ∑ i, (c (xX i) - a i) ^ 2)
    (hex : ∃ c ∈ C, ∑ i, c (xX i) * a i ≠ 0) :
    0 < ∑ i, cStar (xX i) ^ 2 := by
  obtain ⟨c, hc_mem, hc_inner⟩ := hex
  have hc_norm_pos : 0 < ∑ i, c (xX i) ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun h0 ↦ ?_)
    have hzero : ∀ i : Fin N, c (xX i) = 0 := fun i ↦ by
      have hi : c (xX i) ^ 2 ≤ ∑ j, c (xX j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ c (xX j) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
      rw [← h0] at hi
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
    exact hc_inner (Finset.sum_eq_zero fun i _ ↦ by simp [hzero i])
  let lam : ℝ := (∑ i, c (xX i) * a i) / (∑ i, c (xX i) ^ 2)
  have hle := hcStar_min (fun x ↦ lam * c x) (hClosed c hc_mem lam)
  have heq_star : ∑ i, (cStar (xX i) - a i) ^ 2 =
      (∑ i, a i ^ 2) - ∑ i, cStar (xX i) ^ 2 := by
    have hin := mse_minimizer_inner_eq_sum_sq hClosed hcStar_mem hcStar_min
    have hterm : ∀ i, (cStar (xX i) - a i) ^ 2 =
        cStar (xX i) ^ 2 - 2 * (cStar (xX i) * a i) + a i ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have heq_lam : ∑ i, (lam * c (xX i) - a i) ^ 2 =
      (∑ i, a i ^ 2) - (∑ i, c (xX i) * a i) ^ 2 / (∑ i, c (xX i) ^ 2) := by
    have hterm : ∀ i, (lam * c (xX i) - a i) ^ 2 =
        lam ^ 2 * c (xX i) ^ 2 - 2 * lam * (c (xX i) * a i) + a i ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [lam]
    field_simp [hc_norm_pos.ne']
    ring
  rw [heq_star, heq_lam] at hle
  have hpos_ratio : 0 < (∑ i, c (xX i) * a i) ^ 2 / (∑ i, c (xX i) ^ 2) :=
    div_pos (sq_pos_of_ne_zero hc_inner) hc_norm_pos
  linarith

/-- Repaired Proposition 3 (Part 2): whenever `C` is closed under scalar
multiplication, `cStar ∈ C` minimizes MSE, and `∑ i, cStar (xX i)^2 ≠ 0` (guaranteed whenever
`MPR(C', R, D_C) > 0`), the normalized function `cHat = (√Δ / ‖cStar(X)‖_2) * cStar` belongs to
`normalizedClass C xX Δ` and maximizes `|∑ i, c (xX i) * a i|` over `normalizedClass C xX Δ`. -/
theorem mse_minimizer_normalize_mem_argsup {α : Type*} {N : ℕ} {C : Set (α → ℝ)}
    (hClosed : ∀ c ∈ C, ∀ lam : ℝ, (fun x ↦ lam * c x) ∈ C)
    {xX : Fin N → α} {a : Fin N → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    {cStar : α → ℝ} (hcStar_mem : cStar ∈ C)
    (hcStar_min : ∀ c ∈ C, ∑ i, (cStar (xX i) - a i) ^ 2 ≤ ∑ i, (c (xX i) - a i) ^ 2)
    (hcStar_nz : ∑ i, cStar (xX i) ^ 2 ≠ 0) :
    let cHat : α → ℝ := fun x ↦ (√Δ / √(∑ i, cStar (xX i) ^ 2)) * cStar x
    cHat ∈ normalizedClass C xX Δ ∧
      ∀ c ∈ normalizedClass C xX Δ, |∑ i, c (xX i) * a i| ≤ |∑ i, cHat (xX i) * a i| := by
  intro cHat
  have hnorm_pos : 0 < ∑ i, cStar (xX i) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcStar_nz.symm
  have hsqrt_pos : 0 < √(∑ i, cStar (xX i) ^ 2) := Real.sqrt_pos.mpr hnorm_pos
  have hcHat_mem : cHat ∈ normalizedClass C xX Δ := by
    refine ⟨hClosed cStar hcStar_mem _, ?_⟩
    have hsq : ∀ i, cHat (xX i) ^ 2 = (Δ / (∑ j, cStar (xX j) ^ 2)) * cStar (xX i) ^ 2 := by
      intro i
      dsimp [cHat]
      rw [mul_pow, div_pow, Real.sq_sqrt hΔ.le, Real.sq_sqrt hnorm_pos.le]
    simp_rw [hsq, ← Finset.mul_sum]
    exact div_mul_cancel₀ Δ hnorm_pos.ne'
  refine ⟨hcHat_mem, fun c hc ↦ ?_⟩
  have hinner := mse_minimizer_inner_eq_sum_sq hClosed hcStar_mem hcStar_min
  have hstar_mse : ∑ i, (cStar (xX i) - a i) ^ 2 =
      (∑ i, a i ^ 2) - ∑ i, cStar (xX i) ^ 2 := by
    have hterm : ∀ i, (cStar (xX i) - a i) ^ 2 =
        cStar (xX i) ^ 2 - 2 * (cStar (xX i) * a i) + a i ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  let lam : ℝ := (∑ i, c (xX i) * a i) / Δ
  have hlam_le := hcStar_min (fun x ↦ lam * c x) (hClosed c hc.1 lam)
  have hlam_mse : ∑ i, (lam * c (xX i) - a i) ^ 2 =
      (∑ i, a i ^ 2) - (∑ i, c (xX i) * a i) ^ 2 / Δ := by
    have hterm : ∀ i, (lam * c (xX i) - a i) ^ 2 =
        lam ^ 2 * c (xX i) ^ 2 - 2 * lam * (c (xX i) * a i) + a i ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc.2]
    dsimp [lam]
    field_simp [hΔ.ne']
    ring
  rw [hstar_mse, hlam_mse] at hlam_le
  have hsq_le : (∑ i, c (xX i) * a i) ^ 2 ≤ Δ * (∑ i, cStar (xX i) ^ 2) := by
    have hdiv : (∑ i, c (xX i) * a i) ^ 2 / Δ ≤ ∑ i, cStar (xX i) ^ 2 := by linarith
    linarith [(div_le_iff₀ hΔ).mp hdiv]
  have hcHat_sq : (∑ i, cHat (xX i) * a i) ^ 2 = Δ * (∑ i, cStar (xX i) ^ 2) := by
    have hmul : ∑ i, cHat (xX i) * a i =
        (√Δ / √(∑ i, cStar (xX i) ^ 2)) * ∑ i, cStar (xX i) * a i := by
      simp_rw [cHat, mul_assoc, ← Finset.mul_sum]
    rw [hmul, mul_pow, div_pow, Real.sq_sqrt hΔ.le, Real.sq_sqrt hnorm_pos.le, ← hinner]
    field_simp [hnorm_pos.ne']
  exact (sq_le_sq.mp (hcHat_sq ▸ hsq_le))

end EquivalenceMSE

/-! ### 4. Closed-Form Linear MPR via Compact & Full SVD (Proposition 4, repaired) -/

section LinearSVD

/-- Class of linear real-valued functions `{x ↦ w ⬝ᵥ x | w : Fin l → ℝ}` on `ℝ^l`. -/
def linearClass (l : ℕ) : Set ((Fin l → ℝ) → ℝ) :=
  Set.range fun w : Fin l → ℝ ↦ fun x : Fin l → ℝ ↦ dotProduct w x

lemma linearClass_def (l : ℕ) :
    linearClass l = Set.range fun w : Fin l → ℝ ↦ fun x : Fin l → ℝ ↦ dotProduct w x := rfl

@[simp]
theorem mem_linearClass_iff {l : ℕ} {c : (Fin l → ℝ) → ℝ} :
    c ∈ linearClass l ↔ ∃ w : Fin l → ℝ, (fun x ↦ dotProduct w x) = c := Iff.rfl

/-- General rank-`r` SVD characterization of the normalized linear supremum:
for ANY matrix `X = dataMatrix` of rank `r = X.rank ≥ 1`, any ordered thin SVD `D`, any target
`z : Fin N → ℝ`, and `0 ≤ Δ`,
`sSup {|dotProduct (X *ᵥ w) z| | dotProduct (X *ᵥ w) (X *ᵥ w) = Δ} =
  √Δ * √(∑ j with j < X.rank, (D.Uᵀ *ᵥ z) j ^ 2)`. -/
theorem sSup_abs_dotProduct_normalizedLinearClass_eq_rank_svd {N l : ℕ}
    (X : Matrix (Fin N) (Fin l) ℝ) {D : Matrix.CompactSVD N l (min N l)}
    (hD : D.IsOrderedThinSVD X) (hr : 0 < X.rank) (z : Fin N → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    sSup ((fun c ↦ |∑ i : Fin N, c (X i) * z i|) ''
        normalizedClass (linearClass l) (fun i ↦ X i) Δ) =
      √Δ * √(∑ j ∈ Finset.univ.filter fun j : Fin (min N l) ↦ j.1 < X.rank,
        (D.Uᵀ *ᵥ z) j ^ 2) := by
  let S_idx : Finset (Fin (min N l)) := Finset.univ.filter fun j ↦ j.1 < X.rank
  let g : Fin (min N l) → ℝ := D.Uᵀ *ᵥ z
  let T : ℝ := ∑ j ∈ S_idx, g j ^ 2
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.2.1
  have hs_zero : ∀ j : Fin (min N l), ¬ j.1 < X.rank → D.s j = 0 := fun j hj ↦ by
    have hle : ¬ 0 < D.s j := fun hpos ↦ hj ((hD.singularValues_pos_iff_lt_rank j).mp hpos)
    exact le_antisymm (not_lt.mp hle) (hD.1.2.2.1 j)
  have hXw_eq : ∀ w : Fin l → ℝ, X *ᵥ w = D.U *ᵥ (fun j ↦ D.s j * (D.Vᵀ *ᵥ w) j) := fun w ↦ by
    conv_lhs => rw [hD.1.2.2.2, Matrix.CompactSVD.eval_def]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    ext j
    exact Matrix.mulVec_diagonal _ _ j
  have hdot_U : ∀ u₁ u₂ : Fin (min N l) → ℝ,
      dotProduct (D.U *ᵥ u₁) (D.U *ᵥ u₂) = dotProduct u₁ u₂ := fun u₁ u₂ ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose D.U u₁, Matrix.vecMul_vecMul, hU,
      Matrix.vecMul_one]
  have hdot_Uz : ∀ u : Fin (min N l) → ℝ,
      dotProduct (D.U *ᵥ u) z = dotProduct u g := fun u ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hr_lt : 0 < min N l := by
    have := X.rank_le_card_height
    have := X.rank_le_card_width
    simp only [Fintype.card_fin] at *
    omega
  have hj0_mem : (⟨0, hr_lt⟩ : Fin (min N l)) ∈ S_idx :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
  have hrealize : ∀ u : Fin (min N l) → ℝ, (∀ j : Fin (min N l), ¬ j.1 < X.rank → u j = 0) →
      ∃ w : Fin l → ℝ, X *ᵥ w = D.U *ᵥ u := by
    intro u hu
    let y : Fin (min N l) → ℝ := fun j ↦
      if hj : j.1 < X.rank then u j / D.s j else 0
    refine ⟨D.V *ᵥ y, ?_⟩
    rw [hXw_eq, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    congr 1
    ext j
    by_cases hj : j.1 < X.rank
    · have hs_pos : 0 < D.s j := (hD.singularValues_pos_iff_lt_rank j).mpr hj
      simp [y, hj, mul_div_cancel₀ _ hs_pos.ne']
    · simp [hs_zero j hj, hu j hj]
  have hmem_of_u : ∀ u : Fin (min N l) → ℝ, (∀ j : Fin (min N l), ¬ j.1 < X.rank → u j = 0) →
      (∑ j ∈ S_idx, u j ^ 2 = Δ) →
      ∃ c ∈ normalizedClass (linearClass l) (fun i ↦ X i) Δ,
        |∑ i : Fin N, c (X i) * z i| = |∑ j ∈ S_idx, u j * g j| := by
    intro u hu hnorm
    obtain ⟨w, hw⟩ := hrealize u hu
    let c : (Fin l → ℝ) → ℝ := fun x ↦ dotProduct w x
    have hc_eval : ∀ i : Fin N, c (X i) = (X *ᵥ w) i := fun i ↦ by
      dsimp [c]
      rw [Matrix.mulVec_apply, dotProduct_comm]
      rfl
    have hnorm_c : ∑ i : Fin N, c (X i) ^ 2 = Δ := by
      have hsq : ∑ i : Fin N, c (X i) ^ 2 = dotProduct (X *ᵥ w) (X *ᵥ w) := by
        simp_rw [hc_eval, dotProduct, sq]
      rw [hsq, hw, hdot_U u u, dotProduct]
      calc ∑ j : Fin (min N l), u j * u j = ∑ j ∈ S_idx, u j ^ 2 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j : Fin (min N l) ↦ j.1 < X.rank)]
            have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (min N l) ↦ ¬ j.1 < X.rank),
                u j * u j = 0 := Finset.sum_eq_zero fun j hj ↦ by
              simp [hu j (Finset.mem_filter.mp hj).2]
            rw [h0, add_zero]
            refine Finset.sum_congr rfl fun j _ ↦ (sq (u j)).symm
        _ = Δ := hnorm
    refine ⟨c, ⟨⟨w, rfl⟩, hnorm_c⟩, ?_⟩
    have hdot_c : ∑ i : Fin N, c (X i) * z i = dotProduct (X *ᵥ w) z := by
      simp_rw [hc_eval, dotProduct]
    rw [hdot_c, hw, hdot_Uz u, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (min N l) ↦ j.1 < X.rank)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (min N l) ↦ ¬ j.1 < X.rank),
        u j * g j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      simp [hu j (Finset.mem_filter.mp hj).2]
    rw [h0, add_zero]
  have hle_bound : ∀ c ∈ normalizedClass (linearClass l) (fun i ↦ X i) Δ,
      |∑ i : Fin N, c (X i) * z i| ≤ √Δ * √T := by
    rintro c ⟨⟨w, rfl⟩, hnorm⟩
    have hc_eval : ∀ i : Fin N, dotProduct w (X i) = (X *ᵥ w) i := fun i ↦ by
      rw [Matrix.mulVec_apply, dotProduct_comm]
      rfl
    let u : Fin (min N l) → ℝ := fun j ↦ D.s j * (D.Vᵀ *ᵥ w) j
    have hu_zero : ∀ j : Fin (min N l), ¬ j.1 < X.rank → u j = 0 := fun j hj ↦ by
      simp [u, hs_zero j hj]
    have hu_norm : ∑ j ∈ S_idx, u j ^ 2 = Δ := by
      have h1 : dotProduct (X *ᵥ w) (X *ᵥ w) = Δ := by
        rw [dotProduct]; simpa only [hc_eval, sq] using hnorm
      rw [hXw_eq w, hdot_U u u, dotProduct] at h1
      rw [← h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (min N l) ↦ j.1 < X.rank)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (min N l) ↦ ¬ j.1 < X.rank),
          u j * u j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp [hu_zero j (Finset.mem_filter.mp hj).2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ sq (u j)
    have hdot_eq : ∑ i : Fin N, dotProduct w (X i) * z i = ∑ j ∈ S_idx, u j * g j := by
      have h1 : ∑ i : Fin N, dotProduct w (X i) * z i = dotProduct (X *ᵥ w) z := by
        simp_rw [hc_eval, dotProduct]
      rw [h1, hXw_eq w, hdot_Uz u, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (min N l) ↦ j.1 < X.rank)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (min N l) ↦ ¬ j.1 < X.rank),
          u j * g j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp [hu_zero j (Finset.mem_filter.mp hj).2]
      rw [h0, add_zero]
    rw [hdot_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_idx u g
    rw [hu_norm] at hcs
    have hsq_eq : (√Δ * √T) ^ 2 = Δ * T := by
      rw [mul_pow, Real.sq_sqrt hΔ, Real.sq_sqrt hT_nn]
    exact abs_le.mpr (abs_le_of_sq_le_sq' (hcs.trans_eq hsq_eq.symm)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  refine le_antisymm ?_ ?_
  · rcases (normalizedClass (linearClass l) (fun i ↦ X i) Δ).eq_empty_or_nonempty with hEmp | hNe
    · rw [hEmp, Set.image_empty, Real.sSup_empty]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · exact csSup_le (hNe.image _) fun _ ⟨c, hc, hEq⟩ ↦ hEq ▸ hle_bound c hc
  · have hbdd : BddAbove ((fun c ↦ |∑ i : Fin N, c (X i) * z i|) ''
        normalizedClass (linearClass l) (fun i ↦ X i) Δ) :=
      ⟨√Δ * √T, fun _ ⟨c, hc, hEq⟩ ↦ hEq ▸ hle_bound c hc⟩
    change √Δ * √T ≤ _
    rcases eq_or_lt_of_le hT_nn with hT0 | hTpos
    · rw [← hT0, Real.sqrt_zero, mul_zero]
      exact Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _
    · let u : Fin (min N l) → ℝ := fun j ↦
        if j.1 < X.rank then (√Δ / √T) * g j else 0
      have hu_zero : ∀ j : Fin (min N l), ¬ j.1 < X.rank → u j = 0 := fun j hj ↦ by
        simp [u, hj]
      have hu_norm : ∑ j ∈ S_idx, u j ^ 2 = Δ := by
        have hterm : ∀ j ∈ S_idx, u j ^ 2 = (Δ / T) * g j ^ 2 := fun j hj ↦ by
          dsimp [u]
          simp only [(Finset.mem_filter.mp hj).2, ite_true, mul_pow, div_pow, Real.sq_sqrt hΔ,
            Real.sq_sqrt hTpos.le]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        exact div_mul_cancel₀ Δ hTpos.ne'
      obtain ⟨c, hc_mem, hc_val⟩ := hmem_of_u u hu_zero hu_norm
      have hc_eq : |∑ i : Fin N, c (X i) * z i| = √Δ * √T := by
        rw [hc_val]
        have hterm : ∀ j ∈ S_idx, u j * g j = (√Δ / √T) * g j ^ 2 := fun j hj ↦ by
          dsimp [u]
          simp only [(Finset.mem_filter.mp hj).2, ite_true]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hpos_val : 0 ≤ (√Δ / √T) * T :=
          mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hTpos.le
        rw [abs_of_nonneg hpos_val]
        calc (√Δ / √T) * T = (√Δ / √T) * (√T * √T) := by rw [Real.mul_self_sqrt hTpos.le]
          _ = (√Δ / √T * √T) * √T := (mul_assoc _ _ _).symm
          _ = √Δ * √T := by rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hTpos).ne']
      exact hc_eq ▸ le_csSup hbdd ⟨c, hc_mem, rfl⟩

/-- General rank-`r` SVD formula for empirical MPR over the normalized linear class. -/
theorem empiricalMpr_normalizedLinearClass_eq_rank_svd {n m k l : ℕ} (hk : 0 < k) (hm : 0 < m)
    {R : Finset (Fin n)} (hR : R.card = k) (xR : Fin n → (Fin l → ℝ)) (xC : Fin m → (Fin l → ℝ))
    {D : Matrix.CompactSVD (n + m) l (min (n + m) l)}
    (hD : D.IsOrderedThinSVD (Matrix.of (concatItems xR xC)))
    (hr : 0 < (Matrix.of (concatItems xR xC)).rank) :
    let X := Matrix.of (concatItems xR xC)
    let C' := normalizedClass (linearClass l) (concatItems xR xC)
      (((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ)))
    empiricalMpr C' (fun i : ↥R ↦ xR i.1) xC =
      √(((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ))) *
        √(∑ j ∈ Finset.univ.filter fun j : Fin (min (n + m) l) ↦ j.1 < X.rank,
          (D.Uᵀ *ᵥ tildeVec (subsetIndicator R) k m) j ^ 2) := by
  intro X C'
  rw [empiricalMpr_eq_sup_abs_dotProduct hR]
  have hΔ : (0 : ℝ) ≤ ((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ)) := by positivity
  have hX : (fun i ↦ X i) = concatItems xR xC := rfl
  simpa only [X, hX] using
    sSup_abs_dotProduct_normalizedLinearClass_eq_rank_svd X hD hr
      (tildeVec (subsetIndicator R) k m) hΔ

/-- Repaired Proposition 4 (ordered thin SVD form):
when `1 ≤ l` and the concatenated item matrix `X` has full column rank `X.rank = l`,
`empiricalMpr C' ... = √(mk/(m+k)) * ‖D.Uᵀ *ᵥ tildeVec‖_2`. -/
theorem empiricalMpr_normalizedLinearClass_eq_thinSVD {n m k l : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hl_pos : 1 ≤ l) {R : Finset (Fin n)} (hR : R.card = k)
    (xR : Fin n → (Fin l → ℝ)) (xC : Fin m → (Fin l → ℝ))
    {D : Matrix.CompactSVD (n + m) l (min (n + m) l)}
    (hD : D.IsOrderedThinSVD (Matrix.of (concatItems xR xC)))
    (hrank : (Matrix.of (concatItems xR xC)).rank = l) :
    let C' := normalizedClass (linearClass l) (concatItems xR xC)
      (((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ)))
    empiricalMpr C' (fun i : ↥R ↦ xR i.1) xC =
      √(((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ))) *
        √(∑ j : Fin (min (n + m) l),
          (D.Uᵀ *ᵥ tildeVec (subsetIndicator R) k m) j ^ 2) := by
  have hr : 0 < (Matrix.of (concatItems xR xC)).rank := by rw [hrank]; exact hl_pos
  have heq := empiricalMpr_normalizedLinearClass_eq_rank_svd hk hm hR xR xC hD hr
  have hfilt : (Finset.univ.filter fun j : Fin (min (n + m) l) ↦
      j.1 < (Matrix.of (concatItems xR xC)).rank) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hrank]
    exact lt_of_lt_of_le j.2 (min_le_right _ _)
  simpa only [hfilt] using heq

/-- Repaired Proposition 4 (full SVD `U_l` form):
for a full SVD `F : FullSVD (n + m) l` of `X` with `1 ≤ l ≤ n + m` and `X.rank = l`, letting
`U_l` denote the first `l` columns of `F.U`,
`empiricalMpr C' ... = √(mk/(m+k)) * √(∑ j : Fin l, (U_lᵀ *ᵥ tildeVec) j ^ 2)`. -/
theorem empiricalMpr_normalizedLinearClass_eq_fullSVD {n m k l : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hl_pos : 1 ≤ l) (hl : l ≤ n + m) {R : Finset (Fin n)} (hR : R.card = k)
    (xR : Fin n → (Fin l → ℝ)) (xC : Fin m → (Fin l → ℝ))
    {F : Matrix.FullSVD (n + m) l}
    (hF : F.IsFullSVD (Matrix.of (concatItems xR xC)))
    (hrank : (Matrix.of (concatItems xR xC)).rank = l) :
    let U_l : Matrix (Fin (n + m)) (Fin l) ℝ := F.U.submatrix id (Fin.castLE hl)
    let C' := normalizedClass (linearClass l) (concatItems xR xC)
      (((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ)))
    empiricalMpr C' (fun i : ↥R ↦ xR i.1) xC =
      √(((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ))) *
        √(∑ j : Fin l, (U_lᵀ *ᵥ tildeVec (subsetIndicator R) k m) j ^ 2) := by
  have hthin := empiricalMpr_normalizedLinearClass_eq_thinSVD hk hm hl_pos hR xR xC
    hF.toOrderedThinSVD hrank
  have hmin : min (n + m) l = l := min_eq_right hl
  have hsum : ∑ j : Fin (min (n + m) l),
      (F.toThin.Uᵀ *ᵥ tildeVec (subsetIndicator R) k m) j ^ 2 =
      ∑ j : Fin l, ((F.U.submatrix id (Fin.castLE hl))ᵀ *ᵥ
        tildeVec (subsetIndicator R) k m) j ^ 2 := by
    refine Fintype.sum_equiv (finCongr hmin) _ _ fun j ↦ ?_
    congr 1
  simpa only [hsum] using hthin

end LinearSVD

end Papers.arxiv_2407_08571
