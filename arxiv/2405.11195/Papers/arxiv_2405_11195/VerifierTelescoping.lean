module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Trustworthy Actionable Perturbations", arXiv:2405.11195 (v1),
   https://arxiv.org/abs/2405.11195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11195.VerifierConcentration
public import PaperLib.Probability.EmpiricalProcess.Generalization

/-!
# Product-Measure Telescoping and Univariate Rademacher Reduction for Verifiers

Product-measure telescoping reduction of the worst-case verifier generalization gap
$\phi(\mathcal{S})$ to four univariate Rademacher complexities (`diffRightClass`,
`diffLeftMeanClass`, `sameRightClass`, `sameLeftMeanClass`), yielding expectation and
high-probability PAC bounds under `stratifiedSampleMeasure` from Appendix A.2 of
`arXiv:2405.11195v1`.

## Main declarations

- `Papers.arxiv_2405_11195.diffRightClass`, `Papers.arxiv_2405_11195.diffLeftMeanClass`,
  `Papers.arxiv_2405_11195.sameRightClass`, `Papers.arxiv_2405_11195.sameLeftMeanClass`:
  univariate right-fiber and left marginal expected loss classes.
- `Papers.arxiv_2405_11195.verifierGenGap_le_sum_empiricalSupDiscrepancy`: deterministic
  product-measure telescoping inequality bounding `verifierGenGap` by univariate empirical sup
  discrepancies plus the `2 * B / m` diagonal $U$-statistic correction.
- `Papers.arxiv_2405_11195.integral_verifierGenGap_le`: expectation bound on `verifierGenGap`
  in terms of univariate absolute population Rademacher complexities.
- `Papers.arxiv_2405_11195.measureReal_verifierGenGap_le_rad_add_ge`: high-probability
  univariate Rademacher + McDiarmid generalization bound for `verifierGenGap`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11195v1`), Appendix
`\label{APP_PAC}` (lines 1056–1087), Equations (38)–(43) and the repaired Rademacher reduction
supporting Theorem `\label{theorem_PAC}`.

## Formalization Notes

See `README.md#formalization-notes`: replaces the erroneous `(n/k)^2 - n` normalization and
unjustified `Θ(k/n)` confidence term with product-measure telescoping + `k * m`-coordinate
McDiarmid concentration (`4 * B * √(2 * log(1 / δ) / (k * m))`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_11195

/-! ### 1. Univariate Fiber and Marginal Expected Loss Classes -/

section UnivariateRademacherReduction

/-- Univariate class of right-fiber different-class loss maps `y ↦ ell false (V x y)`. -/
def diffRightClass {𝒳 : Type*} (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) :
    Set (𝒳 → ℝ) :=
  {g : 𝒳 → ℝ | ∃ V ∈ 𝒱, ∃ x : 𝒳, g = fun y ↦ ell false (V x y)}

/-- Definitional expansion of `diffRightClass`. -/
theorem diffRightClass_def {𝒳 : Type*} (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) :
    diffRightClass ell 𝒱 =
      {g : 𝒳 → ℝ | ∃ V ∈ 𝒱, ∃ x : 𝒳, g = fun y ↦ ell false (V x y)} := by rfl

@[simp]
theorem mem_diffRightClass_iff {𝒳 : Type*} {ell : Bool → ℝ → ℝ} {𝒱 : Set (𝒳 → 𝒳 → ℝ)}
    {g : 𝒳 → ℝ} :
    g ∈ diffRightClass ell 𝒱 ↔ ∃ V ∈ 𝒱, ∃ x : 𝒳, g = fun y ↦ ell false (V x y) := by
  exact Iff.rfl

/-- Univariate class of left marginal expected different-class losses
`x ↦ ∫ y, ell false (V x y) ∂(D j)`. -/
def diffLeftMeanClass {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) (j : Fin k) :
    Set (𝒳 → ℝ) :=
  {g : 𝒳 → ℝ | ∃ V ∈ 𝒱, g = fun x ↦ ∫ y, ell false (V x y) ∂(D j)}

/-- Definitional expansion of `diffLeftMeanClass`. -/
theorem diffLeftMeanClass_def {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) (j : Fin k) :
    diffLeftMeanClass D ell 𝒱 j =
      {g : 𝒳 → ℝ | ∃ V ∈ 𝒱, g = fun x ↦ ∫ y, ell false (V x y) ∂(D j)} := by rfl

@[simp]
theorem mem_diffLeftMeanClass_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    {D : Fin k → Measure 𝒳} {ell : Bool → ℝ → ℝ} {𝒱 : Set (𝒳 → 𝒳 → ℝ)} {j : Fin k}
    {g : 𝒳 → ℝ} :
    g ∈ diffLeftMeanClass D ell 𝒱 j ↔
      ∃ V ∈ 𝒱, g = fun x ↦ ∫ y, ell false (V x y) ∂(D j) := by
  exact Iff.rfl

/-- Univariate class of right-fiber same-class loss maps `y ↦ ell true (V x y)`. -/
def sameRightClass {𝒳 : Type*} (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) :
    Set (𝒳 → ℝ) :=
  {g : 𝒳 → ℝ | ∃ V ∈ 𝒱, ∃ x : 𝒳, g = fun y ↦ ell true (V x y)}

/-- Definitional expansion of `sameRightClass`. -/
theorem sameRightClass_def {𝒳 : Type*} (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) :
    sameRightClass ell 𝒱 =
      {g : 𝒳 → ℝ | ∃ V ∈ 𝒱, ∃ x : 𝒳, g = fun y ↦ ell true (V x y)} := by rfl

@[simp]
theorem mem_sameRightClass_iff {𝒳 : Type*} {ell : Bool → ℝ → ℝ} {𝒱 : Set (𝒳 → 𝒳 → ℝ)}
    {g : 𝒳 → ℝ} :
    g ∈ sameRightClass ell 𝒱 ↔ ∃ V ∈ 𝒱, ∃ x : 𝒳, g = fun y ↦ ell true (V x y) := by
  exact Iff.rfl

/-- Univariate class of left marginal expected same-class losses
`x ↦ ∫ y, ell true (V x y) ∂(D i)`. -/
def sameLeftMeanClass {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) (i : Fin k) :
    Set (𝒳 → ℝ) :=
  {g : 𝒳 → ℝ | ∃ V ∈ 𝒱, g = fun x ↦ ∫ y, ell true (V x y) ∂(D i)}

/-- Definitional expansion of `sameLeftMeanClass`. -/
theorem sameLeftMeanClass_def {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) (i : Fin k) :
    sameLeftMeanClass D ell 𝒱 i =
      {g : 𝒳 → ℝ | ∃ V ∈ 𝒱, g = fun x ↦ ∫ y, ell true (V x y) ∂(D i)} := by rfl

@[simp]
theorem mem_sameLeftMeanClass_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    {D : Fin k → Measure 𝒳} {ell : Bool → ℝ → ℝ} {𝒱 : Set (𝒳 → 𝒳 → ℝ)} {i : Fin k}
    {g : 𝒳 → ℝ} :
    g ∈ sameLeftMeanClass D ell 𝒱 i ↔
      ∃ V ∈ 𝒱, g = fun x ↦ ∫ y, ell true (V x y) ∂(D i) := by
  exact Iff.rfl

private lemma measurable_and_bdd_rightClass {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ell : Bool → ℝ → ℝ} {𝒱 : Set (𝒳 → 𝒳 → ℝ)} {b : Bool}
    (hmeas : ∀ V ∈ 𝒱, ∀ b', Measurable fun p : 𝒳 × 𝒳 ↦ ell b' (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b' x y, |ell b' (V x y)| ≤ B)
    {g : 𝒳 → ℝ} (hg : ∃ V ∈ 𝒱, ∃ x : 𝒳, g = fun y ↦ ell b (V x y)) :
    Measurable g ∧ ∀ z, |g z| ≤ B := by
  obtain ⟨V, hV, x, rfl⟩ := hg
  exact ⟨(hmeas V hV b).comp (measurable_const.prodMk measurable_id), fun z ↦ hbdd V hV b x z⟩

private lemma measurable_and_bdd_leftMeanClass {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ell : Bool → ℝ → ℝ} {𝒱 : Set (𝒳 → 𝒳 → ℝ)} {b : Bool}
    (hmeas : ∀ V ∈ 𝒱, ∀ b', Measurable fun p : 𝒳 × 𝒳 ↦ ell b' (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b' x y, |ell b' (V x y)| ≤ B)
    {g : 𝒳 → ℝ} (hg : ∃ V ∈ 𝒱, g = fun x ↦ ∫ y, ell b (V x y) ∂P) :
    Measurable g ∧ ∀ z, |g z| ≤ B := by
  obtain ⟨V, hV, rfl⟩ := hg
  refine ⟨(hmeas V hV b).stronglyMeasurable.integral_prod_right'.measurable, fun z ↦ ?_⟩
  have hint : Integrable (fun y ↦ ell b (V z y)) P := Integrable.of_bound
    ((hmeas V hV b).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
    (ae_of_all P fun y ↦ (Real.norm_eq_abs _).trans_le (hbdd V hV b z y))
  calc |∫ y, ell b (V z y) ∂P|
      ≤ ∫ y, |ell b (V z y)| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ ell b (V z y))
    _ ≤ ∫ _ : 𝒳, B ∂P := integral_mono hint.abs (integrable_const B) (hbdd V hV b z)
    _ = B := by simp

private lemma bddAbove_empDisc_of_bdd {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} (hm : 1 ≤ m)
    (P : Measure 𝒳) [IsProbabilityMeasure P] {ℱ : Set (𝒳 → ℝ)}
    {B : ℝ} (hm_bdd : ∀ g ∈ ℱ, Measurable g ∧ ∀ z, |g z| ≤ B) (x : Fin m → 𝒳) :
    BddAbove ((fun g ↦ |empiricalExpectation x g - ∫ z, g z ∂P|) '' ℱ) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact bddAbove_empiricalSupDiscrepancy_of_osc P (B := 2 * B)
    (fun g hg ↦ Integrable.of_bound (hm_bdd g hg).1.aestronglyMeasurable B
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le ((hm_bdd g hg).2 z)))
    (fun g hg a b ↦ by linarith [abs_sub (g a) (g b), (hm_bdd g hg).2 a, (hm_bdd g hg).2 b]) x

private lemma abs_integral_prod_sub_vstat_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {m : ℕ} (hm : 1 ≤ m) (P Q : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : 𝒳 → 𝒳 → ℝ} (hf_meas : Measurable fun p : 𝒳 × 𝒳 ↦ f p.1 p.2)
    {B : ℝ} (hf_bdd : ∀ x y, |f x y| ≤ B) {ℛ ℒ : Set (𝒳 → ℝ)} (x y : Fin m → 𝒳)
    (hR : ∀ q : Fin m, (fun z ↦ f (x q) z) ∈ ℛ) (hL : (fun a ↦ ∫ z, f a z ∂Q) ∈ ℒ)
    (hR_bdd : BddAbove ((fun g ↦ |empiricalExpectation y g - ∫ z, g z ∂Q|) '' ℛ))
    (hL_bdd : BddAbove ((fun g ↦ |empiricalExpectation x g - ∫ a, g a ∂P|) '' ℒ)) :
    |∫ p : 𝒳 × 𝒳, f p.1 p.2 ∂(P.prod Q) -
        ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, f (x q) (y r)| ≤
      empiricalSupDiscrepancy Q ℛ y + empiricalSupDiscrepancy P ℒ x := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hfub : ∫ p : 𝒳 × 𝒳, f p.1 p.2 ∂(P.prod Q) = ∫ a, ∫ z, f a z ∂Q ∂P :=
    integral_prod (fun p : 𝒳 × 𝒳 ↦ f p.1 p.2) (Integrable.of_bound hf_meas.aestronglyMeasurable B
      (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hf_bdd p.1 p.2)))
  let gL : 𝒳 → ℝ := fun a ↦ ∫ z, f a z ∂Q
  have hvstat : ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, f (x q) (y r) =
      (m : ℝ)⁻¹ * ∑ q : Fin m, empiricalExpectation y (fun z ↦ f (x q) z) := by
    simp_rw [empiricalExpectation_def, Fintype.card_fin, ← Finset.mul_sum]; ring
  have hmean : (m : ℝ)⁻¹ * ∑ q : Fin m, gL (x q) = empiricalExpectation x gL := by
    rw [empiricalExpectation_def, Fintype.card_fin]
  rw [show ∫ p : 𝒳 × 𝒳, f p.1 p.2 ∂(P.prod Q) -
        ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, f (x q) (y r) =
      (∫ a, gL a ∂P - empiricalExpectation x gL) +
        (m : ℝ)⁻¹ * ∑ q : Fin m, (gL (x q) - empiricalExpectation y (fun z ↦ f (x q) z)) by
    rw [hfub, hvstat, ← hmean, Finset.sum_sub_distrib, mul_sub]; ring]
  refine (abs_add_le _ _).trans ?_
  have h1 : |∫ a, gL a ∂P - empiricalExpectation x gL| ≤ empiricalSupDiscrepancy P ℒ x := by
    rw [abs_sub_comm]; exact abs_sub_le_empiricalSupDiscrepancy hL_bdd hL
  have h2 : |(m : ℝ)⁻¹ * ∑ q : Fin m, (gL (x q) - empiricalExpectation y (fun z ↦ f (x q) z))| ≤
      empiricalSupDiscrepancy Q ℛ y :=
    abs_avg_le_const Finset.univ hm0 (by simp) _ fun q _ ↦ by
      rw [abs_sub_comm]; exact abs_sub_le_empiricalSupDiscrepancy hR_bdd (hR q)
  linarith

private lemma abs_vstat_sub_ustat_le {𝒳 : Type*} {m : ℕ} (hm : 2 ≤ m)
    (f : 𝒳 → 𝒳 → ℝ) {B : ℝ} (hf_bdd : ∀ a c, |f a c| ≤ B) (x : Fin m → 𝒳) :
    |((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, f (x q) (x r) -
        ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, f (x q) (x r)| ≤
      2 * B / (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  let diag : ℝ := ∑ q : Fin m, f (x q) (x q)
  let off : ℝ := ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, f (x q) (x r)
  have hsum_split : (∑ q : Fin m, ∑ r : Fin m, f (x q) (x r)) = diag + off := by
    have hq : ∀ q : Fin m, (∑ r : Fin m, f (x q) (x r)) =
        f (x q) (x q) + ∑ r ∈ Finset.univ.erase q, f (x q) (x r) := fun q ↦
      (Finset.add_sum_erase Finset.univ (fun r ↦ f (x q) (x r)) (Finset.mem_univ q)).symm
    simp_rw [hq, Finset.sum_add_distrib]; rfl
  have hdiag_le : |diag| ≤ (m : ℝ) * B := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun q _ ↦ hf_bdd (x q) (x q)).trans_eq (by simp))
  have hoff_le : |off| ≤ (m : ℝ) * ((m : ℝ) - 1) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦
        hf_bdd (x q) (x r)).trans_eq (by
          rw [Finset.sum_const, nsmul_eq_mul, card_erase_univ_cast (by omega : 1 ≤ m)]))).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]))
  have hm_ne := hm0.ne'; have hm1_ne := hm1.ne'
  have h1 : |((m : ℝ) ^ 2)⁻¹ * diag| ≤ B / (m : ℝ) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_left hdiag_le (inv_nonneg.mpr (sq_nonneg _))).trans_eq
      (by field_simp)
  have h2 : |(((m : ℝ) ^ 2)⁻¹ - ((m : ℝ) * ((m : ℝ) - 1))⁻¹) * off| ≤ B / (m : ℝ) := by
    rw [show ((m : ℝ) ^ 2)⁻¹ - ((m : ℝ) * ((m : ℝ) - 1))⁻¹ =
        -(((m : ℝ) ^ 2 * ((m : ℝ) - 1))⁻¹) by field_simp; ring,
      abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (mul_pos (sq_pos_of_pos hm0) hm1).le)]
    exact (mul_le_mul_of_nonneg_left hoff_le
      (inv_nonneg.mpr (mul_pos (sq_pos_of_pos hm0) hm1).le)).trans_eq (by field_simp)
  rw [show ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, f (x q) (x r) -
        ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, f (x q) (x r) =
      ((m : ℝ) ^ 2)⁻¹ * diag + (((m : ℝ) ^ 2)⁻¹ - ((m : ℝ) * ((m : ℝ) - 1))⁻¹) * off by
    rw [hsum_split]; ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-! ### 2. Product-Measure Telescoping and Univariate Rademacher PAC Bounds -/

/-- Deterministic product-measure telescoping inequality bounding `verifierGenGap` by univariate
empirical discrepancies plus the `2 * B / m` diagonal $U$-statistic correction. -/
theorem verifierGenGap_le_sum_empiricalSupDiscrepancy {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 : Set (𝒳 → 𝒳 → ℝ)} (h𝒱 : 𝒱.Nonempty) (S : Fin k → Fin m → 𝒳)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B) :
    verifierGenGap D ell 𝒱 S ≤
      ((k : ℝ) * ((k : ℝ) - 1))⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        (empiricalSupDiscrepancy (D j) (diffRightClass ell 𝒱) (S j) +
          empiricalSupDiscrepancy (D i) (diffLeftMeanClass D ell 𝒱 j) (S i)) +
      (k : ℝ)⁻¹ * ∑ i : Fin k,
        (2 * B / (m : ℝ) +
          empiricalSupDiscrepancy (D i) (sameRightClass ell 𝒱) (S i) +
          empiricalSupDiscrepancy (D i) (sameLeftMeanClass D ell 𝒱 i) (S i)) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨V₀, hV₀⟩ := h𝒱
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  have bdd_dr : ∀ j : Fin k, _ := fun j ↦ bddAbove_empDisc_of_bdd hm1 (D j)
    (ℱ := diffRightClass ell 𝒱)
    (fun _ hg ↦ measurable_and_bdd_rightClass hmeas hbdd (mem_diffRightClass_iff.mp hg)) (S j)
  have bdd_dl : ∀ i j : Fin k, _ := fun i j ↦ bddAbove_empDisc_of_bdd hm1 (D i)
    (ℱ := diffLeftMeanClass D ell 𝒱 j)
    (fun _ hg ↦ measurable_and_bdd_leftMeanClass hmeas hbdd (mem_diffLeftMeanClass_iff.mp hg))
    (S i)
  have bdd_sr : ∀ i : Fin k, _ := fun i ↦ bddAbove_empDisc_of_bdd hm1 (D i)
    (ℱ := sameRightClass ell 𝒱)
    (fun _ hg ↦ measurable_and_bdd_rightClass hmeas hbdd (mem_sameRightClass_iff.mp hg)) (S i)
  have bdd_sl : ∀ i : Fin k, _ := fun i ↦ bddAbove_empDisc_of_bdd hm1 (D i)
    (ℱ := sameLeftMeanClass D ell 𝒱 i)
    (fun _ hg ↦ measurable_and_bdd_leftMeanClass hmeas hbdd (mem_sameLeftMeanClass_iff.mp hg))
    (S i)
  refine (verifierGenGap_le_sum_pair_sup hk hm D ell ⟨V₀, hV₀⟩ S hmeas hbdd).trans
    (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        csSup_le (Set.Nonempty.image _ ⟨V₀, hV₀⟩) ?_) (inv_nonneg.mpr (mul_pos hk0 hk1).le)
    rintro _ ⟨V, hV, rfl⟩
    exact abs_integral_prod_sub_vstat_le hm1 (D i) (D j) (hmeas V hV false)
      (hbdd V hV false) (S i) (S j) (fun q ↦ ⟨V, hV, S i q, rfl⟩) ⟨V, hV, rfl⟩
      (bdd_dr j) (bdd_dl i j)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        csSup_le (Set.Nonempty.image _ ⟨V₀, hV₀⟩) ?_) (inv_nonneg.mpr hk0.le)
    rintro _ ⟨V, hV, rfl⟩
    have hv := abs_integral_prod_sub_vstat_le hm1 (D i) (D i) (hmeas V hV true)
      (hbdd V hV true) (ℛ := sameRightClass ell 𝒱) (ℒ := sameLeftMeanClass D ell 𝒱 i)
      (S i) (S i) (fun q ↦ ⟨V, hV, S i q, rfl⟩) ⟨V, hV, rfl⟩ (bdd_sr i) (bdd_sl i)
    have hu := abs_vstat_sub_ustat_le hm (fun a c ↦ ell true (V a c)) (hbdd V hV true) (S i)
    have htri := abs_add_le
      (∫ p : 𝒳 × 𝒳, ell true (V p.1 p.2) ∂((D i).prod (D i)) -
        ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, ell true (V (S i q) (S i r)))
      (((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, ell true (V (S i q) (S i r)) -
        ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q,
          ell true (V (S i q) (S i r)))
    rw [show (_ - _) + (_ - _) = ∫ p : 𝒳 × 𝒳, ell true (V p.1 p.2) ∂((D i).prod (D i)) -
        ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q,
          ell true (V (S i q) (S i r)) by ring] at htri
    linarith

private lemma measurable_empiricalSupDiscrepancy_of_sep {𝒳 : Type*} [MeasurableSpace 𝒳]
    {m : ℕ} (hm : 1 ≤ m) (P : Measure 𝒳) [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 → ℝ)} (hsep : HasCountablePointwiseDense ℱ)
    {B : ℝ} (hm_bdd : ∀ g ∈ ℱ, Measurable g ∧ ∀ z, |g z| ≤ B) :
    Measurable (empiricalSupDiscrepancy P ℱ : (Fin m → 𝒳) → ℝ) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have heq : (empiricalSupDiscrepancy P ℱ : (Fin m → 𝒳) → ℝ) =
      empiricalSupDiscrepancy P ℱ₀ := funext fun x ↦
    empiricalSupDiscrepancy_eq_of_pointwiseDense P hsub (fun f hf ↦ (hm_bdd f hf).1)
      (fun f hf ↦ (hm_bdd f hf).2) hlim x
  rw [heq]; exact measurable_empiricalSupDiscrepancy P hcnt fun f hf ↦ (hm_bdd f (hsub hf)).1

private lemma integrable_empiricalSupDiscrepancy_eval {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (hm : 1 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (t : Fin k) {ℱ : Set (𝒳 → ℝ)} (hsep : HasCountablePointwiseDense ℱ)
    {B : ℝ} (hB : 0 ≤ B) (hm_bdd : ∀ g ∈ ℱ, Measurable g ∧ ∀ z, |g z| ≤ B) :
    Integrable (fun S : Fin k → Fin m → 𝒳 ↦ empiricalSupDiscrepancy (D t) ℱ (S t))
      (stratifiedSampleMeasure D m) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_disc := measurable_empiricalSupDiscrepancy_of_sep (m := m) hm (D t) hsep hm_bdd
  refine Integrable.of_bound (hm_disc.comp (measurable_pi_apply t)).aestronglyMeasurable
    (2 * B) (ae_of_all _ fun S ↦ ?_)
  rw [Real.norm_of_nonneg (empiricalSupDiscrepancy_nonneg _ _ _)]
  exact empiricalSupDiscrepancy_le_of_osc (D t)
    (fun f hf ↦ Integrable.of_bound (hm_bdd f hf).1.aestronglyMeasurable B
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le ((hm_bdd f hf).2 z)))
    (by positivity)
    (fun f hf a b ↦ by linarith [abs_sub (f a) (f b), (hm_bdd f hf).2 a, (hm_bdd f hf).2 b])
    (S t)

private lemma integral_empiricalSupDiscrepancy_eval_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (hm : 1 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (t : Fin k) {ℱ : Set (𝒳 → ℝ)} (hsep : HasCountablePointwiseDense ℱ)
    {B : ℝ} (hB : 0 ≤ B) (hm_bdd : ∀ g ∈ ℱ, Measurable g ∧ ∀ z, |g z| ≤ B) :
    (∫ S : Fin k → Fin m → 𝒳, empiricalSupDiscrepancy (D t) ℱ (S t)
        ∂stratifiedSampleMeasure D m) ≤
      2 * absPopulationRademacherComplexity (Fin m) (D t) ℱ := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hm_disc := measurable_empiricalSupDiscrepancy_of_sep (m := m) hm (D t) ⟨ℱ₀, hsub, hcnt, hlim⟩
    hm_bdd
  have heq : (empiricalSupDiscrepancy (D t) ℱ : (Fin m → 𝒳) → ℝ) =
      empiricalSupDiscrepancy (D t) ℱ₀ := funext fun x ↦
    empiricalSupDiscrepancy_eq_of_pointwiseDense (D t) hsub (fun f hf ↦ (hm_bdd f hf).1)
      (fun f hf ↦ (hm_bdd f hf).2) hlim x
  have mp : MeasurePreserving (Function.eval t)
      (stratifiedSampleMeasure D m) (Measure.pi fun _ : Fin m ↦ D t) := by
    rw [stratifiedSampleMeasure_def]
    exact measurePreserving_eval (fun i : Fin k ↦ Measure.pi fun _ : Fin m ↦ D i) t
  calc (∫ S : Fin k → Fin m → 𝒳, empiricalSupDiscrepancy (D t) ℱ (S t)
        ∂stratifiedSampleMeasure D m)
      = ∫ x : Fin m → 𝒳, empiricalSupDiscrepancy (D t) ℱ x ∂Measure.pi fun _ : Fin m ↦ D t := by
          rw [← mp.map_eq, integral_map (measurable_pi_apply t).aemeasurable
            hm_disc.aestronglyMeasurable]
    _ = ∫ x : Fin m → 𝒳, empiricalSupDiscrepancy (D t) ℱ₀ x
          ∂Measure.pi fun _ : Fin m ↦ D t := by rw [heq]
    _ ≤ 2 * absPopulationRademacherComplexity (Fin m) (D t) ℱ₀ :=
          integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (D t) hcnt
            (fun f hf ↦ (hm_bdd f (hsub hf)).1) hB (fun f hf ↦ (hm_bdd f (hsub hf)).2)
    _ = 2 * absPopulationRademacherComplexity (Fin m) (D t) ℱ := by
          rw [absPopulationRademacherComplexity_eq_of_pointwiseDense (D t) (Fin m) hsub
            (fun f hf ↦ (hm_bdd f hf).2) hlim]

/-- Expectation bound for `verifierGenGap` in terms of the four univariate absolute population
Rademacher complexities plus the `2 * B / m` diagonal correction. -/
theorem integral_verifierGenGap_le {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 𝒱₀ : Set (𝒳 → 𝒳 → ℝ)}
    (h𝒱 : 𝒱.Nonempty) (hsub : 𝒱₀ ⊆ 𝒱) (hcount : 𝒱₀.Countable)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B)
    (hdense : ∀ V ∈ 𝒱, ∃ u : ℕ → 𝒳 → 𝒳 → ℝ, (∀ r, u r ∈ 𝒱₀) ∧
      ∀ b x y, Tendsto (fun r ↦ ell b (u r x y)) atTop (𝓝 (ell b (V x y))))
    (hsep_dr : HasCountablePointwiseDense (diffRightClass ell 𝒱))
    (hsep_dl : ∀ j : Fin k, HasCountablePointwiseDense (diffLeftMeanClass D ell 𝒱 j))
    (hsep_sr : HasCountablePointwiseDense (sameRightClass ell 𝒱))
    (hsep_sl : ∀ i : Fin k, HasCountablePointwiseDense (sameLeftMeanClass D ell 𝒱 i)) :
    (∫ S, verifierGenGap D ell 𝒱 S ∂stratifiedSampleMeasure D m) ≤
      2 * B / (m : ℝ) +
      2 * (((k : ℝ) * ((k : ℝ) - 1))⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            (absPopulationRademacherComplexity (Fin m) (D j) (diffRightClass ell 𝒱) +
             absPopulationRademacherComplexity (Fin m) (D i) (diffLeftMeanClass D ell 𝒱 j)) +
          (k : ℝ)⁻¹ * ∑ i : Fin k,
            (absPopulationRademacherComplexity (Fin m) (D i) (sameRightClass ell 𝒱) +
             absPopulationRademacherComplexity (Fin m) (D i) (sameLeftMeanClass D ell 𝒱 i))) := by
  obtain ⟨V₀, hV₀⟩ := h𝒱
  have : Nonempty 𝒳 := nonempty_of_isProbabilityMeasure (D ⟨0, by omega⟩)
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hbdd V₀ hV₀ false (Classical.arbitrary 𝒳) (Classical.arbitrary 𝒳))
  have hm1 : 1 ≤ m := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  have hm_dr : ∀ g ∈ diffRightClass ell 𝒱, Measurable g ∧ ∀ z, |g z| ≤ B := fun _ hg ↦
    measurable_and_bdd_rightClass hmeas hbdd (mem_diffRightClass_iff.mp hg)
  have hm_dl : ∀ j : Fin k, ∀ g ∈ diffLeftMeanClass D ell 𝒱 j, Measurable g ∧ ∀ z, |g z| ≤ B :=
    fun _ _ hg ↦ measurable_and_bdd_leftMeanClass hmeas hbdd (mem_diffLeftMeanClass_iff.mp hg)
  have hm_sr : ∀ g ∈ sameRightClass ell 𝒱, Measurable g ∧ ∀ z, |g z| ≤ B := fun _ hg ↦
    measurable_and_bdd_rightClass hmeas hbdd (mem_sameRightClass_iff.mp hg)
  have hm_sl : ∀ i : Fin k, ∀ g ∈ sameLeftMeanClass D ell 𝒱 i, Measurable g ∧ ∀ z, |g z| ≤ B :=
    fun _ _ hg ↦ measurable_and_bdd_leftMeanClass hmeas hbdd (mem_sameLeftMeanClass_iff.mp hg)
  have hint_gap : Integrable (verifierGenGap D ell 𝒱) (stratifiedSampleMeasure D m) :=
    Integrable.of_bound
      (measurable_verifierGenGap hk hm D ell hsub hcount hmeas hbdd hdense).aestronglyMeasurable
      (4 * B) (ae_of_all _ fun S ↦ by
        rw [Real.norm_of_nonneg (verifierGenGap_nonneg D ell 𝒱 S)]
        exact verifierGenGap_le_of_bdd hk hm D ell ⟨V₀, hV₀⟩ S hmeas hbdd)
  have hint_dr : ∀ j : Fin k, _ := fun j ↦
    integrable_empiricalSupDiscrepancy_eval hm1 D j hsep_dr hB hm_dr
  have hint_dl : ∀ i j : Fin k, _ := fun i j ↦
    integrable_empiricalSupDiscrepancy_eval hm1 D i (hsep_dl j) hB (hm_dl j)
  have hint_sr : ∀ i : Fin k, _ := fun i ↦
    integrable_empiricalSupDiscrepancy_eval hm1 D i hsep_sr hB hm_sr
  have hint_sl : ∀ i : Fin k, _ := fun i ↦
    integrable_empiricalSupDiscrepancy_eval hm1 D i (hsep_sl i) hB (hm_sl i)
  have hint_diff_pair : ∀ i j : Fin k, Integrable (fun S : Fin k → Fin m → 𝒳 ↦
      empiricalSupDiscrepancy (D j) (diffRightClass ell 𝒱) (S j) +
      empiricalSupDiscrepancy (D i) (diffLeftMeanClass D ell 𝒱 j) (S i))
      (stratifiedSampleMeasure D m) := fun i j ↦ (hint_dr j).add (hint_dl i j)
  have hint_diff_sum : ∀ i : Fin k, Integrable (fun S : Fin k → Fin m → 𝒳 ↦
      ∑ j ∈ Finset.univ.erase i,
        (empiricalSupDiscrepancy (D j) (diffRightClass ell 𝒱) (S j) +
         empiricalSupDiscrepancy (D i) (diffLeftMeanClass D ell 𝒱 j) (S i)))
      (stratifiedSampleMeasure D m) := fun i ↦
    integrable_finsetSum (Finset.univ.erase i) fun j _ ↦ hint_diff_pair i j
  have hint_same_term : ∀ i : Fin k, Integrable (fun S : Fin k → Fin m → 𝒳 ↦
      2 * B / (m : ℝ) +
      empiricalSupDiscrepancy (D i) (sameRightClass ell 𝒱) (S i) +
      empiricalSupDiscrepancy (D i) (sameLeftMeanClass D ell 𝒱 i) (S i))
      (stratifiedSampleMeasure D m) := fun i ↦
    ((integrable_const _).add (hint_sr i)).add (hint_sl i)
  let rhs1 : (Fin k → Fin m → 𝒳) → ℝ := fun S ↦
    ((k : ℝ) * ((k : ℝ) - 1))⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      (empiricalSupDiscrepancy (D j) (diffRightClass ell 𝒱) (S j) +
        empiricalSupDiscrepancy (D i) (diffLeftMeanClass D ell 𝒱 j) (S i))
  let rhs2 : (Fin k → Fin m → 𝒳) → ℝ := fun S ↦
    (k : ℝ)⁻¹ * ∑ i : Fin k, (2 * B / (m : ℝ) +
      empiricalSupDiscrepancy (D i) (sameRightClass ell 𝒱) (S i) +
      empiricalSupDiscrepancy (D i) (sameLeftMeanClass D ell 𝒱 i) (S i))
  have hint_rhs1 : Integrable rhs1 (stratifiedSampleMeasure D m) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_diff_sum i).const_mul _
  have hint_rhs2 : Integrable rhs2 (stratifiedSampleMeasure D m) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_same_term i).const_mul _
  have hmono : (∫ S, verifierGenGap D ell 𝒱 S ∂stratifiedSampleMeasure D m) ≤
      (∫ S, rhs1 S ∂stratifiedSampleMeasure D m) + ∫ S, rhs2 S ∂stratifiedSampleMeasure D m :=
    (integral_mono hint_gap (hint_rhs1.add hint_rhs2) fun S ↦
      verifierGenGap_le_sum_empiricalSupDiscrepancy hk hm D ell ⟨V₀, hV₀⟩ S hmeas hbdd).trans_eq
      (integral_add hint_rhs1 hint_rhs2)
  have h1 : (∫ S, rhs1 S ∂stratifiedSampleMeasure D m) ≤
      2 * (((k : ℝ) * ((k : ℝ) - 1))⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        (absPopulationRademacherComplexity (Fin m) (D j) (diffRightClass ell 𝒱) +
         absPopulationRademacherComplexity (Fin m) (D i) (diffLeftMeanClass D ell 𝒱 j))) := by
    dsimp [rhs1]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hint_diff_sum i),
      mul_left_comm 2 (((k : ℝ) * ((k : ℝ) - 1))⁻¹) _]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_pos hk0 hk1).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_finsetSum (Finset.univ.erase i) (fun j _ ↦ hint_diff_pair i j), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_add (hint_dr j) (hint_dl i j)]
    have hdr := integral_empiricalSupDiscrepancy_eval_le hm1 D j hsep_dr hB hm_dr
    have hdl := integral_empiricalSupDiscrepancy_eval_le hm1 D i (hsep_dl j) hB (hm_dl j)
    linarith
  have h2 : (∫ S, rhs2 S ∂stratifiedSampleMeasure D m) ≤
      2 * B / (m : ℝ) + 2 * ((k : ℝ)⁻¹ * ∑ i : Fin k,
        (absPopulationRademacherComplexity (Fin m) (D i) (sameRightClass ell 𝒱) +
         absPopulationRademacherComplexity (Fin m) (D i) (sameLeftMeanClass D ell 𝒱 i))) := by
    dsimp [rhs2]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hint_same_term i)]
    have hterm : ∀ i : Fin k, (∫ S, (2 * B / (m : ℝ) +
          empiricalSupDiscrepancy (D i) (sameRightClass ell 𝒱) (S i) +
          empiricalSupDiscrepancy (D i) (sameLeftMeanClass D ell 𝒱 i) (S i))
          ∂stratifiedSampleMeasure D m) ≤
        2 * B / (m : ℝ) + 2 * (absPopulationRademacherComplexity (Fin m) (D i)
          (sameRightClass ell 𝒱) +
          absPopulationRademacherComplexity (Fin m) (D i) (sameLeftMeanClass D ell 𝒱 i)) :=
      fun i ↦ by
        have hadd1 := integral_add ((integrable_const (2 * B / (m : ℝ))).add (hint_sr i))
          (hint_sl i)
        have hadd2 := integral_add (integrable_const (2 * B / (m : ℝ))) (hint_sr i)
        dsimp only [Pi.add_apply] at hadd1 hadd2
        rw [hadd1, hadd2, integral_const, probReal_univ, smul_eq_mul, one_mul]
        have hsr := integral_empiricalSupDiscrepancy_eval_le hm1 D i hsep_sr hB hm_sr
        have hsl := integral_empiricalSupDiscrepancy_eval_le hm1 D i (hsep_sl i) hB (hm_sl i)
        linarith
    refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum])) (inv_nonneg.mpr hk0.le)).trans_eq ?_
    have hk_ne := hk0.ne'; field_simp
  linarith

/-- High-probability univariate Rademacher + McDiarmid generalization bound for `verifierGenGap`
under `stratifiedSampleMeasure D m`. -/
theorem measureReal_verifierGenGap_le_rad_add_ge {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 𝒱₀ : Set (𝒳 → 𝒳 → ℝ)}
    (h𝒱 : 𝒱.Nonempty) (hsub : 𝒱₀ ⊆ 𝒱) (hcount : 𝒱₀.Countable)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B)
    (hdense : ∀ V ∈ 𝒱, ∃ u : ℕ → 𝒳 → 𝒳 → ℝ, (∀ r, u r ∈ 𝒱₀) ∧
      ∀ b x y, Tendsto (fun r ↦ ell b (u r x y)) atTop (𝓝 (ell b (V x y))))
    (hsep_dr : HasCountablePointwiseDense (diffRightClass ell 𝒱))
    (hsep_dl : ∀ j : Fin k, HasCountablePointwiseDense (diffLeftMeanClass D ell 𝒱 j))
    (hsep_sr : HasCountablePointwiseDense (sameRightClass ell 𝒱))
    (hsep_sl : ∀ i : Fin k, HasCountablePointwiseDense (sameLeftMeanClass D ell 𝒱 i))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure D m).real
      {S | verifierGenGap D ell 𝒱 S ≤
        2 * B / (m : ℝ) +
        2 * (((k : ℝ) * ((k : ℝ) - 1))⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              (absPopulationRademacherComplexity (Fin m) (D j) (diffRightClass ell 𝒱) +
               absPopulationRademacherComplexity (Fin m) (D i) (diffLeftMeanClass D ell 𝒱 j)) +
            (k : ℝ)⁻¹ * ∑ i : Fin k,
              (absPopulationRademacherComplexity (Fin m) (D i) (sameRightClass ell 𝒱) +
               absPopulationRademacherComplexity (Fin m) (D i) (sameLeftMeanClass D ell 𝒱 i))) +
        4 * B * √(2 * Real.log (1 / δ) / ((k : ℝ) * (m : ℝ)))} := by
  have hconc := measureReal_verifierGenGap_le_integral_add_ge hk hm D ell h𝒱 hmeas hbdd
    (measurable_verifierGenGap hk hm D ell hsub hcount hmeas hbdd hdense) hδ hδ1
  have hint := integral_verifierGenGap_le hk hm D ell h𝒱 hsub hcount hmeas hbdd hdense
    hsep_dr hsep_dl hsep_sr hsep_sl
  refine hconc.trans (measureReal_mono fun S hS ↦ ?_)
  have hS' : verifierGenGap D ell 𝒱 S ≤
      (∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m) +
        4 * B * √(2 * Real.log (1 / δ) / ((k : ℝ) * (m : ℝ))) := by
    simpa only [Set.mem_ofPred_eq] using hS
  exact hS'.trans (add_le_add hint le_rfl)

end UnivariateRademacherReduction

end Papers.arxiv_2405_11195
