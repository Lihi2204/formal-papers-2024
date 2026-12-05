module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Christian Offen, Sofya
   Maslovskaya, Sina Ober-Blöbaum, Pranav Singh, "Commutator-free Cayley methods",
   arXiv:2408.13043, https://arxiv.org/abs/2408.13043, DOI:
   https://doi.org/10.1016/j.cam.2025.117184. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2408_13043.Defs

/-!
# The Cayley–Magnus Expansion (`arXiv:2408.13043`, Section 2.2)

Formalizes Section 2.2 of B. Wembe, C. Offen, S. Maslovskaya, S. Ober-Blöbaum, and P. Singh,
*"Commutator-free Cayley methods"* (`arXiv:2408.13043`):

- Explicit formulas, continuity, and Lie-algebra invariance ($\Omega_m(t) \in \mathfrak{g}(J)$)
  for the recursive Cayley–Magnus expansion terms $\Omega_m(t)$ (`main_arxiv.tex:333–375`).
- Recursive norm bounds and asymptotic order $\Omega_m(t) = O(t^m)$.
- **Lemma 2.2** (`eq:Cayley-truncate-expension`, `main_arxiv.tex:378–388`): exact Picard integral
  defect identity and order-$p$ truncation estimate $\Omega(t) - \Omega_{[p]}(t) = O(t^{p+1})$,
  both globally and on an arbitrary neighborhood of $0$.
- **Remark 2** (`main_arxiv.tex:390–392`): transfer of order-$p$ generator accuracy to
  $\mathrm{Cay}(\Omega(t)) Y_0 - \mathrm{Cay}(\Omega_{\mathrm{approx}}(t)) Y_0 = O(t^{p+1})$.
-/

public section

namespace Papers.arxiv_2408_13043

open Matrix MeasureTheory Asymptotics Filter
open scoped Matrix ComplexOrder Matrix.Norms.Operator Topology

private noncomputable local instance instTopologicalSpaceMatrixNormed {m n : Type*} [Fintype m]
    [Fintype n] : TopologicalSpace (Matrix m n ℂ) :=
  Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace

private noncomputable local instance instUniformSpaceMatrixNormed {m n : Type*} [Fintype m]
    [Fintype n] : UniformSpace (Matrix m n ℂ) :=
  Matrix.linftyOpNormedAddCommGroup.toUniformSpace

private noncomputable local instance instENormedAddMonoidMatrix {m n : Type*} [Fintype m]
    [Fintype n] : ENormedAddMonoid (Matrix m n ℂ) :=
  @NormedAddGroup.toENormedAddMonoid (Matrix m n ℂ)
    Matrix.linftyOpNormedAddCommGroup.toNormedAddGroup

/-! ### Helper Lemmas for Interval Integrals and Asymptotics -/

private lemma uIcc_zero_subset_and_abs_le {t ξ : ℝ} (hξ : ξ ∈ Set.uIcc 0 t) :
    Set.uIcc 0 ξ ⊆ Set.uIcc 0 t ∧ |ξ| ≤ |t| := by
  refine ⟨Set.uIcc_subset_uIcc Set.left_mem_uIcc hξ, ?_⟩
  rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith

private lemma isBigO_pow_of_norm_le_near_zero {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {m : ℕ}
    (C : ℝ) {r : ℝ} (hr : 0 < r) (hF : ∀ t : ℝ, |t| ≤ r → ‖F t‖ ≤ C * |t| ^ m) :
    F =O[nhds 0] fun t : ℝ => t ^ m := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr] with t ht
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
  simpa [Real.norm_eq_abs] using hF t ht

private lemma exists_norm_le_near_zero_of_isBigO_pow {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    {m : ℕ} (hF : F =O[nhds 0] fun t : ℝ => t ^ m) :
    ∃ C > 0, ∃ r > 0, r ≤ 1 ∧ ∀ t : ℝ, |t| ≤ r → ‖F t‖ ≤ C * |t| ^ m := by
  rcases hF.bound with ⟨c, hc⟩
  rcases Metric.eventually_nhds_iff.mp hc with ⟨ε, hε, hball⟩
  refine ⟨max c 1, by positivity, min (ε / 2) 1, by positivity, min_le_right _ _, fun t ht => ?_⟩
  have h1 := hball (by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (ht.trans (min_le_left _ _)) (half_lt_self hε))
  simp only [norm_pow, Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (by positivity))

private lemma isBigO_pow_le {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {m k : ℕ} (hmk : m ≤ k)
    (hF : F =O[nhds 0] fun t : ℝ => t ^ k) : F =O[nhds 0] fun t : ℝ => t ^ m := by
  rcases exists_norm_le_near_zero_of_isBigO_pow hF with ⟨C, _, r, hr, hr1, hbound⟩
  refine isBigO_pow_of_norm_le_near_zero C hr fun t ht => (hbound t ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg t) (ht.trans hr1) hmk)
      (by positivity))

private lemma isBigO_continuousAt_zero {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    (hF : ContinuousAt F 0) : F =O[nhds 0] fun t : ℝ => t ^ 0 := by
  rcases Metric.eventually_nhds_iff.mp (hF.norm (Iio_mem_nhds (lt_add_one ‖F 0‖))) with
    ⟨ε, hε, hball⟩
  refine isBigO_pow_of_norm_le_near_zero (‖F 0‖ + 1) (half_pos hε) fun t ht => ?_
  simpa using le_of_lt (hball (by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt ht (half_lt_self hε)))

private lemma isBigO_intervalIntegral_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {m : ℕ} (hF : F =O[nhds 0] fun t : ℝ => t ^ m) :
    (fun t : ℝ => ∫ ξ in (0 : ℝ)..t, F ξ) =O[nhds 0] fun t : ℝ => t ^ (m + 1) := by
  rcases exists_norm_le_near_zero_of_isBigO_pow hF with ⟨C, hC, r, hr, _, hbound⟩
  refine isBigO_pow_of_norm_le_near_zero C hr fun t ht => ?_
  have hconst : ∀ ξ ∈ Set.uIoc 0 t, ‖F ξ‖ ≤ C * |t| ^ m := fun ξ hξ => by
    have hsub := uIcc_zero_subset_and_abs_le (Set.uIoc_subset_uIcc hξ)
    exact (hbound ξ (hsub.2.trans ht)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (abs_nonneg ξ) hsub.2 m) hC.le)
  simpa [sub_zero, pow_succ, mul_assoc] using
    intervalIntegral.norm_integral_le_of_norm_le_const hconst

private lemma isBigO_matrix_mul_pow {n : Type*} [Fintype n] {F G : ℝ → Matrix n n ℂ} {j k : ℕ}
    (hF : F =O[nhds 0] fun t : ℝ => t ^ j) (hG : G =O[nhds 0] fun t : ℝ => t ^ k) :
    (fun t : ℝ => F t * G t) =O[nhds 0] fun t : ℝ => t ^ (j + k) := by
  rcases exists_norm_le_near_zero_of_isBigO_pow hF with ⟨C₁, _, r₁, hr₁, _, hb₁⟩
  rcases exists_norm_le_near_zero_of_isBigO_pow hG with ⟨C₂, _, r₂, hr₂, _, hb₂⟩
  refine isBigO_pow_of_norm_le_near_zero (C₁ * C₂) (lt_min hr₁ hr₂) fun t ht => ?_
  calc ‖F t * G t‖ ≤ ‖F t‖ * ‖G t‖ := norm_mul_le (F t) (G t)
    _ ≤ (C₁ * |t| ^ j) * (C₂ * |t| ^ k) := mul_le_mul (hb₁ t (ht.trans (min_le_left _ _)))
        (hb₂ t (ht.trans (min_le_right _ _))) (norm_nonneg _) (by positivity)
    _ = (C₁ * C₂) * |t| ^ (j + k) := by rw [pow_add]; ring

private lemma isBigO_matrixCommutator_pow {n : Type*} [Fintype n] {F G : ℝ → Matrix n n ℂ}
    {j k : ℕ} (hF : F =O[nhds 0] fun t : ℝ => t ^ j) (hG : G =O[nhds 0] fun t : ℝ => t ^ k) :
    (fun t : ℝ => matrixCommutator (F t) (G t)) =O[nhds 0] fun t : ℝ => t ^ (j + k) := by
  have h1 := isBigO_matrix_mul_pow hF hG
  have h2 := isBigO_matrix_mul_pow hG hF
  rw [add_comm k j] at h2
  simpa [← funext fun t => matrixCommutator_apply (F t) (G t)] using h1.sub h2

private lemma isBigO_finset_sum {ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {s : Finset ι} {f : ι → ℝ → E} {g : ℝ → F} (hf : ∀ i ∈ s, f i =O[nhds 0] g) :
    (fun t : ℝ => ∑ i ∈ s, f i t) =O[nhds 0] g := by
  have h := Asymptotics.IsBigO.sum hf
  rwa [show (∑ i ∈ s, f i) = (fun t : ℝ => ∑ i ∈ s, f i t) by ext t; simp] at h

private lemma continuous_finset_sum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_primitive_zero {n : Type*} [Fintype n] {f : ℝ → Matrix n n ℂ}
    (hf : Continuous f) : Continuous (fun t : ℝ => ∫ ξ in (0 : ℝ)..t, f ξ) :=
  intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0

private lemma continuous_comm {n : Type*} [Fintype n] {F G : ℝ → Matrix n n ℂ}
    (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun s => matrixCommutator (F s) (G s)) := by
  simp_rw [matrixCommutator_apply]
  exact (hF.mul hG).sub (hG.mul hF)

/-! ### Section 2.2: The Cayley–Magnus Expansion -/

/-- Explicit formula for the third Cayley–Magnus term $\Omega_3(t)$ (`main_arxiv.tex:372–374`). -/
theorem cayleyMagnusTerm_three_eq {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTerm A 3 t =
      (4⁻¹ : ℂ) • (∫ ξ₁ in (0 : ℝ)..t,
        matrixCommutator (∫ ξ₂ in (0 : ℝ)..ξ₁,
          matrixCommutator (∫ ξ₃ in (0 : ℝ)..ξ₂, A ξ₃) (A ξ₂)) (A ξ₁)) -
      (4⁻¹ : ℂ) • (∫ ξ₁ in (0 : ℝ)..t,
        (∫ ξ₂ in (0 : ℝ)..ξ₁, A ξ₂) * A ξ₁ * (∫ ξ₂ in (0 : ℝ)..ξ₁, A ξ₂)) := by
  have h3 := cayleyMagnusTerm_add_three A 0 t
  simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton] at h3
  rw [h3]
  congr 1
  · have hcomm : ∀ ξ₁ : ℝ, matrixCommutator (cayleyMagnusTerm A 2 ξ₁) (A ξ₁) = (-(2⁻¹ : ℂ)) •
        matrixCommutator (∫ ξ₂ in (0 : ℝ)..ξ₁,
          matrixCommutator (∫ ξ₃ in (0 : ℝ)..ξ₂, A ξ₃) (A ξ₂)) (A ξ₁) := fun ξ₁ => by
      simp_rw [cayleyMagnusTerm_two, cayleyMagnusTerm_one]
      simp [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    simp_rw [hcomm, intervalIntegral.integral_smul, smul_smul]
    norm_num
  · simp [cayleyMagnusTerm_one]

/-- Continuity of the Cayley–Magnus terms $\Omega_m(t)$ for continuous $A(t)$. -/
theorem continuous_cayleyMagnusTerm {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) : ∀ m : ℕ, Continuous (cayleyMagnusTerm A m) := fun m => by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | m
    · rw [funext (cayleyMagnusTerm_zero A)]; exact continuous_const
    · rw [funext (cayleyMagnusTerm_one A)]; exact continuous_primitive_zero hA
    · rw [funext (cayleyMagnusTerm_two A)]
      exact (continuous_primitive_zero (continuous_comm (ih 1 (by omega)) hA)).const_smul
        (-(2⁻¹ : ℂ))
    · rw [funext (cayleyMagnusTerm_add_three A m)]
      refine ((continuous_primitive_zero (continuous_comm (ih (m + 2) (by omega)) hA)).const_smul
        (-(2⁻¹ : ℂ))).sub ((continuous_finset_sum _ fun k hk => ?_).const_smul (4⁻¹ : ℂ))
      have hk2 : k < m + 3 := by have := (Finset.mem_Icc.mp hk).2; omega
      exact continuous_primitive_zero (((ih (m + 2 - k) (by omega)).mul hA).mul (ih k hk2))

/-- Continuity of the truncated Cayley–Magnus expansion $\Omega_{[p]}(t)$ for continuous $A(t)$. -/
theorem continuous_cayleyMagnusTrunc {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) (p : ℕ) : Continuous (cayleyMagnusTrunc A p) := by
  rw [funext (cayleyMagnusTrunc_def A p)]
  exact continuous_finset_sum _ fun m _ => continuous_cayleyMagnusTerm hA m

/-- The quadratic Lie algebra $\mathfrak{g}(J)$ is closed under $[X, Y] = X Y - Y X$. -/
theorem isQuadraticLieAlgebraElem_matrixCommutator {n : Type*} [Fintype n] {J X Y : Matrix n n ℂ}
    (hX : IsQuadraticLieAlgebraElem J X) (hY : IsQuadraticLieAlgebraElem J Y) :
    IsQuadraticLieAlgebraElem J (matrixCommutator X Y) := by
  rw [isQuadraticLieAlgebraElem_iff] at hX hY ⊢
  have hXJ := eq_neg_of_add_eq_zero_right hX
  have hYJ := eq_neg_of_add_eq_zero_right hY
  have hmul : ∀ {U V : Matrix n n ℂ}, J * Uᴴ = -(U * J) → J * Vᴴ = -(V * J) →
      J * (Uᴴ * Vᴴ) = U * V * J := fun hU hV => by
    rw [← Matrix.mul_assoc, hU, Matrix.neg_mul, Matrix.mul_assoc, hV, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc]
  rw [matrixCommutator_apply, Matrix.sub_mul, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, Matrix.mul_sub, hmul hYJ hXJ, hmul hXJ hYJ]
  abel

private noncomputable def lieAlgDefectCLM {n : Type*} [Fintype n] (J : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M * J + J * Mᴴ
      map_add' := fun _ _ => by simp [Matrix.add_mul, Matrix.mul_add, conjTranspose_add]; abel
      map_smul' := fun r X => by
        have h : (r • X)ᴴ = r • Xᴴ := by ext i j; simp [Complex.real_smul]
        simp [h, Matrix.smul_mul, Matrix.mul_smul, smul_add] }

private lemma isQuadraticLieAlgebraElem_intervalIntegral {n : Type*} [Fintype n]
    {J : Matrix n n ℂ} {F : ℝ → Matrix n n ℂ} (a b : ℝ)
    (hF : ∀ ξ : ℝ, IsQuadraticLieAlgebraElem J (F ξ)) :
    IsQuadraticLieAlgebraElem J (∫ ξ in a..b, F ξ) := by
  rw [isQuadraticLieAlgebraElem_iff]
  change lieAlgDefectCLM J (∫ ξ in a..b, F ξ) = 0
  have hint : ∀ μ : Measure ℝ, lieAlgDefectCLM J (∫ ξ, F ξ ∂μ) = 0 := fun μ => by
    by_cases h : Integrable F μ
    · rw [← (lieAlgDefectCLM J).integral_comp_comm h,
        show (fun ξ => lieAlgDefectCLM J (F ξ)) = fun _ => 0 from
          funext fun ξ => (isQuadraticLieAlgebraElem_iff J (F ξ)).mp (hF ξ)]
      simp
    · rw [integral_undef h, map_zero]
  rw [intervalIntegral, map_sub, hint, hint, sub_zero]

private lemma isQuadraticLieAlgebraElem_real_smul {n : Type*} [Fintype n] {J X : Matrix n n ℂ}
    (c : ℝ) (hX : IsQuadraticLieAlgebraElem J X) :
    IsQuadraticLieAlgebraElem J ((c : ℂ) • X) := by
  rw [isQuadraticLieAlgebraElem_iff] at hX ⊢
  rw [show ((c : ℂ) • X)ᴴ = (c : ℂ) • Xᴴ by ext i j; simp, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_add, hX, smul_zero]

private lemma isQuadraticLieAlgebraElem_symm_triple_sum {n : Type*} [Fintype n]
    {J A : Matrix n n ℂ} (m : ℕ) (X : ℕ → Matrix n n ℂ)
    (hA : IsQuadraticLieAlgebraElem J A)
    (hX : ∀ k ∈ Finset.Icc 1 (m + 1), IsQuadraticLieAlgebraElem J (X k)) :
    IsQuadraticLieAlgebraElem J (∑ k ∈ Finset.Icc 1 (m + 1), X (m + 2 - k) * A * X k) := by
  rw [isQuadraticLieAlgebraElem_iff, Finset.sum_mul, conjTranspose_sum, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 (m + 1),
      J * (X (m + 2 - k) * A * X k)ᴴ = -(X k * A * X (m + 2 - k) * J) := fun k hk => by
    have hk' : m + 2 - k ∈ Finset.Icc 1 (m + 1) := by rw [Finset.mem_Icc] at hk ⊢; omega
    have hXk := eq_neg_of_add_eq_zero_right ((isQuadraticLieAlgebraElem_iff J _).mp (hX k hk))
    have hXmk := eq_neg_of_add_eq_zero_right ((isQuadraticLieAlgebraElem_iff J _).mp (hX _ hk'))
    have hAJ := eq_neg_of_add_eq_zero_right ((isQuadraticLieAlgebraElem_iff J A).mp hA)
    simp only [conjTranspose_mul]
    calc J * ((X k)ᴴ * (Aᴴ * (X (m + 2 - k))ᴴ))
        = (-(X k * (J * Aᴴ))) * (X (m + 2 - k))ᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hXk]; simp [Matrix.mul_assoc]
      _ = (X k * A) * (J * (X (m + 2 - k))ᴴ) := by rw [hAJ]; simp [Matrix.mul_assoc]
      _ = -(X k * A * X (m + 2 - k) * J) := by rw [hXmk]; simp [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  have hrefl : (∑ k ∈ Finset.Icc 1 (m + 1), X k * A * X (m + 2 - k) * J) =
      ∑ k ∈ Finset.Icc 1 (m + 1), X (m + 2 - k) * A * X k * J :=
    Finset.sum_bij' (fun k _ => m + 2 - k) (fun k _ => m + 2 - k)
      (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k hk => by rw [Finset.mem_Icc] at hk; omega)
      (fun k hk => by rw [Finset.mem_Icc] at hk; omega)
      (fun k hk => by rw [show m + 2 - (m + 2 - k) = k by rw [Finset.mem_Icc] at hk; omega])
  rw [hrefl, add_neg_cancel]

/-- Lie algebra invariance of $\Omega_m(t) \in \mathfrak{g}(J)$ (`main_arxiv.tex:315, 355–362`). -/
theorem isQuadraticLieAlgebraElem_cayleyMagnusTerm {n : Type*} [Fintype n] {J : Matrix n n ℂ}
    {A : ℝ → Matrix n n ℂ} (hA_cont : Continuous A)
    (hA : ∀ t : ℝ, IsQuadraticLieAlgebraElem J (A t)) :
    ∀ (m : ℕ) (t : ℝ), IsQuadraticLieAlgebraElem J (cayleyMagnusTerm A m t) := fun m => by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t
    rcases m with _ | _ | _ | m
    · simp [cayleyMagnusTerm_zero, isQuadraticLieAlgebraElem_iff]
    · rw [cayleyMagnusTerm_one]; exact isQuadraticLieAlgebraElem_intervalIntegral 0 t hA
    · rw [cayleyMagnusTerm_two]
      simpa using isQuadraticLieAlgebraElem_real_smul (-2⁻¹)
        (isQuadraticLieAlgebraElem_intervalIntegral 0 t fun ξ =>
          isQuadraticLieAlgebraElem_matrixCommutator (ih 1 (by omega) ξ) (hA ξ))
    · rw [cayleyMagnusTerm_add_three]
      have hint : ∀ k ∈ Finset.Icc 1 (m + 1), IntervalIntegrable (fun ξ => cayleyMagnusTerm A
          (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ) volume 0 t := fun k _ =>
        (((continuous_cayleyMagnusTerm hA_cont (m + 2 - k)).mul hA_cont).mul
          (continuous_cayleyMagnusTerm hA_cont k)).intervalIntegrable 0 t
      rw [← intervalIntegral.integral_finsetSum hint, ← mem_quadraticLieAlgebra_iff]
      refine (quadraticLieAlgebra J).sub_mem ((mem_quadraticLieAlgebra_iff J _).mpr (by
        simpa using isQuadraticLieAlgebraElem_real_smul (-2⁻¹)
          (isQuadraticLieAlgebraElem_intervalIntegral 0 t fun ξ =>
            isQuadraticLieAlgebraElem_matrixCommutator (ih (m + 2) (by omega) ξ) (hA ξ))))
        ((mem_quadraticLieAlgebra_iff J _).mpr (by
          simpa using isQuadraticLieAlgebraElem_real_smul (4⁻¹)
            (isQuadraticLieAlgebraElem_intervalIntegral 0 t fun ξ =>
              isQuadraticLieAlgebraElem_symm_triple_sum m (fun k => cayleyMagnusTerm A k ξ) (hA ξ)
                fun k hk => ih k (by rw [Finset.mem_Icc] at hk; omega) ξ)))

/-- Lie algebra invariance of $\Omega_{[p]}(t) \in \mathfrak{g}(J)$ (`main_arxiv.tex:384`). -/
theorem isQuadraticLieAlgebraElem_cayleyMagnusTrunc {n : Type*} [Fintype n] {J : Matrix n n ℂ}
    {A : ℝ → Matrix n n ℂ} (hA_cont : Continuous A)
    (hA : ∀ t : ℝ, IsQuadraticLieAlgebraElem J (A t)) (p : ℕ) (t : ℝ) :
    IsQuadraticLieAlgebraElem J (cayleyMagnusTrunc A p t) := by
  rw [← mem_quadraticLieAlgebra_iff, cayleyMagnusTrunc_def]
  exact (quadraticLieAlgebra J).sum_mem fun m _ =>
    (mem_quadraticLieAlgebra_iff J _).mpr
      (isQuadraticLieAlgebraElem_cayleyMagnusTerm hA_cont hA m t)

/-! ### Recursive Norm Bounds and Order of Cayley–Magnus Terms -/

private noncomputable def cayleyMagnusBoundConst : ℕ → ℝ
  | 0 | 1 | 2 => 1
  | m + 3 => cayleyMagnusBoundConst (m + 2) + (4⁻¹ : ℝ) * ∑ k ∈ Finset.Icc 1 (m + 1),
      cayleyMagnusBoundConst (m + 2 - k) * cayleyMagnusBoundConst (min k (m + 1))
termination_by m => m
decreasing_by all_goals omega

private lemma cayleyMagnusBoundConst_pos : ∀ m : ℕ, 0 < cayleyMagnusBoundConst m := fun m => by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | m <;> rw [cayleyMagnusBoundConst]
    · exact zero_lt_one
    · exact zero_lt_one
    · exact zero_lt_one
    · have h1 := ih (m + 2) (by omega)
      have h2 := Finset.sum_nonneg (s := Finset.Icc 1 (m + 1)) fun k _ => mul_nonneg (ih (m + 2 - k)
        (by omega)).le (ih (min k (m + 1)) (by omega)).le
      linarith

private lemma norm_matrixCommutator_le {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) :
    ‖matrixCommutator X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  rw [matrixCommutator_apply]
  have h := (norm_sub_le (X * Y) (Y * X)).trans (add_le_add (norm_mul_le X Y) (norm_mul_le Y X))
  linarith

private lemma norm_cayleyMagnusTerm_le_boundConst {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) :
    ∀ {m : ℕ} (_ : 1 ≤ m) {M t : ℝ} (_ : 0 ≤ M) (_ : ∀ ξ ∈ Set.uIcc 0 t, ‖A ξ‖ ≤ M),
      ‖cayleyMagnusTerm A m t‖ ≤ cayleyMagnusBoundConst m * (M * |t|) ^ m := fun {m} => by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm M t hM hbound
    have ih_le : ∀ k < m, 1 ≤ k → ∀ ξ ∈ Set.uIoc 0 t, ‖cayleyMagnusTerm A k ξ‖ ≤
        cayleyMagnusBoundConst k * (M * |t|) ^ k := fun k hkm hk1 ξ hξ => by
      have hsub := uIcc_zero_subset_and_abs_le (Set.uIoc_subset_uIcc hξ)
      exact (ih k hkm hk1 hM (fun τ hτ => hbound τ (hsub.1 hτ))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hsub.2 hM) k) (cayleyMagnusBoundConst_pos k).le)
    rcases m with _ | _ | _ | m
    · omega
    · rw [cayleyMagnusTerm_one, cayleyMagnusBoundConst]
      simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (f := A) (a := 0)
        (b := t) (C := M) (fun ξ hξ => hbound ξ (Set.uIoc_subset_uIcc hξ))
    · rw [cayleyMagnusTerm_two, cayleyMagnusBoundConst, norm_smul,
        show ‖-(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num]
      have hconst : ∀ ξ ∈ Set.uIoc 0 t, ‖matrixCommutator (cayleyMagnusTerm A 1 ξ) (A ξ)‖ ≤
          2 * M ^ 2 * |t| := fun ξ hξ => by
        have h1 := ih_le 1 (by omega) (le_refl 1) ξ hξ
        rw [cayleyMagnusBoundConst, one_mul, pow_one] at h1
        have := mul_le_mul h1 (hbound ξ (Set.uIoc_subset_uIcc hξ)) (norm_nonneg _) (by positivity)
        have := norm_matrixCommutator_le (cayleyMagnusTerm A 1 ξ) (A ξ)
        linarith
      have := intervalIntegral.norm_integral_le_of_norm_le_const hconst
      rw [sub_zero] at this
      linarith
    · rw [cayleyMagnusTerm_add_three, cayleyMagnusBoundConst]
      have hsum_bound :
          (∑ k ∈ Finset.Icc 1 (m + 1),
            cayleyMagnusBoundConst (m + 2 - k) * cayleyMagnusBoundConst (min k (m + 1))) =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            cayleyMagnusBoundConst (m + 2 - k) * cayleyMagnusBoundConst k :=
        Finset.sum_congr rfl fun k hk => by rw [Nat.min_eq_left (Finset.mem_Icc.mp hk).2]
      rw [hsum_bound]
      have hterm1 : ‖-(2⁻¹ : ℂ) • ∫ ξ in (0 : ℝ)..t,
          matrixCommutator (cayleyMagnusTerm A (m + 2) ξ) (A ξ)‖ ≤
          cayleyMagnusBoundConst (m + 2) * (M * |t|) ^ (m + 3) := by
        rw [norm_smul, show ‖-(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num]
        have hconst : ∀ ξ ∈ Set.uIoc 0 t,
            ‖matrixCommutator (cayleyMagnusTerm A (m + 2) ξ) (A ξ)‖ ≤
            2 * (cayleyMagnusBoundConst (m + 2) * (M * |t|) ^ (m + 2)) * M := fun ξ hξ => by
          have := (cayleyMagnusBoundConst_pos (m + 2)).le
          have := mul_le_mul (ih_le (m + 2) (by omega) (by omega) ξ hξ)
            (hbound ξ (Set.uIoc_subset_uIcc hξ)) (norm_nonneg _) (by positivity)
          have := norm_matrixCommutator_le (cayleyMagnusTerm A (m + 2) ξ) (A ξ)
          linarith
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hconst
        rw [sub_zero] at hint
        have : (2⁻¹ : ℝ) * (2 * (cayleyMagnusBoundConst (m + 2) * (M * |t|) ^ (m + 2)) * M * |t|)
            = cayleyMagnusBoundConst (m + 2) * (M * |t|) ^ (m + 3) := by rw [pow_succ]; ring
        linarith
      have hterm2 : ‖(4⁻¹ : ℂ) • ∑ k ∈ Finset.Icc 1 (m + 1), ∫ ξ in (0 : ℝ)..t,
          cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ‖ ≤
          (4⁻¹ : ℝ) * (∑ k ∈ Finset.Icc 1 (m + 1), cayleyMagnusBoundConst (m + 2 - k) *
            cayleyMagnusBoundConst k * (M * |t|) ^ (m + 3)) := by
        rw [norm_smul, show ‖(4⁻¹ : ℂ)‖ = (4⁻¹ : ℝ) by norm_num]
        refine mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)) (by positivity)
        rw [Finset.mem_Icc] at hk
        have hconst : ∀ ξ ∈ Set.uIoc 0 t,
            ‖cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ‖ ≤
            (cayleyMagnusBoundConst (m + 2 - k) * (M * |t|) ^ (m + 2 - k) * M) *
            (cayleyMagnusBoundConst k * (M * |t|) ^ k) := fun ξ hξ => by
          have := (cayleyMagnusBoundConst_pos (m + 2 - k)).le
          have := (cayleyMagnusBoundConst_pos k).le
          exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))).trans (mul_le_mul (mul_le_mul (ih_le (m + 2 - k) (by omega)
            (by omega) ξ hξ) (hbound ξ (Set.uIoc_subset_uIcc hξ)) (norm_nonneg _) (by positivity))
            (ih_le k (by omega) hk.1 ξ hξ) (norm_nonneg _) (by positivity))
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hconst
        rw [sub_zero] at hint
        refine hint.trans (le_of_eq ?_)
        have hexp : (M * |t|) ^ (m + 2 - k) * (M * |t|) ^ k * (M * |t|) = (M * |t|) ^ (m + 3) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), ← pow_succ]
        linear_combination cayleyMagnusBoundConst (m + 2 - k) * cayleyMagnusBoundConst k * hexp
      rw [← Finset.sum_mul] at hterm2
      exact (norm_sub_le _ _).trans (by linarith)

/-- Recursive norm bound for $\Omega_m(t)$ ($m \ge 1$, `main_arxiv.tex:336, 355–362`). -/
theorem norm_cayleyMagnusTerm_le {n : Type*} [Fintype n] (m : ℕ) (hm : 1 ≤ m) :
    ∃ C_m > 0, ∀ (A : ℝ → Matrix n n ℂ) (M t : ℝ),
      0 ≤ M → (∀ ξ ∈ Set.uIcc 0 t, ‖A ξ‖ ≤ M) →
      ‖cayleyMagnusTerm A m t‖ ≤ C_m * (M * |t|) ^ m :=
  ⟨cayleyMagnusBoundConst m, cayleyMagnusBoundConst_pos m, fun A _ _ hM hbound =>
    norm_cayleyMagnusTerm_le_boundConst A hm hM hbound⟩

/-- Asymptotic order $\Omega_m(t) = O(t^m)$ as $t \to 0$ (`main_arxiv.tex:336, 378–388`). -/
theorem cayleyMagnusTerm_isBigO {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ} (hA : Continuous A)
    (m : ℕ) : cayleyMagnusTerm A m =O[nhds 0] fun t : ℝ => t ^ m := by
  rcases m with _ | m
  · rw [funext (cayleyMagnusTerm_zero A)]; exact isBigO_zero _ _
  · rcases exists_norm_le_near_zero_of_isBigO_pow (isBigO_continuousAt_zero hA.continuousAt) with
      ⟨M, hM, r, hr, _, hb⟩
    refine isBigO_pow_of_norm_le_near_zero (cayleyMagnusBoundConst (m + 1) * M ^ (m + 1)) hr
      fun t ht => ?_
    have h := norm_cayleyMagnusTerm_le_boundConst A (by omega : 1 ≤ m + 1) hM.le fun ξ hξ => by
      simpa using hb ξ ((uIcc_zero_subset_and_abs_le hξ).2.trans ht)
    rwa [mul_pow, ← mul_assoc] at h

/-! ### Lemma 2.2 and Remark 2: Order-$p$ Truncation of the Cayley–Magnus Series -/

/-- Step identity for the truncated Cayley–Magnus sum
$\Omega_{[p+1]} = \Omega_{[p]} + \Omega_{p+1}$. -/
theorem cayleyMagnusTrunc_succ {n : Type*} [Fintype n] (A : ℝ → Matrix n n ℂ) (p : ℕ) (t : ℝ) :
    cayleyMagnusTrunc A (p + 1) t = cayleyMagnusTrunc A p t + cayleyMagnusTerm A (p + 1) t := by
  simp_rw [cayleyMagnusTrunc_def]
  rw [Finset.sum_Icc_succ_top (by omega)]

private lemma continuous_cayleyOdeRhs {n : Type*} [Fintype n] {A Ω : ℝ → Matrix n n ℂ}
    (hA : Continuous A) (hΩ : Continuous Ω) :
    Continuous (fun ξ : ℝ => cayleyOdeRhs (A ξ) (Ω ξ)) := by
  simp_rw [cayleyOdeRhs_def, matrixCommutator_apply]
  exact (hA.sub (((hΩ.mul hA).sub (hA.mul hΩ)).const_smul (2⁻¹ : ℂ))).sub
    (((hΩ.mul hA).mul hΩ).const_smul (4⁻¹ : ℂ))

private lemma cayleyMagnusTrunc_picard_defect_step {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) (p : ℕ) (t : ℝ) :
    (cayleyMagnusTrunc A (p + 1) t - ∫ ξ in (0 : ℝ)..t,
        cayleyOdeRhs (A ξ) (cayleyMagnusTrunc A (p + 1) ξ)) -
      (cayleyMagnusTrunc A p t - ∫ ξ in (0 : ℝ)..t,
        cayleyOdeRhs (A ξ) (cayleyMagnusTrunc A p ξ)) =
      cayleyMagnusTerm A (p + 1) t +
      (2⁻¹ : ℂ) • (∫ ξ in (0 : ℝ)..t,
        matrixCommutator (cayleyMagnusTerm A (p + 1) ξ) (A ξ)) +
      (4⁻¹ : ℂ) • ∑ k ∈ Finset.Icc 1 p, (∫ ξ in (0 : ℝ)..t,
        cayleyMagnusTerm A (p + 1) ξ * A ξ * cayleyMagnusTerm A k ξ) +
      (4⁻¹ : ℂ) • ∑ j ∈ Finset.Icc 1 p, (∫ ξ in (0 : ℝ)..t,
        cayleyMagnusTerm A j ξ * A ξ * cayleyMagnusTerm A (p + 1) ξ) +
      (4⁻¹ : ℂ) • (∫ ξ in (0 : ℝ)..t,
        cayleyMagnusTerm A (p + 1) ξ * A ξ * cayleyMagnusTerm A (p + 1) ξ) := by
  have hI : ∀ {f : ℝ → Matrix n n ℂ}, Continuous f → IntervalIntegrable f volume 0 t :=
    fun hf => hf.intervalIntegrable 0 t
  have hT := continuous_cayleyMagnusTerm hA
  have hc := hT (p + 1)
  have hsub_int := (intervalIntegral.integral_sub
    (hI (continuous_cayleyOdeRhs hA (continuous_cayleyMagnusTrunc hA (p + 1))))
    (hI (continuous_cayleyOdeRhs hA (continuous_cayleyMagnusTrunc hA p)))).symm
  have hdiff : ∀ ξ : ℝ,
      cayleyOdeRhs (A ξ) (cayleyMagnusTrunc A (p + 1) ξ) -
        cayleyOdeRhs (A ξ) (cayleyMagnusTrunc A p ξ) =
      -((2⁻¹ : ℂ) • matrixCommutator (cayleyMagnusTerm A (p + 1) ξ) (A ξ) +
        (4⁻¹ : ℂ) • (∑ k ∈ Finset.Icc 1 p,
          cayleyMagnusTerm A (p + 1) ξ * A ξ * cayleyMagnusTerm A k ξ) +
        (4⁻¹ : ℂ) • (∑ j ∈ Finset.Icc 1 p,
          cayleyMagnusTerm A j ξ * A ξ * cayleyMagnusTerm A (p + 1) ξ) +
        (4⁻¹ : ℂ) • (cayleyMagnusTerm A (p + 1) ξ * A ξ * cayleyMagnusTerm A (p + 1) ξ)) :=
    fun ξ => by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← cayleyMagnusTrunc_def,
        cayleyOdeRhs_def, cayleyOdeRhs_def, cayleyMagnusTrunc_succ]
      simp only [matrixCommutator_apply, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
      abel
  have hc_sum1 : ∀ k ∈ Finset.Icc 1 p, IntervalIntegrable (fun ξ => cayleyMagnusTerm A (p + 1) ξ *
      A ξ * cayleyMagnusTerm A k ξ) volume 0 t := fun k _ => hI ((hc.mul hA).mul (hT k))
  have hc_sum2 : ∀ j ∈ Finset.Icc 1 p, IntervalIntegrable
      (fun ξ => cayleyMagnusTerm A j ξ * A ξ * cayleyMagnusTerm A (p + 1) ξ) volume 0 t :=
    fun j _ => hI (((hT j).mul hA).mul hc)
  have hc_comm : IntervalIntegrable (fun ξ => (2⁻¹ : ℂ) • matrixCommutator
      (cayleyMagnusTerm A (p + 1) ξ) (A ξ)) volume 0 t :=
    hI ((continuous_comm hc hA).const_smul (2⁻¹ : ℂ))
  have hs1 : IntervalIntegrable (fun ξ => (4⁻¹ : ℂ) • ∑ k ∈ Finset.Icc 1 p,
      cayleyMagnusTerm A (p + 1) ξ * A ξ * cayleyMagnusTerm A k ξ) volume 0 t :=
    hI ((continuous_finset_sum _ fun k _ => (hc.mul hA).mul (hT k)).const_smul (4⁻¹ : ℂ))
  have hs2 : IntervalIntegrable (fun ξ => (4⁻¹ : ℂ) • ∑ j ∈ Finset.Icc 1 p,
      cayleyMagnusTerm A j ξ * A ξ * cayleyMagnusTerm A (p + 1) ξ) volume 0 t :=
    hI ((continuous_finset_sum _ fun j _ => ((hT j).mul hA).mul hc).const_smul (4⁻¹ : ℂ))
  have hd : IntervalIntegrable (fun ξ => (4⁻¹ : ℂ) •
      (cayleyMagnusTerm A (p + 1) ξ * A ξ * cayleyMagnusTerm A (p + 1) ξ)) volume 0 t :=
    hI (((hc.mul hA).mul hc).const_smul (4⁻¹ : ℂ))
  rw [sub_sub_sub_comm, hsub_int, cayleyMagnusTrunc_succ, add_sub_cancel_left]
  simp_rw [hdiff, intervalIntegral.integral_neg, sub_neg_eq_add]
  rw [intervalIntegral.integral_add ((hc_comm.add hs1).add hs2) hd,
    intervalIntegral.integral_add (hc_comm.add hs1) hs2,
    intervalIntegral.integral_add hc_comm hs1, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul, intervalIntegral.integral_smul, intervalIntegral.integral_smul,
    intervalIntegral.integral_finsetSum hc_sum1, intervalIntegral.integral_finsetSum hc_sum2]
  abel

/-- Exact formula for the Picard integral defect of the order-$p$ truncated Cayley–Magnus expansion
$\Omega_{[p]}(t)$ for $p \ge 1$ (`main_arxiv.tex:341–362, 378–388`). -/
theorem cayleyMagnusTrunc_picard_defect_eq {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℂ}
    (hA : Continuous A) (p : ℕ) (hp : 1 ≤ p) (t : ℝ) :
    cayleyMagnusTrunc A p t - (∫ ξ in (0 : ℝ)..t, cayleyOdeRhs (A ξ) (cayleyMagnusTrunc A p ξ)) =
      (2⁻¹ : ℂ) • (∫ ξ in (0 : ℝ)..t, matrixCommutator (cayleyMagnusTerm A p ξ) (A ξ)) +
      (4⁻¹ : ℂ) • ∑ jk ∈ (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun jk => p ≤ jk.1 + jk.2),
        ∫ ξ in (0 : ℝ)..t, cayleyMagnusTerm A jk.1 ξ * A ξ * cayleyMagnusTerm A jk.2 ξ := by
  induction p with
  | zero => omega
  | succ p ih =>
    rcases p with _ | p
    · have hstep := cayleyMagnusTrunc_picard_defect_step hA 0 t
      have h0 : cayleyMagnusTrunc A 0 = fun _ => 0 := by ext s; simp [cayleyMagnusTrunc_def]
      rw [show cayleyMagnusTrunc A 0 t - ∫ ξ in (0 : ℝ)..t, cayleyOdeRhs (A ξ)
          (cayleyMagnusTrunc A 0 ξ) = -cayleyMagnusTerm A 1 t by
          simp [h0, cayleyOdeRhs_def, cayleyMagnusTerm_one], sub_neg_eq_add] at hstep
      rw [eq_sub_of_add_eq hstep,
        show (Finset.Icc 1 1 ×ˢ Finset.Icc 1 1).filter (fun jk => 1 ≤ jk.1 + jk.2) = {(1, 1)}
          by decide,
        show Finset.Icc 1 0 = ∅ by decide]
      simp only [Nat.zero_add, Finset.sum_empty, smul_zero, add_zero, Finset.sum_singleton]
      abel
    · rw [eq_add_of_sub_eq (cayleyMagnusTrunc_picard_defect_step hA (p + 1) t), ih (by omega)]
      rcases p with _ | m
      · rw [cayleyMagnusTerm_two,
          show (Finset.Icc 1 1 ×ˢ Finset.Icc 1 1).filter (fun jk => 1 ≤ jk.1 + jk.2) = {(1, 1)}
            by decide,
          show (Finset.Icc 1 2 ×ˢ Finset.Icc 1 2).filter (fun jk => 2 ≤ jk.1 + jk.2) =
            {(1, 1), (2, 1), (1, 2), (2, 2)} by decide, Finset.Icc_self]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, and_false, false_and, or_self, not_false_eq_true,
          Finset.sum_singleton, smul_add, neg_smul]
        abel
      · rw [cayleyMagnusTerm_add_three]
        let F := fun j k : ℕ => ∫ ξ in (0 : ℝ)..t,
          cayleyMagnusTerm A j ξ * A ξ * cayleyMagnusTerm A k ξ
        let S2 := (Finset.Icc 1 (m + 2) ×ˢ Finset.Icc 1 (m + 2)).filter
          (fun jk => m + 3 ≤ jk.1 + jk.2)
        let D2 := (Finset.Icc 1 (m + 2) ×ˢ Finset.Icc 1 (m + 2)).filter
          (fun jk => jk.1 + jk.2 = m + 2)
        let R := ({m + 3} : Finset ℕ) ×ˢ Finset.Icc 1 (m + 2)
        let C := Finset.Icc 1 (m + 2) ×ˢ ({m + 3} : Finset ℕ)
        let P := ({(m + 3, m + 3)} : Finset (ℕ × ℕ))
        have hquad :
            (∑ jk ∈ (Finset.Icc 1 (m + 2) ×ˢ Finset.Icc 1 (m + 2)).filter
              (fun jk => m + 2 ≤ jk.1 + jk.2), F jk.1 jk.2) -
            (∑ k ∈ Finset.Icc 1 (m + 1), F (m + 2 - k) k) +
            (∑ k ∈ Finset.Icc 1 (m + 2), F (m + 3) k) +
            (∑ j ∈ Finset.Icc 1 (m + 2), F j (m + 3)) + F (m + 3) (m + 3) =
            ∑ jk ∈ (Finset.Icc 1 (m + 3) ×ˢ Finset.Icc 1 (m + 3)).filter
              (fun jk => m + 3 ≤ jk.1 + jk.2), F jk.1 jk.2 := by
          have hdiag : (∑ k ∈ Finset.Icc 1 (m + 1), F (m + 2 - k) k) = ∑ jk ∈ D2, F jk.1 jk.2 := by
            refine Finset.sum_bij' (fun k _ => (m + 2 - k, k)) (fun jk _ => jk.2)
              ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
            · intro k hk
              simp only [D2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hk ⊢
              omega
            · intro jk hjk
              simp only [D2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hjk ⊢
              omega
            · intro jk hjk
              simp only [D2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hjk
              ext <;> dsimp; omega
          have hsplit1 :
              (∑ jk ∈ (Finset.Icc 1 (m + 2) ×ˢ Finset.Icc 1 (m + 2)).filter
                (fun jk => m + 2 ≤ jk.1 + jk.2), F jk.1 jk.2) =
              (∑ jk ∈ S2, F jk.1 jk.2) + ∑ jk ∈ D2, F jk.1 jk.2 := by
            rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun ⟨j, k⟩ _ h1 h2 => by omega)]
            congr 1
            ext ⟨j, k⟩
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_Icc]
            omega
          have hdisj1 : Disjoint S2 R := Finset.disjoint_left.mpr fun ⟨j, k⟩ h1 h2 => by
            simp only [S2, R, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_singleton] at h1 h2
            omega
          have hdisj2 : Disjoint (S2 ∪ R) C := Finset.disjoint_left.mpr fun ⟨j, k⟩ h1 h2 => by
            simp only [S2, R, C, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
              Finset.mem_Icc, Finset.mem_singleton] at h1 h2
            omega
          have hdisj3 : Disjoint (S2 ∪ R ∪ C) P := Finset.disjoint_left.mpr fun ⟨j, k⟩ h1 h2 => by
            simp only [S2, R, C, P, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
              Finset.mem_Icc, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
            omega
          rw [hdiag, hsplit1, add_sub_cancel_right,
            show (∑ k ∈ Finset.Icc 1 (m + 2), F (m + 3) k) = ∑ jk ∈ R, F jk.1 jk.2 by simp [R],
            show (∑ j ∈ Finset.Icc 1 (m + 2), F j (m + 3)) = ∑ jk ∈ C, F jk.1 jk.2 by simp [C],
            show F (m + 3) (m + 3) = ∑ jk ∈ P, F jk.1 jk.2 by simp [P],
            ← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, ← Finset.sum_union hdisj3]
          congr 1
          ext ⟨j, k⟩
          simp only [S2, R, C, P, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, Finset.mem_singleton, Prod.mk.injEq]
          omega
        rw [← hquad]
        simp only [F, smul_add, smul_sub, neg_smul]
        abel

/-- **Lemma 2.2 (Picard defect form)** (`eq:Cayley-truncate-expension`,
`main_arxiv.tex:378–388`). -/
theorem lemma_two_cayleyMagnusTrunc_picard_defect_isBigO {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℂ} (hA : Continuous A) (p : ℕ) :
    (fun t : ℝ => cayleyMagnusTrunc A p t -
      ∫ ξ in (0 : ℝ)..t, cayleyOdeRhs (A ξ) (cayleyMagnusTrunc A p ξ)) =O[nhds 0]
      fun t : ℝ => t ^ (p + 1) := by
  have hA0 : A =O[nhds 0] fun t : ℝ => t ^ 0 := isBigO_continuousAt_zero hA.continuousAt
  rcases p with _ | p
  · rw [show (fun t : ℝ => cayleyMagnusTrunc A 0 t - ∫ ξ in (0 : ℝ)..t, cayleyOdeRhs (A ξ)
        (cayleyMagnusTrunc A 0 ξ)) = fun t : ℝ => -cayleyMagnusTerm A 1 t by
      ext t; simp [cayleyMagnusTrunc_def, cayleyOdeRhs_def, cayleyMagnusTerm_one]]
    exact (cayleyMagnusTerm_isBigO hA 1).neg_left
  · rw [funext (cayleyMagnusTrunc_picard_defect_eq hA (p + 1) (by omega))]
    have hcomm := isBigO_matrixCommutator_pow (cayleyMagnusTerm_isBigO hA (p + 1)) hA0
    rw [add_zero] at hcomm
    refine ((isBigO_intervalIntegral_pow hcomm).const_smul_left (2⁻¹ : ℂ)).add
      ((isBigO_finset_sum fun jk hjk => ?_).const_smul_left (4⁻¹ : ℂ))
    have hp1 := isBigO_matrix_mul_pow (cayleyMagnusTerm_isBigO hA jk.1) hA0
    rw [add_zero] at hp1
    exact isBigO_intervalIntegral_pow (isBigO_pow_le (Finset.mem_filter.mp hjk).2
      (isBigO_matrix_mul_pow hp1 (cayleyMagnusTerm_isBigO hA jk.2)))

/-- **Lemma 2.2 (local neighborhood form)** (`eq:Cayley-truncate-expension`,
`main_arxiv.tex:378–388`): if $\Omega$ is continuous on $[-r, r]$ ($r > 0$) and satisfies the
Cayley integral equation $\Omega(t) = \int_0^t \mathrm{cayleyOdeRhs}(A(\xi), \Omega(\xi))\,d\xi$
for all $|t| \le r$, then truncating the Cayley–Magnus expansion at order $p$ yields
$\Omega(t) - \Omega_{[p]}(t) = O(t^{p+1})$ as $t \to 0$. -/
theorem lemma_two_cayleyMagnusTrunc_isBigO_local {n : Type*} [Fintype n] {A Ω : ℝ → Matrix n n ℂ}
    (hA : Continuous A) {r : ℝ} (hr : 0 < r)
    (hΩ_cont : ContinuousOn Ω (Set.Icc (-r) r))
    (hΩ : ∀ t : ℝ, |t| ≤ r → Ω t = ∫ ξ in (0 : ℝ)..t, cayleyOdeRhs (A ξ) (Ω ξ)) (p : ℕ) :
    (fun t : ℝ => Ω t - cayleyMagnusTrunc A p t) =O[nhds 0] fun t : ℝ => t ^ (p + 1) := by
  have hD := lemma_two_cayleyMagnusTrunc_picard_defect_isBigO hA p
  have hA0 := isBigO_continuousAt_zero hA.continuousAt
  have hΩ_at : ContinuousAt Ω 0 :=
    hΩ_cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hΩ0 := isBigO_continuousAt_zero hΩ_at
  have hSp0 := isBigO_continuousAt_zero (continuous_cayleyMagnusTrunc hA p).continuousAt
  have hdiff_ev :
      (fun t : ℝ => Ω t - cayleyMagnusTrunc A p t) =ᶠ[nhds 0] fun t : ℝ =>
        (∫ ξ in (0 : ℝ)..t,
          (-(2⁻¹ : ℂ) • matrixCommutator (Ω ξ - cayleyMagnusTrunc A p ξ) (A ξ) -
            (4⁻¹ : ℂ) • ((Ω ξ - cayleyMagnusTrunc A p ξ) * A ξ * Ω ξ +
              cayleyMagnusTrunc A p ξ * A ξ * (Ω ξ - cayleyMagnusTrunc A p ξ)))) -
        (cayleyMagnusTrunc A p t -
          ∫ ξ in (0 : ℝ)..t, cayleyOdeRhs (A ξ) (cayleyMagnusTrunc A p ξ)) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr] with t ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
    have hpt : ∀ ξ : ℝ,
        cayleyOdeRhs (A ξ) (Ω ξ) - cayleyOdeRhs (A ξ) (cayleyMagnusTrunc A p ξ) =
        -(2⁻¹ : ℂ) • matrixCommutator (Ω ξ - cayleyMagnusTrunc A p ξ) (A ξ) -
        (4⁻¹ : ℂ) • ((Ω ξ - cayleyMagnusTrunc A p ξ) * A ξ * Ω ξ +
          cayleyMagnusTrunc A p ξ * A ξ * (Ω ξ - cayleyMagnusTrunc A p ξ)) := fun ξ => by
      rw [cayleyOdeRhs_def, cayleyOdeRhs_def]
      simp only [matrixCommutator_apply, Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_add,
        neg_smul]
      abel
    have hsub : Set.uIcc 0 t ⊆ Set.Icc (-r) r := fun ξ hξ => by
      have habs := (uIcc_zero_subset_and_abs_le hξ).2.trans ht
      exact abs_le.mp habs
    have hΩ_uIcc : ContinuousOn Ω (Set.uIcc 0 t) := hΩ_cont.mono hsub
    have hA_uIcc : ContinuousOn A (Set.uIcc 0 t) := hA.continuousOn
    have hRhs_cont : ContinuousOn (fun ξ => cayleyOdeRhs (A ξ) (Ω ξ)) (Set.uIcc 0 t) := by
      simp_rw [cayleyOdeRhs_def, matrixCommutator_apply]
      exact (hA_uIcc.sub (((hΩ_uIcc.mul hA_uIcc).sub (hA_uIcc.mul hΩ_uIcc)).const_smul
        (2⁻¹ : ℂ))).sub (((hΩ_uIcc.mul hA_uIcc).mul hΩ_uIcc).const_smul (4⁻¹ : ℂ))
    rw [← funext hpt, intervalIntegral.integral_sub (hRhs_cont.intervalIntegrable)
      ((continuous_cayleyOdeRhs hA (continuous_cayleyMagnusTrunc hA p)).intervalIntegrable 0 t),
      ← hΩ t ht]
    abel
  have hboot : ∀ k ≤ p + 1,
      (fun t : ℝ => Ω t - cayleyMagnusTrunc A p t) =O[nhds 0] fun t : ℝ => t ^ k := fun k => by
    induction k with
    | zero => intro _; exact hΩ0.sub hSp0
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have h1 := (isBigO_matrixCommutator_pow ihk hA0).const_smul_left (-(2⁻¹ : ℂ))
      have h2 := isBigO_matrix_mul_pow (isBigO_matrix_mul_pow ihk hA0) hΩ0
      have h3 := isBigO_matrix_mul_pow (isBigO_matrix_mul_pow hSp0 hA0) ihk
      rw [add_zero] at h1
      rw [add_zero, add_zero] at h2
      rw [zero_add, zero_add] at h3
      exact ((isBigO_intervalIntegral_pow (h1.sub ((h2.add h3).const_smul_left (4⁻¹ : ℂ)))).sub
        (isBigO_pow_le hk hD)).congr' hdiff_ev.symm EventuallyEq.rfl
  exact hboot (p + 1) (le_refl _)

/-- **Lemma 2.2** (`eq:Cayley-truncate-expension`, `main_arxiv.tex:378–388`): truncating the
Cayley–Magnus expansion at order $p$ yields $\Omega(t) - \Omega_{[p]}(t) = O(t^{p+1})$. -/
theorem lemma_two_cayleyMagnusTrunc_isBigO {n : Type*} [Fintype n] {A Ω : ℝ → Matrix n n ℂ}
    (hA : Continuous A) (hΩ_cont : Continuous Ω)
    (hΩ : ∀ t : ℝ, Ω t = ∫ ξ in (0 : ℝ)..t, cayleyOdeRhs (A ξ) (Ω ξ)) (p : ℕ) :
    (fun t : ℝ => Ω t - cayleyMagnusTrunc A p t) =O[nhds 0] fun t : ℝ => t ^ (p + 1) :=
  lemma_two_cayleyMagnusTrunc_isBigO_local hA zero_lt_one hΩ_cont.continuousOn
    (fun t _ => hΩ t) p

private lemma cayleyTransform_sub_cayleyTransform {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : IsUnit (1 - (2⁻¹ : ℂ) • A).det)
    (hB : IsUnit (1 - (2⁻¹ : ℂ) • B).det) :
    cayleyTransform A - cayleyTransform B =
      (1 - (2⁻¹ : ℂ) • A)⁻¹ * (A - B) * (1 - (2⁻¹ : ℂ) • B)⁻¹ := by
  let U : Matrix n n ℂ := 1 - (2⁻¹ : ℂ) • A
  let V : Matrix n n ℂ := 1 - (2⁻¹ : ℂ) • B
  have hCay : ∀ (X : Matrix n n ℂ), IsUnit (1 - (2⁻¹ : ℂ) • X).det →
      cayleyTransform X = (2 : ℂ) • (1 - (2⁻¹ : ℂ) • X)⁻¹ - 1 := fun X hX => by
    rw [cayleyTransform_def, show (1 : Matrix n n ℂ) + (2⁻¹ : ℂ) • X = (2 : ℂ) • 1 - (1 - (2⁻¹ : ℂ)
      • X) by ext i j; simp; ring,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hX]
  have hUV : U⁻¹ - V⁻¹ = U⁻¹ * ((2⁻¹ : ℂ) • (A - B)) * V⁻¹ := by
    calc U⁻¹ - V⁻¹ = U⁻¹ * (V * V⁻¹) - (U⁻¹ * U) * V⁻¹ := by
          rw [Matrix.mul_nonsing_inv V hB, Matrix.nonsing_inv_mul U hA, Matrix.mul_one,
            Matrix.one_mul]
      _ = U⁻¹ * (V - U) * V⁻¹ := by simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = U⁻¹ * ((2⁻¹ : ℂ) • (A - B)) * V⁻¹ := by
          rw [show V - U = (2⁻¹ : ℂ) • (A - B) by ext i j; simp [U, V]; ring]
  rw [hCay A hA, hCay B hB, sub_sub_sub_cancel_right, ← smul_sub, hUV, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  norm_num [U, V]

private lemma isUnit_det_and_norm_inv_one_sub_half_smul_le {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) :
    IsUnit (1 - (2⁻¹ : ℂ) • X).det ∧ ‖(1 - (2⁻¹ : ℂ) • X)⁻¹‖ ≤ 2 * ‖(1 : Matrix n n ℂ)‖ := by
  have hlt : ‖(2⁻¹ : ℂ) • X‖ < 1 := by
    rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num]; linarith
  have hdet : IsUnit (1 - (2⁻¹ : ℂ) • X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hlt)
  refine ⟨hdet, ?_⟩
  let U : Matrix n n ℂ := 1 - (2⁻¹ : ℂ) • X
  have hid : U⁻¹ = 1 + U⁻¹ * ((2⁻¹ : ℂ) • X) := by
    calc U⁻¹ = U⁻¹ * (U + (2⁻¹ : ℂ) • X) := by simp [U]
      _ = 1 + U⁻¹ * ((2⁻¹ : ℂ) • X) := by rw [Matrix.mul_add, Matrix.nonsing_inv_mul U hdet]
  have hnorm : ‖U⁻¹‖ ≤ ‖(1 : Matrix n n ℂ)‖ + (2⁻¹ : ℝ) * ‖U⁻¹‖ := by
    calc ‖U⁻¹‖ = ‖(1 : Matrix n n ℂ) + U⁻¹ * ((2⁻¹ : ℂ) • X)‖ := by rw [← hid]
      _ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖U⁻¹‖ * ‖(2⁻¹ : ℂ) • X‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
      _ ≤ ‖(1 : Matrix n n ℂ)‖ + (2⁻¹ : ℝ) * ‖U⁻¹‖ := by
          rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num]
          have := mul_le_mul_of_nonneg_left (by linarith : (2⁻¹ : ℝ) * ‖X‖ ≤ 2⁻¹) (norm_nonneg U⁻¹)
          linarith
  dsimp only [U] at hnorm
  linarith

/-- **Remark 2** (`main_arxiv.tex:390–392`): $\Omega(t) - \Omega_{\mathrm{approx}}(t) = O(t^{p+1})$
induces $\mathrm{Cay}(\Omega(t)) Y_0 - \mathrm{Cay}(\Omega_{\mathrm{approx}}(t)) Y_0 = O(t^{p+1})$.
-/
theorem remark_two_cayley_approx_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    {Ω Ω_approx : ℝ → Matrix n n ℂ} {p : ℕ} (Y₀ : Matrix n n ℂ) (hΩ0 : Ω 0 = 0)
    (hΩ_cont : ContinuousAt Ω 0)
    (h_approx : (fun t : ℝ => Ω t - Ω_approx t) =O[nhds 0] fun t : ℝ => t ^ (p + 1)) :
    (fun t : ℝ => cayleyTransform (Ω t) * Y₀ - cayleyTransform (Ω_approx t) * Y₀) =O[nhds 0]
      fun t : ℝ => t ^ (p + 1) := by
  rcases exists_norm_le_near_zero_of_isBigO_pow (isBigO_pow_le (by omega : 1 ≤ p + 1) h_approx)
    with ⟨C₁, hC₁, r₁, hr₁, _, hb₁⟩
  rcases exists_norm_le_near_zero_of_isBigO_pow h_approx with ⟨C_p, _, r_p, hr_p, _, hb_p⟩
  have hmem : {y : ℝ | y < (2⁻¹ : ℝ)} ∈ nhds (‖Ω 0‖) := by
    rw [hΩ0, norm_zero]; exact Iio_mem_nhds (by norm_num)
  rcases Metric.eventually_nhds_iff.mp (hΩ_cont.norm hmem) with ⟨ε, hε, hball⟩
  let r : ℝ := min (min r₁ r_p) (min (ε / 2) ((2 * C₁)⁻¹))
  refine isBigO_pow_of_norm_le_near_zero ((2 * ‖(1 : Matrix n n ℂ)‖) ^ 2 * ‖Y₀‖ * C_p)
    (by dsimp [r]; positivity : 0 < r) fun t ht => ?_
  have hΩ_half : ‖Ω t‖ < (2⁻¹ : ℝ) := hball (by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (ht.trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hε))
  have hdiff_le : ‖Ω t - Ω_approx t‖ ≤ (2⁻¹ : ℝ) := by
    have h := hb₁ t (ht.trans ((min_le_left _ _).trans (min_le_left _ _)))
    rw [pow_one] at h
    have := mul_le_mul_of_nonneg_left (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))
      hC₁.le
    have : C₁ * (2 * C₁)⁻¹ = (2⁻¹ : ℝ) := by field_simp
    linarith
  have happrox_le : ‖Ω_approx t‖ ≤ 1 := by
    rw [show Ω_approx t = Ω t - (Ω t - Ω_approx t) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  rcases isUnit_det_and_norm_inv_one_sub_half_smul_le (by linarith : ‖Ω t‖ ≤ 1) with ⟨hdetU, hnormU⟩
  rcases isUnit_det_and_norm_inv_one_sub_half_smul_le happrox_le with ⟨hdetV, hnormV⟩
  rw [← Matrix.sub_mul, cayleyTransform_sub_cayleyTransform hdetU hdetV]
  calc ‖(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (Ω t - Ω_approx t) * (1 - (2⁻¹ : ℂ) • Ω_approx t)⁻¹ * Y₀‖
      ≤ ((‖(1 - (2⁻¹ : ℂ) • Ω t)⁻¹‖ * ‖Ω t - Ω_approx t‖) *
          ‖(1 - (2⁻¹ : ℂ) • Ω_approx t)⁻¹‖) * ‖Y₀‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ (((2 * ‖(1 : Matrix n n ℂ)‖) * (C_p * |t| ^ (p + 1))) *
          (2 * ‖(1 : Matrix n n ℂ)‖)) * ‖Y₀‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hnormU (hb_p t (ht.trans
          ((min_le_left _ _).trans (min_le_right _ _)))) (norm_nonneg _) (by positivity)) hnormV
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = ((2 * ‖(1 : Matrix n n ℂ)‖) ^ 2 * ‖Y₀‖ * C_p) * |t| ^ (p + 1) := by ring

end Papers.arxiv_2408_13043
