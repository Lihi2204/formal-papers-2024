module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Multivariate Mond-Pecaric
   Method with Applications to Hypercomplex Function Sobolev Embedding", arXiv:2405.17203,
   https://arxiv.org/abs/2405.17203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_17203.Defs

import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Ratio-Type Multivariate Mond--Pecaric Inequalities (`arXiv:2405.17203v2`)

Ratio-type upper and lower Loewner bounds for weighted positive-map functional calculus
evaluations and their power, logarithmic, and exponential specializations, together with
non-scalar non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `ratio_pos`: ratio upper and lower bounds for `g > 0` on `box m M`, proved via conjugation by
  `invSqrt G` and `CFC.sqrt G`.
- `ratio_neg`: ratio upper and lower bounds for `g < 0` on `box m M`, reduced to `ratio_pos` via
  `-g`.
- `ratio_power`, `ratio_log_pos`, `ratio_log_neg`, `ratio_exp`: specializations to powers, positive
  and negative logarithms, and exponentials of linear combinations of averaged operators.
- `ratio_nonvacuity_witness`: concrete non-scalar witness on `EuclideanSpace ℂ (Fin 2)` verifying
  that the hypotheses and conclusions of `ratio_pos` and `ratio_neg` hold jointly.
- `ratio_cor_nonvacuity_witness`: concrete non-scalar witness on `EuclideanSpace ℂ (Fin 2)`
  verifying joint satisfiability of `ratio_power`, `ratio_log_pos`, `ratio_log_neg`, and
  `ratio_exp`.

## Source correspondence

Formalizes Section 4 of `MultivariateMP_Linear_v2.tex`
(`arXiv:2405.17203v2`):
- `thm: 2.9` (Parts I and II): `ratio_pos`, `ratio_neg`, `ratio_nonvacuity_witness`.
- `cor: 2.11-14` (Parts I, II, II', and III): `ratio_power`, `ratio_log_pos`, `ratio_log_neg`,
  `ratio_exp`, `ratio_cor_nonvacuity_witness`.

Note: Includes pairwise commutativity (`hA_comm`, `hB_comm`) and strict positivity guards
(`hβ_pos` in `ratio_power` and `hlin_pos` in `ratio_log_pos` / `ratio_log_neg`); see
`README.md#formalization-notes` and `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2405_17203

section RatioTheorems

private lemma invSqrt_jointCfc_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {g : (Fin n → ℝ) → ℝ} {B : Fin n → (K →L[ℂ] K)}
    (hB_sa : ∀ i, IsSelfAdjoint (B i)) (hB_comm : ∀ i₁ i₂, Commute (B i₁) (B i₂))
    (hg_sp_cont : ContinuousOn g (CStarAlgebra.jointSpectrum B))
    (hg_sp_pos : ∀ x ∈ CStarAlgebra.jointSpectrum B, 0 < g x) :
    ContinuousLinearMap.invSqrt (CStarAlgebra.jointCfc g B) =
      CStarAlgebra.jointCfc (fun x ↦ (Real.sqrt (g x))⁻¹) B := by
  rw [ContinuousLinearMap.invSqrt_def]
  refine CStarAlgebra.cfc_comp_jointCfc hB_sa hB_comm hg_sp_cont ?_
  refine Real.continuous_sqrt.continuousOn.inv₀ ?_
  rintro t ⟨x, hx, rfl⟩
  exact (Real.sqrt_pos.mpr (hg_sp_pos x hx)).ne'

private lemma continuousOn_invSqrt_comp {n : ℕ} {g : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    (hg_cont : ContinuousOn g S) (hg_pos : ∀ x ∈ S, 0 < g x) :
    ContinuousOn (fun x ↦ (Real.sqrt (g x))⁻¹) S := by
  refine (Real.continuous_sqrt.continuousOn.comp hg_cont fun _ _ ↦ Set.mem_univ _).inv₀ ?_
  intro x hx
  exact (Real.sqrt_pos.mpr (hg_pos x hx)).ne'

private lemma inv_sqrt_mul_linear_mul_inv_sqrt {a b : ℝ} (hb : 0 < b) :
    (Real.sqrt b)⁻¹ * a * (Real.sqrt b)⁻¹ = a / b := by
  calc (Real.sqrt b)⁻¹ * a * (Real.sqrt b)⁻¹
      = a * ((Real.sqrt b)⁻¹ * (Real.sqrt b)⁻¹) := by ring
    _ = a * (Real.sqrt b * Real.sqrt b)⁻¹ := by rw [mul_inv]
    _ = a / b := by rw [Real.mul_self_sqrt hb.le, div_eq_mul_inv]

private lemma invSqrt_jointCfc_affine_conj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {n : ℕ} (c : Fin n → ℝ) (d : ℝ)
    {g : (Fin n → ℝ) → ℝ} {B : Fin n → (K →L[ℂ] K)} (hB_sa : ∀ i, IsSelfAdjoint (B i))
    (hB_comm : ∀ i₁ i₂, Commute (B i₁) (B i₂))
    (hg_sp_cont : ContinuousOn g (CStarAlgebra.jointSpectrum B))
    (hg_sp_pos : ∀ x ∈ CStarAlgebra.jointSpectrum B, 0 < g x) :
    ContinuousLinearMap.invSqrt (CStarAlgebra.jointCfc g B) *
        ((∑ i, c i • B i) + d • (1 : K →L[ℂ] K)) *
        ContinuousLinearMap.invSqrt (CStarAlgebra.jointCfc g B) =
      CStarAlgebra.jointCfc (fun x ↦ ((∑ i, c i * x i) + d) / g x) B := by
  have hlin_cont : ContinuousOn (fun x : Fin n → ℝ ↦ (∑ i, c i * x i) + d)
      (CStarAlgebra.jointSpectrum B) :=
    (continuousOn_linear_sum c _).add continuousOn_const
  have hinv_cont : ContinuousOn (fun x ↦ (Real.sqrt (g x))⁻¹)
      (CStarAlgebra.jointSpectrum B) :=
    continuousOn_invSqrt_comp hg_sp_cont hg_sp_pos
  have hmul_cont : ContinuousOn (fun x ↦ (Real.sqrt (g x))⁻¹ * ((∑ i, c i * x i) + d))
      (CStarAlgebra.jointSpectrum B) :=
    hinv_cont.mul hlin_cont
  rw [invSqrt_jointCfc_eq hB_sa hB_comm hg_sp_cont hg_sp_pos,
    ← jointCfc_affine_eval c d hB_sa hB_comm,
    ← CStarAlgebra.jointCfc_mul (f := fun x ↦ (Real.sqrt (g x))⁻¹)
      (g := fun x ↦ (∑ i, c i * x i) + d) hB_sa hB_comm hinv_cont hlin_cont,
    ← CStarAlgebra.jointCfc_mul (f := fun x ↦ (Real.sqrt (g x))⁻¹ * ((∑ i, c i * x i) + d))
      (g := fun x ↦ (Real.sqrt (g x))⁻¹) hB_sa hB_comm hmul_cont hinv_cont]
  refine CStarAlgebra.jointCfc_congr fun x hx ↦ ?_
  exact inv_sqrt_mul_linear_mul_inv_sqrt (hg_sp_pos x hx)

private lemma cfcSqrt_conj_invSqrt_conj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {G T : K →L[ℂ] K}
    (hG_pos : IsStrictlyPositive G) :
    CFC.sqrt G * (ContinuousLinearMap.invSqrt G * T * ContinuousLinearMap.invSqrt G) *
        CFC.sqrt G = T := by
  have h1 : CFC.sqrt G * ContinuousLinearMap.invSqrt G = 1 :=
    ContinuousLinearMap.cfcSqrt_comp_invSqrt hG_pos
  have h2 : ContinuousLinearMap.invSqrt G * CFC.sqrt G = 1 :=
    ContinuousLinearMap.invSqrt_comp_cfcSqrt hG_pos
  calc CFC.sqrt G * (ContinuousLinearMap.invSqrt G * T * ContinuousLinearMap.invSqrt G) *
        CFC.sqrt G
      = (CFC.sqrt G * ContinuousLinearMap.invSqrt G) * T *
          (ContinuousLinearMap.invSqrt G * CFC.sqrt G) := by simp only [mul_assoc]
    _ = 1 * T * 1 := by rw [h1, h2]
    _ = T := by rw [one_mul, mul_one]

private lemma cfcSqrt_conj_smul_one {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {G : K →L[ℂ] K} (hG : 0 ≤ G) (r : ℝ) :
    CFC.sqrt G * (r • (1 : K →L[ℂ] K)) * CFC.sqrt G = r • G := by
  calc CFC.sqrt G * (r • (1 : K →L[ℂ] K)) * CFC.sqrt G
      = r • (CFC.sqrt G * 1 * CFC.sqrt G) := by
          rw [mul_smul_comm, smul_mul_assoc]
    _ = r • (CFC.sqrt G * CFC.sqrt G) := by rw [mul_one]
    _ = r • G := by rw [CFC.sqrt_mul_sqrt_self G hG]

/-- Ratio upper and lower Loewner bounds (`g > 0` on `box m M`) for weighted averages of
multivariate functional calculus evaluations under normalized positive linear maps, proved by
conjugation with `(jointCfc g B)^{-1/2}` and `(jointCfc g B)^{1/2}`. -/
theorem ratio_pos {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i)) {f g : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (box m M)) (hg_cont : ContinuousOn g (box m M))
    {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂))
    (hg_pos : ∀ x ∈ box m M, 0 < g x) :
    avgEval f A Φ w ≤
        boxMax (fun x ↦ ((∑ i, c i * x i) + d) / g x) m M •
          CStarAlgebra.jointCfc g (avgOp A Φ w) ∧
      boxMin (fun x ↦ ((∑ i, a i * x i) + b) / g x) m M •
          CStarAlgebra.jointCfc g (avgOp A Φ w) ≤
        avgEval f A Φ w := by
  set B := avgOp A Φ w
  set G := CStarAlgebra.jointCfc g B
  have hB_sa : ∀ i, IsSelfAdjoint (B i) := isSelfAdjoint_avgOp hA_sa Φ w
  have hsp : CStarAlgebra.jointSpectrum B ⊆ box m M :=
    jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hg_sp_cont : ContinuousOn g (CStarAlgebra.jointSpectrum B) := hg_cont.mono hsp
  have hg_sp_pos : ∀ x ∈ CStarAlgebra.jointSpectrum B, 0 < g x := fun x hx ↦ hg_pos x (hsp hx)
  have hG_pos : IsStrictlyPositive G :=
    CStarAlgebra.isStrictlyPositive_jointCfc hB_sa hB_comm hg_sp_cont hg_sp_pos
  have hG_nn : 0 ≤ G := hG_pos.nonneg
  have hinv_sa : IsSelfAdjoint (ContinuousLinearMap.invSqrt G) :=
    ContinuousLinearMap.isSelfAdjoint_invSqrt G
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt G) := (CFC.sqrt_nonneg G).isSelfAdjoint
  have havg := avgEval_bounds hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds
  have hub : avgEval f A Φ w ≤
      boxMax (fun x ↦ ((∑ i, c i * x i) + d) / g x) m M • G := by
    have hconj1 : ContinuousLinearMap.invSqrt G * avgEval f A Φ w *
          ContinuousLinearMap.invSqrt G ≤
        ContinuousLinearMap.invSqrt G * ((∑ i, c i • B i) + d • (1 : K →L[ℂ] K)) *
          ContinuousLinearMap.invSqrt G :=
      hinv_sa.conjugate_le_conjugate havg.2
    have hrat_cont : ContinuousOn (fun x ↦ ((∑ i, c i * x i) + d) / g x) (box m M) :=
      ((continuousOn_linear_sum c (box m M)).add continuousOn_const).div hg_cont
        fun x hx ↦ (hg_pos x hx).ne'
    have hle_max : ContinuousLinearMap.invSqrt G * ((∑ i, c i • B i) + d • (1 : K →L[ℂ] K)) *
          ContinuousLinearMap.invSqrt G ≤
        boxMax (fun x ↦ ((∑ i, c i * x i) + d) / g x) m M • (1 : K →L[ℂ] K) := by
      rw [invSqrt_jointCfc_affine_conj c d hB_sa hB_comm hg_sp_cont hg_sp_pos]
      exact CStarAlgebra.jointCfc_le_smul_one hB_sa hB_comm (hrat_cont.mono hsp)
        fun x hx ↦ le_boxMax hrat_cont (hsp hx)
    have hconj2 := hsqrt_sa.conjugate_le_conjugate (hconj1.trans hle_max)
    rwa [cfcSqrt_conj_invSqrt_conj hG_pos, cfcSqrt_conj_smul_one hG_nn] at hconj2
  have hlb : boxMin (fun x ↦ ((∑ i, a i * x i) + b) / g x) m M • G ≤
      avgEval f A Φ w := by
    have hconj1 : ContinuousLinearMap.invSqrt G * ((∑ i, a i • B i) + b • (1 : K →L[ℂ] K)) *
          ContinuousLinearMap.invSqrt G ≤
        ContinuousLinearMap.invSqrt G * avgEval f A Φ w * ContinuousLinearMap.invSqrt G :=
      hinv_sa.conjugate_le_conjugate havg.1
    have hrat_cont : ContinuousOn (fun x ↦ ((∑ i, a i * x i) + b) / g x) (box m M) :=
      ((continuousOn_linear_sum a (box m M)).add continuousOn_const).div hg_cont
        fun x hx ↦ (hg_pos x hx).ne'
    have hmin_le : boxMin (fun x ↦ ((∑ i, a i * x i) + b) / g x) m M • (1 : K →L[ℂ] K) ≤
        ContinuousLinearMap.invSqrt G * ((∑ i, a i • B i) + b • (1 : K →L[ℂ] K)) *
          ContinuousLinearMap.invSqrt G := by
      rw [invSqrt_jointCfc_affine_conj a b hB_sa hB_comm hg_sp_cont hg_sp_pos]
      exact CStarAlgebra.smul_one_le_jointCfc hB_sa hB_comm (hrat_cont.mono hsp)
        fun x hx ↦ boxMin_le hrat_cont (hsp hx)
    have hconj2 := hsqrt_sa.conjugate_le_conjugate (hmin_le.trans hconj1)
    rwa [cfcSqrt_conj_invSqrt_conj hG_pos, cfcSqrt_conj_smul_one hG_nn] at hconj2
  exact ⟨hub, hlb⟩

private lemma boxMax_div_neg {n : ℕ} (u g : (Fin n → ℝ) → ℝ) (m M : Fin n → ℝ) :
    boxMax (fun x ↦ u x / (-g x)) m M = -boxMin (fun x ↦ u x / g x) m M := by
  rw [boxMax_def, boxMin_def, ← Real.sSup_neg]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_neg]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [div_neg, neg_neg]⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    rw [div_neg]
    linarith

private lemma boxMin_div_neg {n : ℕ} (u g : (Fin n → ℝ) → ℝ) (m M : Fin n → ℝ) :
    boxMin (fun x ↦ u x / (-g x)) m M = -boxMax (fun x ↦ u x / g x) m M := by
  rw [boxMin_def, boxMax_def, ← Real.sInf_neg]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_neg]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [div_neg, neg_neg]⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    rw [div_neg]
    linarith

/-- Ratio upper and lower Loewner bounds (`g < 0` on `box m M`), obtained by applying `ratio_pos`
to `-g`. -/
theorem ratio_neg {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i)) {f g : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (box m M)) (hg_cont : ContinuousOn g (box m M))
    {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂))
    (hg_neg : ∀ x ∈ box m M, g x < 0) :
    avgEval f A Φ w ≤
        boxMin (fun x ↦ ((∑ i, c i * x i) + d) / g x) m M •
          CStarAlgebra.jointCfc g (avgOp A Φ w) ∧
      boxMax (fun x ↦ ((∑ i, a i * x i) + b) / g x) m M •
          CStarAlgebra.jointCfc g (avgOp A Φ w) ≤
        avgEval f A Φ w := by
  have hg_neg_cont : ContinuousOn (fun x ↦ -g x) (box m M) := hg_cont.neg
  have hneg := ratio_pos hA_sa hA_comm hA_spec hΦ hw hf_cont hg_neg_cont hf_bounds hB_comm
    (fun x hx ↦ neg_pos.mpr (hg_neg x hx))
  have hsp : CStarAlgebra.jointSpectrum (avgOp A Φ w) ⊆ box m M :=
    jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hcfc_neg : CStarAlgebra.jointCfc (fun x ↦ -g x) (avgOp A Φ w) =
      -CStarAlgebra.jointCfc g (avgOp A Φ w) :=
    CStarAlgebra.jointCfc_neg (isSelfAdjoint_avgOp hA_sa Φ w) hB_comm (hg_cont.mono hsp)
  rw [hcfc_neg, boxMax_div_neg _ g m M, boxMin_div_neg _ g m M, neg_smul_neg, neg_smul_neg]
    at hneg
  exact hneg

/-- Ratio upper and lower bounds for power functionals `g(x) = (∑ i, β i * x i) ^ q`, under the
strict positivity guard `0 < ∑ i, β i * m i`. -/
theorem ratio_power {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i)) {f : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (box m M)) {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) {β : Fin n → ℝ} (q : ℝ)
    (hβ : ∀ i, 0 ≤ β i) (hβ_pos : 0 < ∑ i, β i * m i) :
    avgEval f A Φ w ≤
        boxMax (fun x ↦ ((∑ i, c i * x i) + d) / (∑ i, β i * x i) ^ q) m M •
          (∑ i, β i • avgOp A Φ w i) ^ q ∧
      boxMin (fun x ↦ ((∑ i, a i * x i) + b) / (∑ i, β i * x i) ^ q) m M •
          (∑ i, β i • avgOp A Φ w i) ^ q ≤
        avgEval f A Φ w := by
  have hlin_pos : ∀ x ∈ box m M, 0 < ∑ i, β i * x i :=
    fun _ hx ↦ pos_linear_sum_on_box hβ hβ_pos hx
  have hg_cont : ContinuousOn (fun x ↦ (∑ i, β i * x i) ^ q) (box m M) :=
    continuousOn_rpow_linear_sum β q (Or.inr hlin_pos)
  have hg_pos : ∀ x ∈ box m M, 0 < (∑ i, β i * x i) ^ q :=
    fun x hx ↦ Real.rpow_pos_of_pos (hlin_pos x hx) q
  have hsp : CStarAlgebra.jointSpectrum (avgOp A Φ w) ⊆ box m M :=
    jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hcfc : (∑ i, β i • avgOp A Φ w i) ^ q =
      CStarAlgebra.jointCfc (fun x ↦ (∑ i, β i * x i) ^ q) (avgOp A Φ w) :=
    rpow_jointCfc_linear_sum β q (isSelfAdjoint_avgOp hA_sa Φ w) hB_comm
      fun x hx ↦ hlin_pos x (hsp hx)
  rw [hcfc]
  exact ratio_pos hA_sa hA_comm hA_spec hΦ hw hf_cont hg_cont hf_bounds hB_comm hg_pos

/-- Ratio upper and lower bounds for positive logarithms `g(x) = Real.log (∑ i, β i * x i) > 0`,
with domain guard `0 < ∑ i, β i * x i` on `box m M`. -/
theorem ratio_log_pos {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ} {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)}
    (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i)) {f : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (box m M)) {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) {β : Fin n → ℝ}
    (hlin_pos : ∀ x ∈ box m M, 0 < ∑ i, β i * x i)
    (hlog_pos : ∀ x ∈ box m M, 0 < Real.log (∑ i, β i * x i)) :
    avgEval f A Φ w ≤
        boxMax (fun x ↦ ((∑ i, c i * x i) + d) / Real.log (∑ i, β i * x i)) m M •
          CFC.log (∑ i, β i • avgOp A Φ w i) ∧
      boxMin (fun x ↦ ((∑ i, a i * x i) + b) / Real.log (∑ i, β i * x i)) m M •
          CFC.log (∑ i, β i • avgOp A Φ w i) ≤
        avgEval f A Φ w := by
  have hg_cont : ContinuousOn (fun x ↦ Real.log (∑ i, β i * x i)) (box m M) :=
    continuousOn_log_linear_sum β hlin_pos
  have hsp : CStarAlgebra.jointSpectrum (avgOp A Φ w) ⊆ box m M :=
    jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hcfc : CFC.log (∑ i, β i • avgOp A Φ w i) =
      CStarAlgebra.jointCfc (fun x ↦ Real.log (∑ i, β i * x i)) (avgOp A Φ w) :=
    cfcLog_jointCfc_linear_sum β (isSelfAdjoint_avgOp hA_sa Φ w) hB_comm
      fun x hx ↦ hlin_pos x (hsp hx)
  rw [hcfc]
  exact ratio_pos hA_sa hA_comm hA_spec hΦ hw hf_cont hg_cont hf_bounds hB_comm hlog_pos

/-- Ratio upper and lower bounds for negative logarithms `g(x) = Real.log (∑ i, β i * x i) < 0`,
with domain guard `0 < ∑ i, β i * x i` on `box m M`. -/
theorem ratio_log_neg {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {k : Fin n → ℕ} {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)}
    (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i)) {f : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (box m M)) {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) {β : Fin n → ℝ}
    (hlin_pos : ∀ x ∈ box m M, 0 < ∑ i, β i * x i)
    (hlog_neg : ∀ x ∈ box m M, Real.log (∑ i, β i * x i) < 0) :
    avgEval f A Φ w ≤
        boxMin (fun x ↦ ((∑ i, c i * x i) + d) / Real.log (∑ i, β i * x i)) m M •
          CFC.log (∑ i, β i • avgOp A Φ w i) ∧
      boxMax (fun x ↦ ((∑ i, a i * x i) + b) / Real.log (∑ i, β i * x i)) m M •
          CFC.log (∑ i, β i • avgOp A Φ w i) ≤
        avgEval f A Φ w := by
  have hg_cont : ContinuousOn (fun x ↦ Real.log (∑ i, β i * x i)) (box m M) :=
    continuousOn_log_linear_sum β hlin_pos
  have hsp : CStarAlgebra.jointSpectrum (avgOp A Φ w) ⊆ box m M :=
    jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hcfc : CFC.log (∑ i, β i • avgOp A Φ w i) =
      CStarAlgebra.jointCfc (fun x ↦ Real.log (∑ i, β i * x i)) (avgOp A Φ w) :=
    cfcLog_jointCfc_linear_sum β (isSelfAdjoint_avgOp hA_sa Φ w) hB_comm
      fun x hx ↦ hlin_pos x (hsp hx)
  rw [hcfc]
  exact ratio_neg hA_sa hA_comm hA_spec hΦ hw hf_cont hg_cont hf_bounds hB_comm hlog_neg

/-- Ratio upper and lower bounds for exponential functionals `g(x) = Real.exp (∑ i, β i * x i)`.
-/
theorem ratio_exp {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)} (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))} (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i)) {f : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (box m M)) {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) (β : Fin n → ℝ) :
    avgEval f A Φ w ≤
        boxMax (fun x ↦ ((∑ i, c i * x i) + d) / Real.exp (∑ i, β i * x i)) m M •
          NormedSpace.exp (∑ i, β i • avgOp A Φ w i) ∧
      boxMin (fun x ↦ ((∑ i, a i * x i) + b) / Real.exp (∑ i, β i * x i)) m M •
          NormedSpace.exp (∑ i, β i • avgOp A Φ w i) ≤
        avgEval f A Φ w := by
  have hg_cont : ContinuousOn (fun x ↦ Real.exp (∑ i, β i * x i)) (box m M) :=
    continuousOn_exp_linear_sum β (box m M)
  have hg_pos : ∀ x ∈ box m M, 0 < Real.exp (∑ i, β i * x i) := fun x _ ↦ Real.exp_pos _
  have hcfc : NormedSpace.exp (∑ i, β i • avgOp A Φ w i) =
      CStarAlgebra.jointCfc (fun x ↦ Real.exp (∑ i, β i * x i)) (avgOp A Φ w) :=
    exp_jointCfc_linear_sum β (isSelfAdjoint_avgOp hA_sa Φ w) hB_comm
  rw [hcfc]
  exact ratio_pos hA_sa hA_comm hA_spec hΦ hw hf_cont hg_cont hf_bounds hB_comm hg_pos

end RatioTheorems

section NonVacuityWitness

private noncomputable def diagCLM (d₀ d₁ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![(d₀ : ℂ) * x 0, (d₁ : ℂ) * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp]
private lemma diagCLM_apply (d₀ d₁ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagCLM d₀ d₁ x = WithLp.toLp 2 ![(d₀ : ℂ) * x 0, (d₁ : ℂ) * x 1] := rfl

private lemma isSelfAdjoint_diagCLM (d₀ d₁ : ℝ) : IsSelfAdjoint (diagCLM d₀ d₁) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, diagCLM_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma commute_diagCLM (a₀ a₁ b₀ b₁ : ℝ) :
    Commute (diagCLM a₀ a₁) (diagCLM b₀ b₁) := by
  rw [Commute, SemiconjBy]
  ext x i
  fin_cases i <;> simp [ContinuousLinearMap.mul_def, mul_left_comm]

private lemma re_mul_ofReal_conj (d : ℝ) (z : ℂ) :
    RCLike.re (z * ((d : ℂ) * starRingEnd ℂ z)) = d * Complex.normSq z := by
  rw [mul_left_comm, Complex.mul_conj, ← Complex.ofReal_mul, RCLike.re_eq_complex_re,
    Complex.ofReal_re]

private lemma diagCLM_nonneg {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    0 ≤ diagCLM d₀ d₁ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_diagCLM d₀ d₁, fun x ↦ ?_⟩
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, diagCLM_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal, map_add, re_mul_ofReal_conj]
  exact add_nonneg (mul_nonneg hd₀ (Complex.normSq_nonneg _))
    (mul_nonneg hd₁ (Complex.normSq_nonneg _))

private lemma diagCLM_spectrum_subset {d₀ d₁ m M : ℝ} (hm₀ : m ≤ d₀) (hm₁ : m ≤ d₁)
    (hM₀ : d₀ ≤ M) (hM₁ : d₁ ≤ M) :
    spectrum ℝ (diagCLM d₀ d₁) ⊆ Set.Icc m M := by
  rw [← ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
    (isSelfAdjoint_diagCLM d₀ d₁) m M]
  constructor
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    have heq : diagCLM d₀ d₁ - m • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) =
        diagCLM (d₀ - m) (d₁ - m) := by
      ext x i
      fin_cases i <;> simp [smul_apply] <;> ring
    rw [heq]
    exact diagCLM_nonneg (sub_nonneg.mpr hm₀) (sub_nonneg.mpr hm₁)
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    have heq : M • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) - diagCLM d₀ d₁ =
        diagCLM (M - d₀) (M - d₁) := by
      ext x i
      fin_cases i <;> simp [smul_apply] <;> ring
    rw [heq]
    exact diagCLM_nonneg (sub_nonneg.mpr hM₀) (sub_nonneg.mpr hM₁)

private def piFinTwoEquiv : ((i : Fin 2) → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun j := (j 0, j 1)
  invFun p := ![p.1, p.2]
  left_inv j := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma sum_pi_fin_two {M : Type*} [AddCommMonoid M] (g : ((i : Fin 2) → Fin 2) → M) :
    ∑ j : (i : Fin 2) → Fin 2, g j =
      g ![0, 0] + g ![0, 1] + (g ![1, 0] + g ![1, 1]) := by
  calc ∑ j : (i : Fin 2) → Fin 2, g j
      = ∑ p : Fin 2 × Fin 2, g ![p.1, p.2] :=
          Fintype.sum_equiv piFinTwoEquiv g (fun p ↦ g ![p.1, p.2]) fun j ↦
            congrArg g (by ext i; fin_cases i <;> rfl)
    _ = g ![0, 0] + g ![0, 1] + (g ![1, 0] + g ![1, 1]) := by
          rw [← Finset.univ_product_univ, Finset.sum_product]
          simp only [Fin.sum_univ_two]

private noncomputable def witnessA : (i : Fin 2) → Fin 2 →
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ![![diagCLM 1 2, diagCLM 2 3], ![diagCLM 1 3, diagCLM 2 2]]

private noncomputable def witnessΦ : ((i : Fin 2) → Fin 2) →
    ((EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₚ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  fun _ ↦ PositiveLinearMap.id ℂ _

private noncomputable def witnessW : Fin 2 → Fin 2 → ℝ := ![![2⁻¹, 2⁻¹], ![3⁻¹, 2 / 3]]

private def witnessM : Fin 2 → ℝ := fun _ ↦ 1

private def witnessU : Fin 2 → ℝ := fun _ ↦ 3

private def witnessF : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1

private def witnessA_coeff : Fin 2 → ℝ := ![1, 1]

private def witnessC_coeff : Fin 2 → ℝ := ![1, 3]

private lemma witnessA_diag (i l : Fin 2) : ∃ d₀ d₁ : ℝ, witnessA i l = diagCLM d₀ d₁ := by
  fin_cases i <;> fin_cases l <;> exact ⟨_, _, rfl⟩

private lemma witnessA_sa (i l : Fin 2) : IsSelfAdjoint (witnessA i l) := by
  obtain ⟨d₀, d₁, h⟩ := witnessA_diag i l
  rw [h]
  exact isSelfAdjoint_diagCLM d₀ d₁

private lemma witnessA_comm (j : (i : Fin 2) → Fin 2) (i₁ i₂ : Fin 2) :
    Commute (witnessA i₁ (j i₁)) (witnessA i₂ (j i₂)) := by
  obtain ⟨a₀, a₁, ha⟩ := witnessA_diag i₁ (j i₁)
  obtain ⟨b₀, b₁, hb⟩ := witnessA_diag i₂ (j i₂)
  rw [ha, hb]
  exact commute_diagCLM a₀ a₁ b₀ b₁

private lemma witness_hmM (i : Fin 2) : witnessM i < witnessU i := by
  simp only [witnessM, witnessU]
  norm_num

private lemma witnessA_spec (i l : Fin 2) :
    spectrum ℝ (witnessA i l) ⊆ Set.Icc (witnessM i) (witnessU i) := by
  fin_cases i <;> fin_cases l <;>
    exact diagCLM_spectrum_subset (by norm_num [witnessM]) (by norm_num [witnessM])
      (by norm_num [witnessU]) (by norm_num [witnessU])

private lemma witnessΦ_one (j : (i : Fin 2) → Fin 2) : witnessΦ j 1 = 1 := rfl

private lemma witnessW_prob (i : Fin 2) : IsProbVec (witnessW i) := by
  rw [isProbVec_iff]
  fin_cases i
  · refine ⟨fun l ↦ by fin_cases l <;> norm_num [witnessW], ?_⟩
    simp [witnessW]
    norm_num
  · refine ⟨fun l ↦ by fin_cases l <;> norm_num [witnessW], ?_⟩
    simp [witnessW]
    norm_num

private lemma witnessF_cont : ContinuousOn witnessF (box witnessM witnessU) :=
  (continuous_apply 0).continuousOn.mul (continuous_apply 1).continuousOn

private lemma witnessF_bounds :
    ∀ x ∈ box witnessM witnessU,
      (∑ i, witnessA_coeff i * x i) + (-1 : ℝ) ≤ witnessF x ∧
        witnessF x ≤ (∑ i, witnessC_coeff i * x i) + (-3 : ℝ) := by
  intro x hx
  rw [mem_box_iff] at hx
  have hx0 := hx 0
  have hx1 := hx 1
  simp only [witnessM, witnessU] at hx0 hx1
  simp only [Fin.sum_univ_two, witnessA_coeff, witnessC_coeff, witnessF, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma witness_avgOp_eq_zero :
    avgOp witnessA witnessΦ witnessW 0 = diagCLM (3 / 2) (5 / 2) := by
  ext x j
  rw [avgOp_apply, sum_pi_fin_two]
  simp only [prodWeight_apply, Fin.prod_univ_two, witnessW, witnessΦ,
    PositiveLinearMap.id_apply, add_apply, smul_apply]
  fin_cases j <;> simp [witnessA] <;> ring

private lemma witness_avgOp_eq_one :
    avgOp witnessA witnessΦ witnessW 1 = diagCLM (5 / 3) (7 / 3) := by
  ext x j
  rw [avgOp_apply, sum_pi_fin_two]
  simp only [prodWeight_apply, Fin.prod_univ_two, witnessW, witnessΦ,
    PositiveLinearMap.id_apply, add_apply, smul_apply]
  fin_cases j <;> simp [witnessA] <;> ring

private lemma witness_avgOp_diag (i : Fin 2) :
    ∃ d₀ d₁ : ℝ, avgOp witnessA witnessΦ witnessW i = diagCLM d₀ d₁ := by
  fin_cases i
  · exact ⟨3 / 2, 5 / 2, witness_avgOp_eq_zero⟩
  · exact ⟨5 / 3, 7 / 3, witness_avgOp_eq_one⟩

private lemma witnessB_comm (i₁ i₂ : Fin 2) :
    Commute (avgOp witnessA witnessΦ witnessW i₁)
      (avgOp witnessA witnessΦ witnessW i₂) := by
  obtain ⟨a₀, a₁, ha⟩ := witness_avgOp_diag i₁
  obtain ⟨b₀, b₁, hb⟩ := witness_avgOp_diag i₂
  rw [ha, hb]
  exact commute_diagCLM a₀ a₁ b₀ b₁

/-- Concrete non-scalar non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` demonstrating joint
satisfiability of all hypotheses and conclusions of `ratio_pos` and `ratio_neg`. -/
theorem ratio_nonvacuity_witness :
    ∃ (A : (i : Fin 2) → Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (Φ : ((i : Fin 2) → Fin 2) →
        ((EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₚ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))))
      (w : (i : Fin 2) → Fin 2 → ℝ) (m M : Fin 2 → ℝ) (f gPos gNeg : (Fin 2 → ℝ) → ℝ)
      (a c : Fin 2 → ℝ) (b d : ℝ),
      (∀ i l, IsSelfAdjoint (A i l)) ∧
      (∀ j : (i : Fin 2) → Fin 2, ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) ∧
      (∀ i, m i < M i) ∧
      (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i)) ∧
      (∀ j, Φ j 1 = 1) ∧
      (∀ i, IsProbVec (w i)) ∧
      ContinuousOn f (box m M) ∧
      ContinuousOn gPos (box m M) ∧
      ContinuousOn gNeg (box m M) ∧
      (∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d) ∧
      (∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) ∧
      (∀ x ∈ box m M, 0 < gPos x) ∧
      (∀ x ∈ box m M, gNeg x < 0) ∧
      (avgEval f A Φ w ≤
          boxMax (fun x ↦ ((∑ i, c i * x i) + d) / gPos x) m M •
            CStarAlgebra.jointCfc gPos (avgOp A Φ w) ∧
        boxMin (fun x ↦ ((∑ i, a i * x i) + b) / gPos x) m M •
            CStarAlgebra.jointCfc gPos (avgOp A Φ w) ≤
          avgEval f A Φ w) ∧
      (avgEval f A Φ w ≤
          boxMin (fun x ↦ ((∑ i, c i * x i) + d) / gNeg x) m M •
            CStarAlgebra.jointCfc gNeg (avgOp A Φ w) ∧
        boxMax (fun x ↦ ((∑ i, a i * x i) + b) / gNeg x) m M •
            CStarAlgebra.jointCfc gNeg (avgOp A Φ w) ≤
          avgEval f A Φ w) ∧
      A 0 0 ≠ A 0 1 ∧ ∀ r : ℝ, avgOp A Φ w 0 ≠ r • (1 : _) := by
  let gPos : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
  let gNeg : (Fin 2 → ℝ) → ℝ := fun x ↦ -(x 0 + x 1)
  have hgPos_cont : ContinuousOn gPos (box witnessM witnessU) :=
    (continuous_apply 0).continuousOn.add (continuous_apply 1).continuousOn
  have hgNeg_cont : ContinuousOn gNeg (box witnessM witnessU) := hgPos_cont.neg
  have hgPos_pos : ∀ x ∈ box witnessM witnessU, 0 < gPos x := by
    intro x hx
    rw [mem_box_iff] at hx
    have hx0 := (hx 0).1
    have hx1 := (hx 1).1
    simp only [witnessM] at hx0 hx1
    change 0 < x 0 + x 1
    linarith
  have hgNeg_neg : ∀ x ∈ box witnessM witnessU, gNeg x < 0 :=
    fun x hx ↦ neg_lt_zero.mpr (hgPos_pos x hx)
  have hpos_res := ratio_pos witnessA_sa witnessA_comm witnessA_spec witnessΦ_one
    witnessW_prob witnessF_cont hgPos_cont witnessF_bounds witnessB_comm hgPos_pos
  have hneg_res := ratio_neg witnessA_sa witnessA_comm witnessA_spec witnessΦ_one
    witnessW_prob witnessF_cont hgNeg_cont witnessF_bounds witnessB_comm hgNeg_neg
  have hA_ne : witnessA 0 0 ≠ witnessA 0 1 := by
    intro heq
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun heq (WithLp.toLp 2 ![1, 0]))
    simp [witnessA] at h
  have hB_nonscalar : ∀ r : ℝ, avgOp witnessA witnessΦ witnessW 0 ≠ r • (1 : _) := by
    intro r heq
    rw [witness_avgOp_eq_zero] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun heq (WithLp.toLp 2 ![1, 0]))
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
      (DFunLike.congr_fun heq (WithLp.toLp 2 ![0, 1]))
    simp only [diagCLM_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_apply, one_apply_eq_self] at h0 h1
    have hr0 : (3 / 2 : ℝ) = r := by
      have := congrArg Complex.re h0
      norm_num at this
      exact this
    have hr1 : (5 / 2 : ℝ) = r := by
      have := congrArg Complex.re h1
      norm_num at this
      exact this
    linarith
  exact ⟨witnessA, witnessΦ, witnessW, witnessM, witnessU, witnessF, gPos, gNeg,
    witnessA_coeff, witnessC_coeff, -1, -3, witnessA_sa, witnessA_comm, witness_hmM,
    witnessA_spec, witnessΦ_one, witnessW_prob, witnessF_cont, hgPos_cont, hgNeg_cont,
    witnessF_bounds, witnessB_comm, hgPos_pos, hgNeg_neg, hpos_res, hneg_res, hA_ne,
    hB_nonscalar⟩

/-- Concrete non-scalar non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` verifying joint
satisfiability of all hypotheses and conclusions of `ratio_power`, `ratio_log_pos`,
`ratio_log_neg`, and `ratio_exp`. -/
theorem ratio_cor_nonvacuity_witness :
    ∃ (A : (i : Fin 2) → Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (Φ : ((i : Fin 2) → Fin 2) →
        ((EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₚ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))))
      (w : (i : Fin 2) → Fin 2 → ℝ) (m M : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ)
      (a c : Fin 2 → ℝ) (b d : ℝ) (β₁ β₂ β₃ : Fin 2 → ℝ) (q : ℝ),
      (∀ i, 0 ≤ β₁ i) ∧ (∀ i, 0 ≤ m i) ∧ 0 < ∑ i, β₁ i * m i ∧
      (∀ x ∈ box m M, 0 < ∑ i, β₂ i * x i) ∧
      (∀ x ∈ box m M, 0 < Real.log (∑ i, β₂ i * x i)) ∧
      (∀ x ∈ box m M, 0 < ∑ i, β₃ i * x i) ∧
      (∀ x ∈ box m M, Real.log (∑ i, β₃ i * x i) < 0) ∧
      (avgEval f A Φ w ≤
          boxMax (fun x ↦ ((∑ i, c i * x i) + d) / (∑ i, β₁ i * x i) ^ q) m M •
            (∑ i, β₁ i • avgOp A Φ w i) ^ q ∧
        boxMin (fun x ↦ ((∑ i, a i * x i) + b) / (∑ i, β₁ i * x i) ^ q) m M •
            (∑ i, β₁ i • avgOp A Φ w i) ^ q ≤
          avgEval f A Φ w) ∧
      (avgEval f A Φ w ≤
          boxMax (fun x ↦ ((∑ i, c i * x i) + d) / Real.log (∑ i, β₂ i * x i)) m M •
            CFC.log (∑ i, β₂ i • avgOp A Φ w i) ∧
        boxMin (fun x ↦ ((∑ i, a i * x i) + b) / Real.log (∑ i, β₂ i * x i)) m M •
            CFC.log (∑ i, β₂ i • avgOp A Φ w i) ≤
          avgEval f A Φ w) ∧
      (avgEval f A Φ w ≤
          boxMin (fun x ↦ ((∑ i, c i * x i) + d) / Real.log (∑ i, β₃ i * x i)) m M •
            CFC.log (∑ i, β₃ i • avgOp A Φ w i) ∧
        boxMax (fun x ↦ ((∑ i, a i * x i) + b) / Real.log (∑ i, β₃ i * x i)) m M •
            CFC.log (∑ i, β₃ i • avgOp A Φ w i) ≤
          avgEval f A Φ w) ∧
      (avgEval f A Φ w ≤
          boxMax (fun x ↦ ((∑ i, c i * x i) + d) / Real.exp (∑ i, β₂ i * x i)) m M •
            NormedSpace.exp (∑ i, β₂ i • avgOp A Φ w i) ∧
        boxMin (fun x ↦ ((∑ i, a i * x i) + b) / Real.exp (∑ i, β₂ i * x i)) m M •
            NormedSpace.exp (∑ i, β₂ i • avgOp A Φ w i) ≤
          avgEval f A Φ w) := by
  let β₁ : Fin 2 → ℝ := ![1, 2]
  let β₂ : Fin 2 → ℝ := ![1, 1]
  let β₃ : Fin 2 → ℝ := ![8⁻¹, 8⁻¹]
  let q : ℝ := 2⁻¹
  have hβ₁ : ∀ i, 0 ≤ β₁ i := by intro i; fin_cases i <;> norm_num [β₁]
  have hm_nn : ∀ i, 0 ≤ witnessM i := fun _ ↦ by norm_num [witnessM]
  have hβ₁_pos : 0 < ∑ i, β₁ i * witnessM i := by
    simp only [Fin.sum_univ_two, β₁, witnessM, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hlin₂_pos : ∀ x ∈ box witnessM witnessU, 0 < ∑ i, β₂ i * x i := by
    intro x hx
    rw [mem_box_iff] at hx
    have hx0 := (hx 0).1
    have hx1 := (hx 1).1
    simp only [witnessM] at hx0 hx1
    simp only [Fin.sum_univ_two, β₂, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    linarith
  have hlog₂_pos : ∀ x ∈ box witnessM witnessU, 0 < Real.log (∑ i, β₂ i * x i) := by
    intro x hx
    rw [mem_box_iff] at hx
    have hx0 := (hx 0).1
    have hx1 := (hx 1).1
    simp only [witnessM] at hx0 hx1
    refine Real.log_pos ?_
    simp only [Fin.sum_univ_two, β₂, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    linarith
  have hlin₃_pos : ∀ x ∈ box witnessM witnessU, 0 < ∑ i, β₃ i * x i := by
    intro x hx
    rw [mem_box_iff] at hx
    have hx0 := (hx 0).1
    have hx1 := (hx 1).1
    simp only [witnessM] at hx0 hx1
    simp only [Fin.sum_univ_two, β₃, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hlog₃_neg : ∀ x ∈ box witnessM witnessU, Real.log (∑ i, β₃ i * x i) < 0 := by
    intro x hx
    have hpos := hlin₃_pos x hx
    rw [mem_box_iff] at hx
    have hx0 := (hx 0).2
    have hx1 := (hx 1).2
    simp only [witnessU] at hx0 hx1
    refine Real.log_neg hpos ?_
    simp only [Fin.sum_univ_two, β₃, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hpow := ratio_power witnessA_sa witnessA_comm witnessA_spec witnessΦ_one
    witnessW_prob witnessF_cont witnessF_bounds witnessB_comm q hβ₁ hβ₁_pos
  have hlogp := ratio_log_pos witnessA_sa witnessA_comm witnessA_spec witnessΦ_one
    witnessW_prob witnessF_cont witnessF_bounds witnessB_comm hlin₂_pos hlog₂_pos
  have hlogn := ratio_log_neg witnessA_sa witnessA_comm witnessA_spec witnessΦ_one
    witnessW_prob witnessF_cont witnessF_bounds witnessB_comm hlin₃_pos hlog₃_neg
  have hexp := ratio_exp witnessA_sa witnessA_comm witnessA_spec witnessΦ_one
    witnessW_prob witnessF_cont witnessF_bounds witnessB_comm β₂
  exact ⟨witnessA, witnessΦ, witnessW, witnessM, witnessU, witnessF, witnessA_coeff,
    witnessC_coeff, -1, -3, β₁, β₂, β₃, q, hβ₁, hm_nn, hβ₁_pos, hlin₂_pos, hlog₂_pos,
    hlin₃_pos, hlog₃_neg, hpow, hlogp, hlogn, hexp⟩

end NonVacuityWitness

end Papers.arxiv_2405_17203
