module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Lin Chen, Vahab Mirrokni,
   Ashwinkumar Badanidiyuru, Gang Fu, "Learning from Aggregate responses: Instance Level versus
   Bag Level Loss Functions", arXiv:2401.11081 (v1), https://arxiv.org/abs/2401.11081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11081.Defs
public import Papers.arxiv_2401_11081.FixedPoints
public import Papers.arxiv_2401_11081.Regularization
public import Papers.arxiv_2401_11081.ResolventTraceLimits
public import Papers.arxiv_2401_11081.WishartAndBlocks

import Papers.arxiv_2401_11081.MinimaxAndComparison
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Variance Asymptotics and Schur-Complement Resolvent Trace Limits

This module proves Lemma B.2 (`lemma_var_quadratic_tendstoInMeasure`), the Frobenius norm variance
limit (`tendstoInMeasure_frobenius_interpEstimatorMatrix`), and the weighted Schur-complement trace
limits (`tendstoInMeasure_div_trace_schurQ`, `tendstoInMeasure_div_trace_schurR`, and
`tendstoInMeasure_div_trace_schurR_of_one_lt`) for `arXiv:2401.11081v1` under standard Lean axioms.

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  `\label{lem:var}`, `\label{proof:lem:var}` (lines 593–632).
* `main_thm_proof.tex`: `\label{lem:var}` (lines 80–97).
-/

public section

namespace Papers.arxiv_2401_11081

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix ENNReal
open TauCeti.Probability (stdGaussianMatrix)

/-! ### 1. Orthogonal basis reductions and block-swap invariance -/

section VarianceQuadraticAndFrobenius

/-- Construct an orthogonal matrix sending a nonzero vector $u$ to a nonnegative multiple of
$e_0$. -/
theorem exists_orthogonal_col0 {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) (hu : u ≠ 0) :
    ∃ V : Matrix (Fin m) (Fin m) ℝ, Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      Vᵀ *ᵥ u = Pi.single ⟨0, hm⟩ ‖WithLp.toLp 2 u‖ := by
  set n₀ : ℝ := ‖WithLp.toLp 2 u‖
  have hn₀ : 0 < n₀ := norm_pos_iff.mpr fun h ↦ hu (funext fun i ↦ congrArg (·.ofLp i) h)
  let v₀ : EuclideanSpace ℝ (Fin m) := n₀⁻¹ • WithLp.toLp 2 u
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn₀.le), inv_mul_cancel₀ hn₀.ne']
  have horth : Orthonormal ℝ (({⟨0, hm⟩} : Set (Fin m)).domRestrict (fun _ ↦ v₀)) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    have hij : (⟨i, hi⟩ : ({⟨0, hm⟩} : Set (Fin m))) = ⟨j, hj⟩ := by subst hi hj; rfl
    simp [hij, hv₀]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin m))
  let V : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  have hVtV : Vᵀ * V = 1 := by
    ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [V, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm] using
      orthonormal_iff_ite.mp b.orthonormal j₁ j₂
  refine ⟨V, hVtV, mul_eq_one_comm.mp hVtV, funext fun j ↦ ?_⟩
  rw [show (Vᵀ *ᵥ u) j = ⟪b j, WithLp.toLp 2 u⟫_ℝ by
      simp [V, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        mul_comm],
    show WithLp.toLp 2 u = n₀ • b ⟨0, hm⟩ by
      rw [hb ⟨0, hm⟩ rfl]; dsimp [v₀]; rw [smul_smul, mul_inv_cancel₀ hn₀.ne', one_smul],
    real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j ⟨0, hm⟩,
    mul_ite, mul_one, mul_zero, Pi.single_apply, eq_comm]

private def liftBlockOrthogonal {m n : ℕ} (_hm : m ≤ n) (V : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if hi : i.val < m then
    (if hj : j.val < m then V ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) else (if i = j then 1 else 0)

private lemma liftBlockOrthogonal_conj_blockWeightDiag {m n : ℕ} (hm : m ≤ n)
    {V : Matrix (Fin m) (Fin m) ℝ} (hVtV : Vᵀ * V = 1) (ρ : ℝ) :
    (liftBlockOrthogonal hm V)ᵀ * blockWeightDiag m n ρ * liftBlockOrthogonal hm V =
      blockWeightDiag m n ρ := by
  classical
  set L := liftBlockOrthogonal hm V; ext j₁ j₂
  rw [blockWeightDiag_apply, blockWeightDiag_def, Matrix.mul_apply]
  have hmul :
      (∑ i : Fin n, (Lᵀ * Matrix.diagonal fun j : Fin n ↦ if j.val < m then 1 else ρ) j₁ i *
        L i j₂) = ∑ i : Fin n, L i j₁ * (if i.val < m then 1 else ρ) * L i j₂ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hmul]
  by_cases hj1 : j₁.val < m <;> by_cases hj2 : j₂.val < m
  · have hadd : m + (n - m) = n := Nat.add_sub_of_le hm
    have hsum : (∑ i : Fin n, L i j₁ * (if i.val < m then 1 else ρ) * L i j₂) =
        ∑ a : Fin m, V a ⟨j₁.val, hj1⟩ * V a ⟨j₂.val, hj2⟩ := by
      rw [← (finCongr hadd).sum_comp, Fin.sum_univ_add]; simp only [finCongr_apply]
      rw [show (∑ i : Fin (n - m), L (Fin.cast hadd (Fin.natAdd m i)) j₁ *
          (if (Fin.cast hadd (Fin.natAdd m i)).val < m then 1 else ρ) *
          L (Fin.cast hadd (Fin.natAdd m i)) j₂) = 0 from
          Finset.sum_eq_zero fun i _ ↦ by
        have hi' : ¬ (Fin.cast hadd (Fin.natAdd m i)).val < m := by simp
        have hne : Fin.cast hadd (Fin.natAdd m i) ≠ j₁ := fun h ↦ hi' (h ▸ hj1)
        simp [L, liftBlockOrthogonal, hne], add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [L, liftBlockOrthogonal, i.isLt, hj1, hj2]
    rw [hsum]; simpa [Matrix.mul_apply, Matrix.one_apply, hj1, Fin.ext_iff] using
      congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩) hVtV
  · rw [ite_eq_right_iff.mpr fun (h : j₁ = j₂) ↦ absurd (h ▸ hj1) hj2]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i.val < m
      · simp [L, liftBlockOrthogonal, hi, hj2]
      · simp [L, liftBlockOrthogonal, hi, show i ≠ j₁ from fun h ↦ hi (h ▸ hj1)]
  · rw [ite_eq_right_iff.mpr fun (h : j₁ = j₂) ↦ absurd (h.symm ▸ hj2) hj1]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i.val < m
      · simp [L, liftBlockOrthogonal, hi, hj1]
      · simp [L, liftBlockOrthogonal, hi, show i ≠ j₂ from fun h ↦ hi (h ▸ hj2)]
  · rw [Finset.sum_eq_single j₁ (fun i _ hne ↦ by
        by_cases hi : i.val < m <;> simp [L, liftBlockOrthogonal, hi, hj1, hne])
      (fun h ↦ absurd (Finset.mem_univ j₁) h)]
    by_cases hj : j₁ = j₂
    · subst hj; simp [L, liftBlockOrthogonal, hj1]
    · simp [L, liftBlockOrthogonal, hj1, hj]

private lemma liftBlockOrthogonal_transpose_mul_self {m n : ℕ} (hm : m ≤ n)
    {V : Matrix (Fin m) (Fin m) ℝ} (hVtV : Vᵀ * V = 1) :
    (liftBlockOrthogonal hm V)ᵀ * liftBlockOrthogonal hm V = 1 := by
  simpa [show blockWeightDiag m n 1 = 1 by
      ext i j; simp [blockWeightDiag_apply, Matrix.one_apply]]
    using liftBlockOrthogonal_conj_blockWeightDiag hm hVtV 1

private lemma liftBlockOrthogonal_transpose_mulVec_pad {m n : ℕ} (hm : m ≤ n)
    (V : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ) :
    (liftBlockOrthogonal hm V)ᵀ *ᵥ
        (fun j : Fin n ↦ if hj : j.val < m then a ⟨j.val, hj⟩ else 0) =
      fun j : Fin n ↦ if hj : j.val < m then (Vᵀ *ᵥ a) ⟨j.val, hj⟩ else 0 := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [← (finCongr (Nat.add_sub_of_le hm)).sum_comp, Fin.sum_univ_add,
    add_eq_left.mpr (Finset.sum_eq_zero fun (_ : Fin (n - m)) _ ↦ by simp)]
  simp only [finCongr_apply]
  by_cases hj : j.val < m <;> simp only [hj, ↓reduceDIte]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [liftBlockOrthogonal, i.isLt, hj]
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [liftBlockOrthogonal, i.isLt, hj]

private lemma bagBasis_transpose_mulVec_baggingMatrix_transpose {m n k : ℕ}
    {B : Fin m → Finset (Fin n)} (hB : IsBagPartition B k) (hk : 0 < k)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQtQ : Qᵀ * Q = 1)
    (hcol : ∀ (j : Fin m) (i : Fin n),
      Q i ⟨j.val, j.isLt.trans_le (hB.bags_le_samples hk)⟩ = (baggingMatrix B k)ᵀ i j)
    (a : Fin m → ℝ) :
    Qᵀ *ᵥ ((baggingMatrix B k)ᵀ *ᵥ a) =
      fun j : Fin n ↦ if hj : j.val < m then a ⟨j.val, hj⟩ else 0 := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [show (∑ i : Fin n, Q i j * ∑ b : Fin m, baggingMatrix B k b i * a b) =
      ∑ b : Fin m, a b * (Qᵀ * Q) ⟨b.val, b.isLt.trans_le (hB.bags_le_samples hk)⟩ j by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Matrix.transpose_apply (baggingMatrix B k) i b, ← hcol b i]; ring, hQtQ]
  by_cases hj : j.val < m <;> simp only [hj, ↓reduceDIte]
  · rw [Finset.sum_eq_single ⟨j.val, hj⟩ (fun b _ hb ↦ by
        rw [Matrix.one_apply_ne fun h ↦ hb (Fin.ext (by simpa using congrArg Fin.val h)),
          mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.one_apply_eq, mul_one]
  · exact Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.one_apply_ne fun h ↦ hj (by rw [← h]; exact b.isLt), mul_zero]

private lemma identDistrib_indicator_of_orthogonal_conj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {c₀ : ℝ} {Z : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hZ : HasLaw Z (stdGaussianMatrix n d) P) {L : Matrix (Fin n) (Fin n) ℝ} (hLtL : Lᵀ * L = 1)
    {φb φ₀ : Matrix (Fin n) (Fin d) ℝ → ℝ} (hφ₀_meas : Measurable φ₀)
    (hconj : ∀ M, φb M = φ₀ (Lᵀ * M)) {Yb Y₀ : Ω → ℝ}
    (hYb_ae : Yb =ᵐ[P] fun ω ↦ φb (Z ω)) (hY₀_ae : Y₀ =ᵐ[P] fun ω ↦ φ₀ (Z ω)) :
    let Zm := hZ.aemeasurable.mk Z; let G := Zm ⁻¹' wishartFloorSet n d c₀
    IdentDistrib (G.indicator Yb) (G.indicator Y₀) P P := by
  intro Zm G; have hZm_m := hZ.aemeasurable.measurable_mk; have hZm_ae := hZ.aemeasurable.ae_eq_mk
  have hZm_law := hZ.congr hZm_ae.symm; have hLLt : L * Lᵀ = 1 := mul_eq_one_comm.mp hLtL
  let ψ₀ : Matrix (Fin n) (Fin d) ℝ → ℝ := (wishartFloorSet n d c₀).indicator φ₀
  have hψ₀_m := hφ₀_meas.indicator (measurableSet_wishartFloorSet n d c₀)
  have hae_b : G.indicator Yb =ᵐ[P] fun ω ↦ ψ₀ (Lᵀ * Zm ω) := by
    filter_upwards [hYb_ae, hZm_ae] with ω hYb hZm
    by_cases hG : ω ∈ G
    · have hG' : Lᵀ * Zm ω ∈ wishartFloorSet n d c₀ :=
        (mul_left_mem_wishartFloorSet_iff (Q := Lᵀ) (by simpa using hLLt) (Zm ω)).mpr hG
      dsimp only [ψ₀]; rw [Set.indicator_of_mem hG, Set.indicator_of_mem hG', hYb, hZm, hconj]
    · have hG' : Lᵀ * Zm ω ∉ wishartFloorSet n d c₀ := by
        rwa [mul_left_mem_wishartFloorSet_iff (Q := Lᵀ) (by simpa using hLLt) (Zm ω)]
      dsimp only [ψ₀]; rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem hG']
  have hae_0 : G.indicator Y₀ =ᵐ[P] fun ω ↦ ψ₀ (Zm ω) := by
    filter_upwards [hY₀_ae, hZm_ae] with ω hY₀ hZm
    by_cases hG : ω ∈ G
    · dsimp only [ψ₀]
      rw [Set.indicator_of_mem hG, Set.indicator_of_mem (hG : Zm ω ∈ _), hY₀, hZm]
    · dsimp only [ψ₀]; rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem (hG : Zm ω ∉ _)]
  exact (IdentDistrib.of_ae_eq (hψ₀_m.comp ((continuous_const.matrix_mul
    continuous_id).measurable.comp hZm_m)).aemeasurable hae_b.symm).symm.trans
    ((((hasLaw_mul_orthogonal_stdGaussianMatrix hZm_law hLtL).identDistrib hZm_law).comp
      hψ₀_m).trans (IdentDistrib.of_ae_eq (hψ₀_m.comp hZm_m).aemeasurable hae_0.symm))


private def singletonBagPartition (m : ℕ) (b : Fin m) : Finset (Fin m) := {b}

private lemma bagLevel_singleton_reduction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n m : ℕ → ℕ} {k : ℕ} {ψ : ℝ} {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (stdGaussianMatrix (n r) (d r)) P) (hψk : (k : ℝ) < ψ) :
    (∀ r, IsBagPartition (singletonBagPartition (m r)) 1) ∧
      IsProportionalAsymptoticRegime d m 1 (ψ / (k : ℝ)) θ₀ ∧
      (∀ r, HasLaw (fun ω ↦ baggingMatrix (B r) k * X r ω) (stdGaussianMatrix (m r) (d r)) P) ∧
      (∀ r ω, interpGainMatrix (B r) k 0 (X r ω) * (baggingMatrix (B r) k)ᵀ =
          interpGainMatrix (singletonBagPartition (m r)) 1 1
            (baggingMatrix (B r) k * X r ω) * (baggingMatrix (singletonBagPartition (m r)) 1)ᵀ ∧
        interpEstimatorMatrix (singletonBagPartition (m r)) 1 1
            (baggingMatrix (B r) k * X r ω) =
          interpGainMatrix (singletonBagPartition (m r)) 1 1
            (baggingMatrix (B r) k * X r ω) *
            (baggingMatrix (singletonBagPartition (m r)) 1)ᵀ) := by
  have hReg' := hReg; rw [isProportionalAsymptoticRegime_iff] at hReg'
  rcases hReg' with ⟨hk, _, hd_pos, hn_pos, hd_top, hrat, htheta⟩
  have hm_pos : ∀ r, 0 < m r := fun r ↦ Nat.pos_of_mul_pos_right ((hB r).sample_eq_mul ▸ hn_pos r)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨fun r ↦ (isBagPartition_iff _ _).mpr ⟨fun _ ↦ Finset.card_singleton _,
      fun _ _ h ↦ Finset.disjoint_singleton.mpr h,
      Finset.ext fun _ ↦ by simp [singletonBagPartition]⟩,
    (isProportionalAsymptoticRegime_iff _ _ _ _ _).mpr ⟨Nat.one_pos, (one_lt_div hk_pos).mpr hψk,
      hd_pos, hm_pos, hd_top, (hrat.div_const (k : ℝ)).congr fun r ↦ by
        rw [(hB r).sample_eq_mul, Nat.cast_mul]; field_simp [hk_pos.ne'], htheta⟩,
    fun r ↦ by
      simpa [Matrix.transpose_transpose] using hasLaw_mul_orthogonal_stdGaussianMatrix
        (Q := (baggingMatrix (B r) k)ᵀ) (hX r)
        (by simpa using baggingMatrix_mul_transpose (hB r) hk),
    fun r ω ↦ ?_⟩
  have hS₁ : baggingMatrix (singletonBagPartition (m r)) 1 = 1 := by
    ext i j; simp [baggingMatrix_apply, singletonBagPartition, Matrix.one_apply, eq_comm]
  refine ⟨?_, by simp [interpEstimatorMatrix_def, hS₁]⟩
  rw [show interpGainMatrix (singletonBagPartition (m r)) 1 1
        (baggingMatrix (B r) k * X r ω) * (baggingMatrix (singletonBagPartition (m r)) 1)ᵀ =
      ((baggingMatrix (B r) k * X r ω)ᵀ * (baggingMatrix (B r) k * X r ω))⁻¹ *
        (baggingMatrix (B r) k * X r ω)ᵀ by
      simp [interpGainMatrix_def, interpWeightMatrix_def, hS₁],
    interpGainMatrix_def, show interpWeightMatrix (B r) k 0 =
      (baggingMatrix (B r) k)ᵀ * baggingMatrix (B r) k by simp [interpWeightMatrix_def],
    show (X r ω)ᵀ * ((baggingMatrix (B r) k)ᵀ * baggingMatrix (B r) k) * X r ω =
      (baggingMatrix (B r) k * X r ω)ᵀ * (baggingMatrix (B r) k * X r ω) by
      simp [Matrix.transpose_mul, Matrix.mul_assoc], Matrix.mul_assoc, ← Matrix.transpose_mul]

private lemma lemma_var_quadratic_tendstoInMeasure_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (stdGaussianMatrix (n r) (d r)) P)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (a : ∀ r, Fin (m r) → ℝ) (ha : ∀ r, a r ≠ 0) :
    TendstoInMeasure P (fun r ω ↦ ((n r : ℝ) / ‖WithLp.toLp 2 (a r)‖ ^ 2) *
        ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (X r ω) *
          (baggingMatrix (B r) k)ᵀ) *ᵥ a r)‖ ^ 2)
      atTop (fun _ ↦ (k : ℝ) / varFixedPointV ψ k ρ) := by
  rw [isProportionalAsymptoticRegime_iff] at hReg
  rcases hReg with ⟨hk, hψ, hd_pos, hn_pos, hd_top, hrat, _⟩
  have hm_pos : ∀ r, 0 < m r := fun r ↦ Nat.pos_of_mul_pos_right ((hB r).sample_eq_mul ▸ hn_pos r)
  choose Q hQ using fun r ↦ exists_orthogonal_bagBlockBasis (hB r) hk
  choose V hV using fun r ↦ exists_orthogonal_col0 (hm_pos r) (a r) (ha r)
  let Qₐ := fun r ↦ Q r * liftBlockOrthogonal ((hB r).bags_le_samples hk) (V r)
  have hQa_orth : ∀ r, (Qₐ r)ᵀ * Qₐ r = 1 := fun r ↦ by
    simp only [Qₐ, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q r)ᵀ, (hQ r).1, Matrix.one_mul,
      liftBlockOrthogonal_transpose_mul_self _ (hV r).1]
  have hQa_a : ∀ r, (Qₐ r)ᵀ *ᵥ ((baggingMatrix (B r) k)ᵀ *ᵥ a r) =
      Pi.single ⟨0, hn_pos r⟩ ‖WithLp.toLp 2 (a r)‖ := fun r ↦ by
    dsimp only [Qₐ]; rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
      bagBasis_transpose_mulVec_baggingMatrix_transpose (hB r) hk (hQ r).1 (hQ r).2.2.1 (a r),
      liftBlockOrthogonal_transpose_mulVec_pad, (hV r).2.2]
    ext j; by_cases hj : j.val < m r
    · simp [hj, Pi.single_apply, Fin.ext_iff]
    · simp [hj, show j ≠ ⟨0, hn_pos r⟩ from fun h ↦ hj (by simpa [h] using hm_pos r)]
  let Z : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ := fun r ω ↦ (Qₐ r)ᵀ * X r ω
  refine (diagWeight_row0_limits hk hρ0 hρ1 hψ hd_pos hd_top hn_pos
    (fun r ↦ (hB r).bags_le_samples hk) hrat (rat_bags_div_samples hk hm_pos hB)
    (fun r ↦ hasLaw_mul_orthogonal_stdGaussianMatrix (hX r) (hQa_orth r))).1.congr_left
    fun r ↦ ae_of_all P fun ω ↦ ?_
  have hQa_inv : Qₐ r * (Qₐ r)ᵀ = 1 := mul_eq_one_comm.mp (hQa_orth r)
  have hA : (X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω =
      (Z r ω)ᵀ * blockWeightDiag (m r) (n r) ρ * Z r ω := by
    refine (conj_transpose_mul_eq hQa_inv (interpWeightMatrix (B r) k ρ) (X r ω)).trans ?_
    rw [show (Qₐ r)ᵀ * interpWeightMatrix (B r) k ρ * Qₐ r =
        (liftBlockOrthogonal ((hB r).bags_le_samples hk) (V r))ᵀ *
          ((Q r)ᵀ * interpWeightMatrix (B r) k ρ * Q r) *
          liftBlockOrthogonal ((hB r).bags_le_samples hk) (V r) by
        simp only [Qₐ, Matrix.transpose_mul, Matrix.mul_assoc],
      (hQ r).2.2.2.1 ρ, liftBlockOrthogonal_conj_blockWeightDiag _ (hV r).1 ρ]
  have hv : (X r ω)ᵀ *ᵥ ((baggingMatrix (B r) k)ᵀ *ᵥ a r) =
      ‖WithLp.toLp 2 (a r)‖ • Z r ω ⟨0, hn_pos r⟩ :=
    calc (X r ω)ᵀ *ᵥ ((baggingMatrix (B r) k)ᵀ *ᵥ a r)
        = ((X r ω)ᵀ * (Qₐ r * (Qₐ r)ᵀ)) *ᵥ ((baggingMatrix (B r) k)ᵀ *ᵥ a r) := by
          rw [hQa_inv, Matrix.mul_one]
      _ = (Z r ω)ᵀ *ᵥ ((Qₐ r)ᵀ *ᵥ ((baggingMatrix (B r) k)ᵀ *ᵥ a r)) := by
          simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
      _ = ‖WithLp.toLp 2 (a r)‖ • Z r ω ⟨0, hn_pos r⟩ := by rw [hQa_a r, transpose_mulVec_single]
  have ha_n : ‖WithLp.toLp 2 (a r)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ ha r (funext fun i ↦ congrArg (·.ofLp i) h)
  set y := ((Z r ω)ᵀ * blockWeightDiag (m r) (n r) ρ * Z r ω)⁻¹ *ᵥ Z r ω ⟨0, hn_pos r⟩
  dsimp only; rw [show (interpGainMatrix (B r) k ρ (X r ω) * (baggingMatrix (B r) k)ᵀ) *ᵥ a r =
      ‖WithLp.toLp 2 (a r)‖ • y by
    rw [interpGainMatrix_def, Matrix.mul_assoc ((_ : Matrix _ _ _)⁻¹), ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hA, hv, Matrix.mulVec_smul],
    show ‖WithLp.toLp 2 (‖WithLp.toLp 2 (a r)‖ • y)‖ ^ 2 =
      ‖WithLp.toLp 2 (a r)‖ ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 by
      change ‖‖WithLp.toLp 2 (a r)‖ • WithLp.toLp 2 y‖ ^ 2 = _
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow]]
  field_simp [ha_n]

/-- **Lemma B.2** (`\label{lem:var}`, `main_thm_proof.tex:81-93`): for any sequence of nonzero
deterministic vectors $a_r \in \mathbb{R}^{m_r}$,
$\frac{n_r}{\|a_r\|_2^2} \|M_r S_r^\top a_r\|_2^2 \xrightarrow{P} \frac{k}{v_*}$, both when
$0 < \rho \le 1$, $\psi > 1$ and in the bag-level regime $\rho = 0$, $\psi > k$. -/
theorem lemma_var_quadratic_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ))
    (a : ∀ r, Fin (m r) → ℝ) (ha : ∀ r, a r ≠ 0) :
    TendstoInMeasure P
      (fun r ω ↦ ((n r : ℝ) / ‖WithLp.toLp 2 (a r)‖ ^ 2) *
        ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (X r ω) *
          (baggingMatrix (B r) k)ᵀ) *ᵥ a r)‖ ^ 2)
      atTop (fun _ ↦ (k : ℝ) / varFixedPointV ψ k ρ) := by
  rcases hρ with ⟨hρ0, hρ1⟩ | ⟨rfl, hψk⟩
  · exact lemma_var_quadratic_tendstoInMeasure_pos hReg hB hX hρ0 hρ1 a ha
  · have hk : 0 < k := (isProportionalAsymptoticRegime_iff _ _ _ _ _).mp hReg |>.1
    have hψk_gt1 : 1 < ψ / (k : ℝ) := (one_lt_div (Nat.cast_pos.mpr hk)).mpr hψk
    obtain ⟨hB₁, hReg₁, hZ_law, hG_eq⟩ := bagLevel_singleton_reduction hReg hB hX hψk
    have hlim := tendstoInMeasure_const_mul (k : ℝ)
      (lemma_var_quadratic_tendstoInMeasure_pos hReg₁ hB₁ hZ_law zero_lt_one le_rfl a ha)
    rw [varFixedPointV_bagSize_one zero_le_one hψk_gt1, ← varFixedPointV_rho_zero hk hψk,
      Nat.cast_one, mul_one_div] at hlim
    refine hlim.congr_left fun r ↦ ae_of_all P fun ω ↦ ?_; dsimp only
    rw [← (hG_eq r ω).1, show (n r : ℝ) = (k : ℝ) * (m r : ℝ) by
      rw [(hB r).sample_eq_mul, Nat.cast_mul, mul_comm]]; ring

private lemma exists_orthogonal_bagSwap {m n k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) (hm_pos : 0 < m) (ρ : ℝ) (b : Fin m) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧
      U * interpWeightMatrix B k ρ * Uᵀ = interpWeightMatrix B k ρ ∧
      U *ᵥ ((baggingMatrix B k)ᵀ *ᵥ Pi.single ⟨0, hm_pos⟩ (1 : ℝ)) =
        (baggingMatrix B k)ᵀ *ᵥ Pi.single b (1 : ℝ) := by
  obtain ⟨Q, hQ⟩ := exists_orthogonal_bagBlockBasis hB hk; let eb : Fin m → ℝ := Pi.single b 1
  obtain ⟨V, hVtV, hVVt, hVeb⟩ :=
    exists_orthogonal_col0 hm_pos eb (fun h ↦ by simpa [eb] using congrArg (· b) h)
  have heb_n : ‖WithLp.toLp 2 eb‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 eb‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [eb, Real.norm_eq_abs, Pi.single_apply]
    nlinarith [norm_nonneg (WithLp.toLp 2 eb)]
  let L := liftBlockOrthogonal (hB.bags_le_samples hk) V
  have hLt : L = (liftBlockOrthogonal (hB.bags_le_samples hk) Vᵀ)ᵀ := by
    ext i j; by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> by_cases hij : i = j <;>
      simp [L, liftBlockOrthogonal, hi, hj, hij, eq_comm]
  let U : Matrix (Fin n) (Fin n) ℝ := Q * L * Qᵀ; refine ⟨U, ?_, ?_, ?_⟩
  · simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ, hQ.1, Matrix.one_mul, ← Matrix.mul_assoc Lᵀ,
      liftBlockOrthogonal_transpose_mul_self _ hVtV, Matrix.one_mul, hQ.2.1]
  · calc U * interpWeightMatrix B k ρ * Uᵀ
        = Q * (L * (Qᵀ * interpWeightMatrix B k ρ * Q) * Lᵀ) * Qᵀ := by
          simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Q * Qᵀ) * interpWeightMatrix B k ρ * (Q * Qᵀ) := by
          rw [hQ.2.2.2.1 ρ, hLt, Matrix.transpose_transpose,
            liftBlockOrthogonal_conj_blockWeightDiag
              _ (by simpa [Matrix.transpose_transpose] using hVVt) ρ, ← hQ.2.2.2.1 ρ]
          simp only [Matrix.mul_assoc]
      _ = interpWeightMatrix B k ρ := by rw [hQ.2.1, Matrix.one_mul, Matrix.mul_one]
  · have hLe0 : L *ᵥ (fun j : Fin n ↦ if hj : j.val < m then
          (Pi.single ⟨0, hm_pos⟩ (1 : ℝ) : Fin m → ℝ) ⟨j.val, hj⟩ else 0) =
        fun j : Fin n ↦ if hj : j.val < m then eb ⟨j.val, hj⟩ else 0 := by
      rw [hLt, liftBlockOrthogonal_transpose_mulVec_pad, Matrix.transpose_transpose,
        show V *ᵥ Pi.single ⟨0, hm_pos⟩ (1 : ℝ) = eb from by
          rw [← heb_n, ← hVeb, Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]]
    dsimp only [U]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      bagBasis_transpose_mulVec_baggingMatrix_transpose hB hk hQ.1 hQ.2.2.1 _, hLe0,
      ← bagBasis_transpose_mulVec_baggingMatrix_transpose hB hk hQ.1 hQ.2.2.1 eb,
      Matrix.mulVec_mulVec, hQ.2.1, Matrix.one_mulVec]

private lemma baggingMatrix_mul_row_eq {m n d k : ℕ} (B : Fin m → Finset (Fin n))
    (M : Matrix (Fin n) (Fin d) ℝ) (b : Fin m) :
    (baggingMatrix B k * M) b = Mᵀ *ᵥ ((baggingMatrix B k)ᵀ *ᵥ Pi.single b (1 : ℝ)) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, transpose_mulVec_single, one_smul]

private lemma interpEstimator_mulVec_single {m n d k : ℕ} (B : Fin m → Finset (Fin n)) (ρ : ℝ)
    (M : Matrix (Fin n) (Fin d) ℝ) (b : Fin m) :
    (interpGainMatrix B k ρ M * (baggingMatrix B k)ᵀ) *ᵥ Pi.single b (1 : ℝ) =
      (Mᵀ * interpWeightMatrix B k ρ * M)⁻¹ *ᵥ (baggingMatrix B k * M) b := by
  rw [interpGainMatrix_def, Matrix.mul_assoc ((_ : Matrix _ _ _)⁻¹), ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, baggingMatrix_mul_row_eq]

private lemma tendstoInMeasure_avg_bagQuadratic_of_row0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hk : 0 < k) (_hρ0 : 0 < ρ) (_hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop) (hn_pos : ∀ r, 0 < n r)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k) (hX : ∀ r, HasLaw (X r) (stdGaussianMatrix (n r) (d r)) P)
    (hm_pos : ∀ r, 0 < m r) (F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℝ → (Fin (d r) → ℝ) → ℝ)
    (hF_meas : ∀ r, Measurable fun p : Matrix (Fin (d r)) (Fin (d r)) ℝ × (Fin (d r) → ℝ) ↦
      F r p.1 p.2)
    {L : ℝ} (hF0 : ∀ (Z : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ),
      (∀ r, HasLaw (Z r) (stdGaussianMatrix (n r) (d r)) P) →
      TendstoInMeasure P (fun r ω ↦ F r ((Z r ω)ᵀ * blockWeightDiag (m r) (n r) ρ * Z r ω)
        (Z r ω ⟨0, hn_pos r⟩)) atTop (fun _ ↦ L))
    (hbd : ∀ c₀ > 0, ∃ C : ℝ, ∀ᶠ r in atTop, ∀ M ∈ wishartFloorSet (n r) (d r) c₀,
      (F r (Mᵀ * interpWeightMatrix (B r) k ρ * M)
        ((baggingMatrix (B r) k * M) ⟨0, hm_pos r⟩)) ^ 2 ≤ C) :
    TendstoInMeasure P (fun r ω ↦ (m r : ℝ)⁻¹ * ∑ b : Fin (m r),
        F r ((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω) ((baggingMatrix (B r) k * X r ω) b))
      atTop (fun _ ↦ L) := by
  obtain ⟨c₀, _, hc₀, _, hGtmp_c, _, _, hGtmp_ae⟩ :=
    exists_wishart_quadratic_floor hd_pos hd_top hψ hrat hX
  let Xm := fun r ↦ (hX r).aemeasurable.mk (X r)
  have hXm_meas := fun r ↦ (hX r).aemeasurable.measurable_mk
  have hXm_ae : ∀ r, X r =ᵐ[P] Xm r := fun r ↦ (hX r).aemeasurable.ae_eq_mk
  let G : ℕ → Set Ω := fun r ↦ Xm r ⁻¹' wishartFloorSet (n r) (d r) c₀
  have hG_meas := fun r ↦ (measurableSet_wishartFloorSet (n r) (d r) c₀).preimage (hXm_meas r)
  have hG_c : Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0) := hGtmp_c.congr fun r ↦
    measure_congr (((hGtmp_ae r).and (hXm_ae r)).mono fun _ ⟨h1, h2⟩ ↦
      not_congr (by simpa [G, h2] using h1))
  let φ : ∀ r, Fin (m r) → Matrix (Fin (n r)) (Fin (d r)) ℝ → ℝ := fun r b M ↦
    F r (Mᵀ * interpWeightMatrix (B r) k ρ * M) ((baggingMatrix (B r) k * M) b)
  have hφ_meas : ∀ r b, Measurable (φ r b) := fun r b ↦ (hF_meas r).comp <|
    ((((Continuous.matrix_transpose continuous_id).matrix_mul continuous_const).matrix_mul
      continuous_id).measurable).prodMk
      ((continuous_apply b).comp (continuous_const.matrix_mul continuous_id)).measurable
  let Y : ∀ r, Fin (m r) → Ω → ℝ := fun r b ω ↦ φ r b (Xm r ω)
  have hY_meas : ∀ r b, AEStronglyMeasurable (Y r b) P :=
    fun r b ↦ ((hφ_meas r b).comp (hXm_meas r)).aestronglyMeasurable
  choose Q hQ using fun r ↦ exists_orthogonal_bagBlockBasis (hB r) hk
  let Z : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ := fun r ω ↦ (Q r)ᵀ * X r ω
  have hY0_conv : TendstoInMeasure P (fun r ω ↦ Y r ⟨0, hm_pos r⟩ ω) atTop (fun _ ↦ L) := by
    refine (hF0 Z fun r ↦ hasLaw_mul_orthogonal_stdGaussianMatrix (hX r) (hQ r).1).congr_left
      fun r ↦ (hXm_ae r).mono fun ω hXeq ↦ ?_
    have hA := (conj_transpose_mul_eq (hQ r).2.1 (interpWeightMatrix (B r) k ρ) (X r ω)).trans
      (by rw [(hQ r).2.2.2.1 ρ])
    have h1' : (fun j : Fin (n r) ↦ if hj : j.val < m r then
          (Pi.single ⟨0, hm_pos r⟩ (1 : ℝ) : Fin (m r) → ℝ) ⟨j.val, hj⟩ else 0) =
        Pi.single ⟨0, hn_pos r⟩ (1 : ℝ) := funext fun j ↦ by
      by_cases hj : j.val < m r
      · simp [hj, Pi.single_apply, Fin.ext_iff]
      · simp [hj, show j ≠ ⟨0, hn_pos r⟩ from fun h ↦ hj (by simpa [h] using hm_pos r)]
    have hv : (baggingMatrix (B r) k * X r ω) ⟨0, hm_pos r⟩ = Z r ω ⟨0, hn_pos r⟩ :=
      calc (baggingMatrix (B r) k * X r ω) ⟨0, hm_pos r⟩
          = ((X r ω)ᵀ * (Q r * (Q r)ᵀ)) *ᵥ
              ((baggingMatrix (B r) k)ᵀ *ᵥ Pi.single ⟨0, hm_pos r⟩ (1 : ℝ)) := by
            rw [baggingMatrix_mul_row_eq, (hQ r).2.1, Matrix.mul_one]
        _ = (Z r ω)ᵀ *ᵥ ((Q r)ᵀ *ᵥ ((baggingMatrix (B r) k)ᵀ *ᵥ Pi.single ⟨0, hm_pos r⟩ 1)) :=
            by simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose,
              ← Matrix.mulVec_mulVec]
        _ = Z r ω ⟨0, hn_pos r⟩ := by
            rw [bagBasis_transpose_mulVec_baggingMatrix_transpose (hB r) hk (hQ r).1 (hQ r).2.2.1,
              h1', transpose_mulVec_single, one_smul]
    dsimp only [Y, φ]; rw [← hXeq, hA, hv]
  have hident : ∀ r (b : Fin (m r)), IdentDistrib (fun ω ↦ (G r).indicator (Y r b) ω)
      (fun ω ↦ (G r).indicator (Y r ⟨0, hm_pos r⟩) ω) P P := fun r b ↦ by
    obtain ⟨U, hUtU, hUEUt, hUvec⟩ := exists_orthogonal_bagSwap (hB r) hk (hm_pos r) ρ b
    refine identDistrib_indicator_of_orthogonal_conj (hX r) hUtU (hφ_meas r ⟨0, hm_pos r⟩)
      (fun M ↦ ?_) ((hXm_ae r).mono fun _ h ↦ by dsimp only [Y]; rw [h])
      ((hXm_ae r).mono fun _ h ↦ by dsimp only [Y]; rw [h])
    dsimp only [φ]
    rw [show Mᵀ * interpWeightMatrix (B r) k ρ * M =
        (Uᵀ * M)ᵀ * interpWeightMatrix (B r) k ρ * (Uᵀ * M) by
      conv_lhs => rw [← hUEUt]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
      show (baggingMatrix (B r) k * M) b = (baggingMatrix (B r) k * (Uᵀ * M)) ⟨0, hm_pos r⟩ by
      rw [baggingMatrix_mul_row_eq, baggingMatrix_mul_row_eq, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, hUvec]]
  obtain ⟨C, hC_ev⟩ := hbd c₀ hc₀
  have hsq : ∀ᶠ r in atTop, Integrable (fun ω ↦ ((G r).indicator (Y r ⟨0, hm_pos r⟩) ω) ^ 2) P ∧
      ∫ ω, ((G r).indicator (Y r ⟨0, hm_pos r⟩) ω) ^ 2 ∂P ≤ max C 0 := by
    filter_upwards [hC_ev] with r hr
    have hbd_pw : ∀ ω, ((G r).indicator (Y r ⟨0, hm_pos r⟩) ω) ^ 2 ≤ max C 0 := fun ω ↦ by
      by_cases hω : ω ∈ G r
      · rw [Set.indicator_of_mem hω]; exact (hr (Xm r ω) hω).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hω, zero_pow two_ne_zero]; exact le_max_right _ _
    have hint : Integrable (fun ω ↦ ((G r).indicator (Y r ⟨0, hm_pos r⟩) ω) ^ 2) P :=
      (integrable_const (max C 0)).mono' (((hY_meas r ⟨0, hm_pos r⟩).indicator (hG_meas r)).pow 2)
        (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_pw ω)
    exact ⟨hint, (integral_mono hint (integrable_const (max C 0)) hbd_pw).trans_eq (by simp)⟩
  exact (tendstoInMeasure_avg_of_identDistrib_on_goodEvent hm_pos hG_meas hG_c hY_meas hY0_conv
    hident hsq).congr_left fun r ↦ (hXm_ae r).mono fun ω hXeq ↦ by
      dsimp only [Y, φ]; simp_rw [hXeq]

private lemma tendstoInMeasure_frobenius_interpEstimatorMatrix_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (stdGaussianMatrix (n r) (d r)) P) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    TendstoInMeasure P (fun r ω ↦ ((interpEstimatorMatrix (B r) k ρ (X r ω))ᵀ *
        interpEstimatorMatrix (B r) k ρ (X r ω)).trace)
      atTop (fun _ ↦ (varFixedPointV ψ k ρ)⁻¹) := by
  have hReg' := hReg; rw [isProportionalAsymptoticRegime_iff] at hReg'
  rcases hReg' with ⟨hk, hψ, hd_pos, hn_pos, hd_top, hrat, _⟩
  have hm_pos : ∀ r, 0 < m r := fun r ↦ Nat.pos_of_mul_pos_right ((hB r).sample_eq_mul ▸ hn_pos r)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℝ → (Fin (d r) → ℝ) → ℝ :=
    fun r A v ↦ (n r : ℝ) * ‖WithLp.toLp 2 (A⁻¹ *ᵥ v)‖ ^ 2
  have havg := tendstoInMeasure_const_mul (k : ℝ)⁻¹ (tendstoInMeasure_avg_bagQuadratic_of_row0 hk
    hρ0 hρ1 hψ hd_pos hd_top hn_pos hrat hB hX hm_pos F
    (fun r ↦ measurable_const.mul <| (continuous_norm.pow 2).measurable.comp <|
      (WithLp.measurable_toLp 2 _).comp <|
        measurable_matrix_mulVec (TauCeti.measurable_matrix_inv.comp measurable_fst)
          measurable_snd)
    (fun Z hZ ↦ (diagWeight_row0_limits hk hρ0 hρ1 hψ hd_pos hd_top hn_pos
      (fun r ↦ (hB r).bags_le_samples hk) hrat (rat_bags_div_samples hk hm_pos hB) hZ).1)
    fun c₀ hc₀ ↦ ⟨(2 * ψ / (ρ * c₀)) ^ 2, by
      filter_upwards [hrat.eventually (gt_mem_nhds (by linarith : ψ < 2 * ψ))] with r hr M hM
      have hb := norm_interpGainMatrix_transpose_baggingMatrix_mulVec_sq_le (hB r) hk hρ0 hρ1
        (mul_pos hc₀ (Nat.cast_pos.mpr (hd_pos r)))
        (fun v ↦ by simpa [mul_assoc] using (mem_wishartFloorSet_iff.mp hM).2 v)
        (Pi.single (⟨0, hm_pos r⟩ : Fin (m r)) (1 : ℝ))
      rw [show ‖WithLp.toLp 2 (Pi.single (⟨0, hm_pos r⟩ : Fin (m r)) (1 : ℝ) :
          Fin (m r) → ℝ)‖ ^ 2 = 1 by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, Pi.single_apply], mul_one,
        interpEstimator_mulVec_single] at hb
      have hdr : (0 : ℝ) < d r := Nat.cast_pos.mpr (hd_pos r)
      have hF_le : F r (Mᵀ * interpWeightMatrix (B r) k ρ * M)
          ((baggingMatrix (B r) k * M) ⟨0, hm_pos r⟩) ≤ 2 * ψ / (ρ * c₀) :=
        (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans <| le_trans (le_of_eq <| by
          field_simp [hdr.ne', hρ0.ne', hc₀.ne'])
          (div_le_div_of_nonneg_right hr.le (by positivity))
      exact sq_le_sq' (by linarith [(show 0 ≤ 2 * ψ / (ρ * c₀) by positivity),
        (show 0 ≤ F r (Mᵀ * interpWeightMatrix (B r) k ρ * M)
          ((baggingMatrix (B r) k * M) ⟨0, hm_pos r⟩) by dsimp [F]; positivity)]) hF_le⟩)
  rw [show (k : ℝ)⁻¹ * ((k : ℝ) / varFixedPointV ψ k ρ) = (varFixedPointV ψ k ρ)⁻¹ by
    field_simp [hk_pos.ne']] at havg
  refine havg.congr_left fun r ↦ ae_of_all P fun ω ↦ ?_; dsimp only [F]
  rw [trace_transpose_interpEstimatorMatrix_mul_self ρ (X r ω) (hB r) hk,
    trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm]
  simp_rw [(show ∀ b : Fin (m r),
      (∑ i : Fin (d r), ((interpGainMatrix (B r) k ρ (X r ω) *
        (baggingMatrix (B r) k)ᵀ) i b) ^ 2) =
      ‖WithLp.toLp 2 (((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹ *ᵥ
        (baggingMatrix (B r) k * X r ω) b)‖ ^ 2 from fun b ↦ by
    rw [← interpEstimator_mulVec_single, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Real.norm_eq_abs, sq_abs]),
    ← Finset.mul_sum, show (n r : ℝ) = (k : ℝ) * (m r : ℝ) by
      rw [(hB r).sample_eq_mul, Nat.cast_mul, mul_comm]]
  field_simp [hk_pos.ne', (Nat.cast_pos.mpr (hm_pos r)).ne']

/-- Variance Frobenius-norm limit (`main_thm_proof.tex:96`):
$\mathrm{tr}(B_{\mathrm{est}, r}^\top B_{\mathrm{est}, r}) \xrightarrow{P} v_*^{-1}$ both when
$0 < \rho \le 1$, $\psi > 1$ and in the bag-level regime $\rho = 0$, $\psi > k$. -/
theorem tendstoInMeasure_frobenius_interpEstimatorMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ)) :
    TendstoInMeasure P
      (fun r ω ↦ ((interpEstimatorMatrix (B r) k ρ (X r ω))ᵀ *
        interpEstimatorMatrix (B r) k ρ (X r ω)).trace)
      atTop (fun _ ↦ (varFixedPointV ψ k ρ)⁻¹) := by
  rcases hρ with ⟨hρ0, hρ1⟩ | ⟨rfl, hψk⟩
  · exact tendstoInMeasure_frobenius_interpEstimatorMatrix_pos hReg hB hX hρ0 hρ1
  · have hk : 0 < k := (isProportionalAsymptoticRegime_iff _ _ _ _ _).mp hReg |>.1
    have hψk_gt1 : 1 < ψ / (k : ℝ) := (one_lt_div (Nat.cast_pos.mpr hk)).mpr hψk
    obtain ⟨hB₁, hReg₁, hZ_law, hG_eq⟩ := bagLevel_singleton_reduction hReg hB hX hψk
    have hres := tendstoInMeasure_frobenius_interpEstimatorMatrix_pos hReg₁ hB₁ hZ_law
      zero_lt_one le_rfl
    rw [varFixedPointV_bagSize_one zero_le_one hψk_gt1, ← varFixedPointV_rho_zero hk hψk] at hres
    refine hres.congr_left fun r ↦ ae_of_all P fun ω ↦ ?_; dsimp only
    rw [trace_transpose_interpEstimatorMatrix_mul_self 0 (X r ω) (hB r) hk,
      (hG_eq r ω).2, ← (hG_eq r ω).1]

end VarianceQuadraticAndFrobenius

/-! ### 5. Schur-complement weighted resolvent trace limits -/

section SchurComplementTraceLimits

/-- Algebraic product identities relating `interpWeightMatrix`, `interpLambdaMatrix`, and the
bag projection `Sᵀ * S`. -/
theorem interpWeight_lambda_mul_relations {m n k : ℕ}
    {B : Fin m → Finset (Fin n)} (hB : IsBagPartition B k) (hk : 0 < k) (ρ : ℝ) :
    interpLambdaMatrix B k ρ * interpWeightMatrix B k ρ = ρ • interpLambdaMatrix B k ρ ∧
      interpWeightMatrix B k ρ * interpWeightMatrix B k ρ =
        (baggingMatrix B k)ᵀ * baggingMatrix B k + ρ • interpLambdaMatrix B k ρ := by
  set P := (baggingMatrix B k)ᵀ * baggingMatrix B k
  have hP2 : P * P = P := transpose_baggingMatrix_mul_idem hB hk
  have hsub : interpWeightMatrix B k ρ = P + interpLambdaMatrix B k ρ := eq_add_of_sub_eq' <| by
    simpa [P] using congrArg Neg.neg (sub_interpWeightMatrix_eq_neg_interpLambdaMatrix B k ρ)
  have h1 : interpLambdaMatrix B k ρ * interpWeightMatrix B k ρ =
      ρ • interpLambdaMatrix B k ρ := by
    have hQ2 : (1 - P) * (1 - P) = 1 - P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]; abel
    dsimp only [P] at hQ2
    rw [hsub, Matrix.mul_add, interpLambdaMatrix_def, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.one_mul, hP2, sub_self, smul_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, hQ2,
      smul_smul]
  exact ⟨h1, by rw [hsub, Matrix.add_mul, Matrix.mul_add, hP2,
    show P * interpLambdaMatrix B k ρ = 0 by
      rw [interpLambdaMatrix_def, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hP2, sub_self,
        smul_zero], add_zero, ← hsub, h1]⟩

/-- Traces of the bag projection `Sᵀ * S` and `interpLambdaMatrix B k ρ`. -/
theorem trace_bagProj_and_lambda {m n k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) (ρ : ℝ) :
    ((baggingMatrix B k)ᵀ * baggingMatrix B k).trace = (m : ℝ) ∧
      (interpLambdaMatrix B k ρ).trace = ρ * ((n : ℝ) - (m : ℝ)) :=
  have hP : ((baggingMatrix B k)ᵀ * baggingMatrix B k).trace = (m : ℝ) := by
    rw [Matrix.trace_mul_comm, baggingMatrix_mul_transpose hB hk, Matrix.trace_one,
      Fintype.card_fin]
  ⟨hP, by rw [interpLambdaMatrix_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, hP, smul_eq_mul]⟩

private lemma rat_bag_dim_tendsto {d n m : ℕ → ℕ} {k : ℕ} {ψ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} (hk : 0 < k)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k) :
    Tendsto (fun r ↦ (m r : ℝ) / (d r : ℝ)) atTop (𝓝 (ψ / (k : ℝ))) ∧
      Tendsto (fun r ↦ ((n r : ℝ) - (m r : ℝ)) / (d r : ℝ)) atTop
        (𝓝 (ψ * ((k : ℝ) - 1) / (k : ℝ))) := by
  have hmd : Tendsto (fun r ↦ (m r : ℝ) / (d r : ℝ)) atTop (𝓝 (ψ / (k : ℝ))) :=
    (hrat.div_const (k : ℝ)).congr fun r ↦ by
      rw [(hB r).sample_eq_mul, Nat.cast_mul]; field_simp [(Nat.cast_pos.mpr hk).ne']
  rw [show ψ * ((k : ℝ) - 1) / (k : ℝ) = ψ - ψ / (k : ℝ) by field_simp]
  exact ⟨hmd, (hrat.sub hmd).congr fun r ↦ (sub_div _ _ _).symm⟩

private lemma quadWeight_split_row0_rankOne {m n d k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) (hm : 0 < m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (M : Matrix (Fin n) (Fin d) ℝ) :
    let g : Fin d → ℝ := (baggingMatrix B k * M) ⟨0, hm⟩
    ∃ H : Matrix (Fin d) (Fin d) ℝ, H.PosSemidef ∧
      Mᵀ * interpWeightMatrix B k ρ * M = H + Matrix.vecMulVec g g := by
  set S := baggingMatrix B k; set E := interpWeightMatrix B k ρ
  set u : Fin n → ℝ := Sᵀ *ᵥ Pi.single ⟨0, hm⟩ 1; set D := E - Matrix.vecMulVec u u
  have hu_dot : ∀ w : Fin n → ℝ, u ⬝ᵥ w = (S *ᵥ w) ⟨0, hm⟩ := fun w ↦ by
    rw [show u = S ⟨0, hm⟩ by rw [show u = Sᵀ *ᵥ Pi.single ⟨0, hm⟩ 1 from rfl,
      transpose_mulVec_single, one_smul]]; rfl
  have hu_sq : ∑ i, u i ^ 2 = 1 := by
    simpa [dotProduct, sq] using (show u ⬝ᵥ u = 1 by
      rw [hu_dot, show u = Sᵀ *ᵥ Pi.single ⟨0, hm⟩ 1 from rfl, Matrix.mulVec_mulVec,
        baggingMatrix_mul_transpose hB hk, Matrix.one_mulVec, Pi.single_eq_same])
  have hD_psd : D.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
    rw [Matrix.isHermitian_iff_isSymm]; change Dᵀ = D
    rw [show Dᵀ = Eᵀ - (Matrix.vecMulVec u u)ᵀ from Matrix.transpose_sub _ _,
      transpose_interpWeightMatrix]
    congr 1; ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun w ↦ by
    simp only [star_trivial, D, Matrix.sub_mulVec, dotProduct_sub, mulVec_vecMulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_comm w u, ← sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w; rw [hu_sq, one_mul] at hcs
    have hcs' : (u ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ w := by simpa [dotProduct, sq] using hcs
    have hS_ge : (u ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ ((Sᵀ * S) *ᵥ w) := by
      rw [hu_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simpa [dotProduct, sq] using Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _)
        (Finset.mem_univ (⟨0, hm⟩ : Fin m))
    rw [show w ⬝ᵥ (E *ᵥ w) = ρ * (w ⬝ᵥ w) + (1 - ρ) * (w ⬝ᵥ ((Sᵀ * S) *ᵥ w)) by
      simp [E, S, interpWeightMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]]; nlinarith⟩
  have hDt : Dᵀ = D := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD_psd.isHermitian.eq
  have hrank : Mᵀ * Matrix.vecMulVec u u * M =
      Matrix.vecMulVec ((S * M) ⟨0, hm⟩) ((S * M) ⟨0, hm⟩) := by
    rw [baggingMatrix_mul_row_eq, show (baggingMatrix B k)ᵀ *ᵥ Pi.single ⟨0, hm⟩ (1 : ℝ) = u
      from rfl]
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨Mᵀ * D * M, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
    rw [Matrix.isHermitian_iff_isSymm]; change (Mᵀ * D * M)ᵀ = Mᵀ * D * M
    simp [Matrix.transpose_mul, hDt, Matrix.mul_assoc], fun v ↦ by
    simp only [star_trivial]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simpa [star_trivial] using hD_psd.dotProduct_mulVec_nonneg (M *ᵥ v)⟩,
    by rw [← hrank]; simp only [D, Matrix.mul_sub, Matrix.sub_mul]; abel⟩

/-- Convergence in probability of the normalized bag-projection resolvent trace
$\frac{1}{d_r} \mathrm{tr}\bigl((X_r^\top E_r X_r)^{-1} (X_r^\top S_r^\top S_r X_r)\bigr)
\xrightarrow{P} \frac{\psi}{k (1 + u_*)}$ when $0 < \rho \le 1$ and $\psi > 1$. -/
theorem tendstoInMeasure_div_trace_quadWeight_mul_bagProj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop) (hn_pos : ∀ r, 0 < n r)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (d r : ℝ)⁻¹ *
        (((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹ *
          ((X r ω)ᵀ * ((baggingMatrix (B r) k)ᵀ * baggingMatrix (B r) k) * X r ω)).trace)
      atTop (fun _ ↦ ψ / ((k : ℝ) * (1 + varFixedPointU ψ k ρ))) := by
  have hm_pos : ∀ r, 0 < m r := fun r ↦ Nat.pos_of_mul_pos_right ((hB r).sample_eq_mul ▸ hn_pos r)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℝ → (Fin (d r) → ℝ) → ℝ :=
    fun _ A v ↦ v ⬝ᵥ (A⁻¹ *ᵥ v)
  have hprod := tendstoInMeasure_mul
    (tendstoInMeasure_seq (rat_bag_dim_tendsto hk hrat hB).1)
    (tendstoInMeasure_avg_bagQuadratic_of_row0 hk hρ0 hρ1 hψ hd_pos hd_top hn_pos hrat hB hX
      hm_pos F (fun r ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).mul <| (measurable_pi_apply i).comp <|
          measurable_matrix_mulVec (TauCeti.measurable_matrix_inv.comp measurable_fst)
            measurable_snd)
      (fun Z hZ ↦ (diagWeight_row0_limits hk hρ0 hρ1 hψ hd_pos hd_top hn_pos
        (fun r ↦ (hB r).bags_le_samples hk) hrat (rat_bags_div_samples hk hm_pos hB) hZ).2)
      fun c₀ hc₀ ↦ ⟨1, Eventually.of_forall fun r M hM ↦ by
        have hpd := (posDef_quadWeight_of_quadFloor (hB r) hk hρ0 hρ1
          (mul_pos hc₀ (Nat.cast_pos.mpr (hd_pos r)))
          (fun v ↦ by simpa [mul_assoc] using (mem_wishartFloorSet_iff.mp hM).2 v)).1
        obtain ⟨H, hH_psd, hsplit⟩ := quadWeight_split_row0_rankOne (hB r) hk (hm_pos r) hρ0.le
          hρ1 M
        rw [hsplit] at hpd
        obtain ⟨hlo, hhi⟩ := dotProduct_inv_posDef_le_one_of_add_rankOne hH_psd _ hpd
        rw [← hsplit] at hlo hhi; change 0 ≤ F r _ _ at hlo; change F r _ _ ≤ 1 at hhi
        nlinarith⟩)
  rw [show (ψ / (k : ℝ)) * (1 + varFixedPointU ψ k ρ)⁻¹ =
      ψ / ((k : ℝ) * (1 + varFixedPointU ψ k ρ)) by
    field_simp [hk_pos.ne', (add_pos one_pos (varFixedPointU_pos hk (Or.inl ⟨hρ0, hψ⟩))).ne']]
    at hprod
  refine hprod.congr_left fun r ↦ ae_of_all P fun ω ↦ ?_
  dsimp only [F]; set S := baggingMatrix (B r) k
  rw [show (((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹ *
        ((X r ω)ᵀ * (Sᵀ * S) * X r ω)).trace = ∑ b : Fin (m r), (S * X r ω) b ⬝ᵥ
          (((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹ *ᵥ (S * X r ω) b) by
      rw [show (X r ω)ᵀ * (Sᵀ * S) * X r ω = (S * X r ω)ᵀ * (S * X r ω) by
        simp [Matrix.transpose_mul, Matrix.mul_assoc], ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rfl]
  field_simp [(Nat.cast_pos.mpr (hm_pos r)).ne']

/-- Convergence in probability of
$\frac{1}{d_r} \mathrm{tr}\bigl((X_r^\top E_r X_r)^{-1} (X_r^\top \Lambda_r X_r)\bigr)
\xrightarrow{P} 1 - \frac{\psi}{k (1 + u_*)}$ when $0 < \rho \le 1$ and $\psi > 1$. -/
theorem tendstoInMeasure_div_trace_quadWeight_mul_lambda {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop) (hn_pos : ∀ r, 0 < n r)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (d r : ℝ)⁻¹ *
        (((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹ *
          ((X r ω)ᵀ * interpLambdaMatrix (B r) k ρ * X r ω)).trace)
      atTop (fun _ ↦ 1 - ψ / ((k : ℝ) * (1 + varFixedPointU ψ k ρ))) := by
  obtain ⟨c₀, _, hc₀, _, hGc, _, hG_on, _⟩ :=
    exists_wishart_quadratic_floor hd_pos hd_top hψ hrat hX
  refine tendstoInMeasure_of_eqOn_goodEvent_ae hGc
    (tendstoInMeasure_sub (tendstoInMeasure_const_fn 1)
      (tendstoInMeasure_div_trace_quadWeight_mul_bagProj hk hρ0 hρ1 hψ
        hd_pos hd_top hn_pos hrat hB hX)) fun r ↦ ae_of_all P fun ω hω ↦ ?_
  have hpd := (posDef_quadWeight_of_quadFloor (hB r) hk hρ0 hρ1
    (mul_pos hc₀ (Nat.cast_pos.mpr (hd_pos r)))
    (fun v ↦ by simpa [mul_assoc] using (hG_on r ω hω).2 v)).1
  set A := (X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω
  rw [show (X r ω)ᵀ * interpLambdaMatrix (B r) k ρ * X r ω =
      A - (X r ω)ᵀ * ((baggingMatrix (B r) k)ᵀ * baggingMatrix (B r) k) * X r ω by
      rw [show interpLambdaMatrix (B r) k ρ =
          interpWeightMatrix (B r) k ρ - (baggingMatrix (B r) k)ᵀ * baggingMatrix (B r) k by
        rw [← neg_neg (interpLambdaMatrix (B r) k ρ),
          ← sub_interpWeightMatrix_eq_neg_interpLambdaMatrix (B r) k ρ, neg_sub]]
      simp only [A, Matrix.mul_sub, Matrix.sub_mul],
    Matrix.mul_sub, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hpd.isUnit),
    Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, mul_sub,
    inv_mul_cancel₀ (Nat.cast_pos.mpr (hd_pos r)).ne']

/-- Convergence in probability of the normalized Schur-complement trace
$\frac{1}{d_r} \mathrm{tr}\bigl(E_r - E_r X_r (X_r^\top E_r X_r)^{-1} X_r^\top E_r\bigr)
\xrightarrow{P} u_*$ when $0 < \rho \le 1$ and $\psi > 1$. -/
theorem tendstoInMeasure_div_trace_schurQ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop) (hn_pos : ∀ r, 0 < n r)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (d r : ℝ)⁻¹ *
        (interpWeightMatrix (B r) k ρ -
          interpWeightMatrix (B r) k ρ * X r ω *
            ((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹ *
            (X r ω)ᵀ * interpWeightMatrix (B r) k ρ).trace)
      atTop (fun _ ↦ varFixedPointU ψ k ρ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨hrat_md, hrat_nmd⟩ := rat_bag_dim_tendsto hk hrat hB
  have hlim := tendstoInMeasure_sub
    (tendstoInMeasure_add (tendstoInMeasure_seq hrat_md)
      (tendstoInMeasure_const_mul ρ (tendstoInMeasure_seq hrat_nmd)))
    (tendstoInMeasure_add (tendstoInMeasure_div_trace_quadWeight_mul_bagProj hk hρ0 hρ1 hψ
      hd_pos hd_top hn_pos hrat hB hX) (tendstoInMeasure_const_mul ρ
      (tendstoInMeasure_div_trace_quadWeight_mul_lambda hk hρ0 hρ1 hψ hd_pos hd_top hn_pos hrat
        hB hX)))
  set u := varFixedPointU ψ k ρ; have hu_pos := varFixedPointU_pos hk (Or.inl ⟨hρ0, hψ⟩)
  have hvu := varFixedPoint_spec hk (Or.inl ⟨hρ0, hψ⟩); rw [isVarFixedPoint_iff] at hvu
  have h1u : 0 < 1 + u := by linarith
  have hρu : 0 < ρ + u := by linarith
  have hdivk : ψ / ((k : ℝ) * (1 + u)) + ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * (ρ + u)) = 1 := by
    have h := congrArg (· / (k : ℝ)) hvu.2.1; rw [div_self hk_pos.ne'] at h
    dsimp only [u] at h1u hρu ⊢; convert h using 1; field_simp [hk_pos.ne', h1u.ne', hρu.ne']
  rw [show (ψ / (k : ℝ) + ρ * (ψ * ((k : ℝ) - 1) / (k : ℝ))) -
      (ψ / ((k : ℝ) * (1 + u)) + ρ * (1 - ψ / ((k : ℝ) * (1 + u)))) = u by
    rw [show 1 - ψ / ((k : ℝ) * (1 + u)) =
        ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * (ρ + u)) by linarith]
    calc _ = u * (ψ / ((k : ℝ) * (1 + u)) + ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * (ρ + u))) := by
            field_simp [hk_pos.ne', h1u.ne', hρu.ne']; ring
      _ = u := by rw [hdivk, mul_one]] at hlim
  refine hlim.congr_left fun r ↦ ae_of_all P fun ω ↦ ?_; dsimp only
  set E := interpWeightMatrix (B r) k ρ; set S := baggingMatrix (B r) k
  set Λ := interpLambdaMatrix (B r) k ρ; set A := (X r ω)ᵀ * E * X r ω
  obtain ⟨hP_tr, hL_tr⟩ := trace_bagProj_and_lambda (hB r) hk ρ
  rw [Matrix.trace_sub, show E.trace = (m r : ℝ) + ρ * ((n r : ℝ) - (m r : ℝ)) by
      rw [show E = Sᵀ * S + Λ from eq_add_of_sub_eq' <| by
          simpa using congrArg Neg.neg
            (sub_interpWeightMatrix_eq_neg_interpLambdaMatrix (B r) k ρ),
        Matrix.trace_add, hP_tr, hL_tr],
    show (E * X r ω * A⁻¹ * (X r ω)ᵀ * E).trace = (A⁻¹ * ((X r ω)ᵀ * (E * E) * X r ω)).trace by
      rw [Matrix.mul_assoc (E * X r ω * A⁻¹) ((X r ω)ᵀ) E, Matrix.trace_mul_comm,
        show (X r ω)ᵀ * E * (E * X r ω * A⁻¹) = ((X r ω)ᵀ * (E * E) * X r ω) * A⁻¹ by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm],
    (interpWeight_lambda_mul_relations (hB r) hk ρ).2, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]; ring

/-- Convergence in probability of the normalized Schur-complement cross trace
$\frac{1}{d_r} \mathrm{tr}\bigl(\Lambda_r - E_r X_r (X_r^\top E_r X_r)^{-1} X_r^\top
\Lambda_r\bigr) \xrightarrow{P} \rho \bigl(\frac{\psi (k - 1)}{k} -
(1 - \frac{\psi}{k (1 + u_*)})\bigr)$ when $0 < \rho \le 1$ and $\psi > 1$. -/
theorem tendstoInMeasure_div_trace_schurR {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop) (hn_pos : ∀ r, 0 < n r)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (d r : ℝ)⁻¹ *
        (interpLambdaMatrix (B r) k ρ -
          interpWeightMatrix (B r) k ρ * X r ω *
            ((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹ *
            (X r ω)ᵀ * interpLambdaMatrix (B r) k ρ).trace)
      atTop (fun _ ↦ ρ * (ψ * ((k : ℝ) - 1) / (k : ℝ) -
        (1 - ψ / ((k : ℝ) * (1 + varFixedPointU ψ k ρ))))) := by
  refine (tendstoInMeasure_const_mul ρ (tendstoInMeasure_sub
    (tendstoInMeasure_seq (rat_bag_dim_tendsto hk hrat hB).2)
    (tendstoInMeasure_div_trace_quadWeight_mul_lambda hk hρ0 hρ1 hψ hd_pos hd_top hn_pos
      hrat hB hX))).congr_left fun r ↦ ae_of_all P fun ω ↦ ?_; dsimp only
  set E := interpWeightMatrix (B r) k ρ; set Λ := interpLambdaMatrix (B r) k ρ
  set A := (X r ω)ᵀ * E * X r ω
  rw [Matrix.trace_sub, (trace_bagProj_and_lambda (hB r) hk ρ).2,
    show (E * X r ω * A⁻¹ * (X r ω)ᵀ * Λ).trace =
        ρ * (A⁻¹ * ((X r ω)ᵀ * Λ * X r ω)).trace by
      rw [Matrix.mul_assoc (E * X r ω * A⁻¹) ((X r ω)ᵀ) Λ, Matrix.trace_mul_comm,
        show (X r ω)ᵀ * Λ * (E * X r ω * A⁻¹) = ((X r ω)ᵀ * (Λ * E) * X r ω) * A⁻¹ by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        (interpWeight_lambda_mul_relations (hB r) hk ρ).1, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]]; ring

/-- Simplified limit of `tendstoInMeasure_div_trace_schurR` for $k > 1$:
$\frac{1}{d_r} \mathrm{tr}\bigl(\Lambda_r - E_r X_r (X_r^\top E_r X_r)^{-1} X_r^\top
\Lambda_r\bigr) \xrightarrow{P} \alpha_* u_*$. -/
theorem tendstoInMeasure_div_trace_schurR_of_one_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hk : 1 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop) (hn_pos : ∀ r, 0 < n r)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (d r : ℝ)⁻¹ *
        (interpLambdaMatrix (B r) k ρ -
          interpWeightMatrix (B r) k ρ * X r ω *
            ((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹ *
            (X r ω)ᵀ * interpLambdaMatrix (B r) k ρ).trace)
      atTop (fun _ ↦ biasFixedPoint ψ k ρ * varFixedPointU ψ k ρ) := by
  have hk0 := Nat.zero_lt_of_lt hk; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hlim := tendstoInMeasure_div_trace_schurR hk0 hρ0 hρ1 hψ hd_pos hd_top hn_pos hrat hB hX
  obtain ⟨-, hρu⟩ := fixedPoints_u_relations hk hρ0 hψ
    (varFixedPoint_spec hk0 (Or.inl ⟨hρ0, hψ⟩)) (biasFixedPoint_spec hk hρ0 hψ)
  have hα_pos := biasFixedPoint_pos hk hρ0 hψ
  rwa [show ρ * (ψ * ((k : ℝ) - 1) / (k : ℝ) - (1 - ψ / ((k : ℝ) * (1 + varFixedPointU ψ k ρ)))) =
      biasFixedPoint ψ k ρ * varFixedPointU ψ k ρ by
    rw [← biasFixedPoint_def ψ k ρ]
    have hprod : (k : ℝ) * biasFixedPoint ψ k ρ * (ρ + varFixedPointU ψ k ρ) =
        ρ * ψ * ((k : ℝ) - 1) := by field_simp [hk_pos.ne', hα_pos.ne'] at hρu; linarith
    field_simp [hk_pos.ne']; linarith] at hlim

end SchurComplementTraceLimits

end Papers.arxiv_2401_11081
