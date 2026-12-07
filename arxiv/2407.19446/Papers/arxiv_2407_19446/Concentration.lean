module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v2), https://arxiv.org/abs/2407.19446v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19446.LOODecomposition
public import PaperLib.Probability.Percolation.BernoulliProduct

import PaperLib.Probability.Concentration.MatrixBernstein.Rectangular
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Hessenberg

/-!
# Bernoulli Sampling Measure, LOO Independence, and Concentration (`arXiv:2407.19446v2`)

Canonical Bernoulli product model (`Assumption 2`), Fubini leave-one-out coordinate decoupling,
high-probability tail bounds for `RMCGoodEvent` via Rectangular Matrix Bernstein and
Multiplicative Chernoff, and independent outlier sparsity (`Remark 1`, `main.tex:130`).

## Main declarations

* `maskOfConfig`, `maskOfConfig_def`, `maskOfConfig_apply`: configuration-to-mask conversion.
* `rmcLooL_rowLOO_eq_of_ne`, `rmcLooU_rowLOO_eq_of_ne`, `rmcLooV_rowLOO_eq_of_ne`,
  `rmcLooL_colLOO_eq_of_ne`, `rmcLooU_colLOO_eq_of_ne`, `rmcLooV_colLOO_eq_of_ne`: leave-one-out
  coordinate independence.
* `measureReal_rmcGoodEvent_compl_le`: failure-probability upper bound for `RMCGoodEvent`.
* `measureReal_isOutlierSparse_compl_le`: outlier sparsity tail bound (`Remark 1`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v2`): Section 1.2,
Sections 3–5, and Appendix B.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Canonical Mask Converter and Bernoulli Slice Helpers -/

section MaskAndMeasurability

/-- Converts `ω : Fin n × Fin n → Bool` into an `n × n` mask `(j, k) ↦ ω (j, k)`. -/
def maskOfConfig {n : ℕ} (ω : Fin n × Fin n → Bool) (j k : Fin n) : Bool := ω (j, k)

theorem maskOfConfig_def {n : ℕ} (ω : Fin n × Fin n → Bool) :
    maskOfConfig ω = fun j k ↦ ω (j, k) := by rfl

@[simp] theorem maskOfConfig_apply {n : ℕ} (ω : Fin n × Fin n → Bool) (j k : Fin n) :
    maskOfConfig ω j k = ω (j, k) := by rfl

private lemma measurableSet_pi_bool {ι : Type*} [Finite ι] (s : Set (ι → Bool)) :
    MeasurableSet s := by
  rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top

private lemma aemeasurable_pi_bool {ι α : Type*} [Finite ι] [MeasurableSpace α]
    {μ : Measure (ι → Bool)} (f : (ι → Bool) → α) : AEMeasurable f μ :=
  Measurable.aemeasurable fun _ _ ↦ measurableSet_pi_bool _

private lemma log_two_mul_le {n : ℕ} (hn : 2 ≤ n) : Real.log (2 * n : ℝ) ≤ 2 * Real.log n := by
  rw [Real.log_mul two_ne_zero (by positivity)]
  linarith [Real.log_le_log two_pos (Nat.cast_le.mpr hn : (2 : ℝ) ≤ n)]

private lemma integral_bernoulliHom_indicator {ι : Type*} [Finite ι] (p₀ : unitInterval) (i : ι) :
    ∫ ω : ι → Bool, (if ω i then (1 : ℝ) else 0) ∂(bernoulliHomMeasure ι p₀) = (p₀ : ℝ) := by
  have hind : (fun ω : ι → Bool ↦ if ω i then (1 : ℝ) else 0) =
      Set.indicator {ω : ι → Bool | ω i = true} 1 := by ext ω; cases h : ω i <;> simp [h]
  rw [hind, integral_indicator_one (measurableSet_pi_bool _)]
  exact ProbabilityTheory.bernoulliProdMeasure_real_eval_true (fun _ ↦ p₀) i

private lemma bernoulliHom_delta_moments {ι : Type*} [Finite ι] (p₀ : unitInterval)
    (hp₀ : 0 < (p₀ : ℝ)) (k : ι) :
    ∫ η : ι → Bool,
        (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) ∂(bernoulliHomMeasure ι p₀) = 0 ∧
      ∫ η : ι → Bool,
        (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) ^ 2 ∂(bernoulliHomMeasure ι p₀) =
      (1 - (p₀ : ℝ)) / (p₀ : ℝ) := by
  let X : (ι → Bool) → ℝ := fun η ↦ if η k then (1 : ℝ) else 0
  refine ⟨?_, ?_⟩
  · rw [integral_sub (integrable_const 1) (Integrable.of_finite.div_const _), integral_const,
      probReal_univ, one_smul, integral_div, integral_bernoulliHom_indicator p₀ k,
      div_self hp₀.ne', sub_self]
  · have hae : (fun η ↦ (1 - X η / (p₀ : ℝ)) ^ 2) =
        fun η ↦ 1 + ((p₀ : ℝ)⁻¹ ^ 2 - 2 * (p₀ : ℝ)⁻¹) * X η := by
      ext η; dsimp only [X]; cases η k <;> simp; ring
    rw [hae, integral_add (integrable_const 1) (Integrable.of_finite.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_bernoulliHom_indicator p₀ k]
    field_simp [hp₀.ne']; ring

private lemma abs_one_sub_ite_div_le (p₀ : unitInterval) (hp₀ : 0 < (p₀ : ℝ)) (b : Bool) :
    |1 - (if b then (1 : ℝ) else 0) / (p₀ : ℝ)| ≤ 1 / (p₀ : ℝ) := by
  have h1p : 1 ≤ (p₀ : ℝ)⁻¹ := by
    simpa [one_div] using (one_le_div hp₀).mpr (unitInterval.le_one p₀)
  cases b
  · simpa [one_div] using h1p
  · simp only [↓reduceIte, div_eq_mul_inv, one_mul]
    rw [abs_of_nonpos (sub_nonpos.mpr h1p)]; linarith

end MaskAndMeasurability

/-! ### 2. Leave-One-Out Coordinate Independence -/

section LOOCoordinateIndependence

private lemma rmcLoo_eq_of_ops_eq {n r : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω₁ Ω₂ : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1))
    (hP : ∀ Z, obsProjLOO Ω₁ i Z = obsProjLOO Ω₂ i Z)
    (hH : ∀ Z, centeredObsOpLOO Ω₁ p i Z = centeredObsOpLOO Ω₂ p i Z) (t : ℕ) :
    rmcLooL Lstar Sstar Ω₁ T p β γ r i t = rmcLooL Lstar Sstar Ω₂ T p β γ r i t ∧
      rmcLooE Lstar Sstar Ω₁ T p β γ r i t = rmcLooE Lstar Sstar Ω₂ T p β γ r i t := by
  have stepE s (hL : rmcLooL Lstar Sstar Ω₁ T p β γ r i s =
      rmcLooL Lstar Sstar Ω₂ T p β γ r i s) :
      rmcLooE Lstar Sstar Ω₁ T p β γ r i s = rmcLooE Lstar Sstar Ω₂ T p β γ r i s := by
    have hS : rmcLooS Lstar Sstar Ω₁ T p β γ r i s = rmcLooS Lstar Sstar Ω₂ T p β γ r i s := by
      rw [rmcLooS_def, rmcLooS_def, hL, hP]
    rw [rmcLooE_def, rmcLooE_def, rmcLooE1_def, rmcLooE1_def, rmcLooE2_def, rmcLooE2_def,
      hS, hP, hL, hH]
  induction t with
  | zero =>
    have hL : rmcLooL Lstar Sstar Ω₁ T p β γ r i 0 = rmcLooL Lstar Sstar Ω₂ T p β γ r i 0 := by
      simp [rmcLooL_zero_step]
    exact ⟨hL, stepE 0 hL⟩
  | succ t ih =>
    have hL : rmcLooL Lstar Sstar Ω₁ T p β γ r i (t + 1) =
        rmcLooL Lstar Sstar Ω₂ T p β γ r i (t + 1) := by rw [rmcLooL_succ, rmcLooL_succ, ih.2]
    exact ⟨hL, stepE (t + 1) hL⟩

private lemma rmcLoo_rowLOO_pair_eq {n r : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω₁ Ω₂ : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m : Fin n) (t : ℕ)
    (hΩ : ∀ j k, j ≠ m → Ω₁ j k = Ω₂ j k) :
    rmcLooL Lstar Sstar Ω₁ T p β γ r (rowLOO m) t =
        rmcLooL Lstar Sstar Ω₂ T p β γ r (rowLOO m) t ∧
      rmcLooE Lstar Sstar Ω₁ T p β γ r (rowLOO m) t =
        rmcLooE Lstar Sstar Ω₂ T p β γ r (rowLOO m) t :=
  rmcLoo_eq_of_ops_eq Lstar Sstar Ω₁ Ω₂ T p β γ (rowLOO m)
    (fun _ ↦ by ext j k; by_cases hj : j = m <;> simp [hj, hΩ])
    (fun _ ↦ by ext j k; by_cases hj : j = m <;> simp [hj, hΩ]) t

private lemma rmcLoo_colLOO_pair_eq {n r : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω₁ Ω₂ : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m : Fin n) (t : ℕ)
    (hΩ : ∀ j k, k ≠ m → Ω₁ j k = Ω₂ j k) :
    rmcLooL Lstar Sstar Ω₁ T p β γ r (colLOO m) t =
        rmcLooL Lstar Sstar Ω₂ T p β γ r (colLOO m) t ∧
      rmcLooE Lstar Sstar Ω₁ T p β γ r (colLOO m) t =
        rmcLooE Lstar Sstar Ω₂ T p β γ r (colLOO m) t :=
  rmcLoo_eq_of_ops_eq Lstar Sstar Ω₁ Ω₂ T p β γ (colLOO m)
    (fun _ ↦ by ext j k; by_cases hk : k = m <;> simp [hk, hΩ])
    (fun _ ↦ by ext j k; by_cases hk : k = m <;> simp [hk, hΩ]) t

/-- Row LOO iterates `rmcLooL ... (rowLOO m) t` are independent of row `m` (`main.tex:292–293`).
-/
theorem rmcLooL_rowLOO_eq_of_ne {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω₁ Ω₂ : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ) (m : Fin n) (t : ℕ)
    (hΩ : ∀ j k, j ≠ m → Ω₁ j k = Ω₂ j k) :
    rmcLooL Lstar Sstar Ω₁ T p β γ r (rowLOO m) t =
      rmcLooL Lstar Sstar Ω₂ T p β γ r (rowLOO m) t :=
  (rmcLoo_rowLOO_pair_eq Lstar Sstar Ω₁ Ω₂ T p β γ m t hΩ).1

/-- Row LOO left singular vectors `rmcLooU ... (rowLOO m) t` (`1 ≤ t`) ignore row `m`. -/
theorem rmcLooU_rowLOO_eq_of_ne {n r : ℕ} (P : RMCProblem n r) (Ω₁ Ω₂ : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m : Fin n) (t : ℕ) (ht : 1 ≤ t)
    (hΩ : ∀ j k, j ≠ m → Ω₁ j k = Ω₂ j k) :
    rmcLooU P Ω₁ T p β γ (rowLOO m) t = rmcLooU P Ω₂ T p β γ (rowLOO m) t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [rmcLooU_succ, rmcLooU_succ, (rmcLoo_rowLOO_pair_eq P.Lstar P.Sstar Ω₁ Ω₂ T p β γ m s hΩ).2]

/-- Row LOO right singular vectors `rmcLooV ... (rowLOO m) t` (`1 ≤ t`) ignore row `m`. -/
theorem rmcLooV_rowLOO_eq_of_ne {n r : ℕ} (P : RMCProblem n r) (Ω₁ Ω₂ : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m : Fin n) (t : ℕ) (ht : 1 ≤ t)
    (hΩ : ∀ j k, j ≠ m → Ω₁ j k = Ω₂ j k) :
    rmcLooV P Ω₁ T p β γ (rowLOO m) t = rmcLooV P Ω₂ T p β γ (rowLOO m) t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [rmcLooV_succ, rmcLooV_succ, (rmcLoo_rowLOO_pair_eq P.Lstar P.Sstar Ω₁ Ω₂ T p β γ m s hΩ).2]

/-- Column LOO iterates `rmcLooL ... (colLOO m) t` ignore column `m` (`main.tex:292–293`). -/
theorem rmcLooL_colLOO_eq_of_ne {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω₁ Ω₂ : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ) (m : Fin n) (t : ℕ)
    (hΩ : ∀ j k, k ≠ m → Ω₁ j k = Ω₂ j k) :
    rmcLooL Lstar Sstar Ω₁ T p β γ r (colLOO m) t =
      rmcLooL Lstar Sstar Ω₂ T p β γ r (colLOO m) t :=
  (rmcLoo_colLOO_pair_eq Lstar Sstar Ω₁ Ω₂ T p β γ m t hΩ).1

/-- Column LOO left singular vectors `rmcLooU ... (colLOO m) t` (`1 ≤ t`) ignore column `m`. -/
theorem rmcLooU_colLOO_eq_of_ne {n r : ℕ} (P : RMCProblem n r) (Ω₁ Ω₂ : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m : Fin n) (t : ℕ) (ht : 1 ≤ t)
    (hΩ : ∀ j k, k ≠ m → Ω₁ j k = Ω₂ j k) :
    rmcLooU P Ω₁ T p β γ (colLOO m) t = rmcLooU P Ω₂ T p β γ (colLOO m) t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [rmcLooU_succ, rmcLooU_succ, (rmcLoo_colLOO_pair_eq P.Lstar P.Sstar Ω₁ Ω₂ T p β γ m s hΩ).2]

/-- Column LOO right singular vectors `rmcLooV ... (colLOO m) t` (`1 ≤ t`) ignore column `m`. -/
theorem rmcLooV_colLOO_eq_of_ne {n r : ℕ} (P : RMCProblem n r) (Ω₁ Ω₂ : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m : Fin n) (t : ℕ) (ht : 1 ≤ t)
    (hΩ : ∀ j k, k ≠ m → Ω₁ j k = Ω₂ j k) :
    rmcLooV P Ω₁ T p β γ (colLOO m) t = rmcLooV P Ω₂ T p β γ (colLOO m) t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [rmcLooV_succ, rmcLooV_succ, (rmcLoo_colLOO_pair_eq P.Lstar P.Sstar Ω₁ Ω₂ T p β γ m s hΩ).2]

end LOOCoordinateIndependence

/-! ### 3. Block-Padded Isometric Embedding and 1D Slice Bernstein Bounds -/

section SliceBernstein

private lemma sum_fromBlocks_topLeft {m' r m'' r'' ι : Type*} [Fintype ι]
    (f : ι → Matrix m' r ℝ) :
    (∑ k : ι, Matrix.fromBlocks (f k) (0 : Matrix m' r'' ℝ) (0 : Matrix m'' r ℝ)
      (0 : Matrix m'' r'' ℝ)) = Matrix.fromBlocks (∑ k : ι, f k) 0 0 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply]

private lemma l2_opNorm_fromBlocks_topLeft {m' r m'' r'' : Type*} [Fintype m'] [Fintype r]
    [Fintype m''] [Fintype r''] [DecidableEq r] [DecidableEq r''] (A : Matrix m' r ℝ) :
    ‖Matrix.fromBlocks A (0 : Matrix m' r'' ℝ) (0 : Matrix m'' r ℝ)
      (0 : Matrix m'' r'' ℝ)‖ = Matrix.spectralNorm A := by
  rw [Matrix.l2_opNorm_fromBlocks_zero A (0 : Matrix m'' r'' ℝ), norm_zero,
    max_eq_left (norm_nonneg _), ← Matrix.spectralNorm_eq_l2OpNorm]

open scoped MatrixOrder in
private lemma rectangular_matrix_bernstein_log_tail_lt {p q ι Ω : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → Matrix p q ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {v : ℝ} (hv : max ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ‖
      ‖∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ‖ ≤ v)
    (hd2 : 2 ≤ Fintype.card p + Fintype.card q) {a : ℝ} (ha : 1 ≤ a) :
    μ.real {ω | 3 * (Real.sqrt (a * v * Real.log ((Fintype.card p : ℝ) + Fintype.card q)) +
        a * M * Real.log ((Fintype.card p : ℝ) + Fintype.card q)) <
        ‖∑ i ∈ s, X i ω‖} ≤
      ((Fintype.card p : ℝ) + Fintype.card q) ^ (-a) := by
  let d : ℕ := Fintype.card p + Fintype.card q
  have hd_cast : (d : ℝ) = (Fintype.card p : ℝ) + Fintype.card q := Nat.cast_add _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have ha_pos : 0 < a := by linarith
  let δ : ℝ := (d : ℝ) ^ (-a)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hd_pos (-a)
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)
  have hprob := Matrix.rectangular_matrix_bernstein_probReal_norm_le
    hX_ind hX_meas hM hX_mean hX_bdd le_rfl le_rfl hv hδ0 hδ1
  have hlog_eq : Real.log ((d : ℝ) / δ) = (1 + a) * Real.log (d : ℝ) := by
    rw [show (d : ℝ) / δ = (d : ℝ) ^ (1 + a) by
      dsimp only [δ]; rw [Real.rpow_add hd_pos, Real.rpow_one, Real.rpow_neg hd_pos.le,
        div_eq_mul_inv, inv_inv]]
    exact Real.log_rpow hd_pos (1 + a)
  have hlog_le : Real.log ((d : ℝ) / δ) ≤ 2 * a * Real.log (d : ℝ) := by
    rw [hlog_eq]
    exact mul_le_mul_of_nonneg_right (by linarith) hlog_nn
  have hv_nn : 0 ≤ v := (le_max_of_le_left (norm_nonneg _)).trans hv
  have hbound_le : Real.sqrt (2 * v * Real.log ((d : ℝ) / δ)) +
      2 / 3 * M * Real.log ((d : ℝ) / δ) ≤
      3 * (Real.sqrt (a * v * Real.log (d : ℝ)) + a * M * Real.log (d : ℝ)) := by
    have h1 : Real.sqrt (2 * v * Real.log ((d : ℝ) / δ)) ≤
        3 * Real.sqrt (a * v * Real.log (d : ℝ)) := by
      calc Real.sqrt (2 * v * Real.log ((d : ℝ) / δ))
          ≤ Real.sqrt (2 * v * (2 * a * Real.log (d : ℝ))) := by gcongr
        _ = Real.sqrt (4 * (a * v * Real.log (d : ℝ))) := by ring_nf
        _ = 2 * Real.sqrt (a * v * Real.log (d : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two]
        _ ≤ 3 * Real.sqrt (a * v * Real.log (d : ℝ)) := by
            gcongr; norm_num
    have h2 : 2 / 3 * M * Real.log ((d : ℝ) / δ) ≤ 3 * (a * M * Real.log (d : ℝ)) := by
      calc 2 / 3 * M * Real.log ((d : ℝ) / δ)
          ≤ 2 / 3 * M * (2 * a * Real.log (d : ℝ)) := by gcongr
        _ = (4 / 3) * (a * M * Real.log (d : ℝ)) := by ring
        _ ≤ 3 * (a * M * Real.log (d : ℝ)) := by
            gcongr; norm_num
    rw [mul_add]; exact add_le_add h1 h2
  have hsum_meas : AEMeasurable (fun ω ↦ ‖∑ i ∈ s, X i ω‖) μ :=
    continuous_norm.measurable.comp_aemeasurable (Finset.aemeasurable_fun_sum s fun i _ ↦ hX_meas i)
  let t : ℝ := Real.sqrt (2 * v * Real.log ((d : ℝ) / δ)) +
    2 / 3 * M * Real.log ((d : ℝ) / δ)
  have hcompl : μ.real {ω | t < ‖∑ i ∈ s, X i ω‖} ≤ (d : ℝ) ^ (-a) := by
    have hsub : {ω | t < ‖∑ i ∈ s, X i ω‖} ⊆ {ω | ‖∑ i ∈ s, X i ω‖ ≤ t}ᶜ := by
      intro ω hω
      dsimp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hω ⊢
      exact not_le.mpr hω
    have hnull : NullMeasurableSet {ω | ‖∑ i ∈ s, X i ω‖ ≤ t} μ :=
      hsum_meas.nullMeasurable measurableSet_Iic
    have hce : μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤ t}ᶜ =
        1 - μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤ t} :=
      probReal_compl_eq_one_sub₀ hnull
    refine (measureReal_mono hsub).trans ?_
    rw [hce]; linarith
  have hmono : {ω | 3 * (Real.sqrt (a * v * Real.log ((Fintype.card p : ℝ) + Fintype.card q)) +
      a * M * Real.log ((Fintype.card p : ℝ) + Fintype.card q)) < ‖∑ i ∈ s, X i ω‖} ⊆
      {ω | t < ‖∑ i ∈ s, X i ω‖} := fun ω hω ↦ by
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← hd_cast] at hω
    exact hbound_le.trans_lt hω
  have hres := (measureReal_mono hmono).trans hcompl
  rwa [hd_cast] at hres

private lemma spectralNorm_vecMulVec_le {n r₁ r₂ : ℕ}
    (B : Matrix (Fin n) (Fin r₁) ℝ) (C : Matrix (Fin n) (Fin r₂) ℝ) (k : Fin n) :
    Matrix.spectralNorm (Matrix.vecMulVec (B k) (C k)) ≤ B.rowL2Norm k * C.rowL2Norm k := by
  refine (spectralNorm_le_frobNorm _).trans ((sq_le_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (B.rowL2Norm_nonneg k) (C.rowL2Norm_nonneg k))).mp ?_)
  rw [frobNorm_sq_eq_sum_sq, mul_pow, B.rowL2Norm_sq, C.rowL2Norm_sq, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.vecMulVec_apply]; ring)

private lemma spectralNorm_fin_one_eq_rowL2Norm {r : ℕ} (A : Matrix (Fin 1) (Fin r) ℝ) :
    Matrix.spectralNorm A = A.rowL2Norm 0 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (A.rowL2Norm_nonneg 0)]; intro x
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (A.rowL2Norm_nonneg 0) (norm_nonneg x))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, mul_pow, A.rowL2Norm_sq,
      EuclideanSpace.norm_sq_eq]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l ↦ A 0 l) (fun l ↦ x.ofLp l)
  · by_cases h0 : A.rowL2Norm 0 = 0
    · rw [h0]; exact Matrix.spectralNorm_nonneg A
    · have hpos : 0 < A.rowL2Norm 0 := lt_of_le_of_ne (A.rowL2Norm_nonneg 0) (Ne.symm h0)
      let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (A 0)
      have hAx : A.rowL2Norm 0 ^ 2 ≤ ‖A.toEuclideanLin x‖ := by
        have hval : ‖(A.toEuclideanLin x).ofLp 0‖ = A.rowL2Norm 0 ^ 2 := by
          change |∑ l : Fin r, A 0 l * A 0 l| = _
          rw [A.rowL2Norm_sq, show ∑ l : Fin r, A 0 l * A 0 l = ∑ l : Fin r, A 0 l ^ 2 from
            Finset.sum_congr rfl fun _ _ ↦ (sq _).symm,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact hval ▸ PiLp.norm_apply_le (A.toEuclideanLin x) 0
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm A x
      rw [← A.rowL2Norm_eq_norm_toLp 0] at hle
      exact le_of_mul_le_mul_right (by linarith [sq (A.rowL2Norm 0)]) hpos

private lemma bernoulli_tail_coeffs {n : ℕ} (hn : 2 ≤ n) {p a C₁₀ : ℝ} (hp : 0 < p)
    (ha : 1 ≤ a) (hC₁₀ : 12 * a ≤ C₁₀) :
    3 * Real.sqrt (a * Real.log (2 * n : ℝ) / p) ≤ (C₁₀ / 2) * Real.sqrt (Real.log n / p) ∧
      3 * (a * Real.log (2 * n : ℝ) / p) ≤ (C₁₀ / 2) * (Real.log n / p) := by
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  have hlog2n := log_two_mul_le hn
  have hsq : 3 * Real.sqrt (a * Real.log (2 * n : ℝ) / p) ≤
      (3 * Real.sqrt (2 * a)) * Real.sqrt (Real.log n / p) := by
    rw [mul_assoc, ← Real.sqrt_mul (by linarith : 0 ≤ 2 * a),
      show 2 * a * (Real.log n / p) = a * (2 * Real.log n) / p by ring]; gcongr
  have hcoeff : 3 * Real.sqrt (2 * a) ≤ C₁₀ / 2 := by
    refine (sq_le_sq₀ (by positivity) (by linarith)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg a]
  exact ⟨hsq.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)),
    calc 3 * (a * Real.log (2 * n : ℝ) / p) ≤ 3 * (a * (2 * Real.log n) / p) := by gcongr
      _ ≤ (C₁₀ / 2) * (Real.log n / p) := by
          rw [show 3 * (a * (2 * Real.log n) / p) = (6 * a) * (Real.log n / p) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlog_nn hp.le)⟩

private lemma norm_sum_integral_smul_fromBlocks {n m₁ m₂ : ℕ} (p₀ : unitInterval)
    (hp₀ : 0 < (p₀ : ℝ)) (K : Fin n → Matrix (Fin m₁) (Fin m₁) ℝ) {σ₀ : ℝ}
    (hK : Matrix.spectralNorm (∑ k : Fin n, K k) ≤ σ₀ ^ 2)
    (F : Fin n → (Fin n → Bool) → Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ)
    (hF : ∀ k η, F k η = ((1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) ^ 2) •
      Matrix.fromBlocks (K k) 0 0 0) :
    ‖∑ k : Fin n, ∫ η, F k η ∂(bernoulliHomMeasure (Fin n) p₀)‖ ≤ (1 / (p₀ : ℝ)) * σ₀ ^ 2 := by
  have hitem (k : Fin n) : ∫ η, F k η ∂(bernoulliHomMeasure (Fin n) p₀) =
      ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) • Matrix.fromBlocks (K k) 0 0 0 := by
    simp_rw [hF k, integral_smul_const, (bernoulliHom_delta_moments p₀ hp₀ k).2]
  simp_rw [hitem]; rw [← Finset.smul_sum, sum_fromBlocks_topLeft, norm_smul,
    Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (unitInterval.le_one p₀)) hp₀.le),
    l2_opNorm_fromBlocks_topLeft]
  exact mul_le_mul (div_le_div_of_nonneg_right (by linarith [hp₀]) hp₀.le) hK
    (Matrix.spectralNorm_nonneg _) (by positivity)

private lemma probReal_bernoulliSlice_sum_le {n m' r : ℕ} (hn : 2 ≤ n) (hm' : m' ≤ n)
    (hr : r ≤ n) (p₀ : unitInterval) (hp₀ : 0 < (p₀ : ℝ)) {a C₁₀ : ℝ} (ha : 1 ≤ a)
    (hC₁₀ : 12 * a ≤ C₁₀) (A : Fin n → Matrix (Fin m') (Fin r) ℝ) {B₀ σ₀ : ℝ}
    (hB₀ : 0 ≤ B₀) (hσ₀ : 0 ≤ σ₀) (hA_bdd : ∀ k, Matrix.spectralNorm (A k) ≤ B₀)
    (hvar1 : Matrix.spectralNorm (∑ k : Fin n, A k * (A k)ᵀ) ≤ σ₀ ^ 2)
    (hvar2 : Matrix.spectralNorm (∑ k : Fin n, (A k)ᵀ * A k) ≤ σ₀ ^ 2) :
    (bernoulliHomMeasure (Fin n) p₀).real
        {η : Fin n → Bool |
          (C₁₀ / 2) * (Real.sqrt (Real.log n / (p₀ : ℝ)) * σ₀ +
            (Real.log n / (p₀ : ℝ)) * B₀) <
          Matrix.spectralNorm
            (∑ k : Fin n, (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) • A k)} ≤
      (2 * n : ℝ) ^ (-a) := by
  let d₁ := Fin m' ⊕ Fin (n - m')
  let d₂ := Fin r ⊕ Fin (n - r)
  let M : Fin n → (Fin n → Bool) → Matrix d₁ d₂ ℝ := fun k η ↦
    (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) • Matrix.fromBlocks (A k) 0 0 0
  have hM_ind : iIndepFun M (bernoulliHomMeasure (Fin n) p₀) :=
    (ProbabilityTheory.iIndepFun_eval_bernoulliProdMeasure (fun _ : Fin n ↦ p₀)).comp
      (fun k b ↦ (1 - (if b then (1 : ℝ) else 0) / (p₀ : ℝ)) • Matrix.fromBlocks (A k) 0 0 0)
      (fun _ ↦ measurable_of_countable _)
  have hM_mean : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ∫ η, M k η ∂(bernoulliHomMeasure (Fin n) p₀) = 0 := fun k _ ↦ by
    change ∫ η : Fin n → Bool, (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) •
      Matrix.fromBlocks (A k) 0 0 0 ∂(bernoulliHomMeasure (Fin n) p₀) = 0
    rw [integral_smul_const, (bernoulliHom_delta_moments p₀ hp₀ k).1, zero_smul]
  have hM_bdd : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ η ∂(bernoulliHomMeasure (Fin n) p₀), ‖M k η‖ ≤ (1 / (p₀ : ℝ)) * B₀ := fun k _ ↦
    Filter.Eventually.of_forall fun η ↦ by
      rw [show M k η = _ from rfl, norm_smul, Real.norm_eq_abs, l2_opNorm_fromBlocks_topLeft]
      exact mul_le_mul (abs_one_sub_ite_div_le p₀ hp₀ (η k)) (hA_bdd k)
        (Matrix.spectralNorm_nonneg _) (by positivity)
  have hvar_left := norm_sum_integral_smul_fromBlocks p₀ hp₀ (fun k ↦ A k * (A k)ᵀ) hvar1
    (fun k η ↦ M k η * (M k η)ᵀ) fun k η ↦ by
      dsimp only [M]; rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
  have hvar_right := norm_sum_integral_smul_fromBlocks p₀ hp₀ (fun k ↦ (A k)ᵀ * A k) hvar2
    (fun k η ↦ (M k η)ᵀ * M k η) fun k η ↦ by
      dsimp only [M]; rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
  have hd2 : 2 ≤ Fintype.card d₁ + Fintype.card d₂ := by
    simp only [d₁, d₂, Fintype.card_sum, Fintype.card_fin]; omega
  have hd_real : (Fintype.card d₁ : ℝ) + (Fintype.card d₂ : ℝ) = 2 * n := by
    simp only [d₁, d₂, Fintype.card_sum, Fintype.card_fin, ← Nat.cast_add]
    exact_mod_cast (by omega : m' + (n - m') + (r + (n - r)) = 2 * n)
  have hrect := rectangular_matrix_bernstein_log_tail_lt hM_ind
    (fun _ ↦ aemeasurable_pi_bool _) (mul_nonneg (by positivity) hB₀) hM_mean hM_bdd
    (max_le hvar_left hvar_right) hd2 ha
  rw [hd_real] at hrect
  have hsum_norm (η : Fin n → Bool) : ‖∑ k : Fin n, M k η‖ =
      Matrix.spectralNorm (∑ k : Fin n, (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) • A k) := by
    rw [show ∑ k : Fin n, M k η = Matrix.fromBlocks
      (∑ k : Fin n, (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) • A k) 0 0 0 from by
      rw [← sum_fromBlocks_topLeft]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext (i | i) (j | j) <;> simp [M], l2_opNorm_fromBlocks_topLeft]
  have hthresh : 3 * (Real.sqrt (a * ((1 / (p₀ : ℝ)) * σ₀ ^ 2) * Real.log (2 * n : ℝ)) +
      a * ((1 / (p₀ : ℝ)) * B₀) * Real.log (2 * n : ℝ)) ≤
      (C₁₀ / 2) * (Real.sqrt (Real.log n / (p₀ : ℝ)) * σ₀ +
        (Real.log n / (p₀ : ℝ)) * B₀) := by
    have hlog2n : 0 ≤ Real.log (2 * n : ℝ) :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n) : (1 : ℝ) < 2 * n)).le
    obtain ⟨hc1, hc2⟩ := bernoulli_tail_coeffs hn hp₀ ha hC₁₀
    rw [show a * ((1 / (p₀ : ℝ)) * σ₀ ^ 2) * Real.log (2 * n : ℝ) =
        (a * Real.log (2 * n : ℝ) / (p₀ : ℝ)) * σ₀ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hσ₀,
      show a * ((1 / (p₀ : ℝ)) * B₀) * Real.log (2 * n : ℝ) =
        (a * Real.log (2 * n : ℝ) / (p₀ : ℝ)) * B₀ by ring, mul_add, mul_add]
    exact add_le_add (by nlinarith) (by nlinarith)
  refine (measureReal_mono fun η hη ↦ ?_).trans hrect
  dsimp only [Set.mem_ofPred_eq] at hη ⊢; rw [hsum_norm]; exact hthresh.trans_lt hη

private lemma probReal_vec_bernstein_slice_le {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (p₀ : unitInterval) (hp₀ : 0 < (p₀ : ℝ)) {a C₁₀ : ℝ} (ha : 1 ≤ a) (hC₁₀ : 12 * a ≤ C₁₀)
    (Z : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin n) (Fin r) ℝ) (m : Fin n) :
    (bernoulliHomMeasure (Fin n) p₀).real
        {η : Fin n → Bool |
          (C₁₀ / 2) * (Real.sqrt (Real.log n / (p₀ : ℝ)) * Z.maxRowEuclideanNorm +
            (Real.log n / (p₀ : ℝ)) * maxAbsNorm Z) * W.maxRowEuclideanNorm <
          (Matrix.of (fun (_ : Fin 1) l ↦
            ∑ k : Fin n, (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) * Z m k * W k l)).rowL2Norm
            0} ≤
      (2 * n : ℝ) ^ (-a) := by
  let A : Fin n → Matrix (Fin 1) (Fin r) ℝ := fun k ↦ Matrix.of fun _ l ↦ Z m k * W k l
  let B₀ := maxAbsNorm Z * W.maxRowEuclideanNorm
  let σ₀ := Z.maxRowEuclideanNorm * W.maxRowEuclideanNorm
  have hA_bdd (k : Fin n) : Matrix.spectralNorm (A k) ≤ B₀ := by
    rw [spectralNorm_fin_one_eq_rowL2Norm]
    have hnorm : (A k).rowL2Norm 0 = |Z m k| * W.rowL2Norm k := by
      refine (sq_eq_sq₀ (rowL2Norm_nonneg _ _) (mul_nonneg (abs_nonneg _)
        (W.rowL2Norm_nonneg k))).mp ?_
      rw [(A k).rowL2Norm_sq, mul_pow, sq_abs, W.rowL2Norm_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [A]; ring
    exact hnorm ▸ mul_le_mul (abs_apply_le_maxAbsNorm Z m k) (W.rowL2Norm_le_maxRowEuclideanNorm k)
      (W.rowL2Norm_nonneg k) (maxAbsNorm_nonneg Z)
  have hsum_le : ∑ k : Fin n, Z m k ^ 2 * W.rowL2Norm k ^ 2 ≤ σ₀ ^ 2 := by
    calc ∑ k : Fin n, Z m k ^ 2 * W.rowL2Norm k ^ 2
        ≤ ∑ k : Fin n, Z m k ^ 2 * W.maxRowEuclideanNorm ^ 2 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (W.rowL2Norm_nonneg k)
            (W.rowL2Norm_le_maxRowEuclideanNorm k) 2) (sq_nonneg _)
      _ = Z.rowL2Norm m ^ 2 * W.maxRowEuclideanNorm ^ 2 := by rw [← Finset.sum_mul, Z.rowL2Norm_sq]
      _ ≤ σ₀ ^ 2 := by
          rw [show σ₀ ^ 2 = Z.maxRowEuclideanNorm ^ 2 * W.maxRowEuclideanNorm ^ 2 by
            dsimp only [σ₀]; ring]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Z.rowL2Norm_nonneg m)
            (Z.rowL2Norm_le_maxRowEuclideanNorm m) 2) (sq_nonneg _)
  have hvar1 : Matrix.spectralNorm (∑ k : Fin n, A k * (A k)ᵀ) ≤ σ₀ ^ 2 := by
    rw [spectralNorm_fin_one_eq_rowL2Norm, Matrix.rowL2Norm_def, Fin.sum_univ_one,
      Real.sqrt_sq_eq_abs]
    have h00 : (∑ k : Fin n, A k * (A k)ᵀ) 0 0 = ∑ k : Fin n, Z m k ^ 2 * W.rowL2Norm k ^ 2 := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply,
        W.rowL2Norm_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h00, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]; exact hsum_le
  have hvar2 : Matrix.spectralNorm (∑ k : Fin n, (A k)ᵀ * A k) ≤ σ₀ ^ 2 := by
    have hterm (k : Fin n) : (A k)ᵀ * A k = (Z m k ^ 2) • Matrix.vecMulVec (W k) (W k) := by
      ext u v; simp [A, Matrix.mul_apply, Matrix.vecMulVec_apply]; ring
    simp_rw [hterm]; rw [Matrix.spectralNorm_eq_l2OpNorm]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin n, ‖(Z m k ^ 2) • Matrix.vecMulVec (W k) (W k)‖
        = ∑ k : Fin n, Z m k ^ 2 * Matrix.spectralNorm (Matrix.vecMulVec (W k) (W k)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_smul,
              abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ k : Fin n, Z m k ^ 2 * W.rowL2Norm k ^ 2 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left ((spectralNorm_vecMulVec_le W W k).trans_eq (sq _).symm)
            (sq_nonneg _)
      _ ≤ σ₀ ^ 2 := hsum_le
  have hbound := probReal_bernoulliSlice_sum_le hn (by omega : 1 ≤ n) hr p₀ hp₀ ha hC₁₀ A
    (mul_nonneg (maxAbsNorm_nonneg Z) W.maxRowEuclideanNorm_nonneg)
    (mul_nonneg Z.maxRowEuclideanNorm_nonneg W.maxRowEuclideanNorm_nonneg) hA_bdd hvar1 hvar2
  refine (measureReal_mono fun η hη ↦ ?_).trans hbound
  dsimp only [Set.mem_ofPred_eq] at hη ⊢
  have heq_mat : (∑ k : Fin n, (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) • A k) =
      Matrix.of (fun (_ : Fin 1) l ↦
        ∑ k : Fin n, (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) * Z m k * W k l) := by
    ext _ l; simp [A, Matrix.sum_apply, mul_assoc]
  rw [heq_mat, spectralNorm_fin_one_eq_rowL2Norm]
  rwa [show (C₁₀ / 2) * (Real.sqrt (Real.log n / (p₀ : ℝ)) * σ₀ +
      (Real.log n / (p₀ : ℝ)) * B₀) = (C₁₀ / 2) * (Real.sqrt (Real.log n / (p₀ : ℝ)) *
        Z.maxRowEuclideanNorm + (Real.log n / (p₀ : ℝ)) * maxAbsNorm Z) *
        W.maxRowEuclideanNorm by dsimp only [B₀, σ₀]; ring]

private lemma probReal_mat_bernstein_slice_le {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (p₀ : unitInterval) (hp₀ : 0 < (p₀ : ℝ)) {a C₁₀ : ℝ} (ha : 1 ≤ a) (hC₁₀ : 12 * a ≤ C₁₀)
    (B C : Matrix (Fin n) (Fin r) ℝ) (hB_norm : Matrix.spectralNorm B ≤ 1)
    (hC_norm : Matrix.spectralNorm C ≤ 1) :
    (bernoulliHomMeasure (Fin n) p₀).real
        {η : Fin n → Bool |
          (C₁₀ / 2) * (Real.sqrt (Real.log n / (p₀ : ℝ)) *
              max C.maxRowEuclideanNorm B.maxRowEuclideanNorm +
            (Real.log n / (p₀ : ℝ)) * B.maxRowEuclideanNorm * C.maxRowEuclideanNorm) <
          Matrix.spectralNorm
            (∑ k : Fin n, (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) •
              Matrix.vecMulVec (B k) (C k))} ≤
      (2 * n : ℝ) ^ (-a) := by
  let R : Fin n → Matrix (Fin r) (Fin r) ℝ := fun k ↦ Matrix.vecMulVec (B k) (C k)
  let B₀ := B.maxRowEuclideanNorm * C.maxRowEuclideanNorm
  let σ₀ := max C.maxRowEuclideanNorm B.maxRowEuclideanNorm
  have hA_bdd (k : Fin n) : Matrix.spectralNorm (R k) ≤ B₀ :=
    (spectralNorm_vecMulVec_le B C k).trans (mul_le_mul (B.rowL2Norm_le_maxRowEuclideanNorm k)
      (C.rowL2Norm_le_maxRowEuclideanNorm k) (C.rowL2Norm_nonneg k) B.maxRowEuclideanNorm_nonneg)
  have hvar_bc (X Y : Matrix (Fin n) (Fin r) ℝ) (hX : Matrix.spectralNorm X ≤ 1) :
      Matrix.spectralNorm (∑ k : Fin n,
        Matrix.vecMulVec (X k) (Y k) * (Matrix.vecMulVec (X k) (Y k))ᵀ) ≤
        Y.maxRowEuclideanNorm ^ 2 := by
    have heq : (∑ k : Fin n, Matrix.vecMulVec (X k) (Y k) * (Matrix.vecMulVec (X k) (Y k))ᵀ) =
        Xᵀ * Matrix.diagonal (fun k ↦ Y.rowL2Norm k ^ 2) * X := by
      ext u v
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
        Matrix.vecMulVec_apply, Y.rowL2Norm_sq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    have hdiag : Matrix.spectralNorm (Matrix.diagonal fun k ↦ Y.rowL2Norm k ^ 2) ≤
        Y.maxRowEuclideanNorm ^ 2 := by
      rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal,
        pi_norm_le_iff_of_nonneg (sq_nonneg _)]
      intro k; rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Y.rowL2Norm_nonneg k) (Y.rowL2Norm_le_maxRowEuclideanNorm k) 2
    have hXt : Matrix.spectralNorm Xᵀ ≤ 1 := by rwa [Matrix.spectralNorm_transpose]
    rw [heq]
    calc Matrix.spectralNorm (Xᵀ * Matrix.diagonal (fun k ↦ Y.rowL2Norm k ^ 2) * X)
        ≤ (Matrix.spectralNorm Xᵀ *
            Matrix.spectralNorm (Matrix.diagonal fun k ↦ Y.rowL2Norm k ^ 2)) *
            Matrix.spectralNorm X :=
          (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))
      _ ≤ (1 * Y.maxRowEuclideanNorm ^ 2) * 1 :=
          mul_le_mul (mul_le_mul hXt hdiag (Matrix.spectralNorm_nonneg _) zero_le_one) hX
            (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = Y.maxRowEuclideanNorm ^ 2 := by ring
  have hvar1 : Matrix.spectralNorm (∑ k : Fin n, R k * (R k)ᵀ) ≤ σ₀ ^ 2 :=
    (hvar_bc B C hB_norm).trans (pow_le_pow_left₀ C.maxRowEuclideanNorm_nonneg (le_max_left _ _) 2)
  have hvar2 : Matrix.spectralNorm (∑ k : Fin n, (R k)ᵀ * R k) ≤ σ₀ ^ 2 := by
    have hRt (k : Fin n) : (R k)ᵀ = Matrix.vecMulVec (C k) (B k) := by
      ext u v; simp [R, Matrix.vecMulVec_apply, mul_comm]
    simpa only [← hRt, Matrix.transpose_transpose] using
      (hvar_bc C B hC_norm).trans (pow_le_pow_left₀ B.maxRowEuclideanNorm_nonneg
        (le_max_right _ _) 2)
  simpa only [R, B₀, σ₀, mul_assoc] using
    probReal_bernoulliSlice_sum_le hn hr hr p₀ hp₀ ha hC₁₀ R
      (mul_nonneg B.maxRowEuclideanNorm_nonneg C.maxRowEuclideanNorm_nonneg)
      (le_max_of_le_left C.maxRowEuclideanNorm_nonneg) hA_bdd hvar1 hvar2

end SliceBernstein

/-! ### 4. Fubini Decoupling, `RMCGoodEvent` Tail Bound, and `Remark 1` -/

section ConcentrationTheorems

private def sliceSet {n : ℕ} (isCol : Bool) (m : Fin n) : Set (Fin n × Fin n) :=
  if isCol then {q | q.2 = m} else {q | q.1 = m}

private def sliceEquiv {n : ℕ} (isCol : Bool) (m : Fin n) : Fin n ≃ sliceSet isCol m where
  toFun k := ⟨if isCol then (k, m) else (m, k), by cases isCol <;> rfl⟩
  invFun q := if isCol then q.1.1 else q.1.2
  left_inv k := by cases isCol <;> rfl
  right_inv q := by
    rcases q with ⟨⟨a, b⟩, h⟩
    cases isCol
    · have ha : a = m := by simpa [sliceSet] using h
      subst ha; rfl
    · have hb : b = m := by simpa [sliceSet] using h
      subst hb; rfl

private def sliceEff {n : ℕ} (isCol : Bool) (Ω : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  if isCol then (fun j k ↦ Ω k j) else Ω

private noncomputable abbrev sliceMask {n : ℕ} (isCol : Bool) (m : Fin n)
    (η : Fin n → Bool) (z₂ : ((sliceSet isCol m)ᶜ : Set (Fin n × Fin n)) → Bool) :
    Fin n → Fin n → Bool :=
  maskOfConfig ((splitSetMeasurableEquiv (sliceSet isCol m)).symm
    (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (sliceEquiv isCol m) η, z₂))

private lemma sliceMask_eval_mem {n : ℕ} (isCol : Bool) (m : Fin n) (η : Fin n → Bool)
    (z₂ : ((sliceSet isCol m)ᶜ : Set (Fin n × Fin n)) → Bool) (k : Fin n) :
    sliceEff isCol (sliceMask isCol m η z₂) m k = η k := by
  have heff : sliceEff isCol (sliceMask isCol m η z₂) m k =
      ((splitSetMeasurableEquiv (sliceSet isCol m)).symm
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (sliceEquiv isCol m) η, z₂))
        (sliceEquiv isCol m k).1 := by
    cases isCol <;> rfl
  rw [heff, splitSetMeasurableEquiv_symm_apply_of_mem _ _ (sliceEquiv isCol m k).2]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ Bool) (sliceEquiv isCol m) η k

private lemma sliceMask_eval_of_notMem {n : ℕ} (isCol : Bool) (m : Fin n)
    (z₂ : ((sliceSet isCol m)ᶜ : Set (Fin n × Fin n)) → Bool) (η₀ η : Fin n → Bool) {j k : Fin n}
    (hnot : (j, k) ∉ sliceSet isCol m) :
    sliceMask isCol m η z₂ j k = sliceMask isCol m η₀ z₂ j k := by
  simp [sliceMask, maskOfConfig_apply, splitSetMeasurableEquiv_symm_apply_of_notMem _ _ hnot]

private lemma measureReal_bernoulliHom_le_of_slice {n : ℕ} (p₀ : unitInterval)
    (isCol : Bool) (m : Fin n) (E : Set (Fin n × Fin n → Bool)) {B : ℝ} (hB : 0 ≤ B)
    (hslice : ∀ z₂ : ((sliceSet isCol m)ᶜ : Set (Fin n × Fin n)) → Bool,
      (bernoulliHomMeasure (Fin n) p₀).real
        {η : Fin n → Bool | (splitSetMeasurableEquiv (sliceSet isCol m)).symm
          (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (sliceEquiv isCol m) η, z₂) ∈ E} ≤ B) :
    (bernoulliHomMeasure (Fin n × Fin n) p₀).real E ≤ B := by
  let S := sliceSet isCol m
  let μ := bernoulliHomMeasure (Fin n × Fin n) p₀
  let μ₁ := bernoulliProdMeasure (fun _ : S ↦ p₀)
  let μ₂ := bernoulliProdMeasure (fun _ : (Sᶜ : Set (Fin n × Fin n)) ↦ p₀)
  let e := splitSetMeasurableEquiv S
  let Φ := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (sliceEquiv isCol m)
  have hmp : MeasurePreserving e μ (μ₁.prod μ₂) :=
    measurePreserving_splitSetMeasurableEquiv (fun _ : Fin n × Fin n ↦ p₀) S
  have hmap₁ : (bernoulliHomMeasure (Fin n) p₀).map Φ = μ₁ := by
    simpa [bernoulliHomMeasure_def] using
      map_piCongrLeft_bernoulliProdMeasure (fun _ : S ↦ p₀) (sliceEquiv isCol m)
  let E' : Set ((S → Bool) × ((Sᶜ : Set (Fin n × Fin n)) → Bool)) := e.symm ⁻¹' E
  have hE'_meas : MeasurableSet E' := e.symm.measurable (measurableSet_pi_bool E)
  have hprod_eq : μ E = (μ₁.prod μ₂) E' := by
    have he_pre : e ⁻¹' E' = E := by ext ω; simp [E']
    rw [← he_pre]; exact hmp.measure_preimage hE'_meas.nullMeasurableSet
  have hslice_enn (z₂ : (Sᶜ : Set (Fin n × Fin n)) → Bool) :
      μ₁ ((fun z₁ : S → Bool ↦ (z₁, z₂)) ⁻¹' E') ≤ ENNReal.ofReal B := by
    rw [← MeasureTheory.ofReal_measureReal (measure_ne_top μ₁ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hmap₁, map_measureReal_apply Φ.measurable (measurableSet_pi_bool _)]; exact hslice z₂
  have hprod_le : (μ₁.prod μ₂) E' ≤ ENNReal.ofReal B := by
    rw [Measure.prod_apply_symm hE'_meas]
    calc ∫⁻ z₂, μ₁ ((fun z₁ : S → Bool ↦ (z₁, z₂)) ⁻¹' E') ∂μ₂
        ≤ ∫⁻ _z₂, ENNReal.ofReal B ∂μ₂ := lintegral_mono hslice_enn
      _ = ENNReal.ofReal B := by rw [lintegral_const, measure_univ, mul_one]
  rw [measureReal_def, hprod_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq (ENNReal.toReal_ofReal hB)

private noncomputable def bad4Event {n r : ℕ} (p C₁₀ : ℝ) (isCol : Bool) (m : Fin n)
    (Zof : (Fin n → Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ)
    (Wof : (Fin n → Fin n → Bool) → Matrix (Fin n) (Fin r) ℝ) :
    Set (Fin n × Fin n → Bool) :=
  {ω | let Ω := maskOfConfig ω
    (C₁₀ / 2) * (Real.sqrt (Real.log n / p) * (Zof Ω).maxRowEuclideanNorm +
      (Real.log n / p) * maxAbsNorm (Zof Ω)) * (Wof Ω).maxRowEuclideanNorm <
      (centeredObsOp (sliceEff isCol Ω) p (Zof Ω) * Wof Ω).rowL2Norm m}

private noncomputable def bad5Event {n r : ℕ} (p C₁₀ : ℝ) (isCol : Bool) (m : Fin n)
    (V₁of V₂of : (Fin n → Fin n → Bool) → Matrix (Fin n) (Fin r) ℝ) :
    Set (Fin n × Fin n → Bool) :=
  {ω | let Ω := maskOfConfig ω
    (C₁₀ / 2) * (Real.sqrt (Real.log n / p) *
        max (V₂of Ω).maxRowEuclideanNorm (V₁of Ω).maxRowEuclideanNorm +
      (Real.log n / p) * (V₁of Ω).maxRowEuclideanNorm * (V₂of Ω).maxRowEuclideanNorm) <
      Matrix.spectralNorm ((V₁of Ω)ᵀ *
        rowCenteredDiag (sliceEff isCol Ω) p (fun _ ↦ true) m * V₂of Ω)}

private lemma measureReal_bad4_slice_le {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (p₀ : unitInterval) (hp₀ : 0 < (p₀ : ℝ)) {a C₁₀ : ℝ} (ha : 1 ≤ a) (hC₁₀ : 12 * a ≤ C₁₀)
    (isCol : Bool) (m : Fin n) (Zof : (Fin n → Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ)
    (Wof : (Fin n → Fin n → Bool) → Matrix (Fin n) (Fin r) ℝ)
    (hZ_inv : ∀ η z₂, Zof (sliceMask isCol m η z₂) = Zof (sliceMask isCol m (fun _ ↦ false) z₂))
    (hW_inv : ∀ η z₂, Wof (sliceMask isCol m η z₂) = Wof (sliceMask isCol m (fun _ ↦ false) z₂)) :
    (bernoulliHomMeasure (Fin n × Fin n) p₀).real (bad4Event (p₀ : ℝ) C₁₀ isCol m Zof Wof) ≤
      (2 * n : ℝ) ^ (-a) := by
  refine measureReal_bernoulliHom_le_of_slice p₀ isCol m _ (by positivity) fun z₂ ↦ ?_
  let Ω₀ := sliceMask isCol m (fun _ ↦ false) z₂
  refine (measureReal_mono fun η hη ↦ ?_).trans
    (probReal_vec_bernstein_slice_le hn hr p₀ hp₀ ha hC₁₀ (Zof Ω₀) (Wof Ω₀) m)
  dsimp only [Set.mem_ofPred_eq, bad4Event] at hη ⊢
  change _ < (centeredObsOp (sliceEff isCol (sliceMask isCol m η z₂)) (p₀ : ℝ)
    (Zof (sliceMask isCol m η z₂)) * Wof (sliceMask isCol m η z₂)).rowL2Norm m at hη
  rw [hZ_inv η z₂, hW_inv η z₂] at hη
  rwa [show (centeredObsOp (sliceEff isCol (sliceMask isCol m η z₂)) (p₀ : ℝ) (Zof Ω₀) *
      Wof Ω₀).rowL2Norm m = (Matrix.of (fun (_ : Fin 1) l ↦ ∑ k : Fin n,
        (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) * Zof Ω₀ m k * Wof Ω₀ k l)).rowL2Norm
        0 from by
    rw [Matrix.rowL2Norm_def, Matrix.rowL2Norm_def]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun l _ ↦ congrArg (· ^ 2) ?_)
    simp only [Matrix.mul_apply, centeredObsOp_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [sliceMask_eval_mem isCol m η z₂ k, mul_assoc]] at hη

private lemma measureReal_bad5_slice_le {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (p₀ : unitInterval) (hp₀ : 0 < (p₀ : ℝ)) {a C₁₀ : ℝ} (ha : 1 ≤ a) (hC₁₀ : 12 * a ≤ C₁₀)
    (isCol : Bool) (m : Fin n) (V₁of V₂of : (Fin n → Fin n → Bool) → Matrix (Fin n) (Fin r) ℝ)
    (hV₁_inv : ∀ η z₂,
      V₁of (sliceMask isCol m η z₂) = V₁of (sliceMask isCol m (fun _ ↦ false) z₂))
    (hV₂_inv : ∀ η z₂,
      V₂of (sliceMask isCol m η z₂) = V₂of (sliceMask isCol m (fun _ ↦ false) z₂))
    (hV₁_norm : ∀ Ω, Matrix.spectralNorm (V₁of Ω) ≤ 1)
    (hV₂_norm : ∀ Ω, Matrix.spectralNorm (V₂of Ω) ≤ 1) :
    (bernoulliHomMeasure (Fin n × Fin n) p₀).real
        (bad5Event (p₀ : ℝ) C₁₀ isCol m V₁of V₂of) ≤
      (2 * n : ℝ) ^ (-a) := by
  refine measureReal_bernoulliHom_le_of_slice p₀ isCol m _ (by positivity) fun z₂ ↦ ?_
  let Ω₀ := sliceMask isCol m (fun _ ↦ false) z₂
  refine (measureReal_mono fun η hη ↦ ?_).trans
    (probReal_mat_bernstein_slice_le hn hr p₀ hp₀ ha hC₁₀ (V₁of Ω₀) (V₂of Ω₀)
      (hV₁_norm Ω₀) (hV₂_norm Ω₀))
  dsimp only [Set.mem_ofPred_eq, bad5Event] at hη ⊢
  change _ < Matrix.spectralNorm ((V₁of (sliceMask isCol m η z₂))ᵀ *
    rowCenteredDiag (sliceEff isCol (sliceMask isCol m η z₂)) (p₀ : ℝ) (fun _ ↦ true) m *
    V₂of (sliceMask isCol m η z₂)) at hη
  rw [hV₁_inv η z₂, hV₂_inv η z₂] at hη
  rwa [show (V₁of Ω₀)ᵀ * rowCenteredDiag (sliceEff isCol (sliceMask isCol m η z₂)) (p₀ : ℝ)
      (fun _ ↦ true) m * V₂of Ω₀ = ∑ k : Fin n, (1 - (if η k then (1 : ℝ) else 0) / (p₀ : ℝ)) •
        Matrix.vecMulVec (V₁of Ω₀ k) (V₂of Ω₀ k) from by
    rw [rowCenteredDiag_transpose_mul_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [sliceMask_eval_mem isCol m η z₂ k]] at hη

private lemma measureReal_rowColDegree_compl_le {n : ℕ} (q : unitInterval) :
    (bernoulliHomMeasure (Fin n × Fin n) q).real
      {ω : Fin n × Fin n → Bool | ¬ ((∀ j : Fin n,
          ((Finset.univ.filter fun k : Fin n ↦ ω (j, k) = true).card : ℝ) ≤ 2 * (q : ℝ) * n) ∧
        (∀ k : Fin n,
          ((Finset.univ.filter fun j : Fin n ↦ ω (j, k) = true).card : ℝ) ≤ 2 * (q : ℝ) * n))} ≤
      2 * (n : ℝ) * Real.exp (-((q : ℝ) * n) / 3) := by
  let μ := bernoulliHomMeasure (Fin n × Fin n) q
  have hdir (g : Fin n → Fin n → Fin n × Fin n) (hg : ∀ a, Function.Injective (g a)) :
      μ.real (⋃ a : Fin n, {ω | 2 * (q : ℝ) * n <
        ((Finset.univ.filter fun b : Fin n ↦ ω (g a b) = true).card : ℝ)}) ≤
        (n : ℝ) * Real.exp (-((q : ℝ) * n) / 3) := by
    have h1 := MeasureTheory.measureReal_biUnion_finset_le (μ := μ) (Finset.univ : Finset (Fin n))
      (fun a ↦ {ω | 2 * (q : ℝ) * n <
        ((Finset.univ.filter fun b : Fin n ↦ ω (g a b) = true).card : ℝ)})
    simp only [Finset.mem_univ, Set.iUnion_true] at h1
    have hslice (a : Fin n) : μ.real {ω | 2 * (q : ℝ) * n <
        ((Finset.univ.filter fun b : Fin n ↦ ω (g a b) = true).card : ℝ)} ≤
        Real.exp (-((q : ℝ) * n) / 3) := by
      let X : Fin n → (Fin n × Fin n → Bool) → ℝ := fun k ω ↦ if ω (g a k) then 1 else 0
      have hX_ind : iIndepFun X μ :=
        ((ProbabilityTheory.iIndepFun_eval_bernoulliProdMeasure (fun _ : Fin n × Fin n ↦ q)).precomp
          (hg a)).comp (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _)
      have hX_01 : ∀ k ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (0 : ℝ) 1 :=
        fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ by
          by_cases h : ω (g a k) = true <;> norm_num [X, h]
      have hsum_exp : (∑ k : Fin n, μ[X k]) = (q : ℝ) * n := by
        have hcoord (k : Fin n) : μ[X k] = (q : ℝ) := integral_bernoulliHom_indicator q (g a k)
        simp [hcoord, mul_comm]
      have hch := hX_ind.measureReal_sum_ge_one_add_mul_le_exp_div_three (s := Finset.univ)
        (δ := 1) (fun _ _ ↦ aemeasurable_pi_bool _) hX_01 zero_le_one le_rfl
      rw [hsum_exp] at hch
      refine (measureReal_mono fun ω hω ↦ ?_).trans (hch.trans_eq (by ring_nf))
      dsimp only [Set.mem_ofPred_eq] at hω ⊢
      rw [Finset.card_filter] at hω
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hω
      change _ ≤ ∑ k : Fin n, X k ω; dsimp only [X]; linarith
    exact h1.trans ((Finset.sum_le_sum fun a _ ↦ hslice a).trans_eq (by simp))
  have hrow := hdir (fun j k ↦ (j, k)) fun _ _ _ h ↦ by simpa using congrArg Prod.snd h
  have hcol := hdir (fun k j ↦ (j, k)) fun _ _ _ h ↦ by simpa using congrArg Prod.fst h
  have hsub : {ω : Fin n × Fin n → Bool | ¬ ((∀ j : Fin n,
        ((Finset.univ.filter fun k : Fin n ↦ ω (j, k) = true).card : ℝ) ≤ 2 * (q : ℝ) * n) ∧
      (∀ k : Fin n,
        ((Finset.univ.filter fun j : Fin n ↦ ω (j, k) = true).card : ℝ) ≤ 2 * (q : ℝ) * n))} ⊆
      (⋃ j : Fin n, {ω | 2 * (q : ℝ) * n <
          ((Finset.univ.filter fun k : Fin n ↦ ω (j, k) = true).card : ℝ)}) ∪
        (⋃ k : Fin n, {ω | 2 * (q : ℝ) * n <
          ((Finset.univ.filter fun j : Fin n ↦ ω (j, k) = true).card : ℝ)}) := by
    intro ω hω; simp only [Set.mem_ofPred_eq, not_and, not_forall, not_le, Set.mem_union] at hω ⊢
    by_cases hr : ∃ j : Fin n, 2 * (q : ℝ) * n <
        ((Finset.univ.filter fun k : Fin n ↦ ω (j, k) = true).card : ℝ)
    · exact Or.inl (Set.mem_iUnion.mpr hr)
    · refine Or.inr (Set.mem_iUnion.mpr (hω fun j ↦ ?_)); push Not at hr; exact hr j
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

private lemma l2_opNorm_entryMatrix_le {n : ℕ} (j k : Fin n) (c : ℝ) :
    ‖Matrix.of (fun a b : Fin n ↦ if a = j ∧ b = k then c else 0)‖ ≤ |c| := by
  rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_le_iff (abs_nonneg c)]
  intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg c) (norm_nonneg x))).mp ?_
  rw [mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hterm (a : Fin n) :
      ‖((Matrix.of (fun u v : Fin n ↦ if u = j ∧
        v = k then c else 0)).toEuclideanLin x).ofLp a‖ ^ 2 =
        if a = j then c ^ 2 * ‖x.ofLp k‖ ^ 2 else 0 := by
    have hcoord :
        ((Matrix.of (fun u v : Fin n ↦ if u = j ∧ v = k then c else 0)).toEuclideanLin x).ofLp a =
          ∑ b : Fin n, (if a = j ∧ b = k then c else 0) * x.ofLp b := rfl
    rw [hcoord, Real.norm_eq_abs, sq_abs]
    by_cases haj : a = j
    · subst haj
      simp only [true_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Real.norm_eq_abs, sq_abs]
      ring
    · simp [haj]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖x.ofLp b‖) (Finset.mem_univ k)) (sq_nonneg c)

private lemma l2_opNorm_diagonal_nonneg_le {n : ℕ} (d : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ B) :
    ‖Matrix.diagonal d‖ ≤ B := by
  rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_le_iff hB]
  intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ((Matrix.diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
    change (Matrix.diagonal d *ᵥ x.ofLp) i = _
    rw [Matrix.mulVec_diagonal]
  rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hd i).1 (hd i).2 2) (sq_nonneg _)

private lemma probReal_centeredObsOp_log_tail {n : ℕ} (hn : 2 ≤ n) (p₀ : unitInterval)
    (hp₀ : 0 < (p₀ : ℝ)) {a : ℝ} (ha : 1 ≤ a) (Z : Matrix (Fin n) (Fin n) ℝ) :
    let σ₀ := max Z.maxRowEuclideanNorm Zᵀ.maxRowEuclideanNorm
    (bernoulliHomMeasure (Fin n × Fin n) p₀).real
        {ω | 3 * (Real.sqrt (a * ((1 / (p₀ : ℝ)) * σ₀ ^ 2) * Real.log (2 * n : ℝ)) +
          a * ((1 / (p₀ : ℝ)) * maxAbsNorm Z) * Real.log (2 * n : ℝ)) <
          Matrix.spectralNorm (centeredObsOp (maskOfConfig ω) (p₀ : ℝ) Z)} ≤
      (2 * n : ℝ) ^ (-a) := by
  intro σ₀
  let E_entry : Fin n × Fin n → Matrix (Fin n) (Fin n) ℝ :=
    fun q ↦ Matrix.of fun u v ↦ if u = q.1 ∧ v = q.2 then Z q.1 q.2 else 0
  let X : Fin n × Fin n → (Fin n × Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ :=
    fun q ω ↦ (1 - (if ω q then (1 : ℝ) else 0) / (p₀ : ℝ)) • E_entry q
  have hX_ind : iIndepFun X (bernoulliHomMeasure (Fin n × Fin n) p₀) :=
    (ProbabilityTheory.iIndepFun_eval_bernoulliProdMeasure
      (fun _ : Fin n × Fin n ↦ p₀)).comp
      (fun q b ↦ (1 - (if b then (1 : ℝ) else 0) / (p₀ : ℝ)) • E_entry q)
      (fun _ ↦ measurable_of_countable _)
  have hX_mean : ∀ q ∈ (Finset.univ : Finset (Fin n × Fin n)),
      ∫ ω, X q ω ∂(bernoulliHomMeasure (Fin n × Fin n) p₀) = 0 := fun q _ ↦ by
    change ∫ ω : Fin n × Fin n → Bool,
      (1 - (if ω q then (1 : ℝ) else 0) / (p₀ : ℝ)) • E_entry q
        ∂(bernoulliHomMeasure (Fin n × Fin n) p₀) = 0
    rw [integral_smul_const, (bernoulliHom_delta_moments p₀ hp₀ q).1, zero_smul]
  have hX_bdd : ∀ q ∈ (Finset.univ : Finset (Fin n × Fin n)),
      ∀ᵐ ω ∂(bernoulliHomMeasure (Fin n × Fin n) p₀),
        ‖X q ω‖ ≤ (1 / (p₀ : ℝ)) * maxAbsNorm Z := fun q _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rw [show X q ω = _ from rfl, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_one_sub_ite_div_le p₀ hp₀ (ω q))
        ((l2_opNorm_entryMatrix_le q.1 q.2 (Z q.1 q.2)).trans
          (abs_apply_le_maxAbsNorm Z q.1 q.2))
        (norm_nonneg _) (by positivity)
  have hE_mul_t (q : Fin n × Fin n) :
      E_entry q * (E_entry q)ᵀ =
        Matrix.of fun u v ↦ if u = q.1 ∧ v = q.1 then Z q.1 q.2 ^ 2 else 0 := by
    ext u v
    rw [Matrix.mul_apply]
    by_cases huq : u = q.1 <;> by_cases hvq : v = q.1
    · subst huq; simp only [hvq, and_self, ↓reduceIte, E_entry, Matrix.transpose_apply,
        Matrix.of_apply, true_and]
      rw [Finset.sum_eq_single q.2]
      · simp [sq]
      · intro k _ hkq; simp [hkq]
      · intro h; exact absurd (Finset.mem_univ q.2) h
    · simp only [huq, hvq, and_false, ↓reduceIte, E_entry, Matrix.transpose_apply,
        Matrix.of_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by simp
    · simp only [huq, hvq, false_and, ↓reduceIte, E_entry, Matrix.transpose_apply,
        Matrix.of_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by simp
    · simp only [huq, hvq, and_self, ↓reduceIte, E_entry, Matrix.transpose_apply,
        Matrix.of_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by simp
  have ht_mul_E (q : Fin n × Fin n) :
      (E_entry q)ᵀ * E_entry q =
        Matrix.of fun u v ↦ if u = q.2 ∧ v = q.2 then Z q.1 q.2 ^ 2 else 0 := by
    ext u v
    rw [Matrix.mul_apply]
    by_cases huq : u = q.2 <;> by_cases hvq : v = q.2
    · subst huq; simp only [hvq, and_self, ↓reduceIte, E_entry, Matrix.transpose_apply,
        Matrix.of_apply, and_true]
      rw [Finset.sum_eq_single q.1]
      · simp [sq]
      · intro j _ hjq; simp [hjq]
      · intro h; exact absurd (Finset.mem_univ q.1) h
    · simp only [huq, hvq, and_false, ↓reduceIte, E_entry, Matrix.transpose_apply,
        Matrix.of_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
    · simp only [huq, hvq, false_and, ↓reduceIte, E_entry, Matrix.transpose_apply,
        Matrix.of_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
    · simp only [huq, hvq, and_self, ↓reduceIte, E_entry, Matrix.transpose_apply,
        Matrix.of_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
  have h1p_nn : 0 ≤ (1 - (p₀ : ℝ)) / (p₀ : ℝ) :=
    div_nonneg (sub_nonneg.mpr (unitInterval.le_one p₀)) hp₀.le
  have h1p_le : (1 - (p₀ : ℝ)) / (p₀ : ℝ) ≤ 1 / (p₀ : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [hp₀]) hp₀.le
  have hvar_left : ‖∑ q : Fin n × Fin n,
      ∫ ω, X q ω * (X q ω)ᵀ ∂(bernoulliHomMeasure (Fin n × Fin n) p₀)‖ ≤
      (1 / (p₀ : ℝ)) * σ₀ ^ 2 := by
    have hsum_eq : (∑ q : Fin n × Fin n,
        ∫ ω, X q ω * (X q ω)ᵀ ∂(bernoulliHomMeasure (Fin n × Fin n) p₀)) =
        ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) • Matrix.diagonal (fun j : Fin n ↦ Z.rowL2Norm j ^ 2) := by
      have hterm (q : Fin n × Fin n) :
          ∫ ω, X q ω * (X q ω)ᵀ ∂(bernoulliHomMeasure (Fin n × Fin n) p₀) =
            ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) • (E_entry q * (E_entry q)ᵀ) := by
        have hmul (ω : Fin n × Fin n → Bool) :
            X q ω * (X q ω)ᵀ =
              ((1 - (if ω q then (1 : ℝ) else 0) / (p₀ : ℝ)) ^ 2) • (E_entry q * (E_entry q)ᵀ) := by
          dsimp only [X]
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
        simp_rw [hmul, integral_smul_const, (bernoulliHom_delta_moments p₀ hp₀ q).2]
      simp_rw [hterm, ← Finset.smul_sum]
      congr 1; ext u v
      rw [Matrix.sum_apply, Fintype.sum_prod_type]
      simp_rw [hE_mul_t]
      by_cases huv : u = v
      · subst huv
        rw [Matrix.diagonal_apply_eq, Z.rowL2Norm_sq]
        rw [Finset.sum_eq_single u]
        · simp
        · intro j _ hju
          exact Finset.sum_eq_zero fun k _ ↦ by
            simp only [Matrix.of_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hju
        · intro h; exact absurd (Finset.mem_univ u) h
      · rw [Matrix.diagonal_apply_ne _ huv]
        exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          simp only [Matrix.of_apply]; split_ifs with h
          · exact absurd (h.1.trans h.2.symm) huv
          · rfl
    rw [hsum_eq, norm_smul, Real.norm_of_nonneg h1p_nn]
    have hdiag : ‖Matrix.diagonal (fun j : Fin n ↦ Z.rowL2Norm j ^ 2)‖ ≤ σ₀ ^ 2 := by
      refine l2_opNorm_diagonal_nonneg_le _ (sq_nonneg σ₀) fun j ↦ ⟨sq_nonneg _, ?_⟩
      exact pow_le_pow_left₀ (Z.rowL2Norm_nonneg j)
        ((Z.rowL2Norm_le_maxRowEuclideanNorm j).trans (le_max_left _ _)) 2
    exact mul_le_mul h1p_le hdiag (norm_nonneg _) (by positivity)
  have hvar_right : ‖∑ q : Fin n × Fin n,
      ∫ ω, (X q ω)ᵀ * X q ω ∂(bernoulliHomMeasure (Fin n × Fin n) p₀)‖ ≤
      (1 / (p₀ : ℝ)) * σ₀ ^ 2 := by
    have hsum_eq : (∑ q : Fin n × Fin n,
        ∫ ω, (X q ω)ᵀ * X q ω ∂(bernoulliHomMeasure (Fin n × Fin n) p₀)) =
        ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) • Matrix.diagonal (fun k : Fin n ↦ Zᵀ.rowL2Norm k ^ 2) := by
      have hterm (q : Fin n × Fin n) :
          ∫ ω, (X q ω)ᵀ * X q ω ∂(bernoulliHomMeasure (Fin n × Fin n) p₀) =
            ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) • ((E_entry q)ᵀ * E_entry q) := by
        have hmul (ω : Fin n × Fin n → Bool) :
            (X q ω)ᵀ * X q ω =
              ((1 - (if ω q then (1 : ℝ) else 0) / (p₀ : ℝ)) ^ 2) • ((E_entry q)ᵀ * E_entry q) := by
          dsimp only [X]
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
        simp_rw [hmul, integral_smul_const, (bernoulliHom_delta_moments p₀ hp₀ q).2]
      simp_rw [hterm, ← Finset.smul_sum]
      congr 1; ext u v
      rw [Matrix.sum_apply, Fintype.sum_prod_type]
      simp_rw [ht_mul_E]
      by_cases huv : u = v
      · subst huv
        rw [Matrix.diagonal_apply_eq, Zᵀ.rowL2Norm_sq, Finset.sum_comm]
        rw [Finset.sum_eq_single u]
        · simp [Matrix.transpose_apply]
        · intro k _ hku
          exact Finset.sum_eq_zero fun j _ ↦ by
            simp only [Matrix.of_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hku
        · intro h; exact absurd (Finset.mem_univ u) h
      · rw [Matrix.diagonal_apply_ne _ huv]
        exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          simp only [Matrix.of_apply]; split_ifs with h
          · exact absurd (h.1.trans h.2.symm) huv
          · rfl
    rw [hsum_eq, norm_smul, Real.norm_of_nonneg h1p_nn]
    have hdiag : ‖Matrix.diagonal (fun k : Fin n ↦ Zᵀ.rowL2Norm k ^ 2)‖ ≤ σ₀ ^ 2 := by
      refine l2_opNorm_diagonal_nonneg_le _ (sq_nonneg σ₀) fun k ↦ ⟨sq_nonneg _, ?_⟩
      exact pow_le_pow_left₀ (Zᵀ.rowL2Norm_nonneg k)
        ((Zᵀ.rowL2Norm_le_maxRowEuclideanNorm k).trans (le_max_right _ _)) 2
    exact mul_le_mul h1p_le hdiag (norm_nonneg _) (by positivity)
  have hd2 : 2 ≤ Fintype.card (Fin n) + Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]; omega
  have hd_real : (Fintype.card (Fin n) : ℝ) + (Fintype.card (Fin n) : ℝ) = 2 * n := by
    simp only [Fintype.card_fin]; ring
  have hrect := rectangular_matrix_bernstein_log_tail_lt hX_ind
    (fun _ ↦ aemeasurable_pi_bool _) (mul_nonneg (by positivity) (maxAbsNorm_nonneg Z))
    hX_mean hX_bdd (max_le hvar_left hvar_right) hd2 ha
  rw [hd_real] at hrect
  have hsum_eq (ω : Fin n × Fin n → Bool) :
      ∑ q : Fin n × Fin n, X q ω = centeredObsOp (maskOfConfig ω) (p₀ : ℝ) Z := by
    ext u v
    rw [Matrix.sum_apply, Fintype.sum_prod_type, centeredObsOp_apply]
    simp only [X, E_entry, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, maskOfConfig_apply]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro k _ hkv; simp [hkv.symm]
      · intro h; exact absurd (Finset.mem_univ v) h
    · intro j _ hju; exact Finset.sum_eq_zero fun k _ ↦ by
        simp only [mul_eq_zero]; right; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hju
    · intro h; exact absurd (Finset.mem_univ u) h
  refine (measureReal_mono fun ω hω ↦ ?_).trans hrect
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hsum_eq ω, ← Matrix.spectralNorm_eq_l2OpNorm]
  exact hω

private lemma measureReal_clause1_compl_le {n r : ℕ} (P : RMCProblem n r) (p₀ : unitInterval)
    (hp₀ : 0 < (p₀ : ℝ)) {c₄ a : ℝ} (ha : 1 ≤ a) (hc₄ : 6 * a ≤ c₄) :
    (bernoulliHomMeasure (Fin n × Fin n) p₀).real
        {ω | c₄ * ((Real.log n / (p₀ : ℝ)) * maxAbsNorm P.Lstar +
          Real.sqrt (Real.log n / (p₀ : ℝ)) *
            max P.Lstar.maxRowEuclideanNorm P.Lstarᵀ.maxRowEuclideanNorm) <
          Matrix.spectralNorm (centeredObsOp (maskOfConfig ω) (p₀ : ℝ) P.Lstar)} ≤
      (2 * n : ℝ) ^ (-a) := by
  have hn : 2 ≤ n := by have := P.hr_pos; have := P.hr_lt; omega
  have htail := probReal_centeredObsOp_log_tail hn p₀ hp₀ ha P.Lstar
  let σ₀ := max P.Lstar.maxRowEuclideanNorm P.Lstarᵀ.maxRowEuclideanNorm
  have hσ₀_nn : 0 ≤ σ₀ := le_max_of_le_left P.Lstar.maxRowEuclideanNorm_nonneg
  have hlog2n : 0 ≤ Real.log (2 * n : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n) : (1 : ℝ) < 2 * n)).le
  have hthresh : 3 * (Real.sqrt (a * ((1 / (p₀ : ℝ)) * σ₀ ^ 2) * Real.log (2 * n : ℝ)) +
      a * ((1 / (p₀ : ℝ)) * maxAbsNorm P.Lstar) * Real.log (2 * n : ℝ)) ≤
      c₄ * ((Real.log n / (p₀ : ℝ)) * maxAbsNorm P.Lstar +
        Real.sqrt (Real.log n / (p₀ : ℝ)) * σ₀) := by
    obtain ⟨hc1, hc2⟩ := bernoulli_tail_coeffs hn hp₀ ha (by linarith : 12 * a ≤ 2 * c₄)
    rw [show (2 * c₄) / 2 = c₄ by ring] at hc1 hc2
    have hsq : Real.sqrt (a * ((1 / (p₀ : ℝ)) * σ₀ ^ 2) * Real.log (2 * n : ℝ)) =
        Real.sqrt (a * Real.log (2 * n : ℝ) / (p₀ : ℝ)) * σ₀ := by
      rw [show a * ((1 / (p₀ : ℝ)) * σ₀ ^ 2) * Real.log (2 * n : ℝ) =
        (a * Real.log (2 * n : ℝ) / (p₀ : ℝ)) * σ₀ ^ 2 by ring,
        Real.sqrt_mul (div_nonneg (mul_nonneg (by linarith) hlog2n) hp₀.le), Real.sqrt_sq hσ₀_nn]
    rw [hsq, show a * ((1 / (p₀ : ℝ)) * maxAbsNorm P.Lstar) * Real.log (2 * n : ℝ) =
      (a * Real.log (2 * n : ℝ) / (p₀ : ℝ)) * maxAbsNorm P.Lstar by ring, mul_add]
    have h1 := mul_le_mul_of_nonneg_right hc1 hσ₀_nn
    have h2 := mul_le_mul_of_nonneg_right hc2 (maxAbsNorm_nonneg P.Lstar)
    rw [mul_add]; linarith
  refine (measureReal_mono fun ω hω ↦ ?_).trans htail
  exact hthresh.trans_lt hω

private lemma measureReal_clause2_compl_le {n : ℕ} (hn : 2 ≤ n) (p₀ : unitInterval)
    (hp₀ : 0 < (p₀ : ℝ)) {c₅ a : ℝ} (ha : 1 ≤ a)
    (hp₀_low : 2 * a * Real.log n / n ≤ (p₀ : ℝ)) (hc₅ : 6 * Real.sqrt (2 * a) ≤ c₅) :
    (bernoulliHomMeasure (Fin n × Fin n) p₀).real
        {ω | c₅ * Real.sqrt (n * Real.log n / (p₀ : ℝ)) <
          Matrix.spectralNorm
            (centeredObsOp (maskOfConfig ω) (p₀ : ℝ) (Matrix.of fun _ _ ↦ (1 : ℝ)))} ≤
      (2 * n : ℝ) ^ (-a) := by
  let onesMat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have htail := probReal_centeredObsOp_log_tail hn p₀ hp₀ ha onesMat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmax_one : maxAbsNorm onesMat ≤ 1 :=
    (maxAbsNorm_le_iff onesMat zero_le_one).mpr fun _ _ ↦ by norm_num [onesMat]
  have hrow_ones : onesMat.maxRowEuclideanNorm ≤ Real.sqrt n := by
    refine (onesMat.maxRowEuclideanNorm_le_iff_rowL2Norm (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [onesMat.rowL2Norm_def]
    simp [onesMat, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hcol_ones : onesMatᵀ.maxRowEuclideanNorm ≤ Real.sqrt n := by
    refine (onesMatᵀ.maxRowEuclideanNorm_le_iff_rowL2Norm (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [onesMatᵀ.rowL2Norm_def]
    simp [onesMat, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hσ₀_le : max onesMat.maxRowEuclideanNorm onesMatᵀ.maxRowEuclideanNorm ≤ Real.sqrt n :=
    max_le hrow_ones hcol_ones
  have hσ₀_sq : max onesMat.maxRowEuclideanNorm onesMatᵀ.maxRowEuclideanNorm ^ 2 ≤ n := by
    calc max onesMat.maxRowEuclideanNorm onesMatᵀ.maxRowEuclideanNorm ^ 2
        ≤ Real.sqrt n ^ 2 :=
          pow_le_pow_left₀ (le_max_of_le_left onesMat.maxRowEuclideanNorm_nonneg) hσ₀_le 2
      _ = n := Real.sq_sqrt hn_pos.le
  have hlog2n : Real.log (2 * n : ℝ) ≤ 2 * Real.log n := log_two_mul_le hn
  have hlog2n_nn : 0 ≤ Real.log (2 * n : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n) : (1 : ℝ) < 2 * n)).le
  have hlin_le_sqrt :
      a * ((1 / (p₀ : ℝ)) * maxAbsNorm onesMat) * Real.log (2 * n : ℝ) ≤
        Real.sqrt (a * ((1 / (p₀ : ℝ)) * (n : ℝ)) * Real.log (2 * n : ℝ)) := by
    have hamp : a * Real.log (2 * n : ℝ) / (p₀ : ℝ) ≤ n := by
      have hmul : 2 * a * Real.log n ≤ (p₀ : ℝ) * n := by
        have := mul_le_mul_of_nonneg_right hp₀_low hn_pos.le
        rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
      have ha_nn : 0 ≤ a := by linarith
      have h1 : a * Real.log (2 * n : ℝ) ≤ (p₀ : ℝ) * n :=
        (mul_le_mul_of_nonneg_left hlog2n ha_nn).trans (by linarith)
      exact (div_le_iff₀ hp₀).mpr (by linarith)
    calc a * ((1 / (p₀ : ℝ)) * maxAbsNorm onesMat) * Real.log (2 * n : ℝ)
        ≤ a * ((1 / (p₀ : ℝ)) * 1) * Real.log (2 * n : ℝ) := by gcongr
      _ = a * Real.log (2 * n : ℝ) / (p₀ : ℝ) := by ring
      _ = Real.sqrt ((a * Real.log (2 * n : ℝ) / (p₀ : ℝ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((a * Real.log (2 * n : ℝ) / (p₀ : ℝ)) * n) := by
          refine Real.sqrt_le_sqrt ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left hamp (by positivity)
      _ = Real.sqrt (a * ((1 / (p₀ : ℝ)) * (n : ℝ)) * Real.log (2 * n : ℝ)) := by ring_nf
  have hthresh :
      3 * (Real.sqrt (a * ((1 / (p₀ : ℝ)) *
          max onesMat.maxRowEuclideanNorm onesMatᵀ.maxRowEuclideanNorm ^ 2) *
          Real.log (2 * n : ℝ)) +
        a * ((1 / (p₀ : ℝ)) * maxAbsNorm onesMat) * Real.log (2 * n : ℝ)) ≤
      c₅ * Real.sqrt (n * Real.log n / (p₀ : ℝ)) := by
    calc 3 * (Real.sqrt (a * ((1 / (p₀ : ℝ)) *
            max onesMat.maxRowEuclideanNorm onesMatᵀ.maxRowEuclideanNorm ^ 2) *
            Real.log (2 * n : ℝ)) +
          a * ((1 / (p₀ : ℝ)) * maxAbsNorm onesMat) * Real.log (2 * n : ℝ))
        ≤ 3 * (Real.sqrt (a * ((1 / (p₀ : ℝ)) * (n : ℝ)) * Real.log (2 * n : ℝ)) +
            Real.sqrt (a * ((1 / (p₀ : ℝ)) * (n : ℝ)) * Real.log (2 * n : ℝ))) := by
          gcongr
      _ = 6 * Real.sqrt (a * (n : ℝ) * Real.log (2 * n : ℝ) / (p₀ : ℝ)) := by
          rw [show a * ((1 / (p₀ : ℝ)) * (n : ℝ)) * Real.log (2 * n : ℝ) =
            a * (n : ℝ) * Real.log (2 * n : ℝ) / (p₀ : ℝ) by ring]
          ring
      _ ≤ 6 * Real.sqrt (a * (n : ℝ) * (2 * Real.log n) / (p₀ : ℝ)) := by gcongr
      _ = (6 * Real.sqrt (2 * a)) * Real.sqrt (n * Real.log n / (p₀ : ℝ)) := by
          rw [mul_assoc 6, ← Real.sqrt_mul (by linarith : 0 ≤ 2 * a),
            show 2 * a * (n * Real.log n / (p₀ : ℝ)) =
              a * (n : ℝ) * (2 * Real.log n) / (p₀ : ℝ) by ring]
      _ ≤ c₅ * Real.sqrt (n * Real.log n / (p₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hc₅ (Real.sqrt_nonneg _)
  refine (measureReal_mono fun ω hω ↦ ?_).trans htail
  exact hthresh.trans_lt hω

private lemma measureReal_biUnion_two_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} (I : Finset ι) (A B : ι → Fin n → Set α) {bound : ℝ}
    (hA : ∀ t ∈ I, ∀ m, μ.real (A t m) ≤ bound) (hB : ∀ t ∈ I, ∀ m, μ.real (B t m) ≤ bound) :
    μ.real (⋃ t ∈ I, ⋃ m ∈ (Finset.univ : Finset (Fin n)), A t m ∪ B t m) ≤
      2 * (I.card : ℝ) * n * bound := by
  refine (MeasureTheory.measureReal_biUnion_finset_le (μ := μ) I _).trans ?_
  calc ∑ t ∈ I, μ.real (⋃ m ∈ (Finset.univ : Finset (Fin n)), A t m ∪ B t m)
      ≤ ∑ t ∈ I, ∑ m ∈ (Finset.univ : Finset (Fin n)), μ.real (A t m ∪ B t m) :=
        Finset.sum_le_sum fun t _ ↦ MeasureTheory.measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _t ∈ I, ∑ _m ∈ (Finset.univ : Finset (Fin n)), (bound + bound) :=
        Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun m _ ↦
          (measureReal_union_le _ _).trans (add_le_add (hA t ht m) (hB t ht m))
    _ = 2 * (I.card : ℝ) * n * bound := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Non-asymptotic high-probability failure bound for `RMCGoodEvent` on the canonical homogeneous
Bernoulli product measure `ProbabilityTheory.bernoulliHomMeasure (Fin n × Fin n) p₀`
(`Assumption 2`). -/
theorem measureReal_rmcGoodEvent_compl_le {n r : ℕ} (P : RMCProblem n r)
    (T : ℝ → ℝ → ℝ) (p₀ : unitInterval) (β γ : ℝ) (T_max : ℕ)
    {c₄ c₅ C₁₀ a : ℝ} (hp₀ : 0 < (p₀ : ℝ)) (ha : 1 ≤ a)
    (hp₀_low : 2 * a * Real.log n / n ≤ (p₀ : ℝ))
    (hc₄ : 6 * a ≤ c₄) (hc₅ : 6 * Real.sqrt (2 * a) ≤ c₅) (hC₁₀ : 12 * a ≤ C₁₀) :
    (bernoulliHomMeasure (Fin n × Fin n) p₀).real
        {ω | RMCGoodEvent P (maskOfConfig ω) T (p₀ : ℝ) β γ T_max c₄ c₅ C₁₀}ᶜ ≤
      (2 + 4 * (T_max : ℝ) * n) * (2 * n : ℝ) ^ (-a) +
        2 * (n : ℝ) * Real.exp (-((p₀ : ℝ) * n) / 3) := by
  let μ := bernoulliHomMeasure (Fin n × Fin n) p₀
  have hn : 2 ≤ n := by have := P.hr_pos; have := P.hr_lt; omega
  have hr : r ≤ n := P.hr_lt.le
  have hnot_row (m : Fin n) z₂ η₀ η :
      ∀ j k, j ≠ m → sliceMask false m η z₂ j k = sliceMask false m η₀ z₂ j k :=
    fun _ _ h ↦ sliceMask_eval_of_notMem false m z₂ _ _ (by simp [sliceSet, h])
  have hnot_col (m : Fin n) z₂ η₀ η :
      ∀ j k, k ≠ m → sliceMask true m η z₂ j k = sliceMask true m η₀ z₂ j k :=
    fun _ _ h ↦ sliceMask_eval_of_notMem true m z₂ _ _ (by simp [sliceSet, h])
  let Z4r (t : ℕ) (m : Fin n) (Ω : Fin n → Fin n → Bool) :=
    rmcLooL P.Lstar P.Sstar Ω T (p₀ : ℝ) β γ r (rowLOO m) t - P.Lstar
  let V4r (t : ℕ) (m : Fin n) (Ω : Fin n → Fin n → Bool) :=
    rmcLooV P Ω T (p₀ : ℝ) β γ (rowLOO m) (t + 1)
  let Z4c (t : ℕ) (m : Fin n) (Ω : Fin n → Fin n → Bool) :=
    (rmcLooL P.Lstar P.Sstar Ω T (p₀ : ℝ) β γ r (colLOO m) t - P.Lstar)ᵀ
  let U4c (t : ℕ) (m : Fin n) (Ω : Fin n → Fin n → Bool) :=
    rmcLooU P Ω T (p₀ : ℝ) β γ (colLOO m) (t + 1)
  let V5r (t : ℕ) (m : Fin n) (Ω : Fin n → Fin n → Bool) :=
    rmcLooV P Ω T (p₀ : ℝ) β γ (rowLOO m) t
  let U5c (t : ℕ) (m : Fin n) (Ω : Fin n → Fin n → Bool) :=
    rmcLooU P Ω T (p₀ : ℝ) β γ (colLOO m) t
  let Bad4Row (t : ℕ) (m : Fin n) := bad4Event (p₀ : ℝ) C₁₀ false m (Z4r t m) (V4r t m)
  let Bad4Col (t : ℕ) (m : Fin n) := bad4Event (p₀ : ℝ) C₁₀ true m (Z4c t m) (U4c t m)
  let Bad5Row (t : ℕ) (m : Fin n) := bad5Event (p₀ : ℝ) C₁₀ false m (V5r t m) (V5r (t + 1) m)
  let Bad5Col (t : ℕ) (m : Fin n) := bad5Event (p₀ : ℝ) C₁₀ true m (U5c t m) (U5c (t + 1) m)
  have hBad4Row (t : ℕ) (m : Fin n) : μ.real (Bad4Row t m) ≤ (2 * n : ℝ) ^ (-a) :=
    measureReal_bad4_slice_le hn hr p₀ hp₀ ha hC₁₀ false m (Z4r t m) (V4r t m)
      (fun η z₂ ↦ by dsimp only [Z4r]; rw [rmcLooL_rowLOO_eq_of_ne P.Lstar P.Sstar _ _ T
        (p₀ : ℝ) β γ r m t (hnot_row m z₂ _ η)])
      (fun η z₂ ↦ rmcLooV_rowLOO_eq_of_ne P _ _ T (p₀ : ℝ) β γ m (t + 1) (by omega)
        (hnot_row m z₂ _ η))
  have hBad4Col (t : ℕ) (m : Fin n) : μ.real (Bad4Col t m) ≤ (2 * n : ℝ) ^ (-a) :=
    measureReal_bad4_slice_le hn hr p₀ hp₀ ha hC₁₀ true m (Z4c t m) (U4c t m)
      (fun η z₂ ↦ by dsimp only [Z4c]; rw [rmcLooL_colLOO_eq_of_ne P.Lstar P.Sstar _ _ T
        (p₀ : ℝ) β γ r m t (hnot_col m z₂ _ η)])
      (fun η z₂ ↦ rmcLooU_colLOO_eq_of_ne P _ _ T (p₀ : ℝ) β γ m (t + 1) (by omega)
        (hnot_col m z₂ _ η))
  have hBad5Row (t : ℕ) (ht1 : 1 ≤ t) (m : Fin n) : μ.real (Bad5Row t m) ≤ (2 * n : ℝ) ^ (-a) :=
    measureReal_bad5_slice_le hn hr p₀ hp₀ ha hC₁₀ false m (V5r t m) (V5r (t + 1) m)
      (fun η z₂ ↦ rmcLooV_rowLOO_eq_of_ne P _ _ T (p₀ : ℝ) β γ m t ht1 (hnot_row m z₂ _ η))
      (fun η z₂ ↦ rmcLooV_rowLOO_eq_of_ne P _ _ T (p₀ : ℝ) β γ m (t + 1) (by omega)
        (hnot_row m z₂ _ η))
      (fun Ω ↦ spectralNorm_rmcLooV_le_one P Ω T (p₀ : ℝ) β γ (rowLOO m) t)
      (fun Ω ↦ spectralNorm_rmcLooV_le_one P Ω T (p₀ : ℝ) β γ (rowLOO m) (t + 1))
  have hBad5Col (t : ℕ) (ht1 : 1 ≤ t) (m : Fin n) : μ.real (Bad5Col t m) ≤ (2 * n : ℝ) ^ (-a) :=
    measureReal_bad5_slice_le hn hr p₀ hp₀ ha hC₁₀ true m (U5c t m) (U5c (t + 1) m)
      (fun η z₂ ↦ rmcLooU_colLOO_eq_of_ne P _ _ T (p₀ : ℝ) β γ m t ht1 (hnot_col m z₂ _ η))
      (fun η z₂ ↦ rmcLooU_colLOO_eq_of_ne P _ _ T (p₀ : ℝ) β γ m (t + 1) (by omega)
        (hnot_col m z₂ _ η))
      (fun Ω ↦ spectralNorm_rmcLooU_le_one P Ω T (p₀ : ℝ) β γ (colLOO m) t)
      (fun Ω ↦ spectralNorm_rmcLooU_le_one P Ω T (p₀ : ℝ) β γ (colLOO m) (t + 1))
  let Bad₁ : Set (Fin n × Fin n → Bool) := {ω | c₄ * ((Real.log n / (p₀ : ℝ)) *
      maxAbsNorm P.Lstar + Real.sqrt (Real.log n / (p₀ : ℝ)) *
        max P.Lstar.maxRowEuclideanNorm P.Lstarᵀ.maxRowEuclideanNorm) <
    Matrix.spectralNorm (centeredObsOp (maskOfConfig ω) (p₀ : ℝ) P.Lstar)}
  let Bad₂ : Set (Fin n × Fin n → Bool) := {ω | c₅ * Real.sqrt (n * Real.log n / (p₀ : ℝ)) <
    Matrix.spectralNorm (centeredObsOp (maskOfConfig ω) (p₀ : ℝ) (Matrix.of fun _ _ ↦ (1 : ℝ)))}
  let Bad₃ : Set (Fin n × Fin n → Bool) := {ω | ¬ ((∀ j : Fin n,
      ((Finset.univ.filter fun k : Fin n ↦ ω (j, k) = true).card : ℝ) ≤ 2 * (p₀ : ℝ) * n) ∧
    (∀ k : Fin n,
      ((Finset.univ.filter fun j : Fin n ↦ ω (j, k) = true).card : ℝ) ≤ 2 * (p₀ : ℝ) * n))}
  let Bad₄ := ⋃ t ∈ Finset.range T_max, ⋃ m ∈ (Finset.univ : Finset (Fin n)),
    Bad4Row t m ∪ Bad4Col t m
  let Bad₅ := ⋃ t ∈ Finset.Ico 1 T_max, ⋃ m ∈ (Finset.univ : Finset (Fin n)),
    Bad5Row t m ∪ Bad5Col t m
  have hBad₁ : μ.real Bad₁ ≤ (2 * n : ℝ) ^ (-a) := measureReal_clause1_compl_le P p₀ hp₀ ha hc₄
  have hBad₂ : μ.real Bad₂ ≤ (2 * n : ℝ) ^ (-a) :=
    measureReal_clause2_compl_le hn p₀ hp₀ ha hp₀_low hc₅
  have hBad₃ : μ.real Bad₃ ≤ 2 * (n : ℝ) * Real.exp (-((p₀ : ℝ) * n) / 3) :=
    measureReal_rowColDegree_compl_le (n := n) p₀
  have hBad₄ : μ.real Bad₄ ≤ 2 * (T_max : ℝ) * n * (2 * n : ℝ) ^ (-a) := by
    simpa only [Finset.card_range] using
      measureReal_biUnion_two_le μ (Finset.range T_max) Bad4Row Bad4Col
        (fun t _ m ↦ hBad4Row t m) (fun t _ m ↦ hBad4Col t m)
  have hBad₅ : μ.real Bad₅ ≤ 2 * (T_max : ℝ) * n * (2 * n : ℝ) ^ (-a) := by
    refine (measureReal_biUnion_two_le μ (Finset.Ico 1 T_max) Bad5Row Bad5Col
      (fun t ht m ↦ hBad5Row t (Finset.mem_Ico.mp ht).1 m)
      (fun t ht m ↦ hBad5Col t (Finset.mem_Ico.mp ht).1 m)).trans ?_
    rw [Nat.card_Ico]; gcongr; exact Nat.cast_le.mpr (Nat.sub_le T_max 1)
  have hsub : {ω | RMCGoodEvent P (maskOfConfig ω) T (p₀ : ℝ) β γ T_max c₄ c₅ C₁₀}ᶜ ⊆
      Bad₁ ∪ Bad₂ ∪ Bad₃ ∪ Bad₄ ∪ Bad₅ := by
    intro ω hω; by_contra hnot; apply hω
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
    dsimp only [Set.mem_ofPred_eq]; rw [rmcGoodEvent_def]
    refine ⟨not_lt.mp h1, not_lt.mp h2, by simpa [Bad₃, maskOfConfig_apply] using h3,
      fun t ht m ↦ ?_, fun t ht1 ht m ↦ ?_⟩
    · simp only [Bad₄, Bad4Row, Bad4Col, bad4Event, Z4r, V4r, Z4c, U4c, sliceEff, Set.mem_iUnion,
        Finset.mem_range, Finset.mem_univ, exists_true_left, Set.mem_union, Set.mem_ofPred_eq,
        not_exists, not_or] at h4
      exact ⟨not_lt.mp (h4 t ht m).1, not_lt.mp (h4 t ht m).2⟩
    · simp only [Bad₅, Bad5Row, Bad5Col, bad5Event, V5r, U5c, sliceEff, Set.mem_iUnion,
        Finset.mem_Ico, Finset.mem_univ, exists_true_left, Set.mem_union, Set.mem_ofPred_eq,
        not_exists, not_or] at h5
      exact ⟨not_lt.mp (h5 t ⟨ht1, ht⟩ m).1, not_lt.mp (h5 t ⟨ht1, ht⟩ m).2⟩
  have hU : μ.real (Bad₁ ∪ Bad₂ ∪ Bad₃ ∪ Bad₄ ∪ Bad₅) ≤
      μ.real Bad₁ + μ.real Bad₂ + μ.real Bad₃ + μ.real Bad₄ + μ.real Bad₅ := by
    have h1 := measureReal_union_le (μ := μ) (Bad₁ ∪ Bad₂ ∪ Bad₃ ∪ Bad₄) Bad₅
    have h2 := measureReal_union_le (μ := μ) (Bad₁ ∪ Bad₂ ∪ Bad₃) Bad₄
    have h3 := measureReal_union_le (μ := μ) (Bad₁ ∪ Bad₂) Bad₃
    have h4 := measureReal_union_le (μ := μ) Bad₁ Bad₂
    exact h1.trans (add_le_add (h2.trans (add_le_add (h3.trans (add_le_add h4 le_rfl))
      le_rfl)) le_rfl)
  refine (measureReal_mono hsub).trans (hU.trans ?_)
  calc μ.real Bad₁ + μ.real Bad₂ + μ.real Bad₃ + μ.real Bad₄ + μ.real Bad₅
      ≤ (2 * n : ℝ) ^ (-a) + (2 * n : ℝ) ^ (-a) +
          2 * (n : ℝ) * Real.exp (-((p₀ : ℝ) * n) / 3) +
          2 * (T_max : ℝ) * n * (2 * n : ℝ) ^ (-a) +
          2 * (T_max : ℝ) * n * (2 * n : ℝ) ^ (-a) := by gcongr
    _ = (2 + 4 * (T_max : ℝ) * n) * (2 * n : ℝ) ^ (-a) +
          2 * (n : ℝ) * Real.exp (-((p₀ : ℝ) * n) / 3) := by ring

/-- Independent-corruption outlier sparsity bound (`Remark 1`, `main.tex:130`): when each entry
of `Fin n × Fin n` is independently observed-and-corrupted with probability `q = α * p`,
`IsOutlierSparse (maskOfConfig ω) Sstar α p` fails with probability at most
`2 * n * exp (-α * p * n / 3)`. -/
theorem measureReal_isOutlierSparse_compl_le {n : ℕ} (Sstar : Matrix (Fin n) (Fin n) ℝ)
    (q : unitInterval) {α p : ℝ} (hq : (q : ℝ) = α * p) :
    (bernoulliHomMeasure (Fin n × Fin n) q).real
        {ω | IsOutlierSparse (maskOfConfig ω) Sstar α p}ᶜ ≤
      2 * (n : ℝ) * Real.exp (-(α * p * n) / 3) := by
  have hq' : 2 * (q : ℝ) * n = 2 * α * p * n := by rw [hq]; ring
  have hcard_le (P : Fin n → Bool) (Q : Fin n → ℝ) (hPQ : ∀ i, Q i ≠ 0 → P i = true) :
      ((Finset.univ.filter fun i ↦ Q i ≠ 0).card : ℝ) ≤
        ((Finset.univ.filter fun i ↦ P i = true).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hPQ i hi)
  have hsub : {ω : Fin n × Fin n → Bool | IsOutlierSparse (maskOfConfig ω) Sstar α p}ᶜ ⊆
      {ω : Fin n × Fin n → Bool | ¬ ((∀ j : Fin n,
          ((Finset.univ.filter fun k : Fin n ↦ ω (j, k) = true).card : ℝ) ≤ 2 * (q : ℝ) * n) ∧
        (∀ k : Fin n,
          ((Finset.univ.filter fun j : Fin n ↦ ω (j, k) = true).card : ℝ) ≤ 2 * (q : ℝ) * n))} :=
    fun ω hω hdeg ↦ hω (by
      dsimp only [Set.mem_ofPred_eq]; rw [isOutlierSparse_def, isRowColSparse_def, ← hq']
      refine ⟨fun j ↦ (hcard_le _ _ fun k hk ↦ ?_).trans (hdeg.1 j),
        fun k ↦ (hcard_le _ _ fun j hj ↦ ?_).trans (hdeg.2 k)⟩
      · exact Bool.eq_true_of_not_eq_false fun hf ↦ by simp [obsProj_apply, hf] at hk
      · exact Bool.eq_true_of_not_eq_false fun hf ↦ by simp [obsProj_apply, hf] at hj)
  simpa only [hq] using (measureReal_mono hsub).trans (measureReal_rowColDegree_compl_le (n := n) q)

end ConcentrationTheorems

end Papers.arxiv_2407_19446
