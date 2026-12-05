module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Yixiao Huang, M. Emrullah
   Ildiz, Ankit Singh Rawat, Samet Oymak, "Mechanics of Next Token Prediction with
   Self-Attention", arXiv:2403.08081 (v1), https://arxiv.org/abs/2403.08081. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2403_08081.RegularizationPath
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Matrix.Basis
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Counterexamples for Regularization-Path Source Discrepancies

Machine-checked counterexamples on genuine non-degenerate datasets (`n ≥ 1`, `K ≥ 2`, `d ≥ K`)
satisfying the standing assumptions of the regularization-path statements in `arXiv:2403.08081v1`,
proved under standard Lean axioms.

## Main declarations
- `counterexample_acyclic_zero_svm`, `counterexample_vanishing_deriv_acyclic_reg_path`
- `counterexample_vanishing_deriv_reg_path`

## Source correspondence & errata
Supplies the concrete disproofs accompanying `Papers.arxiv_2403_08081.RegularizationPath` for
the acyclic zero-SVM and vanishing-derivative conditions in `arXiv:2403.08081v1`, Sec. 4 &
App. C.1–C.3 (`sec/reg_path.tex`; `supp/reg_path_proof.tex`).
-/

@[expose] public section
namespace Papers.arxiv_2403_08081

open Filter Finset Function Matrix Metric Relation Set Topology WithLp
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### 1. Shared Standard-Basis, Softmax, and Graph Helpers -/

private abbrev SqMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev stdHead (d : ℕ) : Fin d → Fin d → ℝ := fun i ↦ (1 : SqMat d) i
private abbrev sample2 (d : ℕ) (a b y : Fin d) : Sample d := ⟨2, by omega, ![a, b], y⟩
private abbrev sample3 (d : ℕ) (a b m y : Fin d) : Sample d := ⟨3, by omega, ![a, b, m], y⟩
private lemma isAlignedHead_one (d : ℕ) : IsAlignedHead (1 : SqMat d) (stdHead d) :=
  isAlignedHead_iff.mpr fun y k ↦ by simp [stdHead, dotProduct, Matrix.one_apply, eq_comm]
private lemma dotProduct_one_mulVec {d : ℕ} (W : SqMat d) (i k : Fin d) :
    dotProduct ((1 : SqMat d) i) (W.mulVec ((1 : SqMat d) k)) = W i k := by
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
private lemma dotProduct_sub_one_mulVec {d : ℕ} (W : SqMat d) (i j k : Fin d) :
    dotProduct ((1 : SqMat d) i - (1 : SqMat d) j) (W.mulVec ((1 : SqMat d) k)) = W i k - W j k :=
  by rw [sub_dotProduct, dotProduct_one_mulVec, dotProduct_one_mulVec]
private lemma attnLogits_one {d : ℕ} (W : SqMat d) (s : Sample d) (t : Fin s.len) :
    attnLogits (1 : SqMat d) W s t = W (s.tokens t) s.lastToken := by
  rw [attnLogits_def]; exact dotProduct_one_mulVec W (s.tokens t) s.lastToken
private lemma norm_tokenPairMat_one_sq {d : ℕ} {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    ‖tokenPairMat (1 : SqMat d) i j k‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_tokenPairMat_left, dotProduct_sub_one_mulVec]
  simp [tokenPairMat_def, Matrix.vecMulVec_apply, hij, hij.symm]; ring
private lemma norm_tokenPairMat_one {d : ℕ} {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    ‖tokenPairMat (1 : SqMat d) i j k‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_tokenPairMat_one_sq hij k]
private lemma single_eq_vecMulVec {d : ℕ} (i j : Fin d) :
    (Matrix.single i j 1 : SqMat d) = Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
  ext a b; simp only [Matrix.single, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.of_apply]
  grind
private lemma norm_single_one {d : ℕ} (i j : Fin d) : ‖(Matrix.single i j 1 : SqMat d)‖ = 1 := by
  have hsq : ‖(Matrix.single i j 1 : SqMat d)‖ ^ 2 = 1 := by
    rw [single_eq_vecMulVec, ← real_inner_self_eq_norm_sq, inner_vecMulVec_left]
    simp [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
  nlinarith [norm_nonneg (Matrix.single i j 1 : SqMat d)]
private lemma abs_entry_le_norm {d : ℕ} (A : SqMat d) (i j : Fin d) : |A i j| ≤ ‖A‖ := by
  have h : A i j = ⟪(Matrix.single i j 1 : SqMat d), A⟫_ℝ := by
    rw [single_eq_vecMulVec, inner_vecMulVec_left]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  simpa [h, norm_single_one] using abs_real_inner_le_norm (Matrix.single i j 1 : SqMat d) A
private lemma abs_entry_sub_mul_lt {d : ℕ} {W U : SqMat d} {R δ : ℝ} (hR : 0 < R)
    (hdist : ‖R⁻¹ • W - U‖ < δ) (i j : Fin d) : |W i j - R * U i j| < δ * R := by
  have h2 := mul_lt_mul_of_pos_left ((abs_entry_le_norm (R⁻¹ • W - U) i j).trans_lt hdist) hR
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h2
  have heq : |R| * |R⁻¹ * W i j - U i j| = |W i j - R * U i j| := by
    rw [← abs_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [abs_of_pos hR] at heq; linarith
private lemma entry_diff_bounds {d : ℕ} {W U : SqMat d} {R δ : ℝ} (hR : 0 < R)
    (hdist : ‖R⁻¹ • W - U‖ < δ) (i j k : Fin d) :
    R * (U i k - U j k - 2 * δ) < W i k - W j k ∧ W i k - W j k < R * (U i k - U j k + 2 * δ) := by
  have hi := abs_lt.mp (abs_entry_sub_mul_lt hR hdist i k)
  have hj := abs_lt.mp (abs_entry_sub_mul_lt hR hdist j k)
  exact ⟨by linarith, by linarith⟩
private lemma sqrt_lt {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x < b ^ 2) : Real.sqrt x < b := by
  rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt hx h
private lemma inv_sqrt_lt {x b : ℝ} (hx : 0 < x) (hb : 0 < b) (h : b⁻¹ ^ 2 < x) :
    (Real.sqrt x)⁻¹ < b := by
  rw [← inv_inv b, inv_lt_inv₀ (Real.sqrt_pos.mpr hx) (inv_pos.mpr hb),
    ← Real.sqrt_sq (inv_nonneg.mpr hb.le)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h
private lemma lt_inv_sqrt {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x < a⁻¹ ^ 2) :
    a < (Real.sqrt x)⁻¹ := by
  rw [← inv_inv a, inv_lt_inv₀ (inv_pos.mpr ha) (Real.sqrt_pos.mpr hx),
    ← Real.sqrt_sq (inv_nonneg.mpr ha.le)]; exact Real.sqrt_lt_sqrt hx.le h
private lemma exp2_pos (a b : ℝ) : 0 < Real.exp a + Real.exp b :=
  add_pos (Real.exp_pos a) (Real.exp_pos b)
private lemma exp3_pos (a b c : ℝ) : 0 < Real.exp a + Real.exp b + Real.exp c :=
  add_pos (exp2_pos a b) (Real.exp_pos c)
private lemma div_add_self_left_sub_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y / (x + y) = 1 - x / (x + y) := by
  have hne : x + y ≠ 0 := (add_pos hx hy).ne'; field_simp; ring
private lemma exp_div_two_eq {a b : ℝ} :
    Real.exp a / (Real.exp b + Real.exp a) = 1 - (1 + Real.exp (a - b))⁻¹ := by
  rw [← mul_div_mul_right _ _ (Real.exp_pos (-b)).ne', add_mul, ← Real.exp_add,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, show a - b = a + -b by ring]
  have hx : 1 + Real.exp (a + -b) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos _)).ne'
  field_simp; ring
private lemma exp_div_three_last_eq {a b c : ℝ} :
    Real.exp c / (Real.exp a + Real.exp b + Real.exp c) =
      (Real.exp (a - c) + Real.exp (b - c) + 1)⁻¹ := by
  rw [← mul_div_mul_right _ _ (Real.exp_pos (-c)).ne', add_mul, add_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_div]
  simp only [sub_eq_add_neg]
private lemma sampleScore_sample2_second {d : ℕ} {a b : Fin d} (hab : a ≠ b) (W : SqMat d) :
    sampleScore (1 : SqMat d) (stdHead d) W (sample2 d b a a) =
      1 - (1 + Real.exp (W a a - W b a))⁻¹ := by
  rw [(isAlignedHead_one d).sampleScore_eq_sum_filter]
  have hf : (Finset.univ.filter fun t : Fin 2 ↦ (![b, a] : Fin 2 → Fin d) t = a) = {1} := by
    ext t; fin_cases t <;> simp [hab.symm]
  rw [hf, Finset.sum_singleton, attnProb_apply, Fin.sum_univ_two]
  simp only [sample2, Matrix.cons_val_zero, Matrix.cons_val_one, attnLogits_one,
    Sample.lastToken_def, Sample.lastIdx_def]; exact exp_div_two_eq
private lemma sampleScore_sample3_first {d : ℕ} {a b m : Fin d} (hab : a ≠ b) (ham : a ≠ m)
    (W : SqMat d) : sampleScore (1 : SqMat d) (stdHead d) W (sample3 d a b m a) =
      Real.exp (W a m) / (Real.exp (W a m) + Real.exp (W b m) + Real.exp (W m m)) := by
  rw [(isAlignedHead_one d).sampleScore_eq_sum_filter]
  have hf : (Finset.univ.filter fun t : Fin 3 ↦ (![a, b, m] : Fin 3 → Fin d) t = a) = {0} := by
    ext t; fin_cases t <;> simp [hab.symm, ham.symm]
  rw [hf, Finset.sum_singleton, attnProb_apply, Fin.sum_univ_three]
  simp [sample3, attnLogits_one, Sample.lastToken_def, Sample.lastIdx_def]
private lemma sampleScore_sample3_second {d : ℕ} {a b m : Fin d} (hab : a ≠ b) (hbm : b ≠ m)
    (W : SqMat d) : sampleScore (1 : SqMat d) (stdHead d) W (sample3 d a b m b) =
      Real.exp (W b m) / (Real.exp (W a m) + Real.exp (W b m) + Real.exp (W m m)) := by
  rw [(isAlignedHead_one d).sampleScore_eq_sum_filter]
  have hf : (Finset.univ.filter fun t : Fin 3 ↦ (![a, b, m] : Fin 3 → Fin d) t = b) = {1} := by
    ext t; fin_cases t <;> simp [hab, hbm.symm]
  rw [hf, Finset.sum_singleton, attnProb_apply, Fin.sum_univ_three]
  simp [sample3, attnLogits_one, Sample.lastToken_def, Sample.lastIdx_def]
private lemma sameSCC_out_edges {n K : ℕ} {D : Dataset n K} {k i j : Fin K}
    (hscc : SameSCC D k i j) :
    i ≠ j ∧ (∃ z, (tpg D k).Adj i z) ∧ (∃ w, (tpg D k).Adj j w) := by
  obtain ⟨hne, heq⟩ := sameSCC_iff.mp hscc; obtain ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp heq
  obtain ⟨z, hiz, _⟩ := (Relation.ReflTransGen.cases_head_iff.mp h1).resolve_left hne
  obtain ⟨w, hjw, _⟩ := (Relation.ReflTransGen.cases_head_iff.mp h2).resolve_left hne.symm
  exact ⟨hne, ⟨z, hiz⟩, ⟨w, hjw⟩⟩
private lemma sameSCC_of_adj_symm {n K : ℕ} {D : Dataset n K} {k i j : Fin K} (hne : i ≠ j)
    (hij : (tpg D k).Adj i j) (hji : (tpg D k).Adj j i) : SameSCC D k i j :=
  sameSCC_iff.mpr ⟨hne, Digraph.toSCC_eq_iff.mpr ⟨.single hij, .single hji⟩⟩
private lemma cyclicSubspace_eq_span_of_twoCycle {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    {D : Dataset n K} {k₀ a b : Fin K}
    (hscc_iff : ∀ k i j, SameSCC D k i j ↔ k = k₀ ∧ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) :
    cyclicSubspace E D = ℝ ∙ tokenPairMat E a b k₀ := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (tokenPairMat_mem_cyclicSubspace E ((hscc_iff k₀ a b).mpr ⟨rfl, .inl ⟨rfl, rfl⟩⟩)))
  rw [cyclicSubspace_def, Submodule.span_le]; rintro _ ⟨k, i, j, hscc, rfl⟩
  rcases (hscc_iff k i j).mp hscc with ⟨hk, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
  · rw [hk, hi, hj]; exact Submodule.mem_span_singleton_self _
  · rw [hk, hi, hj]
    have hmem : -tokenPairMat E a b k₀ ∈ ℝ ∙ tokenPairMat E a b k₀ :=
      Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    rwa [← tokenPairMat_swap] at hmem
private lemma inv_one_add_exp_le {a : ℝ} : (1 + Real.exp a)⁻¹ ≤ Real.exp (-a) := by
  rw [Real.exp_neg, inv_le_inv₀ (add_pos zero_lt_one (Real.exp_pos a)) (Real.exp_pos a)]
  linarith [Real.exp_pos a]
private lemma inv_one_add_exp_ge_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a) / 2 ≤ (1 + Real.exp a)⁻¹ := by
  rw [Real.exp_neg, div_eq_mul_inv, ← mul_inv,
    inv_le_inv₀ (mul_pos (Real.exp_pos a) two_pos) (add_pos zero_lt_one (Real.exp_pos a))]
  linarith [Real.one_le_exp ha]
private lemma exp_ratio_lt_of_coeff {c₁ c₂ A R : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hA : 0 < A)
    (hR : Real.log (c₁ / c₂) / A < R) : c₁ * Real.exp (-A * R) < c₂ := by
  have h2 : c₁ < Real.exp (A * R) * c₂ := by
    rw [← div_lt_iff₀ hc₂, ← Real.exp_log (div_pos hc₁ hc₂), Real.exp_lt_exp]
    linarith [(div_lt_iff₀ hA).mp hR]
  have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-A * R))
  rwa [mul_right_comm, ← Real.exp_add, show A * R + -A * R = 0 by ring, Real.exp_zero,
    one_mul] at h3
private lemma exp_mul_lt_exp_mul {c₁ c₂ r₁ r₂ R : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr : r₂ < r₁)
    (hR : Real.log (c₁ / c₂) / (r₁ - r₂) < R) :
    c₁ * Real.exp (-(r₁ * R)) < c₂ * Real.exp (-(r₂ * R)) := by
  have hmul := mul_lt_mul_of_pos_right
    (exp_ratio_lt_of_coeff hc₁ hc₂ (sub_pos.mpr hr) hR) (Real.exp_pos (-(r₂ * R)))
  rwa [mul_assoc, ← Real.exp_add, show -(r₁ - r₂) * R + -(r₂ * R) = -(r₁ * R) by ring] at hmul
private lemma not_tendsto_inv_smul_of_competitor {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {c : Fin K → Fin d → ℝ} {ℓ : ℝ → ℝ} {D : Dataset n K} {U : SqMat d} {δ R₀ : ℝ} (hδ : 0 < δ)
    (hR₀ : 0 < R₀) (V : ℝ → SqMat d) (hV : ∀ R ≥ R₀, V R ∈ Metric.closedBall 0 R ∧
      ∀ W : SqMat d, ‖R⁻¹ • W - U‖ < δ → ermRisk E c ℓ D (V R) < ermRisk E c ℓ D W)
    {W_R : ℝ → SqMat d} (hRP : ∀ R > 0, IsRegPathSol E c ℓ D R (W_R R)) :
    ¬ Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_R R) Filter.atTop (nhds U) := by
  intro htend; obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  set R := max R₀ R₁
  have hdist : ‖R⁻¹ • W_R R - U‖ < δ := by simpa [dist_eq_norm] using hR₁ R (le_max_right _ _)
  obtain ⟨hVmem, hVlt⟩ := hV R (le_max_left _ _)
  exact (hVlt (W_R R) hdist).not_ge
    ((isRegPathSol_iff.mp (hRP R (hR₀.trans_le (le_max_left _ _)))).2 (V R) hVmem)
private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t - Real.arctan t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_arctan).continuousOn
      ((differentiable_id.sub Real.differentiable_arctan).differentiableOn) fun t _ ↦ ?_
    have hd : HasDerivAt (fun x ↦ x - Real.arctan x) (1 - (1 + t ^ 2)⁻¹) t :=
      (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan' t)
    rw [hd.deriv, sub_nonneg, inv_le_one₀ (by positivity)]; linarith [sq_nonneg t]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [Real.arctan_zero, sub_zero] at h0; linarith

/-! ### 2. Acyclic Zero-SVM Counterexample -/

private def homoSample2 : Sample 2 := sample2 2 0 0 0
private def homoDataset : Dataset 1 2 := fun _ ↦ homoSample2
private lemma homoSample2_tokens (t : Fin homoSample2.len) : homoSample2.tokens t = 0 := by
  fin_cases t <;> rfl
private lemma isRealizable_homoDataset : IsRealizable homoDataset :=
  isRealizable_iff.mpr fun _ ↦ ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩
private lemma not_adj_homoDataset (k i j : Fin 2) : ¬ (tpg homoDataset k).Adj i j := by
  rw [tpg_adj]; rintro ⟨hne, _, _, hlbl, t, htok⟩
  exact hne (hlbl.symm.trans (htok.symm.trans (homoSample2_tokens t)).symm)
private lemma isAcyclicDataset_homoDataset : IsAcyclicDataset homoDataset := by
  rw [isAcyclicDataset_iff]; intro k v hv
  obtain ⟨w, hadj, _⟩ := Relation.TransGen.head'_iff.mp hv
  exact not_adj_homoDataset k v w hadj
private lemma sampleScore_homoDataset (W : SqMat 2) :
    sampleScore (1 : SqMat 2) (stdHead 2) W (homoDataset 0) = 1 := by
  change sampleScore (1 : SqMat 2) (stdHead 2) W homoSample2 = 1
  rw [(isAlignedHead_one 2).sampleScore_eq_sum_filter]
  have hfilt : (Finset.univ.filter fun t : Fin homoSample2.len ↦
      homoSample2.tokens t = homoSample2.label) = Finset.univ := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, homoSample2_tokens]; decide
  rw [hfilt, sum_attnProb]

/-- Acyclic, realizable dataset (`n = 1, K = 2, d = 2`) with aligned and strict-argmax prediction
head and smooth strictly decreasing loss `ℓ u = -u` where Acyc-SVM is feasible with
`acycSVMSol E D = 0`, `ermRisk` attains `acycOptRisk` at every finite `W`, and a genuine
regularization-path minimizer family fails to converge directionally to
`(‖acycSVMSol E D‖)⁻¹ • acycSVMSol E D`. -/
theorem counterexample_acyclic_zero_svm :
    ∃ (E : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → Fin 2 → ℝ) (D : Dataset 1 2) (ℓ : ℝ → ℝ)
      (W_R : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsAcyclicDataset D ∧ IsRealizable D ∧ IsAlignedHead E c ∧ IsStrictMaxHead E c ∧
      ContDiff ℝ 1 ℓ ∧ StrictAnti ℓ ∧ (∀ u, deriv ℓ u = -1) ∧
      (∃ W, IsAcycSVMFeasible E D W) ∧ acycSVMSol E D = 0 ∧
      (∀ W : Matrix (Fin 2) (Fin 2) ℝ, ermRisk E c ℓ D W = acycOptRisk E c ℓ D) ∧
      (∀ R ≥ 0, IsRegPathSol E c ℓ D R (W_R R)) ∧
      ¬ Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_R R) Filter.atTop
        (nhds ((‖acycSVMSol E D‖)⁻¹ • acycSVMSol E D)) := by
  let E : SqMat 2 := 1
  let c := stdHead 2
  let D := homoDataset
  let ℓ : ℝ → ℝ := fun u ↦ -u
  let M₀ : SqMat 2 := Matrix.single 0 0 1
  let W_R : ℝ → SqMat 2 := fun R ↦ R • M₀
  have hc := isAlignedHead_one 2
  have hno_sp : ∀ k i j : Fin 2, ¬ StrictPriority D k i j :=
    fun k i j hsp ↦ not_adj_homoDataset k i j (strictPriority_iff.mp hsp).1
  have hfeas0 : IsAcycSVMFeasible E D 0 :=
    isAcycSVMFeasible_iff.mpr fun k i j hsp ↦ (hno_sp k i j hsp).elim
  have hacyc_sol : acycSVMSol E D = 0 := by
    rw [acycSVMSol_eq_graphSVMSol E isAcyclicDataset_homoDataset]
    exact (graphSVMSol_eq_zero_iff (hc.exists_isGraphSVMFeasible D)).mpr hno_sp
  have herm_const (W : SqMat 2) : ermRisk E c ℓ D W = -1 := by
    simp [ermRisk_def, E, c, D, sampleScore_homoDataset, ℓ]
  have hM₀_norm : ‖M₀‖ = 1 := norm_single_one 0 0
  have hRP (R : ℝ) (hR : 0 ≤ R) : IsRegPathSol E c ℓ D R (W_R R) := by
    refine isRegPathSol_iff.mpr
      ⟨Metric.mem_closedBall.mpr ?_, fun _ _ ↦ by rw [herm_const, herm_const]⟩
    simp [W_R, norm_smul, Real.norm_of_nonneg hR, hM₀_norm]
  refine ⟨E, c, D, ℓ, W_R, isAcyclicDataset_homoDataset, isRealizable_homoDataset, hc,
    hc.isStrictMaxHead, contDiff_neg, fun _ _ h ↦ neg_lt_neg h, fun u ↦ by simp [ℓ],
    ⟨0, hfeas0⟩, hacyc_sol, fun W ↦ ?_, hRP, ?_⟩
  · rw [herm_const, acycOptRisk_def, Fin.sum_univ_one,
      isAlignedHead_iff.mp hc (D 0).label (D 0).label]; simp [ℓ]
  · rw [hacyc_sol, smul_zero]; intro ht
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp ht) (1 / 2) (by norm_num)
    set R := max 1 R₁
    have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    have hdist := hR₁ R (le_max_right _ _)
    have hinv : R⁻¹ • W_R R = M₀ := by simp [W_R, smul_smul, inv_mul_cancel₀ hR_pos.ne']
    rw [hinv, dist_zero_right, hM₀_norm] at hdist; linarith

/-! ### 3. Shared Smooth Loss with `deriv ℓ 1 = 0` and Acyclic Counterexample -/

private noncomputable def scaledArctanCubicLoss (u : ℝ) : ℝ := -Real.arctan (((u - 1) / 2) ^ 3)
private lemma hasDerivAt_scaledArctanCubicLoss (u : ℝ) :
    HasDerivAt scaledArctanCubicLoss
      (-(3 / 2 * ((u - 1) / 2) ^ 2 / (1 + ((u - 1) / 2) ^ 6))) u := by
  have hpow : HasDerivAt (fun x ↦ ((x - 1) / 2) ^ 3) (3 / 2 * ((u - 1) / 2) ^ 2) u :=
    ((((hasDerivAt_id' u).sub_const 1).div_const 2).pow 3).congr_deriv (by ring)
  have harc := ((Real.hasDerivAt_arctan (((u - 1) / 2) ^ 3)).comp u hpow).neg
  refine harc.congr_deriv ?_
  have h1 : 1 + (((u - 1) / 2) ^ 3) ^ 2 ≠ 0 := by positivity
  have h2 : 1 + ((u - 1) / 2) ^ 6 ≠ 0 := by positivity
  field_simp
private lemma contDiff_scaledArctanCubicLoss : ContDiff ℝ 1 scaledArctanCubicLoss :=
  ((Real.contDiff_arctan).comp (((contDiff_id.sub contDiff_const).div_const 2).pow 3)).neg
private lemma strictAnti_scaledArctanCubicLoss : StrictAnti scaledArctanCubicLoss :=
  fun _ _ huv ↦ neg_lt_neg (Real.arctan_lt_arctan_iff.mpr
    ((Odd.strictMono_pow (by decide : Odd 3)) (by linarith)))
private lemma deriv_scaledArctanCubicLoss_one : deriv scaledArctanCubicLoss 1 = 0 := by
  rw [(hasDerivAt_scaledArctanCubicLoss 1).deriv]; norm_num
private lemma deriv_scaledArctanCubicLoss_neg {u : ℝ} (hu : u ≠ 1) :
    deriv scaledArctanCubicLoss u < 0 := by
  rw [(hasDerivAt_scaledArctanCubicLoss u).deriv, neg_lt_zero]
  exact div_pos (mul_pos (by norm_num)
    (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hu) two_ne_zero))) (by positivity)
private lemma abs_deriv_scaledArctanCubicLoss_le (u : ℝ) : |deriv scaledArctanCubicLoss u| ≤ 3 := by
  set w : ℝ := (u - 1) / 2
  have hsq : w ^ 2 ≤ 1 + w ^ 6 := by
    rcases le_or_gt |w| 1 with h1 | h1
    · have hw2 : w ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      nlinarith [pow_nonneg (sq_nonneg w) 3]
    · have hw2 : 1 ≤ w ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      nlinarith [show w ^ 6 = w ^ 2 * (w ^ 2 * w ^ 2) by ring, sq_nonneg (w ^ 2 - 1)]
  rw [(hasDerivAt_scaledArctanCubicLoss u).deriv, abs_neg, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ 3 / 2 * w ^ 2),
    abs_of_pos (by positivity : 0 < 1 + w ^ 6), div_le_iff₀ (by positivity)]
  linarith [show 0 ≤ 1 + w ^ 6 by positivity]
private lemma scaledArctanCubicLoss_one_sub_le {δ : ℝ} (hδ : 0 ≤ δ) :
    scaledArctanCubicLoss (1 - δ) ≤ δ ^ 3 := by
  dsimp only [scaledArctanCubicLoss]
  rw [show ((1 - δ - 1) / 2) ^ 3 = -((δ / 2) ^ 3) by ring, Real.arctan_neg, neg_neg]
  exact (arctan_le_self_of_nonneg (by positivity)).trans (by nlinarith [pow_nonneg hδ 3])
private lemma scaledArctanCubicLoss_sub_le (a : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    scaledArctanCubicLoss (a - δ) ≤ scaledArctanCubicLoss a + 3 * δ := by
  have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hasDerivAt_scaledArctanCubicLoss x).differentiableAt)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using abs_deriv_scaledArctanCubicLoss_le x)
    convex_univ (Set.mem_univ a) (Set.mem_univ (a - δ))
  have h1 : |scaledArctanCubicLoss (a - δ) - scaledArctanCubicLoss a| ≤ 3 * |(a - δ) - a| := by
    simpa [Real.norm_eq_abs] using hnorm
  rw [show a - δ - a = -δ by ring, abs_neg, abs_of_nonneg hδ0] at h1
  linarith [le_abs_self (scaledArctanCubicLoss (a - δ) - scaledArctanCubicLoss a)]
private lemma scaledArctanCubicLoss_sub_ge {a δ : ℝ} (hδ0 : 0 ≤ δ)
    (hband : ∀ ξ ∈ Set.Ioo (a - δ) a, 1 / 4 ≤ |(ξ - 1) / 2| ∧ |(ξ - 1) / 2| ≤ 1) :
    scaledArctanCubicLoss a + (3 / 64 : ℝ) * δ ≤ scaledArctanCubicLoss (a - δ) := by
  rcases eq_or_lt_of_le hδ0 with rfl | hpos
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope scaledArctanCubicLoss
      (fun x ↦ -(3 / 2 * ((x - 1) / 2) ^ 2 / (1 + ((x - 1) / 2) ^ 6))) (by linarith : a - δ < a)
      (fun x _ ↦ (hasDerivAt_scaledArctanCubicLoss x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hasDerivAt_scaledArctanCubicLoss x)
    obtain ⟨hw_lo, hw_hi⟩ := hband ξ hξ
    set w : ℝ := |(ξ - 1) / 2|
    have hsq_eq : ((ξ - 1) / 2) ^ 2 = w ^ 2 := (sq_abs _).symm
    have h6_eq : ((ξ - 1) / 2) ^ 6 = w ^ 6 := by
      rw [show ((ξ - 1) / 2) ^ 6 = (((ξ - 1) / 2) ^ 2) ^ 3 by ring, hsq_eq]; ring
    have hnum : 3 / 32 ≤ 3 / 2 * ((ξ - 1) / 2) ^ 2 := by rw [hsq_eq]; nlinarith
    have hden : 1 + ((ξ - 1) / 2) ^ 6 ≤ 2 := by
      rw [h6_eq]; have hw2 : w ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg (sq_nonneg w) 2]
    have hderiv_le : -(3 / 2 * ((ξ - 1) / 2) ^ 2 / (1 + ((ξ - 1) / 2) ^ 6)) ≤ -(3 / 64) := by
      rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith
    rw [show a - (a - δ) = δ by ring] at hslope
    have hdiv : (scaledArctanCubicLoss a - scaledArctanCubicLoss (a - δ)) / δ ≤ -(3 / 64) := by
      rwa [← hslope]
    rw [div_le_iff₀ hpos] at hdiv; linarith
private lemma strictConvexOn_scaledArctanCubicLoss :
    StrictConvexOn ℝ (Set.Icc 0 1) scaledArctanCubicLoss := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1)
    contDiff_scaledArctanCubicLoss.continuous.continuousOn ?_
  rw [interior_Icc]; intro u hu v hv huv
  rw [(hasDerivAt_scaledArctanCubicLoss u).deriv, (hasDerivAt_scaledArctanCubicLoss v).deriv,
    neg_lt_neg_iff]
  set z₁ : ℝ := ((v - 1) / 2) ^ 2
  set z₂ : ℝ := ((u - 1) / 2) ^ 2
  have hz₁_pos : 0 < z₁ := sq_pos_of_ne_zero (by linarith [hv.2])
  have hz₂_lt : z₂ < 1 / 4 := by dsimp only [z₂]; nlinarith [hu.1, hu.2]
  have hz₁₂ : z₁ < z₂ := by dsimp only [z₁, z₂]; nlinarith [hu.1, hv.2, huv]
  have hfrac : z₁ / (1 + z₁ ^ 3) < z₂ / (1 + z₂ ^ 3) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hz12_prod : z₁ * z₂ < 1 / 16 := by nlinarith
    have hprod : z₁ * z₂ * (z₁ + z₂) < 1 := by nlinarith
    have hid : z₂ * (1 + z₁ ^ 3) - z₁ * (1 + z₂ ^ 3) =
        (z₂ - z₁) * (1 - z₁ * z₂ * (z₁ + z₂)) := by ring
    nlinarith
  rw [show 3 / 2 * z₁ / (1 + ((v - 1) / 2) ^ 6) = (3 / 2) * (z₁ / (1 + z₁ ^ 3)) by
      dsimp only [z₁]; ring,
    show 3 / 2 * z₂ / (1 + ((u - 1) / 2) ^ 6) = (3 / 2) * (z₂ / (1 + z₂ ^ 3)) by
      dsimp only [z₂]; ring]; linarith
private lemma scaledArctanCubicLoss_midpoint_le {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) :
    2 * scaledArctanCubicLoss ((a + b) / 2) ≤
      scaledArctanCubicLoss a + scaledArctanCubicLoss b := by
  have h := strictConvexOn_scaledArctanCubicLoss.convexOn.2 ha hb
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h; rw [show (a + b) / 2 = 1 / 2 * a + 1 / 2 * b by ring]; linarith
private lemma scaledArctanCubicLoss_pair_gt_of_ne_half {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hne : p ≠ 1 / 2) :
    2 * scaledArctanCubicLoss (1 / 2) <
      scaledArctanCubicLoss p + scaledArctanCubicLoss (1 - p) := by
  have h1p : 1 - p ∈ Set.Icc 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have h := strictConvexOn_scaledArctanCubicLoss.2 hp h1p (fun heq ↦ hne (by linarith))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * p + 1 / 2 * (1 - p) = (1 / 2 : ℝ) by ring] at h; linarith
private lemma scaledArctanCubicLoss_symm_mono {x₀ x : ℝ} (hx₀ : 0 < x₀) (hle : x₀ ≤ x)
    (hx : x ≤ 1 / 2) :
    scaledArctanCubicLoss (1 / 2 + x₀) + scaledArctanCubicLoss (1 / 2 - x₀) ≤
      scaledArctanCubicLoss (1 / 2 + x) + scaledArctanCubicLoss (1 / 2 - x) := by
  have hx_pos : 0 < x := hx₀.trans_le hle
  have ha : 1 / 2 + x ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have hb : 1 / 2 - x ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  set t : ℝ := (x + x₀) / (2 * x)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by dsimp only [t]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hconv := strictConvexOn_scaledArctanCubicLoss.convexOn.2
  have h1 := hconv ha hb ht0 ht1 (by ring)
  have h2 := hconv ha hb ht1 ht0 (by ring)
  simp only [smul_eq_mul] at h1 h2
  rw [show t * (1 / 2 + x) + (1 - t) * (1 / 2 - x) = 1 / 2 + x₀ by
      dsimp only [t]; field_simp [hx_pos.ne']; ring] at h1
  rw [show (1 - t) * (1 / 2 + x) + t * (1 / 2 - x) = 1 / 2 - x₀ by
      dsimp only [t]; field_simp [hx_pos.ne']; ring] at h2; linarith

/-- Acyclic, realizable dataset (`n = 2, K = 3, d = 3`) with `IsStrictMaxHead E c`,
`acycSVMSol E D ≠ 0`, and smooth strictly decreasing bounded-derivative loss satisfying
`deriv ℓ 1 = 0` and `deriv ℓ u < 0` for `u ≠ 1`, refuting directional convergence of every
regularization-path minimizer family to `(‖acycSVMSol E D‖)⁻¹ • acycSVMSol E D`. -/
theorem counterexample_vanishing_deriv_acyclic_reg_path :
    ∃ (E : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → Fin 3 → ℝ) (D : Dataset 2 3) (ℓ : ℝ → ℝ),
      IsAcyclicDataset D ∧ IsRealizable D ∧ IsStrictMaxHead E c ∧ ContDiff ℝ 1 ℓ ∧
      StrictAnti ℓ ∧ deriv ℓ 1 = 0 ∧ (∀ u, u ≠ 1 → deriv ℓ u < 0) ∧
      (∀ u, |deriv ℓ u| ≤ 3) ∧ (∃ W, IsAcycSVMFeasible E D W) ∧ acycSVMSol E D ≠ 0 ∧
      ∀ W_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ R > 0, IsRegPathSol E c ℓ D R (W_R R)) →
        ¬ Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_R R) Filter.atTop
          (nhds ((‖acycSVMSol E D‖)⁻¹ • acycSVMSol E D)) := by
  let E : SqMat 3 := 1
  let c : Fin 3 → Fin 3 → ℝ := fun y ↦
    if y = 0 then (1 : SqMat 3) 0 else if y = 1 then (2 : ℝ) • (1 : SqMat 3) 1 else (1 : SqMat 3) 2
  let D : Dataset 2 3 := ![sample2 3 1 0 0, sample2 3 2 1 1]
  let ℓ : ℝ → ℝ := scaledArctanCubicLoss
  have hD : IsRealizable D := isRealizable_iff.mpr fun i ↦ by
    fin_cases i <;> exact ⟨⟨1, by decide⟩, rfl⟩
  have hc : IsStrictMaxHead E c := isStrictMaxHead_iff.mpr fun y k hky ↦ by
    fin_cases y <;> fin_cases k <;> simp [c, E, dotProduct, Matrix.one_apply] at hky ⊢
  have hadj_iff (k i j : Fin 3) :
      (tpg D k).Adj i j ↔ (k = 0 ∧ i = 0 ∧ j = 1) ∨ (k = 1 ∧ i = 1 ∧ j = 2) := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [tpg_adj, D, sample2, Sample.lastToken_def, Sample.lastIdx_def, Fin.exists_fin_succ]
  have hacyc : IsAcyclicDataset D := isAcyclicDataset_iff.mpr fun k v hv ↦ by
    obtain ⟨w, hvw, hwv⟩ := Relation.TransGen.head'_iff.mp hv; rw [hadj_iff] at hvw
    rcases Relation.ReflTransGen.cases_head_iff.mp hwv with rfl | ⟨u, hwu, _⟩
    · rcases hvw with ⟨rfl, rfl, h10⟩ | ⟨rfl, rfl, h21⟩ <;>
        exact absurd (by assumption) (by decide)
    · rw [hadj_iff] at hwu; rcases hvw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp at hwu
  have hsp_iff (k i j : Fin 3) :
      StrictPriority D k i j ↔ (k = 0 ∧ i = 0 ∧ j = 1) ∨ (k = 1 ∧ i = 1 ∧ j = 2) := by
    rw [strictPriority_iff_adj_of_isAcyclicDataset hacyc k i j, hadj_iff]
  let M01 : SqMat 3 := tokenPairMat E 0 1 0
  let M12 : SqMat 3 := tokenPairMat E 1 2 1
  let Wmm : SqMat 3 := (2 : ℝ)⁻¹ • (M01 + M12)
  have hM_orth : ⟪M01, M12⟫_ℝ = 0 := by
    rw [inner_tokenPairMat_left, dotProduct_sub_one_mulVec]
    simp [M12, E, tokenPairMat_def, Matrix.vecMulVec_apply]
  have hWmm_inner (W : SqMat 3) : ⟪Wmm, W⟫_ℝ = (2 : ℝ)⁻¹ * ((W 0 0 - W 1 0) + (W 1 1 - W 2 1)) := by
    simp only [Wmm, M01, M12, E, inner_add_left, inner_smul_left, inner_tokenPairMat_left,
      dotProduct_sub_one_mulVec, RCLike.conj_to_real]
  have hWmm_diffs : Wmm 0 0 - Wmm 1 0 = 1 ∧ Wmm 1 1 - Wmm 2 1 = 1 := by
    simp only [Wmm, M01, M12, E, tokenPairMat_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.one_apply, smul_eq_mul]; norm_num
  have hWmm_norm_sq : ‖Wmm‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hWmm_inner, hWmm_diffs.1, hWmm_diffs.2]; norm_num
  have hWmm_norm : ‖Wmm‖ = 1 := by nlinarith [norm_nonneg Wmm, hWmm_norm_sq]
  have hWmm_feas : IsAcycSVMFeasible E D Wmm := isAcycSVMFeasible_iff.mpr fun k i j hsp ↦ by
    rw [dotProduct_sub_one_mulVec]
    rcases (hsp_iff k i j).mp hsp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      linarith [hWmm_diffs.1, hWmm_diffs.2]
  have hWmm_eq : acycSVMSol E D = Wmm := by
    rw [acycSVMSol_eq_graphSVMSol E hacyc]; symm
    refine eq_graphSVMSol_of_isGraphSVMSol
      (isGraphSVMSol_iff_forall_norm_sq_le_inner.mpr ⟨?_, ?_⟩)
    · exact isGraphSVMFeasible_iff.mpr
        ⟨fun k i j hscc ↦ (isAcyclicDataset_iff_forall_not_sameSCC.mp hacyc k i j hscc).elim,
         isAcycSVMFeasible_iff.mp hWmm_feas⟩
    · intro W' hW'; rw [hWmm_norm_sq, hWmm_inner]
      have hm0 := (isGraphSVMFeasible_iff.mp hW').2 0 0 1 ((hsp_iff 0 0 1).mpr (by simp))
      have hm1 := (isGraphSVMFeasible_iff.mp hW').2 1 1 2 ((hsp_iff 1 1 2).mpr (by simp))
      rw [dotProduct_sub_one_mulVec] at hm0 hm1; linarith
  have hWmm_ne : acycSVMSol E D ≠ 0 := by
    intro h0; rw [← hWmm_eq, h0, norm_zero] at hWmm_norm; norm_num at hWmm_norm
  let V_dir : SqMat 3 := (Real.sqrt 20)⁻¹ • (M01 + (3 : ℝ) • M12)
  have hV_norm : ‖V_dir‖ = 1 := by
    have hsq : ‖V_dir‖ ^ 2 = 1 := by
      dsimp only [V_dir]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real, inner_smul_right,
        hM_orth, mul_zero, mul_zero, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        norm_tokenPairMat_one_sq (d := 3) (by decide : (0 : Fin 3) ≠ 1) 0,
        norm_tokenPairMat_one_sq (d := 3) (by decide : (1 : Fin 3) ≠ 2) 1,
        inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [norm_nonneg V_dir, hsq]
  have hV_diffs : V_dir 0 0 - V_dir 1 0 = 2 * (Real.sqrt 20)⁻¹ ∧
      V_dir 1 1 - V_dir 2 1 = 6 * (Real.sqrt 20)⁻¹ := by
    simp only [V_dir, M01, M12, E, tokenPairMat_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.one_apply, smul_eq_mul]
    norm_num; constructor <;> ring
  have hsqrt20_gt : 1 / 5 < (Real.sqrt 20)⁻¹ :=
    lt_inv_sqrt (by norm_num) (by norm_num) (by norm_num)
  have hscore0 (W : SqMat 3) : sampleScore E c W (D 0) = 1 - (1 + Real.exp (W 0 0 - W 1 0))⁻¹ := by
    change sampleScore E c W (sample2 3 1 0 0) = _; rw [sampleScore_eq_sum, Fin.sum_univ_two]
    simp only [sample2, c, E, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
      Matrix.one_apply, attnProb_apply, Fin.sum_univ_two, attnLogits_one, Sample.lastToken_def,
      Sample.lastIdx_def]; simpa using exp_div_two_eq (a := W 0 0) (b := W 1 0)
  have hscore1 (W : SqMat 3) :
      sampleScore E c W (D 1) = 2 - 2 * (1 + Real.exp (W 1 1 - W 2 1))⁻¹ := by
    let s₁ : Sample 3 := sample2 3 2 1 1
    change sampleScore E c W s₁ = _; rw [sampleScore_eq_sum, Fin.sum_univ_two]
    have hc0 : dotProduct (c s₁.label) (E (s₁.tokens 0)) = 0 := by
      simp [s₁, c, E, dotProduct, Matrix.one_apply]
    have hc1 : dotProduct (c s₁.label) (E (s₁.tokens 1)) = 2 := by
      simp [s₁, c, E, dotProduct, Matrix.one_apply]
    have hp : attnProb E W s₁ 1 = 1 - (1 + Real.exp (W 1 1 - W 2 1))⁻¹ := by
      rw [attnProb_apply, Fin.sum_univ_two, attnLogits_one, attnLogits_one]; exact exp_div_two_eq
    rw [hc0, hc1, hp]; ring
  let R_thr : ℝ := Real.log (7 / (3 / 64)) / (6 / 5 - 51 / 50)
  let R₀ : ℝ := max 10 R_thr + 1
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  refine ⟨E, c, D, ℓ, hacyc, hD, hc, contDiff_scaledArctanCubicLoss,
    strictAnti_scaledArctanCubicLoss, deriv_scaledArctanCubicLoss_one,
    fun _ hu ↦ deriv_scaledArctanCubicLoss_neg hu, abs_deriv_scaledArctanCubicLoss_le,
    ⟨Wmm, hWmm_feas⟩, hWmm_ne, fun W_R hRP ↦ ?_⟩
  set U : SqMat 3 := (‖acycSVMSol E D‖)⁻¹ • acycSVMSol E D
  have hU_diff1 : U 1 1 - U 2 1 = 1 := by
    have hU_eq : U = Wmm := by simp [U, hWmm_eq, hWmm_norm]
    rw [hU_eq]; exact hWmm_diffs.2
  refine not_tendsto_inv_smul_of_competitor (δ := 1 / 100) (R₀ := R₀) (by norm_num) hR₀_pos
    (fun R ↦ R • V_dir) (fun R hR ↦ ⟨?_, fun W hdist ↦ ?_⟩) hRP
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (hR₀_pos.trans_le hR).le, hV_norm, mul_one]
  · have hR_pos : 0 < R := hR₀_pos.trans_le hR
    have hV_gap0 : 2 / 5 * R ≤ (R • V_dir) 0 0 - (R • V_dir) 1 0 := by
      simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, hV_diffs.1]; nlinarith
    have hV_gap1 : 6 / 5 * R ≤ (R • V_dir) 1 1 - (R • V_dir) 2 1 := by
      simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, hV_diffs.2]; nlinarith
    obtain ⟨hW1_lo, hW1_hi⟩ := entry_diff_bounds hR_pos hdist 1 2 1
    rw [hU_diff1] at hW1_lo hW1_hi
    have h10 : 10 ≤ R := by dsimp only [R₀] at hR; linarith [le_max_left (10 : ℝ) R_thr]
    have hW1_ge4 : 4 ≤ W 1 1 - W 2 1 := by linarith
    have hV0_le : ℓ (sampleScore E c (R • V_dir) (D 0)) ≤ Real.exp (-(6 / 5 * R)) := by
      rw [hscore0]
      have hδ0 : 0 ≤ (1 + Real.exp ((R • V_dir) 0 0 - (R • V_dir) 1 0))⁻¹ := by positivity
      have hle : (1 + Real.exp ((R • V_dir) 0 0 - (R • V_dir) 1 0))⁻¹ ≤
          Real.exp (-(2 / 5 * R)) := inv_one_add_exp_le.trans (Real.exp_le_exp.mpr (by linarith))
      refine (scaledArctanCubicLoss_one_sub_le hδ0).trans
        ((pow_le_pow_left₀ hδ0 hle 3).trans_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hV1_le : ℓ (sampleScore E c (R • V_dir) (D 1)) ≤ ℓ 2 + 6 * Real.exp (-(6 / 5 * R)) := by
      rw [hscore1]
      have hle : (1 + Real.exp ((R • V_dir) 1 1 - (R • V_dir) 2 1))⁻¹ ≤
          Real.exp (-(6 / 5 * R)) := inv_one_add_exp_le.trans (Real.exp_le_exp.mpr (by linarith))
      linarith [scaledArctanCubicLoss_sub_le 2
        (by positivity : 0 ≤ 2 * (1 + Real.exp ((R • V_dir) 1 1 - (R • V_dir) 2 1))⁻¹)]
    have hW0_nonneg : 0 ≤ ℓ (sampleScore E c W (D 0)) := by
      rw [hscore0]
      have hs_le : 1 - (1 + Real.exp (W 0 0 - W 1 0))⁻¹ ≤ 1 := by
        linarith [show 0 ≤ (1 + Real.exp (W 0 0 - W 1 0))⁻¹ by positivity]
      simpa [ℓ, scaledArctanCubicLoss] using strictAnti_scaledArctanCubicLoss.antitone hs_le
    have hW1_ge : ℓ 2 + (3 / 64) * Real.exp (-(51 / 50 * R)) ≤ ℓ (sampleScore E c W (D 1)) := by
      rw [hscore1]; set δW := 2 * (1 + Real.exp (W 1 1 - W 2 1))⁻¹
      have hδW_le : δW ≤ 1 / 2 := by
        dsimp only [δW]; rw [mul_inv_le_iff₀ (add_pos zero_lt_one (Real.exp_pos _))]
        linarith [Real.add_one_le_exp (W 1 1 - W 2 1)]
      have hge := scaledArctanCubicLoss_sub_ge (a := 2) (δ := δW) (by positivity)
        fun ξ hξ ↦ ⟨by rw [abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.1],
          by rw [abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.2]⟩
      have hexp_ge : Real.exp (-(51 / 50 * R)) ≤ δW := by
        dsimp only [δW]
        linarith [inv_one_add_exp_ge_of_nonneg (by linarith : 0 ≤ W 1 1 - W 2 1),
          Real.exp_le_exp.mpr (by linarith : -(51 / 50 * R) ≤ -(W 1 1 - W 2 1))]
      linarith
    have hR_log : R_thr < R := by dsimp only [R₀] at hR; linarith [le_max_right (10 : ℝ) R_thr]
    have hexp_gap := exp_mul_lt_exp_mul (c₁ := 7) (c₂ := 3 / 64) (r₁ := 6 / 5) (r₂ := 51 / 50)
      (by norm_num) (by norm_num) (by norm_num) hR_log
    simp only [ermRisk_def, Fin.sum_univ_two]; linarith

/-! ### 4. Mixed Cyclic/Strict-Priority Vanishing-Derivative Counterexample -/

private def cex4Dataset : Dataset 3 4 := ![sample2 4 1 0 0, sample3 4 1 2 3 1, sample3 4 1 2 3 2]
private lemma isRealizable_cex4Dataset : IsRealizable cex4Dataset :=
  isRealizable_iff.mpr fun i ↦ by
    fin_cases i <;> [exact ⟨⟨1, by decide⟩, rfl⟩; exact ⟨⟨0, by decide⟩, rfl⟩;
      exact ⟨⟨1, by decide⟩, rfl⟩]
private lemma cex4_adj_iff (k i j : Fin 4) :
    (tpg cex4Dataset k).Adj i j ↔
      (k = 0 ∧ i = 0 ∧ j = 1) ∨
      (k = 3 ∧ ((i = 1 ∧ (j = 2 ∨ j = 3)) ∨ (i = 2 ∧ (j = 1 ∨ j = 3)))) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [tpg_adj, cex4Dataset, sample2, sample3, Sample.lastToken_def, Sample.lastIdx_def,
      Fin.exists_fin_succ]
private lemma cex4_sameSCC_iff (k i j : Fin 4) :
    SameSCC cex4Dataset k i j ↔ k = 3 ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := by
  refine ⟨fun hscc ↦ ?_, ?_⟩
  · obtain ⟨hne, ⟨z, hiz⟩, ⟨w, hjw⟩⟩ := sameSCC_out_edges hscc
    rw [cex4_adj_iff] at hiz hjw
    rcases hiz with ⟨rfl, rfl, _⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      rcases hjw with ⟨hk, rfl, _⟩ | ⟨hk, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp_all
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact sameSCC_of_adj_symm (by decide)
        ((cex4_adj_iff 3 1 2).mpr (by simp)) ((cex4_adj_iff 3 2 1).mpr (by simp))
    · exact sameSCC_of_adj_symm (by decide)
        ((cex4_adj_iff 3 2 1).mpr (by simp)) ((cex4_adj_iff 3 1 2).mpr (by simp))
private lemma cex4_strictPriority_iff (k i j : Fin 4) :
    StrictPriority cex4Dataset k i j ↔
      (k = 0 ∧ i = 0 ∧ j = 1) ∨ (k = 3 ∧ (i = 1 ∨ i = 2) ∧ j = 3) := by
  rw [strictPriority_iff]; refine ⟨fun ⟨hadj, hback⟩ ↦ ?_, ?_⟩
  · rw [cex4_adj_iff] at hadj
    rcases hadj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩
    · simp
    · exact (hback (.single ((cex4_adj_iff 3 2 1).mpr (by simp)))).elim
    · simp
    · exact (hback (.single ((cex4_adj_iff 3 1 2).mpr (by simp)))).elim
    · simp
  · have hno_out (k₀ v u : Fin 4) (hv : (k₀ = 0 ∧ v = 1) ∨ (k₀ = 3 ∧ v = 3))
        (hpath : Relation.ReflTransGen (tpg cex4Dataset k₀).Adj v u) : v = u := by
      rcases Relation.ReflTransGen.cases_head_iff.mp hpath with rfl | ⟨z, hvz, _⟩
      · rfl
      · rw [cex4_adj_iff] at hvz; rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hvz
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩)
    · exact ⟨(cex4_adj_iff 0 0 1).mpr (by simp),
        fun hp ↦ absurd (hno_out 0 1 0 (by simp) hp) (by decide)⟩
    · exact ⟨(cex4_adj_iff 3 1 3).mpr (by simp),
        fun hp ↦ absurd (hno_out 3 3 1 (by simp) hp) (by decide)⟩
    · exact ⟨(cex4_adj_iff 3 2 3).mpr (by simp),
        fun hp ↦ absurd (hno_out 3 3 2 (by simp) hp) (by decide)⟩
private lemma cyclicSubspace_cex4Dataset :
    cyclicSubspace (1 : Matrix (Fin 4) (Fin 4) ℝ) cex4Dataset =
      ℝ ∙ tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 2 3 :=
  cyclicSubspace_eq_span_of_twoCycle 1 cex4_sameSCC_iff
private noncomputable def cex4Wmm : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 : ℝ)⁻¹ • tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 1 0 +
    (3 : ℝ)⁻¹ • (tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 3 3 +
      tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 2 3 3)
private lemma inner_cex4Wmm_left (W : Matrix (Fin 4) (Fin 4) ℝ) :
    ⟪cex4Wmm, W⟫_ℝ =
      (2 : ℝ)⁻¹ * (W 0 0 - W 1 0) + (3 : ℝ)⁻¹ * (W 1 3 - W 3 3 + (W 2 3 - W 3 3)) := by
  simp only [cex4Wmm, inner_add_left, inner_smul_left, inner_tokenPairMat_left,
    dotProduct_sub_one_mulVec, RCLike.conj_to_real]
private lemma cex4Wmm_apply_diff :
    cex4Wmm 0 0 - cex4Wmm 1 0 = 1 ∧ cex4Wmm 1 3 = 3⁻¹ ∧ cex4Wmm 2 3 = 3⁻¹ ∧
      cex4Wmm 3 3 = -(2 / 3) := by
  simp only [cex4Wmm, tokenPairMat_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.one_apply, smul_eq_mul]; norm_num
private lemma norm_cex4Wmm_sq : ‖cex4Wmm‖ ^ 2 = 7 / 6 := by
  rw [← real_inner_self_eq_norm_sq, inner_cex4Wmm_left]
  obtain ⟨h0, h1, h2, h3⟩ := cex4Wmm_apply_diff; rw [h0, h1, h2, h3]; norm_num
private lemma graphSVMSol_cex4Dataset :
    graphSVMSol (1 : Matrix (Fin 4) (Fin 4) ℝ) cex4Dataset = cex4Wmm := by
  symm; refine eq_graphSVMSol_of_isGraphSVMSol
    (isGraphSVMSol_iff_forall_norm_sq_le_inner.mpr ⟨?_, ?_⟩)
  · obtain ⟨h0, h1, h2, h3⟩ := cex4Wmm_apply_diff
    refine isGraphSVMFeasible_iff.mpr ⟨fun k i j hscc ↦ ?_, fun k i j hsp ↦ ?_⟩
    · rw [dotProduct_sub_one_mulVec]
      rcases (cex4_sameSCC_iff k i j).mp hscc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> linarith
    · rw [dotProduct_sub_one_mulVec]
      rcases (cex4_strictPriority_iff k i j).mp hsp with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩ <;> linarith
  · intro W' hW'; rw [norm_cex4Wmm_sq, inner_cex4Wmm_left]
    have hfeas := (isGraphSVMFeasible_iff.mp hW').2
    have hm0 := hfeas 0 0 1 ((cex4_strictPriority_iff 0 0 1).mpr (by simp))
    have hm1 := hfeas 3 1 3 ((cex4_strictPriority_iff 3 1 3).mpr (by simp))
    have hm2 := hfeas 3 2 3 ((cex4_strictPriority_iff 3 2 3).mpr (by simp))
    rw [dotProduct_sub_one_mulVec] at hm0 hm1 hm2; linarith
private lemma cyclicErmRisk_cex4Dataset (ℓ : ℝ → ℝ) (W : SqMat 4) :
    cyclicErmRisk (1 : SqMat 4) (stdHead 4) ℓ cex4Dataset W =
      (3 : ℝ)⁻¹ * (ℓ (Real.exp (W 1 3) / (Real.exp (W 1 3) + Real.exp (W 2 3))) +
        ℓ (1 - Real.exp (W 1 3) / (Real.exp (W 1 3) + Real.exp (W 2 3)))) := by
  have hc := isAlignedHead_one 4
  have hlp1 : labelPosSet (cex4Dataset 1) = {⟨0, by decide⟩} := by ext t; fin_cases t <;> decide
  have hlp2 : labelPosSet (cex4Dataset 2) = {⟨1, by decide⟩} := by ext t; fin_cases t <;> decide
  have hscc1 : sccPosSet cex4Dataset 1 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    have hl : (cex4Dataset 1).lastToken = 3 := rfl; have hy : (cex4Dataset 1).label = 1 := rfl
    ext t; rw [mem_sccPosSet_iff, hl, hy, cex4_sameSCC_iff]; fin_cases t <;> decide
  have hscc2 : sccPosSet cex4Dataset 2 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    have hl : (cex4Dataset 2).lastToken = 3 := rfl; have hy : (cex4Dataset 2).label = 2 := rfl
    ext t; rw [mem_sccPosSet_iff, hl, hy, cex4_sameSCC_iff]; fin_cases t <;> decide
  have hcyc : cyclicSampleSet cex4Dataset = {1, 2} := by
    ext idx; fin_cases idx
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      obtain ⟨t, ht⟩ := mem_cyclicSampleSet.mp h
      exact absurd ((cex4_sameSCC_iff _ _ _).mp (mem_sccPosSet_sdiff_labelPosSet.mp ht)).1
        (by decide)
    · refine iff_of_true (mem_cyclicSampleSet.mpr ⟨⟨1, by decide⟩, ?_⟩) (by decide)
      change ⟨1, by decide⟩ ∈ sccPosSet cex4Dataset 1 \ labelPosSet (cex4Dataset 1)
      rw [hscc1, hlp1]; decide
    · refine iff_of_true (mem_cyclicSampleSet.mpr ⟨⟨0, by decide⟩, ?_⟩) (by decide)
      change ⟨0, by decide⟩ ∈ sccPosSet cex4Dataset 2 \ labelPosSet (cex4Dataset 2)
      rw [hscc2, hlp2]; decide
  have hcs1 : cyclicSampleScore (1 : SqMat 4) (stdHead 4) cex4Dataset W 1 =
      Real.exp (W 1 3) / (Real.exp (W 1 3) + Real.exp (W 2 3)) := by
    rw [hc.cyclicSampleScore_eq_div_sum_exp, hlp1, hscc1, Finset.sum_singleton,
      Finset.sum_pair (by decide), attnLogits_one, attnLogits_one]; rfl
  have hcs2 : cyclicSampleScore (1 : SqMat 4) (stdHead 4) cex4Dataset W 2 =
      1 - Real.exp (W 1 3) / (Real.exp (W 1 3) + Real.exp (W 2 3)) := by
    rw [hc.cyclicSampleScore_eq_div_sum_exp, hlp2, hscc2, Finset.sum_singleton,
      Finset.sum_pair (by decide), attnLogits_one, attnLogits_one]
    exact div_add_self_left_sub_one (Real.exp_pos _) (Real.exp_pos _)
  rw [cyclicErmRisk_def, hcyc, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hcs1, hcs2]; norm_num
private lemma cyclicSolSet_and_coercivity_cex4Dataset :
    cyclicSolSet (1 : Matrix (Fin 4) (Fin 4) ℝ) (stdHead 4) scaledArctanCubicLoss cex4Dataset =
      {0} ∧
    (∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace (1 : Matrix (Fin 4) (Fin 4) ℝ) cex4Dataset,
      M < ‖W‖ →
      sInf (cyclicErmRisk (1 : Matrix (Fin 4) (Fin 4) ℝ) (stdHead 4) scaledArctanCubicLoss
        cex4Dataset '' (cyclicSubspace (1 : Matrix (Fin 4) (Fin 4) ℝ) cex4Dataset : Set _)) + δ ≤
        cyclicErmRisk (1 : Matrix (Fin 4) (Fin 4) ℝ) (stdHead 4) scaledArctanCubicLoss
          cex4Dataset W) := by
  let E : Matrix (Fin 4) (Fin 4) ℝ := 1
  let c := stdHead 4
  let D := cex4Dataset
  let ℓ := scaledArctanCubicLoss
  let Mcyc : Matrix (Fin 4) (Fin 4) ℝ := tokenPairMat E 1 2 3
  have hMcyc_entries (α : ℝ) : (α • Mcyc) 1 3 = α ∧ (α • Mcyc) 2 3 = -α := by
    simp [Mcyc, E, tokenPairMat_def, Matrix.vecMulVec_apply]
  have hcyc0 : cyclicErmRisk E c ℓ D 0 = 2 / 3 * ℓ (1 / 2) := by
    rw [cyclicErmRisk_cex4Dataset]; norm_num; ring
  have hcyc_ge (W : Matrix (Fin 4) (Fin 4) ℝ) :
      cyclicErmRisk E c ℓ D 0 ≤ cyclicErmRisk E c ℓ D W := by
    rw [hcyc0, cyclicErmRisk_cex4Dataset]
    set p : ℝ := Real.exp (W 1 3) / (Real.exp (W 1 3) + Real.exp (W 2 3))
    have hp : p ∈ Set.Icc 0 1 := ⟨(div_pos (Real.exp_pos _) (exp2_pos _ _)).le,
      (div_le_one (exp2_pos _ _)).mpr (by linarith [Real.exp_pos (W 2 3)])⟩
    have hmid := scaledArctanCubicLoss_midpoint_le (a := p) (b := 1 - p) hp
      ⟨by linarith [hp.2], by linarith [hp.1]⟩
    rw [show (p + (1 - p)) / 2 = (1 / 2 : ℝ) by ring] at hmid; linarith
  have hcyc_span (α : ℝ) : cyclicErmRisk E c ℓ D (α • Mcyc) =
      (3 : ℝ)⁻¹ * (ℓ (1 - (1 + Real.exp (2 * |α|))⁻¹) + ℓ ((1 + Real.exp (2 * |α|))⁻¹)) := by
    rw [cyclicErmRisk_cex4Dataset, (hMcyc_entries α).1, (hMcyc_entries α).2]
    rcases le_or_gt 0 α with hα0 | hα0
    · rw [abs_of_nonneg hα0]
      have hp : Real.exp α / (Real.exp α + Real.exp (-α)) = 1 - (1 + Real.exp (2 * α))⁻¹ := by
        rw [add_comm (Real.exp α), exp_div_two_eq, show α - -α = 2 * α by ring]
      rw [hp, show 1 - (1 - (1 + Real.exp (2 * α))⁻¹) = (1 + Real.exp (2 * α))⁻¹ by ring]
    · rw [abs_of_neg hα0]
      have hp : Real.exp α / (Real.exp α + Real.exp (-α)) = (1 + Real.exp (2 * -α))⁻¹ := by
        have h1 := exp_div_two_eq (a := -α) (b := α)
        have h2 := div_add_self_left_sub_one (Real.exp_pos α) (Real.exp_pos (-α))
        rw [show -α - α = 2 * -α by ring] at h1; linarith
      rw [hp]; ring
  refine ⟨?_, ?_⟩
  · ext W; simp only [mem_cyclicSolSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨hWmem, hWmin⟩ ↦ ?_, fun h0 ↦ ?_⟩
    · rw [cyclicSubspace_cex4Dataset, Submodule.mem_span_singleton] at hWmem
      obtain ⟨α, rfl⟩ := hWmem; by_contra hne0
      have hα_pos : 0 < |α| := abs_pos.mpr fun hα0 ↦ hne0 (by simp [hα0])
      have hle := hWmin 0 (Submodule.zero_mem _)
      change cyclicErmRisk E c ℓ D (α • Mcyc) ≤ cyclicErmRisk E c ℓ D 0 at hle
      rw [hcyc0, hcyc_span α] at hle
      set q : ℝ := (1 + Real.exp (2 * |α|))⁻¹
      have hq_nonneg : 0 ≤ q := by dsimp only [q]; positivity
      have hq_lt : q < 1 / 2 := by
        dsimp only [q]; rw [inv_lt_iff_one_lt_mul₀ (add_pos zero_lt_one (Real.exp_pos _))]
        linarith [Real.exp_lt_exp.mpr (by linarith : (0 : ℝ) < 2 * |α|), Real.exp_zero]
      have hgt := scaledArctanCubicLoss_pair_gt_of_ne_half (p := 1 - q)
        ⟨by linarith, by linarith⟩ (by linarith)
      rw [show 1 - (1 - q) = q by ring] at hgt; linarith
    · rw [h0]; exact ⟨Submodule.zero_mem _, fun W' _ ↦ hcyc_ge W'⟩
  · set δc : ℝ := (3 : ℝ)⁻¹ * (ℓ (3 / 4) + ℓ (1 / 4) - 2 * ℓ (1 / 2))
    have hδc_pos : 0 < δc := by
      have hgt := scaledArctanCubicLoss_pair_gt_of_ne_half (p := 3 / 4)
        ⟨by norm_num, by norm_num⟩ (by norm_num)
      rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at hgt; dsimp only [δc]; linarith
    have hsInf_le : sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) ≤
        cyclicErmRisk E c ℓ D 0 := csInf_le ⟨cyclicErmRisk E c ℓ D 0,
      by rintro _ ⟨W', _, rfl⟩; exact hcyc_ge W'⟩ ⟨0, Submodule.zero_mem _, rfl⟩
    refine ⟨2, by norm_num, δc, hδc_pos, fun W hW hnorm ↦ ?_⟩
    rw [cyclicSubspace_cex4Dataset, Submodule.mem_span_singleton] at hW; obtain ⟨α, rfl⟩ := hW
    have habs_gt1 : 1 < |α| := by
      rw [norm_smul, Real.norm_eq_abs,
        norm_tokenPairMat_one (d := 4) (by decide : (1 : Fin 4) ≠ 2) 3] at hnorm
      have hsq2 : Real.sqrt 2 < 2 := sqrt_lt (by norm_num) (by norm_num) (by norm_num)
      nlinarith [abs_nonneg α, Real.sqrt_pos.mpr (zero_lt_two : (0 : ℝ) < 2)]
    set q : ℝ := (1 + Real.exp (2 * |α|))⁻¹
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    have hq_le : q ≤ 1 / 4 := by
      dsimp only [q]; rw [inv_le_iff_one_le_mul₀ (add_pos zero_lt_one (Real.exp_pos _))]
      linarith [Real.add_one_le_exp (2 * |α|)]
    have hmono := scaledArctanCubicLoss_symm_mono (x₀ := 1 / 4) (x := 1 / 2 - q)
      (by norm_num) (by linarith) (by linarith)
    rw [show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num,
      show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
      show 1 / 2 + (1 / 2 - q) = 1 - q by ring,
      show 1 / 2 - (1 / 2 - q) = q by ring] at hmono
    change sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δc ≤
      cyclicErmRisk E c ℓ D (α • Mcyc)
    rw [hcyc_span α]
    change _ + _ ≤ (3 : ℝ)⁻¹ * (ℓ (1 - q) + ℓ q)
    dsimp only [δc]; linarith [hsInf_le, hcyc0]
private noncomputable def cex4CompetitorDir : Matrix (Fin 4) (Fin 4) ℝ :=
  (7 / 25 * (Real.sqrt 2)⁻¹) • tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 1 0 +
    (24 / 25 * (Real.sqrt 6)⁻¹) •
      (tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 3 3 +
        tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 2 3 3)
private lemma cex4CompetitorDir_orth_and_norm :
    cex4CompetitorDir ∈ (cyclicSubspace (1 : Matrix (Fin 4) (Fin 4) ℝ) cex4Dataset)ᗮ ∧
      ‖cex4CompetitorDir‖ = 1 := by
  let E : Matrix (Fin 4) (Fin 4) ℝ := 1
  let MA := tokenPairMat E 0 1 0
  let MB := tokenPairMat E 1 3 3 + tokenPairMat E 2 3 3
  have hMA : MA ∈ (cyclicSubspace E cex4Dataset)ᗮ := by
    rw [cyclicSubspace_cex4Dataset, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_tokenPairMat_left, dotProduct_sub_one_mulVec]
    simp [MA, E, tokenPairMat_def, Matrix.vecMulVec_apply]
  have hMB : MB ∈ (cyclicSubspace E cex4Dataset)ᗮ := by
    rw [cyclicSubspace_cex4Dataset, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_tokenPairMat_left, dotProduct_sub_one_mulVec]
    simp [MB, E, tokenPairMat_def, Matrix.vecMulVec_apply]
  have hMAB : ⟪MA, MB⟫_ℝ = 0 := by
    rw [inner_tokenPairMat_left, dotProduct_sub_one_mulVec]
    simp [MB, E, tokenPairMat_def, Matrix.vecMulVec_apply]
  have hMB_sq : ‖MB‖ ^ 2 = 6 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [MB, E, inner_add_left, inner_tokenPairMat_left, dotProduct_sub_one_mulVec]
    simp only [tokenPairMat_def, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
      Matrix.one_apply]
    norm_num
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hMA) (Submodule.smul_mem _ _ hMB), ?_⟩
  have hsq : ‖cex4CompetitorDir‖ ^ 2 = 1 := by
    change ‖(7 / 25 * (Real.sqrt 2)⁻¹) • MA + (24 / 25 * (Real.sqrt 6)⁻¹) • MB‖ ^ 2 = 1
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hMAB, mul_zero, mul_zero,
      mul_zero, add_zero, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, norm_tokenPairMat_one_sq (d := 4) (by decide) 0,
      hMB_sq, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [norm_nonneg cex4CompetitorDir, hsq]
private lemma cex4CompetitorDir_risk_lt {R : ℝ}
    (hR : max 1 (Real.log (7 / (1 / 64)) / (1 - 19 / 20)) + 1 ≤ R)
    (W : Matrix (Fin 4) (Fin 4) ℝ)
    (hdist : ‖R⁻¹ • W - (‖graphSVMSol (1 : Matrix (Fin 4) (Fin 4) ℝ) cex4Dataset‖)⁻¹ •
      graphSVMSol (1 : Matrix (Fin 4) (Fin 4) ℝ) cex4Dataset‖ < 1 / 100) :
    ermRisk (1 : Matrix (Fin 4) (Fin 4) ℝ) (stdHead 4) scaledArctanCubicLoss cex4Dataset
      (R • cex4CompetitorDir) <
    ermRisk (1 : Matrix (Fin 4) (Fin 4) ℝ) (stdHead 4) scaledArctanCubicLoss cex4Dataset W := by
  let E : Matrix (Fin 4) (Fin 4) ℝ := 1
  let c := stdHead 4
  let D := cex4Dataset
  let ℓ := scaledArctanCubicLoss
  have hR_pos : 0 < R := by
    linarith [le_max_left (1 : ℝ) (Real.log (7 / (1 / 64)) / (1 - 19 / 20))]
  have hscore0 (M : Matrix (Fin 4) (Fin 4) ℝ) :
      sampleScore E c M (D 0) = 1 - (1 + Real.exp (M 0 0 - M 1 0))⁻¹ := by
    change sampleScore E c M (sample2 4 1 0 0) = _
    exact sampleScore_sample2_second (by decide) M
  have hscore12 (M : Matrix (Fin 4) (Fin 4) ℝ) :
      sampleScore E c M (D 1) =
        Real.exp (M 1 3) / (Real.exp (M 1 3) + Real.exp (M 2 3) + Real.exp (M 3 3)) ∧
      sampleScore E c M (D 2) =
        Real.exp (M 2 3) / (Real.exp (M 1 3) + Real.exp (M 2 3) + Real.exp (M 3 3)) := by
    refine ⟨?_, ?_⟩
    · change sampleScore E c M (sample3 4 1 2 3 1) = _
      exact sampleScore_sample3_first (by decide) (by decide) M
    · change sampleScore E c M (sample3 4 1 2 3 2) = _
      exact sampleScore_sample3_second (by decide) (by decide) M
  have hV_sum : ℓ (sampleScore E c (R • cex4CompetitorDir) (D 0)) +
      ℓ (sampleScore E c (R • cex4CompetitorDir) (D 1)) +
      ℓ (sampleScore E c (R • cex4CompetitorDir) (D 2)) ≤
      2 * ℓ (1 / 2) + 7 * Real.exp (-R) := by
    have hVE : cex4CompetitorDir 0 0 - cex4CompetitorDir 1 0 = 14 / 25 * (Real.sqrt 2)⁻¹ ∧
        cex4CompetitorDir 1 3 = 24 / 25 * (Real.sqrt 6)⁻¹ ∧
        cex4CompetitorDir 2 3 = 24 / 25 * (Real.sqrt 6)⁻¹ ∧
        cex4CompetitorDir 3 3 = -(48 / 25 * (Real.sqrt 6)⁻¹) := by
      simp only [cex4CompetitorDir, tokenPairMat_def, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.one_apply, smul_eq_mul]
      norm_num; constructor <;> ring
    have hsqrt2 : 5 / 8 < (Real.sqrt 2)⁻¹ := lt_inv_sqrt (by norm_num) (by norm_num) (by norm_num)
    have hsqrt6 : 2 / 5 < (Real.sqrt 6)⁻¹ := lt_inv_sqrt (by norm_num) (by norm_num) (by norm_num)
    have hV0_le : ℓ (sampleScore E c (R • cex4CompetitorDir) (D 0)) ≤ Real.exp (-R) := by
      have hgap0 : 7 / 20 * R ≤ (R • cex4CompetitorDir) 0 0 - (R • cex4CompetitorDir) 1 0 := by
        simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, hVE.1]; nlinarith
      rw [hscore0]
      have hδ0 : 0 ≤ (1 + Real.exp ((R • cex4CompetitorDir) 0 0 -
          (R • cex4CompetitorDir) 1 0))⁻¹ := by positivity
      have hle : (1 + Real.exp ((R • cex4CompetitorDir) 0 0 - (R • cex4CompetitorDir) 1 0))⁻¹ ≤
          Real.exp (-(7 / 20 * R)) := inv_one_add_exp_le.trans (Real.exp_le_exp.mpr (by linarith))
      refine (scaledArctanCubicLoss_one_sub_le hδ0).trans
        ((pow_le_pow_left₀ hδ0 hle 3).trans ?_)
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith)
    set G : ℝ := (R • cex4CompetitorDir) 1 3 - (R • cex4CompetitorDir) 3 3
    have hG_ge : R ≤ G := by
      have heq : G = R * (72 / 25 * (Real.sqrt 6)⁻¹) := by
        dsimp only [G]; simp only [Matrix.smul_apply, smul_eq_mul, hVE.2.1, hVE.2.2.2]; ring
      rw [heq]; nlinarith
    set δV : ℝ := Real.exp (-G) / (2 * (2 + Real.exp (-G)))
    have hδV_nonneg : 0 ≤ δV := div_nonneg (Real.exp_pos _).le (by linarith [Real.exp_pos (-G)])
    have hδV_le : δV ≤ Real.exp (-R) :=
      (div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-G)])).trans
        (Real.exp_le_exp.mpr (by linarith))
    obtain ⟨hs1, hs2⟩ := hscore12 (R • cex4CompetitorDir)
    have heq12 : (R • cex4CompetitorDir) 2 3 = (R • cex4CompetitorDir) 1 3 := by
      simp [Matrix.smul_apply, smul_eq_mul, hVE.2.1, hVE.2.2.1]
    have hval : Real.exp ((R • cex4CompetitorDir) 1 3) /
        (Real.exp ((R • cex4CompetitorDir) 1 3) + Real.exp ((R • cex4CompetitorDir) 1 3) +
          Real.exp ((R • cex4CompetitorDir) 3 3)) = 1 / 2 - δV := by
      rw [← mul_div_mul_right _ _ (Real.exp_pos (-(R • cex4CompetitorDir) 1 3)).ne', add_mul,
        add_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        show (R • cex4CompetitorDir) 3 3 + -(R • cex4CompetitorDir) 1 3 = -G by
          dsimp only [G]; ring]
      dsimp only [δV]
      have hpos : 2 + Real.exp (-G) ≠ 0 := by linarith [Real.exp_pos (-G)]
      field_simp; ring
    rw [heq12] at hs1 hs2
    rw [hs1.trans hval, hs2.trans hval]
    linarith [scaledArctanCubicLoss_sub_le (1 / 2) hδV_nonneg]
  have hW_gaps : W 1 3 - W 3 3 ≤ 19 / 20 * R ∧ W 2 3 - W 3 3 ≤ 19 / 20 * R ∧
      0 ≤ W 1 3 - W 3 3 ∧ 0 ≤ W 2 3 - W 3 3 := by
    let U : Matrix (Fin 4) (Fin 4) ℝ := (Real.sqrt (7 / 6))⁻¹ • cex4Wmm
    have hdistU : ‖R⁻¹ • W - U‖ < 1 / 100 := by
      have hWmm_eq : graphSVMSol (1 : Matrix (Fin 4) (Fin 4) ℝ) cex4Dataset = cex4Wmm :=
        graphSVMSol_cex4Dataset
      have hWmm_norm : ‖cex4Wmm‖ = Real.sqrt (7 / 6) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_cex4Wmm_sq]
      simpa only [U, hWmm_eq, hWmm_norm] using hdist
    obtain ⟨_, h1, h2, h3⟩ := cex4Wmm_apply_diff
    have hd1 : U 1 3 - U 3 3 = (Real.sqrt (7 / 6))⁻¹ := by
      simp only [U, Matrix.smul_apply, smul_eq_mul, h1, h3]; ring
    have hd2 : U 2 3 - U 3 3 = (Real.sqrt (7 / 6))⁻¹ := by
      simp only [U, Matrix.smul_apply, smul_eq_mul, h2, h3]; ring
    have hlt : (Real.sqrt (7 / 6))⁻¹ < 93 / 100 :=
      inv_sqrt_lt (by norm_num) (by norm_num) (by norm_num)
    have hgt : 9 / 10 < (Real.sqrt (7 / 6))⁻¹ :=
      lt_inv_sqrt (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h13_lo, h13_hi⟩ := entry_diff_bounds hR_pos hdistU 1 3 3
    obtain ⟨h23_lo, h23_hi⟩ := entry_diff_bounds hR_pos hdistU 2 3 3
    rw [hd1] at h13_lo h13_hi; rw [hd2] at h23_lo h23_hi
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hW_sum : 2 * ℓ (1 / 2) + (1 / 64) * Real.exp (-(19 / 20 * R)) ≤
      ℓ (sampleScore E c W (D 0)) + ℓ (sampleScore E c W (D 1)) +
        ℓ (sampleScore E c W (D 2)) := by
    obtain ⟨hW13_lt, hW23_lt, hW13_ge, hW23_ge⟩ := hW_gaps
    have hW0_nonneg : 0 ≤ ℓ (sampleScore E c W (D 0)) := by
      have hs_le : sampleScore E c W (D 0) ≤ 1 := by
        rw [hscore0]; linarith [show 0 ≤ (1 + Real.exp (W 0 0 - W 1 0))⁻¹ by positivity]
      simpa [ℓ, scaledArctanCubicLoss] using strictAnti_scaledArctanCubicLoss.antitone hs_le
    set s₁ := sampleScore E c W (D 1)
    set s₂ := sampleScore E c W (D 2)
    set p₃ := Real.exp (W 3 3) / (Real.exp (W 1 3) + Real.exp (W 2 3) + Real.exp (W 3 3))
    have hs1_mem : s₁ ∈ Set.Icc 0 1 := by
      dsimp only [s₁]; rw [(hscore12 W).1]
      exact ⟨(div_pos (Real.exp_pos _) (exp3_pos _ _ _)).le, (div_le_one (exp3_pos _ _ _)).mpr
        (by linarith [Real.exp_pos (W 2 3), Real.exp_pos (W 3 3)])⟩
    have hs2_mem : s₂ ∈ Set.Icc 0 1 := by
      dsimp only [s₂]; rw [(hscore12 W).2]
      exact ⟨(div_pos (Real.exp_pos _) (exp3_pos _ _ _)).le, (div_le_one (exp3_pos _ _ _)).mpr
        (by linarith [Real.exp_pos (W 1 3), Real.exp_pos (W 3 3)])⟩
    have hs_mid : (s₁ + s₂) / 2 = 1 / 2 - p₃ / 2 := by
      dsimp only [s₁, s₂, p₃]; rw [(hscore12 W).1, (hscore12 W).2]
      have hpos : (Real.exp (W 1 3) + Real.exp (W 2 3) + Real.exp (W 3 3)) ≠ 0 :=
        (exp3_pos _ _ _).ne'
      field_simp; ring
    have hp3_pos : 0 < p₃ := div_pos (Real.exp_pos _) (exp3_pos _ _ _)
    have hp3_le : p₃ / 2 ≤ 1 / 4 := by
      rw [show p₃ = _ from exp_div_three_last_eq]
      have hinv : (Real.exp (W 1 3 - W 3 3) + Real.exp (W 2 3 - W 3 3) + 1)⁻¹ ≤ 1 / 3 := by
        rw [inv_le_iff_one_le_mul₀ (add_pos (exp2_pos _ _) zero_lt_one)]
        linarith [Real.one_le_exp hW13_ge, Real.one_le_exp hW23_ge]
      linarith
    have hp3_ge : (3 : ℝ)⁻¹ * Real.exp (-(19 / 20 * R)) ≤ p₃ := by
      rw [show p₃ = _ from exp_div_three_last_eq, Real.exp_neg, ← mul_inv,
        inv_le_inv₀ (mul_pos (by norm_num) (Real.exp_pos _)) (add_pos (exp2_pos _ _) zero_lt_one)]
      linarith [Real.exp_le_exp.mpr hW13_lt, Real.exp_le_exp.mpr hW23_lt,
        Real.one_le_exp (by positivity : (0 : ℝ) ≤ 19 / 20 * R)]
    have hj := scaledArctanCubicLoss_midpoint_le hs1_mem hs2_mem; rw [hs_mid] at hj
    have hm := scaledArctanCubicLoss_sub_ge (a := 1 / 2) (δ := p₃ / 2) (half_pos hp3_pos).le
      fun ξ hξ ↦ ⟨by rw [abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.2],
        by rw [abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.1]⟩
    linarith
  have hR_log : Real.log (7 / (1 / 64)) / (1 - 19 / 20) < R := by
    linarith [le_max_right (1 : ℝ) (Real.log (7 / (1 / 64)) / (1 - 19 / 20))]
  have hexp_gap : 7 * Real.exp (-R) < (1 / 64) * Real.exp (-(19 / 20 * R)) := by
    simpa using exp_mul_lt_exp_mul (c₁ := 7) (c₂ := 1 / 64) (r₁ := 1) (r₂ := 19 / 20)
      (by norm_num) (by norm_num) (by norm_num) hR_log
  rw [ermRisk_def, ermRisk_def, Fin.sum_univ_three, Fin.sum_univ_three]
  linarith only [hV_sum, hW_sum, hexp_gap]

/-- Aligned, realizable mixed cyclic/strict-priority dataset (`n = 3, K = 4, d = 4`) with
`graphSVMSol E D ≠ 0`, `cyclicSolSet E c ℓ D = {0}`, an asymptotic coercivity gap on
`cyclicSubspace E D`, and smooth strictly decreasing bounded-derivative loss satisfying
`deriv ℓ 1 = 0` and `deriv ℓ u < 0` for `u ≠ 1`, refuting directional convergence of both the
orthogonal-subspace regularization path at `Wpar = 0` and the global regularization path. -/
theorem counterexample_vanishing_deriv_reg_path :
    ∃ (E : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → Fin 4 → ℝ) (D : Dataset 3 4) (ℓ : ℝ → ℝ),
      IsAlignedHead E c ∧ IsRealizable D ∧ graphSVMSol E D ≠ 0 ∧ ContDiff ℝ 1 ℓ ∧
      StrictAnti ℓ ∧ deriv ℓ 1 = 0 ∧ (∀ u, u ≠ 1 → deriv ℓ u < 0) ∧
      (∀ u, |deriv ℓ u| ≤ 3) ∧ cyclicSolSet E c ℓ D = {0} ∧
      (cyclicSolSet E c ℓ D).Nonempty ∧ Bornology.IsBounded (cyclicSolSet E c ℓ D) ∧
      (∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
        sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤
          cyclicErmRisk E c ℓ D W) ∧
      (∀ Wperp_R : ℝ → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ R > 0, IsOrthRegPathSol E c ℓ D 0 R (Wperp_R R)) →
        ¬ Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • Wperp_R R) Filter.atTop
          (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D))) ∧
      (∀ W_R : ℝ → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ R > 0, IsRegPathSol E c ℓ D R (W_R R)) →
        ¬ Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_R R) Filter.atTop
          (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D))) := by
  let E : SqMat 4 := 1; let c := stdHead 4; let D := cex4Dataset; let ℓ := scaledArctanCubicLoss
  have hWmm_ne : graphSVMSol E D ≠ 0 := fun h0 ↦ by
    have hsq := norm_cex4Wmm_sq; rw [← graphSVMSol_cex4Dataset, h0, norm_zero] at hsq
    norm_num at hsq
  obtain ⟨hcyc_sol, hcoer⟩ := cyclicSolSet_and_coercivity_cex4Dataset
  obtain ⟨hV_orth, hV_norm⟩ := cex4CompetitorDir_orth_and_norm
  let R₀ : ℝ := max 1 (Real.log (7 / (1 / 64)) / (1 - 19 / 20)) + 1
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  refine ⟨E, c, D, ℓ, isAlignedHead_one 4, isRealizable_cex4Dataset, hWmm_ne,
    contDiff_scaledArctanCubicLoss, strictAnti_scaledArctanCubicLoss,
    deriv_scaledArctanCubicLoss_one, fun _ hu ↦ deriv_scaledArctanCubicLoss_neg hu,
    abs_deriv_scaledArctanCubicLoss_le, hcyc_sol,
    by rw [hcyc_sol]; exact Set.singleton_nonempty 0,
    by rw [hcyc_sol]; exact Bornology.isBounded_singleton, hcoer, ?_, ?_⟩
  · intro Wperp_R hOrth htend
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp htend) (1 / 100) (by norm_num)
    set R := max R₀ R₁; have hR_pos : 0 < R := hR₀_pos.trans_le (le_max_left _ _)
    have hdist : ‖R⁻¹ • Wperp_R R - (‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D‖ < 1 / 100 := by
      simpa [dist_eq_norm] using hR₁ R (le_max_right _ _)
    have hlt := cex4CompetitorDir_risk_lt (le_max_left _ _) (Wperp_R R) hdist
    have hVR_norm : ‖R • cex4CompetitorDir‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hV_norm, mul_one]
    have hle := (isOrthRegPathSol_iff.mp (hOrth R hR_pos)).2.2 (R • cex4CompetitorDir)
      (Submodule.smul_mem _ _ hV_orth) hVR_norm
    simp only [add_zero] at hle; exact hlt.not_ge hle
  · intro W_R hRP
    refine not_tendsto_inv_smul_of_competitor (δ := 1 / 100) (R₀ := R₀) (by norm_num) hR₀_pos
      (fun R ↦ R • cex4CompetitorDir)
      (fun R hR ↦ ⟨?_, fun W hdist ↦ cex4CompetitorDir_risk_lt hR W hdist⟩) hRP
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (hR₀_pos.trans_le hR).le, hV_norm, mul_one]

end Papers.arxiv_2403_08081
