module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, David J. W. Simpson,
   "Robust chaos in $\mathbb{R}^n$", arXiv:2410.22563 (v1), https://arxiv.org/abs/2410.22563.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22563.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Contracting-Invariance, Expansion, and Perturbation Robustness of the Cone `Ψ`

This module formalizes the topological, geometric, and dynamical properties of the cone
`Ψ = conePsi n α β r` for the `n`-dimensional border-collision normal form (BCNF) studied by
Ghosh and Simpson (`arXiv:2410.22563v1`): interior criteria, nontriviality, explicit norm bounds,
compactness of the cross-section slice `coneSlicePsi1`, quantitative contracting-invariance,
the auxiliary rational inequality and expansion proof, their combination, and operator-norm
perturbation robustness for continuous linear maps and matrices near `{A_L, A_R}`. All results
are proved under standard Lean axioms.

## Main declarations

* `mem_interior_conePsi_of_strict`, `bcnfVec_mem_coneSlicePsi1`, `conePsi_nontrivial`,
  `exists_ne_zero_mem_conePsi`, `one_le_norm_of_mem_coneSlicePsi1`,
  `norm_sq_le_of_mem_coneSlicePsi1`, `norm_le_of_mem_coneSlicePsi1`,
  `isCompact_coneSlicePsi1`: cone topology, nontriviality, norm bounds, and slice compactness.
* `conePsi_contractingInvariant_quantitative`, `conePsi_contractingInvariant`: uniform
  quantitative and topological contracting-invariance of `Ψ` for `{A_L, A_R}`.
* `r_mul_pred_lt_HProofEnd`, `r_mul_pred_le_HProofEnd`: auxiliary rational upper bound on
  `r (n - 1)`.
* `norm_sq_matVec_bcnfMatrix_sub`, `conePsi_expanding`: norm-squared difference identity and
  expansion of `Ψ` for `{A_L, A_R}`.
* `conePsi_contractingInvariant_and_expanding`: combined contracting-invariance and expansion
  of `Ψ`.
* `matVecCLM_sub`, `exists_conePsi_robust_clm`, `exists_conePsi_robust`: perturbation
  robustness of contracting-invariance and expansion of `Ψ` in operator norm.

## Source correspondence

* `\label{eq:Ni}`, `\label{eq:Psi}`, `\label{eq:v}`: `mem_interior_conePsi_of_strict`,
  `bcnfVec_mem_coneSlicePsi1`, `conePsi_nontrivial`, `exists_ne_zero_mem_conePsi`,
  `one_le_norm_of_mem_coneSlicePsi1`, `norm_sq_le_of_mem_coneSlicePsi1`,
  `norm_le_of_mem_coneSlicePsi1`, `isCompact_coneSlicePsi1`.
* `\label{pr:coneInvariantL}`: `conePsi_contractingInvariant_quantitative`,
  `conePsi_contractingInvariant`.
* `\label{le:HProofEnd}`, `\label{eq:HProofEnd}`: `r_mul_pred_lt_HProofEnd`,
  `r_mul_pred_le_HProofEnd`.
* `\label{eq:H1}`, `\label{pr:coneExpandingL}`: `norm_sq_matVec_bcnfMatrix_sub`,
  `conePsi_expanding`.
* `\label{pr:cone}`: `conePsi_contractingInvariant_and_expanding`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_22563

/-! ### Private Algebraic and Indexing Helpers -/

private lemma nat_sub_one_cast {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) = (n - 1 : ℝ) := by
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

private lemma norm_sq_eq_sum_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma sum_fin_eq_zero_add_filter_one_le {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      f ⟨0, hn⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val), f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter,
    ne_eq, Fin.ext_iff]
  omega

private lemma boundN_comm (n : ℕ) (α β : ℝ) (i : ℕ) :
    boundN n α β i = boundN n β α i := by
  rw [boundN_def, boundN_def, min_comm]

private lemma coneSlicePsi1_comm (n : ℕ) (α β r : ℝ) :
    coneSlicePsi1 n α β r = coneSlicePsi1 n β α r := by
  ext v
  simp only [mem_coneSlicePsi1_iff, boundN_comm]

private lemma boundN_pos {n : ℕ} {α β : ℝ} {i : ℕ}
    (hα : 1 < α) (hβ : 1 < β) (hi1 : 1 ≤ i) (hin : i < n) :
    0 < boundN n α β i := by
  rw [boundN_def]
  have hmin : 0 < min α β - 1 := sub_pos.mpr (lt_min hα hβ)
  have hch : 0 < (n - 1).choose (i - 1) := Nat.choose_pos (by omega)
  have hchr : (0 : ℝ) < ((n - 1).choose (i - 1) : ℝ) := by exact_mod_cast hch
  positivity

private lemma boundN_mul_pow_pos {n : ℕ} {α β r : ℝ}
    (hα : 1 < α) (hβ : 1 < β) (hr0 : 0 < r) {i : Fin n} (hi : 1 ≤ i.val) :
    0 < boundN n α β i.val * r ^ (i.val - 1) :=
  mul_pos (boundN_pos hα hβ hi i.isLt) (pow_pos hr0 _)

private lemma hrC_implies_le_inv_ten_left {n : ℕ} {α β r : ℝ}
    (hβ : 1 < β) (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    r * (n - 1 : ℝ) ≤ 1 / (10 * α) := by
  have hβinv : 1 / β < 1 := (div_lt_one (by linarith)).mpr hβ
  have h1 : (1 / 10) * (1 / α + 1 / β - 1) < 1 / (10 * α) := by
    have : (1 / 10) * (1 / α) = 1 / (10 * α) := by ring
    linarith
  linarith

private lemma hrC_implies_le_inv_ten_right {n : ℕ} {α β r : ℝ}
    (hα : 1 < α) (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    r * (n - 1 : ℝ) ≤ 1 / (10 * β) := by
  have hrC' : r * (n - 1 : ℝ) < (1 / 10) * (1 / β + 1 / α - 1) := by linarith
  exact hrC_implies_le_inv_ten_left hα hrC'

private lemma hrC_implies_le_one_tenth {n : ℕ} {α β r : ℝ}
    (hα : 1 < α) (hβ : 1 < β)
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    r * (n - 1 : ℝ) ≤ 1 / 10 := by
  have h1 := hrC_implies_le_inv_ten_left hβ hrC
  have hαinv : 1 / α < 1 := (div_lt_one (by linarith)).mpr hα
  have h2 : 1 / (10 * α) < 1 / 10 := by
    have : 1 / (10 * α) = (1 / 10) * (1 / α) := by ring
    linarith
  linarith

private lemma coeff_ratio_le_half_pred {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : 1 ≤ i.val) :
    ((n - 1 - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ) ≤ (n - 1 : ℝ) / 2 := by
  have hi_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hi_pos (by norm_num : (0 : ℝ) < 2), ← nat_sub_one_cast hn]
  have hnat : (n - 1 - i.val) * 2 ≤ (n - 1) * (i.val + 1) := by
    have h1 : n - 1 - i.val ≤ n - 1 := Nat.sub_le _ _
    have h2 : 2 ≤ i.val + 1 := by omega
    exact Nat.mul_le_mul h1 h2
  exact_mod_cast hnat

private lemma choose_le_pred_mul_choose_pred {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ((n - 1).choose k : ℝ) ≤ (n - 1 : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
  rw [← nat_sub_one_cast hn]
  have hk_eq : k = (k - 1) + 1 := by omega
  have hnat : (n - 1).choose k ≤ (n - 1) * (n - 1).choose (k - 1) := by
    have hsucc := Nat.choose_succ_right_eq (n - 1) (k - 1)
    rw [← hk_eq] at hsucc
    have h1 : (n - 1).choose k ≤ (n - 1).choose k * k := Nat.le_mul_of_pos_right _ hk
    have h2 : (n - 1).choose (k - 1) * (n - 1 - (k - 1)) ≤ (n - 1) * (n - 1).choose (k - 1) := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  exact_mod_cast hnat

private lemma mem_conePsi_of_le {n : ℕ} {α β r : ℝ} (hn : 0 < n)
    {w : EuclideanSpace ℝ (Fin n)} (hw0 : w ⟨0, hn⟩ ≠ 0)
    (hw : ∀ i : Fin n, 1 ≤ i.val →
      |w i| ≤ boundN n α β i.val * r ^ (i.val - 1) * |w ⟨0, hn⟩|) :
    w ∈ conePsi n α β r := by
  rw [mem_conePsi_iff]
  let γ : ℝ := w ⟨0, hn⟩
  refine ⟨γ, γ⁻¹ • w, ?_, ?_⟩
  · rw [mem_coneSlicePsi1_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [firstCoord_eq_apply _ hn, PiLp.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hw0
    · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv]
      have hγ_pos : 0 < |γ| := abs_pos.mpr hw0
      calc
        |γ|⁻¹ * |w i|
          ≤ |γ|⁻¹ * (boundN n α β i.val * r ^ (i.val - 1) * |γ|) :=
            mul_le_mul_of_nonneg_left (hw i hi) (inv_nonneg.mpr hγ_pos.le)
        _ = boundN n α β i.val * r ^ (i.val - 1) := by
            rw [mul_comm (|γ|⁻¹), mul_assoc, mul_inv_cancel₀ hγ_pos.ne', mul_one]
  · rw [smul_smul, mul_inv_cancel₀ hw0, one_smul]

/-! ### Cone Topology, Nontriviality, Norm Bounds, and Slice Compactness -/

/-- Strict coordinate bounds imply membership in the interior of the cone `Ψ`
(`\label{eq:Psi}`). -/
lemma mem_interior_conePsi_of_strict {n : ℕ} {α β r : ℝ}
    (hn : 0 < n) {w : EuclideanSpace ℝ (Fin n)} (hw0 : w ⟨0, hn⟩ ≠ 0)
    (hw : ∀ i : Fin n, 1 ≤ i.val →
      |w i| < boundN n α β i.val * r ^ (i.val - 1) * |w ⟨0, hn⟩|) :
    w ∈ interior (conePsi n α β r) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val)
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ⟨0, hn⟩ ≠ 0} ∩
      ⋂ i ∈ S, {x | |x i| < boundN n α β i.val * r ^ (i.val - 1) * |x ⟨0, hn⟩|}
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩) continuous_const
    · refine Set.Finite.isOpen_biInter (Finset.finite_toSet S) fun i _ ↦ ?_
      exact isOpen_lt
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).abs
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).abs)
  have hU_sub : U ⊆ conePsi n α β r := by
    intro x hx
    refine mem_conePsi_of_le hn hx.1 fun i hi ↦ ?_
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact (Set.mem_iInter₂.mp hx.2 i hiS).le
  have hwU : w ∈ U := by
    refine ⟨hw0, Set.mem_iInter₂.mpr fun i hi ↦ hw i (Finset.mem_filter.mp hi).2⟩
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, hwU⟩

private lemma smul_mem_interior_conePsi_of_strict {n : ℕ} {α β r : ℝ}
    (hn : 0 < n) {w : EuclideanSpace ℝ (Fin n)} (hw0 : w ⟨0, hn⟩ ≠ 0)
    (hw : ∀ i : Fin n, 1 ≤ i.val →
      |w i| < boundN n α β i.val * r ^ (i.val - 1) * |w ⟨0, hn⟩|)
    {γ : ℝ} (hγ : γ ≠ 0) :
    γ • w ∈ interior (conePsi n α β r) := by
  refine mem_interior_conePsi_of_strict hn ?_ fun i hi ↦ ?_
  · rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero hγ hw0
  · rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
    have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
    calc
      |γ| * |w i|
        < |γ| * (boundN n α β i.val * r ^ (i.val - 1) * |w ⟨0, hn⟩|) :=
          mul_lt_mul_of_pos_left (hw i hi) hγ_pos
      _ = boundN n α β i.val * r ^ (i.val - 1) * (|γ| * |w ⟨0, hn⟩|) := by ring

/-- The unit shift vector `b = (1, 0, …, 0)ᵀ` lies in the cross-section slice `Ψ₁`
(`\label{eq:Psi}`, `\label{eq:v}`). -/
lemma bcnfVec_mem_coneSlicePsi1 {n : ℕ} {α β r : ℝ}
    (hn : 0 < n) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hr : 0 ≤ r) :
    bcnfVec n ∈ coneSlicePsi1 n α β r := by
  rw [mem_coneSlicePsi1_iff]
  refine ⟨firstCoord_bcnfVec hn, fun i hi ↦ ?_⟩
  have hi0 : i.val ≠ 0 := by omega
  simp only [bcnfVec_apply, hi0, ↓reduceIte, abs_zero]
  rw [boundN_def]
  have hmin : 0 ≤ min α β - 1 := sub_nonneg.mpr (le_min hα hβ)
  positivity

/-- The cone `Ψ` contains the nonzero vector `b = (1, 0, …, 0)ᵀ` (`\label{eq:Psi}`). -/
lemma conePsi_nontrivial {n : ℕ} {α β r : ℝ}
    (hn : 0 < n) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hr : 0 ≤ r) :
    bcnfVec n ∈ conePsi n α β r ∧ bcnfVec n ≠ 0 := by
  refine ⟨(mem_conePsi_iff).mpr ⟨1, bcnfVec n, bcnfVec_mem_coneSlicePsi1 hn hα hβ hr,
    (one_smul ℝ _).symm⟩, ?_⟩
  intro h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h0
  simp [bcnfVec_apply] at h1

/-- The cone `Ψ` contains a nonzero vector (`\label{eq:Psi}`). -/
lemma exists_ne_zero_mem_conePsi {n : ℕ} {α β r : ℝ}
    (hn : 0 < n) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hr : 0 ≤ r) :
    ∃ v ∈ conePsi n α β r, v ≠ 0 :=
  ⟨bcnfVec n, conePsi_nontrivial hn hα hβ hr⟩

/-- Every vector in the unit-first-coordinate slice `Ψ₁` has Euclidean norm at least `1`
(`\label{eq:v}`). -/
lemma one_le_norm_of_mem_coneSlicePsi1 {n : ℕ} {α β r : ℝ}
    (hn : 0 < n) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ coneSlicePsi1 n α β r) :
    1 ≤ ‖v‖ := by
  have hv0 : v ⟨0, hn⟩ = 1 := by
    simpa [firstCoord_eq_apply v hn] using ((mem_coneSlicePsi1_iff).mp hv).1
  have hle : |v ⟨0, hn⟩| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v ⟨0, hn⟩
  simpa [hv0] using hle

/-- Explicit upper bound on `‖v‖²` over the cross-section slice `Ψ₁` (`\label{eq:Psi}`). -/
lemma norm_sq_le_of_mem_coneSlicePsi1 {n : ℕ} {α β r : ℝ}
    (hn : 0 < n) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ coneSlicePsi1 n α β r) :
    ‖v‖ ^ 2 ≤
      1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
        (boundN n α β i.val * r ^ (i.val - 1)) ^ 2 := by
  rcases (mem_coneSlicePsi1_iff).mp hv with ⟨hv0, hvi⟩
  have hv0' : v ⟨0, hn⟩ = 1 := by simpa [firstCoord_eq_apply v hn] using hv0
  rw [norm_sq_eq_sum_sq, sum_fin_eq_zero_add_filter_one_le hn, hv0', one_pow]
  refine add_le_add_right ?_ 1
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hle := hvi i (Finset.mem_filter.mp hi).2
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- Explicit upper bound on `‖v‖` over the cross-section slice `Ψ₁` (`\label{eq:Psi}`). -/
lemma norm_le_of_mem_coneSlicePsi1 {n : ℕ} {α β r : ℝ}
    (hn : 0 < n) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ coneSlicePsi1 n α β r) :
    ‖v‖ ≤
      Real.sqrt (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
        (boundN n α β i.val * r ^ (i.val - 1)) ^ 2) :=
  Real.le_sqrt_of_sq_le (norm_sq_le_of_mem_coneSlicePsi1 hn hv)

/-- The cross-section slice `Ψ₁` of the cone `Ψ` is compact (`\label{eq:Psi}`). -/
lemma isCompact_coneSlicePsi1 (n : ℕ) (α β r : ℝ) :
    IsCompact (coneSlicePsi1 n α β r) := by
  by_cases hn : 0 < n
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have heq :
          coneSlicePsi1 n α β r =
            {v | firstCoord v = 1} ∩
              ⋂ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
                {v | |v i| ≤ boundN n α β i.val * r ^ (i.val - 1)} := by
        ext v
        simp only [mem_coneSlicePsi1_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
          Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]
      refine (isClosed_eq (continuous_firstCoord n) continuous_const).inter ?_
      refine isClosed_biInter fun i _ ↦ ?_
      exact isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).abs continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
        (boundN n α β i.val * r ^ (i.val - 1)) ^ 2), fun v hv ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_coneSlicePsi1 hn hv
  · have hempty : coneSlicePsi1 n α β r = ∅ := by
      ext v
      simp only [mem_coneSlicePsi1_iff, firstCoord_def, hn, ↓reduceDIte, zero_ne_one, false_and,
        Set.mem_empty_iff_false]
    rw [hempty]
    exact isCompact_empty

/-! ### Contracting-Invariance (`\label{pr:coneInvariantL}`) -/

/-- Symmetric quantitative contracting-invariance bound for a single BCNF companion matrix
satisfying the `a^L`/`a^R` coefficient bounds (`\label{pr:coneInvariantL}`). -/
private lemma single_matrix_contractingInvariant_quantitative {n : ℕ} {a : Fin n → ℝ}
    {μ ν r : ℝ} (hn : 2 ≤ n) (hμ : 1 < μ) (hν : 1 < ν) (hr0 : 0 < r)
    (hrμ : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / μ))
    (hrν : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / ν))
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10)
    (ha0 : μ - r * (n - 1 : ℝ) ≤ |a ⟨0, by omega⟩|)
    (ha_mid : ∀ i : Fin n,
      |a i| ≤ ((n - 1).choose i.val : ℝ) *
        (μ + ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)) * r ^ i.val)
    (ha_last : ∀ i : Fin n, i.val = n - 1 → |a i| ≤ μ * r ^ (n - 1)) :
    let m : ℝ := min μ ν
    let δ : ℝ := (2 * μ - m + 4 / 5) / 2
    let J : ℝ := (2 * μ + m - 9 / 10) / (2 * μ - m + 4 / 5)
    let θ : ℝ := 2 * J * (r * (n - 1 : ℝ)) / (m - 1)
    0 < δ ∧ 0 < θ ∧ θ < 1 ∧
      ∀ v ∈ coneSlicePsi1 n μ ν r,
        δ ≤ |firstCoord (matVec (bcnfMatrix a) v)| ∧
        ∀ i : Fin n, 1 ≤ i.val →
          |matVec (bcnfMatrix a) v i| ≤
            θ * (boundN n μ ν i.val * r ^ (i.val - 1)) *
              |firstCoord (matVec (bcnfMatrix a) v)| := by
  intro m δ J θ
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  have hm_gt : 1 < m := lt_min hμ hν
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm_gt
  have hden_pos : 0 < 2 * μ - m + 4 / 5 := contractingInv_denom_pos hμ
  have hnum_pos : 0 < 2 * μ + m - 9 / 10 := contractingInv_num_pos hμ hν
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    linarith
  have hJ_pos : 0 < J := div_pos hnum_pos hden_pos
  set t : ℝ := r * (n - 1 : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ht_pos : 0 < t := mul_pos hr0 (by linarith)
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    positivity
  have ht_lt_m : t < (3 / 7) * (1 - 1 / m) := by
    rcases le_total μ ν with hle | hle
    · have hm_eq : m = μ := min_eq_left hle
      simpa only [t, hm_eq] using hrμ
    · have hm_eq : m = ν := min_eq_right hle
      simpa only [t, hm_eq] using hrν
  have h37 : 3 / 7 < m / (2 * J) := bound_for_contractingInv hμ hν
  have h1m_pos : 0 < 1 - 1 / m := sub_pos.mpr ((div_lt_one hm_pos).mpr hm_gt)
  have ht_lt_J : t < (m - 1) / (2 * J) := by
    calc
      t < (3 / 7) * (1 - 1 / m) := ht_lt_m
      _ < (m / (2 * J)) * (1 - 1 / m) := mul_lt_mul_of_pos_right h37 h1m_pos
      _ = (m - 1) / (2 * J) := by
          have hmne : m ≠ 0 := hm_pos.ne'
          have hJne : J ≠ 0 := hJ_pos.ne'
          field_simp
  have hθ_lt : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one hm1_pos]
    have := (lt_div_iff₀ (by positivity : 0 < 2 * J)).mp ht_lt_J
    linarith
  refine ⟨hδ_pos, hθ_pos, hθ_lt, fun v hv ↦ ?_⟩
  rcases (mem_coneSlicePsi1_iff).mp hv with ⟨hv0, hvi⟩
  have hv0' : v ⟨0, hn0⟩ = 1 := by simpa [firstCoord_eq_apply v hn0] using hv0
  have hv1_bound : |v ⟨1, hn1⟩| ≤ (m - 1) / 2 := by
    have h1 := hvi ⟨1, hn1⟩ le_rfl
    simpa [boundN_def, m] using h1
  have hfirst_lb : δ ≤ |firstCoord (matVec (bcnfMatrix a) v)| := by
    rw [firstCoord_eq_apply _ hn0, matVec_bcnfMatrix_apply a v hn0 ⟨0, hn0⟩, hv0', mul_one]
    simp only [Nat.zero_add, hn1, ↓reduceDIte]
    have htri : |a ⟨0, hn0⟩| - |v ⟨1, hn1⟩| ≤ |-a ⟨0, hn0⟩ + v ⟨1, hn1⟩| := by
      have h1 := abs_sub_abs_le_abs_sub (-a ⟨0, hn0⟩) (-v ⟨1, hn1⟩)
      simpa [sub_neg_eq_add, abs_neg] using h1
    dsimp only [δ]
    linarith
  refine ⟨hfirst_lb, fun i hi ↦ ?_⟩
  rw [matVec_bcnfMatrix_apply a v hn0 i, hv0', mul_one]
  by_cases hilt : i.val + 1 < n
  · simp only [hilt, ↓reduceDIte]
    have ha_i : |a i| ≤ ((n - 1).choose i.val : ℝ) * (μ + t / 2) * r ^ i.val := by
      have hb := ha_mid i
      have hratio := coeff_ratio_le_half_pred hn hi
      have hrmul :
          ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ) ≤ t / 2 := by
        have h1 :
            ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ) =
              (((n - 1 - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ)) * r := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_right hratio hr0.le
        have h3 : (n - 1 : ℝ) / 2 * r = t / 2 := by ring
        linarith
      have hch0 : 0 ≤ ((n - 1).choose i.val : ℝ) := Nat.cast_nonneg _
      have hrp0 : 0 ≤ r ^ i.val := pow_nonneg hr0.le _
      calc
        |a i| ≤ ((n - 1).choose i.val : ℝ) *
            (μ + ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)) * r ^ i.val := hb
        _ ≤ ((n - 1).choose i.val : ℝ) * (μ + t / 2) * r ^ i.val := by
            gcongr
    have hv_next :
        |v ⟨i.val + 1, hilt⟩| ≤
          ((m - 1) / 2) * ((n - 1).choose i.val : ℝ) * r ^ i.val := by
      have h1 := hvi ⟨i.val + 1, hilt⟩ (by dsimp; omega)
      simpa [boundN_def, m] using h1
    have hnum_le :
        |-a i + v ⟨i.val + 1, hilt⟩| ≤
          ((2 * μ + m - 9 / 10) / 2) * (((n - 1).choose i.val : ℝ) * r ^ i.val) := by
      have htri : |-a i + v ⟨i.val + 1, hilt⟩| ≤ |a i| + |v ⟨i.val + 1, hilt⟩| := by
        simpa [abs_neg] using abs_add_le (-a i) (v ⟨i.val + 1, hilt⟩)
      have hch_r : 0 ≤ ((n - 1).choose i.val : ℝ) * r ^ i.val := by positivity
      calc
        |-a i + v ⟨i.val + 1, hilt⟩|
          ≤ |a i| + |v ⟨i.val + 1, hilt⟩| := htri
        _ ≤ ((n - 1).choose i.val : ℝ) * (μ + t / 2) * r ^ i.val +
              ((m - 1) / 2) * ((n - 1).choose i.val : ℝ) * r ^ i.val := add_le_add ha_i hv_next
        _ = (μ + t / 2 + (m - 1) / 2) * (((n - 1).choose i.val : ℝ) * r ^ i.val) := by ring
        _ ≤ ((2 * μ + m - 9 / 10) / 2) * (((n - 1).choose i.val : ℝ) * r ^ i.val) := by
            refine mul_le_mul_of_nonneg_right ?_ hch_r
            linarith
    have hJ_mul : (2 * μ + m - 9 / 10) / 2 = J * δ := by
      dsimp only [J, δ]
      rw [div_mul_div_comm, mul_comm (2 * μ - m + 4 / 5) 2,
        mul_div_mul_right _ _ hden_pos.ne']
    have hch_step :
        ((n - 1).choose i.val : ℝ) * r ^ i.val ≤
          t * (((n - 1).choose (i.val - 1) : ℝ) * r ^ (i.val - 1)) := by
      have hch := choose_le_pred_mul_choose_pred hn hi
      have hrp : r ^ i.val = r * r ^ (i.val - 1) := by
        conv_lhs => rw [show i.val = (i.val - 1) + 1 by omega, pow_succ']
      rw [hrp]
      calc
        ((n - 1).choose i.val : ℝ) * (r * r ^ (i.val - 1))
          ≤ ((n - 1 : ℝ) * ((n - 1).choose (i.val - 1) : ℝ)) * (r * r ^ (i.val - 1)) :=
            mul_le_mul_of_nonneg_right hch (by positivity)
        _ = t * (((n - 1).choose (i.val - 1) : ℝ) * r ^ (i.val - 1)) := by ring
    have hJ_bound :
        J * (((n - 1).choose i.val : ℝ) * r ^ i.val) ≤
          θ * (boundN n μ ν i.val * r ^ (i.val - 1)) := by
      have hrew :
          J * (t * (((n - 1).choose (i.val - 1) : ℝ) * r ^ (i.val - 1))) =
            θ * (boundN n μ ν i.val * r ^ (i.val - 1)) := by
        rw [boundN_def]
        dsimp only [θ, m]
        have hne : min μ ν - 1 ≠ 0 := hm1_pos.ne'
        field_simp
        ring
      calc
        J * (((n - 1).choose i.val : ℝ) * r ^ i.val)
          ≤ J * (t * (((n - 1).choose (i.val - 1) : ℝ) * r ^ (i.val - 1))) :=
            mul_le_mul_of_nonneg_left hch_step hJ_pos.le
        _ = θ * (boundN n μ ν i.val * r ^ (i.val - 1)) := hrew
    calc
      |-a i + v ⟨i.val + 1, hilt⟩|
        ≤ (J * δ) * (((n - 1).choose i.val : ℝ) * r ^ i.val) := by rwa [hJ_mul] at hnum_le
      _ = (J * (((n - 1).choose i.val : ℝ) * r ^ i.val)) * δ := by ring
      _ ≤ (θ * (boundN n μ ν i.val * r ^ (i.val - 1))) * δ :=
          mul_le_mul_of_nonneg_right hJ_bound hδ_pos.le
      _ ≤ θ * (boundN n μ ν i.val * r ^ (i.val - 1)) *
            |firstCoord (matVec (bcnfMatrix a) v)| :=
          mul_le_mul_of_nonneg_left hfirst_lb (by
            have hB := boundN_mul_pow_pos hμ hν hr0 hi
            positivity)
  · simp only [hilt, ↓reduceDIte, add_zero, abs_neg]
    have hilast : i.val = n - 1 := by
      have := i.isLt
      omega
    have ha_n : |a i| ≤ μ * r ^ (n - 1) := ha_last i hilast
    have hμ_le_Jδ : μ ≤ J * δ := by
      have hrew : J * δ = (2 * μ + m - 9 / 10) / 2 := by
        dsimp only [J, δ]
        rw [div_mul_div_comm, mul_comm (2 * μ - m + 4 / 5) 2,
          mul_div_mul_right _ _ hden_pos.ne']
      rw [hrew]
      linarith
    have hch_last : ((n - 1).choose (n - 2) : ℝ) = (n - 1 : ℝ) := by
      have hnat : (n - 1).choose (n - 2) = n - 1 := by
        have h1 : n - 1 = (n - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.choose_succ_self_right]
        omega
      rw [hnat, nat_sub_one_cast hn]
    have hB_last :
        boundN n μ ν i.val * r ^ (i.val - 1) =
          ((m - 1) / 2) * (n - 1 : ℝ) * r ^ (n - 2) := by
      rw [hilast, boundN_def]
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub, hch_last]
    have hrp_last : r ^ (n - 1) = r * r ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    have hJ_last :
        J * r ^ (n - 1) ≤ θ * (boundN n μ ν i.val * r ^ (i.val - 1)) := by
      rw [hrp_last, hB_last]
      have hrew :
          θ * (((m - 1) / 2) * (n - 1 : ℝ) * r ^ (n - 2)) =
            (J * (r * r ^ (n - 2))) * (n - 1 : ℝ) ^ 2 := by
        dsimp only [θ, t]
        have hne : m - 1 ≠ 0 := hm1_pos.ne'
        field_simp
      rw [hrew]
      have hsq : (1 : ℝ) ≤ (n - 1 : ℝ) ^ 2 := by nlinarith
      have hnonneg : 0 ≤ J * (r * r ^ (n - 2)) := by positivity
      nlinarith
    calc
      |a i| ≤ μ * r ^ (n - 1) := ha_n
      _ ≤ (J * δ) * r ^ (n - 1) := mul_le_mul_of_nonneg_right hμ_le_Jδ (pow_nonneg hr0.le _)
      _ = (J * r ^ (n - 1)) * δ := by ring
      _ ≤ (θ * (boundN n μ ν i.val * r ^ (i.val - 1))) * δ :=
          mul_le_mul_of_nonneg_right hJ_last hδ_pos.le
      _ ≤ θ * (boundN n μ ν i.val * r ^ (i.val - 1)) *
            |firstCoord (matVec (bcnfMatrix a) v)| :=
          mul_le_mul_of_nonneg_left hfirst_lb (by
            have hB := boundN_mul_pow_pos hμ hν hr0 hi
            positivity)

/-- Uniform quantitative contracting-invariance of the cone `Ψ` on the slice `Ψ₁` under
`{A_L, A_R}` (`\label{pr:coneInvariantL}`). -/
lemma conePsi_contractingInvariant_quantitative {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrB : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / β))
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    ∃ δ > 0, ∃ θ > 0, θ < 1 ∧
      ∀ A ∈ ({bcnfMatrix aL, bcnfMatrix aR} : Set (Matrix (Fin n) (Fin n) ℝ)),
        ∀ v ∈ coneSlicePsi1 n α β r,
          δ ≤ |firstCoord (matVec A v)| ∧
          ∀ i : Fin n, 1 ≤ i.val →
            |matVec A v i| ≤
              θ * (boundN n α β i.val * r ^ (i.val - 1)) * |firstCoord (matVec A v)| := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have haL0 : α - r * (n - 1 : ℝ) ≤ |aL ⟨0, hn0⟩| := by
    have hb := aL_first_bound h ⟨0, hn0⟩ rfl
    rw [nat_sub_one_cast hn] at hb
    have htri : |α| - |aL ⟨0, hn0⟩ + α| ≤ |aL ⟨0, hn0⟩| := by
      have h1 := abs_sub_abs_le_abs_sub (-aL ⟨0, hn0⟩) α
      have h2 : -aL ⟨0, hn0⟩ - α = -(aL ⟨0, hn0⟩ + α) := by ring
      rw [h2, abs_neg, abs_neg] at h1
      have h3 := abs_sub_abs_le_abs_sub α (-aL ⟨0, hn0⟩)
      have h4 : α - -aL ⟨0, hn0⟩ = aL ⟨0, hn0⟩ + α := by ring
      rw [h4, abs_neg] at h3
      linarith
    rw [abs_of_pos (by linarith : 0 < α)] at htri
    linarith
  have haR0 : β - r * (n - 1 : ℝ) ≤ |aR ⟨0, hn0⟩| := by
    have hb := aR_first_bound h ⟨0, hn0⟩ rfl
    rw [nat_sub_one_cast hn] at hb
    have htri : |β| - |aR ⟨0, hn0⟩ - β| ≤ |aR ⟨0, hn0⟩| := by
      have h1 := abs_sub_abs_le_abs_sub β (aR ⟨0, hn0⟩)
      rw [abs_sub_comm] at h1
      linarith
    rw [abs_of_pos (by linarith : 0 < β)] at htri
    linarith
  have hL := single_matrix_contractingInvariant_quantitative
    hn hα hβ hr0 hrA hrB hrm haL0 (aL_mid_bound h) (aL_last_bound h)
  have hR := single_matrix_contractingInvariant_quantitative
    hn hβ hα hr0 hrB hrA hrm haR0 (aR_mid_bound h) (aR_last_bound h)
  set δL : ℝ := (2 * α - min α β + 4 / 5) / 2
  set JL : ℝ := (2 * α + min α β - 9 / 10) / (2 * α - min α β + 4 / 5)
  set θL : ℝ := 2 * JL * (r * (n - 1 : ℝ)) / (min α β - 1)
  set δR : ℝ := (2 * β - min β α + 4 / 5) / 2
  set JR : ℝ := (2 * β + min β α - 9 / 10) / (2 * β - min β α + 4 / 5)
  set θR : ℝ := 2 * JR * (r * (n - 1 : ℝ)) / (min β α - 1)
  rcases hL with ⟨hδL, hθL0, hθL1, hLbound⟩
  rcases hR with ⟨hδR, hθR0, hθR1, hRbound⟩
  refine ⟨min δL δR, lt_min hδL hδR, max θL θR, lt_max_of_lt_left hθL0,
    max_lt hθL1 hθR1, fun A hA v hv ↦ ?_⟩
  rcases hA with rfl | rfl
  · rcases hLbound v hv with ⟨h1, h2⟩
    refine ⟨(min_le_left δL δR).trans h1, fun i hi ↦ ?_⟩
    have hB0 :
        0 ≤ boundN n α β i.val * r ^ (i.val - 1) * |firstCoord (matVec (bcnfMatrix aL) v)| :=
      mul_nonneg (boundN_mul_pow_pos hα hβ hr0 hi).le (abs_nonneg _)
    calc
      |matVec (bcnfMatrix aL) v i|
        ≤ θL * (boundN n α β i.val * r ^ (i.val - 1)) * |firstCoord (matVec (bcnfMatrix aL) v)| :=
          h2 i hi
      _ = θL * (boundN n α β i.val * r ^ (i.val - 1) * |firstCoord (matVec (bcnfMatrix aL) v)|) :=
          by ring
      _ ≤ max θL θR *
            (boundN n α β i.val * r ^ (i.val - 1) * |firstCoord (matVec (bcnfMatrix aL) v)|) :=
          mul_le_mul_of_nonneg_right (le_max_left θL θR) hB0
      _ = max θL θR * (boundN n α β i.val * r ^ (i.val - 1)) *
            |firstCoord (matVec (bcnfMatrix aL) v)| := by ring
  · have hv' : v ∈ coneSlicePsi1 n β α r := by rwa [coneSlicePsi1_comm]
    rcases hRbound v hv' with ⟨h1, h2⟩
    refine ⟨(min_le_right δL δR).trans h1, fun i hi ↦ ?_⟩
    have hB0 :
        0 ≤ boundN n α β i.val * r ^ (i.val - 1) * |firstCoord (matVec (bcnfMatrix aR) v)| :=
      mul_nonneg (boundN_mul_pow_pos hα hβ hr0 hi).le (abs_nonneg _)
    have h2i := h2 i hi
    rw [boundN_comm n β α i.val] at h2i
    calc
      |matVec (bcnfMatrix aR) v i|
        ≤ θR * (boundN n α β i.val * r ^ (i.val - 1)) * |firstCoord (matVec (bcnfMatrix aR) v)| :=
          h2i
      _ = θR * (boundN n α β i.val * r ^ (i.val - 1) * |firstCoord (matVec (bcnfMatrix aR) v)|) :=
          by ring
      _ ≤ max θL θR *
            (boundN n α β i.val * r ^ (i.val - 1) * |firstCoord (matVec (bcnfMatrix aR) v)|) :=
          mul_le_mul_of_nonneg_right (le_max_right θL θR) hB0
      _ = max θL θR * (boundN n α β i.val * r ^ (i.val - 1)) *
            |firstCoord (matVec (bcnfMatrix aR) v)| := by ring

/-- The cone `Ψ` is contracting-invariant for `{A_L, A_R}` (`\label{pr:coneInvariantL}`). -/
theorem conePsi_contractingInvariant {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrB : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / β))
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    IsContractingInvariantCone {bcnfMatrix aL, bcnfMatrix aR} (conePsi n α β r) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  rcases conePsi_contractingInvariant_quantitative h hrA hrB hrm with
    ⟨δ, hδ, θ, _, hθ1, hquant⟩
  rw [isContractingInvariantCone_def]
  refine ⟨isCone_conePsi hn0 hα.le hβ.le hr0.le, fun A hA w hw ↦ ?_⟩
  rcases (mem_conePsi_iff).mp hw with ⟨γ, v, hv, rfl⟩
  by_cases hγ : γ = 0
  · subst hγ
    simp
  · left
    rw [matVec_smul]
    rcases hquant A hA v hv with ⟨hfirst, hcoords⟩
    have h0_pos : 0 < |matVec A v ⟨0, hn0⟩| := by
      simpa [firstCoord_eq_apply _ hn0] using lt_of_lt_of_le hδ hfirst
    have h0_ne : matVec A v ⟨0, hn0⟩ ≠ 0 := abs_pos.mp h0_pos
    refine smul_mem_interior_conePsi_of_strict hn0 h0_ne (fun i hi ↦ ?_) hγ
    have hB_pos : 0 < boundN n α β i.val * r ^ (i.val - 1) * |matVec A v ⟨0, hn0⟩| :=
      mul_pos (boundN_mul_pow_pos hα hβ hr0 hi) h0_pos
    have hci := hcoords i hi
    rw [firstCoord_eq_apply _ hn0] at hci
    calc
      |matVec A v i|
        ≤ θ * (boundN n α β i.val * r ^ (i.val - 1) * |matVec A v ⟨0, hn0⟩|) := by linarith
      _ < 1 * (boundN n α β i.val * r ^ (i.val - 1) * |matVec A v ⟨0, hn0⟩|) :=
          mul_lt_mul_of_pos_right hθ1 hB_pos
      _ = boundN n α β i.val * r ^ (i.val - 1) * |matVec A v ⟨0, hn0⟩| := one_mul _

/-! ### Auxiliary Rational Inequality (`\label{le:HProofEnd}`) -/

/-- Strict rational upper bound on `r (n - 1)` used in the cone-expansion proof
(`\label{le:HProofEnd}`, `\label{eq:HProofEnd}`). -/
lemma r_mul_pred_lt_HProofEnd {n : ℕ} {α r : ℝ}
    (hα : 1 < α)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrα : r * (n - 1 : ℝ) ≤ 1 / (10 * α)) :
    r * (n - 1 : ℝ) <
      (α - 1) / (3 * α - 1 + (1 / 10) * (α - 1) * (2 * α + 1 / 10)) := by
  set D : ℝ := 3 * α - 1 + (1 / 10) * (α - 1) * (2 * α + 1 / 10)
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hD_pos : 0 < D := by
    dsimp only [D]
    nlinarith
  by_cases hcase : α ≤ 5 / 4
  · have hpoly : 0 < 303 - 143 * α - 60 * α ^ 2 := by nlinarith
    have hstep : (3 / 7) * (1 - 1 / α) < (α - 1) / D := by
      have hrew : (3 / 7) * (1 - 1 / α) = 3 * (α - 1) / (7 * α) := by
        have hne : α ≠ 0 := hα0.ne'
        field_simp
      rw [hrew, div_lt_div_iff₀ (by positivity : 0 < 7 * α) hD_pos]
      have hid : (α - 1) * (7 * α) - 3 * (α - 1) * D =
          (α - 1) * (303 - 143 * α - 60 * α ^ 2) / 100 := by
        dsimp only [D]
        ring
      have hpos : 0 < (α - 1) * (303 - 143 * α - 60 * α ^ 2) / 100 := by positivity
      linarith
    exact hrA.trans hstep
  · push Not at hcase
    have hpoly : 0 < 101 - 1281 * α + 980 * α ^ 2 := by
      have hid : 101 - 1281 * α + 980 * α ^ 2 =
          31 + 1169 * (α - 5 / 4) + 980 * (α - 5 / 4) ^ 2 := by ring
      nlinarith [sq_nonneg (α - 5 / 4)]
    have hstep : 1 / (10 * α) < (α - 1) / D := by
      rw [div_lt_div_iff₀ (by positivity : 0 < 10 * α) hD_pos]
      have hid : (α - 1) * (10 * α) - 1 * D = (101 - 1281 * α + 980 * α ^ 2) / 100 := by
        dsimp only [D]
        ring
      linarith
    exact lt_of_le_of_lt hrα hstep

/-- Non-strict rational upper bound on `r (n - 1)` (`\label{le:HProofEnd}`,
`\label{eq:HProofEnd}`). -/
lemma r_mul_pred_le_HProofEnd {n : ℕ} {α r : ℝ}
    (hα : 1 < α)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrα : r * (n - 1 : ℝ) ≤ 1 / (10 * α)) :
    r * (n - 1 : ℝ) ≤
      (α - 1) / (3 * α - 1 + (1 / 10) * (α - 1) * (2 * α + 1 / 10)) :=
  (r_mul_pred_lt_HProofEnd hα hrA hrα).le

/-! ### Expansion (`\label{pr:coneExpandingL}`) and Combined Cone Result (`\label{pr:cone}`) -/

/-- Exact norm-squared difference `‖A v‖² - ‖v‖²` for a BCNF companion matrix `A` and a vector
`v` with first coordinate `1` (`\label{eq:H1}`). -/
lemma norm_sq_matVec_bcnfMatrix_sub {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : firstCoord v = 1) :
    ‖matVec (bcnfMatrix a) v‖ ^ 2 - ‖v‖ ^ 2 =
      (∑ i : Fin n, a i ^ 2) -
        2 * (∑ i : Fin (n - 1), a ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩) - 1 := by
  have hv0 : v ⟨0, hn⟩ = 1 := by simpa [firstCoord_eq_apply v hn] using hv
  let s : Fin n → ℝ := fun i ↦ if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0
  have hAv_sq :
      ‖matVec (bcnfMatrix a) v‖ ^ 2 =
        (∑ i : Fin n, a i ^ 2) - 2 * (∑ i : Fin n, a i * s i) + ∑ i : Fin n, s i ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    have hterm :
        ∑ i : Fin n, matVec (bcnfMatrix a) v i ^ 2 =
          ∑ i : Fin n, (a i ^ 2 + (-(2 * (a i * s i)) + s i ^ 2)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [matVec_bcnfMatrix_apply a v hn i, hv0, mul_one]
      dsimp only [s]
      ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    ring
  have hcross :
      ∑ i : Fin n, a i * s i =
        ∑ i : Fin (n - 1), a ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ := by
    have hsplit :
        ∑ i : Fin n, a i * s i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val + 1 < n), a i * s i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val + 1 < n)]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val + 1 < n), a i * s i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : ¬ i.val + 1 < n := (Finset.mem_filter.mp hi).2
        simp [s, hnot]
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun (i : Fin n) hi ↦ ⟨i.val, by
      have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (Fin.val (n := n - 1)) heq)
    · intro j _
      have hj := j.isLt
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext rfl⟩
    · intro i hi
      have hilt : i.val + 1 < n := (Finset.mem_filter.mp hi).2
      simp only [s, hilt, ↓reduceDIte]
  have hshift_sq :
      ∑ i : Fin n, s i ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val), v i ^ 2 := by
    have hsplit :
        ∑ i : Fin n, s i ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val + 1 < n), s i ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val + 1 < n)]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val + 1 < n), s i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : ¬ i.val + 1 < n := (Finset.mem_filter.mp hi).2
        simp [s, hnot]
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun (i : Fin n) hi ↦
      ⟨i.val + 1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i₁ _ i₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      exact Fin.ext (by omega)
    · intro j hj
      have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
      have hjlt := j.isLt
      refine ⟨⟨j.val - 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      exact Fin.ext (by dsimp; omega)
    · intro i hi
      have hilt : i.val + 1 < n := (Finset.mem_filter.mp hi).2
      simp only [s, hilt, ↓reduceDIte]
  have hv_sq :
      ‖v‖ ^ 2 = 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val), v i ^ 2 := by
    rw [norm_sq_eq_sum_sq, sum_fin_eq_zero_add_filter_one_le hn, hv0, one_pow]
  rw [hAv_sq, hcross, hshift_sq, hv_sq]
  ring

/-- Uniform positive lower bound on `‖A v‖² - ‖v‖²` over `v ∈ coneSlicePsi1` for a single BCNF
companion matrix satisfying the `a^L`/`a^R` coefficient bounds (`\label{pr:coneExpandingL}`). -/
private lemma single_matrix_norm_sq_sub_ge {n : ℕ} {a : Fin n → ℝ}
    {μ ν r : ℝ} (hn : 2 ≤ n) (hμ : 1 < μ) (hr0 : 0 < r)
    (hrμ : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / μ))
    (hrμ_ten : r * (n - 1 : ℝ) ≤ 1 / (10 * μ))
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10)
    (ha0_lb : μ - r * (n - 1 : ℝ) ≤ |a ⟨0, by omega⟩|)
    (ha0_ub : |a ⟨0, by omega⟩| ≤ μ + r * (n - 1 : ℝ))
    (ha_mid : ∀ i : Fin n,
      |a i| ≤ ((n - 1).choose i.val : ℝ) *
        (μ + ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)) * r ^ i.val) :
    let h0 : ℝ :=
      (μ - 1) - (3 * μ - 1 + (1 / 10) * (μ - 1) * (2 * μ + 1 / 10)) * (r * (n - 1 : ℝ))
    0 < h0 ∧ ∀ v ∈ coneSlicePsi1 n μ ν r, h0 ≤ ‖matVec (bcnfMatrix a) v‖ ^ 2 - ‖v‖ ^ 2 := by
  intro h0
  set t : ℝ := r * (n - 1 : ℝ)
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  have hm1_pos : 0 < n - 1 := by omega
  have hμ1 : 0 < μ - 1 := sub_pos.mpr hμ
  have hD_pos : 0 < 3 * μ - 1 + (1 / 10) * (μ - 1) * (2 * μ + 1 / 10) := by nlinarith
  have ht_lt := r_mul_pred_lt_HProofEnd hμ hrμ hrμ_ten
  have hh0_pos : 0 < h0 := by
    have hmul := (lt_div_iff₀ hD_pos).mp ht_lt
    dsimp only [h0]
    linarith
  refine ⟨hh0_pos, fun v hv ↦ ?_⟩
  rcases (mem_coneSlicePsi1_iff).mp hv with ⟨hv0, hvi⟩
  rw [norm_sq_matVec_bcnfMatrix_sub hn0 a hv0]
  have ha_sum_lb : a ⟨0, hn0⟩ ^ 2 ≤ ∑ i : Fin n, a i ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (a i)) (Finset.mem_univ (⟨0, hn0⟩ : Fin n))
  have ha0_sq_lb : (μ - t) ^ 2 ≤ a ⟨0, hn0⟩ ^ 2 := by
    rw [← sq_abs (a ⟨0, hn0⟩)]
    have hμt_nonneg : 0 ≤ μ - t := by linarith
    exact pow_le_pow_left₀ hμt_nonneg ha0_lb 2
  have hv1_ub : |v ⟨1, hn1⟩| ≤ (μ - 1) / 2 := by
    have h1 := hvi ⟨1, hn1⟩ le_rfl
    have hmin_le : min μ ν ≤ μ := min_le_left μ ν
    simp only [boundN_def, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_zero] at h1
    linarith
  have ht0 : 0 ≤ t := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg hr0.le (by linarith)
  set G : ℝ := ∑ k ∈ Finset.Ico 1 (n - 1), (((n - 1).choose k : ℝ) * r ^ k) ^ 2
  have hG_nonneg : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross_ub :
      2 * (∑ i : Fin (n - 1), a ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩) ≤
        (μ + t) * (μ - 1) + (μ - 1) * (μ + t / 2) * G := by
    have hsplit :
        ∑ i : Fin (n - 1), a ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ =
          a ⟨0, hn0⟩ * v ⟨1, hn1⟩ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ 1 ≤ i.val),
              a ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ :=
      sum_fin_eq_zero_add_filter_one_le hm1_pos
        (fun i : Fin (n - 1) ↦ a ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩)
    rw [hsplit, mul_add]
    refine add_le_add ?_ ?_
    · have h0 : a ⟨0, hn0⟩ * v ⟨1, hn1⟩ ≤ |a ⟨0, hn0⟩| * |v ⟨1, hn1⟩| := by
        rw [← abs_mul]
        exact le_abs_self _
      have hprod : |a ⟨0, hn0⟩| * |v ⟨1, hn1⟩| ≤ (μ + t) * ((μ - 1) / 2) :=
        mul_le_mul ha0_ub hv1_ub (abs_nonneg _) (by linarith)
      linarith
    · have hbij :
          2 * ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ 1 ≤ i.val),
              a ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ ≤
            (μ - 1) * (μ + t / 2) * G := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsum_Ico :
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ 1 ≤ i.val),
                2 * (a ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩) ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ 1 ≤ i.val),
                (μ - 1) * (μ + t / 2) * (((n - 1).choose i.val : ℝ) * r ^ i.val) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : 1 ≤ i.val := (Finset.mem_filter.mp hi).2
          let i' : Fin n := ⟨i.val, by omega⟩
          let i1' : Fin n := ⟨i.val + 1, by omega⟩
          have ha_i : |a i'| ≤ ((n - 1).choose i.val : ℝ) * (μ + t / 2) * r ^ i.val := by
            have hb := ha_mid i'
            have hratio := coeff_ratio_le_half_pred hn (i := i') hi1
            have hrmul :
                ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ) ≤ t / 2 := by
              have h1 :
                  ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ) =
                    (((n - 1 - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ)) * r := by ring
              rw [h1]
              have h2 := mul_le_mul_of_nonneg_right hratio hr0.le
              have h3 : (n - 1 : ℝ) / 2 * r = t / 2 := by ring
              linarith
            have hch0 : 0 ≤ ((n - 1).choose i.val : ℝ) := Nat.cast_nonneg _
            have hrp0 : 0 ≤ r ^ i.val := pow_nonneg hr0.le _
            calc
              |a i'| ≤ ((n - 1).choose i.val : ℝ) *
                  (μ + ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)) * r ^ i.val := hb
              _ ≤ ((n - 1).choose i.val : ℝ) * (μ + t / 2) * r ^ i.val := by gcongr
          have hv_i : |v i1'| ≤ ((μ - 1) / 2) * ((n - 1).choose i.val : ℝ) * r ^ i.val := by
            have h1 := hvi i1' (by dsimp [i1']; omega)
            have hmin_le : min μ ν ≤ μ := min_le_left μ ν
            simp only [i1', boundN_def, Nat.add_sub_cancel] at h1
            have hch_r : 0 ≤ ((n - 1).choose i.val : ℝ) * r ^ i.val := by positivity
            calc
              |v i1'| ≤ ((min μ ν - 1) / 2) * ((n - 1).choose i.val : ℝ) * r ^ i.val := h1
              _ = ((min μ ν - 1) / 2) * (((n - 1).choose i.val : ℝ) * r ^ i.val) := by ring
              _ ≤ ((μ - 1) / 2) * (((n - 1).choose i.val : ℝ) * r ^ i.val) :=
                  mul_le_mul_of_nonneg_right (by linarith) hch_r
              _ = ((μ - 1) / 2) * ((n - 1).choose i.val : ℝ) * r ^ i.val := by ring
          have hprod :
              a i' * v i1' ≤
                (((n - 1).choose i.val : ℝ) * (μ + t / 2) * r ^ i.val) *
                  (((μ - 1) / 2) * ((n - 1).choose i.val : ℝ) * r ^ i.val) := by
            have hle : a i' * v i1' ≤ |a i'| * |v i1'| := by
              rw [← abs_mul]
              exact le_abs_self _
            have hμt_pos : 0 ≤ μ + t / 2 := by linarith
            exact hle.trans (mul_le_mul ha_i hv_i (abs_nonneg _) (by positivity))
          have hrew :
              2 * ((((n - 1).choose i.val : ℝ) * (μ + t / 2) * r ^ i.val) *
                    (((μ - 1) / 2) * ((n - 1).choose i.val : ℝ) * r ^ i.val)) =
                (μ - 1) * (μ + t / 2) * (((n - 1).choose i.val : ℝ) * r ^ i.val) ^ 2 := by ring
          linarith
        have hreindex :
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ 1 ≤ i.val),
                (μ - 1) * (μ + t / 2) * (((n - 1).choose i.val : ℝ) * r ^ i.val) ^ 2 =
              ∑ k ∈ Finset.Ico 1 (n - 1),
                (μ - 1) * (μ + t / 2) * (((n - 1).choose k : ℝ) * r ^ k) ^ 2 := by
          refine Finset.sum_bij (fun (i : Fin (n - 1)) _ ↦ i.val) ?_ ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
          · intro i₁ _ i₂ _ heq
            exact Fin.ext heq
          · intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨hk1, hkm⟩
            exact ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩, rfl⟩
          · intro _ _
            rfl
        exact hsum_Ico.trans_eq hreindex
      exact hbij
  have hG_lt : G < 2 * t ^ 2 := by
    have hg := sum_sq_choose_mul_pow_lt hn hr0 (by linarith : r * (n - 1 : ℝ) ≤ 1)
    have hrew : 2 * r ^ 2 * (n - 1 : ℝ) ^ 2 = 2 * t ^ 2 := by ring
    rwa [hrew] at hg
  have hG_term :
      (μ - 1) * (μ + t / 2) * G ≤ (1 / 10) * (μ - 1) * (2 * μ + 1 / 10) * t := by
    have h1 : (μ - 1) * (μ + t / 2) * G ≤ (μ - 1) * (μ + 1 / 20) * G := by
      refine mul_le_mul_of_nonneg_right ?_ hG_nonneg
      nlinarith
    have h2 : (μ - 1) * (μ + 1 / 20) * G ≤ (μ - 1) * (μ + 1 / 20) * (2 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hG_lt.le (by positivity)
    have h3 : 2 * t ^ 2 ≤ (1 / 5) * t := by nlinarith
    have h4 :
        (μ - 1) * (μ + 1 / 20) * (2 * t ^ 2) ≤ (μ - 1) * (μ + 1 / 20) * ((1 / 5) * t) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 :
        (μ - 1) * (μ + 1 / 20) * ((1 / 5) * t) = (1 / 10) * (μ - 1) * (2 * μ + 1 / 10) * t := by
      ring
    linarith
  have halg : (μ - t) ^ 2 - (μ + t) * (μ - 1) - 1 = (μ - 1) - (3 * μ - 1) * t + t ^ 2 := by ring
  dsimp only [h0]
  nlinarith [sq_nonneg t]

/-- The cone `Ψ` is expanding for `{A_L, A_R}` (`\label{pr:coneExpandingL}`). -/
theorem conePsi_expanding {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrB : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / β))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    IsExpandingCone {bcnfMatrix aL, bcnfMatrix aR} (conePsi n α β r) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have hrm : r * (n - 1 : ℝ) ≤ 1 / 10 := hrC_implies_le_one_tenth hα hβ hrC
  have hrα : r * (n - 1 : ℝ) ≤ 1 / (10 * α) := hrC_implies_le_inv_ten_left hβ hrC
  have hrβ : r * (n - 1 : ℝ) ≤ 1 / (10 * β) := hrC_implies_le_inv_ten_right hα hrC
  have haL_first : |aL ⟨0, hn0⟩ + α| ≤ r * (n - 1 : ℝ) := by
    have hb := aL_first_bound h ⟨0, hn0⟩ rfl
    rwa [nat_sub_one_cast hn] at hb
  have haR_first : |aR ⟨0, hn0⟩ - β| ≤ r * (n - 1 : ℝ) := by
    have hb := aR_first_bound h ⟨0, hn0⟩ rfl
    rwa [nat_sub_one_cast hn] at hb
  have haL0_lb : α - r * (n - 1 : ℝ) ≤ |aL ⟨0, hn0⟩| := by
    have htri := abs_sub_abs_le_abs_sub α (-aL ⟨0, hn0⟩)
    have hrew : α - -aL ⟨0, hn0⟩ = aL ⟨0, hn0⟩ + α := by ring
    rw [hrew, abs_neg, abs_of_pos (by linarith : 0 < α)] at htri
    linarith
  have haL0_ub : |aL ⟨0, hn0⟩| ≤ α + r * (n - 1 : ℝ) := by
    have htri := abs_add_le (aL ⟨0, hn0⟩ + α) (-α)
    have hrew : aL ⟨0, hn0⟩ + α + -α = aL ⟨0, hn0⟩ := by ring
    rw [hrew, abs_neg, abs_of_pos (by linarith : 0 < α)] at htri
    linarith
  have haR0_lb : β - r * (n - 1 : ℝ) ≤ |aR ⟨0, hn0⟩| := by
    have htri := abs_sub_abs_le_abs_sub β (aR ⟨0, hn0⟩)
    rw [abs_sub_comm, abs_of_pos (by linarith : 0 < β)] at htri
    linarith
  have haR0_ub : |aR ⟨0, hn0⟩| ≤ β + r * (n - 1 : ℝ) := by
    have htri := abs_add_le (aR ⟨0, hn0⟩ - β) β
    have hrew : aR ⟨0, hn0⟩ - β + β = aR ⟨0, hn0⟩ := by ring
    rw [hrew, abs_of_pos (by linarith : 0 < β)] at htri
    linarith
  have hL := single_matrix_norm_sq_sub_ge (ν := β)
    hn hα hr0 hrA hrα hrm haL0_lb haL0_ub (aL_mid_bound h)
  have hR := single_matrix_norm_sq_sub_ge (ν := α)
    hn hβ hr0 hrB hrβ hrm haR0_lb haR0_ub (aR_mid_bound h)
  set hL0 : ℝ :=
    (α - 1) - (3 * α - 1 + (1 / 10) * (α - 1) * (2 * α + 1 / 10)) * (r * (n - 1 : ℝ))
  set hR0 : ℝ :=
    (β - 1) - (3 * β - 1 + (1 / 10) * (β - 1) * (2 * β + 1 / 10)) * (r * (n - 1 : ℝ))
  rcases hL with ⟨hhL_pos, hL_ge⟩
  rcases hR with ⟨hhR_pos, hR_ge⟩
  set h0 : ℝ := min hL0 hR0
  have hh0_pos : 0 < h0 := lt_min hhL_pos hhR_pos
  set ξ2 : ℝ :=
    1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
      (boundN n α β i.val * r ^ (i.val - 1)) ^ 2
  have hξ2_pos : 0 < ξ2 := by
    have hsum0 :
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
          (boundN n α β i.val * r ^ (i.val - 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [ξ2]
    linarith
  let c : ℝ := Real.sqrt (h0 / ξ2 + 1)
  have hc_gt : 1 < c := by
    dsimp only [c]
    have hgt : (1 : ℝ) < h0 / ξ2 + 1 := by
      have : 0 < h0 / ξ2 := div_pos hh0_pos hξ2_pos
      linarith
    have h1 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hgt
    simpa using h1
  rw [isExpandingCone_def]
  refine ⟨isCone_conePsi hn0 hα.le hβ.le hr0.le, c, hc_gt, fun A hA w hw ↦ ?_⟩
  rcases (mem_conePsi_iff).mp hw with ⟨γ, v, hv, rfl⟩
  have hv_sq_le : ‖v‖ ^ 2 ≤ ξ2 := norm_sq_le_of_mem_coneSlicePsi1 hn0 hv
  have hAv_sq_ge : h0 ≤ ‖matVec A v‖ ^ 2 - ‖v‖ ^ 2 := by
    rcases hA with rfl | rfl
    · exact (min_le_left hL0 hR0).trans (hL_ge v hv)
    · have hv' : v ∈ coneSlicePsi1 n β α r := by rwa [coneSlicePsi1_comm]
      exact (min_le_right hL0 hR0).trans (hR_ge v hv')
  have hsq_le : (c * ‖v‖) ^ 2 ≤ ‖matVec A v‖ ^ 2 := by
    have hc_sq : c ^ 2 = h0 / ξ2 + 1 :=
      Real.sq_sqrt (by positivity)
    rw [mul_pow, hc_sq]
    have hratio : ‖v‖ ^ 2 / ξ2 ≤ 1 := (div_le_one hξ2_pos).mpr hv_sq_le
    have hmul : (h0 / ξ2) * ‖v‖ ^ 2 ≤ h0 := by
      have : (h0 / ξ2) * ‖v‖ ^ 2 = h0 * (‖v‖ ^ 2 / ξ2) := by ring
      rw [this]
      exact mul_le_of_le_one_right hh0_pos.le hratio
    linarith
  have hslice : c * ‖v‖ ≤ ‖matVec A v‖ := by
    have hnonneg : 0 ≤ c * ‖v‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq hnonneg, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  rw [matVec_smul, norm_smul, norm_smul, Real.norm_eq_abs]
  calc
    c * (|γ| * ‖v‖) = |γ| * (c * ‖v‖) := by ring
    _ ≤ |γ| * ‖matVec A v‖ := mul_le_mul_of_nonneg_left hslice (abs_nonneg γ)

/-- Under the one-direction-of-expansion condition and parameter inequalities, the cone `Ψ` is
both contracting-invariant and expanding for `{A_L, A_R}` (`\label{pr:cone}`). -/
theorem conePsi_contractingInvariant_and_expanding {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrB : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / β))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    IsContractingInvariantCone {bcnfMatrix aL, bcnfMatrix aR} (conePsi n α β r) ∧
      IsExpandingCone {bcnfMatrix aL, bcnfMatrix aR} (conePsi n α β r) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, hβ, _, _, _, _⟩
  exact ⟨conePsi_contractingInvariant h hrA hrB (hrC_implies_le_one_tenth hα hβ hrC),
    conePsi_expanding h hrA hrB hrC⟩

/-! ### Perturbation Robustness of the Cone `Ψ` -/

/-- Linearity of `matVecCLM` under matrix subtraction. -/
lemma matVecCLM_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matVecCLM (A - B) = matVecCLM A - matVecCLM B := by
  ext x i
  simp only [matVecCLM_apply, sub_apply, PiLp.sub_apply, matVec_apply,
    Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Operator-norm perturbation robustness of contracting-invariance and expansion of `Ψ` for
continuous linear maps near `matVecCLM A_L` or `matVecCLM A_R`. -/
theorem exists_conePsi_robust_clm {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrB : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / β))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    ∃ η > 0, ∃ c > 1,
      ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        (‖L - matVecCLM (bcnfMatrix aL)‖ < η ∨ ‖L - matVecCLM (bcnfMatrix aR)‖ < η) →
        (∀ v ∈ conePsi n α β r, L v ∈ interior (conePsi n α β r) ∪ {0}) ∧
          (∀ v ∈ conePsi n α β r, c * ‖v‖ ≤ ‖L v‖) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have hrm : r * (n - 1 : ℝ) ≤ 1 / 10 := hrC_implies_le_one_tenth hα hβ hrC
  rcases conePsi_contractingInvariant_quantitative h hrA hrB hrm with
    ⟨δ, hδ, θ, _, hθ1, hquant⟩
  rcases (isExpandingCone_def ..).mp (conePsi_expanding h hrA hrB hrC) with
    ⟨_, c₀, hc₀, hexp⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val)
  have hS_nonempty : S.Nonempty :=
    ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  let ξ : ℝ :=
    Real.sqrt (1 + ∑ i ∈ S, (boundN n α β i.val * r ^ (i.val - 1)) ^ 2)
  have hξ_pos : 0 < ξ := by
    have hsum0 : 0 ≤ ∑ i ∈ S, (boundN n α β i.val * r ^ (i.val - 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact Real.sqrt_pos.mpr (by linarith)
  let B : Fin n → ℝ := fun i ↦ boundN n α β i.val * r ^ (i.val - 1)
  let q : Fin n → ℝ := fun i ↦ (1 - θ) * B i * δ / (ξ * (1 + B i))
  have hq_pos : ∀ i ∈ S, 0 < q i := by
    intro i hi
    have hi1 : 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    have hBi : 0 < B i := boundN_mul_pow_pos hα hβ hr0 hi1
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    dsimp only [q]
    positivity
  let qMin : ℝ := S.inf' hS_nonempty q
  have hqMin_pos : 0 < qMin := (Finset.lt_inf'_iff hS_nonempty).mpr hq_pos
  let η : ℝ := min ((c₀ - 1) / 2) (min (δ / (2 * ξ)) (qMin / 2))
  have hη_pos : 0 < η := by
    dsimp only [η]
    refine lt_min (by linarith) (lt_min (by positivity) (by linarith))
  let c : ℝ := (c₀ + 1) / 2
  have hc_gt : 1 < c := by
    dsimp only [c]
    linarith
  have hη_c : η ≤ (c₀ - 1) / 2 := min_le_left _ _
  have hη_δ : η * ξ < δ := by
    have h1 : η ≤ δ / (2 * ξ) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : η * ξ ≤ (δ / (2 * ξ)) * ξ := mul_le_mul_of_nonneg_right h1 hξ_pos.le
    have h3 : (δ / (2 * ξ)) * ξ = δ / 2 := by
      have hne : ξ ≠ 0 := hξ_pos.ne'
      field_simp
    linarith
  have hη_q : ∀ i ∈ S, η * ξ * (1 + B i) < (1 - θ) * B i * δ := by
    intro i hi
    have hi1 : 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    have hBi : 0 < B i := boundN_mul_pow_pos hα hβ hr0 hi1
    have hden_pos : 0 < ξ * (1 + B i) := by positivity
    have h1 : η ≤ qMin / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : qMin ≤ q i := Finset.inf'_le q hi
    have hlt : η < q i := by linarith
    have hmul := (lt_div_iff₀ hden_pos).mp hlt
    linarith
  refine ⟨η, hη_pos, c, hc_gt, fun L hL ↦ ?_⟩
  have hA_exists : ∃ A ∈ ({bcnfMatrix aL, bcnfMatrix aR} : Set (Matrix (Fin n) (Fin n) ℝ)),
      ‖L - matVecCLM A‖ < η := by
    rcases hL with hL | hR
    · exact ⟨bcnfMatrix aL, Or.inl rfl, hL⟩
    · exact ⟨bcnfMatrix aR, Or.inr rfl, hR⟩
  rcases hA_exists with ⟨A, hA, hLA⟩
  constructor
  · intro w hw
    rcases (mem_conePsi_iff).mp hw with ⟨γ, v, hv, rfl⟩
    by_cases hγ : γ = 0
    · subst hγ
      simp
    · left
      rw [map_smul]
      rcases hquant A hA v hv with ⟨hfirst, hcoords⟩
      have hv_norm : ‖v‖ ≤ ξ := norm_le_of_mem_coneSlicePsi1 hn0 hv
      have hdiff_norm : ‖L v - matVec A v‖ ≤ η * ξ := by
        have hrew : L v - matVec A v = (L - matVecCLM A) v := by
          simp
        rw [hrew]
        calc
          ‖(L - matVecCLM A) v‖ ≤ ‖L - matVecCLM A‖ * ‖v‖ := (L - matVecCLM A).le_opNorm v
          _ ≤ η * ξ := mul_le_mul hLA.le hv_norm (norm_nonneg v) hη_pos.le
      have hcoord_err : ∀ j : Fin n, |L v j - matVec A v j| ≤ η * ξ := by
        intro j
        have hj : ‖(L v - matVec A v) j‖ ≤ ‖L v - matVec A v‖ := PiLp.norm_apply_le _ j
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using hj.trans hdiff_norm
      have hA0_ge : δ ≤ |matVec A v ⟨0, hn0⟩| := by
        simpa [firstCoord_eq_apply _ hn0] using hfirst
      have hL0_lb : |matVec A v ⟨0, hn0⟩| - η * ξ ≤ |L v ⟨0, hn0⟩| := by
        have htri := abs_sub_abs_le_abs_sub (matVec A v ⟨0, hn0⟩) (L v ⟨0, hn0⟩)
        rw [abs_sub_comm] at htri
        linarith [hcoord_err ⟨0, hn0⟩]
      have hL0_pos : 0 < |L v ⟨0, hn0⟩| := by linarith
      have hL0_ne : L v ⟨0, hn0⟩ ≠ 0 := abs_pos.mp hL0_pos
      refine smul_mem_interior_conePsi_of_strict hn0 hL0_ne (fun i hi ↦ ?_) hγ
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hBi : 0 < B i := boundN_mul_pow_pos hα hβ hr0 hi
      have hAi : |matVec A v i| ≤ θ * B i * |matVec A v ⟨0, hn0⟩| := by
        simpa [B, firstCoord_eq_apply _ hn0] using hcoords i hi
      have hLi_ub : |L v i| ≤ θ * B i * |matVec A v ⟨0, hn0⟩| + η * ξ := by
        have htri := abs_add_le (matVec A v i) (L v i - matVec A v i)
        have hrew : matVec A v i + (L v i - matVec A v i) = L v i := by ring
        rw [hrew] at htri
        linarith [hcoord_err i]
      have hBi_mul : B i * (|matVec A v ⟨0, hn0⟩| - η * ξ) ≤ B i * |L v ⟨0, hn0⟩| :=
        mul_le_mul_of_nonneg_left hL0_lb hBi.le
      have hgap : (1 - θ) * B i * δ ≤ (1 - θ) * B i * |matVec A v ⟨0, hn0⟩| :=
        mul_le_mul_of_nonneg_left hA0_ge (mul_nonneg (sub_pos.mpr hθ1).le hBi.le)
      have hstrict := hη_q i hiS
      dsimp only [B] at hLi_ub hBi_mul hgap hstrict
      linarith
  · intro w hw
    have hAw : c₀ * ‖w‖ ≤ ‖matVec A w‖ := hexp A hA w hw
    have hdiff : ‖matVec A w - L w‖ ≤ ‖L - matVecCLM A‖ * ‖w‖ := by
      have hrew : matVec A w - L w = -((L - matVecCLM A) w) := by
        simp
      rw [hrew, norm_neg]
      exact (L - matVecCLM A).le_opNorm w
    have htri : ‖matVec A w‖ ≤ ‖L w‖ + ‖matVec A w - L w‖ := by
      have h1 := norm_add_le (L w) (matVec A w - L w)
      simpa using h1
    have hη_mul : ‖L - matVecCLM A‖ * ‖w‖ ≤ η * ‖w‖ :=
      mul_le_mul_of_nonneg_right hLA.le (norm_nonneg w)
    have hc_le : c * ‖w‖ ≤ (c₀ - η) * ‖w‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
      dsimp only [c]
      linarith
    linarith

/-- Operator-norm perturbation robustness of contracting-invariance and expansion of `Ψ` for
matrices near `{A_L, A_R}`. -/
theorem exists_conePsi_robust {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrB : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / β))
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    ∃ η > 0, ∃ c > 1,
      let U : Set (Matrix (Fin n) (Fin n) ℝ) :=
        {M | ‖matVecCLM (M - bcnfMatrix aL)‖ < η ∨ ‖matVecCLM (M - bcnfMatrix aR)‖ < η}
      IsContractingInvariantCone U (conePsi n α β r) ∧
        ∀ M ∈ U, ∀ v ∈ conePsi n α β r, c * ‖v‖ ≤ ‖matVec M v‖ := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  rcases exists_conePsi_robust_clm h hrA hrB hrC with ⟨η, hη, c, hc, hrob⟩
  refine ⟨η, hη, c, hc, ?_, ?_⟩
  · rw [isContractingInvariantCone_def]
    refine ⟨isCone_conePsi (by omega) hα.le hβ.le hr0.le, fun M hM v hv ↦ ?_⟩
    have hM' :
        ‖matVecCLM M - matVecCLM (bcnfMatrix aL)‖ < η ∨
          ‖matVecCLM M - matVecCLM (bcnfMatrix aR)‖ < η := by
      simpa only [Set.mem_ofPred_eq, matVecCLM_sub] using hM
    simpa only [matVecCLM_apply] using (hrob (matVecCLM M) hM').1 v hv
  · intro M hM v hv
    have hM' :
        ‖matVecCLM M - matVecCLM (bcnfMatrix aL)‖ < η ∨
          ‖matVecCLM M - matVecCLM (bcnfMatrix aR)‖ < η := by
      simpa only [Set.mem_ofPred_eq, matVecCLM_sub] using hM
    simpa only [matVecCLM_apply] using (hrob (matVecCLM M) hM').2 v hv

end Papers.arxiv_2410_22563
