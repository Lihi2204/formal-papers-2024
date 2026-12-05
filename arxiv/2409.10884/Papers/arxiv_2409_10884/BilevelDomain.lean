module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10884.SimplifiedIOC
public import Papers.arxiv_2409_10884.SpectralPerturbation

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bilevel Weighting Parameter Domain and Positive-Definite Cone Geometry

This module formalizes under standard Lean axioms the geometric and topological properties of the
bounded positive-definite weighting parameter domain $\mathcal{D}$ and the open positive-definite
parameter cone for the bi-level inverse optimal control formulation (`arXiv:2409.10884`):
1. Bounded PSD constraint set `bilevelParamSet`, open cone `posDefParamCone`, and inclusion
   `bilevelParamSet_subset_posDefParamCone`.
2. Entrywise and quadratic-form perturbation bounds (`abs_symmQOfParam_le_norm`,
   `abs_symmROfParam_le_norm`, `abs_dotProduct_mulVec_le_card_mul_entry`, `posDef_quad_bounds`).
3. Openness of `posDefParamCone`, interior Euclidean balls in `bilevelParamSet` around strict
   eigenvalue points and the identity midpoint, nonemptiness, convexity, closedness, compactness,
   and firm nonexpansiveness of the Euclidean metric projection onto `bilevelParamSet`.

## Main declarations

* `Papers.arxiv_2409_10884.bilevelParamSet`, `Papers.arxiv_2409_10884.posDefParamCone`,
  `Papers.arxiv_2409_10884.bilevelParamSet_subset_posDefParamCone`,
  `Papers.arxiv_2409_10884.isOpen_posDefParamCone`.
* `Papers.arxiv_2409_10884.ball_subset_bilevelParamSet_of_strict_bounds`,
  `Papers.arxiv_2409_10884.ball_subset_bilevelParamSet_midpoint`,
  `Papers.arxiv_2409_10884.bilevelParamSet_nonempty`,
  `Papers.arxiv_2409_10884.convex_bilevelParamSet`,
  `Papers.arxiv_2409_10884.isClosed_bilevelParamSet`,
  `Papers.arxiv_2409_10884.isCompact_bilevelParamSet`,
  `Papers.arxiv_2409_10884.metricProj_bilevelParamSet_firmlyNonexpansive`.

## Source correspondence

Corresponds to `main.tex` (Problem 5, lines
682–696; Remark 5, lines 733–736; Appendix D compactness/convexity, line 1232).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2409_10884

/-! ### 1. Bounded PSD Parameter Set, Open Positive-Definite Cone, and Geometry -/

/-- Bounded positive-definite weighting parameter constraint set
$\mathcal{D} = \{\theta = \mathrm{col}(\mathrm{vech}(Q), \mathrm{vech}(R)) \mid
\underline{\varepsilon} I \preceq Q, R \preceq \bar{\varepsilon} I\}$. -/
def bilevelParamSet (p m : ℕ) (ε_low ε_high : ℝ) :
    Set (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :=
  {θ | ε_low • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ symmQOfParam θ.ofLp ∧
    symmQOfParam θ.ofLp ≤ ε_high • (1 : Matrix (Fin p) (Fin p) ℝ) ∧
    ε_low • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ symmROfParam θ.ofLp ∧
    symmROfParam θ.ofLp ≤ ε_high • (1 : Matrix (Fin m) (Fin m) ℝ)}

/-- Definitional unfolding of `bilevelParamSet`. -/
theorem bilevelParamSet_def (p m : ℕ) (ε_low ε_high : ℝ) :
    bilevelParamSet p m ε_low ε_high =
      {θ | ε_low • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ symmQOfParam θ.ofLp ∧
        symmQOfParam θ.ofLp ≤ ε_high • (1 : Matrix (Fin p) (Fin p) ℝ) ∧
        ε_low • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ symmROfParam θ.ofLp ∧
        symmROfParam θ.ofLp ≤ ε_high • (1 : Matrix (Fin m) (Fin m) ℝ)} := by rfl

@[simp, grind =] theorem mem_bilevelParamSet_iff {p m : ℕ} {ε_low ε_high : ℝ}
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)} :
    θ ∈ bilevelParamSet p m ε_low ε_high ↔
      ε_low • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ symmQOfParam θ.ofLp ∧
        symmQOfParam θ.ofLp ≤ ε_high • (1 : Matrix (Fin p) (Fin p) ℝ) ∧
        ε_low • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ symmROfParam θ.ofLp ∧
        symmROfParam θ.ofLp ≤ ε_high • (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl

/-- Open cone of parameter vectors $\theta$ whose reconstructed symmetric matrices $Q(\theta)$ and
$R(\theta)$ are both strictly positive definite. -/
def posDefParamCone (p m : ℕ) :
    Set (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :=
  {θ | (symmQOfParam θ.ofLp).PosDef ∧ (symmROfParam θ.ofLp).PosDef}

/-- Definitional unfolding of `posDefParamCone`. -/
theorem posDefParamCone_def (p m : ℕ) :
    posDefParamCone p m =
      {θ | (symmQOfParam θ.ofLp).PosDef ∧ (symmROfParam θ.ofLp).PosDef} := by rfl

@[simp, grind =] theorem mem_posDefParamCone_iff {p m : ℕ}
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)} :
    θ ∈ posDefParamCone p m ↔
      (symmQOfParam θ.ofLp).PosDef ∧ (symmROfParam θ.ofLp).PosDef := by rfl

private lemma posDef_of_smul_one_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {ε : ℝ}
    (hε : 0 < ε) (hM : ε • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M) : M.PosDef := by
  have h1 := Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hM) (Matrix.PosDef.one.smul hε)
  rwa [sub_add_cancel] at h1

/-- When $0 < \underline{\varepsilon}$, every parameter in `bilevelParamSet` belongs to
`posDefParamCone`. -/
theorem bilevelParamSet_subset_posDefParamCone {p m : ℕ} {ε_low ε_high : ℝ} (hε : 0 < ε_low) :
    bilevelParamSet p m ε_low ε_high ⊆ posDefParamCone p m := fun _ hθ ↦
  ⟨posDef_of_smul_one_le hε hθ.1, posDef_of_smul_one_le hε hθ.2.2.1⟩

/-- Every entry of the reconstructed output weight matrix $Q(\theta)$ is bounded in absolute value
by $\|\theta\|_2$. -/
theorem abs_symmQOfParam_le_norm {p m : ℕ}
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) (i j : Fin p) :
    |symmQOfParam θ.ofLp i j| ≤ ‖θ‖ := by
  rw [symmQOfParam_apply, symmOfVech_apply]
  split_ifs with hij
  · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ (Sum.inl ⟨(i, j), hij⟩)
  · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ (Sum.inl ⟨(j, i), le_of_not_ge hij⟩)

/-- Every entry of the reconstructed input weight matrix $R(\theta)$ is bounded in absolute value
by $\|\theta\|_2$. -/
theorem abs_symmROfParam_le_norm {p m : ℕ}
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) (i j : Fin m) :
    |symmROfParam θ.ofLp i j| ≤ ‖θ‖ := by
  rw [symmROfParam_apply, symmOfVech_apply]
  split_ifs with hij
  · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ (Sum.inr ⟨(i, j), hij⟩)
  · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ (Sum.inr ⟨(j, i), le_of_not_ge hij⟩)

/-- Quadratic-form bound $|v^T \Delta v| \le k B \|v\|_2^2$ when every entry of $\Delta$ has
absolute value at most $B \ge 0$. -/
theorem abs_dotProduct_mulVec_le_card_mul_entry {k : ℕ} (Δ : Matrix (Fin k) (Fin k) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hΔ : ∀ i j, |Δ i j| ≤ B) (v : Fin k → ℝ) :
    |dotProduct v (Δ *ᵥ v)| ≤ (k : ℝ) * B * dotProduct v v := by
  have hexp : dotProduct v (Δ *ᵥ v) = ∑ i : Fin k, ∑ j : Fin k, Δ i j * (v i * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  have h1 : |∑ i : Fin k, ∑ j : Fin k, Δ i j * (v i * v j)| ≤
      ∑ i : Fin k, ∑ j : Fin k, B * ((v i * v i + v j * v j) / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    have hij : |v i| * |v j| ≤ (v i * v i + v j * v j) / 2 := by
      have hi2 : |v i| ^ 2 = v i * v i := by rw [sq_abs, sq]
      have hj2 : |v j| ^ 2 = v j * v j := by rw [sq_abs, sq]
      linarith [sq_nonneg (|v i| - |v j|)]
    exact mul_le_mul (hΔ i j) hij (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
  refine h1.trans_eq ?_
  have hsum : ∑ i : Fin k, ∑ j : Fin k, B * ((v i * v i + v j * v j) / 2) =
      (B / 2) * (∑ i : Fin k, ∑ j : Fin k, (v i * v i + v j * v j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, dotProduct]
  ring

/-- Spectral quadratic-form bounds
$\lambda_{\min}(M) \|v\|_2^2 \le v^T M v \le \lambda_{\max}(M) \|v\|_2^2$ for a positive-definite
symmetric matrix $M$. -/
theorem posDef_quad_bounds {k : ℕ} [Nonempty (Fin k)] {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) (v : Fin k → ℝ) :
    minPosDefEigenvalue hM * dotProduct v v ≤ dotProduct v (M *ᵥ v) ∧
      dotProduct v (M *ᵥ v) ≤ maxPosDefEigenvalue hM * dotProduct v v := by
  let lmin := minPosDefEigenvalue hM
  let lmax := maxPosDefEigenvalue hM
  have hlmin : 0 < lmin := minPosDefEigenvalue_pos hM
  have hlow : (1 : Matrix (Fin k) (Fin k) ℝ) ≤ lmin⁻¹ • M :=
    (one_le_smul_posDef_iff hM lmin⁻¹).mpr (by rw [inv_mul_cancel₀ hlmin.ne'])
  have hup : (1 : ℝ) • M ≤ lmax • (1 : Matrix (Fin k) (Fin k) ℝ) :=
    (smul_posDef_le_smul_one_iff_of_nonneg hM zero_le_one lmax).mpr (by simp [lmax])
  rw [one_smul] at hup
  have hpsd1 := (Matrix.le_iff.mp hlow).dotProduct_mulVec_nonneg v
  have hpsd2 := (Matrix.le_iff.mp hup).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd1 hpsd2
  have hmul := mul_le_mul_of_nonneg_left hpsd1 hlmin.le
  have hc : lmin * (lmin⁻¹ * dotProduct v (M *ᵥ v)) = dotProduct v (M *ᵥ v) := by
    rw [← mul_assoc, mul_inv_cancel₀ hlmin.ne', one_mul]
  exact ⟨by linarith, by linarith⟩

private lemma posDef_of_entry_perturbation {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ (Δ' : Matrix (Fin k) (Fin k) ℝ), Δ'.IsSymm →
      (∀ i j, |Δ' i j| < δ) → (M + Δ').PosDef) := by
  by_cases hk : k = 0
  · subst hk
    exact ⟨1, one_pos, fun Δ' hΔ' _ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
      (hM.isHermitian.add (Matrix.isHermitian_iff_isSymm.mpr hΔ'))
      fun v hv ↦ False.elim (hv (Subsingleton.elim _ _))⟩
  · let _hNe : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
    let lam := minPosDefEigenvalue hM
    have hlam : 0 < lam := minPosDefEigenvalue_pos hM
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    refine ⟨lam / (2 * (k : ℝ)), div_pos hlam (by positivity), fun Δ' hΔ' hbound ↦ ?_⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (hM.isHermitian.add (Matrix.isHermitian_iff_isSymm.mpr hΔ')) fun v hv ↦ ?_
    simp only [star_trivial, Matrix.add_mulVec, dotProduct_add]
    have hv_pos : 0 < dotProduct v v := lt_of_le_of_ne
      (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (v r))
      (Ne.symm fun h0 ↦ hv (dotProduct_self_eq_zero.mp h0))
    have hpert := abs_dotProduct_mulVec_le_card_mul_entry Δ'
      (div_nonneg hlam.le (by positivity)) (fun i j ↦ (hbound i j).le) v
    have hprod : (k : ℝ) * (lam / (2 * (k : ℝ))) = lam / 2 := by field_simp
    rw [hprod] at hpert
    linarith [(posDef_quad_bounds hM v).1, (abs_le.mp hpert).1, mul_pos hlam hv_pos]

/-- The positive-definite parameter cone `posDefParamCone p m` is open in Euclidean parameter
space. -/
theorem isOpen_posDefParamCone (p m : ℕ) : IsOpen (posDefParamCone p m) := by
  rw [Metric.isOpen_iff]
  intro θ ⟨hQ, hR⟩
  obtain ⟨δQ, hδQ, hQ_pert⟩ := posDef_of_entry_perturbation hQ
  obtain ⟨δR, hδR, hR_pert⟩ := posDef_of_entry_perturbation hR
  refine ⟨min δQ δR, lt_min hδQ hδR, fun η hη ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hη
  have hQη : symmQOfParam η.ofLp = symmQOfParam θ.ofLp + symmQOfParam (η - θ).ofLp := by
    rw [← symmQOfParam_add]; congr 1; ext x; simp
  have hRη : symmROfParam η.ofLp = symmROfParam θ.ofLp + symmROfParam (η - θ).ofLp := by
    rw [← symmROfParam_add]; congr 1; ext x; simp
  rw [mem_posDefParamCone_iff, hQη, hRη]
  exact ⟨hQ_pert _ (isSymm_symmQOfParam _) fun i j ↦
      (abs_symmQOfParam_le_norm (η - θ) i j).trans_lt (hη.trans_le (min_le_left _ _)),
    hR_pert _ (isSymm_symmROfParam _) fun i j ↦
      (abs_symmROfParam_le_norm (η - θ) i j).trans_lt (hη.trans_le (min_le_right _ _))⟩

/-- Quadratic-form characterization of Loewner interval bounds $a I \preceq M \preceq b I$ for a
symmetric matrix $M$. -/
theorem loewner_iff_dotProduct {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsSymm)
    (a b : ℝ) :
    (a • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M ↔
      ∀ v : Fin k → ℝ, a * dotProduct v v ≤ dotProduct v (M *ᵥ v)) ∧
    (M ≤ b • (1 : Matrix (Fin k) (Fin k) ℝ) ↔
      ∀ v : Fin k → ℝ, dotProduct v (M *ᵥ v) ≤ b * dotProduct v v) := by
  have hMh := Matrix.isHermitian_iff_isSymm.mpr hM
  constructor
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    simp only [hMh.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all a)), true_and,
      star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    simp only [(Matrix.isHermitian_one.smul (IsSelfAdjoint.all b)).sub hMh, true_and,
      star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]

private lemma loewner_interval_of_margin {k : ℕ} {M Δ : Matrix (Fin k) (Fin k) ℝ}
    {ε_low ε_high c : ℝ} (hM : M.IsSymm) (hΔ : Δ.IsSymm) (hc : 0 ≤ c)
    (hlow : (ε_low + c) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M)
    (hhigh : M ≤ (ε_high - c) • (1 : Matrix (Fin k) (Fin k) ℝ))
    (hentry : ∀ i j, |Δ i j| ≤ c / ((k : ℝ) + 1)) :
    ε_low • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M + Δ ∧
      M + Δ ≤ ε_high • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_bound : (k : ℝ) * (c / ((k : ℝ) + 1)) ≤ c := by
    rw [← mul_div_assoc, div_le_iff₀ hk1]; nlinarith
  obtain ⟨hl_iff, hu_iff⟩ := loewner_iff_dotProduct (hM.add hΔ) ε_low ε_high
  obtain ⟨hl0_iff, hu0_iff⟩ := loewner_iff_dotProduct hM (ε_low + c) (ε_high - c)
  rw [hl_iff, hu_iff]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩ <;>
  · have hkp : |dotProduct v (Δ *ᵥ v)| ≤ c * dotProduct v v :=
      (abs_dotProduct_mulVec_le_card_mul_entry Δ (div_nonneg hc hk1.le) hentry v).trans
        (mul_le_mul_of_nonneg_right hk_bound (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (v r)))
    simp only [Matrix.add_mulVec, dotProduct_add]
    linarith [hl0_iff.mp hlow v, hu0_iff.mp hhigh v, (abs_le.mp hkp).1, (abs_le.mp hkp).2]

private lemma margin_of_strict_eigenvalues {k : ℕ} [Nonempty (Fin k)]
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) {ε_low ε_high c : ℝ}
    (hc1 : c ≤ minPosDefEigenvalue hM - ε_low) (hc2 : c ≤ ε_high - maxPosDefEigenvalue hM) :
    (ε_low + c) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M ∧
      M ≤ (ε_high - c) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  obtain ⟨hl, hu⟩ := loewner_iff_dotProduct (Matrix.isHermitian_iff_isSymm.mp hM.1)
    (ε_low + c) (ε_high - c)
  rw [hl, hu]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩ <;>
  · have hv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (v r)
    nlinarith [(posDef_quad_bounds hM v).1, (posDef_quad_bounds hM v).2]

/-- If a parameter $\theta$ satisfies strict eigenvalue bounds $\underline{\varepsilon} <
\lambda_{\min}(Q(\theta))$, $\lambda_{\max}(Q(\theta)) < \bar{\varepsilon}$,
$\underline{\varepsilon} < \lambda_{\min}(R(\theta))$, and $\lambda_{\max}(R(\theta)) <
\bar{\varepsilon}$, then a positive-radius open ball around $\theta$ lies inside `bilevelParamSet`.
-/
theorem ball_subset_bilevelParamSet_of_strict_bounds {p m : ℕ} [Nonempty (Fin p)] [Nonempty (Fin m)]
    {ε_low ε_high : ℝ}
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hQ : (symmQOfParam θ.ofLp).PosDef) (hR : (symmROfParam θ.ofLp).PosDef)
    (hQ_low : ε_low < minPosDefEigenvalue hQ) (hQ_high : maxPosDefEigenvalue hQ < ε_high)
    (hR_low : ε_low < minPosDefEigenvalue hR) (hR_high : maxPosDefEigenvalue hR < ε_high) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball θ δ ⊆ bilevelParamSet p m ε_low ε_high := by
  let c := min (min (minPosDefEigenvalue hQ - ε_low) (ε_high - maxPosDefEigenvalue hQ))
    (min (minPosDefEigenvalue hR - ε_low) (ε_high - maxPosDefEigenvalue hR))
  have hc_pos : 0 < c := lt_min (lt_min (sub_pos.mpr hQ_low) (sub_pos.mpr hQ_high))
    (lt_min (sub_pos.mpr hR_low) (sub_pos.mpr hR_high))
  obtain ⟨hQl, hQu⟩ := margin_of_strict_eigenvalues hQ
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hRl, hRu⟩ := margin_of_strict_eigenvalues hR
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min (c / ((p : ℝ) + 1)) (c / ((m : ℝ) + 1)),
    lt_min (div_pos hc_pos (by positivity)) (div_pos hc_pos (by positivity)), fun η hη ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hη
  have hQη : symmQOfParam η.ofLp = symmQOfParam θ.ofLp + symmQOfParam (η - θ).ofLp := by
    rw [← symmQOfParam_add]; congr 1; ext x; simp
  have hRη : symmROfParam η.ofLp = symmROfParam θ.ofLp + symmROfParam (η - θ).ofLp := by
    rw [← symmROfParam_add]; congr 1; ext x; simp
  obtain ⟨hq1, hq2⟩ := loewner_interval_of_margin (isSymm_symmQOfParam _) (isSymm_symmQOfParam _)
    hc_pos.le hQl hQu fun i j ↦
      (abs_symmQOfParam_le_norm (η - θ) i j).trans (hη.le.trans (min_le_left _ _))
  obtain ⟨hr1, hr2⟩ := loewner_interval_of_margin (isSymm_symmROfParam _) (isSymm_symmROfParam _)
    hc_pos.le hRl hRu fun i j ↦
      (abs_symmROfParam_le_norm (η - θ) i j).trans (hη.le.trans (min_le_right _ _))
  rw [mem_bilevelParamSet_iff, hQη, hRη]
  exact ⟨hq1, hq2, hr1, hr2⟩

/-- Whenever $\underline{\varepsilon} < \bar{\varepsilon}$, the midpoint identity parameter
$\frac{\underline{\varepsilon} + \bar{\varepsilon}}{2}\,\mathrm{col}(\mathrm{vech}(I_p),
\mathrm{vech}(I_m))$ admits an open Euclidean ball contained in `bilevelParamSet p m ε_low ε_high`.
-/
theorem ball_subset_bilevelParamSet_midpoint {p m : ℕ} {ε_low ε_high : ℝ} (hlt : ε_low < ε_high) :
    ∃ δ : ℝ, 0 < δ ∧
      Metric.ball (WithLp.toLp 2 (((ε_low + ε_high) / 2) •
        weightVech (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ))) δ ⊆
        bilevelParamSet p m ε_low ε_high := by
  let mid := (ε_low + ε_high) / 2
  let c := (ε_high - ε_low) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let θ₀ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :=
    WithLp.toLp 2 (mid • weightVech (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ))
  have hQ₀ : symmQOfParam θ₀.ofLp = mid • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    change symmQOfParam (mid • weightVech 1 1) = _
    rw [symmQOfParam_smul, symmQOfParam_weightVech Matrix.isSymm_one]
  have hR₀ : symmROfParam θ₀.ofLp = mid • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    change symmROfParam (mid • weightVech 1 1) = _
    rw [symmROfParam_smul, symmROfParam_weightVech _ Matrix.isSymm_one]
  have hlow_eq : ε_low + c = mid := by dsimp [c, mid]; ring
  have hhigh_eq : ε_high - c = mid := by dsimp [c, mid]; ring
  refine ⟨min (c / ((p : ℝ) + 1)) (c / ((m : ℝ) + 1)),
    lt_min (div_pos hc_pos (by positivity)) (div_pos hc_pos (by positivity)), fun η hη ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hη
  have hQη : symmQOfParam η.ofLp = symmQOfParam θ₀.ofLp + symmQOfParam (η - θ₀).ofLp := by
    rw [← symmQOfParam_add]; congr 1; ext x; simp
  have hRη : symmROfParam η.ofLp = symmROfParam θ₀.ofLp + symmROfParam (η - θ₀).ofLp := by
    rw [← symmROfParam_add]; congr 1; ext x; simp
  obtain ⟨hq1, hq2⟩ := loewner_interval_of_margin (isSymm_symmQOfParam _) (isSymm_symmQOfParam _)
    hc_pos.le (by rw [hlow_eq, hQ₀]) (by rw [hhigh_eq, hQ₀]) fun i j ↦
      (abs_symmQOfParam_le_norm (η - θ₀) i j).trans (hη.le.trans (min_le_left _ _))
  obtain ⟨hr1, hr2⟩ := loewner_interval_of_margin (isSymm_symmROfParam _) (isSymm_symmROfParam _)
    hc_pos.le (by rw [hlow_eq, hR₀]) (by rw [hhigh_eq, hR₀]) fun i j ↦
      (abs_symmROfParam_le_norm (η - θ₀) i j).trans (hη.le.trans (min_le_right _ _))
  rw [mem_bilevelParamSet_iff, hQη, hRη]
  exact ⟨hq1, hq2, hr1, hr2⟩

private lemma smul_one_le_smul_one_of_le (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ b • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)

/-- Nonemptiness of `bilevelParamSet p m ε_low ε_high` whenever $\underline{\varepsilon} \le
\bar{\varepsilon}$. -/
theorem bilevelParamSet_nonempty {p m : ℕ} {ε_low ε_high : ℝ} (hle : ε_low ≤ ε_high) :
    (bilevelParamSet p m ε_low ε_high).Nonempty := by
  refine ⟨WithLp.toLp 2 (weightVech (ε_low • (1 : Matrix (Fin p) (Fin p) ℝ))
    (ε_low • (1 : Matrix (Fin m) (Fin m) ℝ))), ?_⟩
  rw [mem_bilevelParamSet_iff]
  change ε_low • 1 ≤ symmQOfParam (weightVech _ _) ∧ _ ∧ _ ∧ _
  rw [symmQOfParam_weightVech (Matrix.isSymm_one.smul ε_low),
    symmROfParam_weightVech _ (Matrix.isSymm_one.smul ε_low)]
  exact ⟨le_rfl, smul_one_le_smul_one_of_le p hle, le_rfl, smul_one_le_smul_one_of_le m hle⟩

/-- Convexity of the bounded positive-definite parameter set `bilevelParamSet`. -/
theorem convex_bilevelParamSet (p m : ℕ) (ε_low ε_high : ℝ) :
    Convex ℝ (bilevelParamSet p m ε_low ε_high) := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  rw [mem_bilevelParamSet_iff] at h₁ h₂ ⊢
  have hQ_comb : symmQOfParam (a • θ₁ + b • θ₂).ofLp =
      a • symmQOfParam θ₁.ofLp + b • symmQOfParam θ₂.ofLp := by
    change symmQOfParam (a • θ₁.ofLp + b • θ₂.ofLp) = _
    rw [symmQOfParam_add, symmQOfParam_smul, symmQOfParam_smul]
  have hR_comb : symmROfParam (a • θ₁ + b • θ₂).ofLp =
      a • symmROfParam θ₁.ofLp + b • symmROfParam θ₂.ofLp := by
    change symmROfParam (a • θ₁.ofLp + b • θ₂.ofLp) = _
    rw [symmROfParam_add, symmROfParam_smul, symmROfParam_smul]
  rw [hQ_comb, hR_comb]
  have h1 : ∀ (k : ℕ) (c : ℝ) (M₁ M₂ : Matrix (Fin k) (Fin k) ℝ),
      (a • M₁ + b • M₂) - c • (1 : Matrix (Fin k) (Fin k) ℝ) =
        a • (M₁ - c • 1) + b • (M₂ - c • 1) := fun k c M₁ M₂ ↦ by
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [congrArg (· * (c * (1 : Matrix (Fin k) (Fin k) ℝ) r s)) hab]
  have h2 : ∀ (k : ℕ) (c : ℝ) (M₁ M₂ : Matrix (Fin k) (Fin k) ℝ),
      c • (1 : Matrix (Fin k) (Fin k) ℝ) - (a • M₁ + b • M₂) =
        a • (c • 1 - M₁) + b • (c • 1 - M₂) := fun k c M₁ M₂ ↦ by
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [congrArg (· * (c * (1 : Matrix (Fin k) (Fin k) ℝ) r s)) hab]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.le_iff, h1]; exact ((Matrix.le_iff.mp h₁.1).smul ha).add
      ((Matrix.le_iff.mp h₂.1).smul hb)
  · rw [Matrix.le_iff, h2]; exact ((Matrix.le_iff.mp h₁.2.1).smul ha).add
      ((Matrix.le_iff.mp h₂.2.1).smul hb)
  · rw [Matrix.le_iff, h1]; exact ((Matrix.le_iff.mp h₁.2.2.1).smul ha).add
      ((Matrix.le_iff.mp h₂.2.2.1).smul hb)
  · rw [Matrix.le_iff, h2]; exact ((Matrix.le_iff.mp h₁.2.2.2).smul ha).add
      ((Matrix.le_iff.mp h₂.2.2.2).smul hb)

/-- Closedness of `bilevelParamSet` in Euclidean parameter space. -/
theorem isClosed_bilevelParamSet (p m : ℕ) (ε_low ε_high : ℝ) :
    IsClosed (bilevelParamSet p m ε_low ε_high) := by
  have hcontQ : ∀ v : Fin p → ℝ,
      Continuous (fun θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) ↦
        dotProduct v (symmQOfParam θ.ofLp *ᵥ v)) := fun v ↦ by
    let f : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) →ₗ[ℝ] ℝ :=
      { toFun := fun θ ↦ dotProduct v (symmQOfParam θ.ofLp *ᵥ v)
        map_add' := fun x y ↦ by
          change dotProduct v (symmQOfParam (x.ofLp + y.ofLp) *ᵥ v) = _
          rw [symmQOfParam_add, Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c x ↦ by
          change dotProduct v (symmQOfParam (c • x.ofLp) *ᵥ v) = _
          rw [symmQOfParam_smul, Matrix.smul_mulVec, dotProduct_smul]; rfl }
    exact f.continuous_of_finiteDimensional
  have hcontR : ∀ v : Fin m → ℝ,
      Continuous (fun θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) ↦
        dotProduct v (symmROfParam θ.ofLp *ᵥ v)) := fun v ↦ by
    let f : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) →ₗ[ℝ] ℝ :=
      { toFun := fun θ ↦ dotProduct v (symmROfParam θ.ofLp *ᵥ v)
        map_add' := fun x y ↦ by
          change dotProduct v (symmROfParam (x.ofLp + y.ofLp) *ᵥ v) = _
          rw [symmROfParam_add, Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c x ↦ by
          change dotProduct v (symmROfParam (c • x.ofLp) *ᵥ v) = _
          rw [symmROfParam_smul, Matrix.smul_mulVec, dotProduct_smul]; rfl }
    exact f.continuous_of_finiteDimensional
  have heq : bilevelParamSet p m ε_low ε_high =
      (⋂ v : Fin p → ℝ, {θ | ε_low * dotProduct v v ≤ dotProduct v (symmQOfParam θ.ofLp *ᵥ v)}) ∩
      (⋂ v : Fin p → ℝ, {θ | dotProduct v (symmQOfParam θ.ofLp *ᵥ v) ≤ ε_high * dotProduct v v}) ∩
      (⋂ v : Fin m → ℝ, {θ | ε_low * dotProduct v v ≤ dotProduct v (symmROfParam θ.ofLp *ᵥ v)}) ∩
      (⋂ v : Fin m → ℝ, {θ | dotProduct v (symmROfParam θ.ofLp *ᵥ v) ≤ ε_high * dotProduct v v}) :=
    by
    ext θ
    simp only [mem_bilevelParamSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    obtain ⟨hq1, hq2⟩ := loewner_iff_dotProduct (isSymm_symmQOfParam θ.ofLp) ε_low ε_high
    obtain ⟨hr1, hr2⟩ := loewner_iff_dotProduct (isSymm_symmROfParam θ.ofLp) ε_low ε_high
    rw [hq1, hq2, hr1, hr2, and_assoc, and_assoc]
  rw [heq]
  exact (((isClosed_iInter fun v ↦ isClosed_le continuous_const (hcontQ v)).inter
      (isClosed_iInter fun v ↦ isClosed_le (hcontQ v) continuous_const)).inter
    (isClosed_iInter fun v ↦ isClosed_le continuous_const (hcontR v))).inter
    (isClosed_iInter fun v ↦ isClosed_le (hcontR v) continuous_const)

private lemma abs_entry_le_of_loewner_interval {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {ε_low ε_high : ℝ} (hM : M.IsSymm)
    (hlow : ε_low • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M)
    (hhigh : M ≤ ε_high • (1 : Matrix (Fin k) (Fin k) ℝ)) (i j : Fin k) :
    |M i j| ≤ max |ε_low| |ε_high| + |ε_high - ε_low| := by
  obtain ⟨hl_iff, hu_iff⟩ := loewner_iff_dotProduct hM ε_low ε_high
  have hdiag : ∀ r : Fin k, ε_low ≤ M r r ∧ M r r ≤ ε_high := fun r ↦ by
    let er : Fin k → ℝ := Pi.single r 1
    have her : dotProduct er er = 1 := by simp [er]
    have hMr : dotProduct er (M *ᵥ er) = M r r := by
      simp [er, Matrix.mulVec_single, Matrix.col_apply]
    exact ⟨by simpa [her, hMr] using hl_iff.mp hlow er,
      by simpa [her, hMr] using hu_iff.mp hhigh er⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨hl, hu⟩ := hdiag i
    have habs : |M i i| ≤ max |ε_low| |ε_high| := abs_le.mpr
      ⟨by linarith [neg_abs_le ε_low, le_max_left |ε_low| |ε_high|],
       hu.trans ((le_abs_self ε_high).trans (le_max_right |ε_low| |ε_high|))⟩
    linarith [abs_nonneg (ε_high - ε_low)]
  · let u : Fin k → ℝ := Pi.single i 1 + Pi.single j 1
    have hu_norm : dotProduct u u = 2 := by
      simp [u, dotProduct_add, hij, Ne.symm hij]; norm_num
    have hu_quad : dotProduct u (M *ᵥ u) = M i i + M j j + 2 * M i j := by
      simp only [u, Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single,
        MulOpposite.op_one, one_smul, single_dotProduct, Matrix.col_apply, one_mul]
      rw [hM.apply j i]; ring
    have hbu := hl_iff.mp hlow u
    have huu := hu_iff.mp hhigh u
    rw [hu_norm, hu_quad] at hbu huu
    obtain ⟨hli, hui⟩ := hdiag i
    obtain ⟨hlj, huj⟩ := hdiag j
    have habs : |M i j| ≤ |ε_high - ε_low| := abs_le.mpr
      ⟨by linarith [le_abs_self (ε_high - ε_low)], by linarith [le_abs_self (ε_high - ε_low)]⟩
    linarith [le_max_left |ε_low| |ε_high|, abs_nonneg ε_low]

/-- Compactness of the bounded positive-definite parameter set `bilevelParamSet`. -/
theorem isCompact_bilevelParamSet (p m : ℕ) (ε_low ε_high : ℝ) :
    IsCompact (bilevelParamSet p m ε_low ε_high) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_bilevelParamSet p m ε_low ε_high) ?_
  let B : ℝ := max |ε_low| |ε_high| + |ε_high - ε_low|
  have hB_nn : 0 ≤ B := add_nonneg (le_max_of_le_left (abs_nonneg _)) (abs_nonneg _)
  let R : ℝ := Real.sqrt (Fintype.card (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) : ℝ) * B
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, fun θ hθ ↦ ?_⟩
  rw [mem_bilevelParamSet_iff] at hθ
  have hcoord : ∀ idx : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m, |θ.ofLp idx| ≤ B := by
    rintro (ij | ij)
    · have hval : symmQOfParam θ.ofLp ij.1.1 ij.1.2 = θ.ofLp (Sum.inl ij) := by
        simp [symmQOfParam_apply, symmOfVech_apply, ij.2]
      rw [← hval]
      exact abs_entry_le_of_loewner_interval (isSymm_symmQOfParam _) hθ.1 hθ.2.1 _ _
    · have hval : symmROfParam θ.ofLp ij.1.1 ij.1.2 = θ.ofLp (Sum.inr ij) := by
        simp [symmROfParam_apply, symmOfVech_apply, ij.2]
      rw [← hval]
      exact abs_entry_le_of_loewner_interval (isSymm_symmROfParam _) hθ.2.2.1 hθ.2.2.2 _ _
  have hsq : ‖θ‖ ^ 2 ≤ R ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    dsimp [R]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ idx, ‖θ.ofLp idx‖ ^ 2
        ≤ ∑ _idx : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m, B ^ 2 := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord idx) 2
      _ = (Fintype.card (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) : ℝ) * B ^ 2 := by
          simp
  exact (sq_le_sq₀ (norm_nonneg θ) (mul_nonneg (Real.sqrt_nonneg _) hB_nn)).mp hsq

/-- Firm nonexpansiveness of the Euclidean metric projection onto `bilevelParamSet`. -/
theorem metricProj_bilevelParamSet_firmlyNonexpansive (p m : ℕ) (ε_low ε_high : ℝ)
    (x y : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    ‖Optimization.metricProj (bilevelParamSet p m ε_low ε_high) x -
      Optimization.metricProj (bilevelParamSet p m ε_low ε_high) y‖ ^ 2 ≤
      ⟪x - y, Optimization.metricProj (bilevelParamSet p m ε_low ε_high) x -
        Optimization.metricProj (bilevelParamSet p m ε_low ε_high) y⟫_ℝ :=
  Optimization.norm_metricProj_sub_sq_le_inner (bilevelParamSet p m ε_low ε_high) x y

end Papers.arxiv_2409_10884
