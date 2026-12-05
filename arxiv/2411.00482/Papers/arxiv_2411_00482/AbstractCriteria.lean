module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Brojatsch, Bastian Harrach, "On the
   required number of electrodes for uniqueness and convex reformulation in an inverse
   coefficient problem", arXiv:2411.00482, https://arxiv.org/abs/2411.00482, DOI:
   https://doi.org/10.1088/1361-6420/ae1055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00482.LoewnerCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Abstract Monotonicity and Loewner-Convexity Criteria for Shunt Electrode Reconstruction

Building on `LoewnerCalculus`, this module develops pointwise and finite-grid directional criteria
for Fréchet derivative injectivity, inverse Lipschitz stability, converse monotonicity, and
noiseless/noisy convex semidefinite reconstruction for maps
`F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ` on parameter boxes `[a, b]^n ⊆ ℝ^n_+`
(`arXiv:2411.00482`).

## Main declarations

* Basis domination and pointwise directional stability:
  `exists_unit_norm_le_negStdBasis_sub_stdBasis`, `pointwiseStabilityConst`,
  `pointwiseStabilityConst_le`, `pointwiseStabilityConst_pos_iff`,
  `pointwiseStabilityConst_mono_left`, `lem11_a_pointwise`, `lem11_a_box`, `lem11_b`.
* Parameter-shifting and finite-grid transfer:
  `lemma2_eval`, `lemma2`, `coro2_single`, `gridMinMaxEig`, `gridMinMaxEig_le`,
  `gridMinMaxEig_pos_iff`, `coro2`, `uniqStepBound_sufficient`, `convexStepBound_sufficient`.
* Abstract uniqueness, Lipschitz stability, converse monotonicity, and convex reformulation:
  `uniqStabilityConst`, `uniqshunt2`, `uniqshunt2_injective_fderiv`,
  `uniqshunt2_lipschitz_stability`, `maxCoordDiff`, `convexStabilityConst`,
  `convex_criterion_uniqshunt2`, `converse_monotonicity_estimate`,
  `converse_monotonicity_on_box`, `mainsemidefishunt_a`, `mainsemidefishunt_b`.

## Source correspondence

`requirednumberofelectrodes.tex` (`arXiv:2411.00482`), lines 289–534:
* `\label{uniqshunt}` & `\label{criterion1}` (lines 289–309): `uniqStabilityConst`.
* `\label{mainsemidefishunt}`, & `\label{semidefiniteform}` (lines 329–362):
  `convexStabilityConst`, `converse_monotonicity_estimate`, `converse_monotonicity_on_box`,
  `mainsemidefishunt_a`, `mainsemidefishunt_b`.
* `\label{lem11}` & `\label{lemeq}` (lines 389–425): `pointwiseStabilityConst`,
  `lem11_a_pointwise`, `lem11_a_box`, `lem11_b`.
* `\label{lemma2}` (lines 441–482): `lemma2_eval`, `lemma2`.
* `\label{coro2}` (lines 484–502): `coro2_single`, `gridMinMaxEig`, `coro2`.
* `Remark` (lines 504–508): `uniqStepBound_sufficient`, `convexStepBound_sufficient`.
* `\label{uniqshunt2}` (lines 510–533): `uniqshunt2`, `uniqshunt2_injective_fderiv`,
  `uniqshunt2_lipschitz_stability`, `convex_criterion_uniqshunt2`.

## Formalization Notes

* **Step-bound constant in `\label{mainsemidefishunt}` (line 334) and `Remark` (line 507)**:
  Solving `a + K (a / (4C)) ≥ b + a / (4C)` at `C = n - 1` gives `K ≥ ⌈4(n - 1)b / a⌉ - 4n + 5`
  (`convexStepBound_sufficient`). Lines 334 and 507 write `- 4n - 3` (off by `8`).
* **Quantifier scope on `x` in `\label{lem11}(a)` (lines 392–397)**:
  Line 392 assumes the directional condition at one `x ∈ ℝ^n_+` while line 394 quantifies over
  `x ∈ [a, b]^n`; both `lem11_a_pointwise` and `lem11_a_box` are formalized.
* **Subscript typo in `\label{mainsemidefishunt}(b)` (line 356)**:
  Line 356 writes `d_k` in `min_{j, k} λ_max(F'(z_{j, k}) d_k)`; directions are indexed by `j`,
  so this is `d_j` (`convexStabilityConst`).
* **Intermediate proof typo in `\label{lemma2}` (line 461)**:
  Line 461 writes `(n - 1)` for `C` before restoring `C` on line 462; `lemma2` holds for `C > 0`.
-/

public section

namespace Papers.arxiv_2411_00482

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Pointwise and Finite-Grid Criteria, Uniqueness, and Convex Reformulation -/

section AbstractCriteria

private lemma loewner_smul_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (h : A ≤ B) {c : ℝ} (hc : 0 ≤ c) : c • A ≤ c • B := by
  have hpsd : (B - A).PosSemidef := Matrix.le_iff.mp h
  have hpsd' : (c • B - c • A).PosSemidef := by
    rw [← smul_sub]
    exact hpsd.smul hc
  exact Matrix.le_iff.mpr hpsd'

/-- For any nonzero vector `d : Fin n → ℝ`, either `‖d‖⁻¹ • d ≤ e'_j - e_j` or
`-(‖d‖⁻¹ • d) ≤ e'_j - e_j` for some coordinate index `j : Fin n`. -/
theorem exists_unit_norm_le_negStdBasis_sub_stdBasis {n : ℕ} {d : Fin n → ℝ} (hd : d ≠ 0) :
    ∃ j : Fin n, ‖d‖⁻¹ • d ≤ negStdBasis n j - stdBasis n j ∨
      -(‖d‖⁻¹ • d) ≤ negStdBasis n j - stdBasis n j := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0; exact hd (funext fun i ↦ Fin.elim0 i)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i : Fin n ↦ ‖d i‖₊)
  have hj_norm : ‖d j‖ = ‖d‖ := by rw [Pi.norm_def, hj]; rfl
  have hj_abs : |d j| = ‖d‖ := by simpa only [Real.norm_eq_abs] using hj_norm
  have hbound : ∀ i : Fin n, |(‖d‖⁻¹ • d) i| ≤ 1 := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    have hle : |d i| ≤ ‖d‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i
    calc ‖d‖⁻¹ * |d i| ≤ ‖d‖⁻¹ * ‖d‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnorm_pos.le)
      _ = 1 := inv_mul_cancel₀ hnorm_pos.ne'
  refine ⟨j, ?_⟩
  rcases abs_eq hnorm_pos.le |>.mp hj_abs with hpos | hneg
  · refine Or.inr fun i ↦ ?_
    rw [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [negStdBasis_self, stdBasis_self, hpos, inv_mul_cancel₀ hnorm_pos.ne']; linarith
    · rw [negStdBasis_ne hij, stdBasis_ne hij, sub_zero]
      have hi := abs_le.mp (hbound i)
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      linarith [hi.1]
  · refine Or.inl fun i ↦ ?_
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [negStdBasis_self, stdBasis_self, hneg, mul_neg, inv_mul_cancel₀ hnorm_pos.ne']
      linarith
    · rw [negStdBasis_ne hij, stdBasis_ne hij, sub_zero]
      have hi := abs_le.mp (hbound i)
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact hi.2

private lemma exists_unit_norm_le_scaled {n : ℕ} {d : Fin n → ℝ} (hd : d ≠ 0)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ j : Fin n, ‖d‖⁻¹ • d ≤ C • negStdBasis n j - stdBasis n j ∨
      -(‖d‖⁻¹ • d) ≤ C • negStdBasis n j - stdBasis n j := by
  obtain ⟨j, hj | hj⟩ := exists_unit_norm_le_negStdBasis_sub_stdBasis hd
  · refine ⟨j, Or.inl fun i ↦ (hj i).trans ?_⟩
    have hnn := negStdBasis_nonneg j i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hnn ⊢
    nlinarith
  · refine ⟨j, Or.inr fun i ↦ (hj i).trans ?_⟩
    have hnn := negStdBasis_nonneg j i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hnn ⊢
    nlinarith

/-- Pointwise directional stability constant `λ_x(C) = min_{j} λ_max(F'(x)(C e'_j - e_j))`. -/
noncomputable def pointwiseStabilityConst {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) (C : ℝ) : ℝ :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin n ↦
    symmMaxEigenvalue hm (isSymm_fderiv_of_isSymmOn (isOpen_posOrthant n) hF_symm hx
      (C • negStdBasis n j - stdBasis n j))

theorem pointwiseStabilityConst_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) (C : ℝ) :
    pointwiseStabilityConst hn hm hF_symm hx C =
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin n ↦
        symmMaxEigenvalue hm (isSymm_fderiv_of_isSymmOn (isOpen_posOrthant n) hF_symm hx
          (C • negStdBasis n j - stdBasis n j)) := by rfl

/-- The pointwise stability constant is at most each coordinate directional eigenvalue. -/
theorem pointwiseStabilityConst_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) (C : ℝ) (j : Fin n) :
    pointwiseStabilityConst hn hm hF_symm hx C ≤
      symmMaxEigenvalue hm (isSymm_fderiv_of_isSymmOn (isOpen_posOrthant n) hF_symm hx
        (C • negStdBasis n j - stdBasis n j)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.inf'_le _ (Finset.mem_univ j)

theorem pointwiseStabilityConst_pos_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) (C : ℝ) :
    0 < pointwiseStabilityConst hn hm hF_symm hx C ↔
      ∀ j : Fin n, ¬ (fderiv ℝ F x (C • negStdBasis n j - stdBasis n j) ≤ 0) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [pointwiseStabilityConst, Finset.lt_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun j ↦ (not_le_zero_iff_symmMaxEigenvalue_pos hm _).symm

/-- Monotonicity of `pointwiseStabilityConst` in `C` when `F` is Loewner-antitone. -/
theorem pointwiseStabilityConst_mono_left {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) {x : Fin n → ℝ} (hx : x ∈ posOrthant n)
    {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    pointwiseStabilityConst hn hm hF_symm hx C₂ ≤ pointwiseStabilityConst hn hm hF_symm hx C₁ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [pointwiseStabilityConst_def hn hm hF_symm hx C₁]
  apply Finset.le_inf'
  intro j _
  refine (pointwiseStabilityConst_le hn hm hF_symm hx C₂ j).trans ?_
  refine symmMaxEigenvalue_le_of_le hm _ _ ?_
  refine fderiv_le_fderiv_of_isLoewnerAntitoneOn (isOpen_posOrthant n) hF_symm hF_anti hx ?_
  intro i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right hC (negStdBasis_nonneg j i)) _

/-- **Pointwise derivative injectivity and quantitative bound**: for a symmetric Loewner-antitone
map `F` on `ℝ^n_+` and `x ∈ ℝ^n_+`, if `F'(x)(e'_j - e_j) ⋠ 0` for all `j`, then `0 < λ_x`,
`F'(x)` is injective, and `λ_x * ‖d‖ ≤ ‖F'(x) d‖` for every `d : Fin n → ℝ`. -/
theorem lem11_a_pointwise {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_symm : IsSymmOn (posOrthant n) F) (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n)
    (hcond : ∀ j : Fin n, ¬ (fderiv ℝ F x (negStdBasis n j - stdBasis n j) ≤ 0)) :
    let lamx := pointwiseStabilityConst (by omega) (by omega) hF_symm hx 1
    0 < lamx ∧ Function.Injective (fderiv ℝ F x) ∧
      ∀ d : Fin n → ℝ, lamx * ‖d‖ ≤ ‖fderiv ℝ F x d‖ := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  intro lamx
  have hlamx_pos : 0 < lamx := by
    rw [pointwiseStabilityConst_pos_iff]
    intro j; simpa using hcond j
  have hdir_norm : ∀ (j : Fin n) (v : Fin n → ℝ),
      v ≤ negStdBasis n j - stdBasis n j → lamx ≤ ‖fderiv ℝ F x v‖ := fun j v hv ↦ by
    have hle := fderiv_le_fderiv_of_isLoewnerAntitoneOn (isOpen_posOrthant n) hF_symm hF_anti hx hv
    have hpt := pointwiseStabilityConst_le hn0 hm0 hF_symm hx 1 j
    simp only [one_smul] at hpt
    have hsym := isSymm_fderiv_of_isSymmOn (isOpen_posOrthant n) hF_symm hx v
    exact (hpt.trans (symmMaxEigenvalue_le_of_le hm0 _ hsym hle)).trans
      (symmMaxEigenvalue_le_l2_opNorm hm0 hsym)
  have hbound : ∀ d : Fin n → ℝ, lamx * ‖d‖ ≤ ‖fderiv ℝ F x d‖ := by
    intro d
    by_cases hd : d = 0
    · subst hd; simp
    have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    obtain ⟨j, hj | hj⟩ := exists_unit_norm_le_negStdBasis_sub_stdBasis hd
    · have hunit := hdir_norm j (‖d‖⁻¹ • d) hj
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)] at hunit
      simpa only [mul_comm] using (le_inv_mul_iff₀ hnorm_pos).mp hunit
    · have hunit := hdir_norm j (-(‖d‖⁻¹ • d)) hj
      rw [map_neg, norm_neg, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)] at hunit
      simpa only [mul_comm] using (le_inv_mul_iff₀ hnorm_pos).mp hunit
  refine ⟨hlamx_pos, ?_, hbound⟩
  rw [injective_iff_map_eq_zero]
  intro d hd
  have hle : lamx * ‖d‖ ≤ 0 := by simpa [hd] using hbound d
  have hnorm0 : ‖d‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hlamx_pos
  exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg d))

/-- **Box-wide derivative injectivity**: when `F'(x)(e'_j - e_j) ⋠ 0` holds for every
`x ∈ [a, b]^n` and `j : Fin n`, `F'(x)` is injective on `[a, b]^n` with explicit stability
constant `λ_x > 0`. -/
theorem lem11_a_box {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_symm : IsSymmOn (posOrthant n) F) (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F)
    (hcond : ∀ x ∈ box n a b, ∀ j : Fin n, ¬ (fderiv ℝ F x (negStdBasis n j - stdBasis n j) ≤ 0)) :
    ∀ (x : Fin n → ℝ) (hx : x ∈ box n a b),
      let hxp := box_subset_posOrthant ha hx
      let lamx := pointwiseStabilityConst (by omega) (by omega) hF_symm hxp 1
      0 < lamx ∧ Function.Injective (fderiv ℝ F x) ∧
        ∀ d : Fin n → ℝ, lamx * ‖d‖ ≤ ‖fderiv ℝ F x d‖ := fun x hx ↦
  lem11_a_pointwise hn hm hF_symm hF_anti (box_subset_posOrthant ha hx) (hcond x hx)

/-- **Two-point Lipschitz stability**: for `x, y ∈ [a, b]^n` satisfying `F'(x)(e'_j - e_j) ⋠ 0`
and `F'(y)(e'_j - e_j) ⋠ 0`, we have `min λ_x λ_y * ‖x - y‖ ≤ ‖F x - F y‖`. -/
theorem lem11_b {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    {x y : Fin n → ℝ} (hx : x ∈ box n a b) (hy : y ∈ box n a b)
    (hcondx : ∀ j : Fin n, ¬ (fderiv ℝ F x (negStdBasis n j - stdBasis n j) ≤ 0))
    (hcondy : ∀ j : Fin n, ¬ (fderiv ℝ F y (negStdBasis n j - stdBasis n j) ≤ 0)) :
    let hxp := box_subset_posOrthant ha hx
    let hyp := box_subset_posOrthant ha hy
    let lamx := pointwiseStabilityConst (by omega) (by omega) hF_symm hxp 1
    let lamy := pointwiseStabilityConst (by omega) (by omega) hF_symm hyp 1
    0 < min lamx lamy ∧ min lamx lamy * ‖x - y‖ ≤ ‖F x - F y‖ := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  intro hxp hyp lamx lamy
  have hlamx_pos : 0 < lamx := (lem11_a_pointwise hn hm hF_symm hF_anti hxp hcondx).1
  have hlamy_pos : 0 < lamy := (lem11_a_pointwise hn hm hF_symm hF_anti hyp hcondy).1
  refine ⟨lt_min hlamx_pos hlamy_pos, ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hd
  have htan := (isLoewnerConvexOn_iff_forall_fderiv_le (isOpen_posOrthant n) (convex_posOrthant n)
    hF_diff hF_symm).mp hF_conv
  have hpair : ∀ {p q : Fin n → ℝ} (hp : p ∈ posOrthant n) (hq : q ∈ posOrthant n)
      (j : Fin n), min lamx lamy ≤ pointwiseStabilityConst hn0 hm0 hF_symm hp 1 →
      0 < ‖q - p‖ → ‖q - p‖⁻¹ • (q - p) ≤ negStdBasis n j - stdBasis n j →
      min lamx lamy * ‖q - p‖ ≤ ‖F q - F p‖ := fun {p q} hp hq j hmin hqp_pos hj ↦ by
    have hstep1 :=
      fderiv_le_fderiv_of_isLoewnerAntitoneOn (isOpen_posOrthant n) hF_symm hF_anti hp hj
    have hstep2 : fderiv ℝ F p (‖q - p‖⁻¹ • (q - p)) ≤ ‖q - p‖⁻¹ • (F q - F p) := by
      rw [map_smul]; exact loewner_smul_le (htan p hp q hq) (inv_nonneg.mpr hqp_pos.le)
    have hsym_rhs : (‖q - p‖⁻¹ • (F q - F p)).IsSymm := ((hF_symm q hq).sub (hF_symm p hp)).smul _
    have hpt := pointwiseStabilityConst_le hn0 hm0 hF_symm hp 1 j
    simp only [one_smul] at hpt
    have hunit : min lamx lamy ≤ ‖‖q - p‖⁻¹ • (F q - F p)‖ :=
      ((hmin.trans hpt).trans (symmMaxEigenvalue_le_of_le hm0 _ hsym_rhs
        (hstep1.trans hstep2))).trans (symmMaxEigenvalue_le_l2_opNorm hm0 hsym_rhs)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqp_pos.le)] at hunit
    simpa only [mul_comm] using (le_inv_mul_iff₀ hqp_pos).mp hunit
  obtain ⟨j, hj | hj⟩ := exists_unit_norm_le_negStdBasis_sub_stdBasis hd
  · exact hpair hyp hxp j (min_le_right lamx lamy) hnorm_pos hj
  · have hneg_unit : -(‖x - y‖⁻¹ • (x - y)) = ‖y - x‖⁻¹ • (y - x) := by
      rw [smul_sub, smul_sub, neg_sub, norm_sub_rev]
    rw [hneg_unit] at hj
    have hres := hpair hxp hyp j (min_le_left lamx lamy) (by rwa [norm_sub_rev]) hj
    simpa only [norm_sub_rev] using hres

/-- Core parameter-shifting inequality for a fixed step offset `δ`: for any `x ∈ [a, b]^n`
(`0 < a`, `0 < C`), `t := x j + a / (2 * C)`, and `0 ≤ δ ≤ a / (4 * C)`,
`F'(z) d_j ≤ F'(x)(C e'_j - e_j)` where `z = (a / 2) e'_j + (t - δ) e_j`. -/
theorem lemma2_eval {n m : ℕ} {a b C : ℝ} (ha : 0 < a) (hC : 0 < C)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    (j : Fin n) {x : Fin n → ℝ} (hx : x ∈ box n a b) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ a / (4 * C)) :
    let t := x j + a / (2 * C)
    let z := (a / 2) • negStdBasis n j + (t - δ) • stdBasis n j
    z ∈ posOrthant n ∧ fderiv ℝ F z (testDir n a b C j) ≤
      fderiv ℝ F x (C • negStdBasis n j - stdBasis n j) := by
  intro t z
  have hz_mem : z ∈ posOrthant n := mem_posOrthant.mpr fun i ↦ by
    by_cases hij : i = j
    · subst hij
      have h1 : 0 < x i := ha.trans_le (mem_box.mp hx i).1
      have h2 : 0 < a / (2 * C) - δ := by
        have hlt : a / (4 * C) < a / (2 * C) :=
          div_lt_div_of_pos_left ha (by positivity) (by linarith)
        linarith
      simp only [z, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, negStdBasis_self, stdBasis_self,
        mul_zero, zero_add, mul_one]
      linarith
    · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, negStdBasis_ne hij,
        stdBasis_ne hij, mul_one, mul_zero, add_zero]
      exact half_pos ha
  have hxp := box_subset_posOrthant ha hx
  have hc_pos : 0 < (2 * C) / a := by positivity
  have hdir1 : C • negStdBasis n j - stdBasis n j ≤ ((2 * C) / a) • (x - z) := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      have hxjz : x i - z i = δ - a / (2 * C) := by
        simp only [z, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, negStdBasis_self, stdBasis_self,
          mul_zero, zero_add, mul_one]
        ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, negStdBasis_self, stdBasis_self,
        mul_zero, zero_sub, hxjz]
      have hcalc : (2 * C) / a * (δ - a / (2 * C)) = (2 * C) / a * δ - 1 := by field_simp
      rw [hcalc]
      linarith [mul_nonneg hc_pos.le hδ0]
    · have hzi : z i = a / 2 := by
        simp [z, negStdBasis_ne hij, stdBasis_ne hij]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, negStdBasis_ne hij, stdBasis_ne hij,
        mul_one, sub_zero, hzi]
      have hcalc : (2 * C) / a * (a - a / 2) = C := by field_simp; ring
      calc C = (2 * C) / a * (a - a / 2) := hcalc.symm
        _ ≤ (2 * C) / a * (x i - a / 2) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right (mem_box.mp hx i).1 (a / 2)) hc_pos.le
  have hdir2 : ((2 * C) / a) • (x - z) ≤ testDir n a b C j := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      have hxjz : x i - z i = δ - a / (2 * C) := by
        simp only [z, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, negStdBasis_self, stdBasis_self,
          mul_zero, zero_add, mul_one]
        ring
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, testDir_self, hxjz]
      have hhalf : a / (2 * C) = 2 * (a / (4 * C)) := by field_simp; ring
      have hle : δ - a / (2 * C) ≤ -(a / (4 * C)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
      have hcalc : (2 * C) / a * -(a / (4 * C)) = -(1 / 2 : ℝ) := by field_simp; ring
      linarith
    · have hzi : z i = a / 2 := by
        simp [z, negStdBasis_ne hij, stdBasis_ne hij]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, testDir_ne a b C hij, hzi]
      have hcalc : (2 * C) / a * (b - a / 2) = (2 * b - a) / a * C := by field_simp
      rw [← hcalc]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (mem_box.mp hx i).2 (a / 2)) hc_pos.le
  have htan := (isLoewnerConvexOn_iff_forall_fderiv_le (isOpen_posOrthant n) (convex_posOrthant n)
    hF_diff hF_symm).mp hF_conv
  have hs1 : fderiv ℝ F x (((2 * C) / a) • (x - z)) ≤
      fderiv ℝ F x (C • negStdBasis n j - stdBasis n j) :=
    fderiv_le_fderiv_of_isLoewnerAntitoneOn (isOpen_posOrthant n) hF_symm hF_anti hxp hdir1
  have hs2 : ((2 * C) / a) • (F x - F z) ≤ fderiv ℝ F x (((2 * C) / a) • (x - z)) := by
    have hrev : F x - F z ≤ fderiv ℝ F x (x - z) := by
      have h := neg_le_neg (htan x hxp z hz_mem)
      rwa [neg_sub, ← map_neg, neg_sub] at h
    simpa only [map_smul] using loewner_smul_le hrev hc_pos.le
  have hs3 : fderiv ℝ F z (((2 * C) / a) • (x - z)) ≤ ((2 * C) / a) • (F x - F z) := by
    simpa only [map_smul] using loewner_smul_le (htan z hz_mem x hxp) hc_pos.le
  have hs4 : fderiv ℝ F z (testDir n a b C j) ≤ fderiv ℝ F z (((2 * C) / a) • (x - z)) :=
    fderiv_le_fderiv_of_isLoewnerAntitoneOn (isOpen_posOrthant n) hF_symm hF_anti hz_mem hdir2
  exact ⟨hz_mem, hs4.trans (hs3.trans (hs2.trans hs1))⟩

/-- **Interval parameter-shifting inequality**: for `x ∈ [a, b]^n`, there exists
`t ∈ [a + a / (2 * C), b + a / (2 * C)]` such that for all `δ ∈ [0, a / (4 * C)]`,
`F'((a / 2) e'_j + (t - δ) e_j) d_j ≤ F'(x)(C e'_j - e_j)`. -/
theorem lemma2 {n m : ℕ} {a b C : ℝ} (ha : 0 < a) (hC : 0 < C)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    (j : Fin n) {x : Fin n → ℝ} (hx : x ∈ box n a b) :
    ∃ t ∈ Set.Icc (a + a / (2 * C)) (b + a / (2 * C)), ∀ δ ∈ Set.Icc (0 : ℝ) (a / (4 * C)),
      fderiv ℝ F ((a / 2) • negStdBasis n j + (t - δ) • stdBasis n j) (testDir n a b C j) ≤
        fderiv ℝ F x (C • negStdBasis n j - stdBasis n j) :=
  ⟨x j + a / (2 * C), ⟨by linarith [(mem_box.mp hx j).1], by linarith [(mem_box.mp hx j).2]⟩,
    fun _ hδ ↦ (lemma2_eval ha hC hF_diff hF_symm hF_anti hF_conv j hx hδ.1 hδ.2).2⟩

/-- Single-coordinate grid transfer per index `j`: if `2 ≤ K` and
`a + K (a / (4 * C)) ≥ b + a / (4 * C)`, then every `x ∈ [a, b]^n` admits `k ∈ {2, ..., K}` with
`F'(z_{j, k}) d_j ≤ F'(x)(C e'_j - e_j)`. -/
theorem coro2_single {n m : ℕ} {a b C : ℝ} (ha : 0 < a) (hC : 0 < C)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    {K : ℕ} (hK : 2 ≤ K) (hstep : b + a / (4 * C) ≤ a + (K : ℝ) * (a / (4 * C)))
    (j : Fin n) {x : Fin n → ℝ} (hx : x ∈ box n a b) :
    ∃ k ∈ Finset.Icc 2 K,
      fderiv ℝ F (evalPoint n a C j k) (testDir n a b C j) ≤
        fderiv ℝ F x (C • negStdBasis n j - stdBasis n j) := by
  set h : ℝ := a / (4 * C)
  have hh_pos : 0 < h := div_pos ha (by positivity)
  have h2h : 2 * h = a / (2 * C) := by dsimp [h]; ring
  set t : ℝ := x j + a / (2 * C)
  have ht_low : a + 2 * h ≤ t := by linarith [(mem_box.mp hx j).1]
  have ht_high : t ≤ b + 2 * h := by linarith [(mem_box.mp hx j).2]
  have ht_top : t ≤ a + ((K : ℝ) + 1) * h := by linarith [hstep]
  set m_int : ℤ := ⌊(t - a) / h⌋
  have hm_ge2 : (2 : ℤ) ≤ m_int := by
    refine Int.le_floor.mpr ?_
    rw [Int.cast_two, le_div_iff₀ hh_pos]
    linarith
  let k_nat : ℕ := Int.toNat m_int
  have hk_eq : (k_nat : ℤ) = m_int := Int.toNat_of_nonneg (by omega)
  have hm_real_le : (k_nat : ℝ) ≤ (t - a) / h := by
    rw [← Int.cast_natCast (R := ℝ) k_nat, hk_eq]; exact Int.floor_le _
  have h_delta_nonneg : 0 ≤ t - (a + (k_nat : ℝ) * h) := by
    have hmul := mul_le_mul_of_nonneg_right hm_real_le hh_pos.le
    rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul; linarith
  by_cases hk_leK : k_nat ≤ K
  · have hlt_succ : (t - a) / h < (m_int : ℝ) + 1 := Int.lt_floor_add_one _
    have h_delta_le : t - (a + (k_nat : ℝ) * h) ≤ h := by
      rw [← Int.cast_natCast (R := ℝ) k_nat, hk_eq]
      have hmul := mul_lt_mul_of_pos_right hlt_succ hh_pos
      rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul; linarith
    have hk2 : 2 ≤ k_nat := by omega
    refine ⟨k_nat, Finset.mem_Icc.mpr ⟨hk2, hk_leK⟩, ?_⟩
    have hev := (lemma2_eval ha hC hF_diff hF_symm hF_anti hF_conv j hx h_delta_nonneg
      h_delta_le).2
    have hz_eq : (a / 2) • negStdBasis n j + ((x j + a / (2 * C)) -
        (t - (a + (k_nat : ℝ) * h))) • stdBasis n j = evalPoint n a C j k_nat := by
      rw [evalPoint_def]; congr 2; dsimp [t, h]; ring
    rwa [hz_eq] at hev
  · have hm_ge_K1 : K + 1 ≤ k_nat := by omega
    have h_delta_gt : t - (a + (K : ℝ) * h) ≤ h := by
      have hk1_le : ((K : ℝ) + 1) ≤ (t - a) / h := by
        have h1 : ((K + 1 : ℕ) : ℝ) ≤ (k_nat : ℝ) := by exact_mod_cast hm_ge_K1
        have h1' : (K : ℝ) + 1 ≤ (k_nat : ℝ) := by simpa using h1
        exact h1'.trans hm_real_le
      have hmul := mul_le_mul_of_nonneg_right hk1_le hh_pos.le
      rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
      linarith [ht_top]
    have h_delta_ge0 : 0 ≤ t - (a + (K : ℝ) * h) := by
      have : (K : ℝ) ≤ (k_nat : ℝ) := by exact_mod_cast (by omega : K ≤ k_nat)
      nlinarith
    refine ⟨K, Finset.mem_Icc.mpr ⟨hK, le_rfl⟩, ?_⟩
    have hev := (lemma2_eval ha hC hF_diff hF_symm hF_anti hF_conv j hx h_delta_ge0
      h_delta_gt).2
    have hz_eq : (a / 2) • negStdBasis n j + ((x j + a / (2 * C)) -
        (t - (a + (K : ℝ) * h))) • stdBasis n j = evalPoint n a C j K := by
      rw [evalPoint_def]; congr 2; dsimp [t, h]; ring
    rwa [hz_eq] at hev

/-- Minimum largest eigenvalue `λ = min_{j, k ∈ {2, ..., K}} λ_max(F'(z_{j, k}) d_j)` over the
finite test grid. -/
noncomputable def gridMinMaxEig {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    (a b C : ℝ) (ha : 0 < a) (hC : 0 < C) (K : ℕ) (hK : 2 ≤ K) : ℝ :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hne : ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc 2 K).Nonempty :=
    Finset.univ_nonempty.product ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc 2 K).inf' hne fun p ↦
    symmMaxEigenvalue hm (isSymm_fderiv_of_isSymmOn (isOpen_posOrthant n) hF_symm
      (evalPoint_mem_posOrthant ha hC p.1 p.2) (testDir n a b C p.1))

theorem gridMinMaxEig_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    (a b C : ℝ) (ha : 0 < a) (hC : 0 < C) (K : ℕ) (hK : 2 ≤ K) :
    gridMinMaxEig hn hm hF_symm a b C ha hC K hK =
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      have hne : ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc 2 K).Nonempty :=
        Finset.univ_nonempty.product ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
      ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc 2 K).inf' hne fun p ↦
        symmMaxEigenvalue hm (isSymm_fderiv_of_isSymmOn (isOpen_posOrthant n) hF_symm
          (evalPoint_mem_posOrthant ha hC p.1 p.2) (testDir n a b C p.1)) := by rfl

/-- The grid minimum eigenvalue is at most each grid test directional eigenvalue. -/
theorem gridMinMaxEig_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    (a b C : ℝ) (ha : 0 < a) (hC : 0 < C) {K : ℕ} (hK : 2 ≤ K)
    (j : Fin n) {k : ℕ} (hk : k ∈ Finset.Icc 2 K) :
    gridMinMaxEig hn hm hF_symm a b C ha hC K hK ≤
      symmMaxEigenvalue hm (isSymm_fderiv_of_isSymmOn (isOpen_posOrthant n) hF_symm
        (evalPoint_mem_posOrthant ha hC j k) (testDir n a b C j)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [gridMinMaxEig]
  exact Finset.inf'_le (b := (j, k)) _ (Finset.mem_product.mpr ⟨Finset.mem_univ j, hk⟩)

theorem gridMinMaxEig_pos_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    (a b C : ℝ) (ha : 0 < a) (hC : 0 < C) {K : ℕ} (hK : 2 ≤ K) :
    0 < gridMinMaxEig hn hm hF_symm a b C ha hC K hK ↔
      ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 K,
        ¬ (fderiv ℝ F (evalPoint n a C j k) (testDir n a b C j) ≤ 0) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [gridMinMaxEig, Finset.lt_inf'_iff]
  constructor
  · intro h j k hk
    exact (not_le_zero_iff_symmMaxEigenvalue_pos hm _).mpr
      (h (j, k) (Finset.mem_product.mpr ⟨Finset.mem_univ j, hk⟩))
  · rintro h ⟨j, k⟩ hp
    rw [Finset.mem_product] at hp
    exact (not_le_zero_iff_symmMaxEigenvalue_pos hm _).mp (h j k hp.2)

/-- **Full-box finite-grid transfer**: if `F'(z_{j, k}) d_j ⋠ 0` for all `j : Fin n` and
`k ∈ {2, ..., K}` (where `2 ≤ K` and `a + K (a / (4 C)) ≥ b + a / (4 C)`), then
`0 < gridMinMaxEig`, and for all `x ∈ [a, b]^n`,
`gridMinMaxEig ≤ pointwiseStabilityConst x C` and `F'(x)(C e'_j - e_j) ⋠ 0`. -/
theorem coro2 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {a b C : ℝ} (ha : 0 < a) (hC : 0 < C)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    {K : ℕ} (hK : 2 ≤ K) (hstep : b + a / (4 * C) ≤ a + (K : ℝ) * (a / (4 * C)))
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 K,
      ¬ (fderiv ℝ F (evalPoint n a C j k) (testDir n a b C j) ≤ 0)) :
    let lam := gridMinMaxEig hn hm hF_symm a b C ha hC K hK
    0 < lam ∧
      (∀ (x : Fin n → ℝ) (hx : x ∈ box n a b),
        lam ≤ pointwiseStabilityConst hn hm hF_symm (box_subset_posOrthant ha hx) C) ∧
      (∀ x ∈ box n a b, ∀ j : Fin n,
        ¬ (fderiv ℝ F x (C • negStdBasis n j - stdBasis n j) ≤ 0)) := by
  have hlam_pos : 0 < gridMinMaxEig hn hm hF_symm a b C ha hC K hK :=
    (gridMinMaxEig_pos_iff hn hm hF_symm a b C ha hC hK).mpr hgrid
  have hle_pt : ∀ (x : Fin n → ℝ) (hx : x ∈ box n a b),
      gridMinMaxEig hn hm hF_symm a b C ha hC K hK ≤
        pointwiseStabilityConst hn hm hF_symm (box_subset_posOrthant ha hx) C := by
    intro x hx
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [pointwiseStabilityConst]
    apply Finset.le_inf'
    intro j _
    obtain ⟨k, hk, hdom⟩ := coro2_single ha hC hF_diff hF_symm hF_anti hF_conv hK hstep j hx
    exact (gridMinMaxEig_le hn hm hF_symm a b C ha hC hK j hk).trans
      (symmMaxEigenvalue_le_of_le hm _ _ hdom)
  refine ⟨hlam_pos, hle_pt, fun x hx j ↦ ?_⟩
  have hlt : 0 < pointwiseStabilityConst hn hm hF_symm (box_subset_posOrthant ha hx) C :=
    hlam_pos.trans_le (hle_pt x hx)
  exact (pointwiseStabilityConst_pos_iff hn hm hF_symm (box_subset_posOrthant ha hx) C).mp hlt j

/-- Step-bound sufficiency for `C = 1`: `uniqStepBound a b` satisfies
`b + a / 4 ≤ a + K * (a / 4)`. -/
theorem uniqStepBound_sufficient {a b : ℝ} (ha : 0 < a) :
    b + a / (4 * 1) ≤ a + (uniqStepBound a b : ℝ) * (a / (4 * 1)) := by
  have h1 : ⌈4 * b / a⌉ - 3 ≤ (uniqStepBound a b : ℤ) := by
    have hnat : Int.toNat (⌈4 * b / a⌉ - 3) ≤ uniqStepBound a b := by
      rw [uniqStepBound_def]; exact le_max_left _ 2
    exact (Int.self_le_toNat _).trans (by exact_mod_cast hnat)
  have hreal : (⌈4 * b / a⌉ : ℝ) - 3 ≤ (uniqStepBound a b : ℝ) := by exact_mod_cast h1
  have hceil : 4 * b / a ≤ (⌈4 * b / a⌉ : ℝ) := Int.le_ceil _
  have h4 : 4 * b / a - 3 ≤ (uniqStepBound a b : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ a / (4 * 1))
  have hlhs : (4 * b / a - 3) * (a / (4 * 1)) = b - 3 * a / 4 := by field_simp
  linarith

/-- Step-bound sufficiency for `C = n - 1` (`2 ≤ n`): `convexStepBound n a b`
(`= max (⌈4 (n - 1) b / a⌉ - 4 n + 5) 2`) satisfies
`b + a / (4 (n - 1)) ≤ a + K * (a / (4 (n - 1)))`. -/
theorem convexStepBound_sufficient {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) :
    b + a / (4 * ((n : ℝ) - 1)) ≤
      a + (convexStepBound n a b : ℝ) * (a / (4 * ((n : ℝ) - 1))) := by
  set C : ℝ := (n : ℝ) - 1
  have hC_pos : 0 < C := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [C]; linarith
  have h1 : ⌈4 * C * b / a⌉ - 4 * (n : ℤ) + 5 ≤ (convexStepBound n a b : ℤ) := by
    have hnat : Int.toNat (⌈4 * C * b / a⌉ - 4 * (n : ℤ) + 5) ≤ convexStepBound n a b := by
      rw [convexStepBound_def]; exact le_max_left _ 2
    exact (Int.self_le_toNat _).trans (by exact_mod_cast hnat)
  have hreal : (⌈4 * C * b / a⌉ : ℝ) - 4 * (n : ℝ) + 5 ≤ (convexStepBound n a b : ℝ) := by
    exact_mod_cast h1
  have hceil : 4 * C * b / a ≤ (⌈4 * C * b / a⌉ : ℝ) := Int.le_ceil _
  have h4 : 4 * C * b / a - 4 * (n : ℝ) + 5 ≤ (convexStepBound n a b : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ a / (4 * C))
  have hC_ne : (n : ℝ) - 1 ≠ 0 := hC_pos.ne'
  have hlhs : (4 * C * b / a - 4 * (n : ℝ) + 5) * (a / (4 * C)) =
      b + a / (4 * C) - a := by
    dsimp [C]; field_simp; ring
  linarith

/-- Finite-grid uniqueness stability constant `λ = min_{j, k} λ_max(F'(z_{j, k}) d_j)` for `C = 1`.
-/
noncomputable def uniqStabilityConst {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    (a b : ℝ) (ha : 0 < a) : ℝ :=
  gridMinMaxEig hn hm hF_symm a b 1 ha zero_lt_one (uniqStepBound a b) (two_le_uniqStepBound a b)

theorem uniqStabilityConst_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    (a b : ℝ) (ha : 0 < a) :
    uniqStabilityConst hn hm hF_symm a b ha =
      gridMinMaxEig hn hm hF_symm a b 1 ha zero_lt_one (uniqStepBound a b)
        (two_le_uniqStepBound a b) := by rfl

/-- Finite-grid convex-reformulation stability constant
`λ = min_{j, k} λ_max(F'(z_{j, k}) d_j)` for `C = n - 1` (`2 ≤ n`). -/
noncomputable def convexStabilityConst {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    (a b : ℝ) (ha : 0 < a) : ℝ :=
  have hC : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  gridMinMaxEig (by omega) hm hF_symm a b ((n : ℝ) - 1) ha hC
    (convexStepBound n a b) (two_le_convexStepBound n a b)

theorem convexStabilityConst_def {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn (posOrthant n) F)
    (a b : ℝ) (ha : 0 < a) :
    convexStabilityConst hn hm hF_symm a b ha =
      gridMinMaxEig (by omega) hm hF_symm a b ((n : ℝ) - 1) ha
        (sub_pos.mpr (by exact_mod_cast (by omega : 1 < n)))
        (convexStepBound n a b) (two_le_convexStepBound n a b) := by rfl

private lemma box_stability_of_lower {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hle_pt : ∀ (x : Fin n → ℝ) (hx : x ∈ box n a b),
      lam ≤ pointwiseStabilityConst (by omega) (by omega) hF_symm
        (box_subset_posOrthant ha hx) 1)
    (hpt : ∀ x ∈ box n a b, ∀ j : Fin n, ¬ (fderiv ℝ F x (negStdBasis n j - stdBasis n j) ≤ 0)) :
    (∀ x ∈ box n a b, Function.Injective (fderiv ℝ F x) ∧
        ∀ d : Fin n → ℝ, lam * ‖d‖ ≤ ‖fderiv ℝ F x d‖) ∧
      Set.InjOn F (box n a b) ∧
      (∀ x₁ ∈ box n a b, ∀ x₂ ∈ box n a b, lam * ‖x₁ - x₂‖ ≤ ‖F x₁ - F x₂‖) := by
  have hderiv : ∀ x ∈ box n a b, Function.Injective (fderiv ℝ F x) ∧
      ∀ d : Fin n → ℝ, lam * ‖d‖ ≤ ‖fderiv ℝ F x d‖ := by
    intro x hx
    have hlem := lem11_a_box hn hm ha hF_symm hF_anti hpt x hx
    refine ⟨hlem.2.1, fun d ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_right (hle_pt x hx) (norm_nonneg d)).trans (hlem.2.2 d)
  have hbox_lip : ∀ x₁ ∈ box n a b, ∀ x₂ ∈ box n a b, lam * ‖x₁ - x₂‖ ≤ ‖F x₁ - F x₂‖ := by
    intro x₁ hx₁ x₂ hx₂
    have hlem := lem11_b hn hm ha hF_diff hF_symm hF_anti hF_conv hx₁ hx₂ (hpt x₁ hx₁)
      (hpt x₂ hx₂)
    exact (mul_le_mul_of_nonneg_right (le_min (hle_pt x₁ hx₁) (hle_pt x₂ hx₂))
      (norm_nonneg (x₁ - x₂))).trans hlem.2
  have hinj : Set.InjOn F (box n a b) := fun x₁ hx₁ x₂ hx₂ hF ↦ by
    have h0 : lam * ‖x₁ - x₂‖ ≤ 0 := by simpa [hF] using hbox_lip x₁ hx₁ x₂ hx₂
    have hnorm0 : ‖x₁ - x₂‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 hlam_pos
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)))
  exact ⟨hderiv, hinj, hbox_lip⟩

/-- **Abstract uniqueness and Lipschitz stability criterion**: under the finite-grid test at
`C = 1`, `λ = uniqStabilityConst > 0`, `F'(γ)` is injective on `[a, b]^n` with
`λ * ‖d‖ ≤ ‖F'(γ) d‖`, and `F` is injective on `[a, b]^n` with inverse Lipschitz bound
`λ * ‖x₁ - x₂‖ ≤ ‖F x₁ - F x₂‖`. -/
theorem uniqshunt2 {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (uniqStepBound a b),
      ¬ (fderiv ℝ F (evalPoint n a 1 j k) (testDir n a b 1 j) ≤ 0)) :
    let lam := uniqStabilityConst (by omega) (by omega) hF_symm a b ha
    0 < lam ∧
      (∀ x ∈ box n a b, Function.Injective (fderiv ℝ F x) ∧
        ∀ d : Fin n → ℝ, lam * ‖d‖ ≤ ‖fderiv ℝ F x d‖) ∧
      Set.InjOn F (box n a b) ∧
      (∀ x₁ ∈ box n a b, ∀ x₂ ∈ box n a b, lam * ‖x₁ - x₂‖ ≤ ‖F x₁ - F x₂‖) := by
  intro lam
  obtain ⟨hlam_pos, hle_pt, hpt⟩ := coro2 (by omega) (by omega) ha zero_lt_one hF_diff
    hF_symm hF_anti hF_conv (two_le_uniqStepBound a b) (uniqStepBound_sufficient ha) hgrid
  exact ⟨hlam_pos, box_stability_of_lower hn hm ha hF_diff hF_symm hF_anti hF_conv hlam_pos hle_pt
    (fun y hy ↦ by simpa only [one_smul] using hpt y hy)⟩

/-- Derivative injectivity and stability extracted from `uniqshunt2`. -/
theorem uniqshunt2_injective_fderiv {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (uniqStepBound a b),
      ¬ (fderiv ℝ F (evalPoint n a 1 j k) (testDir n a b 1 j) ≤ 0)) :
    ∀ x ∈ box n a b, Function.Injective (fderiv ℝ F x) := fun x hx ↦
  ((uniqshunt2 hn hm ha hF_diff hF_symm hF_anti hF_conv hgrid).2.1 x hx).1

/-- Box-wide inverse Lipschitz stability extracted from `uniqshunt2`. -/
theorem uniqshunt2_lipschitz_stability {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (uniqStepBound a b),
      ¬ (fderiv ℝ F (evalPoint n a 1 j k) (testDir n a b 1 j) ≤ 0)) :
    ∀ x₁ ∈ box n a b, ∀ x₂ ∈ box n a b,
      uniqStabilityConst (by omega) (by omega) hF_symm a b ha * ‖x₁ - x₂‖ ≤ ‖F x₁ - F x₂‖ :=
  (uniqshunt2 hn hm ha hF_diff hF_symm hF_anti hF_conv hgrid).2.2.2

/-- **Convex-criterion uniqueness and Lipschitz stability**: the `C = n - 1` finite-grid condition
implies box-wide derivative injectivity, box injectivity, and box-wide inverse Lipschitz stability
with constant `convexStabilityConst > 0`. -/
theorem convex_criterion_uniqshunt2 {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ F (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0)) :
    let lam := convexStabilityConst hn (by omega) hF_symm a b ha
    0 < lam ∧
      (∀ x ∈ box n a b, Function.Injective (fderiv ℝ F x) ∧
        ∀ d : Fin n → ℝ, lam * ‖d‖ ≤ ‖fderiv ℝ F x d‖) ∧
      Set.InjOn F (box n a b) ∧
      (∀ x₁ ∈ box n a b, ∀ x₂ ∈ box n a b, lam * ‖x₁ - x₂‖ ≤ ‖F x₁ - F x₂‖) := by
  intro lam
  have hC1 : 1 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hC0 : 0 < (n : ℝ) - 1 := by linarith
  obtain ⟨hlam_pos, hle_pt, _⟩ := coro2 (by omega) (by omega) ha hC0 hF_diff hF_symm
    hF_anti hF_conv (two_le_convexStepBound n a b) (convexStepBound_sufficient hn ha) hgrid
  have hle_pt1 : ∀ (x : Fin n → ℝ) (hx : x ∈ box n a b),
      lam ≤ pointwiseStabilityConst (by omega) (by omega) hF_symm
        (box_subset_posOrthant ha hx) 1 :=
    fun x hx ↦ (hle_pt x hx).trans
      (pointwiseStabilityConst_mono_left (by omega) (by omega) hF_symm hF_anti
        (box_subset_posOrthant ha hx) hC1)
  have hpt1 : ∀ x ∈ box n a b, ∀ j : Fin n,
      ¬ (fderiv ℝ F x (negStdBasis n j - stdBasis n j) ≤ 0) := by
    intro x hx j
    have hpos := hlam_pos.trans_le (hle_pt1 x hx)
    have hlt := (pointwiseStabilityConst_pos_iff (by omega) (by omega) hF_symm
      (box_subset_posOrthant ha hx) 1).mp hpos j
    simpa only [one_smul] using hlt
  exact ⟨hlam_pos, box_stability_of_lower hn hm ha hF_diff hF_symm hF_anti hF_conv
    hlam_pos hle_pt1 hpt1⟩

/-- Maximum positive coordinate difference `max_i (x i - y i)` (for nonempty `Fin n`). -/
noncomputable def maxCoordDiff {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) : ℝ :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i - y i

theorem maxCoordDiff_def {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    maxCoordDiff hn x y =
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i - y i := by rfl

@[simp, grind =] theorem maxCoordDiff_eq_sup' {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n)
    (x y : Fin n → ℝ) :
    maxCoordDiff hn x y = Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i - y i := by rfl

private lemma maxCoordDiff_nonneg_of_sum_le {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hsum : ∑ i, y i ≤ ∑ i, x i) : 0 ≤ maxCoordDiff hn x y := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hle : ∑ i : Fin n, (x i - y i) ≤ (n : ℝ) * maxCoordDiff hn x y := by
    calc ∑ i : Fin n, (x i - y i)
        ≤ ∑ _i : Fin n, maxCoordDiff hn x y := Finset.sum_le_sum fun i _ ↦
          Finset.le_sup' (fun k : Fin n ↦ x k - y k) (Finset.mem_univ i)
      _ = (n : ℝ) * maxCoordDiff hn x y := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : 0 ≤ ∑ i : Fin n, (x i - y i) := by
    simpa only [Finset.sum_sub_distrib, sub_nonneg] using hsum
  exact nonneg_of_mul_nonneg_right (h0.trans hle) (by exact_mod_cast hn)

/-- **Quantitative converse-monotonicity estimate**: if `x, y ∈ [a, b]^n` satisfy `∑ y i ≤ ∑ x i`
and `F y ≤ F x + ε • 1` under the `C = n - 1` criterion, then
`λ * ‖x - y‖ ≤ ε * (n - 1)` where `λ = convexStabilityConst`. -/
theorem converse_monotonicity_estimate {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ F (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {x y : Fin n → ℝ} (hx : x ∈ box n a b) (hy : y ∈ box n a b)
    (hsum : ∑ i, y i ≤ ∑ i, x i) {ε : ℝ} (hloew : F y ≤ F x + ε • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    convexStabilityConst hn (by omega) hF_symm a b ha * ‖x - y‖ ≤ ε * ((n : ℝ) - 1) := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  set C : ℝ := (n : ℝ) - 1
  have hC1 : 1 ≤ C := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [C]; linarith
  have hC0 : 0 < C := by linarith
  obtain ⟨hlam_pos, hle_pt, _⟩ := coro2 hn0 hm0 ha hC0 hF_diff hF_symm hF_anti hF_conv
    (two_le_convexStepBound n a b) (convexStepBound_sufficient hn ha) hgrid
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn0
  set M : ℝ := maxCoordDiff hn0 x y
  have hM0 : 0 ≤ M := maxCoordDiff_nonneg_of_sum_le hn0 hsum
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ x i - y i)
  have hj_eq : x j - y j = M := by simpa [M, maxCoordDiff_eq_sup'] using hj.symm
  have hdir_le : y - x ≤ M • (C • negStdBasis n j - stdBasis n j) := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, negStdBasis_self, stdBasis_self,
        mul_zero, zero_sub]
      linarith [hj_eq]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, negStdBasis_ne hij, stdBasis_ne hij,
        mul_one, sub_zero]
      have hsplit : (y i - x i) + ∑ k ∈ Finset.univ.erase i, (y k - x k) =
          ∑ k : Fin n, (y k - x k) := by
        rw [← Finset.sum_erase_add Finset.univ (fun k ↦ y k - x k) (Finset.mem_univ i), add_comm]
      have hsum_neg : ∑ k : Fin n, (y k - x k) ≤ 0 := by
        simpa only [Finset.sum_sub_distrib, sub_nonpos] using hsum
      have herase : ∑ k ∈ Finset.univ.erase i, (x k - y k) ≤ C * M := by
        have hcard : ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) = C := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        calc ∑ k ∈ Finset.univ.erase i, (x k - y k)
            ≤ ∑ _k ∈ Finset.univ.erase i, M := Finset.sum_le_sum fun k _ ↦
              Finset.le_sup' (fun r : Fin n ↦ x r - y r) (Finset.mem_univ k)
          _ = C * M := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have hneg_sum : -∑ k ∈ Finset.univ.erase i, (y k - x k) =
          ∑ k ∈ Finset.univ.erase i, (x k - y k) := by
        rw [← Finset.sum_neg_distrib]; congr 1; ext k; ring
      linarith
  have hnorm_le : ‖x - y‖ ≤ C * M := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0.le hM0)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    have hxi : x i - y i ≤ M := Finset.le_sup' (fun r : Fin n ↦ x r - y r) (Finset.mem_univ i)
    have hyi : -(C * M) ≤ x i - y i := by
      have hi := hdir_le i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, negStdBasis_self, stdBasis_self,
          mul_zero, zero_sub] at hi
        nlinarith
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, negStdBasis_ne hij,
          stdBasis_ne hij, mul_one, sub_zero] at hi
        linarith
    exact ⟨hyi, hxi.trans (le_mul_of_one_le_left hM0 hC1)⟩
  have hxp := box_subset_posOrthant ha hx
  have hyp := box_subset_posOrthant ha hy
  have htan := (isLoewnerConvexOn_iff_forall_fderiv_le (isOpen_posOrthant n) (convex_posOrthant n)
    hF_diff hF_symm).mp hF_conv
  have hloew1 : M • fderiv ℝ F x (C • negStdBasis n j - stdBasis n j) ≤ fderiv ℝ F x (y - x) := by
    rw [← map_smul]
    exact fderiv_le_fderiv_of_isLoewnerAntitoneOn (isOpen_posOrthant n) hF_symm hF_anti hxp hdir_le
  have hloew2 : fderiv ℝ F x (y - x) ≤ F y - F x := by
    simpa only [← Matrix.le_iff] using htan x hxp y hyp
  have hloew3 : F y - F x ≤ ε • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    simpa only [sub_le_iff_le_add'] using hloew
  have hsym_lhs : (M • fderiv ℝ F x (C • negStdBasis n j - stdBasis n j)).IsSymm :=
    (isSymm_fderiv_of_isSymmOn (isOpen_posOrthant n) hF_symm hxp _).smul M
  have hsym_rhs : (ε • (1 : Matrix (Fin m) (Fin m) ℝ)).IsSymm := Matrix.isSymm_one.smul ε
  have heig_chain : symmMaxEigenvalue hm0 hsym_lhs ≤ symmMaxEigenvalue hm0 hsym_rhs :=
    symmMaxEigenvalue_le_of_le hm0 hsym_lhs hsym_rhs (hloew1.trans (hloew2.trans hloew3))
  have hlhs_eq : symmMaxEigenvalue hm0 hsym_lhs = M * symmMaxEigenvalue hm0
      (isSymm_fderiv_of_isSymmOn (isOpen_posOrthant n) hF_symm hxp
        (C • negStdBasis n j - stdBasis n j)) :=
    symmMaxEigenvalue_smul_of_nonneg hm0 _ hM0
  have hrhs_eq : symmMaxEigenvalue hm0 hsym_rhs = ε := symmMaxEigenvalue_smul_one hm0 ε
  have hlamM : convexStabilityConst hn hm0 hF_symm a b ha * M ≤ ε := by
    have hpt := (hle_pt x hx).trans (pointwiseStabilityConst_le hn0 hm0 hF_symm hxp C j)
    calc convexStabilityConst hn hm0 hF_symm a b ha * M
        = M * convexStabilityConst hn hm0 hF_symm a b ha := mul_comm _ _
      _ ≤ M * symmMaxEigenvalue hm0 _ := mul_le_mul_of_nonneg_left hpt hM0
      _ = symmMaxEigenvalue hm0 hsym_lhs := hlhs_eq.symm
      _ ≤ symmMaxEigenvalue hm0 hsym_rhs := heig_chain
      _ = ε := hrhs_eq
  calc convexStabilityConst hn hm0 hF_symm a b ha * ‖x - y‖
      ≤ convexStabilityConst hn hm0 hF_symm a b ha * (C * M) :=
        mul_le_mul_of_nonneg_left hnorm_le hlam_pos.le
    _ = C * (convexStabilityConst hn hm0 hF_symm a b ha * M) := by ring
    _ ≤ C * ε := mul_le_mul_of_nonneg_left hlamM hC0.le
    _ = ε * C := mul_comm C ε

/-- **Converse monotonicity on `[a, b]^n`**: under the `C = n - 1` finite-grid condition, if
`x, y ∈ [a, b]^n` are distinct and `F y ≤ F x`, then `0 < ∑ i, (y i - x i)`. -/
theorem converse_monotonicity_on_box {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ F (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {x y : Fin n → ℝ} (hx : x ∈ box n a b) (hy : y ∈ box n a b) (hne : x ≠ y)
    (hloew : F y ≤ F x) : 0 < ∑ i, (y i - x i) := by
  by_contra hle
  push Not at hle
  have hsum : ∑ i, y i ≤ ∑ i, x i := by
    rwa [← sub_nonpos, ← Finset.sum_sub_distrib]
  have hest := converse_monotonicity_estimate hn hm ha hF_diff hF_symm hF_anti hF_conv hgrid
    hx hy hsum (ε := 0) (by simpa only [zero_smul, add_zero] using hloew)
  have hlam_pos : 0 < convexStabilityConst hn (by omega) hF_symm a b ha :=
    (convex_criterion_uniqshunt2 hn hm ha hF_diff hF_symm hF_anti hF_conv hgrid).1
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hprod_pos : 0 < convexStabilityConst hn (by omega) hF_symm a b ha * ‖x - y‖ :=
    mul_pos hlam_pos hnorm_pos
  linarith

/-- **Noiseless convex optimization reformulation**: if `F` satisfies the `C = n - 1` grid
condition and `γhat ∈ [a, b]^n`, then `γhat` is the unique minimizer of `∑ γ_i` over
`{γ ∈ [a, b]^n | F γ ≤ F γhat}`. -/
theorem mainsemidefishunt_a {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ F (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {γhat : Fin n → ℝ} (hγhat : γhat ∈ box n a b) :
    IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) {γ ∈ box n a b | F γ ≤ F γhat} γhat ∧
      ∀ γ ∈ {γ ∈ box n a b | F γ ≤ F γhat},
        IsMinOn (fun γ' : Fin n → ℝ ↦ ∑ i, γ' i) {γ' ∈ box n a b | F γ' ≤ F γhat} γ →
          γ = γhat := by
  have hmin : IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) {γ ∈ box n a b | F γ ≤ F γhat} γhat := by
    intro γ hγ
    by_cases heq : γ = γhat
    · subst heq; exact le_rfl
    · have hpos := converse_monotonicity_on_box hn hm ha hF_diff hF_symm hF_anti hF_conv hgrid
        hγhat hγ.1 (Ne.symm heq) hγ.2
      rw [Finset.sum_sub_distrib, sub_pos] at hpos; exact hpos.le
  refine ⟨hmin, fun γ hγ hγ_min ↦ ?_⟩
  by_contra hne
  have hpos := converse_monotonicity_on_box hn hm ha hF_diff hF_symm hF_anti hF_conv hgrid
    hγhat hγ.1 (Ne.symm hne) hγ.2
  rw [Finset.sum_sub_distrib, sub_pos] at hpos
  have hle : ∑ i, γ i ≤ ∑ i, γhat i := hγ_min ⟨hγhat, le_rfl⟩
  linarith

private lemma isCompact_loewnerAdmissible {n m : ℕ} {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_diff : ContDiffOn ℝ 1 F (posOrthant n))
    (hF_symm : IsSymmOn (posOrthant n) F) {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Y.IsSymm) :
    IsCompact {γ ∈ box n a b | F γ ≤ Y} := by
  let S : Set (Fin n → ℝ) := box n a b
  have hS_comp : IsCompact S := isCompact_box n a b
  have hcont : Continuous (S.domRestrict F) :=
    continuousOn_iff_continuous_domRestrict.mp
      (hF_diff.continuousOn.mono (box_subset_posOrthant ha))
  have hcl_sub : IsClosed {p : S | F p.1 ≤ Y} := by
    have heq : {p : S | F p.1 ≤ Y} =
        ⋂ v : Fin m → ℝ, {p : S | v ⬝ᵥ (F p.1 *ᵥ v) ≤ v ⬝ᵥ (Y *ᵥ v)} := by
      ext ⟨γ, hγ⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact le_iff_dotProduct_le (hF_symm γ (box_subset_posOrthant ha hγ)) hY
    rw [heq]
    refine isClosed_iInter fun v ↦ ?_
    let L : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
        map_add' := fun A B ↦ by simp only [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c A ↦ by
          simp only [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
    have hv_cont : Continuous fun p : S ↦ v ⬝ᵥ (S.domRestrict F p *ᵥ v) :=
      L.continuous_of_finiteDimensional.comp hcont
    exact isClosed_le hv_cont continuous_const
  have himg : Subtype.val '' {p : S | F p.1 ≤ Y} = {γ ∈ box n a b | F γ ≤ Y} := by
    ext γ; simp [S, and_comm]
  rw [← himg]
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  exact hcl_sub.isCompact.image continuous_subtype_val

/-- **Noisy convex optimization reformulation**: for `γhat ∈ [a, b]^n`, `δ : ℝ`, and symmetric `Yδ`
with `‖F γhat - Yδ‖ ≤ δ`, the convex feasible set `{γ ∈ [a, b]^n | F γ ≤ Yδ + δ • 1}` is nonempty
and attains a minimum of `∑ γ_i`, and every such minimizer `γδ` satisfies
`‖γhat - γδ‖ ≤ 2 * δ * (n - 1) / λ`. -/
theorem mainsemidefishunt_b {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F (posOrthant n)) (hF_symm : IsSymmOn (posOrthant n) F)
    (hF_anti : IsLoewnerAntitoneOn (posOrthant n) F) (hF_conv : IsLoewnerConvexOn (posOrthant n) F)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ F (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {γhat : Fin n → ℝ} (hγhat : γhat ∈ box n a b) {δ : ℝ}
    {Yδ : Matrix (Fin m) (Fin m) ℝ} (hYδ_symm : Yδ.IsSymm)
    (hnoise : ‖F γhat - Yδ‖ ≤ δ) :
    let Yupper := Yδ + δ • (1 : Matrix (Fin m) (Fin m) ℝ)
    let lam := convexStabilityConst hn (by omega) hF_symm a b ha
    (∃ γδ ∈ {γ ∈ box n a b | F γ ≤ Yupper},
      IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) {γ ∈ box n a b | F γ ≤ Yupper} γδ) ∧
      ∀ γδ ∈ {γ ∈ box n a b | F γ ≤ Yupper},
        IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) {γ ∈ box n a b | F γ ≤ Yupper} γδ →
          ‖γhat - γδ‖ ≤ 2 * δ * ((n : ℝ) - 1) / lam := by
  have hm0 : 0 < m := by omega
  intro Yupper lam
  have hγhat_p := box_subset_posOrthant ha hγhat
  have hsand_noise :=
    (symm_norm_sub_le_iff_loewner_sandwich hm0 hYδ_symm (hF_symm γhat hγhat_p) (δ := δ)).mp
      hnoise
  have hγhat_feas : γhat ∈ {γ ∈ box n a b | F γ ≤ Yupper} := ⟨hγhat, hsand_noise.2⟩
  have hYupper_symm : Yupper.IsSymm := hYδ_symm.add (Matrix.isSymm_one.smul δ)
  have hcomp : IsCompact {γ ∈ box n a b | F γ ≤ Yupper} :=
    isCompact_loewnerAdmissible ha hF_diff hF_symm hYupper_symm
  have hobj_cont : Continuous (fun γ : Fin n → ℝ ↦ ∑ i, γ i) := by fun_prop
  have hex : ∃ γδ ∈ {γ ∈ box n a b | F γ ≤ Yupper},
      IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) {γ ∈ box n a b | F γ ≤ Yupper} γδ :=
    hcomp.exists_isMinOn ⟨γhat, hγhat_feas⟩ hobj_cont.continuousOn
  refine ⟨hex, fun γδ hγδ hmin ↦ ?_⟩
  have hsum : ∑ i, γδ i ≤ ∑ i, γhat i := hmin hγhat_feas
  have hYupper_le : Yupper ≤ F γhat + (2 * δ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hlow : Yδ ≤ F γhat + δ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      simpa only [sub_le_iff_le_add] using hsand_noise.1
    have hadd : Yδ + δ • (1 : Matrix (Fin m) (Fin m) ℝ) ≤
        (F γhat + δ • (1 : Matrix (Fin m) (Fin m) ℝ)) + δ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      gcongr
    rwa [add_assoc, ← add_smul, show δ + δ = 2 * δ from (two_mul δ).symm] at hadd
  have hest := converse_monotonicity_estimate hn (by omega) ha hF_diff hF_symm hF_anti
    hF_conv hgrid hγhat hγδ.1 hsum (hγδ.2.trans hYupper_le)
  have hlam_pos : 0 < lam :=
    (convex_criterion_uniqshunt2 hn (by omega) ha hF_diff hF_symm hF_anti hF_conv hgrid).1
  rw [le_div_iff₀ hlam_pos, mul_comm ‖γhat - γδ‖ lam]
  exact hest

end AbstractCriteria

end Papers.arxiv_2411_00482
