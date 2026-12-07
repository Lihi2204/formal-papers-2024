/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Matteo Nerini, Shanpu Shen,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces in Wideband OFDM
   Communications: Circuit-Based Modeling and Optimization", arXiv:2405.07297 (v2),
   https://arxiv.org/abs/2405.07297v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2405_07297.Defs

/-!
# Circuit-Based Wideband Modeling of BD-RIS

This module formalizes the circuit-based admittance modeling and structural results for
group-connected and forest-connected beyond-diagonal reconfigurable intelligent surfaces (BD-RIS)
in wideband OFDM systems, following Li, Nerini, Shen, and Clerckx (`arXiv:2405.07297v2`).

## Main declarations

- **Nodal Admittance/Susceptance Mapping (`groupLaplacian`)**:
  `groupLaplacian_apply_diag`, `groupLaplacian_apply_offDiag`, `groupLaplacian_zero`,
  `groupLaplacian_add`, `groupLaplacian_neg`, `groupLaplacian_sub`, `groupLaplacian_smul`,
  `groupLaplacian_rowSum`, `groupLaplacian_involutive`, `groupLaplacian_injective`,
  `groupLaplacian_bijective`, `groupLaplacianLinearEquiv`, `groupLaplacian_isSymm_iff`.
- **Group-Connected and Forest-Connected Architectures**:
  `widebandGroupComponent_isSymm`, `widebandGroupSusceptanceBlock_isSymm`,
  `widebandGroupAdmittance_isSymm`, `widebandGroupAdmittance_re_eq_zero`,
  `widebandGroupAdmittance_map_re`, `widebandForestComponent_isSymm`,
  `widebandForestSusceptanceBlock_isSymm`, `widebandForestAdmittance_isSymm`,
  `widebandForestAdmittance_re_eq_zero`, `widebandForestAdmittance_map_re`,
  `IsForestConnectedSusceptance.isGroupConnectedSusceptance`,
  `groupConnectedComplexity_one_right`, `forestConnectedComplexity_one_right`,
  `isForestConnectedSusceptance_fin1_iff`, `widebandForestAdmittance_fin1_eq_group`,
  `widebandGroupAdmittance_fin1_isDiag`, `groupConnectedComplexity_one_left`,
  `forestConnectedComplexity_one_left`, `groupConnectedComplexity_two_right`,
  `forestConnectedComplexity_two_right`, `forestConnectedComplexity_two_eq_group`,
  `isForestConnectedSusceptance_fin2_iff`, `widebandForestAdmittance_fin2_eq_group`,
  `forestConnectedComplexity_lt_groupConnectedComplexity`,
  `groupConnectedComplexity_two_three`, `forestConnectedComplexity_two_three`,
  `exists_groupConnected_not_forestConnected`.
- **Lumped LC-Varactor Circuit Model**:
  `lumpedAdmittance_eq_I_mul`, `lumpedAdmittance_re_eq_zero`, `lumpedAdmittance_im`,
  `lumpedAdmittance_eq_I_mul_im`, `invCapacitance_ne_zero`,
  `one_sub_sq_mul_invCapacitance_ne_zero`, `lumpedAdmittance_im_invCapacitance`,
  `invCapacitance_unique`, `lumpedAdmittance_im_eq_exactSusceptance`,
  `exactSusceptance_self`, `exactSusceptance_subresonant`,
  `exactSusceptance_subresonant_witness`.
- **Linearized Wideband Model and Discrete Codebook**:
  `affine_eq_of_two_points`, `exists_affine_through_two_points`,
  `linearSusceptance_freqIndep`, `widebandGroupComponent_freqIndep`,
  `widebandGroupSusceptanceBlock_freqIndep`, `widebandGroupAdmittance_freqIndep`,
  `widebandForestComponent_freqIndep`, `widebandForestSusceptanceBlock_freqIndep`,
  `widebandForestAdmittance_freqIndep`, `widebandForestAdmittance_freqIndep_eq_group`,
  `discreteCodebook_nonempty`, `mem_discreteCodebook_Bmin`, `mem_discreteCodebook_Bmax`,
  `mem_Icc_of_mem_discreteCodebook`, `card_discreteCodebook_of_ne`, `card_discreteCodebook`.

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2405.07297v2`, Section III, Remarks 3–5, eqs. (9)–(19)):
  - `\label{eq:Y_blkdiag}`, `\label{eq:Y_calculate}` (eqs. (9)–(11)):
    `groupLaplacian` linearity, involution, symmetry equivalence, row-sum identity, and
    block-diagonal lossless symmetric admittance matrices.
  - `\label{eq:Y_forest}` (eq. (12)) and Remark 3: forest-in-group inclusion, `Mbar = 1`
    single-connected equivalence, `G = 1` fully- and tree-connected complexities, `Mbar = 2`
    topological equivalence, and strict complexity reduction for `3 ≤ Mbar` (illustrated by
    `G = 2`, `Mbar = 3`).
  - `\label{eq:admittance_C_f}`, `\label{eq:B_Bc}` (eqs. (13)–(15)):
    exact imaginary admittance, center-frequency capacitance inversion and uniqueness, exact
    frequency-dependent susceptance formula, and sub-resonant non-vacuity.
  - `\label{eq:fitted_model}`, `\label{eq:B_c_forest}`
    (eqs. (16)–(19)), footnote 6, and Remarks 4–5: two-point affine fitting, frequency-independent
    narrowband specialization (`alpha1 = 0, beta1 = 1, alpha2 = 0, beta2 = 0`), and `b`-bit
    uniform discrete codebook bounds and cardinality.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_07297

/-! ### Nodal Admittance/Susceptance Mapping `groupLaplacian` -/

/-- Diagonal entry of `groupLaplacian Bbar` equals the row sum of `Bbar`. -/
theorem groupLaplacian_apply_diag {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) R) (m : Fin Mbar) :
    groupLaplacian Bbar m m = ∑ k : Fin Mbar, Bbar m k := by
  simp

/-- Off-diagonal entry of `groupLaplacian Bbar` equals the negated entry `-Bbar m m'`. -/
theorem groupLaplacian_apply_offDiag {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) R) {m m' : Fin Mbar} (h : m ≠ m') :
    groupLaplacian Bbar m m' = -Bbar m m' := by
  simp [h]

/-- `groupLaplacian` maps the zero matrix to the zero matrix. -/
@[simp]
theorem groupLaplacian_zero {Mbar : ℕ} {R : Type*} [AddCommGroup R] :
    groupLaplacian (0 : Matrix (Fin Mbar) (Fin Mbar) R) = 0 := by
  ext m m'; simp

/-- `groupLaplacian` preserves matrix addition. -/
theorem groupLaplacian_add {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (A B : Matrix (Fin Mbar) (Fin Mbar) R) :
    groupLaplacian (A + B) = groupLaplacian A + groupLaplacian B := by
  ext m m'
  by_cases h : m = m'
  · simp [h, Finset.sum_add_distrib]
  · simp [h]; abel

/-- `groupLaplacian` preserves matrix negation. -/
theorem groupLaplacian_neg {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin Mbar) (Fin Mbar) R) :
    groupLaplacian (-A) = -groupLaplacian A := by
  ext m m'
  by_cases h : m = m'
  · simp [h, Finset.sum_neg_distrib]
  · simp [h]

/-- `groupLaplacian` preserves matrix subtraction. -/
theorem groupLaplacian_sub {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (A B : Matrix (Fin Mbar) (Fin Mbar) R) :
    groupLaplacian (A - B) = groupLaplacian A - groupLaplacian B := by
  rw [sub_eq_add_neg, groupLaplacian_add, groupLaplacian_neg, ← sub_eq_add_neg]

/-- `groupLaplacian` commutes with scalar multiplication. -/
theorem groupLaplacian_smul {Mbar : ℕ} {R S : Type*} [Monoid R] [AddCommGroup S]
    [DistribMulAction R S] (c : R) (A : Matrix (Fin Mbar) (Fin Mbar) S) :
    groupLaplacian (c • A) = c • groupLaplacian A := by
  ext m m'
  by_cases h : m = m'
  · simp [h, Finset.smul_sum]
  · simp [h, smul_neg]

/-- The row sum of `groupLaplacian Bbar` at port `m` recovers the diagonal shunt entry `Bbar m m`.
-/
theorem groupLaplacian_rowSum {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) R) (m : Fin Mbar) :
    ∑ m' : Fin Mbar, groupLaplacian Bbar m m' = Bbar m m := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), groupLaplacian_apply_diag]
  have hdiag : ∑ k : Fin Mbar, Bbar m k = Bbar m m + ∑ k ∈ Finset.univ.erase m, Bbar m k := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have hoff : ∑ m' ∈ Finset.univ.erase m, groupLaplacian Bbar m m' =
      ∑ m' ∈ Finset.univ.erase m, -Bbar m m' :=
    Finset.sum_congr rfl fun m' hm' ↦
      groupLaplacian_apply_offDiag Bbar (Ne.symm (Finset.ne_of_mem_erase hm'))
  rw [hdiag, hoff, Finset.sum_neg_distrib, add_assoc, add_neg_cancel, add_zero]

/-- `groupLaplacian` is an involution on square matrices over any additive commutative group. -/
@[simp]
theorem groupLaplacian_involutive {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) R) :
    groupLaplacian (groupLaplacian Bbar) = Bbar := by
  ext m m'
  by_cases h : m = m'
  · subst h; rw [groupLaplacian_apply_diag, groupLaplacian_rowSum]
  · rw [groupLaplacian_apply_offDiag _ h, groupLaplacian_apply_offDiag _ h, neg_neg]

/-- `groupLaplacian` is injective. -/
theorem groupLaplacian_injective {Mbar : ℕ} {R : Type*} [AddCommGroup R] :
    Function.Injective (groupLaplacian (Mbar := Mbar) (R := R)) :=
  Function.Involutive.injective groupLaplacian_involutive

/-- `groupLaplacian` is bijective. -/
theorem groupLaplacian_bijective {Mbar : ℕ} {R : Type*} [AddCommGroup R] :
    Function.Bijective (groupLaplacian (Mbar := Mbar) (R := R)) :=
  Function.Involutive.bijective groupLaplacian_involutive

/-- `groupLaplacian` packaged as a self-inverse linear equivalence over any ring `R`. -/
def groupLaplacianLinearEquiv (Mbar : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin Mbar) (Fin Mbar) R ≃ₗ[R] Matrix (Fin Mbar) (Fin Mbar) R where
  toFun := groupLaplacian
  map_add' := groupLaplacian_add
  map_smul' := fun c A ↦ by simpa using groupLaplacian_smul c A
  invFun := groupLaplacian
  left_inv := groupLaplacian_involutive
  right_inv := groupLaplacian_involutive

/-- Applying `groupLaplacianLinearEquiv` computes `groupLaplacian`. -/
@[simp]
theorem groupLaplacianLinearEquiv_apply (Mbar : ℕ) (R : Type*) [Ring R]
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) R) :
    groupLaplacianLinearEquiv Mbar R Bbar = groupLaplacian Bbar := by rfl

/-- Applying the inverse of `groupLaplacianLinearEquiv` also computes `groupLaplacian`. -/
@[simp]
theorem groupLaplacianLinearEquiv_symm_apply (Mbar : ℕ) (R : Type*) [Ring R]
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) R) :
    (groupLaplacianLinearEquiv Mbar R).symm Bbar = groupLaplacian Bbar := by rfl

/-- `groupLaplacian Bbar` is symmetric if and only if `Bbar` is symmetric. -/
theorem groupLaplacian_isSymm_iff {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) R) :
    (groupLaplacian Bbar).IsSymm ↔ Bbar.IsSymm := by
  constructor
  · intro h
    ext m m'
    by_cases hmm' : m = m'
    · subst hmm'; rfl
    · have hij := h.apply m m'
      rw [groupLaplacian_apply_offDiag Bbar (Ne.symm hmm'),
        groupLaplacian_apply_offDiag Bbar hmm'] at hij
      exact neg_inj.mp hij
  · intro h
    ext m m'
    by_cases hmm' : m = m'
    · subst hmm'; rfl
    · rw [Matrix.transpose_apply, groupLaplacian_apply_offDiag Bbar (Ne.symm hmm'),
        groupLaplacian_apply_offDiag Bbar hmm', h.apply m m']

/-! ### Group-Connected and Forest-Connected Architectures -/

private lemma blockDiagonal_imag_isSymm {G Mbar : ℕ}
    {B : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ} (hB : ∀ g, (B g).IsSymm) :
    (Matrix.blockDiagonal fun g ↦ Complex.I • (B g).map Complex.ofReal).IsSymm := by
  ext ⟨m, g⟩ ⟨m', g'⟩
  by_cases hgg : g = g'
  · subst hgg; simp [(hB g).apply m m']
  · have hgg' : g' ≠ g := Ne.symm hgg
    simp [Matrix.blockDiagonal_apply, hgg, hgg']

private lemma blockDiagonal_imag_re_eq_zero {G Mbar : ℕ}
    (B : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) (p q : Fin Mbar × Fin G) :
    ((Matrix.blockDiagonal fun g ↦ Complex.I • (B g).map Complex.ofReal) p q).re = 0 := by
  rcases p with ⟨m, g⟩
  rcases q with ⟨m', g'⟩
  simp only [Matrix.blockDiagonal_apply]
  split_ifs <;> simp [Complex.mul_re]

/-- Entrywise affine frequency scaling preserves matrix symmetry for group components. -/
theorem widebandGroupComponent_isSymm {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    {Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ} (hBc : Bc.IsSymm) :
    (widebandGroupComponent alpha1 beta1 alpha2 beta2 omega Bc).IsSymm := by
  ext m m'; simp [widebandGroupComponent_apply, hBc.apply m m']

/-- Each nodal susceptance block of a group-connected BD-RIS is symmetric when `Bc` is. -/
theorem widebandGroupSusceptanceBlock_isSymm {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    {Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ} (hBc : Bc.IsSymm) :
    (widebandGroupSusceptanceBlock alpha1 beta1 alpha2 beta2 omega Bc).IsSymm := by
  rw [widebandGroupSusceptanceBlock_def, groupLaplacian_isSymm_iff]
  exact widebandGroupComponent_isSymm alpha1 beta1 alpha2 beta2 omega hBc

/-- The full block-diagonal admittance matrix of a group-connected BD-RIS is symmetric when each
group's center-frequency component matrix is symmetric. -/
theorem widebandGroupAdmittance_isSymm {G Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    {Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ} (hBc : ∀ g, (Bc g).IsSymm) :
    (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 omega Bc).IsSymm := by
  rw [widebandGroupAdmittance_def]
  exact blockDiagonal_imag_isSymm fun g ↦
    widebandGroupSusceptanceBlock_isSymm alpha1 beta1 alpha2 beta2 omega (hBc g)

/-- Every entry of the lossless group-connected BD-RIS admittance matrix has zero real part. -/
theorem widebandGroupAdmittance_re_eq_zero {G Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) (p q : Fin Mbar × Fin G) :
    (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 omega Bc p q).re = 0 := by
  rw [widebandGroupAdmittance_def]
  exact blockDiagonal_imag_re_eq_zero _ p q

/-- Entrywise real part of the lossless group-connected BD-RIS admittance matrix is zero. -/
theorem widebandGroupAdmittance_map_re {G Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 omega Bc).map Complex.re = 0 := by
  ext p q; exact widebandGroupAdmittance_re_eq_zero alpha1 beta1 alpha2 beta2 omega Bc p q

private lemma natAbs_sub_comm (a b : ℕ) :
    Int.natAbs ((b : ℤ) - (a : ℤ)) = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  rw [← Int.natAbs_neg, neg_sub]

/-- Tridiagonal affine frequency scaling preserves matrix symmetry for forest components. -/
theorem widebandForestComponent_isSymm {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    {Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ} (hBc : Bc.IsSymm) :
    (widebandForestComponent alpha1 beta1 alpha2 beta2 omega Bc).IsSymm := by
  ext m m'
  simp only [Matrix.transpose_apply, widebandForestComponent_apply, natAbs_sub_comm m.1 m'.1,
    hBc.apply m m']

/-- Each nodal susceptance block of a forest-connected BD-RIS is symmetric when `Bc` is. -/
theorem widebandForestSusceptanceBlock_isSymm {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    {Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ} (hBc : Bc.IsSymm) :
    (widebandForestSusceptanceBlock alpha1 beta1 alpha2 beta2 omega Bc).IsSymm := by
  rw [widebandForestSusceptanceBlock_def, groupLaplacian_isSymm_iff]
  exact widebandForestComponent_isSymm alpha1 beta1 alpha2 beta2 omega hBc

/-- The full block-diagonal admittance matrix of a forest-connected BD-RIS is symmetric when each
group's center-frequency component matrix is symmetric. -/
theorem widebandForestAdmittance_isSymm {G Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    {Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ} (hBc : ∀ g, (Bc g).IsSymm) :
    (widebandForestAdmittance alpha1 beta1 alpha2 beta2 omega Bc).IsSymm := by
  rw [widebandForestAdmittance_def]
  exact blockDiagonal_imag_isSymm fun g ↦
    widebandForestSusceptanceBlock_isSymm alpha1 beta1 alpha2 beta2 omega (hBc g)

/-- Every entry of the lossless forest-connected BD-RIS admittance matrix has zero real part. -/
theorem widebandForestAdmittance_re_eq_zero {G Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) (p q : Fin Mbar × Fin G) :
    (widebandForestAdmittance alpha1 beta1 alpha2 beta2 omega Bc p q).re = 0 := by
  rw [widebandForestAdmittance_def]
  exact blockDiagonal_imag_re_eq_zero _ p q

/-- Entrywise real part of the lossless forest-connected BD-RIS admittance matrix is zero. -/
theorem widebandForestAdmittance_map_re {G Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    (widebandForestAdmittance alpha1 beta1 alpha2 beta2 omega Bc).map Complex.re = 0 := by
  ext p q; exact widebandForestAdmittance_re_eq_zero alpha1 beta1 alpha2 beta2 omega Bc p q

/-- When `0 ∈ [Bmin, Bmax]`, every forest-connected susceptance component matrix is also a valid
group-connected susceptance component matrix. -/
theorem IsForestConnectedSusceptance.isGroupConnectedSusceptance {Mbar : ℕ} {Bmin Bmax : ℝ}
    {Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ} (h0 : (0 : ℝ) ∈ Set.Icc Bmin Bmax)
    (hF : IsForestConnectedSusceptance Bmin Bmax Bbar) :
    IsGroupConnectedSusceptance Bmin Bmax Bbar := by
  rw [isForestConnectedSusceptance_iff] at hF
  rw [isGroupConnectedSusceptance_iff]
  refine ⟨hF.1, fun m m' ↦ ?_⟩
  by_cases hband : Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) ≤ 1
  · exact hF.2.2 m m' hband
  · have hzero := hF.2.1 m m' (lt_of_not_ge hband)
    simpa [hzero] using h0

private theorem isForestConnectedSusceptance_iff_of_le_two {Mbar : ℕ} (hM : Mbar ≤ 2)
    (Bmin Bmax : ℝ) (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    IsForestConnectedSusceptance Bmin Bmax Bbar ↔
      IsGroupConnectedSusceptance Bmin Bmax Bbar := by
  rw [isForestConnectedSusceptance_iff, isGroupConnectedSusceptance_iff]
  constructor
  · rintro ⟨hsym, _, hbox⟩; exact ⟨hsym, fun m m' ↦ hbox m m' (by omega)⟩
  · rintro ⟨hsym, hbox⟩; exact ⟨hsym, fun _ _ _ ↦ by omega, fun m m' _ ↦ hbox m m'⟩

private theorem widebandForestAdmittance_eq_group_of_le_two {G Mbar : ℕ} (hM : Mbar ≤ 2)
    (alpha1 beta1 alpha2 beta2 omega : ℝ) (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandForestAdmittance alpha1 beta1 alpha2 beta2 omega Bc =
      widebandGroupAdmittance alpha1 beta1 alpha2 beta2 omega Bc := by
  rw [widebandForestAdmittance_def, widebandGroupAdmittance_def]
  congr 1; funext g; congr 2
  rw [widebandForestSusceptanceBlock_def, widebandGroupSusceptanceBlock_def]
  congr 1; ext m m'
  simp only [widebandForestComponent_apply, widebandGroupComponent_apply]
  split_ifs with hgt
  · omega
  · rfl

/-- For group size `1`, the group-connected circuit complexity equals `G`. -/
@[simp]
theorem groupConnectedComplexity_one_right (G : ℕ) :
    groupConnectedComplexity G 1 = G := by
  rw [groupConnectedComplexity_def]; norm_num

/-- For group size `1`, the forest-connected circuit complexity equals `G`. -/
@[simp]
theorem forestConnectedComplexity_one_right (G : ℕ) :
    forestConnectedComplexity G 1 = G := by
  rw [forestConnectedComplexity_def]; norm_num

/-- For group size `1`, forest-connected and group-connected susceptance predicates coincide. -/
theorem isForestConnectedSusceptance_fin1_iff (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin 1) (Fin 1) ℝ) :
    IsForestConnectedSusceptance Bmin Bmax Bbar ↔
      IsGroupConnectedSusceptance Bmin Bmax Bbar :=
  isForestConnectedSusceptance_iff_of_le_two (by omega) Bmin Bmax Bbar

/-- For group size `1`, wideband forest-connected and group-connected admittance matrices
coincide. -/
theorem widebandForestAdmittance_fin1_eq_group {G : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin 1) (Fin 1) ℝ) :
    widebandForestAdmittance alpha1 beta1 alpha2 beta2 omega Bc =
      widebandGroupAdmittance alpha1 beta1 alpha2 beta2 omega Bc :=
  widebandForestAdmittance_eq_group_of_le_two (by omega) alpha1 beta1 alpha2 beta2 omega Bc

/-- For group size `1`, the group-connected wideband admittance matrix is diagonal. -/
theorem widebandGroupAdmittance_fin1_isDiag {G : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix.IsDiag (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 omega Bc) := by
  rw [widebandGroupAdmittance_def]
  intro ⟨m, g⟩ ⟨m', g'⟩ hne
  have hgg : g ≠ g' := fun heq ↦ hne (Prod.ext (Fin.eq_of_val_eq (by omega)) heq)
  simp [Matrix.blockDiagonal_apply, hgg]

/-- For a single group `G = 1`, group-connected complexity equals `M * (M + 1) / 2`. -/
theorem groupConnectedComplexity_one_left (M : ℕ) :
    groupConnectedComplexity 1 M = M * (M + 1) / 2 := by
  rw [groupConnectedComplexity_def, mul_one]

/-- For a single group `G = 1`, forest-connected complexity equals `2 * M - 1`. -/
theorem forestConnectedComplexity_one_left (M : ℕ) :
    forestConnectedComplexity 1 M = 2 * M - 1 := by
  rw [forestConnectedComplexity_def, mul_one]

/-- For group size `2`, group-connected circuit complexity equals `3 * G`. -/
@[simp]
theorem groupConnectedComplexity_two_right (G : ℕ) :
    groupConnectedComplexity G 2 = 3 * G := by
  rw [groupConnectedComplexity_def]

/-- For group size `2`, forest-connected circuit complexity equals `3 * G`. -/
@[simp]
theorem forestConnectedComplexity_two_right (G : ℕ) :
    forestConnectedComplexity G 2 = 3 * G := by
  rw [forestConnectedComplexity_def]

/-- For group size `2`, forest-connected and group-connected circuit complexities are equal. -/
theorem forestConnectedComplexity_two_eq_group (G : ℕ) :
    forestConnectedComplexity G 2 = groupConnectedComplexity G 2 := by simp

/-- For group size `2`, forest-connected and group-connected susceptance predicates coincide. -/
theorem isForestConnectedSusceptance_fin2_iff (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin 2) (Fin 2) ℝ) :
    IsForestConnectedSusceptance Bmin Bmax Bbar ↔
      IsGroupConnectedSusceptance Bmin Bmax Bbar :=
  isForestConnectedSusceptance_iff_of_le_two (by omega) Bmin Bmax Bbar

/-- For group size `2`, wideband forest-connected and group-connected admittance matrices
coincide. -/
theorem widebandForestAdmittance_fin2_eq_group {G : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin 2) (Fin 2) ℝ) :
    widebandForestAdmittance alpha1 beta1 alpha2 beta2 omega Bc =
      widebandGroupAdmittance alpha1 beta1 alpha2 beta2 omega Bc :=
  widebandForestAdmittance_eq_group_of_le_two (by omega) alpha1 beta1 alpha2 beta2 omega Bc

/-- For `1 ≤ G` and `3 ≤ Mbar`, forest-connected complexity is strictly smaller than
group-connected complexity. -/
theorem forestConnectedComplexity_lt_groupConnectedComplexity {G Mbar : ℕ}
    (hG : 1 ≤ G) (hM : 3 ≤ Mbar) :
    forestConnectedComplexity G Mbar < groupConnectedComplexity G Mbar := by
  rw [forestConnectedComplexity_def, groupConnectedComplexity_def]
  refine Nat.mul_lt_mul_of_pos_right ?_ (by omega)
  have h1 : 2 * Mbar - 1 + 1 = 2 * Mbar := by omega
  have hsq : 2 * (2 * Mbar) ≤ Mbar * (Mbar + 1) := by nlinarith
  have hdiv : 2 * Mbar ≤ Mbar * (Mbar + 1) / 2 := by
    have hmul := Nat.div_le_div_right (c := 2) hsq
    rwa [Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at hmul
  omega

/-- For `G = 2` and `Mbar = 3`, group-connected complexity equals `12`. -/
theorem groupConnectedComplexity_two_three :
    groupConnectedComplexity 2 3 = 12 := by
  rw [groupConnectedComplexity_def]

/-- For `G = 2` and `Mbar = 3`, forest-connected complexity equals `10`. -/
theorem forestConnectedComplexity_two_three :
    forestConnectedComplexity 2 3 = 10 := by
  rw [forestConnectedComplexity_def]

/-- There exists an explicit `3 × 3` symmetric susceptance matrix in `[-1, 1]` that satisfies
the group-connected constraint without satisfying the forest-connected tridiagonal constraint. -/
theorem exists_groupConnected_not_forestConnected :
    ∃ Bbar : Matrix (Fin 3) (Fin 3) ℝ,
      IsGroupConnectedSusceptance (-1) 1 Bbar ∧ ¬ IsForestConnectedSusceptance (-1) 1 Bbar := by
  refine ⟨!![0, 0, 1; 0, 0, 0; 1, 0, 0], ?_, ?_⟩
  · rw [isGroupConnectedSusceptance_iff]
    refine ⟨?_, fun i j ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> norm_num
  · rw [isForestConnectedSusceptance_iff]
    rintro ⟨_, hzero, _⟩
    have h02 := hzero 0 2 (by decide)
    norm_num at h02

/-! ### Lumped LC-Varactor Circuit Model -/

private lemma inv_I_mul_ofReal {r : ℝ} (hr : r ≠ 0) :
    1 / (Complex.I * (r : ℂ)) = Complex.I * ((-1 / r : ℝ) : ℂ) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  apply div_eq_of_eq_mul (mul_ne_zero Complex.I_ne_zero hrc)
  push_cast
  calc
    (1 : ℂ) = -(Complex.I ^ 2) * ((r : ℂ) * (r : ℂ)⁻¹) := by
      rw [Complex.I_sq, mul_inv_cancel₀ hrc]; ring
    _ = Complex.I * (-1 / (r : ℂ)) * (Complex.I * (r : ℂ)) := by ring

private lemma complex_lumped_denom_eq {omega L2 C : ℝ} (hω : omega ≠ 0) (hC : C ≠ 0) :
    Complex.I * (omega : ℂ) * (L2 : ℂ) + 1 / (Complex.I * (omega : ℂ) * (C : ℂ)) =
      Complex.I * (((omega ^ 2 * L2 * C - 1) / (omega * C) : ℝ) : ℂ) := by
  have hωC : omega * C ≠ 0 := mul_ne_zero hω hC
  rw [mul_assoc Complex.I (omega : ℂ) (C : ℂ), ← Complex.ofReal_mul, inv_I_mul_ofReal hωC,
    mul_assoc Complex.I (omega : ℂ) (L2 : ℂ), ← Complex.ofReal_mul, ← mul_add,
    ← Complex.ofReal_add]
  congr 2
  field_simp
  ring

/-- Under non-resonant physical parameters, the lumped LC-varactor branch admittance is purely
imaginary and equals `I * (-1 / (omega * L1) + omega * C / (1 - omega ^ 2 * L2 * C))`. -/
theorem lumpedAdmittance_eq_I_mul {L1 L2 omega C : ℝ}
    (hω : omega ≠ 0) (hL1 : L1 ≠ 0) (hC : C ≠ 0) (hres : 1 - omega ^ 2 * L2 * C ≠ 0) :
    lumpedAdmittance L1 L2 omega C =
      Complex.I * ((-1 / (omega * L1) + omega * C / (1 - omega ^ 2 * L2 * C) : ℝ) : ℂ) := by
  have hωL1 : omega * L1 ≠ 0 := mul_ne_zero hω hL1
  have hnum : (omega ^ 2 * L2 * C - 1) / (omega * C) ≠ 0 :=
    div_ne_zero (by intro h; apply hres; linarith) (mul_ne_zero hω hC)
  rw [lumpedAdmittance_def, mul_assoc Complex.I (omega : ℂ) (L1 : ℂ), ← Complex.ofReal_mul,
    inv_I_mul_ofReal hωL1, complex_lumped_denom_eq hω hC, inv_I_mul_ofReal hnum, ← mul_add,
    ← Complex.ofReal_add]
  congr 2
  have hωC : omega * C ≠ 0 := mul_ne_zero hω hC
  have hneg : omega ^ 2 * L2 * C - 1 = -(1 - omega ^ 2 * L2 * C) := by ring
  rw [hneg]
  field_simp

/-- The lumped LC-varactor branch admittance is lossless (has zero real part). -/
theorem lumpedAdmittance_re_eq_zero {L1 L2 omega C : ℝ}
    (hω : omega ≠ 0) (hL1 : L1 ≠ 0) (hC : C ≠ 0) (hres : 1 - omega ^ 2 * L2 * C ≠ 0) :
    (lumpedAdmittance L1 L2 omega C).re = 0 := by
  rw [lumpedAdmittance_eq_I_mul hω hL1 hC hres, Complex.mul_re]
  simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_self]

/-- Imaginary part (susceptance) of the lumped LC-varactor branch admittance. -/
theorem lumpedAdmittance_im {L1 L2 omega C : ℝ}
    (hω : omega ≠ 0) (hL1 : L1 ≠ 0) (hC : C ≠ 0) (hres : 1 - omega ^ 2 * L2 * C ≠ 0) :
    (lumpedAdmittance L1 L2 omega C).im =
      -1 / (omega * L1) + omega * C / (1 - omega ^ 2 * L2 * C) := by
  rw [lumpedAdmittance_eq_I_mul hω hL1 hC hres, Complex.mul_im]
  simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add]

/-- The lumped LC-varactor branch admittance equals `I` times its susceptance. -/
theorem lumpedAdmittance_eq_I_mul_im {L1 L2 omega C : ℝ}
    (hω : omega ≠ 0) (hL1 : L1 ≠ 0) (hC : C ≠ 0) (hres : 1 - omega ^ 2 * L2 * C ≠ 0) :
    lumpedAdmittance L1 L2 omega C =
      Complex.I * ((lumpedAdmittance L1 L2 omega C).im : ℂ) := by
  rw [lumpedAdmittance_im hω hL1 hC hres]
  exact lumpedAdmittance_eq_I_mul hω hL1 hC hres

/-- Non-vanishing of the inverted capacitance `invCapacitance`. -/
theorem invCapacitance_ne_zero {L1 L2 omegac Bc : ℝ}
    (hD : omegac ^ 2 * L2 + omegac / (Bc + 1 / (omegac * L1)) ≠ 0) :
    invCapacitance L1 L2 omegac Bc ≠ 0 := by
  rw [invCapacitance_def]; exact inv_ne_zero hD

private lemma one_sub_sq_mul_invCapacitance_eq {L1 L2 omegac Bc : ℝ}
    (hB : Bc + 1 / (omegac * L1) ≠ 0)
    (hD : omegac ^ 2 * L2 + omegac / (Bc + 1 / (omegac * L1)) ≠ 0) :
    1 - omegac ^ 2 * L2 * invCapacitance L1 L2 omegac Bc =
      (omegac / (Bc + 1 / (omegac * L1))) /
        (omegac ^ 2 * L2 + omegac / (Bc + 1 / (omegac * L1))) := by
  set S := Bc + 1 / (omegac * L1)
  set D := omegac ^ 2 * L2 + omegac / S
  have hS : S ≠ 0 := hB
  have hD' : D ≠ 0 := hD
  rw [invCapacitance_def]
  change 1 - omegac ^ 2 * L2 * D⁻¹ = (omegac / S) / D
  field_simp
  dsimp only [D]
  field_simp
  ring

/-- Non-vanishing of the series resonance denominator `1 - omegac ^ 2 * L2 * C` at
`invCapacitance`. -/
theorem one_sub_sq_mul_invCapacitance_ne_zero {L1 L2 omegac Bc : ℝ}
    (hωc : omegac ≠ 0) (hB : Bc + 1 / (omegac * L1) ≠ 0)
    (hD : omegac ^ 2 * L2 + omegac / (Bc + 1 / (omegac * L1)) ≠ 0) :
    1 - omegac ^ 2 * L2 * invCapacitance L1 L2 omegac Bc ≠ 0 := by
  rw [one_sub_sq_mul_invCapacitance_eq hB hD]
  exact div_ne_zero (div_ne_zero hωc hB) hD

/-- Evaluating the lumped circuit susceptance at `invCapacitance` recovers the target center
susceptance `Bc`. -/
theorem lumpedAdmittance_im_invCapacitance {L1 L2 omegac Bc : ℝ}
    (hωc : omegac ≠ 0) (hL1 : L1 ≠ 0) (hB : Bc + 1 / (omegac * L1) ≠ 0)
    (hD : omegac ^ 2 * L2 + omegac / (Bc + 1 / (omegac * L1)) ≠ 0) :
    (lumpedAdmittance L1 L2 omegac (invCapacitance L1 L2 omegac Bc)).im = Bc := by
  have hC := invCapacitance_ne_zero hD
  have hres := one_sub_sq_mul_invCapacitance_ne_zero hωc hB hD
  rw [lumpedAdmittance_im hωc hL1 hC hres, one_sub_sq_mul_invCapacitance_eq hB hD,
    invCapacitance_def]
  set S := Bc + 1 / (omegac * L1)
  set D := omegac ^ 2 * L2 + omegac / S
  have hS : S ≠ 0 := hB
  have hD' : D ≠ 0 := hD
  have hωL1 : omegac * L1 ≠ 0 := mul_ne_zero hωc hL1
  have hterm : omegac * D⁻¹ / ((omegac / S) / D) = S := by
    field_simp
  rw [hterm]
  dsimp only [S]
  ring

/-- Uniqueness of the center-frequency capacitance inversion: any capacitance realizing `Bc` at
`omegac` equals `invCapacitance L1 L2 omegac Bc`. -/
theorem invCapacitance_unique {L1 L2 omegac C Bc : ℝ}
    (hωc : omegac ≠ 0) (hL1 : L1 ≠ 0) (hC : C ≠ 0) (hres : 1 - omegac ^ 2 * L2 * C ≠ 0)
    (him : (lumpedAdmittance L1 L2 omegac C).im = Bc) :
    Bc + 1 / (omegac * L1) ≠ 0 ∧ C = invCapacitance L1 L2 omegac Bc := by
  rw [lumpedAdmittance_im hωc hL1 hC hres] at him
  have hωL1 : omegac * L1 ≠ 0 := mul_ne_zero hωc hL1
  have hsum : Bc + 1 / (omegac * L1) = omegac * C / (1 - omegac ^ 2 * L2 * C) := by
    rw [← him]; field_simp; ring
  have hB : Bc + 1 / (omegac * L1) ≠ 0 := by
    rw [hsum]; exact div_ne_zero (mul_ne_zero hωc hC) hres
  refine ⟨hB, ?_⟩
  rw [invCapacitance_def, hsum]
  have hinv : omegac ^ 2 * L2 + omegac / (omegac * C / (1 - omegac ^ 2 * L2 * C)) = C⁻¹ := by
    field_simp; ring
  rw [hinv, inv_inv]

/-- Substituting `invCapacitance` into `lumpedAdmittance` yields `exactSusceptance`. -/
theorem lumpedAdmittance_im_eq_exactSusceptance {L1 L2 omegac Bc omega : ℝ}
    (hω : omega ≠ 0) (hωc : omegac ≠ 0) (hL1 : L1 ≠ 0)
    (hB : Bc + 1 / (omegac * L1) ≠ 0)
    (hD : omegac ^ 2 * L2 + omegac / (Bc + 1 / (omegac * L1)) ≠ 0)
    (hres : omegac - (omega ^ 2 - omegac ^ 2) * L2 * (Bc + 1 / (omegac * L1)) ≠ 0) :
    (lumpedAdmittance L1 L2 omega (invCapacitance L1 L2 omegac Bc)).im =
      exactSusceptance L1 L2 omegac Bc omega := by
  set S := Bc + 1 / (omegac * L1)
  set D := omegac ^ 2 * L2 + omegac / S
  have hS : S ≠ 0 := hB
  have hD' : D ≠ 0 := hD
  have hres_eq : 1 - omega ^ 2 * L2 * invCapacitance L1 L2 omegac Bc =
      (omegac - (omega ^ 2 - omegac ^ 2) * L2 * S) / (S * D) := by
    rw [invCapacitance_def]
    change 1 - omega ^ 2 * L2 * D⁻¹ = (omegac - (omega ^ 2 - omegac ^ 2) * L2 * S) / (S * D)
    field_simp
    dsimp only [D]
    field_simp
    ring
  have hres' : 1 - omega ^ 2 * L2 * invCapacitance L1 L2 omegac Bc ≠ 0 := by
    rw [hres_eq]; exact div_ne_zero hres (mul_ne_zero hS hD')
  rw [lumpedAdmittance_im hω hL1 (invCapacitance_ne_zero hD) hres', hres_eq, invCapacitance_def,
    exactSusceptance_def]
  change -1 / (omega * L1) +
      omega * D⁻¹ / ((omegac - (omega ^ 2 - omegac ^ 2) * L2 * S) / (S * D)) =
    (((omega ^ 2 - omegac ^ 2) * L2 + omega ^ 2 * L1) * S - omegac) /
      (omega * L1 * (omegac - (omega ^ 2 - omegac ^ 2) * L2 * S))
  have hωL1 : omega * L1 ≠ 0 := mul_ne_zero hω hL1
  have hωcL1 : omegac * L1 ≠ 0 := mul_ne_zero hωc hL1
  have hN : omegac - (omega ^ 2 - omegac ^ 2) * L2 * S ≠ 0 := hres
  have hterm : omega * D⁻¹ / ((omegac - (omega ^ 2 - omegac ^ 2) * L2 * S) / (S * D)) =
      omega * S / (omegac - (omega ^ 2 - omegac ^ 2) * L2 * S) := by
    field_simp
  rw [hterm, div_add_div _ _ hωL1 hN]
  simp only [S]
  field_simp [hωL1, hωcL1, hres]
  ring

/-- Evaluating `exactSusceptance` at the center frequency `omegac` returns `Bc`. -/
theorem exactSusceptance_self {L1 L2 omegac Bc : ℝ} (hωc : omegac ≠ 0) (hL1 : L1 ≠ 0) :
    exactSusceptance L1 L2 omegac Bc omegac = Bc := by
  rw [exactSusceptance_def]
  field_simp [hωc, hL1]
  ring

/-- In the physical sub-resonant regime (`omegac ^ 2 * L2 * C < 1` and `omega ^ 2 * L2 * C < 1`),
all circuit denominators are simultaneously nonzero and `exactSusceptance` agrees with the
lumped admittance susceptance. -/
theorem exactSusceptance_subresonant {L1 L2 omegac omega C : ℝ}
    (hω : 0 < omega) (hωc : 0 < omegac) (hL1 : 0 < L1) (hL2 : 0 ≤ L2) (hC : 0 < C)
    (hsub_c : omegac ^ 2 * L2 * C < 1) (hsub : omega ^ 2 * L2 * C < 1) :
    let Bc := (lumpedAdmittance L1 L2 omegac C).im
    Bc + 1 / (omegac * L1) ≠ 0 ∧
      omegac ^ 2 * L2 + omegac / (Bc + 1 / (omegac * L1)) ≠ 0 ∧
      omegac - (omega ^ 2 - omegac ^ 2) * L2 * (Bc + 1 / (omegac * L1)) ≠ 0 ∧
      C = invCapacitance L1 L2 omegac Bc ∧
      (lumpedAdmittance L1 L2 omega C).im = exactSusceptance L1 L2 omegac Bc omega := by
  have hres_c : 1 - omegac ^ 2 * L2 * C ≠ 0 := sub_ne_zero.mpr hsub_c.ne'
  have hres : 1 - omega ^ 2 * L2 * C ≠ 0 := sub_ne_zero.mpr hsub.ne'
  obtain ⟨hB, hCinv⟩ := invCapacitance_unique hωc.ne' hL1.ne' hC.ne' hres_c rfl
  have hsum : (lumpedAdmittance L1 L2 omegac C).im + 1 / (omegac * L1) =
      omegac * C / (1 - omegac ^ 2 * L2 * C) := by
    rw [lumpedAdmittance_im hωc.ne' hL1.ne' hC.ne' hres_c]
    have hωcL1 : omegac * L1 ≠ 0 := mul_ne_zero hωc.ne' hL1.ne'
    field_simp; ring
  have hBpos : 0 < (lumpedAdmittance L1 L2 omegac C).im + 1 / (omegac * L1) := by
    rw [hsum]; exact div_pos (mul_pos hωc hC) (sub_pos.mpr hsub_c)
  have hDpos : 0 < omegac ^ 2 * L2 +
      omegac / ((lumpedAdmittance L1 L2 omegac C).im + 1 / (omegac * L1)) := by
    have h1 : 0 ≤ omegac ^ 2 * L2 := mul_nonneg (sq_nonneg _) hL2
    have h2 : 0 < omegac / ((lumpedAdmittance L1 L2 omegac C).im + 1 / (omegac * L1)) :=
      div_pos hωc hBpos
    linarith
  have hres_eq : omegac - (omega ^ 2 - omegac ^ 2) * L2 *
        ((lumpedAdmittance L1 L2 omegac C).im + 1 / (omegac * L1)) =
      omegac * (1 - omega ^ 2 * L2 * C) / (1 - omegac ^ 2 * L2 * C) := by
    rw [hsum]; field_simp; ring
  have hres_pos : 0 < omegac - (omega ^ 2 - omegac ^ 2) * L2 *
      ((lumpedAdmittance L1 L2 omegac C).im + 1 / (omegac * L1)) := by
    rw [hres_eq]; exact div_pos (mul_pos hωc (sub_pos.mpr hsub)) (sub_pos.mpr hsub_c)
  refine ⟨hB, hDpos.ne', hres_pos.ne', hCinv, ?_⟩
  have hmain := lumpedAdmittance_im_eq_exactSusceptance hω.ne' hωc.ne' hL1.ne' hB hDpos.ne'
    hres_pos.ne'
  simpa [← hCinv] using hmain

/-- Concrete rational witness in the sub-resonant physical regime demonstrating strict frequency
coupling between distinct angular frequencies `omegac = 1 / 2` and `omega = 3 / 5`. -/
theorem exactSusceptance_subresonant_witness :
    let L1 : ℝ := 5 / 2
    let L2 : ℝ := 7 / 10
    let C : ℝ := 1 / 2
    let omegac : ℝ := 1 / 2
    let omega : ℝ := 3 / 5
    let Bc := (lumpedAdmittance L1 L2 omegac C).im
    (lumpedAdmittance L1 L2 omega C).im = exactSusceptance L1 L2 omegac Bc omega ∧
      exactSusceptance L1 L2 omegac Bc omegac ≠ exactSusceptance L1 L2 omegac Bc omega := by
  intro L1 L2 C omegac omega Bc
  have hw := exactSusceptance_subresonant (L1 := L1) (L2 := L2) (omegac := omegac)
    (omega := omega) (C := C) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hw.2.2.2.2, ?_⟩
  rw [exactSusceptance_self (by norm_num) (by norm_num), ← hw.2.2.2.2]
  have hc : Bc = -192 / 365 := by
    change (lumpedAdmittance L1 L2 omegac C).im = -192 / 365
    rw [lumpedAdmittance_im (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [L1, L2, C, omegac]
  have ho : (lumpedAdmittance L1 L2 omega C).im = -424 / 1311 := by
    rw [lumpedAdmittance_im (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [L1, L2, C, omega]
  rw [hc, ho]; norm_num

/-! ### Linearized Wideband Model and Discrete Codebook -/

/-- Values of an affine function `omega ↦ alpha * omega + beta` at two distinct frequencies
`omega1 ≠ omega2` uniquely determine its slope `alpha` and intercept `beta`. -/
theorem affine_eq_of_two_points {alpha1 beta1 alpha2 beta2 omega1 omega2 : ℝ}
    (hω : omega1 ≠ omega2)
    (h1 : alpha1 * omega1 + beta1 = alpha2 * omega1 + beta2)
    (h2 : alpha1 * omega2 + beta1 = alpha2 * omega2 + beta2) :
    alpha1 = alpha2 ∧ beta1 = beta2 := by
  have hdiff : (alpha1 - alpha2) * (omega1 - omega2) = 0 := by linarith
  have halpha : alpha1 = alpha2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hω))
  refine ⟨halpha, ?_⟩
  subst halpha; linarith

/-- Any two prescribed values `y1, y2` at distinct frequencies `omega1 ≠ omega2` determine a
unique affine line `omega ↦ alpha * omega + beta`. -/
theorem exists_affine_through_two_points {omega1 omega2 : ℝ} (hω : omega1 ≠ omega2) (y1 y2 : ℝ) :
    ∃! p : ℝ × ℝ, p.1 * omega1 + p.2 = y1 ∧ p.1 * omega2 + p.2 = y2 := by
  let a := (y1 - y2) / (omega1 - omega2)
  let b := y1 - a * omega1
  have hne : omega1 - omega2 ≠ 0 := sub_ne_zero.mpr hω
  have ha : a * omega1 + b = y1 := by dsimp only [a, b]; ring
  have hb : a * omega2 + b = y2 := by dsimp only [a, b]; field_simp; ring
  refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨h1, h2⟩
  obtain ⟨h1', h2'⟩ := affine_eq_of_two_points hω (h1.trans ha.symm) (h2.trans hb.symm)
  exact Prod.ext h1' h2'

/-- Under the narrowband specialization `alpha1 = 0, beta1 = 1, alpha2 = 0, beta2 = 0`, the
linearized susceptance reduces to the center-frequency value `Bc`. -/
theorem linearSusceptance_freqIndep (Bc omega : ℝ) :
    linearSusceptance 0 1 0 0 Bc omega = Bc := by
  rw [linearSusceptance_def]; ring

/-- Under the narrowband specialization, the wideband group component matrix reduces to `Bc`. -/
@[simp]
theorem widebandGroupComponent_freqIndep {Mbar : ℕ} (omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandGroupComponent 0 1 0 0 omega Bc = Bc := by
  ext m m'; simp [widebandGroupComponent_apply]

/-- Under the narrowband specialization, the wideband group susceptance block reduces to
`groupLaplacian Bc`. -/
@[simp]
theorem widebandGroupSusceptanceBlock_freqIndep {Mbar : ℕ} (omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandGroupSusceptanceBlock 0 1 0 0 omega Bc = groupLaplacian Bc := by
  rw [widebandGroupSusceptanceBlock_def, widebandGroupComponent_freqIndep]

/-- Under the narrowband specialization, the wideband group-connected admittance matrix is
frequency-independent. -/
theorem widebandGroupAdmittance_freqIndep {G Mbar : ℕ} (omega1 omega2 : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandGroupAdmittance 0 1 0 0 omega1 Bc =
      widebandGroupAdmittance 0 1 0 0 omega2 Bc := by
  simp [widebandGroupAdmittance_def]

/-- Under the narrowband specialization on a tridiagonal center-frequency component matrix `Bc`,
the wideband forest component matrix reduces to `Bc`. -/
theorem widebandForestComponent_freqIndep {Mbar : ℕ} (omega : ℝ)
    {Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ}
    (htrid : ∀ m m' : Fin Mbar, 1 < Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) → Bc m m' = 0) :
    widebandForestComponent 0 1 0 0 omega Bc = Bc := by
  ext m m'
  simp only [widebandForestComponent_apply]
  split_ifs with hgt
  · exact (htrid m m' hgt).symm
  · ring

/-- Under the narrowband specialization on a tridiagonal component matrix `Bc`, the wideband
forest susceptance block reduces to `groupLaplacian Bc`. -/
theorem widebandForestSusceptanceBlock_freqIndep {Mbar : ℕ} (omega : ℝ)
    {Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ}
    (htrid : ∀ m m' : Fin Mbar, 1 < Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) → Bc m m' = 0) :
    widebandForestSusceptanceBlock 0 1 0 0 omega Bc = groupLaplacian Bc := by
  rw [widebandForestSusceptanceBlock_def, widebandForestComponent_freqIndep omega htrid]

/-- Under the narrowband specialization, the wideband forest-connected admittance matrix is
frequency-independent. -/
theorem widebandForestAdmittance_freqIndep {G Mbar : ℕ} (omega1 omega2 : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandForestAdmittance 0 1 0 0 omega1 Bc =
      widebandForestAdmittance 0 1 0 0 omega2 Bc := by
  rw [widebandForestAdmittance_def, widebandForestAdmittance_def]
  congr 1; funext g; congr 2
  rw [widebandForestSusceptanceBlock_def, widebandForestSusceptanceBlock_def]
  congr 1; ext m m'
  simp only [widebandForestComponent_apply]
  split_ifs <;> ring

/-- Under the narrowband specialization on tridiagonal center-frequency blocks, the wideband
forest-connected and group-connected admittance matrices coincide. -/
theorem widebandForestAdmittance_freqIndep_eq_group {G Mbar : ℕ} (omega : ℝ)
    {Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ}
    (htrid : ∀ g m m', 1 < Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) → Bc g m m' = 0) :
    widebandForestAdmittance 0 1 0 0 omega Bc =
      widebandGroupAdmittance 0 1 0 0 omega Bc := by
  rw [widebandForestAdmittance_def, widebandGroupAdmittance_def]
  congr 1; funext g
  simp [widebandForestSusceptanceBlock_freqIndep omega (htrid g)]

/-- The discrete `b`-bit uniform susceptance codebook is nonempty for every bit count `b`. -/
theorem discreteCodebook_nonempty (Bmin Bmax : ℝ) (b : ℕ) :
    (discreteCodebook Bmin Bmax b).Nonempty := by
  rw [discreteCodebook_def]
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.two_pow_pos b))⟩

private lemma two_pow_sub_one_pos {b : ℕ} (hb : 1 ≤ b) : (0 : ℝ) < (2 : ℝ) ^ b - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hb
  linarith

/-- The lower endpoint `Bmin` belongs to the discrete codebook for every bit resolution `b`. -/
theorem mem_discreteCodebook_Bmin (Bmin Bmax : ℝ) (b : ℕ) :
    Bmin ∈ discreteCodebook Bmin Bmax b := by
  rw [discreteCodebook_def]
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos b), ?_⟩
  simp

/-- For `1 ≤ b`, the upper endpoint `Bmax` belongs to the discrete codebook. -/
theorem mem_discreteCodebook_Bmax (Bmin Bmax : ℝ) {b : ℕ} (hb : 1 ≤ b) :
    Bmax ∈ discreteCodebook Bmin Bmax b := by
  rw [discreteCodebook_def]
  have hpos := Nat.two_pow_pos b
  refine Finset.mem_image.mpr ⟨2 ^ b - 1, Finset.mem_range.mpr (Nat.sub_lt hpos zero_lt_one), ?_⟩
  have hcast : ((2 ^ b - 1 : ℕ) : ℝ) = (2 : ℝ) ^ b - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hden : (2 : ℝ) ^ b - 1 ≠ 0 := (two_pow_sub_one_pos hb).ne'
  rw [hcast]
  field_simp
  ring

/-- When `Bmin ≤ Bmax` and `1 ≤ b`, every element of `discreteCodebook Bmin Bmax b` lies in the
closed interval `[Bmin, Bmax]`. -/
theorem mem_Icc_of_mem_discreteCodebook {Bmin Bmax : ℝ} (hB : Bmin ≤ Bmax) {b : ℕ} (hb : 1 ≤ b)
    {y : ℝ} (hy : y ∈ discreteCodebook Bmin Bmax b) :
    y ∈ Set.Icc Bmin Bmax := by
  rw [discreteCodebook_def] at hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  have hxlt : x < 2 ^ b := Finset.mem_range.mp hx
  have hxle : x ≤ 2 ^ b - 1 := Nat.le_pred_of_lt hxlt
  have hden : (0 : ℝ) < (2 : ℝ) ^ b - 1 := two_pow_sub_one_pos hb
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hx1 : (x : ℝ) ≤ (2 : ℝ) ^ b - 1 := by
    have hcast : ((2 ^ b - 1 : ℕ) : ℝ) = (2 : ℝ) ^ b - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt (Nat.two_pow_pos b)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hxle
  have hstep : 0 ≤ (Bmax - Bmin) / ((2 : ℝ) ^ b - 1) := div_nonneg (sub_nonneg.mpr hB) hden.le
  constructor
  · have hmul : 0 ≤ (Bmax - Bmin) / ((2 : ℝ) ^ b - 1) * (x : ℝ) := mul_nonneg hstep hx0
    linarith
  · have hmul : (Bmax - Bmin) / ((2 : ℝ) ^ b - 1) * (x : ℝ) ≤
        (Bmax - Bmin) / ((2 : ℝ) ^ b - 1) * ((2 : ℝ) ^ b - 1) :=
      mul_le_mul_of_nonneg_left hx1 hstep
    rw [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith

/-- Whenever `Bmin ≠ Bmax`, the `b`-bit discrete codebook contains exactly `2 ^ b` distinct
levels. -/
theorem card_discreteCodebook_of_ne {Bmin Bmax : ℝ} (hB : Bmin ≠ Bmax) (b : ℕ) :
    (discreteCodebook Bmin Bmax b).card = 2 ^ b := by
  rw [discreteCodebook_def]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (2 ^ b)
    · intro x _ y _ heq
      have hden : (2 : ℝ) ^ b - 1 ≠ 0 := (two_pow_sub_one_pos hb).ne'
      have hstep : (Bmax - Bmin) / ((2 : ℝ) ^ b - 1) ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr hB.symm) hden
      have hmul : (Bmax - Bmin) / ((2 : ℝ) ^ b - 1) * (x : ℝ) =
          (Bmax - Bmin) / ((2 : ℝ) ^ b - 1) * (y : ℝ) := by
        linarith
      exact Nat.cast_injective (mul_left_cancel₀ hstep hmul)

/-- Whenever `Bmin < Bmax`, the `b`-bit discrete codebook contains exactly `2 ^ b` distinct
levels. -/
theorem card_discreteCodebook {Bmin Bmax : ℝ} (hB : Bmin < Bmax) (b : ℕ) :
    (discreteCodebook Bmin Bmax b).card = 2 ^ b :=
  card_discreteCodebook_of_ne hB.ne b

end Papers.arxiv_2405_07297

