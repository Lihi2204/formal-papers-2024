module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Finite-Dimensional Dual Norming Lemmas

This module formalizes the finite-dimensional dual norming lemmas from Section 4 of Timur Oikhberg
and Mary Angelica Tursi, *Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`).

First, if a unit vector `z₀` in a real normed space norms a finite family of contractive linear
functionals `zStar i` (`‖zStar i‖ ≤ 1` and `zStar i z₀ = 1`), then `z₀` simultaneously norms every
nonnegative linear combination `∑ i, α i • zStar i`, with dual norm equal to `∑ i, α i`.

Second, for an upper-triangular `n × n` matrix `𝓣` with diagonal entries `lam i ∈ (1, 11/10]` and
rapidly decaying nonnegative superdiagonal entries `zeta i j ∈ [0, 9 ^ (4 - 3 * (j + 1))]` (indexed
on `Fin n` so the `1`-based column index is `(j : ℤ) + 1`), the unique solution `z₀` to `𝓣 z₀ = 1`
obtained by backward Gaussian elimination satisfies `z₀ k ∈ [4/5, 1]` for every coordinate `k`.
When `(Fin n → ℝ)` is identified with a normed space `Z` so that the rows of `𝓣` define contractive
functionals and `‖e z₀‖ = 1`, every functional `φ` with coordinates `beta i` satisfying
`|1 - beta i| ≤ 1/5` has dual norm `‖φ‖ = φ (e z₀) = ∑ i, beta i * z₀ i`. Moreover, for `2 ≤ n`,
perturbing the top-right entry `zeta 0 (n - 1)` while keeping `lam` and all other entries fixed
strictly changes the initial coordinate `z₀ 0`.

## Main declarations

- `sum_eq_norm_sum_smul`: dual norm of a nonnegative linear combination of contractive functionals
  attaining `1` at a common unit vector `z₀`.
- `upperTriDiagSolution`: backward-substitution solution `z₀ : Fin n → ℝ` to the upper-triangular
  linear system `lam i * z₀ i + ∑ j > i, zeta i j * z₀ j = 1`.
- `upperTriDiagSolution_def`, `upperTriDiagSolution_apply`, `upperTriDiagSolution_last`:
  unfolding and terminal-coordinate evaluation lemmas for `upperTriDiagSolution`.
- `upperTriDiagSolution_spec`, `eq_upperTriDiagSolution`, `existsUnique_upperTriDiagSolution`:
  existence and uniqueness of the solution to `𝓣 z = 1` whenever all diagonal entries are nonzero.
- `upperTriDiagSolution_mem_Icc`: uniform coordinate bounds
  `4 / 5 ≤ upperTriDiagSolution lam zeta k ≤ 1` under the Section 4 parameter bounds.
- `norm_dual_eq_apply_upperTriDiagSolution`, `norm_dual_eq_sum_mul_upperTriDiagSolution`,
  `norm_zStar_eq_one`: dual-norm evaluation on `[4/5, 6/5]^n` via forward substitution on `𝓣ᵀ`
  and norm-one consequence for each row functional `zStar k`.
- `upperTriDiagSolution_diff_zero_of_diff_last`: sensitivity of coordinate `0` of
  `upperTriDiagSolution` to changes in the `(0, n - 1)` entry for `2 ≤ n`.
- `exists_fin2_upperTriDiagSolution_witness`: concrete `n = 2` normed-space witness instantiating
  the upper-triangular bounds, dual-norm formula, and top-right entry sensitivity.

## Source correspondence

- `\label{l:fin_dim}` (`arXiv:2405.11148v1`, Section 4, lines 1179–1181): `sum_eq_norm_sum_smul`.
- `\label{l:near 1}` and `\label{eq:solve_for_z_n}` (`arXiv:2405.11148v1`, Section 4,
  lines 1187–1235): `upperTriDiagSolution`, `upperTriDiagSolution_spec`,
  `eq_upperTriDiagSolution`, `existsUnique_upperTriDiagSolution`, `upperTriDiagSolution_mem_Icc`,
  `norm_dual_eq_apply_upperTriDiagSolution`, `norm_dual_eq_sum_mul_upperTriDiagSolution`,
  `norm_zStar_eq_one`, `upperTriDiagSolution_diff_zero_of_diff_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_11148

/-! ### Nonnegative Linear Combinations of Norm-Attaining Contractive Functionals -/

section FinDimNorming

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- If `z₀ : Z` has unit norm and a finite family `zStar : Fin n → StrongDual ℝ Z` satisfies
`‖zStar i‖ ≤ 1` and `zStar i z₀ = 1` for every `i`, then for any nonnegative weights
`α : Fin n → ℝ`, the linear combination `∑ i, α i • zStar i` has dual norm `∑ i, α i` and attains
this norm at `z₀`. -/
theorem sum_eq_norm_sum_smul {z₀ : Z} (hz₀ : ‖z₀‖ = 1) {n : ℕ}
    {zStar : Fin n → StrongDual ℝ Z} (hzStar_norm : ∀ i, ‖zStar i‖ ≤ 1)
    (hzStar_eval : ∀ i, zStar i z₀ = 1) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) :
    ∑ i, α i = ‖∑ i, α i • zStar i‖ ∧
      ‖∑ i, α i • zStar i‖ = (∑ i, α i • zStar i) z₀ := by
  let φ : StrongDual ℝ Z := ∑ i, α i • zStar i
  have hφ_eval : φ z₀ = ∑ i, α i := by
    simp [φ, hzStar_eval]
  have h_upper : ‖φ‖ ≤ ∑ i, α i := by
    calc
      ‖φ‖ ≤ ∑ i, ‖α i • zStar i‖ := norm_sum_le Finset.univ fun i ↦ α i • zStar i
      _ = ∑ i, α i * ‖zStar i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα i)]
      _ ≤ ∑ i, α i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_of_le_one_right (hα i) (hzStar_norm i)
  have h_lower : ∑ i, α i ≤ ‖φ‖ := by
    calc
      ∑ i, α i = φ z₀ := hφ_eval.symm
      _ ≤ ‖φ z₀‖ := le_abs_self (φ z₀)
      _ ≤ ‖φ‖ * ‖z₀‖ := φ.le_opNorm z₀
      _ = ‖φ‖ := by rw [hz₀, mul_one]
  have h_eq : ∑ i, α i = ‖φ‖ := le_antisymm h_lower h_upper
  exact ⟨h_eq, h_eq.symm.trans hφ_eval.symm⟩

end FinDimNorming

/-! ### Backward Substitution for Upper-Triangular Systems -/

@[elab_as_elim]
private lemma fin_reverse_strong_induction {n : ℕ} {P : Fin n → Prop}
    (h : ∀ k, (∀ j, k < j → P j) → P k) (k : Fin n) : P k := by
  suffices ∀ d (k : Fin n), n - k.1 = d → P k from this (n - k.1) k rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro k hk
    exact h k fun j hkj ↦
      ih (n - j.1) (hk ▸ Nat.sub_lt_sub_left k.isLt hkj) j rfl

@[elab_as_elim]
private lemma fin_forward_strong_induction {n : ℕ} {P : Fin n → Prop}
    (h : ∀ k, (∀ i, i < k → P i) → P k) (k : Fin n) : P k := by
  suffices ∀ d (k : Fin n), k.1 = d → P k from this k.1 k rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro k hk
    exact h k fun i hik ↦ ih i.1 (hk ▸ hik) i rfl

/-- Solution `z₀ : Fin n → ℝ` to the upper-triangular system
`lam k * z₀ k + ∑ j > k, zeta k j * z₀ j = 1`, defined by backward Gaussian elimination from
`k = n - 1` down to `0`. -/
noncomputable def upperTriDiagSolution {n : ℕ} (lam : Fin n → ℝ)
    (zeta : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  (1 - ∑ j ∈ (Finset.univ.filter (k < ·)).attach,
    zeta k j.1 * upperTriDiagSolution lam zeta j.1) / lam k
termination_by n - k.1
decreasing_by
  exact Nat.sub_lt_sub_left k.isLt (Finset.mem_filter.mp j.2).2

/-- Backward-recursion formula for `upperTriDiagSolution lam zeta` at coordinate `k`. -/
theorem upperTriDiagSolution_apply {n : ℕ} (lam : Fin n → ℝ)
    (zeta : Fin n → Fin n → ℝ) (k : Fin n) :
    upperTriDiagSolution lam zeta k =
      (1 - ∑ j ∈ Finset.univ.filter (k < ·),
        zeta k j * upperTriDiagSolution lam zeta j) / lam k := by
  rw [upperTriDiagSolution]
  rw [Finset.sum_attach (Finset.univ.filter (k < ·))
    (fun j ↦ zeta k j * upperTriDiagSolution lam zeta j)]

/-- Function-level unfolding of `upperTriDiagSolution lam zeta`. -/
theorem upperTriDiagSolution_def {n : ℕ} (lam : Fin n → ℝ)
    (zeta : Fin n → Fin n → ℝ) :
    upperTriDiagSolution lam zeta = fun k ↦
      (1 - ∑ j ∈ Finset.univ.filter (k < ·),
        zeta k j * upperTriDiagSolution lam zeta j) / lam k := by
  ext k
  exact upperTriDiagSolution_apply lam zeta k

/-- At the last coordinate `Fin.last m`, `upperTriDiagSolution lam zeta` equals
`(lam (Fin.last m))⁻¹`. -/
@[simp, grind =]
theorem upperTriDiagSolution_last {m : ℕ} (lam : Fin (m + 1) → ℝ)
    (zeta : Fin (m + 1) → Fin (m + 1) → ℝ) :
    upperTriDiagSolution lam zeta (Fin.last m) = (lam (Fin.last m))⁻¹ := by
  rw [upperTriDiagSolution_apply]
  have hempty : Finset.univ.filter (Fin.last m < ·) = ∅ := by
    ext j
    simp [Fin.le_last]
  rw [hempty, Finset.sum_empty, sub_zero, one_div]

/-- Whenever all diagonal entries `lam i` are nonzero, `upperTriDiagSolution lam zeta` solves the
upper-triangular system `lam i * z₀ i + ∑ j > i, zeta i j * z₀ j = 1` for every `i : Fin n`. -/
theorem upperTriDiagSolution_spec {n : ℕ} {lam : Fin n → ℝ}
    (zeta : Fin n → Fin n → ℝ) (hlam : ∀ i, lam i ≠ 0) (i : Fin n) :
    lam i * upperTriDiagSolution lam zeta i +
      ∑ j ∈ Finset.univ.filter (i < ·), zeta i j * upperTriDiagSolution lam zeta j = 1 := by
  rw [upperTriDiagSolution_apply, mul_div_cancel₀ _ (hlam i), sub_add_cancel]

/-- Uniqueness of the solution to `lam i * z i + ∑ j > i, zeta i j * z j = 1` when all diagonal
entries `lam i` are nonzero. -/
theorem eq_upperTriDiagSolution {n : ℕ} {lam : Fin n → ℝ} {zeta : Fin n → Fin n → ℝ}
    (hlam : ∀ i, lam i ≠ 0) {z : Fin n → ℝ}
    (hz : ∀ i, lam i * z i + ∑ j ∈ Finset.univ.filter (i < ·), zeta i j * z j = 1) :
    z = upperTriDiagSolution lam zeta := by
  ext k
  induction k using fin_reverse_strong_induction with
  | h k ih =>
    have hsum : ∑ j ∈ Finset.univ.filter (k < ·), zeta k j * z j =
        ∑ j ∈ Finset.univ.filter (k < ·), zeta k j * upperTriDiagSolution lam zeta j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j (Finset.mem_filter.mp hj).2]
    have hzk : lam k * z k =
        1 - ∑ j ∈ Finset.univ.filter (k < ·), zeta k j * upperTriDiagSolution lam zeta j := by
      linarith [hz k, hsum]
    rw [upperTriDiagSolution_apply, eq_div_iff (hlam k), mul_comm]
    exact hzk

/-- Existence and uniqueness of a vector `z : Fin n → ℝ` solving
`lam i * z i + ∑ j > i, zeta i j * z j = 1` for all `i`, when `lam` has nonzero entries. -/
theorem existsUnique_upperTriDiagSolution {n : ℕ} {lam : Fin n → ℝ}
    (zeta : Fin n → Fin n → ℝ) (hlam : ∀ i, lam i ≠ 0) :
    ∃! z : Fin n → ℝ,
      ∀ i, lam i * z i + ∑ j ∈ Finset.univ.filter (i < ·), zeta i j * z j = 1 :=
  ⟨upperTriDiagSolution lam zeta, upperTriDiagSolution_spec zeta hlam,
    fun _ hz ↦ eq_upperTriDiagSolution hlam hz⟩

/-! ### Uniform Coordinate Bounds for `upperTriDiagSolution` -/

private lemma sum_Ico_zpow_nine_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Ico 1 n, (9 : ℝ) ^ (4 - 3 * ((m : ℤ) + 1)) =
      (9 - (9 : ℝ) ^ (4 - 3 * (n : ℤ))) / 728 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    have hstep : (9 : ℝ) ^ (4 - 3 * (m : ℤ)) =
        729 * (9 : ℝ) ^ (4 - 3 * ((m : ℤ) + 1)) := by
      have hexp : (4 - 3 * (m : ℤ) : ℤ) = (4 - 3 * ((m : ℤ) + 1)) + 3 := by ring
      rw [hexp, zpow_add₀ (by norm_num : (9 : ℝ) ≠ 0)]
      norm_num
      ring
    push_cast
    linarith

private lemma sum_filter_gt_zpow_nine_le {n : ℕ} (k : Fin n) :
    ∑ j ∈ Finset.univ.filter (k < ·), (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1)) ≤ 9 / 728 := by
  let f : ℕ → ℝ := fun m ↦ (9 : ℝ) ^ (4 - 3 * ((m : ℤ) + 1))
  have hmap : ∑ j ∈ Finset.univ.filter (k < ·), f j.1 =
      ∑ m ∈ (Finset.univ.filter (k < ·)).map Fin.valEmbedding, f m :=
    (Finset.sum_map _ Fin.valEmbedding f).symm
  have hsub : (Finset.univ.filter (k < ·)).map Fin.valEmbedding ⊆ Finset.Ico 1 n := by
    intro m hm
    rcases Finset.mem_map.mp hm with ⟨j, hj, rfl⟩
    have hkj : k.1 < j.1 := (Finset.mem_filter.mp hj).2
    rw [Fin.valEmbedding_apply]
    exact Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩
  have hle_Ico : ∑ j ∈ Finset.univ.filter (k < ·), f j.1 ≤ ∑ m ∈ Finset.Ico 1 n, f m := by
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
      zpow_nonneg (by norm_num : (0 : ℝ) ≤ 9) _
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le k.1 |>.trans_lt k.isLt))
  have hnonneg : 0 ≤ (9 : ℝ) ^ (4 - 3 * (n : ℤ)) :=
    zpow_nonneg (by norm_num : (0 : ℝ) ≤ 9) _
  have hIco : ∑ m ∈ Finset.Ico 1 n, f m ≤ 9 / 728 := by
    dsimp [f]
    rw [sum_Ico_zpow_nine_eq hn]
    linarith
  exact hle_Ico.trans hIco

/-- If `1 < lam i ≤ 11 / 10` for all `i` and `0 ≤ zeta i j ≤ 9 ^ (4 - 3 * (j + 1))` for all `i < j`,
then every coordinate of `upperTriDiagSolution lam zeta` lies in `[4 / 5, 1]`. -/
theorem upperTriDiagSolution_mem_Icc {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 1 < lam i ∧ lam i ≤ (11 / 10 : ℝ)) {zeta : Fin n → Fin n → ℝ}
    (hzeta : ∀ i j, i < j → 0 ≤ zeta i j ∧ zeta i j ≤ (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1)))
    (k : Fin n) :
    (4 / 5 : ℝ) ≤ upperTriDiagSolution lam zeta k ∧ upperTriDiagSolution lam zeta k ≤ 1 := by
  induction k using fin_reverse_strong_induction with
  | h k ih =>
    let S : ℝ := ∑ j ∈ Finset.univ.filter (k < ·), zeta k j * upperTriDiagSolution lam zeta j
    have hS_nonneg : 0 ≤ S := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hkj : k < j := (Finset.mem_filter.mp hj).2
      exact mul_nonneg (hzeta k j hkj).1 (by linarith [(ih j hkj).1])
    have hS_le : S ≤ 9 / 728 := by
      calc
        S ≤ ∑ j ∈ Finset.univ.filter (k < ·), (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hkj : k < j := (Finset.mem_filter.mp hj).2
          calc
            zeta k j * upperTriDiagSolution lam zeta j ≤ zeta k j * 1 :=
              mul_le_mul_of_nonneg_left (ih j hkj).2 (hzeta k j hkj).1
            _ = zeta k j := mul_one _
            _ ≤ (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1)) := (hzeta k j hkj).2
        _ ≤ 9 / 728 := sum_filter_gt_zpow_nine_le k
    have hlam_pos : 0 < lam k := by linarith [(hlam k).1]
    rw [upperTriDiagSolution_apply]
    change (4 / 5 : ℝ) ≤ (1 - S) / lam k ∧ (1 - S) / lam k ≤ 1
    constructor
    · rw [le_div_iff₀ hlam_pos]
      nlinarith [(hlam k).2]
    · rw [div_le_iff₀ hlam_pos]
      linarith [(hlam k).1]

/-! ### Forward Substitution on `𝓣ᵀ` and Dual-Norm Characterization -/

private noncomputable def lowerTriTransposeSolution {n : ℕ} (lam : Fin n → ℝ)
    (zeta : Fin n → Fin n → ℝ) (beta : Fin n → ℝ) (k : Fin n) : ℝ :=
  (beta k - ∑ i ∈ (Finset.univ.filter (· < k)).attach,
    lowerTriTransposeSolution lam zeta beta i.1 * zeta i.1 k) / lam k
termination_by k.1
decreasing_by exact (Finset.mem_filter.mp i.2).2

private lemma lowerTriTransposeSolution_apply {n : ℕ} (lam : Fin n → ℝ)
    (zeta : Fin n → Fin n → ℝ) (beta : Fin n → ℝ) (k : Fin n) :
    lowerTriTransposeSolution lam zeta beta k =
      (beta k - ∑ i ∈ Finset.univ.filter (· < k),
        lowerTriTransposeSolution lam zeta beta i * zeta i k) / lam k := by
  rw [lowerTriTransposeSolution]
  rw [Finset.sum_attach (Finset.univ.filter (· < k))
    (fun i ↦ lowerTriTransposeSolution lam zeta beta i * zeta i k)]

private lemma lowerTriTransposeSolution_spec {n : ℕ} {lam : Fin n → ℝ}
    (zeta : Fin n → Fin n → ℝ) (beta : Fin n → ℝ) (hlam : ∀ k, lam k ≠ 0) (k : Fin n) :
    lam k * lowerTriTransposeSolution lam zeta beta k +
      ∑ i ∈ Finset.univ.filter (· < k),
        lowerTriTransposeSolution lam zeta beta i * zeta i k = beta k := by
  rw [lowerTriTransposeSolution_apply, mul_div_cancel₀ _ (hlam k), sub_add_cancel]

private lemma nat_cast_le_pow_nine_div_nine {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ≤ (9 : ℝ) ^ m / 9 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have h1 : ((d + 1 : ℕ) : ℝ) ≤ 9 * (d : ℝ) := by
      push_cast
      linarith
    have h2 : 9 * ((9 : ℝ) ^ d / 9) = (9 : ℝ) ^ (d + 1) / 9 := by ring
    linarith

private lemma nat_mul_zpow_nine_le {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (9 : ℝ) ^ (4 - 3 * ((m : ℤ) + 1)) ≤ 1 / 81 := by
  have hm_pow : (m : ℝ) ≤ (9 : ℝ) ^ ((m : ℤ) - 1) := by
    have h1 := nat_cast_le_pow_nine_div_nine hm
    have h2 : (9 : ℝ) ^ ((m : ℤ) - 1) = (9 : ℝ) ^ m / 9 := by
      rw [zpow_sub₀ (by norm_num : (9 : ℝ) ≠ 0), zpow_natCast, zpow_one]
    linarith
  have hzpow_nonneg : 0 ≤ (9 : ℝ) ^ (4 - 3 * ((m : ℤ) + 1)) :=
    zpow_nonneg (by norm_num : (0 : ℝ) ≤ 9) _
  calc
    (m : ℝ) * (9 : ℝ) ^ (4 - 3 * ((m : ℤ) + 1)) ≤
        (9 : ℝ) ^ ((m : ℤ) - 1) * (9 : ℝ) ^ (4 - 3 * ((m : ℤ) + 1)) :=
      mul_le_mul_of_nonneg_right hm_pow hzpow_nonneg
    _ = (9 : ℝ) ^ (-2 * (m : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (9 : ℝ) ≠ 0)]
      congr 1
      ring
    _ ≤ (9 : ℝ) ^ (-2 : ℤ) := by
      refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 9) ?_
      have hm_int : (1 : ℤ) ≤ (m : ℤ) := Nat.one_le_cast.mpr hm
      linarith
    _ = 1 / 81 := by norm_num

private lemma card_filter_lt_le_val {n : ℕ} (k : Fin n) :
    ((Finset.univ.filter (· < k)).card : ℝ) ≤ (k.1 : ℝ) := by
  exact_mod_cast (by
    calc
      (Finset.univ.filter (· < k)).card =
          ((Finset.univ.filter (· < k)).map Fin.valEmbedding).card :=
        (Finset.card_map Fin.valEmbedding).symm
      _ ≤ (Finset.range k.1).card := by
        refine Finset.card_le_card fun m hm ↦ ?_
        rcases Finset.mem_map.mp hm with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      _ = k.1 := Finset.card_range k.1)

private lemma lowerTriTransposeSolution_bounds {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 1 < lam i ∧ lam i ≤ (11 / 10 : ℝ)) {zeta : Fin n → Fin n → ℝ}
    (hzeta : ∀ i j, i < j → 0 ≤ zeta i j ∧ zeta i j ≤ (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1)))
    {beta : Fin n → ℝ} (hbeta : ∀ i, |1 - beta i| ≤ 1 / 5) (k : Fin n) :
    0 ≤ lowerTriTransposeSolution lam zeta beta k ∧
      lowerTriTransposeSolution lam zeta beta k ≤ 6 / 5 := by
  induction k using fin_forward_strong_induction with
  | h k ih =>
    have hbeta_bounds : (4 / 5 : ℝ) ≤ beta k ∧ beta k ≤ 6 / 5 := by
      have habs := abs_le.mp (hbeta k)
      constructor <;> linarith
    have hlam_pos : 0 < lam k := by linarith [(hlam k).1]
    let S : ℝ := ∑ i ∈ Finset.univ.filter (· < k),
      lowerTriTransposeSolution lam zeta beta i * zeta i k
    have hS_nonneg : 0 ≤ S := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hik : i < k := (Finset.mem_filter.mp hi).2
      exact mul_nonneg (ih i hik).1 (hzeta i k hik).1
    have hS_le : S ≤ 2 / 135 := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
      · have hempty : Finset.univ.filter (· < k) = ∅ := by
          ext i
          simp [Fin.lt_def, hk0]
        have hS0 : S = 0 := by simp [S, hempty]
        linarith
      · calc
          S ≤ ∑ _i ∈ Finset.univ.filter (· < k),
              (6 / 5 : ℝ) * (9 : ℝ) ^ (4 - 3 * ((k : ℤ) + 1)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : i < k := (Finset.mem_filter.mp hi).2
            exact mul_le_mul (ih i hik).2 (hzeta i k hik).2
              (hzeta i k hik).1 (by norm_num)
          _ = ((Finset.univ.filter (· < k)).card : ℝ) *
              ((6 / 5 : ℝ) * (9 : ℝ) ^ (4 - 3 * ((k : ℤ) + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k.1 : ℝ) * ((6 / 5 : ℝ) * (9 : ℝ) ^ (4 - 3 * ((k : ℤ) + 1))) := by
            refine mul_le_mul_of_nonneg_right (card_filter_lt_le_val k) ?_
            exact mul_nonneg (by norm_num) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 9) _)
          _ = (6 / 5 : ℝ) * ((k.1 : ℝ) * (9 : ℝ) ^ (4 - 3 * ((k : ℤ) + 1))) := by ring
          _ ≤ (6 / 5 : ℝ) * (1 / 81) :=
            mul_le_mul_of_nonneg_left (nat_mul_zpow_nine_le hk_pos) (by norm_num)
          _ = 2 / 135 := by norm_num
    rw [lowerTriTransposeSolution_apply]
    change 0 ≤ (beta k - S) / lam k ∧ (beta k - S) / lam k ≤ 6 / 5
    constructor
    · exact div_nonneg (by linarith [hbeta_bounds.1]) hlam_pos.le
    · rw [div_le_iff₀ hlam_pos]
      nlinarith [(hlam k).1, hbeta_bounds.2]

section DualNormNearOne

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Under the upper-triangular parameter bounds `1 < lam i ≤ 11 / 10` and
`0 ≤ zeta i j ≤ 9 ^ (4 - 3 * (j + 1))` (`i < j`), if `(Fin n → ℝ)` is linearly identified with `Z`
via `e` so that the row functionals `zStar i` are contractive (`‖zStar i‖ ≤ 1`) and
`‖e (upperTriDiagSolution lam zeta)‖ = 1`, then every functional `φ : StrongDual ℝ Z` with
`φ (e v) = ∑ i, beta i * v i` and `|1 - beta i| ≤ 1 / 5` satisfies
`‖φ‖ = φ (e (upperTriDiagSolution lam zeta))`. -/
theorem norm_dual_eq_apply_upperTriDiagSolution {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 1 < lam i ∧ lam i ≤ (11 / 10 : ℝ)) {zeta : Fin n → Fin n → ℝ}
    (hzeta : ∀ i j, i < j → 0 ≤ zeta i j ∧ zeta i j ≤ (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1)))
    {e : (Fin n → ℝ) ≃ₗ[ℝ] Z} {zStar : Fin n → StrongDual ℝ Z}
    (hzStar_apply : ∀ i v, zStar i (e v) =
      lam i * v i + ∑ j ∈ Finset.univ.filter (i < ·), zeta i j * v j)
    (hz₀_norm : ‖e (upperTriDiagSolution lam zeta)‖ = 1)
    (hzStar_norm : ∀ i, ‖zStar i‖ ≤ 1)
    {beta : Fin n → ℝ} (hbeta : ∀ i, |1 - beta i| ≤ 1 / 5)
    {φ : StrongDual ℝ Z} (hφ : ∀ v, φ (e v) = ∑ i, beta i * v i) :
    ‖φ‖ = φ (e (upperTriDiagSolution lam zeta)) := by
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i ↦ by linarith [(hlam i).1]
  let α : Fin n → ℝ := lowerTriTransposeSolution lam zeta beta
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦
    (lowerTriTransposeSolution_bounds hlam hzeta hbeta i).1
  have hzStar_eval : ∀ i, zStar i (e (upperTriDiagSolution lam zeta)) = 1 := by
    intro i
    rw [hzStar_apply, upperTriDiagSolution_spec zeta hlam_ne i]
  have hφ_eq : φ = ∑ i, α i • zStar i := by
    ext z
    obtain ⟨v, rfl⟩ := e.surjective z
    rw [hφ v, sum_apply]
    simp only [smul_apply, smul_eq_mul, hzStar_apply]
    have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), α i * zeta i j * v j =
        ∑ k : Fin n, (∑ i ∈ Finset.univ.filter (· < k), α i * zeta i k) * v k := by
      calc
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), α i * zeta i j * v j
          = ∑ i : Fin n, ∑ j : Fin n, if i < j then α i * zeta i j * v j else 0 := by
            simp_rw [Finset.sum_filter]
        _ = ∑ k : Fin n, ∑ i : Fin n, if i < k then α i * zeta i k * v k else 0 :=
            Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i ∈ Finset.univ.filter (· < k), α i * zeta i k * v k := by
            simp_rw [Finset.sum_filter]
        _ = ∑ k : Fin n, (∑ i ∈ Finset.univ.filter (· < k), α i * zeta i k) * v k := by
            simp_rw [Finset.sum_mul]
    have hsplit : ∑ i : Fin n,
        α i * (lam i * v i + ∑ j ∈ Finset.univ.filter (i < ·), zeta i j * v j) =
        ∑ k : Fin n, lam k * α k * v k +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), α i * zeta i j * v j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_mul, lowerTriTransposeSolution_spec zeta beta hlam_ne k]
  rw [hφ_eq]
  exact (sum_eq_norm_sum_smul hz₀_norm hzStar_norm hzStar_eval hα_nonneg).2

/-- Coordinate form of the dual-norm characterization: under the hypotheses of
`norm_dual_eq_apply_upperTriDiagSolution`, `‖φ‖ = ∑ i, beta i * upperTriDiagSolution lam zeta i`. -/
theorem norm_dual_eq_sum_mul_upperTriDiagSolution {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 1 < lam i ∧ lam i ≤ (11 / 10 : ℝ)) {zeta : Fin n → Fin n → ℝ}
    (hzeta : ∀ i j, i < j → 0 ≤ zeta i j ∧ zeta i j ≤ (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1)))
    {e : (Fin n → ℝ) ≃ₗ[ℝ] Z} {zStar : Fin n → StrongDual ℝ Z}
    (hzStar_apply : ∀ i v, zStar i (e v) =
      lam i * v i + ∑ j ∈ Finset.univ.filter (i < ·), zeta i j * v j)
    (hz₀_norm : ‖e (upperTriDiagSolution lam zeta)‖ = 1)
    (hzStar_norm : ∀ i, ‖zStar i‖ ≤ 1)
    {beta : Fin n → ℝ} (hbeta : ∀ i, |1 - beta i| ≤ 1 / 5)
    {φ : StrongDual ℝ Z} (hφ : ∀ v, φ (e v) = ∑ i, beta i * v i) :
    ‖φ‖ = ∑ i, beta i * upperTriDiagSolution lam zeta i := by
  rw [norm_dual_eq_apply_upperTriDiagSolution hlam hzeta hzStar_apply hz₀_norm hzStar_norm hbeta hφ,
    hφ]

/-- Under `∀ i, lam i ≠ 0`, `‖e (upperTriDiagSolution lam zeta)‖ = 1`, and `‖zStar k‖ ≤ 1`, every
row functional `zStar k` has dual norm `‖zStar k‖ = 1`. -/
theorem norm_zStar_eq_one {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, lam i ≠ 0)
    {zeta : Fin n → Fin n → ℝ} {e : (Fin n → ℝ) ≃ₗ[ℝ] Z}
    {zStar : Fin n → StrongDual ℝ Z}
    (hzStar_apply : ∀ i v, zStar i (e v) =
      lam i * v i + ∑ j ∈ Finset.univ.filter (i < ·), zeta i j * v j)
    (hz₀_norm : ‖e (upperTriDiagSolution lam zeta)‖ = 1)
    (hzStar_norm : ∀ i, ‖zStar i‖ ≤ 1) (k : Fin n) :
    ‖zStar k‖ = 1 := by
  have heval : zStar k (e (upperTriDiagSolution lam zeta)) = 1 := by
    rw [hzStar_apply, upperTriDiagSolution_spec zeta hlam k]
  refine le_antisymm (hzStar_norm k) ?_
  calc
    (1 : ℝ) = ‖zStar k (e (upperTriDiagSolution lam zeta))‖ := by simp [heval]
    _ ≤ ‖zStar k‖ * ‖e (upperTriDiagSolution lam zeta)‖ := (zStar k).le_opNorm _
    _ = ‖zStar k‖ := by rw [hz₀_norm, mul_one]

end DualNormNearOne

/-! ### Sensitivity of Coordinate `0` to the `(0, n - 1)` Entry and `n = 2` Witness -/

/-- When `2 ≤ n` and `lam` has nonzero entries, if `lam = lam'`, `zeta` and `zeta'` agree on all
index pairs `(i, j) ≠ (0, n - 1)`, and `zeta 0 (n - 1) ≠ zeta' 0 (n - 1)`, then the initial
coordinates of the backward-substitution solutions satisfy
`upperTriDiagSolution lam zeta 0 ≠ upperTriDiagSolution lam' zeta' 0`. -/
theorem upperTriDiagSolution_diff_zero_of_diff_last {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {lam lam' : Fin n → ℝ} (hlam : ∀ i, lam i ≠ 0) (hlam_eq : lam = lam')
    {zeta zeta' : Fin n → Fin n → ℝ}
    (hzeta_eq : ∀ i j, (i, j) ≠ (0, ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩) →
      zeta i j = zeta' i j)
    (hzeta_ne : zeta 0 ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ≠
      zeta' 0 ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩) :
    upperTriDiagSolution lam zeta 0 ≠ upperTriDiagSolution lam' zeta' 0 := by
  subst hlam_eq
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  have hzero_val : (0 : Fin n).1 = 0 := Fin.val_zero n
  have hzero_lt_last : (0 : Fin n) < lastIdx := by
    rw [Fin.lt_def, hzero_val]
    dsimp [lastIdx]
    omega
  have heq_pos : ∀ k : Fin n, (0 : Fin n) < k →
      upperTriDiagSolution lam zeta k = upperTriDiagSolution lam zeta' k := by
    intro k
    induction k using fin_reverse_strong_induction with
    | h k ih =>
      intro hk0
      rw [upperTriDiagSolution_apply, upperTriDiagSolution_apply]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj : k < j := (Finset.mem_filter.mp hj).2
      have hk_ne : k ≠ 0 := ne_of_gt hk0
      have hpair_ne : (k, j) ≠ (0, lastIdx) := fun h ↦ hk_ne (Prod.mk.inj h).1
      rw [hzeta_eq k j hpair_ne, ih j hkj (hk0.trans hkj)]
  have hlast_ne_zero : upperTriDiagSolution lam zeta lastIdx ≠ 0 := by
    rw [upperTriDiagSolution_apply]
    have hempty : Finset.univ.filter (lastIdx < ·) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.lt_def, not_lt]
      dsimp [lastIdx]
      omega
    rw [hempty, Finset.sum_empty, sub_zero]
    exact div_ne_zero one_ne_zero (hlam lastIdx)
  intro h0_eq
  rw [upperTriDiagSolution_apply, upperTriDiagSolution_apply,
    div_left_inj₀ (hlam 0)] at h0_eq
  have hsum_eq : ∑ j ∈ Finset.univ.filter ((0 : Fin n) < ·),
        zeta 0 j * upperTriDiagSolution lam zeta j =
      ∑ j ∈ Finset.univ.filter ((0 : Fin n) < ·),
        zeta' 0 j * upperTriDiagSolution lam zeta' j := by
    linarith
  have hmem_last : lastIdx ∈ Finset.univ.filter ((0 : Fin n) < ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero_lt_last⟩
  rw [← Finset.sum_erase_add _ _ hmem_last,
    ← Finset.sum_erase_add _ _ hmem_last] at hsum_eq
  have herase_eq : ∑ j ∈ (Finset.univ.filter ((0 : Fin n) < ·)).erase lastIdx,
        zeta 0 j * upperTriDiagSolution lam zeta j =
      ∑ j ∈ (Finset.univ.filter ((0 : Fin n) < ·)).erase lastIdx,
        zeta' 0 j * upperTriDiagSolution lam zeta' j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
    have hj_pos : (0 : Fin n) < j :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    have hpair_ne : ((0 : Fin n), j) ≠ (0, lastIdx) := fun h ↦ hj_ne (Prod.mk.inj h).2
    rw [hzeta_eq 0 j hpair_ne, heq_pos j hj_pos]
  have hterm_eq : zeta 0 lastIdx * upperTriDiagSolution lam zeta lastIdx =
      zeta' 0 lastIdx * upperTriDiagSolution lam zeta lastIdx := by
    rw [← heq_pos lastIdx hzero_lt_last] at *
    linarith [hsum_eq, herase_eq]
  exact hzeta_ne (mul_right_cancel₀ hlast_ne_zero hterm_eq)

/-- Concrete `n = 2` non-degenerate witness on `Z = (Fin 2 → ℝ)` simultaneously instantiating the
upper-triangular parameter bounds, `upperTriDiagSolution_mem_Icc`, the dual-norm formula
`norm_dual_eq_sum_mul_upperTriDiagSolution`, and `upperTriDiagSolution_diff_zero_of_diff_last`. -/
theorem exists_fin2_upperTriDiagSolution_witness :
    ∃ (lam : Fin 2 → ℝ) (zeta zeta' : Fin 2 → Fin 2 → ℝ)
      (e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ))
      (zStar : Fin 2 → StrongDual ℝ (Fin 2 → ℝ))
      (beta : Fin 2 → ℝ) (φ : StrongDual ℝ (Fin 2 → ℝ)),
      (∀ i, 1 < lam i ∧ lam i ≤ (11 / 10 : ℝ)) ∧
      (∀ i j, i < j → 0 ≤ zeta i j ∧ zeta i j ≤ (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1))) ∧
      (∀ i j, i < j → 0 ≤ zeta' i j ∧ zeta' i j ≤ (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1))) ∧
      zeta 0 1 ≠ zeta' 0 1 ∧
      upperTriDiagSolution lam zeta 0 = 65620 / 69741 ∧
      upperTriDiagSolution lam zeta 1 = 40 / 41 ∧
      upperTriDiagSolution lam zeta 0 ≠ upperTriDiagSolution lam zeta' 0 ∧
      ‖e (upperTriDiagSolution lam zeta)‖ = 1 ∧
      (∀ i, ‖zStar i‖ ≤ 1) ∧
      (∀ i, |1 - beta i| ≤ 1 / 5) ∧
      ‖φ‖ = ∑ i, beta i * upperTriDiagSolution lam zeta i := by
  let lam : Fin 2 → ℝ := ![21 / 20, 41 / 40]
  let zeta : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 / 81 else 0
  let zeta' : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  have hlam : ∀ i, 1 < lam i ∧ lam i ≤ (11 / 10 : ℝ) := by
    intro i
    fin_cases i <;> norm_num [lam]
  have hzeta : ∀ i j, i < j →
      0 ≤ zeta i j ∧ zeta i j ≤ (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (lt_irrefl _ hij)
    · norm_num [zeta]
    · exact False.elim (not_lt_of_gt Fin.zero_lt_one hij)
    · exact False.elim (lt_irrefl _ hij)
  have hzeta' : ∀ i j, i < j →
      0 ≤ zeta' i j ∧ zeta' i j ≤ (9 : ℝ) ^ (4 - 3 * ((j : ℤ) + 1)) :=
    fun _ _ _ ↦ ⟨le_rfl, zpow_nonneg (by norm_num : (0 : ℝ) ≤ 9) _⟩
  have hzeta_eq : ∀ i j, (i, j) ≠ (0, 1) → zeta i j = zeta' i j := by
    intro i j hne
    fin_cases i <;> fin_cases j <;> simp [zeta, zeta'] at hne ⊢
  have hzeta_ne : zeta 0 1 ≠ zeta' 0 1 := by
    simp [zeta, zeta']
  have hz1 : upperTriDiagSolution lam zeta 1 = 40 / 41 := by
    have h := upperTriDiagSolution_last (m := 1) lam zeta
    simpa [Fin.last, lam] using h
  have hz0 : upperTriDiagSolution lam zeta 0 = 65620 / 69741 := by
    rw [upperTriDiagSolution_apply]
    have hfilt : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by
      ext j
      fin_cases j <;> simp
    rw [hfilt, Finset.sum_singleton, hz1]
    norm_num [lam, zeta]
  have hdiff : upperTriDiagSolution lam zeta 0 ≠ upperTriDiagSolution lam zeta' 0 :=
    upperTriDiagSolution_diff_zero_of_diff_last (by norm_num : 2 ≤ 2)
      (fun i ↦ by linarith [(hlam i).1]) rfl hzeta_eq hzeta_ne
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i ↦ lam i * v i + ∑ j ∈ Finset.univ.filter (i < ·), zeta i j * v j
      map_add' := fun u v ↦ by
        ext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      invFun := fun w ↦
        ![(w 0 - (1 / 81 : ℝ) * (w 1 / (41 / 40))) / (21 / 20), w 1 / (41 / 40)]
      left_inv := fun v ↦ by
        ext i
        have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by ext j; fin_cases j <;> simp
        have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by ext j; fin_cases j <;> simp
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hf0, hf1, Finset.sum_singleton, Finset.sum_empty, lam, zeta,
            and_self, ↓reduceIte]
          ring
        · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hf1,
            Finset.sum_empty, lam]
          ring
      right_inv := fun w ↦ by
        ext i
        have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by ext j; fin_cases j <;> simp
        have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by ext j; fin_cases j <;> simp
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hf0, Finset.sum_singleton, lam, zeta, and_self, ↓reduceIte]
          ring
        · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hf1,
            Finset.sum_empty, lam]
          ring }
  let zStar : Fin 2 → StrongDual ℝ (Fin 2 → ℝ) := fun i ↦ ContinuousLinearMap.proj i
  have hzStar_apply : ∀ i v, zStar i (e v) =
      lam i * v i + ∑ j ∈ Finset.univ.filter (i < ·), zeta i j * v j := fun _ _ ↦ rfl
  have hz₀_norm : ‖e (upperTriDiagSolution lam zeta)‖ = 1 := by
    have he_eq : e (upperTriDiagSolution lam zeta) = fun _ ↦ (1 : ℝ) := by
      ext i
      exact upperTriDiagSolution_spec zeta (fun j ↦ by linarith [(hlam j).1]) i
    rw [he_eq, pi_norm_const]
    norm_num
  have hzStar_norm : ∀ i, ‖zStar i‖ ≤ 1 := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    simpa [zStar, one_mul] using norm_le_pi_norm w i
  let beta : Fin 2 → ℝ := ![9 / 10, 11 / 10]
  have hbeta : ∀ i, |1 - beta i| ≤ 1 / 5 := by
    intro i
    fin_cases i <;> norm_num [beta]
  let α0 : ℝ := (9 / 10 : ℝ) / (21 / 20)
  let α1 : ℝ := (11 / 10 - α0 * (1 / 81)) / (41 / 40)
  let φ : StrongDual ℝ (Fin 2 → ℝ) := α0 • zStar 0 + α1 • zStar 1
  have hφ : ∀ v, φ (e v) = ∑ i, beta i * v i := by
    intro v
    have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by ext j; fin_cases j <;> simp
    have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by ext j; fin_cases j <;> simp
    rw [Fin.sum_univ_two]
    simp only [φ, zStar, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    change α0 * (lam 0 * v 0 + ∑ j ∈ Finset.univ.filter ((0 : Fin 2) < ·), zeta 0 j * v j) +
      α1 * (lam 1 * v 1 + ∑ j ∈ Finset.univ.filter ((1 : Fin 2) < ·), zeta 1 j * v j) =
      beta 0 * v 0 + beta 1 * v 1
    rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty]
    simp only [α0, α1, lam, zeta, beta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, and_self, ↓reduceIte]
    ring
  have hφ_norm : ‖φ‖ = ∑ i, beta i * upperTriDiagSolution lam zeta i :=
    norm_dual_eq_sum_mul_upperTriDiagSolution hlam hzeta hzStar_apply hz₀_norm hzStar_norm hbeta hφ
  exact ⟨lam, zeta, zeta', e, zStar, beta, φ, hlam, hzeta, hzeta', hzeta_ne, hz0, hz1, hdiff,
    hz₀_norm, hzStar_norm, hbeta, hφ_norm⟩

end Papers.arxiv_2405_11148

end
