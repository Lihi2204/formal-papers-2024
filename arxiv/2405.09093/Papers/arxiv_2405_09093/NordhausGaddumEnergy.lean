module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Irena M. Jovanović, Johnny
   Lim, "Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs", arXiv:2405.09093,
   https://arxiv.org/abs/2405.09093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2405_09093.LineGraph

import Papers.arxiv_2405_09093.ComplementEigenvalues
import Papers.arxiv_2405_09093.SpectralRadiusBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Nordhaus-Gaddum-Type Bounds for the Energy of a Self-Loop Graph

Nordhaus–Gaddum-type lower and upper bounds for the Gutman energy of a self-loop graph
`G.withLoops S` and its self-loop complement `selfLoopCompl G S` under standard Lean axioms, from
`arXiv:2405.09093` (*Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs*, by Saieed
Akbari, Irena M. Jovanović, and Johnny Lim):

1. **Day–So singular-value triangle inequality and equality characterization**: for `n × n` real
   square matrices satisfying `X + Y = Z`, the sum of singular values satisfies
   `∑ i, s_i(Z) ≤ ∑ i, s_i(X) + ∑ i, s_i(Y)`, with equality if and only if there exists a real
   orthogonal matrix `P` such that `P * X` and `P * Y` are both positive semidefinite.
2. **Equitable partitions and average-row-sum quotient spectra**: for a real symmetric matrix `A`
   and a surjective partition `π : ι → κ` whose blocks have constant row sums given by `B`, the
   average-row-sum quotient matrix `equitableQuotientMatrix π A` coincides with `B`, `B.charpoly`
   splits completely over `ℝ` and divides `A.charpoly`, and the spectrum multiset of `B` is
   contained (counting multiplicities) in the ordered eigenvalue multiset of `A`.
3. **Nordhaus–Gaddum energy bounds for self-loop graphs**: explicit lower and upper bound functions
   `ngEnergyLowerBound n σ` and `ngEnergyUpperBound n σ`, boundary evaluations at `σ = 0` and
   `σ = n`, the `2 × 2` equitable quotient matrix `ngShiftedSumQuotient n σ` of the shifted
   matrix-sum `M = J + 2 I_S - (1 + 2 σ / n) I_n`, exact trace-norm evaluation of `M`, and the
   two-sided inequality `ngEnergyLowerBound n σ ≤ G.selfLoopEnergy S + (selfLoopCompl G S).energy`
   and `G.selfLoopEnergy S + (selfLoopCompl G S).energy ≤ ngEnergyUpperBound n σ`.
4. **Regime simplifications and sign non-constancy**: closed-form reduction of
   `ngEnergyLowerBound n σ` to `n - 4 σ / n + √((n - 2)^2 + 8 σ)` when `n / 2 < σ ≤ n`, single-`|·|`
   reduction when `0 ≤ σ ≤ n / 2`, and explicit demonstration on `n = 4` that
   `n - 4 σ / n - √((n - 2)^2 + 8 σ)` takes both positive (`σ = 0`) and negative (`σ = 2`) values
   on `[0, n / 2]`.
5. **Intended-domain witnesses on `SimpleGraph.pathGraph 4`**: explicit evaluations in both loop
   regimes `σ = 3 > 4 / 2` and `σ = 2 ≤ 4 / 2`, together with a joint cross-section synthesis.

## Main declarations

- **Day–So singular-value sum bounds & orthogonal positive-semidefinite rigidity**:
  `sum_singularValues_le_add_of_add_eq`,
  `sum_singularValues_eq_add_iff_exists_orthogonal_posSemidef_of_add_eq`,
  `traceNorm_le_add_and_eq_iff_exists_orthogonal_posSemidef`.
- **Average-row-sum quotient matrix & equitable spectrum containment**:
  `equitableQuotientMatrix`, `equitableQuotientMatrix_def`, `equitableQuotientMatrix_apply`,
  `equitableQuotientMatrix_eq_of_isEquitablePartition`,
  `roots_charpoly_quotient_le_of_isEquitablePartition`.
- **Nordhaus–Gaddum energy bound functions, shifted-sum quotient & two-sided energy bounds**:
  `ngEnergyLowerBound`, `ngEnergyLowerBound_def`, `ngEnergyUpperBound`, `ngEnergyUpperBound_def`,
  `ngEnergyLowerBound_zero`, `ngEnergyLowerBound_self`, `ngShiftedSumQuotient`,
  `ngShiftedSumQuotient_def`, `ngShiftedSumQuotient_apply`, `charpoly_ngShiftedSumQuotient`,
  `isEquitablePartition_ngShiftedSumQuotient`, `roots_charpoly_ngShiftedSumQuotient_le`,
  `selfLoopEnergy_add_compl_le_ngEnergyUpperBound`,
  `ngEnergyLowerBound_le_selfLoopEnergy_add_compl`,
  `nordhaus_gaddum_selfLoopEnergy_bounds`, `nordhaus_gaddum_selfLoopEnergy_compl_bounds`,
  `nordhaus_gaddum_selfLoopEnergy_bounds_of_card_edgeFinset_pos`.
- **High-loop and low-loop regime reductions & sign separation**:
  `one_sub_two_mul_div_neg_of_half_lt`, `add_sqrt_sub_four_mul_div_pos_of_half_lt`,
  `four_mul_div_add_sqrt_sub_pos_of_half_lt`, `ngEnergyLowerBound_eq_of_half_lt`,
  `zero_le_one_sub_two_mul_div_of_le_half`, `zero_le_sub_four_mul_div_of_le_half`,
  `ngEnergyLowerBound_eq_of_le_half`, `exists_pos_and_neg_ngSignTerm_le_half`.
- **Concrete intended-domain witnesses**:
  `pathGraph_four_three_loops_ngEnergy_witness`,
  `pathGraph_four_endpoints_cross_section_witness`.

## Source correspondence

Corresponds to `main5.5_accepted_ver_May2024.tex`, Section 5
(`\label{Sec5}`, lines 1149–1326):
- Theorem 5.1 (`\label{DaySo2007}`, lines 1158–1164): `sum_singularValues_le_add_of_add_eq`,
  `sum_singularValues_eq_add_iff_exists_orthogonal_posSemidef_of_add_eq`,
  `traceNorm_le_add_and_eq_iff_exists_orthogonal_posSemidef`.
- Theorem 5.2 (`\label{quotient}`, lines 1167–1172): `equitableQuotientMatrix`,
  `equitableQuotientMatrix_def`, `equitableQuotientMatrix_apply`,
  `equitableQuotientMatrix_eq_of_isEquitablePartition`,
  `roots_charpoly_quotient_le_of_isEquitablePartition`.
- Theorem 5.3 (`\label{NGEnergy}`, lines 1175–1293): `ngEnergyLowerBound`, `ngEnergyUpperBound`,
  `ngEnergyLowerBound_zero`, `ngEnergyLowerBound_self`, `ngShiftedSumQuotient`,
  `charpoly_ngShiftedSumQuotient`, `isEquitablePartition_ngShiftedSumQuotient`,
  `roots_charpoly_ngShiftedSumQuotient_le`, `selfLoopEnergy_add_compl_le_ngEnergyUpperBound`,
  `ngEnergyLowerBound_le_selfLoopEnergy_add_compl`, `nordhaus_gaddum_selfLoopEnergy_bounds`,
  `nordhaus_gaddum_selfLoopEnergy_compl_bounds`,
  `nordhaus_gaddum_selfLoopEnergy_bounds_of_card_edgeFinset_pos`.
- Remark 5.4 (lines 1296–1309): `one_sub_two_mul_div_neg_of_half_lt`,
  `add_sqrt_sub_four_mul_div_pos_of_half_lt`, `four_mul_div_add_sqrt_sub_pos_of_half_lt`,
  `ngEnergyLowerBound_eq_of_half_lt`.
- Remark 5.5 (lines 1312–1325): `zero_le_one_sub_two_mul_div_of_le_half`,
  `zero_le_sub_four_mul_div_of_le_half`, `ngEnergyLowerBound_eq_of_le_half`,
  `exists_pos_and_neg_ngSignTerm_le_half`.

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2405_09093

/-! ### 1. Day–So Singular-Value Triangle Inequality and Orthogonal Equality Rigidity -/

section DaySoMatrixSum

/-- Subadditivity of the singular-value sum for `n × n` real matrices satisfying `X + Y = Z`:
`∑ i, s_i(Z) ≤ ∑ i, s_i(X) + ∑ i, s_i(Y)`. -/
theorem sum_singularValues_le_add_of_add_eq {n : ℕ}
    {X Y Z : Matrix (Fin n) (Fin n) ℝ} (hZ : X + Y = Z) :
    ∑ i : Fin n, (Matrix.toEuclideanLin Z).singularValues i ≤
      ∑ i : Fin n, (Matrix.toEuclideanLin X).singularValues i +
        ∑ i : Fin n, (Matrix.toEuclideanLin Y).singularValues i := by
  subst hZ
  exact Matrix.sum_singularValues_add_le X Y

/-- Equality in the Day–So singular-value triangle inequality for `n × n` real matrices satisfying
`X + Y = Z`: `∑ i, s_i(X) + ∑ i, s_i(Y) = ∑ i, s_i(Z)` holds if and only if there exists an
orthogonal matrix `P ∈ Matrix.orthogonalGroup (Fin n) ℝ` such that both `P * X` and `P * Y` are
positive semidefinite. -/
theorem sum_singularValues_eq_add_iff_exists_orthogonal_posSemidef_of_add_eq {n : ℕ}
    {X Y Z : Matrix (Fin n) (Fin n) ℝ} (hZ : X + Y = Z) :
    ∑ i : Fin n, (Matrix.toEuclideanLin X).singularValues i +
        ∑ i : Fin n, (Matrix.toEuclideanLin Y).singularValues i =
      ∑ i : Fin n, (Matrix.toEuclideanLin Z).singularValues i ↔
      ∃ P ∈ Matrix.orthogonalGroup (Fin n) ℝ, (P * X).PosSemidef ∧ (P * Y).PosSemidef := by
  subst hZ
  exact eq_comm.trans (Matrix.sum_singularValues_add_eq_iff_exists_orthogonal_posSemidef X Y)

/-- Combined trace-norm subadditivity and Day–So orthogonal positive-semidefinite equality
characterization for square real matrices indexed by an arbitrary finite type `ι` satisfying
`X + Y = Z`. -/
theorem traceNorm_le_add_and_eq_iff_exists_orthogonal_posSemidef {ι : Type*}
    [Fintype ι] [DecidableEq ι] {X Y Z : Matrix ι ι ℝ} (hZ : X + Y = Z) :
    Z.traceNorm ≤ X.traceNorm + Y.traceNorm ∧
      (X.traceNorm + Y.traceNorm = Z.traceNorm ↔
        ∃ P ∈ Matrix.orthogonalGroup ι ℝ, (P * X).PosSemidef ∧ (P * Y).PosSemidef) := by
  subst hZ
  exact ⟨Matrix.traceNorm_add_le X Y,
    eq_comm.trans (Matrix.traceNorm_add_eq_iff_exists_orthogonal_posSemidef X Y)⟩

end DaySoMatrixSum

/-! ### 2. Average-Row-Sum Quotient Matrix and Equitable Partition Spectrum Containment -/

section EquitableQuotientSpectrum

/-- The **average-row-sum quotient matrix** `B = (e_{ab} / n_a)` of a square real matrix
`A : Matrix ι ι ℝ` with respect to a partition `π : ι → κ`, where `e_{ab}` is the sum of entries in
the `(a, b)` block `π⁻¹(a) × π⁻¹(b)` and `n_a = |π⁻¹(a)|`. -/
noncomputable def equitableQuotientMatrix {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (A : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦
    (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j) /
    ((Finset.univ.filter (fun i ↦ π i = a)).card : ℝ)

/-- Definitional unfolding of `equitableQuotientMatrix`. -/
theorem equitableQuotientMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (A : Matrix ι ι ℝ) :
    equitableQuotientMatrix π A =
      Matrix.of fun a b ↦
        (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
          ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j) /
        ((Finset.univ.filter (fun i ↦ π i = a)).card : ℝ) := by rfl

/-- Entrywise evaluation of `equitableQuotientMatrix`. -/
@[simp, grind =]
theorem equitableQuotientMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (A : Matrix ι ι ℝ) (a b : κ) :
    equitableQuotientMatrix π A a b =
      (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j) /
      ((Finset.univ.filter (fun i ↦ π i = a)).card : ℝ) := by rfl

/-- When `π : ι → κ` is surjective (every cell `π⁻¹(a)` has positive cardinality) and `π` is an
equitable partition of `A` with constant block row sums `B`, the average-row-sum quotient matrix
`equitableQuotientMatrix π A` equals `B`. -/
theorem equitableQuotientMatrix_eq_of_isEquitablePartition {ι κ : Type*}
    [Fintype ι] [DecidableEq κ] {π : ι → κ} (hπ : Function.Surjective π)
    {B : Matrix κ κ ℝ} {A : Matrix ι ι ℝ} (h : Matrix.IsEquitablePartition π B A) :
    equitableQuotientMatrix π A = B := by
  ext a b
  rw [equitableQuotientMatrix_apply]
  obtain ⟨i₀, hi₀⟩ := hπ a
  have hcard_pos : 0 < (Finset.univ.filter (fun i : ι ↦ π i = a)).card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hcard_ne : ((Finset.univ.filter (fun i : ι ↦ π i = a)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ π i = a),
          ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), A i j =
        ((Finset.univ.filter (fun i : ι ↦ π i = a)).card : ℝ) * B a b := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [h i b, (Finset.mem_filter.mp hi).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ hcard_ne]

/-- Spectrum containment (counting multiplicities) for the quotient matrix `B` of a surjective
equitable partition `π : ι → κ` of a real symmetric matrix `A`: `B.charpoly` splits completely over
`ℝ` (so `B` has `Fintype.card κ` real eigenvalues counting multiplicity), divides `A.charpoly`, and
its root multiset is contained in both `A.charpoly.roots` and the ordered eigenvalue multiset
`Multiset.map hA_herm.eigenvalues₀ Finset.univ.val`. -/
theorem roots_charpoly_quotient_le_of_isEquitablePartition {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {π : ι → κ} (hπ : Function.Surjective π)
    {B : Matrix κ κ ℝ} (h : Matrix.IsEquitablePartition π B A) :
    B.charpoly.Splits ∧
      B.charpoly.roots.card = Fintype.card κ ∧
      B.charpoly ∣ A.charpoly ∧
      B.charpoly.roots ≤ A.charpoly.roots ∧
      B.charpoly.roots ≤
        Multiset.map (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ Finset.univ.val := by
  let hAherm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hsplits : B.charpoly.Splits := h.splits_charpoly hπ hAherm
  have hcard : B.charpoly.roots.card = Fintype.card κ := by
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  have hdvd : B.charpoly ∣ A.charpoly := h.charpoly_dvd hπ
  have hroots : B.charpoly.roots ≤ A.charpoly.roots := h.roots_charpoly_le hπ
  have hAroots : A.charpoly.roots = Multiset.map hAherm.eigenvalues₀ Finset.univ.val := by
    simpa using hAherm.roots_charpoly_eq_eigenvalues₀
  refine ⟨hsplits, hcard, hdvd, hroots, ?_⟩
  rwa [← hAroots]

end EquitableQuotientSpectrum

/-! ### 3. Nordhaus–Gaddum Energy Bounds and Shifted Matrix-Sum Quotient -/

section NordhausGaddumEnergyBounds

/-- Nordhaus–Gaddum lower bound function `\mathcal{L}_{n, \sigma}` for the sum of the Gutman
energies of a self-loop graph of order `n` with `σ` self-loops and its self-loop complement,
expressed using real differences `((σ : ℝ) - 1)` and `((n : ℝ) - (σ : ℝ) - 1)`. -/
noncomputable def ngEnergyLowerBound (n σ : ℕ) : ℝ :=
  ((σ : ℝ) - 1) * |1 - 2 * (σ : ℝ) / (n : ℝ)| +
    ((n : ℝ) - (σ : ℝ) - 1) * (1 + 2 * (σ : ℝ) / (n : ℝ)) +
    1 / 2 * |(n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) +
      Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ))| +
    1 / 2 * |(n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) -
      Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ))|

/-- Definitional unfolding of `ngEnergyLowerBound`. -/
theorem ngEnergyLowerBound_def (n σ : ℕ) :
    ngEnergyLowerBound n σ =
      ((σ : ℝ) - 1) * |1 - 2 * (σ : ℝ) / (n : ℝ)| +
        ((n : ℝ) - (σ : ℝ) - 1) * (1 + 2 * (σ : ℝ) / (n : ℝ)) +
        1 / 2 * |(n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) +
          Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ))| +
        1 / 2 * |(n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) -
          Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ))| := by
  rfl

/-- Nordhaus–Gaddum upper bound function `\mathcal{U}_{n, \sigma}` for the sum of the Gutman
energies of a self-loop graph of order `n` with `σ` self-loops and its self-loop complement. -/
noncomputable def ngEnergyUpperBound (n σ : ℕ) : ℝ :=
  2 * Real.sqrt 2 *
    Real.sqrt (2 * (σ : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (σ : ℝ)) +
      ((n : ℝ) ^ 2 - (n : ℝ)) ^ 2)

/-- Definitional unfolding of `ngEnergyUpperBound`. -/
theorem ngEnergyUpperBound_def (n σ : ℕ) :
    ngEnergyUpperBound n σ =
      2 * Real.sqrt 2 *
        Real.sqrt (2 * (σ : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (σ : ℝ)) +
          ((n : ℝ) ^ 2 - (n : ℝ)) ^ 2) := by rfl

/-- Boundary evaluation of `ngEnergyLowerBound` at `σ = 0` for `2 ≤ n`: in the loopless case,
`ngEnergyLowerBound n 0 = 2 * (n : ℝ) - 2` (the energy of `K_n`). -/
theorem ngEnergyLowerBound_zero {n : ℕ} (hn : 2 ≤ n) :
    ngEnergyLowerBound n 0 = 2 * (n : ℝ) - 2 := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsub_nn : 0 ≤ (n : ℝ) - 2 := by linarith
  rw [ngEnergyLowerBound_def]
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, add_zero, zero_sub]
  rw [Real.sqrt_sq hsub_nn, abs_one,
    show (n : ℝ) + ((n : ℝ) - 2) = 2 * (n : ℝ) - 2 by ring,
    abs_of_nonneg (show 0 ≤ 2 * (n : ℝ) - 2 by linarith),
    show (n : ℝ) - ((n : ℝ) - 2) = 2 by ring,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Boundary evaluation of `ngEnergyLowerBound` at `σ = n` for `2 ≤ n`: in the fully looped case,
`ngEnergyLowerBound n n = 2 * (n : ℝ) - 2`. -/
theorem ngEnergyLowerBound_self {n : ℕ} (hn : 2 ≤ n) :
    ngEnergyLowerBound n n = 2 * (n : ℝ) - 2 := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hsq : ((n : ℝ) - 2) ^ 2 + 8 * (n : ℝ) = ((n : ℝ) + 2) ^ 2 := by ring
  have hadd_nn : 0 ≤ (n : ℝ) + 2 := by linarith
  rw [ngEnergyLowerBound_def, hsq, Real.sqrt_sq hadd_nn,
    show 2 * (n : ℝ) / (n : ℝ) = 2 by field_simp [hn_ne],
    show 4 * (n : ℝ) / (n : ℝ) = 4 by field_simp [hn_ne],
    show (1 : ℝ) - 2 = -1 by norm_num, abs_neg, abs_one,
    show (n : ℝ) - 4 + ((n : ℝ) + 2) = 2 * (n : ℝ) - 2 by ring,
    abs_of_nonneg (show 0 ≤ 2 * (n : ℝ) - 2 by linarith),
    show (n : ℝ) - 4 - ((n : ℝ) + 2) = -6 by ring,
    show |(-6 : ℝ)| = 6 by norm_num]
  ring

/-- The `2 × 2` quotient matrix `B` associated with the `(S, Sᶜ)` block decomposition of the
shifted matrix sum `M = J + 2 I_S - (1 + 2 σ / n) I_n`. -/
noncomputable def ngShiftedSumQuotient (n σ : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(σ : ℝ) + 1 - 2 * (σ : ℝ) / (n : ℝ), (n : ℝ) - (σ : ℝ)],
    ![(σ : ℝ), (n : ℝ) - (σ : ℝ) - 1 - 2 * (σ : ℝ) / (n : ℝ)]]

/-- Definitional unfolding of `ngShiftedSumQuotient`. -/
theorem ngShiftedSumQuotient_def (n σ : ℕ) :
    ngShiftedSumQuotient n σ =
      Matrix.of ![![(σ : ℝ) + 1 - 2 * (σ : ℝ) / (n : ℝ), (n : ℝ) - (σ : ℝ)],
        ![(σ : ℝ), (n : ℝ) - (σ : ℝ) - 1 - 2 * (σ : ℝ) / (n : ℝ)]] := by rfl

/-- Entrywise evaluation of `ngShiftedSumQuotient`. -/
@[simp, grind =]
theorem ngShiftedSumQuotient_apply (n σ : ℕ) (i j : Fin 2) :
    ngShiftedSumQuotient n σ i j =
      ![![(σ : ℝ) + 1 - 2 * (σ : ℝ) / (n : ℝ), (n : ℝ) - (σ : ℝ)],
        ![(σ : ℝ), (n : ℝ) - (σ : ℝ) - 1 - 2 * (σ : ℝ) / (n : ℝ)]] i j := by rfl

/-- Characteristic polynomial of `ngShiftedSumQuotient n σ` when `n ≠ 0`:
`(ngShiftedSumQuotient n σ).charpoly = X^2 + (4 σ / n - n) X + (4 σ^2 / n^2 - 4 σ - 1 + n)`. -/
theorem charpoly_ngShiftedSumQuotient {n : ℕ} (hn : n ≠ 0) (σ : ℕ) :
    (ngShiftedSumQuotient n σ).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (4 * (σ : ℝ) / (n : ℝ) - (n : ℝ)) * Polynomial.X +
        Polynomial.C (4 * (σ : ℝ) ^ 2 / (n : ℝ) ^ 2 - 4 * (σ : ℝ) - 1 + (n : ℝ)) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [ngShiftedSumQuotient_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have htr :
      -((σ : ℝ) + 1 - 2 * (σ : ℝ) / (n : ℝ) +
          ((n : ℝ) - (σ : ℝ) - 1 - 2 * (σ : ℝ) / (n : ℝ))) =
        4 * (σ : ℝ) / (n : ℝ) - (n : ℝ) := by ring
  have hdet :
      ((σ : ℝ) + 1 - 2 * (σ : ℝ) / (n : ℝ)) *
          ((n : ℝ) - (σ : ℝ) - 1 - 2 * (σ : ℝ) / (n : ℝ)) -
        ((n : ℝ) - (σ : ℝ)) * (σ : ℝ) =
        4 * (σ : ℝ) ^ 2 / (n : ℝ) ^ 2 - 4 * (σ : ℝ) - 1 + (n : ℝ) := by
    field_simp [hnR]
    ring
  rw [sub_eq_add_neg (_ ^ 2), ← neg_mul, ← Polynomial.C_neg, htr, hdet]

private lemma ncard_le_card_verts {V : Type*} [Fintype V] (S : Set V) :
    S.ncard ≤ Fintype.card V :=
  (Set.ncard_le_ncard (Set.subset_univ S)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- When `0 < S.ncard` and `S.ncard < Fintype.card V`, the `(S, Sᶜ)` indicator map
`Sᶜ.indicator (fun _ ↦ (1 : Fin 2))` (sending `S` to `0` and `Sᶜ` to `1`) is a surjective equitable
partition of `M = J + 2 I_S - (1 + 2 |S| / |V|) I` with quotient matrix
`ngShiftedSumQuotient (Fintype.card V) S.ncard`. -/
theorem isEquitablePartition_ngShiftedSumQuotient {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} (hpos : 0 < S.ncard) (hlt : S.ncard < Fintype.card V) :
    let π : V → Fin 2 := Sᶜ.indicator fun _ ↦ (1 : Fin 2)
    let M : Matrix V V ℝ :=
      Matrix.allOnes V V ℝ + 2 • Matrix.diagonal (S.indicator fun _ ↦ (1 : ℝ)) -
        (1 + 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ)) • 1
    Function.Surjective π ∧
      Matrix.IsEquitablePartition π (ngShiftedSumQuotient (Fintype.card V) S.ncard) M := by
  classical
  intro π M
  have hS_ne : S.Nonempty := Set.nonempty_of_ncard_ne_zero hpos.ne'
  have hSc_ne : Sᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro hSu
    have hcard : S.ncard = Fintype.card V := by
      rw [hSu, Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  have hsurj : Function.Surjective π := by
    intro b
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · obtain ⟨u, hu⟩ := hS_ne
      exact ⟨u, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu) _⟩
    · obtain ⟨v, hv⟩ := hSc_ne
      exact ⟨v, Set.indicator_of_mem hv _⟩
  refine ⟨hsurj, fun i b ↦ ?_⟩
  have hfilt0 : Finset.univ.filter (fun j : V ↦ π j = 0) = Finset.univ.filter (· ∈ S) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, π]
    by_cases hj : j ∈ S <;> simp [hj]
  have hfilt1 : Finset.univ.filter (fun j : V ↦ π j = 1) = Finset.univ.filter (· ∉ S) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, π]
    by_cases hj : j ∈ S <;> simp [hj]
  have hcard0 : (Finset.univ.filter (· ∈ S)).card = S.ncard := by
    simpa using (Set.ncard_eq_toFinset_card' S).symm
  have hcard1 : (Finset.univ.filter (· ∉ S)).card = Fintype.card V - S.ncard := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ S)
      (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, hcard0] at htot
    omega
  set n := Fintype.card V
  set σ := S.ncard
  have hM_ne : ∀ u v : V, u ≠ v → M u v = 1 := fun u v huv ↦ by
    dsimp only [M]
    rw [two_smul]
    simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  by_cases hi : i ∈ S
  · have hπi : π i = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi) _
    have hi0 : i ∈ Finset.univ.filter (· ∈ S) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rcases hb with rfl | rfl
    · rw [hfilt0, hπi, ← Finset.add_sum_erase _ _ hi0]
      have herase :
          ∑ j ∈ (Finset.univ.filter (· ∈ S)).erase i, M i j =
            ∑ _j ∈ (Finset.univ.filter (· ∈ S)).erase i, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ hM_ne i j (Finset.mem_erase.mp hj).1.symm
      have hdiag : M i i = 2 - 2 * (σ : ℝ) / (n : ℝ) := by
        dsimp only [M]
        rw [two_smul]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.allOnes_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, Set.indicator_of_mem hi, Matrix.one_apply_eq, smul_eq_mul]
        ring
      rw [hdiag, herase, Finset.sum_const, Finset.card_erase_of_mem hi0, hcard0, nsmul_eq_mul,
        Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one]
      simp only [ngShiftedSumQuotient_apply, Matrix.cons_val_zero]
      ring
    · rw [hfilt1, hπi]
      have hoff :
          ∑ j ∈ Finset.univ.filter (· ∉ S), M i j =
            ∑ _j ∈ Finset.univ.filter (· ∉ S), (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ hM_ne i j (fun h ↦ (Finset.mem_filter.mp hj).2 (h ▸ hi))
      rw [hoff, Finset.sum_const, hcard1, nsmul_eq_mul, Nat.cast_sub hlt.le]
      simp only [ngShiftedSumQuotient_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  · have hπi : π i = 1 := Set.indicator_of_mem hi _
    have hi1 : i ∈ Finset.univ.filter (· ∉ S) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rcases hb with rfl | rfl
    · rw [hfilt0, hπi]
      have hoff :
          ∑ j ∈ Finset.univ.filter (· ∈ S), M i j =
            ∑ _j ∈ Finset.univ.filter (· ∈ S), (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ hM_ne i j (fun h ↦ hi (h ▸ (Finset.mem_filter.mp hj).2))
      rw [hoff, Finset.sum_const, hcard0, nsmul_eq_mul]
      simp only [ngShiftedSumQuotient_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    · rw [hfilt1, hπi, ← Finset.add_sum_erase _ _ hi1]
      have herase :
          ∑ j ∈ (Finset.univ.filter (· ∉ S)).erase i, M i j =
            ∑ _j ∈ (Finset.univ.filter (· ∉ S)).erase i, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ hM_ne i j (Finset.mem_erase.mp hj).1.symm
      have hdiag : M i i = -(2 * (σ : ℝ) / (n : ℝ)) := by
        dsimp only [M]
        rw [two_smul]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.allOnes_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, Set.indicator_of_notMem hi, Matrix.one_apply_eq, smul_eq_mul]
        ring
      rw [hdiag, herase, Finset.sum_const, Finset.card_erase_of_mem hi1, hcard1, nsmul_eq_mul,
        Nat.cast_sub (show 1 ≤ n - σ by omega), Nat.cast_sub hlt.le, Nat.cast_one]
      simp only [ngShiftedSumQuotient_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring

/-- When `0 < S.ncard < Fintype.card V`, the roots of `(ngShiftedSumQuotient |V| |S|).charpoly` are
contained (with multiplicity) in the root multiset of the shifted matrix sum
`M = J + 2 I_S - (1 + 2 |S| / |V|) I`. -/
theorem roots_charpoly_ngShiftedSumQuotient_le {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} (hpos : 0 < S.ncard) (hlt : S.ncard < Fintype.card V) :
    let M : Matrix V V ℝ :=
      Matrix.allOnes V V ℝ + 2 • Matrix.diagonal (S.indicator fun _ ↦ (1 : ℝ)) -
        (1 + 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ)) • 1
    (ngShiftedSumQuotient (Fintype.card V) S.ncard).charpoly.roots ≤ M.charpoly.roots := by
  intro M
  have hsymm : M.IsSymm :=
    (Matrix.isSymm_allOnes.add ((Matrix.isSymm_diagonal _).smul 2)).sub (Matrix.isSymm_one.smul _)
  obtain ⟨hsurj, heq⟩ := isEquitablePartition_ngShiftedSumQuotient hpos hlt
  exact (roots_charpoly_quotient_le_of_isEquitablePartition hsymm hsurj heq).2.2.2.1

private lemma loopedEnergy_le_two_mul_card_mul_spectralRadius_sub {V : Type*} [Fintype V]
    [DecidableEq V] (L : LoopedGraph V) :
    L.energy ≤
      2 * (Fintype.card V : ℝ) *
        (loopedSpectralRadius L - (L.loopSet.ncard : ℝ) / (Fintype.card V : ℝ)) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [Fintype.card_eq_zero]
  · set n : ℝ := (Fintype.card V : ℝ)
    set σ : ℝ := (L.loopSet.ncard : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hn_ne : n ≠ 0 := hn_pos.ne'
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    have hρ : loopedSpectralRadius L = L.adjEigenvalues i₀ :=
      loopedSpectralRadius_eq_adjEigenvalues_zero L
    have hsum_zero : ∑ i : Fin (Fintype.card V), (L.adjEigenvalues i - σ / n) = 0 := by
      rw [Finset.sum_sub_distrib, L.sum_adjEigenvalues_eq_ncard_loopSet, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_ne, sub_self]
    have htop_le : ∀ i : Fin (Fintype.card V), L.adjEigenvalues i ≤ L.adjEigenvalues i₀ :=
      fun i ↦ L.adjEigenvalues_antitone (Nat.zero_le i.1)
    have hM_nn : 0 ≤ L.adjEigenvalues i₀ - σ / n := by
      have hle : (0 : ℝ) ≤ ∑ _i : Fin (Fintype.card V), (L.adjEigenvalues i₀ - σ / n) := by
        rw [← hsum_zero]
        exact Finset.sum_le_sum fun i _ ↦ sub_le_sub_right (htop_le i) _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      exact nonneg_of_mul_nonneg_right hle hn_pos
    have hterm : ∀ i : Fin (Fintype.card V),
        |L.adjEigenvalues i - σ / n| + (L.adjEigenvalues i - σ / n) ≤
          2 * (L.adjEigenvalues i₀ - σ / n) := fun i ↦ by
      by_cases hi : 0 ≤ L.adjEigenvalues i - σ / n
      · rw [abs_of_nonneg hi]
        linarith [htop_le i]
      · push Not at hi
        rw [abs_of_neg hi]
        linarith
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset _)) ↦ hterm i
    rw [Finset.sum_add_distrib, hsum_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← LoopedGraph.energy_def, ← hρ] at hsum_le
    linarith

private lemma energy_sum_le_of_spectralRadius_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) (hn : 2 ≤ Fintype.card V)
    (hng : selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ≤
      2 * (S.ncard : ℝ) / (Fintype.card V : ℝ) +
        Real.sqrt 2 *
          Real.sqrt (2 * (S.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) *
            ((Fintype.card V : ℝ) - (S.ncard : ℝ)) / (Fintype.card V : ℝ) ^ 2 +
            ((Fintype.card V : ℝ) - 1) ^ 2)) :
    G.selfLoopEnergy S + (selfLoopCompl G S).energy ≤
      ngEnergyUpperBound (Fintype.card V) S.ncard := by
  set n : ℝ := (Fintype.card V : ℝ)
  set σ : ℝ := (S.ncard : ℝ)
  have hn_ge : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have h1 := loopedEnergy_le_two_mul_card_mul_spectralRadius_sub (G.withLoops S)
  rw [G.loopSet_withLoops, ← SimpleGraph.selfLoopEnergy_def, ← selfLoopSpectralRadius_def] at h1
  have h2 := loopedEnergy_le_two_mul_card_mul_spectralRadius_sub (selfLoopCompl G S)
  have hloop_compl : (selfLoopCompl G S).loopSet = S := by simp [selfLoopCompl_eq]
  rw [hloop_compl] at h2
  have hsum_eig :
      G.selfLoopEnergy S + (selfLoopCompl G S).energy ≤
        2 * n * (selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S)) -
          4 * σ := by
    have hmul1 : 2 * n * (selfLoopSpectralRadius G S - σ / n) =
        2 * n * selfLoopSpectralRadius G S - 2 * σ := by field_simp [hn_ne]
    have hmul2 : 2 * n * (loopedSpectralRadius (selfLoopCompl G S) - σ / n) =
        2 * n * loopedSpectralRadius (selfLoopCompl G S) - 2 * σ := by field_simp [hn_ne]
    linarith
  have hstep :
      2 * n * (selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S)) - 4 * σ ≤
        2 * n *
          (2 * σ / n +
            Real.sqrt 2 *
              Real.sqrt (2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2)) -
          4 * σ := by
    nlinarith
  have hrhs :
      2 * n *
          (2 * σ / n +
            Real.sqrt 2 *
              Real.sqrt (2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2)) -
        4 * σ =
        ngEnergyUpperBound (Fintype.card V) S.ncard := by
    have hcancel : 2 * n * (2 * σ / n) = 4 * σ := by field_simp [hn_ne]; ring
    have hnsqrt : n * Real.sqrt (2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2) =
        Real.sqrt (2 * σ * (n - 1) * (n - σ) + (n ^ 2 - n) ^ 2) := by
      calc
        n * Real.sqrt (2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2)
            = Real.sqrt (n ^ 2) *
                Real.sqrt (2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2) := by
              rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt (n ^ 2 * (2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2)) :=
              (Real.sqrt_mul (sq_nonneg n) _).symm
        _ = Real.sqrt (2 * σ * (n - 1) * (n - σ) + (n ^ 2 - n) ^ 2) := by
              congr 1; field_simp [hn_ne]
    calc
      2 * n *
            (2 * σ / n +
              Real.sqrt 2 *
                Real.sqrt (2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2)) -
          4 * σ
          = 2 * n * (2 * σ / n) - 4 * σ +
              2 * Real.sqrt 2 *
                (n * Real.sqrt (2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2)) := by ring
      _ = ngEnergyUpperBound (Fintype.card V) S.ncard := by
            rw [hcancel, sub_self, zero_add, hnsqrt, ngEnergyUpperBound_def]
  exact hsum_eig.trans (hstep.trans_eq hrhs)

/-- Nordhaus–Gaddum upper bound for the sum of the Gutman energies of `G.withLoops S` and its
self-loop complement `selfLoopCompl G S` on `n ≥ 2` vertices:
`G.selfLoopEnergy S + (selfLoopCompl G S).energy ≤ ngEnergyUpperBound |V| |S|`. -/
theorem selfLoopEnergy_add_compl_le_ngEnergyUpperBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) (hn : 2 ≤ Fintype.card V) :
    G.selfLoopEnergy S + (selfLoopCompl G S).energy ≤
      ngEnergyUpperBound (Fintype.card V) S.ncard :=
  energy_sum_le_of_spectralRadius_sum_le G S hn
    (nordhaus_gaddum_selfLoopSpectralRadius_upper G S hn)

private lemma traceNorm_eq_sum_map_abs_roots_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℝ} (hH : H.IsHermitian) :
    H.traceNorm = (H.charpoly.roots.map abs).sum := by
  rw [hH.traceNorm_eq_sum_abs_eigenvalues₀, hH.roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
  rfl

private lemma charpoly_add_smul_one {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (c : R) :
    (A + c • (1 : Matrix V V R)).charpoly = A.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C c)
  have hcm : (A + c • (1 : Matrix V V R)).charmatrix = A.charmatrix.map φ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [φ, Matrix.charmatrix_apply_eq]
      ring
    · simp [φ, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.one_apply_ne hij]
  rw [Matrix.charpoly, hcm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.charpoly]
  rfl

private lemma roots_prod_linear_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hprod_ne : (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f i)
    have hlin_ne : Polynomial.X - Polynomial.C (f a) ≠ 0 := Polynomial.X_sub_C_ne_zero (f a)
    rw [Finset.prod_insert ha, Polynomial.roots_mul (mul_ne_zero hlin_ne hprod_ne),
      Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons,
      Multiset.singleton_add]

private lemma traceNorm_adjMatrix_sub_loopDensity {V : Type*} [Fintype V] [DecidableEq V]
    (L : LoopedGraph V) :
    (L.adjMatrix ℝ - ((L.loopSet.ncard : ℝ) / (Fintype.card V : ℝ)) • 1).traceNorm = L.energy := by
  set c : ℝ := (L.loopSet.ncard : ℝ) / (Fintype.card V : ℝ)
  let X : Matrix V V ℝ := L.adjMatrix ℝ - c • 1
  have hXherm : X.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((L.isSymm_adjMatrix ℝ).sub (Matrix.isSymm_one.smul c))
  have hcp :
      X.charpoly =
        ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (L.adjEigenvalues i - c)) := by
    have hsub : X = L.adjMatrix ℝ + (-c) • 1 := by simp [X, sub_eq_add_neg]
    rw [hsub, charpoly_add_smul_one, L.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [sub_eq_add_neg, add_assoc]
  rw [traceNorm_eq_sum_map_abs_roots_charpoly hXherm, hcp, roots_prod_linear_real,
    Multiset.map_map]
  rfl

private lemma roots_charpoly_allOnes_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (c : ℝ) :
    (Matrix.allOnes ι ι ℝ + c • 1).charpoly.roots =
      {(Fintype.card ι : ℝ) + c} + Multiset.replicate (Fintype.card ι - 1) c := by
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hall :
      (Matrix.allOnes ι ι ℝ).charpoly =
        (Polynomial.X - Polynomial.C (Fintype.card ι : ℝ)) *
          Polynomial.X ^ (Fintype.card ι - 1) := by
    rw [Matrix.allOnes_eq_vecMulVec, Matrix.charpoly_vecMulVec]
    simp only [dotProduct, Finset.sum_const, Finset.card_univ, mul_one, nsmul_eq_mul,
      Polynomial.smul_eq_C_mul]
    conv_lhs => enter [1]; rw [← Nat.sub_add_cancel h1, pow_succ]
    ring
  have hcp :
      (Matrix.allOnes ι ι ℝ + c • 1).charpoly =
        (Polynomial.X - Polynomial.C ((Fintype.card ι : ℝ) + c)) *
          (Polynomial.X - Polynomial.C c) ^ (Fintype.card ι - 1) := by
    rw [charpoly_add_smul_one, hall, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    congr 1
    ext
    simp
    ring
  rw [hcp,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton]

private lemma traceNorm_allOnes_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) :
    (Matrix.allOnes V V ℝ - 1).traceNorm = 2 * (Fintype.card V : ℝ) - 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hH : (Matrix.allOnes V V ℝ - 1).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_allOnes.sub Matrix.isSymm_one)
  have hsub : Matrix.allOnes V V ℝ - (1 : Matrix V V ℝ) = Matrix.allOnes V V ℝ + (-1 : ℝ) • 1 := by
    ext i j; simp [sub_eq_add_neg]
  have hn_ge : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [traceNorm_eq_sum_map_abs_roots_charpoly hH, hsub, roots_charpoly_allOnes_add_smul_one (-1),
    Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one,
    show (Fintype.card V : ℝ) + -1 = (Fintype.card V : ℝ) - 1 by ring,
    abs_of_nonneg (show 0 ≤ (Fintype.card V : ℝ) - 1 by linarith), abs_neg, abs_one]
  ring

private lemma traceNorm_ngShiftedSum_of_pos_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} (hpos : 0 < S.ncard) (hlt : S.ncard < Fintype.card V) :
    (Matrix.allOnes V V ℝ + 2 • Matrix.diagonal (S.indicator fun _ ↦ (1 : ℝ)) -
        (1 + 2 * (S.ncard : ℝ) / (Fintype.card V : ℝ)) • 1).traceNorm =
      ngEnergyLowerBound (Fintype.card V) S.ncard := by
  classical
  set n := Fintype.card V
  set σ := S.ncard
  let c₁ : ℝ := 1 - 2 * (σ : ℝ) / (n : ℝ)
  let c₂ : ℝ := -1 - 2 * (σ : ℝ) / (n : ℝ)
  let M : Matrix V V ℝ :=
    Matrix.allOnes V V ℝ + 2 • Matrix.diagonal (S.indicator fun _ ↦ (1 : ℝ)) -
      (1 + 2 * (σ : ℝ) / (n : ℝ)) • 1
  have hMherm : M.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr <|
      (Matrix.isSymm_allOnes.add ((Matrix.isSymm_diagonal _).smul 2)).sub
        (Matrix.isSymm_one.smul _)
  have hcardS : Fintype.card ↥S = σ := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum_card : Fintype.card ↥S + Fintype.card ↥Sᶜ = n := by
    simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl S)
  have hcardSc : Fintype.card ↥Sᶜ = n - σ := by omega
  have : Nonempty ↥S := Fintype.card_pos_iff.mp (hcardS ▸ hpos)
  have : Nonempty ↥Sᶜ := Fintype.card_pos_iff.mp (by omega)
  let e : ↥S ⊕ ↥Sᶜ ≃ V := Equiv.Set.sumCompl S
  let M₁ : Matrix ↥S ↥S ℝ := Matrix.allOnes ↥S ↥S ℝ + c₁ • 1
  let M₂ : Matrix ↥Sᶜ ↥Sᶜ ℝ := Matrix.allOnes ↥Sᶜ ↥Sᶜ ℝ + c₂ • 1
  have hM_ne : ∀ u v : V, u ≠ v → M u v = 1 := fun u v huv ↦ by
    dsimp only [M]
    rw [two_smul]
    simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
  have hreind :
      Matrix.reindex e.symm e.symm M =
        Matrix.fromBlocks M₁ (Matrix.allOnes ↥S ↥Sᶜ ℝ) (Matrix.allOnes ↥Sᶜ ↥S ℝ) M₂ := by
    ext (u₁ | u₁) (u₂ | u₂)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁]
      by_cases hu : u₁ = u₂
      · subst hu
        dsimp only [M, M₁, c₁]
        rw [two_smul]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.allOnes_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, Matrix.one_apply_eq, e, Equiv.Set.sumCompl_apply_inl,
          Set.indicator_of_mem u₁.2, smul_eq_mul]
        ring
      · have hne : e (.inl u₁) ≠ e (.inl u₂) := e.injective.ne (Sum.inl_injective.ne hu)
        rw [hM_ne _ _ hne]
        simp [M₁, Matrix.one_apply_ne hu]
    · have hne : e (.inl u₁) ≠ e (.inr u₂) := e.injective.ne (by simp)
      simpa using hM_ne _ _ hne
    · have hne : e (.inr u₁) ≠ e (.inl u₂) := e.injective.ne (by simp)
      simpa using hM_ne _ _ hne
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂]
      by_cases hu : u₁ = u₂
      · subst hu
        dsimp only [M, M₂, c₂]
        rw [two_smul]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.allOnes_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, Matrix.one_apply_eq, e, Equiv.Set.sumCompl_apply_inr,
          Set.indicator_of_notMem u₁.2, smul_eq_mul]
        ring
      · have hne : e (.inr u₁) ≠ e (.inr u₂) := e.injective.ne (Sum.inr_injective.ne hu)
        rw [hM_ne _ _ hne]
        simp [M₂, Matrix.one_apply_ne hu]
  have hchar : M.charpoly =
      (Matrix.fromBlocks M₁ (Matrix.allOnes ↥S ↥Sᶜ ℝ) (Matrix.allOnes ↥Sᶜ ↥S ℝ) M₂).charpoly := by
    rw [← hreind, Matrix.charpoly_reindex]
  have hM₁_symm : M₁.IsSymm := Matrix.isSymm_allOnes.add (Matrix.isSymm_one.smul c₁)
  have hM₂_symm : M₂.IsSymm := Matrix.isSymm_allOnes.add (Matrix.isSymm_one.smul c₂)
  have hrow₁ : M₁.HasConstRowSum ((σ : ℝ) + c₁) := by
    have hA : (Matrix.allOnes ↥S ↥S ℝ).HasConstRowSum (σ : ℝ) := by
      simpa [hcardS] using Matrix.hasConstRowSum_allOnes (ι := ↥S) (κ := ↥S) (R := ℝ)
    simpa [M₁, smul_eq_mul] using hA.add (Matrix.hasConstRowSum_one.smul c₁)
  have hrow₂ : M₂.HasConstRowSum ((n : ℝ) - (σ : ℝ) + c₂) := by
    have hA : (Matrix.allOnes ↥Sᶜ ↥Sᶜ ℝ).HasConstRowSum ((n : ℝ) - (σ : ℝ)) := by
      have h0 := Matrix.hasConstRowSum_allOnes (ι := ↥Sᶜ) (κ := ↥Sᶜ) (R := ℝ)
      rwa [hcardSc, Nat.cast_sub hlt.le] at h0
    simpa [M₂, smul_eq_mul] using hA.add (Matrix.hasConstRowSum_one.smul c₂)
  have herase₁ : M₁.charpoly.roots.erase ((σ : ℝ) + c₁) = Multiset.replicate (σ - 1) c₁ := by
    dsimp only [M₁]
    rw [roots_charpoly_allOnes_add_smul_one c₁, hcardS, Multiset.singleton_add,
      Multiset.erase_cons_head]
  have herase₂ :
      M₂.charpoly.roots.erase ((n : ℝ) - (σ : ℝ) + c₂) = Multiset.replicate (n - σ - 1) c₂ := by
    dsimp only [M₂]
    rw [roots_charpoly_allOnes_add_smul_one c₂, hcardSc, Nat.cast_sub hlt.le,
      Multiset.singleton_add, Multiset.erase_cons_head]
  have hroots :=
    Matrix.IsSymm.roots_charpoly_fromBlocks_allOnes hM₁_symm hM₂_symm hrow₁ hrow₂
  rw [herase₁, herase₂, hcardS, hcardSc, Nat.cast_sub hlt.le] at hroots
  have hrsum : ((σ : ℝ) + c₁) + ((n : ℝ) - (σ : ℝ) + c₂) = (n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) := by
    dsimp only [c₁, c₂]; ring
  have hdisc :
      (((σ : ℝ) + c₁) - ((n : ℝ) - (σ : ℝ) + c₂)) ^ 2 + 4 * (σ : ℝ) * ((n : ℝ) - (σ : ℝ)) =
        ((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ) := by
    dsimp only [c₁, c₂]; ring
  rw [hrsum, hdisc] at hroots
  have hc₂_abs : |c₂| = 1 + 2 * (σ : ℝ) / (n : ℝ) := by
    have hnn : 0 ≤ 1 + 2 * (σ : ℝ) / (n : ℝ) := by positivity
    rw [show c₂ = -(1 + 2 * (σ : ℝ) / (n : ℝ)) by dsimp only [c₂]; ring, abs_neg,
      abs_of_nonneg hnn]
  rw [traceNorm_eq_sum_map_abs_roots_charpoly hMherm, hchar, hroots, Multiset.map_add,
    Multiset.map_add, Multiset.sum_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hpos),
    Nat.cast_sub (show 1 ≤ n - σ by omega), Nat.cast_sub hlt.le, Nat.cast_one, hc₂_abs]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, abs_div, show |(2 : ℝ)| = 2 by norm_num, c₁, ngEnergyLowerBound_def]
  ring

/-- Nordhaus–Gaddum lower bound for the sum of the Gutman energies of `G.withLoops S` and its
self-loop complement `selfLoopCompl G S` on `n ≥ 2` vertices:
`ngEnergyLowerBound |V| |S| ≤ G.selfLoopEnergy S + (selfLoopCompl G S).energy`. -/
theorem ngEnergyLowerBound_le_selfLoopEnergy_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) (hn : 2 ≤ Fintype.card V) :
    ngEnergyLowerBound (Fintype.card V) S.ncard ≤
      G.selfLoopEnergy S + (selfLoopCompl G S).energy := by
  set n := Fintype.card V
  set σ := S.ncard
  let X : Matrix V V ℝ := (G.withLoops S).adjMatrix ℝ - ((σ : ℝ) / (n : ℝ)) • 1
  let Y : Matrix V V ℝ := (selfLoopCompl G S).adjMatrix ℝ - ((σ : ℝ) / (n : ℝ)) • 1
  let M : Matrix V V ℝ :=
    Matrix.allOnes V V ℝ + 2 • Matrix.diagonal (S.indicator fun _ ↦ (1 : ℝ)) -
      (1 + 2 * (σ : ℝ) / (n : ℝ)) • 1
  have hXY : X + Y = M := by
    have hsum := adjMatrix_withLoops_add_selfLoopCompl_eq_allOnes G S ℝ
    ext i j
    have hij := congrFun (congrFun hsum i) j
    dsimp only [X, Y, M]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith [show (1 + 2 * (σ : ℝ) / (n : ℝ)) * (1 : Matrix V V ℝ) i j =
      (1 : Matrix V V ℝ) i j + 2 * ((σ : ℝ) / (n : ℝ) * (1 : Matrix V V ℝ) i j) by ring]
  have hX : X.traceNorm = G.selfLoopEnergy S := by
    simpa [X, σ, n, SimpleGraph.selfLoopEnergy_def] using
      traceNorm_adjMatrix_sub_loopDensity (G.withLoops S)
  have hY : Y.traceNorm = (selfLoopCompl G S).energy := by
    have hloop : (selfLoopCompl G S).loopSet.ncard = σ := by simp [selfLoopCompl_eq, σ]
    simpa [Y, hloop, n] using traceNorm_adjMatrix_sub_loopDensity (selfLoopCompl G S)
  have hM : M.traceNorm = ngEnergyLowerBound n σ := by
    have hle : σ ≤ n := ncard_le_card_verts S
    rcases Nat.eq_zero_or_pos σ with h0 | hpos
    · have hempty : S = ∅ := (Set.ncard_eq_zero (s := S)).mp h0
      have hM_eq : M = Matrix.allOnes V V ℝ - 1 := by
        ext i j
        simp [M, hempty, h0]
      rw [hM_eq, traceNorm_allOnes_sub_one hn, h0, ngEnergyLowerBound_zero hn]
    · rcases eq_or_lt_of_le hle with hfull | hlt
      · have huniv : S = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ S)
          (by simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hfull.ge)
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdiv : 2 * (σ : ℝ) / (n : ℝ) = 2 := by rw [hfull]; field_simp [hn_ne]
        have hM_eq : M = Matrix.allOnes V V ℝ - 1 := by
          ext i j
          dsimp only [M]
          rw [two_smul]
          by_cases hij : i = j
          · subst hij
            simp only [huniv, hdiv, Matrix.sub_apply, Matrix.add_apply, Matrix.allOnes_apply,
              Matrix.smul_apply, Matrix.diagonal_apply_eq, Set.indicator_univ, Matrix.one_apply_eq,
              smul_eq_mul]
            ring
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        rw [hM_eq, traceNorm_allOnes_sub_one hn, hfull, ngEnergyLowerBound_self hn]
      · exact traceNorm_ngShiftedSum_of_pos_of_lt hpos hlt
  have hdayso := (traceNorm_le_add_and_eq_iff_exists_orthogonal_posSemidef hXY).1
  rwa [hM, hX, hY] at hdayso

/-- Two-sided Nordhaus–Gaddum bounds for the Gutman energy of a self-loop graph `G.withLoops S` and
its self-loop complement `selfLoopCompl G S` on `n ≥ 2` vertices:
`ngEnergyLowerBound |V| |S| ≤ G.selfLoopEnergy S + (selfLoopCompl G S).energy` and
`G.selfLoopEnergy S + (selfLoopCompl G S).energy ≤ ngEnergyUpperBound |V| |S|`. -/
theorem nordhaus_gaddum_selfLoopEnergy_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) (hn : 2 ≤ Fintype.card V) :
    ngEnergyLowerBound (Fintype.card V) S.ncard ≤
        G.selfLoopEnergy S + (selfLoopCompl G S).energy ∧
      G.selfLoopEnergy S + (selfLoopCompl G S).energy ≤
        ngEnergyUpperBound (Fintype.card V) S.ncard :=
  ⟨ngEnergyLowerBound_le_selfLoopEnergy_add_compl G S hn,
    selfLoopEnergy_add_compl_le_ngEnergyUpperBound G S hn⟩

/-- Formulation of `nordhaus_gaddum_selfLoopEnergy_bounds` written directly in terms of
`Gᶜ.selfLoopEnergy S`. -/
theorem nordhaus_gaddum_selfLoopEnergy_compl_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) (hn : 2 ≤ Fintype.card V) :
    ngEnergyLowerBound (Fintype.card V) S.ncard ≤
        G.selfLoopEnergy S + Gᶜ.selfLoopEnergy S ∧
      G.selfLoopEnergy S + Gᶜ.selfLoopEnergy S ≤
        ngEnergyUpperBound (Fintype.card V) S.ncard := by
  have heq : (selfLoopCompl G S).energy = Gᶜ.selfLoopEnergy S := by
    rw [selfLoopCompl_eq, SimpleGraph.selfLoopEnergy_def]
  rw [← heq]
  exact nordhaus_gaddum_selfLoopEnergy_bounds G S hn

/-- Two-sided Nordhaus–Gaddum bounds for `G.selfLoopEnergy S + (selfLoopCompl G S).energy` on a
finite simple graph `G` of order `n ≥ 2` and positive size `m = G.edgeFinset.card ≥ 1`. -/
theorem nordhaus_gaddum_selfLoopEnergy_bounds_of_card_edgeFinset_pos {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ G.edgeFinset.card) :
    ngEnergyLowerBound (Fintype.card V) S.ncard ≤
        G.selfLoopEnergy S + (selfLoopCompl G S).energy ∧
      G.selfLoopEnergy S + (selfLoopCompl G S).energy ≤
        ngEnergyUpperBound (Fintype.card V) S.ncard := by
  classical
  refine ⟨ngEnergyLowerBound_le_selfLoopEnergy_add_compl G S hn, ?_⟩
  set n : ℝ := (Fintype.card V : ℝ)
  set σ : ℝ := (S.ncard : ℝ)
  have hn_ge : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_ne : n ≠ 0 := by linarith
  have hσ_le : σ ≤ n := Nat.cast_le.mpr (ncard_le_card_verts S)
  have h1 := selfLoopSpectralRadius_le_loopDensity_add_sqrt_of_card_edgeFinset_pos G S hn hm
  have h2 := selfLoopSpectralRadius_le_loopDensity_add_sqrt Gᶜ S hn
  let x : ℝ := σ * (n - 1) * (n - σ) / n ^ 2 + 2 * (G.edgeFinset.card : ℝ) * (n - 1) / n
  let y : ℝ := σ * (n - 1) * (n - σ) / n ^ 2 + 2 * (Gᶜ.edgeFinset.card : ℝ) * (n - 1) / n
  have hx : 0 ≤ x := add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith))
      (sq_nonneg n))
    (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have hy : 0 ≤ y := add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith))
      (sq_nonneg n))
    (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have hsqrt : Real.sqrt x + Real.sqrt y ≤ Real.sqrt 2 * Real.sqrt (x + y) := by
    have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (x + y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (add_nonneg hx hy)]
      nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  have hedg : 2 * ((G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ)) = n * (n - 1) := by
    have hdeg : ∀ v : V, (G.degree v : ℝ) + (Gᶜ.degree v : ℝ) = n - 1 := fun v ↦ by
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      rw [G.degree_compl, Nat.cast_sub (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)),
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      ring
    have hs1 : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hs2 : (∑ v : V, (Gᶜ.degree v : ℝ)) = 2 * (Gᶜ.edgeFinset.card : ℝ) := by
      exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges
    have htot : ∑ v : V, ((G.degree v : ℝ) + (Gᶜ.degree v : ℝ)) = n * (n - 1) := by
      simp_rw [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    rw [Finset.sum_add_distrib, hs1, hs2] at htot
    linarith
  have hxy : x + y = 2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2 := by
    dsimp only [x, y]
    have hedg_div :
        2 * (G.edgeFinset.card : ℝ) * (n - 1) / n +
          2 * (Gᶜ.edgeFinset.card : ℝ) * (n - 1) / n = (n - 1) ^ 2 := by
      rw [← add_div, show 2 * (G.edgeFinset.card : ℝ) * (n - 1) +
          2 * (Gᶜ.edgeFinset.card : ℝ) * (n - 1) =
          2 * ((G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ)) * (n - 1) by ring, hedg]
      field_simp [hn_ne]
    linarith [show σ * (n - 1) * (n - σ) / n ^ 2 + σ * (n - 1) * (n - σ) / n ^ 2 =
      2 * σ * (n - 1) * (n - σ) / n ^ 2 by ring]
  have hng :
      selfLoopSpectralRadius G S + loopedSpectralRadius (selfLoopCompl G S) ≤
        2 * σ / n + Real.sqrt 2 * Real.sqrt (2 * σ * (n - 1) * (n - σ) / n ^ 2 + (n - 1) ^ 2) := by
    rw [loopedSpectralRadius_selfLoopCompl, ← hxy]
    have h1' : selfLoopSpectralRadius G S ≤ σ / n + Real.sqrt x := h1
    have h2' : selfLoopSpectralRadius Gᶜ S ≤ σ / n + Real.sqrt y := h2
    linarith [show σ / n + σ / n = 2 * σ / n by ring]
  exact energy_sum_le_of_spectralRadius_sum_le G S hn hng

end NordhausGaddumEnergyBounds

/-! ### 4. High-Loop and Low-Loop Regime Reductions and Sign Non-Constancy -/

section RegimeSimplifications

/-- When `2 ≤ n` and `n / 2 < σ`, the loop-density term `1 - 2 σ / n` is strictly negative. -/
theorem one_sub_two_mul_div_neg_of_half_lt {n σ : ℕ} (hn : 2 ≤ n) (hgt : (n : ℝ) / 2 < (σ : ℝ)) :
    1 - 2 * (σ : ℝ) / (n : ℝ) < 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 1 < 2 * (σ : ℝ) / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr (by linarith)
  linarith

/-- When `2 ≤ n` and `n / 2 < σ ≤ n`, `n + √((n - 2)^2 + 8 σ) - 4 σ / n` is strictly positive. -/
theorem add_sqrt_sub_four_mul_div_pos_of_half_lt {n σ : ℕ} (hn : 2 ≤ n)
    (hgt : (n : ℝ) / 2 < (σ : ℝ)) (hle : σ ≤ n) :
    0 < (n : ℝ) + Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) - 4 * (σ : ℝ) / (n : ℝ) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hσ_le : (σ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
  have hdiv_le : 4 * (σ : ℝ) / (n : ℝ) ≤ 4 :=
    (div_le_iff₀ hn_pos).mpr (by linarith)
  have hrad_gt : (8 : ℝ) < ((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ) := by
    have hn_sq : (8 : ℝ) ≤ (n : ℝ) ^ 2 + 4 := by nlinarith
    have h8 : (n : ℝ) ^ 2 + 4 < ((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ) := by nlinarith
    linarith
  have hsqrt_gt : 2 < Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) := by
    have h4 : Real.sqrt 4 < Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) :=
      Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

/-- When `2 ≤ n` and `n / 2 < σ`, `4 σ / n + √((n - 2)^2 + 8 σ) - n` is strictly positive. -/
theorem four_mul_div_add_sqrt_sub_pos_of_half_lt {n σ : ℕ} (hn : 2 ≤ n)
    (hgt : (n : ℝ) / 2 < (σ : ℝ)) :
    0 < 4 * (σ : ℝ) / (n : ℝ) + Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) - (n : ℝ) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hdiv_gt : 2 < 4 * (σ : ℝ) / (n : ℝ) :=
    (lt_div_iff₀ hn_pos).mpr (by linarith)
  have hrad_ge : (n : ℝ) ^ 2 ≤ ((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ) := by nlinarith
  have hsqrt_ge : (n : ℝ) ≤ Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) := by
    calc
      (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hn_pos.le).symm
      _ ≤ Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) := Real.sqrt_le_sqrt hrad_ge
  linarith

/-- High-loop closed-form simplification of `ngEnergyLowerBound`: when `2 ≤ n` and
`n / 2 < σ ≤ n`, every absolute-value term in `ngEnergyLowerBound n σ` has a definite sign and
`ngEnergyLowerBound n σ = n - 4 σ / n + √((n - 2)^2 + 8 σ)`. -/
theorem ngEnergyLowerBound_eq_of_half_lt {n σ : ℕ} (hn : 2 ≤ n)
    (hgt : (n : ℝ) / 2 < (σ : ℝ)) (hle : σ ≤ n) :
    ngEnergyLowerBound n σ =
      (n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) + Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hs1 := one_sub_two_mul_div_neg_of_half_lt hn hgt
  have hs2 := add_sqrt_sub_four_mul_div_pos_of_half_lt hn hgt hle
  have hs3 := four_mul_div_add_sqrt_sub_pos_of_half_lt hn hgt
  rw [ngEnergyLowerBound_def, abs_of_neg hs1,
    abs_of_pos (show 0 < (n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) +
      Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) by linarith),
    abs_of_neg (show (n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) -
      Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) < 0 by linarith)]
  field_simp [hn_ne]
  ring

/-- When `2 ≤ n` and `σ ≤ n / 2`, the loop-density term `1 - 2 σ / n` is nonnegative. -/
theorem zero_le_one_sub_two_mul_div_of_le_half {n σ : ℕ} (hn : 2 ≤ n)
    (hle : (σ : ℝ) ≤ (n : ℝ) / 2) :
    0 ≤ 1 - 2 * (σ : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 2 * (σ : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  linarith

/-- When `2 ≤ n` and `σ ≤ n / 2`, `n - 4 σ / n` is nonnegative. -/
theorem zero_le_sub_four_mul_div_of_le_half {n σ : ℕ} (hn : 2 ≤ n)
    (hle : (σ : ℝ) ≤ (n : ℝ) / 2) :
    0 ≤ (n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2 : 4 * (σ : ℝ) / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
  linarith

/-- Low-loop simplification of `ngEnergyLowerBound`: when `2 ≤ n` and `σ ≤ n / 2`,
`ngEnergyLowerBound n σ = 3 n / 2 - 2 + 2 σ (1 - 1 / n - 2 σ / n) +
1 / 2 * √((n - 2)^2 + 8 σ) + 1 / 2 * |n - 4 σ / n - √((n - 2)^2 + 8 σ)|`. -/
theorem ngEnergyLowerBound_eq_of_le_half {n σ : ℕ} (hn : 2 ≤ n)
    (hle : (σ : ℝ) ≤ (n : ℝ) / 2) :
    ngEnergyLowerBound n σ =
      3 * (n : ℝ) / 2 - 2 +
        2 * (σ : ℝ) * (1 - 1 / (n : ℝ) - 2 * (σ : ℝ) / (n : ℝ)) +
        1 / 2 * Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) +
        1 / 2 * |(n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) -
          Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ))| := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hs1 := zero_le_one_sub_two_mul_div_of_le_half hn hle
  have hs2 := zero_le_sub_four_mul_div_of_le_half hn hle
  have hpos_sum :
      0 ≤ (n : ℝ) - 4 * (σ : ℝ) / (n : ℝ) + Real.sqrt (((n : ℝ) - 2) ^ 2 + 8 * (σ : ℝ)) :=
    add_nonneg hs2 (Real.sqrt_nonneg _)
  rw [ngEnergyLowerBound_def, abs_of_nonneg hs1, abs_of_nonneg hpos_sum]
  field_simp [hn_ne]
  ring

/-- On `n = 4`, the residual radical difference `n - 4 σ / n - √((n - 2)^2 + 8 σ)` does not have
constant sign on `[0, n / 2]`: it is strictly positive (`2 > 0`) at `σ = 0 ≤ 4 / 2` and strictly
negative (`2 - √20 < 0`) at `σ = 2 ≤ 4 / 2`. -/
theorem exists_pos_and_neg_ngSignTerm_le_half :
    ((0 : ℕ) : ℝ) ≤ (4 : ℝ) / 2 ∧
      ((2 : ℕ) : ℝ) ≤ (4 : ℝ) / 2 ∧
      0 < (4 : ℝ) - 4 * ((0 : ℕ) : ℝ) / (4 : ℝ) -
          Real.sqrt (((4 : ℝ) - 2) ^ 2 + 8 * ((0 : ℕ) : ℝ)) ∧
      (4 : ℝ) - 4 * ((2 : ℕ) : ℝ) / (4 : ℝ) -
          Real.sqrt (((4 : ℝ) - 2) ^ 2 + 8 * ((2 : ℕ) : ℝ)) < 0 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · push_cast
    rw [show ((4 : ℝ) - 2) ^ 2 + 8 * 0 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · push_cast
    rw [show (4 : ℝ) - 4 * 2 / 4 = 2 by norm_num,
      show ((4 : ℝ) - 2) ^ 2 + 8 * 2 = 20 by norm_num, sub_neg]
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end RegimeSimplifications

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete high-loop intended-domain witness on `SimpleGraph.pathGraph 4` (`n = 4 ≥ 2`,
`m = 3 ≥ 1`) with `S₁ = {0, 1, 2}` (`σ = 3 > 4 / 2`), combining
`nordhaus_gaddum_selfLoopEnergy_bounds_of_card_edgeFinset_pos` and
`ngEnergyLowerBound_eq_of_half_lt` evaluated explicitly to
`1 + 2 √7 ≤ G.selfLoopEnergy S₁ + (selfLoopCompl G S₁).energy ≤ 36`. -/
theorem pathGraph_four_three_loops_ngEnergy_witness :
    let G := SimpleGraph.pathGraph 4
    let S₁ : Set (Fin 4) := {0, 1, 2}
    2 ≤ Fintype.card (Fin 4) ∧
      1 ≤ G.edgeFinset.card ∧
      S₁.ncard = 3 ∧
      (4 : ℝ) / 2 < (S₁.ncard : ℝ) ∧
      ngEnergyLowerBound (Fintype.card (Fin 4)) S₁.ncard = 1 + 2 * Real.sqrt 7 ∧
      ngEnergyUpperBound (Fintype.card (Fin 4)) S₁.ncard = 36 ∧
      1 + 2 * Real.sqrt 7 ≤ G.selfLoopEnergy S₁ + (selfLoopCompl G S₁).energy ∧
      G.selfLoopEnergy S₁ + (selfLoopCompl G S₁).energy ≤ 36 := by
  intro G S₁
  have hn : 2 ≤ Fintype.card (Fin 4) := by decide
  have hm : 1 ≤ G.edgeFinset.card := by decide
  have hcardV : Fintype.card (Fin 4) = 4 := by decide
  have hS₁ : S₁.ncard = 3 := by
    have hcoe : (↑({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = S₁ := by simp [S₁]
    rw [← hcoe, Set.ncard_coe_finset]
    decide
  have hgt : (4 : ℝ) / 2 < (S₁.ncard : ℝ) := by rw [hS₁]; norm_num
  have hlow_eq : ngEnergyLowerBound 4 3 = 1 + 2 * Real.sqrt 7 := by
    rw [ngEnergyLowerBound_eq_of_half_lt (by decide : 2 ≤ 4)
        (by norm_num : (4 : ℝ) / 2 < (3 : ℕ)) (by decide : 3 ≤ 4)]
    push_cast
    rw [show ((4 : ℝ) - 2) ^ 2 + 8 * 3 = 2 ^ 2 * 7 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hup_eq : ngEnergyUpperBound 4 3 = 36 := by
    rw [ngEnergyUpperBound_def]
    push_cast
    rw [show (2 : ℝ) * 3 * (4 - 1) * (4 - 3) + (4 ^ 2 - 4) ^ 2 = 162 by norm_num,
      mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * 162 = 18 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18)]
    norm_num
  have hbounds := nordhaus_gaddum_selfLoopEnergy_bounds_of_card_edgeFinset_pos G S₁ hn hm
  rw [hcardV, hS₁, hlow_eq, hup_eq] at hbounds
  exact ⟨hn, hm, hS₁, hgt, by rw [hcardV, hS₁, hlow_eq], by rw [hcardV, hS₁, hup_eq],
    hbounds.1, hbounds.2⟩

/-- Concrete cross-section intended-domain witness on `SimpleGraph.pathGraph 4` (`n = 4 ≥ 2`,
`m = 3 ≥ 1`) with endpoint loop set `S₂ = {0, 3}` (`σ = 2 ≤ 4 / 2`), simultaneously verifying:
- line-graph strict energy increase `G.lineGraph.energy < (selfLoopLineGraph G S₂).energy` and the
  `-2` eigenvalue lower bound for `selfLoopLineGraph G S₂`,
- connected Nordhaus–Gaddum spectral-radius bounds `4 ≤ ρ(G_{S₂}) + ρ(\overline{G_{S₂}}) ≤ 1 + √21`,
- Nikiforov degree-deviation complement eigenvalue bounds
  `-5 ≤ λ_1(G_{S₂}) + λ_3(\overline{G_{S₂}}) ≤ 1`, and
- Nordhaus–Gaddum self-loop energy bounds with low-loop reduction
  `2 + 2 √5 ≤ G.selfLoopEnergy S₂ + (selfLoopCompl G S₂).energy ≤ 8 √21`. -/
theorem pathGraph_four_endpoints_cross_section_witness :
    let G := SimpleGraph.pathGraph 4
    let S₂ : Set (Fin 4) := {0, 3}
    G.Connected ∧ Gᶜ.Connected ∧ ¬ G.IsRegular ∧ degreeDeviation G = 2 ∧
      S₂.ncard = 2 ∧ (S₂.ncard : ℝ) ≤ (4 : ℝ) / 2 ∧
      G.lineGraph.energy < (selfLoopLineGraph G S₂).energy ∧
      (∀ i : Fin (Fintype.card (↥G.edgeSet ⊕ ↥S₂)),
        -2 ≤ (selfLoopLineGraph G S₂).adjEigenvalues i) ∧
      (4 ≤ selfLoopSpectralRadius G S₂ + loopedSpectralRadius (selfLoopCompl G S₂) ∧
        selfLoopSpectralRadius G S₂ + loopedSpectralRadius (selfLoopCompl G S₂) ≤
          1 + Real.sqrt 21) ∧
      (-5 ≤ (G.withLoops S₂).adjEigenvalues ⟨1, by decide⟩ +
          (selfLoopCompl G S₂).adjEigenvalues ⟨3, by decide⟩ ∧
        (G.withLoops S₂).adjEigenvalues ⟨1, by decide⟩ +
          (selfLoopCompl G S₂).adjEigenvalues ⟨3, by decide⟩ ≤ 1) ∧
      ngEnergyLowerBound (Fintype.card (Fin 4)) S₂.ncard = 2 + 2 * Real.sqrt 5 ∧
      ngEnergyUpperBound (Fintype.card (Fin 4)) S₂.ncard = 8 * Real.sqrt 21 ∧
      2 + 2 * Real.sqrt 5 ≤ G.selfLoopEnergy S₂ + (selfLoopCompl G S₂).energy ∧
      G.selfLoopEnergy S₂ + (selfLoopCompl G S₂).energy ≤ 8 * Real.sqrt 21 := by
  intro G S₂
  have hn : 2 ≤ Fintype.card (Fin 4) := by decide
  have hm : 1 ≤ G.edgeFinset.card := by decide
  have hcardV : Fintype.card (Fin 4) = 4 := by decide
  have hS₂ : S₂.ncard = 2 := Set.ncard_pair (by decide : (0 : Fin 4) ≠ 3)
  have hle_half : (S₂.ncard : ℝ) ≤ (4 : ℝ) / 2 := by rw [hS₂]; norm_num
  obtain ⟨hG, hGc, -, hng_rad, -, -⟩ := pathGraph_four_endpoints_nordhaus_gaddum_and_zagreb_witness
  obtain ⟨hnot_reg, hdev, heig_low, heig_up⟩ := nordhausGaddum_pathGraph_four_endpoints
  have hline_lt : G.lineGraph.energy < (selfLoopLineGraph G S₂).energy :=
    energy_lineGraph_lt_energy_selfLoopLineGraph G ⟨0, Or.inl rfl⟩
      (fun hbot ↦ absurd (show G.Adj 0 1 by decide) (by simp [hbot]))
  have hline_eig : ∀ i : Fin (Fintype.card (↥G.edgeSet ⊕ ↥S₂)),
      -2 ≤ (selfLoopLineGraph G S₂).adjEigenvalues i :=
    neg_two_le_adjEigenvalues_selfLoopLineGraph G S₂
  have hrad_low : 4 ≤ selfLoopSpectralRadius G S₂ + loopedSpectralRadius (selfLoopCompl G S₂) := by
    have h1 := hng_rad.1
    change 3 + 2 * (S₂.ncard : ℝ) / 4 ≤ _ at h1
    rw [hS₂] at h1
    linarith
  have hrad_up :
      selfLoopSpectralRadius G S₂ + loopedSpectralRadius (selfLoopCompl G S₂) ≤
        1 + Real.sqrt 21 := by
    have h2 := hng_rad.2
    change _ ≤
      2 * (S₂.ncard : ℝ) / 4 +
        Real.sqrt 2 * Real.sqrt (2 * (S₂.ncard : ℝ) * 3 * (4 - (S₂.ncard : ℝ)) / 4 ^ 2 + 3 ^ 2)
      at h2
    rw [hS₂] at h2
    have hsimp :
        2 * ((2 : ℕ) : ℝ) / 4 +
          Real.sqrt 2 *
            Real.sqrt (2 * ((2 : ℕ) : ℝ) * 3 * (4 - ((2 : ℕ) : ℝ)) / 4 ^ 2 + 3 ^ 2) =
          1 + Real.sqrt 21 := by
      rw [show 2 * ((2 : ℕ) : ℝ) * 3 * (4 - ((2 : ℕ) : ℝ)) / 4 ^ 2 + 3 ^ 2 = 21 / 2 by norm_num,
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) * (21 / 2) = 21 by norm_num]
      norm_num
    exact h2.trans_eq hsimp
  have hlow_eq : ngEnergyLowerBound 4 2 = 2 + 2 * Real.sqrt 5 := by
    have hrad20 : Real.sqrt (((4 : ℝ) - 2) ^ 2 + 8 * 2) = 2 * Real.sqrt 5 := by
      rw [show ((4 : ℝ) - 2) ^ 2 + 8 * 2 = 2 ^ 2 * 5 by norm_num,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hneg_term : (4 : ℝ) - 4 * 2 / 4 - 2 * Real.sqrt 5 < 0 := by
      have hgt1 : (1 : ℝ) < Real.sqrt 5 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    rw [ngEnergyLowerBound_eq_of_le_half (by decide : 2 ≤ 4)
        (by norm_num : ((2 : ℕ) : ℝ) ≤ (4 : ℝ) / 2)]
    push_cast
    rw [hrad20, abs_of_neg hneg_term]
    ring
  have hup_eq : ngEnergyUpperBound 4 2 = 8 * Real.sqrt 21 := by
    rw [ngEnergyUpperBound_def]
    push_cast
    rw [show (2 : ℝ) * 2 * (4 - 1) * (4 - 2) + (4 ^ 2 - 4) ^ 2 = 168 by norm_num,
      mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * 168 = 4 ^ 2 * 21 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    ring
  have hbounds := nordhaus_gaddum_selfLoopEnergy_bounds_of_card_edgeFinset_pos G S₂ hn hm
  rw [hcardV, hS₂, hlow_eq, hup_eq] at hbounds
  exact ⟨hG, hGc, hnot_reg, hdev, hS₂, hle_half, hline_lt, hline_eig,
    ⟨hrad_low, hrad_up⟩, ⟨heig_low, heig_up⟩,
    by rw [hcardV, hS₂, hlow_eq], by rw [hcardV, hS₂, hup_eq], hbounds.1, hbounds.2⟩

end Witnesses

end Papers.arxiv_2405_09093
