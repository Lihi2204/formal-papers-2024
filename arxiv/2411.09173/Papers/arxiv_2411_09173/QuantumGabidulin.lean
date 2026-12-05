module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delfosse, Gilles Zémor, "Correction
   of circuit faults in a stacked quantum memory using rank-metric codes", arXiv:2411.09173
   (v1), https://arxiv.org/abs/2411.09173v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TraceOrthogonalGabidulin
public import PaperLib.LinearAlgebra.QuantumInformation.CSSCode
public import Papers.arxiv_2411_09173.NetworkCoding
public import Papers.arxiv_2411_09173.StackedMemory

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Binary Gabidulin Matrix Codes and Quantum Gabidulin Stabilizer Codes

This module formalizes Sections 4 and 6 (through Theorem 2) of Nicolas Delfosse and Gilles Zémor,
*"Correction of circuit faults in a stacked quantum memory using rank-metric codes"*
(`arXiv:2411.09173v1`):

1. **Binary Gabidulin matrix codes and network fault correction**:
   Instantiates `Gabidulin.gabidulinCode` over $\mathbb{F}_{2^n} / \mathbb{F}_2$ as an
   $n \times n$ binary matrix code `binaryGabidulinMatrixCode` of minimum rank distance $n - k + 1$
   (`binaryGabidulinMatrixCode_rank_ge`), proves unique systematic encoding of $n \times k$
   input matrices by adding $n - k$ redundant columns and recovering $A X$ by discarding them
   (`existsUnique_binaryGabidulinMatrixCode_extending_cols`), combines it with
   `network_faults_rank_le` and
   `unique_rank_decoding_of_two_mul_lt` from `NetworkCoding.lean` to prove unique network-fault
   recovery whenever $2t < n - k + 1$ (`imageCode_binaryGabidulin_corrects_network_faults`),
   and exhibits a concrete $3 \times 3$ counterexample
   (`erratum_section4_even_distance_threshold_fails`) showing that the paper's unrounded
   threshold $t \le (n - k + 1)/2$ fails when $n - k + 1$ is even ($n = 3, k = 2, d = 2, t = 1$).
2. **Trace-orthogonal Gabidulin duality**:
   Specializes `Gabidulin.gabidulinCode_traceDual` to odd-degree binary field extensions
   $\mathbb{F}_{2^n} / \mathbb{F}_2$, proving
   $\mathrm{Gab}(\boldsymbol{\alpha}, r)^{\perp_{\mathrm{Tr}}} =
   \mathrm{Gab}(\boldsymbol{\alpha}^{2^r}, n - r)$ (`binaryGabidulinCode_dual`).
3. **Matrix representation and symplectic commutation**:
   Identifies $\beta \in \mathbb{F}_{2^n}^n$ with its $n \times n$ coordinate matrix in a
   trace-orthogonal normal basis $\boldsymbol{\alpha}$, defines the $n \times n$ stacked Pauli
   operators $X(\beta)$ (`qGabX`) and $Z(\gamma)$ (`qGabZ`), and proves
   `Commute (qGabX b β) (qGabZ b γ) ↔ Gabidulin.traceInner (ZMod 2) β γ = 0`
   (`commute_qGabX_qGabZ_iff`).
4. **Quantum Gabidulin codes $\mathrm{QGab}(\alpha, r, s)$ and Theorem 2**:
   Defines `qGabStabilizerGroup`, `qGabCodeSpace`, `qGabIsStabilizerUpToPhase` (with exact
   equivalence to stabilizer membership up to global phase `qGabIsStabilizerUpToPhase_iff`), and
   minimum rank distance `qGabMinRankDist`, proves stabilizer commutativity
   (`qGabStabilizerGroup_commute`), and shows that for odd $n$ and $2r < n$ ($r < n/2$) the code
   $\mathrm{QGab}(\alpha, r, r)$ has complex dimension $2^{n(n - 2r)}$ (`finrank_qGabCodeSpace`)
   and exact minimum rank distance $r + 1$ (`qGab_minRankDist_ge`, `qGabMinRankDist_eq`), plus a
   counterexample (`erratum_section6_z_generator_exponent_typo`) to the typographical exponent
   $\boldsymbol{\alpha}^r$ in `main.tex:447`. The stacked Clifford
   output stabilizer code $Q'$, distance invariance, end-to-end fault-correction protocol, and
   concrete witnesses ($n = 3$ and $n = 21$) are formalized in
   `Papers.arxiv_2411_09173.StackedFaultCorrection`.

## Main declarations

- `Papers.arxiv_2411_09173.binaryGabidulinCode`,
  `Papers.arxiv_2411_09173.binaryGabidulinMatrixCode`,
  `Papers.arxiv_2411_09173.finrank_binaryGabidulinCode`,
  `Papers.arxiv_2411_09173.minRankDist_binaryGabidulinCode`,
  `Papers.arxiv_2411_09173.binaryGabidulinMatrixCode_rank_ge`,
  `Papers.arxiv_2411_09173.existsUnique_binaryGabidulinMatrixCode_extending_cols`,
  `Papers.arxiv_2411_09173.imageCode_binaryGabidulin_corrects_network_faults`,
  `Papers.arxiv_2411_09173.erratum_section4_even_distance_threshold_fails`
- `Papers.arxiv_2411_09173.binaryGabidulinCode_dual`
- `Papers.arxiv_2411_09173.flattenMat`,
  `Papers.arxiv_2411_09173.unflattenMat`,
  `Papers.arxiv_2411_09173.qGabX`,
  `Papers.arxiv_2411_09173.qGabZ`,
  `Papers.arxiv_2411_09173.commute_qGabX_qGabZ_iff`
- `Papers.arxiv_2411_09173.qGabClassicalX`,
  `Papers.arxiv_2411_09173.qGabClassicalZ`,
  `Papers.arxiv_2411_09173.qGabClassicalX_le_euclideanDual_qGabClassicalZ`,
  `Papers.arxiv_2411_09173.qGabStabilizerGroup`,
  `Papers.arxiv_2411_09173.qGabStabilizerGroup_commute`,
  `Papers.arxiv_2411_09173.qGabCodeSpace`,
  `Papers.arxiv_2411_09173.qGabIsStabilizerUpToPhase`,
  `Papers.arxiv_2411_09173.qGabIsStabilizerUpToPhase_iff`,
  `Papers.arxiv_2411_09173.qGabMinRankDist`,
  `Papers.arxiv_2411_09173.finrank_qGabCodeSpace`,
  `Papers.arxiv_2411_09173.qGab_minRankDist_ge`,
  `Papers.arxiv_2411_09173.qGabMinRankDist_eq`,
  `Papers.arxiv_2411_09173.erratum_section6_z_generator_exponent_typo`

## Source correspondence

- `main.tex` (`arXiv:2411.09173v1`):
  - `\label{sec:gabidulin_codes}`, `\label{theorem:gabidulin_codes_parameters}`:
    `binaryGabidulinCode`, `binaryGabidulinMatrixCode`, `finrank_binaryGabidulinCode`,
    `minRankDist_binaryGabidulinCode`, `binaryGabidulinMatrixCode_rank_ge`,
    `imageCode_binaryGabidulin_corrects_network_faults`,
    `erratum_section4_even_distance_threshold_fails`
  - `\label{prop:gabidulin_code_dual}`: `binaryGabidulinCode_dual`
  - `\label{lemma:commutation_from_orthogonality}`: `qGabX`, `qGabZ`, `commute_qGabX_qGabZ_iff`
  - `\label{theorem:quantum_gabidulin_codes_parameters}`: `qGabStabilizerGroup`,
    `qGabStabilizerGroup_commute`, `qGabCodeSpace`, `qGabIsStabilizerUpToPhase`,
    `qGabIsStabilizerUpToPhase_iff`, `qGabMinRankDist`, `finrank_qGabCodeSpace`,
    `qGab_minRankDist_ge`, `qGabMinRankDist_eq`,
    `erratum_section6_z_generator_exponent_typo`

## Formalization Notes

- `README.md#formalization-notes` (`arXiv:2411.09173v1`):
  - Section 4, line 265 (`erratum_section4_even_distance_threshold_fails`): $t \le (n - k + 1)/2$
    fails for $n = 3, k = 2, d = 2, t = 1$; the sharp unique-decoding threshold is
    $2t < n - k + 1$.
  - Section 6, lines 447–449 (`erratum_section6_z_generator_exponent_typo`): the literal
    $\mathrm{Gab}(\boldsymbol{\alpha}^r, s)$ fails commutativity for $n = 3, r = 1, s = 1$;
    the intended code is $\mathrm{Gab}(\boldsymbol{\alpha}^{2^r}, s)$.
-/

@[expose] public section

open scoped Matrix MatrixGroups InnerProductSpace

namespace Papers.arxiv_2411_09173

section Section4BinaryGabidulin

/-- The $k$-dimensional Gabidulin code $\mathrm{Gab}(b, k) \le E^n$ associated with an
$\mathbb{F}_2$-basis $b = (b_0, \dots, b_{n-1})$ of a finite field extension $E / \mathbb{F}_2$. -/
noncomputable def binaryGabidulinCode {n : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (b : Module.Basis (Fin n) (ZMod 2) E) (k : ℕ) :
    Submodule E (Fin n → E) :=
  Gabidulin.gabidulinCode b k

/-- $\mathbb{F}_2$-linear map sending $v \in E^n$ to its $n \times n$ binary coordinate matrix
`Gabidulin.basisColMatrix b v`. -/
noncomputable def basisColMatrixLin {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (b : Module.Basis (Fin n) (ZMod 2) E) :
    (Fin n → E) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) where
  toFun := Gabidulin.basisColMatrix b
  map_add' := Gabidulin.basisColMatrix_add b
  map_smul' := Gabidulin.basisColMatrix_smul b

/-- The $n \times n$ binary matrix code obtained by expanding each codeword of
`binaryGabidulinCode b k` as a binary matrix in the $\mathbb{F}_2$-basis $b$. -/
noncomputable def binaryGabidulinMatrixCode {n : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (b : Module.Basis (Fin n) (ZMod 2) E) (k : ℕ) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  ((binaryGabidulinCode b k).restrictScalars (ZMod 2)).map (basisColMatrixLin b)

/-- Dimension of `binaryGabidulinCode b k` over $E$.
-/
theorem finrank_binaryGabidulinCode {n k : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (b : Module.Basis (Fin n) (ZMod 2) E) (hk : k ≤ n) :
    Module.finrank E (binaryGabidulinCode b k) = k :=
  Gabidulin.finrank_gabidulinCode b hk

/-- Minimum rank distance of `binaryGabidulinCode b k` equals $n - k + 1$ for $1 \le k \le n$. -/
theorem minRankDist_binaryGabidulinCode {n k : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (b : Module.Basis (Fin n) (ZMod 2) E) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    Gabidulin.minRankDist b (binaryGabidulinCode b k) = n - k + 1 :=
  Gabidulin.minRankDist_gabidulinCode b hk1 hk

/-- Every nonzero matrix codeword in `binaryGabidulinMatrixCode b k` has $\mathbb{F}_2$-rank at
least $n - k + 1$. -/
theorem binaryGabidulinMatrixCode_rank_ge {n k : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (b : Module.Basis (Fin n) (ZMod 2) E) (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : M ∈ binaryGabidulinMatrixCode b k)
    (hne : M ≠ 0) :
    n - k + 1 ≤ M.rank := by
  rw [binaryGabidulinMatrixCode, Submodule.mem_map] at hM
  rcases hM with ⟨v, hv, rfl⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ hne (by simp [h0, basisColMatrixLin])
  exact Gabidulin.le_basisRank_of_mem_gabidulinCode b hk hv hv_ne

/-- **Systematic Gabidulin encoding and column-discarding recovery (`main.tex:256–266`)**:
for every $k \le n$ and every $n \times k$ input matrix $X \in M_{n \times k}(\mathbb{F}_2)$,
there exists a unique codeword matrix $\bar{X} \in \mathrm{binaryGabidulinMatrixCode}\,b\,k$
whose first $k$ columns equal $X$ (adding $n - k$ redundant columns), and discarding those
redundant columns from $\bar{Y} = A \bar{X}$ recovers $Y = A X$. -/
theorem existsUnique_binaryGabidulinMatrixCode_extending_cols
    {n k : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (b : Module.Basis (Fin n) (ZMod 2) E) (hk : k ≤ n)
    (X : Matrix (Fin n) (Fin k) (ZMod 2)) :
    (∃! Xbar : Matrix (Fin n) (Fin n) (ZMod 2),
      Xbar ∈ binaryGabidulinMatrixCode b k ∧ Xbar.submatrix id (Fin.castLE hk) = X) ∧
    ∀ (A Xbar : Matrix (Fin n) (Fin n) (ZMod 2)),
      Xbar.submatrix id (Fin.castLE hk) = X →
      (A * Xbar).submatrix id (Fin.castLE hk) = A * X := by
  have hdiscard : ∀ (A Xbar : Matrix (Fin n) (Fin n) (ZMod 2)),
      Xbar.submatrix id (Fin.castLE hk) = X →
      (A * Xbar).submatrix id (Fin.castLE hk) = A * X := by
    intro A Xbar hXbar
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hXbar, Matrix.submatrix_apply, id_eq]
  refine ⟨?_, hdiscard⟩
  let _ : Module.Finite (ZMod 2) E := Module.Finite.of_basis b
  let projVec : ↥(binaryGabidulinCode b k) →ₗ[E] (Fin k → E) :=
    { toFun := fun v j ↦ v.1 (Fin.castLE hk j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective projVec := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hker
    rw [LinearMap.mem_ker] at hker
    by_contra hne
    have hv_ne : v ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
    have hge : n - k + 1 ≤ Gabidulin.basisRank b v :=
      Gabidulin.le_basisRank_of_mem_gabidulinCode b hk hv hv_ne
    let tailLin : (Fin (n - k) → ZMod 2) →ₗ[ZMod 2] E :=
      { toFun := fun c ↦ ∑ r : Fin (n - k), c r • v ⟨k + r.1, by omega⟩
        map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c ↦ by simp [Finset.smul_sum, smul_smul] }
    have hspan_le : Submodule.span (ZMod 2) (Set.range v) ≤ LinearMap.range tailLin := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.1 < k
      · have hj0 : v j = 0 := congrFun hker ⟨j.1, hj⟩
        rw [hj0]
        exact Submodule.zero_mem _
      · have hj2 := j.2
        have hidx : (⟨k + (j.1 - k), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        refine ⟨Pi.single ⟨j.1 - k, by omega⟩ 1, ?_⟩
        simp only [tailLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
        rw [Finset.sum_eq_single ⟨j.1 - k, by omega⟩]
        · simp [hidx]
        · intro r _ hr
          simp [hr]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
    have hle : Gabidulin.basisRank b v ≤ n - k := by
      rw [Gabidulin.basisRank_eq_finrank_span]
      exact (Submodule.finrank_mono hspan_le).trans
        ((LinearMap.finrank_range_le tailLin).trans_eq (Module.finrank_fin_fun (ZMod 2)))
    omega
  have hfin_range :
      Module.finrank E (LinearMap.range projVec) = Module.finrank E (Fin k → E) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker projVec
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
      finrank_binaryGabidulinCode b hk] at hrn
    rw [hrn, Module.finrank_fin_fun]
  have hsurj : Function.Surjective projVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin_range)
  let xVec : Fin k → E := fun j ↦ b.equivFun.symm (fun i ↦ X i j)
  obtain ⟨⟨v, hv⟩, hv_eq⟩ := hsurj xVec
  refine ⟨Gabidulin.basisColMatrix b v, ⟨Submodule.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩, ?_⟩
  · ext i j
    have hj : v (Fin.castLE hk j) = xVec j := congrFun hv_eq j
    simp only [Matrix.submatrix_apply, id_eq, Gabidulin.basisColMatrix_apply, hj, xVec]
    exact congrFun (b.equivFun.apply_symm_apply fun i ↦ X i j) i
  · rintro M ⟨hM, hM_sub⟩
    rw [binaryGabidulinMatrixCode, Submodule.mem_map] at hM
    rcases hM with ⟨w, hw, rfl⟩
    have hw_proj : projVec ⟨w, hw⟩ = xVec := by
      ext j
      apply b.equivFun.injective
      rw [b.equivFun.apply_symm_apply]
      ext i
      have hij := congrFun (congrFun hM_sub i) j
      simpa [projVec, Matrix.submatrix_apply, basisColMatrixLin,
        Gabidulin.basisColMatrix_apply] using hij
    have hw_eq : (⟨w, hw⟩ : ↥(binaryGabidulinCode b k)) = ⟨v, hv⟩ :=
      hinj (hw_proj.trans hv_eq.symm)
    exact congrArg (Gabidulin.basisColMatrix b ∘ Subtype.val) hw_eq

/-- **End-to-end Section 4 network fault correction**: when an $n \times n$ codeword matrix
`Xbar ∈ binaryGabidulinMatrixCode b k` is sent through an acyclic linear network with invertible
transfer matrix `A` (`IsUnit A.det`) and at most `t` faulty edges occur with `2 * t < n - k + 1`,
the noiseless output `Ybar = A * Xbar` is the unique closest codeword in
`imageCode A (binaryGabidulinMatrixCode b k)` to the faulty output `Zbar` in rank distance. -/
theorem imageCode_binaryGabidulin_corrects_network_faults
    {V : Type*} [Fintype V] {n k t : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (b : Module.Basis (Fin n) (ZMod 2) E) (hk : k ≤ n) (ht : 2 * t < n - k + 1)
    (N : LinearNetworkCode V n) (σ : V ≃ Fin (Fintype.card V))
    (hA : IsUnit (N.transferMatrix σ).det)
    {Xbar : Matrix (Fin n) (Fin n) (ZMod 2)} (hXbar : Xbar ∈ binaryGabidulinMatrixCode b k)
    (Ef : Finset (Edge N.G)) (δ : Edge N.G → Fin n → ZMod 2) (hEf : Ef.card ≤ t) :
    let Ybar := N.transferMatrix σ * Xbar
    let Zbar := N.faultyOutputMatrix σ Xbar Ef δ
    ∀ Y' ∈ imageCode (N.transferMatrix σ)
      (binaryGabidulinMatrixCode b k : Set (Matrix (Fin n) (Fin n) (ZMod 2))),
      Y' ≠ Ybar → (Zbar - Ybar).rank < (Zbar - Y').rank := by
  intro Ybar Zbar
  have hdist : ∀ M₁ ∈ (binaryGabidulinMatrixCode b k : Set (Matrix (Fin n) (Fin n) (ZMod 2))),
      ∀ M₂ ∈ (binaryGabidulinMatrixCode b k : Set (Matrix (Fin n) (Fin n) (ZMod 2))),
      M₁ ≠ M₂ → n - k + 1 ≤ (M₂ - M₁).rank := by
    intro M₁ hM₁ M₂ hM₂ hne
    exact binaryGabidulinMatrixCode_rank_ge b hk
      ((binaryGabidulinMatrixCode b k).sub_mem hM₂ hM₁) (sub_ne_zero.mpr hne.symm)
  have herr : (Zbar - Ybar).rank ≤ t := by
    have hneg : Zbar - Ybar = Ybar - Zbar := by
      ext i j
      simp only [Matrix.sub_apply]
      exact (CharTwo.sub_eq_add (Zbar i j) (Ybar i j)).trans
        ((add_comm _ _).trans (CharTwo.sub_eq_add (Ybar i j) (Zbar i j)).symm)
    rw [hneg]
    exact network_faults_rank_le N σ Xbar Ef δ hEf
  exact unique_rank_decoding_of_two_mul_lt (imageCode_minRankDist hA hdist)
    ⟨Xbar, hXbar, rfl⟩ herr ht

/-- **Section 4 decoding-threshold erratum witness (`arXiv:2411.09173v1`, line 265)**:
For $n = 3$, $k = 2$, minimum rank distance $d = n - k + 1 = 2$, $A = I_3$, and $t = 1$,
the paper's unrounded inequality $t \le (n - k + 1)/2$ holds ($1 \le 2 / 2$), yet there exist
two distinct codewords `Y₁ ≠ Y₂` in `imageCode 1 (binaryGabidulinMatrixCode b 2)` and a faulty
output matrix `Z` at rank distance at most $1$ from both `Y₁` and `Y₂`. -/
theorem erratum_section4_even_distance_threshold_fails :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (b : Module.Basis (Fin 3) (ZMod 2) E)
      (Y₁ Y₂ Z : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      1 ≤ (3 - 2 + 1) / 2 ∧
      Y₁ ∈ imageCode (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))
        (binaryGabidulinMatrixCode b 2 : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) ∧
      Y₂ ∈ imageCode (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))
        (binaryGabidulinMatrixCode b 2 : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) ∧
      Y₁ ≠ Y₂ ∧
      (Y₁ - Z).rank ≤ 1 ∧ (Y₂ - Z).rank ≤ 1 := by
  obtain ⟨E, instF, instFin, instAlg, hfin, α, hα⟩ :=
    Gabidulin.exists_isTraceOrthogonalNormalBasis_zmod_two_fin_three
  let b : Module.Basis (Fin 3) (ZMod 2) E := hα.basis.reindex (finCongr hfin)
  let g : Polynomial E := Polynomial.C (b 2) + Polynomial.X
  let v : Fin 3 → E := Gabidulin.qPolyEval b g
  have hdeg : g.degree < 2 := by
    calc g.degree ≤ max (Polynomial.C (b 2)).degree Polynomial.X.degree :=
          Polynomial.degree_add_le _ _
      _ ≤ 1 := max_le (Polynomial.degree_C_le.trans zero_le_one) Polynomial.degree_X_le
      _ < 2 := by decide
  have hv_mem : v ∈ binaryGabidulinCode b 2 :=
    (Gabidulin.mem_gabidulinCode_iff b).mpr ⟨g, hdeg, rfl⟩
  have hq : Polynomial.qLinearizedMap E (Fintype.card (ZMod 2)) g =
      Polynomial.C (b 2) * Polynomial.X + Polynomial.X ^ 2 := by
    simp [g, map_add, Polynomial.qLinearizedMap_C, Polynomial.qLinearizedMap_X, ZMod.card]
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hv2 : v 2 = 0 := by
    simp only [v, Gabidulin.qPolyEval_apply, hq, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, sq]
    exact CharTwo.add_self_eq_zero (b 2 * b 2)
  have hv0 : v 0 ≠ 0 := by
    simp only [v, Gabidulin.qPolyEval_apply, hq, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, sq]
    intro hzero
    have hfac : b 0 * (b 2 + b 0) = 0 := by linear_combination hzero
    rcases mul_eq_zero.mp hfac with hb0 | hsum
    · exact b.ne_zero 0 hb0
    · have heq : b 2 = b 0 := CharTwo.add_eq_zero.mp hsum
      exact absurd (b.injective heq) (by decide)
  let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := Gabidulin.basisColMatrix b v
  have hM_mem : M ∈ binaryGabidulinMatrixCode b 2 :=
    Submodule.mem_map.mpr ⟨v, hv_mem, rfl⟩
  have hM2 : ∀ i : Fin 3, M i 2 = 0 := by
    intro i
    simp [M, Gabidulin.basisColMatrix_apply, hv2]
  let R₁ : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Matrix.vecMulVec (fun i ↦ M i 0) (![1, 0, 0])
  let R₂ : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Matrix.vecMulVec (fun i ↦ M i 1) (![0, 1, 0])
  have hM_split : M = R₁ + R₂ := by
    ext i j
    fin_cases j
    · simp [R₁, R₂]
    · simp [R₁, R₂]
    · simp [R₁, R₂, hM2 i]
  have hM_ne : M ≠ 0 := by
    intro h0
    apply hv0
    have hv_eq := (Gabidulin.basisColMatrix_injective b)
      (h0.trans (Gabidulin.basisColMatrix_zero b).symm)
    exact congrFun hv_eq 0
  refine ⟨E, instF, instFin, instAlg, b, 0, M, R₁, by decide,
    ⟨0, (binaryGabidulinMatrixCode b 2).zero_mem, Matrix.mul_zero 1⟩,
    ⟨M, hM_mem, Matrix.one_mul M⟩, hM_ne.symm, ?_, ?_⟩
  · have hsub : (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) - R₁ = R₁ := by
      ext i j; simp [CharTwo.neg_eq]
    rw [hsub]
    exact Matrix.rank_vecMulVec_le _ _
  · have hsub : M - R₁ = R₂ := by rw [hM_split]; abel
    rw [hsub]
    exact Matrix.rank_vecMulVec_le _ _

end Section4BinaryGabidulin

section Section6DualAndCommutation

/-- **Proposition 1**:
Over a finite field extension $E / \mathbb{F}_2$ of odd degree $n = [E : \mathbb{F}_2]$ equipped
with a trace-orthogonal normal basis $\boldsymbol{\alpha} = (\alpha, \alpha^2, \dots,
\alpha^{2^{n-1}})$, the trace-dual of $\mathrm{Gab}(\boldsymbol{\alpha}, r)$ is
$\mathrm{Gab}(\boldsymbol{\alpha}^{2^r}, n - r)$ for every $r \le n$. -/
theorem binaryGabidulinCode_dual {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hodd : Odd (Module.finrank (ZMod 2) E)) {r : ℕ} (hr : r ≤ Module.finrank (ZMod 2) E) :
    Gabidulin.traceDual (ZMod 2) (Gabidulin.gabidulinCode hα.basis r) =
      Gabidulin.gabidulinCode (hα.frobeniusPow_isTraceOrthogonalNormalBasis r).basis
        (Module.finrank (ZMod 2) E - r) := by
  have hn : ((Module.finrank (ZMod 2) E : ℕ) : ZMod 2) ≠ 0 := by
    obtain ⟨m, hm⟩ := hodd
    rw [hm]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  exact Gabidulin.gabidulinCode_traceDual hα hn hr

/-- Flatten an $n \times n$ binary matrix into a length-$n^2$ binary vector via
`finProdFinEquiv`. -/
def flattenMat {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Fin (n * n) → ZMod 2 :=
  fun idx ↦ M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unflatten a length-$n^2$ binary vector into an $n \times n$ binary matrix via
`finProdFinEquiv`. -/
def unflattenMat {n : ℕ} (v : Fin (n * n) → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

@[simp]
lemma flattenMat_unflattenMat {n : ℕ} (v : Fin (n * n) → ZMod 2) :
    flattenMat (unflattenMat v) = v := by
  funext idx
  change v (finProdFinEquiv (finProdFinEquiv.symm idx)) = v idx
  rw [finProdFinEquiv.apply_symm_apply]

@[simp]
lemma unflattenMat_flattenMat {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    unflattenMat (flattenMat M) = M := by
  ext i j
  simp [flattenMat, unflattenMat]

/-- $\mathbb{F}_2$-linear equivalence identifying $M_{n \times n}(\mathbb{F}_2)$ with
$\mathbb{F}_2^{n^2}$. -/
def flattenMatLinearEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) ≃ₗ[ZMod 2] (Fin (n * n) → ZMod 2) where
  toFun := flattenMat
  invFun := unflattenMat
  left_inv := unflattenMat_flattenMat
  right_inv := flattenMat_unflattenMat
  map_add' _ _ := by funext idx; rfl
  map_smul' _ _ := by funext idx; rfl

private lemma flattenMat_dotProduct {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    flattenMat M₁ ⬝ᵥ flattenMat M₂ = ∑ j : Fin n, ∑ i : Fin n, M₁ i j * M₂ i j := by
  rw [dotProduct, ← Equiv.sum_comp (finProdFinEquiv (m := n) (n := n))
      (fun idx : Fin (n * n) ↦ flattenMat M₁ idx * flattenMat M₂ idx),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [flattenMat]

private lemma flattenMat_dotProduct_basisColMatrix {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (β γ : Fin n → E) :
    let b := hα.basis.reindex (finCongr hfin)
    flattenMat (Gabidulin.basisColMatrix b β) ⬝ᵥ flattenMat (Gabidulin.basisColMatrix b γ) =
      Gabidulin.traceInner (ZMod 2) β γ := by
  intro b
  rw [flattenMat_dotProduct, Gabidulin.traceInner_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hβ : β j = ∑ i : Fin n, (Gabidulin.basisColMatrix b β i j) • b i := by
    rw [← b.sum_repr (β j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Gabidulin.basisColMatrix_apply]
  have hγ : γ j = ∑ i' : Fin n, (Gabidulin.basisColMatrix b γ i' j) • b i' := by
    rw [← b.sum_repr (γ j)]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Gabidulin.basisColMatrix_apply]
  conv_rhs => rw [hβ, hγ]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have horth : ∀ i' : Fin n,
      Algebra.trace (ZMod 2) E (b i * b i') = if i = i' then 1 else 0 := by
    intro i'
    have hbi : b i = FiniteField.frobeniusOrbitTuple (ZMod 2) E
        (Module.finrank (ZMod 2) E) α ((finCongr hfin).symm i) := by
      simp [b, Module.Basis.reindex_apply, Gabidulin.IsTraceOrthogonalNormalBasis.basis_apply,
        FiniteField.frobeniusOrbitTuple_apply]
    have hbi' : b i' = FiniteField.frobeniusOrbitTuple (ZMod 2) E
        (Module.finrank (ZMod 2) E) α ((finCongr hfin).symm i') := by
      simp [b, Module.Basis.reindex_apply, Gabidulin.IsTraceOrthogonalNormalBasis.basis_apply,
        FiniteField.frobeniusOrbitTuple_apply]
    rw [hbi, hbi', hα ((finCongr hfin).symm i) ((finCongr hfin).symm i')]
    simp
  have hsum_i' : ∑ i' : Fin n, Gabidulin.basisColMatrix b β i j *
        (Gabidulin.basisColMatrix b γ i' j * Algebra.trace (ZMod 2) E (b i * b i')) =
      Gabidulin.basisColMatrix b β i j * Gabidulin.basisColMatrix b γ i j := by
    calc ∑ i' : Fin n, Gabidulin.basisColMatrix b β i j *
          (Gabidulin.basisColMatrix b γ i' j * Algebra.trace (ZMod 2) E (b i * b i')) =
        ∑ i' : Fin n, if i = i' then
          Gabidulin.basisColMatrix b β i j * Gabidulin.basisColMatrix b γ i' j else 0 := by
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [horth i']
          split_ifs <;> ring
      _ = Gabidulin.basisColMatrix b β i j * Gabidulin.basisColMatrix b γ i j := by simp
  exact hsum_i'.symm

/-- The $n^2$-qubit $X$-type Pauli unitary $X(\beta)$ acting on an $n \times n$ stacked memory
with support given by the $n \times n$ matrix representation of $\beta \in E^n$ in basis $b$. -/
noncomputable def qGabX {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (b : Module.Basis (Fin n) (ZMod 2) E) (β : Fin n → E) :
    Matrix.unitaryGroup (Fin (n * n) → Bool) ℂ :=
  QuantumInformation.pauliX (flattenMat (Gabidulin.basisColMatrix b β))

/-- The $n^2$-qubit $Z$-type Pauli unitary $Z(\gamma)$ acting on an $n \times n$ stacked memory
with support given by the $n \times n$ matrix representation of $\gamma \in E^n$ in basis $b$. -/
noncomputable def qGabZ {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (b : Module.Basis (Fin n) (ZMod 2) E) (γ : Fin n → E) :
    Matrix.unitaryGroup (Fin (n * n) → Bool) ℂ :=
  QuantumInformation.pauliZ (flattenMat (Gabidulin.basisColMatrix b γ))

/-- **Lemma 3**:
When $b$ is the trace-orthogonal normal basis associated with $\alpha \in E$, the $n^2$-qubit
Pauli operators $X(\beta)$ and $Z(\gamma)$ commute if and only if
$\langle \beta, \gamma \rangle_{\mathrm{Tr}} = 0$. -/
theorem commute_qGabX_qGabZ_iff {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (β γ : Fin n → E) :
    let b := hα.basis.reindex (finCongr hfin)
    Commute (qGabX b β) (qGabZ b γ) ↔ Gabidulin.traceInner (ZMod 2) β γ = 0 := by
  intro b
  rw [qGabX, qGabZ, QuantumInformation.commute_pauliX_pauliZ_iff,
    flattenMat_dotProduct_basisColMatrix hα hfin β γ]

end Section6DualAndCommutation

section Section6QuantumGabidulinCode

/-- Classical $X$-stabilizer binary code $C_X \le \mathbb{F}_2^{n^2}$ obtained by representing
$\mathrm{Gab}(\boldsymbol{\alpha}, r)$ as $n \times n$ binary matrices in the basis
$\boldsymbol{\alpha}$. -/
noncomputable def qGabClassicalX {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r : ℕ) :
    Submodule (ZMod 2) (Fin (n * n) → ZMod 2) :=
  let b := hα.basis.reindex (finCongr hfin)
  ((Gabidulin.gabidulinCode b r).restrictScalars (ZMod 2)).map
    ((flattenMatLinearEquiv n).toLinearMap.comp (basisColMatrixLin b))

/-- Classical $Z$-stabilizer binary code $C_Z \le \mathbb{F}_2^{n^2}$ obtained by representing
$\mathrm{Gab}(\boldsymbol{\alpha}^{2^r}, s)$ as $n \times n$ binary matrices in the basis
$\boldsymbol{\alpha}$. -/
noncomputable def qGabClassicalZ {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ) :
    Submodule (ZMod 2) (Fin (n * n) → ZMod 2) :=
  let b := hα.basis.reindex (finCongr hfin)
  let b_r := ((hα.frobeniusPow_isTraceOrthogonalNormalBasis r).basis).reindex (finCongr hfin)
  ((Gabidulin.gabidulinCode b_r s).restrictScalars (ZMod 2)).map
    ((flattenMatLinearEquiv n).toLinearMap.comp (basisColMatrixLin b))

private lemma finrank_qGabClassicalX {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) {r : ℕ} (hr : r ≤ n) :
    Module.finrank (ZMod 2) (qGabClassicalX hα hfin r) = n * r := by
  let _ : Fintype E := Fintype.ofFinite E
  let b := hα.basis.reindex (finCongr hfin)
  let f := (flattenMatLinearEquiv n).toLinearMap.comp (basisColMatrixLin b)
  have hinj : Function.Injective f :=
    (flattenMatLinearEquiv n).injective.comp (Gabidulin.basisColMatrix_injective b)
  change Module.finrank (ZMod 2) (((Gabidulin.gabidulinCode b r).restrictScalars (ZMod 2)).map f) =
    n * r
  rw [← (Submodule.equivMapOfInjective f hinj _).finrank_eq]
  have hmul : Module.finrank (ZMod 2) E * Module.finrank E (Gabidulin.gabidulinCode b r) =
      Module.finrank (ZMod 2) ((Gabidulin.gabidulinCode b r).restrictScalars (ZMod 2)) :=
    Module.finrank_mul_finrank (ZMod 2) E (Gabidulin.gabidulinCode b r)
  rw [← hmul, hfin, Gabidulin.finrank_gabidulinCode b hr]

private lemma finrank_qGabClassicalZ {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r : ℕ) {s : ℕ} (hs : s ≤ n) :
    Module.finrank (ZMod 2) (qGabClassicalZ hα hfin r s) = n * s := by
  let _ : Fintype E := Fintype.ofFinite E
  let b := hα.basis.reindex (finCongr hfin)
  let b_r := ((hα.frobeniusPow_isTraceOrthogonalNormalBasis r).basis).reindex (finCongr hfin)
  let f := (flattenMatLinearEquiv n).toLinearMap.comp (basisColMatrixLin b)
  have hinj : Function.Injective f :=
    (flattenMatLinearEquiv n).injective.comp (Gabidulin.basisColMatrix_injective b)
  change Module.finrank (ZMod 2)
    (((Gabidulin.gabidulinCode b_r s).restrictScalars (ZMod 2)).map f) = n * s
  rw [← (Submodule.equivMapOfInjective f hinj _).finrank_eq]
  have hmul : Module.finrank (ZMod 2) E * Module.finrank E (Gabidulin.gabidulinCode b_r s) =
      Module.finrank (ZMod 2) ((Gabidulin.gabidulinCode b_r s).restrictScalars (ZMod 2)) :=
    Module.finrank_mul_finrank (ZMod 2) E (Gabidulin.gabidulinCode b_r s)
  rw [← hmul, hfin, Gabidulin.finrank_gabidulinCode b_r hs]

/-- CSS orthogonality $C_X \le C_Z^{\perp_E}$ for $\mathrm{QGab}(\alpha, r, s)$ whenever $n$ is
odd and $r + s \le n$. -/
theorem qGabClassicalX_le_euclideanDual_qGabClassicalZ {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (hodd : Odd n) {r s : ℕ} (hrs : r + s ≤ n) :
    qGabClassicalX hα hfin r ≤ (qGabClassicalZ hα hfin r s).euclideanDual := by
  intro x hx
  rw [qGabClassicalX, Submodule.mem_map] at hx
  rcases hx with ⟨β, hβ, rfl⟩
  rw [Submodule.mem_euclideanDual]
  intro z hz
  rw [qGabClassicalZ, Submodule.mem_map] at hz
  rcases hz with ⟨γ, hγ, rfl⟩
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, flattenMatLinearEquiv, basisColMatrixLin,
    LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk]
  rw [flattenMat_dotProduct_basisColMatrix hα hfin γ β]
  let b_r := (hα.frobeniusPow_isTraceOrthogonalNormalBasis r).basis
  let b_r_n := b_r.reindex (finCongr hfin)
  have hγ_mono : γ ∈ Gabidulin.gabidulinCode b_r_n (n - r) :=
    Gabidulin.gabidulinCode_mono b_r_n (by omega) hγ
  obtain ⟨g, hg_deg, hg_eq⟩ := (Gabidulin.mem_gabidulinCode_iff b_r_n).mp hγ_mono
  let γ_m : Fin (Module.finrank (ZMod 2) E) → E := Gabidulin.qPolyEval b_r g
  have hγ_m_mem : γ_m ∈ Gabidulin.gabidulinCode b_r (Module.finrank (ZMod 2) E - r) :=
    (Gabidulin.mem_gabidulinCode_iff b_r).mpr ⟨g, hfin.symm ▸ hg_deg, rfl⟩
  have hdual : Gabidulin.gabidulinCode b_r (Module.finrank (ZMod 2) E - r) =
      Gabidulin.traceDual (ZMod 2) (Gabidulin.gabidulinCode hα.basis r) :=
    (binaryGabidulinCode_dual hα (hfin.symm ▸ hodd) (hfin.symm ▸ (by omega : r ≤ n))).symm
  rw [hdual, Gabidulin.mem_traceDual_iff] at hγ_m_mem
  obtain ⟨f, hf_deg, hf_eq⟩ := (Gabidulin.mem_gabidulinCode_iff _).mp hβ
  let β_m : Fin (Module.finrank (ZMod 2) E) → E := Gabidulin.qPolyEval hα.basis f
  have hβ_m_mem : β_m ∈ Gabidulin.gabidulinCode hα.basis r :=
    (Gabidulin.mem_gabidulinCode_iff hα.basis).mpr ⟨f, hf_deg, rfl⟩
  have h0 : Gabidulin.traceInner (ZMod 2) β_m γ_m = 0 := hγ_m_mem β_m hβ_m_mem
  rw [Gabidulin.traceInner_def] at h0 ⊢
  have hβ_idx : ∀ j : Fin n, β j = β_m ((finCongr hfin).symm j) := fun j ↦ by
    have hj := congrFun hf_eq j
    simpa [β_m, Gabidulin.qPolyEval_apply] using hj.symm
  have hγ_idx : ∀ j : Fin n, γ j = γ_m ((finCongr hfin).symm j) := fun j ↦ by
    have hj := congrFun hg_eq j
    simpa [γ_m, b_r_n, Gabidulin.qPolyEval_apply] using hj.symm
  calc ∑ j : Fin n, Algebra.trace (ZMod 2) E (γ j * β j) =
      ∑ j : Fin n, Algebra.trace (ZMod 2) E
        (β_m ((finCongr hfin).symm j) * γ_m ((finCongr hfin).symm j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hβ_idx j, hγ_idx j, mul_comm]
    _ = ∑ i : Fin (Module.finrank (ZMod 2) E),
        Algebra.trace (ZMod 2) E (β_m i * γ_m i) :=
      Equiv.sum_comp (finCongr hfin).symm
        (fun i : Fin (Module.finrank (ZMod 2) E) ↦ Algebra.trace (ZMod 2) E (β_m i * γ_m i))
    _ = 0 := h0

/-- The stabilizer subgroup of $\mathrm{QGab}(\alpha, r, s)$ inside
`QuantumInformation.pauliQubitGroup (n * n)`. -/
noncomputable def qGabStabilizerGroup {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ) :
    Subgroup (Matrix.unitaryGroup (Fin (n * n) → Bool) ℂ) :=
  QuantumInformation.cssStabilizerGroup (qGabClassicalX hα hfin r) (qGabClassicalZ hα hfin r s)

/-- All stabilizers in `qGabStabilizerGroup hα hfin r s` commute pairwise whenever $n$ is odd and
$r + s \le n$ (`main.tex:448–449`). -/
theorem qGabStabilizerGroup_commute {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (hodd : Odd n) {r s : ℕ} (hrs : r + s ≤ n)
    {g₁ g₂ : Matrix.unitaryGroup (Fin (n * n) → Bool) ℂ}
    (hg₁ : g₁ ∈ qGabStabilizerGroup hα hfin r s)
    (hg₂ : g₂ ∈ qGabStabilizerGroup hα hfin r s) :
    Commute g₁ g₂ :=
  QuantumInformation.cssStabilizerGroup_commute
    (qGabClassicalX_le_euclideanDual_qGabClassicalZ hα hfin hodd hrs) hg₁ hg₂

/-- The quantum Gabidulin code subspace $\mathrm{QGab}(\alpha, r, s) \le
\mathrm{QubitSpace}(n^2)$. -/
noncomputable def qGabCodeSpace {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ) :
    Submodule ℂ (QuantumInformation.QubitSpace (n * n)) :=
  QuantumInformation.cssCodeSpace (qGabClassicalX hα hfin r) (qGabClassicalZ hα hfin r s)

/-- Unfolding equation for `qGabCodeSpace`. -/
theorem qGabCodeSpace_def {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ) :
    qGabCodeSpace hα hfin r s =
      QuantumInformation.cssCodeSpace (qGabClassicalX hα hfin r) (qGabClassicalZ hα hfin r s) :=
  rfl

/-- Predicate asserting that an $n \times n$ stacked Pauli error $P$ belongs to the stabilizer
group of $\mathrm{QGab}(\alpha, r, s)$ up to global phase, i.e., its $X$- and $Z$-component
matrices belong to the $X$- and $Z$-stabilizer codes. -/
def qGabIsStabilizerUpToPhase {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ) (P : StackedPauliError n n) : Prop :=
  flattenMat P.x ∈ qGabClassicalX hα hfin r ∧ flattenMat P.z ∈ qGabClassicalZ hα hfin r s

/-- Characterization of `qGabIsStabilizerUpToPhase`: under $n$ odd and $r + s \le n$, an
$n \times n$ stacked Pauli error $P$ satisfies `qGabIsStabilizerUpToPhase hα hfin r s P` if and
only if $i^k P \in \mathrm{qGabStabilizerGroup}(h\alpha, h\mathrm{fin}, r, s)$ for some global
Pauli phase $i^k$ (`main.tex:451–452`). -/
theorem qGabIsStabilizerUpToPhase_iff {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (hodd : Odd n) {r s : ℕ} (hrs : r + s ≤ n)
    (P : StackedPauliError n n) :
    qGabIsStabilizerUpToPhase hα hfin r s P ↔
      ∃ k : ZMod 4,
        QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) *
          P.toPauliNUnitary ∈ qGabStabilizerGroup hα hfin r s := by
  let CX := qGabClassicalX hα hfin r
  let CZ := qGabClassicalZ hα hfin r s
  have hOrth : CX ≤ CZ.euclideanDual :=
    qGabClassicalX_le_euclideanDual_qGabClassicalZ hα hfin hodd hrs
  constructor
  · rintro ⟨hx, hz⟩
    have hmul_mem : QuantumInformation.pauliX (flattenMat P.x) *
        QuantumInformation.pauliZ (flattenMat P.z) ∈ qGabStabilizerGroup hα hfin r s :=
      (qGabStabilizerGroup hα hfin r s).mul_mem
        (QuantumInformation.pauliX_mem_cssStabilizerGroup CX CZ hx)
        (QuantumInformation.pauliZ_mem_cssStabilizerGroup CX CZ hz)
    let k : ZMod 4 := ∑ idx : Fin (n * n),
      QuantumInformation.pauliMulPhase (decide (flattenMat P.x idx = 1)) false
        false (decide (flattenMat P.z idx = 1))
    refine ⟨k, ?_⟩
    have heq : QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) *
          P.toPauliNUnitary =
        QuantumInformation.pauliX (flattenMat P.x) *
          QuantumInformation.pauliZ (flattenMat P.z) := by
      rw [StackedPauliError.toPauliNUnitary_def, QuantumInformation.pauliX_def,
        QuantumInformation.pauliZ_def, QuantumInformation.pauliNUnitary_mul,
        QuantumInformation.pauliNUnitary_mul]
      simp only [QuantumInformation.pauliMulPhase_false_false_left, Finset.sum_const_zero,
        add_zero, zero_add, Bool.false_xor, Bool.xor_false]
      rfl
    rwa [heq]
  · rintro ⟨k, hmem⟩
    have hform : ∀ g ∈ qGabStabilizerGroup hα hfin r s,
        ∃ (x : Fin (n * n) → ZMod 2) (z : Fin (n * n) → ZMod 2),
          x ∈ CX ∧ z ∈ CZ ∧ g = QuantumInformation.pauliX x * QuantumInformation.pauliZ z := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem a ha =>
        rcases ha with ⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩
        · exact ⟨x, 0, hx, CZ.zero_mem, by simp⟩
        · exact ⟨0, z, CX.zero_mem, hz, by simp⟩
      | one =>
        exact ⟨0, 0, CX.zero_mem, CZ.zero_mem, by simp⟩
      | mul a b _ _ iha ihb =>
        rcases iha with ⟨x₁, z₁, hx₁, hz₁, rfl⟩
        rcases ihb with ⟨x₂, z₂, hx₂, hz₂, rfl⟩
        have hcomm : QuantumInformation.pauliZ z₁ * QuantumInformation.pauliX x₂ =
            QuantumInformation.pauliX x₂ * QuantumInformation.pauliZ z₁ :=
          ((QuantumInformation.commute_pauliX_pauliZ_iff x₂ z₁).mpr
            ((Submodule.mem_euclideanDual'.mp (hOrth hx₂)) z₁ hz₁)).symm.eq
        refine ⟨x₁ + x₂, z₁ + z₂, CX.add_mem hx₁ hx₂, CZ.add_mem hz₁ hz₂, ?_⟩
        calc QuantumInformation.pauliX x₁ * QuantumInformation.pauliZ z₁ *
              (QuantumInformation.pauliX x₂ * QuantumInformation.pauliZ z₂) =
            QuantumInformation.pauliX x₁ *
              (QuantumInformation.pauliZ z₁ * QuantumInformation.pauliX x₂) *
              QuantumInformation.pauliZ z₂ := by group
          _ = QuantumInformation.pauliX x₁ *
              (QuantumInformation.pauliX x₂ * QuantumInformation.pauliZ z₁) *
              QuantumInformation.pauliZ z₂ := by rw [hcomm]
          _ = (QuantumInformation.pauliX x₁ * QuantumInformation.pauliX x₂) *
              (QuantumInformation.pauliZ z₁ * QuantumInformation.pauliZ z₂) := by group
          _ = QuantumInformation.pauliX (x₁ + x₂) * QuantumInformation.pauliZ (z₁ + z₂) := by
              rw [QuantumInformation.pauliX_add, QuantumInformation.pauliZ_add]
      | inv a _ iha =>
        rcases iha with ⟨x, z, hx, hz, rfl⟩
        have hcomm : QuantumInformation.pauliZ z * QuantumInformation.pauliX x =
            QuantumInformation.pauliX x * QuantumInformation.pauliZ z :=
          ((QuantumInformation.commute_pauliX_pauliZ_iff x z).mpr
            ((Submodule.mem_euclideanDual'.mp (hOrth hx)) z hz)).symm.eq
        exact ⟨x, z, hx, hz, by rw [mul_inv_rev, QuantumInformation.pauliX_inv,
          QuantumInformation.pauliZ_inv, hcomm]⟩
    obtain ⟨x, z, hx, hz, heq⟩ := hform _ hmem
    rw [StackedPauliError.toPauliNUnitary_def, QuantumInformation.pauliX_def,
      QuantumInformation.pauliZ_def, QuantumInformation.pauliNUnitary_mul,
      QuantumInformation.pauliNUnitary_mul] at heq
    simp only [QuantumInformation.pauliMulPhase_false_false_left, Finset.sum_const_zero,
      add_zero, zero_add, Bool.false_xor, Bool.xor_false] at heq
    have hinj := @QuantumInformation.pauliNUnitary_injective (n * n)
      (k, P.flatX, P.flatZ)
      (∑ i : Fin (n * n), QuantumInformation.pauliMulPhase (decide (x i = 1)) false
          false (decide (z i = 1)),
        fun i ↦ decide (x i = 1), fun i ↦ decide (z i = 1)) heq
    have hpx : P.flatX = fun i ↦ decide (x i = 1) := (Prod.mk.injEq _ _ _ _).mp
      ((Prod.mk.injEq _ _ _ _).mp hinj).2 |>.1
    have hpz : P.flatZ = fun i ↦ decide (z i = 1) := (Prod.mk.injEq _ _ _ _).mp
      ((Prod.mk.injEq _ _ _ _).mp hinj).2 |>.2
    have hfx : flattenMat P.x = x := by
      funext idx
      have h1 := congrArg boolToZModTwo (congrFun hpx idx)
      change boolToZModTwo (zmodTwoToBool (flattenMat P.x idx)) =
        boolToZModTwo (zmodTwoToBool (x idx)) at h1
      simpa using h1
    have hfz : flattenMat P.z = z := by
      funext idx
      have h1 := congrArg boolToZModTwo (congrFun hpz idx)
      change boolToZModTwo (zmodTwoToBool (flattenMat P.z idx)) =
        boolToZModTwo (zmodTwoToBool (z idx)) at h1
      simpa using h1
    exact ⟨hfx ▸ hx, hfz ▸ hz⟩

/-- The minimum rank distance of $\mathrm{QGab}(\alpha, r, s)$: the minimum `stackedRank` of an
$n \times n$ stacked Pauli error that commutes with every stabilizer in
`qGabStabilizerGroup hα hfin r s` and is not a stabilizer up to global phase. -/
noncomputable def qGabMinRankDist {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ P : StackedPauliError n n,
    P.stackedRank = d ∧
    (∀ g ∈ qGabStabilizerGroup hα hfin r s, Commute P.toPauliNUnitary g) ∧
    ¬ qGabIsStabilizerUpToPhase hα hfin r s P}

/-- Unfolding equation for `qGabMinRankDist`. -/
theorem qGabMinRankDist_def {n : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ) :
    qGabMinRankDist hα hfin r s =
      sInf {d : ℕ | ∃ P : StackedPauliError n n,
        P.stackedRank = d ∧
        (∀ g ∈ qGabStabilizerGroup hα hfin r s, Commute P.toPauliNUnitary g) ∧
        ¬ qGabIsStabilizerUpToPhase hα hfin r s P} :=
  rfl

private def liftTwoZModAddHom : ZMod 2 →+ ZMod 4 where
  toFun a := if a = 1 then 2 else 0
  map_zero' := rfl
  map_add' a b := by fin_cases a <;> fin_cases b <;> rfl

private lemma liftTwoZModAddHom_eq_zero_iff (c : ZMod 2) :
    liftTwoZModAddHom c = 0 ↔ c = 0 := by
  have h : ∀ a : ZMod 2, liftTwoZModAddHom a = 0 ↔ a = 0 := by decide
  exact h c

private lemma pauliMulPhase_xz_x_sub (bx bz ax : ZMod 2) :
    QuantumInformation.pauliMulPhase (zmodTwoToBool bx) (zmodTwoToBool bz)
        (zmodTwoToBool ax) false -
      QuantumInformation.pauliMulPhase (zmodTwoToBool ax) false
        (zmodTwoToBool bx) (zmodTwoToBool bz) =
      liftTwoZModAddHom (ax * bz) := by
  fin_cases bx <;> fin_cases bz <;> fin_cases ax <;> decide

private lemma pauliMulPhase_xz_z_sub (bx bz az : ZMod 2) :
    QuantumInformation.pauliMulPhase (zmodTwoToBool bx) (zmodTwoToBool bz)
        false (zmodTwoToBool az) -
      QuantumInformation.pauliMulPhase false (zmodTwoToBool az)
        (zmodTwoToBool bx) (zmodTwoToBool bz) =
      liftTwoZModAddHom (bx * az) := by
  fin_cases bx <;> fin_cases bz <;> fin_cases az <;> decide

private lemma commute_toPauliNUnitary_pauliX_iff {n : ℕ}
    (P : StackedPauliError n n) (x : Fin (n * n) → ZMod 2) :
    Commute P.toPauliNUnitary (QuantumInformation.pauliX x) ↔ x ⬝ᵥ flattenMat P.z = 0 := by
  rw [Commute, SemiconjBy, StackedPauliError.toPauliNUnitary_def, QuantumInformation.pauliX_def,
    QuantumInformation.pauliNUnitary_mul, QuantumInformation.pauliNUnitary_mul]
  have hbx : (fun i : Fin (n * n) ↦ P.flatX i ^^ decide (x i = 1)) =
      fun i ↦ decide (x i = 1) ^^ P.flatX i := by
    funext i; exact Bool.xor_comm _ _
  have hbz : (fun i : Fin (n * n) ↦ P.flatZ i ^^ false) =
      fun i ↦ false ^^ P.flatZ i := by
    funext i; rw [Bool.xor_false, Bool.false_xor]
  rw [hbx, hbz]
  have hterm : ∀ idx : Fin (n * n),
      QuantumInformation.pauliMulPhase (P.flatX idx) (P.flatZ idx) (decide (x idx = 1)) false -
        QuantumInformation.pauliMulPhase (decide (x idx = 1)) false (P.flatX idx) (P.flatZ idx) =
        liftTwoZModAddHom (x idx * flattenMat P.z idx) := fun idx ↦ by
    rw [StackedPauliError.flatX_def, StackedPauliError.flatZ_def]
    exact pauliMulPhase_xz_x_sub _ _ (x idx)
  constructor
  · intro h
    have hinj := @QuantumInformation.pauliNUnitary_injective (n * n)
      (0 + 0 + ∑ i,
        QuantumInformation.pauliMulPhase (P.flatX i) (P.flatZ i) (decide (x i = 1)) false,
       fun i ↦ decide (x i = 1) ^^ P.flatX i,
       fun i ↦ false ^^ P.flatZ i)
      (0 + 0 + ∑ i,
        QuantumInformation.pauliMulPhase (decide (x i = 1)) false (P.flatX i) (P.flatZ i),
       fun i ↦ decide (x i = 1) ^^ P.flatX i,
       fun i ↦ false ^^ P.flatZ i) h
    have hk := congrArg Prod.fst hinj
    simp only [add_zero, zero_add] at hk
    have hsub :
        (∑ idx : Fin (n * n),
          (QuantumInformation.pauliMulPhase (P.flatX idx) (P.flatZ idx)
              (decide (x idx = 1)) false -
            QuantumInformation.pauliMulPhase (decide (x idx = 1)) false
              (P.flatX idx) (P.flatZ idx))) = 0 := by
      rw [Finset.sum_sub_distrib, hk, sub_self]
    simp_rw [hterm] at hsub
    rw [← map_sum, liftTwoZModAddHom_eq_zero_iff] at hsub
    exact hsub
  · intro hdot
    congr 1
    simp only [add_zero, zero_add]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [hterm]
    rw [← map_sum, ← dotProduct, hdot, map_zero]

private lemma commute_toPauliNUnitary_pauliZ_iff {n : ℕ}
    (P : StackedPauliError n n) (z : Fin (n * n) → ZMod 2) :
    Commute P.toPauliNUnitary (QuantumInformation.pauliZ z) ↔ flattenMat P.x ⬝ᵥ z = 0 := by
  rw [Commute, SemiconjBy, StackedPauliError.toPauliNUnitary_def, QuantumInformation.pauliZ_def,
    QuantumInformation.pauliNUnitary_mul, QuantumInformation.pauliNUnitary_mul]
  have hbx : (fun i : Fin (n * n) ↦ P.flatX i ^^ false) =
      fun i ↦ false ^^ P.flatX i := by
    funext i; rw [Bool.xor_false, Bool.false_xor]
  have hbz : (fun i : Fin (n * n) ↦ P.flatZ i ^^ decide (z i = 1)) =
      fun i ↦ decide (z i = 1) ^^ P.flatZ i := by
    funext i; exact Bool.xor_comm _ _
  rw [hbx, hbz]
  have hterm : ∀ idx : Fin (n * n),
      QuantumInformation.pauliMulPhase (P.flatX idx) (P.flatZ idx) false (decide (z idx = 1)) -
        QuantumInformation.pauliMulPhase false (decide (z idx = 1)) (P.flatX idx) (P.flatZ idx) =
        liftTwoZModAddHom (flattenMat P.x idx * z idx) := fun idx ↦ by
    rw [StackedPauliError.flatX_def, StackedPauliError.flatZ_def]
    exact pauliMulPhase_xz_z_sub _ _ (z idx)
  constructor
  · intro h
    have hinj := @QuantumInformation.pauliNUnitary_injective (n * n)
      (0 + 0 + ∑ i,
        QuantumInformation.pauliMulPhase (P.flatX i) (P.flatZ i) false (decide (z i = 1)),
       fun i ↦ false ^^ P.flatX i,
       fun i ↦ decide (z i = 1) ^^ P.flatZ i)
      (0 + 0 + ∑ i,
        QuantumInformation.pauliMulPhase false (decide (z i = 1)) (P.flatX i) (P.flatZ i),
       fun i ↦ false ^^ P.flatX i,
       fun i ↦ decide (z i = 1) ^^ P.flatZ i) h
    have hk := congrArg Prod.fst hinj
    simp only [add_zero, zero_add] at hk
    have hsub :
        (∑ idx : Fin (n * n),
          (QuantumInformation.pauliMulPhase (P.flatX idx) (P.flatZ idx)
              false (decide (z idx = 1)) -
            QuantumInformation.pauliMulPhase false (decide (z idx = 1))
              (P.flatX idx) (P.flatZ idx))) = 0 := by
      rw [Finset.sum_sub_distrib, hk, sub_self]
    simp_rw [hterm] at hsub
    rw [← map_sum, liftTwoZModAddHom_eq_zero_iff] at hsub
    exact hsub
  · intro hdot
    congr 1
    simp only [add_zero, zero_add]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [hterm]
    rw [← map_sum, ← dotProduct, hdot, map_zero]

private lemma stackedRank_ge_rank_x {n : ℕ} (P : StackedPauliError n n) :
    P.x.rank ≤ P.stackedRank := by
  rw [P.stackedRank_eq_rank_symplecticMatrix, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row]
  let proj : (Fin n ⊕ Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun w j ↦ w (Sum.inl j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmap : (Submodule.span (ZMod 2) (Set.range P.symplecticMatrix.row)).map proj =
      Submodule.span (ZMod 2) (Set.range P.x.row) := by
    rw [LinearMap.map_span, ← Set.range_comp]
    congr 1
  rw [← hmap]
  exact Submodule.finrank_map_le proj _

private lemma stackedRank_ge_rank_z {n : ℕ} (P : StackedPauliError n n) :
    P.z.rank ≤ P.stackedRank := by
  rw [P.stackedRank_eq_rank_symplecticMatrix, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row]
  let proj : (Fin n ⊕ Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun w j ↦ w (Sum.inr j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmap : (Submodule.span (ZMod 2) (Set.range P.symplecticMatrix.row)).map proj =
      Submodule.span (ZMod 2) (Set.range P.z.row) := by
    rw [LinearMap.map_span, ← Set.range_comp]
    congr 1
  rw [← hmap]
  exact Submodule.finrank_map_le proj _

/-- **Theorem 2, part 1**:
For odd $n$ and $r < n / 2$ ($2r < n$), the quantum Gabidulin code $\mathrm{QGab}(\alpha, r, r)$
encodes $k = n(n - 2r)$ logical qubits into $n^2$ physical qubits, i.e., its code space has
complex dimension $2^{n(n - 2r)}$. -/
theorem finrank_qGabCodeSpace {n r : ℕ} {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (hodd : Odd n) (hr : 2 * r < n) :
    Module.finrank ℂ (qGabCodeSpace hα hfin r r) = 2 ^ (n * (n - 2 * r)) := by
  have hOrth := qGabClassicalX_le_euclideanDual_qGabClassicalZ hα hfin hodd (r := r) (s := r)
    (by omega)
  rw [qGabCodeSpace, QuantumInformation.finrank_cssCodeSpace hOrth,
    finrank_qGabClassicalX hα hfin (by omega), finrank_qGabClassicalZ hα hfin r (by omega)]
  congr 1
  calc n * n - n * r - n * r = n * n - (n * r + n * r) := Nat.sub_sub (n * n) (n * r) (n * r)
    _ = n * n - n * (2 * r) := by ring_nf
    _ = n * (n - 2 * r) := (Nat.mul_sub_left_distrib n n (2 * r)).symm

/-- **Theorem 2, part 2**:
For odd $n$ and $r < n / 2$ ($2r < n$), the minimum rank distance of $\mathrm{QGab}(\alpha, r, r)$
is at least $r + 1$. -/
theorem qGab_minRankDist_ge {n r : ℕ} {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (hodd : Odd n) (hr : 2 * r < n) :
    r + 1 ≤ qGabMinRankDist hα hfin r r := by
  let _ : Fintype E := Fintype.ofFinite E
  let b := hα.basis.reindex (finCongr hfin)
  let b_r := (hα.frobeniusPow_isTraceOrthogonalNormalBasis r).basis
  let b_r_n := b_r.reindex (finCongr hfin)
  let b_2r := (hα.frobeniusPow_isTraceOrthogonalNormalBasis (2 * r)).basis
  let S : Set ℕ := {d : ℕ | ∃ P : StackedPauliError n n,
    P.stackedRank = d ∧
    (∀ g ∈ qGabStabilizerGroup hα hfin r r, Commute P.toPauliNUnitary g) ∧
    ¬ qGabIsStabilizerUpToPhase hα hfin r r P}
  have hS_ne : S.Nonempty := by
    let g_log : Polynomial E := Polynomial.X ^ (2 * r)
    let β_log : Fin n → E := Gabidulin.qPolyEval b g_log
    let β_log_m : Fin (Module.finrank (ZMod 2) E) → E := Gabidulin.qPolyEval hα.basis g_log
    let P_log : StackedPauliError n n := ⟨Gabidulin.basisColMatrix b β_log, 0⟩
    have hβ_in_b2r_m : β_log_m ∈ Gabidulin.gabidulinCode b_2r (Module.finrank (ZMod 2) E - r) := by
      rw [Gabidulin.mem_gabidulinCode_iff]
      refine ⟨1, ?_, ?_⟩
      · rw [Polynomial.degree_one]
        exact WithBot.coe_lt_coe.mpr (hfin.symm ▸ (by omega : 0 < n - r))
      · ext i
        simp [β_log_m, g_log, b_2r, Gabidulin.qPolyEval_apply, Polynomial.qLinearizedMap_one,
          Polynomial.qLinearizedMap_X_pow, Gabidulin.IsTraceOrthogonalNormalBasis.basis_apply,
          ZMod.card, ← pow_mul, ← pow_add]
        congr 2
        ring
    have hnot_in_2r : β_log ∉ Gabidulin.gabidulinCode b (2 * r) := by
      intro hmem
      have hsup : Gabidulin.gabidulinCode b (2 * r + 1) ≤ Gabidulin.gabidulinCode b (2 * r) := by
        intro w hw
        obtain ⟨f, hf_deg, rfl⟩ := (Gabidulin.mem_gabidulinCode_iff b).mp hw
        by_cases hlt : f.degree < ((2 * r : ℕ) : WithBot ℕ)
        · exact (Gabidulin.mem_gabidulinCode_iff b).mpr ⟨f, hlt, rfl⟩
        · have hf0 : f ≠ 0 := by
            intro h0
            rw [h0, Polynomial.degree_zero] at hlt
            exact hlt (WithBot.bot_lt_coe (2 * r))
          have hnat : f.natDegree = 2 * r := by
            have hle_n : f.natDegree ≤ 2 * r :=
              Nat.lt_succ_iff.mp ((Polynomial.degree_lt_iff_coeff_zero f (2 * r + 1)).mp hf_deg |>
                fun h ↦ by
                  by_contra hge
                  push Not at hge
                  exact Polynomial.leadingCoeff_ne_zero.mpr hf0 (h f.natDegree hge))
            have hge_n : 2 * r ≤ f.natDegree := by
              by_contra hlt_n
              push Not at hlt_n
              exact hlt ((Polynomial.degree_lt_iff_coeff_zero f (2 * r)).mpr fun m hm ↦
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
            omega
          have herase_deg : f.eraseLead.degree < ((2 * r : ℕ) : WithBot ℕ) := by
            calc f.eraseLead.degree < f.degree := Polynomial.degree_eraseLead_lt hf0
              _ = (2 * r : ℕ) := by rw [Polynomial.degree_eq_natDegree hf0, hnat]
          have hf_split : f = f.eraseLead + Polynomial.C f.leadingCoeff * g_log := by
            simpa [g_log, hnat] using (Polynomial.eraseLead_add_C_mul_X_pow f).symm
          have hq_split : Gabidulin.qPolyEval b f =
              Gabidulin.qPolyEval b f.eraseLead + f.leadingCoeff • β_log := by
            have hlin : Gabidulin.qPolyEvalLinearMap b f =
                Gabidulin.qPolyEvalLinearMap b f.eraseLead +
                  f.leadingCoeff • Gabidulin.qPolyEvalLinearMap b g_log := by
              conv_lhs => rw [hf_split]
              rw [map_add, Polynomial.C_mul', map_smul]
            exact hlin
          rw [hq_split]
          exact (Gabidulin.gabidulinCode b (2 * r)).add_mem
            ((Gabidulin.mem_gabidulinCode_iff b).mpr ⟨f.eraseLead, herase_deg, rfl⟩)
            ((Gabidulin.gabidulinCode b (2 * r)).smul_mem _ hmem)
      have hfin_le := Submodule.finrank_mono hsup
      rw [Gabidulin.finrank_gabidulinCode b (by omega),
        Gabidulin.finrank_gabidulinCode b (by omega)] at hfin_le
      omega
    have hnot_in_r : β_log ∉ Gabidulin.gabidulinCode b r :=
      fun hmem ↦ hnot_in_2r (Gabidulin.gabidulinCode_mono b (by omega : r ≤ 2 * r) hmem)
    have hcomm_all : ∀ g ∈ qGabStabilizerGroup hα hfin r r, Commute P_log.toPauliNUnitary g := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem a ha =>
        rcases ha with ⟨x, _, rfl⟩ | ⟨z, hz, rfl⟩
        · rw [commute_toPauliNUnitary_pauliX_iff]
          have hz0 : flattenMat P_log.z = 0 := by funext idx; rfl
          rw [hz0, dotProduct_zero]
        · rw [commute_toPauliNUnitary_pauliZ_iff]
          change z ∈ qGabClassicalZ hα hfin r r at hz
          rw [qGabClassicalZ, Submodule.mem_map] at hz
          rcases hz with ⟨γ, hγ, rfl⟩
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, flattenMatLinearEquiv,
            basisColMatrixLin, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk]
          rw [flattenMat_dotProduct_basisColMatrix hα hfin β_log γ]
          obtain ⟨f, hf_deg, hf_eq⟩ := (Gabidulin.mem_gabidulinCode_iff b_r_n).mp hγ
          let γ_m : Fin (Module.finrank (ZMod 2) E) → E := Gabidulin.qPolyEval b_r f
          have hγ_m_mem : γ_m ∈ Gabidulin.gabidulinCode b_r r :=
            (Gabidulin.mem_gabidulinCode_iff b_r).mpr ⟨f, hf_deg, rfl⟩
          have hdual_r := (binaryGabidulinCode_dual
            (hα.frobeniusPow_isTraceOrthogonalNormalBasis r) (hfin.symm ▸ hodd) (r := r)
            (hfin.symm ▸ (by omega : r ≤ n))).symm
          let hα_r := hα.frobeniusPow_isTraceOrthogonalNormalBasis r
          have hfp : (hα_r.frobeniusPow_isTraceOrthogonalNormalBasis r).basis = b_2r := by
            ext i
            simp [b_2r, Gabidulin.IsTraceOrthogonalNormalBasis.basis_apply, ← pow_mul, ← pow_add,
              two_mul]
          rw [hfp] at hdual_r
          have hβ_dual :
              β_log_m ∈ Gabidulin.traceDual (ZMod 2) (Gabidulin.gabidulinCode b_r r) := by
            rw [← hdual_r]
            convert hβ_in_b2r_m
          rw [Gabidulin.mem_traceDual_iff] at hβ_dual
          have hsymm : Gabidulin.traceInner (ZMod 2) γ_m β_log_m = 0 := hβ_dual γ_m hγ_m_mem
          rw [Gabidulin.traceInner_def] at hsymm ⊢
          have hβ_idx : ∀ j : Fin n, β_log j = β_log_m ((finCongr hfin).symm j) := fun j ↦ by
            simp [β_log, β_log_m, b, Gabidulin.qPolyEval_apply]
          have hγ_idx : ∀ j : Fin n, γ j = γ_m ((finCongr hfin).symm j) := fun j ↦ by
            have hj := congrFun hf_eq j
            simpa [γ_m, b_r_n, Gabidulin.qPolyEval_apply] using hj.symm
          calc ∑ j : Fin n, Algebra.trace (ZMod 2) E (β_log j * γ j) =
              ∑ j : Fin n, Algebra.trace (ZMod 2) E
                (γ_m ((finCongr hfin).symm j) * β_log_m ((finCongr hfin).symm j)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hβ_idx j, hγ_idx j, mul_comm]
            _ = ∑ i : Fin (Module.finrank (ZMod 2) E),
                Algebra.trace (ZMod 2) E (γ_m i * β_log_m i) :=
              Equiv.sum_comp (finCongr hfin).symm
                (fun i : Fin (Module.finrank (ZMod 2) E) ↦
                  Algebra.trace (ZMod 2) E (γ_m i * β_log_m i))
            _ = 0 := hsymm
      | one => exact Commute.one_right _
      | mul a c _ _ iha ihc => exact Commute.mul_right iha ihc
      | inv a _ iha => exact Commute.inv_right iha
    refine ⟨P_log.stackedRank, P_log, rfl, hcomm_all, fun hstab ↦ hnot_in_r ?_⟩
    have hstab1 := hstab.1
    rw [qGabClassicalX, Submodule.mem_map] at hstab1
    rcases hstab1 with ⟨β', hβ', heq⟩
    have hinj := (flattenMatLinearEquiv n).injective.comp (Gabidulin.basisColMatrix_injective b)
    have hβ_eq : β' = β_log := hinj heq
    rwa [← hβ_eq]
  refine le_csInf hS_ne ?_
  rintro d ⟨P, rfl, hcomm, hnot_stab⟩
  have hcomm_X : ∀ x ∈ qGabClassicalX hα hfin r, x ⬝ᵥ flattenMat P.z = 0 := fun x hx ↦
    (commute_toPauliNUnitary_pauliX_iff P x).mp
      (hcomm _ (QuantumInformation.pauliX_mem_cssStabilizerGroup _ _ hx))
  have hcomm_Z : ∀ z ∈ qGabClassicalZ hα hfin r r, flattenMat P.x ⬝ᵥ z = 0 := fun z hz ↦
    (commute_toPauliNUnitary_pauliZ_iff P z).mp
      (hcomm _ (QuantumInformation.pauliZ_mem_cssStabilizerGroup _ _ hz))
  let vX : Fin n → E := fun j ↦ b.equivFun.symm (fun i ↦ P.x i j)
  let vZ : Fin n → E := fun j ↦ b.equivFun.symm (fun i ↦ P.z i j)
  let vX_m : Fin (Module.finrank (ZMod 2) E) → E := fun i ↦ vX (finCongr hfin i)
  let vZ_m : Fin (Module.finrank (ZMod 2) E) → E := fun i ↦ vZ (finCongr hfin i)
  have hvX_mat : Gabidulin.basisColMatrix b vX = P.x := by
    ext i j
    simp [vX, Gabidulin.basisColMatrix_apply, Finsupp.single_apply]
  have hvZ_mat : Gabidulin.basisColMatrix b vZ = P.z := by
    ext i j
    simp [vZ, Gabidulin.basisColMatrix_apply, Finsupp.single_apply]
  have hvZ_dual : vZ_m ∈ Gabidulin.traceDual (ZMod 2) (Gabidulin.gabidulinCode hα.basis r) := by
    rw [Gabidulin.mem_traceDual_iff]
    intro u hu
    obtain ⟨f, hf_deg, rfl⟩ := (Gabidulin.mem_gabidulinCode_iff hα.basis).mp hu
    let u_n : Fin n → E := Gabidulin.qPolyEval b f
    have hu_n_mem : u_n ∈ Gabidulin.gabidulinCode b r :=
      (Gabidulin.mem_gabidulinCode_iff b).mpr ⟨f, hf_deg, rfl⟩
    have hdot := hcomm_X (flattenMat (Gabidulin.basisColMatrix b u_n))
      (Submodule.mem_map.mpr ⟨u_n, hu_n_mem, rfl⟩)
    rw [← hvZ_mat, flattenMat_dotProduct_basisColMatrix hα hfin u_n vZ] at hdot
    rw [Gabidulin.traceInner_def] at hdot ⊢
    have hu_idx : ∀ j : Fin n,
        u_n j = Gabidulin.qPolyEval hα.basis f ((finCongr hfin).symm j) := fun j ↦ by
      simp [u_n, b, Gabidulin.qPolyEval_apply]
    have hsum : ∑ i : Fin (Module.finrank (ZMod 2) E),
          Algebra.trace (ZMod 2) E (Gabidulin.qPolyEval hα.basis f i * vZ_m i) =
        ∑ j : Fin n, Algebra.trace (ZMod 2) E (u_n j * vZ j) := by
      rw [← Equiv.sum_comp (finCongr hfin).symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hu_idx j]
      simp [vZ_m]
    exact hsum.trans hdot
  have hvX_dual : vX_m ∈ Gabidulin.traceDual (ZMod 2) (Gabidulin.gabidulinCode b_r r) := by
    rw [Gabidulin.mem_traceDual_iff]
    intro w hw
    obtain ⟨f, hf_deg, rfl⟩ := (Gabidulin.mem_gabidulinCode_iff b_r).mp hw
    let w_n : Fin n → E := Gabidulin.qPolyEval b_r_n f
    have hw_n_mem : w_n ∈ Gabidulin.gabidulinCode b_r_n r :=
      (Gabidulin.mem_gabidulinCode_iff b_r_n).mpr ⟨f, hf_deg, rfl⟩
    have hdot := hcomm_Z (flattenMat (Gabidulin.basisColMatrix b w_n))
      (Submodule.mem_map.mpr ⟨w_n, hw_n_mem, rfl⟩)
    rw [← hvX_mat, flattenMat_dotProduct_basisColMatrix hα hfin vX w_n] at hdot
    rw [Gabidulin.traceInner_def] at hdot ⊢
    have hw_idx : ∀ j : Fin n,
        w_n j = Gabidulin.qPolyEval b_r f ((finCongr hfin).symm j) := fun j ↦ by
      simp [w_n, b_r_n, Gabidulin.qPolyEval_apply]
    have hsum : ∑ i : Fin (Module.finrank (ZMod 2) E),
          Algebra.trace (ZMod 2) E (Gabidulin.qPolyEval b_r f i * vX_m i) =
        ∑ j : Fin n, Algebra.trace (ZMod 2) E (vX j * w_n j) := by
      rw [← Equiv.sum_comp (finCongr hfin).symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw_idx j, mul_comm]
      simp [vX_m]
    exact hsum.trans hdot
  have hvZ_in_gab : vZ_m ∈ Gabidulin.gabidulinCode b_r (Module.finrank (ZMod 2) E - r) := by
    rwa [binaryGabidulinCode_dual hα (hfin.symm ▸ hodd)
      (hfin.symm ▸ (by omega : r ≤ n))] at hvZ_dual
  have hvX_in_gab : vX_m ∈ Gabidulin.gabidulinCode b_2r (Module.finrank (ZMod 2) E - r) := by
    have hdual2 := binaryGabidulinCode_dual
      (hα.frobeniusPow_isTraceOrthogonalNormalBasis r) (hfin.symm ▸ hodd)
      (hfin.symm ▸ (by omega : r ≤ n))
    let hα_r := hα.frobeniusPow_isTraceOrthogonalNormalBasis r
    have hfp : (hα_r.frobeniusPow_isTraceOrthogonalNormalBasis r).basis = b_2r := by
      ext i
      simp [b_2r, Gabidulin.IsTraceOrthogonalNormalBasis.basis_apply, ← pow_mul, ← pow_add,
        two_mul]
    rw [hfp] at hdual2
    rwa [hdual2] at hvX_dual
  by_cases hvZ0 : vZ = 0
  · have hvX0 : vX ≠ 0 := by
      intro hvX_zero
      apply hnot_stab
      refine ⟨Submodule.mem_map.mpr ⟨vX, ?_, ?_⟩, Submodule.mem_map.mpr ⟨vZ, ?_, ?_⟩⟩
      · rw [hvX_zero]; exact (Gabidulin.gabidulinCode b r).zero_mem
      · change flattenMat (Gabidulin.basisColMatrix b vX) = flattenMat P.x
        rw [hvX_mat]
      · rw [hvZ0]; exact (Gabidulin.gabidulinCode b_r_n r).zero_mem
      · change flattenMat (Gabidulin.basisColMatrix b vZ) = flattenMat P.z
        rw [hvZ_mat]
    have hvX_in_b2r : vX ∈ Gabidulin.gabidulinCode (b_2r.reindex (finCongr hfin)) (n - r) := by
      rw [Gabidulin.mem_gabidulinCode_iff] at hvX_in_gab ⊢
      obtain ⟨g, hg_deg, hg_eq⟩ := hvX_in_gab
      refine ⟨g, hfin ▸ hg_deg, ?_⟩
      ext j
      have hj := congrFun hg_eq ((finCongr hfin).symm j)
      simpa [vX_m, Gabidulin.qPolyEval_apply] using hj
    have hrank_vX : r + 1 ≤ Gabidulin.basisRank (b_2r.reindex (finCongr hfin)) vX := by
      have h1 := Gabidulin.le_basisRank_of_mem_gabidulinCode (b_2r.reindex (finCongr hfin))
        (Nat.sub_le n r) hvX_in_b2r hvX0
      omega
    have hrank_Px : Gabidulin.basisRank (b_2r.reindex (finCongr hfin)) vX = P.x.rank := by
      rw [Gabidulin.basisRank_eq_finrank_span, ← hvX_mat,
        ← Gabidulin.basisRank_eq_finrank_span b vX, Gabidulin.basisRank_def]
    calc r + 1 ≤ P.x.rank := hrank_Px ▸ hrank_vX
      _ ≤ P.stackedRank := stackedRank_ge_rank_x P
  · have hvZ_in_br : vZ ∈ Gabidulin.gabidulinCode b_r_n (n - r) := by
      rw [Gabidulin.mem_gabidulinCode_iff] at hvZ_in_gab ⊢
      obtain ⟨g, hg_deg, hg_eq⟩ := hvZ_in_gab
      refine ⟨g, hfin ▸ hg_deg, ?_⟩
      ext j
      have hj := congrFun hg_eq ((finCongr hfin).symm j)
      simpa [vZ_m, b_r_n, Gabidulin.qPolyEval_apply] using hj
    have hrank_vZ : r + 1 ≤ Gabidulin.basisRank b_r_n vZ := by
      have h1 := Gabidulin.le_basisRank_of_mem_gabidulinCode b_r_n (Nat.sub_le n r)
        hvZ_in_br hvZ0
      omega
    have hrank_Pz : Gabidulin.basisRank b_r_n vZ = P.z.rank := by
      rw [Gabidulin.basisRank_eq_finrank_span, ← hvZ_mat,
        ← Gabidulin.basisRank_eq_finrank_span b vZ, Gabidulin.basisRank_def]
    calc r + 1 ≤ P.z.rank := hrank_Pz ▸ hrank_vZ
      _ ≤ P.stackedRank := stackedRank_ge_rank_z P

private lemma stackedRank_zero_left {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (⟨0, M⟩ : StackedPauliError n n).stackedRank = M.rank := by
  apply le_antisymm
  · rw [StackedPauliError.stackedRank_def, Matrix.rank_eq_finrank_span_row]
    let emb : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2) :=
      { toFun := fun r j ↦ (0, r j)
        map_add' := fun u v ↦ by ext j <;> simp
        map_smul' := fun c u ↦ by ext j <;> simp }
    have hmap : (Submodule.span (ZMod 2) (Set.range M.row)).map emb =
        Submodule.span (ZMod 2)
          (Set.range (⟨0, M⟩ : StackedPauliError n n).layerSymplectic) := by
      rw [LinearMap.map_span, ← Set.range_comp]
      congr 1
    rw [← hmap]
    exact Submodule.finrank_map_le emb _
  · exact stackedRank_ge_rank_z ⟨0, M⟩

/-- **Exact minimum rank distance (`main.tex:475`)**: for odd $n$ and $2r < n$ ($r < n / 2$), the
quantum Gabidulin code $\mathrm{QGab}(\alpha, r, r)$ has minimum rank distance **equal** to
$r + 1$. -/
theorem qGabMinRankDist_eq {n r : ℕ} {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (hodd : Odd n) (hr : 2 * r < n) :
    qGabMinRankDist hα hfin r r = r + 1 := by
  apply le_antisymm _ (qGab_minRankDist_ge hα hfin hodd hr)
  let _ : Fintype E := Fintype.ofFinite E
  let b := hα.basis.reindex (finCongr hfin)
  let b_r := (hα.frobeniusPow_isTraceOrthogonalNormalBasis r).basis
  let b_r_n := b_r.reindex (finCongr hfin)
  have hnr_pos : 1 ≤ n - r := by omega
  have hnr_le : n - r ≤ n := Nat.sub_le n r
  have hne_bot : Gabidulin.gabidulinCode b_r_n (n - r) ≠ ⊥ := by
    intro hbot
    have h0 := Gabidulin.finrank_gabidulinCode b_r_n hnr_le
    rw [hbot, finrank_bot] at h0
    omega
  obtain ⟨γ, hγ_mem, hγ_ne, hγ_rank⟩ :=
    Gabidulin.exists_mem_ne_zero_basisRank_eq_minRankDist b_r_n hne_bot
  rw [Gabidulin.minRankDist_gabidulinCode b_r_n hnr_pos hnr_le] at hγ_rank
  have hγ_rank' : Gabidulin.basisRank b_r_n γ = r + 1 := by omega
  let P : StackedPauliError n n := ⟨0, Gabidulin.basisColMatrix b γ⟩
  have hP_rank : P.stackedRank = r + 1 := by
    rw [stackedRank_zero_left, ← Gabidulin.basisRank_def b γ,
      Gabidulin.basisRank_eq_finrank_span b γ,
      ← Gabidulin.basisRank_eq_finrank_span b_r_n γ, hγ_rank']
  have hP_comm : ∀ g ∈ qGabStabilizerGroup hα hfin r r, Commute P.toPauliNUnitary g := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      rcases ha with ⟨x, hx, rfl⟩ | ⟨z, _, rfl⟩
      · rw [commute_toPauliNUnitary_pauliX_iff]
        change x ∈ qGabClassicalX hα hfin r at hx
        rw [qGabClassicalX, Submodule.mem_map] at hx
        rcases hx with ⟨β, hβ, rfl⟩
        dsimp only [P, LinearMap.comp_apply, LinearEquiv.coe_coe, flattenMatLinearEquiv,
          basisColMatrixLin, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk]
        rw [flattenMat_dotProduct_basisColMatrix hα hfin β γ]
        obtain ⟨f, hf_deg, hf_eq⟩ := (Gabidulin.mem_gabidulinCode_iff b).mp hβ
        obtain ⟨f', hf'_deg, hf'_eq⟩ := (Gabidulin.mem_gabidulinCode_iff b_r_n).mp hγ_mem
        let β_m : Fin (Module.finrank (ZMod 2) E) → E := Gabidulin.qPolyEval hα.basis f
        let γ_m : Fin (Module.finrank (ZMod 2) E) → E := Gabidulin.qPolyEval b_r f'
        have hβ_m : β_m ∈ Gabidulin.gabidulinCode hα.basis r :=
          (Gabidulin.mem_gabidulinCode_iff hα.basis).mpr ⟨f, hf_deg, rfl⟩
        have hγ_m : γ_m ∈ Gabidulin.gabidulinCode b_r (Module.finrank (ZMod 2) E - r) :=
          (Gabidulin.mem_gabidulinCode_iff b_r).mpr ⟨f', hfin.symm ▸ hf'_deg, rfl⟩
        rw [← binaryGabidulinCode_dual hα (hfin.symm ▸ hodd)
          (hfin.symm ▸ (by omega : r ≤ n)), Gabidulin.mem_traceDual_iff] at hγ_m
        have h0 : Gabidulin.traceInner (ZMod 2) β_m γ_m = 0 := hγ_m β_m hβ_m
        rw [Gabidulin.traceInner_def] at h0 ⊢
        have hβ_idx : ∀ j : Fin n, β j = β_m ((finCongr hfin).symm j) := fun j ↦ by
          simpa [β_m, b, Gabidulin.qPolyEval_apply] using (congrFun hf_eq j).symm
        have hγ_idx : ∀ j : Fin n, γ j = γ_m ((finCongr hfin).symm j) := fun j ↦ by
          simpa [γ_m, b_r_n, Gabidulin.qPolyEval_apply] using (congrFun hf'_eq j).symm
        calc ∑ j : Fin n, Algebra.trace (ZMod 2) E (β j * γ j) =
            ∑ j : Fin n, Algebra.trace (ZMod 2) E
              (β_m ((finCongr hfin).symm j) * γ_m ((finCongr hfin).symm j)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hβ_idx j, hγ_idx j]
          _ = ∑ i : Fin (Module.finrank (ZMod 2) E),
              Algebra.trace (ZMod 2) E (β_m i * γ_m i) :=
            Equiv.sum_comp (finCongr hfin).symm
              (fun i : Fin (Module.finrank (ZMod 2) E) ↦
                Algebra.trace (ZMod 2) E (β_m i * γ_m i))
          _ = 0 := h0
      · rw [commute_toPauliNUnitary_pauliZ_iff]
        have hx0 : flattenMat P.x = 0 := by funext idx; rfl
        rw [hx0, zero_dotProduct]
    | one => exact Commute.one_right _
    | mul a c _ _ iha ihc => exact Commute.mul_right iha ihc
    | inv a _ iha => exact Commute.inv_right iha
  have hP_not_stab : ¬ qGabIsStabilizerUpToPhase hα hfin r r P := by
    rintro ⟨_, hz⟩
    rw [qGabClassicalZ, Submodule.mem_map] at hz
    rcases hz with ⟨γ', hγ', heq⟩
    have hinj := (flattenMatLinearEquiv n).injective.comp (Gabidulin.basisColMatrix_injective b)
    have hγ_eq : γ' = γ := hinj heq
    rw [hγ_eq] at hγ'
    have hge := Gabidulin.le_basisRank_of_mem_gabidulinCode b_r_n (by omega : r ≤ n) hγ' hγ_ne
    omega
  rw [qGabMinRankDist_def]
  exact Nat.sInf_le ⟨P, hP_rank, hP_comm, hP_not_stab⟩

/-- **Section 6 $Z$-generator exponent erratum witness (`arXiv:2411.09173v1`, lines 447–449)**:
For $n = 3$ (odd), $r = 1$, $s = 1$ ($r + s = 2 < 3$), taking $\gamma$ from the literal
$\mathrm{Gab}(\boldsymbol{\alpha}^r, s) = \mathrm{Gab}(\boldsymbol{\alpha}, 1)$ rather than
$\mathrm{Gab}(\boldsymbol{\alpha}^{2^r}, s) = \mathrm{Gab}(\boldsymbol{\alpha}^2, 1)$ gives
$\beta = \gamma = \boldsymbol{\alpha} \in \mathrm{Gab}(\boldsymbol{\alpha}, 1)$ for which
$X(\beta)$ and $Z(\gamma)$ fail to commute. -/
theorem erratum_section6_z_generator_exponent_typo :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (α : E) (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
      (hfin : Module.finrank (ZMod 2) E = 3)
      (β γ : Fin 3 → E),
      let b := hα.basis.reindex (finCongr hfin)
      Odd 3 ∧ 1 + 1 < 3 ∧
      (∀ i : Fin 3, b i ^ (1 : ℕ) = b i) ∧
      β ∈ binaryGabidulinCode b 1 ∧
      γ ∈ binaryGabidulinCode b 1 ∧
      ¬ Commute (qGabX b β) (qGabZ b γ) := by
  obtain ⟨E, instF, instFin, instAlg, hfin, α, hα⟩ :=
    Gabidulin.exists_isTraceOrthogonalNormalBasis_zmod_two_fin_three
  let b : Module.Basis (Fin 3) (ZMod 2) E := hα.basis.reindex (finCongr hfin)
  have hb_mem : (b : Fin 3 → E) ∈ binaryGabidulinCode b 1 := by
    rw [binaryGabidulinCode, Gabidulin.mem_gabidulinCode_iff]
    refine ⟨1, by rw [Polynomial.degree_one]; decide, ?_⟩
    ext j
    simp [Gabidulin.qPolyEval_apply, Polynomial.qLinearizedMap_one]
  refine ⟨E, instF, instFin, instAlg, α, hα, hfin, b, b,
    by decide, by decide, fun i ↦ pow_one (b i), hb_mem, hb_mem, ?_⟩
  have hcomm : Commute (qGabX b b) (qGabZ b b) ↔ Gabidulin.traceInner (ZMod 2) b b = 0 :=
    commute_qGabX_qGabZ_iff hα hfin b b
  rw [hcomm, Gabidulin.traceInner_def]
  have hdiag : ∀ j : Fin 3, Algebra.trace (ZMod 2) E (b j * b j) = 1 := by
    intro j
    have hbj : b j = FiniteField.frobeniusOrbitTuple (ZMod 2) E
        (Module.finrank (ZMod 2) E) α ((finCongr hfin).symm j) := by
      simp [b, Module.Basis.reindex_apply, Gabidulin.IsTraceOrthogonalNormalBasis.basis_apply,
        FiniteField.frobeniusOrbitTuple_apply]
    rw [hbj, hα ((finCongr hfin).symm j) ((finCongr hfin).symm j)]
    simp
  rw [Finset.sum_congr rfl fun j _ ↦ hdiag j]
  decide

end Section6QuantumGabidulinCode

end Papers.arxiv_2411_09173
