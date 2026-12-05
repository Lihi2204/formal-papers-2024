module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Bekbaev, "On finite dimensional algebras
   with only trivial derivations(automorphisms) and simple algebras", arXiv:2403.15104,
   https://arxiv.org/abs/2403.15104. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15104/README.md.
-/

public import Papers.arxiv_2403_15104.Defs
public import Papers.arxiv_2403_15104.Derivations
public import Papers.arxiv_2403_15104.Automorphisms
public import Papers.arxiv_2403_15104.SimpleAndApps
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.Algebra.TwoDimAlgebra.ClassificationCharNe
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Zariski Density, Applications, and High-Dimensional Refutations (`arXiv:2403.15104`)

Formalization of the Zariski-density results and applications from Sections 3, 4, and 6 of
U. Bekbaev, *"On finite dimensional algebras with only trivial derivations(automorphisms) and
simple algebras"* (`arXiv:2403.15104`):

- **Unconditional Theorem 4.2(2) and Corollary 6.2**: Zariski density of
  `trivDerSet K n ∩ trivAutSet K n` and of `{c | LocalDerEqDer K c.Alg k ∧ LocalAutEqAut K c.Alg k}`
  in `AlgStruct K n` over any algebraically closed (or infinite) field `K` in every dimension `n`,
  proved unconditionally via the canonical trace-Gram / Krylov-frame polynomial `rigidPoly`
  evaluated at the diagonal-shift algebra `diagShiftStruct`.
- **Theorem 4.2(3)**: Nonemptiness of `trivDerSet K n \ trivAutSet K n` for `2 ≤ n`.
- **Section 6 `simpleConstrSet` nonemptiness and discrepancy**: Equality at `n = 2`, nonemptiness
  of `simpleConstrSet K n ∩ trivDerSet K n ∩ trivAutSet K n` for `2 ≤ n`, sharp inductive
  repair under `A₁.trace ≠ 0`, and refutation of `simpleConstrSet K 3 ⊆ trivDerSet K 3` and
  `simpleConstrSet K 3 ⊆ trivAutSet K 3` as defined without `tr(A₁) ≠ 0`.
- **Propositions 3.3 and 6.1**: Positive Zariski-density proofs in dimension `n = 2`, together with
  Case-2 refutations for all `3 ≤ n` via the `GL_n`-invariant degree-4 polynomial
  `traceSubalgDefectPoly` and an explicit non-vacuity witness over `AlgebraicClosure ℚ`.

## Main declarations

- `leftGramMatrix`, `leftTraceCovec`, `canonSeed`, `canonFrameVec`, `canonFrameMatrix`, `rigidPoly`,
  `hasTrivAut_of_aeval_rigidPoly_ne_zero`, `diagShiftStruct`, `diagShiftStruct_hasTrivDer`,
  `thm_4_2_2`, `cor_6_2`, `thm_4_2_3`.
- `simpleConstrSet_two_eq`, `simpleConstrSet_inter_nonempty`, `simpleConstrSet_nonempty`,
  `extendStructMatrix_mem_inter_of_trace_ne_zero`, `simpleConstrSet_three_not_subset_trivDerSet`,
  `simpleConstrSet_three_not_subset_trivAutSet`.
- `prop_3_3_dim_two`, `prop_6_1_dim_two`, `traceSubalgDefectPoly`, `traceSubalgDefectWitness`,
  `prop_3_3_refuted`, `prop_6_1_refuted`, `zariski_dim_three_algClosed_witness`.

## Source correspondence

- `main.tex` (`arXiv:2403.15104`):
  - Section 3, Proposition 3.3 (L156): `prop_3_3_dim_two`, `prop_3_3_refuted`.
  - Section 4, Theorem 4.2(2) and 4.2(3) (L190–199): `thm_4_2_2`, `thm_4_2_3`.
  - Section 6, `𝒜^*_n`, Proposition 6.1, Corollary 6.2 (L235–249):
    `simpleConstrSet_nonempty`, `simpleConstrSet_inter_nonempty`, `prop_6_1_dim_two`,
    `prop_6_1_refuted`, `cor_6_2`.

## Formalization Notes

- Proposition 3.3 (`L156`) and Proposition 6.1 (`L239`) are true in dimension `n = 2`
  (`prop_3_3_dim_two`, `prop_6_1_dim_two`) but false for every `n ≥ 3` (`prop_3_3_refuted`,
  `prop_6_1_refuted`), because every `extendStructMatrix` tensor lies in the zero locus of
  `traceSubalgDefectPoly`.
- Line 239 applies Theorem 5.1 (which omits `tr(A₁) ≠ 0`) to define `𝒜^*_n` (`simpleConstrSet`)
  while invoking Theorems 3.2 and 4.1 (which require `tr(A₁) ≠ 0`); as stated,
  `simpleConstrSet K 3` contains algebras with nontrivial derivations and nontrivial automorphisms
  (`simpleConstrSet_three_not_subset_trivDerSet`, `simpleConstrSet_three_not_subset_trivAutSet`).
-/

public section

namespace Papers.arxiv_2403_15104

open AlgebraVariety
open scoped Matrix

/-! ### 1. Canonical Trace-Gram Frame Polynomial and Unconditional Theorem 4.2(2) -/

section CanonicalFrame

/-- Trace Gram matrix `G(c)_{i,j} = tr(L_{e_i} * L_{e_j})` of the left-multiplication matrices
of `c : AlgStruct R n`. -/
def leftGramMatrix {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (leftMulMat c i * leftMulMat c j).trace

theorem leftGramMatrix_def {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    leftGramMatrix c = Matrix.of fun i j ↦ (leftMulMat c i * leftMulMat c j).trace :=
  (rfl)

@[simp] theorem leftGramMatrix_apply {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n)
    (i j : Fin n) :
    leftGramMatrix c i j = (leftMulMat c i * leftMulMat c j).trace :=
  (rfl)

/-- Left-trace covector `i ↦ tr(L_{e_i})` attached to `c : AlgStruct R n`. -/
def leftTraceCovec {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) : Fin n → R :=
  fun i ↦ leftMulTrace c i

theorem leftTraceCovec_def {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    leftTraceCovec c = fun i ↦ leftMulTrace c i :=
  (rfl)

@[simp] theorem leftTraceCovec_apply {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n)
    (i : Fin n) :
    leftTraceCovec c i = leftMulTrace c i :=
  (rfl)

/-- Canonical automorphism-covariant seed vector `adjugate(G(c)) *ᵥ leftTraceCovec c`. -/
def canonSeed {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) : Fin n → R :=
  (leftGramMatrix c).adjugate *ᵥ leftTraceCovec c

theorem canonSeed_def {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    canonSeed c = (leftGramMatrix c).adjugate *ᵥ leftTraceCovec c :=
  (rfl)

@[simp] theorem canonSeed_apply {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) (i : Fin n) :
    canonSeed c i = ((leftGramMatrix c).adjugate *ᵥ leftTraceCovec c) i :=
  (rfl)

/-- Right-Krylov sequence `v_0 = canonSeed c`, `v_{r+1} = v_r * v_0` in `Fin n → R`. -/
def canonFrameVec {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) : ℕ → (Fin n → R)
  | 0 => canonSeed c
  | r + 1 => c.toBilinMap (canonFrameVec c r) (canonSeed c)

@[simp] theorem canonFrameVec_zero {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    canonFrameVec c 0 = canonSeed c :=
  (rfl)

@[simp] theorem canonFrameVec_succ {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) (r : ℕ) :
    canonFrameVec c (r + 1) = c.toBilinMap (canonFrameVec c r) (canonSeed c) :=
  (rfl)

/-- Matrix whose `j`-th column is `canonFrameVec c j.val`. -/
def canonFrameMatrix {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ canonFrameVec c j.val i

theorem canonFrameMatrix_def {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    canonFrameMatrix c = Matrix.of fun i j ↦ canonFrameVec c j.val i :=
  (rfl)

@[simp] theorem canonFrameMatrix_apply {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n)
    (i j : Fin n) :
    canonFrameMatrix c i j = canonFrameVec c j.val i :=
  (rfl)

/-- Universal polynomial `det(leftGramMatrix) * det(canonFrameMatrix)` whose nonvanishing locus
cuts out a nonempty Zariski-open subset of rigid algebras (`hasTrivAut`). -/
noncomputable def rigidPoly (K : Type*) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin n × Fin n × Fin n) K :=
  let univ : AlgStruct (MvPolynomial (Fin n × Fin n × Fin n) K) n := MvPolynomial.X
  (leftGramMatrix univ).det * (canonFrameMatrix univ).det

theorem rigidPoly_def (K : Type*) [CommRing K] (n : ℕ) :
    rigidPoly K n =
      (leftGramMatrix
          (MvPolynomial.X : AlgStruct (MvPolynomial (Fin n × Fin n × Fin n) K) n)).det *
        (canonFrameMatrix
          (MvPolynomial.X : AlgStruct (MvPolynomial (Fin n × Fin n × Fin n) K) n)).det :=
  (rfl)

private lemma aeval_leftGramMatrix {K : Type*} [CommRing K] {n : ℕ} (c : AlgStruct K n) :
    (MvPolynomial.aeval c).mapMatrix
        (leftGramMatrix
          (MvPolynomial.X : AlgStruct (MvPolynomial (Fin n × Fin n × Fin n) K) n)) =
      leftGramMatrix c := by
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, leftGramMatrix_apply, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, map_sum, map_mul, leftMulMat_apply, MvPolynomial.aeval_X]

private lemma aeval_leftTraceCovec {K : Type*} [CommRing K] {n : ℕ} (c : AlgStruct K n)
    (i : Fin n) :
    MvPolynomial.aeval c
        (leftTraceCovec
          (MvPolynomial.X : AlgStruct (MvPolynomial (Fin n × Fin n × Fin n) K) n) i) =
      leftTraceCovec c i := by
  simp [leftTraceCovec_apply, leftMulTrace_eq_sum]

private lemma aeval_canonSeed {K : Type*} [CommRing K] {n : ℕ} (c : AlgStruct K n) (i : Fin n) :
    MvPolynomial.aeval c
        (canonSeed
          (MvPolynomial.X : AlgStruct (MvPolynomial (Fin n × Fin n × Fin n) K) n) i) =
      canonSeed c i := by
  simp only [canonSeed_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, aeval_leftTraceCovec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadj := congrFun (congrFun ((MvPolynomial.aeval c).map_adjugate (leftGramMatrix
    (MvPolynomial.X : AlgStruct (MvPolynomial (Fin n × Fin n × Fin n) K) n))) i) j
  rw [AlgHom.mapMatrix_apply, aeval_leftGramMatrix] at hadj
  rw [← hadj]
  rfl

private lemma aeval_canonFrameVec {K : Type*} [CommRing K] {n : ℕ} (c : AlgStruct K n) :
    ∀ (r : ℕ) (i : Fin n),
      MvPolynomial.aeval c
          (canonFrameVec
            (MvPolynomial.X : AlgStruct (MvPolynomial (Fin n × Fin n × Fin n) K) n) r i) =
        canonFrameVec c r i
  | 0, i => by simpa using aeval_canonSeed c i
  | r + 1, i => by
    simp only [canonFrameVec_succ, AlgStruct.toBilinMap_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [aeval_canonFrameVec c r a, aeval_canonSeed c b]
    simp

private lemma aeval_canonFrameMatrix {K : Type*} [CommRing K] {n : ℕ} (c : AlgStruct K n) :
    (MvPolynomial.aeval c).mapMatrix
        (canonFrameMatrix
          (MvPolynomial.X : AlgStruct (MvPolynomial (Fin n × Fin n × Fin n) K) n)) =
      canonFrameMatrix c := by
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, canonFrameMatrix_apply,
    aeval_canonFrameVec]

/-- Evaluating `rigidPoly K n` at `c` gives `det(leftGramMatrix c) * det(canonFrameMatrix c)`. -/
@[simp] theorem aeval_rigidPoly {K : Type*} [CommRing K] {n : ℕ} (c : AlgStruct K n) :
    MvPolynomial.aeval c (rigidPoly K n) =
      (leftGramMatrix c).det * (canonFrameMatrix c).det := by
  rw [rigidPoly_def, map_mul, AlgHom.map_det, AlgHom.map_det,
    aeval_leftGramMatrix, aeval_canonFrameMatrix]

/-- Every structure constant tensor on which `rigidPoly K n` is nonzero has only trivial
automorphisms. -/
theorem hasTrivAut_of_aeval_rigidPoly_ne_zero {K : Type*} [Field K] {n : ℕ}
    {c : AlgStruct K n} (h : MvPolynomial.aeval c (rigidPoly K n) ≠ 0) :
    HasTrivAut K c.Alg := by
  rw [aeval_rigidPoly, mul_ne_zero_iff] at h
  rcases h with ⟨hG, hF⟩
  rw [hasTrivAut_iff_forall_matrix_eq_one]
  intro g hg
  let M : Matrix (Fin n) (Fin n) K := g.val
  let φ : c.Alg ≃ₙₐ[K] c.Alg := (autMatrixEquiv c).symm ⟨g, hg⟩
  have hM_aut : (autMatrixEquiv c φ).1 = g :=
    congrArg Subtype.val ((autMatrixEquiv c).apply_symm_apply ⟨g, hg⟩)
  have hconj (p : Fin n) :
      (∑ i : Fin n, M i p • leftMulMat c i) = M * leftMulMat c p * (g⁻¹).val := by
    have h1 := hg p
    rw [← Matrix.mul_one (∑ i, M i p • leftMulMat c i), ← g.mul_inv, ← Matrix.mul_assoc]
    change ((∑ i : Fin n, M i p • leftMulMat c i) * M) * (g⁻¹).val = _
    rw [Finset.sum_mul]
    simp_rw [Matrix.smul_mul]
    rw [← h1]
  have hgram : Mᵀ * leftGramMatrix c * M = leftGramMatrix c := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, leftGramMatrix_apply]
    have hsum :
        (∑ x : Fin n, (∑ i : Fin n, M i p * (leftMulMat c i * leftMulMat c x).trace) * M x q) =
          ((∑ i : Fin n, M i p • leftMulMat c i) *
            (∑ j : Fin n, M j q • leftMulMat c j)).trace := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hconj p, hconj q]
    have hmul_eq :
        M * leftMulMat c p * (g⁻¹).val * (M * leftMulMat c q * (g⁻¹).val) =
          M * (leftMulMat c p * leftMulMat c q) * (g⁻¹).val := by
      rw [Matrix.mul_assoc (M * leftMulMat c p) (g⁻¹).val, Matrix.mul_assoc M (leftMulMat c q),
        ← Matrix.mul_assoc (g⁻¹).val M, show (g⁻¹).val * M = 1 from g.inv_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    rw [hmul_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show (g⁻¹).val * M = 1 from g.inv_mul, Matrix.one_mul]
  have htr_inv : Mᵀ *ᵥ leftTraceCovec c = leftTraceCovec c := by
    have htr := leftMulTrace_transpose_mulVec_of_aut c φ
    rwa [hM_aut] at htr
  have hG_mul :
      Mᵀ *ᵥ (leftGramMatrix c *ᵥ (M *ᵥ canonSeed c)) =
        Mᵀ *ᵥ ((leftGramMatrix c).det • leftTraceCovec c) := by
    calc Mᵀ *ᵥ (leftGramMatrix c *ᵥ (M *ᵥ canonSeed c))
        = (Mᵀ * leftGramMatrix c * M) *ᵥ canonSeed c := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (leftGramMatrix c * (leftGramMatrix c).adjugate) *ᵥ leftTraceCovec c := by
          rw [hgram, canonSeed_def, Matrix.mulVec_mulVec]
      _ = Mᵀ *ᵥ ((leftGramMatrix c).det • leftTraceCovec c) := by
          rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
            htr_inv]
  have hG_seed : leftGramMatrix c *ᵥ (M *ᵥ canonSeed c) =
      (leftGramMatrix c).det • leftTraceCovec c := by
    have h1 := congrArg ((g⁻¹).valᵀ *ᵥ ·) hG_mul
    have hinvT : (g⁻¹).valᵀ * Mᵀ = 1 := by
      rw [← Matrix.transpose_mul, show M * (g⁻¹).val = 1 from g.mul_inv, Matrix.transpose_one]
    have hlhs_s : (g⁻¹).valᵀ *ᵥ (Mᵀ *ᵥ (leftGramMatrix c *ᵥ (M *ᵥ canonSeed c))) =
        leftGramMatrix c *ᵥ (M *ᵥ canonSeed c) := by
      rw [Matrix.mulVec_mulVec, hinvT, Matrix.one_mulVec]
    have hrhs_s : (g⁻¹).valᵀ *ᵥ (Mᵀ *ᵥ ((leftGramMatrix c).det • leftTraceCovec c)) =
        (leftGramMatrix c).det • leftTraceCovec c := by
      rw [Matrix.mulVec_mulVec, hinvT, Matrix.one_mulVec]
    rwa [hlhs_s, hrhs_s] at h1
  have hdet_seed : (leftGramMatrix c).det • (M *ᵥ canonSeed c) =
      (leftGramMatrix c).det • canonSeed c := by
    have h1 := congrArg ((leftGramMatrix c).adjugate *ᵥ ·) hG_seed
    rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, ← canonSeed_def] at h1
  have hseed : M *ᵥ canonSeed c = canonSeed c := by
    simpa only [smul_smul, inv_mul_cancel₀ hG, one_smul] using
      congrArg ((leftGramMatrix c).det⁻¹ • ·) hdet_seed
  have hφ_seed : φ (LinearMap.toBilinAlg c.toBilinMap (canonSeed c)) =
      LinearMap.toBilinAlg c.toBilinMap (canonSeed c) := by
    ext k
    have hm := congrFun (autMatrixEquiv_mulVec c φ
      (LinearMap.toBilinAlg c.toBilinMap (canonSeed c))) k
    simp only [hM_aut, LinearMap.toBilinAlg_val] at hm
    change (M *ᵥ canonSeed c) k = _ at hm
    rw [hseed] at hm
    exact hm.symm
  have hφ_vec (r : ℕ) :
      φ (LinearMap.toBilinAlg c.toBilinMap (canonFrameVec c r)) =
        LinearMap.toBilinAlg c.toBilinMap (canonFrameVec c r) := by
    induction r with
    | zero => exact hφ_seed
    | succ r ih =>
      have hmul :
          LinearMap.toBilinAlg c.toBilinMap (canonFrameVec c (r + 1)) =
            LinearMap.toBilinAlg c.toBilinMap (canonFrameVec c r) *
              LinearMap.toBilinAlg c.toBilinMap (canonSeed c) := by
        ext k; simp [LinearMap.BilinAlg.mul_val]
      rw [hmul, map_mul, ih, hφ_seed]
  have hM_vec (r : ℕ) : M *ᵥ canonFrameVec c r = canonFrameVec c r := by
    have hm := autMatrixEquiv_mulVec c φ
      (LinearMap.toBilinAlg c.toBilinMap (canonFrameVec c r))
    simp only [hM_aut, hφ_vec r, LinearMap.toBilinAlg_val] at hm
    exact hm
  have hMF : M * canonFrameMatrix c = canonFrameMatrix c := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hM_vec j.val) i
  have hdetF : (canonFrameMatrix c).det • M = (canonFrameMatrix c).det • 1 := by
    calc (canonFrameMatrix c).det • M
        = M * (canonFrameMatrix c * (canonFrameMatrix c).adjugate) := by
          rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = canonFrameMatrix c * (canonFrameMatrix c).adjugate := by rw [← Matrix.mul_assoc, hMF]
      _ = (canonFrameMatrix c).det • 1 := Matrix.mul_adjugate _
  have hM1 : M = 1 := by
    simpa only [smul_smul, inv_mul_cancel₀ hF, one_smul] using
      congrArg ((canonFrameMatrix c).det⁻¹ • ·) hdetF
  exact Units.ext hM1

/-- Diagonal-shift algebra `c₀` with `e_i * e_i = e_i` and `e_i * e_0 = e_{i+1}` (for `i + 1 < n`).
Witnesses unconditional nonemptiness of `{c | aeval c (rigidPoly K n) ≠ 0} ∩ trivDerSet K n`
over every commutative ring / field and in every dimension `n : ℕ`. -/
def diagShiftStruct (R : Type*) [CommRing R] (n : ℕ) : AlgStruct R n :=
  fun ⟨i, j, k⟩ ↦
    (if i = j ∧ j = k then 1 else 0) + (if j.val = 0 ∧ k.val = i.val + 1 then 1 else 0)

theorem diagShiftStruct_def (R : Type*) [CommRing R] (n : ℕ) :
    diagShiftStruct R n = fun ⟨i, j, k⟩ ↦
      (if i = j ∧ j = k then 1 else 0) + (if j.val = 0 ∧ k.val = i.val + 1 then 1 else 0) :=
  (rfl)

@[simp] theorem diagShiftStruct_apply (R : Type*) [CommRing R] (n : ℕ) (i j k : Fin n) :
    diagShiftStruct R n (i, j, k) =
      (if i = j ∧ j = k then 1 else 0) + (if j.val = 0 ∧ k.val = i.val + 1 then 1 else 0) :=
  (rfl)

/-- Over any commutative ring `R` and in every dimension `n`, `diagShiftStruct R n` has only
trivial derivations (in all characteristics, including characteristic `2`). -/
theorem diagShiftStruct_hasTrivDer (R : Type*) [CommRing R] (n : ℕ) :
    HasTrivDer R (diagShiftStruct R n).Alg := by
  rw [hasTrivDer_iff_forall_matrix_eq_zero]
  let c := diagShiftStruct R n
  intro D hD
  have hcoord (i k q : Fin n) :
      (if q = i then D k i else 0) +
          (if h : q.val = 0 ∧ i.val + 1 < n then D k ⟨i.val + 1, h.2⟩ else 0) =
        (if k = i then D i q else 0) +
          (if k.val = i.val + 1 then D ⟨0, Fin.pos k⟩ q else 0) +
          ((if q = k then D q i else 0) +
            (if h : q.val = 0 ∧ 0 < k.val then D ⟨k.val - 1, by omega⟩ i else 0)) := by
    have hkq := congrFun (congrFun (hD i) k) q
    have hlhs : (D * leftMulMat c i) k q =
        (if q = i then D k i else 0) +
          (if h : q.val = 0 ∧ i.val + 1 < n then D k ⟨i.val + 1, h.2⟩ else 0) := by
      simp only [Matrix.mul_apply, c, leftMulMat_apply, diagShiftStruct_apply, mul_add,
        Finset.sum_add_distrib]
      congr 1
      · by_cases hqi : q = i
        · subst hqi; simp only [↓reduceIte, true_and]
          rw [Finset.sum_eq_single q] <;> simp (config := { contextual := true }) [eq_comm]
        · simp only [hqi, ↓reduceIte]
          exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hqi]
      · by_cases hq0 : q.val = 0 ∧ i.val + 1 < n
        · simp only [hq0]
          rw [Finset.sum_eq_single ⟨i.val + 1, hq0.2⟩]
          · simp
          · intro r _ hr; have hne : r.val ≠ i.val + 1 := fun h ↦ hr (Fin.ext h); simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [hq0, ↓reduceDIte]
          exact Finset.sum_eq_zero fun r _ ↦ by
            have hnot : ¬ (q.val = 0 ∧ r.val = i.val + 1) := fun ⟨h1, h2⟩ ↦ hq0 ⟨h1, h2 ▸ r.isLt⟩
            simp [hnot]
    have hrhs1 : (leftMulMat c i * D) k q =
        (if k = i then D i q else 0) +
          (if k.val = i.val + 1 then D ⟨0, Fin.pos k⟩ q else 0) := by
      simp only [Matrix.mul_apply, c, leftMulMat_apply, diagShiftStruct_apply, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · by_cases hki : k = i
        · subst hki; simp only [↓reduceIte]
          rw [Finset.sum_eq_single k] <;> simp (config := { contextual := true }) [eq_comm]
        · simp only [hki, ↓reduceIte]
          exact Finset.sum_eq_zero fun r _ ↦ by
            by_cases h : i = r ∧ r = k
            · exact absurd (h.1.trans h.2).symm hki
            · simp [h]
      · by_cases hk1 : k.val = i.val + 1
        · simp only [hk1]
          rw [Finset.sum_eq_single ⟨0, Fin.pos k⟩]
          · simp
          · intro r _ hr; have hr0 : r.val ≠ 0 := fun h ↦ hr (Fin.ext h); simp [hr0]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hk1]
    have hrhs2 : (∑ j : Fin n, D j i • leftMulMat c j) k q =
        (if q = k then D q i else 0) +
          (if h : q.val = 0 ∧ 0 < k.val then D ⟨k.val - 1, by omega⟩ i else 0) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, c, leftMulMat_apply,
        diagShiftStruct_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      · by_cases hqk : q = k
        · subst hqk; simp [Finset.sum_ite_eq']
        · simp only [hqk, ↓reduceIte]
          exact Finset.sum_eq_zero fun j _ ↦ by simp
      · by_cases hq0 : q.val = 0 ∧ 0 < k.val
        · simp only [hq0]
          rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
          · have heq : k.val - 1 + 1 = k.val := by omega
            simp [heq]
          · intro j _ hj
            have hne : k.val ≠ j.val + 1 := fun h ↦ hj (Fin.ext (by simp [h]))
            simp [hne]
          · exact fun hm ↦ absurd (Finset.mem_univ _) hm
        · simp only [hq0, ↓reduceDIte]
          exact Finset.sum_eq_zero fun j _ ↦ by
            have hnot : ¬ (q.val = 0 ∧ k.val = j.val + 1) := fun ⟨h1, h2⟩ ↦ hq0 ⟨h1, by omega⟩
            simp [hnot]
    rw [Matrix.add_apply, hlhs, hrhs1, hrhs2] at hkq
    exact hkq
  have hcol_ne (i : Fin n) (hi : i.val ≠ 0) (k : Fin n) : D k i = 0 := by
    have h0 : D ⟨0, Fin.pos i⟩ i = 0 := by
      have h := hcoord i ⟨0, Fin.pos i⟩ i
      have hki : (⟨0, Fin.pos i⟩ : Fin n) ≠ i := fun h0 ↦ hi (congrArg Fin.val h0).symm
      simpa [hi, hki, hki.symm] using h
    have h := hcoord i k i
    simp only [↓reduceIte, hi, false_and, ↓reduceDIte, add_zero] at h
    by_cases hki : k = i
    · subst hki
      have hk1 : k.val ≠ k.val + 1 := by omega
      simp only [↓reduceIte, hk1, add_zero] at h
      exact (add_left_cancel ((add_zero (D k k)).trans h)).symm
    · have hik : i ≠ k := fun h1 ↦ hki h1.symm
      by_cases hk1 : k.val = i.val + 1
      · have h0eq : (⟨0, Fin.pos k⟩ : Fin n) = ⟨0, Fin.pos i⟩ := Fin.ext rfl
        simpa [hki, hik, hk1, h0eq, h0] using h
      · simpa [hki, hik, hk1] using h
  have hcol0 (i : Fin n) (hi : i.val = 0) : ∀ (m : ℕ) (hm : m < n), D ⟨m, hm⟩ i = 0 := by
    have hlhs_z (r : Fin n) :
        (if h1 : i.val = 0 ∧ i.val + 1 < n then D r ⟨i.val + 1, h1.2⟩ else 0) = 0 := by
      split_ifs with h1
      · exact hcol_ne ⟨i.val + 1, h1.2⟩ (by simp) r
      · rfl
    have h00 : D i i = 0 := by
      have h := hcoord i i i
      have hi1 : i.val ≠ i.val + 1 := by omega
      have hn0 : ¬ (i.val = 0 ∧ 0 < i.val) := by omega
      simp only [↓reduceIte, hlhs_z i, add_zero, hi1, hn0, ↓reduceDIte] at h
      exact (add_left_cancel ((add_zero (D i i)).trans h)).symm
    intro m hm
    induction m with
    | zero => exact (show (⟨0, hm⟩ : Fin n) = i from Fin.ext hi.symm) ▸ h00
    | succ m' ih =>
      let k : Fin n := ⟨m' + 1, hm⟩
      have h := hcoord i k i
      have hki : k ≠ i := fun h1 ↦ by have := congrArg Fin.val h1; simp [k, hi] at this
      have hik : i ≠ k := fun h1 ↦ hki h1.symm
      have hlt : 0 < k.val := by simp [k]
      have hrhs1_zero : (if k.val = i.val + 1 then D ⟨0, Fin.pos k⟩ i else 0) = 0 := by
        split_ifs
        · exact (show (⟨0, Fin.pos k⟩ : Fin n) = i from Fin.ext hi.symm) ▸ h00
        · rfl
      have hpred : D ⟨k.val - 1, by omega⟩ i = 0 := ih (by omega)
      simp only [↓reduceIte, hlhs_z k, add_zero, hki, hik, hrhs1_zero, zero_add] at h
      simpa [hi, hlt, hpred] using h
  ext k i
  by_cases hi : i.val = 0
  · exact hcol0 i hi k.val k.isLt
  · exact hcol_ne i hi k

/-- Over any field `K` and in every dimension `n`, `diagShiftStruct K n ∈ trivDerSet K n`. -/
theorem diagShiftStruct_mem_trivDerSet (K : Type*) [Field K] (n : ℕ) :
    diagShiftStruct K n ∈ trivDerSet K n := by
  rw [mem_trivDerSet_iff]
  exact diagShiftStruct_hasTrivDer K n

/-- The trace Gram matrix of `diagShiftStruct R n` is the identity matrix `1`. -/
theorem leftGramMatrix_diagShiftStruct (R : Type*) [CommRing R] (n : ℕ) :
    leftGramMatrix (diagShiftStruct R n) = 1 := by
  ext i p
  simp only [leftGramMatrix_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, leftMulMat_apply,
    diagShiftStruct_apply, Matrix.one_apply]
  have hterm (k j : Fin n) :
      ((if i = j ∧ j = k then (1 : R) else 0) +
          (if j.val = 0 ∧ k.val = i.val + 1 then 1 else 0)) *
        ((if p = k ∧ k = j then 1 else 0) +
          (if k.val = 0 ∧ j.val = p.val + 1 then 1 else 0)) =
      if k = i ∧ j = i ∧ i = p then 1 else 0 := by
    by_cases h1 : i = j ∧ j = k
    · rcases h1 with ⟨rfl, rfl⟩
      have h4 : ¬ (i.val = 0 ∧ i.val = p.val + 1) := by omega
      by_cases hip : i = p <;> simp [h4, hip, eq_comm]
    · have hnot : ¬ (k = i ∧ j = i ∧ i = p) := fun ⟨hk, hj, _⟩ ↦ h1 ⟨hj.symm, hj.trans hk.symm⟩
      by_cases h2 : j.val = 0 ∧ k.val = i.val + 1
      · have h3 : ¬ (p = k ∧ k = j) := fun h ↦ by have := congrArg Fin.val h.2; omega
        simp [h1, h2, h3, hnot]
      · simp [h1, h2, hnot]
  simp_rw [hterm]
  by_cases hip : i = p
  · subst hip
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true })
    · intro k _ hk; exact Finset.sum_eq_zero fun j _ ↦ by simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp [hip]

private lemma leftTraceCovec_diagShiftStruct (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) :
    leftTraceCovec (diagShiftStruct R n) i = 1 := by
  rw [leftTraceCovec_apply, leftMulTrace_eq_sum]
  have hterm (r : Fin n) : diagShiftStruct R n (i, r, r) = if r = i then 1 else 0 := by
    rw [diagShiftStruct_apply]
    by_cases hr : r = i
    · subst hr; simp
    · have hne : ¬ (r.val = 0 ∧ r.val = i.val + 1) := by omega
      simp [hr, Ne.symm hr, hne]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma canonSeed_diagShiftStruct (R : Type*) [CommRing R] (n : ℕ) :
    canonSeed (diagShiftStruct R n) = fun _ ↦ 1 := by
  ext i
  rw [canonSeed_apply, leftGramMatrix_diagShiftStruct, Matrix.adjugate_one, Matrix.one_mulVec,
    leftTraceCovec_diagShiftStruct]

private lemma diagShiftStruct_toBilinMap_ones {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (i : Fin n) :
    (diagShiftStruct R n).toBilinMap x (fun _ ↦ 1) i =
      x i + if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0 := by
  rw [AlgStruct.toBilinMap_apply]
  have hinner (a : Fin n) :
      (∑ j : Fin n, x a * 1 * diagShiftStruct R n (a, j, i)) =
        (if a = i then x a else 0) + (if i.val = a.val + 1 then x a else 0) := by
    simp only [mul_one, diagShiftStruct_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    · by_cases hai : a = i
      · subst hai; simp only [↓reduceIte]
        rw [Finset.sum_eq_single a] <;> simp (config := { contextual := true }) [eq_comm]
      · simp only [hai, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp only [mul_ite, mul_one, mul_zero, ite_eq_right_iff, and_imp]
          intro h1 h2; exact absurd (h1.trans h2) hai
    · by_cases hi : i.val = a.val + 1
      · simp only [hi]
        rw [Finset.sum_eq_single ⟨0, Fin.pos i⟩]
        · simp
        · intro j _ hj; simp [show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by simp
  simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
    · have heq : i.val - 1 + 1 = i.val := by omega
      simp [heq]
    · intro a _ ha
      have hne : i.val ≠ a.val + 1 := fun h ↦ ha (Fin.ext (by simp [h]))
      simp [hne]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun a _ ↦ by
      have hne : i.val ≠ a.val + 1 := by omega
      simp [hne]

private lemma shift_choose_sum {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (hi : 0 < i.val)
    (r : ℕ) :
    (∑ m : Fin n, if m.val + 1 ≤ i.val then (r.choose m.val : R) else 0) =
      ∑ m : Fin n, if m.val ≤ i.val ∧ 0 < m.val then (r.choose (m.val - 1) : R) else 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : ¬ (n' + 1 ≤ i.val) := by omega
  have hzero : ¬ (0 ≤ i.val ∧ 0 < 0) := by omega
  simp only [Fin.val_last, Fin.val_castSucc, Fin.val_zero, Fin.val_succ, hlast, hzero, ↓reduceIte,
    add_zero, zero_add]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Nat.zero_lt_succ, and_true, Nat.add_sub_cancel]

private lemma canonFrameVec_diagShiftStruct {R : Type*} [CommRing R] (n : ℕ) :
    ∀ (r : ℕ) (i : Fin n),
      canonFrameVec (diagShiftStruct R n) r i =
        ∑ m : Fin n, (if m ≤ i then (1 : R) else 0) * (r.choose m.val : R)
  | 0, i => by
    rw [canonFrameVec_zero, canonSeed_diagShiftStruct]
    have hterm (m : Fin n) :
        (if m ≤ i then (1 : R) else 0) * ((0 : ℕ).choose m.val : R) =
          if m.val = 0 then 1 else 0 := by
      rcases m with ⟨_ | m', hm⟩
      · simp [Fin.le_def]
      · simp [Nat.choose_zero_succ]
    simp_rw [hterm]
    rw [Finset.sum_eq_single ⟨0, Fin.pos i⟩]
    · simp
    · intro m _ hm; have hm0 : m.val ≠ 0 := fun h ↦ hm (Fin.ext h); simp [hm0]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  | r + 1, i => by
    rw [canonFrameVec_succ, canonSeed_diagShiftStruct, diagShiftStruct_toBilinMap_ones]
    have hpred :
        (if h : 0 < i.val then canonFrameVec (diagShiftStruct R n) r ⟨i.val - 1, by omega⟩
          else 0) =
          ∑ m : Fin n, if m.val ≤ i.val ∧ 0 < m.val then (r.choose (m.val - 1) : R) else 0 := by
      by_cases hi : 0 < i.val
      · simp only [hi, ↓reduceDIte, canonFrameVec_diagShiftStruct n r ⟨i.val - 1, by omega⟩]
        have hstep (m : Fin n) :
            (if m ≤ ⟨i.val - 1, by omega⟩ then (1 : R) else 0) * (r.choose m.val : R) =
              if m.val + 1 ≤ i.val then (r.choose m.val : R) else 0 := by
          simp only [Fin.le_def]; split_ifs <;> simp_all <;> omega
        simp_rw [hstep]
        exact shift_choose_sum i hi r
      · simp only [hi, ↓reduceDIte]
        exact (Finset.sum_eq_zero fun m _ ↦ by
          split_ifs with h
          · exact absurd h (by omega)
          · rfl).symm
    rw [canonFrameVec_diagShiftStruct n r i, hpred, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmi : m ≤ i
    · have hmle : m.val ≤ i.val := hmi
      rcases m with ⟨_ | m', hm⟩
      · simp [hmi]
      · simp only [hmi, ↓reduceIte, one_mul, hmle, Nat.zero_lt_succ, and_self,
          Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.cast_add]
        ring
    · have hmnot : ¬ m.val ≤ i.val := hmi
      simp [hmi, hmnot]

/-- `canonFrameMatrix (diagShiftStruct R n)` has determinant `1` over any commutative ring `R`
and for every `n : ℕ`. -/
theorem canonFrameMatrix_diagShiftStruct_det (R : Type*) [CommRing R] (n : ℕ) :
    (canonFrameMatrix (diagShiftStruct R n)).det = 1 := by
  let M₀ : Matrix (Fin n) (Fin n) R := Matrix.of fun i m ↦ if m ≤ i then 1 else 0
  let U : Matrix (Fin n) (Fin n) R := Matrix.of fun m j ↦ (j.val.choose m.val : R)
  have hfac : canonFrameMatrix (diagShiftStruct R n) = M₀ * U := by
    ext i j
    rw [canonFrameMatrix_apply, canonFrameVec_diagShiftStruct, Matrix.mul_apply]
    rfl
  have hM₀_lower : M₀.IsLowerTriangular := fun i m hm ↦ by
    have hnot : ¬ m ≤ i := not_le.mpr hm
    simp [M₀, hnot]
  have hU_upper : U.IsUpperTriangular := fun m j hm ↦ by
    have hlt : j.val < m.val := hm
    simp [U, Nat.choose_eq_zero_of_lt hlt]
  rw [hfac, Matrix.det_mul, Matrix.det_of_isLowerTriangular M₀ hM₀_lower,
    Matrix.det_of_isUpperTriangular hU_upper]
  simp [M₀, U]

/-- `rigidPoly K n` evaluates to `1` at `diagShiftStruct K n`. -/
theorem aeval_rigidPoly_diagShiftStruct (K : Type*) [CommRing K] (n : ℕ) :
    MvPolynomial.aeval (diagShiftStruct K n) (rigidPoly K n) = 1 := by
  rw [aeval_rigidPoly, leftGramMatrix_diagShiftStruct, Matrix.det_one,
    canonFrameMatrix_diagShiftStruct_det, one_mul]

/-- Over any field `K` and in every dimension `n`, `diagShiftStruct K n` has only trivial
automorphisms. -/
theorem diagShiftStruct_hasTrivAut (K : Type*) [Field K] (n : ℕ) :
    HasTrivAut K (diagShiftStruct K n).Alg :=
  hasTrivAut_of_aeval_rigidPoly_ne_zero
    (by rw [aeval_rigidPoly_diagShiftStruct]; exact one_ne_zero)

private lemma isOpen_aeval_ne_zero {K : Type*} [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n × Fin n × Fin n) K) :
    @IsOpen _ (zariskiTopology K n) {c | MvPolynomial.aeval c p ≠ 0} := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  have heq : {c : AlgStruct K n | MvPolynomial.aeval c p ≠ 0} =
      (MvPolynomial.zeroLocus K (Ideal.span {p}))ᶜ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, MvPolynomial.mem_zeroLocus_iff,
      Ideal.mem_span_singleton, not_forall]
    exact ⟨fun h ↦ ⟨p, dvd_refl p, h⟩, fun ⟨x, hx_dvd, hx⟩ hc ↦ by
      rcases hx_dvd with ⟨r, rfl⟩; exact hx (by rw [map_mul, hc, zero_mul])⟩
  rw [heq, isOpen_compl_iff, isClosed_zariskiTopology_iff]
  exact isZariskiClosed_zeroLocus (Ideal.span {p})

/-- Over any infinite field `K` and for every `n : ℕ`, `trivDerSet K n ∩ trivAutSet K n` is
Zariski-dense in `AlgStruct K n`. -/
theorem thm_4_2_2_of_infinite (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    @Dense _ (zariskiTopology K n) (trivDerSet K n ∩ trivAutSet K n) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  let U : Set (AlgStruct K n) :=
    trivDerSet K n ∩ {c | MvPolynomial.aeval c (rigidPoly K n) ≠ 0}
  have hopen : IsOpen U := (thm_3_1_isOpen K n).inter (isOpen_aeval_ne_zero (rigidPoly K n))
  have hne : U.Nonempty := ⟨diagShiftStruct K n, diagShiftStruct_mem_trivDerSet K n,
    by rw [Set.mem_ofPred_eq, aeval_rigidPoly_diagShiftStruct]; exact one_ne_zero⟩
  have hsub : U ⊆ trivDerSet K n ∩ trivAutSet K n := fun c hc ↦
    ⟨hc.1, mem_trivAutSet_iff.mpr (hasTrivAut_of_aeval_rigidPoly_ne_zero hc.2)⟩
  exact (dense_zariskiTopology_of_isOpen_nonempty hopen hne).mono hsub

/-- **Theorem 4.2(2)**: Over any algebraically closed field `K` and in every dimension `n`,
`trivDerSet K n ∩ trivAutSet K n` is Zariski-dense in `AlgStruct K n`. -/
theorem thm_4_2_2 (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) :
    @Dense _ (zariskiTopology K n) (trivDerSet K n ∩ trivAutSet K n) :=
  thm_4_2_2_of_infinite K n

/-- Over any algebraically closed field `K` and in every dimension `n`, the Zariski closure of
`trivDerSet K n ∩ trivAutSet K n` equals `Set.univ`. -/
theorem thm_4_2_2_zariskiClosure_eq_univ (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) :
    MvPolynomial.zariskiClosure K (trivDerSet K n ∩ trivAutSet K n) = Set.univ := by
  rw [← closure_zariskiTopology_eq]
  exact (@dense_iff_closure_eq _ (zariskiTopology K n) _).mp (thm_4_2_2 K n)

/-- **Corollary 6.2**: Over any algebraically closed field `K`, for every `n : ℕ` and every
`1 ≤ k`, the set of algebras whose `k`-local derivations equal `Der` and whose `k`-local
automorphisms equal `Aut` is Zariski-dense in `AlgStruct K n`. -/
theorem cor_6_2 (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    @Dense _ (zariskiTopology K n) {c | LocalDerEqDer K c.Alg k ∧ LocalAutEqAut K c.Alg k} :=
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  (thm_4_2_2 K n).mono (fun c (hc : c ∈ trivDerSet K n ∩ trivAutSet K n) ↦
    ⟨localDerEqDer_of_hasTrivDer hk ((mem_trivDerSet_iff).mp hc.1),
      localAutEqAut_of_hasTrivAut hk ((mem_trivAutSet_iff).mp hc.2)⟩)

/-- Over any algebraically closed field `K`, the Zariski closure of `{c | LocalDerEqDer K c.Alg k
∧ LocalAutEqAut K c.Alg k}` equals `Set.univ` for every `1 ≤ k`. -/
theorem cor_6_2_zariskiClosure_eq_univ (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.zariskiClosure K
        {c : AlgStruct K n | LocalDerEqDer K c.Alg k ∧ LocalAutEqAut K c.Alg k} =
      Set.univ := by
  rw [← closure_zariskiTopology_eq]
  exact (@dense_iff_closure_eq _ (zariskiTopology K n) _).mp (cor_6_2 K n hk)

end CanonicalFrame

/-! ### 2. Theorem 4.2(3), `simpleConstrSet` Nonemptiness, and Inductive Discrepancy -/

section SeparationAndSimpleConstr

/-- **Theorem 4.2(3)**: In every dimension `n ≥ 2` over any field `K`, there exists an algebra
having only trivial derivations but admitting a nontrivial automorphism (`diagIdempStruct K n`). -/
theorem thm_4_2_3 (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (trivDerSet K n \ trivAutSet K n).Nonempty :=
  ⟨diagIdempStruct K n, diagIdempStruct_mem_trivDerSet K n, fun h ↦
    not_hasTrivAut_of_diagIdemp hn (diagIdempStruct_basisElem_mul_self K)
      (fun _ _ hij ↦ diagIdempStruct_basisElem_mul_of_ne K hij) ((mem_trivAutSet_iff).mp h)⟩

/-- In dimension `2`, `simpleConstrSet K 2` equals
`simpleSet K 2 ∩ trivDerSet K 2 ∩ trivAutSet K 2`. -/
theorem simpleConstrSet_two_eq (K : Type*) [Field K] :
    simpleConstrSet K 2 = simpleSet K 2 ∩ trivDerSet K 2 ∩ trivAutSet K 2 := by
  ext c
  simp [simpleConstrSet_two, and_assoc]

/-- Sharp inductive repair for `main.tex` L239: when `A₁.trace ≠ 0` is included alongside
Theorem 5.1's hypotheses, `extendStructMatrix c' A₁ colVec` is simple and has only trivial
derivations and trivial automorphisms. -/
theorem extendStructMatrix_mem_inter_of_trace_ne_zero {K : Type*} [Field K] {m : ℕ}
    {c' : AlgStruct K m} {A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {colVec : Fin m → Fin m → K}
    (hc' : c' ∈ simpleSet K m ∩ trivDerSet K m ∩ trivAutSet K m)
    (hA₁ : ∃ j : Fin m, A₁ 0 j.succ ≠ 0) (htr : A₁.trace ≠ 0)
    (hbl : (blockColTraceShift c').rank = m)
    (haug : (blockColTraceShiftAug c' colVec).rank = m + 1) :
    extendStructMatrix c' A₁ colVec ∈
      simpleSet K (m + 1) ∩ trivDerSet K (m + 1) ∩ trivAutSet K (m + 1) :=
  ⟨⟨(mem_simpleSet_iff).mpr (thm_5_1 ((mem_simpleSet_iff).mp hc'.1.1) hbl hA₁ haug),
    (mem_trivDerSet_iff).mpr (thm_3_2 ((mem_trivDerSet_iff).mp hc'.1.2) htr hbl)⟩,
    (mem_trivAutSet_iff).mpr (thm_4_1 colVec ((mem_trivAutSet_iff).mp hc'.2) htr hbl)⟩

/-- Over any field `K` and for every `n ≥ 2`, `simpleConstrSet K n ∩ simpleSet K n ∩ trivDerSet K n
∩ trivAutSet K n` is nonempty (witnessed via `A₁ = E_{01} + E_{10} + E_{11}`). -/
theorem simpleConstrSet_inter_nonempty (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (simpleConstrSet K n ∩ simpleSet K n ∩ trivDerSet K n ∩ trivAutSet K n).Nonempty := by
  suffices h : ∃ c ∈ simpleConstrSet K n ∩ simpleSet K n ∩ trivDerSet K n ∩ trivAutSet K n,
      (blockColTraceShift c).rank = n from
    let ⟨c, hc, _⟩ := h; ⟨c, hc⟩
  refine Nat.le_induction ?_ ?_ n hn
  · let c₂ : AlgStruct K 2 := structMatrixToAlgStruct (mscPaperA1 0 0 1 1)
    refine ⟨c₂, ⟨⟨⟨?_, (mem_simpleSet_iff).mpr (isSimple_mscPaperA1_zero_zero_one_one K)⟩,
      (mem_trivDerSet_iff).mpr (mscPaperA1_hasTrivDer 0 0 1 1)⟩,
      (mem_trivAutSet_iff).mpr (mscPaperA1_hasTrivAut 0 0 1 1)⟩,
      rank_blockColTraceShift_mscPaperA1_zero_zero_one_one K⟩
    rw [simpleConstrSet_two]
    exact ⟨isSimple_mscPaperA1_zero_zero_one_one K, mscPaperA1_hasTrivDer (0 : K) 0 1 1,
      mscPaperA1_hasTrivAut (0 : K) 0 1 1⟩
  · intro m hm ih
    rcases ih with ⟨c', ⟨⟨⟨hc'_constr, hc'_simp⟩, hc'_der⟩, hc'_aut⟩, hbl⟩
    obtain ⟨colVec, haug⟩ := exists_colVec_blockColTraceShiftAug_rank hm c' hbl
    have h01 : (0 : Fin (m + 1)) ≠ 1 := by
      intro h; have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)] at this
    let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun k j ↦
        if (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0) ∨ (k = 1 ∧ j = 1) then 1 else 0
    have hA₁_01 : A₁ 0 (⟨0, by omega⟩ : Fin m).succ ≠ 0 := by
      have hsucc : ((⟨0, by omega⟩ : Fin m).succ : Fin (m + 1)) = 1 :=
        Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      rw [hsucc]; simp [A₁]
    have htr : A₁.trace = 1 := by
      have hdiag (r : Fin (m + 1)) : A₁ r r = if r = 1 then 1 else 0 := by
        by_cases hr1 : r = 1 <;> simp [A₁, hr1]
      simp [Matrix.trace, hdiag]
    let c := extendStructMatrix c' A₁ colVec
    have hc_constr : c ∈ simpleConstrSet K (m + 1) := by
      rw [simpleConstrSet_succ hm]
      exact ⟨c', A₁, colVec, hc'_constr, ⟨⟨0, by omega⟩, hA₁_01⟩, hbl, haug, rfl⟩
    have hc_inter := extendStructMatrix_mem_inter_of_trace_ne_zero
      ⟨⟨hc'_simp, hc'_der⟩, hc'_aut⟩ ⟨⟨0, by omega⟩, hA₁_01⟩ (htr ▸ one_ne_zero) hbl haug
    refine ⟨c, ⟨⟨⟨hc_constr, hc_inter.1.1⟩, hc_inter.1.2⟩, hc_inter.2⟩, ?_⟩
    rw [blockColTraceShift_rank_eq_iff]
    intro v hv
    have hleft0 : leftMulMat c 0 = A₁ := by ext k j; simp [c]
    have htr0 : leftMulTrace c 0 = 1 := by rw [leftMulTrace_def, hleft0]; exact htr
    have h0eq : (A₁ + (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K)) *ᵥ v = 0 := by
      have h0 := hv 0; rwa [hleft0, htr0, one_smul] at h0
    have hrow (k : Fin (m + 1)) : (∑ j : Fin (m + 1), A₁ k j * v j) + v k = 0 := by
      have hk := congrFun h0eq k
      simpa [Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
        Matrix.one_apply, ite_mul, one_mul, zero_mul] using hk
    have hsum0 : (∑ j : Fin (m + 1), A₁ 0 j * v j) = v 1 := by
      rw [Finset.sum_eq_single (1 : Fin (m + 1))]
      · simp [A₁]
      · intro j _ hj; simp [A₁, hj, h01]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsum1 : (∑ j : Fin (m + 1), A₁ 1 j * v j) = v 0 + v 1 := by
      have hsub : ∀ j ∈ Finset.univ, j ∉ ({0, 1} : Finset (Fin (m + 1))) → A₁ 1 j * v j = 0 :=
        fun j _ hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [A₁, hj.1, hj.2, h01.symm]
      rw [← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (Fin (m + 1)))) hsub,
        Finset.sum_pair h01]
      simp [A₁, h01, h01.symm]
    have hr0 : v 1 + v 0 = 0 := by simpa [hsum0] using hrow 0
    have hr1 : v 0 + v 1 + v 1 = 0 := by simpa [hsum1] using hrow 1
    have hv1 : v 1 = 0 := by linear_combination hr1 - hr0
    have hv0 : v 0 = 0 := by linear_combination hr0 - hv1
    ext k
    by_cases hk0 : k = 0
    · exact hk0 ▸ hv0
    · by_cases hk1 : k = 1
      · exact hk1 ▸ hv1
      · have hsumk : (∑ j : Fin (m + 1), A₁ k j * v j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [A₁, hk0, hk1]
        simpa [hsumk] using hrow k

/-- For every field `K` and every `n ≥ 2`, `simpleConstrSet K n` is nonempty. -/
theorem simpleConstrSet_nonempty (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (simpleConstrSet K n).Nonempty :=
  let ⟨c, hc⟩ := simpleConstrSet_inter_nonempty K hn
  ⟨c, hc.1.1.1⟩

private def badBase (K : Type*) [Field K] : AlgStruct K 2 :=
  structMatrixToAlgStruct (mscPaperA1 0 1 0 0)

private def badColVec (K : Type*) [Field K] : Fin 2 → Fin 2 → K :=
  fun i k ↦ if i = 1 ∧ k = 0 then 1 else 0

private def badA1 (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun k j ↦ if k.val = 0 ∧ j.val = 1 then 1 else if k.val = 1 ∧ j.val = 2 then -1 else 0

private def badSimpleThree (K : Type*) [Field K] : AlgStruct K 3 :=
  extendStructMatrix (badBase K) (badA1 K) (badColVec K)

private lemma badSimpleThree_apply (K : Type*) [Field K] (i j k : Fin 3) :
    badSimpleThree K (i, j, k) =
      if i.val = 0 then
        if k.val = 0 ∧ j.val = 1 then 1 else if k.val = 1 ∧ j.val = 2 then -1 else 0
      else if j.val = 0 then
        if i.val = 2 ∧ k.val = 0 then -1 else if i.val = 2 ∧ k.val = 1 then 1 else 0
      else
        if i.val = 1 ∧ j.val = 2 ∧ k.val = 1 then 1
        else if i.val = 2 ∧ j.val = 1 ∧ k.val = 1 then 2
        else if i.val = 2 ∧ j.val = 1 ∧ k.val = 2 then 1
        else if i.val = 2 ∧ j.val = 2 ∧ k.val = 2 then -1
        else 0 := by
  cases i using Fin.cases with
  | zero => simp [badSimpleThree, badA1]
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero =>
        simp only [badSimpleThree, extendStructMatrix_succ_zero_zero]
        fin_cases i' <;> simp [badBase, leftMulTrace_eq_sum, Fin.sum_univ_two]
      | succ k' =>
        simp only [badSimpleThree, extendStructMatrix_succ_zero_succ]
        fin_cases i' <;> fin_cases k' <;> simp [badColVec]
    | succ j' =>
      cases k using Fin.cases with
      | zero =>
        simp only [badSimpleThree, extendStructMatrix_succ_succ_zero]
        fin_cases i' <;> fin_cases j' <;> simp
      | succ k' =>
        simp only [badSimpleThree, extendStructMatrix_succ_succ_succ]
        fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [badBase]
        ring

private lemma badSimpleThree_mem (K : Type*) [Field K] :
    badSimpleThree K ∈ simpleConstrSet K 3 := by
  have hl0 : leftMulTrace (badBase K) 0 = 0 := by
    simp [badBase, leftMulTrace_eq_sum, Fin.sum_univ_two]
  have hl1 : leftMulTrace (badBase K) 1 = 1 := by
    simp [badBase, leftMulTrace_eq_sum, Fin.sum_univ_two]
  rw [simpleConstrSet_succ (by omega)]
  refine ⟨badBase K, badA1 K, badColVec K, ?_, ?_, ?_, ?_, rfl⟩
  · rw [simpleConstrSet_two]
    refine ⟨?_, mscPaperA1_hasTrivDer _ _ _ _, mscPaperA1_hasTrivAut _ _ _ _⟩
    have hsimp :
        NonAssocAlgebra.IsSimple K (structMatrixToAlgStruct (mscPaperA1 (0 : K) 1 0 0)).Alg := by
      rw [mscPaperA1_isSimple_iff]; left; simp
    exact hsimp
  · exact ⟨0, by simp [badA1]⟩
  · rw [blockColTraceShift_rank_eq_iff]
    intro v hv
    have h00 := congrFun (hv 0) 0
    have h11 := congrFun (hv 1) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, leftMulMat_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hl0, hl1, Pi.zero_apply] at h00 h11
    simp only [badBase, ↓reduceIte, zero_ne_one, one_ne_zero, structMatrixToAlgStruct_000,
      structMatrixToAlgStruct_010, structMatrixToAlgStruct_101, structMatrixToAlgStruct_111,
      mscPaperA1_entries] at h00 h11
    have hv1 : v 1 = 0 := by linear_combination h00
    have hv0 : v 0 = 0 := by linear_combination h11
    ext i; fin_cases i <;> assumption
  · have hli : LinearIndependent K (blockColTraceShiftAug (badBase K) (badColVec K)).col := by
      rw [Fintype.linearIndependent_iff]
      intro v hv
      have h00 := congrFun hv (0, 0)
      have h10 := congrFun hv (1, 0)
      have h11 := congrFun hv (1, 1)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        Pi.zero_apply] at h00 h10 h11
      rw [Fin.sum_univ_succ, Fin.sum_univ_two] at h00 h10 h11
      simp only [blockColTraceShiftAug_zero, blockColTraceShiftAug_succ,
        blockColTraceShift_apply, hl0, hl1] at h00 h10 h11
      simp only [badColVec, badBase, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ↓reduceIte,
        zero_ne_one, one_ne_zero, false_and, and_false, and_self, structMatrixToAlgStruct_000,
        structMatrixToAlgStruct_010, structMatrixToAlgStruct_100, structMatrixToAlgStruct_110,
        structMatrixToAlgStruct_101, structMatrixToAlgStruct_111,
        mscPaperA1_entries] at h00 h10 h11
      have hv2 : v 2 = 0 := by linear_combination h00
      have hv1 : v 1 = 0 := by linear_combination h11
      have hv0 : v 0 = 0 := by linear_combination h10 - 3 * hv1
      intro i; fin_cases i <;> assumption
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]

/-- `simpleConstrSet K 3` is NOT a subset of `trivDerSet K 3` over any field `K`, refuting the
unmodified claim at `main.tex` L239 where `A₁.trace ≠ 0` was omitted. -/
theorem simpleConstrSet_three_not_subset_trivDerSet (K : Type*) [Field K] :
    ¬ (simpleConstrSet K 3 ⊆ trivDerSet K 3) := by
  intro hsub
  have hc := (mem_trivDerSet_iff).mp (hsub (badSimpleThree_mem K))
  rw [hasTrivDer_iff_forall_matrix_eq_zero] at hc
  let D : Matrix (Fin 3) (Fin 3) K := Matrix.of fun p q ↦ if p.val = 0 ∧ q.val = 2 then 1 else 0
  have hD : ∀ i : Fin 3, D * leftMulMat (badSimpleThree K) i =
      leftMulMat (badSimpleThree K) i * D +
        ∑ j : Fin 3, D j i • leftMulMat (badSimpleThree K) j := by
    intro i; ext p q
    fin_cases i <;> fin_cases p <;> fin_cases q <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_three, badSimpleThree_apply]
  have hD0 := congrFun (congrFun (hc D hD) 0) 2
  simp [D] at hD0

/-- `simpleConstrSet K 3` is NOT a subset of `trivAutSet K 3` over any field `K`, refuting the
unmodified claim at `main.tex` L239 where `A₁.trace ≠ 0` was omitted. -/
theorem simpleConstrSet_three_not_subset_trivAutSet (K : Type*) [Field K] :
    ¬ (simpleConstrSet K 3 ⊆ trivAutSet K 3) := by
  intro hsub
  have hc := (mem_trivAutSet_iff).mp (hsub (badSimpleThree_mem K))
  rw [hasTrivAut_iff_forall_matrix_eq_one] at hc
  let gMat : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun p q ↦ (if p = q then 1 else 0) + (if p.val = 0 ∧ q.val = 2 then 1 else 0)
  let gInv : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun p q ↦ (if p = q then 1 else 0) - (if p.val = 0 ∧ q.val = 2 then 1 else 0)
  let g : Matrix.GeneralLinearGroup (Fin 3) K :=
    { val := gMat
      inv := gInv
      val_inv := by
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [gMat, gInv, Matrix.mul_apply, Fin.sum_univ_three]
      inv_val := by
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [gMat, gInv, Matrix.mul_apply, Fin.sum_univ_three] }
  have hg : ∀ i : Fin 3, g.val * leftMulMat (badSimpleThree K) i =
      ∑ j : Fin 3, g.val j i • (leftMulMat (badSimpleThree K) j * g.val) := by
    intro i; ext p q
    fin_cases i <;> fin_cases p <;> fin_cases q <;>
      simp [g, gMat, Matrix.mul_apply, Fin.sum_univ_three, badSimpleThree_apply]
  have h1 := congrArg Units.val (hc g hg)
  rw [Units.val_one] at h1
  have hg02 := congrFun (congrFun h1 0) 2
  simp [g, gMat] at hg02

/-- `simpleConstrSet K 3` is NOT a subset of
`simpleSet K 3 ∩ trivDerSet K 3 ∩ trivAutSet K 3` over any field `K`. -/
theorem simpleConstrSet_three_not_subset_inter (K : Type*) [Field K] :
    ¬ (simpleConstrSet K 3 ⊆ simpleSet K 3 ∩ trivDerSet K 3 ∩ trivAutSet K 3) :=
  fun h ↦ simpleConstrSet_three_not_subset_trivDerSet K fun _ hc ↦ (h hc).1.2

end SeparationAndSimpleConstr

/-! ### 3. Propositions 3.3 and 6.1: Positive `n = 2` Proofs and `n ≥ 3` Refutations -/

section Prop33And61

private noncomputable def traceDetPoly (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2 × Fin 2 × Fin 2) K :=
  (MvPolynomial.X (0, 0, 0) + MvPolynomial.X (0, 1, 1)) *
      (MvPolynomial.X (0, 1, 0) + MvPolynomial.X (1, 1, 1)) -
    (MvPolynomial.X (1, 0, 0) + MvPolynomial.X (1, 1, 1)) *
      (MvPolynomial.X (0, 0, 0) + MvPolynomial.X (1, 0, 1))

private lemma aeval_traceDetPoly {K : Type*} [CommRing K] (c : AlgStruct K 2) :
    MvPolynomial.aeval c (traceDetPoly K) = (algStructToStructMatrix c).traceDet := by
  simp only [traceDetPoly, map_sub, map_mul, map_add, MvPolynomial.aeval_X,
    TwoDimAlgebra.StructMatrix.traceDet_def, TwoDimAlgebra.StructMatrix.leftTrace₁_def,
    TwoDimAlgebra.StructMatrix.leftTrace₂_def, TwoDimAlgebra.StructMatrix.rightTrace₁_def,
    TwoDimAlgebra.StructMatrix.rightTrace₂_def, algStructToStructMatrix_α₁,
    algStructToStructMatrix_α₂, algStructToStructMatrix_α₃, algStructToStructMatrix_β₂,
    algStructToStructMatrix_β₃, algStructToStructMatrix_β₄]

private lemma mem_orbitClosureGL_trivDerConstrSet_of_traceDet_ne_zero {K : Type*} [Field K]
    {c : AlgStruct K 2} (hdet : (algStructToStructMatrix c).traceDet ≠ 0) :
    c ∈ orbitClosureGL K 2 (trivDerConstrSet K 2) := by
  obtain ⟨α₁, α₂, α₄, β₁, g₂, hg₂⟩ :=
    TwoDimAlgebra.StructMatrix.exists_changeBasis_mscA1_of_traceDet_ne_zero
      (algStructToStructMatrix c) hdet
  have hmsc : TwoDimAlgebra.StructMatrix.mscA1 α₁ α₂ α₄ β₁ = mscPaperA1 α₁ α₂ α₄ β₁ := by
    ext <;> simp [TwoDimAlgebra.StructMatrix.mscA1_α₁, TwoDimAlgebra.StructMatrix.mscA1_α₂,
      TwoDimAlgebra.StructMatrix.mscA1_α₃, TwoDimAlgebra.StructMatrix.mscA1_α₄,
      TwoDimAlgebra.StructMatrix.mscA1_β₁, TwoDimAlgebra.StructMatrix.mscA1_β₂,
      TwoDimAlgebra.StructMatrix.mscA1_β₃, TwoDimAlgebra.StructMatrix.mscA1_β₄,
      mscPaperA1_entries] <;> ring
  let a : AlgStruct K 2 := structMatrixToAlgStruct (mscPaperA1 α₁ α₂ α₄ β₁)
  have ha_mem : a ∈ trivDerConstrSet K 2 := by
    rw [trivDerConstrSet_two]
    exact ⟨α₁, α₂, α₄, β₁, rfl⟩
  have heq : (algStructToStructMatrix c).changeBasis g₂ = mscPaperA1 α₁ α₂ α₄ β₁ :=
    hg₂.trans hmsc
  let e₁ : (algStructToStructMatrix c).Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg :=
    heq ▸ (algStructToStructMatrix c).changeBasisAlgEquiv g₂
  have hiso : Isomorphic a c := by
    rw [← structMatrixToAlgStruct_algStructToStructMatrix c, isomorphic_iff_nonempty_algEquiv]
    exact ⟨(structMatrixAlgEquiv (mscPaperA1 α₁ α₂ α₄ β₁)).trans
      (e₁.symm.trans (structMatrixAlgEquiv (algStructToStructMatrix c)).symm)⟩
  rcases mem_orbit_iff.mp hiso with ⟨g, hg⟩
  rw [mem_orbitClosureGL_iff]
  exact ⟨a, ha_mem, g, hg⟩

/-- Over any infinite field `K`, `orbitClosureGL K 2 (trivDerConstrSet K 2)` is Zariski-dense
in `AlgStruct K 2`. -/
theorem prop_3_3_dim_two_of_infinite (K : Type*) [Field K] [Infinite K] :
    @Dense _ (zariskiTopology K 2) (orbitClosureGL K 2 (trivDerConstrSet K 2)) := by
  let _ : TopologicalSpace (AlgStruct K 2) := zariskiTopology K 2
  let U : Set (AlgStruct K 2) := {c | MvPolynomial.aeval c (traceDetPoly K) ≠ 0}
  have hopen := isOpen_aeval_ne_zero (traceDetPoly K)
  have hne : U.Nonempty := by
    refine ⟨structMatrixToAlgStruct (mscPaperA1 0 0 0 0), ?_⟩
    rw [Set.mem_ofPred_eq, aeval_traceDetPoly, algStructToStructMatrix_structMatrixToAlgStruct]
    simp [TwoDimAlgebra.StructMatrix.traceDet_def, TwoDimAlgebra.StructMatrix.leftTrace₁_def,
      TwoDimAlgebra.StructMatrix.leftTrace₂_def, TwoDimAlgebra.StructMatrix.rightTrace₁_def,
      TwoDimAlgebra.StructMatrix.rightTrace₂_def, mscPaperA1_entries]
  have hsub : U ⊆ orbitClosureGL K 2 (trivDerConstrSet K 2) := fun c hc ↦
    mem_orbitClosureGL_trivDerConstrSet_of_traceDet_ne_zero (aeval_traceDetPoly c ▸ hc)
  exact (dense_zariskiTopology_of_isOpen_nonempty hopen hne).mono hsub

/-- **Proposition 3.3 (`n = 2`)**: Over any algebraically closed field `K`, the `GL₂(K)`-orbit
saturation of `trivDerConstrSet K 2` is Zariski-dense in `AlgStruct K 2`. -/
theorem prop_3_3_dim_two (K : Type*) [Field K] [IsAlgClosed K] :
    @Dense _ (zariskiTopology K 2) (orbitClosureGL K 2 (trivDerConstrSet K 2)) :=
  prop_3_3_dim_two_of_infinite K

/-- Over any algebraically closed field `K`, the Zariski closure of
`orbitClosureGL K 2 (trivDerConstrSet K 2)` equals `Set.univ`. -/
theorem prop_3_3_dim_two_zariskiClosure_eq_univ (K : Type*) [Field K] [IsAlgClosed K] :
    MvPolynomial.zariskiClosure K (orbitClosureGL K 2 (trivDerConstrSet K 2)) = Set.univ := by
  rw [← closure_zariskiTopology_eq]
  exact (@dense_iff_closure_eq _ (zariskiTopology K 2) _).mp (prop_3_3_dim_two K)

private noncomputable def simpleOpenPoly (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2 × Fin 2 × Fin 2) K :=
  traceDetPoly K * (MvPolynomial.X (1, 0, 0) - MvPolynomial.X (0, 1, 0)) *
    ((MvPolynomial.X (1, 0, 1) - MvPolynomial.X (0, 1, 1)) ^ 2 * MvPolynomial.X (0, 1, 0) +
      (MvPolynomial.X (1, 0, 1) - MvPolynomial.X (0, 1, 1)) *
        (MvPolynomial.X (1, 0, 0) - MvPolynomial.X (0, 1, 0)) *
        (MvPolynomial.X (0, 0, 0) - MvPolynomial.X (0, 1, 1)) -
      (MvPolynomial.X (1, 0, 0) - MvPolynomial.X (0, 1, 0)) ^ 2 * MvPolynomial.X (0, 0, 1))

/-- Over any infinite field `K`, `orbitClosureGL K 2 (simpleConstrSet K 2)` is Zariski-dense
in `AlgStruct K 2`. -/
theorem prop_6_1_dim_two_of_infinite (K : Type*) [Field K] [Infinite K] :
    @Dense _ (zariskiTopology K 2) (orbitClosureGL K 2 (simpleConstrSet K 2)) := by
  let _ : TopologicalSpace (AlgStruct K 2) := zariskiTopology K 2
  let U : Set (AlgStruct K 2) := {c | MvPolynomial.aeval c (simpleOpenPoly K) ≠ 0}
  have hopen := isOpen_aeval_ne_zero (simpleOpenPoly K)
  have hne : U.Nonempty := by
    refine ⟨structMatrixToAlgStruct (mscPaperA1 0 0 1 1), ?_⟩
    dsimp only [U]
    simp only [Set.mem_ofPred_eq, simpleOpenPoly, map_mul, map_sub, map_add, map_pow,
      MvPolynomial.aeval_X, aeval_traceDetPoly, algStructToStructMatrix_structMatrixToAlgStruct,
      structMatrixToAlgStruct_000, structMatrixToAlgStruct_010, structMatrixToAlgStruct_100,
      structMatrixToAlgStruct_001, structMatrixToAlgStruct_011, structMatrixToAlgStruct_101,
      mscPaperA1_entries]
    norm_num [TwoDimAlgebra.StructMatrix.traceDet_def, TwoDimAlgebra.StructMatrix.leftTrace₁_def,
      TwoDimAlgebra.StructMatrix.leftTrace₂_def, TwoDimAlgebra.StructMatrix.rightTrace₁_def,
      TwoDimAlgebra.StructMatrix.rightTrace₂_def]
  have hsub : U ⊆ orbitClosureGL K 2 (simpleConstrSet K 2) := by
    intro c hc
    rw [Set.mem_ofPred_eq, simpleOpenPoly, map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff]
      at hc
    rcases hc with ⟨⟨hdet, hα⟩, hres⟩
    rw [aeval_traceDetPoly] at hdet
    obtain ⟨a, ha_mem, g, hg⟩ :=
      (mem_orbitClosureGL_iff).mp (mem_orbitClosureGL_trivDerConstrSet_of_traceDet_ne_zero hdet)
    have ha_der : HasTrivDer K a.Alg :=
      (mem_trivDerSet_iff).mp (trivDerConstrSet_subset_trivDerSet (by omega) ha_mem)
    have ha_aut : HasTrivAut K a.Alg := by
      rw [← trivAutConstrSet_eq_trivDerConstrSet K (by omega)] at ha_mem
      exact (mem_trivAutSet_iff).mp (trivAutConstrSet_subset_trivAutSet K (by omega) ha_mem)
    let e : a.Alg ≃ₙₐ[K] c.Alg := hg ▸ conjActionAlgEquiv g a
    have hc_simp : NonAssocAlgebra.IsSimple K c.Alg := by
      have hc_eq : c = structMatrixToAlgStruct (algStructToStructMatrix c) :=
        (structMatrixToAlgStruct_algStructToStructMatrix c).symm
      rw [hc_eq, NonAssocAlgebra.isSimple_congr (structMatrixAlgEquiv (algStructToStructMatrix c)),
        TwoDimAlgebra.StructMatrix.isSimple_alg_iff]
      refine Or.inr (Or.inr (Or.inl ⟨?_, Or.inl ?_⟩))
      · rw [algStructToStructMatrix_α₂, algStructToStructMatrix_α₃]
        simp only [map_sub, MvPolynomial.aeval_X] at hα
        exact fun heq ↦ hα (sub_eq_zero.mpr heq.symm)
      · simpa only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
          algStructToStructMatrix_α₁, algStructToStructMatrix_α₂, algStructToStructMatrix_α₃,
          algStructToStructMatrix_β₁, algStructToStructMatrix_β₂, algStructToStructMatrix_β₃]
          using hres
    exact (mem_orbitClosureGL_iff).mpr ⟨c, simpleConstrSet_two K ▸
      ⟨hc_simp, (hasTrivDer_congr e).mp ha_der, (hasTrivAut_congr e).mp ha_aut⟩,
      1, conjAction_one c⟩
  exact (dense_zariskiTopology_of_isOpen_nonempty hopen hne).mono hsub

/-- **Proposition 6.1 (`n = 2`)**: Over any algebraically closed field `K`, the `GL₂(K)`-orbit
saturation of `simpleConstrSet K 2` is Zariski-dense in `AlgStruct K 2`. -/
theorem prop_6_1_dim_two (K : Type*) [Field K] [IsAlgClosed K] :
    @Dense _ (zariskiTopology K 2) (orbitClosureGL K 2 (simpleConstrSet K 2)) :=
  prop_6_1_dim_two_of_infinite K

/-- Over any algebraically closed field `K`, the Zariski closure of
`orbitClosureGL K 2 (simpleConstrSet K 2)` equals `Set.univ`. -/
theorem prop_6_1_dim_two_zariskiClosure_eq_univ (K : Type*) [Field K] [IsAlgClosed K] :
    MvPolynomial.zariskiClosure K (orbitClosureGL K 2 (simpleConstrSet K 2)) = Set.univ := by
  rw [← closure_zariskiTopology_eq]
  exact (@dense_iff_closure_eq _ (zariskiTopology K 2) _).mp (prop_6_1_dim_two K)

/-- Degree-4 `GL_n`-invariant polynomial
`∑ k, τ_k * (τ_1^2 X_{0,0}^k - τ_1 τ_0 X_{0,1}^k - τ_0 τ_1 X_{1,0}^k + τ_0^2 X_{1,1}^k)`
measuring whether `ker(τ)` fails to be a subalgebra (`n ≥ 2`). Vanishes identically on
`orbitClosureGL K n (extendStructMatrix ...)` for all `n ≥ 3`. -/
noncomputable def traceSubalgDefectPoly (K : Type*) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin n × Fin n × Fin n) K :=
  if hn : 2 ≤ n then
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let τ (i : Fin n) : MvPolynomial (Fin n × Fin n × Fin n) K :=
      ∑ r : Fin n, MvPolynomial.X (i, r, r)
    ∑ k : Fin n, τ k *
      (τ i1 ^ 2 * MvPolynomial.X (i0, i0, k) -
        τ i1 * τ i0 * MvPolynomial.X (i0, i1, k) -
        τ i0 * τ i1 * MvPolynomial.X (i1, i0, k) +
        τ i0 ^ 2 * MvPolynomial.X (i1, i1, k))
  else 0

theorem traceSubalgDefectPoly_def (K : Type*) [CommRing K] (n : ℕ) :
    traceSubalgDefectPoly K n =
      if hn : 2 ≤ n then
        let i0 : Fin n := ⟨0, by omega⟩
        let i1 : Fin n := ⟨1, by omega⟩
        let τ (i : Fin n) : MvPolynomial (Fin n × Fin n × Fin n) K :=
          ∑ r : Fin n, MvPolynomial.X (i, r, r)
        ∑ k : Fin n, τ k *
          (τ i1 ^ 2 * MvPolynomial.X (i0, i0, k) -
            τ i1 * τ i0 * MvPolynomial.X (i0, i1, k) -
            τ i0 * τ i1 * MvPolynomial.X (i1, i0, k) +
            τ i0 ^ 2 * MvPolynomial.X (i1, i1, k))
      else 0 :=
  (rfl)

/-- Explicit algebra tensor `B₀` (`B₀(0,0,0) = 1`, `B₀(1,1,0) = 1`, else `0`) witnessing the
nonvanishing of `traceSubalgDefectPoly K n` for `2 ≤ n`. -/
def traceSubalgDefectWitness (R : Type*) [CommRing R] (n : ℕ) : AlgStruct R n :=
  fun ⟨i, j, k⟩ ↦
    if (i.val = 0 ∧ j.val = 0 ∧ k.val = 0) ∨ (i.val = 1 ∧ j.val = 1 ∧ k.val = 0) then 1 else 0

theorem traceSubalgDefectWitness_def (R : Type*) [CommRing R] (n : ℕ) :
    traceSubalgDefectWitness R n = fun ⟨i, j, k⟩ ↦
      if (i.val = 0 ∧ j.val = 0 ∧ k.val = 0) ∨ (i.val = 1 ∧ j.val = 1 ∧ k.val = 0) then 1 else 0 :=
  (rfl)

@[simp] theorem traceSubalgDefectWitness_apply (R : Type*) [CommRing R] (n : ℕ) (i j k : Fin n) :
    traceSubalgDefectWitness R n (i, j, k) =
      if (i.val = 0 ∧ j.val = 0 ∧ k.val = 0) ∨ (i.val = 1 ∧ j.val = 1 ∧ k.val = 0)
      then 1 else 0 :=
  (rfl)

/-- For `2 ≤ n`, evaluating `traceSubalgDefectPoly K n` at `b` equals
`∑ k, leftMulTrace b k * b.toBilinMap u u k`, where `u = τ₁(b) e₀ - τ₀(b) e₁`. -/
theorem aeval_traceSubalgDefectPoly {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (b : AlgStruct K n) :
    MvPolynomial.aeval b (traceSubalgDefectPoly K n) =
      ∑ k : Fin n, leftMulTrace b k *
        b.toBilinMap
          (fun r ↦ if r.val = 0 then leftMulTrace b ⟨1, by omega⟩
            else if r.val = 1 then -leftMulTrace b ⟨0, by omega⟩ else 0)
          (fun r ↦ if r.val = 0 then leftMulTrace b ⟨1, by omega⟩
            else if r.val = 1 then -leftMulTrace b ⟨0, by omega⟩ else 0) k := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let u : Fin n → K := fun r ↦
    if r.val = 0 then leftMulTrace b i1 else if r.val = 1 then -leftMulTrace b i0 else 0
  have hu_of_ne {r : Fin n} (hr0 : r ≠ i0) (hr1 : r ≠ i1) : u r = 0 := by
    simp [u, show r.val ≠ 0 from fun h ↦ hr0 (Fin.ext h),
      show r.val ≠ 1 from fun h ↦ hr1 (Fin.ext h)]
  have hsum2 (f : Fin n → K) (hf : ∀ r : Fin n, r ≠ i0 → r ≠ i1 → f r = 0) :
      ∑ r : Fin n, f r = f i0 + f i1 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n))) (fun r _ hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact hf r hr.1 hr.2),
      Finset.sum_pair h01]
  have hu_sum (k : Fin n) :
      b.toBilinMap u u k =
        leftMulTrace b i1 ^ 2 * b (i0, i0, k) -
          leftMulTrace b i1 * leftMulTrace b i0 * b (i0, i1, k) -
          leftMulTrace b i0 * leftMulTrace b i1 * b (i1, i0, k) +
          leftMulTrace b i0 ^ 2 * b (i1, i1, k) := by
    rw [AlgStruct.toBilinMap_apply]
    rw [hsum2 (fun a ↦ ∑ j : Fin n, u a * u j * b (a, j, k))
      (fun a ha0 ha1 ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hu_of_ne ha0 ha1])]
    rw [hsum2 (fun j ↦ u i0 * u j * b (i0, j, k)) (fun j hj0 hj1 ↦ by simp [hu_of_ne hj0 hj1]),
      hsum2 (fun j ↦ u i1 * u j * b (i1, j, k)) (fun j hj0 hj1 ↦ by simp [hu_of_ne hj0 hj1])]
    simp only [u, i0, i1, ↓reduceIte, one_ne_zero]
    ring
  rw [traceSubalgDefectPoly_def]
  simp only [hn, ↓reduceDIte, map_sum, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X]
  simp only [← leftMulTrace_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hu_sum k]

/-- If the `0`-complement `{v | v 0 = 0}` is closed under multiplication in `c` and
`leftMulTrace c i = 0` for all `i ≠ 0`, then `traceSubalgDefectPoly` vanishes on every
`conjAction g c`. -/
theorem aeval_traceSubalgDefectPoly_conjAction_eq_zero {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Matrix.GeneralLinearGroup (Fin n) K) {c : AlgStruct K n}
    (htr : ∀ i : Fin n, i.val ≠ 0 → leftMulTrace c i = 0)
    (hsub : ∀ i j : Fin n, i.val ≠ 0 → j.val ≠ 0 → c (i, j, ⟨0, by omega⟩) = 0) :
    MvPolynomial.aeval (conjAction g c) (traceSubalgDefectPoly K n) = 0 := by
  let b := conjAction g c
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let u : Fin n → K := fun r ↦
    if r.val = 0 then leftMulTrace b i1 else if r.val = 1 then -leftMulTrace b i0 else 0
  rw [aeval_traceSubalgDefectPoly hn b]
  have htr_b (k : Fin n) : leftMulTrace b k = ∑ i : Fin n, (g⁻¹).val i k * leftMulTrace c i := by
    rw [leftMulTrace_def, leftMulMat_conjAction g c k, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show (g⁻¹).val * g.val = 1 from g.inv_mul, Matrix.one_mul, ← leftMulTrace_def]
  have hu_orth : ∑ k : Fin n, leftMulTrace b k * u k = 0 := by
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n))) (fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [u, show k.val ≠ 0 from fun h ↦ hk.1 (Fin.ext h),
        show k.val ≠ 1 from fun h ↦ hk.2 (Fin.ext h)]), Finset.sum_pair h01]
    simp only [u, i0, i1, ↓reduceIte, one_ne_zero]
    ring
  let v : Fin n → K := (g⁻¹).val *ᵥ u
  have hv_orth : leftMulTrace c i0 * v i0 = 0 := by
    calc leftMulTrace c i0 * v i0
        = ∑ i : Fin n, leftMulTrace c i * v i := by
          rw [Finset.sum_eq_single i0]
          · intro i _ hi; rw [htr i (fun h ↦ hi (Fin.ext h)), zero_mul]
          · exact fun h ↦ absurd (Finset.mem_univ i0) h
      _ = ∑ k : Fin n, leftMulTrace b k * u k := by
          simp_rw [v, Matrix.mulVec, dotProduct, Finset.mul_sum, htr_b]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := hu_orth
  have hmain :
      (∑ k : Fin n, leftMulTrace b k * b.toBilinMap u u k) =
        leftMulTrace c i0 * c.toBilinMap v v i0 := by
    have hbil : b.toBilinMap u u = g.val *ᵥ c.toBilinMap v v := by simp [b, v]
    rw [hbil]
    calc ∑ k : Fin n, leftMulTrace b k * (g.val *ᵥ c.toBilinMap v v) k
        = ∑ i : Fin n, leftMulTrace c i *
            ∑ r : Fin n, (∑ k : Fin n, (g⁻¹).val i k * g.val k r) * c.toBilinMap v v r := by
          simp_rw [htr_b, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i : Fin n, leftMulTrace c i * c.toBilinMap v v i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hid (r : Fin n) :
              (∑ k : Fin n, (g⁻¹).val i k * g.val k r) = if i = r then 1 else 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun g.inv_mul i) r
          simp_rw [hid, ite_mul, one_mul, zero_mul]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = leftMulTrace c i0 * c.toBilinMap v v i0 := by
          rw [Finset.sum_eq_single i0]
          · intro i _ hi; rw [htr i (fun h ↦ hi (Fin.ext h)), zero_mul]
          · exact fun h ↦ absurd (Finset.mem_univ i0) h
  rw [hmain]
  rcases mul_eq_zero.mp hv_orth with htr0 | hv0
  · rw [htr0, zero_mul]
  · have hbil0 : c.toBilinMap v v i0 = 0 := by
      rw [AlgStruct.toBilinMap_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : i = i0
      · simp [hi, hv0]
      · by_cases hj : j = i0
        · simp [hj, hv0]
        · rw [hsub i j (fun h ↦ hi (Fin.ext h)) (fun h ↦ hj (Fin.ext h)), mul_zero]
    rw [hbil0, mul_zero]

/-- For every `2 ≤ n`, `traceSubalgDefectPoly K n` evaluates to `1 ≠ 0` at `traceSubalgDefectWitness
K n`. -/
theorem aeval_traceSubalgDefectPoly_witness {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial.aeval (traceSubalgDefectWitness K n) (traceSubalgDefectPoly K n) = 1 := by
  let B₀ := traceSubalgDefectWitness K n
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have htr (i : Fin n) : leftMulTrace B₀ i = if i = i0 then 1 else 0 := by
    rw [leftMulTrace_eq_sum]
    have hterm (r : Fin n) : B₀ (i, r, r) = if i = i0 ∧ r = i0 then 1 else 0 := by
      by_cases hir : i = i0 ∧ r = i0
      · rcases hir with ⟨rfl, rfl⟩; simp [B₀, i0]
      · simp only [B₀, traceSubalgDefectWitness_apply, hir, ↓reduceIte, ite_eq_right_iff]
        rintro (⟨h1, h2, _⟩ | ⟨_, h2, h3⟩)
        · exact absurd ⟨Fin.ext h1, Fin.ext h2⟩ hir
        · omega
    simp_rw [hterm]
    by_cases hi : i = i0
    · subst hi; simp only [↓reduceIte, true_and, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hi, ↓reduceIte, false_and, Finset.sum_const_zero]
  rw [aeval_traceSubalgDefectPoly hn B₀]
  let u : Fin n → K := fun r ↦
    if r.val = 0 then leftMulTrace B₀ i1 else if r.val = 1 then -leftMulTrace B₀ i0 else 0
  have hu (r : Fin n) : u r = if r = i1 then -1 else 0 := by
    by_cases hr0 : r.val = 0
    · have hne : r ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i1] at this; omega
      simp only [u, hr0, ↓reduceIte, hne, htr i1]
      simp [show i1 ≠ i0 from fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this]
    · by_cases hr1 : r.val = 1
      · have hreq : r = i1 := Fin.ext hr1
        subst hreq
        simp only [u, hr1, ↓reduceIte, htr i0]
        simp
      · have hne : r ≠ i1 := fun h ↦ hr1 (congrArg Fin.val h)
        simp only [u, hr0, ↓reduceIte, hr1, hne]
  have hbil : B₀.toBilinMap u u i0 = 1 := by
    rw [AlgStruct.toBilinMap_apply]
    simp_rw [hu]
    rw [Finset.sum_eq_single i1]
    · rw [Finset.sum_eq_single i1]
      · simp [B₀, i0, i1]
      · intro j _ hj; simp [hj]
      · exact fun h ↦ absurd (Finset.mem_univ i1) h
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · exact fun h ↦ absurd (Finset.mem_univ i1) h
  have hterm (k : Fin n) :
      leftMulTrace B₀ k * B₀.toBilinMap u u k = if k = i0 then 1 else 0 := by
    by_cases hk : k = i0
    · subst hk; rw [htr i0, hbil]; simp
    · rw [htr k]; simp [hk]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma aeval_traceSubalgDefectPoly_conjAction_extend_eq_zero
    {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (g : Matrix.GeneralLinearGroup (Fin (m + 1)) K)
    (c' : AlgStruct K m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (colVec : Fin m → Fin m → K) :
    MvPolynomial.aeval (conjAction g (extendStructMatrix c' A₁ colVec))
      (traceSubalgDefectPoly K (m + 1)) = 0 := by
  refine aeval_traceSubalgDefectPoly_conjAction_eq_zero (by omega) g ?_ ?_
  · intro i hi
    cases i using Fin.cases with
    | zero => exact absurd rfl hi
    | succ i' =>
      rw [leftMulTrace_eq_sum, Fin.sum_univ_succ, extendStructMatrix_succ_zero_zero]
      simp [leftMulTrace_eq_sum]
  · intro i j hi hj
    cases i using Fin.cases with
    | zero => exact absurd rfl hi
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hj
      | succ j' => exact extendStructMatrix_succ_succ_zero c' A₁ colVec i' j'

private lemma not_dense_of_aeval_defect_zero {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {T : Set (AlgStruct K n)}
    (hT : ∀ b ∈ T, MvPolynomial.aeval b (traceSubalgDefectPoly K n) = 0) :
    ¬ @Dense _ (zariskiTopology K n) T := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  intro hdense
  have hsub : T ⊆ MvPolynomial.zeroLocus K (Ideal.span {traceSubalgDefectPoly K n}) :=
    fun b hb ↦ MvPolynomial.mem_zeroLocus_iff.mpr fun q hq ↦ by
      rcases Ideal.mem_span_singleton.mp hq with ⟨r, rfl⟩
      rw [map_mul, hT b hb, zero_mul]
  have huniv : Set.univ ⊆ MvPolynomial.zeroLocus K (Ideal.span {traceSubalgDefectPoly K n}) :=
    hdense.closure_eq ▸
      closure_minimal hsub (isClosed_zariskiTopology_iff.mpr (isZariskiClosed_zeroLocus _))
  have hw := MvPolynomial.mem_zeroLocus_iff.mp
    (huniv (Set.mem_univ (traceSubalgDefectWitness K n)))
    (traceSubalgDefectPoly K n) (Ideal.subset_span rfl)
  exact one_ne_zero ((aeval_traceSubalgDefectPoly_witness hn).symm.trans hw)

/-- **Proposition 3.3 refuted for `n ≥ 3`**: over every field `K` and for every `n ≥ 3`,
`orbitClosureGL K n (trivDerConstrSet K n)` is NOT Zariski-dense in `AlgStruct K n`. -/
theorem prop_3_3_refuted (K : Type*) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    ¬ @Dense _ (zariskiTopology K n) (orbitClosureGL K n (trivDerConstrSet K n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 2 ≤ m := by omega
  refine not_dense_of_aeval_defect_zero (by omega) fun b hb ↦ ?_
  rw [mem_orbitClosureGL_iff] at hb
  rcases hb with ⟨a, ha, g, rfl⟩
  rw [trivDerConstrSet_succ hm] at ha
  rcases ha with ⟨c', A₁, colVec, _, _, _, rfl⟩
  exact aeval_traceSubalgDefectPoly_conjAction_extend_eq_zero hm g c' A₁ colVec

/-- For every field `K` and `n ≥ 3`, the Zariski closure of
`orbitClosureGL K n (trivDerConstrSet K n)` does not equal `Set.univ`. -/
theorem prop_3_3_refuted_zariskiClosure (K : Type*) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    MvPolynomial.zariskiClosure K (orbitClosureGL K n (trivDerConstrSet K n)) ≠ Set.univ :=
  fun h ↦ prop_3_3_refuted K n hn
    ((@dense_iff_closure_eq _ (zariskiTopology K n) _).mpr
      ((closure_zariskiTopology_eq _).trans h))

/-- **Proposition 6.1 refuted for `n ≥ 3`**: over every field `K` and for every `n ≥ 3`,
`orbitClosureGL K n (simpleConstrSet K n)` is NOT Zariski-dense in `AlgStruct K n`. -/
theorem prop_6_1_refuted (K : Type*) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    ¬ @Dense _ (zariskiTopology K n) (orbitClosureGL K n (simpleConstrSet K n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 2 ≤ m := by omega
  refine not_dense_of_aeval_defect_zero (by omega) fun b hb ↦ ?_
  rw [mem_orbitClosureGL_iff] at hb
  rcases hb with ⟨a, ha, g, rfl⟩
  rw [simpleConstrSet_succ hm] at ha
  rcases ha with ⟨c', A₁, colVec, _, _, _, _, rfl⟩
  exact aeval_traceSubalgDefectPoly_conjAction_extend_eq_zero hm g c' A₁ colVec

/-- For every field `K` and `n ≥ 3`, the Zariski closure of
`orbitClosureGL K n (simpleConstrSet K n)` does not equal `Set.univ`. -/
theorem prop_6_1_refuted_zariskiClosure (K : Type*) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    MvPolynomial.zariskiClosure K (orbitClosureGL K n (simpleConstrSet K n)) ≠ Set.univ :=
  fun h ↦ prop_6_1_refuted K n hn
    ((@dense_iff_closure_eq _ (zariskiTopology K n) _).mpr
      ((closure_zariskiTopology_eq _).trans h))

/-- Non-vacuity witness for the standing hypotheses of the Proposition 3.3 and 6.1 refutations:
`AlgebraicClosure ℚ` is an algebraically closed field and `3 ≤ 3`. -/
theorem zariski_dim_three_algClosed_witness :
    IsAlgClosed (AlgebraicClosure ℚ) ∧ 3 ≤ 3 ∧
      ¬ @Dense _ (zariskiTopology (AlgebraicClosure ℚ) 3)
        (orbitClosureGL (AlgebraicClosure ℚ) 3 (trivDerConstrSet (AlgebraicClosure ℚ) 3)) ∧
      ¬ @Dense _ (zariskiTopology (AlgebraicClosure ℚ) 3)
        (orbitClosureGL (AlgebraicClosure ℚ) 3 (simpleConstrSet (AlgebraicClosure ℚ) 3)) :=
  ⟨inferInstance, le_rfl, prop_3_3_refuted (AlgebraicClosure ℚ) 3 le_rfl,
    prop_6_1_refuted (AlgebraicClosure ℚ) 3 le_rfl⟩

end Prop33And61

end Papers.arxiv_2403_15104
