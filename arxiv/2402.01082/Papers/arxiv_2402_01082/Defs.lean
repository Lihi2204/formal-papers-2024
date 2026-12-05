module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Stevens, Emily Wenger, Cathy Li,
   Niklas Nolte, Eshika Saxena, François Charton, Kristin Lauter, "Salsa Fresca: Angular
   Embeddings and Pre-Training for ML Attacks on Learning With Errors", arXiv:2402.01082,
   https://arxiv.org/abs/2402.01082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Salsa Fresca (`arXiv:2402.01082`)

This module defines the mathematical objects appearing in *Salsa Fresca: Angular Embeddings and
Pre-Training for ML Attacks on Learning With Errors* (`arXiv:2402.01082`) on canonical `Mathlib`
and `CslibFrontier` carriers:

- **LWE samples and sparse secrets** (`main.tex:146-158`, Eq. `(1)`): linear relations
  `b = A *ᵥ s + e` over `ZMod q`, bridged directly to `Cslib.Crypto.LWE.publicMatrix` and
  `Cslib.Crypto.LWE.augmentedMatrix`, together with binary/ternary secret predicates and Mathlib's
  `hammingNorm` for secret Hamming weight `h`.
- **Lattice-reduction preprocessing** (`main.tex:247-255`): the `(n + m) × (m + n)` integer block
  matrix `Λ = [[0, q I_n], [ω I_m, A]]` and row-wise standard-deviation reduction ratio `ρ`.
- **Angular embedding and `L₂` loss** (`main.tex:430-435`): the unit-circle map
  `a ↦ (sin (2π a / q), cos (2π a / q))` in `EuclideanSpace ℝ (Fin 2)`, its linear projection into
  `EuclideanSpace ℝ (Fin d)`, cyclic Lee distance via `ZMod.valMinAbs`, and `L₂` loss.
- **NoMod wrap-around metric and experimental moduli** (`main.tex:283, 743, 1116`): the centered
  residual `x = ∑ (aᵢ).valMinAbs * sᵢ - b.valMinAbs`, the integer no-wrap predicate
  `2 * |x| < q`, and the three prime moduli from Appendix B.

All definitions and theorems live under `namespace Papers.arxiv_2402_01082` and use standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2402_01082

open scoped Matrix

/-! ## LWE Samples and Sparse Secrets (§1, `main.tex:146-158`, Eq. `(1)`) -/

/-- The LWE output vector `b = A *ᵥ s + e` over `ZMod q` (Section 1, Eq. `(1)`,
`main.tex:152-155`). -/
def lweSample {m n q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin m → ZMod q) : Fin m → ZMod q :=
  A *ᵥ s + e

/-- Vector-level expansion of `lweSample` as `A *ᵥ s + e`. -/
theorem lweSample_eq_mulVec_add {m n q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin m → ZMod q) :
    lweSample A s e = A *ᵥ s + e := by
  rfl

/-- Entrywise evaluation of `lweSample`. -/
theorem lweSample_apply {m n q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin m → ZMod q) (i : Fin m) :
    lweSample A s e i = dotProduct (A i) s + e i := by
  rfl

/-- Connection between `lweSample` and `Cslib.Crypto.LWE.publicMatrix`: the zeroth column of
`Cslib.Crypto.LWE.publicMatrix A s e` is `lweSample A s e`. -/
theorem lweSample_eq_publicMatrix_col0 {m n q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin m → ZMod q) (i : Fin m) :
    Cslib.Crypto.LWE.publicMatrix A s e i 0 = lweSample A s e i := by
  rfl

/-- Connection between `lweSample` and `Cslib.Crypto.LWE.augmentedMatrix`. -/
theorem publicMatrix_eq_augmentedMatrix_lweSample {m n q : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin m → ZMod q) :
    Cslib.Crypto.LWE.publicMatrix A s e =
      Cslib.Crypto.LWE.augmentedMatrix A (lweSample A s e) := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) j <;> rfl

/-- A secret vector `s : Fin n → ZMod q` is binary when every entry lies in `{0, 1}`
(Section 1, `main.tex:158`). -/
def IsBinarySecret {n q : ℕ} (s : Fin n → ZMod q) : Prop :=
  ∀ i : Fin n, s i = 0 ∨ s i = 1

/-- Characterization of `IsBinarySecret`. -/
theorem isBinarySecret_iff {n q : ℕ} {s : Fin n → ZMod q} :
    IsBinarySecret s ↔ ∀ i : Fin n, s i = 0 ∨ s i = 1 := by
  rfl

/-- A secret vector `s : Fin n → ZMod q` is ternary when every entry lies in `{-1, 0, 1}`
(Section 1, `main.tex:158`). -/
def IsTernarySecret {n q : ℕ} (s : Fin n → ZMod q) : Prop :=
  ∀ i : Fin n, s i = 0 ∨ s i = 1 ∨ s i = -1

/-- Characterization of `IsTernarySecret`. -/
theorem isTernarySecret_iff {n q : ℕ} {s : Fin n → ZMod q} :
    IsTernarySecret s ↔ ∀ i : Fin n, s i = 0 ∨ s i = 1 ∨ s i = -1 := by
  rfl

/-- Every binary secret is ternary. -/
theorem IsBinarySecret.isTernarySecret {n q : ℕ} {s : Fin n → ZMod q}
    (hs : IsBinarySecret s) : IsTernarySecret s := by
  intro i
  exact (hs i).imp_right Or.inl

/-- Support of a secret vector `s : Fin n → ZMod q` (indices with nonzero entry). -/
noncomputable def secretSupport {n q : ℕ} (s : Fin n → ZMod q) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ s i ≠ 0

/-- Membership characterization for `secretSupport`. -/
@[simp]
theorem mem_secretSupport {n q : ℕ} {s : Fin n → ZMod q} {i : Fin n} :
    i ∈ secretSupport s ↔ s i ≠ 0 := by
  classical
  simp [secretSupport]

/-- The cardinality of `secretSupport s` equals Mathlib's `hammingNorm s`. -/
theorem card_secretSupport_eq_hammingNorm {n q : ℕ} (s : Fin n → ZMod q) :
    (secretSupport s).card = hammingNorm s := by
  classical
  simp [secretSupport, hammingNorm]

/-! ## Lattice-Reduction Preprocessing Matrix and Reduction Ratio (§2.1, `main.tex:247-255`) -/

/-- The `(n + m) × (m + n)` integer lattice-reduction block matrix
`Λ = [[0, q · I_n], [ω · I_m, A]]` (Section 2.1, `main.tex:247-251`). -/
def reductionLatticeMatrix {m n : ℕ} (q ω : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin n ⊕ Fin m) (Fin m ⊕ Fin n) ℤ :=
  Matrix.fromBlocks (0 : Matrix (Fin n) (Fin m) ℤ) (q • (1 : Matrix (Fin n) (Fin n) ℤ))
    (ω • (1 : Matrix (Fin m) (Fin m) ℤ)) A

/-- Block-matrix formula for `reductionLatticeMatrix`. -/
theorem reductionLatticeMatrix_eq_fromBlocks {m n : ℕ} (q ω : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    reductionLatticeMatrix q ω A =
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin m) ℤ) (q • (1 : Matrix (Fin n) (Fin n) ℤ))
        (ω • (1 : Matrix (Fin m) (Fin m) ℤ)) A := by
  rfl

/-- Top-left block of `reductionLatticeMatrix` is zero. -/
@[simp]
theorem reductionLatticeMatrix_inl_inl {m n : ℕ} (q ω : ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin n) (j : Fin m) :
    reductionLatticeMatrix q ω A (Sum.inl i) (Sum.inl j) = 0 := by
  rfl

/-- Top-right block of `reductionLatticeMatrix` is `q • I_n`. -/
@[simp]
theorem reductionLatticeMatrix_inl_inr {m n : ℕ} (q ω : ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (i j : Fin n) :
    reductionLatticeMatrix q ω A (Sum.inl i) (Sum.inr j) =
      (q • (1 : Matrix (Fin n) (Fin n) ℤ)) i j := by
  rfl

/-- Bottom-left block of `reductionLatticeMatrix` is `ω • I_m`. -/
@[simp]
theorem reductionLatticeMatrix_inr_inl {m n : ℕ} (q ω : ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (i j : Fin m) :
    reductionLatticeMatrix q ω A (Sum.inr i) (Sum.inl j) =
      (ω • (1 : Matrix (Fin m) (Fin m) ℤ)) i j := by
  rfl

/-- Bottom-right block of `reductionLatticeMatrix` is `A`. -/
@[simp]
theorem reductionLatticeMatrix_inr_inr {m n : ℕ} (q ω : ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) :
    reductionLatticeMatrix q ω A (Sum.inr i) (Sum.inr j) = A i j := by
  rfl

/-- Arithmetic mean of the entries of a real row vector `v : Fin n → ℝ`. -/
noncomputable def rowMean {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, v j) / (n : ℝ)

/-- Formula for `rowMean`. -/
theorem rowMean_eq {n : ℕ} (v : Fin n → ℝ) :
    rowMean v = (∑ j : Fin n, v j) / (n : ℝ) := by
  rfl

/-- Empirical variance of the entries of a real row vector `v : Fin n → ℝ`. -/
noncomputable def rowVariance {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, (v j - rowMean v) ^ 2) / (n : ℝ)

/-- Formula for `rowVariance`. -/
theorem rowVariance_eq {n : ℕ} (v : Fin n → ℝ) :
    rowVariance v = (∑ j : Fin n, (v j - rowMean v) ^ 2) / (n : ℝ) := by
  rfl

/-- Empirical standard deviation of a real row vector `v : Fin n → ℝ`. -/
noncomputable def rowStddev {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (rowVariance v)

/-- Formula for `rowStddev`. -/
theorem rowStddev_eq {n : ℕ} (v : Fin n → ℝ) :
    rowStddev v = Real.sqrt (rowVariance v) := by
  rfl

/-- Mean row standard deviation `σ(M)` of an `m × n` real matrix (Section 2.1, `main.tex:255`). -/
noncomputable def meanRowStddev {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin m, rowStddev (M i)) / (m : ℝ)

/-- Formula for `meanRowStddev`. -/
theorem meanRowStddev_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    meanRowStddev M = (∑ i : Fin m, rowStddev (M i)) / (m : ℝ) := by
  rfl

/-- Preprocessing reduction strength `ρ = σ(RA) / σ(A)` (Table 2, `main.tex:226`; Section 2.1,
`main.tex:255`). -/
noncomputable def reductionFactor {k m n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  meanRowStddev M / meanRowStddev A

/-- Formula for `reductionFactor`. -/
theorem reductionFactor_eq {k m n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    reductionFactor M A = meanRowStddev M / meanRowStddev A := by
  rfl

/-- `rowVariance` is always nonnegative. -/
theorem rowVariance_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ rowVariance v := by
  unfold rowVariance
  positivity

/-- `rowStddev` is always nonnegative. -/
theorem rowStddev_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ rowStddev v := by
  unfold rowStddev
  exact Real.sqrt_nonneg _

/-- `meanRowStddev` is always nonnegative. -/
theorem meanRowStddev_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ meanRowStddev M := by
  unfold meanRowStddev
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ rowStddev_nonneg (M i)) (Nat.cast_nonneg m)

/-- `reductionFactor` is always nonnegative. -/
theorem reductionFactor_nonneg {k m n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ reductionFactor M A := by
  unfold reductionFactor
  exact div_nonneg (meanRowStddev_nonneg M) (meanRowStddev_nonneg A)

/-! ## Angular Embedding, Lee Distance, and `L₂` Loss (§4.2, `main.tex:430-435`) -/

/-- The angle `2π · (a.val / q)` associated to `a : ZMod q` (Section 4.2, `main.tex:431`). -/
noncomputable def angularAngle (q : ℕ) (a : ZMod q) : ℝ :=
  2 * Real.pi * (a.val : ℝ) / (q : ℝ)

/-- Explicit formula for `angularAngle`. -/
theorem angularAngle_eq (q : ℕ) (a : ZMod q) :
    angularAngle q a = 2 * Real.pi * (a.val : ℝ) / (q : ℝ) := by
  rfl

/-- The angular embedding `a ↦ (sin (2π a / q), cos (2π a / q))` into `EuclideanSpace ℝ (Fin 2)`
(Section 4.2, `main.tex:431-432`). -/
noncomputable def angularEmbed (q : ℕ) (a : ZMod q) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (angularAngle q a), Real.cos (angularAngle q a)]

/-- Zeroth coordinate of `angularEmbed q a` is `sin (2π a / q)`. -/
@[simp]
theorem angularEmbed_zero (q : ℕ) (a : ZMod q) :
    angularEmbed q a 0 = Real.sin (angularAngle q a) := by
  rfl

/-- First coordinate of `angularEmbed q a` is `cos (2π a / q)`. -/
@[simp]
theorem angularEmbed_one (q : ℕ) (a : ZMod q) :
    angularEmbed q a 1 = Real.cos (angularAngle q a) := by
  rfl

/-- Linear projection `W_e ∘ angularEmbed` embedding `ZMod q` into `EuclideanSpace ℝ (Fin d)`
(Section 4.2, `main.tex:432`). -/
noncomputable def angularLinearEmbed {d : ℕ}
    (W : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : ℕ) (a : ZMod q) : EuclideanSpace ℝ (Fin d) :=
  W (angularEmbed q a)

/-- Evaluation formula for `angularLinearEmbed`. -/
theorem angularLinearEmbed_eq {d : ℕ}
    (W : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : ℕ) (a : ZMod q) :
    angularLinearEmbed W q a = W (angularEmbed q a) := by
  rfl

/-- The `L₂` distance loss `‖pred - angularEmbed q target‖` used in training
(Section 4.2, `main.tex:434`). -/
noncomputable def angularL2Loss (q : ℕ) (pred : EuclideanSpace ℝ (Fin 2)) (target : ZMod q) : ℝ :=
  ‖pred - angularEmbed q target‖

/-- Formula for `angularL2Loss`. -/
theorem angularL2Loss_eq_norm (q : ℕ) (pred : EuclideanSpace ℝ (Fin 2)) (target : ZMod q) :
    angularL2Loss q pred target = ‖pred - angularEmbed q target‖ := by
  rfl

/-- `angularL2Loss` is always nonnegative. -/
theorem angularL2Loss_nonneg (q : ℕ) (pred : EuclideanSpace ℝ (Fin 2)) (target : ZMod q) :
    0 ≤ angularL2Loss q pred target := by
  unfold angularL2Loss
  exact norm_nonneg _

/-- The squared `L₂` loss `‖pred - angularEmbed q target‖ ^ 2`. -/
noncomputable def angularL2SqLoss (q : ℕ) (pred : EuclideanSpace ℝ (Fin 2)) (target : ZMod q) : ℝ :=
  ‖pred - angularEmbed q target‖ ^ 2

/-- Relation between `angularL2SqLoss` and `angularL2Loss`. -/
theorem angularL2SqLoss_eq_sq (q : ℕ) (pred : EuclideanSpace ℝ (Fin 2)) (target : ZMod q) :
    angularL2SqLoss q pred target = (angularL2Loss q pred target) ^ 2 := by
  rfl

/-- Cyclic (Lee) distance on `ZMod q`, defined via Mathlib's `ZMod.valMinAbs` as
`(a - b).valMinAbs.natAbs = min (a - b).val (q - (a - b).val)`. -/
def leeDist {q : ℕ} (a b : ZMod q) : ℕ :=
  (a - b).valMinAbs.natAbs

/-- Characterization of `leeDist` via `ZMod.valMinAbs`. -/
theorem leeDist_eq_natAbs_valMinAbs {q : ℕ} (a b : ZMod q) :
    leeDist a b = (a - b).valMinAbs.natAbs := by
  rfl

/-- Characterization of `leeDist` as `min (a - b).val (q - (a - b).val)`. -/
theorem leeDist_eq_min {q : ℕ} [NeZero q] (a b : ZMod q) :
    leeDist a b = min (a - b).val (q - (a - b).val) := by
  unfold leeDist
  exact ZMod.valMinAbs_natAbs_eq_min (a - b)

/-- `leeDist` is symmetric. -/
theorem leeDist_comm {q : ℕ} (a b : ZMod q) : leeDist a b = leeDist b a := by
  unfold leeDist
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- `leeDist` is zero iff the residues are equal. -/
theorem leeDist_eq_zero {q : ℕ} {a b : ZMod q} : leeDist a b = 0 ↔ a = b := by
  unfold leeDist
  rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero]

/-- `leeDist` is bounded above by `q / 2` for nonzero modulus `q`. -/
theorem leeDist_le_half {q : ℕ} [NeZero q] (a b : ZMod q) : leeDist a b ≤ q / 2 := by
  unfold leeDist
  exact ZMod.natAbs_valMinAbs_le (a - b)

/-- `leeDist` is translation-invariant on `ZMod q`. -/
@[simp]
theorem leeDist_add_right {q : ℕ} (a b c : ZMod q) : leeDist (a + c) (b + c) = leeDist a b := by
  unfold leeDist
  rw [add_sub_add_right_eq_sub]

/-- `leeDist` from `0` to `a` equals `a.valMinAbs.natAbs`. -/
theorem leeDist_zero_left {q : ℕ} (a : ZMod q) : leeDist (0 : ZMod q) a = a.valMinAbs.natAbs := by
  unfold leeDist
  rw [zero_sub, ZMod.natAbs_valMinAbs_neg]

/-! ## NoMod Metric and Appendix B Experimental Moduli (`main.tex:283, 743, 1116`) -/

/-- Centered integer discrepancy `x = ∑ᵢ (aᵢ).valMinAbs · sᵢ - b.valMinAbs` used in the
`NoMod` computation (Appendix F, `main.tex:1116`). -/
def noModResidual {n q : ℕ} (a : Fin n → ZMod q) (b : ZMod q) (s : Fin n → ℤ) : ℤ :=
  (∑ i : Fin n, (a i).valMinAbs * s i) - b.valMinAbs

/-- Explicit sum formula for `noModResidual`. -/
theorem noModResidual_eq {n q : ℕ} (a : Fin n → ZMod q) (b : ZMod q) (s : Fin n → ℤ) :
    noModResidual a b s = (∑ i : Fin n, (a i).valMinAbs * s i) - b.valMinAbs := by
  rfl

/-- Exact integer predicate `|x| < q / 2` (written `2 * |x| < q` to avoid integer division
truncation) characterizing when an LWE pair `(a, b)` satisfies the `NoMod` condition
(Appendix F, `main.tex:1116`). -/
def IsNoModPair {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (b : ZMod q) (s : Fin n → ℤ) : Prop :=
  2 * |noModResidual a b s| < (q : ℤ)

/-- Characterization of `IsNoModPair`. -/
theorem isNoModPair_iff {n : ℕ} {q : ℕ} {a : Fin n → ZMod q} {b : ZMod q} {s : Fin n → ℤ} :
    IsNoModPair q a b s ↔ 2 * |noModResidual a b s| < (q : ℤ) := by
  rfl

/-- Fraction of LWE pairs in a dataset of size `N` satisfying `IsNoModPair`
(Section 2.2, `main.tex:283`; Appendix F, `main.tex:1116`). -/
noncomputable def noModProportion {N n q : ℕ} (dataset : Fin N → (Fin n → ZMod q) × ZMod q)
    (s : Fin n → ℤ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun k : Fin N ↦
    IsNoModPair q (dataset k).1 (dataset k).2 s).card : ℝ) / (N : ℝ)

/-- `noModProportion` lies in `[0, 1]`. -/
theorem noModProportion_mem_Icc {N n q : ℕ} (dataset : Fin N → (Fin n → ZMod q) × ZMod q)
    (s : Fin n → ℤ) : noModProportion dataset s ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨?_, ?_⟩
  · unfold noModProportion
    positivity
  · unfold noModProportion
    by_cases hN : N = 0
    · simp [hN]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
      have hcard :
          (Finset.univ.filter fun k : Fin N ↦
            IsNoModPair q (dataset k).1 (dataset k).2 s).card ≤ N := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N))
          (fun k ↦ IsNoModPair q (dataset k).1 (dataset k).2 s)
      exact_mod_cast hcard

/-- Prime modulus `q = 2199023255531` (`log₂ q ≈ 41`) used for `n = 512` experiments
(Appendix B, `main.tex:743`). -/
@[expose]
def modulus512 : ℕ := 2199023255531

/-- Prime modulus `q = 34088624597` (`log₂ q ≈ 35`) used for `n = 768` experiments
(Appendix B, `main.tex:743`). -/
@[expose]
def modulus768 : ℕ := 34088624597

/-- Prime modulus `q = 607817174438671` (`log₂ q ≈ 50`) used for `n = 1024` experiments
(Appendix B, `main.tex:743`). -/
@[expose]
def modulus1024 : ℕ := 607817174438671

end Papers.arxiv_2402_01082
