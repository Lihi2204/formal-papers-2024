module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: La Van Thinh, Hoang The Tuan, "A
   Generalized Fractional Halanay Inequality and Its Applications", arXiv:2410.09370,
   https://arxiv.org/abs/2410.09370, DOI: https://doi.org/10.1137/24m1680945. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.LinearAlgebra.Matrix.Metzler

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional Caputo Operators, Vector Norms, Matrix Predicates, and Volterra Equivalence

Formalizes the standing vector norms, matrix order and definiteness predicates, left-sided
Riemann–Liouville fractional integral, regularized Caputo fractional derivative of order
$\alpha \in (0, 1]$, Caputo–Volterra integral equivalence, and local $\alpha$-Hölder regularity
of Riemann–Liouville integrals from Section 1 of La Van Thinh and Hoang The Tuan,
*A Generalized Fractional Halanay Inequality and Its Applications* (`arXiv:2410.09370v1`).

## Main declarations

- `Papers.arxiv_2410_09370.l1Norm`, `Papers.arxiv_2410_09370.euclidNormSq`,
  `Papers.arxiv_2410_09370.euclidNorm`, `Papers.arxiv_2410_09370.l1Norm_le_sqrt_mul_euclidNorm`,
  `Papers.arxiv_2410_09370.euclidNorm_le_l1Norm`: standing $\ell^1$ norm, Euclidean norm, and
  equivalence bounds on $\mathbb{R}^d$.
- `Papers.arxiv_2410_09370.MatrixEntrywiseLe`, `Papers.arxiv_2410_09370.IsNegSemidef`,
  `Papers.arxiv_2410_09370.IsNegDef`, `Papers.arxiv_2410_09370.maxColSum`: entrywise matrix
  order, negative semi-definiteness and definiteness, and maximum column sum.
- `Papers.arxiv_2410_09370.rlIntegral`, `Papers.arxiv_2410_09370.caputoPrimitive`,
  `Papers.arxiv_2410_09370.caputoDeriv`, `Papers.arxiv_2410_09370.HasCaputoDerivWithinAt`,
  `Papers.arxiv_2410_09370.HasCaputoDerivAt`,
  `Papers.arxiv_2410_09370.CaputoDifferentiableWithinAt`,
  `Papers.arxiv_2410_09370.CaputoDifferentiableAt`: scalar Riemann–Liouville integral and
  regularized Caputo fractional derivative at basepoint $0$ for $\alpha \in (0, 1]$.
- `Papers.arxiv_2410_09370.vecRlIntegral`, `Papers.arxiv_2410_09370.vecCaputoDeriv`,
  `Papers.arxiv_2410_09370.HasVecCaputoDerivAt`,
  `Papers.arxiv_2410_09370.VecCaputoDifferentiableAt`: vector-valued fractional integral and
  Caputo derivative on $\mathbb{R}^d$.
- `Papers.arxiv_2410_09370.hasCaputoDerivAt_iff_volterra`,
  `Papers.arxiv_2410_09370.abs_rlIntegral_sub_le`: Caputo–Volterra equivalence and local
  $\alpha$-Hölder continuity of $I_{0^+}^\alpha g$ on $[0, T]$.

## Source correspondence

- `Phuong-trinh-phan-thu-bao-toan-thu-tu-nghiem.tex`, Section 1
  (lines 145–165): vector norms, entrywise order, matrix predicates, $I_{0^+}^\alpha$, and
  ${}^C D_{0^+}^\alpha$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2410_09370

/-! ### 1. Vector Norms, Matrix Predicates, and Maximum Column Sum -/

/-- Standing $\ell^1$ vector norm $\|x\| = \sum_{i=1}^d |x_i|$ on $\mathbb{R}^d$. -/
def l1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, |x i|

lemma l1Norm_def {d : ℕ} (x : Fin d → ℝ) : l1Norm x = ∑ i : Fin d, |x i| := rfl

@[simp, grind =] theorem l1Norm_zero (d : ℕ) : l1Norm (0 : Fin d → ℝ) = 0 := by simp [l1Norm_def]

theorem l1Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

@[simp] theorem l1Norm_eq_zero_iff {d : ℕ} {x : Fin d → ℝ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (x i)]
  simp [funext_iff]

theorem l1Norm_add_le {d : ℕ} (x y : Fin d → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

@[simp, grind =] theorem l1Norm_neg {d : ℕ} (x : Fin d → ℝ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

@[simp, grind =] theorem l1Norm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    l1Norm (c • x) = |c| * l1Norm x := by simp [l1Norm_def, abs_mul, Finset.mul_sum]

@[simp] theorem l1Norm_abs {d : ℕ} (x : Fin d → ℝ) : l1Norm (fun i ↦ |x i|) = l1Norm x := by
  simp [l1Norm_def]

theorem abs_apply_le_l1Norm {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : |x i| ≤ l1Norm x :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

theorem l1Norm_eq_sum_of_nonneg {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) :
    l1Norm x = ∑ i : Fin d, x i := Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)

/-- Continuity of the $\ell^1$ norm on $\mathbb{R}^d$. -/
theorem continuous_l1Norm {d : ℕ} : Continuous (l1Norm (d := d)) := by unfold l1Norm; fun_prop

/-- A family of vectors in $\mathbb{R}^d$ tends to $0$ if and only if its `l1Norm` tends to $0$. -/
theorem tendsto_zero_iff_l1Norm_tendsto_zero {ι : Type*} {d : ℕ} {f : ι → Fin d → ℝ}
    {l : Filter ι} : Tendsto f l (𝓝 0) ↔ Tendsto (fun t ↦ l1Norm (f t)) l (𝓝 0) :=
  ⟨fun hf ↦ by simpa [Function.comp_def, l1Norm_zero] using (continuous_l1Norm.tendsto 0).comp hf,
    fun hf ↦ tendsto_pi_nhds.mpr fun i ↦ squeeze_zero_norm'
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact abs_apply_le_l1Norm (f t) i) hf⟩

/-- Squared Euclidean norm $x^{\mathrm{T}} x = \sum_{i=1}^d x_i^2$ on $\mathbb{R}^d$. -/
def euclidNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ := dotProduct x x

lemma euclidNormSq_def {d : ℕ} (x : Fin d → ℝ) : euclidNormSq x = dotProduct x x := rfl

theorem euclidNormSq_eq_sum_sq {d : ℕ} (x : Fin d → ℝ) : euclidNormSq x = ∑ i : Fin d, x i ^ 2 := by
  simp [euclidNormSq_def, dotProduct, sq]

@[simp, grind =] theorem euclidNormSq_zero (d : ℕ) : euclidNormSq (0 : Fin d → ℝ) = 0 := by
  simp [euclidNormSq_def]

theorem euclidNormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidNormSq x := by
  rw [euclidNormSq_eq_sum_sq]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

@[simp, grind =] theorem euclidNormSq_neg {d : ℕ} (x : Fin d → ℝ) :
    euclidNormSq (-x) = euclidNormSq x := by simp [euclidNormSq_def]

@[simp, grind =] theorem euclidNormSq_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    euclidNormSq (c • x) = c ^ 2 * euclidNormSq x := by
  rw [euclidNormSq_eq_sum_sq, euclidNormSq_eq_sum_sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_pow]

@[simp] theorem euclidNormSq_eq_zero_iff {d : ℕ} {x : Fin d → ℝ} : euclidNormSq x = 0 ↔ x = 0 := by
  rw [euclidNormSq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x i)]
  simp [funext_iff]

/-- Continuity of the squared Euclidean norm on $\mathbb{R}^d$. -/
theorem continuous_euclidNormSq {d : ℕ} : Continuous (euclidNormSq (d := d)) := by
  rw [show (euclidNormSq (d := d)) = fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2 from
    funext euclidNormSq_eq_sum_sq]; fun_prop

/-- Euclidean norm $\sqrt{x^{\mathrm{T}} x}$ on $\mathbb{R}^d$. -/
noncomputable def euclidNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (dotProduct x x)

lemma euclidNorm_def {d : ℕ} (x : Fin d → ℝ) : euclidNorm x = Real.sqrt (dotProduct x x) := rfl

theorem euclidNorm_eq_sqrt_euclidNormSq {d : ℕ} (x : Fin d → ℝ) :
    euclidNorm x = Real.sqrt (euclidNormSq x) := rfl

@[simp, grind =] theorem euclidNorm_zero (d : ℕ) : euclidNorm (0 : Fin d → ℝ) = 0 := by
  simp [euclidNorm_def]

theorem euclidNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidNorm x := Real.sqrt_nonneg _

@[simp] theorem euclidNorm_sq {d : ℕ} (x : Fin d → ℝ) : euclidNorm x ^ 2 = euclidNormSq x :=
  Real.sq_sqrt (euclidNormSq_nonneg x)

@[simp, grind =] theorem euclidNorm_neg {d : ℕ} (x : Fin d → ℝ) :
    euclidNorm (-x) = euclidNorm x := by simp [euclidNorm_eq_sqrt_euclidNormSq]

@[simp, grind =] theorem euclidNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  rw [euclidNorm_eq_sqrt_euclidNormSq, euclidNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← euclidNorm_eq_sqrt_euclidNormSq]

@[simp] theorem euclidNorm_eq_zero_iff {d : ℕ} {x : Fin d → ℝ} : euclidNorm x = 0 ↔ x = 0 := by
  rw [euclidNorm_eq_sqrt_euclidNormSq, Real.sqrt_eq_zero (euclidNormSq_nonneg x),
    euclidNormSq_eq_zero_iff]

/-- Continuity of the Euclidean norm on $\mathbb{R}^d$. -/
theorem continuous_euclidNorm {d : ℕ} : Continuous (euclidNorm (d := d)) :=
  Real.continuous_sqrt.comp continuous_euclidNormSq

/-- Cauchy–Schwarz comparison $\|x\|_1 \le \sqrt{d}\,\|x\|_2$ on $\mathbb{R}^d$. -/
theorem l1Norm_le_sqrt_mul_euclidNorm {d : ℕ} (x : Fin d → ℝ) :
    l1Norm x ≤ Real.sqrt (d : ℝ) * euclidNorm x := by
  have hsq : l1Norm x ^ 2 ≤ (d : ℝ) * euclidNormSq x := by
    have hnonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (|x i| - |x j|) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hexp : (∑ i : Fin d, ∑ j : Fin d, (|x i| - |x j|) ^ 2) =
        2 * ((d : ℝ) * euclidNormSq x - l1Norm x ^ 2) := by
      have h1 : ∀ i : Fin d, (∑ j : Fin d, (|x i| - |x j|) ^ 2) =
          (d : ℝ) * x i ^ 2 - 2 * |x i| * l1Norm x + euclidNormSq x := fun i ↦ by
        rw [show (∑ j : Fin d, (|x i| - |x j|) ^ 2) =
            ∑ j : Fin d, (x i ^ 2 - 2 * |x i| * |x j| + x j ^ 2) from
          Finset.sum_congr rfl fun j _ ↦ by rw [sub_sq, sq_abs, sq_abs],
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← l1Norm_def,
          ← euclidNormSq_eq_sum_sq]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← euclidNormSq_eq_sum_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, show (∑ i : Fin d, 2 * |x i| * l1Norm x) = 2 * l1Norm x ^ 2 by
          rw [show (∑ i : Fin d, 2 * |x i| * l1Norm x) = (2 * l1Norm x) * ∑ i : Fin d, |x i| by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, ← l1Norm_def]
          ring]
      ring
    linarith
  have hrhs : 0 ≤ Real.sqrt (d : ℝ) * euclidNorm x :=
    mul_nonneg (Real.sqrt_nonneg _) (euclidNorm_nonneg x)
  rw [← Real.sqrt_sq (l1Norm_nonneg x), ← Real.sqrt_sq hrhs]
  exact Real.sqrt_le_sqrt (by rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), euclidNorm_sq])

/-- Comparison $\|x\|_2 \le \|x\|_1$ on $\mathbb{R}^d$. -/
theorem euclidNorm_le_l1Norm {d : ℕ} (x : Fin d → ℝ) : euclidNorm x ≤ l1Norm x := by
  rw [euclidNorm_eq_sqrt_euclidNormSq, Real.sqrt_le_left (l1Norm_nonneg x),
    euclidNormSq_eq_sum_sq, l1Norm_def, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq_abs (x i), sq, Finset.mul_sum]
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
    (Finset.mem_univ i)

/-- Entrywise inequality $A \preceq B$ on real matrices: $A_{ij} \le B_{ij}$ for all $i, j$. -/
def MatrixEntrywiseLe {m n : Type*} (A B : Matrix m n ℝ) : Prop := ∀ i j, A i j ≤ B i j

lemma matrixEntrywiseLe_def {m n : Type*} (A B : Matrix m n ℝ) :
    MatrixEntrywiseLe A B ↔ ∀ i j, A i j ≤ B i j := Iff.rfl

@[simp, grind =] theorem matrixEntrywiseLe_iff {m n : Type*} {A B : Matrix m n ℝ} :
    MatrixEntrywiseLe A B ↔ ∀ i j, A i j ≤ B i j := Iff.rfl

theorem MatrixEntrywiseLe.refl {m n : Type*} (A : Matrix m n ℝ) : MatrixEntrywiseLe A A :=
  fun _ _ ↦ le_rfl

theorem MatrixEntrywiseLe.trans {m n : Type*} {A B C : Matrix m n ℝ}
    (hAB : MatrixEntrywiseLe A B) (hBC : MatrixEntrywiseLe B C) : MatrixEntrywiseLe A C :=
  fun i j ↦ (hAB i j).trans (hBC i j)

/-- Negative semi-definiteness of a real square matrix:
$x^{\mathrm{T}} A x \le 0$ for all $x \in \mathbb{R}^n \setminus \{0\}$. -/
def IsNegSemidef {n : Type*} [Fintype n] (A : Matrix n n ℝ) : Prop :=
  ∀ x : n → ℝ, x ≠ 0 → dotProduct x (A *ᵥ x) ≤ 0

lemma isNegSemidef_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    IsNegSemidef A ↔ ∀ x : n → ℝ, x ≠ 0 → dotProduct x (A *ᵥ x) ≤ 0 := Iff.rfl

@[simp, grind =] theorem isNegSemidef_iff_forall {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    IsNegSemidef A ↔ ∀ x : n → ℝ, dotProduct x (A *ᵥ x) ≤ 0 := by
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : x = 0
  · subst hx; simp
  · exact h x hx

/-- Strict negative definiteness of a real square matrix:
$x^{\mathrm{T}} A x < 0$ for all $x \in \mathbb{R}^n \setminus \{0\}$. -/
def IsNegDef {n : Type*} [Fintype n] (A : Matrix n n ℝ) : Prop :=
  ∀ x : n → ℝ, x ≠ 0 → dotProduct x (A *ᵥ x) < 0

lemma isNegDef_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    IsNegDef A ↔ ∀ x : n → ℝ, x ≠ 0 → dotProduct x (A *ᵥ x) < 0 := Iff.rfl

@[simp, grind =] theorem isNegDef_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    IsNegDef A ↔ ∀ x : n → ℝ, x ≠ 0 → dotProduct x (A *ᵥ x) < 0 := Iff.rfl

theorem IsNegDef.isNegSemidef {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : IsNegDef A) :
    IsNegSemidef A := fun x hx ↦ (hA x hx).le

/-- Maximum column sum $\max_{1 \le j \le d} \sum_{i=1}^d A_{ij}$ of a $d \times d$ real matrix
for $d \ge 1$. -/
def maxColSum {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin d ↦ ∑ i : Fin d, A i j

lemma maxColSum_def {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) :
    maxColSum A = Finset.univ.sup' Finset.univ_nonempty fun j : Fin d ↦ ∑ i : Fin d, A i j := rfl

theorem colSum_le_maxColSum {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    (∑ i : Fin d, A i j) ≤ maxColSum A :=
  Finset.le_sup' (fun k : Fin d ↦ ∑ i : Fin d, A i k) (Finset.mem_univ j)

@[simp, grind =] theorem maxColSum_le_iff {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} : maxColSum A ≤ c ↔ ∀ j : Fin d, (∑ i : Fin d, A i j) ≤ c := by simp [maxColSum_def]

theorem maxColSum_eq_iff {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} :
    maxColSum A = c ↔
      (∀ j : Fin d, (∑ i : Fin d, A i j) ≤ c) ∧ ∃ j : Fin d, (∑ i : Fin d, A i j) = c := by
  refine ⟨fun h ↦ ?_, fun ⟨hle, j, hj⟩ ↦
    le_antisymm (maxColSum_le_iff.mpr hle) (hj ▸ colSum_le_maxColSum A j)⟩
  subst h
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin d ↦ ∑ i : Fin d, A i k)
  exact ⟨colSum_le_maxColSum A, j, hj.symm⟩

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun x ↦ s.sup' hs (fun j ↦ f j x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using hf j (Finset.mem_singleton_self j)
  | cons j t hjt hne ih =>
    rw [show (fun x ↦ (Finset.cons j t hjt).sup' (Finset.cons_nonempty hjt) (fun k ↦ f k x)) =
        fun x ↦ max (f j x) (t.sup' hne (fun k ↦ f k x)) from funext fun _ ↦ Finset.sup'_cons hne _]
    exact (hf j (Finset.mem_cons_self j t)).max (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

/-- Continuity of `maxColSum` on $d \times d$ real matrices. -/
theorem continuous_maxColSum {d : ℕ} [NeZero d] : Continuous (maxColSum (d := d)) := by
  unfold maxColSum; refine continuous_finset_sup' Finset.univ_nonempty fun j _ ↦ ?_; fun_prop

/-! ### 2. Riemann–Liouville Integral and Regularized Caputo Derivative (`α ∈ (0, 1]`) -/

/-- Left-sided Riemann–Liouville fractional integral $(I_{0^+}^\alpha x)(t)$ anchored at $0$. -/
noncomputable def rlIntegral (α : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleIntegral α 0 x t

lemma rlIntegral_def (α : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    rlIntegral α x t = MeasureTheory.riemannLiouvilleIntegral α 0 x t := rfl

theorem rlIntegral_congr {α t : ℝ} {x y : ℝ → ℝ} (h : EqOn x y (Ioo 0 t)) :
    rlIntegral α x t = rlIntegral α y t := MeasureTheory.riemannLiouvilleIntegral_congr h

@[grind =] theorem rlIntegral_of_nonpos {α t : ℝ} (ht : t ≤ 0) (x : ℝ → ℝ) :
    rlIntegral α x t = 0 := MeasureTheory.riemannLiouvilleIntegral_of_le ht x

@[simp, grind =] theorem rlIntegral_zero_right (α : ℝ) (x : ℝ → ℝ) : rlIntegral α x 0 = 0 :=
  MeasureTheory.riemannLiouvilleIntegral_same α 0 x

@[simp, grind =] theorem rlIntegral_zero (α t : ℝ) : rlIntegral α 0 t = 0 :=
  MeasureTheory.riemannLiouvilleIntegral_zero α 0 t

@[simp] theorem rlIntegral_const_zero (α t : ℝ) : rlIntegral α (fun _ ↦ 0) t = 0 :=
  MeasureTheory.riemannLiouvilleIntegral_zero α 0 t

@[simp, grind =] theorem rlIntegral_neg (α : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    rlIntegral α (-x) t = -rlIntegral α x t := MeasureTheory.riemannLiouvilleIntegral_neg α 0 x t

@[simp, grind =] theorem rlIntegral_const_smul (α c : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    rlIntegral α (c • x) t = c * rlIntegral α x t := by
  rw [rlIntegral_def, rlIntegral_def, MeasureTheory.riemannLiouvilleIntegral_const_smul,
    smul_eq_mul]

theorem rlIntegral_const_mul (α c : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    rlIntegral α (fun u ↦ c * x u) t = c * rlIntegral α x t := rlIntegral_const_smul α c x t

theorem rlIntegral_add_of_continuousOn {α t : ℝ} {x y : ℝ → ℝ} (hα : 0 < α)
    (hx : ContinuousOn x (Icc 0 t)) (hy : ContinuousOn y (Icc 0 t)) :
    rlIntegral α (fun u ↦ x u + y u) t = rlIntegral α x t + rlIntegral α y t :=
  MeasureTheory.riemannLiouvilleIntegral_add
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα hx)
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα hy)

theorem rlIntegral_sub_of_continuousOn {α t : ℝ} {x y : ℝ → ℝ} (hα : 0 < α)
    (hx : ContinuousOn x (Icc 0 t)) (hy : ContinuousOn y (Icc 0 t)) :
    rlIntegral α (fun u ↦ x u - y u) t = rlIntegral α x t - rlIntegral α y t :=
  MeasureTheory.riemannLiouvilleIntegral_sub
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα hx)
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα hy)

theorem rlIntegral_nonneg {α t : ℝ} {x : ℝ → ℝ} (hα : 0 < α) (hx : ∀ u ∈ Ioo 0 t, 0 ≤ x u) :
    0 ≤ rlIntegral α x t := MeasureTheory.riemannLiouvilleIntegral_nonneg hα hx

theorem rlIntegral_mono_of_continuousOn {α t : ℝ} {x y : ℝ → ℝ} (hα : 0 < α)
    (hx : ContinuousOn x (Icc 0 t)) (hy : ContinuousOn y (Icc 0 t))
    (hxy : ∀ u ∈ Ioo 0 t, x u ≤ y u) : rlIntegral α x t ≤ rlIntegral α y t :=
  MeasureTheory.riemannLiouvilleIntegral_mono_on hα
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα hx)
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα hy) hxy

theorem abs_rlIntegral_le {α t M : ℝ} {x : ℝ → ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (hM : ∀ u ∈ Ioo 0 t, |x u| ≤ M) : |rlIntegral α x t| ≤ M * t ^ α / Real.Gamma (α + 1) := by
  have h := MeasureTheory.norm_riemannLiouvilleIntegral_le (f := x) hα ht
    (fun u hu ↦ by simpa [Real.norm_eq_abs] using hM u hu)
  simpa [rlIntegral_def, Real.norm_eq_abs, sub_zero] using h

/-- Continuity of `rlIntegral α x` on $[0, T]$ for $\alpha > 0$ and continuous $x$. -/
theorem continuousOn_rlIntegral {α T : ℝ} {x : ℝ → ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (hx : ContinuousOn x (Icc 0 T)) : ContinuousOn (rlIntegral α x) (Icc 0 T) :=
  MeasureTheory.continuousOn_riemannLiouvilleIntegral hα hT hx

@[simp, grind =] theorem rlIntegral_one (x : ℝ → ℝ) (t : ℝ) :
    rlIntegral 1 x t = ∫ u in Ioo 0 t, x u := MeasureTheory.riemannLiouvilleIntegral_one 0 x t

/-- Semigroup property $I_{0^+}^\alpha (I_{0^+}^\beta x)(t) = I_{0^+}^{\alpha + \beta} x(t)$
on $[0, T]$. -/
theorem rlIntegral_rlIntegral {α β T t : ℝ} {x : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : ContinuousOn x (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    rlIntegral α (rlIntegral β x) t = rlIntegral (α + β) x t :=
  MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hx ht

/-- Euler Beta power rule $(I_{0^+}^\alpha (u \mapsto u^\beta))(t) =
\frac{\Gamma(\beta + 1)}{\Gamma(\alpha + \beta + 1)} t^{\alpha + \beta}$. -/
theorem rlIntegral_rpow {α β t : ℝ} (hα : 0 < α) (hβ : -1 < β) (ht : 0 < t) :
    rlIntegral α (fun u ↦ u ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * t ^ (α + β) := by
  simpa [rlIntegral_def, sub_zero] using
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα hβ ht

theorem rlIntegral_const {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (c : ℝ) :
    rlIntegral α (fun _ ↦ c) t = t ^ α / Real.Gamma (α + 1) * c := by
  simpa [rlIntegral_def, sub_zero, smul_eq_mul] using
    MeasureTheory.riemannLiouvilleIntegral_const hα ht c

/-- Regularized Caputo primitive $I_{0^+}^{1 - \alpha}(x - x(0))(t)$ for $\alpha \in (0, 1]$,
guarded at $\alpha = 1$ by the classical convention $I_{0^+}^0 = \mathrm{id}$. -/
noncomputable def caputoPrimitive (α : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α = 1 then x t - x 0
  else MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun u ↦ x u - x 0) t

lemma caputoPrimitive_def (α : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    caputoPrimitive α x t = if α = 1 then x t - x 0
      else MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun u ↦ x u - x 0) t := rfl

@[simp, grind =] theorem caputoPrimitive_one (x : ℝ → ℝ) (t : ℝ) :
    caputoPrimitive 1 x t = x t - x 0 := by simp [caputoPrimitive_def]

theorem caputoPrimitive_of_ne_one {α : ℝ} (hα : α ≠ 1) (x : ℝ → ℝ) (t : ℝ) :
    caputoPrimitive α x t = rlIntegral (1 - α) (fun u ↦ x u - x 0) t := by
  simp [caputoPrimitive_def, rlIntegral_def, hα]

@[simp, grind =] theorem caputoPrimitive_zero_right (α : ℝ) (x : ℝ → ℝ) :
    caputoPrimitive α x 0 = 0 := by rw [caputoPrimitive_def]; split_ifs <;> simp

@[simp] theorem caputoPrimitive_const (α c t : ℝ) : caputoPrimitive α (fun _ ↦ c) t = 0 := by
  rw [caputoPrimitive_def]; split_ifs
  · exact sub_self c
  · simp only [sub_self]; exact MeasureTheory.riemannLiouvilleIntegral_zero (1 - α) 0 t

@[simp, grind =] theorem caputoPrimitive_neg (α : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    caputoPrimitive α (-x) t = -caputoPrimitive α x t := by
  rw [caputoPrimitive_def, caputoPrimitive_def]; split_ifs
  · simp; ring
  · rw [show (fun u : ℝ ↦ (-x) u - (-x) 0) = -(fun u : ℝ ↦ x u - x 0) by ext u; simp; ring,
      MeasureTheory.riemannLiouvilleIntegral_neg]

@[simp, grind =] theorem caputoPrimitive_smul (α c : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    caputoPrimitive α (c • x) t = c * caputoPrimitive α x t := by
  rw [caputoPrimitive_def, caputoPrimitive_def]; split_ifs
  · simp [Pi.smul_apply, smul_eq_mul]; ring
  · rw [show (fun u : ℝ ↦ (c • x) u - (c • x) 0) = c • (fun u : ℝ ↦ x u - x 0) by
      ext u; simp [smul_eq_mul]; ring, MeasureTheory.riemannLiouvilleIntegral_const_smul,
      smul_eq_mul]

theorem caputoPrimitive_congr_Icc {α T : ℝ} {x y : ℝ → ℝ} (hT : 0 ≤ T)
    (hxy : EqOn x y (Icc 0 T)) : EqOn (caputoPrimitive α x) (caputoPrimitive α y) (Icc 0 T) := by
  intro t ht; have h0 : x 0 = y 0 := hxy ⟨le_rfl, hT⟩
  rw [caputoPrimitive_def, caputoPrimitive_def]; split_ifs
  · rw [hxy ht, h0]
  · exact MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ by
      rw [hxy ⟨hu.1.le, hu.2.le.trans ht.2⟩, h0]

theorem caputoPrimitive_congr_Ici {α : ℝ} {x y : ℝ → ℝ} (hxy : EqOn x y (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : caputoPrimitive α x t = caputoPrimitive α y t :=
  caputoPrimitive_congr_Icc ht (hxy.mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩

theorem caputoPrimitive_add_of_continuousOn_Icc {α T : ℝ} {x y : ℝ → ℝ} (hα : α ≤ 1)
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) :
    EqOn (caputoPrimitive α (x + y))
      (fun t ↦ caputoPrimitive α x t + caputoPrimitive α y t) (Iic T) := by
  intro t ht; dsimp only; rw [caputoPrimitive_def, caputoPrimitive_def, caputoPrimitive_def]
  split_ifs with h1
  · simp; ring
  · have hlt : α < 1 := lt_of_le_of_ne hα h1
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [MeasureTheory.riemannLiouvilleIntegral_of_le ht0,
        MeasureTheory.riemannLiouvilleIntegral_of_le ht0,
        MeasureTheory.riemannLiouvilleIntegral_of_le ht0, add_zero]
    · have hx' : ContinuousOn (fun u ↦ x u - x 0) (Icc 0 t) :=
        (hx.mono (Icc_subset_Icc_right ht)).sub continuousOn_const
      have hy' : ContinuousOn (fun u ↦ y u - y 0) (Icc 0 t) :=
        (hy.mono (Icc_subset_Icc_right ht)).sub continuousOn_const
      rw [show (fun u : ℝ ↦ (x + y) u - (x + y) 0) =
          (fun u : ℝ ↦ x u - x 0) + (fun u : ℝ ↦ y u - y 0) by ext u; simp; ring]
      exact MeasureTheory.riemannLiouvilleIntegral_add
        (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt) hx')
        (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt) hy')

theorem continuousOn_caputoPrimitive {α T : ℝ} {x : ℝ → ℝ} (hα : α ≤ 1) (hT : 0 ≤ T)
    (hx : ContinuousOn x (Icc 0 T)) : ContinuousOn (caputoPrimitive α x) (Icc 0 T) := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · rw [show caputoPrimitive 1 x = fun t ↦ x t - x 0 from funext (caputoPrimitive_one x)]
    exact hx.sub continuousOn_const
  · rw [show caputoPrimitive α x = rlIntegral (1 - α) (fun u ↦ x u - x 0) from
      funext (caputoPrimitive_of_ne_one hlt.ne x)]
    exact continuousOn_rlIntegral (sub_pos.mpr hlt) hT (hx.sub continuousOn_const)

/-- Regularized left-sided Caputo fractional derivative
$({}^C D_{0^+}^\alpha x)(t) = \frac{\mathrm{d}}{\mathrm{d}t}\big|_{[0, \infty)}
I_{0^+}^{1 - \alpha}(x - x(0))(t)$ anchored at $0$. -/
noncomputable def caputoDeriv (α : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin (caputoPrimitive α x) (Ici 0) t

lemma caputoDeriv_def (α : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    caputoDeriv α x t = derivWithin (caputoPrimitive α x) (Ici 0) t := rfl

/-- Predicate asserting that `x` has regularized Caputo derivative `y` within `s` at `t`. -/
def HasCaputoDerivWithinAt (α : ℝ) (x : ℝ → ℝ) (y : ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt (caputoPrimitive α x) y s t

lemma hasCaputoDerivWithinAt_def (α : ℝ) (x : ℝ → ℝ) (y : ℝ) (s : Set ℝ) (t : ℝ) :
    HasCaputoDerivWithinAt α x y s t ↔ HasDerivWithinAt (caputoPrimitive α x) y s t := Iff.rfl

@[simp, grind =] theorem hasCaputoDerivWithinAt_iff {α : ℝ} {x : ℝ → ℝ} {y : ℝ} {s : Set ℝ}
    {t : ℝ} : HasCaputoDerivWithinAt α x y s t ↔ HasDerivWithinAt (caputoPrimitive α x) y s t :=
  Iff.rfl

/-- Predicate asserting that `x` has regularized Caputo derivative `y` at `t` on $[0, \infty)$. -/
def HasCaputoDerivAt (α : ℝ) (x : ℝ → ℝ) (y : ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt (caputoPrimitive α x) y (Ici 0) t

lemma hasCaputoDerivAt_def (α : ℝ) (x : ℝ → ℝ) (y : ℝ) (t : ℝ) :
    HasCaputoDerivAt α x y t ↔ HasDerivWithinAt (caputoPrimitive α x) y (Ici 0) t := Iff.rfl

@[simp, grind =] theorem hasCaputoDerivAt_iff {α : ℝ} {x : ℝ → ℝ} {y t : ℝ} :
    HasCaputoDerivAt α x y t ↔ HasDerivWithinAt (caputoPrimitive α x) y (Ici 0) t := Iff.rfl

/-- Predicate asserting that `caputoPrimitive α x` is differentiable within `s` at `t`. -/
def CaputoDifferentiableWithinAt (α : ℝ) (x : ℝ → ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  DifferentiableWithinAt ℝ (caputoPrimitive α x) s t

lemma caputoDifferentiableWithinAt_def (α : ℝ) (x : ℝ → ℝ) (s : Set ℝ) (t : ℝ) :
    CaputoDifferentiableWithinAt α x s t ↔ DifferentiableWithinAt ℝ (caputoPrimitive α x) s t :=
  Iff.rfl

@[simp, grind =] theorem caputoDifferentiableWithinAt_iff {α : ℝ} {x : ℝ → ℝ} {s : Set ℝ}
    {t : ℝ} : CaputoDifferentiableWithinAt α x s t ↔
      DifferentiableWithinAt ℝ (caputoPrimitive α x) s t := Iff.rfl

/-- Predicate asserting that `x` is Caputo-differentiable at `t` on $[0, \infty)$. -/
def CaputoDifferentiableAt (α : ℝ) (x : ℝ → ℝ) (t : ℝ) : Prop :=
  DifferentiableWithinAt ℝ (caputoPrimitive α x) (Ici 0) t

lemma caputoDifferentiableAt_def (α : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    CaputoDifferentiableAt α x t ↔ DifferentiableWithinAt ℝ (caputoPrimitive α x) (Ici 0) t :=
  Iff.rfl

@[simp, grind =] theorem caputoDifferentiableAt_iff {α : ℝ} {x : ℝ → ℝ} {t : ℝ} :
    CaputoDifferentiableAt α x t ↔ DifferentiableWithinAt ℝ (caputoPrimitive α x) (Ici 0) t :=
  Iff.rfl

theorem HasCaputoDerivAt.caputoDifferentiableAt {α y t : ℝ} {x : ℝ → ℝ}
    (h : HasCaputoDerivAt α x y t) : CaputoDifferentiableAt α x t := h.differentiableWithinAt

theorem CaputoDifferentiableAt.hasCaputoDerivAt {α t : ℝ} {x : ℝ → ℝ}
    (h : CaputoDifferentiableAt α x t) : HasCaputoDerivAt α x (caputoDeriv α x t) t :=
  h.hasDerivWithinAt

theorem HasCaputoDerivAt.caputoDeriv {α y t : ℝ} {x : ℝ → ℝ} (ht : 0 ≤ t)
    (h : HasCaputoDerivAt α x y t) : caputoDeriv α x t = y :=
  h.derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem hasCaputoDerivAt_iff_caputoDifferentiableAt_and_eq {α y t : ℝ} {x : ℝ → ℝ} (ht : 0 ≤ t) :
    HasCaputoDerivAt α x y t ↔ CaputoDifferentiableAt α x t ∧ caputoDeriv α x t = y :=
  ⟨fun h ↦ ⟨h.caputoDifferentiableAt, h.caputoDeriv ht⟩,
    fun ⟨hd, heq⟩ ↦ heq ▸ hd.hasCaputoDerivAt⟩

/-- For $t > 0$, `caputoDeriv α x t` equals `deriv (caputoPrimitive α x) t`. -/
theorem caputoDeriv_eq_deriv_of_pos (α : ℝ) (x : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv α x t = deriv (caputoPrimitive α x) t :=
  derivWithin_of_mem_nhds (Ici_mem_nhds ht)

/-- For $t > 0$, `HasCaputoDerivAt` reduces to two-sided `HasDerivAt` of `caputoPrimitive α x`. -/
theorem hasCaputoDerivAt_iff_hasDerivAt_of_pos {α y t : ℝ} {x : ℝ → ℝ} (ht : 0 < t) :
    HasCaputoDerivAt α x y t ↔ HasDerivAt (caputoPrimitive α x) y t :=
  ⟨fun h ↦ h.hasDerivAt (Ici_mem_nhds ht), fun h ↦ h.hasDerivWithinAt⟩

/-- For $t > 0$, `CaputoDifferentiableAt` reduces to `DifferentiableAt` of `caputoPrimitive α x`. -/
theorem caputoDifferentiableAt_iff_differentiableAt_of_pos {α t : ℝ} {x : ℝ → ℝ} (ht : 0 < t) :
    CaputoDifferentiableAt α x t ↔ DifferentiableAt ℝ (caputoPrimitive α x) t :=
  ⟨fun h ↦ h.differentiableAt (Ici_mem_nhds ht), fun h ↦ h.differentiableWithinAt⟩

/-- At $\alpha = 1$, `HasCaputoDerivAt` coincides with `HasDerivWithinAt` on $[0, \infty)$. -/
theorem hasCaputoDerivAt_one_iff {x : ℝ → ℝ} {y t : ℝ} :
    HasCaputoDerivAt 1 x y t ↔ HasDerivWithinAt x y (Ici 0) t := by
  rw [hasCaputoDerivAt_iff, show caputoPrimitive 1 x = fun u ↦ x u - x 0 from
    funext (caputoPrimitive_one x)]
  exact ⟨fun hx ↦ by simpa using hx.add_const (x 0), fun hx ↦ by simpa using hx.sub_const (x 0)⟩

/-- At $\alpha = 1$ and $t > 0$, `caputoDeriv 1 x t = deriv x t`. -/
theorem caputoDeriv_one_of_pos (x : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv 1 x t = deriv x t := by
  rw [caputoDeriv_eq_deriv_of_pos 1 x ht,
    show caputoPrimitive 1 x = fun u ↦ x u - x 0 from funext (caputoPrimitive_one x),
    deriv_sub_const]

theorem hasCaputoDerivAt_const (α c t : ℝ) : HasCaputoDerivAt α (fun _ ↦ c) 0 t := by
  rw [hasCaputoDerivAt_iff,
    show caputoPrimitive α (fun _ ↦ c) = fun _ ↦ 0 from funext (caputoPrimitive_const α c)]
  exact hasDerivWithinAt_const t (Ici 0) 0

theorem caputoDifferentiableAt_const (α c t : ℝ) : CaputoDifferentiableAt α (fun _ ↦ c) t :=
  (hasCaputoDerivAt_const α c t).caputoDifferentiableAt

@[simp] theorem caputoDeriv_const (α c t : ℝ) : caputoDeriv α (fun _ ↦ c) t = 0 := by
  rw [caputoDeriv_def,
    show caputoPrimitive α (fun _ ↦ c) = Function.const ℝ (0 : ℝ) from
      funext (caputoPrimitive_const α c)]
  exact congrFun (derivWithin_const (Ici (0 : ℝ)) (0 : ℝ)) t

theorem HasCaputoDerivAt.neg {α y t : ℝ} {x : ℝ → ℝ} (h : HasCaputoDerivAt α x y t) :
    HasCaputoDerivAt α (-x) (-y) t := by
  rw [hasCaputoDerivAt_iff,
    show caputoPrimitive α (-x) = -caputoPrimitive α x from funext (caputoPrimitive_neg α x)]
  exact HasDerivWithinAt.neg h

theorem CaputoDifferentiableAt.neg {α t : ℝ} {x : ℝ → ℝ} (h : CaputoDifferentiableAt α x t) :
    CaputoDifferentiableAt α (-x) t := by
  rw [caputoDifferentiableAt_iff,
    show caputoPrimitive α (-x) = -caputoPrimitive α x from funext (caputoPrimitive_neg α x)]
  exact DifferentiableWithinAt.neg h

@[simp, grind =] theorem caputoDeriv_neg (α : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    caputoDeriv α (-x) t = -caputoDeriv α x t := by
  rw [caputoDeriv_def, caputoDeriv_def,
    show caputoPrimitive α (-x) = -caputoPrimitive α x from funext (caputoPrimitive_neg α x),
    derivWithin.neg]

theorem HasCaputoDerivAt.smul {α y t : ℝ} {x : ℝ → ℝ} (c : ℝ) (h : HasCaputoDerivAt α x y t) :
    HasCaputoDerivAt α (c • x) (c * y) t := by
  rw [hasCaputoDerivAt_iff,
    show caputoPrimitive α (c • x) = fun u ↦ c * caputoPrimitive α x u from
      funext (caputoPrimitive_smul α c x)]
  exact h.const_mul c

theorem HasCaputoDerivAt.const_mul {α y t : ℝ} {x : ℝ → ℝ} (c : ℝ) (h : HasCaputoDerivAt α x y t) :
    HasCaputoDerivAt α (fun u ↦ c * x u) (c * y) t := h.smul c

theorem CaputoDifferentiableAt.smul {α t : ℝ} {x : ℝ → ℝ} (c : ℝ)
    (h : CaputoDifferentiableAt α x t) : CaputoDifferentiableAt α (c • x) t :=
  (h.hasCaputoDerivAt.smul c).caputoDifferentiableAt

@[simp, grind =] theorem caputoDeriv_smul (α c : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    caputoDeriv α (c • x) t = c * caputoDeriv α x t := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, zero_mul]; exact caputoDeriv_const α 0 t
  · by_cases hd : DifferentiableWithinAt ℝ (caputoPrimitive α x) (Ici 0) t
    · rw [caputoDeriv_def, caputoDeriv_def,
        show caputoPrimitive α (c • x) = c • caputoPrimitive α x from
          funext (caputoPrimitive_smul α c x),
        derivWithin_const_smul c hd, smul_eq_mul]
    · have hd' : ¬ DifferentiableWithinAt ℝ (caputoPrimitive α (c • x)) (Ici 0) t :=
        fun h ↦ hd <| by
          rw [show caputoPrimitive α x = c⁻¹ • caputoPrimitive α (c • x) by
            ext u; simp [caputoPrimitive_smul, inv_mul_cancel_left₀ hc]]
          exact h.const_smul c⁻¹
      rw [caputoDeriv_def, caputoDeriv_def, derivWithin_zero_of_not_differentiableWithinAt hd,
        derivWithin_zero_of_not_differentiableWithinAt hd', mul_zero]

theorem caputoDeriv_const_mul (α c : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    caputoDeriv α (fun u ↦ c * x u) t = c * caputoDeriv α x t := caputoDeriv_smul α c x t

theorem HasCaputoDerivAt.add_of_continuousOn_Icc {α T y₁ y₂ t : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hα : α ≤ 1) (hx₁ : ContinuousOn x₁ (Icc 0 T)) (hx₂ : ContinuousOn x₂ (Icc 0 T))
    (ht : t < T) (h₁ : HasCaputoDerivAt α x₁ y₁ t) (h₂ : HasCaputoDerivAt α x₂ y₂ t) :
    HasCaputoDerivAt α (x₁ + x₂) (y₁ + y₂) t := by
  rw [hasCaputoDerivAt_iff]
  exact (h₁.add h₂).congr_of_eventuallyEq
    (nhdsWithin_le_nhds <| Filter.mem_of_superset (Iio_mem_nhds ht) fun _ hu ↦
      caputoPrimitive_add_of_continuousOn_Icc hα hx₁ hx₂ (le_of_lt hu))
    (caputoPrimitive_add_of_continuousOn_Icc hα hx₁ hx₂ ht.le)

theorem HasCaputoDerivAt.add {α y₁ y₂ t : ℝ} {x₁ x₂ : ℝ → ℝ} (hα : α ≤ 1)
    (hx₁ : ContinuousOn x₁ (Ici 0)) (hx₂ : ContinuousOn x₂ (Ici 0))
    (h₁ : HasCaputoDerivAt α x₁ y₁ t) (h₂ : HasCaputoDerivAt α x₂ y₂ t) :
    HasCaputoDerivAt α (x₁ + x₂) (y₁ + y₂) t :=
  h₁.add_of_continuousOn_Icc (T := max (t + 1) 1) hα
    (hx₁.mono Icc_subset_Ici_self) (hx₂.mono Icc_subset_Ici_self)
    (lt_of_lt_of_le (lt_add_one t) (le_max_left _ _)) h₂

theorem HasCaputoDerivAt.sub {α y₁ y₂ t : ℝ} {x₁ x₂ : ℝ → ℝ} (hα : α ≤ 1)
    (hx₁ : ContinuousOn x₁ (Ici 0)) (hx₂ : ContinuousOn x₂ (Ici 0))
    (h₁ : HasCaputoDerivAt α x₁ y₁ t) (h₂ : HasCaputoDerivAt α x₂ y₂ t) :
    HasCaputoDerivAt α (x₁ - x₂) (y₁ - y₂) t := by
  simpa [sub_eq_add_neg] using h₁.add hα hx₁ hx₂.neg h₂.neg

theorem CaputoDifferentiableAt.add {α t : ℝ} {x₁ x₂ : ℝ → ℝ} (hα : α ≤ 1)
    (hx₁ : ContinuousOn x₁ (Ici 0)) (hx₂ : ContinuousOn x₂ (Ici 0))
    (h₁ : CaputoDifferentiableAt α x₁ t) (h₂ : CaputoDifferentiableAt α x₂ t) :
    CaputoDifferentiableAt α (x₁ + x₂) t :=
  (h₁.hasCaputoDerivAt.add hα hx₁ hx₂ h₂.hasCaputoDerivAt).caputoDifferentiableAt

theorem CaputoDifferentiableAt.sub {α t : ℝ} {x₁ x₂ : ℝ → ℝ} (hα : α ≤ 1)
    (hx₁ : ContinuousOn x₁ (Ici 0)) (hx₂ : ContinuousOn x₂ (Ici 0))
    (h₁ : CaputoDifferentiableAt α x₁ t) (h₂ : CaputoDifferentiableAt α x₂ t) :
    CaputoDifferentiableAt α (x₁ - x₂) t := by
  simpa [sub_eq_add_neg] using h₁.add hα hx₁ hx₂.neg h₂.neg

theorem caputoDeriv_add {α t : ℝ} {x₁ x₂ : ℝ → ℝ} (hα : α ≤ 1) (ht : 0 ≤ t)
    (hx₁ : ContinuousOn x₁ (Ici 0)) (hx₂ : ContinuousOn x₂ (Ici 0))
    (h₁ : CaputoDifferentiableAt α x₁ t) (h₂ : CaputoDifferentiableAt α x₂ t) :
    caputoDeriv α (x₁ + x₂) t = caputoDeriv α x₁ t + caputoDeriv α x₂ t :=
  (h₁.hasCaputoDerivAt.add hα hx₁ hx₂ h₂.hasCaputoDerivAt).caputoDeriv ht

theorem caputoDeriv_sub {α t : ℝ} {x₁ x₂ : ℝ → ℝ} (hα : α ≤ 1) (ht : 0 ≤ t)
    (hx₁ : ContinuousOn x₁ (Ici 0)) (hx₂ : ContinuousOn x₂ (Ici 0))
    (h₁ : CaputoDifferentiableAt α x₁ t) (h₂ : CaputoDifferentiableAt α x₂ t) :
    caputoDeriv α (x₁ - x₂) t = caputoDeriv α x₁ t - caputoDeriv α x₂ t :=
  (h₁.hasCaputoDerivAt.sub hα hx₁ hx₂ h₂.hasCaputoDerivAt).caputoDeriv ht

theorem hasCaputoDerivAt_sum {ι : Type*} {α t : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    {g : ι → ℝ} (hα : α ≤ 1) (hf : ∀ i ∈ s, ContinuousOn (f i) (Ici 0))
    (hd : ∀ i ∈ s, HasCaputoDerivAt α (f i) (g i) t) :
    HasCaputoDerivAt α (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, g i) t := by
  classical
  have hmain : ContinuousOn (fun u ↦ ∑ i ∈ s, f i u) (Ici 0) ∧
      HasCaputoDerivAt α (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, g i) t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨continuousOn_const, by simpa using hasCaputoDerivAt_const α 0 t⟩
    | insert i s his ih =>
      obtain ⟨hcs, hds⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))
      rw [show (fun u ↦ ∑ j ∈ insert i s, f j u) = f i + fun u ↦ ∑ j ∈ s, f j u from
        funext fun _ ↦ Finset.sum_insert his, Finset.sum_insert his]
      exact ⟨(hf i (Finset.mem_insert_self i s)).add hcs,
        (hd i (Finset.mem_insert_self i s)).add hα (hf i (Finset.mem_insert_self i s)) hcs hds⟩
  exact hmain.2

theorem caputoDeriv_sum {ι : Type*} {α t : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hα : α ≤ 1) (ht : 0 ≤ t) (hf : ∀ i ∈ s, ContinuousOn (f i) (Ici 0))
    (hd : ∀ i ∈ s, CaputoDifferentiableAt α (f i) t) :
    caputoDeriv α (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, caputoDeriv α (f i) t :=
  (hasCaputoDerivAt_sum s hα hf fun i hi ↦ (hd i hi).hasCaputoDerivAt).caputoDeriv ht

theorem hasCaputoDerivAt_congr_Icc {α T y t : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hxy : EqOn x₁ x₂ (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasCaputoDerivAt α x₁ y t ↔ HasCaputoDerivAt α x₂ y t := by
  have hev : caputoPrimitive α x₁ =ᶠ[𝓝 t] caputoPrimitive α x₂ :=
    Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2)
      (caputoPrimitive_congr_Icc (ht.1.trans ht.2).le hxy)
  rw [hasCaputoDerivAt_iff_hasDerivAt_of_pos ht.1, hasCaputoDerivAt_iff_hasDerivAt_of_pos ht.1]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩

theorem caputoDeriv_congr_Icc {α T t : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hxy : EqOn x₁ x₂ (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    caputoDeriv α x₁ t = caputoDeriv α x₂ t := by
  have hev : caputoPrimitive α x₁ =ᶠ[𝓝 t] caputoPrimitive α x₂ :=
    Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2)
      (caputoPrimitive_congr_Icc (ht.1.trans ht.2).le hxy)
  rw [caputoDeriv_eq_deriv_of_pos α x₁ ht.1, caputoDeriv_eq_deriv_of_pos α x₂ ht.1]
  exact hev.deriv_eq

theorem hasCaputoDerivAt_congr_Ici {α y t : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hxy : EqOn x₁ x₂ (Ici 0)) (ht : 0 ≤ t) :
    HasCaputoDerivAt α x₁ y t ↔ HasCaputoDerivAt α x₂ y t := by
  have heq : EqOn (caputoPrimitive α x₁) (caputoPrimitive α x₂) (Ici 0) :=
    fun _ hu ↦ caputoPrimitive_congr_Ici hxy hu
  rw [hasCaputoDerivAt_iff, hasCaputoDerivAt_iff]
  exact ⟨fun h ↦ h.congr heq.symm (heq ht).symm, fun h ↦ h.congr heq (heq ht)⟩

theorem caputoDeriv_congr_Ici {α t : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hxy : EqOn x₁ x₂ (Ici 0)) (ht : 0 ≤ t) :
    caputoDeriv α x₁ t = caputoDeriv α x₂ t := by
  have heq : EqOn (caputoPrimitive α x₁) (caputoPrimitive α x₂) (Ici 0) :=
    fun _ hu ↦ caputoPrimitive_congr_Ici hxy hu
  rw [caputoDeriv_def, caputoDeriv_def]; exact derivWithin_congr heq (heq ht)

/-- Coordinatewise Riemann–Liouville fractional integral on $\mathbb{R}^d$-valued functions. -/
noncomputable def vecRlIntegral {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i ↦ rlIntegral α (fun u ↦ x u i) t

lemma vecRlIntegral_def {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ) :
    vecRlIntegral α x t = fun i ↦ rlIntegral α (fun u ↦ x u i) t := rfl

@[simp, grind =] theorem vecRlIntegral_apply {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ)
    (i : Fin d) : vecRlIntegral α x t i = rlIntegral α (fun u ↦ x u i) t := rfl

@[simp, grind =] theorem vecRlIntegral_zero_right {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) :
    vecRlIntegral α x 0 = 0 := by ext i; simp

@[simp, grind =] theorem vecRlIntegral_zero {d : ℕ} (α t : ℝ) :
    vecRlIntegral α (0 : ℝ → Fin d → ℝ) t = 0 := by ext i; simp

/-- Coordinatewise regularized Caputo fractional derivative on $\mathbb{R}^d$-valued functions. -/
noncomputable def vecCaputoDeriv {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i ↦ caputoDeriv α (fun u ↦ x u i) t

lemma vecCaputoDeriv_def {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ) :
    vecCaputoDeriv α x t = fun i ↦ caputoDeriv α (fun u ↦ x u i) t := rfl

@[simp, grind =] theorem vecCaputoDeriv_apply {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ)
    (i : Fin d) : vecCaputoDeriv α x t i = caputoDeriv α (fun u ↦ x u i) t := rfl

/-- Coordinatewise `HasCaputoDerivAt` predicate on $\mathbb{R}^d$-valued functions. -/
def HasVecCaputoDerivAt {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (y : Fin d → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin d, HasCaputoDerivAt α (fun u ↦ x u i) (y i) t

lemma hasVecCaputoDerivAt_def {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (y : Fin d → ℝ) (t : ℝ) :
    HasVecCaputoDerivAt α x y t ↔ ∀ i : Fin d, HasCaputoDerivAt α (fun u ↦ x u i) (y i) t :=
  Iff.rfl

@[simp, grind =] theorem hasVecCaputoDerivAt_iff {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ}
    {y : Fin d → ℝ} :
    HasVecCaputoDerivAt α x y t ↔ ∀ i : Fin d, HasCaputoDerivAt α (fun u ↦ x u i) (y i) t :=
  Iff.rfl

/-- Coordinatewise `CaputoDifferentiableAt` predicate on $\mathbb{R}^d$-valued functions. -/
def VecCaputoDifferentiableAt {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin d, CaputoDifferentiableAt α (fun u ↦ x u i) t

lemma vecCaputoDifferentiableAt_def {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ) :
    VecCaputoDifferentiableAt α x t ↔ ∀ i : Fin d, CaputoDifferentiableAt α (fun u ↦ x u i) t :=
  Iff.rfl

@[simp, grind =] theorem vecCaputoDifferentiableAt_iff {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ} :
    VecCaputoDifferentiableAt α x t ↔ ∀ i : Fin d, CaputoDifferentiableAt α (fun u ↦ x u i) t :=
  Iff.rfl

theorem HasVecCaputoDerivAt.vecCaputoDifferentiableAt {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ}
    {y : Fin d → ℝ} (h : HasVecCaputoDerivAt α x y t) : VecCaputoDifferentiableAt α x t :=
  fun i ↦ (h i).caputoDifferentiableAt

theorem VecCaputoDifferentiableAt.hasVecCaputoDerivAt {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ}
    (h : VecCaputoDifferentiableAt α x t) : HasVecCaputoDerivAt α x (vecCaputoDeriv α x t) t :=
  fun i ↦ (h i).hasCaputoDerivAt

theorem HasVecCaputoDerivAt.vecCaputoDeriv {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ} {y : Fin d → ℝ}
    (ht : 0 ≤ t) (h : HasVecCaputoDerivAt α x y t) : vecCaputoDeriv α x t = y :=
  funext fun i ↦ (h i).caputoDeriv ht

theorem hasVecCaputoDerivAt_iff_vecCaputoDifferentiableAt_and_eq {d : ℕ} {α t : ℝ}
    {x : ℝ → Fin d → ℝ} {y : Fin d → ℝ} (ht : 0 ≤ t) :
    HasVecCaputoDerivAt α x y t ↔ VecCaputoDifferentiableAt α x t ∧ vecCaputoDeriv α x t = y :=
  ⟨fun h ↦ ⟨h.vecCaputoDifferentiableAt, h.vecCaputoDeriv ht⟩,
    fun ⟨hd, heq⟩ ↦ heq ▸ hd.hasVecCaputoDerivAt⟩

@[simp] theorem vecCaputoDeriv_const {d : ℕ} (α : ℝ) (c : Fin d → ℝ) (t : ℝ) :
    vecCaputoDeriv α (fun _ ↦ c) t = 0 := by ext i; simp

@[simp, grind =] theorem vecCaputoDeriv_neg {d : ℕ} (α : ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ) :
    vecCaputoDeriv α (-x) t = -vecCaputoDeriv α x t :=
  funext fun i ↦ caputoDeriv_neg α (fun u ↦ x u i) t

@[simp, grind =] theorem vecCaputoDeriv_smul {d : ℕ} (α c : ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ) :
    vecCaputoDeriv α (c • x) t = c • vecCaputoDeriv α x t :=
  funext fun i ↦ caputoDeriv_const_mul α c (fun u ↦ x u i) t

theorem HasVecCaputoDerivAt.neg {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ} {y : Fin d → ℝ}
    (h : HasVecCaputoDerivAt α x y t) : HasVecCaputoDerivAt α (-x) (-y) t := fun i ↦ (h i).neg

theorem HasVecCaputoDerivAt.smul {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ} {y : Fin d → ℝ} (c : ℝ)
    (h : HasVecCaputoDerivAt α x y t) : HasVecCaputoDerivAt α (c • x) (c • y) t :=
  fun i ↦ (h i).const_mul c

theorem HasVecCaputoDerivAt.add {d : ℕ} {α t : ℝ} {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : Fin d → ℝ}
    (hα : α ≤ 1) (hx₁ : ContinuousOn x₁ (Ici 0)) (hx₂ : ContinuousOn x₂ (Ici 0))
    (h₁ : HasVecCaputoDerivAt α x₁ y₁ t) (h₂ : HasVecCaputoDerivAt α x₂ y₂ t) :
    HasVecCaputoDerivAt α (x₁ + x₂) (y₁ + y₂) t :=
  fun i ↦ (h₁ i).add hα ((continuous_apply i).comp_continuousOn hx₁)
    ((continuous_apply i).comp_continuousOn hx₂) (h₂ i)

theorem HasVecCaputoDerivAt.sub {d : ℕ} {α t : ℝ} {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : Fin d → ℝ}
    (hα : α ≤ 1) (hx₁ : ContinuousOn x₁ (Ici 0)) (hx₂ : ContinuousOn x₂ (Ici 0))
    (h₁ : HasVecCaputoDerivAt α x₁ y₁ t) (h₂ : HasVecCaputoDerivAt α x₂ y₂ t) :
    HasVecCaputoDerivAt α (x₁ - x₂) (y₁ - y₂) t :=
  fun i ↦ (h₁ i).sub hα ((continuous_apply i).comp_continuousOn hx₁)
    ((continuous_apply i).comp_continuousOn hx₂) (h₂ i)

/-- Sum of coordinates law ${}^C D_{0^+}^\alpha \big(\sum_{i=1}^d x_i\big) =
\sum_{i=1}^d {}^C D_{0^+}^\alpha x_i$. -/
theorem hasCaputoDerivAt_sum_vec {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ} {y : Fin d → ℝ}
    (hα : α ≤ 1) (hx : ContinuousOn x (Ici 0)) (hd : HasVecCaputoDerivAt α x y t) :
    HasCaputoDerivAt α (fun u ↦ ∑ i : Fin d, x u i) (∑ i : Fin d, y i) t :=
  hasCaputoDerivAt_sum Finset.univ hα
    (fun i _ ↦ (continuous_apply i).comp_continuousOn hx) (fun i _ ↦ hd i)

/-- Coordinate-sum formula for `caputoDeriv` of a vector trajectory. -/
theorem caputoDeriv_sum_vec {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ}
    (hα : α ≤ 1) (ht : 0 ≤ t) (hx : ContinuousOn x (Ici 0))
    (hd : VecCaputoDifferentiableAt α x t) :
    caputoDeriv α (fun u ↦ ∑ i : Fin d, x u i) t = ∑ i : Fin d, vecCaputoDeriv α x t i :=
  caputoDeriv_sum Finset.univ hα ht
    (fun i _ ↦ (continuous_apply i).comp_continuousOn hx) (fun i _ ↦ hd i)

/-! ### 3. Caputo–Volterra Equivalence and Local `α`-Hölder Regularity -/

private lemma hasDerivAt_setIntegral_Ioo {T t : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u ↦ ∫ s in Ioo 0 u, g s) (g t) t := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min T u)
  have hg_ext : Continuous (fun u ↦ g (clamp u)) :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le (ht.1.trans ht.2).le (min_le_left _ _)⟩
  have hclamp : ∀ u ∈ Icc 0 T, g (clamp u) = g u :=
    fun u hu ↦ by simp [clamp, min_eq_right hu.2, max_eq_right hu.1]
  have hd : HasDerivAt (fun u ↦ ∫ s in 0..u, g (clamp s)) (g (clamp t)) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_ext.intervalIntegrable 0 t)
      hg_ext.aestronglyMeasurable.stronglyMeasurableAtFilter hg_ext.continuousAt
  rw [hclamp t (Ioo_subset_Icc_self ht)] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    (hclamp s ⟨hs.1.le, hs.2.le.trans hu.2.le⟩).symm

theorem caputoPrimitive_eq_integral_of_volterra {α T : ℝ} {x g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hg : ContinuousOn g (Icc 0 T))
    (hvol : ∀ t ∈ Icc 0 T, x t = x 0 + rlIntegral α g t) {u : ℝ} (hu : u ∈ Icc 0 T) :
    caputoPrimitive α x u = ∫ s in Ioo 0 u, g s := by
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · rw [caputoPrimitive_one, hvol u hu, add_sub_cancel_left, rlIntegral_one]
  · rw [caputoPrimitive_of_ne_one hlt.ne,
      rlIntegral_congr (y := rlIntegral α g) fun s hs ↦ by
        rw [hvol s ⟨hs.1.le, hs.2.le.trans hu.2⟩, add_sub_cancel_left],
      rlIntegral_rlIntegral (sub_pos.mpr hlt) hα0 hg hu, sub_add_cancel, rlIntegral_one]

/-- **Scalar Caputo–Volterra equivalence** on $[0, T]$ for $\alpha \in (0, 1]$ and $T > 0$. -/
theorem hasCaputoDerivAt_iff_volterra {α T : ℝ} {x g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T)
    (hx : ContinuousOn x (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    (∀ t ∈ Ioo 0 T, HasCaputoDerivAt α x (g t) t) ↔
      (∀ t ∈ Icc 0 T, x t = x 0 + rlIntegral α g t) := by
  refine ⟨fun hderiv ↦ ?_, fun hvol t ht ↦ ?_⟩
  · let F : ℝ → ℝ := caputoPrimitive α x
    let G : ℝ → ℝ := fun u ↦ ∫ s in Ioo 0 u, g s
    have hF_cont : ContinuousOn F (Icc 0 T) := continuousOn_caputoPrimitive hα1 hT.le hx
    have hG_rl : G = rlIntegral 1 g := funext fun u ↦ (rlIntegral_one g u).symm
    have hG_cont : ContinuousOn G (Icc 0 T) := hG_rl ▸ continuousOn_rlIntegral one_pos hT.le hg
    have hFG_eq : ∀ u ∈ Icc 0 T, F u = G u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp [F, G]
      · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (fun w ↦ F w - G w) (fun _ ↦ 0) hu0
          ((hF_cont.sub hG_cont).mono (Icc_subset_Icc_right hu.2)) fun s hs ↦
            (((hasCaputoDerivAt_iff_hasDerivAt_of_pos hs.1).mp
              (hderiv s ⟨hs.1, hs.2.trans_le hu.2⟩)).sub
              (hasDerivAt_setIntegral_Ioo hg ⟨hs.1, hs.2.trans_le hu.2⟩)).congr_deriv
              (sub_self (g s))
        have hc' : (F u - G u) / u = 0 := by simpa [F, G] using hc.symm
        exact (div_eq_zero_iff.mp hc').elim sub_eq_zero.mp fun hu_zero ↦ absurd hu_zero hu0.ne'
    rcases eq_or_lt_of_le hα1 with rfl | hlt
    · exact fun t ht ↦ by simpa [F, G, sub_eq_iff_eq_add'] using hFG_eq t ht
    · let h : ℝ → ℝ := fun s ↦ x s - x 0 - rlIntegral α g s
      have hh_cont : ContinuousOn h (Icc 0 T) :=
        (hx.sub continuousOn_const).sub (continuousOn_rlIntegral hα0 hT.le hg)
      have hrl_zero : ∀ u ∈ Icc 0 T, rlIntegral (1 - α) h u = 0 := fun u hu ↦ by
        have h1 : ContinuousOn (fun s ↦ x s - x 0) (Icc 0 u) :=
          (hx.sub continuousOn_const).mono (Icc_subset_Icc_right hu.2)
        have h2 : ContinuousOn (rlIntegral α g) (Icc 0 u) :=
          (continuousOn_rlIntegral hα0 hT.le hg).mono (Icc_subset_Icc_right hu.2)
        rw [rlIntegral_sub_of_continuousOn (sub_pos.mpr hlt) h1 h2,
          rlIntegral_rlIntegral (sub_pos.mpr hlt) hα0 hg hu, sub_add_cancel,
          ← caputoPrimitive_of_ne_one hlt.ne x u, rlIntegral_one]
        exact sub_eq_zero.mpr (hFG_eq u hu)
      have hint_zero : ∀ y ∈ Icc 0 T, ∫ s in Ioo 0 y, h s = 0 := fun y hy ↦ by
        rw [← rlIntegral_one, show (1 : ℝ) = α + (1 - α) by ring,
          ← rlIntegral_rlIntegral hα0 (sub_pos.mpr hlt) hh_cont hy]
        exact (rlIntegral_congr (y := 0) fun u hu ↦
          hrl_zero u ⟨hu.1.le, hu.2.le.trans hy.2⟩).trans (rlIntegral_zero α y)
      have hh_Ioo : ∀ t ∈ Ioo 0 T, h t = 0 := fun t ht ↦
        (hasDerivAt_setIntegral_Ioo hh_cont ht).unique
          ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
            Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun y hy ↦
              hint_zero y (Ioo_subset_Icc_self hy))
      intro t ht
      have hh_t : h t = 0 := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp [h]
        · rcases lt_or_eq_of_le ht.2 with htT | ht_eq
          · exact hh_Ioo t ⟨ht0, htT⟩
          · subst ht_eq
            have hne : (𝓝[Ioo 0 t] t).NeBot := by
              rw [show Ioo (0 : ℝ) t = Ioi 0 ∩ Iio t from rfl,
                nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hT))]
              exact nhdsLT_neBot t
            exact tendsto_nhds_unique ((hh_cont t ⟨hT.le, le_rfl⟩).mono Ioo_subset_Icc_self)
              (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr
                (Eventually.of_forall fun s hs ↦ (hh_Ioo s hs).symm)))
      dsimp only [h] at hh_t; linarith
  · rw [hasCaputoDerivAt_iff_hasDerivAt_of_pos ht.1]
    exact (hasDerivAt_setIntegral_Ioo hg ht).congr_of_eventuallyEq
      (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun _ hu ↦
        caputoPrimitive_eq_integral_of_volterra hα0 hα1 hg hvol hu)

/-- Global scalar Caputo–Volterra equivalence on $[0, \infty)$ for $\alpha \in (0, 1]$. -/
theorem hasCaputoDerivAt_Ioi_iff_volterra {α : ℝ} {x g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : ContinuousOn x (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    (∀ t > 0, HasCaputoDerivAt α x (g t) t) ↔ (∀ t ≥ 0, x t = x 0 + rlIntegral α g t) :=
  ⟨fun hd t ht ↦ (hasCaputoDerivAt_iff_volterra (T := t + 1) hα0 hα1 (by linarith)
      (hx.mono Icc_subset_Ici_self) (hg.mono Icc_subset_Ici_self)).mp
      (fun s hs ↦ hd s hs.1) t ⟨ht, by linarith⟩,
    fun hvol t ht ↦ (hasCaputoDerivAt_iff_volterra (T := t + 1) hα0 hα1 (by linarith)
      (hx.mono Icc_subset_Ici_self) (hg.mono Icc_subset_Ici_self)).mpr
      (fun s hs ↦ hvol s hs.1) t ⟨ht, by linarith⟩⟩

/-- Vector Caputo–Volterra equivalence on $[0, T]$ for $\alpha \in (0, 1]$ and $T > 0$. -/
theorem hasVecCaputoDerivAt_iff_volterra {d : ℕ} {α T : ℝ} {x g : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T)
    (hx : ContinuousOn x (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    (∀ t ∈ Ioo 0 T, HasVecCaputoDerivAt α x (g t) t) ↔
      (∀ t ∈ Icc 0 T, x t = x 0 + vecRlIntegral α g t) := by
  have hcoord := fun i : Fin d ↦ hasCaputoDerivAt_iff_volterra hα0 hα1 hT
    ((continuous_apply i).comp_continuousOn hx) ((continuous_apply i).comp_continuousOn hg)
  exact ⟨fun hd t ht ↦ funext fun i ↦ (hcoord i).mp (fun s hs ↦ hd s hs i) t ht,
    fun hvol t ht i ↦ (hcoord i).mpr (fun s hs ↦ congrFun (hvol s hs) i) t ht⟩

/-- Global vector Caputo–Volterra equivalence on $[0, \infty)$ for $\alpha \in (0, 1]$. -/
theorem hasVecCaputoDerivAt_Ioi_iff_volterra {d : ℕ} {α : ℝ} {x g : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : ContinuousOn x (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    (∀ t > 0, HasVecCaputoDerivAt α x (g t) t) ↔ (∀ t ≥ 0, x t = x 0 + vecRlIntegral α g t) :=
  ⟨fun hd t ht ↦ (hasVecCaputoDerivAt_iff_volterra (T := t + 1) hα0 hα1 (by linarith)
      (hx.mono Icc_subset_Ici_self) (hg.mono Icc_subset_Ici_self)).mp
      (fun s hs ↦ hd s hs.1) t ⟨ht, by linarith⟩,
    fun hvol t ht ↦ (hasVecCaputoDerivAt_iff_volterra (T := t + 1) hα0 hα1 (by linarith)
      (hx.mono Icc_subset_Ici_self) (hg.mono Icc_subset_Ici_self)).mpr
      (fun s hs ↦ hvol s hs.1) t ⟨ht, by linarith⟩⟩

private lemma abs_rlIntegral_sub_le_of_le {α T M u v : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hg : ContinuousOn g (Icc 0 T))
    (hM0 : 0 ≤ M) (hM : ∀ s ∈ Icc 0 T, |g s| ≤ M)
    (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (huv : u ≤ v) :
    |rlIntegral α g v - rlIntegral α g u| ≤ (2 * M / Real.Gamma (α + 1)) * (v - u) ^ α := by
  rcases eq_or_lt_of_le huv with rfl | hlt_uv
  · simp [Real.zero_rpow hα0.ne']
  · rcases eq_or_lt_of_le hα1 with rfl | hlt_α
    · rw [rlIntegral_one, rlIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.1,
        ← intervalIntegral.integral_of_le hu.1]
      have hIu : IntervalIntegrable g volume 0 u :=
        (hg.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
      have hIuv : IntervalIntegrable g volume u v :=
        (hg.mono (Icc_subset_Icc hu.1 hv.2)).intervalIntegrable_of_Icc hlt_uv.le
      rw [← intervalIntegral.integral_add_adjacent_intervals hIu hIuv, add_sub_cancel_left]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := M)
        (f := g) fun s hs ↦ by
          rw [uIoc_of_le huv] at hs
          simpa [Real.norm_eq_abs] using hM s ⟨hu.1.trans hs.1.le, hs.2.trans hv.2⟩
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt_uv)] at h1
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one, Real.rpow_one]
      linarith [mul_nonneg hM0 (sub_pos.mpr hlt_uv).le]
    · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
      have hG1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα0.ne'
      have hint_rpow_v : IntervalIntegrable (fun s : ℝ ↦ (v - s) ^ (α - 1)) volume 0 v := by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := v)
          (r := α - 1) (by linarith)).comp_sub_left v).symm
      have hint_rpow_u : IntervalIntegrable (fun s : ℝ ↦ (u - s) ^ (α - 1)) volume 0 u := by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := u)
          (r := α - 1) (by linarith)).comp_sub_left u).symm
      have huIcc_sub : uIcc 0 u ⊆ uIcc 0 v ∧ uIcc u v ⊆ uIcc 0 v := by
        rw [uIcc_of_le hu.1, uIcc_of_le huv, uIcc_of_le hv.1]
        exact ⟨Icc_subset_Icc_right huv, Icc_subset_Icc_left hu.1⟩
      have hint_v_0u := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1).mp
        (hint_rpow_v.mono_set huIcc_sub.1)
      have hint_v_uv := (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).mp
        (hint_rpow_v.mono_set huIcc_sub.2)
      have hint_u_0u := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1).mp hint_rpow_u
      have hgv_int : IntervalIntegrable (fun s : ℝ ↦ ((v - s) ^ (α - 1) / Real.Gamma α) * g s)
          volume 0 v := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv.1]
        simpa [smul_eq_mul] using MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα0
          (hg.mono (Icc_subset_Icc_right hv.2))
      have hgu_int : IntegrableOn (fun s : ℝ ↦ ((u - s) ^ (α - 1) / Real.Gamma α) * g s)
          (Ioo 0 u) := by
        simpa [smul_eq_mul] using MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα0
          (hg.mono (Icc_subset_Icc_right hu.2))
      have hgv_0u := hgv_int.mono_set huIcc_sub.1
      have hgv_uv := hgv_int.mono_set huIcc_sub.2
      have hsplit : rlIntegral α g v - rlIntegral α g u =
          (∫ s in Ioo 0 u, (((v - s) ^ (α - 1) - (u - s) ^ (α - 1)) / Real.Gamma α) * g s) +
            ∫ s in Ioo u v, ((v - s) ^ (α - 1) / Real.Gamma α) * g s := by
        rw [rlIntegral_def, rlIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
          MeasureTheory.riemannLiouvilleIntegral_def]
        simp only [smul_eq_mul]
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.1,
          ← intervalIntegral.integral_add_adjacent_intervals hgv_0u hgv_uv,
          intervalIntegral.integral_of_le hu.1, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo,
          add_sub_right_comm, ← integral_sub ((intervalIntegrable_iff_integrableOn_Ioo_of_le
            hu.1).mp hgv_0u) hgu_int]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      have hbnd1 : |∫ s in Ioo 0 u, (((v - s) ^ (α - 1) - (u - s) ^ (α - 1)) / Real.Gamma α) * g s|
          ≤ (M / Real.Gamma (α + 1)) * (v - u) ^ α := by
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure, abs_zero, sub_zero]
          exact mul_nonneg (div_nonneg hM0 (Real.Gamma_pos_of_pos (by linarith)).le)
            (Real.rpow_nonneg hv.1 α)
        · have hdom1 : IntegrableOn
              (fun s : ℝ ↦ (M / Real.Gamma α) * ((u - s) ^ (α - 1) - (v - s) ^ (α - 1)))
              (Ioo 0 u) := (hint_u_0u.sub hint_v_0u).const_mul _
          have hle1_raw := norm_integral_le_of_norm_le
            (f := fun s : ℝ ↦ (((v - s) ^ (α - 1) - (u - s) ^ (α - 1)) / Real.Gamma α) * g s)
            hdom1 ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
              have hus : 0 < u - s := sub_pos.mpr hs.2
              have hvs : 0 < v - s := hus.trans_le (sub_le_sub_right huv s)
              have hrpow_le : (v - s) ^ (α - 1) ≤ (u - s) ^ (α - 1) := by
                rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hvs.le, Real.rpow_neg hus.le]
                exact inv_anti₀ (Real.rpow_pos_of_pos hus _)
                  (Real.rpow_le_rpow hus.le (sub_le_sub_right huv s) (by linarith))
              rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hG, abs_sub_comm,
                abs_of_nonneg (sub_nonneg.mpr hrpow_le)]
              calc ((u - s) ^ (α - 1) - (v - s) ^ (α - 1)) / Real.Gamma α * |g s|
                  ≤ ((u - s) ^ (α - 1) - (v - s) ^ (α - 1)) / Real.Gamma α * M :=
                    mul_le_mul_of_nonneg_left (hM s ⟨hs.1.le, hs.2.le.trans hu.2⟩)
                      (div_nonneg (sub_nonneg.mpr hrpow_le) hG.le)
                _ = M / Real.Gamma α * ((u - s) ^ (α - 1) - (v - s) ^ (α - 1)) := by ring)
          rw [Real.norm_eq_abs, integral_const_mul, integral_sub hint_u_0u hint_v_0u] at hle1_raw
          have heval_u : ∫ s in Ioo 0 u, (u - s) ^ (α - 1) = u ^ α / α := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu0.le,
              intervalIntegral.integral_comp_sub_left (fun w ↦ w ^ (α - 1)) u, sub_self, sub_zero,
              integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα0.ne',
              sub_zero]
          have heval_v : ∫ s in Ioo 0 u, (v - s) ^ (α - 1) = (v ^ α - (v - u) ^ α) / α := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu0.le,
              intervalIntegral.integral_comp_sub_left (fun w ↦ w ^ (α - 1)) v, sub_zero,
              integral_rpow (Or.inl (by linarith)), sub_add_cancel]
          rw [heval_u, heval_v] at hle1_raw
          refine hle1_raw.trans ?_
          have huv_rpow : u ^ α ≤ v ^ α := Real.rpow_le_rpow hu0.le huv hα0.le
          have hsub_le : u ^ α / α - (v ^ α - (v - u) ^ α) / α ≤ (v - u) ^ α / α := by
            rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hα0.le
          calc M / Real.Gamma α * (u ^ α / α - (v ^ α - (v - u) ^ α) / α)
              ≤ M / Real.Gamma α * ((v - u) ^ α / α) :=
                mul_le_mul_of_nonneg_left hsub_le (div_nonneg hM0 hG.le)
            _ = (M / Real.Gamma (α + 1)) * (v - u) ^ α := by rw [hG1]; field_simp [hα0.ne', hG.ne']
      have hbnd2 : |∫ s in Ioo u v, ((v - s) ^ (α - 1) / Real.Gamma α) * g s|
          ≤ (M / Real.Gamma (α + 1)) * (v - u) ^ α := by
        have hdom2 : IntegrableOn (fun s : ℝ ↦ (M / Real.Gamma α) * (v - s) ^ (α - 1))
            (Ioo u v) := hint_v_uv.const_mul _
        have hle2_raw := norm_integral_le_of_norm_le
          (f := fun s : ℝ ↦ ((v - s) ^ (α - 1) / Real.Gamma α) * g s) hdom2
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            have hvs : 0 < v - s := sub_pos.mpr hs.2
            rw [Real.norm_eq_abs, abs_mul, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos hvs _), abs_of_pos hG]
            calc (v - s) ^ (α - 1) / Real.Gamma α * |g s|
                ≤ (v - s) ^ (α - 1) / Real.Gamma α * M :=
                  mul_le_mul_of_nonneg_left (hM s ⟨hu.1.trans hs.1.le, hs.2.le.trans hv.2⟩)
                    (by positivity)
              _ = M / Real.Gamma α * (v - s) ^ (α - 1) := by ring)
        have heval_uv : ∫ s in Ioo u v, (v - s) ^ (α - 1) = (v - u) ^ α / α := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv,
            intervalIntegral.integral_comp_sub_left (fun w ↦ w ^ (α - 1)) v, sub_self,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα0.ne',
            sub_zero]
        rw [Real.norm_eq_abs, integral_const_mul, heval_uv] at hle2_raw
        exact hle2_raw.trans_eq (by rw [hG1]; field_simp [hα0.ne', hG.ne'])
      rw [hsplit]
      exact (abs_add_le _ _).trans ((add_le_add hbnd1 hbnd2).trans_eq (by ring))

/-- Quantitative $\alpha$-Hölder estimate for `rlIntegral α g` on $[0, T]$. -/
theorem abs_rlIntegral_sub_le_of_bound {α T M u v : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hg : ContinuousOn g (Icc 0 T))
    (hM0 : 0 ≤ M) (hM : ∀ s ∈ Icc 0 T, |g s| ≤ M) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) :
    |rlIntegral α g u - rlIntegral α g v| ≤ (2 * M / Real.Gamma (α + 1)) * |u - v| ^ α := by
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm (rlIntegral α g u), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact abs_rlIntegral_sub_le_of_le hα0 hα1 hg hM0 hM hu hv huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact abs_rlIntegral_sub_le_of_le hα0 hα1 hg hM0 hM hv hu hvu

/-- **Local $\alpha$-Hölder continuity of `rlIntegral α g` on $[0, T]$** for $\alpha \in (0, 1]$ and
continuous $g$. -/
theorem abs_rlIntegral_sub_le {α T : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hg : ContinuousOn g (Icc 0 T)) :
    ∃ C ≥ 0, ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
      |rlIntegral α g u - rlIntegral α g v| ≤ C * |u - v| ^ α := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, le_rfl, fun _ hu _ _ ↦ absurd (hu.1.trans hu.2) (not_le.mpr hT)⟩
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, hT⟩)
    exact ⟨2 * M / Real.Gamma (α + 1),
      div_nonneg (by linarith) (Real.Gamma_pos_of_pos (by linarith)).le,
      fun u hu v hv ↦ abs_rlIntegral_sub_le_of_bound hα0 hα1 hg hM0
        (fun s hs ↦ by simpa [Real.norm_eq_abs] using hM s hs) hu hv⟩

end Papers.arxiv_2410_09370
