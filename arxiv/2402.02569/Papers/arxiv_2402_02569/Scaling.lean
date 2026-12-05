module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Bai, Yuxing Liu, Luo Luo, "On the
   Complexity of Finite-Sum Smooth Optimization under the Polyak-{\L}ojasiewicz Condition",
   arXiv:2402.02569v1, https://arxiv.org/abs/2402.02569v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02569.OracleModels
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Block-Lifting, Scaling, and Smoothness Technical Lemmas (`arXiv:2402.02569v1`)

This module proves the foundational structural and technical lemmas shared across the single-machine
lower bounds (Section 3), decentralized lower bounds (Section 4), and decentralized algorithms
(Section 5 and Appendix C) of `arXiv:2402.02569v1`:

- **Lemma 3.2**: orthogonal block-coordinate lifting
  $f_i(\mathbf{x}) = g(\mathbf{U}^{(i)}\mathbf{x})$ preserves smoothness, yields
  $(\hat{L}/\sqrt{n})$-mean-squared smoothness, and gives $(\hat{\mu}/n)$-PL on the finite-sum
  objective with unchanged optimality gap at $\mathbf{0}$.
- **Lemma 3.3**: positive rescaling $\hat{g}(\mathbf{x}) = \alpha g(\beta
  \mathbf{x})$ scales smoothness and PL parameters by $\alpha \beta^2$ and optimality gap by
  $\alpha$.
- **Lemma C.2**: $\|\mathbf{X} - \mathbf{1}\bar{\mathbf{x}}\| \le
  \|\mathbf{X}\|$.
- **Lemma C.3**: $L$-mean-squared smoothness implies $L$-smoothness of
  $f = \frac{1}{n}\sum_{i=1}^n f_i$ and $(\sqrt{n} L)$-smoothness of each $f_i$.
- **Lemma C.4**: inexact gradient-step decrease inequality for $L$-smooth
  functions (citing Li et al., ICML 2021, Lemma 2).

## Main declarations

- `Papers.arxiv_2402_02569.blockProj`, `blockEmbed`, `blockAssemble`: orthogonal block-coordinate
  operators $\mathbf{U}^{(i)}$ on $\mathbb{R}^{mn}$.
- `Papers.arxiv_2402_02569.finite_sum_block_smooth_pl`: Lemma 3.2.
- `Papers.arxiv_2402_02569.scale_smooth_pl`: Lemma 3.3.
- `Papers.arxiv_2402_02569.norm_sub_onesMul_meanVec_le`: Lemma C.2.
- `Papers.arxiv_2402_02569.meanSquaredSmooth_imp_smooth`: Lemma C.3.
- `Papers.arxiv_2402_02569.smooth_step_decrease`: Lemma C.4.

## Source correspondence

- `main.tex`, lines 330--341, 761--828 (Lemmas 3.2 and 3.3).
- `main.tex`, lines 1246--1277 (Lemmas C.2, C.3, and C.4).

## Formalization Notes

None in this module (minor display typos $\inf_{y \in \mathbb{R}}$ on line 333, $\mathbf{X} =
\frac{1}{n}\mathbf{1}^\top \mathbf{X}$ on line 1247, and $L \|\mathbf{x} - \mathbf{y}\|^2$ on
line 1259 are stated with their intended types/exponents).
-/

public section

namespace Papers.arxiv_2402_02569

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

/-! ### Block lifting Lemma 3.2 -/

theorem block_index_lt {m n : ℕ} (i : Fin n) (j : Fin m) :
    i.val * m + j.val < m * n := by
  have hi : i.val + 1 ≤ n := Nat.succ_le_of_lt i.isLt
  calc
    i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right m hi
    _ = m * n := Nat.mul_comm n m

theorem div_lt_of_lt_mul {k m n : ℕ} (hm : 0 < m) (hk : k < m * n) :
    k / m < n :=
  (Nat.div_lt_iff_lt_mul hm).mpr (by linarith [Nat.mul_comm m n])

/-- Orthogonal block-coordinate projection $\mathbf{U}^{(i)} : \mathbb{R}^{mn} \to \mathbb{R}^m$
extracting the $i$-th block of $m$ coordinates. -/
noncomputable def blockProj (m n : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin m ↦ x ⟨i.val * m + j.val, block_index_lt i j⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem blockProj_apply (m n : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (m * n))) (j : Fin m) :
    blockProj m n i x j = x ⟨i.val * m + j.val, block_index_lt i j⟩ := by rfl

/-- Orthogonal block-coordinate embedding $(\mathbf{U}^{(i)})^\top : \mathbb{R}^m \to
\mathbb{R}^{mn}$ placing a vector in the $i$-th block of $m$ coordinates and zero elsewhere. -/
noncomputable def blockEmbed (m n : ℕ) (i : Fin n) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m * n)) :=
  WithLp.toLp 2 fun k : Fin (m * n) ↦
    if h : i.val * m ≤ k.val ∧ k.val < i.val * m + m then
      v ⟨k.val - i.val * m, by omega⟩
    else 0

theorem blockEmbed_apply (m n : ℕ) (i : Fin n) (v : EuclideanSpace ℝ (Fin m)) (k : Fin (m * n)) :
    blockEmbed m n i v k =
      if h : i.val * m ≤ k.val ∧ k.val < i.val * m + m then
        v ⟨k.val - i.val * m, by omega⟩
      else 0 := by rfl

@[simp]
theorem blockEmbed_apply_same (m n : ℕ) (i : Fin n) (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    blockEmbed m n i v ⟨i.val * m + j.val, block_index_lt i j⟩ = v j := by
  have h : i.val * m ≤ i.val * m + j.val ∧ i.val * m + j.val < i.val * m + m :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  rw [blockEmbed_apply]
  simp only [h, and_self, ↓reduceDIte]
  have hj_eq : (⟨i.val * m + j.val - i.val * m, by omega⟩ : Fin m) = j := Fin.ext (by simp)
  rw [hj_eq]

theorem blockEmbed_apply_other (m n : ℕ) {i i' : Fin n} (hne : i ≠ i')
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    blockEmbed m n i v ⟨i'.val * m + j.val, block_index_lt i' j⟩ = 0 := by
  have hnot : ¬ (i.val * m ≤ i'.val * m + j.val ∧ i'.val * m + j.val < i.val * m + m) := by
    rintro ⟨h1, h2⟩
    have hij : i.val ≠ i'.val := Fin.val_ne_of_ne hne
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i.val + 1) * m ≤ i'.val * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
      have hlin : i.val * m + m ≤ i'.val * m := by linarith
      omega
    · have hle : (i'.val + 1) * m ≤ i.val * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hgt)
      have hlin : i'.val * m + m ≤ i.val * m := by linarith
      have hj : j.val < m := j.isLt
      omega
  rw [blockEmbed_apply]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot

theorem blockEmbed_sub (m n : ℕ) (i : Fin n) (u w : EuclideanSpace ℝ (Fin m)) :
    blockEmbed m n i u - blockEmbed m n i w = blockEmbed m n i (u - w) := by
  ext k
  change blockEmbed m n i u k - blockEmbed m n i w k = blockEmbed m n i (u - w) k
  simp only [blockEmbed_apply]
  split_ifs <;> simp

/-- Assembling $n$ vectors $y^{(0)}, \dots, y^{(n-1)} \in \mathbb{R}^m$ into a single vector in
$\mathbb{R}^{mn}$. -/
def blockAssemble (m n : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m * n)) :=
  WithLp.toLp 2 fun k : Fin (m * n) ↦
    if hm : 0 < m then
      y ⟨k.val / m, div_lt_of_lt_mul hm k.isLt⟩ ⟨k.val % m, Nat.mod_lt _ hm⟩
    else 0

theorem blockAssemble_apply (m n : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin m)) (k : Fin (m * n)) :
    blockAssemble m n y k =
      if hm : 0 < m then
        y ⟨k.val / m, div_lt_of_lt_mul hm k.isLt⟩ ⟨k.val % m, Nat.mod_lt _ hm⟩
      else 0 := by rfl

@[simp]
theorem blockProj_blockAssemble (m n : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    blockProj m n i (blockAssemble m n y) = y i := by
  ext j
  change blockProj m n i (blockAssemble m n y) j = y i j
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 j)
  rw [blockProj_apply, blockAssemble_apply]
  simp only [hm, ↓reduceDIte]
  have hdiv : (i.val * m + j.val) / m = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * m + j.val) % m = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hi_eq : (⟨(i.val * m + j.val) / m, div_lt_of_lt_mul hm (block_index_lt i j)⟩ : Fin n) =
      i := Fin.ext hdiv
  have hj_eq : (⟨(i.val * m + j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
  rw [hi_eq, hj_eq]

private def finMulEquiv {m n : ℕ} (hm : 0 < m) : Fin (m * n) ≃ Fin n × Fin m where
  toFun k := (⟨k.val / m, div_lt_of_lt_mul hm k.isLt⟩, ⟨k.val % m, Nat.mod_lt _ hm⟩)
  invFun p := ⟨p.1.val * m + p.2.val, block_index_lt p.1 p.2⟩
  left_inv k := Fin.ext <| by
    have := Nat.div_add_mod k.val m
    linarith [Nat.mul_comm m (k.val / m)]
  right_inv p := by
    rcases p with ⟨i, j⟩
    have hdiv : (i.val * m + j.val) / m = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * m + j.val) % m = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

private theorem sum_fin_mul_eq {m n : ℕ} (φ : Fin (m * n) → ℝ) :
    ∑ k : Fin (m * n), φ k =
      ∑ i : Fin n, ∑ j : Fin m, φ ⟨i.val * m + j.val, block_index_lt i j⟩ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finMulEquiv hm) φ
      (fun p ↦ φ ⟨p.1.val * m + p.2.val, block_index_lt p.1 p.2⟩) fun k ↦ ?_
    congr 1
    exact ((finMulEquiv hm).left_inv k).symm

private theorem euclidean_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ r ∈ s, v r) k = ∑ r ∈ s, v r k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem sum_norm_blockProj_sq (m n : ℕ) (x : EuclideanSpace ℝ (Fin (m * n))) :
    ∑ i : Fin n, ‖blockProj m n i x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [sum_fin_mul_eq]
  rfl

theorem inner_blockEmbed_eq (m n : ℕ) (i : Fin n) (v : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin (m * n))) :
    ⟪blockEmbed m n i v, y⟫ = ⟪v, blockProj m n i y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_fin_mul_eq]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change y ⟨i.val * m + j.val, block_index_lt i j⟩ *
        blockEmbed m n i v ⟨i.val * m + j.val, block_index_lt i j⟩ =
      blockProj m n i y j * v j
    rw [blockEmbed_apply_same, blockProj_apply]
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change y ⟨i'.val * m + j.val, block_index_lt i' j⟩ *
        blockEmbed m n i v ⟨i'.val * m + j.val, block_index_lt i' j⟩ = 0
    rw [blockEmbed_apply_other m n hne.symm v j, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem norm_blockEmbed_sq (m n : ℕ) (i : Fin n) (v : EuclideanSpace ℝ (Fin m)) :
    ‖blockEmbed m n i v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_blockEmbed_eq]
  have hproj : blockProj m n i (blockEmbed m n i v) = v := by
    ext j
    change blockProj m n i (blockEmbed m n i v) j = v j
    simp
  rw [hproj, real_inner_self_eq_norm_sq]

theorem norm_sum_blockEmbed_sq (m n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    ‖∑ i : Fin n, blockEmbed m n i (v i)‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [sum_fin_mul_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have heval : (∑ r : Fin n, blockEmbed m n r (v r)) ⟨i.val * m + j.val, block_index_lt i j⟩ =
      v i j := by
    rw [euclidean_sum_apply]
    rw [Finset.sum_eq_single i]
    · exact blockEmbed_apply_same m n i (v i) j
    · intro r _ hne
      exact blockEmbed_apply_other m n hne (v r) j
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  change ((∑ r : Fin n, blockEmbed m n r (v r)) ⟨i.val * m + j.val, block_index_lt i j⟩) ^ 2 =
    (v i j) ^ 2
  rw [heval]

theorem hasGradientAt_comp_blockProj {m n : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : Differentiable ℝ g) (i : Fin n) (x : EuclideanSpace ℝ (Fin (m * n))) :
    HasGradientAt (fun z ↦ g (blockProj m n i z))
      (blockEmbed m n i (gradient g (blockProj m n i x))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hg' : HasFDerivAt g (innerSL ℝ (gradient g (blockProj m n i x)))
      (blockProj m n i x) :=
    hasGradientAt_iff_hasFDerivAt.mp (hg (blockProj m n i x)).hasGradientAt
  have hcomp := hg'.comp x (blockProj m n i).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext y
  change inner ℝ (gradient g (blockProj m n i x)) (blockProj m n i y) =
    inner ℝ (blockEmbed m n i (gradient g (blockProj m n i x))) y
  exact (inner_blockEmbed_eq m n i _ y).symm

@[simp]
theorem gradient_comp_blockProj {m n : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : Differentiable ℝ g) (i : Fin n) (x : EuclideanSpace ℝ (Fin (m * n))) :
    gradient (fun z ↦ g (blockProj m n i z)) x =
      blockEmbed m n i (gradient g (blockProj m n i x)) :=
  (hasGradientAt_comp_blockProj hg i x).gradient

/-- Lifting an $\hat{L}$-smooth, $\hat{\mu}$-PL function $g : \mathbb{R}^m \to \mathbb{R}$ via
$f_i(\mathbf{x}) = g(\mathbf{U}^{(i)}\mathbf{x})$ produces an $(\hat{L}/\sqrt{n})$-mean-squared
smooth family whose finite-sum average $f$ is $(\hat{\mu}/n)$-PL with
$f(\mathbf{0}) - f^* = g(\mathbf{0}) - g^*$. -/
theorem finite_sum_block_smooth_pl {m n : ℕ} (hn : 0 < n) {Lhat muhat : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hsmooth : IsSmooth Lhat g) (hpl : IsPL muhat g) :
    let f : Fin n → EuclideanSpace ℝ (Fin (m * n)) → ℝ := fun i x ↦ g (blockProj m n i x)
    IsMeanSquaredSmooth (Lhat / Real.sqrt n) f ∧
      (∀ i : Fin n, IsSmooth Lhat (f i)) ∧
      IsPL (muhat / n) (TauCeti.finiteSumObj f) ∧
      optVal (TauCeti.finiteSumObj f) = optVal g ∧
      TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) = g 0 - optVal g := by
  intro f
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hf_diff : ∀ i : Fin n, Differentiable ℝ (f i) := fun i ↦
    hsmooth.differentiable.comp (blockProj m n i).differentiable
  have hf_smooth : ∀ i : Fin n, IsSmooth Lhat (f i) := by
    intro i
    rw [isSmooth_iff]
    refine ⟨hsmooth.nonneg, hf_diff i, fun x y ↦ ?_⟩
    simp only [f, gradient_comp_blockProj hsmooth.differentiable, blockEmbed_sub]
    have hnorm : ‖blockEmbed m n i
        (gradient g (blockProj m n i x) - gradient g (blockProj m n i y))‖ =
        ‖gradient g (blockProj m n i x) - gradient g (blockProj m n i y)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_blockEmbed_sq m n i _)
    rw [hnorm]
    calc
      ‖gradient g (blockProj m n i x) - gradient g (blockProj m n i y)‖
          ≤ Lhat * ‖blockProj m n i x - blockProj m n i y‖ := hsmooth.lipschitz _ _
      _ = Lhat * ‖blockProj m n i (x - y)‖ := by rw [map_sub]
      _ ≤ Lhat * ‖x - y‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hsmooth.nonneg
          have hle : ‖blockProj m n i (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
            rw [← sum_norm_blockProj_sq m n (x - y)]
            exact Finset.single_le_sum
              (f := fun r : Fin n ↦ ‖blockProj m n r (x - y)‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  have hms : IsMeanSquaredSmooth (Lhat / Real.sqrt n) f := by
    refine IsMeanSquaredSmooth.mk (div_nonneg hsmooth.nonneg hsqrt_pos.le) hf_diff fun x y ↦ ?_
    have hsum : ∑ i : Fin n, ‖gradient (f i) x - gradient (f i) y‖ ^ 2 ≤
        Lhat ^ 2 * ‖x - y‖ ^ 2 := by
      calc
        ∑ i : Fin n, ‖gradient (f i) x - gradient (f i) y‖ ^ 2
            = ∑ i : Fin n,
                ‖gradient g (blockProj m n i x) - gradient g (blockProj m n i y)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [f, gradient_comp_blockProj hsmooth.differentiable, blockEmbed_sub,
                norm_blockEmbed_sq]
        _ ≤ ∑ i : Fin n, Lhat ^ 2 * ‖blockProj m n i (x - y)‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 := hsmooth.lipschitz (blockProj m n i x) (blockProj m n i y)
              have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              simpa [mul_pow, map_sub] using h2
        _ = Lhat ^ 2 * ∑ i : Fin n, ‖blockProj m n i (x - y)‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = Lhat ^ 2 * ‖x - y‖ ^ 2 := by rw [sum_norm_blockProj_sq]
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) x - gradient (f i) y‖ ^ 2
          ≤ (n : ℝ)⁻¹ * (Lhat ^ 2 * ‖x - y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = (Lhat / Real.sqrt n) ^ 2 * ‖x - y‖ ^ 2 := by
          rw [div_pow, Real.sq_sqrt hn_pos.le]
          ring
  have hbdd_f : IsLowerBounded (TauCeti.finiteSumObj f) := by
    refine isLowerBounded_of_forall_le (c := optVal g) fun x ↦ ?_
    rw [TauCeti.finiteSumObj_def]
    have hle : ∑ _i : Fin n, optVal g ≤ ∑ i : Fin n, f i x :=
      Finset.sum_le_sum fun i _ ↦ hpl.isLowerBounded.optVal_le (blockProj m n i x)
    calc
      optVal g = (n : ℝ)⁻¹ * ∑ _i : Fin n, optVal g := by
        simp [Finset.sum_const, hn_pos.ne']
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
  have hopt_eq : optVal (TauCeti.finiteSumObj f) = optVal g := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨y, hy⟩ := exists_lt_of_optVal_lt hlt
      have hval : TauCeti.finiteSumObj f (blockAssemble m n fun _ ↦ y) = g y := by
        simp [TauCeti.finiteSumObj_def, f, Finset.sum_const, hn_pos.ne']
      have hlow := hbdd_f.optVal_le (blockAssemble m n fun _ ↦ y)
      linarith
    · rw [le_optVal_iff hbdd_f]
      intro x
      rw [TauCeti.finiteSumObj_def]
      have hle : ∑ _i : Fin n, optVal g ≤ ∑ i : Fin n, f i x :=
        Finset.sum_le_sum fun i _ ↦ hpl.isLowerBounded.optVal_le _
      calc
        optVal g = (n : ℝ)⁻¹ * ∑ _i : Fin n, optVal g := by
          simp [Finset.sum_const, hn_pos.ne']
        _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
  have hf_pl : IsPL (muhat / n) (TauCeti.finiteSumObj f) := by
    refine IsPL.mk (div_pos hpl.pos hn_pos) hbdd_f (differentiable_finiteSumObj hf_diff) fun x ↦ ?_
    rw [hopt_eq, gradient_finiteSumObj hf_diff x, TauCeti.finiteSumGrad_def]
    have hgrad_sq : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x‖ ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ‖gradient g (blockProj m n i x)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
      congr 1
      simp_rw [f, gradient_comp_blockProj hsmooth.differentiable]
      exact norm_sum_blockEmbed_sq m n (fun i ↦ gradient g (blockProj m n i x))
    rw [hgrad_sq, TauCeti.finiteSumObj_def]
    have hsum_pl : ∑ i : Fin n, (g (blockProj m n i x) - optVal g) ≤
        ∑ i : Fin n, ‖gradient g (blockProj m n i x)‖ ^ 2 / (2 * muhat) :=
      Finset.sum_le_sum fun i _ ↦ hpl.sub_optVal_le (blockProj m n i x)
    have hlhs : (n : ℝ)⁻¹ * ∑ i : Fin n, f i x - optVal g =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (g (blockProj m n i x) - optVal g) := by
      rw [Finset.sum_sub_distrib]
      simp only [f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hlhs]
    rw [← Finset.sum_div] at hsum_pl
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, (g (blockProj m n i x) - optVal g)
          ≤ (n : ℝ)⁻¹ * ((∑ i : Fin n, ‖gradient g (blockProj m n i x)‖ ^ 2) / (2 * muhat)) :=
            mul_le_mul_of_nonneg_left hsum_pl (inv_nonneg.mpr hn_pos.le)
      _ = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, ‖gradient g (blockProj m n i x)‖ ^ 2) /
            (2 * (muhat / n)) := by
            have hmu_ne : muhat ≠ 0 := hpl.pos.ne'
            field_simp [hn_pos.ne', hmu_ne]
  have hf0 : TauCeti.finiteSumObj f 0 = g 0 := by
    simp [TauCeti.finiteSumObj_def, f, map_zero, Finset.sum_const, hn_pos.ne']
  exact ⟨hms, hf_smooth, hf_pl, hopt_eq, by rw [hf0, hopt_eq]⟩

/-! ### Scaling Lemma 3.3 -/

/-- Gradient of the scaled function $\hat{g}(\mathbf{x}) = \alpha g(\beta \mathbf{x})$. -/
theorem hasGradientAt_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} (hg : Differentiable ℝ g) (α β : ℝ) (x : E) :
    HasGradientAt (fun z ↦ α * g (β • z)) ((α * β) • gradient g (β • x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsmul : HasFDerivAt (fun z : E ↦ β • z) (β • ContinuousLinearMap.id ℝ E) x :=
    (ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul β
  have hg' : HasFDerivAt g (innerSL ℝ (gradient g (β • x))) (β • x) :=
    hasGradientAt_iff_hasFDerivAt.mp (hg (β • x)).hasGradientAt
  have hcomp := (hg'.comp x hsmul).const_mul α
  refine hcomp.congr_fderiv ?_
  ext y
  change α * inner ℝ (gradient g (β • x)) (β • y) = inner ℝ ((α * β) • gradient g (β • x)) y
  rw [real_inner_smul_right, real_inner_smul_left]
  ring

@[scoped simp]
theorem gradient_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} (hg : Differentiable ℝ g) (α β : ℝ) (x : E) :
    gradient (fun z ↦ α * g (β • z)) x = (α * β) • gradient g (β • x) :=
  (hasGradientAt_scale hg α β x).gradient

/-- Scaling preserves lower boundedness and scales `optVal` for $\alpha \ge 0, \beta \neq 0$. -/
theorem optVal_scale {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → ℝ} (hbdd : IsLowerBounded g) {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≠ 0) :
    IsLowerBounded (fun x ↦ α * g (β • x)) ∧
      optVal (fun x ↦ α * g (β • x)) = α * optVal g := by
  have hbdd' : IsLowerBounded (fun x : E ↦ α * g (β • x)) :=
    isLowerBounded_of_forall_le fun x ↦ mul_le_mul_of_nonneg_left (hbdd.optVal_le (β • x)) hα
  refine ⟨hbdd', ?_⟩
  apply le_antisymm
  · rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hle0 := hbdd'.optVal_le (0 : E)
      have hzero : (0 : ℝ) * g (β • (0 : E)) = 0 := zero_mul _
      rw [hzero] at hle0
      have hge0 : 0 ≤ optVal (fun x : E ↦ (0 : ℝ) * g (β • x)) :=
        (@le_optVal_iff E ⟨0⟩ _ hbdd' 0).mpr (fun _ ↦ by simp)
      linarith
    · by_contra hlt
      push Not at hlt
      have hlt_div : optVal g < optVal (fun x ↦ α * g (β • x)) / α :=
        (lt_div_iff₀' hα_pos).mpr hlt
      obtain ⟨y, hy⟩ := @exists_lt_of_optVal_lt E ⟨0⟩ g _ hlt_div
      have hle := hbdd'.optVal_le (β⁻¹ • y)
      simp only [smul_smul, mul_inv_cancel₀ hβ, one_smul] at hle
      have hy' : α * g y < optVal (fun x ↦ α * g (β • x)) := (lt_div_iff₀' hα_pos).mp hy
      linarith
  · exact (@le_optVal_iff E ⟨0⟩ _ hbdd' (α * optVal g)).mpr fun x ↦
      mul_le_mul_of_nonneg_left (hbdd.optVal_le (β • x)) hα

/-- Scaling preserves `IsSmooth` with parameter $\alpha \beta^2 \hat{L}$. -/
theorem IsSmooth.scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Lhat : ℝ} {g : E → ℝ} (hsmooth : IsSmooth Lhat g)
    {α β : ℝ} (hα : 0 ≤ α) :
    IsSmooth (α * β ^ 2 * Lhat) (fun x ↦ α * g (β • x)) := by
  rw [isSmooth_iff]
  have hdiff : Differentiable ℝ (fun x ↦ α * g (β • x)) :=
    fun x ↦ (hasGradientAt_scale hsmooth.differentiable α β x).differentiableAt
  refine ⟨mul_nonneg (mul_nonneg hα (sq_nonneg β)) hsmooth.nonneg, hdiff, fun x y ↦ ?_⟩
  simp only [gradient_scale hsmooth.differentiable]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hα]
  calc
    α * |β| * ‖gradient g (β • x) - gradient g (β • y)‖
        ≤ α * |β| * (Lhat * ‖β • x - β • y‖) :=
          mul_le_mul_of_nonneg_left (hsmooth.lipschitz _ _) (mul_nonneg hα (abs_nonneg β))
    _ = α * β ^ 2 * Lhat * ‖x - y‖ := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          have hsq : |β| * |β| = β ^ 2 := by rw [← sq, sq_abs]
          calc
            α * |β| * (Lhat * (|β| * ‖x - y‖))
                = α * (|β| * |β|) * Lhat * ‖x - y‖ := by ring
            _ = α * β ^ 2 * Lhat * ‖x - y‖ := by rw [hsq]

/-- Scaling preserves `IsMeanSquaredSmooth` with parameter $\alpha \beta^2 \hat{L}$. -/
theorem IsMeanSquaredSmooth.scale {n d : ℕ} {Lhat : ℝ}
    {h : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hms : IsMeanSquaredSmooth Lhat h)
    {α β : ℝ} (hα : 0 ≤ α) :
    IsMeanSquaredSmooth (α * β ^ 2 * Lhat) (fun i x ↦ α * h i (β • x)) := by
  refine IsMeanSquaredSmooth.mk (mul_nonneg (mul_nonneg hα (sq_nonneg β)) hms.nonneg)
    (fun i x ↦ (hasGradientAt_scale (hms.differentiable i) α β x).differentiableAt) fun x y ↦ ?_
  have hgrad : ∀ i : Fin n,
      ‖gradient (fun z ↦ α * h i (β • z)) x - gradient (fun z ↦ α * h i (β • z)) y‖ ^ 2 =
        (α * β) ^ 2 * ‖gradient (h i) (β • x) - gradient (h i) (β • y)‖ ^ 2 := by
    intro i
    rw [gradient_scale (hms.differentiable i), gradient_scale (hms.differentiable i),
      ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm : ‖β • x - β • y‖ ^ 2 = β ^ 2 * ‖x - y‖ ^ 2 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hgrad, ← Finset.mul_sum]
  calc
    (n : ℝ)⁻¹ * ((α * β) ^ 2 * ∑ i : Fin n, ‖gradient (h i) (β • x) - gradient (h i) (β • y)‖ ^ 2)
        = (α * β) ^ 2 * ((n : ℝ)⁻¹ *
            ∑ i : Fin n, ‖gradient (h i) (β • x) - gradient (h i) (β • y)‖ ^ 2) := by ring
    _ ≤ (α * β) ^ 2 * (Lhat ^ 2 * ‖β • x - β • y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hms.bound (β • x) (β • y)) (sq_nonneg _)
    _ = (α * β ^ 2 * Lhat) ^ 2 * ‖x - y‖ ^ 2 := by
          rw [hnorm]
          ring

/-- Scaling preserves `IsPL` with parameter $\alpha \beta^2 \hat{\mu}$ for $\alpha, \beta > 0$. -/
theorem IsPL.scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {muhat : ℝ} {g : E → ℝ} (hpl : IsPL muhat g)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsPL (α * β ^ 2 * muhat) (fun x ↦ α * g (β • x)) := by
  obtain ⟨hbdd', hopt⟩ := optVal_scale hpl.isLowerBounded hα.le hβ.ne'
  refine IsPL.mk (mul_pos (mul_pos hα (sq_pos_of_pos hβ)) hpl.pos) hbdd'
    (fun x ↦ (hasGradientAt_scale hpl.differentiable α β x).differentiableAt) fun x ↦ ?_
  rw [hopt, gradient_scale hpl.differentiable, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 := hpl.sub_optVal_le (β • x)
  calc
    α * g (β • x) - α * optVal g = α * (g (β • x) - optVal g) := by ring
    _ ≤ α * (‖gradient g (β • x)‖ ^ 2 / (2 * muhat)) :=
          mul_le_mul_of_nonneg_left h1 hα.le
    _ = (α * β) ^ 2 * ‖gradient g (β • x)‖ ^ 2 / (2 * (α * β ^ 2 * muhat)) := by
          have hmu_ne : muhat ≠ 0 := hpl.pos.ne'
          field_simp [hα.ne', hβ.ne', hmu_ne]

/-- Positive rescaling $\hat{g}(\mathbf{x}) = \alpha g(\beta\mathbf{x})$ ($\alpha, \beta > 0$) of
an $\hat{L}$-smooth, $\hat{\mu}$-PL function $g : \mathbb{R}^m \to \mathbb{R}$ is
$\alpha\beta^2\hat{L}$-smooth, $\alpha\beta^2\hat{\mu}$-PL, and satisfies
$\hat{g}(\mathbf{0}) - \hat{g}^* = \alpha (g(\mathbf{0}) - g^*)$. -/
theorem scale_smooth_pl {m : ℕ} {Lhat muhat α β : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hsmooth : IsSmooth Lhat g) (hpl : IsPL muhat g) (hα : 0 < α) (hβ : 0 < β) :
    let ghat : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ α * g (β • x)
    IsSmooth (α * β ^ 2 * Lhat) ghat ∧
      IsPL (α * β ^ 2 * muhat) ghat ∧
      optVal ghat = α * optVal g ∧
      ghat 0 - optVal ghat = α * (g 0 - optVal g) := by
  intro ghat
  obtain ⟨_, hopt⟩ := optVal_scale hpl.isLowerBounded hα.le hβ.ne'
  refine ⟨hsmooth.scale hα.le, hpl.scale hα hβ, hopt, ?_⟩
  simp only [ghat, smul_zero, hopt]
  ring

/-! ### Technical Lemmas C.2, C.3, and C.4 (Appendix C.1) -/

/-- Exact variance/Pythagorean identity for rows of `AgentMatrix n d`:
$\|\mathbf{X} - \mathbf{1}\bar{\mathbf{x}}\|^2 + n \|\bar{\mathbf{x}}\|^2 = \|\mathbf{X}\|^2$ for
$n > 0$. -/
theorem norm_sub_onesMul_meanVec_sq_add {n d : ℕ} (hn : 0 < n) (X : AgentMatrix n d) :
    ‖X - onesMul (meanVec X)‖ ^ 2 + (n : ℝ) * ‖meanVec X‖ ^ 2 = ‖X‖ ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := Optimization.norm_sub_consensusVec_meanVec_sq X
  rw [Fintype.card_fin, ← onesMul_eq_consensusVec, ← meanVec_eq_optimization] at h
  exact (sub_eq_iff_eq_add.mp h.symm).symm

/-- Consensus deviation bound: for any $\mathbf{X} \in \mathbb{R}^{n \times d}$,
$\|\mathbf{X} - \mathbf{1}\bar{\mathbf{x}}\| \le \|\mathbf{X}\|$. -/
theorem norm_sub_onesMul_meanVec_le {n d : ℕ} (X : AgentMatrix n d) :
    ‖X - onesMul (meanVec X)‖ ≤ ‖X‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hX : X = 0 := Subsingleton.elim _ _
    subst hX
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [onesMul_eq_consensusVec, meanVec_eq_optimization]
    exact Optimization.norm_sub_consensusVec_meanVec_le X

private theorem sq_sum_le_nat_mul_sum_sq {n : ℕ} (a : Fin n → ℝ) :
    (∑ i : Fin n, a i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, a i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexpand : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
      2 * ((n : ℝ) * ∑ i : Fin n, a i ^ 2 - (∑ i : Fin n, a i) ^ 2) := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
        (n : ℝ) * a i ^ 2 - 2 * a i * (∑ j : Fin n, a j) + ∑ j : Fin n, a j ^ 2 := by
      intro i
      have : ∑ j : Fin n, (a i - a j) ^ 2 =
          ∑ j : Fin n, (a i ^ 2 - 2 * a i * a j + a j ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
    ring
  linarith

/-- Cauchy--Schwarz inequality for the empirical average of $n$ vectors:
$\|\frac{1}{n}\sum_{i=1}^n v_i\|^2 \le \frac{1}{n} \sum_{i=1}^n \|v_i\|^2$. -/
theorem norm_avg_sq_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin n → E) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
    have h1 : ‖∑ i : Fin n, v i‖ ≤ ∑ i : Fin n, ‖v i‖ := norm_sum_le _ _
    have h2 : (∑ i : Fin n, ‖v i‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 :=
      sq_sum_le_nat_mul_sum_sq (fun i ↦ ‖v i‖)
    have h3 : ‖∑ i : Fin n, v i‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    calc
      ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, v i‖ ^ 2
          ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
          field_simp [hn_pos.ne']

/-- If $\{f_i\}_{i=1}^n$ is $L$-mean-squared smooth, then the average
$f = \frac{1}{n}\sum_{i=1}^n f_i$ is $L$-smooth and each individual $f_i$ is
$(\sqrt{n} L)$-smooth. -/
theorem meanSquaredSmooth_imp_smooth {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hms : IsMeanSquaredSmooth L f) :
    IsSmooth L (TauCeti.finiteSumObj f) ∧ ∀ i : Fin n, IsSmooth (Real.sqrt n * L) (f i) := by
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hgrad : ∀ z : EuclideanSpace ℝ (Fin d),
          gradient (TauCeti.finiteSumObj f) z = 0 := fun z ↦ by
        rw [gradient_finiteSumObj hms.differentiable z, TauCeti.finiteSumGrad_def]
        simp
      rw [isSmooth_iff]
      refine ⟨hms.nonneg, differentiable_finiteSumObj hms.differentiable, fun x y ↦ ?_⟩
      rw [hgrad x, hgrad y, sub_self, norm_zero]
      exact mul_nonneg hms.nonneg (norm_nonneg _)
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have havg := Optimization.IsAvgSmooth.isLipschitzGrad_avg
        ((isMeanSquaredSmooth_def L f).mp hms)
      have hfun : TauCeti.finiteSumObj f =
          fun x ↦ (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ j : Fin n, f j x := by
        ext x
        rw [TauCeti.finiteSumObj_def, Fintype.card_fin]
      rw [isSmooth_iff_isLipschitzGrad, hfun]
      exact havg
  · intro i
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by
      subst h; exact Fin.elim0 i)
    rw [isSmooth_iff]
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hms.nonneg, hms.differentiable i, fun x y ↦ ?_⟩
    have hsq : ‖gradient (f i) x - gradient (f i) y‖ ^ 2 ≤ (Real.sqrt n * L * ‖x - y‖) ^ 2 := by
      have hsingle : ‖gradient (f i) x - gradient (f i) y‖ ^ 2 ≤
          ∑ j : Fin n, ‖gradient (f j) x - gradient (f j) y‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun j : Fin n ↦ ‖gradient (f j) x - gradient (f j) y‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hmul : ∑ j : Fin n, ‖gradient (f j) x - gradient (f j) y‖ ^ 2 ≤
          (n : ℝ) * (L ^ 2 * ‖x - y‖ ^ 2) := by
        have hb := hms.bound x y
        calc
          ∑ j : Fin n, ‖gradient (f j) x - gradient (f j) y‖ ^ 2
              = (n : ℝ) * ((n : ℝ)⁻¹ *
                  ∑ j : Fin n, ‖gradient (f j) x - gradient (f j) y‖ ^ 2) := by
                field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) * (L ^ 2 * ‖x - y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hb hn_pos.le
      calc
        ‖gradient (f i) x - gradient (f i) y‖ ^ 2
            ≤ (n : ℝ) * (L ^ 2 * ‖x - y‖ ^ 2) := hsingle.trans hmul
        _ = (Real.sqrt n * L * ‖x - y‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
            ring
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hms.nonneg) (norm_nonneg _))).mp hsq

/-- Inexact gradient-step descent inequality: for an $L$-smooth function $f$ and step
$\mathbf{x}_{t+1} = \mathbf{x}_t - \eta \mathbf{v}_t$ with $\eta > 0$,
$$f(\mathbf{x}_{t+1}) \le f(\mathbf{x}_t) - \frac{\eta}{2}\|\nabla f(\mathbf{x}_t)\|^2 -
\left(\frac{1}{2\eta} - \frac{L}{2}\right)\|\mathbf{x}_{t+1} - \mathbf{x}_t\|^2 +
\frac{\eta}{2}\|\mathbf{v}_t - \nabla f(\mathbf{x}_t)\|^2.$$ -/
theorem smooth_step_decrease {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L η : ℝ} {f : E → ℝ} (hsmooth : IsSmooth L f) (hη : 0 < η)
    {x xNext v : E} (hstep : xNext = x - η • v) :
    f xNext ≤ f x - η / 2 * ‖gradient f x‖ ^ 2 -
      (1 / (2 * η) - L / 2) * ‖xNext - x‖ ^ 2 +
      η / 2 * ‖v - gradient f x‖ ^ 2 :=
  (isSmooth_iff_isLipschitzGrad.mp hsmooth).inexact_descent_step hη hstep

end Papers.arxiv_2402_02569
