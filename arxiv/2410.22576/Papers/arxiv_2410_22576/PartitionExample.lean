module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoxi Liu, Mattia Magnabosco, Yicheng Xia,
   "On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$",
   arXiv:2410.22576 (v1), https://arxiv.org/abs/2410.22576v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Gauge
public import Papers.arxiv_2410_22576.CylinderLike
public import Papers.arxiv_2410_22576.MainTheorem

/-!
# Remark 5.3: A Partition Cylinder-Like Norm on $\mathbb{R}^3$ That Is Not Cylinder-Like

This module constructs the $\mathbb{R}^3$ norm example of Remark 5.3 (`main.tex` lines 689–692)
from Guoxi Liu, Mattia Magnabosco, and Yicheng Xia, *On the existence of $L^p$-Optimal Transport
maps for norms on $\mathbb{R}^N$* (`arXiv:2410.22576v1`).

## Main declarations

- **`partitionUnitSet` and `partitionUnitBall`**: the generating set $S \subseteq \mathbb{R}^3$
  and its closed convex hull $B = \overline{\mathrm{conv}}(S) \subseteq \mathbb{R}^3$.
- **`normK2`, `partitionExampleSeminorm`, and `partitionExampleNorm`**: the explicit dual norm
  representation of $g$ on $\mathbb{R}^3$ (`isNormSeminorm_partitionExampleSeminorm`), with closed
  unit ball $B$ (`setOf_partitionExampleNorm_le_one_eq`) and Minkowski gauge
  `gauge_partitionUnitBall_eq`.
- **`not_isCylinderLike_partitionExampleNorm` and
  `not_isCylinderLikeNorm_partitionExampleSeminorm`**: proof that $g$ is not cylinder-like,
  comparing $g$ against `doubleConeNormR3` at $(2/3, 0, 1/3)$ and $(1/3, 0, 2/3)$.
- **`partitionSets`**: the countable pairwise-disjoint Borel partition of $\mathbb{R}^3$
  (`measurableSet_partitionSets`, `pairwise_disjoint_partitionSets`,
  `iUnion_partitionSets_eq_univ`).

The proof of `IsPartitionCylinderLike partitionSets partitionExampleNorm`
(`isPartitionCylinderLike_partitionExampleNorm`) and the joint non-vacuity application
(`nonvacuity_partitionExample_remark_5_3`) reside in
`Papers.arxiv_2410_22576.PartitionExampleProof`.

## Source correspondence

- **Section 5 (`main.tex` lines 689–692, Remark 5.3)**: `partitionUnitSet`, `partitionUnitBall`,
  `partitionExampleNorm`, `gauge_partitionUnitBall_eq`, `not_isCylinderLike_partitionExampleNorm`,
  and `partitionSets`.

## Formalization Notes

- None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace Papers.arxiv_2410_22576

/-! ### 1. Generating Vectors, Generating Sets, and Unit Ball -/

/-- The generating angle $\theta_k = \pi / 2^{k + 1} \in (0, \pi / 2]$ at index $k$. -/
def partTheta (k : ℕ) : ℝ := Real.pi / 2 ^ (k + 1)

theorem partTheta_def (k : ℕ) : partTheta k = Real.pi / 2 ^ (k + 1) := by rfl

/-- The $k$-th generating unit vector $v_k = (\cos \theta_k, \sin \theta_k) \in \mathbb{R}^2$. -/
def genVecR2 (k : ℕ) : Euclid 2 :=
  WithLp.toLp 2 ![Real.cos (partTheta k), Real.sin (partTheta k)]

theorem genVecR2_def (k : ℕ) :
    genVecR2 k = WithLp.toLp 2 ![Real.cos (partTheta k), Real.sin (partTheta k)] := by rfl

@[simp, grind =]
theorem genVecR2_ofLp_zero (k : ℕ) : (genVecR2 k).ofLp 0 = Real.cos (partTheta k) := by rfl

@[simp, grind =]
theorem genVecR2_ofLp_one (k : ℕ) : (genVecR2 k).ofLp 1 = Real.sin (partTheta k) := by rfl

/-- The 2D generating set
$\{\pm(\cos(\pi / 2^{k + 1}), \sin(\pi / 2^{k + 1})) \colon k \in \mathbb{N}\}$. -/
def genSetR2 : Set (Euclid 2) :=
  {w : Euclid 2 | ∃ k : ℕ, w = genVecR2 k ∨ w = -genVecR2 k}

theorem genSetR2_def :
    genSetR2 = {w : Euclid 2 | ∃ k : ℕ, w = genVecR2 k ∨ w = -genVecR2 k} := by rfl

@[simp]
theorem mem_genSetR2_iff {w : Euclid 2} :
    w ∈ genSetR2 ↔ ∃ k : ℕ, w = genVecR2 k ∨ w = -genVecR2 k := Iff.rfl

/-- Embedding $\mathbb{R}^2 \hookrightarrow \mathbb{R}^3$ sending $(x_0, x_1)$ to $(x_0, x_1, 0)$
as a continuous linear map. -/
def lift2To3 : Euclid 2 →L[ℝ] Euclid 3 :=
  { toFun := fun w ↦ WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1, 0]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
    cont := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact PiLp.continuous_apply 2 _ 0
      · exact PiLp.continuous_apply 2 _ 1
      · exact continuous_const }

theorem lift2To3_def :
    (lift2To3 : Euclid 2 → Euclid 3) = fun w ↦ WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1, 0] := by rfl

@[simp, grind =]
theorem lift2To3_apply (w : Euclid 2) :
    lift2To3 w = WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1, 0] := by rfl

/-- The generating set $S \subseteq \mathbb{R}^3$ defined by
$$S = \{(0, 0, 1), (0, 0, -1)\} \cup \bigcup_{i=1}^{\infty}
  \{(\cos(\pi / 2^i), \sin(\pi / 2^i), 0), (-\cos(\pi / 2^i), -\sin(\pi / 2^i), 0)\}.$$ -/
def partitionUnitSet : Set (Euclid 3) :=
  {WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, -1]} ∪
    ⋃ k : ℕ,
      {WithLp.toLp 2 ![Real.cos (Real.pi / 2 ^ (k + 1)), Real.sin (Real.pi / 2 ^ (k + 1)), 0],
       WithLp.toLp 2 ![-Real.cos (Real.pi / 2 ^ (k + 1)), -Real.sin (Real.pi / 2 ^ (k + 1)), 0]}

theorem partitionUnitSet_def :
    partitionUnitSet =
      {WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, -1]} ∪
        ⋃ k : ℕ,
          {WithLp.toLp 2 ![Real.cos (Real.pi / 2 ^ (k + 1)),
              Real.sin (Real.pi / 2 ^ (k + 1)), 0],
           WithLp.toLp 2 ![-Real.cos (Real.pi / 2 ^ (k + 1)),
              -Real.sin (Real.pi / 2 ^ (k + 1)), 0]} := by rfl

/-- The closed convex unit ball $B = \overline{\mathrm{conv}}(S) \subseteq \mathbb{R}^3$. -/
def partitionUnitBall : Set (Euclid 3) :=
  closure (convexHull ℝ partitionUnitSet)

theorem partitionUnitBall_def :
    partitionUnitBall = closure (convexHull ℝ partitionUnitSet) := by rfl

private lemma image_genSetR2_subset_partitionUnitSet :
    lift2To3 '' genSetR2 ⊆ partitionUnitSet := by
  rintro _ ⟨w, ⟨k, rfl | rfl⟩, rfl⟩ <;> rw [partitionUnitSet_def] <;>
    refine Or.inr (mem_iUnion.mpr ⟨k, ?_⟩)
  · exact Or.inl (by ext i; fin_cases i <;> rfl)
  · exact Or.inr (by ext i; fin_cases i <;> simp [partTheta_def])

/-! ### 2. Explicit Dual Norm on $\mathbb{R}^2$ and $\mathbb{R}^3$ -/

/-- The midpoint angle $\alpha_k = 3 \pi / 2^{k + 3}$ between $\theta_{k+1}$ and $\theta_k$. -/
def partAlpha (k : ℕ) : ℝ := 3 * Real.pi / 2 ^ (k + 3)

theorem partAlpha_def (k : ℕ) : partAlpha k = 3 * Real.pi / 2 ^ (k + 3) := by rfl

/-- The half-angle $\beta_k = \pi / 2^{k + 3}$ between $\theta_{k+1}$ and $\theta_k$. -/
def partBeta (k : ℕ) : ℝ := Real.pi / 2 ^ (k + 3)

theorem partBeta_def (k : ℕ) : partBeta k = Real.pi / 2 ^ (k + 3) := by rfl

/-- The $k$-th dual supporting functional vector
$u_k = \sec(\beta_k) (\cos \alpha_k, \sin \alpha_k) \in \mathbb{R}^2$. -/
def uVecR2 (k : ℕ) : Euclid 2 :=
  (Real.cos (partBeta k))⁻¹ • WithLp.toLp 2 ![Real.cos (partAlpha k), Real.sin (partAlpha k)]

theorem uVecR2_def (k : ℕ) :
    uVecR2 k = (Real.cos (partBeta k))⁻¹ •
      WithLp.toLp 2 ![Real.cos (partAlpha k), Real.sin (partAlpha k)] := by rfl

/-- The diagonal functional vector $(1, -1) \in \mathbb{R}^2$ defining the straight facets
$|w_0 - w_1| \le 1$. -/
def diffVecR2 : Euclid 2 := WithLp.toLp 2 ![1, -1]

theorem diffVecR2_def : diffVecR2 = WithLp.toLp 2 ![1, -1] := by rfl

@[simp, grind =]
theorem inner_diffVecR2 (w : Euclid 2) : ⟪diffVecR2, w⟫ = w.ofLp 0 - w.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, diffVecR2_def]; simp; ring

/-- Positivity of the generating angle `partTheta k`. -/
lemma partTheta_pos (k : ℕ) : 0 < partTheta k := by rw [partTheta_def]; positivity

/-- Upper bound `partTheta k ≤ π / 2` for every index `k`. -/
lemma partTheta_le_pi_div_two (k : ℕ) : partTheta k ≤ Real.pi / 2 := by
  rw [partTheta_def]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k))

/-- Upper bound `partTheta k ≤ π / 4` when `1 ≤ k`. -/
lemma partTheta_le_pi_div_four_of_pos {k : ℕ} (hk : 1 ≤ k) :
    partTheta k ≤ Real.pi / 4 := by
  rw [partTheta_def]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    (by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ hk))

/-- Positivity of the half-angle `partBeta k`. -/
lemma partBeta_pos (k : ℕ) : 0 < partBeta k := by rw [partBeta_def]; positivity

/-- Upper bound `partBeta k ≤ π / 8` for every index `k`. -/
lemma partBeta_le_pi_div_eight (k : ℕ) : partBeta k ≤ Real.pi / 8 := by
  rw [partBeta_def]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    (by simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 3 ≤ k + 3))

/-- Lower bound `1 / 2 ≤ cos (partBeta k)` on the half-angle cosine. -/
lemma half_le_cos_partBeta (k : ℕ) : 1 / 2 ≤ Real.cos (partBeta k) := by
  have hle : partBeta k ≤ Real.pi / 3 :=
    (partBeta_le_pi_div_eight k).trans (by linarith [Real.pi_pos])
  have hcos := Real.strictAntiOn_cos.antitoneOn
    ⟨(partBeta_pos k).le, (partBeta_le_pi_div_eight k).trans (by linarith [Real.pi_pos])⟩
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
  rwa [Real.cos_pi_div_three] at hcos

/-- Strict positivity of `cos (partBeta k)`. -/
lemma cos_partBeta_pos (k : ℕ) : 0 < Real.cos (partBeta k) :=
  lt_of_lt_of_le (by norm_num) (half_le_cos_partBeta k)

private lemma norm_unitTrig (a : ℝ) :
    ‖(WithLp.toLp 2 ![Real.cos a, Real.sin a] : Euclid 2)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

/-- Every generating vector `genVecR2 k` has Euclidean norm `1`. -/
theorem norm_genVecR2 (k : ℕ) : ‖genVecR2 k‖ = 1 := by
  rw [genVecR2_def]; exact norm_unitTrig (partTheta k)

private lemma norm_uVecR2_le (k : ℕ) : ‖uVecR2 k‖ ≤ 2 := by
  rw [uVecR2_def, norm_smul, norm_unitTrig, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (cos_partBeta_pos k).le)]
  exact inv_le_of_inv_le₀ (by norm_num) (by simpa using half_le_cos_partBeta k)

/-- Pointwise boundedness above of the dual seminorm family `absInnerSeminorm (uVecR2 k)`. -/
theorem bddAbove_absInnerSeminorm_uVecR2 :
    BddAbove (Set.range fun k : ℕ ↦ absInnerSeminorm (uVecR2 k)) := by
  rw [Seminorm.bddAbove_range_iff]
  refine fun w ↦ ⟨2 * ‖w‖, Set.forall_mem_range.mpr fun k ↦ ?_⟩
  rw [absInnerSeminorm_apply]
  exact (abs_real_inner_le_norm (uVecR2 k) w).trans
    (mul_le_mul_of_nonneg_right (norm_uVecR2_le k) (norm_nonneg w))

/-- The dual norm on $\mathbb{R}^2$ whose closed unit ball is $\overline{\mathrm{conv}}
(\mathtt{genSetR2})$, given by $\|w\|_{K_2} = \max(|w_0 - w_1|, \sup_{k \in \mathbb{N}}
|\langle u_k, w \rangle|)$. -/
def normK2 : Seminorm ℝ (Euclid 2) :=
  absInnerSeminorm diffVecR2 ⊔ ⨆ k : ℕ, absInnerSeminorm (uVecR2 k)

theorem normK2_def :
    normK2 = absInnerSeminorm diffVecR2 ⊔ ⨆ k : ℕ, absInnerSeminorm (uVecR2 k) := by rfl

@[simp, grind =]
theorem normK2_apply (w : Euclid 2) :
    normK2 w = max |w.ofLp 0 - w.ofLp 1| (⨆ k : ℕ, |⟪uVecR2 k, w⟫|) := by
  rw [normK2_def, Seminorm.sup_apply, absInnerSeminorm_apply, inner_diffVecR2,
    Seminorm.iSup_apply bddAbove_absInnerSeminorm_uVecR2]
  simp only [absInnerSeminorm_apply]

/-- Diagonal facet bound `|w₀ - w₁| ≤ normK2 w` on `Euclid 2`. -/
theorem abs_sub_le_normK2 (w : Euclid 2) : |w.ofLp 0 - w.ofLp 1| ≤ normK2 w := by
  rw [normK2_apply]; exact le_max_left _ _

/-- Dual functional bound `|⟪uVecR2 k, w⟫| ≤ normK2 w` on `Euclid 2`. -/
theorem abs_inner_uVecR2_le_normK2 (k : ℕ) (w : Euclid 2) : |⟪uVecR2 k, w⟫| ≤ normK2 w := by
  rw [normK2_apply]
  refine (le_ciSup ⟨2 * ‖w‖, Set.forall_mem_range.mpr fun j ↦
    (abs_real_inner_le_norm (uVecR2 j) w).trans
      (mul_le_mul_of_nonneg_right (norm_uVecR2_le j) (norm_nonneg w))⟩ k).trans (le_max_right _ _)

/-- Definiteness showing that `normK2` is a norm seminorm on `Euclid 2`. -/
theorem isNormSeminorm_normK2 : IsNormSeminorm normK2 := by
  rw [isNormSeminorm_iff]; intro w hw
  have h01 : w.ofLp 0 = w.ofLp 1 := sub_eq_zero.mp
    (abs_eq_zero.mp (le_antisymm ((abs_sub_le_normK2 w).trans_eq hw) (abs_nonneg _)))
  have hu0 : ⟪uVecR2 0, w⟫ = 0 :=
    abs_eq_zero.mp (le_antisymm ((abs_inner_uVecR2_le_normK2 0 w).trans_eq hw) (abs_nonneg _))
  rw [uVecR2_def, inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply, Fin.sum_univ_two] at hu0
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← h01] at hu0
  have ha_pos : 0 < Real.cos (partAlpha 0) := Real.cos_pos_of_mem_Ioo
    ⟨by rw [partAlpha_def]; linarith [Real.pi_pos], by rw [partAlpha_def]; linarith [Real.pi_pos]⟩
  have ha_sin : 0 < Real.sin (partAlpha 0) := Real.sin_pos_of_pos_of_lt_pi
    (by rw [partAlpha_def]; positivity) (by rw [partAlpha_def]; linarith [Real.pi_pos])
  have hsum : 0 < (Real.cos (partBeta 0))⁻¹ *
      (Real.cos (partAlpha 0) + Real.sin (partAlpha 0)) :=
    mul_pos (inv_pos.mpr (cos_partBeta_pos 0)) (add_pos ha_pos ha_sin)
  have hw0 : w.ofLp 0 = 0 := (mul_eq_zero.mp (by linarith [hu0])).resolve_left hsum.ne'
  ext i; fin_cases i <;> [exact hw0; exact h01.symm.trans hw0]

/-- The $\mathbb{R}^3$ norm $g(w, z) = \|w\|_{K_2} + |z|$ bundled as a `Seminorm ℝ (Euclid 3)`. -/
def partitionExampleSeminorm : Seminorm ℝ (Euclid 3) :=
  normK2.comp (coordProjLinearMap Fin.castSuccEmb) + absInnerSeminorm basisZ3

theorem partitionExampleSeminorm_def :
    partitionExampleSeminorm =
      normK2.comp (coordProjLinearMap Fin.castSuccEmb) + absInnerSeminorm basisZ3 := by rfl

/-- The $\mathbb{R}^3$ norm function $g(w, z) = \|w\|_{K_2} + |z|$ on `Euclid 3`. -/
def partitionExampleNorm (x : Euclid 3) : ℝ := partitionExampleSeminorm x

theorem partitionExampleNorm_def :
    partitionExampleNorm = fun x : Euclid 3 ↦ partitionExampleSeminorm x := by rfl

@[simp, grind =]
theorem partitionExampleSeminorm_apply (x : Euclid 3) :
    partitionExampleSeminorm x = partitionExampleNorm x := by rfl

@[simp, grind =]
theorem partitionExampleNorm_apply (x : Euclid 3) :
    partitionExampleNorm x = normK2 (coordProj Fin.castSuccEmb x) + |x.ofLp 2| := by
  simp [partitionExampleNorm_def, partitionExampleSeminorm_def]

/-- Convexity of `partitionExampleNorm` on `Euclid 3`. -/
lemma convexOn_partitionExampleNorm : ConvexOn ℝ univ partitionExampleNorm := by
  have heq : (fun x : Euclid 3 ↦ partitionExampleSeminorm x) = partitionExampleNorm :=
    funext partitionExampleSeminorm_apply
  rw [← heq]; exact convexOn_univ_seminorm partitionExampleSeminorm

/-- Continuity of `partitionExampleNorm` on `Euclid 3`. -/
lemma continuous_partitionExampleNorm : Continuous partitionExampleNorm :=
  continuous_of_convexOn_univ convexOn_partitionExampleNorm

/-- Definiteness showing that `partitionExampleSeminorm` is a norm seminorm on `Euclid 3`. -/
theorem isNormSeminorm_partitionExampleSeminorm : IsNormSeminorm partitionExampleSeminorm := by
  rw [isNormSeminorm_iff]; intro x hx
  rw [partitionExampleSeminorm_apply, partitionExampleNorm_apply] at hx
  have hw0 : coordProj Fin.castSuccEmb x = 0 := (isNormSeminorm_iff.mp isNormSeminorm_normK2) _
    (le_antisymm (by linarith [abs_nonneg (x.ofLp 2)]) (apply_nonneg normK2 _))
  have hz0 : x.ofLp 2 = 0 := abs_eq_zero.mp
    (le_antisymm (by linarith [apply_nonneg normK2 (coordProj Fin.castSuccEmb x)]) (abs_nonneg _))
  ext i; fin_cases i
  · simpa using congrArg (fun u : Euclid 2 ↦ u.ofLp 0) hw0
  · simpa using congrArg (fun u : Euclid 2 ↦ u.ofLp 1) hw0
  · exact hz0

/-! ### 3. Unit Ball Equality and Minkowski Gauge -/

/-- The 2D determinant $\det(u, v) = u_0 v_1 - u_1 v_0$ on $\mathbb{R}^2$. -/
def det2 (u v : Euclid 2) : ℝ := u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

theorem det2_def (u v : Euclid 2) : det2 u v = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := by rfl

@[simp, grind =]
theorem det2_apply (u v : Euclid 2) :
    det2 u v = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := by rfl

/-- Cosine formula for the inner product `⟪uVecR2 k, genVecR2 j⟫`. -/
lemma inner_uVecR2_genVecR2 (k j : ℕ) :
    ⟪uVecR2 k, genVecR2 j⟫ = Real.cos (partTheta j - partAlpha k) / Real.cos (partBeta k) := by
  rw [uVecR2_def, genVecR2_def, inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sub, div_eq_inv_mul]

private lemma partTheta_sub_partAlpha_mem_Ioo (k j : ℕ) :
    partTheta j - partAlpha k ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have ha0 : 0 < partAlpha k := by rw [partAlpha_def]; positivity [Real.pi_pos]
  have ha1 : partAlpha k ≤ 3 * Real.pi / 8 := by
    rw [partAlpha_def]
    exact div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (by norm_num)
      (by simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 3 ≤ k + 3))
  exact ⟨by linarith [partTheta_pos j], by linarith [partTheta_le_pi_div_two j]⟩

/-- Angle identity `partTheta k = 4 * partBeta k`. -/
lemma partTheta_eq_four_partBeta (k : ℕ) : partTheta k = 4 * partBeta k := by
  rw [partTheta_def, partBeta_def, show k + 3 = (k + 1) + 2 by omega, pow_add]; ring

/-- Angle identity `partTheta (k + 1) = 2 * partBeta k`. -/
lemma partTheta_succ_eq_two_partBeta (k : ℕ) : partTheta (k + 1) = 2 * partBeta k := by
  rw [partTheta_def, partBeta_def, show k + 3 = (k + 1 + 1) + 1 by omega, pow_succ]; ring

/-- Angle identity `partAlpha k = 3 * partBeta k`. -/
lemma partAlpha_eq_three_partBeta (k : ℕ) : partAlpha k = 3 * partBeta k := by
  rw [partAlpha_def, partBeta_def]; ring

/-- Normalization `⟪uVecR2 k, genVecR2 k⟫ = 1` on the matching generating vector. -/
lemma inner_uVecR2_genVecR2_self (k : ℕ) : ⟪uVecR2 k, genVecR2 k⟫ = 1 := by
  rw [inner_uVecR2_genVecR2, partTheta_eq_four_partBeta, partAlpha_eq_three_partBeta,
    show 4 * partBeta k - 3 * partBeta k = partBeta k by ring, div_self (cos_partBeta_pos k).ne']

/-- Normalization `⟪uVecR2 k, genVecR2 (k + 1)⟫ = 1` on the next generating vector. -/
lemma inner_uVecR2_genVecR2_succ (k : ℕ) : ⟪uVecR2 k, genVecR2 (k + 1)⟫ = 1 := by
  rw [inner_uVecR2_genVecR2, partTheta_succ_eq_two_partBeta, partAlpha_eq_three_partBeta,
    show 2 * partBeta k - 3 * partBeta k = -partBeta k by ring, Real.cos_neg,
    div_self (cos_partBeta_pos k).ne']

/-- Strict positivity of `⟪uVecR2 k, genVecR2 j⟫` for all `k` and `j`. -/
lemma inner_uVecR2_genVecR2_pos (k j : ℕ) : 0 < ⟪uVecR2 k, genVecR2 j⟫ := by
  rw [inner_uVecR2_genVecR2]
  exact div_pos (Real.cos_pos_of_mem_Ioo (partTheta_sub_partAlpha_mem_Ioo k j))
    (cos_partBeta_pos k)

/-- Strict inequality `⟪uVecR2 k, genVecR2 j⟫ < 1` when `j ≠ k` and `j ≠ k + 1`. -/
lemma inner_uVecR2_genVecR2_lt_one {k j : ℕ} (hjk : j ≠ k) (hjk1 : j ≠ k + 1) :
    ⟪uVecR2 k, genVecR2 j⟫ < 1 := by
  rw [inner_uVecR2_genVecR2, div_lt_one (cos_partBeta_pos k)]
  have hmem := partTheta_sub_partAlpha_mem_Ioo k j
  have hgap : partBeta k < |partTheta j - partAlpha k| := by
    rcases lt_or_gt_of_ne hjk with hj_lt | hk_lt
    · have h8 : 8 * partBeta k ≤ partTheta j := by
        rw [partTheta_def, partBeta_def, pow_add,
          show 8 * (Real.pi / ((2 : ℝ) ^ k * 2 ^ 3)) = Real.pi / (2 : ℝ) ^ k by ring]
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      rw [partAlpha_eq_three_partBeta]
      exact (by linarith [partBeta_pos k] : partBeta k < partTheta j - 3 * partBeta k).trans_le
        (le_abs_self _)
    · have hle : partTheta j ≤ partBeta k := by
        rw [partTheta_def, partBeta_def]
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      rw [partAlpha_eq_three_partBeta]
      exact (by linarith [partBeta_pos k] :
        partBeta k < -(partTheta j - 3 * partBeta k)).trans_le (neg_le_abs _)
  have hcos := Real.strictAntiOn_cos
    ⟨(partBeta_pos k).le, (partBeta_le_pi_div_eight k).trans (by linarith [Real.pi_pos])⟩
    ⟨abs_nonneg _, (abs_lt.mpr hmem).le.trans (by linarith [Real.pi_pos])⟩ hgap
  rwa [Real.cos_abs] at hcos

/-- Every generating vector `genVecR2 j` has unit `normK2` value `1`. -/
theorem normK2_genVecR2 (j : ℕ) : normK2 (genVecR2 j) = 1 := by
  refine le_antisymm ?_
    (by simpa [inner_uVecR2_genVecR2_self] using abs_inner_uVecR2_le_normK2 j (genVecR2 j))
  rw [normK2_apply]
  refine max_le ?_ (ciSup_le fun k ↦ ?_)
  · have hmem : partTheta j ∈ Icc 0 (Real.pi / 2) :=
      ⟨(partTheta_pos j).le, partTheta_le_pi_div_two j⟩
    have hc0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩
    have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hmem.1
      (hmem.2.trans (by linarith [Real.pi_pos]))
    rw [genVecR2_ofLp_zero, genVecR2_ofLp_one, abs_le]
    constructor <;> linarith [Real.cos_le_one (partTheta j), Real.sin_le_one (partTheta j)]
  · rw [abs_of_pos (inner_uVecR2_genVecR2_pos k j)]
    by_cases h1 : j = k
    · rw [h1, inner_uVecR2_genVecR2_self]
    · by_cases h2 : j = k + 1
      · rw [h2, inner_uVecR2_genVecR2_succ]
      · exact (inner_uVecR2_genVecR2_lt_one h1 h2).le

private lemma partitionExampleNorm_mem_partitionUnitSet {x : Euclid 3}
    (hx : x ∈ partitionUnitSet) : partitionExampleNorm x = 1 := by
  rw [partitionUnitSet_def] at hx
  rcases hx with (rfl | rfl) | hx
  · have hw : coordProj Fin.castSuccEmb (WithLp.toLp 2 ![0, 0, 1] : Euclid 3) = 0 := by
      ext i; fin_cases i <;> simp
    simp [hw]
  · have hw : coordProj Fin.castSuccEmb (WithLp.toLp 2 ![0, 0, -1] : Euclid 3) = 0 := by
      ext i; fin_cases i <;> simp
    simp [hw]
  · obtain ⟨k, rfl | rfl⟩ := mem_iUnion.mp hx
    · have hw : coordProj Fin.castSuccEmb
          (WithLp.toLp 2 ![Real.cos (Real.pi / 2 ^ (k + 1)),
            Real.sin (Real.pi / 2 ^ (k + 1)), 0] : Euclid 3) = genVecR2 k := by
        ext i; fin_cases i <;> simp [partTheta_def]
      rw [partitionExampleNorm_apply, hw, normK2_genVecR2]
      simp
    · have hw : coordProj Fin.castSuccEmb
          (WithLp.toLp 2 ![-Real.cos (Real.pi / 2 ^ (k + 1)),
            -Real.sin (Real.pi / 2 ^ (k + 1)), 0] : Euclid 3) = -genVecR2 k := by
        ext i; fin_cases i <;> simp [partTheta_def]
      rw [partitionExampleNorm_apply, hw, map_neg_eq_map, normK2_genVecR2]
      simp

private lemma partitionUnitBall_subset_norm_le_one :
    partitionUnitBall ⊆ {x : Euclid 3 | partitionExampleNorm x ≤ 1} := by
  have hclosed : IsClosed {x : Euclid 3 | partitionExampleNorm x ≤ 1} :=
    isClosed_le continuous_partitionExampleNorm continuous_const
  have hconv : Convex ℝ {x : Euclid 3 | partitionExampleNorm x ≤ 1} := by
    simpa [Seminorm.closedBall, dist_zero_right] using
      partitionExampleSeminorm.convex_closedBall 0 1
  exact hclosed.closure_subset_iff.mpr (convexHull_min
    (fun x hx ↦ (partitionExampleNorm_mem_partitionUnitSet hx).le) hconv)

/-- Convergence `π / 2 ^ (k + 1) → 0` as `k → ∞`. -/
lemma tendsto_pi_div_two_pow :
    Tendsto (fun k : ℕ ↦ Real.pi / (2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun k : ℕ ↦ Real.pi / (2 : ℝ) ^ (k + 1)) =
      fun k : ℕ ↦ (Real.pi / 2) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_succ', one_div, inv_pow]; ring
  rw [heq]
  simpa using (tendsto_const_nhds (x := Real.pi / 2)).mul hpow

private lemma tendsto_genVecR2 :
    Tendsto genVecR2 atTop (𝓝 (WithLp.toLp 2 ![1, 0])) := by
  have hc := Real.cos_zero ▸ (Real.continuous_cos.tendsto 0).comp tendsto_pi_div_two_pow
  have hs := Real.sin_zero ▸ (Real.continuous_sin.tendsto 0).comp tendsto_pi_div_two_pow
  have hpi : Tendsto (fun k : ℕ ↦ ![Real.cos (partTheta k), Real.sin (partTheta k)]) atTop
      (𝓝 ![1, 0]) := tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> simpa using ‹_›
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hpi

private def unitBallK2 : Set (Euclid 2) :=
  closure (convexHull ℝ genSetR2)

private lemma convex_unitBallK2 : Convex ℝ unitBallK2 :=
  (convex_convexHull ℝ genSetR2).closure

private lemma neg_mem_unitBallK2 {w : Euclid 2} (hw : w ∈ unitBallK2) : -w ∈ unitBallK2 := by
  have hsym : -genSetR2 ⊆ genSetR2 := by
    rintro x ⟨k, h | h⟩
    · exact ⟨k, Or.inr (neg_eq_iff_eq_neg.mp h)⟩
    · exact ⟨k, Or.inl (by simpa [neg_eq_iff_eq_neg] using h)⟩
  have himg_hull : -convexHull ℝ genSetR2 ⊆ convexHull ℝ genSetR2 := by
    rw [← convexHull_neg]; exact convexHull_mono hsym
  have himg_cl : (fun x : Euclid 2 ↦ -x) '' unitBallK2 ⊆ unitBallK2 := by
    refine (image_closure_subset_closure_image continuous_neg).trans (closure_mono ?_)
    rwa [Set.image_neg_eq_neg]
  exact himg_cl ⟨w, hw, rfl⟩

private lemma ePosX2_mem_unitBallK2 : (WithLp.toLp 2 ![1, 0] : Euclid 2) ∈ unitBallK2 :=
  isClosed_closure.mem_of_tendsto tendsto_genVecR2
    (Filter.Eventually.of_forall fun k ↦ subset_closure (subset_convexHull ℝ genSetR2
      ⟨k, Or.inl rfl⟩))

private lemma eNegX2_mem_unitBallK2 : (WithLp.toLp 2 ![-1, 0] : Euclid 2) ∈ unitBallK2 := by
  have h : (WithLp.toLp 2 ![-1, 0] : Euclid 2) = -(WithLp.toLp 2 ![1, 0] : Euclid 2) := by
    ext i; fin_cases i <;> simp
  rw [h]; exact neg_mem_unitBallK2 ePosX2_mem_unitBallK2

private lemma ePosY2_mem_unitBallK2 : (WithLp.toLp 2 ![0, 1] : Euclid 2) ∈ unitBallK2 := by
  have h : (WithLp.toLp 2 ![0, 1] : Euclid 2) = genVecR2 0 := by
    ext i; fin_cases i <;> simp [partTheta_def]
  rw [h]; exact subset_closure (subset_convexHull ℝ genSetR2 ⟨0, Or.inl rfl⟩)

private lemma eNegY2_mem_unitBallK2 : (WithLp.toLp 2 ![0, -1] : Euclid 2) ∈ unitBallK2 := by
  have h : (WithLp.toLp 2 ![0, -1] : Euclid 2) = -(WithLp.toLp 2 ![0, 1] : Euclid 2) := by
    ext i; fin_cases i <;> simp
  rw [h]; exact neg_mem_unitBallK2 ePosY2_mem_unitBallK2

private lemma zero_mem_unitBallK2 : (0 : Euclid 2) ∈ unitBallK2 := by
  have h0 : (0 : Euclid 2) = (1 / 2 : ℝ) • genVecR2 0 + (1 / 2 : ℝ) • (-genVecR2 0) := by
    rw [smul_neg, add_neg_cancel]
  rw [h0]
  exact convex_unitBallK2
    (subset_closure (subset_convexHull ℝ genSetR2 ⟨0, Or.inl rfl⟩))
    (subset_closure (subset_convexHull ℝ genSetR2 ⟨0, Or.inr rfl⟩))
    (by norm_num) (by norm_num) (by norm_num)

private lemma convex_smul_add_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) (h0 : (0 : E) ∈ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) : a • u + b • v ∈ C := by
  by_cases hsum : a + b = 0
  · have ha0 : a = 0 := le_antisymm (by linarith) ha
    have hb0 : b = 0 := le_antisymm (by linarith) hb
    simpa [ha0, hb0] using h0
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hsum)
    let t : ℝ := a + b
    have hp : (a / t) • u + (b / t) • v ∈ C :=
      hC hu hv (div_nonneg ha hpos.le) (div_nonneg hb hpos.le)
        (by rw [← add_div]; exact div_self hpos.ne')
    have hcomb : a • u + b • v = t • ((a / t) • u + (b / t) • v) + (1 - t) • (0 : E) := by
      rw [smul_zero, add_zero, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne']
    rw [hcomb]
    exact hC hp h0 hpos.le (sub_nonneg.mpr hab) (add_sub_cancel t 1)

/-- Strict positivity of the determinant `det2 (genVecR2 (k + 1)) (genVecR2 k)`. -/
lemma det2_genVecR2_succ_self (k : ℕ) :
    0 < det2 (genVecR2 (k + 1)) (genVecR2 k) := by
  rw [det2_apply, genVecR2_ofLp_zero, genVecR2_ofLp_one, genVecR2_ofLp_zero, genVecR2_ofLp_one]
  have hsub : Real.cos (partTheta (k + 1)) * Real.sin (partTheta k) -
      Real.sin (partTheta (k + 1)) * Real.cos (partTheta k) =
      Real.sin (partTheta k - partTheta (k + 1)) := by rw [Real.sin_sub]; ring
  rw [hsub, partTheta_eq_four_partBeta, partTheta_succ_eq_two_partBeta,
    show 4 * partBeta k - 2 * partBeta k = 2 * partBeta k by ring]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity [partBeta_pos k])
    (by linarith [partBeta_le_pi_div_eight k, Real.pi_pos])

/-- Determinant expansion of `w` in the basis `{genVecR2 (k + 1), genVecR2 k}`. -/
lemma det2_decomp (k : ℕ) (w : Euclid 2) :
    w = (det2 w (genVecR2 k) / det2 (genVecR2 (k + 1)) (genVecR2 k)) • genVecR2 (k + 1) +
      (det2 (genVecR2 (k + 1)) w / det2 (genVecR2 (k + 1)) (genVecR2 k)) • genVecR2 k := by
  have hD : det2 (genVecR2 (k + 1)) (genVecR2 k) ≠ 0 := (det2_genVecR2_succ_self k).ne'
  ext i; fin_cases i
  · change w.ofLp 0 =
        (det2 w (genVecR2 k) / det2 (genVecR2 (k + 1)) (genVecR2 k)) * (genVecR2 (k + 1)).ofLp 0 +
        (det2 (genVecR2 (k + 1)) w / det2 (genVecR2 (k + 1)) (genVecR2 k)) * (genVecR2 k).ofLp 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
    simp only [det2_apply]; ring
  · change w.ofLp 1 =
        (det2 w (genVecR2 k) / det2 (genVecR2 (k + 1)) (genVecR2 k)) * (genVecR2 (k + 1)).ofLp 1 +
        (det2 (genVecR2 (k + 1)) w / det2 (genVecR2 (k + 1)) (genVecR2 k)) * (genVecR2 k).ofLp 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
    simp only [det2_apply]; ring

private lemma normK2_le_one_mem_unitBallK2_pos {w : Euclid 2}
    (hw : normK2 w ≤ 1) (hw0 : 0 < w.ofLp 0) (hw1 : 0 < w.ofLp 1) :
    w ∈ unitBallK2 := by
  classical
  have h0_neg : det2 (genVecR2 0) w < 0 := by
    rw [det2_apply, genVecR2_ofLp_zero, genVecR2_ofLp_one, partTheta_def]; norm_num; linarith
  have hlim : Tendsto (fun k : ℕ ↦ det2 (genVecR2 k) w) atTop (𝓝 (w.ofLp 1)) := by
    have hcont : Continuous (fun u : Euclid 2 ↦ u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0) :=
      ((PiLp.continuous_apply 2 _ 0).mul continuous_const).sub
        ((PiLp.continuous_apply 2 _ 1).mul continuous_const)
    simpa [Function.comp_def, det2_apply] using (hcont.tendsto _).comp tendsto_genVecR2
  have hex : ∃ k : ℕ, 0 ≤ det2 (genVecR2 k) w := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hw1))
    exact ⟨K, (hK K le_rfl).le⟩
  let m : ℕ := Nat.find hex
  have hm_nonneg : 0 ≤ det2 (genVecR2 m) w := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun h ↦ by rw [h] at hm_nonneg; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk_neg : det2 (genVecR2 k) w < 0 := by
    by_contra hle; exact (Nat.find_min hex (by omega : k < m)) (not_lt.mp hle)
  have hk1_nonneg : 0 ≤ det2 (genVecR2 (k + 1)) w := by simpa [hk] using hm_nonneg
  let D : ℝ := det2 (genVecR2 (k + 1)) (genVecR2 k)
  have hD : 0 < D := det2_genVecR2_succ_self k
  let a : ℝ := det2 w (genVecR2 k) / D
  let b : ℝ := det2 (genVecR2 (k + 1)) w / D
  have ha : 0 ≤ a := div_nonneg (by
    dsimp [det2] at hk_neg ⊢; linarith) hD.le
  have hb : 0 ≤ b := div_nonneg hk1_nonneg hD.le
  have hw_eq : w = a • genVecR2 (k + 1) + b • genVecR2 k := det2_decomp k w
  have hab : a + b ≤ 1 := by
    have hinner : ⟪uVecR2 k, w⟫ = a + b := by
      rw [hw_eq, inner_add_right, inner_smul_right, inner_smul_right,
        inner_uVecR2_genVecR2_succ k, inner_uVecR2_genVecR2_self k]; ring
    rw [← hinner]
    exact (le_abs_self _).trans ((abs_inner_uVecR2_le_normK2 k w).trans hw)
  rw [hw_eq]
  exact convex_smul_add_smul_mem convex_unitBallK2 zero_mem_unitBallK2
    (subset_closure (subset_convexHull ℝ genSetR2 ⟨k + 1, Or.inl rfl⟩))
    (subset_closure (subset_convexHull ℝ genSetR2 ⟨k, Or.inl rfl⟩)) ha hb hab

private lemma normK2_le_one_mem_unitBallK2 {w : Euclid 2} (hw : normK2 w ≤ 1) :
    w ∈ unitBallK2 := by
  have hq2 : ∀ u : Euclid 2, normK2 u ≤ 1 → u.ofLp 0 ≤ 0 → 0 ≤ u.ofLp 1 →
      u ∈ unitBallK2 := by
    intro u hu hu0 hu1
    have hsub : -u.ofLp 0 + u.ofLp 1 ≤ 1 := by
      linarith [(abs_le.mp ((abs_sub_le_normK2 u).trans hu)).1]
    have hueq : u = (-u.ofLp 0) • (WithLp.toLp 2 ![-1, 0] : Euclid 2) +
        u.ofLp 1 • (WithLp.toLp 2 ![0, 1] : Euclid 2) := by ext i; fin_cases i <;> simp
    rw [hueq]
    exact convex_smul_add_smul_mem convex_unitBallK2 zero_mem_unitBallK2
      eNegX2_mem_unitBallK2 ePosY2_mem_unitBallK2 (by linarith) hu1 hsub
  rcases le_or_gt (w.ofLp 0) 0 with hw0 | hw0 <;>
    rcases le_or_gt (w.ofLp 1) 0 with hw1 | hw1
  · by_cases hy : w.ofLp 1 = 0
    · exact hq2 w hw hw0 (by rw [hy])
    · by_cases hx : w.ofLp 0 = 0
      · have hneg : -w ∈ unitBallK2 := hq2 (-w) (by rwa [map_neg_eq_map])
          (by simp only [PiLp.neg_apply, hx, neg_zero, le_rfl])
          (by simp only [PiLp.neg_apply, neg_nonneg, hw1])
        simpa using neg_mem_unitBallK2 hneg
      · have hneg : -w ∈ unitBallK2 := normK2_le_one_mem_unitBallK2_pos (by rwa [map_neg_eq_map])
          (by simp only [PiLp.neg_apply, neg_pos]; exact lt_of_le_of_ne hw0 hx)
          (by simp only [PiLp.neg_apply, neg_pos]; exact lt_of_le_of_ne hw1 hy)
        simpa using neg_mem_unitBallK2 hneg
  · exact hq2 w hw hw0 hw1.le
  · have hneg : -w ∈ unitBallK2 := hq2 (-w) (by rwa [map_neg_eq_map])
      (by simp only [PiLp.neg_apply, neg_nonpos, hw0.le])
      (by simp only [PiLp.neg_apply, neg_nonneg, hw1])
    simpa using neg_mem_unitBallK2 hneg
  · exact normK2_le_one_mem_unitBallK2_pos hw hw0 hw1

private lemma unitBallK2_subset_closedBall :
    unitBallK2 ⊆ Metric.closedBall (0 : Euclid 2) 1 := by
  have hsub : genSetR2 ⊆ Metric.closedBall (0 : Euclid 2) 1 := by
    rintro _ ⟨k, rfl | rfl⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_genVecR2 k]
    · rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_genVecR2 k]
  exact Metric.isClosed_closedBall.closure_subset_iff.mpr
    (convexHull_min hsub (convex_closedBall (0 : Euclid 2) 1))

private lemma unitBallK2_subset_normK2_le_one :
    unitBallK2 ⊆ {w : Euclid 2 | normK2 w ≤ 1} := by
  have hcont : Continuous normK2 :=
    continuous_of_convexOn_univ (convexOn_univ_seminorm normK2)
  have hclosed : IsClosed {w : Euclid 2 | normK2 w ≤ 1} := isClosed_le hcont continuous_const
  have hconv : Convex ℝ {w : Euclid 2 | normK2 w ≤ 1} := by
    simpa [Seminorm.closedBall, dist_zero_right] using normK2.convex_closedBall 0 1
  have hsub : genSetR2 ⊆ {w : Euclid 2 | normK2 w ≤ 1} := by
    rintro _ ⟨k, rfl | rfl⟩
    · exact (normK2_genVecR2 k).le
    · rw [mem_ofPred_eq, map_neg_eq_map]; exact (normK2_genVecR2 k).le
  exact hclosed.closure_subset_iff.mpr (convexHull_min hsub hconv)

/-- Domination of the Euclidean norm on `Euclid 2` by `normK2`. -/
theorem norm_le_normK2 (w : Euclid 2) : ‖w‖ ≤ normK2 w := by
  by_cases hw : w = 0
  · simp [hw]
  · have hpos : 0 < normK2 w :=
      lt_of_le_of_ne (apply_nonneg normK2 w)
        (fun h ↦ hw ((isNormSeminorm_iff.mp isNormSeminorm_normK2) w h.symm))
    have hmem : (normK2 w)⁻¹ • w ∈ unitBallK2 := by
      refine normK2_le_one_mem_unitBallK2 ?_
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hball := unitBallK2_subset_closedBall hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos, mul_one] at hball
    exact hball

private lemma norm_le_one_subset_partitionUnitBall :
    {x : Euclid 3 | partitionExampleNorm x ≤ 1} ⊆ partitionUnitBall := by
  have hconv : Convex ℝ partitionUnitBall := (convex_convexHull ℝ partitionUnitSet).closure
  have hlift : lift2To3 '' unitBallK2 ⊆ partitionUnitBall := by
    have hcl := image_closure_subset_closure_image lift2To3.continuous (s := convexHull ℝ genSetR2)
    have hhull : lift2To3 '' convexHull ℝ genSetR2 = convexHull ℝ (lift2To3 '' genSetR2) :=
      lift2To3.toLinearMap.image_convexHull genSetR2
    rw [hhull] at hcl
    exact hcl.trans (closure_mono (convexHull_mono image_genSetR2_subset_partitionUnitSet))
  have h0 : (0 : Euclid 3) ∈ partitionUnitBall := by
    have hz : (0 : Euclid 3) = lift2To3 0 := by ext i; fin_cases i <;> simp
    rw [hz]; exact hlift ⟨0, zero_mem_unitBallK2, rfl⟩
  have hzp : basisZ3 ∈ partitionUnitBall := by
    refine subset_closure (subset_convexHull ℝ partitionUnitSet ?_)
    rw [partitionUnitSet_def]
    exact Or.inl (Or.inl (by ext i; fin_cases i <;> simp [basisZ3_def]))
  have hzn : -basisZ3 ∈ partitionUnitBall := by
    refine subset_closure (subset_convexHull ℝ partitionUnitSet ?_)
    rw [partitionUnitSet_def]
    exact Or.inl (Or.inr (by ext i; fin_cases i <;> simp [basisZ3_def]))
  intro x hx
  rw [mem_ofPred_eq, partitionExampleNorm_apply] at hx
  let w : Euclid 2 := coordProj Fin.castSuccEmb x
  let z : ℝ := x.ofLp 2
  have hx_decomp : x = lift2To3 w + z • basisZ3 := by
    ext i; fin_cases i <;> simp [w, z, basisZ3_def]
  have hsign : |z| • (if 0 ≤ z then basisZ3 else -basisZ3) = z • basisZ3 := by
    split_ifs with hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg (not_le.mp hz), neg_smul, smul_neg, neg_neg]
  have hz_mem : (if 0 ≤ z then basisZ3 else -basisZ3) ∈ partitionUnitBall := by
    split_ifs <;> assumption
  by_cases hw0 : normK2 w = 0
  · have hweq : w = 0 := (isNormSeminorm_iff.mp isNormSeminorm_normK2) w hw0
    have hxeq : x = |z| • (if 0 ≤ z then basisZ3 else -basisZ3) + (0 : ℝ) • (0 : Euclid 3) := by
      rw [hx_decomp, hweq, map_zero, zero_add, zero_smul, add_zero, hsign]
    rw [hxeq]
    exact convex_smul_add_smul_mem hconv h0 hz_mem h0 (abs_nonneg z) le_rfl (by linarith)
  · have hpos : 0 < normK2 w := lt_of_le_of_ne (apply_nonneg normK2 w) (Ne.symm hw0)
    let w₁ : Euclid 2 := (normK2 w)⁻¹ • w
    have hw₁ : normK2 w₁ = 1 := by
      dsimp [w₁]
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hw₁_mem : lift2To3 w₁ ∈ partitionUnitBall :=
      hlift ⟨w₁, normK2_le_one_mem_unitBallK2 hw₁.le, rfl⟩
    have hxeq : x = normK2 w • lift2To3 w₁ + |z| • (if 0 ≤ z then basisZ3 else -basisZ3) := by
      rw [hx_decomp, hsign, ← map_smul, show normK2 w • w₁ = w by
        dsimp [w₁]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]]
    rw [hxeq]
    exact convex_smul_add_smul_mem hconv h0 hw₁_mem hz_mem hpos.le (abs_nonneg z) hx

/-- Characterization of `{x | partitionExampleNorm x ≤ 1}` as `partitionUnitBall`. -/
theorem setOf_partitionExampleNorm_le_one_eq :
    {x : Euclid 3 | partitionExampleNorm x ≤ 1} = partitionUnitBall :=
  Subset.antisymm norm_le_one_subset_partitionUnitBall partitionUnitBall_subset_norm_le_one

/-- Equality between the Minkowski gauge of `partitionUnitBall` and `partitionExampleNorm`. -/
theorem gauge_partitionUnitBall_eq (x : Euclid 3) :
    gauge partitionUnitBall x = partitionExampleNorm x := by
  by_cases hx : x = 0
  · rw [hx, gauge_zero, ← partitionExampleSeminorm_apply, map_zero]
  · have hpos : 0 < partitionExampleNorm x := by
      have hne : partitionExampleSeminorm x ≠ 0 := fun h ↦
        hx ((isNormSeminorm_iff.mp isNormSeminorm_partitionExampleSeminorm) x h)
      exact lt_of_le_of_ne (apply_nonneg partitionExampleSeminorm x)
        (by simpa [partitionExampleSeminorm_apply] using hne.symm)
    let r₀ : ℝ := partitionExampleNorm x
    have hr₀_mem : r₀⁻¹ • x ∈ partitionUnitBall := by
      rw [← setOf_partitionExampleNorm_le_one_eq, mem_ofPred_eq, ← partitionExampleSeminorm_apply,
        map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        partitionExampleSeminorm_apply, inv_mul_cancel₀ hpos.ne']
    have hx_mem : x ∈ r₀ • partitionUnitBall := by
      refine ⟨r₀⁻¹ • x, hr₀_mem, ?_⟩
      dsimp only; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    refine le_antisymm (gauge_le_of_mem hpos.le hx_mem) ?_
    rw [gauge_def]
    refine le_csInf ⟨r₀, hpos, hx_mem⟩ ?_
    rintro r ⟨hr0, y, hy, rfl⟩
    rw [← setOf_partitionExampleNorm_le_one_eq, mem_ofPred_eq] at hy
    change partitionExampleNorm (r • y) ≤ r
    rw [← partitionExampleSeminorm_apply, map_smul_eq_mul,
      Real.norm_of_nonneg (mem_Ioi.mp hr0).le, partitionExampleSeminorm_apply]
    exact mul_le_of_le_one_right (mem_Ioi.mp hr0).le hy

/-! ### 4. Non-Cylinder-Like Proof (Remark 5.3) -/

/-- Pointwise lower bound `doubleConeNormR3 u ≤ partitionExampleNorm u`. -/
theorem doubleConeNormR3_le_partitionExampleNorm (u : Euclid 3) :
    doubleConeNormR3 u ≤ partitionExampleNorm u := by
  rw [doubleConeNormR3_apply, partitionExampleNorm_apply,
    ← norm_coordProj_castSuccEmb_fin_three u]
  linarith [norm_le_normK2 (coordProj Fin.castSuccEmb u)]

private lemma normK2_ePosX2 : normK2 (WithLp.toLp 2 ![1, 0]) = 1 := by
  refine le_antisymm (unitBallK2_subset_normK2_le_one ePosX2_mem_unitBallK2) ?_
  calc (1 : ℝ) = ‖(WithLp.toLp 2 ![1, 0] : Euclid 2)‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
    _ ≤ normK2 (WithLp.toLp 2 ![1, 0]) := norm_le_normK2 _

/-- Proof that `partitionExampleNorm` is not cylinder-like on `Euclid 3`. -/
theorem not_isCylinderLike_partitionExampleNorm : ¬ IsCylinderLike partitionExampleNorm := by
  intro hcl
  let xbar : Euclid 3 := WithLp.toLp 2 ![2 / 3, 0, 1 / 3]
  let ybar : Euclid 3 := WithLp.toLp 2 ![1 / 3, 0, 2 / 3]
  have hne : xbar ≠ ybar := fun h ↦ by
    have h0 : xbar.ofLp 0 = ybar.ofLp 0 := congrArg (fun z : Euclid 3 ↦ z.ofLp 0) h
    dsimp [xbar, ybar] at h0; norm_num at h0
  have hxbar_val : partitionExampleNorm xbar = 1 := by
    have hw : coordProj Fin.castSuccEmb xbar = (2 / 3 : ℝ) • WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp [xbar]
    rw [partitionExampleNorm_apply, hw, map_smul_eq_mul, normK2_ePosX2,
      Real.norm_of_nonneg (by norm_num)]
    dsimp [xbar]; rw [abs_of_pos (by norm_num)]; norm_num
  have hybar_val : partitionExampleNorm ybar = 1 := by
    have hw : coordProj Fin.castSuccEmb ybar = (1 / 3 : ℝ) • WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp [ybar]
    rw [partitionExampleNorm_apply, hw, map_smul_eq_mul, normK2_ePosX2,
      Real.norm_of_nonneg (by norm_num)]
    dsimp [ybar]; rw [abs_of_pos (by norm_num)]; norm_num
  obtain ⟨ε, hε0, δ, hδ0, hx_cl, _⟩ :=
    hcl.exists_eps_delta xbar ybar hne (hxbar_val.trans hybar_val.symm)
  have htan_tend : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) * Real.tan (partTheta k)) atTop (𝓝 0) := by
    have hs : Tendsto (fun k : ℕ ↦ Real.sin (partTheta k)) atTop (𝓝 0) := by
      simpa [Function.comp_def, partTheta_def, Real.sin_zero] using
        (Real.continuous_sin.tendsto 0).comp tendsto_pi_div_two_pow
    have hc : Tendsto (fun k : ℕ ↦ Real.cos (partTheta k)) atTop (𝓝 1) := by
      simpa [Function.comp_def, partTheta_def, Real.cos_zero] using
        (Real.continuous_cos.tendsto 0).comp tendsto_pi_div_two_pow
    have ht : Tendsto (fun k : ℕ ↦ Real.tan (partTheta k)) atTop (𝓝 0) := by
      simpa [Pi.div_def, Real.tan_eq_sin_div_cos] using hs.div hc one_ne_zero
    simpa using tendsto_const_nhds.mul ht
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htan_tend.eventually (gt_mem_nhds hδ0))
  let k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hθ_lt : partTheta k < Real.pi / 2 :=
    (partTheta_le_pi_div_four_of_pos hk1).trans_lt (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (partTheta k) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [partTheta_pos k, Real.pi_pos], hθ_lt⟩
  have hsin_pos : 0 < Real.sin (partTheta k) :=
    Real.sin_pos_of_pos_of_lt_pi (partTheta_pos k) (hθ_lt.trans (by linarith [Real.pi_pos]))
  let η : ℝ := (2 / 3 : ℝ) * Real.tan (partTheta k)
  have hη0 : 0 < η :=
    mul_pos (by norm_num) (by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos)
  have hηδ : η < δ := hK k (le_max_left K 1)
  let x : Euclid 3 := WithLp.toLp 2 ![2 / 3, η, 1 / 3]
  have hx_mem : x ∈ Metric.ball xbar δ := by
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    dsimp [x, xbar]
    have hsum : |(2 / 3 : ℝ) - 2 / 3| ^ 2 + |η - 0| ^ 2 + |(1 / 3 : ℝ) - 1 / 3| ^ 2 = η ^ 2 := by
      rw [sq_abs, sq_abs, sq_abs]; ring
    rw [hsum, Real.sqrt_sq hη0.le]; exact hηδ
  have hineq := hx_cl x hx_mem
  have hw_ray :
      coordProj Fin.castSuccEmb x = ((2 / 3 : ℝ) / Real.cos (partTheta k)) • genVecR2 k := by
    ext i; fin_cases i
    · simp [x, genVecR2_ofLp_zero, div_mul_cancel₀ _ hcos_pos.ne']
    · simp [x, η, Real.tan_eq_sin_div_cos, genVecR2_ofLp_one]; ring
  have hnorm_eq : partitionExampleNorm x = doubleConeNormR3 x := by
    have hcpos : 0 ≤ (2 / 3 : ℝ) / Real.cos (partTheta k) := div_nonneg (by norm_num) hcos_pos.le
    rw [partitionExampleNorm_apply, hw_ray, map_smul_eq_mul, Real.norm_of_nonneg hcpos,
      normK2_genVecR2 k, mul_one, doubleConeNormR3_apply, ← norm_coordProj_castSuccEmb_fin_three x,
      hw_ray, norm_smul, Real.norm_of_nonneg hcpos, norm_genVecR2 k, mul_one]
  have hdc_lt : doubleConeNormR3 x < doubleConeNormR3 (x - ε • (xbar - ybar)) := by
    have hx_val : doubleConeNormR3 x = Real.sqrt ((2 / 3 : ℝ) ^ 2 + η ^ 2) + 1 / 3 := by
      rw [doubleConeNormR3_apply]; dsimp [x]; rw [abs_of_pos (by norm_num)]
    have hx_shift_val : doubleConeNormR3 (x - ε • (xbar - ybar)) =
        Real.sqrt ((2 / 3 - ε / 3) ^ 2 + η ^ 2) + (1 / 3 + ε / 3) := by
      rw [doubleConeNormR3_apply]; dsimp [x, xbar, ybar]
      have h0 : (2 / 3 : ℝ) - ε * (2 / 3 - 1 / 3) = 2 / 3 - ε / 3 := by ring
      have h1 : η - ε * (0 - 0) = η := by ring
      have h2 : (1 / 3 : ℝ) - ε * (1 / 3 - 2 / 3) = 1 / 3 + ε / 3 := by ring
      rw [h0, h1, h2, abs_of_pos (by linarith)]
    rw [hx_val, hx_shift_val]
    let A : ℝ := Real.sqrt ((2 / 3 - ε / 3) ^ 2 + η ^ 2)
    let B : ℝ := Real.sqrt ((2 / 3 : ℝ) ^ 2 + η ^ 2)
    change B + 1 / 3 < A + (1 / 3 + ε / 3)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hA_sq : A ^ 2 = (2 / 3 - ε / 3) ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
    have hB_sq : B ^ 2 = (2 / 3 : ℝ) ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
    have hA_gt : 2 / 3 - ε / 3 < A := by by_contra hge; nlinarith [sq_pos_of_pos hη0]
    by_contra hle
    nlinarith
  have hchain : doubleConeNormR3 (x - ε • (xbar - ybar)) ≤ doubleConeNormR3 x :=
    (doubleConeNormR3_le_partitionExampleNorm _).trans (hineq.trans hnorm_eq.le)
  linarith

/-- Proof that `partitionExampleSeminorm` fails `IsCylinderLikeNorm`. -/
theorem not_isCylinderLikeNorm_partitionExampleSeminorm :
    ¬ IsCylinderLikeNorm partitionExampleSeminorm := by
  intro h
  apply not_isCylinderLike_partitionExampleNorm
  have heq : (fun x : Euclid 3 ↦ partitionExampleSeminorm x) = partitionExampleNorm := by
    ext x; exact partitionExampleSeminorm_apply x
  rw [← heq]; exact h.isCylinderLike

/-! ### 5. Countable Borel Partition and Partition Cylinder-Like Property -/

/-- Countable Borel partition of $\mathbb{R}^2$ into $\{0\}$, the open quadrants $Q_2, Q_4$,
the open horizontal rays $R_\infty^\pm$, the generating rays $R_k^\pm$, and the open sectors
$S_k^\pm$. -/
def pieceR2 (p : ℕ) : Set (Euclid 2) :=
  if p < 5 then
    if p = 0 then {0}
    else if p = 1 then {w : Euclid 2 | w.ofLp 0 < 0 ∧ 0 < w.ofLp 1}
    else if p = 2 then {w : Euclid 2 | 0 < w.ofLp 0 ∧ w.ofLp 1 < 0}
    else if p = 3 then {w : Euclid 2 | 0 < w.ofLp 0 ∧ w.ofLp 1 = 0}
    else {w : Euclid 2 | w.ofLp 0 < 0 ∧ w.ofLp 1 = 0}
  else
    let n := p - 5
    let k := n / 4
    if n % 4 = 0 then {w : Euclid 2 | det2 (genVecR2 k) w = 0 ∧ 0 < ⟪genVecR2 k, w⟫}
    else if n % 4 = 1 then {w : Euclid 2 | det2 (genVecR2 k) w = 0 ∧ ⟪genVecR2 k, w⟫ < 0}
    else if n % 4 = 2 then
      {w : Euclid 2 | 0 < det2 w (genVecR2 k) ∧ 0 < det2 (genVecR2 (k + 1)) w}
    else {w : Euclid 2 | det2 w (genVecR2 k) < 0 ∧ det2 (genVecR2 (k + 1)) w < 0}

@[simp]
theorem pieceR2_zero : pieceR2 0 = {0} := by simp [pieceR2]

@[simp]
theorem pieceR2_one : pieceR2 1 = {w : Euclid 2 | w.ofLp 0 < 0 ∧ 0 < w.ofLp 1} := by
  simp [pieceR2]

@[simp]
theorem pieceR2_two : pieceR2 2 = {w : Euclid 2 | 0 < w.ofLp 0 ∧ w.ofLp 1 < 0} := by
  simp [pieceR2]

@[simp]
theorem pieceR2_three : pieceR2 3 = {w : Euclid 2 | 0 < w.ofLp 0 ∧ w.ofLp 1 = 0} := by
  simp [pieceR2]

@[simp]
theorem pieceR2_four : pieceR2 4 = {w : Euclid 2 | w.ofLp 0 < 0 ∧ w.ofLp 1 = 0} := by
  simp [pieceR2]

/-- Explicit characterization of the positive generating ray `pieceR2 (5 + 4 * k)`. -/
theorem pieceR2_rayPos (k : ℕ) :
    pieceR2 (5 + 4 * k) = {w : Euclid 2 | det2 (genVecR2 k) w = 0 ∧ 0 < ⟪genVecR2 k, w⟫} := by
  have hk : (5 + 4 * k - 5) / 4 = k := by omega
  have hm : (5 + 4 * k - 5) % 4 = 0 := by omega
  rw [pieceR2, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  dsimp only; rw [hk, hm, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Explicit characterization of the negative generating ray `pieceR2 (5 + 4 * k + 1)`. -/
theorem pieceR2_rayNeg (k : ℕ) :
    pieceR2 (5 + 4 * k + 1) =
      {w : Euclid 2 | det2 (genVecR2 k) w = 0 ∧ ⟪genVecR2 k, w⟫ < 0} := by
  have hk : (5 + 4 * k + 1 - 5) / 4 = k := by omega
  have hm : (5 + 4 * k + 1 - 5) % 4 = 1 := by omega
  rw [pieceR2, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  dsimp only
  rw [hk, hm, ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.one_ne_zero h)),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Explicit characterization of the positive open sector `pieceR2 (5 + 4 * k + 2)`. -/
theorem pieceR2_secPos (k : ℕ) :
    pieceR2 (5 + 4 * k + 2) =
      {w : Euclid 2 | 0 < det2 w (genVecR2 k) ∧ 0 < det2 (genVecR2 (k + 1)) w} := by
  have hk : (5 + 4 * k + 2 - 5) / 4 = k := by omega
  have hm : (5 + 4 * k + 2 - 5) % 4 = 2 := by omega
  rw [pieceR2, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  dsimp only
  rw [hk, hm, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Explicit characterization of the negative open sector `pieceR2 (5 + 4 * k + 3)`. -/
theorem pieceR2_secNeg (k : ℕ) :
    pieceR2 (5 + 4 * k + 3) =
      {w : Euclid 2 | det2 w (genVecR2 k) < 0 ∧ det2 (genVecR2 (k + 1)) w < 0} := by
  have hk : (5 + 4 * k + 3 - 5) / 4 = k := by omega
  have hm : (5 + 4 * k + 3 - 5) % 4 = 3 := by omega
  rw [pieceR2, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  dsimp only
  rw [hk, hm, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]

/-- The 3-piece sign partition of the $z$-axis $\mathbb{R}$ into $(0, \infty)$, $\{0\}$, and
$(-\infty, 0)$. -/
def zStratum (s : Fin 3) : Set ℝ :=
  if s = 0 then Ioi 0 else if s = 1 then {0} else Iio 0

@[simp]
theorem zStratum_zero : zStratum 0 = Ioi 0 := by simp [zStratum]

@[simp]
theorem zStratum_one : zStratum 1 = {0} := by simp [zStratum]

@[simp]
theorem zStratum_two : zStratum 2 = Iio 0 := by simp [zStratum]

/-- Explicit countable pairwise-disjoint Borel partition of $\mathbb{R}^3$ witnessing
`IsPartitionCylinderLike` for `partitionExampleNorm`. -/
def partitionSets (n : ℕ) : Set (Euclid 3) :=
  {x : Euclid 3 | coordProj Fin.castSuccEmb x ∈ pieceR2 (n / 3) ∧
    x.ofLp 2 ∈ zStratum ⟨n % 3, Nat.mod_lt n (by decide)⟩}

theorem partitionSets_def (n : ℕ) :
    partitionSets n =
      {x : Euclid 3 | coordProj Fin.castSuccEmb x ∈ pieceR2 (n / 3) ∧
        x.ofLp 2 ∈ zStratum ⟨n % 3, Nat.mod_lt n (by decide)⟩} := by rfl

@[simp]
theorem mem_partitionSets_iff {n : ℕ} {x : Euclid 3} :
    x ∈ partitionSets n ↔
      coordProj Fin.castSuccEmb x ∈ pieceR2 (n / 3) ∧
        x.ofLp 2 ∈ zStratum ⟨n % 3, Nat.mod_lt n (by decide)⟩ := Iff.rfl

private lemma continuous_coordProj_castSuccEmb :
    Continuous (coordProj (M := 3) (N := 2) Fin.castSuccEmb) :=
  Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε, hε, fun y hy ↦ (dist_coordProj_le Fin.castSuccEmb y x).trans_lt hy⟩

private lemma continuous_det2_left (v : Euclid 2) : Continuous (fun w ↦ det2 w v) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).mul continuous_const).sub
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).mul continuous_const)

private lemma continuous_det2_right (u : Euclid 2) : Continuous (fun w ↦ det2 u w) :=
  (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).sub
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))

/-- Borel measurability of every 2D partition piece `pieceR2 p`. -/
theorem measurableSet_pieceR2 (p : ℕ) : MeasurableSet (pieceR2 p) := by
  have hc0 : Continuous (fun w : Euclid 2 ↦ w.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun w : Euclid 2 ↦ w.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  rcases Nat.lt_or_ge p 5 with hp | hp
  · interval_cases p
    · exact (isClosed_singleton : IsClosed ({0} : Set (Euclid 2))).measurableSet
    · exact (isOpen_lt hc0 continuous_const).measurableSet.inter
        (isOpen_lt continuous_const hc1).measurableSet
    · exact (isOpen_lt continuous_const hc0).measurableSet.inter
        (isOpen_lt hc1 continuous_const).measurableSet
    · exact (isOpen_lt continuous_const hc0).measurableSet.inter
        (isClosed_eq hc1 continuous_const).measurableSet
    · exact (isOpen_lt hc0 continuous_const).measurableSet.inter
        (isClosed_eq hc1 continuous_const).measurableSet
  · set k := (p - 5) / 4
    have hin : Continuous (fun w : Euclid 2 ↦ ⟪genVecR2 k, w⟫) :=
      continuous_const.inner continuous_id
    have hm : (p - 5) % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases hmod : (p - 5) % 4
    · rw [show p = 5 + 4 * k by omega, pieceR2_rayPos]
      exact (isClosed_eq (continuous_det2_right _) continuous_const).measurableSet.inter
        (isOpen_lt continuous_const hin).measurableSet
    · rw [show p = 5 + 4 * k + 1 by omega, pieceR2_rayNeg]
      exact (isClosed_eq (continuous_det2_right _) continuous_const).measurableSet.inter
        (isOpen_lt hin continuous_const).measurableSet
    · rw [show p = 5 + 4 * k + 2 by omega, pieceR2_secPos]
      exact (isOpen_lt continuous_const (continuous_det2_left _)).measurableSet.inter
        (isOpen_lt continuous_const (continuous_det2_right _)).measurableSet
    · rw [show p = 5 + 4 * k + 3 by omega, pieceR2_secNeg]
      exact (isOpen_lt (continuous_det2_left _) continuous_const).measurableSet.inter
        (isOpen_lt (continuous_det2_right _) continuous_const).measurableSet

/-- Borel measurability of every vertical stratum `zStratum s`. -/
theorem measurableSet_zStratum (s : Fin 3) : MeasurableSet (zStratum s) := by
  fin_cases s <;> simp [measurableSet_Ioi, measurableSet_Iio]

/-- Borel measurability of every 3D partition set `partitionSets n`. -/
theorem measurableSet_partitionSets (n : ℕ) : MeasurableSet (partitionSets n) :=
  ((measurableSet_pieceR2 _).preimage continuous_coordProj_castSuccEmb.measurable).inter
    ((measurableSet_zStratum _).preimage
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable)

private lemma partTheta_lt_partTheta {a b : ℕ} (hab : a < b) : partTheta b < partTheta a := by
  rw [partTheta_def, partTheta_def]
  exact div_lt_div_of_pos_left Real.pi_pos (by positivity)
    (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega))

private lemma det2_genVecR2_genVecR2 (a b : ℕ) :
    det2 (genVecR2 a) (genVecR2 b) = Real.sin (partTheta b - partTheta a) := by
  rw [det2_apply, genVecR2_ofLp_zero, genVecR2_ofLp_one, genVecR2_ofLp_zero, genVecR2_ofLp_one,
    Real.sin_sub]; ring

private lemma det2_genVecR2_neg_of_lt {a b : ℕ} (hab : a < b) :
    det2 (genVecR2 a) (genVecR2 b) < 0 := by
  rw [det2_genVecR2_genVecR2, ← neg_pos, ← Real.sin_neg, neg_sub]
  exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (partTheta_lt_partTheta hab))
    (by linarith [partTheta_pos b, partTheta_le_pi_div_two a, Real.pi_pos])

private lemma det2_genVecR2_pos_of_lt {a b : ℕ} (hab : a < b) :
    0 < det2 (genVecR2 b) (genVecR2 a) := by
  rw [det2_genVecR2_genVecR2]
  exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (partTheta_lt_partTheta hab))
    (by linarith [partTheta_pos b, partTheta_le_pi_div_two a, Real.pi_pos])

/-- Nonnegativity of the first coordinate `(genVecR2 k).ofLp 0`. -/
lemma cos_partTheta_nonneg (k : ℕ) : 0 ≤ (genVecR2 k).ofLp 0 := by
  rw [genVecR2_ofLp_zero]
  exact Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [partTheta_pos k, Real.pi_pos], partTheta_le_pi_div_two k⟩

/-- Strict positivity of `(genVecR2 k).ofLp 0` for `1 ≤ k`. -/
lemma cos_partTheta_pos_of_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (genVecR2 k).ofLp 0 := by
  rw [genVecR2_ofLp_zero]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [partTheta_pos k, Real.pi_pos],
    (partTheta_le_pi_div_four_of_pos hk).trans_lt (by linarith [Real.pi_pos])⟩

/-- Strict positivity of the second coordinate `(genVecR2 k).ofLp 1`. -/
lemma sin_partTheta_pos (k : ℕ) : 0 < (genVecR2 k).ofLp 1 := by
  rw [genVecR2_ofLp_one]
  exact Real.sin_pos_of_pos_of_lt_pi (partTheta_pos k)
    ((partTheta_le_pi_div_two k).trans_lt (by linarith [Real.pi_pos]))

/-- Positive scalar multiple form for points `w ∈ pieceR2 (5 + 4 * k)`. -/
lemma mem_pieceR2_rayPos_eq_smul {k : ℕ} {w : Euclid 2}
    (hw : w ∈ pieceR2 (5 + 4 * k)) :
    w = ⟪genVecR2 k, w⟫ • genVecR2 k ∧ 0 < ⟪genVecR2 k, w⟫ := by
  rw [pieceR2_rayPos] at hw
  refine ⟨?_, hw.2⟩
  have hsq : (genVecR2 k).ofLp 0 ^ 2 + (genVecR2 k).ofLp 1 ^ 2 = 1 := by
    simp [Real.cos_sq_add_sin_sq]
  have hdet : (genVecR2 k).ofLp 0 * w.ofLp 1 - (genVecR2 k).ofLp 1 * w.ofLp 0 = 0 := hw.1
  have hin : ⟪genVecR2 k, w⟫ =
      (genVecR2 k).ofLp 0 * w.ofLp 0 + (genVecR2 k).ofLp 1 * w.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
  ext i; fin_cases i
  · change w.ofLp 0 = ⟪genVecR2 k, w⟫ * (genVecR2 k).ofLp 0
    rw [hin]; linear_combination -w.ofLp 0 * hsq - (genVecR2 k).ofLp 1 * hdet
  · change w.ofLp 1 = ⟪genVecR2 k, w⟫ * (genVecR2 k).ofLp 1
    rw [hin]; linear_combination -w.ofLp 1 * hsq + (genVecR2 k).ofLp 0 * hdet

/-- Coordinate and `det2` sign properties along the ray `pieceR2 (5 + 4 * k)`. -/
lemma det2_rayPos_signs {k : ℕ} {w : Euclid 2} (hw : w ∈ pieceR2 (5 + 4 * k)) :
    0 ≤ w.ofLp 0 ∧ 0 < w.ofLp 1 ∧
      (∀ m < k, det2 (genVecR2 m) w < 0) ∧
      det2 (genVecR2 k) w = 0 ∧
      (∀ m, k < m → 0 < det2 (genVecR2 m) w) := by
  obtain ⟨heq, hr⟩ := mem_pieceR2_rayPos_eq_smul hw
  have hdet (m : ℕ) : det2 (genVecR2 m) w =
      ⟪genVecR2 k, w⟫ * det2 (genVecR2 m) (genVecR2 k) := by
    conv_lhs => rw [heq]
    simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_, fun m hm ↦ ?_, ?_, fun m hm ↦ ?_⟩
  · rw [heq, PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg hr.le (cos_partTheta_nonneg k)
  · rw [heq, PiLp.smul_apply, smul_eq_mul]; exact mul_pos hr (sin_partTheta_pos k)
  · rw [hdet]; exact mul_neg_of_pos_of_neg hr (det2_genVecR2_neg_of_lt hm)
  · rw [hdet, det2_apply]; ring
  · rw [hdet]; exact mul_pos hr (det2_genVecR2_pos_of_lt hm)

/-- Coordinate and `det2` sign properties in the sector `pieceR2 (5 + 4 * k + 2)`. -/
lemma mem_pieceR2_secPos_signs {k : ℕ} {w : Euclid 2}
    (hw : w ∈ pieceR2 (5 + 4 * k + 2)) :
    0 < w.ofLp 0 ∧ 0 < w.ofLp 1 ∧
      (∀ m ≤ k, det2 (genVecR2 m) w < 0) ∧
      (∀ m, k + 1 ≤ m → 0 < det2 (genVecR2 m) w) := by
  rw [pieceR2_secPos] at hw
  let D := det2 (genVecR2 (k + 1)) (genVecR2 k)
  have hD : 0 < D := det2_genVecR2_succ_self k
  let a := det2 w (genVecR2 k) / D
  let b := det2 (genVecR2 (k + 1)) w / D
  have ha : 0 < a := div_pos hw.1 hD
  have hb : 0 < b := div_pos hw.2 hD
  have hdec : w = a • genVecR2 (k + 1) + b • genVecR2 k := det2_decomp k w
  have hdet (m : ℕ) : det2 (genVecR2 m) w =
      a * det2 (genVecR2 m) (genVecR2 (k + 1)) + b * det2 (genVecR2 m) (genVecR2 k) := by
    conv_lhs => rw [hdec]
    simp only [det2_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hdec, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith [mul_pos ha (cos_partTheta_pos_of_pos (Nat.le_add_left 1 k)),
      mul_nonneg hb.le (cos_partTheta_nonneg k)]
  · rw [hdec, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_pos (mul_pos ha (sin_partTheta_pos (k + 1))) (mul_pos hb (sin_partTheta_pos k))
  · rw [hdet]
    have h1 : det2 (genVecR2 m) (genVecR2 (k + 1)) < 0 := det2_genVecR2_neg_of_lt (by omega)
    have h2 : det2 (genVecR2 m) (genVecR2 k) ≤ 0 := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · simp only [det2_apply]; linarith
      · exact (det2_genVecR2_neg_of_lt hlt).le
    nlinarith
  · rw [hdet]
    have h1 : 0 ≤ det2 (genVecR2 m) (genVecR2 (k + 1)) := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · simp only [det2_apply]; linarith
      · exact (det2_genVecR2_pos_of_lt hlt).le
    have h2 : 0 < det2 (genVecR2 m) (genVecR2 k) := det2_genVecR2_pos_of_lt (by omega)
    nlinarith

lemma mem_pieceR2_rayNeg_iff {k : ℕ} {w : Euclid 2} :
    w ∈ pieceR2 (5 + 4 * k + 1) ↔ -w ∈ pieceR2 (5 + 4 * k) := by
  rw [pieceR2_rayNeg, pieceR2_rayPos]
  simp only [mem_ofPred_eq, det2_apply, PiLp.neg_apply, inner_neg_right]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

lemma mem_pieceR2_secNeg_iff {k : ℕ} {w : Euclid 2} :
    w ∈ pieceR2 (5 + 4 * k + 3) ↔ -w ∈ pieceR2 (5 + 4 * k + 2) := by
  rw [pieceR2_secNeg, pieceR2_secPos]
  simp only [mem_ofPred_eq, det2_apply, PiLp.neg_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma pieceR2_pos_quad_unique {p q : ℕ} {w : Euclid 2}
    (hp : ∃ k, p = 5 + 4 * k ∨ p = 5 + 4 * k + 2)
    (hq : ∃ j, q = 5 + 4 * j ∨ q = 5 + 4 * j + 2)
    (hwp : w ∈ pieceR2 p) (hwq : w ∈ pieceR2 q) : p = q := by
  rcases hp with ⟨k, rfl | rfl⟩ <;> rcases hq with ⟨j, rfl | rfl⟩
  · obtain ⟨_, _, hlt, _, hgt⟩ := det2_rayPos_signs hwp
    have hj := (det2_rayPos_signs hwq).2.2.2.1
    rcases lt_trichotomy j k with h | rfl | h
    · linarith [hlt j h]
    · rfl
    · linarith [hgt j h]
  · obtain ⟨_, _, hlt, _, _⟩ := det2_rayPos_signs hwp
    obtain ⟨_, _, hjlt, hjgt⟩ := mem_pieceR2_secPos_signs hwq
    rcases le_or_gt k j with h | h
    · linarith [hjlt k h]
    · rcases eq_or_lt_of_le (show j + 1 ≤ k from h) with rfl | hlt'
      · linarith [hjgt (j + 1) le_rfl]
      · linarith [hlt (j + 1) hlt', hjgt (j + 1) le_rfl]
  · obtain ⟨_, _, hklt, hkgt⟩ := mem_pieceR2_secPos_signs hwp
    obtain ⟨_, _, hjlt, _, _⟩ := det2_rayPos_signs hwq
    rcases le_or_gt j k with h | h
    · linarith [hklt j h]
    · rcases eq_or_lt_of_le (show k + 1 ≤ j from h) with rfl | hlt'
      · linarith [hkgt (k + 1) le_rfl]
      · linarith [hjlt (k + 1) hlt', hkgt (k + 1) le_rfl]
  · obtain ⟨_, _, hklt, hkgt⟩ := mem_pieceR2_secPos_signs hwp
    obtain ⟨_, _, hjlt, hjgt⟩ := mem_pieceR2_secPos_signs hwq
    rcases lt_trichotomy k j with h | rfl | h
    · linarith [hkgt (k + 1) le_rfl, hjlt (k + 1) (by omega)]
    · rfl
    · linarith [hjgt (j + 1) le_rfl, hklt (j + 1) (by omega)]

/-- Case dichotomy on coordinates and indices for `w ∈ pieceR2 p`. -/
lemma pieceR2_mem_bounds {p : ℕ} {w : Euclid 2} (hw : w ∈ pieceR2 p) :
    (p = 0 ∧ w.ofLp 0 = 0 ∧ w.ofLp 1 = 0) ∨
    (p = 1 ∧ w.ofLp 0 < 0 ∧ 0 < w.ofLp 1) ∨
    (p = 2 ∧ 0 < w.ofLp 0 ∧ w.ofLp 1 < 0) ∨
    (p = 3 ∧ 0 < w.ofLp 0 ∧ w.ofLp 1 = 0) ∨
    (p = 4 ∧ w.ofLp 0 < 0 ∧ w.ofLp 1 = 0) ∨
    (0 ≤ w.ofLp 0 ∧ 0 < w.ofLp 1 ∧ ∃ k, p = 5 + 4 * k ∨ p = 5 + 4 * k + 2) ∨
    (w.ofLp 0 ≤ 0 ∧ w.ofLp 1 < 0 ∧ ∃ k, p = 5 + 4 * k + 1 ∨ p = 5 + 4 * k + 3) := by
  rcases Nat.lt_or_ge p 5 with hp | hp
  · interval_cases p
    · rw [pieceR2_zero, mem_singleton_iff] at hw; exact Or.inl ⟨rfl, by simp [hw]⟩
    · exact Or.inr (Or.inl ⟨rfl, hw⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩))))
  · set k := (p - 5) / 4
    have hm : (p - 5) % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases hmod : (p - 5) % 4
    · have hp_eq : p = 5 + 4 * k := by omega
      rw [hp_eq] at hw
      obtain ⟨h0, h1, _⟩ := det2_rayPos_signs hw
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, k, Or.inl hp_eq⟩)))))
    · have hp_eq : p = 5 + 4 * k + 1 := by omega
      rw [hp_eq] at hw
      obtain ⟨h0, h1, _⟩ := det2_rayPos_signs (mem_pieceR2_rayNeg_iff.mp hw)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by simpa using h0, by simpa using h1, k, Or.inl hp_eq⟩)))))
    · have hp_eq : p = 5 + 4 * k + 2 := by omega
      rw [hp_eq] at hw
      obtain ⟨h0, h1, _⟩ := mem_pieceR2_secPos_signs hw
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0.le, h1, k, Or.inr hp_eq⟩)))))
    · have hp_eq : p = 5 + 4 * k + 3 := by omega
      rw [hp_eq] at hw
      obtain ⟨h0, h1, _⟩ := mem_pieceR2_secPos_signs (mem_pieceR2_secNeg_iff.mp hw)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by simpa using h0.le, by simpa using h1, k, Or.inr hp_eq⟩)))))

private lemma pieceR2_unique {p q : ℕ} {w : Euclid 2}
    (hp : w ∈ pieceR2 p) (hq : w ∈ pieceR2 q) : p = q := by
  rcases pieceR2_mem_bounds hp with
      ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ |
      ⟨rfl, ha0, ha1⟩ | ⟨ha0, ha1, hpk⟩ | ⟨ha0, ha1, hpk⟩ <;>
    rcases pieceR2_mem_bounds hq with
      ⟨rfl, hb0, hb1⟩ | ⟨rfl, hb0, hb1⟩ | ⟨rfl, hb0, hb1⟩ | ⟨rfl, hb0, hb1⟩ |
      ⟨rfl, hb0, hb1⟩ | ⟨hb0, hb1, hqj⟩ | ⟨hb0, hb1, hqj⟩
  all_goals try rfl
  all_goals try (exfalso; linarith)
  · exact pieceR2_pos_quad_unique hpk hqj hp hq
  · rcases hpk with ⟨k, rfl | rfl⟩ <;> rcases hqj with ⟨j, rfl | rfl⟩
    · have := pieceR2_pos_quad_unique ⟨k, Or.inl rfl⟩ ⟨j, Or.inl rfl⟩
        (mem_pieceR2_rayNeg_iff.mp hp) (mem_pieceR2_rayNeg_iff.mp hq); omega
    · have := pieceR2_pos_quad_unique ⟨k, Or.inl rfl⟩ ⟨j, Or.inr rfl⟩
        (mem_pieceR2_rayNeg_iff.mp hp) (mem_pieceR2_secNeg_iff.mp hq); omega
    · have := pieceR2_pos_quad_unique ⟨k, Or.inr rfl⟩ ⟨j, Or.inl rfl⟩
        (mem_pieceR2_secNeg_iff.mp hp) (mem_pieceR2_rayNeg_iff.mp hq); omega
    · have := pieceR2_pos_quad_unique ⟨k, Or.inr rfl⟩ ⟨j, Or.inr rfl⟩
        (mem_pieceR2_secNeg_iff.mp hp) (mem_pieceR2_secNeg_iff.mp hq); omega

/-- Pairwise disjointness of the 2D partition pieces `pieceR2`. -/
theorem pairwise_disjoint_pieceR2 : Pairwise (Function.onFun Disjoint pieceR2) := fun _ _ hpq ↦
  Set.disjoint_left.mpr fun _ h1 h2 ↦ hpq (pieceR2_unique h1 h2)

/-- Pairwise disjointness of the 3D partition sets `partitionSets`. -/
theorem pairwise_disjoint_partitionSets : Pairwise (Function.onFun Disjoint partitionSets) := by
  intro m n hmn
  refine Set.disjoint_left.mpr fun x hm hn ↦ hmn ?_
  have hp := pieceR2_unique hm.1 hn.1
  have h1 : x.ofLp 2 ∈ zStratum ⟨m % 3, Nat.mod_lt m (by decide)⟩ := hm.2
  have h2 : x.ofLp 2 ∈ zStratum ⟨n % 3, Nat.mod_lt n (by decide)⟩ := hn.2
  generalize hs₁ : (⟨m % 3, Nat.mod_lt m (by decide)⟩ : Fin 3) = s₁ at h1
  generalize hs₂ : (⟨n % 3, Nat.mod_lt n (by decide)⟩ : Fin 3) = s₂ at h2
  have hs : s₁ = s₂ := by
    by_contra hne
    fin_cases s₁ <;> fin_cases s₂ <;> simp [zStratum] at h1 h2
    all_goals first | exact hne rfl | linarith
  have hmod : m % 3 = n % 3 := by
    have h := congrArg Fin.val hs
    rw [← hs₁, ← hs₂] at h
    exact h
  omega

private lemma mem_iUnion_pieceR2_pos {w : Euclid 2} (hw0 : 0 ≤ w.ofLp 0) (hw1 : 0 < w.ofLp 1) :
    ∃ p : ℕ, w ∈ pieceR2 p := by
  classical
  by_cases hx : w.ofLp 0 = 0
  · refine ⟨5, ?_⟩
    have hθ0 : partTheta 0 = Real.pi / 2 := by rw [partTheta_def]; norm_num
    rw [show (5 : ℕ) = 5 + 4 * 0 by norm_num, pieceR2_rayPos, mem_ofPred_eq, det2_apply,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, genVecR2_ofLp_zero, genVecR2_ofLp_one, hθ0,
      Real.cos_pi_div_two, Real.sin_pi_div_two, hx, mul_zero, zero_mul, sub_zero, zero_add,
      mul_one, true_and]
    exact hw1
  · have hx0 : 0 < w.ofLp 0 := lt_of_le_of_ne hw0 (Ne.symm hx)
    have h0_neg : det2 (genVecR2 0) w < 0 := by
      rw [det2_apply, genVecR2_ofLp_zero, genVecR2_ofLp_one, partTheta_def]; norm_num; linarith
    have hlim : Tendsto (fun k : ℕ ↦ det2 (genVecR2 k) w) atTop (𝓝 (w.ofLp 1)) := by
      simpa [Function.comp_def, det2_apply] using
        ((continuous_det2_left w).tendsto _).comp tendsto_genVecR2
    have hex : ∃ k : ℕ, 0 ≤ det2 (genVecR2 k) w := by
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hw1))
      exact ⟨K, (hK K le_rfl).le⟩
    let m : ℕ := Nat.find hex
    have hm_nonneg : 0 ≤ det2 (genVecR2 m) w := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h ↦ by rw [h] at hm_nonneg; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hk_neg : det2 (genVecR2 k) w < 0 := by
      by_contra hle; exact (Nat.find_min hex (by omega : k < m)) (not_lt.mp hle)
    have hk1_nonneg : 0 ≤ det2 (genVecR2 (k + 1)) w := by simpa [hk] using hm_nonneg
    rcases eq_or_lt_of_le hk1_nonneg with heq | hpos
    · refine ⟨5 + 4 * (k + 1), ?_⟩
      rw [pieceR2_rayPos]
      refine ⟨heq.symm, ?_⟩
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      linarith [mul_pos (cos_partTheta_pos_of_pos (Nat.le_add_left 1 k)) hx0,
        mul_pos (sin_partTheta_pos (k + 1)) hw1]
    · refine ⟨5 + 4 * k + 2, ?_⟩
      rw [pieceR2_secPos]
      exact ⟨by dsimp [det2] at hk_neg ⊢; linarith, hpos⟩

/-- Exhaustiveness of the 2D partition `⋃ p, pieceR2 p = univ`. -/
theorem iUnion_pieceR2_eq_univ : (⋃ p : ℕ, pieceR2 p) = univ := by
  refine eq_univ_iff_forall.mpr fun w ↦ mem_iUnion.mpr ?_
  have hneg : w.ofLp 0 ≤ 0 → w.ofLp 1 < 0 → ∃ p : ℕ, w ∈ pieceR2 p := by
    intro hx hy
    obtain ⟨p, hp⟩ := mem_iUnion_pieceR2_pos (w := -w) (by simp [hx]) (by simp [hy])
    rcases pieceR2_mem_bounds hp with
        ⟨rfl, _, h1⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, _, h1⟩ | ⟨rfl, _, h1⟩ |
        ⟨rfl, _, h1⟩ | ⟨_, _, k, hk⟩ | ⟨_, h1, _⟩
    all_goals try (exfalso; simp at h1; linarith)
    · rcases hk with rfl | rfl
      · exact ⟨5 + 4 * k + 1, mem_pieceR2_rayNeg_iff.mpr hp⟩
      · exact ⟨5 + 4 * k + 3, mem_pieceR2_secNeg_iff.mpr hp⟩
  rcases lt_trichotomy (w.ofLp 0) 0 with hx | hx | hx <;>
    rcases lt_trichotomy (w.ofLp 1) 0 with hy | hy | hy
  · exact hneg hx.le hy
  · exact ⟨4, by simp [hx, hy]⟩
  · exact ⟨1, by simp [hx, hy]⟩
  · exact hneg hx.le hy
  · exact ⟨0, by simp only [pieceR2_zero, mem_singleton_iff]; ext i; fin_cases i <;> simp [hx, hy]⟩
  · exact mem_iUnion_pieceR2_pos hx.symm.le hy
  · exact ⟨2, by simp [hx, hy]⟩
  · exact ⟨3, by simp [hx, hy]⟩
  · exact mem_iUnion_pieceR2_pos hx.le hy

/-- Exhaustiveness of the 3D partition `⋃ n, partitionSets n = univ`. -/
theorem iUnion_partitionSets_eq_univ : (⋃ n : ℕ, partitionSets n) = univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ?_
  have huniv := iUnion_pieceR2_eq_univ ▸ mem_univ (coordProj Fin.castSuccEmb x)
  obtain ⟨p, hp⟩ := mem_iUnion.mp huniv
  have hz : ∃ s : Fin 3, x.ofLp 2 ∈ zStratum s := by
    rcases lt_trichotomy (x.ofLp 2) 0 with h | h | h
    · exact ⟨2, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  obtain ⟨s, hs⟩ := hz
  refine ⟨3 * p + s.val, ?_⟩
  have hdiv : (3 * p + s.val) / 3 = p := by omega
  have hmod : (3 * p + s.val) % 3 = s.val := by omega
  rw [mem_partitionSets_iff, hdiv]
  refine ⟨hp, ?_⟩
  convert hs using 2
  exact Fin.ext hmod

end Papers.arxiv_2410_22576
