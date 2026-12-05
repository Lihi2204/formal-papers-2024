module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Liuhong Chen, "Stochastic
   variance reduced gradient method for linear ill-posed inverse problems", arXiv:2403.12460
   (v1), https://arxiv.org/abs/2403.12460, DOI: https://doi.org/10.1088/1361-6420/add04b.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Stacked Hilbert Operators and Minimal-Norm Solutions

Operator-theoretic foundations for Qinian Jin and Liuhong Chen, *"Stochastic variance reduced
gradient method for linear ill-posed inverse problems"* (`main.tex`,
`arXiv:2403.12460v1`), formalized under standard Lean axioms on general (possibly
infinite-dimensional and non-separable) real Hilbert spaces $X$ and $Y_i$ ($i \in \mathrm{Fin}\,N$)
with product space `PiLp 2 Y`.

## Main declarations

- **Stacked Hilbert operator and component norm constants**: `piLp2`, `piLp2_def`, `piLp2_apply`,
  `norm_sq_piLp2_apply`, `norm_sq_piLp2_sub`, `piLp2_eq_zero_iff`, `mem_ker_piLp2_iff`,
  `piLp2_adjoint_apply`, `piLp2_adjoint_single`, `maxSqOpNorm`, `maxOpNorm`, `maxSqOpNorm_def`,
  `maxOpNorm_def`, `opNorm_sq_le_maxSqOpNorm`, `opNorm_le_maxOpNorm`, `maxSqOpNorm_nonneg`,
  `maxOpNorm_nonneg`, `maxSqOpNorm_eq_sq_maxOpNorm`, `maxSqOpNorm_pos_iff`,
  `maxSqOpNorm_le_opNorm_sq_piLp2`, `opNorm_sq_piLp2_le_mul_maxSqOpNorm`,
  `sum_norm_adjoint_apply_sq_le`.
- **Variational theory of $x_0$-minimal norm solutions**: `IsMinimalNormSolution`,
  `isMinimalNormSolution_def`, `isMinimalNormSolution_iff_mem_orthogonal_ker`,
  `IsMinimalNormSolution.apply_eq`, `IsMinimalNormSolution.norm_sub_le`,
  `IsMinimalNormSolution.sub_mem_orthogonal_ker`,
  `IsMinimalNormSolution.sub_mem_closure_range_adjoint`,
  `IsMinimalNormSolution.eq_of_isMinimalNormSolution`, `existsUnique_isMinimalNormSolution`,
  `isMinimalNormSolution_of_sourceCondition`.

## Source correspondence

- Section 1 (`\label{SVRG.1}`, lines 124–156, 278–280): stacked linear system
  $A_i x = y_i$, adjoint formula $A^* z = \sum_{i=1}^N A_i^* z_i$, component norm parameters, and
  $x_0$-minimal norm solutions characterized by $x^\dagger - x_0 \in \mathrm{Null}(A)^\perp$.
- Section 3 (`\label{sc}`, lines 449–451): benchmark source condition
  $x^\dagger - x_0 = A^* \lambda^\dagger$.

## Formalization Notes

- **Component norm parameter (`\label{L}`, equation `(1.6)`, line 279)**: the source text prints
  $L := \max\{\|A_i\| : i = 1, \dots, N\}$, whereas the step-size condition $1 - \gamma_1 L > 0$
  and variance bounds (lines 375–385, 494–498, 819–827) use $\|A_i\|^2 \le L$, requiring
  $L := \max\{\|A_i\|^2 : i = 1, \dots, N\}$. Both the repaired parameter `maxSqOpNorm` and the
  literal printed parameter `maxOpNorm` are defined here; see `README.md#formalization-notes` and
  `Counterexamples.lean`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_12460

section Seminormed

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- The stacked bounded linear operator $A : X \to \prod_{i=0}^{N-1} Y_i$ into `PiLp 2 Y`. -/
noncomputable def piLp2 (A : ∀ i : Fin N, X →L[ℝ] Y i) : X →L[ℝ] PiLp 2 Y :=
  (PiLp.continuousLinearEquiv 2 ℝ Y).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi A)

theorem piLp2_def (A : ∀ i : Fin N, X →L[ℝ] Y i) (x : X) :
    piLp2 A x = WithLp.toLp 2 (fun i ↦ A i x) := by rfl

@[simp, grind =]
theorem piLp2_apply (A : ∀ i : Fin N, X →L[ℝ] Y i) (x : X) (i : Fin N) :
    piLp2 A x i = A i x := by rfl

/-- Squared $\ell^2$-norm of `piLp2 A x` as the finite sum of squared component norms. -/
theorem norm_sq_piLp2_apply (A : ∀ i : Fin N, X →L[ℝ] Y i) (x : X) :
    ‖piLp2 A x‖ ^ 2 = ∑ i : Fin N, ‖A i x‖ ^ 2 := by simp [PiLp.norm_sq_eq_of_L2]

/-- Squared $\ell^2$-norm of the residual `piLp2 A x - y` across components. -/
theorem norm_sq_piLp2_sub (A : ∀ i : Fin N, X →L[ℝ] Y i) (x : X) (y : PiLp 2 Y) :
    ‖piLp2 A x - y‖ ^ 2 = ∑ i : Fin N, ‖A i x - y i‖ ^ 2 := by simp [PiLp.norm_sq_eq_of_L2]

/-- `piLp2 A` vanishes if and only if every component operator `A i` vanishes. -/
theorem piLp2_eq_zero_iff (A : ∀ i : Fin N, X →L[ℝ] Y i) : piLp2 A = 0 ↔ ∀ i, A i = 0 := by
  simp only [ContinuousLinearMap.ext_iff, PiLp.ext_iff, piLp2_apply, zero_apply]
  exact forall_comm

/-- Membership in `LinearMap.ker (piLp2 A)` is equivalent to `∀ i, A i x = 0`. -/
theorem mem_ker_piLp2_iff (A : ∀ i : Fin N, X →L[ℝ] Y i) (x : X) :
    x ∈ LinearMap.ker (piLp2 A : X →ₗ[ℝ] PiLp 2 Y) ↔ ∀ i, A i x = 0 := by
  simp [LinearMap.mem_ker, PiLp.ext_iff]

/-- Component squared operator norm parameter $L := \max_i \|A_i\|^2$. -/
noncomputable def maxSqOpNorm [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖A i‖ ^ 2)

/-- Literal printed maximum component operator norm $\max_i \|A_i\|$. -/
noncomputable def maxOpNorm [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖A i‖)

theorem maxSqOpNorm_def [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) :
    maxSqOpNorm A = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖A i‖ ^ 2) := by rfl

theorem maxOpNorm_def [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) :
    maxOpNorm A = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖A i‖) := by rfl

/-- Each squared component norm `‖A i‖ ^ 2` is bounded by `maxSqOpNorm A`. -/
theorem opNorm_sq_le_maxSqOpNorm [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (i : Fin N) :
    ‖A i‖ ^ 2 ≤ maxSqOpNorm A := by
  exact Finset.le_sup' (fun j ↦ ‖A j‖ ^ 2) (Finset.mem_univ i)

/-- Each component norm `‖A i‖` is bounded by `maxOpNorm A`. -/
theorem opNorm_le_maxOpNorm [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (i : Fin N) :
    ‖A i‖ ≤ maxOpNorm A := by
  exact Finset.le_sup' (fun j ↦ ‖A j‖) (Finset.mem_univ i)

/-- `maxSqOpNorm A` is nonnegative. -/
theorem maxSqOpNorm_nonneg [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) : 0 ≤ maxSqOpNorm A :=
  le_trans (sq_nonneg ‖A 0‖) (opNorm_sq_le_maxSqOpNorm A 0)

/-- `maxOpNorm A` is nonnegative. -/
theorem maxOpNorm_nonneg [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) : 0 ≤ maxOpNorm A :=
  le_trans (norm_nonneg (A 0)) (opNorm_le_maxOpNorm A 0)

/-- `maxSqOpNorm A` equals `maxOpNorm A ^ 2`. -/
theorem maxSqOpNorm_eq_sq_maxOpNorm [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) :
    maxSqOpNorm A = maxOpNorm A ^ 2 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg (A i)) (opNorm_le_maxOpNorm A i) 2
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ‖A j‖)
    rw [maxOpNorm_def, hi]; exact opNorm_sq_le_maxSqOpNorm A i

/-- `maxSqOpNorm A` is bounded above by `‖piLp2 A‖ ^ 2`. -/
theorem maxSqOpNorm_le_opNorm_sq_piLp2 [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) :
    maxSqOpNorm A ≤ ‖piLp2 A‖ ^ 2 := by
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hle : ‖A i‖ ≤ ‖piLp2 A‖ := by
    refine (A i).opNorm_le_bound (norm_nonneg (piLp2 A)) fun x ↦ ?_
    have hsq : ‖A i x‖ ^ 2 ≤ ‖piLp2 A x‖ ^ 2 := by
      rw [norm_sq_piLp2_apply]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖A j x‖) (Finset.mem_univ i)
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2.trans ((piLp2 A).le_opNorm x)
  exact pow_le_pow_left₀ (norm_nonneg (A i)) hle 2

/-- `‖piLp2 A‖ ^ 2` is bounded above by `N * maxSqOpNorm A`. -/
theorem opNorm_sq_piLp2_le_mul_maxSqOpNorm [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) :
    ‖piLp2 A‖ ^ 2 ≤ (N : ℝ) * maxSqOpNorm A := by
  have hC : 0 ≤ (N : ℝ) * maxSqOpNorm A := mul_nonneg (Nat.cast_nonneg N) (maxSqOpNorm_nonneg A)
  have hle : ‖piLp2 A‖ ≤ Real.sqrt ((N : ℝ) * maxSqOpNorm A) := by
    refine (piLp2 A).opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (piLp2 A x)), ← Real.sqrt_sq (norm_nonneg x),
      ← Real.sqrt_mul hC]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_sq_piLp2_apply]
    calc
      ∑ i : Fin N, ‖A i x‖ ^ 2 ≤ ∑ i : Fin N, (‖A i‖ * ‖x‖) ^ 2 := by
        gcongr with i; exact (A i).le_opNorm x
      _ ≤ ∑ _i : Fin N, maxSqOpNorm A * ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (opNorm_sq_le_maxSqOpNorm A i) (sq_nonneg _)
      _ = (N : ℝ) * maxSqOpNorm A * ‖x‖ ^ 2 := by simp [mul_assoc]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hC)

end Seminormed

section NormedTarget

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- `maxSqOpNorm A` is strictly positive if and only if `piLp2 A ≠ 0`. -/
theorem maxSqOpNorm_pos_iff [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) :
    0 < maxSqOpNorm A ↔ piLp2 A ≠ 0 := by
  rw [maxSqOpNorm_def, Finset.lt_sup'_iff, ne_eq, piLp2_eq_zero_iff, not_forall]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, fun h0 ↦ by simp [h0] at hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero fun h0 ↦ hi ?_⟩⟩
  ext x
  exact norm_le_zero_iff.mp (by simpa [h0] using (A i).le_opNorm x)

end NormedTarget

section HilbertProduct

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

/-- `(piLp2 A).adjoint` acts by summing component adjoints `∑ i, (A i).adjoint (z i)`. -/
theorem piLp2_adjoint_apply (A : ∀ i : Fin N, X →L[ℝ] Y i) (z : PiLp 2 Y) :
    (piLp2 A).adjoint z = ∑ i : Fin N, (A i).adjoint (z i) := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [piLp2_apply, ContinuousLinearMap.adjoint_inner_left]

@[simp, grind =]
theorem piLp2_adjoint_single (A : ∀ i : Fin N, X →L[ℝ] Y i) (i : Fin N) (u : Y i) :
    (piLp2 A).adjoint (PiLp.single 2 i u) = (A i).adjoint u := by
  rw [piLp2_adjoint_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Sum of squared norms of `(A i).adjoint (z i)` bounded by `maxSqOpNorm A * ‖z‖ ^ 2`. -/
theorem sum_norm_adjoint_apply_sq_le [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (z : PiLp 2 Y) :
    ∑ i : Fin N, ‖(A i).adjoint (z i)‖ ^ 2 ≤ maxSqOpNorm A * ‖z‖ ^ 2 := by
  calc
    ∑ i : Fin N, ‖(A i).adjoint (z i)‖ ^ 2 ≤ ∑ i : Fin N, (‖(A i).adjoint‖ * ‖z i‖) ^ 2 := by
      gcongr with i; exact (A i).adjoint.le_opNorm (z i)
    _ ≤ ∑ i : Fin N, maxSqOpNorm A * ‖z i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [LinearIsometryEquiv.norm_map, mul_pow]
        exact mul_le_mul_of_nonneg_right (opNorm_sq_le_maxSqOpNorm A i) (sq_nonneg _)
    _ = maxSqOpNorm A * ‖z‖ ^ 2 := by rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]

end HilbertProduct

section MinimalNormSolution

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- `xdag` is an $x_0$-minimal norm solution of $T x = y$ if $T x^\dagger = y$ and
$\|x^\dagger - x_0\| \le \|x - x_0\|$ for every solution $x$ of $T x = y$. -/
def IsMinimalNormSolution (T : X →L[ℝ] Z) (y : Z) (x₀ xdag : X) : Prop :=
  T xdag = y ∧ ∀ x : X, T x = y → ‖xdag - x₀‖ ≤ ‖x - x₀‖

theorem isMinimalNormSolution_def (T : X →L[ℝ] Z) (y : Z) (x₀ xdag : X) :
    IsMinimalNormSolution T y x₀ xdag ↔
      T xdag = y ∧ ∀ x : X, T x = y → ‖xdag - x₀‖ ≤ ‖x - x₀‖ := by rfl

/-- An $x_0$-minimal norm solution solves $T x^\dagger = y$. -/
theorem IsMinimalNormSolution.apply_eq {T : X →L[ℝ] Z} {y : Z} {x₀ xdag : X}
    (h : IsMinimalNormSolution T y x₀ xdag) : T xdag = y := by exact h.1

/-- An $x_0$-minimal norm solution minimizes $\|x - x_0\|$ over all solutions of $T x = y$. -/
theorem IsMinimalNormSolution.norm_sub_le {T : X →L[ℝ] Z} {y : Z} {x₀ xdag : X}
    (h : IsMinimalNormSolution T y x₀ xdag) {x : X} (hx : T x = y) :
    ‖xdag - x₀‖ ≤ ‖x - x₀‖ := by exact h.2 x hx

/-- Variational characterization: `xdag` is an $x_0$-minimal norm solution of $T x = y$ if and only
if $T x^\dagger = y$ and $x^\dagger - x_0 \in (\ker T)^\perp$. -/
theorem isMinimalNormSolution_iff_mem_orthogonal_ker {T : X →L[ℝ] Z} {y : Z} {x₀ xdag : X} :
    IsMinimalNormSolution T y x₀ xdag ↔
      T xdag = y ∧ xdag - x₀ ∈ (LinearMap.ker (T : X →ₗ[ℝ] Z))ᗮ := by
  rw [isMinimalNormSolution_def, Submodule.mem_orthogonal']
  refine and_congr_right fun hxdag ↦ ⟨fun hmin v hv ↦ ?_, fun horth x hx ↦ ?_⟩
  · by_cases hv0 : v = 0
    · simp [hv0]
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    have hvT : T v = 0 := LinearMap.mem_ker.mp hv
    let t : ℝ := -⟪xdag - x₀, v⟫_ℝ / ‖v‖ ^ 2
    have hsol : T (xdag + t • v) = y := by rw [map_add, map_smul, hvT, smul_zero, add_zero, hxdag]
    have hle : ‖xdag - x₀‖ ^ 2 ≤ ‖xdag + t • v - x₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin (xdag + t • v) hsol) 2
    have hexp : ‖xdag + t • v - x₀‖ ^ 2 = ‖xdag - x₀‖ ^ 2 - ⟪xdag - x₀, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 := by
      have hrew : xdag + t • v - x₀ = (xdag - x₀) + t • v := by abel
      rw [hrew, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only [t]; field_simp [hv_pos.ne']; ring
    rw [hexp] at hle
    have hnonpos : ⟪xdag - x₀, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 ≤ 0 := by linarith
    have hsq0 : ⟪xdag - x₀, v⟫_ℝ ^ 2 ≤ 0 :=
      ((div_nonpos_iff.mp hnonpos).resolve_left fun ⟨_, hneg⟩ ↦ hv_pos.not_ge hneg).1
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  · have hv : x - xdag ∈ LinearMap.ker (T : X →ₗ[ℝ] Z) := by
      rw [LinearMap.mem_ker]; simp [map_sub, hx, hxdag]
    have hsq : ‖xdag - x₀‖ ^ 2 ≤ ‖x - x₀‖ ^ 2 := by
      have hrew : x - x₀ = (xdag - x₀) + (x - xdag) := by abel
      rw [hrew, norm_add_sq_real, horth (x - xdag) hv, mul_zero, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- For an $x_0$-minimal norm solution `xdag`, `xdag - x₀` lies in `(LinearMap.ker T)ᗮ`. -/
theorem IsMinimalNormSolution.sub_mem_orthogonal_ker {T : X →L[ℝ] Z} {y : Z} {x₀ xdag : X}
    (h : IsMinimalNormSolution T y x₀ xdag) :
    xdag - x₀ ∈ (LinearMap.ker (T : X →ₗ[ℝ] Z))ᗮ :=
  (isMinimalNormSolution_iff_mem_orthogonal_ker.mp h).2

/-- On complete Hilbert spaces, `xdag - x₀` lies in the closure of the range of `T.adjoint`. -/
theorem IsMinimalNormSolution.sub_mem_closure_range_adjoint [CompleteSpace X] [CompleteSpace Z]
    {T : X →L[ℝ] Z} {y : Z} {x₀ xdag : X} (h : IsMinimalNormSolution T y x₀ xdag) :
    xdag - x₀ ∈ (LinearMap.range (T.adjoint : Z →ₗ[ℝ] X)).topologicalClosure := by
  rw [← T.orthogonal_ker]; exact h.sub_mem_orthogonal_ker

/-- Uniqueness of the $x_0$-minimal norm solution of $T x = y$. -/
theorem IsMinimalNormSolution.eq_of_isMinimalNormSolution {T : X →L[ℝ] Z} {y : Z}
    {x₀ x₁ x₂ : X} (h₁ : IsMinimalNormSolution T y x₀ x₁)
    (h₂ : IsMinimalNormSolution T y x₀ x₂) : x₁ = x₂ := by
  have hker : x₁ - x₂ ∈ LinearMap.ker (T : X →ₗ[ℝ] Z) := by
    rw [LinearMap.mem_ker]; simp [map_sub, h₁.apply_eq, h₂.apply_eq]
  have horth : x₁ - x₂ ∈ (LinearMap.ker (T : X →ₗ[ℝ] Z))ᗮ := by
    have hrew : x₁ - x₂ = (x₁ - x₀) - (x₂ - x₀) := by abel
    rw [hrew]; exact Submodule.sub_mem _ h₁.sub_mem_orthogonal_ker h₂.sub_mem_orthogonal_ker
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp horth _ hker))

/-- Existence and uniqueness of the $x_0$-minimal norm solution when $y \in \mathrm{Ran}(T)$. -/
theorem existsUnique_isMinimalNormSolution [CompleteSpace X] {T : X →L[ℝ] Z} {y : Z}
    (hy : y ∈ Set.range T) (x₀ : X) : ∃! xdag : X, IsMinimalNormSolution T y x₀ xdag := by
  obtain ⟨x_sol, hx_sol⟩ := hy
  let K : Submodule ℝ X := LinearMap.ker (T : X →ₗ[ℝ] Z)
  have hCompleteKer : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  let xdag : X := x_sol - K.starProjection (x_sol - x₀)
  have hxdag : IsMinimalNormSolution T y x₀ xdag := by
    rw [isMinimalNormSolution_iff_mem_orthogonal_ker]
    refine ⟨?_, ?_⟩
    · have hzero : T (K.starProjection (x_sol - x₀)) = 0 :=
        LinearMap.mem_ker.mp (K.starProjection_apply_mem (x_sol - x₀))
      rw [map_sub, hx_sol, hzero, sub_zero]
    · have hrew : xdag - x₀ = (x_sol - x₀) - K.starProjection (x_sol - x₀) := by
        dsimp only [xdag]; abel
      rw [hrew]; exact Submodule.sub_starProjection_mem_orthogonal (x_sol - x₀)
  exact ⟨xdag, hxdag, fun x' hx' ↦ hx'.eq_of_isMinimalNormSolution hxdag⟩

/-- Any solution of $T x^\dagger = y$ satisfying $x^\dagger - x_0 = T^* \lambda^\dagger$ is the
$x_0$-minimal norm solution. -/
theorem isMinimalNormSolution_of_sourceCondition [CompleteSpace X] [CompleteSpace Z]
    {T : X →L[ℝ] Z} {y : Z} {x₀ xdag : X} {lamdag : Z}
    (hx : T xdag = y) (hsc : xdag - x₀ = T.adjoint lamdag) :
    IsMinimalNormSolution T y x₀ xdag := by
  rw [isMinimalNormSolution_iff_mem_orthogonal_ker]
  refine ⟨hx, (Submodule.mem_orthogonal' _ _).mpr fun v hv ↦ ?_⟩
  have hzero : T v = 0 := LinearMap.mem_ker.mp hv
  rw [hsc, ContinuousLinearMap.adjoint_inner_left, hzero, inner_zero_right]

end MinimalNormSolution

end Papers.arxiv_2403_12460
