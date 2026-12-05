module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Dirk A. Lorenz, Emanuele
   Naldi, "A general framework for inexact splitting algorithms with relative errors and
   applications to Chambolle-Pock and Davis-Yin methods", arXiv:2407.05893,
   https://arxiv.org/abs/2407.05893. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Halpern
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Preliminaries for Degenerate Preconditioned HPE Splitting

Core operators, seminorm estimates, weak-topology compactness/Opial properties, and admissible
preconditioner foundations from Sections 1.3 and 2 of Alves–Lorenz–Naldi (`arXiv:2407.05893`).

## Main declarations

- `parallelComp`, `parallelComp_def`, `mem_parallelComp_iff`, `mem_parallelComp_adjoint_iff`,
  `isSetMonotone_parallelComp`: parallel composition $K \triangleright A = (K A^{-1} K^*)^{-1}$
  and its monotonicity.
- `isPositive_comp_adjoint`, `metricNorm_comp_adjoint`, `norm_apply_le_sqrt_norm_mul_metricNorm`,
  `metricNorm_sq_sub_metricNorm_sq`: PSD operator seminorm properties.
- `precondMap`, `precondResolventSet`, `IsAdmissiblePreconditioner`, `precondProxOp`,
  `IsSingleValuedInvOn`: Definition 2.1 (admissible preconditioners) and Lipschitz single-valued
  inverse `(M + A)⁻¹`.
- `isMaximalMonotone_parallelComp_adjoint`: maximal monotonicity of $\mathcal{C}^* \triangleright
  \mathcal{A}$ via Minty's theorem when $\mathcal{C}^*$ is surjective and $\mathcal{C}\mathcal{C}^*$
  is an admissible preconditioner of $\mathcal{A}$.
- `tendsto_toWeakSpace_clm`, `exists_subseq_tendsto_toWeakSpace_of_bounded`,
  `opial_seminorm_liminf_sq`, `opial_seminorm_liminf_lt`: weak compactness, CLM weak continuity,
  and Lemma 2.5 (Opial property for PSD seminorms).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2407_05893

/-! ### Parallel Composition -/

section ParallelComposition

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The parallel composition $K \triangleright A = (K A^{-1} K^*)^{-1}$ of a set-valued operator
$A : H_1 \to \mathcal{P}(H_1)$ through a bounded linear operator $K : H_1 \to_L H_2$. -/
noncomputable def parallelComp (K : H₁ →L[ℝ] H₂) (A : H₁ → Set H₁) : H₂ → Set H₂ :=
  MonotoneOperator.opInv (fun w ↦ K '' MonotoneOperator.opInv A (K.adjoint w))

/-- Definitional unfolding of `parallelComp`. -/
theorem parallelComp_def (K : H₁ →L[ℝ] H₂) (A : H₁ → Set H₁) :
    parallelComp K A =
      MonotoneOperator.opInv (fun w ↦ K '' MonotoneOperator.opInv A (K.adjoint w)) :=
  rfl

/-- Membership characterization for `parallelComp K A`:
$w \in (K \triangleright A)(y)$ iff there exists $x \in H_1$ with $K^* w \in A(x)$ and $K x = y$. -/
@[simp, grind =]
theorem mem_parallelComp_iff {K : H₁ →L[ℝ] H₂} {A : H₁ → Set H₁} {y w : H₂} :
    w ∈ parallelComp K A y ↔ ∃ x : H₁, K.adjoint w ∈ A x ∧ K x = y := by
  simp [parallelComp_def]

/-- Membership characterization for `parallelComp C.adjoint A` in terms of `C`. -/
theorem mem_parallelComp_adjoint_iff {C : H₂ →L[ℝ] H₁} {A : H₁ → Set H₁} {y w : H₂} :
    w ∈ parallelComp C.adjoint A y ↔ ∃ x : H₁, C w ∈ A x ∧ C.adjoint x = y := by
  rw [mem_parallelComp_iff, ContinuousLinearMap.adjoint_adjoint]

/-- Parallel composition preserves monotonicity (Section 1.3). -/
theorem isSetMonotone_parallelComp (K : H₁ →L[ℝ] H₂) {A : H₁ → Set H₁}
    (hA : MonotoneOperator.IsSetMonotone A) :
    MonotoneOperator.IsSetMonotone (parallelComp K A) := by
  intro y₁ y₂ w₁ w₂ hw₁ hw₂
  obtain ⟨x₁, hx₁, rfl⟩ := mem_parallelComp_iff.mp hw₁
  obtain ⟨x₂, hx₂, rfl⟩ := mem_parallelComp_iff.mp hw₂
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right, map_sub]
  exact hA hx₁ hx₂

end ParallelComposition

/-! ### PSD Operator Seminorms -/

section PSDSeminorm

variable {H D : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Polarization identity $\|a\|_M^2 - \|b\|_M^2 = \|a - b\|_M^2 + 2\langle a - b, M b \rangle$
for a positive semidefinite bounded linear operator $M$. -/
theorem metricNorm_sq_sub_metricNorm_sq {M : H →L[ℝ] H} (hM : M.IsPositive) (a b : H) :
    MonotoneOperator.metricNorm M a ^ 2 - MonotoneOperator.metricNorm M b ^ 2 =
      MonotoneOperator.metricNorm M (a - b) ^ 2 + 2 * ⟪a - b, M b⟫_ℝ := by
  rw [MonotoneOperator.metricNorm_sub_sq_of_isPositive hM a b, inner_sub_left,
    MonotoneOperator.inner_comm_of_isPositive hM b b,
    ← MonotoneOperator.metricNorm_sq_of_isPositive hM b]
  ring

/-- Operator bound in the $M$-seminorm for any PSD bounded linear operator $M$:
$\|M x\| \le \sqrt{\|M\|}\, \|x\|_M$. -/
theorem norm_apply_le_sqrt_norm_mul_metricNorm {M : H →L[ℝ] H} (hM : M.IsPositive) (x : H) :
    ‖M x‖ ≤ Real.sqrt ‖M‖ * MonotoneOperator.metricNorm M x := by
  by_cases hMx : M x = 0
  · simp [hMx, mul_nonneg (Real.sqrt_nonneg _) (MonotoneOperator.metricNorm_nonneg _ _)]
  · have hMx_pos : 0 < ‖M x‖ := norm_pos_iff.mpr hMx
    have hM_Mx : MonotoneOperator.metricNorm M (M x) ≤ Real.sqrt ‖M‖ * ‖M x‖ := by
      have hsq : MonotoneOperator.metricNorm M (M x) ^ 2 ≤ (Real.sqrt ‖M‖ * ‖M x‖) ^ 2 := by
        rw [MonotoneOperator.metricNorm_sq_of_isPositive hM, mul_pow,
          Real.sq_sqrt (norm_nonneg M)]
        calc ⟪M x, M (M x)⟫_ℝ ≤ ‖M x‖ * ‖M (M x)‖ := real_inner_le_norm _ _
          _ ≤ ‖M x‖ * (‖M‖ * ‖M x‖) :=
            mul_le_mul_of_nonneg_left (M.le_opNorm _) hMx_pos.le
          _ = ‖M‖ * ‖M x‖ ^ 2 := by ring
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hMx_pos.le)
    have hcs :
        ‖M x‖ ^ 2 ≤ MonotoneOperator.metricNorm M (M x) * MonotoneOperator.metricNorm M x := by
      rw [← real_inner_self_eq_norm_sq]
      exact (le_abs_self _).trans
        (MonotoneOperator.abs_inner_le_metricNorm_of_isPositive hM (M x) x)
    have hmul :
        ‖M x‖ ^ 2 ≤ (Real.sqrt ‖M‖ * ‖M x‖) * MonotoneOperator.metricNorm M x :=
      hcs.trans (mul_le_mul_of_nonneg_right hM_Mx (MonotoneOperator.metricNorm_nonneg _ _))
    exact le_of_mul_le_mul_left (by nlinarith) hMx_pos

section AdjointFactor

variable [CompleteSpace H] [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

/-- For any bounded linear map $C : D \to_L H$, the operator $C C^*$ is symmetric and positive
semidefinite. -/
theorem isPositive_comp_adjoint (C : D →L[ℝ] H) :
    (C.comp C.adjoint).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(C.comp C.adjoint) x, y⟫_ℝ = ⟪x, (C.comp C.adjoint) y⟫_ℝ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- For $M = C C^*$, the $M$-seminorm satisfies $\|x\|_{C C^*} = \|C^* x\|$. -/
@[simp]
theorem metricNorm_comp_adjoint (C : D →L[ℝ] H) (x : H) :
    MonotoneOperator.metricNorm (C.comp C.adjoint) x = ‖C.adjoint x‖ := by
  rw [MonotoneOperator.metricNorm_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

end AdjointFactor

end PSDSeminorm

/-! ### Admissible Preconditioners and Maximal Monotonicity of Parallel Composition -/

section AdmissiblePreconditioner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The preconditioned operator sum $(M + A)(x) = \{M x + v \mid v \in A(x)\}$. -/
def precondMap (M : H →L[ℝ] H) (A : H → Set H) : H → Set H :=
  MonotoneOperator.opAdd (MonotoneOperator.ofFun M) A

/-- Definitional unfolding of `precondMap`. -/
theorem precondMap_def (M : H →L[ℝ] H) (A : H → Set H) :
    precondMap M A = MonotoneOperator.opAdd (MonotoneOperator.ofFun M) A :=
  rfl

/-- Membership characterization for `precondMap M A`. -/
@[simp, grind =]
theorem mem_precondMap_iff {M : H →L[ℝ] H} {A : H → Set H} {u y : H} :
    y ∈ precondMap M A u ↔ y - M u ∈ A u := by
  simp only [precondMap_def, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
  constructor
  · rintro ⟨_, rfl, v, hv, rfl⟩
    simpa [add_sub_cancel_left] using hv
  · intro hy
    exact ⟨M u, rfl, y - M u, hy, add_sub_cancel (M u) y⟩

/-- The set-valued inverse $(M + A)^{-1}$. -/
def precondResolventSet (M : H →L[ℝ] H) (A : H → Set H) : H → Set H :=
  MonotoneOperator.opInv (precondMap M A)

/-- Membership characterization for `precondResolventSet M A`. -/
@[simp, grind =]
theorem mem_precondResolventSet_iff {M : H →L[ℝ] H} {A : H → Set H} {y u : H} :
    u ∈ precondResolventSet M A y ↔ y - M u ∈ A u := by
  simp [precondResolventSet]

/-- **Definition 2.1**: $M : H \to_L H$ is an *admissible preconditioner* for
$A : H \to \mathcal{P}(H)$ if $M$ is self-adjoint and positive semidefinite (`M.IsPositive`) and
$(M + A)^{-1} M$ is single-valued with full domain. -/
structure IsAdmissiblePreconditioner (M : H →L[ℝ] H) (A : H → Set H) : Prop where
  isPositive : M.IsPositive
  unique_sol : ∀ x : H, ∃! u : H, M x ∈ precondMap M A u

/-- The single-valued preconditioned proximal operator $x \mapsto (M + A)^{-1} (M x)$, returning `0`
if no unique solution exists (totalized fallback). -/
noncomputable def precondProxOp (M : H →L[ℝ] H) (A : H → Set H) (x : H) : H := by
  classical
  exact if h : ∃ u : H, M x ∈ precondMap M A u then Classical.choose h else 0

/-- Totalized-value guard for `precondProxOp`: returns `0` when no solution exists. -/
theorem precondProxOp_eq_zero_of_not_exists {M : H →L[ℝ] H} {A : H → Set H} {x : H}
    (h : ¬ ∃ u : H, M x ∈ precondMap M A u) :
    precondProxOp M A x = 0 := by
  classical
  rw [precondProxOp, dite_eq_right_of_eq_false (eq_false h)]

/-- Characterization of `precondProxOp M A x` for an admissible preconditioner `M`:
$u = (M + A)^{-1}(M x) \iff M x \in (M + A)(u)$. -/
theorem IsAdmissiblePreconditioner.eq_precondProxOp_iff {M : H →L[ℝ] H} {A : H → Set H}
    (hM : IsAdmissiblePreconditioner M A) {x u : H} :
    u = precondProxOp M A x ↔ M x ∈ precondMap M A u := by
  classical
  have hex := (hM.unique_sol x).exists
  have hspec : M x ∈ precondMap M A (precondProxOp M A x) := by
    simp only [precondProxOp, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  exact ⟨fun h ↦ h ▸ hspec, fun hu ↦ (hM.unique_sol x).unique hu hspec⟩

/-- Inclusion form of `IsAdmissiblePreconditioner.eq_precondProxOp_iff`:
$u = (M + A)^{-1}(M x) \iff M(x - u) \in A(u)$. -/
theorem IsAdmissiblePreconditioner.eq_precondProxOp_iff_mem {M : H →L[ℝ] H} {A : H → Set H}
    (hM : IsAdmissiblePreconditioner M A) {x u : H} :
    u = precondProxOp M A x ↔ M (x - u) ∈ A u := by
  rw [hM.eq_precondProxOp_iff, mem_precondMap_iff, map_sub]

/-- Every zero of $A$ is a fixed point of $(M + A)^{-1} M$ for any admissible preconditioner $M$. -/
theorem IsAdmissiblePreconditioner.precondProxOp_eq_self_of_zero_mem
    {M : H →L[ℝ] H} {A : H → Set H} (hM : IsAdmissiblePreconditioner M A)
    {u : H} (hu : (0 : H) ∈ A u) :
    precondProxOp M A u = u :=
  ((hM.eq_precondProxOp_iff_mem).mpr (by simpa using hu)).symm

/-- Fixed points of $(M + A)^{-1} M$ are zeros of $A$. -/
theorem IsAdmissiblePreconditioner.isFixedPt_precondProxOp_iff_mem_zeroSet
    {M : H →L[ℝ] H} {A : H → Set H} (hM : IsAdmissiblePreconditioner M A) (u : H) :
    precondProxOp M A u = u ↔ u ∈ MonotoneOperator.zeroSet A := by
  rw [eq_comm, hM.eq_precondProxOp_iff_mem, sub_self, map_zero, MonotoneOperator.mem_zeroSet_iff]

/-- Single-valuedness and $L$-Lipschitz continuity of $(M + A)^{-1}$ on its effective domain:
whenever $y_1 \in (M + A)(u_1)$ and $y_2 \in (M + A)(u_2)$, $\|u_1 - u_2\| \le L \|y_1 - y_2\|$. -/
def IsSingleValuedInvOn (M : H →L[ℝ] H) (A : H → Set H) (L : ℝ≥0) : Prop :=
  ∀ ⦃y₁ y₂ u₁ u₂ : H⦄, y₁ ∈ precondMap M A u₁ → y₂ ∈ precondMap M A u₂ →
    ‖u₁ - u₂‖ ≤ L * ‖y₁ - y₂‖

/-- Definitional unfolding of `IsSingleValuedInvOn`. -/
theorem isSingleValuedInvOn_def (M : H →L[ℝ] H) (A : H → Set H) (L : ℝ≥0) :
    IsSingleValuedInvOn M A L ↔
      ∀ ⦃y₁ y₂ u₁ u₂ : H⦄, y₁ ∈ precondMap M A u₁ → y₂ ∈ precondMap M A u₂ →
        ‖u₁ - u₂‖ ≤ L * ‖y₁ - y₂‖ :=
  Iff.rfl

/-- If $(M + A)^{-1}$ is single-valued and $L$-Lipschitz on its domain and $M \succeq 0$, then for
$M x_1 \in (M + A)(u_1)$ and $M x_2 \in (M + A)(u_2)$, we have
$\|u_1 - u_2\| \le L \sqrt{\|M\|}\, \|x_1 - x_2\|_M$. -/
theorem norm_sub_le_of_isSingleValuedInvOn_mem_precondMap
    {M : H →L[ℝ] H} {A : H → Set H} {L : ℝ≥0}
    (hL : IsSingleValuedInvOn M A L) (hM : M.IsPositive)
    {x₁ x₂ u₁ u₂ : H} (hu₁ : M x₁ ∈ precondMap M A u₁) (hu₂ : M x₂ ∈ precondMap M A u₂) :
    ‖u₁ - u₂‖ ≤ L * Real.sqrt ‖M‖ * MonotoneOperator.metricNorm M (x₁ - x₂) := by
  have h1 := hL hu₁ hu₂
  rw [← map_sub] at h1
  calc ‖u₁ - u₂‖ ≤ (L : ℝ) * ‖M (x₁ - x₂)‖ := h1
    _ ≤ (L : ℝ) * (Real.sqrt ‖M‖ * MonotoneOperator.metricNorm M (x₁ - x₂)) :=
      mul_le_mul_of_nonneg_left (norm_apply_le_sqrt_norm_mul_metricNorm hM (x₁ - x₂)) L.coe_nonneg
    _ = (L : ℝ) * Real.sqrt ‖M‖ * MonotoneOperator.metricNorm M (x₁ - x₂) := by ring

/-- **Minty proof of maximal monotonicity for $\mathcal{C}^* \triangleright \mathcal{A}$**:
if $\mathcal{A}$ is monotone, $\mathcal{C} : \mathcal{D} \to_L \mathcal{H}$ has surjective adjoint
$\mathcal{C}^*$, and $\mathcal{C}\mathcal{C}^*$ is an admissible preconditioner of $\mathcal{A}$,
then $\mathcal{C}^* \triangleright \mathcal{A}$ is maximally monotone on $\mathcal{D}$. -/
theorem isMaximalMonotone_parallelComp_adjoint
    [CompleteSpace H]
    {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    {C : D →L[ℝ] H} {A : H → Set H}
    (hA : MonotoneOperator.IsSetMonotone A)
    (hC_surj : Function.Surjective C.adjoint)
    (hAdm : IsAdmissiblePreconditioner (C.comp C.adjoint) A) :
    MonotoneOperator.IsMaximalMonotone (parallelComp C.adjoint A) := by
  refine (isSetMonotone_parallelComp C.adjoint hA).isMaximalMonotone_of_surjective_id_add ?_
  intro w₀
  obtain ⟨u₀, hu₀⟩ := hC_surj w₀
  let u := precondProxOp (C.comp C.adjoint) A u₀
  have hu_mem : (C.comp C.adjoint) (u₀ - u) ∈ A u :=
    (hAdm.eq_precondProxOp_iff_mem).mp rfl
  refine ⟨C.adjoint u, ?_⟩
  refine mem_parallelComp_adjoint_iff.mpr ⟨u, ?_, rfl⟩
  rwa [← hu₀, ← map_sub, ← ContinuousLinearMap.comp_apply]

end AdmissiblePreconditioner

/-! ### Weak Continuity, Weak Compactness, and Opial Property for PSD Seminorms -/

section WeakAndOpial

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Bounded linear maps preserve weak sequential convergence. -/
theorem tendsto_toWeakSpace_clm (T : H →L[ℝ] H₂) {x : ℕ → H} {x₀ : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x₀))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H₂ (T (x k))) atTop (𝓝 (toWeakSpace ℝ H₂ (T x₀))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx ⊢
  intro f
  simpa only [ContinuousLinearMap.comp_apply] using hx (f.comp T)

/-- Weakly convergent sequences in a real inner product space are norm-bounded. -/
theorem isBounded_of_tendsto_toWeakSpace {x : ℕ → H} {x₀ : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x₀))) :
    Bornology.IsBounded (Set.range x) :=
  hx.isBounded_range_of_toWeakSpace

private lemma surjective_inclusionInDoubleDual_hilbert [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  have hRHS : (Φ.comp e.toContinuousLinearMap) (e.symm f) = (e x) (e.symm f) := by
    dsimp only [x]
    rw [e.apply_symm_apply]
  change f x = Φ f
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (e (e.symm f)) x = (Φ.comp e.toContinuousLinearMap) (e.symm f)
  rw [hRHS]
  change ⟪e.symm f, x⟫_ℝ = ⟪x, e.symm f⟫_ℝ
  exact real_inner_comm _ _

/-- Weak sequential compactness (Eberlein–Šmulian / Banach–Alaoglu) in a real Hilbert space: every
norm-bounded sequence has a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_toWeakSpace_of_bounded [CompleteSpace H] {x : ℕ → H}
    (hbd : Bornology.IsBounded (Set.range x)) :
    ∃ xStar : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded surjective_inclusionInDoubleDual_hilbert hbd
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun k ↦ mem_range_self k

private lemma liminf_add_tendsto_nhds {u v : ℕ → ℝ} {c : ℝ}
    (hu_ge : IsBoundedUnder (· ≥ ·) atTop u) (hu_le : IsBoundedUnder (· ≤ ·) atTop u)
    (hv : Tendsto v atTop (𝓝 c)) :
    Filter.liminf (fun k ↦ u k + v k) atTop = Filter.liminf u atTop + c := by
  have hv_ge : IsBoundedUnder (· ≥ ·) atTop v := hv.isBoundedUnder_ge
  have hv_le : IsBoundedUnder (· ≤ ·) atTop v := hv.isBoundedUnder_le
  have hcobd_u : IsCoboundedUnder (· ≥ ·) atTop u := hu_le.isCoboundedUnder_ge
  have hcobd_v : IsCoboundedUnder (· ≥ ·) atTop v := hv_le.isCoboundedUnder_ge
  refine le_antisymm ?_ ?_
  · have hsum : Filter.liminf (fun k ↦ u k + v k) atTop =
        Filter.liminf (fun k ↦ v k + u k) atTop := by
      simp only [add_comm]
    rw [hsum, add_comm]
    calc Filter.liminf (fun k ↦ v k + u k) atTop
        ≤ Filter.limsup v atTop + Filter.liminf u atTop :=
          liminf_add_le hv_ge hv_le hu_ge hcobd_u
      _ = c + Filter.liminf u atTop := by rw [hv.limsup_eq]
  · calc Filter.liminf u atTop + c
        = Filter.liminf u atTop + Filter.liminf v atTop := by rw [hv.liminf_eq]
      _ ≤ Filter.liminf (fun k ↦ u k + v k) atTop :=
          le_liminf_add hu_ge hu_le hv_ge hcobd_v

/-- **Lemma 2.5 (Opial property for seminorms)**: let $M : H \to_L H$ be linear, bounded,
self-adjoint and positive semidefinite, and $v^k \rightharpoonup v^*$ weakly. Then for all
$v \in H$, $\liminf_{k \to \infty} \|v^k - v^*\|_M^2 = \liminf_{k \to \infty} \|v^k - v\|_M^2 -
\|v^* - v\|_M^2$. -/
theorem opial_seminorm_liminf_sq {M : H →L[ℝ] H} (hM : M.IsPositive)
    {vSeq : ℕ → H} {vStar : H}
    (hv : Tendsto (fun k ↦ toWeakSpace ℝ H (vSeq k)) atTop (𝓝 (toWeakSpace ℝ H vStar)))
    (v : H) :
    Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - vStar) ^ 2) atTop =
      Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - v) ^ 2) atTop -
        MonotoneOperator.metricNorm M (vStar - v) ^ 2 := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hv.isBounded_range_of_toWeakSpace
  have hbd_seq : ∀ z : H, ∃ B : ℝ, ∀ k : ℕ,
      MonotoneOperator.metricNorm M (vSeq k - z) ^ 2 ≤ B := fun z ↦ by
    refine ⟨‖M‖ * (max 0 R + ‖z‖) ^ 2, fun k ↦ ?_⟩
    rw [MonotoneOperator.metricNorm_sq_of_isPositive hM]
    have hnk : ‖vSeq k - z‖ ≤ max 0 R + ‖z‖ :=
      (norm_sub_le (vSeq k) z).trans
        (add_le_add ((hR (vSeq k) (mem_range_self k)).trans (le_max_right 0 R)) le_rfl)
    calc ⟪vSeq k - z, M (vSeq k - z)⟫_ℝ ≤ ‖vSeq k - z‖ * ‖M (vSeq k - z)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖vSeq k - z‖ * (‖M‖ * ‖vSeq k - z‖) :=
          mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
      _ = ‖M‖ * ‖vSeq k - z‖ ^ 2 := by ring
      _ ≤ ‖M‖ * (max 0 R + ‖z‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnk 2) (norm_nonneg M)
  obtain ⟨B₁, hB₁⟩ := hbd_seq vStar
  have hge₁ : IsBoundedUnder (· ≥ ·) atTop
      (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - vStar) ^ 2) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ sq_nonneg _)⟩
  have hle₁ : IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - vStar) ^ 2) :=
    ⟨B₁, eventually_map.mpr (Eventually.of_forall hB₁)⟩
  let g : ℕ → ℝ := fun k ↦
    MonotoneOperator.metricNorm M (vStar - v) ^ 2 + 2 * ⟪M (vStar - v), vSeq k - vStar⟫_ℝ
  have hg_lim : Tendsto g atTop (𝓝 (MonotoneOperator.metricNorm M (vStar - v) ^ 2)) := by
    let f : StrongDual ℝ H := innerSL ℝ (M (vStar - v))
    have hinner : Tendsto (fun k ↦ ⟪M (vStar - v), vSeq k - vStar⟫_ℝ) atTop (𝓝 0) := by
      have hsub := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv) f).sub_const
        (f vStar)
      rw [sub_self] at hsub
      exact hsub.congr fun k ↦ by
        change f (vSeq k) - f vStar = ⟪M (vStar - v), vSeq k - vStar⟫_ℝ
        rw [← map_sub]; rfl
    simpa [g] using tendsto_const_nhds.add (hinner.const_mul 2)
  have hdecomp : (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - v) ^ 2) =
      fun k ↦ MonotoneOperator.metricNorm M (vSeq k - vStar) ^ 2 + g k := by
    funext k
    have hsplit : vSeq k - v = (vSeq k - vStar) + (vStar - v) := by abel
    rw [hsplit, MonotoneOperator.metricNorm_add_sq_of_isPositive hM]
    have hcomm : ⟪vSeq k - vStar, M (vStar - v)⟫_ℝ = ⟪M (vStar - v), vSeq k - vStar⟫_ℝ :=
      real_inner_comm _ _
    rw [hcomm]
    dsimp only [g]
    ring
  rw [hdecomp, liminf_add_tendsto_nhds hge₁ hle₁ hg_lim, add_sub_cancel_right]

/-- Strict Opial inequality for PSD seminorms (**Lemma 2.5**, second part):
if $v^k \rightharpoonup v^*$ weakly and $\|v^* - v\|_M > 0$, then
$\liminf_{k \to \infty} \|v^k - v^*\|_M < \liminf_{k \to \infty} \|v^k - v\|_M$. -/
theorem opial_seminorm_liminf_lt {M : H →L[ℝ] H} (hM : M.IsPositive)
    {vSeq : ℕ → H} {vStar : H}
    (hv : Tendsto (fun k ↦ toWeakSpace ℝ H (vSeq k)) atTop (𝓝 (toWeakSpace ℝ H vStar)))
    {v : H} (hpos : 0 < MonotoneOperator.metricNorm M (vStar - v)) :
    Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - vStar)) atTop <
      Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - v)) atTop := by
  have hsq_lt :
      Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - vStar) ^ 2) atTop <
        Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - v) ^ 2) atTop := by
    rw [opial_seminorm_liminf_sq hM hv v]
    exact sub_lt_self _ (sq_pos_of_pos hpos)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hv.isBounded_range_of_toWeakSpace
  have hbd_le : ∀ z : H, IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z)) := fun z ↦ by
    refine ⟨Real.sqrt ‖M‖ * (max 0 R + ‖z‖), eventually_map.mpr (Eventually.of_forall fun k ↦ ?_)⟩
    have hnk : ‖vSeq k - z‖ ≤ max 0 R + ‖z‖ :=
      (norm_sub_le (vSeq k) z).trans
        (add_le_add ((hR (vSeq k) (mem_range_self k)).trans (le_max_right 0 R)) le_rfl)
    rw [MonotoneOperator.metricNorm_def]
    have hle : ⟪vSeq k - z, M (vSeq k - z)⟫_ℝ ≤ (Real.sqrt ‖M‖ * (max 0 R + ‖z‖)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg M)]
      calc ⟪vSeq k - z, M (vSeq k - z)⟫_ℝ ≤ ‖vSeq k - z‖ * ‖M (vSeq k - z)‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖vSeq k - z‖ * (‖M‖ * ‖vSeq k - z‖) :=
            mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
        _ = ‖M‖ * ‖vSeq k - z‖ ^ 2 := by ring
        _ ≤ ‖M‖ * (max 0 R + ‖z‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnk 2) (norm_nonneg M)
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (by positivity), hle⟩
  have hbd_ge : ∀ z : H, IsBoundedUnder (· ≥ ·) atTop
      (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z)) := fun z ↦
    ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ MonotoneOperator.metricNorm_nonneg M _)⟩
  let sqPos : ℝ → ℝ := fun t ↦ (max 0 t) ^ 2
  have hsq_mono : Monotone sqPos := fun a b hab ↦
    pow_le_pow_left₀ (le_max_left 0 a) (max_le_max le_rfl hab) 2
  have hsq_cont : Continuous sqPos := (continuous_const.max continuous_id).pow 2
  have hsq_liminf : ∀ z : H,
      Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z) ^ 2) atTop =
        (Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z)) atTop) ^ 2 := fun z ↦ by
    have h_eq : (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z) ^ 2) =
        fun k ↦ sqPos (MonotoneOperator.metricNorm M (vSeq k - z)) := by
      funext k
      simp [sqPos, max_eq_right (MonotoneOperator.metricNorm_nonneg M _)]
    have hmap := (hsq_mono.map_limsInf_of_continuousAt
      (F := Filter.map (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z)) atTop)
      (f := sqPos) hsq_cont.continuousAt
      (hbd_le z).isCoboundedUnder_ge (hbd_ge z)).symm
    have hnonneg : 0 ≤ Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z)) atTop :=
      le_liminf_of_le (hbd_le z).isCoboundedUnder_ge
        (Eventually.of_forall fun _ ↦ MonotoneOperator.metricNorm_nonneg M _)
    change Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z) ^ 2) atTop =
      (Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z)) atTop) ^ 2
    rw [h_eq]
    change (Filter.map (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z)) atTop).liminf sqPos = _
    rw [hmap]
    change sqPos (Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - z)) atTop) = _
    dsimp only [sqPos]
    rw [max_eq_right hnonneg]
  rw [hsq_liminf vStar, hsq_liminf v] at hsq_lt
  have hnonneg : 0 ≤ Filter.liminf (fun k ↦ MonotoneOperator.metricNorm M (vSeq k - v)) atTop :=
    le_liminf_of_le (hbd_le v).isCoboundedUnder_ge
      (Eventually.of_forall fun _ ↦ MonotoneOperator.metricNorm_nonneg M _)
  nlinarith

end WeakAndOpial

end Papers.arxiv_2407_05893

end
