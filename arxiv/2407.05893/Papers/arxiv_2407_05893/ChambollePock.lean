module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Dirk A. Lorenz, Emanuele
   Naldi, "A general framework for inexact splitting algorithms with relative errors and
   applications to Chambolle-Pock and Davis-Yin methods", arXiv:2407.05893v2,
   https://arxiv.org/abs/2407.05893v2. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Papers.arxiv_2407_05893.DegenerateHPE
public import Papers.arxiv_2407_05893.DouglasRachfordEY

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Inexact Chambolle–Pock / PDHG Method via Degenerate Preconditioned HPE

Formalization of Section 3.2 of Alves–Lorenz–Naldi (`arXiv:2407.05893v2`), deriving and analyzing
the inexact Chambolle–Pock / primal–dual hybrid gradient (PDHG) method with relative error
criterion via the degenerate preconditioned HPE framework.

## Main declarations

- `cpPrimalOp`, `cpSkewCLM`, `cpKKTOp`, `isMaximalMonotone_cpKKTOp`,
  `mem_zeroSet_cpPrimalOp_iff_exists_mem_zeroSet_cpKKTOp`: primal inclusion operator
  $A_1 + K^* A_2 K$ and maximally monotone primal–dual KKT operator $\mathcal{A}$ on
  `WithLp 2 (H₁ × H₂)`.
- `cpPrecond`, `isPositive_cpPrecond`, `mem_precondMap_cpPrecond_iff`,
  `isAdmissiblePreconditioner_cpPrecond`, `isSingleValuedInvOn_cpPrecond`: the primal–dual
  preconditioner $\mathcal{M}$ for stepsizes $\tau, \theta > 0$ satisfying
  $\tau \theta \|K\|^2 \le 1$ (including the critical boundary $\tau \theta \|K\|^2 = 1$),
  with unconditional Lean proofs of admissibility and Lipschitz continuity of
  $(\mathcal{M} + \mathcal{A})^{-1}$.
- `ChambollePockIter`, `ChambollePockIter.toDegenerateHPEIter`, `thm_chambolle_pock_weak_conv`:
  Algorithm 3, its exact reduction to `DegenerateHPEIter`, and weak
  convergence of $(\tilde{x}^k, \tilde{y}^k)$ to a zero of $\mathcal{A}$ and of $\tilde{x}^k$
  to a zero of $A_1 + K^* A_2 K$.
- `ChambollePockIter.toEcksteinYaoIter`, `eckstein_yao_plus_substitution_counterexample`: Remark 3.3
  reduction to the Eckstein–Yao inexact Douglas–Rachford method (`EcksteinYaoIter`) at
  $K = \mathrm{Id}$, $\tau = \theta = 1$, using the repaired substitution $w^k = x^k - y^k$,
  together with a counterexample showing the source paper's $w^k = x^k + y^k$ fails.
- `cpSubdifferentialKKT_opInv_eq`, `cpLagrangian`,
  `isMinOn_and_isSaddlePoint_of_mem_zeroSet_cpKKTOp`, `thm_chambolle_pock_convex_weak_conv`:
  Remark 3.4 Fenchel–Rockafellar convex composite and saddle-point optimality specialization.

## Formalization notes

- In Section 3.2, Remark 3.3 (line 927 of `main.tex`, `arXiv:2407.05893v2`), the reduction to the
  Eckstein–Yao method for $K = \mathrm{Id}$ and $\theta = \tau = 1$ writes the variable
  substitution as $w^k = x^k + y^k$, whereas Algorithm 3 uses $x^k - \tau K^* y^k$ (so
  $\mathcal{C}^*(x^k, y^k) = x^k - y^k$ as in Section 1). The exact reduction holds under
  $w^k = x^k - y^k$ (`ChambollePockIter.toEcksteinYaoIter`), while $w^k = x^k + y^k$ fails on
  any nontrivial Hilbert space (`eckstein_yao_plus_substitution_counterexample`).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2407_05893

/-! ### Primal Inclusion, Skew Coupling, and KKT Operator -/

section ProdPair

variable {H₁ H₂ : Type*}

/-- Coordinatewise $L^2$-product operator $(x, y) \mapsto A(x) \times B(y)$ on
`WithLp 2 (H₁ × H₂)`. -/
def cpProdPairOp (A : H₁ → Set H₁) (B : H₂ → Set H₂) (z : WithLp 2 (H₁ × H₂)) :
    Set (WithLp 2 (H₁ × H₂)) :=
  {w | w.ofLp.1 ∈ A z.ofLp.1 ∧ w.ofLp.2 ∈ B z.ofLp.2}

/-- Definitional unfolding of `cpProdPairOp`. -/
theorem cpProdPairOp_def (A : H₁ → Set H₁) (B : H₂ → Set H₂) (z : WithLp 2 (H₁ × H₂)) :
    cpProdPairOp A B z = {w | w.ofLp.1 ∈ A z.ofLp.1 ∧ w.ofLp.2 ∈ B z.ofLp.2} :=
  rfl

/-- Membership characterization for `cpProdPairOp`. -/
@[simp, grind =]
theorem mem_cpProdPairOp_iff {A : H₁ → Set H₁} {B : H₂ → Set H₂} {z w : WithLp 2 (H₁ × H₂)} :
    w ∈ cpProdPairOp A B z ↔ w.ofLp.1 ∈ A z.ofLp.1 ∧ w.ofLp.2 ∈ B z.ofLp.2 :=
  Iff.rfl

end ProdPair

section KKTAndPreconditioner

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Primal composite inclusion operator $x \mapsto A_1(x) + K^* A_2(K x)$ on $H_1$. -/
noncomputable def cpPrimalOp (K : H₁ →L[ℝ] H₂) (A₁ : H₁ → Set H₁) (A₂ : H₂ → Set H₂) :
    H₁ → Set H₁ :=
  MonotoneOperator.opAdd A₁ (fun x ↦ K.adjoint '' A₂ (K x))

/-- Definitional unfolding of `cpPrimalOp`. -/
theorem cpPrimalOp_def (K : H₁ →L[ℝ] H₂) (A₁ : H₁ → Set H₁) (A₂ : H₂ → Set H₂) :
    cpPrimalOp K A₁ A₂ = MonotoneOperator.opAdd A₁ (fun x ↦ K.adjoint '' A₂ (K x)) :=
  rfl

/-- Membership characterization for `cpPrimalOp`. -/
@[simp, grind =]
theorem mem_cpPrimalOp_iff {K : H₁ →L[ℝ] H₂} {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    {x u : H₁} :
    u ∈ cpPrimalOp K A₁ A₂ x ↔ ∃ u₁ ∈ A₁ x, ∃ u₂ ∈ A₂ (K x), u₁ + K.adjoint u₂ = u := by
  simp only [cpPrimalOp_def, MonotoneOperator.mem_opAdd_iff, Set.mem_image]
  constructor
  · rintro ⟨u₁, hu₁, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
    exact ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact ⟨u₁, hu₁, K.adjoint u₂, ⟨u₂, hu₂, rfl⟩, rfl⟩

/-- Zero-set characterization for `cpPrimalOp`. -/
theorem mem_zeroSet_cpPrimalOp_iff {K : H₁ →L[ℝ] H₂} {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    {x : H₁} :
    x ∈ MonotoneOperator.zeroSet (cpPrimalOp K A₁ A₂) ↔
      ∃ u₁ ∈ A₁ x, ∃ u₂ ∈ A₂ (K x), u₁ + K.adjoint u₂ = 0 := by
  rw [MonotoneOperator.mem_zeroSet_iff, mem_cpPrimalOp_iff]

/-- The skew-symmetric continuous linear coupling operator $(x, y) \mapsto (K^* y, -K x)$ on
`WithLp 2 (H₁ × H₂)`. -/
noncomputable def cpSkewCLM (K : H₁ →L[ℝ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
      H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp
    ((K.adjoint.comp (WithLp.sndL 2 ℝ H₁ H₂)).prod (-(K.comp (WithLp.fstL 2 ℝ H₁ H₂))))

/-- Definitional unfolding of `cpSkewCLM`. -/
theorem cpSkewCLM_def (K : H₁ →L[ℝ] H₂) :
    cpSkewCLM K =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
          H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp
        ((K.adjoint.comp (WithLp.sndL 2 ℝ H₁ H₂)).prod (-(K.comp (WithLp.fstL 2 ℝ H₁ H₂)))) :=
  rfl

/-- Evaluation formula for `cpSkewCLM`. -/
@[simp, grind =]
theorem cpSkewCLM_apply (K : H₁ →L[ℝ] H₂) (u : WithLp 2 (H₁ × H₂)) :
    cpSkewCLM K u = WithLp.toLp 2 (K.adjoint u.ofLp.2, -K u.ofLp.1) :=
  rfl

/-- Orthogonality of the skew coupling: $\langle u, S u \rangle = 0$ for all $u$. -/
theorem inner_cpSkewCLM_self (K : H₁ →L[ℝ] H₂) (u : WithLp 2 (H₁ × H₂)) :
    ⟪u, cpSkewCLM K u⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply, cpSkewCLM_apply, WithLp.ofLp_toLp, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm (K u.ofLp.1) u.ofLp.2,
    add_neg_cancel]

/-- Maximal monotonicity of the coordinatewise $L^2$-product operator `cpProdPairOp`. -/
theorem isMaximalMonotone_cpProdPairOp {A : H₁ → Set H₁} {B : H₂ → Set H₂}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B) :
    MonotoneOperator.IsMaximalMonotone (cpProdPairOp A B) := by
  rw [MonotoneOperator.isMaximalMonotone_iff_surjective_id_add]
  refine ⟨fun x y u v hu hv ↦ ?_, fun z ↦ ?_⟩
  · rw [WithLp.prod_inner_apply]
    exact add_nonneg (hA.isSetMonotone hu.1 hv.1) (hB.isSetMonotone hu.2 hv.2)
  · obtain ⟨x₁, hx₁⟩ := hA.surjective_id_add z.ofLp.1
    obtain ⟨x₂, hx₂⟩ := hB.surjective_id_add z.ofLp.2
    exact ⟨WithLp.toLp 2 (x₁, x₂), hx₁, hx₂⟩

/-- The primal–dual KKT operator $\mathcal{A}(x, y) = (A_1 x + K^* y, -K x + A_2^{-1} y)$ on
`WithLp 2 (H₁ × H₂)`. -/
noncomputable def cpKKTOp (K : H₁ →L[ℝ] H₂) (A₁ : H₁ → Set H₁) (A₂ : H₂ → Set H₂) :
    WithLp 2 (H₁ × H₂) → Set (WithLp 2 (H₁ × H₂)) :=
  MonotoneOperator.opAdd
    (cpProdPairOp A₁ (MonotoneOperator.opInv A₂))
    (MonotoneOperator.ofFun (cpSkewCLM K))

/-- Definitional unfolding of `cpKKTOp`. -/
theorem cpKKTOp_def (K : H₁ →L[ℝ] H₂) (A₁ : H₁ → Set H₁) (A₂ : H₂ → Set H₂) :
    cpKKTOp K A₁ A₂ =
      MonotoneOperator.opAdd
        (cpProdPairOp A₁ (MonotoneOperator.opInv A₂))
        (MonotoneOperator.ofFun (cpSkewCLM K)) :=
  rfl

/-- Membership characterization for `cpKKTOp`. -/
@[simp, grind =]
theorem mem_cpKKTOp_iff {K : H₁ →L[ℝ] H₂} {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    {u w : WithLp 2 (H₁ × H₂)} :
    w ∈ cpKKTOp K A₁ A₂ u ↔
      w.ofLp.1 - K.adjoint u.ofLp.2 ∈ A₁ u.ofLp.1 ∧
        u.ofLp.2 ∈ A₂ (w.ofLp.2 + K u.ofLp.1) := by
  simp only [cpKKTOp_def, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff,
    mem_cpProdPairOp_iff, MonotoneOperator.mem_opInv_iff]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, _, rfl, rfl⟩
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, cpSkewCLM_apply, add_sub_cancel_right]
    refine ⟨ha1, ?_⟩
    simpa [add_assoc] using ha2
  · rintro ⟨h1, h2⟩
    refine ⟨w - cpSkewCLM K u, ⟨?_, ?_⟩, cpSkewCLM K u, rfl, sub_add_cancel w (cpSkewCLM K u)⟩
    · simpa using h1
    · simpa [sub_eq_add_neg] using h2

/-- Zero-set characterization for `cpKKTOp`:
$(x, y) \in \mathrm{zer}(\mathcal{A}) \iff -K^* y \in A_1(x) \land y \in A_2(K x)$. -/
theorem mem_zeroSet_cpKKTOp_iff {K : H₁ →L[ℝ] H₂} {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    {u : WithLp 2 (H₁ × H₂)} :
    u ∈ MonotoneOperator.zeroSet (cpKKTOp K A₁ A₂) ↔
      -(K.adjoint u.ofLp.2) ∈ A₁ u.ofLp.1 ∧ u.ofLp.2 ∈ A₂ (K u.ofLp.1) := by
  rw [MonotoneOperator.mem_zeroSet_iff, mem_cpKKTOp_iff]
  simp [sub_eq_add_neg]

/-- Maximal monotonicity of the primal–dual KKT operator `cpKKTOp`. -/
theorem isMaximalMonotone_cpKKTOp (K : H₁ →L[ℝ] H₂) {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂) :
    MonotoneOperator.IsMaximalMonotone (cpKKTOp K A₁ A₂) :=
  (isMaximalMonotone_cpProdPairOp hA₁ hA₂.opInv).add_continuousLinearMap
    fun u ↦ (inner_cpSkewCLM_self K u).ge

/-- Primal zeros lift to primal–dual KKT zeros and KKT zeros project to primal zeros. -/
theorem mem_zeroSet_cpPrimalOp_iff_exists_mem_zeroSet_cpKKTOp {K : H₁ →L[ℝ] H₂}
    {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂} {x : H₁} :
    x ∈ MonotoneOperator.zeroSet (cpPrimalOp K A₁ A₂) ↔
      ∃ y : H₂, WithLp.toLp 2 (x, y) ∈ MonotoneOperator.zeroSet (cpKKTOp K A₁ A₂) := by
  simp only [mem_zeroSet_cpPrimalOp_iff, mem_zeroSet_cpKKTOp_iff]
  constructor
  · rintro ⟨u₁, hu₁, y, hy, hsum⟩
    have hu₁' : u₁ = -(K.adjoint y) := eq_neg_of_add_eq_zero_left hsum
    exact ⟨y, hu₁' ▸ hu₁, hy⟩
  · rintro ⟨y, h1, h2⟩
    exact ⟨-(K.adjoint y), h1, y, h2, neg_add_cancel _⟩

/-- Nonemptiness of the primal–dual KKT zero set is equivalent to nonemptiness of the primal zero
set. -/
theorem nonempty_zeroSet_cpKKTOp_iff
    (K : H₁ →L[ℝ] H₂) (A₁ : H₁ → Set H₁) (A₂ : H₂ → Set H₂) :
    (MonotoneOperator.zeroSet (cpKKTOp K A₁ A₂)).Nonempty ↔
      (MonotoneOperator.zeroSet (cpPrimalOp K A₁ A₂)).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u.ofLp.1, mem_zeroSet_cpPrimalOp_iff_exists_mem_zeroSet_cpKKTOp.mpr ⟨u.ofLp.2, ?_⟩⟩
    simpa using hu
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := mem_zeroSet_cpPrimalOp_iff_exists_mem_zeroSet_cpKKTOp.mp hx
    exact ⟨WithLp.toLp 2 (x, y), hy⟩

/-- The Chambolle–Pock preconditioner
$\mathcal{M}(x, y) = (\tau^{-1} x - K^* y, -K x + \theta^{-1} y)$ on `WithLp 2 (H₁ × H₂)`. -/
noncomputable def cpPrecond (K : H₁ →L[ℝ] H₂) (τ θ : ℝ) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
      H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp
    ((τ⁻¹ • WithLp.fstL 2 ℝ H₁ H₂ - K.adjoint.comp (WithLp.sndL 2 ℝ H₁ H₂)).prod
      (-(K.comp (WithLp.fstL 2 ℝ H₁ H₂)) + θ⁻¹ • WithLp.sndL 2 ℝ H₁ H₂))

/-- Definitional unfolding of `cpPrecond`. -/
theorem cpPrecond_def (K : H₁ →L[ℝ] H₂) (τ θ : ℝ) :
    cpPrecond K τ θ =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
          H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp
        ((τ⁻¹ • WithLp.fstL 2 ℝ H₁ H₂ - K.adjoint.comp (WithLp.sndL 2 ℝ H₁ H₂)).prod
          (-(K.comp (WithLp.fstL 2 ℝ H₁ H₂)) + θ⁻¹ • WithLp.sndL 2 ℝ H₁ H₂)) :=
  rfl

/-- Evaluation formula for `cpPrecond`. -/
@[simp, grind =]
theorem cpPrecond_apply (K : H₁ →L[ℝ] H₂) (τ θ : ℝ) (u : WithLp 2 (H₁ × H₂)) :
    cpPrecond K τ θ u =
      WithLp.toLp 2 (τ⁻¹ • u.ofLp.1 - K.adjoint u.ofLp.2, -K u.ofLp.1 + θ⁻¹ • u.ofLp.2) :=
  rfl

/-- Quadratic form identity for `cpPrecond`:
$\langle u, \mathcal{M} u \rangle = \tau^{-1} \|u_1\|^2 - 2\langle K u_1, u_2\rangle +
\theta^{-1} \|u_2\|^2$. -/
theorem inner_cpPrecond_self (K : H₁ →L[ℝ] H₂) (τ θ : ℝ) (u : WithLp 2 (H₁ × H₂)) :
    ⟪u, cpPrecond K τ θ u⟫_ℝ =
      τ⁻¹ * ‖u.ofLp.1‖ ^ 2 - 2 * ⟪K u.ofLp.1, u.ofLp.2⟫_ℝ + θ⁻¹ * ‖u.ofLp.2‖ ^ 2 := by
  rw [WithLp.prod_inner_apply, cpPrecond_apply, WithLp.ofLp_toLp, inner_sub_right,
    inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm u.ofLp.2 (K u.ofLp.1)]
  ring

/-- Seminorm square of a first-coordinate vector $(r, 0)$ under `cpPrecond`:
$\|(r, 0)\|_{\mathcal{M}}^2 = \tau^{-1} \|r\|^2$. -/
theorem metricNorm_cpPrecond_fst_sq
    (K : H₁ →L[ℝ] H₂) {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) (r : H₁) :
    MonotoneOperator.metricNorm (cpPrecond K τ θ) (WithLp.toLp 2 (r, (0 : H₂))) ^ 2 =
      τ⁻¹ * ‖r‖ ^ 2 := by
  rw [MonotoneOperator.metricNorm_def, inner_cpPrecond_self]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, inner_zero_right, sub_zero, add_zero]
  exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _))

/-- Positive semidefiniteness and symmetry of `cpPrecond` for all $\tau, \theta > 0$ satisfying
$\tau \theta \|K\|^2 \le 1$, including the critical boundary $\tau \theta \|K\|^2 = 1$. -/
theorem isPositive_cpPrecond (K : H₁ →L[ℝ] H₂)
    {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) (hstep : τ * θ * ‖K‖ ^ 2 ≤ 1) :
    (cpPrecond K τ θ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · change ⟪cpPrecond K τ θ u, v⟫_ℝ = ⟪u, cpPrecond K τ θ v⟫_ℝ
    simp only [WithLp.prod_inner_apply, cpPrecond_apply, inner_sub_left,
      inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  · rw [real_inner_comm, inner_cpPrecond_self]
    have hcs : ⟪K u.ofLp.1, u.ofLp.2⟫_ℝ ≤ ‖K‖ * ‖u.ofLp.1‖ * ‖u.ofLp.2‖ :=
      (real_inner_le_norm (K u.ofLp.1) u.ofLp.2).trans
        (mul_le_mul_of_nonneg_right (K.le_opNorm u.ofLp.1) (norm_nonneg _))
    have hrem : 0 ≤ θ⁻¹ - τ * ‖K‖ ^ 2 := by
      have h1 : τ * ‖K‖ ^ 2 ≤ θ⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hθ]
        linarith
      linarith
    have hsos : 0 ≤ τ⁻¹ * (‖u.ofLp.1‖ - τ * ‖K‖ * ‖u.ofLp.2‖) ^ 2 +
        (θ⁻¹ - τ * ‖K‖ ^ 2) * ‖u.ofLp.2‖ ^ 2 :=
      add_nonneg (mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _))
        (mul_nonneg hrem (sq_nonneg _))
    have hid : τ⁻¹ * ‖u.ofLp.1‖ ^ 2 - 2 * (‖K‖ * ‖u.ofLp.1‖ * ‖u.ofLp.2‖) +
        θ⁻¹ * ‖u.ofLp.2‖ ^ 2 =
        τ⁻¹ * (‖u.ofLp.1‖ - τ * ‖K‖ * ‖u.ofLp.2‖) ^ 2 +
          (θ⁻¹ - τ * ‖K‖ ^ 2) * ‖u.ofLp.2‖ ^ 2 := by
      field_simp [hτ.ne']
      ring
    linarith

/-- Triangular resolvent characterization of $(\mathcal{M} + \mathcal{A})^{-1}$:
$p \in (\mathcal{M} + \mathcal{A})(u)$ iff $u_1 = J_{\tau A_1}(\tau p_1)$ and
$u_2 = J_{\theta A_2^{-1}}(\theta (p_2 + 2 K u_1))$. -/
theorem mem_precondMap_cpPrecond_iff
    (K : H₁ →L[ℝ] H₂) {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) (p u : WithLp 2 (H₁ × H₂)) :
    p ∈ precondMap (cpPrecond K τ θ) (cpKKTOp K A₁ A₂) u ↔
      u.ofLp.1 = MonotoneOperator.resolvent A₁ τ (τ • p.ofLp.1) ∧
        u.ofLp.2 = MonotoneOperator.resolvent (MonotoneOperator.opInv A₂) θ
          (θ • (p.ofLp.2 + (2 : ℝ) • K u.ofLp.1)) := by
  rw [mem_precondMap_iff, mem_cpKKTOp_iff]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, cpPrecond_apply]
  have h1 : p.ofLp.1 - (τ⁻¹ • u.ofLp.1 - K.adjoint u.ofLp.2) - K.adjoint u.ofLp.2 =
      τ⁻¹ • (τ • p.ofLp.1 - u.ofLp.1) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
    abel
  have h2 : p.ofLp.2 - (-K u.ofLp.1 + θ⁻¹ • u.ofLp.2) + K u.ofLp.1 =
      θ⁻¹ • (θ • (p.ofLp.2 + (2 : ℝ) • K u.ofLp.1) - u.ofLp.2) := by
    simp only [two_smul, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
    abel
  rw [h1, h2, ← MonotoneOperator.mem_opInv_iff (A := A₂)]
  rw [← hA₁.eq_resolvent_iff_mem hτ, ← hA₂.opInv.eq_resolvent_iff_mem hθ]

/-- Unconditional admissibility of the Chambolle–Pock preconditioner `cpPrecond K τ θ` for
`cpKKTOp K A₁ A₂` whenever `A₁, A₂` are maximal monotone and $\tau, \theta > 0$,
$\tau \theta \|K\|^2 \le 1$. -/
theorem isAdmissiblePreconditioner_cpPrecond
    (K : H₁ →L[ℝ] H₂) {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) (hstep : τ * θ * ‖K‖ ^ 2 ≤ 1) :
    IsAdmissiblePreconditioner (cpPrecond K τ θ) (cpKKTOp K A₁ A₂) := by
  refine ⟨isPositive_cpPrecond K hτ hθ hstep, fun z ↦ ?_⟩
  set p := cpPrecond K τ θ z
  let x : H₁ := MonotoneOperator.resolvent A₁ τ (τ • p.ofLp.1)
  let y : H₂ := MonotoneOperator.resolvent (MonotoneOperator.opInv A₂) θ
    (θ • (p.ofLp.2 + (2 : ℝ) • K x))
  refine ⟨WithLp.toLp 2 (x, y), ?_, ?_⟩
  · exact (mem_precondMap_cpPrecond_iff K hA₁ hA₂ hτ hθ p _).mpr ⟨rfl, rfl⟩
  · intro u hu
    obtain ⟨hx, hy⟩ := (mem_precondMap_cpPrecond_iff K hA₁ hA₂ hτ hθ p u).mp hu
    apply WithLp.ofLp_injective
    exact Prod.ext hx (hy.trans (by dsimp only [y]; rw [hx]))

/-- Unconditional single-valuedness and Lipschitz continuity of
$(\mathcal{M} + \mathcal{A})^{-1}$ on its domain with explicit constant
$\tau + \theta + 2 \theta \tau \|K\|$. -/
theorem isSingleValuedInvOn_cpPrecond
    (K : H₁ →L[ℝ] H₂) {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) :
    IsSingleValuedInvOn (cpPrecond K τ θ) (cpKKTOp K A₁ A₂)
      ⟨τ + θ + 2 * θ * τ * ‖K‖, by positivity⟩ := by
  intro p₁ p₂ u₁ u₂ hp₁ hp₂
  obtain ⟨hx₁, hy₁⟩ := (mem_precondMap_cpPrecond_iff K hA₁ hA₂ hτ hθ p₁ u₁).mp hp₁
  obtain ⟨hx₂, hy₂⟩ := (mem_precondMap_cpPrecond_iff K hA₁ hA₂ hτ hθ p₂ u₂).mp hp₂
  have hR₁ := (hA₁.isFirmlyNonexpansive_resolvent hτ).lipschitzWith_one
  have hR₂ := (hA₂.opInv.isFirmlyNonexpansive_resolvent hθ).lipschitzWith_one
  have hp1 : ‖p₁.ofLp.1 - p₂.ofLp.1‖ ≤ ‖p₁ - p₂‖ := by
    have hsq : ‖p₁.ofLp.1 - p₂.ofLp.1‖ ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hp2 : ‖p₁.ofLp.2 - p₂.ofLp.2‖ ≤ ‖p₁ - p₂‖ := by
    have hsq : ‖p₁.ofLp.2 - p₂.ofLp.2‖ ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hdx : ‖u₁.ofLp.1 - u₂.ofLp.1‖ ≤ τ * ‖p₁ - p₂‖ := by
    have hd := hR₁.dist_le_mul (τ • p₁.ofLp.1) (τ • p₂.ofLp.1)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← hx₁, ← hx₂, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hτ.le] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hp1 hτ.le)
  have hdy : ‖u₁.ofLp.2 - u₂.ofLp.2‖ ≤ (θ + 2 * θ * τ * ‖K‖) * ‖p₁ - p₂‖ := by
    have hd := hR₂.dist_le_mul
      (θ • (p₁.ofLp.2 + (2 : ℝ) • K u₁.ofLp.1))
      (θ • (p₂.ofLp.2 + (2 : ℝ) • K u₂.ofLp.1))
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← hy₁, ← hy₂, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hθ.le] at hd
    have hsplit : (p₁.ofLp.2 + (2 : ℝ) • K u₁.ofLp.1) - (p₂.ofLp.2 + (2 : ℝ) • K u₂.ofLp.1) =
        (p₁.ofLp.2 - p₂.ofLp.2) + (2 : ℝ) • K (u₁.ofLp.1 - u₂.ofLp.1) := by
      rw [map_sub, smul_sub]; abel
    have htri : ‖(p₁.ofLp.2 - p₂.ofLp.2) + (2 : ℝ) • K (u₁.ofLp.1 - u₂.ofLp.1)‖ ≤
        ‖p₁ - p₂‖ + 2 * ‖K‖ * (τ * ‖p₁ - p₂‖) := by
      have hK : ‖(2 : ℝ) • K (u₁.ofLp.1 - u₂.ofLp.1)‖ ≤ 2 * ‖K‖ * (τ * ‖p₁ - p₂‖) := by
        rw [norm_smul, Real.norm_ofNat]
        calc 2 * ‖K (u₁.ofLp.1 - u₂.ofLp.1)‖
            ≤ 2 * (‖K‖ * ‖u₁.ofLp.1 - u₂.ofLp.1‖) :=
              mul_le_mul_of_nonneg_left (K.le_opNorm _) (by norm_num)
          _ ≤ 2 * (‖K‖ * (τ * ‖p₁ - p₂‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hdx (norm_nonneg K)) (by norm_num)
          _ = 2 * ‖K‖ * (τ * ‖p₁ - p₂‖) := by ring
      exact (norm_add_le _ _).trans (add_le_add hp2 hK)
    rw [hsplit] at hd
    have hmul := hd.trans (mul_le_mul_of_nonneg_left htri hθ.le)
    linarith
  have hu_le : ‖u₁ - u₂‖ ≤ ‖u₁.ofLp.1 - u₂.ofLp.1‖ + ‖u₁.ofLp.2 - u₂.ofLp.2‖ := by
    have hsq : ‖u₁ - u₂‖ ^ 2 ≤ (‖u₁.ofLp.1 - u₂.ofLp.1‖ + ‖u₁.ofLp.2 - u₂.ofLp.2‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖u₁.ofLp.1 - u₂.ofLp.1‖ ^ 2 + ‖u₁.ofLp.2 - u₂.ofLp.2‖ ^ 2 ≤ _
      nlinarith [norm_nonneg (u₁.ofLp.1 - u₂.ofLp.1), norm_nonneg (u₁.ofLp.2 - u₂.ofLp.2)]
    exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))
  calc ‖u₁ - u₂‖ ≤ ‖u₁.ofLp.1 - u₂.ofLp.1‖ + ‖u₁.ofLp.2 - u₂.ofLp.2‖ := hu_le
    _ ≤ τ * ‖p₁ - p₂‖ + (θ + 2 * θ * τ * ‖K‖) * ‖p₁ - p₂‖ := add_le_add hdx hdy
    _ = (τ + θ + 2 * θ * τ * ‖K‖) * ‖p₁ - p₂‖ := by ring

end KKTAndPreconditioner

/-! ### Inexact Chambolle–Pock Iteration and Weak Convergence -/

section ChambollePockAlgorithm

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The inexact Chambolle–Pock / PDHG iteration with relative error criterion. -/
structure ChambollePockIter (K : H₁ →L[ℝ] H₂) (A₁ : H₁ → Set H₁) (A₂ : H₂ → Set H₂)
    (x xTilde a : ℕ → H₁) (y yTilde : ℕ → H₂) (τ θ σ : ℝ) : Prop where
  tau_pos : 0 < τ
  theta_pos : 0 < θ
  step_cond : τ * θ * ‖K‖ ^ 2 ≤ 1
  sigma_nonneg : 0 ≤ σ
  sigma_lt_one : σ < 1
  a_mem : ∀ k : ℕ, a (k + 1) ∈ A₁ (xTilde (k + 1))
  yTilde_eq : ∀ k : ℕ,
    yTilde (k + 1) = MonotoneOperator.resolvent (MonotoneOperator.opInv A₂) θ
      (y k + θ • K (xTilde (k + 1) - τ • (a (k + 1) + K.adjoint (y k))))
  error_cond : ∀ k : ℕ,
    τ⁻¹ * ‖τ • a (k + 1) + xTilde (k + 1) - (x k - τ • K.adjoint (y k))‖ ^ 2 ≤
      σ ^ 2 * MonotoneOperator.metricNorm (cpPrecond K τ θ)
        (WithLp.toLp 2 (xTilde (k + 1) - x k, yTilde (k + 1) - y k)) ^ 2
  update_x : ∀ k : ℕ, x (k + 1) = (x k - τ • K.adjoint (y k)) - τ • a (k + 1)
  update_y : ∀ k : ℕ, y (k + 1) = yTilde (k + 1)

/-- Reduction of the inexact Chambolle–Pock iteration to `DegenerateHPEIter` for
`(cpPrecond K τ θ, cpKKTOp K A₁ A₂)` with unit stepsizes `λ_k = 1`. -/
theorem ChambollePockIter.toDegenerateHPEIter
    {K : H₁ →L[ℝ] H₂} {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    {x xTilde a : ℕ → H₁} {y yTilde : ℕ → H₂} {τ θ σ : ℝ}
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hCP : ChambollePockIter K A₁ A₂ x xTilde a y yTilde τ θ σ) :
    DegenerateHPEIter (cpPrecond K τ θ) (cpKKTOp K A₁ A₂)
      (fun k ↦ WithLp.toLp 2 (x k, y k))
      (fun k ↦ WithLp.toLp 2 (xTilde k, yTilde k))
      (fun k ↦ match k with
        | 0 => 0
        | k + 1 => WithLp.toLp 2 (τ • a (k + 1) + τ • K.adjoint (y k), y k - yTilde (k + 1)))
      (fun _ ↦ 1) σ := by
  refine ⟨fun _ ↦ zero_lt_one, hCP.sigma_nonneg, hCP.sigma_lt_one, ?_, ?_, ?_⟩
  · intro k
    rw [mem_cpKKTOp_iff]
    simp only [cpPrecond_apply, WithLp.ofLp_toLp]
    refine ⟨?_, ?_⟩
    · have hfst : τ⁻¹ • (τ • a (k + 1) + τ • K.adjoint (y k)) -
          K.adjoint (y k - yTilde (k + 1)) - K.adjoint (yTilde (k + 1)) = a (k + 1) := by
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hCP.tau_pos.ne', one_smul, map_sub]
        abel
      rw [hfst]
      exact hCP.a_mem k
    · have hsnd : (-K (τ • a (k + 1) + τ • K.adjoint (y k)) + θ⁻¹ • (y k - yTilde (k + 1))) +
          K (xTilde (k + 1)) =
          θ⁻¹ • ((y k + θ • K (xTilde (k + 1) - τ • (a (k + 1) + K.adjoint (y k)))) -
            yTilde (k + 1)) := by
        simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hCP.theta_pos.ne', one_smul,
          map_sub]
        abel
      rw [hsnd, ← MonotoneOperator.mem_opInv_iff, hCP.yTilde_eq k]
      exact hA₂.opInv.sub_resolvent_mem hCP.theta_pos _
  · intro k
    rw [one_smul]
    have hres : WithLp.toLp 2 (τ • a (k + 1) + τ • K.adjoint (y k), y k - yTilde (k + 1)) +
        WithLp.toLp 2 (xTilde (k + 1), yTilde (k + 1)) - WithLp.toLp 2 (x k, y k) =
        WithLp.toLp 2 (τ • a (k + 1) + xTilde (k + 1) - (x k - τ • K.adjoint (y k)),
          (0 : H₂)) := by
      apply WithLp.ofLp_injective
      ext
      · simp; abel
      · simp
    have hdiff : WithLp.toLp 2 (xTilde (k + 1), yTilde (k + 1)) - WithLp.toLp 2 (x k, y k) =
        WithLp.toLp 2 (xTilde (k + 1) - x k, yTilde (k + 1) - y k) := rfl
    rw [hres, hdiff]
    refine le_of_sq_le_sq ?_ (mul_nonneg hCP.sigma_nonneg (MonotoneOperator.metricNorm_nonneg _ _))
    rw [metricNorm_cpPrecond_fst_sq K hCP.tau_pos θ, mul_pow]
    exact hCP.error_cond k
  · intro k
    apply WithLp.ofLp_injective
    ext
    · simp only [one_smul, WithLp.ofLp_sub, Prod.fst_sub, hCP.update_x k]
      abel
    · simp only [one_smul, WithLp.ofLp_sub, Prod.snd_sub, hCP.update_y k]
      abel

/-- **Weak convergence of the inexact Chambolle–Pock method**: for maximal monotone $A_1, A_2$
with a zero of $A_1 + K^* A_2 K$ and $\tau, \theta > 0$ satisfying $\tau \theta \|K\|^2 \le 1$
(including the critical case $\tau \theta \|K\|^2 = 1$), the iterates $(\tilde{x}^k, \tilde{y}^k)$
converge weakly to a zero $(x^*, y^*)$ of the KKT operator $\mathcal{A}$, and $\tilde{x}^k$
converges weakly to the primal zero $x^*$. -/
theorem thm_chambolle_pock_weak_conv
    {K : H₁ →L[ℝ] H₂} {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hne : (MonotoneOperator.zeroSet (cpPrimalOp K A₁ A₂)).Nonempty)
    {x xTilde a : ℕ → H₁} {y yTilde : ℕ → H₂} {τ θ σ : ℝ}
    (hCP : ChambollePockIter K A₁ A₂ x xTilde a y yTilde τ θ σ) :
    ∃ (xStar : H₁) (yStar : H₂),
      WithLp.toLp 2 (xStar, yStar) ∈ MonotoneOperator.zeroSet (cpKKTOp K A₁ A₂) ∧
      xStar ∈ MonotoneOperator.zeroSet (cpPrimalOp K A₁ A₂) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 (xTilde k, yTilde k)))
        atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 (xStar, yStar)))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₁ (xTilde k)) atTop (𝓝 (toWeakSpace ℝ H₁ xStar)) := by
  have hne_kkt : (MonotoneOperator.zeroSet (cpKKTOp K A₁ A₂)).Nonempty :=
    (nonempty_zeroSet_cpKKTOp_iff K A₁ A₂).mpr hne
  obtain ⟨uStar, huStar_zero, hu_weak⟩ := thm_weak_conv_HPE
    (isMaximalMonotone_cpKKTOp K hA₁ hA₂) hne_kkt
    (isAdmissiblePreconditioner_cpPrecond K hA₁ hA₂ hCP.tau_pos hCP.theta_pos hCP.step_cond)
    (isSingleValuedInvOn_cpPrecond K hA₁ hA₂ hCP.tau_pos hCP.theta_pos)
    (hCP.toDegenerateHPEIter hA₂) ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
  have hu_eq : WithLp.toLp 2 (uStar.ofLp.1, uStar.ofLp.2) = uStar := rfl
  refine ⟨uStar.ofLp.1, uStar.ofLp.2, hu_eq.symm ▸ huStar_zero, ?_, hu_eq.symm ▸ hu_weak, ?_⟩
  · exact mem_zeroSet_cpPrimalOp_iff_exists_mem_zeroSet_cpKKTOp.mpr
      ⟨uStar.ofLp.2, hu_eq.symm ▸ huStar_zero⟩
  · simpa only [WithLp.fstL_apply, WithLp.toLp_fst, WithLp.ofLp_fst] using
      tendsto_toWeakSpace_clm (WithLp.fstL 2 ℝ H₁ H₂) hu_weak

end ChambollePockAlgorithm

/-! ### Reduction to Eckstein–Yao Inexact Douglas–Rachford (Repaired Sign) -/

section EcksteinYaoReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Reduction of the inexact Chambolle–Pock iteration at $K = \mathrm{Id}$, $\tau = \theta = 1$
to the Eckstein–Yao inexact Douglas–Rachford iteration under the repaired substitution
$w^k = x^k - y^k$. -/
theorem ChambollePockIter.toEcksteinYaoIter [CompleteSpace H]
    {A₁ A₂ : H → Set H} {x xTilde a y yTilde : ℕ → H} {σ : ℝ}
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hCP : ChambollePockIter (ContinuousLinearMap.id ℝ H) A₁ A₂ x xTilde a y yTilde 1 1 σ) :
    let w : ℕ → H := fun k ↦ x k - y k
    let x₂Tilde : ℕ → H := fun k ↦ xTilde k - a k - yTilde k
    EcksteinYaoIter A₁ A₂ w xTilde x₂Tilde a yTilde 1 σ ∧
      (∀ k : ℕ, w (k + 1) = w k + x₂Tilde (k + 1) - xTilde (k + 1)) ∧
      (∀ k : ℕ, x₂Tilde (k + 1) =
        MonotoneOperator.resolvent A₂ 1 (xTilde (k + 1) - a (k + 1))) := by
  intro w x₂Tilde
  have hyT : ∀ k : ℕ,
      yTilde (k + 1) =
        MonotoneOperator.resolvent (MonotoneOperator.opInv A₂) 1 (xTilde (k + 1) - a (k + 1)) := by
    intro k
    have hk := hCP.yTilde_eq k
    simp only [hk, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, one_smul]
    rw [show y k + (xTilde (k + 1) - (a (k + 1) + y k)) = xTilde (k + 1) - a (k + 1) by abel]
  have ha₂ : ∀ k : ℕ, yTilde (k + 1) ∈ A₂ (x₂Tilde (k + 1)) := by
    intro k
    have hmem := hA₂.opInv.sub_resolvent_mem zero_lt_one (xTilde (k + 1) - a (k + 1))
    rw [← hyT k, inv_one, one_smul, MonotoneOperator.mem_opInv_iff] at hmem
    exact hmem
  have hEY : EcksteinYaoIter A₁ A₂ w xTilde x₂Tilde a yTilde 1 σ := by
    refine ⟨zero_lt_one, hCP.sigma_nonneg, hCP.sigma_lt_one, hCP.a_mem, ha₂, ?_, ?_, ?_⟩
    · intro k
      dsimp only [x₂Tilde]
      rw [one_smul, one_smul]
      abel
    · intro k
      have herr := hCP.error_cond k
      rw [inv_one, one_mul, one_smul, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply] at herr
      have hid : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
      have hM : MonotoneOperator.metricNorm (cpPrecond (ContinuousLinearMap.id ℝ H) 1 1)
          (WithLp.toLp 2 (xTilde (k + 1) - x k, yTilde (k + 1) - y k)) ^ 2 =
          ‖x₂Tilde (k + 1) + (1 : ℝ) • a (k + 1) - w k‖ ^ 2 := by
        rw [MonotoneOperator.metricNorm_sq_of_isPositive
          (isPositive_cpPrecond _ zero_lt_one zero_lt_one (by
            nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ H)])),
          inner_cpPrecond_self]
        simp only [ContinuousLinearMap.id_apply, inv_one, one_mul]
        have hvec : (xTilde (k + 1) - x k) - (yTilde (k + 1) - y k) =
            x₂Tilde (k + 1) + (1 : ℝ) • a (k + 1) - w k := by
          dsimp only [x₂Tilde, w]
          rw [one_smul]
          abel
        rw [← hvec, norm_sub_sq_real (xTilde (k + 1) - x k) (yTilde (k + 1) - y k)]
      rw [hM, ← mul_pow] at herr
      have hle := le_of_sq_le_sq herr (mul_nonneg hCP.sigma_nonneg (norm_nonneg _))
      simpa [w, one_smul, sub_sub, add_comm] using hle
    · intro k
      dsimp only [w]
      rw [hCP.update_x k, hCP.update_y k, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply]
      simp only [one_smul]
      abel
  refine ⟨hEY, fun k ↦ hEY.update_eq_diff k, fun k ↦ ?_⟩
  simpa [one_smul] using hEY.x₂Tilde_eq_resolvent hA₂ k

/-- Counterexample on any nontrivial Hilbert space showing that the substitution $w^k = x^k + y^k$
does not reduce `ChambollePockIter` (with $K = \mathrm{Id}$, $\tau = \theta = 1$) to
`EcksteinYaoIter`: there exist valid Chambolle–Pock sequences with $y^0 \ne 0$ for which
$w^k = x^k + y^k$ cannot satisfy `EcksteinYaoIter` for any auxiliary sequences
$(\tilde{x}_2, a_1, a_2)$. -/
theorem eckstein_yao_plus_substitution_counterexample [CompleteSpace H] [Nontrivial H] :
    ∃ (A₁ A₂ : H → Set H) (x xTilde a y yTilde : ℕ → H),
      MonotoneOperator.IsMaximalMonotone A₁ ∧
      MonotoneOperator.IsMaximalMonotone A₂ ∧
      ChambollePockIter (ContinuousLinearMap.id ℝ H) A₁ A₂ x xTilde a y yTilde 1 1 0 ∧
      ∀ (x₂Tilde a₁ a₂ : ℕ → H),
        ¬ EcksteinYaoIter A₁ A₂ (fun k ↦ x k + y k) xTilde x₂Tilde a₁ a₂ 1 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := MonotoneOperator.ofFun id
  let x : ℕ → H := fun k ↦ match k with
    | 0 => 0
    | k + 1 => -((1 / 2 : ℝ) ^ (k + 1)) • v
  let y : ℕ → H := fun k ↦ match k with
    | 0 => v
    | _ + 1 => 0
  let xTilde : ℕ → H := fun k ↦ -((1 / 2 : ℝ) ^ k) • v
  let a : ℕ → H := xTilde
  let yTilde : ℕ → H := fun _ ↦ 0
  have hA : MonotoneOperator.IsMaximalMonotone A := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hyT_zero : ∀ k : ℕ, y k + (1 : ℝ) • (xTilde (k + 1) - (1 : ℝ) • (a (k + 1) + y k)) = 0 := by
    intro k
    cases k <;> simp [y, a, one_smul]
  have hres0 : MonotoneOperator.resolvent (MonotoneOperator.opInv A) 1 (0 : H) = 0 := by
    symm
    rw [hA.opInv.eq_resolvent_iff_mem zero_lt_one]
    simp [A]
  have hstep1 : (1 : ℝ) * 1 * ‖ContinuousLinearMap.id ℝ H‖ ^ 2 ≤ 1 := by
    have hid : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ H)]
  have hCP : ChambollePockIter (ContinuousLinearMap.id ℝ H) A A x xTilde a y yTilde 1 1 0 := by
    refine ⟨zero_lt_one, zero_lt_one, hstep1, le_rfl, zero_lt_one,
      fun _ ↦ rfl, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ rfl⟩
    · simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      rw [hyT_zero k]
      exact hres0.symm
    · have herr0 : (1 : ℝ) • a (k + 1) + xTilde (k + 1) - (x k - (1 : ℝ) • y k) = 0 := by
        cases k with
        | zero =>
          simp only [a, xTilde, x, y, one_smul, zero_sub]
          module
        | succ m =>
          simp only [a, xTilde, x, y, one_smul, sub_zero, pow_succ]
          module
      simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, herr0, norm_zero,
        zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
      exact le_rfl
    · simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, one_smul]
      cases k with
      | zero =>
        simp only [x, y, a, xTilde]
        module
      | succ m =>
        simp only [x, y, a, xTilde, sub_zero, pow_succ]
        module
  refine ⟨A, A, x, xTilde, a, y, yTilde, hA, hA, hCP, fun x₂Tilde a₁ a₂ hEY ↦ ?_⟩
  have ha₁ : a₁ 1 = xTilde 1 := hEY.a₁_mem 0
  have ha₂ : a₂ 1 = x₂Tilde 1 := hEY.a₂_mem 0
  have hstep := hEY.x₂_resolvent 0
  rw [one_smul, one_smul, ha₁, ha₂] at hstep
  have hx₂ : (2 : ℝ) • x₂Tilde 1 = 0 := by
    rw [two_smul ℝ (x₂Tilde 1)]
    simpa [sub_self] using hstep
  have hx₂0 : x₂Tilde 1 = 0 :=
    smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0) (hx₂.trans (smul_zero _).symm)
  have hupd := hEY.update 0
  change x 1 + y 1 = (x 0 + y 0) - (1 : ℝ) • (a₁ 1 + a₂ 1) at hupd
  have h1 : x 1 + y 1 = -((1 / 2 : ℝ) • v) := by
    simp [x, y]
  have h2 : (x 0 + y 0) - (1 : ℝ) • (a₁ 1 + a₂ 1) = (3 / 2 : ℝ) • v := by
    rw [one_smul, ha₁, ha₂, hx₂0, add_zero]
    simp only [x, y, xTilde, zero_add, pow_one]
    module
  have hcontra : -((1 / 2 : ℝ) • v) = (3 / 2 : ℝ) • v := h1.symm.trans (hupd.trans h2)
  have hv0 : (2 : ℝ) • v = 0 := by
    have hsub := congrArg (fun z : H ↦ z - (-((1 / 2 : ℝ) • v))) hcontra
    have hl : -((1 / 2 : ℝ) • v) - (-((1 / 2 : ℝ) • v)) = 0 := sub_self _
    have hr : (3 / 2 : ℝ) • v - (-((1 / 2 : ℝ) • v)) = (2 : ℝ) • v := by module
    rw [hl, hr] at hsub
    exact hsub.symm
  exact hv (smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0) (hv0.trans (smul_zero _).symm))

end EcksteinYaoReduction

/-! ### Convex Composite and Saddle-Point KKT Specialization -/

section Lagrangian

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The primal–dual saddle Lagrangian
$\mathcal{L}(x, y) = f_1(x) - f_2^*(y) + \langle K x, y \rangle$. -/
noncomputable def cpLagrangian (K : H₁ →L[ℝ] H₂) (f₁ : H₁ → EReal) (f₂ : H₂ → EReal)
    (x : H₁) (y : H₂) : EReal :=
  f₁ x - TauCeti.fenchelConjugate (innerₗ H₂) f₂ y + (⟪K x, y⟫_ℝ : EReal)

/-- Definitional unfolding of `cpLagrangian`. -/
theorem cpLagrangian_def (K : H₁ →L[ℝ] H₂) (f₁ : H₁ → EReal) (f₂ : H₂ → EReal)
    (x : H₁) (y : H₂) :
    cpLagrangian K f₁ f₂ x y =
      f₁ x - TauCeti.fenchelConjugate (innerₗ H₂) f₂ y + (⟪K x, y⟫_ℝ : EReal) :=
  rfl

/-- Pointwise evaluation formula for `cpLagrangian`. -/
@[simp, grind =]
theorem cpLagrangian_apply (K : H₁ →L[ℝ] H₂) (f₁ : H₁ → EReal) (f₂ : H₂ → EReal)
    (x : H₁) (y : H₂) :
    cpLagrangian K f₁ f₂ x y =
      f₁ x - TauCeti.fenchelConjugate (innerₗ H₂) f₂ y + (⟪K x, y⟫_ℝ : EReal) :=
  rfl

end Lagrangian

section ConvexCompositeKKT

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- For a proper, epigraph-convex, lower-semicontinuous potential $f_2 : H_2 \to
\overline{\mathbb{R}}$, the inverse subdifferential $(\partial f_2)^{-1}$ equals $\partial f_2^*$.
-/
theorem cpSubdifferentialKKT_opInv_eq {f₂ : H₂ → EReal}
    (hf₂_prop : VariationalAnalysis.IsProperPotential f₂)
    (hf₂_conv : Convex ℝ {p : H₂ × ℝ | f₂ p.1 ≤ p.2})
    (hf₂_lsc : LowerSemicontinuous f₂) :
    MonotoneOperator.opInv (TauCeti.subdifferential (innerₗ H₂) f₂) =
      TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) f₂) := by
  have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hf₂_conv hf₂_lsc hf₂_prop.ne_bot
  funext y
  ext x
  rw [MonotoneOperator.mem_opInv_iff]
  simpa only [flip_innerₗ] using (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H₂)
    (x := x) (y := y) (by simpa only [flip_innerₗ] using congrFun hbi x)).symm

/-- Every KKT zero $(x^*, y^*) \in \mathrm{zer}(\mathcal{A})$ for $\mathcal{A}$ built from
$\partial f_1$ and $\partial f_2$ yields a global minimizer $x^*$ of $x \mapsto f_1(x) + f_2(K x)$
and a saddle point $(x^*, y^*)$ of $\mathcal{L}(x, y) = f_1(x) - f_2^*(y) + \langle K x, y
\rangle$. -/
theorem isMinOn_and_isSaddlePoint_of_mem_zeroSet_cpKKTOp
    (K : H₁ →L[ℝ] H₂) {f₁ : H₁ → EReal} {f₂ : H₂ → EReal}
    (hf₁_prop : VariationalAnalysis.IsProperPotential f₁)
    (hf₂_prop : VariationalAnalysis.IsProperPotential f₂)
    {xStar : H₁} {yStar : H₂}
    (hzero : WithLp.toLp 2 (xStar, yStar) ∈ MonotoneOperator.zeroSet (cpKKTOp K
      (TauCeti.subdifferential (innerₗ H₁) f₁) (TauCeti.subdifferential (innerₗ H₂) f₂))) :
    IsMinOn (fun x ↦ f₁ x + f₂ (K x)) Set.univ xStar ∧
      ∀ (x : H₁) (y : H₂),
        cpLagrangian K f₁ f₂ xStar y ≤ cpLagrangian K f₁ f₂ xStar yStar ∧
          cpLagrangian K f₁ f₂ xStar yStar ≤ cpLagrangian K f₁ f₂ x yStar := by
  obtain ⟨hsub₁, hsub₂⟩ := mem_zeroSet_cpKKTOp_iff.mp hzero
  simp only at hsub₁ hsub₂
  have hf₁_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₁) hsub₁
  have hf₁_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hsub₁
  have hf₂_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₂) hsub₂
  have hf₂_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hsub₂
  have hsub₂_conj : K xStar ∈ TauCeti.subdifferential (innerₗ H₂)
      (TauCeti.fenchelConjugate (innerₗ H₂) f₂) yStar := by
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H₂) hsub₂
  have hf₂s_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₂) hsub₂_conj
  have hf₂s_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hsub₂_conj
  refine ⟨isMinOn_univ_iff.mpr fun x ↦ ?_, fun x y ↦ ⟨?_, ?_⟩⟩
  · rcases eq_or_ne (f₁ x) ⊤ with hx1 | hx1
    · rw [hx1, EReal.top_add_of_ne_bot (hf₂_prop.ne_bot (K x))]
      exact le_top
    rcases eq_or_ne (f₂ (K x)) ⊤ with hx2 | hx2
    · rw [hx2, EReal.add_top_of_ne_bot (hf₁_prop.ne_bot x)]
      exact le_top
    have hineq₁ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hsub₁ hx1
    have hineq₂ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hsub₂ hx2
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      map_sub] at hineq₁
    rw [innerₗ_apply_apply] at hineq₂
    rw [← EReal.coe_toReal hf₁_top hf₁_bot, ← EReal.coe_toReal hf₂_top hf₂_bot,
      ← EReal.coe_toReal hx1 (hf₁_prop.ne_bot x), ← EReal.coe_toReal hx2 (hf₂_prop.ne_bot (K x)),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · rw [cpLagrangian_apply, cpLagrangian_apply]
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ H₂) f₂ y) ⊤ with hy_top | hy_top
    · rw [hy_top, ← EReal.coe_toReal hf₁_top hf₁_bot]
      simp [sub_eq_add_neg]
    obtain ⟨z₀, hz₀⟩ := hf₂_prop.exists_ne_top
    have hy_bot : TauCeti.fenchelConjugate (innerₗ H₂) f₂ y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ H₂) hz₀ y
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hsub₂_conj hy_top
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm (K xStar) y,
      real_inner_comm (K xStar) yStar] at hineq
    rw [← EReal.coe_toReal hf₁_top hf₁_bot, ← EReal.coe_toReal hy_top hy_bot,
      ← EReal.coe_toReal hf₂s_top hf₂s_bot]
    norm_cast
    linarith
  · rw [cpLagrangian_apply, cpLagrangian_apply]
    rcases eq_or_ne (f₁ x) ⊤ with hx_top | hx_top
    · rw [hx_top, ← EReal.coe_toReal hf₂s_top hf₂s_bot, EReal.top_sub_coe,
        EReal.top_add_coe]
      exact le_top
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hsub₁ hx_top
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      map_sub, inner_sub_left] at hineq
    rw [← EReal.coe_toReal hf₁_top hf₁_bot, ← EReal.coe_toReal hx_top (hf₁_prop.ne_bot x),
      ← EReal.coe_toReal hf₂s_top hf₂s_bot]
    norm_cast
    linarith

/-- **Convex composite weak convergence of the inexact Chambolle–Pock method**: for proper,
epigraph-convex, lower-semicontinuous potentials $f_1, f_2$ whose primal inclusion has a zero, the
iterates $(\tilde{x}^k, \tilde{y}^k)$ generated by `ChambollePockIter` converge weakly to a saddle
point $(x^*, y^*)$ of `cpLagrangian K f₁ f₂`, and $\tilde{x}^k$ converges weakly to a global
minimizer $x^*$ of $x \mapsto f_1(x) + f_2(K x)$. -/
theorem thm_chambolle_pock_convex_weak_conv
    (K : H₁ →L[ℝ] H₂) {f₁ : H₁ → EReal} {f₂ : H₂ → EReal}
    (hf₁_prop : VariationalAnalysis.IsProperPotential f₁)
    (hf₁_conv : Convex ℝ {p : H₁ × ℝ | f₁ p.1 ≤ p.2})
    (hf₁_lsc : LowerSemicontinuous f₁)
    (hf₂_prop : VariationalAnalysis.IsProperPotential f₂)
    (hf₂_conv : Convex ℝ {p : H₂ × ℝ | f₂ p.1 ≤ p.2})
    (hf₂_lsc : LowerSemicontinuous f₂)
    (hne : (MonotoneOperator.zeroSet (cpPrimalOp K
      (TauCeti.subdifferential (innerₗ H₁) f₁)
      (TauCeti.subdifferential (innerₗ H₂) f₂))).Nonempty)
    {x xTilde a : ℕ → H₁} {y yTilde : ℕ → H₂} {τ θ σ : ℝ}
    (hCP : ChambollePockIter K
      (TauCeti.subdifferential (innerₗ H₁) f₁)
      (TauCeti.subdifferential (innerₗ H₂) f₂)
      x xTilde a y yTilde τ θ σ) :
    ∃ (xStar : H₁) (yStar : H₂),
      IsMinOn (fun z ↦ f₁ z + f₂ (K z)) Set.univ xStar ∧
      (∀ (z₁ : H₁) (z₂ : H₂),
        cpLagrangian K f₁ f₂ xStar z₂ ≤ cpLagrangian K f₁ f₂ xStar yStar ∧
          cpLagrangian K f₁ f₂ xStar yStar ≤ cpLagrangian K f₁ f₂ z₁ yStar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 (xTilde k, yTilde k)))
        atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 (xStar, yStar)))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₁ (xTilde k)) atTop (𝓝 (toWeakSpace ℝ H₁ xStar)) := by
  have hA₁ := MonotoneOperator.isMaximalMonotone_subdifferential hf₁_prop hf₁_conv hf₁_lsc
  have hA₂ := MonotoneOperator.isMaximalMonotone_subdifferential hf₂_prop hf₂_conv hf₂_lsc
  obtain ⟨xStar, yStar, hzero, _, hxy_weak, hx_weak⟩ :=
    thm_chambolle_pock_weak_conv hA₁ hA₂ hne hCP
  obtain ⟨hmin, hsaddle⟩ := isMinOn_and_isSaddlePoint_of_mem_zeroSet_cpKKTOp
    K hf₁_prop hf₂_prop hzero
  exact ⟨xStar, yStar, hmin, hsaddle, hxy_weak, hx_weak⟩

end ConvexCompositeKKT

end Papers.arxiv_2407_05893

end
