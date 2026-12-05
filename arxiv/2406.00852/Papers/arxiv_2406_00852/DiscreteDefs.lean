module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Dang-Khoa Nguyen, "Tikhonov
   regularization of monotone operator flows not only ensures strong convergence of the
   trajectories but also speeds up the vanishing of the residuals", arXiv:2406.00852,
   https://arxiv.org/abs/2406.00852, DOI: https://doi.org/10.1016/j.jco.2026.102029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import Papers.arxiv_2406_00852.Defs

/-!
# Tikhonov Regularization of Monotone Operator Flows: Discrete-Time Operators and Iterations

Discrete-time step-size predicates, inclusive $\theta$-averaged and $\lambda$-relaxed operators,
the Boț–Csetnek–Meier iteration, and Kim's Accelerated Proximal Point Method (APPM) with their
exact algebraic reductions to `MonotoneOperator.halpernIter` for Radu Ioan Boț and Dang-Khoa
Nguyen, *Tikhonov regularization of monotone operator flows not only ensures strong convergence of
the trajectories but also speeds up the vanishing of the residuals* (`arXiv:2406.00852`,
`main.tex`, Section 4).

## Main declarations

- **Halpern step-size predicate**: `IsHalpernStepSeq`, `isHalpernStepSeq_iff`,
  `isHalpernStepSeq_iff_not_summable`, `IsHalpernStepSeq.not_summable`.
- **Averaged and relaxed operators**: `IsThetaAveraged`, `isThetaAveraged_iff`,
  `isThetaAveraged_of_isAveraged`, `isThetaAveraged_iff_isAveraged_of_lt_one`,
  `isThetaAveraged_one_iff`, `IsThetaAveraged.lipschitzWith_one`, `relaxedOp`, `relaxedOp_apply`,
  `relaxedOp_zero`, `relaxedOp_one`, `relaxedOp_two_apply`, `sub_relaxedOp_eq`,
  `fixedPoints_relaxedOp`, `IsThetaAveraged.isThetaAveraged_relaxedOp`,
  `IsThetaAveraged.lipschitzWith_one_relaxedOp`.
- **Boț–Csetnek–Meier and Kim APPM iterations**: `bcmIter`, `bcmIter_zero`, `bcmIter_succ`,
  `bcmIter_succ_eq_relaxedOp`, `smul_bcmIter_eq_halpernIter`, `kimAPPMY`, `kimAPPMX`,
  `kimAPPM_telescope`, `kimAPPMX_eq_halpernIter`.

## Source correspondence

Anchored to `main.tex` (`\label{sec4}`):

- `\label{cond:alpha-k}`, `\label{algo:Halpern}`: `IsHalpernStepSeq`,
  `isHalpernStepSeq_iff_not_summable`.
- `\label{subsec43}`, `\label{algo:Tikhonov}`: `IsThetaAveraged`, `relaxedOp`,
  `fixedPoints_relaxedOp`, `sub_relaxedOp_eq`, `IsThetaAveraged.lipschitzWith_one_relaxedOp`.
- `\label{rmk:bcm}`, `\label{algo:BCM}`, `\label{algo:BCM-H}`: `bcmIter`,
  `smul_bcmIter_eq_halpernIter`.
- `\label{rmk:Kim}`, `\label{algo:APPM}`: `kimAPPMY`, `kimAPPMX`, `kimAPPM_telescope`,
  `kimAPPMX_eq_halpernIter`.

-/

public section

namespace Papers.arxiv_2406_00852

open Filter Finset Function MonotoneEquation Set
open scoped Topology NNReal

section DiscreteMethods

/-- Standing step-size conditions on a Halpern sequence $(\alpha_k)_{k \ge 0} \subset (0, 1)$:
$\lim_{k \to +\infty} \alpha_k = 0$ and $\sum_{k=0}^{+\infty} \alpha_k = +\infty$. -/
def IsHalpernStepSeq (α : ℕ → ℝ) : Prop :=
  (∀ k, α k ∈ Set.Ioo (0 : ℝ) 1) ∧ Tendsto α atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, α k) atTop atTop

@[simp, grind =]
theorem isHalpernStepSeq_iff {α : ℕ → ℝ} :
    IsHalpernStepSeq α ↔
      (∀ k, α k ∈ Set.Ioo (0 : ℝ) 1) ∧ Tendsto α atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑ k ∈ Finset.range n, α k) atTop atTop := by rfl

/-- Equivalent formulation of `IsHalpernStepSeq` via `¬ Summable α`. -/
theorem isHalpernStepSeq_iff_not_summable {α : ℕ → ℝ} :
    IsHalpernStepSeq α ↔
      (∀ k, α k ∈ Set.Ioo (0 : ℝ) 1) ∧ Tendsto α atTop (𝓝 0) ∧ ¬ Summable α := by
  rw [isHalpernStepSeq_iff]
  exact and_congr_right fun hIoo ↦ and_congr_right fun _ ↦
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hIoo k).1.le).symm

/-- A Halpern step-size sequence is not summable. -/
theorem IsHalpernStepSeq.not_summable {α : ℕ → ℝ} (hα : IsHalpernStepSeq α) : ¬ Summable α :=
  (isHalpernStepSeq_iff_not_summable.mp hα).2.2

/-- Inclusive $\theta$-averaged operator predicate allowing $\theta \in (0, 1]$: there exists a
$1$-Lipschitz operator $N$ such that $T(x) = (1 - \theta) x + \theta N(x)$ for all $x$. -/
def IsThetaAveraged {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (θ : ℝ) (T : E → E) : Prop :=
  θ ∈ Set.Ioc (0 : ℝ) 1 ∧ ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, T x = (1 - θ) • x + θ • N x

@[simp, grind =]
theorem isThetaAveraged_iff {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {θ : ℝ} {T : E → E} :
    IsThetaAveraged θ T ↔
      θ ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, T x = (1 - θ) • x + θ • N x := by rfl

/-- Every strictly $\theta$-averaged operator ($\theta \in (0, 1)$) satisfies `IsThetaAveraged`. -/
theorem isThetaAveraged_of_isAveraged {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : ℝ} {T : E → E} (h : IsAveraged θ T) : IsThetaAveraged θ T := by
  rw [isAveraged_iff] at h; exact ⟨⟨h.1.1, h.1.2.le⟩, h.2⟩

/-- For $\theta < 1$, `IsThetaAveraged θ T` coincides with `IsAveraged θ T`. -/
theorem isThetaAveraged_iff_isAveraged_of_lt_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {θ : ℝ} {T : E → E} (hθ : θ < 1) :
    IsThetaAveraged θ T ↔ IsAveraged θ T := by
  rw [isThetaAveraged_iff, isAveraged_iff]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ ⟨h.1, hθ⟩, fun h ↦ ⟨h.1, h.2.le⟩⟩

/-- An operator is $1$-averaged iff it is $1$-Lipschitz. -/
@[grind =]
theorem isThetaAveraged_one_iff {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {T : E → E} :
    IsThetaAveraged 1 T ↔ LipschitzWith 1 T := by
  rw [isThetaAveraged_iff]
  refine ⟨fun ⟨_, N, hN, hT⟩ ↦ ?_, fun hT ↦ ⟨⟨zero_lt_one, le_rfl⟩, T, hT, fun x ↦ by simp⟩⟩
  have heq : T = N := funext fun x ↦ by simpa using hT x
  exact heq ▸ hN

/-- Every $\theta$-averaged operator on a normed space is $1$-Lipschitz. -/
theorem IsThetaAveraged.lipschitzWith_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} {T : E → E} (h : IsThetaAveraged θ T) : LipschitzWith 1 T := by
  obtain ⟨⟨hθ0, hθ1⟩, N, hN, hT⟩ := h
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, hT x, hT y]
  have hsub : ((1 - θ) • x + θ • N x) - ((1 - θ) • y + θ • N y) =
      (1 - θ) • (x - y) + θ • (N x - N y) := by rw [smul_sub, smul_sub]; abel
  rw [hsub]
  calc ‖(1 - θ) • (x - y) + θ • (N x - N y)‖
      ≤ ‖(1 - θ) • (x - y)‖ + ‖θ • (N x - N y)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖x - y‖ + θ * ‖N x - N y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
        Real.norm_of_nonneg hθ0.le]
    _ ≤ (1 - θ) * ‖x - y‖ + θ * ‖x - y‖ := by
      gcongr; simpa [dist_eq_norm] using hN.dist_le_mul x y
    _ = ‖x - y‖ := by ring

/-- The $\lambda$-relaxed operator $T_\lambda(x) = (1 - \lambda) x + \lambda T(x)$. -/
def relaxedOp {E : Type*} [AddCommGroup E] [Module ℝ E] (lam : ℝ) (T : E → E) (x : E) : E :=
  (1 - lam) • x + lam • T x

@[simp, grind =]
theorem relaxedOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (lam : ℝ) (T : E → E) (x : E) :
    relaxedOp lam T x = (1 - lam) • x + lam • T x := by rfl

@[grind =]
theorem relaxedOp_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (T : E → E) (x : E) :
    relaxedOp 0 T x = x := by simp [relaxedOp_apply]

@[grind =]
theorem relaxedOp_one {E : Type*} [AddCommGroup E] [Module ℝ E] (T : E → E) (x : E) :
    relaxedOp 1 T x = T x := by simp [relaxedOp_apply]

/-- Reflection formula $T_2(x) = 2 T(x) - x$. -/
theorem relaxedOp_two_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (T : E → E) (x : E) :
    relaxedOp 2 T x = (2 : ℝ) • T x - x := by
  rw [relaxedOp_apply, show (1 - 2 : ℝ) = -1 by norm_num, neg_one_smul, sub_eq_add_neg, add_comm]

/-- Residual scaling $x - T_\lambda(x) = \lambda (x - T(x))$. -/
theorem sub_relaxedOp_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (lam : ℝ) (T : E → E) (x : E) :
    x - relaxedOp lam T x = lam • (x - T x) := by
  rw [relaxedOp_apply, sub_smul, one_smul, smul_sub]; abel

/-- Invariance of the fixed-point set $\mathrm{Fix}\,T_\lambda = \mathrm{Fix}\,T$ for
$\lambda \ne 0$. -/
theorem fixedPoints_relaxedOp {E : Type*} [AddCommGroup E] [Module ℝ E] {lam : ℝ}
    (hlam : lam ≠ 0) (T : E → E) :
    Function.fixedPoints (relaxedOp lam T) = Function.fixedPoints T := by
  ext x
  change relaxedOp lam T x = x ↔ T x = x
  rw [eq_comm (a := relaxedOp lam T x), ← sub_eq_zero, sub_relaxedOp_eq, smul_eq_zero,
    or_iff_right hlam, sub_eq_zero, eq_comm]

/-- If $T$ is $\theta$-averaged and $0 < \lambda \le 1 / \theta$, then $T_\lambda$ is
$(\lambda \theta)$-averaged. -/
theorem IsThetaAveraged.isThetaAveraged_relaxedOp
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {θ lam : ℝ} {T : E → E}
    (hT : IsThetaAveraged θ T) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / θ) :
    IsThetaAveraged (lam * θ) (relaxedOp lam T) := by
  obtain ⟨⟨hθ0, _⟩, N, hN, hTN⟩ := hT
  have hprod_le : lam * θ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hlam_le hθ0.le
    rwa [one_div_mul_cancel hθ0.ne'] at this
  refine ⟨⟨mul_pos hlam_pos hθ0, hprod_le⟩, N, hN, fun x ↦ ?_⟩
  rw [relaxedOp_apply, hTN x, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  congr 2; ring

/-- If $T$ is $\theta$-averaged and $0 \le \lambda \le 1 / \theta$, then $T_\lambda$ is
$1$-Lipschitz. -/
theorem IsThetaAveraged.lipschitzWith_one_relaxedOp
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {θ lam : ℝ} {T : E → E}
    (hT : IsThetaAveraged θ T) (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 1 / θ) :
    LipschitzWith 1 (relaxedOp lam T) := by
  rcases hlam_nn.eq_or_lt with rfl | hlam_pos
  · have hid : relaxedOp (0 : ℝ) T = id := funext (relaxedOp_zero T)
    exact hid ▸ LipschitzWith.id
  · exact (hT.isThetaAveraged_relaxedOp hlam_pos hlam_le).lipschitzWith_one

/-- The Boț–Csetnek–Meier iteration
$z_0 = z_0$, $z_{k+1} = \beta_k z_k + \lambda (T(\beta_k z_k) - \beta_k z_k)$. -/
def bcmIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (β : ℕ → ℝ) (lam : ℝ) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 =>
    let u := β k • bcmIter T β lam z₀ k
    u + lam • (T u - u)

@[simp, grind =]
theorem bcmIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (β : ℕ → ℝ) (lam : ℝ) (z₀ : E) : bcmIter T β lam z₀ 0 = z₀ := by rfl

@[simp, grind =]
theorem bcmIter_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (β : ℕ → ℝ) (lam : ℝ) (z₀ : E) (k : ℕ) :
    bcmIter T β lam z₀ (k + 1) =
      β k • bcmIter T β lam z₀ k +
        lam • (T (β k • bcmIter T β lam z₀ k) - β k • bcmIter T β lam z₀ k) := by rfl

/-- Step identity rewriting `bcmIter` via `relaxedOp`. -/
theorem bcmIter_succ_eq_relaxedOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (β : ℕ → ℝ) (lam : ℝ) (z₀ : E) (k : ℕ) :
    bcmIter T β lam z₀ (k + 1) = relaxedOp lam T (β k • bcmIter T β lam z₀ k) := by
  rw [bcmIter_succ, relaxedOp_apply, sub_smul, one_smul, smul_sub]; abel

/-- Reduction of the rescaled Boț–Csetnek–Meier sequence $x_k = \beta_k z_k$ to the Halpern
iteration anchored at $0$ with step sequence $\alpha_k = 1 - \beta_{k+1}$. -/
theorem smul_bcmIter_eq_halpernIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (β : ℕ → ℝ) (lam : ℝ) (z₀ : E) (k : ℕ) :
    β k • bcmIter T β lam z₀ k =
      MonotoneOperator.halpernIter (relaxedOp lam T) 0 (fun n ↦ 1 - β (n + 1)) (β 0 • z₀) k := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [bcmIter_succ_eq_relaxedOp, ih, MonotoneOperator.halpernIter_succ, smul_zero, zero_add,
      sub_sub_cancel]

private noncomputable def kimAPPMTriple {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : E → E) (x₀ : E) : ℕ → E × E × E
  | 0 => (x₀, x₀, x₀)
  | k + 1 =>
    let s := kimAPPMTriple J x₀ k
    let yNext := J s.2.1
    let c : ℝ := (k : ℝ) / ((k : ℝ) + 2)
    (yNext, yNext + c • (yNext - s.1) - c • (s.1 - s.2.2), s.2.1)

/-- Auxiliary proximal sequence $y_k$ of Kim's Accelerated Proximal Point Method. -/
noncomputable def kimAPPMY {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : E → E) (x₀ : E) (k : ℕ) : E := (kimAPPMTriple J x₀ k).1

/-- Primary iterate sequence $x_k$ of Kim's Accelerated Proximal Point Method. -/
noncomputable def kimAPPMX {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : E → E) (x₀ : E) (k : ℕ) : E := (kimAPPMTriple J x₀ k).2.1

@[simp, grind =]
theorem kimAPPMY_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (J : E → E) (x₀ : E) :
    kimAPPMY J x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem kimAPPMX_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (J : E → E) (x₀ : E) :
    kimAPPMX J x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem kimAPPMY_succ {E : Type*} [AddCommGroup E] [Module ℝ E] (J : E → E) (x₀ : E) (k : ℕ) :
    kimAPPMY J x₀ (k + 1) = J (kimAPPMX J x₀ k) := by rfl

private lemma kimAPPMTriple_prev {E : Type*} [AddCommGroup E] [Module ℝ E] (J : E → E) (x₀ : E) :
    ∀ k : ℕ, (kimAPPMTriple J x₀ k).2.2 = match k with | 0 => x₀ | m + 1 => kimAPPMX J x₀ m
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem kimAPPMX_succ {E : Type*} [AddCommGroup E] [Module ℝ E] (J : E → E) (x₀ : E) (k : ℕ) :
    kimAPPMX J x₀ (k + 1) =
      kimAPPMY J x₀ (k + 1) +
        ((k : ℝ) / ((k : ℝ) + 2)) • (kimAPPMY J x₀ (k + 1) - kimAPPMY J x₀ k) -
        ((k : ℝ) / ((k : ℝ) + 2)) •
          (kimAPPMY J x₀ k - match k with | 0 => x₀ | m + 1 => kimAPPMX J x₀ m) := by
  change (kimAPPMTriple J x₀ (k + 1)).2.1 = _
  dsimp only [kimAPPMTriple, kimAPPMY]
  rw [kimAPPMTriple_prev J x₀ k]; rfl

/-- Telescoping linear invariant for Kim's Accelerated Proximal Point Method:
$(k + 2) x_{k+1} + (k + 1) x_k = 2(k + 1) y_{k+1} + x_0$ for every $k \ge 0$. -/
theorem kimAPPM_telescope {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : E → E) (x₀ : E) (k : ℕ) :
    ((k : ℝ) + 2) • kimAPPMX J x₀ (k + 1) + ((k : ℝ) + 1) • kimAPPMX J x₀ k =
      (2 * ((k : ℝ) + 1)) • kimAPPMY J x₀ (k + 1) + x₀ := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, zero_div, zero_smul, add_zero, sub_zero, one_smul,
      mul_one, kimAPPMX_succ, kimAPPMX_zero]
  | succ m ih =>
    have hprev : (2 * ((m : ℝ) + 1)) • kimAPPMY J x₀ (m + 1) =
        ((m : ℝ) + 2) • kimAPPMX J x₀ (m + 1) + ((m : ℝ) + 1) • kimAPPMX J x₀ m - x₀ :=
      eq_sub_of_add_eq ih.symm
    have hm3 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
    have hlin : (m + 1 + 2 : ℝ) • (kimAPPMY J x₀ (m + 2) +
          ((m + 1 : ℝ) / (m + 1 + 2 : ℝ)) • (kimAPPMY J x₀ (m + 2) - kimAPPMY J x₀ (m + 1)) -
          ((m + 1 : ℝ) / (m + 1 + 2 : ℝ)) • (kimAPPMY J x₀ (m + 1) - kimAPPMX J x₀ m)) =
        (2 * (m + 1 + 1) : ℝ) • kimAPPMY J x₀ (m + 2) -
          ((2 * ((m : ℝ) + 1)) • kimAPPMY J x₀ (m + 1) - ((m : ℝ) + 1) • kimAPPMX J x₀ m) := by
      rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hm3]; module
    have hxk := kimAPPMX_succ J x₀ (m + 1)
    push_cast at hxk ⊢
    have h1 := congrArg ((m + 1 + 2 : ℝ) • ·) hxk
    rw [hlin, hprev] at h1
    calc (m + 1 + 2 : ℝ) • kimAPPMX J x₀ (m + 1 + 1) + (m + 1 + 1 : ℝ) • kimAPPMX J x₀ (m + 1)
        = ((2 * (m + 1 + 1) : ℝ) • kimAPPMY J x₀ (m + 2) -
            (((m : ℝ) + 2) • kimAPPMX J x₀ (m + 1) + ((m : ℝ) + 1) • kimAPPMX J x₀ m - x₀ -
              ((m : ℝ) + 1) • kimAPPMX J x₀ m)) +
          (m + 1 + 1 : ℝ) • kimAPPMX J x₀ (m + 1) := by rw [h1]
      _ = (2 * (m + 1 + 1) : ℝ) • kimAPPMY J x₀ (m + 1 + 1) + x₀ := by module

/-- Exact equivalence between Kim's Accelerated Proximal Point Method sequence $x_k$ and Lieder's
anchored Halpern iteration $x_{k+1} = \frac{1}{k+2} x_0 + \frac{k+1}{k+2}(2 J(x_k) - x_k)$ with
anchor $x_0$. -/
theorem kimAPPMX_eq_halpernIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : E → E) (x₀ : E) :
    kimAPPMX J x₀ =
      MonotoneOperator.halpernIter (relaxedOp 2 J) x₀ (fun k ↦ 1 / ((k : ℝ) + 2)) x₀ := by
  funext k
  induction k with
  | zero => simp
  | succ m ih =>
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have htel := kimAPPM_telescope J x₀ m
    rw [kimAPPMY_succ] at htel
    have hsolve : ((m : ℝ) + 2) • kimAPPMX J x₀ (m + 1) =
        x₀ + ((m : ℝ) + 1) • ((2 : ℝ) • J (kimAPPMX J x₀ m) - kimAPPMX J x₀ m) := by
      rw [eq_sub_of_add_eq htel]; module
    have hdiv := congrArg (((m : ℝ) + 2)⁻¹ • ·) hsolve
    rw [smul_smul, inv_mul_cancel₀ hm2, one_smul, smul_add, smul_smul] at hdiv
    rw [hdiv, MonotoneOperator.halpernIter_succ, ← ih, relaxedOp_two_apply, one_div]
    congr 2; field_simp [hm2]; ring

end DiscreteMethods

end Papers.arxiv_2406_00852
