module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2409_10884.DataEnabledLQ
public import Papers.arxiv_2409_10884.MatrixAlgebra

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Simplified KKT-Based Direct Data-Driven Inverse Optimal Control

This module formalizes under standard Lean axioms the simplified direct data-driven inverse
optimal control (3DIOC) framework without redundant costate variables for discrete-time linear
time-invariant (LTI) systems (`arXiv:2409.10884`):
1. Null-space uniqueness and Moore–Penrose predictor $K = [K_p \mid K_f]$.
2. Unconstrained forward problem $\mathbf{P}_2$, equivalence with $\mathbf{P}_1$, gradient, and
   simplified model-free KKT conditions.
3. Half-vectorized weight parameter maps, Kronecker–duplication regressor $\tilde{\Phi}$, and
   positive-definite scaling identifiability when $\dim \ker(\tilde{\Phi}) = 1$.
4. Intention protection horizon bound $N < \frac{1}{2m}(m^2 + m + p^2 + p) - \frac{1}{m}$ and
   positive-definite non-identifiability under $\dim \ker(\tilde{\Phi}) \ge 2$.
5. Condition-number LMI inverse problem and KKT-based 3DIOC uniqueness and scaling recovery.

## Source correspondence

Corresponds to `main.tex` (lines 329, 466–586, 912, 1133–1184):
- Remark 2, `\eqref{y-pseudo}`, Remark 3: `ker_hankelPastFutureInput_le_ker_hankelYf`,
  `predictorMatrix`, `predictorKp`, `predictorKf`, `stackInitIO`, `predictedOutput`,
  `predictedOutput_eq_ltiOutput_and_minNorm`, `isSimplifiedLQOptimal_iff_dataEnabledLQOptimal`.
- Problem $\mathbf{P}_2$, Lemma 5 (`\label{skkt}`, `\eqref{skkt-cons}`, `\eqref{skkt-eq}`):
  `simplifiedLQCost`, `simplifiedLQCost_eq_expanded`, `simplifiedHessian`, `simplifiedResidual`,
  `IsSimplifiedLQOptimal`, `hasGradientAt_simplifiedLQCost`,
  `simplifiedResidual_eq_zero_of_optimal`, `isSimplifiedLQOptimal_iff_simplifiedResidual_eq_zero`,
  `existsUnique_simplifiedLQOptimal`, `simplifiedResidual_eq_zero_of_forwardLQOptimal`.
- Theorem 1 (`\label{s-iden_th}`, `\eqref{eq:tilde-phi}`, `\eqref{s-id-cons}`) & Appendix B
  (`\label{thm2-prf}`, `\eqref{fin-s-kkt}`): `weightVech`, `symmQOfParam`, `symmROfParam`,
  `simplifiedPhiY`, `simplifiedPhiU`, `simplifiedPhiMatrix`, `simplifiedPhiMatrix_mulVec`,
  `simplifiedPhiMatrix_mulVec_weightVech`, `finrank_ker_simplifiedPhiMatrix_eq_one_iff_rank`,
  `simplified_identifiability`.
- Corollary 1, Remark 4, line 912: `intention_protection_horizon_iff`,
  `two_le_finrank_ker_simplifiedPhiMatrix_of_horizon_lt`,
  `exists_posDef_nonidentifiable_of_two_le_ker`, `exists_posDef_nonidentifiable_of_horizon_lt`,
  `simulation_horizon_threshold_p3_m2`.
- Problem 3 & Algorithm 1: `blockDiagPair`,
  `IsSimplifiedIOCFeasible`, `IsSimplifiedIOCOptimal`, `kktIOCSolutionSet`,
  `existsUnique_simplifiedIOCOptimal`, `kktIOCSolutionSet_eq_singleton_and_subset`,
  `kktIOCSolutionSet_predictor_subset_scalingInvariantSet`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2409_10884

/-! ### 1. Null-Space Uniqueness and Moore–Penrose Output Predictor -/

/-- Under observability of $(A, C)$ and $T_{\mathrm{ini}} \ge l$, the right null space of
$\mathrm{col}(U_p, Y_p, U_f)$ is contained in the right null space of $Y_f$. -/
theorem ker_hankelPastFutureInput_le_ker_hankelYf {n m p Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C) (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hLag : systemLag A C ≤ Tini) (hLT : Tini + N ≤ T) :
    LinearMap.ker (hankelPastFutureInput Tini N T hLT u_d y_d).mulVecLin ≤
      LinearMap.ker (hankelYf Tini N T hLT y_d).mulVecLin := by
  intro g hg; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hg ⊢
  let y_g : Fin N → Fin p → ℝ := unstackSeq (hankelYf Tini N T hLT y_d *ᵥ g)
  have hoff : offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g = splitStack 0 0 0 y_g := by
    rw [offlineDataMatrix_def, Matrix.fromRows_mulVec, hg, splitStack_def]
    ext (((q | q) | q) | q) <;> simp [y_g]
  have hio := (offlineDataMatrix_mulVec_eq hLT u_d y_d 0 0 0 y_g g).mp hoff
  have hTraj_g : IsLTITrajectory A B C D (Tini + N)
      (concatSeq (0 : Fin Tini → Fin m → ℝ) (0 : Fin N → Fin m → ℝ))
      (concatSeq (0 : Fin Tini → Fin p → ℝ) y_g) :=
    stackIO_mem_ltiBehavior_iff.mp (range_ioHankel_le_ltiBehavior hTraj hLT ⟨g, hio⟩)
  have hIni0 : IsLTITrajectory A B C D Tini 0 0 :=
    ⟨0, fun k ↦ by simpa [ltiOutput_def] using (ltiOutput_smul A B C D 0 0 0 k.1).symm⟩
  have hTraj_zero : IsLTITrajectory A B C D (Tini + N)
      (concatSeq (0 : Fin Tini → Fin m → ℝ) (0 : Fin N → Fin m → ℝ))
      (concatSeq (0 : Fin Tini → Fin p → ℝ) (0 : Fin N → Fin p → ℝ)) := by
    refine ⟨0, fun k ↦ ?_⟩
    have hc0 : concatSeq (0 : Fin Tini → Fin m → ℝ) (0 : Fin N → Fin m → ℝ) = 0 := by
      ext t i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) t <;> simp
    have hy0 : concatSeq (0 : Fin Tini → Fin p → ℝ) (0 : Fin N → Fin p → ℝ) k = 0 := by
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
    rw [hc0, hy0, extendFinSeq_zero]
    simpa [ltiOutput_def] using (ltiOutput_smul A B C D 0 0 0 k.1).symm
  obtain ⟨_, _, huniq⟩ := existsUnique_futureOutput_of_prefix hObs hLag hIni0 0
  have hst := congrArg stackSeq ((huniq y_g hTraj_g).trans (huniq 0 hTraj_zero).symm)
  rw [stackSeq_unstackSeq] at hst; exact hst.trans (by ext q; simp)

/-- Full Moore–Penrose output predictor matrix $K = Y_f \mathrm{col}(U_p, Y_p, U_f)^{\dagger}$. -/
noncomputable def predictorMatrix {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    Matrix (Fin N × Fin p) (((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) ℝ :=
  hankelYf Tini N T hLT y_d * matrixMoorePenrose (hankelPastFutureInput Tini N T hLT u_d y_d)

theorem predictorMatrix_def {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    predictorMatrix Tini N T hLT u_d y_d = hankelYf Tini N T hLT y_d *
      matrixMoorePenrose (hankelPastFutureInput Tini N T hLT u_d y_d) := by rfl

@[simp, grind =] theorem predictorMatrix_apply {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) (r : Fin N × Fin p)
    (c : ((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) :
    predictorMatrix Tini N T hLT u_d y_d r c = (hankelYf Tini N T hLT y_d *
      matrixMoorePenrose (hankelPastFutureInput Tini N T hLT u_d y_d)) r c := by rfl

/-- Past-trajectory block $K_p$ of the Moore–Penrose predictor matrix $K = [K_p \mid K_f]$. -/
noncomputable def predictorKp {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    Matrix (Fin N × Fin p) ((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ℝ :=
  fun r c ↦ predictorMatrix Tini N T hLT u_d y_d r (Sum.inl c)

theorem predictorKp_def {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) : predictorKp Tini N T hLT u_d y_d =
      fun r c ↦ predictorMatrix Tini N T hLT u_d y_d r (Sum.inl c) := by rfl

@[simp, grind =] theorem predictorKp_apply {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) (r : Fin N × Fin p)
    (c : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) :
    predictorKp Tini N T hLT u_d y_d r c =
      predictorMatrix Tini N T hLT u_d y_d r (Sum.inl c) := by rfl

/-- Future-input block $K_f$ of the Moore–Penrose predictor matrix $K = [K_p \mid K_f]$. -/
noncomputable def predictorKf {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ :=
  fun r c ↦ predictorMatrix Tini N T hLT u_d y_d r (Sum.inr c)

theorem predictorKf_def {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) : predictorKf Tini N T hLT u_d y_d =
      fun r c ↦ predictorMatrix Tini N T hLT u_d y_d r (Sum.inr c) := by rfl

@[simp, grind =] theorem predictorKf_apply {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) (r : Fin N × Fin p) (c : Fin N × Fin m) :
    predictorKf Tini N T hLT u_d y_d r c =
      predictorMatrix Tini N T hLT u_d y_d r (Sum.inr c) := by rfl

/-- Stacked initial input-output vector $z_{\mathrm{ini}} = \mathrm{col}(u_{\mathrm{ini}},
y_{\mathrm{ini}})$. -/
def stackInitIO {Tini m p : ℕ} (u_ini : Fin Tini → Fin m → ℝ) (y_ini : Fin Tini → Fin p → ℝ) :
    (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ :=
  Sum.elim (stackSeq u_ini) (stackSeq y_ini)

theorem stackInitIO_def {Tini m p : ℕ} (u_ini : Fin Tini → Fin m → ℝ)
    (y_ini : Fin Tini → Fin p → ℝ) :
    stackInitIO u_ini y_ini = Sum.elim (stackSeq u_ini) (stackSeq y_ini) := by rfl

@[simp, grind =] theorem stackInitIO_inl {Tini m p : ℕ} (u_ini : Fin Tini → Fin m → ℝ)
    (y_ini : Fin Tini → Fin p → ℝ) (q : Fin Tini × Fin m) :
    stackInitIO u_ini y_ini (Sum.inl q) = stackSeq u_ini q := by rfl

@[simp, grind =] theorem stackInitIO_inr {Tini m p : ℕ} (u_ini : Fin Tini → Fin m → ℝ)
    (y_ini : Fin Tini → Fin p → ℝ) (q : Fin Tini × Fin p) :
    stackInitIO u_ini y_ini (Sum.inr q) = stackSeq y_ini q := by rfl

/-- Linear output predictor $y^{\mathrm{es}} = K_p z_{\mathrm{ini}} + K_f u$. -/
def predictedOutput {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : Fin N × Fin p → ℝ :=
  K_p *ᵥ z_ini + K_f *ᵥ u

theorem predictedOutput_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    predictedOutput K_p K_f z_ini u = K_p *ᵥ z_ini + K_f *ᵥ u := by rfl

@[simp, grind =] theorem predictedOutput_apply {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) (q : Fin N × Fin p) :
    predictedOutput K_p K_f z_ini u q = (K_p *ᵥ z_ini) q + (K_f *ᵥ u) q := by rfl

/-- Partitioned action $K \mathrm{col}(z_{\mathrm{ini}}, u) = K_p z_{\mathrm{ini}} + K_f u$. -/
theorem predictorMatrix_mulVec_sumElim {m p Tini N T : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (z_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ) (u : Fin N × Fin m → ℝ) :
    predictorMatrix Tini N T hLT u_d y_d *ᵥ Sum.elim z_ini u =
      predictedOutput (predictorKp Tini N T hLT u_d y_d)
        (predictorKf Tini N T hLT u_d y_d) z_ini u := by
  ext r; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Exact behavioral output prediction and minimum-norm property of the Moore–Penrose weight
vector $g_0 = \mathrm{col}(U_p, Y_p, U_f)^{\dagger} \mathrm{col}(z_{\mathrm{ini}}, u)$. -/
theorem predictedOutput_eq_ltiOutput_and_minNorm {n m p Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C) (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hLag : systemLag A C ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (offlineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {u_ini : Fin Tini → Fin m → ℝ} {y_ini : Fin Tini → Fin p → ℝ}
    (hIni : IsLTITrajectory A B C D Tini u_ini y_ini) (u : Fin N × Fin m → ℝ) :
    let g₀ := matrixMoorePenrose (hankelPastFutureInput Tini N T hLT u_d y_d) *ᵥ
      Sum.elim (stackInitIO u_ini y_ini) u
    let y_es := predictedOutput (predictorKp Tini N T hLT u_d y_d)
      (predictorKf Tini N T hLT u_d y_d) (stackInitIO u_ini y_ini) u
    offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g₀ =
        splitStack u_ini y_ini (unstackSeq u) (unstackSeq y_es) ∧
      IsLTITrajectory A B C D (Tini + N) (concatSeq u_ini (unstackSeq u))
        (concatSeq y_ini (unstackSeq y_es)) ∧
      ∀ (g : Fin (T - (Tini + N) + 1) → ℝ) (y' : Fin N → Fin p → ℝ),
        offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g =
            splitStack u_ini y_ini (unstackSeq u) y' →
          y' = unstackSeq y_es ∧ ‖WithLp.toLp 2 g₀‖ ≤ ‖WithLp.toLp 2 g‖ := by
  intro g₀ y_es
  have hLagSum : systemLag A C ≤ Tini + N := le_trans hLag (Nat.le_add_right Tini N)
  obtain ⟨y_true, hy_true, hy_uniq⟩ :=
    existsUnique_futureOutput_of_prefix hObs hLag hIni (unstackSeq u)
  obtain ⟨g₁, hg₁⟩ := (offlineDataMatrix_representation_iff hObs hTraj hLagSum hLT hPE
    u_ini y_ini (unstackSeq u) y_true).mpr hy_true
  let b := Sum.elim (stackInitIO u_ini y_ini) u
  have hb_g₁ : hankelPastFutureInput Tini N T hLT u_d y_d *ᵥ g₁ = b := by
    ext r; have hr := congrFun hg₁ (Sum.inl r)
    rw [offlineDataMatrix_def, Matrix.fromRows_mulVec, Sum.elim_inl] at hr
    rw [hr, splitStack_def, Sum.elim_inl, stackSeq_unstackSeq, ← stackInitIO_def]
  have hb_g₀ : hankelPastFutureInput Tini N T hLT u_d y_d *ᵥ g₀ = b :=
    mulVec_matrixMoorePenrose_of_mem_range ⟨g₁, hb_g₁⟩
  have hy_g₀ : hankelYf Tini N T hLT y_d *ᵥ g₀ = y_es := by
    dsimp only [y_es, g₀, b]
    rw [← predictorMatrix_mulVec_sumElim hLT u_d y_d _ u, predictorMatrix_def,
      Matrix.mulVec_mulVec]
  have hoff_g₀ : offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g₀ =
      splitStack u_ini y_ini (unstackSeq u) (unstackSeq y_es) := by
    rw [offlineDataMatrix_def, Matrix.fromRows_mulVec, hb_g₀, hy_g₀, splitStack_def,
      stackSeq_unstackSeq, stackSeq_unstackSeq, ← stackInitIO_def]
  have hTraj_es := (offlineDataMatrix_representation_iff hObs hTraj hLagSum hLT hPE
    u_ini y_ini (unstackSeq u) (unstackSeq y_es)).mp ⟨g₀, hoff_g₀⟩
  refine ⟨hoff_g₀, hTraj_es, fun g y' hg ↦ ?_⟩
  have hTraj_y' := (offlineDataMatrix_representation_iff hObs hTraj hLagSum hLT hPE
    u_ini y_ini (unstackSeq u) y').mp ⟨g, hg⟩
  have hb_g : hankelPastFutureInput Tini N T hLT u_d y_d *ᵥ g = b := by
    ext r; have hr := congrFun hg (Sum.inl r)
    rw [offlineDataMatrix_def, Matrix.fromRows_mulVec, Sum.elim_inl] at hr
    rw [hr, splitStack_def, Sum.elim_inl, stackSeq_unstackSeq, ← stackInitIO_def]
  exact ⟨(hy_uniq y' hTraj_y').trans (hy_uniq (unstackSeq y_es) hTraj_es).symm,
    norm_toLp_matrixMoorePenrose_mulVec_le hb_g⟩

/-! ### 2. Unconstrained Forward LQ Control and Simplified Model-Free KKT -/

/-- Unconstrained finite-horizon LQ cost $J(u) = (K_p z_{\mathrm{ini}} + K_f u)^T \mathcal{Q}
(K_p z_{\mathrm{ini}} + K_f u) + u^T \mathcal{R} u$. -/
def simplifiedLQCost {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : ℝ :=
  dotProduct (predictedOutput K_p K_f z_ini u)
      (blockDiagWeight N Q *ᵥ predictedOutput K_p K_f z_ini u) +
    dotProduct u (blockDiagWeight N R *ᵥ u)

theorem simplifiedLQCost_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    simplifiedLQCost Q R K_p K_f z_ini u = dotProduct (predictedOutput K_p K_f z_ini u)
      (blockDiagWeight N Q *ᵥ predictedOutput K_p K_f z_ini u) +
      dotProduct u (blockDiagWeight N R *ᵥ u) := by rfl

theorem simplifiedLQCost_eq_dataEnabledLQCost {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    simplifiedLQCost Q R K_p K_f z_ini u =
      dataEnabledLQCost Q R u (predictedOutput K_p K_f z_ini u) := by
  rw [simplifiedLQCost_def, dataEnabledLQCost_def]

private lemma dotProduct_mulVec_quad {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix β α ℝ) (M : Matrix β β ℝ) (B : Matrix β γ ℝ) (x : α → ℝ) (y : γ → ℝ) :
    dotProduct (A *ᵥ x) (M *ᵥ (B *ᵥ y)) = dotProduct x ((Aᵀ * M * B) *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]

/-- Expanded quadratic-linear-constant form of $J(u)$ for symmetric output weight $Q$. -/
theorem simplifiedLQCost_eq_expanded {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsSymm) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    simplifiedLQCost Q R K_p K_f z_ini u =
      dotProduct z_ini ((K_pᵀ * blockDiagWeight N Q * K_p) *ᵥ z_ini) +
        2 * dotProduct z_ini ((K_pᵀ * blockDiagWeight N Q * K_f) *ᵥ u) +
        dotProduct u ((K_fᵀ * blockDiagWeight N Q * K_f + blockDiagWeight N R) *ᵥ u) := by
  rw [simplifiedLQCost_def, predictedOutput_def]
  simp only [Matrix.mulVec_add, Matrix.add_mulVec, dotProduct_add, add_dotProduct,
    dotProduct_mulVec_quad]
  have huz : dotProduct u ((K_fᵀ * blockDiagWeight N Q * K_p) *ᵥ z_ini) =
      dotProduct z_ini ((K_pᵀ * blockDiagWeight N Q * K_f) *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_blockDiagWeight N hQ).eq,
      Matrix.mul_assoc, dotProduct_comm]
  rw [huz]; ring

/-- Reduced Hessian matrix $K_f^T \mathcal{Q} K_f + \mathcal{R}$ of the unconstrained LQ cost. -/
def simplifiedHessian {N m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  K_fᵀ * blockDiagWeight N Q * K_f + blockDiagWeight N R

theorem simplifiedHessian_def {N m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) :
    simplifiedHessian Q R K_f = K_fᵀ * blockDiagWeight N Q * K_f + blockDiagWeight N R := by rfl

@[simp, grind =] theorem simplifiedHessian_apply {N m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (r c : Fin N × Fin m) :
    simplifiedHessian Q R K_f r c =
      (K_fᵀ * blockDiagWeight N Q * K_f + blockDiagWeight N R) r c := by rfl

theorem isSymm_simplifiedHessian {N m p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) : (simplifiedHessian Q R K_f).IsSymm := by
  rw [simplifiedHessian_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_blockDiagWeight N hQ).eq,
    (isSymm_blockDiagWeight N hR).eq, Matrix.mul_assoc]

theorem posSemidef_simplifiedHessian {N m p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) :
    (simplifiedHessian Q R K_f).PosSemidef := by
  rw [simplifiedHessian_def]
  have h1 : (K_fᵀ * blockDiagWeight N Q * K_f).PosSemidef := by
    simpa using (posSemidef_blockDiagWeight N hQ).conjTranspose_mul_mul_same K_f
  exact h1.add (posSemidef_blockDiagWeight N hR)

/-- Positive definiteness of `simplifiedHessian` when $Q \succeq 0$ and $R \succ 0$. -/
theorem posDef_simplifiedHessian {N m p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) : (simplifiedHessian Q R K_f).PosDef := by
  rw [simplifiedHessian_def]
  have h1 : (K_fᵀ * blockDiagWeight N Q * K_f).PosSemidef := by
    simpa using (posSemidef_blockDiagWeight N hQ).conjTranspose_mul_mul_same K_f
  exact Matrix.PosDef.posSemidef_add h1 (posDef_blockDiagWeight N hR)

/-- Simplified KKT stationarity residual
$(K_f^T \mathcal{Q} K_f + \mathcal{R}) u + K_f^T \mathcal{Q}^T K_p z_{\mathrm{ini}}$. -/
def simplifiedResidual {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : Fin N × Fin m → ℝ :=
  simplifiedHessian Q R K_f *ᵥ u + (K_fᵀ * (blockDiagWeight N Q)ᵀ * K_p) *ᵥ z_ini

theorem simplifiedResidual_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : simplifiedResidual Q R K_p K_f z_ini u =
      simplifiedHessian Q R K_f *ᵥ u + (K_fᵀ * (blockDiagWeight N Q)ᵀ * K_p) *ᵥ z_ini := by rfl

@[simp, grind =] theorem simplifiedResidual_apply {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) (q : Fin N × Fin m) :
    simplifiedResidual Q R K_p K_f z_ini u q = (simplifiedHessian Q R K_f *ᵥ u) q +
      ((K_fᵀ * (blockDiagWeight N Q)ᵀ * K_p) *ᵥ z_ini) q := by rfl

theorem simplifiedResidual_of_isSymm {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsSymm) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    simplifiedResidual Q R K_p K_f z_ini u = blockDiagWeight N R *ᵥ u +
      K_fᵀ *ᵥ (blockDiagWeight N Q *ᵥ predictedOutput K_p K_f z_ini u) := by
  rw [simplifiedResidual_def, simplifiedHessian_def, (isSymm_blockDiagWeight N hQ).eq,
    predictedOutput_def, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]; abel

private theorem simplifiedLQCost_add {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u δ : Fin N × Fin m → ℝ) :
    simplifiedLQCost Q R K_p K_f z_ini (u + δ) - simplifiedLQCost Q R K_p K_f z_ini u =
      dotProduct ((2 : ℝ) • simplifiedResidual Q R K_p K_f z_ini u) δ +
        dotProduct δ (simplifiedHessian Q R K_f *ᵥ δ) := by
  rw [simplifiedLQCost_eq_expanded hQ R K_p K_f z_ini (u + δ),
    simplifiedLQCost_eq_expanded hQ R K_p K_f z_ini u, ← simplifiedHessian_def]
  have hlin : dotProduct z_ini ((K_pᵀ * blockDiagWeight N Q * K_f) *ᵥ δ) =
      dotProduct ((K_fᵀ * (blockDiagWeight N Q)ᵀ * K_p) *ᵥ z_ini) δ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, dotProduct_comm]
  have hq2 : dotProduct u (simplifiedHessian Q R K_f *ᵥ δ) =
      dotProduct (simplifiedHessian Q R K_f *ᵥ u) δ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_simplifiedHessian hQ hR K_f).eq]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, simplifiedResidual_def,
    smul_add, smul_dotProduct, smul_eq_mul]
  rw [hlin, dotProduct_comm δ (simplifiedHessian Q R K_f *ᵥ u), hq2]; ring

/-- Global optimality predicate for the unconstrained forward LQ control cost. -/
def IsSimplifiedLQOptimal {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_star : Fin N × Fin m → ℝ) : Prop :=
  ∀ u, simplifiedLQCost Q R K_p K_f z_ini u_star ≤ simplifiedLQCost Q R K_p K_f z_ini u

theorem isSimplifiedLQOptimal_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_star : Fin N × Fin m → ℝ) :
    IsSimplifiedLQOptimal Q R K_p K_f z_ini u_star =
      (∀ u, simplifiedLQCost Q R K_p K_f z_ini u_star ≤
        simplifiedLQCost Q R K_p K_f z_ini u) := by rfl

@[simp, grind =] theorem isSimplifiedLQOptimal_iff {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_star : Fin N × Fin m → ℝ} :
    IsSimplifiedLQOptimal Q R K_p K_f z_ini u_star ↔
      ∀ u, simplifiedLQCost Q R K_p K_f z_ini u_star ≤ simplifiedLQCost Q R K_p K_f z_ini u := by
  rfl

/-- Equivalence between unconstrained predictor-based LQ optimality and constrained data-enabled
LQ optimality under exact persistently exciting offline data. -/
theorem isSimplifiedLQOptimal_iff_dataEnabledLQOptimal {n m p Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C) (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hLag : systemLag A C ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (offlineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {u_ini : Fin Tini → Fin m → ℝ} {y_ini : Fin Tini → Fin p → ℝ}
    (hIni : IsLTITrajectory A B C D Tini u_ini y_ini)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (u_star : Fin N × Fin m → ℝ) :
    IsSimplifiedLQOptimal Q R (predictorKp Tini N T hLT u_d y_d)
        (predictorKf Tini N T hLT u_d y_d) (stackInitIO u_ini y_ini) u_star ↔
      ∃ g_star y_star, IsDataEnabledLQOptimal hLT u_d y_d Q R
        (stackSeq u_ini) (stackSeq y_ini) g_star u_star y_star := by
  let K_p := predictorKp Tini N T hLT u_d y_d
  let K_f := predictorKf Tini N T hLT u_d y_d
  let z_ini := stackInitIO u_ini y_ini
  constructor
  · intro hOpt
    obtain ⟨hoff_star, _, _⟩ :=
      predictedOutput_eq_ltiOutput_and_minNorm hObs hTraj hLag hLT hPE hIni u_star
    refine ⟨matrixMoorePenrose (hankelPastFutureInput Tini N T hLT u_d y_d) *ᵥ
        Sum.elim z_ini u_star, predictedOutput K_p K_f z_ini u_star, ?_⟩
    rw [isDataEnabledLQOptimal_def]
    refine ⟨by simpa [unstackSeq_stackSeq] using hoff_star, fun g' u' y' hg' ↦ ?_⟩
    obtain ⟨_, _, huniq'⟩ :=
      predictedOutput_eq_ltiOutput_and_minNorm hObs hTraj hLag hLT hPE hIni u'
    have hy' := (huniq' g' (unstackSeq y') (by simpa [unstackSeq_stackSeq] using hg')).1
    have hy'_eq : y' = predictedOutput K_p K_f z_ini u' := by
      rw [← stackSeq_unstackSeq y', hy', stackSeq_unstackSeq]
    rw [hy'_eq, ← simplifiedLQCost_eq_dataEnabledLQCost, ← simplifiedLQCost_eq_dataEnabledLQCost]
    exact hOpt u'
  · rintro ⟨g_star, y_star, hDE⟩; rw [isDataEnabledLQOptimal_def] at hDE
    obtain ⟨_, _, huniq_star⟩ :=
      predictedOutput_eq_ltiOutput_and_minNorm hObs hTraj hLag hLT hPE hIni u_star
    have hy_un :=
      (huniq_star g_star (unstackSeq y_star) (by simpa [unstackSeq_stackSeq] using hDE.1)).1
    have hy_star : y_star = predictedOutput K_p K_f z_ini u_star := by
      rw [← stackSeq_unstackSeq y_star, hy_un, stackSeq_unstackSeq]
    intro u
    obtain ⟨hoff_u, _, _⟩ :=
      predictedOutput_eq_ltiOutput_and_minNorm hObs hTraj hLag hLT hPE hIni u
    have hle := hDE.2
      (matrixMoorePenrose (hankelPastFutureInput Tini N T hLT u_d y_d) *ᵥ Sum.elim z_ini u)
      u (predictedOutput K_p K_f z_ini u) (by simpa [unstackSeq_stackSeq] using hoff_u)
    rwa [hy_star, ← simplifiedLQCost_eq_dataEnabledLQCost,
      ← simplifiedLQCost_eq_dataEnabledLQCost] at hle

/-- Euclidean gradient identity $\nabla_u J(u) = 2 (K_f^T \mathcal{Q} K_f + \mathcal{R}) u +
2 K_f^T \mathcal{Q}^T K_p z_{\mathrm{ini}}$ for symmetric $Q, R$. -/
theorem hasGradientAt_simplifiedLQCost {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    HasGradientAt
      (fun v : EuclideanSpace ℝ (Fin N × Fin m) ↦ simplifiedLQCost Q R K_p K_f z_ini v.ofLp)
      (WithLp.toLp 2 ((2 : ℝ) • simplifiedResidual Q R K_p K_f z_ini u.ofLp)) u := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  let L := (simplifiedHessian Q R K_f).toEuclideanLin.toContinuousLinearMap
  have hrem : (fun h : EuclideanSpace ℝ (Fin N × Fin m) ↦
      simplifiedLQCost Q R K_p K_f z_ini (u + h).ofLp -
        simplifiedLQCost Q R K_p K_f z_ini u.ofLp -
        ⟪WithLp.toLp 2 ((2 : ℝ) • simplifiedResidual Q R K_p K_f z_ini u.ofLp), h⟫_ℝ) =
      fun h ↦ ⟪h, L h⟫_ℝ := by
    ext h
    change simplifiedLQCost Q R K_p K_f z_ini (u.ofLp + h.ofLp) - _ - _ = _
    rw [simplifiedLQCost_add hQ hR K_p K_f z_ini u.ofLp h.ofLp]
    simp only [L, LinearMap.coe_toContinuousLinearMap', EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
    change _ - _ = dotProduct h.ofLp (simplifiedHessian Q R K_f *ᵥ h.ofLp); ring
  rw [hrem, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin N × Fin m))
    (div_pos hc (by positivity : 0 < ‖L‖ + 1))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have h1 : ‖⟪h, L h⟫_ℝ‖ ≤ ‖h‖ * (‖L‖ * ‖h‖) :=
    (norm_inner_le_norm h (L h)).trans (mul_le_mul_of_nonneg_left (L.le_opNorm h) (norm_nonneg h))
  have h2 : ‖L‖ * ‖h‖ ≤ c := by
    have hlt := ((lt_div_iff₀ (by positivity : 0 < ‖L‖ + 1)).mp hh).le
    nlinarith [norm_nonneg h, norm_nonneg L]
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg h)).trans_eq (mul_comm _ _))

/-- Simplified model-free KKT necessity: any global minimizer $u^*$ of the unconstrained LQ cost
under symmetric $Q, R$ satisfies `simplifiedResidual Q R K_p K_f z_ini u_star = 0`. -/
theorem simplifiedResidual_eq_zero_of_optimal {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_star : Fin N × Fin m → ℝ}
    (hOpt : IsSimplifiedLQOptimal Q R K_p K_f z_ini u_star) :
    simplifiedResidual Q R K_p K_f z_ini u_star = 0 := by
  have h0_all := hOpt; rw [isSimplifiedLQOptimal_iff] at h0_all
  set r := simplifiedResidual Q R K_p K_f z_ini u_star
  set c := dotProduct r (simplifiedHessian Q R K_f *ᵥ r)
  have hineq : ∀ t : ℝ, 0 ≤ -2 * t * dotProduct r r + t ^ 2 * c := fun t ↦ by
    have h0 := sub_nonneg.mpr (h0_all (u_star + (-t) • r))
    rw [simplifiedLQCost_add hQ hR K_p K_f z_ini u_star ((-t) • r)] at h0
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h0; nlinarith
  refine dotProduct_self_eq_zero.mp (by_contra fun hne ↦ ?_)
  have hpos : 0 < dotProduct r r :=
    lt_of_le_of_ne (Finset.sum_nonneg fun q _ ↦ mul_self_nonneg (r q)) (Ne.symm hne)
  let t₀ : ℝ := dotProduct r r / (|c| + 1)
  have ht₀ : 0 < t₀ := div_pos hpos (by positivity)
  have h1 : t₀ * c ≤ t₀ * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) ht₀.le
  have h2 : t₀ * (|c| + 1) = dotProduct r r := div_mul_cancel₀ _ (by positivity)
  nlinarith [hineq t₀]

/-- Necessary and sufficient optimality characterization for the unconstrained LQ cost under
$Q \succeq 0$ and $R \succeq 0$. -/
theorem isSimplifiedLQOptimal_iff_simplifiedResidual_eq_zero {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_star : Fin N × Fin m → ℝ) :
    IsSimplifiedLQOptimal Q R K_p K_f z_ini u_star ↔
      simplifiedResidual Q R K_p K_f z_ini u_star = 0 := by
  have hQs := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have hRs := Matrix.isHermitian_iff_isSymm.mp hR.1
  refine ⟨simplifiedResidual_eq_zero_of_optimal hQs hRs, fun hRes ↦ ?_⟩
  rw [isSimplifiedLQOptimal_iff]; intro u
  have hadd := simplifiedLQCost_add hQs hRs K_p K_f z_ini u_star (u - u_star)
  rw [add_sub_cancel, hRes, smul_zero, zero_dotProduct, zero_add] at hadd
  have hnn := (posSemidef_simplifiedHessian hQ hR K_f).dotProduct_mulVec_nonneg (u - u_star)
  simp only [star_trivial] at hnn; linarith

/-- Closed-form characterization of the unique global minimizer
$u^* = -(K_f^T \mathcal{Q} K_f + \mathcal{R})^{-1} K_f^T \mathcal{Q} K_p z_{\mathrm{ini}}$. -/
theorem isSimplifiedLQOptimal_iff_eq_neg_inv_mulVec {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_star : Fin N × Fin m → ℝ) :
    IsSimplifiedLQOptimal Q R K_p K_f z_ini u_star ↔ u_star =
      -((simplifiedHessian Q R K_f)⁻¹ *ᵥ ((K_fᵀ * blockDiagWeight N Q * K_p) *ᵥ z_ini)) := by
  let _hInv : Invertible (simplifiedHessian Q R K_f) :=
    (posDef_simplifiedHessian hQ hR K_f).isUnit.invertible
  rw [isSimplifiedLQOptimal_iff_simplifiedResidual_eq_zero hQ hR.posSemidef,
    simplifiedResidual_def,
    (isSymm_blockDiagWeight N (Matrix.isHermitian_iff_isSymm.mp hQ.1)).eq]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hmul := congrArg ((simplifiedHessian Q R K_f)⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left h0)
    rwa [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hmul
  · rintro rfl; simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec]

/-- Existence and uniqueness of the optimal control input for the unconstrained LQ cost when
$Q \succeq 0$ and $R \succ 0$. -/
theorem existsUnique_simplifiedLQOptimal {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) :
    ∃! u_star : Fin N × Fin m → ℝ, IsSimplifiedLQOptimal Q R K_p K_f z_ini u_star :=
  ⟨-((simplifiedHessian Q R K_f)⁻¹ *ᵥ ((K_fᵀ * blockDiagWeight N Q * K_p) *ᵥ z_ini)),
    (isSimplifiedLQOptimal_iff_eq_neg_inv_mulVec hQ hR K_p K_f z_ini _).mpr rfl,
    fun u' hu' ↦ (isSimplifiedLQOptimal_iff_eq_neg_inv_mulVec hQ hR K_p K_f z_ini u').mp hu'⟩

/-- Any optimal trajectory $(u^o, y^o)$ of the model-based forward LQ cost split at
$T_{\mathrm{ini}} \ge l$ satisfies the simplified model-free KKT equation. -/
theorem simplifiedResidual_eq_zero_of_forwardLQOptimal {n m p Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C) (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hLag : systemLag A C ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (offlineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) {x_bar : Fin n → ℝ}
    {u_o : Fin (Tini + N) → Fin m → ℝ} {y_o : Fin (Tini + N) → Fin p → ℝ}
    (hOpt : IsForwardLQOptimal A B C D Q R x_bar u_o y_o) :
    simplifiedResidual Q R (predictorKp Tini N T hLT u_d y_d)
      (predictorKf Tini N T hLT u_d y_d) (stackInitIO (prefixSeq u_o) (prefixSeq y_o))
      (stackSeq (suffixSeq u_o)) = 0 := by
  have hOpt' := hOpt; rw [isForwardLQOptimal_def] at hOpt'
  have hIni : IsLTITrajectory A B C D Tini (prefixSeq u_o) (prefixSeq y_o) := ⟨x_bar, fun t ↦ by
    rw [prefixSeq_def]; dsimp only; rw [hOpt'.1 (Fin.castAdd N t), Fin.val_castAdd]
    refine ltiOutput_congr fun s hs ↦ ?_
    have hsT : s < Tini := lt_of_le_of_lt hs t.isLt
    rw [extendFinSeq_of_lt _ (by omega), extendFinSeq_of_lt _ hsT, prefixSeq_def]; rfl⟩
  obtain ⟨g_star, hg_star⟩ :=
    dataEnabledLQOptimal_of_forwardLQOptimal hObs hTraj hLag hLT hPE hOpt
  exact simplifiedResidual_eq_zero_of_optimal hQ hR
    ((isSimplifiedLQOptimal_iff_dataEnabledLQOptimal hObs hTraj hLag hLT hPE hIni Q R
      (stackSeq (suffixSeq u_o))).mpr ⟨g_star, stackSeq (suffixSeq y_o), hg_star⟩)

/-! ### 3. Kronecker–Duplication Contraction and Identifiability -/

/-- Stacked half-vectorization $\theta = \mathrm{col}(\mathrm{vech}(Q), \mathrm{vech}(R))$. -/
def weightVech {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ :=
  Sum.elim (matVech Q) (matVech R)

theorem weightVech_def {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    weightVech Q R = Sum.elim (matVech Q) (matVech R) := by rfl

@[simp, grind =] theorem weightVech_inl {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (ij : TauCeti.upperTriangle p) :
    weightVech Q R (Sum.inl ij) = matVech Q ij := by rfl

@[simp, grind =] theorem weightVech_inr {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (ij : TauCeti.upperTriangle m) :
    weightVech Q R (Sum.inr ij) = matVech R ij := by rfl

/-- Reconstruction of symmetric output weight $Q \in \mathbb{R}^{p \times p}$ from $\theta$. -/
def symmQOfParam {p m : ℕ} (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    Matrix (Fin p) (Fin p) ℝ := symmOfVech (θ ∘ Sum.inl)

theorem symmQOfParam_def {p m : ℕ} (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    symmQOfParam θ = symmOfVech (θ ∘ Sum.inl) := by rfl

@[simp, grind =] theorem symmQOfParam_apply {p m : ℕ}
    (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) (i j : Fin p) :
    symmQOfParam θ i j = symmOfVech (θ ∘ Sum.inl) i j := by rfl

/-- Reconstruction of the symmetric input weight $R \in \mathbb{R}^{m \times m}$ from $\theta$. -/
def symmROfParam {p m : ℕ} (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := symmOfVech (θ ∘ Sum.inr)

theorem symmROfParam_def {p m : ℕ} (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    symmROfParam θ = symmOfVech (θ ∘ Sum.inr) := by rfl

@[simp, grind =] theorem symmROfParam_apply {p m : ℕ}
    (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) (i j : Fin m) :
    symmROfParam θ i j = symmOfVech (θ ∘ Sum.inr) i j := by rfl

@[simp] theorem isSymm_symmQOfParam {p m : ℕ}
    (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) : (symmQOfParam θ).IsSymm := by
  rw [symmQOfParam_def]; exact isSymm_symmOfVech _

@[simp] theorem isSymm_symmROfParam {p m : ℕ}
    (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) : (symmROfParam θ).IsSymm := by
  rw [symmROfParam_def]; exact isSymm_symmOfVech _

@[simp, grind =] theorem weightVech_symmQOfParam_symmROfParam {p m : ℕ}
    (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    weightVech (symmQOfParam θ) (symmROfParam θ) = θ := by
  ext (ij | ij)
  · exact congrFun (matVech_symmOfVech (θ ∘ Sum.inl)) ij
  · exact congrFun (matVech_symmOfVech (θ ∘ Sum.inr)) ij

@[simp] theorem symmQOfParam_weightVech {p m : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsSymm)
    (R : Matrix (Fin m) (Fin m) ℝ) : symmQOfParam (weightVech Q R) = Q := by
  rw [symmQOfParam_def, weightVech_def]; exact symmOfVech_matVech hQ

@[simp] theorem symmROfParam_weightVech {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsSymm) : symmROfParam (weightVech Q R) = R := by
  rw [symmROfParam_def, weightVech_def]; exact symmOfVech_matVech hR

@[simp] theorem weightVech_add {p m : ℕ} (Q₁ Q₂ : Matrix (Fin p) (Fin p) ℝ)
    (R₁ R₂ : Matrix (Fin m) (Fin m) ℝ) :
    weightVech (Q₁ + Q₂) (R₁ + R₂) = weightVech Q₁ R₁ + weightVech Q₂ R₂ := by
  ext (ij | ij) <;> rfl

@[simp] theorem weightVech_smul {p m : ℕ} (a : ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : weightVech (a • Q) (a • R) = a • weightVech Q R := by
  ext (ij | ij) <;> rfl

@[simp] theorem symmQOfParam_add {p m : ℕ}
    (θ₁ θ₂ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    symmQOfParam (θ₁ + θ₂) = symmQOfParam θ₁ + symmQOfParam θ₂ := by
  ext i j; simp [symmQOfParam_apply, symmOfVech_apply]; split_ifs <;> rfl

@[simp] theorem symmQOfParam_smul {p m : ℕ} (a : ℝ)
    (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    symmQOfParam (a • θ) = a • symmQOfParam θ := by
  ext i j; simp [symmQOfParam_apply, symmOfVech_apply]

@[simp] theorem symmROfParam_add {p m : ℕ}
    (θ₁ θ₂ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    symmROfParam (θ₁ + θ₂) = symmROfParam θ₁ + symmROfParam θ₂ := by
  ext i j; simp [symmROfParam_apply, symmOfVech_apply]; split_ifs <;> rfl

@[simp] theorem symmROfParam_smul {p m : ℕ} (a : ℝ)
    (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    symmROfParam (a • θ) = a • symmROfParam θ := by
  ext i j; simp [symmROfParam_apply, symmOfVech_apply]

/-- Output Kronecker regressor matrix $\Phi_y = \sum_{i=0}^{N-1} (\tilde{y}^{\mathrm{es}}_i)^T
\otimes K_{f, i}^T$. -/
def simplifiedPhiY {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : Matrix (Fin N × Fin m) (Fin p × Fin p) ℝ :=
  ∑ i : Fin N, rowVecKronecker (unstackSeq (predictedOutput K_p K_f z_ini u) i)
    (Matrix.of fun r j ↦ K_f (i, j) r)

theorem simplifiedPhiY_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : simplifiedPhiY K_p K_f z_ini u =
      ∑ i : Fin N, rowVecKronecker (unstackSeq (predictedOutput K_p K_f z_ini u) i)
        (Matrix.of fun r j ↦ K_f (i, j) r) := by rfl

@[simp, grind =] theorem simplifiedPhiY_apply {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) (r : Fin N × Fin m) (ij : Fin p × Fin p) :
    simplifiedPhiY K_p K_f z_ini u r ij =
      ∑ i : Fin N, predictedOutput K_p K_f z_ini u (i, ij.1) * K_f (i, ij.2) r := by
  simp only [simplifiedPhiY_def, Matrix.sum_apply, rowVecKronecker_apply, unstackSeq_apply,
    Matrix.of_apply]

/-- Input Kronecker regressor $\Phi_u = \sum_{i=0}^{N-1} \tilde{u}_i^T \otimes I_{mN, i}$. -/
def simplifiedPhiU {N m : ℕ} (u : Fin N × Fin m → ℝ) : Matrix (Fin N × Fin m) (Fin m × Fin m) ℝ :=
  ∑ i : Fin N, rowVecKronecker (unstackSeq u i) (Matrix.of fun r j ↦ if r = (i, j) then 1 else 0)

theorem simplifiedPhiU_def {N m : ℕ} (u : Fin N × Fin m → ℝ) : simplifiedPhiU u =
    ∑ i : Fin N, rowVecKronecker (unstackSeq u i)
      (Matrix.of fun r j ↦ if r = (i, j) then 1 else 0) := by rfl

@[simp, grind =] theorem simplifiedPhiU_apply {N m : ℕ} (u : Fin N × Fin m → ℝ)
    (r : Fin N × Fin m) (ij : Fin m × Fin m) :
    simplifiedPhiU u r ij = if r.2 = ij.2 then u (r.1, ij.1) else 0 := by
  rcases r with ⟨t, k⟩
  simp only [simplifiedPhiU_def, Matrix.sum_apply, rowVecKronecker_apply, unstackSeq_apply,
    Matrix.of_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single t]
  · by_cases hk : k = ij.2 <;> simp [hk]
  · intro i _ hi; have hne : ¬ (t = i ∧ k = ij.2) := fun hc ↦ hi hc.1.symm; simp [hne]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ t))

/-- Reduced simplified regressor matrix $\tilde{\Phi} = [\Phi_y D_p \mid \Phi_u D_m]$. -/
def simplifiedPhiMatrix {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    Matrix (Fin N × Fin m) (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) ℝ :=
  Matrix.fromCols (simplifiedPhiY K_p K_f z_ini u * duplicationMatrix p)
    (simplifiedPhiU u * duplicationMatrix m)

theorem simplifiedPhiMatrix_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : simplifiedPhiMatrix K_p K_f z_ini u =
      Matrix.fromCols (simplifiedPhiY K_p K_f z_ini u * duplicationMatrix p)
        (simplifiedPhiU u * duplicationMatrix m) := by rfl

@[simp, grind =] theorem simplifiedPhiMatrix_inl {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ)
    (r : Fin N × Fin m) (ij : TauCeti.upperTriangle p) :
    simplifiedPhiMatrix K_p K_f z_ini u r (Sum.inl ij) =
      (simplifiedPhiY K_p K_f z_ini u * duplicationMatrix p) r ij := by rfl

@[simp, grind =] theorem simplifiedPhiMatrix_inr {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ)
    (r : Fin N × Fin m) (ij : TauCeti.upperTriangle m) :
    simplifiedPhiMatrix K_p K_f z_ini u r (Sum.inr ij) =
      (simplifiedPhiU u * duplicationMatrix m) r ij := by rfl

private theorem simplifiedPhiY_mulVec_matVec {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    simplifiedPhiY K_p K_f z_ini u *ᵥ matVec Q =
      K_fᵀ *ᵥ (blockDiagWeight N Q *ᵥ predictedOutput K_p K_f z_ini u) := by
  rw [simplifiedPhiY_def, sum_rowVecKronecker_mulVec_matVec]; ext r
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, blockDiagWeight_apply, unstackSeq_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hsum : ∀ x : Fin N,
      (∑ y : Fin p, (if i = x then Q j y else 0) * predictedOutput K_p K_f z_ini u (x, y)) =
        if i = x then ∑ y : Fin p, Q j y * predictedOutput K_p K_f z_ini u (x, y) else 0 := by
    intro x; split_ifs <;> simp
  simp_rw [hsum]; simp

private theorem simplifiedPhiU_mulVec_matVec {N m : ℕ} (u : Fin N × Fin m → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : simplifiedPhiU u *ᵥ matVec R = blockDiagWeight N R *ᵥ u := by
  ext ⟨t, k⟩
  simp only [Matrix.mulVec, dotProduct, simplifiedPhiU_apply, matVec_apply,
    Fintype.sum_prod_type, blockDiagWeight_apply]
  have h1 : ∀ j₁ : Fin m, (∑ j₂ : Fin m, (if k = j₂ then u (t, j₁) else 0) * R j₂ j₁) =
      R k j₁ * u (t, j₁) := fun j₁ ↦ by
    rw [Finset.sum_eq_single k]; · simp [mul_comm]
    · intro j₂ _ hj₂; simp [Ne.symm hj₂]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ k))
  have h2 : ∀ x : Fin N, (∑ y : Fin m, (if t = x then R k y else 0) * u (x, y)) =
      if t = x then ∑ y : Fin m, R k y * u (x, y) else 0 := fun x ↦ by split_ifs <;> simp
  simp_rw [h1, h2]; simp

/-- Exact regressor contraction identity $\tilde{\Phi} \theta = \mathrm{simplifiedResidual}
(Q(\theta), R(\theta))$ for every parameter vector $\theta$. -/
theorem simplifiedPhiMatrix_mulVec {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ)
    (θ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    simplifiedPhiMatrix K_p K_f z_ini u *ᵥ θ =
      simplifiedResidual (symmQOfParam θ) (symmROfParam θ) K_p K_f z_ini u := by
  have hθ : θ = Sum.elim (θ ∘ Sum.inl) (θ ∘ Sum.inr) := by ext (x | x) <;> rfl
  conv_lhs => rw [hθ]
  rw [simplifiedPhiMatrix_def, Matrix.fromCols_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, duplicationMatrix_mulVec_eq_matVec_symmOfVech,
    duplicationMatrix_mulVec_eq_matVec_symmOfVech, ← symmQOfParam_def, ← symmROfParam_def,
    ← hθ, simplifiedPhiY_mulVec_matVec, simplifiedPhiU_mulVec_matVec,
    simplifiedResidual_of_isSymm (isSymm_symmQOfParam θ), add_comm]

/-- Contraction identity $\tilde{\Phi}\,\mathrm{col}(\mathrm{vech}(Q), \mathrm{vech}(R)) =
\mathrm{simplifiedResidual}\,Q\,R$ for symmetric weighting matrices $Q, R$. -/
theorem simplifiedPhiMatrix_mulVec_weightVech {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    simplifiedPhiMatrix K_p K_f z_ini u *ᵥ weightVech Q R =
      simplifiedResidual Q R K_p K_f z_ini u := by
  rw [simplifiedPhiMatrix_mulVec, symmQOfParam_weightVech hQ, symmROfParam_weightVech Q hR]

/-- Equivalence between $\dim \ker(\tilde{\Phi}) = 1$ and
$\mathrm{rank}(\tilde{\Phi}) = \frac{1}{2}(p(p+1) + m(m+1)) - 1$ for $0 < m + p$. -/
theorem finrank_ker_simplifiedPhiMatrix_eq_one_iff_rank {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (hmp : 0 < m + p)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    Module.finrank ℝ (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u).mulVecLin) = 1 ↔
      (simplifiedPhiMatrix K_p K_f z_ini u).rank = (p * (p + 1) / 2 + m * (m + 1) / 2) - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (simplifiedPhiMatrix K_p K_f z_ini u).mulVecLin
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_sum, card_upperTriangle_eq,
    card_upperTriangle_eq] at hrn
  have hpos : 1 ≤ p * (p + 1) / 2 + m * (m + 1) / 2 := by
    by_cases hm : 0 < m
    · have : 2 ≤ m * (m + 1) := by nlinarith
      omega
    · have : 2 ≤ p * (p + 1) := by nlinarith [show 0 < p by omega]
      omega
  set dp := p * (p + 1) / 2; set dm := m * (m + 1) / 2; omega

private lemma pos_diag_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) (i : Fin k) : 0 < M i i := by
  let e : Fin k → ℝ := fun j ↦ if j = i then 1 else 0
  have hne : e ≠ 0 := fun h ↦ by have h0 := congrFun h i; simp [e] at h0
  simpa [e, Matrix.mulVec, dotProduct] using hM.dotProduct_mulVec_pos hne

/-- Scaling identifiability of positive-definite weighting matrices $(Q, R)$ from the simplified
model-free KKT equation when $\dim \ker(\tilde{\Phi}) = 1$. -/
theorem simplified_identifiability {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q Q' : Matrix (Fin p) (Fin p) ℝ} {R R' : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hQ' : Q'.PosDef) (hR' : R'.PosDef)
    (hRes : simplifiedResidual Q R K_p K_f z_ini u_tilde = 0)
    (hRes' : simplifiedResidual Q' R' K_p K_f z_ini u_tilde = 0)
    (hKer : Module.finrank ℝ
      (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1) :
    ∃ α : ℝ, 0 < α ∧ Q = α • Q' ∧ R = α • R' := by
  by_cases hmp : m + p = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ p = 0 := ⟨by omega, by omega⟩
    exact ⟨1, one_pos, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hQs := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have hRs := Matrix.isHermitian_iff_isSymm.mp hR.1
  have hQ's := Matrix.isHermitian_iff_isSymm.mp hQ'.1
  have hR's := Matrix.isHermitian_iff_isSymm.mp hR'.1
  let K := LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin
  have hθ_mem : weightVech Q R ∈ K := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplifiedPhiMatrix_mulVec_weightVech hQs hRs]
    exact hRes
  have hθ'_mem : weightVech Q' R' ∈ K := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      simplifiedPhiMatrix_mulVec_weightVech hQ's hR's]
    exact hRes'
  have hθ'_ne : (⟨weightVech Q' R', hθ'_mem⟩ : K) ≠ 0 := by
    intro hzero
    have hval : weightVech Q' R' = 0 := congrArg Subtype.val hzero
    by_cases hp : 0 < p
    · let i₀ : Fin p := ⟨0, hp⟩
      have hz := congrFun hval (Sum.inl ⟨(i₀, i₀), le_rfl⟩)
      simp only [weightVech_inl, matVech_apply, Pi.zero_apply] at hz
      linarith [pos_diag_of_posDef hQ' i₀]
    · let j₀ : Fin m := ⟨0, by omega⟩
      have hz := congrFun hval (Sum.inr ⟨(j₀, j₀), le_rfl⟩)
      simp only [weightVech_inr, matVech_apply, Pi.zero_apply] at hz
      linarith [pos_diag_of_posDef hR' j₀]
  have hspan_top : Submodule.span ℝ ({(⟨weightVech Q' R', hθ'_mem⟩ : K)} : Set K) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hθ'_ne).trans hKer.symm)
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
    (hspan_top ▸ (Submodule.mem_top : (⟨weightVech Q R, hθ_mem⟩ : K) ∈ ⊤))
  have hθ_eq : weightVech Q R = α • weightVech Q' R' := (congrArg Subtype.val hα).symm
  have hQ_eq : Q = α • Q' := by
    rw [← symmQOfParam_weightVech hQs R, hθ_eq, symmQOfParam_smul,
      symmQOfParam_weightVech hQ's R']
  have hR_eq : R = α • R' := by
    rw [← symmROfParam_weightVech Q hRs, hθ_eq, symmROfParam_smul,
      symmROfParam_weightVech Q' hR's]
  have hα_pos : 0 < α := by
    by_cases hp : 0 < p
    · let i₀ : Fin p := ⟨0, hp⟩
      have h3 : Q i₀ i₀ = α * Q' i₀ i₀ := by rw [hQ_eq, Matrix.smul_apply, smul_eq_mul]
      nlinarith [pos_diag_of_posDef hQ i₀, pos_diag_of_posDef hQ' i₀]
    · let j₀ : Fin m := ⟨0, by omega⟩
      have h3 : R j₀ j₀ = α * R' j₀ j₀ := by rw [hR_eq, Matrix.smul_apply, smul_eq_mul]
      nlinarith [pos_diag_of_posDef hR j₀, pos_diag_of_posDef hR' j₀]
  exact ⟨α, hα_pos, hQ_eq, hR_eq⟩

/-! ### 4. Intention Protection by Horizon Length Design -/

/-- Exact arithmetic equivalence between $N < \frac{1}{2m}(m^2 + m + p^2 + p) - \frac{1}{m}$
and $m N + 2 \le \frac{m(m+1)}{2} + \frac{p(p+1)}{2}$ for $0 < m$. -/
theorem intention_protection_horizon_iff {m p N : ℕ} (hm : 0 < m) :
    (N : ℝ) < (1 / (2 * (m : ℝ))) * ((m : ℝ) ^ 2 + (m : ℝ) + (p : ℝ) ^ 2 + (p : ℝ)) -
        1 / (m : ℝ) ↔ m * N + 2 ≤ m * (m + 1) / 2 + p * (p + 1) / 2 := by
  let D : ℕ := m * (m + 1) / 2 + p * (p + 1) / 2
  have h2m := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
  have h2p := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self p))
  have h2D : (2 : ℝ) * (D : ℝ) = (m : ℝ) ^ 2 + (m : ℝ) + (p : ℝ) ^ 2 + (p : ℝ) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (show 2 * D = m * (m + 1) + p * (p + 1) by omega)
    push_cast at hcast; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrhs : (1 / (2 * (m : ℝ))) * ((m : ℝ) ^ 2 + (m : ℝ) + (p : ℝ) ^ 2 + (p : ℝ)) -
      1 / (m : ℝ) = ((D : ℝ) - 1) / (m : ℝ) := by rw [← h2D]; field_simp
  rw [hrhs, lt_div_iff₀ hm_pos]
  have hlt_cast : (N : ℝ) * (m : ℝ) < (D : ℝ) - 1 ↔ ((m * N + 1 : ℕ) : ℝ) < (D : ℝ) := by
    push_cast; constructor <;> intro h <;> linarith
  rw [hlt_cast, Nat.cast_lt]; omega

/-- When $m N + 2 \le \frac{m(m+1)}{2} + \frac{p(p+1)}{2}$, $\dim \ker(\tilde{\Phi}) \ge 2$. -/
theorem two_le_finrank_ker_simplifiedPhiMatrix_of_horizon_lt {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (hHor : m * N + 2 ≤ m * (m + 1) / 2 + p * (p + 1) / 2)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    2 ≤ Module.finrank ℝ
      (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) := by
  have hrank_le : (simplifiedPhiMatrix K_p K_f z_ini u_tilde).rank ≤ m * N := by
    have h1 := (simplifiedPhiMatrix K_p K_f z_ini u_tilde).rank_le_card_height
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm] at h1
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_sum, card_upperTriangle_eq,
    card_upperTriangle_eq] at hrn
  set dp := p * (p + 1) / 2; set dm := m * (m + 1) / 2; omega

private lemma exists_pos_smul_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) {Δ : Matrix (Fin k) (Fin k) ℝ} (hΔ : Δ.IsSymm) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → (M + t • Δ).PosDef := by
  by_cases hk : k = 0
  · subst hk; exact ⟨1, one_pos, fun t _ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
      (hM.isHermitian.add ((Matrix.isHermitian_iff_isSymm.mpr hΔ).smul (IsSelfAdjoint.all t)))
      fun v hv ↦ False.elim (hv (Subsingleton.elim _ _))⟩
  let _hNe : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  let lam₀ := minPosDefEigenvalue hM
  have hlam₀ : 0 < lam₀ := minPosDefEigenvalue_pos hM
  let C : ℝ := ∑ i : Fin k, ∑ j : Fin k, |Δ i j|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨lam₀ / (2 * (C + 1)), div_pos hlam₀ (by positivity), fun t ht ↦ ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hM.isHermitian.add ((Matrix.isHermitian_iff_isSymm.mpr hΔ).smul (IsSelfAdjoint.all t)))
    fun v hv ↦ ?_
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have hv_pos : 0 < dotProduct v v := lt_of_le_of_ne
    (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (v r))
    (Ne.symm fun h0 ↦ hv (dotProduct_self_eq_zero.mp h0))
  have hlow_mat : (1 : Matrix (Fin k) (Fin k) ℝ) ≤ lam₀⁻¹ • M :=
    (one_le_smul_posDef_iff hM lam₀⁻¹).mpr (by rw [inv_mul_cancel₀ hlam₀.ne'])
  have hM_low : lam₀ * dotProduct v v ≤ dotProduct v (M *ᵥ v) := by
    have hpsd := (Matrix.le_iff.mp hlow_mat).dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd
    have hmul := mul_le_mul_of_nonneg_left hpsd hlam₀.le
    have hc : lam₀ * (lam₀⁻¹ * dotProduct v (M *ᵥ v)) = dotProduct v (M *ᵥ v) := by
      rw [← mul_assoc, mul_inv_cancel₀ hlam₀.ne', one_mul]
    linarith
  have hΔ_bound : |dotProduct v (Δ *ᵥ v)| ≤ C * dotProduct v v := by
    have hexp : dotProduct v (Δ *ᵥ v) = ∑ i : Fin k, ∑ j : Fin k, Δ i j * (v i * v j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    have hvi : v i * v i ≤ dotProduct v v :=
      Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (v r)) (Finset.mem_univ i)
    have hvj : v j * v j ≤ dotProduct v v :=
      Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (v r)) (Finset.mem_univ j)
    have h1 : |v i| ^ 2 = v i * v i := by rw [sq_abs, sq]
    have h2 : |v j| ^ 2 = v j * v j := by rw [sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|v i| - |v j|)]) (abs_nonneg _)
  have htC : |t| * C ≤ lam₀ / 2 := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp ht, abs_nonneg t]
  have h1 : -(t * dotProduct v (Δ *ᵥ v)) ≤ |t| * |dotProduct v (Δ *ᵥ v)| :=
    (neg_le_abs _).trans_eq (abs_mul _ _)
  have h2 := mul_le_mul_of_nonneg_left hΔ_bound (abs_nonneg t)
  have h3 := mul_le_mul_of_nonneg_right htC hv_pos.le
  nlinarith

/-- Non-identifiability under $\dim \ker(\tilde{\Phi}) \ge 2$: there exist positive-definite
weights $(Q', R') \notin \Theta(Q, R)$ sharing the same optimal input $\tilde{u}$. -/
theorem exists_posDef_nonidentifiable_of_two_le_ker {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hRes : simplifiedResidual Q R K_p K_f z_ini u_tilde = 0)
    (hKer : 2 ≤ Module.finrank ℝ
      (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin)) :
    ∃ (Q' : Matrix (Fin p) (Fin p) ℝ) (R' : Matrix (Fin m) (Fin m) ℝ),
      Q'.PosDef ∧ R'.PosDef ∧ simplifiedResidual Q' R' K_p K_f z_ini u_tilde = 0 ∧
        IsSimplifiedLQOptimal Q' R' K_p K_f z_ini u_tilde ∧
        (Q', R') ∉ scalingInvariantSet Q R := by
  set K := LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin
  let θ₀ := weightVech Q R
  have hθ₀_mem : θ₀ ∈ K := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplifiedPhiMatrix_mulVec_weightVech
      (Matrix.isHermitian_iff_isSymm.mp hQ.1) (Matrix.isHermitian_iff_isSymm.mp hR.1)]
    exact hRes
  have hex_η : ∃ η : K, η ∉ Submodule.span ℝ ({(⟨θ₀, hθ₀_mem⟩ : K)} : Set K) := by
    by_contra hall; push Not at hall
    have htop : Submodule.span ℝ ({(⟨θ₀, hθ₀_mem⟩ : K)} : Set K) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ hall x
    have hle1 : Module.finrank ℝ (Submodule.span ℝ ({(⟨θ₀, hθ₀_mem⟩ : K)} : Set K)) ≤ 1 := by
      simpa using finrank_span_le_card ({(⟨θ₀, hθ₀_mem⟩ : K)} : Set K)
    rw [htop, finrank_top] at hle1; omega
  obtain ⟨⟨η, hη_mem⟩, hη_not_span⟩ := hex_η
  obtain ⟨δQ, hδQ, hQ_pert⟩ := exists_pos_smul_posDef hQ (isSymm_symmQOfParam η)
  obtain ⟨δR, hδR, hR_pert⟩ := exists_pos_smul_posDef hR (isSymm_symmROfParam η)
  let t := min δQ δR
  have ht_pos : 0 < t := lt_min hδQ hδR
  let Q' := Q + t • symmQOfParam η
  let R' := R + t • symmROfParam η
  have hQ'_pd : Q'.PosDef := hQ_pert t ((abs_of_pos ht_pos).trans_le (min_le_left _ _))
  have hR'_pd : R'.PosDef := hR_pert t ((abs_of_pos ht_pos).trans_le (min_le_right _ _))
  have hθ'_eq : weightVech Q' R' = θ₀ + t • η := by
    dsimp [Q', R', θ₀]; rw [weightVech_add, weightVech_smul, weightVech_symmQOfParam_symmROfParam]
  have hRes' : simplifiedResidual Q' R' K_p K_f z_ini u_tilde = 0 := by
    rw [← simplifiedPhiMatrix_mulVec_weightVech (Matrix.isHermitian_iff_isSymm.mp hQ'_pd.1)
      (Matrix.isHermitian_iff_isSymm.mp hR'_pd.1), hθ'_eq]
    exact K.add_mem hθ₀_mem (K.smul_mem t hη_mem)
  refine ⟨Q', R', hQ'_pd, hR'_pd, hRes', (isSimplifiedLQOptimal_iff_simplifiedResidual_eq_zero
    hQ'_pd.posSemidef hR'_pd.posSemidef K_p K_f z_ini u_tilde).mpr hRes', ?_⟩
  rintro ⟨α, _, hpair⟩
  have hvech : weightVech Q' R' = α • θ₀ := by
    rcases Prod.mk.inj hpair with ⟨h1, h2⟩; rw [h1, h2, weightVech_smul]
  rw [hθ'_eq] at hvech
  have hsub : t • η = (α - 1) • θ₀ := by
    ext x; have hx := congrFun hvech x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢; linarith
  have hη_smul : η = (t⁻¹ * (α - 1)) • θ₀ := by
    rw [← inv_smul_smul₀ ht_pos.ne' η, hsub, smul_smul]
  exact hη_not_span (Submodule.mem_span_singleton.mpr
    ⟨t⁻¹ * (α - 1), Subtype.ext (by ext x; exact (congrFun hη_smul x).symm)⟩)

/-- Intention protection under horizon $N < \frac{1}{2m}(m^2 + m + p^2 + p) - \frac{1}{m}$. -/
theorem exists_posDef_nonidentifiable_of_horizon_lt {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (hm : 0 < m)
    (hHor : (N : ℝ) < (1 / (2 * (m : ℝ))) * ((m : ℝ) ^ 2 + (m : ℝ) + (p : ℝ) ^ 2 + (p : ℝ)) -
      1 / (m : ℝ))
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hRes : simplifiedResidual Q R K_p K_f z_ini u_tilde = 0) :
    ∃ (Q' : Matrix (Fin p) (Fin p) ℝ) (R' : Matrix (Fin m) (Fin m) ℝ),
      Q'.PosDef ∧ R'.PosDef ∧ simplifiedResidual Q' R' K_p K_f z_ini u_tilde = 0 ∧
        IsSimplifiedLQOptimal Q' R' K_p K_f z_ini u_tilde ∧
        (Q', R') ∉ scalingInvariantSet Q R :=
  exists_posDef_nonidentifiable_of_two_le_ker hQ hR hRes
    (two_le_finrank_ker_simplifiedPhiMatrix_of_horizon_lt
      ((intention_protection_horizon_iff hm).mp hHor) K_p K_f z_ini u_tilde)

/-- For $p = 3$ outputs and $m = 2$ inputs, the intention-protection threshold equals $4$. -/
theorem simulation_horizon_threshold_p3_m2 :
    (1 / (2 * (2 : ℝ))) * ((2 : ℝ) ^ 2 + 2 + (3 : ℝ) ^ 2 + 3) - 1 / (2 : ℝ) = 4 := by norm_num

/-! ### 5. Condition-Number LMI Inverse Problem and KKT-Based 3DIOC -/

/-- Block-diagonal weighting matrix pair $\mathrm{diag}(Q, R)$ indexed by `Fin p ⊕ Fin m`. -/
def blockDiagPair {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ := Matrix.fromBlocks Q 0 0 R

theorem blockDiagPair_def {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : blockDiagPair Q R = Matrix.fromBlocks Q 0 0 R := by rfl

@[simp, grind =] theorem blockDiagPair_inl_inl {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (i j : Fin p) :
    blockDiagPair Q R (Sum.inl i) (Sum.inl j) = Q i j := by rfl

@[simp, grind =] theorem blockDiagPair_inl_inr {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin p) (j : Fin m) :
    blockDiagPair Q R (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =] theorem blockDiagPair_inr_inl {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (j : Fin p) :
    blockDiagPair Q R (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem blockDiagPair_inr_inr {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    blockDiagPair Q R (Sum.inr i) (Sum.inr j) = R i j := by rfl

@[simp] theorem blockDiagPair_smul {p m : ℕ} (a : ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    blockDiagPair (a • Q) (a • R) = a • blockDiagPair Q R := by ext (i | i) (j | j) <;> simp

private lemma isHermitian_blockDiagPair_iff {p m : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} :
    (blockDiagPair Q R).IsHermitian ↔ Q.IsHermitian ∧ R.IsHermitian := by
  simp only [Matrix.isHermitian_iff_isSymm]
  refine ⟨fun h ↦ ⟨Matrix.IsSymm.ext fun i j ↦ h.apply (Sum.inl i) (Sum.inl j),
    Matrix.IsSymm.ext fun i j ↦ h.apply (Sum.inr i) (Sum.inr j)⟩, fun ⟨hQ, hR⟩ ↦ ?_⟩
  ext (i | i) (j | j) <;> simp only [Matrix.transpose_apply, blockDiagPair_inl_inl,
    blockDiagPair_inl_inr, blockDiagPair_inr_inl, blockDiagPair_inr_inr]
  · exact hQ.apply i j
  · exact hR.apply i j

theorem posSemidef_blockDiagPair_iff {p m : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} :
    (blockDiagPair Q R).PosSemidef ↔ Q.PosSemidef ∧ R.PosSemidef := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, isHermitian_blockDiagPair_iff, star_trivial]
  refine ⟨fun ⟨⟨hQh, hRh⟩, hnn⟩ ↦ ⟨⟨hQh, fun x ↦ ?_⟩, ⟨hRh, fun y ↦ ?_⟩⟩,
    fun ⟨⟨hQh, hQ⟩, ⟨hRh, hR⟩⟩ ↦ ⟨⟨hQh, hRh⟩, fun v ↦ ?_⟩⟩
  · simpa [blockDiagPair_def, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      using hnn (Sum.elim x 0)
  · simpa [blockDiagPair_def, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      using hnn (Sum.elim 0 y)
  · have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (s | s) <;> rfl
    rw [hv, blockDiagPair_def, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    exact add_nonneg (hQ (v ∘ Sum.inl)) (hR (v ∘ Sum.inr))

/-- Positive definiteness of `blockDiagPair Q R` is equivalent to `Q.PosDef ∧ R.PosDef`. -/
theorem posDef_blockDiagPair_iff {p m : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} : (blockDiagPair Q R).PosDef ↔ Q.PosDef ∧ R.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, isHermitian_blockDiagPair_iff]
  simp only [star_trivial]
  refine ⟨fun ⟨⟨hQh, hRh⟩, hpos⟩ ↦
    ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hQh fun x hx ↦ ?_,
     Matrix.PosDef.of_dotProduct_mulVec_pos hRh fun y hy ↦ ?_⟩,
    fun ⟨hQ, hR⟩ ↦ ⟨⟨hQ.1, hR.1⟩, fun v hv ↦ ?_⟩⟩
  · have hne : (Sum.elim x 0 : Fin p ⊕ Fin m → ℝ) ≠ 0 :=
      fun h0 ↦ hx (by ext i; exact congrFun h0 (Sum.inl i))
    simpa [blockDiagPair_def, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      using hpos hne
  · have hne : (Sum.elim 0 y : Fin p ⊕ Fin m → ℝ) ≠ 0 :=
      fun h0 ↦ hy (by ext j; exact congrFun h0 (Sum.inr j))
    simpa [blockDiagPair_def, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      using hpos hne
  · have hv_eq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (s | s) <;> rfl
    rw [hv_eq, blockDiagPair_def, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    by_cases h1 : v ∘ Sum.inl = 0
    · have h2 : v ∘ Sum.inr ≠ 0 := fun h20 ↦ hv (by rw [hv_eq, h1, h20]; ext (s | s) <;> rfl)
      exact add_pos_of_nonneg_of_pos
        (by simpa [dotProduct] using hQ.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
        (by simpa [dotProduct] using hR.dotProduct_mulVec_pos h2)
    · exact add_pos_of_pos_of_nonneg (by simpa [dotProduct] using hQ.dotProduct_mulVec_pos h1)
        (by simpa [dotProduct] using hR.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

theorem one_le_blockDiagPair_iff {p m : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} :
    (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) ≤ blockDiagPair Q R ↔
      (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Q ∧ (1 : Matrix (Fin m) (Fin m) ℝ) ≤ R := by
  have hsub : blockDiagPair Q R - 1 = blockDiagPair (Q - 1) (R - 1) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [Matrix.le_iff, Matrix.le_iff, Matrix.le_iff, hsub, posSemidef_blockDiagPair_iff]

theorem blockDiagPair_le_smul_one_iff {p m : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ} :
    blockDiagPair Q R ≤ κ • (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) ↔
      Q ≤ κ • (1 : Matrix (Fin p) (Fin p) ℝ) ∧ R ≤ κ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hsub : κ • (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) - blockDiagPair Q R =
      blockDiagPair (κ • 1 - Q) (κ • 1 - R) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [Matrix.le_iff, Matrix.le_iff, Matrix.le_iff, hsub, posSemidef_blockDiagPair_iff]

/-- Feasibility predicate for the simplified KKT-based 3DIOC LMI problem. -/
def IsSimplifiedIOCFeasible {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) : Prop :=
  simplifiedResidual Q R K_p K_f z_ini u_tilde = 0 ∧
    (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) ≤ blockDiagPair Q R ∧
    blockDiagPair Q R ≤ κ • (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)

theorem isSimplifiedIOCFeasible_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) :
    IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q R κ =
      (simplifiedResidual Q R K_p K_f z_ini u_tilde = 0 ∧
        (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) ≤ blockDiagPair Q R ∧
        blockDiagPair Q R ≤ κ • (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)) := by rfl

@[simp, grind =] theorem isSimplifiedIOCFeasible_iff {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ} :
    IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q R κ ↔
      simplifiedResidual Q R K_p K_f z_ini u_tilde = 0 ∧
        (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) ≤ blockDiagPair Q R ∧
        blockDiagPair Q R ≤ κ • (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) := by rfl

theorem posDef_of_isSimplifiedIOCFeasible {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ}
    (hFeas : IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q R κ) : Q.PosDef ∧ R.PosDef := by
  rw [← posDef_blockDiagPair_iff]; rw [isSimplifiedIOCFeasible_iff] at hFeas
  simpa using Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hFeas.2.1) Matrix.PosDef.one

/-- Global optimality predicate for the simplified KKT-based 3DIOC condition-number LMI. -/
def IsSimplifiedIOCOptimal {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) : Prop :=
  IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q R κ ∧
    ∀ (Q' : Matrix (Fin p) (Fin p) ℝ) (R' : Matrix (Fin m) (Fin m) ℝ) (κ' : ℝ),
      IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q' R' κ' → κ ^ 2 ≤ κ' ^ 2

theorem isSimplifiedIOCOptimal_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) :
    IsSimplifiedIOCOptimal K_p K_f z_ini u_tilde Q R κ =
      (IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q R κ ∧
        ∀ (Q' : Matrix (Fin p) (Fin p) ℝ) (R' : Matrix (Fin m) (Fin m) ℝ) (κ' : ℝ),
          IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q' R' κ' → κ ^ 2 ≤ κ' ^ 2) := by rfl

@[simp, grind =] theorem isSimplifiedIOCOptimal_iff {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ} :
    IsSimplifiedIOCOptimal K_p K_f z_ini u_tilde Q R κ ↔
      IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q R κ ∧
        ∀ (Q' : Matrix (Fin p) (Fin p) ℝ) (R' : Matrix (Fin m) (Fin m) ℝ) (κ' : ℝ),
          IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q' R' κ' → κ ^ 2 ≤ κ' ^ 2 := by rfl

/-- Set of optimal weighting matrix pairs $(\hat{Q}, \hat{R})$ returned by the KKT-based 3DIOC
estimator. -/
def kktIOCSolutionSet {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ) :=
  {P | ∃ κ : ℝ, IsSimplifiedIOCOptimal K_p K_f z_ini u_tilde P.1 P.2 κ}

theorem kktIOCSolutionSet_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) : kktIOCSolutionSet K_p K_f z_ini u_tilde =
      {P | ∃ κ : ℝ, IsSimplifiedIOCOptimal K_p K_f z_ini u_tilde P.1 P.2 κ} := by rfl

@[simp, grind =] theorem mem_kktIOCSolutionSet_iff {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ} :
    P ∈ kktIOCSolutionSet K_p K_f z_ini u_tilde ↔
      ∃ κ : ℝ, IsSimplifiedIOCOptimal K_p K_f z_ini u_tilde P.1 P.2 κ := by rfl

private theorem simplifiedResidual_smul {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (α : ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    simplifiedResidual (α • Q) (α • R) K_p K_f z_ini u =
      α • simplifiedResidual Q R K_p K_f z_ini u := by
  have hblk : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ),
      blockDiagWeight N (α • M) = α • blockDiagWeight N M := fun M ↦ by
    ext q₁ q₂; simp only [blockDiagWeight_apply, Matrix.smul_apply]; split_ifs <;> simp
  rw [simplifiedResidual_def, simplifiedHessian_def, hblk Q, hblk R]
  simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.add_mulVec,
    Matrix.smul_mulVec, simplifiedResidual_def, simplifiedHessian_def, smul_add]

/-- Existence, uniqueness, and scaling-set membership of the optimal solution $(\hat{Q}, \hat{R},
\hat{\kappa})$ to the simplified KKT-based 3DIOC LMI when $\dim \ker(\tilde{\Phi}) = 1$. -/
theorem existsUnique_simplifiedIOCOptimal {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q_true : Matrix (Fin p) (Fin p) ℝ} {R_true : Matrix (Fin m) (Fin m) ℝ}
    (hmp : 0 < m + p) (hQ : Q_true.PosDef) (hR : R_true.PosDef)
    (hRes : simplifiedResidual Q_true R_true K_p K_f z_ini u_tilde = 0)
    (hKer : Module.finrank ℝ
      (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1) :
    ∃ Q_hat R_hat κ_hat, 1 ≤ κ_hat ∧
      IsSimplifiedIOCOptimal K_p K_f z_ini u_tilde Q_hat R_hat κ_hat ∧
      (Q_hat, R_hat) ∈ scalingInvariantSet Q_true R_true ∧
      ∀ Q' R' κ', IsSimplifiedIOCOptimal K_p K_f z_ini u_tilde Q' R' κ' →
        Q' = Q_hat ∧ R' = R_hat ∧ κ' = κ_hat := by
  let _hNe : Nonempty (Fin p ⊕ Fin m) :=
    if hp : 0 < p then ⟨Sum.inl ⟨0, hp⟩⟩ else ⟨Sum.inr ⟨0, by omega⟩⟩
  let M₀ := blockDiagPair Q_true R_true
  have hM₀ : M₀.PosDef := posDef_blockDiagPair_iff.mpr ⟨hQ, hR⟩
  obtain ⟨hlowStar, hhighStar, hαStar_pos, hκStar_ge, hRay⟩ :=
    posDef_ray_condNumber_lmi_unique hM₀
  let αStar := (minPosDefEigenvalue hM₀)⁻¹
  let κStar := maxPosDefEigenvalue hM₀ / minPosDefEigenvalue hM₀
  let Q_hat := αStar • Q_true
  let R_hat := αStar • R_true
  have hFeas_hat : IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q_hat R_hat κStar := by
    rw [isSimplifiedIOCFeasible_iff]
    exact ⟨by rw [simplifiedResidual_smul, hRes, smul_zero],
      by simpa [Q_hat, R_hat, M₀] using hlowStar, by simpa [Q_hat, R_hat, M₀] using hhighStar⟩
  have hOpt_hat : IsSimplifiedIOCOptimal K_p K_f z_ini u_tilde Q_hat R_hat κStar := by
    rw [isSimplifiedIOCOptimal_iff]; refine ⟨hFeas_hat, fun Q' R' κ' hFeas' ↦ ?_⟩
    obtain ⟨hQ', hR'⟩ := posDef_of_isSimplifiedIOCFeasible hFeas'
    rw [isSimplifiedIOCFeasible_iff] at hFeas'
    obtain ⟨α, _, hQ'_eq, hR'_eq⟩ := simplified_identifiability hQ' hR' hQ hR hFeas'.1 hRes hKer
    exact (hRay α κ'
      (by simpa [M₀, ← blockDiagPair_smul, ← hQ'_eq, ← hR'_eq] using hFeas'.2.1)
      (by simpa [M₀, ← blockDiagPair_smul, ← hQ'_eq, ← hR'_eq] using hFeas'.2.2)).1
  refine ⟨Q_hat, R_hat, κStar, hκStar_ge, hOpt_hat, ⟨αStar, hαStar_pos, rfl⟩,
    fun Q' R' κ' hOpt' ↦ ?_⟩
  rw [isSimplifiedIOCOptimal_iff] at hOpt'
  obtain ⟨hQ', hR'⟩ := posDef_of_isSimplifiedIOCFeasible hOpt'.1
  have hFeas' := hOpt'.1; rw [isSimplifiedIOCFeasible_iff] at hFeas'
  obtain ⟨α, _, hQ'_eq, hR'_eq⟩ := simplified_identifiability hQ' hR' hQ hR hFeas'.1 hRes hKer
  have hOpt_hat' := hOpt_hat; rw [isSimplifiedIOCOptimal_iff] at hOpt_hat'
  have hsq_eq : κ' ^ 2 = κStar ^ 2 :=
    le_antisymm (hOpt'.2 Q_hat R_hat κStar hFeas_hat) (hOpt_hat'.2 Q' R' κ' hOpt'.1)
  obtain ⟨rfl, rfl⟩ := (hRay α κ'
    (by simpa [M₀, ← blockDiagPair_smul, ← hQ'_eq, ← hR'_eq] using hFeas'.2.1)
    (by simpa [M₀, ← blockDiagPair_smul, ← hQ'_eq, ← hR'_eq] using hFeas'.2.2)).2.mp hsq_eq
  exact ⟨hQ'_eq, hR'_eq, rfl⟩

/-- Under $\dim \ker(\tilde{\Phi}) = 1$, `kktIOCSolutionSet` is a singleton
$\{(\hat{Q}, \hat{R})\}$ contained in $\Theta(Q_{\mathrm{true}}, R_{\mathrm{true}})$. -/
theorem kktIOCSolutionSet_eq_singleton_and_subset {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q_true : Matrix (Fin p) (Fin p) ℝ} {R_true : Matrix (Fin m) (Fin m) ℝ}
    (hmp : 0 < m + p) (hQ : Q_true.PosDef) (hR : R_true.PosDef)
    (hRes : simplifiedResidual Q_true R_true K_p K_f z_ini u_tilde = 0)
    (hKer : Module.finrank ℝ
      (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1) :
    ∃ Q_hat R_hat, kktIOCSolutionSet K_p K_f z_ini u_tilde = {(Q_hat, R_hat)} ∧
      kktIOCSolutionSet K_p K_f z_ini u_tilde ⊆ scalingInvariantSet Q_true R_true := by
  obtain ⟨Q_hat, R_hat, κ_hat, _, hOpt_hat, hMem_hat, hUniq⟩ :=
    existsUnique_simplifiedIOCOptimal hmp hQ hR hRes hKer
  have heq : kktIOCSolutionSet K_p K_f z_ini u_tilde = {(Q_hat, R_hat)} := by
    ext ⟨Q', R'⟩; rw [mem_kktIOCSolutionSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨κ', hOpt'⟩ ↦ by obtain ⟨rfl, rfl, _⟩ := hUniq Q' R' κ' hOpt'; rfl,
      by rintro ⟨rfl, rfl⟩; exact ⟨κ_hat, hOpt_hat⟩⟩
  exact ⟨Q_hat, R_hat, heq, heq.symm ▸ Set.singleton_subset_iff.mpr hMem_hat⟩

/-- End-to-end correctness of the KKT-based 3DIOC procedure from an offline PE trajectory $w^d$
and an optimal forward LQ trajectory $w^o$ under the rank identifiability condition. -/
theorem kktIOCSolutionSet_predictor_subset_scalingInvariantSet {n m p Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hmp : 0 < m + p) (hObs : Matrix.IsObservable A C)
    (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hLag : systemLag A C ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (offlineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {Q_true : Matrix (Fin p) (Fin p) ℝ} {R_true : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q_true.PosDef) (hR : R_true.PosDef) {x_bar : Fin n → ℝ}
    {u_o : Fin (Tini + N) → Fin m → ℝ} {y_o : Fin (Tini + N) → Fin p → ℝ}
    (hOpt : IsForwardLQOptimal A B C D Q_true R_true x_bar u_o y_o)
    (hRank : (simplifiedPhiMatrix (predictorKp Tini N T hLT u_d y_d)
        (predictorKf Tini N T hLT u_d y_d) (stackInitIO (prefixSeq u_o) (prefixSeq y_o))
        (stackSeq (suffixSeq u_o))).rank = (p * (p + 1) / 2 + m * (m + 1) / 2) - 1) :
    ∃ Q_hat R_hat,
      kktIOCSolutionSet (predictorKp Tini N T hLT u_d y_d)
          (predictorKf Tini N T hLT u_d y_d) (stackInitIO (prefixSeq u_o) (prefixSeq y_o))
          (stackSeq (suffixSeq u_o)) = {(Q_hat, R_hat)} ∧
        kktIOCSolutionSet (predictorKp Tini N T hLT u_d y_d)
          (predictorKf Tini N T hLT u_d y_d) (stackInitIO (prefixSeq u_o) (prefixSeq y_o))
          (stackSeq (suffixSeq u_o)) ⊆ scalingInvariantSet Q_true R_true :=
  kktIOCSolutionSet_eq_singleton_and_subset hmp hQ hR
    (simplifiedResidual_eq_zero_of_forwardLQOptimal hObs hTraj hLag hLT hPE
      (Matrix.isHermitian_iff_isSymm.mp hQ.1) (Matrix.isHermitian_iff_isSymm.mp hR.1) hOpt)
    ((finrank_ker_simplifiedPhiMatrix_eq_one_iff_rank hmp _ _ _ _).mpr hRank)

end Papers.arxiv_2409_10884
