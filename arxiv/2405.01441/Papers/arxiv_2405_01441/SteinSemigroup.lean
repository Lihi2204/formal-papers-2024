module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2405_01441.Defs
public import Papers.arxiv_2405_01441.Zolotarev

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Ornstein--Uhlenbeck Semigroup, Bismut Differentiation, and Gaussian Integration by Parts

Foundational Ornstein--Uhlenbeck semigroup and Gaussian calculus machinery for Section 3.2
(`main.tex` lines 464--473) of Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn
inequality* (`arXiv:2405.01441v1`, `main.tex`), proved under
standard Lean axioms:

- Hilbert--Schmidt norms `multilinearHsSq` and `multilinearHsNorm` of $k$-th order derivative
  tensors (`main.tex` line 466), orthonormal-basis invariance, operator-norm comparison, Bochner
  Minkowski inequality, and bridges to `gradient` and `TauCeti.PDE.eucHsSq`.
- The Ornstein--Uhlenbeck semigroup `ouSemigroup` (`main.tex` line 471), Gaussian stationarity,
  polynomial moment integrability, and gradient commutation $\nabla(P_t f) = e^{-t} P_t(\nabla f)$.
- Improper time-weight integrals on $(0, \infty)$, Gaussian Bismut convolution differentiation,
  multivariate Gaussian integration by parts, and coordinate Bessel estimates in $L^2(\gamma)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Hilbert--Schmidt Norm of $k$-th Derivative Tensors -/

section MultilinearHS

/-- Squared Hilbert--Schmidt (Euclidean) norm of a continuous multilinear map
$M \colon E^k \to F$ on a finite-dimensional real inner product space $E$. -/
def multilinearHsSq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) : ℝ :=
  ∑ idx : Fin k → Fin (Module.finrank ℝ E),
    ‖M (fun i ↦ stdOrthonormalBasis ℝ E (idx i))‖ ^ 2

/-- Hilbert--Schmidt (Euclidean) norm of a continuous multilinear map $M \colon E^k \to F$. -/
def multilinearHsNorm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) : ℝ :=
  Real.sqrt (multilinearHsSq M)

/-- Definitional unfolding of `multilinearHsSq`. -/
theorem multilinearHsSq_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    multilinearHsSq M =
      ∑ idx : Fin k → Fin (Module.finrank ℝ E),
        ‖M (fun i ↦ stdOrthonormalBasis ℝ E (idx i))‖ ^ 2 := by
  rfl

/-- Definitional unfolding of `multilinearHsNorm`. -/
theorem multilinearHsNorm_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    multilinearHsNorm M = Real.sqrt (multilinearHsSq M) := by
  rfl

section BasicProps

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}

/-- Nonnegativity of `multilinearHsSq`. -/
theorem multilinearHsSq_nonneg (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    0 ≤ multilinearHsSq M :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `multilinearHsNorm`. -/
theorem multilinearHsNorm_nonneg (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    0 ≤ multilinearHsNorm M :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_multilinearHsNorm (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    multilinearHsNorm M ^ 2 = multilinearHsSq M :=
  Real.sq_sqrt (multilinearHsSq_nonneg M)

@[simp]
theorem multilinearHsSq_zero :
    multilinearHsSq (0 : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) = 0 := by
  simp [multilinearHsSq_def]

@[simp]
theorem multilinearHsNorm_zero :
    multilinearHsNorm (0 : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) = 0 := by
  simp [multilinearHsNorm_def]

theorem multilinearHsSq_smul (c : ℝ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    multilinearHsSq (c • M) = c ^ 2 * multilinearHsSq M := by
  simp only [multilinearHsSq_def, smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]

theorem multilinearHsNorm_smul (c : ℝ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    multilinearHsNorm (c • M) = |c| * multilinearHsNorm M := by
  rw [multilinearHsNorm_def, multilinearHsSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← multilinearHsNorm_def]

@[simp]
theorem multilinearHsSq_neg (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    multilinearHsSq (-M) = multilinearHsSq M := by
  simpa using multilinearHsSq_smul (-1 : ℝ) M

@[simp]
theorem multilinearHsNorm_neg (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    multilinearHsNorm (-M) = multilinearHsNorm M := by
  simpa using multilinearHsNorm_smul (-1 : ℝ) M

omit [FiniteDimensional ℝ E] in
private lemma sum_norm_sq_clm_orthonormalBasis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b₁ : OrthonormalBasis ι ℝ E) (b₂ : OrthonormalBasis κ ℝ E) (L : E →L[ℝ] F) :
    ∑ i : ι, ‖L (b₁ i)‖ ^ 2 = ∑ j : κ, ‖L (b₂ j)‖ ^ 2 := by
  have hexp (i : ι) : L (b₁ i) = ∑ j : κ, ⟪b₂ j, b₁ i⟫_ℝ • L (b₂ j) := by
    conv_lhs => rw [← b₂.sum_repr' (b₁ i)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul L _ _
  calc ∑ i : ι, ‖L (b₁ i)‖ ^ 2
      = ∑ i : ι, ⟪L (b₁ i), L (b₁ i)⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq _).symm
    _ = ∑ i : ι, ∑ j₁ : κ, ∑ j₂ : κ,
          (⟪b₂ j₁, b₁ i⟫_ℝ * ⟪b₁ i, b₂ j₂⟫_ℝ) * ⟪L (b₂ j₁), L (b₂ j₂)⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hexp i, sum_inner]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm (b₁ i) (b₂ j₂)]
        ring
    _ = ∑ j₁ : κ, ∑ j₂ : κ,
          (∑ i : ι, ⟪b₂ j₁, b₁ i⟫_ℝ * ⟪b₁ i, b₂ j₂⟫_ℝ) * ⟪L (b₂ j₁), L (b₂ j₂)⟫_ℝ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j₁ : κ, ∑ j₂ : κ, ⟪b₂ j₁, b₂ j₂⟫_ℝ * ⟪L (b₂ j₁), L (b₂ j₂)⟫_ℝ := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [b₁.sum_inner_mul_inner]
    _ = ∑ j₁ : κ, ‖L (b₂ j₁)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_eq_single j₁]
        · rw [real_inner_self_eq_norm_sq (b₂ j₁), b₂.orthonormal.1 j₁, one_pow, one_mul,
            real_inner_self_eq_norm_sq]
        · intro j₂ _ hj; rw [b₂.orthonormal.2 hj.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j₁) h

private lemma finCons_sum {α : Type*} [Fintype α] {m : ℕ} (g : (Fin (m + 1) → α) → ℝ) :
    (∑ idx : Fin (m + 1) → α, g idx) =
      ∑ head : α, ∑ tail : Fin m → α, g (Fin.cons head tail) := by
  have heq := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ α)) g
  rw [← heq, Fintype.sum_prod_type]
  rfl

private lemma finSnoc_sum {α : Type*} [Fintype α] {m : ℕ} (g : (Fin (m + 1) → α) → ℝ) :
    (∑ idx : Fin (m + 1) → α, g idx) =
      ∑ init : Fin m → α, ∑ last : α, g (Fin.snoc init last) := by
  have heq := Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ α)) g
  rw [← heq, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Orthonormal-basis invariance of `multilinearHsSq`. -/
theorem multilinearHsSq_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    multilinearHsSq M = ∑ idx : Fin k → ι, ‖M (fun i ↦ b (idx i))‖ ^ 2 := by
  induction k with
  | zero =>
    rw [multilinearHsSq_def, Fintype.sum_unique, Fintype.sum_unique]
    exact congrArg (fun u ↦ ‖M u‖ ^ 2) (funext fun i ↦ Fin.elim0 i)
  | succ m ih =>
    let e := stdOrthonormalBasis ℝ E
    rw [multilinearHsSq_def, finCons_sum, finCons_sum]
    have hstep1 :
        (∑ head : Fin (Module.finrank ℝ E), ∑ tail : Fin m → Fin (Module.finrank ℝ E),
            ‖M (fun i ↦ e (Fin.cons (α := fun _ ↦ Fin (Module.finrank ℝ E)) head tail i))‖ ^ 2) =
          ∑ head : Fin (Module.finrank ℝ E), ∑ tail : Fin m → ι,
            ‖M (Fin.cons (e head) (fun i ↦ b (tail i)))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun head _ ↦ ?_
      have hcur := ih (M.curryLeft (e head))
      rw [multilinearHsSq_def] at hcur
      refine Eq.trans ?_ hcur
      refine Finset.sum_congr rfl fun tail _ ↦ ?_
      exact congrArg (fun u ↦ ‖M u‖ ^ 2) (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
    rw [hstep1, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tail _ ↦ ?_
    let L : E →L[ℝ] F :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F (fun i ↦ b (tail i))).comp
        M.curryLeft
    have hL (x : E) : L x = M (Fin.cons x (fun i ↦ b (tail i))) := rfl
    calc ∑ head : Fin (Module.finrank ℝ E), ‖M (Fin.cons (e head) (fun i ↦ b (tail i)))‖ ^ 2
        = ∑ head : Fin (Module.finrank ℝ E), ‖L (e head)‖ ^ 2 := rfl
      _ = ∑ head : ι, ‖L (b head)‖ ^ 2 := sum_norm_sq_clm_orthonormalBasis e b L
      _ = ∑ head : ι, ‖M (fun i ↦ b (Fin.cons (α := fun _ ↦ ι) head tail i))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun head _ ↦ ?_
          rw [hL]
          exact congrArg (fun u ↦ ‖M u‖ ^ 2) (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)

private lemma norm_apply_sq_le_multilinearHsSq_mul_prod
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) (v : Fin k → E) :
    ‖M v‖ ^ 2 ≤ multilinearHsSq M * ∏ i : Fin k, ‖v i‖ ^ 2 := by
  induction k with
  | zero =>
    rw [multilinearHsSq_def, Fintype.sum_unique]
    have hp : (∏ i : Fin 0, ‖v i‖ ^ 2) = 1 := by simp
    have hv : v = fun i : Fin 0 ↦ stdOrthonormalBasis ℝ E
        ((default : Fin 0 → Fin (Module.finrank ℝ E)) i) :=
      funext fun i ↦ Fin.elim0 i
    rw [hp, mul_one, ← hv]
  | succ m ih =>
    let e := stdOrthonormalBasis ℝ E
    let tail : Fin m → E := Fin.tail v
    let L : E →L[ℝ] F :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F tail).comp M.curryLeft
    have hMv : M v = L (v 0) := by
      change M v = M (Fin.cons (v 0) (Fin.tail v))
      rw [Fin.cons_self_tail]
    have hexp : L (v 0) = ∑ j : Fin (Module.finrank ℝ E), ⟪e j, v 0⟫_ℝ • L (e j) := by
      conv_lhs => rw [← e.sum_repr' (v 0)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul L _ _
    have hcs : ‖L (v 0)‖ ^ 2 ≤ ‖v 0‖ ^ 2 * ∑ j, ‖L (e j)‖ ^ 2 := by
      calc ‖L (v 0)‖ ^ 2
          ≤ (∑ j, ‖⟪e j, v 0⟫_ℝ • L (e j)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (by rw [hexp]; exact norm_sum_le _ _) 2
        _ = (∑ j, |⟪e j, v 0⟫_ℝ| * ‖L (e j)‖) ^ 2 := by
            simp_rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (∑ j, |⟪e j, v 0⟫_ℝ| ^ 2) * ∑ j, ‖L (e j)‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = ‖v 0‖ ^ 2 * ∑ j, ‖L (e j)‖ ^ 2 := by
            simp_rw [sq_abs]
            rw [e.sum_sq_inner_right]
    have hsum : ∑ j, ‖L (e j)‖ ^ 2 ≤ multilinearHsSq M * ∏ i : Fin m, ‖tail i‖ ^ 2 := by
      calc ∑ j, ‖L (e j)‖ ^ 2
          = ∑ j, ‖(M.curryLeft (e j)) tail‖ ^ 2 := rfl
        _ ≤ ∑ j, multilinearHsSq (M.curryLeft (e j)) * ∏ i : Fin m, ‖tail i‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ ih (M.curryLeft (e j)) tail
        _ = (∑ j, multilinearHsSq (M.curryLeft (e j))) * ∏ i : Fin m, ‖tail i‖ ^ 2 :=
            (Finset.sum_mul _ _ _).symm
        _ = multilinearHsSq M * ∏ i : Fin m, ‖tail i‖ ^ 2 := by
            congr 1
            rw [multilinearHsSq_def, finCons_sum]
            refine Finset.sum_congr rfl fun head _ ↦ ?_
            rw [multilinearHsSq_def]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            exact congrArg (fun u ↦ ‖M u‖ ^ 2) (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
    rw [hMv, Fin.prod_univ_succ]
    calc ‖L (v 0)‖ ^ 2
        ≤ ‖v 0‖ ^ 2 * (multilinearHsSq M * ∏ i : Fin m, ‖tail i‖ ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
      _ = multilinearHsSq M * (‖v 0‖ ^ 2 * ∏ i : Fin m, ‖v i.succ‖ ^ 2) := by
          dsimp [tail, Fin.tail]; ring

/-- The operator norm of a continuous multilinear map is bounded above by its Hilbert--Schmidt
norm: $\|M\| \le \|M\|_{\mathrm{HS}}$. -/
theorem norm_le_multilinearHsNorm
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    ‖M‖ ≤ multilinearHsNorm M := by
  refine M.opNorm_le_bound (multilinearHsNorm_nonneg M) fun v ↦ ?_
  have hsq := norm_apply_sq_le_multilinearHsSq_mul_prod M v
  have hprod : (∏ i : Fin k, ‖v i‖) ^ 2 = ∏ i : Fin k, ‖v i‖ ^ 2 :=
    (Finset.prod_pow _ _ _).symm
  rw [← sq_multilinearHsNorm, ← hprod, ← mul_pow] at hsq
  have hnn : 0 ≤ multilinearHsNorm M * ∏ i : Fin k, ‖v i‖ :=
    mul_nonneg (multilinearHsNorm_nonneg M) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  nlinarith [norm_nonneg (M v)]

/-- Reverse finite-dimensional comparison:
$\|M\|_{\mathrm{HS}}^2 \le (\dim E)^k \|M\|^2$. -/
theorem multilinearHsSq_le_finrank_pow_mul_norm_sq
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F) :
    multilinearHsSq M ≤ (Module.finrank ℝ E : ℝ) ^ k * ‖M‖ ^ 2 := by
  let e := stdOrthonormalBasis ℝ E
  rw [multilinearHsSq_def]
  calc ∑ idx : Fin k → Fin (Module.finrank ℝ E), ‖M (fun i ↦ e (idx i))‖ ^ 2
      ≤ ∑ _idx : Fin k → Fin (Module.finrank ℝ E), ‖M‖ ^ 2 := by
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        have h1 : ‖M (fun i ↦ e (idx i))‖ ≤ ‖M‖ := by
          simpa [e.orthonormal.1] using M.le_opNorm (fun i ↦ e (idx i))
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (Module.finrank ℝ E : ℝ) ^ k * ‖M‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- Continuity of `multilinearHsSq`. -/
theorem continuous_multilinearHsSq :
    Continuous (multilinearHsSq :
      ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F → ℝ) := by
  change Continuous fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F ↦
    ∑ idx : Fin k → Fin (Module.finrank ℝ E), ‖M (fun i ↦ stdOrthonormalBasis ℝ E (idx i))‖ ^ 2
  fun_prop

/-- Continuity of `multilinearHsNorm`. -/
theorem continuous_multilinearHsNorm :
    Continuous (multilinearHsNorm :
      ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F → ℝ) :=
  Real.continuous_sqrt.comp continuous_multilinearHsSq

/-- Bochner-integral Minkowski inequality for `multilinearHsNorm`. -/
theorem multilinearHsNorm_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [CompleteSpace F]
    {M : α → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F}
    (hM : Integrable M μ)
    (hhs : Integrable (fun a ↦ multilinearHsNorm (M a)) μ) :
    multilinearHsNorm (∫ a, M a ∂μ) ≤ ∫ a, multilinearHsNorm (M a) ∂μ := by
  let S := ∫ a, M a ∂μ
  let e := stdOrthonormalBasis ℝ E
  by_cases hS0 : multilinearHsNorm S = 0
  · rw [hS0]
    exact integral_nonneg fun a ↦ multilinearHsNorm_nonneg (M a)
  · have hSpos : 0 < multilinearHsNorm S :=
      lt_of_le_of_ne (multilinearHsNorm_nonneg S) (Ne.symm hS0)
    let evalCLM (idx : Fin k → Fin (Module.finrank ℝ E)) :
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F (fun i ↦ e (idx i))
    have hint_idx (idx : Fin k → Fin (Module.finrank ℝ E)) :
        Integrable (fun a ↦ ⟪M a (fun i ↦ e (idx i)), S (fun i ↦ e (idx i))⟫_ℝ) μ := by
      have happ : Integrable (fun a ↦ M a (fun i ↦ e (idx i))) μ :=
        (evalCLM idx).integrable_comp hM
      exact (innerSL ℝ (S (fun i ↦ e (idx i)))).integrable_comp happ |>.congr
        (ae_of_all _ fun a ↦ real_inner_comm _ _)
    have hsq : multilinearHsNorm S ^ 2 =
        ∫ a, (∑ idx : Fin k → Fin (Module.finrank ℝ E),
          ⟪M a (fun i ↦ e (idx i)), S (fun i ↦ e (idx i))⟫_ℝ) ∂μ := by
      rw [sq_multilinearHsNorm, multilinearHsSq_def,
        integral_finsetSum _ fun idx _ ↦ hint_idx idx]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hcomm : S (fun i ↦ e (idx i)) = ∫ a, (evalCLM idx) (M a) ∂μ :=
        ((evalCLM idx).integral_comp_comm hM).symm
      rw [← real_inner_self_eq_norm_sq, real_inner_comm]
      conv_lhs => rhs; rw [hcomm]
      have h1 := (innerSL ℝ (S (fun i ↦ e (idx i)))).integral_comp_comm
        ((evalCLM idx).integrable_comp hM)
      refine h1.symm.trans (integral_congr_ae (ae_of_all _ fun a ↦ ?_))
      simp [evalCLM, real_inner_comm]
    have hpt (a : α) :
        (∑ idx : Fin k → Fin (Module.finrank ℝ E),
            ⟪M a (fun i ↦ e (idx i)), S (fun i ↦ e (idx i))⟫_ℝ) ≤
          multilinearHsNorm (M a) * multilinearHsNorm S := by
      have hcs :
          (∑ idx : Fin k → Fin (Module.finrank ℝ E),
              |⟪M a (fun i ↦ e (idx i)), S (fun i ↦ e (idx i))⟫_ℝ|) ^ 2 ≤
            (multilinearHsNorm (M a) * multilinearHsNorm S) ^ 2 := by
        calc (∑ idx : Fin k → Fin (Module.finrank ℝ E),
                |⟪M a (fun i ↦ e (idx i)), S (fun i ↦ e (idx i))⟫_ℝ|) ^ 2
            ≤ (∑ idx : Fin k → Fin (Module.finrank ℝ E),
                ‖M a (fun i ↦ e (idx i))‖ * ‖S (fun i ↦ e (idx i))‖) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.sum_le_sum fun _ _ ↦ abs_real_inner_le_norm _ _) 2
          _ ≤ (∑ idx : Fin k → Fin (Module.finrank ℝ E), ‖M a (fun i ↦ e (idx i))‖ ^ 2) *
                ∑ idx : Fin k → Fin (Module.finrank ℝ E), ‖S (fun i ↦ e (idx i))‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = (multilinearHsNorm (M a) * multilinearHsNorm S) ^ 2 := by
              rw [mul_pow, sq_multilinearHsNorm, sq_multilinearHsNorm,
                multilinearHsSq_def, multilinearHsSq_def]
      have hsum_le :
          (∑ idx : Fin k → Fin (Module.finrank ℝ E),
              ⟪M a (fun i ↦ e (idx i)), S (fun i ↦ e (idx i))⟫_ℝ) ≤
            ∑ idx : Fin k → Fin (Module.finrank ℝ E),
              |⟪M a (fun i ↦ e (idx i)), S (fun i ↦ e (idx i))⟫_ℝ| :=
        Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      have hnn : 0 ≤ multilinearHsNorm (M a) * multilinearHsNorm S :=
        mul_nonneg (multilinearHsNorm_nonneg _) (multilinearHsNorm_nonneg _)
      have hsum_nn :
          0 ≤ ∑ idx : Fin k → Fin (Module.finrank ℝ E),
            |⟪M a (fun i ↦ e (idx i)), S (fun i ↦ e (idx i))⟫_ℝ| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith
    have hint_le : multilinearHsNorm S ^ 2 ≤
        (∫ a, multilinearHsNorm (M a) ∂μ) * multilinearHsNorm S := by
      rw [hsq, ← integral_mul_const]
      exact integral_mono (integrable_finsetSum _ fun idx _ ↦ hint_idx idx)
        (hhs.mul_const _) hpt
    nlinarith

end BasicProps

section IteratedFDerivBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a scalar function $f \colon E \to \mathbb{R}$, the squared Hilbert--Schmidt norm of
$D^1 f(x)$ equals $\|\nabla f(x)\|^2$. -/
theorem multilinearHsSq_iteratedFDeriv_one_scalar (f : E → ℝ) (x : E) :
    multilinearHsSq (iteratedFDeriv ℝ 1 f x) = ‖gradient f x‖ ^ 2 := by
  let e := stdOrthonormalBasis ℝ E
  rw [multilinearHsSq_def, ← e.sum_sq_inner_right (gradient f x),
    ← (Equiv.funUnique (Fin 1) (Fin (Module.finrank ℝ E))).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun :
      (fun i : Fin 1 ↦ e ((Equiv.funUnique (Fin 1) (Fin (Module.finrank ℝ E))).symm j i)) =
        fun _ : Fin 1 ↦ e j := by
    ext i; rfl
  rw [hfun, iteratedFDeriv_one_apply, Real.norm_eq_abs, sq_abs]
  have hgrad : ⟪e j, gradient f x⟫_ℝ = fderiv ℝ f x (e j) := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  rw [hgrad]

/-- For a vector field $\varphi \colon E \to E$, the squared Hilbert--Schmidt norm of
$D^1 \varphi(x)$ equals `TauCeti.PDE.eucHsSq (fderiv ℝ φ x)`. -/
theorem multilinearHsSq_iteratedFDeriv_one_vec (φ : E → E) (x : E) :
    multilinearHsSq (iteratedFDeriv ℝ 1 φ x) = TauCeti.PDE.eucHsSq (fderiv ℝ φ x) := by
  let e := stdOrthonormalBasis ℝ E
  rw [multilinearHsSq_def, TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis e (fderiv ℝ φ x),
    ← (Equiv.funUnique (Fin 1) (Fin (Module.finrank ℝ E))).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun :
      (fun i : Fin 1 ↦ e ((Equiv.funUnique (Fin 1) (Fin (Module.finrank ℝ E))).symm j i)) =
        fun _ : Fin 1 ↦ e j := by
    ext i; rfl
  rw [hfun, iteratedFDeriv_one_apply]

/-- For any $m \in \mathbb{N}$ and $f \in C^{m+1}(E, \mathbb{R})$, the $m$-th derivative of
$\nabla f$ has the same Hilbert--Schmidt norm as the $(m+1)$-st derivative of $f$. -/
theorem multilinearHsSq_iteratedFDeriv_gradient {m : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ (m + 1) f) (x : E) :
    multilinearHsSq (iteratedFDeriv ℝ m (gradient f) x) =
      multilinearHsSq (iteratedFDeriv ℝ (m + 1) f x) := by
  let e := stdOrthonormalBasis ℝ E
  let toVec : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_eq : gradient f = toVec ∘ fderiv ℝ f := rfl
  have hfd_cd : ContDiff ℝ m (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hcomp :
      iteratedFDeriv ℝ m (gradient f) x =
        toVec.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ f) x) := by
    rw [hgrad_eq]
    exact toVec.iteratedFDeriv_comp_left hfd_cd.contDiffAt le_rfl
  rw [hcomp, multilinearHsSq_def, multilinearHsSq_def, finSnoc_sum]
  refine Finset.sum_congr rfl fun init _ ↦ ?_
  let α : StrongDual ℝ E := iteratedFDeriv ℝ m (fderiv ℝ f) x (fun i ↦ e (init i))
  calc ‖toVec.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ f) x)
          (fun i ↦ e (init i))‖ ^ 2
      = ‖(InnerProductSpace.toDual ℝ E).symm α‖ ^ 2 := rfl
    _ = ∑ r : Fin (Module.finrank ℝ E), ⟪e r, (InnerProductSpace.toDual ℝ E).symm α⟫_ℝ ^ 2 :=
        (e.sum_sq_inner_right _).symm
    _ = ∑ r : Fin (Module.finrank ℝ E),
          ‖iteratedFDeriv ℝ (m + 1) f x
            (fun i ↦ e (Fin.snoc (α := fun _ ↦ Fin (Module.finrank ℝ E)) init r i))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hin : ⟪e r, (InnerProductSpace.toDual ℝ E).symm α⟫_ℝ = α (e r) := by
          rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
        have hsnoc :
            (fun i : Fin (m + 1) ↦
                e (Fin.snoc (α := fun _ ↦ Fin (Module.finrank ℝ E)) init r i)) =
              Fin.snoc (fun i ↦ e (init i)) (e r) := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp
          · simp
        rw [hin, hsnoc, iteratedFDeriv_succ_apply_right, Real.norm_eq_abs, sq_abs]
        simp [α]

/-- Hilbert--Schmidt norm version of `multilinearHsSq_iteratedFDeriv_gradient`. -/
theorem multilinearHsNorm_iteratedFDeriv_gradient {m : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ (m + 1) f) (x : E) :
    multilinearHsNorm (iteratedFDeriv ℝ m (gradient f) x) =
      multilinearHsNorm (iteratedFDeriv ℝ (m + 1) f x) := by
  rw [multilinearHsNorm_def, multilinearHsNorm_def, multilinearHsSq_iteratedFDeriv_gradient hf]

/-- For $f \in C^2(E, \mathbb{R})$, the squared Hilbert--Schmidt norm of $D^2 f(x)$ equals
`TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x)`. -/
theorem multilinearHsSq_iteratedFDeriv_two_scalar {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    multilinearHsSq (iteratedFDeriv ℝ 2 f x) =
      TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) x) := by
  rw [← multilinearHsSq_iteratedFDeriv_gradient (m := 1) hf x,
    multilinearHsSq_iteratedFDeriv_one_vec]

end IteratedFDerivBridges

end MultilinearHS

/-! ### 2. The Ornstein--Uhlenbeck Semigroup $P_t$ -/

section OUSemigroup

section OUSemigroupDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The **Ornstein--Uhlenbeck semigroup** $P_t f(x) = \int_E f(e^{-t} x + \sqrt{1 - e^{-2t}} z)
\, d\gamma(z)$ on a finite-dimensional real inner product space $E$ (`main.tex` line 471). -/
def ouSemigroup (t : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ z, f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E

/-- Definitional unfolding of `ouSemigroup`. -/
theorem ouSemigroup_def (t : ℝ) (f : E → ℝ) (x : E) :
    ouSemigroup t f x =
      ∫ z, f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E := by
  rfl

@[simp]
theorem ouSemigroup_zero (f : E → ℝ) (x : E) : ouSemigroup 0 f x = f x := by
  simp [ouSemigroup_def]

@[simp]
theorem ouSemigroup_const (t : ℝ) (c : ℝ) (x : E) : ouSemigroup t (fun _ : E ↦ c) x = c := by
  simp [ouSemigroup_def]

end OUSemigroupDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal linear combinations $(x, z) \mapsto a x + b z$ with $a^2 + b^2 = 1$ preserve the
standard Gaussian measure `stdGaussian E`. -/
theorem stdGaussian_map_linear_combination {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p : E × E ↦ a • p.1 + b • p.2) =
      stdGaussian E := by
  let T : E × E → E := fun p ↦ a • p.1 + b • p.2
  have hT : Measurable T := by fun_prop
  have : IsProbabilityMeasure (((stdGaussian E).prod (stdGaussian E)).map T) :=
    ⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_charFun
  ext ξ
  rw [charFun_apply, integral_map hT.aemeasurable (by fun_prop)]
  let g₁ : E → ℂ := fun x ↦ Complex.exp (↑⟪x, a • ξ⟫_ℝ * Complex.I)
  let g₂ : E → ℂ := fun z ↦ Complex.exp (↑⟪z, b • ξ⟫_ℝ * Complex.I)
  have hsplit (p : E × E) :
      Complex.exp (↑⟪T p, ξ⟫_ℝ * Complex.I) = g₁ p.1 * g₂ p.2 := by
    dsimp [T, g₁, g₂]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      RCLike.conj_to_real, RCLike.conj_to_real, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsplit]
  rw [integral_prod_mul g₁ g₂]
  dsimp [g₁, g₂]
  rw [← charFun_apply, ← charFun_apply, charFun_stdGaussian,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have halg : -(|a| * ‖ξ‖) ^ 2 / 2 + -(|b| * ‖ξ‖) ^ 2 / 2 = -‖ξ‖ ^ 2 / 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    calc -(a ^ 2 * ‖ξ‖ ^ 2) / 2 + -(b ^ 2 * ‖ξ‖ ^ 2) / 2
        = -((a ^ 2 + b ^ 2) * ‖ξ‖ ^ 2) / 2 := by ring
      _ = -‖ξ‖ ^ 2 / 2 := by rw [hab, one_mul]
  exact_mod_cast halg

private lemma ou_sq_sum_eq_one {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ^ 2 + Real.sqrt (1 - Real.exp (-2 * t)) ^ 2 = 1 := by
  have hnonneg : 0 ≤ 1 - Real.exp (-2 * t) := by
    have hle : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  rw [Real.sq_sqrt hnonneg, sq, ← Real.exp_add]
  have h : -t + -t = -2 * t := by ring
  rw [h]
  ring

/-- `ouSemigroup t` preserves integrability with respect to `stdGaussian E` for $t \ge 0$. -/
theorem integrable_ouSemigroup {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ}
    (hf : Integrable f (stdGaussian E)) :
    Integrable (ouSemigroup t f) (stdGaussian E) := by
  let T : E × E → E := fun p ↦ Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2
  have hT : Measurable T := by fun_prop
  have hmap : ((stdGaussian E).prod (stdGaussian E)).map T = stdGaussian E :=
    stdGaussian_map_linear_combination (ou_sq_sum_eq_one ht)
  have hi : Integrable (f ∘ T) ((stdGaussian E).prod (stdGaussian E)) := by
    have hf' : Integrable f (((stdGaussian E).prod (stdGaussian E)).map T) := by rwa [hmap]
    exact hf'.comp_measurable hT
  exact hi.integral_prod_left

/-- **Stationarity of `stdGaussian E`** under the Ornstein--Uhlenbeck semigroup: for $t \ge 0$ and
$f \in L^1(\gamma)$, $\int_E P_t f \, d\gamma = \int_E f \, d\gamma$. -/
theorem integral_ouSemigroup {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ}
    (hf : Integrable f (stdGaussian E)) :
    ∫ x, ouSemigroup t f x ∂stdGaussian E = ∫ x, f x ∂stdGaussian E := by
  let T : E × E → E := fun p ↦ Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2
  have hT : Measurable T := by fun_prop
  have hmap : ((stdGaussian E).prod (stdGaussian E)).map T = stdGaussian E :=
    stdGaussian_map_linear_combination (ou_sq_sum_eq_one ht)
  have hi : Integrable (f ∘ T) ((stdGaussian E).prod (stdGaussian E)) := by
    have hf' : Integrable f (((stdGaussian E).prod (stdGaussian E)).map T) := by rwa [hmap]
    exact hf'.comp_measurable hT
  calc ∫ x, ouSemigroup t f x ∂stdGaussian E
      = ∫ p, f (T p) ∂((stdGaussian E).prod (stdGaussian E)) := (integral_prod (f ∘ T) hi).symm
    _ = ∫ x, f x ∂(((stdGaussian E).prod (stdGaussian E)).map T) :=
        (integral_map hT.aemeasurable (by rw [hmap]; exact hf.aestronglyMeasurable)).symm
    _ = ∫ x, f x ∂stdGaussian E := by rw [hmap]

/-- Polynomial norm powers $z \mapsto \|z\|^p$ are integrable under `stdGaussian E`. -/
theorem integrable_norm_pow_stdGaussian (p : ℕ) :
    Integrable (fun z : E ↦ ‖z‖ ^ p) (stdGaussian E) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simpa using (IsGaussian.memLp_id (stdGaussian E) (p : ℝ≥0∞) (by simp)).integrable_norm_pow hp

/-- Shifted polynomial norm powers $z \mapsto (c + \|z\|)^p$ are integrable under
`stdGaussian E`. -/
theorem integrable_const_add_norm_pow_stdGaussian (p : ℕ) (c : ℝ) :
    Integrable (fun z : E ↦ (c + ‖z‖) ^ p) (stdGaussian E) := by
  induction p with
  | zero => simp
  | succ m ih =>
    have hnorm : Integrable (fun z : E ↦ ‖z‖ * (c + ‖z‖) ^ m) (stdGaussian E) := by
      have hdom : Integrable (fun z : E ↦ (|c| + 1 + ‖z‖) ^ (m + 1)) (stdGaussian E) := by
        have hbinom :
            (fun z : E ↦ (|c| + 1 + ‖z‖) ^ (m + 1)) =
              fun z : E ↦ ∑ j ∈ Finset.range (m + 2),
                ((m + 1).choose j : ℝ) * (|c| + 1) ^ (m + 1 - j) * ‖z‖ ^ j := by
          ext z
          rw [add_comm (|c| + 1) ‖z‖, add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hbinom]
        exact integrable_finsetSum _ fun j _ ↦
          (integrable_norm_pow_stdGaussian j).const_mul _
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg z), abs_pow]
      have h1 : |c + ‖z‖| ≤ |c| + 1 + ‖z‖ := by
        calc |c + ‖z‖| ≤ |c| + ‖z‖ := by simpa using abs_add_le c ‖z‖
          _ ≤ |c| + 1 + ‖z‖ := by linarith
      have h2 : ‖z‖ ≤ |c| + 1 + ‖z‖ := by linarith [abs_nonneg c]
      have h3 : 0 ≤ |c| + 1 + ‖z‖ := by linarith [abs_nonneg c, norm_nonneg z]
      calc ‖z‖ * |c + ‖z‖| ^ m
          ≤ (|c| + 1 + ‖z‖) * (|c| + 1 + ‖z‖) ^ m :=
            mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) h1 m) (pow_nonneg (abs_nonneg _) m) h3
        _ = (|c| + 1 + ‖z‖) ^ (m + 1) := by ring
    have hsplit : (fun z : E ↦ (c + ‖z‖) ^ (m + 1)) =
        fun z : E ↦ c * (c + ‖z‖) ^ m + ‖z‖ * (c + ‖z‖) ^ m := by
      ext z; ring
    rw [hsplit]
    exact (ih.const_mul c).add hnorm

omit [MeasurableSpace E] [BorelSpace E] in
/-- Operator-norm bound on `fderiv ℝ (gradient f)` from a uniform `eucHsSq` bound. -/
theorem norm_fderiv_gradient_le_of_eucHsSq_le {f : E → ℝ} {M : ℝ}
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (y : E) :
    ‖fderiv ℝ (gradient f) y‖ ≤ Real.sqrt M := by
  have hM0 : 0 ≤ M := (TauCeti.PDE.eucHsSq_nonneg _).trans (hH 0)
  have hsq : ‖fderiv ℝ (gradient f) y‖ ^ 2 ≤ Real.sqrt M ^ 2 := by
    rw [Real.sq_sqrt hM0]
    exact (TauCeti.PDE.opNorm_sq_le_eucHsSq _).trans (hH y)
  nlinarith [norm_nonneg (fderiv ℝ (gradient f) y), Real.sqrt_nonneg M]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Lipschitz bound on `gradient f` from a uniform `eucHsSq` Hessian bound. -/
theorem norm_gradient_sub_le_of_eucHsSq_le {f : E → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤ Real.sqrt M * ‖x - y‖ := by
  have hgrad_diff : Differentiable ℝ (gradient f) :=
    (((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      (hf.fderiv_right (m := 1) (by decide))).differentiable one_ne_zero
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hgrad_diff z) (fun z _ ↦ norm_fderiv_gradient_le_of_eucHsSq_le hH z)
    (mem_univ y) (mem_univ x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Linear growth bound on `gradient f` from a uniform `eucHsSq` Hessian bound. -/
theorem norm_gradient_le_of_eucHsSq_le {f : E → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (y : E) :
    ‖gradient f y‖ ≤ ‖gradient f 0‖ + Real.sqrt M * ‖y‖ := by
  have h := norm_gradient_sub_le_of_eucHsSq_le hf hH y 0
  have htri : ‖gradient f y‖ ≤ ‖gradient f 0‖ + ‖gradient f y - gradient f 0‖ := by
    simpa [add_comm] using norm_le_norm_sub_add (gradient f y) (gradient f 0)
  simpa using htri.trans (add_le_add_right h (‖gradient f 0‖))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Quadratic growth bound on $f \in C^2(E, \mathbb{R})$ from a uniform `eucHsSq` Hessian bound. -/
theorem abs_le_quadratic_of_eucHsSq_le {f : E → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (y : E) :
    |f y| ≤ |f 0| + ‖gradient f 0‖ * ‖y‖ + (1 / 2) * (Real.sqrt M + 1) * ‖y‖ ^ 2 := by
  have hM0 : 0 ≤ M := (TauCeti.PDE.eucHsSq_nonneg _).trans (hH 0)
  have hgrad_diff : Differentiable ℝ (gradient f) :=
    (((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      (hf.fderiv_right (m := 1) (by decide))).differentiable one_ne_zero
  let c : ℝ := (Real.sqrt M + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  let f₁ : E → ℝ := fun z ↦ c * f z
  have hf₁ : ContDiff ℝ 2 f₁ := contDiff_const.mul hf
  have hgrad_f₁ : gradient f₁ = c • gradient f := by
    have hd : Differentiable ℝ f := hf.differentiable (by decide)
    refine gradient_eq fun z ↦ ?_
    rw [hasGradientAt_iff_hasFDerivAt, Pi.smul_apply]
    have hclm : InnerProductSpace.toDual ℝ E (c • gradient f z) = c • fderiv ℝ f z := by
      ext v; simp
    rw [hclm]
    exact (hd z).hasFDerivAt.const_mul c
  have hH₁ (z : E) : TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f₁) z) ≤ 1 := by
    rw [hgrad_f₁, fderiv_const_smul (hgrad_diff z), TauCeti.PDE.hsNormSq_smul]
    calc c ^ 2 * TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) z)
        ≤ c ^ 2 * M := mul_le_mul_of_nonneg_left (hH z) (sq_nonneg c)
      _ ≤ c ^ 2 * (Real.sqrt M + 1) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
          nlinarith [Real.sq_sqrt hM0, Real.sqrt_nonneg M]
      _ = 1 := by
          dsimp [c]
          field_simp [show Real.sqrt M + 1 ≠ 0 by positivity]
  have hquad := abs_le_quadratic_of_contDiff_two_eucHsSq_le hf₁ hH₁ y
  have h0 : |f₁ 0| = c * |f 0| := by dsimp [f₁]; rw [abs_mul, abs_of_pos hc_pos]
  have hg0 : ‖gradient f₁ 0‖ = c * ‖gradient f 0‖ := by
    rw [hgrad_f₁, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc_pos.le]
  have hy : |f₁ y| = c * |f y| := by dsimp [f₁]; rw [abs_mul, abs_of_pos hc_pos]
  rw [hy, h0, hg0] at hquad
  have hmul := mul_le_mul_of_nonneg_left hquad (show 0 ≤ Real.sqrt M + 1 by positivity)
  have hcancel : (Real.sqrt M + 1) * c = 1 := mul_inv_cancel₀ (by positivity)
  nlinarith

/-- **Fréchet derivative and gradient integrability** for `ouSemigroup`. -/
theorem hasFDerivAt_ouSemigroup (t : ℝ) {f : E → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (x₀ : E) :
    HasFDerivAt (ouSemigroup t f)
      (Real.exp (-t) •
        ∫ z, fderiv ℝ f (Real.exp (-t) • x₀ + Real.sqrt (1 - Real.exp (-2 * t)) • z)
          ∂stdGaussian E) x₀ ∧
      Integrable
        (fun z ↦ gradient f (Real.exp (-t) • x₀ + Real.sqrt (1 - Real.exp (-2 * t)) • z))
        (stdGaussian E) := by
  have hgnorm := norm_gradient_le_of_eucHsSq_le hf hH
  have hquad := abs_le_quadratic_of_eucHsSq_le hf hH
  let α := Real.exp (-t)
  let σ := Real.sqrt (1 - Real.exp (-2 * t))
  have hdf : Differentiable ℝ f := hf.differentiable (by decide)
  have hgrad_cont : Continuous (gradient f) :=
    (((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      (hf.fderiv_right (m := 1) (by decide))).continuous
  have hfderiv_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
  have hint_norm1 : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) := by
    simpa using integrable_norm_pow_stdGaussian (E := E) 1
  have hint_norm2 : Integrable (fun z : E ↦ ‖z‖ ^ 2) (stdGaussian E) :=
    integrable_norm_pow_stdGaussian (E := E) 2
  let bound : E → ℝ := fun z ↦
    |α| * (‖gradient f 0‖ + Real.sqrt M * (|α| * (‖x₀‖ + 1) + |σ| * ‖z‖))
  have hbound_int : Integrable bound (stdGaussian E) :=
    ((integrable_const _).add
      (((integrable_const _).add (hint_norm1.const_mul |σ|)).const_mul (Real.sqrt M))).const_mul
      |α|
  have hF_int : Integrable (fun z ↦ f (α • x₀ + σ • z)) (stdGaussian E) := by
    let R := |α| * ‖x₀‖
    have hdom : Integrable
        (fun z : E ↦ |f 0| + ‖gradient f 0‖ * (R + |σ| * ‖z‖) +
          (1 / 2) * (Real.sqrt M + 1) * (R + (|σ| + 1) * ‖z‖) ^ 2) (stdGaussian E) := by
      have hsq : Integrable (fun z : E ↦ (R + (|σ| + 1) * ‖z‖) ^ 2) (stdGaussian E) := by
        have hexp : (fun z : E ↦ (R + (|σ| + 1) * ‖z‖) ^ 2) =
            fun z : E ↦ R ^ 2 + (2 * R * (|σ| + 1)) * ‖z‖ + (|σ| + 1) ^ 2 * ‖z‖ ^ 2 := by
          ext z; ring
        rw [hexp]
        exact ((integrable_const _).add (hint_norm1.const_mul _)).add (hint_norm2.const_mul _)
      exact ((integrable_const _).add
        (((integrable_const R).add (hint_norm1.const_mul |σ|)).const_mul _)).add
        (hsq.const_mul _)
    refine hdom.mono' (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have hny : ‖α • x₀ + σ • z‖ ≤ R + |σ| * ‖z‖ := by
      calc ‖α • x₀ + σ • z‖ ≤ ‖α • x₀‖ + ‖σ • z‖ := norm_add_le _ _
        _ = R + |σ| * ‖z‖ := by simp [R, norm_smul]
    have hny2 : ‖α • x₀ + σ • z‖ ≤ R + (|σ| + 1) * ‖z‖ :=
      hny.trans (by nlinarith [norm_nonneg z])
    refine (hquad _).trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hny (norm_nonneg _))) ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hny2 2) (by positivity)
  have hgrad_int : Integrable (fun z ↦ gradient f (α • x₀ + σ • z)) (stdGaussian E) := by
    refine ((integrable_const ‖gradient f 0‖).add
      (((integrable_const (|α| * ‖x₀‖)).add
        (hint_norm1.const_mul |σ|)).const_mul (Real.sqrt M))).mono'
      (hgrad_cont.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    refine (hgnorm _).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg M)) _)
    calc ‖α • x₀ + σ • z‖ ≤ ‖α • x₀‖ + ‖σ • z‖ := norm_add_le _ _
      _ = |α| * ‖x₀‖ + |σ| * ‖z‖ := by simp [norm_smul]
  have hfd_each (x z : E) :
      HasFDerivAt (fun y ↦ f (α • y + σ • z)) (α • fderiv ℝ f (α • x + σ • z)) x := by
    have haff : HasFDerivAt (fun y : E ↦ α • y + σ • z) (α • ContinuousLinearMap.id ℝ E) x := by
      simpa using ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul α).add_const (σ • z)
    refine ((hdf (α • x + σ • z)).hasFDerivAt.comp x haff).congr_fderiv ?_
    ext v
    simp
  have hparam : HasFDerivAt (fun x ↦ ∫ z, f (α • x + σ • z) ∂stdGaussian E)
      (∫ z, α • fderiv ℝ f (α • x₀ + σ • z) ∂stdGaussian E) x₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
      hF_int
      ((hfderiv_cont.comp (by fun_prop)).const_smul α).aestronglyMeasurable
      (ae_of_all _ fun z x hx ↦ ?_)
      hbound_int
      (ae_of_all _ fun z x _ ↦ hfd_each x z)
    rw [norm_smul, Real.norm_eq_abs]
    have hfnorm : ‖fderiv ℝ f (α • x + σ • z)‖ = ‖gradient f (α • x + σ • z)‖ := by
      simp [gradient]
    rw [hfnorm]
    refine mul_le_mul_of_nonneg_left ((hgnorm _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg M)) _)) (abs_nonneg α)
    have hx1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      linarith [norm_le_norm_sub_add x x₀]
    calc ‖α • x + σ • z‖ ≤ ‖α • x‖ + ‖σ • z‖ := norm_add_le _ _
      _ = |α| * ‖x‖ + |σ| * ‖z‖ := by simp [norm_smul]
      _ ≤ |α| * (‖x₀‖ + 1) + |σ| * ‖z‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hx1 (abs_nonneg α)) _
  rw [integral_smul] at hparam
  exact ⟨hparam, hgrad_int⟩

/-- **Gradient commutation** $\nabla(P_t f)(x) = e^{-t} \int_E \nabla f(e^{-t} x +
\sqrt{1 - e^{-2t}} z) \, d\gamma(z)$ for $f \in C^2(E, \mathbb{R})$ with bounded Hessian. -/
theorem gradient_ouSemigroup (t : ℝ) {f : E → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (x : E) :
    gradient (ouSemigroup t f) x =
      Real.exp (-t) •
        ∫ z, gradient f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
          ∂stdGaussian E := by
  obtain ⟨hfd, hgrad_int⟩ := hasFDerivAt_ouSemigroup t hf hH x
  let toVec : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hfd_int :
      Integrable (fun z ↦ fderiv ℝ f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z))
        (stdGaussian E) :=
    ((InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap.integrable_comp
      hgrad_int).congr (ae_of_all _ fun z ↦ by ext v; simp [gradient])
  rw [gradient, hfd.fderiv, map_smul]
  congr 1
  exact (toVec.integral_comp_comm hfd_int).symm

end OUSemigroup

/-! ### 3. Improper Time-Weight Integrals and Bismut Calculus -/

section TimeWeights

private lemma hasDerivAt_neg_exp_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(c⁻¹ * Real.exp (-(c * s)))) (Real.exp (-(c * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(c * s)) (-c) t := by
    refine (((hasDerivAt_id' t).const_mul c).neg).congr_deriv ?_
    ring
  refine (((h1.exp).const_mul c⁻¹).neg).congr_deriv ?_
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0]

private lemma tendsto_neg_exp_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ ↦ -(c⁻¹ * Real.exp (-(c * s)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ -(c * s)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
  simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul c⁻¹).neg

/-- Integrability of $t \mapsto e^{-c t}$ on $(0, \infty)$ for $c > 0$. -/
theorem integrableOn_exp_neg_c_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * t))) (Ioi 0) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hasDerivAt_neg_exp_mul hc t)
    (fun _ _ ↦ (Real.exp_pos _).le) (tendsto_neg_exp_mul_atTop hc)

/-- Exact improper integral $\int_0^\infty e^{-c t} \, dt = c^{-1}$ for $c > 0$. -/
theorem integral_exp_neg_c_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(c * t)) = c⁻¹ := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun t _ ↦ hasDerivAt_neg_exp_mul hc t) (fun _ _ ↦ (Real.exp_pos _).le)
    (tendsto_neg_exp_mul_atTop hc)
  simpa using h

/-- Derivative of $\sigma_t = \sqrt{1 - e^{-2 t}}$ for $t > 0$. -/
theorem hasDerivAt_ouSigma {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * s)))
      (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) t := by
  have hpos : 0 < 1 - Real.exp (-2 * t) := by
    have hlt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).sub
      ((Real.hasDerivAt_exp (-2 * t)).comp t hlin)).congr_deriv ?_
    ring
  refine (h1.sqrt hpos.ne').congr_deriv ?_
  ring

/-- Limit $\lim_{t \to \infty} \sqrt{1 - e^{-2 t}} = 1$. -/
theorem tendsto_ouSigma_atTop :
    Tendsto (fun s : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * s))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ ↦ -2 * s) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by norm_num)
  have h2 : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp h1)
  have h3 := Real.continuous_sqrt.continuousAt.tendsto.comp h2
  simpa [Function.comp_def] using h3

/-- Integrability of the Bismut kernel $e^{-2 t} / \sqrt{1 - e^{-2 t}}$ on $(0, \infty)$. -/
theorem integrableOn_bismut_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t)))
      (Ioi 0) volume := by
  have hcont : Continuous fun s : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * s)) := by fun_prop
  exact integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
    (fun t ht ↦ hasDerivAt_ouSigma ht)
    (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    tendsto_ouSigma_atTop

/-- Exact Bismut kernel integral $\int_0^\infty e^{-2 t} (1 - e^{-2 t})^{-1/2} \, dt = 1$. -/
theorem integral_bismut_Ioi :
    ∫ t in Ioi (0 : ℝ), Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t)) = 1 := by
  have hcont : Continuous fun s : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * s)) := by fun_prop
  have h := integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt
    (fun t ht ↦ hasDerivAt_ouSigma ht)
    (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    tendsto_ouSigma_atTop
  simpa using h

end TimeWeights

section BismutAndIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_norm_sq_real (z : E) :
    HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
  have h1 := ((ContinuousLinearMap.id ℝ E).hasFDerivAt (x := z)).inner ℝ
    ((ContinuousLinearMap.id ℝ E).hasFDerivAt (x := z))
  have h2 : HasFDerivAt (fun x : E ↦ ⟪x, x⟫_ℝ) ((2 : ℝ) • innerSL ℝ z) z :=
    h1.congr_fderiv (by
      ext v
      simp [fderivInnerCLM_apply, real_inner_comm v z]
      ring)
  exact h2.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq x).symm)

private def scaleCLE {σ : ℝ} (hσ : 0 < σ) : E ≃L[ℝ] E where
  toFun z := σ • z
  map_add' x y := smul_add σ x y
  map_smul' r x := smul_comm σ r x
  invFun y := σ⁻¹ • y
  left_inv z := inv_smul_smul₀ hσ.ne' z
  right_inv y := smul_inv_smul₀ hσ.ne' y
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

private lemma map_stdGaussian_affine (α : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : E) :
    (stdGaussian E).map (fun z ↦ α • x + σ • z) =
      volume.withDensity fun y ↦
        ENNReal.ofReal
          (|(LinearMap.det ((scaleCLE (E := E) hσ) : E →ₗ[ℝ] E))⁻¹| *
            (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-‖σ⁻¹ • (y - α • x)‖ ^ 2 / 2)) := by
  let A := scaleCLE (E := E) hσ
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc₀ : 0 ≤ c₀ := by positivity
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  have hmap := Measure.map_affine_withDensity (μ := (volume : Measure E)) A (α • x)
    (fun z ↦ ENNReal.ofReal (c₀ * Real.exp (-‖z‖ ^ 2 / 2)))
  refine Eq.trans ?_ (hmap.trans ?_)
  · rfl
  · congr 1
    ext y
    have hnn : 0 ≤ c₀ * Real.exp (-‖A.symm (y - α • x)‖ ^ 2 / 2) :=
      mul_nonneg hc₀ (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc]
    rfl

private lemma integral_stdGaussian_affine_eq_volume {W₁ : Type*} [NormedAddCommGroup W₁]
    [NormedSpace ℝ W₁] (α : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : E)
    {Φ : E → W₁} (hΦ : Continuous Φ) :
    ∫ z, Φ (α • x + σ • z) ∂stdGaussian E =
      ∫ y,
        (|(LinearMap.det ((scaleCLE (E := E) hσ) : E →ₗ[ℝ] E))⁻¹| *
          (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖σ⁻¹ • (y - α • x)‖ ^ 2 / 2)) • Φ y ∂volume := by
  let kern (y : E) : ℝ :=
    |(LinearMap.det ((scaleCLE (E := E) hσ) : E →ₗ[ℝ] E))⁻¹| *
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖σ⁻¹ • (y - α • x)‖ ^ 2 / 2)
  have hkern_nn (y : E) : 0 ≤ kern y :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (Real.exp_pos _).le
  have hkern_meas : Measurable fun y ↦ ENNReal.ofReal (kern y) := by
    dsimp [kern]; fun_prop
  have haff_meas : Measurable (fun z : E ↦ α • x + σ • z) := by fun_prop
  rw [← integral_map haff_meas.aemeasurable hΦ.aestronglyMeasurable,
    map_stdGaussian_affine α hσ x,
    integral_withDensity_eq_integral_toReal_smul hkern_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (hkern_nn y)])

private lemma integrable_exp_scaled_volume (α : ℝ) {σ : ℝ} (hσ : 0 < σ) (x₀ : E) :
    Integrable (fun y : E ↦ Real.exp (-‖σ⁻¹ • (y - α • x₀)‖ ^ 2 / 8)) volume := by
  have h2σ : 0 < 2 * σ := by positivity
  let A₂ := scaleCLE (E := E) h2σ
  let J₂ : ℝ := |(LinearMap.det (A₂ : E →ₗ[ℝ] E))⁻¹| *
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hdet : LinearMap.det (A₂ : E →ₗ[ℝ] E) ≠ 0 := ((A₂ : E ≃ₗ[ℝ] E).isUnit_det').ne_zero
  have hJ₂_pos : 0 < J₂ := mul_pos (abs_pos.mpr (inv_ne_zero hdet)) (by positivity)
  let w : E → ℝ := fun y ↦ J₂ * Real.exp (-‖(2 * σ)⁻¹ • (y - α • x₀)‖ ^ 2 / 2)
  have hw_cont : Continuous w := by dsimp [w]; fun_prop
  have hw_nn (y : E) : 0 ≤ w y := mul_nonneg hJ₂_pos.le (Real.exp_pos _).le
  have hprob : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (w y)) := by
    rw [← map_stdGaussian_affine α h2σ x₀]
    exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hw_int : Integrable w volume := by
    refine ⟨hw_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hlin : (∫⁻ y, ‖w y‖ₑ ∂volume) =
        (volume.withDensity fun y ↦ ENNReal.ofReal (w y)) Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lintegral_congr fun y ↦ Real.eNorm_of_nonneg (hw_nn y)
    rw [hlin, measure_univ]
    exact ENNReal.one_lt_top
  refine (hw_int.const_mul J₂⁻¹).congr (ae_of_all _ fun y ↦ ?_)
  dsimp [w]
  have harg : -‖(2 * σ)⁻¹ • (y - α • x₀)‖ ^ 2 / 2 = -‖σ⁻¹ • (y - α • x₀)‖ ^ 2 / 8 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_inv, mul_pow, mul_pow,
      sq_abs, sq_abs]
    ring
  rw [harg, ← mul_assoc, inv_mul_cancel₀ hJ₂_pos.ne', one_mul]

/-- **Gaussian Bismut differentiation formula**: for any continuous map $H \colon E \to W$ of at
most linear growth and $\sigma > 0$, the Gaussian convolution
$x \mapsto \int_E H(\alpha x + \sigma z) \, d\gamma(z)$ is Fréchet differentiable with derivative
$v \mapsto \frac{\alpha}{\sigma} \int_E \langle z, v \rangle H(\alpha x + \sigma z) \,
d\gamma(z)$. -/
theorem hasFDerivAt_gaussian_conv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : E → W} (hH_cont : Continuous H)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hH_lin : ∀ y, ‖H y‖ ≤ C₀ + C₁ * ‖y‖)
    (α : ℝ) {σ : ℝ} (hσ : 0 < σ) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ z, H (α • x + σ • z) ∂stdGaussian E)
      ((α / σ) • ∫ z, (innerSL ℝ z).smulRight (H (α • x₀ + σ • z)) ∂stdGaussian E) x₀ := by
  let A := scaleCLE (E := E) hσ
  let J : ℝ := |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| *
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hJ_nn : 0 ≤ J := mul_nonneg (abs_nonneg _) (by positivity)
  let kern (x y : E) : ℝ := J * Real.exp (-‖σ⁻¹ • (y - α • x)‖ ^ 2 / 2)
  have hkern_nn (x y : E) : 0 ≤ kern x y := mul_nonneg hJ_nn (Real.exp_pos _).le
  have hkern_meas (x : E) : Measurable fun y ↦ ENNReal.ofReal (kern x y) := by
    dsimp [kern]; fun_prop
  let F' (x y : E) : E →L[ℝ] W :=
    kern x y • (((α / σ) • innerSL ℝ (σ⁻¹ • (y - α • x))).smulRight (H y))
  have hfd_pt (x y : E) : HasFDerivAt (fun x' ↦ kern x' y • H y) (F' x y) x := by
    have hsub : HasFDerivAt (fun x' : E ↦ y - α • x') (-(α • ContinuousLinearMap.id ℝ E)) x := by
      refine ((hasFDerivAt_const y x).sub
        ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul α)).congr_fderiv ?_
      ext v; simp
    have hnsq : HasFDerivAt (fun x' : E ↦ ‖y - α • x'‖ ^ 2)
        ((-(2 * α)) • innerSL ℝ (y - α • x)) x := by
      refine ((hasFDerivAt_norm_sq_real (y - α • x)).comp x hsub).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, map_neg, map_smul, smul_eq_mul]
      ring
    have hexp_arg : HasFDerivAt (fun x' : E ↦ -‖σ⁻¹ • (y - α • x')‖ ^ 2 / 2)
        ((α / σ) • innerSL ℝ (σ⁻¹ • (y - α • x))) x := by
      have heq_fn : (fun x' : E ↦ -‖σ⁻¹ • (y - α • x')‖ ^ 2 / 2) =
          fun x' : E ↦ -(σ⁻¹ ^ 2 / 2) * ‖y - α • x'‖ ^ 2 := by
        ext x'
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
        ring
      rw [heq_fn]
      refine (hnsq.const_mul (-(σ⁻¹ ^ 2 / 2))).congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
        smul_eq_mul]
      field_simp [hσ.ne']
    have hkern_fd : HasFDerivAt (fun x' : E ↦ kern x' y)
        (kern x y • ((α / σ) • innerSL ℝ (σ⁻¹ • (y - α • x)))) x := by
      dsimp [kern]
      refine (((Real.hasDerivAt_exp _).comp_hasFDerivAt x hexp_arg).const_mul J).congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    refine (hkern_fd.smul_const (H y)).congr_fderiv ?_
    ext v
    simp [F', mul_smul]
  have hint_Hx₀ : Integrable (fun y ↦ kern x₀ y • H y) volume := by
    have hgz : Integrable (fun z ↦ H (α • x₀ + σ • z)) (stdGaussian E) := by
      have h1 : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) := by
        simpa using integrable_norm_pow_stdGaussian (E := E) 1
      refine ((integrable_const (C₀ + C₁ * (|α| * ‖x₀‖))).add
        (h1.const_mul (C₁ * σ))).mono'
        (hH_cont.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      calc ‖H (α • x₀ + σ • z)‖
          ≤ C₀ + C₁ * ‖α • x₀ + σ • z‖ := hH_lin _
        _ ≤ C₀ + C₁ * (|α| * ‖x₀‖ + σ * ‖z‖) := by
            refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC₁) _
            calc ‖α • x₀ + σ • z‖ ≤ ‖α • x₀‖ + ‖σ • z‖ := norm_add_le _ _
              _ = |α| * ‖x₀‖ + σ * ‖z‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hσ.le]
        _ = C₀ + C₁ * (|α| * ‖x₀‖) + C₁ * σ * ‖z‖ := by ring
    have hmap_int : Integrable H ((stdGaussian E).map (fun z ↦ α • x₀ + σ • z)) := by
      rwa [integrable_map_measure hH_cont.aestronglyMeasurable (by fun_prop)]
    rw [map_stdGaussian_affine α hσ x₀,
      integrable_withDensity_iff_integrable_smul₀' (hkern_meas x₀).aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hmap_int
    exact hmap_int.congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (hkern_nn x₀ y)])
  let R : ℝ := σ⁻¹ * |α|
  let A₁ : ℝ := C₀ + C₁ * |α| * (‖x₀‖ + 1)
  let M_const : ℝ := J * (|α| / σ) * (A₁ + 4 * C₁ * σ) * Real.exp (R ^ 2 / 4)
  let bound : E → ℝ := fun y ↦ M_const * Real.exp (-‖σ⁻¹ • (y - α • x₀)‖ ^ 2 / 8)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_scaled_volume α hσ x₀).const_mul M_const
  have hparam : HasFDerivAt (fun x ↦ ∫ y, kern x y • H y ∂volume) (∫ y, F' x₀ y ∂volume) x₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (by dsimp [kern]; fun_prop))
      hint_Hx₀
      (by dsimp [F', kern]; fun_prop)
      (ae_of_all _ fun y x hx ↦ ?_)
      hbound_int
      (ae_of_all _ fun y x _ ↦ hfd_pt x y)
    let u : E := σ⁻¹ • (y - α • x)
    let u₀ : E := σ⁻¹ • (y - α • x₀)
    have hx_lt : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by linarith [norm_le_norm_sub_add x x₀]
    have hy_eq : y = α • x + σ • u := by
      dsimp [u]
      rw [smul_inv_smul₀ hσ.ne', add_sub_cancel]
    have hy_norm : ‖y‖ ≤ |α| * (‖x₀‖ + 1) + σ * ‖u‖ := by
      rw [hy_eq]
      calc ‖α • x + σ • u‖ ≤ ‖α • x‖ + ‖σ • u‖ := norm_add_le _ _
        _ = |α| * ‖x‖ + σ * ‖u‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hσ.le]
        _ ≤ |α| * (‖x₀‖ + 1) + σ * ‖u‖ :=
            add_le_add_left (mul_le_mul_of_nonneg_left hx_le (abs_nonneg α)) _
    have hu_H : ‖u‖ * ‖H y‖ ≤ (A₁ + 4 * C₁ * σ) * Real.exp (‖u‖ ^ 2 / 4) := by
      have ht1 : ‖u‖ ≤ Real.exp (‖u‖ ^ 2 / 4) := by
        have hsq : ‖u‖ ≤ ‖u‖ ^ 2 / 4 + 1 := by nlinarith [sq_nonneg (‖u‖ - 2)]
        exact hsq.trans (Real.add_one_le_exp _)
      have ht2 : ‖u‖ ^ 2 ≤ 4 * Real.exp (‖u‖ ^ 2 / 4) := by
        have hle := Real.add_one_le_exp (‖u‖ ^ 2 / 4)
        linarith
      have hA₁_nn : 0 ≤ A₁ := by positivity
      calc ‖u‖ * ‖H y‖
          ≤ ‖u‖ * (C₀ + C₁ * (|α| * (‖x₀‖ + 1) + σ * ‖u‖)) :=
            mul_le_mul_of_nonneg_left
              ((hH_lin y).trans (add_le_add_right (mul_le_mul_of_nonneg_left hy_norm hC₁) _))
              (norm_nonneg u)
        _ = A₁ * ‖u‖ + (C₁ * σ) * ‖u‖ ^ 2 := by dsimp [A₁]; ring
        _ ≤ A₁ * Real.exp (‖u‖ ^ 2 / 4) + (C₁ * σ) * (4 * Real.exp (‖u‖ ^ 2 / 4)) :=
            add_le_add (mul_le_mul_of_nonneg_left ht1 hA₁_nn)
              (mul_le_mul_of_nonneg_left ht2 (mul_nonneg hC₁ hσ.le))
        _ = (A₁ + 4 * C₁ * σ) * Real.exp (‖u‖ ^ 2 / 4) := by ring
    have hu_diff : ‖u₀ - u‖ ≤ R := by
      have hdiff : u₀ - u = σ⁻¹ • (α • (x - x₀)) := by
        dsimp [u, u₀]
        rw [← smul_sub]
        congr 1
        module
      rw [hdiff, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg α) hx_lt.le) (inv_nonneg.mpr hσ.le)
    have hexp_cmp :
        Real.exp (-‖u‖ ^ 2 / 4) ≤ Real.exp (R ^ 2 / 4) * Real.exp (-‖u₀‖ ^ 2 / 8) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have htri : ‖u₀‖ ≤ ‖u‖ + R := by
        calc ‖u₀‖ ≤ ‖u‖ + ‖u₀ - u‖ := by simpa [add_comm] using norm_le_norm_sub_add u₀ u
          _ ≤ ‖u‖ + R := add_le_add_right hu_diff ‖u‖
      have hsq : ‖u₀‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * R ^ 2 := by
        have h1 : ‖u₀‖ ^ 2 ≤ (‖u‖ + R) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg u₀) htri 2
        nlinarith [sq_nonneg (‖u‖ - R)]
      linarith
    have hnorm_F' : ‖F' x y‖ ≤ kern x y * ((|α| / σ) * (‖u‖ * ‖H y‖)) := by
      dsimp [F']
      rw [norm_smul, Real.norm_of_nonneg (hkern_nn x y)]
      refine mul_le_mul_of_nonneg_left ?_ (hkern_nn x y)
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos hσ, innerSL_apply_norm]
      exact le_of_eq (mul_assoc _ _ _)
    calc ‖F' x y‖
        ≤ (J * Real.exp (-‖u‖ ^ 2 / 2)) * ((|α| / σ) * (‖u‖ * ‖H y‖)) := hnorm_F'
      _ = J * (|α| / σ) * (‖u‖ * ‖H y‖) * Real.exp (-‖u‖ ^ 2 / 2) := by ring
      _ ≤ J * (|α| / σ) * ((A₁ + 4 * C₁ * σ) * Real.exp (‖u‖ ^ 2 / 4)) *
            Real.exp (-‖u‖ ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_H (by positivity)) (Real.exp_pos _).le
      _ = J * (|α| / σ) * (A₁ + 4 * C₁ * σ) * Real.exp (-‖u‖ ^ 2 / 4) := by
          have hexp_mul : Real.exp (‖u‖ ^ 2 / 4) * Real.exp (-‖u‖ ^ 2 / 2) =
              Real.exp (-‖u‖ ^ 2 / 4) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc J * (|α| / σ) * ((A₁ + 4 * C₁ * σ) * Real.exp (‖u‖ ^ 2 / 4)) *
                Real.exp (-‖u‖ ^ 2 / 2)
              = J * (|α| / σ) * (A₁ + 4 * C₁ * σ) *
                  (Real.exp (‖u‖ ^ 2 / 4) * Real.exp (-‖u‖ ^ 2 / 2)) := by ring
            _ = J * (|α| / σ) * (A₁ + 4 * C₁ * σ) * Real.exp (-‖u‖ ^ 2 / 4) := by rw [hexp_mul]
      _ ≤ J * (|α| / σ) * (A₁ + 4 * C₁ * σ) *
            (Real.exp (R ^ 2 / 4) * Real.exp (-‖u₀‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
      _ = bound y := by dsimp [bound, M_const, u₀]; ring
  have hfn_eq : (fun x ↦ ∫ z, H (α • x + σ • z) ∂stdGaussian E) =
      fun x ↦ ∫ y, kern x y • H y ∂volume :=
    funext fun x ↦ integral_stdGaussian_affine_eq_volume α hσ x hH_cont
  have hrhs_eq : ∫ y, F' x₀ y ∂volume =
      (α / σ) • ∫ z, (innerSL ℝ z).smulRight (H (α • x₀ + σ • z)) ∂stdGaussian E := by
    let Φ : E → E →L[ℝ] W := fun y ↦
      ((α / σ) • innerSL ℝ (σ⁻¹ • (y - α • x₀))).smulRight (H y)
    have hΦ_cont : Continuous Φ := by
      have hbil : Continuous fun p : (E →L[ℝ] ℝ) × W ↦ p.1.smulRight p.2 :=
        (ContinuousLinearMap.smulRightL ℝ E W).continuous₂
      exact hbil.comp (((innerSL ℝ).continuous.comp (by fun_prop)).const_smul (α / σ) |>.prodMk
        hH_cont)
    have hcov_Φ := (integral_stdGaussian_affine_eq_volume α hσ x₀ hΦ_cont).symm
    refine hcov_Φ.trans ?_
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp [Φ]
    have hz : σ⁻¹ • (α • x₀ + σ • z - α • x₀) = z := by
      rw [add_sub_cancel_left, inv_smul_smul₀ hσ.ne']
    rw [hz]
    ext v
    simp [mul_smul]
  rwa [← hfn_eq, hrhs_eq] at hparam

/-- **Multivariate Gaussian integration by parts** on `stdGaussian E`: for every differentiable
vector field $V \colon E \to E$ of at most linear growth with bounded Fréchet derivative,
$\int_E \langle z, V(z) \rangle \, d\gamma(z) = \int_E \mathrm{Tr}(D V(z)) \, d\gamma(z)$. -/
theorem integral_inner_stdGaussian_eq_trace {V : E → E} (hV : Differentiable ℝ V)
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hV_lin : ∀ y, ‖V y‖ ≤ C₀ + C₁ * ‖y‖)
    (hdV_bd : ∀ y, ‖fderiv ℝ V y‖ ≤ C₂) :
    ∫ z, ⟪z, V z⟫_ℝ ∂stdGaussian E =
      ∫ z, LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  have hV_cont : Continuous V := hV.continuous
  have hnorm1 : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) := by
    simpa using integrable_norm_pow_stdGaussian (E := E) 1
  have hnorm2 : Integrable (fun z : E ↦ ‖z‖ ^ 2) (stdGaussian E) :=
    integrable_norm_pow_stdGaussian (E := E) 2
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      ∫ z, ⟪z, b i⟫_ℝ * ⟪b i, V z⟫_ℝ ∂stdGaussian E =
        ∫ z, ⟪b i, fderiv ℝ V z (b i)⟫_ℝ ∂stdGaussian E := by
    let H : E → ℝ := fun y ↦ ⟪b i, V y⟫_ℝ
    have hH_cont : Continuous H := continuous_const.inner hV_cont
    have hH_lin (y : E) : ‖H y‖ ≤ C₀ + C₁ * ‖y‖ := by
      rw [Real.norm_eq_abs]
      calc |⟪b i, V y⟫_ℝ| ≤ ‖b i‖ * ‖V y‖ := abs_real_inner_le_norm _ _
        _ = ‖V y‖ := by rw [b.orthonormal.1 i, one_mul]
        _ ≤ C₀ + C₁ * ‖y‖ := hV_lin y
    have hfd_bismut :=
      hasFDerivAt_gaussian_conv hH_cont hC₀ hC₁ hH_lin (1 : ℝ) zero_lt_one (0 : E)
    have hH_int : Integrable (fun z ↦ H ((1 : ℝ) • (0 : E) + (1 : ℝ) • z)) (stdGaussian E) := by
      refine ((integrable_const C₀).add (hnorm1.const_mul C₁)).mono'
        (hH_cont.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      simpa using hH_lin z
    have hfd_pt (x z : E) :
        HasFDerivAt (fun x' ↦ H ((1 : ℝ) • x' + (1 : ℝ) • z))
          ((innerSL ℝ (b i)).comp (fderiv ℝ V ((1 : ℝ) • x + (1 : ℝ) • z))) x := by
      have htr :
          HasFDerivAt (fun x' : E ↦ (1 : ℝ) • x' + (1 : ℝ) • z)
            (ContinuousLinearMap.id ℝ E) x := by
        refine (((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul (1 : ℝ)).add_const
          ((1 : ℝ) • z)).congr_fderiv ?_
        ext w; simp
      have hV' := (hV ((1 : ℝ) • x + (1 : ℝ) • z)).hasFDerivAt.comp x htr
      refine ((innerSL ℝ (b i)).hasFDerivAt.comp x hV').congr_fderiv ?_
      ext w
      simp [real_inner_comm]
    have hfd_direct :
        HasFDerivAt (fun x ↦ ∫ z, H ((1 : ℝ) • x + (1 : ℝ) • z) ∂stdGaussian E)
          (∫ z, (innerSL ℝ (b i)).comp (fderiv ℝ V z) ∂stdGaussian E) (0 : E) := by
      have hmeas_d : AEStronglyMeasurable
          (fun z ↦ (innerSL ℝ (b i)).comp (fderiv ℝ V ((1 : ℝ) • (0 : E) + (1 : ℝ) • z)))
          (stdGaussian E) :=
        ((ContinuousLinearMap.compL ℝ E E ℝ (innerSL ℝ (b i))).continuous.measurable.comp
          ((measurable_fderiv ℝ V).comp (by fun_prop))).aestronglyMeasurable
      have hp := hasFDerivAt_integral_of_dominated_of_fderiv_le
        (s := Metric.ball (0 : E) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
        (Eventually.of_forall fun x ↦ (hH_cont.comp (by fun_prop)).aestronglyMeasurable)
        hH_int hmeas_d
        (ae_of_all _ fun z x _ ↦ by
          calc ‖(innerSL ℝ (b i)).comp (fderiv ℝ V ((1 : ℝ) • x + (1 : ℝ) • z))‖
              ≤ ‖innerSL ℝ (b i)‖ * ‖fderiv ℝ V ((1 : ℝ) • x + (1 : ℝ) • z)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * C₂ := by
                rw [innerSL_apply_norm, b.orthonormal.1 i]
                exact mul_le_mul_of_nonneg_left (hdV_bd _) zero_le_one
            _ = C₂ := one_mul C₂)
        (integrable_const C₂)
        (ae_of_all _ fun z x _ ↦ hfd_pt x z)
      refine hp.congr_fderiv ?_
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp
    have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b i)) (hfd_bismut.unique hfd_direct)
    have hlhs :
        (((1 : ℝ) / (1 : ℝ)) •
          ∫ z, (innerSL ℝ z).smulRight (H ((1 : ℝ) • (0 : E) + (1 : ℝ) • z))
            ∂stdGaussian E) (b i) = ∫ z, ⟪z, b i⟫_ℝ * ⟪b i, V z⟫_ℝ ∂stdGaussian E := by
      simp only [div_self one_ne_zero, one_smul, smul_zero, zero_add]
      have hb_int : Integrable (fun z ↦ (innerSL ℝ z).smulRight (H z)) (stdGaussian E) := by
        refine ((hnorm1.const_mul C₀).add (hnorm2.const_mul C₁)).mono'
          (by
            have hbil := (ContinuousLinearMap.smulRightL ℝ E ℝ).continuous₂
            exact (hbil.comp ((innerSL ℝ).continuous.prodMk hH_cont)).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
        calc ‖z‖ * ‖H z‖ ≤ ‖z‖ * (C₀ + C₁ * ‖z‖) :=
              mul_le_mul_of_nonneg_left (hH_lin z) (norm_nonneg z)
          _ = C₀ * ‖z‖ + C₁ * ‖z‖ ^ 2 := by ring
      have happ := (ContinuousLinearMap.apply ℝ ℝ (b i)).integral_comp_comm hb_int
      refine happ.symm.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
      simp [H]
    have hrhs : (∫ z, (innerSL ℝ (b i)).comp (fderiv ℝ V z) ∂stdGaussian E) (b i) =
        ∫ z, ⟪b i, fderiv ℝ V z (b i)⟫_ℝ ∂stdGaussian E := by
      have hd_int : Integrable (fun z ↦ (innerSL ℝ (b i)).comp (fderiv ℝ V z)) (stdGaussian E) := by
        refine (integrable_const C₂).mono'
          (((ContinuousLinearMap.compL ℝ E E ℝ (innerSL ℝ (b i))).continuous.measurable.comp
            (measurable_fderiv ℝ V)).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        calc ‖(innerSL ℝ (b i)).comp (fderiv ℝ V z)‖
            ≤ ‖innerSL ℝ (b i)‖ * ‖fderiv ℝ V z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * C₂ := by
              rw [innerSL_apply_norm, b.orthonormal.1 i]
              exact mul_le_mul_of_nonneg_left (hdV_bd z) zero_le_one
          _ = C₂ := one_mul C₂
      have happ := (ContinuousLinearMap.apply ℝ ℝ (b i)).integral_comp_comm hd_int
      refine happ.symm.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
      simp
    rwa [hlhs, hrhs] at heq
  have hint_l (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun z ↦ ⟪z, b i⟫_ℝ * ⟪b i, V z⟫_ℝ) (stdGaussian E) := by
    refine ((hnorm1.const_mul C₀).add (hnorm2.const_mul C₁)).mono'
      (((continuous_id.inner continuous_const).mul
        (continuous_const.inner hV_cont)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |⟪z, b i⟫_ℝ| ≤ ‖z‖ := by
      simpa [b.orthonormal.1 i] using abs_real_inner_le_norm z (b i)
    have h2 : |⟪b i, V z⟫_ℝ| ≤ C₀ + C₁ * ‖z‖ := by
      calc |⟪b i, V z⟫_ℝ| ≤ ‖b i‖ * ‖V z‖ := abs_real_inner_le_norm _ _
        _ = ‖V z‖ := by rw [b.orthonormal.1 i, one_mul]
        _ ≤ C₀ + C₁ * ‖z‖ := hV_lin z
    calc |⟪z, b i⟫_ℝ| * |⟪b i, V z⟫_ℝ|
        ≤ ‖z‖ * (C₀ + C₁ * ‖z‖) := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg z)
      _ = C₀ * ‖z‖ + C₁ * ‖z‖ ^ 2 := by ring
  have hint_r (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun z ↦ ⟪b i, fderiv ℝ V z (b i)⟫_ℝ) (stdGaussian E) := by
    refine (integrable_const C₂).mono'
      (((continuous_const.inner ((ContinuousLinearMap.apply ℝ E (b i)).continuous)).measurable.comp
        (measurable_fderiv ℝ V)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have hop := (fderiv ℝ V z).le_opNorm (b i)
    rw [b.orthonormal.1 i, mul_one] at hop
    calc |⟪b i, fderiv ℝ V z (b i)⟫_ℝ|
        ≤ ‖b i‖ * ‖fderiv ℝ V z (b i)‖ := abs_real_inner_le_norm _ _
      _ = ‖fderiv ℝ V z (b i)‖ := by rw [b.orthonormal.1 i, one_mul]
      _ ≤ C₂ := hop.trans (hdV_bd z)
  calc ∫ z, ⟪z, V z⟫_ℝ ∂stdGaussian E
      = ∫ z, (∑ i : Fin (Module.finrank ℝ E), ⟪z, b i⟫_ℝ * ⟪b i, V z⟫_ℝ) ∂stdGaussian E :=
        integral_congr_ae (ae_of_all _ fun z ↦ (b.sum_inner_mul_inner z (V z)).symm)
    _ = ∑ i, ∫ z, ⟪z, b i⟫_ℝ * ⟪b i, V z⟫_ℝ ∂stdGaussian E :=
        integral_finsetSum _ fun i _ ↦ hint_l i
    _ = ∑ i, ∫ z, ⟪b i, fderiv ℝ V z (b i)⟫_ℝ ∂stdGaussian E :=
        Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ = ∫ z, (∑ i : Fin (Module.finrank ℝ E), ⟪b i, fderiv ℝ V z (b i)⟫_ℝ) ∂stdGaussian E :=
        (integral_finsetSum _ fun i _ ↦ hint_r i).symm
    _ = ∫ z, LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap ∂stdGaussian E := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        have htr := LinearMap.trace_adjoint_comp_eq_sum_inner LinearMap.id
          (fderiv ℝ V z).toLinearMap b
        simpa using htr.symm

/-- Bessel's inequality on `L^2(stdGaussian E)` along orthonormal coordinates `⟪z, e_j⟫_ℝ`. -/
theorem sum_sq_integral_coord_mul_stdGaussian_le {ψ : E → ℝ} (hψ : Continuous ψ)
    {B : ℝ} (hB : ∀ z, |ψ z| ≤ B) :
    ∑ j : Fin (Module.finrank ℝ E),
        (∫ z, ⟪z, stdOrthonormalBasis ℝ E j⟫_ℝ * ψ z ∂stdGaussian E) ^ 2 ≤
      ∫ z, ψ z ^ 2 ∂stdGaussian E := by
  have hB0 : 0 ≤ B := (abs_nonneg (ψ 0)).trans (hB 0)
  let e := stdOrthonormalBasis ℝ E
  have hnorm1 : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) := by
    simpa using integrable_norm_pow_stdGaussian (E := E) 1
  have hsmul_int : Integrable (fun z : E ↦ ψ z • z) (stdGaussian E) := by
    refine (hnorm1.const_mul B).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg z)
  let w : E := ∫ z, ψ z • z ∂stdGaussian E
  have hcoord (j : Fin (Module.finrank ℝ E)) :
      ∫ z, ⟪z, e j⟫_ℝ * ψ z ∂stdGaussian E = ⟪e j, w⟫_ℝ := by
    have h1 := (innerSL ℝ (e j)).integral_comp_comm hsmul_int
    refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans h1
    change ⟪z, e j⟫_ℝ * ψ z = innerSL ℝ (e j) (ψ z • z)
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm (e j) z, mul_comm]
  change ∑ j, (∫ z, ⟪z, e j⟫_ℝ * ψ z ∂stdGaussian E) ^ 2 ≤ _
  simp_rw [hcoord]
  rw [e.sum_sq_inner_right w]
  have hw_sq : ‖w‖ ^ 2 = ∫ z, ψ z * ⟪z, w⟫_ℝ ∂stdGaussian E := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [real_inner_comm]
    have h1 := (innerSL ℝ w).integral_comp_comm hsmul_int
    refine h1.symm.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    change innerSL ℝ w (ψ z • z) = ψ z * ⟪z, w⟫_ℝ
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm w z]
  have hiso : ∫ z, ⟪z, w⟫_ℝ ^ 2 ∂stdGaussian E = ‖w‖ ^ 2 :=
    (isProbIsotropicMeasure_stdGaussian E).2.2 w
  have hψ2_int : Integrable (fun z ↦ ψ z ^ 2) (stdGaussian E) := by
    refine (integrable_const (B ^ 2)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
  have hzw_int : Integrable (fun z ↦ ⟪z, w⟫_ℝ ^ 2) (stdGaussian E) := by
    refine ((integrable_norm_pow_stdGaussian (E := E) 2).const_mul (‖w‖ ^ 2)).mono'
      (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z w) 2
    linarith [mul_pow ‖z‖ ‖w‖ 2]
  have hcross_int : Integrable (fun z ↦ ψ z * ⟪z, w⟫_ℝ) (stdGaussian E) := by
    refine (hnorm1.const_mul (B * ‖w‖)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |ψ z| * |⟪z, w⟫_ℝ| ≤ B * (‖z‖ * ‖w‖) :=
          mul_le_mul (hB z) (abs_real_inner_le_norm z w) (abs_nonneg _) hB0
      _ = B * ‖w‖ * ‖z‖ := by ring
  have hmono :
      ∫ z, (2 * (ψ z * ⟪z, w⟫_ℝ) - ⟪z, w⟫_ℝ ^ 2) ∂stdGaussian E ≤
        ∫ z, ψ z ^ 2 ∂stdGaussian E := by
    refine integral_mono ((hcross_int.const_mul 2).sub hzw_int) hψ2_int fun z ↦ ?_
    nlinarith [sq_nonneg (ψ z - ⟪z, w⟫_ℝ)]
  rw [integral_sub (hcross_int.const_mul 2) hzw_int, integral_const_mul, ← hw_sq, hiso] at hmono
  linarith

end BismutAndIBP

end Papers.arxiv_2405_01441
