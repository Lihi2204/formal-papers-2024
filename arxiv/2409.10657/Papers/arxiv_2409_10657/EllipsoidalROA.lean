module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Underapproximating
   Safe Domains of Attraction for Discrete-Time Systems Using Implicit Representations of
   Backward Reachable Sets", arXiv:2409.10657, https://arxiv.org/abs/2409.10657. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2409_10657.MatrixPrelims
public import Papers.arxiv_2409_10657.SafeDOA

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ellipsoidal Initial Safe Regions of Attraction via Quadratic Lyapunov Functions

This module formalizes under standard Lean axioms the quadratic Lyapunov construction of initial
ellipsoidal safe regions of attraction for smooth nonlinear discrete-time systems from
Mohamed Serry and Jun Liu, *Underapproximating Safe Domains of Attraction for Discrete-Time
Systems Using Implicit Representations of Backward Reachable Sets* (`arXiv:2409.10657`).

## Main declarations

- **Linearization at the origin and nonlinear remainder**:
  `jacobianAtZero`, `toEuclideanCLM_jacobianAtZero`, `matVec_jacobianAtZero`,
  `jacobianAtZero_eq_of_hasFDerivAt`, `nonlinearRem`, `add_nonlinearRem`, `nonlinearRem_zero`,
  `quadForm_apply_sub_of_discreteLyapunov`.
- **Symmetric hyper-rectangle neighborhoods and smooth quadratic remainder bounds**:
  `exists_pos_hyperRect_subset`, `exists_quadratic_rem_bound_on_hyperRect`.
- **Ellipsoidal Lyapunov constants and normalized $1$-sublevel representation**:
  `ellipsoidalAlpha`, `ellipsoidalBeta`, `ellipsoidalC1`, `ellipsoidalC2`, `ellipsoidalLevel`,
  `ellipsoidalLyapunovNorm`, `beta_mul_add_alpha_sq_le_of_sq_le_ellipsoidalC1`,
  `sublevelSet_quadForm_subset_hyperRect_of_le_ellipsoidalC2`,
  `sublevelSet_ellipsoidalLyapunovNorm_one_eq`, `quadForm_apply_sub_le_on_hyperRect`.
- **Certified ellipsoidal safe regions of attraction and unconditional existence**:
  `isSafeROA_ellipsoidal`, `isSafeROA_ellipsoidalLevel`, `isSafeROA_ellipsoidal_of_eta_eq_zero`,
  `exists_ellipsoidal_safeROA`, `zero_mem_interior_safeDOA_of_smooth_unitDiskSpectrum`.
- **Two-dimensional positivity boundary witnesses**:
  `ellipsoidal_zero_coord_radius_counterexample`, `ellipsoidal_zero_hessian_bound_alpha_eq_zero`.

## Source correspondence

- Section VI (`\label{sec:EllipsoidalROA}`, Assumption 5 `\label{Assump:fSmooth}`,
  `main.tex`, lines 408–485):
  twice continuously differentiable transition map $f$ with open-unit-disk Jacobian spectrum at the
  origin, decomposition $f(x) = A x + h(x)$ with $A = Df(0)$, discrete-time algebraic Lyapunov
  equation $A^\intercal P A - P = -Q$, candidate quadratic Lyapunov function
  $\nu(x) = x^\intercal P x$, hyper-rectangle
  $\mathcal{B} = [-R_{\mathcal{B}}, R_{\mathcal{B}}] \subseteq \mathcal{X}$, quadratic remainder
  bound $|h(x)| \le \frac{\|x\|^2}{2} \eta_{\mathcal{B}}$ on $\mathcal{B}$, cubic and quartic upper
  bounds with constants $\alpha$, $\beta$, $c_1$, $c_2$, and $c = \min\{c_1, c_2\}$, normalized
  level function $v(x) = \nu(x) / c$, and certified safe region of attraction
  $\mathcal{V} = \{x \in \mathbb{R}^n \mid v(x) \le 1\} \subseteq \mathcal{X}$.
- Section III (Assumption 3 `\label{Assump:0InTheInteriorofD}`, line 247, and Footnote 1, line 258):
  `zero_mem_interior_safeDOA_of_smooth_unitDiskSpectrum` establishes
  $0_n \in \mathrm{int}(\mathcal{D}_0^{\mathcal{X}})$ from $f(0_n) = 0_n$,
  $0_n \in \mathrm{int}(\mathcal{X})$, and Assumption 5.

## Formalization Notes

Two minor positivity boundary conditions in Section VI (`arXiv:2409.10657`, lines 433–479) are
made explicit and accompanied by concrete two-dimensional witnesses satisfying all standing
assumptions:
1. Line 433 writes $R_{\mathcal{B}} \in \mathbb{R}_+^n \setminus \{0_n\}$ rather than componentwise
   strict positivity $R_{\mathcal{B},i} > 0$ for all $i \in [1; n]$. In dimension $n \ge 2$, a
   nonzero nonnegative radius vector with a zero coordinate such as
   $R_{\mathcal{B}} = (1, 0)^\intercal$ gives $c_2 = \min_i R_{\mathcal{B},i}^2 / P^{-1}_{i,i} = 0$,
   so $c = \min\{c_1, c_2\} = 0$ and no sublevel set $\Psi(\nu, c)$ with $c \le c_2$ contains $0_n$
   in its interior (`ellipsoidal_zero_coord_radius_counterexample`). Requiring
   $R_{\mathcal{B},i} > 0$ for all $i$ (which is always achievable when
   $0_n \in \mathrm{int}(\mathcal{X})$ by `exists_pos_hyperRect_subset`) ensures $c_2 > 0$.
2. Line 434 writes $\eta_{\mathcal{B}} \in \mathbb{R}_+^n$ rather than $\eta_{\mathcal{B}} \ne 0_n$.
   When $f$ is linear on $\mathcal{B}$ so that $h = 0$, the choice $\eta_{\mathcal{B}} = 0_n$
   satisfies $|h(x)| \le \frac{\|x\|^2}{2} \eta_{\mathcal{B}}$ while making
   $\alpha = \frac{\|P\|\|\eta_{\mathcal{B}}\|^2}{4\underline{\lambda}(P)} = 0$ and
   $(2\alpha)^2 = 0$ in the denominator of $c_1$ (`ellipsoidal_zero_hessian_bound_alpha_eq_zero`).
   Requiring $\eta_{\mathcal{B}} \ne 0_n$ (as guaranteed with strictly positive coordinates by
   `exists_quadratic_rem_bound_on_hyperRect`) ensures $\alpha > 0$ and $c_1 > 0$, while the purely
   linear case $h = 0$ on $\mathcal{B}$ is handled directly with any $0 < c \le c_2$ by
   `isSafeROA_ellipsoidal_of_eta_eq_zero`.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2409_10657

/-! ### Jacobian at the Origin and Nonlinear Remainder Decomposition -/

/-- Jacobian matrix $Df(0) \in \mathbb{R}^{n \times n}$ of a map $f \colon \mathbb{R}^n \to
\mathbb{R}^n$ at the origin, obtained from the Fréchet derivative `fderiv ℝ f 0` via the canonical
matrix equivalence `Matrix.toEuclideanCLM`. -/
noncomputable def jacobianAtZero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm (fderiv ℝ f 0)

/-- Definitional unfolding of `jacobianAtZero`. -/
theorem jacobianAtZero_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    jacobianAtZero f = (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm (fderiv ℝ f 0) := by
  rfl

/-- Applying `Matrix.toEuclideanCLM` to `jacobianAtZero f` recovers `fderiv ℝ f 0`. -/
@[simp, grind =]
theorem toEuclideanCLM_jacobianAtZero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (jacobianAtZero f) = fderiv ℝ f 0 :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).apply_symm_apply (fderiv ℝ f 0)

private lemma matVec_eq_toEuclideanCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVec A x = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A x := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_matVec]
  rfl

/-- Euclidean matrix-vector multiplication by `jacobianAtZero f` coincides pointwise with
`fderiv ℝ f 0`. -/
@[simp, grind =]
theorem matVec_jacobianAtZero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matVec (jacobianAtZero f) x = fderiv ℝ f 0 x := by
  rw [matVec_eq_toEuclideanCLM_apply, toEuclideanCLM_jacobianAtZero]

/-- Identification of `jacobianAtZero f` from a `HasFDerivAt` witness at the origin. -/
theorem jacobianAtZero_eq_of_hasFDerivAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hf : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A) 0) :
    jacobianAtZero f = A := by
  rw [jacobianAtZero_def, hf.fderiv]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm_apply_apply A

/-- Nonlinear remainder $h(x) = f(x) - Df(0) x$ of $f$ at the origin. -/
noncomputable def nonlinearRem {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f x - matVec (jacobianAtZero f) x

/-- Definitional unfolding of `nonlinearRem`. -/
theorem nonlinearRem_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearRem f x = f x - matVec (jacobianAtZero f) x := by
  rfl

/-- Additive decomposition $Df(0) x + h(x) = f(x)$ into linear part and nonlinear remainder. -/
theorem add_nonlinearRem {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matVec (jacobianAtZero f) x + nonlinearRem f x = f x := by
  rw [nonlinearRem_def, add_sub_cancel]

/-- If the origin is an equilibrium point ($f(0) = 0$), the nonlinear remainder vanishes at $0$. -/
theorem nonlinearRem_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf0 : f 0 = 0) :
    nonlinearRem f 0 = 0 := by
  rw [nonlinearRem_def, hf0, matVec_zero, sub_self]

/-- Perturbed quadratic Lyapunov difference identity along $f(x) = Df(0) x + h(x)$: when $P$ is
symmetric and solves $(Df(0))^\intercal P Df(0) - P = -Q$,
$f(x)^\intercal P f(x) - x^\intercal P x =
  -x^\intercal Q x + 2 x^\intercal (Df(0))^\intercal P h(x) + h(x)^\intercal P h(x)$. -/
theorem quadForm_apply_sub_of_discreteLyapunov {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (hlyap : (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P (f x) - quadForm P x =
      -quadForm Q x +
        2 * inner ℝ x (matVec ((jacobianAtZero f)ᵀ * P) (nonlinearRem f x)) +
        quadForm P (nonlinearRem f x) := by
  simpa only [add_nonlinearRem] using
    quadForm_matVec_add_sub_of_discreteLyapunov hP hlyap x (nonlinearRem f x)

/-! ### Hyper-Rectangle Existence and Smooth Quadratic Remainder Bound -/

/-- Every set $X \subseteq \mathbb{R}^n$ ($n \ge 1$) containing the origin in its topological
interior contains a symmetric closed hyper-rectangle $[-R_{\mathcal{B}}, R_{\mathcal{B}}]$ with
strictly positive coordinate radii $R_{\mathcal{B},i} > 0$. -/
theorem exists_pos_hyperRect_subset {n : ℕ} [NeZero n]
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior X) :
    ∃ rB : EuclideanSpace ℝ (Fin n),
      (∀ i, 0 < rB.ofLp i) ∧ hyperRect (-rB) rB ⊆ X := by
  rcases mem_interior_iff_exists_closedBall.mp hX with ⟨r, hr, hball⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let δ : ℝ := r / √(n : ℝ)
  have hδ_pos : 0 < δ := div_pos hr hsqrt_pos
  let rB : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ δ)
  refine ⟨rB, fun _ ↦ hδ_pos, fun x hx ↦ hball ?_⟩
  rw [mem_hyperRect_iff, vecLe_iff, vecLe_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin n, (x.ofLp i) ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : -δ ≤ x.ofLp i := by simpa [rB] using hx.1 i
          have h2 : x.ofLp i ≤ δ := by simpa [rB] using hx.2 i
          rw [← sq_abs]
          exact sq_le_sq₀ (abs_nonneg _) hδ_pos.le |>.mpr (abs_le.mpr ⟨h1, h2⟩)
      _ = (n : ℝ) * (r / √(n : ℝ)) ^ 2 := by simp [δ]
      _ = (n : ℝ) * (r ^ 2 / (n : ℝ)) := by rw [div_pow, Real.sq_sqrt hn_pos.le]
      _ = r ^ 2 := mul_div_cancel₀ _ hn_pos.ne'
  exact (sq_le_sq₀ (norm_nonneg x) hr.le).mp hsq

private lemma nonneg_of_hasDerivAt_nonneg_Icc (h h' : ℝ → ℝ) (hh0 : h 0 = 0)
    (hh : ∀ t, HasDerivAt h (h' t) t)
    (hh'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h' t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ h t := by
  have hdiff : Differentiable ℝ h := fun s ↦ (hh s).differentiableAt
  have hmono : MonotoneOn h (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s hs ↦ by
        rw [(hh s).deriv]
        exact hh'_nonneg s (interior_subset hs)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  simpa [hh0] using hmono h0_mem ht ht.1

private lemma abs_apply_one_le_of_second_deriv_bound {φ φ' φ'' : ℝ → ℝ} {C : ℝ}
    (hφ0 : φ 0 = 0) (hφ'0 : φ' 0 = 0)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ'' t| ≤ C) :
    |φ 1| ≤ C / 2 := by
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlin_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ C * t) C s := fun s ↦ by
    simpa [mul_one] using (hasDerivAt_id s).const_mul C
  have hu1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ C * t - φ' t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg_Icc (fun s ↦ C * s - φ' s) (fun s ↦ C - φ'' s)
      (by simp [hφ'0]) (fun s ↦ (hlin_deriv s).sub (hφ' s))
      (fun s hs ↦ by linarith [(abs_le.mp (hbound s hs)).2]) ht
  have hu2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ C * t + φ' t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg_Icc (fun s ↦ C * s + φ' s) (fun s ↦ C + φ'' s)
      (by simp [hφ'0]) (fun s ↦ (hlin_deriv s).add (hφ' s))
      (fun s hs ↦ by linarith [(abs_le.mp (hbound s hs)).1]) ht
  have hsq_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ C / 2 * t ^ 2) (C * s) s := fun s ↦ by
    convert (hasDerivAt_pow 2 s).const_mul (C / 2) using 1
    push_cast
    ring
  have hψ1 : 0 ≤ C / 2 * (1 : ℝ) ^ 2 - φ 1 :=
    nonneg_of_hasDerivAt_nonneg_Icc (fun s ↦ C / 2 * s ^ 2 - φ s) (fun s ↦ C * s - φ' s)
      (by simp [hφ0]) (fun s ↦ (hsq_deriv s).sub (hφ s)) hu1 h1_mem
  have hψ2 : 0 ≤ C / 2 * (1 : ℝ) ^ 2 + φ 1 :=
    nonneg_of_hasDerivAt_nonneg_Icc (fun s ↦ C / 2 * s ^ 2 + φ s) (fun s ↦ C * s + φ' s)
      (by simp [hφ0]) (fun s ↦ (hsq_deriv s).add (hφ s)) hu2 h1_mem
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma smul_mem_hyperRect_symm {n : ℕ} {rB x : EuclideanSpace ℝ (Fin n)}
    (hrB : ∀ i, 0 ≤ rB.ofLp i) (hx : x ∈ hyperRect (-rB) rB)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • x ∈ hyperRect (-rB) rB := by
  rw [mem_hyperRect_iff, vecLe_iff, vecLe_iff] at hx ⊢
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 : -rB.ofLp i ≤ x.ofLp i := by simpa using hx.1 i
    have hr : 0 ≤ rB.ofLp i := hrB i
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    change (-rB).ofLp i ≤ (t • x).ofLp i
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · have h2 : x.ofLp i ≤ rB.ofLp i := hx.2 i
    have hr : 0 ≤ rB.ofLp i := hrB i
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    change (t • x).ofLp i ≤ rB.ofLp i
    simp only [PiLp.smul_apply, smul_eq_mul]
    nlinarith

/-- **Quadratic remainder bound on compact symmetric hyper-rectangles**: if $f(0) = 0$ and $f$ is
twice continuously differentiable ($C^2$) on $\mathbb{R}^n$, then for every nonnegative radius
vector $R_{\mathcal{B}} \ge 0$ there exists a vector $\eta_{\mathcal{B}}$ with strictly positive
coordinates $\eta_{\mathcal{B},i} > 0$ such that
$|(f(x) - Df(0) x)_i| \le \frac{\|x\|^2}{2} \eta_{\mathcal{B},i}$ for all
$x \in [-R_{\mathcal{B}}, R_{\mathcal{B}}]$ and all $i$. -/
theorem exists_quadratic_rem_bound_on_hyperRect {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (hf_smooth : ContDiff ℝ 2 f)
    {rB : EuclideanSpace ℝ (Fin n)} (hrB : ∀ i, 0 ≤ rB.ofLp i) :
    ∃ ηB : EuclideanSpace ℝ (Fin n),
      (∀ i, 0 < ηB.ofLp i) ∧
        ∀ x ∈ hyperRect (-rB) rB, ∀ i,
          |(nonlinearRem f x).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB.ofLp i := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := hyperRect (-rB) rB
  have hB_comp : IsCompact B := isCompact_hyperRect (-rB) rB
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B := by
    rw [mem_hyperRect_iff, vecLe_iff, vecLe_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa using neg_nonpos.mpr (hrB i)
    · simpa using hrB i
  have hf_diff0 : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (hf_smooth.differentiable (by decide)).differentiableAt.hasFDerivAt
  have hrem_smooth : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ f y - fderiv ℝ f 0 y) := by
    change ContDiff ℝ 2 (fun y ↦ f y - fderiv ℝ f 0 y)
    exact hf_smooth.sub (fderiv ℝ f 0).contDiff
  have hcoord : ∀ i : Fin n, ∃ ηi : ℝ, 0 < ηi ∧
      ∀ x ∈ B, |(nonlinearRem f x).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηi := fun i ↦ by
    let Li : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Li (f y - fderiv ℝ f 0 y)
    have hg_smooth : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) g :=
      Li.contDiff.comp hrem_smooth
    rcases contDiff_succ_iff_hasFDerivAt.mp hg_smooth with ⟨g', hg'1, hg'⟩
    rcases contDiff_one_iff_hasFDerivAt.mp hg'1 with ⟨g'', hg''_cont, hg''⟩
    have hg0 : g 0 = 0 := by simp [g, hf0]
    have hg'0 : g' 0 = 0 := by
      have hsub := hf_diff0.sub ((fderiv ℝ f 0).hasFDerivAt (x := 0))
      rw [sub_self] at hsub
      have hg_zero_deriv :=
        (Li.hasFDerivAt (x := (f - ⇑(fderiv ℝ f 0)) 0)).comp (0 : EuclideanSpace ℝ (Fin n)) hsub
      rw [ContinuousLinearMap.comp_zero] at hg_zero_deriv
      exact (hg' 0).unique hg_zero_deriv
    rcases hB_comp.exists_isMaxOn ⟨0, h0B⟩ hg''_cont.norm.continuousOn with ⟨y₀, _, hy₀_max⟩
    let ηi : ℝ := ‖g'' y₀‖ + 1
    have hηi_pos : 0 < ηi := by positivity
    refine ⟨ηi, hηi_pos, fun x hx ↦ ?_⟩
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ t • x
    have hγ : ∀ t : ℝ, HasDerivAt γ x t := fun t ↦ by
      simpa [one_smul] using (hasDerivAt_id t).smul_const x
    let φ : ℝ → ℝ := fun t ↦ g (γ t)
    let φ' : ℝ → ℝ := fun t ↦ g' (γ t) x
    let φ'' : ℝ → ℝ := fun t ↦ g'' (γ t) x x
    have hφ0 : φ 0 = 0 := by simp [φ, γ, hg0]
    have hφ'0 : φ' 0 = 0 := by simp [φ', γ, hg'0]
    have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
      (hg' (γ t)).comp_hasDerivAt t (hγ t)
    let evx : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ x
    have hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦
      ((evx.hasFDerivAt (x := g' (γ t))).comp (γ t) (hg'' (γ t))).comp_hasDerivAt t (hγ t)
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ'' t| ≤ ηi * ‖x‖ ^ 2 := fun t ht ↦ by
      have hγ_mem : γ t ∈ B := smul_mem_hyperRect_symm hrB hx ht
      have hnorm_le : ‖g'' (γ t)‖ ≤ ηi :=
        (hy₀_max hγ_mem).trans (by dsimp [ηi]; linarith)
      calc |φ'' t|
          = ‖g'' (γ t) x x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g'' (γ t) x‖ * ‖x‖ := (g'' (γ t) x).le_opNorm x
        _ ≤ (‖g'' (γ t)‖ * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ((g'' (γ t)).le_opNorm x) (norm_nonneg x)
        _ ≤ (ηi * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg x)) (norm_nonneg x)
        _ = ηi * ‖x‖ ^ 2 := by ring
    have hφ1 : |φ 1| ≤ (ηi * ‖x‖ ^ 2) / 2 :=
      abs_apply_one_le_of_second_deriv_bound hφ0 hφ'0 hφ hφ' hbound
    have hφ1_eq : φ 1 = (nonlinearRem f x).ofLp i := by
      dsimp only [φ, γ, g, Li]
      rw [one_smul, nonlinearRem_def, matVec_jacobianAtZero]
      rfl
    rw [← hφ1_eq]
    exact hφ1.trans_eq (by ring)
  choose η hη_pos hη_bound using hcoord
  refine ⟨WithLp.toLp 2 η, fun i ↦ hη_pos i, fun x hx i ↦ hη_bound i x hx⟩

/-! ### Ellipsoidal Lyapunov Constants and Sublevel Representation -/

/-- Quartic remainder coefficient
$\alpha = \frac{\|P\| \|\eta_{\mathcal{B}}\|^2}{4 \underline{\lambda}(P)}$ associated with a
positive-definite matrix $P$ and Hessian remainder bound vector $\eta_{\mathcal{B}}$. -/
noncomputable def ellipsoidalAlpha {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (ηB : EuclideanSpace ℝ (Fin n)) : ℝ :=
  l2OpNorm P * ‖ηB‖ ^ 2 / (4 * minEigenvalue hP.isHermitian.isSymm)

/-- Definitional unfolding of `ellipsoidalAlpha`. -/
theorem ellipsoidalAlpha_def {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (ηB : EuclideanSpace ℝ (Fin n)) :
    ellipsoidalAlpha hP ηB =
      l2OpNorm P * ‖ηB‖ ^ 2 / (4 * minEigenvalue hP.isHermitian.isSymm) := by
  rfl

/-- Nonnegativity of `ellipsoidalAlpha hP ηB`. -/
theorem ellipsoidalAlpha_nonneg {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (ηB : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ellipsoidalAlpha hP ηB :=
  div_nonneg (mul_nonneg (l2OpNorm_nonneg P) (sq_nonneg ‖ηB‖))
    (mul_nonneg (by norm_num) (minEigenvalue_pos hP).le)

/-- Strict positivity of `ellipsoidalAlpha hP ηB` whenever $\eta_{\mathcal{B}} \ne 0$. -/
theorem ellipsoidalAlpha_pos {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {ηB : EuclideanSpace ℝ (Fin n)} (hη : ηB ≠ 0) :
    0 < ellipsoidalAlpha hP ηB := by
  rw [ellipsoidalAlpha_def]
  exact div_pos (mul_pos (l2OpNorm_pos_of_posDef hP) (sq_pos_of_pos (norm_pos_iff.mpr hη)))
    (mul_pos (by norm_num) (minEigenvalue_pos hP))

/-- At $\eta_{\mathcal{B}} = 0$, `ellipsoidalAlpha` vanishes. -/
@[simp]
theorem ellipsoidalAlpha_zero_right {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    ellipsoidalAlpha hP 0 = 0 := by
  simp [ellipsoidalAlpha_def]

/-- Cubic remainder cross-term coefficient
$\beta = \||P^{1/2}| \eta_{\mathcal{B}}\| \, \|P^{1/2} A P^{-1/2}\|$. -/
noncomputable def ellipsoidalBeta {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (ηB : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖matVec (matAbs (posDefSqrt P)) ηB‖ * l2OpNorm (posDefSqrt P * A * posDefInvSqrt P)

/-- Definitional unfolding of `ellipsoidalBeta`. -/
theorem ellipsoidalBeta_def {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (ηB : EuclideanSpace ℝ (Fin n)) :
    ellipsoidalBeta A P ηB =
      ‖matVec (matAbs (posDefSqrt P)) ηB‖ * l2OpNorm (posDefSqrt P * A * posDefInvSqrt P) := by
  rfl

/-- Nonnegativity of `ellipsoidalBeta A P ηB`. -/
theorem ellipsoidalBeta_nonneg {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (ηB : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ellipsoidalBeta A P ηB :=
  mul_nonneg (norm_nonneg _) (l2OpNorm_nonneg _)

/-- Quadratic Lyapunov decrease threshold
$c_1 = \frac{(-\beta + \sqrt{\beta^2 + 4 \alpha d})^2}{(2 \alpha)^2}$. -/
noncomputable def ellipsoidalC1 (α β d : ℝ) : ℝ :=
  (-β + √(β ^ 2 + 4 * α * d)) ^ 2 / (2 * α) ^ 2

/-- Definitional unfolding of `ellipsoidalC1`. -/
theorem ellipsoidalC1_def (α β d : ℝ) :
    ellipsoidalC1 α β d = (-β + √(β ^ 2 + 4 * α * d)) ^ 2 / (2 * α) ^ 2 := by
  rfl

/-- Strict positivity of `ellipsoidalC1 α β d` when $\alpha > 0$, $\beta \ge 0$, and $d > 0$. -/
theorem ellipsoidalC1_pos {α β d : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) :
    0 < ellipsoidalC1 α β d := by
  rw [ellipsoidalC1_def]
  have hlt : β < √(β ^ 2 + 4 * α * d) := by
    calc β
        = √(β ^ 2) := (Real.sqrt_sq hβ).symm
      _ < √(β ^ 2 + 4 * α * d) :=
          Real.sqrt_lt_sqrt (sq_nonneg β) (by linarith [mul_pos hα hd])
  exact div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))

/-- Quadratic root bound: if $\alpha > 0$, $\beta \ge 0$, $d \ge 0$, $s \ge 0$, and
$s^2 \le c_1(\alpha, \beta, d)$, then $\beta s + \alpha s^2 \le d$. -/
theorem beta_mul_add_alpha_sq_le_of_sq_le_ellipsoidalC1 {α β d s : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hle : s ^ 2 ≤ ellipsoidalC1 α β d) :
    β * s + α * s ^ 2 ≤ d := by
  let R : ℝ := √(β ^ 2 + 4 * α * d)
  let r : ℝ := (-β + R) / (2 * α)
  have hdisc_nonneg : 0 ≤ β ^ 2 + 4 * α * d := by positivity
  have hR_sq : R ^ 2 = β ^ 2 + 4 * α * d := Real.sq_sqrt hdisc_nonneg
  have hβ_le_R : β ≤ R := by
    calc β
        = √(β ^ 2) := (Real.sqrt_sq hβ).symm
      _ ≤ R := Real.sqrt_le_sqrt (by linarith [mul_nonneg hα.le hd])
  have hr_nonneg : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hc1_eq : ellipsoidalC1 α β d = r ^ 2 := by
    rw [ellipsoidalC1_def, div_pow]
  have hs_le_r : s ≤ r := (sq_le_sq₀ hs hr_nonneg).mp (hc1_eq ▸ hle)
  have hr_eq : β * r + α * r ^ 2 = d := by
    have hα_ne : α ≠ 0 := hα.ne'
    dsimp only [r]
    field_simp
    nlinarith [hR_sq]
  calc β * s + α * s ^ 2
      ≤ β * r + α * r ^ 2 := by
        gcongr
    _ = d := hr_eq

/-- Hyper-rectangle inclusion threshold
$c_2 = \min_{i \in [1; n]} \frac{R_{\mathcal{B},i}^2}{(P^{-1})_{i,i}}$ in positive dimension $n$. -/
noncomputable def ellipsoidalC2 {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ)
    (rB : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (rB.ofLp i) ^ 2 / P⁻¹ i i)

/-- Definitional unfolding of `ellipsoidalC2`. -/
theorem ellipsoidalC2_def {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ)
    (rB : EuclideanSpace ℝ (Fin n)) :
    ellipsoidalC2 P rB =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (rB.ofLp i) ^ 2 / P⁻¹ i i) := by
  rfl

/-- `ellipsoidalC2 P rB` is bounded above by every coordinate ratio
$R_{\mathcal{B},i}^2 / (P^{-1})_{i,i}$. -/
theorem ellipsoidalC2_le {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ)
    (rB : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ellipsoidalC2 P rB ≤ (rB.ofLp i) ^ 2 / P⁻¹ i i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Nonnegativity of `ellipsoidalC2 P rB` for positive-definite $P$. -/
theorem ellipsoidalC2_nonneg {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (rB : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ellipsoidalC2 P rB := by
  rw [ellipsoidalC2_def, Finset.le_inf'_iff]
  intro i _
  exact div_nonneg (sq_nonneg _) (inv_diag_pos hP i).le

/-- Strict positivity of `ellipsoidalC2 P rB` when $P$ is positive definite and every coordinate
$R_{\mathcal{B},i} > 0$ is strictly positive. -/
theorem ellipsoidalC2_pos {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {rB : EuclideanSpace ℝ (Fin n)} (hrB : ∀ i, 0 < rB.ofLp i) :
    0 < ellipsoidalC2 P rB := by
  rw [ellipsoidalC2_def, Finset.lt_inf'_iff]
  intro i _
  exact div_pos (sq_pos_of_pos (hrB i)) (inv_diag_pos hP i)

/-- Ellipsoidal-to-box inclusion: if $P$ is positive definite, $R_{\mathcal{B}} \ge 0$, and
$c \le c_2(P, R_{\mathcal{B}})$, then $\{x \mid x^\intercal P x \le c\} \subseteq
[-R_{\mathcal{B}}, R_{\mathcal{B}}]$. -/
theorem sublevelSet_quadForm_subset_hyperRect_of_le_ellipsoidalC2 {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {rB : EuclideanSpace ℝ (Fin n)} (hrB : ∀ i, 0 ≤ rB.ofLp i)
    {c : ℝ} (hc : c ≤ ellipsoidalC2 P rB) :
    sublevelSet (quadForm P) c ⊆ hyperRect (-rB) rB := by
  intro x hx
  rw [mem_sublevelSet_iff] at hx
  rw [mem_hyperRect_iff, vecLe_iff, vecLe_iff]
  have habs : ∀ i : Fin n, |x.ofLp i| ≤ rB.ofLp i := fun i ↦
    abs_coord_le_of_quadForm_le_div_inv_diag hP (hrB i)
      (hx.trans (hc.trans (ellipsoidalC2_le P rB i)))
  exact ⟨fun i ↦ by simpa using (abs_le.mp (habs i)).1, fun i ↦ (abs_le.mp (habs i)).2⟩

/-- Combined ellipsoidal level threshold
$c = \min\{c_1(\alpha, \beta, d),\, c_2(P, R_{\mathcal{B}})\}$. -/
noncomputable def ellipsoidalLevel {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (A : Matrix (Fin n) (Fin n) ℝ)
    (rB ηB : EuclideanSpace ℝ (Fin n)) (d : ℝ) : ℝ :=
  min (ellipsoidalC1 (ellipsoidalAlpha hP ηB) (ellipsoidalBeta A P ηB) d)
    (ellipsoidalC2 P rB)

/-- Definitional unfolding of `ellipsoidalLevel`. -/
theorem ellipsoidalLevel_def {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (A : Matrix (Fin n) (Fin n) ℝ)
    (rB ηB : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    ellipsoidalLevel hP A rB ηB d =
      min (ellipsoidalC1 (ellipsoidalAlpha hP ηB) (ellipsoidalBeta A P ηB) d)
        (ellipsoidalC2 P rB) := by
  rfl

/-- Strict positivity of `ellipsoidalLevel` when $R_{\mathcal{B},i} > 0$ for all $i$,
$\eta_{\mathcal{B}} \ne 0$, and $d > 0$. -/
theorem ellipsoidalLevel_pos {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (A : Matrix (Fin n) (Fin n) ℝ)
    {rB ηB : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (hrB : ∀ i, 0 < rB.ofLp i) (hη_ne : ηB ≠ 0) (hd : 0 < d) :
    0 < ellipsoidalLevel hP A rB ηB d :=
  lt_min (ellipsoidalC1_pos (ellipsoidalAlpha_pos hP hη_ne) (ellipsoidalBeta_nonneg A P ηB) hd)
    (ellipsoidalC2_pos hP hrB)

/-- Normalized quadratic level function $v(x) = (x^\intercal P x) / c$ representing the $c$-sublevel
ellipsoid of $P$ as a $1$-sublevel set. -/
noncomputable def ellipsoidalLyapunovNorm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quadForm P x / c

/-- Definitional unfolding of `ellipsoidalLyapunovNorm`. -/
theorem ellipsoidalLyapunovNorm_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidalLyapunovNorm P c x = quadForm P x / c := by
  rfl

/-- `ellipsoidalLyapunovNorm P c` vanishes at the origin. -/
@[simp]
theorem ellipsoidalLyapunovNorm_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    ellipsoidalLyapunovNorm P c 0 = 0 := by
  simp [ellipsoidalLyapunovNorm_def]

/-- For $c > 0$, the $1$-sublevel set of `ellipsoidalLyapunovNorm P c` coincides with the
$c$-sublevel set of `quadForm P`. -/
theorem sublevelSet_ellipsoidalLyapunovNorm_one_eq {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 < c) :
    sublevelSet (ellipsoidalLyapunovNorm P c) 1 = sublevelSet (quadForm P) c := by
  ext x
  simp [ellipsoidalLyapunovNorm_def, div_le_iff₀ hc]

/-- Pointwise quadratic Lyapunov difference upper bound on $[-R_{\mathcal{B}}, R_{\mathcal{B}}]$:
when $(Df(0))^\intercal P Df(0) - P = -Q$ and $|h(x)_i| \le \frac{\|x\|^2}{2} \eta_{\mathcal{B},i}$
on $[-R_{\mathcal{B}}, R_{\mathcal{B}}]$,
$f(x)^\intercal P f(x) - x^\intercal P x \le -\varepsilon \|x\|^2 +
\bigl(\beta \sqrt{x^\intercal P x} + \alpha (x^\intercal P x) -
(\underline{\lambda}(Q) - \varepsilon)\bigr) \|x\|^2$. -/
theorem quadForm_apply_sub_le_on_hyperRect {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q)
    {rB ηB : EuclideanSpace ℝ (Fin n)}
    (hrem : ∀ x ∈ hyperRect (-rB) rB, ∀ i,
      |(nonlinearRem f x).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB.ofLp i)
    (ε : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ hyperRect (-rB) rB) :
    quadForm P (f x) - quadForm P x ≤
      -ε * ‖x‖ ^ 2 +
        (ellipsoidalBeta (jacobianAtZero f) P ηB * √(quadForm P x) +
          ellipsoidalAlpha hP ηB * quadForm P x -
          (minEigenvalue hQ.isHermitian.isSymm - ε)) * ‖x‖ ^ 2 := by
  have hdiff := quadForm_apply_sub_of_discreteLyapunov hP.isHermitian.isSymm hlyap x
  have hQ_low := minEigenvalue_mul_norm_sq_le_quadForm hQ.isHermitian.isSymm x
  have hcubic :=
    two_mul_inner_matVec_transpose_mul_le (A := jacobianAtZero f) hP (hrem x hx)
  have hquartic := quadForm_le_of_abs_coord_le_norm_sq_half hP (hrem x hx)
  rw [ellipsoidalBeta_def, ellipsoidalAlpha_def]
  linarith [
    show l2OpNorm P * ‖ηB‖ ^ 2 *
        (‖x‖ ^ 2 * quadForm P x / (4 * minEigenvalue hP.isHermitian.isSymm)) =
      (l2OpNorm P * ‖ηB‖ ^ 2 / (4 * minEigenvalue hP.isHermitian.isSymm)) *
        quadForm P x * ‖x‖ ^ 2 by ring,
    show √(quadForm P x) * ‖matVec (matAbs (posDefSqrt P)) ηB‖ *
        l2OpNorm (posDefSqrt P * jacobianAtZero f * posDefInvSqrt P) * ‖x‖ ^ 2 =
      (‖matVec (matAbs (posDefSqrt P)) ηB‖ *
        l2OpNorm (posDefSqrt P * jacobianAtZero f * posDefInvSqrt P)) *
        √(quadForm P x) * ‖x‖ ^ 2 by ring]

/-! ### Certified Ellipsoidal Safe ROA and Unconditional Existence Theorems -/

private lemma isSafeROA_sublevelSet_quadForm_of_decrease {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {c ε : ℝ} (hc_pos : 0 < c) (hε_pos : 0 < ε)
    (hVX : sublevelSet (quadForm P) c ⊆ X)
    (hinv : Set.MapsTo f (sublevelSet (quadForm P) c) (sublevelSet (quadForm P) c))
    (hdec : ∀ x ∈ sublevelSet (quadForm P) c,
      quadForm P (f x) - quadForm P x ≤ -ε * ‖x‖ ^ 2) :
    IsSafeROA f X (sublevelSet (quadForm P) c) := by
  let V : Set (EuclideanSpace ℝ (Fin n)) := sublevelSet (quadForm P) c
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior V := by
    refine mem_interior.mpr ⟨{x | quadForm P x < c},
      fun x hx ↦ mem_sublevelSet_iff.mpr hx.le,
      isOpen_lt (continuous_quadForm P) continuous_const, ?_⟩
    simpa [Set.mem_ofPred_eq] using hc_pos
  have htraj_mem : ∀ x ∈ V, ∀ k : ℕ, trajectory f x k ∈ V := by
    intro x hx k
    induction k with
    | zero => simpa only [trajectory_zero] using hx
    | succ k ih => simpa only [trajectory_succ] using hinv ih
  refine isSafeROA_iff.mpr ⟨fun x hx ↦ ?_, h0_int, Set.mapsTo_iff_image_subset.mp hinv⟩
  rw [mem_safeDOA_iff]
  refine ⟨fun k ↦ hVX (htraj_mem x hx k), ?_⟩
  have htel : ∀ K : ℕ,
      ε * ∑ k ∈ Finset.range K, ‖trajectory f x k‖ ^ 2 ≤
        quadForm P x - quadForm P (trajectory f x K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, trajectory_succ]
      have hstep := hdec (trajectory f x K) (htraj_mem x hx K)
      linarith
  have hsum_bdd : ∀ K : ℕ, ∑ k ∈ Finset.range K, ‖trajectory f x k‖ ^ 2 ≤ quadForm P x / ε := by
    intro K
    rw [le_div_iff₀' hε_pos]
    have hnonneg : 0 ≤ quadForm P (trajectory f x K) :=
      quadForm_nonneg hP.posSemidef (trajectory f x K)
    linarith [htel K]
  have hsummable : Summable (fun k : ℕ ↦ ‖trajectory f x k‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ sq_nonneg ‖trajectory f x k‖) hsum_bdd
  have hnorm_sq_zero :
      Filter.Tendsto (fun k : ℕ ↦ ‖trajectory f x k‖ ^ 2) Filter.atTop (nhds 0) :=
    hsummable.tendsto_atTop_zero
  have hnorm_zero :
      Filter.Tendsto (fun k : ℕ ↦ ‖trajectory f x k‖) Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_zero
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg (trajectory f x k))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

/-- **Certified ellipsoidal safe region of attraction**: under the discrete-time Lyapunov equation
$(Df(0))^\intercal P Df(0) - P = -Q$ and quadratic remainder bound on
$[-R_{\mathcal{B}}, R_{\mathcal{B}}] \subseteq X$ with $R_{\mathcal{B},i} > 0$,
$\eta_{\mathcal{B}} \ne 0$, and $0 < \varepsilon < \underline{\lambda}(Q)$, every positive level
$0 < c \le \mathrm{ellipsoidalLevel}$ satisfies both strict quadratic Lyapunov decrease away from
the origin on $\{x \mid v(x) \le 1\}$ and
`IsSafeROA f X (sublevelSet (ellipsoidalLyapunovNorm P c) 1)`. -/
theorem isSafeROA_ellipsoidal {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hf0 : f 0 = 0) (hQ : Q.PosDef) (hP : P.PosDef)
    (hlyap : (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q)
    {rB ηB : EuclideanSpace ℝ (Fin n)}
    (hrB : ∀ i, 0 < rB.ofLp i) (hBX : hyperRect (-rB) rB ⊆ X)
    (hη_ne : ηB ≠ 0)
    (hrem : ∀ x ∈ hyperRect (-rB) rB, ∀ i,
      |(nonlinearRem f x).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB.ofLp i)
    {ε c : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < minEigenvalue hQ.isHermitian.isSymm)
    (hc_pos : 0 < c)
    (hc_le : c ≤ ellipsoidalLevel hP (jacobianAtZero f) rB ηB
      (minEigenvalue hQ.isHermitian.isSymm - ε)) :
    (∀ x ∈ sublevelSet (ellipsoidalLyapunovNorm P c) 1,
      x ≠ 0 → quadForm P (f x) - quadForm P x < 0) ∧
      IsSafeROA f X (sublevelSet (ellipsoidalLyapunovNorm P c) 1) := by
  have hsub_eq : sublevelSet (ellipsoidalLyapunovNorm P c) 1 = sublevelSet (quadForm P) c :=
    sublevelSet_ellipsoidalLyapunovNorm_one_eq P hc_pos
  rw [hsub_eq]
  have hc_le_c1 : c ≤ ellipsoidalC1 (ellipsoidalAlpha hP ηB)
      (ellipsoidalBeta (jacobianAtZero f) P ηB)
      (minEigenvalue hQ.isHermitian.isSymm - ε) :=
    hc_le.trans (min_le_left _ _)
  have hc_le_c2 : c ≤ ellipsoidalC2 P rB :=
    hc_le.trans (min_le_right _ _)
  have hVB : sublevelSet (quadForm P) c ⊆ hyperRect (-rB) rB :=
    sublevelSet_quadForm_subset_hyperRect_of_le_ellipsoidalC2 hP (fun i ↦ (hrB i).le) hc_le_c2
  have hd_pos : 0 < minEigenvalue hQ.isHermitian.isSymm - ε := sub_pos.mpr hε_lt
  have hα_pos : 0 < ellipsoidalAlpha hP ηB := ellipsoidalAlpha_pos hP hη_ne
  have hβ_nonneg : 0 ≤ ellipsoidalBeta (jacobianAtZero f) P ηB :=
    ellipsoidalBeta_nonneg (jacobianAtZero f) P ηB
  have hdec : ∀ x ∈ sublevelSet (quadForm P) c,
      quadForm P (f x) - quadForm P x ≤ -ε * ‖x‖ ^ 2 := by
    intro x hx
    have hxB : x ∈ hyperRect (-rB) rB := hVB hx
    have hquad_nonneg : 0 ≤ quadForm P x := quadForm_nonneg hP.posSemidef x
    have hsq_sqrt : (√(quadForm P x)) ^ 2 = quadForm P x := Real.sq_sqrt hquad_nonneg
    have hroot := beta_mul_add_alpha_sq_le_of_sq_le_ellipsoidalC1 hα_pos hβ_nonneg hd_pos.le
      (Real.sqrt_nonneg _) (by rw [hsq_sqrt]; exact (mem_sublevelSet_iff.mp hx).trans hc_le_c1)
    rw [hsq_sqrt] at hroot
    have hpt := quadForm_apply_sub_le_on_hyperRect hP hQ hlyap hrem ε hxB
    have hcoeff_nonpos :
        ellipsoidalBeta (jacobianAtZero f) P ηB * √(quadForm P x) +
          ellipsoidalAlpha hP ηB * quadForm P x -
          (minEigenvalue hQ.isHermitian.isSymm - ε) ≤ 0 := by linarith
    have hprod_nonpos :
        (ellipsoidalBeta (jacobianAtZero f) P ηB * √(quadForm P x) +
          ellipsoidalAlpha hP ηB * quadForm P x -
          (minEigenvalue hQ.isHermitian.isSymm - ε)) * ‖x‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos (sq_nonneg ‖x‖)
    linarith
  have hstrict : ∀ x ∈ sublevelSet (quadForm P) c,
      x ≠ 0 → quadForm P (f x) - quadForm P x < 0 := by
    intro x hx hx_ne
    have hpos : 0 < ε * ‖x‖ ^ 2 := mul_pos hε_pos (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))
    linarith [hdec x hx]
  have hinv : Set.MapsTo f (sublevelSet (quadForm P) c) (sublevelSet (quadForm P) c) := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx_ne
    · rw [hf0, mem_sublevelSet_iff, quadForm_zero]
      exact hc_pos.le
    · rw [mem_sublevelSet_iff]
      linarith [hstrict x hx hx_ne, mem_sublevelSet_iff.mp hx]
  exact ⟨hstrict,
    isSafeROA_sublevelSet_quadForm_of_decrease hP hc_pos hε_pos (hVB.trans hBX) hinv hdec⟩

/-- Direct specialization of `isSafeROA_ellipsoidal` at the canonical threshold
$c = \mathrm{ellipsoidalLevel}$. -/
theorem isSafeROA_ellipsoidalLevel {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hf0 : f 0 = 0) (hQ : Q.PosDef) (hP : P.PosDef)
    (hlyap : (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q)
    {rB ηB : EuclideanSpace ℝ (Fin n)}
    (hrB : ∀ i, 0 < rB.ofLp i) (hBX : hyperRect (-rB) rB ⊆ X)
    (hη_ne : ηB ≠ 0)
    (hrem : ∀ x ∈ hyperRect (-rB) rB, ∀ i,
      |(nonlinearRem f x).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB.ofLp i)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < minEigenvalue hQ.isHermitian.isSymm) :
    let c := ellipsoidalLevel hP (jacobianAtZero f) rB ηB
      (minEigenvalue hQ.isHermitian.isSymm - ε)
    (∀ x ∈ sublevelSet (ellipsoidalLyapunovNorm P c) 1,
      x ≠ 0 → quadForm P (f x) - quadForm P x < 0) ∧
      IsSafeROA f X (sublevelSet (ellipsoidalLyapunovNorm P c) 1) :=
  isSafeROA_ellipsoidal hf0 hQ hP hlyap hrB hBX hη_ne hrem hε_pos hε_lt
    (ellipsoidalLevel_pos hP (jacobianAtZero f) hrB hη_ne (sub_pos.mpr hε_lt)) le_rfl

/-- **Zero-remainder linear companion**: if $f$ coincides with its linearization $Df(0)$ on
$[-R_{\mathcal{B}}, R_{\mathcal{B}}] \subseteq X$ (so `nonlinearRem f x = 0` on
$[-R_{\mathcal{B}}, R_{\mathcal{B}}]$), then for every $0 < c \le c_2(P, R_{\mathcal{B}})$,
$\{x \mid v(x) \le 1\}$ is a safe region of attraction within $X$. -/
theorem isSafeROA_ellipsoidal_of_eta_eq_zero {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hP : P.PosDef)
    (hlyap : (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q)
    {rB : EuclideanSpace ℝ (Fin n)}
    (hrB : ∀ i, 0 ≤ rB.ofLp i) (hBX : hyperRect (-rB) rB ⊆ X)
    (hrem : ∀ x ∈ hyperRect (-rB) rB, nonlinearRem f x = 0)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ ellipsoidalC2 P rB) :
    IsSafeROA f X (sublevelSet (ellipsoidalLyapunovNorm P c) 1) := by
  rw [sublevelSet_ellipsoidalLyapunovNorm_one_eq P hc_pos]
  have hVB : sublevelSet (quadForm P) c ⊆ hyperRect (-rB) rB :=
    sublevelSet_quadForm_subset_hyperRect_of_le_ellipsoidalC2 hP hrB hc_le
  have hlam_pos : 0 < minEigenvalue hQ.isHermitian.isSymm := minEigenvalue_pos hQ
  have hdec : ∀ x ∈ sublevelSet (quadForm P) c,
      quadForm P (f x) - quadForm P x ≤ -minEigenvalue hQ.isHermitian.isSymm * ‖x‖ ^ 2 := by
    intro x hx
    have h0 : nonlinearRem f x = 0 := hrem x (hVB hx)
    have hdiff := quadForm_apply_sub_of_discreteLyapunov hP.isHermitian.isSymm hlyap x
    rw [h0, matVec_zero, inner_zero_right, mul_zero, quadForm_zero, add_zero, add_zero] at hdiff
    linarith [minEigenvalue_mul_norm_sq_le_quadForm hQ.isHermitian.isSymm x]
  have hinv : Set.MapsTo f (sublevelSet (quadForm P) c) (sublevelSet (quadForm P) c) := by
    intro x hx
    rw [mem_sublevelSet_iff]
    have hnonpos : -minEigenvalue hQ.isHermitian.isSymm * ‖x‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) (sq_nonneg ‖x‖)
    linarith [hdec x hx, mem_sublevelSet_iff.mp hx]
  exact isSafeROA_sublevelSet_quadForm_of_decrease hP hc_pos hlam_pos (hVB.trans hBX) hinv hdec

/-- **Unconditional existence of an ellipsoidal safe region of attraction**: if $f(0) = 0$,
$0 \in \mathrm{int}(X)$, $f$ is $C^2$ on $\mathbb{R}^n$, and all complex eigenvalues of $Df(0)$ lie
in the open unit disk, then for every positive-definite matrix $Q$ there exist a positive-definite
Lyapunov matrix $P$, strictly positive box radius $R_{\mathcal{B}}$, strictly positive remainder
bound $\eta_{\mathcal{B}}$, and parameter $0 < \varepsilon < \underline{\lambda}(Q)$ such that the
resulting $1$-sublevel ellipsoid of `ellipsoidalLyapunovNorm` at `ellipsoidalLevel` is a certified
safe region of attraction within $X$. -/
theorem exists_ellipsoidal_safeROA {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (hf0 : f 0 = 0) (hX : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior X)
    (hf_smooth : ContDiff ℝ 2 f) (hspec : HasUnitDiskSpectrum (jacobianAtZero f))
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
      (rB ηB : EuclideanSpace ℝ (Fin n)) (ε : ℝ),
      (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q ∧
      (∀ i, 0 < rB.ofLp i) ∧
      hyperRect (-rB) rB ⊆ X ∧
      (∀ i, 0 < ηB.ofLp i) ∧
      (∀ x ∈ hyperRect (-rB) rB, ∀ i,
        |(nonlinearRem f x).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB.ofLp i) ∧
      0 < ε ∧
      ε < minEigenvalue hQ.isHermitian.isSymm ∧
      0 < ellipsoidalLevel hP (jacobianAtZero f) rB ηB
        (minEigenvalue hQ.isHermitian.isSymm - ε) ∧
      IsSafeROA f X
        (sublevelSet (ellipsoidalLyapunovNorm P
          (ellipsoidalLevel hP (jacobianAtZero f) rB ηB
            (minEigenvalue hQ.isHermitian.isSymm - ε))) 1) := by
  rcases (existsUnique_posDef_discreteLyapunov hspec hQ).exists with ⟨P, hP, hlyap⟩
  rcases exists_pos_hyperRect_subset hX with ⟨rB, hrB, hBX⟩
  rcases exists_quadratic_rem_bound_on_hyperRect hf0 hf_smooth (fun i ↦ (hrB i).le) with
    ⟨ηB, hηB, hrem⟩
  have hη_ne : ηB ≠ 0 := by
    intro h0
    have h00 : ηB.ofLp 0 = 0 := by simp [h0]
    exact (hηB 0).ne' h00
  let ε : ℝ := minEigenvalue hQ.isHermitian.isSymm / 2
  have hlam_pos : 0 < minEigenvalue hQ.isHermitian.isSymm := minEigenvalue_pos hQ
  have hε_pos : 0 < ε := half_pos hlam_pos
  have hε_lt : ε < minEigenvalue hQ.isHermitian.isSymm := half_lt_self hlam_pos
  have hc_pos : 0 < ellipsoidalLevel hP (jacobianAtZero f) rB ηB
      (minEigenvalue hQ.isHermitian.isSymm - ε) :=
    ellipsoidalLevel_pos hP (jacobianAtZero f) hrB hη_ne (sub_pos.mpr hε_lt)
  have hROA := (isSafeROA_ellipsoidalLevel hf0 hQ hP hlyap hrB hBX hη_ne hrem hε_pos hε_lt).2
  exact ⟨P, hP, rB, ηB, ε, hlyap, hrB, hBX, hηB, hrem, hε_pos, hε_lt, hc_pos, hROA⟩

/-- Under $f(0) = 0$, $0 \in \mathrm{int}(X)$, $f \in C^2$, and open-unit-disk spectrum of $Df(0)$,
the origin automatically lies in the topological interior of the safe domain of attraction
`safeDOA f X`. -/
theorem zero_mem_interior_safeDOA_of_smooth_unitDiskSpectrum {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (hf0 : f 0 = 0) (hX : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior X)
    (hf_smooth : ContDiff ℝ 2 f) (hspec : HasUnitDiskSpectrum (jacobianAtZero f)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (safeDOA f X) := by
  rcases exists_ellipsoidal_safeROA hf0 hX hf_smooth hspec 1 Matrix.PosDef.one with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hROA⟩
  exact hROA.zero_mem_interior_safeDOA

/-! ### Two-Dimensional Standing-Assumption-Compliant Positivity Boundary Witnesses -/

private lemma posDef_smul_one {n : ℕ} {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.isSymm_one.smul a
  · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hpos : 0 < star x ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x :=
      Matrix.PosDef.one.dotProduct_mulVec_pos hx
    rw [Matrix.one_mulVec] at hpos
    exact mul_pos ha hpos

private lemma toEuclideanCLM_smul_one {n : ℕ} (a : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (a • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [map_smul, map_one]
  rfl

private lemma discreteLyapunov_half_four_thirds {n : ℕ} :
    (((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ *
        ((4 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) -
      ((4 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      -(1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
    norm_num
  · simp [hij]

private lemma hasUnitDiskSpectrum_of_discreteLyapunov_eq {n : ℕ}
    {A P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : Aᵀ * P * A - P = -Q) :
    HasUnitDiskSpectrum A := by
  refine hasUnitDiskSpectrum_of_posDef_discreteLyapunov hP ?_
  have heq : P - Aᵀ * P * A = Q := by
    calc P - Aᵀ * P * A
        = -(Aᵀ * P * A - P) := (neg_sub _ _).symm
      _ = -(-Q) := by rw [hlyap]
      _ = Q := neg_neg Q
  exact heq ▸ hQ

/-- Concrete two-dimensional nonlinear system $f(x_0, x_1) = (x_0/2 + x_0^2/4,\, x_1/2 + x_1^2/4)$
on $X = [-1, 1]^2$ satisfying all standing assumptions ($f(0) = 0$, $0 \in \mathrm{int}(X)$,
$0 \in \mathrm{int}(\mathcal{D}_0^{\mathcal{X}})$, $f \in C^2$, open-unit-disk Jacobian spectrum,
and $Q = I_2$, $P = \frac{4}{3} I_2$ solving $(Df(0))^\intercal P Df(0) - P = -Q$) for which the
nonzero nonnegative box radius $R_{\mathcal{B}} = (1, 0)^\intercal \in \mathbb{R}_+^2 \setminus
\{0_2\}$ satisfies $[-R_{\mathcal{B}}, R_{\mathcal{B}}] \subseteq X$ yet yields
$c_2(P, R_{\mathcal{B}}) = 0$, so no sublevel set $\{x \mid x^\intercal P x \le c\}$ with
$c \le c_2(P, R_{\mathcal{B}})$ is a safe region of attraction. -/
theorem ellipsoidal_zero_coord_radius_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 (fun i ↦ x.ofLp i / 2 + (x.ofLp i) ^ 2 / 4)
    let ones2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let X : Set (EuclideanSpace ℝ (Fin 2)) := hyperRect (-ones2) ones2
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (4 / 3 : ℝ) • 1
    let rB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    f 0 = 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior X ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (safeDOA f X) ∧
      ContDiff ℝ 2 f ∧
      HasUnitDiskSpectrum (jacobianAtZero f) ∧
      Q.PosDef ∧
      P.PosDef ∧
      (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q ∧
      ((∀ i, 0 ≤ rB.ofLp i) ∧ rB ≠ 0) ∧
      hyperRect (-rB) rB ⊆ X ∧
      ellipsoidalC2 P rB = 0 ∧
      ∀ c ≤ ellipsoidalC2 P rB, ¬ IsSafeROA f X (sublevelSet (quadForm P) c) := by
  intro f ones2 X Q P rB
  have hf0 : f 0 = 0 := by
    ext i
    simp [f]
  have hones_pos : ∀ i : Fin 2, 0 < ones2.ofLp i := fun i ↦ by
    fin_cases i <;> simp [ones2]
  have h0X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior X :=
    zero_mem_interior_hyperRect_symm hones_pos
  have hf_smooth : ContDiff ℝ 2 f := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    have hi : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
      contDiff_piLp_apply (p := 2) (i := i)
    exact (hi.div_const 2).add ((hi.pow 2).div_const 4)
  have hf_fderiv : HasFDerivAt f
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 := by
    rw [toEuclideanCLM_smul_one]
    let q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 (fun i ↦ (1 / 4 : ℝ) * (x.ofLp i) ^ 2)
    have hfeq : f = (fun x ↦ (1 / 2 : ℝ) • x) + q := by
      ext x i
      simp [f, q]
      ring
    have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 :=
      (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).const_smul (1 / 2 : ℝ)
    have hq :
        HasFDerivAt q
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
      rw [← hasFDerivWithinAt_univ]
      refine (hasFDerivWithinAt_piLp 2).mpr fun i ↦ ?_
      rw [hasFDerivWithinAt_univ]
      have hi := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : EuclideanSpace ℝ (Fin 2)) i
      have hpow := (hi.pow 2).const_mul (1 / 4 : ℝ)
      simpa [q] using hpow
    have hadd := hlin.add hq
    rw [add_zero, ← hfeq] at hadd
    exact hadd
  have hJ : jacobianAtZero f = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    jacobianAtZero_eq_of_hasFDerivAt hf_fderiv
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hP : P.PosDef := posDef_smul_one (by norm_num : (0 : ℝ) < 4 / 3)
  have hlyap : (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q := by
    rw [hJ]
    exact discreteLyapunov_half_four_thirds
  have hspec : HasUnitDiskSpectrum (jacobianAtZero f) :=
    hasUnitDiskSpectrum_of_discreteLyapunov_eq hP hQ hlyap
  have h0D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (safeDOA f X) :=
    zero_mem_interior_safeDOA_of_smooth_unitDiskSpectrum hf0 h0X hf_smooth hspec
  have hrB_nonneg : ∀ i : Fin 2, 0 ≤ rB.ofLp i := fun i ↦ by
    fin_cases i <;> simp [rB]
  have hrB_ne : rB ≠ 0 := by
    intro h0
    have h00 : rB.ofLp 0 = 0 := by simp [h0]
    simp [rB] at h00
  have hBX : hyperRect (-rB) rB ⊆ X := by
    intro x hx
    rw [mem_hyperRect_iff, vecLe_iff, vecLe_iff] at hx ⊢
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1 := hx.1 i
      fin_cases i <;> simp [rB, ones2] at h1 ⊢ <;> linarith
    · have h2 := hx.2 i
      fin_cases i <;> simp [rB, ones2] at h2 ⊢ <;> linarith
  have hc2_zero : ellipsoidalC2 P rB = 0 := by
    refine le_antisymm ?_ (ellipsoidalC2_nonneg hP rB)
    calc ellipsoidalC2 P rB
        ≤ (rB.ofLp 1) ^ 2 / P⁻¹ 1 1 := ellipsoidalC2_le P rB 1
      _ = 0 := by simp [rB]
  have hnot_roa : ∀ c ≤ ellipsoidalC2 P rB, ¬ IsSafeROA f X (sublevelSet (quadForm P) c) := by
    intro c hc hROA
    rw [hc2_zero] at hc
    rcases mem_interior_iff_exists_closedBall.mp hROA.zero_mem_interior with ⟨r, hr, hball⟩
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    let v : EuclideanSpace ℝ (Fin 2) := r • e0
    have hv_mem : v ∈ Metric.closedBall 0 r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        he0_norm, mul_one]
    have hv_le : quadForm P v ≤ c := mem_sublevelSet_iff.mp (hball hv_mem)
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv0 : v.ofLp 0 = 0 := by simp [h0]
      have hv0' : v.ofLp 0 = r := by simp [v, e0]
      linarith
    linarith [quadForm_pos hP hv_ne]
  exact ⟨hf0, h0X, h0D, hf_smooth, hspec, hQ, hP, hlyap, ⟨hrB_nonneg, hrB_ne⟩,
    hBX, hc2_zero, hnot_roa⟩

/-- Concrete two-dimensional linear contraction $f(x) = \frac{1}{2} x$ on $X = [-1, 1]^2$
satisfying all standing assumptions ($f(0) = 0$, $0 \in \mathrm{int}(X)$,
$0 \in \mathrm{int}(\mathcal{D}_0^{\mathcal{X}})$, $f \in C^2$, open-unit-disk Jacobian spectrum,
$Q = I_2$, and $P = \frac{4}{3} I_2$ solving $(Df(0))^\intercal P Df(0) - P = -Q$) for which the
nonnegative remainder bound $\eta_{\mathcal{B}} = 0 \in \mathbb{R}_+^2$ satisfies
$|h(x)_i| \le \frac{\|x\|^2}{2} \eta_{\mathcal{B},i}$ on $[-R_{\mathcal{B}}, R_{\mathcal{B}}]$
while making $(2 \alpha)^2 = 0$ in the denominator of $c_1$. -/
theorem ellipsoidal_zero_hessian_bound_alpha_eq_zero :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
    let ones2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let X : Set (EuclideanSpace ℝ (Fin 2)) := hyperRect (-ones2) ones2
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (4 / 3 : ℝ) • 1
    let rB : EuclideanSpace ℝ (Fin 2) := ones2
    let ηB : EuclideanSpace ℝ (Fin 2) := 0
    f 0 = 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior X ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (safeDOA f X) ∧
      ContDiff ℝ 2 f ∧
      HasUnitDiskSpectrum (jacobianAtZero f) ∧
      Q.PosDef ∧
      ∃ hP : P.PosDef,
        (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q ∧
        (∀ i, 0 < rB.ofLp i) ∧
        hyperRect (-rB) rB ⊆ X ∧
        (∀ i, 0 ≤ ηB.ofLp i) ∧
        (∀ x ∈ hyperRect (-rB) rB, ∀ i,
          |(nonlinearRem f x).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB.ofLp i) ∧
        (2 * ellipsoidalAlpha hP ηB) ^ 2 = 0 := by
  intro f ones2 X Q P rB ηB
  have hf0 : f 0 = 0 := by simp [f]
  have hones_pos : ∀ i : Fin 2, 0 < ones2.ofLp i := fun i ↦ by
    fin_cases i <;> simp [ones2]
  have h0X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior X :=
    zero_mem_interior_hyperRect_symm hones_pos
  have hf_smooth : ContDiff ℝ 2 f :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).contDiff
  have hf_fderiv : HasFDerivAt f
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 := by
    rw [toEuclideanCLM_smul_one]
    exact (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).const_smul (1 / 2 : ℝ)
  have hJ : jacobianAtZero f = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    jacobianAtZero_eq_of_hasFDerivAt hf_fderiv
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hP : P.PosDef := posDef_smul_one (by norm_num : (0 : ℝ) < 4 / 3)
  have hlyap : (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q := by
    rw [hJ]
    exact discreteLyapunov_half_four_thirds
  have hspec : HasUnitDiskSpectrum (jacobianAtZero f) :=
    hasUnitDiskSpectrum_of_discreteLyapunov_eq hP hQ hlyap
  have h0D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (safeDOA f X) :=
    zero_mem_interior_safeDOA_of_smooth_unitDiskSpectrum hf0 h0X hf_smooth hspec
  have hη_nonneg : ∀ i : Fin 2, 0 ≤ ηB.ofLp i := fun i ↦ by simp [ηB]
  have hrem : ∀ x ∈ hyperRect (-rB) rB, ∀ i,
      |(nonlinearRem f x).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB.ofLp i := by
    intro x _ i
    have hrem_eq : nonlinearRem f x = 0 := by
      rw [nonlinearRem_def, hJ, smul_matVec, matVec_one]
      exact sub_self _
    simp [hrem_eq, ηB]
  have hα_sq_zero : (2 * ellipsoidalAlpha hP ηB) ^ 2 = 0 := by
    simp [ηB]
  exact ⟨hf0, h0X, h0D, hf_smooth, hspec, hQ,
    ⟨hP, hlyap, hones_pos, Set.Subset.rfl, hη_nonneg, hrem, hα_sq_zero⟩⟩

end Papers.arxiv_2409_10657
