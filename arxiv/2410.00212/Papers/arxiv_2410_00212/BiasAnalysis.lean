module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Monmarché, Renato Spacek, Gabriel
   Stoltz, "Transient subtraction: A control variate method for computing transport
   coefficients", arXiv:2410.00212v2, https://arxiv.org/abs/2410.00212v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00212.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bias Analysis for the Transient Subtraction and TTCF Estimators

This module formalizes the weighted composition estimates, polynomial Lyapunov family
instantiation, weak $L^2(\mu)$-adjoint kernel invariance, finite-$\eta$ bias expansions,
transient-time correlation function (TTCF) nonlinear response and truncation bias identities, and
total bias decomposition for the transient subtraction method from Monmarché, Spacek, and Stoltz
(`arXiv:2410.00212`).

## Main declarations

* `weightedSupNorm_nonneg`, `weighted_composition_bound`: nonnegativity of the weighted supremum
  seminorm and stability of weighted $B^\infty$ spaces under composition.
* `polyLyapunov`, `isLyapunovFamily_polyLyapunov`, `isLyapunovFamily_polyLyapunov_dirac_zero`:
  concrete polynomial Lyapunov family $(1 + \|x\|)^n$ on $\mathbb{R}^d$ and its instantiation on
  probability measures with moments of all orders (including the Dirac mass at the origin).
* `solvesFirstOrderAdjointPDE_add_ker`: invariance of weak $L^2(\mu)$-adjoint PDE solutions under
  addition of elements in the kernel of $\nabla^*$.
* `finite_eta_bias_secondOrder`, `finite_eta_bias_firstOrder`: $\mathcal{O}(\eta^3)$ and
  $\mathcal{O}(\eta^2)$ finite-$\eta$ perturbation bias bounds on smooth observables.
* `nonlinear_response_ttcf_identity`, `ttcf_truncation_bias_identity`: infinite-time TTCF
  nonlinear response formula and finite-time truncation bias identity.
* `transient_subtraction_total_bias`, `transient_subtraction_total_bias_firstOrder`: combined
  finite-$\eta$ and finite-$T$ bias bounds for the transient subtraction estimator.

## Source correspondence

* Section 2.4 (`subsec:TTCF`, `main.tex:314-348`): `nonlinear_response_ttcf_identity`.
* Section 3.2.1 (`subsubsec:lyapunov_setting`, `main.tex:499-560`): `weightedSupNorm_nonneg`,
  `weighted_composition_bound`, `polyLyapunov`, `isLyapunovFamily_polyLyapunov`.
* Section 3.2.2 (`subsubsec:bias_analysis`, `main.tex:604-769`):
  `solvesFirstOrderAdjointPDE_add_ker`, `finite_eta_bias_secondOrder`,
  `finite_eta_bias_firstOrder`, `transient_subtraction_total_bias`,
  `transient_subtraction_total_bias_firstOrder`.
* Section 3.3 (`sec:error_TTCF`, `main.tex:825-835`): `ttcf_truncation_bias_identity`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2410_00212

section WeightedComposition

variable {d : ℕ}

/-- Nonnegativity of the weighted supremum seminorm $\|\varphi\|_{B^\infty(\mathcal{K})}$ when
$\mathcal{K} \ge 1$ everywhere and $\varphi \in B^\infty(\mathcal{K})$. -/
theorem weightedSupNorm_nonneg {K φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ x, 1 ≤ K x) (hφ : InWeightedBInfty K φ) :
    0 ≤ weightedSupNorm K φ := by
  rw [weightedSupNorm_def]
  have h0 : 0 ≤ |φ 0| / K 0 := div_nonneg (abs_nonneg _) (le_trans zero_le_one (hK 0))
  exact le_trans h0 (le_csSup hφ (mem_range_self 0))

private lemma lyapunov_mono_le {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsLyapunovFamily μ K)
    {a b : ℕ} (hab : a ≤ b) (x : EuclideanSpace ℝ (Fin d)) :
    K a x ≤ K b x := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (hK.mono_index _ x)

private lemma uniform_lyapunov_comp {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsLyapunovFamily μ K)
    (n n' : ℕ) {A : ℝ} (hA : 0 ≤ A)
    {ι : Type*} {S : Set ι} {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ α ∈ S, ∀ x : EuclideanSpace ℝ (Fin d), ∀ i : Fin d, |g α x i| ≤ A * K n' x) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ α ∈ S, ∀ x, K n (g α x) ≤ C * K m x := by
  obtain ⟨m, C, hC, hcomp⟩ := hK.comp_stable n n' A hA
  refine ⟨m, C, hC, fun α hα x => ?_⟩
  let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d => A * K n' x)
  have hcoord : ∀ i : Fin d, |g α x i| ≤ |z i| := by
    intro i
    have hnonneg : 0 ≤ A * K n' x := mul_nonneg hA (le_trans zero_le_one (hK.one_le n' x))
    simpa [z, abs_of_nonneg hnonneg] using hg α hα x i
  exact le_trans (hK.mono_coord n (g α x) z hcoord) (hcomp A (right_mem_Icc.mpr hA) x)

private lemma integrable_of_dominated_lyap {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsLyapunovFamily μ K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    {m : ℕ} {C : ℝ} (hdom : ∀ x, |f x| ≤ C * K m x) :
    Integrable f μ := by
  refine ((hK.integrable m).const_mul C).mono' hf_meas (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hdom x

private lemma vectorField_lyap_bounds {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsLyapunovFamily μ K)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hv : ∀ i : Fin d, InWeightedBInfty (K n) (fun x => v x i)) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), |v x i| ≤ A * K n x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖v x‖ ≤ Real.sqrt d * A * K n x) := by
  let A : ℝ := ∑ i : Fin d, weightedSupNorm (K n) (fun x => v x i)
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ =>
    weightedSupNorm_nonneg (hK.one_le n) (hv i)
  have hcoord : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), |v x i| ≤ A * K n x := by
    intro i x
    have hi := abs_le_weightedSupNorm_mul (hK.one_le n) (hv i) x
    have hsum : weightedSupNorm (K n) (fun x => v x i) ≤ A :=
      Finset.single_le_sum (fun j _ => weightedSupNorm_nonneg (hK.one_le n) (hv j))
        (Finset.mem_univ i)
    exact le_trans hi (mul_le_mul_of_nonneg_right hsum (le_trans zero_le_one (hK.one_le n x)))
  refine ⟨A, hA, hcoord, fun x => ?_⟩
  have hKx_nonneg : 0 ≤ K n x := le_trans zero_le_one (hK.one_le n x)
  rw [EuclideanSpace.norm_eq]
  have hsum_sq : ∑ i : Fin d, ‖v x i‖ ^ 2 ≤ (d : ℝ) * (A * K n x) ^ 2 := by
    calc
      ∑ i : Fin d, ‖v x i‖ ^ 2 ≤ ∑ _i : Fin d, (A * K n x) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hcoord i x
        simp only [Real.norm_eq_abs]
        nlinarith [abs_nonneg (v x i), mul_nonneg hA hKx_nonneg]
      _ = (d : ℝ) * (A * K n x) ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin d, ‖v x i‖ ^ 2) ≤ Real.sqrt ((d : ℝ) * (A * K n x) ^ 2) :=
      Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt d * A * K n x := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (mul_nonneg hA hKx_nonneg), mul_assoc]

/-- Weighted composition estimate: if $f \in B^\infty(\mathcal{K}_n)$ and each coordinate
$g_i \in B^\infty(\mathcal{K}_{n'})$, then there exist $m \in \mathbb{N}$ and $C \ge 0$ such
that $|f(g(x))| \le C \mathcal{K}_m(x)$ for all $x \in \mathbb{R}^d$. -/
theorem weighted_composition_bound {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n n' : ℕ}
    (hK : IsLyapunovFamily μ K)
    (hf : InWeightedBInfty (K n) f)
    (hg : ∀ i : Fin d, InWeightedBInfty (K n') (fun x => g x i)) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, |f (g x)| ≤ C * K m x := by
  obtain ⟨A, hA, hg_coord, _⟩ := vectorField_lyap_bounds hK hg
  obtain ⟨m, C_comp, hC_comp, hcomp⟩ :=
    uniform_lyapunov_comp hK n n' hA (S := (univ : Set Unit)) (g := fun _ => g)
      (fun _ _ x i => hg_coord i x)
  have hCf : 0 ≤ weightedSupNorm (K n) f := weightedSupNorm_nonneg (hK.one_le n) hf
  refine ⟨m, weightedSupNorm (K n) f * C_comp, mul_nonneg hCf hC_comp, fun x => ?_⟩
  have h1 := abs_le_weightedSupNorm_mul (hK.one_le n) hf (g x)
  have h2 := hcomp () (mem_univ ()) x
  calc
    |f (g x)| ≤ weightedSupNorm (K n) f * K n (g x) := h1
    _ ≤ weightedSupNorm (K n) f * (C_comp * K m x) := mul_le_mul_of_nonneg_left h2 hCf
    _ = (weightedSupNorm (K n) f * C_comp) * K m x := by ring

end WeightedComposition

section PolynomialLyapunov

variable {d : ℕ}

/-- Concrete polynomial Lyapunov weight $\mathcal{K}_n(x) = (1 + \|x\|)^n$ on $\mathbb{R}^d$,
equivalent up to constants to $1 + \|x\|^n$ for $n \ge 1$ while satisfying $1 \le \mathcal{K}_n(x)$
and $\mathcal{K}_n(x) \le \mathcal{K}_{n+1}(x)$ for all $n \in \mathbb{N}$ and
$x \in \mathbb{R}^d$. -/
@[expose]
noncomputable def polyLyapunov (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖x‖) ^ n

/-- Definitional equation for `polyLyapunov`. -/
theorem polyLyapunov_def :
    polyLyapunov (d := d) = fun n x => (1 + ‖x‖) ^ n := rfl

/-- Pointwise evaluation of `polyLyapunov`. -/
@[simp]
theorem polyLyapunov_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    polyLyapunov n x = (1 + ‖x‖) ^ n := rfl

private lemma euclidean_norm_le_of_abs_coord_le {y z : EuclideanSpace ℝ (Fin d)}
    (h : ∀ i : Fin d, |y i| ≤ |z i|) : ‖y‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have hi := h i
  have hsq : |y i| ^ 2 ≤ |z i| ^ 2 := by nlinarith [abs_nonneg (y i), abs_nonneg (z i)]
  simpa [Real.norm_eq_abs, sq_abs] using hsq

/-- Any probability measure $\mu$ on $\mathbb{R}^d$ with finite polynomial moments of all
orders satisfies `IsLyapunovFamily` for `polyLyapunov`. -/
theorem isLyapunovFamily_polyLyapunov
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hmom : ∀ n : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ n) μ) :
    IsLyapunovFamily μ (polyLyapunov (d := d)) where
  one_le n x := one_le_pow₀ (by linarith [norm_nonneg x])
  mono_index n x := pow_le_pow_right₀ (by linarith [norm_nonneg x]) (Nat.le_succ n)
  linear_growth := ⟨1, 1, zero_le_one, fun x => by simp⟩
  integrable n := by
    have hexp : polyLyapunov (d := d) n =
        fun x => ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ‖x‖ ^ k := by
      ext x
      simp only [polyLyapunov_apply, add_comm 1 ‖x‖, add_pow, one_pow, mul_one]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hexp]
    classical
    refine Finset.induction_on (Finset.range (n + 1)) (by simp) fun a s ha ih => ?_
    simp only [Finset.sum_insert ha]
    exact ((hmom a).const_mul _).add ih
  prod_stable n n' := ⟨n + n', 1, zero_le_one, fun x => by
    simp only [polyLyapunov_apply, one_mul, pow_add, le_refl]⟩
  comp_stable n n' αStar hαStar := by
    refine ⟨n' * n, (1 + Real.sqrt d * αStar) ^ n,
      pow_nonneg (by positivity) n, fun α hα x => ?_⟩
    simp only [polyLyapunov_apply]
    have hKx_ge : 1 ≤ (1 + ‖x‖) ^ n' := one_le_pow₀ (by linarith [norm_nonneg x])
    have hKx_nonneg : 0 ≤ (1 + ‖x‖) ^ n' := le_trans zero_le_one hKx_ge
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun _ : Fin d => α * (1 + ‖x‖) ^ n')
    have hy_norm : ‖y‖ ≤ Real.sqrt d * αStar * (1 + ‖x‖) ^ n' := by
      rw [EuclideanSpace.norm_eq]
      simp only [y, Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (abs_nonneg _),
        abs_of_nonneg (mul_nonneg hα.1 hKx_nonneg), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα.2 (Real.sqrt_nonneg d)) hKx_nonneg
    have hbase : 1 + ‖y‖ ≤ (1 + Real.sqrt d * αStar) * (1 + ‖x‖) ^ n' := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg d) hαStar]
    calc
      (1 + ‖y‖) ^ n ≤ ((1 + Real.sqrt d * αStar) * (1 + ‖x‖) ^ n') ^ n :=
        pow_le_pow_left₀ (by linarith [norm_nonneg y]) hbase n
      _ = (1 + Real.sqrt d * αStar) ^ n * (1 + ‖x‖) ^ (n' * n) := by
        rw [mul_pow, ← pow_mul]
  mono_coord n y z h := pow_le_pow_left₀ (by linarith [norm_nonneg y])
    (by linarith [euclidean_norm_le_of_abs_coord_le h]) n

/-- Concrete instantiation of `IsLyapunovFamily` on the Dirac probability measure at $0 \in
\mathbb{R}^d$, verifying joint satisfiability of all Lyapunov axioms. -/
theorem isLyapunovFamily_polyLyapunov_dirac_zero (d : ℕ) :
    IsLyapunovFamily (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
      (polyLyapunov (d := d)) :=
  isLyapunovFamily_polyLyapunov fun _ => integrable_dirac (by simp)

end PolynomialLyapunov

section AdjointKernelAndTaylor

variable {d : ℕ}

private lemma fderiv_apply_lyap_bound {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsLyapunovFamily μ K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InWeightedSchwartz K f)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {nv : ℕ}
    (hv_bdd : ∀ i : Fin d, InWeightedBInfty (K nv) (fun x => v x i)) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, |fderiv ℝ f x (v x)| ≤ C * K m x := by
  obtain ⟨_, hf_bdd⟩ := inWeightedSchwartz_def.mp hf
  obtain ⟨n₁, hf₁⟩ := hf_bdd 1
  obtain ⟨Av, hAv, _, hv_norm⟩ := vectorField_lyap_bounds hK hv_bdd
  obtain ⟨m, C_prod, hC_prod, hprod⟩ := hK.prod_stable n₁ nv
  let M₁ : ℝ := weightedSupNorm (K n₁) (fun x => ‖iteratedFDeriv ℝ 1 f x‖)
  have hM₁ : 0 ≤ M₁ := weightedSupNorm_nonneg (hK.one_le n₁) hf₁
  refine ⟨m, M₁ * (Real.sqrt d * Av) * C_prod,
    mul_nonneg (mul_nonneg hM₁ (mul_nonneg (Real.sqrt_nonneg d) hAv)) hC_prod, fun x => ?_⟩
  have hDf_norm : ‖fderiv ℝ f x‖ ≤ M₁ * K n₁ x := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := f) (x := x)]
    simpa [M₁, abs_of_nonneg (norm_nonneg _)] using
      abs_le_weightedSupNorm_mul (hK.one_le n₁) hf₁ x
  calc
    |fderiv ℝ f x (v x)| = ‖fderiv ℝ f x (v x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ f x‖ * ‖v x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M₁ * K n₁ x) * (Real.sqrt d * Av * K nv x) :=
      mul_le_mul hDf_norm (hv_norm x) (norm_nonneg _)
        (mul_nonneg hM₁ (le_trans zero_le_one (hK.one_le n₁ x)))
    _ = M₁ * (Real.sqrt d * Av) * (K n₁ x * K nv x) := by ring
    _ ≤ M₁ * (Real.sqrt d * Av) * (C_prod * K m x) :=
      mul_le_mul_of_nonneg_left (hprod x)
        (mul_nonneg hM₁ (mul_nonneg (Real.sqrt_nonneg d) hAv))
    _ = M₁ * (Real.sqrt d * Av) * C_prod * K m x := by ring

private lemma aestronglyMeasurable_fderiv_apply
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ⊤ f)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => fderiv ℝ f x (v x)) μ := by
  have hfderiv_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
    (hfderiv_cont.aestronglyMeasurable.prodMk hv)

/-- Addition of a kernel element $g$ ($\nabla^* g = 0$) to a weak $L^2(\mu)$-adjoint PDE
solution $\varphi_1$ ($\nabla^* \varphi_1 = S$) yields another weak solution. -/
theorem solvesFirstOrderAdjointPDE_add_ker
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₁ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n₁ n₂ : ℕ}
    (hK : IsLyapunovFamily μ K)
    (hφ₁_meas : AEStronglyMeasurable φ₁ μ)
    (hg_meas : AEStronglyMeasurable g μ)
    (hφ₁_bdd : ∀ i : Fin d, InWeightedBInfty (K n₁) (fun x => φ₁ x i))
    (hg_bdd : ∀ i : Fin d, InWeightedBInfty (K n₂) (fun x => g x i))
    (hφ₁ : SolvesFirstOrderAdjointPDE μ K S φ₁)
    (hg : SolvesFirstOrderAdjointPDE μ K 0 g) :
    SolvesFirstOrderAdjointPDE μ K S (fun x => φ₁ x + g x) := by
  rw [solvesFirstOrderAdjointPDE_def] at hφ₁ hg ⊢
  intro f hf
  obtain ⟨hf_smooth, _⟩ := inWeightedSchwartz_def.mp hf
  obtain ⟨_, _, _, hdom₁⟩ := fderiv_apply_lyap_bound hK hf hφ₁_bdd
  obtain ⟨_, _, _, hdom₂⟩ := fderiv_apply_lyap_bound hK hf hg_bdd
  have hint₁ : Integrable (fun x => fderiv ℝ f x (φ₁ x)) μ :=
    integrable_of_dominated_lyap hK (aestronglyMeasurable_fderiv_apply hf_smooth hφ₁_meas) hdom₁
  have hint₂ : Integrable (fun x => fderiv ℝ f x (g x)) μ :=
    integrable_of_dominated_lyap hK (aestronglyMeasurable_fderiv_apply hf_smooth hg_meas) hdom₂
  have hadd : (fun x => fderiv ℝ f x (φ₁ x + g x)) =
      fun x => fderiv ℝ f x (φ₁ x) + fderiv ℝ f x (g x) := by
    ext x
    exact map_add (fderiv ℝ f x) (φ₁ x) (g x)
  rw [hadd, integral_add hint₁ hint₂, hφ₁ f hf, hg f hf]
  simp

private lemma hasDerivAt_linePath (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

private lemma iteratedDeriv_comp_linePath
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x v : EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ k f (x + t • v) (fun _ : Fin k => v) := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ => f (x + s • v)) =
        fun s : ℝ => iteratedFDeriv ℝ k f (x + s • v) (fun _ : Fin k => v) := funext ih
    rw [hfun]
    have hk_diff : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
      (hf.iteratedFDeriv_right (m := 1) le_top).differentiable one_ne_zero
    let ev := ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin k => EuclideanSpace ℝ (Fin d)) ℝ (fun _ : Fin k => v)
    have hcomp : HasDerivAt (ev ∘ fun s : ℝ => iteratedFDeriv ℝ k f (x + s • v))
        ((ev.comp (fderiv ℝ (iteratedFDeriv ℝ k f) (x + t • v))) v) t :=
      (ev.hasFDerivAt.comp (x + t • v) (hk_diff (x + t • v)).hasFDerivAt).comp_hasDerivAt
        t (hasDerivAt_linePath x v t)
    change deriv (ev ∘ fun s : ℝ => iteratedFDeriv ℝ k f (x + s • v)) t = _
    rw [hcomp.deriv]
    exact (iteratedFDeriv_succ_apply_left (fun _ : Fin (k + 1) => v)).symm

private lemma linePath_taylor_secondOrder_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x v : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ * ‖v‖ ^ 3 ≤ C) :
    |f (x + v) - f x - fderiv ℝ f x v -
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![v, v]| ≤ C / 2 := by
  let g : ℝ → ℝ := fun s => f (x + s • v)
  have hg_smooth : ContDiff ℝ ⊤ g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hrem := taylor_mean_remainder_bound (n := 2) ((hg_smooth.of_le le_top).contDiffOn)
    (right_mem_Icc.mpr zero_le_one) (C := C) (fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hg_smooth.of_le le_top).contDiffAt) ht, iteratedDeriv_comp_linePath hf x v 3 t]
      refine le_trans (ContinuousMultilinearMap.le_opNorm _ _) ?_
      simpa using hC t ht)
  have hpoly : taylorWithinEval g 2 (Icc 0 1) 0 1 =
      f x + fderiv ℝ f x v + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![v, v] := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hg_smooth.of_le le_top).contDiffAt) (left_mem_Icc.mpr zero_le_one),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hg_smooth.of_le le_top).contDiffAt) (left_mem_Icc.mpr zero_le_one),
      iteratedDeriv_comp_linePath hf x v 1 0, iteratedDeriv_comp_linePath hf x v 2 0]
    have h1 : iteratedFDeriv ℝ 1 f (x + (0 : ℝ) • v) (fun _ : Fin 1 => v) = fderiv ℝ f x v := by
      simp [iteratedFDeriv_one_apply]
    have h2 : iteratedFDeriv ℝ 2 f (x + (0 : ℝ) • v) (fun _ : Fin 2 => v) =
        iteratedFDeriv ℝ 2 f x ![v, v] := by
      simp only [zero_smul, add_zero]
      congr 1; ext i; fin_cases i <;> rfl
    rw [h1, h2]
    simp only [g, zero_smul, add_zero, sub_zero, one_pow, mul_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, zero_add, smul_eq_mul]
    norm_num
  rw [hpoly, Real.norm_eq_abs] at hrem
  have hg1 : g 1 = f (x + v) := by simp [g]
  rw [hg1] at hrem
  have hsub : f (x + v) - (f x + fderiv ℝ f x v + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![v, v]) =
      f (x + v) - f x - fderiv ℝ f x v - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![v, v] := by ring
  rw [hsub] at hrem
  simpa [Nat.factorial_two] using hrem

private lemma linePath_taylor_firstOrder_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x v : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + t • v)‖ * ‖v‖ ^ 2 ≤ C) :
    |f (x + v) - f x - fderiv ℝ f x v| ≤ C := by
  let g : ℝ → ℝ := fun s => f (x + s • v)
  have hg_smooth : ContDiff ℝ ⊤ g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hrem := taylor_mean_remainder_bound (n := 1) ((hg_smooth.of_le le_top).contDiffOn)
    (right_mem_Icc.mpr zero_le_one) (C := C) (fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hg_smooth.of_le le_top).contDiffAt) ht, iteratedDeriv_comp_linePath hf x v 2 t]
      refine le_trans (ContinuousMultilinearMap.le_opNorm _ _) ?_
      simpa using hC t ht)
  have hpoly : taylorWithinEval g 1 (Icc 0 1) 0 1 = f x + fderiv ℝ f x v := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hg_smooth.of_le le_top).contDiffAt) (left_mem_Icc.mpr zero_le_one),
      iteratedDeriv_comp_linePath hf x v 1 0]
    have h1 : iteratedFDeriv ℝ 1 f (x + (0 : ℝ) • v) (fun _ : Fin 1 => v) = fderiv ℝ f x v := by
      simp [iteratedFDeriv_one_apply]
    rw [h1]
    simp only [g, zero_smul, add_zero, sub_zero, one_pow, mul_one, Nat.factorial_zero,
      Nat.cast_one, zero_add, smul_eq_mul]
    norm_num
  rw [hpoly, Real.norm_eq_abs] at hrem
  have hg1 : g 1 = f (x + v) := by simp [g]
  rw [hg1] at hrem
  have hsub : f (x + v) - (f x + fderiv ℝ f x v) = f (x + v) - f x - fderiv ℝ f x v := by ring
  rw [hsub] at hrem
  simpa using hrem

private lemma iteratedFDeriv2_secondOrder_expand
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    iteratedFDeriv ℝ 2 f x ![η • φ₁ x + (η ^ 2) • φ₂ x, η • φ₁ x + (η ^ 2) • φ₂ x] =
      η ^ 2 * iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x] +
        η ^ 3 * (iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₂ x] +
          iteratedFDeriv ℝ 2 f x ![φ₂ x, φ₁ x] +
          η * iteratedFDeriv ℝ 2 f x ![φ₂ x, φ₂ x]) := by
  let B := iteratedFDeriv ℝ 2 f x
  have hadd0 : ∀ u w y : EuclideanSpace ℝ (Fin d), B ![u + w, y] = B ![u, y] + B ![w, y] := by
    intro u w y
    have h1 : ![u + w, y] = Function.update ![u, y] 0 (u + w) := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![u, y] 0 u = ![u, y] := by ext i; fin_cases i <;> rfl
    have h3 : Function.update ![u, y] 0 w = ![w, y] := by ext i; fin_cases i <;> rfl
    rw [h1, B.map_update_add, h2, h3]
  have hadd1 : ∀ y u w : EuclideanSpace ℝ (Fin d), B ![y, u + w] = B ![y, u] + B ![y, w] := by
    intro y u w
    have h1 : ![y, u + w] = Function.update ![y, u] 1 (u + w) := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![y, u] 1 u = ![y, u] := by ext i; fin_cases i <;> rfl
    have h3 : Function.update ![y, u] 1 w = ![y, w] := by ext i; fin_cases i <;> rfl
    rw [h1, B.map_update_add, h2, h3]
  have hsmul0 : ∀ (c : ℝ) (u y : EuclideanSpace ℝ (Fin d)), B ![c • u, y] = c * B ![u, y] := by
    intro c u y
    have h1 : ![c • u, y] = Function.update ![u, y] 0 (c • u) := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![u, y] 0 u = ![u, y] := by ext i; fin_cases i <;> rfl
    rw [h1, B.map_update_smul, h2, smul_eq_mul]
  have hsmul1 : ∀ (c : ℝ) (y u : EuclideanSpace ℝ (Fin d)), B ![y, c • u] = c * B ![y, u] := by
    intro c y u
    have h1 : ![y, c • u] = Function.update ![y, u] 1 (c • u) := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![y, u] 1 u = ![y, u] := by ext i; fin_cases i <;> rfl
    rw [h1, B.map_update_smul, h2, smul_eq_mul]
  change B ![η • φ₁ x + (η ^ 2) • φ₂ x, η • φ₁ x + (η ^ 2) • φ₂ x] = _
  rw [hadd0, hadd1, hadd1, hsmul0, hsmul0, hsmul0, hsmul0, hsmul1, hsmul1, hsmul1, hsmul1]
  ring

private lemma secondOrder_interp_lyap_bound
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsLyapunovFamily μ K)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {n k : ℕ}
    (hφ₁_bdd : ∀ i : Fin d, InWeightedBInfty (K n) (fun x => φ₁ x i))
    (hφ₂_bdd : ∀ i : Fin d, InWeightedBInfty (K n) (fun x => φ₂ x i))
    {ηStar : ℝ} (hη : 0 < ηStar) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ η ∈ Icc (-ηStar) ηStar, ∀ x : EuclideanSpace ℝ (Fin d),
        K k (x + t • (η • φ₁ x + (η ^ 2) • φ₂ x)) ≤ C * K m x := by
  obtain ⟨n₀, C₀, hC₀, hlin⟩ := hK.linear_growth
  obtain ⟨A₁, hA₁, hcoord₁, _⟩ := vectorField_lyap_bounds hK hφ₁_bdd
  obtain ⟨A₂, hA₂, hcoord₂, _⟩ := vectorField_lyap_bounds hK hφ₂_bdd
  let nMax : ℕ := max n₀ n
  let αStar : ℝ := C₀ + ηStar * A₁ + ηStar ^ 2 * A₂
  have hαStar : 0 ≤ αStar := by positivity
  obtain ⟨m, C, hC, hcomp⟩ := uniform_lyapunov_comp hK k nMax hαStar
    (S := (Icc (0 : ℝ) 1) ×ˢ (Icc (-ηStar) ηStar))
    (g := fun p x => x + p.1 • (p.2 • φ₁ x + (p.2 ^ 2) • φ₂ x)) (by
      rintro ⟨t, η⟩ ⟨ht, hη_mem⟩ x i
      have hη_abs : |η| ≤ ηStar := abs_le.mpr hη_mem
      have ht_abs : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
      have hxi : |x i| ≤ C₀ * K n₀ x :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) (hlin x)
      have hKn₀ : K n₀ x ≤ K nMax x := lyapunov_mono_le hK (le_max_left _ _) x
      have hKn : K n x ≤ K nMax x := lyapunov_mono_le hK (le_max_right _ _) x
      have hKx_nonneg : 0 ≤ K nMax x := le_trans zero_le_one (hK.one_le nMax x)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hη_sq : |η| ^ 2 ≤ ηStar ^ 2 := by nlinarith [abs_nonneg η]
      have hinner : |η| * |φ₁ x i| + |η| ^ 2 * |φ₂ x i| ≤
          ηStar * (A₁ * K n x) + ηStar ^ 2 * (A₂ * K n x) :=
        add_le_add (mul_le_mul hη_abs (hcoord₁ i x) (abs_nonneg _) hη.le)
          (mul_le_mul hη_sq (hcoord₂ i x) (abs_nonneg _) (sq_nonneg ηStar))
      calc
        |x i + t * (η * φ₁ x i + η ^ 2 * φ₂ x i)|
            ≤ |x i| + |t| * (|η| * |φ₁ x i| + |η| ^ 2 * |φ₂ x i|) := by
          have ha : |t * (η * φ₁ x i + η ^ 2 * φ₂ x i)| ≤
              |t| * (|η| * |φ₁ x i| + |η| ^ 2 * |φ₂ x i|) := by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
            have htri := abs_add_le (η * φ₁ x i) (η ^ 2 * φ₂ x i)
            rw [abs_mul, abs_mul, abs_pow] at htri
            exact htri
          linarith [abs_add_le (x i) (t * (η * φ₁ x i + η ^ 2 * φ₂ x i))]
        _ ≤ C₀ * K n₀ x + 1 * (ηStar * (A₁ * K n x) + ηStar ^ 2 * (A₂ * K n x)) := by
          have hprod_t := mul_le_mul ht_abs hinner (by positivity) zero_le_one
          linarith
        _ ≤ C₀ * K nMax x + 1 * (ηStar * (A₁ * K nMax x) + ηStar ^ 2 * (A₂ * K nMax x)) := by
          gcongr
        _ = αStar * K nMax x := by simp [αStar]; ring)
  exact ⟨m, C, hC, fun t ht η hη_mem x => hcomp (t, η) ⟨ht, hη_mem⟩ x⟩

private lemma lyap_cube_mul_bound {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsLyapunovFamily μ K) (n m : ℕ) :
    ∃ (ℓ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, (K n x) ^ 3 * K m x ≤ C * K ℓ x := by
  obtain ⟨m₁, C₁, hC₁, h1⟩ := hK.prod_stable n n
  obtain ⟨m₂, C₂, hC₂, h2⟩ := hK.prod_stable n m₁
  obtain ⟨ℓ, C₃, hC₃, h3⟩ := hK.prod_stable m₂ m
  refine ⟨ℓ, C₁ * C₂ * C₃, mul_nonneg (mul_nonneg hC₁ hC₂) hC₃, fun x => ?_⟩
  have hKn_nonneg : 0 ≤ K n x := le_trans zero_le_one (hK.one_le n x)
  have hKm_nonneg : 0 ≤ K m x := le_trans zero_le_one (hK.one_le m x)
  calc
    (K n x) ^ 3 * K m x = (K n x * (K n x * K n x)) * K m x := by ring
    _ ≤ (K n x * (C₁ * K m₁ x)) * K m x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 x) hKn_nonneg) hKm_nonneg
    _ = C₁ * ((K n x * K m₁ x) * K m x) := by ring
    _ ≤ C₁ * ((C₂ * K m₂ x) * K m x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h2 x) hKm_nonneg) hC₁
    _ = C₁ * C₂ * (K m₂ x * K m x) := by ring
    _ ≤ C₁ * C₂ * (C₃ * K ℓ x) :=
      mul_le_mul_of_nonneg_left (h3 x) (mul_nonneg hC₁ hC₂)
    _ = C₁ * C₂ * C₃ * K ℓ x := by ring

private lemma lyap_sq_mul_bound {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsLyapunovFamily μ K) (n m : ℕ) :
    ∃ (ℓ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, (K n x) ^ 2 * K m x ≤ C * K ℓ x := by
  obtain ⟨m₁, C₁, hC₁, h1⟩ := hK.prod_stable n n
  obtain ⟨ℓ, C₂, hC₂, h2⟩ := hK.prod_stable m₁ m
  refine ⟨ℓ, C₁ * C₂, mul_nonneg hC₁ hC₂, fun x => ?_⟩
  have hKm_nonneg : 0 ≤ K m x := le_trans zero_le_one (hK.one_le m x)
  calc
    (K n x) ^ 2 * K m x = (K n x * K n x) * K m x := by ring
    _ ≤ (C₁ * K m₁ x) * K m x := mul_le_mul_of_nonneg_right (h1 x) hKm_nonneg
    _ = C₁ * (K m₁ x * K m x) := by ring
    _ ≤ C₁ * (C₂ * K ℓ x) := mul_le_mul_of_nonneg_left (h2 x) hC₁
    _ = C₁ * C₂ * K ℓ x := by ring

/-- Proposition 3.4 (second-order finite-$\eta$ bias): under `IsLyapunovFamily μ K`, if
$\varphi_1, \varphi_2 \in (B^\infty(\mathcal{K}_n))^d$ solve the first- and second-order weak
$L^2(\mu)$-adjoint PDEs with source $S$, then for every $f \in \mathscr{S}$ and $\eta_* > 0$
there exists $C \ge 0$ such that for all $\eta \in [-\eta_*, \eta_*]$,
$\left|\int f(\Phi_\eta^2(x)) \, d\mu(x) - \int f(x) \, d\mu(x) -
\eta \int f(x) S(x) \, d\mu(x)\right| \le |\eta|^3 C$. -/
theorem finite_eta_bias_secondOrder
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : ℕ} {ηStar : ℝ}
    (hK : IsLyapunovFamily μ K)
    (hφ₁_meas : AEStronglyMeasurable φ₁ μ)
    (hφ₂_meas : AEStronglyMeasurable φ₂ μ)
    (hφ₁ : SolvesFirstOrderAdjointPDE μ K S φ₁)
    (hφ₂ : SolvesSecondOrderAdjointPDE μ K φ₁ φ₂)
    (hφ₁_bdd : ∀ i : Fin d, InWeightedBInfty (K n) (fun x => φ₁ x i))
    (hφ₂_bdd : ∀ i : Fin d, InWeightedBInfty (K n) (fun x => φ₂ x i))
    (hf : InWeightedSchwartz K f)
    (hη : 0 < ηStar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Icc (-ηStar) ηStar,
      |∫ x, f (secondOrderMap φ₁ φ₂ η x) ∂μ - ∫ x, f x ∂μ - η * ∫ x, f x * S x ∂μ| ≤
        |η| ^ 3 * C := by
  obtain ⟨hf_smooth, hf_bdd⟩ := inWeightedSchwartz_def.mp hf
  obtain ⟨n₀, hf₀⟩ := hf_bdd 0
  obtain ⟨n₂, hf₂⟩ := hf_bdd 2
  obtain ⟨n₃, hf₃⟩ := hf_bdd 3
  obtain ⟨A₁, hA₁, _, hφ₁_norm⟩ := vectorField_lyap_bounds hK hφ₁_bdd
  obtain ⟨A₂, hA₂, _, hφ₂_norm⟩ := vectorField_lyap_bounds hK hφ₂_bdd
  obtain ⟨m₀, C_comp₀, hC_comp₀, hcomp₀⟩ :=
    secondOrder_interp_lyap_bound hK (k := n₀) hφ₁_bdd hφ₂_bdd hη
  obtain ⟨m₃, C_comp₃, hC_comp₃, hcomp₃⟩ :=
    secondOrder_interp_lyap_bound hK (k := n₃) hφ₁_bdd hφ₂_bdd hη
  obtain ⟨ℓ₁, C_cube, hC_cube, hcube⟩ := lyap_cube_mul_bound hK n m₃
  obtain ⟨ℓ₂, C_sq, hC_sq, hsq⟩ := lyap_sq_mul_bound hK n n₂
  let M₀ : ℝ := weightedSupNorm (K n₀) (fun x => ‖iteratedFDeriv ℝ 0 f x‖)
  let M₂ : ℝ := weightedSupNorm (K n₂) (fun x => ‖iteratedFDeriv ℝ 2 f x‖)
  let M₃ : ℝ := weightedSupNorm (K n₃) (fun x => ‖iteratedFDeriv ℝ 3 f x‖)
  have hM₀ : 0 ≤ M₀ := weightedSupNorm_nonneg (hK.one_le n₀) hf₀
  have hM₂ : 0 ≤ M₂ := weightedSupNorm_nonneg (hK.one_le n₂) hf₂
  have hM₃ : 0 ≤ M₃ := weightedSupNorm_nonneg (hK.one_le n₃) hf₃
  let B_dir : ℝ := Real.sqrt d * A₁ + ηStar * (Real.sqrt d * A₂)
  have hB_dir : 0 ≤ B_dir := by positivity
  let C_rem₁ : ℝ := (M₃ * C_comp₃ * B_dir ^ 3 * C_cube) / 2
  let C_rem₂ : ℝ := M₂ * ((Real.sqrt d * A₁) * (Real.sqrt d * A₂) * 2 +
    ηStar * (Real.sqrt d * A₂) ^ 2) * C_sq
  have hC_rem₁ : 0 ≤ C_rem₁ := by positivity
  have hC_rem₂ : 0 ≤ C_rem₂ := by positivity
  let ℓ : ℕ := max ℓ₁ ℓ₂
  let C_tot : ℝ := C_rem₁ + C_rem₂
  have hC_tot : 0 ≤ C_tot := add_nonneg hC_rem₁ hC_rem₂
  have hpt_bound : ∀ η ∈ Icc (-ηStar) ηStar, ∀ x : EuclideanSpace ℝ (Fin d),
      |f (secondOrderMap φ₁ φ₂ η x) - f x - η * fderiv ℝ f x (φ₁ x) -
          η ^ 2 * (fderiv ℝ f x (φ₂ x) +
            (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x])| ≤
        |η| ^ 3 * (C_tot * K ℓ x) := by
    intro η hη_mem x
    have hη_abs : |η| ≤ ηStar := abs_le.mpr hη_mem
    have hKn_nonneg : 0 ≤ K n x := le_trans zero_le_one (hK.one_le n x)
    have hKm₃_nonneg : 0 ≤ K m₃ x := le_trans zero_le_one (hK.one_le m₃ x)
    have hKn₂_nonneg : 0 ≤ K n₂ x := le_trans zero_le_one (hK.one_le n₂ x)
    let v : EuclideanSpace ℝ (Fin d) := η • φ₁ x + (η ^ 2) • φ₂ x
    have hv_norm : ‖v‖ ≤ |η| * (B_dir * K n x) := by
      have hinner : Real.sqrt d * A₁ * K n x + |η| * (Real.sqrt d * A₂ * K n x) ≤
          B_dir * K n x := by
        have hstep := mul_le_mul_of_nonneg_right hη_abs
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hA₂) hKn_nonneg)
        have hsum : Real.sqrt d * A₁ * K n x + ηStar * (Real.sqrt d * A₂ * K n x) =
            B_dir * K n x := by simp [B_dir]; ring
        linarith
      calc
        ‖v‖ ≤ ‖η • φ₁ x‖ + ‖(η ^ 2) • φ₂ x‖ := norm_add_le _ _
        _ = |η| * ‖φ₁ x‖ + |η| ^ 2 * ‖φ₂ x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
        _ ≤ |η| * (Real.sqrt d * A₁ * K n x) + |η| ^ 2 * (Real.sqrt d * A₂ * K n x) := by
          gcongr
          · exact hφ₁_norm x
          · exact hφ₂_norm x
        _ = |η| * (Real.sqrt d * A₁ * K n x + |η| * (Real.sqrt d * A₂ * K n x)) := by ring
        _ ≤ |η| * (B_dir * K n x) := mul_le_mul_of_nonneg_left hinner (abs_nonneg η)
    have hTaylor := linePath_taylor_secondOrder_bound hf_smooth x v
      (C := |η| ^ 3 * (M₃ * C_comp₃ * B_dir ^ 3 * (K n x ^ 3 * K m₃ x))) (fun t ht => by
        have hD3 : ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ ≤ M₃ * C_comp₃ * K m₃ x := by
          have h1 : ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ ≤ M₃ * K n₃ (x + t • v) := by
            simpa [M₃, abs_of_nonneg (norm_nonneg _)] using
              abs_le_weightedSupNorm_mul (hK.one_le n₃) hf₃ (x + t • v)
          calc
            ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ ≤ M₃ * (C_comp₃ * K m₃ x) :=
              le_trans h1 (mul_le_mul_of_nonneg_left (hcomp₃ t ht η hη_mem x) hM₃)
            _ = M₃ * C_comp₃ * K m₃ x := by ring
        have hv3 : ‖v‖ ^ 3 ≤ |η| ^ 3 * (B_dir ^ 3 * K n x ^ 3) := by
          calc
            ‖v‖ ^ 3 ≤ (|η| * (B_dir * K n x)) ^ 3 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 3
            _ = |η| ^ 3 * (B_dir ^ 3 * K n x ^ 3) := by ring
        calc
          ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ * ‖v‖ ^ 3
              ≤ (M₃ * C_comp₃ * K m₃ x) * (|η| ^ 3 * (B_dir ^ 3 * K n x ^ 3)) :=
            mul_le_mul hD3 hv3 (pow_nonneg (norm_nonneg v) 3) (by positivity)
          _ = |η| ^ 3 * (M₃ * C_comp₃ * B_dir ^ 3 * (K n x ^ 3 * K m₃ x)) := by ring)
    have hD2_norm : ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂ * K n₂ x := by
      simpa [M₂, abs_of_nonneg (norm_nonneg _)] using
        abs_le_weightedSupNorm_mul (hK.one_le n₂) hf₂ x
    let Q₂ : ℝ := iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₂ x] +
      iteratedFDeriv ℝ 2 f x ![φ₂ x, φ₁ x] + η * iteratedFDeriv ℝ 2 f x ![φ₂ x, φ₂ x]
    have hQ₂_bound : |Q₂| ≤ C_rem₂ * K ℓ₂ x := by
      have hb_gen : ∀ u w : EuclideanSpace ℝ (Fin d),
          |iteratedFDeriv ℝ 2 f x ![u, w]| ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖u‖ * ‖w‖ := by
        intro u w
        simpa [Real.norm_eq_abs, Fin.prod_univ_two, mul_assoc] using
          ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 f x) ![u, w]
      have hterm12 : ‖iteratedFDeriv ℝ 2 f x‖ * ‖φ₁ x‖ * ‖φ₂ x‖ ≤
          (M₂ * K n₂ x) * (Real.sqrt d * A₁ * K n x) * (Real.sqrt d * A₂ * K n x) :=
        mul_le_mul (mul_le_mul hD2_norm (hφ₁_norm x) (norm_nonneg _) (by positivity))
          (hφ₂_norm x) (norm_nonneg _) (by positivity)
      have hterm21 : ‖iteratedFDeriv ℝ 2 f x‖ * ‖φ₂ x‖ * ‖φ₁ x‖ ≤
          (M₂ * K n₂ x) * (Real.sqrt d * A₂ * K n x) * (Real.sqrt d * A₁ * K n x) :=
        mul_le_mul (mul_le_mul hD2_norm (hφ₂_norm x) (norm_nonneg _) (by positivity))
          (hφ₁_norm x) (norm_nonneg _) (by positivity)
      have hterm22 : ηStar * (‖iteratedFDeriv ℝ 2 f x‖ * ‖φ₂ x‖ * ‖φ₂ x‖) ≤
          ηStar * ((M₂ * K n₂ x) * (Real.sqrt d * A₂ * K n x) * (Real.sqrt d * A₂ * K n x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hD2_norm (hφ₂_norm x) (norm_nonneg _) (by positivity))
            (hφ₂_norm x) (norm_nonneg _) (by positivity)) hη.le
      calc
        |Q₂| ≤ |iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₂ x]| +
            |iteratedFDeriv ℝ 2 f x ![φ₂ x, φ₁ x]| +
            |η| * |iteratedFDeriv ℝ 2 f x ![φ₂ x, φ₂ x]| := by
          dsimp only [Q₂]; rw [← abs_mul]
          exact le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _)
        _ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖φ₁ x‖ * ‖φ₂ x‖ +
            ‖iteratedFDeriv ℝ 2 f x‖ * ‖φ₂ x‖ * ‖φ₁ x‖ +
            ηStar * (‖iteratedFDeriv ℝ 2 f x‖ * ‖φ₂ x‖ * ‖φ₂ x‖) :=
          add_le_add (add_le_add (hb_gen _ _) (hb_gen _ _))
            (mul_le_mul hη_abs (hb_gen _ _) (abs_nonneg _) hη.le)
        _ ≤ (M₂ * K n₂ x) * (Real.sqrt d * A₁ * K n x) * (Real.sqrt d * A₂ * K n x) +
            (M₂ * K n₂ x) * (Real.sqrt d * A₂ * K n x) * (Real.sqrt d * A₁ * K n x) +
            ηStar * ((M₂ * K n₂ x) * (Real.sqrt d * A₂ * K n x) *
              (Real.sqrt d * A₂ * K n x)) :=
          add_le_add (add_le_add hterm12 hterm21) hterm22
        _ = M₂ * ((Real.sqrt d * A₁) * (Real.sqrt d * A₂) * 2 +
              ηStar * (Real.sqrt d * A₂) ^ 2) * (K n x ^ 2 * K n₂ x) := by ring
        _ ≤ M₂ * ((Real.sqrt d * A₁) * (Real.sqrt d * A₂) * 2 +
              ηStar * (Real.sqrt d * A₂) ^ 2) * (C_sq * K ℓ₂ x) :=
          mul_le_mul_of_nonneg_left (hsq x) (by positivity)
        _ = C_rem₂ * K ℓ₂ x := by simp [C_rem₂]; ring
    have hsplit : f (secondOrderMap φ₁ φ₂ η x) - f x - η * fderiv ℝ f x (φ₁ x) -
        η ^ 2 * (fderiv ℝ f x (φ₂ x) + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x]) =
        (f (x + v) - f x - fderiv ℝ f x v - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![v, v]) +
          (1 / 2 : ℝ) * (η ^ 3 * Q₂) := by
      have hmap : secondOrderMap φ₁ φ₂ η x = x + v := by
        simp [secondOrderMap_apply, v, add_assoc]
      have hlin : fderiv ℝ f x v = η * fderiv ℝ f x (φ₁ x) + η ^ 2 * fderiv ℝ f x (φ₂ x) := by
        simp [v, map_add, map_smul, smul_eq_mul]
      rw [hmap, hlin, iteratedFDeriv2_secondOrder_expand f x φ₁ φ₂ η]
      dsimp only [Q₂]; ring
    rw [hsplit]
    have h1 : K ℓ₁ x ≤ K ℓ x := lyapunov_mono_le hK (le_max_left _ _) x
    have h2 : K ℓ₂ x ≤ K ℓ x := lyapunov_mono_le hK (le_max_right _ _) x
    have hterm_a : (|η| ^ 3 * (M₃ * C_comp₃ * B_dir ^ 3 * (K n x ^ 3 * K m₃ x))) / 2 ≤
        |η| ^ 3 * (C_rem₁ * K ℓ x) := by
      have ha0 : 0 ≤ M₃ * C_comp₃ * B_dir ^ 3 := by positivity
      have ha1 : |η| ^ 3 * (M₃ * C_comp₃ * B_dir ^ 3 * (K n x ^ 3 * K m₃ x)) ≤
          |η| ^ 3 * (M₃ * C_comp₃ * B_dir ^ 3 * (C_cube * K ℓ₁ x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcube x) ha0)
          (pow_nonneg (abs_nonneg η) 3)
      have ha2 : |η| ^ 3 * (M₃ * C_comp₃ * B_dir ^ 3 * (C_cube * K ℓ₁ x)) / 2 =
          |η| ^ 3 * (C_rem₁ * K ℓ₁ x) := by simp [C_rem₁]; ring
      have ha3 : |η| ^ 3 * (C_rem₁ * K ℓ₁ x) ≤ |η| ^ 3 * (C_rem₁ * K ℓ x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC_rem₁)
          (pow_nonneg (abs_nonneg η) 3)
      linarith
    have hterm_b : (1 / 2 : ℝ) * (|η| ^ 3 * |Q₂|) ≤ |η| ^ 3 * (C_rem₂ * K ℓ x) := by
      have hb1 := mul_le_mul_of_nonneg_left hQ₂_bound (pow_nonneg (abs_nonneg η) 3)
      have hb2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC_rem₂)
        (pow_nonneg (abs_nonneg η) 3)
      linarith [show 0 ≤ |η| ^ 3 * |Q₂| by positivity]
    calc
      |(f (x + v) - f x - fderiv ℝ f x v - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![v, v]) +
          (1 / 2 : ℝ) * (η ^ 3 * Q₂)|
          ≤ |f (x + v) - f x - fderiv ℝ f x v - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![v, v]| +
            (1 / 2 : ℝ) * (|η| ^ 3 * |Q₂|) := by
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ |η| ^ 3 * (C_rem₁ * K ℓ x) + |η| ^ 3 * (C_rem₂ * K ℓ x) :=
        add_le_add (le_trans hTaylor hterm_a) hterm_b
      _ = |η| ^ 3 * (C_tot * K ℓ x) := by simp [C_tot]; ring
  obtain ⟨_, _, _, hdom_f₁⟩ := fderiv_apply_lyap_bound hK hf hφ₁_bdd
  obtain ⟨_, _, _, hdom_f₂⟩ := fderiv_apply_lyap_bound hK hf hφ₂_bdd
  have hint_f : Integrable f μ := integrable_of_dominated_lyap hK
    hf_smooth.continuous.aestronglyMeasurable (fun x => by
      simpa [M₀, iteratedFDeriv_zero_apply, Real.norm_eq_abs] using
        abs_le_weightedSupNorm_mul (hK.one_le n₀) hf₀ x)
  have hint_Df₁ : Integrable (fun x => fderiv ℝ f x (φ₁ x)) μ :=
    integrable_of_dominated_lyap hK (aestronglyMeasurable_fderiv_apply hf_smooth hφ₁_meas) hdom_f₁
  have hint_Df₂ : Integrable (fun x => fderiv ℝ f x (φ₂ x)) μ :=
    integrable_of_dominated_lyap hK (aestronglyMeasurable_fderiv_apply hf_smooth hφ₂_meas) hdom_f₂
  have hint_D2 : Integrable (fun x => iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x]) μ := by
    obtain ⟨m_d2, C_d2, _, hd2⟩ := lyap_sq_mul_bound hK n n₂
    have haesm : AEStronglyMeasurable (fun x => iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x]) μ := by
      have heq : (fun x => iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x]) =
          fun x => fderiv ℝ (fderiv ℝ f) x (φ₁ x) (φ₁ x) := by
        ext x; exact iteratedFDeriv_two_apply f x ![φ₁ x, φ₁ x]
      rw [heq]
      have hDDf_cont : Continuous (fderiv ℝ (fderiv ℝ f)) :=
        ((hf_smooth.fderiv_right (m := 1) le_top).continuous_fderiv one_ne_zero)
      have h1 : AEStronglyMeasurable (fun x => fderiv ℝ (fderiv ℝ f) x (φ₁ x)) μ :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
          (hDDf_cont.aestronglyMeasurable.prodMk hφ₁_meas)
      exact (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
        (h1.prodMk hφ₁_meas)
    refine integrable_of_dominated_lyap hK haesm
      (m := m_d2) (C := M₂ * (Real.sqrt d * A₁) ^ 2 * C_d2) (fun x => ?_)
    have hKn_nonneg : 0 ≤ K n x := le_trans zero_le_one (hK.one_le n x)
    have hKn₂_nonneg : 0 ≤ K n₂ x := le_trans zero_le_one (hK.one_le n₂ x)
    have hb : |iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x]| ≤
        ‖iteratedFDeriv ℝ 2 f x‖ * ‖φ₁ x‖ * ‖φ₁ x‖ := by
      simpa [Real.norm_eq_abs, Fin.prod_univ_two, mul_assoc] using
        ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 f x) ![φ₁ x, φ₁ x]
    have hD2_norm : ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂ * K n₂ x := by
      simpa [M₂, abs_of_nonneg (norm_nonneg _)] using
        abs_le_weightedSupNorm_mul (hK.one_le n₂) hf₂ x
    calc
      |iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x]|
          ≤ (M₂ * K n₂ x) * (Real.sqrt d * A₁ * K n x) * (Real.sqrt d * A₁ * K n x) :=
        le_trans hb (mul_le_mul (mul_le_mul hD2_norm (hφ₁_norm x) (norm_nonneg _)
          (by positivity)) (hφ₁_norm x) (norm_nonneg _) (by positivity))
      _ = M₂ * (Real.sqrt d * A₁) ^ 2 * (K n x ^ 2 * K n₂ x) := by ring
      _ ≤ M₂ * (Real.sqrt d * A₁) ^ 2 * (C_d2 * K m_d2 x) :=
        mul_le_mul_of_nonneg_left (hd2 x) (by positivity)
      _ = M₂ * (Real.sqrt d * A₁) ^ 2 * C_d2 * K m_d2 x := by ring
  refine ⟨C_tot * ∫ x, K ℓ x ∂μ,
    mul_nonneg hC_tot (integral_nonneg fun x => le_trans zero_le_one (hK.one_le ℓ x)),
    fun η hη_mem => ?_⟩
  have hint_fΦ : Integrable (fun x => f (secondOrderMap φ₁ φ₂ η x)) μ := by
    have hmap_meas : AEStronglyMeasurable (secondOrderMap φ₁ φ₂ η) μ := by
      have heq : secondOrderMap φ₁ φ₂ η = fun x => x + (η • φ₁ x + (η ^ 2) • φ₂ x) := by
        ext x; simp [secondOrderMap_apply, add_assoc]
      rw [heq]
      exact aestronglyMeasurable_id.add
        ((hφ₁_meas.const_smul η).add (hφ₂_meas.const_smul (η ^ 2)))
    refine integrable_of_dominated_lyap hK
      (hf_smooth.continuous.comp_aestronglyMeasurable hmap_meas)
      (m := m₀) (C := M₀ * C_comp₀) (fun x => ?_)
    have h1 : |f (secondOrderMap φ₁ φ₂ η x)| ≤ M₀ * K n₀ (secondOrderMap φ₁ φ₂ η x) := by
      simpa [M₀, iteratedFDeriv_zero_apply, Real.norm_eq_abs] using
        abs_le_weightedSupNorm_mul (hK.one_le n₀) hf₀ (secondOrderMap φ₁ φ₂ η x)
    have h2 : K n₀ (secondOrderMap φ₁ φ₂ η x) ≤ C_comp₀ * K m₀ x := by
      simpa [one_smul, add_assoc] using hcomp₀ 1 (right_mem_Icc.mpr zero_le_one) η hη_mem x
    calc
      |f (secondOrderMap φ₁ φ₂ η x)| ≤ M₀ * (C_comp₀ * K m₀ x) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 hM₀)
      _ = (M₀ * C_comp₀) * K m₀ x := by ring
  have hint_pde₂ : Integrable
      (fun x => fderiv ℝ f x (φ₂ x) + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x]) μ :=
    hint_Df₂.add (hint_D2.const_mul _)
  have h_id : ∫ x, f (secondOrderMap φ₁ φ₂ η x) ∂μ - ∫ x, f x ∂μ - η * ∫ x, f x * S x ∂μ =
      ∫ x, (f (secondOrderMap φ₁ φ₂ η x) - f x - η * fderiv ℝ f x (φ₁ x) -
        η ^ 2 * (fderiv ℝ f x (φ₂ x) +
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x])) ∂μ := by
    have h1 := integral_sub hint_fΦ hint_f
    have h2 := integral_sub (hint_fΦ.sub hint_f) (hint_Df₁.const_mul η)
    have h3 := integral_sub ((hint_fΦ.sub hint_f).sub (hint_Df₁.const_mul η))
      (hint_pde₂.const_mul (η ^ 2))
    simp only [Pi.sub_apply] at h1 h2 h3
    rw [h3, h2, h1, integral_const_mul, integral_const_mul,
      solvesFirstOrderAdjointPDE_def.mp hφ₁ f hf,
      solvesSecondOrderAdjointPDE_def.mp hφ₂ f hf]
    ring
  rw [h_id]
  calc
    |∫ x, (f (secondOrderMap φ₁ φ₂ η x) - f x - η * fderiv ℝ f x (φ₁ x) -
        η ^ 2 * (fderiv ℝ f x (φ₂ x) +
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x])) ∂μ|
        ≤ ∫ x, |f (secondOrderMap φ₁ φ₂ η x) - f x - η * fderiv ℝ f x (φ₁ x) -
          η ^ 2 * (fderiv ℝ f x (φ₂ x) +
            (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x])| ∂μ :=
      MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ x, |η| ^ 3 * (C_tot * K ℓ x) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (((hK.integrable ℓ).const_mul C_tot).const_mul (|η| ^ 3))
        (Filter.Eventually.of_forall (hpt_bound η hη_mem))
    _ = |η| ^ 3 * (C_tot * ∫ x, K ℓ x ∂μ) := by rw [integral_const_mul, integral_const_mul]

/-- Proposition 3.4 (first-order finite-$\eta$ bias): under `IsLyapunovFamily μ K`, if
$\varphi_1 \in (B^\infty(\mathcal{K}_n))^d$ solves the first-order weak $L^2(\mu)$-adjoint PDE
with source $S$, then for every $f \in \mathscr{S}$ and $\eta_* > 0$ there exists $C \ge 0$ such
that for all $\eta \in [-\eta_*, \eta_*]$,
$\left|\int f(\Phi_\eta^1(x)) \, d\mu(x) - \int f(x) \, d\mu(x) -
\eta \int f(x) S(x) \, d\mu(x)\right| \le |\eta|^2 C$. -/
theorem finite_eta_bias_firstOrder
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : ℕ} {ηStar : ℝ}
    (hK : IsLyapunovFamily μ K)
    (hφ₁_meas : AEStronglyMeasurable φ₁ μ)
    (hφ₁ : SolvesFirstOrderAdjointPDE μ K S φ₁)
    (hφ₁_bdd : ∀ i : Fin d, InWeightedBInfty (K n) (fun x => φ₁ x i))
    (hf : InWeightedSchwartz K f)
    (hη : 0 < ηStar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Icc (-ηStar) ηStar,
      |∫ x, f (firstOrderMap φ₁ η x) ∂μ - ∫ x, f x ∂μ - η * ∫ x, f x * S x ∂μ| ≤
        |η| ^ 2 * C := by
  obtain ⟨hf_smooth, hf_bdd⟩ := inWeightedSchwartz_def.mp hf
  obtain ⟨n₀, hf₀⟩ := hf_bdd 0
  obtain ⟨n₂, hf₂⟩ := hf_bdd 2
  obtain ⟨A₁, hA₁, _, hφ₁_norm⟩ := vectorField_lyap_bounds hK hφ₁_bdd
  have hzero_bdd : ∀ i : Fin d,
      InWeightedBInfty (K n)
        (fun _ : EuclideanSpace ℝ (Fin d) => (0 : EuclideanSpace ℝ (Fin d)) i) :=
    fun _ => ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩
  obtain ⟨m₀, C_comp₀, hC_comp₀, hcomp₀⟩ :=
    secondOrder_interp_lyap_bound hK (φ₂ := fun _ => 0) (k := n₀) hφ₁_bdd hzero_bdd hη
  obtain ⟨m₂, C_comp₂, hC_comp₂, hcomp₂⟩ :=
    secondOrder_interp_lyap_bound hK (φ₂ := fun _ => 0) (k := n₂) hφ₁_bdd hzero_bdd hη
  obtain ⟨ℓ, C_sq, hC_sq, hsq⟩ := lyap_sq_mul_bound hK n m₂
  let M₀ : ℝ := weightedSupNorm (K n₀) (fun x => ‖iteratedFDeriv ℝ 0 f x‖)
  let M₂ : ℝ := weightedSupNorm (K n₂) (fun x => ‖iteratedFDeriv ℝ 2 f x‖)
  have hM₀ : 0 ≤ M₀ := weightedSupNorm_nonneg (hK.one_le n₀) hf₀
  have hM₂ : 0 ≤ M₂ := weightedSupNorm_nonneg (hK.one_le n₂) hf₂
  let C_tot : ℝ := M₂ * C_comp₂ * (Real.sqrt d * A₁) ^ 2 * C_sq
  have hC_tot : 0 ≤ C_tot := by positivity
  have hpt_bound : ∀ η ∈ Icc (-ηStar) ηStar, ∀ x : EuclideanSpace ℝ (Fin d),
      |f (firstOrderMap φ₁ η x) - f x - η * fderiv ℝ f x (φ₁ x)| ≤ |η| ^ 2 * (C_tot * K ℓ x) := by
    intro η hη_mem x
    have hKn_nonneg : 0 ≤ K n x := le_trans zero_le_one (hK.one_le n x)
    have hKm₂_nonneg : 0 ≤ K m₂ x := le_trans zero_le_one (hK.one_le m₂ x)
    have hTaylor := linePath_taylor_firstOrder_bound hf_smooth x (η • φ₁ x)
      (C := |η| ^ 2 * (M₂ * C_comp₂ * (Real.sqrt d * A₁) ^ 2 * (K n x ^ 2 * K m₂ x)))
      (fun t ht => by
        have hD2 : ‖iteratedFDeriv ℝ 2 f (x + t • (η • φ₁ x))‖ ≤ M₂ * C_comp₂ * K m₂ x := by
          have h1 : ‖iteratedFDeriv ℝ 2 f (x + t • (η • φ₁ x))‖ ≤
              M₂ * K n₂ (x + t • (η • φ₁ x)) := by
            simpa [M₂, abs_of_nonneg (norm_nonneg _)] using
              abs_le_weightedSupNorm_mul (hK.one_le n₂) hf₂ (x + t • (η • φ₁ x))
          have h2 : K n₂ (x + t • (η • φ₁ x)) ≤ C_comp₂ * K m₂ x := by
            simpa using hcomp₂ t ht η hη_mem x
          calc
            ‖iteratedFDeriv ℝ 2 f (x + t • (η • φ₁ x))‖ ≤ M₂ * (C_comp₂ * K m₂ x) :=
              le_trans h1 (mul_le_mul_of_nonneg_left h2 hM₂)
            _ = M₂ * C_comp₂ * K m₂ x := by ring
        have hv2 : ‖η • φ₁ x‖ ^ 2 ≤ |η| ^ 2 * ((Real.sqrt d * A₁) ^ 2 * K n x ^ 2) := by
          calc
            ‖η • φ₁ x‖ ^ 2 = (|η| * ‖φ₁ x‖) ^ 2 := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ (|η| * (Real.sqrt d * A₁ * K n x)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (abs_nonneg η) (norm_nonneg (φ₁ x)))
                (mul_le_mul_of_nonneg_left (hφ₁_norm x) (abs_nonneg η)) 2
            _ = |η| ^ 2 * ((Real.sqrt d * A₁) ^ 2 * K n x ^ 2) := by ring
        calc
          ‖iteratedFDeriv ℝ 2 f (x + t • (η • φ₁ x))‖ * ‖η • φ₁ x‖ ^ 2
              ≤ (M₂ * C_comp₂ * K m₂ x) *
                (|η| ^ 2 * ((Real.sqrt d * A₁) ^ 2 * K n x ^ 2)) :=
            mul_le_mul hD2 hv2 (sq_nonneg _) (by positivity)
          _ = |η| ^ 2 * (M₂ * C_comp₂ * (Real.sqrt d * A₁) ^ 2 *
                (K n x ^ 2 * K m₂ x)) := by ring)
    have hlin : fderiv ℝ f x (η • φ₁ x) = η * fderiv ℝ f x (φ₁ x) := by
      simp [map_smul, smul_eq_mul]
    rw [firstOrderMap_apply, ← hlin]
    calc
      |f (x + η • φ₁ x) - f x - fderiv ℝ f x (η • φ₁ x)|
          ≤ |η| ^ 2 * (M₂ * C_comp₂ * (Real.sqrt d * A₁) ^ 2 * (K n x ^ 2 * K m₂ x)) :=
        hTaylor
      _ ≤ |η| ^ 2 * (M₂ * C_comp₂ * (Real.sqrt d * A₁) ^ 2 * (C_sq * K ℓ x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsq x) (by positivity))
          (sq_nonneg _)
      _ = |η| ^ 2 * (C_tot * K ℓ x) := by simp only [C_tot]; ring
  obtain ⟨_, _, _, hdom_f₁⟩ := fderiv_apply_lyap_bound hK hf hφ₁_bdd
  have hint_f : Integrable f μ := integrable_of_dominated_lyap hK
    hf_smooth.continuous.aestronglyMeasurable (fun x => by
      simpa [M₀, iteratedFDeriv_zero_apply, Real.norm_eq_abs] using
        abs_le_weightedSupNorm_mul (hK.one_le n₀) hf₀ x)
  have hint_Df₁ : Integrable (fun x => fderiv ℝ f x (φ₁ x)) μ :=
    integrable_of_dominated_lyap hK (aestronglyMeasurable_fderiv_apply hf_smooth hφ₁_meas) hdom_f₁
  refine ⟨C_tot * ∫ x, K ℓ x ∂μ,
    mul_nonneg hC_tot (integral_nonneg fun x => le_trans zero_le_one (hK.one_le ℓ x)),
    fun η hη_mem => ?_⟩
  have hint_fΦ : Integrable (fun x => f (firstOrderMap φ₁ η x)) μ := by
    have hmap_meas : AEStronglyMeasurable (firstOrderMap φ₁ η) μ := by
      have heq : firstOrderMap φ₁ η = fun x => x + η • φ₁ x := by
        ext x; simp [firstOrderMap_apply]
      rw [heq]
      exact aestronglyMeasurable_id.add (hφ₁_meas.const_smul η)
    refine integrable_of_dominated_lyap hK
      (hf_smooth.continuous.comp_aestronglyMeasurable hmap_meas)
      (m := m₀) (C := M₀ * C_comp₀) (fun x => ?_)
    have h1 : |f (firstOrderMap φ₁ η x)| ≤ M₀ * K n₀ (firstOrderMap φ₁ η x) := by
      simpa [M₀, iteratedFDeriv_zero_apply, Real.norm_eq_abs] using
        abs_le_weightedSupNorm_mul (hK.one_le n₀) hf₀ (firstOrderMap φ₁ η x)
    have h2 : K n₀ (firstOrderMap φ₁ η x) ≤ C_comp₀ * K m₀ x := by
      simpa [one_smul] using hcomp₀ 1 (right_mem_Icc.mpr zero_le_one) η hη_mem x
    calc
      |f (firstOrderMap φ₁ η x)| ≤ M₀ * (C_comp₀ * K m₀ x) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 hM₀)
      _ = (M₀ * C_comp₀) * K m₀ x := by ring
  have h_id : ∫ x, f (firstOrderMap φ₁ η x) ∂μ - ∫ x, f x ∂μ - η * ∫ x, f x * S x ∂μ =
      ∫ x, (f (firstOrderMap φ₁ η x) - f x - η * fderiv ℝ f x (φ₁ x)) ∂μ := by
    have h1 := integral_sub hint_fΦ hint_f
    have h2 := integral_sub (hint_fΦ.sub hint_f) (hint_Df₁.const_mul η)
    simp only [Pi.sub_apply] at h1 h2
    rw [h2, h1, integral_const_mul, solvesFirstOrderAdjointPDE_def.mp hφ₁ f hf]
  rw [h_id]
  calc
    |∫ x, (f (firstOrderMap φ₁ η x) - f x - η * fderiv ℝ f x (φ₁ x)) ∂μ|
        ≤ ∫ x, |f (firstOrderMap φ₁ η x) - f x - η * fderiv ℝ f x (φ₁ x)| ∂μ :=
      MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ x, |η| ^ 2 * (C_tot * K ℓ x) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (((hK.integrable ℓ).const_mul C_tot).const_mul (|η| ^ 2))
        (Filter.Eventually.of_forall (hpt_bound η hη_mem))
    _ = |η| ^ 2 * (C_tot * ∫ x, K ℓ x ∂μ) := by rw [integral_const_mul, integral_const_mul]

end AdjointKernelAndTaylor

section TTCFAndTotalBias

variable {d : ℕ}

/-- Infinite-time TTCF nonlinear response identity: passing to the limit $T \to +\infty$ in the
finite-time TTCF relation yields $(\mathbb{E}_\eta(R) - \mathbb{E}_0(R))/\eta =
\int_0^{+\infty} \mathbb{E}[R(Y_t^\eta) S(Y_0^\eta)] \, dt$. -/
theorem nonlinear_response_ttcf_identity
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {R S : EuclideanSpace ℝ (Fin d) → ℝ}
    {η E_eta_R : ℝ}
    (hfin : ∀ T : ℝ, 0 ≤ T →
      (∫ x, Q T x ∂μ - ∫ x, R x ∂μ) / η = ∫ t in Ioc (0 : ℝ) T, ∫ x, Q t x * S x ∂μ)
    (htend : Tendsto (fun T => ∫ x, Q T x ∂μ) atTop (nhds E_eta_R))
    (hint : IntegrableOn (fun t => ∫ x, Q t x * S x ∂μ) (Ioi (0 : ℝ))) :
    (E_eta_R - ∫ x, R x ∂μ) / η = ∫ t in Ioi (0 : ℝ), ∫ x, Q t x * S x ∂μ := by
  have hlhs : Tendsto (fun T => (∫ x, Q T x ∂μ - ∫ x, R x ∂μ) / η) atTop
      (nhds ((E_eta_R - ∫ x, R x ∂μ) / η)) := (htend.sub_const _).div_const _
  have hlhs' : Tendsto (fun T => ∫ t in Ioc (0 : ℝ) T, ∫ x, Q t x * S x ∂μ) atTop
      (nhds ((E_eta_R - ∫ x, R x ∂μ) / η)) :=
    hlhs.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT using hfin T hT)
  have hunion : (⋃ T : ℝ, Ioc (0 : ℝ) T) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, ht, _⟩ => ht, fun ht => ⟨t, ht, le_rfl⟩⟩
  have hrhs : Tendsto (fun T => ∫ t in Ioc (0 : ℝ) T, ∫ x, Q t x * S x ∂μ) atTop
      (nhds (∫ t in Ioi (0 : ℝ), ∫ x, Q t x * S x ∂μ)) := by
    rw [← hunion]
    exact MeasureTheory.tendsto_setIntegral_of_monotone
      (fun _ => measurableSet_Ioc) (fun _ _ hab => Ioc_subset_Ioc_right hab) (by rwa [hunion])
  exact tendsto_nhds_unique hlhs' hrhs

/-- Finite-time TTCF truncation bias identity: for any $T \ge 0$, the difference between the
truncated TTCF integral over $(0, T]$ and the full nonlinear response $(\mathbb{E}_\eta(R) -
\mathbb{E}_0(R))/\eta$ equals $-\int_T^{+\infty} \mathbb{E}[R(Y_t^\eta) S(Y_0^\eta)] \, dt$. -/
theorem ttcf_truncation_bias_identity
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {R S : EuclideanSpace ℝ (Fin d) → ℝ}
    {η E_eta_R T : ℝ}
    (hfin : ∀ T' : ℝ, 0 ≤ T' →
      (∫ x, Q T' x ∂μ - ∫ x, R x ∂μ) / η = ∫ t in Ioc (0 : ℝ) T', ∫ x, Q t x * S x ∂μ)
    (htend : Tendsto (fun T' => ∫ x, Q T' x ∂μ) atTop (nhds E_eta_R))
    (hint : IntegrableOn (fun t => ∫ x, Q t x * S x ∂μ) (Ioi (0 : ℝ)))
    (hT : 0 ≤ T) :
    (∫ t in Ioc (0 : ℝ) T, ∫ x, Q t x * S x ∂μ) - (E_eta_R - ∫ x, R x ∂μ) / η =
      -∫ t in Ioi T, ∫ x, Q t x * S x ∂μ := by
  rw [nonlinear_response_ttcf_identity hfin htend hint]
  have hsplit : ∫ t in Ioi (0 : ℝ), ∫ x, Q t x * S x ∂μ =
      (∫ t in Ioc (0 : ℝ) T, ∫ x, Q t x * S x ∂μ) + (∫ t in Ioi T, ∫ x, Q t x * S x ∂μ) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hT))
  linarith

private lemma transient_subtraction_total_bias_of_map
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {R S : EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℕ} {ηStar ρ : ℝ}
    (hK : IsLyapunovFamily μ K)
    (hΦ_meas : ∀ η ∈ Icc (-ηStar) ηStar, Measurable (Φ η))
    (hP_meas : Measurable (Function.uncurry fun t y => P t R y))
    (hΦ_lyap : ∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ η ∈ Icc (-ηStar) ηStar, ∀ x : EuclideanSpace ℝ (Fin d), K k (Φ η x) ≤ C * K m x)
    (hDecay : HasSemigroupDecay μ K P)
    (hInv : IsGeneratorInvertible μ K P L)
    (hRS : InWeightedSchwartz K R)
    (hR0 : IsZeroMean μ R)
    (hρ : ∀ Ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      InWeightedSchwartz K Ψ → IsZeroMean μ Ψ → (∀ x, -L Ψ x = R x) →
      (∀ x, (∫ t in Ioi (0 : ℝ), P t R x) = Ψ x) → ρ = ∫ x, Ψ x * S x ∂μ)
    (hBias : ∀ Ψ : EuclideanSpace ℝ (Fin d) → ℝ, InWeightedSchwartz K Ψ →
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ η ∈ Icc (-ηStar) ηStar,
        |∫ x, Ψ (Φ η x) ∂μ - ∫ x, Ψ x ∂μ - η * ∫ x, Ψ x * S x ∂μ| ≤ |η| ^ (p + 1) * C₁) :
    ∃ (C lam : ℝ), 0 ≤ C ∧ 0 < lam ∧
      ∀ T : ℝ, 0 < T → ∀ η ∈ Icc (-ηStar) ηStar, η ≠ 0 →
        |(1 / η) * (∫ t in Ioc (0 : ℝ) T, ∫ x, P t R (Φ η x) ∂μ) - ρ| ≤
          C * (|η| ^ p + Real.exp (-lam * T) / |η|) := by
  obtain ⟨Ψ, hΨS, hΨ0, hLΨ, hIntΨ⟩ := hInv R hRS hR0
  have hρ_eq : ρ = ∫ x, Ψ x * S x ∂μ := hρ Ψ hΨS hΨ0 hLΨ hIntΨ
  obtain ⟨C₁, hC₁, hbiasΨ⟩ := hBias Ψ hΨS
  obtain ⟨_, hR_bdd⟩ := inWeightedSchwartz_def.mp hRS
  obtain ⟨nR, hRnR₀⟩ := hR_bdd 0
  have hRnR : InWeightedBInfty (K nR) R := by
    rw [inWeightedBInfty_def] at hRnR₀ ⊢
    simpa [iteratedFDeriv_zero_apply, Real.norm_eq_abs] using hRnR₀
  obtain ⟨LR, lam, hLR, hlam, hP_decay⟩ := hDecay nR
  obtain ⟨mR, C_compR, hC_compR, hcompR⟩ := hΦ_lyap nR
  let MR : ℝ := weightedSupNorm (K nR) R
  have hMR : 0 ≤ MR := weightedSupNorm_nonneg (hK.one_le nR) hRnR
  let M_tail : ℝ := LR * MR * C_compR
  have hM_tail : 0 ≤ M_tail := by positivity
  let C₂ : ℝ := (M_tail * ∫ x, K mR x ∂μ) / lam
  have hC₂ : 0 ≤ C₂ := div_nonneg
    (mul_nonneg hM_tail (integral_nonneg fun x => le_trans zero_le_one (hK.one_le mR x))) hlam.le
  refine ⟨max C₁ C₂, lam, le_trans hC₁ (le_max_left _ _), hlam, fun T hT η hη_mem hη_ne => ?_⟩
  have hpt_tail : ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d),
      |P t R (Φ η x)| ≤ M_tail * Real.exp (-lam * t) * K mR x := by
    intro t ht x
    obtain ⟨hPt_in, hPt_norm⟩ := hP_decay R hRnR hR0 t ht
    have h1 := abs_le_weightedSupNorm_mul (hK.one_le nR) hPt_in (Φ η x)
    have hK_nonneg : 0 ≤ K nR (Φ η x) := le_trans zero_le_one (hK.one_le nR _)
    calc
      |P t R (Φ η x)| ≤ weightedSupNorm (K nR) (P t R) * K nR (Φ η x) := h1
      _ ≤ (LR * Real.exp (-lam * t) * MR) * (C_compR * K mR x) :=
        mul_le_mul hPt_norm (hcompR η hη_mem x) hK_nonneg (by positivity)
      _ = M_tail * Real.exp (-lam * t) * K mR x := by simp [M_tail]; ring
  have hint_prod : Integrable
      (Function.uncurry fun t (x : EuclideanSpace ℝ (Fin d)) => P t R (Φ η x))
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    have hmeas_fn : Measurable
        (Function.uncurry fun t (x : EuclideanSpace ℝ (Fin d)) => P t R (Φ η x)) :=
      hP_meas.comp (measurable_fst.prodMk ((hΦ_meas η hη_mem).comp measurable_snd))
    have hdom_int : Integrable
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (M_tail * Real.exp (-lam * p.1)) * K mR p.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul M_tail).mul_prod (hK.integrable mR)
    have hfst_ae : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), p.1 ∈ Ioi (0 : ℝ) := by
      rw [ae_iff]
      have hsub : {p : ℝ × EuclideanSpace ℝ (Fin d) | ¬p.1 ∈ Ioi (0 : ℝ)} ⊆
          (Ioi (0 : ℝ))ᶜ ×ˢ univ := fun _ hp => ⟨hp, mem_univ _⟩
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self,
        measure_empty, zero_mul]
    refine hdom_int.mono' hmeas_fn.aestronglyMeasurable ?_
    filter_upwards [hfst_ae] with p hp
    simpa [Function.uncurry, Real.norm_eq_abs, mul_assoc] using hpt_tail p.1 hp.le p.2
  have hint_0 : IntegrableOn (fun t => ∫ x, P t R (Φ η x) ∂μ) (Ioi (0 : ℝ)) :=
    hint_prod.integral_prod_left
  have hsplit_T : ∫ t in Ioc (0 : ℝ) T, ∫ x, P t R (Φ η x) ∂μ =
      (∫ t in Ioi (0 : ℝ), ∫ x, P t R (Φ η x) ∂μ) - (∫ t in Ioi T, ∫ x, P t R (Φ η x) ∂μ) := by
    have hu : ∫ t in Ioi (0 : ℝ), ∫ x, P t R (Φ η x) ∂μ =
        (∫ t in Ioc (0 : ℝ) T, ∫ x, P t R (Φ η x) ∂μ) +
          (∫ t in Ioi T, ∫ x, P t R (Φ η x) ∂μ) := by
      rw [← Ioc_union_Ioi_eq_Ioi hT.le]
      exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_0.mono_set Ioc_subset_Ioi_self) (hint_0.mono_set (Ioi_subset_Ioi hT.le))
    linarith
  have hfubini : (∫ t in Ioi (0 : ℝ), ∫ x, P t R (Φ η x) ∂μ) = ∫ x, Ψ (Φ η x) ∂μ := by
    rw [MeasureTheory.integral_integral_swap hint_prod]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hIntΨ (Φ η x))
  have hΨ_zero : ∫ x, Ψ x ∂μ = 0 := isZeroMean_def.mp hΨ0
  have hbias_term : |(1 / η) * (∫ x, Ψ (Φ η x) ∂μ) - ρ| ≤ C₁ * |η| ^ p := by
    have heq : (1 / η) * (∫ x, Ψ (Φ η x) ∂μ) - ρ =
        (1 / η) * (∫ x, Ψ (Φ η x) ∂μ - ∫ x, Ψ x ∂μ - η * ∫ x, Ψ x * S x ∂μ) := by
      rw [hΨ_zero, hρ_eq, sub_zero]; field_simp [hη_ne]
    rw [heq, abs_mul, abs_div, abs_one]
    calc
      (1 / |η|) * |∫ x, Ψ (Φ η x) ∂μ - ∫ x, Ψ x ∂μ - η * ∫ x, Ψ x * S x ∂μ|
          ≤ (1 / |η|) * (|η| ^ (p + 1) * C₁) := by gcongr; exact hbiasΨ η hη_mem
      _ = C₁ * |η| ^ p := by
        have hη_pos : 0 < |η| := abs_pos.mpr hη_ne
        rw [pow_succ]; field_simp [hη_pos.ne']
  have htail_term : |(1 / η) * (∫ t in Ioi T, ∫ x, P t R (Φ η x) ∂μ)| ≤
      C₂ * (Real.exp (-lam * T) / |η|) := by
    have hinner_int : ∀ t ∈ Ioi T,
        |∫ x, P t R (Φ η x) ∂μ| ≤ (M_tail * ∫ x, K mR x ∂μ) * Real.exp (-lam * t) := by
      intro t ht
      calc
        |∫ x, P t R (Φ η x) ∂μ| ≤ ∫ x, |P t R (Φ η x)| ∂μ :=
          MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ x, (M_tail * Real.exp (-lam * t)) * K mR x ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            ((hK.integrable mR).const_mul (M_tail * Real.exp (-lam * t)))
            (Filter.Eventually.of_forall fun x => ?_)
          simpa [mul_assoc] using hpt_tail t (le_trans hT.le ht.le) x
        _ = (M_tail * ∫ x, K mR x ∂μ) * Real.exp (-lam * t) := by
          rw [integral_const_mul]; ring
    have houter : |∫ t in Ioi T, ∫ x, P t R (Φ η x) ∂μ| ≤ C₂ * Real.exp (-lam * T) := by
      calc
        |∫ t in Ioi T, ∫ x, P t R (Φ η x) ∂μ| ≤ ∫ t in Ioi T, |∫ x, P t R (Φ η x) ∂μ| :=
          MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioi T, (M_tail * ∫ x, K mR x ∂μ) * Real.exp (-lam * t) := by
          refine setIntegral_mono_on (hint_0.mono_set (Ioi_subset_Ioi hT.le)).norm
            ((integrableOn_exp_mul_Ioi (by linarith) T).const_mul _) measurableSet_Ioi hinner_int
        _ = (M_tail * ∫ x, K mR x ∂μ) * (∫ t in Ioi T, Real.exp (-lam * t)) :=
          integral_const_mul _ _
        _ = (M_tail * ∫ x, K mR x ∂μ) * (-Real.exp (-lam * T) / (-lam)) := by
          rw [integral_exp_mul_Ioi (by linarith) T]
        _ = C₂ * Real.exp (-lam * T) := by simp only [C₂]; field_simp [hlam.ne']
    rw [abs_mul, abs_div, abs_one]
    calc
      (1 / |η|) * |∫ t in Ioi T, ∫ x, P t R (Φ η x) ∂μ|
          ≤ (1 / |η|) * (C₂ * Real.exp (-lam * T)) := by gcongr
      _ = C₂ * (Real.exp (-lam * T) / |η|) := by ring
  have hdecomp : (1 / η) * (∫ t in Ioc (0 : ℝ) T, ∫ x, P t R (Φ η x) ∂μ) - ρ =
      ((1 / η) * (∫ x, Ψ (Φ η x) ∂μ) - ρ) -
        (1 / η) * (∫ t in Ioi T, ∫ x, P t R (Φ η x) ∂μ) := by
    rw [hsplit_T, hfubini]; ring
  rw [hdecomp]
  calc
    |((1 / η) * (∫ x, Ψ (Φ η x) ∂μ) - ρ) -
        (1 / η) * (∫ t in Ioi T, ∫ x, P t R (Φ η x) ∂μ)|
        ≤ |(1 / η) * (∫ x, Ψ (Φ η x) ∂μ) - ρ| +
          |(1 / η) * (∫ t in Ioi T, ∫ x, P t R (Φ η x) ∂μ)| := abs_sub _ _
    _ ≤ C₁ * |η| ^ p + C₂ * (Real.exp (-lam * T) / |η|) := add_le_add hbias_term htail_term
    _ ≤ max C₁ C₂ * |η| ^ p + max C₁ C₂ * (Real.exp (-lam * T) / |η|) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = max C₁ C₂ * (|η| ^ p + Real.exp (-lam * T) / |η|) := by ring

/-- Corollary 3.7 (total bias of the second-order transient subtraction estimator): combining the
$\mathcal{O}(\eta^2)$ finite-$\eta$ expansion on the Poisson inverse $-\mathcal{L}^{-1} R$ with
exponential semigroup decay yields $|(1/\eta)\int_0^T \int P_t R(\Phi_\eta^2(x)) \, d\mu(x) \, dt -
\rho| \le C (|\eta|^2 + \mathrm{e}^{-\lambda T} / |\eta|)$ for all $T > 0$ and
$\eta \in [-\eta_*, \eta_*] \setminus \{0\}$. -/
theorem transient_subtraction_total_bias
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {R S : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {ηStar ρ : ℝ}
    (hK : IsLyapunovFamily μ K)
    (hφ₁_meas : Measurable φ₁)
    (hφ₂_meas : Measurable φ₂)
    (hP_meas : Measurable (Function.uncurry fun t y => P t R y))
    (hφ₁ : SolvesFirstOrderAdjointPDE μ K S φ₁)
    (hφ₂ : SolvesSecondOrderAdjointPDE μ K φ₁ φ₂)
    (hφ₁_bdd : ∀ i : Fin d, InWeightedBInfty (K n) (fun x => φ₁ x i))
    (hφ₂_bdd : ∀ i : Fin d, InWeightedBInfty (K n) (fun x => φ₂ x i))
    (hDecay : HasSemigroupDecay μ K P)
    (hInv : IsGeneratorInvertible μ K P L)
    (hRS : InWeightedSchwartz K R)
    (hR0 : IsZeroMean μ R)
    (hη : 0 < ηStar)
    (hρ : ∀ Ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      InWeightedSchwartz K Ψ → IsZeroMean μ Ψ → (∀ x, -L Ψ x = R x) →
      (∀ x, (∫ t in Ioi (0 : ℝ), P t R x) = Ψ x) → ρ = ∫ x, Ψ x * S x ∂μ) :
    ∃ (C lam : ℝ), 0 ≤ C ∧ 0 < lam ∧
      ∀ T : ℝ, 0 < T → ∀ η ∈ Icc (-ηStar) ηStar, η ≠ 0 →
        |(1 / η) * (∫ t in Ioc (0 : ℝ) T, ∫ x, P t R (secondOrderMap φ₁ φ₂ η x) ∂μ) - ρ| ≤
          C * (|η| ^ 2 + Real.exp (-lam * T) / |η|) := by
  refine transient_subtraction_total_bias_of_map hK
    (fun η _ => by
      have heq : secondOrderMap φ₁ φ₂ η = fun x => x + η • φ₁ x + (η ^ 2) • φ₂ x := by
        ext x; simp [secondOrderMap_apply, add_assoc]
      rw [heq]
      exact (measurable_id.add (hφ₁_meas.const_smul η)).add (hφ₂_meas.const_smul (η ^ 2)))
    hP_meas
    (fun k => by
      obtain ⟨m, C, hC, hcomp⟩ := secondOrder_interp_lyap_bound hK (k := k) hφ₁_bdd hφ₂_bdd hη
      exact ⟨m, C, hC, fun η hη_mem x => by
        simpa [one_smul, add_assoc] using hcomp 1 (right_mem_Icc.mpr zero_le_one) η hη_mem x⟩)
    hDecay hInv hRS hR0 hρ
    (fun Ψ hΨS => finite_eta_bias_secondOrder hK hφ₁_meas.aestronglyMeasurable
      hφ₂_meas.aestronglyMeasurable hφ₁ hφ₂ hφ₁_bdd hφ₂_bdd hΨS hη)

/-- Corollary 3.7 (total bias of the first-order transient subtraction estimator): combining the
$\mathcal{O}(|\eta|)$ finite-$\eta$ expansion on $-\mathcal{L}^{-1} R$ with exponential
semigroup decay yields $|(1/\eta)\int_0^T \int P_t R(\Phi_\eta^1(x)) \, d\mu(x) \, dt - \rho| \le
C (|\eta| + \mathrm{e}^{-\lambda T} / |\eta|)$ for all $T > 0$ and
$\eta \in [-\eta_*, \eta_*] \setminus \{0\}$. -/
theorem transient_subtraction_total_bias_firstOrder
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {R S : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {ηStar ρ : ℝ}
    (hK : IsLyapunovFamily μ K)
    (hφ₁_meas : Measurable φ₁)
    (hP_meas : Measurable (Function.uncurry fun t y => P t R y))
    (hφ₁ : SolvesFirstOrderAdjointPDE μ K S φ₁)
    (hφ₁_bdd : ∀ i : Fin d, InWeightedBInfty (K n) (fun x => φ₁ x i))
    (hDecay : HasSemigroupDecay μ K P)
    (hInv : IsGeneratorInvertible μ K P L)
    (hRS : InWeightedSchwartz K R)
    (hR0 : IsZeroMean μ R)
    (hη : 0 < ηStar)
    (hρ : ∀ Ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      InWeightedSchwartz K Ψ → IsZeroMean μ Ψ → (∀ x, -L Ψ x = R x) →
      (∀ x, (∫ t in Ioi (0 : ℝ), P t R x) = Ψ x) → ρ = ∫ x, Ψ x * S x ∂μ) :
    ∃ (C lam : ℝ), 0 ≤ C ∧ 0 < lam ∧
      ∀ T : ℝ, 0 < T → ∀ η ∈ Icc (-ηStar) ηStar, η ≠ 0 →
        |(1 / η) * (∫ t in Ioc (0 : ℝ) T, ∫ x, P t R (firstOrderMap φ₁ η x) ∂μ) - ρ| ≤
          C * (|η| + Real.exp (-lam * T) / |η|) := by
  have hzero_bdd : ∀ i : Fin d,
      InWeightedBInfty (K n)
        (fun _ : EuclideanSpace ℝ (Fin d) => (0 : EuclideanSpace ℝ (Fin d)) i) :=
    fun _ => ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩
  simpa only [pow_one] using transient_subtraction_total_bias_of_map hK
    (fun η _ => by
      have heq : firstOrderMap φ₁ η = fun x => x + η • φ₁ x := by
        ext x; simp [firstOrderMap_apply]
      rw [heq]
      exact measurable_id.add (hφ₁_meas.const_smul η))
    hP_meas
    (fun k => by
      obtain ⟨m, C, hC, hcomp⟩ := secondOrder_interp_lyap_bound hK (φ₂ := fun _ => 0)
        (k := k) hφ₁_bdd hzero_bdd hη
      exact ⟨m, C, hC, fun η hη_mem x => by
        simpa [one_smul] using hcomp 1 (right_mem_Icc.mpr zero_le_one) η hη_mem x⟩)
    hDecay hInv hRS hR0 hρ
    (fun Ψ hΨS => finite_eta_bias_firstOrder hK hφ₁_meas.aestronglyMeasurable
      hφ₁ hφ₁_bdd hΨS hη)

end TTCFAndTotalBias

end Papers.arxiv_2410_00212
