module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.Defs

import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Integral Maximum Principle and Weighted Heat-Kernel Norms on Graphs

This module formalizes the discrete integral maximum principle for adapted Hamilton-Jacobi
(eikonal) subsolutions and the resulting weighted $\ell^2$-norm estimates for the minimal heat
kernel on locally finite weighted graphs supporting an intrinsic path metric
(`arXiv:2410.11715v1`, Sections 4 and 5), under standard Lean axioms.

## Main declarations

- **Elementary discrete gradient-exponential identities**:
  `Papers.arxiv_2410_11715.elementary_grad_mul_exp`,
  `Papers.arxiv_2410_11715.elementary_abs_grad_exp_half`,
  `Papers.arxiv_2410_11715.elementary_prod_grad_exp_le`.
- **Eikonal subsolutions and finite/global integral maximum principles**:
  `Papers.arxiv_2410_11715.IsEikonalSubsolutionOn`,
  `Papers.arxiv_2410_11715.antitoneOn_dirichlet_weighted_norm`,
  `Papers.arxiv_2410_11715.antitoneOn_ennreal_minimalHeatApply_weighted_norm_Icc`,
  `Papers.arxiv_2410_11715.antitoneOn_ennreal_minimalHeatApply_weighted_norm_Ici`,
  `Papers.arxiv_2410_11715.summable_and_le_minimalHeatApply_weighted_norm_Icc`,
  `Papers.arxiv_2410_11715.summable_and_le_minimalHeatApply_weighted_norm_Ici`.
- **Eikonal rate, weighted heat-kernel $\ell^2$-norms, and explicit Hamilton-Jacobi solutions**:
  `Papers.arxiv_2410_11715.eikonalRate`, `Papers.arxiv_2410_11715.heatKernelWeightedNormSq`,
  `Papers.arxiv_2410_11715.tsum_heatKernel_sq_inv_le_of_minimalHeatApply`,
  `Papers.arxiv_2410_11715.tsum_heatKernel_sq_inv_le_of_subsolution`,
  `Papers.arxiv_2410_11715.eikonal_heatKernel_weighted_norm_le_inv_measure`,
  `Papers.arxiv_2410_11715.eikonal_heatKernel_weighted_norm_le_mul_time`,
  `Papers.arxiv_2410_11715.truncDist`, `Papers.arxiv_2410_11715.omegaBack`,
  `Papers.arxiv_2410_11715.omegaFwd`, `Papers.arxiv_2410_11715.omegaFull`,
  `Papers.arxiv_2410_11715.isEikonalSubsolutionOn_omegaBack`,
  `Papers.arxiv_2410_11715.isEikonalSubsolutionOn_omegaFwd`,
  `Papers.arxiv_2410_11715.isEikonalSubsolutionOn_omegaFull`,
  `Papers.arxiv_2410_11715.tsum_heatKernel_sq_exp_truncDist_le_inv_measure`,
  `Papers.arxiv_2410_11715.tsum_heatKernel_sq_exp_truncDist_le_mul_time`,
  `Papers.arxiv_2410_11715.antitoneOn_exp_spectralBottom_mul_truncWeightNormSq`,
  `Papers.arxiv_2410_11715.antitoneOn_exp_spectralBottom_mul_heatKernelWeightedNormSq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.11715v1`):
- Section 4 (`main.tex:1522–1666`, finite-domain Dirichlet eikonal
  monotonicity `main.tex:1583–1650`, and `\label{thm:intmaxprinciple}`).
- Section 5 (`main.tex:1678–1878`, definitions of $h(\eta)$ and $E_\eta(x, t)$, and
  `\label{lem:kappabound}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Elementary Discrete Gradient-Exponential Identities -/

section ElementaryIdentities

variable {X : Type*}

/-- Pointwise discrete Leibniz-type identity decomposing the product of edge differences
$(u(x) - u(y))(u(x) e^{\omega(x)} - u(y) e^{\omega(y)})$ into a squared weighted gradient minus a
symmetric exponential-difference cross term. -/
theorem elementary_grad_mul_exp (u ω : X → ℝ) (x y : X) :
    (u x - u y) * (u x * Real.exp (ω x) - u y * Real.exp (ω y)) =
      (u x * Real.exp (ω x / 2) - u y * Real.exp (ω y / 2)) ^ 2 -
        u x * u y * (Real.exp (ω x / 2) - Real.exp (ω y / 2)) ^ 2 := by
  have hx : Real.exp (ω x) = (Real.exp (ω x / 2)) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  have hy : Real.exp (ω y) = (Real.exp (ω y / 2)) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  rw [hx, hy]; ring

/-- Representation of $|(e^{\omega(x)/2} - e^{\omega(y)/2})(e^{-\omega(x)/2} - e^{-\omega(y)/2})|$
as $e^{-(\omega(x) + \omega(y)) / 2} (e^{\omega(x)/2} - e^{\omega(y)/2})^2$. -/
theorem elementary_abs_grad_exp_half_eq_exp_mul_sq (ω : X → ℝ) (x y : X) :
    |(Real.exp (ω x / 2) - Real.exp (ω y / 2)) *
        (Real.exp (-ω x / 2) - Real.exp (-ω y / 2))| =
      Real.exp (-(ω x + ω y) / 2) * (Real.exp (ω x / 2) - Real.exp (ω y / 2)) ^ 2 := by
  have hsplit : Real.exp (-(ω x + ω y) / 2) = Real.exp (-ω x / 2) * Real.exp (-ω y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-ω x / 2) * Real.exp (ω x / 2) = 1 := by rw [← Real.exp_add]; simp [neg_div]
  have h2 : Real.exp (-ω y / 2) * Real.exp (ω y / 2) = 1 := by rw [← Real.exp_add]; simp [neg_div]
  have hprod : (Real.exp (ω x / 2) - Real.exp (ω y / 2)) *
      (Real.exp (-ω x / 2) - Real.exp (-ω y / 2)) =
      -(Real.exp (-(ω x + ω y) / 2) * (Real.exp (ω x / 2) - Real.exp (ω y / 2)) ^ 2) := by
    rw [hsplit]
    calc (Real.exp (ω x / 2) - Real.exp (ω y / 2)) *
            (Real.exp (-ω x / 2) - Real.exp (-ω y / 2))
        = (Real.exp (ω x / 2) - Real.exp (ω y / 2)) *
            (Real.exp (-ω x / 2) * (Real.exp (-ω y / 2) * Real.exp (ω y / 2)) -
              Real.exp (-ω y / 2) * (Real.exp (-ω x / 2) * Real.exp (ω x / 2))) := by
          rw [h1, h2, mul_one, mul_one]
      _ = -(Real.exp (-ω x / 2) * Real.exp (-ω y / 2) *
            (Real.exp (ω x / 2) - Real.exp (ω y / 2)) ^ 2) := by ring
  rw [hprod, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]

/-- Representation of $|(e^{\omega(x)/2} - e^{\omega(y)/2})(e^{-\omega(x)/2} - e^{-\omega(y)/2})|$
as $2 (\cosh((\omega(x) - \omega(y)) / 2) - 1)$. -/
theorem elementary_abs_grad_exp_half_eq_cosh (ω : X → ℝ) (x y : X) :
    |(Real.exp (ω x / 2) - Real.exp (ω y / 2)) *
        (Real.exp (-ω x / 2) - Real.exp (-ω y / 2))| =
      2 * (Real.cosh ((ω x - ω y) / 2) - 1) := by
  rw [elementary_abs_grad_exp_half_eq_exp_mul_sq, Real.cosh_eq]
  have h1 : Real.exp (-(ω x + ω y) / 2) * (Real.exp (ω x / 2)) ^ 2 =
      Real.exp ((ω x - ω y) / 2) := by
    rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(ω x + ω y) / 2) * (Real.exp (ω y / 2)) ^ 2 =
      Real.exp (-((ω x - ω y) / 2)) := by
    rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(ω x + ω y) / 2) * (Real.exp (ω x / 2) * Real.exp (ω y / 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add,
      show -(ω x + ω y) / 2 + (ω x / 2 + ω y / 2) = 0 by ring, Real.exp_zero]
  calc Real.exp (-(ω x + ω y) / 2) * (Real.exp (ω x / 2) - Real.exp (ω y / 2)) ^ 2
      = Real.exp (-(ω x + ω y) / 2) * (Real.exp (ω x / 2)) ^ 2 +
          Real.exp (-(ω x + ω y) / 2) * (Real.exp (ω y / 2)) ^ 2 -
          2 * (Real.exp (-(ω x + ω y) / 2) *
            (Real.exp (ω x / 2) * Real.exp (ω y / 2))) := by ring
    _ = 2 * ((Real.exp ((ω x - ω y) / 2) + Real.exp (-((ω x - ω y) / 2))) / 2 - 1) := by
        rw [h1, h2, h3]; ring

/-- Hyperbolic-cosine and exponential-square identities for the absolute product of
half-exponential gradients. -/
theorem elementary_abs_grad_exp_half (ω : X → ℝ) (x y : X) :
    |(Real.exp (ω x / 2) - Real.exp (ω y / 2)) *
        (Real.exp (-ω x / 2) - Real.exp (-ω y / 2))| =
      2 * (Real.cosh ((ω x - ω y) / 2) - 1) ∧
    |(Real.exp (ω x / 2) - Real.exp (ω y / 2)) *
        (Real.exp (-ω x / 2) - Real.exp (-ω y / 2))| =
      Real.exp (-(ω x + ω y) / 2) * (Real.exp (ω x / 2) - Real.exp (ω y / 2)) ^ 2 :=
  ⟨elementary_abs_grad_exp_half_eq_cosh ω x y,
    elementary_abs_grad_exp_half_eq_exp_mul_sq ω x y⟩

/-- Cauchy-Schwarz upper bound on $u(x) u(y) (e^{\omega(x)/2} - e^{\omega(y)/2})^2$ in terms of
$|(e^{\omega(x)/2} - e^{\omega(y)/2})(e^{-\omega(x)/2} - e^{-\omega(y)/2})|$. -/
theorem elementary_prod_grad_exp_le (u ω : X → ℝ) (x y : X) :
    u x * u y * (Real.exp (ω x / 2) - Real.exp (ω y / 2)) ^ 2 ≤
      (1 / 2) * (u x) ^ 2 * Real.exp (ω x) *
        |(Real.exp (ω x / 2) - Real.exp (ω y / 2)) *
          (Real.exp (-ω x / 2) - Real.exp (-ω y / 2))| +
      (1 / 2) * (u y) ^ 2 * Real.exp (ω y) *
        |(Real.exp (ω x / 2) - Real.exp (ω y / 2)) *
          (Real.exp (-ω x / 2) - Real.exp (-ω y / 2))| := by
  set A : ℝ := |(Real.exp (ω x / 2) - Real.exp (ω y / 2)) *
    (Real.exp (-ω x / 2) - Real.exp (-ω y / 2))|
  have hA : (Real.exp (ω x / 2) - Real.exp (ω y / 2)) ^ 2 =
      Real.exp (ω x / 2) * Real.exp (ω y / 2) * A := by
    rw [show A = Real.exp (-(ω x + ω y) / 2) *
        (Real.exp (ω x / 2) - Real.exp (ω y / 2)) ^ 2 from
      elementary_abs_grad_exp_half_eq_exp_mul_sq ω x y, ← mul_assoc, ← Real.exp_add,
      ← Real.exp_add, show ω x / 2 + ω y / 2 + -(ω x + ω y) / 2 = 0 by ring, Real.exp_zero,
      one_mul]
  have hx : Real.exp (ω x) = (Real.exp (ω x / 2)) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  have hy : Real.exp (ω y) = (Real.exp (ω y / 2)) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  have hab : (u x * Real.exp (ω x / 2)) * (u y * Real.exp (ω y / 2)) ≤
      (1 / 2) * (u x * Real.exp (ω x / 2)) ^ 2 +
        (1 / 2) * (u y * Real.exp (ω y / 2)) ^ 2 := by
    nlinarith [sq_nonneg (u x * Real.exp (ω x / 2) - u y * Real.exp (ω y / 2))]
  have hA_nonneg : 0 ≤ A := abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hab hA_nonneg
  rw [hA, hx, hy]
  calc u x * u y * (Real.exp (ω x / 2) * Real.exp (ω y / 2) * A)
      = (u x * Real.exp (ω x / 2)) * (u y * Real.exp (ω y / 2)) * A := by ring
    _ ≤ ((1 / 2) * (u x * Real.exp (ω x / 2)) ^ 2 +
          (1 / 2) * (u y * Real.exp (ω y / 2)) ^ 2) * A := hmul
    _ = (1 / 2) * (u x) ^ 2 * (Real.exp (ω x / 2)) ^ 2 * A +
          (1 / 2) * (u y) ^ 2 * (Real.exp (ω y / 2)) ^ 2 * A := by ring

end ElementaryIdentities

/-! ### Eikonal Subsolutions and Finite-Domain Dirichlet Integral Maximum Principle -/

section FiniteDomainMaxPrinciple

variable {X : Type*}

/-- Eikonal (adapted Hamilton-Jacobi) subsolution on $[T_1, T_2] \times S$: for every $x \in S$,
$t \mapsto \omega(t, x)$ is continuous on $[T_1, T_2]$, continuously differentiable on
$(T_1, T_2)$, and satisfies the summable discrete eikonal inequality
$\mathrm{d}\Gamma(e^{\omega_t / 2}, e^{-\omega_t / 2})(x) \le -\partial_t \omega_t(x)$ on
$(T_1, T_2)$. -/
def IsEikonalSubsolutionOn (b : X → X → ℝ) (m : X → ℝ) (T₁ T₂ : ℝ) (S : Set X)
    (ω : ℝ → X → ℝ) : Prop :=
  (∀ x ∈ S, ContinuousOn (fun t ↦ ω t x) (Set.Icc T₁ T₂)) ∧
    ∀ x ∈ S, ∃ ω' : ℝ → ℝ,
      ContinuousOn ω' (Set.Ioo T₁ T₂) ∧
        (∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt (fun s ↦ ω s x) (ω' t) t) ∧
        ∀ t ∈ Set.Ioo T₁ T₂,
          Summable (fun y ↦ (b x y / m x) *
            |(Real.exp (ω t x / 2) - Real.exp (ω t y / 2)) *
              (Real.exp (-ω t x / 2) - Real.exp (-ω t y / 2))|) ∧
          dGamma b m (fun z ↦ Real.exp (ω t z / 2))
            (fun z ↦ Real.exp (-ω t z / 2)) x ≤ -ω' t

lemma isEikonalSubsolutionOn_def (b : X → X → ℝ) (m : X → ℝ) (T₁ T₂ : ℝ) (S : Set X)
    (ω : ℝ → X → ℝ) :
    IsEikonalSubsolutionOn b m T₁ T₂ S ω =
      ((∀ x ∈ S, ContinuousOn (fun t ↦ ω t x) (Set.Icc T₁ T₂)) ∧
        ∀ x ∈ S, ∃ ω' : ℝ → ℝ,
          ContinuousOn ω' (Set.Ioo T₁ T₂) ∧
            (∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt (fun s ↦ ω s x) (ω' t) t) ∧
            ∀ t ∈ Set.Ioo T₁ T₂,
              Summable (fun y ↦ (b x y / m x) *
                |(Real.exp (ω t x / 2) - Real.exp (ω t y / 2)) *
                  (Real.exp (-ω t x / 2) - Real.exp (-ω t y / 2))|) ∧
              dGamma b m (fun z ↦ Real.exp (ω t z / 2))
                (fun z ↦ Real.exp (-ω t z / 2)) x ≤ -ω' t) := rfl

@[simp, grind =] lemma isEikonalSubsolutionOn_iff (b : X → X → ℝ) (m : X → ℝ) (T₁ T₂ : ℝ)
    (S : Set X) (ω : ℝ → X → ℝ) :
    IsEikonalSubsolutionOn b m T₁ T₂ S ω ↔
      (∀ x ∈ S, ContinuousOn (fun t ↦ ω t x) (Set.Icc T₁ T₂)) ∧
        ∀ x ∈ S, ∃ ω' : ℝ → ℝ,
          ContinuousOn ω' (Set.Ioo T₁ T₂) ∧
            (∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt (fun s ↦ ω s x) (ω' t) t) ∧
            ∀ t ∈ Set.Ioo T₁ T₂,
              Summable (fun y ↦ (b x y / m x) *
                |(Real.exp (ω t x / 2) - Real.exp (ω t y / 2)) *
                  (Real.exp (-ω t x / 2) - Real.exp (-ω t y / 2))|) ∧
              dGamma b m (fun z ↦ Real.exp (ω t z / 2))
                (fun z ↦ Real.exp (-ω t z / 2)) x ≤ -ω' t := Iff.rfl

/-- Restriction of an eikonal subsolution to $[S_1, S_2] \subseteq [T_1, T_2]$ and
$S' \subseteq S$. -/
theorem IsEikonalSubsolutionOn.mono {b : X → X → ℝ} {m : X → ℝ} {T₁ T₂ S₁ S₂ : ℝ}
    {S S' : Set X} {ω : ℝ → X → ℝ} (hω : IsEikonalSubsolutionOn b m T₁ T₂ S ω)
    (h1 : T₁ ≤ S₁) (h2 : S₂ ≤ T₂) (hS : S' ⊆ S) :
    IsEikonalSubsolutionOn b m S₁ S₂ S' ω := by
  have hIcc := Set.Icc_subset_Icc h1 h2
  have hIoo := Set.Ioo_subset_Ioo h1 h2
  refine ⟨fun x hx ↦ (hω.1 x (hS hx)).mono hIcc, fun x hx ↦ ?_⟩
  obtain ⟨ω', hc, hd, heik⟩ := hω.2 x (hS hx)
  exact ⟨ω', hc.mono hIoo, fun t ht ↦ hd t (hIoo ht), fun t ht ↦ heik t (hIoo ht)⟩

/-- On a locally finite weighted graph, summability of the `dGamma` series in
`IsEikonalSubsolutionOn` holds automatically. -/
theorem isEikonalSubsolutionOn_of_locallyFinite {b : X → X → ℝ}
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} {T₁ T₂ : ℝ} {S : Set X} {ω : ℝ → X → ℝ}
    (hcont : ∀ x ∈ S, ContinuousOn (fun t ↦ ω t x) (Set.Icc T₁ T₂))
    (hderiv : ∀ x ∈ S, ∃ ω' : ℝ → ℝ,
      ContinuousOn ω' (Set.Ioo T₁ T₂) ∧
        (∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt (fun s ↦ ω s x) (ω' t) t) ∧
        ∀ t ∈ Set.Ioo T₁ T₂,
          dGamma b m (fun z ↦ Real.exp (ω t z / 2))
            (fun z ↦ Real.exp (-ω t z / 2)) x ≤ -ω' t) :
    IsEikonalSubsolutionOn b m T₁ T₂ S ω := by
  refine ⟨hcont, fun x hx ↦ ?_⟩
  obtain ⟨ω', hc, hd, heik⟩ := hderiv x hx
  refine ⟨ω', hc, hd, fun t ht ↦ ⟨?_, heik t ht⟩⟩
  refine summable_of_ne_finset_zero (s := (hfin x).toFinset) fun y hy ↦ ?_
  have hb0 : b x y = 0 := by
    by_contra hne
    exact hy ((hfin x).mem_toFinset.mpr hne)
  rw [hb0, zero_div, zero_mul]

private lemma antitoneOn_Icc_of_deriv_nonpos {F F' : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hcont : ContinuousOn F (Set.Icc T₁ T₂))
    (hderiv : ∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt F (F' t) t)
    (hnonpos : ∀ t ∈ Set.Ioo T₁ T₂, F' t ≤ 0) :
    AntitoneOn F (Set.Icc T₁ T₂) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hlt
      (hcont.mono (Set.Icc_subset_Icc hs.1 ht.2))
      (fun r hr ↦ hderiv r ⟨lt_of_le_of_lt hs.1 hr.1, lt_of_lt_of_le hr.2 ht.2⟩)
    have hcIoo : c ∈ Set.Ioo T₁ T₂ :=
      ⟨lt_of_le_of_lt hs.1 hc.1, lt_of_lt_of_le hc.2 ht.2⟩
    have hdiv : (F t - F s) / (t - s) ≤ 0 := hslope ▸ hnonpos c hcIoo
    have hsub : F t - F s ≤ 0 := by
      have hts : 0 < t - s := sub_pos.mpr hlt
      exact (div_nonpos_iff.mp hdiv).resolve_left (fun h ↦ by linarith [h.2]) |>.1
    linarith

private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {A : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    have hsum : (fun r ↦ ∑ i ∈ insert a s, f i r) =
        fun r ↦ f a r + ∑ i ∈ s, f i r :=
      funext fun r ↦ Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def finsetSupportFinsupp (B : Finset X) {f : X → ℝ}
    (hf : ∀ x, x ∉ B → f x = 0) : X →₀ ℝ :=
  Finsupp.onFinset B f fun x hx ↦ by
    by_contra h
    exact hx (hf x h)

private lemma coe_finsetSupportFinsupp (B : Finset X) {f : X → ℝ}
    (hf : ∀ x, x ∉ B → f x = 0) :
    (finsetSupportFinsupp B hf : X → ℝ) = f :=
  funext fun _ ↦ rfl

/-- **Finite-domain integral maximum principle**: for any solution $u$ of the Dirichlet heat
equation on $[T_1, T_2] \times B$ and any eikonal subsolution $\omega$ on $[T_1, T_2] \times B$,
the exponentially weighted $\ell^2(B, m)$-norm
$t \mapsto e^{2 \lambda(B) t} \sum_{x \in B} m(x) u_t(x)^2 e^{\omega_t(x)}$ is non-increasing on
$[T_1, T_2]$. -/
theorem antitoneOn_dirichlet_weighted_norm {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) {T₁ T₂ : ℝ} {B : Finset X} {u ω : ℝ → X → ℝ}
    (hu : IsDirichletHeatSolutionOn b m T₁ T₂ B u)
    (hω : IsEikonalSubsolutionOn b m T₁ T₂ (B : Set X) ω) :
    AntitoneOn
      (fun t ↦ Real.exp (2 * dirichletEigenvalue b m (B : Set X) * t) *
        ∑ x ∈ B, m x * (u t x) ^ 2 * Real.exp (ω t x))
      (Set.Icc T₁ T₂) := by
  classical
  set lam := dirichletEigenvalue b m (B : Set X)
  let ξ : ℝ → ℝ := fun t ↦ ∑ x ∈ B, m x * (u t x) ^ 2 * Real.exp (ω t x)
  let Ξ : ℝ → ℝ := fun t ↦ Real.exp (2 * lam * t) * ξ t
  let ω' : X → ℝ → ℝ := fun x ↦
    if hx : x ∈ (B : Set X) then (hω.2 x hx).choose else fun _ ↦ 0
  have hω'_spec : ∀ x ∈ B, ∀ t ∈ Set.Ioo T₁ T₂,
      HasDerivAt (fun s ↦ ω s x) (ω' x t) t ∧
        Summable (fun y ↦ (b x y / m x) *
          |(Real.exp (ω t x / 2) - Real.exp (ω t y / 2)) *
            (Real.exp (-ω t x / 2) - Real.exp (-ω t y / 2))|) ∧
        dGamma b m (fun z ↦ Real.exp (ω t z / 2))
          (fun z ↦ Real.exp (-ω t z / 2)) x ≤ -ω' x t := by
    intro x hx t ht
    have hxB : x ∈ (B : Set X) := hx
    have hω'_eq : ω' x = (hω.2 x hxB).choose := by simp [ω', hx]
    rw [hω'_eq]
    have hspec := (hω.2 x hxB).choose_spec
    exact ⟨hspec.2.1 t ht, (hspec.2.2 t ht).1, (hspec.2.2 t ht).2⟩
  let ξ' : ℝ → ℝ := fun t ↦
    ∑ x ∈ B,
      (m x * (2 * u t x * (-weightedFormalLaplacian b m (u t) x)) * Real.exp (ω t x) +
        m x * (u t x) ^ 2 * (Real.exp (ω t x) * ω' x t))
  have hξ_cont : ContinuousOn ξ (Set.Icc T₁ T₂) :=
    continuousOn_finset_sum_real B fun x hx ↦
      (continuousOn_const.mul ((hu.1 x).pow 2)).mul
        (Real.continuous_exp.comp_continuousOn (hω.1 x hx))
  have hΞ_cont : ContinuousOn Ξ (Set.Icc T₁ T₂) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hξ_cont
  have hξ_deriv : ∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt ξ (ξ' t) t := by
    intro t ht
    refine hasDerivAt_finset_sum_real B fun x hx ↦ ?_
    have husq_d : HasDerivAt (fun s ↦ (u s x) ^ 2)
        (2 * u t x * (-weightedFormalLaplacian b m (u t) x)) t := by
      rw [show (fun s ↦ (u s x) ^ 2) = (fun s ↦ u s x) * (fun s ↦ u s x) from
        funext fun s ↦ sq (u s x)]
      exact ((hu.2.2 x hx t ht).mul (hu.2.2 x hx t ht)).congr_deriv (by ring)
    exact (husq_d.const_mul (m x)).mul (hω'_spec x hx t ht).1.exp
  have hξ'_le : ∀ t ∈ Set.Ioo T₁ T₂, ξ' t ≤ -2 * lam * ξ t := by
    intro t ht
    have htIcc : t ∈ Set.Icc T₁ T₂ := ⟨ht.1.le, ht.2.le⟩
    have hu_zero : ∀ x, x ∉ B → u t x = 0 := hu.2.1 t htIcc
    let f : X → ℝ := fun x ↦ u t x * Real.exp (ω t x)
    let v : X → ℝ := fun x ↦ u t x * Real.exp (ω t x / 2)
    have hf_zero : ∀ x, x ∉ B → f x = 0 := fun x hx ↦ by simp [f, hu_zero x hx]
    have hv_zero : ∀ x, x ∉ B → v x = 0 := fun x hx ↦ by simp [v, hu_zero x hx]
    let φu := finsetSupportFinsupp B hu_zero
    let φv := finsetSupportFinsupp B hv_zero
    have hφu : (φu : X → ℝ) = u t := coe_finsetSupportFinsupp B hu_zero
    have hφv : (φv : X → ℝ) = v := coe_finsetSupportFinsupp B hv_zero
    have hu_dom : InFormalDomain b (u t) := hφu ▸ inFormalDomain_finsupp b φu
    have hgreen := weighted_green_formula_finset hb hm hf_zero hu_dom
    have hsum_v : Summable (fun p : X × X ↦ b p.1 p.2 * (v p.1 - v p.2) ^ 2) := by
      have hs := summable_prod_edge_diff hb (inFormalDomain_finsupp b φv) φv
      simp only [hφv] at hs; exact hs.congr fun p ↦ by ring
    let q : X × X → ℝ := fun p ↦
      b p.1 p.2 * (u t p.1 * u t p.2 * (Real.exp (ω t p.1 / 2) - Real.exp (ω t p.2 / 2)) ^ 2)
    have hq_supp : ∀ p : X × X, p ∉ B ×ˢ B → q p = 0 := fun p hp ↦ by
      rw [Finset.mem_product, not_and_or] at hp
      rcases hp with hp1 | hp2
      · simp [q, hu_zero p.1 hp1]
      · simp [q, hu_zero p.2 hp2]
    have hsum_q : Summable q := summable_of_ne_finset_zero hq_supp
    have htsum_split :
        (∑' p : X × X, b p.1 p.2 * (f p.1 - f p.2) * (u t p.1 - u t p.2)) =
          (∑' p : X × X, b p.1 p.2 * (v p.1 - v p.2) ^ 2) - ∑' p : X × X, q p := by
      rw [tsum_congr fun p ↦ ?_, hsum_v.tsum_sub hsum_q]
      have hel := elementary_grad_mul_exp (u t) (ω t) p.1 p.2
      calc b p.1 p.2 * (f p.1 - f p.2) * (u t p.1 - u t p.2)
          = b p.1 p.2 * ((u t p.1 - u t p.2) *
              (u t p.1 * Real.exp (ω t p.1) - u t p.2 * Real.exp (ω t p.2))) := by
            dsimp only [f]; ring
        _ = b p.1 p.2 * (v p.1 - v p.2) ^ 2 - q p := by rw [hel]; dsimp only [v, q]; ring
    have hv_norm : ∑ x ∈ B, m x * (v x) ^ 2 = ξ t := Finset.sum_congr rfl fun x _ ↦ by
      dsimp only [v]
      have hexp : (Real.exp (ω t x / 2)) ^ 2 = Real.exp (ω t x) := by
        rw [sq, ← Real.exp_add, add_halves]
      calc m x * (u t x * Real.exp (ω t x / 2)) ^ 2
          = m x * (u t x) ^ 2 * (Real.exp (ω t x / 2)) ^ 2 := by ring
        _ = m x * (u t x) ^ 2 * Real.exp (ω t x) := by rw [hexp]
    have hray : 2 * lam * ξ t ≤ ∑' p : X × X, b p.1 p.2 * (v p.1 - v p.2) ^ 2 := by
      have hr := dirichletEigenvalue_mul_sum_le_laplacian hb hm B hv_zero
      rw [hv_norm, finset_green_formula_zero_compl hb B hv_zero] at hr; linarith
    let A : X → X → ℝ := fun x y ↦
      |(Real.exp (ω t x / 2) - Real.exp (ω t y / 2)) *
        (Real.exp (-ω t x / 2) - Real.exp (-ω t y / 2))|
    have hA_symm : ∀ x y : X, A x y = A y x := fun x y ↦ by
      dsimp only [A]
      rw [← neg_sub (Real.exp (ω t y / 2)), ← neg_sub (Real.exp (-ω t y / 2)), neg_mul_neg]
    have hq_le : (∑' p : X × X, q p) ≤
        -∑ x ∈ B, m x * (u t x) ^ 2 * Real.exp (ω t x) * ω' x t := by
      rw [tsum_eq_sum hq_supp, Finset.sum_product]
      have hstep1 : ∑ x ∈ B, ∑ y ∈ B, q (x, y) ≤
          (1 / 2) * (∑ x ∈ B, ∑ y ∈ B, b x y * (u t x) ^ 2 * Real.exp (ω t x) * A x y) +
          (1 / 2) * (∑ x ∈ B, ∑ y ∈ B, b x y * (u t y) ^ 2 * Real.exp (ω t y) * A x y) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have hel3 := mul_le_mul_of_nonneg_left
          (elementary_prod_grad_exp_le (u t) (ω t) x y) (hb.nonneg x y)
        dsimp only [q, A] at hel3 ⊢; linarith
      have hswap : (∑ x ∈ B, ∑ y ∈ B, b x y * (u t y) ^ 2 * Real.exp (ω t y) * A x y) =
          ∑ x ∈ B, ∑ y ∈ B, b x y * (u t x) ^ 2 * Real.exp (ω t x) * A x y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
          rw [hb.symm x y, hA_symm x y]
      have hstep2 : (∑ x ∈ B, ∑ y ∈ B, b x y * (u t x) ^ 2 * Real.exp (ω t x) * A x y) =
          ∑ x ∈ B, m x * (u t x) ^ 2 * Real.exp (ω t x) * (∑ y ∈ B, (b x y / m x) * A x y) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by have hmx := (hm x).ne'; field_simp [hmx]
      have hstep3 : ∑ x ∈ B, m x * (u t x) ^ 2 * Real.exp (ω t x) *
            (∑ y ∈ B, (b x y / m x) * A x y) ≤
          ∑ x ∈ B, m x * (u t x) ^ 2 * Real.exp (ω t x) * (-ω' x t) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hcoeff : 0 ≤ m x * (u t x) ^ 2 * Real.exp (ω t x) :=
          mul_nonneg (mul_nonneg (hm x).le (sq_nonneg _)) (Real.exp_nonneg _)
        obtain ⟨_, hsumA, hdG⟩ := hω'_spec x hx t ht
        have hle_dG : ∑ y ∈ B, (b x y / m x) * A x y ≤
            dGamma b m (fun z ↦ Real.exp (ω t z / 2))
              (fun z ↦ Real.exp (-ω t z / 2)) x := by
          rw [dGamma_def]
          exact hsumA.sum_le_tsum B fun y _ ↦
            mul_nonneg (div_nonneg (hb.nonneg x y) (hm x).le) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (hle_dG.trans hdG) hcoeff
      have hneg_sum : (∑ x ∈ B, m x * (u t x) ^ 2 * Real.exp (ω t x) * (-ω' x t)) =
          -∑ x ∈ B, m x * (u t x) ^ 2 * Real.exp (ω t x) * ω' x t := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      linarith
    have hξ'_eq : ξ' t =
        -2 * (∑ x ∈ B, m x * f x * weightedFormalLaplacian b m (u t) x) +
          ∑ x ∈ B, m x * (u t x) ^ 2 * Real.exp (ω t x) * ω' x t := by
      dsimp only [ξ', f]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ by ring)
        (Finset.sum_congr rfl fun x _ ↦ by ring)
    rw [hξ'_eq, hgreen, htsum_split]; linarith
  let Ξ' : ℝ → ℝ := fun t ↦ Real.exp (2 * lam * t) * (2 * lam * ξ t + ξ' t)
  have hΞ_deriv : ∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt Ξ (Ξ' t) t := fun t ht ↦ by
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (2 * lam * s))
        (Real.exp (2 * lam * t) * (2 * lam)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * lam)).exp
    exact (hexp_d.mul (hξ_deriv t ht)).congr_deriv (by dsimp only [Ξ']; ring)
  exact antitoneOn_Icc_of_deriv_nonpos hΞ_cont hΞ_deriv fun t ht ↦
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hξ'_le t ht])

end FiniteDomainMaxPrinciple

/-! ### Global Integral Maximum Principle via Finite Exhaustion -/

section GlobalMaxPrinciple

variable {X : Type*}

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma dirichletHeatApply_le_minimalHeatApply_of_nonneg {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : IsVertexMeasure m) (B : Finset X)
    {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf : Summable (fun y ↦ m y * (f y) ^ 2)) (x : X) :
    0 ≤ dirichletHeatApply b m B t f x ∧
      dirichletHeatApply b m B t f x ≤ minimalHeatApply b m t f x := by
  rw [dirichletHeatApply_def, minimalHeatApply_def]
  have h0 : 0 ≤ ∑ z ∈ B, m z * dirichletHeatKernel b m B t x z * f z :=
    Finset.sum_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg (hm z).le (dirichletHeatKernel_nonneg hb hm B ht x z)) (hf_nonneg z)
  have h1 : ∑ z ∈ B, m z * dirichletHeatKernel b m B t x z * f z ≤
      ∑ z ∈ B, m z * minimalHeatKernel b m t x z * f z :=
    Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dirichletHeatKernel_le_minimalHeatKernel hb hm B ht x z)
        (hm z).le) (hf_nonneg z)
  have h2 : ∑ z ∈ B, m z * minimalHeatKernel b m t x z * f z ≤
      ∑' z, m z * minimalHeatKernel b m t x z * f z :=
    (summable_minimalHeatKernel_mul_fun hb hm ht hf x).sum_le_tsum B fun z _ ↦
      mul_nonneg (mul_nonneg (hm z).le (minimalHeatKernel_nonneg hb hm ht x z)) (hf_nonneg z)
  exact ⟨h0, h1.trans h2⟩

private lemma exp_spectralBottom_mul_dirichlet_norm_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) {T : ℝ} {B : Finset X} {f : X → ℝ} {ω : ℝ → X → ℝ}
    (hω : IsEikonalSubsolutionOn b m 0 T Set.univ ω) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hst : s ≤ t) :
    Real.exp (2 * spectralBottom b m * t) *
        (∑ x ∈ B, m x * (dirichletHeatApply b m B t f x) ^ 2 * Real.exp (ω t x)) ≤
      Real.exp (2 * spectralBottom b m * s) *
        (∑ x ∈ B, m x * (dirichletHeatApply b m B s f x) ^ 2 * Real.exp (ω s x)) := by
  by_cases hB : B.Nonempty
  · have hant := antitoneOn_dirichlet_weighted_norm hb hm
      (isDirichletHeatSolutionOn_dirichletHeatApply hb hm 0 T B f)
      (hω.mono le_rfl le_rfl (Set.subset_univ (B : Set X))) hs ht hst
    set lamB := dirichletEigenvalue b m (B : Set X)
    set Lam := spectralBottom b m
    set ξt := ∑ x ∈ B, m x * (dirichletHeatApply b m B t f x) ^ 2 * Real.exp (ω t x)
    set ξs := ∑ x ∈ B, m x * (dirichletHeatApply b m B s f x) ^ 2 * Real.exp (ω s x)
    have hξt_nonneg : 0 ≤ ξt := Finset.sum_nonneg fun x _ ↦
      mul_nonneg (mul_nonneg (hm x).le (sq_nonneg _)) (Real.exp_nonneg _)
    have hdiff : Real.exp (2 * lamB * (t - s)) * ξt ≤ ξs := by
      have hm1 := mul_le_mul_of_nonneg_left hant (Real.exp_nonneg (-2 * lamB * s))
      have heqL : Real.exp (-2 * lamB * s) * (Real.exp (2 * lamB * t) * ξt) =
          Real.exp (2 * lamB * (t - s)) * ξt := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have heqR : Real.exp (-2 * lamB * s) * (Real.exp (2 * lamB * s) * ξs) = ξs := by
        rw [← mul_assoc, ← Real.exp_add, show -2 * lamB * s + 2 * lamB * s = 0 by ring,
          Real.exp_zero, one_mul]
      rwa [heqL, heqR] at hm1
    have hLam_le : Lam ≤ lamB := spectralBottom_le_dirichletEigenvalue_finset hb hm hB
    have hstep := (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith : 2 * Lam ≤ 2 * lamB) (sub_nonneg.mpr hst)))
      hξt_nonneg).trans hdiff
    have hm2 := mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg (2 * Lam * s))
    have heqL2 : Real.exp (2 * Lam * s) * (Real.exp (2 * Lam * (t - s)) * ξt) =
        Real.exp (2 * Lam * t) * ξt := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rwa [heqL2] at hm2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]; simp

/-- **Global integral maximum principle on $[0, T]$ (extended-real form)**: for any non-negative
initial datum $f \in \ell^2(X, m)$ and any global eikonal subsolution $\omega$ on
$[0, T] \times X$, the extended-real weighted $\ell^2$-norm
$t \mapsto e^{2 \Lambda t} \sum_{x \in X} m(x) (P_t f)(x)^2 e^{\omega_t(x)}$ is non-increasing on
$[0, T]$. -/
theorem antitoneOn_ennreal_minimalHeatApply_weighted_norm_Icc {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : IsVertexMeasure m) {T : ℝ} {f : X → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf : Summable (fun x ↦ m x * (f x) ^ 2)) {ω : ℝ → X → ℝ}
    (hω : IsEikonalSubsolutionOn b m 0 T Set.univ ω) :
    AntitoneOn
      (fun t ↦ ENNReal.ofReal (Real.exp (2 * spectralBottom b m * t)) *
        ∑' x, ENNReal.ofReal (m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x)))
      (Set.Icc 0 T) := by
  intro s hs t ht hst
  dsimp only
  set Lam := spectralBottom b m
  rw [tsum_eq_iSup_sum (f := fun x ↦
    ENNReal.ofReal (m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x))),
    ENNReal.mul_iSup]
  refine iSup_le fun F : Finset X ↦ ?_
  have htend_real : Filter.Tendsto
      (fun B : Finset X ↦ Real.exp (2 * Lam * t) *
        ∑ x ∈ F, m x * (dirichletHeatApply b m B t f x) ^ 2 * Real.exp (ω t x))
      Filter.atTop
      (nhds (Real.exp (2 * Lam * t) *
        ∑ x ∈ F, m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x))) :=
    tendsto_const_nhds.mul (tendsto_finset_sum_real F fun x _ ↦
      (tendsto_const_nhds.mul ((tendsto_dirichletHeatApply_atTop hb hm ht.1 hf x).pow 2)).mul
        tendsto_const_nhds)
  have htend := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  have hlim_eq : ENNReal.ofReal (Real.exp (2 * Lam * t)) *
        (∑ x ∈ F, ENNReal.ofReal (m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x))) =
      ENNReal.ofReal (Real.exp (2 * Lam * t) *
        ∑ x ∈ F, m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x)) := by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_sum_of_nonneg]
    exact fun x _ ↦ mul_nonneg (mul_nonneg (hm x).le (sq_nonneg _)) (Real.exp_nonneg _)
  rw [hlim_eq]
  refine le_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop F] with B hFB
  have hsub_sum : ∑ x ∈ F, m x * (dirichletHeatApply b m B t f x) ^ 2 * Real.exp (ω t x) ≤
      ∑ x ∈ B, m x * (dirichletHeatApply b m B t f x) ^ 2 * Real.exp (ω t x) :=
    Finset.sum_le_sum_of_subset_of_nonneg hFB fun x _ _ ↦
      mul_nonneg (mul_nonneg (hm x).le (sq_nonneg _)) (Real.exp_nonneg _)
  have hstep1 := (mul_le_mul_of_nonneg_left hsub_sum (Real.exp_nonneg _)).trans
    (exp_spectralBottom_mul_dirichlet_norm_le hb hm hω hs ht hst)
  refine (ENNReal.ofReal_le_ofReal hstep1).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_sum_of_nonneg
    (fun x _ ↦ mul_nonneg (mul_nonneg (hm x).le (sq_nonneg _)) (Real.exp_nonneg _))]
  refine mul_le_mul_right ?_ _
  refine (Finset.sum_le_sum fun x _ ↦ ENNReal.ofReal_le_ofReal ?_).trans
    (CompleteLattice.summable.sum_le_tsum B fun _ _ ↦ bot_le)
  obtain ⟨hd0, hdle⟩ := dirichletHeatApply_le_minimalHeatApply_of_nonneg hb hm B hs.1
    hf_nonneg hf x
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hdle 2) (hm x).le) (Real.exp_nonneg _)

/-- **Global integral maximum principle on $[0, \infty)$ (extended-real form)**: if $\omega$ is an
eikonal subsolution on $[0, T] \times X$ for every $T > 0$, then
$t \mapsto e^{2 \Lambda t} \sum_{x \in X} m(x) (P_t f)(x)^2 e^{\omega_t(x)}$ is non-increasing on
$[0, \infty)$. -/
theorem antitoneOn_ennreal_minimalHeatApply_weighted_norm_Ici {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : IsVertexMeasure m) {f : X → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf : Summable (fun x ↦ m x * (f x) ^ 2)) {ω : ℝ → X → ℝ}
    (hω : ∀ T : ℝ, 0 < T → IsEikonalSubsolutionOn b m 0 T Set.univ ω) :
    AntitoneOn
      (fun t ↦ ENNReal.ofReal (Real.exp (2 * spectralBottom b m * t)) *
        ∑' x, ENNReal.ofReal (m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x)))
      (Set.Ici 0) := by
  intro s hs t ht hst
  let T := max (t + 1) 1
  exact antitoneOn_ennreal_minimalHeatApply_weighted_norm_Icc hb hm hf_nonneg hf
    (hω T (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
    ⟨hs, hst.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))⟩
    ⟨ht, (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)⟩ hst

/-- **Global integral maximum principle on $[0, T]$ (real-valued summability propagation and
monotonicity)**: if $\omega$ is an eikonal subsolution on $[0, T] \times X$ and
$x \mapsto m(x) (P_s f)(x)^2 e^{\omega_s(x)}$ is summable at $s \in [0, T]$, then for every
$t \in [s, T]$ the weighted norm at time $t$ is summable and satisfies
$e^{2 \Lambda t} \sum_x m(x) (P_t f)(x)^2 e^{\omega_t(x)} \le
e^{2 \Lambda s} \sum_x m(x) (P_s f)(x)^2 e^{\omega_s(x)}$. -/
theorem summable_and_le_minimalHeatApply_weighted_norm_Icc {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : IsVertexMeasure m) {T s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {f : X → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf : Summable (fun x ↦ m x * (f x) ^ 2)) {ω : ℝ → X → ℝ}
    (hω : IsEikonalSubsolutionOn b m 0 T Set.univ ω)
    (hsum_s : Summable (fun x ↦ m x * (minimalHeatApply b m s f x) ^ 2 * Real.exp (ω s x))) :
    Summable (fun x ↦ m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x)) ∧
      Real.exp (2 * spectralBottom b m * t) *
          (∑' x, m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x)) ≤
        Real.exp (2 * spectralBottom b m * s) *
          (∑' x, m x * (minimalHeatApply b m s f x) ^ 2 * Real.exp (ω s x)) := by
  set Lam := spectralBottom b m
  let gt : X → ℝ := fun x ↦ m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x)
  let gs : X → ℝ := fun x ↦ m x * (minimalHeatApply b m s f x) ^ 2 * Real.exp (ω s x)
  have hgt_nonneg : ∀ x, 0 ≤ gt x := fun x ↦
    mul_nonneg (mul_nonneg (hm x).le (sq_nonneg _)) (Real.exp_nonneg _)
  have hgs_nonneg : ∀ x, 0 ≤ gs x := fun x ↦
    mul_nonneg (mul_nonneg (hm x).le (sq_nonneg _)) (Real.exp_nonneg _)
  have hant : ENNReal.ofReal (Real.exp (2 * Lam * t)) * (∑' x, ENNReal.ofReal (gt x)) ≤
      ENNReal.ofReal (Real.exp (2 * Lam * s)) * (∑' x, ENNReal.ofReal (gs x)) :=
    antitoneOn_ennreal_minimalHeatApply_weighted_norm_Icc hb hm hf_nonneg hf hω
      ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
  rw [← ENNReal.ofReal_tsum_of_nonneg hgs_nonneg hsum_s,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hant
  have hfin_bound : ∀ F : Finset X,
      ∑ x ∈ F, gt x ≤ Real.exp (2 * Lam * (s - t)) * ∑' x, gs x := fun F ↦ by
    have hF_enn : ENNReal.ofReal (Real.exp (2 * Lam * t) * ∑ x ∈ F, gt x) ≤
        ENNReal.ofReal (Real.exp (2 * Lam * s) * ∑' x, gs x) := by
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hgt_nonneg x]
      exact (mul_le_mul_right (CompleteLattice.summable.sum_le_tsum F fun _ _ ↦ bot_le) _).trans
        hant
    have hF_real := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.exp_nonneg _) (tsum_nonneg hgs_nonneg))).mp hF_enn
    have hm1 := mul_le_mul_of_nonneg_left hF_real (Real.exp_nonneg (-2 * Lam * t))
    have heqL : Real.exp (-2 * Lam * t) * (Real.exp (2 * Lam * t) * ∑ x ∈ F, gt x) =
        ∑ x ∈ F, gt x := by
      rw [← mul_assoc, ← Real.exp_add, show -2 * Lam * t + 2 * Lam * t = 0 by ring,
        Real.exp_zero, one_mul]
    have heqR : Real.exp (-2 * Lam * t) * (Real.exp (2 * Lam * s) * ∑' x, gs x) =
        Real.exp (2 * Lam * (s - t)) * ∑' x, gs x := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rwa [heqL, heqR] at hm1
  refine ⟨summable_of_sum_le hgt_nonneg hfin_bound, ?_⟩
  have hm2 := mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le hgt_nonneg hfin_bound)
    (Real.exp_nonneg (2 * Lam * t))
  have heqR2 : Real.exp (2 * Lam * t) * (Real.exp (2 * Lam * (s - t)) * ∑' x, gs x) =
      Real.exp (2 * Lam * s) * ∑' x, gs x := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rwa [heqR2] at hm2

/-- **Global integral maximum principle on $[0, \infty)$ (real-valued summability propagation and
monotonicity)**. -/
theorem summable_and_le_minimalHeatApply_weighted_norm_Ici {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : IsVertexMeasure m) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {f : X → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf : Summable (fun x ↦ m x * (f x) ^ 2)) {ω : ℝ → X → ℝ}
    (hω : ∀ T : ℝ, 0 < T → IsEikonalSubsolutionOn b m 0 T Set.univ ω)
    (hsum_s : Summable (fun x ↦ m x * (minimalHeatApply b m s f x) ^ 2 * Real.exp (ω s x))) :
    Summable (fun x ↦ m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x)) ∧
      Real.exp (2 * spectralBottom b m * t) *
          (∑' x, m x * (minimalHeatApply b m t f x) ^ 2 * Real.exp (ω t x)) ≤
        Real.exp (2 * spectralBottom b m * s) *
          (∑' x, m x * (minimalHeatApply b m s f x) ^ 2 * Real.exp (ω s x)) := by
  let T := max (t + 1) 1
  exact summable_and_le_minimalHeatApply_weighted_norm_Icc hb hm hs hst
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)) hf_nonneg hf
    (hω T (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) hsum_s

end GlobalMaxPrinciple

/-! ### Eikonal Rate, Weighted Heat-Kernel Norms, and Hamilton-Jacobi Profiles -/

section WeightedHeatKernelNorms

variable {X : Type*}

/-- Eikonal rate function $h(\eta) = S^{-2} (\cosh(\eta S) - 1)$ for $S \ne 0$, continuously
extended to $\eta^2 / 2$ at $S = 0$. -/
noncomputable def eikonalRate (S η : ℝ) : ℝ :=
  if S = 0 then η ^ 2 / 2 else (Real.cosh (η * S) - 1) / S ^ 2

lemma eikonalRate_def (S η : ℝ) :
    eikonalRate S η = if S = 0 then η ^ 2 / 2 else (Real.cosh (η * S) - 1) / S ^ 2 := rfl

@[simp, grind =] lemma eikonalRate_zero_left (η : ℝ) : eikonalRate 0 η = η ^ 2 / 2 := by
  simp [eikonalRate_def]

@[simp, grind =] lemma eikonalRate_zero_right (S : ℝ) : eikonalRate S 0 = 0 := by
  simp [eikonalRate_def]

lemma eikonalRate_of_ne_zero {S : ℝ} (hS : S ≠ 0) (η : ℝ) :
    eikonalRate S η = (Real.cosh (η * S) - 1) / S ^ 2 := by
  simp [eikonalRate_def, hS]

@[simp] lemma eikonalRate_neg_right (S η : ℝ) : eikonalRate S (-η) = eikonalRate S η := by
  by_cases hS : S = 0
  · simp [hS]
  · simp [eikonalRate_of_ne_zero hS, neg_mul, Real.cosh_neg]

/-- Nonnegativity of `eikonalRate S η` for all $S, \eta \in \mathbb{R}$. -/
theorem eikonalRate_nonneg (S η : ℝ) : 0 ≤ eikonalRate S η := by
  by_cases hS : S = 0
  · rw [hS, eikonalRate_zero_left]; positivity
  · rw [eikonalRate_of_ne_zero hS]
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) (sq_nonneg S)

private lemma nonneg_of_deriv_nonneg_Icc (f f' : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf0 : 0 ≤ f 0) (hd : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hpos : ∀ s : ℝ, 0 ≤ s → 0 ≤ f' s) : 0 ≤ f b := by
  rcases eq_or_lt_of_le hb with rfl | hlt
  · exact hf0
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
    have hdiv : 0 ≤ (f b - f 0) / (b - 0) := hslope ▸ hpos c hc.1.le
    have hsub : 0 ≤ f b - f 0 :=
      (div_nonneg_iff.mp hdiv).resolve_right (fun h ↦ by linarith [h.2]) |>.1
    linarith

private lemma two_mul_cosh_sub_one_le_mul_sinh {u : ℝ} (hu : 0 ≤ u) :
    2 * (Real.cosh u - 1) ≤ u * Real.sinh u := by
  have hdG : ∀ s : ℝ, HasDerivAt (fun x ↦ x * Real.cosh x - Real.sinh x)
      (s * Real.sinh s) s := fun s ↦ by
    have h := ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hG : ∀ v : ℝ, 0 ≤ v → 0 ≤ v * Real.cosh v - Real.sinh v := fun v hv ↦
    nonneg_of_deriv_nonneg_Icc (fun x ↦ x * Real.cosh x - Real.sinh x) (fun s ↦ s * Real.sinh s)
      hv (by simp) hdG (fun s hs ↦ mul_nonneg hs (Real.sinh_nonneg_iff.mpr hs))
  have hdF : ∀ s : ℝ, HasDerivAt (fun x ↦ x * Real.sinh x - 2 * (Real.cosh x - 1))
      (s * Real.cosh s - Real.sinh s) s := fun s ↦ by
    have h := ((hasDerivAt_id s).mul (Real.hasDerivAt_sinh s)).sub
      (((Real.hasDerivAt_cosh s).sub_const 1).const_mul 2)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hF : 0 ≤ u * Real.sinh u - 2 * (Real.cosh u - 1) :=
    nonneg_of_deriv_nonneg_Icc (fun x ↦ x * Real.sinh x - 2 * (Real.cosh x - 1))
      (fun s ↦ s * Real.cosh s - Real.sinh s) hu (by simp) hdF hG
  linarith

/-- Monotonicity of $s \mapsto (\cosh(\eta s) - 1) / s^2$ on $(0, \infty)$ for every
$\eta \in \mathbb{R}$. -/
theorem monotoneOn_cosh_sub_one_div_sq (η : ℝ) :
    MonotoneOn (fun s ↦ (Real.cosh (η * s) - 1) / s ^ 2) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  dsimp only
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · set c := |η|
    have hc : 0 ≤ c := abs_nonneg η
    have hrew : ∀ s : ℝ, 0 < s →
        (Real.cosh (η * s) - 1) / s ^ 2 = (Real.cosh (c * s) - 1) / s ^ 2 := fun s hs ↦ by
      rw [← Real.cosh_abs (η * s), abs_mul, abs_of_pos hs]
    rw [hrew s₁ hs₁, hrew s₂ hs₂]
    let g : ℝ → ℝ := fun s ↦ (Real.cosh (c * s) - 1) / s ^ 2
    let g' : ℝ → ℝ := fun s ↦
      ((c * s) * Real.sinh (c * s) - 2 * (Real.cosh (c * s) - 1)) / s ^ 3
    have hgd : ∀ s : ℝ, 0 < s → HasDerivAt g (g' s) s := fun s hs ↦ by
      have hnum : HasDerivAt (fun r ↦ Real.cosh (c * r) - 1) (Real.sinh (c * s) * c) s := by
        simpa using (((hasDerivAt_id s).const_mul c).cosh).sub_const 1
      have hden : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s :=
        (hasDerivAt_pow 2 s).congr_deriv (by ring)
      exact (hnum.div hden (sq_pos_of_pos hs).ne').congr_deriv
        (by dsimp only [g']; field_simp [hs.ne'])
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun r hr ↦ (hgd r (lt_of_lt_of_le hs₁ hr.1)).continuousAt.continuousWithinAt)
      (fun r hr ↦ hgd r (hs₁.trans hr.1))
    have hξ_pos : 0 < ξ := hs₁.trans hξ.1
    have hg'_nonneg : 0 ≤ g' ξ := div_nonneg
      (by linarith [two_mul_cosh_sub_one_le_mul_sinh (mul_nonneg hc hξ_pos.le)])
      (pow_nonneg hξ_pos.le 3)
    have hdiv : 0 ≤ (g s₂ - g s₁) / (s₂ - s₁) := hslope ▸ hg'_nonneg
    have hsub : 0 ≤ g s₂ - g s₁ :=
      (div_nonneg_iff.mp hdiv).resolve_right (fun h ↦ by linarith [h.2]) |>.1
    linarith

/-- Quadratic upper bound $\cosh(\eta r) - 1 \le r^2 h(S, \eta)$ for all $0 \le r \le S$ and
$\eta \in \mathbb{R}$. -/
theorem cosh_mul_sub_one_le_sq_mul_eikonalRate {S r : ℝ} (hr : 0 ≤ r) (hrS : r ≤ S) (η : ℝ) :
    Real.cosh (η * r) - 1 ≤ r ^ 2 * eikonalRate S η := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hS_pos : 0 < S := lt_of_lt_of_le hr_pos hrS
    rw [eikonalRate_of_ne_zero hS_pos.ne']
    have hmono : (Real.cosh (η * r) - 1) / r ^ 2 ≤ (Real.cosh (η * S) - 1) / S ^ 2 :=
      monotoneOn_cosh_sub_one_div_sq η hr_pos hS_pos hrS
    have hmul := (div_le_iff₀ (sq_pos_of_pos hr_pos)).mp hmono
    linarith

/-- Exponentially weighted $\ell^2$-norm squared of the minimal heat kernel:
$E_\eta(x, t) = \sum_{z \in X} m(z) p_t(x, z)^2 e^{2 \eta \rho(x, z) - 2 t h(S, \eta)}$, where
$S = \mathrm{jumpSize}(b, \rho)$. -/
noncomputable def heatKernelWeightedNormSq (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ)
    (η : ℝ) (x : X) (t : ℝ) : ℝ :=
  ∑' z, m z * (minimalHeatKernel b m t x z) ^ 2 *
    Real.exp (2 * η * ρ x z - 2 * t * eikonalRate (jumpSize b ρ) η)

lemma heatKernelWeightedNormSq_def (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ)
    (η : ℝ) (x : X) (t : ℝ) :
    heatKernelWeightedNormSq b m ρ η x t =
      ∑' z, m z * (minimalHeatKernel b m t x z) ^ 2 *
        Real.exp (2 * η * ρ x z - 2 * t * eikonalRate (jumpSize b ρ) η) := rfl

/-- Duality estimate bounding $\sum_{x \in X} m(x) p_T(o, x)^2 f(x)^{-1} \le \nu$ from the
initial-to-pointwise heat semigroup estimate $(P_T u_0)(o)^2 \le \nu \sum_x m(x) u_0(x)^2 f(x)$
tested on non-negative finitely supported initial profiles $u_0$. -/
theorem tsum_heatKernel_sq_inv_le_of_minimalHeatApply {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) {T ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (o : X)
    {f : X → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hu : ∀ u₀ : X → ℝ, (∀ x, 0 ≤ u₀ x) → {x | u₀ x ≠ 0}.Finite →
      (minimalHeatApply b m T u₀ o) ^ 2 ≤ ν * ∑' x, m x * (u₀ x) ^ 2 * f x) :
    Summable (fun x ↦ m x * (minimalHeatKernel b m T o x) ^ 2 * (f x)⁻¹) ∧
      ∑' x, m x * (minimalHeatKernel b m T o x) ^ 2 * (f x)⁻¹ ≤ ν := by
  classical
  let g : X → ℝ := fun x ↦ m x * (minimalHeatKernel b m T o x) ^ 2 * (f x)⁻¹
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (mul_nonneg (hm x).le (sq_nonneg _)) (inv_nonneg.mpr (hf_pos x).le)
  have hfin : ∀ F : Finset X, ∑ x ∈ F, g x ≤ ν := by
    intro F
    let u₀ : X → ℝ := fun x ↦ if x ∈ F then minimalHeatKernel b m T o x * (f x)⁻¹ else 0
    have hu₀_nonneg : ∀ x, 0 ≤ u₀ x := fun x ↦ by
      dsimp only [u₀]
      split_ifs
      · exact mul_nonneg (minimalHeatKernel_nonneg hb hm hT o x) (inv_nonneg.mpr (hf_pos x).le)
      · exact le_rfl
    have hu₀_fin : {x | u₀ x ≠ 0}.Finite :=
      F.finite_toSet.subset fun x hx ↦ by
        by_contra hxF
        have hxF' : x ∉ F := hxF
        have hu0 : u₀ x = 0 := ite_eq_right_iff.mpr fun h ↦ (hxF' h).elim
        exact hx hu0
    have happly : minimalHeatApply b m T u₀ o = ∑ x ∈ F, g x := by
      rw [minimalHeatApply_def, tsum_eq_sum (s := F) fun x hx ↦ by simp [u₀, hx]]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hu_eq : u₀ x = minimalHeatKernel b m T o x * (f x)⁻¹ :=
        ite_eq_left_iff.mpr fun h ↦ (h hx).elim
      rw [hu_eq]
      dsimp only [g]
      ring
    have hrhs : (∑' x, m x * (u₀ x) ^ 2 * f x) = ∑ x ∈ F, g x := by
      rw [tsum_eq_sum (s := F) fun x hx ↦ by simp [u₀, hx]]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hu_eq : u₀ x = minimalHeatKernel b m T o x * (f x)⁻¹ :=
        ite_eq_left_iff.mpr fun h ↦ (h hx).elim
      rw [hu_eq]
      dsimp only [g]
      have hfx : f x ≠ 0 := (hf_pos x).ne'
      field_simp [hfx]
    have hsq := hu u₀ hu₀_nonneg hu₀_fin
    rw [happly, hrhs] at hsq
    have hSF : 0 ≤ ∑ x ∈ F, g x := Finset.sum_nonneg fun x _ ↦ hg_nonneg x
    rcases eq_or_lt_of_le hSF with h0 | hpos
    · linarith
    · nlinarith
  exact ⟨summable_of_sum_le hg_nonneg hfin, Real.tsum_le_of_sum_le hg_nonneg hfin⟩

/-- Subsolution duality estimate bounding $\sum_{x \in X} m(x) p_T(o, x)^2 f(x)^{-1} \le \nu$ when
$u_T(o)^2 \le \nu \sum_x m(x) u_0(x)^2 f(x)$ holds for all non-negative heat subsolutions $u$ on
$[0, T] \times B_o(R)$ with summable initial weighted norm. -/
theorem tsum_heatKernel_sq_inv_le_of_subsolution {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (R : ℝ) {T ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (o : X)
    {f : X → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hu : ∀ u : ℝ → X → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x) →
      IsHeatSubsolutionOn b m 0 T (intrinsicBall ρ o R) u →
      Summable (fun x ↦ m x * (u 0 x) ^ 2 * f x) →
      (u T o) ^ 2 ≤ ν * ∑' x, m x * (u 0 x) ^ 2 * f x) :
    Summable (fun x ↦ m x * (minimalHeatKernel b m T o x) ^ 2 * (f x)⁻¹) ∧
      ∑' x, m x * (minimalHeatKernel b m T o x) ^ 2 * (f x)⁻¹ ≤ ν := by
  refine tsum_heatKernel_sq_inv_le_of_minimalHeatApply hG.hb hG.hm hT hν o hf_pos
    fun u₀ hu₀_nonneg hu₀_fin ↦ ?_
  have hu₀_l2 : Summable (fun x ↦ m x * (u₀ x) ^ 2) :=
    summable_of_ne_finset_zero (s := hu₀_fin.toFinset) fun x hx ↦ by
      have h0 : u₀ x = 0 := by by_contra hne; exact hx (hu₀_fin.mem_toFinset.mpr hne)
      simp [h0]
  have hu₀_f : Summable (fun x ↦ m x * (u₀ x) ^ 2 * f x) :=
    summable_of_ne_finset_zero (s := hu₀_fin.toFinset) fun x hx ↦ by
      have h0 : u₀ x = 0 := by by_contra hne; exact hx (hu₀_fin.mem_toFinset.mpr hne)
      simp [h0]
  let u : ℝ → X → ℝ := fun t x ↦ minimalHeatApply b m t u₀ x
  have hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x :=
    fun t ht x ↦ minimalHeatApply_nonneg hG.hb hG.hm ht.1 hu₀_nonneg x
  have hu_sub : IsHeatSubsolutionOn b m 0 T (intrinsicBall ρ o R) u :=
    isHeatSubsolutionOn_minimalHeatApply hG le_rfl T (intrinsicBall ρ o R) hu₀_l2
  have hu0_eq : u 0 = u₀ := funext fun x ↦ minimalHeatApply_zero b hG.hm u₀ x
  have hsum_u0 : Summable (fun x ↦ m x * (u 0 x) ^ 2 * f x) := by rwa [hu0_eq]
  have hbd := hu u hu_nonneg hu_sub hsum_u0
  rwa [hu0_eq] at hbd

/-- **All-time eikonal weighted $\ell^2$-bound for the heat kernel**: if $\omega$ is an eikonal
subsolution on $[0, T] \times X$ that is non-negative on $[0, T] \times B_o(R)$, then
$\sum_{z \in X} m(z) p_T(o, z)^2 e^{-\omega_0(z)} \le 1 / m(o)$. -/
theorem eikonal_heatKernel_weighted_norm_le_inv_measure {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (o : X) {ω : ℝ → X → ℝ} (hω : IsEikonalSubsolutionOn b m 0 T Set.univ ω)
    (hω_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ z ∈ intrinsicBall ρ o R, 0 ≤ ω t z) :
    Summable (fun z ↦ m z * (minimalHeatKernel b m T o z) ^ 2 * Real.exp (-ω 0 z)) ∧
      ∑' z, m z * (minimalHeatKernel b m T o z) ^ 2 * Real.exp (-ω 0 z) ≤ 1 / m o := by
  have hinv : ∀ z : X, (Real.exp (ω 0 z))⁻¹ = Real.exp (-ω 0 z) :=
    fun z ↦ (Real.exp_neg (ω 0 z)).symm
  suffices h :
      Summable (fun z ↦ m z * (minimalHeatKernel b m T o z) ^ 2 * (Real.exp (ω 0 z))⁻¹) ∧
        ∑' z, m z * (minimalHeatKernel b m T o z) ^ 2 * (Real.exp (ω 0 z))⁻¹ ≤ 1 / m o by
    simpa only [hinv] using h
  refine tsum_heatKernel_sq_inv_le_of_minimalHeatApply hG.hb hG.hm hT
    (div_nonneg zero_le_one (hG.hm o).le) o (fun z ↦ Real.exp_pos (ω 0 z))
    fun u₀ hu₀_nonneg hu₀_fin ↦ ?_
  have hu₀_l2 : Summable (fun z ↦ m z * (u₀ z) ^ 2) :=
    summable_of_ne_finset_zero (s := hu₀_fin.toFinset) fun z hz ↦ by
      have h0 : u₀ z = 0 := by by_contra hne; exact hz (hu₀_fin.mem_toFinset.mpr hne)
      simp [h0]
  have hu₀_exp : Summable (fun z ↦ m z * (u₀ z) ^ 2 * Real.exp (ω 0 z)) :=
    summable_of_ne_finset_zero (s := hu₀_fin.toFinset) fun z hz ↦ by
      have h0 : u₀ z = 0 := by by_contra hne; exact hz (hu₀_fin.mem_toFinset.mpr hne)
      simp [h0]
  have hsum0 : Summable (fun z ↦
      m z * (minimalHeatApply b m 0 u₀ z) ^ 2 * Real.exp (ω 0 z)) := by
    simpa only [minimalHeatApply_zero b hG.hm u₀] using hu₀_exp
  obtain ⟨hsumT, hmono⟩ := summable_and_le_minimalHeatApply_weighted_norm_Icc hG.hb hG.hm
    le_rfl hT le_rfl hu₀_nonneg hu₀_l2 hω hsum0
  simp only [mul_zero, Real.exp_zero, one_mul, minimalHeatApply_zero b hG.hm u₀] at hmono
  have ho_mem : o ∈ intrinsicBall ρ o R := self_mem_intrinsicBall hG.isPseudometric o hR
  have hωTo : 0 ≤ ω T o := hω_nonneg T ⟨hT, le_rfl⟩ o ho_mem
  have hexp_ge : 1 ≤ Real.exp (ω T o) := Real.one_le_exp hωTo
  have hLam_ge : 1 ≤ Real.exp (2 * spectralBottom b m * T) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two (spectralBottom_nonneg hG.hb hG.hm)) hT)
  have hterm_le : m o * (minimalHeatApply b m T u₀ o) ^ 2 ≤
      ∑' z, m z * (minimalHeatApply b m T u₀ z) ^ 2 * Real.exp (ω T z) := by
    have h1 : m o * (minimalHeatApply b m T u₀ o) ^ 2 ≤
        m o * (minimalHeatApply b m T u₀ o) ^ 2 * Real.exp (ω T o) :=
      le_mul_of_one_le_right (mul_nonneg (hG.hm o).le (sq_nonneg _)) hexp_ge
    exact h1.trans (hsumT.le_tsum o fun z _ ↦
      mul_nonneg (mul_nonneg (hG.hm z).le (sq_nonneg _)) (Real.exp_nonneg _))
  have htsum_nonneg :
      0 ≤ ∑' z, m z * (minimalHeatApply b m T u₀ z) ^ 2 * Real.exp (ω T z) :=
    tsum_nonneg fun z ↦ mul_nonneg (mul_nonneg (hG.hm z).le (sq_nonneg _)) (Real.exp_nonneg _)
  have htot : m o * (minimalHeatApply b m T u₀ o) ^ 2 ≤
      ∑' z, m z * (u₀ z) ^ 2 * Real.exp (ω 0 z) :=
    hterm_le.trans ((le_mul_of_one_le_left htsum_nonneg hLam_ge).trans hmono)
  have hmo : 0 < m o := hG.hm o
  exact (le_div_iff₀' hmo).mpr htot |>.trans_eq (by ring)

/-- **Mean-value eikonal weighted $\ell^2$-bound for the heat kernel**: if $\omega$ is an eikonal
subsolution on $[0, T] \times X$ that is non-negative on $[0, T] \times B_o(R)$ and every
non-negative heat subsolution $u$ on $[0, T] \times B_o(R)$ satisfies
$u_T(o)^2 \le \sigma \int_0^T \sum_{z \in B_o(R)} m(z) u_t(z)^2 \, dt$, then
$\sum_{z \in X} m(z) p_T(o, z)^2 e^{-\omega_0(z)} \le \sigma T$. -/
theorem eikonal_heatKernel_weighted_norm_le_mul_time {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (o : X) {ω : ℝ → X → ℝ} (hω : IsEikonalSubsolutionOn b m 0 T Set.univ ω)
    (hω_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ z ∈ intrinsicBall ρ o R, 0 ≤ ω t z) {σ : ℝ}
    (hmv : ∀ u : ℝ → X → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x) →
      IsHeatSubsolutionOn b m 0 T (intrinsicBall ρ o R) u →
      (u T o) ^ 2 ≤ σ * ∫ t in (0 : ℝ)..T, ∑ z ∈ ballFinset hG o R, m z * (u t z) ^ 2) :
    ∑' z, m z * (minimalHeatKernel b m T o z) ^ 2 * Real.exp (-ω 0 z) ≤ σ * T := by
  have hconst_sub : IsHeatSubsolutionOn b m 0 T (intrinsicBall ρ o R) (fun _ _ ↦ 1) :=
    ⟨fun _ ↦ continuousOn_const, fun _ _ ↦
      ⟨fun _ ↦ 0, continuousOn_const, fun t _ ↦ hasDerivAt_const t 1,
        fun _ _ ↦ by simp⟩⟩
  have h1_le := hmv (fun _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one) hconst_sub
  simp only [one_pow, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1_le
  have hvol_pos : 0 < ∑ z ∈ ballFinset hG o R, m z :=
    Finset.sum_pos (fun z _ ↦ hG.hm z) ⟨o, self_mem_ballFinset hG o hR⟩
  have hσT_pos : 0 < σ * T := by
    by_contra hle
    push Not at hle
    have hnonpos : σ * (T * ∑ z ∈ ballFinset hG o R, m z) ≤ 0 := by
      have heq : σ * (T * ∑ z ∈ ballFinset hG o R, m z) =
          (σ * T) * ∑ z ∈ ballFinset hG o R, m z := by ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg hle hvol_pos.le
    linarith
  have hσ_pos : 0 < σ := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · simp at hσT_pos
    · exact pos_of_mul_pos_left hσT_pos hT_pos.le
  have hinv : ∀ z : X, (Real.exp (ω 0 z))⁻¹ = Real.exp (-ω 0 z) :=
    fun z ↦ (Real.exp_neg (ω 0 z)).symm
  suffices h :
      ∑' z, m z * (minimalHeatKernel b m T o z) ^ 2 * (Real.exp (ω 0 z))⁻¹ ≤ σ * T by
    simpa only [hinv] using h
  refine (tsum_heatKernel_sq_inv_le_of_minimalHeatApply hG.hb hG.hm hT hσT_pos.le o
    (fun z ↦ Real.exp_pos (ω 0 z)) fun u₀ hu₀_nonneg hu₀_fin ↦ ?_).2
  have hu₀_l2 : Summable (fun z ↦ m z * (u₀ z) ^ 2) :=
    summable_of_ne_finset_zero (s := hu₀_fin.toFinset) fun z hz ↦ by
      have h0 : u₀ z = 0 := by by_contra hne; exact hz (hu₀_fin.mem_toFinset.mpr hne)
      simp [h0]
  have hu₀_exp : Summable (fun z ↦ m z * (u₀ z) ^ 2 * Real.exp (ω 0 z)) :=
    summable_of_ne_finset_zero (s := hu₀_fin.toFinset) fun z hz ↦ by
      have h0 : u₀ z = 0 := by by_contra hne; exact hz (hu₀_fin.mem_toFinset.mpr hne)
      simp [h0]
  let u : ℝ → X → ℝ := fun t z ↦ minimalHeatApply b m t u₀ z
  have hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ z, 0 ≤ u t z :=
    fun t ht z ↦ minimalHeatApply_nonneg hG.hb hG.hm ht.1 hu₀_nonneg z
  have hu_sub : IsHeatSubsolutionOn b m 0 T (intrinsicBall ρ o R) u :=
    isHeatSubsolutionOn_minimalHeatApply hG le_rfl T (intrinsicBall ρ o R) hu₀_l2
  have hmv_u := hmv u hu_nonneg hu_sub
  let C0 : ℝ := ∑' z, m z * (u₀ z) ^ 2 * Real.exp (ω 0 z)
  have hsum0 : Summable (fun z ↦ m z * (u 0 z) ^ 2 * Real.exp (ω 0 z)) := by
    simpa only [u, minimalHeatApply_zero b hG.hm u₀] using hu₀_exp
  have hptw : ∀ t ∈ Set.Icc 0 T,
      (∑ z ∈ ballFinset hG o R, m z * (u t z) ^ 2) ≤ C0 := by
    intro t ht
    obtain ⟨hsum_t, hmono⟩ := summable_and_le_minimalHeatApply_weighted_norm_Icc hG.hb hG.hm
      le_rfl ht.1 ht.2 hu₀_nonneg hu₀_l2 hω hsum0
    simp only [mul_zero, Real.exp_zero, one_mul, minimalHeatApply_zero b hG.hm u₀] at hmono
    have h1 : ∑ z ∈ ballFinset hG o R, m z * (u t z) ^ 2 ≤
        ∑ z ∈ ballFinset hG o R, m z * (u t z) ^ 2 * Real.exp (ω t z) := by
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have hz_ball : z ∈ intrinsicBall ρ o R := by
        rw [← coe_ballFinset hG o R]; exact hz
      exact le_mul_of_one_le_right (mul_nonneg (hG.hm z).le (sq_nonneg _))
        (Real.one_le_exp (hω_nonneg t ht z hz_ball))
    have h2 : ∑ z ∈ ballFinset hG o R, m z * (u t z) ^ 2 * Real.exp (ω t z) ≤
        ∑' z, m z * (u t z) ^ 2 * Real.exp (ω t z) :=
      hsum_t.sum_le_tsum (ballFinset hG o R) fun z _ ↦
        mul_nonneg (mul_nonneg (hG.hm z).le (sq_nonneg _)) (Real.exp_nonneg _)
    have hLam_ge : 1 ≤ Real.exp (2 * spectralBottom b m * t) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two (spectralBottom_nonneg hG.hb hG.hm))
        ht.1)
    have htsum_nonneg : 0 ≤ ∑' z, m z * (u t z) ^ 2 * Real.exp (ω t z) :=
      tsum_nonneg fun z ↦ mul_nonneg (mul_nonneg (hG.hm z).le (sq_nonneg _)) (Real.exp_nonneg _)
    exact h1.trans (h2.trans ((le_mul_of_one_le_left htsum_nonneg hLam_ge).trans hmono))
  have hint_lhs : IntervalIntegrable
      (fun t ↦ ∑ z ∈ ballFinset hG o R, m z * (u t z) ^ 2) MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT ?_
    exact continuousOn_finset_sum_real (ballFinset hG o R) fun z _ ↦
      continuousOn_const.mul ((hu_sub.1 z).pow 2)
  have hint_le : (∫ t in (0 : ℝ)..T, ∑ z ∈ ballFinset hG o R, m z * (u t z) ^ 2) ≤
      T * C0 := by
    calc (∫ t in (0 : ℝ)..T, ∑ z ∈ ballFinset hG o R, m z * (u t z) ^ 2)
        ≤ ∫ _ in (0 : ℝ)..T, C0 :=
          intervalIntegral.integral_mono_on hT hint_lhs intervalIntegrable_const hptw
      _ = T * C0 := by simp [smul_eq_mul]
  exact hmv_u.trans ((mul_le_mul_of_nonneg_left hint_le hσ_pos.le).trans_eq (by ring))

/-- Truncated intrinsic distance $\rho_0(x) = (\rho(o, x) - R)_+ = \max(\rho(o, x) - R, 0)$. -/
def truncDist (ρ : X → X → ℝ) (o : X) (R : ℝ) (x : X) : ℝ := max (ρ o x - R) 0

lemma truncDist_def (ρ : X → X → ℝ) (o : X) (R : ℝ) (x : X) :
    truncDist ρ o R x = max (ρ o x - R) 0 := rfl

/-- Nonnegativity of `truncDist ρ o R x`. -/
theorem truncDist_nonneg (ρ : X → X → ℝ) (o : X) (R : ℝ) (x : X) : 0 ≤ truncDist ρ o R x :=
  le_max_right _ _

/-- Vanishing of `truncDist ρ o R x` inside the closed ball $B_o(R)$. -/
theorem truncDist_eq_zero_of_mem_ball {ρ : X → X → ℝ} {o : X} {R : ℝ} {x : X}
    (hx : x ∈ intrinsicBall ρ o R) : truncDist ρ o R x = 0 :=
  max_eq_right (sub_nonpos.mpr hx)

/-- At radius $R = 0$, `truncDist ρ o 0 x` coincides with $\rho(o, x)$ for any pseudometric
$\rho$. -/
theorem truncDist_zero_radius {ρ : X → X → ℝ} (hρ : IsPseudometric ρ)
    (o x : X) : truncDist ρ o 0 x = ρ o x := by
  simp [truncDist_def, hρ.nonneg o x]

/-- Pointwise lower bound $\rho(o, x) - R \le \mathrm{truncDist}(\rho, o, R, x)$. -/
theorem sub_le_truncDist (ρ : X → X → ℝ) (o : X) (R : ℝ) (x : X) :
    ρ o x - R ≤ truncDist ρ o R x := le_max_left _ _

/-- $1$-Lipschitz continuity of `truncDist ρ o R` with respect to any pseudometric $\rho$. -/
theorem abs_truncDist_sub_le {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (o : X) (R : ℝ)
    (x y : X) : |truncDist ρ o R x - truncDist ρ o R y| ≤ ρ x y := by
  have hmax := abs_max_sub_max_le_abs (ρ o x - R) (ρ o y - R) 0
  have hsub : |(ρ o x - R) - (ρ o y - R)| = |ρ o x - ρ o y| := by ring_nf
  have htri : |ρ o x - ρ o y| ≤ ρ x y := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [hρ.triangle o x y]
    · linarith [hρ.triangle o y x, hρ.symm y x]
  exact (hmax.trans_eq hsub).trans htri

/-- Backward truncated Hamilton-Jacobi profile
$\omega_t(x) = -2 \eta \rho_0(x) - 2 (t - T) h(S, \eta)$. -/
noncomputable def omegaBack (S : ℝ) (ρ : X → X → ℝ) (o : X) (R T η t : ℝ) (x : X) : ℝ :=
  -2 * η * truncDist ρ o R x - 2 * (t - T) * eikonalRate S η

lemma omegaBack_def (S : ℝ) (ρ : X → X → ℝ) (o : X) (R T η t : ℝ) (x : X) :
    omegaBack S ρ o R T η t x =
      -2 * η * truncDist ρ o R x - 2 * (t - T) * eikonalRate S η := rfl

@[simp, grind =] lemma neg_omegaBack_zero (S : ℝ) (ρ : X → X → ℝ) (o : X) (R T η : ℝ) (x : X) :
    -omegaBack S ρ o R T η 0 x = 2 * η * truncDist ρ o R x - 2 * T * eikonalRate S η := by
  rw [omegaBack_def]; ring

/-- Nonnegativity of `omegaBack` on $[0, T] \times B_o(R)$. -/
theorem omegaBack_nonneg_on_ball (S : ℝ) {ρ : X → X → ℝ} {o : X} {R T : ℝ} (η : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {z : X} (hz : z ∈ intrinsicBall ρ o R) :
    0 ≤ omegaBack S ρ o R T η t z := by
  rw [omegaBack_def, truncDist_eq_zero_of_mem_ball hz]
  have hrate : 0 ≤ eikonalRate S η := eikonalRate_nonneg S η
  nlinarith [ht.2]

/-- Forward truncated Hamilton-Jacobi profile
$\tilde{\omega}_t(x) = 2 \eta \rho_0(x) - 2 t h(S, \eta)$. -/
noncomputable def omegaFwd (S : ℝ) (ρ : X → X → ℝ) (o : X) (R η t : ℝ) (x : X) : ℝ :=
  2 * η * truncDist ρ o R x - 2 * t * eikonalRate S η

lemma omegaFwd_def (S : ℝ) (ρ : X → X → ℝ) (o : X) (R η t : ℝ) (x : X) :
    omegaFwd S ρ o R η t x = 2 * η * truncDist ρ o R x - 2 * t * eikonalRate S η := rfl

/-- Full-distance forward Hamilton-Jacobi profile
$\bar{\omega}_t(x) = 2 \eta \rho(o, x) - 2 t h(S, \eta)$. -/
noncomputable def omegaFull (S : ℝ) (ρ : X → X → ℝ) (o : X) (η t : ℝ) (x : X) : ℝ :=
  2 * η * ρ o x - 2 * t * eikonalRate S η

lemma omegaFull_def (S : ℝ) (ρ : X → X → ℝ) (o : X) (η t : ℝ) (x : X) :
    omegaFull S ρ o η t x = 2 * η * ρ o x - 2 * t * eikonalRate S η := rfl

private lemma isEikonalSubsolutionOn_lipschitz_linear {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (T₁ T₂ : ℝ) {d : X → ℝ}
    (hd : ∀ x y, |d x - d y| ≤ ρ x y) {α η : ℝ} (hα : |α| ≤ |η|) (t₀ : ℝ) :
    IsEikonalSubsolutionOn b m T₁ T₂ Set.univ
      (fun t x ↦ 2 * α * d x - 2 * (t - t₀) * eikonalRate (jumpSize b ρ) η) := by
  set S := jumpSize b ρ
  let ω : ℝ → X → ℝ := fun t x ↦ 2 * α * d x - 2 * (t - t₀) * eikonalRate S η
  refine isEikonalSubsolutionOn_of_locallyFinite hG.hfin
    (fun x _ ↦ (continuous_const.sub
      ((continuous_id.sub continuous_const).const_mul 2 |>.mul continuous_const)).continuousOn)
    fun x _ ↦ ⟨fun _ ↦ -2 * eikonalRate S η, continuousOn_const, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * (s - t₀) * eikonalRate S η)
        (2 * eikonalRate S η) t := by
      have h := (((hasDerivAt_id t).sub_const t₀).const_mul 2).mul_const (eikonalRate S η)
      exact h.congr_deriv (by ring)
    exact ((hasDerivAt_const t (2 * α * d x)).sub hd1).congr_deriv (by ring)
  · dsimp only
    rw [show -(-2 * eikonalRate S η) = 2 * eikonalRate S η by ring,
      dGamma_eq_sum_toFinset hG.hfin]
    have hterm : ∀ y ∈ (hG.hfin x).toFinset,
        (b x y / m x) *
            |(Real.exp (ω t x / 2) - Real.exp (ω t y / 2)) *
              (Real.exp (-ω t x / 2) - Real.exp (-ω t y / 2))| ≤
          2 * eikonalRate S η * ((b x y / m x) * (ρ x y) ^ 2) := by
      intro y _
      rw [elementary_abs_grad_exp_half_eq_cosh (ω t) x y]
      have hdiff : (ω t x - ω t y) / 2 = α * (d x - d y) := by dsimp only [ω]; ring
      rw [hdiff]
      rcases eq_or_lt_of_le (hG.hb.nonneg x y) with hb0 | hbpos
      · rw [← hb0]; simp
      · have hxy_nonneg : 0 ≤ ρ x y := hG.isPseudometric.nonneg x y
        have hxy_le : ρ x y ≤ S := le_jumpSize_of_pos_weight hG.hjump hbpos
        have hcosh_le : Real.cosh (α * (d x - d y)) ≤ Real.cosh (η * ρ x y) := by
          rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg hxy_nonneg]
          exact mul_le_mul hα (hd x y) (abs_nonneg _) (abs_nonneg η)
        have hquad := cosh_mul_sub_one_le_sq_mul_eikonalRate hxy_nonneg hxy_le η
        have hcoeff : 0 ≤ b x y / m x := div_nonneg hbpos.le (hG.hm x).le
        have h1 : Real.cosh (α * (d x - d y)) - 1 ≤ (ρ x y) ^ 2 * eikonalRate S η :=
          by linarith
        nlinarith
    have hsum_le : ∑ y ∈ (hG.hfin x).toFinset,
          (b x y / m x) *
            |(Real.exp (ω t x / 2) - Real.exp (ω t y / 2)) *
              (Real.exp (-ω t x / 2) - Real.exp (-ω t y / 2))| ≤
        2 * eikonalRate S η * ∑ y ∈ (hG.hfin x).toFinset, (b x y / m x) * (ρ x y) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hintr_sum : ∑ y ∈ (hG.hfin x).toFinset, (b x y / m x) * (ρ x y) ^ 2 ≤ 1 := by
      have heq : (∑ y ∈ (hG.hfin x).toFinset, (b x y / m x) * (ρ x y) ^ 2) =
          (m x)⁻¹ * ∑' y, b x y * (ρ x y) ^ 2 := by
        rw [tsum_eq_sum (s := (hG.hfin x).toFinset), Finset.mul_sum]
        · refine Finset.sum_congr rfl fun y _ ↦ by ring
        · intro y hy
          have hb0 : b x y = 0 := by by_contra hne; exact hy ((hG.hfin x).mem_toFinset.mpr hne)
          simp [hb0]
      rw [heq]
      have hmx : 0 < m x := hG.hm x
      calc (m x)⁻¹ * ∑' y, b x y * (ρ x y) ^ 2
          ≤ (m x)⁻¹ * m x := mul_le_mul_of_nonneg_left (hG.hintr.sum_le x) (inv_nonneg.mpr hmx.le)
        _ = 1 := inv_mul_cancel₀ hmx.ne'
    exact hsum_le.trans (mul_le_of_le_one_right
      (mul_nonneg zero_le_two (eikonalRate_nonneg S η)) hintr_sum)

/-- The backward truncated profile `omegaBack` satisfies the eikonal inequality on
$[T_1, T_2] \times X$. -/
theorem isEikonalSubsolutionOn_omegaBack {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (T₁ T₂ : ℝ) (o : X) (R T η : ℝ) :
    IsEikonalSubsolutionOn b m T₁ T₂ Set.univ (omegaBack (jumpSize b ρ) ρ o R T η) := by
  have heq : omegaBack (jumpSize b ρ) ρ o R T η =
      fun t x ↦ 2 * (-η) * truncDist ρ o R x -
        2 * (t - T) * eikonalRate (jumpSize b ρ) η :=
    funext fun t ↦ funext fun x ↦ by rw [omegaBack_def]; ring
  rw [heq]
  exact isEikonalSubsolutionOn_lipschitz_linear hG T₁ T₂
    (abs_truncDist_sub_le hG.isPseudometric o R) (by simp) T

/-- The forward truncated profile `omegaFwd` satisfies the eikonal inequality on
$[T_1, T_2] \times X$. -/
theorem isEikonalSubsolutionOn_omegaFwd {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (T₁ T₂ : ℝ) (o : X) (R η : ℝ) :
    IsEikonalSubsolutionOn b m T₁ T₂ Set.univ (omegaFwd (jumpSize b ρ) ρ o R η) := by
  have heq : omegaFwd (jumpSize b ρ) ρ o R η =
      fun t x ↦ 2 * η * truncDist ρ o R x -
        2 * (t - 0) * eikonalRate (jumpSize b ρ) η :=
    funext fun t ↦ funext fun x ↦ by rw [omegaFwd_def, sub_zero]
  rw [heq]
  exact isEikonalSubsolutionOn_lipschitz_linear hG T₁ T₂
    (abs_truncDist_sub_le hG.isPseudometric o R) le_rfl 0

/-- The full-distance forward profile `omegaFull` satisfies the eikonal inequality on
$[T_1, T_2] \times X$. -/
theorem isEikonalSubsolutionOn_omegaFull {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (T₁ T₂ : ℝ) (o : X) (η : ℝ) :
    IsEikonalSubsolutionOn b m T₁ T₂ Set.univ (omegaFull (jumpSize b ρ) ρ o η) := by
  have hlip : ∀ x y : X, |ρ o x - ρ o y| ≤ ρ x y := fun x y ↦ by
    simpa [truncDist_zero_radius hG.isPseudometric] using
      abs_truncDist_sub_le hG.isPseudometric o 0 x y
  have heq : omegaFull (jumpSize b ρ) ρ o η =
      fun t x ↦ 2 * η * ρ o x - 2 * (t - 0) * eikonalRate (jumpSize b ρ) η :=
    funext fun t ↦ funext fun x ↦ by rw [omegaFull_def, sub_zero]
  rw [heq]
  exact isEikonalSubsolutionOn_lipschitz_linear hG T₁ T₂ hlip le_rfl 0

/-- **All-time truncated weighted $\ell^2$-bound for the heat kernel**: for all $R, T \ge 0$,
$o \in X$, and $\eta \in \mathbb{R}$, the series
$\sum_{z \in X} m(z) p_T(o, z)^2 e^{2 \eta \rho_0(z) - 2 T h(S, \eta)}$ is summable and bounded
above by $1 / m(o)$. -/
theorem tsum_heatKernel_sq_exp_truncDist_le_inv_measure {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (o : X) (η : ℝ) :
    Summable (fun z ↦ m z * (minimalHeatKernel b m T o z) ^ 2 *
      Real.exp (2 * η * truncDist ρ o R z - 2 * T * eikonalRate (jumpSize b ρ) η)) ∧
      (∑' z, m z * (minimalHeatKernel b m T o z) ^ 2 *
        Real.exp (2 * η * truncDist ρ o R z - 2 * T * eikonalRate (jumpSize b ρ) η)) ≤
        1 / m o := by
  have h := eikonal_heatKernel_weighted_norm_le_inv_measure hG hR hT o
    (isEikonalSubsolutionOn_omegaBack hG 0 T o R T η)
    (fun t ht z hz ↦ omegaBack_nonneg_on_ball (jumpSize b ρ) η ht hz)
  simpa only [neg_omegaBack_zero] using h

/-- **Mean-value truncated weighted $\ell^2$-bound for the heat kernel**: if every non-negative
heat subsolution $u$ on $[0, T] \times B_o(R)$ satisfies
$u_T(o)^2 \le \sigma \int_0^T \sum_{z \in B_o(R)} m(z) u_t(z)^2 \, dt$, then
$\sum_{z \in X} m(z) p_T(o, z)^2 e^{2 \eta \rho_0(z) - 2 T h(S, \eta)} \le \sigma T$. -/
theorem tsum_heatKernel_sq_exp_truncDist_le_mul_time {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (o : X) (η : ℝ) {σ : ℝ}
    (hmv : ∀ u : ℝ → X → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x) →
      IsHeatSubsolutionOn b m 0 T (intrinsicBall ρ o R) u →
      (u T o) ^ 2 ≤ σ * ∫ t in (0 : ℝ)..T, ∑ z ∈ ballFinset hG o R, m z * (u t z) ^ 2) :
    (∑' z, m z * (minimalHeatKernel b m T o z) ^ 2 *
      Real.exp (2 * η * truncDist ρ o R z - 2 * T * eikonalRate (jumpSize b ρ) η)) ≤ σ * T := by
  have h := eikonal_heatKernel_weighted_norm_le_mul_time hG hR hT o
    (isEikonalSubsolutionOn_omegaBack hG 0 T o R T η)
    (fun t ht z hz ↦ omegaBack_nonneg_on_ball (jumpSize b ρ) η ht hz) hmv
  simpa only [neg_omegaBack_zero] using h

/-- Summability of the defining series of `heatKernelWeightedNormSq` for all $t \ge 0$ and
$\eta \in \mathbb{R}$. -/
theorem summable_heatKernelWeightedNormSq {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (η : ℝ) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun z ↦ m z * (minimalHeatKernel b m t x z) ^ 2 *
      Real.exp (2 * η * ρ x z - 2 * t * eikonalRate (jumpSize b ρ) η)) := by
  have h := (tsum_heatKernel_sq_exp_truncDist_le_inv_measure hG le_rfl ht x η).1
  simpa only [truncDist_zero_radius hG.isPseudometric] using h

/-- Nonnegativity of `heatKernelWeightedNormSq` for all $m \ge 0$. -/
theorem heatKernelWeightedNormSq_nonneg (b : X → X → ℝ) {m : X → ℝ} (hm : ∀ x, 0 ≤ m x)
    (ρ : X → X → ℝ) (η : ℝ) (x : X) (t : ℝ) :
    0 ≤ heatKernelWeightedNormSq b m ρ η x t :=
  tsum_nonneg fun z ↦ mul_nonneg (mul_nonneg (hm z) (sq_nonneg _)) (Real.exp_nonneg _)

/-- Universal upper bound $E_\eta(x, t) \le 1 / m(x)$ for all $t \ge 0$ and
$\eta \in \mathbb{R}$. -/
theorem heatKernelWeightedNormSq_le_inv_measure {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (η : ℝ) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    heatKernelWeightedNormSq b m ρ η x t ≤ 1 / m x := by
  rw [heatKernelWeightedNormSq_def]
  have h := (tsum_heatKernel_sq_exp_truncDist_le_inv_measure hG le_rfl ht x η).2
  simpa only [truncDist_zero_radius hG.isPseudometric] using h

private lemma minimalHeatApply_point_inv {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) (o : X) :
    ∃ f₀ : X → ℝ, (∀ z, 0 ≤ f₀ z) ∧ Summable (fun z ↦ m z * (f₀ z) ^ 2) ∧
      ∀ t z, minimalHeatApply b m t f₀ z = minimalHeatKernel b m t o z := by
  classical
  let φ : X →₀ ℝ := Finsupp.single o (m o)⁻¹
  refine ⟨φ, fun z ↦ ?_, ?_, fun t z ↦ ?_⟩
  · dsimp only [φ]
    rw [Finsupp.single_apply]
    split_ifs
    · exact inv_nonneg.mpr (hm o).le
    · exact le_rfl
  · refine summable_of_ne_finset_zero (s := φ.support) fun z hz ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hz]; simp
  · rw [minimalHeatApply_finsupp_single, mul_inv_cancel₀ (hm o).ne', one_mul,
      minimalHeatKernel_symm hb m t z o]

/-- Spectral-bottom-damped antitonicity of the truncated weighted heat-kernel $\ell^2$-norm
$t \mapsto e^{2 \Lambda t} \sum_z m(z) p_t(o, z)^2 e^{2 \eta \rho_0(z) - 2 t h(S, \eta)}$ on
$[0, \infty)$ for $R \ge 0$. -/
theorem antitoneOn_exp_spectralBottom_mul_truncWeightNormSq {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) {R : ℝ} (hR : 0 ≤ R) (o : X) (η : ℝ) :
    AntitoneOn
      (fun t ↦ Real.exp (2 * spectralBottom b m * t) *
        ∑' z, m z * (minimalHeatKernel b m t o z) ^ 2 *
          Real.exp (2 * η * truncDist ρ o R z - 2 * t * eikonalRate (jumpSize b ρ) η))
      (Set.Ici 0) := by
  obtain ⟨f₀, hf₀_nonneg, hf₀_l2, hf₀_eq⟩ := minimalHeatApply_point_inv hG.hb hG.hm o
  intro s hs t _ hst
  dsimp only
  have hsum_s : Summable (fun z ↦ m z * (minimalHeatApply b m s f₀ z) ^ 2 *
      Real.exp (omegaFwd (jumpSize b ρ) ρ o R η s z)) := by
    simpa only [hf₀_eq, omegaFwd_def] using
      (tsum_heatKernel_sq_exp_truncDist_le_inv_measure hG hR hs o η).1
  have hmono := (summable_and_le_minimalHeatApply_weighted_norm_Ici hG.hb hG.hm hs hst
    hf₀_nonneg hf₀_l2 (fun T _ ↦ isEikonalSubsolutionOn_omegaFwd hG 0 T o R η) hsum_s).2
  simpa only [hf₀_eq, omegaFwd_def] using hmono

/-- Antitonicity of the truncated weighted heat-kernel $\ell^2$-norm
$t \mapsto \sum_z m(z) p_t(o, z)^2 e^{2 \eta \rho_0(z) - 2 t h(S, \eta)}$ on $[0, \infty)$ for
$R \ge 0$. -/
theorem antitoneOn_truncWeightNormSq {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {R : ℝ} (hR : 0 ≤ R) (o : X) (η : ℝ) :
    AntitoneOn
      (fun t ↦ ∑' z, m z * (minimalHeatKernel b m t o z) ^ 2 *
        Real.exp (2 * η * truncDist ρ o R z - 2 * t * eikonalRate (jumpSize b ρ) η))
      (Set.Ici 0) := by
  intro s hs t ht hst
  dsimp only
  have hant : Real.exp (2 * spectralBottom b m * t) *
        (∑' z, m z * (minimalHeatKernel b m t o z) ^ 2 *
          Real.exp (2 * η * truncDist ρ o R z - 2 * t * eikonalRate (jumpSize b ρ) η)) ≤
      Real.exp (2 * spectralBottom b m * s) *
        (∑' z, m z * (minimalHeatKernel b m s o z) ^ 2 *
          Real.exp (2 * η * truncDist ρ o R z - 2 * s * eikonalRate (jumpSize b ρ) η)) :=
    antitoneOn_exp_spectralBottom_mul_truncWeightNormSq hG hR o η hs ht hst
  set Nt := ∑' z, m z * (minimalHeatKernel b m t o z) ^ 2 *
    Real.exp (2 * η * truncDist ρ o R z - 2 * t * eikonalRate (jumpSize b ρ) η)
  set Ns := ∑' z, m z * (minimalHeatKernel b m s o z) ^ 2 *
    Real.exp (2 * η * truncDist ρ o R z - 2 * s * eikonalRate (jumpSize b ρ) η)
  have hNt_nonneg : 0 ≤ Nt :=
    tsum_nonneg fun z ↦ mul_nonneg (mul_nonneg (hG.hm z).le (sq_nonneg _)) (Real.exp_nonneg _)
  have hexp_ge : Real.exp (2 * spectralBottom b m * s) ≤
      Real.exp (2 * spectralBottom b m * t) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hst
        (mul_nonneg zero_le_two (spectralBottom_nonneg hG.hb hG.hm)))
  have hle := (mul_le_mul_of_nonneg_right hexp_ge hNt_nonneg).trans hant
  exact le_of_mul_le_mul_left hle (Real.exp_pos _)

/-- Spectral-bottom-damped antitonicity of $t \mapsto e^{2 \Lambda t} E_\eta(o, t)$ on
$[0, \infty)$. -/
theorem antitoneOn_exp_spectralBottom_mul_heatKernelWeightedNormSq {b : X → X → ℝ}
    {m : X → ℝ} {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) (η : ℝ) :
    AntitoneOn
      (fun t ↦ Real.exp (2 * spectralBottom b m * t) *
        heatKernelWeightedNormSq b m ρ η o t)
      (Set.Ici 0) := by
  have h := antitoneOn_exp_spectralBottom_mul_truncWeightNormSq hG le_rfl o η
  simpa only [truncDist_zero_radius hG.isPseudometric, ← heatKernelWeightedNormSq_def] using h

/-- Antitonicity of $t \mapsto E_\eta(o, t)$ on $[0, \infty)$. -/
theorem antitoneOn_heatKernelWeightedNormSq {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) (η : ℝ) :
    AntitoneOn (fun t ↦ heatKernelWeightedNormSq b m ρ η o t) (Set.Ici 0) := by
  have h := antitoneOn_truncWeightNormSq hG le_rfl o η
  simpa only [truncDist_zero_radius hG.isPseudometric, ← heatKernelWeightedNormSq_def] using h

end WeightedHeatKernelNorms

/-! ### Concrete Intended-Domain Verification on the Integer Lattice $\mathbb{Z}$ -/

section IntegerLatticeVerification

/-- Concrete verification on $(\mathbb{Z}, \mathrm{intGraphWeight}, 1, \mathrm{intDist})$ that
`omegaFull` with unit jump size satisfies `IsEikonalSubsolutionOn` on $[0, T] \times \mathbb{Z}$
and `heatKernelWeightedNormSq` is bounded by $1$ for all $T \ge 0$ and $\eta \in \mathbb{R}$. -/
theorem isEikonalSubsolutionOn_and_weightedNorm_int (o : ℤ) (η : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsEikonalSubsolutionOn intGraphWeight (fun _ ↦ 1) 0 T Set.univ
        (omegaFull 1 intDist o η) ∧
      heatKernelWeightedNormSq intGraphWeight (fun _ ↦ 1) intDist η o T ≤ 1 := by
  have hG := isIntrinsicPathMetric_int_counting
  refine ⟨?_, ?_⟩
  · simpa only [jumpSize_int_eq_one] using isEikonalSubsolutionOn_omegaFull hG 0 T o η
  · simpa using heatKernelWeightedNormSq_le_inv_measure hG η o hT

end IntegerLatticeVerification

end Papers.arxiv_2410_11715
