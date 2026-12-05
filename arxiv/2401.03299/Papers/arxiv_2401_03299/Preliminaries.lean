module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Aydin, Nazim I. Mahmudov, "Discrete
   delayed perturbation of Mittag-Leffler function and its application to linear fractional
   delayed difference system", arXiv:2401.03299v1, https://arxiv.org/abs/2401.03299v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.NablaComposition
public import Mathlib.Analysis.Matrix.GelfandRadius
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UniformSpace.Matrix

/-!
# Preliminaries: Taylor Monomials, Nabla Fractional Calculus, and Matrix Mittag-Leffler Functions

This module formalizes Section 2 (Preliminaries) of Aydin and Mahmudov's paper
*Discrete delayed perturbation of Mittag-Leffler function and its application to linear fractional
delayed difference system* (`arXiv:2401.03299v1`), together with vector- and matrix-valued
extensions of nabla fractional sums and Riemann--Liouville differences and spectral-radius
convergence of the matrix nabla Mittag-Leffler series.

## Main declarations

* `Papers.«arxiv-2401.03299».taylorMonomial`, `taylorMonomial_def`, `taylorMonomial_shift`,
  `taylorMonomial_of_le`, `taylorMonomial_self`, `taylorMonomial_succ_self`,
  `taylorMonomial_eq_cesaroKernel`, `taylorMonomial_neg_one`, `taylorMonomial_zero_of_lt`:
  discrete nabla fractional Taylor monomials $H_\alpha(k, a) = (k - a)^{\bar{\alpha}} /
  \Gamma(\alpha + 1)$ on $\mathbb{Z}$ and their Ces\`aro-kernel and boundary identities.
* `Papers.«arxiv-2401.03299».nablaSumVec`, `Papers.«arxiv-2401.03299».nablaRLDiffVec`:
  discrete nabla fractional sums and Riemann--Liouville fractional differences on sequences
  $\mathbb{Z} \to E$ for any real vector space $E$, with linearity, congruence, matrix-action
  commutation, Ces\`aro-convolution expansions, and bridges to
  `DiscreteFractional.nablaFracSum` and `DiscreteFractional.nablaRLDiff`.
* `Papers.«arxiv-2401.03299».nablaLeibniz_vec`, `Papers.«arxiv-2401.03299».nablaSumVec_comp`,
  `Papers.«arxiv-2401.03299».nablaSumVec_taylorMonomial`,
  `Papers.«arxiv-2401.03299».nablaRLDiffVec_taylorMonomial_eq_cesaroKernel`,
  `Papers.«arxiv-2401.03299».nablaRLDiffVec_taylorMonomial`,
  `Papers.«arxiv-2401.03299».nablaRLDiffVec_taylorMonomial_self`,
  `Papers.«arxiv-2401.03299».nablaSumVec_nablaRLDiffVec`:
  vector-valued discrete nabla Leibniz formula, sum composition law, repaired Taylor-monomial
  power rules, and nabla sum/difference inversion formula.
* `Papers.«arxiv-2401.03299».nablaMatrixML`, `summable_taylorMonomial_smul_pow`,
  `isUnit_one_sub_of_gelfandRadius_lt_one`, `nablaMatrixML_succ_self`,
  `nablaRLDiffVec_nablaMatrixML`: matrix nabla Mittag-Leffler function, spectral-radius
  convergence (`gelfandRadius M < 1`), Neumann-series invertibility of $I - M$, initial value
  at $a + 1$, and its Riemann--Liouville fractional difference equation.

## Source correspondence

* Section 2 (`Preliminaries`) of `F_D_Difference_System.tex`
  (`arXiv:2401.03299v1`):
  - Definition 1 (`Real.risingPow`): generalized rising factorial power $k^{\bar{r}}$.
  - Definition 2 (`taylorMonomial`): $\alpha$-th order nabla fractional Taylor monomial
    $H_\alpha(k, a)$.
  - Theorem 3 (`\label{lemmaleibniz}`, `nablaLeibniz_vec`): discrete nabla Leibniz formula.
  - Definition 4 (`nablaSumVec`): discrete nabla fractional sum $\nabla_a^{-\alpha} z(k)$.
  - Definition 5 (`nablaRLDiffVec`): discrete nabla Riemann--Liouville fractional difference
    $\nabla_a^\alpha z(k)$ for $0 < \alpha < 1$.
  - Theorem 6 (`\label{composition1}`, `nablaSumVec_comp`): composition of nabla fractional sums.
  - Lemma 7 (`\label{lemma2}`, `nablaSumVec_taylorMonomial`,
    `nablaRLDiffVec_taylorMonomial_eq_cesaroKernel`, `nablaRLDiffVec_taylorMonomial`,
    `nablaRLDiffVec_taylorMonomial_self`, repaired): nabla sum and Riemann--Liouville difference
    power rules on $H_{\beta-1}(k, a)$.
  - Lemma 8 (`\label{composition2}`, `nablaSumVec_nablaRLDiffVec`): composition
    $\nabla_a^{-\beta}\nabla_{\rho(a)}^\beta z(k) = z(k) - H_{\beta-1}(k, \rho(a)) z(a)$.
-/

public section

namespace Papers.arxiv_2401_03299

open scoped Matrix

section TaylorMonomials

/-- The discrete nabla fractional Taylor monomial
$H_\alpha(k, a) = (k - a)^{\bar{\alpha}} / \Gamma(\alpha + 1)$ on integers $k, a \in \mathbb{Z}$.
-/
@[expose]
noncomputable def taylorMonomial (α : ℝ) (k a : ℤ) : ℝ :=
  Real.risingPow ((k - a : ℤ) : ℝ) α / Real.Gamma (α + 1)

/-- Definitional unfolding of `taylorMonomial`. -/
theorem taylorMonomial_def (α : ℝ) (k a : ℤ) :
    taylorMonomial α k a = Real.risingPow ((k - a : ℤ) : ℝ) α / Real.Gamma (α + 1) :=
  rfl

/-- Translation invariance of `taylorMonomial` under simultaneous integer shifts. -/
theorem taylorMonomial_shift (α : ℝ) (k a c : ℤ) :
    taylorMonomial α (k + c) (a + c) = taylorMonomial α k a := by
  simp [taylorMonomial_def]

/-- `taylorMonomial α k a` vanishes whenever `k ≤ a`. -/
theorem taylorMonomial_of_le (α : ℝ) {k a : ℤ} (h : k ≤ a) :
    taylorMonomial α k a = 0 := by
  have hle : k - a ≤ 0 := sub_nonpos.mpr h
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hle)
  have hcast : ((k - a : ℤ) : ℝ) = -(n : ℝ) := by
    have : k - a = -(n : ℤ) := by omega
    rw [this, Int.cast_neg, Int.cast_natCast]
  rw [taylorMonomial_def, Real.risingPow_def, hcast, Real.Gamma_neg_nat_eq_zero n, div_zero,
    zero_div]

/-- Diagonal vanishing `taylorMonomial α a a = 0`. -/
@[simp]
theorem taylorMonomial_self (α : ℝ) (a : ℤ) : taylorMonomial α a a = 0 :=
  taylorMonomial_of_le α le_rfl

/-- First-step evaluation `taylorMonomial α (a + 1) a = 1` away from poles of `Γ(α + 1)`. -/
theorem taylorMonomial_succ_self {α : ℝ} (hα : Real.Gamma (α + 1) ≠ 0) (a : ℤ) :
    taylorMonomial α (a + 1) a = 1 := by
  have hsub : ((a + 1 - a : ℤ) : ℝ) = 1 := by push_cast; ring
  rw [taylorMonomial_def, hsub, Real.risingPow_def, Real.Gamma_one, div_one, add_comm 1 α,
    div_self hα]

/-- Bridge from `taylorMonomial (β - 1) k a` at `k = a + 1 + n` to `cesaroKernel β n` whenever
`Real.Gamma β ≠ 0`. -/
theorem taylorMonomial_eq_cesaroKernel {β : ℝ} (hβ : Real.Gamma β ≠ 0) {k a : ℤ} {n : ℕ}
    (hk : k = a + 1 + (n : ℤ)) :
    taylorMonomial (β - 1) k a = DiscreteFractional.cesaroKernel β n := by
  have hsub : ((k - a : ℤ) : ℝ) = (n : ℝ) + 1 := by
    rw [hk]
    push_cast
    ring
  rw [taylorMonomial_def, hsub, sub_add_cancel, Real.risingPow_natCast_sub_one_div_Gamma hβ n,
    DiscreteFractional.cesaroKernel_apply]

/-- Bridge from `taylorMonomial (β - 1) k a` for `a < k` to `cesaroKernel β (k - a - 1).toNat`. -/
theorem taylorMonomial_eq_cesaroKernel_of_lt {β : ℝ} (hβ : Real.Gamma β ≠ 0) {k a : ℤ}
    (hk : a < k) :
    taylorMonomial (β - 1) k a = DiscreteFractional.cesaroKernel β (k - a - 1).toNat :=
  taylorMonomial_eq_cesaroKernel hβ (by omega)

/-- Under Mathlib's totalized `Real.Gamma 0 = 0`, `taylorMonomial (-1) k a` vanishes everywhere
(and in particular for `a < k`). -/
@[simp]
theorem taylorMonomial_neg_one (k a : ℤ) : taylorMonomial (-1) k a = 0 := by
  rw [taylorMonomial_def, neg_add_cancel, Real.Gamma_zero, div_zero]

/-- Zeroth-order Taylor monomial `taylorMonomial 0 k a = 1` for `a < k`. -/
theorem taylorMonomial_zero_of_lt {k a : ℤ} (hk : a < k) :
    taylorMonomial 0 k a = 1 := by
  have hpos : (0 : ℝ) < ((k - a : ℤ) : ℝ) := by
    exact_mod_cast (sub_pos.mpr hk)
  rw [taylorMonomial_def, Real.risingPow_zero _ (Real.Gamma_pos_of_pos hpos).ne', zero_add,
    Real.Gamma_one, div_one]

end TaylorMonomials

section PrivateHelpers

private lemma gamma_ne_zero_of_neg_one_lt {x : ℝ} (hx0 : -1 < x) (hxne : x ≠ 0) :
    Real.Gamma x ≠ 0 := by
  intro hzero
  obtain ⟨k, hk⟩ := (Real.Gamma_eq_zero_iff x).mp hzero
  cases k with
  | zero => exact hxne (by simpa using hk)
  | succ m =>
    have hm_lt : ((m : ℝ) + 1) < 1 := by
      have hcast : -(((m + 1 : ℕ) : ℝ)) = x := hk.symm
      push_cast at hcast
      linarith
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

private lemma sum_Icc_eq_sum_range {E : Type*} [AddCommMonoid E] (f : ℤ → E)
    {a k : ℤ} (hk : a < k) :
    ∑ s ∈ Finset.Icc (a + 1) k, f s =
      ∑ j ∈ Finset.range ((k - a - 1).toNat + 1), f (a + 1 + (j : ℤ)) := by
  set n : ℕ := (k - a - 1).toNat
  have hkn : k = a + 1 + (n : ℤ) := by omega
  refine Finset.sum_bij' (fun s _ ↦ (s - (a + 1)).toNat) (fun j _ ↦ a + 1 + (j : ℤ))
    (fun s hs ↦ ?_) (fun j hj ↦ ?_) (fun s hs ↦ ?_) (fun j _ ↦ ?_) (fun s hs ↦ ?_)
  · simp only [Finset.mem_Icc] at hs
    simp only [Finset.mem_range]
    omega
  · simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · simp only [Finset.mem_Icc] at hs
    omega
  · omega
  · simp only [Finset.mem_Icc] at hs
    congr 1
    omega

private lemma sum_cesaroKernel_smul_sum_cesaroKernel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (f : ℕ → E) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        DiscreteFractional.cesaroKernel α (n - j) •
          ∑ k ∈ Finset.range (j + 1), DiscreteFractional.cesaroKernel β (j - k) • f k =
      ∑ k ∈ Finset.range (n + 1), DiscreteFractional.cesaroKernel (α + β) (n - k) • f k := by
  have hL :
      ∑ j ∈ Finset.range (n + 1),
          DiscreteFractional.cesaroKernel α (n - j) •
            ∑ k ∈ Finset.range (j + 1), DiscreteFractional.cesaroKernel β (j - k) • f k =
        ∑ p ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.range (j + 1)),
          (DiscreteFractional.cesaroKernel α (n - p.1) *
            DiscreteFractional.cesaroKernel β (p.1 - p.2)) • f p.2 := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_sigma']
  have hR :
      ∑ k ∈ Finset.range (n + 1), DiscreteFractional.cesaroKernel (α + β) (n - k) • f k =
        ∑ q ∈ (Finset.range (n + 1)).sigma (fun k ↦ Finset.range (n - k + 1)),
          (DiscreteFractional.cesaroKernel α (n - q.1 - q.2) *
            DiscreteFractional.cesaroKernel β q.2) • f q.1 := by
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), DiscreteFractional.cesaroKernel (α + β) (n - k) • f k =
          ∑ k ∈ Finset.range (n + 1),
            ∑ i ∈ Finset.range (n - k + 1),
              (DiscreteFractional.cesaroKernel α (n - k - i) *
                DiscreteFractional.cesaroKernel β i) • f k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← DiscreteFractional.sum_range_cesaroKernel_mul α β (n - k), Finset.sum_smul]
    rw [hsplit, Finset.sum_sigma']
  rw [hL, hR]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun q _ ↦ ⟨q.1 + q.2, q.1⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp only; omega) (by simp)
  · exact Sigma.ext rfl (by simp)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : n - p.1 = n - p.2 - (p.1 - p.2) := by omega
    rw [hsub]

end PrivateHelpers

section NablaOperators

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Vector-valued discrete nabla fractional sum of order `α` starting at `a` on sequences
`z : ℤ → E`. -/
@[expose]
noncomputable def nablaSumVec (a : ℤ) (α : ℝ) (z : ℤ → E) (k : ℤ) : E :=
  if a < k then ∑ s ∈ Finset.Icc (a + 1) k, taylorMonomial (α - 1) k (s - 1) • z s else 0

/-- Definitional unfolding of `nablaSumVec`. -/
theorem nablaSumVec_def (a : ℤ) (α : ℝ) (z : ℤ → E) (k : ℤ) :
    nablaSumVec a α z k =
      if a < k then ∑ s ∈ Finset.Icc (a + 1) k, taylorMonomial (α - 1) k (s - 1) • z s else 0 :=
  rfl

/-- Vector-valued discrete nabla Riemann--Liouville fractional difference of order `α` starting at
`a` on sequences `z : ℤ → E`. -/
@[expose]
noncomputable def nablaRLDiffVec (a : ℤ) (α : ℝ) (z : ℤ → E) (k : ℤ) : E :=
  if a < k then ∑ s ∈ Finset.Icc (a + 1) k, taylorMonomial (-α - 1) k (s - 1) • z s else 0

/-- Definitional unfolding of `nablaRLDiffVec`. -/
theorem nablaRLDiffVec_def (a : ℤ) (α : ℝ) (z : ℤ → E) (k : ℤ) :
    nablaRLDiffVec a α z k =
      if a < k then ∑ s ∈ Finset.Icc (a + 1) k, taylorMonomial (-α - 1) k (s - 1) • z s else 0 :=
  rfl

/-- `nablaRLDiffVec` written with `(Real.Gamma (-α))⁻¹` factored out of the sum of rising powers. -/
theorem nablaRLDiffVec_eq_inv_Gamma_smul (a : ℤ) (α : ℝ) (z : ℤ → E) (k : ℤ) :
    nablaRLDiffVec a α z k =
      if a < k then
        (Real.Gamma (-α))⁻¹ •
          ∑ s ∈ Finset.Icc (a + 1) k, Real.risingPow ((k - (s - 1) : ℤ) : ℝ) (-α - 1) • z s
      else 0 := by
  rw [nablaRLDiffVec_def]
  split_ifs with hk
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [taylorMonomial_def, show (-α - 1 : ℝ) + 1 = -α by ring, div_eq_inv_mul, smul_smul]
  · rfl

/-- `nablaRLDiffVec a α z k` equals `nablaSumVec a (-α) z k`. -/
theorem nablaRLDiffVec_eq_nablaSumVec_neg (a : ℤ) (α : ℝ) (z : ℤ → E) (k : ℤ) :
    nablaRLDiffVec a α z k = nablaSumVec a (-α) z k :=
  rfl

/-- Boundary vanishing of `nablaSumVec` for `k ≤ a`. -/
theorem nablaSumVec_of_le (a : ℤ) (α : ℝ) (z : ℤ → E) {k : ℤ} (hk : k ≤ a) :
    nablaSumVec a α z k = 0 := by
  simp [nablaSumVec_def, not_lt.mpr hk]

/-- Boundary vanishing of `nablaRLDiffVec` for `k ≤ a`. -/
theorem nablaRLDiffVec_of_le (a : ℤ) (α : ℝ) (z : ℤ → E) {k : ℤ} (hk : k ≤ a) :
    nablaRLDiffVec a α z k = 0 := by
  simp [nablaRLDiffVec_def, not_lt.mpr hk]

/-- One-step evaluation of `nablaSumVec` at `a + 1` when `Real.Gamma α ≠ 0`. -/
theorem nablaSumVec_succ_self (a : ℤ) {α : ℝ} (hα : Real.Gamma α ≠ 0) (z : ℤ → E) :
    nablaSumVec a α z (a + 1) = z (a + 1) := by
  have hα' : Real.Gamma ((α - 1) + 1) ≠ 0 := by simpa using hα
  rw [nablaSumVec_def]
  simp only [lt_add_one a, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton,
    add_sub_cancel_right, taylorMonomial_succ_self hα' a, one_smul]

/-- One-step evaluation of `nablaRLDiffVec` at `a + 1` for `0 < α < 1`. -/
theorem nablaRLDiffVec_succ_self (a : ℤ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (z : ℤ → E) :
    nablaRLDiffVec a α z (a + 1) = z (a + 1) :=
  nablaSumVec_succ_self a (gamma_ne_zero_of_neg_one_lt (by linarith) (by linarith)) z

/-- Congruence for `nablaSumVec` on `{s : ℤ | a < s ∧ s ≤ k}`. -/
theorem nablaSumVec_congr {a k : ℤ} (α : ℝ) {z₁ z₂ : ℤ → E}
    (h : ∀ s, a < s → s ≤ k → z₁ s = z₂ s) :
    nablaSumVec a α z₁ k = nablaSumVec a α z₂ k := by
  rw [nablaSumVec_def, nablaSumVec_def]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    rw [h s (by omega) hs.2]
  · rfl

/-- Congruence for `nablaRLDiffVec` on `{s : ℤ | a < s ∧ s ≤ k}`. -/
theorem nablaRLDiffVec_congr {a k : ℤ} (α : ℝ) {z₁ z₂ : ℤ → E}
    (h : ∀ s, a < s → s ≤ k → z₁ s = z₂ s) :
    nablaRLDiffVec a α z₁ k = nablaRLDiffVec a α z₂ k :=
  nablaSumVec_congr (-α) h

/-- `nablaSumVec` of the zero sequence vanishes everywhere. -/
@[simp]
theorem nablaSumVec_zero (a : ℤ) (α : ℝ) (k : ℤ) :
    nablaSumVec a α (fun _ : ℤ ↦ (0 : E)) k = 0 := by
  rw [nablaSumVec_def]
  split_ifs <;> simp

/-- `nablaRLDiffVec` of the zero sequence vanishes everywhere. -/
@[simp]
theorem nablaRLDiffVec_zero (a : ℤ) (α : ℝ) (k : ℤ) :
    nablaRLDiffVec a α (fun _ : ℤ ↦ (0 : E)) k = 0 := by
  rw [nablaRLDiffVec_def]
  split_ifs <;> simp

/-- Additivity of `nablaSumVec`. -/
theorem nablaSumVec_add (a : ℤ) (α : ℝ) (z₁ z₂ : ℤ → E) (k : ℤ) :
    nablaSumVec a α (fun s ↦ z₁ s + z₂ s) k = nablaSumVec a α z₁ k + nablaSumVec a α z₂ k := by
  rw [nablaSumVec_def, nablaSumVec_def, nablaSumVec_def]
  split_ifs <;> simp [Finset.sum_add_distrib, smul_add]

/-- Subtractivity of `nablaSumVec`. -/
theorem nablaSumVec_sub (a : ℤ) (α : ℝ) (z₁ z₂ : ℤ → E) (k : ℤ) :
    nablaSumVec a α (fun s ↦ z₁ s - z₂ s) k = nablaSumVec a α z₁ k - nablaSumVec a α z₂ k := by
  rw [nablaSumVec_def, nablaSumVec_def, nablaSumVec_def]
  split_ifs <;> simp [Finset.sum_sub_distrib, smul_sub]

/-- Negation commutes with `nablaSumVec`. -/
theorem nablaSumVec_neg (a : ℤ) (α : ℝ) (z : ℤ → E) (k : ℤ) :
    nablaSumVec a α (fun s ↦ -z s) k = -nablaSumVec a α z k := by
  rw [nablaSumVec_def, nablaSumVec_def]
  split_ifs <;> simp [Finset.sum_neg_distrib]

/-- Scalar multiplication commutes with `nablaSumVec`. -/
theorem nablaSumVec_smul (a : ℤ) (α c : ℝ) (z : ℤ → E) (k : ℤ) :
    nablaSumVec a α (fun s ↦ c • z s) k = c • nablaSumVec a α z k := by
  rw [nablaSumVec_def, nablaSumVec_def]
  split_ifs with hk
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_comm]
  · simp

/-- Additivity of `nablaRLDiffVec`. -/
theorem nablaRLDiffVec_add (a : ℤ) (α : ℝ) (z₁ z₂ : ℤ → E) (k : ℤ) :
    nablaRLDiffVec a α (fun s ↦ z₁ s + z₂ s) k =
      nablaRLDiffVec a α z₁ k + nablaRLDiffVec a α z₂ k :=
  nablaSumVec_add a (-α) z₁ z₂ k

/-- Subtractivity of `nablaRLDiffVec`. -/
theorem nablaRLDiffVec_sub (a : ℤ) (α : ℝ) (z₁ z₂ : ℤ → E) (k : ℤ) :
    nablaRLDiffVec a α (fun s ↦ z₁ s - z₂ s) k =
      nablaRLDiffVec a α z₁ k - nablaRLDiffVec a α z₂ k :=
  nablaSumVec_sub a (-α) z₁ z₂ k

/-- Negation commutes with `nablaRLDiffVec`. -/
theorem nablaRLDiffVec_neg (a : ℤ) (α : ℝ) (z : ℤ → E) (k : ℤ) :
    nablaRLDiffVec a α (fun s ↦ -z s) k = -nablaRLDiffVec a α z k :=
  nablaSumVec_neg a (-α) z k

/-- Scalar multiplication commutes with `nablaRLDiffVec`. -/
theorem nablaRLDiffVec_smul (a : ℤ) (α c : ℝ) (z : ℤ → E) (k : ℤ) :
    nablaRLDiffVec a α (fun s ↦ c • z s) k = c • nablaRLDiffVec a α z k :=
  nablaSumVec_smul a (-α) c z k

/-- Any `ℝ`-linear map commutes with `nablaSumVec`. -/
theorem map_nablaSumVec (L : E →ₗ[ℝ] F) (a : ℤ) (α : ℝ) (z : ℤ → E) (k : ℤ) :
    L (nablaSumVec a α z k) = nablaSumVec a α (fun s ↦ L (z s)) k := by
  rw [nablaSumVec_def, nablaSumVec_def]
  split_ifs <;> simp [map_sum, map_smul]

/-- Any `ℝ`-linear map commutes with `nablaRLDiffVec`. -/
theorem map_nablaRLDiffVec (L : E →ₗ[ℝ] F) (a : ℤ) (α : ℝ) (z : ℤ → E) (k : ℤ) :
    L (nablaRLDiffVec a α z k) = nablaRLDiffVec a α (fun s ↦ L (z s)) k :=
  map_nablaSumVec L a (-α) z k

/-- Left matrix-vector multiplication commutes with `nablaSumVec`. -/
theorem nablaSumVec_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : ℤ) (α : ℝ)
    (z : ℤ → Fin n → ℝ) (k : ℤ) :
    nablaSumVec a α (fun s ↦ M *ᵥ z s) k = M *ᵥ nablaSumVec a α z k :=
  (map_nablaSumVec (Matrix.mulVecLin M) a α z k).symm

/-- Left matrix-vector multiplication commutes with `nablaRLDiffVec`. -/
theorem nablaRLDiffVec_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : ℤ) (α : ℝ)
    (z : ℤ → Fin n → ℝ) (k : ℤ) :
    nablaRLDiffVec a α (fun s ↦ M *ᵥ z s) k = M *ᵥ nablaRLDiffVec a α z k :=
  (map_nablaRLDiffVec (Matrix.mulVecLin M) a α z k).symm

/-- Left matrix multiplication commutes with `nablaSumVec` on matrix-valued sequences. -/
theorem nablaSumVec_matrix_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : ℤ) (α : ℝ)
    (Z : ℤ → Matrix (Fin n) (Fin n) ℝ) (k : ℤ) :
    nablaSumVec a α (fun s ↦ M * Z s) k = M * nablaSumVec a α Z k :=
  (map_nablaSumVec (LinearMap.mulLeft ℝ M) a α Z k).symm

/-- Left matrix multiplication commutes with `nablaRLDiffVec` on matrix-valued sequences. -/
theorem nablaRLDiffVec_matrix_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : ℤ) (α : ℝ)
    (Z : ℤ → Matrix (Fin n) (Fin n) ℝ) (k : ℤ) :
    nablaRLDiffVec a α (fun s ↦ M * Z s) k = M * nablaRLDiffVec a α Z k :=
  (map_nablaRLDiffVec (LinearMap.mulLeft ℝ M) a α Z k).symm

/-- Right matrix multiplication commutes with `nablaSumVec` on matrix-valued sequences. -/
theorem nablaSumVec_matrix_mul_right {n : ℕ} (a : ℤ) (α : ℝ)
    (Z : ℤ → Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (k : ℤ) :
    nablaSumVec a α (fun s ↦ Z s * M) k = nablaSumVec a α Z k * M :=
  (map_nablaSumVec (LinearMap.mulRight ℝ M) a α Z k).symm

/-- Right matrix multiplication commutes with `nablaRLDiffVec` on matrix-valued sequences. -/
theorem nablaRLDiffVec_matrix_mul_right {n : ℕ} (a : ℤ) (α : ℝ)
    (Z : ℤ → Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (k : ℤ) :
    nablaRLDiffVec a α (fun s ↦ Z s * M) k = nablaRLDiffVec a α Z k * M :=
  (map_nablaRLDiffVec (LinearMap.mulRight ℝ M) a α Z k).symm

/-- Multiplying a scalar sequence on the right by a fixed vector `v` commutes with `nablaSumVec`. -/
theorem nablaSumVec_smul_const (a : ℤ) (α : ℝ) (f : ℤ → ℝ) (v : E) (k : ℤ) :
    nablaSumVec a α (fun s ↦ f s • v) k = nablaSumVec a α f k • v :=
  (map_nablaSumVec ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v) a α f k).symm

/-- Multiplying a scalar sequence on the right by a fixed vector `v` commutes with
`nablaRLDiffVec`. -/
theorem nablaRLDiffVec_smul_const (a : ℤ) (α : ℝ) (f : ℤ → ℝ) (v : E) (k : ℤ) :
    nablaRLDiffVec a α (fun s ↦ f s • v) k = nablaRLDiffVec a α f k • v :=
  nablaSumVec_smul_const a (-α) f v k

/-- Evaluating a matrix-valued sequence on a fixed vector `v` commutes with `nablaSumVec`. -/
theorem nablaSumVec_mulVec_const {n : ℕ} (a : ℤ) (α : ℝ)
    (Z : ℤ → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (k : ℤ) :
    nablaSumVec a α (fun s ↦ Z s *ᵥ v) k = nablaSumVec a α Z k *ᵥ v := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun A ↦ A *ᵥ v
      map_add' := fun A B ↦ Matrix.add_mulVec A B v
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A v }
  exact (map_nablaSumVec L a α Z k).symm

/-- Evaluating a matrix-valued sequence on a fixed vector `v` commutes with `nablaRLDiffVec`. -/
theorem nablaRLDiffVec_mulVec_const {n : ℕ} (a : ℤ) (α : ℝ)
    (Z : ℤ → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (k : ℤ) :
    nablaRLDiffVec a α (fun s ↦ Z s *ᵥ v) k = nablaRLDiffVec a α Z k *ᵥ v :=
  nablaSumVec_mulVec_const a (-α) Z v k

/-- Cesàro-convolution expansion of `nablaSumVec` over `Finset.range (n + 1)` when
`Real.Gamma α ≠ 0`. -/
theorem nablaSumVec_eq_sum_cesaroKernel {a : ℤ} {α : ℝ} (hα : Real.Gamma α ≠ 0) (z : ℤ → E)
    (n : ℕ) :
    nablaSumVec a α z (a + 1 + (n : ℤ)) =
      ∑ j ∈ Finset.range (n + 1),
        DiscreteFractional.cesaroKernel α (n - j) • z (a + 1 + (j : ℤ)) := by
  have hk : a < a + 1 + (n : ℤ) := by omega
  rw [nablaSumVec_def]
  simp only [hk, ↓reduceIte]
  rw [sum_Icc_eq_sum_range _ hk]
  have htoNat : ((a + 1 + (n : ℤ)) - a - 1).toNat = n := by omega
  rw [htoNat]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have harg : a + 1 + (n : ℤ) = (a + 1 + (j : ℤ) - 1) + 1 + ((n - j : ℕ) : ℤ) := by
    have : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := Int.ofNat_sub hjle
    omega
  rw [taylorMonomial_eq_cesaroKernel hα harg]

/-- Cesàro-convolution expansion of `nablaSumVec` over `Finset.Icc (a + 1) k` when
`Real.Gamma α ≠ 0`. -/
theorem nablaSumVec_eq_sum_Icc_cesaroKernel {a : ℤ} {α : ℝ} (hα : Real.Gamma α ≠ 0) (z : ℤ → E)
    (k : ℤ) :
    nablaSumVec a α z k =
      if a < k then
        ∑ s ∈ Finset.Icc (a + 1) k, DiscreteFractional.cesaroKernel α (k - s).toNat • z s
      else 0 := by
  rw [nablaSumVec_def]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    have harg : k = (s - 1) + 1 + ((k - s).toNat : ℤ) := by omega
    rw [taylorMonomial_eq_cesaroKernel hα harg]
  · rfl

/-- Cesàro-convolution expansion of `nablaRLDiffVec` over `Finset.range (n + 1)` for `0 < α < 1`.
-/
theorem nablaRLDiffVec_eq_sum_cesaroKernel {a : ℤ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (z : ℤ → E) (n : ℕ) :
    nablaRLDiffVec a α z (a + 1 + (n : ℤ)) =
      ∑ j ∈ Finset.range (n + 1),
        DiscreteFractional.cesaroKernel (-α) (n - j) • z (a + 1 + (j : ℤ)) :=
  nablaSumVec_eq_sum_cesaroKernel (gamma_ne_zero_of_neg_one_lt (by linarith) (by linarith)) z n

/-- Cesàro-convolution expansion of `nablaRLDiffVec` over `Finset.Icc (a + 1) k` for
`0 < α < 1`. -/
theorem nablaRLDiffVec_eq_sum_Icc_cesaroKernel {a : ℤ} {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (z : ℤ → E) (k : ℤ) :
    nablaRLDiffVec a α z k =
      if a < k then
        ∑ s ∈ Finset.Icc (a + 1) k, DiscreteFractional.cesaroKernel (-α) (k - s).toNat • z s
      else 0 :=
  nablaSumVec_eq_sum_Icc_cesaroKernel (gamma_ne_zero_of_neg_one_lt (by linarith) (by linarith)) z k

/-- Bridge between scalar `nablaSumVec` on `ℤ → ℝ` and `DiscreteFractional.nablaFracSum`. -/
theorem nablaSumVec_eq_nablaFracSum (a : ℤ) (α : ℝ) (z : ℤ → ℝ) (k : ℤ) :
    nablaSumVec a α z k =
      DiscreteFractional.nablaFracSum (a : ℝ) α (fun r ↦ z (Int.floor r)) (k : ℝ) := by
  by_cases hk : a < k
  · set n : ℕ := (k - a - 1).toNat
    have hkn : k = a + 1 + (n : ℤ) := by omega
    have hkreal : (k : ℝ) = ((a : ℝ) + 1) + (n : ℝ) := by
      rw [hkn]
      push_cast
      ring
    rw [nablaSumVec_def]
    simp only [hk, ↓reduceIte]
    rw [sum_Icc_eq_sum_range _ hk]
    rw [DiscreteFractional.nablaFracSum_def, hkreal, DiscreteFractional.raySum_add_natCast,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfl : Int.floor (((a : ℝ) + 1) + (j : ℝ)) = a + 1 + (j : ℤ) := by
      have hcast : ((a : ℝ) + 1) + (j : ℝ) = ((a + 1 + (j : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hcast, Int.floor_intCast]
    have hsub : ((a : ℝ) + 1) + (n : ℝ) - (((a : ℝ) + 1) + (j : ℝ) - 1) =
        ((k - (a + 1 + (j : ℤ) - 1) : ℤ) : ℝ) := by
      rw [hkn]
      push_cast
      ring
    rw [hfl, hsub, smul_eq_mul, taylorMonomial_def, sub_add_cancel, ← mul_assoc,
      mul_comm (Real.Gamma α)⁻¹, ← div_eq_mul_inv, hkn]
  · have hle : k ≤ a := not_lt.mp hk
    rw [nablaSumVec_of_le a α z hle,
      DiscreteFractional.nablaFracSum_of_le (a : ℝ) α _ (Int.cast_le.mpr hle)]

/-- Bridge between scalar `nablaSumVec` sampled from `y : ℝ → ℝ` and
`DiscreteFractional.nablaFracSum`. -/
theorem nablaSumVec_real_eq_nablaFracSum (a : ℤ) (α : ℝ) (y : ℝ → ℝ) (k : ℤ) :
    nablaSumVec a α (fun j ↦ y (j : ℝ)) k =
      DiscreteFractional.nablaFracSum (a : ℝ) α y (k : ℝ) := by
  rw [nablaSumVec_eq_nablaFracSum]
  refine DiscreteFractional.nablaFracSum_congr fun s hs _ ↦ ?_
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hs
  have hcast : (a : ℝ) + 1 + (m : ℝ) = ((a + 1 + (m : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, Int.floor_intCast]

/-- Bridge between scalar `nablaRLDiffVec` on `ℤ → ℝ` and `DiscreteFractional.nablaRLDiff` for
`0 < α < 1`. -/
theorem nablaRLDiffVec_eq_nablaRLDiff (a : ℤ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (z : ℤ → ℝ) (k : ℤ) :
    nablaRLDiffVec a α z k =
      DiscreteFractional.nablaRLDiff (a : ℝ) α (fun r ↦ z (Int.floor r)) (k : ℝ) := by
  by_cases hk : a < k
  · have hmem : (k : ℝ) ∈ DiscreteFractional.discreteRay (a : ℝ) := by
      refine ⟨(k - a).toNat, ?_⟩
      have hka : (a : ℝ) + ((k - a).toNat : ℝ) = (k : ℝ) := by
        exact_mod_cast (by omega : a + ((k - a).toNat : ℤ) = k)
      exact hka
    rw [DiscreteFractional.nablaRLDiff_eq_nablaFracSum_neg h0 h1 _ hmem,
      nablaRLDiffVec_eq_nablaSumVec_neg, nablaSumVec_eq_nablaFracSum]
  · have hle : k ≤ a := not_lt.mp hk
    rw [nablaRLDiffVec_of_le a α z hle,
      DiscreteFractional.nablaRLDiff_of_le h0.le h1 _ (Int.cast_le.mpr hle)]

/-- Bridge between scalar `nablaRLDiffVec` sampled from `y : ℝ → ℝ` and
`DiscreteFractional.nablaRLDiff` for `0 < α < 1`. -/
theorem nablaRLDiffVec_real_eq_nablaRLDiff (a : ℤ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (y : ℝ → ℝ) (k : ℤ) :
    nablaRLDiffVec a α (fun j ↦ y (j : ℝ)) k =
      DiscreteFractional.nablaRLDiff (a : ℝ) α y (k : ℝ) := by
  rw [nablaRLDiffVec_eq_nablaRLDiff a h0 h1]
  by_cases hk : a < k
  · have hmem : (k : ℝ) ∈ DiscreteFractional.discreteRay (a : ℝ) := by
      refine ⟨(k - a).toNat, ?_⟩
      have hka : (a : ℝ) + ((k - a).toNat : ℝ) = (k : ℝ) := by
        exact_mod_cast (by omega : a + ((k - a).toNat : ℤ) = k)
      exact hka
    rw [DiscreteFractional.nablaRLDiff_eq_nablaFracSum_neg h0 h1 _ hmem,
      DiscreteFractional.nablaRLDiff_eq_nablaFracSum_neg h0 h1 _ hmem]
    refine DiscreteFractional.nablaFracSum_congr fun s hs _ ↦ ?_
    obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hs
    have hcast : (a : ℝ) + 1 + (m : ℝ) = ((a + 1 + (m : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, Int.floor_intCast]
  · have hle : k ≤ a := not_lt.mp hk
    rw [DiscreteFractional.nablaRLDiff_of_le h0.le h1 _ (Int.cast_le.mpr hle),
      DiscreteFractional.nablaRLDiff_of_le h0.le h1 _ (Int.cast_le.mpr hle)]

end NablaOperators

section Section2Theorems

/-- **Discrete nabla Leibniz formula** for parameter-dependent sums over `Finset.Icc (a + 1) k`
with `a < k`. -/
theorem nablaLeibniz_vec {E : Type*} [AddCommGroup E] (Y : ℤ → ℤ → E) {a k : ℤ}
    (hk : a < k) :
    (∑ s ∈ Finset.Icc (a + 1) k, Y k s) -
        (∑ s ∈ Finset.Icc (a + 1) (k - 1), Y (k - 1) s) =
      (∑ s ∈ Finset.Icc (a + 1) k, (Y k s - Y (k - 1) s)) + Y (k - 1) k := by
  have hdisj : k ∉ Finset.Icc (a + 1) (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hIcc : Finset.Icc (a + 1) k = insert k (Finset.Icc (a + 1) (k - 1)) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsum :
      ∑ s ∈ Finset.Icc (a + 1) k, Y (k - 1) s =
        Y (k - 1) k + ∑ s ∈ Finset.Icc (a + 1) (k - 1), Y (k - 1) s := by
    rw [hIcc, Finset.sum_insert hdisj]
  rw [Finset.sum_sub_distrib, hsum]
  abel

/-- **Composition of discrete nabla fractional sums** for positive orders `α > 0`, `β > 0` at
`a ≤ k`. -/
theorem nablaSumVec_comp {E : Type*} [AddCommGroup E] [Module ℝ E] {a k : ℤ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (z : ℤ → E) (hk : a ≤ k) :
    nablaSumVec a α (nablaSumVec a β z) k = nablaSumVec a (α + β) z k := by
  rcases hk.eq_or_lt with rfl | hlt
  · rw [nablaSumVec_of_le a α _ le_rfl, nablaSumVec_of_le a (α + β) z le_rfl]
  · set n : ℕ := (k - a - 1).toNat
    have hkn : k = a + 1 + (n : ℤ) := by omega
    have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hΓαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
    rw [hkn, nablaSumVec_eq_sum_cesaroKernel hΓα, nablaSumVec_eq_sum_cesaroKernel hΓαβ]
    have hinner :
        ∑ j ∈ Finset.range (n + 1),
            DiscreteFractional.cesaroKernel α (n - j) •
              nablaSumVec a β z (a + 1 + (j : ℤ)) =
          ∑ j ∈ Finset.range (n + 1),
            DiscreteFractional.cesaroKernel α (n - j) •
              ∑ m ∈ Finset.range (j + 1),
                DiscreteFractional.cesaroKernel β (j - m) • z (a + 1 + (m : ℤ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [nablaSumVec_eq_sum_cesaroKernel hΓβ]
    rw [hinner, sum_cesaroKernel_smul_sum_cesaroKernel]

/-- **Nabla fractional sum power rule** for Taylor monomials: for `α > 0`, `β > 0`, and `a ≤ k`,
`nablaSumVec a α (fun s ↦ taylorMonomial (β - 1) s a) k = taylorMonomial (α + β - 1) k a`. -/
theorem nablaSumVec_taylorMonomial {a k : ℤ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : a ≤ k) :
    nablaSumVec a α (fun s ↦ taylorMonomial (β - 1) s a) k =
      taylorMonomial (α + β - 1) k a := by
  rcases hk.eq_or_lt with rfl | hlt
  · rw [nablaSumVec_of_le a α _ le_rfl, taylorMonomial_self]
  · set n : ℕ := (k - a - 1).toNat
    have hkn : k = a + 1 + (n : ℤ) := by omega
    have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hΓαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
    rw [hkn, nablaSumVec_eq_sum_cesaroKernel hΓα]
    have hsum :
        ∑ j ∈ Finset.range (n + 1),
            DiscreteFractional.cesaroKernel α (n - j) •
              taylorMonomial (β - 1) (a + 1 + (j : ℤ)) a =
          ∑ j ∈ Finset.range (n + 1),
            DiscreteFractional.cesaroKernel α (n - j) * DiscreteFractional.cesaroKernel β j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_eq_mul, taylorMonomial_eq_cesaroKernel hΓβ rfl]
    rw [hsum, DiscreteFractional.sum_range_cesaroKernel_mul,
      taylorMonomial_eq_cesaroKernel hΓαβ rfl]

/-- **Nabla Riemann--Liouville power rule in Cesàro-kernel form**: for `0 < α < 1`, `0 < β`, and
`a < k`, `nablaRLDiffVec a α` sends `s ↦ taylorMonomial (β - 1) s a` to
`DiscreteFractional.cesaroKernel (β - α) (k - a - 1).toNat` without requiring `β ≠ α`. -/
theorem nablaRLDiffVec_taylorMonomial_eq_cesaroKernel {a k : ℤ} {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hk : a < k) :
    nablaRLDiffVec a α (fun s ↦ taylorMonomial (β - 1) s a) k =
      DiscreteFractional.cesaroKernel (β - α) (k - a - 1).toNat := by
  set n : ℕ := (k - a - 1).toNat
  have hkn : k = a + 1 + (n : ℤ) := by omega
  have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  rw [hkn, nablaRLDiffVec_eq_sum_cesaroKernel hα0 hα1]
  have hsum :
      ∑ j ∈ Finset.range (n + 1),
          DiscreteFractional.cesaroKernel (-α) (n - j) •
            taylorMonomial (β - 1) (a + 1 + (j : ℤ)) a =
        ∑ j ∈ Finset.range (n + 1),
          DiscreteFractional.cesaroKernel (-α) (n - j) * DiscreteFractional.cesaroKernel β j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, taylorMonomial_eq_cesaroKernel hΓβ rfl]
  rw [hsum, DiscreteFractional.sum_range_cesaroKernel_mul, neg_add_eq_sub]

/-- **Repaired nabla Riemann--Liouville power rule** for Taylor monomials: for `0 < α < 1`,
`0 < β`, and `a < k`, whenever `β ≠ α` or `a + 1 < k`,
`nablaRLDiffVec a α (fun s ↦ taylorMonomial (β - 1) s a) k = taylorMonomial (β - α - 1) k a`. -/
theorem nablaRLDiffVec_taylorMonomial {a k : ℤ} {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hk : a < k) (hne : β ≠ α ∨ a + 1 < k) :
    nablaRLDiffVec a α (fun s ↦ taylorMonomial (β - 1) s a) k =
      taylorMonomial (β - α - 1) k a := by
  rw [nablaRLDiffVec_taylorMonomial_eq_cesaroKernel hα0 hα1 hβ hk]
  by_cases hβα : β = α
  · rw [hβα, sub_self, DiscreteFractional.cesaroKernel_zero_left]
    have hk1 : a + 1 < k := hne.resolve_left (fun h ↦ h hβα)
    have hne0 : (k - a - 1).toNat ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    rw [show (0 - 1 : ℝ) = -1 by norm_num, taylorMonomial_neg_one]
  · have hΓ : Real.Gamma (β - α) ≠ 0 :=
      gamma_ne_zero_of_neg_one_lt (by linarith) (sub_ne_zero.mpr hβα)
    exact (taylorMonomial_eq_cesaroKernel_of_lt hΓ hk).symm

/-- **Kernel identity for `nablaRLDiffVec`**: for `0 < α < 1` and `a < k`,
`nablaRLDiffVec a α (fun s ↦ taylorMonomial (α - 1) s a) k = if k = a + 1 then 1 else 0`. -/
theorem nablaRLDiffVec_taylorMonomial_self {a k : ℤ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hk : a < k) :
    nablaRLDiffVec a α (fun s ↦ taylorMonomial (α - 1) s a) k =
      if k = a + 1 then 1 else 0 := by
  rw [nablaRLDiffVec_taylorMonomial_eq_cesaroKernel hα0 hα1 hα0 hk, sub_self,
    DiscreteFractional.cesaroKernel_zero_left]
  split_ifs with h0 h1 h1
  · rfl
  · exfalso; apply h1; omega
  · exfalso; apply h0; omega
  · rfl

/-- **Composition of `nablaSumVec` and `nablaRLDiffVec`**: for `0 < β < 1` and `a < k`,
`nablaSumVec a β (nablaRLDiffVec (a - 1) β z) k = z k - taylorMonomial (β - 1) k (a - 1) • z a`.
-/
theorem nablaSumVec_nablaRLDiffVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a k : ℤ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (z : ℤ → E) (hk : a < k) :
    nablaSumVec a β (nablaRLDiffVec (a - 1) β z) k =
      z k - taylorMonomial (β - 1) k (a - 1) • z a := by
  set n : ℕ := (k - a - 1).toNat
  have hkn : k = a + 1 + (n : ℤ) := by omega
  have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ0).ne'
  rw [hkn, nablaSumVec_eq_sum_cesaroKernel hΓβ]
  have hexpand :
      ∑ j ∈ Finset.range (n + 1),
          DiscreteFractional.cesaroKernel β (n - j) •
            nablaRLDiffVec (a - 1) β z (a + 1 + (j : ℤ)) =
        (∑ j ∈ Finset.range (n + 1),
            DiscreteFractional.cesaroKernel β (n - j) •
              (DiscreteFractional.cesaroKernel (-β) (j + 1) • z a)) +
          ∑ j ∈ Finset.range (n + 1),
            DiscreteFractional.cesaroKernel β (n - j) •
              ∑ m ∈ Finset.range (j + 1),
                DiscreteFractional.cesaroKernel (-β) (j - m) • z (a + 1 + (m : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpt : a + 1 + (j : ℤ) = (a - 1) + 1 + ((j + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hpt, nablaRLDiffVec_eq_sum_cesaroKernel hβ0 hβ1, Finset.sum_range_succ', Nat.cast_zero,
      add_zero, sub_add_cancel, Nat.sub_zero, add_comm, smul_add]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmpt' : a + ((m + 1 : ℕ) : ℤ) = a + 1 + (m : ℤ) := by
      push_cast
      ring
    rw [hmpt', Nat.succ_sub_succ_eq_sub]
  have hbody :
      ∑ j ∈ Finset.range (n + 1),
          DiscreteFractional.cesaroKernel β (n - j) •
            ∑ m ∈ Finset.range (j + 1),
              DiscreteFractional.cesaroKernel (-β) (j - m) • z (a + 1 + (m : ℤ)) =
        z (a + 1 + (n : ℤ)) := by
    rw [sum_cesaroKernel_smul_sum_cesaroKernel, add_neg_cancel, Finset.sum_range_succ,
      Nat.sub_self, DiscreteFractional.cesaroKernel_zero_left]
    have hzero :
        ∑ m ∈ Finset.range n,
            DiscreteFractional.cesaroKernel 0 (n - m) • z (a + 1 + (m : ℤ)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp [Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hm)]
    rw [hzero, zero_add]
    simp
  have hvanish0 :
      ∑ j ∈ Finset.range (n + 1),
          DiscreteFractional.cesaroKernel β (n + 1 - (j + 1)) *
            DiscreteFractional.cesaroKernel (-β) (j + 1) +
        DiscreteFractional.cesaroKernel β (n + 1) = 0 := by
    have h := DiscreteFractional.sum_range_cesaroKernel_neg_cancel β (n + 1)
    rw [Finset.sum_range_succ', Nat.sub_zero, DiscreteFractional.cesaroKernel_zero_right,
      mul_one] at h
    simpa using h
  have hcoeff :
      ∑ j ∈ Finset.range (n + 1),
          DiscreteFractional.cesaroKernel β (n - j) *
            DiscreteFractional.cesaroKernel (-β) (j + 1) =
        -DiscreteFractional.cesaroKernel β (n + 1) := by
    have hcongr :
        ∑ j ∈ Finset.range (n + 1),
            DiscreteFractional.cesaroKernel β (n + 1 - (j + 1)) *
              DiscreteFractional.cesaroKernel (-β) (j + 1) =
          ∑ j ∈ Finset.range (n + 1),
            DiscreteFractional.cesaroKernel β (n - j) *
              DiscreteFractional.cesaroKernel (-β) (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [hcongr] at hvanish0
    linarith
  have hker_bnd :
      DiscreteFractional.cesaroKernel β (n + 1) =
        taylorMonomial (β - 1) (a + 1 + (n : ℤ)) (a - 1) := by
    refine (taylorMonomial_eq_cesaroKernel hΓβ ?_).symm
    push_cast
    ring
  have hbnd :
      ∑ j ∈ Finset.range (n + 1),
          DiscreteFractional.cesaroKernel β (n - j) •
            (DiscreteFractional.cesaroKernel (-β) (j + 1) • z a) =
        -(taylorMonomial (β - 1) (a + 1 + (n : ℤ)) (a - 1) • z a) := by
    have hfactor :
        ∑ j ∈ Finset.range (n + 1),
            DiscreteFractional.cesaroKernel β (n - j) •
              (DiscreteFractional.cesaroKernel (-β) (j + 1) • z a) =
          (∑ j ∈ Finset.range (n + 1),
              DiscreteFractional.cesaroKernel β (n - j) *
                DiscreteFractional.cesaroKernel (-β) (j + 1)) • z a := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
    rw [hfactor, hcoeff, hker_bnd, neg_smul]
  rw [hexpand, hbody, hbnd, add_comm, ← sub_eq_add_neg]

/-- Explicit counterexample witnessing the reversed exponent in the un-repaired power-rule
statement: at `α = 1 / 2`, `β = 2`, `a = 0`, `k = 2`, we have
`nablaRLDiffVec 0 (1 / 2) (fun s ↦ taylorMonomial (2 - 1) s 0) 2 = 3 / 2 ≠ -3 / 2 =
taylorMonomial (1 / 2 - 2 - 1) 2 0`. -/
theorem nablaRLDiffVec_taylorMonomial_erratum_witness :
    nablaRLDiffVec 0 (1 / 2) (fun s ↦ taylorMonomial (2 - 1) s 0) 2 ≠
      taylorMonomial (1 / 2 - 2 - 1) 2 0 := by
  have hlhs :
      nablaRLDiffVec 0 (1 / 2) (fun s ↦ taylorMonomial (2 - 1) s 0) 2 = 3 / 2 := by
    rw [nablaRLDiffVec_taylorMonomial (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))]
    have hΓ : Real.Gamma ((3 / 2 : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have harg : (2 - 1 / 2 - 1 : ℝ) = (3 / 2 : ℝ) - 1 := by norm_num
    rw [harg, taylorMonomial_eq_cesaroKernel hΓ (n := 1) (by norm_num),
      DiscreteFractional.cesaroKernel_one_right]
  have hrhs : taylorMonomial (1 / 2 - 2 - 1) 2 0 = -3 / 2 := by
    have hΓ : Real.Gamma (-3 / 2 : ℝ) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := (Real.Gamma_eq_zero_iff (-3 / 2 : ℝ)).mp h0
      have h2k : 2 * (k : ℝ) = 3 := by linarith
      have hnat : 2 * k = 3 := by exact_mod_cast h2k
      omega
    have harg : (1 / 2 - 2 - 1 : ℝ) = (-3 / 2 : ℝ) - 1 := by norm_num
    rw [harg, taylorMonomial_eq_cesaroKernel hΓ (n := 1) (by norm_num),
      DiscreteFractional.cesaroKernel_one_right]
  rw [hlhs, hrhs]
  norm_num

/-- Explicit counterexample witnessing the `β = α` boundary failure of the naive Taylor-monomial
formula at `k = a + 1`: `nablaRLDiffVec 0 (1 / 2) (fun s ↦ taylorMonomial (1 / 2 - 1) s 0) 1 = 1
≠ 0 = taylorMonomial (1 / 2 - 1 / 2 - 1) 1 0`. -/
theorem nablaRLDiffVec_taylorMonomial_self_erratum_witness :
    nablaRLDiffVec 0 (1 / 2) (fun s ↦ taylorMonomial (1 / 2 - 1) s 0) 1 ≠
      taylorMonomial (1 / 2 - 1 / 2 - 1) 1 0 := by
  rw [nablaRLDiffVec_taylorMonomial_self (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Section2Theorems

section MatrixNablaMittagLeffler

open scoped Matrix.Norms.Operator

/-- Matrix-valued two-parameter discrete nabla Mittag-Leffler function
`∑' i : ℕ, taylorMonomial (i * α + β) k a • M ^ i`. -/
@[expose]
noncomputable def nablaMatrixML {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) (k a : ℤ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑' i : ℕ, taylorMonomial (i * α + β) k a • M ^ i

/-- Definitional unfolding of `nablaMatrixML`. -/
theorem nablaMatrixML_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) (k a : ℤ) :
    nablaMatrixML M α β k a = ∑' i : ℕ, taylorMonomial (i * α + β) k a • M ^ i :=
  rfl

/-- `nablaMatrixML M α β k a` vanishes whenever `k ≤ a`. -/
theorem nablaMatrixML_of_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) {k a : ℤ}
    (hk : k ≤ a) :
    nablaMatrixML M α β k a = 0 := by
  rw [nablaMatrixML_def]
  simp [taylorMonomial_of_le _ hk]

/-- Absolute summability in operator norm of the matrix nabla Mittag-Leffler series when
`gelfandRadius M < 1`, `0 ≤ α`, and `0 < β`. -/
theorem summable_norm_taylorMonomial_smul_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : gelfandRadius M < 1) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (k a : ℤ) :
    Summable (fun i : ℕ ↦ ‖taylorMonomial (i * α + β - 1) k a • M ^ i‖) := by
  by_cases hk : k ≤ a
  · refine (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ))).congr fun i ↦ ?_
    simp [taylorMonomial_of_le _ hk]
  · have hlt : a < k := not_le.mp hk
    set m : ℕ := (k - a - 1).toNat
    have hkn : k = a + 1 + (m : ℤ) := by omega
    obtain ⟨r, hMr, hr1⟩ := exists_between hM
    have hr0 : 0 < r := (gelfandRadius_nonneg M).trans_lt hMr
    obtain ⟨C₂, hC₂, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M hMr
    let C₁ : ℝ := (α + β + m) ^ m / (m.factorial : ℝ) * (2 : ℝ) ^ m
    have hmaj : Summable (fun i : ℕ ↦ (C₁ * C₂) * ((i : ℝ) ^ m * r ^ i + r ^ i)) := by
      have h1 : Summable (fun i : ℕ ↦ (i : ℝ) ^ m * r ^ i) := by
        have h := summable_norm_pow_mul_geometric_of_norm_lt_one m (r := r)
          (by simpa [Real.norm_of_nonneg hr0.le] using hr1)
        refine h.congr fun i ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
      have h2 : Summable (fun i : ℕ ↦ r ^ i) := summable_geometric_of_lt_one hr0.le hr1
      exact (h1.add h2).mul_left (C₁ * C₂)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hmaj
    have hγpos : 0 < α * (i : ℝ) + β := by positivity
    have hΓne : Real.Gamma (α * (i : ℝ) + β) ≠ 0 := (Real.Gamma_pos_of_pos hγpos).ne'
    have hker :
        taylorMonomial ((i : ℝ) * α + β - 1) k a =
          DiscreteFractional.cesaroKernel (α * (i : ℝ) + β) m := by
      rw [mul_comm (i : ℝ) α]
      exact taylorMonomial_eq_cesaroKernel hΓne hkn
    obtain ⟨hnn, hle⟩ := DiscreteFractional.cesaroKernel_linear_le m hα hβ i
    have hi1 : ((i : ℝ) + 1) ^ m ≤ (2 : ℝ) ^ m * ((i : ℝ) ^ m + 1) := by
      cases i with
      | zero =>
        simp only [Nat.cast_zero, zero_add, one_pow]
        have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have h0 : (1 : ℝ) ≤ (0 : ℝ) ^ m + 1 := le_add_of_nonneg_left (pow_nonneg le_rfl m)
        nlinarith
      | succ j =>
        have hj : ((j + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) j]
        calc (((j + 1 : ℕ) : ℝ) + 1) ^ m
            ≤ (2 * ((j + 1 : ℕ) : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hj m
          _ = (2 : ℝ) ^ m * ((j + 1 : ℕ) : ℝ) ^ m := by rw [mul_pow]
          _ ≤ (2 : ℝ) ^ m * (((j + 1 : ℕ) : ℝ) ^ m + 1) := by gcongr; linarith
    calc ‖taylorMonomial ((i : ℝ) * α + β - 1) k a • M ^ i‖
        ≤ ‖taylorMonomial ((i : ℝ) * α + β - 1) k a‖ * ‖M ^ i‖ := norm_smul_le _ _
      _ = DiscreteFractional.cesaroKernel (α * (i : ℝ) + β) m * ‖M ^ i‖ := by
          rw [hker, Real.norm_of_nonneg hnn]
      _ ≤ ((α + β + m) ^ m / (m.factorial : ℝ) * ((i : ℝ) + 1) ^ m) * (C₂ * r ^ i) :=
          mul_le_mul hle (hpow i) (norm_nonneg _) (by positivity)
      _ ≤ ((α + β + m) ^ m / (m.factorial : ℝ) * ((2 : ℝ) ^ m * ((i : ℝ) ^ m + 1))) *
            (C₂ * r ^ i) := by
          gcongr
      _ = (C₁ * C₂) * ((i : ℝ) ^ m * r ^ i + r ^ i) := by
          dsimp only [C₁]
          ring

/-- Summability of the matrix nabla Mittag-Leffler series `taylorMonomial (i * α + β - 1) k a •
M ^ i` whenever `gelfandRadius M < 1`, `0 ≤ α`, and `0 < β`. -/
theorem summable_taylorMonomial_smul_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : gelfandRadius M < 1) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (k a : ℤ) :
    Summable (fun i : ℕ ↦ taylorMonomial (i * α + β - 1) k a • M ^ i) :=
  (summable_norm_taylorMonomial_smul_pow hM hα hβ k a).of_norm

/-- Summability of the geometric matrix power series `∑' i : ℕ, M ^ i` when
`gelfandRadius M < 1`. -/
theorem summable_pow_of_gelfandRadius_lt_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : gelfandRadius M < 1) :
    Summable (fun i : ℕ ↦ M ^ i) := by
  obtain ⟨r, hMr, hr1⟩ := exists_between hM
  have hr0 : 0 ≤ r := (gelfandRadius_nonneg M).trans hMr.le
  obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M hMr
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C) hpow

/-- Left Neumann-series inverse identity `(1 - M) * (∑' i : ℕ, M ^ i) = 1` when
`gelfandRadius M < 1`. -/
theorem one_sub_mul_tsum_pow_of_gelfandRadius_lt_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : gelfandRadius M < 1) :
    (1 - M) * (∑' i : ℕ, M ^ i) = 1 :=
  (summable_pow_of_gelfandRadius_lt_one hM).one_sub_mul_tsum_pow

/-- Right Neumann-series inverse identity `(∑' i : ℕ, M ^ i) * (1 - M) = 1` when
`gelfandRadius M < 1`. -/
theorem tsum_pow_mul_one_sub_of_gelfandRadius_lt_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : gelfandRadius M < 1) :
    (∑' i : ℕ, M ^ i) * (1 - M) = 1 :=
  (summable_pow_of_gelfandRadius_lt_one hM).tsum_pow_mul_one_sub

/-- Neumann-series invertibility: `1 - M` is a unit whenever `gelfandRadius M < 1`. -/
theorem isUnit_one_sub_of_gelfandRadius_lt_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : gelfandRadius M < 1) :
    IsUnit (1 - M) :=
  ⟨⟨1 - M, ∑' i : ℕ, M ^ i,
    one_sub_mul_tsum_pow_of_gelfandRadius_lt_one hM,
    tsum_pow_mul_one_sub_of_gelfandRadius_lt_one hM⟩, rfl⟩

/-- First-step evaluation of the matrix nabla Mittag-Leffler function at `k = a + 1`:
`nablaMatrixML M α (α - 1) (a + 1) a = ∑' i : ℕ, M ^ i` for `0 < α`. -/
theorem nablaMatrixML_succ_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {α : ℝ} (hα : 0 < α)
    (a : ℤ) :
    nablaMatrixML M α (α - 1) (a + 1) a = ∑' i : ℕ, M ^ i := by
  rw [nablaMatrixML_def]
  refine tsum_congr fun i ↦ ?_
  have hpos : 0 < (i : ℝ) * α + (α - 1) + 1 := by
    have : 0 ≤ (i : ℝ) * α := mul_nonneg (Nat.cast_nonneg i) hα.le
    linarith
  rw [taylorMonomial_succ_self (Real.Gamma_pos_of_pos hpos).ne' a, one_smul]

/-- Left inverse relation `(1 - M) * nablaMatrixML M α (α - 1) (a + 1) a = 1` when `0 < α` and
`gelfandRadius M < 1`. -/
theorem one_sub_mul_nablaMatrixML_succ_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : gelfandRadius M < 1) {α : ℝ} (hα : 0 < α) (a : ℤ) :
    (1 - M) * nablaMatrixML M α (α - 1) (a + 1) a = 1 := by
  rw [nablaMatrixML_succ_self M hα a, one_sub_mul_tsum_pow_of_gelfandRadius_lt_one hM]

/-- Right inverse relation `nablaMatrixML M α (α - 1) (a + 1) a * (1 - M) = 1` when `0 < α` and
`gelfandRadius M < 1`. -/
theorem nablaMatrixML_succ_self_mul_one_sub {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : gelfandRadius M < 1) {α : ℝ} (hα : 0 < α) (a : ℤ) :
    nablaMatrixML M α (α - 1) (a + 1) a * (1 - M) = 1 := by
  rw [nablaMatrixML_succ_self M hα a, tsum_pow_mul_one_sub_of_gelfandRadius_lt_one hM]

/-- **Riemann--Liouville fractional difference of the matrix nabla Mittag-Leffler function**:
for `0 < α < 1`, `gelfandRadius M < 1`, and `a < k`,
`nablaRLDiffVec a α (fun s ↦ nablaMatrixML M α (α - 1) s a) k =
  M * nablaMatrixML M α (α - 1) k a + (if k = a + 1 then 1 else 0)`. -/
theorem nablaRLDiffVec_nablaMatrixML {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : gelfandRadius M < 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a k : ℤ} (hk : a < k) :
    nablaRLDiffVec a α (fun s ↦ nablaMatrixML M α (α - 1) s a) k =
      M * nablaMatrixML M α (α - 1) k a +
        if k = a + 1 then (1 : Matrix (Fin n) (Fin n) ℝ) else 0 := by
  let term : ℤ → ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun s i ↦ taylorMonomial (i * α + (α - 1)) s a • M ^ i
  have hsum_term : ∀ s : ℤ, Summable (term s) := fun s ↦ by
    simpa [term, add_sub_assoc] using
      summable_taylorMonomial_smul_pow hM hα0.le hα0 s a
  have hsum_s : ∀ s ∈ Finset.Icc (a + 1) k,
      Summable (fun i : ℕ ↦ taylorMonomial (-α - 1) k (s - 1) • term s i) :=
    fun s _ ↦ (hsum_term s).const_smul (taylorMonomial (-α - 1) k (s - 1))
  have hcomm :
      nablaRLDiffVec a α (fun s ↦ nablaMatrixML M α (α - 1) s a) k =
        ∑' i : ℕ, nablaRLDiffVec a α (fun s ↦ term s i) k := by
    rw [nablaRLDiffVec_def]
    simp only [hk, ↓reduceIte]
    have h1 :
        ∑ s ∈ Finset.Icc (a + 1) k,
            taylorMonomial (-α - 1) k (s - 1) • nablaMatrixML M α (α - 1) s a =
          ∑ s ∈ Finset.Icc (a + 1) k,
            ∑' i : ℕ, taylorMonomial (-α - 1) k (s - 1) • term s i := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [nablaMatrixML_def, ← (hsum_term s).tsum_const_smul (taylorMonomial (-α - 1) k (s - 1))]
    rw [h1, ← Summable.tsum_finsetSum hsum_s]
    refine tsum_congr fun i ↦ ?_
    rw [nablaRLDiffVec_def]
    simp only [hk, ↓reduceIte]
  have hterm_diff : ∀ i : ℕ,
      nablaRLDiffVec a α (fun s ↦ term s i) k =
        (nablaRLDiffVec a α (fun s ↦ taylorMonomial ((i + 1 : ℕ) * α - 1) s a) k) • M ^ i := by
    intro i
    have hcongr :
        nablaRLDiffVec a α (fun s ↦ term s i) k =
          nablaRLDiffVec a α (fun s ↦ taylorMonomial ((i + 1 : ℕ) * α - 1) s a • M ^ i) k := by
      refine nablaRLDiffVec_congr α fun s _ _ ↦ ?_
      dsimp only [term]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_assoc]
    rw [hcongr, nablaRLDiffVec_smul_const]
  have htail_step : ∀ j : ℕ,
      nablaRLDiffVec a α (fun s ↦ term s (j + 1)) k =
        M * (taylorMonomial (j * α + (α - 1)) k a • M ^ j) := by
    intro j
    have hj_pos : 0 < ((j + 1 + 1 : ℕ) : ℝ) * α := by positivity
    have hj_ne : ((j + 1 + 1 : ℕ) : ℝ) * α ≠ α := by
      have : (1 : ℝ) < ((j + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 < j + 1 + 1)
      nlinarith
    rw [hterm_diff (j + 1), nablaRLDiffVec_taylorMonomial hα0 hα1 hj_pos hk (Or.inl hj_ne),
      show ((j + 1 + 1 : ℕ) : ℝ) * α - α - 1 = (j : ℝ) * α + (α - 1) by push_cast; ring,
      pow_succ', ← mul_smul_comm]
  have hsummable_diff : Summable (fun i : ℕ ↦ nablaRLDiffVec a α (fun s ↦ term s i) k) := by
    rw [← summable_nat_add_iff 1]
    have htail : Summable (fun j : ℕ ↦ M * (taylorMonomial (j * α + (α - 1)) k a • M ^ j)) :=
      (hsum_term k).mul_left M
    exact htail.congr fun j ↦ (htail_step j).symm
  rw [hcomm, hsummable_diff.tsum_eq_zero_add]
  have hi0 :
      nablaRLDiffVec a α (fun s ↦ term s 0) k =
        if k = a + 1 then (1 : Matrix (Fin n) (Fin n) ℝ) else 0 := by
    have h0eq :
        nablaRLDiffVec a α (fun s ↦ taylorMonomial (((0 + 1 : ℕ) : ℝ) * α - 1) s a) k =
          nablaRLDiffVec a α (fun s ↦ taylorMonomial (α - 1) s a) k := by
      refine nablaRLDiffVec_congr α fun s _ _ ↦ ?_
      simp
    rw [hterm_diff 0, h0eq, pow_zero, nablaRLDiffVec_taylorMonomial_self hα0 hα1 hk]
    split_ifs <;> simp
  have htail_eq :
      ∑' j : ℕ, nablaRLDiffVec a α (fun s ↦ term s (j + 1)) k =
        M * nablaMatrixML M α (α - 1) k a := by
    have hcongr :
        (fun j : ℕ ↦ nablaRLDiffVec a α (fun s ↦ term s (j + 1)) k) =
          fun j : ℕ ↦ M * (taylorMonomial (j * α + (α - 1)) k a • M ^ j) :=
      funext htail_step
    rw [hcongr, (hsum_term k).tsum_mul_left M, nablaMatrixML_def]
  rw [hi0, htail_eq, add_comm]

end MatrixNablaMittagLeffler

end Papers.arxiv_2401_03299
