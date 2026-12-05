module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_01465.DiscreteConvolution
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Smooth Interval Extension and Composite Closed Newton--Cotes Quadrature

This module provides two foundational analytic components supporting the convergence analysis of
closed Newton--Cotes quadrature rules in Ben Rached, Hoel, and Meo (arXiv:2405.01465v1):

1. **Global $C^m$ Taylor extension from a closed interval**: every $f \in C^m([a, b])$ ($a < b$)
   extends to a global $g \in C^m(\mathbb{R})$ agreeing with $f$ on $[a, b]$, obtained by
   attaching the degree-$m$ Taylor polynomials at the endpoints $a$ and $b$. Consequently, the
   global iterated derivatives of $g$ agree with `iteratedDerivWithin` of $f$ on $[a, b]$.
2. **General composite closed Newton--Cotes quadrature and proved convergence rates**: building on
   `Quadrature.closedNewtonCotesRule`, we establish node/weight reflection symmetry, the extra
   degree of polynomial exactness for even degree $d$ (giving order $d + 2$ for even $d$ and
   $d + 1$ for odd $d$), composite panel evaluations and weights on $[0, \gamma]$, proved
   $O(N^{-\mathrm{order}(d)})$ error bounds for $C^{\mathrm{order}(d)}([0, \gamma])$ integrands,
   and exact identification of the $d = 1, 2, 4$ composite rules with the Table 4 trapezoidal,
   Simpson, and Boole formulas from `DiscreteConvolution.lean`.

## Main declarations

- `Papers.arxiv_2405_01465.exists_contDiff_eqOn_Icc`:
  $C^m([a, b]) \to C^m(\mathbb{R})$ Taylor extension.
- `Papers.arxiv_2405_01465.iteratedDeriv_eq_iteratedDerivWithin_Icc`:
  Agreement of global iterated derivatives of an extension with `iteratedDerivWithin`.
- `Papers.arxiv_2405_01465.exists_contDiff_eqOn_Icc_of_derivWithin_zero`:
  Extension preserving vanishing derivatives at $0$ on $[0, \gamma]$.
- `Papers.arxiv_2405_01465.closedNewtonCotesOrder`:
  Convergence order $d + 2$ (even $d$) or $d + 1$ (odd $d$).
- `Papers.arxiv_2405_01465.isExactOfDegree_succ_closedNewtonCotesRule_of_even`,
  `Papers.arxiv_2405_01465.isExactOfDegree_closedNewtonCotesOrder_sub_one`:
  Even-degree superconvergence and exactness of degree $\mathrm{order}(d) - 1$.
- `Papers.arxiv_2405_01465.compositeClosedNewtonCotesEval`,
  `Papers.arxiv_2405_01465.compositeClosedNewtonCotesWeight`,
  `Papers.arxiv_2405_01465.closedNewtonCotesErrorConst`:
  Composite closed Newton--Cotes quadrature on $[0, \gamma]$ and its error constant.
- `Papers.arxiv_2405_01465.abs_integral_sub_compositeClosedNewtonCotesEval_le`:
  Proved $O(N^{-\mathrm{order}(d)})$ convergence bound for general degree $d \ge 1$.
- `Papers.arxiv_2405_01465.closedNewtonCotesRule_two`,
  `Papers.arxiv_2405_01465.closedNewtonCotesRule_four`,
  `Papers.arxiv_2405_01465.compositeClosedNewtonCotesWeight_one_eq_trapezoidWeight`,
  `Papers.arxiv_2405_01465.compositeClosedNewtonCotesWeight_two_eq_simpsonWeight`,
  `Papers.arxiv_2405_01465.compositeClosedNewtonCotesWeight_four_eq_booleWeight`:
  Explicit identification of the $d = 1, 2, 4$ rules with Table 4.

## Source correspondence

- `\eqref{eq:newtonCotesAlpha}`, Section 4.3:
  `closedNewtonCotesOrder`, `compositeClosedNewtonCotesEval`, `compositeClosedNewtonCotesWeight`,
  `abs_integral_sub_compositeClosedNewtonCotesEval_le`, and the Table 4 identifications.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_01465

open scoped BigOperators Polynomial Topology

/-! ### 1. Global $C^m$ Taylor extension from a closed interval -/

/-- The $j$-th derivative jet of a degree-$m$ Taylor polynomial centered at $x_0$ with
derivative coefficients `c`. -/
private noncomputable def taylorJet (c : ℕ → ℝ) (m : ℕ) (x₀ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1 - j), (c (j + k) / (k.factorial : ℝ)) * (x - x₀) ^ k

private theorem taylorJet_self (c : ℕ → ℝ) {m j : ℕ} (hj : j ≤ m) (x₀ : ℝ) :
    taylorJet c m x₀ j x₀ = c j := by
  have hpos : m + 1 - j = (m - j) + 1 := by omega
  rw [taylorJet, hpos, Finset.sum_range_succ']
  simp

private theorem continuous_taylorJet (c : ℕ → ℝ) (m : ℕ) (x₀ : ℝ) (j : ℕ) :
    Continuous (taylorJet c m x₀ j) := by
  unfold taylorJet
  fun_prop

private theorem hasDerivAt_taylorJet (c : ℕ → ℝ) {m j : ℕ} (hj : j < m) (x₀ x : ℝ) :
    HasDerivAt (taylorJet c m x₀ j) (taylorJet c m x₀ (j + 1) x) x := by
  have hsub : m + 1 - j = (m + 1 - (j + 1)) + 1 := by omega
  have heq : taylorJet c m x₀ j = fun y ↦
      (∑ k ∈ Finset.range (m + 1 - (j + 1)),
        (c (j + (k + 1)) / ((k + 1).factorial : ℝ)) * (y - x₀) ^ (k + 1)) +
      (c (j + 0) / ((0 : ℕ).factorial : ℝ)) * (y - x₀) ^ 0 := by
    ext y
    rw [taylorJet, hsub, Finset.sum_range_succ']
  rw [heq]
  have hsum : HasDerivAt
      (fun y ↦ ∑ k ∈ Finset.range (m + 1 - (j + 1)),
        (c (j + (k + 1)) / ((k + 1).factorial : ℝ)) * (y - x₀) ^ (k + 1))
      (∑ k ∈ Finset.range (m + 1 - (j + 1)),
        (c (j + 1 + k) / (k.factorial : ℝ)) * (x - x₀) ^ k) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - x₀) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (x - x₀) ^ k) x := by
      convert ((hasDerivAt_id x).sub_const x₀).fun_pow (k + 1) using 1
      · ext y; simp
      · simp
    have hterm := hpow.const_mul (c (j + (k + 1)) / ((k + 1).factorial : ℝ))
    convert hterm using 1
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hidx : j + (k + 1) = j + 1 + k := by omega
    rw [hidx, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hne]
  have hconst : HasDerivAt
      (fun y : ℝ ↦ (c (j + 0) / ((0 : ℕ).factorial : ℝ)) * (y - x₀) ^ 0) 0 x := by
    simpa using hasDerivAt_const x (c j)
  have hadd := hsum.fun_add hconst
  simpa [taylorJet] using hadd

private theorem contDiff_of_global_jet {k : ℕ} {G : ℕ → ℝ → ℝ}
    (hc : ∀ j ≤ k, Continuous (G j))
    (hd : ∀ j < k, ∀ x, HasDerivAt (G j) (G (j + 1) x) x) :
    ContDiff ℝ k (G 0) := by
  induction k generalizing G with
  | zero => exact contDiff_zero.mpr (hc 0 le_rfl)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd 0 (Nat.zero_lt_succ n) x).differentiableAt, ?_⟩
    have hderiv : deriv (G 0) = G 1 := funext fun x ↦ (hd 0 (Nat.zero_lt_succ n) x).deriv
    rw [hderiv]
    exact ⟨fun h ↦ absurd h (by simp), ih (G := fun j ↦ G (j + 1))
      (fun j hj ↦ hc (j + 1) (Nat.succ_le_succ hj))
      (fun j hj x ↦ hd (j + 1) (Nat.succ_lt_succ hj) x)⟩

/-- Every $C^m$ function on a non-degenerate closed interval $[a, b]$ extends to a global $C^m$
function on $\mathbb{R}$ by gluing the degree-$m$ Taylor polynomials at the two endpoints. -/
theorem exists_contDiff_eqOn_Icc {m : ℕ} {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ m f (Set.Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ m g ∧ Set.EqOn g f (Set.Icc a b) := by
  obtain ⟨J, hJ0, hJc, hJd⟩ := TauCeti.contDiffOn_Icc_iff_exists_continuous_jet.mp hf
  let G : ℕ → ℝ → ℝ := fun j x ↦
    if x < a then taylorJet (fun k ↦ J k a) m a j x
    else if b < x then taylorJet (fun k ↦ J k b) m b j x
    else J j x
  have hG_Icc : ∀ j, Set.EqOn (G j) (J j) (Set.Icc a b) := fun j x hx ↦ by
    have h1 : ¬ x < a := not_lt.mpr hx.1
    have h2 : ¬ b < x := not_lt.mpr hx.2
    simp only [G, h1, h2, ↓reduceIte]
  have hG_Iic : ∀ j ≤ m, Set.EqOn (G j) (taylorJet (fun k ↦ J k a) m a j) (Set.Iic a) := by
    intro j hj x hx
    rcases lt_or_eq_of_le hx with hlt | hxe
    · simp only [G, hlt, ↓reduceIte]
    · subst hxe
      have h1 : ¬ x < x := lt_irrefl x
      have h2 : ¬ b < x := not_lt.mpr hab.le
      simp only [G, h1, h2, ↓reduceIte]
      exact (taylorJet_self (fun k ↦ J k x) hj x).symm
  have hG_Ici : ∀ j ≤ m, Set.EqOn (G j) (taylorJet (fun k ↦ J k b) m b j) (Set.Ici b) := by
    intro j hj x hx
    rcases lt_or_eq_of_le hx with hlt | hxe
    · have h1 : ¬ x < a := not_lt.mpr (hab.trans hlt).le
      simp only [G, h1, hlt, ↓reduceIte]
    · subst hxe
      have h1 : ¬ b < a := not_lt.mpr hab.le
      have h2 : ¬ b < b := lt_irrefl b
      simp only [G, h1, h2, ↓reduceIte]
      exact (taylorJet_self (fun k ↦ J k b) hj b).symm
  have hGc : ∀ j ≤ m, Continuous (G j) := by
    intro j hj
    have hc1 : ContinuousOn (G j) (Set.Iic a) :=
      (continuous_taylorJet _ m a j).continuousOn.congr (hG_Iic j hj)
    have hc2 : ContinuousOn (G j) (Set.Icc a b) :=
      (hJc j hj).congr (hG_Icc j)
    have hc3 : ContinuousOn (G j) (Set.Ici b) :=
      (continuous_taylorJet _ m b j).continuousOn.congr (hG_Ici j hj)
    have hc12 : ContinuousOn (G j) (Set.Iic a ∪ Set.Icc a b) :=
      hc1.union_of_isClosed hc2 isClosed_Iic isClosed_Icc
    have hunion1 : Set.Iic a ∪ Set.Icc a b = Set.Iic b := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact h.trans hab.le
        · exact h
      · intro h; rcases le_or_gt x a with hxa | hax
        · exact Or.inl hxa
        · exact Or.inr ⟨hax.le, h⟩
    rw [hunion1] at hc12
    have hc_all : ContinuousOn (G j) (Set.Iic b ∪ Set.Ici b) :=
      hc12.union_of_isClosed hc3 isClosed_Iic isClosed_Ici
    rw [Set.Iic_union_Ici] at hc_all
    exact continuousOn_univ.mp hc_all
  have hGd : ∀ j < m, ∀ x, HasDerivAt (G j) (G (j + 1) x) x := by
    intro j hj x
    have hj_le : j ≤ m := hj.le
    have hj1_le : j + 1 ≤ m := hj
    rcases lt_trichotomy x a with hxa | hxa | hax
    · have hmem : Set.Iio a ∈ 𝓝 x := Iio_mem_nhds hxa
      have hev : G j =ᶠ[𝓝 x] taylorJet (fun k ↦ J k a) m a j :=
        Filter.mem_of_superset hmem fun y hy ↦ hG_Iic j hj_le (le_of_lt hy)
      have hd0 := hasDerivAt_taylorJet (fun k ↦ J k a) hj a x
      rw [hG_Iic (j + 1) hj1_le hxa.le]
      exact hd0.congr_of_eventuallyEq hev
    · subst x
      have hleft : HasDerivWithinAt (G j) (G (j + 1) a) (Set.Iic a) a := by
        have hd0 := (hasDerivAt_taylorJet (fun k ↦ J k a) hj a a).hasDerivWithinAt
          (s := Set.Iic a)
        rw [hG_Iic (j + 1) hj1_le le_rfl]
        exact hd0.congr (hG_Iic j hj_le) (hG_Iic j hj_le le_rfl)
      have hright_Icc : HasDerivWithinAt (G j) (G (j + 1) a) (Set.Icc a b) a := by
        have hd0 := TauCeti.hasDerivWithinAt_Icc_of_continuousOn
          (hJc j hj_le) (hJc (j + 1) hj1_le) (hJd j hj) (Set.left_mem_Icc.mpr hab.le)
        rw [hG_Icc (j + 1) (Set.left_mem_Icc.mpr hab.le)]
        exact hd0.congr (hG_Icc j) (hG_Icc j (Set.left_mem_Icc.mpr hab.le))
      have hright : HasDerivWithinAt (G j) (G (j + 1) a) (Set.Ici a) a :=
        hright_Icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · rcases lt_trichotomy x b with hxb | hxb | hbx
      · have hmem : Set.Ioo a b ∈ 𝓝 x := Ioo_mem_nhds hax hxb
        have hev : G j =ᶠ[𝓝 x] J j :=
          Filter.mem_of_superset hmem fun y hy ↦ hG_Icc j ⟨hy.1.le, hy.2.le⟩
        have hd0 := hJd j hj x ⟨hax, hxb⟩
        rw [hG_Icc (j + 1) ⟨hax.le, hxb.le⟩]
        exact hd0.congr_of_eventuallyEq hev
      · subst x
        have hleft_Icc : HasDerivWithinAt (G j) (G (j + 1) b) (Set.Icc a b) b := by
          have hd0 := TauCeti.hasDerivWithinAt_Icc_of_continuousOn
            (hJc j hj_le) (hJc (j + 1) hj1_le) (hJd j hj) (Set.right_mem_Icc.mpr hab.le)
          rw [hG_Icc (j + 1) (Set.right_mem_Icc.mpr hab.le)]
          exact hd0.congr (hG_Icc j) (hG_Icc j (Set.right_mem_Icc.mpr hab.le))
        have hleft : HasDerivWithinAt (G j) (G (j + 1) b) (Set.Iic b) b :=
          hleft_Icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)
        have hright : HasDerivWithinAt (G j) (G (j + 1) b) (Set.Ici b) b := by
          have hd0 := (hasDerivAt_taylorJet (fun k ↦ J k b) hj b b).hasDerivWithinAt
            (s := Set.Ici b)
          rw [hG_Ici (j + 1) hj1_le le_rfl]
          exact hd0.congr (hG_Ici j hj_le) (hG_Ici j hj_le le_rfl)
        have hunion := hleft.union hright
        rw [Set.Iic_union_Ici] at hunion
        exact hasDerivWithinAt_univ.mp hunion
      · have hmem : Set.Ioi b ∈ 𝓝 x := Ioi_mem_nhds hbx
        have hev : G j =ᶠ[𝓝 x] taylorJet (fun k ↦ J k b) m b j :=
          Filter.mem_of_superset hmem fun y hy ↦ hG_Ici j hj_le (le_of_lt hy)
        have hd0 := hasDerivAt_taylorJet (fun k ↦ J k b) hj b x
        rw [hG_Ici (j + 1) hj1_le hbx.le]
        exact hd0.congr_of_eventuallyEq hev
  exact ⟨G 0, contDiff_of_global_jet hGc hGd, (hG_Icc 0).trans hJ0⟩

/-- Any global $C^m$ extension `g` of `f` from a non-degenerate closed interval $[a, b]$ has the
same iterated derivatives of order $k \le m$ as `iteratedDerivWithin k f (Set.Icc a b)` at every
point of $[a, b]$. -/
theorem iteratedDeriv_eq_iteratedDerivWithin_Icc {m : ℕ} {a b : ℝ} (hab : a < b)
    {f g : ℝ → ℝ} (hg : ContDiff ℝ m g) (heq : Set.EqOn g f (Set.Icc a b))
    {k : ℕ} (hk : k ≤ m) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    iteratedDeriv k g x = iteratedDerivWithin k f (Set.Icc a b) x := by
  have hjet := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab
    (J := fun j ↦ iteratedDeriv j g)
    (by simpa [iteratedDeriv_zero] using heq)
    (fun j hj ↦ (hg.continuous_iteratedDeriv j (by exact_mod_cast hj)).continuousOn)
    (fun j hj y _ ↦ by
      rw [iteratedDeriv_succ]
      exact (hg.differentiable_iteratedDeriv j (by exact_mod_cast hj) y).hasDerivAt)
    hk
  exact (hjet hx).symm

/-- Specialized $C^m([0, \gamma]) \to C^m(\mathbb{R})$ extension preserving vanishing derivatives
of order $k < m$ at $0$ and matching all iterated within-interval derivatives of order $k \le m$
on $[0, \gamma]$. -/
theorem exists_contDiff_eqOn_Icc_of_derivWithin_zero {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Icc 0 γ))
    (h0 : ∀ k < m, iteratedDerivWithin k f (Set.Icc 0 γ) 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ m g ∧ Set.EqOn g f (Set.Icc 0 γ) ∧
      (∀ k < m, iteratedDeriv k g 0 = 0) ∧
      ∀ k ≤ m, ∀ x ∈ Set.Icc 0 γ,
        iteratedDeriv k g x = iteratedDerivWithin k f (Set.Icc 0 γ) x := by
  obtain ⟨g, hg, heq⟩ := exists_contDiff_eqOn_Icc hγ hf
  have hderiv : ∀ k ≤ m, ∀ x ∈ Set.Icc 0 γ,
      iteratedDeriv k g x = iteratedDerivWithin k f (Set.Icc 0 γ) x :=
    fun k hk x hx ↦ iteratedDeriv_eq_iteratedDerivWithin_Icc hγ hg heq hk hx
  refine ⟨g, hg, heq, ?_, hderiv⟩
  intro k hk
  rw [hderiv k hk.le 0 (Set.left_mem_Icc.mpr hγ.le), h0 k hk]

/-! ### 2. Convergence order, symmetry, and even-degree superconvergence -/

/-- Convergence order of the composite $(d + 1)$-point closed Newton--Cotes rule: $d + 2$ for
even $d$ (due to symmetry) and $d + 1$ for odd $d$. -/
def closedNewtonCotesOrder (d : ℕ) : ℕ :=
  if Even d then d + 2 else d + 1

/-- Definitional expansion of `closedNewtonCotesOrder`. -/
theorem closedNewtonCotesOrder_def (d : ℕ) :
    closedNewtonCotesOrder d = if Even d then d + 2 else d + 1 := by rfl

@[simp, grind =]
theorem closedNewtonCotesOrder_one : closedNewtonCotesOrder 1 = 2 := by
  rw [closedNewtonCotesOrder_def]; decide

@[simp, grind =]
theorem closedNewtonCotesOrder_two : closedNewtonCotesOrder 2 = 4 := by
  rw [closedNewtonCotesOrder_def]; decide

@[simp, grind =]
theorem closedNewtonCotesOrder_three : closedNewtonCotesOrder 3 = 4 := by
  rw [closedNewtonCotesOrder_def]; decide

@[simp, grind =]
theorem closedNewtonCotesOrder_four : closedNewtonCotesOrder 4 = 6 := by
  rw [closedNewtonCotesOrder_def]; decide

/-- For even $d$, `closedNewtonCotesOrder d = d + 2`. -/
theorem closedNewtonCotesOrder_of_even {d : ℕ} (hd : Even d) :
    closedNewtonCotesOrder d = d + 2 := by
  simp [closedNewtonCotesOrder_def, hd]

/-- For odd $d$, `closedNewtonCotesOrder d = d + 1`. -/
theorem closedNewtonCotesOrder_of_not_even {d : ℕ} (hd : ¬ Even d) :
    closedNewtonCotesOrder d = d + 1 := by
  simp [closedNewtonCotesOrder_def, hd]

/-- For every $d \ge 1$, the closed Newton--Cotes convergence order is at least $2$. -/
theorem two_le_closedNewtonCotesOrder {d : ℕ} (hd : 1 ≤ d) :
    2 ≤ closedNewtonCotesOrder d := by
  rw [closedNewtonCotesOrder_def]
  split_ifs <;> omega

/-- Equidistant unit nodes on $[0, 1]$ are symmetric under index reversal `Fin.rev`. -/
theorem equidistantUnitNodes_rev {d : ℕ} (hd : 1 ≤ d) (j : Fin (d + 1)) :
    Quadrature.equidistantUnitNodes d (Fin.rev j) =
      1 - Quadrature.equidistantUnitNodes d j := by
  have hd0 : d ≠ 0 := by omega
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hjle : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
  rw [Quadrature.equidistantUnitNodes_apply, Quadrature.equidistantUnitNodes_apply]
  simp only [hd0, ↓reduceIte, Fin.val_rev, Nat.succ_sub_succ_eq_sub]
  rw [Nat.cast_sub hjle, sub_div, div_self hdR]

private theorem lagrange_basis_equidistantUnitNodes_rev {d : ℕ} (hd : 1 ≤ d)
    (j : Fin (d + 1)) (t : ℝ) :
    (Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes d) (Fin.rev j)).eval t =
      (Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes d) j).eval (1 - t) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.prod_bij (fun k _ ↦ Fin.rev k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    intro h
    exact hk (by simpa using congrArg Fin.rev h)
  · intro k₁ _ k₂ _ h
    exact Fin.rev_injective h
  · intro k hk
    refine ⟨Fin.rev k, ?_, Fin.rev_rev k⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    intro h
    exact hk (by simpa using congrArg Fin.rev h)
  · intro k _
    have h1 := equidistantUnitNodes_rev hd j
    have h2 := equidistantUnitNodes_rev hd k
    rw [h1, h2]
    have hden :
        1 - Quadrature.equidistantUnitNodes d j - Quadrature.equidistantUnitNodes d k =
          -(Quadrature.equidistantUnitNodes d j - (1 - Quadrature.equidistantUnitNodes d k)) := by
      ring
    have hnum :
        t - Quadrature.equidistantUnitNodes d k =
          -(1 - t - (1 - Quadrature.equidistantUnitNodes d k)) := by ring
    rw [hden, hnum, inv_neg, neg_mul_neg]

/-- The weights of the closed Newton--Cotes rule of any degree $d$ are symmetric under `Fin.rev`. -/
theorem closedNewtonCotesRule_weights_rev (d : ℕ) (j : Fin (d + 1)) :
    (Quadrature.closedNewtonCotesRule d).weights (Fin.rev j) =
      (Quadrature.closedNewtonCotesRule d).weights j := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hrev : Fin.rev j = j := by fin_cases j; rfl
    rw [hrev]
  · rw [Quadrature.closedNewtonCotesRule_weights, Quadrature.closedNewtonCotesRule_weights]
    have hsub :
        (∫ t in (0 : ℝ)..1,
          (Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes d) (Fin.rev j)).eval t) =
        ∫ t in (0 : ℝ)..1,
          (Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes d) j).eval (1 - t) :=
      intervalIntegral.integral_congr fun t _ ↦
        lagrange_basis_equidistantUnitNodes_rev hd j t
    rw [hsub]
    simpa using intervalIntegral.integral_comp_sub_left
      (fun t ↦ (Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes d) j).eval t)
      (a := (0 : ℝ)) (b := 1) (1 : ℝ)

/-- Even-degree superconvergence: when $d \ge 1$ is even, the $(d + 1)$-point closed Newton--Cotes
rule is exact on all polynomials of degree at most $d + 1$. -/
theorem isExactOfDegree_succ_closedNewtonCotesRule_of_even {d : ℕ} (hd : 1 ≤ d)
    (heven : Even d) :
    (Quadrature.closedNewtonCotesRule d).IsExactOfDegree (d + 1) := by
  let Q := Quadrature.closedNewtonCotesRule d
  let q : ℝ[X] := (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ (d + 1)
  have hodd : Odd (d + 1) := heven.add_one
  have hq_anti : ∀ t : ℝ, q.eval (1 - t) = -q.eval t := fun t ↦ by
    simp only [q, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hneg : 1 - t - 1 / 2 = -(t - 1 / 2) := by ring
    rw [hneg, hodd.neg_pow]
  have hq_int : (∫ t in (0 : ℝ)..1, q.eval t) = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ q.eval t)
      (a := (0 : ℝ)) (b := 1) (1 : ℝ)
    simp only [sub_zero, sub_self] at hcomp
    have hneg : (∫ t in (0 : ℝ)..1, q.eval (1 - t)) = -(∫ t in (0 : ℝ)..1, q.eval t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ hq_anti t
    linarith
  have hq_eval : Q.eval (fun t ↦ q.eval t) = 0 := by
    have hsum : Q.eval (fun t ↦ q.eval t) =
        ∑ j : Fin (d + 1), Q.weights j * q.eval (Q.nodes j) := by
      simp [Quadrature.UnitRule.eval_apply]
    have hrev : (∑ j : Fin (d + 1), Q.weights j * q.eval (Q.nodes j)) =
        ∑ j : Fin (d + 1), Q.weights (Fin.rev j) * q.eval (Q.nodes (Fin.rev j)) :=
      (Equiv.sum_comp Fin.revPerm (fun j ↦ Q.weights j * q.eval (Q.nodes j))).symm
    have hneg : (∑ j : Fin (d + 1), Q.weights (Fin.rev j) * q.eval (Q.nodes (Fin.rev j))) =
        -(∑ j : Fin (d + 1), Q.weights j * q.eval (Q.nodes j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw : Q.weights (Fin.rev j) = Q.weights j := closedNewtonCotesRule_weights_rev d j
      have hn : Q.nodes (Fin.rev j) = 1 - Q.nodes j := by
        simp only [Q, Quadrature.closedNewtonCotesRule_nodes]
        exact equidistantUnitNodes_rev hd j
      rw [hw, hn, hq_anti]
      ring
    linarith
  have hq_monic : q.Monic := (Polynomial.monic_X_sub_C (1 / 2 : ℝ)).pow (d + 1)
  have hq_deg : q.natDegree = d + 1 := by
    simp [q, Polynomial.natDegree_pow]
  have hq_coeff : q.coeff (d + 1) = 1 := by
    rw [← hq_deg]; exact hq_monic.leadingCoeff
  rw [Quadrature.UnitRule.isExactOfDegree_iff]
  intro p hp
  let c : ℝ := p.coeff (d + 1)
  let r : ℝ[X] := p - Polynomial.C c * q
  have hr_deg : r.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
    · simp [c, hq_coeff]
    · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt)
      have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg ▸ hgt)
      simp [hp0, hq0]
  have hp_eq : ∀ t : ℝ, p.eval t = c * q.eval t + r.eval t := fun t ↦ by
    simp [r]
  have hr_exact : Q.eval (fun t ↦ r.eval t) = ∫ t in (0 : ℝ)..1, r.eval t :=
    (Quadrature.isExactOfDegree_closedNewtonCotesRule d) r hr_deg
  have hq_intbl : IntervalIntegrable (fun t ↦ c * q.eval t) MeasureTheory.volume 0 1 :=
    (continuous_const.mul q.continuous).intervalIntegrable 0 1
  have hr_intbl : IntervalIntegrable (fun t ↦ r.eval t) MeasureTheory.volume 0 1 :=
    r.continuous.intervalIntegrable 0 1
  calc Q.eval (fun t ↦ p.eval t)
      = Q.eval (fun t ↦ c * q.eval t + r.eval t) := by
          refine Quadrature.UnitRule.eval_congr Q fun j ↦ hp_eq _
    _ = c * Q.eval (fun t ↦ q.eval t) + Q.eval (fun t ↦ r.eval t) := by
          rw [Quadrature.UnitRule.eval_add]
          have hsmul : Q.eval (fun t ↦ c * q.eval t) = c * Q.eval (fun t ↦ q.eval t) := by
            simpa [smul_eq_mul] using Quadrature.UnitRule.eval_smul Q c (fun t ↦ q.eval t)
          rw [hsmul]
    _ = c * (∫ t in (0 : ℝ)..1, q.eval t) + ∫ t in (0 : ℝ)..1, r.eval t := by
          rw [hq_eval, hq_int, hr_exact]
    _ = (∫ t in (0 : ℝ)..1, c * q.eval t) + ∫ t in (0 : ℝ)..1, r.eval t := by
          rw [intervalIntegral.integral_const_mul]
    _ = ∫ t in (0 : ℝ)..1, (c * q.eval t + r.eval t) :=
          (intervalIntegral.integral_add hq_intbl hr_intbl).symm
    _ = ∫ t in (0 : ℝ)..1, p.eval t :=
          intervalIntegral.integral_congr fun t _ ↦ (hp_eq t).symm

/-- For every $d \ge 1$, the $(d + 1)$-point closed Newton--Cotes rule is exact of degree
`closedNewtonCotesOrder d - 1`. -/
theorem isExactOfDegree_closedNewtonCotesOrder_sub_one {d : ℕ} (hd : 1 ≤ d) :
    (Quadrature.closedNewtonCotesRule d).IsExactOfDegree (closedNewtonCotesOrder d - 1) := by
  by_cases he : Even d
  · rw [closedNewtonCotesOrder_of_even he]
    exact isExactOfDegree_succ_closedNewtonCotesRule_of_even hd he
  · rw [closedNewtonCotesOrder_of_not_even he]
    exact Quadrature.isExactOfDegree_closedNewtonCotesRule d

/-! ### 3. Composite closed Newton--Cotes quadrature on $[0, \gamma]$ -/

/-- Composite $(d + 1)$-point closed Newton--Cotes evaluation of a mesh-sampled sequence `g` on
$[0, \gamma]$ partitioned into $N / d$ panels of width $d \cdot \gamma / N$. -/
noncomputable def compositeClosedNewtonCotesEval (d : ℕ) (γ : ℝ) (N : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N / d),
    ((d : ℝ) * meshStep γ N) *
      ∑ l : Fin (d + 1), (Quadrature.closedNewtonCotesRule d).weights l * g (m * d + l.val)

/-- Definitional expansion of `compositeClosedNewtonCotesEval`. -/
theorem compositeClosedNewtonCotesEval_def (d : ℕ) (γ : ℝ) (N : ℕ) :
    compositeClosedNewtonCotesEval d γ N = fun g ↦
      ∑ m ∈ Finset.range (N / d),
        ((d : ℝ) * meshStep γ N) *
          ∑ l : Fin (d + 1), (Quadrature.closedNewtonCotesRule d).weights l * g (m * d + l.val) :=
  by rfl

@[simp, grind =]
theorem compositeClosedNewtonCotesEval_apply (d : ℕ) (γ : ℝ) (N : ℕ) (g : ℕ → ℝ) :
    compositeClosedNewtonCotesEval d γ N g =
      ∑ m ∈ Finset.range (N / d),
        ((d : ℝ) * meshStep γ N) *
          ∑ l : Fin (d + 1), (Quadrature.closedNewtonCotesRule d).weights l * g (m * d + l.val) :=
  by rfl

/-- Composite $(d + 1)$-point closed Newton--Cotes quadrature weight at mesh node index `j`. -/
noncomputable def compositeClosedNewtonCotesWeight (d : ℕ) (γ : ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (N / d), ∑ l : Fin (d + 1),
    if m * d + l.val = j then
      ((d : ℝ) * meshStep γ N) * (Quadrature.closedNewtonCotesRule d).weights l
    else 0

/-- Definitional expansion of `compositeClosedNewtonCotesWeight`. -/
theorem compositeClosedNewtonCotesWeight_def (d : ℕ) (γ : ℝ) (N : ℕ) :
    compositeClosedNewtonCotesWeight d γ N = fun j ↦
      ∑ m ∈ Finset.range (N / d), ∑ l : Fin (d + 1),
        if m * d + l.val = j then
          ((d : ℝ) * meshStep γ N) * (Quadrature.closedNewtonCotesRule d).weights l
        else 0 := by rfl

@[simp, grind =]
theorem compositeClosedNewtonCotesWeight_apply (d : ℕ) (γ : ℝ) (N : ℕ) (j : ℕ) :
    compositeClosedNewtonCotesWeight d γ N j =
      ∑ m ∈ Finset.range (N / d), ∑ l : Fin (d + 1),
        if m * d + l.val = j then
          ((d : ℝ) * meshStep γ N) * (Quadrature.closedNewtonCotesRule d).weights l
        else 0 := by rfl

/-- When $d \mid N$, the composite closed Newton--Cotes panel sum equals the node-weighted sum
$\sum_{j=0}^N w_j g(j)$. -/
theorem compositeClosedNewtonCotesEval_eq_sum_weights {d N : ℕ} (hdN : d ∣ N)
    (γ : ℝ) (g : ℕ → ℝ) :
    compositeClosedNewtonCotesEval d γ N g =
      ∑ j ∈ Finset.range (N + 1), compositeClosedNewtonCotesWeight d γ N j * g j := by
  have hK : N / d * d = N := Nat.div_mul_cancel hdN
  simp only [compositeClosedNewtonCotesEval_apply, compositeClosedNewtonCotesWeight_apply]
  have hrhs :
      (∑ j ∈ Finset.range (N + 1),
        (∑ m ∈ Finset.range (N / d), ∑ l : Fin (d + 1),
          if m * d + l.val = j then
            ((d : ℝ) * meshStep γ N) * (Quadrature.closedNewtonCotesRule d).weights l
          else 0) * g j) =
      ∑ m ∈ Finset.range (N / d), ∑ l : Fin (d + 1),
        ∑ j ∈ Finset.range (N + 1),
          if m * d + l.val = j then
            (((d : ℝ) * meshStep γ N) * (Quadrature.closedNewtonCotesRule d).weights l) * g j
          else 0 := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hm_lt : m < N / d := Finset.mem_range.mp hm
  have hmem : m * d + l.val ∈ Finset.range (N + 1) := by
    rw [Finset.mem_range]
    have hm1 : (m + 1) * d ≤ N / d * d := Nat.mul_le_mul_right d hm_lt
    have hl : l.val ≤ d := Nat.lt_succ_iff.mp l.isLt
    have hmul : m * d + d = (m + 1) * d := by ring
    omega
  rw [Finset.sum_ite_eq (Finset.range (N + 1)) (m * d + l.val)]
  simp only [hmem, ↓reduceIte]
  ring

/-- Composite closed Newton--Cotes weights are non-negative whenever $\gamma \ge 0$ and the base
unit-interval rule has non-negative weights. -/
theorem compositeClosedNewtonCotesWeight_nonneg {d N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l) (j : ℕ) :
    0 ≤ compositeClosedNewtonCotesWeight d γ N j := by
  rw [compositeClosedNewtonCotesWeight_apply]
  refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (meshStep_nonneg hγ N)) (hw l)
  · exact le_rfl

/-- For $N \ge 1$ and $d \mid N$, the composite closed Newton--Cotes weights on $\{0, \ldots, N\}$
sum to $\gamma$. -/
theorem sum_compositeClosedNewtonCotesWeight {d N : ℕ} (hN : 1 ≤ N)
    (hdN : d ∣ N) (γ : ℝ) :
    ∑ j ∈ Finset.range (N + 1), compositeClosedNewtonCotesWeight d γ N j = γ := by
  have heval := compositeClosedNewtonCotesEval_eq_sum_weights hdN γ (fun _ ↦ 1)
  simp only [mul_one] at heval
  rw [← heval, compositeClosedNewtonCotesEval_apply]
  have hw_sum : ∑ l : Fin (d + 1), (Quadrature.closedNewtonCotesRule d).weights l = 1 :=
    (Quadrature.isExactOfDegree_closedNewtonCotesRule d).sum_weights
  simp only [mul_one, hw_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, meshStep_def]
  have hK : ((N / d : ℕ) : ℝ) * (d : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ((N / d : ℕ) : ℝ) * ((d : ℝ) * (γ / (N : ℝ)))
      = (((N / d : ℕ) : ℝ) * (d : ℝ)) * (γ / (N : ℝ)) := by ring
    _ = (N : ℝ) * (γ / (N : ℝ)) := by rw [hK]
    _ = γ := mul_div_cancel₀ γ hN0

/-! ### 4. Proved $O(N^{-\mathrm{order}(d)})$ convergence rate -/

/-- Explicit error constant $(1 + \|w\|_1) \gamma (d \gamma)^{r} / r!$ for the composite
$(d + 1)$-point closed Newton--Cotes rule of convergence order
$r = \mathrm{closedNewtonCotesOrder}(d)$. -/
noncomputable def closedNewtonCotesErrorConst (d : ℕ) (γ : ℝ) : ℝ :=
  (1 + (Quadrature.closedNewtonCotesRule d).weightNorm) * γ *
    ((d : ℝ) * γ) ^ (closedNewtonCotesOrder d) /
    ((closedNewtonCotesOrder d).factorial : ℝ)

/-- Definitional expansion of `closedNewtonCotesErrorConst`. -/
theorem closedNewtonCotesErrorConst_def (d : ℕ) :
    closedNewtonCotesErrorConst d = fun γ ↦
      (1 + (Quadrature.closedNewtonCotesRule d).weightNorm) * γ *
        ((d : ℝ) * γ) ^ (closedNewtonCotesOrder d) /
        ((closedNewtonCotesOrder d).factorial : ℝ) := by rfl

@[simp, grind =]
theorem closedNewtonCotesErrorConst_apply (d : ℕ) (γ : ℝ) :
    closedNewtonCotesErrorConst d γ =
      (1 + (Quadrature.closedNewtonCotesRule d).weightNorm) * γ *
        ((d : ℝ) * γ) ^ (closedNewtonCotesOrder d) /
        ((closedNewtonCotesOrder d).factorial : ℝ) := by rfl

/-- For $d \ge 1$ and $\gamma > 0$, the composite closed Newton--Cotes error constant is strictly
positive. -/
theorem closedNewtonCotesErrorConst_pos {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    0 < closedNewtonCotesErrorConst d γ := by
  rw [closedNewtonCotesErrorConst_apply]
  have hw : 0 ≤ (Quadrature.closedNewtonCotesRule d).weightNorm :=
    Quadrature.UnitRule.weightNorm_nonneg _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < ((closedNewtonCotesOrder d).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- **Proved convergence rate for general composite closed Newton--Cotes quadrature**: for any
degree $d \ge 1$, mesh size $N \ge 1$ divisible by $d$, $\gamma > 0$, and $g \in C^{r}([0, \gamma])$
where $r = \mathrm{closedNewtonCotesOrder}(d)$ ($d + 2$ for even $d$, $d + 1$ for odd $d$),
$$\left|\int_0^\gamma g(x)\,dx - Q_{d,N}(g)\right| \le C_{d,\gamma} M N^{-r}$$
whenever $|g^{(r)}(x)| \le M$ on $[0, \gamma]$. -/
theorem abs_integral_sub_compositeClosedNewtonCotesEval_le {d N : ℕ} (hd : 1 ≤ d)
    (hN : 1 ≤ N) (hdN : d ∣ N) {γ M : ℝ} (hγ : 0 < γ) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (closedNewtonCotesOrder d) g (Set.Icc 0 γ))
    (hM : ∀ x ∈ Set.Icc 0 γ,
      |iteratedDerivWithin (closedNewtonCotesOrder d) g (Set.Icc 0 γ) x| ≤ M) :
    |(∫ x in (0 : ℝ)..γ, g x) - compositeClosedNewtonCotesEval d γ N (sampleOnMesh g γ N)| ≤
      closedNewtonCotesErrorConst d γ * M / (N : ℝ) ^ (closedNewtonCotesOrder d) := by
  let Q := Quadrature.closedNewtonCotesRule d
  let r : ℕ := closedNewtonCotesOrder d
  let p : ℕ := r - 1
  have hr_ge : 2 ≤ r := two_le_closedNewtonCotesOrder hd
  have hp1 : p + 1 = r := by omega
  have hp1_wt : ((p : WithTop ℕ∞) + 1) = (r : WithTop ℕ∞) := by exact_mod_cast hp1
  have hp2 : p + 2 = r + 1 := by omega
  let K : ℕ := N / d
  let dt : ℝ := (d : ℝ) * meshStep γ N
  have hKd : K * d = N := Nat.div_mul_cancel hdN
  have hKdR : (K : ℝ) * (d : ℝ) = (N : ℝ) := by exact_mod_cast hKd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdt_pos : 0 < dt := mul_pos hd_pos (meshStep_pos hγ (by omega))
  have hKdt : (K : ℝ) * dt = γ := by
    calc (K : ℝ) * dt
        = ((K : ℝ) * (d : ℝ)) * (γ / (N : ℝ)) := by simp only [dt, meshStep_def]; ring
      _ = (N : ℝ) * (γ / (N : ℝ)) := by rw [hKdR]
      _ = γ := mul_div_cancel₀ γ hN_pos.ne'
  let t₀ : ℕ → ℝ := fun m ↦ (m : ℝ) * dt
  have ht₀_zero : t₀ 0 = 0 := by simp [t₀]
  have ht₀_K : t₀ K = γ := hKdt
  have ht₀_succ : ∀ m, t₀ (m + 1) = t₀ m + dt := fun m ↦ by
    simp only [t₀, Nat.cast_add, Nat.cast_one]; ring
  have hsub_panel : ∀ m < K, Set.Icc (t₀ m) (t₀ m + dt) ⊆ Set.Icc 0 γ := by
    intro m hm x hx
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ t₀ m := mul_nonneg (Nat.cast_nonneg m) hdt_pos.le
      linarith [hx.1]
    · have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm
      have htop : t₀ m + dt ≤ γ := by
        rw [← ht₀_succ, ← hKdt]
        exact mul_le_mul_of_nonneg_right hm1 hdt_pos.le
      linarith [hx.2]
  have hint_split :
      (∫ x in (0 : ℝ)..γ, g x) =
        ∑ m ∈ Finset.range K, ∫ x in t₀ m..(t₀ m + dt), g x := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := g) (a := t₀) (n := K)
      (fun m hm ↦ by
        rw [ht₀_succ]
        exact (hg.continuousOn.mono (hsub_panel m hm)).intervalIntegrable_of_Icc
          (by linarith [hdt_pos]))
    rw [ht₀_zero, ht₀_K] at hadj
    rw [← hadj]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [ht₀_succ]
  have hquad_split :
      compositeClosedNewtonCotesEval d γ N (sampleOnMesh g γ N) =
        ∑ m ∈ Finset.range K, Q.evalInterval (t₀ m) dt g := by
    rw [compositeClosedNewtonCotesEval_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Quadrature.UnitRule.evalInterval_apply]
    simp only [smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    rw [sampleOnMesh_apply]
    congr 1
    have hd0 : d ≠ 0 := by omega
    have hnode : t₀ m + dt * Q.nodes l = meshNode γ N (m * d + l.val) := by
      simp only [Q, Quadrature.closedNewtonCotesRule_nodes, Quadrature.equidistantUnitNodes_apply,
        hd0, ↓reduceIte, t₀, dt, meshNode_def, Nat.cast_add, Nat.cast_mul]
      field_simp [hd_pos.ne']
    rw [hnode]
  have hQ_mem : Q.IsInUnitInterval := Quadrature.isInUnitInterval_closedNewtonCotesRule d
  have hQ_deg : Q.IsExactOfDegree p := isExactOfDegree_closedNewtonCotesOrder_sub_one hd
  have hpanel_bound : ∀ m ∈ Finset.range K,
      |(∫ x in t₀ m..(t₀ m + dt), g x) - Q.evalInterval (t₀ m) dt g| ≤
        (1 + Q.weightNorm) * M / (r.factorial : ℝ) * dt ^ (r + 1) := by
    intro m hm
    have hmK : m < K := Finset.mem_range.mp hm
    have hsub := hsub_panel m hmK
    have hg_p_full : ContDiffOn ℝ (p + 1) g (Set.Icc 0 γ) := by
      rw [hp1_wt]; exact hg
    have hg_p : ContDiffOn ℝ (p + 1) g (Set.Icc (t₀ m) (t₀ m + dt)) :=
      hg_p_full.mono hsub
    have hB : ∀ s ∈ Set.Icc (t₀ m) (t₀ m + dt),
        ‖iteratedDerivWithin (p + 1) g (Set.Icc (t₀ m) (t₀ m + dt)) s‖ ≤ M := by
      intro s hs
      have hderiv_eq :
          iteratedDerivWithin (p + 1) g (Set.Icc (t₀ m) (t₀ m + dt)) s =
            iteratedDerivWithin (p + 1) g (Set.Icc 0 γ) s :=
        congrArg (fun u ↦ u (fun _ ↦ 1))
          (iteratedFDerivWithin_subset (n := p + 1) hsub (uniqueDiffOn_Icc (by linarith))
            (uniqueDiffOn_Icc hγ) (by rw [hp1]; exact hg) hs)
      rw [hderiv_eq, Real.norm_eq_abs, hp1]
      exact hM s (hsub hs)
    have hbound := Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
      hQ_mem hQ_deg hdt_pos hg_p hB
    rw [Real.norm_eq_abs, hp1, hp2] at hbound
    exact hbound
  have hsum_le :
      |(∫ x in (0 : ℝ)..γ, g x) - compositeClosedNewtonCotesEval d γ N (sampleOnMesh g γ N)| ≤
        (K : ℝ) * ((1 + Q.weightNorm) * M / (r.factorial : ℝ) * dt ^ (r + 1)) := by
    rw [hint_split, hquad_split, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.range K, ((∫ x in t₀ m..(t₀ m + dt), g x) - Q.evalInterval (t₀ m) dt g)|
        ≤ ∑ m ∈ Finset.range K,
            |(∫ x in t₀ m..(t₀ m + dt), g x) - Q.evalInterval (t₀ m) dt g| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range K,
            ((1 + Q.weightNorm) * M / (r.factorial : ℝ) * dt ^ (r + 1)) :=
          Finset.sum_le_sum hpanel_bound
      _ = (K : ℝ) * ((1 + Q.weightNorm) * M / (r.factorial : ℝ) * dt ^ (r + 1)) := by
          simp
  refine hsum_le.trans_eq ?_
  have hdt_pow : dt ^ (r + 1) = dt * (((d : ℝ) * γ) ^ r / (N : ℝ) ^ r) := by
    rw [pow_succ']
    congr 1
    simp only [dt, meshStep_def]
    rw [mul_div_assoc', div_pow]
  rw [hdt_pow, closedNewtonCotesErrorConst_apply]
  calc (K : ℝ) * ((1 + Q.weightNorm) * M / (r.factorial : ℝ) *
          (dt * (((d : ℝ) * γ) ^ r / (N : ℝ) ^ r)))
      = ((1 + Q.weightNorm) * ((K : ℝ) * dt) * ((d : ℝ) * γ) ^ r / (r.factorial : ℝ)) *
          M / (N : ℝ) ^ r := by ring
    _ = ((1 + Q.weightNorm) * γ * ((d : ℝ) * γ) ^ r / (r.factorial : ℝ)) *
          M / (N : ℝ) ^ r := by rw [hKdt]

/-! ### 5. Exact identifications for Table 4 rules ($d = 1, 2, 4$) -/

/-- Explicit evaluation of the `3`-point closed Newton--Cotes (Simpson's) rule on $[0, 1]$:
nodes `![0, 1/2, 1]` and weights `![1/6, 2/3, 1/6]`. -/
theorem closedNewtonCotesRule_two :
    Quadrature.closedNewtonCotesRule 2 =
      ⟨![(0 : ℝ), 1 / 2, 1], ![(1 / 6 : ℝ), 2 / 3, 1 / 6]⟩ := by
  have hnodes : Quadrature.equidistantUnitNodes 2 = ![(0 : ℝ), 1 / 2, 1] := by
    ext j; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]
  let S : Quadrature.UnitRule 3 :=
    ⟨Quadrature.equidistantUnitNodes 2, ![(1 / 6 : ℝ), 2 / 3, 1 / 6]⟩
  have hS_exact : S.IsExactOfDegree 2 :=
    Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl <;>
        simp [S, hnodes, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three] <;> norm_num
  have hEq : S = Quadrature.closedNewtonCotesRule 2 :=
    Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
      (Quadrature.injective_equidistantUnitNodes 2) hS_exact
  exact hEq.symm.trans (Quadrature.UnitRule.ext hnodes rfl)

/-- Explicit evaluation of the `5`-point closed Newton--Cotes (Boole's) rule on $[0, 1]$:
nodes `![0, 1/4, 1/2, 3/4, 1]` and weights `![7/90, 32/90, 12/90, 32/90, 7/90]`. -/
theorem closedNewtonCotesRule_four :
    Quadrature.closedNewtonCotesRule 4 =
      ⟨![(0 : ℝ), 1 / 4, 1 / 2, 3 / 4, 1],
        ![(7 / 90 : ℝ), 32 / 90, 12 / 90, 32 / 90, 7 / 90]⟩ := by
  have hnodes : Quadrature.equidistantUnitNodes 4 = ![(0 : ℝ), 1 / 4, 1 / 2, 3 / 4, 1] := by
    ext j; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]; norm_num
  let B : Quadrature.UnitRule 5 :=
    ⟨Quadrature.equidistantUnitNodes 4, ![(7 / 90 : ℝ), 32 / 90, 12 / 90, 32 / 90, 7 / 90]⟩
  have hB_exact : B.IsExactOfDegree 4 :=
    Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl <;>
        simp [B, hnodes, Quadrature.UnitRule.eval_apply, Fin.sum_univ_five] <;> norm_num
  have hEq : B = Quadrature.closedNewtonCotesRule 4 :=
    Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
      (Quadrature.injective_equidistantUnitNodes 4) hB_exact
  exact hEq.symm.trans (Quadrature.UnitRule.ext hnodes rfl)

/-- Simpson's rule (`closedNewtonCotesRule 2`) has strictly positive weights. -/
theorem isPositive_closedNewtonCotesRule_two :
    (Quadrature.closedNewtonCotesRule 2).IsPositive := by
  rw [closedNewtonCotesRule_two, Quadrature.UnitRule.isPositive_iff]
  intro j; fin_cases j <;> norm_num

/-- Boole's rule (`closedNewtonCotesRule 4`) has strictly positive weights. -/
theorem isPositive_closedNewtonCotesRule_four :
    (Quadrature.closedNewtonCotesRule 4).IsPositive := by
  rw [closedNewtonCotesRule_four, Quadrature.UnitRule.isPositive_iff]
  intro j; fin_cases j <;> norm_num

/-- Non-negativity of the trapezoidal unit-rule weights (`d = 1`). -/
theorem closedNewtonCotesRule_weights_nonneg_one (l : Fin 2) :
    0 ≤ (Quadrature.closedNewtonCotesRule 1).weights l :=
  ((Quadrature.UnitRule.isPositive_iff (Q := Quadrature.closedNewtonCotesRule 1)).mp
    Quadrature.isPositive_closedNewtonCotesRule_one l).le

/-- Non-negativity of Simpson's unit-rule weights (`d = 2`). -/
theorem closedNewtonCotesRule_weights_nonneg_two (l : Fin 3) :
    0 ≤ (Quadrature.closedNewtonCotesRule 2).weights l :=
  ((Quadrature.UnitRule.isPositive_iff (Q := Quadrature.closedNewtonCotesRule 2)).mp
    isPositive_closedNewtonCotesRule_two l).le

/-- Non-negativity of Boole's unit-rule weights (`d = 4`). -/
theorem closedNewtonCotesRule_weights_nonneg_four (l : Fin 5) :
    0 ≤ (Quadrature.closedNewtonCotesRule 4).weights l :=
  ((Quadrature.UnitRule.isPositive_iff (Q := Quadrature.closedNewtonCotesRule 4)).mp
    isPositive_closedNewtonCotesRule_four l).le

private theorem sum_range_ite_mul_add_eq {K d l j : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    (∑ m ∈ Finset.range K, if m * d + l = j then c else 0) =
      if l ≤ j ∧ (j - l) % d = 0 ∧ (j - l) / d < K then c else 0 := by
  by_cases h : l ≤ j ∧ (j - l) % d = 0 ∧ (j - l) / d < K
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    rcases h with ⟨hlj, hmod, hlt⟩
    have hdiv_mul : (j - l) / d * d = j - l := by
      have := Nat.div_add_mod (j - l) d
      rw [hmod, add_zero, mul_comm] at this
      exact this
    have hiff : ∀ m ∈ Finset.range K, (m * d + l = j ↔ m = (j - l) / d) := by
      intro m _
      constructor
      · intro hm
        have hmd : m * d = j - l := by omega
        have : m * d = (j - l) / d * d := by rw [hmd, hdiv_mul]
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      · rintro rfl
        rw [hdiv_mul]
        omega
    have hcongr :
        (∑ m ∈ Finset.range K, if m * d + l = j then c else 0) =
          ∑ m ∈ Finset.range K, if m = (j - l) / d then c else 0 :=
      Finset.sum_congr rfl fun m hm ↦ by rw [if_congr (hiff m hm) rfl rfl]
    rw [hcongr, Finset.sum_ite_eq' (Finset.range K) ((j - l) / d)]
    have hmem : (j - l) / d ∈ Finset.range K := Finset.mem_range.mpr hlt
    simp only [hmem, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmK : m < K := Finset.mem_range.mp hm
    have hne : m * d + l ≠ j := by
      intro heq
      apply h
      have hlj : l ≤ j := by omega
      have hmd : j - l = m * d := by omega
      refine ⟨hlj, ?_, ?_⟩
      · rw [hmd]; exact Nat.mul_mod_left m d
      · rw [hmd, Nat.mul_div_cancel m (by omega)]; exact hmK
    simp only [hne, ↓reduceIte]

/-- The $d = 1$ composite closed Newton--Cotes weights coincide identically with `trapezoidWeight`
from Table 4 (Row 1). -/
theorem compositeClosedNewtonCotesWeight_one_eq_trapezoidWeight {γ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (j : ℕ) :
    compositeClosedNewtonCotesWeight 1 γ N j = trapezoidWeight (meshStep γ N) N j := by
  rw [compositeClosedNewtonCotesWeight_apply, Finset.sum_comm, Quadrature.closedNewtonCotesRule_one]
  rw [Fin.sum_univ_two]
  simp only [Nat.div_one, Nat.cast_one, one_mul, Fin.val_zero, Fin.val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [sum_range_ite_mul_add_eq le_rfl, sum_range_ite_mul_add_eq le_rfl]
  set h := meshStep γ N
  change (if 0 ≤ j ∧ (j - 0) % 1 = 0 ∧ (j - 0) / 1 < N then h * (1 / 2) else 0) +
      (if 1 ≤ j ∧ (j - 1) % 1 = 0 ∧ (j - 1) / 1 < N then h * (1 / 2) else 0) =
    if j = 0 ∨ j = N then h / 2 else if j < N then h else 0
  by_cases hj0 : j = 0
  · subst j
    simp [show 0 < N by omega]
    ring
  · by_cases hjN : j = N
    · subst j
      simp [hN, Nat.mod_one, show N - 1 < N by omega]
      ring
    · by_cases hjlt : j < N
      · simp [hj0, hjN, hjlt, Nat.mod_one, show 1 ≤ j by omega, show j - 1 < N by omega]
        ring
      · simp [hj0, hjN, hjlt, show ¬ j - 1 < N by omega]

/-- The $d = 2$ composite closed Newton--Cotes weights coincide identically with `simpsonWeight`
from Table 4 (Row 2) whenever $2 \mid N$. -/
theorem compositeClosedNewtonCotesWeight_two_eq_simpsonWeight {γ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h2 : 2 ∣ N) (j : ℕ) :
    compositeClosedNewtonCotesWeight 2 γ N j = simpsonWeight (meshStep γ N) N j := by
  obtain ⟨K, rfl⟩ := h2
  have hK : 1 ≤ K := by omega
  have hdiv : 2 * K / 2 = K := Nat.mul_div_cancel_left K (by omega)
  rw [compositeClosedNewtonCotesWeight_apply, Finset.sum_comm, closedNewtonCotesRule_two, hdiv]
  rw [Fin.sum_univ_three]
  simp only [Nat.cast_ofNat, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [sum_range_ite_mul_add_eq (by omega), sum_range_ite_mul_add_eq (by omega),
    sum_range_ite_mul_add_eq (by omega)]
  set h := meshStep γ (2 * K)
  change (if 0 ≤ j ∧ (j - 0) % 2 = 0 ∧ (j - 0) / 2 < K then 2 * h * (1 / 6) else 0) +
      (if 1 ≤ j ∧ (j - 1) % 2 = 0 ∧ (j - 1) / 2 < K then 2 * h * (2 / 3) else 0) +
      (if 2 ≤ j ∧ (j - 2) % 2 = 0 ∧ (j - 2) / 2 < K then 2 * h * (1 / 6) else 0) =
    if j = 0 ∨ j = 2 * K then h / 3
    else if j < 2 * K then (if j % 2 = 1 then 4 * h / 3 else 2 * h / 3)
    else 0
  by_cases hj0 : j = 0
  · subst hj0
    simp [show 0 < K by omega]
    ring
  · by_cases hjN : j = 2 * K
    · subst hjN
      have h1 : ¬ (1 ≤ 2 * K ∧ (2 * K - 1) % 2 = 0 ∧ (2 * K - 1) / 2 < K) := by omega
      have h2a : 2 ≤ 2 * K := by omega
      have h2b : (2 * K - 2) % 2 = 0 := by omega
      have h2c : (2 * K - 2) / 2 < K := by omega
      simp [h1, h2a, h2b, h2c]
      ring
    · by_cases hjlt : j < 2 * K
      · rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
        · have h0b : j / 2 < K := by omega
          have h1 : ¬ (1 ≤ j ∧ (j - 1) % 2 = 0 ∧ (j - 1) / 2 < K) := by omega
          have h2a : 2 ≤ j := by omega
          have h2b : (j - 2) % 2 = 0 := by omega
          have h2c : (j - 2) / 2 < K := by omega
          simp [hj0, hjN, hjlt, hmod, h0b, h1, h2a, h2b, h2c]
          ring
        · have h1a : 1 ≤ j := by omega
          have h1b : (j - 1) % 2 = 0 := by omega
          have h1c : (j - 1) / 2 < K := by omega
          have h2 : ¬ (2 ≤ j ∧ (j - 2) % 2 = 0 ∧ (j - 2) / 2 < K) := by omega
          simp [hj0, hjN, hjlt, hmod, h1a, h1b, h1c, h2]
          ring
      · have h0 : ¬ (j % 2 = 0 ∧ j / 2 < K) := by omega
        have h1 : ¬ (1 ≤ j ∧ (j - 1) % 2 = 0 ∧ (j - 1) / 2 < K) := by omega
        have h2 : ¬ (2 ≤ j ∧ (j - 2) % 2 = 0 ∧ (j - 2) / 2 < K) := by omega
        simp [hj0, hjN, hjlt, h0, h1, h2]

/-- The $d = 4$ composite closed Newton--Cotes weights coincide identically with `booleWeight`
from Table 4 (Row 3) whenever $4 \mid N$. -/
theorem compositeClosedNewtonCotesWeight_four_eq_booleWeight {γ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h4 : 4 ∣ N) (j : ℕ) :
    compositeClosedNewtonCotesWeight 4 γ N j = booleWeight (meshStep γ N) N j := by
  obtain ⟨K, rfl⟩ := h4
  have hK : 1 ≤ K := by omega
  have hdiv : 4 * K / 4 = K := Nat.mul_div_cancel_left K (by omega)
  rw [compositeClosedNewtonCotesWeight_apply, Finset.sum_comm, closedNewtonCotesRule_four, hdiv]
  rw [Fin.sum_univ_five]
  set h := meshStep γ (4 * K)
  change (∑ m ∈ Finset.range K, if m * 4 + 0 = j then 4 * h * (7 / 90) else 0) +
      (∑ m ∈ Finset.range K, if m * 4 + 1 = j then 4 * h * (32 / 90) else 0) +
      (∑ m ∈ Finset.range K, if m * 4 + 2 = j then 4 * h * (12 / 90) else 0) +
      (∑ m ∈ Finset.range K, if m * 4 + 3 = j then 4 * h * (32 / 90) else 0) +
      (∑ m ∈ Finset.range K, if m * 4 + 4 = j then 4 * h * (7 / 90) else 0) =
    booleWeight h (4 * K) j
  rw [sum_range_ite_mul_add_eq (by omega), sum_range_ite_mul_add_eq (by omega),
    sum_range_ite_mul_add_eq (by omega), sum_range_ite_mul_add_eq (by omega),
    sum_range_ite_mul_add_eq (by omega)]
  change (if 0 ≤ j ∧ (j - 0) % 4 = 0 ∧ (j - 0) / 4 < K then 4 * h * (7 / 90) else 0) +
      (if 1 ≤ j ∧ (j - 1) % 4 = 0 ∧ (j - 1) / 4 < K then 4 * h * (32 / 90) else 0) +
      (if 2 ≤ j ∧ (j - 2) % 4 = 0 ∧ (j - 2) / 4 < K then 4 * h * (12 / 90) else 0) +
      (if 3 ≤ j ∧ (j - 3) % 4 = 0 ∧ (j - 3) / 4 < K then 4 * h * (32 / 90) else 0) +
      (if 4 ≤ j ∧ (j - 4) % 4 = 0 ∧ (j - 4) / 4 < K then 4 * h * (7 / 90) else 0) =
    if j = 0 ∨ j = 4 * K then 14 * h / 45
    else if j < 4 * K then
      (if j % 2 = 1 then 64 * h / 45 else if j % 4 = 2 then 24 * h / 45 else 28 * h / 45)
    else 0
  by_cases hj0 : j = 0
  · subst hj0
    simp [show 0 < K by omega]
    ring
  · by_cases hjN : j = 4 * K
    · subst hjN
      have h1 : ¬ (1 ≤ 4 * K ∧ (4 * K - 1) % 4 = 0 ∧ (4 * K - 1) / 4 < K) := by omega
      have h2 : ¬ (2 ≤ 4 * K ∧ (4 * K - 2) % 4 = 0 ∧ (4 * K - 2) / 4 < K) := by omega
      have h3 : ¬ (3 ≤ 4 * K ∧ (4 * K - 3) % 4 = 0 ∧ (4 * K - 3) / 4 < K) := by omega
      have h4a : 4 ≤ 4 * K := by omega
      have h4b : (4 * K - 4) % 4 = 0 := by omega
      have h4c : (4 * K - 4) / 4 < K := by omega
      simp [h1, h2, h3, h4a, h4b, h4c]
      ring
    · by_cases hjlt : j < 4 * K
      · have hmod_lt : j % 4 < 4 := Nat.mod_lt j (by omega)
        have hcases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
        rcases hcases with hmod | hmod | hmod | hmod
        · have h0b : j / 4 < K := by omega
          have h1 : ¬ (1 ≤ j ∧ (j - 1) % 4 = 0 ∧ (j - 1) / 4 < K) := by omega
          have h2 : ¬ (2 ≤ j ∧ (j - 2) % 4 = 0 ∧ (j - 2) / 4 < K) := by omega
          have h3 : ¬ (3 ≤ j ∧ (j - 3) % 4 = 0 ∧ (j - 3) / 4 < K) := by omega
          have h4a : 4 ≤ j := by omega
          have h4b : (j - 4) % 4 = 0 := by omega
          have h4c : (j - 4) / 4 < K := by omega
          have hm2 : j % 2 ≠ 1 := by omega
          simp [hj0, hjN, hjlt, hmod, hm2, h0b, h1, h2, h3, h4a, h4b, h4c]
          ring
        · have h0 : ¬ (j % 4 = 0 ∧ j / 4 < K) := by omega
          have h1a : 1 ≤ j := by omega
          have h1b : (j - 1) % 4 = 0 := by omega
          have h1c : (j - 1) / 4 < K := by omega
          have h2 : ¬ (2 ≤ j ∧ (j - 2) % 4 = 0 ∧ (j - 2) / 4 < K) := by omega
          have h3 : ¬ (3 ≤ j ∧ (j - 3) % 4 = 0 ∧ (j - 3) / 4 < K) := by omega
          have h4 : ¬ (4 ≤ j ∧ (j - 4) % 4 = 0 ∧ (j - 4) / 4 < K) := by omega
          have hm2 : j % 2 = 1 := by omega
          simp [hj0, hjN, hjlt, hm2, h0, h1a, h1b, h1c, h2, h3, h4]
          ring
        · have h1 : ¬ (1 ≤ j ∧ (j - 1) % 4 = 0 ∧ (j - 1) / 4 < K) := by omega
          have h2a : 2 ≤ j := by omega
          have h2b : (j - 2) % 4 = 0 := by omega
          have h2c : (j - 2) / 4 < K := by omega
          have h3 : ¬ (3 ≤ j ∧ (j - 3) % 4 = 0 ∧ (j - 3) / 4 < K) := by omega
          have h4 : ¬ (4 ≤ j ∧ (j - 4) % 4 = 0 ∧ (j - 4) / 4 < K) := by omega
          have hm2 : j % 2 ≠ 1 := by omega
          simp [hj0, hjN, hjlt, hmod, hm2, h1, h2a, h2b, h2c, h3, h4]
          ring
        · have h0 : ¬ (j % 4 = 0 ∧ j / 4 < K) := by omega
          have h1 : ¬ (1 ≤ j ∧ (j - 1) % 4 = 0 ∧ (j - 1) / 4 < K) := by omega
          have h2 : ¬ (2 ≤ j ∧ (j - 2) % 4 = 0 ∧ (j - 2) / 4 < K) := by omega
          have h3a : 3 ≤ j := by omega
          have h3b : (j - 3) % 4 = 0 := by omega
          have h3c : (j - 3) / 4 < K := by omega
          have h4 : ¬ (4 ≤ j ∧ (j - 4) % 4 = 0 ∧ (j - 4) / 4 < K) := by omega
          have hm2 : j % 2 = 1 := by omega
          simp [hj0, hjN, hjlt, hm2, h0, h1, h2, h3a, h3b, h3c, h4]
          ring
      · have h0 : ¬ (j % 4 = 0 ∧ j / 4 < K) := by omega
        have h1 : ¬ (1 ≤ j ∧ (j - 1) % 4 = 0 ∧ (j - 1) / 4 < K) := by omega
        have h2 : ¬ (2 ≤ j ∧ (j - 2) % 4 = 0 ∧ (j - 2) / 4 < K) := by omega
        have h3 : ¬ (3 ≤ j ∧ (j - 3) % 4 = 0 ∧ (j - 3) / 4 < K) := by omega
        have h4 : ¬ (4 ≤ j ∧ (j - 4) % 4 = 0 ∧ (j - 4) / 4 < K) := by omega
        simp [hj0, hjN, hjlt, h0, h1, h2, h3, h4]

/-- The $d = 1$ composite closed Newton--Cotes evaluation equals `trapezoidRuleSum` (Table 4,
Row 1). -/
theorem compositeClosedNewtonCotesEval_one_eq_trapezoidRuleSum {γ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (g : ℕ → ℝ) :
    compositeClosedNewtonCotesEval 1 γ N g = trapezoidRuleSum (meshStep γ N) N g := by
  rw [compositeClosedNewtonCotesEval_eq_sum_weights (one_dvd N),
    ← sum_trapezoidWeight_eq_trapezoidRuleSum _ hN]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compositeClosedNewtonCotesWeight_one_eq_trapezoidWeight hN j]

/-- The $d = 2$ composite closed Newton--Cotes evaluation equals `simpsonRuleSum` (Table 4,
Row 2) whenever $2 \mid N$. -/
theorem compositeClosedNewtonCotesEval_two_eq_simpsonRuleSum {γ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h2 : 2 ∣ N) (g : ℕ → ℝ) :
    compositeClosedNewtonCotesEval 2 γ N g = simpsonRuleSum (meshStep γ N) N g := by
  rw [compositeClosedNewtonCotesEval_eq_sum_weights h2,
    ← sum_simpsonWeight_eq_simpsonRuleSum _ hN]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compositeClosedNewtonCotesWeight_two_eq_simpsonWeight hN h2 j]

/-- The $d = 4$ composite closed Newton--Cotes evaluation equals `booleRuleSum` (Table 4,
Row 3) whenever $4 \mid N$. -/
theorem compositeClosedNewtonCotesEval_four_eq_booleRuleSum {γ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h4 : 4 ∣ N) (g : ℕ → ℝ) :
    compositeClosedNewtonCotesEval 4 γ N g = booleRuleSum (meshStep γ N) N g := by
  rw [compositeClosedNewtonCotesEval_eq_sum_weights h4,
    ← sum_booleWeight_eq_booleRuleSum _ hN]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compositeClosedNewtonCotesWeight_four_eq_booleWeight hN h4 j]

/-- Proved $O(N^{-2})$ error bound for the Table 4 composite trapezoidal rule on
$C^2([0, \gamma])$. -/
theorem abs_integral_sub_trapezoidRuleSum_le {N : ℕ} (hN : 1 ≤ N) {γ M : ℝ} (hγ : 0 < γ)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Icc 0 γ))
    (hM : ∀ x ∈ Set.Icc 0 γ, |iteratedDerivWithin 2 g (Set.Icc 0 γ) x| ≤ M) :
    |(∫ x in (0 : ℝ)..γ, g x) - trapezoidRuleSum (meshStep γ N) N (sampleOnMesh g γ N)| ≤
      closedNewtonCotesErrorConst 1 γ * M / (N : ℝ) ^ 2 := by
  rw [← compositeClosedNewtonCotesEval_one_eq_trapezoidRuleSum hN]
  simpa only [closedNewtonCotesOrder_one] using
    abs_integral_sub_compositeClosedNewtonCotesEval_le (d := 1) le_rfl hN (one_dvd N) hγ
      (by rw [closedNewtonCotesOrder_one]; exact_mod_cast hg)
      (by simpa only [closedNewtonCotesOrder_one] using hM)

/-- Proved $O(N^{-4})$ error bound for the Table 4 composite Simpson's rule on $C^4([0, \gamma])$
whenever $2 \mid N$. -/
theorem abs_integral_sub_simpsonRuleSum_le {N : ℕ} (hN : 1 ≤ N) (h2 : 2 ∣ N) {γ M : ℝ}
    (hγ : 0 < γ) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 4 g (Set.Icc 0 γ))
    (hM : ∀ x ∈ Set.Icc 0 γ, |iteratedDerivWithin 4 g (Set.Icc 0 γ) x| ≤ M) :
    |(∫ x in (0 : ℝ)..γ, g x) - simpsonRuleSum (meshStep γ N) N (sampleOnMesh g γ N)| ≤
      closedNewtonCotesErrorConst 2 γ * M / (N : ℝ) ^ 4 := by
  rw [← compositeClosedNewtonCotesEval_two_eq_simpsonRuleSum hN h2]
  simpa only [closedNewtonCotesOrder_two] using
    abs_integral_sub_compositeClosedNewtonCotesEval_le (d := 2) (by omega) hN h2 hγ
      (by rw [closedNewtonCotesOrder_two]; exact_mod_cast hg)
      (by simpa only [closedNewtonCotesOrder_two] using hM)

/-- Proved $O(N^{-6})$ error bound for the Table 4 composite Boole's rule on $C^6([0, \gamma])$
whenever $4 \mid N$. -/
theorem abs_integral_sub_booleRuleSum_le {N : ℕ} (hN : 1 ≤ N) (h4 : 4 ∣ N) {γ M : ℝ}
    (hγ : 0 < γ) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 6 g (Set.Icc 0 γ))
    (hM : ∀ x ∈ Set.Icc 0 γ, |iteratedDerivWithin 6 g (Set.Icc 0 γ) x| ≤ M) :
    |(∫ x in (0 : ℝ)..γ, g x) - booleRuleSum (meshStep γ N) N (sampleOnMesh g γ N)| ≤
      closedNewtonCotesErrorConst 4 γ * M / (N : ℝ) ^ 6 := by
  rw [← compositeClosedNewtonCotesEval_four_eq_booleRuleSum hN h4]
  simpa only [closedNewtonCotesOrder_four] using
    abs_integral_sub_compositeClosedNewtonCotesEval_le (d := 4) (by omega) hN h4 hγ
      (by rw [closedNewtonCotesOrder_four]; exact_mod_cast hg)
      (by simpa only [closedNewtonCotesOrder_four] using hM)

end Papers.arxiv_2405_01465
