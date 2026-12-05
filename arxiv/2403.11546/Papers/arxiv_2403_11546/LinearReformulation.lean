module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Alexander Martin, Sebastian
   Pokutta, Kartikey Sharma, "Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint
   Functions", arXiv:2403.11546, https://arxiv.org/abs/2403.11546, DOI:
   https://doi.org/10.1007/s10898-025-01563-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Mixed-Integer Linear Reformulation of $1$- and $\infty$-Norm-Induced Cuts

This module formalizes Appendix A (`appendix.tex`, lines 3–86) of
*Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint Functions* (`arXiv:2403.11546`),
establishing the mixed-integer linear programming (MIP) reformulations of norm-induced cuts
$\|\mathbf{x} - \mathbf{a}\|_p \ge b$ for $p \in \{1, \infty\}$ over ordered fields ($\mathbb{R}$
and $\mathbb{Q}$, `appendix.tex:6`), their normed specializations on `PiLp 1 (fun _ : Fin n ↦ ℝ)`
and `Fin n → ℝ`, and the compiling disproof and sharp factor-$2$ repair of the diameter big-$M$
claim on `appendix.tex:85`.

## Main declarations

* `IsBinaryVal`, `IsAbsBigMLinearization`, `IsL1CutMIP`, `IsLInfCutMIP`:
  exact big-$M$ mixed-integer linear constraint systems for binary variables, coordinatewise
  absolute-value linearizations, $1$-norm cuts, and $\infty$-norm cuts (`appendix.tex:19–27`,
  `60–73`).
* `IsAbsBigMLinearization.eq_abs`, `exists_isAbsBigMLinearization_iff`:
  unconditional soundness ($y_i = |x_i - a_i|$ and $2|x_i - a_i| \le M$) and exact big-$M$
  feasibility characterization (`appendix.tex:30–50`).
* `IsL1CutMIP.le_sum_abs`, `l1Cut_iff_exists_isL1CutMIP`,
  `norm_sub_piLp_one_ge_iff_exists_isL1CutMIP`,
  `norm_sub_piLp_one_ge_iff_exists_isL1CutMIP_of_diam`:
  unconditional soundness, ordered-field equivalence, and `PiLp 1` normed / diameter-bounded
  equivalences for $p = 1$ (`appendix.tex:13–51`, `85`).
* `IsLInfCutMIP.existsUnique_u_eq_one`, `IsLInfCutMIP.active_index_spec`,
  `IsLInfCutMIP.exists_le_abs`, `lInfCut_iff_exists_isLInfCutMIP`,
  `lInfCut_sup'_iff_exists_isLInfCutMIP`, `norm_sub_pi_ge_iff_exists_isLInfCutMIP`,
  `norm_sub_pi_ge_iff_exists_isLInfCutMIP_of_diam`:
  unique active maximizer structure, unconditional soundness, ordered-field equivalences, and
  `Fin n → ℝ` normed / diameter-bounded equivalences for $p = \infty$ (`appendix.tex:53–85`).
* `unitIntervalBox`, `isCompact_unitIntervalBox`, `diam_unitIntervalBox`,
  `not_exists_isAbsBigMLinearization_unitIntervalBox_of_lt_two`, `l1Cut_diam_counterexample`,
  `lInfCut_diam_counterexample`:
  compact unit-interval counterexample disproving $M = \mathrm{diam}(\Omega)$ (`appendix.tex:85`)
  for both $p = 1$ and $p = \infty$, together with sharpness of the factor $2$.
* `exists_isL1CutMIP_and_isLInfCutMIP_fin_two_rat`:
  non-degenerate two-dimensional rational witness over $\mathbb{Q}$ simultaneously exercising both
  binary branches ($z_0 = 0$, $z_1 = 1$) and unique active-coordinate selection ($u_0 = 0$,
  $u_1 = 1$).

## Source correspondence

* Appendix A (`appendix.tex`):
  * Ordered-field setting over $\mathbb{R}$ or $\mathbb{Q}$ (`line 6`):
    `IsBinaryVal`, `IsAbsBigMLinearization`, `IsL1CutMIP`, `IsLInfCutMIP`,
    `exists_isL1CutMIP_and_isLInfCutMIP_fin_two_rat`.
  * Case $p = 1$ (`lines 13–51`): `IsAbsBigMLinearization.eq_abs`,
    `exists_isAbsBigMLinearization_iff`, `IsL1CutMIP.le_sum_abs`,
    `l1Cut_iff_exists_isL1CutMIP`, `norm_sub_piLp_one_ge_iff_exists_isL1CutMIP`.
  * Case $p = \infty$ (`lines 53–84`): `IsLInfCutMIP.existsUnique_u_eq_one`,
    `IsLInfCutMIP.active_index_spec`, `IsLInfCutMIP.exists_le_abs`,
    `lInfCut_iff_exists_isLInfCutMIP`, `lInfCut_sup'_iff_exists_isLInfCutMIP`,
    `norm_sub_pi_ge_iff_exists_isLInfCutMIP`.
  * Repaired diameter big-$M$ sufficiency (`line 85`):
    `norm_sub_piLp_one_ge_iff_exists_isL1CutMIP_of_diam`,
    `norm_sub_pi_ge_iff_exists_isLInfCutMIP_of_diam`.

## Formalization notes

* **Appendix A diameter big-$M$ bound (`appendix.tex`, line 85)**:
  The paper states that in the big-$M$ MIP reformulations (`lines 19–27` and `60–73`), the constant
  $M > 0$ can always be chosen equal to the diameter $\mathrm{diam}(\Omega)$ of the feasible region
  $\Omega$ (or any upper bound thereof). When $z_i = 0$ (so $y_i = x_i - a_i \ge 0$), the inactive
  constraint $y_i \le -(x_i - a_i) + M(1 - z_i)$ simplifies to $2(x_i - a_i) \le M$, and
  symmetrically when $z_i = 1$ the constraint $y_i \le (x_i - a_i) + M z_i$ simplifies to
  $2(a_i - x_i) \le M$; hence feasibility requires $M \ge 2|x_i - a_i|$ for all $i$. On the compact
  convex feasible set $\Omega = [0, 1] \subseteq \mathbb{R}^1$ (`unitIntervalBox`), where
  $\mathrm{diam}(\Omega) = 1 > 0$ (`diam_unitIntervalBox`, `diam_unitIntervalBox_pos`), taking
  $x = 1 \in \Omega$, $a = 0 \in \Omega$, $b = 1/2$, and $M = \mathrm{diam}(\Omega) = 1$ satisfies
  $\|x - a\|_1 = \|x - a\|_\infty = 1 \ge 1/2$, yet both big-$M$ MIP systems are infeasible
  (`l1Cut_diam_counterexample`, `lInfCut_diam_counterexample`). More generally, no
  $M < 2\,\mathrm{diam}(\Omega)$ suffices
  (`not_exists_isAbsBigMLinearization_unitIntervalBox_of_lt_two`), and the sharp repaired condition
  is $2\,\mathrm{diam}(\Omega) \le M$ (`norm_sub_piLp_one_ge_iff_exists_isL1CutMIP_of_diam`,
  `norm_sub_pi_ge_iff_exists_isLInfCutMIP_of_diam`).
-/

@[expose] public section

namespace Papers.arxiv_2403_11546

/-! ### Big-$M$ Mixed-Integer Linear Constraint Predicates -/

section Defs

/-- Predicate expressing that a scalar $v$ takes a binary value $v \in \{0, 1\}$. -/
def IsBinaryVal {K : Type*} [Zero K] [One K] (v : K) : Prop :=
  v = 0 ∨ v = 1

/-- Explicit equational unfolding of `IsBinaryVal`. -/
theorem isBinaryVal_def {K : Type*} [Zero K] [One K] (v : K) :
    IsBinaryVal v = (v = 0 ∨ v = 1) :=
  rfl

@[simp, grind =]
theorem isBinaryVal_iff {K : Type*} [Zero K] [One K] {v : K} :
    IsBinaryVal v ↔ v = 0 ∨ v = 1 :=
  Iff.rfl

section RingLE

variable {n : ℕ} {K : Type*} [Ring K] [LE K]

/-- Coordinatewise big-$M$ mixed-integer linear encoding of $y_i = |x_i - a_i|$ using continuous
variables $y : \mathrm{Fin}\,n \to K$ and binary variables $z : \mathrm{Fin}\,n \to K$. -/
def IsAbsBigMLinearization (M : K) (x a y z : Fin n → K) : Prop :=
  ∀ i : Fin n,
    IsBinaryVal (z i) ∧
      0 ≤ y i ∧
      (x i - a i) - M * z i ≤ y i ∧
      y i ≤ (x i - a i) + M * z i ∧
      -(x i - a i) - M * (1 - z i) ≤ y i ∧
      y i ≤ -(x i - a i) + M * (1 - z i)

/-- Explicit equational unfolding of `IsAbsBigMLinearization`. -/
theorem isAbsBigMLinearization_def (M : K) (x a y z : Fin n → K) :
    IsAbsBigMLinearization M x a y z =
      ∀ i : Fin n,
        IsBinaryVal (z i) ∧
          0 ≤ y i ∧
          (x i - a i) - M * z i ≤ y i ∧
          y i ≤ (x i - a i) + M * z i ∧
          -(x i - a i) - M * (1 - z i) ≤ y i ∧
          y i ≤ -(x i - a i) + M * (1 - z i) :=
  rfl

@[simp, grind =]
theorem isAbsBigMLinearization_iff {M : K} {x a y z : Fin n → K} :
    IsAbsBigMLinearization M x a y z ↔
      ∀ i : Fin n,
        IsBinaryVal (z i) ∧
          0 ≤ y i ∧
          (x i - a i) - M * z i ≤ y i ∧
          y i ≤ (x i - a i) + M * z i ∧
          -(x i - a i) - M * (1 - z i) ≤ y i ∧
          y i ≤ -(x i - a i) + M * (1 - z i) :=
  Iff.rfl

/-- Big-$M$ mixed-integer linear reformulation of the $1$-norm cut $\sum_i |x_i - a_i| \ge b$ with
auxiliary variables $y, z : \mathrm{Fin}\,n \to K$. -/
def IsL1CutMIP (M b : K) (x a y z : Fin n → K) : Prop :=
  b ≤ ∑ i, y i ∧ IsAbsBigMLinearization M x a y z

/-- Explicit equational unfolding of `IsL1CutMIP`. -/
theorem isL1CutMIP_def (M b : K) (x a y z : Fin n → K) :
    IsL1CutMIP M b x a y z = (b ≤ ∑ i, y i ∧ IsAbsBigMLinearization M x a y z) :=
  rfl

@[simp, grind =]
theorem isL1CutMIP_iff {M b : K} {x a y z : Fin n → K} :
    IsL1CutMIP M b x a y z ↔ b ≤ ∑ i, y i ∧ IsAbsBigMLinearization M x a y z :=
  Iff.rfl

/-- Big-$M$ mixed-integer linear reformulation of the $\infty$-norm cut $\max_i |x_i - a_i| \ge b$
with auxiliary continuous variables $w, y : \mathrm{Fin}\,n \to K$ and binary variables
$z, u : \mathrm{Fin}\,n \to K$. -/
def IsLInfCutMIP (M b : K) (x a w y z u : Fin n → K) : Prop :=
  b ≤ ∑ i, w i ∧
    (∀ i, w i ≤ y i + M * (1 - u i)) ∧
    (∀ i, 0 ≤ w i ∧ w i ≤ M * u i) ∧
    ∑ i, u i = 1 ∧
    (∀ i, y i ≤ ∑ j, w j) ∧
    (∀ i, IsBinaryVal (u i)) ∧
    IsAbsBigMLinearization M x a y z

/-- Explicit equational unfolding of `IsLInfCutMIP`. -/
theorem isLInfCutMIP_def (M b : K) (x a w y z u : Fin n → K) :
    IsLInfCutMIP M b x a w y z u =
      (b ≤ ∑ i, w i ∧
        (∀ i, w i ≤ y i + M * (1 - u i)) ∧
        (∀ i, 0 ≤ w i ∧ w i ≤ M * u i) ∧
        ∑ i, u i = 1 ∧
        (∀ i, y i ≤ ∑ j, w j) ∧
        (∀ i, IsBinaryVal (u i)) ∧
        IsAbsBigMLinearization M x a y z) :=
  rfl

@[simp, grind =]
theorem isLInfCutMIP_iff {M b : K} {x a w y z u : Fin n → K} :
    IsLInfCutMIP M b x a w y z u ↔
      b ≤ ∑ i, w i ∧
        (∀ i, w i ≤ y i + M * (1 - u i)) ∧
        (∀ i, 0 ≤ w i ∧ w i ≤ M * u i) ∧
        ∑ i, u i = 1 ∧
        (∀ i, y i ≤ ∑ j, w j) ∧
        (∀ i, IsBinaryVal (u i)) ∧
        IsAbsBigMLinearization M x a y z :=
  Iff.rfl

end RingLE

end Defs

/-! ### Ordered-Field Soundness and Exact Big-$M$ Characterization -/

section OrderedField

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Any solution $(y, z)$ to `IsAbsBigMLinearization M x a y z` over a linearly ordered field
forces $y_i = |x_i - a_i|$ and $2|x_i - a_i| \le M$ at every coordinate $i$. -/
theorem IsAbsBigMLinearization.eq_abs {M : K} {x a y z : Fin n → K}
    (h : IsAbsBigMLinearization M x a y z) :
    (∀ i, y i = |x i - a i|) ∧ ∀ i, 2 * |x i - a i| ≤ M := by
  have hcoord : ∀ i, y i = |x i - a i| ∧ 2 * |x i - a i| ≤ M := by
    intro i
    rcases h i with ⟨hz, hy0, h1, h2, h3, h4⟩
    rcases hz with hz0 | hz1
    · rw [hz0] at h1 h2 h4
      have hy : y i = x i - a i := by linarith
      have hd0 : 0 ≤ x i - a i := by linarith
      rw [abs_of_nonneg hd0]
      exact ⟨hy, by linarith⟩
    · rw [hz1] at h2 h3 h4
      have hy : y i = -(x i - a i) := by linarith
      have hd0 : x i - a i ≤ 0 := by linarith
      rw [abs_of_nonpos hd0]
      exact ⟨hy, by linarith⟩
  exact ⟨fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2⟩

/-- Over a linearly ordered field, auxiliary variables $(y, z)$ satisfying
`IsAbsBigMLinearization M x a y z` exist if and only if $2|x_i - a_i| \le M$ for every $i$. -/
theorem exists_isAbsBigMLinearization_iff {M : K} {x a : Fin n → K} :
    (∃ y z, IsAbsBigMLinearization M x a y z) ↔ ∀ i, 2 * |x i - a i| ≤ M := by
  constructor
  · rintro ⟨y, z, h⟩
    exact h.eq_abs.2
  · intro hM
    refine ⟨fun i ↦ |x i - a i|, fun i ↦ if x i - a i < 0 then 1 else 0, fun i ↦ ?_⟩
    have hi : 2 * |x i - a i| ≤ M := hM i
    by_cases hneg : x i - a i < 0
    · rw [abs_of_neg hneg] at hi
      simp only [hneg, ↓reduceIte, abs_of_neg hneg]
      exact ⟨Or.inr rfl, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · have hnonneg : 0 ≤ x i - a i := le_of_not_gt hneg
      rw [abs_of_nonneg hnonneg] at hi
      simp only [hneg, ↓reduceIte, abs_of_nonneg hnonneg]
      exact ⟨Or.inl rfl, hnonneg, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Case $p = 1$: $1$-Norm Cut Reformulation -/

/-- Any feasible assignment $(y, z)$ of `IsL1CutMIP M b x a y z` unconditionally implies the
$1$-norm cut $b \le \sum_i |x_i - a_i|$ for arbitrary $M$. -/
theorem IsL1CutMIP.le_sum_abs {M b : K} {x a y z : Fin n → K} (h : IsL1CutMIP M b x a y z) :
    b ≤ ∑ i, |x i - a i| := by
  have hy : ∀ i, y i = |x i - a i| := h.2.eq_abs.1
  calc
    b ≤ ∑ i, y i := h.1
    _ = ∑ i, |x i - a i| := Finset.sum_congr rfl fun i _ ↦ hy i

/-- When $2|x_i - a_i| \le M$ for all $i$, the $1$-norm cut $b \le \sum_i |x_i - a_i|$ holds if and
only if there exist auxiliary variables $(y, z)$ satisfying `IsL1CutMIP M b x a y z`. -/
theorem l1Cut_iff_exists_isL1CutMIP {M b : K} {x a : Fin n → K}
    (hM : ∀ i, 2 * |x i - a i| ≤ M) :
    b ≤ ∑ i, |x i - a i| ↔ ∃ y z, IsL1CutMIP M b x a y z := by
  constructor
  · intro hb
    obtain ⟨y, z, hyz⟩ := exists_isAbsBigMLinearization_iff.mpr hM
    have hy : ∑ i, y i = ∑ i, |x i - a i| := Finset.sum_congr rfl fun i _ ↦ hyz.eq_abs.1 i
    exact ⟨y, z, hb.trans_eq hy.symm, hyz⟩
  · rintro ⟨y, z, hyz⟩
    exact hyz.le_sum_abs

/-! ### Case $p = \infty$: $\infty$-Norm Cut Reformulation -/

private lemma IsBinaryVal.nonneg {v : K} (hv : IsBinaryVal v) : 0 ≤ v := by
  rcases hv with rfl | rfl
  · exact le_rfl
  · exact zero_le_one

/-- In `IsLInfCutMIP M b x a w y z u`, the binary sum constraint $\sum_i u_i = 1$ with
$u_i \in \{0, 1\}$ forces a unique active coordinate $i^*$ with $u_{i^*} = 1$. -/
theorem IsLInfCutMIP.existsUnique_u_eq_one {M b : K} {x a w y z u : Fin n → K}
    (h : IsLInfCutMIP M b x a w y z u) :
    ∃! iStar : Fin n, u iStar = 1 := by
  rcases h with ⟨_, _, _, hsum, _, hubin, _⟩
  have hex : ∃ iStar : Fin n, u iStar = 1 := by
    by_contra! hnot
    have hzero : ∀ i : Fin n, u i = 0 := fun i ↦
      (hubin i).resolve_right (hnot i)
    have hsum0 : ∑ i, u i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
    exact zero_ne_one (hsum0.symm.trans hsum)
  rcases hex with ⟨iStar, hiStar⟩
  refine ⟨iStar, hiStar, fun j hj ↦ ?_⟩
  by_contra hne
  have hsub : u j + u iStar ≤ ∑ i, u i := by
    have hpair : ({j, iStar} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    calc
      u j + u iStar = ∑ i ∈ ({j, iStar} : Finset (Fin n)), u i :=
        (Finset.sum_pair hne).symm
      _ ≤ ∑ i, u i := Finset.sum_le_sum_of_subset_of_nonneg hpair fun i _ _ ↦ (hubin i).nonneg
  linarith

/-- If $u_{i^*} = 1$ in `IsLInfCutMIP M b x a w y z u`, then $u_i = 0$ for every $i \ne i^*$. -/
theorem IsLInfCutMIP.u_eq_zero_of_ne {M b : K} {x a w y z u : Fin n → K}
    (h : IsLInfCutMIP M b x a w y z u) {iStar i : Fin n}
    (hu : u iStar = 1) (hne : i ≠ iStar) :
    u i = 0 := by
  obtain ⟨j, _, hjuniq⟩ := h.existsUnique_u_eq_one
  have hiStar : iStar = j := hjuniq iStar hu
  rcases h.2.2.2.2.2.1 i with hi0 | hi1
  · exact hi0
  · exact False.elim (hne ((hjuniq i hi1).trans hiStar.symm))

/-- If $u_{i^*} = 1$ in `IsLInfCutMIP M b x a w y z u`, then $w_i = 0$ for every $i \ne i^*$. -/
theorem IsLInfCutMIP.w_eq_zero_of_ne {M b : K} {x a w y z u : Fin n → K}
    (h : IsLInfCutMIP M b x a w y z u) {iStar i : Fin n}
    (hu : u iStar = 1) (hne : i ≠ iStar) :
    w i = 0 := by
  have hui : u i = 0 := h.u_eq_zero_of_ne hu hne
  have hw := h.2.2.1 i
  rw [hui, mul_zero] at hw
  exact le_antisymm hw.2 hw.1

/-- Complete structural characterization of the active index in `IsLInfCutMIP M b x a w y z u`:
there exists a unique coordinate $i^*$ with $u_{i^*} = 1$, all other coordinates satisfy
$u_i = w_i = 0$, and $w_{i^*} = y_{i^*} = |x_{i^*} - a_{i^*}| = \max_i |x_i - a_i|$. -/
theorem IsLInfCutMIP.active_index_spec {M b : K} {x a w y z u : Fin n → K}
    (h : IsLInfCutMIP M b x a w y z u) :
    ∃! iStar : Fin n,
      u iStar = 1 ∧
        (∀ i, i ≠ iStar → u i = 0 ∧ w i = 0) ∧
        w iStar = y iStar ∧
        y iStar = |x iStar - a iStar| ∧
        ∀ i, |x i - a i| ≤ |x iStar - a iStar| := by
  obtain ⟨iStar, hu1, huniq⟩ := h.existsUnique_u_eq_one
  have hoff : ∀ i, i ≠ iStar → u i = 0 ∧ w i = 0 := fun i hne ↦
    ⟨h.u_eq_zero_of_ne hu1 hne, h.w_eq_zero_of_ne hu1 hne⟩
  have hsum_w : ∑ j, w j = w iStar :=
    Finset.sum_eq_single iStar (fun j _ hj ↦ (hoff j hj).2) fun hmem ↦
      False.elim (hmem (Finset.mem_univ iStar))
  have hw_le_y : w iStar ≤ y iStar := by
    have hwi := h.2.1 iStar
    rw [hu1, sub_self, mul_zero, add_zero] at hwi
    exact hwi
  have hy_le_w : ∀ i, y i ≤ w iStar := fun i ↦ (h.2.2.2.2.1 i).trans_eq hsum_w
  have hwy : w iStar = y iStar := le_antisymm hw_le_y (hy_le_w iStar)
  have hy_abs : ∀ i, y i = |x i - a i| := h.2.2.2.2.2.2.eq_abs.1
  have hmax : ∀ i, |x i - a i| ≤ |x iStar - a iStar| := fun i ↦ by
    calc
      |x i - a i| = y i := (hy_abs i).symm
      _ ≤ w iStar := hy_le_w i
      _ = y iStar := hwy
      _ = |x iStar - a iStar| := hy_abs iStar
  exact ⟨iStar, ⟨hu1, hoff, hwy, hy_abs iStar, hmax⟩, fun j hj ↦ huniq j hj.1⟩

/-- Any feasible assignment $(w, y, z, u)$ of `IsLInfCutMIP M b x a w y z u` unconditionally
implies $\exists i,\; b \le |x_i - a_i|$ for arbitrary $M$. -/
theorem IsLInfCutMIP.exists_le_abs {M b : K} {x a w y z u : Fin n → K}
    (h : IsLInfCutMIP M b x a w y z u) :
    ∃ i : Fin n, b ≤ |x i - a i| := by
  obtain ⟨iStar, ⟨_, hoff, hwy, hyabs, _⟩, _⟩ := h.active_index_spec
  have hsum_w : ∑ i, w i = w iStar :=
    Finset.sum_eq_single iStar (fun j _ hj ↦ (hoff j hj).2) fun hmem ↦
      False.elim (hmem (Finset.mem_univ iStar))
  refine ⟨iStar, ?_⟩
  calc
    b ≤ ∑ i, w i := h.1
    _ = w iStar := hsum_w
    _ = y iStar := hwy
    _ = |x iStar - a iStar| := hyabs

/-- When $2|x_i - a_i| \le M$ for all $i$, there exists a coordinate $i$ with $b \le |x_i - a_i|$
if and only if there exist $(w, y, z, u)$ satisfying `IsLInfCutMIP M b x a w y z u`. -/
theorem lInfCut_iff_exists_isLInfCutMIP {M b : K} {x a : Fin n → K}
    (hM : ∀ i, 2 * |x i - a i| ≤ M) :
    (∃ i : Fin n, b ≤ |x i - a i|) ↔ ∃ w y z u, IsLInfCutMIP M b x a w y z u := by
  constructor
  · rintro ⟨i₀, hi₀⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨iStar, _, hiStar_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ |x i - a i|) hne
    obtain ⟨y, z, hyz⟩ := exists_isAbsBigMLinearization_iff.mpr hM
    have hy_abs : ∀ i, y i = |x i - a i| := hyz.eq_abs.1
    let u : Fin n → K := fun i ↦ if i = iStar then 1 else 0
    let w : Fin n → K := fun i ↦ if i = iStar then |x iStar - a iStar| else 0
    have hsum_u : ∑ i, u i = 1 := by
      simp [u]
    have hsum_w : ∑ i, w i = |x iStar - a iStar| := by
      simp [w]
    refine ⟨w, y, z, u, ?_, ?_, ?_, hsum_u, ?_, ?_, hyz⟩
    · exact hsum_w.symm ▸ hi₀.trans (hiStar_max i₀ (Finset.mem_univ i₀))
    · intro i
      by_cases hi : i = iStar
      · subst hi
        simp [u, w, hy_abs i]
      · have hMi : 0 ≤ M := by
          have h1 := hM i
          have h2 := abs_nonneg (x i - a i)
          linarith
        simp only [u, w, hi, ↓reduceIte, sub_zero, mul_one, hy_abs i]
        have h2 := abs_nonneg (x i - a i)
        linarith
    · intro i
      by_cases hi : i = iStar
      · subst hi
        have h1 := hM i
        have h2 := abs_nonneg (x i - a i)
        simp only [u, w, ↓reduceIte, mul_one]
        exact ⟨h2, by linarith⟩
      · simp [u, w, hi]
    · intro i
      rw [hsum_w, hy_abs i]
      exact hiStar_max i (Finset.mem_univ i)
    · intro i
      by_cases hi : i = iStar <;> simp [u, hi, IsBinaryVal]
  · rintro ⟨w, y, z, u, h⟩
    exact h.exists_le_abs

/-- On a nonempty finite index set `Fin n`, when $2|x_i - a_i| \le M$ for all $i$, the
$\infty$-norm cut $b \le \max_i |x_i - a_i|$ holds if and only if there exist $(w, y, z, u)$
satisfying `IsLInfCutMIP M b x a w y z u`. -/
theorem lInfCut_sup'_iff_exists_isLInfCutMIP [Nonempty (Fin n)] {M b : K} {x a : Fin n → K}
    (hM : ∀ i, 2 * |x i - a i| ≤ M) :
    b ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - a i|) ↔
      ∃ w y z u, IsLInfCutMIP M b x a w y z u := by
  rw [Finset.le_sup'_iff]
  simp only [Finset.mem_univ, true_and]
  exact lInfCut_iff_exists_isLInfCutMIP hM

end OrderedField

/-! ### Normed $\mathbb{R}^n$ Specializations (`PiLp 1` and `Fin n → ℝ`) -/

section RealNormed

/-- On `PiLp 1 (fun _ : Fin n ↦ ℝ)`, when $2|x_i - a_i| \le M$ for all $i$, the $1$-norm cut
$b \le \|x - a\|_1$ holds if and only if there exist $(y, z)$ satisfying
`IsL1CutMIP M b x.ofLp a.ofLp y z`. -/
theorem norm_sub_piLp_one_ge_iff_exists_isL1CutMIP {n : ℕ} {M b : ℝ}
    {x a : PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hM : ∀ i, 2 * |x.ofLp i - a.ofLp i| ≤ M) :
    b ≤ ‖x - a‖ ↔ ∃ y z, IsL1CutMIP M b x.ofLp a.ofLp y z := by
  rw [PiLp.norm_eq_of_L1]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using l1Cut_iff_exists_isL1CutMIP hM

/-- Bounded-region big-$M$ sufficiency for $1$-norm cuts on `PiLp 1 (fun _ : Fin n ↦ ℝ)`: for any
bounded subset $\Omega$, points $x, a \in \Omega$, and $M \ge 2\,\mathrm{diam}(\Omega)$, the cut
$b \le \|x - a\|_1$ holds if and only if there exist $(y, z)$ satisfying
`IsL1CutMIP M b x.ofLp a.ofLp y z`. -/
theorem norm_sub_piLp_one_ge_iff_exists_isL1CutMIP_of_diam {n : ℕ}
    {Ω : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} {M b : ℝ}
    {x a : PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hΩ : Bornology.IsBounded Ω) (hx : x ∈ Ω) (ha : a ∈ Ω)
    (hM : 2 * Metric.diam Ω ≤ M) :
    b ≤ ‖x - a‖ ↔ ∃ y z, IsL1CutMIP M b x.ofLp a.ofLp y z := by
  refine norm_sub_piLp_one_ge_iff_exists_isL1CutMIP fun i ↦ ?_
  have hcoord : |x.ofLp i - a.ofLp i| ≤ ‖x - a‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - a) i
  have hdist : ‖x - a‖ ≤ Metric.diam Ω := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΩ hx ha
  linarith

/-- On `Fin n → ℝ` (`p = \infty`) with `Nonempty (Fin n)`, when $2\|x - a\|_\infty \le M$, the
$\infty$-norm cut $b \le \|x - a\|_\infty$ holds if and only if there exist $(w, y, z, u)$
satisfying `IsLInfCutMIP M b x a w y z u`. -/
theorem norm_sub_pi_ge_iff_exists_isLInfCutMIP {n : ℕ} [Nonempty (Fin n)] {M b : ℝ}
    {x a : Fin n → ℝ} (hM : 2 * ‖x - a‖ ≤ M) :
    b ≤ ‖x - a‖ ↔ ∃ w y z u, IsLInfCutMIP M b x a w y z u := by
  have hM_coord : ∀ i, 2 * |x i - a i| ≤ M := fun i ↦ by
    have hi : |x i - a i| ≤ ‖x - a‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - a) i
    linarith
  rw [← lInfCut_sup'_iff_exists_isLInfCutMIP hM_coord]
  have hsup_eq : ‖x - a‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - a i|) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i ↦ ?_
      · obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
        exact (abs_nonneg (x i₀ - a i₀)).trans
          (Finset.le_sup' (fun j ↦ |x j - a j|) (Finset.mem_univ i₀))
      · simpa only [Pi.sub_apply, Real.norm_eq_abs] using
          Finset.le_sup' (fun j ↦ |x j - a j|) (Finset.mem_univ i)
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - a) i
  rw [hsup_eq]

/-- Bounded-region big-$M$ sufficiency for $\infty$-norm cuts on `Fin n → ℝ`: for any bounded
subset $\Omega$, points $x, a \in \Omega$, and $M \ge 2\,\mathrm{diam}(\Omega)$, the cut
$b \le \|x - a\|_\infty$ holds if and only if there exist $(w, y, z, u)$ satisfying
`IsLInfCutMIP M b x a w y z u`. -/
theorem norm_sub_pi_ge_iff_exists_isLInfCutMIP_of_diam {n : ℕ} [Nonempty (Fin n)]
    {Ω : Set (Fin n → ℝ)} {M b : ℝ} {x a : Fin n → ℝ}
    (hΩ : Bornology.IsBounded Ω) (hx : x ∈ Ω) (ha : a ∈ Ω)
    (hM : 2 * Metric.diam Ω ≤ M) :
    b ≤ ‖x - a‖ ↔ ∃ w y z u, IsLInfCutMIP M b x a w y z u := by
  refine norm_sub_pi_ge_iff_exists_isLInfCutMIP ?_
  have hdist : ‖x - a‖ ≤ Metric.diam Ω := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΩ hx ha
  linarith

end RealNormed

/-! ### Source Erratum 3 Disproof (`appendix.tex:85`) and Non-Degenerate Witnesses -/

section ErratumAndWitnesses

/-- The compact one-dimensional unit-interval box $\{x : \mathrm{Fin}\,1 \to \mathbb{R} \mid
x_0 \in [0, 1]\}$. -/
def unitIntervalBox : Set (Fin 1 → ℝ) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Explicit equational unfolding of `unitIntervalBox`. -/
theorem unitIntervalBox_def :
    unitIntervalBox = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

@[simp, grind =]
theorem mem_unitIntervalBox_iff {x : Fin 1 → ℝ} :
    x ∈ unitIntervalBox ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- The unit-interval box `unitIntervalBox` in `Fin 1 → ℝ` is compact. -/
theorem isCompact_unitIntervalBox : IsCompact unitIntervalBox := by
  have heq : unitIntervalBox = Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_unitIntervalBox_iff, Set.mem_pi, Set.mem_univ, forall_const, Fin.forall_fin_one]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The origin `0 : Fin 1 → ℝ` belongs to `unitIntervalBox`. -/
theorem zero_mem_unitIntervalBox : (0 : Fin 1 → ℝ) ∈ unitIntervalBox := by
  simp

/-- The constant-one vector `fun _ : Fin 1 ↦ 1` belongs to `unitIntervalBox`. -/
theorem const_one_mem_unitIntervalBox : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ unitIntervalBox := by
  simp

/-- The metric diameter of `unitIntervalBox` is $1$. -/
theorem diam_unitIntervalBox : Metric.diam unitIntervalBox = 1 := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [mem_unitIntervalBox_iff, Set.mem_Icc] at hx hy
    refine (dist_pi_le_iff (by norm_num)).mpr fun i ↦ ?_
    rw [Subsingleton.elim i 0, Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hdist : dist (fun _ : Fin 1 ↦ (1 : ℝ)) (0 : Fin 1 → ℝ) ≤
        Metric.diam unitIntervalBox :=
      Metric.dist_le_diam_of_mem isCompact_unitIntervalBox.isBounded
        const_one_mem_unitIntervalBox zero_mem_unitIntervalBox
    have h1 : (1 : ℝ) ≤ dist (fun _ : Fin 1 ↦ (1 : ℝ)) (0 : Fin 1 → ℝ) := by
      have h0 := dist_le_pi_dist (fun _ : Fin 1 ↦ (1 : ℝ)) (0 : Fin 1 → ℝ) 0
      norm_num [Real.dist_eq] at h0 ⊢
    exact h1.trans hdist

/-- The metric diameter of `unitIntervalBox` is strictly positive. -/
theorem diam_unitIntervalBox_pos : 0 < Metric.diam unitIntervalBox := by
  rw [diam_unitIntervalBox]
  exact zero_lt_one

/-- Sharpness of the factor $2$ in the repaired diameter bound: for every
$M < 2\,\mathrm{diam}(\text{`unitIntervalBox`})$, the points `fun _ ↦ 1` and `0` in
`unitIntervalBox` admit no $(y, z)$ satisfying `IsAbsBigMLinearization M (fun _ ↦ 1) 0 y z`. -/
theorem not_exists_isAbsBigMLinearization_unitIntervalBox_of_lt_two {M : ℝ}
    (hM : M < 2 * Metric.diam unitIntervalBox) :
    ¬ ∃ y z : Fin 1 → ℝ, IsAbsBigMLinearization M (fun _ ↦ 1) 0 y z := by
  rw [exists_isAbsBigMLinearization_iff]
  intro h
  have h0 := h 0
  rw [diam_unitIntervalBox] at hM
  norm_num at h0 hM
  linarith

/-- On `unitIntervalBox`, the points $x = (1)$ and $a = (0)$ satisfy
$\frac{1}{2} \le \sum_i |x_i - a_i|$, yet choosing $M = \mathrm{diam}(\text{`unitIntervalBox`}) = 1$
makes `IsL1CutMIP M (1 / 2) x a y z` infeasible. -/
theorem l1Cut_diam_counterexample :
    (1 / 2 : ℝ) ≤ ∑ i : Fin 1, |(fun _ : Fin 1 ↦ (1 : ℝ)) i - (0 : Fin 1 → ℝ) i| ∧
      ¬ ∃ y z : Fin 1 → ℝ,
        IsL1CutMIP (Metric.diam unitIntervalBox) (1 / 2) (fun _ ↦ 1) 0 y z := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨y, z, _, hyz⟩
  refine not_exists_isAbsBigMLinearization_unitIntervalBox_of_lt_two ?_ ⟨y, z, hyz⟩
  linarith [diam_unitIntervalBox_pos]

/-- On `unitIntervalBox`, the points $x = (1)$ and $a = (0)$ satisfy
$\frac{1}{2} \le \|x - a\|_\infty$, yet choosing $M = \mathrm{diam}(\text{`unitIntervalBox`}) = 1$
makes `IsLInfCutMIP M (1 / 2) x a w y z u` infeasible. -/
theorem lInfCut_diam_counterexample :
    (1 / 2 : ℝ) ≤ ‖(fun _ : Fin 1 ↦ (1 : ℝ)) - (0 : Fin 1 → ℝ)‖ ∧
      ¬ ∃ w y z u : Fin 1 → ℝ,
        IsLInfCutMIP (Metric.diam unitIntervalBox) (1 / 2) (fun _ ↦ 1) 0 w y z u := by
  constructor
  · have h0 : (1 : ℝ) ≤ ‖(fun _ : Fin 1 ↦ (1 : ℝ)) - (0 : Fin 1 → ℝ)‖ := by simp
    linarith
  · rintro ⟨w, y, z, u, _, _, _, _, _, _, hyz⟩
    refine not_exists_isAbsBigMLinearization_unitIntervalBox_of_lt_two ?_ ⟨y, z, hyz⟩
    linarith [diam_unitIntervalBox_pos]

/-- Non-degenerate two-dimensional rational witness over $\mathbb{Q}$ with mixed-sign residuals
($x_0 - a_0 = 1 > 0$ forcing $z_0 = 0$, $x_1 - a_1 = -5/4 < 0$ forcing $z_1 = 1$ and uniquely
activating $u_1 = 1$, $u_0 = 0$) at the sharp threshold $M = 5/2$. -/
theorem exists_isL1CutMIP_and_isLInfCutMIP_fin_two_rat :
    let x : Fin 2 → ℚ := fun i ↦ if i = 0 then 3 / 2 else -1 / 2
    let a : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 / 2 else 3 / 4
    (∃ y z : Fin 2 → ℚ, IsL1CutMIP (5 / 2) (9 / 4) x a y z ∧ z 0 = 0 ∧ z 1 = 1) ∧
      ∃ w y z u : Fin 2 → ℚ,
        IsLInfCutMIP (5 / 2) (5 / 4) x a w y z u ∧
          z 0 = 0 ∧ z 1 = 1 ∧ u 0 = 0 ∧ u 1 = 1 := by
  dsimp only
  let x : Fin 2 → ℚ := fun i ↦ if i = 0 then 3 / 2 else -1 / 2
  let a : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 / 2 else 3 / 4
  have hM : ∀ i : Fin 2, 2 * |x i - a i| ≤ (5 / 2 : ℚ) := by
    intro i
    fin_cases i <;> norm_num [x, a]
  have hb1 : (9 / 4 : ℚ) ≤ ∑ i : Fin 2, |x i - a i| := by
    rw [Fin.sum_univ_two]
    norm_num [x, a]
  have hbinf : ∃ i : Fin 2, (5 / 4 : ℚ) ≤ |x i - a i| := ⟨1, by norm_num [x, a]⟩
  obtain ⟨y, z, hyz⟩ := (l1Cut_iff_exists_isL1CutMIP (b := 9 / 4) hM).mp hb1
  obtain ⟨w, y', z', u, hinf⟩ := (lInfCut_iff_exists_isLInfCutMIP (b := 5 / 4) hM).mp hbinf
  have hz0 : ∀ {yv zv : Fin 2 → ℚ}, IsAbsBigMLinearization (5 / 2) x a yv zv → zv 0 = 0 := by
    intro yv zv hlin
    rcases (hlin 0).1 with h0 | h1
    · exact h0
    · have hle := (hlin 0).2.2.2.2.2
      have hge := (hlin 0).2.1
      rw [h1] at hle
      norm_num [x, a] at hle hge
      linarith
  have hz1 : ∀ {yv zv : Fin 2 → ℚ}, IsAbsBigMLinearization (5 / 2) x a yv zv → zv 1 = 1 := by
    intro yv zv hlin
    rcases (hlin 1).1 with h0 | h1
    · have hle := (hlin 1).2.2.2.1
      have hge := (hlin 1).2.1
      rw [h0] at hle
      norm_num [x, a] at hle hge
      linarith
    · exact h1
  have hu1 : u 1 = 1 := by
    obtain ⟨iStar, ⟨huStar, _, _, _, hmax⟩, _⟩ := hinf.active_index_spec
    fin_cases iStar
    · have h1 := hmax 1
      norm_num [x, a] at h1
    · exact huStar
  exact ⟨⟨y, z, hyz, hz0 hyz.2, hz1 hyz.2⟩,
    ⟨w, y', z', u, hinf, hz0 hinf.2.2.2.2.2.2, hz1 hinf.2.2.2.2.2.2,
      hinf.u_eq_zero_of_ne hu1 (by decide), hu1⟩⟩

end ErratumAndWitnesses

end Papers.arxiv_2403_11546
