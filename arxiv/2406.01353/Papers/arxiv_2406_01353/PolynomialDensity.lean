module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos Frantzikinakis, Bernard Host, Bryna
   Kra, "Bohr recurrence and density of non-lacunary semigroups of ℕ", arXiv:2406.01353,
   https://arxiv.org/abs/2406.01353, DOI: https://doi.org/10.1090/proc/17006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.Furstenberg
public import PaperLib.NumberTheory.Equidistribution.Multivariate
public import Papers.arxiv_2406_01353.BohrRecurrence

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Cardinality

/-!
# Polynomial Density of Non-Lacunary Semigroups on the Unit Circle

This module formalizes the higher-dimensional anisotropic dilation and polynomial density
theorems of Frantzikinakis, Host, and Kra (`arxiv-2406.01353`, Section 1.3 and Section 4),
establishing their common generalization of Furstenberg's and Weyl's density theorems:

- Multivariate Weyl-type density of positive weighted-dilation orbits modulo $\mathbb{Z}^d$:
  for any $u_0, \dots, u_{d-1} \in \mathbb{R} \setminus \{0\}$, the set
  $\{(t u_0 + k_0, \dots, t^d u_{d-1} + k_{d-1}) : t > 0, k \in \mathbb{Z}^d\}$ is dense in
  $\mathbb{R}^d$.
- The anisotropic quasi-norm $\nnorm{x} = \sum_{j=0}^{d-1} |x_j|^{1/(j+1)}$ on $\mathbb{R}^d$,
  satisfying the triangle inequality, homogeneity under weighted dilations
  $(t x_0, \dots, t^d x_{d-1})$, compactness of its unit sphere $\{\nnorm{x} = 1\}$, and
  convergence equivalence with the standard norm at the origin.
- Containment of a coordinate axis circle $\{t e_j : t \in \mathbb{T}\}$ in any closed subset
  $A \subseteq \mathbb{T}^d$ invariant under $(s, s^2, \dots, s^d)$ ($s \in \Sigma$ non-lacunary)
  when $0$ accumulates in $A$, and of a translated axis circle $x + \{t e_j : t \in \mathbb{T}\}$
  when a rational point $x$ with denominators coprime to $\Sigma$ accumulates in $A$, or when $A$
  is infinite.
- Density of $\{P(s) \bmod 1 : s \in \Sigma\}$ in `UnitAddCircle` for any non-lacunary
  subsemigroup $\Sigma \le \mathbb{N}_+$ and any real polynomial $P \in \mathbb{R}[X]$ with at
  least one irrational coefficient of degree $\ge 1$.

## Main declarations

- `Papers.arxiv_2406_01353.dense_pow_mul_add_int`: density in $\mathbb{R}^d$ of
  $\{(t^{j+1} u_j + k_j)_{j < d} : t > 0, k \in \mathbb{Z}^d\}$ when all $u_j \ne 0$.
- `Papers.arxiv_2406_01353.anisoNorm`: anisotropic quasi-norm
  $\nnorm{x} = \sum_{j < d} |x_j|^{1/(j+1)}$, with `anisoNorm_nonneg`, `anisoNorm_zero`,
  `anisoNorm_eq_zero_iff`, `anisoNorm_add_le`, `anisoNorm_dilate`, `continuous_anisoNorm`,
  `isCompact_anisoNorm_eq_one`, and norm-equivalence lemmas at `0`.
- `Papers.arxiv_2406_01353.exists_axis_circle_subset_of_zero_accPt`: existence of a coordinate
  axis circle $\{t e_j : t \in \mathbb{T}\} \subseteq A$ when $0$ accumulates in a closed
  $\{(s, \dots, s^d) : s \in \Sigma\}$-invariant set $A \subseteq \mathbb{T}^d$.
- `Papers.arxiv_2406_01353.exists_rat_add_axis_circle_subset`: existence of a translated axis
  circle $x + \{t e_j : t \in \mathbb{T}\} \subseteq A$ when a rational point $x$ with
  denominators coprime to $\Sigma$ accumulates in $A$.
- `Papers.arxiv_2406_01353.exists_rat_add_axis_circle_subset_of_infinite`: existence of a
  rational-anchored axis circle $x + \{t e_j : t \in \mathbb{T}\} \subseteq A$ for any closed
  infinite $\{(s, \dots, s^d) : s \in \Sigma\}$-invariant set $A \subseteq \mathbb{T}^d$.
- `Papers.arxiv_2406_01353.dense_image_semigroup_polynomial_eval_unitAddCircle`: density of
  $\{P(s) \bmod 1 : s \in \Sigma\}$ in `UnitAddCircle` when $P \in \mathbb{R}[X]$ has an
  irrational non-constant coefficient.

## Source correspondence

Corresponds to `main.tex`:

- Section 1.3 (`\label{T:dense}`, lines 203--210) and Section 4.1 (lines 413--436):
  `Papers.arxiv_2406_01353.dense_image_semigroup_polynomial_eval_unitAddCircle`.
- Section 4.1 (`\label{P:densehigher}`, lines 399--412) and Section 4.3 (lines 612--617):
  `Papers.arxiv_2406_01353.exists_rat_add_axis_circle_subset_of_infinite`.
- Section 4.2 (`\label{L:tdense}`, lines 439--445):
  `Papers.arxiv_2406_01353.dense_pow_mul_add_int`.
- Section 4.2 (`\eqref{E:norm}`--`\eqref{E:normid}`, lines 508--516):
  `Papers.arxiv_2406_01353.anisoNorm` and its API.
- Section 4.2 (`\label{P:dense}`, lines 488--498):
  `Papers.arxiv_2406_01353.exists_axis_circle_subset_of_zero_accPt`.
- Section 4.2 (`\label{C:line}`, lines 593--603):
  `Papers.arxiv_2406_01353.exists_rat_add_axis_circle_subset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01353

open Filter Set
open scoped Topology

/-! ### Multivariate polynomial-dilation density modulo `ℤ^d` -/

section WeylAffineDensity

private lemma coeff_one_X_add_C_pow (c : ℝ) (r : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ (r + 1)).coeff 1 = ((r + 1 : ℕ) : ℝ) * c ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      ih, Polynomial.coeff_zero_eq_eval_zero]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add, Nat.cast_add, Nat.cast_one]
    ring

private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Polynomial.coeff_add, ih, Finset.sum_insert hj]

private noncomputable def shiftPoly {m : ℕ} (u : Fin m → ℝ) (s x₀ δ : ℝ) (i : Fin m) :
    Polynomial ℝ :=
  Polynomial.C (u i) * (Polynomial.X + Polynomial.C (s * (x₀ + δ))) ^ (i.1 + 2)

private lemma coeff_one_shiftPoly {m : ℕ} (u : Fin m → ℝ) (s x₀ δ : ℝ) (i : Fin m) :
    (shiftPoly u s x₀ δ i).coeff 1 =
      u i * ((i.1 + 2 : ℕ) : ℝ) * s ^ (i.1 + 1) * (x₀ + δ) ^ (i.1 + 1) := by
  dsimp only [shiftPoly]
  rw [Polynomial.coeff_C_mul, show i.1 + 2 = (i.1 + 1) + 1 by omega, coeff_one_X_add_C_pow,
    mul_pow]
  ring

private lemma exists_shift_irrational_linear_comb {m : ℕ} {u : Fin m → ℝ}
    (hu : ∀ i : Fin m, u i ≠ 0) {s : ℝ} (hs : s ≠ 0) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) r,
      ∀ c : Fin m → ℤ, c ≠ 0 →
        ∃ l : ℕ, 1 ≤ l ∧
          Irrational
            ((∑ i : Fin m, Polynomial.C (c i : ℝ) * shiftPoly u s x₀ δ₀ i).coeff l) := by
  let α : Fin m → ℝ := fun i ↦ u i * ((i.1 + 2 : ℕ) : ℝ) * s ^ (i.1 + 1)
  have hα : ∀ i : Fin m, α i ≠ 0 := fun i ↦
    mul_ne_zero (mul_ne_zero (hu i) (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hs)
  let Q : (Fin m → ℤ) → Polynomial ℝ := fun c ↦
    ∑ i : Fin m, Polynomial.C ((c i : ℝ) * α i) * Polynomial.X ^ (i.1 + 1)
  have hQ_ne : ∀ c : Fin m → ℤ, c ≠ 0 → ∀ q : ℚ, Q c - Polynomial.C (q : ℝ) ≠ 0 := by
    intro c hc q hzero
    have hex : ∃ i₀ : Fin m, c i₀ ≠ 0 := by
      by_contra! hall
      exact hc (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hcoeff := congrArg (fun P : Polynomial ℝ ↦ P.coeff (i₀.1 + 1)) hzero
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_zero, finset_sum_coeff,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] at hcoeff
    have hC0 : (if i₀.1 + 1 = 0 then (q : ℝ) else 0) = 0 := ite_eq_right (by omega)
    rw [hC0, sub_zero, Finset.sum_eq_single i₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact mul_ne_zero (Int.cast_ne_zero.mpr hi₀) (hα i₀) hcoeff
    · intro i _ hne
      exact ite_eq_right fun hval ↦ hne (Fin.ext (by omega))
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  let Bad : Set ℝ :=
    ⋃ p : {c : Fin m → ℤ // c ≠ 0} × ℚ,
      {δ : ℝ | (Q p.1.1 - Polynomial.C (p.2 : ℝ)).eval (x₀ + δ) = 0}
  have hBad_cnt : Bad.Countable := by
    refine Set.countable_iUnion fun p ↦ ?_
    have hsub : {δ : ℝ | (Q p.1.1 - Polynomial.C (p.2 : ℝ)).eval (x₀ + δ) = 0} ⊆
        (fun z : ℝ ↦ z - x₀) '' (Q p.1.1 - Polynomial.C (p.2 : ℝ)).rootSet ℝ := by
      intro δ hδ
      simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hδ
      refine ⟨x₀ + δ, ?_, add_sub_cancel_left x₀ δ⟩
      rw [Polynomial.mem_rootSet]
      refine ⟨hQ_ne p.1.1 p.1.2 p.2, ?_⟩
      simp [hδ]
    exact ((Polynomial.rootSet_finite (Q p.1.1 - Polynomial.C (p.2 : ℝ)) ℝ).image _).countable.mono
      hsub
  have hIoo_ncnt : ¬ (Set.Ioo (0 : ℝ) r).Countable := by
    simp [Cardinal.Real.Ioo_countable_iff, hr.not_ge]
  have hdiff_ne : (Set.Ioo (0 : ℝ) r \ Bad).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hIoo_ncnt (hBad_cnt.mono hempty)
  obtain ⟨δ₀, hδ₀_Ioo, hδ₀_nBad⟩ := hdiff_ne
  refine ⟨δ₀, hδ₀_Ioo, fun c hc ↦ ⟨1, le_rfl, ?_⟩⟩
  rw [irrational_iff_ne_rational]
  intro a b hb hrat
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hqR : (q : ℝ) = (a : ℝ) / (b : ℝ) := by dsimp only [q]; push_cast; rfl
  apply hδ₀_nBad
  refine Set.mem_iUnion.mpr ⟨(⟨c, hc⟩, q), ?_⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, hqR, ← hrat]
  dsimp only [Q]
  rw [← Polynomial.coe_evalRingHom, map_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_C_mul, coeff_one_shiftPoly, α]
  ring

private lemma dense_pow_mul_add_int_succ {m : ℕ} (u : Fin (m + 1) → ℝ)
    (hu : ∀ j : Fin (m + 1), u j ≠ 0) :
    Dense {y : Fin (m + 1) → ℝ | ∃ t : ℝ, 0 < t ∧ ∃ k : Fin (m + 1) → ℤ,
      ∀ j : Fin (m + 1), y j = t ^ (j.1 + 1) * u j + (k j : ℝ)} := by
  let a : ℝ := |u 0|
  let sInt : ℤ := if 0 < u 0 then 1 else -1
  let s : ℝ := (sInt : ℝ)
  have ha : 0 < a := abs_pos.mpr (hu 0)
  have hs_sq : s ^ 2 = 1 := by dsimp only [s, sInt]; split_ifs <;> norm_num
  have hs_ne : s ≠ 0 := by dsimp only [s, sInt]; split_ifs <;> norm_num
  have hs_abs : |s| = 1 := by dsimp only [s, sInt]; split_ifs <;> norm_num
  have hu0 : u 0 = s * a := by
    dsimp only [s, sInt, a]
    split_ifs with h0
    · simp [abs_of_pos h0]
    · have hneg : u 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hu 0)
      simp [abs_of_neg hneg]
  let uTail : Fin m → ℝ := fun i ↦ u i.succ / a ^ (i.1 + 2)
  have huTail : ∀ i : Fin m, uTail i ≠ 0 := fun i ↦
    div_ne_zero (hu i.succ) (pow_ne_zero _ ha.ne')
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨δ₀, ⟨hδ₀_pos, hδ₀_lt⟩, hIrr⟩ :=
    exists_shift_irrational_linear_comb huTail hs_ne (x 0)
      (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))
  have hδ₀_eps : δ₀ < ε := lt_of_lt_of_le hδ₀_lt (min_le_left _ _)
  have hδ₀_half : δ₀ < 1 / 2 := lt_of_lt_of_le hδ₀_lt (min_le_right _ _)
  let n₀ : ℕ := ⌈|x 0| + 1⌉₊ + 1
  have hdense := UnitAddTorus.denseRange_torusMk_polynomial_eval_shift
    (P := shiftPoly uTail s (x 0) δ₀) hIrr n₀
  obtain ⟨n, hdist_torus⟩ := Metric.denseRange_iff.mp hdense
    (UnitAddTorus.torusMk fun i : Fin m ↦ x i.succ) ε hε
  let t' : ℝ := ((n + n₀ : ℕ) : ℝ) + s * (x 0 + δ₀)
  have ht'_pos : 0 < t' := by
    have hceil : |x 0| + 1 ≤ (n₀ : ℝ) := by
      dsimp only [n₀]; push_cast; linarith [Nat.le_ceil (|x 0| + 1)]
    have hnn₀ : (n₀ : ℝ) ≤ ((n + n₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n₀ n
    have habs_shift : |s * (x 0 + δ₀)| ≤ |x 0| + 1 / 2 := by
      rw [abs_mul, hs_abs, one_mul]
      have htri : |x 0 + δ₀| ≤ |x 0| + |δ₀| := abs_add_le _ _
      rw [abs_of_pos hδ₀_pos] at htri
      linarith
    have hlo : -(|x 0| + 1 / 2) ≤ s * (x 0 + δ₀) := (abs_le.mp habs_shift).1
    dsimp only [t']; linarith
  let t : ℝ := t' / a
  have ht_pos : 0 < t := div_pos ht'_pos ha
  let k : Fin (m + 1) → ℤ :=
    Fin.cases (-((n + n₀ : ℕ) : ℤ) * sInt)
      (fun i : Fin m ↦
        -round ((shiftPoly uTail s (x 0) δ₀ i).eval ((n + n₀ : ℕ) : ℝ) - x i.succ))
  let y : Fin (m + 1) → ℝ := fun j ↦ t ^ (j.1 + 1) * u j + (k j : ℝ)
  refine ⟨y, ?_, ⟨t, ht_pos, k, fun _ ↦ rfl⟩⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro j
  refine Fin.cases ?_ (fun i : Fin m ↦ ?_) j
  · have hy0 : y 0 = x 0 + δ₀ := by
      dsimp only [y, k, t, t', s]
      simp only [Fin.val_zero, zero_add, pow_one, Fin.cases_zero, Int.cast_mul, Int.cast_neg,
        Int.cast_natCast]
      rw [hu0]
      calc (((n + n₀ : ℕ) : ℝ) + (sInt : ℝ) * (x 0 + δ₀)) / a * ((sInt : ℝ) * a) +
            -((n + n₀ : ℕ) : ℝ) * (sInt : ℝ)
          = (((n + n₀ : ℕ) : ℝ) + (sInt : ℝ) * (x 0 + δ₀)) * (sInt : ℝ) * (a / a) -
              ((n + n₀ : ℕ) : ℝ) * (sInt : ℝ) := by ring
        _ = (((n + n₀ : ℕ) : ℝ) + (sInt : ℝ) * (x 0 + δ₀)) * (sInt : ℝ) -
              ((n + n₀ : ℕ) : ℝ) * (sInt : ℝ) := by rw [div_self ha.ne', mul_one]
        _ = ((sInt : ℝ) ^ 2) * (x 0 + δ₀) := by ring
        _ = x 0 + δ₀ := by change s ^ 2 * (x 0 + δ₀) = x 0 + δ₀; rw [hs_sq, one_mul]
    rw [hy0, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ₀_pos]
    exact hδ₀_eps
  · let z : ℝ := (shiftPoly uTail s (x 0) δ₀ i).eval ((n + n₀ : ℕ) : ℝ)
    have hyi : y i.succ = z - (round (z - x i.succ) : ℝ) := by
      have hz : z = uTail i * t' ^ (i.1 + 2) := by
        dsimp only [z, shiftPoly, t']
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C]
      have hk_succ : k i.succ = -round (z - x i.succ) := by
        dsimp only [k, z]
        simp only [Fin.cases_succ]
      have huTail_i : uTail i = u i.succ / a ^ (i.1 + 2) := rfl
      dsimp only [y, t]
      simp only [Fin.val_succ, hk_succ, Int.cast_neg]
      rw [hz, huTail_i, div_pow]
      ring
    have hdist_i : dist (z : UnitAddCircle) (x i.succ : UnitAddCircle) < ε := by
      simpa only [UnitAddTorus.torusMk_apply] using
        (dist_le_pi_dist
          (UnitAddTorus.torusMk fun r : Fin m ↦
            (shiftPoly uTail s (x 0) δ₀ r).eval ((n + n₀ : ℕ) : ℝ))
          (UnitAddTorus.torusMk fun r : Fin m ↦ x r.succ) i).trans_lt
          (by rw [dist_comm]; exact hdist_torus)
    rw [hyi, Real.dist_eq, show z - (round (z - x i.succ) : ℝ) - x i.succ =
      (z - x i.succ) - (round (z - x i.succ) : ℝ) by ring]
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq] at hdist_i
    simpa only [inv_one, one_mul, mul_one] using hdist_i

/-- **Weyl-type polynomial-dilation density modulo $\mathbb{Z}^d$**: for every $d \in \mathbb{N}$
and every vector $u \in (\mathbb{R} \setminus \{0\})^d$, the set
$\{(t u_0 + k_0, t^2 u_1 + k_1, \dots, t^d u_{d-1} + k_{d-1}) : t > 0, k \in \mathbb{Z}^d\}$
is dense in $\mathbb{R}^d$. -/
theorem dense_pow_mul_add_int {d : ℕ} (u : Fin d → ℝ) (hu : ∀ j : Fin d, u j ≠ 0) :
    Dense {y : Fin d → ℝ | ∃ t : ℝ, 0 < t ∧ ∃ k : Fin d → ℤ,
      ∀ j : Fin d, y j = t ^ (j.1 + 1) * u j + (k j : ℝ)} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [dense_iff_closure_eq]
    ext y
    simp only [Set.mem_univ, iff_true]
    have hzero : (0 : Fin 0 → ℝ) ∈
        {y : Fin 0 → ℝ | ∃ t : ℝ, 0 < t ∧ ∃ k : Fin 0 → ℤ,
          ∀ j : Fin 0, y j = t ^ (j.1 + 1) * u j + (k j : ℝ)} :=
      ⟨1, zero_lt_one, 0, fun j ↦ j.elim0⟩
    exact Subsingleton.elim y 0 ▸ subset_closure hzero
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact dense_pow_mul_add_int_succ u hu

end WeylAffineDensity

/-! ### The anisotropic quasi-norm on `ℝ^d` -/

section AnisotropicNorm

/-- The anisotropic quasi-norm $\nnorm{x} = \sum_{j=0}^{d-1} |x_j|^{1/(j+1)}$ on $\mathbb{R}^d$,
which satisfies the triangle inequality and is homogeneous of degree $1$ under the weighted
dilation $x \mapsto (t x_0, t^2 x_1, \dots, t^d x_{d-1})$. -/
noncomputable def anisoNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, |x j| ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ))

/-- Definitional formula for `anisoNorm`. -/
lemma anisoNorm_def {d : ℕ} (x : Fin d → ℝ) :
    anisoNorm x = ∑ j : Fin d, |x j| ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) := rfl

/-- `anisoNorm x` is always non-negative. -/
theorem anisoNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ anisoNorm x :=
  Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) _

/-- `anisoNorm` vanishes at the zero vector. -/
@[simp, grind =] theorem anisoNorm_zero (d : ℕ) : anisoNorm (0 : Fin d → ℝ) = 0 := by
  simp only [anisoNorm, Pi.zero_apply, abs_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact Real.zero_rpow (by positivity)

/-- `anisoNorm x = 0` if and only if `x = 0`. -/
@[simp, grind =] theorem anisoNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    anisoNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ h ▸ anisoNorm_zero d⟩
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Real.rpow_nonneg (abs_nonneg (x i)) _).mp h j (Finset.mem_univ j)
  have hp : (1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have habs : |x j| = 0 := (Real.rpow_eq_zero (abs_nonneg (x j)) hp).mp hsum
  exact abs_eq_zero.mp habs

/-- `0 < anisoNorm x` whenever `x ≠ 0`. -/
theorem anisoNorm_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < anisoNorm x :=
  lt_of_le_of_ne (anisoNorm_nonneg x) fun h ↦ hx ((anisoNorm_eq_zero_iff x).mp h.symm)

/-- `anisoNorm` is symmetric under negation. -/
@[simp] theorem anisoNorm_neg {d : ℕ} (x : Fin d → ℝ) : anisoNorm (-x) = anisoNorm x := by
  simp only [anisoNorm, Pi.neg_apply, abs_neg]

/-- Triangle inequality for `anisoNorm`. -/
theorem anisoNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    anisoNorm (x + y) ≤ anisoNorm x + anisoNorm y := by
  simp only [anisoNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hp0 : (0 : ℝ) ≤ (1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ) := by positivity
  have hp1 : (1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ j.1 + 1)
  calc |x j + y j| ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ))
      ≤ (|x j| + |y j|) ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (x j) (y j)) hp0
    _ ≤ |x j| ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) +
          |y j| ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) :=
        Real.rpow_add_le_add_rpow (abs_nonneg (x j)) (abs_nonneg (y j)) hp0 hp1

/-- Subtraction triangle inequality for `anisoNorm`. -/
theorem anisoNorm_sub_le {d : ℕ} (x y : Fin d → ℝ) :
    anisoNorm (x - y) ≤ anisoNorm x + anisoNorm y := by
  rw [sub_eq_add_neg]
  exact (anisoNorm_add_le x (-y)).trans_eq (by rw [anisoNorm_neg])

/-- Reverse triangle inequality for `anisoNorm`. -/
theorem abs_anisoNorm_sub_le {d : ℕ} (x y : Fin d → ℝ) :
    |anisoNorm x - anisoNorm y| ≤ anisoNorm (x - y) := by
  rw [abs_le]
  constructor
  · have h : anisoNorm y ≤ anisoNorm (x - y) + anisoNorm x := by
      have hy : y = -(x - y) + x := by abel
      calc anisoNorm y = anisoNorm (-(x - y) + x) := by rw [← hy]
        _ ≤ anisoNorm (-(x - y)) + anisoNorm x := anisoNorm_add_le _ _
        _ = anisoNorm (x - y) + anisoNorm x := by rw [anisoNorm_neg]
    linarith
  · have h : anisoNorm x ≤ anisoNorm (x - y) + anisoNorm y := by
      have hx : x = (x - y) + y := by abel
      calc anisoNorm x = anisoNorm ((x - y) + y) := by rw [← hx]
        _ ≤ anisoNorm (x - y) + anisoNorm y := anisoNorm_add_le _ _
    linarith

/-- Weighted-dilation homogeneity of `anisoNorm`:
$\nnorm{(t x_0, t^2 x_1, \dots, t^d x_{d-1})} = |t| \, \nnorm{x}$. -/
theorem anisoNorm_dilate {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    anisoNorm (fun j : Fin d ↦ t ^ (j.1 + 1) * x j) = |t| * anisoNorm x := by
  simp only [anisoNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hn_ne : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [abs_mul, abs_pow, Real.mul_rpow (pow_nonneg (abs_nonneg t) _) (abs_nonneg (x j)),
    ← Real.rpow_natCast |t| (j.1 + 1), ← Real.rpow_mul (abs_nonneg t),
    mul_one_div_cancel hn_ne, Real.rpow_one]

/-- `anisoNorm` is continuous on `Fin d → ℝ`. -/
@[fun_prop] theorem continuous_anisoNorm (d : ℕ) : Continuous (anisoNorm (d := d)) := by
  unfold anisoNorm
  refine Finset.induction_on (Finset.univ : Finset (Fin d)) continuous_const fun j s _ ih ↦ ?_
  simp only [Finset.sum_insert ‹j ∉ s›]
  have hterm : Continuous fun x : Fin d → ℝ ↦ |x j| ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) :=
    (continuous_abs.comp (continuous_apply j)).rpow_const fun _ ↦ Or.inr (by positivity)
  exact hterm.add ih

/-- The unit sphere `{x : Fin d → ℝ | anisoNorm x = 1}` is compact. -/
theorem isCompact_anisoNorm_eq_one (d : ℕ) : IsCompact {x : Fin d → ℝ | anisoNorm x = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (continuous_anisoNorm d) continuous_const)
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun x hx ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs]
  let f : Fin d → ℝ := fun i ↦ |x i| ^ ((1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ))
  have hterm : f j ≤ 1 := by
    rw [← hx]
    exact Finset.single_le_sum (f := f)
      (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _) (Finset.mem_univ j)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg (x j)) _) hterm (j.1 + 1)
  have hn_ne : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg (x j)), one_div_mul_cancel hn_ne,
    Real.rpow_one, one_pow] at hpow
  exact hpow

/-- Whenever `anisoNorm x ≤ 1`, the sup norm `‖x‖` is bounded above by `anisoNorm x`. -/
theorem norm_le_anisoNorm_of_anisoNorm_le_one {d : ℕ} {x : Fin d → ℝ} (hx : anisoNorm x ≤ 1) :
    ‖x‖ ≤ anisoNorm x := by
  rw [pi_norm_le_iff_of_nonneg (anisoNorm_nonneg x)]
  intro j
  rw [Real.norm_eq_abs]
  let f : Fin d → ℝ := fun i ↦ |x i| ^ ((1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ))
  have hterm : f j ≤ anisoNorm x :=
    Finset.single_le_sum (f := f)
      (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _) (Finset.mem_univ j)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg (x j)) _) hterm (j.1 + 1)
  have hn_ne : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg (x j)), one_div_mul_cancel hn_ne,
    Real.rpow_one] at hpow
  exact hpow.trans (pow_le_of_le_one (anisoNorm_nonneg x) hx (by omega))

/-- For `1 ≤ d` and `‖x‖ ≤ 1`, `anisoNorm x ≤ d * ‖x‖ ^ (1 / d)`. -/
theorem anisoNorm_le_mul_norm_rpow_of_norm_le_one {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ}
    (hx : ‖x‖ ≤ 1) : anisoNorm x ≤ (d : ℝ) * ‖x‖ ^ ((1 : ℝ) / (d : ℝ)) := by
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · have hx0 : x = 0 := norm_eq_zero.mp h0.symm
    subst hx0
    simp only [anisoNorm_zero, norm_zero]
    positivity
  · calc anisoNorm x
        ≤ ∑ _j : Fin d, ‖x‖ ^ ((1 : ℝ) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hxj : |x j| ≤ ‖x‖ := by
            simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
          have hp_pos : (0 : ℝ) < (1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ) := by positivity
          have hp_ge : (1 : ℝ) / (d : ℝ) ≤ (1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : j.1 + 1 ≤ d))
          exact (Real.rpow_le_rpow (abs_nonneg (x j)) hxj hp_pos.le).trans
            (Real.rpow_le_rpow_of_exponent_ge hpos hx hp_ge)
      _ = (d : ℝ) * ‖x‖ ^ ((1 : ℝ) / (d : ℝ)) := by simp

/-- Convergence to `0` in `anisoNorm` is equivalent to convergence to `0` in the standard topology
on `Fin d → ℝ`. -/
theorem tendsto_anisoNorm_zero_iff_tendsto_zero {d : ℕ} {α : Type*} {l : Filter α}
    {f : α → Fin d → ℝ} :
    Tendsto (fun a ↦ anisoNorm (f a)) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  refine ⟨fun h ↦ tendsto_zero_iff_norm_tendsto_zero.mpr ?_, fun h ↦ ?_⟩
  · refine squeeze_zero_norm' ?_ h
    filter_upwards [h.eventually (Iic_mem_nhds zero_lt_one)] with a ha
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_le_anisoNorm_of_anisoNorm_le_one ha
  · have hcont : Tendsto (anisoNorm (d := d)) (𝓝 0) (𝓝 0) := by
      simpa only [anisoNorm_zero] using (continuous_anisoNorm d).tendsto 0
    exact hcont.comp h

/-- Convergence in `anisoNorm`-distance to `x₀` is equivalent to convergence to `x₀` in the
standard topology on `Fin d → ℝ`. -/
theorem tendsto_anisoNorm_sub_zero_iff_tendsto {d : ℕ} {α : Type*} {l : Filter α}
    {f : α → Fin d → ℝ} {x₀ : Fin d → ℝ} :
    Tendsto (fun a ↦ anisoNorm (f a - x₀)) l (𝓝 0) ↔ Tendsto f l (𝓝 x₀) := by
  rw [tendsto_anisoNorm_zero_iff_tendsto_zero, tendsto_sub_nhds_zero_iff]

end AnisotropicNorm

/-! ### Existence of a coordinate axis circle when `0` is an accumulation point -/

section AxisCircleContainment

private lemma exists_lift_abs_eq_norm_circle (z : UnitAddCircle) :
    ∃ r : ℝ, (r : UnitAddCircle) = z ∧ |r| = ‖z‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨t - (round t : ℝ), ?_, ?_⟩
  · rw [AddCircle.coe_sub]
    have h0 : ((round t : ℝ) : UnitAddCircle) = 0 := by
      rw [← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [h0, sub_zero]
  · rw [AddCircle.norm_eq]; simp

private lemma accPt_preimage_torusMk_zero {d : ℕ} {A : Set (UnitAddTorus (Fin d))}
    (h0_acc : AccPt (0 : UnitAddTorus (Fin d)) (𝓟 A)) :
    AccPt (0 : Fin d → ℝ) (𝓟 (UnitAddTorus.torusMk ⁻¹' A)) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨z, ⟨hz_ball, hzA⟩, hz0⟩ :=
    accPt_iff_nhds.mp h0_acc (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
  choose x hx_coe hx_norm using fun j : Fin d ↦ exists_lift_abs_eq_norm_circle (z j)
  have hx_torus : UnitAddTorus.torusMk x = z := funext hx_coe
  have hx0 : x ≠ 0 := fun h0 ↦ hz0 (by rw [← hx_torus, h0, UnitAddTorus.torusMk_zero])
  have hx_ball : x ∈ Metric.ball (0 : Fin d → ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    intro j
    rw [Real.norm_eq_abs, hx_norm j, ← dist_zero_right]
    exact (dist_le_pi_dist z 0 j).trans_lt (Metric.mem_ball.mp hz_ball)
  exact ⟨x, ⟨hball hx_ball, by simpa [Set.mem_preimage, hx_torus] using hzA⟩, hx0⟩

private lemma exists_unit_anisoNorm_approx_of_accPt_zero {d : ℕ} {B : Set (Fin d → ℝ)}
    (h0_acc : AccPt (0 : Fin d → ℝ) (𝓟 B)) :
    ∃ u : Fin d → ℝ, anisoNorm u = 1 ∧
      ∀ {η M : ℝ}, 0 < η → 0 < M →
        ∃ x ∈ B, 0 < anisoNorm x ∧ anisoNorm x ≤ M ∧
          anisoNorm ((fun j : Fin d ↦ x j / anisoNorm x ^ (j.1 + 1)) - u) ≤ η := by
  let Dε : ℝ → Set (Fin d → ℝ) := fun ε ↦
    {y : Fin d → ℝ | ∃ x ∈ B, 0 < anisoNorm x ∧ anisoNorm x ≤ ε ∧
      ∀ j : Fin d, y j = x j / anisoNorm x ^ (j.1 + 1)}
  have hDε_sub : ∀ ε : ℝ, Dε ε ⊆ {y : Fin d → ℝ | anisoNorm y = 1} := by
    rintro ε y ⟨x, _, hx_pos, _, hy⟩
    have hy_eq : y = fun j : Fin d ↦ (1 / anisoNorm x) ^ (j.1 + 1) * x j := funext fun j ↦ by
      rw [hy j, one_div, inv_pow, div_eq_inv_mul]
    rw [Set.mem_ofPred_eq, hy_eq, anisoNorm_dilate, abs_of_pos (one_div_pos.mpr hx_pos),
      one_div_mul_cancel hx_pos.ne']
  have hDε_ne : ∀ {ε : ℝ}, 0 < ε → (Dε ε).Nonempty := by
    intro ε hε
    have hopen : IsOpen {x : Fin d → ℝ | anisoNorm x < ε} :=
      isOpen_lt (continuous_anisoNorm d) continuous_const
    obtain ⟨x, ⟨hx_lt, hxB⟩, hx0⟩ :=
      accPt_iff_nhds.mp h0_acc _ (hopen.mem_nhds (by simpa using hε))
    exact ⟨fun j ↦ x j / anisoNorm x ^ (j.1 + 1),
      x, hxB, anisoNorm_pos_of_ne_zero hx0, le_of_lt hx_lt, fun _ ↦ rfl⟩
  let F : ℕ → Set (Fin d → ℝ) := fun n ↦ closure (Dε (1 / ((n + 1 : ℕ) : ℝ)))
  have hS₁_closed : IsClosed {y : Fin d → ℝ | anisoNorm y = 1} :=
    isClosed_eq (continuous_anisoNorm d) continuous_const
  have hF_sub : ∀ n : ℕ, F n ⊆ {y : Fin d → ℝ | anisoNorm y = 1} := fun n ↦
    closure_minimal (hDε_sub _) hS₁_closed
  have hF_anti : Antitone F := by
    intro m n hmn
    refine closure_mono fun y ⟨x, hxB, hx_pos, hx_le, hy⟩ ↦ ⟨x, hxB, hx_pos, ?_, hy⟩
    exact hx_le.trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn))
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun n ↦ hF_anti (Nat.le_succ n)) (fun n ↦ (hDε_ne (by positivity)).closure)
    ((isCompact_anisoNorm_eq_one d).of_isClosed_subset isClosed_closure (hF_sub 0))
    (fun _ ↦ isClosed_closure)
  refine ⟨u, hF_sub 0 (Set.mem_iInter.mp hu 0), fun {η M} hη hM ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hM
  have hu_mem : u ∈ closure (Dε (1 / ((n + 1 : ℕ) : ℝ))) := Set.mem_iInter.mp hu n
  have hopen : IsOpen {y : Fin d → ℝ | anisoNorm (y - u) < η} :=
    isOpen_lt ((continuous_anisoNorm d).comp (continuous_id.sub continuous_const)) continuous_const
  obtain ⟨y, hy_lt, hy_D⟩ :=
    mem_closure_iff.mp hu_mem _ hopen (by simpa [anisoNorm_zero] using hη)
  obtain ⟨x, hxB, hx_pos, hx_le, hy_eq⟩ := hy_D
  have hn_cast : 1 / ((n + 1 : ℕ) : ℝ) ≤ M := by
    rw [Nat.cast_add_one]
    exact hn.le
  refine ⟨x, hxB, hx_pos, hx_le.trans hn_cast, ?_⟩
  have hy_fun : (fun j : Fin d ↦ x j / anisoNorm x ^ (j.1 + 1)) = y := funext fun j ↦ (hy_eq j).symm
  rw [hy_fun]
  exact hy_lt.le

private lemma exists_semigroup_pow_approx {d : ℕ} (hd : 0 < d) {S : Subsemigroup ℕ+}
    (hS : S.IsNonLacunary) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ, M ≤ σ →
      ∃ s ∈ S, ∀ j : Fin d,
        |((s : ℕ) : ℝ) ^ (j.1 + 1) - σ ^ (j.1 + 1)| ≤ δ * σ ^ (j.1 + 1) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let η : ℝ := (1 + δ) ^ ((1 : ℝ) / (d : ℝ)) - 1
  have hη : 0 < η := sub_pos.mpr (Real.one_lt_rpow (by linarith) (by positivity))
  obtain ⟨M, hM_pos, hM⟩ := hS.exists_mem_Ioo_mul hη
  refine ⟨M, hM_pos, fun σ hMσ ↦ ?_⟩
  have hσ_pos : 0 < σ := hM_pos.trans_le hMσ
  obtain ⟨s, hsS, hs_lo, hs_hi⟩ := hM σ hMσ
  refine ⟨s, hsS, fun j ↦ ?_⟩
  have h1η : 1 + η = (1 + δ) ^ ((1 : ℝ) / (d : ℝ)) := add_sub_cancel 1 _
  have hpow_lo : σ ^ (j.1 + 1) ≤ ((s : ℕ) : ℝ) ^ (j.1 + 1) :=
    pow_le_pow_left₀ hσ_pos.le hs_lo.le _
  have hpow_hi : ((s : ℕ) : ℝ) ^ (j.1 + 1) ≤ (1 + δ) * σ ^ (j.1 + 1) := by
    calc ((s : ℕ) : ℝ) ^ (j.1 + 1)
        ≤ ((1 + η) * σ) ^ (j.1 + 1) := pow_le_pow_left₀ (by positivity) hs_hi.le _
      _ = (1 + η) ^ (j.1 + 1) * σ ^ (j.1 + 1) := mul_pow _ _ _
      _ ≤ (1 + η) ^ d * σ ^ (j.1 + 1) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith) (by omega : j.1 + 1 ≤ d)) (by positivity)
      _ = (1 + δ) * σ ^ (j.1 + 1) := by
          rw [h1η, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            one_div_mul_cancel hdR.ne', Real.rpow_one]
  rw [abs_of_nonneg (sub_nonneg.mpr hpow_lo)]
  linarith

private lemma dilate_mem_preimage_of_unit_approx {d : ℕ} (hd : 0 < d) {S : Subsemigroup ℕ+}
    (hS : S.IsNonLacunary) {B : Set (Fin d → ℝ)} (hB_closed : IsClosed B)
    (hB_inv : ∀ s ∈ S, ∀ x ∈ B, (fun j : Fin d ↦ ((s : ℕ) : ℝ) ^ (j.1 + 1) * x j) ∈ B)
    {u : Fin d → ℝ}
    (hu_approx : ∀ {η M : ℝ}, 0 < η → 0 < M →
      ∃ x ∈ B, 0 < anisoNorm x ∧ anisoNorm x ≤ M ∧
        anisoNorm ((fun j : Fin d ↦ x j / anisoNorm x ^ (j.1 + 1)) - u) ≤ η)
    {t : ℝ} (ht : 0 < t) :
    (fun j : Fin d ↦ t ^ (j.1 + 1) * u j) ∈ B := by
  have happrox_le2 : ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
      ∃ b ∈ B, anisoNorm ((fun j : Fin d ↦ t ^ (j.1 + 1) * u j) - b) ≤ ε := by
    intro ε hε hε2
    let δ : ℝ := ε ^ d / (2 ^ d * (1 + t ^ d))
    have hδ : 0 < δ := by positivity
    obtain ⟨M, hM_pos, hM⟩ := exists_semigroup_pow_approx hd hS hδ
    obtain ⟨x, hxB, hx_pos, hx_le, hx_u⟩ :=
      hu_approx (div_pos hε (by positivity : (0 : ℝ) < 2 * t)) (div_pos ht hM_pos)
    have hσ_ge : M ≤ t / anisoNorm x := by
      rw [le_div_iff₀ hx_pos, mul_comm, ← le_div_iff₀ hM_pos]
      exact hx_le
    obtain ⟨s, hsS, hs_approx⟩ := hM (t / anisoNorm x) hσ_ge
    let b : Fin d → ℝ := fun j ↦ ((s : ℕ) : ℝ) ^ (j.1 + 1) * x j
    refine ⟨b, hB_inv s hsS x hxB, ?_⟩
    let v₁ : Fin d → ℝ := fun j ↦ t ^ (j.1 + 1) * (u j - x j / anisoNorm x ^ (j.1 + 1))
    let v₂ : Fin d → ℝ := fun j ↦
      x j * (t ^ (j.1 + 1) / anisoNorm x ^ (j.1 + 1) - ((s : ℕ) : ℝ) ^ (j.1 + 1))
    have hsplit : (fun j : Fin d ↦ t ^ (j.1 + 1) * u j) - b = v₁ + v₂ := funext fun j ↦ by
      dsimp only [b, v₁, v₂, Pi.sub_apply, Pi.add_apply]
      ring
    have hv₁ : anisoNorm v₁ ≤ ε / 2 := by
      have hneg_eq : (fun j : Fin d ↦ u j - x j / anisoNorm x ^ (j.1 + 1)) =
          -((fun j : Fin d ↦ x j / anisoNorm x ^ (j.1 + 1)) - u) := by
        ext j; simp
      have hv₁_eq : anisoNorm v₁ =
          t * anisoNorm ((fun j : Fin d ↦ x j / anisoNorm x ^ (j.1 + 1)) - u) := by
        rw [anisoNorm_dilate t, abs_of_pos ht, hneg_eq, anisoNorm_neg]
      rw [hv₁_eq]
      calc t * anisoNorm ((fun j : Fin d ↦ x j / anisoNorm x ^ (j.1 + 1)) - u)
          ≤ t * (ε / (2 * t)) := mul_le_mul_of_nonneg_left hx_u ht.le
        _ = ε / 2 := by field_simp [ht.ne']
    have hv₂ : anisoNorm v₂ ≤ ε / 2 := by
      have hterm : ∀ j : Fin d,
          |v₂ j| ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) ≤
            (ε / 2) / anisoNorm x * |x j| ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) := by
        intro j
        have hn_pos : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by positivity
        have hdiff_bound :
            |t ^ (j.1 + 1) / anisoNorm x ^ (j.1 + 1) - ((s : ℕ) : ℝ) ^ (j.1 + 1)| ≤
              (ε / 2) ^ d / anisoNorm x ^ (j.1 + 1) := by
          have hsj := hs_approx j
          rw [abs_sub_comm, div_pow] at hsj
          have ht_le : t ^ (j.1 + 1) ≤ 1 + t ^ d := by
            rcases le_or_gt t 1 with ht1 | ht1
            · exact (pow_le_one₀ ht.le ht1).trans (le_add_of_nonneg_right (by positivity))
            · exact (pow_le_pow_right₀ ht1.le (by omega : j.1 + 1 ≤ d)).trans
                (le_add_of_nonneg_left zero_le_one)
          have hδ_bound : δ * (t ^ (j.1 + 1) / anisoNorm x ^ (j.1 + 1)) ≤
              (ε / 2) ^ d / anisoNorm x ^ (j.1 + 1) := by
            calc δ * (t ^ (j.1 + 1) / anisoNorm x ^ (j.1 + 1))
                = (ε ^ d / ((1 + t ^ d) * 2 ^ d) * t ^ (j.1 + 1)) /
                    anisoNorm x ^ (j.1 + 1) := by
                  dsimp only [δ]; ring
              _ ≤ (ε ^ d / 2 ^ d) / anisoNorm x ^ (j.1 + 1) := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  have hfrac : ε ^ d / ((1 + t ^ d) * 2 ^ d) * t ^ (j.1 + 1) =
                      (ε ^ d / 2 ^ d) * (t ^ (j.1 + 1) / (1 + t ^ d)) := by
                    field_simp
                  rw [hfrac]
                  exact (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr ht_le)
                    (by positivity)).trans_eq (mul_one _)
              _ = (ε / 2) ^ d / anisoNorm x ^ (j.1 + 1) := by rw [div_pow]
          exact hsj.trans hδ_bound
        have hrpow_bound :
            |t ^ (j.1 + 1) / anisoNorm x ^ (j.1 + 1) - ((s : ℕ) : ℝ) ^ (j.1 + 1)| ^
              ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) ≤
              (ε / 2) / anisoNorm x := by
          calc |t ^ (j.1 + 1) / anisoNorm x ^ (j.1 + 1) - ((s : ℕ) : ℝ) ^ (j.1 + 1)| ^
                ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ))
              ≤ ((ε / 2) ^ d / anisoNorm x ^ (j.1 + 1)) ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow (abs_nonneg _) hdiff_bound (by positivity)
            _ = ((ε / 2) ^ d) ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) /
                  (anisoNorm x ^ (j.1 + 1)) ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) :=
                Real.div_rpow (by positivity) (by positivity) _
            _ = (ε / 2) ^ ((d : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) / anisoNorm x := by
                rw [← Real.rpow_natCast (ε / 2) d, ← Real.rpow_mul (by positivity),
                  mul_one_div, ← Real.rpow_natCast (anisoNorm x) (j.1 + 1),
                  ← Real.rpow_mul hx_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
            _ ≤ (ε / 2) / anisoNorm x := by
                refine div_le_div_of_nonneg_right ?_ hx_pos.le
                have hexp : (1 : ℝ) ≤ (d : ℝ) / ((j.1 + 1 : ℕ) : ℝ) := by
                  rw [le_div_iff₀ hn_pos, one_mul]
                  exact_mod_cast (by omega : j.1 + 1 ≤ d)
                simpa only [Real.rpow_one] using
                  Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hexp
        dsimp only [v₂]
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right hrpow_bound (Real.rpow_nonneg (abs_nonneg _) _)
      calc anisoNorm v₂
          ≤ ∑ j : Fin d, (ε / 2) / anisoNorm x * |x j| ^ ((1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (ε / 2) / anisoNorm x * anisoNorm x := by rw [← Finset.mul_sum]; rfl
        _ = ε / 2 := div_mul_cancel₀ _ hx_pos.ne'
    rw [hsplit]
    exact (anisoNorm_add_le v₁ v₂).trans (by linarith)
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ b ∈ B, anisoNorm ((fun j : Fin d ↦ t ^ (j.1 + 1) * u j) - b) ≤ ε := fun ε hε ↦ by
    rcases le_or_gt ε 2 with hε2 | hε2
    · exact happrox_le2 ε hε hε2
    · obtain ⟨b, hbB, hb_le⟩ := happrox_le2 2 (by norm_num) le_rfl
      exact ⟨b, hbB, hb_le.trans hε2.le⟩
  choose b hbB hb_le using fun n : ℕ ↦ happrox (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
  have htend_norm : Tendsto (fun n : ℕ ↦ anisoNorm (b n - fun j ↦ t ^ (j.1 + 1) * u j))
      atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
      (fun n ↦ anisoNorm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← anisoNorm_neg, neg_sub]
    simpa only [Nat.cast_add_one] using hb_le n
  have htend : Tendsto b atTop (𝓝 (fun j : Fin d ↦ t ^ (j.1 + 1) * u j)) :=
    (tendsto_anisoNorm_sub_zero_iff_tendsto).mp htend_norm
  exact hB_closed.mem_of_tendsto htend (Eventually.of_forall hbB)

/-- **Axis-circle containment from accumulation at `0`**: let $S \le \mathbb{N}_+$ be a
non-lacunary subsemigroup and $A \subseteq \mathbb{T}^d$ be a closed subset invariant under
$(x_0, \dots, x_{d-1}) \mapsto (s x_0, s^2 x_1, \dots, s^d x_{d-1})$ for all $s \in S$.
If $0 \in \mathbb{T}^d$ is an accumulation point of $A$, then $A$ contains an entire coordinate
axis circle $\{t e_j : t \in \mathbb{T}\}$ for some $j : \mathrm{Fin}\,d$. -/
theorem exists_axis_circle_subset_of_zero_accPt {d : ℕ} {S : Subsemigroup ℕ+}
    (hS : S.IsNonLacunary) {A : Set (UnitAddTorus (Fin d))} (hA_closed : IsClosed A)
    (hA_inv : ∀ s ∈ S, ∀ x ∈ A, (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • x j) ∈ A)
    (h0_acc : AccPt (0 : UnitAddTorus (Fin d)) (𝓟 A)) :
    ∃ j : Fin d, ∀ t : UnitAddCircle, Pi.single j t ∈ A := by
  have hd : 0 < d := by
    by_contra hd0
    have hzero : d = 0 := by omega
    subst hzero
    obtain ⟨y, _, hy0⟩ := accPt_iff_nhds.mp h0_acc Set.univ Filter.univ_mem
    exact hy0 (Subsingleton.elim y 0)
  let B : Set (Fin d → ℝ) := UnitAddTorus.torusMk ⁻¹' A
  have hB_closed : IsClosed B := hA_closed.preimage UnitAddTorus.continuous_torusMk
  have hB_int : ∀ (x : Fin d → ℝ) (k : Fin d → ℤ), x ∈ B →
      (fun j ↦ x j + (k j : ℝ)) ∈ B := by
    intro x k hx
    change UnitAddTorus.torusMk (x + fun j ↦ (k j : ℝ)) ∈ A
    rwa [UnitAddTorus.torusMk_add_intCast]
  have hB_inv : ∀ s ∈ S, ∀ x ∈ B, (fun j : Fin d ↦ ((s : ℕ) : ℝ) ^ (j.1 + 1) * x j) ∈ B := by
    intro s hs x hx
    change UnitAddTorus.torusMk (fun j : Fin d ↦ ((s : ℕ) : ℝ) ^ (j.1 + 1) * x j) ∈ A
    have heq : UnitAddTorus.torusMk (fun j : Fin d ↦ ((s : ℕ) : ℝ) ^ (j.1 + 1) * x j) =
        fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • (UnitAddTorus.torusMk x j) := by
      ext j
      simp only [UnitAddTorus.torusMk_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]
    rw [heq]
    exact hA_inv s hs (UnitAddTorus.torusMk x) hx
  obtain ⟨u, hu_norm, hu_approx⟩ :=
    exists_unit_anisoNorm_approx_of_accPt_zero (accPt_preimage_torusMk_zero h0_acc)
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, u j₀ ≠ 0 := by
    by_contra! hall; exact hu_ne (funext hall)
  let v : Fin d → ℝ := fun j ↦ if u j = 0 then 1 else u j
  have hv : ∀ j : Fin d, v j ≠ 0 := fun j ↦ by
    dsimp only [v]; split_ifs with h0
    · exact one_ne_zero
    · exact h0
  have hv_j₀ : v j₀ = u j₀ := ite_eq_right hj₀
  have hdense := dense_pow_mul_add_int v hv
  refine ⟨j₀, fun t₀ ↦ ?_⟩
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
  let w : Fin d → ℝ := Pi.single j₀ r₀
  have hmem_cl : w ∈ closure {y : Fin d → ℝ | ∃ t : ℝ, 0 < t ∧ ∃ k : Fin d → ℤ,
      ∀ j : Fin d, y j = t ^ (j.1 + 1) * v j + (k j : ℝ)} := by
    rw [hdense.closure_eq]; exact Set.mem_univ w
  obtain ⟨y, hy_mem, hy_tend⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  choose t ht_pos k hy_eq using hy_mem
  let z : ℕ → Fin d → ℝ := fun n j ↦ t n ^ (j.1 + 1) * u j + (k n j : ℝ)
  have hz_mem : ∀ n : ℕ, UnitAddTorus.torusMk (z n) ∈ A := fun n ↦
    hB_int _ (k n) (dilate_mem_preimage_of_unit_approx hd hS hB_closed hB_inv hu_approx (ht_pos n))
  have hz_tend : Tendsto (fun n ↦ UnitAddTorus.torusMk (z n)) atTop
      (𝓝 (Pi.single j₀ (r₀ : UnitAddCircle))) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      have hcoord : ∀ n : ℕ, UnitAddTorus.torusMk (z n) j = (y n j : UnitAddCircle) := fun n ↦ by
        simp only [UnitAddTorus.torusMk_apply, z, hy_eq n j, hv_j₀]
      simp_rw [hcoord, Pi.single_eq_same]
      have hwj : w j = r₀ := by dsimp only [w]; simp
      have hy_j : Tendsto (fun n ↦ y n j) atTop (𝓝 r₀) := by
        rw [← hwj]; exact tendsto_pi_nhds.mp hy_tend j
      exact QuotientAddGroup.continuous_mk.continuousAt.tendsto.comp hy_j
    · by_cases huj : u j = 0
      · have hcoord : ∀ n : ℕ, UnitAddTorus.torusMk (z n) j = 0 := fun n ↦ by
          simp only [UnitAddTorus.torusMk_apply, z, huj, mul_zero, zero_add]
          rw [← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
        simp_rw [hcoord, Pi.single_eq_of_ne hjj₀]
        exact tendsto_const_nhds
      · have hvj : v j = u j := ite_eq_right huj
        have hcoord : ∀ n : ℕ, UnitAddTorus.torusMk (z n) j = (y n j : UnitAddCircle) := fun n ↦ by
          simp only [UnitAddTorus.torusMk_apply, z, hy_eq n j, hvj]
        simp_rw [hcoord, Pi.single_eq_of_ne hjj₀]
        have hwj : w j = 0 := by dsimp only [w]; rw [Pi.single_eq_of_ne hjj₀]
        have hy_j : Tendsto (fun n ↦ y n j) atTop (𝓝 0) := by
          rw [← hwj]; exact tendsto_pi_nhds.mp hy_tend j
        have h0_coe : ((0 : ℝ) : UnitAddCircle) = 0 := QuotientAddGroup.mk_zero _
        rw [← h0_coe]
        exact QuotientAddGroup.continuous_mk.continuousAt.tendsto.comp hy_j
  exact hA_closed.mem_of_tendsto hz_tend (Eventually.of_forall hz_mem)

/-- Real-coordinate formulation of `exists_axis_circle_subset_of_zero_accPt`. -/
theorem exists_axis_torusMk_subset_of_zero_accPt {d : ℕ} {S : Subsemigroup ℕ+}
    (hS : S.IsNonLacunary) {A : Set (UnitAddTorus (Fin d))} (hA_closed : IsClosed A)
    (hA_inv : ∀ s ∈ S, ∀ x ∈ A, (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • x j) ∈ A)
    (h0_acc : AccPt (0 : UnitAddTorus (Fin d)) (𝓟 A)) :
    ∃ j : Fin d, ∀ t : ℝ, UnitAddTorus.torusMk (Pi.single j t) ∈ A := by
  obtain ⟨j, hj⟩ := exists_axis_circle_subset_of_zero_accPt hS hA_closed hA_inv h0_acc
  refine ⟨j, fun t ↦ ?_⟩
  have heq : UnitAddTorus.torusMk (Pi.single j t) = Pi.single j (t : UnitAddCircle) := by
    ext i
    by_cases h : i = j <;> simp [UnitAddTorus.torusMk_apply, h]
  rw [heq]
  exact hj (t : UnitAddCircle)

end AxisCircleContainment

/-! ### Translated axis circles and Weyl--Furstenberg polynomial density -/

section PolynomialDensityMain

private lemma pow_nsmul_rat_eq_self_nat {a : ℤ} {c : ℕ+} {s : ℕ+} (e : ℕ)
    (hs : (s : ℕ) ≡ 1 [MOD (c : ℕ)]) :
    ((s : ℕ) ^ e) • (((a : ℝ) / ((c : ℕ) : ℝ) : ℝ) : UnitAddCircle) =
      (((a : ℝ) / ((c : ℕ) : ℝ) : ℝ) : UnitAddCircle) := by
  have hpow_mod : (s : ℕ) ^ e ≡ 1 [MOD (c : ℕ)] := by simpa using hs.pow e
  have hpow_pos : 1 ≤ (s : ℕ) ^ e := Nat.one_le_pow e (s : ℕ) s.pos
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' hpow_pos).mp hpow_mod.symm
  have heq : (s : ℕ) ^ e = (c : ℕ) * u + 1 := by omega
  have hcy : (c : ℕ) • (((a : ℝ) / ((c : ℕ) : ℝ) : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr c.ne_zero), ← zsmul_one, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero]
  rw [heq, add_nsmul, mul_comm (c : ℕ) u, mul_nsmul', hcy, smul_zero, zero_add, one_nsmul]

/-- **Translated axis-circle containment from a coprime rational accumulation point**:
if $S \le \mathbb{N}_+$ is non-lacunary, $A \subseteq \mathbb{T}^d$ is closed and invariant under
$(s, s^2, \dots, s^d)$ ($s \in S$), and $x \in \mathbb{T}^d$ is a rational point whose
denominators are coprime to every element of $S$ and which is an accumulation point of $A$, then
$x + \{t e_j : t \in \mathbb{T}\} \subseteq A$ for some $j : \mathrm{Fin}\,d$. -/
theorem exists_rat_add_axis_circle_subset {d : ℕ} {S : Subsemigroup ℕ+}
    (hS : S.IsNonLacunary) {A : Set (UnitAddTorus (Fin d))} (hA_closed : IsClosed A)
    (hA_inv : ∀ s ∈ S, ∀ y ∈ A, (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • y j) ∈ A)
    {x : UnitAddTorus (Fin d)} (hx_rat : IsRationalWithDenominatorsCoprimeTo (S : Set ℕ+) x)
    (hx_acc : AccPt x (𝓟 A)) :
    ∃ j : Fin d, ∀ t : UnitAddCircle, x + Pi.single j t ∈ A := by
  choose a c hc_cop hx_eq using hx_rat
  let m : ℕ+ := ∏ j : Fin d, c j
  have hm_val : (m : ℕ) = ∏ j : Fin d, (c j : ℕ) := by
    dsimp only [m]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert j s' hj ih => simp [Finset.prod_insert hj, ih]
  have hm_cop : ∀ s ∈ S, Nat.Coprime (s : ℕ) (m : ℕ) := by
    intro s hs
    rw [hm_val]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert j s' hj ih =>
      rw [Finset.prod_insert hj]
      exact Nat.coprime_mul_iff_right.mpr ⟨(hc_cop j s hs).symm, ih⟩
  let Sm : Subsemigroup ℕ+ := S.congrOneSemigroup m
  have hSm_nl : Sm.IsNonLacunary := hS.congrOneSemigroup_of_coprime hm_cop
  have hfix : ∀ s ∈ Sm, ∀ j : Fin d, ((s : ℕ) ^ (j.1 + 1)) • x j = x j := by
    intro s hs j
    obtain ⟨_, hs_mod⟩ := Subsemigroup.mem_congrOneSemigroup_iff.mp hs
    have hj_dvd : (c j : ℕ) ∣ (m : ℕ) := by
      rw [hm_val]
      exact Finset.dvd_prod_of_mem (fun i : Fin d ↦ (c i : ℕ)) (Finset.mem_univ j)
    rw [hx_eq j]
    exact pow_nsmul_rat_eq_self_nat (j.1 + 1) (hs_mod.of_dvd hj_dvd)
  let B : Set (UnitAddTorus (Fin d)) := {y | y + x ∈ A}
  have hB_closed : IsClosed B := hA_closed.preimage (continuous_id.add continuous_const)
  have hB_inv : ∀ s ∈ Sm, ∀ y ∈ B, (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • y j) ∈ B := by
    intro s hs y hy
    obtain ⟨hsS, _⟩ := Subsemigroup.mem_congrOneSemigroup_iff.mp hs
    change (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • y j) + x ∈ A
    have heq : (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • y j) + x =
        fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • (y + x) j := by
      ext j
      simp only [Pi.add_apply, smul_add, hfix s hs j]
    rw [heq]
    exact hA_inv s hsS (y + x) hy
  have h0_acc : AccPt (0 : UnitAddTorus (Fin d)) (𝓟 B) := by
    rw [accPt_iff_nhds]
    intro U hU
    have hcont : ContinuousAt (fun z : UnitAddTorus (Fin d) ↦ z - x) x :=
      (continuous_id.sub continuous_const).continuousAt
    have hpre : (fun z : UnitAddTorus (Fin d) ↦ z - x) ⁻¹' U ∈ 𝓝 x :=
      hcont.preimage_mem_nhds (by simpa using hU)
    obtain ⟨z, ⟨hzU, hzA⟩, hzx⟩ := accPt_iff_nhds.mp hx_acc _ hpre
    refine ⟨z - x, ⟨hzU, ?_⟩, sub_ne_zero.mpr hzx⟩
    change (z - x) + x ∈ A
    rwa [sub_add_cancel]
  obtain ⟨j, hj⟩ := exists_axis_circle_subset_of_zero_accPt hSm_nl hB_closed hB_inv h0_acc
  refine ⟨j, fun t ↦ ?_⟩
  have hmem : Pi.single j t + x ∈ A := hj t
  rwa [add_comm] at hmem

private lemma isClosed_derivedSet_torus {d : ℕ} (A : Set (UnitAddTorus (Fin d))) :
    IsClosed {x : UnitAddTorus (Fin d) | AccPt x (𝓟 A)} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, accPt_iff_nhds, not_forall, not_exists,
    not_and] at hx
  obtain ⟨U, hU_nhds, hU_no⟩ := hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨ε, hε, fun y hy hy_acc ↦ ?_⟩
  have hy_nhds : Metric.ball x ε \ {x} ∈ 𝓝 y := by
    by_cases hyx : y = x
    · subst hyx
      exfalso
      obtain ⟨z, ⟨hzb, hzA⟩, hzy⟩ :=
        accPt_iff_nhds.mp hy_acc (Metric.ball y ε) (Metric.ball_mem_nhds y hε)
      exact hU_no z ⟨hball hzb, hzA⟩ hzy
    · exact (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hy, hyx⟩
  obtain ⟨z, ⟨⟨hzb, hzx⟩, hzA⟩, _⟩ := accPt_iff_nhds.mp hy_acc _ hy_nhds
  exact hU_no z ⟨hball hzb, hzA⟩ hzx

private lemma finite_nsmul_eq_zero_unitAddCircle {m : ℕ} (hm : 0 < m) :
    {w : UnitAddCircle | m • w = 0}.Finite := by
  have hsub : {w : UnitAddCircle | m • w = 0} ⊆
      Set.range fun r : Fin m ↦ (((r.1 : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) := by
    intro w hw
    obtain ⟨t, ht_mem, rfl⟩ := AddCircle.eq_coe_Ico w
    simp only [Set.mem_Ico] at ht_mem
    simp only [Set.mem_ofPred_eq, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hw
    obtain ⟨k, hk⟩ := hw
    rw [nsmul_eq_mul, zsmul_one] at hk
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hk_nonneg : (0 : ℤ) ≤ k := by
      have h0 : (0 : ℝ) ≤ (k : ℝ) := by rw [hk]; exact mul_nonneg hmR.le ht_mem.1
      exact_mod_cast h0
    have hk_lt : k < (m : ℤ) := by
      have hlt : (k : ℝ) < (m : ℝ) := by
        rw [hk]
        calc (m : ℝ) * t < (m : ℝ) * 1 := mul_lt_mul_of_pos_left ht_mem.2 hmR
          _ = (m : ℝ) := mul_one _
      exact Int.cast_lt.mp (by simpa using hlt)
    refine ⟨⟨k.toNat, by omega⟩, ?_⟩
    have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
      exact_mod_cast this
    dsimp only
    congr 1
    rw [hk_cast, hk, mul_div_cancel_left₀ _ hmR.ne']
  exact (Set.finite_range _).subset hsub

private lemma accPt_pow_nsmul_of_accPt {d : ℕ} {s : ℕ+} {A : Set (UnitAddTorus (Fin d))}
    (hA_inv : ∀ x ∈ A, (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • x j) ∈ A)
    {x : UnitAddTorus (Fin d)} (hx : AccPt x (𝓟 A)) :
    AccPt (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • x j) (𝓟 A) := by
  let T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) :=
    fun y j ↦ ((s : ℕ) ^ (j.1 + 1)) • y j
  have hT_cont : Continuous T :=
    continuous_pi fun j ↦ (continuous_const_smul _).comp (continuous_apply j)
  by_contra hnot
  simp only [accPt_iff_nhds, not_forall, not_exists, not_and] at hnot
  obtain ⟨V, hV_nhds, hV_no⟩ := hnot
  have hfib_fin : (T ⁻¹' {T x}).Finite := by
    have hsub : T ⁻¹' {T x} ⊆
        Set.pi Set.univ fun j : Fin d ↦
          (fun w : UnitAddCircle ↦ x j + w) ''
            {w : UnitAddCircle | ((s : ℕ) ^ (j.1 + 1)) • w = 0} := by
      intro y hy
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
      intro j _
      refine ⟨y j - x j, ?_, add_sub_cancel _ _⟩
      simp only [Set.mem_ofPred_eq, smul_sub, sub_eq_zero]
      exact congr_fun hy j
    exact (Set.Finite.pi fun j ↦
      (finite_nsmul_eq_zero_unitAddCircle (Nat.pow_pos s.pos)).image _).subset hsub
  let U : Set (UnitAddTorus (Fin d)) := (T ⁻¹' V) \ ((T ⁻¹' {T x}) \ {x})
  have hU_nhds : U ∈ 𝓝 x := by
    have h1 : T ⁻¹' V ∈ 𝓝 x := hT_cont.continuousAt.preimage_mem_nhds hV_nhds
    have h2 : (((T ⁻¹' {T x}) \ {x})ᶜ) ∈ 𝓝 x :=
      ((hfib_fin.sdiff).isClosed.isOpen_compl).mem_nhds (by simp)
    simpa [U, Set.sdiff_eq] using Filter.inter_mem h1 h2
  obtain ⟨y, ⟨hyU, hyA⟩, hyx⟩ := accPt_iff_nhds.mp hx U hU_nhds
  have hyV : T y ∈ V := hyU.1
  have hTy_ne : T y ≠ T x := fun heq ↦ hyU.2 ⟨heq, hyx⟩
  exact hV_no (T y) ⟨hyV, hA_inv y hyA⟩ hTy_ne

private lemma infinite_univ_unitAddCircle : (Set.univ : Set UnitAddCircle).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((1 / ((n + 2 : ℕ) : ℝ) : ℝ) : UnitAddCircle)) ?_ fun _ ↦ Set.mem_univ _
  intro m n hmn
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hmn
  obtain ⟨z, hz⟩ := hmn
  rw [zsmul_one] at hz
  have hm_b (k : ℕ) : 0 < 1 / ((k + 2 : ℕ) : ℝ) ∧ 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
    ⟨by positivity,
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k + 2))⟩
  have hz0 : z = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hle : |(z : ℝ)| ≤ 1 / 2 := by
      rw [hz, abs_le]; constructor <;> linarith [hm_b m, hm_b n]
    linarith
  subst hz0
  simp only [Int.cast_zero, one_div] at hz
  have hinv : ((m + 2 : ℕ) : ℝ)⁻¹ = ((n + 2 : ℕ) : ℝ)⁻¹ := by linarith
  have hcast : ((m + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := inv_injective hinv
  have hnat : m + 2 = n + 2 := Nat.cast_injective hcast
  omega

/-- **Existence of a rational-anchored coordinate circle in closed infinite invariant sets**:
if $S \le \mathbb{N}_+$ is non-lacunary and $A \subseteq \mathbb{T}^d$ is a closed infinite
subset invariant under $(s, s^2, \dots, s^d)$ ($s \in S$), then there exist a rational point
$x \in \mathbb{T}^d$ (with denominators coprime to $S$) and an index $j : \mathrm{Fin}\,d$ such
that $x + \{t e_j : t \in \mathbb{T}\} \subseteq A$. -/
theorem exists_rat_add_axis_circle_subset_of_infinite {d : ℕ} {S : Subsemigroup ℕ+}
    (hS : S.IsNonLacunary) {A : Set (UnitAddTorus (Fin d))} (hA_closed : IsClosed A)
    (hA_inf : A.Infinite)
    (hA_inv : ∀ s ∈ S, ∀ x ∈ A, (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • x j) ∈ A) :
    ∃ x : UnitAddTorus (Fin d), IsRationalWithDenominatorsCoprimeTo (S : Set ℕ+) x ∧
      ∃ j : Fin d, ∀ t : UnitAddCircle, x + Pi.single j t ∈ A := by
  let A' : Set (UnitAddTorus (Fin d)) := {x | AccPt x (𝓟 A)}
  have hA'_ne : A'.Nonempty := hA_inf.exists_accPt_principal
  have hA'_closed : IsClosed A' := isClosed_derivedSet_torus A
  have hA'_inv : ∀ s ∈ S, ∀ x ∈ A', (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • x j) ∈ A' :=
    fun s hs _ hx ↦ accPt_pow_nsmul_of_accPt (hA_inv s hs) hx
  let ℓ : Fin d → ℕ+ := fun j ↦ ⟨j.1 + 1, Nat.succ_pos j.1⟩
  obtain ⟨x, hxA', hx_rat⟩ :=
    exists_rat_coprime_mem_of_isClosed_pow_invariant hS ℓ hA'_ne hA'_closed hA'_inv
  exact ⟨x, hx_rat, exists_rat_add_axis_circle_subset hS hA_closed hA_inv hx_rat hxA'⟩

/-- **Weyl--Furstenberg polynomial density theorem**: let $S \le \mathbb{N}_+$ be a non-lacunary
subsemigroup and $P \in \mathbb{R}[X]$ be a real polynomial having at least one irrational
coefficient of degree $\ge 1$. Then $\{P(s) \bmod 1 : s \in S\}$ is dense in `UnitAddCircle`. -/
theorem dense_image_semigroup_polynomial_eval_unitAddCircle
    {S : Subsemigroup ℕ+} (hS : S.IsNonLacunary)
    {P : Polynomial ℝ} (hP : ∃ l : ℕ, 1 ≤ l ∧ Irrational (P.coeff l)) :
    Dense {x : UnitAddCircle | ∃ s ∈ S, x = ((P.eval ((s : ℕ) : ℝ) : ℝ) : UnitAddCircle)} := by
  obtain ⟨l₀, hl₀_pos, hl₀_irr⟩ := hP
  have hl₀_le : l₀ ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hl₀_irr.ne_zero
  let d : ℕ := P.natDegree
  have hd : 1 ≤ d := hl₀_pos.trans hl₀_le
  let jIrr : Fin d := ⟨l₀ - 1, by omega⟩
  have hjIrr_val : jIrr.1 + 1 = l₀ := by dsimp only [jIrr]; omega
  let c : Fin d → ℝ := fun j ↦ P.coeff (j.1 + 1)
  have hc_irr : Irrational (c jIrr) := by
    dsimp only [c]; rw [hjIrr_val]; exact hl₀_irr
  have hP_eval : ∀ r : ℝ, P.eval r = P.coeff 0 + ∑ j : Fin d, c j * r ^ (j.1 + 1) := by
    intro r
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun m ↦ P.coeff (m + 1) * r ^ (m + 1)) d).symm
  let γ : ℕ+ → UnitAddTorus (Fin d) :=
    fun s ↦ UnitAddTorus.torusMk fun j : Fin d ↦ c j * ((s : ℕ) : ℝ) ^ (j.1 + 1)
  let O : Set (UnitAddTorus (Fin d)) := γ '' (S : Set ℕ+)
  let A : Set (UnitAddTorus (Fin d)) := closure O
  have hA_closed : IsClosed A := isClosed_closure
  have hA_inv : ∀ s ∈ S, ∀ x ∈ A, (fun j : Fin d ↦ ((s : ℕ) ^ (j.1 + 1)) • x j) ∈ A := by
    intro s hs x hx
    let T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) :=
      fun z j ↦ ((s : ℕ) ^ (j.1 + 1)) • z j
    have hT_cont : Continuous T :=
      continuous_pi fun j ↦ (continuous_const_smul _).comp (continuous_apply j)
    have hT_sub : T '' O ⊆ O := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨s * t, S.mul_mem hs ht, ?_⟩
      ext j
      dsimp only [T, γ]
      simp only [UnitAddTorus.torusMk_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul,
        PNat.mul_coe, Nat.cast_mul, Nat.cast_pow, mul_pow]
      congr 1
      ring
    exact Set.mem_of_subset_of_mem (closure_mono hT_sub)
      (image_closure_subset_closure_image hT_cont ⟨x, hx, rfl⟩)
  have hA_inf : A.Infinite := by
    let proj : UnitAddTorus (Fin d) → UnitAddCircle := fun z ↦ z jIrr
    have hproj_cont : Continuous proj := continuous_apply jIrr
    let e : ℕ+ := ⟨jIrr.1 + 1, Nat.succ_pos _⟩
    have he : (e : ℕ) = jIrr.1 + 1 := rfl
    let S_pow : Subsemigroup ℕ+ := S.powSemigroup e
    have hSpow_nl : S_pow.IsNonLacunary := hS.powSemigroup e
    have hdense_proj :
        Dense {w : UnitAddCircle | ∃ u ∈ S_pow, w = (((u : ℕ) : ℝ) * c jIrr : UnitAddCircle)} :=
      UnitAddCircle.dense_mul_of_isNonLacunary_of_irrational hSpow_nl hc_irr
    have hproj_sub :
        {w : UnitAddCircle | ∃ u ∈ S_pow, w = (((u : ℕ) : ℝ) * c jIrr : UnitAddCircle)} ⊆
          proj '' O := by
      rintro w ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨γ s, ⟨s, hs, rfl⟩, ?_⟩
      dsimp only [proj, γ]
      simp only [UnitAddTorus.torusMk_apply]
      congr 1
      rw [PNat.pow_coe, he, Nat.cast_pow, mul_comm]
    have hproj_A_univ : proj '' A = Set.univ := by
      have hcl_eq : closure (proj '' O) = Set.univ :=
        Set.eq_univ_of_univ_subset (hdense_proj.closure_eq ▸ closure_mono hproj_sub)
      have hsub1 : proj '' O ⊆ proj '' A := Set.image_mono subset_closure
      have hclosed_im : IsClosed (proj '' A) := (hA_closed.isCompact.image hproj_cont).isClosed
      exact Set.eq_univ_of_univ_subset (hcl_eq ▸ closure_minimal hsub1 hclosed_im)
    have him_inf : (proj '' A).Infinite := hproj_A_univ.symm ▸ infinite_univ_unitAddCircle
    exact him_inf.of_image proj
  obtain ⟨x, _, j₀, hj₀⟩ :=
    exists_rat_add_axis_circle_subset_of_infinite hS hA_closed hA_inf hA_inv
  let f : UnitAddTorus (Fin d) → UnitAddCircle :=
    fun z ↦ ((P.coeff 0 : ℝ) : UnitAddCircle) + ∑ j : Fin d, z j
  have hf_cont : Continuous f := by
    have hsum_cont : Continuous fun z : UnitAddTorus (Fin d) ↦ ∑ j : Fin d, z j := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert j s _ ih =>
        simp only [Finset.sum_insert ‹j ∉ s›]
        exact (continuous_apply j).add ih
    exact continuous_const.add hsum_cont
  have hf_image :
      f '' O ⊆ {y : UnitAddCircle | ∃ s ∈ S, y = ((P.eval ((s : ℕ) : ℝ) : ℝ) : UnitAddCircle)} := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s, hs, ?_⟩
    dsimp only [f, γ]
    rw [hP_eval ((s : ℕ) : ℝ), AddCircle.coe_add]
    congr 1
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert j s' hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, AddCircle.coe_add, UnitAddTorus.torusMk_apply,
        ih]
  rw [dense_iff_closure_eq]
  ext α
  simp only [Set.mem_univ, iff_true]
  let t : UnitAddCircle := α - ((P.coeff 0 : ℝ) : UnitAddCircle) - ∑ j : Fin d, x j
  have hwA : x + Pi.single j₀ t ∈ A := hj₀ t
  have hfw : f (x + Pi.single j₀ t) = α := by
    dsimp only [f, t]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hsingle :
        ∑ j : Fin d,
          Pi.single j₀ (α - ((P.coeff 0 : ℝ) : UnitAddCircle) - ∑ j : Fin d, x j) j =
        α - ((P.coeff 0 : ℝ) : UnitAddCircle) - ∑ j : Fin d, x j := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        exact Pi.single_eq_of_ne hj _
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    rw [hsingle]
    abel
  have hα_cl : α ∈ closure (f '' O) := by
    rw [← hfw]
    exact image_closure_subset_closure_image hf_cont ⟨x + Pi.single j₀ t, hwA, rfl⟩
  exact closure_mono hf_image hα_cl

end PolynomialDensityMain

end Papers.arxiv_2406_01353
