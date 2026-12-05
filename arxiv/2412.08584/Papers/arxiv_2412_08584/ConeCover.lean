module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Kaymakov, D. S. Malyshev, "Efficient
   search of a minimum tree on points in a space with the $l_1$-norm", arXiv:2412.08584,
   https://arxiv.org/abs/2412.08584. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08584.Defs
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yao Simplicial Cone Covering in the $l_1$-Norm (`arXiv:2412.08584`)

This module constructs the finite family of $d$-simplicial cones $\Upsilon_d(s) =
\{R_{d,\alpha,i}(s)\}$ and their $d \times d$ constraint matrices $A_{d,\alpha,i}$ from Section 2
(`main.tex:132–151`) for every fixed dimension $d \ge 2$, using $d$ rounds of full barycentric
subdivision of the standard $(d - 1)$-simplex (following Yao [Y82]).

Each round of full barycentric subdivision multiplies the generator matrix $V$ on the right by
$P_\sigma B$ (where $P_\sigma$ is a permutation matrix and $B_{ij} = \frac{1}{j+1}\mathbf{1}_{i\le
j}$) and the constraint matrix $A = V^{-1}$ on the left by $B^{-1} P_\sigma^{-1}$, shrinking the
$l_1$-diameter of the normalized simplex generators by a factor of $\frac{d - 1}{d}$. After $d$
rounds, the diameter is at most $2 ((d - 1) / d)^d \le 2 e^{-1} < 1$, which implies the strict
$l_1$-proximity property for every cone.

## Main definitions

* `ConeIdx`: finite index type `Fin d → Equiv.Perm (Fin d)` of size $(d!)^d$ per orthant.
* `yaoMat`: the $d \times d$ matrix $A_{d,\alpha,i}$ defining cone $R_{d,\alpha,i}(s)$.
* `yaoCone`: the $d$-simplicial cone $R_{d,\alpha,i}(s) = \mathrm{coneOfMatrix}(A_{d,\alpha,i}, s)$.

## Main results

* `yaoMat_negSignVec`: central symmetry $A_{d,-\alpha,i} = -A_{d,\alpha,i}$.
* `yaoCone_subset_orthant`: every cone $R_{d,\alpha,i}(s)$ is contained in $Ort_{d,\alpha}(s)$.
* `exists_mem_yaoCone_of_mem_orthant`, `exists_mem_yaoCone`: the cones cover each orthant and all
  of $\mathbb{R}^d$.
* `yaoCone_hasStrictProximity`, `yaoCone_hasProximity`: for $d \ge 2$, every cone
  $R_{d,\alpha,i}(s)$ satisfies both the strict and weak $l_1$-proximity properties relative to
  $s$.
-/

public section

namespace Papers.arxiv_2412_08584

/-! ### Barycentric subdivision matrices and exact inverses -/

/-- Upper-triangular barycentric averaging matrix: column `j` averages the first `j + 1` basis
vectors with weight `1 / (j + 1)`. -/
noncomputable def baryMat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i ≤ j then (1 : ℝ) / (j.1 + 1 : ℝ) else 0

/-- Exact bidiagonal inverse of `baryMat d`: row `i` has `i + 1` on the diagonal and `-(i + 1)`
on the superdiagonal `(i, i + 1)`. -/
noncomputable def baryInv (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    if i = j then (i.1 + 1 : ℝ)
    else if j.1 = i.1 + 1 then -((i.1 + 1 : ℝ))
    else 0

/-- Permutation matrix with `(i, j)`-entry `1` iff `i = σ j`. -/
def permMat {d : ℕ} (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private theorem baryMat_nonneg (d : ℕ) (i j : Fin d) : 0 ≤ baryMat d i j := by
  unfold baryMat
  simp only [Matrix.of_apply]
  split_ifs
  · positivity
  · exact le_rfl

private theorem permMat_nonneg {d : ℕ} (σ : Equiv.Perm (Fin d)) (i j : Fin d) :
    0 ≤ permMat σ i j := by
  unfold permMat
  simp only [Matrix.of_apply]
  split_ifs <;> norm_num

private theorem permMat_mul_inv {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permMat σ * permMat σ⁻¹ = 1 := by
  ext i k
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · have h1 : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
    rw [h1]
    simp only [↓reduceIte, one_mul]
    by_cases hik : i = k
    · subst hik
      simp
    · have hne : σ⁻¹ i ≠ σ⁻¹ k := fun h => hik (σ⁻¹.injective h)
      simp [hik]
  · intro j _ hj
    have hne : i ≠ σ j := fun h => hj (by rw [h]; exact (σ.symm_apply_apply j).symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem permMat_inv_mul {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permMat σ⁻¹ * permMat σ = 1 := by
  simpa using permMat_mul_inv σ⁻¹

private theorem mul_permMat_apply {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin d)) (i j : Fin d) :
    (V * permMat σ) i j = V i (σ j) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem permMat_inv_mulVec {d : ℕ} (σ : Equiv.Perm (Fin d)) (v : Fin d → ℝ) (i : Fin d) :
    (permMat σ⁻¹).mulVec v i = v (σ i) := by
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · have h1 : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
    rw [h1]
    simp
  · intro j _ hj
    have hne : i ≠ σ⁻¹ j := fun h => hj (by rw [h]; exact (σ.apply_symm_apply j).symm)
    split_ifs with h
    · exact absurd h hne
    · simp
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem baryMat_mul_baryInv (d : ℕ) : baryMat d * baryInv d = 1 := by
  ext i k
  simp only [Matrix.mul_apply, baryMat, baryInv, Matrix.of_apply, Matrix.one_apply]
  by_cases hk0 : k.1 = 0
  · rw [Finset.sum_eq_single k]
    · have hik : i ≤ k ↔ i = k := by
        constructor
        · intro h
          exact Fin.ext (by change i.1 ≤ k.1 at h; omega)
        · intro h
          exact h ▸ le_rfl
      simp only [↓reduceIte, hik, hk0, Nat.cast_zero, zero_add, div_one, mul_one]
    · intro j _ hjk
      have hne : k.1 ≠ j.1 + 1 := by omega
      simp [hjk, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · obtain ⟨m, hkz⟩ : ∃ m, k.1 = m + 1 := Nat.exists_eq_succ_of_ne_zero hk0
    let j₁ : Fin d := ⟨m, by omega⟩
    have hj₁_ne : j₁ ≠ k := by
      intro h
      have := congrArg Fin.val h
      simp only [j₁] at this
      omega
    have hsum :
        ∑ x : Fin d, (if i ≤ x then (1 : ℝ) / ((x : ℕ) + 1) else 0) *
            (if x = k then ((x : ℕ) + 1 : ℝ) else if (k : ℕ) = (x : ℕ) + 1
              then -((x : ℕ) + 1 : ℝ) else 0) =
          (if i ≤ j₁ then (1 : ℝ) / (m + 1 : ℝ) else 0) * (-((m + 1 : ℝ))) +
            (if i ≤ k then (1 : ℝ) / (m + 2 : ℝ) else 0) * (m + 2 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j₁, k} : Finset (Fin d)))]
      · rw [Finset.sum_pair hj₁_ne]
        have hm2 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by
          push_cast
          ring
        simp only [hj₁_ne, ↓reduceIte, j₁, hkz]
        rw [hm2]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hxk : x ≠ k := hx.2
        have hxm : k.1 ≠ x.1 + 1 := by
          intro h
          apply hx.1
          exact Fin.ext (by simp [j₁]; omega)
        simp [hxk, hxm]
    rw [hsum]
    have hm1_pos : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2_pos : (m : ℝ) + 2 ≠ 0 := by positivity
    by_cases hlt : i.1 ≤ m
    · have hi1 : i ≤ j₁ := hlt
      have hi2 : i ≤ k := by
        change i.1 ≤ k.1
        omega
      have hik : i ≠ k := fun h => by
        have := congrArg Fin.val h
        omega
      simp only [hi1, hi2, hik, ↓reduceIte]
      field_simp
      ring
    · by_cases heq : i.1 = m + 1
      · have hi1 : ¬ i ≤ j₁ := by
          change ¬ i.1 ≤ m
          omega
        have hi2 : i ≤ k := by
          change i.1 ≤ k.1
          omega
        have hik : i = k := Fin.ext (by omega)
        subst hik
        simp only [hi1, le_rfl, ↓reduceIte, zero_mul, zero_add]
        field_simp
      · have hi1 : ¬ i ≤ j₁ := by
          change ¬ i.1 ≤ m
          omega
        have hi2 : ¬ i ≤ k := by
          change ¬ i.1 ≤ k.1
          omega
        have hik : i ≠ k := fun h => by
          have := congrArg Fin.val h
          omega
        simp [hi1, hi2, hik]

private theorem baryInv_mul_baryMat (d : ℕ) : baryInv d * baryMat d = 1 := by
  ext i k
  simp only [Matrix.mul_apply, baryInv, baryMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hsucc : i.1 + 1 < d
  · let j₂ : Fin d := ⟨i.1 + 1, hsucc⟩
    have hj₂_ne : i ≠ j₂ := by
      intro h
      have := congrArg Fin.val h
      simp only [j₂] at this
      omega
    have hsum :
        ∑ x : Fin d, (if i = x then ((i : ℕ) + 1 : ℝ)
            else if (x : ℕ) = (i : ℕ) + 1 then -((i : ℕ) + 1 : ℝ) else 0) *
            (if x ≤ k then (1 : ℝ) / ((k : ℕ) + 1) else 0) =
          ((i : ℕ) + 1 : ℝ) * (if i ≤ k then (1 : ℝ) / ((k : ℕ) + 1) else 0) +
            (-((i : ℕ) + 1 : ℝ)) * (if j₂ ≤ k then (1 : ℝ) / ((k : ℕ) + 1) else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j₂} : Finset (Fin d)))]
      · rw [Finset.sum_pair hj₂_ne]
        simp [hj₂_ne, j₂]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hix : i ≠ x := Ne.symm hx.1
        have hxs : x.1 ≠ i.1 + 1 := fun h => hx.2 (Fin.ext h)
        simp [hix, hxs]
    rw [hsum]
    by_cases hlt : k.1 < i.1
    · have hi : ¬ i ≤ k := by
        change ¬ i.1 ≤ k.1
        omega
      have hj : ¬ j₂ ≤ k := by
        change ¬ i.1 + 1 ≤ k.1
        omega
      have hik : i ≠ k := fun h => by
        have := congrArg Fin.val h
        omega
      simp [hi, hj, hik]
    · by_cases heq : i.1 = k.1
      · have hik : i = k := Fin.ext heq
        subst hik
        have hj : ¬ j₂ ≤ i := by
          change ¬ i.1 + 1 ≤ i.1
          omega
        simp only [le_rfl, hj, ↓reduceIte, mul_zero, add_zero]
        have hi_pos : (i.1 : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      · have hi : i ≤ k := by
          change i.1 ≤ k.1
          omega
        have hj : j₂ ≤ k := by
          change i.1 + 1 ≤ k.1
          omega
        have hik : i ≠ k := fun h => heq (congrArg Fin.val h)
        simp only [hi, hj, hik, ↓reduceIte]
        ring
  · rw [Finset.sum_eq_single i]
    · have hik : i ≤ k ↔ i = k := by
        constructor
        · intro h
          exact Fin.ext (by change i.1 ≤ k.1 at h; omega)
        · intro h
          exact h ▸ le_rfl
      by_cases heq : i = k
      · subst heq
        simp only [↓reduceIte, le_rfl]
        have hi_pos : (i.1 : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      · simp [hik, heq]
    · intro x _ hxi
      have hix : i ≠ x := Ne.symm hxi
      have hxs : x.1 ≠ i.1 + 1 := by omega
      simp [hix, hxs]
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem baryInv_mulVec_nonneg_of_antitone {d : ℕ} {c : Fin d → ℝ}
    (hnonneg : ∀ i, 0 ≤ c i) (hanti : Antitone c) (i : Fin d) :
    0 ≤ (baryInv d).mulVec c i := by
  simp only [Matrix.mulVec, dotProduct, baryInv, Matrix.of_apply]
  by_cases hsucc : i.1 + 1 < d
  · let j₂ : Fin d := ⟨i.1 + 1, hsucc⟩
    have hj₂_ne : i ≠ j₂ := by
      intro h
      have := congrArg Fin.val h
      simp only [j₂] at this
      omega
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j₂} : Finset (Fin d)))]
    · rw [Finset.sum_pair hj₂_ne]
      simp only [↓reduceIte, hj₂_ne, j₂]
      have hle : c j₂ ≤ c i := hanti (by change i.1 ≤ i.1 + 1; omega)
      have hpos : (0 : ℝ) ≤ (i.1 : ℝ) + 1 := by positivity
      nlinarith
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hix : i ≠ x := Ne.symm hx.1
      have hxs : x.1 ≠ i.1 + 1 := fun h => hx.2 (Fin.ext h)
      simp [hix, hxs]
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      exact mul_nonneg (by positivity) (hnonneg i)
    · intro x _ hxi
      have hix : i ≠ x := Ne.symm hxi
      have hxs : x.1 ≠ i.1 + 1 := by omega
      simp [hix, hxs]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-! ### Iterative barycentric subdivision and simplex diameter contraction -/

/-- One-step barycentric generator update `V ↦ V * P_σ * B`. -/
noncomputable def subdivGen {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  V * permMat σ * baryMat d

/-- One-step barycentric constraint update `A ↦ B⁻¹ * P_σ⁻¹ * A`. -/
noncomputable def subdivMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  baryInv d * permMat σ⁻¹ * A

/-- `l₁`-distance between columns `a` and `b` of a matrix `V`. -/
def colL1Dist {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) : ℝ :=
  ∑ i : Fin d, |V i a - V i b|

private theorem colL1Dist_comm {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    colL1Dist V a b = colL1Dist V b a := by
  unfold colL1Dist
  refine Finset.sum_congr rfl fun i _ => abs_sub_comm (V i a) (V i b)

private theorem subdivGen_apply {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin d)) (i k : Fin d) :
    subdivGen V σ i k =
      ((1 : ℝ) / (k.1 + 1 : ℝ)) * ∑ j ∈ Finset.Iic k, V i (σ j) := by
  unfold subdivGen
  rw [Matrix.mul_apply]
  have h1 :
      ∑ x : Fin d, (V * permMat σ) i x * baryMat d x k =
        ∑ x : Fin d, if x ≤ k then V i (σ x) * ((1 : ℝ) / (k.1 + 1 : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_permMat_apply]
    unfold baryMat
    simp only [Matrix.of_apply]
    split_ifs <;> ring
  rw [h1, ← Finset.sum_filter, Finset.mul_sum]
  have hfilt : Finset.univ.filter (fun x : Fin d => x ≤ k) = Finset.Iic k := by
    ext x
    simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem subdivGen_nonneg {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (σ : Equiv.Perm (Fin d)) (i k : Fin d) :
    0 ≤ subdivGen V σ i k := by
  rw [subdivGen_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hV i (σ j))

private theorem card_Iic_fin {d : ℕ} (k : Fin d) :
    (Finset.Iic k).card = k.1 + 1 := by
  rw [Fin.card_Iic]

private theorem subdivGen_col_sum {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hsum : ∀ j, ∑ i : Fin d, V i j = 1) (σ : Equiv.Perm (Fin d)) (k : Fin d) :
    ∑ i : Fin d, subdivGen V σ i k = 1 := by
  simp_rw [subdivGen_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hsum, Finset.sum_const, card_Iic_fin, nsmul_eq_mul, mul_one]
  push_cast
  have hk_pos : (k.1 : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem subdivGen_colL1Dist_le {d : ℕ} (hd : 1 ≤ d) {V : Matrix (Fin d) (Fin d) ℝ}
    {D : ℝ} (hD : 0 ≤ D) (hdist : ∀ a b, colL1Dist V a b ≤ D)
    (σ : Equiv.Perm (Fin d)) (a b : Fin d) :
    colL1Dist (subdivGen V σ) a b ≤ ((d - 1 : ℝ) / (d : ℝ)) * D := by
  have hstep : ∀ u v : Fin d, u ≤ v →
      colL1Dist (subdivGen V σ) u v ≤ ((d - 1 : ℝ) / (d : ℝ)) * D := by
    intro u v huv
    have ha_pos : (0 : ℝ) < (u.1 : ℝ) + 1 := by positivity
    have hb_pos : (0 : ℝ) < (v.1 : ℝ) + 1 := by positivity
    have hdiff : ∀ i : Fin d,
        subdivGen V σ i v - subdivGen V σ i u =
          ((1 : ℝ) / (v.1 + 1 : ℝ)) *
            ∑ j ∈ Finset.Ioc u v,
              ((1 : ℝ) / (u.1 + 1 : ℝ)) * ∑ r ∈ Finset.Iic u, (V i (σ j) - V i (σ r)) := by
      intro i
      have hsplit :
          Finset.Iic v = Finset.Iic u ∪ Finset.Ioc u v := by
        ext x
        simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]
        constructor
        · intro hx
          by_cases hxu : x ≤ u
          · exact Or.inl hxu
          · exact Or.inr ⟨lt_of_not_ge hxu, hx⟩
        · rintro (h | ⟨_, h⟩)
          · exact le_trans h huv
          · exact h
      have hdisj : Disjoint (Finset.Iic u) (Finset.Ioc u v) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Iic] at hx1
        simp only [Finset.mem_Ioc] at hx2
        exact not_lt_of_ge hx1 hx2.1
      have hW_v : subdivGen V σ i v = ((1 : ℝ) / (v.1 + 1 : ℝ)) *
          ((∑ j ∈ Finset.Iic u, V i (σ j)) + ∑ j ∈ Finset.Ioc u v, V i (σ j)) := by
        rw [subdivGen_apply, hsplit, Finset.sum_union hdisj]
      have hW_u : ∑ j ∈ Finset.Iic u, V i (σ j) = ((u.1 : ℝ) + 1) * subdivGen V σ i u := by
        rw [subdivGen_apply]
        have ha_ne : (u.1 : ℝ) + 1 ≠ 0 := ne_of_gt ha_pos
        field_simp
      have hcard_Ioc : (Finset.Ioc u v).card = v.1 - u.1 := by
        rw [Fin.card_Ioc]
      have hcard_cast : ((Finset.Ioc u v).card : ℝ) = (v.1 : ℝ) - (u.1 : ℝ) := by
        rw [hcard_Ioc, Nat.cast_sub huv]
      have hinner : ∀ j ∈ Finset.Ioc u v,
          ((1 : ℝ) / (u.1 + 1 : ℝ)) * ∑ r ∈ Finset.Iic u, (V i (σ j) - V i (σ r)) =
            V i (σ j) - subdivGen V σ i u := by
        intro j _
        rw [Finset.sum_sub_distrib, Finset.sum_const, card_Iic_fin, nsmul_eq_mul, hW_u]
        push_cast
        have ha_ne : (u.1 : ℝ) + 1 ≠ 0 := ne_of_gt ha_pos
        field_simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard_cast, hW_v, hW_u]
      have hb_ne : (v.1 : ℝ) + 1 ≠ 0 := ne_of_gt hb_pos
      field_simp
      ring
    have hbound : colL1Dist (subdivGen V σ) u v ≤
        ((1 : ℝ) / (v.1 + 1 : ℝ)) * ∑ j ∈ Finset.Ioc u v,
          ((1 : ℝ) / (u.1 + 1 : ℝ)) * ∑ r ∈ Finset.Iic u, colL1Dist V (σ j) (σ r) := by
      rw [colL1Dist_comm]
      unfold colL1Dist
      calc
        ∑ i : Fin d, |subdivGen V σ i v - subdivGen V σ i u|
            = ∑ i : Fin d, |((1 : ℝ) / (v.1 + 1 : ℝ)) *
                ∑ j ∈ Finset.Ioc u v, ((1 : ℝ) / (u.1 + 1 : ℝ)) *
                  ∑ r ∈ Finset.Iic u, (V i (σ j) - V i (σ r))| :=
              Finset.sum_congr rfl fun i _ => by rw [hdiff i]
        _ ≤ ∑ i : Fin d, ((1 : ℝ) / (v.1 + 1 : ℝ)) *
              ∑ j ∈ Finset.Ioc u v, ((1 : ℝ) / (u.1 + 1 : ℝ)) *
                ∑ r ∈ Finset.Iic u, |V i (σ j) - V i (σ r)| := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (v.1 + 1 : ℝ))]
              gcongr
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (u.1 + 1 : ℝ))]
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
        _ = ((1 : ℝ) / (v.1 + 1 : ℝ)) * ∑ j ∈ Finset.Ioc u v,
              ((1 : ℝ) / (u.1 + 1 : ℝ)) * ∑ r ∈ Finset.Iic u,
                ∑ i : Fin d, |V i (σ j) - V i (σ r)| := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum, Finset.sum_comm]
    have hD_bound :
        ((1 : ℝ) / (v.1 + 1 : ℝ)) * ∑ j ∈ Finset.Ioc u v,
          ((1 : ℝ) / (u.1 + 1 : ℝ)) * ∑ r ∈ Finset.Iic u, colL1Dist V (σ j) (σ r) ≤
          (((v.1 : ℝ) - (u.1 : ℝ)) / ((v.1 : ℝ) + 1)) * D := by
      have hinner : ∀ j ∈ Finset.Ioc u v,
          ((1 : ℝ) / (u.1 + 1 : ℝ)) * ∑ r ∈ Finset.Iic u, colL1Dist V (σ j) (σ r) ≤ D := by
        intro j _
        calc
          ((1 : ℝ) / (u.1 + 1 : ℝ)) * ∑ r ∈ Finset.Iic u, colL1Dist V (σ j) (σ r)
              ≤ ((1 : ℝ) / (u.1 + 1 : ℝ)) * ∑ _r ∈ Finset.Iic u, D := by
                gcongr
                exact hdist _ _
          _ = D := by
                rw [Finset.sum_const, card_Iic_fin, nsmul_eq_mul]
                push_cast
                have ha_ne : (u.1 : ℝ) + 1 ≠ 0 := ne_of_gt ha_pos
                field_simp
      calc
        ((1 : ℝ) / (v.1 + 1 : ℝ)) * ∑ j ∈ Finset.Ioc u v,
            ((1 : ℝ) / (u.1 + 1 : ℝ)) * ∑ r ∈ Finset.Iic u, colL1Dist V (σ j) (σ r)
            ≤ ((1 : ℝ) / (v.1 + 1 : ℝ)) * ∑ _j ∈ Finset.Ioc u v, D := by
              gcongr with j hj
              exact hinner j hj
        _ = (((v.1 : ℝ) - (u.1 : ℝ)) / ((v.1 : ℝ) + 1)) * D := by
              rw [Finset.sum_const, Fin.card_Ioc, nsmul_eq_mul, Nat.cast_sub huv]
              ring
    have hfrac : ((v.1 : ℝ) - (u.1 : ℝ)) / ((v.1 : ℝ) + 1) ≤ ((d - 1 : ℝ) / (d : ℝ)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      rw [div_le_div_iff₀ hb_pos hd_pos]
      have hv_lt : (v.1 : ℝ) + 1 ≤ (d : ℝ) := by
        exact_mod_cast v.2
      have hu_nonneg : (0 : ℝ) ≤ (u.1 : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact hbound.trans (hD_bound.trans (mul_le_mul_of_nonneg_right hfrac hD))
  rcases le_total a b with hab | hba
  · exact hstep a b hab
  · rw [colL1Dist_comm]
    exact hstep b a hba

/-- Iterate `subdivGen` over `m` permutations. -/
noncomputable def iterSubdivGen (d : ℕ) :
    ∀ m : ℕ, (Fin m → Equiv.Perm (Fin d)) → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | m + 1, σs =>
      subdivGen (iterSubdivGen d m (fun i => σs i.castSucc)) (σs (Fin.last m))

/-- Iterate `subdivMat` over `m` permutations. -/
noncomputable def iterSubdivMat (d : ℕ) :
    ∀ m : ℕ, (Fin m → Equiv.Perm (Fin d)) → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | m + 1, σs =>
      subdivMat (iterSubdivMat d m (fun i => σs i.castSucc)) (σs (Fin.last m))

private theorem iterSubdivMat_mul_gen (d : ℕ) :
    ∀ (m : ℕ) (σs : Fin m → Equiv.Perm (Fin d)),
      iterSubdivMat d m σs * iterSubdivGen d m σs = 1
  | 0, _ => by simp [iterSubdivMat, iterSubdivGen]
  | m + 1, σs => by
      simp only [iterSubdivMat, iterSubdivGen, subdivMat, subdivGen]
      have ih := iterSubdivMat_mul_gen d m (fun i => σs i.castSucc)
      calc
        baryInv d * permMat (σs (Fin.last m))⁻¹ * iterSubdivMat d m (fun i => σs i.castSucc) *
            (iterSubdivGen d m (fun i => σs i.castSucc) * permMat (σs (Fin.last m)) * baryMat d)
            = baryInv d * (permMat (σs (Fin.last m))⁻¹ *
                ((iterSubdivMat d m (fun i => σs i.castSucc) *
                  iterSubdivGen d m (fun i => σs i.castSucc)) * permMat (σs (Fin.last m)))) *
                baryMat d := by simp only [Matrix.mul_assoc]
        _ = baryInv d * (permMat (σs (Fin.last m))⁻¹ * permMat (σs (Fin.last m))) * baryMat d := by
              rw [ih, Matrix.one_mul]
        _ = baryInv d * baryMat d := by rw [permMat_inv_mul, Matrix.mul_one]
        _ = 1 := baryInv_mul_baryMat d

private theorem iterSubdivGen_mul_mat (d : ℕ) :
    ∀ (m : ℕ) (σs : Fin m → Equiv.Perm (Fin d)),
      iterSubdivGen d m σs * iterSubdivMat d m σs = 1
  | 0, _ => by simp [iterSubdivMat, iterSubdivGen]
  | m + 1, σs => by
      simp only [iterSubdivMat, iterSubdivGen, subdivMat, subdivGen]
      have ih := iterSubdivGen_mul_mat d m (fun i => σs i.castSucc)
      calc
        iterSubdivGen d m (fun i => σs i.castSucc) * permMat (σs (Fin.last m)) * baryMat d *
            (baryInv d * permMat (σs (Fin.last m))⁻¹ * iterSubdivMat d m (fun i => σs i.castSucc))
            = iterSubdivGen d m (fun i => σs i.castSucc) * (permMat (σs (Fin.last m)) *
                ((baryMat d * baryInv d) * permMat (σs (Fin.last m))⁻¹)) *
                iterSubdivMat d m (fun i => σs i.castSucc) := by simp only [Matrix.mul_assoc]
        _ = iterSubdivGen d m (fun i => σs i.castSucc) *
              (permMat (σs (Fin.last m)) * permMat (σs (Fin.last m))⁻¹) *
              iterSubdivMat d m (fun i => σs i.castSucc) := by
              rw [baryMat_mul_baryInv, Matrix.one_mul]
        _ = iterSubdivGen d m (fun i => σs i.castSucc) *
              iterSubdivMat d m (fun i => σs i.castSucc) := by
              rw [permMat_mul_inv, Matrix.mul_one]
        _ = 1 := ih

private theorem iterSubdivGen_nonneg (d : ℕ) :
    ∀ (m : ℕ) (σs : Fin m → Equiv.Perm (Fin d)) (i j : Fin d),
      0 ≤ iterSubdivGen d m σs i j
  | 0, _, i, j => by
      simp only [iterSubdivGen, Matrix.one_apply]
      split_ifs <;> norm_num
  | m + 1, σs, i, j =>
      subdivGen_nonneg (iterSubdivGen_nonneg d m (fun k => σs k.castSucc)) _ i j

private theorem iterSubdivGen_col_sum (d : ℕ) :
    ∀ (m : ℕ) (σs : Fin m → Equiv.Perm (Fin d)) (j : Fin d),
      ∑ i : Fin d, iterSubdivGen d m σs i j = 1
  | 0, _, j => by
      simp only [iterSubdivGen, Matrix.one_apply]
      simp
  | m + 1, σs, j =>
      subdivGen_col_sum (iterSubdivGen_col_sum d m (fun k => σs k.castSucc)) _ j

private theorem colL1Dist_one_le_two (d : ℕ) (a b : Fin d) :
    colL1Dist (1 : Matrix (Fin d) (Fin d) ℝ) a b ≤ 2 := by
  unfold colL1Dist
  calc
    ∑ i : Fin d, |(1 : Matrix (Fin d) (Fin d) ℝ) i a - (1 : Matrix (Fin d) (Fin d) ℝ) i b|
        ≤ ∑ i : Fin d,
            (|(1 : Matrix (Fin d) (Fin d) ℝ) i a| + |(1 : Matrix (Fin d) (Fin d) ℝ) i b|) :=
          Finset.sum_le_sum fun i _ => abs_sub _ _
    _ = (∑ i : Fin d, |(1 : Matrix (Fin d) (Fin d) ℝ) i a|) +
          (∑ i : Fin d, |(1 : Matrix (Fin d) (Fin d) ℝ) i b|) := Finset.sum_add_distrib
    _ = 1 + 1 := by
          have hone : ∀ k : Fin d, ∑ i : Fin d, |(1 : Matrix (Fin d) (Fin d) ℝ) i k| = 1 := by
            intro k
            rw [Finset.sum_eq_single k]
            · simp
            · intro i _ hik
              simp [hik]
            · intro h
              exact absurd (Finset.mem_univ _) h
          rw [hone a, hone b]
    _ = 2 := by norm_num

private theorem iterSubdivGen_colL1Dist_le {d : ℕ} (hd : 1 ≤ d) :
    ∀ (m : ℕ) (σs : Fin m → Equiv.Perm (Fin d)) (a b : Fin d),
      colL1Dist (iterSubdivGen d m σs) a b ≤ 2 * ((d - 1 : ℝ) / (d : ℝ)) ^ m
  | 0, _, a, b => by
      simpa [iterSubdivGen] using colL1Dist_one_le_two d a b
  | m + 1, σs, a, b => by
      have hd_nonneg : (0 : ℝ) ≤ (d - 1 : ℝ) / (d : ℝ) := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        have h2 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        positivity
      have hD : 0 ≤ 2 * ((d - 1 : ℝ) / (d : ℝ)) ^ m := by positivity
      have hstep := subdivGen_colL1Dist_le hd hD
        (iterSubdivGen_colL1Dist_le hd m (fun k => σs k.castSucc)) (σs (Fin.last m)) a b
      calc
        colL1Dist (iterSubdivGen d (m + 1) σs) a b
            ≤ ((d - 1 : ℝ) / (d : ℝ)) * (2 * ((d - 1 : ℝ) / (d : ℝ)) ^ m) := hstep
        _ = 2 * ((d - 1 : ℝ) / (d : ℝ)) ^ (m + 1) := by ring

private theorem exists_iterSubdivMat_nonneg (d : ℕ) :
    ∀ (m : ℕ) (v : Fin d → ℝ), (∀ i, 0 ≤ v i) →
      ∃ σs : Fin m → Equiv.Perm (Fin d), ∀ i, 0 ≤ (iterSubdivMat d m σs).mulVec v i
  | 0, v, hv => ⟨Fin.elim0, fun i => by simpa [iterSubdivMat] using hv i⟩
  | m + 1, v, hv => by
      obtain ⟨σs, hσs⟩ := exists_iterSubdivMat_nonneg d m v hv
      let c : Fin d → ℝ := (iterSubdivMat d m σs).mulVec v
      let τ : Equiv.Perm (Fin d) := Tuple.sortDesc c
      let σs' : Fin (m + 1) → Equiv.Perm (Fin d) :=
        Fin.snoc (α := fun _ => Equiv.Perm (Fin d)) σs τ
      refine ⟨σs', fun i => ?_⟩
      simp only [iterSubdivMat, σs', Fin.snoc_last, subdivMat]
      have hcast : (fun k : Fin m =>
          Fin.snoc (α := fun _ => Equiv.Perm (Fin d)) σs τ k.castSucc) = σs := by
        ext k
        simp [Fin.snoc_castSucc]
      rw [hcast, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hcomp : (permMat τ⁻¹).mulVec c = c ∘ τ := by
        ext k
        exact permMat_inv_mulVec τ c k
      change 0 ≤ (baryInv d).mulVec ((permMat τ⁻¹).mulVec c) i
      rw [hcomp]
      exact baryInv_mulVec_nonneg_of_antitone (fun k => hσs (τ k)) (Tuple.antitone_sortDesc c) i

private theorem two_mul_sub_div_pow_lt_one {d : ℕ} (hd : 2 ≤ d) :
    2 * ((d - 1 : ℝ) / (d : ℝ)) ^ d < 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h1 : (d - 1 : ℝ) / (d : ℝ) = (-((1 : ℝ) / (d : ℝ))) + 1 := by
    field_simp
    ring
  have hnonneg : (0 : ℝ) ≤ (d - 1 : ℝ) / (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    positivity
  have hle_exp : (d - 1 : ℝ) / (d : ℝ) ≤ Real.exp (-((1 : ℝ) / (d : ℝ))) := by
    rw [h1]
    exact Real.add_one_le_exp _
  have hpow : ((d - 1 : ℝ) / (d : ℝ)) ^ d ≤ (Real.exp (-((1 : ℝ) / (d : ℝ)))) ^ d :=
    pow_le_pow_left₀ hnonneg hle_exp d
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (d : ℝ) * (-((1 : ℝ) / (d : ℝ))) = -1 := by
    field_simp
  rw [hmul, Real.exp_neg] at hpow
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hinv_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hexp_gt
  linarith

/-! ### Strict proximity from small simplex diameter -/

private theorem hasStrictProximity_of_simplex_diam_lt_one {d : ℕ}
    {V A : Matrix (Fin d) (Fin d) ℝ} {D : ℝ}
    (hVA : V * A = 1)
    (hV_nonneg : ∀ i j, 0 ≤ V i j)
    (hV_sum : ∀ j, ∑ i : Fin d, V i j = 1)
    (hD_lt : D < 1)
    (hV_diam : ∀ a b, colL1Dist V a b ≤ D)
    (s : Point d) :
    HasStrictProximity s (coneOfMatrix A s) := by
  refine ⟨self_mem_coneOfMatrix A s, fun p hp q hq hps hqs => ?_⟩
  have hstep : ∀ x y : Point d,
      x ∈ coneOfMatrix A s → y ∈ coneOfMatrix A s →
      x ≠ s → y ≠ s → dist s x ≤ dist s y → dist x y < dist s y := by
    intro x y hx hy hxs hys hle
    let dx : Fin d → ℝ := fun i => x i - s i
    let dy : Fin d → ℝ := fun i => y i - s i
    let cx : Fin d → ℝ := A.mulVec dx
    let cy : Fin d → ℝ := A.mulVec dy
    have hcx_nonneg : ∀ j, 0 ≤ cx j := hx
    have hcy_nonneg : ∀ j, 0 ≤ cy j := hy
    have hdx_eq : dx = V.mulVec cx := by
      change dx = V.mulVec (A.mulVec dx)
      rw [Matrix.mulVec_mulVec, hVA, Matrix.one_mulVec]
    have hdy_eq : dy = V.mulVec cy := by
      change dy = V.mulVec (A.mulVec dy)
      rw [Matrix.mulVec_mulVec, hVA, Matrix.one_mulVec]
    have hdx_nonneg : ∀ i, 0 ≤ dx i := fun i => by
      rw [hdx_eq, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hV_nonneg i j) (hcx_nonneg j)
    have hdy_nonneg : ∀ i, 0 ≤ dy i := fun i => by
      rw [hdy_eq, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hV_nonneg i j) (hcy_nonneg j)
    have hnorm_x : dist s x = ∑ j : Fin d, cx j := by
      rw [dist_comm, point_dist_eq_sum_abs]
      calc
        ∑ i : Fin d, |x i - s i| = ∑ i : Fin d, dx i :=
          Finset.sum_congr rfl fun i _ => abs_of_nonneg (hdx_nonneg i)
        _ = ∑ i : Fin d, ∑ j : Fin d, V i j * cx j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hdx_eq, Matrix.mulVec, dotProduct]
        _ = ∑ j : Fin d, (∑ i : Fin d, V i j) * cx j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        _ = ∑ j : Fin d, cx j := by simp_rw [hV_sum, one_mul]
    have hnorm_y : dist s y = ∑ j : Fin d, cy j := by
      rw [dist_comm, point_dist_eq_sum_abs]
      calc
        ∑ i : Fin d, |y i - s i| = ∑ i : Fin d, dy i :=
          Finset.sum_congr rfl fun i _ => abs_of_nonneg (hdy_nonneg i)
        _ = ∑ i : Fin d, ∑ j : Fin d, V i j * cy j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hdy_eq, Matrix.mulVec, dotProduct]
        _ = ∑ j : Fin d, (∑ i : Fin d, V i j) * cy j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        _ = ∑ j : Fin d, cy j := by simp_rw [hV_sum, one_mul]
    have hnx_pos : 0 < dist s x := dist_pos.mpr (Ne.symm hxs)
    have hny_pos : 0 < dist s y := dist_pos.mpr (Ne.symm hys)
    let wx : Fin d → ℝ := fun j => cx j / dist s x
    let wy : Fin d → ℝ := fun j => cy j / dist s y
    have hwx_nonneg : ∀ j, 0 ≤ wx j := fun j => div_nonneg (hcx_nonneg j) hnx_pos.le
    have hwy_nonneg : ∀ j, 0 ≤ wy j := fun j => div_nonneg (hcy_nonneg j) hny_pos.le
    have hwx_sum : ∑ j : Fin d, wx j = 1 := by
      simp only [wx, ← Finset.sum_div, ← hnorm_x]
      exact div_self (ne_of_gt hnx_pos)
    have hwy_sum : ∑ j : Fin d, wy j = 1 := by
      simp only [wy, ← Finset.sum_div, ← hnorm_y]
      exact div_self (ne_of_gt hny_pos)
    let xhat : Fin d → ℝ := V.mulVec wx
    let yhat : Fin d → ℝ := V.mulVec wy
    have hxhat_nonneg : ∀ i, 0 ≤ xhat i := fun i => by
      change 0 ≤ V.mulVec wx i
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hV_nonneg i j) (hwx_nonneg j)
    have hyhat_nonneg : ∀ i, 0 ≤ yhat i := fun i => by
      change 0 ≤ V.mulVec wy i
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hV_nonneg i j) (hwy_nonneg j)
    have hyhat_sum : ∑ i : Fin d, yhat i = 1 := by
      calc
        ∑ i : Fin d, ∑ j : Fin d, V i j * wy j
            = ∑ j : Fin d, (∑ i : Fin d, V i j) * wy j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        _ = ∑ j : Fin d, wy j := by simp_rw [hV_sum, one_mul]
        _ = 1 := hwy_sum
    have hdx_scale : ∀ i, dx i = dist s x * xhat i := by
      intro i
      change dx i = dist s x * V.mulVec wx i
      rw [hdx_eq, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [wx]
      have hne : dist s x ≠ 0 := ne_of_gt hnx_pos
      field_simp
    have hdy_scale : ∀ i, dy i = dist s y * yhat i := by
      intro i
      change dy i = dist s y * V.mulVec wy i
      rw [hdy_eq, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [wy]
      have hne : dist s y ≠ 0 := ne_of_gt hny_pos
      field_simp
    have hhat_dist : ∑ i : Fin d, |yhat i - xhat i| ≤ D := by
      have hrew : ∀ i : Fin d,
          yhat i - xhat i =
            ∑ a : Fin d, ∑ b : Fin d, wx a * wy b * (V i b - V i a) := by
        intro i
        have h1 : yhat i = ∑ a : Fin d, ∑ b : Fin d, wx a * wy b * V i b := by
          simp only [yhat, Matrix.mulVec, dotProduct]
          calc
            ∑ b : Fin d, V i b * wy b
                = (∑ a : Fin d, wx a) * ∑ b : Fin d, wy b * V i b := by
                  rw [hwx_sum, one_mul]
                  refine Finset.sum_congr rfl fun b _ => mul_comm _ _
            _ = ∑ a : Fin d, ∑ b : Fin d, wx a * wy b * V i b := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => by ring
        have h2 : xhat i = ∑ a : Fin d, ∑ b : Fin d, wx a * wy b * V i a := by
          simp only [xhat, Matrix.mulVec, dotProduct]
          calc
            ∑ a : Fin d, V i a * wx a
                = ∑ a : Fin d, wx a * V i a * ∑ b : Fin d, wy b := by
                  rw [hwy_sum]
                  refine Finset.sum_congr rfl fun a _ => by ring
            _ = ∑ a : Fin d, ∑ b : Fin d, wx a * wy b * V i a := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => by ring
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      calc
        ∑ i : Fin d, |yhat i - xhat i|
            = ∑ i : Fin d, |∑ a : Fin d, ∑ b : Fin d, wx a * wy b * (V i b - V i a)| :=
              Finset.sum_congr rfl fun i _ => by rw [hrew i]
        _ ≤ ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d,
              wx a * wy b * |V i b - V i a| := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hwx_nonneg a) (hwy_nonneg b))]
        _ = ∑ a : Fin d, ∑ b : Fin d, wx a * wy b * colL1Dist V b a := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              unfold colL1Dist
              rw [Finset.mul_sum]
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, wx a * wy b * D := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              exact mul_le_mul_of_nonneg_left (hV_diam b a)
                (mul_nonneg (hwx_nonneg a) (hwy_nonneg b))
        _ = D := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hwy_sum, mul_one, hwx_sum, one_mul]
    have hdist_le : dist x y ≤ (dist s y - dist s x) + dist s x * D := by
      rw [dist_comm, point_dist_eq_sum_abs]
      have hcoord : ∀ i : Fin d,
          y i - x i = (dist s y - dist s x) * yhat i + dist s x * (yhat i - xhat i) := by
        intro i
        have : y i - x i = dy i - dx i := by
          simp only [dx, dy]
          ring
        rw [this, hdx_scale i, hdy_scale i]
        ring
      calc
        ∑ i : Fin d, |y i - x i|
            ≤ ∑ i : Fin d, ((dist s y - dist s x) * yhat i + dist s x * |yhat i - xhat i|) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [hcoord i]
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hle),
                abs_of_nonneg (hyhat_nonneg i), abs_mul, abs_of_nonneg hnx_pos.le]
        _ = (dist s y - dist s x) * (∑ i : Fin d, yhat i) +
              dist s x * ∑ i : Fin d, |yhat i - xhat i| := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (dist s y - dist s x) + dist s x * D := by
              rw [hyhat_sum, mul_one]
              gcongr
    nlinarith
  rcases le_total (dist s p) (dist s q) with hle | hle
  · rw [max_eq_right hle]
    exact hstep p q hp hq hps hqs hle
  · rw [max_eq_left hle, dist_comm]
    exact hstep q p hq hp hqs hps hle

/-! ### Yao simplicial cone family $\Upsilon_d(s)$ over all $2^d$ orthants -/

/-- Index type for the $k_d = (d!)^d$ simplicial cones subdividing each orthant. -/
abbrev ConeIdx (d : ℕ) : Type := Fin d → Equiv.Perm (Fin d)

/-- Cardinality $k_d = (d!)^d$ of the cone cover per orthant. -/
@[expose] def coneCountPerOrthant (d : ℕ) : ℕ :=
  (Nat.factorial d) ^ d

/-- `ConeIdx d` has cardinality `(d!)^d`. -/
theorem card_coneIdx (d : ℕ) : Fintype.card (ConeIdx d) = coneCountPerOrthant d := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, coneCountPerOrthant]

/-- Diagonal sign matrix `D_α = diag(α_1, ..., α_d)`. -/
noncomputable def signDiag {d : ℕ} (α : Fin d → Sign) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i => (α i).toReal

private theorem signDiag_mul_self {d : ℕ} (α : Fin d → Sign) :
    signDiag α * signDiag α = 1 := by
  ext i j
  simp only [signDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
    Sign.toReal_mul_self]

private theorem signDiag_negSignVec {d : ℕ} (α : Fin d → Sign) :
    signDiag (negSignVec α) = -signDiag α := by
  ext i j
  simp only [signDiag, negSignVec_apply, Matrix.diagonal_apply, Matrix.neg_apply,
    Sign.toReal_neg_sign]
  split_ifs <;> simp

/-- Constraint matrix $A_{d,\alpha,i}$ for the Yao simplicial cone $R_{d,\alpha,i}(s)$
(`main.tex:148–151`). -/
noncomputable def yaoMat (d : ℕ) (α : Fin d → Sign) (idx : ConeIdx d) :
    Matrix (Fin d) (Fin d) ℝ :=
  iterSubdivMat d d idx * signDiag α

/-- Simplicial cone $R_{d,\alpha,i}(s) = \{x \in \mathbb{R}^d \mid A_{d,\alpha,i}(x - s) \ge 0\}$
(`main.tex:148–151`). -/
@[expose] noncomputable def yaoCone (d : ℕ) (α : Fin d → Sign) (idx : ConeIdx d) (s : Point d) :
    Set (Point d) :=
  coneOfMatrix (yaoMat d α idx) s

/-- Exact central symmetry $A_{d,-\alpha,i} = -A_{d,\alpha,i}$ (`main.tex:151`). -/
theorem yaoMat_negSignVec (d : ℕ) (α : Fin d → Sign) (idx : ConeIdx d) :
    yaoMat d (negSignVec α) idx = -yaoMat d α idx := by
  unfold yaoMat
  rw [signDiag_negSignVec, Matrix.mul_neg]

/-- Exact central symmetry of cones:
$y \in R_{d,\alpha,i}(x) \iff x \in R_{d,-\alpha,i}(y)$ (`main.tex:183`). -/
theorem mem_yaoCone_neg_iff (d : ℕ) (α : Fin d → Sign) (idx : ConeIdx d) (x y : Point d) :
    y ∈ yaoCone d α idx x ↔ x ∈ yaoCone d (negSignVec α) idx y := by
  unfold yaoCone
  rw [yaoMat_negSignVec]
  exact mem_coneOfMatrix_neg_iff (yaoMat d α idx) x y

/-- Every Yao cone $R_{d,\alpha,i}(s)$ is contained in its parent orthant $Ort_{d,\alpha}(s)$. -/
theorem yaoCone_subset_orthant (d : ℕ) (α : Fin d → Sign) (idx : ConeIdx d) (s : Point d) :
    yaoCone d α idx s ⊆ orthant α s := by
  intro x hx i
  have h1 : ∀ j, 0 ≤ (iterSubdivMat d d idx).mulVec
      ((signDiag α).mulVec (fun k => x k - s k)) j := by
    intro j
    rw [Matrix.mulVec_mulVec]
    exact hx j
  have h2 : (signDiag α).mulVec (fun k => x k - s k) =
      (iterSubdivGen d d idx).mulVec
        ((iterSubdivMat d d idx).mulVec ((signDiag α).mulVec (fun k => x k - s k))) := by
    rw [Matrix.mulVec_mulVec, iterSubdivGen_mul_mat, Matrix.one_mulVec]
  have h3 : (signDiag α).mulVec (fun k => x k - s k) i = (α i).toReal * (x i - s i) := by
    simp [signDiag, Matrix.mulVec_diagonal]
  rw [← h3, h2, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (iterSubdivGen_nonneg d d idx i j) (h1 j)

/-- The cones $\{R_{d,\alpha,i}(s)\}_{i \in \mathrm{ConeIdx}\, d}$ cover $Ort_{d,\alpha}(s)$. -/
theorem exists_mem_yaoCone_of_mem_orthant (d : ℕ) (α : Fin d → Sign) {s x : Point d}
    (hx : x ∈ orthant α s) :
    ∃ idx : ConeIdx d, x ∈ yaoCone d α idx s := by
  let v : Fin d → ℝ := fun i => (α i).toReal * (x i - s i)
  obtain ⟨idx, hidx⟩ := exists_iterSubdivMat_nonneg d d v hx
  refine ⟨idx, fun i => ?_⟩
  have hv : (signDiag α).mulVec (fun k => x k - s k) = v := by
    ext k
    simp [signDiag, Matrix.mulVec_diagonal, v]
  unfold yaoMat
  rw [← Matrix.mulVec_mulVec, hv]
  exact hidx i

/-- The full Yao family $\{R_{d,\alpha,i}(s)\}_{\alpha, i}$ covers $\mathbb{R}^d$. -/
theorem exists_mem_yaoCone (d : ℕ) (s x : Point d) :
    ∃ (α : Fin d → Sign) (idx : ConeIdx d), x ∈ yaoCone d α idx s := by
  obtain ⟨α, hα⟩ := exists_mem_orthant s x
  obtain ⟨idx, hidx⟩ := exists_mem_yaoCone_of_mem_orthant d α hα
  exact ⟨α, idx, hidx⟩

/-- For every $d \ge 2$, every Yao cone $R_{d,\alpha,i}(s)$ satisfies the strict $l_1$-proximity
property relative to $s$ (`main.tex:136`). -/
theorem yaoCone_hasStrictProximity {d : ℕ} (hd : 2 ≤ d) (α : Fin d → Sign)
    (idx : ConeIdx d) (s : Point d) :
    HasStrictProximity s (yaoCone d α idx s) := by
  let V := iterSubdivGen d d idx
  let A := iterSubdivMat d d idx
  let D : ℝ := 2 * ((d - 1 : ℝ) / (d : ℝ)) ^ d
  have hprox0 : HasStrictProximity (mkPoint 0) (coneOfMatrix A (mkPoint 0)) :=
    hasStrictProximity_of_simplex_diam_lt_one (iterSubdivGen_mul_mat d d idx)
      (iterSubdivGen_nonneg d d idx) (iterSubdivGen_col_sum d d idx)
      (two_mul_sub_div_pow_lt_one hd) (iterSubdivGen_colL1Dist_le (by omega) d idx) (mkPoint 0)
  refine ⟨self_mem_coneOfMatrix _ s, fun p hp q hq hps hqs => ?_⟩
  let f : Point d → Point d := fun x =>
    mkPoint (fun i => (α i).toReal * (x i - s i))
  have hf_dist : ∀ x y : Point d, dist (f x) (f y) = dist x y := by
    intro x y
    rw [point_dist_eq_sum_abs, point_dist_eq_sum_abs]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, mkPoint_apply]
    have hfac : (α i).toReal * (x i - s i) - (α i).toReal * (y i - s i) =
        (α i).toReal * (x i - y i) := by ring
    rw [hfac, abs_mul, Sign.abs_toReal, one_mul]
  have hf_s : f s = mkPoint 0 := by
    ext i
    simp [f]
  have hf_mem : ∀ x : Point d, x ∈ yaoCone d α idx s → f x ∈ coneOfMatrix A (mkPoint 0) := by
    intro x hx i
    have hvec : (fun j : Fin d => f x j - mkPoint 0 j) =
        (signDiag α).mulVec (fun j => x j - s j) := by
      ext j
      simp [f, signDiag, Matrix.mulVec_diagonal]
    rw [hvec, Matrix.mulVec_mulVec]
    exact hx i
  have hfp_ne : f p ≠ mkPoint 0 := by
    intro h
    apply hps
    rw [← dist_eq_zero, ← hf_dist, h, hf_s, dist_self]
  have hfq_ne : f q ≠ mkPoint 0 := by
    intro h
    apply hqs
    rw [← dist_eq_zero, ← hf_dist, h, hf_s, dist_self]
  have hlt := hprox0.2 (f p) (hf_mem p hp) (f q) (hf_mem q hq) hfp_ne hfq_ne
  rwa [← hf_s, hf_dist, hf_dist, hf_dist] at hlt

/-- For every $d \ge 2$, every Yao cone $R_{d,\alpha,i}(s)$ satisfies the $l_1$-proximity property
relative to $s$ (`main.tex:126–127, 136`). -/
theorem yaoCone_hasProximity {d : ℕ} (hd : 2 ≤ d) (α : Fin d → Sign)
    (idx : ConeIdx d) (s : Point d) :
    HasProximity s (yaoCone d α idx s) :=
  (yaoCone_hasStrictProximity hd α idx s).hasProximity

end Papers.arxiv_2412_08584
