module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Joseph Cooper, Kareem Jaber,
   Raul Marquez, Steven J. Miller, "Variants of Conway Checkers and k-nacci Jumping",
   arXiv:2408.08856, https://arxiv.org/abs/2408.08856. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2408_08856.Defs
public import Papers.arxiv_2408_08856.Knacci
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Taxicab Pagoda Functions and Upper Bounds for Conway Checkers

This module formalizes the taxicab pagoda function, initial board energy formulas, Conway's
classical row-5 impossibility proof, and the upper bounds on attainable rows and single-square
checker counts from Bruda, Cooper, Jaber, Marquez, and Miller, *Variants of Conway Checkers and
$k$-nacci Jumping* (`arXiv:2408.08856`):

* `taxicabPagoda` and `isPagodaFunction_taxicabPagoda`: the standard taxicab pagoda function
  $p(x) = \phi_k^{-d(x, T)}$ on $\mathbb{Z}^d$ (Sections 3 and 4).
* `summable_initialBoard_taxicabPagoda`, `boardEnergy_initialBoard_taxicabPagoda_of_nonneg`,
  `boardEnergy_initialBoard_taxicabPagoda_eq_knacciConstant`, and
  `boardEnergy_initialBoard_taxicabPagoda_lt`: exact initial board energy formulas and strict
  upper bounds across all dimensions $d \ge 1$ and target squares $T \in \mathbb{Z}^d$
  (Equations (3.1), (4.30), and (4.55)–(4.57)).
* `conway_initial_energy_five` and `conway_not_rowAttainable_five`: Section 3, Conway's solution
  showing row $5$ is unattainable in the classical $(1, 2, 2)$-game.
* `row_one_checkers_le_floor` and `not_reachable_row_one_floor_add_one`: Lemma 4.4 upper bound on
  the number of checkers placed in row $1$ of the $(m, k, 1)$-game.
* `rowAttainable_le_upperBound`, `maxRowAttainable_le_upperBound`, `logb_goldenRatio_dimFactor`,
  `maxRowAttainable_one_two_le`, `maxRowAttainable_one_le_one`, and `maxRowAttainable_one_dim_le`:
  Lemma 4.5 ($d$-dimensional row upper bound), the $k = 2, m = 1$ specialization, and the
  one-dimensional upper bounds.
* `checker_count_le_floor_pow`: Theorem 4.11 upper bound on the number of checkers that can occupy
  a single square in the $(m, k, d)$-game.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_08856

open Finset

/-! ### 1. Standard Taxicab Pagoda Function -/

/-- The standard taxicab pagoda function on $\mathbb{Z}^d$ centered at target square $T$:
$p(x) = \phi_k^{-d(x, T)}$, where $\phi_k$ is the $k$-nacci constant and $d(x, T)$ is the
taxicab distance. -/
noncomputable def taxicabPagoda {d : ℕ} (k : ℕ) (T : Fin d → ℤ) (x : Fin d → ℤ) : ℝ :=
  (knacciConstant k)⁻¹ ^ taxicabDist x T

theorem taxicabPagoda_def {d : ℕ} (k : ℕ) (T x : Fin d → ℤ) :
    taxicabPagoda k T x = (knacciConstant k)⁻¹ ^ taxicabDist x T := by rfl

@[simp]
theorem taxicabPagoda_self {d : ℕ} (k : ℕ) (T : Fin d → ℤ) :
    taxicabPagoda k T T = 1 := by
  rw [taxicabPagoda_def, taxicabDist_self, pow_zero]

theorem taxicabPagoda_pos {d : ℕ} {k : ℕ} (hk : 2 ≤ k) (T x : Fin d → ℤ) :
    0 < taxicabPagoda k T x := by
  rw [taxicabPagoda_def]
  have hpos := knacciConstant_pos hk
  positivity

/-- The standard taxicab weight function $p(x) = \phi_k^{-d(x, T)}$ is a pagoda function for the
$k$-jumping Conway game on $\mathbb{Z}^d$ whenever $k \ge 2$. -/
theorem isPagodaFunction_taxicabPagoda {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} (hk : 2 ≤ k)
    (T : Fin d → ℤ) : IsPagodaFunction k (taxicabPagoda k T) := by
  apply isPagodaFunction_of_step_le
  intro x v hv
  set α := (knacciConstant k)⁻¹
  have hφ_gt1 : 1 < knacciConstant k := one_lt_knacciConstant hk
  have hα_pos : 0 < α := inv_pos.mpr (knacciConstant_pos hk)
  have hα_lt1 : α < 1 := inv_lt_one_of_one_lt₀ hφ_gt1
  have hstep : ∀ j ∈ Finset.range k,
      α ^ taxicabDist (x + (k : ℤ) • v) T * α ^ (k - j) ≤
        taxicabPagoda k T (x + (j : ℤ) • v) := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    rw [taxicabPagoda_def, ← pow_add]
    exact pow_le_pow_of_le_one (le_of_lt hα_pos) (le_of_lt hα_lt1)
      (taxicabDist_add_zsmul_le hv x T j k (le_of_lt hjk))
  have hsum_le := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsum_le
  have hsum_eq : ∑ j ∈ Finset.range k, α ^ (k - j) = 1 := by
    rw [← Finset.sum_range_reflect]
    have hcongr : ∑ j ∈ Finset.range k, α ^ (k - (k - 1 - j)) =
        ∑ j ∈ Finset.range k, α ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < k := Finset.mem_range.mp hj
      congr 1
      omega
    rw [hcongr]
    exact sum_inv_knacciConstant_pow hk
  rw [hsum_eq, mul_one] at hsum_le
  simpa only [taxicabPagoda_def] using hsum_le

/-! ### 2. Infinite Sum Helpers and Initial Board Energy Formulas -/

private def boolProdNatEquivInt : Bool × ℕ ≃ ℤ where
  toFun
    | (false, n) => Int.ofNat n
    | (true, n) => Int.negSucc n
  invFun
    | Int.ofNat n => (false, n)
    | Int.negSucc n => (true, n)
  left_inv := by rintro ⟨false | true, n⟩ <;> rfl
  right_inv := by rintro (n | n) <;> rfl

private def piFinSuccEquiv (r : ℕ) : (Fin (r + 1) → ℤ) ≃ ℤ × (Fin r → ℤ) where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv p := by
    ext
    · simp
    · simp

private lemma summable_and_tsum_prod_mul {ι₁ ι₂ : Type*} {f : ι₁ → ℝ} {g : ι₂ → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι₁ × ι₂ => f p.1 * g p.2) ∧
      (∑' p : ι₁ × ι₂, f p.1 * g p.2) = (∑' a, f a) * (∑' b, g b) := by
  have hsum : Summable (fun p : ι₁ × ι₂ => f p.1 * g p.2) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))).mpr
      ⟨fun a => hg.mul_left (f a), ?_⟩
    simp_rw [tsum_mul_left]
    exact hf.mul_right (∑' b, g b)
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod' (fun a => hg.mul_left (f a))]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]

private lemma summable_and_tsum_bool_prod {g : Bool × ℕ → ℝ}
    (hg0 : ∀ p, 0 ≤ g p)
    (hf : Summable (fun n => g (false, n)))
    (ht : Summable (fun n => g (true, n))) :
    Summable g ∧ (∑' p, g p) = (∑' n, g (false, n)) + (∑' n, g (true, n)) := by
  have hb : ∀ b : Bool, Summable (fun n => g (b, n)) := by
    rintro (_ | _)
    · exact hf
    · exact ht
  have hsum : Summable g :=
    (summable_prod_of_nonneg hg0).mpr ⟨hb, (hasSum_fintype _).summable⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod' hb, tsum_fintype]
  simp [add_comm]

private lemma summable_and_tsum_pow_natAbs_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (c : ℤ) :
    Summable (fun z : ℤ => α ^ (z - c).natAbs) ∧
      (∑' z : ℤ, α ^ (z - c).natAbs) = (1 + α) / (1 - α) := by
  have hshift_eq : (fun z : ℤ => α ^ ((Equiv.addRight c z) - c).natAbs) =
      fun z : ℤ => α ^ z.natAbs := by
    ext z
    simp
  rw [← (Equiv.addRight c).summable_iff, ← (Equiv.addRight c).tsum_eq]
  change Summable (fun z : ℤ => α ^ ((Equiv.addRight c z) - c).natAbs) ∧
    (∑' z : ℤ, α ^ ((Equiv.addRight c z) - c).natAbs) = (1 + α) / (1 - α)
  rw [hshift_eq]
  rw [← boolProdNatEquivInt.summable_iff, ← boolProdNatEquivInt.tsum_eq]
  have hgeom : Summable (fun n : ℕ => α ^ n) := summable_geometric_of_lt_one hα0 hα1
  have hfalse : Summable (fun n : ℕ => α ^ (boolProdNatEquivInt (false, n)).natAbs) := by
    simpa [boolProdNatEquivInt] using hgeom
  have htrue_eq : (fun n : ℕ => α ^ (boolProdNatEquivInt (true, n)).natAbs) =
      fun n : ℕ => α * α ^ n := by
    ext n
    simp [boolProdNatEquivInt, pow_succ']
  have htrue : Summable (fun n : ℕ => α ^ (boolProdNatEquivInt (true, n)).natAbs) := by
    rw [htrue_eq]
    exact hgeom.mul_left α
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_bool_prod
    (fun p => pow_nonneg hα0 (boolProdNatEquivInt p).natAbs) hfalse htrue
  refine ⟨hsum, ?_⟩
  rw [htsum]
  have h1 : (∑' n : ℕ, α ^ (boolProdNatEquivInt (false, n)).natAbs) = (1 - α)⁻¹ := by
    simpa [boolProdNatEquivInt] using tsum_geometric_of_lt_one hα0 hα1
  have h2 : (∑' n : ℕ, α ^ (boolProdNatEquivInt (true, n)).natAbs) = α * (1 - α)⁻¹ := by
    rw [htrue_eq, tsum_mul_left, tsum_geometric_of_lt_one hα0 hα1]
  rw [h1, h2]
  have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  field_simp [hne]

private lemma summable_halfLineWeight {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (c : ℤ) :
    Summable (fun z : ℤ => if z ≤ 0 then α ^ (z - c).natAbs else 0) := by
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_)
    (summable_and_tsum_pow_natAbs_sub hα0 hα1 c).1
  · split_ifs
    · exact pow_nonneg hα0 _
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact pow_nonneg hα0 _

private lemma tsum_halfLineWeight_of_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    (∑' z : ℤ, if z ≤ 0 then α ^ (z - (n : ℤ)).natAbs else 0) = α ^ n / (1 - α) := by
  let e : Bool × ℕ ≃ ℤ := boolProdNatEquivInt.trans (Equiv.neg ℤ)
  rw [← e.tsum_eq]
  have hgeom : Summable (fun j : ℕ => α ^ j) := summable_geometric_of_lt_one hα0 hα1
  have hfalse_eq :
      (fun j : ℕ => if e (false, j) ≤ 0 then α ^ (e (false, j) - (n : ℤ)).natAbs else 0) =
        fun j : ℕ => α ^ n * α ^ j := by
    ext j
    have hle : e (false, j) ≤ 0 := by
      change -(j : ℤ) ≤ 0
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
    have habs : (e (false, j) - (n : ℤ)).natAbs = n + j := by
      change (-(j : ℤ) - (n : ℤ)).natAbs = n + j
      have hneg : -(j : ℤ) - (n : ℤ) = -((n + j : ℕ) : ℤ) := by push_cast; ring
      rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
    rw [habs, pow_add]
  have htrue_eq :
      (fun j : ℕ => if e (true, j) ≤ 0 then α ^ (e (true, j) - (n : ℤ)).natAbs else 0) =
        fun _ : ℕ => (0 : ℝ) := by
    ext j
    have hnot : ¬ e (true, j) ≤ 0 := by
      change ¬ -(Int.negSucc j) ≤ 0
      omega
    exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
  have hfalse : Summable (fun j : ℕ =>
      if e (false, j) ≤ 0 then α ^ (e (false, j) - (n : ℤ)).natAbs else 0) := by
    rw [hfalse_eq]
    exact hgeom.mul_left (α ^ n)
  have htrue : Summable (fun j : ℕ =>
      if e (true, j) ≤ 0 then α ^ (e (true, j) - (n : ℤ)).natAbs else 0) := by
    rw [htrue_eq]
    exact summable_zero
  have hbp := summable_and_tsum_bool_prod
    (g := fun p => if e p ≤ 0 then α ^ (e p - (n : ℤ)).natAbs else 0)
    (fun p => by
      split_ifs
      · exact pow_nonneg hα0 _
      · exact le_rfl)
    hfalse htrue
  rw [hbp.2, hfalse_eq, htrue_eq, tsum_zero, add_zero, tsum_mul_left,
    tsum_geometric_of_lt_one hα0 hα1, div_eq_mul_inv]

private lemma tsum_halfLineWeight_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c : ℤ) :
    (∑' z : ℤ, if z ≤ 0 then α ^ (z - c).natAbs else 0) < (1 + α) / (1 - α) := by
  have hfull := summable_and_tsum_pow_natAbs_sub (le_of_lt hα0) hα1 c
  rw [← hfull.2]
  refine Summable.tsum_lt_tsum (i := (1 : ℤ)) (fun z => ?_) ?_
    (summable_halfLineWeight (le_of_lt hα0) hα1 c) hfull.1
  · split_ifs
    · exact le_rfl
    · exact pow_nonneg (le_of_lt hα0) _
  · have hnot : ¬ ((1 : ℤ) ≤ 0) := by decide
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    exact pow_pos hα0 _

private lemma summable_and_tsum_pi_pow_taxicabDist {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ (r : ℕ) (c : Fin r → ℤ),
      Summable (fun y : Fin r → ℤ => α ^ taxicabDist y c) ∧
        (∑' y : Fin r → ℤ, α ^ taxicabDist y c) = ((1 + α) / (1 - α)) ^ r
  | 0, c => by
    have hfun : (fun y : Fin 0 → ℤ => α ^ taxicabDist y c) = fun _ => 1 := by
      ext y
      simp [taxicabDist_def]
    rw [hfun]
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]
    simp
  | r + 1, c => by
    obtain ⟨ih_sum, ih_eq⟩ := summable_and_tsum_pi_pow_taxicabDist hα0 hα1 r (fun i => c i.succ)
    obtain ⟨h1_sum, h1_eq⟩ := summable_and_tsum_pow_natAbs_sub hα0 hα1 (c 0)
    have hprod := summable_and_tsum_prod_mul
      (fun z => pow_nonneg hα0 (z - c 0).natAbs)
      (fun y => pow_nonneg hα0 (taxicabDist y (fun i => c i.succ)))
      h1_sum ih_sum
    have hcomp : (fun p : ℤ × (Fin r → ℤ) => α ^ taxicabDist ((piFinSuccEquiv r).symm p) c) =
        fun p : ℤ × (Fin r → ℤ) =>
          α ^ (p.1 - c 0).natAbs * α ^ taxicabDist p.2 (fun i => c i.succ) := by
      ext ⟨z, y⟩
      rw [← pow_add, taxicabDist_def, Fin.sum_univ_succ]
      simp [piFinSuccEquiv, taxicabDist_def]
    rw [← (piFinSuccEquiv r).symm.summable_iff, ← (piFinSuccEquiv r).symm.tsum_eq]
    change Summable (fun p : ℤ × (Fin r → ℤ) => α ^ taxicabDist ((piFinSuccEquiv r).symm p) c) ∧
      (∑' p : ℤ × (Fin r → ℤ), α ^ taxicabDist ((piFinSuccEquiv r).symm p) c) =
        ((1 + α) / (1 - α)) ^ (r + 1)
    rw [hcomp]
    refine ⟨hprod.1, ?_⟩
    rw [hprod.2, h1_eq, ih_eq, pow_succ']

private lemma summable_and_boardEnergy_initialBoard_taxicabPagoda {m k d : ℕ}
    (hk : 2 ≤ k) (hd : 0 < d) (T : Fin d → ℤ) :
    Summable (fun x : Fin d → ℤ => (initialBoard m d x : ℝ) * taxicabPagoda k T x) ∧
      boardEnergy (taxicabPagoda k T) (initialBoard m d) =
        (m : ℝ) *
          (∑' z : ℤ, if z ≤ 0 then (knacciConstant k)⁻¹ ^ (z - T ⟨0, hd⟩).natAbs else 0) *
          ((1 + (knacciConstant k)⁻¹) / (1 - (knacciConstant k)⁻¹)) ^ (d - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  set α := (knacciConstant k)⁻¹
  have hα0 : 0 ≤ α := inv_nonneg.mpr (le_of_lt (knacciConstant_pos hk))
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ (one_lt_knacciConstant hk)
  have hvert := summable_halfLineWeight hα0 hα1 (T 0)
  obtain ⟨hhor_sum, hhor_eq⟩ :=
    summable_and_tsum_pi_pow_taxicabDist hα0 hα1 r (fun i => T i.succ)
  have hprod := summable_and_tsum_prod_mul
    (fun z => by
      split_ifs
      · exact pow_nonneg hα0 _
      · exact le_rfl)
    (fun y => pow_nonneg hα0 (taxicabDist y (fun i => T i.succ)))
    hvert hhor_sum
  have hcomp :
      (fun p : ℤ × (Fin r → ℤ) =>
        (initialBoard m (r + 1) ((piFinSuccEquiv r).symm p) : ℝ) *
          taxicabPagoda k T ((piFinSuccEquiv r).symm p)) =
        fun p : ℤ × (Fin r → ℤ) =>
          (m : ℝ) *
            ((if p.1 ≤ 0 then α ^ (p.1 - T 0).natAbs else 0) *
              α ^ taxicabDist p.2 (fun i => T i.succ)) := by
    ext ⟨z, y⟩
    have h0 : ((piFinSuccEquiv r).symm (z, y)) ⟨0, hd⟩ = z := by
      simp [piFinSuccEquiv]
    by_cases hz : z ≤ 0
    · have hz' : ((piFinSuccEquiv r).symm (z, y)) ⟨0, hd⟩ ≤ 0 := by rwa [h0]
      rw [initialBoard_of_le_zero hd hz', ite_eq_left_iff.mpr (fun h => absurd hz h)]
      rw [taxicabPagoda_def, taxicabDist_def, Fin.sum_univ_succ, pow_add]
      simp [piFinSuccEquiv, taxicabDist_def, α]
    · have hz' : 0 < ((piFinSuccEquiv r).symm (z, y)) ⟨0, hd⟩ := by
        rw [h0]
        omega
      rw [initialBoard_of_gt_zero hd hz', ite_eq_right_iff.mpr (fun h => absurd h hz)]
      simp
  rw [boardEnergy_def, ← (piFinSuccEquiv r).symm.summable_iff, ← (piFinSuccEquiv r).symm.tsum_eq]
  change Summable (fun p : ℤ × (Fin r → ℤ) =>
      (initialBoard m (r + 1) ((piFinSuccEquiv r).symm p) : ℝ) *
        taxicabPagoda k T ((piFinSuccEquiv r).symm p)) ∧
    (∑' p : ℤ × (Fin r → ℤ),
      (initialBoard m (r + 1) ((piFinSuccEquiv r).symm p) : ℝ) *
        taxicabPagoda k T ((piFinSuccEquiv r).symm p)) =
      (m : ℝ) *
        (∑' z : ℤ, if z ≤ 0 then α ^ (z - T ⟨0, hd⟩).natAbs else 0) *
        ((1 + α) / (1 - α)) ^ (r + 1 - 1)
  rw [hcomp]
  refine ⟨hprod.1.mul_left (m : ℝ), ?_⟩
  rw [tsum_mul_left, hprod.2, hhor_eq, Nat.add_sub_cancel, mul_assoc]
  rfl

/-- The initial boardstate `initialBoard m d` has summable energy with respect to
`taxicabPagoda k T` for every $k \ge 2$, $d \ge 1$, and $T \in \mathbb{Z}^d$. -/
theorem summable_initialBoard_taxicabPagoda {m k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (T : Fin d → ℤ) :
    Summable (fun x : Fin d → ℤ => (initialBoard m d x : ℝ) * taxicabPagoda k T x) :=
  (summable_and_boardEnergy_initialBoard_taxicabPagoda (m := m) hk hd T).1

/-- **Equations (3.1) and (4.30)**: For $k \ge 2$, $d \ge 1$, and a target square
$T \in \mathbb{Z}^d$ with non-negative vertical coordinate $T_0 = n \in \mathbb{N}$, the initial
energy of `initialBoard m d` under `taxicabPagoda k T` is
$m \alpha^n \frac{(1 + \alpha)^{d - 1}}{(1 - \alpha)^d}$ with $\alpha = \phi_k^{-1}$. -/
theorem boardEnergy_initialBoard_taxicabPagoda_of_nonneg {m k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    {T : Fin d → ℤ} {n : ℕ} (hT : T ⟨0, hd⟩ = (n : ℤ)) :
    boardEnergy (taxicabPagoda k T) (initialBoard m d) =
      (m : ℝ) * (knacciConstant k)⁻¹ ^ n *
        ((1 + (knacciConstant k)⁻¹) ^ (d - 1) / (1 - (knacciConstant k)⁻¹) ^ d) := by
  set α := (knacciConstant k)⁻¹
  have hα0 : 0 ≤ α := inv_nonneg.mpr (le_of_lt (knacciConstant_pos hk))
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ (one_lt_knacciConstant hk)
  have hE : boardEnergy (taxicabPagoda k T) (initialBoard m d) =
      (m : ℝ) * (∑' z : ℤ, if z ≤ 0 then α ^ (z - T ⟨0, hd⟩).natAbs else 0) *
        ((1 + α) / (1 - α)) ^ (d - 1) :=
    (summable_and_boardEnergy_initialBoard_taxicabPagoda (m := m) hk hd T).2
  rw [hE, hT, tsum_halfLineWeight_of_nonneg hα0 hα1 n, div_pow]
  have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
  have hd_eq : (1 - α) ^ d = (1 - α) * (1 - α) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hd_eq]
  have hpow_ne : (1 - α) ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hne
  field_simp [hne, hpow_ne]

/-- Equivalent form of Equation (4.30) expressed directly in terms of the
$k$-nacci constant $\phi_k$:
$E_0 = m \phi_k^{-n} \phi_k \frac{(\phi_k + 1)^{d - 1}}{(\phi_k - 1)^d}$. -/
theorem boardEnergy_initialBoard_taxicabPagoda_eq_knacciConstant {m k d : ℕ} (hk : 2 ≤ k)
    (hd : 0 < d) {T : Fin d → ℤ} {n : ℕ} (hT : T ⟨0, hd⟩ = (n : ℤ)) :
    boardEnergy (taxicabPagoda k T) (initialBoard m d) =
      (m : ℝ) * (knacciConstant k)⁻¹ ^ n * knacciConstant k *
        ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d) := by
  rw [boardEnergy_initialBoard_taxicabPagoda_of_nonneg hk hd hT]
  set φ := knacciConstant k
  have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
  have hφ_ne : φ ≠ 0 := ne_of_gt (knacciConstant_pos hk)
  have hsub_ne : φ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hφ_gt1)
  have h1 : 1 + φ⁻¹ = (φ + 1) / φ := by field_simp [hφ_ne]
  have h2 : 1 - φ⁻¹ = (φ - 1) / φ := by field_simp [hφ_ne]
  rw [h1, h2, div_pow, div_pow]
  have hφ_d : φ ^ d = φ * φ ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hφ_d]
  have hpow_φ : φ ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hφ_ne
  have hpow_sub : (φ - 1) ^ d ≠ 0 := pow_ne_zero d hsub_ne
  field_simp [hφ_ne, hpow_φ, hpow_sub]

/-- **Equations (4.55)–(4.57)**: For every $m \ge 1$, $k \ge 2$, $d \ge 1$, and every target
square $T \in \mathbb{Z}^d$ (whether above or below the starting line), the initial energy of
`initialBoard m d` under `taxicabPagoda k T` is strictly less than
$\left(\frac{\phi_k + 1}{\phi_k - 1}\right)^d m$. -/
theorem boardEnergy_initialBoard_taxicabPagoda_lt {m k d : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hd : 0 < d) (T : Fin d → ℤ) :
    boardEnergy (taxicabPagoda k T) (initialBoard m d) <
      ((knacciConstant k + 1) / (knacciConstant k - 1)) ^ d * (m : ℝ) := by
  set φ := knacciConstant k
  set α := φ⁻¹
  have hφ_pos : 0 < φ := knacciConstant_pos hk
  have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
  have hα_pos : 0 < α := inv_pos.mpr hφ_pos
  have hα_lt1 : α < 1 := inv_lt_one_of_one_lt₀ hφ_gt1
  have hE := (summable_and_boardEnergy_initialBoard_taxicabPagoda (m := m) hk hd T).2
  rw [hE]
  have hratio : (1 + α) / (1 - α) = (φ + 1) / (φ - 1) := by
    have hφ_ne : φ ≠ 0 := ne_of_gt hφ_pos
    have hsub_ne : φ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hφ_gt1)
    have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα_lt1)
    dsimp only [α]
    field_simp [hφ_ne, hsub_ne, h1α_ne]
  have hvert_lt : (∑' z : ℤ, if z ≤ 0 then α ^ (z - T ⟨0, hd⟩).natAbs else 0) <
      (1 + α) / (1 - α) := tsum_halfLineWeight_lt hα_pos hα_lt1 (T ⟨0, hd⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : 0 < ((1 + α) / (1 - α)) ^ (d - 1) := by
    have hnum : 0 < 1 + α := by linarith
    have hden : 0 < 1 - α := sub_pos.mpr hα_lt1
    exact pow_pos (div_pos hnum hden) (d - 1)
  have hmul_lt : (m : ℝ) * (∑' z : ℤ, if z ≤ 0 then α ^ (z - T ⟨0, hd⟩).natAbs else 0) *
      ((1 + α) / (1 - α)) ^ (d - 1) <
      (m : ℝ) * ((1 + α) / (1 - α)) * ((1 + α) / (1 - α)) ^ (d - 1) := by
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hvert_lt hm_pos) hfac_pos
  have hrhs : (m : ℝ) * ((1 + α) / (1 - α)) * ((1 + α) / (1 - α)) ^ (d - 1) =
      ((φ + 1) / (φ - 1)) ^ d * (m : ℝ) := by
    rw [hratio, mul_assoc, ← pow_succ', Nat.sub_add_cancel hd, mul_comm]
  linarith

/-! ### 3. Section 3: Conway's Solution -/

/-- **Section 3 (Conway's Solution)**: For a target square $T \in \mathbb{Z}^2$ in row $5$,
the initial energy of `initialBoard 1 2` under `taxicabPagoda 2 T` is equal to $1$. -/
theorem conway_initial_energy_five (T : Fin 2 → ℤ) (hT : T ⟨0, by decide⟩ = 5) :
    boardEnergy (taxicabPagoda 2 T) (initialBoard 1 2) = 1 := by
  have hE := boardEnergy_initialBoard_taxicabPagoda_eq_knacciConstant
    (m := 1) (k := 2) (d := 2) (by decide) (by decide) (T := T) (n := 5) hT
  rw [hE, knacciConstant_two]
  set φ := Real.goldenRatio
  have hφ_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hφ_ne : φ ≠ 0 := ne_of_gt Real.goldenRatio_pos
  have hsub_ne : φ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt Real.one_lt_goldenRatio)
  have hmul : φ * (φ - 1) = 1 := by linear_combination hφ_sq
  have hsub_eq : φ - 1 = φ⁻¹ := eq_inv_of_mul_eq_one_right hmul
  rw [Nat.cast_one, one_mul, show 2 - 1 = 1 by decide, pow_one, ← hφ_sq, hsub_eq]
  field_simp [hφ_ne]

/-- **Section 3 (Conway's Solution)**: In the classical Conway checkers game (`m = 1`, `k = 2`,
`d = 2`), row $5$ is not attainable in finitely many moves. -/
theorem conway_not_rowAttainable_five : ¬ RowAttainable 1 2 2 5 := by
  rw [rowAttainable_iff]
  rintro ⟨B, hreach, T, hT, hBT⟩
  have hlt := checker_mul_pagoda_lt_initial_boardEnergy
    (isPagodaFunction_taxicabPagoda (by decide : 2 ≤ 2) T)
    (taxicabPagoda_pos (by decide : 2 ≤ 2) T)
    (infinite_occupied_initialBoard (by decide : 1 ≤ 1) (by decide : 0 < 2))
    (summable_initialBoard_taxicabPagoda (by decide : 2 ≤ 2) (by decide : 0 < 2) T)
    hreach T
  rw [taxicabPagoda_self, mul_one, conway_initial_energy_five T (hT (by decide))] at hlt
  have h1 : (1 : ℝ) ≤ (B T : ℝ) := by exact_mod_cast hBT
  linarith

/-! ### 4. Lemma 4.4 Upper Bound (Row 1 in 1D) -/

/-- **Lemma 4.4 (`\label{amountaddedfirstcol}`, upper bound)**: In the Conway $(m, k, 1)$-game
($m \ge 1, k \ge 2$), any reachable boardstate has at most $\lfloor m / (\phi_k - 1) \rfloor$
checkers on row $1$. -/
theorem row_one_checkers_le_floor {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) {B : Board 1}
    (hreach : Reachable k (initialBoard m 1) B) :
    B (fun _ => 1) ≤ ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊ := by
  let T : Fin 1 → ℤ := fun _ => 1
  have hlt := checker_mul_pagoda_lt_initial_boardEnergy
    (isPagodaFunction_taxicabPagoda hk T)
    (taxicabPagoda_pos hk T)
    (infinite_occupied_initialBoard hm (by decide : 0 < 1))
    (summable_initialBoard_taxicabPagoda hk (by decide : 0 < 1) T)
    hreach T
  have hE := boardEnergy_initialBoard_taxicabPagoda_eq_knacciConstant
    (m := m) (k := k) (d := 1) hk (by decide) (T := T) (n := 1) rfl
  have hφ_ne : knacciConstant k ≠ 0 := ne_of_gt (knacciConstant_pos hk)
  have hE' : boardEnergy (taxicabPagoda k T) (initialBoard m 1) =
      (m : ℝ) / (knacciConstant k - 1) := by
    rw [hE]
    simp only [pow_one, Nat.sub_self, pow_zero]
    field_simp [hφ_ne]
  rw [taxicabPagoda_self, mul_one, hE'] at hlt
  exact Nat.le_floor (le_of_lt hlt)

/-- **Lemma 4.4 (`\label{amountaddedfirstcol}`, impossibility of exceeding the floor bound)**:
In the Conway $(m, k, 1)$-game ($m \ge 1, k \ge 2$), it is impossible to reach a boardstate with
$\lfloor m / (\phi_k - 1) \rfloor + 1$ checkers on row $1$. -/
theorem not_reachable_row_one_floor_add_one {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ¬ ∃ B : Board 1, Reachable k (initialBoard m 1) B ∧
      B (fun _ => 1) = ⌊(m : ℝ) / (knacciConstant k - 1)⌋₊ + 1 := by
  rintro ⟨B, hreach, hEq⟩
  have hle := row_one_checkers_le_floor hm hk hreach
  omega

/-! ### 5. Lemma 4.5 ($d$-Dimensional Upper Bound) and Specializations -/

private lemma nat_lt_one_add_logb_of_rowAttainable {m k d : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hd : 0 < d) {r : ℕ} (hr : RowAttainable m k d (r : ℤ)) :
    (r : ℝ) <
      1 + (Real.logb (knacciConstant k) (m : ℝ) +
        Real.logb (knacciConstant k)
          ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)) := by
  rw [rowAttainable_iff] at hr
  rcases hr with ⟨B, hreach, T, hT, hBT⟩
  have hlt := checker_mul_pagoda_lt_initial_boardEnergy
    (isPagodaFunction_taxicabPagoda hk T)
    (taxicabPagoda_pos hk T)
    (infinite_occupied_initialBoard hm hd)
    (summable_initialBoard_taxicabPagoda hk hd T)
    hreach T
  rw [taxicabPagoda_self, mul_one,
    boardEnergy_initialBoard_taxicabPagoda_eq_knacciConstant hk hd (hT hd)] at hlt
  set φ := knacciConstant k
  have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
  have hφ_pos : 0 < φ := knacciConstant_pos hk
  have hφ_ne : φ ≠ 0 := ne_of_gt hφ_pos
  have hsub_pos : 0 < φ - 1 := sub_pos.mpr hφ_gt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdim_pos : 0 < (φ + 1) ^ (d - 1) / (φ - 1) ^ d := by positivity
  have hBT_ge : (1 : ℝ) ≤ (B T : ℝ) := by exact_mod_cast hBT
  have h1_lt : (1 : ℝ) < (m : ℝ) * φ⁻¹ ^ r * φ * ((φ + 1) ^ (d - 1) / (φ - 1) ^ d) :=
    lt_of_le_of_lt hBT_ge hlt
  have hpow_pos : 0 < φ ^ r := pow_pos hφ_pos r
  have hpow_lt : φ ^ r < φ * ((m : ℝ) * ((φ + 1) ^ (d - 1) / (φ - 1) ^ d)) := by
    have hmul := mul_lt_mul_of_pos_left h1_lt hpow_pos
    rw [mul_one] at hmul
    have hcancel : φ ^ r * ((m : ℝ) * φ⁻¹ ^ r * φ * ((φ + 1) ^ (d - 1) / (φ - 1) ^ d)) =
        φ * ((m : ℝ) * ((φ + 1) ^ (d - 1) / (φ - 1) ^ d)) := by
      have h1 : φ ^ r * φ⁻¹ ^ r = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hφ_ne, one_pow]
      calc φ ^ r * ((m : ℝ) * φ⁻¹ ^ r * φ * ((φ + 1) ^ (d - 1) / (φ - 1) ^ d))
          = (φ ^ r * φ⁻¹ ^ r) * (φ * ((m : ℝ) * ((φ + 1) ^ (d - 1) / (φ - 1) ^ d))) := by ring
        _ = φ * ((m : ℝ) * ((φ + 1) ^ (d - 1) / (φ - 1) ^ d)) := by rw [h1, one_mul]
    rwa [hcancel] at hmul
  have hlog := Real.logb_lt_logb hφ_gt1 hpow_pos hpow_lt
  rw [Real.logb_pow, Real.logb_self_eq_one hφ_gt1, mul_one] at hlog
  rw [Real.logb_mul hφ_ne (ne_of_gt (mul_pos hm_pos hdim_pos)),
    Real.logb_self_eq_one hφ_gt1,
    Real.logb_mul (ne_of_gt hm_pos) (ne_of_gt hdim_pos)] at hlog
  exact hlog

/-- **Lemma 4.5 (pointwise upper bound)**: Every attainable row $n \in \mathbb{Z}$ in the Conway
$(m, k, d)$-game ($m \ge 1, k \ge 2, d \ge 1$) satisfies
$n \le \left\lfloor \log_{\phi_k} m +
\log_{\phi_k} \frac{(\phi_k + 1)^{d - 1}}{(\phi_k - 1)^d} \right\rfloor + 1$. -/
theorem rowAttainable_le_upperBound {m k d : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hd : 0 < d)
    {n : ℤ} (hn : RowAttainable m k d n) :
    n ≤ ⌊Real.logb (knacciConstant k) (m : ℝ) +
      Real.logb (knacciConstant k)
        ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)⌋ + 1 := by
  set φ := knacciConstant k
  set X := Real.logb φ (m : ℝ) + Real.logb φ ((φ + 1) ^ (d - 1) / (φ - 1) ^ d)
  by_cases hn0 : 0 ≤ n
  · lift n to ℕ using hn0
    have hlt := nat_lt_one_add_logb_of_rowAttainable hm hk hd hn
    have hle : (((n : ℤ) - 1 : ℤ) : ℝ) ≤ X := by
      push_cast
      linarith
    have hfl : (n : ℤ) - 1 ≤ ⌊X⌋ := Int.le_floor.mpr hle
    omega
  · have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
    have hφ_lt2 : φ < 2 := knacciConstant_lt_two hk
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm : 0 ≤ Real.logb φ (m : ℝ) := Real.logb_nonneg hφ_gt1 hm_ge1
    have hsub_pos : 0 < φ - 1 := sub_pos.mpr hφ_gt1
    have hsub_lt1 : φ - 1 < 1 := by linarith
    have hnum_ge1 : 1 ≤ (φ + 1) ^ (d - 1) := one_le_pow₀ (by linarith)
    have hden_pos : 0 < (φ - 1) ^ d := pow_pos hsub_pos d
    have hden_le1 : (φ - 1) ^ d ≤ 1 := pow_le_one₀ (le_of_lt hsub_pos) (le_of_lt hsub_lt1)
    have hdiv_ge1 : 1 ≤ (φ + 1) ^ (d - 1) / (φ - 1) ^ d :=
      (one_le_div hden_pos).mpr (le_trans hden_le1 hnum_ge1)
    have hlogd : 0 ≤ Real.logb φ ((φ + 1) ^ (d - 1) / (φ - 1) ^ d) :=
      Real.logb_nonneg hφ_gt1 hdiv_ge1
    have hX_nonneg : 0 ≤ X := add_nonneg hlogm hlogd
    have hfl_nonneg : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX_nonneg
    omega

/-- **Lemma 4.5 ($d$-dimensional upper bound)**: In the Conway $(m, k, d)$-game
($m \ge 1, k \ge 2, d \ge 1$), the maximum attainable row satisfies
$n_M \le \left\lfloor \log_{\phi_k} m +
\log_{\phi_k} \frac{(\phi_k + 1)^{d - 1}}{(\phi_k - 1)^d} \right\rfloor + 1$. -/
theorem maxRowAttainable_le_upperBound {m k d : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hd : 0 < d) :
    maxRowAttainable m k d ≤ ⌊Real.logb (knacciConstant k) (m : ℝ) +
      Real.logb (knacciConstant k)
        ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)⌋ + 1 :=
  maxRowAttainable_le hm fun _ hn => rowAttainable_le_upperBound hm hk hd hn

/-- For $k = 2$ ($\phi_2 = \varphi$, the golden ratio) and $d \ge 1$, the dimensional logarithm
factor simplifies exactly to the integer $3 d - 2$:
$\log_\varphi \frac{(\varphi + 1)^{d - 1}}{(\varphi - 1)^d} = 3 d - 2$. -/
theorem logb_goldenRatio_dimFactor {d : ℕ} (hd : 0 < d) :
    Real.logb Real.goldenRatio
        ((Real.goldenRatio + 1) ^ (d - 1) / (Real.goldenRatio - 1) ^ d) =
      (3 * (d : ℤ) - 2 : ℝ) := by
  set φ := Real.goldenRatio
  have hφ_gt1 : 1 < φ := Real.one_lt_goldenRatio
  have hφ_ne : φ ≠ 0 := ne_of_gt Real.goldenRatio_pos
  have hφ_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hsub_eq : φ - 1 = φ⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination hφ_sq)
  have hpow_eq : (φ + 1) ^ (d - 1) / (φ - 1) ^ d = φ ^ (3 * d - 2) := by
    rw [← hφ_sq, hsub_eq, inv_pow, div_inv_eq_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hpow_eq, Real.logb_pow, Real.logb_self_eq_one hφ_gt1, mul_one]
  have hd_cast : ((3 * d - 2 : ℕ) : ℝ) = (3 * (d : ℤ) - 2 : ℝ) := by
    have h2le : 2 ≤ 3 * d := by omega
    rw [Nat.cast_sub h2le]
    push_cast
    ring
  exact hd_cast

/-- **Equation (4.32)**: In the Conway $(1, 2, d)$-game ($d \ge 1$), the maximum attainable row
satisfies the strict upper bound $n_M < 3 d - 1$, i.e. $n_M \le 3 d - 2$. -/
theorem maxRowAttainable_one_two_le {d : ℕ} (hd : 0 < d) :
    maxRowAttainable 1 2 d ≤ 3 * (d : ℤ) - 2 := by
  apply maxRowAttainable_le (by decide : 1 ≤ 1)
  intro n hn
  by_cases hn0 : 0 ≤ n
  · lift n to ℕ using hn0
    have hlt := nat_lt_one_add_logb_of_rowAttainable (by decide) (by decide) hd hn
    rw [knacciConstant_two, Nat.cast_one, Real.logb_one, zero_add,
      logb_goldenRatio_dimFactor hd] at hlt
    have hltZ : ((n : ℤ) : ℝ) < ((3 * (d : ℤ) - 1 : ℤ) : ℝ) := by
      push_cast at hlt ⊢
      linarith
    have hlt_int : (n : ℤ) < 3 * (d : ℤ) - 1 := by exact_mod_cast hltZ
    omega
  · omega

/-- **Theorem 4.3 (upper bound for $m = 1$)**: In the Conway $(1, k, 1)$-game ($k \ge 2$), the
maximum attainable row is at most $1$. -/
theorem maxRowAttainable_one_le_one {k : ℕ} (hk : 2 ≤ k) :
    maxRowAttainable 1 k 1 ≤ 1 := by
  apply maxRowAttainable_le (by decide : 1 ≤ 1)
  intro n hn
  by_cases hn0 : 0 ≤ n
  · lift n to ℕ using hn0
    by_contra hgt
    have hn2 : 2 ≤ n := by omega
    rw [rowAttainable_iff] at hn
    rcases hn with ⟨B, hreach, T, hT, hBT⟩
    have hlt := checker_mul_pagoda_lt_initial_boardEnergy
      (isPagodaFunction_taxicabPagoda hk T)
      (taxicabPagoda_pos hk T)
      (infinite_occupied_initialBoard (by decide : 1 ≤ 1) (by decide : 0 < 1))
      (summable_initialBoard_taxicabPagoda hk (by decide : 0 < 1) T)
      hreach T
    rw [taxicabPagoda_self, mul_one,
      boardEnergy_initialBoard_taxicabPagoda_eq_knacciConstant hk (by decide : 0 < 1)
        (hT (by decide))] at hlt
    set φ := knacciConstant k
    have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
    have hφ_pos : 0 < φ := knacciConstant_pos hk
    have hφ_ne : φ ≠ 0 := ne_of_gt hφ_pos
    have hsub_pos : 0 < φ - 1 := sub_pos.mpr hφ_gt1
    have hinv_le : φ⁻¹ ^ n ≤ φ⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (inv_nonneg.mpr (le_of_lt hφ_pos))
        (le_of_lt (inv_lt_one_of_one_lt₀ hφ_gt1)) hn2
    have hBT_ge : (1 : ℝ) ≤ (B T : ℝ) := by exact_mod_cast hBT
    have hE_simp : ((1 : ℕ) : ℝ) * φ⁻¹ ^ n * φ * ((φ + 1) ^ (1 - 1) / (φ - 1) ^ 1) =
        φ⁻¹ ^ n * (φ / (φ - 1)) := by
      simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, pow_one]
      ring
    rw [hE_simp] at hlt
    have hbound1 : φ⁻¹ ^ n * (φ / (φ - 1)) ≤ φ⁻¹ ^ 2 * (φ / (φ - 1)) :=
      mul_le_mul_of_nonneg_right hinv_le (le_of_lt (div_pos hφ_pos hsub_pos))
    have hgr_le : Real.goldenRatio ≤ φ := goldenRatio_le_knacciConstant hk
    have hprod_ge : 1 ≤ φ * (φ - 1) := by
      have hgr_eq : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
        linear_combination Real.goldenRatio_sq
      nlinarith [Real.one_lt_goldenRatio]
    have hbound2 : φ⁻¹ ^ 2 * (φ / (φ - 1)) ≤ 1 := by
      have hrewrite : φ⁻¹ ^ 2 * (φ / (φ - 1)) = (φ * (φ - 1))⁻¹ := by
        field_simp [hφ_ne, ne_of_gt hsub_pos]
      rw [hrewrite]
      exact inv_le_one_of_one_le₀ hprod_ge
    linarith
  · omega

/-- **Equation (4.21)**: In the Conway $(m, k, 1)$-game
($m \ge 1, k \ge 2$), the maximum attainable row satisfies
$n_M \le \lfloor \log_{\phi_k} m - \log_{\phi_k} (\phi_k - 1) \rfloor + 1$. -/
theorem maxRowAttainable_one_dim_le {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    maxRowAttainable m k 1 ≤
      ⌊Real.logb (knacciConstant k) (m : ℝ) -
        Real.logb (knacciConstant k) (knacciConstant k - 1)⌋ + 1 := by
  have h := maxRowAttainable_le_upperBound hm hk (by decide : 0 < 1)
  have hsimp :
      Real.logb (knacciConstant k) ((knacciConstant k + 1) ^ (1 - 1) / (knacciConstant k - 1) ^ 1) =
        -Real.logb (knacciConstant k) (knacciConstant k - 1) := by
    simp only [Nat.sub_self, pow_zero, pow_one, one_div, Real.logb_inv]
  rw [hsimp, ← sub_eq_add_neg] at h
  exact h

/-! ### 6. Theorem 4.11 Upper Bound (Checkers on a Single Square) -/

/-- **Theorem 4.11 (upper bound)**: In the Conway $(m, k, d)$-game ($m \ge 1, k \ge 2, d \ge 1$),
no reachable boardstate can have more than
$\left\lfloor \left(\frac{\phi_k + 1}{\phi_k - 1}\right)^d m \right\rfloor$ checkers on any
single square $T \in \mathbb{Z}^d$. -/
theorem checker_count_le_floor_pow {m k d : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hd : 0 < d)
    {B : Board d} (hreach : Reachable k (initialBoard m d) B) (T : Fin d → ℤ) :
    B T ≤ ⌊((knacciConstant k + 1) / (knacciConstant k - 1)) ^ d * (m : ℝ)⌋₊ := by
  have hlt1 := checker_mul_pagoda_lt_initial_boardEnergy
    (isPagodaFunction_taxicabPagoda hk T)
    (taxicabPagoda_pos hk T)
    (infinite_occupied_initialBoard hm hd)
    (summable_initialBoard_taxicabPagoda hk hd T)
    hreach T
  rw [taxicabPagoda_self, mul_one] at hlt1
  have hlt2 := boardEnergy_initialBoard_taxicabPagoda_lt hm hk hd T
  exact Nat.le_floor (le_of_lt (lt_trans hlt1 hlt2))

end Papers.arxiv_2408_08856
