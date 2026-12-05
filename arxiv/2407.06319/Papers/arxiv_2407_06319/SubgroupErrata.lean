module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, Naufil Sakran,
   "Irreducible Unipotent Numerical Monoids", arXiv:2407.06319,
   https://arxiv.org/abs/2407.06319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06319.Irreducibility

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Subgroup Counterexamples to Theorems `intro:T8` and `T:PF_Apery`

This module formalizes standard-Lean-axioms counterexamples showing that two assertions in
Mahir Bilen Can and Naufil Sakran, *Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`,
fail literally on Zariski-closed subgroups `G ≤ U(n, ℂ)` satisfying **all** §1 standing
assumptions (`G(ℕ)` finitely generated, `G_ℤ = grp(G(ℕ))`, and proper `S ≠ G(ℕ)`):

* `disproof_theorem_intro_T8`: constructs a 3-dimensional Zariski-closed subgroup
  `G6C ≤ U(6, ℂ)` (`G6 := intPoints G6C`) with `(natPoints G6).FG`,
  `Subgroup.closure (natPoints G6 : Set _) = G6`, and a genus-2 strongly symmetric proper
  unipotent numerical monoid `S6` (`F_t(S6) = {C6}`) such that
  `|n(S6, C6, ⪯)| = 1 ≠ 2 = |g(S6, C6, ⪯)| = genus G6 S6`.
* `disproof_theorem_PF_apery_proper_subgroup`: constructs a 2-dimensional abelian Zariski-closed
  subgroup `G5C ≤ U(5, ℂ)` (`G5 := intPoints G5C`) with `(natPoints G5).FG`,
  `Subgroup.closure (natPoints G5 : Set _) = G5`, and a proper unipotent numerical monoid
  `S5 ≠ natPoints G5` (`genus G5 S5 = 1`) where an element of
  `A⁻¹ * maxLeft S5 (leftApery S5 A) ∩ maxRight S5 (rightApery S5 A) * A⁻¹` lies outside
  `natPoints G5`, refuting literal `T:PF_Apery` without `∩ natPoints G`.
* `nonvacuity_subgroup_errata`: joint non-vacuity verification for both closed-subgroup witnesses.
-/

public section

namespace Papers.arxiv_2407_06319

open Matrix TauCeti
open scoped Pointwise

/-! ### 1. Case-2 Disproof of Theorem `intro:T8` in `U(6, ℂ)` -/

private noncomputable def centry {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℂ)
    (i j : Fin n) : ℂ :=
  ((A : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j

private lemma centry_map {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℤ) (i j : Fin n) :
    centry (UpperUnitriangularGroup.map (Int.castRingHom ℂ) A) i j = (entry A i j : ℂ) := by
  simp [centry, entry_def]

private def mat6C (x y z : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1, x, x * y + z, 0, 0, 0;
     0, 1, y, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, y, x - z;
     0, 0, 0, 0, 1, x;
     0, 0, 0, 0, 0, 1]

private lemma mat6C_upper (x y z : ℂ) : (mat6C x y z).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ by fin_cases i <;> rfl⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | rfl

private noncomputable def m6C (x y z : ℂ) : upperUnitriangularGroup (Fin 6) ℂ :=
  ⟨(mat6C_upper x y z).toGL,
    UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup (mat6C_upper x y z)⟩

private lemma centry_m6C (x y z : ℂ) (i j : Fin 6) :
    centry (m6C x y z) i j = mat6C x y z i j := by
  simp [m6C, centry]

private lemma m6C_one : m6C 0 0 0 = 1 := by
  apply UpperUnitriangularGroup.ext
  intro i j hij
  change centry (m6C 0 0 0) i j = centry (1 : upperUnitriangularGroup (Fin 6) ℂ) i j
  rw [centry_m6C]
  simp only [centry, OneMemClass.coe_one, Units.val_one]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | simp [mat6C]

private lemma m6C_mul (x₁ y₁ z₁ x₂ y₂ z₂ : ℂ) :
    m6C x₁ y₁ z₁ * m6C x₂ y₂ z₂ = m6C (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ - x₂ * y₁) := by
  apply UpperUnitriangularGroup.ext
  intro i j hij
  change centry (m6C x₁ y₁ z₁ * m6C x₂ y₂ z₂) i j = centry (m6C (x₁ + x₂) (y₁ + y₂) _) i j
  rw [centry_m6C]
  have hmul : centry (m6C x₁ y₁ z₁ * m6C x₂ y₂ z₂) i j =
      ∑ k : Fin 6, mat6C x₁ y₁ z₁ i k * mat6C x₂ y₂ z₂ k j := by
    simp [centry, Matrix.mul_apply, m6C]
  rw [hmul, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | (simp [mat6C]; done) | (simp [mat6C]; ring)

private lemma m6C_inv (x y z : ℂ) : (m6C x y z)⁻¹ = m6C (-x) (-y) (-(x * y) - z) := by
  rw [inv_eq_iff_mul_eq_one, m6C_mul,
    show (x + -x : ℂ) = 0 from by ring,
    show (y + -y : ℂ) = 0 from by ring,
    show (z + (-(x * y) - z) - -x * y : ℂ) = 0 from by ring, m6C_one]

private def pred6C (A : upperUnitriangularGroup (Fin 6) ℂ) : Prop :=
  (∀ i j : Fin 6, i.1 < 3 → 3 ≤ j.1 → centry A i j = 0) ∧
    centry A 0 1 = centry A 4 5 ∧
    centry A 1 2 = centry A 3 4 ∧
    centry A 0 2 + centry A 3 5 = centry A 0 1 * (centry A 1 2 + 1)

private lemma pred6C_m6C (x y z : ℂ) : pred6C (m6C x y z) := by
  refine ⟨fun i j hi hj ↦ ?_, ?_, ?_, ?_⟩
  · rw [centry_m6C]
    fin_cases i <;> fin_cases j <;> simp at hi hj <;> rfl
  · simp [centry_m6C, mat6C]
  · simp [centry_m6C, mat6C]
  · simp [centry_m6C, mat6C]; ring

private lemma eq_m6C_of_pred6C {A : upperUnitriangularGroup (Fin 6) ℂ} (hA : pred6C A) :
    A = m6C (centry A 0 1) (centry A 1 2) (centry A 0 2 - centry A 0 1 * centry A 1 2) := by
  rcases hA with ⟨hblock, h01, h12, hsum⟩
  apply UpperUnitriangularGroup.ext
  intro i j hij
  change centry A i j = centry (m6C _ _ _) i j
  rw [centry_m6C]
  fin_cases i <;> fin_cases j <;> dsimp
  all_goals first
    | exact absurd hij (by decide)
    | exact hblock _ _ (by decide) (by decide)
    | (simp [mat6C]; done)
    | (simp [mat6C, h01]; done)
    | (simp [mat6C, h12]; done)
    | (simp [mat6C]; linear_combination hsum)

/-- 3-dimensional Zariski-closed subgroup of `U(6, ℂ)` witnessing `disproof_theorem_intro_T8`. -/
private noncomputable def G6C : Subgroup (upperUnitriangularGroup (Fin 6) ℂ) where
  carrier := {A | pred6C A}
  one_mem' := by rw [Set.mem_ofPred_eq, ← m6C_one]; exact pred6C_m6C 0 0 0
  mul_mem' := by
    intro A B hA hB
    rw [Set.mem_ofPred_eq, eq_m6C_of_pred6C hA, eq_m6C_of_pred6C hB, m6C_mul]
    exact pred6C_m6C _ _ _
  inv_mem' := by
    intro A hA
    rw [Set.mem_ofPred_eq, eq_m6C_of_pred6C hA, m6C_inv]
    exact pred6C_m6C _ _ _

private noncomputable def G6 : Subgroup (upperUnitriangularGroup (Fin 6) ℤ) :=
  intPoints G6C

private def mat6 (x y z : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, x, x * y + z, 0, 0, 0;
     0, 1, y, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, y, x - z;
     0, 0, 0, 0, 1, x;
     0, 0, 0, 0, 0, 1]

private lemma mat6_upper (x y z : ℤ) : (mat6 x y z).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ by fin_cases i <;> rfl⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | rfl

private noncomputable def m6 (x y z : ℤ) : upperUnitriangularGroup (Fin 6) ℤ :=
  ofMatrix (mat6 x y z) (mat6_upper x y z)

private lemma entry_m6 (x y z : ℤ) (i j : Fin 6) : entry (m6 x y z) i j = mat6 x y z i j := by
  simp [m6]

private lemma map_m6 (x y z : ℤ) :
    UpperUnitriangularGroup.map (Int.castRingHom ℂ) (m6 x y z) = m6C x y z := by
  apply UpperUnitriangularGroup.ext
  intro i j hij
  change centry (UpperUnitriangularGroup.map (Int.castRingHom ℂ) (m6 x y z)) i j =
    centry (m6C x y z) i j
  rw [centry_map, entry_m6, centry_m6C]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | (simp [mat6, mat6C])

private lemma m6_inj (x₁ y₁ z₁ x₂ y₂ z₂ : ℤ) :
    m6 x₁ y₁ z₁ = m6 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    have h01 := congrArg (fun M ↦ entry M 0 1) h
    have h12 := congrArg (fun M ↦ entry M 1 2) h
    have h02 := congrArg (fun M ↦ entry M 0 2) h
    simp only [entry_m6, mat6, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h01 h12 h02
    refine ⟨h01, h12, ?_⟩
    subst h01; subst h12; linarith
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma m6_one : m6 0 0 0 = 1 := by
  apply ext_entry
  intro i j hij
  rw [entry_m6]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | simp [mat6]

private lemma m6_mul (x₁ y₁ z₁ x₂ y₂ z₂ : ℤ) :
    m6 x₁ y₁ z₁ * m6 x₂ y₂ z₂ = m6 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ - x₂ * y₁) := by
  apply ext_entry
  intro i j hij
  rw [entry_mul, entry_m6, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp [entry_m6, mat6]; done)
    | (simp [entry_m6, mat6]; ring)

private lemma m6_inv (x y z : ℤ) : (m6 x y z)⁻¹ = m6 (-x) (-y) (-(x * y) - z) := by
  rw [inv_eq_iff_mul_eq_one, m6_mul,
    show (x + -x : ℤ) = 0 from by ring,
    show (y + -y : ℤ) = 0 from by ring,
    show (z + (-(x * y) - z) - -x * y : ℤ) = 0 from by ring, m6_one]

private lemma m6_pow_100 (k : ℕ) : m6 1 0 0 ^ k = m6 k 0 0 := by
  induction k with
  | zero => simpa using m6_one.symm
  | succ k ih => rw [pow_succ, ih, m6_mul]; push_cast; ring_nf

private lemma m6_pow_101 (k : ℕ) : m6 1 0 1 ^ k = m6 k 0 k := by
  induction k with
  | zero => simpa using m6_one.symm
  | succ k ih => rw [pow_succ, ih, m6_mul]; push_cast; ring_nf

private lemma m6_pow_010 (k : ℕ) : m6 0 1 0 ^ k = m6 0 k 0 := by
  induction k with
  | zero => simpa using m6_one.symm
  | succ k ih => rw [pow_succ, ih, m6_mul]; push_cast; ring_nf

private lemma m6_pow_001 (k : ℕ) : m6 0 0 1 ^ k = m6 0 0 k := by
  induction k with
  | zero => simpa using m6_one.symm
  | succ k ih => rw [pow_succ, ih, m6_mul]; push_cast; ring_nf

private lemma m6_zpow_100 (x : ℤ) : m6 1 0 0 ^ x = m6 x 0 0 := by
  cases x with
  | ofNat k => simpa using m6_pow_100 k
  | negSucc k =>
    rw [zpow_negSucc, m6_pow_100, m6_inv]
    simp only [mul_zero, sub_zero, Int.negSucc_eq]
    rfl

private lemma m6_zpow_010 (y : ℤ) : m6 0 1 0 ^ y = m6 0 y 0 := by
  cases y with
  | ofNat k => simpa using m6_pow_010 k
  | negSucc k =>
    rw [zpow_negSucc, m6_pow_010, m6_inv]
    simp only [zero_mul, sub_zero, neg_zero, Int.negSucc_eq]
    rfl

private lemma m6_zpow_001 (z : ℤ) : (m6 1 0 1 * (m6 1 0 0)⁻¹) ^ z = m6 0 0 z := by
  have hbase : m6 1 0 1 * (m6 1 0 0)⁻¹ = m6 0 0 1 := by
    rw [m6_inv, m6_mul]; simp
  rw [hbase]
  cases z with
  | ofNat k => simpa using m6_pow_001 k
  | negSucc k =>
    rw [zpow_negSucc, m6_pow_001, m6_inv]
    simp only [mul_zero, zero_sub, neg_zero, Int.negSucc_eq]
    rfl

private lemma m6_mem_G6 (x y z : ℤ) : m6 x y z ∈ G6 := by
  rw [G6, mem_intPoints, map_m6]
  exact pred6C_m6C x y z

private lemma eq_m6_of_mem_G6 {A : upperUnitriangularGroup (Fin 6) ℤ} (hA : A ∈ G6) :
    ∃ x y z : ℤ, A = m6 x y z := by
  rw [G6, mem_intPoints] at hA
  have hC : UpperUnitriangularGroup.map (Int.castRingHom ℂ) A =
      m6C (centry (UpperUnitriangularGroup.map (Int.castRingHom ℂ) A) 0 1)
        (centry (UpperUnitriangularGroup.map (Int.castRingHom ℂ) A) 1 2)
        (centry (UpperUnitriangularGroup.map (Int.castRingHom ℂ) A) 0 2 -
          centry (UpperUnitriangularGroup.map (Int.castRingHom ℂ) A) 0 1 *
            centry (UpperUnitriangularGroup.map (Int.castRingHom ℂ) A) 1 2) :=
    eq_m6C_of_pred6C hA
  let x : ℤ := entry A 0 1
  let y : ℤ := entry A 1 2
  let z : ℤ := entry A 0 2 - entry A 0 1 * entry A 1 2
  refine ⟨x, y, z, ?_⟩
  apply ext_entry
  intro i j hij
  apply Int.cast_injective (α := ℂ)
  have hmap := congrArg (fun M ↦ centry M i j) hC
  rw [centry_map, centry_m6C] at hmap
  rw [centry_map, centry_map, centry_map] at hmap
  rw [hmap, entry_m6]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | simp [mat6, mat6C, x, y, z]

private lemma m6_mem_natPoints_G6 (x y z : ℤ) :
    m6 x y z ∈ natPoints G6 ↔ 0 ≤ x ∧ 0 ≤ y ∧ -(x * y) ≤ z ∧ z ≤ x := by
  rw [mem_natPoints, and_iff_right (m6_mem_G6 x y z), mem_unipotentNatMonoid_iff_lt]
  constructor
  · intro h
    have h01 : 0 ≤ entry (m6 x y z) 0 1 := h 0 1 (by decide)
    have h12 : 0 ≤ entry (m6 x y z) 1 2 := h 1 2 (by decide)
    have h02 : 0 ≤ entry (m6 x y z) 0 2 := h 0 2 (by decide)
    have h35 : 0 ≤ entry (m6 x y z) 3 5 := h 3 5 (by decide)
    simp only [entry_m6, mat6, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h01 h12 h02 h35
    exact ⟨h01, h12, by linarith, by linarith⟩
  · rintro ⟨hx, hy, hlo, hhi⟩ i j hij
    rw [entry_m6]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (simp [mat6]; done) | (simp [mat6]; linarith)

private lemma natPoints_G6_fg : (natPoints G6).FG := by
  rw [Submonoid.fg_iff]
  refine ⟨{m6 1 0 0, m6 1 0 1, m6 0 1 0}, ?_, Set.toFinite _⟩
  apply le_antisymm
  · rw [Submonoid.closure_le]
    intro M hM
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl <;>
      exact (m6_mem_natPoints_G6 _ _ _).mpr (by omega)
  · intro M hM
    rcases eq_m6_of_mem_G6 (mem_natPoints.mp hM).1 with ⟨x, y, z, rfl⟩
    rcases (m6_mem_natPoints_G6 x y z).mp hM with ⟨hx, hy, hlo, hhi⟩
    have h100 : m6 1 0 0 ∈ Submonoid.closure ({m6 1 0 0, m6 1 0 1, m6 0 1 0} : Set _) :=
      Submonoid.subset_closure (by simp)
    have h101 : m6 1 0 1 ∈ Submonoid.closure ({m6 1 0 0, m6 1 0 1, m6 0 1 0} : Set _) :=
      Submonoid.subset_closure (by simp)
    have h010 : m6 0 1 0 ∈ Submonoid.closure ({m6 1 0 0, m6 1 0 1, m6 0 1 0} : Set _) :=
      Submonoid.subset_closure (by simp)
    by_cases hz : 0 ≤ z
    · have hEq : m6 1 0 1 ^ z.toNat * m6 1 0 0 ^ (x - z).toNat * m6 0 1 0 ^ y.toNat =
          m6 x y z := by
        rw [m6_pow_101, m6_pow_100, m6_pow_010, m6_mul, m6_mul, m6_inj]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      rw [← hEq]
      exact mul_mem (mul_mem (pow_mem h101 _) (pow_mem h100 _)) (pow_mem h010 _)
    · have hy_pos : 0 < y := by nlinarith
      let ny : ℕ := y.toNat
      let nz : ℕ := (-z).toNat
      have hny_pos : 0 < ny := by omega
      let q : ℕ := nz / ny
      let r : ℕ := nz % ny
      have hdiv : nz = q * ny + r := (Nat.div_add_mod' nz ny).symm
      have hr_lt : r < ny := Nat.mod_lt nz hny_pos
      have hxny : nz ≤ x.toNat * ny := by
        have h1 : (nz : ℤ) = -z := Int.toNat_of_nonneg (by omega)
        have h2 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
        have h3 : (ny : ℤ) = y := Int.toNat_of_nonneg hy
        have hxy_cast : (x.toNat : ℤ) * (ny : ℤ) = x * y := by rw [h2, h3]
        have hle : (nz : ℤ) ≤ (x.toNat * ny : ℕ) := by push_cast; linarith
        exact Nat.cast_le.mp hle
      by_cases hr0 : r = 0
      · have hq_le : q ≤ x.toNat := by
          have hqny : q * ny ≤ x.toNat * ny := by rw [hr0, add_zero] at hdiv; linarith
          exact Nat.le_of_mul_le_mul_right hqny hny_pos
        have hEq : m6 1 0 0 ^ (x.toNat - q) * m6 0 1 0 ^ ny * m6 1 0 0 ^ q = m6 x y z := by
          rw [m6_pow_100, m6_pow_010, m6_pow_100, m6_mul, m6_mul, m6_inj]
          refine ⟨by omega, by omega, ?_⟩
          have hdivZ : (nz : ℤ) = (q : ℤ) * (ny : ℤ) := by
            have := congrArg (Int.ofNat) hdiv; simpa [hr0] using this
          have : (nz : ℤ) = -z := Int.toNat_of_nonneg (by omega)
          have : (ny : ℤ) = y := Int.toNat_of_nonneg hy
          linarith
        rw [← hEq]
        exact mul_mem (mul_mem (pow_mem h100 _) (pow_mem h010 _)) (pow_mem h100 _)
      · have hq1_le : q + 1 ≤ x.toNat := by
          by_contra hlt
          have hxle : x.toNat ≤ q := by omega
          have hmul : x.toNat * ny ≤ q * ny := Nat.mul_le_mul_right ny hxle
          omega
        have hEq : m6 1 0 0 ^ (x.toNat - q - 1) * m6 0 1 0 ^ r * m6 1 0 0 *
            m6 0 1 0 ^ (ny - r) * m6 1 0 0 ^ q = m6 x y z := by
          rw [m6_pow_100, m6_pow_010, m6_pow_010, m6_pow_100,
            m6_mul, m6_mul, m6_mul, m6_mul, m6_inj]
          refine ⟨by omega, by omega, ?_⟩
          have hdivZ : (nz : ℤ) = (q : ℤ) * (ny : ℤ) + (r : ℤ) := by
            have := congrArg (Int.ofNat) hdiv; simpa using this
          have hnz : (nz : ℤ) = -z := Int.toNat_of_nonneg (by omega)
          have hny : (ny : ℤ) = y := Int.toNat_of_nonneg hy
          have hr_cast : ((ny - r : ℕ) : ℤ) = (ny : ℤ) - (r : ℤ) := Int.ofNat_sub hr_lt.le
          rw [hr_cast]
          linarith
        rw [← hEq]
        exact mul_mem (mul_mem (mul_mem (mul_mem (pow_mem h100 _) (pow_mem h010 _)) h100)
          (pow_mem h010 _)) (pow_mem h100 _)

private lemma closure_natPoints_G6 :
    Subgroup.closure (natPoints G6 : Set (upperUnitriangularGroup (Fin 6) ℤ)) = G6 := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro M hM
    exact (mem_natPoints.mp hM).1
  · intro M hM
    rcases eq_m6_of_mem_G6 hM with ⟨x, y, z, rfl⟩
    have h100 : m6 1 0 0 ∈ Subgroup.closure (natPoints G6 : Set _) :=
      Subgroup.subset_closure ((m6_mem_natPoints_G6 1 0 0).mpr (by omega))
    have h101 : m6 1 0 1 ∈ Subgroup.closure (natPoints G6 : Set _) :=
      Subgroup.subset_closure ((m6_mem_natPoints_G6 1 0 1).mpr (by omega))
    have h010 : m6 0 1 0 ∈ Subgroup.closure (natPoints G6 : Set _) :=
      Subgroup.subset_closure ((m6_mem_natPoints_G6 0 1 0).mpr (by omega))
    have hEq : m6 1 0 0 ^ x * m6 0 1 0 ^ y * (m6 1 0 1 * (m6 1 0 0)⁻¹) ^ z = m6 x y z := by
      rw [m6_zpow_100, m6_zpow_010, m6_zpow_001, m6_mul, m6_mul, m6_inj]
      refine ⟨by ring, by ring, by ring⟩
    rw [← hEq]
    exact mul_mem (mul_mem (zpow_mem h100 _) (zpow_mem h010 _))
      (zpow_mem (mul_mem h101 (inv_mem h100)) _)

private noncomputable def S6 : Submonoid (upperUnitriangularGroup (Fin 6) ℤ) where
  carrier := {M ∈ natPoints G6 | M ≠ m6 0 1 0 ∧ M ≠ m6 1 1 0}
  one_mem' := ⟨(natPoints G6).one_mem, by rw [← m6_one, ne_eq, m6_inj]; omega,
    by rw [← m6_one, ne_eq, m6_inj]; omega⟩
  mul_mem' := by
    rintro A B ⟨hA, hA01, hA11⟩ ⟨hB, hB01, hB11⟩
    refine ⟨mul_mem hA hB, ?_, ?_⟩
    · rcases eq_m6_of_mem_G6 (mem_natPoints.mp hA).1 with ⟨x₁, y₁, z₁, rfl⟩
      rcases eq_m6_of_mem_G6 (mem_natPoints.mp hB).1 with ⟨x₂, y₂, z₂, rfl⟩
      rcases (m6_mem_natPoints_G6 x₁ y₁ z₁).mp hA with ⟨hx1, hy1, hlo1, hhi1⟩
      rcases (m6_mem_natPoints_G6 x₂ y₂ z₂).mp hB with ⟨hx2, hy2, hlo2, hhi2⟩
      rw [m6_mul, ne_eq, m6_inj]
      rintro ⟨hx, hy, hz⟩
      have hx0 : x₁ = 0 ∧ x₂ = 0 := ⟨by omega, by omega⟩
      rcases hx0 with ⟨rfl, rfl⟩
      have hz0 : z₁ = 0 ∧ z₂ = 0 := ⟨by omega, by omega⟩
      rcases hz0 with ⟨rfl, rfl⟩
      rcases (by omega : (y₁ = 0 ∧ y₂ = 1) ∨ (y₁ = 1 ∧ y₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hB01 rfl
      · exact hA01 rfl
    · rcases eq_m6_of_mem_G6 (mem_natPoints.mp hA).1 with ⟨x₁, y₁, z₁, rfl⟩
      rcases eq_m6_of_mem_G6 (mem_natPoints.mp hB).1 with ⟨x₂, y₂, z₂, rfl⟩
      rcases (m6_mem_natPoints_G6 x₁ y₁ z₁).mp hA with ⟨hx1, hy1, hlo1, hhi1⟩
      rcases (m6_mem_natPoints_G6 x₂ y₂ z₂).mp hB with ⟨hx2, hy2, hlo2, hhi2⟩
      rw [m6_mul, ne_eq, m6_inj]
      rintro ⟨hx, hy, hz⟩
      rcases (by omega : (x₁ = 0 ∧ x₂ = 1) ∨ (x₁ = 1 ∧ x₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hz1 : z₁ = 0 := by omega
        subst hz1
        rcases (by omega : (y₁ = 0 ∧ y₂ = 1) ∨ (y₁ = 1 ∧ y₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hz2 : z₂ = 0 := by omega
          subst hz2; exact hB11 rfl
        · exact hA01 rfl
      · have hz2 : z₂ = 0 := by omega
        subst hz2
        rcases (by omega : (y₁ = 0 ∧ y₂ = 1) ∨ (y₁ = 1 ∧ y₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hB01 rfl
        · have hz1 : z₁ = 0 := by omega
          subst hz1; exact hA11 rfl

private lemma mem_S6 {M : upperUnitriangularGroup (Fin 6) ℤ} :
    M ∈ S6 ↔ M ∈ natPoints G6 ∧ M ≠ m6 0 1 0 ∧ M ≠ m6 1 1 0 := Iff.rfl

private lemma gaps_S6 : gaps G6 S6 = {m6 0 1 0, m6 1 1 0} := by
  ext M
  rw [mem_gaps, mem_S6]
  refine ⟨fun ⟨hM, hnot⟩ ↦ ?_, ?_⟩
  · by_contra hnot2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot2
    exact hnot ⟨hM, hnot2.1, hnot2.2⟩
  · rintro (rfl | rfl)
    · exact ⟨(m6_mem_natPoints_G6 0 1 0).mpr (by omega), fun h ↦ h.2.1 rfl⟩
    · exact ⟨(m6_mem_natPoints_G6 1 1 0).mpr (by omega), fun h ↦ h.2.2 rfl⟩

private lemma S6_ne_natPoints : S6 ≠ natPoints G6 := fun hEq ↦ by
  have hX : m6 0 1 0 ∈ natPoints G6 := (m6_mem_natPoints_G6 0 1 0).mpr (by omega)
  rw [← hEq] at hX
  exact hX.2.1 rfl

private lemma isUnipotentNumericalMonoid_S6 : IsUnipotentNumericalMonoid G6 S6 := by
  have hSle : S6 ≤ natPoints G6 := fun _ h ↦ h.1
  have hfin : ((natPoints G6 : Set (upperUnitriangularGroup (Fin 6) ℤ)) \
      (S6 : Set (upperUnitriangularGroup (Fin 6) ℤ))).Finite := by
    have hEq : (natPoints G6 : Set (upperUnitriangularGroup (Fin 6) ℤ)) \
        (S6 : Set (upperUnitriangularGroup (Fin 6) ℤ)) = gaps G6 S6 := by
      ext M; simp only [Set.mem_sdiff, SetLike.mem_coe, mem_gaps]
    rw [hEq, gaps_S6]
    exact Set.toFinite _
  exact ⟨hSle, hfin, fg_of_finite_gaps natPoints_G6_fg hSle hfin⟩

private lemma twoSidedFrobenius_S6 : twoSidedFrobenius G6 (S6 : Set _) = {m6 1 1 0} := by
  ext M
  rw [mem_twoSidedFrobenius, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hMN, hMnot, hL, _⟩
    have hgap : M ∈ gaps G6 S6 := mem_gaps.mpr ⟨hMN, hMnot⟩
    rw [gaps_S6] at hgap
    rcases hgap with rfl | rfl
    · exfalso
      have hB : m6 1 0 1 ∈ starSet (natPoints G6 : Set _) :=
        mem_starSet.mpr ⟨(m6_mem_natPoints_G6 1 0 1).mpr (by omega),
          by rw [← m6_one, ne_eq, m6_inj]; omega⟩
      have hmul := hL (m6 1 0 1) hB
      have hEq : m6 0 1 0 * m6 1 0 1 = m6 1 1 0 := by rw [m6_mul]; simp
      rw [hEq] at hmul
      exact hmul.2.2 rfl
    · rfl
  · rintro rfl
    refine ⟨(m6_mem_natPoints_G6 1 1 0).mpr (by omega), fun h ↦ h.2.2 rfl, ?_, ?_⟩
    · intro Z hZ
      rcases mem_starSet.mp hZ with ⟨hZN, hZ1⟩
      rcases eq_m6_of_mem_G6 (mem_natPoints.mp hZN).1 with ⟨x, y, z, rfl⟩
      rcases (m6_mem_natPoints_G6 x y z).mp hZN with ⟨hx, hy, hlo, hhi⟩
      have hxy : 0 < x + y := by
        by_contra hle
        have h0 : x = 0 ∧ y = 0 := ⟨by omega, by omega⟩
        rcases h0 with ⟨rfl, rfl⟩
        have hz0 : z = 0 := by omega
        subst hz0; exact hZ1 m6_one
      rw [SetLike.mem_coe, mem_S6]
      refine ⟨mul_mem ((m6_mem_natPoints_G6 1 1 0).mpr (by omega)) hZN, ?_, ?_⟩ <;>
        · rw [m6_mul, ne_eq, m6_inj]; omega
    · intro Z hZ
      rcases mem_starSet.mp hZ with ⟨hZN, hZ1⟩
      rcases eq_m6_of_mem_G6 (mem_natPoints.mp hZN).1 with ⟨x, y, z, rfl⟩
      rcases (m6_mem_natPoints_G6 x y z).mp hZN with ⟨hx, hy, hlo, hhi⟩
      have hxy : 0 < x + y := by
        by_contra hle
        have h0 : x = 0 ∧ y = 0 := ⟨by omega, by omega⟩
        rcases h0 with ⟨rfl, rfl⟩
        have hz0 : z = 0 := by omega
        subst hz0; exact hZ1 m6_one
      rw [SetLike.mem_coe, mem_S6]
      refine ⟨mul_mem hZN ((m6_mem_natPoints_G6 1 1 0).mpr (by omega)), ?_, ?_⟩ <;>
        · rw [m6_mul, ne_eq, m6_inj]; omega

private lemma isStronglySymmetric_S6 : IsStronglySymmetric G6 S6 := by
  have hA : m6 1 0 0 ∈ S6 := mem_S6.mpr ⟨(m6_mem_natPoints_G6 1 0 0).mpr (by omega),
    by rw [ne_eq, m6_inj]; omega, by rw [ne_eq, m6_inj]; omega⟩
  have hB : m6 1 0 1 ∈ S6 := mem_S6.mpr ⟨(m6_mem_natPoints_G6 1 0 1).mpr (by omega),
    by rw [ne_eq, m6_inj]; omega, by rw [ne_eq, m6_inj]; omega⟩
  have hIrr : IsIrreducible G6 S6 := by
    refine isIrreducible_of_twoSidedFrobenius_card_one isUnipotentNumericalMonoid_S6
      (by rw [twoSidedFrobenius_S6, Set.ncard_singleton]) fun M hM ↦ ?_
    rw [gaps_S6, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rw [twoSidedFrobenius_S6]
    rcases hM with rfl | rfl
    · refine Or.inr ⟨m6 1 1 0, rfl, m6 1 0 0, hA, m6 0 1 0, rfl, ?_⟩
      dsimp only; rw [m6_mul]; simp
    · exact Or.inl ⟨m6 1 1 0, rfl, m6 1 1 0, rfl, 1, S6.one_mem, mul_one _⟩
  refine (isStronglySymmetric_def G6 S6).mpr ⟨hIrr, fun M hM ↦ ?_⟩
  rw [gaps_S6, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rw [twoSidedFrobenius_S6]
  rcases hM with rfl | rfl
  · refine ⟨m6 1 1 0, ⟨rfl, m6 0 1 0, rfl, m6 1 0 1, hB, ?_⟩,
      m6 1 0 0, hA, m6 0 1 0, rfl, ?_⟩
    · dsimp only; rw [m6_mul]; simp
    · dsimp only; rw [m6_mul]; simp
  · exact ⟨m6 1 1 0, ⟨rfl, m6 1 1 0, rfl, 1, S6.one_mem, mul_one _⟩,
      1, S6.one_mem, m6 1 1 0, rfl, one_mul _⟩

private lemma genus_S6 : genus G6 S6 = 2 := by
  rw [genus_def, gaps_S6]
  have hne : m6 0 1 0 ≠ m6 1 1 0 := by rw [ne_eq, m6_inj]; omega
  exact Set.ncard_pair hne

private lemma intervalCount_S6_eq :
    intervalCount (twoSidedOrder (natPoints G6)) (S6 : Set _) (m6 1 1 0) = {1} := by
  ext M
  rw [mem_intervalCount, Set.mem_singleton_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hMS, _, hMC⟩
    rcases twoSidedOrder_iff.mp hMC with ⟨hL, hR⟩
    rcases eq_m6_of_mem_G6 (mem_natPoints.mp hMS.1).1 with ⟨x, y, z, rfl⟩
    rcases (m6_mem_natPoints_G6 x y z).mp hMS.1 with ⟨hx, hy, hlo, hhi⟩
    rw [m6_inv, m6_mul, m6_mem_natPoints_G6] at hL hR
    rcases hL with ⟨hxL, hyL, hloL, hhiL⟩
    rcases hR with ⟨hxR, hyR, hloR, hhiR⟩
    have hx01 : x = 0 ∨ x = 1 := by omega
    have hy01 : y = 0 ∨ y = 1 := by omega
    rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl
    · have hz0 : z = 0 := by omega
      subst hz0; exact m6_one
    · have hz0 : z = 0 := by omega
      subst hz0; exact absurd rfl hMS.2.1
    · have hz01 : z = 0 ∨ z = 1 := by omega
      rcases hz01 with rfl | rfl <;> omega
    · have hz0 : z = 0 := by omega
      subst hz0; exact absurd rfl hMS.2.2
  · rintro rfl
    refine ⟨S6.one_mem, by rw [twoSidedOrder_iff]; simp [(natPoints G6).one_mem], ?_⟩
    rw [twoSidedOrder_iff]
    simpa only [inv_one, one_mul, mul_one] using
      ⟨(m6_mem_natPoints_G6 1 1 0).mpr (by omega), (m6_mem_natPoints_G6 1 1 0).mpr (by omega)⟩

/-- Refutes Theorem `intro:T8` (`cansakran_070824.tex:368-374, 2452-2489`) under **all** §1 standing
assumptions (`G = intPoints G6C` for Zariski-closed `G6C ≤ U(6, ℂ)`, `G(ℕ)` finitely generated,
`G_ℤ = grp(G(ℕ))`, and strongly symmetric proper `S6` with `F_t(S6) = {C6}`), where
`|n(S6, C6, ⪯)| = 1 ≠ 2 = |g(S6, C6, ⪯)| = genus G6 S6`. -/
theorem disproof_theorem_intro_T8 :
    (¬ ∀ (n : ℕ) (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
        (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
        (C : upperUnitriangularGroup (Fin n) ℤ),
        (natPoints G).FG →
        Subgroup.closure (natPoints G : Set _) = G →
        IsStronglySymmetric G S →
        C ∈ twoSidedFrobenius G (S : Set _) →
        (intervalCount (twoSidedOrder (natPoints G)) (S : Set _) C).ncard =
            (gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C).ncard ∧
          (gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C).ncard = genus G S) ∧
    (∃ (G_C : Subgroup (upperUnitriangularGroup (Fin 6) ℂ))
        (S : Submonoid (upperUnitriangularGroup (Fin 6) ℤ))
        (C : upperUnitriangularGroup (Fin 6) ℤ),
        let G := intPoints G_C
        (natPoints G).FG ∧
        Subgroup.closure (natPoints G : Set _) = G ∧
        S ≠ natPoints G ∧
        IsStronglySymmetric G S ∧
        twoSidedFrobenius G (S : Set _) = {C} ∧
        (intervalCount (twoSidedOrder (natPoints G)) (S : Set _) C).ncard = 1 ∧
        (gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C).ncard = 2 ∧
        genus G S = 2 ∧
        (intervalCount (twoSidedOrder (natPoints G)) (S : Set _) C).ncard ≠
          (gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C).ncard) := by
  have hC6 : m6 1 1 0 ∈ twoSidedFrobenius G6 (S6 : Set _) := by
    rw [twoSidedFrobenius_S6]; rfl
  have hn6 : (intervalCount (twoSidedOrder (natPoints G6)) (S6 : Set _) (m6 1 1 0)).ncard = 1 := by
    rw [intervalCount_S6_eq, Set.ncard_singleton]
  have hg6 : (gapIntervalCount G6 (twoSidedOrder (natPoints G6)) (S6 : Set _) (m6 1 1 0)).ncard =
      2 := by
    rw [gapIntervalCount_ncard_eq_genus_of_isStronglySymmetric isStronglySymmetric_S6 hC6, genus_S6]
  refine ⟨fun hall ↦ ?_, ⟨G6C, S6, m6 1 1 0, natPoints_G6_fg, closure_natPoints_G6,
    S6_ne_natPoints, isStronglySymmetric_S6, twoSidedFrobenius_S6, hn6, hg6, genus_S6, ?_⟩⟩
  · have hbad := hall 6 G6 S6 (m6 1 1 0) natPoints_G6_fg closure_natPoints_G6
      isStronglySymmetric_S6 hC6
    rw [hn6, hg6] at hbad
    omega
  · rw [show intPoints G6C = G6 from rfl, hn6, hg6]
    decide

/-! ### 2. Proper-`S` Closed-Subgroup Disproof of Literal `T:PF_Apery` in `U(5, ℂ)` -/

private noncomputable def mat5C (x t : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1, x, t + x * (x - 1) / 2, 0, 0;
     0, 1, x, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, x + t;
     0, 0, 0, 0, 1]

private lemma mat5C_upper (x t : ℂ) : (mat5C x t).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ by fin_cases i <;> rfl⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | rfl

private noncomputable def m5C (x t : ℂ) : upperUnitriangularGroup (Fin 5) ℂ :=
  ⟨(mat5C_upper x t).toGL,
    UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup (mat5C_upper x t)⟩

private lemma centry_m5C (x t : ℂ) (i j : Fin 5) : centry (m5C x t) i j = mat5C x t i j := by
  simp [m5C, centry]

private lemma m5C_one : m5C 0 0 = 1 := by
  apply UpperUnitriangularGroup.ext
  intro i j hij
  change centry (m5C 0 0) i j = centry (1 : upperUnitriangularGroup (Fin 5) ℂ) i j
  rw [centry_m5C]
  simp only [centry, OneMemClass.coe_one, Units.val_one]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | simp [mat5C]

private lemma m5C_mul (x₁ t₁ x₂ t₂ : ℂ) : m5C x₁ t₁ * m5C x₂ t₂ = m5C (x₁ + x₂) (t₁ + t₂) := by
  apply UpperUnitriangularGroup.ext
  intro i j hij
  change centry (m5C x₁ t₁ * m5C x₂ t₂) i j = centry (m5C (x₁ + x₂) (t₁ + t₂)) i j
  rw [centry_m5C]
  have hmul : centry (m5C x₁ t₁ * m5C x₂ t₂) i j =
      ∑ k : Fin 5, mat5C x₁ t₁ i k * mat5C x₂ t₂ k j := by
    simp [centry, Matrix.mul_apply, m5C]
  rw [hmul, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | (simp [mat5C]; done) | (simp [mat5C]; ring)

private lemma m5C_inv (x t : ℂ) : (m5C x t)⁻¹ = m5C (-x) (-t) := by
  rw [inv_eq_iff_mul_eq_one, m5C_mul,
    show (x + -x : ℂ) = 0 from by ring,
    show (t + -t : ℂ) = 0 from by ring, m5C_one]

private def pred5C (A : upperUnitriangularGroup (Fin 5) ℂ) : Prop :=
  centry A 0 3 = 0 ∧ centry A 0 4 = 0 ∧ centry A 1 3 = 0 ∧ centry A 1 4 = 0 ∧
    centry A 2 3 = 0 ∧ centry A 2 4 = 0 ∧
    centry A 0 1 = centry A 1 2 ∧
    2 * centry A 0 2 = 2 * (centry A 3 4 - centry A 0 1) + centry A 0 1 * (centry A 0 1 - 1)

private lemma pred5C_m5C (x t : ℂ) : pred5C (m5C x t) := by
  simp only [pred5C, centry_m5C, mat5C, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  simp only [true_and]
  ring

private lemma eq_m5C_of_pred5C {A : upperUnitriangularGroup (Fin 5) ℂ} (hA : pred5C A) :
    A = m5C (centry A 0 1) (centry A 3 4 - centry A 0 1) := by
  rcases hA with ⟨h03, h04, h13, h14, h23, h24, h01, h02⟩
  have h02' : centry A 0 2 =
      (centry A 3 4 - centry A 0 1) + centry A 0 1 * (centry A 0 1 - 1) / 2 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [h02]
    ring
  apply UpperUnitriangularGroup.ext
  intro i j hij
  change centry A i j = centry (m5C _ _) i j
  rw [centry_m5C]
  fin_cases i <;> fin_cases j <;> dsimp
  all_goals first
    | exact absurd hij (by decide)
    | (simp [mat5C, h03, h04, h13, h14, h23, h24]; done)
    | (simp [mat5C, h01]; done)
    | simp [mat5C, h02']

/-- 2-dimensional abelian Zariski-closed subgroup of `U(5, ℂ)` witnessing
`disproof_theorem_PF_apery_proper_subgroup`. -/
private noncomputable def G5C : Subgroup (upperUnitriangularGroup (Fin 5) ℂ) where
  carrier := {A | pred5C A}
  one_mem' := by rw [Set.mem_ofPred_eq, ← m5C_one]; exact pred5C_m5C 0 0
  mul_mem' := by
    intro A B hA hB
    rw [Set.mem_ofPred_eq, eq_m5C_of_pred5C hA, eq_m5C_of_pred5C hB, m5C_mul]
    exact pred5C_m5C _ _
  inv_mem' := by
    intro A hA
    rw [Set.mem_ofPred_eq, eq_m5C_of_pred5C hA, m5C_inv]
    exact pred5C_m5C _ _

private noncomputable def G5 : Subgroup (upperUnitriangularGroup (Fin 5) ℤ) :=
  intPoints G5C

private lemma two_dvd_mul_pred (x : ℤ) : 2 ∣ x * (x - 1) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h) (x - 1)
  · refine dvd_mul_of_dvd_right ?_ x
    exact Int.dvd_of_emod_eq_zero (by omega)

private lemma two_mul_ediv_self (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) :=
  Int.mul_ediv_cancel' (two_dvd_mul_pred x)

private def mat5 (x t : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, x, t + x * (x - 1) / 2, 0, 0;
     0, 1, x, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, x + t;
     0, 0, 0, 0, 1]

private lemma mat5_upper (x t : ℤ) : (mat5 x t).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ by fin_cases i <;> rfl⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | rfl

private noncomputable def m5 (x t : ℤ) : upperUnitriangularGroup (Fin 5) ℤ :=
  ofMatrix (mat5 x t) (mat5_upper x t)

private lemma entry_m5 (x t : ℤ) (i j : Fin 5) : entry (m5 x t) i j = mat5 x t i j := by
  simp [m5]

private lemma map_m5 (x t : ℤ) :
    UpperUnitriangularGroup.map (Int.castRingHom ℂ) (m5 x t) = m5C x t := by
  apply UpperUnitriangularGroup.ext
  intro i j hij
  change centry (UpperUnitriangularGroup.map (Int.castRingHom ℂ) (m5 x t)) i j =
    centry (m5C x t) i j
  rw [centry_map, entry_m5, centry_m5C]
  have hcast : ((x * (x - 1) / 2 : ℤ) : ℂ) = (x : ℂ) * ((x : ℂ) - 1) / 2 := by
    have h2 : (2 : ℤ) * (x * (x - 1) / 2) = x * (x - 1) := two_mul_ediv_self x
    have h2C : ((2 : ℤ) : ℂ) * ((x * (x - 1) / 2 : ℤ) : ℂ) =
        (x : ℂ) * ((x : ℂ) - 1) := by
      exact_mod_cast h2
    linear_combination (1 / 2 : ℂ) * h2C
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | (simp [mat5, mat5C, hcast])

private lemma m5_inj (x₁ t₁ x₂ t₂ : ℤ) : m5 x₁ t₁ = m5 x₂ t₂ ↔ x₁ = x₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    have h01 := congrArg (fun M ↦ entry M 0 1) h
    have h34 := congrArg (fun M ↦ entry M 3 4) h
    simp only [entry_m5, mat5, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h01 h34
    exact ⟨h01, by linarith⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma m5_one : m5 0 0 = 1 := by
  apply ext_entry
  intro i j hij
  rw [entry_m5]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | simp [mat5]

private lemma m5_mul (x₁ t₁ x₂ t₂ : ℤ) : m5 x₁ t₁ * m5 x₂ t₂ = m5 (x₁ + x₂) (t₁ + t₂) := by
  apply ext_entry
  intro i j hij
  apply Int.cast_injective (α := ℂ)
  have hmap := congrArg (fun M ↦ centry M i j) (m5C_mul x₁ t₁ x₂ t₂)
  rw [show (x₁ : ℂ) + x₂ = ((x₁ + x₂ : ℤ) : ℂ) from by push_cast; rfl,
    show (t₁ : ℂ) + t₂ = ((t₁ + t₂ : ℤ) : ℂ) from by push_cast; rfl,
    ← map_m5, ← map_m5, ← map_m5, ← map_mul, centry_map, centry_map] at hmap
  exact hmap

private lemma m5_inv (x t : ℤ) : (m5 x t)⁻¹ = m5 (-x) (-t) := by
  rw [inv_eq_iff_mul_eq_one, m5_mul,
    show (x + -x : ℤ) = 0 from by ring,
    show (t + -t : ℤ) = 0 from by ring, m5_one]

private lemma m5_pow (x t : ℤ) (k : ℕ) : m5 x t ^ k = m5 (k * x) (k * t) := by
  induction k with
  | zero => simpa using m5_one.symm
  | succ k ih => rw [pow_succ, ih, m5_mul]; push_cast; ring_nf

private lemma m5_zpow (x t k : ℤ) : m5 x t ^ k = m5 (k * x) (k * t) := by
  cases k with
  | ofNat m => simpa using m5_pow x t m
  | negSucc m =>
    rw [zpow_negSucc, m5_pow, m5_inv]
    simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
    congr 1 <;> ring

private lemma m5_mem_G5 (x t : ℤ) : m5 x t ∈ G5 := by
  rw [G5, mem_intPoints, map_m5]
  exact pred5C_m5C x t

private lemma eq_m5_of_mem_G5 {A : upperUnitriangularGroup (Fin 5) ℤ} (hA : A ∈ G5) :
    ∃ x t : ℤ, A = m5 x t := by
  rw [G5, mem_intPoints] at hA
  have hC := eq_m5C_of_pred5C hA
  refine ⟨entry A 0 1, entry A 3 4 - entry A 0 1, ?_⟩
  apply ext_entry
  intro i j hij
  apply Int.cast_injective (α := ℂ)
  simp only [centry_map] at hC
  rw [← Int.cast_sub, ← map_m5] at hC
  have hmap := congrArg (fun M ↦ centry M i j) hC
  simp only [centry_map] at hmap
  exact hmap

private lemma m5_mem_natPoints_G5 (x t : ℤ) :
    m5 x t ∈ natPoints G5 ↔ 0 ≤ x ∧ 0 ≤ x + t ∧ 0 ≤ t + x * (x - 1) / 2 := by
  rw [mem_natPoints, and_iff_right (m5_mem_G5 x t), mem_unipotentNatMonoid_iff_lt]
  constructor
  · intro h
    have h01 := h 0 1 (by decide)
    have h34 := h 3 4 (by decide)
    have h02 := h 0 2 (by decide)
    simp only [entry_m5, mat5, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h01 h34 h02
    exact ⟨h01, h34, h02⟩
  · rintro ⟨hx, h34, h02⟩ i j hij
    rw [entry_m5]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (simp [mat5]; done) | (simp [mat5]; linarith)

private lemma natPoints_G5_fg : (natPoints G5).FG := by
  rw [Submonoid.fg_iff]
  refine ⟨{m5 0 1, m5 1 0, m5 2 (-1), m5 3 (-3), m5 4 (-4), m5 5 (-5)}, ?_, Set.toFinite _⟩
  apply le_antisymm
  · rw [Submonoid.closure_le]
    intro M hM
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (m5_mem_natPoints_G5 _ _).mpr (by decide)
  · intro M hM
    rcases eq_m5_of_mem_G5 (mem_natPoints.mp hM).1 with ⟨x, t, rfl⟩
    rcases (m5_mem_natPoints_G5 x t).mp hM with ⟨hx, h34, h02⟩
    have h01 : m5 0 1 ∈ Submonoid.closure
        ({m5 0 1, m5 1 0, m5 2 (-1), m5 3 (-3), m5 4 (-4), m5 5 (-5)} : Set _) :=
      Submonoid.subset_closure (by simp)
    have h10 : m5 1 0 ∈ Submonoid.closure
        ({m5 0 1, m5 1 0, m5 2 (-1), m5 3 (-3), m5 4 (-4), m5 5 (-5)} : Set _) :=
      Submonoid.subset_closure (by simp)
    have h2 : m5 2 (-1) ∈ Submonoid.closure
        ({m5 0 1, m5 1 0, m5 2 (-1), m5 3 (-3), m5 4 (-4), m5 5 (-5)} : Set _) :=
      Submonoid.subset_closure (by simp)
    have h3 : m5 3 (-3) ∈ Submonoid.closure
        ({m5 0 1, m5 1 0, m5 2 (-1), m5 3 (-3), m5 4 (-4), m5 5 (-5)} : Set _) :=
      Submonoid.subset_closure (by simp)
    have h4 : m5 4 (-4) ∈ Submonoid.closure
        ({m5 0 1, m5 1 0, m5 2 (-1), m5 3 (-3), m5 4 (-4), m5 5 (-5)} : Set _) :=
      Submonoid.subset_closure (by simp)
    have h5 : m5 5 (-5) ∈ Submonoid.closure
        ({m5 0 1, m5 1 0, m5 2 (-1), m5 3 (-3), m5 4 (-4), m5 5 (-5)} : Set _) :=
      Submonoid.subset_closure (by simp)
    by_cases hx0 : x = 0
    · subst hx0
      have h02' : 0 ≤ t := by simpa using h02
      have hEq : m5 0 1 ^ t.toNat = m5 0 t := by
        rw [m5_pow, m5_inj]; omega
      rw [← hEq]; exact pow_mem h01 _
    · by_cases hx1 : x = 1
      · subst hx1
        have h02' : 0 ≤ t := by simpa using h02
        have hEq : m5 1 0 * m5 0 1 ^ t.toNat = m5 1 t := by
          rw [m5_pow, m5_mul, m5_inj]; omega
        rw [← hEq]; exact mul_mem h10 (pow_mem h01 _)
      · by_cases hx2 : x = 2
        · subst hx2
          have h02' : -1 ≤ t := by
            have hd : (2 : ℤ) * (2 - 1) / 2 = 1 := by decide
            omega
          have hEq : m5 2 (-1) * m5 0 1 ^ (t + 1).toNat = m5 2 t := by
            rw [m5_pow, m5_mul, m5_inj]; omega
          rw [← hEq]; exact mul_mem h2 (pow_mem h01 _)
        · have hx3 : 3 ≤ x := by omega
          let nx : ℕ := x.toNat
          have hnx3 : 3 ≤ nx := by omega
          rcases (by omega : nx % 3 = 0 ∨ nx % 3 = 1 ∨ nx % 3 = 2) with hm | hm | hm
          · have hEq : m5 3 (-3) ^ (nx / 3) * m5 0 1 ^ (t + x).toNat = m5 x t := by
              rw [m5_pow, m5_pow, m5_mul, m5_inj]; omega
            rw [← hEq]; exact mul_mem (pow_mem h3 _) (pow_mem h01 _)
          · have hk : 1 ≤ nx / 3 := by omega
            have hEq : m5 3 (-3) ^ (nx / 3 - 1) * m5 4 (-4) * m5 0 1 ^ (t + x).toNat =
                m5 x t := by
              rw [m5_pow, m5_pow, m5_mul, m5_mul, m5_inj]; omega
            rw [← hEq]; exact mul_mem (mul_mem (pow_mem h3 _) h4) (pow_mem h01 _)
          · have hk : 1 ≤ nx / 3 := by omega
            have hEq : m5 3 (-3) ^ (nx / 3 - 1) * m5 5 (-5) * m5 0 1 ^ (t + x).toNat =
                m5 x t := by
              rw [m5_pow, m5_pow, m5_mul, m5_mul, m5_inj]; omega
            rw [← hEq]; exact mul_mem (mul_mem (pow_mem h3 _) h5) (pow_mem h01 _)

private lemma closure_natPoints_G5 :
    Subgroup.closure (natPoints G5 : Set (upperUnitriangularGroup (Fin 5) ℤ)) = G5 := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro M hM; exact (mem_natPoints.mp hM).1
  · intro M hM
    rcases eq_m5_of_mem_G5 hM with ⟨x, t, rfl⟩
    have h10 : m5 1 0 ∈ Subgroup.closure (natPoints G5 : Set _) :=
      Subgroup.subset_closure ((m5_mem_natPoints_G5 1 0).mpr (by decide))
    have h01 : m5 0 1 ∈ Subgroup.closure (natPoints G5 : Set _) :=
      Subgroup.subset_closure ((m5_mem_natPoints_G5 0 1).mpr (by decide))
    have hEq : m5 1 0 ^ x * m5 0 1 ^ t = m5 x t := by
      rw [m5_zpow, m5_zpow, m5_mul, m5_inj]; omega
    rw [← hEq]
    exact mul_mem (zpow_mem h10 _) (zpow_mem h01 _)

private noncomputable def S5 : Submonoid (upperUnitriangularGroup (Fin 5) ℤ) where
  carrier := {M ∈ natPoints G5 | M ≠ m5 0 1}
  one_mem' := ⟨(natPoints G5).one_mem, by rw [← m5_one, ne_eq, m5_inj]; omega⟩
  mul_mem' := by
    rintro A B ⟨hA, hA01⟩ ⟨hB, hB01⟩
    refine ⟨mul_mem hA hB, ?_⟩
    rcases eq_m5_of_mem_G5 (mem_natPoints.mp hA).1 with ⟨x₁, t₁, rfl⟩
    rcases eq_m5_of_mem_G5 (mem_natPoints.mp hB).1 with ⟨x₂, t₂, rfl⟩
    rcases (m5_mem_natPoints_G5 x₁ t₁).mp hA with ⟨hx1, _, h02_1⟩
    rcases (m5_mem_natPoints_G5 x₂ t₂).mp hB with ⟨hx2, _, h02_2⟩
    rw [m5_mul, ne_eq, m5_inj]
    rintro ⟨hx, ht⟩
    have hx0 : x₁ = 0 ∧ x₂ = 0 := ⟨by omega, by omega⟩
    rcases hx0 with ⟨rfl, rfl⟩
    simp only [zero_mul, Int.zero_ediv, add_zero] at h02_1 h02_2
    rcases (by omega : (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hB01 rfl
    · exact hA01 rfl

private lemma mem_S5 {M : upperUnitriangularGroup (Fin 5) ℤ} :
    M ∈ S5 ↔ M ∈ natPoints G5 ∧ M ≠ m5 0 1 := Iff.rfl

private lemma S5_ne_natPoints : S5 ≠ natPoints G5 := fun hEq ↦ by
  have h01 : m5 0 1 ∈ natPoints G5 := (m5_mem_natPoints_G5 0 1).mpr (by decide)
  rw [← hEq] at h01
  exact h01.2 rfl

private lemma isUnipotentNumericalMonoid_S5 : IsUnipotentNumericalMonoid G5 S5 := by
  have hSle : S5 ≤ natPoints G5 := fun _ h ↦ h.1
  have hfin : ((natPoints G5 : Set (upperUnitriangularGroup (Fin 5) ℤ)) \
      (S5 : Set (upperUnitriangularGroup (Fin 5) ℤ))).Finite := by
    have hEq : (natPoints G5 : Set (upperUnitriangularGroup (Fin 5) ℤ)) \
        (S5 : Set (upperUnitriangularGroup (Fin 5) ℤ)) = {m5 0 1} := by
      ext M
      simp only [Set.mem_sdiff, SetLike.mem_coe, mem_S5, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hM, hnot⟩
        by_contra hne
        exact hnot ⟨hM, hne⟩
      · rintro rfl
        exact ⟨(m5_mem_natPoints_G5 0 1).mpr (by decide), fun h ↦ h.2 rfl⟩
    rw [hEq]
    exact Set.finite_singleton _
  exact ⟨hSle, hfin, fg_of_finite_gaps natPoints_G5_fg hSle hfin⟩

/-- Refutes the literal equality in Theorem `T:PF_Apery` (`cansakran_070824.tex:1784-1789`) on a
proper unipotent numerical monoid `S5 ≠ natPoints G5` inside the Zariski-closed subgroup
`G5C ≤ U(5, ℂ)` (`G5 := intPoints G5C`), showing that intersecting with `natPoints G` in
`twoSidedPseudoFrobenius_eq_apery_inter` is genuinely required even for proper `S`. -/
theorem disproof_theorem_PF_apery_proper_subgroup :
    (¬ ∀ (n : ℕ) (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
        (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
        (A : upperUnitriangularGroup (Fin n) ℤ),
        IsUnipotentNumericalMonoid G S →
        (natPoints G).FG →
        Subgroup.closure (natPoints G : Set _) = G →
        S ≠ natPoints G →
        A ∈ starSet (S : Set _) →
        twoSidedPseudoFrobenius G S (S : Set _) =
          ((fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A)) ∩
            ((fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A))) ∧
    (∃ (G_C : Subgroup (upperUnitriangularGroup (Fin 5) ℂ))
        (S : Submonoid (upperUnitriangularGroup (Fin 5) ℤ))
        (A B : upperUnitriangularGroup (Fin 5) ℤ),
        let G := intPoints G_C
        IsUnipotentNumericalMonoid G S ∧
        (natPoints G).FG ∧
        Subgroup.closure (natPoints G : Set _) = G ∧
        S ≠ natPoints G ∧
        A ∈ starSet (S : Set _) ∧
        B ∈ maxLeft S (leftApery S A) ∧
        B ∈ maxRight S (rightApery S A) ∧
        A⁻¹ * B ∉ natPoints G ∧
        A⁻¹ * B = B * A⁻¹ ∧
        twoSidedPseudoFrobenius G S (S : Set _) ≠
          ((fun X ↦ A⁻¹ * X) '' maxLeft S (leftApery S A)) ∩
            ((fun X ↦ X * A⁻¹) '' maxRight S (rightApery S A))) := by
  let A := m5 0 2
  let B := m5 1 1
  have hA : A ∈ starSet (S5 : Set _) :=
    mem_starSet.mpr ⟨mem_S5.mpr ⟨(m5_mem_natPoints_G5 0 2).mpr (by decide),
      by rw [ne_eq, m5_inj]; omega⟩, by rw [← m5_one, ne_eq, m5_inj]; omega⟩
  have hB : B ∈ S5 := mem_S5.mpr ⟨(m5_mem_natPoints_G5 1 1).mpr (by decide),
    by rw [ne_eq, m5_inj]; omega⟩
  have hAinvB : A⁻¹ * B = m5 1 (-1) := by
    rw [m5_inv, m5_mul, m5_inj]; omega
  have hBAinv : B * A⁻¹ = m5 1 (-1) := by
    rw [m5_inv, m5_mul, m5_inj]; omega
  have hZnotN : A⁻¹ * B ∉ natPoints G5 := by
    rw [hAinvB, m5_mem_natPoints_G5]
    have h02 : (1 : ℤ) * ((1 : ℤ) - 1) / 2 = 0 := by decide
    omega
  have hZnotS : A⁻¹ * B ∉ S5 := fun h ↦ hZnotN h.1
  have hZnotS_R : B * A⁻¹ ∉ S5 := fun h ↦ by
    rw [hBAinv, ← hAinvB] at h
    exact hZnotN h.1
  have hstep : ∀ C ∈ starSet (S5 : Set _), m5 1 (-1) * C ∈ S5 := by
    intro C hC
    rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
    rcases eq_m5_of_mem_G5 (mem_natPoints.mp hCS.1).1 with ⟨x, t, rfl⟩
    rcases (m5_mem_natPoints_G5 x t).mp hCS.1 with ⟨hx, h34, h02⟩
    have hC01 : m5 x t ≠ m5 0 1 := hCS.2
    rw [m5_mul]
    refine mem_S5.mpr ⟨(m5_mem_natPoints_G5 _ _).mpr ⟨by omega, by omega, ?_⟩,
      by rw [ne_eq, m5_inj]; omega⟩
    have hmul : (1 + x) * ((1 + x) - 1) = x * (x - 1) + 2 * x := by ring
    have hdiv : (x * (x - 1) + 2 * x) / 2 = x * (x - 1) / 2 + x := by
      rw [Int.add_ediv_of_dvd_left (two_dvd_mul_pred x)]
      omega
    rw [hmul, hdiv]
    by_cases hx0 : x = 0
    · subst hx0
      have h02' : 0 ≤ t := by simpa using h02
      have ht0 : t ≠ 0 := fun h0 ↦ hC1 (by subst h0; exact m5_one)
      have ht1 : t ≠ 1 := fun h1 ↦ hC01 (by subst h1; rfl)
      omega
    · omega
  have hBmaxL : B ∈ maxLeft S5 (leftApery S5 A) := by
    refine mem_maxLeft.mpr ⟨mem_leftApery.mpr ⟨hB, hZnotS⟩, fun Y hY hord ↦ ?_⟩
    rcases mem_leftApery.mp hY with ⟨hYS, hAY⟩
    by_contra hne
    have hC : B⁻¹ * Y ∈ starSet (S5 : Set _) :=
      mem_starSet.mpr ⟨leftOrder_iff.mp hord, fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm⟩
    have hEq : A⁻¹ * Y = m5 1 (-1) * (B⁻¹ * Y) := by
      rw [← hAinvB]; group
    exact hAY (hEq ▸ hstep _ hC)
  have hBmaxR : B ∈ maxRight S5 (rightApery S5 A) := by
    refine mem_maxRight.mpr ⟨mem_rightApery.mpr ⟨hB, hZnotS_R⟩, fun Y hY hord ↦ ?_⟩
    rcases mem_rightApery.mp hY with ⟨hYS, hYA⟩
    by_contra hne
    have hC : Y * B⁻¹ ∈ starSet (S5 : Set _) :=
      mem_starSet.mpr ⟨rightOrder_iff.mp hord, fun h1 ↦ hne (mul_inv_eq_one.mp h1)⟩
    have hEq : Y * A⁻¹ = m5 1 (-1) * (Y * B⁻¹) := by
      have hcomm : m5 1 (-1) * (Y * B⁻¹) = (Y * B⁻¹) * (B * A⁻¹) := by
        rw [hBAinv]
        rcases eq_m5_of_mem_G5 (mem_natPoints.mp hYS.1).1 with ⟨x, t, rfl⟩
        simp only [B, m5_inv, m5_mul, m5_inj]
        constructor <;> ring
      rw [hcomm]; group
    exact hYA (hEq ▸ hstep _ hC)
  have hPF_ne : twoSidedPseudoFrobenius G5 S5 (S5 : Set _) ≠
      ((fun X ↦ A⁻¹ * X) '' maxLeft S5 (leftApery S5 A)) ∩
        ((fun X ↦ X * A⁻¹) '' maxRight S5 (rightApery S5 A)) := by
    intro hEq
    have hin : A⁻¹ * B ∈ twoSidedPseudoFrobenius G5 S5 (S5 : Set _) := by
      rw [hEq]
      exact ⟨⟨B, hBmaxL, rfl⟩, ⟨B, hBmaxR, hBAinv.trans hAinvB.symm⟩⟩
    exact hZnotN (mem_twoSidedPseudoFrobenius.mp hin).1
  refine ⟨fun hall ↦ ?_, ⟨G5C, S5, A, B, isUnipotentNumericalMonoid_S5, natPoints_G5_fg,
    closure_natPoints_G5, S5_ne_natPoints, hA, hBmaxL, hBmaxR, hZnotN,
    hAinvB.trans hBAinv.symm, hPF_ne⟩⟩
  exact hPF_ne (hall 5 G5 S5 A isUnipotentNumericalMonoid_S5 natPoints_G5_fg
    closure_natPoints_G5 S5_ne_natPoints hA)

/-- Joint non-vacuity verification for the Zariski-closed subgroup witnesses in `SubgroupErrata`. -/
theorem nonvacuity_subgroup_errata :
    (∃ (G_C : Subgroup (upperUnitriangularGroup (Fin 6) ℂ))
        (S : Submonoid (upperUnitriangularGroup (Fin 6) ℤ))
        (C : upperUnitriangularGroup (Fin 6) ℤ),
        let G := intPoints G_C
        IsUnipotentNumericalMonoid G S ∧ (natPoints G).FG ∧
          Subgroup.closure (natPoints G : Set _) = G ∧ S ≠ natPoints G ∧
          IsStronglySymmetric G S ∧ C ∈ twoSidedFrobenius G (S : Set _)) ∧
    (∃ (G_C : Subgroup (upperUnitriangularGroup (Fin 5) ℂ))
        (S : Submonoid (upperUnitriangularGroup (Fin 5) ℤ))
        (A : upperUnitriangularGroup (Fin 5) ℤ),
        let G := intPoints G_C
        IsUnipotentNumericalMonoid G S ∧ (natPoints G).FG ∧
          Subgroup.closure (natPoints G : Set _) = G ∧ S ≠ natPoints G ∧
          A ∈ starSet (S : Set _)) := by
  rcases disproof_theorem_intro_T8.2 with
    ⟨G_C6, S_6, C_6, hfg6, hcl6, hne6, hSS6, hF6, _, _, _, _⟩
  rcases disproof_theorem_PF_apery_proper_subgroup.2 with
    ⟨G_C5, S_5, A_5, _, hS5, hfg5, hcl5, hne5, hA5, _, _, _, _, _⟩
  have hS6 : IsUnipotentNumericalMonoid (intPoints G_C6) S_6 :=
    ((isIrreducible_def (intPoints G_C6) S_6).mp hSS6.isIrreducible).1
  exact ⟨⟨G_C6, S_6, C_6, hS6, hfg6, hcl6, hne6, hSS6, by rw [hF6]; rfl⟩,
    ⟨G_C5, S_5, A_5, hS5, hfg5, hcl5, hne5, hA5⟩⟩

end Papers.arxiv_2407_06319
