module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.EffectiveDecomposition

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Kronecker's Theorem and Torus Orbit Closure (Section 3.1, Theorem 2, Lemma 3, Corollary 4)

This module formalizes the topological and Diophantine results of Section 3.1 of Karimov
(arXiv:2410.13053):

1. `kronecker_classical` (Theorem 2, `thm:kronecker-classical`): simultaneous inhomogeneous
   Diophantine approximation with arbitrary integer relations, yielding infinitely many `n : ℕ`,
   proved unconditionally via Fourier analysis on `UnitAddTorus (Fin l)`.
2. `kroneckerSet_isCompact`, `kroneckerSet_isSemialgebraicComplex`, and
   `kronecker_uniform_recurrence` (Lemma 3, `thm:kronecker-uniform-recurrence`): compactness,
   semialgebraicity, and uniform recurrence of `n ↦ β^n` inside `X(β)`. (The computable
   representation of `X(β)` via an explicit Masser-type height/pigeonhole bound is constructed in
   `Papers.arxiv_2410_13053.MasserBound`.)
3. `kronecker_closure` (Corollary 4, `thm:kronecker-closure`): `X(β)` equals the topological
   closure of `{β^n | n ∈ ℕ}` in `ℂ^l` (and hence in `𝕋^l`).

## Main definitions

* `Papers.arxiv_2410_13053.distToInt`: distance `[[ x ]]` from `x ∈ ℝ` to the nearest integer.
* `Papers.arxiv_2410_13053.distToMult`: distance `[[ x ]]_y` from `x ∈ ℝ` to `y · ℤ`.
* `Papers.arxiv_2410_13053.orComplexMul`, `orComplexPow`, `orComplexZPowRel`: computable
  `langOR` complex arithmetic builders encoding multiplicative relations `∏ z_i^{k_i} = 1`.

## Main results

* `Papers.arxiv_2410_13053.kronecker_classical`: Theorem 2 (`thm:kronecker-classical`).
* `Papers.arxiv_2410_13053.kroneckerSet_isCompact`: compactness of `X(β)`.
* `Papers.arxiv_2410_13053.kroneckerSet_isSemialgebraicComplex`: semialgebraicity of `X(β)`.
* `Papers.arxiv_2410_13053.kronecker_uniform_recurrence`: uniform recurrence of `n ↦ β^n`
  in `X(β)` (Lemma 3).
* `Papers.arxiv_2410_13053.kronecker_closure`: Corollary 4 (`thm:kronecker-closure`).
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language MeasureTheory Filter Topology Set UnitAddTorus
open scoped Real

public section

/-! ### Distance to the nearest integer and complex relation formulas -/

/-- Closest distance `[[ x ]]` from `x ∈ ℝ` to an integer. -/
@[expose] noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - round x|

/-- Closest distance `[[ x ]]_y` from `x ∈ ℝ` to an integer multiple of `y`. -/
@[expose] noncomputable def distToMult (y x : ℝ) : ℝ :=
  if y = 0 then |x| else |y| * distToInt (x / y)

theorem distToInt_eq_norm_unitAddCircle (x : ℝ) :
    distToInt x = ‖(x : UnitAddCircle)‖ := by
  rw [distToInt, UnitAddCircle.norm_eq]

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  abs_nonneg _

theorem distToMult_one (x : ℝ) : distToMult 1 x = distToInt x := by
  simp [distToMult]

theorem norm_exp_I_sub_exp_I_le (θ φ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ≤
      2 * π * distToInt ((θ - φ) / (2 * π)) := by
  let m : ℤ := round ((θ - φ) / (2 * π))
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hper : Complex.exp (Complex.I * φ) =
      Complex.exp (Complex.I * ((φ + 2 * π * m : ℝ) : ℂ)) := by
    have harg : Complex.I * ((φ + 2 * π * m : ℝ) : ℂ) =
        Complex.I * φ + m * (2 * π * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper]
  have h1 : ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * ((φ + 2 * π * m : ℝ) : ℂ))‖ ≤
      |(θ : ℝ) - (φ + 2 * π * m)| := by
    have hfour : ∀ t : ℝ,
        fourier (T := 2 * π) 1 (t : AddCircle (2 * π)) = Complex.exp (Complex.I * t) := by
      intro t
      rw [fourier_coe_apply]
      congr 1
      have h2piC : (2 * π : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
      push_cast
      field_simp [h2piC]
    rw [← hfour θ, ← hfour (φ + 2 * π * m)]
    have hle := TauCeti.norm_fourier_coe_sub_le (T := 2 * π) 1 θ (φ + 2 * π * m)
    have hnorm1 : ‖(2 * π * Complex.I * (1 : ℤ) / ((2 * π : ℝ) : ℂ) : ℂ)‖ = 1 := by
      rw [TauCeti.norm_two_pi_I_mul_intCast_div h2pi 1]
      simp
    rw [hnorm1, one_mul] at hle
    exact hle
  have hdiff : |(θ : ℝ) - (φ + 2 * π * m)| = 2 * π * distToInt ((θ - φ) / (2 * π)) := by
    have hmul : 2 * π * distToInt ((θ - φ) / (2 * π)) =
        |2 * π * ((θ - φ) / (2 * π) - m)| := by
      rw [distToInt, abs_mul, abs_of_pos h2pi]
    rw [hmul]
    congr 1
    rw [mul_sub, mul_div_cancel₀ _ h2pi.ne']
    ring
  linarith

/-! ### Computable `langOR` complex arithmetic for multiplicative torus relations -/

/-- Pair of `langOR` terms representing a complex number `(re, im)`. -/
abbrev ORComplex (α : Type*) := langOR.Term α × langOR.Term α

/-- Realization of an `ORComplex` pair as a complex number. -/
noncomputable def realizeORComplex {α : Type*} (z : ORComplex (α ⊕ Fin 0)) (v : α → ℝ) : ℂ :=
  ⟨RealizeTermOR z.1 (Sum.elim v default), RealizeTermOR z.2 (Sum.elim v default)⟩

/-- Real part of `realizeORComplex z v`. -/
theorem realizeORComplex_re {α : Type*} (z : ORComplex (α ⊕ Fin 0)) (v : α → ℝ) :
    (realizeORComplex z v).re = RealizeTermOR z.1 (Sum.elim v default) := by
  rfl

/-- Imaginary part of `realizeORComplex z v`. -/
theorem realizeORComplex_im {α : Type*} (z : ORComplex (α ⊕ Fin 0)) (v : α → ℝ) :
    (realizeORComplex z v).im = RealizeTermOR z.2 (Sum.elim v default) := by
  rfl

/-- Constant `1 : ℂ` as an `ORComplex`. -/
def orComplexOne {α : Type*} : ORComplex α := (orOne, orZero)

/-- Complex multiplication on `ORComplex`. -/
def orComplexMul {α : Type*} (z w : ORComplex α) : ORComplex α :=
  (orSub (orMul z.1 w.1) (orMul z.2 w.2), orAdd (orMul z.1 w.2) (orMul z.2 w.1))

/-- Natural-number power on `ORComplex`. -/
def orComplexPow {α : Type*} (z : ORComplex α) : ℕ → ORComplex α
  | 0 => orComplexOne
  | k + 1 => orComplexMul (orComplexPow z k) z

/-- Complex variable `z_i = (re_i, im_i)` stored in split real/imaginary blocks
`[offset, offset + l)` and `[offset + l, offset + l + l)`. -/
def orComplexTupleVar {n : ℕ} (l offset : ℕ) (h : offset + (l + l) ≤ n) (i : Fin l) :
    ORComplex (Fin n ⊕ Fin 0) :=
  (orFreeVar ⟨offset + i.val, by omega⟩, orFreeVar ⟨offset + l + i.val, by omega⟩)

@[simp]
theorem realizeORComplex_one {α : Type*} (v : α → ℝ) :
    realizeORComplex (orComplexOne (α := α ⊕ Fin 0)) v = 1 := by
  apply Complex.ext <;> simp [realizeORComplex, orComplexOne]

/-- Realization of `orComplexTupleVar` reads the real and imaginary coordinates from `v`. -/
theorem realizeORComplex_orComplexTupleVar {n : ℕ} (l offset : ℕ) (h : offset + (l + l) ≤ n)
    (i : Fin l) (v : Fin n → ℝ) :
    realizeORComplex (orComplexTupleVar l offset h i) v =
      ⟨v ⟨offset + i.val, by omega⟩, v ⟨offset + l + i.val, by omega⟩⟩ := by
  apply Complex.ext <;> simp [realizeORComplex, orComplexTupleVar]

@[simp]
theorem realizeORComplex_mul {α : Type*} (z w : ORComplex (α ⊕ Fin 0)) (v : α → ℝ) :
    realizeORComplex (orComplexMul z w) v = realizeORComplex z v * realizeORComplex w v := by
  apply Complex.ext <;> simp [realizeORComplex, orComplexMul]

@[simp]
theorem realizeORComplex_pow {α : Type*} (z : ORComplex (α ⊕ Fin 0)) (k : ℕ) (v : α → ℝ) :
    realizeORComplex (orComplexPow z k) v = realizeORComplex z v ^ k := by
  induction k with
  | zero => simp [orComplexPow]
  | succ k ih => simp [orComplexPow, pow_succ, ih]

/-- Product of a list of `ORComplex` terms. -/
def orComplexProd {α : Type*} : List (ORComplex α) → ORComplex α
  | [] => orComplexOne
  | z :: zs => orComplexMul z (orComplexProd zs)

@[simp]
theorem realizeORComplex_prod {α : Type*} (zs : List (ORComplex (α ⊕ Fin 0))) (v : α → ℝ) :
    realizeORComplex (orComplexProd zs) v = (zs.map (fun z ↦ realizeORComplex z v)).prod := by
  induction zs with
  | nil => simp [orComplexProd]
  | cons z zs ih => simp [orComplexProd, ih]

/-- Formula encoding equality of two `ORComplex` terms. -/
def orComplexEq {α : Type*} (z w : ORComplex (α ⊕ Fin 0)) : langOR.Formula α :=
  orAnd (orEq z.1 w.1) (orEq z.2 w.2)

@[simp]
theorem realizeOR_orComplexEq {α : Type*} (z w : ORComplex (α ⊕ Fin 0)) (v : α → ℝ) :
    RealizeOR (orComplexEq z w) v ↔ realizeORComplex z v = realizeORComplex w v := by
  simp only [orComplexEq, realizeOR_orAnd, realizeOR_orEq, realizeORComplex, Complex.ext_iff]

/-- Formula encoding `‖z‖ = 1` (i.e., `re^2 + im^2 = 1`) for an `ORComplex` term. -/
def orComplexUnit {α : Type*} (z : ORComplex (α ⊕ Fin 0)) : langOR.Formula α :=
  orEq (orAdd (orMul z.1 z.1) (orMul z.2 z.2)) orOne

@[simp]
theorem realizeOR_orComplexUnit {α : Type*} (z : ORComplex (α ⊕ Fin 0)) (v : α → ℝ) :
    RealizeOR (orComplexUnit z) v ↔ realizeORComplex z v ∈ unitCircle := by
  simp only [orComplexUnit, realizeOR_orEq, realizeTermOR_orAdd, realizeTermOR_orMul,
    realizeTermOR_orOne, mem_unitCircle]
  have hsq : ‖realizeORComplex z v‖ ^ 2 =
      RealizeTermOR z.1 (Sum.elim v default) * RealizeTermOR z.1 (Sum.elim v default) +
      RealizeTermOR z.2 (Sum.elim v default) * RealizeTermOR z.2 (Sum.elim v default) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  rw [← hsq]
  constructor
  · intro h; nlinarith [norm_nonneg (realizeORComplex z v)]
  · intro h; rw [h, one_pow]

/-- Formula encoding the multiplicative relation `∏_{i} z_i^{k_i} = 1` (written without division
as `∏_{k_i ≥ 0} z_i^{k_i} = ∏_{k_i < 0} z_i^{-k_i}`) for unit complex tuples. -/
def orMultRelFormula {l n : ℕ} (zs : Fin l → ORComplex (Fin n ⊕ Fin 0)) (k : Fin l → ℤ) :
    langOR.Formula (Fin n) :=
  let lhs := orComplexProd ((List.finRange l).map fun i ↦
    if 0 ≤ k i then orComplexPow (zs i) (k i).toNat else orComplexOne)
  let rhs := orComplexProd ((List.finRange l).map fun i ↦
    if k i < 0 then orComplexPow (zs i) (-k i).toNat else orComplexOne)
  orComplexEq lhs rhs

/-- For nonzero complex numbers `z_i`, `orMultRelFormula` holds iff `∏ i, z_i ^ (k i) = 1`. -/
theorem realizeOR_orMultRelFormula {l n : ℕ} (zs : Fin l → ORComplex (Fin n ⊕ Fin 0))
    (k : Fin l → ℤ) (v : Fin n → ℝ) (hnz : ∀ i, realizeORComplex (zs i) v ≠ 0) :
    RealizeOR (orMultRelFormula zs k) v ↔ ∏ i : Fin l, realizeORComplex (zs i) v ^ k i = 1 := by
  simp only [orMultRelFormula, realizeOR_orComplexEq, realizeORComplex_prod, List.map_map,
    ← Fin.prod_univ_def, Function.comp_def]
  have hpos : ∀ i : Fin l,
      realizeORComplex (if 0 ≤ k i then orComplexPow (zs i) (k i).toNat else orComplexOne) v =
        if 0 ≤ k i then realizeORComplex (zs i) v ^ (k i).toNat else 1 := fun i ↦ by
    split_ifs <;> simp
  have hneg : ∀ i : Fin l,
      realizeORComplex (if k i < 0 then orComplexPow (zs i) (-k i).toNat else orComplexOne) v =
        if k i < 0 then realizeORComplex (zs i) v ^ (-k i).toNat else 1 := fun i ↦ by
    split_ifs <;> simp
  simp only [hpos, hneg]
  have hnzR : (∏ i : Fin l, if k i < 0 then realizeORComplex (zs i) v ^ (-k i).toNat else 1) ≠
      0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    split_ifs
    · exact pow_ne_zero _ (hnz i)
    · exact one_ne_zero
  rw [← div_eq_one_iff_eq hnzR, ← Finset.prod_div_distrib]
  refine Iff.of_eq (congrArg (· = 1) (Finset.prod_congr rfl fun i _ ↦ ?_))
  by_cases hk : 0 ≤ k i
  · have hnk : ¬k i < 0 := not_lt.mpr hk
    simp only [hk, ↓reduceIte, hnk, div_one]
    rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  · have hlt : k i < 0 := lt_of_not_ge hk
    simp only [hk, ↓reduceIte, hlt, one_div]
    rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

/-- Given a finite list of integer relation vectors `rels : List (Fin l → ℤ)`, build the `langOR`
formula on `Fin (l + l)` defining `{ z ∈ 𝕋^l | ∀ k ∈ rels, ∏ z_i^{k_i} = 1 }`. -/
def torusRelationsFormula (l : ℕ) (rels : List (Fin l → ℤ)) : langOR.Formula (Fin (l + l)) :=
  let zs : Fin l → ORComplex (Fin (l + l) ⊕ Fin 0) :=
    orComplexTupleVar l 0 (by omega)
  let hunit := orAndList ((List.finRange l).map fun i ↦ orComplexUnit (zs i))
  let hrels := orAndList (rels.map fun k ↦ orMultRelFormula zs k)
  orAnd hunit hrels

/-- Realization of `torusRelationsFormula` on `complexTupleToReal z`. -/
theorem realizeOR_torusRelationsFormula {l : ℕ} (rels : List (Fin l → ℤ)) (z : Fin l → ℂ) :
    RealizeOR (torusRelationsFormula l rels) (complexTupleToReal z) ↔
      (∀ i, z i ∈ unitCircle) ∧ ∀ k ∈ rels, ∏ i : Fin l, z i ^ k i = 1 := by
  have hzs : ∀ i : Fin l,
      realizeORComplex (orComplexTupleVar l 0 (by omega) i) (complexTupleToReal z) = z i := by
    intro i
    apply Complex.ext
    · simp only [realizeORComplex, orComplexTupleVar, realizeTermOR_orFreeVar, Nat.zero_add]
      have h1 : (⟨i.val, by omega⟩ : Fin (l + l)) = Fin.castAdd l i := rfl
      rw [h1, complexTupleToReal_castAdd]
    · simp only [realizeORComplex, orComplexTupleVar, realizeTermOR_orFreeVar, Nat.zero_add]
      have h1 : (⟨l + i.val, by omega⟩ : Fin (l + l)) = Fin.natAdd l i := rfl
      rw [h1, complexTupleToReal_natAdd]
  simp only [torusRelationsFormula, realizeOR_orAnd, realizeOR_orAndList, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    realizeOR_orComplexUnit, hzs]
  refine and_congr_right fun hunit ↦ ?_
  have hnz : ∀ i : Fin l,
      realizeORComplex (orComplexTupleVar l 0 (by omega) i) (complexTupleToReal z) ≠ 0 := by
    intro i
    rw [hzs i]
    exact ne_zero_of_mem_unitCircle (hunit i)
  constructor
  · intro h k hk
    have hk' := h (orMultRelFormula (orComplexTupleVar l 0 (by omega)) k) k ⟨hk, rfl⟩
    rw [realizeOR_orMultRelFormula _ k (complexTupleToReal z) hnz] at hk'
    simpa only [hzs] using hk'
  · rintro h _ k ⟨hk, rfl⟩
    rw [realizeOR_orMultRelFormula _ k (complexTupleToReal z) hnz]
    simpa only [hzs] using h k hk

/-! ### Theorem 2 (`thm:kronecker-classical`): General Kronecker's theorem -/

private theorem measurePreserving_sub_right_torus {l : ℕ} (p : UnitAddTorus (Fin l)) :
    MeasurePreserving (fun z : UnitAddTorus (Fin l) ↦ z - p) volume volume := by
  have hvol : (volume : Measure (UnitAddTorus (Fin l))) = Measure.pi fun _ ↦ volume := rfl
  have hcomp : (fun z : UnitAddTorus (Fin l) ↦ z - p) = fun z i ↦ z i - p i := rfl
  rw [hvol, hcomp]
  exact MeasureTheory.measurePreserving_pi _ _ fun i ↦
    MeasureTheory.measurePreserving_sub_right volume (p i)

private theorem integral_sub_left_torus {l : ℕ} (w : UnitAddTorus (Fin l))
    (f : UnitAddTorus (Fin l) → ℂ) :
    ∫ z : UnitAddTorus (Fin l), f (w - z) = ∫ z : UnitAddTorus (Fin l), f z := by
  have hmp : MeasurePreserving (fun z : UnitAddTorus (Fin l) ↦ w - z) volume volume := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    have hcomp : (fun z : UnitAddTorus (Fin l) ↦ w - z) = fun z i ↦ w i + (-z i) := by
      ext z i; simp [sub_eq_add_neg]
    rw [hcomp]
    exact MeasureTheory.measurePreserving_pi _ _ fun i ↦
      (MeasureTheory.measurePreserving_add_left AddCircle.haarAddCircle (w i)).comp
        (MeasureTheory.Measure.measurePreserving_neg AddCircle.haarAddCircle)
  exact hmp.integral_comp (MeasurableEquiv.subLeft w).measurableEmbedding f

/-- **Theorem 2 (`thm:kronecker-classical`)**: General Kronecker's theorem in simultaneous
Diophantine approximation with arbitrary integer relations. -/
theorem kronecker_classical {l : ℕ} (lam x : Fin l → ℝ)
    (hrel : ∀ u : Fin l → ℤ,
      (∃ m : ℤ, ∑ i : Fin l, (u i : ℝ) * lam i = m) →
      (∃ m : ℤ, ∑ i : Fin l, (u i : ℝ) * x i = m))
    {ε : ℝ} (hε : 0 < ε) :
    { n : ℕ | ∀ i : Fin l, distToInt (n * lam i - x i) < ε }.Infinite := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_contra hnone
  push Not at hnone
  let γ : ℕ → UnitAddTorus (Fin l) := fun n i ↦ ((n * lam i : ℝ) : UnitAddCircle)
  let p : UnitAddTorus (Fin l) := fun i ↦ ((x i : ℝ) : UnitAddCircle)
  have hdist_ge : ∀ n > M, ε ≤ dist (γ n) p := by
    intro n hn
    have hnot : ¬∀ i : Fin l, distToInt (n * lam i - x i) < ε :=
      fun h ↦ absurd (hnone n h) (not_le.mpr hn)
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    calc ε ≤ distToInt (n * lam i - x i) := hi
      _ = ‖((n * lam i - x i : ℝ) : UnitAddCircle)‖ := distToInt_eq_norm_unitAddCircle _
      _ = dist (γ n i) (p i) := by
          rw [dist_eq_norm]
          simp [γ, p]
      _ ≤ dist (γ n) p := dist_le_pi_dist (γ n) p i
  -- Build a nonnegative continuous bump `φ` supported in `B(0, ε / 2)` and its autocorrelation `F`.
  let φ : C(UnitAddTorus (Fin l), ℝ) := ⟨fun w ↦ max 0 (ε / 2 - dist w 0), by fun_prop⟩
  let φC : C(UnitAddTorus (Fin l), ℂ) := ⟨fun w ↦ (φ w : ℂ), by fun_prop⟩
  have hF_cont : Continuous (fun z : UnitAddTorus (Fin l) ↦
      ∫ w : UnitAddTorus (Fin l), φC w * φC (w - z)) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ ↦ ‖φC‖ * ‖φC‖) ?_ ?_ (integrable_const _) ?_
    · intro z
      exact ((φC.continuous.mul (φC.continuous.comp (continuous_id.sub continuous_const)))
        ).aestronglyMeasurable
    · intro z
      filter_upwards with w
      rw [norm_mul]
      exact mul_le_mul (φC.norm_coe_le_norm w) (φC.norm_coe_le_norm (w - z))
        (norm_nonneg _) (norm_nonneg _)
    · filter_upwards with w
      exact continuous_const.mul (φC.continuous.comp (continuous_const.sub continuous_id))
  let F : C(UnitAddTorus (Fin l), ℂ) :=
    ⟨fun z ↦ ∫ w : UnitAddTorus (Fin l), φC w * φC (w - z), hF_cont⟩
  let G : C(UnitAddTorus (Fin l), ℂ) :=
    ⟨fun z ↦ F (z - p), F.continuous.comp (continuous_id.sub continuous_const)⟩
  -- `G` vanishes outside `B(p, ε)`, hence `G (γ n) = 0` for all `n > M`.
  have hG_zero : ∀ n > M, G (γ n) = 0 := by
    intro n hn
    have hge : ε ≤ dist (γ n) p := hdist_ge n hn
    change ∫ w : UnitAddTorus (Fin l), φC w * φC (w - (γ n - p)) = 0
    refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
    have htri : dist (γ n) p ≤ dist w 0 + dist (w - (γ n - p)) 0 := by
      have h1 : dist (γ n) p = dist w (w - (γ n - p)) := by simp [dist_eq_norm]
      rw [h1]
      exact (dist_triangle w 0 (w - (γ n - p))).trans (by rw [dist_comm 0])
    by_cases hw : ε / 2 ≤ dist w 0
    · have h0 : φ w = 0 := max_eq_left (by linarith)
      simp [φC, h0]
    · have hw2 : ε / 2 ≤ dist (w - (γ n - p)) 0 := by linarith
      have h0 : φ (w - (γ n - p)) = 0 := max_eq_left (by linarith)
      simp [φC, h0]
  -- Compute Fourier coefficients of `F` and `G`: `mFourierCoeff G u = mFourier (-u) p * ‖c_u‖²`.
  let c : (Fin l → ℤ) → ℂ := mFourierCoeff (φC : UnitAddTorus (Fin l) → ℂ)
  have hcoeff_F : ∀ u : Fin l → ℤ,
      mFourierCoeff (F : UnitAddTorus (Fin l) → ℂ) u = ((‖c u‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hswap : ∫ z : UnitAddTorus (Fin l),
        mFourier (-u) z • (∫ w : UnitAddTorus (Fin l), φC w * φC (w - z)) =
        ∫ w : UnitAddTorus (Fin l),
          φC w * ∫ z : UnitAddTorus (Fin l), mFourier (-u) z * φC (w - z) := by
      have h1 : ∀ z : UnitAddTorus (Fin l),
          mFourier (-u) z • (∫ w : UnitAddTorus (Fin l), φC w * φC (w - z)) =
          ∫ w : UnitAddTorus (Fin l), mFourier (-u) z * (φC w * φC (w - z)) := fun z ↦ by
        rw [smul_eq_mul, ← MeasureTheory.integral_const_mul]
      simp_rw [h1]
      have hint_prod : Integrable
          (fun zw : UnitAddTorus (Fin l) × UnitAddTorus (Fin l) ↦
            mFourier (-u) zw.1 * (φC zw.2 * φC (zw.2 - zw.1)))
          (volume.prod volume) := by
        refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
        have hc1 : Continuous (fun zw : UnitAddTorus (Fin l) × UnitAddTorus (Fin l) ↦
            mFourier (-u) zw.1) := (mFourier (-u)).continuous.comp continuous_fst
        have hc2 : Continuous (fun zw : UnitAddTorus (Fin l) × UnitAddTorus (Fin l) ↦
            φC zw.2) := φC.continuous.comp continuous_snd
        have hc3 : Continuous (fun zw : UnitAddTorus (Fin l) × UnitAddTorus (Fin l) ↦
            φC (zw.2 - zw.1)) := φC.continuous.comp (continuous_snd.sub continuous_fst)
        exact hc1.mul (hc2.mul hc3)
      rw [MeasureTheory.integral_integral_swap hint_prod]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    change ∫ z : UnitAddTorus (Fin l),
      mFourier (-u) z • (∫ w : UnitAddTorus (Fin l), φC w * φC (w - z)) = _
    rw [hswap]
    have hinner : ∀ w : UnitAddTorus (Fin l),
        ∫ z : UnitAddTorus (Fin l), mFourier (-u) z * φC (w - z) =
        mFourier (-u) w * starRingEnd ℂ (c u) := by
      intro w
      have hsub' : ∫ z : UnitAddTorus (Fin l), mFourier (-u) z * φC (w - z) =
          ∫ z' : UnitAddTorus (Fin l), mFourier (-u) (w - z') * φC z' := by
        simpa [sub_sub_cancel] using
          (integral_sub_left_torus w (fun z' ↦ mFourier (-u) (w - z') * φC z'))
      rw [hsub']
      have hfac : ∀ z' : UnitAddTorus (Fin l), mFourier (-u) (w - z') * φC z' =
          mFourier (-u) w * (mFourier u z' * φC z') := fun z' ↦ by
        rw [sub_eq_add_neg, mFourier_apply_add]
        have hneg : mFourier (-u) (-z') = mFourier u z' := by
          simp only [mFourier_neg]
          have : mFourier u (-z') = starRingEnd ℂ (mFourier u z') := by
            have hm := mFourier_apply_add u (-z') z'
            rw [neg_add_cancel] at hm
            have h0 : mFourier u 0 = 1 := by
              have hzero : (0 : UnitAddTorus (Fin l)) = fun i ↦ ((0 : ℝ) : UnitAddCircle) := rfl
              rw [hzero, TauCeti.UnitAddTorus.mFourier_coe_apply]
              simp
            rw [h0] at hm
            have hnorm := norm_mFourier_apply u z'
            have hnz : mFourier u z' ≠ 0 := by
              intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
            have hmul : mFourier u z' * starRingEnd ℂ (mFourier u z') = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
            exact mul_right_cancel₀ hnz (by rw [← hm, mul_comm, hmul])
          rw [this, starRingEnd_self_apply]
        rw [hneg, mul_assoc]
      simp_rw [hfac]
      rw [MeasureTheory.integral_const_mul]
      congr 1
      simp only [c]
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have hconj : starRingEnd ℂ (∫ z' : UnitAddTorus (Fin l), mFourier (-u) z' • φC z') =
          ∫ z' : UnitAddTorus (Fin l), starRingEnd ℂ (mFourier (-u) z' • φC z') := by
        exact (integral_conj (f := fun z' : UnitAddTorus (Fin l) ↦ mFourier (-u) z' • φC z')).symm
      rw [hconj]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
      simp only [smul_eq_mul, map_mul, mFourier_neg, starRingEnd_self_apply]
      congr 1
      simp [φC]
    simp_rw [hinner]
    have hpull : ∫ w : UnitAddTorus (Fin l), φC w * (mFourier (-u) w * starRingEnd ℂ (c u)) =
        (∫ w : UnitAddTorus (Fin l), mFourier (-u) w • φC w) * starRingEnd ℂ (c u) := by
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ by
        simp only [smul_eq_mul]; ring)
    rw [hpull, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hcoeff_G : ∀ u : Fin l → ℤ,
      mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u =
        mFourier (-u) p * ((‖c u‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hmp := measurePreserving_sub_right_torus p
    have htr := hmp.integral_comp' (f := MeasurableEquiv.subRight p)
      (g := fun z' : UnitAddTorus (Fin l) ↦ mFourier (-u) (z' + p) • F z')
    have htr' : ∫ z : UnitAddTorus (Fin l), mFourier (-u) z • F (z - p) =
        ∫ z' : UnitAddTorus (Fin l), mFourier (-u) (z' + p) • F z' := by
      have hfn : ∀ z : UnitAddTorus (Fin l), (MeasurableEquiv.subRight p) z = z - p := fun _ ↦ rfl
      simp_rw [hfn, sub_add_cancel] at htr
      exact htr
    change ∫ z : UnitAddTorus (Fin l), mFourier (-u) z • F (z - p) = _
    rw [htr']
    have hfac : ∀ z' : UnitAddTorus (Fin l), mFourier (-u) (z' + p) • F z' =
        mFourier (-u) p * (mFourier (-u) z' • F z') := fun z' ↦ by
      rw [mFourier_apply_add, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hfac]
    rw [MeasureTheory.integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      hcoeff_F u]
  -- Summability of `‖c u‖²` via Parseval on `UnitAddTorus (Fin l)`.
  have hsum_c : Summable fun u : Fin l → ℤ ↦ ‖c u‖ ^ 2 := by
    let μ : Measure (UnitAddTorus (Fin l)) := Measure.pi fun _ : Fin l ↦ AddCircle.haarAddCircle
    have hp := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin l) (φC.toLp 2 μ ℂ)
    have hvol : (volume : Measure (UnitAddTorus (Fin l))) = μ :=
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
    have hcoeff_eq : ∀ u : Fin l → ℤ, mFourierCoeff (φC.toLp 2 μ ℂ) u = c u := fun u ↦ by
      have hae : (φC.toLp 2 μ ℂ : UnitAddTorus (Fin l) → ℂ) =ᵐ[volume] φC := by
        rw [hvol]
        exact ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) φC
      simp only [c]
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      exact MeasureTheory.integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
    simp_rw [hcoeff_eq] at hp
    exact hp.summable
  have hsum_G : Summable (mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ)) := by
    refine Summable.of_norm ?_
    refine hsum_c.congr fun u ↦ ?_
    rw [hcoeff_G u, norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
  have hG_expand : ∀ z : UnitAddTorus (Fin l),
      G z = ∑' u : Fin l → ℤ, mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u * mFourier u z :=
    fun z ↦ (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_G z).tsum_eq.symm
  -- Cesàro averages along `n = M + 1 + k`: identically `0`, yet converge to a positive sum!
  let avg (N : ℕ) (u : Fin l → ℤ) : ℂ :=
    ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, mFourier u (γ (M + 1 + k))
  have hcesaro_zero : ∀ N : ℕ, 0 < N →
      (∑' u : Fin l → ℤ, mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u * avg N u) = 0 := by
    intro N _
    have hswap : (∑' u : Fin l → ℤ, mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u * avg N u) =
        ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N,
          ∑' u : Fin l → ℤ,
            mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u * mFourier u (γ (M + 1 + k)) := by
      have hsumm : ∀ k ∈ Finset.range N,
          Summable fun u : Fin l → ℤ ↦
            mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u * mFourier u (γ (M + 1 + k)) :=
        fun k _ ↦ (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_G _).summable
      rw [← Summable.tsum_finsetSum hsumm, ← tsum_mul_left]
      refine tsum_congr fun u ↦ ?_
      simp only [avg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap]
    have hinner0 : ∀ k ∈ Finset.range N,
        (∑' u : Fin l → ℤ,
          mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u * mFourier u (γ (M + 1 + k))) = 0 := by
      intro k _
      rw [← hG_expand (γ (M + 1 + k))]
      exact hG_zero (M + 1 + k) (by omega)
    rw [Finset.sum_eq_zero hinner0, mul_zero]
  -- Pointwise limit of `mFourierCoeff G u * avg N u` as `N → ∞`.
  let limTerm (u : Fin l → ℤ) : ℂ :=
    if ∃ m : ℤ, ∑ i : Fin l, (u i : ℝ) * lam i = m then ((‖c u‖ ^ 2 : ℝ) : ℂ) else 0
  have hlim_u : ∀ u : Fin l → ℤ,
      Tendsto (fun N : ℕ ↦ mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u * avg N u)
        atTop (𝓝 (limTerm u)) := by
    intro u
    let α : ℝ := ∑ i : Fin l, (u i : ℝ) * lam i
    let ζ : ℂ := Complex.exp (2 * π * Complex.I * α)
    have hγ_pow : ∀ n : ℕ, mFourier u (γ n) = ζ ^ n := fun n ↦ by
      rw [TauCeti.UnitAddTorus.mFourier_coe_apply, ← Complex.exp_nat_mul]
      congr 1
      simp only [α]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    by_cases hres : ∃ m : ℤ, α = m
    · obtain ⟨m, hm⟩ := hres
      have hζ1 : ζ = 1 := by
        simp only [ζ, hm]
        have : (2 : ℂ) * π * Complex.I * ((m : ℝ) : ℂ) = m * (2 * π * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      obtain ⟨mx, hmx⟩ := hrel u ⟨m, hm⟩
      have hp1 : mFourier (-u) p = 1 := by
        rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
        have hsum : ∑ i : Fin l, (((-u) i : ℤ) : ℂ) * (x i : ℂ) = -(mx : ℂ) := by
          have hreal : ∑ i : Fin l, (u i : ℝ) * x i = (mx : ℝ) := hmx
          have hcast := congrArg Complex.ofReal hreal
          push_cast at hcast
          calc ∑ i : Fin l, (((-u) i : ℤ) : ℂ) * (x i : ℂ)
              = -(∑ i : Fin l, (u i : ℂ) * (x i : ℂ)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ by
                  simp only [Pi.neg_apply]; push_cast; ring
            _ = -(mx : ℂ) := by rw [hcast]
        rw [hsum]
        have : (2 : ℂ) * π * Complex.I * -(mx : ℂ) = (-mx : ℤ) * (2 * π * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      have hlim_eq : limTerm u = ((‖c u‖ ^ 2 : ℝ) : ℂ) := by
        simp only [limTerm, show ∃ m : ℤ, ∑ i : Fin l, (u i : ℝ) * lam i = m from ⟨m, hm⟩,
          ↓reduceIte]
      rw [hlim_eq]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp only [avg, hγ_pow, hζ1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, inv_mul_cancel₀ hNne, hcoeff_G u, hp1, one_mul]
    · have hζne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        apply hres
        refine ⟨m, ?_⟩
        have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hEq : (α : ℂ) = (m : ℂ) := by
          apply mul_left_cancel₀ h2piI
          calc (2 * π * Complex.I : ℂ) * α = m * (2 * π * Complex.I) := hm
            _ = (2 * π * Complex.I) * m := by ring
        exact_mod_cast hEq
      have hlim_eq : limTerm u = 0 := by
        simp only [limTerm, show ¬∃ m : ℤ, ∑ i : Fin l, (u i : ℝ) * lam i = m from hres,
          ↓reduceIte]
      rw [hlim_eq]
      have havg0 : Tendsto (fun N : ℕ ↦ avg N u) atTop (𝓝 0) := by
        have hnorm_ζ : ‖ζ‖ = 1 := by
          rw [Complex.norm_exp]
          simp
        refine squeeze_zero_norm' (a := fun N : ℕ ↦ (2 / ‖ζ - 1‖) * (N : ℝ)⁻¹) ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with N hN
          have hgeom : ∑ k ∈ Finset.range N, ζ ^ (M + 1 + k) =
              ζ ^ (M + 1) * ((ζ ^ N - 1) / (ζ - 1)) := by
            have hpow : ∀ k, ζ ^ (M + 1 + k) = ζ ^ (M + 1) * ζ ^ k := fun k ↦ pow_add ζ (M + 1) k
            simp_rw [hpow, ← Finset.mul_sum]
            rw [geom_sum_eq hζne]
          simp only [avg, hγ_pow, hgeom, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            hnorm_ζ, one_pow, one_mul, norm_div]
          have hnum : ‖ζ ^ N - 1‖ ≤ 2 := by
            calc ‖ζ ^ N - 1‖ ≤ ‖ζ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_pow, hnorm_ζ, one_pow, norm_one]; norm_num
          have hden : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζne)
          have hNpos : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
          calc (N : ℝ)⁻¹ * (‖ζ ^ N - 1‖ / ‖ζ - 1‖)
              ≤ (N : ℝ)⁻¹ * (2 / ‖ζ - 1‖) := by gcongr
            _ = 2 / ‖ζ - 1‖ * (N : ℝ)⁻¹ := by ring
        · simpa using (tendsto_const_nhds (x := 2 / ‖ζ - 1‖)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u)).mul
        havg0
  have hbound : ∀ᶠ N in atTop, ∀ u : Fin l → ℤ,
      ‖mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u * avg N u‖ ≤ ‖c u‖ ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with N hN u
    rw [norm_mul, hcoeff_G u, norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have havg_le : ‖avg N u‖ ≤ 1 := by
      simp only [avg, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ k ∈ Finset.range N, mFourier u (γ (M + 1 + k))‖ ≤ N := by
        calc ‖∑ k ∈ Finset.range N, mFourier u (γ (M + 1 + k))‖
            ≤ ∑ k ∈ Finset.range N, ‖mFourier u (γ (M + 1 + k))‖ := norm_sum_le _ _
          _ = N := by simp [norm_mFourier_apply]
      calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, mFourier u (γ (M + 1 + k))‖
          ≤ (N : ℝ)⁻¹ * N := by gcongr
        _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
    exact mul_le_of_le_one_right (sq_nonneg _) havg_le
  have htsum_lim := tendsto_tsum_of_dominated_convergence hsum_c hlim_u hbound
  have htsum_zero : Tendsto
      (fun N : ℕ ↦ ∑' u : Fin l → ℤ, mFourierCoeff (G : UnitAddTorus (Fin l) → ℂ) u * avg N u)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with N hN; exact (hcesaro_zero N hN).symm)
  have hsum_eq_zero : ∑' u : Fin l → ℤ, limTerm u = 0 :=
    tendsto_nhds_unique htsum_lim htsum_zero
  -- Take real parts: `∑' u, (if res then ‖c u‖² else 0) = 0`, contradicting `‖c 0‖² > 0`!
  let rTerm (u : Fin l → ℤ) : ℝ :=
    if ∃ m : ℤ, ∑ i : Fin l, (u i : ℝ) * lam i = m then ‖c u‖ ^ 2 else 0
  have hr_sum : Summable rTerm := by
    refine Summable.of_nonneg_of_le (fun u ↦ by simp only [rTerm]; split_ifs <;> positivity)
      (fun u ↦ by simp only [rTerm]; split_ifs <;> linarith [sq_nonneg ‖c u‖]) hsum_c
  have hr_eq : (∑' u : Fin l → ℤ, rTerm u) = 0 := by
    have hre := congrArg Complex.re hsum_eq_zero
    have hcoe : (∑' u : Fin l → ℤ, limTerm u) = ((∑' u : Fin l → ℤ, rTerm u : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun u ↦ ?_
      simp only [limTerm, rTerm]
      split_ifs <;> simp
    rw [hcoe, Complex.ofReal_re, Complex.zero_re] at hre
    exact hre
  have h0_le : rTerm 0 ≤ ∑' u : Fin l → ℤ, rTerm u :=
    hr_sum.le_tsum 0 fun u _ ↦ by simp only [rTerm]; split_ifs <;> positivity
  have h0_res : ∃ m : ℤ, ∑ i : Fin l, ((0 : Fin l → ℤ) i : ℝ) * lam i = m := ⟨0, by simp⟩
  have h0_val : rTerm 0 = ‖c 0‖ ^ 2 := by simp only [rTerm, h0_res, ↓reduceIte]
  have hc0_pos : 0 < ‖c 0‖ := by
    have hc0 : c 0 = ((∫ w : UnitAddTorus (Fin l), φ w : ℝ) : ℂ) := by
      simp only [c, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
        mFourier_zero, ContinuousMap.one_apply, one_smul, φC]
      exact integral_ofReal
    have hint_pos : 0 < ∫ w : UnitAddTorus (Fin l), φ w :=
      φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (.of_compactSpace _) (fun w ↦ le_max_left _ _) (x := (0 : UnitAddTorus (Fin l)))
        (by
          simp only [φ, ContinuousMap.coe_mk, dist_self, sub_zero]
          linarith [le_max_right (0 : ℝ) (ε / 2)])
    rw [hc0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hint_pos]
    exact hint_pos
  have : 0 < rTerm 0 := by rw [h0_val]; positivity
  linarith

/-! ### Lemma 3 (`thm:kronecker-uniform-recurrence`) & Corollary 4 (`thm:kronecker-closure`) -/

/-- `X(β)` is a compact subset of `ℂ^l`. -/
theorem kroneckerSet_isCompact {l : ℕ} (β : Fin l → ℂ) : IsCompact (kroneckerSet β) := by
  have hT_compact : IsCompact { z : Fin l → ℂ | ∀ i : Fin l, z i ∈ unitCircle } := by
    have h1 : { z : Fin l → ℂ | ∀ i : Fin l, z i ∈ unitCircle } =
        Set.pi Set.univ (fun _ : Fin l ↦ unitCircle) := by
      ext z; simp
    rw [h1]
    refine isCompact_univ_pi fun _ ↦ ?_
    have huc : unitCircle = Metric.sphere (0 : ℂ) 1 := by
      ext z; simp [mem_unitCircle]
    rw [huc]
    exact isCompact_sphere (0 : ℂ) 1
  have hclosed : IsClosed (kroneckerSet β) := by
    have heq : kroneckerSet β =
        ({ z : Fin l → ℂ | ∀ i, z i ∈ unitCircle } ∩
          ⋂ k ∈ multRelSet β,
            { z : Fin l → ℂ |
              (∏ i : Fin l, if 0 ≤ k i then z i ^ (k i).toNat else 1) =
              (∏ i : Fin l, if k i < 0 then z i ^ (-k i).toNat else 1) }) := by
      ext z
      simp only [mem_kroneckerSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
        Set.subset_def, mem_multRelSet]
      refine and_congr_right fun hunit ↦ forall₂_congr fun k _ ↦ ?_
      have hnz : ∀ i : Fin l, z i ≠ 0 := fun i ↦ ne_zero_of_mem_unitCircle (hunit i)
      have hnzR : (∏ i : Fin l, if k i < 0 then z i ^ (-k i).toNat else 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
          split_ifs
          · exact pow_ne_zero _ (hnz i)
          · exact one_ne_zero
      rw [← div_eq_one_iff_eq hnzR, ← Finset.prod_div_distrib]
      refine Iff.of_eq (congrArg (· = 1) (Finset.prod_congr rfl fun i _ ↦ ?_))
      by_cases hk : 0 ≤ k i
      · have hnk : ¬k i < 0 := not_lt.mpr hk
        simp only [hk, ↓reduceIte, hnk, div_one]
        rw [← zpow_natCast, Int.toNat_of_nonneg hk]
      · have hlt : k i < 0 := lt_of_not_ge hk
        simp only [hk, ↓reduceIte, hlt, one_div]
        rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
    rw [heq]
    refine hT_compact.isClosed.inter (isClosed_biInter fun k _ ↦ ?_)
    refine isClosed_eq ?_ ?_
    · refine Finset.induction_on (Finset.univ : Finset (Fin l)) (by simpa using continuous_const)
        fun a s ha ih ↦ ?_
      simp_rw [Finset.prod_insert ha]
      refine Continuous.mul ?_ ih
      split_ifs
      · exact (continuous_apply a).pow _
      · exact continuous_const
    · refine Finset.induction_on (Finset.univ : Finset (Fin l)) (by simpa using continuous_const)
        fun a s ha ih ↦ ?_
      simp_rw [Finset.prod_insert ha]
      refine Continuous.mul ?_ ih
      split_ifs
      · exact (continuous_apply a).pow _
      · exact continuous_const
  exact hT_compact.of_isClosed_subset hclosed (fun _ hz ↦ hz.1)

/-- If a finite list `rels` generates `multRelSet β` as an additive subgroup of `ℤ^l`, then
`torusRelationsFormula l rels` represents `kroneckerSet β`. -/
theorem representsComplexSet_torusRelationsFormula_of_closure_eq {l : ℕ} {β : Fin l → ℂ}
    {rels : List (Fin l → ℤ)}
    (hsub : ∀ k ∈ rels, k ∈ multRelSet β)
    (hgen : (AddSubgroup.closure { k : Fin l → ℤ | k ∈ rels } : Set (Fin l → ℤ)) =
      multRelSet β) :
    RepresentsComplexSet (torusRelationsFormula l rels) (kroneckerSet β) := by
  intro z
  rw [realizeOR_torusRelationsFormula]
  constructor
  · rintro ⟨hunit, hrels⟩
    have hznz : ∀ i, z i ≠ 0 := fun i ↦ ne_zero_of_mem_unitCircle (hunit i)
    let Gz : AddSubgroup (Fin l → ℤ) :=
      { carrier := multRelSet z
        zero_mem' := by simp [mem_multRelSet]
        add_mem' := fun {a b} ha hb ↦ by
          change ∏ i : Fin l, z i ^ (a i + b i) = 1
          simp_rw [zpow_add₀ (hznz _), Finset.prod_mul_distrib]
          rw [ha, hb, mul_one]
        neg_mem' := fun {a} ha ↦ by
          change ∏ i : Fin l, z i ^ (-a i) = 1
          simp only [zpow_neg, Finset.prod_inv_distrib]
          rw [ha, inv_one] }
    refine ⟨hunit, fun k hk ↦ ?_⟩
    rw [← hgen] at hk
    have hle : AddSubgroup.closure { g : Fin l → ℤ | g ∈ rels } ≤ Gz :=
      (AddSubgroup.closure_le Gz).mpr fun g hg ↦ hrels g hg
    exact hle hk
  · rintro ⟨hunit, hall⟩
    exact ⟨hunit, fun k hk ↦ hall (hsub k hk)⟩

/-- `X(β)` is a semialgebraic subset of `ℂ^l` (Lemma 3, non-effective semialgebraicity). -/
theorem kroneckerSet_isSemialgebraicComplex {l : ℕ} {β : Fin l → ℂ}
    (hβ : ∀ i, β i ∈ unitCircle) : IsSemialgebraicComplex (kroneckerSet β) := by
  have hβnz : ∀ i, β i ≠ 0 := fun i ↦ ne_zero_of_mem_unitCircle (hβ i)
  let Gβ : AddSubgroup (Fin l → ℤ) :=
    { carrier := multRelSet β
      zero_mem' := by simp [mem_multRelSet]
      add_mem' := fun {a b} ha hb ↦ by
        change ∏ i : Fin l, β i ^ (a i + b i) = 1
        simp_rw [zpow_add₀ (hβnz _), Finset.prod_mul_distrib]
        rw [ha, hb, mul_one]
      neg_mem' := fun {a} ha ↦ by
        change ∏ i : Fin l, β i ^ (-a i) = 1
        simp only [zpow_neg, Finset.prod_inv_distrib]
        rw [ha, inv_one] }
  let M : Submodule ℤ (Fin l → ℤ) := Gβ.toIntSubmodule
  have hfg : M.FG := IsNoetherian.noetherian M
  obtain ⟨S, hS⟩ := hfg
  refine ⟨torusRelationsFormula l S.toList, ?_⟩
  refine representsComplexSet_torusRelationsFormula_of_closure_eq ?_ ?_
  · intro k hk
    have hkS : k ∈ (S : Set (Fin l → ℤ)) := Finset.mem_toList.mp hk
    have hkM : k ∈ M := hS ▸ Submodule.subset_span hkS
    exact hkM
  · ext k
    have hset : { g : Fin l → ℤ | g ∈ S.toList } = (S : Set (Fin l → ℤ)) := by
      ext g; simp
    simp only [SetLike.mem_coe, hset]
    change k ∈ AddSubgroup.closure (S : Set (Fin l → ℤ)) ↔ k ∈ Gβ
    have hcl_eq : AddSubgroup.closure (S : Set (Fin l → ℤ)) = M.toAddSubgroup := by
      apply le_antisymm
      · exact (AddSubgroup.closure_le M.toAddSubgroup).mpr fun g hg ↦ hS ▸ Submodule.subset_span hg
      · intro g hg
        rw [← hS] at hg
        exact Submodule.span_induction (fun a ha ↦ AddSubgroup.subset_closure ha)
          (AddSubgroup.zero_mem _) (fun _ _ _ _ h1 h2 ↦ AddSubgroup.add_mem _ h1 h2)
          (fun c _ _ h1 ↦ zsmul_mem h1 c) hg
    rw [hcl_eq]
    rfl

/-- **Lemma 3 (`thm:kronecker-uniform-recurrence`, uniform recurrence)**: For every open set
`O ⊆ ℂ^l` containing some `α ∈ X(β)`, there exist infinitely many `n : ℕ` with `β^n ∈ O`. -/
theorem kronecker_uniform_recurrence {l : ℕ} {β : Fin l → ℂ} (hβ : ∀ i, β i ∈ unitCircle)
    {O : Set (Fin l → ℂ)} (hO : IsOpen O) {α : Fin l → ℂ}
    (hαX : α ∈ kroneckerSet β) (hαO : α ∈ O) :
    { n : ℕ | (fun i : Fin l ↦ β i ^ n) ∈ O }.Infinite := by
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hO α hαO
  -- Write `β_i = exp (I * b_i)` and `α_i = exp (I * a_i)`.
  have hexp_unit : ∀ z : ℂ, z ∈ unitCircle → ∃ θ : ℝ, z = Complex.exp (Complex.I * θ) := by
    intro z hz
    refine ⟨Complex.arg z, ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    have hnorm : ‖z‖ = 1 := hz
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h1
    exact h1.symm
  choose b hb using fun i : Fin l ↦ hexp_unit (β i) (hβ i)
  choose a ha using fun i : Fin l ↦ hexp_unit (α i) (hαX.1 i)
  -- Verify the Kronecker relation hypothesis for `lam_i = b_i / (2π)` and `x_i = a_i / (2π)`.
  let lam : Fin l → ℝ := fun i ↦ b i / (2 * π)
  let x : Fin l → ℝ := fun i ↦ a i / (2 * π)
  have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
  have hrel : ∀ u : Fin l → ℤ,
      (∃ m : ℤ, ∑ i : Fin l, (u i : ℝ) * lam i = m) →
      (∃ m : ℤ, ∑ i : Fin l, (u i : ℝ) * x i = m) := by
    intro u ⟨m, hm⟩
    have hu_mem : u ∈ multRelSet β := by
      rw [mem_multRelSet]
      have hprod : ∏ i : Fin l, β i ^ u i =
          Complex.exp (Complex.I * ∑ i : Fin l, (u i : ℂ) * (b i : ℂ)) := by
        have hterm : ∀ i : Fin l, β i ^ u i = Complex.exp (Complex.I * ((u i : ℂ) * b i)) := by
          intro i
          rw [hb i, ← Complex.exp_int_mul]
          congr 1; ring
        simp_rw [hterm, ← Complex.exp_sum, Finset.mul_sum]
      rw [hprod]
      have hsum : Complex.I * ∑ i : Fin l, (u i : ℂ) * (b i : ℂ) = m * (2 * π * Complex.I) := by
        have hreal : ∑ i : Fin l, (u i : ℝ) * b i = m * (2 * π) := by
          have := congrArg (· * (2 * π)) hm
          rw [Finset.sum_mul] at this
          rw [← this]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [lam]
          field_simp [h2pi_ne]
        have hcast := congrArg Complex.ofReal hreal
        push_cast at hcast
        rw [hcast]; ring
      rw [hsum, Complex.exp_int_mul_two_pi_mul_I]
    have hα_rel : ∏ i : Fin l, α i ^ u i = 1 := hαX.2 hu_mem
    have hprod_α : ∏ i : Fin l, α i ^ u i =
        Complex.exp (Complex.I * ∑ i : Fin l, (u i : ℂ) * (a i : ℂ)) := by
      have hterm : ∀ i : Fin l, α i ^ u i = Complex.exp (Complex.I * ((u i : ℂ) * a i)) := by
        intro i
        rw [ha i, ← Complex.exp_int_mul]
        congr 1; ring
      simp_rw [hterm, ← Complex.exp_sum, Finset.mul_sum]
    rw [hprod_α, Complex.exp_eq_one_iff] at hα_rel
    obtain ⟨mx, hmx⟩ := hα_rel
    refine ⟨mx, ?_⟩
    have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hsumC : ∑ i : Fin l, (u i : ℂ) * ((a i : ℂ) / (2 * π : ℂ)) = (mx : ℂ) := by
      apply mul_left_cancel₀ h2piI
      have h1 : (2 * π * Complex.I : ℂ) * ∑ i : Fin l, (u i : ℂ) * ((a i : ℂ) / (2 * π : ℂ)) =
          Complex.I * ∑ i : Fin l, (u i : ℂ) * (a i : ℂ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h2pC : (2 * π : ℂ) ≠ 0 := by exact_mod_cast h2pi_ne
        field_simp [h2pC]
      rw [h1, hmx]; ring
    have hcast : ((∑ i : Fin l, (u i : ℝ) * x i : ℝ) : ℂ) = (mx : ℂ) := by
      simpa [x] using hsumC
    exact_mod_cast hcast
  -- Apply Theorem 2 with `ε = δ / (2 * π) > 0`.
  have hεpos : 0 < δ / (2 * π) := by positivity
  have hinf := kronecker_classical lam x hrel hεpos
  refine hinf.mono fun n hn ↦ ?_
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
  intro i
  rw [dist_eq_norm, hb i, ha i, ← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (Complex.I * b i) = Complex.I * ((n * b i : ℝ) : ℂ) := by push_cast; ring
  rw [harg]
  have hle := norm_exp_I_sub_exp_I_le (n * b i) (a i)
  have hdiv : ((n : ℝ) * b i - a i) / (2 * π) = (n : ℝ) * lam i - x i := by
    simp only [lam, x]; ring
  rw [hdiv] at hle
  have hni : distToInt ((n : ℝ) * lam i - x i) < δ / (2 * π) := hn i
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  calc ‖Complex.exp (Complex.I * ((n * b i : ℝ) : ℂ)) - Complex.exp (Complex.I * (a i : ℂ))‖
      ≤ 2 * π * distToInt ((n : ℝ) * lam i - x i) := hle
    _ < 2 * π * (δ / (2 * π)) := mul_lt_mul_of_pos_left hni h2pi_pos
    _ = δ := mul_div_cancel₀ δ h2pi_ne

/-- **Corollary 4 (`thm:kronecker-closure`)**: `X(β)` is the topological closure in `ℂ^l`
(and hence in `𝕋^l`) of `{ β^n | n ∈ ℕ }`. -/
theorem kronecker_closure {l : ℕ} {β : Fin l → ℂ} (hβ : ∀ i, β i ∈ unitCircle) :
    kroneckerSet β = closure { z : Fin l → ℂ | ∃ n : ℕ, z = fun i ↦ β i ^ n } := by
  apply Set.Subset.antisymm
  · intro α hα
    rw [mem_closure_iff]
    intro O hO hαO
    have hinf := kronecker_uniform_recurrence hβ hO hα hαO
    obtain ⟨n, hn⟩ := hinf.nonempty
    exact ⟨fun i ↦ β i ^ n, hn, ⟨n, rfl⟩⟩
  · refine closure_minimal ?_ (kroneckerSet_isCompact β).isClosed
    rintro _ ⟨n, rfl⟩
    refine ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩
    · rw [mem_unitCircle, norm_pow, mem_unitCircle.mp (hβ i), one_pow]
    · calc ∏ i : Fin l, (β i ^ n) ^ k i
          = ∏ i : Fin l, (β i ^ k i) ^ n := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        _ = (∏ i : Fin l, β i ^ k i) ^ n := Finset.prod_pow _ _ _
        _ = 1 ^ n := by rw [hk]
        _ = 1 := one_pow n

end

end Papers.arxiv_2410_13053
