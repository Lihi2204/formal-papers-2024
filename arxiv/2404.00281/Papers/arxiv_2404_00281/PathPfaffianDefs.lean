/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SkewOrthogonalPfaffian
public import Papers.arxiv_2404_00281.LGVAndOrthogonal
public import Papers.arxiv_2404_00281.PfaffianBlocks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Interval Path Generating Functions, Skew Inner Products, and Multi-Block Pfaffian Setup

Section 3.1 and Section 5 definitions and foundational lemmas for
Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path explanation for block Pfaffians and
applications into skew-orthogonal polynomials* (`arXiv:2404.00281v1`,
`stembridge_Mar29.tex`, lines 314–358, 414–424, 945–1032).
Errata (`arXiv:2404.00281v1`): line 353 prints `-\langle f_1, f_2\rangle` for
`-\langle f_2, f_1\rangle`; lines 946–970 and 1008–1028 swap `I`/`J` relative to Sections 3–4 and
lines 1004, 1039–1091, and line 1023 omits `s_l + 1 - k`.
-/

public section
open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians
open TauCeti ProbabilityTheory MeasureTheory

/-! ### 1. Discrete Order Sign, Interval Path Generating Functions, and Skew Inner Product -/
section OrdSign
variable {α : Type*} [LinearOrder α]
/-- Discrete sign comparison on a linear order: `1` if `a < b`, `-1` if `b < a`, `0` if `a = b`. -/
def ordSign (a b : α) : ℤ := if a < b then 1 else if b < a then -1 else 0
theorem ordSign_def (a b : α) : ordSign a b = if a < b then 1 else if b < a then -1 else 0 := by rfl
@[simp, grind =] theorem ordSign_self (a : α) : ordSign a a = 0 := by simp [ordSign_def]
/-- `ordSign a b = 1` whenever `a < b`. -/
theorem ordSign_of_lt {a b : α} (h : a < b) : ordSign a b = 1 := by simp [ordSign_def, h]
/-- `ordSign a b = -1` whenever `b < a`. -/
theorem ordSign_of_gt {a b : α} (h : b < a) : ordSign a b = -1 := by simp [ordSign_def, h, asymm h]
/-- Skew-symmetry `ordSign b a = -ordSign a b`. -/
theorem ordSign_swap (a b : α) : ordSign b a = -ordSign a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ordSign_of_lt h, ordSign_of_gt h]
  · simp
  · rw [ordSign_of_gt h, ordSign_of_lt h, neg_neg]
end OrdSign
/-- On `ℝ`, `(ordSign a b : ℝ) = ProbabilityTheory.realSign (b - a)`. -/
theorem ordSign_eq_realSign (a b : ℝ) : (ordSign a b : ℝ) = realSign (b - a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ordSign_of_lt h, Int.cast_one, realSign_of_pos (sub_pos.mpr h)]
  · simp
  · rw [ordSign_of_gt h, Int.cast_neg, Int.cast_one, realSign_of_neg (sub_neg.mpr h)]
private lemma sum_ordSign_mul {R : Type*} [CommRing R] {p : ℕ} (g : Fin p → Fin p → R) :
    (∑ a : Fin p, ∑ b : Fin p, (ordSign a b : R) * g a b) =
      ∑ a : Fin p, ∑ b ∈ Finset.Ioi a, (g a b - g b a) := by
  have hpt (a b : Fin p) : (ordSign a b : R) * g a b =
      (if a < b then g a b else 0) - if b < a then g a b else 0 := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [ordSign_of_lt h, h, asymm h]
    · simp
    · simp [ordSign_of_gt h, h, asymm h]
  calc (∑ a : Fin p, ∑ b : Fin p, (ordSign a b : R) * g a b)
    _ = (∑ a, ∑ b, if a < b then g a b else 0) - ∑ a, ∑ b, if b < a then g a b else 0 := by
        simp_rw [hpt, Finset.sum_sub_distrib]
    _ = (∑ a, ∑ b, if a < b then g a b else 0) - ∑ a, ∑ b, if a < b then g b a else 0 := by
        rw [Finset.sum_comm (f := fun a b : Fin p ↦ if b < a then g a b else 0)]
    _ = ∑ a : Fin p, ∑ b ∈ Finset.Ioi a, (g a b - g b a) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_sub_distrib, ← Finset.univ_inter (Finset.Ioi a),
          ← Finset.sum_ite_mem Finset.univ (Finset.Ioi a) fun b ↦ g a b - g b a]
        exact Finset.sum_congr rfl fun b _ ↦ by simp only [Finset.mem_Ioi]; split_ifs <;> ring
private lemma sum_ordSign_swap {R : Type*} [CommRing R] {p : ℕ} (f g : Fin p → R) :
    (∑ a : Fin p, ∑ b : Fin p, (ordSign a b : R) * g a * f b) =
      -∑ a : Fin p, ∑ b : Fin p, (ordSign a b : R) * f a * g b := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ordSign_swap b a]; push_cast; ring

section IntervalGF
variable {V : Type*} [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
  {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
/-- Forward 1-vertex interval generating function `Q_I(u) = ∑_a h(u, I a)`. -/
noncomputable def intervalPathGF1 {p : ℕ} (I : Fin p → V) (u : V) : R :=
  ∑ a : Fin p, totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w u (I a)
theorem intervalPathGF1_def {p : ℕ} (I : Fin p → V) (u : V) : intervalPathGF1 hD w I u =
    ∑ a : Fin p, totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w u (I a) := by rfl
/-- Forward 2-vertex interval generating function `Q_I(u₁, u₂)`. -/
noncomputable def intervalPathGF2 {p : ℕ} (I : Fin p → V) (u₁ u₂ : V) : R :=
  ∑ a : Fin p, ∑ b : Fin p, (ordSign a b : R) *
    totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w u₁ (I a) *
    totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w u₂ (I b)
theorem intervalPathGF2_def {p : ℕ} (I : Fin p → V) (u₁ u₂ : V) : intervalPathGF2 hD w I u₁ u₂ =
    ∑ a : Fin p, ∑ b : Fin p, (ordSign a b : R) *
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w u₁ (I a) *
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w u₂ (I b) := by rfl
/-- Reverse 1-vertex interval generating function `Q̃_J(v) = ∑_a h(J a, v)`. -/
noncomputable def revIntervalPathGF1 {q : ℕ} (J : Fin q → V) (v : V) : R :=
  ∑ a : Fin q, totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (J a) v
theorem revIntervalPathGF1_def {q : ℕ} (J : Fin q → V) (v : V) : revIntervalPathGF1 hD w J v =
    ∑ a : Fin q, totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (J a) v := by rfl
/-- Reverse 2-vertex interval generating function `Q̃_J(v₂, v₁)`. -/
noncomputable def revIntervalPathGF2 {q : ℕ} (J : Fin q → V) (v₂ v₁ : V) : R :=
  ∑ a : Fin q, ∑ b : Fin q, (ordSign a b : R) *
    totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (J a) v₁ *
    totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (J b) v₂
theorem revIntervalPathGF2_def {q : ℕ} (J : Fin q → V) (v₂ v₁ : V) :
    revIntervalPathGF2 hD w J v₂ v₁ = ∑ a : Fin q, ∑ b : Fin q, (ordSign a b : R) *
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (J a) v₁ *
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (J b) v₂ := by rfl
/-- Expansion of `intervalPathGF2` as a sum over `a < b` of `2 × 2` path-weight determinants. -/
theorem intervalPathGF2_eq_sum_lt_det {p : ℕ} (I : Fin p → V) (u₁ u₂ : V) :
    intervalPathGF2 hD w I u₁ u₂ = ∑ a : Fin p, ∑ b ∈ Finset.Ioi a,
      (_root_.Matrix.of fun i j : Fin 2 ↦ totalPathWeight
        (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (![u₁, u₂] i) (![I a, I b] j)).det := by
  rw [intervalPathGF2_def]; simp_rw [mul_assoc]; rw [sum_ordSign_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [_root_.Matrix.det_fin_two]; simp
/-- Expansion of `revIntervalPathGF2` as a sum over `a < b` of `2 × 2` path-weight determinants. -/
theorem revIntervalPathGF2_eq_sum_lt_det {q : ℕ} (J : Fin q → V) (v₂ v₁ : V) :
    revIntervalPathGF2 hD w J v₂ v₁ = ∑ a : Fin q, ∑ b ∈ Finset.Ioi a,
      (_root_.Matrix.of fun i j : Fin 2 ↦ totalPathWeight
        (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (![J a, J b] i) (![v₁, v₂] j)).det := by
  rw [revIntervalPathGF2_def]; simp_rw [mul_assoc]; rw [sum_ordSign_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [_root_.Matrix.det_fin_two]; simp [mul_comm]
@[simp] theorem intervalPathGF2_self {p : ℕ} (I : Fin p → V) (u : V) :
    intervalPathGF2 hD w I u u = 0 := by
  rw [intervalPathGF2_eq_sum_lt_det]; exact Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by rw [_root_.Matrix.det_fin_two]; simp [mul_comm]
/-- Characteristic-free skew-symmetry of `intervalPathGF2`. -/
theorem intervalPathGF2_swap {p : ℕ} (I : Fin p → V) (u₁ u₂ : V) :
    intervalPathGF2 hD w I u₂ u₁ = -intervalPathGF2 hD w I u₁ u₂ := sum_ordSign_swap _ _
@[simp] theorem revIntervalPathGF2_self {q : ℕ} (J : Fin q → V) (v : V) :
    revIntervalPathGF2 hD w J v v = 0 := by
  rw [revIntervalPathGF2_eq_sum_lt_det]; exact Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by rw [_root_.Matrix.det_fin_two]; simp
/-- Characteristic-free skew-symmetry of `revIntervalPathGF2`. -/
theorem revIntervalPathGF2_swap {q : ℕ} (J : Fin q → V) (v₂ v₁ : V) :
    revIntervalPathGF2 hD w J v₁ v₂ = -revIntervalPathGF2 hD w J v₂ v₁ := sum_ordSign_swap _ _
/-- Non-intersecting path-pair expansion of `intervalPathGF2` under `2 × 2` `D`-compatibility. -/
theorem intervalPathGF2_eq_sum_nonIntersecting {p : ℕ} {I : Fin p → V} {u₁ u₂ : V}
    (hcomp : ∀ a b : Fin p, a < b → Digraph.IsDCompatible D ![u₁, u₂] ![I a, I b]) :
    intervalPathGF2 hD w I u₁ u₂ = ∑ a : Fin p, ∑ b ∈ Finset.Ioi a,
      ∑ P ∈ nonIntersectingFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) ![u₁, u₂] ![I a, I b] 1,
        pathTupleWeight w P := by
  rw [intervalPathGF2_eq_sum_lt_det]; exact Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b hb ↦
      Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_of_isDCompatible hD w
        (hcomp a b (Finset.mem_Ioi.mp hb))
/-- Non-intersecting path-pair expansion of `revIntervalPathGF2` under `2 × 2` `D`-compatibility. -/
theorem revIntervalPathGF2_eq_sum_nonIntersecting {q : ℕ} {J : Fin q → V} {v₂ v₁ : V}
    (hcomp : ∀ a b : Fin q, a < b → Digraph.IsDCompatible D ![J a, J b] ![v₁, v₂]) :
    revIntervalPathGF2 hD w J v₂ v₁ = ∑ a : Fin q, ∑ b ∈ Finset.Ioi a,
      ∑ P ∈ nonIntersectingFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) ![J a, J b] ![v₁, v₂] 1,
        pathTupleWeight w P := by
  rw [revIntervalPathGF2_eq_sum_lt_det]; exact Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b hb ↦
      Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_of_isDCompatible hD w
        (hcomp a b (Finset.mem_Ioi.mp hb))
end IntervalGF
/-- Continuous weighted skew-symmetric inner product. -/
noncomputable def skewInner (w f₁ f₂ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, ∫ y : ℝ, f₁ x * f₂ y * realSign (y - x) * w x * w y
theorem skewInner_def (w f₁ f₂ : ℝ → ℝ) : skewInner w f₁ f₂ =
    ∫ x : ℝ, ∫ y : ℝ, f₁ x * f₂ y * realSign (y - x) * w x * w y := by rfl
/-- Skew-symmetry `skewInner w f₁ f₂ = -skewInner w f₂ f₁` for `w`-integrable `f₁, f₂`. -/
theorem skewInner_swap {w f₁ f₂ : ℝ → ℝ} (hf₁ : Integrable fun x : ℝ ↦ f₁ x * w x)
    (hf₂ : Integrable fun y : ℝ ↦ f₂ y * w y) : skewInner w f₁ f₂ = -skewInner w f₂ f₁ := by
  have hint : Integrable (fun p : ℝ × ℝ ↦ f₂ p.1 * f₁ p.2 * realSign (p.2 - p.1) * w p.1 * w p.2)
      (volume.prod volume) := by
    have hprod := hf₂.mul_prod hf₁
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ realSign (p.2 - p.1) * ((f₂ p.1 * w p.1) * (f₁ p.2 * w p.2)))
        (volume.prod volume) :=
      ((measurable_realSign.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable).mul
        hprod.aestronglyMeasurable
    refine (Integrable.mono hprod hmeas (Filter.Eventually.of_forall fun p ↦ ?_)).congr
      (Filter.Eventually.of_forall fun p ↦ by dsimp; ring)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (by positivity) (abs_realSign_le_one _)
  rw [skewInner_def, skewInner_def, integral_integral_swap (f := fun x y ↦
    f₂ x * f₁ y * realSign (y - x) * w x * w y) hint, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
  rw [show realSign (x - y) = -realSign (y - x) by rw [← neg_sub y x, realSign_neg]]; ring
/-- Alternating property `skewInner w f f = 0` for `w`-integrable `f`. -/
theorem skewInner_self {w f : ℝ → ℝ} (hf : Integrable fun x : ℝ ↦ f x * w x) :
    skewInner w f f = 0 := by linarith [skewInner_swap hf hf]
/-- With unit weight `w = 1`, `skewInner` equals `2 * ProbabilityTheory.skewGram Set.univ`. -/
theorem skewInner_eq_two_mul_skewGram {N : ℕ} (f : Fin N → ℝ → ℝ) (i j : Fin N) :
    skewInner (fun _ ↦ 1) (f i) (f j) = 2 * skewGram Set.univ f i j := by
  rw [skewInner_def, skewGram_def]; simp_rw [setIntegral_univ]
  rw [← mul_assoc]; norm_num; congr 1; ext x; congr 1; ext y; ring
/-- Real-coordinate discrete skew-inner-product form of `intervalPathGF2`. -/
theorem intervalPathGF2_eq_discreteSkewInner {V : Type*} [Finite V] {D : _root_.Digraph V}
    (hD : D.IsAcyclic) (w : ∀ x y, D.AdjHom x y → ℝ) {p : ℕ} (I : Fin p → V) (pos : V → ℝ)
    (hI : StrictMono (pos ∘ I)) (u₁ u₂ : V) : intervalPathGF2 hD w I u₁ u₂ = ∑ a : Fin p,
      ∑ b : Fin p, totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w u₁ (I a) *
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w u₂ (I b) *
        realSign (pos (I b) - pos (I a)) := by
  rw [intervalPathGF2_def]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hmono : ordSign (pos (I a)) (pos (I b)) = ordSign a b := by
    simp only [ordSign_def, show ∀ x y, pos (I x) < pos (I y) ↔ x < y from fun _ _ ↦ hI.lt_iff_lt]
  rw [← ordSign_eq_realSign (pos (I a)) (pos (I b)), hmono]; ring

/-! ### 2. Multi-Block Interleavings and Index Bijections -/

/-- Interleaving order `τ` of `m` left and `n` right blocks (`Fin m ⊕ Fin n ≃ Fin (m + n)`). -/
structure BlockOrder (m n : ℕ) where
  /-- Bijection assigning each block its position in `Fin (m + n)`. -/
  toEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)
  /-- Relative order of left blocks is preserved. -/
  left_strictMono : StrictMono fun k : Fin m ↦ toEquiv (Sum.inl k)
  /-- Relative order of right blocks is preserved. -/
  right_strictMono : StrictMono fun l : Fin n ↦ toEquiv (Sum.inr l)
@[ext] theorem BlockOrder.ext {m n : ℕ} {τ₁ τ₂ : BlockOrder m n}
    (h : ∀ x, τ₁.toEquiv x = τ₂.toEquiv x) : τ₁ = τ₂ := by
  cases τ₁; cases τ₂; congr; exact Equiv.ext h
section BlockOrderPos
variable {m n : ℕ} (τ : BlockOrder m n)
/-- Position map of `τ : BlockOrder m n` into `Fin (m + n)`. -/
def BlockOrder.pos : Fin m ⊕ Fin n → Fin (m + n) := τ.toEquiv
theorem BlockOrder.pos_def (x : Fin m ⊕ Fin n) : τ.pos x = τ.toEquiv x := by rfl
/-- Injectivity of `BlockOrder.pos`. -/
theorem BlockOrder.pos_injective : Function.Injective τ.pos := τ.toEquiv.injective
@[simp] theorem BlockOrder.pos_inl_lt_iff {k₁ k₂ : Fin m} :
    τ.pos (.inl k₁) < τ.pos (.inl k₂) ↔ k₁ < k₂ := τ.left_strictMono.lt_iff_lt
@[simp] theorem BlockOrder.pos_inr_lt_iff {l₁ l₂ : Fin n} :
    τ.pos (.inr l₁) < τ.pos (.inr l₂) ↔ l₁ < l₂ := τ.right_strictMono.lt_iff_lt
end BlockOrderPos
/-- Concatenation block order placing all `m` left blocks before all `n` right blocks. -/
def BlockOrder.inlFirst (m n : ℕ) : BlockOrder m n where
  toEquiv := finSumFinEquiv
  left_strictMono _ _ h := by rw [Fin.lt_def]; simpa using h
  right_strictMono _ _ h := by rw [Fin.lt_def]; simpa using h
@[simp] theorem BlockOrder.inlFirst_pos_inl {m n : ℕ} (k : Fin m) :
    (BlockOrder.inlFirst m n).pos (.inl k) = Fin.castAdd n k := finSumFinEquiv_apply_left k
@[simp] theorem BlockOrder.inlFirst_pos_inr {m n : ℕ} (l : Fin n) :
    (BlockOrder.inlFirst m n).pos (.inr l) = Fin.natAdd m l := finSumFinEquiv_apply_right l
/-- Two-block interleaving `J ⊕ u` / `v ⊕ I` placing `Sum.inr 0` at `0` and `Sum.inl 0` at `1`. -/
def BlockOrder.twoBlock : BlockOrder 1 1 where
  toEquiv := (Equiv.sumComm (Fin 1) (Fin 1)).trans finSumFinEquiv
  left_strictMono a b h := (h.ne (Subsingleton.elim a b)).elim
  right_strictMono a b h := (h.ne (Subsingleton.elim a b)).elim
@[simp] theorem BlockOrder.twoBlock_pos_inr : BlockOrder.twoBlock.pos (.inr 0) = 0 := by rfl
@[simp] theorem BlockOrder.twoBlock_pos_inl : BlockOrder.twoBlock.pos (.inl 0) = 1 := by rfl
/-- Dependent index type `Σ k : Fin m, Fin (r k)` for source vertices `u_k^{(i)}`. -/
abbrev SrcIdx {m : ℕ} (r : Fin m → ℕ) : Type := Σ k : Fin m, Fin (r k)
/-- Dependent index type `Σ l : Fin n, Fin (s l)` for target vertices `v_l^{(j)}`. -/
abbrev TgtIdx {n : ℕ} (s : Fin n → ℕ) : Type := Σ l : Fin n, Fin (s l)
/-- Dependent index type `Σ k : Fin m, Fin (p k)` for target interval vertices `I_k^{(a)}`. -/
abbrev IIdx {m : ℕ} (p : Fin m → ℕ) : Type := Σ k : Fin m, Fin (p k)
/-- Dependent index type `Σ l : Fin n, Fin (q l)` for source interval vertices `J_l^{(b)}`. -/
abbrev JIdx {n : ℕ} (q : Fin n → ℕ) : Type := Σ l : Fin n, Fin (q l)
/-- Canonical lexicographic bijection `SrcIdx r ≃ Fin (∑ k, r k)`. -/
def srcIdxEquivFin {m : ℕ} (r : Fin m → ℕ) : SrcIdx r ≃ Fin (∑ k, r k) := finSigmaFinEquiv
theorem srcIdxEquivFin_def {m : ℕ} (r : Fin m → ℕ) : srcIdxEquivFin r = finSigmaFinEquiv := by rfl
@[simp, grind =] theorem val_srcIdxEquivFin {m : ℕ} (r : Fin m → ℕ) (a : SrcIdx r) :
    (srcIdxEquivFin r a : ℕ) = ∑ i : Fin a.1, r (Fin.castLE a.1.isLt.le i) + a.2.val :=
  finSigmaFinEquiv_apply a
private lemma sum_castLE_eq_sum_Iio {m : ℕ} (r : Fin m → ℕ) (k : Fin m) :
    (∑ i : Fin k, r (Fin.castLE k.isLt.le i)) = ∑ x ∈ Finset.Iio k, r x := by
  refine Finset.sum_nbij (Fin.castLE k.isLt.le) (fun i _ ↦ Finset.mem_Iio.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.castLE_injective k.isLt.le h) (fun x hx ↦ ?_) fun _ _ ↦ rfl
  exact ⟨⟨x.1, show x < k by simpa using hx⟩, by simp, Fin.ext rfl⟩
/-- `srcIdxEquivFin` preserves and reflects strict lexicographic order. -/
theorem srcIdxEquivFin_lt_iff {m : ℕ} (r : Fin m → ℕ) {a b : SrcIdx r} :
    srcIdxEquivFin r a < srcIdxEquivFin r b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.val < b.2.val) := by
  have hlt_imp : ∀ {x y : SrcIdx r}, x.1 < y.1 → srcIdxEquivFin r x < srcIdxEquivFin r y := by
    intro x y hxy; rw [Fin.lt_def, val_srcIdxEquivFin, val_srcIdxEquivFin, sum_castLE_eq_sum_Iio,
      sum_castLE_eq_sum_Iio]
    have hsub : Insert.insert x.1 (Finset.Iio x.1) ⊆ Finset.Iio y.1 := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ Finset.mem_Iio.mpr hxy)
        fun hz' ↦ Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hz').trans hxy)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ Nat.zero_le (r z)
    rw [Finset.sum_insert (by simp)] at hle; have := x.2.isLt; omega
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · simp [hlt, hlt_imp hlt]
  · rcases a with ⟨k, i₁⟩; rcases b with ⟨k₂, i₂⟩; dsimp only at heq; subst heq
    rw [Fin.lt_def, val_srcIdxEquivFin, val_srcIdxEquivFin]; simp
  · exact ⟨fun hab ↦ (lt_asymm hab (hlt_imp hgt)).elim,
      fun h ↦ h.elim (fun h1 ↦ (lt_asymm h1 hgt).elim) fun h2 ↦ (hgt.ne' h2.1).elim⟩
/-- Reverse-lexicographic bijection `TgtIdx s ≃ Fin (∑ l, s l)`. -/
def tgtIdxRevEquivFin {n : ℕ} (s : Fin n → ℕ) : TgtIdx s ≃ Fin (∑ l, s l) :=
  (srcIdxEquivFin s).trans Fin.revPerm
theorem tgtIdxRevEquivFin_def {n : ℕ} (s : Fin n → ℕ) :
    tgtIdxRevEquivFin s = (srcIdxEquivFin s).trans Fin.revPerm := by rfl
@[simp, grind =] theorem tgtIdxRevEquivFin_apply {n : ℕ} (s : Fin n → ℕ) (c : TgtIdx s) :
    tgtIdxRevEquivFin s c = (srcIdxEquivFin s c).rev := by rfl
/-- `tgtIdxRevEquivFin` orders `TgtIdx s` in strict reverse-lexicographic order. -/
theorem tgtIdxRevEquivFin_lt_iff {n : ℕ} (s : Fin n → ℕ) {c d : TgtIdx s} :
    tgtIdxRevEquivFin s c < tgtIdxRevEquivFin s d ↔
      d.1 < c.1 ∨ (c.1 = d.1 ∧ d.2.val < c.2.val) := by
  rw [tgtIdxRevEquivFin_apply, tgtIdxRevEquivFin_apply, Fin.rev_lt_rev, srcIdxEquivFin_lt_iff,
    eq_comm (a := d.1)]
section PfaffianIdx
variable {m n : ℕ} (r : Fin m → ℕ) (s : Fin n → ℕ) {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M)
/-- Combined `2M`-vertex indexing equivalence `SrcIdx r ⊕ TgtIdx s ≃ Fin (2 * M)`. -/
def pfaffianIdxEquiv : SrcIdx r ⊕ TgtIdx s ≃ Fin (2 * M) :=
  (((srcIdxEquivFin r).sumCongr (tgtIdxRevEquivFin s)).trans finSumFinEquiv).trans (finCongr heven)
theorem pfaffianIdxEquiv_def : pfaffianIdxEquiv r s heven =
    (((srcIdxEquivFin r).sumCongr (tgtIdxRevEquivFin s)).trans finSumFinEquiv).trans
      (finCongr heven) := by rfl
@[simp, grind =] theorem val_pfaffianIdxEquiv_inl (a : SrcIdx r) :
    (pfaffianIdxEquiv r s heven (.inl a) : ℕ) = (srcIdxEquivFin r a : ℕ) := by
  simp [pfaffianIdxEquiv_def]
@[simp, grind =] theorem val_pfaffianIdxEquiv_inr (c : TgtIdx s) :
    (pfaffianIdxEquiv r s heven (.inr c) : ℕ) = (∑ k, r k) + (tgtIdxRevEquivFin s c : ℕ) := by
  simp [pfaffianIdxEquiv_def]
/-- Every `Sum.inl a` precedes every `Sum.inr c` under `pfaffianIdxEquiv`. -/
theorem pfaffianIdxEquiv_inl_lt_inr (a : SrcIdx r) (c : TgtIdx s) :
    pfaffianIdxEquiv r s heven (.inl a) < pfaffianIdxEquiv r s heven (.inr c) := by
  rw [Fin.lt_def, val_pfaffianIdxEquiv_inl, val_pfaffianIdxEquiv_inr]
  exact lt_of_lt_of_le (srcIdxEquivFin r a).isLt (Nat.le_add_right _ _)
@[simp] theorem not_pfaffianIdxEquiv_inr_lt_inl (c : TgtIdx s) (a : SrcIdx r) :
    ¬ pfaffianIdxEquiv r s heven (.inr c) < pfaffianIdxEquiv r s heven (.inl a) :=
  not_lt_of_gt (pfaffianIdxEquiv_inl_lt_inr r s heven a c)
@[simp] theorem pfaffianIdxEquiv_inl_lt_inl_iff {a b : SrcIdx r} :
    pfaffianIdxEquiv r s heven (.inl a) < pfaffianIdxEquiv r s heven (.inl b) ↔
      a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.val < b.2.val) := by
  rw [Fin.lt_def, val_pfaffianIdxEquiv_inl, val_pfaffianIdxEquiv_inl, ← Fin.lt_def,
    srcIdxEquivFin_lt_iff]
@[simp] theorem pfaffianIdxEquiv_inr_lt_inr_iff {c d : TgtIdx s} :
    pfaffianIdxEquiv r s heven (.inr c) < pfaffianIdxEquiv r s heven (.inr d) ↔
      d.1 < c.1 ∨ (c.1 = d.1 ∧ d.2.val < c.2.val) := by
  rw [Fin.lt_def, val_pfaffianIdxEquiv_inr, val_pfaffianIdxEquiv_inr, add_lt_add_iff_left,
    ← Fin.lt_def, tgtIdxRevEquivFin_lt_iff]
end PfaffianIdx

/-! ### 3. Interleaved Orders `T_τ` / `T̂_τ`, `D`-Compatibility, and `D`-Separation -/

section CompatibilityAndSeparation
variable {V : Type*} {m n : ℕ} {r p : Fin m → ℕ} {s q : Fin n → ℕ}
/-- Strict order on `SrcIdx r ⊕ JIdx q` induced by `τ : BlockOrder m n` (`T_τ(u; J)`). -/
def srcBlockLt (τ : BlockOrder m n) (x x' : SrcIdx r ⊕ JIdx q) : Prop :=
  τ.pos (Sum.map Sigma.fst Sigma.fst x) < τ.pos (Sum.map Sigma.fst Sigma.fst x') ∨ match x, x' with
    | .inl a, .inl a' => a.1 = a'.1 ∧ a.2.val < a'.2.val
    | .inr d, .inr d' => d.1 = d'.1 ∧ d.2.val < d'.2.val
    | _, _ => False
theorem srcBlockLt_def (τ : BlockOrder m n) (x x' : SrcIdx r ⊕ JIdx q) : srcBlockLt τ x x' =
    (τ.pos (Sum.map Sigma.fst Sigma.fst x) < τ.pos (Sum.map Sigma.fst Sigma.fst x') ∨
      match x, x' with
      | .inl a, .inl a' => a.1 = a'.1 ∧ a.2.val < a'.2.val
      | .inr d, .inr d' => d.1 = d'.1 ∧ d.2.val < d'.2.val
      | _, _ => False) := by rfl
@[simp, grind =] theorem srcBlockLt_inl_inl (τ : BlockOrder m n) (a a' : SrcIdx r) :
    srcBlockLt (q := q) τ (.inl a) (.inl a') ↔ a.1 < a'.1 ∨ (a.1 = a'.1 ∧ a.2.val < a'.2.val) := by
  simp [srcBlockLt_def]
@[simp, grind =] theorem srcBlockLt_inr_inr (τ : BlockOrder m n) (d d' : JIdx q) :
    srcBlockLt (r := r) τ (.inr d) (.inr d') ↔ d.1 < d'.1 ∨ (d.1 = d'.1 ∧ d.2.val < d'.2.val) := by
  simp [srcBlockLt_def]
@[simp, grind =] theorem srcBlockLt_inl_inr (τ : BlockOrder m n) (a : SrcIdx r) (d : JIdx q) :
    srcBlockLt τ (.inl a) (.inr d) ↔ τ.pos (.inl a.1) < τ.pos (.inr d.1) := by simp [srcBlockLt_def]
@[simp, grind =] theorem srcBlockLt_inr_inl (τ : BlockOrder m n) (d : JIdx q) (a : SrcIdx r) :
    srcBlockLt τ (.inr d) (.inl a) ↔ τ.pos (.inr d.1) < τ.pos (.inl a.1) := by simp [srcBlockLt_def]
/-- Irreflexivity of `srcBlockLt`. -/
theorem srcBlockLt_irrefl (τ : BlockOrder m n) (x : SrcIdx r ⊕ JIdx q) : ¬ srcBlockLt τ x x := by
  rcases x with a | d <;> simp
/-- Strict order on `IIdx p ⊕ TgtIdx s` induced by `τ : BlockOrder m n` (`T̂_τ(I; v)`). -/
abbrev tgtBlockLt (τ : BlockOrder m n) (y y' : IIdx p ⊕ TgtIdx s) : Prop := srcBlockLt τ y y'
section SrcVertex
variable (u : ∀ k, Fin (r k) → V) (J : ∀ l, Fin (q l) → V)
/-- Vertex evaluation map for `T_τ(u_1, …, u_m; J_1, …, J_n)`. -/
def srcVertex : SrcIdx r ⊕ JIdx q → V := Sum.elim (fun a ↦ u a.1 a.2) fun d ↦ J d.1 d.2
theorem srcVertex_def (x : SrcIdx r ⊕ JIdx q) :
    srcVertex u J x = Sum.elim (fun a ↦ u a.1 a.2) (fun d ↦ J d.1 d.2) x := by rfl
@[simp, grind =] theorem srcVertex_inl (a : SrcIdx r) : srcVertex u J (.inl a) = u a.1 a.2 := by rfl
@[simp, grind =] theorem srcVertex_inr (d : JIdx q) : srcVertex u J (.inr d) = J d.1 d.2 := by rfl
end SrcVertex
section TgtVertex
variable (I : ∀ k, Fin (p k) → V) (v : ∀ l, Fin (s l) → V)
/-- Vertex evaluation map for `T̂_τ(I_1, …, I_m; v_1, …, v_n)`. -/
def tgtVertex : IIdx p ⊕ TgtIdx s → V := Sum.elim (fun b ↦ I b.1 b.2) fun c ↦ v c.1 c.2
theorem tgtVertex_def (y : IIdx p ⊕ TgtIdx s) :
    tgtVertex I v y = Sum.elim (fun b ↦ I b.1 b.2) (fun c ↦ v c.1 c.2) y := by rfl
@[simp, grind =] theorem tgtVertex_inl (b : IIdx p) : tgtVertex I v (.inl b) = I b.1 b.2 := by rfl
@[simp, grind =] theorem tgtVertex_inr (c : TgtIdx s) : tgtVertex I v (.inr c) = v c.1 c.2 := by rfl
end TgtVertex
/-- Multi-block `D`-compatibility of `T_τ(u; J)` and `T̂_τ(I; v)`. -/
def IsBlockDCompatible (D : _root_.Digraph V) (τ : BlockOrder m n)
    (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
    (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V) : Prop :=
  ∀ ⦃x x' : SrcIdx r ⊕ JIdx q⦄ ⦃y y' : IIdx p ⊕ TgtIdx s⦄,
    srcBlockLt τ x x' → tgtBlockLt τ y' y →
      ∀ (P : ArrowWalk D.AdjHom (srcVertex u J x) (tgtVertex I v y))
        (Q : ArrowWalk D.AdjHom (srcVertex u J x') (tgtVertex I v y')), ¬ AreVertexDisjoint P Q
section BlockCompatProps
variable {D : _root_.Digraph V} {τ : BlockOrder m n} {u : ∀ k, Fin (r k) → V}
  {v : ∀ l, Fin (s l) → V} {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V}
@[simp, grind =] theorem isBlockDCompatible_iff : IsBlockDCompatible D τ u v I J ↔
    ∀ ⦃x x' : SrcIdx r ⊕ JIdx q⦄ ⦃y y' : IIdx p ⊕ TgtIdx s⦄,
      srcBlockLt τ x x' → tgtBlockLt τ y' y →
        ∀ (P : ArrowWalk D.AdjHom (srcVertex u J x) (tgtVertex I v y))
          (Q : ArrowWalk D.AdjHom (srcVertex u J x') (tgtVertex I v y')),
          ¬ AreVertexDisjoint P Q := by rfl
/-- `IsBlockDCompatible` gives `2 × 2` `D`-compatibility on `(u k i, u k i')`, `(I k a, I k b)`. -/
theorem IsBlockDCompatible.u_I (hcomp : IsBlockDCompatible D τ u v I J) (k : Fin m)
    {i i' : Fin (r k)} (hii' : i < i') {a b : Fin (p k)} (hab : a < b) :
    Digraph.IsDCompatible D ![u k i, u k i'] ![I k a, I k b] := by
  intro α α' β β' hα hβ P Q; fin_cases α <;> fin_cases α' <;> fin_cases β <;> fin_cases β'
  all_goals try exact absurd hα (by decide)
  all_goals try exact absurd hβ (by decide)
  exact hcomp (x := .inl ⟨k, i⟩) (x' := .inl ⟨k, i'⟩) (y := .inl ⟨k, b⟩) (y' := .inl ⟨k, a⟩)
    (by simp [hii']) (by simp [hab]) P Q
/-- `IsBlockDCompatible` gives `2 × 2` `D`-compatibility on `(J l a, J l b)`, `(v l j, v l j')`. -/
theorem IsBlockDCompatible.J_v (hcomp : IsBlockDCompatible D τ u v I J) (l : Fin n)
    {a b : Fin (q l)} (hab : a < b) {j j' : Fin (s l)} (hjj' : j < j') :
    Digraph.IsDCompatible D ![J l a, J l b] ![v l j, v l j'] := by
  intro α α' β β' hα hβ P Q; fin_cases α <;> fin_cases α' <;> fin_cases β <;> fin_cases β'
  all_goals try exact absurd hα (by decide)
  all_goals try exact absurd hβ (by decide)
  exact hcomp (x := .inr ⟨l, a⟩) (x' := .inr ⟨l, b⟩) (y := .inr ⟨l, j'⟩) (y' := .inr ⟨l, j⟩)
    (by simp [hab]) (by simp [hjj']) P Q
/-- `IsBlockDCompatible` implies lexicographic `D`-compatibility between `u` and `v`. -/
theorem IsBlockDCompatible.u_v (hcomp : IsBlockDCompatible D τ u v I J) {a a' : SrcIdx r}
    {c c' : TgtIdx s} (ha : srcIdxEquivFin r a < srcIdxEquivFin r a')
    (hc : srcIdxEquivFin s c' < srcIdxEquivFin s c) (P : ArrowWalk D.AdjHom (u a.1 a.2) (v c.1 c.2))
    (Q : ArrowWalk D.AdjHom (u a'.1 a'.2) (v c'.1 c'.2)) : ¬ AreVertexDisjoint P Q :=
  hcomp (x := .inl a) (x' := .inl a') (y := .inr c) (y' := .inr c')
    ((srcBlockLt_inl_inl τ a a').mpr ((srcIdxEquivFin_lt_iff r).mp ha))
    ((srcBlockLt_inr_inr τ c' c).mpr ((srcIdxEquivFin_lt_iff s).mp hc)) P Q
end BlockCompatProps
/-- Multi-block `D`-separation of `(u, I)` and `(J, v)` (Def 5.4). -/
def IsBlockDSeparated (D : _root_.Digraph V) (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
    (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V) : Prop :=
  (∀ k k', k ≠ k' → ∀ i a i' y (P : ArrowWalk D.AdjHom (u k i) (I k a))
      (Q : ArrowWalk D.AdjHom (u k' i') (tgtVertex I v y)), AreVertexDisjoint P Q) ∧
  (∀ l l', l ≠ l' → ∀ b j j' x (P : ArrowWalk D.AdjHom (J l b) (v l j))
      (Q : ArrowWalk D.AdjHom (srcVertex u J x) (v l' j')), AreVertexDisjoint P Q) ∧
  (∀ k i a l b j (P : ArrowWalk D.AdjHom (u k i) (I k a))
      (Q : ArrowWalk D.AdjHom (J l b) (v l j)), AreVertexDisjoint P Q)
/-- Definitional characterization of `IsBlockDSeparated`. -/
theorem isBlockDSeparated_iff {D : _root_.Digraph V} {u : ∀ k, Fin (r k) → V}
    {v : ∀ l, Fin (s l) → V} {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V} :
    IsBlockDSeparated D u v I J ↔
      (∀ k k', k ≠ k' → ∀ i a i' y (P : ArrowWalk D.AdjHom (u k i) (I k a))
          (Q : ArrowWalk D.AdjHom (u k' i') (tgtVertex I v y)), AreVertexDisjoint P Q) ∧
      (∀ l l', l ≠ l' → ∀ b j j' x (P : ArrowWalk D.AdjHom (J l b) (v l j))
          (Q : ArrowWalk D.AdjHom (srcVertex u J x) (v l' j')), AreVertexDisjoint P Q) ∧
      (∀ k i a l b j (P : ArrowWalk D.AdjHom (u k i) (I k a))
          (Q : ArrowWalk D.AdjHom (J l b) (v l j)), AreVertexDisjoint P Q) := by rfl
end CompatibilityAndSeparation

/-! ### 4. Block Pfaffian Matrix, Path Families, and Continuous 1-Factors -/

section BlockMatrix
variable {V : Type*} [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
  {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
  {m n : ℕ} {r p : Fin m → ℕ} {s q : Fin n → ℕ}
  (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
  (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V)
private noncomputable def blockPfaffianEntry : (SrcIdx r ⊕ TgtIdx s) → (SrcIdx r ⊕ TgtIdx s) → R
  | .inl ⟨k₁, i₁⟩, .inl ⟨k₂, i₂⟩ =>
      if h : k₁ = k₂ then intervalPathGF2 hD w (I k₁) (u k₁ i₁) (u k₁ (h ▸ i₂)) else 0
  | .inl ⟨k, i⟩, .inr ⟨l, j⟩ =>
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u k i) (v l j)
  | .inr ⟨l, j⟩, .inl ⟨k, i⟩ =>
      -totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u k i) (v l j)
  | .inr ⟨l₁, j₁⟩, .inr ⟨l₂, j₂⟩ =>
      if h : l₁ = l₂ then revIntervalPathGF2 hD w (J l₁) (v l₁ j₁) (v l₁ (h ▸ j₂)) else 0
variable {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M)
/-- Alternating `2M × 2M` multi-block Pfaffian matrix `[[Q, H], [-Hᵀ, Q̃]]`,
evaluated on `pfaffianIdxEquiv` via `@[simp]` `_inl_inl`/`_inl_inr`/`_inr_inl`/`_inr_inr`. -/
noncomputable def blockPfaffianMatrix : _root_.Matrix (Fin (2 * M)) (Fin (2 * M)) R :=
  _root_.Matrix.of fun x y ↦ blockPfaffianEntry hD w u v I J
    ((pfaffianIdxEquiv r s heven).symm x) ((pfaffianIdxEquiv r s heven).symm y)
@[simp, grind =] theorem blockPfaffianMatrix_inl_inl (a₁ a₂ : SrcIdx r) :
    blockPfaffianMatrix hD w u v I J heven
        (pfaffianIdxEquiv r s heven (.inl a₁)) (pfaffianIdxEquiv r s heven (.inl a₂)) =
      if h : a₁.1 = a₂.1 then intervalPathGF2 hD w (I a₁.1) (u a₁.1 a₁.2) (u a₁.1 (h ▸ a₂.2))
      else 0 := by rcases a₁; rcases a₂; simp [blockPfaffianMatrix, blockPfaffianEntry]
@[simp, grind =] theorem blockPfaffianMatrix_inl_inr (a : SrcIdx r) (c : TgtIdx s) :
    blockPfaffianMatrix hD w u v I J heven
        (pfaffianIdxEquiv r s heven (.inl a)) (pfaffianIdxEquiv r s heven (.inr c)) =
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u a.1 a.2) (v c.1 c.2) := by
  rcases a; rcases c; simp [blockPfaffianMatrix, blockPfaffianEntry]
@[simp, grind =] theorem blockPfaffianMatrix_inr_inl (c : TgtIdx s) (a : SrcIdx r) :
    blockPfaffianMatrix hD w u v I J heven
        (pfaffianIdxEquiv r s heven (.inr c)) (pfaffianIdxEquiv r s heven (.inl a)) =
      -totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u a.1 a.2) (v c.1 c.2) := by
  rcases a; rcases c; simp [blockPfaffianMatrix, blockPfaffianEntry]
@[simp, grind =] theorem blockPfaffianMatrix_inr_inr (c₁ c₂ : TgtIdx s) :
    blockPfaffianMatrix hD w u v I J heven
        (pfaffianIdxEquiv r s heven (.inr c₁)) (pfaffianIdxEquiv r s heven (.inr c₂)) =
      if h : c₁.1 = c₂.1 then revIntervalPathGF2 hD w (J c₁.1) (v c₁.1 c₁.2) (v c₁.1 (h ▸ c₂.2))
      else 0 := by rcases c₁; rcases c₂; simp [blockPfaffianMatrix, blockPfaffianEntry]
/-- Characteristic-free alternating property of `blockPfaffianMatrix`. -/
theorem isAlternating_blockPfaffianMatrix :
    (blockPfaffianMatrix hD w u v I J heven).IsAlternating := by
  rw [_root_.Matrix.isAlternating_iff]; refine ⟨_root_.Matrix.ext fun x y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (pfaffianIdxEquiv r s heven).surjective x
    obtain ⟨b, rfl⟩ := (pfaffianIdxEquiv r s heven).surjective y
    simp only [_root_.Matrix.transpose_apply, _root_.Matrix.neg_apply]
    rcases a with ⟨k₁, i₁⟩ | ⟨l₁, j₁⟩ <;> rcases b with ⟨k₂, i₂⟩ | ⟨l₂, j₂⟩
    · by_cases h : k₂ = k₁
      · subst h; simpa using intervalPathGF2_swap hD w (I k₂) (u k₂ i₁) (u k₂ i₂)
      · simp [h, Ne.symm h]
    · simp
    · simp
    · by_cases h : l₂ = l₁
      · subst h; simpa using revIntervalPathGF2_swap hD w (J l₂) (v l₂ j₁) (v l₂ j₂)
      · simp [h, Ne.symm h]
  · obtain ⟨a, rfl⟩ := (pfaffianIdxEquiv r s heven).surjective x
    rcases a with ⟨_, _⟩ | ⟨_, _⟩ <;> simp
end BlockMatrix

section PathFamiliesAndOneFactors
variable {V : Type*} {m n : ℕ} {r p : Fin m → ℕ} {s q : Fin n → ℕ}
/-- Non-intersecting multi-block path family in `𝒫₀(T_τ(u; J); T̂_τ(I; v))`. -/
structure MultiBlockPathFamily (D : _root_.Digraph V) (u : ∀ k, Fin (r k) → V)
    (v : ∀ l, Fin (s l) → V) (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V) where
  /-- Target assignment for each `a : SrcIdx r`: `Sum.inl b` (`I a.1 b`) or `Sum.inr c` (`v`). -/
  endU : ∀ a : SrcIdx r, Fin (p a.1) ⊕ TgtIdx s
  /-- Source assignment for each `c : TgtIdx s`: `Sum.inl b` (`J c.1 b`) or `Sum.inr a` (`u`). -/
  startV : ∀ c : TgtIdx s, Fin (q c.1) ⊕ SrcIdx r
  /-- Reciprocity of the partial matching between `SrcIdx r` and `TgtIdx s`. -/
  match_iff : ∀ a c, endU a = .inr c ↔ startV c = .inr a
  /-- Directed walk starting at each `u a.1 a.2` to its assigned target. -/
  walkU : ∀ a : SrcIdx r, ArrowWalk D.AdjHom (u a.1 a.2) ((endU a).elim (I a.1) fun c ↦ v c.1 c.2)
  /-- Directed walk ending at each `v c.1 c.2` from its assigned source. -/
  walkV : ∀ c : TgtIdx s, ArrowWalk D.AdjHom ((startV c).elim (J c.1) fun a ↦ u a.1 a.2) (v c.1 c.2)
  /-- Equality of the shared walk whenever `a : SrcIdx r` and `c : TgtIdx s` are matched. -/
  walk_match : ∀ a c, endU a = .inr c → HEq (walkU a) (walkV c)
  /-- Pairwise vertex-disjointness of all `SrcIdx r` walks. -/
  disjoint_walkU : Pairwise fun a₁ a₂ ↦ AreVertexDisjoint (walkU a₁) (walkU a₂)
  /-- Pairwise vertex-disjointness of all `TgtIdx s` walks. -/
  disjoint_walkV : Pairwise fun c₁ c₂ ↦ AreVertexDisjoint (walkV c₁) (walkV c₂)
  /-- Vertex-disjointness between `walkU a` and `walkV c` whenever `a` and `c` are not matched. -/
  disjoint_walkU_walkV : ∀ a c, endU a ≠ .inr c → AreVertexDisjoint (walkU a) (walkV c)
  /-- Even number of `u_k → I_k` walks in every block `k : Fin m`. -/
  even_unmatchedU : ∀ k, Even (Finset.univ.filter fun i : Fin (r k) ↦ (endU ⟨k, i⟩).isLeft).card
  /-- Even number of `J_l → v_l` walks in every block `l : Fin n`. -/
  even_unmatchedV : ∀ l, Even (Finset.univ.filter fun j : Fin (s l) ↦ (startV ⟨l, j⟩).isLeft).card
section FamilyWeight
variable {D : _root_.Digraph V} {u : ∀ k, Fin (r k) → V} {v : ∀ l, Fin (s l) → V}
  {I : ∀ k, Fin (p k) → V} {J : ∀ l, Fin (q l) → V}
@[ext] theorem MultiBlockPathFamily.ext {P₁ P₂ : MultiBlockPathFamily D u v I J}
    (heU : P₁.endU = P₂.endU) (hsV : P₁.startV = P₂.startV)
    (hwU : HEq P₁.walkU P₂.walkU) (hwV : HEq P₁.walkV P₂.walkV) : P₁ = P₂ := by
  cases P₁; cases P₂; cases heU; cases hsV; cases hwU; cases hwV; rfl
/-- Multiplicative weight of a `MultiBlockPathFamily`. -/
def MultiBlockPathFamily.weight {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (P : MultiBlockPathFamily D u v I J) : R :=
  (∏ a : SrcIdx r, pathWeight w (P.walkU a)) *
    ∏ c : TgtIdx s, if (P.startV c).isLeft then pathWeight w (P.walkV c) else 1
theorem MultiBlockPathFamily.weight_def {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (P : MultiBlockPathFamily D u v I J) : P.weight w = (∏ a : SrcIdx r, pathWeight w (P.walkU a)) *
      ∏ c : TgtIdx s, if (P.startV c).isLeft then pathWeight w (P.walkV c) else 1 := by rfl
end FamilyWeight
/-- On a finite acyclic digraph, `MultiBlockPathFamily D u v I J` is finite. -/
theorem finite_multiBlockPathFamily [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
    (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
    (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V) :
    Finite (MultiBlockPathFamily D u v I J) := by
  have hQ := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let W_U (eU : ∀ a : SrcIdx r, Fin (p a.1) ⊕ TgtIdx s) :=
    ∀ a : SrcIdx r, ArrowWalk D.AdjHom (u a.1 a.2) ((eU a).elim (I a.1) fun c ↦ v c.1 c.2)
  let W_V (sV : ∀ c : TgtIdx s, Fin (q c.1) ⊕ SrcIdx r) :=
    ∀ c : TgtIdx s, ArrowWalk D.AdjHom ((sV c).elim (J c.1) fun a ↦ u a.1 a.2) (v c.1 c.2)
  have hU (eU) : Finite (W_U eU) := @Pi.finite _ _ _ fun _ ↦ finite_arrowWalk_of_isAcyclic hQ _ _
  have hV (sV) : Finite (W_V sV) := @Pi.finite _ _ _ fun _ ↦ finite_arrowWalk_of_isAcyclic hQ _ _
  have hRaw : Finite (Σ eU, Σ sV, Σ _ : W_U eU, W_V sV) := @Finite.instSigma _ _ inferInstance
    fun eU ↦ @Finite.instSigma _ _ inferInstance fun sV ↦
      @Finite.instSigma _ _ (hU eU) fun _ ↦ hV sV
  refine @Finite.of_injective _ _ hRaw (fun P ↦ ⟨P.endU, P.startV, P.walkU, P.walkV⟩) ?_
  rintro ⟨eU₁, sV₁, _, wU₁, wV₁, _, _, _, _, _, _⟩ ⟨eU₂, sV₂, _, wU₂, wV₂, _, _, _, _, _, _⟩ h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h; obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
  obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h3); cases eq_of_heq h4; rfl
/-- Predicate asserting that `π : Matrix.OneFactor M` pairs `a : SrcIdx r` with `c : TgtIdx s`. -/
def uvPaired (r : Fin m → ℕ) (s : Fin n → ℕ) {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M)
    (π : Matrix.OneFactor M) (a : SrcIdx r) (c : TgtIdx s) : Prop :=
  π (pfaffianIdxEquiv r s heven (.inl a)) = pfaffianIdxEquiv r s heven (.inr c)
@[simp, grind =] theorem uvPaired_iff {M : ℕ} {heven : ∑ k, r k + ∑ l, s l = 2 * M}
    {π : Matrix.OneFactor M} {a : SrcIdx r} {c : TgtIdx s} : uvPaired r s heven π a c ↔
      π (pfaffianIdxEquiv r s heven (.inl a)) = pfaffianIdxEquiv r s heven (.inr c) := by rfl
/-- A 1-factor `π : Matrix.OneFactor M` is admissible if every `u`-`u` and `v`-`v` pair stays
within a single block. -/
def IsAdmissibleOneFactor (r : Fin m → ℕ) (s : Fin n → ℕ) {M : ℕ}
    (heven : ∑ k, r k + ∑ l, s l = 2 * M) (π : Matrix.OneFactor M) : Prop :=
  (∀ a₁ a₂, π (pfaffianIdxEquiv r s heven (.inl a₁)) = pfaffianIdxEquiv r s heven (.inl a₂) →
      a₁.1 = a₂.1) ∧
  (∀ c₁ c₂, π (pfaffianIdxEquiv r s heven (.inr c₁)) = pfaffianIdxEquiv r s heven (.inr c₂) →
      c₁.1 = c₂.1)
/-- Definitional characterization of `IsAdmissibleOneFactor`. -/
theorem isAdmissibleOneFactor_iff {M : ℕ} {heven : ∑ k, r k + ∑ l, s l = 2 * M}
    {π : Matrix.OneFactor M} : IsAdmissibleOneFactor r s heven π ↔
      (∀ a₁ a₂, π (pfaffianIdxEquiv r s heven (.inl a₁)) = pfaffianIdxEquiv r s heven (.inl a₂) →
          a₁.1 = a₂.1) ∧
      (∀ c₁ c₂, π (pfaffianIdxEquiv r s heven (.inr c₁)) = pfaffianIdxEquiv r s heven (.inr c₂) →
          c₁.1 = c₂.1) := by rfl
section PathGFAndAdmissible
variable [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic) {R : Type*} [CommRing R]
  (w : ∀ x y, D.AdjHom x y → R) (u : ∀ k, Fin (r k) → V) (v : ∀ l, Fin (s l) → V)
  (I : ∀ k, Fin (p k) → V) (J : ∀ l, Fin (q l) → V)
/-- Generating function `GF[𝒫₀(T_τ(u; J); T̂_τ(I; v))]` over `MultiBlockPathFamily`. -/
noncomputable def multiBlockPathGF : R :=
  have := finite_multiBlockPathFamily hD u v I J
  @Finset.sum _ R _ (@Finset.univ _ (Fintype.ofFinite (MultiBlockPathFamily D u v I J)))
    fun P ↦ P.weight w
theorem multiBlockPathGF_def : multiBlockPathGF hD w u v I J =
    (have := finite_multiBlockPathFamily hD u v I J;
      @Finset.sum _ R _ (@Finset.univ _ (Fintype.ofFinite (MultiBlockPathFamily D u v I J)))
        fun P ↦ P.weight w) := by rfl
/-- Evaluation of `multiBlockPathGF` against any `Fintype` instance on `MultiBlockPathFamily`. -/
theorem multiBlockPathGF_eq_sum [Fintype (MultiBlockPathFamily D u v I J)] :
    multiBlockPathGF hD w u v I J = ∑ P : MultiBlockPathFamily D u v I J, P.weight w := by
  rw [multiBlockPathGF_def]; congr!
/-- Any non-admissible 1-factor contributes zero to the arc-product of `blockPfaffianMatrix`. -/
theorem prod_arcSet_blockPfaffianMatrix_eq_zero_of_not_isAdmissible {M : ℕ}
    (heven : ∑ k, r k + ∑ l, s l = 2 * M) {π : Matrix.OneFactor M}
    (hnot : ¬ IsAdmissibleOneFactor r s heven π) :
    ∏ arc ∈ π.arcSet, blockPfaffianMatrix hD w u v I J heven arc.1 arc.2 = 0 := by
  let e := pfaffianIdxEquiv r s heven
  have hzero {x y : Fin (2 * M)} (hne : x ≠ y) (hπ : π x = y)
      (h0 : blockPfaffianMatrix hD w u v I J heven x y = 0 ∧
            blockPfaffianMatrix hD w u v I J heven y x = 0) :
      ∏ arc ∈ π.arcSet, blockPfaffianMatrix hD w u v I J heven arc.1 arc.2 = 0 :=
    (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ Finset.prod_eq_zero (i := (x, y)) (Matrix.OneFactor.mem_arcSet.mpr ⟨hlt, hπ⟩) h0.1)
      (fun hgt ↦ Finset.prod_eq_zero (i := (y, x))
        (Matrix.OneFactor.mem_arcSet.mpr ⟨hgt, π.apply_eq_iff.mp hπ⟩) h0.2)
  rw [isAdmissibleOneFactor_iff] at hnot; push Not at hnot
  by_cases hL : ∃ a₁ a₂, π (e (.inl a₁)) = e (.inl a₂) ∧ a₁.1 ≠ a₂.1
  · obtain ⟨a₁, a₂, hπ, hne⟩ := hL
    exact hzero (fun h ↦ hne (congrArg Sigma.fst (Sum.inl.inj (e.injective h)))) hπ
      ⟨by simp [e, hne], by simp [e, hne.symm]⟩
  · push Not at hL; obtain ⟨c₁, c₂, hπ, hne⟩ := hnot hL
    exact hzero (fun h ↦ hne (congrArg Sigma.fst (Sum.inr.inj (e.injective h)))) hπ
      ⟨by simp [e, hne], by simp [e, hne.symm]⟩
end PathGFAndAdmissible
/-- Continuity of a 1-factor `π : Matrix.OneFactor M` under `τ : BlockOrder m n` (Def 5.3). -/
def IsContinuousOneFactor (τ : BlockOrder m n) (r : Fin m → ℕ) (s : Fin n → ℕ)
    {M : ℕ} (heven : ∑ k, r k + ∑ l, s l = 2 * M) (π : Matrix.OneFactor M) : Prop :=
  IsAdmissibleOneFactor r s heven π ∧
  (∀ p (k : Fin (r p)) q (l : Fin (s q)), uvPaired r s heven π ⟨p, k⟩ ⟨q, l⟩ →
    (∀ (hk : k.1 + 1 < r p) (hl : l.1 + 1 < s q),
      uvPaired r s heven π ⟨p, k.1 + 1, hk⟩ ⟨q, l.1 + 1, hl⟩) ∧
    (∀ (_ : 0 < k.1) (_ : 0 < l.1),
      uvPaired r s heven π ⟨p, k.1 - 1, by omega⟩ ⟨q, l.1 - 1, by omega⟩)) ∧
  (∀ (p₁ p₂ : Fin m), p₁.1 + 1 = p₂.1 → (τ.pos (.inl p₁)).1 + 1 = (τ.pos (.inl p₂)).1 →
    ∀ (_ : 0 < r p₁) (hp₂ : 0 < r p₂) q (l : Fin (s q)) (hl : l.1 + 1 < s q),
      uvPaired r s heven π ⟨p₁, r p₁ - 1, by omega⟩ ⟨q, l⟩ →
        uvPaired r s heven π ⟨p₂, 0, hp₂⟩ ⟨q, l.1 + 1, hl⟩) ∧
  (∀ (q₁ q₂ : Fin n), q₁.1 + 1 = q₂.1 → (τ.pos (.inr q₁)).1 + 1 = (τ.pos (.inr q₂)).1 →
    ∀ (_ : 0 < s q₁) (hq₂ : 0 < s q₂) p (k : Fin (r p)) (hk : k.1 + 1 < r p),
      uvPaired r s heven π ⟨p, k⟩ ⟨q₁, s q₁ - 1, by omega⟩ →
        uvPaired r s heven π ⟨p, k.1 + 1, hk⟩ ⟨q₂, 0, hq₂⟩)
/-- Definitional characterization of `IsContinuousOneFactor`. -/
theorem isContinuousOneFactor_iff {τ : BlockOrder m n} {M : ℕ}
    {heven : ∑ k, r k + ∑ l, s l = 2 * M} {π : Matrix.OneFactor M} :
    IsContinuousOneFactor τ r s heven π ↔
      IsAdmissibleOneFactor r s heven π ∧
      (∀ p (k : Fin (r p)) q (l : Fin (s q)), uvPaired r s heven π ⟨p, k⟩ ⟨q, l⟩ →
        (∀ (hk : k.1 + 1 < r p) (hl : l.1 + 1 < s q),
          uvPaired r s heven π ⟨p, k.1 + 1, hk⟩ ⟨q, l.1 + 1, hl⟩) ∧
        (∀ (_ : 0 < k.1) (_ : 0 < l.1),
          uvPaired r s heven π ⟨p, k.1 - 1, by omega⟩ ⟨q, l.1 - 1, by omega⟩)) ∧
      (∀ (p₁ p₂ : Fin m), p₁.1 + 1 = p₂.1 → (τ.pos (.inl p₁)).1 + 1 = (τ.pos (.inl p₂)).1 →
        ∀ (_ : 0 < r p₁) (hp₂ : 0 < r p₂) q (l : Fin (s q)) (hl : l.1 + 1 < s q),
          uvPaired r s heven π ⟨p₁, r p₁ - 1, by omega⟩ ⟨q, l⟩ →
            uvPaired r s heven π ⟨p₂, 0, hp₂⟩ ⟨q, l.1 + 1, hl⟩) ∧
      (∀ (q₁ q₂ : Fin n), q₁.1 + 1 = q₂.1 → (τ.pos (.inr q₁)).1 + 1 = (τ.pos (.inr q₂)).1 →
        ∀ (_ : 0 < s q₁) (hq₂ : 0 < s q₂) p (k : Fin (r p)) (hk : k.1 + 1 < r p),
          uvPaired r s heven π ⟨p, k⟩ ⟨q₁, s q₁ - 1, by omega⟩ →
            uvPaired r s heven π ⟨p, k.1 + 1, hk⟩ ⟨q₂, 0, hq₂⟩) := by rfl
end PathFamiliesAndOneFactors

/-! ### 5. Non-Degenerate Intended-Domain Multi-Block Witness (`m = 2, n = 2`) -/

/-- Concrete `m = 2, n = 2` (`2 * M = 4`) witness on a `Fin 4` acyclic digraph with positive edge
weights: verifies `IsBlockDCompatible`, `IsBlockDSeparated`, positive-weight
`MultiBlockPathFamily`, and `IsContinuousOneFactor`. -/
theorem exists_multiBlock_fin_four_witness :
    ∃ (D : _root_.Digraph (Fin 4)) (_ : D.IsAcyclic) (w : ∀ x y, D.AdjHom x y → ℤ)
      (τ : BlockOrder 2 2) (u v : ∀ _ : Fin 2, Fin 1 → Fin 4) (I J : ∀ _ : Fin 2, Fin 0 → Fin 4)
      (heven : ∑ _ : Fin 2, 1 + ∑ _ : Fin 2, 1 = 2 * 2)
      (P₀ : MultiBlockPathFamily D u v I J) (π₀ : Matrix.OneFactor 2),
      (∀ x y e, 0 < w x y e) ∧ IsBlockDCompatible D τ u v I J ∧ IsBlockDSeparated D u v I J ∧
      0 < P₀.weight w ∧ IsContinuousOneFactor τ (fun _ ↦ 1) (fun _ ↦ 1) heven π₀ := by
  obtain ⟨D, hD, w, hw, hcomp2, hnot2, _⟩ := Digraph.exists_fin_four_isDCompatible_pos_weights_lgv
  rw [Digraph.isDCompatible_iff] at hnot2; push Not at hnot2
  obtain ⟨i₀, i₁, j₀, j₁, hi, hj, p02, p13, hdisj⟩ := hnot2
  obtain ⟨rfl, rfl⟩ : i₀ = 0 ∧ i₁ = 1 := by
    fin_cases i₀ <;> fin_cases i₁ <;> first | decide | exact absurd hi (by decide)
  obtain ⟨rfl, rfl⟩ : j₀ = 1 ∧ j₁ = 0 := by
    fin_cases j₀ <;> fin_cases j₁ <;> first | decide | exact absurd hj (by decide)
  let u : ∀ _ : Fin 2, Fin 1 → Fin 4 := fun k _ ↦ ![0, 1] k
  let v : ∀ _ : Fin 2, Fin 1 → Fin 4 := fun l _ ↦ ![2, 3] l
  let emp : ∀ _ : Fin 2, Fin 0 → Fin 4 := fun _ a ↦ a.elim0
  let wlk : ∀ a : SrcIdx (fun _ : Fin 2 ↦ 1), ArrowWalk D.AdjHom (u a.1 a.2) (v a.1 0)
    | ⟨⟨0, _⟩, _⟩ => p02 | ⟨⟨1, _⟩, _⟩ => p13
  have hwlk : Pairwise fun a b ↦ AreVertexDisjoint (wlk a) (wlk b) := by
    rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ hne; fin_cases k₁ <;> fin_cases k₂ <;> fin_cases c₁ <;> fin_cases c₂
    any_goals exact (hne rfl).elim
    exacts [hdisj, hdisj.symm]
  let P₀ : MultiBlockPathFamily D u v emp emp :=
    { endU := fun a ↦ .inr ⟨a.1, 0⟩, startV := fun c ↦ .inr ⟨c.1, 0⟩
      match_iff := by rintro ⟨k, a⟩ ⟨l, b⟩; fin_cases k <;> fin_cases l <;> fin_cases a <;>
        fin_cases b <;> decide
      walkU := wlk, walkV := fun c ↦ wlk ⟨c.1, 0⟩
      walk_match := by rintro ⟨k, a⟩ ⟨l, b⟩ h; fin_cases k <;> fin_cases l <;> fin_cases a <;>
        fin_cases b <;> first | rfl | exact absurd h (by decide)
      disjoint_walkU := hwlk
      disjoint_walkV := fun c d h ↦ hwlk fun heq ↦ h (Sigma.ext (Sigma.mk.inj_iff.mp heq).1
        (heq_of_eq (Subsingleton.elim _ _)))
      disjoint_walkU_walkV := fun a c h ↦ hwlk fun heq ↦ h (congrArg Sum.inr
        (Sigma.ext (Sigma.mk.inj_iff.mp heq).1 (heq_of_eq (Subsingleton.elim _ _))))
      even_unmatchedU := fun k ↦ by fin_cases k <;> decide
      even_unmatchedV := fun l ↦ by fin_cases l <;> decide }
  have heven : ∑ _ : Fin 2, 1 + ∑ _ : Fin 2, 1 = 2 * 2 := by simp
  let π₀ : Matrix.OneFactor 2 := (Matrix.stdOneFactor 2).swapVertices 1 3
  have heL0 : pfaffianIdxEquiv (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) heven (.inl ⟨0, 0⟩) = 0 := by
    rw [Fin.ext_iff, val_pfaffianIdxEquiv_inl, val_srcIdxEquivFin]; simp
  have heL1 : pfaffianIdxEquiv (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) heven (.inl ⟨1, 0⟩) = 1 := by
    rw [Fin.ext_iff, val_pfaffianIdxEquiv_inl, val_srcIdxEquivFin]; simp
  have heR1 : pfaffianIdxEquiv (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) heven (.inr ⟨1, 0⟩) = 2 := by
    apply Fin.ext; rw [val_pfaffianIdxEquiv_inr, tgtIdxRevEquivFin_apply, Fin.val_rev]; simp
  have heR0 : pfaffianIdxEquiv (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) heven (.inr ⟨0, 0⟩) = 3 := by
    apply Fin.ext; rw [val_pfaffianIdxEquiv_inr, tgtIdxRevEquivFin_apply, Fin.val_rev]; simp
  refine ⟨D, hD, w, BlockOrder.inlFirst 2 2, u, v, emp, emp, heven, P₀, π₀, hw, ?_,
    ⟨fun _ _ _ _ a ↦ a.elim0, fun _ _ _ b ↦ b.elim0, fun _ _ a ↦ a.elim0⟩, ?_, ?_⟩
  · rintro (⟨k₁, _⟩ | ⟨_, b⟩) x' y y' hx hy P Q; swap; · exact b.elim0
    rcases x' with ⟨k₂, _⟩ | ⟨_, b⟩; swap; · exact b.elim0
    rcases y with ⟨_, a⟩ | ⟨l₁, _⟩; · exact a.elim0
    rcases y' with ⟨_, a⟩ | ⟨l₂, _⟩; · exact a.elim0
    exact hcomp2 (by simpa using hx) (by simpa using hy) P Q
  · rw [MultiBlockPathFamily.weight_def]; refine mul_pos (Finset.prod_pos fun _ _ ↦ ?_) ?_
    · rw [pathWeight_def]
      exact List.prod_pos fun _ hz ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact hw _ _ _
    · exact Finset.prod_pos fun ⟨l, j⟩ _ ↦ by fin_cases l <;> fin_cases j <;> simp [P₀]
  · rw [isContinuousOneFactor_iff, isAdmissibleOneFactor_iff]
    refine ⟨⟨?_, ?_⟩, fun _ k _ _ _ ↦ ⟨fun _ _ ↦ by omega, fun _ _ ↦ by fin_cases k; omega⟩,
      fun _ _ _ _ _ _ _ _ hl ↦ by omega, fun _ _ _ _ _ _ _ _ hk ↦ by omega⟩
    · rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h; rw [Subsingleton.elim i₁ 0, Subsingleton.elim i₂ 0] at h
      fin_cases k₁ <;> fin_cases k₂; any_goals rfl
      all_goals simp only [Fin.zero_eta, Fin.mk_one] at h; rw [heL0, heL1] at h
      all_goals exact absurd h (by decide)
    · rintro ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ h; rw [Subsingleton.elim j₁ 0, Subsingleton.elim j₂ 0] at h
      fin_cases l₁ <;> fin_cases l₂; any_goals rfl
      all_goals simp only [Fin.zero_eta, Fin.mk_one] at h; rw [heR0, heR1] at h
      all_goals exact absurd h (by decide)
end PathPfaffians
end Papers.arxiv_2404_00281
