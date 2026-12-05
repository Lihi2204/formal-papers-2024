module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Jean Lerbet, Bouzid Mosbahi,
   "Quasi-Centroids and Quasi-Derivations of low-dimensional Zinbiel algebras",
   arXiv:2411.09532, https://arxiv.org/abs/2411.09532. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09532.QuasiCentroidsLow

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quasi-Centroids of 4-Dimensional Complex Zinbiel Algebras

Formalization of Section 4 4D quasi-centroid computations (`Theorem 4.8`, `Corollary 4.9`, and
`Corollary 4.10`, `main.tex:662-868`) from Basdouri, Lerbet, and Mosbahi (`arXiv:2411.09532`),
proving exact `QΓ(Z)`, `C_d(Z)`, `Module.finrank`, `IsIndecomposable`, and `IsSmallQuasiCentroid`
characterizations for all 13 classes (`z4Zero`, `z4One`–`z4Twelve`, splitting `z4Nine ℂ α` at
`α ≠ 0` vs `α = 0`), plus Case-2 refutations under standard Lean axioms.

## Main results & source correspondence (`main.tex`)

- `mem_zinbielQuasiCentroid_<alg>_iff`, `mem_zinbielCentralDeriv_<alg>_iff` (`= ⊤` on `z4Zero`),
  `Module.finrank`, `IsIndecomposable`, and `IsSmallQuasiCentroid` across all 13 classes.
- `thm_4_8_disproof` (`L662-860`, `Thm 4.8`), `cor_4_9_disproof` (`L861-863`, `Cor 4.9`),
  `cor_4_10_part1_disproof` & `cor_4_10_part2_disproof` (`L865-868`, `Cor 4.10`).
-/

public section

namespace Papers.arxiv_2411_09532

section Helpers

private abbrev QcCond4 {R : Type*} [CommRing R] (γ : Fin 4 → Fin 4 → Fin 4 → R)
    (M : Matrix (Fin 4) (Fin 4) R) : Prop := ∀ i j k : Fin 4,
  (γ i 0 k * M 0 j - M 0 i * γ 0 j k) + (γ i 1 k * M 1 j - M 1 i * γ 1 j k) +
  (γ i 2 k * M 2 j - M 2 i * γ 2 j k) + (γ i 3 k * M 3 j - M 3 i * γ 3 j k) = 0

private abbrev CdCond4 {R : Type*} [CommRing R] (γ : Fin 4 → Fin 4 → Fin 4 → R)
    (M : Matrix (Fin 4) (Fin 4) R) : Prop := ∀ i j k : Fin 4,
  (M 0 i * γ 0 j k + M 1 i * γ 1 j k + M 2 i * γ 2 j k + M 3 i * γ 3 j k = 0) ∧
  (γ i 0 k * M 0 j + γ i 1 k * M 1 j + γ i 2 k * M 2 j + γ i 3 k * M 3 j = 0)

private theorem basis_mul_left_coord {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hp : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (φ : Module.End R (algRing Z)) (i j k : Fin n) :
    (φ (structBasis Z i) * structBasis Z j).val k =
      ∑ t : Fin n, endMatrixEquiv Z φ t i * γ t j k := by
  rw [LinearMap.BilinAlg.mul_val, hp, structBasis_val, structBil_apply]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (by simp)]; simp [endMatrixEquiv_apply]

private theorem basis_mul_right_coord {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hp : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (φ : Module.End R (algRing Z)) (i j k : Fin n) :
    (structBasis Z i * φ (structBasis Z j)).val k =
      ∑ t : Fin n, γ i t k * endMatrixEquiv Z φ t j := by
  rw [LinearMap.BilinAlg.mul_val, hp, structBasis_val, structBil_apply,
    Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp)]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [endMatrixEquiv_apply, mul_comm]

private theorem mem_zinbielQuasiCentroid_fin4_iff {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 4 → R)} {γ : Fin 4 → Fin 4 → Fin 4 → R}
    (hp : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y) (φ : Module.End R (algRing Z)) :
    φ ∈ zinbielQuasiCentroid Z ↔ QcCond4 γ (endMatrixEquiv Z φ) := by
  rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
    PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
  refine ⟨fun hφ i j k ↦ ?_, fun hM p q ↦ ?_⟩
  · have h1 := congrArg (fun x : algRing Z ↦ x.val k) (hφ (structBasis Z i) (structBasis Z j))
    rw [basis_mul_left_coord hp, basis_mul_right_coord hp, Fin.sum_univ_four,
      Fin.sum_univ_four] at h1; linear_combination -h1
  · have hbas i j : φ (structBasis Z i) * structBasis Z j =
        structBasis Z i * φ (structBasis Z j) := by
      ext k; rw [basis_mul_left_coord hp, basis_mul_right_coord hp, Fin.sum_univ_four,
        Fin.sum_univ_four]; linear_combination -(hM i j k)
    rw [← (structBasis Z).sum_repr p, ← (structBasis Z).sum_repr q]
    simp [hbas, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

private theorem mem_zinbielCentralDeriv_fin4_iff {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 4 → R)} {γ : Fin 4 → Fin 4 → Fin 4 → R}
    (hp : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y) (φ : Module.End R (algRing Z)) :
    φ ∈ zinbielCentralDeriv Z ↔ CdCond4 γ (endMatrixEquiv Z φ) := by
  rw [mem_zinbielCentralDeriv_iff, isCentralDeriv_iff]
  refine ⟨fun hφ i j k ↦ ?_, fun hM p q ↦ ?_⟩
  · have hx := hφ (structBasis Z i) (structBasis Z j)
    exact ⟨by simpa [basis_mul_left_coord hp, Fin.sum_univ_four] using congrArg (·.val k) hx.1,
      by simpa [basis_mul_right_coord hp, Fin.sum_univ_four] using congrArg (·.val k) hx.2⟩
  have h1 i j : φ (structBasis Z i) * structBasis Z j = 0 := by
    ext k; rw [basis_mul_left_coord hp, Fin.sum_univ_four, (hM i j k).1]; rfl
  have h2 i j : structBasis Z i * φ (structBasis Z j) = 0 := by
    ext k; rw [basis_mul_right_coord hp, Fin.sum_univ_four, (hM i j k).2]; rfl
  rw [← (structBasis Z).sum_repr p, ← (structBasis Z).sum_repr q]
  simp [h1, h2, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

private theorem endMatrixEquiv_sub_smul_id {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) (φ : Module.End R (algRing Z)) (c : R) (i j : Fin n) :
    endMatrixEquiv Z (φ - c • (LinearMap.id : Module.End R (algRing Z))) i j =
      endMatrixEquiv Z φ i j - if i = j then c else 0 := by
  rw [map_sub, map_smul, show (LinearMap.id : Module.End R (algRing Z)) = 1 from rfl, map_one]
  simp [Matrix.one_apply]

private theorem eq_of_neg_add {R : Type*} [AddGroup R] {a b : R} (h : -a + b = 0) : b = a :=
  (neg_add_eq_zero.mp h).symm

private theorem eq_of_comb {K : Type*} [Field K] [NeZero (2 : K)] {x y a b : K} (c₁ c₂ : K)
    (ha : a = 0) (hb : b = 0) (h : c₁ * a + c₂ * b = 2 * (x - y)) : x = y := sub_eq_zero.mp <|
  (mul_eq_zero.mp (by rw [← h, ha, hb, mul_zero, mul_zero, add_zero])).resolve_left (NeZero.ne 2)

private theorem eq_of_lin2 {R : Type*} [CommRing R] {x y a b : R} (c₁ c₂ : R)
    (ha : a = 0) (hb : b = 0) (h : c₁ * a + c₂ * b = x - y) : x = y :=
  sub_eq_zero.mp (by simp [← h, ha, hb])

private theorem eq_of_lin3 {R : Type*} [CommRing R] {x y a b c : R} (c₁ c₂ c₃ : R)
    (ha : a = 0) (hb : b = 0) (hc : c = 0) (h : c₁ * a + c₂ * b + c₃ * c = x - y) : x = y :=
  sub_eq_zero.mp (by simp [← h, ha, hb, hc])

private theorem basis_ne_bot_of_mem {n : ℕ} {Z : ZinbielAlgebra ℂ (Fin n → ℂ)}
    {W : Submodule ℂ (algRing Z)} (k : Fin n) (hk : structBasis Z k ∈ W) : W ≠ ⊥ := fun h ↦ by
  rw [h, Submodule.mem_bot] at hk; simpa using congrArg (fun x : algRing Z ↦ x.val k) hk

private theorem zinbielPower_coord_zero_step {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hp : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y) (t : ℕ) (Q P : Fin n → Prop)
    (hQ : ∀ w ∈ zinbielPower Z t, ∀ j, Q j → w.val j = 0)
    (hstep : ∀ i j k, P k → Q j ∨ γ i j k = 0) (ht : 1 ≤ t := by omega) :
    ∀ w ∈ zinbielPower Z (t + 1), ∀ k, P k → w.val k = 0 := by
  rw [zinbielPower_succ_of_pos _ ht]; intro w hw
  refine Submodule.span_induction (p := fun u _ ↦ ∀ k, P k → u.val k = 0) ?_ (fun _ _ ↦ rfl)
    (fun _ _ _ _ hu hv k hk ↦ by simp [hu k hk, hv k hk])
    (fun _ _ _ hu k hk ↦ by simp [hu k hk]) hw
  rintro _ ⟨_, _, y, hy, rfl⟩ k hk; rw [LinearMap.BilinAlg.mul_val, hp, structBil_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ (hstep i j k hk).elim
    (fun h ↦ by rw [hQ y hy j h, mul_zero, zero_mul]) (fun h ↦ by rw [h, mul_zero])

private theorem zinbielPower_eq_bot_of_coord_zero {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hp : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y) (t : ℕ) (Q : Fin n → Prop)
    (hQ : ∀ w ∈ zinbielPower Z t, ∀ j, Q j → w.val j = 0)
    (hkill : ∀ i j k, Q j ∨ γ i j k = 0) (ht : 1 ≤ t := by omega) :
    zinbielPower Z (t + 1) = ⊥ := eq_bot_iff.mpr fun _ hw ↦ (Submodule.mem_bot R).mpr <| by
  ext k; exact zinbielPower_coord_zero_step hp t Q (fun _ ↦ True) hQ
    (fun i j m _ ↦ hkill i j m) ht _ hw k trivial

private theorem isZinbielNilpotent_of_fin4_t2 {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 4 → R)} {γ : Fin 4 → Fin 4 → Fin 4 → R}
    (hp : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y)
    (h01 : ∀ i j k, k ≠ 2 → k ≠ 3 → γ i j k = 0)
    (h2 : ∀ i j k, (j = 2 ∨ j = 3) → k ≠ 3 → γ i j k = 0) (h3 : ∀ k p, γ k 3 p = 0) :
    IsZinbielNilpotent Z := (isZinbielNilpotent_iff Z).mpr ⟨4, by omega, by
  have hz2 := zinbielPower_coord_zero_step hp 1 (fun _ ↦ False) (fun k ↦ k ≠ 2 ∧ k ≠ 3)
    (fun _ _ _ h ↦ h.elim) fun i j k hk ↦ Or.inr (h01 i j k hk.1 hk.2)
  have hz3 := zinbielPower_coord_zero_step hp 2 (fun j ↦ j ≠ 2 ∧ j ≠ 3) (· ≠ 3) hz2
    fun i j k hk ↦ if hj : j = 2 ∨ j = 3 then Or.inr (h2 i j k hj hk) else Or.inl (not_or.mp hj)
  exact zinbielPower_eq_bot_of_coord_zero hp 3 (· ≠ 3) hz3
    fun i j _ ↦ by by_cases hj : j = 3; exacts [Or.inr (hj ▸ h3 i _), Or.inl hj]⟩

private theorem fin4_center_le_span_e3 {K : Type*} [Field K] (Z : ZinbielAlgebra K (Fin 4 → K))
    (h : ∀ w ∈ zinbielCenter Z, w.val 0 = 0 ∧ w.val 1 = 0 ∧ w.val 2 = 0) :
    zinbielCenter Z ≤ Submodule.span K {structBasis Z 3} := fun w hw ↦
  have ⟨h0, h1, h2⟩ := h w hw
  (show w = w.val 3 • structBasis Z 3 from by ext k; fin_cases k <;> simp [h0, h1, h2]) ▸
    Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private theorem fin4_center_of_ann_basis {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 4 → R)} {γ : Fin 4 → Fin 4 → Fin 4 → R}
    (hp : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y)
    (k : Fin 4) (hk : ∀ i p, γ k i p = 0 ∧ γ i k p = 0) : structBasis Z k ∈ zinbielCenter Z :=
  NonAssocAlgebra.mem_annihilator_iff.mpr fun _ ↦ by
    constructor
    all_goals
      ext p; rw [LinearMap.BilinAlg.mul_val, hp, structBasis_val, structBil_apply,
        LinearMap.BilinAlg.zero_val, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    · rcases eq_or_ne i k with rfl | hi <;> [simp [(hk j p).1]; simp [Pi.single_eq_of_ne hi]]
    · rcases eq_or_ne j k with rfl | hj <;> [simp [(hk i p).2]; simp [Pi.single_eq_of_ne hj]]

private theorem center_mul_left_fin4 {R : Type*} [CommRing R] {Z : ZinbielAlgebra R (Fin 4 → R)}
    {γ : Fin 4 → Fin 4 → Fin 4 → R} (hp : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y)
    {w : algRing Z} (hw : w ∈ zinbielCenter Z) (i p : Fin 4) :
    w.val 0 * γ 0 i p + w.val 1 * γ 1 i p + w.val 2 * γ 2 i p + w.val 3 * γ 3 i p = 0 := by
  have h1 := congrArg (·.val p) ((NonAssocAlgebra.mem_annihilator_iff.mp hw) (structBasis Z i)).1
  fin_cases i <;> simpa [LinearMap.BilinAlg.mul_val, hp, structBasis_val, structBil_apply,
    Fin.sum_univ_four] using h1

private theorem center_mul_right_fin4 {R : Type*} [CommRing R] {Z : ZinbielAlgebra R (Fin 4 → R)}
    {γ : Fin 4 → Fin 4 → Fin 4 → R} (hp : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y)
    {w : algRing Z} (hw : w ∈ zinbielCenter Z) (i p : Fin 4) :
    γ i 0 p * w.val 0 + γ i 1 p * w.val 1 + γ i 2 p * w.val 2 + γ i 3 p * w.val 3 = 0 := by
  have h1 := congrArg (·.val p) ((NonAssocAlgebra.mem_annihilator_iff.mp hw) (structBasis Z i)).2
  fin_cases i <;> simpa [LinearMap.BilinAlg.mul_val, hp, structBasis_val, structBil_apply,
    Fin.sum_univ_four, mul_comm] using h1

private theorem fin4_nontrivial (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)) : Nontrivial (algRing Z) :=
  (LinearMap.toBilinAlg Z.prec).symm.toEquiv.nontrivial

private theorem fin4_nonZeroMul {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)}
    {γ : Fin 4 → Fin 4 → Fin 4 → ℂ} (hp : ∀ x y : Fin 4 → ℂ, Z.prec x y = structBil γ x y)
    (i j k : Fin 4) (h : γ i j k ≠ 0) : NonAssocAlgebra.IsNonZeroMul (algRing Z) :=
  ⟨structBasis Z i, structBasis Z j, fun heq ↦ h <| by
    have hk := congrArg (fun x : algRing Z ↦ x.val k) heq
    rwa [LinearMap.BilinAlg.mul_val, hp, structBasis_val, structBasis_val, structBil_basis,
      LinearMap.BilinAlg.zero_val, Pi.zero_apply] at hk⟩

private theorem with_st4 {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)} {γ : Fin 4 → Fin 4 → Fin 4 → ℂ}
    {P : Prop} (hp : ∀ x y : Fin 4 → ℂ, Z.prec x y = structBil γ x y) (i j k : Fin 4)
    (hnz : γ i j k ≠ 0 := by simp)
    (h01 : ∀ a b c, c ≠ 2 → c ≠ 3 → γ a b c = 0 := by intro _ _ _ h2 h3; simp [h2, h3])
    (h2 : ∀ a b c, (b = 2 ∨ b = 3) → c ≠ 3 → γ a b c = 0 := by
      intro _ _ _ hj hc; rcases hj with rfl | rfl <;> simp [hc])
    (h3 : ∀ a p, γ a 3 p = 0 := by intro _ _; simp) (hP : P) :
    Nontrivial (algRing Z) ∧ NonAssocAlgebra.IsNonZeroMul (algRing Z) ∧
      IsZinbielNilpotent Z ∧ P := ⟨fin4_nontrivial Z, fin4_nonZeroMul hp i j k hnz,
    isZinbielNilpotent_of_fin4_t2 hp h01 h2 h3, hP⟩

/-- Matrix predicate: rows `0`, `1`, `2` vanish off diagonal and share `M 0 0` on diagonal. -/
def IsRows012Scalar {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 1 3 = 0 ∧
    M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0

theorem isRows012Scalar_def {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsRows012Scalar M = (M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧
      M 1 3 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0) := (rfl)

@[simp, grind =] theorem isRows012Scalar_iff {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsRows012Scalar M ↔ (M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧
      M 1 3 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0) := (Iff.rfl)

/-- Matrix predicate: rows `0`, `1`, `2` are identically zero. -/
def IsRows012Zero {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  ∀ i : Fin 4, i ≠ 3 → ∀ j : Fin 4, M i j = 0

theorem isRows012Zero_def {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsRows012Zero M = (∀ i : Fin 4, i ≠ 3 → ∀ j : Fin 4, M i j = 0) := (rfl)

@[simp, grind =] theorem isRows012Zero_iff {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsRows012Zero M ↔ (∀ i : Fin 4, i ≠ 3 → ∀ j : Fin 4, M i j = 0) := (Iff.rfl)

/-- Matrix predicate: rows `0`, `1` vanish off the diagonal and satisfy `M 1 1 = M 0 0`. -/
def IsRows01Scalar {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 1 3 = 0 ∧ M 1 1 = M 0 0

theorem isRows01Scalar_def {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsRows01Scalar M = (M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧
      M 1 3 = 0 ∧ M 1 1 = M 0 0) := (rfl)

@[simp, grind =] theorem isRows01Scalar_iff {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsRows01Scalar M ↔ (M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧
      M 1 3 = 0 ∧ M 1 1 = M 0 0) := (Iff.rfl)

/-- Matrix predicate: rows `0`, `1` are identically zero. -/
def IsRows01Zero {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  ∀ i : Fin 4, (i = 0 ∨ i = 1) → ∀ j : Fin 4, M i j = 0

theorem isRows01Zero_def {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsRows01Zero M = (∀ i : Fin 4, (i = 0 ∨ i = 1) → ∀ j : Fin 4, M i j = 0) := (rfl)

@[simp, grind =] theorem isRows01Zero_iff {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsRows01Zero M ↔ (∀ i : Fin 4, (i = 0 ∨ i = 1) → ∀ j : Fin 4, M i j = 0) := (Iff.rfl)

private theorem mem_zinbielQuasiCentroid_rows012_scalar_iff {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 4 → R)} {γ : Fin 4 → Fin 4 → Fin 4 → R}
    (hp : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y) {φ : Module.End R (algRing Z)}
    (hmp : ∀ M : Matrix (Fin 4) (Fin 4) R, QcCond4 γ M → IsRows012Scalar M)
    (h3 : ∀ i j k : Fin 4, γ 3 j k = 0 ∧ γ i 3 k = 0 := by intro _ _ _; simp) :
    φ ∈ zinbielQuasiCentroid Z ↔ IsRows012Scalar (endMatrixEquiv Z φ) := by
  rw [mem_zinbielQuasiCentroid_fin4_iff hp]
  refine ⟨hmp _, fun ⟨a, b, c, d, e, f, g, h, l, m, n⟩ i j k ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [a, b, c, d, e, f, g, h, l, m, n,
    fun t ↦ (h3 0 t k).1, fun t ↦ (h3 t 0 k).2] <;> ring

private theorem mem_zinbielCentralDeriv_rows012_zero_iff {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 4 → R)} {γ : Fin 4 → Fin 4 → Fin 4 → R}
    (hp : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y) {φ : Module.End R (algRing Z)}
    (hmp : ∀ M : Matrix (Fin 4) (Fin 4) R, CdCond4 γ M → IsRows012Zero M)
    (h3 : ∀ i j k : Fin 4, γ 3 j k = 0 ∧ γ i 3 k = 0 := by intro _ _ _; simp) :
    φ ∈ zinbielCentralDeriv Z ↔ IsRows012Zero (endMatrixEquiv Z φ) := by
  rw [mem_zinbielCentralDeriv_fin4_iff hp]
  exact ⟨hmp _, fun h0 i j k ↦ by simp [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide),
    (h3 i j k).1, (h3 i j k).2]⟩

private theorem mem_zinbielQuasiCentroid_rows01_scalar_iff {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 4 → R)} {γ : Fin 4 → Fin 4 → Fin 4 → R}
    (hp : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y) {φ : Module.End R (algRing Z)}
    (hmp : ∀ M : Matrix (Fin 4) (Fin 4) R, QcCond4 γ M → IsRows01Scalar M)
    (h23 : ∀ i j k : Fin 4, (γ 2 j k = 0 ∧ γ i 2 k = 0) ∧ (γ 3 j k = 0 ∧ γ i 3 k = 0) := by
      intro _ _ _; simp) :
    φ ∈ zinbielQuasiCentroid Z ↔ IsRows01Scalar (endMatrixEquiv Z φ) := by
  rw [mem_zinbielQuasiCentroid_fin4_iff hp]
  refine ⟨hmp _, fun ⟨a, b, c, d, e, f, g⟩ i j k ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [a, b, c, d, e, f, g, fun t ↦ (h23 0 t k).1.1,
    fun t ↦ (h23 t 0 k).1.2, fun t ↦ (h23 0 t k).2.1, fun t ↦ (h23 t 0 k).2.2] <;> ring

private theorem mem_zinbielCentralDeriv_rows01_zero_iff {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 4 → R)} {γ : Fin 4 → Fin 4 → Fin 4 → R}
    (hp : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y) {φ : Module.End R (algRing Z)}
    (hmp : ∀ M : Matrix (Fin 4) (Fin 4) R, CdCond4 γ M → IsRows01Zero M)
    (h23 : ∀ i j k : Fin 4, (γ 2 j k = 0 ∧ γ i 2 k = 0) ∧ (γ 3 j k = 0 ∧ γ i 3 k = 0) := by
      intro _ _ _; simp) :
    φ ∈ zinbielCentralDeriv Z ↔ IsRows01Zero (endMatrixEquiv Z φ) := by
  rw [mem_zinbielCentralDeriv_fin4_iff hp]
  exact ⟨hmp _, fun h0 i j k ↦ by simp [h0 0 (Or.inl rfl), h0 1 (Or.inr rfl),
    (h23 i j k).1.1, (h23 i j k).1.2, (h23 i j k).2.1, (h23 i j k).2.2]⟩

private theorem finrank_eq_16_sub_of_pivots {k : ℕ}
    (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)) (S : Submodule ℂ (Module.End ℂ (algRing Z)))
    (piv : Fin k → Fin 4 × Fin 4) (ref : Fin k → Option (Fin 4 × Fin 4))
    (hiff : ∀ φ : Module.End ℂ (algRing Z), φ ∈ S ↔ ∀ m : Fin k, match ref m with
      | none => endMatrixEquiv Z φ (piv m).1 (piv m).2 = 0
      | some q => endMatrixEquiv Z φ (piv m).1 (piv m).2 = endMatrixEquiv Z φ q.1 q.2)
    (hpiv : Function.Injective piv := by decide)
    (hdisj : ∀ m q, ref m = some q → ∀ n, piv n ≠ q := by decide) :
    Module.finrank ℂ S = 16 - k := by
  let L : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun M m := match ref m with
        | none => M (piv m).1 (piv m).2 | some q => M (piv m).1 (piv m).2 - M q.1 q.2
      map_add' _ _ := by ext m; cases h : ref m <;> simp [h, add_sub_add_comm]
      map_smul' _ _ := by ext m; cases h : ref m <;> simp [h, mul_sub] }
  have hker φ : φ ∈ S ↔ L (endMatrixEquiv Z φ) = 0 := by
    rw [hiff, funext_iff]
    exact forall_congr' fun m ↦ by cases h : ref m <;> simp [L, h, sub_eq_zero]
  have hsurj : Function.Surjective L := fun v ↦
    ⟨fun i j ↦ ∑ n : Fin k, if piv n = (i, j) then v n else 0, funext fun m ↦ by
      have hd : (∑ n : Fin k, if piv n = ((piv m).1, (piv m).2) then v n else 0) = v m := by
        rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [hpiv.ne hnm]) (by simp)]; simp
      cases h : ref m with
      | none => simpa [L, h] using hd
      | some q => simpa [L, h, hd] using Finset.sum_eq_zero fun n _ ↦ by simp [hdisj m q h n]⟩
  let e : S ≃ₗ[ℂ] LinearMap.ker L :=
    { toFun φ := ⟨endMatrixEquiv Z φ.1, (hker φ.1).mp φ.2⟩
      invFun M := ⟨(endMatrixEquiv Z).symm M.1, (hker _).mpr (by simp)⟩
      left_inv _ := Subtype.ext (by simp), right_inv _ := Subtype.ext (by simp)
      map_add' _ _ := Subtype.ext (map_add _ _ _), map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hsum
  rw [e.finrank_eq]; omega

private theorem finrank_10 (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    (S : Submodule ℂ (Module.End ℂ (algRing Z))) (p : Fin 10 → Fin 4 × Fin 4)
    (q : Fin 10 → Option (Fin 4 × Fin 4))
    (hiff : ∀ φ : Module.End ℂ (algRing Z), φ ∈ S ↔ let M := endMatrixEquiv Z φ
      let eq m := match q m with
        | none => M (p m).1 (p m).2 = 0 | some r => M (p m).1 (p m).2 = M r.1 r.2
      eq 0 ∧ eq 1 ∧ eq 2 ∧ eq 3 ∧ eq 4 ∧ eq 5 ∧ eq 6 ∧ eq 7 ∧ eq 8 ∧ eq 9)
    (hp : Function.Injective p := by decide)
    (hd : ∀ m r, q m = some r → ∀ n, p n ≠ r := by decide) : Module.finrank ℂ S = 6 :=
  finrank_eq_16_sub_of_pivots Z S p q (fun φ ↦ (hiff φ).trans
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ m ↦ by fin_cases m <;> assumption,
      fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9⟩⟩) hp hd

private theorem finrank_qgamma_rows012_scalar (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    (hiff : ∀ {φ}, φ ∈ zinbielQuasiCentroid Z ↔ IsRows012Scalar (endMatrixEquiv Z φ)) :
    Module.finrank ℂ (zinbielQuasiCentroid Z) = 5 :=
  finrank_eq_16_sub_of_pivots Z _ ![(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0),
    (2, 1), (2, 3), (1, 1), (2, 2)] (fun m ↦ if m.1 < 9 then none else some (0, 0)) fun φ ↦
      (hiff.trans (isRows012Scalar_iff _)).trans
        ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ m ↦ by fin_cases m <;> assumption,
          fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10⟩⟩

private theorem finrank_qgamma_rows01_scalar (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    (hiff : ∀ {φ}, φ ∈ zinbielQuasiCentroid Z ↔ IsRows01Scalar (endMatrixEquiv Z φ)) :
    Module.finrank ℂ (zinbielQuasiCentroid Z) = 9 :=
  finrank_eq_16_sub_of_pivots Z _ ![(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (1, 1)]
    (fun m ↦ if m.1 < 6 then none else some (0, 0)) fun φ ↦
      (hiff.trans (isRows01Scalar_iff _)).trans
        ⟨fun ⟨a, b, c, d, e, f, g⟩ m ↦ by fin_cases m <;> assumption,
          fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩⟩

private theorem finrank_qgamma_rows012_free22 (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    (hiff : ∀ {φ : Module.End ℂ (algRing Z)}, φ ∈ zinbielQuasiCentroid Z ↔
      endMatrixEquiv Z φ 0 1 = 0 ∧ endMatrixEquiv Z φ 0 2 = 0 ∧ endMatrixEquiv Z φ 0 3 = 0 ∧
      endMatrixEquiv Z φ 1 0 = 0 ∧ endMatrixEquiv Z φ 1 2 = 0 ∧ endMatrixEquiv Z φ 1 3 = 0 ∧
      endMatrixEquiv Z φ 2 0 = 0 ∧ endMatrixEquiv Z φ 2 1 = 0 ∧ endMatrixEquiv Z φ 2 3 = 0 ∧
      endMatrixEquiv Z φ 1 1 = endMatrixEquiv Z φ 0 0) :
    Module.finrank ℂ (zinbielQuasiCentroid Z) = 6 :=
  finrank_10 Z _ ![(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (1, 1)]
    (fun m ↦ if m.1 < 9 then none else some (0, 0)) fun _ ↦ hiff

private theorem finrank_cd_rows012_zero (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    (hiff : ∀ {φ}, φ ∈ zinbielCentralDeriv Z ↔ IsRows012Zero (endMatrixEquiv Z φ)) :
    Module.finrank ℂ (zinbielCentralDeriv Z) = 4 :=
  finrank_eq_16_sub_of_pivots Z _ ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1),
    (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3)] (fun _ ↦ none) fun φ ↦
      (hiff.trans (isRows012Zero_iff _)).trans
        ⟨fun h m ↦ by fin_cases m <;> exact h _ (by decide) _,
         fun h r hr j ↦ by fin_cases r <;>
           [fin_cases j <;> [exact h 0; exact h 1; exact h 2; exact h 3];
            fin_cases j <;> [exact h 4; exact h 5; exact h 6; exact h 7];
            fin_cases j <;> [exact h 8; exact h 9; exact h 10; exact h 11]; exact absurd rfl hr]⟩

private theorem finrank_cd_rows01_zero (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ))
    (hiff : ∀ {φ}, φ ∈ zinbielCentralDeriv Z ↔ IsRows01Zero (endMatrixEquiv Z φ)) :
    Module.finrank ℂ (zinbielCentralDeriv Z) = 8 :=
  finrank_eq_16_sub_of_pivots Z _
    ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)] (fun _ ↦ none) fun φ ↦
      (hiff.trans (isRows01Zero_iff _)).trans
        ⟨fun h m ↦ by fin_cases m <;> exact h _ (by decide) _, fun h r hr j ↦ by
          rcases hr with rfl | rfl <;>
            [fin_cases j <;> [exact h 0; exact h 1; exact h 2; exact h 3];
             fin_cases j <;> [exact h 4; exact h 5; exact h 6; exact h 7]]⟩

private theorem small012 {R : Type*} [CommRing R] {Z : ZinbielAlgebra R (Fin 4 → R)}
    (hq : ∀ {φ}, φ ∈ zinbielQuasiCentroid Z ↔ IsRows012Scalar (endMatrixEquiv Z φ))
    (hcd : ∀ {φ}, φ ∈ zinbielCentralDeriv Z ↔ IsRows012Zero (endMatrixEquiv Z φ)) :
    IsSmallQuasiCentroidIndec Z :=
  isSmallQuasiCentroidIndec_of_endMatrixEquiv Z fun φ hφ ↦
    have ⟨a, b, c, d, e, f, g, h, l, m, n⟩ := hq.mp hφ
    ⟨endMatrixEquiv Z φ 0 0, hcd.mpr fun r hr j ↦ by
      simp only [endMatrixEquiv_sub_smul_id]; fin_cases r <;> first | exact absurd rfl hr |
        (fin_cases j <;> simp [a, b, c, d, e, f, g, h, l, m, n])⟩

private theorem small01 {R : Type*} [CommRing R] {Z : ZinbielAlgebra R (Fin 4 → R)}
    (hq : ∀ {φ}, φ ∈ zinbielQuasiCentroid Z ↔ IsRows01Scalar (endMatrixEquiv Z φ))
    (hcd : ∀ {φ}, φ ∈ zinbielCentralDeriv Z ↔ IsRows01Zero (endMatrixEquiv Z φ)) :
    IsSmallQuasiCentroidIndec Z :=
  isSmallQuasiCentroidIndec_of_endMatrixEquiv Z fun φ hφ ↦
    have ⟨a, b, c, d, e, f, g⟩ := hq.mp hφ
    ⟨endMatrixEquiv Z φ 0 0, hcd.mpr fun r hr j ↦ by
      simp only [endMatrixEquiv_sub_smul_id]
      rcases hr with rfl | rfl <;> fin_cases j <;> simp [a, b, c, d, g, e, f]⟩

private theorem small_indec {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)}
    (h1 : IsIndecomposable Z) (h2 : IsSmallQuasiCentroidIndec Z) : IsSmallQuasiCentroid Z :=
  (isSmallQuasiCentroid_iff_of_isIndecomposable Z h1).mpr h2

private theorem notSmallMat {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)} (hind : IsIndecomposable Z)
    {M : Matrix (Fin 4) (Fin 4) ℂ} (hq : (endMatrixEquiv Z).symm M ∈ zinbielQuasiCentroid Z)
    (hcd : ∀ {ψ}, ψ ∈ zinbielCentralDeriv Z ↔ IsRows012Zero (endMatrixEquiv Z ψ))
    (hbad : ∀ c : ℂ, ∃ r s : Fin 4, r ≠ 3 ∧ M r s ≠ (if r = s then c else 0)) :
    ¬ IsSmallQuasiCentroid Z := by
  rw [isSmallQuasiCentroid_iff_of_isIndecomposable Z hind, isSmallQuasiCentroidIndec_iff]
  intro hle; rcases Submodule.mem_sup.mp (hle hq) with ⟨ψ, hψ, θ, hθ, hsum⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hθ; obtain ⟨r, s, hr3, hne⟩ := hbad c
  have hrs := congrArg (fun f ↦ endMatrixEquiv Z f r s) (eq_sub_of_add_eq hsum)
  rw [(hcd.mp hψ) r hr3, endMatrixEquiv_sub_smul_id] at hrs
  exact hne (sub_eq_zero.mp (by simpa using hrs.symm))

private theorem notSmallDiag {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)} (hind : IsIndecomposable Z)
    (k : Fin 4) (hq : (endMatrixEquiv Z).symm (Matrix.single k k 1) ∈ zinbielQuasiCentroid Z)
    (hcd : ∀ {ψ}, ψ ∈ zinbielCentralDeriv Z ↔ IsRows012Zero (endMatrixEquiv Z ψ))
    (hk0 : k ≠ 0 := by decide) (hk3 : k ≠ 3 := by decide) : ¬ IsSmallQuasiCentroid Z :=
  notSmallMat hind hq hcd fun c ↦ if hc : c = 0 then ⟨k, k, hk3, by simp [Matrix.single, hc]⟩
    else ⟨0, 0, by decide, by simp [Matrix.single, hk0, Ne.symm hc]⟩

private theorem notSmallOff {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)} (hind : IsIndecomposable Z)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (r s : Fin 4)
    (hq : (endMatrixEquiv Z).symm M ∈ zinbielQuasiCentroid Z)
    (hcd : ∀ {ψ}, ψ ∈ zinbielCentralDeriv Z ↔ IsRows012Zero (endMatrixEquiv Z ψ))
    (hr3 : r ≠ 3 := by decide) (hrs : r ≠ s := by decide) (hMrs : M r s = 1 := by simp) :
    ¬ IsSmallQuasiCentroid Z :=
  notSmallMat hind hq hcd fun _ ↦ ⟨r, s, hr3, by simp [hrs, hMrs]⟩

private theorem isIndecomposable_fin4_t2_e3
    {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)} {γ : Fin 4 → Fin 4 → Fin 4 → ℂ}
    (hp : ∀ x y : Fin 4 → ℂ, Z.prec x y = structBil γ x y)
    (h01 : ∀ i j k, k ≠ 2 → k ≠ 3 → γ i j k = 0 := by intro _ _ _ h2 h3; simp [h2, h3])
    (h2 : ∀ i j k, (j = 2 ∨ j = 3) → k ≠ 3 → γ i j k = 0 := by
      intro _ _ _ hj hc; rcases hj with rfl | rfl <;> simp [hc])
    (h3 : ∀ k p, γ k 3 p = 0 := by intro _ _; simp)
    (hcen : ∀ w : algRing Z,
      (∀ i p, w.val 0 * γ 0 i p + w.val 1 * γ 1 i p + w.val 2 * γ 2 i p + w.val 3 * γ 3 i p = 0) →
      (∀ i p, γ i 0 p * w.val 0 + γ i 1 p * w.val 1 + γ i 2 p * w.val 2 + γ i 3 p * w.val 3 = 0) →
      w.val 0 = 0 ∧ w.val 1 = 0 ∧ w.val 2 = 0) :
    IsIndecomposable Z :=
  isIndecomposable_of_nilpotent_center_le_span Z (isZinbielNilpotent_of_fin4_t2 hp h01 h2 h3)
    ⟨structBasis Z 3, fin4_center_le_span_e3 Z fun w hw ↦
      hcen w (center_mul_left_fin4 hp hw) (center_mul_right_fin4 hp hw)⟩

private theorem fin4_basis_mem_mul_of_single
    {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)} {γ : Fin 4 → Fin 4 → Fin 4 → ℂ}
    (hp : ∀ x y : Fin 4 → ℂ, Z.prec x y = structBil γ x y) (i j k : Fin 4)
    (h1 : γ i j k = 1) (h0 : ∀ m, m ≠ k → γ i j m = 0) :
    structBasis Z k ∈ NonAssocAlgebra.mulSubmodule ℂ (⊤ : Submodule ℂ (algRing Z)) ⊤ := by
  rw [show structBasis Z k = structBasis Z i * structBasis Z j from by
    ext m; simp only [LinearMap.BilinAlg.mul_val, hp, structBasis_val, structBil_basis,
      Pi.single_apply]; rcases eq_or_ne m k with rfl | hm <;> [simp [h1]; simp [h0 m hm, hm]]]
  exact NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top

private theorem isIndecomposable_fin4_out23
    {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)} {γ : Fin 4 → Fin 4 → Fin 4 → ℂ}
    (hp : ∀ x y : Fin 4 → ℂ, Z.prec x y = structBil γ x y)
    (i₂ j₂ i₃ j₃ k : Fin 4) (c : ℂ) (hc : c ≠ 0) (h21 : γ i₂ j₂ 2 = 1) (h31 : γ i₃ j₃ 3 = 1)
    (hann2 : ∀ i p, γ 2 i p = 0 ∧ γ i 2 p = 0 := by intro _ _; simp)
    (hann3 : ∀ i p, γ 3 i p = 0 ∧ γ i 3 p = 0 := by intro _ _; simp)
    (h20 : ∀ m, m ≠ 2 → γ i₂ j₂ m = 0 := by intro _ hm; simp [hm])
    (h30 : ∀ m, m ≠ 3 → γ i₃ j₃ m = 0 := by intro _ hm; simp [hm])
    (hdet : ∀ i j : Fin 4, γ i j k - γ j i k =
      if i = 0 ∧ j = 1 then c else if i = 1 ∧ j = 0 then -c else 0) :
    IsIndecomposable Z := by
  refine isIndecomposable_of_fin4_center_and_det Z (fin4_center_of_ann_basis hp 2 hann2)
    (fin4_center_of_ann_basis hp 3 hann3) (fin4_basis_mem_mul_of_single hp i₂ j₂ 2 h21 h20)
    (fin4_basis_mem_mul_of_single hp i₃ j₃ 3 h31 h30) fun u v huv hvu ↦ ?_
  have hmul (x y : algRing Z) (hxy : x * y = 0) :
      ∑ i : Fin 4, ∑ j : Fin 4, x.val i * y.val j * γ i j k = 0 := by
    simpa [LinearMap.BilinAlg.mul_val, hp, structBil_apply] using congrArg (·.val k) hxy
  have hsub := congrArg₂ (· - ·) (hmul u v huv) (hmul v u hvu)
  rw [sub_zero, Finset.sum_comm (f := fun i j ↦ v.val i * u.val j * γ i j k),
    ← Finset.sum_sub_distrib] at hsub
  exact (mul_eq_zero.mp (by rw [← (show ∑ i : Fin 4, ∑ j : Fin 4, u.val i * v.val j *
    (γ i j k - γ j i k) = 0 by simpa [← Finset.sum_sub_distrib, sub_mul, mul_left_comm,
      mul_comm] using hsub)]; simp [Fin.sum_univ_four, hdet]; ring)).resolve_left hc

private theorem frp {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)} {a b : ℕ} {P : Prop}
    (h : Module.finrank ℂ (zinbielQuasiCentroid Z) = a) (hP : P) (hne : a ≠ b := by decide) :
    Module.finrank ℂ (zinbielQuasiCentroid Z) = a ∧
      Module.finrank ℂ (zinbielQuasiCentroid Z) ≠ b ∧ P := ⟨h, h ▸ hne, hP⟩

end Helpers

section FourDimQuasiCentroids

/-- `QΓ(Z₄⁰) = End(Z₄⁰)` over any commutative ring `R`. -/
theorem zinbielQuasiCentroid_z4Zero (R : Type*) [CommRing R] :
    zinbielQuasiCentroid (z4Zero R) = ⊤ := eq_top_iff.mpr fun φ _ ↦
  (mem_zinbielQuasiCentroid_fin4_iff (z4Zero_prec_apply R) φ).mpr fun _ _ _ ↦ by simp

/-- `C_d(Z₄⁰) = End(Z₄⁰)` over any commutative ring `R`. -/
theorem zinbielCentralDeriv_z4Zero (R : Type*) [CommRing R] :
    zinbielCentralDeriv (z4Zero R) = ⊤ :=
  (isSmallQuasiCentroid_of_zero_mul (z4Zero R) (z4Zero_mul_eq_zero R)).1

/-- `dim QΓ(Z₄⁰) = 16` over `ℂ`. -/
theorem finrank_zinbielQuasiCentroid_z4Zero :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Zero ℂ)) = 16 := by
  rw [zinbielQuasiCentroid_z4Zero ℂ, finrank_top,
    (endMatrixEquiv (z4Zero ℂ)).toLinearEquiv.finrank_eq, Module.finrank_matrix]; norm_num

/-- `dim C_d(Z₄⁰) = 16` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Zero :
    Module.finrank ℂ (zinbielCentralDeriv (z4Zero ℂ)) = 16 := by
  rw [zinbielCentralDeriv_z4Zero ℂ, finrank_top,
    (endMatrixEquiv (z4Zero ℂ)).toLinearEquiv.finrank_eq, Module.finrank_matrix]; norm_num

/-- `Z₄⁰` is decomposable (`U = ℂ e₀`, `V = span {e₁, e₂, e₃}`). -/
theorem not_isIndecomposable_z4Zero : ¬ IsIndecomposable (z4Zero ℂ) := by
  rw [isIndecomposable_iff, not_not]
  let p0 : algRing (z4Zero ℂ) →ₗ[ℂ] ℂ := ⟨⟨(·.val 0), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hid (W : _) : IsZinbielIdeal (z4Zero ℂ) W :=
    ⟨fun _ _ _ ↦ by simp [z4Zero_mul_eq_zero], fun _ _ _ ↦ by simp [z4Zero_mul_eq_zero]⟩
  refine ⟨Submodule.span ℂ {structBasis (z4Zero ℂ) 0}, LinearMap.ker p0, hid _, hid _,
    basis_ne_bot_of_mem 0 (Submodule.subset_span rfl), basis_ne_bot_of_mem 1 (by simp [p0]),
    isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr fun _ hxU hxV ↦
      (Submodule.mem_span_singleton.mp hxU).elim fun c hc ↦
        hc ▸ by simp [show c = 0 by simpa [p0, ← hc] using hxV],
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr
        ⟨x.val 0 • structBasis (z4Zero ℂ) 0, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
         x - x.val 0 • structBasis (z4Zero ℂ) 0, by simp [p0], add_sub_cancel _ x⟩)⟩⟩

/-- `Z₄⁰` satisfies `IsSmallQuasiCentroidIndec` over any commutative ring `R`. -/
theorem isSmallQuasiCentroidIndec_z4Zero (R : Type*) [CommRing R] :
    IsSmallQuasiCentroidIndec (z4Zero R) := by
  simp [isSmallQuasiCentroidIndec_iff, zinbielQuasiCentroid_z4Zero, zinbielCentralDeriv_z4Zero]

/-- `Z₄⁰` satisfies `IsSmallQuasiCentroid` over any commutative ring `R`. -/
theorem isSmallQuasiCentroid_z4Zero (R : Type*) [CommRing R] : IsSmallQuasiCentroid (z4Zero R) :=
  (isSmallQuasiCentroid_of_zero_mul (z4Zero R) (z4Zero_mul_eq_zero R)).2

/-- Exact matrix characterization of `QΓ(Z₄¹)` (`2 ≠ 0`): rows `0, 1, 2` act as `c • I₃`. -/
theorem mem_zinbielQuasiCentroid_z4One_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z4One K))} :
    φ ∈ zinbielQuasiCentroid (z4One K) ↔ IsRows012Scalar (endMatrixEquiv (z4One K) φ) :=
  mem_zinbielQuasiCentroid_rows012_scalar_iff (z4One_prec_apply K) fun M h ↦
    have h10 : M 1 0 = 0 := eq_of_lin2 (-1) 0 (h 0 0 2) rfl (by simp; ring)
    ⟨neg_eq_zero.mp (by simpa using h 1 0 1), by simpa using h 0 2 1, by simpa using h 0 3 1,
      h10, by simpa using h 0 2 2, by simpa using h 0 3 2,
      eq_of_comb (-1) 0 (h 0 0 3) rfl (by simp; ring),
      eq_of_lin2 1 3 (h 0 1 3) h10 (by simp; ring), by simpa using h 0 3 3,
      eq_of_neg_add (by simpa using h 0 1 2), eq_of_neg_add (by simpa using h 0 2 3)⟩

/-- Exact matrix characterization of `C_d(Z₄¹)`: rows `0, 1, 2` are zero. -/
theorem mem_zinbielCentralDeriv_z4One_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4One R))} :
    φ ∈ zinbielCentralDeriv (z4One R) ↔ IsRows012Zero (endMatrixEquiv (z4One R) φ) :=
  mem_zinbielCentralDeriv_rows012_zero_iff (z4One_prec_apply R) fun M h r hr j ↦
    have r0 (k : Fin 4) : M 0 k = 0 := by simpa using (h k 0 1).1
    have r1 (k : Fin 4) : M 1 k = 0 := by simpa [r0 k] using (h 0 k 2).2
    by fin_cases r; exacts [r0 j, r1 j, by simpa [r0 j, r1 j] using (h 0 j 3).2, absurd rfl hr]

/-- `dim QΓ(Z₄¹) = 5` over `ℂ` (refuting `dim = 10` in `Theorem 4.8`). -/
theorem finrank_zinbielQuasiCentroid_z4One :
    Module.finrank ℂ (zinbielQuasiCentroid (z4One ℂ)) = 5 :=
  finrank_qgamma_rows012_scalar (z4One ℂ) (mem_zinbielQuasiCentroid_z4One_iff ℂ)

/-- `dim C_d(Z₄¹) = 4` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4One :
    Module.finrank ℂ (zinbielCentralDeriv (z4One ℂ)) = 4 :=
  finrank_cd_rows012_zero (z4One ℂ) (mem_zinbielCentralDeriv_z4One_iff ℂ)

private theorem isZinbielNilpotent_z4One : IsZinbielNilpotent (z4One ℂ) :=
  (isZinbielNilpotent_iff (z4One ℂ)).mpr ⟨5, by omega, by
    let hp := z4One_prec_apply ℂ
    have h2 := zinbielPower_coord_zero_step hp 1 (fun _ ↦ False) (· = 0) (fun _ _ _ h ↦ h.elim)
      fun _ _ _ hk ↦ Or.inr (by subst hk; simp)
    have h3 := zinbielPower_coord_zero_step hp 2 (· = 0) (fun k ↦ k = 0 ∨ k = 1) h2 fun _ j k hk ↦
      if hj : j = 0 then Or.inl hj else Or.inr (by rcases hk with rfl | rfl <;> simp [hj])
    have h4 := zinbielPower_coord_zero_step hp 3 (fun j ↦ j = 0 ∨ j = 1) (· ≠ 3) h3
      fun _ j k hc ↦ if hj : j = 0 ∨ j = 1 then Or.inl hj else Or.inr <| by
        obtain ⟨h0, h1⟩ := not_or.mp hj
        fin_cases k <;> first | exact absurd rfl hc | simp [h0, h1]
    exact zinbielPower_eq_bot_of_coord_zero hp 4 (· ≠ 3) h4 fun _ j _ ↦
      if hj : j = 3 then Or.inr (by subst hj; simp) else Or.inl hj⟩

/-- `Z₄¹` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z4One : IsIndecomposable (z4One ℂ) :=
  isIndecomposable_of_nilpotent_center_le_span (z4One ℂ) isZinbielNilpotent_z4One
    ⟨structBasis (z4One ℂ) 3, fin4_center_le_span_e3 (z4One ℂ) fun w hw ↦
      have hc := center_mul_left_fin4 (z4One_prec_apply ℂ) hw
      have h0 : w.val 0 = 0 := by simpa using hc 0 1
      have h1 : w.val 1 = 0 := by simpa [h0] using hc 0 2
      ⟨h0, h1, by simpa [h0, h1] using hc 0 3⟩⟩

/-- `Z₄¹` satisfies `IsSmallQuasiCentroidIndec` over any field `K` (`2 ≠ 0`). -/
theorem isSmallQuasiCentroidIndec_z4One (K : Type*) [Field K] [NeZero (2 : K)] :
    IsSmallQuasiCentroidIndec (z4One K) :=
  small012 (mem_zinbielQuasiCentroid_z4One_iff K) (mem_zinbielCentralDeriv_z4One_iff K)

/-- `Z₄¹` satisfies `IsSmallQuasiCentroid` over `ℂ`. -/
theorem isSmallQuasiCentroid_z4One : IsSmallQuasiCentroid (z4One ℂ) :=
  small_indec isIndecomposable_z4One (isSmallQuasiCentroidIndec_z4One ℂ)

/-- Exact matrix characterization of `QΓ(Z₄⁴)` (`2 ≠ 0`): rows `0, 1, 2` act as `c • I₃`. -/
theorem mem_zinbielQuasiCentroid_z4Four_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z4Four K))} :
    φ ∈ zinbielQuasiCentroid (z4Four K) ↔ IsRows012Scalar (endMatrixEquiv (z4Four K) φ) :=
  mem_zinbielQuasiCentroid_rows012_scalar_iff (z4Four_prec_apply K) fun _ h ↦
    ⟨eq_of_comb (-1) 0 (h 1 1 2) rfl (by simp; ring), neg_eq_zero.mp (by simpa using h 1 2 2),
     neg_eq_zero.mp (by simpa using h 1 3 2), eq_of_comb 1 0 (h 0 0 2) rfl (by simp; ring),
     by simpa using h 0 2 2, by simpa using h 0 3 2, by simpa using h 0 0 3,
     by simpa using h 0 1 3, by simpa using h 0 3 3, eq_of_neg_add (by simpa using h 0 1 2),
     eq_of_neg_add (by simpa using h 0 2 3)⟩

/-- Exact matrix characterization of `C_d(Z₄⁴)`: rows `0, 1, 2` are zero. -/
theorem mem_zinbielCentralDeriv_z4Four_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Four R))} :
    φ ∈ zinbielCentralDeriv (z4Four R) ↔ IsRows012Zero (endMatrixEquiv (z4Four R) φ) :=
  mem_zinbielCentralDeriv_rows012_zero_iff (z4Four_prec_apply R) fun _ h r hr j ↦ by
    fin_cases r; exacts [neg_eq_zero.mp (by simpa using (h 1 j 2).2),
      by simpa using (h 0 j 2).2, by simpa using (h 0 j 3).2, absurd rfl hr]

/-- `dim QΓ(Z₄⁴) = 5` over `ℂ` (refuting `dim = 6` in `Theorem 4.8`). -/
theorem finrank_zinbielQuasiCentroid_z4Four :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Four ℂ)) = 5 :=
  finrank_qgamma_rows012_scalar (z4Four ℂ) (mem_zinbielQuasiCentroid_z4Four_iff ℂ)

/-- `dim C_d(Z₄⁴) = 4` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Four :
    Module.finrank ℂ (zinbielCentralDeriv (z4Four ℂ)) = 4 :=
  finrank_cd_rows012_zero (z4Four ℂ) (mem_zinbielCentralDeriv_z4Four_iff ℂ)

/-- `Z₄⁴` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z4Four : IsIndecomposable (z4Four ℂ) :=
  isIndecomposable_fin4_t2_e3 (z4Four_prec_apply ℂ) (hcen := fun _ _ hr ↦
    ⟨neg_eq_zero.mp (by simpa using hr 1 2), by simpa using hr 0 2, by simpa using hr 0 3⟩)

/-- `Z₄⁴` satisfies `IsSmallQuasiCentroidIndec` over any field `K` (`2 ≠ 0`). -/
theorem isSmallQuasiCentroidIndec_z4Four (K : Type*) [Field K] [NeZero (2 : K)] :
    IsSmallQuasiCentroidIndec (z4Four K) :=
  small012 (mem_zinbielQuasiCentroid_z4Four_iff K) (mem_zinbielCentralDeriv_z4Four_iff K)

/-- `Z₄⁴` satisfies `IsSmallQuasiCentroid` over `ℂ` (refuting "not small" in `Theorem 4.8`). -/
theorem isSmallQuasiCentroid_z4Four : IsSmallQuasiCentroid (z4Four ℂ) :=
  small_indec isIndecomposable_z4Four (isSmallQuasiCentroidIndec_z4Four ℂ)

/-- Exact matrix characterization of `QΓ(Z₄⁵)` (`2 ≠ 0`): rows `0, 1, 2` act as `c • I₃`. -/
theorem mem_zinbielQuasiCentroid_z4Five_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z4Five K))} :
    φ ∈ zinbielQuasiCentroid (z4Five K) ↔ IsRows012Scalar (endMatrixEquiv (z4Five K) φ) :=
  mem_zinbielQuasiCentroid_rows012_scalar_iff (z4Five_prec_apply K) fun M h ↦
    have h10 : M 1 0 = 0 := neg_eq_zero.mp (by simpa using h 1 0 3)
    ⟨eq_of_comb (-1) 0 (h 1 1 2) rfl (by simp; ring), neg_eq_zero.mp (by simpa using h 1 2 2),
     neg_eq_zero.mp (by simpa using h 1 3 2), h10, by simpa using h 0 2 2, by simpa using h 0 3 2,
     by simpa using h 0 0 3, eq_of_lin2 1 1 (h 0 1 3) h10 (by simp), by simpa using h 0 3 3,
     eq_of_neg_add (by simpa using h 0 1 2), eq_of_neg_add (by simpa using h 0 2 3)⟩

/-- Exact matrix characterization of `C_d(Z₄⁵)`: rows `0, 1, 2` are zero. -/
theorem mem_zinbielCentralDeriv_z4Five_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Five R))} :
    φ ∈ zinbielCentralDeriv (z4Five R) ↔ IsRows012Zero (endMatrixEquiv (z4Five R) φ) :=
  mem_zinbielCentralDeriv_rows012_zero_iff (z4Five_prec_apply R) fun _ h r hr j ↦ by
    fin_cases r; exacts [neg_eq_zero.mp (by simpa using (h 1 j 2).2),
      by simpa using (h 0 j 2).2, by simpa using (h 0 j 3).2, absurd rfl hr]

/-- `dim QΓ(Z₄⁵) = 5` over `ℂ` (refuting `dim = 6` in `Theorem 4.8`). -/
theorem finrank_zinbielQuasiCentroid_z4Five :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Five ℂ)) = 5 :=
  finrank_qgamma_rows012_scalar (z4Five ℂ) (mem_zinbielQuasiCentroid_z4Five_iff ℂ)

/-- `dim C_d(Z₄⁵) = 4` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Five :
    Module.finrank ℂ (zinbielCentralDeriv (z4Five ℂ)) = 4 :=
  finrank_cd_rows012_zero (z4Five ℂ) (mem_zinbielCentralDeriv_z4Five_iff ℂ)

/-- `Z₄⁵` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z4Five : IsIndecomposable (z4Five ℂ) :=
  isIndecomposable_fin4_t2_e3 (z4Five_prec_apply ℂ) (hcen := fun _ _ hr ↦
    ⟨neg_eq_zero.mp (by simpa using hr 1 2), by simpa using hr 0 2, by simpa using hr 0 3⟩)

/-- `Z₄⁵` satisfies `IsSmallQuasiCentroidIndec` over any field `K` (`2 ≠ 0`). -/
theorem isSmallQuasiCentroidIndec_z4Five (K : Type*) [Field K] [NeZero (2 : K)] :
    IsSmallQuasiCentroidIndec (z4Five K) :=
  small012 (mem_zinbielQuasiCentroid_z4Five_iff K) (mem_zinbielCentralDeriv_z4Five_iff K)

/-- `Z₄⁵` satisfies `IsSmallQuasiCentroid` over `ℂ` (refuting `Corollary 4.10(i)-(ii)`). -/
theorem isSmallQuasiCentroid_z4Five : IsSmallQuasiCentroid (z4Five ℂ) :=
  small_indec isIndecomposable_z4Five (isSmallQuasiCentroidIndec_z4Five ℂ)

/-- Exact matrix characterization of `QΓ(Z₄²)` over any field `K` (`2 ≠ 0`). -/
theorem mem_zinbielQuasiCentroid_z4Two_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z4Two K))} : φ ∈ zinbielQuasiCentroid (z4Two K) ↔
      endMatrixEquiv (z4Two K) φ 0 1 = 0 ∧ endMatrixEquiv (z4Two K) φ 0 2 = 0 ∧
      endMatrixEquiv (z4Two K) φ 0 3 = 0 ∧ endMatrixEquiv (z4Two K) φ 1 2 = 0 ∧
      endMatrixEquiv (z4Two K) φ 1 3 = 0 ∧ endMatrixEquiv (z4Two K) φ 2 1 = 0 ∧
      endMatrixEquiv (z4Two K) φ 2 3 = 0 ∧
      endMatrixEquiv (z4Two K) φ 1 0 = endMatrixEquiv (z4Two K) φ 2 0 ∧
      endMatrixEquiv (z4Two K) φ 1 1 = endMatrixEquiv (z4Two K) φ 0 0 ∧
      endMatrixEquiv (z4Two K) φ 2 2 = endMatrixEquiv (z4Two K) φ 0 0 := by
  rw [mem_zinbielQuasiCentroid_fin4_iff (z4Two_prec_apply K)]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ k₁ k₂ k₃ ↦ ?_⟩
  · generalize endMatrixEquiv (z4Two K) φ = M at h ⊢
    have h23 : M 2 3 = 0 := eq_of_comb (-1) 0 (h 3 0 3) rfl (by simp; ring)
    have h21 : M 2 1 = 0 := eq_of_comb (-1) 0 (h 1 0 3) rfl (by simp; ring)
    have h22 : M 2 2 = M 0 0 := eq_of_comb (-1) 0 (h 2 0 3) rfl (by simp; ring)
    exact ⟨by simpa using h 0 1 2, by simpa using h 0 2 2, by simpa using h 0 3 2,
      eq_of_lin2 1 (-1) (h 0 2 3) (sub_eq_zero.mpr h22) (by simp),
      eq_of_lin2 1 (-1) (h 0 3 3) h23 (by simp), h21, h23,
      eq_of_lin2 1 0 (h 0 0 3) rfl (by simp; ring),
      eq_of_lin2 1 (-1) (h 0 1 3) h21 (by simp; ring), h22⟩
  · fin_cases k₃ <;> [simp; simp; (fin_cases k₁ <;> fin_cases k₂ <;> simp [a, b, c]);
      (fin_cases k₁ <;> fin_cases k₂ <;> simp [a, b, c, d, e, f, g, h, i, j] <;> ring)]

/-- Exact matrix characterization of `C_d(Z₄²)` (`2 ≠ 0`): rows `0, 1, 2` are zero. -/
theorem mem_zinbielCentralDeriv_z4Two_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z4Two K))} :
    φ ∈ zinbielCentralDeriv (z4Two K) ↔ IsRows012Zero (endMatrixEquiv (z4Two K) φ) :=
  mem_zinbielCentralDeriv_rows012_zero_iff (z4Two_prec_apply K) fun M h r hr j ↦
    have r2 (k : Fin 4) : M 2 k = 0 := eq_of_comb 1 0 (h k 0 3).1 rfl (by simp; ring)
    by fin_cases r; exacts [by simpa using (h 0 j 2).2,
      eq_of_lin2 1 (-1) (h 0 j 3).2 (r2 j) (by simp), r2 j, absurd rfl hr]

/-- `dim QΓ(Z₄²) = 6` over `ℂ` (refuting `dim = 9` in `Theorem 4.8`). -/
theorem finrank_zinbielQuasiCentroid_z4Two :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Two ℂ)) = 6 :=
  finrank_10 (z4Two ℂ) _
    ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 1), (2, 3), (1, 0), (1, 1), (2, 2)]
    (fun m ↦ if m.1 < 7 then none else if m.1 = 7 then some (2, 0) else some (0, 0))
    fun _ ↦ mem_zinbielQuasiCentroid_z4Two_iff ℂ

/-- `dim C_d(Z₄²) = 4` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Two :
    Module.finrank ℂ (zinbielCentralDeriv (z4Two ℂ)) = 4 :=
  finrank_cd_rows012_zero (z4Two ℂ) (mem_zinbielCentralDeriv_z4Two_iff ℂ)

/-- `Z₄²` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z4Two : IsIndecomposable (z4Two ℂ) :=
  isIndecomposable_fin4_t2_e3 (z4Two_prec_apply ℂ) (hcen := fun w hl hr ↦
    have h2 : w.val 2 = 0 := eq_of_comb 1 0 (hl 0 3) rfl (by simp; ring)
    ⟨by simpa using hl 0 2, eq_of_lin2 1 (-1) (hr 0 3) h2 (by simp), h2⟩)

/-- `Z₄²` does not have a small quasi-centroid over `ℂ` (refuting `Corollary 4.10(i)`). -/
theorem not_isSmallQuasiCentroid_z4Two : ¬ IsSmallQuasiCentroid (z4Two ℂ) :=
  notSmallOff isIndecomposable_z4Two (Matrix.single 1 0 1 + Matrix.single 2 0 1) 1 0
    ((mem_zinbielQuasiCentroid_z4Two_iff ℂ).mpr (by simp [Matrix.single]))
    (mem_zinbielCentralDeriv_z4Two_iff ℂ)

/-- Exact matrix characterization of `QΓ(Z₄³)` over any field `K` (`2 ≠ 0`). -/
theorem mem_zinbielQuasiCentroid_z4Three_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z4Three K))} : φ ∈ zinbielQuasiCentroid (z4Three K) ↔
      endMatrixEquiv (z4Three K) φ 0 1 = 0 ∧ endMatrixEquiv (z4Three K) φ 0 2 = 0 ∧
      endMatrixEquiv (z4Three K) φ 0 3 = 0 ∧ endMatrixEquiv (z4Three K) φ 1 0 = 0 ∧
      endMatrixEquiv (z4Three K) φ 1 2 = 0 ∧ endMatrixEquiv (z4Three K) φ 1 3 = 0 ∧
      endMatrixEquiv (z4Three K) φ 2 0 = 0 ∧ endMatrixEquiv (z4Three K) φ 2 1 = 0 ∧
      endMatrixEquiv (z4Three K) φ 2 3 = 0 ∧
      endMatrixEquiv (z4Three K) φ 2 2 = endMatrixEquiv (z4Three K) φ 0 0 := by
  rw [mem_zinbielQuasiCentroid_fin4_iff (z4Three_prec_apply K)]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ k₁ k₂ k₃ ↦ ?_⟩
  · generalize endMatrixEquiv (z4Three K) φ = M at h ⊢
    have h01 : M 0 1 = 0 := by simpa using h 0 1 2
    have h21 : M 2 1 = 0 := eq_of_lin2 (-1) (-1) (h 0 1 3) (h 1 0 3) (by simp; ring)
    exact ⟨h01, by simpa using h 0 2 2, by simpa using h 0 3 2,
      eq_of_lin2 (-1) 1 (h 0 1 3) h21 (by simp), eq_of_lin2 1 1 (h 1 2 3) h01 (by simp),
      by simpa using h 1 3 3, eq_of_lin2 (-1) 0 (h 0 0 3) rfl (by simp; ring), h21,
      eq_of_comb (-1) 0 (h 3 0 3) rfl (by simp; ring),
      eq_of_comb (-1) 0 (h 2 0 3) rfl (by simp; ring)⟩
  · fin_cases k₃ <;> [simp; simp; (fin_cases k₁ <;> fin_cases k₂ <;> simp [a, b, c]);
      (fin_cases k₁ <;> fin_cases k₂ <;> simp [a, b, c, d, e, f, g, h, i, j]; ring)]

/-- Exact matrix characterization of `C_d(Z₄³)`: rows `0, 1, 2` are zero. -/
theorem mem_zinbielCentralDeriv_z4Three_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Three R))} :
    φ ∈ zinbielCentralDeriv (z4Three R) ↔ IsRows012Zero (endMatrixEquiv (z4Three R) φ) :=
  mem_zinbielCentralDeriv_rows012_zero_iff (z4Three_prec_apply R) fun _ h r hr j ↦ by
    fin_cases r; exacts [by simpa using (h 0 j 2).2, by simpa using (h 1 j 3).2,
      by simpa using (h 0 j 3).2, absurd rfl hr]

/-- `dim QΓ(Z₄³) = 6` over `ℂ` (refuting `dim = 7` in `Theorem 4.8`). -/
theorem finrank_zinbielQuasiCentroid_z4Three :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Three ℂ)) = 6 :=
  finrank_10 (z4Three ℂ) _
    ![(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (2, 2)]
    (fun m ↦ if m.1 < 9 then none else some (0, 0)) fun _ ↦ mem_zinbielQuasiCentroid_z4Three_iff ℂ

/-- `dim C_d(Z₄³) = 4` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Three :
    Module.finrank ℂ (zinbielCentralDeriv (z4Three ℂ)) = 4 :=
  finrank_cd_rows012_zero (z4Three ℂ) (mem_zinbielCentralDeriv_z4Three_iff ℂ)

/-- `Z₄³` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z4Three : IsIndecomposable (z4Three ℂ) :=
  isIndecomposable_fin4_t2_e3 (z4Three_prec_apply ℂ) (hcen := fun _ hl hr ↦
    ⟨by simpa using hl 0 2, by simpa using hl 1 3, by simpa using hr 0 3⟩)

/-- `Z₄³` does not have a small quasi-centroid over `ℂ` (refuting "small" in `Theorem 4.8`). -/
theorem not_isSmallQuasiCentroid_z4Three : ¬ IsSmallQuasiCentroid (z4Three ℂ) :=
  notSmallDiag isIndecomposable_z4Three 1 ((mem_zinbielQuasiCentroid_z4Three_iff ℂ).mpr
    (by simp [Matrix.single])) (mem_zinbielCentralDeriv_z4Three_iff ℂ)

/-- Exact matrix characterization of `QΓ(Z₄⁶)` over any field `K` (`2 ≠ 0`). -/
theorem mem_zinbielQuasiCentroid_z4Six_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z4Six K))} :
    φ ∈ zinbielQuasiCentroid (z4Six K) ↔ IsRows01Scalar (endMatrixEquiv (z4Six K) φ) :=
  mem_zinbielQuasiCentroid_rows01_scalar_iff (z4Six_prec_apply K) fun M h ↦
    have h10 : M 1 0 = 0 := eq_of_comb 1 0 (h 0 0 2) rfl (by simp; ring)
    ⟨eq_of_comb (-1) 0 (h 1 1 2) rfl (by simp; ring), by simpa using h 0 2 3,
      by simpa using h 0 3 3, h10, by simpa using h 1 2 3, by simpa using h 1 3 3,
      eq_of_lin2 1 (-2) (h 0 1 2) h10 (by simp; ring)⟩

/-- Exact matrix characterization of `C_d(Z₄⁶)`: rows `0, 1` are zero. -/
theorem mem_zinbielCentralDeriv_z4Six_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Six R))} :
    φ ∈ zinbielCentralDeriv (z4Six R) ↔ IsRows01Zero (endMatrixEquiv (z4Six R) φ) :=
  mem_zinbielCentralDeriv_rows01_zero_iff (z4Six_prec_apply R) fun M h r hr j ↦ by
    rcases hr with rfl | rfl <;> [simpa using (h 0 j 3).2; simpa using (h 1 j 3).2]

/-- `dim QΓ(Z₄⁶) = 9` over `ℂ`. -/
theorem finrank_zinbielQuasiCentroid_z4Six :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Six ℂ)) = 9 :=
  finrank_qgamma_rows01_scalar (z4Six ℂ) (mem_zinbielQuasiCentroid_z4Six_iff ℂ)

/-- `dim C_d(Z₄⁶) = 8` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Six :
    Module.finrank ℂ (zinbielCentralDeriv (z4Six ℂ)) = 8 :=
  finrank_cd_rows01_zero (z4Six ℂ) (mem_zinbielCentralDeriv_z4Six_iff ℂ)

/-- `Z₄⁶` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z4Six : IsIndecomposable (z4Six ℂ) :=
  isIndecomposable_fin4_out23 (z4Six_prec_apply ℂ) 0 1 0 0 2 2 two_ne_zero (by simp) (by simp)
    (hdet := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> ring)

/-- `Z₄⁶` satisfies `IsSmallQuasiCentroidIndec` over any field `K` (`2 ≠ 0`). -/
theorem isSmallQuasiCentroidIndec_z4Six (K : Type*) [Field K] [NeZero (2 : K)] :
    IsSmallQuasiCentroidIndec (z4Six K) :=
  small01 (mem_zinbielQuasiCentroid_z4Six_iff K) (mem_zinbielCentralDeriv_z4Six_iff K)

/-- `Z₄⁶` satisfies `IsSmallQuasiCentroid` over `ℂ` (refuting "not small" in `Theorem 4.8`). -/
theorem isSmallQuasiCentroid_z4Six : IsSmallQuasiCentroid (z4Six ℂ) :=
  small_indec isIndecomposable_z4Six (isSmallQuasiCentroidIndec_z4Six ℂ)

/-- Exact matrix characterization of `QΓ(Z₄⁷)` over any commutative ring `R`. -/
theorem mem_zinbielQuasiCentroid_z4Seven_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Seven R))} :
    φ ∈ zinbielQuasiCentroid (z4Seven R) ↔ IsRows01Scalar (endMatrixEquiv (z4Seven R) φ) :=
  mem_zinbielQuasiCentroid_rows01_scalar_iff (z4Seven_prec_apply R) fun M h ↦
    have h10 : M 1 0 = 0 := neg_eq_zero.mp (by simpa using h 0 0 2)
    ⟨by simpa using h 1 1 3, by simpa using h 1 2 3, by simpa using h 1 3 3, h10,
      by simpa using h 0 2 2, by simpa using h 0 3 2,
      eq_of_lin2 1 (-1) (h 0 1 2) h10 (by simp; ring)⟩

/-- Exact matrix characterization of `C_d(Z₄⁷)`: rows `0, 1` are zero. -/
theorem mem_zinbielCentralDeriv_z4Seven_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Seven R))} :
    φ ∈ zinbielCentralDeriv (z4Seven R) ↔ IsRows01Zero (endMatrixEquiv (z4Seven R) φ) :=
  mem_zinbielCentralDeriv_rows01_zero_iff (z4Seven_prec_apply R) fun M h r hr j ↦ by
    rcases hr with rfl | rfl <;> [simpa using (h 1 j 3).2; simpa using (h 0 j 2).2]

/-- `dim QΓ(Z₄⁷) = 9` over `ℂ`. -/
theorem finrank_zinbielQuasiCentroid_z4Seven :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Seven ℂ)) = 9 :=
  finrank_qgamma_rows01_scalar (z4Seven ℂ) (mem_zinbielQuasiCentroid_z4Seven_iff ℂ)

/-- `dim C_d(Z₄⁷) = 8` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Seven :
    Module.finrank ℂ (zinbielCentralDeriv (z4Seven ℂ)) = 8 :=
  finrank_cd_rows01_zero (z4Seven ℂ) (mem_zinbielCentralDeriv_z4Seven_iff ℂ)

/-- `Z₄⁷` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z4Seven : IsIndecomposable (z4Seven ℂ) :=
  isIndecomposable_fin4_out23 (z4Seven_prec_apply ℂ) 0 1 1 0 3 (-1) (neg_ne_zero.mpr one_ne_zero)
    (by simp) (by simp) (hdet := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

/-- `Z₄⁷` satisfies `IsSmallQuasiCentroidIndec` over any commutative ring `R`. -/
theorem isSmallQuasiCentroidIndec_z4Seven (R : Type*) [CommRing R] :
    IsSmallQuasiCentroidIndec (z4Seven R) :=
  small01 (mem_zinbielQuasiCentroid_z4Seven_iff R) (mem_zinbielCentralDeriv_z4Seven_iff R)

/-- `Z₄⁷` satisfies `IsSmallQuasiCentroid` over `ℂ` (refuting "not small" in `Theorem 4.8`). -/
theorem isSmallQuasiCentroid_z4Seven : IsSmallQuasiCentroid (z4Seven ℂ) :=
  small_indec isIndecomposable_z4Seven (isSmallQuasiCentroidIndec_z4Seven ℂ)

/-- Exact matrix characterization of `QΓ(Z₄⁸(α))` over any commutative ring `R` and `α : R`. -/
theorem mem_zinbielQuasiCentroid_z4Eight_iff (R : Type*) [CommRing R] (α : R)
    {φ : Module.End R (algRing (z4Eight R α))} :
    φ ∈ zinbielQuasiCentroid (z4Eight R α) ↔ IsRows01Scalar (endMatrixEquiv (z4Eight R α) φ) :=
  mem_zinbielQuasiCentroid_rows01_scalar_iff (z4Eight_prec_apply R α) fun M h ↦
    have h10 : M 1 0 = 0 := by simpa using h 0 0 3
    ⟨by simpa using h 0 1 2, by simpa using h 0 2 2, by simpa using h 0 3 2, h10,
      by simpa using h 0 2 3, by simpa using h 0 3 3,
      eq_of_lin2 1 (-1) (h 0 1 3) h10 (by simp; ring)⟩

/-- Exact matrix characterization of `C_d(Z₄⁸(α))`: rows `0, 1` are zero. -/
theorem mem_zinbielCentralDeriv_z4Eight_iff (R : Type*) [CommRing R] (α : R)
    {φ : Module.End R (algRing (z4Eight R α))} :
    φ ∈ zinbielCentralDeriv (z4Eight R α) ↔ IsRows01Zero (endMatrixEquiv (z4Eight R α) φ) :=
  mem_zinbielCentralDeriv_rows01_zero_iff (z4Eight_prec_apply R α) fun M h r hr j ↦ by
    rcases hr with rfl | rfl <;> [simpa using (h 0 j 2).2; simpa using (h 0 j 3).2]

/-- `dim QΓ(Z₄⁸(α)) = 9` for every `α : ℂ` (refuting `dim = 7` in `Theorem 4.8`). -/
theorem finrank_zinbielQuasiCentroid_z4Eight (α : ℂ) :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Eight ℂ α)) = 9 :=
  finrank_qgamma_rows01_scalar (z4Eight ℂ α) (mem_zinbielQuasiCentroid_z4Eight_iff ℂ α)

/-- `dim C_d(Z₄⁸(α)) = 8` for every `α : ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Eight (α : ℂ) :
    Module.finrank ℂ (zinbielCentralDeriv (z4Eight ℂ α)) = 8 :=
  finrank_cd_rows01_zero (z4Eight ℂ α) (mem_zinbielCentralDeriv_z4Eight_iff ℂ α)

/-- `Z₄⁸(α)` is indecomposable over `ℂ` for every `α : ℂ`. -/
theorem isIndecomposable_z4Eight (α : ℂ) : IsIndecomposable (z4Eight ℂ α) :=
  isIndecomposable_fin4_out23 (z4Eight_prec_apply ℂ α) 0 0 0 1 3 1 one_ne_zero (by simp) (by simp)
    (hdet := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

/-- `Z₄⁸(α)` satisfies `IsSmallQuasiCentroidIndec` over any commutative ring `R`. -/
theorem isSmallQuasiCentroidIndec_z4Eight (R : Type*) [CommRing R] (α : R) :
    IsSmallQuasiCentroidIndec (z4Eight R α) :=
  small01 (mem_zinbielQuasiCentroid_z4Eight_iff R α) (mem_zinbielCentralDeriv_z4Eight_iff R α)

/-- `Z₄⁸(α)` satisfies `IsSmallQuasiCentroid` over `ℂ` (refuting "not small" in `Theorem 4.8`). -/
theorem isSmallQuasiCentroid_z4Eight (α : ℂ) : IsSmallQuasiCentroid (z4Eight ℂ α) :=
  small_indec (isIndecomposable_z4Eight α) (isSmallQuasiCentroidIndec_z4Eight ℂ α)

/-- Exact matrix characterization of `QΓ(Z₄¹²)` over any commutative ring `R`. -/
theorem mem_zinbielQuasiCentroid_z4Twelve_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Twelve R))} :
    φ ∈ zinbielQuasiCentroid (z4Twelve R) ↔ IsRows01Scalar (endMatrixEquiv (z4Twelve R) φ) :=
  mem_zinbielQuasiCentroid_rows01_scalar_iff (z4Twelve_prec_apply R) fun _ h ↦
    ⟨by simpa using h 1 1 3, by simpa using h 1 2 3, by simpa using h 1 3 3,
      neg_eq_zero.mp (by simpa using h 0 0 2), by simpa using h 0 2 2, by simpa using h 0 3 2,
      eq_of_neg_add (by simpa using h 0 1 2)⟩

/-- Exact matrix characterization of `C_d(Z₄¹²)`: rows `0, 1` are zero. -/
theorem mem_zinbielCentralDeriv_z4Twelve_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Twelve R))} :
    φ ∈ zinbielCentralDeriv (z4Twelve R) ↔ IsRows01Zero (endMatrixEquiv (z4Twelve R) φ) :=
  mem_zinbielCentralDeriv_rows01_zero_iff (z4Twelve_prec_apply R) fun _ h r hr j ↦ by
    rcases hr with rfl | rfl <;> [simpa using (h 1 j 3).2; simpa using (h 0 j 2).2]

/-- `dim QΓ(Z₄¹²) = 9` over `ℂ` (refuting `dim = 10` in `Theorem 4.8`). -/
theorem finrank_zinbielQuasiCentroid_z4Twelve :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Twelve ℂ)) = 9 :=
  finrank_qgamma_rows01_scalar (z4Twelve ℂ) (mem_zinbielQuasiCentroid_z4Twelve_iff ℂ)

/-- `dim C_d(Z₄¹²) = 8` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Twelve :
    Module.finrank ℂ (zinbielCentralDeriv (z4Twelve ℂ)) = 8 :=
  finrank_cd_rows01_zero (z4Twelve ℂ) (mem_zinbielCentralDeriv_z4Twelve_iff ℂ)

/-- `Z₄¹²` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z4Twelve : IsIndecomposable (z4Twelve ℂ) :=
  isIndecomposable_fin4_out23 (z4Twelve_prec_apply ℂ) 0 1 1 0 2 1 one_ne_zero (by simp) (by simp)
    (hdet := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

/-- `Z₄¹²` satisfies `IsSmallQuasiCentroidIndec` over any commutative ring `R`. -/
theorem isSmallQuasiCentroidIndec_z4Twelve (R : Type*) [CommRing R] :
    IsSmallQuasiCentroidIndec (z4Twelve R) :=
  small01 (mem_zinbielQuasiCentroid_z4Twelve_iff R) (mem_zinbielCentralDeriv_z4Twelve_iff R)

/-- `Z₄¹²` satisfies `IsSmallQuasiCentroid` over `ℂ` (refuting "not small" in `Theorem 4.8`). -/
theorem isSmallQuasiCentroid_z4Twelve : IsSmallQuasiCentroid (z4Twelve ℂ) :=
  small_indec isIndecomposable_z4Twelve (isSmallQuasiCentroidIndec_z4Twelve ℂ)

/-- Exact matrix characterization of `QΓ(Z₄⁹(α))` over any field `K` (`2 ≠ 0`). -/
theorem mem_zinbielQuasiCentroid_z4Nine_iff (K : Type*) [Field K] [NeZero (2 : K)] (α : K)
    {φ : Module.End K (algRing (z4Nine K α))} : φ ∈ zinbielQuasiCentroid (z4Nine K α) ↔
      endMatrixEquiv (z4Nine K α) φ 0 3 = 0 ∧ endMatrixEquiv (z4Nine K α) φ 1 3 = 0 ∧
      endMatrixEquiv (z4Nine K α) φ 2 3 = 0 ∧
      endMatrixEquiv (z4Nine K α) φ 1 0 = endMatrixEquiv (z4Nine K α) φ 0 1 ∧
      endMatrixEquiv (z4Nine K α) φ 2 0 = endMatrixEquiv (z4Nine K α) φ 0 2 ∧
      endMatrixEquiv (z4Nine K α) φ 2 1 = endMatrixEquiv (z4Nine K α) φ 1 2 ∧
      α * endMatrixEquiv (z4Nine K α) φ 0 1 = 0 ∧ α * endMatrixEquiv (z4Nine K α) φ 0 2 = 0 ∧
      α * endMatrixEquiv (z4Nine K α) φ 1 2 = 0 ∧
      α * (endMatrixEquiv (z4Nine K α) φ 1 1 - endMatrixEquiv (z4Nine K α) φ 0 0) = 0 := by
  rw [mem_zinbielQuasiCentroid_fin4_iff (z4Nine_prec_apply K α)]
  refine ⟨fun h ↦ ?_, fun ⟨h03, h13, h23, h10, h20, h21, hα01, hα02, hα12, hαd⟩ i j k ↦ ?_⟩
  · generalize endMatrixEquiv (z4Nine K α) φ = M at h ⊢
    have hα12 : α * M 1 2 = 0 := eq_of_comb 1 1 (h 0 2 3) (h 2 0 3) (by simp; ring)
    have hα02 : α * M 0 2 = 0 := eq_of_comb (-1) (-1) (h 1 2 3) (h 2 1 3) (by simp; ring)
    exact ⟨eq_of_comb 1 (-1) (h 0 3 3) (h 3 0 3) (by simp; ring),
      eq_of_comb 1 (-1) (h 1 3 3) (h 3 1 3) (by simp; ring), by simpa using h 2 3 3,
      eq_of_comb 1 (-1) (h 1 0 3) (h 0 1 3) (by simp; ring),
      eq_of_lin2 (-1) 1 (h 0 2 3) hα12 (by simp; ring),
      eq_of_lin2 1 1 (h 2 1 3) hα02 (by simp; ring),
      eq_of_comb (-1) 0 (h 1 1 3) rfl (by simp; ring), hα02, hα12,
      eq_of_comb 1 1 (h 0 1 3) (h 1 0 3) (by simp; ring)⟩
  · rcases eq_or_ne k 3 with rfl | hk; swap; · simp [hk]
    by_cases hα : α = 0 <;> fin_cases i <;> fin_cases j <;> simp_all [mul_comm, sub_eq_zero]

/-- Exact matrix characterization of `QΓ(Z₄⁹(α))` when `α ≠ 0`. -/
theorem mem_zinbielQuasiCentroid_z4Nine_ne_zero_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {α : K} (hα : α ≠ 0)
    {φ : Module.End K (algRing (z4Nine K α))} : φ ∈ zinbielQuasiCentroid (z4Nine K α) ↔
      endMatrixEquiv (z4Nine K α) φ 0 1 = 0 ∧ endMatrixEquiv (z4Nine K α) φ 0 2 = 0 ∧
      endMatrixEquiv (z4Nine K α) φ 0 3 = 0 ∧ endMatrixEquiv (z4Nine K α) φ 1 0 = 0 ∧
      endMatrixEquiv (z4Nine K α) φ 1 2 = 0 ∧ endMatrixEquiv (z4Nine K α) φ 1 3 = 0 ∧
      endMatrixEquiv (z4Nine K α) φ 2 0 = 0 ∧ endMatrixEquiv (z4Nine K α) φ 2 1 = 0 ∧
      endMatrixEquiv (z4Nine K α) φ 2 3 = 0 ∧
      endMatrixEquiv (z4Nine K α) φ 1 1 = endMatrixEquiv (z4Nine K α) φ 0 0 := by
  rw [mem_zinbielQuasiCentroid_z4Nine_iff]; simp only [mul_eq_zero, hα, false_or, sub_eq_zero]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ ↦ ⟨g, h, a, d.trans g, i, b, e.trans h, f.trans i,
    c, j⟩, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ ↦ ⟨c, f, i, d.trans a.symm, g.trans b.symm,
    h.trans e.symm, a, b, e, j⟩⟩

/-- Exact matrix characterization of `QΓ(Z₄⁹(0))`. -/
theorem mem_zinbielQuasiCentroid_z4Nine_zero_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z4Nine K 0))} : φ ∈ zinbielQuasiCentroid (z4Nine K 0) ↔
      endMatrixEquiv (z4Nine K 0) φ 0 3 = 0 ∧ endMatrixEquiv (z4Nine K 0) φ 1 3 = 0 ∧
      endMatrixEquiv (z4Nine K 0) φ 2 3 = 0 ∧
      endMatrixEquiv (z4Nine K 0) φ 1 0 = endMatrixEquiv (z4Nine K 0) φ 0 1 ∧
      endMatrixEquiv (z4Nine K 0) φ 2 0 = endMatrixEquiv (z4Nine K 0) φ 0 2 ∧
      endMatrixEquiv (z4Nine K 0) φ 2 1 = endMatrixEquiv (z4Nine K 0) φ 1 2 := by
  rw [mem_zinbielQuasiCentroid_z4Nine_iff]; simp

/-- Exact matrix characterization of `C_d(Z₄⁹(α))` (`2 ≠ 0`): rows `0, 1, 2` are zero. -/
theorem mem_zinbielCentralDeriv_z4Nine_iff (K : Type*) [Field K] [NeZero (2 : K)] (α : K)
    {φ : Module.End K (algRing (z4Nine K α))} :
    φ ∈ zinbielCentralDeriv (z4Nine K α) ↔ IsRows012Zero (endMatrixEquiv (z4Nine K α) φ) :=
  mem_zinbielCentralDeriv_rows012_zero_iff (z4Nine_prec_apply K α) fun M h r hr j ↦
    have r0 (k : Fin 4) : M 0 k = 0 := eq_of_comb 1 1 (h 0 k 3).2 (h k 0 3).1 (by simp; ring)
    by fin_cases r; exacts [r0 j, eq_of_lin2 1 α (h 1 j 3).2 (r0 j) (by simp),
      by simpa using (h 2 j 3).2, absurd rfl hr]

/-- `dim QΓ(Z₄⁹(α)) = 6` when `α ≠ 0`. -/
theorem finrank_zinbielQuasiCentroid_z4Nine_ne_zero {α : ℂ} (hα : α ≠ 0) :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Nine ℂ α)) = 6 :=
  finrank_qgamma_rows012_free22 (z4Nine ℂ α) (mem_zinbielQuasiCentroid_z4Nine_ne_zero_iff ℂ hα)

/-- `dim QΓ(Z₄⁹(0)) = 10` (refuting `dim = 6` in `Theorem 4.8`). -/
theorem finrank_zinbielQuasiCentroid_z4Nine_zero :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Nine ℂ 0)) = 10 :=
  finrank_eq_16_sub_of_pivots (z4Nine ℂ 0) _ ![(0, 3), (1, 3), (2, 3), (1, 0), (2, 0), (2, 1)]
    (fun m ↦ match m.1 with | 3 => some (0, 1) | 4 => some (0, 2) | 5 => some (1, 2) | _ => none)
    fun φ ↦ (mem_zinbielQuasiCentroid_z4Nine_zero_iff ℂ).trans
      ⟨fun ⟨a, b, c, d, e, f⟩ m ↦ by fin_cases m <;> simp [a, b, c, d, e, f],
        fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩⟩

/-- `dim C_d(Z₄⁹(α)) = 4` for every `α : ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Nine (α : ℂ) :
    Module.finrank ℂ (zinbielCentralDeriv (z4Nine ℂ α)) = 4 :=
  finrank_cd_rows012_zero (z4Nine ℂ α) (mem_zinbielCentralDeriv_z4Nine_iff ℂ α)

/-- `Z₄⁹(α)` is indecomposable over `ℂ` for every `α : ℂ`. -/
theorem isIndecomposable_z4Nine (α : ℂ) : IsIndecomposable (z4Nine ℂ α) :=
  isIndecomposable_fin4_t2_e3 (z4Nine_prec_apply ℂ α) (hcen := fun w hl hr ↦
    have h0 : w.val 0 = 0 := eq_of_comb 1 1 (hr 0 3) (hl 0 3) (by simp; ring)
    ⟨h0, eq_of_lin2 1 α (hr 1 3) h0 (by simp), by simpa using hr 2 3⟩)

/-- `Z₄⁹(α)` does not have a small quasi-centroid over `ℂ` for any `α : ℂ`. -/
theorem not_isSmallQuasiCentroid_z4Nine (α : ℂ) : ¬ IsSmallQuasiCentroid (z4Nine ℂ α) :=
  notSmallDiag (isIndecomposable_z4Nine α) 2 ((mem_zinbielQuasiCentroid_z4Nine_iff ℂ α).mpr
    (by simp [Matrix.single])) (mem_zinbielCentralDeriv_z4Nine_iff ℂ α)

/-- Exact matrix characterization of `QΓ(Z₄¹⁰)` over any commutative ring `R`. -/
theorem mem_zinbielQuasiCentroid_z4Ten_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Ten R))} : φ ∈ zinbielQuasiCentroid (z4Ten R) ↔
      endMatrixEquiv (z4Ten R) φ 0 1 = 0 ∧ endMatrixEquiv (z4Ten R) φ 0 2 = 0 ∧
      endMatrixEquiv (z4Ten R) φ 0 3 = 0 ∧ endMatrixEquiv (z4Ten R) φ 1 0 = 0 ∧
      endMatrixEquiv (z4Ten R) φ 1 2 = 0 ∧ endMatrixEquiv (z4Ten R) φ 1 3 = 0 ∧
      endMatrixEquiv (z4Ten R) φ 2 1 = 0 ∧ endMatrixEquiv (z4Ten R) φ 2 3 = 0 ∧
      endMatrixEquiv (z4Ten R) φ 1 1 = endMatrixEquiv (z4Ten R) φ 0 0 ∧
      endMatrixEquiv (z4Ten R) φ 2 2 = endMatrixEquiv (z4Ten R) φ 0 0 := by
  rw [mem_zinbielQuasiCentroid_fin4_iff (z4Ten_prec_apply R)]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ k₁ k₂ k₃ ↦ ?_⟩
  · generalize endMatrixEquiv (z4Ten R) φ = M at h ⊢
    have h12 : M 1 2 = 0 := eq_of_lin2 1 1 (h 0 2 3) (h 2 0 3) (by simp; ring)
    have h01 : M 0 1 = 0 := eq_of_lin2 1 1 (h 2 1 3) h12 (by simp)
    have h02 : M 0 2 = 0 := eq_of_lin3 (-1) 1 (-1) (h 1 2 3) h12 h01 (by simp)
    have h10 : M 1 0 = 0 := eq_of_lin2 1 0 (h 0 0 3) rfl (by simp)
    have h21 : M 2 1 = 0 := eq_of_lin3 1 1 (-1) (h 0 1 3) h10 h01 (by simp; ring)
    have h03 : M 0 3 = 0 := neg_eq_zero.mp (by simpa using h 3 2 3)
    have h13 : M 1 3 = 0 := neg_eq_zero.mp (by simpa using h 3 1 3)
    exact ⟨h01, h02, h03, h10, h12, h13, h21,
      eq_of_lin3 (-1) (-1) 1 (h 3 0 3) h03 h13 (by simp; ring),
      eq_of_lin2 1 (-1) (h 1 0 3) (show M 1 0 - M 0 1 - M 2 1 = 0 by simp [h10, h01, h21])
        (by simp; ring), eq_of_lin2 1 (-1) (h 0 2 3) h02 (by simp; ring)⟩
  · rcases eq_or_ne k₃ 3 with rfl | hk; swap; · simp [hk]
    fin_cases k₁ <;> fin_cases k₂ <;> simp [a, b, c, d, e, f, g, h, i, j]

/-- Exact matrix characterization of `C_d(Z₄¹⁰)`: rows `0, 1, 2` are zero. -/
theorem mem_zinbielCentralDeriv_z4Ten_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Ten R))} :
    φ ∈ zinbielCentralDeriv (z4Ten R) ↔ IsRows012Zero (endMatrixEquiv (z4Ten R) φ) :=
  mem_zinbielCentralDeriv_rows012_zero_iff (z4Ten_prec_apply R) fun M h r hr j ↦
    have r0 (k : Fin 4) : M 0 k = 0 := by simpa using (h 2 k 3).2
    by fin_cases r; exacts [r0 j, eq_of_lin2 1 1 (h 1 j 3).2 (r0 j) (by simp),
      eq_of_lin2 1 (-1) (h 0 j 3).2 (r0 j) (by simp), absurd rfl hr]

/-- `dim QΓ(Z₄¹⁰) = 6` over `ℂ` (refuting `dim = 7` in `Theorem 4.8`). -/
theorem finrank_zinbielQuasiCentroid_z4Ten :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Ten ℂ)) = 6 :=
  finrank_10 (z4Ten ℂ) _
    ![(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 1), (2, 3), (1, 1), (2, 2)]
    (fun m ↦ if m.1 < 8 then none else some (0, 0)) fun _ ↦ mem_zinbielQuasiCentroid_z4Ten_iff ℂ

/-- `dim C_d(Z₄¹⁰) = 4` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Ten :
    Module.finrank ℂ (zinbielCentralDeriv (z4Ten ℂ)) = 4 :=
  finrank_cd_rows012_zero (z4Ten ℂ) (mem_zinbielCentralDeriv_z4Ten_iff ℂ)

/-- `Z₄¹⁰` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z4Ten : IsIndecomposable (z4Ten ℂ) :=
  isIndecomposable_fin4_t2_e3 (z4Ten_prec_apply ℂ) (hcen := fun w hl hr ↦
    have h0 : w.val 0 = 0 := by simpa using hr 2 3
    ⟨h0, by simpa using hl 1 3, eq_of_lin2 1 (-1) (hr 0 3) h0 (by simp)⟩)

/-- `Z₄¹⁰` does not have a small quasi-centroid over `ℂ` (refuting `Corollary 4.10(i)`). -/
theorem not_isSmallQuasiCentroid_z4Ten : ¬ IsSmallQuasiCentroid (z4Ten ℂ) :=
  notSmallOff isIndecomposable_z4Ten (Matrix.single 2 0 1) 2 0
    ((mem_zinbielQuasiCentroid_z4Ten_iff ℂ).mpr (by simp [Matrix.single]))
    (mem_zinbielCentralDeriv_z4Ten_iff ℂ)

/-- Exact matrix characterization of `QΓ(Z₄¹¹)` over any field `K` (`2 ≠ 0`). -/
theorem mem_zinbielQuasiCentroid_z4Eleven_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z4Eleven K))} : φ ∈ zinbielQuasiCentroid (z4Eleven K) ↔
      endMatrixEquiv (z4Eleven K) φ 0 1 = 0 ∧ endMatrixEquiv (z4Eleven K) φ 0 2 = 0 ∧
      endMatrixEquiv (z4Eleven K) φ 0 3 = 0 ∧ endMatrixEquiv (z4Eleven K) φ 1 0 = 0 ∧
      endMatrixEquiv (z4Eleven K) φ 1 2 = 0 ∧ endMatrixEquiv (z4Eleven K) φ 1 3 = 0 ∧
      endMatrixEquiv (z4Eleven K) φ 2 0 = 0 ∧ endMatrixEquiv (z4Eleven K) φ 2 1 = 0 ∧
      endMatrixEquiv (z4Eleven K) φ 2 3 = 0 ∧
      endMatrixEquiv (z4Eleven K) φ 1 1 = endMatrixEquiv (z4Eleven K) φ 0 0 := by
  rw [mem_zinbielQuasiCentroid_fin4_iff (z4Eleven_prec_apply K)]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ k₁ k₂ k₃ ↦ ?_⟩
  · generalize endMatrixEquiv (z4Eleven K) φ = M at h ⊢
    have h03 : M 0 3 = 0 := neg_eq_zero.mp (by simpa using h 1 3 3)
    have h01 : M 0 1 = 0 := eq_of_comb (-1) 0 (h 1 1 3) rfl (by simp; ring)
    have h12 : M 1 2 = 0 := eq_of_comb 1 1 (h 0 2 3) (h 2 0 3) (by simp; ring)
    have h21 : M 2 1 = 0 := eq_of_comb (-1) 1 (h 1 2 3) (h 2 1 3) (by simp; ring)
    have h02 : M 0 2 = 0 := eq_of_lin2 (-1) (-1) (h 1 2 3) h21 (by simp)
    exact ⟨h01, h02, h03, eq_of_comb 1 0 (h 0 0 3) rfl (by simp; ring), h12,
      eq_of_lin2 1 (-1) (h 0 3 3) h03 (by simp),
      eq_of_lin3 (-1) 1 1 (h 0 2 3) h02 h12 (by simp; ring), h21,
      by simpa using h 2 3 3, eq_of_lin2 1 (-1) (h 0 1 3) h01 (by simp; ring)⟩
  · rcases eq_or_ne k₃ 3 with rfl | hk; swap; · simp [hk]
    fin_cases k₁ <;> fin_cases k₂ <;> simp [a, b, c, d, e, f, g, h, i, j]

/-- Exact matrix characterization of `C_d(Z₄¹¹)`: rows `0, 1, 2` are zero. -/
theorem mem_zinbielCentralDeriv_z4Eleven_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z4Eleven R))} :
    φ ∈ zinbielCentralDeriv (z4Eleven R) ↔ IsRows012Zero (endMatrixEquiv (z4Eleven R) φ) :=
  mem_zinbielCentralDeriv_rows012_zero_iff (z4Eleven_prec_apply R) fun M h r hr j ↦
    have r0 (k : Fin 4) : M 0 k = 0 := neg_eq_zero.mp (by simpa using (h 1 k 3).2)
    by fin_cases r; exacts [r0 j, eq_of_lin2 1 (-1) (h 0 j 3).2 (r0 j) (by simp),
      by simpa using (h 2 j 3).2, absurd rfl hr]

/-- `dim QΓ(Z₄¹¹) = 6` over `ℂ` (refuting `dim = 7` in `Theorem 4.8`). -/
theorem finrank_zinbielQuasiCentroid_z4Eleven :
    Module.finrank ℂ (zinbielQuasiCentroid (z4Eleven ℂ)) = 6 :=
  finrank_qgamma_rows012_free22 (z4Eleven ℂ) (mem_zinbielQuasiCentroid_z4Eleven_iff ℂ)

/-- `dim C_d(Z₄¹¹) = 4` over `ℂ`. -/
theorem finrank_zinbielCentralDeriv_z4Eleven :
    Module.finrank ℂ (zinbielCentralDeriv (z4Eleven ℂ)) = 4 :=
  finrank_cd_rows012_zero (z4Eleven ℂ) (mem_zinbielCentralDeriv_z4Eleven_iff ℂ)

/-- `Z₄¹¹` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z4Eleven : IsIndecomposable (z4Eleven ℂ) :=
  isIndecomposable_fin4_t2_e3 (z4Eleven_prec_apply ℂ) (hcen := fun w hl hr ↦
    have h0 : w.val 0 = 0 := eq_of_comb 1 1 (hr 0 3) (hl 0 3) (by simp; ring)
    ⟨h0, eq_of_lin2 1 (-1) (hr 0 3) h0 (by simp), by simpa using hr 2 3⟩)

/-- `Z₄¹¹` does not have a small quasi-centroid over `ℂ` (refuting `Corollary 4.10(i)`). -/
theorem not_isSmallQuasiCentroid_z4Eleven : ¬ IsSmallQuasiCentroid (z4Eleven ℂ) :=
  notSmallDiag isIndecomposable_z4Eleven 2 ((mem_zinbielQuasiCentroid_z4Eleven_iff ℂ).mpr
    (by simp [Matrix.single])) (mem_zinbielCentralDeriv_z4Eleven_iff ℂ)

end FourDimQuasiCentroids

section Disproofs

/-- Standard-axiom Case-2 disproof of `Theorem 4.8` (`main.tex:662-859`): verifies standing
hypotheses (`Nontrivial`, `IsNonZeroMul`, `IsZinbielNilpotent`) on `Z₄¹`–`Z₄¹²` and refutes the
erroneous `QΓ` matrices (table and proof), dimensions, and smallness claims across `Z₄¹`–`Z₄¹⁶`
(including `Z₄¹³`–`Z₄¹⁶`, printed identically to `Z₄¹²` yet assigned dims `7`, `11`, `7`/`8`,
`7`). -/
theorem thm_4_8_disproof :
    (Nontrivial (algRing (z4One ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4One ℂ)) ∧
      IsZinbielNilpotent (z4One ℂ) ∧ Module.finrank ℂ (zinbielQuasiCentroid (z4One ℂ)) = 5 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4One ℂ)) ≠ 10 ∧ IsSmallQuasiCentroid (z4One ℂ) ∧
      (endMatrixEquiv (z4One ℂ)).symm (Matrix.single 0 1 1 + (2 : ℂ) • Matrix.single 1 2 1 +
        (3 : ℂ) • Matrix.single 2 3 1) ∉ zinbielQuasiCentroid (z4One ℂ) ∧
      (endMatrixEquiv (z4One ℂ)).symm (Matrix.single 0 3 1) ∉ zinbielQuasiCentroid (z4One ℂ) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z4One ℂ), endMatrixEquiv (z4One ℂ) φ 3 0 ≠ 0) ∧
      (endMatrixEquiv (z4One ℂ)).symm (Matrix.single 1 1 1) ∉ zinbielQuasiCentroid (z4One ℂ) ∧
      (endMatrixEquiv (z4One ℂ)).symm (Matrix.single 2 3 1 + Matrix.single 3 2 1) ∉
        zinbielQuasiCentroid (z4One ℂ)) ∧
    (Nontrivial (algRing (z4Two ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Two ℂ)) ∧
      IsZinbielNilpotent (z4Two ℂ) ∧ Module.finrank ℂ (zinbielQuasiCentroid (z4Two ℂ)) = 6 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Two ℂ)) ≠ 9 ∧ ¬ IsSmallQuasiCentroid (z4Two ℂ) ∧
      (endMatrixEquiv (z4Two ℂ)).symm (Matrix.single 1 1 1) ∉ zinbielQuasiCentroid (z4Two ℂ) ∧
      (endMatrixEquiv (z4Two ℂ)).symm (Matrix.single 0 1 1) ∉ zinbielQuasiCentroid (z4Two ℂ) ∧
      (endMatrixEquiv (z4Two ℂ)).symm (Matrix.single 1 2 1) ∉ zinbielQuasiCentroid (z4Two ℂ) ∧
      (endMatrixEquiv (z4Two ℂ)).symm (Matrix.single 0 2 1 + (2 : ℂ) • Matrix.single 2 3 1) ∉
        zinbielQuasiCentroid (z4Two ℂ) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z4Two ℂ), endMatrixEquiv (z4Two ℂ) φ 1 0 = 1 ∧
        endMatrixEquiv (z4Two ℂ) φ 2 0 = 1 ∧ endMatrixEquiv (z4Two ℂ) φ 3 2 = 0)) ∧
    (Nontrivial (algRing (z4Three ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Three ℂ)) ∧
      IsZinbielNilpotent (z4Three ℂ) ∧ Module.finrank ℂ (zinbielQuasiCentroid (z4Three ℂ)) = 6 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Three ℂ)) ≠ 7 ∧
      ¬ IsSmallQuasiCentroid (z4Three ℂ) ∧ (∃ φ ∈ zinbielQuasiCentroid (z4Three ℂ),
        endMatrixEquiv (z4Three ℂ) φ 1 1 ≠ endMatrixEquiv (z4Three ℂ) φ 0 0) ∧
      (endMatrixEquiv (z4Three ℂ)).symm (Matrix.single 1 2 1) ∉ zinbielQuasiCentroid (z4Three ℂ) ∧
      (endMatrixEquiv (z4Three ℂ)).symm (Matrix.single 0 2 1 + (2 : ℂ) • Matrix.single 2 3 1) ∉
        zinbielQuasiCentroid (z4Three ℂ)) ∧
    (Nontrivial (algRing (z4Four ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Four ℂ)) ∧
      IsZinbielNilpotent (z4Four ℂ) ∧ Module.finrank ℂ (zinbielQuasiCentroid (z4Four ℂ)) = 5 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Four ℂ)) ≠ 6 ∧ IsSmallQuasiCentroid (z4Four ℂ) ∧
      (endMatrixEquiv (z4Four ℂ)).symm (Matrix.single 1 1 1) ∉ zinbielQuasiCentroid (z4Four ℂ) ∧
      (endMatrixEquiv (z4Four ℂ)).symm (Matrix.single 1 2 1) ∉ zinbielQuasiCentroid (z4Four ℂ) ∧
      (endMatrixEquiv (z4Four ℂ)).symm (Matrix.single 0 2 1) ∉ zinbielQuasiCentroid (z4Four ℂ)) ∧
    (Nontrivial (algRing (z4Five ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Five ℂ)) ∧
      IsZinbielNilpotent (z4Five ℂ) ∧ Module.finrank ℂ (zinbielQuasiCentroid (z4Five ℂ)) = 5 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Five ℂ)) ≠ 6 ∧ IsSmallQuasiCentroid (z4Five ℂ) ∧
      (endMatrixEquiv (z4Five ℂ)).symm (Matrix.single 0 2 1) ∉ zinbielQuasiCentroid (z4Five ℂ) ∧
      (endMatrixEquiv (z4Five ℂ)).symm (Matrix.single 1 2 1) ∉ zinbielQuasiCentroid (z4Five ℂ) ∧
      (endMatrixEquiv (z4Five ℂ)).symm (Matrix.single 0 3 1) ∉ zinbielQuasiCentroid (z4Five ℂ) ∧
      (endMatrixEquiv (z4Five ℂ)).symm (Matrix.single 1 3 1) ∉ zinbielQuasiCentroid (z4Five ℂ) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z4Five ℂ), endMatrixEquiv (z4Five ℂ) φ 3 0 ≠ 0)) ∧
    (Nontrivial (algRing (z4Six ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Six ℂ)) ∧
      IsZinbielNilpotent (z4Six ℂ) ∧ IsSmallQuasiCentroid (z4Six ℂ) ∧
      (endMatrixEquiv (z4Six ℂ)).symm (Matrix.single 0 2 1) ∉ zinbielQuasiCentroid (z4Six ℂ) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z4Six ℂ), endMatrixEquiv (z4Six ℂ) φ 2 2 ≠
        endMatrixEquiv (z4Six ℂ) φ 0 0 ∧ endMatrixEquiv (z4Six ℂ) φ 2 2 ≠
        endMatrixEquiv (z4Six ℂ) φ 1 1 ∧ endMatrixEquiv (z4Six ℂ) φ 1 0 = 0)) ∧
    (Nontrivial (algRing (z4Seven ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Seven ℂ)) ∧
      IsZinbielNilpotent (z4Seven ℂ) ∧ IsSmallQuasiCentroid (z4Seven ℂ) ∧
      (endMatrixEquiv (z4Seven ℂ)).symm (Matrix.single 0 3 1) ∉ zinbielQuasiCentroid (z4Seven ℂ) ∧
      (endMatrixEquiv (z4Seven ℂ)).symm (Matrix.single 1 0 1 + Matrix.single 1 1 1) ∉
        zinbielQuasiCentroid (z4Seven ℂ) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z4Seven ℂ),
        endMatrixEquiv (z4Seven ℂ) φ 0 0 ≠ endMatrixEquiv (z4Seven ℂ) φ 2 2)) ∧
    (∀ α : ℂ, Nontrivial (algRing (z4Eight ℂ α)) ∧
      NonAssocAlgebra.IsNonZeroMul (algRing (z4Eight ℂ α)) ∧ IsZinbielNilpotent (z4Eight ℂ α) ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Eight ℂ α)) = 9 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Eight ℂ α)) ≠ 7 ∧
      IsSmallQuasiCentroid (z4Eight ℂ α) ∧ (∃ φ ∈ zinbielQuasiCentroid (z4Eight ℂ α),
        endMatrixEquiv (z4Eight ℂ α) φ 2 2 ≠ endMatrixEquiv (z4Eight ℂ α) φ 0 0 ∧
        endMatrixEquiv (z4Eight ℂ α) φ 0 1 = 0) ∧
      (endMatrixEquiv (z4Eight ℂ α)).symm (Matrix.single 1 0 1 + Matrix.single 1 1 1) ∉
        zinbielQuasiCentroid (z4Eight ℂ α) ∧
      (endMatrixEquiv (z4Eight ℂ α)).symm (Matrix.single 0 2 1) ∉
        zinbielQuasiCentroid (z4Eight ℂ α)) ∧
    (Nontrivial (algRing (z4Nine ℂ 0)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Nine ℂ 0)) ∧
      IsZinbielNilpotent (z4Nine ℂ 0) ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Nine ℂ 0)) = 10 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Nine ℂ 0)) ≠ 6 ∧
      ¬ IsSmallQuasiCentroid (z4Nine ℂ 0) ∧ (∃ φ ∈ zinbielQuasiCentroid (z4Nine ℂ 0),
        endMatrixEquiv (z4Nine ℂ 0) φ 0 2 = 1 ∧ endMatrixEquiv (z4Nine ℂ 0) φ 2 0 = 1) ∧
      Nontrivial (algRing (z4Nine ℂ 1)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Nine ℂ 1)) ∧
      IsZinbielNilpotent (z4Nine ℂ 1) ∧ ¬ IsSmallQuasiCentroid (z4Nine ℂ 1) ∧
      (endMatrixEquiv (z4Nine ℂ 1)).symm (Matrix.single 2 0 1) ∉
        zinbielQuasiCentroid (z4Nine ℂ 1) ∧
      (endMatrixEquiv (z4Nine ℂ 1)).symm (Matrix.single 0 3 1) ∉
        zinbielQuasiCentroid (z4Nine ℂ 1) ∧ (∃ φ ∈ zinbielQuasiCentroid (z4Nine ℂ 1),
        endMatrixEquiv (z4Nine ℂ 1) φ 2 2 ≠ endMatrixEquiv (z4Nine ℂ 1) φ 0 0)) ∧
    (Nontrivial (algRing (z4Ten ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Ten ℂ)) ∧
      IsZinbielNilpotent (z4Ten ℂ) ∧ Module.finrank ℂ (zinbielQuasiCentroid (z4Ten ℂ)) = 6 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Ten ℂ)) ≠ 7 ∧ ¬ IsSmallQuasiCentroid (z4Ten ℂ) ∧
      (endMatrixEquiv (z4Ten ℂ)).symm (Matrix.single 1 2 1) ∉ zinbielQuasiCentroid (z4Ten ℂ) ∧
      (endMatrixEquiv (z4Ten ℂ)).symm (Matrix.single 2 2 1) ∉ zinbielQuasiCentroid (z4Ten ℂ) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z4Ten ℂ), endMatrixEquiv (z4Ten ℂ) φ 2 0 ≠ 0)) ∧
    (Nontrivial (algRing (z4Eleven ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Eleven ℂ)) ∧
      IsZinbielNilpotent (z4Eleven ℂ) ∧ Module.finrank ℂ (zinbielQuasiCentroid (z4Eleven ℂ)) = 6 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Eleven ℂ)) ≠ 7 ∧
      ¬ IsSmallQuasiCentroid (z4Eleven ℂ) ∧ (endMatrixEquiv (z4Eleven ℂ)).symm
        (Matrix.single 1 1 1) ∉ zinbielQuasiCentroid (z4Eleven ℂ) ∧
      (endMatrixEquiv (z4Eleven ℂ)).symm (Matrix.single 2 0 1) ∉
        zinbielQuasiCentroid (z4Eleven ℂ) ∧ (∃ φ ∈ zinbielQuasiCentroid (z4Eleven ℂ),
        endMatrixEquiv (z4Eleven ℂ) φ 2 2 ≠ endMatrixEquiv (z4Eleven ℂ) φ 0 0)) ∧
    (Nontrivial (algRing (z4Twelve ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Twelve ℂ)) ∧
      IsZinbielNilpotent (z4Twelve ℂ) ∧ Module.finrank ℂ (zinbielQuasiCentroid (z4Twelve ℂ)) = 9 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Twelve ℂ)) ≠ 10 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Twelve ℂ)) ≠ 7 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Twelve ℂ)) ≠ 11 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Twelve ℂ)) ≠ 8 ∧
      IsSmallQuasiCentroid (z4Twelve ℂ) ∧ (endMatrixEquiv (z4Twelve ℂ)).symm
        (Matrix.single 1 1 1) ∉ zinbielQuasiCentroid (z4Twelve ℂ) ∧
      (endMatrixEquiv (z4Twelve ℂ)).symm (Matrix.single 0 3 1) ∉
        zinbielQuasiCentroid (z4Twelve ℂ) ∧ (∃ φ ∈ zinbielQuasiCentroid (z4Twelve ℂ),
        endMatrixEquiv (z4Twelve ℂ) φ 0 0 ≠ endMatrixEquiv (z4Twelve ℂ) φ 2 2 ∧
        endMatrixEquiv (z4Twelve ℂ) φ 1 1 ≠ endMatrixEquiv (z4Twelve ℂ) φ 2 2)) := by
  let s (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single i j 1
  let e {Z} (M : Matrix (Fin 4) (Fin 4) ℂ) := (endMatrixEquiv Z).symm M
  have q1 {φ} := mem_zinbielQuasiCentroid_z4One_iff ℂ (φ := φ)
  have q2 {φ} := mem_zinbielQuasiCentroid_z4Two_iff ℂ (φ := φ)
  have q3 {φ} := mem_zinbielQuasiCentroid_z4Three_iff ℂ (φ := φ)
  have q4 {φ} := mem_zinbielQuasiCentroid_z4Four_iff ℂ (φ := φ)
  have q5 {φ} := mem_zinbielQuasiCentroid_z4Five_iff ℂ (φ := φ)
  have q6 {φ} := mem_zinbielQuasiCentroid_z4Six_iff ℂ (φ := φ)
  have q7 {φ} := mem_zinbielQuasiCentroid_z4Seven_iff ℂ (φ := φ)
  have q8 (α) {φ} := mem_zinbielQuasiCentroid_z4Eight_iff ℂ α (φ := φ)
  have q91 {φ} := mem_zinbielQuasiCentroid_z4Nine_iff ℂ 1 (φ := φ)
  have q10 {φ} := mem_zinbielQuasiCentroid_z4Ten_iff ℂ (φ := φ)
  have q11 {φ} := mem_zinbielQuasiCentroid_z4Eleven_iff ℂ (φ := φ)
  have q12 {φ} := mem_zinbielQuasiCentroid_z4Twelve_iff ℂ (φ := φ)
  have f12 := finrank_zinbielQuasiCentroid_z4Twelve
  refine ⟨⟨fin4_nontrivial _, fin4_nonZeroMul (z4One_prec_apply ℂ) 0 0 1 (by simp),
      isZinbielNilpotent_z4One, frp finrank_zinbielQuasiCentroid_z4One
        ⟨isSmallQuasiCentroid_z4One, q1.not.mpr ?_, q1.not.mpr ?_, ⟨e (s 3 0), q1.mpr ?_, ?_⟩,
          q1.not.mpr ?_, q1.not.mpr ?_⟩⟩,
    with_st4 (z4Two_prec_apply ℂ) 0 0 2 (hP := frp finrank_zinbielQuasiCentroid_z4Two
      ⟨not_isSmallQuasiCentroid_z4Two, q2.not.mpr ?_, q2.not.mpr ?_, q2.not.mpr ?_, q2.not.mpr ?_,
        ⟨e (s 1 0 + s 2 0), q2.mpr ?_, ?_⟩⟩),
    with_st4 (z4Three_prec_apply ℂ) 0 0 2 (hP := frp finrank_zinbielQuasiCentroid_z4Three
      ⟨not_isSmallQuasiCentroid_z4Three, ⟨e (s 1 1), q3.mpr ?_, ?_⟩, q3.not.mpr ?_, q3.not.mpr ?_⟩),
    with_st4 (z4Four_prec_apply ℂ) 0 1 2 (hP := frp finrank_zinbielQuasiCentroid_z4Four
      ⟨isSmallQuasiCentroid_z4Four, q4.not.mpr ?_, q4.not.mpr ?_, q4.not.mpr ?_⟩),
    with_st4 (z4Five_prec_apply ℂ) 0 1 2 (hP := frp finrank_zinbielQuasiCentroid_z4Five
      ⟨isSmallQuasiCentroid_z4Five, q5.not.mpr ?_, q5.not.mpr ?_, q5.not.mpr ?_, q5.not.mpr ?_,
        ⟨e (s 3 0), q5.mpr ?_, ?_⟩⟩),
    with_st4 (z4Six_prec_apply ℂ) 0 0 3 (hP := ⟨isSmallQuasiCentroid_z4Six, q6.not.mpr ?_,
      ⟨e (s 2 2), q6.mpr ?_, ?_⟩⟩),
    with_st4 (z4Seven_prec_apply ℂ) 0 1 2 (hP := ⟨isSmallQuasiCentroid_z4Seven, q7.not.mpr ?_,
      q7.not.mpr ?_, ⟨e (s 2 2), q7.mpr ?_, ?_⟩⟩),
    fun α ↦ with_st4 (z4Eight_prec_apply ℂ α) 0 0 2
      (hP := frp (finrank_zinbielQuasiCentroid_z4Eight α) ⟨isSmallQuasiCentroid_z4Eight α,
        ⟨e (s 2 2), (q8 α).mpr ?_, ?_⟩, (q8 α).not.mpr ?_, (q8 α).not.mpr ?_⟩),
    with_st4 (z4Nine_prec_apply ℂ 0) 0 0 3 (hP := frp finrank_zinbielQuasiCentroid_z4Nine_zero
      ⟨not_isSmallQuasiCentroid_z4Nine 0,
        ⟨e (s 0 2 + s 2 0), (mem_zinbielQuasiCentroid_z4Nine_zero_iff ℂ).mpr ?_, ?_⟩,
      with_st4 (z4Nine_prec_apply ℂ 1) 0 0 3 (hP := ⟨not_isSmallQuasiCentroid_z4Nine 1,
        q91.not.mpr ?_, q91.not.mpr ?_, ⟨e (s 2 2), q91.mpr ?_, ?_⟩⟩)⟩),
    with_st4 (z4Ten_prec_apply ℂ) 0 0 3 (hP := frp finrank_zinbielQuasiCentroid_z4Ten
      ⟨not_isSmallQuasiCentroid_z4Ten, q10.not.mpr ?_, q10.not.mpr ?_,
        ⟨e (s 2 0), q10.mpr ?_, ?_⟩⟩),
    with_st4 (z4Eleven_prec_apply ℂ) 0 0 3 (hP := frp finrank_zinbielQuasiCentroid_z4Eleven
      ⟨not_isSmallQuasiCentroid_z4Eleven, q11.not.mpr ?_, q11.not.mpr ?_,
        ⟨e (s 2 2), q11.mpr ?_, ?_⟩⟩),
    with_st4 (z4Twelve_prec_apply ℂ) 0 1 2 (hP := frp f12 ⟨f12 ▸ by decide, f12 ▸ by decide,
      f12 ▸ by decide, isSmallQuasiCentroid_z4Twelve, q12.not.mpr ?_, q12.not.mpr ?_,
      ⟨e (s 2 2), q12.mpr ?_, ?_⟩⟩)⟩
  all_goals simp [e, s, Matrix.single]

/-- Standard-axiom Case-2 disproof of `Corollary 4.9` (`main.tex:861-863`): 4-dimensional
complex Zinbiel and associative algebras need not satisfy `7 ≤ dim QΓ(Z) ≤ 10`. -/
theorem cor_4_9_disproof :
    (Nontrivial (algRing (z4One ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4One ℂ)) ∧
      IsZinbielNilpotent (z4One ℂ) ∧ Module.finrank ℂ (zinbielQuasiCentroid (z4One ℂ)) = 5) ∧
    (Nontrivial (algRing (z4Two ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Two ℂ)) ∧
      IsZinbielNilpotent (z4Two ℂ) ∧ Module.finrank ℂ (zinbielQuasiCentroid (z4Two ℂ)) = 6) ∧
    (Nontrivial (algRing (z4Ten ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z4Ten ℂ)) ∧
      IsZinbielNilpotent (z4Ten ℂ) ∧ (∀ x y z : algRing (z4Ten ℂ), (x * y) * z = x * (y * z)) ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Ten ℂ)) = 6) ∧
    (Nontrivial (algRing (z4Zero ℂ)) ∧ IsZinbielNilpotent (z4Zero ℂ) ∧
      (∀ x y z : algRing (z4Zero ℂ), (x * y) * z = x * (y * z)) ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z4Zero ℂ)) = 16) :=
  ⟨⟨fin4_nontrivial _, fin4_nonZeroMul (z4One_prec_apply ℂ) 0 0 1 (by simp),
      isZinbielNilpotent_z4One, finrank_zinbielQuasiCentroid_z4One⟩,
    with_st4 (z4Two_prec_apply ℂ) 0 0 2 (hP := finrank_zinbielQuasiCentroid_z4Two),
    with_st4 (z4Ten_prec_apply ℂ) 0 0 3 (hP := ⟨fun x y z ↦ by
      ext k; simp [structBil_apply, Fin.sum_univ_four], finrank_zinbielQuasiCentroid_z4Ten⟩),
    ⟨fin4_nontrivial _, isZinbielNilpotent_z4Zero ℂ, fun x y z ↦ by simp [z4Zero_mul_eq_zero],
      finrank_zinbielQuasiCentroid_z4Zero⟩⟩

/-- Standard-axiom Case-2 disproof of `Corollary 4.10(i)` (`main.tex:866`): refutes both
directions of the claimed exception list `{Z₄¹, Z₄³, Z₄⁵, Z₄⁹}` — `Z₄¹` and `Z₄⁵` have small
quasi-centroids, while `Z₄²`, `Z₄¹⁰`, and `Z₄¹¹` do not (and `Z₄¹⁰` is explicitly non-isomorphic
to `Z₄¹`, `Z₄³`, `Z₄⁵`, and `Z₄⁹(α)` for all `α`). -/
theorem cor_4_10_part1_disproof :
    (IsSmallQuasiCentroid (z4One ℂ) ∧ IsSmallQuasiCentroid (z4Five ℂ)) ∧
    (¬ IsSmallQuasiCentroid (z4Two ℂ) ∧ ¬ IsSmallQuasiCentroid (z4Ten ℂ) ∧
      ¬ IsSmallQuasiCentroid (z4Eleven ℂ)) ∧
    (IsEmpty (ZinbielEquiv (z4Ten ℂ) (z4One ℂ)) ∧ IsEmpty (ZinbielEquiv (z4Ten ℂ) (z4Three ℂ)) ∧
      IsEmpty (ZinbielEquiv (z4Ten ℂ) (z4Five ℂ)) ∧
      (∀ α : ℂ, IsEmpty (ZinbielEquiv (z4Ten ℂ) (z4Nine ℂ α)))) := by
  refine ⟨⟨isSmallQuasiCentroid_z4One, isSmallQuasiCentroid_z4Five⟩,
    ⟨not_isSmallQuasiCentroid_z4Two, not_isSmallQuasiCentroid_z4Ten,
      not_isSmallQuasiCentroid_z4Eleven⟩,
    ⟨⟨fun e ↦ absurd (finrank_zinbielQuasiCentroid_congr e) (by
      rw [finrank_zinbielQuasiCentroid_z4Ten, finrank_zinbielQuasiCentroid_z4One]; decide)⟩,
    ⟨fun e ↦ two_ne_zero <| (show (2 : ℂ) = (e ((e.symm (structBasis (z4Three ℂ) 0) *
        e.symm (structBasis (z4Three ℂ) 0)) * e.symm (structBasis (z4Three ℂ) 0))).val 3 by
      simp [structBil_apply, Fin.sum_univ_four]).trans (by
      rw [show ∀ x y z : algRing (z4Ten ℂ), (x * y) * z = 0 from fun x y z ↦ by
        ext k; simp [structBil_apply, Fin.sum_univ_four], map_zero]; rfl)⟩,
    ⟨fun e ↦ absurd (finrank_zinbielQuasiCentroid_congr e) (by
      rw [finrank_zinbielQuasiCentroid_z4Ten, finrank_zinbielQuasiCentroid_z4Five]; decide)⟩,
    fun α ↦ ⟨fun e ↦ by
      let u := e.symm (structBasis (z4Nine ℂ α) 2)
      have hc (j : Fin 4) := congrArg (fun x : algRing (z4Ten ℂ) ↦ x.val 3)
        (e.injective (by ext k; simp [u, structBil_apply, Fin.sum_univ_four]) :
          u * structBasis (z4Ten ℂ) j = structBasis (z4Ten ℂ) j * u)
      have c0 : u.val 0 - u.val 1 + u.val 2 = u.val 0 + u.val 2 := by
        simpa [structBil_apply, Fin.sum_univ_four] using hc 0
      have c1 : u.val 1 = -u.val 0 + u.val 1 := by
        simpa [structBil_apply, Fin.sum_univ_four] using hc 1
      have huu : u * u = 0 := by ext k; simp [structBil_apply, Fin.sum_univ_four,
        show u.val 1 = 0 by linear_combination -c0, show u.val 0 = 0 by linear_combination c1]
      exact one_ne_zero <| (show (1 : ℂ) = (e (u * u)).val 3 by
        simp [u, structBil_apply, Fin.sum_univ_four]).trans (by rw [huu, map_zero]; rfl)⟩⟩⟩

/-- Standard-axiom Case-2 disproof of `Corollary 4.10(ii)` (`main.tex:867`): `Z₄⁰`, `Z₄¹`, `Z₄⁴`,
`Z₄⁵`, `Z₄⁶`, `Z₄⁷`, `Z₄⁸(α)`, and `Z₄¹²` all have small quasi-centroids. -/
theorem cor_4_10_part2_disproof :
    IsSmallQuasiCentroid (z4Zero ℂ) ∧ IsSmallQuasiCentroid (z4One ℂ) ∧
    IsSmallQuasiCentroid (z4Four ℂ) ∧ IsSmallQuasiCentroid (z4Five ℂ) ∧
    IsSmallQuasiCentroid (z4Six ℂ) ∧ IsSmallQuasiCentroid (z4Seven ℂ) ∧
    (∀ α : ℂ, IsSmallQuasiCentroid (z4Eight ℂ α)) ∧ IsSmallQuasiCentroid (z4Twelve ℂ) :=
  ⟨isSmallQuasiCentroid_z4Zero ℂ, isSmallQuasiCentroid_z4One, isSmallQuasiCentroid_z4Four,
    isSmallQuasiCentroid_z4Five, isSmallQuasiCentroid_z4Six, isSmallQuasiCentroid_z4Seven,
    isSmallQuasiCentroid_z4Eight, isSmallQuasiCentroid_z4Twelve⟩

end Disproofs

end Papers.arxiv_2411_09532
