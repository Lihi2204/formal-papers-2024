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

public import Papers.arxiv_2411_09532.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Concrete Zinbiel Algebras, 2D Classification Repair, and 4D Disproofs

Concrete 2D, 3D, and 4D Zinbiel algebras from Section 4 of Basdouri, Lerbet, and Mosbahi
(`arXiv:2411.09532`), together with the repaired 2D classification and the refutations of the
4D classification statement.

## Source correspondence

- `main.tex` (`arXiv:2411.09532`):
  - `L492–495`: 2-dimensional Zinbiel algebra statement (repaired).
  - `L531–540`: 3-dimensional concrete algebras `Z₃¹`–`Z₃⁷`.
  - `L643–661`: 4-dimensional concrete algebras `Z₄¹`–`Z₄¹⁶` and disproofs.

## Formalization notes

See `Papers/arxiv_2411_09532/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the Case-1 repair of `\label{t1}` and Case-2 refutations of `\label{t3}`.
-/

public section

namespace Papers.arxiv_2411_09532

section Helpers

private theorem structZinbiel_prec_apply' {n : ℕ} {R : Type*} [CommRing R]
    (γ : Fin n → Fin n → Fin n → R) (hγ : IsZinbielOp (structBil γ)) (x y : Fin n → R) :
    (structZinbiel γ hγ).prec x y = structBil γ x y :=
  LinearMap.congr_fun (LinearMap.congr_fun (structZinbiel_prec γ hγ) x) y

private theorem structZinbiel_mul_val {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (hγ : IsZinbielOp (structBil γ))
    (x y : algRing (structZinbiel γ hγ)) :
    (x * y).val = structBil γ x.val y.val :=
  (LinearMap.BilinAlg.mul_val x y).trans (structZinbiel_prec_apply' γ hγ x.val y.val)

private theorem isZinbielOp_of_ann_range {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (isOut : Fin n → Prop)
    (hout : ∀ i j t, ¬ isOut t → γ i j t = 0)
    (hann : ∀ t, isOut t → ∀ k p, γ t k p = 0 ∧ γ k t p = 0) :
    IsZinbielOp (structBil γ) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  have hL : ∀ t, γ i j t * γ t k p = 0 := fun t ↦ by
    by_cases ht : isOut t
    · rw [(hann t ht k p).1, mul_zero]
    · rw [hout i j t ht, zero_mul]
  have hR : ∀ t, γ i t p * (γ j k t + γ k j t) = 0 := fun t ↦ by
    by_cases ht : isOut t
    · rw [(hann t ht i p).2, zero_mul]
    · rw [hout j k t ht, hout k j t ht, add_zero, mul_zero]
  rw [Finset.sum_eq_zero fun t _ ↦ hL t, Finset.sum_eq_zero fun t _ ↦ hR t]

private theorem isZinbielOp_zero {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (h : ∀ i j k, γ i j k = 0) :
    IsZinbielOp (structBil γ) :=
  isZinbielOp_of_ann_range (fun _ ↦ False) (fun i j k _ ↦ h i j k) (fun _ h ↦ h.elim)

private theorem isZinbielOp_of_fin3_out2 {R : Type*} [CommRing R]
    {γ : Fin 3 → Fin 3 → Fin 3 → R} (h01 : ∀ i j k, k ≠ 2 → γ i j k = 0)
    (h2 : ∀ k p, γ 2 k p = 0 ∧ γ k 2 p = 0) : IsZinbielOp (structBil γ) :=
  isZinbielOp_of_ann_range (fun t ↦ t = 2) h01 (fun _ ht k p ↦ ht ▸ h2 k p)

private theorem isZinbielOp_of_fin4_out3 {R : Type*} [CommRing R]
    {γ : Fin 4 → Fin 4 → Fin 4 → R} (h012 : ∀ i j k, k ≠ 3 → γ i j k = 0)
    (h3 : ∀ k p, γ 3 k p = 0 ∧ γ k 3 p = 0) : IsZinbielOp (structBil γ) :=
  isZinbielOp_of_ann_range (fun t ↦ t = 3) h012 (fun _ ht k p ↦ ht ▸ h3 k p)

private theorem isZinbielOp_of_fin4_out23 {R : Type*} [CommRing R]
    {γ : Fin 4 → Fin 4 → Fin 4 → R} (h01 : ∀ i j k, k ≠ 2 → k ≠ 3 → γ i j k = 0)
    (h2 : ∀ k p, γ 2 k p = 0 ∧ γ k 2 p = 0) (h3 : ∀ k p, γ 3 k p = 0 ∧ γ k 3 p = 0) :
    IsZinbielOp (structBil γ) :=
  isZinbielOp_of_ann_range (fun t ↦ t = 2 ∨ t = 3)
    (fun i j t ht ↦ by push Not at ht; exact h01 i j t ht.1 ht.2)
    (fun _ ht k p ↦ by rcases ht with rfl | rfl; exacts [h2 k p, h3 k p])

private theorem zinbielPower_coord_zero_step {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (hγ : IsZinbielOp (structBil γ))
    {t : ℕ} (ht : 1 ≤ t) (Q P : Fin n → Prop)
    (hQ : ∀ w ∈ zinbielPower (structZinbiel γ hγ) t, ∀ j, Q j → w.val j = 0)
    (hstep : ∀ i j k, P k → Q j ∨ γ i j k = 0) :
    ∀ w ∈ zinbielPower (structZinbiel γ hγ) (t + 1), ∀ k, P k → w.val k = 0 := by
  rw [zinbielPower_succ_of_pos _ ht]
  intro w hw
  refine Submodule.span_induction (p := fun u _ ↦ ∀ k, P k → u.val k = 0) ?_ (fun _ _ ↦ rfl)
    (fun u v _ _ hu hv k hk ↦ by simp [hu k hk, hv k hk])
    (fun r u _ hu k hk ↦ by simp [hu k hk]) hw
  rintro _ ⟨a, _, y, hy, rfl⟩ k hk
  rw [structZinbiel_mul_val hγ, structBil_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases hstep i j k hk with hqj | hγ0
  · rw [hQ y hy j hqj, mul_zero, zero_mul]
  · rw [hγ0, mul_zero]

private theorem zinbielPower_eq_bot_of_coord_zero {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (hγ : IsZinbielOp (structBil γ))
    {t : ℕ} (ht : 1 ≤ t) (Q : Fin n → Prop)
    (hQ : ∀ w ∈ zinbielPower (structZinbiel γ hγ) t, ∀ j, Q j → w.val j = 0)
    (hkill : ∀ i j k, Q j ∨ γ i j k = 0) : zinbielPower (structZinbiel γ hγ) (t + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [Submodule.mem_bot]
  ext k
  exact zinbielPower_coord_zero_step hγ ht Q (fun _ ↦ True) hQ
    (fun i j m _ ↦ hkill i j m) w hw k trivial

private theorem zinbielPower_three_eq_bot_of_ann_range {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (hγ : IsZinbielOp (structBil γ)) (isOut : Fin n → Prop)
    (hout : ∀ i j t, ¬ isOut t → γ i j t = 0)
    (hann : ∀ t, isOut t → ∀ k p, γ t k p = 0 ∧ γ k t p = 0) :
    zinbielPower (structZinbiel γ hγ) 3 = ⊥ := by
  have h2 : ∀ w ∈ zinbielPower (structZinbiel γ hγ) 2, ∀ j, ¬ isOut j → w.val j = 0 :=
    zinbielPower_coord_zero_step hγ (by omega : 1 ≤ 1) (fun _ ↦ False) (fun t ↦ ¬ isOut t)
      (fun _ _ _ h ↦ h.elim) (fun i j k hk ↦ Or.inr (hout i j k hk))
  exact zinbielPower_eq_bot_of_coord_zero hγ (by omega : 1 ≤ 2) (fun t ↦ ¬ isOut t) h2
    fun i j k ↦ by
      by_cases hj : isOut j
      · exact Or.inr (hann j hj i k).2
      · exact Or.inl hj

private theorem isZinbielOp_of_fin4_t2 {R : Type*} [CommRing R]
    {γ : Fin 4 → Fin 4 → Fin 4 → R} (h01 : ∀ i j, γ i j 0 = 0 ∧ γ i j 1 = 0)
    (h3 : ∀ a b c, γ 3 a b = 0 ∧ γ c 3 b = 0)
    (hp : ∀ t, t ≠ 3 → ∀ a, γ 2 a t = 0 ∧ γ a 2 t = 0)
    (h2 : ∀ i j k, γ i j 2 * γ 2 k 3 = γ i 2 3 * (γ j k 2 + γ k j 2)) :
    IsZinbielOp (structBil γ) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  have hsumL : ∑ t : Fin 4, γ i j t * γ t k p = γ i j 2 * γ 2 k p := by
    rw [Fin.sum_univ_four]; simp [(h01 i j).1, (h01 i j).2, (h3 k p i).1]
  have hsumR : ∑ t : Fin 4, γ i t p * (γ j k t + γ k j t) = γ i 2 p * (γ j k 2 + γ k j 2) := by
    rw [Fin.sum_univ_four]
    simp [(h01 j k).1, (h01 k j).1, (h01 j k).2, (h01 k j).2, (h3 k p i).2]
  rw [hsumL, hsumR]
  by_cases hp3 : p = 3
  · subst hp3; exact h2 i j k
  · simp [(hp p hp3 k).1, (hp p hp3 i).2]

private theorem isNonZeroMul_of_struct_ne_zero {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} {hγ : IsZinbielOp (structBil γ)}
    (i j k : Fin n) (h : γ i j k ≠ 0) :
    NonAssocAlgebra.IsNonZeroMul (algRing (structZinbiel γ hγ)) := by
  refine ⟨structBasis _ i, structBasis _ j, fun heq ↦ h ?_⟩
  have hk := congrArg (fun x : algRing (structZinbiel γ hγ) ↦ x.val k) heq
  rwa [structZinbiel_mul_val hγ, structBasis_val, structBasis_val, structBil_basis,
    LinearMap.BilinAlg.zero_val, Pi.zero_apply] at hk

private theorem zinbielPower_ne_bot_of_struct_mul_ne_zero {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (hγ : IsZinbielOp (structBil γ))
    (i j k p : Fin n) (h : ∑ t : Fin n, γ j k t * γ i t p ≠ 0) :
    zinbielPower (structZinbiel γ hγ) 3 ≠ ⊥ := by
  let Z := structZinbiel γ hγ
  have hmem : structBasis Z i * (structBasis Z j * structBasis Z k) ∈ zinbielPower Z 3 := by
    rw [zinbielPower_succ_of_pos Z (by omega : 1 ≤ 2),
      zinbielPower_succ_of_pos Z (by omega : 1 ≤ 1), zinbielPower_one]
    exact NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top
      (NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top)
  intro hbot
  have hp := congrArg (fun x : algRing Z ↦ x.val p) ((Submodule.mem_bot R).mp (hbot ▸ hmem))
  have hy : (structBasis Z j * structBasis Z k).val = γ j k := by
    ext t; rw [structZinbiel_mul_val hγ, structBasis_val, structBasis_val, structBil_basis]
  rw [structZinbiel_mul_val hγ, structBasis_val, hy, structBil_apply,
    LinearMap.BilinAlg.zero_val, Pi.zero_apply, Finset.sum_eq_single i] at hp
  · simp only [Pi.single_eq_same, one_mul] at hp; exact h hp
  · intro a _ hai; simp [hai]
  · simp

private theorem isEmpty_zinbielEquiv_of_zero_mul {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (hz : ∀ x y : algRing Z₁, x * y = 0) (hnz : NonAssocAlgebra.IsNonZeroMul (algRing Z₂)) :
    IsEmpty (ZinbielEquiv Z₁ Z₂) :=
  ⟨fun e ↦ by
    obtain ⟨x, y, hxy⟩ := (NonAssocAlgebra.isNonZeroMul_congr e).mpr hnz
    exact hxy (hz x y)⟩

private theorem isEmpty_zinbielEquiv_of_power_three {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (h1 : zinbielPower Z₁ 3 ≠ ⊥) (h2 : zinbielPower Z₂ 3 = ⊥) :
    IsEmpty (ZinbielEquiv Z₁ Z₂) :=
  ⟨fun e ↦ by
    have hmap := NonAssocAlgebra.lowerPower_map e 3
    rw [← zinbielPower_eq_lowerPower Z₁ (by omega), ← zinbielPower_eq_lowerPower Z₂ (by omega),
      h2, Submodule.map_eq_bot_iff] at hmap
    exact h1 hmap⟩

private theorem isEmpty_zinbielEquiv_of_center_pair {R : Type*} [CommRing R] [Nontrivial R]
    {Z₁ Z₂ : ZinbielAlgebra R (Fin 4 → R)} (u₁ u₂ : algRing Z₁)
    (hu₁ : u₁ ∈ zinbielCenter Z₁) (hu₂ : u₂ ∈ zinbielCenter Z₁)
    (hli : ∀ a b : R, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0)
    (hzero : ∀ w ∈ zinbielCenter Z₂, ∀ j : Fin 4, j ≠ 3 → w.val j = 0) :
    IsEmpty (ZinbielEquiv Z₁ Z₂) :=
  ⟨fun e ↦ by
    have hmem : ∀ u ∈ zinbielCenter Z₁, e u ∈ zinbielCenter Z₂ := fun u hu ↦ by
      rw [NonAssocAlgebra.mem_annihilator_iff] at hu ⊢
      intro y
      rw [← e.apply_symm_apply y, ← map_mul, (hu (e.symm y)).1, map_zero,
        ← map_mul, (hu (e.symm y)).2, map_zero]
      exact ⟨rfl, rfl⟩
    have hv₁ := hzero (e u₁) (hmem u₁ hu₁)
    have hv₂ := hzero (e u₂) (hmem u₂ hu₂)
    have hpre : (e u₂).val 3 • u₁ + (-(e u₁).val 3) • u₂ = 0 := e.injective <| by
      simp only [map_add, map_zero]
      ext j; by_cases hj : j = 3
      · subst hj; simp [mul_comm, add_neg_cancel]
      · simp [hv₁ j hj, hv₂ j hj]
    obtain ⟨h2, _⟩ := hli _ _ hpre
    have hu2_zero : u₂ = 0 := e.injective <| by
      ext j; by_cases hj : j = 3
      · subst hj; simpa using h2
      · simpa using hv₂ j hj
    exact one_ne_zero (hli 0 1 (by simp [hu2_zero])).2⟩

private theorem structZinbiel_center_of_ann_basis {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (hγ : IsZinbielOp (structBil γ))
    (k : Fin n) (hk : ∀ i p, γ k i p = 0 ∧ γ i k p = 0) :
    structBasis (structZinbiel γ hγ) k ∈ zinbielCenter (structZinbiel γ hγ) := by
  rw [NonAssocAlgebra.mem_annihilator_iff]
  intro y
  constructor <;>
  · ext p; rw [structZinbiel_mul_val hγ, structBasis_val, structBil_apply,
      LinearMap.BilinAlg.zero_val, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; simp [(hk _ p).1]
    · subst hi; simp [(hk j p).1]
    · subst hj; simp [(hk i p).2]
    · simp [hi, hj]

end Helpers

section TwoDimAlgebras

/-- Structure constants of the two-dimensional abelian Zinbiel algebra `Z₂⁰` (zero product). -/
def z2ZeroStruct (R : Type*) [Zero R] (_ _ _ : Fin 2) : R := 0
@[simp] theorem z2ZeroStruct_apply (R : Type*) [Zero R] (i j k : Fin 2) :
    z2ZeroStruct R i j k = 0 := (rfl)
theorem isZinbielOp_z2ZeroStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z2ZeroStruct R)) := isZinbielOp_zero (fun _ _ _ ↦ rfl)
/-- The two-dimensional abelian Zinbiel algebra `Z₂⁰` over `R`. -/
def z2Zero (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 2 → R) :=
  structZinbiel (z2ZeroStruct R) (isZinbielOp_z2ZeroStruct R)
@[simp] theorem z2Zero_prec_apply (R : Type*) [CommRing R] (x y : Fin 2 → R) :
    (z2Zero R).prec x y = structBil (z2ZeroStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z2Zero_mul_val (R : Type*) [CommRing R] (x y : algRing (z2Zero R)) :
    (x * y).val = structBil (z2ZeroStruct R) x.val y.val := structZinbiel_mul_val _ x y

theorem z2Zero_mul_eq_zero (R : Type*) [CommRing R] (x y : algRing (z2Zero R)) : x * y = 0 := by
  ext k; simp

theorem zinbielPower_z2Zero_three (R : Type*) [CommRing R] : zinbielPower (z2Zero R) 3 = ⊥ :=
  zinbielPower_three_eq_bot_of_ann_range (isZinbielOp_z2ZeroStruct R)
    (fun _ ↦ False) (fun _ _ _ _ ↦ rfl) (fun _ h ↦ h.elim)

theorem isZinbielNilpotent_z2Zero (R : Type*) [CommRing R] : IsZinbielNilpotent (z2Zero R) :=
  (isZinbielNilpotent_iff _).mpr ⟨3, by omega, zinbielPower_z2Zero_three R⟩

theorem isNonZeroMul_z2One (R : Type*) [CommRing R] [Nontrivial R] :
    NonAssocAlgebra.IsNonZeroMul (algRing (z2One R)) := by
  refine ⟨structBasis (z2One R) 0, structBasis (z2One R) 0, fun heq ↦ ?_⟩
  have h1 := congrArg (fun x : algRing (z2One R) ↦ x.val 1) heq
  simp [Fin.sum_univ_two] at h1

end TwoDimAlgebras

section ThreeDimAlgebras

/-- Structure constants of `Z₃¹` (`eᵢ · eⱼ = 0`). -/
def z3OneStruct (R : Type*) [Zero R] (_ _ _ : Fin 3) : R := 0
@[simp] theorem z3OneStruct_apply (R : Type*) [Zero R] (i j k : Fin 3) :
    z3OneStruct R i j k = 0 := (rfl)
theorem isZinbielOp_z3OneStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z3OneStruct R)) := isZinbielOp_zero (fun _ _ _ ↦ rfl)
/-- The three-dimensional abelian Zinbiel algebra `Z₃¹` over `R`. -/
def z3One (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 3 → R) :=
  structZinbiel (z3OneStruct R) (isZinbielOp_z3OneStruct R)
@[simp] theorem z3One_prec_apply (R : Type*) [CommRing R] (x y : Fin 3 → R) :
    (z3One R).prec x y = structBil (z3OneStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z3One_mul_val (R : Type*) [CommRing R] (x y : algRing (z3One R)) :
    (x * y).val = structBil (z3OneStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₃²` (`e₀ · e₀ = e₂`). -/
def z3TwoStruct (R : Type*) [Zero R] [One R] (i j k : Fin 3) : R :=
  if k = 2 then (if i = 0 ∧ j = 0 then 1 else 0) else 0
@[simp] theorem z3TwoStruct_apply (R : Type*) [Zero R] [One R] (i j k : Fin 3) :
    z3TwoStruct R i j k = if k = 2 then (if i = 0 ∧ j = 0 then 1 else 0) else 0 := (rfl)
theorem isZinbielOp_z3TwoStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z3TwoStruct R)) :=
  isZinbielOp_of_fin3_out2 (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
/-- The three-dimensional Zinbiel algebra `Z₃²` (`e₀ · e₀ = e₂`) over `R`. -/
def z3Two (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 3 → R) :=
  structZinbiel (z3TwoStruct R) (isZinbielOp_z3TwoStruct R)
@[simp] theorem z3Two_prec_apply (R : Type*) [CommRing R] (x y : Fin 3 → R) :
    (z3Two R).prec x y = structBil (z3TwoStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z3Two_mul_val (R : Type*) [CommRing R] (x y : algRing (z3Two R)) :
    (x * y).val = structBil (z3TwoStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₃³` (`e₀ · e₀ = e₂`, `e₁ · e₁ = e₂`). -/
def z3ThreeStruct (R : Type*) [Zero R] [One R] (i j k : Fin 3) : R :=
  if k = 2 then (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0) else 0
@[simp] theorem z3ThreeStruct_apply (R : Type*) [Zero R] [One R] (i j k : Fin 3) :
    z3ThreeStruct R i j k =
      if k = 2 then (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0) else 0 := (rfl)
theorem isZinbielOp_z3ThreeStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z3ThreeStruct R)) :=
  isZinbielOp_of_fin3_out2 (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
/-- The three-dimensional Zinbiel algebra `Z₃³` (`e₀ · e₀ = e₂`, `e₁ · e₁ = e₂`) over `R`. -/
def z3Three (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 3 → R) :=
  structZinbiel (z3ThreeStruct R) (isZinbielOp_z3ThreeStruct R)
@[simp] theorem z3Three_prec_apply (R : Type*) [CommRing R] (x y : Fin 3 → R) :
    (z3Three R).prec x y = structBil (z3ThreeStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z3Three_mul_val (R : Type*) [CommRing R] (x y : algRing (z3Three R)) :
    (x * y).val = structBil (z3ThreeStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₃⁴` (`e₀ · e₁ = 2⁻¹ e₂`, `e₁ · e₀ = -(2⁻¹) e₂`). -/
def z3FourStruct (R : Type*) [Field R] (i j k : Fin 3) : R :=
  if k = 2 then
    (if i = 0 ∧ j = 1 then (2 : R)⁻¹ else if i = 1 ∧ j = 0 then -(2 : R)⁻¹ else 0)
  else 0
@[simp] theorem z3FourStruct_apply (R : Type*) [Field R] (i j k : Fin 3) :
    z3FourStruct R i j k = if k = 2 then
      (if i = 0 ∧ j = 1 then (2 : R)⁻¹ else if i = 1 ∧ j = 0 then -(2 : R)⁻¹ else 0)
    else 0 := (rfl)
theorem isZinbielOp_z3FourStruct (R : Type*) [Field R] :
    IsZinbielOp (structBil (z3FourStruct R)) :=
  isZinbielOp_of_fin3_out2 (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
/-- The three-dimensional Zinbiel algebra `Z₃⁴` over a field `R`. -/
def z3Four (R : Type*) [Field R] : ZinbielAlgebra R (Fin 3 → R) :=
  structZinbiel (z3FourStruct R) (isZinbielOp_z3FourStruct R)
@[simp] theorem z3Four_prec_apply (R : Type*) [Field R] (x y : Fin 3 → R) :
    (z3Four R).prec x y = structBil (z3FourStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z3Four_mul_val (R : Type*) [Field R] (x y : algRing (z3Four R)) :
    (x * y).val = structBil (z3FourStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₃⁵` (`e₁ · e₀ = e₂`). -/
def z3FiveStruct (R : Type*) [Zero R] [One R] (i j k : Fin 3) : R :=
  if k = 2 then (if i = 1 ∧ j = 0 then 1 else 0) else 0
@[simp] theorem z3FiveStruct_apply (R : Type*) [Zero R] [One R] (i j k : Fin 3) :
    z3FiveStruct R i j k = if k = 2 then (if i = 1 ∧ j = 0 then 1 else 0) else 0 := (rfl)
theorem isZinbielOp_z3FiveStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z3FiveStruct R)) :=
  isZinbielOp_of_fin3_out2 (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
/-- The three-dimensional Zinbiel algebra `Z₃⁵` (`e₁ · e₀ = e₂`) over `R`. -/
def z3Five (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 3 → R) :=
  structZinbiel (z3FiveStruct R) (isZinbielOp_z3FiveStruct R)
@[simp] theorem z3Five_prec_apply (R : Type*) [CommRing R] (x y : Fin 3 → R) :
    (z3Five R).prec x y = structBil (z3FiveStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z3Five_mul_val (R : Type*) [CommRing R] (x y : algRing (z3Five R)) :
    (x * y).val = structBil (z3FiveStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₃⁶(λ)` (`e₀ · e₀ = e₂`, `e₀ · e₁ = e₂`, `e₁ · e₁ = λ e₂`). -/
def z3SixStruct (R : Type*) [Zero R] [One R] (lam : R) (i j k : Fin 3) : R :=
  if k = 2 then
    (if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then lam else 0)
  else 0
@[simp] theorem z3SixStruct_apply (R : Type*) [Zero R] [One R] (lam : R) (i j k : Fin 3) :
    z3SixStruct R lam i j k = if k = 2 then
      (if i = 0 ∧ j = 0 then 1
      else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then lam else 0)
    else 0 := (rfl)
theorem isZinbielOp_z3SixStruct (R : Type*) [CommRing R] (lam : R) :
    IsZinbielOp (structBil (z3SixStruct R lam)) :=
  isZinbielOp_of_fin3_out2 (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
/-- The three-dimensional Zinbiel algebra `Z₃⁶(λ)` over `R`. -/
def z3Six (R : Type*) [CommRing R] (lam : R) : ZinbielAlgebra R (Fin 3 → R) :=
  structZinbiel (z3SixStruct R lam) (isZinbielOp_z3SixStruct R lam)
@[simp] theorem z3Six_prec_apply (R : Type*) [CommRing R] (lam : R) (x y : Fin 3 → R) :
    (z3Six R lam).prec x y = structBil (z3SixStruct R lam) x y :=
  structZinbiel_prec_apply' _ _ x y
theorem z3Six_mul_val (R : Type*) [CommRing R] (lam : R) (x y : algRing (z3Six R lam)) :
    (x * y).val = structBil (z3SixStruct R lam) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₃⁷` (`e₀ · e₀ = e₁`, `e₀ · e₁ = 2⁻¹ e₂`, `e₁ · e₀ = e₂`). -/
def z3SevenStruct (R : Type*) [Field R] (i j k : Fin 3) : R :=
  if k = 1 then (if i = 0 ∧ j = 0 then 1 else 0)
  else if k = 2 then (if i = 0 ∧ j = 1 then (2 : R)⁻¹ else if i = 1 ∧ j = 0 then 1 else 0)
  else 0
@[simp] theorem z3SevenStruct_apply (R : Type*) [Field R] (i j k : Fin 3) :
    z3SevenStruct R i j k = if k = 1 then (if i = 0 ∧ j = 0 then 1 else 0)
      else if k = 2 then (if i = 0 ∧ j = 1 then (2 : R)⁻¹ else if i = 1 ∧ j = 0 then 1 else 0)
      else 0 := (rfl)
theorem isZinbielOp_z3SevenStruct (R : Type*) [Field R] [NeZero (2 : R)] :
    IsZinbielOp (structBil (z3SevenStruct R)) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0 ∧ p = 2
  · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
    simp [← two_mul, inv_mul_cancel₀ h2]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases p <;> simp_all
/-- The three-dimensional Zinbiel algebra `Z₃⁷` over a field `R` with `2 ≠ 0`. -/
def z3Seven (R : Type*) [Field R] [NeZero (2 : R)] : ZinbielAlgebra R (Fin 3 → R) :=
  structZinbiel (z3SevenStruct R) (isZinbielOp_z3SevenStruct R)
@[simp] theorem z3Seven_prec_apply (R : Type*) [Field R] [NeZero (2 : R)] (x y : Fin 3 → R) :
    (z3Seven R).prec x y = structBil (z3SevenStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z3Seven_mul_val (R : Type*) [Field R] [NeZero (2 : R)] (x y : algRing (z3Seven R)) :
    (x * y).val = structBil (z3SevenStruct R) x.val y.val := structZinbiel_mul_val _ x y

end ThreeDimAlgebras

section FourDimAlgebras

/-- Structure constants of the four-dimensional abelian Zinbiel algebra `Z₄⁰` (zero product). -/
def z4ZeroStruct (R : Type*) [Zero R] (_ _ _ : Fin 4) : R := 0
@[simp] theorem z4ZeroStruct_apply (R : Type*) [Zero R] (i j k : Fin 4) :
    z4ZeroStruct R i j k = 0 := (rfl)
theorem isZinbielOp_z4ZeroStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4ZeroStruct R)) := isZinbielOp_zero (fun _ _ _ ↦ rfl)
/-- The four-dimensional abelian Zinbiel algebra `Z₄⁰` over `R`. -/
def z4Zero (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4ZeroStruct R) (isZinbielOp_z4ZeroStruct R)
@[simp] theorem z4Zero_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4Zero R).prec x y = structBil (z4ZeroStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4Zero_mul_val (R : Type*) [CommRing R] (x y : algRing (z4Zero R)) :
    (x * y).val = structBil (z4ZeroStruct R) x.val y.val := structZinbiel_mul_val _ x y

theorem z4Zero_mul_eq_zero (R : Type*) [CommRing R] (x y : algRing (z4Zero R)) : x * y = 0 := by
  ext k; simp

theorem zinbielPower_z4Zero_three (R : Type*) [CommRing R] : zinbielPower (z4Zero R) 3 = ⊥ :=
  zinbielPower_three_eq_bot_of_ann_range (isZinbielOp_z4ZeroStruct R)
    (fun _ ↦ False) (fun _ _ _ _ ↦ rfl) (fun _ h ↦ h.elim)

theorem isZinbielNilpotent_z4Zero (R : Type*) [CommRing R] : IsZinbielNilpotent (z4Zero R) :=
  (isZinbielNilpotent_iff _).mpr ⟨3, by omega, zinbielPower_z4Zero_three R⟩

/-- Structure constants of `Z₄¹`: `e₀e₀=e₁, e₀e₁=e₂, e₁e₀=2e₂, e₀e₂=e₃, e₁e₁=3e₃, e₂e₀=3e₃`. -/
def z4OneStruct (R : Type*) [CommRing R] (i j k : Fin 4) : R :=
  if k = 1 then (if i = 0 ∧ j = 0 then 1 else 0)
  else if k = 2 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 2 else 0)
  else if k = 3 then
    (if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 3 else if i = 2 ∧ j = 0 then 3 else 0)
  else 0
@[simp] theorem z4OneStruct_apply (R : Type*) [CommRing R] (i j k : Fin 4) :
    z4OneStruct R i j k = if k = 1 then (if i = 0 ∧ j = 0 then 1 else 0)
      else if k = 2 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 2 else 0)
      else if k = 3 then
        (if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 3 else if i = 2 ∧ j = 0 then 3 else 0)
      else 0 := (rfl)
theorem isZinbielOp_z4OneStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4OneStruct R)) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  fin_cases p
  · simp
  · dsimp
    have hL : ∀ t, z4OneStruct R i j t * z4OneStruct R t k 1 = 0 := fun t ↦ by fin_cases t <;> simp
    have hR : ∀ t, z4OneStruct R i t 1 * (z4OneStruct R j k t + z4OneStruct R k j t) = 0 :=
      fun t ↦ by fin_cases t <;> simp
    rw [Finset.sum_eq_zero fun t _ ↦ hL t, Finset.sum_eq_zero fun t _ ↦ hR t]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp; ring
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring
/-- The four-dimensional Zinbiel algebra `Z₄¹` over `R`. -/
def z4One (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4OneStruct R) (isZinbielOp_z4OneStruct R)
@[simp] theorem z4One_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4One R).prec x y = structBil (z4OneStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4One_mul_val (R : Type*) [CommRing R] (x y : algRing (z4One R)) :
    (x * y).val = structBil (z4OneStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄²`: `e₀e₀=e₂, e₀e₁=e₃, e₀e₂=e₃, e₂e₀=2e₃`. -/
def z4TwoStruct (R : Type*) [CommRing R] (i j k : Fin 4) : R :=
  if k = 2 then (if i = 0 ∧ j = 0 then 1 else 0)
  else if k = 3 then
    (if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then 2 else 0)
  else 0
@[simp] theorem z4TwoStruct_apply (R : Type*) [CommRing R] (i j k : Fin 4) :
    z4TwoStruct R i j k = if k = 2 then (if i = 0 ∧ j = 0 then 1 else 0)
      else if k = 3 then
        (if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then 2 else 0)
      else 0 := (rfl)
theorem isZinbielOp_z4TwoStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4TwoStruct R)) :=
  isZinbielOp_of_fin4_t2 (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun t ht _ ↦ by fin_cases t <;> simp_all)
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp; ring)
/-- The four-dimensional Zinbiel algebra `Z₄²` over `R`. -/
def z4Two (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4TwoStruct R) (isZinbielOp_z4TwoStruct R)
@[simp] theorem z4Two_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4Two R).prec x y = structBil (z4TwoStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4Two_mul_val (R : Type*) [CommRing R] (x y : algRing (z4Two R)) :
    (x * y).val = structBil (z4TwoStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄³`: `e₀e₀=e₂, e₀e₂=e₃, e₁e₁=e₃, e₂e₀=2e₃`. -/
def z4ThreeStruct (R : Type*) [CommRing R] (i j k : Fin 4) : R :=
  if k = 2 then (if i = 0 ∧ j = 0 then 1 else 0)
  else if k = 3 then
    (if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then 2 else 0)
  else 0
@[simp] theorem z4ThreeStruct_apply (R : Type*) [CommRing R] (i j k : Fin 4) :
    z4ThreeStruct R i j k = if k = 2 then (if i = 0 ∧ j = 0 then 1 else 0)
      else if k = 3 then
        (if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then 2 else 0)
      else 0 := (rfl)
theorem isZinbielOp_z4ThreeStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4ThreeStruct R)) :=
  isZinbielOp_of_fin4_t2 (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun t ht _ ↦ by fin_cases t <;> simp_all)
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp; ring)
/-- The four-dimensional Zinbiel algebra `Z₄³` over `R`. -/
def z4Three (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4ThreeStruct R) (isZinbielOp_z4ThreeStruct R)
@[simp] theorem z4Three_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4Three R).prec x y = structBil (z4ThreeStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4Three_mul_val (R : Type*) [CommRing R] (x y : algRing (z4Three R)) :
    (x * y).val = structBil (z4ThreeStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄⁴`: `e₀e₁=e₂, e₀e₂=e₃, e₁e₀=-e₂`. -/
def z4FourStruct (R : Type*) [CommRing R] (i j k : Fin 4) : R :=
  if k = 2 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0)
  else if k = 3 then (if i = 0 ∧ j = 2 then 1 else 0) else 0
@[simp] theorem z4FourStruct_apply (R : Type*) [CommRing R] (i j k : Fin 4) :
    z4FourStruct R i j k =
      if k = 2 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0)
      else if k = 3 then (if i = 0 ∧ j = 2 then 1 else 0) else 0 := (rfl)
theorem isZinbielOp_z4FourStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4FourStruct R)) :=
  isZinbielOp_of_fin4_t2 (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun t ht _ ↦ by fin_cases t <;> simp_all)
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp)
/-- The four-dimensional Zinbiel algebra `Z₄⁴` over `R`. -/
def z4Four (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4FourStruct R) (isZinbielOp_z4FourStruct R)
@[simp] theorem z4Four_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4Four R).prec x y = structBil (z4FourStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4Four_mul_val (R : Type*) [CommRing R] (x y : algRing (z4Four R)) :
    (x * y).val = structBil (z4FourStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄⁵`: `e₀e₁=e₂, e₀e₂=e₃, e₁e₀=-e₂, e₁e₁=e₃`. -/
def z4FiveStruct (R : Type*) [CommRing R] (i j k : Fin 4) : R :=
  if k = 2 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0)
  else if k = 3 then (if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 1 else 0) else 0
@[simp] theorem z4FiveStruct_apply (R : Type*) [CommRing R] (i j k : Fin 4) :
    z4FiveStruct R i j k =
      if k = 2 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0)
      else if k = 3 then (if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 1 else 0)
      else 0 := (rfl)
theorem isZinbielOp_z4FiveStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4FiveStruct R)) :=
  isZinbielOp_of_fin4_t2 (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun t ht _ ↦ by fin_cases t <;> simp_all)
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp)
/-- The four-dimensional Zinbiel algebra `Z₄⁵` over `R`. -/
def z4Five (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4FiveStruct R) (isZinbielOp_z4FiveStruct R)
@[simp] theorem z4Five_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4Five R).prec x y = structBil (z4FiveStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4Five_mul_val (R : Type*) [CommRing R] (x y : algRing (z4Five R)) :
    (x * y).val = structBil (z4FiveStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄⁶`: `e₀e₀=e₃, e₀e₁=e₂, e₁e₀=-e₂, e₁e₁=-2e₂+e₃`. -/
def z4SixStruct (R : Type*) [CommRing R] (i j k : Fin 4) : R :=
  if k = 2 then
    (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then -2 else 0)
  else if k = 3 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0) else 0
@[simp] theorem z4SixStruct_apply (R : Type*) [CommRing R] (i j k : Fin 4) :
    z4SixStruct R i j k = if k = 2 then
      (if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then -2 else 0)
    else if k = 3 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0)
    else 0 := (rfl)
theorem isZinbielOp_z4SixStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4SixStruct R)) :=
  isZinbielOp_of_fin4_out23 (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
/-- The four-dimensional Zinbiel algebra `Z₄⁶` over `R`. -/
def z4Six (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4SixStruct R) (isZinbielOp_z4SixStruct R)
@[simp] theorem z4Six_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4Six R).prec x y = structBil (z4SixStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4Six_mul_val (R : Type*) [CommRing R] (x y : algRing (z4Six R)) :
    (x * y).val = structBil (z4SixStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄⁷`: `e₀e₁=e₂, e₁e₀=e₃, e₁e₁=-e₂`. -/
def z4SevenStruct (R : Type*) [CommRing R] (i j k : Fin 4) : R :=
  if k = 2 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then -1 else 0)
  else if k = 3 then (if i = 1 ∧ j = 0 then 1 else 0) else 0
@[simp] theorem z4SevenStruct_apply (R : Type*) [CommRing R] (i j k : Fin 4) :
    z4SevenStruct R i j k =
      if k = 2 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then -1 else 0)
      else if k = 3 then (if i = 1 ∧ j = 0 then 1 else 0) else 0 := (rfl)
theorem isZinbielOp_z4SevenStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4SevenStruct R)) :=
  isZinbielOp_of_fin4_out23 (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
/-- The four-dimensional Zinbiel algebra `Z₄⁷` over `R`. -/
def z4Seven (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4SevenStruct R) (isZinbielOp_z4SevenStruct R)
@[simp] theorem z4Seven_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4Seven R).prec x y = structBil (z4SevenStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4Seven_mul_val (R : Type*) [CommRing R] (x y : algRing (z4Seven R)) :
    (x * y).val = structBil (z4SevenStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄⁸(α)`: `e₀e₀=e₂, e₀e₁=e₃, e₁e₀=-α e₂, e₁e₁=-e₃`. -/
def z4EightStruct (R : Type*) [CommRing R] (α : R) (i j k : Fin 4) : R :=
  if k = 2 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -α else 0)
  else if k = 3 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then -1 else 0) else 0
@[simp] theorem z4EightStruct_apply (R : Type*) [CommRing R] (α : R) (i j k : Fin 4) :
    z4EightStruct R α i j k =
      if k = 2 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -α else 0)
      else if k = 3 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then -1 else 0)
      else 0 := (rfl)
theorem isZinbielOp_z4EightStruct (R : Type*) [CommRing R] (α : R) :
    IsZinbielOp (structBil (z4EightStruct R α)) :=
  isZinbielOp_of_fin4_out23 (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
/-- The four-dimensional Zinbiel algebra `Z₄⁸(α)` over `R`. -/
def z4Eight (R : Type*) [CommRing R] (α : R) : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4EightStruct R α) (isZinbielOp_z4EightStruct R α)
@[simp] theorem z4Eight_prec_apply (R : Type*) [CommRing R] (α : R) (x y : Fin 4 → R) :
    (z4Eight R α).prec x y = structBil (z4EightStruct R α) x y :=
  structZinbiel_prec_apply' _ _ x y
theorem z4Eight_mul_val (R : Type*) [CommRing R] (α : R) (x y : algRing (z4Eight R α)) :
    (x * y).val = structBil (z4EightStruct R α) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄⁹(α)`: `e₀e₀=e₃, e₀e₁=α e₃, e₁e₀=-α e₃, e₁e₁=e₃, e₂e₂=e₃`. -/
def z4NineStruct (R : Type*) [CommRing R] (α : R) (i j k : Fin 4) : R :=
  if k = 3 then
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then α else if i = 1 ∧ j = 0 then -α
    else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then 1 else 0
  else 0
@[simp] theorem z4NineStruct_apply (R : Type*) [CommRing R] (α : R) (i j k : Fin 4) :
    z4NineStruct R α i j k = if k = 3 then
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then α else if i = 1 ∧ j = 0 then -α
      else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then 1 else 0
    else 0 := (rfl)
theorem isZinbielOp_z4NineStruct (R : Type*) [CommRing R] (α : R) :
    IsZinbielOp (structBil (z4NineStruct R α)) :=
  isZinbielOp_of_fin4_out3 (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
/-- The four-dimensional Zinbiel algebra `Z₄⁹(α)` over `R`. -/
def z4Nine (R : Type*) [CommRing R] (α : R) : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4NineStruct R α) (isZinbielOp_z4NineStruct R α)
@[simp] theorem z4Nine_prec_apply (R : Type*) [CommRing R] (α : R) (x y : Fin 4 → R) :
    (z4Nine R α).prec x y = structBil (z4NineStruct R α) x y :=
  structZinbiel_prec_apply' _ _ x y
theorem z4Nine_mul_val (R : Type*) [CommRing R] (α : R) (x y : algRing (z4Nine R α)) :
    (x * y).val = structBil (z4NineStruct R α) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄¹⁰`: `e₀e₀=e₃, e₀e₂=e₃, e₁e₀=-e₃, e₁e₁=e₃, e₂e₀=e₃`. -/
def z4TenStruct (R : Type*) [CommRing R] (i j k : Fin 4) : R :=
  if k = 3 then
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 0 then -1
    else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then 1 else 0
  else 0
@[simp] theorem z4TenStruct_apply (R : Type*) [CommRing R] (i j k : Fin 4) :
    z4TenStruct R i j k = if k = 3 then
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 0 then -1
      else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then 1 else 0
    else 0 := (rfl)
theorem isZinbielOp_z4TenStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4TenStruct R)) :=
  isZinbielOp_of_fin4_out3 (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
/-- The four-dimensional Zinbiel algebra `Z₄¹⁰` over `R`. -/
def z4Ten (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4TenStruct R) (isZinbielOp_z4TenStruct R)
@[simp] theorem z4Ten_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4Ten R).prec x y = structBil (z4TenStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4Ten_mul_val (R : Type*) [CommRing R] (x y : algRing (z4Ten R)) :
    (x * y).val = structBil (z4TenStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄¹¹`: `e₀e₀=e₃, e₀e₁=e₃, e₁e₀=-e₃, e₂e₂=e₃`. -/
def z4ElevenStruct (R : Type*) [CommRing R] (i j k : Fin 4) : R :=
  if k = 3 then
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then -1 else if i = 2 ∧ j = 2 then 1 else 0
  else 0
@[simp] theorem z4ElevenStruct_apply (R : Type*) [CommRing R] (i j k : Fin 4) :
    z4ElevenStruct R i j k = if k = 3 then
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then -1 else if i = 2 ∧ j = 2 then 1 else 0
    else 0 := (rfl)
theorem isZinbielOp_z4ElevenStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4ElevenStruct R)) :=
  isZinbielOp_of_fin4_out3 (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
/-- The four-dimensional Zinbiel algebra `Z₄¹¹` over `R`. -/
def z4Eleven (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4ElevenStruct R) (isZinbielOp_z4ElevenStruct R)
@[simp] theorem z4Eleven_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4Eleven R).prec x y = structBil (z4ElevenStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4Eleven_mul_val (R : Type*) [CommRing R] (x y : algRing (z4Eleven R)) :
    (x * y).val = structBil (z4ElevenStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₄¹²` (and identically printed `Z₄¹³`–`Z₄¹⁶`): `e₀e₁=e₂, e₁e₀=e₃`. -/
def z4TwelveStruct (R : Type*) [Zero R] [One R] (i j k : Fin 4) : R :=
  if k = 2 then (if i = 0 ∧ j = 1 then 1 else 0)
  else if k = 3 then (if i = 1 ∧ j = 0 then 1 else 0) else 0
@[simp] theorem z4TwelveStruct_apply (R : Type*) [Zero R] [One R] (i j k : Fin 4) :
    z4TwelveStruct R i j k = if k = 2 then (if i = 0 ∧ j = 1 then 1 else 0)
      else if k = 3 then (if i = 1 ∧ j = 0 then 1 else 0) else 0 := (rfl)
theorem isZinbielOp_z4TwelveStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z4TwelveStruct R)) :=
  isZinbielOp_of_fin4_out23 (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
/-- The four-dimensional Zinbiel algebra `Z₄¹²` over `R`. -/
def z4Twelve (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z4TwelveStruct R) (isZinbielOp_z4TwelveStruct R)
@[simp] theorem z4Twelve_prec_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    (z4Twelve R).prec x y = structBil (z4TwelveStruct R) x y := structZinbiel_prec_apply' _ _ x y
theorem z4Twelve_mul_val (R : Type*) [CommRing R] (x y : algRing (z4Twelve R)) :
    (x * y).val = structBil (z4TwelveStruct R) x.val y.val := structZinbiel_mul_val _ x y

/-- Structure constants of `Z₃⁷ ⊕ Z₁` on `Fin 4 → R`: `e₀e₀=e₁`, `e₀e₁=2⁻¹ e₂`, `e₁e₀=e₂`. -/
def z3SevenDirectSumOneStruct (R : Type*) [Field R] (i j k : Fin 4) : R :=
  if k = 1 then (if i = 0 ∧ j = 0 then 1 else 0)
  else if k = 2 then (if i = 0 ∧ j = 1 then (2 : R)⁻¹ else if i = 1 ∧ j = 0 then 1 else 0)
  else 0
@[simp] theorem z3SevenDirectSumOneStruct_apply (R : Type*) [Field R] (i j k : Fin 4) :
    z3SevenDirectSumOneStruct R i j k = if k = 1 then (if i = 0 ∧ j = 0 then 1 else 0)
      else if k = 2 then (if i = 0 ∧ j = 1 then (2 : R)⁻¹ else if i = 1 ∧ j = 0 then 1 else 0)
      else 0 := (rfl)
theorem isZinbielOp_z3SevenDirectSumOneStruct (R : Type*) [Field R] [NeZero (2 : R)] :
    IsZinbielOp (structBil (z3SevenDirectSumOneStruct R)) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  by_cases hp : p = 2
  · subst hp
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      simp [← two_mul, inv_mul_cancel₀ h2]
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  · have hL : ∀ t, z3SevenDirectSumOneStruct R i j t *
        z3SevenDirectSumOneStruct R t k p = 0 := fun t ↦ by fin_cases t <;> fin_cases p <;> simp_all
    have hR : ∀ t, z3SevenDirectSumOneStruct R i t p *
        (z3SevenDirectSumOneStruct R j k t + z3SevenDirectSumOneStruct R k j t) = 0 :=
      fun t ↦ by fin_cases t <;> fin_cases p <;> simp_all
    rw [Finset.sum_eq_zero fun t _ ↦ hL t, Finset.sum_eq_zero fun t _ ↦ hR t]
/-- The four-dimensional Zinbiel algebra `Z₃⁷ ⊕ Z₁` over a field `R` with `2 ≠ 0`. -/
def z3SevenDirectSumOne (R : Type*) [Field R] [NeZero (2 : R)] :
    ZinbielAlgebra R (Fin 4 → R) :=
  structZinbiel (z3SevenDirectSumOneStruct R) (isZinbielOp_z3SevenDirectSumOneStruct R)
@[simp] theorem z3SevenDirectSumOne_prec_apply (R : Type*) [Field R] [NeZero (2 : R)]
    (x y : Fin 4 → R) :
    (z3SevenDirectSumOne R).prec x y = structBil (z3SevenDirectSumOneStruct R) x y :=
  structZinbiel_prec_apply' _ _ x y
theorem z3SevenDirectSumOne_mul_val (R : Type*) [Field R] [NeZero (2 : R)]
    (x y : algRing (z3SevenDirectSumOne R)) :
    (x * y).val = structBil (z3SevenDirectSumOneStruct R) x.val y.val :=
  structZinbiel_mul_val _ x y

end FourDimAlgebras

section TheoremT1

private theorem zero_mul_of_sq_zero {K : Type*} [Field K] (Z : ZinbielAlgebra K (Fin 2 → K))
    (hsq : ∀ u : algRing Z, u * u = 0) : ∀ x y : algRing Z, x * y = 0 := by
  have hskew : ∀ x y : algRing Z, y * x = -(x * y) := fun x y ↦ by
    have hxy := hsq (x + y)
    rw [add_mul, mul_add, mul_add, hsq x, hsq y, zero_add, add_zero] at hxy
    exact eq_neg_of_add_eq_zero_right hxy
  let e₀ := structBasis Z 0; let e₁ := structBasis Z 1; let w := e₀ * e₁
  have hw0 : w * e₀ = 0 := by
    dsimp [w]; rw [zinbiel_mul_assoc_symm Z e₀ e₁ e₀, hskew e₀ e₁, neg_add_cancel, mul_zero]
  have hw1 : w * e₁ = 0 := by
    dsimp [w]; rw [zinbiel_mul_assoc_symm Z e₀ e₁ e₁, hsq e₁, add_zero, mul_zero]
  have hw_eq : w = 0 := by
    by_contra hne
    have hcoord : w.val 0 ≠ 0 ∨ w.val 1 ≠ 0 := by
      by_contra h0; push Not at h0; exact hne (by ext i; fin_cases i; exacts [h0.1, h0.2])
    rcases hcoord with h0 | h1
    · have he0 : e₀ = (w.val 0)⁻¹ • (w - w.val 1 • e₁) := by
        ext i; fin_cases i <;> simp [e₀, e₁, inv_mul_cancel₀ h0]
      exact hne <| by
        calc w = ((w.val 0)⁻¹ • (w - w.val 1 • e₁)) * e₁ := by rw [← he0]
          _ = (w.val 0)⁻¹ • (w * e₁ - w.val 1 • (e₁ * e₁)) := by
            rw [smul_mul_assoc, sub_mul, smul_mul_assoc]
          _ = 0 := by rw [hw1, hsq e₁, smul_zero, sub_zero, smul_zero]
    · have he1 : e₁ = (w.val 1)⁻¹ • (w - w.val 0 • e₀) := by
        ext i; fin_cases i <;> simp [e₀, e₁, inv_mul_cancel₀ h1]
      exact hne <| by
        calc w = e₀ * ((w.val 1)⁻¹ • (w - w.val 0 • e₀)) := by rw [← he1]
          _ = (w.val 1)⁻¹ • (e₀ * w - w.val 0 • (e₀ * e₀)) := by
            rw [mul_smul_comm, mul_sub, mul_smul_comm]
          _ = 0 := by rw [hskew w e₀, hw0, neg_zero, hsq e₀, smul_zero, sub_zero, smul_zero]
  intro x y
  have hx : x = x.val 0 • e₀ + x.val 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  have hy : y = y.val 0 • e₀ + y.val 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  rw [hx, hy, add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, hsq e₀, hsq e₁, show e₀ * e₁ = 0 from hw_eq,
    show e₁ * e₀ = 0 by rw [hskew e₀ e₁]; exact neg_eq_zero.mpr hw_eq, smul_zero, add_zero]

private noncomputable def equivZ2Zero {K : Type*} [Field K]
    (Z : ZinbielAlgebra K (Fin 2 → K)) (hz : ∀ x y : algRing Z, x * y = 0) :
    ZinbielEquiv Z (z2Zero K) where
  toFun x := LinearMap.toBilinAlg (z2Zero K).prec x.val
  invFun y := LinearMap.toBilinAlg Z.prec y.val
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_mul' x y := by rw [hz x y]; ext k; simp

private theorem linearIndependent_of_sq_ne_zero {K : Type*} [Field K]
    (Z : ZinbielAlgebra K (Fin 2 → K)) {u : algRing Z} (hu : u * u ≠ 0) :
    ∀ a b : K, a • u + b • (u * u) = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  have hu0 : u ≠ 0 := fun h ↦ hu (by simp [h])
  by_cases hb : b = 0
  · subst hb; simp only [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hu0, rfl⟩
  · let c : K := -b⁻¹ * a
    have hv : u * u = c • u := by
      have h1 : b • (u * u) = (-a) • u := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
      calc u * u = b⁻¹ • (b • (u * u)) := by rw [← mul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = c • u := by rw [h1, ← mul_smul]; dsimp [c]; ring_nf
    have hL : (u * u) * u = (c * c) • u := by
      calc (u * u) * u = (c • u) * u := by rw [hv]
        _ = c • (u * u) := smul_mul_assoc c u u
        _ = (c * c) • u := by rw [hv, ← mul_smul]
    have hR : (u * u) * u = (2 * c * c) • u := by
      calc (u * u) * u = u * (u * u + u * u) := zinbiel_mul_assoc_symm Z u u u
        _ = u * (c • u + c • u) := by rw [hv]
        _ = (2 * c) • (u * u) := by rw [← two_smul K (c • u), ← mul_smul, mul_smul_comm]
        _ = (2 * c * c) • u := by rw [hv, ← mul_smul, mul_assoc]
    have hcc : (c * c) • u = 0 := by
      have hsub : (2 * c * c) • u - (c * c) • u = 0 := sub_eq_zero.mpr (hR.symm.trans hL)
      rwa [show (2 * c * c) • u - (c * c) • u = (c * c) • u by
        rw [← sub_smul]; congr 1; ring] at hsub
    have hc0 : c = 0 := mul_self_eq_zero.mp ((smul_eq_zero.mp hcc).resolve_right hu0)
    exact absurd (by rw [hv, hc0, zero_smul]) hu

private theorem det_ne_zero_of_linearIndependent {K : Type*} [Field K]
    {Z : ZinbielAlgebra K (Fin 2 → K)} {u v : algRing Z}
    (hli : ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0) :
    u.val 0 * v.val 1 - u.val 1 * v.val 0 ≠ 0 := by
  intro hdet
  by_cases hu0 : u.val 0 = 0
  · have hu1 : u.val 1 ≠ 0 := fun h1 ↦
      one_ne_zero (hli 1 0 (by ext i; fin_cases i <;> simp [hu0, h1])).1
    have hv0 : v.val 0 = 0 := (mul_eq_zero.mp (show u.val 1 * v.val 0 = 0 by
      linear_combination -hdet + v.val 1 * hu0)).resolve_left hu1
    have hdep : v.val 1 • u + (-u.val 1) • v = 0 := by
      ext i; fin_cases i <;> simp [hu0, hv0]; ring
    exact hu1 (neg_eq_zero.mp (hli _ _ hdep).2)
  · have hdep : v.val 0 • u + (-u.val 0) • v = 0 := by
      ext i; fin_cases i
      · simp; ring
      · simp; linear_combination -hdet
    exact hu0 (neg_eq_zero.mp (hli _ _ hdep).2)

private noncomputable def equivZ2OneOfBasis {K : Type*} [Field K]
    (Z : ZinbielAlgebra K (Fin 2 → K)) (u v : algRing Z)
    (hli : ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0)
    (huu : u * u = v) (huv : u * v = 0) (hvu : v * u = 0) (hvv : v * v = 0) :
    ZinbielEquiv Z (z2One K) :=
  let d : K := u.val 0 * v.val 1 - u.val 1 * v.val 0
  have hd : d ≠ 0 := det_ne_zero_of_linearIndependent hli
  let e : algRing (z2One K) ≃ₙₐ[K] algRing Z :=
    { toFun x := x.val 0 • u + x.val 1 • v
      invFun y := LinearMap.toBilinAlg (z2One K).prec
        ![d⁻¹ * (v.val 1 * y.val 0 - v.val 0 * y.val 1),
          d⁻¹ * (-u.val 1 * y.val 0 + u.val 0 * y.val 1)]
      left_inv x := by ext i; fin_cases i <;> simp <;> field_simp [hd] <;> dsimp [d] <;> ring
      right_inv y := by ext i; fin_cases i <;> simp <;> field_simp [hd] <;> dsimp [d] <;> ring
      map_add' x y := by simp [add_smul]; abel
      map_smul' r x := by simp [smul_add, smul_smul]
      map_mul' x y := by
        have h0 : (x * y).val 0 = 0 := by simp
        have h1 : (x * y).val 1 = x.val 0 * y.val 0 := by simp [Fin.sum_univ_two]
        rw [h0, h1, zero_smul, zero_add]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, huu, huv, hvu, hvv,
          smul_zero, add_zero, smul_smul]
        rw [mul_comm] }
  e.symm

/-- Disproof of the literal `Theorem 4.1` statement: `z2Zero ℂ` is a nontrivial nilpotent
2-dimensional complex Zinbiel algebra not isomorphic to `z2One ℂ`. -/
theorem thm_t1_counterexample :
    ∃ Z : ZinbielAlgebra ℂ (Fin 2 → ℂ),
      Nontrivial (algRing Z) ∧ IsZinbielNilpotent Z ∧ IsEmpty (ZinbielEquiv Z (z2One ℂ)) :=
  ⟨z2Zero ℂ, (LinearMap.toBilinAlg (z2Zero ℂ).prec).symm.toEquiv.nontrivial,
    isZinbielNilpotent_z2Zero ℂ,
    isEmpty_zinbielEquiv_of_zero_mul (z2Zero_mul_eq_zero ℂ) (isNonZeroMul_z2One ℂ)⟩

/-- Every 2-dimensional Zinbiel algebra over a field `K` with `2 ≠ 0` is isomorphic to either
`z2Zero K` or `z2One K`. -/
theorem zinbielEquiv_z2Zero_or_z2One (K : Type*) [Field K] [NeZero (2 : K)]
    (Z : ZinbielAlgebra K (Fin 2 → K)) :
    Nonempty (ZinbielEquiv Z (z2Zero K)) ∨ Nonempty (ZinbielEquiv Z (z2One K)) := by
  by_cases hsq : ∀ u : algRing Z, u * u = 0
  · exact Or.inl ⟨equivZ2Zero Z (zero_mul_of_sq_zero Z hsq)⟩
  · push Not at hsq
    obtain ⟨u, hu⟩ := hsq
    let v := u * u
    have hli := linearIndependent_of_sq_ne_zero Z hu
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    let d : K := u.val 0 * v.val 1 - u.val 1 * v.val 0
    have hd : d ≠ 0 := det_ne_zero_of_linearIndependent hli
    let a : K := d⁻¹ * (v.val 1 * (u * v).val 0 - v.val 0 * (u * v).val 1)
    let b : K := d⁻¹ * (-u.val 1 * (u * v).val 0 + u.val 0 * (u * v).val 1)
    have huv_span : u * v = a • u + b • v := by
      ext i; fin_cases i <;> simp only [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.smul_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b] <;> field_simp [hd] <;> dsimp [d] <;> ring
    have hvu_span : v * u = (2 : K) • (u * v) := by
      calc v * u = u * (v + v) := zinbiel_mul_assoc_symm Z u u u
        _ = (2 : K) • (u * v) := by rw [← two_smul K v, mul_smul_comm]
    have hvv_eq : v * v = (u * v) * u := by
      have h2vv : (2 : K) • (v * v) = (2 : K) • ((u * v) * u) := by
        calc (2 : K) • (v * v) = v * (2 : K) • v := (mul_smul_comm _ _ _).symm
          _ = v * (u * u + u * u) := by rw [two_smul]
          _ = (v * u) * u := (zinbiel_mul_assoc_symm Z v u u).symm
          _ = (2 : K) • ((u * v) * u) := by rw [hvu_span, smul_mul_assoc]
      calc v * v = (2 : K)⁻¹ • ((2 : K) • (v * v)) := by
            rw [← mul_smul, inv_mul_cancel₀ h2, one_smul]
        _ = (u * v) * u := by rw [h2vv, ← mul_smul, inv_mul_cancel₀ h2, one_smul]
    have hvv_three : v * v = (3 : K) • (u * (u * v)) := by
      calc v * v = u * (u * v + v * u) := zinbiel_mul_assoc_symm Z u u v
        _ = u * ((3 : K) • (u * v)) := by
          rw [hvu_span]; congr 1; conv_lhs => lhs; rw [← one_smul K (u * v)]
          rw [← add_smul]; norm_num
        _ = (3 : K) • (u * (u * v)) := mul_smul_comm _ _ _
    have hL : (u * v) * u = (2 * a * b) • u + (a + 2 * b * b) • v := by
      rw [huv_span, add_mul, smul_mul_assoc, smul_mul_assoc, hvu_span, huv_span,
        show u * u = v from rfl, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      ext i; fin_cases i <;> simp <;> ring
    have hR : (3 : K) • (u * (u * v)) = (3 * a * b) • u + (3 * a + 3 * b * b) • v := by
      rw [huv_span, mul_add, mul_smul_comm, mul_smul_comm, huv_span, show u * u = v from rfl,
        smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      ext i; fin_cases i <;> simp <;> ring
    have hrel : (a * b) • u + (2 * a + b * b) • v = 0 := by
      have hsub := sub_eq_zero.mpr (hL.symm.trans (hvv_eq.symm.trans hvv_three) |>.trans hR).symm
      convert hsub using 1; ext i; fin_cases i <;> simp <;> ring
    obtain ⟨hab, h2ab⟩ := hli _ _ hrel
    have ha0 : a = 0 := (mul_eq_zero.mp hab).elim id fun hb ↦
      by rw [hb, mul_zero, add_zero] at h2ab; exact (mul_eq_zero.mp h2ab).resolve_left h2
    have hb0 : b = 0 := by rw [ha0, mul_zero, zero_add] at h2ab; exact mul_self_eq_zero.mp h2ab
    have huv0 : u * v = 0 := by rw [huv_span, ha0, hb0, zero_smul, zero_smul, add_zero]
    exact Or.inr ⟨equivZ2OneOfBasis Z u v hli rfl huv0 (by rw [hvu_span, huv0, smul_zero])
      (by rw [hvv_eq, huv0, zero_mul])⟩

/-- Every nonzero-multiplication 2-dimensional Zinbiel algebra over `K` (`2 ≠ 0`) is isomorphic
to `z2One K`. -/
theorem zinbielEquiv_z2One_of_isNonZeroMul (K : Type*) [Field K] [NeZero (2 : K)]
    (Z : ZinbielAlgebra K (Fin 2 → K)) (hnz : NonAssocAlgebra.IsNonZeroMul (algRing Z)) :
    Nonempty (ZinbielEquiv Z (z2One K)) := by
  obtain h0 | h1 := zinbielEquiv_z2Zero_or_z2One K Z
  · obtain ⟨e⟩ := h0
    exact absurd ((NonAssocAlgebra.isNonZeroMul_congr e).mp hnz)
      (fun ⟨x, y, h⟩ ↦ h (z2Zero_mul_eq_zero K x y))
  · exact h1

/-- Repaired classification of 2-dimensional Zinbiel algebras over any field `K` with `2 ≠ 0`. -/
theorem thm_t1_classification_repair (K : Type*) [Field K] [NeZero (2 : K)] :
    (∀ Z : ZinbielAlgebra K (Fin 2 → K),
      Nonempty (ZinbielEquiv Z (z2Zero K)) ∨ Nonempty (ZinbielEquiv Z (z2One K))) ∧
    (∀ Z : ZinbielAlgebra K (Fin 2 → K), NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      Nonempty (ZinbielEquiv Z (z2One K))) ∧
    IsEmpty (ZinbielEquiv (z2Zero K) (z2One K)) :=
  ⟨zinbielEquiv_z2Zero_or_z2One K, zinbielEquiv_z2One_of_isNonZeroMul K,
    isEmpty_zinbielEquiv_of_zero_mul (z2Zero_mul_eq_zero K) (isNonZeroMul_z2One K)⟩

end TheoremT1

section TheoremT3

private theorem zinbielPower_three_eq_bot_of_fin4_out3 {R : Type*} [CommRing R]
    {γ : Fin 4 → Fin 4 → Fin 4 → R} (hγ : IsZinbielOp (structBil γ))
    (h012 : ∀ i j k, k ≠ 3 → γ i j k = 0) (h3 : ∀ k p, γ 3 k p = 0 ∧ γ k 3 p = 0) :
    zinbielPower (structZinbiel γ hγ) 3 = ⊥ :=
  zinbielPower_three_eq_bot_of_ann_range hγ (fun t ↦ t = 3) h012 (fun _ ht k p ↦ ht ▸ h3 k p)

private theorem zinbielPower_three_eq_bot_of_fin4_out23 {R : Type*} [CommRing R]
    {γ : Fin 4 → Fin 4 → Fin 4 → R} (hγ : IsZinbielOp (structBil γ))
    (h01 : ∀ i j k, k ≠ 2 → k ≠ 3 → γ i j k = 0)
    (h2 : ∀ k p, γ 2 k p = 0 ∧ γ k 2 p = 0) (h3 : ∀ k p, γ 3 k p = 0 ∧ γ k 3 p = 0) :
    zinbielPower (structZinbiel γ hγ) 3 = ⊥ :=
  zinbielPower_three_eq_bot_of_ann_range hγ (fun t ↦ t = 2 ∨ t = 3)
    (fun i j t ht ↦ by push Not at ht; exact h01 i j t ht.1 ht.2)
    (fun _ ht k p ↦ by rcases ht with rfl | rfl; exacts [h2 k p, h3 k p])

private theorem zinbielPower_z4Six_to_z4Twelve_three_eq_bot (α : ℂ) :
    zinbielPower (z4Six ℂ) 3 = ⊥ ∧ zinbielPower (z4Seven ℂ) 3 = ⊥ ∧
      zinbielPower (z4Eight ℂ α) 3 = ⊥ ∧ zinbielPower (z4Nine ℂ α) 3 = ⊥ ∧
      zinbielPower (z4Ten ℂ) 3 = ⊥ ∧ zinbielPower (z4Eleven ℂ) 3 = ⊥ ∧
      zinbielPower (z4Twelve ℂ) 3 = ⊥ :=
  ⟨zinbielPower_three_eq_bot_of_fin4_out23 (isZinbielOp_z4SixStruct ℂ)
      (fun _ _ _ h2 h3 ↦ by simp [h2, h3]) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp),
    zinbielPower_three_eq_bot_of_fin4_out23 (isZinbielOp_z4SevenStruct ℂ)
      (fun _ _ _ h2 h3 ↦ by simp [h2, h3]) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp),
    zinbielPower_three_eq_bot_of_fin4_out23 (isZinbielOp_z4EightStruct ℂ α)
      (fun _ _ _ h2 h3 ↦ by simp [h2, h3]) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp),
    zinbielPower_three_eq_bot_of_fin4_out3 (isZinbielOp_z4NineStruct ℂ α)
      (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp),
    zinbielPower_three_eq_bot_of_fin4_out3 (isZinbielOp_z4TenStruct ℂ)
      (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp),
    zinbielPower_three_eq_bot_of_fin4_out3 (isZinbielOp_z4ElevenStruct ℂ)
      (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp),
    zinbielPower_three_eq_bot_of_fin4_out23 (isZinbielOp_z4TwelveStruct ℂ)
      (fun _ _ _ h2 h3 ↦ by simp [h2, h3]) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)⟩

private theorem zinbielPower_z3SevenDirectSumOne_three_ne_bot :
    zinbielPower (z3SevenDirectSumOne ℂ) 3 ≠ ⊥ :=
  zinbielPower_ne_bot_of_struct_mul_ne_zero (isZinbielOp_z3SevenDirectSumOneStruct ℂ)
    0 0 0 2 (by simp)

private theorem zinbielPower_z3SevenDirectSumOne_four_eq_bot :
    zinbielPower (z3SevenDirectSumOne ℂ) 4 = ⊥ := by
  let hγ := isZinbielOp_z3SevenDirectSumOneStruct ℂ
  have h2 : ∀ w ∈ zinbielPower (z3SevenDirectSumOne ℂ) 2, ∀ k, (k = 0 ∨ k = 3) → w.val k = 0 :=
    zinbielPower_coord_zero_step hγ (by omega : 1 ≤ 1) (fun _ ↦ False)
      (fun k ↦ k = 0 ∨ k = 3) (fun _ _ _ h ↦ h.elim)
      (fun _ _ _ hk ↦ Or.inr (by rcases hk with rfl | rfl <;> simp))
  have h3 : ∀ w ∈ zinbielPower (z3SevenDirectSumOne ℂ) 3, ∀ k, k ≠ 2 → w.val k = 0 :=
    zinbielPower_coord_zero_step hγ (by omega : 1 ≤ 2) (fun j ↦ j = 0 ∨ j = 3)
      (fun k ↦ k ≠ 2) h2 fun _ j k hk ↦ by
        by_cases hj : j = 0 ∨ j = 3
        · exact Or.inl hj
        · right; fin_cases j <;> fin_cases k <;> simp_all
  exact zinbielPower_eq_bot_of_coord_zero hγ (by omega : 1 ≤ 3) (fun k ↦ k ≠ 2) h3
    fun _ j _ ↦ by
      by_cases hj : j = 2
      · subst hj; exact Or.inr (by simp)
      · exact Or.inl hj

private theorem isEmpty_z3SevenDirectSumOne_of_center_bound {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)}
    (hzero : ∀ w ∈ zinbielCenter Z, ∀ j : Fin 4, j ≠ 3 → w.val j = 0) :
    IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) Z) := by
  let Z₁ := z3SevenDirectSumOne ℂ
  refine isEmpty_zinbielEquiv_of_center_pair (structBasis Z₁ 2) (structBasis Z₁ 3)
    (structZinbiel_center_of_ann_basis (isZinbielOp_z3SevenDirectSumOneStruct ℂ) 2
      (fun _ _ ↦ by simp))
    (structZinbiel_center_of_ann_basis (isZinbielOp_z3SevenDirectSumOneStruct ℂ) 3
      (fun _ _ ↦ by simp)) (fun a b hab ↦ ?_) hzero
  have h2 := congrArg (fun x : algRing Z₁ ↦ x.val 2) hab
  have h3 := congrArg (fun x : algRing Z₁ ↦ x.val 3) hab
  simp only [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.smul_val, LinearMap.BilinAlg.zero_val,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, structBasis_val, Pi.single_apply]
    at h2 h3
  exact ⟨by simpa using h2, by simpa using h3⟩

private theorem center_mul_left_coord {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {w : algRing Z}
    (hw : w ∈ zinbielCenter Z) (i p : Fin n) : (w * structBasis Z i).val p = 0 := by
  rw [NonAssocAlgebra.mem_annihilator_iff] at hw; simp [(hw (structBasis Z i)).1]

private theorem center_mul_right_coord {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {w : algRing Z}
    (hw : w ∈ zinbielCenter Z) (i p : Fin n) : (structBasis Z i * w).val p = 0 := by
  rw [NonAssocAlgebra.mem_annihilator_iff] at hw; simp [(hw (structBasis Z i)).2]

private theorem center_bound_z4One_to_z4Five :
    (∀ w ∈ zinbielCenter (z4One ℂ), ∀ j : Fin 4, j ≠ 3 → w.val j = 0) ∧
    (∀ w ∈ zinbielCenter (z4Two ℂ), ∀ j : Fin 4, j ≠ 3 → w.val j = 0) ∧
    (∀ w ∈ zinbielCenter (z4Three ℂ), ∀ j : Fin 4, j ≠ 3 → w.val j = 0) ∧
    (∀ w ∈ zinbielCenter (z4Four ℂ), ∀ j : Fin 4, j ≠ 3 → w.val j = 0) ∧
    (∀ w ∈ zinbielCenter (z4Five ℂ), ∀ j : Fin 4, j ≠ 3 → w.val j = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw j hj
    have c1 := center_mul_left_coord hw 0 1
    have c2 := center_mul_left_coord hw 0 2
    have c3 := center_mul_left_coord hw 0 3
    simp [Fin.sum_univ_four] at c1 c2 c3; fin_cases j <;> simp_all
  · intro w hw j hj
    have l2 := center_mul_right_coord hw 0 2
    have l3 := center_mul_right_coord hw 0 3
    have r3 := center_mul_left_coord hw 0 3
    simp [Fin.sum_univ_four] at l2 l3 r3; fin_cases j <;> simp_all
  · intro w hw j hj
    have c02 := center_mul_right_coord hw 0 2
    have c03 := center_mul_right_coord hw 0 3
    have c13 := center_mul_right_coord hw 1 3
    simp [Fin.sum_univ_four] at c02 c03 c13; fin_cases j <;> simp_all
  · intro w hw j hj
    have c02 := center_mul_right_coord hw 0 2
    have c03 := center_mul_right_coord hw 0 3
    have c12 := center_mul_right_coord hw 1 2
    simp [Fin.sum_univ_four] at c02 c03 c12; fin_cases j <;> simp_all
  · intro w hw j hj
    have c02 := center_mul_right_coord hw 0 2
    have c03 := center_mul_right_coord hw 0 3
    have c12 := center_mul_right_coord hw 1 2
    simp [Fin.sum_univ_four] at c02 c03 c12; fin_cases j <;> simp_all

/-- Refutation of the pairwise non-isomorphism claim in the 4-dimensional list: `Z₄¹²`–`Z₄¹⁶`
are identical (`z4Twelve ℂ`), and `Z₄⁹(α)` is isomorphic to `Z₄⁹(-α)`. -/
theorem thm_t3_not_pairwise_nonisomorphic :
    (∀ α₈ α₉ : ℂ,
      let L : Fin 16 → ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
        ![z4One ℂ, z4Two ℂ, z4Three ℂ, z4Four ℂ, z4Five ℂ, z4Six ℂ, z4Seven ℂ,
          z4Eight ℂ α₈, z4Nine ℂ α₉, z4Ten ℂ, z4Eleven ℂ,
          z4Twelve ℂ, z4Twelve ℂ, z4Twelve ℂ, z4Twelve ℂ, z4Twelve ℂ]
      L 11 = z4Twelve ℂ ∧ L 12 = z4Twelve ℂ ∧ L 13 = z4Twelve ℂ ∧ L 14 = z4Twelve ℂ ∧
        L 15 = z4Twelve ℂ ∧ Nonempty (ZinbielEquiv (L 11) (L 12))) ∧
    (∀ α : ℂ, Nonempty (ZinbielEquiv (z4Nine ℂ α) (z4Nine ℂ (-α)))) := by
  refine ⟨fun _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, ⟨NonUnitalAlgEquiv.refl ℂ _⟩⟩, fun α ↦ ⟨?_⟩⟩
  refine
    { toFun x := LinearMap.toBilinAlg (z4Nine ℂ (-α)).prec ![-(x.val 0), x.val 1, x.val 2, x.val 3]
      invFun y := LinearMap.toBilinAlg (z4Nine ℂ α).prec ![-(y.val 0), y.val 1, y.val 2, y.val 3]
      left_inv x := by ext i; fin_cases i <;> simp
      right_inv y := by ext i; fin_cases i <;> simp
      map_add' x y := by ext i; fin_cases i <;> simp; ring
      map_smul' r x := by ext i; fin_cases i <;> simp
      map_mul' x y := by ext i; fin_cases i <;> simp [Fin.sum_univ_four] }

/-- Refutation of completeness of the 4-dimensional list: the abelian 4-dimensional Zinbiel
algebra `z4Zero ℂ` is not isomorphic to any of `Z₄¹`–`Z₄¹⁶`. -/
theorem thm_t3_missing_abelian_disproof :
    Nontrivial (algRing (z4Zero ℂ)) ∧ IsZinbielNilpotent (z4Zero ℂ) ∧
      IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4One ℂ)) ∧
      IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Two ℂ)) ∧
      IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Three ℂ)) ∧
      IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Four ℂ)) ∧
      IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Five ℂ)) ∧
      IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Six ℂ)) ∧
      IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Seven ℂ)) ∧
      (∀ α : ℂ, IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Eight ℂ α))) ∧
      (∀ α : ℂ, IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Nine ℂ α))) ∧
      IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Ten ℂ)) ∧
      IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Eleven ℂ)) ∧
      IsEmpty (ZinbielEquiv (z4Zero ℂ) (z4Twelve ℂ)) :=
  have hz := z4Zero_mul_eq_zero ℂ
  ⟨(LinearMap.toBilinAlg (z4Zero ℂ).prec).symm.toEquiv.nontrivial, isZinbielNilpotent_z4Zero ℂ,
    isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4OneStruct ℂ) 0 0 1 one_ne_zero),
    isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4TwoStruct ℂ) 0 0 2 one_ne_zero),
    isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4ThreeStruct ℂ) 0 0 2 one_ne_zero),
    isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4FourStruct ℂ) 0 1 2 one_ne_zero),
    isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4FiveStruct ℂ) 0 1 2 one_ne_zero),
    isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4SixStruct ℂ) 0 0 3 one_ne_zero),
    isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4SevenStruct ℂ) 0 1 2 one_ne_zero),
    fun α ↦ isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4EightStruct ℂ α) 0 0 2 one_ne_zero),
    fun α ↦ isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4NineStruct ℂ α) 0 0 3 one_ne_zero),
    isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4TenStruct ℂ) 0 0 3 one_ne_zero),
    isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4ElevenStruct ℂ) 0 0 3 one_ne_zero),
    isEmpty_zinbielEquiv_of_zero_mul hz
      (isNonZeroMul_of_struct_ne_zero (hγ := isZinbielOp_z4TwelveStruct ℂ) 0 1 2 one_ne_zero)⟩

/-- Refutation of completeness even among nonzero-multiplication nilpotent 4-dimensional
Zinbiel algebras: `z3SevenDirectSumOne ℂ` (`Z₃⁷ ⊕ Z₁`) has nonzero multiplication and
nilpotency index `4`, yet is not isomorphic to any of `Z₄¹`–`Z₄¹⁶`. -/
theorem thm_t3_missing_nonzeromul_nilpotent_disproof :
    Nontrivial (algRing (z3SevenDirectSumOne ℂ)) ∧
      NonAssocAlgebra.IsNonZeroMul (algRing (z3SevenDirectSumOne ℂ)) ∧
      IsZinbielNilpotent (z3SevenDirectSumOne ℂ) ∧
      zinbielPower (z3SevenDirectSumOne ℂ) 3 ≠ ⊥ ∧
      zinbielPower (z3SevenDirectSumOne ℂ) 4 = ⊥ ∧
      IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4One ℂ)) ∧
      IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Two ℂ)) ∧
      IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Three ℂ)) ∧
      IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Four ℂ)) ∧
      IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Five ℂ)) ∧
      IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Six ℂ)) ∧
      IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Seven ℂ)) ∧
      (∀ α : ℂ, IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Eight ℂ α))) ∧
      (∀ α : ℂ, IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Nine ℂ α))) ∧
      IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Ten ℂ)) ∧
      IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Eleven ℂ)) ∧
      IsEmpty (ZinbielEquiv (z3SevenDirectSumOne ℂ) (z4Twelve ℂ)) :=
  have hp3 := zinbielPower_z3SevenDirectSumOne_three_ne_bot
  have hp4 := zinbielPower_z3SevenDirectSumOne_four_eq_bot
  have hc := center_bound_z4One_to_z4Five
  have hb0 := zinbielPower_z4Six_to_z4Twelve_three_eq_bot 0
  ⟨(LinearMap.toBilinAlg (z3SevenDirectSumOne ℂ).prec).symm.toEquiv.nontrivial,
    isNonZeroMul_of_struct_ne_zero
      (hγ := isZinbielOp_z3SevenDirectSumOneStruct ℂ) 0 0 1 one_ne_zero,
    (isZinbielNilpotent_iff _).mpr ⟨4, by omega, hp4⟩, hp3, hp4,
    isEmpty_z3SevenDirectSumOne_of_center_bound hc.1,
    isEmpty_z3SevenDirectSumOne_of_center_bound hc.2.1,
    isEmpty_z3SevenDirectSumOne_of_center_bound hc.2.2.1,
    isEmpty_z3SevenDirectSumOne_of_center_bound hc.2.2.2.1,
    isEmpty_z3SevenDirectSumOne_of_center_bound hc.2.2.2.2,
    isEmpty_zinbielEquiv_of_power_three hp3 hb0.1,
    isEmpty_zinbielEquiv_of_power_three hp3 hb0.2.1,
    fun α ↦ isEmpty_zinbielEquiv_of_power_three hp3
      (zinbielPower_z4Six_to_z4Twelve_three_eq_bot α).2.2.1,
    fun α ↦ isEmpty_zinbielEquiv_of_power_three hp3
      (zinbielPower_z4Six_to_z4Twelve_three_eq_bot α).2.2.2.1,
    isEmpty_zinbielEquiv_of_power_three hp3 hb0.2.2.2.2.1,
    isEmpty_zinbielEquiv_of_power_three hp3 hb0.2.2.2.2.2.1,
    isEmpty_zinbielEquiv_of_power_three hp3 hb0.2.2.2.2.2.2⟩

end TheoremT3

end Papers.arxiv_2411_09532
