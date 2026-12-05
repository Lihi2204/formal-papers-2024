module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, "When does a bent concatenation not belong to the completed
   Maiorana-McFarland class?", arXiv:2404.16220 (v1), https://arxiv.org/abs/2404.16220. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16220.Dillon

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Explicit Bent Functions with a Unique Maximal $\mathcal{M}$-Subspace

This module constructs, for every $m \ge 3$, a bent Maiorana–McFarland function
$q : \mathbb{F}_2^{2m} \to \mathbb{F}_2$ admitting a unique $m$-dimensional
$\mathcal{M}$-subspace via the trace-inverse permutation on $\mathbb{F}_{2^m}$.

## Main declarations

- `exists_perm_mm_unique_isMSubspace`, `exists_isBent_unique_isMSubspace`: for every $m \ge 3$,
  the Maiorana–McFarland function
  $(x, y) \mapsto \mathrm{Tr}_{\mathbb{F}_{2^m}/\mathbb{F}_2}(x y^{-1})$ on
  $\mathbb{F}_{2^m}^2 \cong \mathbb{F}_2^{2m}$ is bent and admits a unique $m$-dimensional
  $\mathcal{M}$-subspace.

## Source correspondence

Section 4 of Kudin–Pasalic–Polujan–Zhang (`arXiv:2404.16220v1`),
establishing the explicit construction from Pasalic–Polujan–Kudin–Zhang (2024).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_16220

section UniqueMSubspace

open scoped Matrix

private lemma galoisField_two_eq_zero_of_add_self (m : ℕ) (x : GaloisField 2 m) :
    x + x = 0 := by
  have hx : x + x = (2 : ℕ) • x := by rw [two_smul]
  rw [hx, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

private lemma galoisField_two_sub_eq_add (m : ℕ) (x y : GaloisField 2 m) :
    x - y = x + y := by
  have hy : -y = y := neg_eq_iff_add_eq_zero.mpr (galoisField_two_eq_zero_of_add_self m y)
  rw [sub_eq_add_neg, hy]

private lemma galoisField_trace_mul_nondegenerate (m : ℕ) {a : GaloisField 2 m} (ha : a ≠ 0) :
    ∃ b : GaloisField 2 m, Algebra.trace (ZMod 2) (GaloisField 2 m) (a * b) ≠ 0 := by
  obtain ⟨c, hc⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := GaloisField 2 m) 1
  refine ⟨a⁻¹ * c, ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, hc]
  decide

private lemma galoisField_two_eq_zero (m : ℕ) : (2 : GaloisField 2 m) = 0 := by
  simpa using (CharP.cast_eq_zero (GaloisField 2 m) 2)

private lemma galoisField_inv_four_sum (m : ℕ) (a b y : GaloisField 2 m)
    (hy : y ≠ 0) (hya : y ≠ a) (hyb : y ≠ b) (hyab : y ≠ a + b) :
    y⁻¹ + (y + a)⁻¹ + (y + b)⁻¹ + (y + a + b)⁻¹ =
      (a * b * (a + b)) / (y * (y + a) * (y + b) * (y + a + b)) := by
  have h1 : y + a ≠ 0 := fun h0 ↦ hya (by
    have := congrArg (· + a) h0
    rwa [add_assoc, galoisField_two_eq_zero_of_add_self, add_zero, zero_add] at this)
  have h2 : y + b ≠ 0 := fun h0 ↦ hyb (by
    have := congrArg (· + b) h0
    rwa [add_assoc, galoisField_two_eq_zero_of_add_self, add_zero, zero_add] at this)
  have h3 : y + a + b ≠ 0 := fun h0 ↦ hyab (by
    have := congrArg (· + (a + b)) h0
    rwa [add_assoc y a b, add_assoc y (a + b), galoisField_two_eq_zero_of_add_self, add_zero,
      zero_add] at this)
  have hsum1 : y⁻¹ + (y + a)⁻¹ = a / (y * (y + a)) := by
    field_simp [hy, h1]
    rw [add_comm y a, add_assoc, galoisField_two_eq_zero_of_add_self, add_zero]
  have hsum2 : (y + b)⁻¹ + (y + a + b)⁻¹ = a / ((y + b) * (y + a + b)) := by
    field_simp [h2, h3]
    have h4 : (y + a + b) + (y + b) = a := by
      calc
        (y + a + b) + (y + b) = (y + y) + (b + b) + a := by ring
        _ = 0 + 0 + a := by
          rw [galoisField_two_eq_zero_of_add_self, galoisField_two_eq_zero_of_add_self]
        _ = a := by ring
    rw [h4]
  rw [add_assoc (y⁻¹ + (y + a)⁻¹) (y + b)⁻¹ (y + a + b)⁻¹, hsum1, hsum2]
  field_simp [hy, h1, h2, h3]
  have hp : (y + b) * (y + a + b) + y * (y + a) = b * (a + b) := by
    have h1y : y * y + y * y = 0 := galoisField_two_eq_zero_of_add_self m _
    have h2y : y * a + y * a = 0 := galoisField_two_eq_zero_of_add_self m _
    have h3y : b * y + b * y = 0 := galoisField_two_eq_zero_of_add_self m _
    calc
      (y + b) * (y + a + b) + y * (y + a) =
          (y * y + y * y) + (y * a + y * a) + (b * y + b * y) + b * (a + b) := by ring
      _ = b * (a + b) := by rw [h1y, h2y, h3y, zero_add, zero_add, zero_add]
  rw [hp, mul_assoc]

private lemma galoisField_inv_two_sum (m : ℕ) (a y : GaloisField 2 m)
    (hy : y ≠ 0) (hya : y ≠ a) :
    y⁻¹ + (y + a)⁻¹ = a / (y * (y + a)) := by
  have h1 : y + a ≠ 0 := fun h0 ↦ hya (by
    have := congrArg (· + a) h0
    rwa [add_assoc, galoisField_two_eq_zero_of_add_self, add_zero, zero_add] at this)
  field_simp [hy, h1]
  rw [add_comm y a, add_assoc, galoisField_two_eq_zero_of_add_self, add_zero]

private lemma inv_fun_secondDeriv (m : ℕ)
    (W : Submodule (ZMod 2) (GaloisField 2 m × GaloisField 2 m))
    (hm : 3 ≤ m)
    (hW_sub : ∀ (a b : GaloisField 2 m × GaloisField 2 m), a ∈ W → b ∈ W →
      ∀ (x y : GaloisField 2 m),
        Algebra.trace (ZMod 2) (GaloisField 2 m) (x * y⁻¹) +
        Algebra.trace (ZMod 2) (GaloisField 2 m) ((x + b.1) * (y + b.2)⁻¹) +
        Algebra.trace (ZMod 2) (GaloisField 2 m) ((x + a.1) * (y + a.2)⁻¹) +
        Algebra.trace (ZMod 2) (GaloisField 2 m) ((x + a.1 + b.1) * (y + a.2 + b.2)⁻¹) = 0)
    (hW_dim : Module.finrank (ZMod 2) W = m) :
    ∀ a ∈ W, a.2 = 0 := by
  classical
  let _instFin : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  by_contra h_ex
  push Not at h_ex
  rcases h_ex with ⟨a, haW, ha2⟩
  have hm0 : m ≠ 0 := by omega
  have hS_subset : ∀ b ∈ W, b.2 = 0 ∨ b.2 = a.2 := by
    intro b hbW
    by_contra hne
    push Not at hne
    rcases hne with ⟨hb0, hba⟩
    have h4 : ∀ y : GaloisField 2 m,
        y⁻¹ + (y + b.2)⁻¹ + (y + a.2)⁻¹ + (y + a.2 + b.2)⁻¹ = 0 := by
      intro y
      by_contra hnz
      obtain ⟨u, hu⟩ := galoisField_trace_mul_nondegenerate m hnz
      have h0 := hW_sub a b haW hbW 0 y
      have hu_eq := hW_sub a b haW hbW u y
      have hdiff : Algebra.trace (ZMod 2) (GaloisField 2 m)
          ((y⁻¹ + (y + b.2)⁻¹ + (y + a.2)⁻¹ + (y + a.2 + b.2)⁻¹) * u) = 0 := by
        have hlin : (y⁻¹ + (y + b.2)⁻¹ + (y + a.2)⁻¹ + (y + a.2 + b.2)⁻¹) * u =
            (u * y⁻¹ + (u + b.1) * (y + b.2)⁻¹ + (u + a.1) * (y + a.2)⁻¹ +
              (u + a.1 + b.1) * (y + a.2 + b.2)⁻¹) +
            (0 * y⁻¹ + (0 + b.1) * (y + b.2)⁻¹ + (0 + a.1) * (y + a.2)⁻¹ +
              (0 + a.1 + b.1) * (y + a.2 + b.2)⁻¹) := by
          have hb1 : b.1 * (y + b.2)⁻¹ + b.1 * (y + b.2)⁻¹ = 0 :=
            galoisField_two_eq_zero_of_add_self m _
          have ha1 : a.1 * (y + a.2)⁻¹ + a.1 * (y + a.2)⁻¹ = 0 :=
            galoisField_two_eq_zero_of_add_self m _
          have hab1 : (a.1 + b.1) * (y + a.2 + b.2)⁻¹ +
              (a.1 + b.1) * (y + a.2 + b.2)⁻¹ = 0 :=
            galoisField_two_eq_zero_of_add_self m _
          calc
            (y⁻¹ + (y + b.2)⁻¹ + (y + a.2)⁻¹ + (y + a.2 + b.2)⁻¹) * u =
                (y⁻¹ + (y + b.2)⁻¹ + (y + a.2)⁻¹ + (y + a.2 + b.2)⁻¹) * u +
                  ((b.1 * (y + b.2)⁻¹ + b.1 * (y + b.2)⁻¹) +
                   (a.1 * (y + a.2)⁻¹ + a.1 * (y + a.2)⁻¹) +
                   ((a.1 + b.1) * (y + a.2 + b.2)⁻¹ +
                     (a.1 + b.1) * (y + a.2 + b.2)⁻¹)) := by
              rw [hb1, ha1, hab1, add_zero, add_zero, add_zero]
            _ = (u * y⁻¹ + (u + b.1) * (y + b.2)⁻¹ + (u + a.1) * (y + a.2)⁻¹ +
                  (u + a.1 + b.1) * (y + a.2 + b.2)⁻¹) +
                (0 * y⁻¹ + (0 + b.1) * (y + b.2)⁻¹ + (0 + a.1) * (y + a.2)⁻¹ +
                  (0 + a.1 + b.1) * (y + a.2 + b.2)⁻¹) := by ring
        rw [hlin, map_add, map_add, map_add, map_add, map_add, map_add, map_add]
        have heq1 :
            Algebra.trace (ZMod 2) (GaloisField 2 m) (u * y⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((u + b.1) * (y + b.2)⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((u + a.1) * (y + a.2)⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((u + a.1 + b.1) * (y + a.2 + b.2)⁻¹) = 0 :=
          hu_eq
        have heq0 :
            Algebra.trace (ZMod 2) (GaloisField 2 m) (0 * y⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((0 + b.1) * (y + b.2)⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((0 + a.1) * (y + a.2)⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((0 + a.1 + b.1) * (y + a.2 + b.2)⁻¹) = 0 :=
          h0
        rw [show Algebra.trace (ZMod 2) (GaloisField 2 m) (u * y⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((u + b.1) * (y + b.2)⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((u + a.1) * (y + a.2)⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((u + a.1 + b.1) * (y + a.2 + b.2)⁻¹) +
            (Algebra.trace (ZMod 2) (GaloisField 2 m) (0 * y⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((0 + b.1) * (y + b.2)⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((0 + a.1) * (y + a.2)⁻¹) +
            Algebra.trace (ZMod 2) (GaloisField 2 m) ((0 + a.1 + b.1) * (y + a.2 + b.2)⁻¹)) = 0
          by rw [heq1, heq0, add_zero]]
      exact hu hdiff
    let forb : Finset (GaloisField 2 m) :=
      insert 0 (insert a.2 (insert b.2 (singleton (a.2 + b.2))))
    have hcard_forb : forb.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    have hcard_univ : 8 ≤ Nat.card (GaloisField 2 m) := by
      rw [GaloisField.card 2 m hm0]
      exact (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hm)
    have hex_y : ∃ y : GaloisField 2 m, y ∉ forb := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (GaloisField 2 m)) ⊆ forb := fun y _ ↦ hall y
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
      omega
    rcases hex_y with ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ Finset.mem_insert_self _ _)
    have hya : y ≠ a.2 := fun h ↦ hy (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
    have hyb : y ≠ b.2 := fun h ↦
      hy (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _)))
    have hyab : y ≠ a.2 + b.2 := fun h ↦
      hy (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self _))))
    have hsum := galoisField_inv_four_sum m a.2 b.2 y hy0 hya hyb hyab
    have h0' := h4 y
    rw [add_assoc (y⁻¹) (y + b.2)⁻¹ (y + a.2)⁻¹, add_comm (y + b.2)⁻¹ (y + a.2)⁻¹,
      ← add_assoc (y⁻¹) (y + a.2)⁻¹ (y + b.2)⁻¹] at h0'
    rw [h0'] at hsum
    have hab_nz : a.2 + b.2 ≠ 0 := fun h0 ↦ hba (by
      have := congrArg (· + a.2) h0
      rw [add_comm a.2 b.2, add_assoc, galoisField_two_eq_zero_of_add_self, add_zero, zero_add]
        at this
      exact this)
    have hnum_nz : a.2 * b.2 * (a.2 + b.2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero ha2 hb0) hab_nz
    have hy1 : y + a.2 ≠ 0 := fun h0 ↦ hya (by
      have := congrArg (· + a.2) h0
      rwa [add_assoc, galoisField_two_eq_zero_of_add_self, add_zero, zero_add] at this)
    have hy2 : y + b.2 ≠ 0 := fun h0 ↦ hyb (by
      have := congrArg (· + b.2) h0
      rwa [add_assoc, galoisField_two_eq_zero_of_add_self, add_zero, zero_add] at this)
    have hy3 : y + a.2 + b.2 ≠ 0 := fun h0 ↦ hyab (by
      have := congrArg (· + (a.2 + b.2)) h0
      rwa [add_assoc y a.2 b.2, add_assoc y (a.2 + b.2), galoisField_two_eq_zero_of_add_self,
        add_zero, zero_add] at this)
    have hden_nz : y * (y + a.2) * (y + b.2) * (y + a.2 + b.2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hy1) hy2) hy3
    exact (div_ne_zero hnum_nz hden_nz) hsum.symm
  let pr2 : W →ₗ[ZMod 2] GaloisField 2 m :=
    { toFun := fun w ↦ w.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrange_le : LinearMap.range pr2 ≤ Submodule.span (ZMod 2) {a.2} := by
    rintro _ ⟨w, rfl⟩
    rcases hS_subset w.1 w.2 with h0 | ha
    · change w.1.2 ∈ Submodule.span (ZMod 2) {a.2}
      rw [h0]
      exact Submodule.zero_mem _
    · change w.1.2 ∈ Submodule.span (ZMod 2) {a.2}
      rw [ha]
      exact Submodule.subset_span rfl
  have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range pr2) ≤ 1 := by
    refine (Submodule.finrank_mono hrange_le).trans ?_
    exact (finrank_span_le_card (R := ZMod 2) ({a.2} : Set (GaloisField 2 m))).trans (by simp)
  have hrn := LinearMap.finrank_range_add_finrank_ker pr2
  rw [hW_dim] at hrn
  have hker_dim : m - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker pr2) := by omega
  let U : Submodule (ZMod 2) (GaloisField 2 m) :=
    { carrier := {u | (u, (0 : GaloisField 2 m)) ∈ W}
      zero_mem' := W.zero_mem
      add_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by simpa using W.add_mem hu₁ hu₂
      smul_mem' := fun c {u} hu ↦ by simpa using W.smul_mem c hu }
  let kerEquiv : LinearMap.ker pr2 ≃ₗ[ZMod 2] U :=
    { toFun := fun w ↦ ⟨w.1.1.1, by
        rcases w with ⟨⟨⟨u, v⟩, hw⟩, h0⟩
        change v = 0 at h0
        subst h0
        exact hw⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨⟨(u.1, 0), u.2⟩, rfl⟩
      left_inv := fun w ↦ Subtype.ext (Subtype.ext (Prod.ext rfl w.2.symm))
      right_inv := fun u ↦ Subtype.ext rfl }
  have hU_dim : m - 1 ≤ Module.finrank (ZMod 2) U := by
    rw [← kerEquiv.finrank_eq]
    exact hker_dim
  have hU_ortho_inv : ∀ u ∈ U, ∀ y : GaloisField 2 m,
      Algebra.trace (ZMod 2) (GaloisField 2 m) (u * (y⁻¹ + (y + a.2)⁻¹)) = 0 := by
    intro u hu y
    have h0 := hW_sub a (u, 0) haW hu 0 y
    simp only [zero_mul, zero_add, add_zero] at h0
    have hlin : u * (y⁻¹ + (y + a.2)⁻¹) =
        u * y⁻¹ + (a.1 + u) * (y + a.2)⁻¹ + a.1 * (y + a.2)⁻¹ := by
      have hp : u * y⁻¹ + (a.1 + u) * (y + a.2)⁻¹ + a.1 * (y + a.2)⁻¹ =
          u * (y⁻¹ + (y + a.2)⁻¹) + (a.1 * (y + a.2)⁻¹ + a.1 * (y + a.2)⁻¹) := by
        ring
      rw [hp, galoisField_two_eq_zero_of_add_self, add_zero]
    rw [hlin, map_add, map_add]
    have h0' :
        Algebra.trace (ZMod 2) (GaloisField 2 m) (u * y⁻¹) +
        Algebra.trace (ZMod 2) (GaloisField 2 m) ((a.1 + u) * (y + a.2)⁻¹) +
        Algebra.trace (ZMod 2) (GaloisField 2 m) (a.1 * (y + a.2)⁻¹) = 0 := by
      have hcomm : Algebra.trace (ZMod 2) (GaloisField 2 m) (u * y⁻¹) +
          Algebra.trace (ZMod 2) (GaloisField 2 m) ((a.1 + u) * (y + a.2)⁻¹) +
          Algebra.trace (ZMod 2) (GaloisField 2 m) (a.1 * (y + a.2)⁻¹) =
          Algebra.trace (ZMod 2) (GaloisField 2 m) 0 +
          Algebra.trace (ZMod 2) (GaloisField 2 m) (u * y⁻¹) +
          Algebra.trace (ZMod 2) (GaloisField 2 m) (a.1 * (y + a.2)⁻¹) +
          Algebra.trace (ZMod 2) (GaloisField 2 m) ((a.1 + u) * (y + a.2)⁻¹) := by
        rw [map_zero, zero_add]
        ring
      rw [hcomm]
      exact h0
    exact h0'
  have hU_ortho_ker : ∀ u ∈ U, ∀ w : GaloisField 2 m,
      w ≠ 0 → Algebra.trace (ZMod 2) (GaloisField 2 m) w = 0 →
      Algebra.trace (ZMod 2) (GaloisField 2 m) (u * (a.2 * w)⁻¹) = 0 := by
    intro u hu w hw_nz hw_tr
    rw [FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub] at hw_tr
    rcases hw_tr with ⟨z, hz⟩
    have hcard2 : Nat.card (ZMod 2) = 2 := by simp
    rw [hcard2, galoisField_two_sub_eq_add] at hz
    have hz0 : z ≠ 0 := by
      intro h0
      subst h0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hz
      exact hw_nz hz.symm
    have hz1 : z ≠ 1 := by
      intro h1
      subst h1
      simp only [one_pow] at hz
      rw [galoisField_two_eq_zero_of_add_self] at hz
      exact hw_nz hz.symm
    let y : GaloisField 2 m := a.2 * z
    have hy0 : y ≠ 0 := mul_ne_zero ha2 hz0
    have hya : y ≠ a.2 := by
      intro h
      apply hz1
      have hmul : a.2 * z = a.2 * 1 := by simpa [y] using h
      exact mul_left_cancel₀ ha2 hmul
    have hsum := galoisField_inv_two_sum m a.2 y hy0 hya
    have hden : a.2 / (y * (y + a.2)) = (a.2 * w)⁻¹ := by
      have hy_sum : y * (y + a.2) = a.2 ^ 2 * w := by
        calc
          y * (y + a.2) = (a.2 * z) * (a.2 * z + a.2) := rfl
          _ = a.2 ^ 2 * (z ^ 2 + z) := by ring
          _ = a.2 ^ 2 * w := by rw [hz]
      rw [hy_sum, div_eq_mul_inv, pow_two]
      field_simp [ha2, hw_nz]
    have hres := hU_ortho_inv u hu y
    rwa [hsum, hden] at hres
  have hker_card : Nat.card (Algebra.trace (ZMod 2) (GaloisField 2 m)).ker = 2 ^ (m - 1) := by
    rw [FiniteField.natCard_ker_trace, Nat.card_zmod, GaloisField.finrank 2 hm0]
  have h4_le : 4 ≤ Fintype.card (Algebra.trace (ZMod 2) (GaloisField 2 m)).ker := by
    rw [← Nat.card_eq_fintype_card, hker_card]
    have hpow : 2 ≤ m - 1 := by omega
    exact (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hpow)
  have hex_w12 : ∃ w₁ w₂ : GaloisField 2 m,
      w₁ ≠ 0 ∧ Algebra.trace (ZMod 2) (GaloisField 2 m) w₁ = 0 ∧
      w₂ ≠ 0 ∧ Algebra.trace (ZMod 2) (GaloisField 2 m) w₂ = 0 ∧ w₁ ≠ w₂ := by
    let S := Finset.univ.erase (0 : (Algebra.trace (ZMod 2) (GaloisField 2 m)).ker)
    have hS_card : 3 ≤ S.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    have hS_two : 1 < S.card := by omega
    rcases Finset.one_lt_card.mp hS_two with ⟨⟨w₁, hw₁⟩, h₁, ⟨w₂, hw₂⟩, h₂, hne⟩
    refine ⟨w₁, w₂, ?_, hw₁, ?_, hw₂, ?_⟩
    · intro h0
      exact (Finset.mem_erase.mp h₁).1 (Subtype.ext h0)
    · intro h0
      exact (Finset.mem_erase.mp h₂).1 (Subtype.ext h0)
    · intro heq
      exact hne (Subtype.ext heq)
  rcases hex_w12 with ⟨w₁, w₂, hw₁0, hw₁tr, hw₂0, hw₂tr, hw12⟩
  let v₁ : GaloisField 2 m := (a.2 * w₁)⁻¹
  let v₂ : GaloisField 2 m := (a.2 * w₂)⁻¹
  have hv₁0 : v₁ ≠ 0 := inv_ne_zero (mul_ne_zero ha2 hw₁0)
  have hv₂0 : v₂ ≠ 0 := inv_ne_zero (mul_ne_zero ha2 hw₂0)
  have hv12 : v₁ ≠ v₂ := by
    intro heq
    have hinv : a.2 * w₁ = a.2 * w₂ := inv_injective heq
    exact hw12 (mul_left_cancel₀ ha2 hinv)
  have hv12_add : v₁ + v₂ ≠ 0 := by
    intro h0
    apply hv12
    have := congrArg (· + v₂) h0
    rwa [add_assoc, galoisField_two_eq_zero_of_add_self, add_zero, zero_add] at this
  let L₂ : GaloisField 2 m →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun x ↦
        (Algebra.trace (ZMod 2) (GaloisField 2 m) (x * v₁),
         Algebra.trace (ZMod 2) (GaloisField 2 m) (x * v₂))
      map_add' := fun x₁ x₂ ↦ Prod.ext
        (by dsimp only; rw [add_mul, map_add]; rfl)
        (by dsimp only; rw [add_mul, map_add]; rfl)
      map_smul' := fun c x ↦ Prod.ext
        (by dsimp only; rw [Algebra.smul_mul_assoc, map_smul, RingHom.id_apply]; rfl)
        (by dsimp only; rw [Algebra.smul_mul_assoc, map_smul, RingHom.id_apply]; rfl) }
  have hU_le_ker : U ≤ LinearMap.ker L₂ := by
    intro u hu
    rw [LinearMap.mem_ker]
    exact Prod.ext (hU_ortho_ker u hu w₁ hw₁0 hw₁tr) (hU_ortho_ker u hu w₂ hw₂0 hw₂tr)
  have hrange_L2 : LinearMap.range L₂ = ⊤ := by
    obtain ⟨x₁, hx₁⟩ := galoisField_trace_mul_nondegenerate m hv₁0
    obtain ⟨x₂, hx₂⟩ := galoisField_trace_mul_nondegenerate m hv₂0
    obtain ⟨x₃, hx₃⟩ := galoisField_trace_mul_nondegenerate m hv12_add
    have h1 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := fun c hc ↦ zmod2_eq_one_of_ne_zero hc
    have hc1 : (L₂ x₁).1 = 1 := h1 _ (by simpa [L₂, mul_comm x₁ v₁] using hx₁)
    have hc2 : (L₂ x₂).2 = 1 := h1 _ (by simpa [L₂, mul_comm x₂ v₂] using hx₂)
    have hc3 : (L₂ x₃).1 + (L₂ x₃).2 = 1 := by
      have hx3' : Algebra.trace (ZMod 2) (GaloisField 2 m) (x₃ * v₁) +
          Algebra.trace (ZMod 2) (GaloisField 2 m) (x₃ * v₂) ≠ 0 := by
        simpa [L₂, mul_add, add_mul, map_add, mul_comm x₃] using hx₃
      exact h1 _ hx3'
    have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ LinearMap.range L₂ := by
      rcases zmod2_eq_zero_or_one (L₂ x₁).2 with h0 | h1b
      · exact ⟨x₁, Prod.ext hc1 h0⟩
      · rcases zmod2_eq_zero_or_one (L₂ x₂).1 with h0' | h1'
        · exact ⟨x₁ + x₂, by
            rw [map_add]
            exact Prod.ext (by simp [hc1, h0']) (by simp [h1b, hc2])⟩
        · rcases zmod2_eq_zero_or_one (L₂ x₃).1 with h30 | h31
          · have h32 : (L₂ x₃).2 = 1 := by rw [h30, zero_add] at hc3; exact hc3
            exact ⟨x₁ + x₃, by
              rw [map_add]
              exact Prod.ext (by simp [hc1, h30]) (by simp [h1b, h32])⟩
          · have h32 : (L₂ x₃).2 = 0 := by
              rcases zmod2_eq_zero_or_one (L₂ x₃).2 with h0z | h1z
              · exact h0z
              · exfalso
                rw [h31, h1z] at hc3
                revert hc3
                decide
            exact ⟨x₃, Prod.ext h31 h32⟩
    have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ LinearMap.range L₂ := by
      rcases zmod2_eq_zero_or_one (L₂ x₂).1 with h0 | h1a
      · exact ⟨x₂, Prod.ext h0 hc2⟩
      · rcases h10 with ⟨y₁₀, hy₁₀⟩
        exact ⟨y₁₀ + x₂, by
          rw [map_add, hy₁₀]
          exact Prod.ext (by simp [h1a]) (by simp [hc2])⟩
    rw [eq_top_iff]
    rintro ⟨p, q⟩ _
    rcases zmod2_eq_zero_or_one p with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one q with rfl | rfl
    · exact Submodule.zero_mem _
    · exact h01
    · exact h10
    · exact (LinearMap.range L₂).add_mem h10 h01
  have hrn_L2 := LinearMap.finrank_range_add_finrank_ker L₂
  rw [hrange_L2, finrank_top, GaloisField.finrank 2 hm0] at hrn_L2
  have hprod_dim : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [hprod_dim] at hrn_L2
  have hU_le_dim := Submodule.finrank_mono hU_le_ker
  omega

/-- For every $m \ge 3$, there exists a permutation $\pi$ of $\mathbb{F}_2^m$ such that the
Maiorana–McFarland function $q(x, y) = x \cdot \pi(y)$ on $\mathbb{F}_2^{2m}$ is bent and admits
a unique $m$-dimensional $\mathcal{M}$-subspace. -/
theorem exists_perm_mm_unique_isMSubspace {m : ℕ} (hm : 3 ≤ m) :
    ∃ π : Equiv.Perm (Fin m → ZMod 2),
      let q : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
        fun w ↦ dotProduct
          (fun i ↦ w ((Fin.castAdd m i).cast (by ring : 2 * m = m + m).symm))
          (π (fun j ↦ w ((Fin.natAdd m j).cast (by ring : 2 * m = m + m).symm)))
      IsBent q ∧
        ∃! V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
          IsMSubspace q V ∧ Module.finrank (ZMod 2) V = m := by
  classical
  let _instFin : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hm0 : m ≠ 0 := by omega
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 m) = m := GaloisField.finrank 2 hm0
  let eF : GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofFinrankEq (GaloisField 2 m) (Fin m → ZMod 2)
      (by rw [hfin, Module.finrank_fin_fun])
  let trForm : GaloisField 2 m →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun v i ↦ Algebra.trace (ZMod 2) (GaloisField 2 m) (eF.symm (Pi.single i 1) * v)
      map_add' := fun v₁ v₂ ↦ by
        ext i
        rw [mul_add, map_add, Pi.add_apply]
      map_smul' := fun c v ↦ by
        ext i
        rw [mul_comm (eF.symm _), Algebra.smul_mul_assoc, mul_comm v, map_smul, RingHom.id_apply,
          Pi.smul_apply, smul_eq_mul] }
  have htr_inj : Function.Injective trForm := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    by_contra hv0
    obtain ⟨b, hb⟩ := galoisField_trace_mul_nondegenerate m hv0
    have hdot : ∀ w : GaloisField 2 m,
        dotProduct (eF w) (trForm v) = Algebra.trace (ZMod 2) (GaloisField 2 m) (w * v) := by
      intro w
      have hw_eq : eF w = ∑ i : Fin m, eF w i • Pi.single i (1 : ZMod 2) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hw_symm : w = ∑ i : Fin m, eF w i • eF.symm (Pi.single i (1 : ZMod 2)) := by
        apply eF.injective
        rw [map_sum]
        simp_rw [map_smul, LinearEquiv.apply_symm_apply]
        exact hw_eq
      conv_rhs => rw [hw_symm, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      rfl
    have hzero := hdot b
    rw [hv, dotProduct_zero] at hzero
    rw [mul_comm v b] at hb
    exact hb hzero.symm
  have htr_bij : Function.Bijective trForm :=
    (Fintype.bijective_iff_injective_and_card trForm).mpr
      ⟨htr_inj, by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        GaloisField.card 2 m hm0]⟩
  let invPerm : Equiv.Perm (Fin m → ZMod 2) :=
    (eF.toEquiv.symm.trans (Equiv.ofBijective (fun y : GaloisField 2 m ↦ y⁻¹)
      (inv_involutive.bijective))).trans (Equiv.ofBijective trForm htr_bij)
  have hm_eq : 2 * m = m + m := by ring
  let q : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
    fun w ↦ dotProduct (fun i ↦ w ((Fin.castAdd m i).cast hm_eq.symm))
      (invPerm (fun j ↦ w ((Fin.natAdd m j).cast hm_eq.symm)))
  have hq_mm : IsMaioranaMcFarland q := by
    refine ⟨invPerm, fun _ ↦ 0, fun x y ↦ ?_⟩
    simp only [q, add_zero]
    have hx : (fun i : Fin m ↦ Fin.addCases x y (((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq)) =
        x := by
      ext i
      have hi : (((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq) = Fin.castAdd m i := by
        ext; simp
      rw [hi, Fin.addCases_left]
    have hy : (fun j : Fin m ↦ Fin.addCases x y (((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq)) =
        y := by
      ext j
      have hj : (((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq) = Fin.natAdd m j := by
        ext; simp
      rw [hj, Fin.addCases_right]
    rw [hx, hy]
  have hq_bent : IsBent q := isBent_of_isMaioranaMcFarland hq_mm
  have hq_eval : ∀ x y : GaloisField 2 m,
      q (fun i ↦ Fin.addCases (eF x) (eF y) (i.cast hm_eq)) =
        Algebra.trace (ZMod 2) (GaloisField 2 m) (x * y⁻¹) := by
    intro x y
    rcases hq_mm with ⟨π', g', hq'⟩
    have hq_pair : q (fun i ↦ Fin.addCases (eF x) (eF y) (i.cast hm_eq)) =
        dotProduct (eF x) (invPerm (eF y)) := by
      simp only [q]
      have hx : (fun i : Fin m ↦
          Fin.addCases (eF x) (eF y) (((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq)) = eF x := by
        ext i
        have hi : (((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq) = Fin.castAdd m i := by
          ext; simp
        rw [hi, Fin.addCases_left]
      have hy : (fun j : Fin m ↦
          Fin.addCases (eF x) (eF y) (((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq)) = eF y := by
        ext j
        have hj : (((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq) = Fin.natAdd m j := by
          ext; simp
        rw [hj, Fin.addCases_right]
      rw [hx, hy]
    rw [hq_pair]
    have hinv_y : invPerm (eF y) = trForm (y⁻¹) := by
      simp [invPerm]
    rw [hinv_y]
    have hx_symm : x = ∑ i : Fin m, eF x i • eF.symm (Pi.single i (1 : ZMod 2)) := by
      apply eF.injective
      rw [map_sum]
      simp_rw [map_smul, LinearEquiv.apply_symm_apply]
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx_symm, Finset.sum_mul, map_sum]
    simp only [dotProduct, trForm, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
  let joinProd : (GaloisField 2 m × GaloisField 2 m) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
    { toFun := fun p i ↦ Fin.addCases (eF p.1) (eF p.2) (i.cast hm_eq)
      map_add' := fun p₁ p₂ ↦ by
        ext i
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]
        rcases lt_or_ge (i : ℕ) m with hlt | hge
        · have h1 : i.cast hm_eq = Fin.castAdd m ⟨i.val, hlt⟩ := Fin.ext rfl
          simp only [h1, Fin.addCases_left, Pi.add_apply]
        · have hi : (i : ℕ) < m + m := by have := i.isLt; omega
          have h1 : i.cast hm_eq = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [h1, Fin.addCases_right, Pi.add_apply]
      map_smul' := fun c p ↦ by
        ext i
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
          map_smul]
        rcases lt_or_ge (i : ℕ) m with hlt | hge
        · have h1 : i.cast hm_eq = Fin.castAdd m ⟨i.val, hlt⟩ := Fin.ext rfl
          simp only [h1, Fin.addCases_left, Pi.smul_apply, smul_eq_mul]
        · have hi : (i : ℕ) < m + m := by have := i.isLt; omega
          have h1 : i.cast hm_eq = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [h1, Fin.addCases_right, Pi.smul_apply, smul_eq_mul]
      invFun := fun w ↦
        (eF.symm (fun i ↦ w ((Fin.castAdd m i).cast hm_eq.symm)),
         eF.symm (fun j ↦ w ((Fin.natAdd m j).cast hm_eq.symm)))
      left_inv := fun p ↦ by
        rcases p with ⟨x, y⟩
        ext <;> dsimp only
        · have hx : (fun i : Fin m ↦
              Fin.addCases (eF x) (eF y) (((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq)) =
              eF x := by
            ext i
            have hi : (((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq) = Fin.castAdd m i := by
              ext; simp
            rw [hi, Fin.addCases_left]
          rw [hx, eF.symm_apply_apply]
        · have hy : (fun j : Fin m ↦
              Fin.addCases (eF x) (eF y) (((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq)) =
              eF y := by
            ext j
            have hj : (((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq) = Fin.natAdd m j := by
              ext; simp
            rw [hj, Fin.addCases_right]
          rw [hy, eF.symm_apply_apply]
      right_inv := fun w ↦ by
        ext k
        dsimp only
        have hk : (k.cast hm_eq).cast hm_eq.symm = k := by ext; simp
        rw [← hk]
        refine Fin.addCases (m := m) (n := m) (fun i ↦ ?_) (fun j ↦ ?_) (k.cast hm_eq)
        · have hi : ((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq = Fin.castAdd m i := by
            ext; rfl
          rw [Fin.addCases_left, eF.apply_symm_apply]
        · have hj : ((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq = Fin.natAdd m j := by
            ext; rfl
          rw [Fin.addCases_right, eF.apply_symm_apply] }
  let V₀ : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) :=
    { carrier := {w | ∀ j : Fin m, w ((Fin.natAdd m j).cast hm_eq.symm) = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun {u₁ u₂} hu₁ hu₂ j ↦ by
        change u₁ _ + u₂ _ = 0
        rw [hu₁ j, hu₂ j, add_zero]
      smul_mem' := fun c {u} hu j ↦ by
        change c * u _ = 0
        rw [hu j, mul_zero] }
  have hV₀_sub : IsMSubspace q V₀ := by
    intro a ha b hb
    ext w
    simp only [secondDeriv_apply, Pi.zero_apply]
    have hq_val : ∀ u : Fin (2 * m) → ZMod 2,
        q u = dotProduct (fun i ↦ u ((Fin.castAdd m i).cast hm_eq.symm))
          (invPerm (fun j ↦ u ((Fin.natAdd m j).cast hm_eq.symm))) := fun _ ↦ rfl
    have hra : (fun j : Fin m ↦ (w + a) ((Fin.natAdd m j).cast hm_eq.symm)) =
        fun j : Fin m ↦ w ((Fin.natAdd m j).cast hm_eq.symm) := by
      ext j; rw [Pi.add_apply, ha j, add_zero]
    have hrb : (fun j : Fin m ↦ (w + b) ((Fin.natAdd m j).cast hm_eq.symm)) =
        fun j : Fin m ↦ w ((Fin.natAdd m j).cast hm_eq.symm) := by
      ext j; rw [Pi.add_apply, hb j, add_zero]
    have hrab : (fun j : Fin m ↦ (w + a + b) ((Fin.natAdd m j).cast hm_eq.symm)) =
        fun j : Fin m ↦ w ((Fin.natAdd m j).cast hm_eq.symm) := by
      ext j; rw [Pi.add_apply, Pi.add_apply, ha j, hb j, add_zero, add_zero]
    rw [hq_val w, hq_val (w + b), hq_val (w + a), hq_val (w + a + b), hra, hrb, hrab]
    simp only [Pi.add_apply]
    rw [show (fun i : Fin m ↦ w ((Fin.castAdd m i).cast hm_eq.symm) +
        b ((Fin.castAdd m i).cast hm_eq.symm)) =
        (fun i ↦ w ((Fin.castAdd m i).cast hm_eq.symm)) +
        (fun i ↦ b ((Fin.castAdd m i).cast hm_eq.symm)) from rfl,
      show (fun i : Fin m ↦ w ((Fin.castAdd m i).cast hm_eq.symm) +
        a ((Fin.castAdd m i).cast hm_eq.symm)) =
        (fun i ↦ w ((Fin.castAdd m i).cast hm_eq.symm)) +
        (fun i ↦ a ((Fin.castAdd m i).cast hm_eq.symm)) from rfl,
      show (fun i : Fin m ↦ w ((Fin.castAdd m i).cast hm_eq.symm) +
        a ((Fin.castAdd m i).cast hm_eq.symm) +
        b ((Fin.castAdd m i).cast hm_eq.symm)) =
        (fun i ↦ w ((Fin.castAdd m i).cast hm_eq.symm)) +
        (fun i ↦ a ((Fin.castAdd m i).cast hm_eq.symm)) +
        (fun i ↦ b ((Fin.castAdd m i).cast hm_eq.symm)) from rfl]
    simp_rw [add_dotProduct]
    generalize dotProduct (fun i ↦ w ((Fin.castAdd m i).cast hm_eq.symm))
      (invPerm (fun j ↦ w ((Fin.natAdd m j).cast hm_eq.symm))) = pw
    generalize dotProduct (fun i ↦ a ((Fin.castAdd m i).cast hm_eq.symm))
      (invPerm (fun j ↦ w ((Fin.natAdd m j).cast hm_eq.symm))) = pa
    generalize dotProduct (fun i ↦ b ((Fin.castAdd m i).cast hm_eq.symm))
      (invPerm (fun j ↦ w ((Fin.natAdd m j).cast hm_eq.symm))) = pb
    fin_cases pw <;> fin_cases pa <;> fin_cases pb <;> decide
  have hV₀_dim : Module.finrank (ZMod 2) V₀ = m := by
    let eV0 : (GaloisField 2 m) ≃ₗ[ZMod 2] V₀ :=
      { toFun := fun x ↦ ⟨joinProd (x, 0), fun j ↦ by
          dsimp only [joinProd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          have hj : (((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq) = Fin.natAdd m j := by
            ext; simp
          rw [hj, Fin.addCases_right, map_zero, Pi.zero_apply]⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (by
          change joinProd (x₁ + x₂, 0) = joinProd (x₁, 0) + joinProd (x₂, 0)
          rw [← map_add, Prod.mk_add_mk, add_zero])
        map_smul' := fun c x ↦ Subtype.ext (by
          change joinProd (c • x, 0) = c • joinProd (x, 0)
          rw [← map_smul, Prod.smul_mk, smul_zero])
        invFun := fun v ↦ (joinProd.symm v.1).1
        left_inv := fun x ↦ by
          have := congrArg Prod.fst (joinProd.left_inv (x, (0 : GaloisField 2 m)))
          exact this
        right_inv := fun v ↦ Subtype.ext (by
          have h2 : (joinProd.symm v.1).2 = 0 := by
            apply eF.injective
            rw [map_zero]
            ext j
            have hj := v.2 j
            simp only [joinProd, LinearEquiv.coe_symm_mk, eF.apply_symm_apply]
            exact hj
          have hp : ((joinProd.symm v.1).1, (0 : GaloisField 2 m)) = joinProd.symm v.1 :=
            Prod.ext rfl h2.symm
          change joinProd ((joinProd.symm v.1).1, 0) = v.1
          rw [hp, joinProd.apply_symm_apply]) }
    rw [← eV0.finrank_eq, hfin]
  refine ⟨invPerm, hq_bent, V₀, ⟨hV₀_sub, hV₀_dim⟩, fun V ⟨hV_sub, hV_dim⟩ ↦ ?_⟩
  let W : Submodule (ZMod 2) (GaloisField 2 m × GaloisField 2 m) :=
    V.comap joinProd.toLinearMap
  have hW_dim : Module.finrank (ZMod 2) W = m := by
    have hmap : W.map joinProd.toLinearMap = V := by
      ext w
      simp [W]
    calc
      Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (W.map joinProd.toLinearMap) :=
        (LinearEquiv.finrank_map_eq joinProd W).symm
      _ = Module.finrank (ZMod 2) V := by rw [hmap]
      _ = m := hV_dim
  have hW_sub : ∀ a b : GaloisField 2 m × GaloisField 2 m, a ∈ W → b ∈ W →
      ∀ x y : GaloisField 2 m,
        Algebra.trace (ZMod 2) (GaloisField 2 m) (x * y⁻¹) +
        Algebra.trace (ZMod 2) (GaloisField 2 m) ((x + b.1) * (y + b.2)⁻¹) +
        Algebra.trace (ZMod 2) (GaloisField 2 m) ((x + a.1) * (y + a.2)⁻¹) +
        Algebra.trace (ZMod 2) (GaloisField 2 m) ((x + a.1 + b.1) * (y + a.2 + b.2)⁻¹) = 0 := by
    intro a b ha hb x y
    have hsec := congrFun (hV_sub (joinProd a) ha (joinProd b) hb) (joinProd (x, y))
    simp only [secondDeriv_apply, Pi.zero_apply] at hsec
    change q (joinProd (x, y)) + q (joinProd (x, y) + joinProd b) +
        q (joinProd (x, y) + joinProd a) +
        q (joinProd (x, y) + joinProd a + joinProd b) = 0 at hsec
    have heq0 : q (joinProd (x, y)) = Algebra.trace (ZMod 2) (GaloisField 2 m) (x * y⁻¹) :=
      hq_eval x y
    have heqb : q (joinProd (x, y) + joinProd b) =
        Algebra.trace (ZMod 2) (GaloisField 2 m) ((x + b.1) * (y + b.2)⁻¹) := by
      rw [← map_add]
      exact hq_eval (x + b.1) (y + b.2)
    have heqa : q (joinProd (x, y) + joinProd a) =
        Algebra.trace (ZMod 2) (GaloisField 2 m) ((x + a.1) * (y + a.2)⁻¹) := by
      rw [← map_add]
      exact hq_eval (x + a.1) (y + a.2)
    have heqab : q (joinProd (x, y) + joinProd a + joinProd b) =
        Algebra.trace (ZMod 2) (GaloisField 2 m) ((x + a.1 + b.1) * (y + a.2 + b.2)⁻¹) := by
      rw [← map_add, ← map_add]
      exact hq_eval (x + a.1 + b.1) (y + a.2 + b.2)
    rwa [heq0, heqb, heqa, heqab] at hsec
  have hall_zero := inv_fun_secondDeriv m W hm hW_sub hW_dim
  have hle : V ≤ V₀ := by
    intro w hw j
    have hmem : joinProd.symm w ∈ W := by
      simp [W, Submodule.mem_comap, hw]
    have h2 := hall_zero (joinProd.symm w) hmem
    have hcoe : (joinProd.symm w).2 =
        eF.symm (fun k ↦ w ((Fin.natAdd m k).cast hm_eq.symm)) := rfl
    rw [hcoe] at h2
    have he := congrArg (fun z ↦ eF z j) h2
    simpa using he
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hV_dim, hV₀_dim]))

/-- For every $m \ge 3$, there exists a bent Boolean function $q \in \mathcal{M}$ on
$\mathbb{F}_2^{2m}$ admitting a unique $m$-dimensional $\mathcal{M}$-subspace. -/
theorem exists_isBent_unique_isMSubspace {m : ℕ} (hm : 3 ≤ m) :
    ∃ q : (Fin (2 * m) → ZMod 2) → ZMod 2,
      IsBent q ∧ IsMaioranaMcFarland q ∧
        ∃! V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
          IsMSubspace q V ∧ Module.finrank (ZMod 2) V = m := by
  obtain ⟨π, hq_bent, huniq⟩ := exists_perm_mm_unique_isMSubspace hm
  let hm_eq : 2 * m = m + m := by ring
  let q : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
    fun w ↦ dotProduct (fun i ↦ w ((Fin.castAdd m i).cast hm_eq.symm))
      (π (fun j ↦ w ((Fin.natAdd m j).cast hm_eq.symm)))
  have hq_mm : IsMaioranaMcFarland q := by
    refine ⟨π, fun _ ↦ 0, fun x y ↦ ?_⟩
    simp only [q, add_zero]
    have hx : (fun i : Fin m ↦ Fin.addCases x y (((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq)) =
        x := by
      ext i
      have hi : (((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq) = Fin.castAdd m i := by
        ext; simp
      rw [hi, Fin.addCases_left]
    have hy : (fun j : Fin m ↦ Fin.addCases x y (((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq)) =
        y := by
      ext j
      have hj : (((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq) = Fin.natAdd m j := by
        ext; simp
      rw [hj, Fin.addCases_right]
    rw [hx, hy]
  exact ⟨q, hq_bent, hq_mm, huniq⟩

end UniqueMSubspace

end Papers.arxiv_2404_16220
