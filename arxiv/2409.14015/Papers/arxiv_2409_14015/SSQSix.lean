module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasong Liu and Huazhong Lü,
   "The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity of
   the balanced shuffle-cube", arXiv:2409.14015 (v1), https://arxiv.org/abs/2409.14015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.VertexBipancyclicity
public import Papers.arxiv_2409_14015.Defs

/-!
# Base Dimension $n = 6$ Witnesses for the Simplified Shuffle-Cube $SSQ_6$

This module formalizes the base-dimension $n = 6$ cycle-embedding and Hamiltonian-path witnesses
for `simplifiedShuffleCube 6` from Section 3 (Table 1) and Section 2 of Yasong Liu and
Huazhong Lü, *The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity
of the balanced shuffle-cube* (`arXiv:2409.14015v1`, 2024), proved under standard Lean axioms.

## Main declarations

* All-zero vertex: `ssqZeroVertex`, `ssqZeroVertex_def`,
  `ssqZeroVertex_apply`.
* Concrete `Fin 32` graph realization and algebraic isomorphism:
  `ssqSixEquivFin32`, `val_ssqSixEquivFin32`,
  `ssqSixEquivFin32_apply`, `ssqSixEquivFin32_symm_apply`,
  `ssqSixEquivFin32_zero`, `ssqSixEquivFin32_symm_zero`,
  `ssqSixAdjBool`, `ssqSixAdjBool_def`,
  `ssqSixFin32`, `ssqSixFin32_def`, `ssqSixFin32_adj`,
  `instDecidableRelSSQSixFin32Adj`,
  `ssqSixIsoFin32`, `ssqSixIsoFin32_apply`,
  `ssqSixIsoFin32_symm_apply`, `ssqSixIsoFin32_zero`,
  `ssqSixIsoFin32_symm_zero`.
* Base-vertex cycle and Hamiltonian-path witnesses:
  `simplifiedShuffleCube_six_exists_cycle_at_zero`,
  `simplifiedShuffleCube_six_exists_hamPath_from_zero`.

## Source correspondence

* Section 3, Table 1 and base vertex-pancyclicity
  (`\label{SSQ6}` at $u = 000000$):
  `simplifiedShuffleCube_six_exists_cycle_at_zero`.
* Section 2, base Hamiltonian connectedness (`\label{SHC}` at $n = 6$ from $u = 000000$):
  `simplifiedShuffleCube_six_exists_hamPath_from_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14015

open SimpleGraph

/-! ### All-zero vertex and `Fin 32` model -/

section BaseVertexAndModel

/-- The all-zero vertex `00...0` of the $n$-dimensional simplified shuffle-cube `SSQVertex n`. -/
def ssqZeroVertex (n : ℕ) : SSQVertex n :=
  ⟨fun _ ↦ false, fun _ _ _ ↦ rfl⟩

/-- Definitional expansion of `ssqZeroVertex`. -/
theorem ssqZeroVertex_def (n : ℕ) :
    ssqZeroVertex n = ⟨fun _ ↦ false, fun _ _ _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem ssqZeroVertex_apply (n : ℕ) (i : Fin n) :
    (ssqZeroVertex n).1 i = false := rfl

private lemma fin32_bit_roundtrip (b4 b3 b2 b1 b0 : Bool) :
    let val := 16 * b4.toNat + 8 * b3.toNat + 4 * b2.toNat + 2 * b1.toNat + b0.toNat
    ((val / 2 ^ 0) % 2 == 1) = b0 ∧ ((val / 2 ^ 1) % 2 == 1) = b1 ∧
      ((val / 2 ^ 2) % 2 == 1) = b2 ∧ ((val / 2 ^ 3) % 2 == 1) = b3 ∧
      ((val / 2 ^ 4) % 2 == 1) = b4 := by
  have h : ∀ x4 x3 x2 x1 x0 : Bool,
      let val := 16 * x4.toNat + 8 * x3.toNat + 4 * x2.toNat + 2 * x1.toNat + x0.toNat
      ((val / 2 ^ 0) % 2 == 1) = x0 ∧ ((val / 2 ^ 1) % 2 == 1) = x1 ∧
        ((val / 2 ^ 2) % 2 == 1) = x2 ∧ ((val / 2 ^ 3) % 2 == 1) = x3 ∧
        ((val / 2 ^ 4) % 2 == 1) = x4 := by
    decide
  exact h b4 b3 b2 b1 b0

private lemma fin32_bits_reassemble (k : Fin 32) :
    16 * ((k.val / 2 ^ 4) % 2 == 1).toNat + 8 * ((k.val / 2 ^ 3) % 2 == 1).toNat +
      4 * ((k.val / 2 ^ 2) % 2 == 1).toNat + 2 * ((k.val / 2 ^ 1) % 2 == 1).toNat +
      ((k.val / 2 ^ 0) % 2 == 1).toNat = k.val := by
  have h : ∀ m : Fin 32,
      16 * ((m.val / 2 ^ 4) % 2 == 1).toNat + 8 * ((m.val / 2 ^ 3) % 2 == 1).toNat +
        4 * ((m.val / 2 ^ 2) % 2 == 1).toNat + 2 * ((m.val / 2 ^ 1) % 2 == 1).toNat +
        ((m.val / 2 ^ 0) % 2 == 1).toNat = m.val := by
    decide
  exact h k

/-- Canonical equivalence identifying `SSQVertex 6` with `Fin 32` via
$u \mapsto 16 u_4 + 8 u_3 + 4 u_2 + 2 u_1 + u_0$ (using $u_5 = u_4$). -/
def ssqSixEquivFin32 : SSQVertex 6 ≃ Fin 32 where
  toFun u :=
    ⟨16 * (u.1 4).toNat + 8 * (u.1 3).toNat + 4 * (u.1 2).toNat +
      2 * (u.1 1).toNat + (u.1 0).toNat, by
        have h4 := Bool.toNat_le (u.1 4)
        have h3 := Bool.toNat_le (u.1 3)
        have h2 := Bool.toNat_le (u.1 2)
        have h1 := Bool.toNat_le (u.1 1)
        have h0 := Bool.toNat_le (u.1 0)
        omega⟩
  invFun k :=
    ⟨fun i : Fin 6 ↦ (k.val / 2 ^ (min i.val 4)) % 2 == 1, fun j hj1 hj2 ↦ by
      have hj : j = 1 := by omega
      subst hj
      rfl⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    have h54 : u.1 5 = u.1 4 := u.2 1 (by omega) (by omega)
    have hbits := fin32_bit_roundtrip (u.1 4) (u.1 3) (u.1 2) (u.1 1) (u.1 0)
    fin_cases i
    · exact hbits.1
    · exact hbits.2.1
    · exact hbits.2.2.1
    · exact hbits.2.2.2.1
    · exact hbits.2.2.2.2
    · exact hbits.2.2.2.2.trans h54.symm
  right_inv k := by exact Fin.ext (fin32_bits_reassemble k)

@[simp, grind =]
theorem val_ssqSixEquivFin32 (u : SSQVertex 6) :
    (ssqSixEquivFin32 u).val =
      16 * (u.1 4).toNat + 8 * (u.1 3).toNat + 4 * (u.1 2).toNat +
        2 * (u.1 1).toNat + (u.1 0).toNat := rfl

/-- Explicit `Fin.mk` formula for `ssqSixEquivFin32`. -/
theorem ssqSixEquivFin32_apply (u : SSQVertex 6) :
    ssqSixEquivFin32 u =
      ⟨16 * (u.1 4).toNat + 8 * (u.1 3).toNat + 4 * (u.1 2).toNat +
        2 * (u.1 1).toNat + (u.1 0).toNat, (ssqSixEquivFin32 u).isLt⟩ := rfl

@[simp, grind =]
theorem ssqSixEquivFin32_symm_apply (k : Fin 32) (i : Fin 6) :
    (ssqSixEquivFin32.symm k).1 i = ((k.val / 2 ^ (min i.val 4)) % 2 == 1) := rfl

@[simp, grind =]
theorem ssqSixEquivFin32_zero :
    ssqSixEquivFin32 (ssqZeroVertex 6) = 0 := by
  ext
  simp

@[simp, grind =]
theorem ssqSixEquivFin32_symm_zero :
    ssqSixEquivFin32.symm 0 = ssqZeroVertex 6 := by
  rw [Equiv.symm_apply_eq]
  exact ssqSixEquivFin32_zero.symm

/-- Fast computable adjacency predicate on `Fin 32` modeling `simplifiedShuffleCube 6`. -/
def ssqSixAdjBool (x y : Fin 32) : Bool :=
  let px := x.val / 4
  let py := y.val / 4
  let sx := x.val % 4
  let sy := y.val % 4
  (px == py && sx != sy && sx + sy != 3) ||
    (sx == sy && ((px != py && px / 4 == py / 4) || px + py == 7))

/-- Definitional expansion of `ssqSixAdjBool`. -/
theorem ssqSixAdjBool_def (x y : Fin 32) :
    ssqSixAdjBool x y =
      ((x.val / 4 == y.val / 4 && x.val % 4 != y.val % 4 && x.val % 4 + y.val % 4 != 3) ||
        (x.val % 4 == y.val % 4 &&
          ((x.val / 4 != y.val / 4 && (x.val / 4) / 4 == (y.val / 4) / 4) ||
            x.val / 4 + y.val / 4 == 7))) := rfl

private lemma ssqSixAdjBool_symm {x y : Fin 32} (h : ssqSixAdjBool x y = true) :
    ssqSixAdjBool y x = true := by
  dsimp only [ssqSixAdjBool] at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  rcases h with ⟨⟨hp, hne⟩, hsum⟩ | ⟨hs, (⟨hne, hdiv⟩ | hsum)⟩
  · exact Or.inl ⟨⟨hp.symm, hne.symm⟩, by omega⟩
  · exact Or.inr ⟨hs.symm, Or.inl ⟨hne.symm, hdiv.symm⟩⟩
  · exact Or.inr ⟨hs.symm, Or.inr (by omega)⟩

private lemma ssqSixAdjBool_irrefl (x : Fin 32) : ssqSixAdjBool x x ≠ true := by
  intro h
  dsimp only [ssqSixAdjBool] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨⟨_, hne⟩, _⟩ | ⟨_, ⟨hne, _⟩ | hsum⟩
  · exact absurd rfl hne
  · exact absurd rfl hne
  · omega

/-- Explicit `Fin 32` graph model isomorphic to `simplifiedShuffleCube 6` via
`ssqSixEquivFin32`. -/
def ssqSixFin32 : SimpleGraph (Fin 32) where
  Adj x y := ssqSixAdjBool x y = true
  symm.symm _ _ h := by exact ssqSixAdjBool_symm h
  loopless.irrefl x h := by exact ssqSixAdjBool_irrefl x h

/-- Definitional expansion of `ssqSixFin32`. -/
theorem ssqSixFin32_def :
    ssqSixFin32 =
      { Adj := fun x y ↦ ssqSixAdjBool x y = true
        symm := ⟨fun _ _ h ↦ by exact ssqSixAdjBool_symm h⟩
        loopless := ⟨fun x h ↦ by exact ssqSixAdjBool_irrefl x h⟩ } := rfl

@[simp, grind =]
theorem ssqSixFin32_adj {x y : Fin 32} :
    ssqSixFin32.Adj x y ↔ ssqSixAdjBool x y = true := Iff.rfl

/-- Fast decidable adjacency instance for `ssqSixFin32`. -/
instance instDecidableRelSSQSixFin32Adj : DecidableRel ssqSixFin32.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (ssqSixAdjBool x y = true))

private lemma forall_fin_four {p : Fin 4 → Prop} :
    (∀ i : Fin 4, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ ?_⟩
  fin_cases i <;> assumption

private lemma div4_val_bits (b4 b3 b2 b1 b0 : Bool) :
    (16 * b4.toNat + 8 * b3.toNat + 4 * b2.toNat + 2 * b1.toNat + b0.toNat) / 4 =
      4 * b4.toNat + 2 * b3.toNat + b2.toNat ∧
    (16 * b4.toNat + 8 * b3.toNat + 4 * b2.toNat + 2 * b1.toNat + b0.toNat) % 4 =
      2 * b1.toNat + b0.toNat := by
  have h : ∀ x4 x3 x2 x1 x0 : Bool,
      (16 * x4.toNat + 8 * x3.toNat + 4 * x2.toNat + 2 * x1.toNat + x0.toNat) / 4 =
        4 * x4.toNat + 2 * x3.toNat + x2.toNat ∧
      (16 * x4.toNat + 8 * x3.toNat + 4 * x2.toNat + 2 * x1.toNat + x0.toNat) % 4 =
        2 * x1.toNat + x0.toNat := by
    decide
  exact h b4 b3 b2 b1 b0

private lemma bits3_eq_iff (a4 a3 a2 b4 b3 b2 : Bool) :
    (a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a4 = b4) ↔
      4 * a4.toNat + 2 * a3.toNat + a2.toNat =
        4 * b4.toNat + 2 * b3.toNat + b2.toNat := by
  have h : ∀ x4 x3 x2 y4 y3 y2 : Bool,
      (x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x4 = y4) ↔
        4 * x4.toNat + 2 * x3.toNat + x2.toNat =
          4 * y4.toNat + 2 * y3.toNat + y2.toNat := by
    decide
  exact h a4 a3 a2 b4 b3 b2

private lemma bits2_eq_iff (a1 a0 b1 b0 : Bool) :
    (a0 = b0 ∧ a1 = b1) ↔ 2 * a1.toNat + a0.toNat = 2 * b1.toNat + b0.toNat := by
  have h : ∀ x1 x0 y1 y0 : Bool,
      (x0 = y0 ∧ x1 = y1) ↔ 2 * x1.toNat + x0.toNat = 2 * y1.toNat + y0.toNat := by
    decide
  exact h a1 a0 b1 b0

private lemma q2_adj_bits_iff (a1 a0 b1 b0 : Bool) :
    ((a0 ≠ b0 ∧ a1 = b1) ∨ (a1 ≠ b1 ∧ a0 = b0)) ↔
      (2 * a1.toNat + a0.toNat ≠ 2 * b1.toNat + b0.toNat ∧
        (2 * a1.toNat + a0.toNat) + (2 * b1.toNat + b0.toNat) ≠ 3) := by
  have h : ∀ x1 x0 y1 y0 : Bool,
      ((x0 ≠ y0 ∧ x1 = y1) ∨ (x1 ≠ y1 ∧ x0 = y0)) ↔
        (2 * x1.toNat + x0.toNat ≠ 2 * y1.toNat + y0.toNat ∧
          (2 * x1.toNat + x0.toNat) + (2 * y1.toNat + y0.toNat) ≠ 3) := by
    decide
  exact h a1 a0 b1 b0

private lemma ssqBlock_adj_bits_iff (a4 a3 a2 b4 b3 b2 : Bool) :
    ((xor a2 b2 = true ∧ xor a3 b3 = true ∧ xor a4 b4 = true ∧ xor a4 b4 = true) ∨
      (xor a2 b2 = true ∧ xor a3 b3 = false ∧ xor a4 b4 = false ∧ xor a4 b4 = false) ∨
      (xor a2 b2 = false ∧ xor a3 b3 = true ∧ xor a4 b4 = false ∧ xor a4 b4 = false) ∨
      (xor a2 b2 = true ∧ xor a3 b3 = true ∧ xor a4 b4 = false ∧ xor a4 b4 = false)) ↔
      (let px := 4 * a4.toNat + 2 * a3.toNat + a2.toNat
       let py := 4 * b4.toNat + 2 * b3.toNat + b2.toNat
       (px ≠ py ∧ px / 4 = py / 4) ∨ px + py = 7) := by
  have h : ∀ x4 x3 x2 y4 y3 y2 : Bool,
      ((xor x2 y2 = true ∧ xor x3 y3 = true ∧ xor x4 y4 = true ∧ xor x4 y4 = true) ∨
        (xor x2 y2 = true ∧ xor x3 y3 = false ∧ xor x4 y4 = false ∧ xor x4 y4 = false) ∨
        (xor x2 y2 = false ∧ xor x3 y3 = true ∧ xor x4 y4 = false ∧ xor x4 y4 = false) ∨
        (xor x2 y2 = true ∧ xor x3 y3 = true ∧ xor x4 y4 = false ∧ xor x4 y4 = false)) ↔
        (let px := 4 * x4.toNat + 2 * x3.toNat + x2.toNat
         let py := 4 * y4.toNat + 2 * y3.toNat + y2.toNat
         (px ≠ py ∧ px / 4 = py / 4) ∨ px + py = 7) := by
    decide
  exact h a4 a3 a2 b4 b3 b2

private lemma ssqSixIsoFin32_map_rel_aux (u v : SSQVertex 6) :
    (simplifiedShuffleCube 6 (by decide)).Adj u v ↔
      ssqSixFin32.Adj (ssqSixEquivFin32 u) (ssqSixEquivFin32 v) := by
  have hu5 : u.1 5 = u.1 4 := u.2 1 (by omega) (by omega)
  have hv5 : v.1 5 = v.1 4 := v.2 1 (by omega) (by omega)
  have hu_div := div4_val_bits (u.1 4) (u.1 3) (u.1 2) (u.1 1) (u.1 0)
  have hv_div := div4_val_bits (v.1 4) (v.1 3) (v.1 2) (v.1 1) (v.1 0)
  have hpx : (ssqSixEquivFin32 u).val / 4 =
      4 * (u.1 4).toNat + 2 * (u.1 3).toNat + (u.1 2).toNat := by
    simpa [val_ssqSixEquivFin32] using hu_div.1
  have hpy : (ssqSixEquivFin32 v).val / 4 =
      4 * (v.1 4).toNat + 2 * (v.1 3).toNat + (v.1 2).toNat := by
    simpa [val_ssqSixEquivFin32] using hv_div.1
  have hsx : (ssqSixEquivFin32 u).val % 4 =
      2 * (u.1 1).toNat + (u.1 0).toNat := by
    simpa [val_ssqSixEquivFin32] using hu_div.2
  have hsy : (ssqSixEquivFin32 v).val % 4 =
      2 * (v.1 1).toNat + (v.1 0).toNat := by
    simpa [val_ssqSixEquivFin32] using hv_div.2
  have hpref : prefixBits 4 (by omega) u.1 = prefixBits 4 (by omega) v.1 ↔
      (ssqSixEquivFin32 u).val / 4 = (ssqSixEquivFin32 v).val / 4 := by
    rw [funext_iff, forall_fin_four]
    simp only [prefixBits_apply]
    change (u.1 2 = v.1 2 ∧ u.1 3 = v.1 3 ∧ u.1 4 = v.1 4 ∧ u.1 5 = v.1 5) ↔ _
    rw [hu5, hv5, hpx, hpy]
    exact bits3_eq_iff (u.1 4) (u.1 3) (u.1 2) (v.1 4) (v.1 3) (v.1 2)
  have hsuf : suffixBits 2 (by omega) u.1 = suffixBits 2 (by omega) v.1 ↔
      (ssqSixEquivFin32 u).val % 4 = (ssqSixEquivFin32 v).val % 4 := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [suffixBits_apply]
    change (u.1 0 = v.1 0 ∧ u.1 1 = v.1 1) ↔ _
    rw [hsx, hsy]
    exact bits2_eq_iff (u.1 1) (u.1 0) (v.1 1) (v.1 0)
  have hq2 : (simplifiedShuffleCube 2 (by decide)).Adj
        (ssqSuffix4 (by omega) u) (ssqSuffix4 (by omega) v) ↔
      ((ssqSixEquivFin32 u).val % 4 ≠ (ssqSixEquivFin32 v).val % 4 ∧
        (ssqSixEquivFin32 u).val % 4 + (ssqSixEquivFin32 v).val % 4 ≠ 3) := by
    rw [simplifiedShuffleCube_adj_two, hypercubeGraph_adj, Fin.exists_fin_two]
    simp only [val_ssqSuffix4, suffixBits_apply, Fin.forall_fin_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    change ((u.1 0 ≠ v.1 0 ∧ ((0 : Fin 2) ≠ 0 → u.1 0 = v.1 0) ∧
          ((1 : Fin 2) ≠ 0 → u.1 1 = v.1 1)) ∨
        (u.1 1 ≠ v.1 1 ∧ ((0 : Fin 2) ≠ 1 → u.1 0 = v.1 0) ∧
          ((1 : Fin 2) ≠ 1 → u.1 1 = v.1 1))) ↔ _
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, h01, h10, not_false_eq_true,
      forall_true_left, true_and, and_true]
    change ((u.1 0 ≠ v.1 0 ∧ u.1 1 = v.1 1) ∨ (u.1 1 ≠ v.1 1 ∧ u.1 0 = v.1 0)) ↔ _
    rw [hsx, hsy]
    exact q2_adj_bits_iff (u.1 1) (u.1 0) (v.1 1) (v.1 0)
  have hbase : ssqBaseGraph.Adj
        (ssqPrefix4 (by decide) (by decide) u) (ssqPrefix4 (by decide) (by decide) v) ↔
      (((ssqSixEquivFin32 u).val / 4 ≠ (ssqSixEquivFin32 v).val / 4 ∧
          ((ssqSixEquivFin32 u).val / 4) / 4 = ((ssqSixEquivFin32 v).val / 4) / 4) ∨
        (ssqSixEquivFin32 u).val / 4 + (ssqSixEquivFin32 v).val / 4 = 7) := by
    rw [ssqBaseGraph_adj, mem_ssqV00]
    simp only [funext_iff, forall_fin_four, val_ssqPrefix4, prefixBits_apply,
      bits4_zero, bits4_one, bits4_two, bits4_three]
    change ((xor (u.1 2) (v.1 2) = true ∧ xor (u.1 3) (v.1 3) = true ∧
          xor (u.1 4) (v.1 4) = true ∧ xor (u.1 5) (v.1 5) = true) ∨
        (xor (u.1 2) (v.1 2) = true ∧ xor (u.1 3) (v.1 3) = false ∧
          xor (u.1 4) (v.1 4) = false ∧ xor (u.1 5) (v.1 5) = false) ∨
        (xor (u.1 2) (v.1 2) = false ∧ xor (u.1 3) (v.1 3) = true ∧
          xor (u.1 4) (v.1 4) = false ∧ xor (u.1 5) (v.1 5) = false) ∨
        (xor (u.1 2) (v.1 2) = true ∧ xor (u.1 3) (v.1 3) = true ∧
          xor (u.1 4) (v.1 4) = false ∧ xor (u.1 5) (v.1 5) = false)) ↔ _
    rw [hu5, hv5, hpx, hpy]
    exact ssqBlock_adj_bits_iff (u.1 4) (u.1 3) (u.1 2) (v.1 4) (v.1 3) (v.1 2)
  change (simplifiedShuffleCube (2 + 4) (by omega)).Adj u v ↔ _
  rw [simplifiedShuffleCube_adj_add_four (by decide) u v, hpref, hsuf, hq2, hbase]
  rw [ssqSixFin32_adj, ssqSixAdjBool_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, and_assoc]

/-- Graph isomorphism identifying `simplifiedShuffleCube 6 (by decide)` with
`ssqSixFin32` (sending `ssqZeroVertex 6` to `0`). -/
def ssqSixIsoFin32 : simplifiedShuffleCube 6 (by decide) ≃g ssqSixFin32 where
  toEquiv := ssqSixEquivFin32
  map_rel_iff' {u v} := by exact (ssqSixIsoFin32_map_rel_aux u v).symm

@[simp, grind =]
theorem ssqSixIsoFin32_apply (u : SSQVertex 6) :
    ssqSixIsoFin32 u = ssqSixEquivFin32 u := rfl

@[simp, grind =]
theorem ssqSixIsoFin32_symm_apply (k : Fin 32) :
    ssqSixIsoFin32.symm k = ssqSixEquivFin32.symm k := rfl

/-- `ssqSixIsoFin32` maps `ssqZeroVertex 6` to `0`. -/
theorem ssqSixIsoFin32_zero :
    ssqSixIsoFin32 (ssqZeroVertex 6) = 0 := by
  simp

/-- `ssqSixIsoFin32.symm` maps `0` to `ssqZeroVertex 6`. -/
theorem ssqSixIsoFin32_symm_zero :
    ssqSixIsoFin32.symm 0 = ssqZeroVertex 6 := by
  simp

end BaseVertexAndModel

/-! ### Table 1 cycles and Hamiltonian paths for $SSQ_6$ -/

section Witnesses

private def ssqSixCycles : List (List (Fin 32)) :=
  [
    [0, 8, 4],
    [0, 1, 3, 2],
    [0, 4, 5, 9, 8],
    [0, 1, 3, 7, 6, 2],
    [0, 4, 5, 7, 11, 9, 8],
    [0, 2, 3, 1, 5, 7, 6, 4],
    [0, 4, 5, 7, 6, 10, 11, 9, 8],
    [0, 2, 3, 1, 5, 7, 11, 10, 6, 4],
    [0, 4, 5, 7, 6, 10, 14, 15, 11, 9, 8],
    [0, 2, 3, 1, 5, 7, 11, 9, 8, 10, 6, 4],
    [0, 4, 5, 7, 6, 10, 14, 12, 13, 15, 11, 9, 8],
    [0, 4, 6, 10, 8, 12, 13, 9, 11, 7, 5, 1, 3, 2],
    [0, 4, 5, 7, 6, 10, 14, 12, 16, 17, 13, 15, 11, 9, 8],
    [0, 4, 6, 10, 8, 12, 14, 15, 13, 9, 11, 7, 5, 1, 3, 2],
    [0, 4, 5, 7, 6, 10, 14, 12, 16, 18, 19, 17, 13, 15, 11, 9, 8],
    [0, 4, 6, 10, 8, 12, 14, 18, 19, 15, 13, 9, 11, 7, 5, 1, 3, 2],
    [0, 4, 5, 7, 6, 10, 14, 12, 16, 18, 22, 23, 19, 17, 13, 15, 11, 9, 8],
    [0, 4, 6, 10, 8, 12, 14, 18, 16, 17, 19, 15, 13, 9, 11, 7, 5, 1, 3, 2],
    [0, 4, 5, 7, 6, 10, 14, 12, 16, 18, 22, 20, 21, 23, 19, 17, 13, 15, 11, 9, 8],
    [0, 4, 6, 10, 8, 12, 14, 18, 16, 20, 21, 17, 19, 15, 13, 9, 11, 7, 5, 1, 3, 2],
    [0, 4, 5, 7, 6, 10, 14, 12, 16, 18, 22, 20, 24, 25, 21, 23, 19, 17, 13, 15, 11, 9, 8],
    [0, 4, 6, 10, 8, 12, 14, 18, 16, 20, 22, 23, 21, 17, 19, 15, 13, 9, 11, 7, 5, 1, 3, 2],
    [0, 4, 5, 7, 6, 10, 14, 12, 16, 18, 22, 20, 24, 26, 27, 25, 21, 23, 19, 17, 13, 15, 11, 9, 8],
    [0, 4, 6, 10, 8, 12, 14, 18, 16, 20, 22, 26, 27, 23, 21, 17, 19, 15, 13, 9, 11, 7, 5, 1, 3, 2],
    [0, 4, 5, 7, 6, 10, 14, 12, 16, 18, 22, 20, 24, 26, 30, 31, 27, 25, 21, 23, 19, 17, 13, 15,
     11, 9, 8],
    [0, 4, 6, 10, 8, 12, 14, 18, 16, 20, 22, 26, 24, 25, 27, 23, 21, 17, 19, 15, 13, 9, 11, 7, 5,
     1, 3, 2],
    [0, 4, 5, 7, 6, 10, 14, 12, 16, 18, 22, 20, 24, 26, 30, 28, 29, 31, 27, 25, 21, 23, 19, 17,
     13, 15, 11, 9, 8],
    [0, 4, 6, 10, 8, 12, 14, 18, 16, 20, 22, 26, 24, 28, 29, 25, 27, 23, 21, 17, 19, 15, 13, 9,
     11, 7, 5, 1, 3, 2],
    [0, 4, 5, 7, 6, 10, 14, 12, 16, 18, 22, 20, 24, 26, 30, 28, 29, 1, 3, 31, 27, 25, 21, 23, 19,
     17, 13, 15, 11, 9, 8],
    [0, 4, 6, 10, 8, 12, 14, 18, 16, 20, 22, 26, 24, 28, 30, 31, 29, 25, 27, 23, 21, 17, 19, 15,
     13, 9, 11, 7, 5, 1, 3, 2]
  ]

private def ssqSixHamPaths : List (List (Fin 32)) :=
  [
    [0, 2, 3, 7, 6, 4, 5, 9, 8, 10, 11, 15, 14, 12, 13, 17, 16, 18, 19, 23, 21, 20, 22, 26, 24,
     25, 27, 31, 30, 28, 29, 1],
    [0, 1, 3, 7, 5, 4, 6, 10, 8, 9, 11, 15, 13, 12, 14, 18, 16, 17, 19, 23, 21, 20, 22, 26, 24,
     25, 27, 31, 29, 28, 30, 2],
    [0, 1, 5, 4, 8, 9, 13, 12, 14, 2, 6, 10, 11, 7, 15, 19, 17, 16, 18, 22, 20, 21, 23, 27, 25,
     24, 26, 30, 28, 29, 31, 3],
    [0, 1, 3, 2, 6, 7, 5, 9, 11, 10, 8, 12, 13, 15, 14, 18, 16, 17, 19, 23, 21, 20, 22, 26, 27,
     25, 29, 31, 30, 28, 24, 4],
    [0, 1, 3, 2, 6, 4, 8, 10, 14, 12, 13, 9, 11, 15, 7, 27, 19, 23, 31, 29, 17, 21, 20, 16, 28,
     30, 18, 22, 26, 24, 25, 5],
    [0, 1, 3, 2, 10, 8, 4, 12, 14, 15, 11, 7, 5, 9, 13, 17, 16, 18, 19, 23, 21, 20, 22, 30, 28,
     24, 25, 29, 31, 27, 26, 6],
    [0, 1, 3, 2, 6, 4, 5, 9, 8, 10, 11, 15, 13, 12, 14, 18, 16, 17, 19, 23, 21, 20, 22, 26, 24,
     25, 29, 28, 30, 31, 27, 7],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 13, 15, 14, 10, 22, 18, 26, 30, 28, 24, 20, 21, 23, 19, 27,
     31, 29, 25, 17, 16, 12, 8],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 10, 8, 12, 14, 15, 13, 17, 16, 18, 19, 23, 22, 20, 24, 26, 27,
     31, 30, 28, 29, 25, 21, 9],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 12, 13, 15, 14, 18, 16, 17, 19, 23, 21, 20, 24, 25, 27, 31,
     29, 28, 30, 26, 22, 10],
    [0, 1, 3, 2, 6, 4, 5, 7, 15, 13, 9, 8, 12, 14, 10, 22, 18, 26, 30, 28, 16, 20, 24, 25, 17, 21,
     29, 31, 19, 27, 23, 11],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 15, 13, 17, 19, 18, 22, 23, 21, 20, 24, 25, 27, 26,
     30, 31, 29, 28, 16, 12],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 16, 18, 22, 20, 24, 26, 30, 28, 29, 21, 17, 25,
     27, 23, 31, 19, 15, 13],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 22, 20, 21, 23, 27, 25, 24, 26, 18, 30, 28, 16, 12, 13,
     17, 29, 31, 19, 15, 14],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 17, 16, 18, 22, 20, 21, 23, 27, 25, 24, 26,
     30, 28, 29, 31, 19, 15],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 21, 23, 27, 25, 29, 31, 30, 18,
     22, 26, 24, 20, 28, 16],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 18, 16, 20, 22, 23, 21, 25, 24, 26,
     27, 31, 30, 28, 29, 17],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 20, 21, 23, 22, 26, 24, 25,
     27, 31, 29, 28, 30, 18],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 16, 18, 22, 20, 24, 26, 30, 28, 29, 21, 23, 31,
     27, 25, 17, 13, 15, 19],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 23, 21, 25, 27, 26,
     30, 31, 29, 28, 24, 20],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 24, 26, 30, 28,
     29, 25, 27, 31, 23, 21],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 26, 24, 20, 28, 30, 31,
     27, 25, 29, 21, 23, 22],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 21, 25, 24, 26,
     30, 28, 29, 31, 27, 23],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 21, 23, 31, 27,
     25, 29, 28, 30, 26, 24],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 21, 23, 27, 26,
     24, 28, 30, 31, 29, 25],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 21, 23, 27, 25,
     24, 28, 29, 31, 30, 26],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 21, 23, 31, 29,
     25, 24, 28, 30, 26, 27],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 21, 23, 27, 25,
     24, 26, 30, 31, 29, 28],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 21, 23, 31, 27,
     25, 24, 26, 30, 28, 29],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 21, 23, 31, 27,
     25, 29, 28, 24, 26, 30],
    [0, 1, 3, 2, 6, 4, 5, 7, 11, 9, 8, 10, 14, 12, 13, 15, 19, 17, 16, 18, 22, 20, 21, 23, 27, 25,
     24, 26, 30, 28, 29, 31]
  ]

private theorem ssqSixCycles_length : ssqSixCycles.length = 30 := rfl

private theorem ssqSixCycles_ok :
    (ssqSixCycles.zip (List.range' 3 30)).all
      (fun p ↦ ssqSixFin32.isCycleList p.1 && (p.1.length == p.2) &&
        (p.1.head? == some (0 : Fin 32))) = true := by
  decide

private theorem ssqSixHamPaths_length : ssqSixHamPaths.length = 31 := rfl

private theorem ssqSixHamPaths_ok :
    (ssqSixHamPaths.zip (List.range' 1 31)).all
      (fun p ↦ if hk : p.2 < 32 then ssqSixFin32.isHamPathList 0 ⟨p.2, hk⟩ p.1 else false) =
      true := by
  decide

/-- Base-dimension cycle-embedding witness for $SSQ_6$: for every integer `ℓ` with
`3 ≤ ℓ ≤ Fintype.card (SSQVertex 6)`, the all-zero vertex `ssqZeroVertex 6` lies on a simple
cycle of length `ℓ` in `simplifiedShuffleCube 6`. -/
theorem simplifiedShuffleCube_six_exists_cycle_at_zero (hn : 6 % 4 = 2) {ℓ : ℕ} (h3 : 3 ≤ ℓ)
    (hℓ : ℓ ≤ Fintype.card (SSQVertex 6)) :
    ∃ c : (simplifiedShuffleCube 6 hn).Walk (ssqZeroVertex 6) (ssqZeroVertex 6),
      c.IsCycle ∧ c.length = ℓ := by
  have hcard : Fintype.card (SSQVertex 6) = 32 := by
    simpa using card_ssqVertex hn
  have hidx : ℓ - 3 < 30 := by omega
  have hzip_len : (ssqSixCycles.zip (List.range' 3 30)).length = 30 := by
    simp [ssqSixCycles_length]
  have hmem := List.getElem_mem (by rw [hzip_len]; exact hidx :
    ℓ - 3 < (ssqSixCycles.zip (List.range' 3 30)).length)
  have hprop := List.all_eq_true.mp ssqSixCycles_ok _ hmem
  have hget : (ssqSixCycles.zip (List.range' 3 30))[ℓ - 3]'(by rw [hzip_len]; exact hidx) =
      (ssqSixCycles[ℓ - 3]'(by rw [ssqSixCycles_length]; exact hidx), ℓ) := by
    rw [List.getElem_zip, List.getElem_range']
    congr 1
    omega
  rw [hget] at hprop
  simp only [Bool.and_eq_true, beq_iff_eq] at hprop
  rcases hprop with ⟨⟨hcyc, hlen⟩, hhead⟩
  have h0 : (0 : Fin 32) ∈ ssqSixCycles[ℓ - 3]'(by rw [ssqSixCycles_length]; exact hidx) := by
    cases hL : ssqSixCycles[ℓ - 3]'(by rw [ssqSixCycles_length]; exact hidx) with
    | nil => rw [hL] at hhead; cases hhead
    | cons a as =>
      rw [hL, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact List.mem_cons_self
  obtain ⟨c, hc, hclen⟩ := exists_isCycle_of_isCycleList_at hcyc h0
  refine ⟨(c.map ssqSixIsoFin32.symm.toHom).copy ssqSixIsoFin32_symm_zero
      ssqSixIsoFin32_symm_zero, ?_, ?_⟩
  · exact (Walk.isCycle_copy _ _).mpr (hc.map (f := ssqSixIsoFin32.symm.toHom)
      ssqSixIsoFin32.symm.injective)
  · rw [Walk.length_copy, Walk.length_map, hclen, hlen]

/-- Base-dimension Hamiltonian-path witness from `ssqZeroVertex 6` in $SSQ_6$: for every vertex
`v ≠ ssqZeroVertex 6`, there is a Hamiltonian walk from `ssqZeroVertex 6` to `v` in
`simplifiedShuffleCube 6`. -/
theorem simplifiedShuffleCube_six_exists_hamPath_from_zero (hn : 6 % 4 = 2) {v : SSQVertex 6}
    (hv : ssqZeroVertex 6 ≠ v) :
    ∃ p : (simplifiedShuffleCube 6 hn).Walk (ssqZeroVertex 6) v, p.IsHamiltonian := by
  let k : Fin 32 := ssqSixIsoFin32 v
  have hk0 : k ≠ 0 := fun h ↦ hv (ssqSixIsoFin32.injective (ssqSixIsoFin32_zero.trans h.symm))
  have hkpos : 1 ≤ k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
  have hklt : k.val < 32 := k.isLt
  have hidx : k.val - 1 < 31 := by omega
  have hzip_len : (ssqSixHamPaths.zip (List.range' 1 31)).length = 31 := by
    simp [ssqSixHamPaths_length]
  have hmem := List.getElem_mem (by rw [hzip_len]; exact hidx :
    k.val - 1 < (ssqSixHamPaths.zip (List.range' 1 31)).length)
  have hprop := List.all_eq_true.mp ssqSixHamPaths_ok _ hmem
  have hget : (ssqSixHamPaths.zip (List.range' 1 31))[k.val - 1]'(by rw [hzip_len]; exact hidx) =
      (ssqSixHamPaths[k.val - 1]'(by rw [ssqSixHamPaths_length]; exact hidx), k.val) := by
    rw [List.getElem_zip, List.getElem_range']
    congr 1
    omega
  rw [hget, dite_eq_left hklt] at hprop
  have hham : ssqSixFin32.isHamPathList 0 k
      (ssqSixHamPaths[k.val - 1]'(by rw [ssqSixHamPaths_length]; exact hidx)) = true := by
    simpa [Fin.eta] using hprop
  obtain ⟨p, hp⟩ := exists_isHamiltonian_of_isHamPathList hham
  refine ⟨(p.map ssqSixIsoFin32.symm.toHom).copy ssqSixIsoFin32_symm_zero
      (ssqSixIsoFin32.symm_apply_apply v), ?_⟩
  exact Walk.isHamiltonian_copy.mpr (hp.map ssqSixIsoFin32.symm.bijective)

end Witnesses

end Papers.arxiv_2409_14015
