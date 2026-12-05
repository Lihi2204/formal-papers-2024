module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan-Vanja Boroja, Damjana Kokol Bukovšek,
   Nik Stopar, "When does an infinite ring have a finite compressed commuting graph?",
   arXiv:2411.07358v1, https://arxiv.org/abs/2411.07358v1, DOI:
   https://doi.org/10.1142/s0219498826501483. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07358.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Data.Nat.Squarefree

import Mathlib.Basic.Denumerable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Int.GCD

/-!
# Semidirect Products of Rings and Unital Compressed Commuting Graphs

This module develops two-sided $Z$-rings, ring semidirect products $Z \ltimes I$, split exact
sequences of rings, the unitality criterion for semidirect products, and the compressed commuting
graphs of $\mathbb{Z}[1/m]$ and $\mathbb{Z} \times \mathbb{Z}$, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `TwoSidedZRing`, `RingSemidirectProduct`: two-sided $Z$-rings and nonunital ring semidirect
  products $Z \ltimes I$.
* `splitExact_existsUnique_lsmul`, `splitExact_existsUnique_rsmul`, `splitExact_add_and_inter`,
  `TwoSidedZRing.ofSplitExact`, `splitExactRingEquivSemidirect`,
  `splitExactUnitalRingEquivSemidirect`: split exact sequence structure and ring isomorphism
  $Z \ltimes I \simeq R$ (both nonunital and unital).
* `exists_isOne_ringSemidirectProduct_iff`, `IsUnitalSemidirect`, `isOne_ringSemidirectProduct_iff`,
  `isUnitalSemidirect_of_isOne`, `UnitalRingSemidirectProduct`,
  `unitalSemidirectZeroActionEquivProd`, `unitizeRingEquivSemidirect`: full characterization of
  when $Z \ltimes I$ is unital, direct product specialization ($e = 1$), and realization of minimal
  unitization $R^1 \simeq \mathbb{Z}_m \ltimes R$.
* `unitalCompressedCommutingGraph_localizationAway_int`,
  `compressedCommutingGraph_localizationAway_int`: $\Lambda^1(\mathbb{Z}[1/m]) \simeq K^\circ_{2^s}$
  and $\Lambda(\mathbb{Z}[1/m]) \simeq K^\circ_{\aleph_0}$.
* `unitalCompressedCommutingGraph_int`, `infinite_unitalCompressedCommutingGraph_int_prod_int`:
  $\Lambda^1(\mathbb{Z}) \simeq K^\circ_1$ while $\Lambda^1(\mathbb{Z} \times \mathbb{Z})$ is
  infinite.

## Source correspondence

* `part2_arXiv.tex`, Section 4 (`\label{sec:semidirect}`):
  - `\label{ex:Z1/m}`: `unitalCompressedCommutingGraph_localizationAway_int`,
    `natCard_unitalCompressedCommutingGraph_localizationAway_int`,
    `compressedCommutingGraph_localizationAway_int`.
  - Direct product example ($\mathbb{Z} \times \mathbb{Z}$): `unitalCompressedCommutingGraph_int`,
    `infinite_unitalCompressedCommutingGraph_int_prod_int`.
  - Split exact sequences, semidirect products, eq. `\eqref{eq:usp}`, and remark
    $R^1 = \mathbb{Z}_m \ltimes R$: `TwoSidedZRing`, `RingSemidirectProduct`,
    `TwoSidedZRing.ofSplitExact`, `splitExactRingEquivSemidirect`,
    `exists_isOne_ringSemidirectProduct_iff`, `IsUnitalSemidirect`,
    `UnitalRingSemidirectProduct`, `splitExactUnitalRingEquivSemidirect`,
    `unitizeRingEquivSemidirect`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07358

universe u v w

/-! ### Two-Sided $Z$-Rings and Semidirect Products -/

/-- A two-sided $Z$-ring structure on a nonunital ring `I` over a nonunital ring `Z`:
a $Z$-bimodule structure compatible with the multiplication of `I`. -/
class TwoSidedZRing (Z : Type u) (I : Type v) [NonUnitalRing Z] [NonUnitalRing I] where
  /-- Left scalar multiplication of `Z` on `I`. -/
  lsmul : Z → I → I
  /-- Right scalar multiplication of `I` by `Z`. -/
  rsmul : I → Z → I
  /-- Left scalar multiplication distributes over addition in `Z`. -/
  add_lsmul : ∀ (z₁ z₂ : Z) (x : I), lsmul (z₁ + z₂) x = lsmul z₁ x + lsmul z₂ x
  /-- Left scalar multiplication distributes over addition in `I`. -/
  lsmul_add : ∀ (z : Z) (x₁ x₂ : I), lsmul z (x₁ + x₂) = lsmul z x₁ + lsmul z x₂
  /-- Associativity of left scalar multiplication with ring multiplication in `Z`. -/
  mul_lsmul : ∀ (z₁ z₂ : Z) (x : I), lsmul (z₁ * z₂) x = lsmul z₁ (lsmul z₂ x)
  /-- Right scalar multiplication distributes over addition in `Z`. -/
  rsmul_add : ∀ (x : I) (z₁ z₂ : Z), rsmul x (z₁ + z₂) = rsmul x z₁ + rsmul x z₂
  /-- Right scalar multiplication distributes over addition in `I`. -/
  add_rsmul : ∀ (x₁ x₂ : I) (z : Z), rsmul (x₁ + x₂) z = rsmul x₁ z + rsmul x₂ z
  /-- Associativity of right scalar multiplication with ring multiplication in `Z`. -/
  rsmul_mul : ∀ (x : I) (z₁ z₂ : Z), rsmul x (z₁ * z₂) = rsmul (rsmul x z₁) z₂
  /-- Left and right scalar multiplications commute with each other. -/
  lsmul_rsmul : ∀ (z₁ : Z) (x : I) (z₂ : Z), lsmul z₁ (rsmul x z₂) = rsmul (lsmul z₁ x) z₂
  /-- Compatibility of left scalar multiplication with multiplication in `I`. -/
  lsmul_mul_assoc : ∀ (z : Z) (x₁ x₂ : I), lsmul z (x₁ * x₂) = lsmul z x₁ * x₂
  /-- Middle associativity between right and left scalar multiplications in `I`. -/
  mul_lsmul_eq_rsmul_mul : ∀ (x₁ : I) (z : Z) (x₂ : I), x₁ * lsmul z x₂ = rsmul x₁ z * x₂
  /-- Compatibility of right scalar multiplication with multiplication in `I`. -/
  mul_rsmul_assoc : ∀ (x₁ x₂ : I) (z : Z), rsmul (x₁ * x₂) z = x₁ * rsmul x₂ z

namespace TwoSidedZRing

section Basic

variable {Z : Type u} {I : Type v} [NonUnitalRing Z] [NonUnitalRing I] [TwoSidedZRing Z I]

/-- Left scalar multiplication by `0 : Z` is `0`. -/
@[simp] theorem zero_lsmul (x : I) : lsmul (0 : Z) x = 0 := by
  have h := add_lsmul (0 : Z) (0 : Z) x
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Left scalar multiplication on `0 : I` is `0`. -/
@[simp] theorem lsmul_zero (z : Z) : lsmul z (0 : I) = 0 := by
  have h := lsmul_add z (0 : I) (0 : I)
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Right scalar multiplication on `0 : I` is `0`. -/
@[simp] theorem zero_rsmul (z : Z) : rsmul (0 : I) z = 0 := by
  have h := add_rsmul (0 : I) (0 : I) z
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Right scalar multiplication by `0 : Z` is `0`. -/
@[simp] theorem rsmul_zero (x : I) : rsmul x (0 : Z) = 0 := by
  have h := rsmul_add x (0 : Z) (0 : Z)
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Negation on the left factor of `lsmul`. -/
@[simp] theorem neg_lsmul (z : Z) (x : I) : lsmul (-z) x = -lsmul z x :=
  eq_neg_of_add_eq_zero_left (by rw [← add_lsmul, neg_add_cancel, zero_lsmul])

/-- Negation on the right factor of `lsmul`. -/
@[simp] theorem lsmul_neg (z : Z) (x : I) : lsmul z (-x) = -lsmul z x :=
  eq_neg_of_add_eq_zero_left (by rw [← lsmul_add, neg_add_cancel, lsmul_zero])

/-- Negation on the left factor of `rsmul`. -/
@[simp] theorem neg_rsmul (x : I) (z : Z) : rsmul (-x) z = -rsmul x z :=
  eq_neg_of_add_eq_zero_left (by rw [← add_rsmul, neg_add_cancel, zero_rsmul])

/-- Negation on the right factor of `rsmul`. -/
@[simp] theorem rsmul_neg (x : I) (z : Z) : rsmul x (-z) = -rsmul x z :=
  eq_neg_of_add_eq_zero_left (by rw [← rsmul_add, neg_add_cancel, rsmul_zero])

/-- Natural number scalar multiplication on the left of `rsmul`. -/
theorem nsmul_rsmul (n : ℕ) (x : I) (z : Z) : rsmul (n • x) z = n • rsmul x z := by
  induction n with | zero => simp | succ n ih => simp [add_nsmul, add_rsmul, ih]

/-- Integer scalar multiplication on the left of `rsmul`. -/
theorem zsmul_rsmul (k : ℤ) (x : I) (z : Z) : rsmul (k • x) z = k • rsmul x z := by
  cases k with
  | ofNat n => simpa using nsmul_rsmul n x z
  | negSucc n => simp [negSucc_zsmul, nsmul_rsmul]

end Basic

/-- Any nonunital ring homomorphism `φ : Z →ₙ+* I` equips `I` with a canonical `TwoSidedZRing Z I`
structure via left and right multiplication by `φ z`. -/
@[instance_reducible]
def ofRingHom {Z : Type u} {I : Type v} [NonUnitalRing Z] [NonUnitalRing I] (φ : Z →ₙ+* I) :
    TwoSidedZRing Z I where
  lsmul z x := φ z * x
  rsmul x z := x * φ z
  add_lsmul z₁ z₂ x := by rw [map_add, add_mul]
  lsmul_add z x₁ x₂ := mul_add _ _ _
  mul_lsmul z₁ z₂ x := by rw [map_mul, mul_assoc]
  rsmul_add x z₁ z₂ := by rw [map_add, mul_add]
  add_rsmul x₁ x₂ z := add_mul _ _ _
  rsmul_mul x z₁ z₂ := by rw [map_mul, mul_assoc]
  lsmul_rsmul z₁ x z₂ := (mul_assoc _ _ _).symm
  lsmul_mul_assoc z x₁ x₂ := (mul_assoc _ _ _).symm
  mul_lsmul_eq_rsmul_mul x₁ z x₂ := (mul_assoc _ _ _).symm
  mul_rsmul_assoc x₁ x₂ z := mul_assoc _ _ _

/-- Every nonunital ring `I` is canonically a two-sided `ℤ`-ring via integer scalar
multiplication. -/
@[instance_reducible]
def ofZSMul (I : Type v) [NonUnitalRing I] : TwoSidedZRing ℤ I where
  lsmul k x := k • x
  rsmul x k := k • x
  add_lsmul k₁ k₂ x := add_zsmul x k₁ k₂
  lsmul_add k x₁ x₂ := zsmul_add x₁ x₂ k
  mul_lsmul k₁ k₂ x := mul_zsmul x k₁ k₂
  rsmul_add x k₁ k₂ := add_zsmul x k₁ k₂
  add_rsmul x₁ x₂ k := zsmul_add x₁ x₂ k
  rsmul_mul x k₁ k₂ := by rw [mul_comm, mul_zsmul]
  lsmul_rsmul k₁ x k₂ := by rw [← mul_zsmul, mul_comm, mul_zsmul]
  lsmul_mul_assoc k x₁ x₂ := by
    have hnat (n : ℕ) : n • (x₁ * x₂) = (n • x₁) * x₂ := by
      induction n with | zero => simp | succ n ih => simp [add_nsmul, add_mul, ih]
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n => simp [negSucc_zsmul, neg_mul, hnat]
  mul_lsmul_eq_rsmul_mul x₁ k x₂ := by
    have hnat (n : ℕ) : x₁ * (n • x₂) = (n • x₁) * x₂ := by
      induction n with | zero => simp | succ n ih => simp [add_nsmul, mul_add, add_mul, ih]
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n => simp [negSucc_zsmul, mul_neg, neg_mul, hnat]
  mul_rsmul_assoc x₁ x₂ k := by
    have hnat (n : ℕ) : n • (x₁ * x₂) = x₁ * (n • x₂) := by
      induction n with | zero => simp | succ n ih => simp [add_nsmul, mul_add, ih]
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n => simp [negSucc_zsmul, mul_neg, hnat]

end TwoSidedZRing

/-- The ring semidirect product $Z \ltimes I$ of a nonunital ring `Z` and a two-sided $Z$-ring `I`,
with componentwise addition and multiplication
$(z_1, x_1)(z_2, x_2) = (z_1 z_2, z_1 \cdot x_2 + x_1 \cdot z_2 + x_1 x_2)$. -/
@[ext]
structure RingSemidirectProduct (Z : Type u) (I : Type v) [NonUnitalRing Z] [NonUnitalRing I]
    [TwoSidedZRing Z I] where
  /-- The component in `Z`. -/
  fst : Z
  /-- The component in `I`. -/
  snd : I

namespace RingSemidirectProduct

section NonUnital

variable {Z : Type u} {I : Type v} [NonUnitalRing Z] [NonUnitalRing I] [TwoSidedZRing Z I]

instance instZero : Zero (RingSemidirectProduct Z I) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (RingSemidirectProduct Z I) := ⟨fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance instNeg : Neg (RingSemidirectProduct Z I) := ⟨fun a ↦ ⟨-a.fst, -a.snd⟩⟩
instance instSub : Sub (RingSemidirectProduct Z I) := ⟨fun a b ↦ ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
instance instMul : Mul (RingSemidirectProduct Z I) :=
  ⟨fun a b ↦ ⟨a.fst * b.fst,
    TwoSidedZRing.lsmul a.fst b.snd + TwoSidedZRing.rsmul a.snd b.fst + a.snd * b.snd⟩⟩

@[simp] theorem zero_fst : (0 : RingSemidirectProduct Z I).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : RingSemidirectProduct Z I).snd = 0 := rfl
@[simp] theorem add_fst (a b : RingSemidirectProduct Z I) : (a + b).fst = a.fst + b.fst := rfl
@[simp] theorem add_snd (a b : RingSemidirectProduct Z I) : (a + b).snd = a.snd + b.snd := rfl
@[simp] theorem neg_fst (a : RingSemidirectProduct Z I) : (-a).fst = -a.fst := rfl
@[simp] theorem neg_snd (a : RingSemidirectProduct Z I) : (-a).snd = -a.snd := rfl
@[simp] theorem sub_fst (a b : RingSemidirectProduct Z I) : (a - b).fst = a.fst - b.fst := rfl
@[simp] theorem sub_snd (a b : RingSemidirectProduct Z I) : (a - b).snd = a.snd - b.snd := rfl
@[simp] theorem mul_fst (a b : RingSemidirectProduct Z I) : (a * b).fst = a.fst * b.fst := rfl
@[simp] theorem mul_snd (a b : RingSemidirectProduct Z I) :
    (a * b).snd =
      TwoSidedZRing.lsmul a.fst b.snd + TwoSidedZRing.rsmul a.snd b.fst + a.snd * b.snd := rfl

/-- Nonunital ring structure on the semidirect product $Z \ltimes I$. -/
instance instNonUnitalRing : NonUnitalRing (RingSemidirectProduct Z I) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  nsmul_zero a := by ext <;> (change 0 • _ = _; simp)
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul k a := ⟨k • a.fst, k • a.snd⟩
  zsmul_zero' a := by ext <;> (change (0 : ℤ) • _ = _; simp)
  zsmul_succ' n a := by
    ext <;> (change (n.succ : ℤ) • _ = (n : ℤ) • _ + _; rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := by
    ext <;>
      (change (Int.negSucc n) • _ = -((n.succ : ℤ) • _); rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by
    ext
    · simp [mul_add]
    · simp only [mul_snd, add_fst, add_snd, TwoSidedZRing.lsmul_add, TwoSidedZRing.rsmul_add,
        mul_add]; abel
  right_distrib a b c := by
    ext
    · simp [add_mul]
    · simp only [mul_snd, add_fst, add_snd, TwoSidedZRing.add_lsmul, TwoSidedZRing.add_rsmul,
        add_mul]; abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by
    ext
    · simp [mul_assoc]
    · simp only [mul_snd, mul_fst, TwoSidedZRing.mul_lsmul, TwoSidedZRing.add_rsmul,
        TwoSidedZRing.rsmul_mul, TwoSidedZRing.lsmul_rsmul, TwoSidedZRing.mul_rsmul_assoc,
        TwoSidedZRing.lsmul_add, add_mul, mul_add, TwoSidedZRing.lsmul_mul_assoc,
        TwoSidedZRing.mul_lsmul_eq_rsmul_mul, mul_assoc]; abel

end NonUnital

end RingSemidirectProduct

/-! ### Split Exact Sequences of Rings -/

section SplitExact

variable {I : Type u} {R : Type v} {Z : Type w}
variable [NonUnitalRing I] [NonUnitalRing R] [NonUnitalRing Z]
variable (f : I →ₙ+* R) (g : R →ₙ+* Z) (h : Z →ₙ+* R)

/-- Existence of left scalar multiplication in `TwoSidedZRing.ofSplitExact`. -/
lemma splitExact_exists_lsmul
    (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f) (hgh : ∀ z : Z, g (h z) = z) (z : Z) (x : I) :
    ∃ y : I, f y = h z * f x :=
  (hfg (h z * f x)).mp (by rw [map_mul, hgh z, (hfg (f x)).mpr ⟨x, rfl⟩, mul_zero])

/-- Existence of right scalar multiplication in `TwoSidedZRing.ofSplitExact`. -/
lemma splitExact_exists_rsmul
    (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f) (hgh : ∀ z : Z, g (h z) = z) (x : I) (z : Z) :
    ∃ y : I, f y = f x * h z :=
  (hfg (f x * h z)).mp (by rw [map_mul, (hfg (f x)).mpr ⟨x, rfl⟩, hgh z, zero_mul])

/-- Existence and uniqueness of left scalar multiplication in a split exact sequence. -/
theorem splitExact_existsUnique_lsmul
    (hf : Function.Injective f) (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f)
    (hgh : ∀ z : Z, g (h z) = z) (z : Z) (x : I) :
    ∃! y : I, f y = h z * f x := by
  obtain ⟨y, hy⟩ := splitExact_exists_lsmul f g h hfg hgh z x
  exact ⟨y, hy, fun y' hy' ↦ hf (hy'.trans hy.symm)⟩

/-- Existence and uniqueness of right scalar multiplication in a split exact sequence. -/
theorem splitExact_existsUnique_rsmul
    (hf : Function.Injective f) (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f)
    (hgh : ∀ z : Z, g (h z) = z) (x : I) (z : Z) :
    ∃! y : I, f y = f x * h z := by
  obtain ⟨y, hy⟩ := splitExact_exists_rsmul f g h hfg hgh x z
  exact ⟨y, hy, fun y' hy' ↦ hf (hy'.trans hy.symm)⟩

/-- Direct-sum decomposition $R = h(Z) + f(I)$ and trivial intersection $f(I) \cap h(Z) = \{0\}$
for a split exact sequence of rings. -/
theorem splitExact_add_and_inter
    (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f) (hgh : ∀ z : Z, g (h z) = z) :
    (∀ r : R, ∃ (z : Z) (x : I), h z + f x = r) ∧
      Set.range f ∩ Set.range h = {0} := by
  refine ⟨fun r ↦ ?_, Set.Subset.antisymm ?_ ?_⟩
  · obtain ⟨x, hx⟩ := (hfg (r - h (g r))).mp (by rw [map_sub, hgh, sub_self])
    exact ⟨g r, x, by rw [hx, add_sub_cancel]⟩
  · rintro r ⟨⟨x, rfl⟩, ⟨z, hz⟩⟩
    have hz0 : z = 0 := by rw [← hgh z, hz, (hfg (f x)).mpr ⟨x, rfl⟩]
    rw [Set.mem_singleton_iff, ← hz, hz0, map_zero]
  · rintro r rfl
    exact ⟨⟨0, map_zero f⟩, ⟨0, map_zero h⟩⟩

/-- The two-sided $Z$-ring structure on `I` induced by a split exact sequence
$0 \to I \xrightarrow{f} R \xrightarrow{g} Z \to 0$ with section $h : Z \to R$. -/
@[instance_reducible]
noncomputable def TwoSidedZRing.ofSplitExact
    (hf : Function.Injective f) (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f)
    (hgh : ∀ z : Z, g (h z) = z) : TwoSidedZRing Z I :=
  let lsmulFn (z : Z) (x : I) : I := Classical.choose (splitExact_exists_lsmul f g h hfg hgh z x)
  let rsmulFn (x : I) (z : Z) : I := Classical.choose (splitExact_exists_rsmul f g h hfg hgh x z)
  have hl (z : Z) (x : I) : f (lsmulFn z x) = h z * f x :=
    Classical.choose_spec (splitExact_exists_lsmul f g h hfg hgh z x)
  have hr (x : I) (z : Z) : f (rsmulFn x z) = f x * h z :=
    Classical.choose_spec (splitExact_exists_rsmul f g h hfg hgh x z)
  { lsmul := lsmulFn
    rsmul := rsmulFn
    add_lsmul := fun z₁ z₂ x ↦ hf (calc
      f (lsmulFn (z₁ + z₂) x) = h (z₁ + z₂) * f x := hl (z₁ + z₂) x
      _ = f (lsmulFn z₁ x) + f (lsmulFn z₂ x) := by rw [map_add, add_mul, hl, hl]
      _ = f (lsmulFn z₁ x + lsmulFn z₂ x) := (map_add _ _ _).symm)
    lsmul_add := fun z x₁ x₂ ↦ hf (calc
      f (lsmulFn z (x₁ + x₂)) = h z * f (x₁ + x₂) := hl z (x₁ + x₂)
      _ = f (lsmulFn z x₁) + f (lsmulFn z x₂) := by rw [map_add, mul_add, hl, hl]
      _ = f (lsmulFn z x₁ + lsmulFn z x₂) := (map_add _ _ _).symm)
    mul_lsmul := fun z₁ z₂ x ↦ hf (calc
      f (lsmulFn (z₁ * z₂) x) = h (z₁ * z₂) * f x := hl (z₁ * z₂) x
      _ = h z₁ * (h z₂ * f x) := by rw [map_mul, mul_assoc]
      _ = h z₁ * f (lsmulFn z₂ x) := by rw [hl]
      _ = f (lsmulFn z₁ (lsmulFn z₂ x)) := (hl z₁ (lsmulFn z₂ x)).symm)
    rsmul_add := fun x z₁ z₂ ↦ hf (calc
      f (rsmulFn x (z₁ + z₂)) = f x * h (z₁ + z₂) := hr x (z₁ + z₂)
      _ = f (rsmulFn x z₁) + f (rsmulFn x z₂) := by rw [map_add, mul_add, hr, hr]
      _ = f (rsmulFn x z₁ + rsmulFn x z₂) := (map_add _ _ _).symm)
    add_rsmul := fun x₁ x₂ z ↦ hf (calc
      f (rsmulFn (x₁ + x₂) z) = f (x₁ + x₂) * h z := hr (x₁ + x₂) z
      _ = f (rsmulFn x₁ z) + f (rsmulFn x₂ z) := by rw [map_add, add_mul, hr, hr]
      _ = f (rsmulFn x₁ z + rsmulFn x₂ z) := (map_add _ _ _).symm)
    rsmul_mul := fun x z₁ z₂ ↦ hf (calc
      f (rsmulFn x (z₁ * z₂)) = f x * h (z₁ * z₂) := hr x (z₁ * z₂)
      _ = (f x * h z₁) * h z₂ := by rw [map_mul, mul_assoc]
      _ = f (rsmulFn x z₁) * h z₂ := by rw [hr]
      _ = f (rsmulFn (rsmulFn x z₁) z₂) := (hr (rsmulFn x z₁) z₂).symm)
    lsmul_rsmul := fun z₁ x z₂ ↦ hf (calc
      f (lsmulFn z₁ (rsmulFn x z₂)) = h z₁ * f (rsmulFn x z₂) := hl z₁ (rsmulFn x z₂)
      _ = (h z₁ * f x) * h z₂ := by rw [hr, mul_assoc]
      _ = f (lsmulFn z₁ x) * h z₂ := by rw [hl]
      _ = f (rsmulFn (lsmulFn z₁ x) z₂) := (hr (lsmulFn z₁ x) z₂).symm)
    lsmul_mul_assoc := fun z x₁ x₂ ↦ hf (calc
      f (lsmulFn z (x₁ * x₂)) = h z * f (x₁ * x₂) := hl z (x₁ * x₂)
      _ = (h z * f x₁) * f x₂ := by rw [map_mul, mul_assoc]
      _ = f (lsmulFn z x₁ * x₂) := by rw [map_mul, hl])
    mul_lsmul_eq_rsmul_mul := fun x₁ z x₂ ↦ hf (calc
      f (x₁ * lsmulFn z x₂) = f x₁ * (h z * f x₂) := by rw [map_mul, hl]
      _ = (f x₁ * h z) * f x₂ := (mul_assoc _ _ _).symm
      _ = f (rsmulFn x₁ z * x₂) := by rw [map_mul, hr])
    mul_rsmul_assoc := fun x₁ x₂ z ↦ hf (calc
      f (rsmulFn (x₁ * x₂) z) = f (x₁ * x₂) * h z := hr (x₁ * x₂) z
      _ = f x₁ * (f x₂ * h z) := by rw [map_mul, mul_assoc]
      _ = f (x₁ * rsmulFn x₂ z) := by rw [map_mul, hr]) }

/-- Defining property of left scalar multiplication in `TwoSidedZRing.ofSplitExact`. -/
@[simp]
theorem TwoSidedZRing.ofSplitExact_lsmul
    (hf : Function.Injective f) (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f)
    (hgh : ∀ z : Z, g (h z) = z) (z : Z) (x : I) :
    f ((TwoSidedZRing.ofSplitExact f g h hf hfg hgh).lsmul z x) = h z * f x :=
  Classical.choose_spec (splitExact_exists_lsmul f g h hfg hgh z x)

/-- Defining property of right scalar multiplication in `TwoSidedZRing.ofSplitExact`. -/
@[simp]
theorem TwoSidedZRing.ofSplitExact_rsmul
    (hf : Function.Injective f) (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f)
    (hgh : ∀ z : Z, g (h z) = z) (x : I) (z : Z) :
    f ((TwoSidedZRing.ofSplitExact f g h hf hfg hgh).rsmul x z) = f x * h z :=
  Classical.choose_spec (splitExact_exists_rsmul f g h hfg hgh x z)

/-- Existence of the `I`-component `r - h (g r)` in a split exact sequence. -/
lemma splitExact_exists_rem
    (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f) (hgh : ∀ z : Z, g (h z) = z) (r : R) :
    ∃ x : I, f x = r - h (g r) :=
  (hfg (r - h (g r))).mp (by rw [map_sub, hgh, sub_self])

/-- The ring isomorphism $Z \ltimes I \simeq R$ associated to a split exact sequence
$0 \to I \xrightarrow{f} R \xrightarrow{g} Z \to 0$ with section $h : Z \to R$, mapping
$(z, x) \mapsto h(z) + f(x)$. -/
noncomputable def splitExactRingEquivSemidirect
    (hf : Function.Injective f) (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f)
    (hgh : ∀ z : Z, g (h z) = z) :
    @RingSemidirectProduct Z I _ _ (TwoSidedZRing.ofSplitExact f g h hf hfg hgh) ≃+* R :=
  let inst : TwoSidedZRing Z I := TwoSidedZRing.ofSplitExact f g h hf hfg hgh
  @RingEquiv.mk (@RingSemidirectProduct Z I _ _ inst) R
    (@RingSemidirectProduct.instMul Z I _ _ inst) _
    (@RingSemidirectProduct.instAdd Z I _ _ inst) _
    { toFun := fun p ↦ h p.fst + f p.snd
      invFun := fun r ↦ ⟨g r, Classical.choose (splitExact_exists_rem f g h hfg hgh r)⟩
      left_inv := fun ⟨z, x⟩ ↦ by
        ext
        · change g (h z + f x) = z
          rw [map_add, hgh, (hfg (f x)).mpr ⟨x, rfl⟩, add_zero]
        · apply hf
          have hspec := Classical.choose_spec (splitExact_exists_rem f g h hfg hgh (h z + f x))
          dsimp only at hspec ⊢
          rw [hspec, map_add, hgh, (hfg (f x)).mpr ⟨x, rfl⟩, add_zero, add_sub_cancel_left]
      right_inv := fun r ↦ by
        dsimp only
        rw [Classical.choose_spec (splitExact_exists_rem f g h hfg hgh r), add_sub_cancel] }
    (fun p q ↦ by
      dsimp only [RingSemidirectProduct.mul_fst, RingSemidirectProduct.mul_snd]
      rw [map_mul, map_add, map_add, map_mul,
        TwoSidedZRing.ofSplitExact_lsmul f g h hf hfg hgh,
        TwoSidedZRing.ofSplitExact_rsmul f g h hf hfg hgh, add_mul, mul_add, mul_add]; abel)
    (fun p q ↦ by
      dsimp only [RingSemidirectProduct.add_fst, RingSemidirectProduct.add_snd]
      rw [map_add, map_add]; abel)

/-- Evaluation of `splitExactRingEquivSemidirect`. -/
@[simp]
theorem splitExactRingEquivSemidirect_apply
    (hf : Function.Injective f) (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f)
    (hgh : ∀ z : Z, g (h z) = z)
    (p : @RingSemidirectProduct Z I _ _ (TwoSidedZRing.ofSplitExact f g h hf hfg hgh)) :
    splitExactRingEquivSemidirect f g h hf hfg hgh p =
      h (@RingSemidirectProduct.fst Z I _ _ (TwoSidedZRing.ofSplitExact f g h hf hfg hgh) p) +
        f (@RingSemidirectProduct.snd Z I _ _ (TwoSidedZRing.ofSplitExact f g h hf hfg hgh) p) :=
  rfl

end SplitExact

/-- When `R` and `Z` are unital rings, `g : R →+* Z` is unital, and `1 ∈ Set.range h`,
`h` preserves `1` and `splitExactRingEquivSemidirect` sends `⟨1, 0⟩` to `1`. -/
theorem splitExactRingEquivSemidirect_map_one
    {I : Type u} {R : Type v} {Z : Type w} [NonUnitalRing I] [Ring R] [Ring Z]
    (f : I →ₙ+* R) (g : R →+* Z) (h : Z →ₙ+* R)
    (hf : Function.Injective f) (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f)
    (hgh : ∀ z : Z, g (h z) = z) (h1 : (1 : R) ∈ Set.range h) :
    h 1 = 1 ∧
      splitExactRingEquivSemidirect f g.toNonUnitalRingHom h hf hfg hgh
        (@RingSemidirectProduct.mk Z I _ _
          (TwoSidedZRing.ofSplitExact f g.toNonUnitalRingHom h hf hfg hgh) 1 0) = 1 := by
  obtain ⟨z₀, hz₀⟩ := h1
  have hz1 : z₀ = 1 := by rw [← hgh z₀, hz₀, map_one]
  rw [hz1] at hz₀
  refine ⟨hz₀, ?_⟩
  change h 1 + f 0 = 1
  rw [hz₀, map_zero, add_zero]

/-! ### Unitality Criterion for Semidirect Products -/

/-- A semidirect product $Z \ltimes I$ of general (possibly nonunital) rings admits a two-sided
multiplicative identity `(oneZ, e)` if and only if `oneZ` is a two-sided multiplicative identity
of `Z`, `e` is an idempotent in `I`, and `oneZ` acts on `I` via `oneZ · x = x - e x` and
`x · oneZ = x - x e`. -/
theorem exists_isOne_ringSemidirectProduct_iff (Z : Type u) (I : Type v)
    [NonUnitalRing Z] [NonUnitalRing I] [TwoSidedZRing Z I] :
    (∃ one : RingSemidirectProduct Z I,
        ∀ p : RingSemidirectProduct Z I, one * p = p ∧ p * one = p) ↔
      ∃ (oneZ : Z) (e : I),
        (∀ z : Z, oneZ * z = z ∧ z * oneZ = z) ∧
        e * e = e ∧
        ∀ x : I, TwoSidedZRing.lsmul oneZ x = x - e * x ∧
          TwoSidedZRing.rsmul x oneZ = x - x * e := by
  constructor
  · rintro ⟨⟨z₀, x₀⟩, hone⟩
    have hz_id : ∀ z : Z, z₀ * z = z ∧ z * z₀ = z := fun z ↦
      ⟨congrArg RingSemidirectProduct.fst (hone ⟨z, 0⟩).1,
       congrArg RingSemidirectProduct.fst (hone ⟨z, 0⟩).2⟩
    have hx₀_rsmul : TwoSidedZRing.rsmul x₀ z₀ = 0 := by
      simpa using congrArg RingSemidirectProduct.snd (hone ⟨z₀, 0⟩).1
    have hl : ∀ x : I, TwoSidedZRing.lsmul z₀ x = x - x₀ * x := fun x ↦ by
      have h := congrArg RingSemidirectProduct.snd (hone ⟨0, x⟩).1
      simp only [RingSemidirectProduct.mul_snd, TwoSidedZRing.rsmul_zero, add_zero] at h
      exact eq_sub_of_add_eq h
    have hr : ∀ x : I, TwoSidedZRing.rsmul x z₀ = x - x * x₀ := fun x ↦ by
      have h := congrArg RingSemidirectProduct.snd (hone ⟨0, x⟩).2
      simp only [RingSemidirectProduct.mul_snd, TwoSidedZRing.zero_lsmul, zero_add] at h
      exact eq_sub_of_add_eq h
    have hidem : x₀ * x₀ = x₀ := by
      have h1 := hx₀_rsmul; rw [hr x₀] at h1; exact (sub_eq_zero.mp h1).symm
    exact ⟨z₀, x₀, hz_id, hidem, fun x ↦ ⟨hl x, hr x⟩⟩
  · rintro ⟨z₀, e, hz_id, hidem, hact⟩
    refine ⟨⟨z₀, e⟩, fun ⟨z, x⟩ ↦ ⟨?_, ?_⟩⟩
    · ext
      · exact (hz_id z).1
      · simp only [RingSemidirectProduct.mul_snd, (hact x).1]
        have hr : TwoSidedZRing.rsmul e z = 0 := by
          rw [← (hz_id z).1, TwoSidedZRing.rsmul_mul, (hact e).2, hidem, sub_self,
            TwoSidedZRing.zero_rsmul]
        rw [hr]; abel
    · ext
      · exact (hz_id z).2
      · simp only [RingSemidirectProduct.mul_snd, (hact x).2]
        have hl : TwoSidedZRing.lsmul z e = 0 := by
          rw [← (hz_id z).2, TwoSidedZRing.mul_lsmul, (hact e).1, hidem, sub_self,
            TwoSidedZRing.lsmul_zero]
        rw [hl]; abel

/-- The unitality condition for $Z \ltimes I$ with identity $(1_Z, e)$:
$e^2 = e$, $1_Z \cdot x = x - e x$, and $x \cdot 1_Z = x - x e$ for all $x \in I$. -/
def IsUnitalSemidirect (Z : Type u) (I : Type v) [Ring Z] [NonUnitalRing I]
    [TwoSidedZRing Z I] (e : I) : Prop :=
  e * e = e ∧
    ∀ x : I, TwoSidedZRing.lsmul (1 : Z) x = x - e * x ∧
      TwoSidedZRing.rsmul x (1 : Z) = x - x * e

/-- Over a unital ring `Z`, `(1, e)` is a two-sided multiplicative identity of $Z \ltimes I$ if
and only if `IsUnitalSemidirect Z I e` holds. -/
theorem isOne_ringSemidirectProduct_iff {Z : Type u} {I : Type v} [Ring Z] [NonUnitalRing I]
    [TwoSidedZRing Z I] (e : I) :
    (∀ p : RingSemidirectProduct Z I,
        (⟨1, e⟩ : RingSemidirectProduct Z I) * p = p ∧
          p * (⟨1, e⟩ : RingSemidirectProduct Z I) = p) ↔
      IsUnitalSemidirect Z I e := by
  constructor
  · intro hone
    obtain ⟨z₀, x₀, _, hidem, hact⟩ :=
      (exists_isOne_ringSemidirectProduct_iff Z I).mp ⟨⟨1, e⟩, hone⟩
    -- Note that the existential witness extracted from ⟨1, e⟩ is definitionally (1, e):
    have heq : (⟨1, e⟩ : RingSemidirectProduct Z I) * ⟨1, 0⟩ = ⟨1, 0⟩ := (hone ⟨1, 0⟩).1
    have hx₀_r : TwoSidedZRing.rsmul e (1 : Z) = 0 := by
      simpa using congrArg RingSemidirectProduct.snd heq
    have hl : ∀ x : I, TwoSidedZRing.lsmul (1 : Z) x = x - e * x := fun x ↦ by
      have h := congrArg RingSemidirectProduct.snd (hone ⟨0, x⟩).1
      simp only [RingSemidirectProduct.mul_snd, TwoSidedZRing.rsmul_zero, add_zero] at h
      exact eq_sub_of_add_eq h
    have hr : ∀ x : I, TwoSidedZRing.rsmul x (1 : Z) = x - x * e := fun x ↦ by
      have h := congrArg RingSemidirectProduct.snd (hone ⟨0, x⟩).2
      simp only [RingSemidirectProduct.mul_snd, TwoSidedZRing.zero_lsmul, zero_add] at h
      exact eq_sub_of_add_eq h
    have he2 : e * e = e := by
      have h1 := hx₀_r; rw [hr e] at h1; exact (sub_eq_zero.mp h1).symm
    exact ⟨he2, fun x ↦ ⟨hl x, hr x⟩⟩
  · rintro ⟨hidem, hact⟩
    intro ⟨z, x⟩
    refine ⟨?_, ?_⟩
    · ext
      · simp
      · simp only [RingSemidirectProduct.mul_snd, (hact x).1]
        have hr : TwoSidedZRing.rsmul e z = 0 := by
          rw [← one_mul z, TwoSidedZRing.rsmul_mul, (hact e).2, hidem, sub_self,
            TwoSidedZRing.zero_rsmul]
        rw [hr]; abel
    · ext
      · simp
      · simp only [RingSemidirectProduct.mul_snd, (hact x).2]
        have hl : TwoSidedZRing.lsmul z e = 0 := by
          rw [← mul_one z, TwoSidedZRing.mul_lsmul, (hact e).1, hidem, sub_self,
            TwoSidedZRing.lsmul_zero]
        rw [hl]; abel

/-- Necessity of the unitality condition: if $Z \ltimes I$ admits a two-sided multiplicative
identity `(z₀, x₀)`, then `z₀ = 1` and `IsUnitalSemidirect Z I x₀`. -/
theorem isUnitalSemidirect_of_isOne {Z : Type u} {I : Type v} [Ring Z] [NonUnitalRing I]
    [TwoSidedZRing Z I] (one : RingSemidirectProduct Z I)
    (hone_left : ∀ p : RingSemidirectProduct Z I, one * p = p)
    (hone_right : ∀ p : RingSemidirectProduct Z I, p * one = p) :
    one.fst = 1 ∧ IsUnitalSemidirect Z I one.snd := by
  rcases one with ⟨z₀, x₀⟩
  have hz₀ : z₀ = 1 := by
    simpa using congrArg RingSemidirectProduct.fst (hone_left ⟨(1 : Z), (0 : I)⟩)
  have hx₀_rsmul : TwoSidedZRing.rsmul x₀ (1 : Z) = 0 := by
    simpa using congrArg RingSemidirectProduct.snd (hone_left ⟨(1 : Z), (0 : I)⟩)
  have hlsmul_act : ∀ x : I, TwoSidedZRing.lsmul (1 : Z) x = x - x₀ * x := fun x ↦ by
    have h := congrArg RingSemidirectProduct.snd (hone_left ⟨(0 : Z), x⟩)
    simp only [RingSemidirectProduct.mul_snd, TwoSidedZRing.rsmul_zero, add_zero, hz₀] at h
    exact eq_sub_of_add_eq h
  have hrsmul_act : ∀ x : I, TwoSidedZRing.rsmul x (1 : Z) = x - x * x₀ := fun x ↦ by
    have h := congrArg RingSemidirectProduct.snd (hone_right ⟨(0 : Z), x⟩)
    simp only [RingSemidirectProduct.mul_snd, TwoSidedZRing.zero_lsmul, zero_add, hz₀] at h
    exact eq_sub_of_add_eq h
  have hidem : x₀ * x₀ = x₀ := by
    have h1 := hx₀_rsmul; rw [hrsmul_act x₀] at h1; exact (sub_eq_zero.mp h1).symm
  exact ⟨hz₀, hidem, fun x ↦ ⟨hlsmul_act x, hrsmul_act x⟩⟩

/-- Necessity of the unitality condition when $Z \ltimes I$ carries a `Ring` structure
extending its canonical `NonUnitalRing` structure. -/
theorem isUnitalSemidirect_of_ring {Z : Type u} {I : Type v} [Ring Z] [NonUnitalRing I]
    [TwoSidedZRing Z I] (Rinst : Ring (RingSemidirectProduct Z I))
    (hcompat : Rinst.toNonUnitalRing = RingSemidirectProduct.instNonUnitalRing) :
    (@One.one _ Rinst.toOne).fst = 1 ∧
      IsUnitalSemidirect Z I (@One.one _ Rinst.toOne).snd := by
  have hmul : ∀ a b : RingSemidirectProduct Z I,
      @Mul.mul _ Rinst.toMul a b = @Mul.mul _ RingSemidirectProduct.instMul a b := fun a b ↦
    congrArg (fun inst : NonUnitalRing (RingSemidirectProduct Z I) ↦ @Mul.mul _ inst.toMul a b)
      hcompat
  refine isUnitalSemidirect_of_isOne (@One.one _ Rinst.toOne) ?_ ?_
  · intro p
    change @Mul.mul _ RingSemidirectProduct.instMul (@One.one _ Rinst.toOne) p = p
    rw [← hmul]; exact @one_mul _ Rinst.toMulOneClass p
  · intro p
    change @Mul.mul _ RingSemidirectProduct.instMul p (@One.one _ Rinst.toOne) = p
    rw [← hmul]; exact @mul_one _ Rinst.toMulOneClass p

/-- Sufficiency of the unitality condition: the semidirect product $Z \ltimes I$ equipped with
a chosen idempotent `e : I` satisfying `IsUnitalSemidirect Z I e` so that `(1_Z, e)` is the
multiplicative identity. -/
def UnitalRingSemidirectProduct (Z : Type u) (I : Type v) [Ring Z] [NonUnitalRing I]
    [TwoSidedZRing Z I] (e : I) (_ : IsUnitalSemidirect Z I e) : Type (max u v) :=
  RingSemidirectProduct Z I

namespace UnitalRingSemidirectProduct

section Mk

variable {Z : Type u} {I : Type v} [Ring Z] [NonUnitalRing I] [TwoSidedZRing Z I]
variable {e : I} {he : IsUnitalSemidirect Z I e}

/-- Constructor for `UnitalRingSemidirectProduct Z I e he` preserving its unital type. -/
def mk (z : Z) (x : I) : UnitalRingSemidirectProduct Z I e he := ⟨z, x⟩

end Mk

section Ring

variable {Z : Type u} {I : Type v} [Ring Z] [NonUnitalRing I] [TwoSidedZRing Z I]
variable {e : I} (he : IsUnitalSemidirect Z I e)

/-- Canonical unital ring structure on `UnitalRingSemidirectProduct Z I e he` with identity
`⟨1, e⟩`, extending `RingSemidirectProduct.instNonUnitalRing` without typeclass diamonds. -/
instance instRing : Ring (UnitalRingSemidirectProduct Z I e he) :=
  { RingSemidirectProduct.instNonUnitalRing with
    one := ⟨1, e⟩
    natCast := fun n ↦ ⟨(n : Z), n • e⟩
    intCast := fun k ↦ ⟨(k : Z), k • e⟩
    one_mul := fun ⟨z, x⟩ ↦ by
      change (⟨1, e⟩ : RingSemidirectProduct Z I) * ⟨z, x⟩ = ⟨z, x⟩
      ext
      · simp
      · simp only [RingSemidirectProduct.mul_snd, (he.2 x).1]
        have hr : TwoSidedZRing.rsmul e z = 0 := by
          rw [← one_mul z, TwoSidedZRing.rsmul_mul, (he.2 e).2, he.1, sub_self,
            TwoSidedZRing.zero_rsmul]
        rw [hr]; abel
    mul_one := fun ⟨z, x⟩ ↦ by
      change (⟨z, x⟩ : RingSemidirectProduct Z I) * ⟨1, e⟩ = ⟨z, x⟩
      ext
      · simp
      · simp only [RingSemidirectProduct.mul_snd, (he.2 x).2]
        have hl : TwoSidedZRing.lsmul z e = 0 := by
          rw [← mul_one z, TwoSidedZRing.mul_lsmul, (he.2 e).1, he.1, sub_self,
            TwoSidedZRing.lsmul_zero]
        rw [hl]; abel
    natCast_zero := by
      change (⟨((0 : ℕ) : Z), 0 • e⟩ : RingSemidirectProduct Z I) = ⟨0, 0⟩; simp
    natCast_succ := fun n ↦ by
      change (⟨((n + 1 : ℕ) : Z), (n + 1) • e⟩ : RingSemidirectProduct Z I) =
        ⟨(n : Z), n • e⟩ + ⟨1, e⟩
      ext <;> simp [add_nsmul]
    intCast_ofNat := fun n ↦ by
      change (⟨((Int.ofNat n : ℤ) : Z), (Int.ofNat n : ℤ) • e⟩ : RingSemidirectProduct Z I) =
        ⟨(n : Z), n • e⟩
      ext <;> simp
    intCast_negSucc := fun n ↦ by
      change (⟨((Int.negSucc n : ℤ) : Z), (Int.negSucc n : ℤ) • e⟩ : RingSemidirectProduct Z I) =
        -⟨((n + 1 : ℕ) : Z), (n + 1) • e⟩
      ext
      · simp [Int.negSucc_eq]
      · simp [negSucc_zsmul] }

@[simp] theorem one_fst : (1 : UnitalRingSemidirectProduct Z I e he).fst = 1 := rfl
@[simp] theorem one_snd : (1 : UnitalRingSemidirectProduct Z I e he).snd = e := rfl

end Ring

section Actions

variable {Z : Type u} {I : Type v} [Ring Z] [NonUnitalRing I] [TwoSidedZRing Z I] {e : I}

/-- The left action of `1_Z` annihilates `e * x`. -/
theorem lsmul_one_mul_self (he : IsUnitalSemidirect Z I e) (x : I) :
    TwoSidedZRing.lsmul (1 : Z) (e * x) = 0 := by
  obtain ⟨he1, he2⟩ := he
  rw [(he2 (e * x)).1, ← mul_assoc, he1, sub_self]

/-- The right action of `1_Z` annihilates `x * e`. -/
theorem rsmul_mul_self_one (he : IsUnitalSemidirect Z I e) (x : I) :
    TwoSidedZRing.rsmul (x * e) (1 : Z) = 0 := by
  obtain ⟨he1, he2⟩ := he
  rw [(he2 (x * e)).2, mul_assoc, he1, sub_self]

/-- The left action of `1_Z` fixes `x - e * x`. -/
theorem lsmul_one_sub_mul_self (he : IsUnitalSemidirect Z I e) (x : I) :
    TwoSidedZRing.lsmul (1 : Z) (x - e * x) = x - e * x := by
  rw [sub_eq_add_neg, TwoSidedZRing.lsmul_add, TwoSidedZRing.lsmul_neg,
    lsmul_one_mul_self he, neg_zero, add_zero, ← sub_eq_add_neg, (he.2 x).1]

/-- The right action of `1_Z` fixes `x - x * e`. -/
theorem rsmul_sub_mul_self_one (he : IsUnitalSemidirect Z I e) (x : I) :
    TwoSidedZRing.rsmul (x - x * e) (1 : Z) = x - x * e := by
  rw [sub_eq_add_neg, TwoSidedZRing.add_rsmul, TwoSidedZRing.neg_rsmul,
    rsmul_mul_self_one he, neg_zero, add_zero, ← sub_eq_add_neg, (he.2 x).2]

end Actions

end UnitalRingSemidirectProduct

/-- When `I` is a unital ring and `φ : Z →+* I` is a unital ring homomorphism, `e = 0`
satisfies `IsUnitalSemidirect Z I 0` for `TwoSidedZRing.ofRingHom φ.toNonUnitalRingHom`. -/
theorem isUnitalSemidirect_zero_ofRingHom {Z : Type u} {I : Type v} [Ring Z] [Ring I]
    (φ : Z →+* I) :
    @IsUnitalSemidirect Z I _ _ (TwoSidedZRing.ofRingHom φ.toNonUnitalRingHom) 0 := by
  refine ⟨zero_mul 0, fun x ↦ ⟨?_, ?_⟩⟩
  · change φ 1 * x = x - 0 * x; simp
  · change x * φ 1 = x - x * 0; simp

/-- Trivial two-sided $Z$-ring structure on `I` in which every scalar acts as zero. -/
@[instance_reducible]
def TwoSidedZRing.zeroAction (Z : Type u) (I : Type v) [NonUnitalRing Z] [NonUnitalRing I] :
    TwoSidedZRing Z I where
  lsmul _ _ := 0
  rsmul _ _ := 0
  add_lsmul _ _ _ := (add_zero 0).symm
  lsmul_add _ _ _ := (add_zero 0).symm
  mul_lsmul _ _ _ := rfl
  rsmul_add _ _ _ := (add_zero 0).symm
  add_rsmul _ _ _ := (add_zero 0).symm
  rsmul_mul _ _ _ := rfl
  lsmul_rsmul _ _ _ := rfl
  lsmul_mul_assoc _ _ _ := (zero_mul _).symm
  mul_lsmul_eq_rsmul_mul _ _ _ := by simp
  mul_rsmul_assoc _ _ _ := (mul_zero _).symm

section ZeroAction

/-- Local `TwoSidedZRing` instance for the trivial zero action. -/
local instance instTwoSidedZRingZeroAction (Z : Type u) (I : Type v)
    [NonUnitalRing Z] [NonUnitalRing I] : TwoSidedZRing Z I :=
  TwoSidedZRing.zeroAction Z I

/-- For unital rings `Z` and `I` with the zero action `TwoSidedZRing.zeroAction Z I`, the identity
`1 : I` satisfies `IsUnitalSemidirect Z I 1`, recovering the direct product $Z \times I$. -/
theorem isUnitalSemidirect_one_zeroAction (Z : Type u) (I : Type v) [Ring Z] [Ring I] :
    IsUnitalSemidirect Z I 1 :=
  ⟨one_mul 1, fun x ↦ ⟨by change (0 : I) = x - 1 * x; simp,
    by change (0 : I) = x - x * 1; simp⟩⟩

/-- Unital ring isomorphism between the zero-action semidirect product (with idempotent `e = 1`)
and the direct product $Z \times I$. -/
def unitalSemidirectZeroActionEquivProd (Z : Type u) (I : Type v) [Ring Z] [Ring I] :
    UnitalRingSemidirectProduct Z I 1 (isUnitalSemidirect_one_zeroAction Z I) ≃+* Z × I where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_mul' p q := Prod.ext rfl (by
    change (0 : I) + 0 + p.snd * q.snd = p.snd * q.snd; simp)
  map_add' _ _ := rfl

end ZeroAction

/-- Given a split exact sequence $0 \to I \xrightarrow{f} R \xrightarrow{g} Z \to 0$ where `R` and
`Z` are unital rings and `g : R →+* Z` is unital (without assuming `h : Z →ₙ+* R` is unital),
there exists an idempotent `e : I` satisfying `IsUnitalSemidirect Z I e` such that
$(z, x) \mapsto h(z) + f(x)$ is a unital ring isomorphism $Z \ltimes I \simeq+* R$ sending
`1 = (1, e)` to `1 : R`. -/
theorem splitExactUnitalRingEquivSemidirect
    {I : Type u} {R : Type v} {Z : Type w} [NonUnitalRing I] [Ring R] [Ring Z]
    (f : I →ₙ+* R) (g : R →+* Z) (h : Z →ₙ+* R)
    (hf : Function.Injective f) (hfg : ∀ r : R, g r = 0 ↔ r ∈ Set.range f)
    (hgh : ∀ z : Z, g (h z) = z) :
    let inst : TwoSidedZRing Z I := TwoSidedZRing.ofSplitExact f g.toNonUnitalRingHom h hf hfg hgh
    ∃ (e : I) (he : @IsUnitalSemidirect Z I _ _ inst e),
      ∃ φ : @RingEquiv (@UnitalRingSemidirectProduct Z I _ _ inst e he) R
          (@UnitalRingSemidirectProduct.instRing Z I _ _ inst e he).toMul _
          (@UnitalRingSemidirectProduct.instRing Z I _ _ inst e he).toAdd _,
        (∀ z x, φ ⟨z, x⟩ = h z + f x) ∧
          φ (@One.one (@UnitalRingSemidirectProduct Z I _ _ inst e he)
            (@UnitalRingSemidirectProduct.instRing Z I _ _ inst e he).toOne) = 1 := by
  let inst : TwoSidedZRing Z I := TwoSidedZRing.ofSplitExact f g.toNonUnitalRingHom h hf hfg hgh
  let φ₀ : @RingSemidirectProduct Z I _ _ inst ≃+* R :=
    splitExactRingEquivSemidirect f g.toNonUnitalRingHom h hf hfg hgh
  let one₀ : @RingSemidirectProduct Z I _ _ inst := φ₀.symm 1
  have hone_l : ∀ p : @RingSemidirectProduct Z I _ _ inst, one₀ * p = p := fun p ↦
    φ₀.injective (by rw [map_mul, φ₀.apply_symm_apply, one_mul])
  have hone_r : ∀ p : @RingSemidirectProduct Z I _ _ inst, p * one₀ = p := fun p ↦
    φ₀.injective (by rw [map_mul, φ₀.apply_symm_apply, mul_one])
  obtain ⟨h1fst, he⟩ := @isUnitalSemidirect_of_isOne Z I _ _ inst one₀ hone_l hone_r
  let φ : @RingEquiv (@UnitalRingSemidirectProduct Z I _ _ inst one₀.snd he) R
      (@UnitalRingSemidirectProduct.instRing Z I _ _ inst one₀.snd he).toMul _
      (@UnitalRingSemidirectProduct.instRing Z I _ _ inst one₀.snd he).toAdd _ :=
    @RingEquiv.mk (@UnitalRingSemidirectProduct Z I _ _ inst one₀.snd he) R
      (@UnitalRingSemidirectProduct.instRing Z I _ _ inst one₀.snd he).toMul _
      (@UnitalRingSemidirectProduct.instRing Z I _ _ inst one₀.snd he).toAdd _
      φ₀.toEquiv φ₀.map_mul' φ₀.map_add'
  refine ⟨one₀.snd, he, φ, fun _ _ ↦ rfl, ?_⟩
  change φ₀ ⟨1, one₀.snd⟩ = 1
  have hone_eq : (⟨(1 : Z), one₀.snd⟩ : @RingSemidirectProduct Z I _ _ inst) = one₀ :=
    @RingSemidirectProduct.ext Z I _ _ inst ⟨1, one₀.snd⟩ one₀ h1fst.symm rfl
  rw [hone_eq]
  exact φ₀.apply_symm_apply 1

/-- Natural two-sided $\mathbb{Z}_m$-ring structure on a nonunital ring `R` with
$m = \mathrm{char}\,R$. -/
@[instance_reducible]
noncomputable def TwoSidedZRing.ofUnitizeChar (R : Type u) [NonUnitalRing R] :
    TwoSidedZRing (ZMod (nonUnitalRingChar R)) R where
  lsmul c x := c • x
  rsmul x c := c • x
  add_lsmul c₁ c₂ x := add_smul c₁ c₂ x
  lsmul_add c x₁ x₂ := smul_add c x₁ x₂
  mul_lsmul c₁ c₂ x := mul_smul c₁ c₂ x
  rsmul_add x c₁ c₂ := add_smul c₁ c₂ x
  add_rsmul x₁ x₂ c := smul_add c x₁ x₂
  rsmul_mul x c₁ c₂ := by rw [mul_comm c₁ c₂, mul_smul]
  lsmul_rsmul c₁ x c₂ := smul_comm c₁ c₂ x
  lsmul_mul_assoc c x₁ x₂ := (smul_mul_assoc c x₁ x₂).symm
  mul_lsmul_eq_rsmul_mul x₁ c x₂ := by rw [mul_smul_comm, smul_mul_assoc]
  mul_rsmul_assoc x₁ x₂ c := (mul_smul_comm c x₁ x₂).symm

section UnitizeSemidirect

/-- Local `TwoSidedZRing` instance for the natural $\mathbb{Z}_m$-action on `R`. -/
noncomputable local instance instTwoSidedZRingOfUnitizeChar (R : Type u) [NonUnitalRing R] :
    TwoSidedZRing (ZMod (nonUnitalRingChar R)) R :=
  TwoSidedZRing.ofUnitizeChar R

/-- `0 : R` satisfies `IsUnitalSemidirect` for `TwoSidedZRing.ofUnitizeChar R`. -/
theorem isUnitalSemidirect_zero_ofUnitizeChar (R : Type u) [NonUnitalRing R] :
    IsUnitalSemidirect (ZMod (nonUnitalRingChar R)) R 0 :=
  ⟨zero_mul 0, fun x ↦ ⟨by change (1 : ZMod (nonUnitalRingChar R)) • x = x - 0 * x; simp,
    by change (1 : ZMod (nonUnitalRingChar R)) • x = x - x * 0; simp⟩⟩

/-- Canonical unital ring isomorphism identifying the minimal unitization $R^1$ with the unital
semidirect product $\mathbb{Z}_m \ltimes R$ ($m = \mathrm{char}\,R$). -/
noncomputable def unitizeRingEquivSemidirect (R : Type u) [NonUnitalRing R] :
    unitizeRing R ≃+*
      UnitalRingSemidirectProduct (ZMod (nonUnitalRingChar R)) R 0
        (isUnitalSemidirect_zero_ofUnitizeChar R) where
  toFun u := ⟨u.fst, u.snd⟩
  invFun p := Unitization.mk (p.fst, p.snd)
  left_inv u := by ext <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_mul' u v := by
    apply RingSemidirectProduct.ext
    · exact Unitization.fst_mul u v
    · exact Unitization.snd_mul u v
  map_add' u v := by
    apply RingSemidirectProduct.ext
    · exact Unitization.fst_add u v
    · exact Unitization.snd_add u v

end UnitizeSemidirect

/-! ### The Ring $\mathbb{Z}[1/m]$ -/

section LocalizationAwayInt

/-- Every positive integer `d` divides the `d`-th power of its radical `∏ p ∈ d.primeFactors, p`. -/
lemma dvd_prod_primeFactors_pow {d : ℕ} (hd : d ≠ 0) :
    d ∣ (∏ p ∈ d.primeFactors, p) ^ d := by
  let rad : ℕ := ∏ p ∈ d.primeFactors, p
  have hrad_ne : rad ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← Nat.factorization_le_iff_dvd hd (pow_ne_zero d hrad_ne)]
  intro p
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ d.primeFactors
  · have hpos : 1 ≤ rad.factorization p :=
      ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hrad_ne).mp
        (Finset.dvd_prod_of_mem _ hp)
    exact le_trans (Nat.le_of_lt (Nat.factorization_lt p hd))
      (by simpa using Nat.mul_le_mul_left d hpos)
  · have hzero : d.factorization p = 0 := by
      by_cases hp_prime : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
          hp (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hd⟩)
      · exact Nat.factorization_eq_zero_of_not_prime d hp_prime
    rw [hzero]; exact Nat.zero_le _

/-- Any positive integer whose prime factors divide `m` becomes a unit in `Localization.Away m`. -/
lemma cast_nat_isUnit_of_primeFactors_subset {m d : ℕ} (hm : 1 ≤ m) (hd : d ≠ 0)
    (hsub : d.primeFactors ⊆ m.primeFactors) :
    IsUnit (algebraMap ℤ (Localization.Away (m : ℤ)) (d : ℤ)) := by
  have hprod_dvd : (∏ p ∈ d.primeFactors, p) ∣ m :=
    (Nat.prod_primeFactors_dvd_iff (Nat.ne_of_gt hm)).mpr hsub
  have hz_dvd : ((d : ℤ)) ∣ (m : ℤ) ^ d := by
    exact_mod_cast dvd_trans (dvd_prod_primeFactors_pow hd) (pow_dvd_pow_of_dvd hprod_dvd d)
  have hm_unit : IsUnit (algebraMap ℤ (Localization.Away (m : ℤ)) ((m : ℤ) ^ d)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (m : ℤ)) (m : ℤ)).pow d
  exact isUnit_of_dvd_unit (map_dvd (algebraMap ℤ (Localization.Away (m : ℤ))) hz_dvd) hm_unit

/-- The canonical squarefree unit-fraction representative $1 / \prod_{p \in T} p$ in
$\mathbb{Z}[1/m]$ for a subset `T ⊆ m.primeFactors`. -/
noncomputable def squarefreeRecip {m : ℕ} (hm : 1 ≤ m)
    (T : { S : Finset ℕ // S ⊆ m.primeFactors }) : Localization.Away (m : ℤ) :=
  let d : ℕ := ∏ p ∈ T.1, p
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    (Nat.prime_of_mem_primeFactors (T.2 hp)).ne_zero
  have hT_eq : d.primeFactors = T.1 :=
    Nat.primeFactors_prod fun _ hp ↦ Nat.prime_of_mem_primeFactors (T.2 hp)
  (cast_nat_isUnit_of_primeFactors_subset hm hd0 (hT_eq ▸ T.2)).unit⁻¹.val

/-- Product of `∏ p ∈ T.1, p` and `squarefreeRecip hm T` is `1`. -/
lemma squarefreeRecip_mul_denom {m : ℕ} (hm : 1 ≤ m)
    (T : { S : Finset ℕ // S ⊆ m.primeFactors }) :
    algebraMap ℤ (Localization.Away (m : ℤ)) ((∏ p ∈ T.1, p : ℕ) : ℤ) *
      squarefreeRecip hm T = 1 :=
  IsUnit.mul_val_inv _

/-- Injectivity of `algebraMap ℤ (Localization.Away (m : ℤ))` for `1 ≤ m`. -/
lemma intCast_localizationAway_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (algebraMap ℤ (Localization.Away (m : ℤ))) := by
  intro a b hab
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq
    (S := Localization.Away (m : ℤ)) (x := (m : ℤ)) hab
  exact mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))) hk

/-- Every reduced fraction `n / D` in $\mathbb{Z}[1/m]$ generates the same unital subring as
$1 / \prod_{p \mid D} p$. -/
lemma subring_closure_eq_squarefreeRecip_of_coprime {m : ℕ} (hm : 1 ≤ m)
    {a : Localization.Away (m : ℤ)} {n : ℤ} {D : ℕ} (hD0 : 0 < D)
    (hDsub : D.primeFactors ⊆ m.primeFactors) (hcop : IsCoprime n (D : ℤ))
    (ha : algebraMap ℤ (Localization.Away (m : ℤ)) (D : ℤ) * a =
      algebraMap ℤ (Localization.Away (m : ℤ)) n) :
    Subring.closure ({a} : Set (Localization.Away (m : ℤ))) =
      Subring.closure ({squarefreeRecip hm ⟨D.primeFactors, hDsub⟩} :
        Set (Localization.Away (m : ℤ))) := by
  let Z := Localization.Away (m : ℤ)
  let φ := algebraMap ℤ Z
  let T : { S : Finset ℕ // S ⊆ m.primeFactors } := ⟨D.primeFactors, hDsub⟩
  let d : ℕ := ∏ p ∈ D.primeFactors, p
  apply le_antisymm
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    obtain ⟨C, hC⟩ := dvd_prod_primeFactors_pow (Nat.ne_of_gt hD0)
    have ha_eq : a = φ (n * (C : ℤ)) * squarefreeRecip hm T ^ D := by
      have hdq : φ (d : ℤ) * squarefreeRecip hm T = 1 := squarefreeRecip_mul_denom hm T
      calc
        a = a * (φ (d : ℤ) * squarefreeRecip hm T) ^ D := by rw [hdq, one_pow, mul_one]
        _ = (φ ((d ^ D : ℕ) : ℤ) * a) * squarefreeRecip hm T ^ D := by
          rw [mul_pow, Nat.cast_pow, map_pow]; ring
        _ = (φ (C : ℤ) * (φ (D : ℤ) * a)) * squarefreeRecip hm T ^ D := by
          rw [show d ^ D = D * C from hC, Nat.cast_mul, map_mul]; ring
        _ = φ (n * (C : ℤ)) * squarefreeRecip hm T ^ D := by rw [ha, map_mul]; ring
    rw [ha_eq]
    dsimp only [φ]
    rw [eq_intCast]
    exact mul_mem (intCast_mem (Subring.closure ({squarefreeRecip hm T} : Set Z)) _)
      (pow_mem (Subring.subset_closure rfl) D)
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    obtain ⟨E, hE⟩ := D.prod_primeFactors_dvd
    obtain ⟨u, v, huv⟩ := hcop
    have hqd : squarefreeRecip hm T * φ (d : ℤ) = 1 := by
      rw [mul_comm]; exact squarefreeRecip_mul_denom hm T
    have hDcast : φ (D : ℤ) = φ (d : ℤ) * φ (E : ℤ) := by rw [hE, Nat.cast_mul, map_mul]
    have hEa : φ (E : ℤ) * a = squarefreeRecip hm T * φ n := by
      calc φ (E : ℤ) * a = (squarefreeRecip hm T * φ (d : ℤ)) * (φ (E : ℤ) * a) := by
            rw [hqd, one_mul]
        _ = squarefreeRecip hm T * (φ (D : ℤ) * a) := by rw [hDcast]; ring
        _ = squarefreeRecip hm T * φ n := by rw [ha]
    have hq_eq : squarefreeRecip hm T = φ (E : ℤ) * (φ u * a + φ v) := by
      calc
        squarefreeRecip hm T = squarefreeRecip hm T * φ (u * n + v * (D : ℤ)) := by
          rw [huv, map_one, mul_one]
        _ = φ u * (squarefreeRecip hm T * φ n) +
              (squarefreeRecip hm T * φ (d : ℤ)) * (φ (E : ℤ) * φ v) := by
          rw [map_add, map_mul, map_mul, hDcast]; ring
        _ = φ (E : ℤ) * (φ u * a + φ v) := by rw [← hEa, hqd, one_mul]; ring
    have hint_mem (k : ℤ) : φ k ∈ Subring.closure ({a} : Set Z) := by
      dsimp only [φ]; rw [eq_intCast]; exact intCast_mem _ k
    rw [hq_eq]
    exact mul_mem (hint_mem _)
      (add_mem (mul_mem (hint_mem _) (Subring.subset_closure rfl)) (hint_mem _))

/-- Every element of $\mathbb{Z}[1/m]$ has a lowest-terms representation $n / D$ with
$D > 0$, $\mathrm{primeFactors}(D) \subseteq \mathrm{primeFactors}(m)$, and $\gcd(n, D) = 1$. -/
lemma exists_coprime_rep_localizationAway_int {m : ℕ} (hm : 1 ≤ m)
    (a : Localization.Away (m : ℤ)) :
    ∃ (n : ℤ) (D : ℕ), 0 < D ∧ D.primeFactors ⊆ m.primeFactors ∧ IsCoprime n (D : ℤ) ∧
      algebraMap ℤ (Localization.Away (m : ℤ)) (D : ℤ) * a =
        algebraMap ℤ (Localization.Away (m : ℤ)) n := by
  let Z := Localization.Away (m : ℤ)
  let φ := algebraMap ℤ Z
  obtain ⟨k₀, n₀, hk₀⟩ := IsLocalization.Away.surj (S := Z) (m : ℤ) a
  have hmk_pos : 0 < m ^ k₀ := Nat.pow_pos hm
  let g : ℕ := Int.gcd n₀ (m ^ k₀)
  have hg_dvd_mk : g ∣ m ^ k₀ :=
    Int.ofNat_dvd.mp (by simpa [g] using Int.gcd_dvd_right n₀ ((m ^ k₀ : ℕ) : ℤ))
  refine ⟨n₀ / (g : ℤ), m ^ k₀ / g,
    Nat.div_pos (Nat.le_of_dvd hmk_pos hg_dvd_mk) (Nat.pos_of_dvd_of_pos hg_dvd_mk hmk_pos),
    ?_, TauCeti.Int.isCoprime_div_gcd_div_gcd (Nat.ne_of_gt hmk_pos) n₀, ?_⟩
  · intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr
      ⟨hp_prime, hp_prime.dvd_of_dvd_pow
        (dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.div_dvd_of_dvd hg_dvd_mk)),
        Nat.ne_of_gt hm⟩
  · have hg_unit : IsUnit (φ (g : ℤ)) := isUnit_of_dvd_unit
      (map_dvd φ (by exact_mod_cast hg_dvd_mk : ((g : ℤ)) ∣ (m : ℤ) ^ k₀))
      (by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (S := Z) (m : ℤ)).pow k₀)
    apply hg_unit.mul_left_cancel
    calc
      φ (g : ℤ) * (φ ((m ^ k₀ / g : ℕ) : ℤ) * a) =
          (φ (g : ℤ) * φ ((m ^ k₀ / g : ℕ) : ℤ)) * a := by ring
      _ = a * φ (m : ℤ) ^ k₀ := by
        rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hg_dvd_mk,
          Nat.cast_pow, map_pow, mul_comm]
      _ = φ (g : ℤ) * φ (n₀ / (g : ℤ)) := by
        rw [hk₀, ← map_mul,
          Int.mul_ediv_cancel' (by simpa [g] using Int.gcd_dvd_left n₀ ((m ^ k₀ : ℕ) : ℤ))]

private lemma subset_of_squarefreeRecip_closure_le {m : ℕ} (hm : 1 ≤ m)
    {T₁ T₂ : { S : Finset ℕ // S ⊆ m.primeFactors }}
    (h : Subring.closure ({squarefreeRecip hm T₁} : Set (Localization.Away (m : ℤ))) ≤
      Subring.closure ({squarefreeRecip hm T₂} : Set (Localization.Away (m : ℤ)))) :
    T₁.1 ⊆ T₂.1 := by
  let Z := Localization.Away (m : ℤ)
  let φ := algebraMap ℤ Z
  let d₁ : ℕ := ∏ p ∈ T₁.1, p
  let d₂ : ℕ := ∏ p ∈ T₂.1, p
  let U : Subring Z :=
    { carrier := { y : Z | ∃ (c : ℤ) (N : ℕ), φ (d₂ : ℤ) ^ N * y = φ c }
      mul_mem' := fun {a b} ⟨c₁, N₁, h₁⟩ ⟨c₂, N₂, h₂⟩ ↦ ⟨c₁ * c₂, N₁ + N₂, by
        calc φ (d₂ : ℤ) ^ (N₁ + N₂) * (a * b) =
              (φ (d₂ : ℤ) ^ N₁ * a) * (φ (d₂ : ℤ) ^ N₂ * b) := by rw [pow_add]; ring
          _ = φ (c₁ * c₂) := by rw [h₁, h₂, map_mul]⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := fun {a b} ⟨c₁, N₁, h₁⟩ ⟨c₂, N₂, h₂⟩ ↦
        ⟨((d₂ : ℤ) ^ N₂) * c₁ + ((d₂ : ℤ) ^ N₁) * c₂, N₁ + N₂, by
          calc φ (d₂ : ℤ) ^ (N₁ + N₂) * (a + b) =
                φ (d₂ : ℤ) ^ N₂ * (φ (d₂ : ℤ) ^ N₁ * a) +
                  φ (d₂ : ℤ) ^ N₁ * (φ (d₂ : ℤ) ^ N₂ * b) := by rw [pow_add]; ring
            _ = φ (((d₂ : ℤ) ^ N₂) * c₁ + ((d₂ : ℤ) ^ N₁) * c₂) := by
              rw [h₁, h₂, map_add, map_mul, map_mul, map_pow, map_pow]⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := fun ⟨c, N, h₁⟩ ↦ ⟨-c, N, by rw [mul_neg, h₁, map_neg]⟩ }
  have hmem2 : squarefreeRecip hm T₁ ∈
      Subring.closure ({squarefreeRecip hm T₂} : Set Z) :=
    h (Subring.subset_closure rfl)
  have hsubU : Subring.closure ({squarefreeRecip hm T₂} : Set Z) ≤ U :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr
      ⟨1, 1, by simpa [d₂] using squarefreeRecip_mul_denom hm T₂⟩)
  have hmemU : squarefreeRecip hm T₁ ∈ U := hsubU hmem2
  rcases hmemU with ⟨c, N, hcN⟩
  have hint_eq : ((d₂ ^ N : ℕ) : ℤ) = c * (d₁ : ℤ) :=
    intCast_localizationAway_injective hm (by
      calc φ ((d₂ ^ N : ℕ) : ℤ) = φ (d₂ : ℤ) ^ N * (squarefreeRecip hm T₁ * φ (d₁ : ℤ)) := by
            rw [Nat.cast_pow, map_pow, mul_comm (squarefreeRecip hm T₁),
              squarefreeRecip_mul_denom hm T₁, mul_one]
        _ = φ (c * (d₁ : ℤ)) := by rw [← mul_assoc, hcN, map_mul])
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (T₁.2 hp)
  have hp_dvd_d2N : p ∣ d₂ ^ N := Int.ofNat_dvd.mp (hint_eq ▸ dvd_mul_of_dvd_right
    (Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem _ hp)) c)
  obtain ⟨r, hrT₂, hpr⟩ :=
    (hp_prime.prime.dvd_finsetProd_iff _).mp (hp_prime.dvd_of_dvd_pow hp_dvd_d2N)
  rwa [← ((Nat.prime_of_mem_primeFactors (T₂.2 hrT₂)).dvd_iff_eq hp_prime.ne_one).mp hpr]

/-- Bijection between subsets of `m.primeFactors` and vertices of $\Lambda^1(\mathbb{Z}[1/m])$. -/
noncomputable def unitalVertexEquivPowerset {m : ℕ} (hm : 1 ≤ m) :
    { S : Finset ℕ // S ⊆ m.primeFactors } ≃
      UnitalCompressedCommutingVertex (Localization.Away (m : ℤ)) :=
  Equiv.ofBijective
    (fun T ↦ UnitalCompressedCommutingVertex.mk (squarefreeRecip hm T))
    ⟨fun _ _ h ↦ by
      rw [UnitalCompressedCommutingVertex.mk_eq_iff] at h
      exact Subtype.ext (Finset.Subset.antisymm
        (subset_of_squarefreeRecip_closure_le hm (le_of_eq h))
        (subset_of_squarefreeRecip_closure_le hm (le_of_eq h.symm))),
     fun v ↦ v.inductionOn fun a ↦ by
      obtain ⟨n, D, hD0, hDsub, hcop, ha⟩ := exists_coprime_rep_localizationAway_int hm a
      exact ⟨⟨D.primeFactors, hDsub⟩, by
        rw [UnitalCompressedCommutingVertex.mk_eq_iff]
        exact (subring_closure_eq_squarefreeRecip_of_coprime hm hD0 hDsub hcop ha).symm⟩⟩

/-- For any positive integer `m`, the unital compressed commuting graph
$\Lambda^1(\mathbb{Z}[1/m])$ is isomorphic to the complete looped graph $K^\circ_{2^s}$,
where $s$ is the number of prime divisors of `m`. -/
noncomputable def unitalCompressedCommutingGraph_localizationAway_int {m : ℕ} (hm : 1 ≤ m) :
    unitalCompressedCommutingGraph (Localization.Away (m : ℤ)) ≃ₗᵍ
      LoopGraph.completeLooped (Fin (2 ^ m.primeFactors.card)) :=
  { toEquiv := (unitalVertexEquivPowerset hm).symm.trans
      ((Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm).trans
        (Fintype.equivFinOfCardEq ((Fintype.card_coe m.primeFactors.powerset).trans
          (Finset.card_powerset m.primeFactors))))
    map_rel_iff' := fun {u v} ↦ u.inductionOn fun _ ↦ v.inductionOn fun _ ↦ by
      simp [Commute.all] }

/-- For any positive integer `m`, the number of vertices of $\Lambda^1(\mathbb{Z}[1/m])$ is $2^s$,
where $s$ is the number of prime divisors of `m`. -/
theorem natCard_unitalCompressedCommutingGraph_localizationAway_int {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (UnitalCompressedCommutingVertex (Localization.Away (m : ℤ))) =
      2 ^ m.primeFactors.card := by
  rw [Nat.card_congr (unitalCompressedCommutingGraph_localizationAway_int hm).toEquiv, Nat.card_fin]

/-- For any positive integer `m`, the nonunital compressed commuting graph
$\Lambda(\mathbb{Z}[1/m])$ is isomorphic to $K^\circ_{\aleph_0}$. -/
noncomputable def compressedCommutingGraph_localizationAway_int {m : ℕ} (hm : 1 ≤ m) :
    compressedCommutingGraph (Localization.Away (m : ℤ)) ≃ₗᵍ LoopGraph.completeLooped ℕ := by
  let Z := Localization.Away (m : ℤ)
  have hZ_count : Countable Z :=
    Function.Surjective.countable (f := fun p : ℤ × ℕ ↦
      algebraMap ℤ Z p.1 * (IsLocalization.Away.invSelf (S := Z) (m : ℤ)) ^ p.2) fun z ↦ by
      obtain ⟨k, a, hk⟩ := IsLocalization.Away.surj (S := Z) (m : ℤ) z
      refine ⟨(a, k), ?_⟩
      dsimp only; rw [← hk, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  have hV_count : Countable (CompressedCommutingVertex Z) :=
    Function.Surjective.countable Quotient.mk_surjective
  have hInt_inf : Infinite (CompressedCommutingVertex ℤ) := by
    refine Infinite.of_injective
      (fun k : ℕ ↦ CompressedCommutingVertex.mk ((2 : ℤ) ^ (k + 1))) fun k₁ k₂ h ↦ ?_
    rw [CompressedCommutingVertex.mk_eq_iff] at h
    have hdvd (a b : ℕ)
        (hab : NonUnitalSubring.closure ({(2 : ℤ) ^ (a + 1)} : Set ℤ) =
          NonUnitalSubring.closure ({(2 : ℤ) ^ (b + 1)} : Set ℤ)) :
        2 ^ (b + 1) ∣ 2 ^ (a + 1) := by
      let S : NonUnitalSubring ℤ :=
        { carrier := { x : ℤ | (2 : ℤ) ^ (b + 1) ∣ x }
          mul_mem' := fun hx _ ↦ dvd_mul_of_dvd_left hx _
          add_mem' := fun hx hy ↦ dvd_add hx hy
          zero_mem' := dvd_zero _
          neg_mem' := fun hx ↦ dvd_neg.mpr hx }
      have hmem : (2 : ℤ) ^ (a + 1) ∈ S :=
        (NonUnitalSubring.closure_le.mpr
          (Set.singleton_subset_iff.mpr (show (2 : ℤ) ^ (b + 1) ∈ S from dvd_rfl)))
          (hab ▸ NonUnitalSubring.subset_closure rfl)
      have hdvd_int : (2 : ℤ) ^ (b + 1) ∣ (2 : ℤ) ^ (a + 1) := hmem
      exact_mod_cast hdvd_int
    have hle1 := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp (hdvd k₁ k₂ h)
    have hle2 := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp (hdvd k₂ k₁ h.symm)
    omega
  have hV_inf : Infinite (CompressedCommutingVertex Z) :=
    Infinite.of_injective _ (compressedCommutingGraphMap_isEmbedding
      (f := (algebraMap ℤ Z).toNonUnitalRingHom) (intCast_localizationAway_injective hm)).1
  let hDen := @Denumerable.ofEncodableOfInfinite _ (Encodable.ofCountable _) hV_inf
  exact
    { toEquiv := @Denumerable.eqv _ hDen
      map_rel_iff' := fun {u v} ↦ u.inductionOn fun _ ↦ v.inductionOn fun _ ↦ by
        simp [Commute.all] }

end LocalizationAwayInt

/-! ### Direct Product Example $\mathbb{Z} \times \mathbb{Z}$ -/

/-- The unital compressed commuting graph of $\mathbb{Z}$ is $K^\circ_1$. -/
noncomputable def unitalCompressedCommutingGraph_int :
    unitalCompressedCommutingGraph ℤ ≃ₗᵍ LoopGraph.completeLooped (Fin 1) := by
  have hunique : ∀ v : UnitalCompressedCommutingVertex ℤ,
      v = UnitalCompressedCommutingVertex.mk 0 := fun v ↦ v.inductionOn fun a ↦ by
    rw [UnitalCompressedCommutingVertex.mk_eq_iff]
    have htop (x : ℤ) : Subring.closure ({x} : Set ℤ) = ⊤ :=
      eq_top_iff.mpr fun n _ ↦ intCast_mem _ n
    rw [htop a, htop 0]
  exact
    { toEquiv :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ UnitalCompressedCommutingVertex.mk 0
          left_inv := fun v ↦ (hunique v).symm
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      map_rel_iff' := fun {u v} ↦ u.inductionOn fun _ ↦ v.inductionOn fun _ ↦ by
        simp [Commute.all] }

/-- The unital compressed commuting graph $\Lambda^1(\mathbb{Z} \times \mathbb{Z})$ has infinitely
many vertices, even though $\Lambda^1(\mathbb{Z}) \simeq K^\circ_1$ is finite. -/
theorem infinite_unitalCompressedCommutingGraph_int_prod_int :
    Infinite (UnitalCompressedCommutingVertex (ℤ × ℤ)) := by
  refine Infinite.of_injective
    (fun k : ℕ ↦ UnitalCompressedCommutingVertex.mk (((2 : ℤ) ^ (k + 1), (0 : ℤ)) : ℤ × ℤ))
    fun k₁ k₂ h ↦ ?_
  rw [UnitalCompressedCommutingVertex.mk_eq_iff] at h
  have hdvd (a b : ℕ)
      (hab : Subring.closure ({(((2 : ℤ) ^ (a + 1), (0 : ℤ)) : ℤ × ℤ)} : Set (ℤ × ℤ)) =
        Subring.closure ({(((2 : ℤ) ^ (b + 1), (0 : ℤ)) : ℤ × ℤ)} : Set (ℤ × ℤ))) :
      2 ^ (b + 1) ∣ 2 ^ (a + 1) := by
    let S : Subring (ℤ × ℤ) :=
      { carrier := { x : ℤ × ℤ | (2 : ℤ) ^ (b + 1) ∣ x.1 - x.2 }
        mul_mem' := fun {p q} h₁ h₂ ↦ by
          change (2 : ℤ) ^ (b + 1) ∣ p.1 * q.1 - p.2 * q.2
          rw [show p.1 * q.1 - p.2 * q.2 = (p.1 - p.2) * q.1 + p.2 * (q.1 - q.2) by ring]
          exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
        one_mem' := by simp
        add_mem' := fun {p q} h₁ h₂ ↦ by
          change (2 : ℤ) ^ (b + 1) ∣ (p.1 + q.1) - (p.2 + q.2)
          rw [show (p.1 + q.1) - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2) by ring]
          exact dvd_add h₁ h₂
        zero_mem' := by simp
        neg_mem' := fun {p} h₁ ↦ by
          change (2 : ℤ) ^ (b + 1) ∣ (-p.1) - (-p.2)
          rw [show (-p.1) - (-p.2) = -(p.1 - p.2) by ring]; exact dvd_neg.mpr h₁ }
    have hmemS : ((2 : ℤ) ^ (a + 1), (0 : ℤ)) ∈ S :=
      Subring.closure_le.mpr
        (Set.singleton_subset_iff.mpr (show ((2 : ℤ) ^ (b + 1), (0 : ℤ)) ∈ S by simp [S]))
        (hab ▸ Subring.subset_closure rfl)
    have hsub : (2 : ℤ) ^ (b + 1) ∣ (2 : ℤ) ^ (a + 1) - 0 := hmemS
    rw [sub_zero] at hsub
    exact_mod_cast hsub
  have hk2 : k₂ + 1 ≤ k₁ + 1 :=
    (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp (hdvd k₁ k₂ h)
  have hk1 : k₁ + 1 ≤ k₂ + 1 :=
    (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp (hdvd k₂ k₁ h.symm)
  omega

end Papers.arxiv_2411_07358
