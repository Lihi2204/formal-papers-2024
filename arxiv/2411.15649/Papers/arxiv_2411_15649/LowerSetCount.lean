module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ji Zeng, "3-uniform monotone
   paths and multicolor Ramsey numbers", arXiv:2411.15649, https://arxiv.org/abs/2411.15649.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Fin

/-!
# Enumeration of Downward-Closed Subsets of a Grid

This module formalizes the exact enumeration of downward-closed subsets (`LowerSet (Fin m × Fin n)`)
of an `m × n` grid under standard Lean axioms, together with the `≤ 4 ^ n` upper bound and
pigeonhole corollary for maps into `LowerSet (Fin n × Fin n)`.

## Main declarations

* `Papers.arxiv_2411_15649.lowerSetFinProdEquivAntitone`: explicit bijection between
  `LowerSet (Fin m × Fin n)` and antitone functions `Fin m → Fin (n + 1)`.
* `Papers.arxiv_2411_15649.antitoneFinEquivPowersetCard`: explicit bijection between antitone
  functions `Fin m → Fin (n + 1)` and `m`-element subsets of `Fin (m + n)`.
* `Papers.arxiv_2411_15649.finite_lowerSet_fin_prod`: finiteness of `LowerSet (Fin m × Fin n)`.
* `Papers.arxiv_2411_15649.card_lowerSet_fin_prod`: exact cardinality
  `Nat.card (LowerSet (Fin m × Fin n)) = (m + n).choose m`.
* `Papers.arxiv_2411_15649.card_lowerSet_fin_prod_le_four_pow`: bound
  `Nat.card (LowerSet (Fin n × Fin n)) ≤ 4 ^ n`.
* `Papers.arxiv_2411_15649.exists_card_fiber_ge_of_four_pow_mul_lt`: pigeonhole lemma yielding a
  fiber of size strictly exceeding `M` whenever `4 ^ n * M < N`.
-/

public section

namespace Papers.arxiv_2411_15649

private theorem mem_iff_val_lt_card_of_isLower {n : ℕ} (s : Finset (Fin n))
    (hs : ∀ ⦃a b : Fin n⦄, a ≤ b → b ∈ s → a ∈ s) (j : Fin n) :
    j ∈ s ↔ j.1 < s.card := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ s := fun k hk ↦ hs (Finset.mem_Iic.mp hk) hj
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hj
    by_contra hjnot
    have hsub : s ⊆ Finset.Iio j := by
      intro k hk
      rw [Finset.mem_Iio]
      by_contra hle
      exact hjnot (hs (not_lt.mp hle) hk)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

private theorem strictMono_fin_nat_add_le {m : ℕ} {h : Fin m → ℕ} (hh : StrictMono h) :
    ∀ d (a b : Fin m), b.1 - a.1 ≤ d → a ≤ b → b.1 + h a ≤ a.1 + h b := by
  intro d
  induction d with
  | zero =>
    intro a b hsub hab
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact le_rfl
  | succ d ih =>
    intro a b hsub hab
    by_cases hle : b.1 - a.1 ≤ d
    · exact ih a b hle hab
    · have hlt : a.1 + d < b.1 := by omega
      let b' : Fin m := ⟨a.1 + d, Nat.lt_trans hlt b.isLt⟩
      have hab' : a ≤ b' := Fin.le_def.mpr (Nat.le_add_right a.1 d)
      have hb'sub : b'.1 - a.1 ≤ d := by simp [b']
      have hb'lt : b' < b := Fin.lt_def.mpr hlt
      have h1 := ih a b' hb'sub hab'
      have h2 : h b' < h b := hh hb'lt
      have hb'val : b'.1 = a.1 + d := rfl
      omega

private theorem le_strictMono_fin_nat {m : ℕ} {h : Fin m → ℕ} (hh : StrictMono h) (k : Fin m) :
    k.1 ≤ h k := by
  let z : Fin m := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  have hz : z ≤ k := Fin.le_def.mpr (Nat.zero_le _)
  have hle := strictMono_fin_nat_add_le hh k.1 z k (by simp [z]) hz
  have hzval : z.1 = 0 := rfl
  rw [hzval] at hle
  omega

private theorem strictMono_fin_nat_sub_lt {m n : ℕ} {h : Fin m → ℕ} (hh : StrictMono h)
    (hlt : ∀ k, h k < m + n) (k : Fin m) : h k - k.1 < n + 1 := by
  let l : Fin m := ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
  have hl : k ≤ l := Fin.le_def.mpr (by have hk := k.isLt; simp only [l]; omega)
  have hle := strictMono_fin_nat_add_le hh (m - 1) k l (by simp only [l]; omega) hl
  have hlbound := hlt l
  have hkbound := le_strictMono_fin_nat hh k
  have hlval : l.1 = m - 1 := rfl
  rw [hlval] at hle
  omega

private theorem val_rev_eq {m : ℕ} (i : Fin m) : (Fin.rev i).1 = m - 1 - i.1 := by
  rw [Fin.val_rev]
  omega

private noncomputable def lowerSetCountAux (m n : ℕ) :
    LowerSet (Fin m × Fin n) → {f : Fin m → Fin (n + 1) // Antitone f} :=
  fun L ↦
    ⟨fun i ↦ ⟨Nat.card {j : Fin n // (i, j) ∈ L},
      Nat.lt_succ_of_le ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
        (Nat.card_fin n))⟩,
    fun i₁ i₂ hi ↦ by
      refine Fin.le_def.mpr (Nat.card_le_card_of_injective
        (fun x : {j : Fin n // (i₂, j) ∈ L} ↦
          ⟨x.1, L.lower (show (i₁, x.1) ≤ (i₂, x.1) from ⟨hi, le_rfl⟩) x.2⟩)
        (fun a b hab ↦ Subtype.ext (congr_arg (fun y : {j : Fin n // (i₁, j) ∈ L} ↦ y.1) hab)))⟩

private def antitoneToLowerSetAux (m n : ℕ) :
    {f : Fin m → Fin (n + 1) // Antitone f} → LowerSet (Fin m × Fin n) :=
  fun f ↦
    ⟨{p : Fin m × Fin n | p.2.1 < (f.1 p.1).1}, fun q p hpq hq ↦ by
      have h1 : p.1 ≤ q.1 := hpq.1
      have h2 : p.2 ≤ q.2 := hpq.2
      have hf : (f.1 q.1).1 ≤ (f.1 p.1).1 := f.2 h1
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h2 hq) hf⟩

/-- Explicit bijection between downward-closed subsets of `Fin m × Fin n` and antitone
functions `Fin m → Fin (n + 1)`. -/
noncomputable def lowerSetFinProdEquivAntitone (m n : ℕ) :
    LowerSet (Fin m × Fin n) ≃ {f : Fin m → Fin (n + 1) // Antitone f} where
  toFun := lowerSetCountAux m n
  invFun := antitoneToLowerSetAux m n
  left_inv L := by
    classical
    ext p
    rcases p with ⟨i, j⟩
    change j.1 < Nat.card {k : Fin n // (i, k) ∈ L} ↔ (i, j) ∈ L
    let s : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ (i, k) ∈ L)
    have hcard : Nat.card {k : Fin n // (i, k) ∈ L} = s.card :=
      Nat.subtype_card s (fun k ↦ by simp [s])
    have hs : ∀ ⦃a b : Fin n⦄, a ≤ b → b ∈ s → a ∈ s := by
      intro a b hab hb
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact L.lower (show (i, a) ≤ (i, b) from ⟨le_rfl, hab⟩) hb
    rw [hcard, ← mem_iff_val_lt_card_of_isLower s hs j]
    simp [s]
  right_inv f := by
    classical
    ext i
    change Nat.card {j : Fin n // j.1 < (f.1 i).1} = (f.1 i).1
    let s : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < (f.1 i).1)
    rw [Nat.subtype_card s (fun j ↦ by simp [s])]
    have hlt : (f.1 i).1 ≤ n := Nat.le_of_lt_succ (f.1 i).isLt
    rcases eq_or_lt_of_le hlt with heq | hstrict
    · have hfilt : s = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro j _
        rw [heq]
        exact j.isLt
      rw [hfilt, Finset.card_univ, Fintype.card_fin, heq]
    · let k : Fin n := ⟨(f.1 i).1, hstrict⟩
      have hfilt : s = Finset.Iio k := by
        ext j
        simp [s, k, Fin.lt_def]
      rw [hfilt, Fin.card_Iio]

/-- Membership characterization for the inverse of `lowerSetFinProdEquivAntitone`. -/
@[simp]
theorem mem_lowerSetFinProdEquivAntitone_symm {m n : ℕ}
    (f : {f : Fin m → Fin (n + 1) // Antitone f}) (p : Fin m × Fin n) :
    p ∈ (lowerSetFinProdEquivAntitone m n).symm f ↔ p.2.1 < (f.1 p.1).1 := by
  rfl

/-- Coordinatewise value of `lowerSetFinProdEquivAntitone` as a fiber cardinality. -/
theorem lowerSetFinProdEquivAntitone_apply_val {m n : ℕ}
    (L : LowerSet (Fin m × Fin n)) (i : Fin m) :
    ((lowerSetFinProdEquivAntitone m n L).1 i).1 = Nat.card {j : Fin n // (i, j) ∈ L} := by
  rfl

private def antitoneImageFun (m n : ℕ) (f : {f : Fin m → Fin (n + 1) // Antitone f})
    (i : Fin m) : Fin (m + n) :=
  ⟨(f.1 i).1 + (m - 1 - i.1), by
    have hi : i.1 < m := i.isLt
    have hf : (f.1 i).1 < n + 1 := (f.1 i).isLt
    omega⟩

private theorem antitoneImageFun_strictAnti (m n : ℕ)
    (f : {f : Fin m → Fin (n + 1) // Antitone f}) :
    StrictAnti (antitoneImageFun m n f) := by
  intro i₁ i₂ hi
  have hle : i₁ ≤ i₂ := hi.le
  have hf : (f.1 i₂).1 ≤ (f.1 i₁).1 := f.2 hle
  have hi₁ : i₁.1 < m := i₁.isLt
  have hi₂ : i₂.1 < m := i₂.isLt
  have hlt : i₁.1 < i₂.1 := hi
  exact Fin.lt_def.mpr (by simp only [antitoneImageFun]; omega)

private def powersetCardToAntitoneFun (m n : ℕ)
    (S : {S : Finset (Fin (m + n)) // S.card = m}) :
    {f : Fin m → Fin (n + 1) // Antitone f} :=
  let e : Fin m ↪o Fin (m + n) := S.1.orderEmbOfFin S.2
  have he : StrictMono (fun k : Fin m ↦ (e k).1) := fun _ _ h ↦ Fin.lt_def.mpr (e.strictMono h)
  ⟨fun i ↦ ⟨(e (Fin.rev i)).1 - (m - 1 - i.1), by
    have hlt := strictMono_fin_nat_sub_lt he (fun k ↦ (e k).isLt) (Fin.rev i)
    rw [val_rev_eq i] at hlt
    exact hlt⟩,
  fun i₁ i₂ hi ↦ by
    have hrev : Fin.rev i₂ ≤ Fin.rev i₁ := Fin.rev_le_rev.mpr hi
    have hadd := strictMono_fin_nat_add_le he m (Fin.rev i₂) (Fin.rev i₁)
      (by omega) hrev
    have h1 := le_strictMono_fin_nat he (Fin.rev i₁)
    have h2 := le_strictMono_fin_nat he (Fin.rev i₂)
    rw [val_rev_eq i₁] at hadd h1
    rw [val_rev_eq i₂] at hadd h2
    refine Fin.le_def.mpr ?_
    dsimp only
    omega⟩

/-- Explicit bijection between antitone functions `Fin m → Fin (n + 1)` and `m`-element
subsets of `Fin (m + n)`. -/
def antitoneFinEquivPowersetCard (m n : ℕ) :
    {f : Fin m → Fin (n + 1) // Antitone f} ≃ {S : Finset (Fin (m + n)) // S.card = m} where
  toFun f :=
    ⟨Finset.univ.image (antitoneImageFun m n f), by
      rw [Finset.card_image_of_injective _ (antitoneImageFun_strictAnti m n f).injective,
        Finset.card_fin]⟩
  invFun := powersetCardToAntitoneFun m n
  left_inv f := by
    ext i
    let S : Finset (Fin (m + n)) := Finset.univ.image (antitoneImageFun m n f)
    have hS : S.card = m := by
      rw [Finset.card_image_of_injective _ (antitoneImageFun_strictAnti m n f).injective,
        Finset.card_fin]
    let g : Fin m → Fin (m + n) := fun k ↦ antitoneImageFun m n f (Fin.rev k)
    have hgmem : ∀ k, g k ∈ S := fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.rev k))
    have hgmono : StrictMono g := by
      intro k₁ k₂ hk
      exact antitoneImageFun_strictAnti m n f (Fin.rev_lt_rev.mpr hk)
    have huniq : g = S.orderEmbOfFin hS := Finset.orderEmbOfFin_unique hS hgmem hgmono
    have hval : (S.orderEmbOfFin hS (Fin.rev i)).1 = (f.1 i).1 + (m - 1 - i.1) := by
      have hg := congr_fun huniq (Fin.rev i)
      rw [← hg]
      simp only [g, Fin.rev_rev, antitoneImageFun]
    change (S.orderEmbOfFin hS (Fin.rev i)).1 - (m - 1 - i.1) = (f.1 i).1
    rw [hval]
    omega
  right_inv S := by
    apply Subtype.ext
    let e : Fin m ↪o Fin (m + n) := S.1.orderEmbOfFin S.2
    have he : StrictMono (fun k : Fin m ↦ (e k).1) := fun _ _ h ↦ Fin.lt_def.mpr (e.strictMono h)
    have hmap : ∀ i : Fin m,
        antitoneImageFun m n (powersetCardToAntitoneFun m n S) i = e (Fin.rev i) := by
      intro i
      apply Fin.ext
      have hge := le_strictMono_fin_nat he (Fin.rev i)
      rw [val_rev_eq i] at hge
      change ((e (Fin.rev i)).1 - (m - 1 - i.1)) + (m - 1 - i.1) = (e (Fin.rev i)).1
      omega
    change Finset.univ.image (antitoneImageFun m n (powersetCardToAntitoneFun m n S)) = S.1
    rw [Finset.image_congr (fun i _ ↦ hmap i)]
    have himg : Finset.univ.image (fun i : Fin m ↦ e (Fin.rev i)) = Finset.univ.image e := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.rev i, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨Fin.rev k, by simp⟩
    rw [himg, Finset.image_orderEmbOfFin_univ]

/-- Downward-closed subsets of `Fin m × Fin n` form a finite type. -/
theorem finite_lowerSet_fin_prod (m n : ℕ) : Finite (LowerSet (Fin m × Fin n)) :=
  Finite.of_injective SetLike.coe SetLike.coe_injective

/-- Scoped noncomputable decidable equality on `LowerSet (Fin m × Fin n)`. -/
noncomputable scoped instance instDecidableEqLowerSetFinProd (m n : ℕ) :
    DecidableEq (LowerSet (Fin m × Fin n)) := by
  classical exact inferInstance

/-- Scoped noncomputable `Fintype` instance on `LowerSet (Fin m × Fin n)`. -/
noncomputable scoped instance instFintypeLowerSetFinProd (m n : ℕ) :
    Fintype (LowerSet (Fin m × Fin n)) :=
  let _ := finite_lowerSet_fin_prod m n
  Fintype.ofFinite (LowerSet (Fin m × Fin n))

/-- Exact enumeration of downward-closed subsets of `Fin m × Fin n`. -/
theorem card_lowerSet_fin_prod (m n : ℕ) :
    Nat.card (LowerSet (Fin m × Fin n)) = (m + n).choose m := by
  rw [Nat.card_congr ((lowerSetFinProdEquivAntitone m n).trans
    (antitoneFinEquivPowersetCard m n))]
  rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

/-- Exact `Fintype.card` enumeration of downward-closed subsets of `Fin m × Fin n`. -/
theorem fintype_card_lowerSet_fin_prod (m n : ℕ) [Fintype (LowerSet (Fin m × Fin n))] :
    Fintype.card (LowerSet (Fin m × Fin n)) = (m + n).choose m := by
  rw [Fintype.card_eq_nat_card]
  exact card_lowerSet_fin_prod m n

/-- The number of downward-closed subsets of `Fin n × Fin n` is at most `4 ^ n`. -/
theorem card_lowerSet_fin_prod_le_four_pow (n : ℕ) :
    Nat.card (LowerSet (Fin n × Fin n)) ≤ 4 ^ n := by
  rw [card_lowerSet_fin_prod]
  have hle : (n + n).choose n ≤ ∑ k ∈ Finset.range (n + n + 1), (n + n).choose k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at hle
  calc (n + n).choose n ≤ 2 ^ (n + n) := hle
    _ = (2 ^ 2) ^ n := by rw [← two_mul, pow_mul]
    _ = 4 ^ n := rfl

/-- Pigeonhole lemma for maps into `LowerSet (Fin n × Fin n)`: if `4 ^ n * M < N`, then some
lower set occurs more than `M` times as an image value. -/
theorem exists_card_fiber_ge_of_four_pow_mul_lt {n N M : ℕ} (hN : 4 ^ n * M < N)
    (φ : Fin N → LowerSet (Fin n × Fin n)) :
    ∃ Δ : LowerSet (Fin n × Fin n), M < (Finset.univ.filter (fun v ↦ φ v = Δ)).card := by
  have hcard : Fintype.card (LowerSet (Fin n × Fin n)) ≤ 4 ^ n := by
    rw [Fintype.card_eq_nat_card]
    exact card_lowerSet_fin_prod_le_four_pow n
  have hlt : Fintype.card (LowerSet (Fin n × Fin n)) * M < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right M hcard) hN
  simpa using Fintype.exists_lt_card_fiber_of_mul_lt_card φ hlt

end Papers.arxiv_2411_15649
