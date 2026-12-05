module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eion Mulrenin, Cosmin Pohoata, Dmitrii
   Zakharov, "Color avoidance for monotone paths", arXiv:2411.19823,
   https://arxiv.org/abs/2411.19823. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19823.Defs
public import PaperLib.Analysis.SpecialFunctions.BinaryTower

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite Down-Sets, Iterated Down-Sets, and Seidenberg's Injection

This module develops iterated down-sets on `[n]^r`, exact enumeration on `[n]^2`, fiber and tower
cardinality bounds, and Seidenberg's reverse-recursive injection for colorings avoiding
monochromatic tight monotone paths of length `n`:

1. **Iterated down-sets (`LeIterDownset`, `IsIterDownset`, `IterDownset`)**: recursive
   downward-closure predicates inside `IterPowerset (Fin r → Fin n) d` and the corresponding
   subtypes `IterDownset n r d`, with `2 ^ card` step bounds.
2. **Exact count on `Fin 2 → Fin n` (`card_downset_finTwo`)**: bijection between down-sets of
   `Fin 2 → Fin n`, monotone maps `Fin n →o Fin (n + 1)`, and `n`-subsets of `Fin (2 * n)`,
   yielding `Fintype.card (IterDownset n 2 1) = (2 * n).choose n` and
   `(2 * n).choose n ≤ 2 ^ (2 * n - 1)`.
3. **Fiber and tower bounds (`card_downset_fin_le`, `card_iterDownset_le`)**: projecting over
   `Fin (r - 2) → Fin n` gives `((2 * n).choose n) ^ (n ^ (r - 2)) ≤ 2 ^ (2 * n ^ (r - 1) - 1)`,
   and induction on depth yields
   `Fintype.card (IterDownset n r d) ≤ Nat.iterExpTwo d (2 * n ^ (r - 1)) / 2`.
4. **Seidenberg injection and `1`-increasing down-set sequences**: reverse-recursive injection
   from `Fin N` into `IterDownset n r (k - 2)` under `¬ HasMonoTightPath k n N Δ`, plus an
   explicit `1`-increasing sequence of all down-sets of `Fin 2 → Fin n` ordered by cardinality.

## Main declarations

- `Papers.arxiv_2411_19823.LeIterDownset`, `Papers.arxiv_2411_19823.IsIterDownset`,
  `Papers.arxiv_2411_19823.IterDownset`
- `Papers.arxiv_2411_19823.card_downset_finTwo`,
  `Papers.arxiv_2411_19823.choose_two_mul_le_two_pow`
- `Papers.arxiv_2411_19823.card_downset_fin_le`,
  `Papers.arxiv_2411_19823.card_iterDownset_le`
- `Papers.arxiv_2411_19823.exists_inj_iterDownset_of_not_hasMonoTightPath`,
  `Papers.arxiv_2411_19823.card_le_choose_of_not_hasMonoTightPath_three`,
  `Papers.arxiv_2411_19823.card_lt_iterExpTwo_of_not_hasMonoTightPath`,
  `Papers.arxiv_2411_19823.exists_isSIncreasing_downset_finTwo`

## Source correspondence

- `pohoata_2025.tex`:
  - Lines 150–154 (`\label{MS}` upper bound) and lines 225–241.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19823

open Finset

/-! ### 1. Iterated Down-Sets inside `IterPowerset` -/

section IterDownsets

/-- The partial order on `IterPowerset (Fin r → Fin n) d`: pointwise `≤` at `d = 0`, and
subset inclusion `⊆` at `d + 1`. -/
def LeIterDownset (n r : ℕ) :
    (d : ℕ) → IterPowerset (Fin r → Fin n) d → IterPowerset (Fin r → Fin n) d → Prop
  | 0, x, y => x ≤ y
  | _ + 1, A, B => A ⊆ B

/-- Definitional unfolding of `LeIterDownset` at depth `0`. -/
@[simp, grind =]
theorem leIterDownset_zero_iff {n r : ℕ} {x y : Fin r → Fin n} :
    LeIterDownset n r 0 x y ↔ x ≤ y := by
  exact Iff.rfl

/-- Definitional unfolding of `LeIterDownset` at successor depth `d + 1`. -/
@[simp, grind =]
theorem leIterDownset_succ_iff {n r d : ℕ}
    {A B : Finset (IterPowerset (Fin r → Fin n) d)} :
    LeIterDownset n r (d + 1) A B ↔ A ⊆ B := by
  exact Iff.rfl

/-- Reflexivity of `LeIterDownset` at every depth `d`. -/
theorem leIterDownset_refl {n r : ℕ} :
    ∀ (d : ℕ) (x : IterPowerset (Fin r → Fin n) d), LeIterDownset n r d x x
  | 0, _ => le_rfl
  | _ + 1, _ => Finset.Subset.rfl

/-- Transitivity of `LeIterDownset` at every depth `d`. -/
theorem leIterDownset_trans {n r : ℕ} :
    ∀ {d : ℕ} {x y z : IterPowerset (Fin r → Fin n) d},
      LeIterDownset n r d x y → LeIterDownset n r d y z → LeIterDownset n r d x z
  | 0, _, _, _, h1, h2 => le_trans h1 h2
  | _ + 1, _, _, _, h1, h2 => Finset.Subset.trans h1 h2

/-- Recursively defined iterated down-sets inside `IterPowerset (Fin r → Fin n) d`. -/
def IsIterDownset (n r : ℕ) : (d : ℕ) → IterPowerset (Fin r → Fin n) d → Prop
  | 0, _ => True
  | d + 1, S =>
    (∀ x ∈ S, IsIterDownset n r d x) ∧
    ∀ ⦃x y : IterPowerset (Fin r → Fin n) d⦄,
      IsIterDownset n r d y → LeIterDownset n r d y x → x ∈ S → y ∈ S

/-- Definitional unfolding of `IsIterDownset` at depth `0`. -/
@[simp, grind =]
theorem isIterDownset_zero_iff {n r : ℕ} {x : Fin r → Fin n} :
    IsIterDownset n r 0 x ↔ True := by
  exact Iff.rfl

/-- Definitional unfolding of `IsIterDownset` at successor depth `d + 1`. -/
@[simp, grind =]
theorem isIterDownset_succ_iff {n r d : ℕ}
    {S : Finset (IterPowerset (Fin r → Fin n) d)} :
    IsIterDownset n r (d + 1) S ↔
      (∀ x ∈ S, IsIterDownset n r d x) ∧
      ∀ ⦃x y : IterPowerset (Fin r → Fin n) d⦄,
        IsIterDownset n r d y → LeIterDownset n r d y x → x ∈ S → y ∈ S := by
  exact Iff.rfl

/-- The subtype of depth-`d` iterated down-sets on `Fin r → Fin n`. -/
@[expose]
def IterDownset (n r d : ℕ) : Type :=
  {x : IterPowerset (Fin r → Fin n) d // IsIterDownset n r d x}

/-- Definitional unfolding of `IterDownset`. -/
theorem iterDownset_def (n r d : ℕ) :
    IterDownset n r d = {x : IterPowerset (Fin r → Fin n) d // IsIterDownset n r d x} := by
  rfl

noncomputable instance instFintypeIterDownset (n r d : ℕ) : Fintype (IterDownset n r d) := by
  classical
  exact Subtype.fintype (IsIterDownset n r d)

/-- Every `IterDownset n r (d + 1)` embeds injectively into `Finset (IterDownset n r d)`, giving
`Fintype.card (IterDownset n r (d + 1)) ≤ 2 ^ Fintype.card (IterDownset n r d)`. -/
theorem card_iterDownset_succ_le (n r d : ℕ) :
    Fintype.card (IterDownset n r (d + 1)) ≤ 2 ^ Fintype.card (IterDownset n r d) := by
  classical
  let φ : IterDownset n r (d + 1) → Finset (IterDownset n r d) := fun A ↦
    A.1.subtype (IsIterDownset n r d)
  have hφ_inj : Function.Injective φ := fun A B hEq ↦ by
    apply Subtype.ext; ext x
    constructor <;> intro hx
    · have hmem : (⟨x, (isIterDownset_succ_iff.mp A.2).1 x hx⟩ : IterDownset n r d) ∈ φ A :=
        Finset.mem_subtype.mpr hx
      rw [hEq] at hmem; exact Finset.mem_subtype.mp hmem
    · have hmem : (⟨x, (isIterDownset_succ_iff.mp B.2).1 x hx⟩ : IterDownset n r d) ∈ φ B :=
        Finset.mem_subtype.mpr hx
      rw [← hEq] at hmem; exact Finset.mem_subtype.mp hmem
  simpa only [Fintype.card_finset] using Fintype.card_le_of_injective φ hφ_inj

end IterDownsets

/-! ### 2. Exact Enumeration on `Fin 2 → Fin n` and Fiber Bounds -/

section DownsetCount

private def pairVec {n : ℕ} (a b : Fin n) : Fin 2 → Fin n :=
  fun t ↦ if t = 0 then a else b

private lemma eq_pairVec {n : ℕ} (x : Fin 2 → Fin n) : x = pairVec (x 0) (x 1) := by
  ext t; fin_cases t <;> rfl

private lemma pairVec_le_iff {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n} :
    pairVec a₁ b₁ ≤ pairVec a₂ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨ha, hb⟩ t ↦ ?_⟩
  fin_cases t <;> assumption

private lemma card_filter_val_lt_eq (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < m).card = m := by
  rw [← Fintype.card_coe]
  let e : {j : Fin n // j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < m} ≃ Fin m :=
    { toFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
      invFun := fun k ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma lt_card_filter_iff_of_downward {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hP : ∀ ⦃i j : Fin n⦄, i ≤ j → P j → P i) (b : Fin n) :
    b.1 < (Finset.univ.filter P).card ↔ P b := by
  constructor
  · intro hlt
    by_contra hnb
    have hsub : Finset.univ.filter P ⊆ Finset.univ.filter (fun j : Fin n ↦ j.1 < b.1) := by
      intro j hj; rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, by_contra fun hge ↦ hnb (hP (not_lt.mp hge) hj.2)⟩
    have hcard := (Finset.card_le_card hsub).trans_eq (card_filter_val_lt_eq n b.1 b.2.le)
    omega
  · intro hb
    have hsub : Finset.univ.filter (fun j : Fin n ↦ j.1 < b.1 + 1) ⊆ Finset.univ.filter P := by
      intro j hj; rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hP (show j ≤ b from by change j.1 ≤ b.1; omega) hb⟩
    have hle := (card_filter_val_lt_eq n (b.1 + 1) b.2).symm.trans_le (Finset.card_le_card hsub)
    omega

private def rowCard {n : ℕ} (D : IterDownset n 2 1) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ pairVec i.rev j ∈ D.1).card

private def downsetFinTwoEquivOrderHom (n : ℕ) :
    IterDownset n 2 1 ≃ (Fin n →o Fin (n + 1)) where
  toFun D :=
    { toFun := fun i ↦ ⟨rowCard D i, lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp)⟩
      monotone' := fun i₁ i₂ hle ↦ by
        change rowCard D i₁ ≤ rowCard D i₂
        refine Finset.card_le_card fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, (isIterDownset_succ_iff.mp D.2).2 trivial
          (leIterDownset_zero_iff.mpr (pairVec_le_iff.mpr ⟨Fin.rev_le_rev.mpr hle, le_rfl⟩))
          hj.2⟩ }
  invFun g :=
    ⟨Finset.univ.filter fun x : Fin 2 → Fin n ↦ (x 1).1 < (g (x 0).rev).1,
      isIterDownset_succ_iff.mpr ⟨fun _ _ ↦ trivial, fun x y _ hyx hx ↦ by
        rw [Finset.mem_filter] at hx ⊢
        rw [leIterDownset_zero_iff] at hyx
        have hg : (g (x 0).rev).1 ≤ (g (y 0).rev).1 := g.monotone (Fin.rev_le_rev.mpr (hyx 0))
        have h1 : (y 1).1 ≤ (x 1).1 := hyx 1
        exact ⟨Finset.mem_univ _, by omega⟩⟩⟩
  left_inv D := by
    apply Subtype.ext; ext x; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    change (x 1).1 < rowCard D (x 0).rev ↔ x ∈ D.1
    simp only [rowCard, Fin.rev_rev]; conv_rhs => rw [eq_pairVec x]
    refine lt_card_filter_iff_of_downward (fun j₁ j₂ hj hmem ↦ ?_) (x 1)
    exact (isIterDownset_succ_iff.mp D.2).2 trivial
      (leIterDownset_zero_iff.mpr (pairVec_le_iff.mpr ⟨le_rfl, hj⟩)) hmem
  right_inv g := by
    ext i; change rowCard ⟨_, _⟩ i = (g i).1
    simp only [rowCard, Finset.mem_filter, Finset.mem_univ, true_and, pairVec, Fin.isValue,
      one_ne_zero, ↓reduceIte, Fin.rev_rev]
    exact card_filter_val_lt_eq n (g i).1 (Nat.lt_succ_iff.mp (g i).2)

private lemma le_strictMono_fin {n M : ℕ} (e : Fin n ↪o Fin M) (i : Fin n) : i.1 ≤ (e i).1 := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < n := by omega
    have h1 : k ≤ (e ⟨k, hk'⟩).1 := ih hk'
    have h2 : (e ⟨k, hk'⟩).1 < (e ⟨k + 1, hk⟩).1 :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    change k + 1 ≤ (e ⟨k + 1, hk⟩).1; omega

private lemma add_le_of_orderEmb {n M : ℕ} (e : Fin n ↪o Fin M) :
    ∀ (k : ℕ) (i : Fin n) (hik : i.1 + k < n), (e i).1 + k ≤ (e ⟨i.1 + k, hik⟩).1
  | 0, _, _ => le_rfl
  | k + 1, i, hik => by
    have hik' : i.1 + k < n := by omega
    have h1 := add_le_of_orderEmb e k i hik'
    have h2 : (e ⟨i.1 + k, hik'⟩).1 < (e ⟨i.1 + (k + 1), hik⟩).1 :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i.1 + k)))
    omega

private lemma add_sub_le_of_orderEmb {n M : ℕ} (e : Fin n ↪o Fin M) {i j : Fin n} (hij : i ≤ j) :
    (e i).1 + (j.1 - i.1) ≤ (e j).1 := by
  have h := add_le_of_orderEmb e (j.1 - i.1) i (by have : i.1 ≤ j.1 := hij; omega)
  have heq : (⟨i.1 + (j.1 - i.1), by have : i.1 ≤ j.1 := hij; omega⟩ : Fin n) = j :=
    Fin.ext (by change i.1 + (j.1 - i.1) = j.1; have : i.1 ≤ j.1 := hij; omega)
  rwa [heq] at h

private def starsAndBarsFwd {n : ℕ} (g : Fin n →o Fin (n + 1)) : Fin n → Fin (2 * n) :=
  fun i ↦ ⟨(g i).1 + i.1, by have := (g i).2; have := i.2; omega⟩

private lemma starsAndBarsFwd_strictMono {n : ℕ} (g : Fin n →o Fin (n + 1)) :
    StrictMono (starsAndBarsFwd g) := fun i j hij ↦ by
  have hg : (g i).1 ≤ (g j).1 := g.monotone hij.le
  have hij' : i.1 < j.1 := hij
  exact Fin.mk_lt_mk.mpr (by omega)

private lemma powersetCard_sub_lt {n : ℕ} (e : Fin n ↪o Fin (2 * n)) (i : Fin n) :
    (e i).1 - i.1 < n + 1 := by
  have hi := i.2
  have hlast := add_sub_le_of_orderEmb e (show i ≤ ⟨n - 1, by omega⟩ from show i.1 ≤ n - 1 by omega)
  have hlt := (e ⟨n - 1, by omega⟩).2
  change (e i).1 + (n - 1 - i.1) ≤ (e ⟨n - 1, by omega⟩).1 at hlast
  omega

private def orderHomOfPowersetCard {n : ℕ} (S : {S : Finset (Fin (2 * n)) // S.card = n}) :
    Fin n →o Fin (n + 1) :=
  let e := S.1.orderEmbOfFin S.2
  { toFun := fun i ↦ ⟨(e i).1 - i.1, powersetCard_sub_lt e i⟩
    monotone' := fun i j hij ↦ by
      have hle := add_sub_le_of_orderEmb e hij
      have hi := le_strictMono_fin e i
      have hj := le_strictMono_fin e j
      change (e i).1 - i.1 ≤ (e j).1 - j.1; omega }

private def orderHomFinEquivPowersetCard (n : ℕ) :
    (Fin n →o Fin (n + 1)) ≃ {S : Finset (Fin (2 * n)) // S.card = n} where
  toFun g :=
    ⟨Finset.univ.image (starsAndBarsFwd g), by
      rw [Finset.card_image_of_injective _ (starsAndBarsFwd_strictMono g).injective,
        Finset.card_univ, Fintype.card_fin]⟩
  invFun := orderHomOfPowersetCard
  left_inv g := by
    ext i
    have hcard : (Finset.univ.image (starsAndBarsFwd g)).card = n := by
      rw [Finset.card_image_of_injective _ (starsAndBarsFwd_strictMono g).injective,
        Finset.card_univ, Fintype.card_fin]
    have heq := Finset.orderEmbOfFin_unique hcard
      (fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)) (starsAndBarsFwd_strictMono g)
    have hval := congrArg (fun f : Fin n → Fin (2 * n) ↦ (f i).1) heq
    change ((Finset.univ.image (starsAndBarsFwd g)).orderEmbOfFin hcard i).1 - i.1 = (g i).1
    rw [← hval]; dsimp only [starsAndBarsFwd]; omega
  right_inv S := by
    ext x; let e := S.1.orderEmbOfFin S.2
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.1 ≤ (e i).1 := le_strictMono_fin e i
      have hval : starsAndBarsFwd (orderHomOfPowersetCard S) i = e i := by
        apply Fin.ext; change ((e i).1 - i.1) + i.1 = (e i).1; omega
      rw [hval]; exact Finset.orderEmbOfFin_mem S.1 S.2 i
    · intro hx
      have hx_range : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, hi_eq⟩ := hx_range
      refine ⟨i, Fin.ext ?_⟩
      have hi : i.1 ≤ (e i).1 := le_strictMono_fin e i
      change ((e i).1 - i.1) + i.1 = x.1; rw [← hi_eq]; omega

/-- The number of down-sets of `Fin 2 → Fin n` equals `(2 * n).choose n`. -/
theorem card_downset_finTwo (n : ℕ) :
    Fintype.card (IterDownset n 2 1) = (2 * n).choose n := by
  have h1 : Fintype.card (IterDownset n 2 1) =
      Fintype.card {S : Finset (Fin (2 * n)) // S.card = n} :=
    Fintype.card_congr ((downsetFinTwoEquivOrderHom n).trans (orderHomFinEquivPowersetCard n))
  rw [h1]
  let e : {S : Finset (Fin (2 * n)) // S.card = n} ≃
      ((Finset.univ : Finset (Fin (2 * n))).powersetCard n) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- For `1 ≤ n`, `(2 * n).choose n ≤ 2 ^ (2 * n - 1)`. -/
theorem choose_two_mul_le_two_pow {n : ℕ} (hn : 1 ≤ n) :
    (2 * n).choose n ≤ 2 ^ (2 * n - 1) := by
  have hsplit : (2 * n).choose n =
      (2 * n - 1).choose (n - 1) + (2 * n - 1).choose n := by
    calc (2 * n).choose n
        = ((2 * n - 1) + 1).choose ((n - 1) + 1) := by congr 1 <;> omega
      _ = (2 * n - 1).choose (n - 1) + (2 * n - 1).choose ((n - 1) + 1) :=
        Nat.choose_succ_succ' (2 * n - 1) (n - 1)
      _ = (2 * n - 1).choose (n - 1) + (2 * n - 1).choose n := by congr 2; omega
  have hsum_pair : ∑ k ∈ ({n - 1, n} : Finset ℕ), (2 * n - 1).choose k =
      (2 * n - 1).choose (n - 1) + (2 * n - 1).choose n := Finset.sum_pair (by omega)
  have hsub : ({n - 1, n} : Finset ℕ) ⊆ Finset.range (2 * n) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]; rcases hk with rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset (f := fun k ↦ (2 * n - 1).choose k) hsub
  have htot : ∑ k ∈ Finset.range (2 * n), (2 * n - 1).choose k = 2 ^ (2 * n - 1) := by
    rw [show 2 * n = (2 * n - 1) + 1 by omega]; exact Nat.sum_range_choose (2 * n - 1)
  omega

end DownsetCount

/-! ### 3. Fiber Bound and Iterated Down-Set Tower Bound -/

section TowerBounds

private def splitTwoVec {n r : ℕ} (hr : 2 ≤ r) (x : Fin r → Fin n) :
    (Fin 2 → Fin n) × (Fin (r - 2) → Fin n) :=
  (fun i ↦ x ⟨i.1, by omega⟩, fun j ↦ x ⟨j.1 + 2, by omega⟩)

private def joinTwoVec {n r : ℕ} (y : Fin 2 → Fin n) (z : Fin (r - 2) → Fin n) :
    Fin r → Fin n :=
  fun t ↦ if ht : t.1 < 2 then y ⟨t.1, ht⟩ else z ⟨t.1 - 2, by omega⟩

private lemma joinTwoVec_splitTwoVec {n r : ℕ} (hr : 2 ≤ r) (x : Fin r → Fin n) :
    joinTwoVec (splitTwoVec hr x).1 (splitTwoVec hr x).2 = x := by
  ext t : 1; dsimp only [joinTwoVec, splitTwoVec]; split_ifs with ht
  · exact congrArg x (Fin.ext rfl)
  · exact congrArg x (Fin.ext (by dsimp; omega))

private lemma joinTwoVec_mono_left {n r : ℕ} {y₁ y₂ : Fin 2 → Fin n}
    (hy : y₁ ≤ y₂) (z : Fin (r - 2) → Fin n) :
    joinTwoVec y₁ z ≤ joinTwoVec y₂ z := by
  intro t; dsimp only [joinTwoVec]; split_ifs with ht
  · exact hy ⟨t.1, ht⟩
  · exact le_rfl

/-- Fiber projection bound: for `2 ≤ r`, the number of down-sets of `Fin r → Fin n` is at most
`((2 * n).choose n) ^ (n ^ (r - 2))`. -/
theorem card_downset_fin_le (n r : ℕ) (hr : 2 ≤ r) :
    Fintype.card (IterDownset n r 1) ≤ ((2 * n).choose n) ^ (n ^ (r - 2)) := by
  let Φ : IterDownset n r 1 → (Fin (r - 2) → Fin n) → IterDownset n 2 1 := fun D z ↦
    ⟨Finset.univ.filter fun y : Fin 2 → Fin n ↦ joinTwoVec y z ∈ D.1,
      isIterDownset_succ_iff.mpr ⟨fun _ _ ↦ trivial, fun y₁ y₂ _ hy hmem ↦ by
        rw [Finset.mem_filter] at hmem ⊢; rw [leIterDownset_zero_iff] at hy
        exact ⟨Finset.mem_univ _, (isIterDownset_succ_iff.mp D.2).2 trivial
          (leIterDownset_zero_iff.mpr (joinTwoVec_mono_left hy z)) hmem.2⟩⟩⟩
  have hΦ_inj : Function.Injective Φ := fun D₁ D₂ hEq ↦ by
    apply Subtype.ext; ext x
    have hxy := congrArg (fun f ↦ (splitTwoVec hr x).1 ∈ (f (splitTwoVec hr x).2).1) hEq
    simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and, joinTwoVec_splitTwoVec] at hxy
    exact iff_of_eq hxy
  simpa only [Fintype.card_fun, Fintype.card_fin, card_downset_finTwo] using
    Fintype.card_le_of_injective Φ hΦ_inj

/-- For `2 ≤ r` and `1 ≤ n`,
`Fintype.card (IterDownset n r 1) ≤ 2 ^ (2 * n ^ (r - 1) - 1)`. -/
theorem card_downset_fin_le_two_pow {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Fintype.card (IterDownset n r 1) ≤ 2 ^ (2 * n ^ (r - 1) - 1) := by
  have h1 := card_downset_fin_le n r hr
  have h2 : ((2 * n).choose n) ^ (n ^ (r - 2)) ≤ (2 ^ (2 * n - 1)) ^ (n ^ (r - 2)) :=
    Nat.pow_le_pow_left (choose_two_mul_le_two_pow hn) _
  have h3 : (2 ^ (2 * n - 1)) ^ (n ^ (r - 2)) = 2 ^ ((2 * n - 1) * n ^ (r - 2)) :=
    (Nat.pow_mul 2 (2 * n - 1) (n ^ (r - 2))).symm
  have hpow_pos : 1 ≤ n ^ (r - 2) := Nat.one_le_pow _ _ hn
  have hr1 : r - 1 = (r - 2) + 1 := by omega
  have hexp_eq : 2 * n * n ^ (r - 2) = 2 * n ^ (r - 1) := by rw [hr1, pow_succ]; ring
  have hexp_le : (2 * n - 1) * n ^ (r - 2) ≤ 2 * n ^ (r - 1) - 1 := by
    rw [Nat.sub_mul, one_mul, hexp_eq]; omega
  exact h1.trans (h2.trans (h3 ▸ Nat.pow_le_pow_right (by decide) hexp_le))

private lemma two_pow_pred_eq_div_two {m : ℕ} (hm : 1 ≤ m) : 2 ^ (m - 1) = 2 ^ m / 2 := by
  have hm' : m = (m - 1) + 1 := by omega
  conv_rhs => rw [hm', pow_succ]
  exact (Nat.mul_div_left (2 ^ (m - 1)) (by decide)).symm

private lemma two_le_iterExpTwo_nat (d : ℕ) (hd : 1 ≤ d) {z : ℕ} (hz : 1 ≤ z) :
    2 ≤ Nat.iterExpTwo d z := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [Nat.iterExpTwo_succ, Nat.iterExpTwo_zero]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hz)
  | succ m _ ih =>
    rw [Nat.iterExpTwo_succ]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Inductive tower bound on iterated down-sets: for `2 ≤ r`, `1 ≤ n`, and `1 ≤ d`,
`Fintype.card (IterDownset n r d) ≤ Nat.iterExpTwo d (2 * n ^ (r - 1)) / 2`. -/
theorem card_iterDownset_le (n r d : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Fintype.card (IterDownset n r d) ≤ Nat.iterExpTwo d (2 * n ^ (r - 1)) / 2 := by
  have hpow_pos : 1 ≤ 2 * n ^ (r - 1) := by
    have : 1 ≤ n ^ (r - 1) := Nat.one_le_pow _ _ hn; omega
  induction d, hd using Nat.le_induction with
  | base =>
    rw [Nat.iterExpTwo_succ, Nat.iterExpTwo_zero, ← two_pow_pred_eq_div_two hpow_pos]
    exact card_downset_fin_le_two_pow hr hn
  | succ m hm ih =>
    have hge2 := two_le_iterExpTwo_nat m hm hpow_pos
    have hdiv_le : Nat.iterExpTwo m (2 * n ^ (r - 1)) / 2 ≤
        Nat.iterExpTwo m (2 * n ^ (r - 1)) - 1 := by omega
    have h2 : 2 ^ Fintype.card (IterDownset n r m) ≤
        2 ^ (Nat.iterExpTwo m (2 * n ^ (r - 1)) - 1) :=
      Nat.pow_le_pow_right (by decide) (ih.trans hdiv_le)
    rw [Nat.iterExpTwo_succ, ← two_pow_pred_eq_div_two (by omega)]
    exact (card_iterDownset_succ_le n r m).trans h2

end TowerBounds

/-! ### 4. Seidenberg Reverse-Recursive Injection and `1`-Increasing Down-Sets -/

section SeidenbergInjection

private def castOrderEmb {a b N : ℕ} (h : a = b) (t : Fin a ↪o Fin N) : Fin b ↪o Fin N :=
  (Fin.castOrderIso h.symm).toOrderEmbedding.trans t

@[simp]
private lemma castOrderEmb_apply {a b N : ℕ} (h : a = b) (t : Fin a ↪o Fin N) (i : Fin b) :
    castOrderEmb h t i = t (Fin.cast h.symm i) := rfl

private def prependOrderEmb {a b N : ℕ} (ha : 1 ≤ a) (hb : b = a + 1)
    (x : Fin N) (u : Fin a ↪o Fin N) (hx : x < u ⟨0, ha⟩) : Fin b ↪o Fin N :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin b ↦ if hi : i.1 = 0 then x else u ⟨i.1 - 1, by omega⟩)
    (fun i j hij ↦ by
      dsimp only; split_ifs with hi hj hj
      · omega
      · exact lt_of_lt_of_le hx (u.monotone (Nat.zero_le _))
      · omega
      · exact u.strictMono (Fin.mk_lt_mk.mpr (by omega)))

private lemma prependOrderEmb_zero {a b N : ℕ} (ha : 1 ≤ a) (hb : b = a + 1)
    (x : Fin N) (u : Fin a ↪o Fin N) (hx : x < u ⟨0, ha⟩) (hz : 0 < b) :
    prependOrderEmb ha hb x u hx ⟨0, hz⟩ = x := by simp [prependOrderEmb]

private lemma prependOrderEmb_succ {a b N : ℕ} (ha : 1 ≤ a) (hb : b = a + 1)
    (x : Fin N) (u : Fin a ↪o Fin N) (hx : x < u ⟨0, ha⟩) {i : ℕ} (hi : i + 1 < b) :
    prependOrderEmb ha hb x u hx ⟨i + 1, hi⟩ = u ⟨i, by omega⟩ := by simp [prependOrderEmb]

private noncomputable def seidenbergTupleMap (k n r N : ℕ) (hn : 1 ≤ n)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r) :
    (d : ℕ) → d ≤ k - 2 → (Fin (k - 1 - d) ↪o Fin N) → IterDownset n r d
  | 0, _, t =>
    ⟨fun c ↦ ⟨longestPathEnd k n N Δ {c} (castOrderEmb (by omega) t),
      longestPathEnd_lt hn Δ {c} (castOrderEmb (by omega) t)⟩, trivial⟩
  | d + 1, hd, u => by
    classical
    have h1 : 1 ≤ k - 1 - (d + 1) := by omega
    have h2 : k - 1 - d = (k - 1 - (d + 1)) + 1 := by omega
    refine
      ⟨Finset.univ.filter fun y : IterPowerset (Fin r → Fin n) d ↦
          IsIterDownset n r d y ∧ ∃ (a : Fin N) (ha : a < u ⟨0, h1⟩),
            LeIterDownset n r d y
              (seidenbergTupleMap k n r N hn Δ d (by omega) (prependOrderEmb h1 h2 a u ha)).1,
        isIterDownset_succ_iff.mpr ⟨fun y hy ↦ (Finset.mem_filter.mp hy).2.1,
          fun y₁ y₂ hy₂ hle hmem ↦ ?_⟩⟩
    rw [Finset.mem_filter] at hmem ⊢
    obtain ⟨_, a, ha, hy₁⟩ := hmem.2
    exact ⟨Finset.mem_univ _, hy₂, a, ha, leIterDownset_trans hle hy₁⟩

private lemma seidenbergTupleMap_zero_apply (k n r N : ℕ) (hn : 1 ≤ n)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r)
    (h0 : 0 ≤ k - 2) (t : Fin (k - 1 - 0) ↪o Fin N) (c : Fin r) :
    ((seidenbergTupleMap k n r N hn Δ 0 h0 t).1 c).1 =
      longestPathEnd k n N Δ {c} (castOrderEmb (by omega) t) := rfl

private lemma mem_seidenbergTupleMap_succ_iff (k n r N : ℕ) (hn : 1 ≤ n)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r)
    {d : ℕ} (hd : d + 1 ≤ k - 2) (u : Fin (k - 1 - (d + 1)) ↪o Fin N)
    (y : IterPowerset (Fin r → Fin n) d) :
    y ∈ (seidenbergTupleMap k n r N hn Δ (d + 1) hd u).1 ↔
      IsIterDownset n r d y ∧ ∃ (a : Fin N) (ha : a < u ⟨0, by omega⟩),
        LeIterDownset n r d y
          (seidenbergTupleMap k n r N hn Δ d (by omega)
            (prependOrderEmb (by omega) (by omega) a u ha)).1 := by
  classical
  change y ∈ (Finset.univ.filter _) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma not_seidenbergTupleMap_tail_le_init (k n r N : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r) (havoid : ¬ HasMonoTightPath k n N Δ) :
    ∀ (d : ℕ) (hd : d ≤ k - 2) (w : Fin (k - d) ↪o Fin N),
      ¬ LeIterDownset n r d
          (seidenbergTupleMap k n r N hn Δ d hd (castOrderEmb (by omega) (orderEmbTail w))).1
          (seidenbergTupleMap k n r N hn Δ d hd (castOrderEmb (by omega) (orderEmbInit w))).1 := by
  intro d
  induction d with
  | zero =>
    intro h0 w hle
    let w' : Fin k ↪o Fin N := castOrderEmb (by omega) w
    let c : Fin r := Δ ⟨Finset.univ.image w', by
      rw [Finset.card_image_of_injective _ w'.injective, Finset.card_univ, Fintype.card_fin]⟩
    have havoid' : ¬ HasColorAvoidingTightPath k n 1 N Δ := by
      rwa [hasColorAvoidingTightPath_one_iff_hasMonoTightPath hn]
    have hlt := longestPathEnd_lt_of_extend (by omega : 2 ≤ k) hn (S := {c}) (s := 1)
      (by simp) havoid' w' (Finset.mem_singleton_self c)
    have hle_c := (leIterDownset_zero_iff.mp hle) c
    have hinit : castOrderEmb (by omega : k - 1 - 0 = k - 1)
        (castOrderEmb (by omega : (k - 0) - 1 = k - 1 - 0) (orderEmbInit w)) =
        orderEmbInit w' := by ext j; simp [w']
    have htail : castOrderEmb (by omega : k - 1 - 0 = k - 1)
        (castOrderEmb (by omega : (k - 0) - 1 = k - 1 - 0) (orderEmbTail w)) =
        orderEmbTail w' := by ext j; simp [w']
    change ((seidenbergTupleMap k n r N hn Δ 0 h0
      (castOrderEmb (by omega) (orderEmbTail w))).1 c).1 ≤
      ((seidenbergTupleMap k n r N hn Δ 0 h0
        (castOrderEmb (by omega) (orderEmbInit w))).1 c).1 at hle_c
    rw [seidenbergTupleMap_zero_apply, seidenbergTupleMap_zero_apply, hinit, htail] at hle_c
    omega
  | succ d ih =>
    intro hd w hle
    have h1 : 1 ≤ k - 1 - (d + 1) := by omega
    have h2 : k - 1 - d = (k - 1 - (d + 1)) + 1 := by omega
    let wt := castOrderEmb (by omega : (k - (d + 1)) - 1 = k - 1 - (d + 1)) (orderEmbTail w)
    let wi := castOrderEmb (by omega : (k - (d + 1)) - 1 = k - 1 - (d + 1)) (orderEmbInit w)
    have hw0_lt : w ⟨0, by omega⟩ < wt ⟨0, h1⟩ := by
      simp [wt, orderEmbTail_apply, w.strictMono (Fin.mk_lt_mk.mpr (by omega : 0 < 1))]
    have h_prepend_tail : prependOrderEmb h1 h2 (w ⟨0, by omega⟩) wt hw0_lt =
        castOrderEmb (by omega : (k - (d + 1)) = k - 1 - d) w := by
      ext i
      rcases eq_or_ne i.1 0 with hi0 | hine
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, prependOrderEmb_zero]
        exact congrArg (fun j ↦ (w j).1) (Fin.ext (by simp))
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, i.1 = m + 1 := Nat.exists_eq_succ_of_ne_zero hine
        have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext hm
        rw [hi_eq, prependOrderEmb_succ]; simp [wt, orderEmbTail_apply]
    let elem := seidenbergTupleMap k n r N hn Δ d (by omega)
      (castOrderEmb (by omega : (k - (d + 1)) = k - 1 - d) w)
    have helem_mem_tail : elem.1 ∈ (seidenbergTupleMap k n r N hn Δ (d + 1) hd wt).1 := by
      rw [mem_seidenbergTupleMap_succ_iff]
      refine ⟨elem.2, w ⟨0, by omega⟩, hw0_lt, ?_⟩
      rw [h_prepend_tail]; exact leIterDownset_refl d _
    have helem_mem_init : elem.1 ∈ (seidenbergTupleMap k n r N hn Δ (d + 1) hd wi).1 :=
      (leIterDownset_succ_iff.mp hle) helem_mem_tail
    rw [mem_seidenbergTupleMap_succ_iff] at helem_mem_init
    obtain ⟨_, b, hb, hle_b⟩ := helem_mem_init
    have hb_lt_w0 : b < w ⟨0, by omega⟩ := by simpa [wi, orderEmbInit_apply] using hb
    let z : Fin (k - d) ↪o Fin N :=
      prependOrderEmb (by omega : 1 ≤ k - (d + 1)) (by omega : k - d = (k - (d + 1)) + 1)
        b w hb_lt_w0
    have hz_tail : castOrderEmb (by omega : (k - d) - 1 = k - 1 - d) (orderEmbTail z) =
        castOrderEmb (by omega : (k - (d + 1)) = k - 1 - d) w := by
      ext i; simp only [castOrderEmb_apply, orderEmbTail_apply, prependOrderEmb_succ, z]
    have hz_init : castOrderEmb (by omega : (k - d) - 1 = k - 1 - d) (orderEmbInit z) =
        prependOrderEmb h1 h2 b wi hb := by
      ext i
      rcases eq_or_ne i.1 0 with hi0 | hine
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, prependOrderEmb_zero]; simp [z, orderEmbInit_apply, prependOrderEmb_zero]
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, i.1 = m + 1 := Nat.exists_eq_succ_of_ne_zero hine
        have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext hm
        rw [hi_eq, prependOrderEmb_succ]; simp [z, wi, orderEmbInit_apply, prependOrderEmb_succ]
    refine ih (by omega) z ?_; rw [hz_tail, hz_init]; exact hle_b

private def singletonEmb {N m : ℕ} (hm : m ≤ 1) (v : Fin N) : Fin m ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun _ ↦ v) fun a b hab ↦ by
    have := a.2; have := b.2; exfalso; exact absurd (show a.1 < b.1 from hab) (by omega)

private lemma singletonEmb_apply {N m : ℕ} (hm : m ≤ 1) (v : Fin N) (i : Fin m) :
    singletonEmb hm v i = v := rfl

private def twoTupleEmb {m N : ℕ} (hm : m = 2) {u v : Fin N} (huv : u < v) :
    Fin m ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun i ↦ if i.1 = 0 then u else v) fun a b hab ↦ by
    dsimp only; split_ifs with ha hb hb
    · omega
    · exact huv
    · omega
    · have := a.2; have := b.2; omega

private lemma twoTupleEmb_zero {m N : ℕ} (hm : m = 2) {u v : Fin N} (huv : u < v)
    (i : Fin m) (hi : i.1 = 0) : twoTupleEmb hm huv i = u := by
  change (if i.1 = 0 then u else v) = u; simp [hi]

private lemma twoTupleEmb_one {m N : ℕ} (hm : m = 2) {u v : Fin N} (huv : u < v)
    (i : Fin m) (hi : i.1 = 1) : twoTupleEmb hm huv i = v := by
  change (if i.1 = 0 then u else v) = v; simp [hi]

/-- Seidenberg reverse-recursive injection: if `Δ` avoids monochromatic tight monotone paths of
length `n`, then `Fin N` injects into `IterDownset n r (k - 2)`. -/
theorem exists_inj_iterDownset_of_not_hasMonoTightPath {k n r N : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r) (havoid : ¬ HasMonoTightPath k n N Δ) :
    ∃ f : Fin N → IterDownset n r (k - 2), Function.Injective f := by
  have hm1 : k - 1 - (k - 2) ≤ 1 := by omega
  let f : Fin N → IterDownset n r (k - 2) := fun v ↦
    seidenbergTupleMap k n r N hn Δ (k - 2) le_rfl (singletonEmb hm1 v)
  have hcontra : ∀ {u v : Fin N}, u < v → f u = f v → False := fun {u v} hlt huv ↦ by
    let w := twoTupleEmb (by omega : k - (k - 2) = 2) hlt
    have hw_init : castOrderEmb (by omega : (k - (k - 2)) - 1 = k - 1 - (k - 2))
        (orderEmbInit w) = singletonEmb hm1 u := by
      ext i; have hi : i.1 = 0 := by omega
      simp only [castOrderEmb_apply, orderEmbInit_apply, singletonEmb_apply]
      exact congrArg Fin.val (twoTupleEmb_zero _ hlt ⟨(Fin.cast _ i).1, by omega⟩ (by simp [hi]))
    have hw_tail : castOrderEmb (by omega : (k - (k - 2)) - 1 = k - 1 - (k - 2))
        (orderEmbTail w) = singletonEmb hm1 v := by
      ext i; have hi : i.1 = 0 := by omega
      simp only [castOrderEmb_apply, orderEmbTail_apply, singletonEmb_apply]
      exact congrArg Fin.val
        (twoTupleEmb_one _ hlt ⟨(Fin.cast _ i).1 + 1, by omega⟩ (by simp [hi]))
    refine not_seidenbergTupleMap_tail_le_init k n r N hk hn Δ havoid (k - 2) le_rfl w ?_
    rw [hw_init, hw_tail]; change LeIterDownset n r (k - 2) (f v).1 (f u).1
    rw [huv]; exact leIterDownset_refl (k - 2) _
  refine ⟨f, fun u v huv ↦ ?_⟩
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact (hcontra hlt huv).elim
  · rfl
  · exact (hcontra hgt huv.symm).elim

/-- Upper bound for `k = 3, r = 2` via Seidenberg's injection: any `2`-coloring of `Fin N`
avoiding monochromatic length-`n` tight paths satisfies `N ≤ (2 * n).choose n`. -/
theorem card_le_choose_of_not_hasMonoTightPath_three {n N : ℕ} (hn : 1 ≤ n)
    {Δ : {e : Finset (Fin N) // e.card = 3} → Fin 2} (havoid : ¬ HasMonoTightPath 3 n N Δ) :
    N ≤ (2 * n).choose n := by
  obtain ⟨f, hf⟩ := exists_inj_iterDownset_of_not_hasMonoTightPath (by decide : 3 ≤ 3) hn Δ havoid
  have hle : N ≤ Fintype.card (IterDownset n 2 (3 - 2)) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  exact hle.trans_eq (card_downset_finTwo n)

private lemma iterExpTwo_nat_pos (d : ℕ) {z : ℕ} (hz : 1 ≤ z) : 0 < Nat.iterExpTwo d z := by
  induction d with
  | zero => rw [Nat.iterExpTwo_zero]; exact hz
  | succ d ih => rw [Nat.iterExpTwo_succ]; exact Nat.pos_of_ne_zero (by positivity)

/-- Tower upper bound via Seidenberg's injection: for `3 ≤ k`, `2 ≤ r`, and `1 ≤ n`, any
`r`-coloring of `Fin N` avoiding monochromatic length-`n` tight paths satisfies
`N < Nat.iterExpTwo (k - 2) (2 * n ^ (r - 1))`. -/
theorem card_lt_iterExpTwo_of_not_hasMonoTightPath {k n r N : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r)
    (hn : 1 ≤ n) {Δ : {e : Finset (Fin N) // e.card = k} → Fin r}
    (havoid : ¬ HasMonoTightPath k n N Δ) :
    N < Nat.iterExpTwo (k - 2) (2 * n ^ (r - 1)) := by
  obtain ⟨f, hf⟩ := exists_inj_iterDownset_of_not_hasMonoTightPath hk hn Δ havoid
  have h1 : N ≤ Fintype.card (IterDownset n r (k - 2)) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have h2 := card_iterDownset_le n r (k - 2) hr hn (by omega)
  have hpos := iterExpTwo_nat_pos (k - 2) (z := 2 * n ^ (r - 1))
    (by have : 1 ≤ n ^ (r - 1) := Nat.one_le_pow _ _ hn; omega)
  have hlt : Nat.iterExpTwo (k - 2) (2 * n ^ (r - 1)) / 2 <
      Nat.iterExpTwo (k - 2) (2 * n ^ (r - 1)) := by omega
  exact lt_of_le_of_lt (h1.trans h2) hlt

/-- Ordering all `(2 * n).choose n` down-sets of `Fin 2 → Fin n` by nondecreasing cardinality
produces a `1`-increasing sequence of length `(2 * n).choose n` in
`IterPowerset (Fin 2 → Fin n) 1`. -/
theorem exists_isSIncreasing_downset_finTwo (n : ℕ) :
    ∃ f : Fin ((2 * n).choose n) → IterPowerset (Fin 2 → Fin n) 1,
      IsSIncreasing 3 n 2 1 ((2 * n).choose n) f := by
  classical
  let e := Fintype.equivFin (IterDownset n 2 1)
  let key : IterDownset n 2 1 → ℕ ×ₗ ℕ := fun D ↦ toLex (D.1.card, (e D).1)
  have hkey_inj : Function.Injective key := fun A B h ↦ by
    have h1 := congrArg (fun p : ℕ ×ₗ ℕ ↦ (ofLex p).2) h
    exact e.injective (Fin.ext h1)
  let r : IterDownset n 2 1 → IterDownset n 2 1 → Prop := fun A B ↦ key A ≤ key B
  have : IsTrans (IterDownset n 2 1) r := ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  have : Std.Antisymm r := ⟨fun _ _ h1 h2 ↦ hkey_inj (le_antisymm h1 h2)⟩
  have : Std.Total r := ⟨fun _ _ ↦ le_total _ _⟩
  let L : List (IterDownset n 2 1) := (Finset.univ : Finset (IterDownset n 2 1)).sort r
  have hlen : L.length = (2 * n).choose n := by
    simp only [L, Finset.length_sort, Finset.card_univ, card_downset_finTwo]
  let f : Fin ((2 * n).choose n) → IterPowerset (Fin 2 → Fin n) 1 :=
    fun i ↦ (L[i.1]'(by omega)).1
  refine ⟨f, isSIncreasing_iff.mpr fun i j hij ↦ ?_⟩
  change SLess n 2 1 (0 + 1) (f i) (f j); rw [sLess_succ_iff]
  let A : IterDownset n 2 1 := L[i.1]'(by omega)
  let B : IterDownset n 2 1 := L[j.1]'(by omega)
  have hpair : r A B := by
    have hp := Finset.pairwise_sort (Finset.univ : Finset (IterDownset n 2 1)) r
    change List.Pairwise r L at hp
    exact hp.rel_get_of_lt (a := ⟨i.1, by omega⟩) (b := ⟨j.1, by omega⟩) hij
  have hcard_le : A.1.card ≤ B.1.card := by
    rcases Prod.Lex.le_iff.mp hpair with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hne : A ≠ B := by
    have hnd := Finset.sort_nodup (Finset.univ : Finset (IterDownset n 2 1)) r
    change L.Nodup at hnd
    exact hnd.get_inj_iff.ne.mpr (Fin.ext_iff.ne.mpr (by dsimp; exact Fin.val_ne_of_ne hij.ne))
  have hnsub : ¬ (B.1 ⊆ A.1) := fun hsub ↦
    hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard_le).symm)
  obtain ⟨y, hyB, hyA⟩ := Finset.not_subset.mp hnsub
  refine ⟨y, hyB, fun x hxA ↦ ?_⟩
  rw [sLess_zero_iff]
  have hnle : ¬ (y ≤ x) := fun hyx ↦
    hyA ((isIterDownset_succ_iff.mp A.2).2 trivial (leIterDownset_zero_iff.mpr hyx) hxA)
  obtain ⟨l, hl⟩ := not_forall.mp hnle
  exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, not_le.mp hl⟩⟩

end SeidenbergInjection

end Papers.arxiv_2411_19823
