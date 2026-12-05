module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower bounds for set-blocked
   clauses proofs", arXiv:2401.11266, https://arxiv.org/abs/2401.11266. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11266.Restrictions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for the Bit Pigeonhole Principle (`BPHP_n`)

This module formalizes Section 3 (`sec:lower-bound-for-BPHP`) and Theorem 1 (`thm:SBC-lower-bound`,
`main.tex:379-382`) of Emre Yolcu, "Lower bounds for set-blocked clauses proofs"
(`arXiv:2401.11266`).

## Main definitions

* `bphpVar`, `bphpClause`, `bphpPow`, `bphp`: the bit pigeonhole principle `BPHP_n` for powers of
  two `n = 2^k` and general `n ≥ 2` (`main.tex:670-693`, Footnote 5).
* `pigeonsMentioned`, `pigeonWidth`, `proofPigeonWidth`: pigeon-width of clauses and proofs
  (`main.tex:695-700`, `main.tex:745-746`).
* `PartialMatching`: partial matchings of pigeons to holes (`main.tex:735-739`).

## Main results

* `resolution_width_lower_bound_bphp`: Lemma `thm:resolution-width-lower-bound-for-BPHP`
  (`main.tex:748-752`, [BT21, Lemma 5.2]), proved directly under standard Lean axioms.
* `sbc_width_lower_bound_bphp`: Lemma `thm:SBC-width-lower-bound-for-BPHP` (`main.tex:758-761`).
* `sbc_size_lower_bound_bphpPow`: Theorem `thm:SBC-size-lower-bound-for-BPHP` (`main.tex:792-794`).
* `sbc_lower_bound_bphp`: Theorem `thm:SBC-lower-bound` (`main.tex:379-382`) for general `n ≥ 2`,
  including polynomial variable and clause counts (`main.tex:367-368`).
-/

public section

namespace Papers.arxiv_2401_11266

open Cslib.Logic.PL Finset

section BPHPDefinition

/-- Variable encoding `p^x_l` for pigeon `x ∈ Fin (2^k + 1)` and bit `l ∈ Fin k` into `ℕ`. -/
def bphpVar (k : ℕ) (x : Fin (2 ^ k + 1)) (l : Fin k) : ℕ :=
  x.val * k + l.val

lemma bphpVar_lt (k : ℕ) (x : Fin (2 ^ k + 1)) (l : Fin k) :
    bphpVar k x l < (2 ^ k + 1) * k := by
  unfold bphpVar
  have h1 : (x.val + 1) * k ≤ (2 ^ k + 1) * k := Nat.mul_le_mul_right k x.isLt
  have h2 : x.val * k + l.val < (x.val + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left l.isLt _
  exact lt_of_lt_of_le h2 h1

lemma bphpVar_injective (k : ℕ) :
    Function.Injective (fun p : Fin (2 ^ k + 1) × Fin k => bphpVar k p.1 p.2) := by
  rintro ⟨x₁, l₁⟩ ⟨x₂, l₂⟩ heq
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 l₁
  unfold bphpVar at heq
  have hdiv : (x₁.val * k + l₁.val) / k = (x₂.val * k + l₂.val) / k := congrArg (· / k) heq
  have hmod : (x₁.val * k + l₁.val) % k = (x₂.val * k + l₂.val) % k := congrArg (· % k) heq
  have hdiv1 : (x₁.val * k + l₁.val) / k = x₁.val := by
    rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt l₁.isLt, Nat.add_zero]
  have hdiv2 : (x₂.val * k + l₂.val) / k = x₂.val := by
    rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt l₂.isLt, Nat.add_zero]
  rw [hdiv1, hdiv2] at hdiv
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l₁.isLt,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l₂.isLt] at hmod
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

lemma bphpVar_inj {k : ℕ} {x₁ x₂ : Fin (2 ^ k + 1)} {l₁ l₂ : Fin k}
    (h : bphpVar k x₁ l₁ = bphpVar k x₂ l₂) : x₁ = x₂ ∧ l₁ = l₂ :=
  Prod.mk.inj (bphpVar_injective k (a₁ := (x₁, l₁)) (a₂ := (x₂, l₂)) h)

private lemma card_holes (k : ℕ) : Fintype.card (Fin k → Bool) = 2 ^ k := by
  rw [Fintype.card_pi]
  simp

/-- The `BPHP_{2^k}` clause asserting that pigeons `x` and `y` do not both occupy hole `h`. -/
def bphpClause (k : ℕ) (x y : Fin (2 ^ k + 1)) (h : Fin k → Bool) : Finset (Literal ℕ) :=
  (univ.image fun l : Fin k => (bphpVar k x l, !h l)) ∪
    (univ.image fun l : Fin k => (bphpVar k y l, !h l))

lemma mem_bphpClause {k : ℕ} {x y : Fin (2 ^ k + 1)} {h : Fin k → Bool} {lit : Literal ℕ} :
    lit ∈ bphpClause k x y h ↔
      (∃ l : Fin k, (bphpVar k x l, !h l) = lit) ∨
      (∃ l : Fin k, (bphpVar k y l, !h l) = lit) := by
  simp [bphpClause]

lemma isNontaut_bphpClause (k : ℕ) (x y : Fin (2 ^ k + 1)) (h : Fin k → Bool) :
    IsNontaut (bphpClause k x y h) := by
  rw [isNontaut_iff]
  intro lit hlit hlitn
  rcases mem_bphpClause.mp hlit with ⟨l₁, rfl⟩ | ⟨l₁, rfl⟩ <;>
    rcases mem_bphpClause.mp hlitn with ⟨l₂, heq⟩ | ⟨l₂, heq⟩
  · obtain ⟨-, rfl⟩ := bphpVar_inj (Prod.mk.inj heq).1
    have hb := (Prod.mk.inj heq).2
    simp at hb
  · obtain ⟨-, rfl⟩ := bphpVar_inj (Prod.mk.inj heq).1
    have hb := (Prod.mk.inj heq).2
    simp at hb
  · obtain ⟨-, rfl⟩ := bphpVar_inj (Prod.mk.inj heq).1
    have hb := (Prod.mk.inj heq).2
    simp at hb
  · obtain ⟨-, rfl⟩ := bphpVar_inj (Prod.mk.inj heq).1
    have hb := (Prod.mk.inj heq).2
    simp at hb

/-- The bit pigeonhole principle `BPHP_{2^k}` (`main.tex:680-685`). -/
def bphpPow (k : ℕ) : ClauseSet ℕ :=
  (((univ : Finset (Fin (2 ^ k + 1))).offDiag) ×ˢ (univ : Finset (Fin k → Bool))).image
    fun p => bphpClause k p.1.1 p.1.2 p.2

/-- General bit pigeonhole principle `BPHP_n` for `n ≥ 2` (`main.tex:688-691`, Footnote 5):
identical to `BPHP_m` where `m` is the largest power of two not exceeding `n`. -/
def bphp (n : ℕ) : ClauseSet ℕ :=
  bphpPow (max 1 (Nat.log 2 n))

lemma bphp_two_pow {k : ℕ} (hk : 1 ≤ k) : bphp (2 ^ k) = bphpPow k := by
  simp [bphp, Nat.log_pow (by norm_num : 1 < 2), hk]

lemma bphp_eq_bphpPow_log {n : ℕ} (hn : 2 ≤ n) : bphp n = bphpPow (Nat.log 2 n) := by
  have hlog1 : 1 ≤ Nat.log 2 n := by
    have hle := Nat.log_mono_right (b := 2) hn
    have h2 : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by norm_num) 1
    omega
  simp [bphp, max_eq_right hlog1]

lemma mem_bphpPow {k : ℕ} {C : Finset (Literal ℕ)} :
    C ∈ bphpPow k ↔
      ∃ x y : Fin (2 ^ k + 1), x ≠ y ∧ ∃ h : Fin k → Bool, bphpClause k x y h = C := by
  simp only [bphpPow, mem_image, mem_product, mem_offDiag, mem_univ, true_and, and_true,
    Prod.exists]
  constructor
  · rintro ⟨x, y, h, hxy, rfl⟩
    exact ⟨x, y, hxy, h, rfl⟩
  · rintro ⟨x, y, hxy, h, rfl⟩
    exact ⟨x, y, h, hxy, rfl⟩

lemma isNontautFormula_bphpPow (k : ℕ) : IsNontautFormula (bphpPow k) := by
  rw [isNontautFormula_iff]
  intro C hC
  obtain ⟨x, y, -, h, rfl⟩ := mem_bphpPow.mp hC
  exact isNontaut_bphpClause k x y h

lemma isNontautFormula_bphp (n : ℕ) : IsNontautFormula (bphp n) :=
  isNontautFormula_bphpPow _

/-- `BPHP_{2^k}` is unsatisfiable for every `k ≥ 1`. -/
theorem not_formulaSat_bphpPow {k : ℕ} (_hk : 1 ≤ k) : ¬ FormulaSat (bphpPow k) := by
  intro hsat
  obtain ⟨σ, hσ⟩ := formulaSat_iff.mp hsat
  let f : Fin (2 ^ k + 1) → (Fin k → Bool) := fun x l => σ (bphpVar k x l)
  have hlt : Fintype.card (Fin k → Bool) < Fintype.card (Fin (2 ^ k + 1)) := by
    rw [card_holes, Fintype.card_fin]
    omega
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hmem : bphpClause k x y (f x) ∈ bphpPow k :=
    mem_bphpPow.mpr ⟨x, y, hxy, f x, rfl⟩
  obtain ⟨lit, hlit, hsatl⟩ := hσ _ hmem
  rcases mem_bphpClause.mp hlit with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · have hval : σ (bphpVar k x l) = f x l := rfl
    rw [hval] at hsatl
    cases f x l <;> simp at hsatl
  · have hval : σ (bphpVar k y l) = f x l := by
      change f y l = f x l
      rw [hfxy]
    rw [hval] at hsatl
    cases f x l <;> simp at hsatl

lemma not_formulaSat_bphp (n : ℕ) : ¬ FormulaSat (bphp n) :=
  not_formulaSat_bphpPow (le_max_left 1 _)

lemma empty_notMem_bphpPow {k : ℕ} (hk : 1 ≤ k) : (∅ : Finset (Literal ℕ)) ∉ bphpPow k := by
  intro hem
  obtain ⟨x, y, -, h, heq⟩ := mem_bphpPow.mp hem
  have hmem : (bphpVar k x ⟨0, hk⟩, !h ⟨0, hk⟩) ∈ bphpClause k x y h :=
    mem_bphpClause.mpr (Or.inl ⟨⟨0, hk⟩, rfl⟩)
  rw [heq] at hmem
  simp at hmem

lemma varsFormula_bphpPow {k : ℕ} (hk : 1 ≤ k) :
    varsFormula (bphpPow k) = Finset.range ((2 ^ k + 1) * k) := by
  ext v
  simp only [mem_varsFormula, mem_range]
  constructor
  · rintro ⟨C, hC, hvC⟩
    obtain ⟨x, y, -, h, rfl⟩ := mem_bphpPow.mp hC
    obtain ⟨b, hb⟩ := mem_varsClause.mp hvC
    rcases mem_bphpClause.mp hb with ⟨l, heq⟩ | ⟨l, heq⟩
    · rw [← (Prod.mk.inj heq).1]
      exact bphpVar_lt k x l
    · rw [← (Prod.mk.inj heq).1]
      exact bphpVar_lt k y l
  · intro hv
    have hkpos : 0 < k := by omega
    let x : Fin (2 ^ k + 1) := ⟨v / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let l : Fin k := ⟨v % k, Nat.mod_lt v hkpos⟩
    have hv_eq : bphpVar k x l = v := by
      unfold bphpVar
      have := Nat.div_add_mod v k
      rw [mul_comm]
      exact this
    let y : Fin (2 ^ k + 1) := ⟨(x.val + 1) % (2 ^ k + 1), Nat.mod_lt _ (by positivity)⟩
    have hxy : x ≠ y := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [y] at hval
      have hge2 : 2 ≤ 2 ^ k + 1 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        omega
      by_cases hlast : x.val + 1 < 2 ^ k + 1
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have hxeq : x.val = 2 ^ k := by omega
        rw [hxeq, Nat.mod_self] at hval
        omega
    refine ⟨bphpClause k x y (fun _ => false), mem_bphpPow.mpr ⟨x, y, hxy, fun _ => false, rfl⟩, ?_⟩
    exact mem_varsClause.mpr ⟨true, mem_bphpClause.mpr (Or.inl ⟨l, by simp [hv_eq]⟩)⟩

lemma card_varsFormula_bphpPow {k : ℕ} (hk : 1 ≤ k) :
    (varsFormula (bphpPow k)).card = (2 ^ k + 1) * k := by
  rw [varsFormula_bphpPow hk, Finset.card_range]

lemma card_bphpPow_le (k : ℕ) : (bphpPow k).card ≤ (2 ^ k + 1) ^ 2 * 2 ^ k := by
  unfold bphpPow
  calc ((univ.offDiag ×ˢ (univ : Finset (Fin k → Bool))).image _).card
      ≤ (univ.offDiag ×ˢ (univ : Finset (Fin k → Bool))).card := Finset.card_image_le
    _ = (univ : Finset (Fin (2 ^ k + 1))).offDiag.card *
          (univ : Finset (Fin k → Bool)).card := Finset.card_product _ _
    _ ≤ ((2 ^ k + 1) * (2 ^ k + 1)) * 2 ^ k := by
        have h1 : (univ : Finset (Fin (2 ^ k + 1))).offDiag.card ≤ (2 ^ k + 1) * (2 ^ k + 1) := by
          rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
          exact Nat.sub_le _ _
        have h2 : (univ : Finset (Fin k → Bool)).card = 2 ^ k := by
          rw [Finset.card_univ, card_holes]
        rw [h2]
        exact Nat.mul_le_mul_right _ h1
    _ = (2 ^ k + 1) ^ 2 * 2 ^ k := by ring

end BPHPDefinition

/-! ### Pigeon-width and Partial Matchings -/

section PigeonWidthAndMatchings

/-- Whether a clause `C` mentions pigeon `x` in `BPHP_{2^k}` (`main.tex:697-698`). -/
def mentionsPigeon (k : ℕ) (C : Finset (Literal ℕ)) (x : Fin (2 ^ k + 1)) : Prop :=
  ∃ l : Fin k, ∃ b : Bool, (bphpVar k x l, b) ∈ C

/-- Decidability of `mentionsPigeon`. -/
instance instDecidableMentionsPigeon (k : ℕ) (C : Finset (Literal ℕ)) (x : Fin (2 ^ k + 1)) :
    Decidable (mentionsPigeon k C x) :=
  inferInstanceAs (Decidable (∃ l : Fin k, ∃ b : Bool, (bphpVar k x l, b) ∈ C))

/-- The set of pigeons mentioned by clause `C`. -/
def pigeonsMentioned (k : ℕ) (C : Finset (Literal ℕ)) : Finset (Fin (2 ^ k + 1)) :=
  univ.filter (mentionsPigeon k C)

/-- The pigeon-width of a clause `C` (`main.tex:695-696`). -/
def pigeonWidth (k : ℕ) (C : Finset (Literal ℕ)) : ℕ :=
  (pigeonsMentioned k C).card

/-- The pigeon-width of a proof: maximum pigeon-width of any clause in it (`main.tex:745-746`). -/
def proofPigeonWidth (k : ℕ) (pf : List (ClauseSet ℕ)) : ℕ :=
  pf.foldr (fun Φ acc => max (Φ.sup (pigeonWidth k)) acc) 0

lemma mem_pigeonsMentioned {k : ℕ} {C : Finset (Literal ℕ)} {x : Fin (2 ^ k + 1)} :
    x ∈ pigeonsMentioned k C ↔ ∃ l : Fin k, ∃ b : Bool, (bphpVar k x l, b) ∈ C := by
  simp [pigeonsMentioned, mentionsPigeon]

lemma pigeonWidth_mono {k : ℕ} {C D : Finset (Literal ℕ)} (h : C ⊆ D) :
    pigeonWidth k C ≤ pigeonWidth k D := by
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨l, b, hlb⟩ := mem_pigeonsMentioned.mp hx
  exact mem_pigeonsMentioned.mpr ⟨l, b, h hlb⟩

lemma pigeonWidth_bphpClause_le (k : ℕ) (x y : Fin (2 ^ k + 1)) (h : Fin k → Bool) :
    pigeonWidth k (bphpClause k x y h) ≤ 2 := by
  have hsub : pigeonsMentioned k (bphpClause k x y h) ⊆ {x, y} := by
    intro z hz
    obtain ⟨l, b, hlb⟩ := mem_pigeonsMentioned.mp hz
    rcases mem_bphpClause.mp hlb with ⟨l', heq⟩ | ⟨l', heq⟩
    · have hzx : x = z := (bphpVar_inj (Prod.mk.inj heq).1).1
      simp [hzx]
    · have hzy : y = z := (bphpVar_inj (Prod.mk.inj heq).1).1
      simp [hzy]
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

lemma pigeonWidth_le_proofPigeonWidth {k : ℕ} {pf : List (ClauseSet ℕ)}
    {Φ : ClauseSet ℕ} (hΦ : Φ ∈ pf) {C : Finset (Literal ℕ)} (hC : C ∈ Φ) :
    pigeonWidth k C ≤ proofPigeonWidth k pf := by
  induction pf with
  | nil => simp at hΦ
  | cons A rest ih =>
    simp only [proofPigeonWidth, List.foldr_cons]
    rcases List.mem_cons.mp hΦ with rfl | hmem
    · exact le_trans (Finset.le_sup (f := pigeonWidth k) hC) (le_max_left _ _)
    · exact le_trans (ih hmem) (le_max_right _ _)

lemma proofPigeonWidth_le_iff {k : ℕ} {pf : List (ClauseSet ℕ)} {w : ℕ} :
    proofPigeonWidth k pf ≤ w ↔ ∀ Φ ∈ pf, ∀ C ∈ Φ, pigeonWidth k C ≤ w := by
  constructor
  · intro h Φ hΦ C hC
    exact (pigeonWidth_le_proofPigeonWidth hΦ hC).trans h
  · intro h
    induction pf with
    | nil => simp [proofPigeonWidth]
    | cons A rest ih =>
      simp only [proofPigeonWidth, List.foldr_cons, max_le_iff]
      exact ⟨Finset.sup_le fun C hC => h A List.mem_cons_self C hC,
        ih fun Φ hΦ C hC => h Φ (List.mem_cons_of_mem _ hΦ) C hC⟩

/-- A partial matching of pigeons in `Fin (2^k + 1)` to holes in `Fin k → Bool`
(`main.tex:735-739`). -/
@[ext] structure PartialMatching (k : ℕ) where
  /-- Partial assignment mapping each matched pigeon to a hole. -/
  matchMap : Fin (2 ^ k + 1) → Option (Fin k → Bool)
  /-- Distinct matched pigeons occupy distinct holes. -/
  inj : ∀ x y h, matchMap x = some h → matchMap y = some h → x = y

/-- The set of pigeons matched by `ρ`. -/
def PartialMatching.dom {k : ℕ} (ρ : PartialMatching k) : Finset (Fin (2 ^ k + 1)) :=
  univ.filter fun x => (ρ.matchMap x).isSome

/-- The number of pigeons matched by `ρ`. -/
def PartialMatching.size {k : ℕ} (ρ : PartialMatching k) : ℕ :=
  ρ.dom.card

/-- The set of holes occupied by `ρ`. -/
def PartialMatching.range {k : ℕ} (ρ : PartialMatching k) : Finset (Fin k → Bool) :=
  univ.filter fun h => ∃ x, ρ.matchMap x = some h

lemma PartialMatching.mem_dom {k : ℕ} {ρ : PartialMatching k} {x : Fin (2 ^ k + 1)} :
    x ∈ ρ.dom ↔ ∃ h, ρ.matchMap x = some h := by
  simp [PartialMatching.dom, Option.isSome_iff_exists]

lemma PartialMatching.card_dom {k : ℕ} (ρ : PartialMatching k) :
    ρ.dom.card = ρ.size := by rfl

lemma PartialMatching.card_range {k : ℕ} (ρ : PartialMatching k) :
    ρ.range.card = ρ.size := by
  classical
  have hbij : ρ.range = ρ.dom.biUnion fun x => (ρ.matchMap x).toFinset := by
    ext h
    simp only [PartialMatching.range, mem_filter, mem_univ, true_and, mem_biUnion,
      Option.mem_toFinset, PartialMatching.mem_dom]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, ⟨h, hx⟩, hx⟩
    · rintro ⟨x, -, hx⟩
      exact ⟨x, hx⟩
  rw [hbij, Finset.card_biUnion]
  · have hsum_one : ∑ x ∈ ρ.dom, (ρ.matchMap x).toFinset.card = ∑ _x ∈ ρ.dom, 1 :=
      Finset.sum_congr rfl fun x hx => by
        obtain ⟨h, hh⟩ := PartialMatching.mem_dom.mp hx
        simp [hh]
    rw [hsum_one, Finset.sum_const, smul_eq_mul, mul_one]; rfl
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro h hx hy
    rw [Option.mem_toFinset] at hx hy
    exact hxy (ρ.inj x y h hx hy)

/-- The propositional partial assignment induced by a partial matching `ρ` (`main.tex:735-739`). -/
def PartialMatching.toAssign {k : ℕ} (hk : 1 ≤ k) (ρ : PartialMatching k) : PartialAssign ℕ :=
  fun v =>
    if hv : v < (2 ^ k + 1) * k then
      let x : Fin (2 ^ k + 1) := ⟨v / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let l : Fin k := ⟨v % k, Nat.mod_lt v (by omega)⟩
      (ρ.matchMap x).map fun h => h l
    else
      none

lemma PartialMatching.toAssign_bphpVar {k : ℕ} (hk : 1 ≤ k) (ρ : PartialMatching k)
    (x : Fin (2 ^ k + 1)) (l : Fin k) :
    ρ.toAssign hk (bphpVar k x l) = (ρ.matchMap x).map fun h => h l := by
  have hlt := bphpVar_lt k x l
  have hkpos : 0 < k := by omega
  simp only [PartialMatching.toAssign, hlt, ↓reduceDIte]
  have hdiv : bphpVar k x l / k = x.val := by
    unfold bphpVar
    rw [mul_comm x.val k, Nat.mul_add_div hkpos, Nat.div_eq_of_lt l.isLt, Nat.add_zero]
  have hmod : bphpVar k x l % k = l.val := by
    unfold bphpVar
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l.isLt]
  have hx : (⟨bphpVar k x l / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin (2 ^ k + 1)) =
      x := Fin.ext hdiv
  have hl : (⟨bphpVar k x l % k, Nat.mod_lt _ hkpos⟩ : Fin k) = l := Fin.ext hmod
  rw [hx, hl]

/-- `τ` extends `ρ` as a partial matching. -/
def PartialMatching.Extends {k : ℕ} (ρ τ : PartialMatching k) : Prop :=
  ∀ x h, ρ.matchMap x = some h → τ.matchMap x = some h

/-- A partial matching `τ` falsifies every literal of clause `C`. -/
def PartialMatching.FalsifiesClause {k : ℕ} (hk : 1 ≤ k) (τ : PartialMatching k)
    (C : Finset (Literal ℕ)) : Prop :=
  ∀ l ∈ C, τ.toAssign hk l.1 = some (!l.2)

/-- Restrict a partial matching `τ` to a subset of pigeons `S`. -/
def PartialMatching.restrictTo {k : ℕ} (τ : PartialMatching k) (S : Finset (Fin (2 ^ k + 1))) :
    PartialMatching k where
  matchMap x := if x ∈ S then τ.matchMap x else none
  inj x y h hx hy := by
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · simp only [hxS, ↓reduceIte] at hx
      simp only [hyS, ↓reduceIte] at hy
      exact τ.inj x y h hx hy
    · simp only [hyS, ↓reduceIte] at hy; cases hy
    · simp only [hxS, ↓reduceIte] at hx; cases hx
    · simp only [hxS, ↓reduceIte] at hx; cases hx

/-- Extend a partial matching `τ` by matching an unmatched pigeon `x` to an unused hole `h`. -/
def PartialMatching.extend {k : ℕ} (τ : PartialMatching k) (x : Fin (2 ^ k + 1))
    (h : Fin k → Bool) (hh : h ∉ τ.range) : PartialMatching k where
  matchMap z := if z = x then some h else τ.matchMap z
  inj z₁ z₂ h' h₁ h₂ := by
    by_cases hz₁ : z₁ = x <;> by_cases hz₂ : z₂ = x
    · exact hz₁.trans hz₂.symm
    · simp only [hz₁, ↓reduceIte, Option.some.injEq] at h₁
      simp only [hz₂, ↓reduceIte] at h₂
      subst h₁
      exact absurd (mem_filter.mpr ⟨mem_univ _, z₂, h₂⟩) hh
    · simp only [hz₁, ↓reduceIte] at h₁
      simp only [hz₂, ↓reduceIte, Option.some.injEq] at h₂
      subst h₂
      exact absurd (mem_filter.mpr ⟨mem_univ _, z₁, h₁⟩) hh
    · simp only [hz₁, hz₂, ↓reduceIte] at h₁ h₂
      exact τ.inj z₁ z₂ h' h₁ h₂

end PigeonWidthAndMatchings

/-! ### Lemma `thm:resolution-width-lower-bound-for-BPHP` ([BT21, Lemma 5.2], `main.tex:748-752`) -/

section ResolutionWidthBPHP

/-- **Lemma `thm:resolution-width-lower-bound-for-BPHP`** (`main.tex:748-752`, [BT21, Lemma 5.2]):
If `ρ` is a partial matching of `m` pigeons to holes, then every resolution proof of
`(BPHP_{2^k})|_ρ` has pigeon-width at least `2^k - m`. -/
theorem resolution_width_lower_bound_bphp {k : ℕ} (hk : 1 ≤ k) (ρ : PartialMatching k)
    {pf : List (ClauseSet ℕ)} (hpf : IsResProof (restrictFormula (ρ.toAssign hk) (bphpPow k)) pf) :
    2 ^ k - ρ.size ≤ proofPigeonWidth k pf := by
  by_contra hlt_w
  push Not at hlt_w
  -- Restrict `pf` to variables in `(BPHP_{2^k})|_ρ` while preserving the pigeon-width bound.
  set Γρ := restrictFormula (ρ.toAssign hk) (bphpPow k)
  let α : PartialAssign ℕ := fun v => if v ∈ varsFormula Γρ then none else some true
  have hΓeq : restrictFormula α Γρ = Γρ :=
    restrictFormula_eq_self fun v hv => by simp only [α, hv, ↓reduceIte]
  obtain ⟨pf', hpf', -, hsub⟩ := hpf.restrict α
  rw [hΓeq] at hpf'
  obtain ⟨cs, rfl, -, hderiv, hbot⟩ := (isResProof_iff.mp hpf').exists_trace
  have hpf'_vars : ∀ D ∈ Γρ ∪ cs.toFinset, varsClause D ⊆ varsFormula (bphpPow k) := by
    intro D hD v hv
    have hΦ : Γρ ∪ cs.toFinset ∈ traceOfClauses Γρ cs :=
      mem_traceOfClauses_iff.mpr ⟨cs.length, le_rfl, by simp⟩
    obtain ⟨C, -, hunsat, hDC⟩ := hsub _ hΦ D hD
    obtain ⟨b, hvb⟩ := mem_varsClause.mp hv
    obtain ⟨hvbC, hne⟩ := mem_restrictClause.mp (hDC hvb)
    have hvΓρ : v ∈ varsFormula Γρ := by
      by_contra hvnot
      have hαv : α v = some true := by simp only [α, hvnot, ↓reduceIte]
      cases b
      · simp [hαv] at hne
      · exact hunsat (satisfiesClause_iff.mpr ⟨(v, true), hvbC, satisfiesLit_iff.mpr hαv⟩)
    obtain ⟨E, hE, hvE⟩ := mem_varsFormula.mp hvΓρ
    obtain ⟨B, hB, -, rfl⟩ := mem_restrictFormula.mp hE
    exact mem_varsFormula.mpr ⟨B, hB, varsClause_mono (restrictClause_subset _ _) hvE⟩
  have hpf'_width : ∀ D ∈ Γρ ∪ cs.toFinset, pigeonWidth k D < 2 ^ k - ρ.size := by
    intro D hD
    have hΦ : Γρ ∪ cs.toFinset ∈ traceOfClauses Γρ cs :=
      mem_traceOfClauses_iff.mpr ⟨cs.length, le_rfl, by simp⟩
    obtain ⟨C, hClast, -, hDC⟩ := hsub _ hΦ D hD
    have hle1 : pigeonWidth k D ≤ pigeonWidth k C :=
      pigeonWidth_mono (hDC.trans (restrictClause_subset α C))
    have hle2 : pigeonWidth k C ≤ proofPigeonWidth k pf :=
      pigeonWidth_le_proofPigeonWidth (List.getLast_mem _) hClast
    omega
  -- Key invariant: no clause derived in `pf'` is falsified by any partial matching extending `ρ`.
  have hbase : ∀ D ∈ Γρ, ∀ τ : PartialMatching k, ρ.Extends τ → ¬ τ.FalsifiesClause hk D := by
    intro D hD τ hExt hFal
    obtain ⟨C, hCbphp, hρunsat, rfl⟩ := mem_restrictFormula.mp hD
    obtain ⟨x, y, hxy, h, rfl⟩ := mem_bphpPow.mp hCbphp
    have hmap_eq : ∀ z : Fin (2 ^ k + 1),
        (∀ l : Fin k, (bphpVar k z l, !h l) ∈ bphpClause k x y h) →
        τ.matchMap z = some h := by
      intro z hz
      cases hρz : ρ.matchMap z with
      | some hz_hole =>
        have hhz : hz_hole = h := by
          funext l
          by_contra hne
          have hsat : SatisfiesLit (ρ.toAssign hk) (bphpVar k z l, !h l) := by
            rw [satisfiesLit_iff, PartialMatching.toAssign_bphpVar, hρz]
            cases h1 : hz_hole l <;> cases h2 : h l <;> simp_all
          exact hρunsat (satisfiesClause_iff.mpr ⟨(bphpVar k z l, !h l), hz l, hsat⟩)
        exact hExt z h (hhz ▸ hρz)
      | none =>
        have hbit : ∀ l : Fin k, τ.toAssign hk (bphpVar k z l) = some (h l) := by
          intro l
          have hmem_res : (bphpVar k z l, !h l) ∈
              restrictClause (ρ.toAssign hk) (bphpClause k x y h) := by
            refine mem_restrictClause.mpr ⟨hz l, ?_⟩
            rw [PartialMatching.toAssign_bphpVar, hρz]
            simp
          simpa [Bool.not_not] using hFal _ hmem_res
        have h0 := hbit ⟨0, hk⟩
        rw [PartialMatching.toAssign_bphpVar] at h0
        cases hτz : τ.matchMap z with
        | none => simp [hτz] at h0
        | some hz_hole =>
          congr 1
          funext l
          have hl := hbit l
          rw [PartialMatching.toAssign_bphpVar, hτz] at hl
          simpa using hl
    have hτx := hmap_eq x fun l => mem_bphpClause.mpr (Or.inl ⟨l, rfl⟩)
    have hτy := hmap_eq y fun l => mem_bphpClause.mpr (Or.inr ⟨l, rfl⟩)
    exact hxy (τ.inj x y h hτx hτy)
  have hinv : ∀ j (hj : j ≤ cs.length),
      ∀ D ∈ Γρ ∪ (cs.take j).toFinset,
        ∀ τ : PartialMatching k, ρ.Extends τ → ¬ τ.FalsifiesClause hk D := by
    intro j
    induction j with
    | zero =>
      intro _ D hD τ hExt
      simp only [List.take_zero, List.toFinset_nil, union_empty] at hD
      exact hbase D hD τ hExt
    | succ j ih =>
      intro hj D hD τ hExt hFal
      have hlt : j < cs.length := Nat.lt_of_succ_le hj
      have hprev := ih (Nat.le_of_lt hlt)
      rw [union_toFinset_take_succ Γρ cs hlt] at hD
      rcases mem_insert.mp hD with rfl | hDold
      · have hstepj := isClauseDerivation_iff.mp hderiv j hlt
        rcases isResStep_iff.mp hstepj with ⟨D₁, hD₁, D₂, hD₂, v, hRes⟩ | ⟨E, hE, hW⟩
        · obtain ⟨hv₁, hv₂, -, hReq⟩ := isResolvent_iff.mp hRes
          have hD₁in : D₁ ∈ Γρ ∪ cs.toFinset := by
            rcases mem_union.mp hD₁ with h | h
            · exact mem_union_left _ h
            · exact mem_union_right _
                (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h)))
          have hv_in_bphp : v ∈ varsFormula (bphpPow k) :=
            hpf'_vars D₁ hD₁in (mem_varsClause.mpr ⟨true, hv₁⟩)
          rw [varsFormula_bphpPow hk, mem_range] at hv_in_bphp
          have hkpos : 0 < k := by omega
          let x : Fin (2 ^ k + 1) := ⟨v / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          let l : Fin k := ⟨v % k, Nat.mod_lt v hkpos⟩
          have hv_eq : bphpVar k x l = v := by
            unfold bphpVar
            have := Nat.div_add_mod v k
            rw [mul_comm]
            exact this
          have hstep_contra : ∀ τ' : PartialMatching k, ρ.Extends τ' →
              τ'.FalsifiesClause hk cs[j] → (τ'.matchMap x).isSome → False := by
            intro τ' hExt' hFal' hsome
            obtain ⟨hx_hole, hτ'x⟩ := Option.isSome_iff_exists.mp hsome
            have hτ'v : τ'.toAssign hk v = some (hx_hole l) := by
              rw [← hv_eq, PartialMatching.toAssign_bphpVar, hτ'x]; rfl
            cases hb : hx_hole l
            · refine hprev D₁ hD₁ τ' hExt' fun m hm => ?_
              by_cases hmv : m = (v, true)
              · subst hmv; simpa [hτ'v] using hb
              · exact hFal' m (hReq ▸ mem_union_left _ (mem_erase.mpr ⟨hmv, hm⟩))
            · refine hprev D₂ hD₂ τ' hExt' fun m hm => ?_
              by_cases hmv : m = (v, false)
              · subst hmv; simpa [hτ'v] using hb
              · exact hFal' m (hReq ▸ mem_union_right _ (mem_erase.mpr ⟨hmv, hm⟩))
          cases hτx : τ.matchMap x with
          | some hx_hole => exact hstep_contra τ hExt hFal (by simp [hτx])
          | none =>
            -- Restrict `τ` to `ρ.dom ∪ pigeonsMentioned k cs[j]`, which has size `< 2^k`.
            let S : Finset (Fin (2 ^ k + 1)) := ρ.dom ∪ pigeonsMentioned k cs[j]
            let τ₁ := τ.restrictTo S
            have hExt₁ : ρ.Extends τ₁ := by
              intro z h hz
              have hzS : z ∈ S := mem_union_left _ (PartialMatching.mem_dom.mpr ⟨h, hz⟩)
              simp [τ₁, PartialMatching.restrictTo, hzS, hExt z h hz]
            have hFal₁ : τ₁.FalsifiesClause hk cs[j] := by
              intro m hm
              have hmv : m.1 ∈ varsFormula (bphpPow k) :=
                hpf'_vars cs[j] (mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hlt)))
                  (mem_varsClause.mpr ⟨m.2, hm⟩)
              rw [varsFormula_bphpPow hk, mem_range] at hmv
              let z : Fin (2 ^ k + 1) := ⟨m.1 / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
              let lm : Fin k := ⟨m.1 % k, Nat.mod_lt m.1 hkpos⟩
              have hzm : bphpVar k z lm = m.1 := by
                unfold bphpVar; rw [mul_comm]; exact Nat.div_add_mod m.1 k
              have hzS : z ∈ S := mem_union_right _
                (mem_pigeonsMentioned.mpr ⟨lm, m.2, by rwa [hzm]⟩)
              have h1 := hFal m hm
              rw [← hzm, PartialMatching.toAssign_bphpVar] at h1 ⊢
              simpa [τ₁, PartialMatching.restrictTo, hzS] using h1
            have hdom_sub : τ₁.dom ⊆ S := by
              intro z hz
              obtain ⟨h, hh⟩ := PartialMatching.mem_dom.mp hz
              by_contra hzS
              simp [τ₁, PartialMatching.restrictTo, hzS] at hh
            have hwidth_j : pigeonWidth k cs[j] < 2 ^ k - ρ.size :=
              hpf'_width cs[j] (mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hlt)))
            have hrange_lt : τ₁.range.card < (univ : Finset (Fin k → Bool)).card := by
              rw [PartialMatching.card_range, PartialMatching.size]
              have h1 : τ₁.dom.card ≤ S.card := Finset.card_le_card hdom_sub
              have h2 : S.card ≤ ρ.dom.card + (pigeonsMentioned k cs[j]).card :=
                Finset.card_union_le _ _
              have hcard_univ : (univ : Finset (Fin k → Bool)).card = 2 ^ k := by
                rw [Finset.card_univ, card_holes]
              rw [hcard_univ]
              change τ₁.dom.card < 2 ^ k
              have : ρ.size = ρ.dom.card := rfl
              have : pigeonWidth k cs[j] = (pigeonsMentioned k cs[j]).card := rfl
              omega
            obtain ⟨h_free, -, hh_free⟩ :=
              Finset.exists_mem_notMem_of_card_lt_card hrange_lt
            have hx_not_dom : x ∉ τ₁.dom := by
              intro hxdom
              obtain ⟨h', hh'⟩ := PartialMatching.mem_dom.mp hxdom
              by_cases hxS : x ∈ S <;> simp [τ₁, PartialMatching.restrictTo, hxS, hτx] at hh'
            let τ₂ := τ₁.extend x h_free hh_free
            have hExt₂ : ρ.Extends τ₂ := by
              intro z h hz
              have hzx : z ≠ x := fun heq => by
                subst heq
                have := hExt x h hz
                rw [hτx] at this
                simp at this
              simp [τ₂, PartialMatching.extend, hzx, hExt₁ z h hz]
            have hFal₂ : τ₂.FalsifiesClause hk cs[j] := by
              intro m hm
              have h1 := hFal₁ m hm
              have hmv : m.1 ∈ varsFormula (bphpPow k) :=
                hpf'_vars cs[j] (mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hlt)))
                  (mem_varsClause.mpr ⟨m.2, hm⟩)
              rw [varsFormula_bphpPow hk, mem_range] at hmv
              let z : Fin (2 ^ k + 1) := ⟨m.1 / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
              let lm : Fin k := ⟨m.1 % k, Nat.mod_lt m.1 hkpos⟩
              have hzm : bphpVar k z lm = m.1 := by
                unfold bphpVar; rw [mul_comm]; exact Nat.div_add_mod m.1 k
              have hzx : z ≠ x := by
                intro heq
                rw [← hzm, heq, PartialMatching.toAssign_bphpVar] at h1
                have hτ₁x : τ₁.matchMap x = none := by
                  by_contra hne
                  obtain ⟨h', hh'⟩ := Option.ne_none_iff_exists'.mp hne
                  exact hx_not_dom (PartialMatching.mem_dom.mpr ⟨h', hh'⟩)
                simp [hτ₁x] at h1
              rw [← hzm, PartialMatching.toAssign_bphpVar] at h1 ⊢
              simpa [τ₂, PartialMatching.extend, hzx] using h1
            exact hstep_contra τ₂ hExt₂ hFal₂ (by simp [τ₂, PartialMatching.extend])
        · obtain ⟨hEsub, -⟩ := isWeakening_iff.mp hW
          exact hprev E hE τ hExt fun l hl => hFal l (hEsub hl)
      · exact hprev D hDold τ hExt hFal
  -- Contradiction: `∅ ∈ Γρ ∪ cs.toFinset` is vacuously falsified by `ρ` itself!
  have hbot_inv := hinv cs.length le_rfl ∅ (by simpa using hbot) ρ (fun _ _ h => h)
  exact hbot_inv fun l hl => by simp at hl

end ResolutionWidthBPHP

/-! ### Lemma `thm:SBC-width-lower-bound-for-BPHP` (`main.tex:758-761`) -/

section SBCWidthBPHP

/-- **Lemma `thm:SBC-width-lower-bound-for-BPHP`** (`main.tex:758-761`):
Every set-blocked clause with respect to `BPHP_{2^k}` without new variables has pigeon-width
`2^k + 1` (it mentions every pigeon). -/
theorem sbc_width_lower_bound_bphp {k : ℕ} (hk : 1 ≤ k) {C : Finset (Literal ℕ)}
    (hSBC : IsSBCClause C (bphpPow k)) (hvars : varsClause C ⊆ varsFormula (bphpPow k)) :
    pigeonWidth k C = 2 ^ k + 1 := by
  obtain ⟨L, hL⟩ := isSBCClause_iff.mp hSBC
  obtain ⟨hCnt, ⟨l₀, hl₀⟩, hLC, hblock⟩ := isSBC_iff.mp hL
  have hl₀v : l₀.1 < (2 ^ k + 1) * k := by
    have := hvars (mem_varsClause.mpr ⟨l₀.2, hLC hl₀⟩)
    rwa [varsFormula_bphpPow hk, mem_range] at this
  have hkpos : 0 < k := by omega
  let x : Fin (2 ^ k + 1) := ⟨l₀.1 / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  let l_idx : Fin k := ⟨l₀.1 % k, Nat.mod_lt l₀.1 hkpos⟩
  have hl₀_eq : bphpVar k x l_idx = l₀.1 := by
    unfold bphpVar; rw [mul_comm]; exact Nat.div_add_mod l₀.1 k
  have hall : pigeonsMentioned k C = univ := by
    ext y
    simp only [mem_univ, iff_true]
    by_cases hxy : y = x
    · subst hxy
      exact mem_pigeonsMentioned.mpr ⟨l_idx, l₀.2, by rw [hl₀_eq]; exact hLC hl₀⟩
    · -- Construct a hole `h` matching `¬L(x) ∪ (C \ L)(x)` on pigeon `x`.
      let h : Fin k → Bool := fun l =>
        if (bphpVar k x l, true) ∈ L then true
        else if (bphpVar k x l, false) ∈ L then false
        else if (bphpVar k x l, true) ∈ C then false
        else true
      let D := bphpClause k x y h
      have hDmem : D ∈ bphpPow k := mem_bphpPow.mpr ⟨x, y, Ne.symm hxy, h, rfl⟩
      have hL_x_neg : ∀ (l : Fin k) (b : Bool), (bphpVar k x l, b) ∈ L → h l = b := by
        intro l b hbL
        cases b
        · have ht : (bphpVar k x l, true) ∉ L := fun htL =>
            isNontaut_iff.mp hCnt (bphpVar k x l, false) (hLC hbL) (hLC htL)
          simp [h, ht, hbL]
        · simp [h, hbL]
      have hCL_x : ∀ (l : Fin k) (b : Bool),
          (bphpVar k x l, b) ∈ C \ L → !h l = b := by
        intro l b hbCL
        obtain ⟨hbC, hbnotL⟩ := mem_sdiff.mp hbCL
        have htL : (bphpVar k x l, true) ∉ L := fun ht => by
          cases b
          · exact isNontaut_iff.mp hCnt (bphpVar k x l, false) hbC (hLC ht)
          · exact hbnotL ht
        have hfL : (bphpVar k x l, false) ∉ L := fun hf => by
          cases b
          · exact hbnotL hf
          · exact isNontaut_iff.mp hCnt (bphpVar k x l, true) hbC (hLC hf)
        cases b
        · have htC : (bphpVar k x l, true) ∉ C := fun ht =>
            isNontaut_iff.mp hCnt (bphpVar k x l, false) hbC ht
          simp [h, htL, hfL, htC]
        · simp [h, htL, hfL, hbC]
      have hDnL : (D ∩ negLitSet L).Nonempty := by
        refine ⟨l₀.negate,
          mem_inter.mpr ⟨?_, mem_negLitSet.mpr (by simpa [negate_negate] using hl₀)⟩⟩
        have hh : h l_idx = l₀.2 := hL_x_neg l_idx l₀.2 (by rwa [hl₀_eq])
        refine mem_bphpClause.mpr (Or.inl ⟨l_idx, ?_⟩)
        rcases l₀ with ⟨v₀, b₀⟩
        dsimp at hl₀_eq hh
        simp [hl₀_eq, hh, Std.Sat.Literal.negate]
      by_cases hDL : Disjoint D L
      · have htaut := hblock D hDmem hDnL hDL
        rw [isTautology_union_iff (hCnt.subset sdiff_subset)
          ((isNontaut_bphpClause k x y h).subset sdiff_subset)] at htaut
        obtain ⟨q, hqCL, hqnDnL⟩ := htaut
        have hqnD : q.negate ∈ D := (mem_sdiff.mp hqnDnL).1
        rcases mem_bphpClause.mp hqnD with ⟨l, heq⟩ | ⟨l, heq⟩
        · exfalso
          have hqeq : q = (bphpVar k x l, h l) := by
            have := congrArg Std.Sat.Literal.negate heq
            simpa [Std.Sat.Literal.negate, negate_negate] using this.symm
          have hcontra := hCL_x l (h l) (hqeq ▸ hqCL)
          cases h l <;> simp at hcontra
        · have hqeq : q = (bphpVar k y l, h l) := by
            have := congrArg Std.Sat.Literal.negate heq
            simpa [Std.Sat.Literal.negate, negate_negate] using this.symm
          exact mem_pigeonsMentioned.mpr ⟨l, h l, hqeq ▸ (mem_sdiff.mp hqCL).1⟩
      · rw [Finset.not_disjoint_iff] at hDL
        obtain ⟨q, hqD, hqL⟩ := hDL
        rcases mem_bphpClause.mp hqD with ⟨l, heq⟩ | ⟨l, heq⟩
        · exfalso
          have hh := hL_x_neg l (!h l) (heq ▸ hqL)
          cases h l <;> simp at hh
        · exact mem_pigeonsMentioned.mpr ⟨l, !h l, hLC (heq ▸ hqL)⟩
  unfold pigeonWidth
  rw [hall, Finset.card_univ, Fintype.card_fin]

end SBCWidthBPHP

/-! ### Theorem `thm:SBC-size-lower-bound-for-BPHP` (`main.tex:792-847`) and Theorem 1 -/

section SBCSizeLowerBoundBPHP

/-- All ordered sequences of `t` distinct pigeon–hole pairs in `BPHP_{2^k}`. -/
private def orderedMatchings (k : ℕ) : ℕ → Finset (List (Fin (2 ^ k + 1) × (Fin k → Bool)))
  | 0 => {[]}
  | t + 1 =>
    (orderedMatchings k t).biUnion fun ms =>
      ((univ \ (ms.map Prod.fst).toFinset) ×ˢ (univ \ (ms.map Prod.snd).toFinset)).image
        fun p => p :: ms

private lemma mem_orderedMatchings_spec {k t : ℕ}
    {ms : List (Fin (2 ^ k + 1) × (Fin k → Bool))} (hms : ms ∈ orderedMatchings k t) :
    ms.length = t ∧ (ms.map Prod.fst).Nodup ∧ (ms.map Prod.snd).Nodup := by
  induction t generalizing ms with
  | zero =>
    simp only [orderedMatchings, mem_singleton] at hms
    subst hms; simp
  | succ t ih =>
    simp only [orderedMatchings, mem_biUnion, mem_image, mem_product, mem_sdiff, mem_univ,
      true_and, List.mem_toFinset] at hms
    obtain ⟨ms', hms', ⟨x, h⟩, ⟨hx, hh⟩, rfl⟩ := hms
    obtain ⟨hlen, hnd1, hnd2⟩ := ih hms'
    exact ⟨by simp [hlen], List.nodup_cons.mpr ⟨hx, hnd1⟩, List.nodup_cons.mpr ⟨hh, hnd2⟩⟩

private def listToMatching {k : ℕ} (ms : List (Fin (2 ^ k + 1) × (Fin k → Bool)))
    (hnd2 : (ms.map Prod.snd).Nodup) : PartialMatching k where
  matchMap x := (ms.find? fun p => p.1 == x).map Prod.snd
  inj x y h hx hy := by
    simp only [Option.map_eq_some_iff] at hx hy
    obtain ⟨⟨x', hx'⟩, hfx, rfl⟩ := hx
    obtain ⟨⟨y', hy'⟩, hfy, hhy⟩ := hy
    have hxx : x' = x := by simpa using List.find?_some hfx
    have hyy : y' = y := by simpa using List.find?_some hfy
    have hmem1 : (x', hx') ∈ ms := List.mem_of_find?_eq_some hfx
    have hmem2 : (y', hy') ∈ ms := List.mem_of_find?_eq_some hfy
    obtain ⟨i, hi, hget1⟩ := List.mem_iff_getElem.mp hmem1
    obtain ⟨j, hj, hget2⟩ := List.mem_iff_getElem.mp hmem2
    have heq_idx : i = j := by
      have h1 : (ms.map Prod.snd)[i]'(by simp only [List.length_map]; exact hi) = hx' := by
        simp [hget1]
      have h2 : (ms.map Prod.snd)[j]'(by simp only [List.length_map]; exact hj) = hy' := by
        simp [hget2]
      exact (List.Nodup.getElem_inj_iff hnd2).mp (h1.trans (hhy.symm.trans h2.symm))
    subst heq_idx
    exact hxx.symm.trans ((Prod.mk.inj (hget1.symm.trans hget2)).1.trans hyy)

private lemma listToMatching_size {k : ℕ} {ms : List (Fin (2 ^ k + 1) × (Fin k → Bool))}
    (hnd1 : (ms.map Prod.fst).Nodup) (hnd2 : (ms.map Prod.snd).Nodup) :
    (listToMatching ms hnd2).size = ms.length := by
  have hdom : (listToMatching ms hnd2).dom = (ms.map Prod.fst).toFinset := by
    ext x
    simp only [PartialMatching.mem_dom, listToMatching, Option.map_eq_some_iff, List.mem_toFinset,
      List.mem_map]
    constructor
    · rintro ⟨h, p, hfind, rfl⟩
      exact ⟨p, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩
    · rintro ⟨p, hp, rfl⟩
      have hex : ∃ q ∈ ms, (q.1 == p.1) = true := ⟨p, hp, by simp⟩
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      exact ⟨q.2, q, hq, rfl⟩
  rw [PartialMatching.size, hdom, List.toFinset_card_of_nodup hnd1, List.length_map]

private lemma listToMatching_cons_satisfies {k : ℕ} (hk : 1 ≤ k)
    {ms : List (Fin (2 ^ k + 1) × (Fin k → Bool))} {x : Fin (2 ^ k + 1)} {h : Fin k → Bool}
    (hx : x ∉ ms.map Prod.fst) (hnd2 : (ms.map Prod.snd).Nodup)
    (hnd2' : (((x, h) :: ms).map Prod.snd).Nodup) (C : Finset (Literal ℕ)) :
    SatisfiesClause ((listToMatching ((x, h) :: ms) hnd2').toAssign hk) C ↔
      (∃ l : Fin k, (bphpVar k x l, h l) ∈ C) ∨
        SatisfiesClause ((listToMatching ms hnd2).toAssign hk) C := by
  have hmap_cons : ∀ z, (listToMatching ((x, h) :: ms) hnd2').matchMap z =
      if z = x then some h else (listToMatching ms hnd2).matchMap z := by
    intro z
    by_cases hzx : z = x
    · subst hzx; simp [listToMatching]
    · have hne : (x == z) = false := beq_false_of_ne (Ne.symm hzx)
      simp [listToMatching, hzx, hne]
  have hassign_cons : ∀ v, (listToMatching ((x, h) :: ms) hnd2').toAssign hk v =
      if hv : v < (2 ^ k + 1) * k then
        let z : Fin (2 ^ k + 1) := ⟨v / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        let l : Fin k := ⟨v % k, Nat.mod_lt v (by omega)⟩
        if z = x then some (h l) else (listToMatching ms hnd2).toAssign hk v
      else none := by
    intro v
    by_cases hv : v < (2 ^ k + 1) * k
    · simp only [PartialMatching.toAssign, hv, ↓reduceDIte, hmap_cons]
      split_ifs <;> rfl
    · simp [PartialMatching.toAssign, hv]
  constructor
  · intro hsat
    obtain ⟨lit, hlit, hsatl⟩ := satisfiesClause_iff.mp hsat
    rw [satisfiesLit_iff, hassign_cons] at hsatl
    by_cases hv : lit.1 < (2 ^ k + 1) * k
    · simp only [hv, ↓reduceDIte] at hsatl
      set z : Fin (2 ^ k + 1) := ⟨lit.1 / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      set l : Fin k := ⟨lit.1 % k, Nat.mod_lt lit.1 (by omega)⟩
      have hzl : bphpVar k z l = lit.1 := by
        unfold bphpVar; rw [mul_comm]; exact Nat.div_add_mod lit.1 k
      by_cases hzx : z = x
      · simp only [hzx, ↓reduceIte, Option.some.injEq] at hsatl
        left
        refine ⟨l, ?_⟩
        rw [← hzx, hzl, hsatl]
        exact hlit
      · simp only [hzx, ↓reduceIte] at hsatl
        exact Or.inr (satisfiesClause_iff.mpr ⟨lit, hlit, satisfiesLit_iff.mpr hsatl⟩)
    · simp [hv] at hsatl
  · rintro (⟨l, hlC⟩ | hsat)
    · refine satisfiesClause_iff.mpr ⟨(bphpVar k x l, h l), hlC, ?_⟩
      rw [satisfiesLit_iff, PartialMatching.toAssign_bphpVar, hmap_cons]
      simp
    · obtain ⟨lit, hlit, hsatl⟩ := satisfiesClause_iff.mp hsat
      rw [satisfiesLit_iff] at hsatl
      refine satisfiesClause_iff.mpr ⟨lit, hlit, satisfiesLit_iff.mpr ?_⟩
      by_cases hv : lit.1 < (2 ^ k + 1) * k
      · rw [hassign_cons]
        simp only [hv, ↓reduceDIte]
        set z : Fin (2 ^ k + 1) := ⟨lit.1 / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        have hzx : z ≠ x := by
          intro heq
          have h1 : (listToMatching ms hnd2).toAssign hk lit.1 = some lit.2 := hsatl
          simp only [PartialMatching.toAssign, hv, ↓reduceDIte] at h1
          change ((listToMatching ms hnd2).matchMap z).map _ = some lit.2 at h1
          rw [heq] at h1
          have hxnone : (listToMatching ms hnd2).matchMap x = none := by
            simp only [listToMatching, Option.map_eq_none_iff, List.find?_eq_none]
            intro p hp
            have hne : p.1 ≠ x := fun h => hx (List.mem_map.mpr ⟨p, hp, h⟩)
            simp [hne]
          simp [hxnone] at h1
        simp [hzx, hsatl]
      · simp [PartialMatching.toAssign, hv] at hsatl

private lemma card_holes_with_bit {k : ℕ} (hk : 1 ≤ k) (l : Fin k) (b : Bool) :
    (univ.filter fun h : Fin k → Bool => h l = b).card = 2 ^ (k - 1) := by
  let A := univ.filter fun h : Fin k → Bool => h l = b
  let B := univ.filter fun h : Fin k → Bool => h l = !b
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro h hA hB
    have h1 := (mem_filter.mp hA).2
    have h2 := (mem_filter.mp hB).2
    rw [h1] at h2
    cases b <;> simp at h2
  have hunion : A ∪ B = univ := by
    ext h
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases h l <;> cases b <;> simp
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun h _ => Function.update h l (!h l)) ?_ ?_ ?_
    · intro h hA
      simp only [A, B, mem_filter, mem_univ, true_and] at hA ⊢
      simp [hA]
    · intro h₁ h₁A h₂ h₂A heq
      funext j
      by_cases hj : j = l
      · subst hj
        rw [(mem_filter.mp h₁A).2, (mem_filter.mp h₂A).2]
      · have := congrFun heq j
        simpa [Function.update_of_ne hj] using this
    · intro h hB
      refine ⟨Function.update h l (!h l), ?_, ?_⟩
      · simp only [A, B, mem_filter, mem_univ, true_and] at hB ⊢
        simp [hB]
      · funext j
        by_cases hj : j = l
        · subst hj; simp
        · simp [Function.update_of_ne hj]
  have hsum : A.card + B.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_holes]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ, mul_comm]
  change A.card = 2 ^ (k - 1)
  omega

private lemma card_orderedMatchings_succ (k t : ℕ) :
    (orderedMatchings k (t + 1)).card =
      (2 ^ k + 1 - t) * (2 ^ k - t) * (orderedMatchings k t).card := by
  conv_lhs => unfold orderedMatchings
  rw [Finset.card_biUnion]
  · have hconst : ∀ ms ∈ orderedMatchings k t,
        (((univ \ (ms.map Prod.fst).toFinset) ×ˢ
          (univ \ (ms.map Prod.snd).toFinset)).image fun p => p :: ms).card =
        (2 ^ k + 1 - t) * (2 ^ k - t) := by
      intro ms hms
      obtain ⟨hlen, hnd1, hnd2⟩ := mem_orderedMatchings_spec hms
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1),
        Finset.card_product,
        Finset.card_sdiff, Finset.inter_univ,
        Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, card_holes,
        List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2,
        List.length_map, List.length_map, hlen]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro ms₁ _ ms₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xs h₁ h₂
    obtain ⟨_, -, rfl⟩ := mem_image.mp h₁
    obtain ⟨_, -, heq⟩ := mem_image.mp h₂
    exact hne (List.cons.inj heq).2.symm

private lemma card_orderedMatchings_pos {k t : ℕ} (ht : t ≤ 2 ^ k) :
    0 < (orderedMatchings k t).card := by
  induction t with
  | zero => simp [orderedMatchings]
  | succ t ih =>
    rw [card_orderedMatchings_succ]
    have hih := ih (Nat.le_of_succ_le ht)
    have h1 : 0 < 2 ^ k + 1 - t := by omega
    have h2 : 0 < 2 ^ k - t := by omega
    positivity

/-- Ordered matchings of length `t` that do not satisfy `C`. -/
private def badMatchings {k : ℕ} (hk : 1 ≤ k) (C : Finset (Literal ℕ)) (t : ℕ) :
    Finset (List (Fin (2 ^ k + 1) × (Fin k → Bool))) :=
  (orderedMatchings k t).filter fun ms =>
    if h : (ms.map Prod.snd).Nodup then
      ¬ SatisfiesClause ((listToMatching ms h).toAssign hk) C
    else False

private lemma badMatchings_step_le {k : ℕ} (hk : 1 ≤ k) (C : Finset (Literal ℕ)) (t : ℕ) :
    (badMatchings hk C (t + 1)).card ≤
      (2 ^ k + 1 - t) * (2 ^ k - t) * (badMatchings hk C t).card := by
  have hsub : badMatchings hk C (t + 1) ⊆
      (badMatchings hk C t).biUnion fun ms =>
        ((univ \ (ms.map Prod.fst).toFinset) ×ˢ (univ \ (ms.map Prod.snd).toFinset)).image
          fun p => p :: ms := by
    intro xs hxs
    obtain ⟨hmem, hbad⟩ := mem_filter.mp hxs
    obtain ⟨-, -, hnd2'⟩ := mem_orderedMatchings_spec hmem
    simp only [hnd2', ↓reduceDIte] at hbad
    simp only [orderedMatchings, mem_biUnion, mem_image, mem_product, mem_sdiff, mem_univ,
      true_and, List.mem_toFinset] at hmem
    obtain ⟨ms, hms, ⟨x, h⟩, ⟨hx, hh⟩, rfl⟩ := hmem
    obtain ⟨-, -, hnd2⟩ := mem_orderedMatchings_spec hms
    have hbad_ms : ¬ SatisfiesClause ((listToMatching ms hnd2).toAssign hk) C := fun hsat =>
      hbad ((listToMatching_cons_satisfies hk hx hnd2 hnd2' C).mpr (Or.inr hsat))
    refine mem_biUnion.mpr ⟨ms, mem_filter.mpr ⟨hms, by simp [hnd2, hbad_ms]⟩,
      mem_image.mpr ⟨(x, h), mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simpa using hx⟩,
        mem_sdiff.mpr ⟨mem_univ _, by simpa using hh⟩⟩, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  have hterm : ∀ ms ∈ badMatchings hk C t,
      (((univ \ (ms.map Prod.fst).toFinset) ×ˢ
        (univ \ (ms.map Prod.snd).toFinset)).image fun p => p :: ms).card =
      (2 ^ k + 1 - t) * (2 ^ k - t) := by
    intro ms hms
    obtain ⟨hlen, hnd1, hnd2⟩ := mem_orderedMatchings_spec (mem_filter.mp hms).1
    rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1),
      Finset.card_product,
      Finset.card_sdiff, Finset.inter_univ,
      Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, card_holes,
      List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2,
      List.length_map, List.length_map, hlen]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma badMatchings_step_shrink {k : ℕ} (hk : 3 ≤ k) {C : Finset (Literal ℕ)}
    (hwide : 2 ^ (k - 1) ≤ pigeonWidth k C) {t : ℕ} (ht : t < 2 ^ (k - 2)) :
    16 * (badMatchings (by omega : 1 ≤ k) C (t + 1)).card ≤
      15 * ((2 ^ k + 1 - t) * (2 ^ k - t)) * (badMatchings (by omega : 1 ≤ k) C t).card := by
  have hk1 : 1 ≤ k := by omega
  let stepSet (ms : List (Fin (2 ^ k + 1) × (Fin k → Bool))) :=
    ((univ \ (ms.map Prod.fst).toFinset) ×ˢ (univ \ (ms.map Prod.snd).toFinset)).filter
      fun p => ¬ ∃ l : Fin k, (bphpVar k p.1 l, p.2 l) ∈ C
  have hsub : badMatchings hk1 C (t + 1) ⊆
      (badMatchings hk1 C t).biUnion fun ms => (stepSet ms).image fun p => p :: ms := by
    intro xs hxs
    obtain ⟨hmem, hbad⟩ := mem_filter.mp hxs
    obtain ⟨-, -, hnd2'⟩ := mem_orderedMatchings_spec hmem
    simp only [hnd2', ↓reduceDIte] at hbad
    simp only [orderedMatchings, mem_biUnion, mem_image, mem_product, mem_sdiff, mem_univ,
      true_and, List.mem_toFinset] at hmem
    obtain ⟨ms, hms, ⟨x, h⟩, ⟨hx, hh⟩, rfl⟩ := hmem
    obtain ⟨-, -, hnd2⟩ := mem_orderedMatchings_spec hms
    have hor := mt (listToMatching_cons_satisfies hk1 hx hnd2 hnd2' C).mpr hbad
    push Not at hor
    refine mem_biUnion.mpr ⟨ms, mem_filter.mpr ⟨hms, by simp [hnd2, hor.2]⟩,
      mem_image.mpr ⟨(x, h), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _, by simpa using hx⟩,
         mem_sdiff.mpr ⟨mem_univ _, by simpa using hh⟩⟩,
        fun ⟨l, hl⟩ => hor.1 l hl⟩, rfl⟩⟩
  have hcard_step : ∀ ms ∈ badMatchings hk1 C t,
      16 * ((stepSet ms).image fun p => p :: ms).card ≤
        15 * ((2 ^ k + 1 - t) * (2 ^ k - t)) := by
    intro ms hms
    obtain ⟨hlen, hnd1, hnd2⟩ := mem_orderedMatchings_spec (mem_filter.mp hms).1
    rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1)]
    let U₁ := univ \ (ms.map Prod.fst).toFinset
    let U₂ := univ \ (ms.map Prod.snd).toFinset
    have hU₁ : U₁.card = 2 ^ k + 1 - t := by
      simp only [U₁, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup hnd1, List.length_map, hlen]
    have hU₂ : U₂.card = 2 ^ k - t := by
      simp only [U₂, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_holes,
        List.toFinset_card_of_nodup hnd2, List.length_map, hlen]
    let good := (U₁ ×ˢ U₂).filter fun p => ∃ l : Fin k, (bphpVar k p.1 l, p.2 l) ∈ C
    have hsplit : (stepSet ms).card + good.card = (U₁ ×ˢ U₂).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [stepSet, good, mem_union, mem_filter]; tauto
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
    -- Lower bound `good.card ≥ (2^(k-1) - t)^2`.
    let P_rem := pigeonsMentioned k C \ (ms.map Prod.fst).toFinset
    have hP_rem : 2 ^ (k - 1) - t ≤ P_rem.card := by
      have h1 : (pigeonsMentioned k C).card - (ms.map Prod.fst).toFinset.card ≤ P_rem.card :=
        Finset.le_card_sdiff _ _
      rw [List.toFinset_card_of_nodup hnd1, List.length_map, hlen] at h1
      change 2 ^ (k - 1) ≤ (pigeonsMentioned k C).card at hwide
      omega
    have hgood_lb : P_rem.card * (2 ^ (k - 1) - t) ≤ good.card := by
      have hsub_g : P_rem.biUnion (fun x =>
          (U₂.filter fun h => ∃ l : Fin k, (bphpVar k x l, h l) ∈ C).image fun h => (x, h)) ⊆
          good := by
        intro p hp
        obtain ⟨x, hxP, hh⟩ := mem_biUnion.mp hp
        obtain ⟨h, hh', rfl⟩ := mem_image.mp hh
        obtain ⟨hhU₂, hex⟩ := mem_filter.mp hh'
        exact mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hxP).2⟩, hhU₂⟩, hex⟩
      refine le_trans ?_ (Finset.card_le_card hsub_g)
      rw [Finset.card_biUnion]
      · calc P_rem.card * (2 ^ (k - 1) - t)
            = ∑ _x ∈ P_rem, (2 ^ (k - 1) - t) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ P_rem,
                ((U₂.filter fun h => ∃ l : Fin k, (bphpVar k x l, h l) ∈ C).image
                  fun h => (x, h)).card := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
              obtain ⟨l, b, hlb⟩ := mem_pigeonsMentioned.mp (mem_sdiff.mp hx).1
              let H_b := univ.filter fun h : Fin k → Bool => h l = b
              have hsub_h : H_b \ (ms.map Prod.snd).toFinset ⊆
                  U₂.filter fun h => ∃ l' : Fin k, (bphpVar k x l', h l') ∈ C := by
                intro h hh
                obtain ⟨hhb, hhnot⟩ := mem_sdiff.mp hh
                refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hhnot⟩, l, ?_⟩
                rw [(mem_filter.mp hhb).2]; exact hlb
              refine le_trans ?_ (Finset.card_le_card hsub_h)
              have h1 := Finset.le_card_sdiff (ms.map Prod.snd).toFinset H_b
              rw [card_holes_with_bit hk1 l b, List.toFinset_card_of_nodup hnd2,
                List.length_map, hlen] at h1
              exact h1
      · intro x _ y _ hxy
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨_, -, rfl⟩ := mem_image.mp hp₁
        obtain ⟨_, -, heq⟩ := mem_image.mp hp₂
        exact hxy (Prod.mk.inj heq).1.symm
    have hpow2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
      have hk2 : k = (k - 2) + 2 := by omega
      conv_lhs => rw [hk2, pow_add]
      ring
    have hpow1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      have hk12 : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [hk12, pow_add]
      ring
    have hq_ge : 2 ^ (k - 2) + 1 ≤ 2 ^ (k - 1) - t := by omega
    have hgood_sq : (2 ^ (k - 2) + 1) * (2 ^ (k - 2) + 1) ≤ good.card := by
      calc (2 ^ (k - 2) + 1) * (2 ^ (k - 2) + 1)
          ≤ P_rem.card * (2 ^ (k - 1) - t) :=
            Nat.mul_le_mul (hq_ge.trans hP_rem) hq_ge
        _ ≤ good.card := hgood_lb
    have h16_good : (2 ^ k + 1 - t) * (2 ^ k - t) ≤ 16 * good.card := by
      have hprod_le : (2 ^ k + 1 - t) * (2 ^ k - t) ≤ (2 ^ k + 1) * (2 ^ k) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      have h16_ineq : (2 ^ k + 1) * (2 ^ k) ≤ 16 * ((2 ^ (k - 2) + 1) * (2 ^ (k - 2) + 1)) := by
        rw [hpow2]
        nlinarith
      exact hprod_le.trans (h16_ineq.trans (Nat.mul_le_mul_left 16 hgood_sq))
    have hprod_eq : (U₁ ×ˢ U₂).card = (2 ^ k + 1 - t) * (2 ^ k - t) := by
      rw [Finset.card_product, hU₁, hU₂]
    omega
  calc 16 * (badMatchings hk1 C (t + 1)).card
      ≤ 16 * ((badMatchings hk1 C t).biUnion fun ms => (stepSet ms).image fun p => p :: ms).card :=
        Nat.mul_le_mul_left 16 (Finset.card_le_card hsub)
    _ ≤ 16 * ∑ ms ∈ badMatchings hk1 C t, ((stepSet ms).image fun p => p :: ms).card :=
        Nat.mul_le_mul_left 16 Finset.card_biUnion_le
    _ = ∑ ms ∈ badMatchings hk1 C t, 16 * ((stepSet ms).image fun p => p :: ms).card :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _ms ∈ badMatchings hk1 C t, 15 * ((2 ^ k + 1 - t) * (2 ^ k - t)) :=
        Finset.sum_le_sum hcard_step
    _ = 15 * ((2 ^ k + 1 - t) * (2 ^ k - t)) * (badMatchings hk1 C t).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma badMatchings_bound {k : ℕ} (hk : 3 ≤ k) {C : Finset (Literal ℕ)}
    (hwide : 2 ^ (k - 1) ≤ pigeonWidth k C) :
    16 ^ (2 ^ (k - 2)) * (badMatchings (by omega : 1 ≤ k) C (2 ^ (k - 1))).card ≤
      15 ^ (2 ^ (k - 2)) * (orderedMatchings k (2 ^ (k - 1))).card := by
  have hk1 : 1 ≤ k := by omega
  have hphase1 : ∀ t ≤ 2 ^ (k - 2),
      16 ^ t * (badMatchings hk1 C t).card ≤ 15 ^ t * (orderedMatchings k t).card := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, one_mul]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    | succ t ih =>
      intro ht
      have hih := ih (Nat.le_of_succ_le ht)
      have hsh := badMatchings_step_shrink hk hwide (Nat.lt_of_succ_le ht)
      rw [card_orderedMatchings_succ]
      calc 16 ^ (t + 1) * (badMatchings hk1 C (t + 1)).card
          = 16 ^ t * (16 * (badMatchings hk1 C (t + 1)).card) := by ring
        _ ≤ 16 ^ t * (15 * ((2 ^ k + 1 - t) * (2 ^ k - t)) * (badMatchings hk1 C t).card) :=
            Nat.mul_le_mul_left _ hsh
        _ = 15 * ((2 ^ k + 1 - t) * (2 ^ k - t)) * (16 ^ t * (badMatchings hk1 C t).card) := by
            ring
        _ ≤ 15 * ((2 ^ k + 1 - t) * (2 ^ k - t)) * (15 ^ t * (orderedMatchings k t).card) :=
            Nat.mul_le_mul_left _ hih
        _ = 15 ^ (t + 1) * ((2 ^ k + 1 - t) * (2 ^ k - t) * (orderedMatchings k t).card) := by
            ring
  have hphase2 : ∀ d,
      16 ^ (2 ^ (k - 2)) * (badMatchings hk1 C (2 ^ (k - 2) + d)).card ≤
        15 ^ (2 ^ (k - 2)) * (orderedMatchings k (2 ^ (k - 2) + d)).card := by
    intro d
    induction d with
    | zero => simpa using hphase1 (2 ^ (k - 2)) le_rfl
    | succ d ih =>
      have hst := badMatchings_step_le hk1 C (2 ^ (k - 2) + d)
      rw [← Nat.add_assoc, card_orderedMatchings_succ]
      calc 16 ^ (2 ^ (k - 2)) * (badMatchings hk1 C (2 ^ (k - 2) + d + 1)).card
          ≤ 16 ^ (2 ^ (k - 2)) *
              ((2 ^ k + 1 - (2 ^ (k - 2) + d)) * (2 ^ k - (2 ^ (k - 2) + d)) *
                (badMatchings hk1 C (2 ^ (k - 2) + d)).card) :=
            Nat.mul_le_mul_left _ hst
        _ = (2 ^ k + 1 - (2 ^ (k - 2) + d)) * (2 ^ k - (2 ^ (k - 2) + d)) *
              (16 ^ (2 ^ (k - 2)) * (badMatchings hk1 C (2 ^ (k - 2) + d)).card) := by ring
        _ ≤ (2 ^ k + 1 - (2 ^ (k - 2) + d)) * (2 ^ k - (2 ^ (k - 2) + d)) *
              (15 ^ (2 ^ (k - 2)) * (orderedMatchings k (2 ^ (k - 2) + d)).card) :=
            Nat.mul_le_mul_left _ ih
        _ = 15 ^ (2 ^ (k - 2)) *
              ((2 ^ k + 1 - (2 ^ (k - 2) + d)) * (2 ^ k - (2 ^ (k - 2) + d)) *
                (orderedMatchings k (2 ^ (k - 2) + d)).card) := by ring
  have hhalf : 2 ^ (k - 2) + 2 ^ (k - 2) = 2 ^ (k - 1) := by
    have hk12 : k - 1 = (k - 2) + 1 := by omega
    rw [hk12, pow_succ]
    ring
  simpa [hhalf] using hphase2 (2 ^ (k - 2))

private lemma two_pow_div64_mul_15_le_16 {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (2 ^ k / 64) * 15 ^ (2 ^ (k - 2)) ≤ 16 ^ (2 ^ (k - 2)) := by
  have hbase : 2 * 15 ^ 16 ≤ 16 ^ 16 := by norm_num
  have hpow : (2 * 15 ^ 16) ^ (2 ^ k / 64) ≤ (16 ^ 16) ^ (2 ^ k / 64) :=
    Nat.pow_le_pow_left hbase _
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hle : 16 * (2 ^ k / 64) ≤ 2 ^ (k - 2) := by
    have h4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
      have : k = (k - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    omega
  have hdiff : 15 ^ (2 ^ (k - 2) - 16 * (2 ^ k / 64)) ≤ 16 ^ (2 ^ (k - 2) - 16 * (2 ^ k / 64)) :=
    Nat.pow_le_pow_left (by norm_num) _
  have hmul := Nat.mul_le_mul hpow hdiff
  have h15 : 15 ^ (16 * (2 ^ k / 64)) * 15 ^ (2 ^ (k - 2) - 16 * (2 ^ k / 64)) =
      15 ^ (2 ^ (k - 2)) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have h16 : 16 ^ (16 * (2 ^ k / 64)) * 16 ^ (2 ^ (k - 2) - 16 * (2 ^ k / 64)) =
      16 ^ (2 ^ (k - 2)) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  calc 2 ^ (2 ^ k / 64) * 15 ^ (2 ^ (k - 2))
      = 2 ^ (2 ^ k / 64) * (15 ^ (16 * (2 ^ k / 64)) *
          15 ^ (2 ^ (k - 2) - 16 * (2 ^ k / 64))) := by rw [h15]
    _ = 2 ^ (2 ^ k / 64) * 15 ^ (16 * (2 ^ k / 64)) *
          15 ^ (2 ^ (k - 2) - 16 * (2 ^ k / 64)) := by rw [mul_assoc]
    _ ≤ 16 ^ (16 * (2 ^ k / 64)) * 16 ^ (2 ^ (k - 2) - 16 * (2 ^ k / 64)) := hmul
    _ = 16 ^ (2 ^ (k - 2)) := h16

/-- **Theorem `thm:SBC-size-lower-bound-for-BPHP`** (`main.tex:792-847`):
For every `k ≥ 1`, every `SBC⁻` proof of `BPHP_{2^k}` has size at least `2^(2^k / 64)` (in fact,
for `k ≥ 3`, strictly at least `(16/15)^(2^(k-2))` and at least `2^(2^k / 64)`). -/
theorem sbc_size_lower_bound_bphpPow {k : ℕ} (hk : 1 ≤ k) :
    ((2 ^ (2 ^ k / 64) : ℕ) : ℕ∞) ≤ sizeSBCNoNew (bphpPow k) := by
  refine le_sizeSBCNoNew_of_forall fun pf hpf => ?_
  rw [ENat.natCast_le_natCast]
  by_cases hk3 : k < 3
  · -- For `k = 1, 2`, `2 ^ k / 64 = 0`, so `2 ^ 0 = 1 ≤ pf.length`.
    have hdiv0 : 2 ^ k / 64 = 0 := by
      have : 2 ^ k ≤ 4 := by
        interval_cases k <;> norm_num
      exact Nat.div_eq_of_lt (by omega)
    rw [hdiv0, pow_zero]
    have hne := (isSBCProof_iff.mp (isSBCNoNewVarProof_iff.mp hpf).1).ne_nil
    exact List.length_pos_of_ne_nil hne
  · push Not at hk3
    by_contra hltN
    push Not at hltN
    obtain ⟨sbcCs, pfRes, hsbc, hsbc_vars, hres, -, hlen⟩ := wlog_sbc_preprocesses hpf
    obtain ⟨resCs, rfl, hreslen, -, -⟩ := (isResProof_iff.mp hres).exists_trace
    -- Every clause of `sbcCs` is set-blocked wrt `bphpPow k` (by antitonicity), hence has
    -- pigeon-width `2^k + 1 ≥ 2^(k-1)`.
    have hsbc_wide : ∀ C ∈ sbcCs, 2 ^ (k - 1) ≤ pigeonWidth k C := by
      intro C hC
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
      have hsbc_i : IsSBCClause sbcCs[i] (bphpPow k ∪ (sbcCs.take i).toFinset) :=
        isClauseDerivation_iff.mp hsbc i hi
      have hsbc_base : IsSBCClause sbcCs[i] (bphpPow k) := hsbc_i.anti subset_union_left
      have hw := sbc_width_lower_bound_bphp hk hsbc_base (hsbc_vars _ hC)
      rw [hw]
      have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      omega
    -- Collect all wide clauses appearing in `pfRes` (`sbcCs ++ resCs`; no clause of `bphpPow k`
    -- is wide since `2 < 2^(k-1)` for `k ≥ 3`).
    let Δ := (sbcCs ++ resCs).toFinset.filter fun C => 2 ^ (k - 1) ≤ pigeonWidth k C
    have hΔcard : Δ.card < pf.length := by
      have h1 : Δ.card ≤ (sbcCs ++ resCs).toFinset.card := Finset.card_le_card (filter_subset _ _)
      have h2 : (sbcCs ++ resCs).toFinset.card ≤ (sbcCs ++ resCs).length := List.toFinset_card_le _
      rw [List.length_append] at h2
      rw [traceOfClauses_length] at hlen
      omega
    have hΔlt : Δ.card < 2 ^ (2 ^ k / 64) := hΔcard.trans hltN
    -- Union bound over `C ∈ Δ` on `orderedMatchings k (2^(k-1))`.
    let Ubad := Δ.biUnion fun C => badMatchings hk C (2 ^ (k - 1))
    have hMpos : 0 < (orderedMatchings k (2 ^ (k - 1))).card :=
      card_orderedMatchings_pos (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    have hUbad_lt : Ubad.card < (orderedMatchings k (2 ^ (k - 1))).card := by
      have h16 : 16 ^ (2 ^ (k - 2)) * Ubad.card ≤
          Δ.card * 15 ^ (2 ^ (k - 2)) * (orderedMatchings k (2 ^ (k - 1))).card := by
        calc 16 ^ (2 ^ (k - 2)) * Ubad.card
            ≤ 16 ^ (2 ^ (k - 2)) * ∑ C ∈ Δ, (badMatchings hk C (2 ^ (k - 1))).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
          _ = ∑ C ∈ Δ, 16 ^ (2 ^ (k - 2)) * (badMatchings hk C (2 ^ (k - 1))).card :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _C ∈ Δ, 15 ^ (2 ^ (k - 2)) * (orderedMatchings k (2 ^ (k - 1))).card :=
              Finset.sum_le_sum fun C hC => badMatchings_bound hk3 (mem_filter.mp hC).2
          _ = Δ.card * 15 ^ (2 ^ (k - 2)) * (orderedMatchings k (2 ^ (k - 1))).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      have hcoeff_lt : Δ.card * 15 ^ (2 ^ (k - 2)) < 16 ^ (2 ^ (k - 2)) := by
        have h15pos : 0 < 15 ^ (2 ^ (k - 2)) := by positivity
        calc Δ.card * 15 ^ (2 ^ (k - 2))
            < 2 ^ (2 ^ k / 64) * 15 ^ (2 ^ (k - 2)) := Nat.mul_lt_mul_of_pos_right hΔlt h15pos
          _ ≤ 16 ^ (2 ^ (k - 2)) := two_pow_div64_mul_15_le_16 hk3
      have hstrict : 16 ^ (2 ^ (k - 2)) * Ubad.card <
          16 ^ (2 ^ (k - 2)) * (orderedMatchings k (2 ^ (k - 1))).card :=
        lt_of_le_of_lt h16 (Nat.mul_lt_mul_of_pos_right hcoeff_lt hMpos)
      exact Nat.lt_of_mul_lt_mul_left hstrict
    obtain ⟨ms, hms_mem, hms_good⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hUbad_lt
    obtain ⟨hms_len, hnd1, hnd2⟩ := mem_orderedMatchings_spec hms_mem
    let ρ := listToMatching ms hnd2
    have hρsize : ρ.size = 2 ^ (k - 1) := by
      rw [listToMatching_size hnd1 hnd2, hms_len]
    have hρ_sat_Δ : ∀ C ∈ Δ, SatisfiesClause (ρ.toAssign hk) C := by
      intro C hC
      by_contra hunsat
      exact hms_good (mem_biUnion.mpr ⟨C, hC, mem_filter.mpr ⟨hms_mem, by simp [hnd2, ρ, hunsat]⟩⟩)
    -- `ρ` satisfies every clause of `sbcCs.toFinset`, so `(bphpPow k ∪ sbcCs)|_ρ = (bphpPow k)|_ρ`.
    have hrestrict_eq : restrictFormula (ρ.toAssign hk) (bphpPow k ∪ sbcCs.toFinset) =
        restrictFormula (ρ.toAssign hk) (bphpPow k) := by
      rw [restrictFormula_union]
      have hempty : restrictFormula (ρ.toAssign hk) sbcCs.toFinset = ∅ := by
        ext D
        simp only [mem_restrictFormula, notMem_empty, iff_false, not_exists, not_and]
        intro C hC hunsat _
        have hC_in_Δ : C ∈ Δ := mem_filter.mpr
          ⟨by simp [List.mem_toFinset.mp hC], hsbc_wide C (List.mem_toFinset.mp hC)⟩
        exact hunsat (hρ_sat_Δ C hC_in_Δ)
      rw [hempty, union_empty]
    -- Restrict `pfRes` under `ρ`; every surviving clause has pigeon-width `< 2^(k-1)`.
    obtain ⟨pf', hpf', -, hsub⟩ := hres.restrict (ρ.toAssign hk)
    rw [hrestrict_eq] at hpf'
    have hpf'_width_lt : proofPigeonWidth k pf' < 2 ^ (k - 1) := by
      have hpos_half : 0 < 2 ^ (k - 1) := by positivity
      have hle_pred : proofPigeonWidth k pf' ≤ 2 ^ (k - 1) - 1 := by
        rw [proofPigeonWidth_le_iff]
        intro Φ hΦ D hD
        obtain ⟨C, hClast, hunsat, hDC⟩ := hsub Φ hΦ D hD
        have hC_w_lt : pigeonWidth k C < 2 ^ (k - 1) := by
          rw [traceOfClauses_getLast] at hClast
          rcases mem_union.mp hClast with hCb | hCres
          · rcases mem_union.mp hCb with hCbphp | hCsbc
            · obtain ⟨x, y, -, h, rfl⟩ := mem_bphpPow.mp hCbphp
              have hle2 := pigeonWidth_bphpClause_le k x y h
              have hge4 : 4 ≤ 2 ^ (k - 1) := by
                calc 4 = 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            · have hCΔ : C ∈ Δ := mem_filter.mpr
                ⟨by simp [List.mem_toFinset.mp hCsbc], hsbc_wide C (List.mem_toFinset.mp hCsbc)⟩
              exact absurd (hρ_sat_Δ C hCΔ) hunsat
          · by_contra hge
            push Not at hge
            have hCΔ : C ∈ Δ := mem_filter.mpr ⟨by simp [List.mem_toFinset.mp hCres], hge⟩
            exact hunsat (hρ_sat_Δ C hCΔ)
        have hDw : pigeonWidth k D ≤ pigeonWidth k C :=
          pigeonWidth_mono (hDC.trans (restrictClause_subset _ _))
        omega
      omega
    have hlb := resolution_width_lower_bound_bphp hk ρ hpf'
    rw [hρsize] at hlb
    have hdiff : 2 ^ k - 2 ^ (k - 1) = 2 ^ (k - 1) := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk]
        rw [pow_succ, mul_comm]
      omega
    omega

/-- **Theorem 1 (`thm:SBC-lower-bound`, `main.tex:379-382`)**:
For every `n ≥ 2`, the bit pigeonhole principle `BPHP_n` (`bphp n`) is an unsatisfiable formula
with at most `2 * n^2` variables and at most `4 * n^3` clauses that requires `SBC⁻` proofs of
size at least `2^(n / 128)`. -/
theorem sbc_lower_bound_bphp {n : ℕ} (hn : 2 ≤ n) :
    ¬ FormulaSat (bphp n) ∧
    (varsFormula (bphp n)).card ≤ 2 * n ^ 2 ∧
    (bphp n).card ≤ 4 * n ^ 3 ∧
    ((2 ^ (n / 128) : ℕ) : ℕ∞) ≤ sizeSBCNoNew (bphp n) := by
  set k := max 1 (Nat.log 2 n)
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hlog1 : 1 ≤ Nat.log 2 n := by
    have hle := Nat.log_mono_right (b := 2) hn
    have h2 : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by norm_num) 1
    omega
  have hk_eq : k = Nat.log 2 n := max_eq_right hlog1
  have hm_le : 2 ^ k ≤ n := by
    rw [hk_eq]
    exact Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 * 2 ^ k := by
    rw [hk_eq, mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hk_le_n : k ≤ n := by
    have := Nat.lt_two_pow_self (n := k)
    omega
  refine ⟨not_formulaSat_bphp n, ?_, ?_, ?_⟩
  · change (varsFormula (bphpPow k)).card ≤ 2 * n ^ 2
    rw [card_varsFormula_bphpPow hk1]
    nlinarith
  · change (bphpPow k).card ≤ 4 * n ^ 3
    have hle := card_bphpPow_le k
    have h1 : 2 ^ k + 1 ≤ 2 * n := by omega
    have h2 : (2 ^ k + 1) ^ 2 * 2 ^ k ≤ (2 * n) ^ 2 * n :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) hm_le
    nlinarith
  · change ((2 ^ (n / 128) : ℕ) : ℕ∞) ≤ sizeSBCNoNew (bphpPow k)
    have hdiv : n / 128 ≤ 2 ^ k / 64 := by omega
    exact (ENat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by norm_num) hdiv)).trans
      (sbc_size_lower_bound_bphpPow hk1)

end SBCSizeLowerBoundBPHP

end Papers.arxiv_2401_11266
