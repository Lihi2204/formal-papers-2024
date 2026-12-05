module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower Bounds for Set-Blocked
   Clauses Proofs", lipics-stacs-2024-59, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.59.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_stacs_2024_59.BitPigeonhole
public import Papers.lipics_stacs_2024_59.UnaryPHP
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Size Extended Resolution Proofs of `BPHP_n`

Constructs an explicit polynomial-size extended resolution (`ER`) proof for the natural-number
embedded bit pigeonhole principle `BPHPNat k` (`n = 2^k` holes, `n + 1` pigeons), replacing the
paper's external citation of Buss and Thapen [2, Theorem 4.4] (`SPR⁻` upper bound simulated by
`ER`) with a direct unconditional proof under standard Lean axioms.

## Main definitions

* `bphpToNat`, `BPHPNat`: injective embedding of `BPHP k` into `ClauseSet ℕ` (even variables).

## Main results

* `isFormula_BPHPNat`, `not_satisfiable_BPHPNat`: well-formedness and unsatisfiability.
* `card_formulaVars_BPHPNat_le`, `card_BPHPNat_le`: polynomial variable and clause counts.
* `bphpNat_sbcMinus_lower_bound`: transferred `2^(2^k / 64)` `SBC⁻` lower bound on `BPHPNat k`.
* `bphpNat_er_upper_bound`: polynomial `ER` upper bound
  `sizeER (BPHPNat k) ≤ 256 * (2^k + 2)^4 * (k + 1)`.
-/

public section

namespace Papers.lipics_stacs_2024_59

open Cslib.Logic.PL

/-! ### Natural-number embedding of `BPHP k` -/

/-- Even-numbered injection from `BPHPVar k` into `ℕ`. -/
@[expose] def bphpToNat (k : ℕ) (v : BPHPVar k) : ℕ :=
  2 * (v.1.val * k + v.2.val)

theorem bphpToNat_injective {k : ℕ} (_hk : 1 ≤ k) : Function.Injective (bphpToNat k) := by
  rintro ⟨⟨x₁, hx₁⟩, ⟨ℓ₁, hℓ₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨ℓ₂, hℓ₂⟩⟩ heq
  simp only [bphpToNat] at heq
  have h1 : x₁ * k + ℓ₁ = x₂ * k + ℓ₂ := by omega
  have hq : x₁ = x₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : x₁ * k + ℓ₁ < x₂ * k := by nlinarith
      omega
    · have : x₂ * k + ℓ₂ < x₁ * k := by nlinarith
      omega
  subst hq
  have hr : ℓ₁ = ℓ₂ := by omega
  ext <;> simp [hr]

theorem bphpToNat_even (k : ℕ) (v : BPHPVar k) : bphpToNat k v % 2 = 0 := by
  simp [bphpToNat]

/-- The bit pigeonhole principle `BPHP_{2^k}` embedded over `ℕ` variables. -/
@[expose] def BPHPNat (k : ℕ) : ClauseSet ℕ :=
  mapFormula (bphpToNat k) (BPHP k)

theorem isFormula_BPHPNat {k : ℕ} (hk : 1 ≤ k) : IsFormula (BPHPNat k) :=
  isFormula_mapFormula (bphpToNat_injective hk) (isFormula_BPHP k)

theorem not_satisfiable_BPHPNat {k : ℕ} (hk : 1 ≤ k) : ¬ Satisfiable (BPHPNat k) := by
  rw [BPHPNat, satisfiable_mapFormula_iff (bphpToNat_injective hk)]
  exact not_satisfiable_BPHP k

theorem bphpNat_sbcMinus_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    ((2 ^ (2 ^ k / 64) : ℕ) : ℕ∞) ≤ sizeSBCMinus (BPHPNat k) :=
  (bphp_sbcMinus_lower_bound k).trans (sizeSBCMinus_le_mapFormula (bphpToNat_injective hk) _)

theorem card_formulaVars_BPHPNat_le (k : ℕ) :
    (formulaVars (BPHPNat k)).card ≤ (2 ^ k + 1) * k := by
  have hsub : formulaVars (BPHP k) ⊆ Finset.univ := Finset.subset_univ _
  calc (formulaVars (BPHPNat k)).card
      = ((formulaVars (BPHP k)).image (bphpToNat k)).card := by
          rw [BPHPNat, formulaVars_mapFormula]
    _ ≤ (formulaVars (BPHP k)).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (BPHPVar k)).card := Finset.card_le_card hsub
    _ = (2 ^ k + 1) * k := by simp [Fintype.card_prod]

theorem card_BPHPNat_le (k : ℕ) :
    (BPHPNat k).card ≤ (2 ^ k + 1) ^ 2 * 2 ^ k := by
  have h1 : (BPHPNat k).card ≤ (BPHP k).card := Finset.card_image_le
  have h2 : (BPHP k).card ≤
      (Finset.univ.filter fun p : Fin (2 ^ k + 1) × Fin (2 ^ k + 1) × Fin (2 ^ k) =>
        p.1 ≠ p.2.1).card := Finset.card_image_le
  have h3 : (Finset.univ.filter fun p : Fin (2 ^ k + 1) × Fin (2 ^ k + 1) × Fin (2 ^ k) =>
      p.1 ≠ p.2.1).card ≤
        (Finset.univ : Finset (Fin (2 ^ k + 1) × Fin (2 ^ k + 1) × Fin (2 ^ k))).card :=
    Finset.card_filter_le _ _
  have h4 : (Finset.univ : Finset (Fin (2 ^ k + 1) × Fin (2 ^ k + 1) × Fin (2 ^ k))).card =
      (2 ^ k + 1) ^ 2 * 2 ^ k := by
    simp [Fintype.card_prod]; ring
  omega

theorem var_lt_of_mem_BPHPNat {k v : ℕ} (hv : v ∈ formulaVars (BPHPNat k)) :
    v < 2 * ((2 ^ k + 1) * k) := by
  rw [BPHPNat, formulaVars_mapFormula, Finset.mem_image] at hv
  rcases hv with ⟨⟨⟨x, hx⟩, ⟨ℓ, hℓ⟩⟩, _, rfl⟩
  simp only [bphpToNat]
  nlinarith

/-! ### Stage 1: Binary-to-unary ER translation for `BPHPNat k` (`k ≥ 2`) -/

private theorem testBit_add_two_pow_self {u d : ℕ} (hu : u < 2 ^ d) :
    Nat.testBit (u + 2 ^ d) d = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity),
    Nat.div_eq_of_lt hu]
  simp

private theorem testBit_of_lt_two_pow {u d : ℕ} (hu : u < 2 ^ d) :
    Nat.testBit u d = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hu]
  simp

private theorem testBit_mod_two_pow_of_lt {w d ℓ : ℕ} (hℓ : ℓ < d) :
    Nat.testBit (w % 2 ^ d) ℓ = Nat.testBit w ℓ := by
  rw [Nat.testBit_mod_two_pow]
  simp [hℓ]

/-- Literal asserting pigeon `x`'s `ℓ`-th bit equals `b` in `BPHPNat k`. -/
private def bitMatchLit (k x ℓ : ℕ) (b : Bool) : Literal ℕ :=
  (2 * (x * k + ℓ), b)

/-- Embedded BPHP axiom clause over `ℕ` for pigeons `x ≠ y` and hole `h`. -/
private def bphpNatClause (k x y h : ℕ) : Finset (Literal ℕ) :=
  ((Finset.range k).image fun ℓ => (bitMatchLit k x ℓ (Nat.testBit h ℓ)).negate) ∪
  ((Finset.range k).image fun ℓ => (bitMatchLit k y ℓ (Nat.testBit h ℓ)).negate)

private theorem bphpNatClause_mem_BPHPNat {k x y h : ℕ}
    (hx : x < 2 ^ k + 1) (hy : y < 2 ^ k + 1) (hxy : x ≠ y) (hh : h < 2 ^ k) :
    bphpNatClause k x y h ∈ BPHPNat k := by
  have hmem : bphpClause k ⟨x, hx⟩ ⟨y, hy⟩ ⟨h, hh⟩ ∈ BPHP k :=
    mem_BPHP_iff.2 ⟨⟨x, hx⟩, ⟨y, hy⟩, by simp [Fin.ext_iff, hxy], ⟨h, hh⟩, rfl⟩
  have heq : mapClause (bphpToNat k) (bphpClause k ⟨x, hx⟩ ⟨y, hy⟩ ⟨h, hh⟩) =
      bphpNatClause k x y h := by
    ext l
    simp only [bphpNatClause, bphpClause_eq, mem_mapClause, mapLit_eq, Finset.mem_union,
      mem_notInHoleLits, holeBit_eq, bitMatchLit, bphpToNat, Finset.mem_image,
      Finset.mem_range, Std.Sat.Literal.negate]
    constructor
    · rintro ⟨a, (⟨⟨ℓ, hℓ⟩, rfl⟩ | ⟨⟨ℓ, hℓ⟩, rfl⟩), rfl⟩
      · exact Or.inl ⟨ℓ, hℓ, rfl⟩
      · exact Or.inr ⟨ℓ, hℓ, rfl⟩
    · rintro (⟨ℓ, hℓ, rfl⟩ | ⟨ℓ, hℓ, rfl⟩)
      · exact ⟨_, Or.inl ⟨⟨ℓ, hℓ⟩, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨⟨ℓ, hℓ⟩, rfl⟩, rfl⟩
  rw [← heq]
  exact Finset.mem_image.2 ⟨_, hmem, rfl⟩

/-- Fresh prefix-conjunction variable `pVar k x d w` for pigeon `x < 2^k + 1`, depth `2 ≤ d ≤ k`,
and low-`d`-bit prefix `w < 2^d`. -/
private def pVar (k x d w : ℕ) : ℕ :=
  2 * ((2 ^ k + 1) * k) + x * (k * 2 ^ k) + (d - 2) * 2 ^ k + w

/-- Prefix literal: at depth `1` uses `bitMatchLit k x 0`, at depth `d ≥ 2` uses `pVar k x d w`. -/
private def prefLit (k x d w : ℕ) : Literal ℕ :=
  if d ≤ 1 then bitMatchLit k x 0 (Nat.testBit w 0) else (pVar k x d w, true)

private theorem pVar_ge_base (k x d w : ℕ) : 2 * ((2 ^ k + 1) * k) ≤ pVar k x d w := by
  simp only [pVar]; omega

private theorem pVar_lt_next {k x d w : ℕ} (_hk : 2 ≤ k) (hx : x < 2 ^ k + 1)
    (hd : 2 ≤ d) (hdk : d ≤ k) (hw : w < 2 ^ d) :
    pVar k x d w < 2 * ((2 ^ k + 1) * k) + (2 ^ k + 1) * (k * 2 ^ k) := by
  have hw2 : w < 2 ^ k := hw.trans_le (Nat.pow_le_pow_right (by omega) hdk)
  have h1 : (d - 2) * 2 ^ k + w < k * 2 ^ k := by
    have hd1 : d - 2 + 1 ≤ k := by omega
    calc (d - 2) * 2 ^ k + w < (d - 2) * 2 ^ k + 2 ^ k := by omega
      _ = (d - 2 + 1) * 2 ^ k := by ring
      _ ≤ k * 2 ^ k := Nat.mul_le_mul_right _ hd1
  have h2 : x * (k * 2 ^ k) + ((d - 2) * 2 ^ k + w) < (2 ^ k + 1) * (k * 2 ^ k) := by
    calc x * (k * 2 ^ k) + ((d - 2) * 2 ^ k + w)
        < x * (k * 2 ^ k) + k * 2 ^ k := by omega
      _ = (x + 1) * (k * 2 ^ k) := by ring
      _ ≤ (2 ^ k + 1) * (k * 2 ^ k) := Nat.mul_le_mul_right _ (by omega)
  simp only [pVar]; omega

private theorem pVar_inj {k x₁ d₁ w₁ x₂ d₂ w₂ : ℕ} (_hk : 2 ≤ k)
    (hd₁ : 2 ≤ d₁) (hd₁k : d₁ ≤ k) (hw₁ : w₁ < 2 ^ d₁)
    (hd₂ : 2 ≤ d₂) (hd₂k : d₂ ≤ k) (hw₂ : w₂ < 2 ^ d₂)
    (heq : pVar k x₁ d₁ w₁ = pVar k x₂ d₂ w₂) :
    x₁ = x₂ ∧ d₁ = d₂ ∧ w₁ = w₂ := by
  have hw₁' : w₁ < 2 ^ k := hw₁.trans_le (Nat.pow_le_pow_right (by omega) hd₁k)
  have hw₂' : w₂ < 2 ^ k := hw₂.trans_le (Nat.pow_le_pow_right (by omega) hd₂k)
  have hr₁ : (d₁ - 2) * 2 ^ k + w₁ < k * 2 ^ k := by
    have : d₁ - 2 + 1 ≤ k := by omega
    nlinarith
  have hr₂ : (d₂ - 2) * 2 ^ k + w₂ < k * 2 ^ k := by
    have : d₂ - 2 + 1 ≤ k := by omega
    nlinarith
  have hsum : x₁ * (k * 2 ^ k) + ((d₁ - 2) * 2 ^ k + w₁) =
      x₂ * (k * 2 ^ k) + ((d₂ - 2) * 2 ^ k + w₂) := by
    simp only [pVar] at heq; omega
  have hx : x₁ = x₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : x₁ * (k * 2 ^ k) + ((d₁ - 2) * 2 ^ k + w₁) < x₂ * (k * 2 ^ k) := by nlinarith
      omega
    · have : x₂ * (k * 2 ^ k) + ((d₂ - 2) * 2 ^ k + w₂) < x₁ * (k * 2 ^ k) := by nlinarith
      omega
  subst hx
  have hdw : (d₁ - 2) * 2 ^ k + w₁ = (d₂ - 2) * 2 ^ k + w₂ := by omega
  have hd : d₁ - 2 = d₂ - 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (d₁ - 2) * 2 ^ k + w₁ < (d₂ - 2) * 2 ^ k := by nlinarith
      omega
    · have : (d₂ - 2) * 2 ^ k + w₂ < (d₁ - 2) * 2 ^ k := by nlinarith
      omega
  have hw_eq : w₁ = w₂ := by rw [hd] at hdw; omega
  exact ⟨rfl, by omega, hw_eq⟩

private theorem bitMatchLit_var_lt {k x ℓ : ℕ} {b : Bool}
    (hx : x < 2 ^ k + 1) (hℓ : ℓ < k) :
    (bitMatchLit k x ℓ b).1 < 2 * ((2 ^ k + 1) * k) := by
  simp only [bitMatchLit]
  nlinarith

private theorem bitMatchLit_inj {k x₁ ℓ₁ x₂ ℓ₂ : ℕ} {b₁ b₂ : Bool}
    (hℓ₁ : ℓ₁ < k) (hℓ₂ : ℓ₂ < k)
    (heq : (bitMatchLit k x₁ ℓ₁ b₁).1 = (bitMatchLit k x₂ ℓ₂ b₂).1) :
    x₁ = x₂ ∧ ℓ₁ = ℓ₂ := by
  simp only [bitMatchLit] at heq
  have h1 : x₁ * k + ℓ₁ = x₂ * k + ℓ₂ := by omega
  have hx : x₁ = x₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : x₁ * k + ℓ₁ < x₂ * k := by nlinarith
      omega
    · have : x₂ * k + ℓ₂ < x₁ * k := by nlinarith
      omega
  subst hx
  exact ⟨rfl, by omega⟩

/-- Stage 1 translation from `BPHPNat k` (`k ≥ 2`) to
`unaryPHP (2 ^ k) (fun x h => (pVar k x k h, true))`. -/
private theorem bphpNat_stage1 {k : ℕ} (hk : 2 ≤ k) :
    let L : ℕ → ℕ → Literal ℕ := fun x h => (pVar k x k h, true)
    let nextVar := 2 * ((2 ^ k + 1) * k) + (2 ^ k + 1) * (k * 2 ^ k)
    ∃ (steps : List (ℕ × Literal ℕ × Literal ℕ)) (cs : List (Finset (Literal ℕ))),
      IsExtSeq (BPHPNat k) steps ∧
      ChainSteps (BPHPNat k ∪ extFormula steps) cs ∧
      unaryPHP (2 ^ k) L ⊆ addClauses (BPHPNat k ∪ extFormula steps) cs ∧
      (∀ v ∈ formulaVars (addClauses (BPHPNat k ∪ extFormula steps) cs), v < nextVar) ∧
      (extFormula steps).card + cs.length ≤ 32 * (2 ^ k + 2) ^ 3 * (k + 1) := by
  intro L nextVar
  let n := 2 ^ k
  -- Triples `(d, x, w)` ordered by increasing `d ∈ [2..k]`, `x < n + 1`, `w < 2^d`.
  let triples : List (ℕ × ℕ × ℕ) :=
    (List.range (k - 1)).flatMap fun d' =>
      let d := d' + 2
      (List.range (n + 1)).flatMap fun x =>
        (List.range (2 ^ d)).map fun w => (d, x, w)
  let stepOfTriple : ℕ × ℕ × ℕ → ℕ × Literal ℕ × Literal ℕ
    | (d, x, w) =>
      (pVar k x d w, prefLit k x (d - 1) (w % 2 ^ (d - 1)),
        bitMatchLit k x (d - 1) (Nat.testBit w (d - 1)))
  let steps := triples.map stepOfTriple
  have htriples_prop : ∀ t ∈ triples, 2 ≤ t.1 ∧ t.1 ≤ k ∧ t.2.1 < n + 1 ∧ t.2.2 < 2 ^ t.1 := by
    intro ⟨d, x, w⟩ ht
    simp only [triples, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at ht
    rcases ht with ⟨d', hd', x', hx', w', hw', rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, hx', hw'⟩
  have hmem_triples : ∀ d x w, 2 ≤ d → d ≤ k → x < n + 1 → w < 2 ^ d → (d, x, w) ∈ triples := by
    intro d x w hd hdk hx hw
    simp only [triples, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨d - 2, by omega, x, hx, w, by simpa [show d - 2 + 2 = d by omega] using hw,
      by simp [show d - 2 + 2 = d by omega]⟩
  have htriples_nodup : triples.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun d' _ => ?_, List.nodup_range.imp fun hne t ht1 ht2 => ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun x _ =>
        List.Nodup.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2) List.nodup_range,
        List.nodup_range.imp fun hne t ht1 ht2 => ?_⟩
      simp only [List.mem_map, List.mem_range] at ht1 ht2
      rcases ht1 with ⟨_, _, rfl⟩; rcases ht2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ht1 ht2
      rcases ht1 with ⟨_, _, _, _, rfl⟩; rcases ht2 with ⟨_, _, _, _, heq⟩
      have := (Prod.mk.inj heq).1
      omega
  have htriples_ordered : ∀ i j (hi : i < triples.length) (hj : j < triples.length),
      i < j → (triples[i]'hi).1 ≤ (triples[j]'hj).1 := by
    have hmono : ∀ (l : List ℕ), l.Pairwise (· ≤ ·) →
        ((l.flatMap fun d' => (List.range (n + 1)).flatMap fun x =>
          (List.range (2 ^ (d' + 2))).map fun w => (d' + 2, x, w)).Pairwise
          fun a b => a.1 ≤ b.1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons d' rest ih =>
        rw [List.pairwise_cons] at hl
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih hl.2, ?_⟩
        · have hconst : ∀ (xs : List (ℕ × ℕ × ℕ)), (∀ a ∈ xs, a.1 = d' + 2) →
              xs.Pairwise fun a b => a.1 ≤ b.1 := by
            intro xs hxs
            induction xs with
            | nil => simp
            | cons a r ihr =>
              rw [List.pairwise_cons]
              exact ⟨fun b hb => by rw [hxs a List.mem_cons_self,
                hxs b (List.mem_cons_of_mem _ hb)],
                  ihr fun b hb => hxs b (List.mem_cons_of_mem _ hb)⟩
          apply hconst
          intro a ha
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha
          rcases ha with ⟨_, _, _, _, rfl⟩; rfl
        · intro a ha b hb
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha hb
          rcases ha with ⟨_, _, _, _, rfl⟩
          rcases hb with ⟨d₂, hd₂, _, _, _, _, rfl⟩
          have := hl.1 d₂ hd₂
          omega
    have hpw : triples.Pairwise fun a b => a.1 ≤ b.1 := by
      apply hmono
      have hlt : (List.range (k - 1)).Pairwise (· < ·) := List.pairwise_lt_range
      exact hlt.imp fun h => h.le
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.1 hpw i j hi hj hij
  have htriples_len : triples.length ≤ (k - 1) * ((n + 1) * n) := by
    have haux : ∀ (l : List ℕ), (∀ d' ∈ l, d' + 2 ≤ k) →
        (l.flatMap fun d' => (List.range (n + 1)).flatMap fun x =>
          (List.range (2 ^ (d' + 2))).map fun w => (d' + 2, x, w)).length ≤
          l.length * ((n + 1) * n) := by
      intro l hl
      induction l with
      | nil => simp
      | cons d' rest ih =>
        have hd' : d' + 2 ≤ k := hl d' List.mem_cons_self
        have hih := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
        have hinner : ((List.range (n + 1)).flatMap fun x =>
            (List.range (2 ^ (d' + 2))).map fun w => (d' + 2, x, w)).length =
            (n + 1) * 2 ^ (d' + 2) := by
          have hf : ∀ (xs : List ℕ),
              (xs.flatMap fun x => (List.range (2 ^ (d' + 2))).map fun w => (d' + 2, x, w)).length =
              xs.length * 2 ^ (d' + 2) := by
            intro xs
            induction xs with
            | nil => simp
            | cons _ r ihr => simp [ihr, Nat.succ_mul]; omega
          rw [hf, List.length_range]
        have hpow : 2 ^ (d' + 2) ≤ n := Nat.pow_le_pow_right (by omega) hd'
        simp only [List.flatMap_cons, List.length_append, List.length_cons, hinner]
        have hmul : (n + 1) * 2 ^ (d' + 2) ≤ (n + 1) * n := Nat.mul_le_mul_left _ hpow
        calc (n + 1) * 2 ^ (d' + 2) +
              (rest.flatMap fun d' => (List.range (n + 1)).flatMap fun x =>
                (List.range (2 ^ (d' + 2))).map fun w => (d' + 2, x, w)).length
            ≤ (n + 1) * n + rest.length * ((n + 1) * n) := Nat.add_le_add hmul hih
          _ = (rest.length + 1) * ((n + 1) * n) := by ring
    have hlen := haux (List.range (k - 1)) fun d' hd' => by rw [List.mem_range] at hd'; omega
    rw [List.length_range] at hlen
    exact hlen
  -- Prove `IsExtSeq (BPHPNat k) steps` by induction on any valid suffix of `triples`.
  have hext_aux : ∀ (ts : List (ℕ × ℕ × ℕ)) (Δ : ClauseSet ℕ),
      (∀ t ∈ ts, 2 ≤ t.1 ∧ t.1 ≤ k ∧ t.2.1 < n + 1 ∧ t.2.2 < 2 ^ t.1) →
      ts.Nodup →
      ts.Pairwise (fun a b => a.1 ≤ b.1) →
      (∀ t ∈ ts, pVar k t.2.1 t.1 t.2.2 ∉ formulaVars Δ) →
      IsExtSeq Δ (ts.map stepOfTriple) := by
    intro ts
    induction ts with
    | nil => intro Δ _ _ _ _; trivial
    | cons t rest ih =>
      rcases t with ⟨d, x, w⟩
      intro Δ hbounds hnodup hpw hnot
      rcases hbounds (d, x, w) List.mem_cons_self with ⟨hd, hdk, hx, hw⟩
      have hnotΔ := hnot (d, x, w) List.mem_cons_self
      have hne_p : pVar k x d w ≠ (prefLit k x (d - 1) (w % 2 ^ (d - 1))).1 := by
        intro heq
        by_cases hd2 : d - 1 ≤ 1
        · simp only [prefLit, hd2, ↓reduceIte] at heq
          have hlt := bitMatchLit_var_lt (k := k) (x := x) (ℓ := 0) (b :=
            Nat.testBit (w % 2 ^ (d - 1)) 0)
            hx (by omega)
          have hge := pVar_ge_base k x d w
          omega
        · simp only [prefLit, hd2, ↓reduceIte] at heq
          have hmod : w % 2 ^ (d - 1) < 2 ^ (d - 1) := Nat.mod_lt _ (by positivity)
          have := pVar_inj hk hd hdk hw (by omega) (by omega) hmod heq
          omega
      have hne_q : pVar k x d w ≠ (bitMatchLit k x (d - 1) (Nat.testBit w (d - 1))).1 := by
        have hlt := bitMatchLit_var_lt (k := k) (x := x) (ℓ := d - 1)
          (b := Nat.testBit w (d - 1)) hx (by omega)
        have hge := pVar_ge_base k x d w
        omega
      have hne_pq : prefLit k x (d - 1) (w % 2 ^ (d - 1)) ≠
          (bitMatchLit k x (d - 1) (Nat.testBit w (d - 1))).negate := by
        intro heq
        have hfst : (prefLit k x (d - 1) (w % 2 ^ (d - 1))).1 =
            (bitMatchLit k x (d - 1) (Nat.testBit w (d - 1))).1 := by
          simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq
        by_cases hd2 : d - 1 ≤ 1
        · simp only [prefLit, hd2, ↓reduceIte] at hfst
          have := (bitMatchLit_inj (by omega) (by omega) hfst).2
          omega
        · simp only [prefLit, hd2, ↓reduceIte] at hfst
          have hlt := bitMatchLit_var_lt (k := k) (x := x) (ℓ := d - 1)
            (b := Nat.testBit w (d - 1)) hx (by omega)
          have hge := pVar_ge_base k x (d - 1) (w % 2 ^ (d - 1))
          omega
      refine ⟨hnotΔ, hne_p, hne_q, hne_pq, ih _
        (fun u hu => hbounds u (List.mem_cons_of_mem _ hu))
        (List.nodup_cons.1 hnodup).2 (List.pairwise_cons.1 hpw).2 ?_⟩
      intro ⟨d', x', w'⟩ hu
      rcases hbounds (d', x', w') (List.mem_cons_of_mem _ hu) with ⟨hd', hd'k, hx', hw'⟩
      have hne_t : (d, x, w) ≠ (d', x', w') := fun h => (List.nodup_cons.1 hnodup).1 (h ▸ hu)
      have hd_le : d ≤ d' := (List.pairwise_cons.1 hpw).1 (d', x', w') hu
      rw [formulaVars_union, Finset.mem_union, mem_formulaVars_extTriple]
      rintro (h1 | h2 | h3 | h4)
      · exact hnot (d', x', w') (List.mem_cons_of_mem _ hu) h1
      · rcases pVar_inj hk hd' hd'k hw' hd hdk hw h2 with ⟨rfl, rfl, rfl⟩
        exact hne_t rfl
      · by_cases hd2 : d - 1 ≤ 1
        · simp only [prefLit, hd2, ↓reduceIte] at h3
          have hlt := bitMatchLit_var_lt (k := k) (x := x) (ℓ := 0)
            (b := Nat.testBit (w % 2 ^ (d - 1)) 0) hx (by omega)
          have hge := pVar_ge_base k x' d' w'
          omega
        · simp only [prefLit, hd2, ↓reduceIte] at h3
          have hmod : w % 2 ^ (d - 1) < 2 ^ (d - 1) := Nat.mod_lt _ (by positivity)
          have := (pVar_inj hk hd' hd'k hw' (by omega) (by omega) hmod h3).2.1
          omega
      · have hlt := bitMatchLit_var_lt (k := k) (x := x) (ℓ := d - 1)
          (b := Nat.testBit w (d - 1)) hx (by omega)
        have hge := pVar_ge_base k x' d' w'
        dsimp only at h4; omega
  have hpw_triples : triples.Pairwise (fun a b => a.1 ≤ b.1) :=
    List.pairwise_iff_getElem.2 fun i j hi hj hij => htriples_ordered i j hi hj hij
  have hseq : IsExtSeq (BPHPNat k) steps :=
    hext_aux triples (BPHPNat k) htriples_prop htriples_nodup hpw_triples fun t _ hv => by
      have hlt := var_lt_of_mem_BPHPNat hv
      have hge := pVar_ge_base k t.2.1 t.1 t.2.2
      omega
  let Φ₁ := BPHPNat k ∪ extFormula steps
  have hmem_extTriple : ∀ d x w, 2 ≤ d → d ≤ k → x < n + 1 → w < 2 ^ d →
      extTriple (pVar k x d w) (prefLit k x (d - 1) (w % 2 ^ (d - 1)))
        (bitMatchLit k x (d - 1) (Nat.testBit w (d - 1))) ⊆ Φ₁ := by
    have hsub_map : ∀ (ts : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ), t ∈ ts →
        extTriple (stepOfTriple t).1 (stepOfTriple t).2.1 (stepOfTriple t).2.2 ⊆
          extFormula (ts.map stepOfTriple) := by
      intro ts t ht
      induction ts with
      | nil => simp at ht
      | cons a rest ih =>
        rcases List.mem_cons.1 ht with rfl | ht
        · simp only [List.map_cons]
          exact Finset.subset_union_left
        · simp only [List.map_cons]
          exact (ih ht).trans Finset.subset_union_right
    intro d x w hd hdk hx hw
    exact (hsub_map triples (d, x, w) (hmem_triples d x w hd hdk hx hw)).trans
      Finset.subset_union_right
  have hΦ₁_bound : ∀ v ∈ formulaVars Φ₁, v < nextVar := by
    intro v hv
    rw [formulaVars_union, Finset.mem_union] at hv
    rcases hv with hv | hv
    · have := var_lt_of_mem_BPHPNat hv
      simp only [nextVar]; omega
    · have hvars_map : ∀ (ts : List (ℕ × ℕ × ℕ)),
          (∀ t ∈ ts, 2 ≤ t.1 ∧ t.1 ≤ k ∧ t.2.1 < n + 1 ∧ t.2.2 < 2 ^ t.1) →
          ∀ u ∈ formulaVars (extFormula (ts.map stepOfTriple)), u < nextVar := by
        intro ts hts u hu
        induction ts with
        | nil => simp [extFormula_nil, formulaVars_empty] at hu
        | cons t rest ih =>
          rcases t with ⟨d, x, w⟩
          rcases hts (d, x, w) List.mem_cons_self with ⟨hd, hdk, hx, hw⟩
          simp only [List.map_cons, extFormula_cons, stepOfTriple, formulaVars_union,
            Finset.mem_union]
            at hu
          rcases hu with hu | hu
          · rw [mem_formulaVars_extTriple] at hu
            rcases hu with rfl | rfl | rfl
            · exact pVar_lt_next hk hx hd hdk hw
            · by_cases hd2 : d - 1 ≤ 1
              · simp only [prefLit, hd2, ↓reduceIte]
                have := bitMatchLit_var_lt (k := k) (x := x) (ℓ := 0)
                  (b := Nat.testBit (w % 2 ^ (d - 1)) 0) hx (by omega)
                simp only [nextVar]; omega
              · simp only [prefLit, hd2, ↓reduceIte]
                exact pVar_lt_next hk hx (by omega) (by omega) (Nat.mod_lt _ (by positivity))
            · have := bitMatchLit_var_lt (k := k) (x := x) (ℓ := d - 1)
                (b := Nat.testBit w (d - 1)) hx (by omega)
              simp only [nextVar]; omega
          · exact ih (fun a ha => hts a (List.mem_cons_of_mem _ ha)) hu
      exact hvars_map triples htriples_prop v hv
  -- Helper: two-literal nontautologicality when variables differ.
  have hc2 : ∀ a b : Literal ℕ, a.1 ≠ b.1 → IsClause ({a, b} : Finset (Literal ℕ)) := by
    intro ⟨va, ba⟩ ⟨vb, bb⟩ hne ⟨l, hl, hnl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hnl
    have hneq : ∀ c : Literal ℕ, c.negate ≠ c := fun ⟨_, e⟩ => by
      cases e <;> simp [Std.Sat.Literal.negate]
    rcases hl with rfl | rfl <;> rcases hnl with h | h
    · exact hneq _ h
    · exact hne (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
    · exact hne (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst h).symm)
    · exact hneq _ h
  -- Step 1A: Derive `{(pVar k x d w, false), bitMatchLit k x ℓ (Nat.testBit w ℓ)}` for all
  -- `2 ≤ d ≤ k`, `x < n + 1`, `w < 2^d`, `ℓ < d`.
  have hbuild_imply : ∀ d ≤ k, 2 ≤ d →
      ∃ cs : List (Finset (Literal ℕ)), ChainSteps Φ₁ cs ∧
        (∀ d' ≤ d, 2 ≤ d' → ∀ x < n + 1, ∀ w < 2 ^ d', ∀ ℓ < d',
          {(pVar k x d' w, false), bitMatchLit k x ℓ (Nat.testBit w ℓ)} ∈ addClauses Φ₁ cs) ∧
        cs.length ≤ (d - 2) * ((n + 1) * n * k) := by
    intro d
    induction d with
    | zero => intro _ hd; omega
    | succ d ih =>
      intro hdk hd
      by_cases hd1 : d = 1
      · subst hd1
        refine ⟨[], chainSteps_nil Φ₁, ?_, by simp⟩
        intro d' hd'2 h2d' x hx w hw ℓ hℓ
        have hd'_eq : d' = 2 := by omega
        subst hd'_eq
        have hsub := hmem_extTriple 2 x w (by omega) hdk hx hw
        rw [addClauses_eq_union]
        apply Finset.mem_union_left
        apply hsub
        by_cases hℓ0 : ℓ = 0
        · subst hℓ0
          simp [mem_extTriple, prefLit]
        · have hℓ1 : ℓ = 1 := by omega
          subst hℓ1
          simp [mem_extTriple]
      · have hd2 : 2 ≤ d := by omega
        obtain ⟨csPrev, hcsPrev, hmemPrev, hlenPrev⟩ := ih (by omega) hd2
        let Ψ₀ := addClauses Φ₁ csPrev
        let items : List (ℕ × ℕ × ℕ) :=
          (List.range (n + 1)).flatMap fun x =>
            (List.range (2 ^ (d + 1))).flatMap fun w =>
              (List.range d).map fun ℓ => (x, w, ℓ)
        let clauseOf : ℕ × ℕ × ℕ → Finset (Literal ℕ)
          | (x, w, ℓ) => {(pVar k x (d + 1) w, false), bitMatchLit k x ℓ (Nat.testBit w ℓ)}
        let csNew := items.map clauseOf
        have hstep_item : ∀ it ∈ items, IsResolvent Ψ₀ (clauseOf it) := by
          rintro ⟨x, w, ℓ⟩ hit
          simp only [items, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hit
          rcases hit with ⟨x', hx', w', hw', ℓ', hℓ', rfl, rfl, rfl⟩
          have hw_mod : w' % 2 ^ d < 2 ^ d := Nat.mod_lt _ (by positivity)
          have h1 : {(pVar k x' (d + 1) w', false), (pVar k x' d (w' % 2 ^ d), true)} ∈ Ψ₀ := by
            have hsub := hmem_extTriple (d + 1) x' w' (by omega) hdk hx' hw'
            have hpref : prefLit k x' d (w' % 2 ^ d) = (pVar k x' d (w' % 2 ^ d), true) := by
              simp [prefLit, show ¬ (d ≤ 1) by omega]
            refine mem_addClauses.2 (Or.inl (hsub ?_))
            simp [mem_extTriple, hpref]
          have h2 : {(pVar k x' d (w' % 2 ^ d), false),
              bitMatchLit k x' ℓ' (Nat.testBit w' ℓ')} ∈ Ψ₀ := by
            have hbit : Nat.testBit (w' % 2 ^ d) ℓ' = Nat.testBit w' ℓ' :=
              testBit_mod_two_pow_of_lt hℓ'
            simpa [hbit] using hmemPrev d le_rfl hd2 x' hx' (w' % 2 ^ d) hw_mod ℓ' hℓ'
          have hne_pd : pVar k x' (d + 1) w' ≠ pVar k x' d (w' % 2 ^ d) := fun heq => by
            have := (pVar_inj hk (by omega) hdk hw' hd2 (by omega) hw_mod heq).2.1
            omega
          have hne_b1 : pVar k x' (d + 1) w' ≠ (bitMatchLit k x' ℓ' (Nat.testBit w' ℓ')).1 := by
            have hlt := bitMatchLit_var_lt (k := k) (x := x') (ℓ := ℓ')
              (b := Nat.testBit w' ℓ') hx' (by omega)
            have hge := pVar_ge_base k x' (d + 1) w'
            omega
          have hne_b2 : pVar k x' d (w' % 2 ^ d) ≠
              (bitMatchLit k x' ℓ' (Nat.testBit w' ℓ')).1 := by
            have hlt := bitMatchLit_var_lt (k := k) (x := x') (ℓ := ℓ')
              (b := Nat.testBit w' ℓ') hx' (by omega)
            have hge := pVar_ge_base k x' d (w' % 2 ^ d)
            omega
          refine isResolvent_resolve_general h1 h2 (pVar k x' d (w' % 2 ^ d), true)
            (by simp) (by simp [Std.Sat.Literal.negate]) (hc2 _ _ hne_b1) ?_
          ext l
          simp only [clauseOf, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton, Std.Sat.Literal.negate]
          constructor
          · rintro (rfl | rfl)
            · left; refine ⟨fun h => hne_pd (congrArg Prod.fst h), Or.inl rfl⟩
            · right; refine ⟨fun h => hne_b2 (congrArg Prod.fst h).symm, Or.inr rfl⟩
          · rintro (⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
            · exact Or.inl rfl
            · exact absurd rfl h
            · simp at h
            · exact Or.inr rfl
        have hcsNew : ChainSteps Ψ₀ csNew := by
          intro t ht
          have ht' : t < items.length := by simpa [csNew] using ht
          rw [show csNew[t]'ht = clauseOf (items[t]'ht') by simp [csNew]]
          exact isResolvent_mono (fun D hD => mem_addClauses.2 (Or.inl hD))
            (hstep_item _ (List.getElem_mem ht'))
        have hlenNew : csNew.length ≤ (n + 1) * n * k := by
          have hlen_items : items.length = (n + 1) * (2 ^ (d + 1) * d) := by
            have h3 : ∀ l₁ l₂ l₃ : List ℕ,
                (l₁.flatMap fun x => l₂.flatMap fun w => l₃.map fun ℓ => (x, w, ℓ)).length =
                l₁.length * (l₂.length * l₃.length) := by
              intro l₁ l₂ l₃
              induction l₁ with
              | nil => simp
              | cons x r ih1 =>
                simp only [List.flatMap_cons, List.length_append, List.length_cons, ih1]
                have h2 : (l₂.flatMap fun w => l₃.map fun ℓ => (x, w, ℓ)).length =
                    l₂.length * l₃.length := by
                  induction l₂ with
                  | nil => simp
                  | cons _ r2 ih2 => simp [ih2, Nat.succ_mul]; omega
                rw [h2, Nat.succ_mul]; omega
            rw [h3, List.length_range, List.length_range, List.length_range]
          have hpow : 2 ^ (d + 1) ≤ n := Nat.pow_le_pow_right (by omega) hdk
          rw [List.length_map, hlen_items]
          have : 2 ^ (d + 1) * d ≤ n * k := Nat.mul_le_mul hpow (by omega)
          nlinarith
        refine ⟨csPrev ++ csNew, chainSteps_append hcsPrev hcsNew, ?_, ?_⟩
        · intro d' hd' h2d' x hx w hw ℓ hℓ
          by_cases hd'eq : d' = d + 1
          · subst hd'eq
            by_cases hℓd : ℓ = d
            · rw [hℓd]
              have hsub := hmem_extTriple (d + 1) x w (by omega) hdk hx hw
              exact mem_addClauses.2 (Or.inl (hsub (by simp [mem_extTriple])))
            · have hℓlt : ℓ < d := by omega
              refine mem_addClauses.2 (Or.inr (List.mem_append_right _ ?_))
              refine List.mem_map.2 ⟨(x, w, ℓ), ?_, rfl⟩
              simp only [items, List.mem_flatMap, List.mem_map, List.mem_range]
              exact ⟨x, hx, w, hw, ℓ, hℓlt, rfl⟩
          · have hprev := hmemPrev d' (by omega) h2d' x hx w hw ℓ hℓ
            rw [addClauses_eq_union, List.toFinset_append, ← Finset.union_assoc]
            exact Finset.mem_union_left _ (by rw [← addClauses_eq_union]; exact hprev)
        · rw [List.length_append]
          have : d + 1 - 2 = (d - 2) + 1 := by omega
          rw [this, Nat.add_mul, one_mul]
          omega
  obtain ⟨csImply, hcsImply, hmemImply, hlenImply⟩ := hbuild_imply k le_rfl hk
  let Φ₂ := addClauses Φ₁ csImply
  have himply_k : ∀ x < n + 1, ∀ h < n, ∀ ℓ < k,
      {(pVar k x k h, false), bitMatchLit k x ℓ (Nat.testBit h ℓ)} ∈ Φ₂ := fun x hx h hh ℓ hℓ =>
    hmemImply k le_rfl hk x hx h hh ℓ hℓ
  -- Step 1B: Derive `unaryHoleClause L x y h` for all `x, y < n + 1`, `x ≠ y`, `h < n`.
  have hderive_hole : ∀ {x y h : ℕ}, x < n + 1 → y < n + 1 → x ≠ y → h < n →
      ∀ Ψ, Φ₂ ⊆ Ψ →
      ∃ cs : List (Finset (Literal ℕ)), ChainSteps Ψ cs ∧
        unaryHoleClause L x y h ∈ addClauses Ψ cs ∧ cs.length ≤ 2 * k := by
    intro x y h hx hy hxy hh Ψ hΨ
    let remX (r : ℕ) : Finset (Literal ℕ) :=
      ((Finset.range k).filter fun ℓ => r ≤ ℓ).image
        fun ℓ => (bitMatchLit k x ℓ (Nat.testBit h ℓ)).negate
    let remY (r : ℕ) : Finset (Literal ℕ) :=
      ((Finset.range k).filter fun ℓ => r ≤ ℓ).image
        fun ℓ => (bitMatchLit k y ℓ (Nat.testBit h ℓ)).negate
    let P1 (r : ℕ) : Finset (Literal ℕ) :=
      (if r = 0 then ∅ else {(pVar k x k h, false)}) ∪ remX r ∪ remY 0
    let P2 (r : ℕ) : Finset (Literal ℕ) :=
      {(pVar k x k h, false)} ∪ (if r = 0 then ∅ else {(pVar k y k h, false)}) ∪ remY r
    have hneg_ne : ∀ l : Literal ℕ, l.negate ≠ l := fun ⟨_, b⟩ => by
      cases b <;> simp [Std.Sat.Literal.negate]
    have fst_ne : ∀ {a b : Literal ℕ}, a.1 ≠ b.1 → a.negate ≠ b := fun {a b} hne heq =>
      hne (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq)
    have hP1_clause : ∀ r ≤ k, IsClause (P1 r) := by
      intro r _
      apply isClause_of_sub_nontaut
      intro l₁ hl₁ l₂ hl₂ hneg
      have parse : ∀ l ∈ P1 r, l = (pVar k x k h, false) ∨
          (∃ ℓ < k, l = (bitMatchLit k x ℓ (Nat.testBit h ℓ)).negate) ∨
          (∃ ℓ < k, l = (bitMatchLit k y ℓ (Nat.testBit h ℓ)).negate) := by
        intro l hl
        simp only [P1, remX, remY, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range] at hl
        rcases hl with (h1 | ⟨ℓ, ⟨hℓ, _⟩, rfl⟩) | ⟨ℓ, ⟨hℓ, _⟩, rfl⟩
        · split_ifs at h1
          · simp at h1
          · exact Or.inl (Finset.mem_singleton.1 h1)
        · exact Or.inr (Or.inl ⟨ℓ, hℓ, rfl⟩)
        · exact Or.inr (Or.inr ⟨ℓ, hℓ, rfl⟩)
      have hp_ne_b : ∀ u < n + 1, ∀ ℓ < k,
          pVar k x k h ≠ (bitMatchLit k u ℓ (Nat.testBit h ℓ)).negate.1 := by
        intro u hu ℓ hℓ
        have hlt := bitMatchLit_var_lt (k := k) (x := u) (ℓ := ℓ) (b := Nat.testBit h ℓ) hu hℓ
        have hge := pVar_ge_base k x k h
        simp only [Std.Sat.Literal.negate]; omega
      rcases parse l₁ hl₁ with rfl | ⟨ℓ₁, hℓ₁, rfl⟩ | ⟨ℓ₁, hℓ₁, rfl⟩ <;>
      rcases parse l₂ hl₂ with rfl | ⟨ℓ₂, hℓ₂, rfl⟩ | ⟨ℓ₂, hℓ₂, rfl⟩
      · exact hneg_ne _ hneg
      · exact fst_ne (hp_ne_b x hx ℓ₂ hℓ₂) hneg
      · exact fst_ne (hp_ne_b y hy ℓ₂ hℓ₂) hneg
      · exact fst_ne (hp_ne_b x hx ℓ₁ hℓ₁).symm hneg
      · by_cases hℓ : ℓ₁ = ℓ₂
        · subst hℓ; exact hneg_ne _ hneg
        · exact fst_ne (fun heq => hℓ (bitMatchLit_inj hℓ₁ hℓ₂
            (by simpa [Std.Sat.Literal.negate] using heq)).2) hneg
      · exact fst_ne (fun heq => hxy (bitMatchLit_inj hℓ₁ hℓ₂
          (by simpa [Std.Sat.Literal.negate] using heq)).1) hneg
      · exact fst_ne (hp_ne_b y hy ℓ₁ hℓ₁).symm hneg
      · exact fst_ne (fun heq => hxy (bitMatchLit_inj hℓ₂ hℓ₁
          (by simpa [Std.Sat.Literal.negate] using heq.symm)).1) hneg
      · by_cases hℓ : ℓ₁ = ℓ₂
        · subst hℓ; exact hneg_ne _ hneg
        · exact fst_ne (fun heq => hℓ (bitMatchLit_inj hℓ₁ hℓ₂
            (by simpa [Std.Sat.Literal.negate] using heq)).2) hneg
    have hP2_clause : ∀ r ≤ k, IsClause (P2 r) := by
      intro r _
      apply isClause_of_sub_nontaut
      intro l₁ hl₁ l₂ hl₂ hneg
      have parse : ∀ l ∈ P2 r, l = (pVar k x k h, false) ∨ l = (pVar k y k h, false) ∨
          (∃ ℓ < k, l = (bitMatchLit k y ℓ (Nat.testBit h ℓ)).negate) := by
        intro l hl
        simp only [P2, remY, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_filter, Finset.mem_range] at hl
        rcases hl with (rfl | h2) | ⟨ℓ, ⟨hℓ, _⟩, rfl⟩
        · exact Or.inl rfl
        · split_ifs at h2
          · simp at h2
          · exact Or.inr (Or.inl (Finset.mem_singleton.1 h2))
        · exact Or.inr (Or.inr ⟨ℓ, hℓ, rfl⟩)
      have hp_ne_b : ∀ u < n + 1, ∀ ℓ < k,
          pVar k u k h ≠ (bitMatchLit k y ℓ (Nat.testBit h ℓ)).negate.1 := by
        intro u _ ℓ hℓ
        have hlt := bitMatchLit_var_lt (k := k) (x := y) (ℓ := ℓ) (b := Nat.testBit h ℓ) hy hℓ
        have hge := pVar_ge_base k u k h
        simp only [Std.Sat.Literal.negate]; omega
      rcases parse l₁ hl₁ with rfl | rfl | ⟨ℓ₁, hℓ₁, rfl⟩ <;>
      rcases parse l₂ hl₂ with rfl | rfl | ⟨ℓ₂, hℓ₂, rfl⟩
      · exact hneg_ne _ hneg
      · simp [Std.Sat.Literal.negate] at hneg
      · exact fst_ne (hp_ne_b x hx ℓ₂ hℓ₂) hneg
      · simp [Std.Sat.Literal.negate] at hneg
      · exact hneg_ne _ hneg
      · exact fst_ne (hp_ne_b y hy ℓ₂ hℓ₂) hneg
      · exact fst_ne (hp_ne_b x hx ℓ₁ hℓ₁).symm hneg
      · exact fst_ne (hp_ne_b y hy ℓ₁ hℓ₁).symm hneg
      · by_cases hℓ : ℓ₁ = ℓ₂
        · subst hℓ; exact hneg_ne _ hneg
        · exact fst_ne (fun heq => hℓ (bitMatchLit_inj hℓ₁ hℓ₂
            (by simpa [Std.Sat.Literal.negate] using heq)).2) hneg
    have hP1_zero : P1 0 ∈ Ψ := by
      have heq : P1 0 = bphpNatClause k x y h := by
        ext l
        simp [P1, remX, remY, bphpNatClause]
      rw [heq]
      exact hΨ (mem_addClauses.2 (Or.inl (Finset.mem_union_left _
        (bphpNatClause_mem_BPHPNat hx hy hxy hh))))
    have hstep1 : ∀ j < k, ∀ Ω, P1 j ∈ Ω → Ψ ⊆ Ω → IsResolvent Ω (P1 (j + 1)) := by
      intro j hj Ω hPj hΨΩ
      have himp : {(pVar k x k h, false), bitMatchLit k x j (Nat.testBit h j)} ∈ Ω :=
        hΨΩ (hΨ (himply_k x hx h hh j hj))
      refine isResolvent_resolve_general hPj himp (bitMatchLit k x j (Nat.testBit h j)).negate
        ?_ ?_ (hP1_clause (j + 1) (by omega)) ?_
      · simp only [P1, remX, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range]
        left; right; exact ⟨j, ⟨hj, le_rfl⟩, rfl⟩
      · simp
      · ext l
        simp only [P1, remX, remY, Nat.succ_ne_zero, ↓reduceIte, Finset.mem_union, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range]
        have hne_pb : pVar k x k h ≠ (bitMatchLit k x j (Nat.testBit h j)).1 := by
          have hlt := bitMatchLit_var_lt (k := k) (x := x) (ℓ := j) (b := Nat.testBit h j) hx hj
          have hge := pVar_ge_base k x k h
          omega
        constructor
        · rintro ((rfl | ⟨ℓ, ⟨hℓ, hjℓ⟩, rfl⟩) | ⟨ℓ, ⟨hℓ, _⟩, rfl⟩)
          · right
            refine ⟨fun heq => hne_pb
              (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq), Or.inl rfl⟩
          · left
            refine ⟨fun heq => ?_, Or.inl (Or.inr ⟨ℓ, ⟨hℓ, by omega⟩, rfl⟩)⟩
            have := (bitMatchLit_inj hℓ hj
              (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq)).2
            omega
          · left
            refine ⟨fun heq => hxy (bitMatchLit_inj hj hℓ
              (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst heq).symm)).1,
              Or.inr ⟨ℓ, ⟨hℓ, Nat.zero_le _⟩, rfl⟩⟩
        · rintro (⟨hne, (h1 | ⟨ℓ, ⟨hℓ, hjℓ⟩, rfl⟩) | ⟨ℓ, ⟨hℓ, _⟩, rfl⟩⟩ | ⟨hne, rfl | h2⟩)
          · split_ifs at h1
            · simp at h1
            · exact Or.inl (Or.inl (Finset.mem_singleton.1 h1))
          · have hℓj : ℓ ≠ j := fun h => hne (by subst h; rfl)
            exact Or.inl (Or.inr ⟨ℓ, ⟨hℓ, by omega⟩, rfl⟩)
          · exact Or.inr ⟨ℓ, ⟨hℓ, Nat.zero_le _⟩, rfl⟩
          · exact Or.inl (Or.inl rfl)
          · exact absurd (by simpa [Std.Sat.Literal.negate] using h2) hne
    have hP1k_eq : P1 k = P2 0 := by
      ext l
      simp only [P1, P2, remX, remY, show k ≠ 0 by omega, ↓reduceIte, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
        Finset.notMem_empty, or_false]
      constructor
      · rintro ((rfl | ⟨ℓ, ⟨hℓ, hkℓ⟩, _⟩) | h)
        · exact Or.inl rfl
        · omega
        · exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
    have hstep2 : ∀ j < k, ∀ Ω, P2 j ∈ Ω → Ψ ⊆ Ω → IsResolvent Ω (P2 (j + 1)) := by
      intro j hj Ω hPj hΨΩ
      have himp : {(pVar k y k h, false), bitMatchLit k y j (Nat.testBit h j)} ∈ Ω :=
        hΨΩ (hΨ (himply_k y hy h hh j hj))
      refine isResolvent_resolve_general hPj himp (bitMatchLit k y j (Nat.testBit h j)).negate
        ?_ ?_ (hP2_clause (j + 1) (by omega)) ?_
      · simp only [P2, remY, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range]
        right; exact ⟨j, ⟨hj, le_rfl⟩, rfl⟩
      · simp
      · ext l
        simp only [P2, remY, Nat.succ_ne_zero, ↓reduceIte, Finset.mem_union, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range]
        have hne_p : ∀ u < n + 1, pVar k u k h ≠ (bitMatchLit k y j (Nat.testBit h j)).1 := by
          intro u _
          have hlt := bitMatchLit_var_lt (k := k) (x := y) (ℓ := j) (b := Nat.testBit h j) hy hj
          have hge := pVar_ge_base k u k h
          omega
        constructor
        · rintro ((rfl | rfl) | ⟨ℓ, ⟨hℓ, hjℓ⟩, rfl⟩)
          · left
            refine ⟨fun heq => hne_p x hx
              (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq), Or.inl (Or.inl rfl)⟩
          · right
            refine ⟨fun heq => hne_p y hy
              (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq), Or.inl rfl⟩
          · left
            refine ⟨fun heq => ?_, Or.inr ⟨ℓ, ⟨hℓ, by omega⟩, rfl⟩⟩
            have := (bitMatchLit_inj hℓ hj
              (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq)).2
            omega
        · rintro (⟨hne, (rfl | h2) | ⟨ℓ, ⟨hℓ, hjℓ⟩, rfl⟩⟩ | ⟨hne, rfl | h2⟩)
          · exact Or.inl (Or.inl rfl)
          · split_ifs at h2
            · simp at h2
            · exact Or.inl (Or.inr (Finset.mem_singleton.1 h2))
          · have hℓj : ℓ ≠ j := fun h => hne (by subst h; rfl)
            exact Or.inr ⟨ℓ, ⟨hℓ, by omega⟩, rfl⟩
          · exact Or.inl (Or.inr rfl)
          · exact absurd (by simpa [Std.Sat.Literal.negate] using h2) hne
    let s1 := (List.range k).map fun j => P1 (j + 1)
    let s2 := (List.range k).map fun j => P2 (j + 1)
    have hc1 : ChainSteps Ψ s1 := chainSteps_range_map k P1 Ψ hP1_zero hstep1
    have hP20_mem : P2 0 ∈ addClauses Ψ s1 := by
      rw [← hP1k_eq]
      refine mem_addClauses.2 (Or.inr (List.mem_map.2 ⟨k - 1, List.mem_range.2 (by omega),
        by simp [show k - 1 + 1 = k by omega]⟩))
    have hc2_chain : ChainSteps (addClauses Ψ s1) s2 :=
      chainSteps_range_map k P2 (addClauses Ψ s1) hP20_mem
        fun j hj Ω hPj hsub => hstep2 j hj Ω hPj fun D hD => hsub (mem_addClauses.2 (Or.inl hD))
    have hP2k_eq : P2 k = unaryHoleClause L x y h := by
      ext l
      simp only [P2, remY, unaryHoleClause_eq, L, show k ≠ 0 by omega, ↓reduceIte, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range, Std.Sat.Literal.negate]
      constructor
      · rintro ((rfl | rfl) | ⟨ℓ, ⟨hℓ, hkℓ⟩, _⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
      · rintro (rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
    refine ⟨s1 ++ s2, chainSteps_append hc1 hc2_chain, ?_, by simp [s1, s2]; omega⟩
    rw [← hP2k_eq]
    refine mem_addClauses.2 (Or.inr (List.mem_append_right _
      (List.mem_map.2 ⟨k - 1, List.mem_range.2 (by omega),
        by simp [show k - 1 + 1 = k by omega]⟩)))
  -- Collect hole derivations across all `(x, y, h)` with `x ≠ y`.
  let holeTriples : List (ℕ × ℕ × ℕ) :=
    ((List.range (n + 1)).flatMap fun x =>
      (List.range (n + 1)).flatMap fun y =>
        (List.range n).map fun h => (x, y, h)).filter fun p => p.1 ≠ p.2.1
  have hhole_triples_len : holeTriples.length ≤ (n + 1) * (n + 1) * n := by
    have h1 : holeTriples.length ≤ ((List.range (n + 1)).flatMap fun x =>
      (List.range (n + 1)).flatMap fun y =>
        (List.range n).map fun h => (x, y, h)).length := List.length_filter_le _ _
    have h3 : ∀ l₁ l₂ l₃ : List ℕ,
        (l₁.flatMap fun x => l₂.flatMap fun y => l₃.map fun h => (x, y, h)).length =
        l₁.length * (l₂.length * l₃.length) := by
      intro l₁ l₂ l₃
      induction l₁ with
      | nil => simp
      | cons x r ih1 =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih1]
        have h2 : (l₂.flatMap fun y => l₃.map fun h => (x, y, h)).length =
            l₂.length * l₃.length := by
          induction l₂ with
          | nil => simp
          | cons _ r2 ih2 => simp [ih2, Nat.succ_mul]; omega
        rw [h2, Nat.succ_mul]; omega
    rw [h3, List.length_range, List.length_range] at h1
    nlinarith
  have build_holes : ∀ (l : List (ℕ × ℕ × ℕ)),
      (∀ p ∈ l, p.1 < n + 1 ∧ p.2.1 < n + 1 ∧ p.2.2 < n ∧ p.1 ≠ p.2.1) →
      ∃ cs : List (Finset (Literal ℕ)), ChainSteps Φ₂ cs ∧
        (∀ p ∈ l, unaryHoleClause L p.1 p.2.1 p.2.2 ∈ addClauses Φ₂ cs) ∧
        cs.length ≤ l.length * (2 * k) := by
    intro l hl
    induction l with
    | nil => exact ⟨[], chainSteps_nil _, fun _ h => by simp at h, by simp⟩
    | cons p rest ih =>
      rcases p with ⟨x, y, h⟩
      obtain ⟨cs1, hcs1, hmem1, hlen1⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      rcases hl (x, y, h) List.mem_cons_self with ⟨hx, hy, hh, hxy⟩
      obtain ⟨cs2, hcs2, hmem2, hlen2⟩ := hderive_hole hx hy hxy hh (addClauses Φ₂ cs1)
        fun D hD => mem_addClauses.2 (Or.inl hD)
      refine ⟨cs1 ++ cs2, chainSteps_append hcs1 hcs2, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simpa [addClauses_eq_union, List.toFinset_append, Finset.union_assoc] using hmem2
        · rw [addClauses_eq_union, List.toFinset_append, ← Finset.union_assoc]
          exact Finset.mem_union_left _ (by rw [← addClauses_eq_union]; exact hmem1 q hq)
      · rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
  obtain ⟨csHoles, hcsHoles, hholes_mem, hlenHoles⟩ := build_holes holeTriples (by
    intro ⟨x, y, h⟩ hp
    simp only [holeTriples, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
      decide_eq_true_eq] at hp
    rcases hp with ⟨⟨x', hx', y', hy', h', hh', heq⟩, hne⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨hx', hy', hh', hne⟩)
  let Φ₃ := addClauses Φ₂ csHoles
  -- Step 1C: Derive `unaryPigeonClause n L x` for each pigeon `x < n + 1`.
  have hderive_pig : ∀ {x : ℕ}, x < n + 1 → ∀ Ψ, Φ₁ ⊆ Ψ →
      ∃ cs : List (Finset (Literal ℕ)), ChainSteps Ψ cs ∧
        unaryPigeonClause n L x ∈ addClauses Ψ cs ∧ cs.length ≤ 4 * n * k := by
    intro x hx Ψ hΨ
    -- Branch clause: `{(prefLit k x (d-1) u).negate, (pVar k x d u, true), (pVar k x d (u +
    -- 2^(d-1)), true)}`
    let branchC (d u : ℕ) : Finset (Literal ℕ) :=
      {(prefLit k x (d - 1) u).negate, (pVar k x d u, true), (pVar k x d (u + 2 ^ (d - 1)), true)}
    have hbranch_res : ∀ d ≤ k, 2 ≤ d → ∀ u < 2 ^ (d - 1), IsResolvent Ψ (branchC d u) := by
      intro d hdk hd u hu
      have hu_lt1 : u < 2 ^ d := hu.trans (Nat.pow_lt_pow_right (by omega) (by omega))
      have hu_lt2 : u + 2 ^ (d - 1) < 2 ^ d := by
        have h2d : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
          calc 2 ^ d = 2 ^ ((d - 1) + 1) := by congr 1; omega
            _ = 2 ^ (d - 1) * 2 := pow_succ _ _
            _ = 2 ^ (d - 1) + 2 ^ (d - 1) := by ring
        omega
      have hmod1 : u % 2 ^ (d - 1) = u := Nat.mod_eq_of_lt hu
      have hmod2 : (u + 2 ^ (d - 1)) % 2 ^ (d - 1) = u := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu]
      have hbit1 : Nat.testBit u (d - 1) = false := testBit_of_lt_two_pow hu
      have hbit2 : Nat.testBit (u + 2 ^ (d - 1)) (d - 1) = true := testBit_add_two_pow_self hu
      have hC1 : {(pVar k x d u, true), (prefLit k x (d - 1) u).negate,
          (bitMatchLit k x (d - 1) false).negate} ∈ Ψ := by
        have hsub := hmem_extTriple d x u hd hdk hx hu_lt1
        refine hΨ (hsub ?_)
        simp [mem_extTriple, hmod1, hbit1]
      have hC2 : {(pVar k x d (u + 2 ^ (d - 1)), true), (prefLit k x (d - 1) u).negate,
          (bitMatchLit k x (d - 1) true).negate} ∈ Ψ := by
        have hsub := hmem_extTriple d x (u + 2 ^ (d - 1)) hd hdk hx hu_lt2
        refine hΨ (hsub ?_)
        simp [mem_extTriple, hmod2, hbit2]
      have hbit_neg : (bitMatchLit k x (d - 1) false).negate.negate =
          (bitMatchLit k x (d - 1) true).negate := by
        simp [bitMatchLit, Std.Sat.Literal.negate]
      have hne_pref_p : ∀ w < 2 ^ d, (prefLit k x (d - 1) u).1 ≠ pVar k x d w := by
        intro w hw heq
        by_cases hd2 : d - 1 ≤ 1
        · simp only [prefLit, hd2, ↓reduceIte] at heq
          have hlt := bitMatchLit_var_lt (k := k) (x := x) (ℓ := 0) (b := Nat.testBit u 0)
            hx (by omega)
          have hge := pVar_ge_base k x d w
          omega
        · simp only [prefLit, hd2, ↓reduceIte] at heq
          have := (pVar_inj hk (by omega) (by omega) hu hd hdk hw heq).2.1
          omega
      have hne_p_b : ∀ w < 2 ^ d, pVar k x d w ≠ (bitMatchLit k x (d - 1) false).1 := by
        intro w _
        have hlt := bitMatchLit_var_lt (k := k) (x := x) (ℓ := d - 1) (b := false) hx (by omega)
        have hge := pVar_ge_base k x d w
        omega
      have hne_pref_b : (prefLit k x (d - 1) u).1 ≠ (bitMatchLit k x (d - 1) false).1 := by
        intro heq
        by_cases hd2 : d - 1 ≤ 1
        · simp only [prefLit, hd2, ↓reduceIte] at heq
          have := (bitMatchLit_inj (by omega) (by omega) heq).2
          omega
        · simp only [prefLit, hd2, ↓reduceIte] at heq
          have hlt := bitMatchLit_var_lt (k := k) (x := x) (ℓ := d - 1) (b := false) hx (by omega)
          have hge := pVar_ge_base k x (d - 1) u
          omega
      have hclause_br : IsClause (branchC d u) := by
        apply isClause_of_sub_nontaut
        intro l₁ hl₁ l₂ hl₂ hneg
        have hneq : ∀ a : Literal ℕ, a.negate ≠ a := fun ⟨_, b⟩ => by
          cases b <;> simp [Std.Sat.Literal.negate]
        have fst_ne : ∀ {a b : Literal ℕ}, a.1 ≠ b.1 → a.negate ≠ b := fun hne heq =>
          hne (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq)
        simp only [branchC, Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
        rcases hl₁ with rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl
        · exact hneq _ hneg
        · exact fst_ne (by simpa [Std.Sat.Literal.negate] using hne_pref_p u hu_lt1) hneg
        · exact fst_ne (by simpa [Std.Sat.Literal.negate] using hne_pref_p (u + 2 ^ (d - 1)) hu_lt2)
            hneg
        · exact fst_ne (by simpa [Std.Sat.Literal.negate] using (hne_pref_p u hu_lt1).symm) hneg
        · exact hneq _ hneg
        · simp [Std.Sat.Literal.negate] at hneg
        · exact fst_ne (by simpa [Std.Sat.Literal.negate] using
            (hne_pref_p (u + 2 ^ (d - 1)) hu_lt2).symm) hneg
        · simp [Std.Sat.Literal.negate] at hneg
        · exact hneq _ hneg
      refine isResolvent_resolve_general hC1 hC2 (bitMatchLit k x (d - 1) false).negate
        (by simp) (by rw [hbit_neg]; simp) hclause_br ?_
      rw [hbit_neg]
      ext l
      simp only [branchC, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · left
          refine ⟨fun heq => hne_pref_b
            (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq), Or.inr (Or.inl rfl)⟩
        · left
          refine ⟨fun heq => hne_p_b u hu_lt1
            (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq), Or.inl rfl⟩
        · right
          refine ⟨fun heq => hne_p_b (u + 2 ^ (d - 1)) hu_lt2
            (by simpa [bitMatchLit, Std.Sat.Literal.negate] using congrArg Prod.fst heq),
              Or.inl rfl⟩
      · rintro (⟨h, rfl | rfl | rfl⟩ | ⟨h, rfl | rfl | rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact absurd rfl h
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact absurd rfl h
    -- Level clause: `{(pVar k x d w, true) | w < 2^d}`.
    let levelC (d : ℕ) : Finset (Literal ℕ) :=
      (Finset.range (2 ^ d)).image fun w => (pVar k x d w, true)
    have hbuild_level : ∀ d ≤ k, 2 ≤ d →
        ∃ cs : List (Finset (Literal ℕ)), ChainSteps Ψ cs ∧
          levelC d ∈ addClauses Ψ cs ∧ cs.length ≤ 3 * (d - 1) * n := by
      intro d
      induction d with
      | zero => intro _ hd; omega
      | succ d ih =>
        intro hdk hd
        by_cases hd1 : d = 1
        · subst hd1
          let b0 := branchC 2 0
          let b1 := branchC 2 1
          have hb0 : IsResolvent Ψ b0 := hbranch_res 2 hdk (by omega) 0 (by omega)
          have hb1 : IsResolvent (addClauses Ψ [b0]) b1 :=
            isResolvent_mono (fun D hD => mem_addClauses.2 (Or.inl hD))
              (hbranch_res 2 hdk (by omega) 1 (by omega))
          have hlev2_clause : IsClause (levelC 2) := by
            apply isClause_of_sub_nontaut
            intro l₁ hl₁ l₂ hl₂ hneg
            simp only [levelC, Finset.mem_image, Finset.mem_range] at hl₁ hl₂
            rcases hl₁ with ⟨_, _, rfl⟩; rcases hl₂ with ⟨_, _, rfl⟩
            simp [Std.Sat.Literal.negate] at hneg
          have hlev2_res : IsResolvent (addClauses Ψ [b0, b1]) (levelC 2) := by
            have h0m : b0 ∈ addClauses Ψ [b0, b1] := mem_addClauses.2 (Or.inr (by simp))
            have h1m : b1 ∈ addClauses Ψ [b0, b1] := mem_addClauses.2 (Or.inr (by simp))
            have hpref0 : (prefLit k x 1 0).negate = (2 * (x * k), true) := by
              simp [prefLit, bitMatchLit, Std.Sat.Literal.negate]
            refine isResolvent_resolve_general h0m h1m (2 * (x * k), true)
              (by simp [b0, branchC, hpref0])
              (by simp [b1, branchC, prefLit, bitMatchLit, Std.Sat.Literal.negate]) hlev2_clause ?_
            ext l
            simp only [levelC, b0, b1, branchC, Finset.mem_image, Finset.mem_range,
              Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
              Std.Sat.Literal.negate]
            have hne_p0 : ∀ w, pVar k x 2 w ≠ 2 * (x * k) := by
              intro w
              have hlt := bitMatchLit_var_lt (k := k) (x := x) (ℓ := 0) (b := true) hx (by omega)
              have hge := pVar_ge_base k x 2 w
              simp only [bitMatchLit] at hlt; omega
            constructor
            · rintro ⟨w, hw, rfl⟩
              have hw4 : w < 4 := by simpa using hw
              interval_cases w
              · left; refine ⟨fun h => hne_p0 0 (congrArg Prod.fst h), Or.inr (Or.inl rfl)⟩
              · right; refine ⟨fun h => hne_p0 1 (congrArg Prod.fst h), Or.inr (Or.inl rfl)⟩
              · left; refine ⟨fun h => hne_p0 2 (congrArg Prod.fst h), Or.inr (Or.inr rfl)⟩
              · right; refine ⟨fun h => hne_p0 3 (congrArg Prod.fst h), Or.inr (Or.inr rfl)⟩
            · rintro (⟨h, rfl | rfl | rfl⟩ | ⟨h, rfl | rfl | rfl⟩)
              · simp [prefLit, bitMatchLit] at h
              · exact ⟨0, by norm_num, rfl⟩
              · exact ⟨2, by norm_num, rfl⟩
              · simp [prefLit, bitMatchLit] at h
              · exact ⟨1, by norm_num, rfl⟩
              · exact ⟨3, by norm_num, rfl⟩
          have hchain3 : ChainSteps Ψ [b0, b1, levelC 2] := by
            have hc01 := chainSteps_append (chainSteps_singleton hb0) (chainSteps_singleton hb1)
            have hadd : addClauses Ψ ([b0] ++ [b1]) = addClauses Ψ [b0, b1] := rfl
            exact chainSteps_append hc01 (hadd ▸ chainSteps_singleton hlev2_res)
          have hn4 : 4 ≤ n := by
            have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
            simpa [n] using this
          refine ⟨[b0, b1, levelC 2], hchain3, mem_addClauses.2 (Or.inr (by simp)), ?_⟩
          simp; omega
        · have hd2 : 2 ≤ d := by omega
          obtain ⟨csPrev, hcsPrev, hlevPrev, hlenPrev⟩ := ih (by omega) hd2
          let Ω₀ := addClauses Ψ csPrev
          -- First add `branchC (d + 1) u` for `u < 2^d`.
          let csBr : List (Finset (Literal ℕ)) :=
            (List.range (2 ^ d)).map fun u => branchC (d + 1) u
          have hcsBr : ChainSteps Ω₀ csBr := by
            intro t ht
            rw [List.length_map, List.length_range] at ht
            rw [List.getElem_map, List.getElem_range]
            exact isResolvent_mono
              (fun D hD => mem_addClauses.2 (Or.inl (mem_addClauses.2 (Or.inl hD))))
              (hbranch_res (d + 1) hdk (by omega) t ht)
          let Ω₁ := addClauses Ω₀ csBr
          -- Next expand `levelC d` to `levelC (d + 1)` in `2^d` resolution steps.
          let expC (r : ℕ) : Finset (Literal ℕ) :=
            ((Finset.range r).image fun u => (pVar k x (d + 1) u, true)) ∪
            ((Finset.range r).image fun u => (pVar k x (d + 1) (u + 2 ^ d), true)) ∪
            (((Finset.range (2 ^ d)).filter fun u => r ≤ u).image fun u => (pVar k x d u, true))
          have hexp_clause : ∀ r ≤ 2 ^ d, IsClause (expC r) := by
            intro r _
            apply isClause_of_sub_nontaut
            intro l₁ hl₁ l₂ hl₂ hneg
            have isPos : ∀ l ∈ expC r, l.2 = true := by
              intro l hl
              simp only [expC, Finset.mem_union, Finset.mem_image] at hl
              rcases hl with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
            have h1 := isPos l₁ hl₁
            have h2 := isPos l₂ hl₂
            rcases l₁ with ⟨v₁, b₁⟩; rcases l₂ with ⟨v₂, b₂⟩
            simp only at h1 h2; subst h1; subst h2
            simp [Std.Sat.Literal.negate] at hneg
          have hexp_zero : expC 0 ∈ Ω₁ := by
            have heq : expC 0 = levelC d := by
              ext l
              simp [expC, levelC]
            rw [heq]
            exact mem_addClauses.2 (Or.inl hlevPrev)
          have hexp_step : ∀ u < 2 ^ d, ∀ Ω, expC u ∈ Ω → Ω₁ ⊆ Ω →
              IsResolvent Ω (expC (u + 1)) := by
            intro u hu Ω hEu hΩ₁Ω
            have hbr : branchC (d + 1) u ∈ Ω :=
              hΩ₁Ω (mem_addClauses.2 (Or.inr (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩)))
            have hpref_d : prefLit k x d u = (pVar k x d u, true) := by
              simp [prefLit, show ¬ (d ≤ 1) by omega]
            have hbr_eq : branchC (d + 1) u =
                {(pVar k x d u, false), (pVar k x (d + 1) u, true),
                  (pVar k x (d + 1) (u + 2 ^ d), true)} := by
              simp [branchC, hpref_d, Std.Sat.Literal.negate]
            have hu1_lt : u < 2 ^ (d + 1) := hu.trans (Nat.pow_lt_pow_right (by omega) (by omega))
            have hu2_lt : u + 2 ^ d < 2 ^ (d + 1) := by
              rw [pow_succ]; omega
            refine isResolvent_resolve_general hEu hbr (pVar k x d u, true)
              (by
                simp only [expC, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_range]
                right; exact ⟨u, ⟨hu, le_rfl⟩, rfl⟩)
              (by rw [hbr_eq]; simp [Std.Sat.Literal.negate])
              (hexp_clause (u + 1) (by omega)) ?_
            rw [hbr_eq]
            ext l
            simp only [expC, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
              Std.Sat.Literal.negate]
            have hne_dd1 : ∀ w < 2 ^ (d + 1), pVar k x (d + 1) w ≠ pVar k x d u :=
              fun w hw heq => by
              have := (pVar_inj hk (by omega) hdk hw hd2 (by omega) hu heq).2.1
              omega
            constructor
            · rintro ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, ⟨hw, huw⟩, rfl⟩)
              · by_cases hwu : w = u
                · subst hwu
                  right; refine ⟨fun h => hne_dd1 w hu1_lt (congrArg Prod.fst h),
                    Or.inr (Or.inl rfl)⟩
                · left
                  have hw1 : w < 2 ^ (d + 1) := by rw [pow_succ]; omega
                  refine ⟨fun h => hne_dd1 w hw1 (congrArg Prod.fst h),
                    Or.inl (Or.inl ⟨w, by omega, rfl⟩)⟩
              · by_cases hwu : w = u
                · subst hwu
                  right; refine ⟨fun h => hne_dd1 (w + 2 ^ d) hu2_lt (congrArg Prod.fst h),
                    Or.inr (Or.inr rfl)⟩
                · left
                  have hw2 : w + 2 ^ d < 2 ^ (d + 1) := by rw [pow_succ]; omega
                  refine ⟨fun h => hne_dd1 (w + 2 ^ d) hw2 (congrArg Prod.fst h),
                    Or.inl (Or.inr ⟨w, by omega, rfl⟩)⟩
              · left
                refine ⟨fun h => ?_, Or.inr ⟨w, ⟨hw, by omega⟩, rfl⟩⟩
                have := (pVar_inj hk hd2 (by omega) hw hd2 (by omega) hu (congrArg Prod.fst h)).2.2
                omega
            · rintro (⟨h, (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, ⟨hw, huw⟩, rfl⟩⟩ |
                ⟨h, rfl | rfl | rfl⟩)
              · exact Or.inl (Or.inl ⟨w, by omega, rfl⟩)
              · exact Or.inl (Or.inr ⟨w, by omega, rfl⟩)
              · have hwu : w ≠ u := fun heq => h (by subst heq; rfl)
                exact Or.inr ⟨w, ⟨hw, by omega⟩, rfl⟩
              · simp at h
              · exact Or.inl (Or.inl ⟨u, by omega, rfl⟩)
              · exact Or.inl (Or.inr ⟨u, by omega, rfl⟩)
          let csExp := (List.range (2 ^ d)).map fun u => expC (u + 1)
          have hcsExp : ChainSteps Ω₁ csExp :=
            chainSteps_range_map (2 ^ d) expC Ω₁ hexp_zero hexp_step
          have hexp_end : expC (2 ^ d) = levelC (d + 1) := by
            ext l
            simp only [expC, levelC, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_range]
            constructor
            · rintro ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, ⟨hu, hge⟩, _⟩)
              · exact ⟨u, hu.trans (Nat.pow_lt_pow_right (by omega) (by omega)), rfl⟩
              · exact ⟨u + 2 ^ d, by rw [pow_succ]; omega, rfl⟩
              · omega
            · rintro ⟨w, hw, rfl⟩
              by_cases hw' : w < 2 ^ d
              · exact Or.inl (Or.inl ⟨w, hw', rfl⟩)
              · refine Or.inl (Or.inr ⟨w - 2 ^ d, ?_, ?_⟩)
                · rw [pow_succ] at hw; omega
                · simp [show w - 2 ^ d + 2 ^ d = w by omega]
          have hadd_app : addClauses Ψ (csPrev ++ csBr) = Ω₁ := by
            simp only [Ω₁, Ω₀, addClauses_eq_union, List.toFinset_append, Finset.union_assoc]
          have hchain : ChainSteps Ψ ((csPrev ++ csBr) ++ csExp) :=
            chainSteps_append (chainSteps_append hcsPrev hcsBr) (hadd_app ▸ hcsExp)
          have hpos : 0 < 2 ^ d := by positivity
          have hpow_le : 2 ^ d ≤ n := Nat.pow_le_pow_right (by omega) (by omega)
          refine ⟨(csPrev ++ csBr) ++ csExp, hchain, ?_, ?_⟩
          · rw [← hexp_end]
            refine mem_addClauses.2 (Or.inr (List.mem_append_right _
              (List.mem_map.2 ⟨2 ^ d - 1, List.mem_range.2 (by omega),
                by simp [show 2 ^ d - 1 + 1 = 2 ^ d by omega]⟩)))
          · simp only [List.length_append, csBr, csExp, List.length_map, List.length_range]
            have hsub_eq : d + 1 - 1 = (d - 1) + 1 := by omega
            rw [hsub_eq]
            nlinarith
    obtain ⟨cs, hcs, hlev, hlen⟩ := hbuild_level k le_rfl hk
    have hlev_eq : levelC k = unaryPigeonClause n L x := rfl
    refine ⟨cs, hcs, hlev_eq ▸ hlev, ?_⟩
    have hsubk : k - 1 ≤ k := Nat.sub_le k 1
    have : 3 * (k - 1) * n ≤ 4 * n * k := by nlinarith
    omega
  have build_pigs : ∀ (l : List ℕ), (∀ x ∈ l, x < n + 1) →
      ∃ cs : List (Finset (Literal ℕ)), ChainSteps Φ₃ cs ∧
        (∀ x ∈ l, unaryPigeonClause n L x ∈ addClauses Φ₃ cs) ∧
        cs.length ≤ l.length * (4 * n * k) := by
    intro l hl
    induction l with
    | nil => exact ⟨[], chainSteps_nil _, fun _ h => by simp at h, by simp⟩
    | cons x rest ih =>
      obtain ⟨cs1, hcs1, hmem1, hlen1⟩ := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
      let Ψ := addClauses Φ₃ cs1
      have hΦ₁Ψ : Φ₁ ⊆ Ψ := fun D hD =>
        mem_addClauses.2 (Or.inl (mem_addClauses.2 (Or.inl (mem_addClauses.2 (Or.inl hD)))))
      obtain ⟨cs2, hcs2, hmem2, hlen2⟩ := hderive_pig (hl x List.mem_cons_self) Ψ hΦ₁Ψ
      refine ⟨cs1 ++ cs2, chainSteps_append hcs1 hcs2, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · simpa [Ψ, addClauses_eq_union, List.toFinset_append, Finset.union_assoc] using hmem2
        · rw [addClauses_eq_union, List.toFinset_append, ← Finset.union_assoc]
          exact Finset.mem_union_left _ (by rw [← addClauses_eq_union]; exact hmem1 u hu)
      · rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
  obtain ⟨csPigs, hcsPigs, hpigs_mem, hlenPigs⟩ :=
    build_pigs (List.range (n + 1)) fun x hx => List.mem_range.1 hx
  let csAll := (csImply ++ csHoles) ++ csPigs
  have hadd12 : addClauses Φ₁ (csImply ++ csHoles) = Φ₃ := by
    simp only [Φ₃, Φ₂, addClauses_eq_union, List.toFinset_append, Finset.union_assoc]
  have hchainAll : ChainSteps Φ₁ csAll :=
    chainSteps_append (chainSteps_append hcsImply hcsHoles) (hadd12 ▸ hcsPigs)
  have haddAll : addClauses Φ₁ csAll = addClauses Φ₃ csPigs := by
    simp only [csAll, Φ₃, Φ₂, addClauses_eq_union, List.toFinset_append, Finset.union_assoc]
  have hphp_sub : unaryPHP n L ⊆ addClauses Φ₁ csAll := by
    rw [haddAll]
    intro C hC
    rcases mem_unaryPHP.1 hC with ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hxy, h, hh, rfl⟩
    · exact hpigs_mem x (List.mem_range.2 hx)
    · refine mem_addClauses.2 (Or.inl (hholes_mem (x, y, h) ?_))
      simp only [holeTriples, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
        decide_eq_true_eq]
      exact ⟨⟨x, hx, y, hy, h, hh, rfl⟩, hxy⟩
  have hvarsAll : ∀ v ∈ formulaVars (addClauses Φ₁ csAll), v < nextVar :=
    formulaVars_addClauses_chainSteps_lt hΦ₁_bound hchainAll
  refine ⟨steps, csAll, hseq, hchainAll, hphp_sub, hvarsAll, ?_⟩
  have hcard_ext : (extFormula steps).card ≤ 3 * ((k - 1) * ((n + 1) * n)) := by
    have h1 := card_extFormula_le steps
    have h2 : steps.length = triples.length := List.length_map _
    omega
  have hk_le_n : k ≤ n := (Nat.lt_two_pow_self (n := k)).le
  rw [show csAll.length = csImply.length + csHoles.length + csPigs.length by
    simp [csAll, List.length_append, Nat.add_assoc]]
  rw [List.length_range] at hlenPigs
  have hholes_bound : csHoles.length ≤ (n + 1) * (n + 1) * n * (2 * k) :=
    hlenHoles.trans (Nat.mul_le_mul_right _ hhole_triples_len)
  have hsub1 : k - 1 ≤ k := Nat.sub_le k 1
  have h1 : (k - 2) * ((n + 1) * n * k) ≤ (n + 1) * n * n * k := by
    have : k - 2 ≤ n := by omega
    nlinarith
  have h2 : 3 * ((k - 1) * ((n + 1) * n)) ≤ 3 * (n + 1) * n * k := by nlinarith
  have htot : 3 * (n + 1) * n * k + (n + 1) * n * n * k +
      (n + 1) * (n + 1) * n * (2 * k) + (n + 1) * (4 * n * k) ≤
      32 * (n + 2) ^ 3 * (k + 1) := by
    nlinarith [sq_nonneg n, sq_nonneg (n + 1)]
  change (extFormula steps).card + (csImply.length + csHoles.length + csPigs.length) ≤
    32 * (n + 2) ^ 3 * (k + 1)
  omega

/-! ### Main Theorem: Polynomial-size `ER` upper bound for `BPHPNat k` -/

/-- Unconditional polynomial-size extended resolution (`ER`) upper bound for `BPHPNat k`. -/
theorem bphpNat_er_upper_bound {k : ℕ} (hk : 1 ≤ k) :
    sizeER (BPHPNat k) ≤ ((256 * (2 ^ k + 2) ^ 4 * (k + 1) : ℕ) : ℕ∞) := by
  by_cases hk1 : k = 1
  · subst hk1
    obtain ⟨added, hproof, hsize⟩ := exists_resProof_noNewVars_of_unsat (not_satisfiable_BPHPNat hk)
    have hres : IsResProof (BPHPNat 1 ∪ ∅) added := by
      simpa using isClauseProof_mono_step (fun _ _ h => h.1) hproof
    have her : IsERProof (BPHPNat 1) ∅ added := ⟨⟨[], trivial, rfl⟩, hres⟩
    have hcard : (formulaVars (BPHPNat 1)).card ≤ 3 := by
      have := card_formulaVars_BPHPNat_le 1
      omega
    have hpow : 2 ^ ((formulaVars (BPHPNat 1)).card + 1) ≤ 2 ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hle : erProofSize ∅ added ≤ 256 * (2 ^ 1 + 2) ^ 4 * (1 + 1) := by
      simp only [erProofSize_eq, Finset.card_empty, zero_add]
      omega
    exact (sizeER_le_of_proof her).trans (Nat.cast_le.2 hle)
  · have hk2 : 2 ≤ k := by omega
    let L : ℕ → ℕ → Literal ℕ := fun x h => (pVar k x k h, true)
    let nextVar := 2 * ((2 ^ k + 1) * k) + (2 ^ k + 1) * (k * 2 ^ k)
    obtain ⟨steps₁, cs₁, hseq₁, hchain₁, hphp₁, hvars₁, hlen₁⟩ := bphpNat_stage1 hk2
    have hL_bound : ∀ x < 2 ^ k + 1, ∀ h < 2 ^ k, (L x h).1 < nextVar := fun x hx h hh =>
      pVar_lt_next hk2 hx hk2 le_rfl hh
    have hL_inj : VarTableInj (2 ^ k) L := fun x₁ _ h₁ hh₁ x₂ _ h₂ hh₂ heq => by
      have h := pVar_inj hk2 hk2 le_rfl hh₁ hk2 le_rfl hh₂ heq
      exact ⟨h.1, h.2.2⟩
    let Φ₁ := BPHPNat k ∪ extFormula steps₁
    let Φ₂ := addClauses Φ₁ cs₁
    obtain ⟨steps₂, added₂, hseq₂_Φ₂, hres₂, hlen₂⟩ :=
      unaryPHP_er_refutation (2 ^ k) L nextVar hL_bound hL_inj Φ₂ hvars₁ hphp₁
    have hΦ₁_sub_Φ₂ : Φ₁ ⊆ Φ₂ := fun D hD => mem_addClauses.2 (Or.inl hD)
    have hseq₂ : IsExtSeq Φ₁ steps₂ := isExtSeq_of_subset hΦ₁_sub_Φ₂ hseq₂_Φ₂
    have hseq_all : IsExtSeq (BPHPNat k) (steps₁ ++ steps₂) := isExtSeq_append hseq₁ hseq₂
    have hchain_ext : ChainSteps (Φ₁ ∪ extFormula steps₂) cs₁ :=
      chainSteps_mono Finset.subset_union_left hchain₁
    have hadd_eq : addClauses (Φ₁ ∪ extFormula steps₂) cs₁ = Φ₂ ∪ extFormula steps₂ := by
      simp only [Φ₂, addClauses_eq_union]
      ext C; simp only [Finset.mem_union]; tauto
    have hres_all : IsResProof (BPHPNat k ∪ extFormula (steps₁ ++ steps₂)) (cs₁ ++ added₂) := by
      rw [extFormula_append, ← Finset.union_assoc]
      exact isResProof_of_chainSteps hchain_ext (hadd_eq ▸ hres₂)
    have her : IsERProof (BPHPNat k) (extFormula (steps₁ ++ steps₂)) (cs₁ ++ added₂) :=
      ⟨⟨steps₁ ++ steps₂, hseq_all, rfl⟩, hres_all⟩
    have hcard_all : (extFormula (steps₁ ++ steps₂)).card ≤
        (extFormula steps₁).card + (extFormula steps₂).card := by
      rw [extFormula_append]; exact Finset.card_union_le _ _
    have hle : erProofSize (extFormula (steps₁ ++ steps₂)) (cs₁ ++ added₂) ≤
        256 * (2 ^ k + 2) ^ 4 * (k + 1) := by
      simp only [erProofSize_eq, proofSize_eq, List.length_append]
      have hp1 : (2 ^ k + 2) ^ 3 ≤ (2 ^ k + 2) ^ 4 :=
        Nat.pow_le_pow_right (Nat.le_add_left 1 (2 ^ k + 1)) (by omega)
      have hp2 : (2 ^ k + 1) ^ 4 ≤ (2 ^ k + 2) ^ 4 :=
        Nat.pow_le_pow_left (by omega) 4
      have hp3 : 1 ≤ (2 ^ k + 2) ^ 4 * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h1 : 32 * (2 ^ k + 2) ^ 3 * (k + 1) ≤ 32 * (2 ^ k + 2) ^ 4 * (k + 1) := by nlinarith
      have h2 : 16 * (2 ^ k + 1) ^ 4 ≤ 16 * (2 ^ k + 2) ^ 4 * (k + 1) := by nlinarith
      nlinarith
    exact (sizeER_le_of_proof her).trans (Nat.cast_le.2 hle)

end Papers.lipics_stacs_2024_59

end
