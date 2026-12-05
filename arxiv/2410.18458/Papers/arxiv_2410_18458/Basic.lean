module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.UpperLatticePath
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Combinatorics.Words.NonOverlapping
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Finset.Max

import PaperLib.Combinatorics.Words.Smirnov
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Bounded Compositions, Non-Overlapping Codes, and Balance

Formalizes the definitions and preliminary enumeration results from Section 2 (`sec:preliminaries`)
of Lidija Stanovnik, Miha Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping codes
and non-overlapping codes with restricted run-lengths"* (`arXiv:2410.18458v1`):

1. **Ramp function and bounded composition count**: Macaulay ramp `macaulayRamp` (`⟨k⟩`), positive
   compositions `boundedPosCompositions n k l` with parts in `[1, l]`, closed-form
   inclusion-exclusion formula `boundedCompCount n k l` (`Eq. (1)` / `\label{eq:cnkl}`), and
   proof of equality `card_boundedPosCompositions`.
2. **Word concatenation, non-overlapping codes, and balance**: `wordMul` (`LR` language
   concatenation), `IsNonOverlapping` (built directly on `List.IsNonOverlappingSet` from
   `PaperLib.Combinatorics.Words.NonOverlapping`), `nonOverlappingCodes`,
   `maxNonOverlappingCard` (`S(q, n)`), `posCount` (`p(w)`), `epsMinPos`, `epsMaxPos`,
   `IsEpsBalanced`, `IsPolarityBalanced`, and `IsMaximalIn`.
3. **Dyck words as binary strings**: `dyckBoolWords` encoding `DyckWord` of semilength `m` via
   `DyckStep.toUpperBool` as `Finset (List Bool)` of cardinality `catalan m`.

## Main declarations

- `Papers.arxiv_2410_18458.macaulayRamp`, `Papers.arxiv_2410_18458.boundedCompCount`,
  `Papers.arxiv_2410_18458.boundedPosCompositions`,
  `Papers.arxiv_2410_18458.card_boundedPosCompositions`:
  Eq. `\eqref{eq:cnkl}` proved via `Finset.inclusion_exclusion_card_biUnion`.
- `Papers.arxiv_2410_18458.wordMul`, `Papers.arxiv_2410_18458.IsNonOverlapping`,
  `Papers.arxiv_2410_18458.nonOverlappingCodes`,
  `Papers.arxiv_2410_18458.maxNonOverlappingCard`, `Papers.arxiv_2410_18458.posCount`,
  `Papers.arxiv_2410_18458.IsEpsBalanced`, `Papers.arxiv_2410_18458.IsPolarityBalanced`,
  `Papers.arxiv_2410_18458.IsMaximalIn`.
- `Papers.arxiv_2410_18458.dyckBoolWords`, `Papers.arxiv_2410_18458.card_dyckBoolWords`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:preliminaries}`, L58–L97):
- `\label{eq:cnkl}` (L74–L76) — `boundedCompCount`, `card_boundedPosCompositions`.
- Dyck words `\mathcal{D}_{2n}` (L81) — `dyckBoolWords`, `card_dyckBoolWords`.
- Balance, non-overlapping codes, maximality, and `S(q, n)` (L87–L97) — `posCount`,
  `IsEpsBalanced`, `IsPolarityBalanced`, `IsNonOverlapping`, `IsMaximalIn`,
  `maxNonOverlappingCard`.

## Formalization Notes

None for the definitions and Eq. `\eqref{eq:cnkl}` in this module; see `BilottaDyck.lean`,
`LevyCodes.lean`, and `README.md#formalization-notes` for Constructions
`\ref{construction:bilotta}`,
`\ref{construction:levy}`, and Proposition `\ref{proposition:size_levy}`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Macaulay ramp and bounded compositions -/

/-- Macaulay ramp function `⟨k⟩ = max(k, 0)` cast to `ℕ`. -/
def macaulayRamp (k : ℤ) : ℕ := k.toNat

lemma macaulayRamp_def (k : ℤ) : macaulayRamp k = k.toNat := by rfl

@[simp, grind =] lemma macaulayRamp_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    ((macaulayRamp k : ℕ) : ℤ) = k := by
  rw [macaulayRamp_def, Int.toNat_of_nonneg hk]

@[simp, grind =] lemma macaulayRamp_of_le_zero {k : ℤ} (hk : k ≤ 0) : macaulayRamp k = 0 := by
  rw [macaulayRamp_def, Int.toNat_of_nonpos hk]

@[simp, grind =] lemma macaulayRamp_natCast (n : ℕ) : macaulayRamp (n : ℤ) = n := by
  rw [macaulayRamp_def, Int.toNat_natCast n]

/-- Finite set of compositions of `n` into `k` positive parts all at most `l`. -/
def boundedPosCompositions (n k l : ℕ) : Finset (List ℕ) :=
  (Combinatorics.posCompositionsOfLength k n).filter fun K ↦ ∀ a ∈ K, a ≤ l

lemma boundedPosCompositions_def (n k l : ℕ) :
    boundedPosCompositions n k l =
      (Combinatorics.posCompositionsOfLength k n).filter fun K ↦ ∀ a ∈ K, a ≤ l := by rfl

@[simp, grind =] lemma mem_boundedPosCompositions_iff {n k l : ℕ} {K : List ℕ} :
    K ∈ boundedPosCompositions n k l ↔ K.length = k ∧ (∀ a ∈ K, 1 ≤ a ∧ a ≤ l) ∧ K.sum = n := by
  rw [boundedPosCompositions_def, Finset.mem_filter, Combinatorics.mem_posCompositionsOfLength_iff]
  constructor
  · rintro ⟨⟨hlen, hpos, hsum⟩, hle⟩
    exact ⟨hlen, fun a ha ↦ ⟨hpos a ha, hle a ha⟩, hsum⟩
  · rintro ⟨hlen, hbd, hsum⟩
    exact ⟨⟨hlen, fun a ha ↦ (hbd a ha).1, hsum⟩, fun a ha ↦ (hbd a ha).2⟩

@[simp] lemma boundedPosCompositions_zero_left (k l : ℕ) :
    boundedPosCompositions 0 k l = if k = 0 then {[]} else ∅ := by
  ext K; simp only [mem_boundedPosCompositions_iff]
  split_ifs with hk
  · subst hk
    simp only [Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ha ↦ by simp [h] at ha, by simp [h]⟩⟩
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hlen, hbd, hsum⟩
    cases K with
    | nil => exact hk hlen.symm
    | cons a K' =>
      have ha1 : 1 ≤ a := (hbd a List.mem_cons_self).1
      simp only [List.sum_cons] at hsum; omega

@[simp] lemma boundedPosCompositions_zero_mid (n l : ℕ) :
    boundedPosCompositions n 0 l = if n = 0 then {[]} else ∅ := by
  ext K; simp only [mem_boundedPosCompositions_iff]
  split_ifs with hn
  · subst hn
    simp only [Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ha ↦ by simp [h] at ha, by simp [h]⟩⟩
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hlen, _, hsum⟩
    rw [List.length_eq_zero_iff.mp hlen] at hsum
    exact hn hsum.symm

@[simp] lemma boundedPosCompositions_zero_right {n k : ℕ} (hk : 1 ≤ k) :
    boundedPosCompositions n k 0 = ∅ := by
  ext K; simp only [mem_boundedPosCompositions_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hlen, hbd, _⟩
  cases K with
  | nil => simp at hlen; omega
  | cons a K' => have := hbd a List.mem_cons_self; omega

/-- Signed alternating inclusion-exclusion sum `c(n, k, l)` counting `l`-bounded positive `k`-part
compositions of `n`, evaluated in `ℤ` for arbitrary `n, k, l : ℕ` (with `c(0, 0, l) = 1`,
`c(n, 0, l) = 0` for `n > 0`, and `c(n, k, 0) = 0` for `k > 0`). -/
def boundedCompCount (n k l : ℕ) : ℤ :=
  if k = 0 then if n = 0 then 1 else 0
  else if l = 0 then 0
  else if n < k then 0
  else ∑ j ∈ Finset.range ((n - k) / l + 1),
    (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((n - l * j - 1).choose (k - 1) : ℤ)

lemma boundedCompCount_def (n k l : ℕ) :
    boundedCompCount n k l =
      if k = 0 then if n = 0 then 1 else 0
      else if l = 0 then 0
      else if n < k then 0
      else ∑ j ∈ Finset.range ((n - k) / l + 1),
        (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((n - l * j - 1).choose (k - 1) : ℤ) := by rfl

@[simp] lemma boundedCompCount_zero_mid (n l : ℕ) :
    boundedCompCount n 0 l = if n = 0 then 1 else 0 := by
  simp [boundedCompCount_def]

@[simp] lemma boundedCompCount_zero_right {n k : ℕ} (hk : 1 ≤ k) :
    boundedCompCount n k 0 = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp [boundedCompCount_def, hk0]

lemma boundedCompCount_of_lt {n k l : ℕ} (hk : 1 ≤ k) (hnk : n < k) :
    boundedCompCount n k l = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp only [boundedCompCount_def, hk0, ↓reduceIte, hnk]
  split_ifs <;> rfl

/-- Exact enumeration of `l`-bounded positive `k`-part compositions of `n`:
`#(boundedPosCompositions n k l) = boundedCompCount n k l`. -/
theorem card_boundedPosCompositions (n k l : ℕ) :
    (#(boundedPosCompositions n k l) : ℤ) = boundedCompCount n k l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [boundedPosCompositions_zero_mid, boundedCompCount_zero_mid]
    split_ifs <;> simp
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [boundedPosCompositions_zero_right hk, boundedCompCount_zero_right hk]
    · by_cases hnk : n < k
      · have hempty : boundedPosCompositions n k l = ∅ := by
          ext K; simp only [mem_boundedPosCompositions_iff, Finset.notMem_empty, iff_false]
          rintro ⟨hlen, hbd, hsum⟩
          have hle := Combinatorics.length_le_sum_of_forall_pos fun a ha ↦ (hbd a ha).1
          omega
        simp [hempty, boundedCompCount_of_lt hk hnk]
      · have hkn : k ≤ n := Nat.le_of_not_lt hnk
        let U : Finset (List ℕ) := Combinatorics.posCompositionsOfLength k n
        let bad : Fin k → Finset (List ℕ) := fun i ↦
          U.filter fun K ↦ ∃ h : i.1 < K.length, l < K[i.1]'h
        have hsub_union :
            (Finset.univ : Finset (Fin k)).biUnion bad ⊆ U := by
          intro K hK
          rcases Finset.mem_biUnion.mp hK with ⟨_, _, hKi⟩
          exact (Finset.mem_filter.mp hKi).1
        have hsdiff :
            boundedPosCompositions n k l =
              U \ (Finset.univ : Finset (Fin k)).biUnion bad := by
          ext K
          simp only [mem_boundedPosCompositions_iff, Finset.mem_sdiff,
            Combinatorics.mem_posCompositionsOfLength_iff, Finset.mem_biUnion, Finset.mem_univ,
            Finset.mem_filter, true_and, not_exists, not_and, U, bad]
          constructor
          · rintro ⟨hlen, hbd, hsum⟩
            refine ⟨⟨hlen, fun a ha ↦ (hbd a ha).1, hsum⟩, fun i _ hi hgt ↦ ?_⟩
            have := (hbd _ (List.getElem_mem hi)).2
            omega
          · rintro ⟨⟨hlen, hpos, hsum⟩, hno⟩
            refine ⟨hlen, fun a ha ↦ ⟨hpos a ha, ?_⟩, hsum⟩
            obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp ha
            by_contra hgt
            exact hno ⟨idx, by omega⟩ ⟨hlen, hpos, hsum⟩ hi (Nat.lt_of_not_le hgt)
        have hcard_diff :
            (#(boundedPosCompositions n k l) : ℤ) =
              (#U : ℤ) - #((Finset.univ : Finset (Fin k)).biUnion bad) := by
          rw [hsdiff, Finset.card_sdiff_of_subset hsub_union]
          have hle : #((Finset.univ : Finset (Fin k)).biUnion bad) ≤ #U :=
            Finset.card_le_card hsub_union
          omega
        have hinf_card :
            ∀ (t : Finset (Fin k)) (ht : t.Nonempty),
              #(t.inf' ht bad) =
                if k + l * t.card ≤ n then (n - l * t.card - 1).choose (k - 1) else 0 := by
          intro t ht
          have hinf_mem : ∀ K : List ℕ, K ∈ t.inf' ht bad ↔
              K ∈ U ∧ ∀ i ∈ t, ∃ h : i.1 < K.length, l < K[i.1]'h := by
            intro K
            rw [Finset.mem_inf']
            constructor
            · intro hK
              obtain ⟨i₀, hi₀⟩ := ht
              have h0 := Finset.mem_filter.mp (hK i₀ hi₀)
              exact ⟨h0.1, fun i hi ↦ (Finset.mem_filter.mp (hK i hi)).2⟩
            · rintro ⟨hKU, hbad⟩ i hi
              exact Finset.mem_filter.mpr ⟨hKU, hbad i hi⟩
          let shiftDown (K : List ℕ) : List ℕ :=
            List.ofFn fun i : Fin K.length ↦
              K[i.1] - if h : i.1 < k then if (⟨i.1, h⟩ : Fin k) ∈ t then l else 0 else 0
          have hlen_shift : ∀ K : List ℕ, (shiftDown K).length = K.length := fun K ↦ by
            simp [shiftDown]
          have hsum_shift : ∀ {K : List ℕ},
              K.length = k → (∀ i ∈ t, ∃ h : i.1 < K.length, l < K[i.1]'h) →
                (shiftDown K).sum + l * t.card = K.sum := by
            intro K hlen hbad
            have hof : (shiftDown K).sum = ∑ i : Fin K.length,
                (K[i.1] - if h : i.1 < k then if (⟨i.1, h⟩ : Fin k) ∈ t then l else 0 else 0) :=
              List.sum_ofFn
            have hKsum : K.sum = ∑ i : Fin K.length, K[i.1] := by
              conv_lhs => rw [← List.ofFn_getElem (xs := K), List.sum_ofFn]
            rw [hof, hKsum]
            have hcast : ∀ i : Fin K.length,
                (K[i.1] - if h : i.1 < k then if (⟨i.1, h⟩ : Fin k) ∈ t then l else 0 else 0) +
                (if h : i.1 < k then if (⟨i.1, h⟩ : Fin k) ∈ t then l else 0 else 0) = K[i.1] := by
              intro i
              have hik : i.1 < k := hlen ▸ i.2
              by_cases hit : (⟨i.1, hik⟩ : Fin k) ∈ t
              · obtain ⟨hiK, hgt⟩ := hbad ⟨i.1, hik⟩ hit
                have hgt' : l < K[i.1]'i.2 := hgt
                simp only [hik, hit, ↓reduceDIte, ↓reduceIte]
                omega
              · simp only [hik, hit, ↓reduceDIte, ↓reduceIte]
                omega
            have hadd := Finset.sum_congr
              (rfl : (Finset.univ : Finset (Fin K.length)) = Finset.univ)
              fun i _ ↦ (hcast i).symm
            rw [Finset.sum_add_distrib] at hadd
            have hsub : (∑ i : Fin K.length,
                if h : i.1 < k then if (⟨i.1, h⟩ : Fin k) ∈ t then l else 0 else 0) =
                l * t.card := by
              have hfin : (∑ i : Fin K.length,
                  if h : i.1 < k then if (⟨i.1, h⟩ : Fin k) ∈ t then l else 0 else 0) =
                  ∑ i : Fin k, if i ∈ t then l else 0 := by
                subst hlen
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [i.2]
              rw [hfin, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
                mul_comm]
            omega
          by_cases hsum_le : k + l * t.card ≤ n
          · simp only [hsum_le, ↓reduceIte]
            let n' := n - l * t.card
            have hn'_pos : 1 ≤ n' := by omega
            rw [← Combinatorics.card_posCompositionsOfLength_of_one_le hk hn'_pos]
            refine Finset.card_bij (fun K _ ↦ shiftDown K) ?_ ?_ ?_
            · intro K hK
              rw [hinf_mem, Combinatorics.mem_posCompositionsOfLength_iff] at hK
              rcases hK with ⟨⟨hlen, hpos, hsum⟩, hbad⟩
              rw [Combinatorics.mem_posCompositionsOfLength_iff]
              refine ⟨by rw [hlen_shift, hlen], fun a ha ↦ ?_, ?_⟩
              · rw [List.mem_ofFn] at ha
                rcases ha with ⟨i, rfl⟩
                have hik : i.1 < k := hlen ▸ i.2
                by_cases hit : (⟨i.1, hik⟩ : Fin k) ∈ t
                · obtain ⟨_, hgt⟩ := hbad ⟨i.1, hik⟩ hit
                  have hgt' : l < K[i.1]'i.2 := hgt
                  simp only [hik, hit, ↓reduceDIte, ↓reduceIte]
                  omega
                · simp only [hik, hit, ↓reduceDIte, ↓reduceIte, Nat.sub_zero]
                  exact hpos _ (List.getElem_mem i.2)
              · have := hsum_shift hlen hbad
                omega
            · intro K₁ hK₁ K₂ hK₂ heq
              rw [hinf_mem, Combinatorics.mem_posCompositionsOfLength_iff] at hK₁ hK₂
              rcases hK₁ with ⟨⟨hlen₁, _, _⟩, hbad₁⟩
              rcases hK₂ with ⟨⟨hlen₂, _, _⟩, hbad₂⟩
              refine List.ext_getElem (by omega) fun i hi₁ hi₂ ↦ ?_
              have hget := congrArg (fun L : List ℕ ↦ L[i]?) heq
              simp only [shiftDown, List.getElem?_ofFn] at hget
              have hik : i < k := by omega
              simp only [hi₁, hi₂, dite_true, Option.some.injEq] at hget
              by_cases hit : (⟨i, hik⟩ : Fin k) ∈ t
              · obtain ⟨_, hgt₁⟩ := hbad₁ ⟨i, hik⟩ hit
                obtain ⟨_, hgt₂⟩ := hbad₂ ⟨i, hik⟩ hit
                have hgt₁' : l < K₁[i]'hi₁ := hgt₁
                have hgt₂' : l < K₂[i]'hi₂ := hgt₂
                simp only [hik, hit, ↓reduceDIte, ↓reduceIte] at hget
                omega
              · simp only [hik, hit, ↓reduceDIte, ↓reduceIte] at hget
                omega
            · intro L hL
              rw [Combinatorics.mem_posCompositionsOfLength_iff] at hL
              rcases hL with ⟨hlenL, hposL, hsumL⟩
              let K : List ℕ := List.ofFn fun i : Fin L.length ↦
                L[i.1] + if h : i.1 < k then if (⟨i.1, h⟩ : Fin k) ∈ t then l else 0 else 0
              have hlenK : K.length = k := by simp [K, hlenL]
              have hbadK : ∀ i ∈ t, ∃ h : i.1 < K.length, l < K[i.1]'h := by
                intro i hit
                have hiL : i.1 < L.length := by omega
                refine ⟨by omega, ?_⟩
                simp only [K, List.getElem_ofFn, i.2, hit, ↓reduceDIte, ↓reduceIte]
                have := hposL _ (List.getElem_mem hiL)
                omega
              have hsumK : K.sum = n := by
                have hof : K.sum = ∑ i : Fin L.length,
                    (L[i.1] + if h : i.1 < k then
                      if (⟨i.1, h⟩ : Fin k) ∈ t then l else 0 else 0) :=
                  List.sum_ofFn
                have hLsum : L.sum = ∑ i : Fin L.length, L[i.1] := by
                  conv_lhs => rw [← List.ofFn_getElem (xs := L), List.sum_ofFn]
                have hsub : (∑ i : Fin L.length,
                    if h : i.1 < k then if (⟨i.1, h⟩ : Fin k) ∈ t then l else 0 else 0) =
                    l * t.card := by
                  have hfin : (∑ i : Fin L.length,
                      if h : i.1 < k then if (⟨i.1, h⟩ : Fin k) ∈ t then l else 0 else 0) =
                      ∑ i : Fin k, if i ∈ t then l else 0 := by
                    subst hlenL
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    simp [i.2]
                  rw [hfin, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
                    mul_comm]
                rw [hof, Finset.sum_add_distrib, ← hLsum, hsub, hsumL]
                omega
              refine ⟨K, (hinf_mem K).mpr ⟨Combinatorics.mem_posCompositionsOfLength_iff.mpr
                ⟨hlenK, fun a ha ↦ ?_, hsumK⟩, hbadK⟩, ?_⟩
              · rw [List.mem_ofFn] at ha
                rcases ha with ⟨i, rfl⟩
                have := hposL _ (List.getElem_mem i.2)
                omega
              · refine List.ext_getElem (by rw [hlen_shift, hlenK, hlenL]) fun i hi₁ hi₂ ↦ ?_
                have hik : i < k := by omega
                simp only [shiftDown, List.getElem_ofFn, K, hik, dite_true]
                by_cases hit : (⟨i, hik⟩ : Fin k) ∈ t
                · simp [hit]
                · simp [hit]
          · simp only [hsum_le, ↓reduceIte, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro K hK
            rw [hinf_mem, Combinatorics.mem_posCompositionsOfLength_iff] at hK
            rcases hK with ⟨⟨hlen, hpos, hsum⟩, hbad⟩
            have hs := hsum_shift hlen hbad
            have hlen_sd : (shiftDown K).length = k := by rw [hlen_shift, hlen]
            have hpos_sd : ∀ a ∈ shiftDown K, 1 ≤ a := by
              intro a ha
              rw [List.mem_ofFn] at ha
              rcases ha with ⟨i, rfl⟩
              have hik : i.1 < k := hlen ▸ i.2
              by_cases hit : (⟨i.1, hik⟩ : Fin k) ∈ t
              · obtain ⟨_, hgt⟩ := hbad ⟨i.1, hik⟩ hit
                have hgt' : l < K[i.1]'i.2 := hgt
                simp only [hik, hit, ↓reduceDIte, ↓reduceIte]
                omega
              · simp only [hik, hit, ↓reduceDIte, ↓reduceIte, Nat.sub_zero]
                exact hpos _ (List.getElem_mem i.2)
            have hle_sd := Combinatorics.length_le_sum_of_forall_pos hpos_sd
            omega
        have hie := Finset.inclusion_exclusion_card_biUnion (Finset.univ : Finset (Fin k)) bad
        rw [hie] at hcard_diff
        have hU_card : (#U : ℤ) = ((n - 1).choose (k - 1) : ℤ) := by
          rw [Combinatorics.card_posCompositionsOfLength_of_one_le hk (by omega)]
        have hsub_sum :
            (#(boundedPosCompositions n k l) : ℤ) =
              ((n - 1).choose (k - 1) : ℤ) +
                ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
                  (-1 : ℤ) ^ t.card *
                    (if k + l * t.card ≤ n then ((n - l * t.card - 1).choose (k - 1) : ℤ)
                      else 0) := by
          rw [hcard_diff, hU_card, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty))]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have ht : t.1.Nonempty := (Finset.mem_filter.mp t.2).2
          rw [hinf_card t.1 ht, pow_succ]
          split_ifs <;> ring
        have hfull_sum :
            (#(boundedPosCompositions n k l) : ℤ) =
              ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset,
                (-1 : ℤ) ^ t.card *
                  (if k + l * t.card ≤ n then ((n - l * t.card - 1).choose (k - 1) : ℤ)
                    else 0) := by
          have hsplit : (Finset.univ : Finset (Fin k)).powerset =
              insert ∅ ((Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty)) := by
            ext t
            simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_insert,
              Finset.mem_filter, true_and, Finset.nonempty_iff_ne_empty]
            tauto
          rw [hsplit, Finset.sum_insert (by simp)]
          simp only [Finset.card_empty, pow_zero, one_mul, mul_zero, add_zero, hkn, ↓reduceIte,
            Nat.sub_zero]
          exact hsub_sum
        rw [hfull_sum, Finset.sum_powerset]
        simp only [Finset.card_univ, Fintype.card_fin]
        have hterm :
            ∀ j ∈ Finset.range (k + 1),
              ∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
                (-1 : ℤ) ^ t.card *
                  (if k + l * t.card ≤ n then ((n - l * t.card - 1).choose (k - 1) : ℤ) else 0) =
              (k.choose j : ℤ) * ((-1 : ℤ) ^ j *
                if k + l * j ≤ n then ((n - l * j - 1).choose (k - 1) : ℤ) else 0) := by
          intro j _
          have hs := Finset.sum_powersetCard j (Finset.univ : Finset (Fin k))
            (fun m ↦ (-1 : ℤ) ^ m *
              (if k + l * m ≤ n then ((n - l * m - 1).choose (k - 1) : ℤ) else 0))
          simpa [smul_eq_mul] using hs
        rw [Finset.sum_congr rfl hterm]
        rw [boundedCompCount_def, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        have hle_j : ∀ j, k + l * j ≤ n ↔ j ≤ (n - k) / l := fun j ↦ by
          have : l * j ≤ n - k ↔ j ≤ (n - k) / l := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hl).symm
          omega
        have hzero : ∀ j, ¬ j ≤ (n - k) / l →
            (k.choose j : ℤ) * ((-1 : ℤ) ^ j *
              if k + l * j ≤ n then ((n - l * j - 1).choose (k - 1) : ℤ) else 0) = 0 := by
          intro j hj
          have hnle : ¬ (k + l * j ≤ n) := by rwa [hle_j]
          simp [hnle]
        have hzero2 : ∀ j, k + 1 ≤ j → j ≤ (n - k) / l →
            (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((n - l * j - 1).choose (k - 1) : ℤ) = 0 := by
          intro j hj _
          rw [Nat.choose_eq_zero_of_lt hj]
          simp
        rw [← Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (min (k + 1) ((n - k) / l + 1)))
          (s₂ := Finset.range (k + 1)) (Finset.range_mono (min_le_left _ _))
          (fun j hj ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_range] at hj
            exact hzero j (by omega))
          (fun j _ ↦ rfl)]
        symm
        rw [← Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (min (k + 1) ((n - k) / l + 1)))
          (s₂ := Finset.range ((n - k) / l + 1)) (Finset.range_mono (min_le_right _ _))
          (fun j hj ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_range] at hj
            exact hzero2 j (by omega) (by omega))
          (fun j _ ↦ rfl)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hcond : k + l * j ≤ n := (hle_j j).mpr (by omega)
        simp only [hcond, ↓reduceIte]
        ring

/-! ### Word concatenation, non-overlapping codes, and ε-balance -/

section CodesAndBalance

variable {α : Type*}

/-- Language concatenation `LR = {l ++ r | l ∈ L, r ∈ R}` for finite word sets. -/
def wordMul [DecidableEq α] (L R : Finset (List α)) : Finset (List α) :=
  (L ×ˢ R).image fun p ↦ p.1 ++ p.2

lemma wordMul_def [DecidableEq α] (L R : Finset (List α)) :
    wordMul L R = (L ×ˢ R).image fun p ↦ p.1 ++ p.2 := by rfl

@[simp, grind =] lemma mem_wordMul [DecidableEq α] {L R : Finset (List α)} {w : List α} :
    w ∈ wordMul L R ↔ ∃ u ∈ L, ∃ v ∈ R, u ++ v = w := by
  simp only [wordMul_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨u, v, ⟨hu, hv⟩, heq⟩ ↦ ⟨u, hu, v, hv, heq⟩,
    fun ⟨u, hu, v, hv, heq⟩ ↦ ⟨u, v, ⟨hu, hv⟩, heq⟩⟩

@[simp] lemma wordMul_empty_left [DecidableEq α] (R : Finset (List α)) :
    wordMul (∅ : Finset (List α)) R = ∅ := by
  ext w; simp

@[simp] lemma wordMul_empty_right [DecidableEq α] (L : Finset (List α)) :
    wordMul L (∅ : Finset (List α)) = ∅ := by
  ext w; simp

lemma wordMul_singleton_left [DecidableEq α] (x : List α) (R : Finset (List α)) :
    wordMul {x} R = R.image (x ++ ·) := by
  ext w; simp [eq_comm]

lemma wordMul_singleton_right [DecidableEq α] (L : Finset (List α)) (y : List α) :
    wordMul L {y} = L.image (· ++ y) := by
  ext w; simp [eq_comm]

lemma wordMul_mono [DecidableEq α] {L₁ L₂ R₁ R₂ : Finset (List α)}
    (hL : L₁ ⊆ L₂) (hR : R₁ ⊆ R₂) : wordMul L₁ R₁ ⊆ wordMul L₂ R₂ := by
  intro w hw
  rcases mem_wordMul.mp hw with ⟨u, hu, v, hv, rfl⟩
  exact mem_wordMul.mpr ⟨u, hL hu, v, hR hv, rfl⟩

lemma card_wordMul_of_injOn [DecidableEq α] {L R : Finset (List α)}
    (hinj : ∀ u₁ ∈ L, ∀ v₁ ∈ R, ∀ u₂ ∈ L, ∀ v₂ ∈ R, u₁ ++ v₁ = u₂ ++ v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    (wordMul L R).card = L.card * R.card := by
  rw [wordMul_def, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  rcases hinj u₁ h₁.1 v₁ h₁.2 u₂ h₂.1 v₂ h₂.2 heq with ⟨rfl, rfl⟩
  rfl

/-- A block code `C ⊆ Σ^n` is **non-overlapping** if every word in `C` has length `n` and `C`
is a non-overlapping set (`List.IsNonOverlappingSet (C : Set (List α))`). -/
def IsNonOverlapping (n : ℕ) (C : Finset (List α)) : Prop :=
  (∀ w ∈ C, w.length = n) ∧ List.IsNonOverlappingSet (C : Set (List α))

lemma isNonOverlapping_def (n : ℕ) (C : Finset (List α)) :
    IsNonOverlapping n C =
      ((∀ w ∈ C, w.length = n) ∧ List.IsNonOverlappingSet (C : Set (List α))) := by rfl

lemma isNonOverlapping_iff_isNonOverlappingSet (n : ℕ) (C : Finset (List α)) :
    IsNonOverlapping n C ↔
      (∀ w ∈ C, w.length = n) ∧ List.IsNonOverlappingSet (C : Set (List α)) := Iff.rfl

lemma isNonOverlapping_iff {n : ℕ} {C : Finset (List α)} :
    IsNonOverlapping n C ↔
      (∀ w ∈ C, w.length = n) ∧
        ∀ u ∈ C, ∀ v ∈ C, ∀ p : List α,
          p ≠ [] → p.length < u.length → p <+: u → p <:+ v → False := by
  rw [isNonOverlapping_def, List.isNonOverlappingSet_iff_bifixFree_and_crossBifixFree]
  refine and_congr_right fun hlen ↦ ⟨?_, ?_⟩
  · rintro ⟨_, hcross⟩ u hu v hv p hp_ne hp_lt hp_pref hp_suff
    have hpv : p.length < v.length := by rw [hlen v hv, ← hlen u hu]; exact hp_lt
    exact (hcross u hu v hv p hp_ne hp_lt hpv).1 ⟨hp_pref, hp_suff⟩
  · intro hno
    refine ⟨fun u hu p hp ↦ hno u hu u hu p hp.ne_nil hp.length_lt hp.isPrefix hp.isSuffix,
      fun u hu v hv p hp_ne hltu hltv ↦
        ⟨fun ⟨hp1, hp2⟩ ↦ hno u hu v hv p hp_ne hltu hp1 hp2,
         fun ⟨hp1, hp2⟩ ↦ hno v hv u hu p hp_ne hltv hp1 hp2⟩⟩

lemma isNonOverlapping_iff_take_ne_drop {n : ℕ} {C : Finset (List α)} :
    IsNonOverlapping n C ↔
      (∀ w ∈ C, w.length = n) ∧
        ∀ u ∈ C, ∀ v ∈ C, ∀ k ∈ Finset.Ico 1 n, u.take k ≠ v.drop (n - k) := by
  rw [isNonOverlapping_def, List.isNonOverlappingSet_iff_bifixFree_and_crossBifixFree]
  refine and_congr_right fun hlen ↦ ?_
  constructor
  · rintro ⟨_, hcross⟩ u hu v hv k hk
    have hu_len : u.length = n := hlen u hu
    have hv_len : v.length = n := hlen v hv
    have hk' : k ∈ Finset.Ico 1 (min u.length v.length) := by simpa [hu_len, hv_len] using hk
    simpa [hv_len] using (List.isCrossBifixFree_iff_take_ne_drop.mp (hcross u hu v hv) k hk').1
  · intro hneq
    refine ⟨fun u hu ↦ List.isCrossBifixFree_self_iff_isBifixFree.mp ?_, fun u hu v hv ↦ ?_⟩
    · rw [List.isCrossBifixFree_iff_take_ne_drop]
      intro k hk
      have hu_len : u.length = n := hlen u hu
      have hk' : k ∈ Finset.Ico 1 n := by simpa [hu_len] using hk
      have hne := hneq u hu u hu k hk'
      simpa [hu_len] using And.intro hne hne
    · rw [List.isCrossBifixFree_iff_take_ne_drop]
      intro k hk
      have hu_len : u.length = n := hlen u hu
      have hv_len : v.length = n := hlen v hv
      have hk' : k ∈ Finset.Ico 1 n := by simpa [hu_len, hv_len] using hk
      exact ⟨by simpa [hv_len] using hneq u hu v hv k hk',
        by simpa [hu_len] using hneq v hv u hu k hk'⟩

lemma IsNonOverlapping.forall_length {n : ℕ} {C : Finset (List α)}
    (hC : IsNonOverlapping n C) : ∀ w ∈ C, w.length = n :=
  hC.1

lemma IsNonOverlapping.length_eq {n : ℕ} {C : Finset (List α)}
    (hC : IsNonOverlapping n C) {w : List α} (hw : w ∈ C) : w.length = n :=
  hC.1 w hw

lemma IsNonOverlapping.isBifixFree {n : ℕ} {C : Finset (List α)}
    (hC : IsNonOverlapping n C) {w : List α} (hw : w ∈ C) : w.IsBifixFree :=
  (List.isNonOverlappingSet_iff_bifixFree_and_crossBifixFree.mp hC.2).1 w hw

lemma IsNonOverlapping.subset {n : ℕ} {C₁ C₂ : Finset (List α)}
    (hsub : C₁ ⊆ C₂) (hC₂ : IsNonOverlapping n C₂) : IsNonOverlapping n C₁ :=
  ⟨fun w hw ↦ hC₂.1 w (hsub hw), hC₂.2.mono (Finset.coe_subset.mpr hsub)⟩

lemma IsNonOverlapping.first_ne_last {n : ℕ} {C : Finset (List α)}
    (hn : 2 ≤ n) (hC : IsNonOverlapping n C) {u v : List α} (hu : u ∈ C) (hv : v ∈ C) :
    u.head? ≠ v.getLast? := by
  intro heq
  have hu_len := hC.1 u hu
  have hv_len := hC.1 v hv
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h1 : u.head hu_ne = v.getLast hv_ne := by
    have := heq
    rw [List.head?_eq_some_head hu_ne, List.getLast?_eq_some_getLast hv_ne] at this
    exact Option.some.inj this
  refine (isNonOverlapping_iff.mp hC).2 u hu v hv [u.head hu_ne]
    (by simp) (by simp; omega) ?_ ?_
  · exact ⟨u.tail, by simp⟩
  · refine ⟨v.dropLast, ?_⟩
    rw [h1]
    exact List.dropLast_append_getLast hv_ne

lemma IsNonOverlapping.isPrimitive {n : ℕ} (hn : 2 ≤ n) {C : Finset (List α)}
    (hC : IsNonOverlapping n C) {w : List α} (hw : w ∈ C) : List.IsPrimitive w := by
  have hw_len := hC.1 w hw
  refine ⟨List.ne_nil_of_length_pos (by omega), fun d hd0 hdl hrot ↦ ?_⟩
  have hpref : w.take d <+: w := List.take_prefix d w
  have hsuff : w.take d <:+ w := by
    have hrot_eq : w.drop d ++ w.take d = w := by
      rwa [← List.rotate_eq_drop_append_take hdl.le]
    exact ⟨w.drop d, hrot_eq⟩
  exact (isNonOverlapping_iff.mp hC).2 w hw w hw (w.take d)
    (List.ne_nil_of_length_pos (by rw [List.length_take_of_le hdl.le]; exact hd0))
    (by rw [List.length_take_of_le hdl.le]; exact hdl) hpref hsuff

lemma IsNonOverlapping.rotate_notMem {n : ℕ} {C : Finset (List α)}
    (hC : IsNonOverlapping n C) {w : List α} (hw : w ∈ C) {d : ℕ}
    (hd0 : 0 < d) (hdn : d < n) : w.rotate d ∉ C := by
  intro hrot
  have hw_len := hC.1 w hw
  have htake_len : (w.take d).length = d := List.length_take_of_le (by omega)
  refine (isNonOverlapping_iff.mp hC).2 w hw (w.rotate d) hrot (w.take d)
    (List.ne_nil_of_length_pos (by omega)) (by omega) (List.take_prefix d w) ?_
  exact ⟨w.drop d, (List.rotate_eq_drop_append_take (by omega)).symm⟩

instance instDecidableIsNonOverlapping [DecidableEq α] (n : ℕ) (C : Finset (List α)) :
    Decidable (IsNonOverlapping n C) :=
  inferInstanceAs
    (Decidable ((∀ w ∈ C, w.length = n) ∧ List.IsNonOverlappingSet (C : Set (List α))))

/-- Finite set of all non-overlapping codes of block length `n` over finite alphabet `α`. -/
def nonOverlappingCodes (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    Finset (Finset (List α)) :=
  (List.wordsOfLength α n).powerset.filter (IsNonOverlapping n)

lemma nonOverlappingCodes_def (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    nonOverlappingCodes α n =
      (List.wordsOfLength α n).powerset.filter (IsNonOverlapping n) := by rfl

lemma mem_nonOverlappingCodes_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {C : Finset (List α)} :
    C ∈ nonOverlappingCodes α n ↔ IsNonOverlapping n C := by
  rw [nonOverlappingCodes_def, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h ↦ h.2, fun hC ↦ ⟨fun w hw ↦ List.mem_wordsOfLength.mpr (hC.1 w hw), hC⟩⟩

/-- Maximum cardinality `S(q, n)` of a non-overlapping code of block length `n` over an alphabet
of size `q` (modeled canonically on `Fin q`). -/
noncomputable def maxNonOverlappingCard (q n : ℕ) : ℕ :=
  (nonOverlappingCodes (Fin q) n).sup Finset.card

lemma maxNonOverlappingCard_def (q n : ℕ) :
    maxNonOverlappingCard q n = (nonOverlappingCodes (Fin q) n).sup Finset.card := by rfl

lemma card_le_maxNonOverlappingCard {α : Type*} [Fintype α] {n : ℕ}
    {C : Finset (List α)} (hC : IsNonOverlapping n C) :
    C.card ≤ maxNonOverlappingCard (Fintype.card α) n := by
  classical
  let e : α ≃ Fin (Fintype.card α) := (Fintype.equivFin α)
  let C' : Finset (List (Fin (Fintype.card α))) := C.image (List.map e)
  have hinj : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  have hcard : C'.card = C.card := Finset.card_image_of_injective C hinj
  have hC' : IsNonOverlapping n C' := by
    rw [isNonOverlapping_iff]
    refine ⟨fun w hw ↦ ?_, fun u hu v hv p hp_ne hp_lt hp_pref hp_suff ↦ ?_⟩
    · rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      simp [hC.1 u hu]
    · rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
      have hcomp : ∀ xs : List (Fin (Fintype.card α)), (xs.map e.symm).map e = xs := by
        intro xs
        rw [List.map_map]
        have : (e ∘ e.symm) = id := funext e.apply_symm_apply
        simp [this]
      have hpref0 : p.map e.symm <+: u₀ := by
        rcases hp_pref with ⟨r, hr⟩
        refine ⟨r.map e.symm, hinj ?_⟩
        rw [List.map_append, hcomp p, hcomp r, hr]
      have hsuff0 : p.map e.symm <:+ v₀ := by
        rcases hp_suff with ⟨l, hl⟩
        refine ⟨l.map e.symm, hinj ?_⟩
        rw [List.map_append, hcomp l, hcomp p, hl]
      exact (isNonOverlapping_iff.mp hC).2 u₀ hu₀ v₀ hv₀ (p.map e.symm)
        (by simpa using hp_ne) (by simpa using hp_lt) hpref0 hsuff0
  rw [← hcard]
  exact Finset.le_sup (f := Finset.card) (mem_nonOverlappingCodes_iff.mpr hC')

lemma exists_maxNonOverlappingCode (q n : ℕ) :
    ∃ C : Finset (List (Fin q)),
      IsNonOverlapping n C ∧ C.card = maxNonOverlappingCard q n := by
  have hne : (nonOverlappingCodes (Fin q) n).Nonempty :=
    ⟨∅, mem_nonOverlappingCodes_iff.mpr ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ :=
    Finset.exists_max_image (nonOverlappingCodes (Fin q) n) Finset.card hne
  refine ⟨C, mem_nonOverlappingCodes_iff.mp hCmem, le_antisymm ?_ ?_⟩
  · exact Finset.le_sup (f := Finset.card) hCmem
  · exact Finset.sup_le fun D hD ↦ hCmax D hD

/-- Positive-letter count `p(w)` of `w : List α` relative to positive alphabet `posSet : Finset α`.
-/
def posCount [DecidableEq α] (posSet : Finset α) (w : List α) : ℕ :=
  w.countP (· ∈ posSet)

lemma posCount_def [DecidableEq α] (posSet : Finset α) (w : List α) :
    posCount posSet w = w.countP (· ∈ posSet) := by rfl

@[simp, grind =] lemma posCount_nil [DecidableEq α] (posSet : Finset α) :
    posCount posSet [] = 0 := by rfl

@[simp, grind =] lemma posCount_cons [DecidableEq α] (posSet : Finset α) (a : α) (w : List α) :
    posCount posSet (a :: w) = posCount posSet w + if a ∈ posSet then 1 else 0 := by
  simp [posCount_def, List.countP_cons]

@[simp, grind =] lemma posCount_append [DecidableEq α] (posSet : Finset α) (u v : List α) :
    posCount posSet (u ++ v) = posCount posSet u + posCount posSet v := by
  simp [posCount_def, List.countP_append]

@[simp, grind =] lemma posCount_rotate [DecidableEq α] (posSet : Finset α) (w : List α) (k : ℕ) :
    posCount posSet (w.rotate k) = posCount posSet w :=
  (List.rotate_perm w k).countP_eq _

lemma posCount_le_length [DecidableEq α] (posSet : Finset α) (w : List α) :
    posCount posSet w ≤ w.length := List.countP_le_length

@[simp] lemma posCount_bool_singleton_true (w : List Bool) :
    posCount ({true} : Finset Bool) w = w.count true := by
  rw [posCount_def, List.count_eq_countP]
  congr 1; ext b; simp

/-- Lower/upper positive-count bounds `(⌈(0.5 - ε)n⌉, ⌊(0.5 + ε)n⌋)` for `ε`-balanced words of
length `n`. -/
noncomputable def epsMinPos (n : ℕ) (ε : ℝ) : ℕ := Nat.ceil ((0.5 - ε) * n)

/-- Upper positive-count bound `⌊(0.5 + ε)n⌋` for `ε`-balanced words of length `n`. -/
noncomputable def epsMaxPos (n : ℕ) (ε : ℝ) : ℕ := Nat.floor ((0.5 + ε) * n)

lemma epsMinPos_def (n : ℕ) (ε : ℝ) : epsMinPos n ε = Nat.ceil ((0.5 - ε) * n) := by rfl

lemma epsMaxPos_def (n : ℕ) (ε : ℝ) : epsMaxPos n ε = Nat.floor ((0.5 + ε) * n) := by rfl

lemma epsMinPos_zero_eps {n : ℕ} (hn : Even n) : epsMinPos n 0 = n / 2 := by
  rcases hn with ⟨m, rfl⟩
  rw [epsMinPos_def]
  have hval : (0.5 - (0 : ℝ)) * ((m + m : ℕ) : ℝ) = ((m : ℕ) : ℝ) := by push_cast; ring
  rw [hval, Nat.ceil_natCast]
  omega

lemma epsMaxPos_zero_eps {n : ℕ} (hn : Even n) : epsMaxPos n 0 = n / 2 := by
  rcases hn with ⟨m, rfl⟩
  rw [epsMaxPos_def]
  have hval : (0.5 + (0 : ℝ)) * ((m + m : ℕ) : ℝ) = ((m : ℕ) : ℝ) := by push_cast; ring
  rw [hval, Nat.floor_natCast]
  omega

lemma epsMinPos_half_eps (n : ℕ) : epsMinPos n 0.5 = 0 := by
  simp [epsMinPos_def]

lemma epsMaxPos_half_eps (n : ℕ) : epsMaxPos n 0.5 = n := by
  rw [epsMaxPos_def]
  have hval : (0.5 + (0.5 : ℝ)) * n = n := by ring
  rw [hval, Nat.floor_natCast]

lemma epsMinPos_le_epsMaxPos_iff {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) :
    epsMinPos n ε ≤ epsMaxPos n ε ↔
      ∃ k : ℕ, (0.5 - ε) * n ≤ k ∧ (k : ℝ) ≤ (0.5 + ε) * n := by
  rw [epsMinPos_def, epsMaxPos_def]
  have hnn_hi : 0 ≤ (0.5 + ε) * n := mul_nonneg (by linarith) (Nat.cast_nonneg n)
  constructor
  · intro hle
    exact ⟨Nat.ceil ((0.5 - ε) * n), Nat.le_ceil _,
      (Nat.cast_le.mpr hle).trans (Nat.floor_le hnn_hi)⟩
  · rintro ⟨k, hk1, hk2⟩
    exact (Nat.ceil_le.mpr hk1).trans (Nat.le_floor hk2)

/-- For an even block length `n`, `epsMinPos n ε ≤ epsMaxPos n ε` holds for all `0 ≤ ε`. -/
lemma epsMinPos_le_epsMaxPos_of_even {n : ℕ} (hn : Even n) {ε : ℝ} (hε0 : 0 ≤ ε) :
    epsMinPos n ε ≤ epsMaxPos n ε := by
  refine (epsMinPos_le_epsMaxPos_iff hε0).mpr ⟨n / 2, ?_, ?_⟩
  · rcases hn with ⟨m, rfl⟩
    have hm : ((m + m) / 2 : ℕ) = m := by omega
    rw [hm]
    have hcast : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast]
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  · rcases hn with ⟨m, rfl⟩
    have hm : ((m + m) / 2 : ℕ) = m := by omega
    rw [hm]
    have hcast : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast]
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

/-- For any positive integer `k` in `[1, n]`, `epsMinPos n ε ≤ k ∧ k ≤ epsMaxPos n ε` matches the
real interval `(0.5 - ε) * n ≤ k ≤ (0.5 + ε) * n`. -/
lemma epsMinPos_le_iff_le {n : ℕ} {ε : ℝ} {k : ℕ} :
    epsMinPos n ε ≤ k ↔ (0.5 - ε) * n ≤ k := by
  rw [epsMinPos_def, Nat.ceil_le]

lemma le_epsMaxPos_iff_le {n : ℕ} {ε : ℝ} (hnn : 0 ≤ (0.5 + ε) * n) {k : ℕ} :
    k ≤ epsMaxPos n ε ↔ (k : ℝ) ≤ (0.5 + ε) * n := by
  rw [epsMaxPos_def, Nat.le_floor_iff hnn]

/-- A word `w : List α` is `ε`-balanced relative to `posSet` if
`⌈(0.5 - ε) w.length⌉ ≤ posCount posSet w ≤ ⌊(0.5 + ε) w.length⌋`. -/
def IsEpsBalanced [DecidableEq α] (posSet : Finset α) (ε : ℝ) (w : List α) : Prop :=
  epsMinPos w.length ε ≤ posCount posSet w ∧ posCount posSet w ≤ epsMaxPos w.length ε

lemma isEpsBalanced_def [DecidableEq α] (posSet : Finset α) (ε : ℝ) (w : List α) :
    IsEpsBalanced posSet ε w =
      (epsMinPos w.length ε ≤ posCount posSet w ∧ posCount posSet w ≤ epsMaxPos w.length ε) :=
  by rfl

lemma isEpsBalanced_zero_iff_even [DecidableEq α] {posSet : Finset α} {w : List α}
    (hw : Even w.length) :
    IsEpsBalanced posSet 0 w ↔ posCount posSet w = w.length / 2 := by
  rw [isEpsBalanced_def, epsMinPos_zero_eps hw, epsMaxPos_zero_eps hw]
  omega

lemma isEpsBalanced_half [DecidableEq α] (posSet : Finset α) (w : List α) :
    IsEpsBalanced posSet 0.5 w := by
  rw [isEpsBalanced_def, epsMinPos_half_eps, epsMaxPos_half_eps]
  exact ⟨Nat.zero_le _, posCount_le_length posSet w⟩

/-- A word `w : List α` is polarity-balanced (`0`-balanced) relative to `posSet`. -/
def IsPolarityBalanced [DecidableEq α] (posSet : Finset α) (w : List α) : Prop :=
  IsEpsBalanced posSet 0 w

lemma isPolarityBalanced_def [DecidableEq α] (posSet : Finset α) (w : List α) :
    IsPolarityBalanced posSet w = IsEpsBalanced posSet 0 w := by rfl

lemma isPolarityBalanced_iff_even [DecidableEq α] {posSet : Finset α} {w : List α}
    (hw : Even w.length) :
    IsPolarityBalanced posSet w ↔ posCount posSet w = w.length / 2 :=
  isEpsBalanced_zero_iff_even hw

/-- A code `C` is **maximal** inside a class `P : Finset (List α) → Prop` if no strictly larger
code satisfies `P`. -/
def IsMaximalIn (P : Finset (List α) → Prop) (C : Finset (List α)) : Prop :=
  P C ∧ ∀ D : Finset (List α), P D → C ⊆ D → D = C

lemma isMaximalIn_def (P : Finset (List α) → Prop) (C : Finset (List α)) :
    IsMaximalIn P C = (P C ∧ ∀ D : Finset (List α), P D → C ⊆ D → D = C) := by rfl

lemma isMaximalIn_iff_not_insert {α : Type*} [DecidableEq α]
    {P : Finset (List α) → Prop} (hher : ∀ {A B : Finset (List α)}, A ⊆ B → P B → P A)
    {C : Finset (List α)} :
    IsMaximalIn P C ↔ P C ∧ ∀ w : List α, w ∉ C → ¬ P (insert w C) := by
  constructor
  · rintro ⟨hPC, hmax⟩
    refine ⟨hPC, fun w hw hPw ↦ ?_⟩
    have heq := hmax (insert w C) hPw (Finset.subset_insert w C)
    have : w ∈ C := heq ▸ Finset.mem_insert_self w C
    exact hw this
  · rintro ⟨hPC, hno⟩
    refine ⟨hPC, fun D hPD hsub ↦ Finset.Subset.antisymm ?_ hsub⟩
    intro w hwD
    by_contra hwC
    exact hno w hwC (hher (Finset.insert_subset_iff.mpr ⟨hwD, hsub⟩) hPD)

/-! ### Bilotta et al. Dyck-path codes (Construction 1) -/

/-- Finite set of all balanced Dyck words of semilength `m` encoded as `List Bool` (`true = 1`,
`false = 0`) via `DyckStep.toUpperBool`. -/
def dyckBoolWords (m : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset { p : DyckWord // p.semilength = m }).image fun p ↦
    p.1.toList.map DyckStep.toUpperBool

lemma dyckBoolWords_def (m : ℕ) :
    dyckBoolWords m =
      (Finset.univ : Finset { p : DyckWord // p.semilength = m }).image fun p ↦
        p.1.toList.map DyckStep.toUpperBool := by rfl

lemma mem_dyckBoolWords_iff {m : ℕ} {w : List Bool} :
    w ∈ dyckBoolWords m ↔
      ∃ p : DyckWord, p.semilength = m ∧ p.toList.map DyckStep.toUpperBool = w := by
  rw [dyckBoolWords_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp⟩, _, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩

lemma length_of_mem_dyckBoolWords {m : ℕ} {w : List Bool} (hw : w ∈ dyckBoolWords m) :
    w.length = 2 * m := by
  rcases mem_dyckBoolWords_iff.mp hw with ⟨p, hp, rfl⟩
  rw [List.length_map, ← p.two_mul_semilength_eq_length, hp]

private lemma count_map_toUpperBool (s : DyckStep) (l : List DyckStep) :
    (l.map DyckStep.toUpperBool).count (DyckStep.toUpperBool s) = l.count s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases s <;> cases a <;> simp only [List.map_cons, List.count_cons, DyckStep.toUpperBool_U,
      DyckStep.toUpperBool_D, beq_self_eq_true, Bool.false_eq_true, beq_iff_eq, reduceCtorEq,
      ↓reduceIte, Nat.add_zero] at ih ⊢ <;> omega

lemma count_true_of_mem_dyckBoolWords {m : ℕ} {w : List Bool} (hw : w ∈ dyckBoolWords m) :
    w.count true = m := by
  rcases mem_dyckBoolWords_iff.mp hw with ⟨p, hp, rfl⟩
  rw [← hp, DyckWord.semilength, ← DyckStep.toUpperBool_U, count_map_toUpperBool]

lemma count_false_of_mem_dyckBoolWords {m : ℕ} {w : List Bool} (hw : w ∈ dyckBoolWords m) :
    w.count false = m := by
  rcases mem_dyckBoolWords_iff.mp hw with ⟨p, hp, rfl⟩
  rw [← hp, p.semilength_eq_count_D, ← DyckStep.toUpperBool_D, count_map_toUpperBool]

lemma count_take_false_le_true_of_mem_dyckBoolWords {m : ℕ} {w : List Bool}
    (hw : w ∈ dyckBoolWords m) (i : ℕ) :
    (w.take i).count false ≤ (w.take i).count true := by
  rcases mem_dyckBoolWords_iff.mp hw with ⟨p, _, rfl⟩
  rw [← List.map_take, ← DyckStep.toUpperBool_D, ← DyckStep.toUpperBool_U,
    count_map_toUpperBool, count_map_toUpperBool]
  exact p.count_D_le_count_U i

lemma card_dyckBoolWords (m : ℕ) : (dyckBoolWords m).card = catalan m := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan m]
  symm
  refine Finset.card_bij (fun p _ ↦ p.1.toList.map DyckStep.toUpperBool) ?_ ?_ ?_
  · intro p _
    exact mem_dyckBoolWords_iff.mpr ⟨p.1, p.2, rfl⟩
  · intro p₁ _ p₂ _ heq
    ext1; exact DyckWord.ext (List.map_injective_iff.mpr DyckStep.toUpperBool_injective heq)
  · intro w hw
    rcases mem_dyckBoolWords_iff.mp hw with ⟨p, hsemi, hp⟩
    exact ⟨⟨p, hsemi⟩, Finset.mem_univ _, hp⟩

end CodesAndBalance

end Papers.arxiv_2410_18458
