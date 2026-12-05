module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05726.PreservedPatterns
public import Mathlib.Combinatorics.Enumerative.Stirling

import Mathlib.Tactic.FinCases

/-!
# Section 5 Perspective: Succession Rules and Closure Properties

Formalization of Section 5 and Table 1 of Benjamin Testart, *Generating trees growing on the left
for pattern-avoiding inversion sequences* (`arXiv:2411.05726`, DMTCS 27:1, 2025), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Statistics and Table 1 succession rules**:
   Zero count `zerosCount`, prefix-zero count `prefixZerosCount`, suffix-zero count
   `suffixZerosCount`, constant-sequence predicate `isConstantSeq`, constant/non-constant tag
   `ConstFlag`, and the seven Table 1 succession rules `rule001`, `rule011`, `rule012`, `rule021`,
   `rule101_110`, `rule102`, `rule201_210_table`, together with verification against
   `avoidsFinset` for sizes `0..4`.
2. **Additional Section 5 succession rules**:
   The multiset/list succession rule `omega120` for $\mathcal{I}(120)$, the phantom-label rules
   `omega000`, `omegaZeroPow`, `omega100`, and `omega010`, and their level counts for `0..4`.
3. **Restricted growth functions and ascent sequences**:
   Closure of `IsRestrictedGrowth` under `leftParent` and an explicit counterexample showing
   `IsAscentSeq` is not closed under `leftParent`.

(The commitment and jumping rules `Ω'_120`, `Ω''_120` and their radical generating functions are
formalized in `Papers.arxiv_2411_05726.Perspective120`.)

## Main declarations

- `Papers.arxiv_2411_05726.zerosCount`, `Papers.arxiv_2411_05726.prefixZerosCount`,
  `Papers.arxiv_2411_05726.suffixZerosCount`, `Papers.arxiv_2411_05726.isConstantSeq`,
  `Papers.arxiv_2411_05726.ConstFlag`.
- `Papers.arxiv_2411_05726.rule001`, `Papers.arxiv_2411_05726.rule011`,
  `Papers.arxiv_2411_05726.rule012`, `Papers.arxiv_2411_05726.rule021`,
  `Papers.arxiv_2411_05726.rule101_110`, `Papers.arxiv_2411_05726.rule102`,
  `Papers.arxiv_2411_05726.rule201_210_table`,
  `Papers.arxiv_2411_05726.table1_rules_card_eq_avoidsFinset_le_four`.
- `Papers.arxiv_2411_05726.omega120`, `Papers.arxiv_2411_05726.omega000`,
  `Papers.arxiv_2411_05726.omegaZeroPow`, `Papers.arxiv_2411_05726.omega100`,
  `Papers.arxiv_2411_05726.omega010`.
- `Papers.arxiv_2411_05726.IsRestrictedGrowth`,
  `Papers.arxiv_2411_05726.isRestrictedGrowth_iff_le_succ_sup`,
  `Papers.arxiv_2411_05726.isRestrictedGrowth_leftParent`,
  `Papers.arxiv_2411_05726.ascentCount`, `Papers.arxiv_2411_05726.IsAscentSeq`,
  `Papers.arxiv_2411_05726.not_isAscentSeq_leftParent_counterexample`.

## Source correspondence

Corresponds to `table_rules.tex` and
`main.tex` (Section 5, lines 535–597, 616):
- Statistics `z, p, s` and `A/B`: `zerosCount`, `prefixZerosCount`, `suffixZerosCount`,
  `isConstantSeq`, `ConstFlag`.
- Table 1 (`table_rules.tex`): `rule001`, `rule011`, `rule012`, `rule021`, `rule101_110`,
  `rule102`, `rule201_210_table`.
- Section 5 (`\Omega_{120}`, `\Omega_{000}`, `\Omega_{0^k}`, `\Omega_{100}`, `\Omega_{010}`):
  `omega120`, `omega000`, `omegaZeroPow`, `omega100`, `omega010`.
- Section 5 (restricted growth functions and ascent sequences): `IsRestrictedGrowth`,
  `isRestrictedGrowth_leftParent`, `IsAscentSeq`, `not_isAscentSeq_leftParent_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset

private theorem avoidsFinset_eq_filter (n : ℕ) (P : Finset (Σ k : ℕ, Fin k → ℕ)) :
    avoidsFinset n P = Finset.univ.filter fun σ : InversionSeq n ↦ ∀ p ∈ P, Avoids σ p.2 := by
  ext σ; simp

/-! ### 1. Statistics `z`, `p`, `s` and Table 1 succession rules -/

section TableOneRules

/-- Tag distinguishing constant sequences (`A`) from non-constant sequences (`B`). -/
inductive ConstFlag : Type
  | A
  | B
  deriving DecidableEq, Repr

/-- Number of zeros `z(σ) = |Zeros(σ)|` in an inversion sequence `σ`. -/
def zerosCount {n : ℕ} (σ : InversionSeq n) : ℕ :=
  (zeros σ).card

/-- Definitional unfolding of `zerosCount`. -/
theorem zerosCount_def {n : ℕ} (σ : InversionSeq n) : zerosCount σ = (zeros σ).card := by rfl

/-- Number `p(σ)` of consecutive leading zeros in `σ`. -/
def prefixZerosCount {n : ℕ} (σ : InversionSeq n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j ≤ i → (σ j).val = 0).card

/-- Definitional unfolding of `prefixZerosCount`. -/
theorem prefixZerosCount_def {n : ℕ} (σ : InversionSeq n) :
    prefixZerosCount σ =
      (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j ≤ i → (σ j).val = 0).card := by rfl

/-- Number `s(σ)` of consecutive trailing zeros in `σ`. -/
def suffixZerosCount {n : ℕ} (σ : InversionSeq n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, i ≤ j → (σ j).val = 0).card

/-- Definitional unfolding of `suffixZerosCount`. -/
theorem suffixZerosCount_def {n : ℕ} (σ : InversionSeq n) :
    suffixZerosCount σ =
      (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, i ≤ j → (σ j).val = 0).card := by rfl

/-- Predicate expressing that `σ : InversionSeq n` is the constant all-zero sequence. -/
def isConstantSeq {n : ℕ} (σ : InversionSeq n) : Prop :=
  zerosCount σ = n

/-- Definitional characterization of `isConstantSeq`. -/
theorem isConstantSeq_iff {n : ℕ} (σ : InversionSeq n) :
    isConstantSeq σ ↔ zerosCount σ = n := by rfl

instance instDecidableIsConstantSeq {n : ℕ} (σ : InversionSeq n) :
    Decidable (isConstantSeq σ) :=
  inferInstanceAs (Decidable (zerosCount σ = n))

/-- `σ` is constant iff every entry of `σ` equals `0`. -/
theorem isConstantSeq_iff_forall {n : ℕ} (σ : InversionSeq n) :
    isConstantSeq σ ↔ ∀ i : Fin n, (σ i).val = 0 := by
  rw [isConstantSeq_iff, zerosCount_def]
  constructor
  · intro h i
    have huniv : zeros σ = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h)
    exact mem_zeros.mp (huniv ▸ Finset.mem_univ i)
  · intro h
    have huniv : zeros σ = Finset.univ := by
      ext i; simp [mem_zeros, h i]
    rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Table 1 succession rule for `I(001)` (`A011782`). -/
def rule001 : SuccessionRule (ConstFlag × ℕ) where
  axiomLabel := (ConstFlag.A, 0)
  children
    | (ConstFlag.A, z) =>
      (ConstFlag.A, z + 1) ::ₘ (Finset.Icc 1 z).val.map (fun i ↦ (ConstFlag.B, i))
    | (ConstFlag.B, z) => (Finset.Icc 1 z).val.map (fun i ↦ (ConstFlag.B, i))

/-- Definitional unfolding of `rule001`. -/
theorem rule001_def :
    rule001 =
      { axiomLabel := (ConstFlag.A, 0)
        children := fun p ↦ match p with
          | (ConstFlag.A, z) =>
            (ConstFlag.A, z + 1) ::ₘ (Finset.Icc 1 z).val.map (fun i ↦ (ConstFlag.B, i))
          | (ConstFlag.B, z) => (Finset.Icc 1 z).val.map (fun i ↦ (ConstFlag.B, i)) } := by
  rfl

/-- Table 1 succession rule for `I(011)` (`A000110`, Bell numbers). -/
def rule011 : SuccessionRule ℕ where
  axiomLabel := 0
  children z := (z + 1) ::ₘ Multiset.replicate z z

/-- Definitional unfolding of `rule011`. -/
theorem rule011_def :
    rule011 =
      { axiomLabel := 0
        children := fun z ↦ (z + 1) ::ₘ Multiset.replicate z z } := by rfl

/-- Table 1 succession rule for `I(012)` (`A001519`, odd-indexed Fibonacci numbers). -/
def rule012 : SuccessionRule (ConstFlag × ℕ) where
  axiomLabel := (ConstFlag.A, 0)
  children
    | (ConstFlag.A, z) =>
      (ConstFlag.A, z + 1) ::ₘ
        (Finset.range z).val.bind fun i ↦ Multiset.replicate (2 ^ (z - 1 - i)) (ConstFlag.B, i)
    | (ConstFlag.B, s) =>
      (ConstFlag.B, s) ::ₘ
        (Finset.range s).val.bind fun i ↦ Multiset.replicate (2 ^ (s - 1 - i)) (ConstFlag.B, i)

/-- Definitional unfolding of `rule012`. -/
theorem rule012_def :
    rule012 =
      { axiomLabel := (ConstFlag.A, 0)
        children := fun p ↦ match p with
          | (ConstFlag.A, z) =>
            (ConstFlag.A, z + 1) ::ₘ (Finset.range z).val.bind fun i ↦
              Multiset.replicate (2 ^ (z - 1 - i)) (ConstFlag.B, i)
          | (ConstFlag.B, s) =>
            (ConstFlag.B, s) ::ₘ (Finset.range s).val.bind fun i ↦
              Multiset.replicate (2 ^ (s - 1 - i)) (ConstFlag.B, i) } := by rfl

/-- Table 1 succession rule for `I(021)` (`A155069`, large Schröder numbers). -/
def rule021 : SuccessionRule ℕ where
  axiomLabel := 0
  children p :=
    (p + 1) ::ₘ (Finset.Icc 1 p).val.bind fun i ↦ Multiset.replicate (2 ^ (p - i)) i

/-- Definitional unfolding of `rule021`. -/
theorem rule021_def :
    rule021 =
      { axiomLabel := 0
        children := fun p ↦
          (p + 1) ::ₘ (Finset.Icc 1 p).val.bind fun i ↦ Multiset.replicate (2 ^ (p - i)) i } := by
  rfl

/-- Table 1 succession rule for `I(101)` and `I(110)` (`A113227`). -/
def rule101_110 : SuccessionRule ℕ where
  axiomLabel := 0
  children z := (z + 1) ::ₘ (Finset.Icc 1 z).val.bind fun i ↦ Multiset.replicate i i

/-- Definitional unfolding of `rule101_110`. -/
theorem rule101_110_def :
    rule101_110 =
      { axiomLabel := 0
        children := fun z ↦
          (z + 1) ::ₘ (Finset.Icc 1 z).val.bind fun i ↦ Multiset.replicate i i } := by rfl

/-- `rule101_110` coincides with `omegaPCat`. -/
theorem rule101_110_eq_omegaPCat : rule101_110 = omegaPCat := by
  rw [rule101_110_def, omegaPCat_def]

/-- Table 1 succession rule for `I(102)` (`A200753`). -/
def rule102 : SuccessionRule (ℕ × ℕ) where
  axiomLabel := (0, 0)
  children
    | (s, z) =>
      if s = z then
        (z + 1, z + 1) ::ₘ
          (Finset.range z).val.bind fun i ↦
            (Finset.Icc (i + 1) z).val.bind fun j ↦
              Multiset.replicate (Nat.choose (z - i - 1) (z - j)) (i, j)
      else
        (Finset.Icc (s + 1) (z + 1)).val.map (fun j ↦ (s, j)) +
          (Finset.range s).val.bind fun i ↦
            (Finset.Icc (i + 1) z).val.bind fun j ↦
              Multiset.replicate
                (∑ k ∈ Finset.Icc (s - j) (z - j), Nat.choose (s - i - 1) k) (i, j)

/-- Definitional unfolding of `rule102`. -/
theorem rule102_def :
    rule102 =
      { axiomLabel := (0, 0)
        children := fun (s, z) ↦
          if s = z then
            (z + 1, z + 1) ::ₘ
              (Finset.range z).val.bind fun i ↦
                (Finset.Icc (i + 1) z).val.bind fun j ↦
                  Multiset.replicate (Nat.choose (z - i - 1) (z - j)) (i, j)
          else
            (Finset.Icc (s + 1) (z + 1)).val.map (fun j ↦ (s, j)) +
              (Finset.range s).val.bind fun i ↦
                (Finset.Icc (i + 1) z).val.bind fun j ↦
                  Multiset.replicate
                    (∑ k ∈ Finset.Icc (s - j) (z - j), Nat.choose (s - i - 1) k) (i, j) } := by
  rfl

/-- Table 1 succession rule for `I(201)` and `I(210)` (`A263777`). -/
def rule201_210_table : SuccessionRule (ℕ × ℕ) where
  axiomLabel := (0, 0)
  children
    | (p, z) =>
      (Finset.Icc (p + 1) (z + 1)).val.map (fun j ↦ (p + 1, j)) +
        (Finset.Icc 1 p).val.bind fun i ↦
          (Finset.Icc i z).val.bind fun j ↦
            Multiset.replicate (∑ k ∈ Finset.Icc (p - j) (z - j), Nat.choose (p - i) k) (i, j)

/-- Definitional unfolding of `rule201_210_table`. -/
theorem rule201_210_table_def :
    rule201_210_table =
      { axiomLabel := (0, 0)
        children := fun (p, z) ↦
          (Finset.Icc (p + 1) (z + 1)).val.map (fun j ↦ (p + 1, j)) +
            (Finset.Icc 1 p).val.bind fun i ↦
              (Finset.Icc i z).val.bind fun j ↦
                Multiset.replicate
                  (∑ k ∈ Finset.Icc (p - j) (z - j), Nat.choose (p - i) k) (i, j) } := by
  rfl

/-- Level counts `n = 0..4` of `rule001`, `rule011`, `rule012`, `rule021`, `rule101_110`,
`rule102`, and `rule201_210_table` agree with `avoidsFinset n {⟨3, pat⟩}`. -/
theorem table1_rules_card_eq_avoidsFinset_le_four :
    (∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      (levelMultiset rule001 n).card = (avoidsFinset n {⟨3, pat001⟩}).card) ∧
    (∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      (levelMultiset rule011 n).card = (avoidsFinset n {⟨3, pat011⟩}).card) ∧
    (∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      (levelMultiset rule012 n).card = (avoidsFinset n {⟨3, pat012⟩}).card) ∧
    (∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      (levelMultiset rule021 n).card = (avoidsFinset n {⟨3, pat021⟩}).card) ∧
    (∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      (levelMultiset rule101_110 n).card = (avoidsFinset n {⟨3, pat101⟩}).card ∧
      (levelMultiset rule101_110 n).card = (avoidsFinset n {⟨3, pat110⟩}).card) ∧
    (∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      (levelMultiset rule102 n).card = (avoidsFinset n {⟨3, pat102⟩}).card) ∧
    (∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      (levelMultiset rule201_210_table n).card = (avoidsFinset n {⟨3, pat201⟩}).card ∧
      (levelMultiset rule201_210_table n).card = (avoidsFinset n {⟨3, pat210⟩}).card) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    levelMultiset_zero, levelMultiset_succ, avoidsFinset_eq_filter]
  decide

end TableOneRules

/-! ### 2. Additional Section 5 succession rules (`Ω_120`, `Ω_000`, `Ω_0^k`, `Ω_100`, `Ω_010`) -/

section AdditionalSectionFiveRules

/-- Section 5 succession rule `Ω_120` labeling sequences by maximal zero-factor lengths. -/
def omega120 : SuccessionRule (List ℕ) where
  axiomLabel := [0]
  children
    | [] => 0
    | l0 :: ls =>
      (Finset.range (l0 + 1)).val.bind (fun r ↦
        ((Finset.univ : Finset (Fin (r + 1) → Finset.Icc 1 (l0 + 1))).filter
          fun q ↦ ∑ j : Fin (r + 1), (q j).1 ≤ l0 + 1).val.bind fun q ↦
            Multiset.replicate (Nat.choose (l0 + 1 - ∑ j : Fin (r + 1), (q j).1) r)
              (List.ofFn fun j : Fin (r + 1) ↦ (q j).1)) +
      (Finset.univ : Finset (Fin ls.length)).val.bind fun i ↦
        (Finset.range ls[i]).val.bind fun r ↦
          ((Finset.univ : Finset (Fin (r + 1) → Finset.Icc 1 ls[i])).filter
            fun q ↦ ∑ j : Fin (r + 1), (q j).1 ≤ ls[i]).val.bind fun q ↦
              Multiset.replicate
                (Nat.choose (ls[i] + 1 - ∑ j : Fin (r + 1), (q j).1) (r + 1))
                ((l0 + 1) :: ls.take i.val ++ List.ofFn fun j : Fin (r + 1) ↦ (q j).1)

/-- Definitional unfolding of `omega120`. -/
theorem omega120_def :
    omega120 =
      { axiomLabel := [0]
        children := fun ℓ ↦ match ℓ with
          | [] => 0
          | l0 :: ls =>
            (Finset.range (l0 + 1)).val.bind (fun r ↦
              ((Finset.univ : Finset (Fin (r + 1) → Finset.Icc 1 (l0 + 1))).filter
                fun q ↦ ∑ j : Fin (r + 1), (q j).1 ≤ l0 + 1).val.bind fun q ↦
                  Multiset.replicate (Nat.choose (l0 + 1 - ∑ j : Fin (r + 1), (q j).1) r)
                    (List.ofFn fun j : Fin (r + 1) ↦ (q j).1)) +
            (Finset.univ : Finset (Fin ls.length)).val.bind fun i ↦
              (Finset.range ls[i]).val.bind fun r ↦
                ((Finset.univ : Finset (Fin (r + 1) → Finset.Icc 1 ls[i])).filter
                  fun q ↦ ∑ j : Fin (r + 1), (q j).1 ≤ ls[i]).val.bind fun q ↦
                    Multiset.replicate
                      (Nat.choose (ls[i] + 1 - ∑ j : Fin (r + 1), (q j).1) (r + 1))
                      ((l0 + 1) :: ls.take i.val ++
                        List.ofFn fun j : Fin (r + 1) ↦ (q j).1) } := by rfl

/-- Level counts `n = 0..4` of `omega120` agree with `avoidsFinset n {⟨3, pat120⟩}`. -/
theorem omega120_card_eq_avoidsFinset_le_four :
    ∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      (levelMultiset omega120 n).card = (avoidsFinset n {⟨3, pat120⟩}).card := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    levelMultiset_zero, levelMultiset_succ, avoidsFinset_eq_filter]
  decide

/-- Phantom-label succession rule `Ω_000` (`(0)`, `(z) ⇝ (z-1)^choose z 2, (z)^z, (z+1)`). -/
def omega000 : SuccessionRule ℕ where
  axiomLabel := 0
  children z := (z + 1) ::ₘ (Multiset.replicate z z + Multiset.replicate (Nat.choose z 2) (z - 1))

/-- Definitional unfolding of `omega000`. -/
theorem omega000_def :
    omega000 =
      { axiomLabel := 0
        children := fun z ↦
          (z + 1) ::ₘ (Multiset.replicate z z + Multiset.replicate (Nat.choose z 2) (z - 1)) } := by
  rfl

/-- Generalized constant-pattern succession rule `Ω_{0^k}` for length `k`. -/
def omegaZeroPow (k : ℕ) : SuccessionRule ℕ where
  axiomLabel := 0
  children z := (Finset.range k).val.bind fun i ↦ Multiset.replicate (Nat.choose z i) (z + 1 - i)

/-- Definitional unfolding of `omegaZeroPow`. -/
theorem omegaZeroPow_def (k : ℕ) :
    omegaZeroPow k =
      { axiomLabel := 0
        children := fun z ↦
          (Finset.range k).val.bind fun i ↦ Multiset.replicate (Nat.choose z i) (z + 1 - i) } := by
  rfl

/-- `omega000` agrees with `omegaZeroPow 3`. -/
theorem omega000_eq_omegaZeroPow_three : omega000 = omegaZeroPow 3 := by
  rw [omega000_def, omegaZeroPow_def]
  congr 1
  funext z
  have h3 : (Finset.range 3).val = ({0, 1, 2} : Multiset ℕ) := by decide
  rw [h3, ← Multiset.singleton_add]
  simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind,
    Nat.choose_zero_right, Multiset.replicate_one, Nat.sub_zero,
    Nat.choose_one_right, show z + 1 - 1 = z by omega, show z + 1 - 2 = z - 1 by omega]

/-- Filtered `< 3` level counts `n = 0..4` of `omega000` agree with `I_n(000)`. -/
theorem omega000_card_eq_avoidsFinset_le_four :
    ∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      ((levelMultiset omega000 n).filter (· < 3)).card =
        (avoidsFinset n {⟨3, pat000⟩}).card := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    levelMultiset_zero, levelMultiset_succ, avoidsFinset_eq_filter]
  decide

/-- Phantom-label succession rule `Ω_100` (`I(100)` corresponds to labels with `z - p ∈ {0, 1}`). -/
def omega100 : SuccessionRule (ℕ × ℕ) where
  axiomLabel := (0, 0)
  children
    | (p, z) =>
      (p + 1, z + 1) ::ₘ
        (Multiset.replicate (z - p) (p + 1, z) +
          (Finset.Icc 1 p).val.bind (fun i ↦
            (Finset.Icc i z).val.bind fun j ↦
              Multiset.replicate (Nat.choose (p - i) (z - j)) (i, j)) +
          (Finset.Icc 1 p).val.bind (fun i ↦
            (Finset.Icc i (z - 1)).val.bind fun j ↦
              Multiset.replicate (Nat.choose (p - i) (z - j - 1) * (z - p)) (i, j)))

/-- Definitional unfolding of `omega100`. -/
theorem omega100_def :
    omega100 =
      { axiomLabel := (0, 0)
        children := fun (p, z) ↦
          (p + 1, z + 1) ::ₘ
            (Multiset.replicate (z - p) (p + 1, z) +
              (Finset.Icc 1 p).val.bind (fun i ↦
                (Finset.Icc i z).val.bind fun j ↦
                  Multiset.replicate (Nat.choose (p - i) (z - j)) (i, j)) +
              (Finset.Icc 1 p).val.bind (fun i ↦
                (Finset.Icc i (z - 1)).val.bind fun j ↦
                  Multiset.replicate (Nat.choose (p - i) (z - j - 1) * (z - p)) (i, j))) } := by
  rfl

/-- Filtered (`z - p ∈ {0, 1}`) level counts `n = 0..4` of `omega100` agree with `I_n(100)`. -/
theorem omega100_card_eq_avoidsFinset_le_four :
    ∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      ((levelMultiset omega100 n).filter fun x ↦ x.2 - x.1 = 0 ∨ x.2 - x.1 = 1).card =
        (avoidsFinset n {⟨3, pat100⟩}).card := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    levelMultiset_zero, levelMultiset_succ, avoidsFinset_eq_filter]
  decide

/-- Commitment-based succession rule `Ω_010` using unsigned Stirling numbers of the first kind. -/
def omega010 : SuccessionRule (ℕ × ℕ) where
  axiomLabel := (0, 0)
  children
    | (p, c) =>
      (p + 1, c) ::ₘ
        ((if 0 < c then {(p + 1, c - 1)} else 0) +
          (Finset.Icc 1 p).val.bind fun l ↦
            (Finset.range l).val.bind fun k ↦
              Multiset.replicate (Nat.choose (c + k) k * Nat.stirlingFirst l (l - k))
                (p + 1 - l, c + k))

/-- Definitional unfolding of `omega010`. -/
theorem omega010_def :
    omega010 =
      { axiomLabel := (0, 0)
        children := fun (p, c) ↦
          (p + 1, c) ::ₘ
            ((if 0 < c then {(p + 1, c - 1)} else 0) +
              (Finset.Icc 1 p).val.bind fun l ↦
                (Finset.range l).val.bind fun k ↦
                  Multiset.replicate (Nat.choose (c + k) k * Nat.stirlingFirst l (l - k))
                    (p + 1 - l, c + k)) } := by rfl

/-- Filtered (`c = 0`) level counts `n = 0..4` of `omega010` agree with `I_n(010)`. -/
theorem omega010_card_eq_avoidsFinset_le_four :
    ∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      ((levelMultiset omega010 n).filter fun x ↦ x.2 = 0).card =
        (avoidsFinset n {⟨3, pat010⟩}).card := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    levelMultiset_zero, levelMultiset_succ, avoidsFinset_eq_filter]
  decide

end AdditionalSectionFiveRules

/-! ### 3. Restricted growth functions and ascent sequences -/

section RGFAndAscentSeq

/-- An inversion sequence `σ : InversionSeq n` is a restricted growth function (RGF) if every
value `y < σ_i` appears strictly before position `i`. -/
def IsRestrictedGrowth {n : ℕ} (σ : InversionSeq n) : Prop :=
  ∀ i : Fin n, ∀ y < (σ i).val, ∃ j < i, (σ j).val = y

/-- Definitional characterization of `IsRestrictedGrowth`. -/
theorem isRestrictedGrowth_iff {n : ℕ} (σ : InversionSeq n) :
    IsRestrictedGrowth σ ↔ ∀ i : Fin n, ∀ y < (σ i).val, ∃ j < i, (σ j).val = y := by rfl

instance instDecidableIsRestrictedGrowth {n : ℕ} (σ : InversionSeq n) :
    Decidable (IsRestrictedGrowth σ) := by
  refine decidable_of_iff
    (∀ i : Fin n, ∀ y ∈ Finset.range (σ i).val, ∃ j : Fin n, j < i ∧ (σ j).val = y) ?_
  simp [isRestrictedGrowth_iff, Finset.mem_range]

/-- Equivalence between `IsRestrictedGrowth σ` and `σ_i ≤ 1 + max_{j < i} σ_j` for `i > 0`. -/
theorem isRestrictedGrowth_iff_le_succ_sup {n : ℕ} (σ : InversionSeq n) :
    IsRestrictedGrowth σ ↔
      ∀ i : Fin n, i.val ≠ 0 →
        (σ i).val ≤ 1 + (Finset.univ.filter (· < i)).sup (fun j ↦ (σ j).val) := by
  constructor
  · intro hrg i hi0
    by_cases h0 : (σ i).val = 0
    · simp [h0]
    · obtain ⟨j, hji, hj⟩ := hrg i ((σ i).val - 1) (by omega)
      have hmem : j ∈ Finset.univ.filter (· < i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
      have hle : (σ j).val ≤ (Finset.univ.filter (· < i)).sup (fun t ↦ (σ t).val) :=
        Finset.le_sup (f := fun t : Fin n ↦ (σ t).val) hmem
      omega
  · intro hsup i y hy
    induction hi_val : i.val using Nat.strong_induction_on generalizing i with | _ m ih =>
    by_cases hm : m = 0
    · have hi0 : i.val = 0 := hi_val.trans hm
      have hval := val_le_coe σ i
      omega
    · have hle := hsup i (hi_val ▸ hm)
      have hne : (Finset.univ.filter (· < i)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change 0 < i.val; omega⟩⟩
      have hy_le : y ≤ (Finset.univ.filter (· < i)).sup (fun t ↦ (σ t).val) := by omega
      obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup _ hne (fun t ↦ (σ t).val)
      have hk_ge : y ≤ (σ k).val := hk_eq ▸ hy_le
      have hki : k < i := (Finset.mem_filter.mp hk_mem).2
      rcases eq_or_lt_of_le hk_ge with rfl | hlt
      · exact ⟨k, hki, rfl⟩
      · obtain ⟨j, hjk, hjy⟩ := ih k.val (hi_val ▸ hki) k hlt rfl
        exact ⟨j, lt_trans hjk hki, hjy⟩

/-- **Theorem (Section 5)**: Restricted growth functions are closed under `leftParent`. -/
theorem isRestrictedGrowth_leftParent {n : ℕ} {σ : InversionSeq (n + 1)}
    (h : IsRestrictedGrowth σ) : IsRestrictedGrowth (leftParent σ) := by
  intro i y hy
  rw [val_leftParent] at hy
  obtain ⟨k, hk_lt, hk_val⟩ := h i.succ (y + 1) (by omega)
  cases k using Fin.cases with
  | zero => simp [val_zero_eq_zero] at hk_val
  | succ j =>
    refine ⟨j, Fin.succ_lt_succ_iff.mp hk_lt, ?_⟩
    rw [val_leftParent, hk_val, Nat.add_sub_cancel]

/-- Number of ascents `σ_j < σ_{j + 1}` strictly inside the length-`k` prefix of `σ`. -/
def ascentCount {n : ℕ} (σ : InversionSeq n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦
    j.val + 1 < k ∧ ∃ h : j.val + 1 < n, (σ j).val < (σ ⟨j.val + 1, h⟩).val).card

/-- Definitional unfolding of `ascentCount`. -/
theorem ascentCount_def {n : ℕ} (σ : InversionSeq n) (k : ℕ) :
    ascentCount σ k =
      (Finset.univ.filter fun j : Fin n ↦
        j.val + 1 < k ∧ ∃ h : j.val + 1 < n, (σ j).val < (σ ⟨j.val + 1, h⟩).val).card := by
  rfl

/-- An inversion sequence `σ : InversionSeq n` is an ascent sequence if
`σ_i ≤ 1 + ascentCount σ i` for every `i : Fin n`. -/
def IsAscentSeq {n : ℕ} (σ : InversionSeq n) : Prop :=
  ∀ i : Fin n, (σ i).val ≤ 1 + ascentCount σ i.val

/-- Definitional characterization of `IsAscentSeq`. -/
theorem isAscentSeq_iff {n : ℕ} (σ : InversionSeq n) :
    IsAscentSeq σ ↔ ∀ i : Fin n, (σ i).val ≤ 1 + ascentCount σ i.val := by rfl

instance instDecidableIsAscentSeq {n : ℕ} (σ : InversionSeq n) :
    Decidable (IsAscentSeq σ) :=
  inferInstanceAs (Decidable (∀ i : Fin n, (σ i).val ≤ 1 + ascentCount σ i.val))

/-- **Counterexample (Section 5)**: Ascent sequences are not closed under `leftParent`,
witnessed by `(0, 1, 0, 1, 3)` whose left parent `(0, 0, 0, 2)` is not an ascent sequence. -/
theorem not_isAscentSeq_leftParent_counterexample :
    (let σ : InversionSeq 5 := ofTuple ![0, 1, 0, 1, 3] (by decide);
      IsAscentSeq σ ∧ ¬ IsAscentSeq (leftParent σ)) ∧
    ∃ (n : ℕ) (σ : InversionSeq (n + 1)), IsAscentSeq σ ∧ ¬ IsAscentSeq (leftParent σ) := by
  let σ : InversionSeq 5 := ofTuple ![0, 1, 0, 1, 3] (by decide)
  have hσ : IsAscentSeq σ := by decide
  have hpar : ¬ IsAscentSeq (leftParent σ) := by
    intro h
    have hval : ∀ k : Fin 4, (leftParent σ k).val = if k.val = 3 then 2 else 0 := by
      intro k
      rw [val_leftParent]
      fin_cases k <;> decide
    have h3 := h ⟨3, by decide⟩
    have hval3 : (leftParent σ ⟨3, by decide⟩).val = 2 := hval ⟨3, by decide⟩
    have hasc : ascentCount (leftParent σ) 3 = 0 := by
      rw [ascentCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [Finset.mem_filter] at hj
      rcases hj.2 with ⟨hjlt, hj1, hcmp⟩
      rw [hval j, hval ⟨j.val + 1, hj1⟩] at hcmp
      change (if j.val = 3 then 2 else 0) < (if j.val + 1 = 3 then 2 else 0) at hcmp
      split_ifs at hcmp <;> omega
    rw [hval3] at h3
    change 2 ≤ 1 + ascentCount (leftParent σ) 3 at h3
    rw [hasc] at h3
    omega
  exact ⟨⟨hσ, hpar⟩, ⟨4, σ, hσ, hpar⟩⟩

end RGFAndAscentSeq

end Papers.arxiv_2411_05726
