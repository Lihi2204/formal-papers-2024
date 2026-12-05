module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "An NP-hard generalization of
   Nim", arXiv:2408.13834 (v1), https://arxiv.org/abs/2408.13834v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13834.SubsetSumComplexity
public import Papers.arxiv_2408_13834.SubsetSumEquilibrium

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{NP}$-Hardness of Computing Nash Equilibria in Occupation Games

This module formalizes Theorem 1.7 and its Section 2 complexity-theoretic proof
from Chunlei Liu, *"An NP-hard generalization of Nim"* (`arXiv:2408.13834v1`):

1. **Occupation game Truth decision language (`subsetSumOccupationTruthLanguage`)**:
   - The set of tuples $(t_1, \dots, t_n, t)$ for which $\mathrm{Truth}(X) = 1$ in the
     Definition 2.1 occupation game $(X, S, O)$ (`subsetSumGame`), where $A = X \in S$ by
     `univ_mem_subsetSumStates`.
2. **Polynomial-time reduction from Subset Sum (`posSubsetSumToOccupationTruth`,
   `polyTimeManyOneReducible_posSubsetSum_subsetSumOccupationTruth`)**:
   - By Corollary 2.5 (`truth_univ_subsetSumGame_eq_one_iff`), for $n \ge 1$ and $t_i \ge 1$,
     $\mathrm{Truth}(X) = 1$ in `subsetSumGame` if and only if a subset of $\{t_1, \dots, t_n\}$
     sums to $t$.
   - `posSubsetSumToOccupationTruth` computes this reduction in polynomial time under
     `encodeSubsetSumTuple`.
3. **Theorem 1.7 (`isNPHard_subsetSumOccupationTruthLanguage`,
   `isNPHard_occupationGameTruth_of_realization`,
   `isNPHard_subsetSumOccupationTruthLanguage_admissible`)**:
   - Unconditional $\mathrm{NP}$-hardness of computing $\mathrm{Truth}(X)$ in the Definition 2.1
     occupation game $(X, S, O)$, together with general $\mathrm{NP}$-hardness transfer to any
     encoded family of occupation game positions $(G_g, A_g)$ into which the Definition 2.1
     construction embeds in polynomial time with $A_{f(p)} \in G_{f(p)}.\mathrm{states}$.

## Main declarations

- `Papers.arxiv_2408_13834.subsetSumOccupationTruthLanguage`
- `Papers.arxiv_2408_13834.truth_univ_subsetSumGame_zero`
- `Papers.arxiv_2408_13834.mem_subsetSumOccupationTruthLanguage_iff_mem_subsetSumLanguage`
- `Papers.arxiv_2408_13834.isValidPosSubsetSum`
- `Papers.arxiv_2408_13834.computableInPolyTime_isValidPosSubsetSum`
- `Papers.arxiv_2408_13834.posSubsetSumToOccupationTruth`
- `Papers.arxiv_2408_13834.computableInPolyTime_posSubsetSumToOccupationTruth`
- `Papers.arxiv_2408_13834.polyTimeManyOneReducible_posSubsetSum_subsetSumOccupationTruth`
- `Papers.arxiv_2408_13834.isNPHard_subsetSumOccupationTruthLanguage`
- `Papers.arxiv_2408_13834.isNPHard_occupationGameTruth_of_realization`
- `Papers.arxiv_2408_13834.isNPHard_subsetSumOccupationTruthLanguage_admissible`
- `Papers.arxiv_2408_13834.subsetSumOccupationTruthLanguage_witness_separation`

## Source correspondence

- `main.tex` (`arXiv:2408.13834v1`):
  - Lines 90–91 (Theorem 1.7) and lines 319–328 (proof of Theorem 1.7 via
    Corollary 2.5 and reduction from the Subset Sum Problem):
    `subsetSumOccupationTruthLanguage`,
    `polyTimeManyOneReducible_posSubsetSum_subsetSumOccupationTruth`,
    `isNPHard_subsetSumOccupationTruthLanguage`,
    `isNPHard_occupationGameTruth_of_realization`.

## Formalization Notes

None in Theorem 1.7 (once Lemma 2.4 is repaired as documented in
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2408_13834

open Computability Function Set

/-! ### Theorem 1.7: Reduction to occupation game Truth and $\mathrm{NP}$-hardness -/

section Theorem17

/-- The decision language of the Definition 2.1 occupation game $(X, S, O)$ at the initial position
$A = X \in S$: the set of tuples `p = (ts, t) : List ℕ × ℕ` for which the Nash equilibrium outcome
$\mathrm{Truth}(X)$ in `subsetSumGame` equals $1$. -/
def subsetSumOccupationTruthLanguage : Set (List ℕ × ℕ) :=
  {p : List ℕ × ℕ |
    (subsetSumGame p.1.length (fun i ↦ p.1[i]) p.2).truth Finset.univ = 1}

/-- Definitional unfolding of `subsetSumOccupationTruthLanguage`. -/
lemma subsetSumOccupationTruthLanguage_def :
    subsetSumOccupationTruthLanguage =
      {p : List ℕ × ℕ |
        (subsetSumGame p.1.length (fun i ↦ p.1[i]) p.2).truth Finset.univ = 1} := rfl

/-- Membership characterization for `subsetSumOccupationTruthLanguage`. -/
@[simp, grind =]
theorem mem_subsetSumOccupationTruthLanguage_iff {p : List ℕ × ℕ} :
    p ∈ subsetSumOccupationTruthLanguage ↔
      (subsetSumGame p.1.length (fun i ↦ p.1[i]) p.2).truth Finset.univ = 1 := .rfl

/-- When $n = 0$, the carrier `SubsetSumCarrier 0 ts t` is empty, so
$\mathrm{Truth}(X) = 0$. -/
theorem truth_univ_subsetSumGame_zero (ts : Fin 0 → ℕ) (t : ℕ) :
    (subsetSumGame 0 ts t).truth Finset.univ = 0 := by
  simp

/-- By Corollary 2.5 (`truth_univ_subsetSumGame_eq_one_iff`), for every positive tuple
`p = (ts, t)` with $1 \le \mathrm{ts.length}$ and $\forall d \in \mathrm{ts},\, 1 \le d$,
`p ∈ subsetSumOccupationTruthLanguage ↔ p ∈ subsetSumLanguage`. -/
theorem mem_subsetSumOccupationTruthLanguage_iff_mem_subsetSumLanguage {p : List ℕ × ℕ}
    (hlen : 1 ≤ p.1.length) (hpos : ∀ d ∈ p.1, 1 ≤ d) :
    p ∈ subsetSumOccupationTruthLanguage ↔ p ∈ subsetSumLanguage := by
  rw [mem_subsetSumOccupationTruthLanguage_iff, mem_subsetSumLanguage_iff]
  exact truth_univ_subsetSumGame_eq_one_iff hlen (fun i ↦ hpos p.1[i] (List.getElem_mem i.2))

private lemma enc_len_props (ds : List ℕ) : (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with | nil => simp | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds; rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega⟩

private lemma getD_enc_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length + 1) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with | zero => simp | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 1).2
  have hr1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hr2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  rw [Nat.add_zero] at h0
  rw [show 2 * (encodeBinaryNat d).length + (2 * p + 2) =
    2 * ((encodeBinaryNat d).length + 1 + p) by omega] at hr1
  rw [show 2 * (encodeBinaryNat d).length + (2 * p + 3) =
    2 * ((encodeBinaryNat d).length + 1 + p) + 1 by omega] at hr2
  exact ⟨(haux _ _ p).1, h0, h1, hr1, hr2⟩

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with | zero => simp | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma count_delims_encodeBinaryNatList (ds : List ℕ) :
    ((List.range ((encodeBinaryNatList ds).length / 2)).filter fun p ↦
      !((encodeBinaryNatList ds).getD (2 * p) false)).length = ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let f (p : ℕ) := !((encodeBinaryNatList (d :: ds)).getD (2 * p) false)
    have h1 : ((List.range m).filter f).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp; dsimp only [f]; rw [((getD_enc_cons d ds p).1 (List.mem_range.mp hp)).1]; simp
    have h2 : ([m].filter f).length = 1 := by
      simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons d ds 0).2.1,
        Bool.not_false]; rfl
    have h3 : (((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).filter
        f).length = ds.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      exact List.filter_congr fun q _ ↦ by
        dsimp only [Function.comp_def, f]; rw [(getD_enc_cons d ds q).2.2.2.1]
    change ((List.range ((encodeBinaryNatList (d :: ds)).length / 2)).filter f).length = _
    rw [(enc_len_props ds).2 d, list_range_add (m + 1), List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append, h1, h2, h3]
    simp only [List.length_cons]; omega

private lemma all_tail_pos_iff_encodeBinaryNatList (head : ℕ) (tail : List ℕ) :
    ((List.range ((encodeBinaryNatList (head :: tail)).length / 2)).all fun p ↦
      !(decide (0 < p)) ||
        (encodeBinaryNatList (head :: tail)).getD (2 * p) false ||
        (encodeBinaryNatList (head :: tail)).getD (2 * (p - 1)) false) =
      decide (∀ d ∈ tail, 1 ≤ d) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
  induction tail generalizing head with
  | nil =>
    have htrue : ∀ d ∈ ([] : List ℕ), 1 ≤ d := by simp
    rw [iff_true_intro htrue, iff_true]
    intro p hp
    rw [List.mem_range, (enc_len_props []).2 head] at hp
    simp only [encodeBinaryNatList_nil, List.length_nil, Nat.zero_div, add_zero] at hp
    by_cases hp0 : 0 < p
    · by_cases hpm : p < (encodeBinaryNat head).length
      · rw [((getD_enc_cons head [] p).1 hpm).1]
        simp
      · have hpm1 : p - 1 < (encodeBinaryNat head).length := by omega
        rw [((getD_enc_cons head [] (p - 1)).1 hpm1).1]
        simp
    · simp [hp0]
  | cons d ds ih =>
    rw [List.forall_mem_cons, ← ih d]
    have hd_pos_iff : 1 ≤ d ↔ (encodeBinaryNatList (d :: ds)).getD 0 false = true := by
      constructor
      · intro hd
        have hm' : 0 < (encodeBinaryNat d).length := by
          by_contra h0
          have hnil := List.length_eq_zero_iff.mp (by omega : (encodeBinaryNat d).length = 0)
          have := encodeBinaryNat_injective (hnil.trans encodeBinaryNat_zero.symm)
          omega
        exact ((getD_enc_cons d ds 0).1 hm').1
      · intro h0
        by_contra hd0
        obtain rfl : d = 0 := by omega
        have hfalse := (getD_enc_cons 0 ds 0).2.1
        rw [encodeBinaryNat_zero, List.length_nil, Nat.mul_zero] at hfalse
        rw [hfalse] at h0
        cases h0
    rw [hd_pos_iff]
    constructor
    · intro hall
      refine ⟨?_, fun q hq ↦ ?_⟩
      · have hq0 : (encodeBinaryNat head).length + 1 <
            (encodeBinaryNatList (head :: d :: ds)).length / 2 := by
          rw [(enc_len_props (d :: ds)).2 head, (enc_len_props ds).2 d]
          omega
        have hm1 := hall ((encodeBinaryNat head).length + 1) (List.mem_range.mpr hq0)
        have hprev : (encodeBinaryNatList (head :: d :: ds)).getD
            (2 * ((encodeBinaryNat head).length + 1 - 1)) false = false := by
          rw [Nat.add_sub_cancel]
          exact (getD_enc_cons head (d :: ds) 0).2.1
        have hcurr : (encodeBinaryNatList (head :: d :: ds)).getD
            (2 * ((encodeBinaryNat head).length + 1)) false =
            (encodeBinaryNatList (d :: ds)).getD 0 false := by
          have hc := (getD_enc_cons head (d :: ds) 0).2.2.2.1
          rw [Nat.add_zero, Nat.mul_zero] at hc
          exact hc
        have hpos1 : 0 < (encodeBinaryNat head).length + 1 := Nat.succ_pos _
        rw [decide_eq_true hpos1, Bool.not_true, Bool.false_or, hcurr, hprev,
          Bool.or_false] at hm1
        exact hm1
      · by_cases hq0 : 0 < q
        · have hp : (encodeBinaryNat head).length + 1 + q <
              (encodeBinaryNatList (head :: d :: ds)).length / 2 := by
            have hq' := List.mem_range.mp hq
            rw [(enc_len_props (d :: ds)).2 head]
            omega
          have hmp := hall ((encodeBinaryNat head).length + 1 + q) (List.mem_range.mpr hp)
          have hcurr := (getD_enc_cons head (d :: ds) q).2.2.2.1
          have hprev : (encodeBinaryNatList (head :: d :: ds)).getD
              (2 * ((encodeBinaryNat head).length + 1 + q - 1)) false =
              (encodeBinaryNatList (d :: ds)).getD (2 * (q - 1)) false := by
            rw [show (encodeBinaryNat head).length + 1 + q - 1 =
              (encodeBinaryNat head).length + 1 + (q - 1) by omega]
            exact (getD_enc_cons head (d :: ds) (q - 1)).2.2.2.1
          have hpos_p : 0 < (encodeBinaryNat head).length + 1 + q := by omega
          rw [decide_eq_true hpos_p, Bool.not_true, Bool.false_or, hcurr, hprev] at hmp
          rw [decide_eq_true hq0, Bool.not_true, Bool.false_or]
          exact hmp
        · rw [decide_eq_false hq0, Bool.not_false, Bool.true_or, Bool.true_or]
    · rintro ⟨hL'0, hall'⟩ p hp
      rw [List.mem_range, (enc_len_props (d :: ds)).2 head] at hp
      by_cases hp0 : 0 < p
      · by_cases hpm : p < (encodeBinaryNat head).length
        · rw [((getD_enc_cons head (d :: ds) p).1 hpm).1]
          simp
        · by_cases hpeq : p = (encodeBinaryNat head).length
          · have hpm1 : p - 1 < (encodeBinaryNat head).length := by omega
            rw [((getD_enc_cons head (d :: ds) (p - 1)).1 hpm1).1]
            simp
          · obtain ⟨q, rfl⟩ : ∃ q, p = (encodeBinaryNat head).length + 1 + q :=
              ⟨p - ((encodeBinaryNat head).length + 1), by omega⟩
            have hq_lt : q < (encodeBinaryNatList (d :: ds)).length / 2 := by omega
            rcases eq_or_ne q 0 with rfl | hq0
            · have hcurr := (getD_enc_cons head (d :: ds) 0).2.2.2.1
              rw [Nat.mul_zero] at hcurr
              rw [hcurr, hL'0]
              simp
            · have hmp := hall' q (List.mem_range.mpr hq_lt)
              have hcurr := (getD_enc_cons head (d :: ds) q).2.2.2.1
              have hprev : (encodeBinaryNatList (head :: d :: ds)).getD
                  (2 * ((encodeBinaryNat head).length + 1 + q - 1)) false =
                  (encodeBinaryNatList (d :: ds)).getD (2 * (q - 1)) false := by
                rw [show (encodeBinaryNat head).length + 1 + q - 1 =
                  (encodeBinaryNat head).length + 1 + (q - 1) by omega]
                exact (getD_enc_cons head (d :: ds) (q - 1)).2.2.2.1
              have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
              rw [decide_eq_true hq_pos, Bool.not_true, Bool.false_or] at hmp
              rw [decide_eq_true hp0, Bool.not_true, Bool.false_or, hcurr, hprev]
              exact hmp
      · simp [hp0]

/-- Boolean indicator testing whether `p = (ts, t) : List ℕ × ℕ` satisfies the positivity
preconditions $1 \le \mathrm{ts.length}$ and $\forall d \in \mathrm{ts},\, 1 \le d$. -/
def isValidPosSubsetSum (p : List ℕ × ℕ) : Bool :=
  decide (1 ≤ p.1.length) && decide (∀ d ∈ p.1, 1 ≤ d)

section PolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

/-- `isValidPosSubsetSum` is computable in polynomial time under `encodeSubsetSumTuple`. -/
theorem computableInPolyTime_isValidPosSubsetSum :
    ComputableInPolyTime encodeSubsetSumTuple encodeBool isValidPosSubsetSum := by
  have hL0 : ComputableInPolyTime encodeSubsetSumTuple (id : List Bool → List Bool)
      encodeSubsetSumTuple :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hB0 : ComputableInPolyTime encodeSubsetSumTuple unaryUnit
      (fun p ↦ (encodeSubsetSumTuple p).length / 2) :=
    pdiv (hL0.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 2)
  have hL1 : ComputableInPolyTime (encodeProdList encodeSubsetSumTuple unaryUnit)
      (id : List Bool → List Bool) (fun q ↦ encodeSubsetSumTuple q.1) :=
    pfst.comp hL0
  have hCount := hB0.count_lt (pgetD hL1 (pmul (pconst 2) psnd)).not
  have hLenChk := ple (pconst 2) hCount
  have hPosStep := ((plt (pconst 0) psnd).not.or
    (pgetD hL1 (pmul (pconst 2) psnd))).or
    (pgetD hL1 (pmul (pconst 2) (psub psnd (pconst 1))))
  have hPosChk := hB0.forall_lt hPosStep
  refine (hLenChk.and hPosChk).of_eq fun ⟨ts, t⟩ ↦ ?_
  dsimp only [Function.comp_apply, isValidPosSubsetSum]
  congr 1
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, encodeSubsetSumTuple_def,
      count_delims_encodeBinaryNatList (t :: ts)]
    simp only [List.length_cons]
    omega
  · exact all_tail_pos_iff_encodeBinaryNatList t ts

/-- Polynomial-time many-one reduction mapping `p : List ℕ × ℕ` to `p` when `isValidPosSubsetSum p`
holds, and to the terminal losing game tuple `([], 0)` otherwise. -/
def posSubsetSumToOccupationTruth (p : List ℕ × ℕ) : List ℕ × ℕ :=
  if isValidPosSubsetSum p then p else ([], 0)

/-- `posSubsetSumToOccupationTruth` is computable in polynomial time under
`encodeSubsetSumTuple`. -/
theorem computableInPolyTime_posSubsetSumToOccupationTruth :
    ComputableInPolyTime encodeSubsetSumTuple encodeSubsetSumTuple
      posSubsetSumToOccupationTruth :=
  ComputableInPolyTime.ite computableInPolyTime_isValidPosSubsetSum
    (computableInPolyTime_id encodeSubsetSumTuple) (pconst ([], 0))

end PolyHelpers

/-- **Section 2 Reduction (via Corollary 2.5)**: `posSubsetSumLanguage` polynomial-time many-one
reduces to `subsetSumOccupationTruthLanguage`. -/
theorem polyTimeManyOneReducible_posSubsetSum_subsetSumOccupationTruth :
    PolyTimeManyOneReducible encodeSubsetSumTuple encodeSubsetSumTuple
      posSubsetSumLanguage subsetSumOccupationTruthLanguage := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨posSubsetSumToOccupationTruth, computableInPolyTime_posSubsetSumToOccupationTruth,
     fun ⟨ts, t⟩ ↦ ?_⟩
  dsimp only [posSubsetSumToOccupationTruth]
  by_cases hv : isValidPosSubsetSum (ts, t) = true
  · rw [ite_eq_left hv]
    have hv' : 1 ≤ ts.length ∧ ∀ d ∈ ts, 1 ≤ d := by
      simpa [isValidPosSubsetSum] using hv
    rw [mem_posSubsetSumLanguage_iff,
      mem_subsetSumOccupationTruthLanguage_iff_mem_subsetSumLanguage hv'.1 hv'.2]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hv'.1, hv'.2, h⟩⟩
  · rw [ite_eq_right hv, mem_posSubsetSumLanguage_iff,
      mem_subsetSumOccupationTruthLanguage_iff]
    have hnot : ¬ (1 ≤ ts.length ∧ ∀ d ∈ ts, 1 ≤ d) := by
      intro h
      apply hv
      simpa [isValidPosSubsetSum] using h
    refine ⟨fun h ↦ (hnot ⟨h.1, h.2.1⟩).elim, fun h0 ↦ ?_⟩
    dsimp only [List.length_nil] at h0
    rw [truth_univ_subsetSumGame_zero] at h0
    omega

/-- **Theorem 1.7 (`arXiv:2408.13834v1`)**:
Computing the Nash equilibrium value $\mathrm{Truth}(X)$ in the occupation game $(X, S, O)$
(`subsetSumOccupationTruthLanguage`, where $A = X \in S$ by `univ_mem_subsetSumStates`) is
unconditionally $\mathrm{NP}$-hard. -/
theorem isNPHard_subsetSumOccupationTruthLanguage :
    IsNPHard encodeSubsetSumTuple subsetSumOccupationTruthLanguage :=
  posSubsetSumLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_posSubsetSum_subsetSumOccupationTruth

/-- **Theorem 1.7 (General Occupation Game Family Transfer)**:
Let `γ : Type` be any representation type of occupation game positions with a finite-alphabet
encoding `eγ : γ → List Γ`, where each `g : γ` specifies an occupation game
`G g : OccupationGame (X g)` and a position `A g : Finset (X g)`. If the Definition 2.1
occupation game family `(subsetSumGame, Finset.univ)` embeds into `γ` via a polynomial-time map
`f : List ℕ × ℕ → γ` sending every tuple `p` to an admissible state `A (f p) ∈ (G (f p)).states`
and preserving `OccupationGame.truth`, then deciding
`{g : γ | A g ∈ (G g).states ∧ (G g).truth (A g) = 1}` is $\mathrm{NP}$-hard under `eγ`. -/
theorem isNPHard_occupationGameTruth_of_realization
    {γ Γ : Type} [Finite Γ] {eγ : γ → List Γ}
    {X : γ → Type*} [∀ g, DecidableEq (X g)]
    (G : ∀ g : γ, OccupationGame (X g))
    (A : ∀ g : γ, Finset (X g))
    {f : List ℕ × ℕ → γ}
    (hf : ComputableInPolyTime encodeSubsetSumTuple eγ f)
    (hA : ∀ p : List ℕ × ℕ, A (f p) ∈ (G (f p)).states)
    (htruth : ∀ p : List ℕ × ℕ,
      (G (f p)).truth (A (f p)) =
        (subsetSumGame p.1.length (fun i ↦ p.1[i]) p.2).truth Finset.univ) :
    IsNPHard eγ {g : γ | A g ∈ (G g).states ∧ (G g).truth (A g) = 1} := by
  have hred : PolyTimeManyOneReducible encodeSubsetSumTuple eγ
      subsetSumOccupationTruthLanguage
      {g : γ | A g ∈ (G g).states ∧ (G g).truth (A g) = 1} :=
    polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun p ↦ by
      simp [mem_subsetSumOccupationTruthLanguage_iff, hA p, htruth p]⟩
  exact IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posSubsetSum.trans
      (polyTimeManyOneReducible_posSubsetSum_subsetSumOccupationTruth.trans hred))

/-- Concrete instantiation of `isNPHard_occupationGameTruth_of_realization` on the Definition 2.1
occupation game family `(subsetSumGame, Finset.univ)`. -/
theorem isNPHard_subsetSumOccupationTruthLanguage_admissible :
    IsNPHard encodeSubsetSumTuple
      {p : List ℕ × ℕ |
        Finset.univ ∈ (subsetSumGame p.1.length (fun i ↦ p.1[i]) p.2).states ∧
          (subsetSumGame p.1.length (fun i ↦ p.1[i]) p.2).truth Finset.univ = 1} :=
  isNPHard_occupationGameTruth_of_realization
    (G := fun p : List ℕ × ℕ ↦ subsetSumGame p.1.length (fun i ↦ p.1[i]) p.2)
    (A := fun _ ↦ Finset.univ)
    (f := id)
    (computableInPolyTime_id encodeSubsetSumTuple)
    (fun p ↦ univ_mem_subsetSumStates p.1.length (fun i ↦ p.1[i]) p.2)
    (fun _ ↦ rfl)

/-- Concrete non-vacuity separation witness for `posSubsetSumLanguage`, `subsetSumLanguage`, and
`subsetSumOccupationTruthLanguage`:
- `([1, 2], 3)` is a yes-instance ($\mathrm{Truth}(X) = 1$), and
- `([1, 3], 2)` is a no-instance ($\mathrm{Truth}(X) = 0$). -/
theorem subsetSumOccupationTruthLanguage_witness_separation :
    (([1, 2], 3) ∈ posSubsetSumLanguage ∧
      ([1, 2], 3) ∈ subsetSumOccupationTruthLanguage) ∧
    (([1, 3], 2) ∉ subsetSumLanguage ∧
      ([1, 3], 2) ∉ subsetSumOccupationTruthLanguage) := by
  have hYes_sub : ([1, 2], 3) ∈ subsetSumLanguage := by
    rw [mem_subsetSumLanguage_iff]
    exact ⟨Finset.univ, by decide⟩
  have hYes_pos : ([1, 2], 3) ∈ posSubsetSumLanguage :=
    ⟨by decide, fun d hd ↦ by simp at hd; omega, hYes_sub⟩
  have hYes_truth : ([1, 2], 3) ∈ subsetSumOccupationTruthLanguage :=
    (mem_subsetSumOccupationTruthLanguage_iff_mem_subsetSumLanguage
      hYes_pos.1 hYes_pos.2.1).mpr hYes_sub
  have hNo_sub : ([1, 3], 2) ∉ subsetSumLanguage := by
    rw [mem_subsetSumLanguage_iff]
    rintro ⟨I, hI⟩
    revert I
    decide
  have hNo_truth : ([1, 3], 2) ∉ subsetSumOccupationTruthLanguage := by
    rw [mem_subsetSumOccupationTruthLanguage_iff_mem_subsetSumLanguage
      (by decide) (fun d hd ↦ by simp at hd; omega)]
    exact hNo_sub
  exact ⟨⟨hYes_pos, hYes_truth⟩, ⟨hNo_sub, hNo_truth⟩⟩

end Theorem17

end Papers.arxiv_2408_13834
