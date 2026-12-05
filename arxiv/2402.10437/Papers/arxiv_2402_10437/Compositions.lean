module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ara Basmajian, Robert Suzzi Valli,
   "Counting cusp excursions of reciprocal geodesics", arXiv:2402.10437,
   https://arxiv.org/abs/2402.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import PaperLib.Combinatorics.Enumerative.DominanceComposition.Basic

/-!
# Integer Compositions, Projectivized Signed Tuples, and Excursion Run Counts

This module formalizes the combinatorial framework of Sections 2 and 3 of Ara Basmajian and
Robert Suzzi Valli, *Counting cusp excursions of reciprocal geodesics* (`arXiv:2402.10437v1`),
stated directly on Mathlib's canonical `Composition t` and `PaperLib`'s
`Combinatorics.BoundedComposition t D`:

1. **Excursion-counted compositions ($C_t^{n, D}$)**: Compositions `c : Composition t` having
   exactly `n` parts strictly greater than `D` (`IsExcursionComposition`,
   `ExcursionComposition`), together with the identification of `ExcursionComposition t 0 D`
   with `Combinatorics.BoundedComposition t D`.
2. **Signed binary $t$-tuples ($X_t$) and projectivized tuples ($PX_t = X_t / \{\pm 1\}$)**:
   Sign sequences `SignedTuple t = Fin t → Bool`, coordinatewise negation `negTuple`, quotient
   `ProjSignedTuple t`, exact 2-to-1 fiber cardinality `card_projMap_fiber` for `1 ≤ t`, and
   the left-to-right run-length bijection `projSignedTupleEquivComposition : PX_t ≃ Composition t`
   together with its excursion-restricted form `projSignedTupleExcursionEquiv` and
   `|Composition t| = 2^{t-1}` for `1 ≤ t`.
3. **Exact count for depth threshold $D = 1$**: The slots bijection proving
   `|C_t^{n, 1}| = \binom{t}{2n}` (`card_excursionComposition_depth_one`).
4. **Single-excursion decomposition for arbitrary $D$**: Bijective decomposition of
   `ExcursionComposition t 1 D` by the length `r ∈ [D + 1, t]` and starting slot
   `k ∈ [1, t - r + 1]` of the unique part `> D`, proving equations `(3.1)` and `(3.2)`:
   $$|C_t^{1, D}| = \sum_{r = D + 1}^t \sum_{k = 1}^{t - r + 1} |C_{k-1, D}| \, |C_{t-k-r+1, D}|.$$

## Main declarations

* `Papers.arxiv_2402_10437.IsExcursionComposition`,
  `Papers.arxiv_2402_10437.ExcursionComposition`,
  `Papers.arxiv_2402_10437.excursionCompositionZeroEquivBounded`
* `Papers.arxiv_2402_10437.SignedTuple`, `Papers.arxiv_2402_10437.signOfBool`,
  `Papers.arxiv_2402_10437.negTuple`, `Papers.arxiv_2402_10437.projSetoid`,
  `Papers.arxiv_2402_10437.ProjSignedTuple`, `Papers.arxiv_2402_10437.projMap`,
  `Papers.arxiv_2402_10437.card_projMap_fiber`,
  `Papers.arxiv_2402_10437.runLengths`, `Papers.arxiv_2402_10437.projRunLengths`,
  `Papers.arxiv_2402_10437.projSignedTupleEquivComposition`,
  `Papers.arxiv_2402_10437.projSignedTupleExcursionEquiv`,
  `Papers.arxiv_2402_10437.card_composition_of_pos`
* `Papers.arxiv_2402_10437.card_excursionComposition_depth_one`
* `Papers.arxiv_2402_10437.singleExcursionEquiv`,
  `Papers.arxiv_2402_10437.card_excursionComposition_one_eq_sum`

## Source correspondence

Source file: `Cusp_Excursions_and_Rec_geodesics_Accepted.tex`
(`arXiv:2402.10437v1`):

* Section 2 (lines 244–252, Table 1 `\label{table: main results}`): `IsExcursionComposition`,
  `ExcursionComposition`, `excursionCompositionZeroEquivBounded`, `card_composition_of_pos`.
* Section 3 (lines 345–350, Figure 2 `\label{fig: diagram}`): `SignedTuple`, `signOfBool`,
  `negTuple`, `projSetoid`, `ProjSignedTuple`, `projMap`, `card_projMap_fiber`, `runLengths`,
  `projRunLengths`, `projSignedTupleEquivComposition`, `card_projSignedTuple`,
  `card_signedTuple_eq_two_mul_proj`, `projSignedTupleExcursionEquiv`.
* Section 3.1 (`\label{thm: 2n excursions}`, lines 382–404):
  `card_excursionComposition_depth_one`.
* Section 3.2 (`\label{eq: counting excursions}`,
  lines 413–454): `singleExcursionEquiv`, `card_excursionComposition_one_fixed`,
  `card_excursionComposition_one_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_10437

/-! ### Excursion-Counted Compositions ($C_t^{n, D}$) -/

/-- Predicate asserting that a composition `c : Composition t` has exactly `n` parts strictly
greater than `D`. -/
def IsExcursionComposition {t : ℕ} (n D : ℕ) (c : Composition t) : Prop :=
  (c.blocks.filter (fun r ↦ decide (D < r))).length = n

/-- Definitional unfolding of `IsExcursionComposition`. -/
theorem isExcursionComposition_def {t : ℕ} (n D : ℕ) (c : Composition t) :
    IsExcursionComposition n D c ↔ (c.blocks.filter (fun r ↦ decide (D < r))).length = n :=
  Iff.rfl

@[simp, grind =]
theorem isExcursionComposition_iff {t n D : ℕ} {c : Composition t} :
    IsExcursionComposition n D c ↔ (c.blocks.filter (fun r ↦ decide (D < r))).length = n :=
  Iff.rfl

instance instDecidableIsExcursionComposition {t : ℕ} (n D : ℕ) (c : Composition t) :
    Decidable (IsExcursionComposition n D c) :=
  inferInstanceAs (Decidable ((c.blocks.filter (fun r ↦ decide (D < r))).length = n))

/-- The subtype `C_t^{n, D}` of compositions of `t` with exactly `n` parts strictly greater than
`D`. -/
abbrev ExcursionComposition (t n D : ℕ) :=
  {c : Composition t // IsExcursionComposition n D c}

/-- Compositions of `t` with zero parts `> D` are canonically equivalent to `D`-bounded
compositions `Combinatorics.BoundedComposition t D`. -/
def excursionCompositionZeroEquivBounded (t D : ℕ) :
    ExcursionComposition t 0 D ≃ Combinatorics.BoundedComposition t D where
  toFun c :=
    ⟨c.1, fun {b} hb ↦ by
      have hnil : c.1.blocks.filter (fun r ↦ decide (D < r)) = [] :=
        List.eq_nil_of_length_eq_zero c.2
      have hfalse := List.filter_eq_nil_iff.mp hnil b hb
      simp only [decide_eq_true_eq, not_lt] at hfalse
      exact hfalse⟩
  invFun c :=
    ⟨c.toComposition, by
      have hnil : c.toComposition.blocks.filter (fun r ↦ decide (D < r)) = [] :=
        List.filter_eq_nil_iff.mpr fun r hr ↦ by
          simp only [decide_eq_true_eq, not_lt]
          exact c.blocks_le hr
      simp [isExcursionComposition_iff, hnil]⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem excursionCompositionZeroEquivBounded_apply (t D : ℕ) (c : ExcursionComposition t 0 D) :
    (excursionCompositionZeroEquivBounded t D c).toComposition = c.1 := rfl

@[simp, grind =]
theorem excursionCompositionZeroEquivBounded_symm_apply (t D : ℕ)
    (c : Combinatorics.BoundedComposition t D) :
    ((excursionCompositionZeroEquivBounded t D).symm c).1 = c.toComposition := rfl

/-- Cardinality of `ExcursionComposition t 0 D` equals `Combinatorics.generalizedFib D t`. -/
theorem card_excursionComposition_zero (t D : ℕ) :
    Fintype.card (ExcursionComposition t 0 D) =
      Fintype.card (Combinatorics.BoundedComposition t D) :=
  Fintype.card_congr (excursionCompositionZeroEquivBounded t D)

/-! ### Signed Binary Tuples ($X_t$) and Projectivized Tuples ($PX_t$) -/

/-- The space `X_t` of binary sign `t`-tuples `(ε₁, ..., ε_t) ∈ {±1}^t`, encoded via `Bool`. -/
abbrev SignedTuple (t : ℕ) := Fin t → Bool

/-- Conversion from a Boolean flag (`true` for `+1`, `false` for `-1`) to `ℤ`. -/
def signOfBool (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Definitional unfolding of `signOfBool`. -/
theorem signOfBool_def (b : Bool) : signOfBool b = if b then 1 else -1 := rfl

@[simp, grind =]
theorem signOfBool_true : signOfBool true = 1 := rfl

@[simp, grind =]
theorem signOfBool_false : signOfBool false = -1 := rfl

@[simp, grind =]
theorem signOfBool_not (b : Bool) : signOfBool (!b) = -signOfBool b := by
  cases b <;> rfl

/-- Global sign reversal `(ε₁, ..., ε_t) ↦ (-ε₁, ..., -ε_t)` on `SignedTuple t`. -/
def negTuple {t : ℕ} (x : SignedTuple t) : SignedTuple t :=
  fun i ↦ !(x i)

/-- Definitional unfolding of `negTuple`. -/
theorem negTuple_def {t : ℕ} (x : SignedTuple t) : negTuple x = fun i ↦ !(x i) := rfl

@[simp, grind =]
theorem negTuple_apply {t : ℕ} (x : SignedTuple t) (i : Fin t) : negTuple x i = !(x i) := rfl

@[simp, grind =]
theorem negTuple_negTuple {t : ℕ} (x : SignedTuple t) : negTuple (negTuple x) = x := by
  ext i; simp

/-- For `1 ≤ t`, sign reversal has no fixed points on `SignedTuple t`. -/
theorem negTuple_ne_self {t : ℕ} (ht : 1 ≤ t) (x : SignedTuple t) : negTuple x ≠ x := by
  intro h
  have hi := congrFun h ⟨0, ht⟩
  cases hx : x ⟨0, ht⟩ <;> simp [hx] at hi

/-- The `{±1}` equivalence relation on `SignedTuple t` identifying `x` and `negTuple x`. -/
def projSetoid (t : ℕ) : Setoid (SignedTuple t) where
  r x y := y = x ∨ y = negTuple x
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (negTuple_negTuple x).symm
      trans := by rintro x y z (rfl | rfl) (rfl | rfl) <;> simp }

/-- Definitional unfolding of `projSetoid`. -/
theorem projSetoid_def (t : ℕ) (x y : SignedTuple t) :
    (projSetoid t).r x y ↔ y = x ∨ y = negTuple x := Iff.rfl

@[simp, grind =]
theorem projSetoid_iff {t : ℕ} {x y : SignedTuple t} :
    (projSetoid t).r x y ↔ y = x ∨ y = negTuple x := Iff.rfl

instance instDecidableRelProjSetoid (t : ℕ) : DecidableRel (projSetoid t).r :=
  fun x y ↦ inferInstanceAs (Decidable (y = x ∨ y = negTuple x))

/-- Projectivized signed binary `t`-tuples `PX_t = X_t / {±1}`. -/
def ProjSignedTuple (t : ℕ) : Type :=
  Quotient (projSetoid t)

/-- Canonical quotient projection `τ : X_t → PX_t`. -/
def projMap (t : ℕ) : SignedTuple t → ProjSignedTuple t :=
  Quotient.mk (projSetoid t)

/-- Definitional unfolding of `projMap`. -/
theorem projMap_def (t : ℕ) (x : SignedTuple t) :
    projMap t x = Quotient.mk (projSetoid t) x := rfl

/-- Two signed tuples have the same image under `projMap t` if and only if they are equal or
negations of each other. -/
theorem projMap_eq_iff {t : ℕ} {x y : SignedTuple t} :
    projMap t x = projMap t y ↔ y = x ∨ y = negTuple x :=
  Quotient.eq

@[simp, grind =]
theorem projMap_negTuple {t : ℕ} (x : SignedTuple t) : projMap t (negTuple x) = projMap t x :=
  projMap_eq_iff.mpr (Or.inr (negTuple_negTuple x).symm)

instance instDecidableEqProjSignedTuple (t : ℕ) : DecidableEq (ProjSignedTuple t) :=
  Quotient.decidableEq

instance instFintypeProjSignedTuple (t : ℕ) : Fintype (ProjSignedTuple t) :=
  Quotient.fintype (projSetoid t)

/-- For `1 ≤ t`, the projection `τ : X_t → PX_t` is everywhere 2-to-1. -/
theorem card_projMap_fiber {t : ℕ} (ht : 1 ≤ t) (p : ProjSignedTuple t) :
    (Finset.univ.filter (fun x : SignedTuple t ↦ projMap t x = p)).card = 2 := by
  refine Quotient.inductionOn p fun x₀ ↦ ?_
  have hfib : Finset.univ.filter (fun x : SignedTuple t ↦ projMap t x = projMap t x₀) =
      {x₀, negTuple x₀} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, projMap_eq_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl) <;> simp
  change (Finset.univ.filter (fun x : SignedTuple t ↦ projMap t x = projMap t x₀)).card = 2
  rw [hfib, Finset.card_pair (Ne.symm (negTuple_ne_self ht x₀))]

/-- For `1 ≤ t`, `|X_t| = 2 |PX_t|`. -/
theorem card_signedTuple_eq_two_mul_proj {t : ℕ} (ht : 1 ≤ t) :
    Fintype.card (SignedTuple t) = 2 * Fintype.card (ProjSignedTuple t) := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (SignedTuple t)))
    (t := (Finset.univ : Finset (ProjSignedTuple t)))
    (f := projMap t) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Finset.sum_congr rfl (fun p _ ↦ card_projMap_fiber ht p),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hpart
  exact hpart

/-! ### Run-Length Bijection $PX_t \simeq C_t$ -/

/-- Auxiliary accumulator computing consecutive constant-sign run lengths given a current sign
`cur` and running count `acc`. -/
def runLengthsAux (cur : Bool) (acc : ℕ) : List Bool → List ℕ
  | [] => [acc]
  | b :: bs => if b == cur then runLengthsAux cur (acc + 1) bs else acc :: runLengthsAux b 1 bs

/-- Left-to-right lengths of consecutive constant-sign runs of a Boolean list. -/
def runLengthsList : List Bool → List ℕ
  | [] => []
  | b :: bs => runLengthsAux b 1 bs

@[simp, grind =]
theorem runLengthsList_nil : runLengthsList [] = [] := rfl

private theorem runLengthsAux_pos (cur : Bool) (acc : ℕ) (hacc : 0 < acc) (l : List Bool) :
    ∀ r ∈ runLengthsAux cur acc l, 0 < r := by
  induction l generalizing cur acc with
  | nil => simp [runLengthsAux, hacc]
  | cons b bs ih =>
    simp only [runLengthsAux]
    split
    · exact ih cur (acc + 1) (by omega)
    · simp only [List.mem_cons]; rintro r (rfl | h)
      · exact hacc
      · exact ih b 1 (by omega) r h

private theorem runLengthsAux_sum (cur : Bool) (acc : ℕ) (l : List Bool) :
    (runLengthsAux cur acc l).sum = acc + l.length := by
  induction l generalizing cur acc with
  | nil => simp [runLengthsAux]
  | cons b bs ih =>
    simp only [runLengthsAux]
    split
    · rw [ih]; simp only [List.length_cons]; omega
    · simp only [List.sum_cons, List.length_cons]; rw [ih]; omega

/-- Every run length in `runLengthsList l` is strictly positive. -/
theorem runLengthsList_pos (l : List Bool) : ∀ r ∈ runLengthsList l, 0 < r := by
  cases l with
  | nil => simp
  | cons b bs => exact runLengthsAux_pos b 1 (by omega) bs

/-- The run lengths of `l` sum to `l.length`. -/
@[simp, grind =]
theorem runLengthsList_sum (l : List Bool) : (runLengthsList l).sum = l.length := by
  cases l with
  | nil => rfl
  | cons b bs => dsimp [runLengthsList]; rw [runLengthsAux_sum b 1 bs]; simp [Nat.add_comm]

private theorem runLengthsAux_map_not (cur : Bool) (acc : ℕ) (l : List Bool) :
    runLengthsAux (!cur) acc (l.map not) = runLengthsAux cur acc l := by
  induction l generalizing cur acc with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, runLengthsAux, beq_iff_eq, Bool.not_inj_iff]
    split <;> simp [ih]

/-- Complementing every sign preserves the run-length sequence. -/
@[simp, grind =]
theorem runLengthsList_map_not (l : List Bool) :
    runLengthsList (l.map not) = runLengthsList l := by
  cases l with
  | nil => rfl
  | cons b bs => exact runLengthsAux_map_not b 1 bs

/-- Constructs the alternating Boolean list with block lengths `c` starting with sign `b`. -/
def buildSignedList (b : Bool) : List ℕ → List Bool
  | [] => []
  | r :: rs => List.replicate r b ++ buildSignedList (!b) rs

/-- Evaluating `buildSignedList` on the empty list returns `[]`. -/
@[simp] theorem buildSignedList_nil (b : Bool) : buildSignedList b [] = [] := rfl

/-- Evaluating `buildSignedList` on `r :: rs` prepends `r` copies of `b` and flips the sign. -/
@[simp] theorem buildSignedList_cons (b : Bool) (r : ℕ) (rs : List ℕ) :
    buildSignedList b (r :: rs) = List.replicate r b ++ buildSignedList (!b) rs := rfl

/-- The length of `buildSignedList b c` equals `c.sum`. -/
@[simp] theorem buildSignedList_length (b : Bool) (c : List ℕ) :
    (buildSignedList b c).length = c.sum := by
  induction c generalizing b with
  | nil => rfl
  | cons r rs ih => simp [buildSignedList_cons, ih]

private theorem buildSignedList_not (b : Bool) (c : List ℕ) :
    buildSignedList (!b) c = (buildSignedList b c).map not := by
  induction c generalizing b with
  | nil => rfl
  | cons r rs ih => simp [buildSignedList, List.map_append, ih, Function.comp_def]

private theorem runLengthsAux_replicate_same (cur : Bool) (acc k : ℕ) (rest : List Bool) :
    runLengthsAux cur acc (List.replicate k cur ++ rest) = runLengthsAux cur (acc + k) rest := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, runLengthsAux, beq_self_eq_true, ↓reduceIte]
    rw [ih]; congr 1; omega

private theorem runLengthsAux_buildSignedList_diff (cur b : Bool) (acc : ℕ) (hcb : b ≠ cur)
    (c : List ℕ) (hc : ∀ r ∈ c, 0 < r) :
    runLengthsAux cur acc (buildSignedList b c) = acc :: c := by
  induction c generalizing cur b acc with
  | nil => simp [buildSignedList, runLengthsAux]
  | cons r rs ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hc r (by simp)))
    have hbeq : (b == cur) = false := beq_eq_false_iff_ne.mpr hcb
    simp only [buildSignedList, List.replicate_succ, List.cons_append, runLengthsAux, hbeq,
      Bool.false_eq_true, ↓reduceIte]
    rw [runLengthsAux_replicate_same, ih b (!b) (1 + m) (by cases b <;> simp)
      (fun x hx ↦ hc x (by simp [hx]))]
    simp [Nat.add_comm]

private theorem runLengthsList_buildSignedList (b : Bool) (c : List ℕ) (hc : ∀ r ∈ c, 0 < r) :
    runLengthsList (buildSignedList b c) = c := by
  cases c with
  | nil => rfl
  | cons r rs =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hc r (by simp)))
    simp only [buildSignedList, List.replicate_succ, List.cons_append, runLengthsList]
    rw [runLengthsAux_replicate_same, runLengthsAux_buildSignedList_diff b (!b) (1 + m)
      (by cases b <;> simp) rs (fun x hx ↦ hc x (by simp [hx]))]
    simp [Nat.add_comm]

private theorem buildSignedList_runLengthsAux (cur : Bool) (acc : ℕ) (l : List Bool) :
    buildSignedList cur (runLengthsAux cur acc l) = List.replicate acc cur ++ l := by
  induction l generalizing cur acc with
  | nil => simp [runLengthsAux, buildSignedList]
  | cons b bs ih =>
    simp only [runLengthsAux]
    split
    · rename_i hbeq
      have hb : b = cur := eq_of_beq hbeq
      subst hb; rw [ih, List.replicate_succ']; simp
    · rename_i hbeq
      simp only [beq_iff_eq] at hbeq
      have hb : b = !cur := by cases cur <;> cases b <;> simp_all
      subst hb; simp only [buildSignedList, ih, List.replicate_one, List.singleton_append]

private theorem list_eq_buildSignedList_or_not (l : List Bool) :
    l = buildSignedList true (runLengthsList l) ∨
      l = buildSignedList false (runLengthsList l) := by
  cases l with
  | nil => exact Or.inl rfl
  | cons b bs =>
    cases b
    · right; simpa [runLengthsList] using (buildSignedList_runLengthsAux false 1 bs).symm
    · left; simpa [runLengthsList] using (buildSignedList_runLengthsAux true 1 bs).symm

/-- Reversing a Boolean list reverses its run-length sequence. -/
theorem runLengthsList_reverse (l : List Bool) :
    runLengthsList l.reverse = (runLengthsList l).reverse := by
  have hrev_build : ∀ (b : Bool) (c : List ℕ),
      (buildSignedList b c).reverse =
        buildSignedList (if c.length % 2 = 0 then !b else b) c.reverse := by
    intro b c
    induction c generalizing b with
    | nil => simp [buildSignedList]
    | cons r rs ih =>
      simp only [buildSignedList, List.reverse_append, List.reverse_replicate, List.reverse_cons,
        List.length_cons]
      rw [ih (!b)]
      clear ih
      suffices h : ∀ (b₀ : Bool) (l₁ : List ℕ),
          buildSignedList b₀ (l₁ ++ [r]) =
            buildSignedList b₀ l₁ ++
              List.replicate r (if l₁.length % 2 = 0 then b₀ else !b₀) by
        rw [h]
        have hpar : (rs.length + 1) % 2 = 0 ↔ rs.length % 2 ≠ 0 := by omega
        have hlen : rs.reverse.length = rs.length := List.length_reverse
        by_cases h0 : rs.length % 2 = 0
        · have h1 : (rs.length + 1) % 2 ≠ 0 := by omega
          simp [h0, h1, hlen]
        · have h1 : (rs.length + 1) % 2 = 0 := by omega
          simp [h0, h1, hlen]
      intro b₀ l₁
      induction l₁ generalizing b₀ with
      | nil => simp [buildSignedList]
      | cons a as iha =>
        simp only [List.cons_append, buildSignedList, List.length_cons, iha (!b₀),
          List.append_assoc]
        by_cases h0 : as.length % 2 = 0
        · have h1 : (as.length + 1) % 2 ≠ 0 := by omega
          simp [h0, h1]
        · have h1 : (as.length + 1) % 2 = 0 := by omega
          simp [h0, h1]
  have hpos := runLengthsList_pos l
  have hpos_rev : ∀ r ∈ (runLengthsList l).reverse, 0 < r := fun r hr ↦
    hpos r (List.mem_reverse.mp hr)
  rcases list_eq_buildSignedList_or_not l with h | h
  · conv_lhs => rw [h]
    rw [hrev_build, runLengthsList_buildSignedList _ _ hpos_rev]
  · conv_lhs => rw [h]
    rw [hrev_build, runLengthsList_buildSignedList _ _ hpos_rev]

/-- The run-length composition `runLengths x : Composition t` of a signed binary `t`-tuple. -/
def runLengths {t : ℕ} (x : SignedTuple t) : Composition t where
  blocks := runLengthsList (List.ofFn x)
  blocks_pos := fun {r} hr ↦ runLengthsList_pos _ r hr
  blocks_sum := by rw [runLengthsList_sum, List.length_ofFn]

/-- Definitional unfolding of `runLengths`. -/
theorem runLengths_def {t : ℕ} (x : SignedTuple t) :
    (runLengths x).blocks = runLengthsList (List.ofFn x) := rfl

@[simp, grind =]
theorem runLengths_blocks {t : ℕ} (x : SignedTuple t) :
    (runLengths x).blocks = runLengthsList (List.ofFn x) := rfl

private theorem list_ofFn_negTuple {t : ℕ} (x : SignedTuple t) :
    List.ofFn (negTuple x) = (List.ofFn x).map not := by
  rw [List.map_ofFn]; rfl

@[simp, grind =]
theorem runLengths_negTuple {t : ℕ} (x : SignedTuple t) :
    runLengths (negTuple x) = runLengths x := by
  apply Composition.ext
  simp only [runLengths_blocks, list_ofFn_negTuple, runLengthsList_map_not]

/-- Two signed tuples induce the same composition of `t` if and only if they are equal or
negations of each other. -/
theorem runLengths_eq_iff {t : ℕ} {x y : SignedTuple t} :
    runLengths x = runLengths y ↔ y = x ∨ y = negTuple x := by
  constructor
  · intro h
    have hparts : runLengthsList (List.ofFn x) = runLengthsList (List.ofFn y) :=
      congrArg Composition.blocks h
    rcases list_eq_buildSignedList_or_not (List.ofFn x) with hx | hx <;>
      rcases list_eq_buildSignedList_or_not (List.ofFn y) with hy | hy
    · left; apply List.ofFn_injective; rw [hy, ← hparts, ← hx]
    · right; apply List.ofFn_injective
      rw [list_ofFn_negTuple, hy, ← hparts]
      exact (buildSignedList_not true _).trans (congrArg (List.map not) hx.symm)
    · right; apply List.ofFn_injective
      rw [list_ofFn_negTuple, hy, ← hparts, hx,
        runLengthsList_buildSignedList false _ (runLengthsList_pos _)]
      exact buildSignedList_not false _
    · left; apply List.ofFn_injective; rw [hy, ← hparts, ← hx]
  · rintro (rfl | rfl)
    · rfl
    · exact (runLengths_negTuple x).symm

/-- Descent of `runLengths` to the projectivized quotient `PX_t = X_t / {±1}`. -/
def projRunLengths {t : ℕ} : ProjSignedTuple t → Composition t :=
  Quotient.lift runLengths (fun _ _ h ↦ runLengths_eq_iff.mpr h)

/-- Definitional unfolding of `projRunLengths`. -/
theorem projRunLengths_def {t : ℕ} (p : ProjSignedTuple t) :
    projRunLengths p = Quotient.lift runLengths (fun _ _ h ↦ runLengths_eq_iff.mpr h) p := rfl

@[simp, grind =]
theorem projRunLengths_projMap {t : ℕ} (x : SignedTuple t) :
    projRunLengths (projMap t x) = runLengths x := rfl

/-- `projRunLengths : PX_t → Composition t` is injective. -/
theorem projRunLengths_injective (t : ℕ) : Function.Injective (projRunLengths (t := t)) := by
  intro p q h
  refine Quotient.inductionOn₂ p q (fun x y hxy ↦ ?_) h
  exact projMap_eq_iff.mpr (runLengths_eq_iff.mp hxy)

/-- Canonical signed `t`-tuple starting with `true` (`+1`) whose run lengths are `c`. -/
def compToSignedTuple {t : ℕ} (c : Composition t) : SignedTuple t :=
  fun i ↦ (buildSignedList true c.blocks)[i.1]'(by
    rw [buildSignedList_length, c.blocks_sum]; exact i.2)

/-- The list of entries of `compToSignedTuple c` equals `buildSignedList true c.blocks`. -/
theorem list_ofFn_compToSignedTuple {t : ℕ} (c : Composition t) :
    List.ofFn (compToSignedTuple c) = buildSignedList true c.blocks := by
  apply List.ext_getElem
  · rw [List.length_ofFn, buildSignedList_length, c.blocks_sum]
  · intro i _ _; simp [compToSignedTuple]

/-- The run-length composition of `compToSignedTuple c` is `c`. -/
@[simp] theorem runLengths_compToSignedTuple {t : ℕ} (c : Composition t) :
    runLengths (compToSignedTuple c) = c := by
  apply Composition.ext
  simp only [runLengths_blocks, list_ofFn_compToSignedTuple]
  exact runLengthsList_buildSignedList true c.blocks (fun _ hr ↦ c.blocks_pos hr)

/-- Bijection `PX_t ≃ Composition t` between projectivized signed binary `t`-tuples and
compositions of `t` (Figure 2 of `arXiv:2402.10437v1`). -/
def projSignedTupleEquivComposition (t : ℕ) : ProjSignedTuple t ≃ Composition t where
  toFun := projRunLengths
  invFun c := projMap t (compToSignedTuple c)
  left_inv p := by
    apply projRunLengths_injective t
    apply Composition.ext
    simp only [projRunLengths_projMap, runLengths_blocks, list_ofFn_compToSignedTuple]
    exact runLengthsList_buildSignedList true _ (fun _ hr ↦ (projRunLengths p).blocks_pos hr)
  right_inv c := by
    rw [projRunLengths_projMap, runLengths_compToSignedTuple]

/-- Explicit evaluation of `projSignedTupleEquivComposition`. -/
@[simp, grind =]
theorem projSignedTupleEquivComposition_apply {t : ℕ} (p : ProjSignedTuple t) :
    projSignedTupleEquivComposition t p = projRunLengths p := rfl

/-- Explicit evaluation of `(projSignedTupleEquivComposition t).symm`. -/
@[simp, grind =]
theorem projSignedTupleEquivComposition_symm_apply {t : ℕ} (c : Composition t) :
    (projSignedTupleEquivComposition t).symm c = projMap t (compToSignedTuple c) := rfl

/-- Applying `projRunLengths` to `(projSignedTupleEquivComposition t).symm c` recovers `c`. -/
@[grind =]
theorem projSignedTupleEquivComposition_symm_apply_proj {t : ℕ} (c : Composition t) :
    projRunLengths ((projSignedTupleEquivComposition t).symm c) = c :=
  (projSignedTupleEquivComposition t).apply_symm_apply c

/-- `|PX_t| = |C_t|` for every `t`. -/
theorem card_projSignedTuple (t : ℕ) :
    Fintype.card (ProjSignedTuple t) = Fintype.card (Composition t) :=
  Fintype.card_congr (projSignedTupleEquivComposition t)

/-- For `1 ≤ t`, the number of compositions of `t` is `2 ^ (t - 1)`. -/
theorem card_composition_of_pos {t : ℕ} (ht : 1 ≤ t) :
    Fintype.card (Composition t) = 2 ^ (t - 1) := by
  have h2 : 2 * Fintype.card (Composition t) = 2 * 2 ^ (t - 1) := by
    rw [← card_projSignedTuple t, ← card_signedTuple_eq_two_mul_proj ht]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    cases t with | zero => omega | succ n => simp [pow_succ']
  omega

/-- Restriction of `PX_t ≃ C_t` to projectivized tuples with `n` runs of length `> D` and
excursion-counted compositions `C_t^{n, D}`. -/
def projSignedTupleExcursionEquiv (t n D : ℕ) :
    {p : ProjSignedTuple t // IsExcursionComposition n D (projRunLengths p)} ≃
      ExcursionComposition t n D where
  toFun p := ⟨projRunLengths p.1, p.2⟩
  invFun c := ⟨(projSignedTupleEquivComposition t).symm c.1, by simpa using c.2⟩
  left_inv p := by ext1; exact (projSignedTupleEquivComposition t).left_inv p.1
  right_inv c := by ext1; simp

@[simp, grind =]
theorem projSignedTupleExcursionEquiv_apply {t n D : ℕ}
    (p : {p : ProjSignedTuple t // IsExcursionComposition n D (projRunLengths p)}) :
    (projSignedTupleExcursionEquiv t n D p).1 = projRunLengths p.1 := rfl

@[simp, grind =]
theorem projSignedTupleExcursionEquiv_symm_apply {t n D : ℕ}
    (c : ExcursionComposition t n D) :
    ((projSignedTupleExcursionEquiv t n D).symm c).1 =
      (projSignedTupleEquivComposition t).symm c.1 := rfl

/-! ### Exact Count for $D = 1$: $|C_t^{n, 1}| = \binom{t}{2n}$ -/

private def excursionSlotsAux (offset : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs =>
    if 1 < r then
      offset :: (offset + r - 1) :: excursionSlotsAux (offset + r) rs
    else
      excursionSlotsAux (offset + r) rs

private theorem excursionSlotsAux_length (offset : ℕ) (c : List ℕ) :
    (excursionSlotsAux offset c).length = 2 * (c.filter (fun r ↦ decide (1 < r))).length := by
  induction c generalizing offset with
  | nil => rfl
  | cons r rs ih =>
    simp only [excursionSlotsAux, List.filter_cons, decide_eq_true_eq]
    split <;> simp [ih, Nat.mul_add]

private theorem excursionSlotsAux_bounds (offset : ℕ) (c : List ℕ) (hc : ∀ r ∈ c, 0 < r) :
    ∀ x ∈ excursionSlotsAux offset c, offset ≤ x ∧ x < offset + c.sum := by
  induction c generalizing offset with
  | nil => simp [excursionSlotsAux]
  | cons r rs ih =>
    have hr : 0 < r := hc r (by simp)
    simp only [excursionSlotsAux, List.sum_cons]
    split
    · simp only [List.mem_cons]
      rintro x (rfl | rfl | hx)
      · omega
      · omega
      · have := ih (offset + r) (fun y hy ↦ hc y (by simp [hy])) x hx; omega
    · intro x hx
      have := ih (offset + r) (fun y hy ↦ hc y (by simp [hy])) x hx; omega

private theorem excursionSlotsAux_pairwise (offset : ℕ) (c : List ℕ) (hc : ∀ r ∈ c, 0 < r) :
    (excursionSlotsAux offset c).Pairwise (· < ·) := by
  induction c generalizing offset with
  | nil => simp [excursionSlotsAux]
  | cons r rs ih =>
    have hr : 0 < r := hc r (by simp)
    have hrs : ∀ y ∈ rs, 0 < y := fun y hy ↦ hc y (by simp [hy])
    simp only [excursionSlotsAux]
    split
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons]
        rintro y (rfl | hy2)
        · omega
        · have := (excursionSlotsAux_bounds (offset + r) rs hrs y hy2).1; omega
      · rw [List.pairwise_cons]
        exact ⟨fun y hy ↦ by
          have := (excursionSlotsAux_bounds (offset + r) rs hrs y hy).1; omega,
          ih (offset + r) hrs⟩
    · exact ih (offset + r) hrs

private def slotsToCompositionAux (offset endBound : ℕ) : List ℕ → List ℕ
  | [] => List.replicate (endBound - offset) 1
  | a :: b :: rest =>
    List.replicate (a - offset) 1 ++ (b - a + 1) :: slotsToCompositionAux (b + 1) endBound rest
  | [_] => []

private theorem slotsToCompositionAux_succ_offset (offset endBound : ℕ) (s : List ℕ)
    (hodd : s.length ≠ 1) (hs : ∀ x ∈ s, offset + 1 ≤ x) (hend : offset + 1 ≤ endBound) :
    slotsToCompositionAux offset endBound s =
      1 :: slotsToCompositionAux (offset + 1) endBound s := by
  cases s with
  | nil =>
    simp only [slotsToCompositionAux]
    have hsub : endBound - offset = (endBound - (offset + 1)) + 1 := by omega
    rw [hsub, List.replicate_succ]
  | cons a rest =>
    cases rest with
    | nil => exact absurd rfl hodd
    | cons b rs =>
      have ha : offset + 1 ≤ a := hs a (by simp)
      simp only [slotsToCompositionAux]
      have hsub : a - offset = (a - (offset + 1)) + 1 := by omega
      rw [hsub, List.replicate_succ, List.cons_append]

private theorem slotsToCompositionAux_spec (n offset endBound : ℕ) (s : List ℕ)
    (hlen : s.length = 2 * n) (hpair : s.Pairwise (· < ·))
    (hbnd : ∀ x ∈ s, offset ≤ x ∧ x < endBound) (hend : offset ≤ endBound) :
    (∀ r ∈ slotsToCompositionAux offset endBound s, 0 < r) ∧
      (slotsToCompositionAux offset endBound s).sum = endBound - offset ∧
      ((slotsToCompositionAux offset endBound s).filter (fun r ↦ decide (1 < r))).length = n := by
  induction n generalizing offset s with
  | zero =>
    cases s with
    | nil =>
      refine ⟨by simp [slotsToCompositionAux], by simp [slotsToCompositionAux], ?_⟩
      simp only [slotsToCompositionAux]
      rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    rcases s with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have hrest_len : rest.length = 2 * n := by simp at hlen; omega
      rw [List.pairwise_cons, List.pairwise_cons] at hpair
      rcases hpair with ⟨ha_lt, hb_lt, hrest_pair⟩
      have hab : a < b := ha_lt b (by simp)
      have ha_bnd := hbnd a (by simp)
      have hb_bnd := hbnd b (by simp)
      have hrest_bnd : ∀ x ∈ rest, b + 1 ≤ x ∧ x < endBound := fun x hx ↦
        ⟨hb_lt x hx, (hbnd x (by simp [hx])).2⟩
      obtain ⟨hpos, hsum, hcnt⟩ := ih (b + 1) rest hrest_len hrest_pair hrest_bnd (by omega)
      simp only [slotsToCompositionAux, List.mem_append, List.mem_replicate, List.mem_cons,
        List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_cons,
        List.filter_append, List.filter_cons, List.length_append, decide_eq_true_eq]
      refine ⟨?_, ?_, ?_⟩
      · rintro r (⟨_, rfl⟩ | rfl | hr)
        · omega
        · omega
        · exact hpos r hr
      · rw [hsum]; omega
      · have hfilt :
            ((List.replicate (a - offset) 1).filter (fun r ↦ decide (1 < r))).length = 0 := by
          rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
        have hba : 1 < b - a + 1 := by omega
        rw [hfilt]; simp [hba, hcnt]

private theorem excursionSlotsAux_replicate_one (offset k : ℕ) (rs : List ℕ) :
    excursionSlotsAux offset (List.replicate k 1 ++ rs) = excursionSlotsAux (offset + k) rs := by
  induction k generalizing offset with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, excursionSlotsAux, Nat.lt_irrefl, ↓reduceIte]
    rw [ih]; congr 1; omega

private theorem excursionSlotsAux_slotsToCompositionAux (n offset endBound : ℕ) (s : List ℕ)
    (hlen : s.length = 2 * n) (hpair : s.Pairwise (· < ·))
    (hbnd : ∀ x ∈ s, offset ≤ x ∧ x < endBound) :
    excursionSlotsAux offset (slotsToCompositionAux offset endBound s) = s := by
  induction n generalizing offset s with
  | zero =>
    cases s with
    | nil =>
      simp only [slotsToCompositionAux]
      rw [← List.append_nil (List.replicate (endBound - offset) 1), excursionSlotsAux_replicate_one]
      rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    rcases s with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have hrest_len : rest.length = 2 * n := by simp at hlen; omega
      rw [List.pairwise_cons, List.pairwise_cons] at hpair
      rcases hpair with ⟨ha_lt, hb_lt, hrest_pair⟩
      have hab : a < b := ha_lt b (by simp)
      have ha_bnd := hbnd a (by simp)
      have hb_bnd := hbnd b (by simp)
      have hrest_bnd : ∀ x ∈ rest, b + 1 ≤ x ∧ x < endBound := fun x hx ↦
        ⟨hb_lt x hx, (hbnd x (by simp [hx])).2⟩
      simp only [slotsToCompositionAux]
      rw [excursionSlotsAux_replicate_one]
      have hoa : offset + (a - offset) = a := by omega
      have hba : 1 < b - a + 1 := by omega
      rw [hoa]
      simp only [excursionSlotsAux, hba, ↓reduceIte]
      have hab1 : a + (b - a + 1) - 1 = b := by omega
      have hab2 : a + (b - a + 1) = b + 1 := by omega
      rw [hab1, hab2, ih (b + 1) rest hrest_len hrest_pair hrest_bnd]

private theorem slotsToCompositionAux_excursionSlotsAux (offset : ℕ) (c : List ℕ)
    (hc : ∀ r ∈ c, 0 < r) :
    slotsToCompositionAux offset (offset + c.sum) (excursionSlotsAux offset c) = c := by
  induction c generalizing offset with
  | nil => simp [excursionSlotsAux, slotsToCompositionAux]
  | cons r rs ih =>
    have hr : 0 < r := hc r (by simp)
    have hrs : ∀ y ∈ rs, 0 < y := fun y hy ↦ hc y (by simp [hy])
    simp only [excursionSlotsAux, List.sum_cons]
    split
    · rename_i hgt
      simp only [slotsToCompositionAux, Nat.sub_self, List.replicate_zero, List.nil_append]
      have h1 : offset + r - 1 - offset + 1 = r := by omega
      have h2 : offset + r - 1 + 1 = offset + r := by omega
      have h3 : offset + (r + rs.sum) = (offset + r) + rs.sum := by omega
      rw [h1, h2, h3, ih (offset + r) hrs]
    · rename_i hle
      have hr1 : r = 1 := by omega
      subst hr1
      have hsum : offset + (1 + rs.sum) = (offset + 1) + rs.sum := by omega
      rw [hsum, slotsToCompositionAux_succ_offset]
      · rw [ih (offset + 1) hrs]
      · rw [excursionSlotsAux_length]; omega
      · intro x hx; exact (excursionSlotsAux_bounds (offset + 1) rs hrs x hx).1
      · omega

private abbrev SortedSlots (t k : ℕ) :=
  {s : List ℕ // s.length = k ∧ s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < t}

private def excursionCompositionOneEquivSortedSlots (t n : ℕ) :
    ExcursionComposition t n 1 ≃ SortedSlots t (2 * n) where
  toFun c :=
    ⟨excursionSlotsAux 0 c.1.blocks,
      ⟨by rw [excursionSlotsAux_length, c.2],
        excursionSlotsAux_pairwise 0 c.1.blocks (fun _ hr ↦ c.1.blocks_pos hr),
        fun x hx ↦ by
          have := (excursionSlotsAux_bounds 0 c.1.blocks (fun _ hr ↦ c.1.blocks_pos hr) x hx).2
          rw [c.1.blocks_sum] at this; omega⟩⟩
  invFun s :=
    let hspec := slotsToCompositionAux_spec n 0 t s.1 s.2.1 s.2.2.1
      (fun x hx ↦ ⟨Nat.zero_le x, s.2.2.2 x hx⟩) (Nat.zero_le t)
    ⟨⟨slotsToCompositionAux 0 t s.1, fun {r} hr ↦ hspec.1 r hr, by simpa using hspec.2.1⟩,
      hspec.2.2⟩
  left_inv c := by
    apply Subtype.ext; apply Composition.ext
    have hsum : 0 + c.1.blocks.sum = t := by simp [c.1.blocks_sum]
    simpa [hsum] using
      slotsToCompositionAux_excursionSlotsAux 0 c.1.blocks (fun _ hr ↦ c.1.blocks_pos hr)
  right_inv s := by
    ext1; exact excursionSlotsAux_slotsToCompositionAux n 0 t s.1 s.2.1 s.2.2.1
      (fun x hx ↦ ⟨Nat.zero_le x, s.2.2.2 x hx⟩)

private theorem pairwise_lt_map_val_sort {t : ℕ} (A : Finset (Fin t)) :
    ((A.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact ((A.pairwise_sort (· ≤ ·)).and (A.sort_nodup (· ≤ ·))).imp
    (fun ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab (Fin.val_injective.ne hne))

private theorem toFinset_sort_of_pairwise_lt {t : ℕ} (l : List (Fin t))
    (hpair : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (l.toFinset.pairwise_sort (· ≤ ·)) (hpair.imp fun h ↦ le_of_lt h)
  rw [List.perm_ext_iff_of_nodup (l.toFinset.sort_nodup (· ≤ ·)) hpair.nodup]
  intro x; simp

private def sortedSlotsEquivFinset (t k : ℕ) :
    SortedSlots t k ≃ {A : Finset (Fin t) // A.card = k} where
  toFun s :=
    let l : List (Fin t) := s.1.attach.map (fun x ↦ ⟨x.1, s.2.2.2 x.1 x.2⟩)
    have hnodup : l.Nodup := by
      rw [List.nodup_map_iff (fun a b h ↦ Subtype.ext (Fin.mk.inj h))]
      exact List.nodup_attach.mpr s.2.2.1.nodup
    ⟨l.toFinset, by simp [l, List.toFinset_card_of_nodup hnodup, s.2.1]⟩
  invFun A :=
    ⟨(A.1.sort (· ≤ ·)).map Fin.val, ⟨by simp [A.2], pairwise_lt_map_val_sort A.1, by simp⟩⟩
  left_inv s := by
    ext1
    let l : List (Fin t) := s.1.attach.map (fun x ↦ ⟨x.1, s.2.2.2 x.1 x.2⟩)
    have hmap : (l.map Fin.val).Pairwise (· < ·) := by
      have heq : l.map Fin.val = s.1 := by simp [l]
      rw [heq]; exact s.2.2.1
    rw [List.pairwise_map] at hmap
    change (l.toFinset.sort (· ≤ ·)).map Fin.val = s.1
    rw [toFinset_sort_of_pairwise_lt l (hmap.imp fun h ↦ h)]; simp [l]
  right_inv A := by ext x; simp

/-- Exact count of compositions of `t` with `n` excursions of depth `> 1`:
`|C_t^{n, 1}| = \binom{t}{2n}` (Theorem 3.1 of `arXiv:2402.10437v1`). -/
theorem card_excursionComposition_depth_one (t n : ℕ) :
    Fintype.card (ExcursionComposition t n 1) = Nat.choose t (2 * n) := by
  rw [Fintype.card_congr ((excursionCompositionOneEquivSortedSlots t n).trans
    (sortedSlotsEquivFinset t (2 * n))), Fintype.card_subtype]
  have hpow : Finset.univ.filter (fun A : Finset (Fin t) ↦ A.card = 2 * n) =
      Finset.univ.powersetCard (2 * n) := by ext A; simp
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Single-Excursion Decomposition for Arbitrary Depth $D$ (Equations 3.1 and 3.2) -/

/-- Split a list of positive parts at the first entry strictly greater than `D`, returning
`(prefix, firstPartGtD, suffix)`. -/
def splitFirstExcursion (D : ℕ) : List ℕ → List ℕ × ℕ × List ℕ
  | [] => ([], 0, [])
  | a :: rest =>
    if D < a then
      ([], a, rest)
    else
      let p := splitFirstExcursion D rest
      (a :: p.1, p.2.1, p.2.2)

/-- Specification of `splitFirstExcursion`: when `l` has exactly one entry strictly greater than
`D`, `splitFirstExcursion D l = (l₁, r, l₂)` splits `l = l₁ ++ r :: l₂` with `D < r` and all
entries of `l₁` and `l₂` at most `D`. -/
theorem splitFirstExcursion_spec (D : ℕ) (l : List ℕ)
    (hcnt : (l.filter (fun r ↦ decide (D < r))).length = 1) :
    let p := splitFirstExcursion D l
    l = p.1 ++ p.2.1 :: p.2.2 ∧
      D < p.2.1 ∧
      (∀ x ∈ p.1, x ≤ D) ∧
      (∀ x ∈ p.2.2, x ≤ D) := by
  induction l with
  | nil => simp at hcnt
  | cons a rest ih =>
    simp only [List.filter_cons, decide_eq_true_eq] at hcnt
    by_cases ha : D < a
    · simp only [ha, ↓reduceIte, List.length_cons, Nat.add_eq_right] at hcnt
      have hnil : rest.filter (fun r ↦ decide (D < r)) = [] :=
        List.eq_nil_of_length_eq_zero hcnt
      have hrest : ∀ x ∈ rest, x ≤ D := fun x hx ↦ by
        have := List.filter_eq_nil_iff.mp hnil x hx
        simp only [decide_eq_true_eq, not_lt] at this
        exact this
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [splitFirstExcursion, ha]
      · simp [splitFirstExcursion, ha]
      · simp [splitFirstExcursion, ha]
      · simpa [splitFirstExcursion, ha] using hrest
    · simp only [ha, ↓reduceIte] at hcnt
      obtain ⟨heq, hr, hleft, hright⟩ := ih hcnt
      have hdef : splitFirstExcursion D (a :: rest) =
          (a :: (splitFirstExcursion D rest).1, (splitFirstExcursion D rest).2.1,
            (splitFirstExcursion D rest).2.2) := by
        simp [splitFirstExcursion, ha]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hdef]; simpa using congrArg (a :: ·) heq
      · rw [hdef]; exact hr
      · rw [hdef]
        rintro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hleft x hx
      · rw [hdef]; exact hright

private theorem splitFirstExcursion_append (D : ℕ) (l₁ l₂ : List ℕ) (r : ℕ)
    (hl₁ : ∀ x ∈ l₁, x ≤ D) (hr : D < r) :
    splitFirstExcursion D (l₁ ++ r :: l₂) = (l₁, r, l₂) := by
  induction l₁ with
  | nil => simp [splitFirstExcursion, hr]
  | cons a rest ih =>
    have ha : ¬ D < a := not_lt.mpr (hl₁ a (by simp))
    simp only [List.cons_append, splitFirstExcursion, ha, ↓reduceIte]
    rw [ih (fun x hx ↦ hl₁ x (by simp [hx]))]

/-- Length `r` of the unique excursion part `> D` in a single-excursion composition
`c : ExcursionComposition t 1 D`. -/
def singleExcursionLength {t D : ℕ} (c : ExcursionComposition t 1 D) : ℕ :=
  (splitFirstExcursion D c.1.blocks).2.1

/-- 1-based starting slot `k` of the unique excursion part `> D` in a single-excursion composition
`c : ExcursionComposition t 1 D`. -/
def singleExcursionStart {t D : ℕ} (c : ExcursionComposition t 1 D) : ℕ :=
  (splitFirstExcursion D c.1.blocks).1.sum + 1

/-- Bijective decomposition of `ExcursionComposition t 1 D` into:
* the length `r ∈ [D + 1, t]` of the unique part strictly greater than `D`,
* its 1-based starting slot `k ∈ [1, t - r + 1]`,
* the `D`-bounded prefix composition of `k - 1` to its left, and
* the `D`-bounded suffix composition of `t + 1 - k - r` to its right. -/
def singleExcursionEquiv (t D : ℕ) :
    ExcursionComposition t 1 D ≃
      Σ r : Finset.Icc (D + 1) t, Σ k : Finset.Icc 1 (t - r.1 + 1),
        Combinatorics.BoundedComposition (k.1 - 1) D ×
          Combinatorics.BoundedComposition (t + 1 - k.1 - r.1) D where
  toFun c :=
    have hsp := splitFirstExcursion_spec D c.1.blocks c.2
    have hsum : (splitFirstExcursion D c.1.blocks).1.sum +
        (splitFirstExcursion D c.1.blocks).2.1 +
        (splitFirstExcursion D c.1.blocks).2.2.sum = t := by
      have h := congrArg List.sum hsp.1
      rw [c.1.blocks_sum, List.sum_append, List.sum_cons] at h
      omega
    have hr_gt : D < (splitFirstExcursion D c.1.blocks).2.1 := hsp.2.1
    have hr_mem : (splitFirstExcursion D c.1.blocks).2.1 ∈ Finset.Icc (D + 1) t :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk_mem : (splitFirstExcursion D c.1.blocks).1.sum + 1 ∈
        Finset.Icc 1 (t - (splitFirstExcursion D c.1.blocks).2.1 + 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpos_left : ∀ x ∈ (splitFirstExcursion D c.1.blocks).1, 0 < x := fun x hx ↦
      c.1.blocks_pos (hsp.1 ▸ List.mem_append_left _ hx)
    have hpos_right : ∀ x ∈ (splitFirstExcursion D c.1.blocks).2.2, 0 < x := fun x hx ↦
      c.1.blocks_pos (hsp.1 ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    ⟨⟨(splitFirstExcursion D c.1.blocks).2.1, hr_mem⟩,
      ⟨(splitFirstExcursion D c.1.blocks).1.sum + 1, hk_mem⟩,
      ⟨⟨⟨(splitFirstExcursion D c.1.blocks).1, fun hx ↦ hpos_left _ hx, by dsimp⟩,
          fun hx ↦ hsp.2.2.1 _ hx⟩,
        ⟨⟨(splitFirstExcursion D c.1.blocks).2.2, fun hx ↦ hpos_right _ hx, by dsimp; omega⟩,
          fun hx ↦ hsp.2.2.2 _ hx⟩⟩⟩
  invFun q :=
    have hr : D + 1 ≤ q.1.1 ∧ q.1.1 ≤ t := Finset.mem_Icc.mp q.1.2
    have hk : 1 ≤ q.2.1.1 ∧ q.2.1.1 ≤ t - q.1.1 + 1 := Finset.mem_Icc.mp q.2.1.2
    let l₁ := q.2.2.1.toComposition.blocks
    let l₂ := q.2.2.2.toComposition.blocks
    have hpos : ∀ x ∈ l₁ ++ q.1.1 :: l₂, 0 < x := by
      simp only [List.mem_append, List.mem_cons]
      rintro x (hx | rfl | hx)
      · exact q.2.2.1.toComposition.blocks_pos hx
      · omega
      · exact q.2.2.2.toComposition.blocks_pos hx
    have hsum : (l₁ ++ q.1.1 :: l₂).sum = t := by
      have h1 : l₁.sum = q.2.1.1 - 1 := q.2.2.1.toComposition.blocks_sum
      have h2 : l₂.sum = t + 1 - q.2.1.1 - q.1.1 := q.2.2.2.toComposition.blocks_sum
      rw [List.sum_append, List.sum_cons, h1, h2]
      omega
    have hfilt1 : l₁.filter (fun x ↦ decide (D < x)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦ by
        simp only [decide_eq_true_eq, not_lt]; exact q.2.2.1.blocks_le hx
    have hfilt2 : l₂.filter (fun x ↦ decide (D < x)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦ by
        simp only [decide_eq_true_eq, not_lt]; exact q.2.2.2.blocks_le hx
    have hcnt : ((l₁ ++ q.1.1 :: l₂).filter (fun x ↦ decide (D < x))).length = 1 := by
      rw [List.filter_append, List.filter_cons, hfilt1, hfilt2]
      have hgt : D < q.1.1 := by omega
      simp [hgt]
    ⟨⟨l₁ ++ q.1.1 :: l₂, fun hx ↦ hpos _ hx, hsum⟩, hcnt⟩
  left_inv c := by
    apply Subtype.ext; apply Composition.ext
    exact (splitFirstExcursion_spec D c.1.blocks c.2).1.symm
  right_inv q := by
    rcases q with ⟨⟨r, hr⟩, ⟨k, hk⟩, c₁, c₂⟩
    have hr' := Finset.mem_Icc.mp hr
    have hk' := Finset.mem_Icc.mp hk
    have hsp : splitFirstExcursion D (c₁.toComposition.blocks ++ r :: c₂.toComposition.blocks) =
        (c₁.toComposition.blocks, r, c₂.toComposition.blocks) :=
      splitFirstExcursion_append D c₁.toComposition.blocks c₂.toComposition.blocks r
        (fun x hx ↦ c₁.blocks_le hx) (by omega)
    have hsigma :
        ∀ (r' : Finset.Icc (D + 1) t) (hr'eq : r'.1 = r)
          (k' : Finset.Icc 1 (t - r'.1 + 1)) (hk'eq : k'.1 = k)
          (a₁ : Combinatorics.BoundedComposition (k'.1 - 1) D)
          (a₂ : Combinatorics.BoundedComposition (t + 1 - k'.1 - r'.1) D)
          (ha₁ : a₁.toComposition.blocks = c₁.toComposition.blocks)
          (ha₂ : a₂.toComposition.blocks = c₂.toComposition.blocks),
          (⟨r', ⟨k', a₁, a₂⟩⟩ :
              Σ r₀ : Finset.Icc (D + 1) t, Σ k₀ : Finset.Icc 1 (t - r₀.1 + 1),
                Combinatorics.BoundedComposition (k₀.1 - 1) D ×
                  Combinatorics.BoundedComposition (t + 1 - k₀.1 - r₀.1) D) =
            ⟨⟨r, hr⟩, ⟨⟨k, hk⟩, c₁, c₂⟩⟩ := by
      rintro ⟨r', hr'm⟩ rfl ⟨k', hk'm⟩ rfl a₁ a₂ ha₁ ha₂
      congr 2
      exact Prod.ext (Combinatorics.BoundedComposition.ext_blocks ha₁)
        (Combinatorics.BoundedComposition.ext_blocks ha₂)
    exact hsigma _ (by simp [hsp]) _ (by simp [hsp]; omega) _ _ (by simp [hsp]) (by simp [hsp])

@[simp, grind =]
theorem singleExcursionEquiv_fst {t D : ℕ} (c : ExcursionComposition t 1 D) :
    ((singleExcursionEquiv t D c).1 : ℕ) = singleExcursionLength c := rfl

@[simp, grind =]
theorem singleExcursionEquiv_snd_fst {t D : ℕ} (c : ExcursionComposition t 1 D) :
    ((singleExcursionEquiv t D c).2.1 : ℕ) = singleExcursionStart c := rfl

/-- Equation `(3.2)` on compositions:
`|C_t^{1, D}| = ∑_{r = D + 1}^t ∑_{k = 1}^{t - r + 1} |C_{k - 1, D}| * |C_{t + 1 - k - r, D}|`. -/
theorem card_excursionComposition_one_eq_sum (t D : ℕ) :
    Fintype.card (ExcursionComposition t 1 D) =
      ∑ r ∈ Finset.Icc (D + 1) t, ∑ k ∈ Finset.Icc 1 (t - r + 1),
        Fintype.card (Combinatorics.BoundedComposition (k - 1) D) *
          Fintype.card (Combinatorics.BoundedComposition (t + 1 - k - r) D) := by
  rw [Fintype.card_congr (singleExcursionEquiv t D), Fintype.card_sigma]
  rw [Finset.sum_coe_sort (Finset.Icc (D + 1) t)
    (fun r ↦ Fintype.card (Σ k : Finset.Icc 1 (t - r + 1),
      Combinatorics.BoundedComposition (k.1 - 1) D ×
        Combinatorics.BoundedComposition (t + 1 - k.1 - r) D))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.card_sigma, Finset.sum_coe_sort (Finset.Icc 1 (t - r + 1))
    (fun k ↦ Fintype.card (Combinatorics.BoundedComposition (k - 1) D ×
      Combinatorics.BoundedComposition (t + 1 - k - r) D))]
  refine Finset.sum_congr rfl fun k _ ↦ Fintype.card_prod _ _

/-- Equation `(3.1)`: for fixed admissible `r` (`D + 1 ≤ r ≤ t`)
and starting slot `k` (`1 ≤ k ≤ t - r + 1`), the number of compositions in `C_t^{1, D}` whose
unique part exceeding `D` has length `r` and starts at slot `k` is
`|C_{k - 1, D}| * |C_{t + 1 - k - r, D}|`. -/
theorem card_excursionComposition_one_fixed (t D r k : ℕ)
    (hr : r ∈ Finset.Icc (D + 1) t) (hk : k ∈ Finset.Icc 1 (t - r + 1)) :
    Fintype.card {c : ExcursionComposition t 1 D //
        singleExcursionLength c = r ∧ singleExcursionStart c = k} =
      Fintype.card (Combinatorics.BoundedComposition (k - 1) D) *
        Fintype.card (Combinatorics.BoundedComposition (t + 1 - k - r) D) := by
  have hblocks :
      ∀ (q₁ q₂ : Σ r₀ : Finset.Icc (D + 1) t, Σ k₀ : Finset.Icc 1 (t - r₀.1 + 1),
          Combinatorics.BoundedComposition (k₀.1 - 1) D ×
            Combinatorics.BoundedComposition (t + 1 - k₀.1 - r₀.1) D),
        q₁ = q₂ →
          q₁.2.2.1.toComposition.blocks = q₂.2.2.1.toComposition.blocks ∧
            q₁.2.2.2.toComposition.blocks = q₂.2.2.2.toComposition.blocks := by
    rintro q _ rfl
    exact ⟨rfl, rfl⟩
  let e : {c : ExcursionComposition t 1 D //
      singleExcursionLength c = r ∧ singleExcursionStart c = k} ≃
      Combinatorics.BoundedComposition (k - 1) D ×
        Combinatorics.BoundedComposition (t + 1 - k - r) D :=
    { toFun := fun ⟨c, hr', hk'⟩ ↦
        let q := singleExcursionEquiv t D c
        have hq1 : q.1.1 = r := hr'
        have hq2 : q.2.1.1 = k := hk'
        ⟨q.2.2.1.cast (by omega), q.2.2.2.cast (by omega)⟩
      invFun := fun p ↦
        let c := (singleExcursionEquiv t D).symm ⟨⟨r, hr⟩, ⟨⟨k, hk⟩, p⟩⟩
        have hq : singleExcursionEquiv t D c = ⟨⟨r, hr⟩, ⟨⟨k, hk⟩, p⟩⟩ :=
          (singleExcursionEquiv t D).apply_symm_apply _
        ⟨c, by rw [← singleExcursionEquiv_fst, hq], by rw [← singleExcursionEquiv_snd_fst, hq]⟩
      left_inv := fun ⟨c, hr', hk'⟩ ↦ by
        apply Subtype.ext
        apply (singleExcursionEquiv t D).injective
        rw [(singleExcursionEquiv t D).apply_symm_apply]
        rcases hq : singleExcursionEquiv t D c with ⟨⟨r₀, hr₀⟩, ⟨k₀, hk₀⟩, p₁, p₂⟩
        have hb := hblocks _ _ hq
        have hr0 : r₀ = r := by
          have h1 := singleExcursionEquiv_fst c
          rw [hq] at h1
          exact h1.trans hr'
        have hk0 : k₀ = k := by
          have h2 := singleExcursionEquiv_snd_fst c
          rw [hq] at h2
          exact h2.trans hk'
        subst hr0
        subst hk0
        congr 2
        refine Prod.ext (Combinatorics.BoundedComposition.ext_blocks ?_)
          (Combinatorics.BoundedComposition.ext_blocks ?_)
        · rw [Combinatorics.BoundedComposition.blocks_cast]
          exact hb.1
        · rw [Combinatorics.BoundedComposition.blocks_cast]
          exact hb.2
      right_inv := fun ⟨p₁, p₂⟩ ↦ by
        have hb := hblocks _ _ ((singleExcursionEquiv t D).apply_symm_apply
          ⟨⟨r, hr⟩, ⟨⟨k, hk⟩, p₁, p₂⟩⟩)
        refine Prod.ext
          (Combinatorics.BoundedComposition.ext_blocks ?_)
          (Combinatorics.BoundedComposition.ext_blocks ?_)
        · rw [Combinatorics.BoundedComposition.blocks_cast]
          exact hb.1
        · rw [Combinatorics.BoundedComposition.blocks_cast]
          exact hb.2 }
  rw [Fintype.card_congr e, Fintype.card_prod]

end Papers.arxiv_2402_10437
