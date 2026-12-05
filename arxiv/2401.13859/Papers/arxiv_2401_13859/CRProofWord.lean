module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ramsay, "Proving the 5-Engel identity
   in the 2-generator group of exponent four", arXiv:2401.13859,
   https://arxiv.org/abs/2401.13859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13859.EngelWords
public import Papers.arxiv_2401_13859.ReducedBracelets
public import Papers.arxiv_2401_13859.StandardisedProofWords
public import TauCeti.GroupTheory.Presentation.GroupPresentation

/-!
# The 26-Relator CR Proof Word and Unconditional 5-Engel Identity (`arxiv-2401.13859`)

Formal verification of Colin Ramsay's 26-relator fourth-power proof word (`CR`) for the fifth
Engel word $E_5(a, b)$ in `FreeGroup (Fin 2)` and the resulting unconditional 5-Engel theorem
for groups of exponent dividing `4` and all free Burnside groups $B(m, 4)$ (`arXiv:2401.13859`).

Scope note: this module formalizes and verifies the printed `CR` proof word (`main.tex:298-304`)
and its ex post 13-relator presentation; the exact group orders $2^{12}$ (`B(2,4)`) and
$2^{13}$ (`crPresentation`, plus its 8-relator reduction) are established in `BurnsideOrder`
and `CRGroupOrder`, while unprinted proof words (`GH`, `AVK`, `1to4`, `inf`) and their unprinted
presentations/orders ($2^{24}$, $2^{13}$ for `1to4`, $\infty$) lie outside the scope.

## Main declarations

- **Concrete CR proof word (`PresentedGroup`)**: `crSpacers`, `crBases`, `crRelWords`,
  `crExplicitProofWord`, `crProofWord`, `crExplicitProofWord_eval`, `crProofWord_eval`,
  `crExplicitProofWord_excise`, `crProofWord_excise`, `crExplicitProofWord_findFoldableBorder`,
  `crExplicitProofWord_isStandardisedReducedForm`.
- **Base-word certification (`PresentedGroup`)**: `crBases_length_bounds`,
  `isCyclicallyReduced_crBases`, `isPrimitiveCycRed_crBases`, `crBaseLyndonBracelet`,
  `crBases_count_length_one` .. `crBases_count_length_five`, `crBases_exists_of_mem_Icc`.
- **Table 2 CR statistics (`PresentedGroup`)**: `crExplicitProofWord_totalLengthWithParens`,
  `crExplicitProofWord_rels_length`, `crExplicitProofWord_rels_length_sum`,
  `crBases_length_sum`, `crMeanBaseWordLength_eq`, `crMeanBaseWordLength_approx`,
  `crExplicitProofWord_spacers_length_sum`, `crConjPairs_eq`, `crPairsPerRelator_approx`.
- **Ex post 13-relator presentation (`PresentedGroup`)**: `cr13Bases`, `cr13Relators`,
  `cr13Transcribed`, `crPresentation`, `crPresentation_matchesMetadata`,
  `crPresentation_relatorsCyclicallyReduced`, `crPresentation_relatorSet`,
  `cr13Bases_distinct_reducedBracelet`, `crBases_bracelet_cr13Bases`,
  `crBases_braceletRel_cr13Bases`, `cr13Bases_bracelet_crBases`,
  `cr13Bases_braceletRel_crBases`, `crBases_distinct_reducedBracelet`,
  `normalClosure_crBases_eq_cr13Relators`, `normalClosure_crProofWord_rels_eq_cr13Relators`,
  `crProofWord_rels_mem_normalClosure_cr13`, `fifthEngelWord_mem_normalClosure_cr13`,
  `mk_cr13Relators_fifthEngelWord`.
- **Unconditional 5-Engel theorems (`FreeGroup`, `Group`, `FreeBurnsideGroup`)**:
  `FreeGroup.fifthEngelWord_mem_closure_fourthPowers`,
  `Group.engelWord_five_mem_closure_fourthPowers_uncond`,
  `Group.isNEngel_five_of_hasExponentDividing_four`, `FreeBurnsideGroup.isNEngel_five`.

## Source correspondence

From `main.tex`:
- Section 1 (`lines 48-49, 65-67, 84-88`): `FreeGroup.fifthEngelWord_mem_closure_fourthPowers`,
  `Group.engelWord_five_mem_closure_fourthPowers_uncond`,
  `Group.isNEngel_five_of_hasExponentDividing_four`, `FreeBurnsideGroup.isNEngel_five`.
- Section 3 (`lines 261-280`, Table 2 `\label{tab1}` `CR` column):
  `crExplicitProofWord_totalLengthWithParens`, `crExplicitProofWord_rels_length`,
  `crExplicitProofWord_rels_length_sum`, `crBases_length_sum`, `crMeanBaseWordLength_eq`,
  `crMeanBaseWordLength_approx`, `crExplicitProofWord_spacers_length_sum`, `crConjPairs_eq`,
  `crPairsPerRelator_approx`, `cr13Bases_distinct_reducedBracelet`,
  `crBases_distinct_reducedBracelet`.
- Section 3 (`lines 295-317`): `crExplicitProofWord`, `crProofWord`, `crExplicitProofWord_eval`,
  `crExplicitProofWord_excise`, `crExplicitProofWord_isStandardisedReducedForm`,
  `isPrimitiveCycRed_crBases`, `crBases_exists_of_mem_Icc`, `crPresentation`,
  `cr13Bases_bracelet_crBases`, `normalClosure_crBases_eq_cr13Relators`,
  `normalClosure_crProofWord_rels_eq_cr13Relators`, `fifthEngelWord_mem_normalClosure_cr13`,
  `mk_cr13Relators_fifthEngelWord`.
-/

@[expose] public section

namespace Papers.arxiv_2401_13859

namespace FreeGroup

open _root_.FreeGroup

/-- Conjugation identity for cyclic list rotation in `FreeGroup α`:
`mk (L.rotate k) = u⁻¹ * mk L * u` for `u = mk (L.take (k % L.length))`. -/
theorem mk_rotate_isConj {α : Type*} (L : List (α × Bool)) (k : ℕ) :
    ∃ u : FreeGroup α, mk (L.rotate k) = u⁻¹ * mk L * u := by
  cases L with
  | nil => exact ⟨1, by simp⟩
  | cons a tl =>
    let p := (a :: tl).take (k % (a :: tl).length)
    let q := (a :: tl).drop (k % (a :: tl).length)
    refine ⟨mk p, ?_⟩
    have hsplit : a :: tl = p ++ q := (List.take_append_drop _ _).symm
    calc
      mk ((a :: tl).rotate k) = mk (q ++ p) := by
        rw [← List.rotate_mod,
          List.rotate_eq_drop_append_take (Nat.mod_lt k (Nat.zero_lt_succ tl.length)).le]
      _ = (mk p)⁻¹ * mk (p ++ q) * mk p := by
        rw [← mul_mk, ← mul_mk, ← mul_assoc, inv_mul_cancel, one_mul, mul_mk]
      _ = (mk p)⁻¹ * mk (a :: tl) * mk p := by rw [← hsplit]

/-- If `mk b₀ ^ 4 ∈ R` and `b` is a cyclic rotation of `b₀` or `invRev b₀`, then `mk b ^ 4` lies
in `Subgroup.normalClosure R`. -/
theorem pow_mk_mem_normalClosure_of_bracelet {α : Type*} {R : Set (FreeGroup α)}
    {b b₀ : List (α × Bool)} (hb₀ : mk b₀ ^ 4 ∈ R)
    (heq : ∃ k : ℕ, b = b₀.rotate k ∨ b = (invRev b₀).rotate k) :
    mk b ^ 4 ∈ Subgroup.normalClosure R := by
  obtain ⟨k, rfl | rfl⟩ := heq
  · obtain ⟨u, hu⟩ := mk_rotate_isConj b₀ k
    have hpow : (u⁻¹ * mk b₀ * u) ^ 4 = u⁻¹ * mk b₀ ^ 4 * u := by
      simpa [MulAut.conj_apply] using (map_pow (MulAut.conj u⁻¹) (mk b₀) 4).symm
    rw [hu, hpow]
    simpa using (Subgroup.normalClosure_normal (s := R)).conj_mem _
      (Subgroup.subset_normalClosure hb₀) u⁻¹
  · obtain ⟨u, hu⟩ := mk_rotate_isConj (invRev b₀) k
    have hpow : (u⁻¹ * (mk b₀)⁻¹ * u) ^ 4 = u⁻¹ * (mk b₀ ^ 4)⁻¹ * u := by
      rw [← inv_pow]
      simpa [MulAut.conj_apply] using (map_pow (MulAut.conj u⁻¹) (mk b₀)⁻¹ 4).symm
    rw [hu, ← inv_mk, hpow]
    simpa using (Subgroup.normalClosure_normal (s := R)).conj_mem _
      ((Subgroup.normalClosure R).inv_mem (Subgroup.subset_normalClosure hb₀)) u⁻¹

end FreeGroup

namespace PresentedGroup

/-! ### Concrete CR Proof Word Data -/

/-- The 27 freely reduced spacer words of the 26-relator fourth-power `CR` proof word for
$E_5(a, b)$. -/
def crSpacers : List (List (Fin 2 × Bool)) :=
  [ [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true),
      (0, true), (1, true), (0, false), (1, false), (0, true)],
    [],
    [(0, false), (1, true)],
    [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true)],
    [],
    [(0, false), (1, true), (0, false), (0, false), (0, false), (1, true)],
    [],
    [],
    [(1, false), (1, false), (0, true), (1, false), (0, false), (1, true)],
    [(0, true), (1, true), (0, false), (1, false), (0, true), (1, true), (0, false)],
    [(1, true)],
    [(0, true), (1, false), (0, false), (1, false)],
    [(0, true), (1, true), (0, false), (1, true), (0, true), (1, true), (0, false)],
    [(1, false)],
    [(0, true), (1, false), (0, false), (1, true), (1, true), (0, true),
      (1, false), (0, false)],
    [],
    [(0, false)],
    [(1, false)],
    [(1, true)],
    [(0, true), (0, true)],
    [(1, true), (0, false)],
    [(1, false), (0, true), (1, false)],
    [(0, false), (1, false), (0, true), (1, true), (0, false), (0, false), (1, false)],
    [(0, false)],
    [(1, false)],
    [],
    [(1, true), (0, true), (1, true), (0, true), (0, true), (1, false), (0, false),
      (1, true), (0, true), (1, true), (0, false), (1, false), (0, true), (1, true),
      (0, false), (1, true), (0, true), (1, false), (0, false), (1, false), (0, true),
      (1, false), (0, false), (1, true), (0, true), (1, true), (0, false), (1, false),
      (0, true), (1, false), (0, false), (1, true), (0, true), (1, false), (0, false),
      (1, false), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true)] ]

/-- Unfolding identity for `PresentedGroup.crSpacers`. -/
theorem crSpacers_def :
    crSpacers =
      [ [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true),
          (0, true), (1, true), (0, false), (1, false), (0, true)],
        [],
        [(0, false), (1, true)],
        [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true)],
        [],
        [(0, false), (1, true), (0, false), (0, false), (0, false), (1, true)],
        [],
        [],
        [(1, false), (1, false), (0, true), (1, false), (0, false), (1, true)],
        [(0, true), (1, true), (0, false), (1, false), (0, true), (1, true), (0, false)],
        [(1, true)],
        [(0, true), (1, false), (0, false), (1, false)],
        [(0, true), (1, true), (0, false), (1, true), (0, true), (1, true), (0, false)],
        [(1, false)],
        [(0, true), (1, false), (0, false), (1, true), (1, true), (0, true),
          (1, false), (0, false)],
        [],
        [(0, false)],
        [(1, false)],
        [(1, true)],
        [(0, true), (0, true)],
        [(1, true), (0, false)],
        [(1, false), (0, true), (1, false)],
        [(0, false), (1, false), (0, true), (1, true), (0, false), (0, false), (1, false)],
        [(0, false)],
        [(1, false)],
        [],
        [(1, true), (0, true), (1, true), (0, true), (0, true), (1, false), (0, false),
          (1, true), (0, true), (1, true), (0, false), (1, false), (0, true), (1, true),
          (0, false), (1, true), (0, true), (1, false), (0, false), (1, false), (0, true),
          (1, false), (0, false), (1, true), (0, true), (1, true), (0, false), (1, false),
          (0, true), (1, false), (0, false), (1, true), (0, true), (1, false), (0, false),
          (1, false), (0, true), (1, true), (1, true), (1, true), (1, true), (1, true)] ] := rfl

/-- The 26 cyclically reduced base words of the `CR` fourth-power proof word for $E_5(a, b)$. -/
def crBases : List (List (Fin 2 × Bool)) :=
  [ [(1, true), (0, false)],
    [(0, true), (1, false), (0, true), (1, false), (0, true)],
    [(0, false), (1, true), (0, false)],
    [(1, true), (0, false), (0, false)],
    [(0, true), (0, true), (1, false), (0, true)],
    [(0, false)],
    [(0, true), (1, true), (0, false), (1, false), (1, false)],
    [(1, true)],
    [(1, true), (0, true), (1, false), (0, false)],
    [(1, false)],
    [(1, true), (1, true), (0, true), (1, true), (0, false)],
    [(1, false), (0, true), (1, false), (0, false)],
    [(1, true)],
    [(1, false), (1, false), (0, true), (1, true), (0, false)],
    [(1, true)],
    [(1, false), (1, false), (0, true)],
    [(1, true)],
    [(0, false)],
    [(0, false)],
    [(0, true), (0, true), (1, false)],
    [(0, false), (1, true)],
    [(0, true), (1, false), (0, false), (1, true), (0, true)],
    [(0, true)],
    [(0, false), (0, false), (1, true)],
    [(0, true)],
    [(0, false), (1, false)] ]

/-- Unfolding identity for `PresentedGroup.crBases`. -/
theorem crBases_def :
    crBases =
      [ [(1, true), (0, false)],
        [(0, true), (1, false), (0, true), (1, false), (0, true)],
        [(0, false), (1, true), (0, false)],
        [(1, true), (0, false), (0, false)],
        [(0, true), (0, true), (1, false), (0, true)],
        [(0, false)],
        [(0, true), (1, true), (0, false), (1, false), (1, false)],
        [(1, true)],
        [(1, true), (0, true), (1, false), (0, false)],
        [(1, false)],
        [(1, true), (1, true), (0, true), (1, true), (0, false)],
        [(1, false), (0, true), (1, false), (0, false)],
        [(1, true)],
        [(1, false), (1, false), (0, true), (1, true), (0, false)],
        [(1, true)],
        [(1, false), (1, false), (0, true)],
        [(1, true)],
        [(0, false)],
        [(0, false)],
        [(0, true), (0, true), (1, false)],
        [(0, false), (1, true)],
        [(0, true), (1, false), (0, false), (1, true), (0, true)],
        [(0, true)],
        [(0, false), (0, false), (1, true)],
        [(0, true)],
        [(0, false), (1, false)] ] := rfl

/-- The 26 fourth-power relator words of the `CR` proof word (`b⁴` for each `b ∈ crBases`). -/
def crRelWords : List (List (Fin 2 × Bool)) :=
  crBases.map fun b ↦ (List.replicate 4 b).flatten

/-- Unfolding identity for `PresentedGroup.crRelWords`. -/
theorem crRelWords_def :
    crRelWords = crBases.map fun b ↦ (List.replicate 4 b).flatten := rfl

/-- The explicit parenthesized `CR` proof word for $E_5(a, b)$. -/
def crExplicitProofWord : ExplicitProofWord (Fin 2) where
  spacers := crSpacers
  rels := crRelWords
  length_spacers := by decide

/-- Spacer word list of `PresentedGroup.crExplicitProofWord`. -/
theorem crExplicitProofWord_spacers : crExplicitProofWord.spacers = crSpacers := rfl

/-- Relator word list of `PresentedGroup.crExplicitProofWord`. -/
theorem crExplicitProofWord_rels : crExplicitProofWord.rels = crRelWords := rfl

/-- Unfolding identity for `PresentedGroup.crExplicitProofWord`. -/
theorem crExplicitProofWord_def :
    crExplicitProofWord =
      { spacers := crSpacers
        rels := crRelWords
        length_spacers :=
          (congrArg List.length crExplicitProofWord_spacers).symm.trans
            (crExplicitProofWord.length_spacers.trans
              (congrArg (· + 1) (congrArg List.length crExplicitProofWord_rels))) } := by
  rfl

/-- Every spacer word in `PresentedGroup.crSpacers` is freely reduced. -/
theorem isReduced_crSpacers : ∀ v ∈ crSpacers, FreeGroup.IsReduced v := by
  intro v hv
  rw [FreeGroup.isReduced_iff_reduce_eq]
  have hall : crSpacers.all (fun w ↦ FreeGroup.reduce w == w) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall v hv)

private lemma flatten_crSpacers_reduce_eq_nil : FreeGroup.reduce crSpacers.flatten = [] := by
  decide

private lemma prod_map_mk_eq_mk_flatten {α : Type*} (vs : List (List (α × Bool))) :
    (vs.map FreeGroup.mk).prod = FreeGroup.mk vs.flatten := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [FreeGroup.mul_mk, ih]

/-- The excised product of `PresentedGroup.crSpacers` equals `1` in `FreeGroup (Fin 2)`. -/
theorem prod_crSpacers_eq_one : (crSpacers.map FreeGroup.mk).prod = 1 := by
  rw [prod_map_mk_eq_mk_flatten, ← FreeGroup.reduce.self, flatten_crSpacers_reduce_eq_nil,
    FreeGroup.one_eq_mk]

/-- Every base word in `PresentedGroup.crBases` has length between `1` and `5`. -/
theorem crBases_length_bounds : ∀ b ∈ crBases, 1 ≤ b.length ∧ b.length ≤ 5 := by
  decide

/-- Every base word in `PresentedGroup.crBases` is freely and cyclically reduced. -/
theorem isCyclicallyReduced_crBases : ∀ b ∈ crBases, FreeGroup.IsCyclicallyReduced b := by
  decide

/-- Every base word in `PresentedGroup.crBases` is primitive (not a proper power). -/
theorem isPrimitiveCycRed_crBases (b : List (Fin 2 × Bool)) (hb : b ∈ crBases) :
    FreeGroup.IsPrimitiveCycRed ⟨b, rfl, isCyclicallyReduced_crBases b hb⟩ := by
  have hdec : ∀ w ∈ crBases,
      0 < w.length ∧ ∀ d : Fin w.length, 0 < d.1 → d.1 ∣ w.length → w.rotate d.1 ≠ w := by
    decide
  obtain ⟨hpos, hrot⟩ := hdec b hb
  refine ⟨hpos, fun d hd0 hdlt hdvd ↦ hrot ⟨d, hdlt⟩ hd0 hdvd⟩

/-- Lyndon bracelet associated to each base word `b ∈ crBases`. -/
def crBaseLyndonBracelet (b : List (Fin 2 × Bool)) (hb : b ∈ crBases) :
    FreeGroup.LyndonBracelet (Fin 2) b.length :=
  ⟨Quotient.mk (FreeGroup.braceletSetoid (Fin 2) b.length)
      ⟨b, rfl, isCyclicallyReduced_crBases b hb⟩,
    (FreeGroup.isPrimitiveBracelet_mk _).mpr (isPrimitiveCycRed_crBases b hb)⟩

/-- Unfolding identity for `PresentedGroup.crBaseLyndonBracelet`. -/
theorem crBaseLyndonBracelet_def (b : List (Fin 2 × Bool)) (hb : b ∈ crBases) :
    crBaseLyndonBracelet b hb =
      ⟨Quotient.mk (FreeGroup.braceletSetoid (Fin 2) b.length)
          ⟨b, rfl, isCyclicallyReduced_crBases b hb⟩,
        (FreeGroup.isPrimitiveBracelet_mk _).mpr (isPrimitiveCycRed_crBases b hb)⟩ := rfl

/-- Count of length-1 base words in `crBases` is `10`. -/
theorem crBases_count_length_one : (crBases.filter (fun b ↦ b.length == 1)).length = 10 := by
  decide

/-- Count of length-2 base words in `crBases` is `3`. -/
theorem crBases_count_length_two : (crBases.filter (fun b ↦ b.length == 2)).length = 3 := by
  decide

/-- Count of length-3 base words in `crBases` is `5`. -/
theorem crBases_count_length_three : (crBases.filter (fun b ↦ b.length == 3)).length = 5 := by
  decide

/-- Count of length-4 base words in `crBases` is `3`. -/
theorem crBases_count_length_four : (crBases.filter (fun b ↦ b.length == 4)).length = 3 := by
  decide

/-- Count of length-5 base words in `crBases` is `5`. -/
theorem crBases_count_length_five : (crBases.filter (fun b ↦ b.length == 5)).length = 5 := by
  decide

/-- Every base-word length `k ∈ Finset.Icc 1 5` occurs in `PresentedGroup.crBases`. -/
theorem crBases_exists_of_mem_Icc :
    ∀ k ∈ Finset.Icc 1 5, ∃ b ∈ crBases, b.length = k := by
  decide

/-- The `ReducedProofWord` corresponding to the 26-relator `CR` proof word. -/
def crProofWord : ReducedProofWord (Fin 2) where
  spacers := crSpacers
  rels := crBases.map fun b ↦ (FreeGroup.mk b ^ 4, true)
  length_spacers := by decide
  isReduced_spacers := isReduced_crSpacers
  prod_spacers_eq_one := prod_crSpacers_eq_one

/-- Spacer word list of `PresentedGroup.crProofWord`. -/
theorem crProofWord_spacers : crProofWord.spacers = crSpacers := rfl

/-- Relator list of `PresentedGroup.crProofWord`. -/
theorem crProofWord_rels :
    crProofWord.rels = crBases.map fun b ↦ (FreeGroup.mk b ^ 4, true) := rfl

/-- Unfolding identity for `PresentedGroup.crProofWord`. -/
theorem crProofWord_def :
    crProofWord =
      { spacers := crSpacers
        rels := crBases.map fun b ↦ (FreeGroup.mk b ^ 4, true)
        length_spacers :=
          (congrArg List.length crProofWord_spacers).symm.trans
            (crProofWord.length_spacers.trans
              (congrArg (· + 1) (congrArg List.length crProofWord_rels)))
        isReduced_spacers := isReduced_crSpacers
        prod_spacers_eq_one := prod_crSpacers_eq_one } := by
  rfl

private def interleaveWords {α : Type*} :
    List (List (α × Bool)) → List (List (α × Bool)) → List (α × Bool)
  | v :: vs, r :: rs => v ++ r ++ interleaveWords vs rs
  | vs, [] => vs.flatten
  | [], _ :: _ => []

private lemma alternatingWordProd_eq_mk_interleave {α : Type*} :
    ∀ (vs rs : List (List (α × Bool))),
      alternatingWordProd vs rs = FreeGroup.mk (interleaveWords vs rs)
  | v :: vs, r :: rs => by
    simp only [alternatingWordProd_cons_cons, interleaveWords,
      alternatingWordProd_eq_mk_interleave vs rs, FreeGroup.mul_mk, List.append_assoc]
  | vs, [] => by
    rw [alternatingWordProd_nil_right]
    cases vs with
    | nil => rfl
    | cons v vs => exact prod_map_mk_eq_mk_flatten (v :: vs)
  | [], r :: rs => by
    rw [alternatingWordProd_nil_cons]
    rfl

private lemma alternatingProd_crBases :
    ∀ (vs bs : List (List (Fin 2 × Bool))),
      vs.length = bs.length + 1 →
      alternatingProd vs (bs.map fun b ↦ (FreeGroup.mk b ^ 4, true)) =
        alternatingWordProd vs (bs.map fun b ↦ (List.replicate 4 b).flatten)
  | vs, [], _ => by
    simp only [List.map_nil, alternatingProd_nil_right, alternatingWordProd_nil_right]
  | v :: vs, b :: bs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.map_cons, alternatingProd_cons_cons, List.map_cons, alternatingWordProd_cons_cons,
      alternatingProd_crBases vs bs hlen, FreeGroup.pow_mk]
    rfl
  | [], _ :: _, hlen => by simp at hlen

private lemma reduce_interleave_cr_eq_fifthEngelWord :
    FreeGroup.reduce (interleaveWords crSpacers crRelWords) =
      FreeGroup.fifthEngelWord.toWord := by
  decide

/-- `crExplicitProofWord` evaluates exactly to `FreeGroup.fifthEngelWord`. -/
theorem crExplicitProofWord_eval : crExplicitProofWord.eval = FreeGroup.fifthEngelWord := by
  rw [ExplicitProofWord.eval_def, crExplicitProofWord_spacers, crExplicitProofWord_rels,
    alternatingWordProd_eq_mk_interleave, ← FreeGroup.reduce.self,
    reduce_interleave_cr_eq_fifthEngelWord, FreeGroup.mk_toWord]

/-- `crProofWord` evaluates exactly to `FreeGroup.fifthEngelWord`. -/
theorem crProofWord_eval : crProofWord.eval = FreeGroup.fifthEngelWord := by
  rw [ReducedProofWord.eval_def, crProofWord_spacers, crProofWord_rels,
    alternatingProd_crBases crSpacers crBases crProofWord.length_spacers,
    ← crRelWords_def, ← crExplicitProofWord_rels, ← crExplicitProofWord_spacers,
    ← ExplicitProofWord.eval_def, crExplicitProofWord_eval]

/-- Excising all relators from `crExplicitProofWord` leaves the identity `1`. -/
theorem crExplicitProofWord_excise : crExplicitProofWord.excise = 1 :=
  prod_crSpacers_eq_one

/-- Excising all relators from `crProofWord` leaves the identity `1`. -/
theorem crProofWord_excise : crProofWord.excise = 1 :=
  crProofWord.excise_eq_one

/-- `crExplicitProofWord` has no foldable generator-inverse border
(`findFoldableBorder? = none`). -/
theorem crExplicitProofWord_findFoldableBorder :
    crExplicitProofWord.findFoldableBorder? = none := by
  decide

/-- `crExplicitProofWord` is in standardised reduced form (`IsStandardisedReducedForm`). -/
theorem crExplicitProofWord_isStandardisedReducedForm :
    crExplicitProofWord.IsStandardisedReducedForm := by
  refine ⟨isReduced_crSpacers, ?_, crExplicitProofWord_excise, fun i hi ↦ ?_⟩
  · intro r hr
    rw [crExplicitProofWord_rels, crRelWords_def, List.mem_map] at hr
    obtain ⟨b, hb, rfl⟩ := hr
    have hpos : 0 < b.length := (crBases_length_bounds b hb).1
    refine ⟨?_, (isCyclicallyReduced_crBases b hb).flatten_replicate 4⟩
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      List.length_nil] at hlen
    omega
  · rw [ExplicitProofWord.hasFoldableBorderAt_def] at hi
    obtain ⟨v₁, v₂, r, x, hv₁, hv₂, hr, hlast1, hhead2, hrel⟩ := hi
    have hlt : i < 26 := by
      have hi' := (List.getElem?_eq_some_iff.mp hr).1
      simpa [crExplicitProofWord_rels, crRelWords_def, crBases_def] using hi'
    have hcheck : ∀ j : Fin 26,
        ∀ u₁ ∈ crSpacers[j.1]?, ∀ u₂ ∈ crSpacers[j.1 + 1]?, ∀ r₀ ∈ crRelWords[j.1]?,
          ∀ y ∈ u₁.getLast?, u₂.head? = some (y.1, !y.2) →
            ¬ (r₀.head? = some (y.1, !y.2) ∨ r₀.getLast? = some y) := by
      decide
    exact hcheck ⟨i, hlt⟩ v₁ hv₁ v₂ hv₂ r hr x hlast1 hhead2 hrel

/-! ### Table 2 (`\label{tab1}`) CR Column Word Statistics -/

/-- Overall length of `crExplicitProofWord` including delimiter parentheses is `444`. -/
theorem crExplicitProofWord_totalLengthWithParens :
    crExplicitProofWord.totalLengthWithParens = 444 := by
  decide

/-- Number of fourth-power relators in `crExplicitProofWord` is `26`. -/
theorem crExplicitProofWord_rels_length : crExplicitProofWord.rels.length = 26 := by
  decide

/-- Sum of relator lengths in `crExplicitProofWord` is `272`. -/
theorem crExplicitProofWord_rels_length_sum :
    (crExplicitProofWord.rels.map List.length).sum = 272 := by
  decide

/-- Sum of the 26 base-word lengths is `68`. -/
theorem crBases_length_sum : (crBases.map List.length).sum = 68 := by
  decide

/-- Exact rational mean base-word length `68 / 26 = 34 / 13` for the `CR` proof word. -/
theorem crMeanBaseWordLength_eq :
    ((crBases.map List.length).sum : ℚ) / crExplicitProofWord.rels.length = 34 / 13 := by
  rw [crBases_length_sum, crExplicitProofWord_rels_length]
  norm_num

/-- Rational approximation of the `CR` mean base-word length `34 / 13` to `2.62` within
`1 / 200`. -/
theorem crMeanBaseWordLength_approx :
    |((crBases.map List.length).sum : ℚ) / crExplicitProofWord.rels.length - 262 / 100| <
      1 / 200 := by
  rw [crMeanBaseWordLength_eq]
  norm_num

/-- Sum of spacer lengths in `crExplicitProofWord` is `120` (`60` conjugating pairs). -/
theorem crExplicitProofWord_spacers_length_sum :
    (crExplicitProofWord.spacers.map List.length).sum = 120 := by
  decide

/-- Conjugating-pair count for `crExplicitProofWord` is `60` (`2 * 60 = 120` spacer symbols). -/
theorem crConjPairs_eq : (crExplicitProofWord.spacers.map List.length).sum = 2 * 60 := by
  rw [crExplicitProofWord_spacers_length_sum]

/-- Rational approximation of conjugating pairs per relator `60 / 26` to `2.31` within `1 / 200`. -/
theorem crPairsPerRelator_approx :
    |(((crExplicitProofWord.spacers.map List.length).sum / 2 : ℕ) : ℚ) /
      crExplicitProofWord.rels.length - 231 / 100| < 1 / 200 := by
  rw [crExplicitProofWord_spacers_length_sum, crExplicitProofWord_rels_length]
  norm_num

/-! ### Ex Post 13-Relator Presentation and Normal-Closure Membership -/

/-- The 13 distinct bracelet-representative base words occurring in `crBases`. -/
def cr13Bases : List (List (Fin 2 × Bool)) :=
  [ [(0, false)],
    [(0, false), (0, false), (0, false), (1, true)],
    [(0, false), (0, false), (1, false), (0, true), (1, true)],
    [(0, false), (0, false), (1, true)],
    [(0, false), (0, false), (1, true), (0, false), (1, true)],
    [(0, false), (1, false)],
    [(0, false), (1, false), (0, true), (1, false)],
    [(0, false), (1, false), (0, true), (1, true)],
    [(0, false), (1, false), (1, false), (0, true), (1, false)],
    [(0, false), (1, false), (1, false), (0, true), (1, true)],
    [(0, false), (1, true)],
    [(0, false), (1, true), (1, true)],
    [(1, false)] ]

/-- Unfolding identity for `PresentedGroup.cr13Bases`. -/
theorem cr13Bases_def :
    cr13Bases =
      [ [(0, false)],
        [(0, false), (0, false), (0, false), (1, true)],
        [(0, false), (0, false), (1, false), (0, true), (1, true)],
        [(0, false), (0, false), (1, true)],
        [(0, false), (0, false), (1, true), (0, false), (1, true)],
        [(0, false), (1, false)],
        [(0, false), (1, false), (0, true), (1, false)],
        [(0, false), (1, false), (0, true), (1, true)],
        [(0, false), (1, false), (1, false), (0, true), (1, false)],
        [(0, false), (1, false), (1, false), (0, true), (1, true)],
        [(0, false), (1, true)],
        [(0, false), (1, true), (1, true)],
        [(1, false)] ] := rfl

/-- The 13 fourth-power relators `{ (FreeGroup.mk b) ^ 4 | b ∈ cr13Bases }` in
`FreeGroup (Fin 2)`. -/
def cr13Relators : Set (FreeGroup (Fin 2)) :=
  {r : FreeGroup (Fin 2) | ∃ b ∈ cr13Bases, FreeGroup.mk b ^ 4 = r}

/-- Unfolding identity for `PresentedGroup.cr13Relators`. -/
theorem cr13Relators_def :
    cr13Relators = {r : FreeGroup (Fin 2) | ∃ b ∈ cr13Bases, FreeGroup.mk b ^ 4 = r} := rfl

/-- Membership characterization for `PresentedGroup.cr13Relators`. -/
@[simp, grind =] theorem mem_cr13Relators_iff {r : FreeGroup (Fin 2)} :
    r ∈ cr13Relators ↔ ∃ b ∈ cr13Bases, FreeGroup.mk b ^ 4 = r := Iff.rfl

/-- The 13 fourth-power relator expressions for the ex post presentation
`PresentedGroup.crPresentation`. -/
def cr13Transcribed : List (TauCeti.Relator (Fin 2)) :=
  [ .pow (.inv (.gen 0)) 4,
    .pow (.mul (.pow (.inv (.gen 0)) 3) (.gen 1)) 4,
    .pow (.mul (.pow (.inv (.gen 0)) 2) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.gen 1)))) 4,
    .pow (.mul (.pow (.inv (.gen 0)) 2) (.gen 1)) 4,
    .pow (.mul (.pow (.inv (.gen 0)) 2) (.mul (.gen 1) (.mul (.inv (.gen 0)) (.gen 1)))) 4,
    .pow (.mul (.inv (.gen 0)) (.inv (.gen 1))) 4,
    .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.inv (.gen 1))))) 4,
    .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.gen 1)))) 4,
    .pow (.mul (.inv (.gen 0)) (.mul (.pow (.inv (.gen 1)) 2) (.mul (.gen 0) (.inv (.gen 1))))) 4,
    .pow (.mul (.inv (.gen 0)) (.mul (.pow (.inv (.gen 1)) 2) (.mul (.gen 0) (.gen 1)))) 4,
    .pow (.mul (.inv (.gen 0)) (.gen 1)) 4,
    .pow (.mul (.inv (.gen 0)) (.pow (.gen 1) 2)) 4,
    .pow (.inv (.gen 1)) 4 ]

/-- Unfolding identity for `PresentedGroup.cr13Transcribed`. -/
theorem cr13Transcribed_def :
    cr13Transcribed =
      [ .pow (.inv (.gen 0)) 4,
        .pow (.mul (.pow (.inv (.gen 0)) 3) (.gen 1)) 4,
        .pow (.mul (.pow (.inv (.gen 0)) 2) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.gen 1)))) 4,
        .pow (.mul (.pow (.inv (.gen 0)) 2) (.gen 1)) 4,
        .pow (.mul (.pow (.inv (.gen 0)) 2) (.mul (.gen 1) (.mul (.inv (.gen 0)) (.gen 1)))) 4,
        .pow (.mul (.inv (.gen 0)) (.inv (.gen 1))) 4,
        .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.inv (.gen 1))))) 4,
        .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.gen 1)))) 4,
        .pow (.mul (.inv (.gen 0))
          (.mul (.pow (.inv (.gen 1)) 2) (.mul (.gen 0) (.inv (.gen 1))))) 4,
        .pow (.mul (.inv (.gen 0))
          (.mul (.pow (.inv (.gen 1)) 2) (.mul (.gen 0) (.gen 1)))) 4,
        .pow (.mul (.inv (.gen 0)) (.gen 1)) 4,
        .pow (.mul (.inv (.gen 0)) (.pow (.gen 1) 2)) 4,
        .pow (.inv (.gen 1)) 4 ] := rfl

/-- Auditable `TauCeti.GroupPresentation` for the 13 distinct fourth-power relators of the `CR`
proof word (`generatorCount := 2`, `expectedRelatorCount := 13`, with `0 ↦ a` and `1 ↦ b`). -/
def crPresentation : TauCeti.GroupPresentation where
  generatorCount := 2
  expectedRelatorCount := 13
  transcribed := cr13Transcribed

/-- Unfolding identity for `PresentedGroup.crPresentation`. -/
theorem crPresentation_def :
    crPresentation =
      { generatorCount := 2
        expectedRelatorCount := 13
        transcribed := cr13Transcribed } := rfl

/-- Every base word in `PresentedGroup.cr13Bases` is freely and cyclically reduced. -/
theorem isCyclicallyReduced_cr13Bases :
    ∀ b ∈ cr13Bases, FreeGroup.IsCyclicallyReduced b := by
  decide

private lemma crPresentation_relators_body :
    (TauCeti.GroupPresentation.mk 2 13 cr13Transcribed).relators =
      cr13Bases.map fun b ↦ (List.replicate 4 b).flatten := by
  simp only [TauCeti.GroupPresentation.relators_def, cr13Transcribed_def, cr13Bases_def,
    List.map_cons, List.map_nil, TauCeti.Relator.toWord_pow, TauCeti.Relator.toWord_mul,
    TauCeti.Relator.toWord_inv, TauCeti.Relator.toWord_gen, FreeGroup.invRev]
  decide

/-- `crPresentation` passes its metadata relator-count check (`13`). -/
theorem crPresentation_matchesMetadata : crPresentation.matchesMetadata := by
  rw [TauCeti.GroupPresentation.matchesMetadata_iff, crPresentation_def, cr13Transcribed_def]
  rfl

/-- Every compiled relator word of `crPresentation` is cyclically reduced. -/
theorem crPresentation_relatorsCyclicallyReduced : crPresentation.relatorsCyclicallyReduced := by
  dsimp only [crPresentation]
  rw [TauCeti.GroupPresentation.relatorsCyclicallyReduced_iff, crPresentation_relators_body]
  intro w hw
  rw [List.mem_map] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  exact (isCyclicallyReduced_cr13Bases b hb).flatten_replicate 4

/-- The relator set of `crPresentation` coincides with `cr13Relators`. -/
theorem crPresentation_relatorSet : crPresentation.relatorSet = cr13Relators := by
  dsimp only [crPresentation]
  change (TauCeti.GroupPresentation.mk 2 13 cr13Transcribed).relatorSet = cr13Relators
  ext r
  rw [TauCeti.GroupPresentation.mem_relatorSet_iff, mem_cr13Relators_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hmem : t.toWord ∈ (TauCeti.GroupPresentation.mk 2 13 cr13Transcribed).relators :=
      (TauCeti.GroupPresentation.mem_relators_iff _ _).mpr ⟨t, ht, rfl⟩
    rw [crPresentation_relators_body, List.mem_map] at hmem
    obtain ⟨b, hb, hbw⟩ := hmem
    exact ⟨b, hb, by rw [← TauCeti.Relator.toWord_toFreeGroup t, ← hbw, FreeGroup.pow_mk]⟩
  · rintro ⟨b, hb, rfl⟩
    have hmem : (List.replicate 4 b).flatten ∈
        (TauCeti.GroupPresentation.mk 2 13 cr13Transcribed).relators := by
      rw [crPresentation_relators_body, List.mem_map]
      exact ⟨b, hb, rfl⟩
    obtain ⟨t, ht, htw⟩ := (TauCeti.GroupPresentation.mem_relators_iff _ _).mp hmem
    exact ⟨t, ht, by rw [← TauCeti.Relator.toWord_toFreeGroup t, htw, FreeGroup.pow_mk]⟩

private lemma cr13Bases_length_pos : ∀ b ∈ cr13Bases, 0 < b.length := by
  decide

private lemma cr13Bases_pairwise_not_bracelet :
    ∀ i j : Fin 13, i ≠ j →
      cr13Bases[i.1].length ≠ cr13Bases[j.1].length ∨
        ∀ k : Fin (cr13Bases[i.1].length + 1),
          cr13Bases[j.1] ≠ cr13Bases[i.1].rotate k.1 ∧
          cr13Bases[j.1] ≠ (FreeGroup.invRev cr13Bases[i.1]).rotate k.1 := by
  decide

private lemma eq_of_sigma_bracelet_eq {m₁ m₂ : ℕ}
    {u : FreeGroup.CycRedWord (Fin 2) m₁} {v : FreeGroup.CycRedWord (Fin 2) m₂}
    (h : (⟨m₁, Quotient.mk (FreeGroup.braceletSetoid (Fin 2) m₁) u⟩ :
        Σ m, FreeGroup.ReducedBracelet (Fin 2) m) =
      ⟨m₂, Quotient.mk (FreeGroup.braceletSetoid (Fin 2) m₂) v⟩) :
    m₁ = m₂ ∧ ∃ k : ℕ, v.val = u.val.rotate k ∨ v.val = (FreeGroup.invRev u.val).rotate k := by
  have hm : m₁ = m₂ := congrArg Sigma.fst h
  subst hm
  refine ⟨rfl, ?_⟩
  exact Quotient.exact (eq_of_heq (Sigma.ext_iff.mp h).2)

/-- The 13 base words in `cr13Bases` map injectively into
`Σ m, FreeGroup.ReducedBracelet (Fin 2) m`, representing 13 distinct bracelets across lengths. -/
theorem cr13Bases_bracelet_injective :
    Function.Injective fun i : Fin 13 ↦
      (⟨cr13Bases[i.1].length,
        Quotient.mk (FreeGroup.braceletSetoid (Fin 2) cr13Bases[i.1].length)
          ⟨cr13Bases[i.1], rfl, isCyclicallyReduced_cr13Bases _ (List.getElem_mem _)⟩⟩ :
        Σ m : ℕ, FreeGroup.ReducedBracelet (Fin 2) m) := by
  intro i j hij
  by_contra hne
  obtain ⟨hlen, k, hk⟩ := eq_of_sigma_bracelet_eq hij
  rcases cr13Bases_pairwise_not_bracelet i j hne with hlen_ne | hrot
  · exact hlen_ne hlen
  · have hpos : 0 < cr13Bases[i.1].length := cr13Bases_length_pos _ (List.getElem_mem _)
    have hk_lt : k % cr13Bases[i.1].length < cr13Bases[i.1].length + 1 :=
      Nat.lt_succ_of_lt (Nat.mod_lt k hpos)
    have hnot := hrot ⟨k % cr13Bases[i.1].length, hk_lt⟩
    dsimp only at hk
    rcases hk with hk | hk
    · rw [← List.rotate_mod] at hk
      exact hnot.1 hk
    · rw [← List.rotate_mod, FreeGroup.invRev_length] at hk
      exact hnot.2 hk

/-- The 13 base words in `cr13Bases` yield `13` distinct `FreeGroup.ReducedBracelet` classes. -/
theorem cr13Bases_distinct_reducedBracelet :
    ((Finset.univ : Finset (Fin 13)).image fun i ↦
      (⟨cr13Bases[i.1].length,
        Quotient.mk (FreeGroup.braceletSetoid (Fin 2) cr13Bases[i.1].length)
          ⟨cr13Bases[i.1], rfl, isCyclicallyReduced_cr13Bases _ (List.getElem_mem _)⟩⟩ :
        Σ m : ℕ, FreeGroup.ReducedBracelet (Fin 2) m)).card = 13 := by
  rw [Finset.card_image_of_injective _ cr13Bases_bracelet_injective, Finset.card_fin]

private def crBaseWitnesses : List (ℕ × Bool × ℕ) :=
  [ (10, false, 1), (4, true, 4), (3, false, 1), (3, false, 2), (1, true, 2),
    (0, false, 0), (9, false, 3), (12, true, 0), (7, true, 2), (12, false, 0),
    (8, true, 2), (6, false, 1), (12, true, 0), (9, false, 1), (12, true, 0),
    (11, true, 0), (12, true, 0), (0, false, 0), (0, false, 0), (3, true, 1),
    (10, false, 0), (2, true, 4), (0, true, 0), (3, false, 0), (0, true, 0),
    (5, false, 0) ]

private def applyBraceletWitness (w : ℕ × Bool × ℕ) : List (Fin 2 × Bool) :=
  match cr13Bases[w.1]? with
  | some b₀ => (if w.2.1 then FreeGroup.invRev b₀ else b₀).rotate w.2.2
  | none => []

private lemma crBases_eq_map_witnesses :
    crBases = crBaseWitnesses.map applyBraceletWitness := by
  decide

private lemma crBaseWitnesses_idx_lt : ∀ w ∈ crBaseWitnesses, w.1 < 13 := by
  decide

/-- Every base word `b ∈ crBases` is a cyclic rotation of `b₀` or `invRev b₀` for some
`b₀ ∈ cr13Bases` (hence `BraceletRel`-equivalent to `b₀`). -/
theorem crBases_bracelet_cr13Bases :
    ∀ b ∈ crBases, ∃ b₀ ∈ cr13Bases,
      ∃ k : ℕ, b = b₀.rotate k ∨ b = (FreeGroup.invRev b₀).rotate k := by
  intro b hb
  rw [crBases_eq_map_witnesses, List.mem_map] at hb
  obtain ⟨w, hw, rfl⟩ := hb
  have hlt : w.1 < cr13Bases.length := by
    simpa [cr13Bases_def] using crBaseWitnesses_idx_lt w hw
  refine ⟨cr13Bases[w.1], List.getElem_mem hlt, w.2.2, ?_⟩
  simp only [applyBraceletWitness, List.getElem?_eq_getElem hlt]
  cases w.2.1
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every base word `b ∈ crBases` is `FreeGroup.BraceletRel`-equivalent to some `b₀ ∈ cr13Bases`. -/
theorem crBases_braceletRel_cr13Bases (b : List (Fin 2 × Bool)) (hb : b ∈ crBases) :
    ∃ b₀ ∈ cr13Bases, ∃ (hlen : b₀.length = b.length)
      (hb₀ : FreeGroup.IsCyclicallyReduced b₀),
      FreeGroup.BraceletRel ⟨b₀, hlen, hb₀⟩ ⟨b, rfl, isCyclicallyReduced_crBases b hb⟩ := by
  obtain ⟨b₀, hb₀, k, hk⟩ := crBases_bracelet_cr13Bases b hb
  have hlen : b₀.length = b.length := by
    rcases hk with rfl | rfl <;> simp
  exact ⟨b₀, hb₀, hlen, isCyclicallyReduced_cr13Bases b₀ hb₀, k, hk⟩

/-- Converse bracelet inclusion: every base word `b₀ ∈ cr13Bases` has a representative `b ∈ crBases`
with `b = b₀.rotate k` or `b = (FreeGroup.invRev b₀).rotate k` for some `k`. -/
theorem cr13Bases_bracelet_crBases :
    ∀ b₀ ∈ cr13Bases, ∃ b ∈ crBases,
      ∃ k : ℕ, b = b₀.rotate k ∨ b = (FreeGroup.invRev b₀).rotate k := by
  have hdec : ∀ b₀ ∈ cr13Bases, ∃ b ∈ crBases,
      ∃ k : Fin (b₀.length + 1),
        b = b₀.rotate k.1 ∨ b = (FreeGroup.invRev b₀).rotate k.1 := by
    decide
  intro b₀ hb₀
  obtain ⟨b, hb, k, hk⟩ := hdec b₀ hb₀
  exact ⟨b, hb, k.1, hk⟩

/-- Every base word `b₀ ∈ cr13Bases` is `FreeGroup.BraceletRel`-equivalent to some `b ∈ crBases`. -/
theorem cr13Bases_braceletRel_crBases (b₀ : List (Fin 2 × Bool)) (hb₀ : b₀ ∈ cr13Bases) :
    ∃ b ∈ crBases, ∃ (hlen : b.length = b₀.length)
      (hb : FreeGroup.IsCyclicallyReduced b),
      FreeGroup.BraceletRel ⟨b, hlen, hb⟩ ⟨b₀, rfl, isCyclicallyReduced_cr13Bases b₀ hb₀⟩ := by
  obtain ⟨b, hb, k, hk⟩ := cr13Bases_bracelet_crBases b₀ hb₀
  have hlen : b.length = b₀.length := by
    rcases hk with rfl | rfl <;> simp
  have hrel : FreeGroup.BraceletRel ⟨b₀, hlen.symm, isCyclicallyReduced_cr13Bases b₀ hb₀⟩
      ⟨b, rfl, isCyclicallyReduced_crBases b hb⟩ := ⟨k, hk⟩
  exact ⟨b, hb, hlen, isCyclicallyReduced_crBases b hb,
    (FreeGroup.braceletRel_equivalence (Fin 2) b₀.length).symm hrel⟩

private lemma sigma_bracelet_eq_of_braceletRel {m₁ m₂ : ℕ}
    {u v : List (Fin 2 × Bool)}
    (hu : FreeGroup.IsCyclicallyReduced u) (hv : FreeGroup.IsCyclicallyReduced v)
    (h1 : u.length = m₁) (h2 : v.length = m₂) (hm : m₁ = m₂)
    (hrel : FreeGroup.BraceletRel ⟨u, h1.trans hm, hu⟩ ⟨v, h2, hv⟩) :
    (⟨m₁, Quotient.mk (FreeGroup.braceletSetoid (Fin 2) m₁) ⟨u, h1, hu⟩⟩ :
      Σ m : ℕ, FreeGroup.ReducedBracelet (Fin 2) m) =
      ⟨m₂, Quotient.mk (FreeGroup.braceletSetoid (Fin 2) m₂) ⟨v, h2, hv⟩⟩ := by
  subst hm
  congr 1
  exact Quotient.sound hrel

/-- The 26 base words in `crBases` span `13` distinct `FreeGroup.ReducedBracelet` classes. -/
theorem crBases_distinct_reducedBracelet :
    (crBases.toFinset.attach.image fun b ↦
      (⟨b.1.length,
        Quotient.mk (FreeGroup.braceletSetoid (Fin 2) b.1.length)
          ⟨b.1, rfl, isCyclicallyReduced_crBases b.1 (List.mem_toFinset.mp b.2)⟩⟩ :
        Σ m : ℕ, FreeGroup.ReducedBracelet (Fin 2) m)).card = 13 := by
  have himg :
      (crBases.toFinset.attach.image fun b ↦
        (⟨b.1.length,
          Quotient.mk (FreeGroup.braceletSetoid (Fin 2) b.1.length)
            ⟨b.1, rfl, isCyclicallyReduced_crBases b.1 (List.mem_toFinset.mp b.2)⟩⟩ :
          Σ m : ℕ, FreeGroup.ReducedBracelet (Fin 2) m)) =
        ((Finset.univ : Finset (Fin 13)).image fun i ↦
          (⟨cr13Bases[i.1].length,
            Quotient.mk (FreeGroup.braceletSetoid (Fin 2) cr13Bases[i.1].length)
              ⟨cr13Bases[i.1], rfl, isCyclicallyReduced_cr13Bases _ (List.getElem_mem _)⟩⟩ :
            Σ m : ℕ, FreeGroup.ReducedBracelet (Fin 2) m)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      List.mem_toFinset, Finset.mem_univ]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨b₀, hb₀, hlen, hb₀_cr, hrel⟩ := crBases_braceletRel_cr13Bases b hb
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb₀
      have hidx13 : idx < 13 := by simpa [cr13Bases_def] using hidx
      refine ⟨⟨idx, hidx13⟩, ?_⟩
      exact sigma_bracelet_eq_of_braceletRel hb₀_cr (isCyclicallyReduced_crBases b hb)
        rfl rfl hlen hrel
    · rintro ⟨i, rfl⟩
      have hi_mem : cr13Bases[i.1] ∈ cr13Bases := List.getElem_mem _
      obtain ⟨b, hb, hlen, hb_cr, hrel⟩ := cr13Bases_braceletRel_crBases _ hi_mem
      refine ⟨b, hb, ?_⟩
      exact sigma_bracelet_eq_of_braceletRel hb_cr
        (isCyclicallyReduced_cr13Bases _ hi_mem) rfl rfl hlen hrel
  rw [himg, cr13Bases_distinct_reducedBracelet]

/-- Every relator in `crProofWord.rels` belongs to `Subgroup.normalClosure cr13Relators`. -/
theorem crProofWord_rels_mem_normalClosure_cr13 :
    crProofWord.Valid (Subgroup.normalClosure cr13Relators : Set (FreeGroup (Fin 2))) := by
  intro rs hrs
  rw [crProofWord_rels, List.mem_map] at hrs
  obtain ⟨b, hb, rfl⟩ := hrs
  obtain ⟨b₀, hb₀, k, hk⟩ := crBases_bracelet_cr13Bases b hb
  exact FreeGroup.pow_mk_mem_normalClosure_of_bracelet (R := cr13Relators)
    ((mem_cr13Relators_iff).mpr ⟨b₀, hb₀, rfl⟩) ⟨k, hk⟩

/-- The fourth powers of all base words in `crBases` generate the exact same normal subgroup of
`FreeGroup (Fin 2)` as `cr13Relators`. -/
theorem normalClosure_crBases_eq_cr13Relators :
    Subgroup.normalClosure {r : FreeGroup (Fin 2) | ∃ b ∈ crBases, FreeGroup.mk b ^ 4 = r} =
      Subgroup.normalClosure cr13Relators := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro r ⟨b, hb, rfl⟩
    obtain ⟨b₀, hb₀, k, hk⟩ := crBases_bracelet_cr13Bases b hb
    exact FreeGroup.pow_mk_mem_normalClosure_of_bracelet (R := cr13Relators)
      (mem_cr13Relators_iff.mpr ⟨b₀, hb₀, rfl⟩) ⟨k, hk⟩
  · intro r hr
    obtain ⟨b₀, hb₀, rfl⟩ := mem_cr13Relators_iff.mp hr
    obtain ⟨b, hb, _, _, k, hk⟩ := cr13Bases_braceletRel_crBases b₀ hb₀
    exact FreeGroup.pow_mk_mem_normalClosure_of_bracelet
      (R := {r : FreeGroup (Fin 2) | ∃ b ∈ crBases, FreeGroup.mk b ^ 4 = r})
      ⟨b, hb, rfl⟩ ⟨k, hk⟩

/-- The relators appearing in `crProofWord` generate the exact same normal subgroup of
`FreeGroup (Fin 2)` as `cr13Relators`. -/
theorem normalClosure_crProofWord_rels_eq_cr13Relators :
    Subgroup.normalClosure {r : FreeGroup (Fin 2) | ∃ s : Bool, (r, s) ∈ crProofWord.rels} =
      Subgroup.normalClosure cr13Relators := by
  have hset : {r : FreeGroup (Fin 2) | ∃ s : Bool, (r, s) ∈ crProofWord.rels} =
      {r : FreeGroup (Fin 2) | ∃ b ∈ crBases, FreeGroup.mk b ^ 4 = r} := by
    ext r
    simp only [Set.mem_ofPred_eq, crProofWord_rels, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨s, b, hb, h1, _⟩
      exact ⟨b, hb, h1⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨true, b, hb, rfl, rfl⟩
  rw [hset, normalClosure_crBases_eq_cr13Relators]

/-- `FreeGroup.fifthEngelWord` lies in the normal closure of the 13 `cr13Relators`. -/
theorem fifthEngelWord_mem_normalClosure_cr13 :
    FreeGroup.fifthEngelWord ∈ Subgroup.normalClosure cr13Relators := by
  rw [← crProofWord_eval]
  have h := crProofWord.eval_mem_normalClosure crProofWord_rels_mem_normalClosure_cr13
  rwa [Subgroup.normalClosure_idempotent] at h

/-- `FreeGroup.fifthEngelWord` is trivial in `PresentedGroup cr13Relators`. -/
theorem mk_cr13Relators_fifthEngelWord :
    PresentedGroup.mk cr13Relators FreeGroup.fifthEngelWord = 1 :=
  PresentedGroup.mk_eq_one_iff.mpr fifthEngelWord_mem_normalClosure_cr13

end PresentedGroup

/-! ### Unconditional 5-Engel Theorems -/

namespace FreeGroup

open _root_.FreeGroup

/-- Unconditional fourth-power representation: `FreeGroup.fifthEngelWord` lies in the subgroup of
`FreeGroup (Fin 2)` generated by fourth powers `{w ^ 4 | w : FreeGroup (Fin 2)}`. -/
theorem fifthEngelWord_mem_closure_fourthPowers :
    fifthEngelWord ∈ Subgroup.closure {w ^ 4 | w : FreeGroup (Fin 2)} := by
  have hnorm : (Subgroup.closure {w ^ 4 | w : FreeGroup (Fin 2)}).Normal := ⟨fun n hn g ↦ by
    induction hn using Subgroup.closure_induction with
    | mem _ hx =>
      rcases hx with ⟨w, rfl⟩
      rw [← MulAut.conj_apply, map_pow, MulAut.conj_apply]
      exact Subgroup.subset_closure ⟨g * w * g⁻¹, rfl⟩
    | one => simp
    | mul a b _ _ ha hb =>
      have hmul : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [hmul]
      exact Subgroup.mul_mem _ ha hb
    | inv a _ ha =>
      have hinv : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [hinv]
      exact Subgroup.inv_mem _ ha⟩
  have hle : Subgroup.normalClosure PresentedGroup.cr13Relators ≤
      Subgroup.closure {w ^ 4 | w : FreeGroup (Fin 2)} := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro r ⟨b, _, rfl⟩
    exact Subgroup.subset_closure ⟨mk b, rfl⟩
  exact hle PresentedGroup.fifthEngelWord_mem_normalClosure_cr13

end FreeGroup

namespace Group

open _root_.Group

/-- In any group `G` and for any `x, y : G`, `Group.engelWord 5 x y` is a product of fourth
powers in `G`. -/
theorem engelWord_five_mem_closure_fourthPowers_uncond {G : Type*} [Group G] (x y : G) :
    engelWord 5 x y ∈ Subgroup.closure {g ^ 4 | g : G} :=
  engelWord_five_mem_closure_fourthPowers FreeGroup.fifthEngelWord_mem_closure_fourthPowers x y

/-- Every group `G` of exponent dividing `4` unconditionally satisfies the 5-Engel identity. -/
theorem isNEngel_five_of_hasExponentDividing_four {G : Type*} [Group G]
    (hG : HasExponentDividing G 4) : IsNEngel G 5 :=
  isNEngel_five_of_fifthEngelWord_mem_closure_fourthPowers
    FreeGroup.fifthEngelWord_mem_closure_fourthPowers hG

end Group

namespace FreeBurnsideGroup

open _root_.FreeBurnsideGroup

/-- Every free Burnside group $B(m, 4)$ of any rank `m` unconditionally satisfies the 5-Engel
identity. -/
theorem isNEngel_five (m : ℕ) : Group.IsNEngel (FreeBurnsideGroup m 4) 5 :=
  isNEngel_five_of_fifthEngelWord_mem_closure_fourthPowers
    FreeGroup.fifthEngelWord_mem_closure_fourthPowers m

end FreeBurnsideGroup

end Papers.arxiv_2401_13859
