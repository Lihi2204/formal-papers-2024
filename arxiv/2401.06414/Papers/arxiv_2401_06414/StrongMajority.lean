module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hoefnagel, Pierre-Alain Jacqmin, "A
   note on the atomicity of arithmeticity", arXiv:2401.06414, https://arxiv.org/abs/2401.06414v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.MatrixProperty.Taxonomy
public import PaperLib.CategoryTheory.RegularCategory.MatrixProperty.Varieties
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Tactic.FinCases

/-!
# Strong Majority Properties and Finitely Complete Matrix Division

This module formalizes Section 2 of Michael Hoefnagel and Pierre-Alain Jacqmin, *"A note on the
atomicity of arithmeticity"* (`arXiv:2401.06414`), introducing the strong majority property $(M_n)$
for $n \ge 3$ and its encoding matrix $\mathsf{M}_n \in \mathrm{matr}(n, \binom{n}{2},
\binom{n-1}{2} + 1)$, proving that $(M_n)$ coincides with strict $\mathsf{M}_n$-closedness in
every finitely complete category, establishing the strict chain
$\cdots \Rightarrow_{\mathrm{lex}} \mathsf{M}_{n+1} \Rightarrow_{\mathrm{lex}} \mathsf{M}_n
\Rightarrow_{\mathrm{lex}} \cdots \Rightarrow_{\mathrm{lex}} \mathsf{M}_3 = \mathsf{Maj}$ of
non-degenerate matrix properties, recalling the two-row trichotomy and the two-row anti-triviality
characterization of $\mathsf{M} \not\Rightarrow_{\mathrm{lex}} \mathsf{Mal}$, and proving the
finitely complete dichotomy between $\mathsf{M} \Rightarrow_{\mathrm{lex}} \mathsf{Mal}$ and
$\mathsf{M}_n \Rightarrow_{\mathrm{lex}} \mathsf{M}$.

## Main declarations

- `Papers.arxiv_2401_06414.HasStrongMajorityProperty`: property $(M_n)$ on a finitely complete
  category, together with `hasStrongMajorityProperty_iff_lt`.
- `Papers.arxiv_2401_06414.strongMajorityMatrix`: the $n \times (\binom{n}{2} + 1)$ matrix
  $\mathsf{M}_n$ over $\binom{n-1}{2} + 1$ variables, with concrete identifications at $n = 3$
  (`strongMajorityMatrix_three_eq_majority`) and $n = 4$ (`strongMajorityMatrix_four_left`,
  `strongMajorityMatrix_four_right`).
- `Papers.arxiv_2401_06414.hasStrongMajorityProperty_iff_holdsIn`: equivalence between $(M_n)$ and
  `(strongMajorityMatrix n).HoldsIn C` for $n \ge 3$.
- `Papers.arxiv_2401_06414.not_isDegenerate_strongMajorityMatrix`,
  `Papers.arxiv_2401_06414.strongMajorityMatrix_succ_impliesLex`,
  `Papers.arxiv_2401_06414.not_strongMajorityMatrix_impliesLex_succ`,
  `Papers.arxiv_2401_06414.strongMajorityMatrix_strict_chain`: non-degeneracy and strict
  $\mathrm{lex}$-implication chain of $(\mathsf{M}_n)_{n \ge 3}$.
- `Papers.arxiv_2401_06414.twoRow_trichotomy_mclex`: classification of two-row matrix classes.
- `Papers.arxiv_2401_06414.not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial`: two-row
  anti-triviality criterion for $\mathsf{M} \not\Rightarrow_{\mathrm{lex}} \mathsf{Mal}$.
- `Papers.arxiv_2401_06414.mal_or_strongMajority_impliesLex`: exclusive dichotomy between
  $\mathsf{M} \Rightarrow_{\mathrm{lex}} \mathsf{Mal}$ and $\mathsf{M}_n \Rightarrow_{\mathrm{lex}}
  \mathsf{M}$ for $n$-row matrices ($n \ge 3$).

## Source correspondence

Formalizes Section 2 (`\section{A strong majority property}`) of
`main.tex` (`arXiv:2401.06414`):
- Property $(M_n)$ & $\mathsf{M}_n$ (`main.tex:149-164`) ↔ `HasStrongMajorityProperty`,
  `hasStrongMajorityProperty_iff_lt`, `strongMajorityMatrix`,
  `strongMajorityMatrix_three_eq_majority`, `strongMajorityMatrix_four_left`,
  `strongMajorityMatrix_four_right`
- Proposition 2.1 (`\label{proposition: Mn}`, `main.tex:166-179`) ↔
  `hasStrongMajorityProperty_iff_holdsIn`
- Proposition 2.2 (`\label{proposition: strict implications lex context}`, `main.tex:183-195`) ↔
  `not_isAntiTrivial_strongMajorityMatrix`, `not_isTrivial_strongMajorityMatrix`,
  `not_isDegenerate_strongMajorityMatrix`, `strongMajorityMatrix_succ_impliesLex`,
  `not_strongMajorityMatrix_impliesLex_succ`, `strongMajorityMatrix_strict_chain`
- Proposition 2.3 (`\label{proposition: non-trivial two row matrix is Mal'tsev}`,
  `main.tex:199-201`) ↔ `twoRow_trichotomy_mclex`
- Proposition 2.4 (`\label{proposition: M implies Mal}`, `main.tex:203-205`) ↔
  `not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial`
- Proposition 2.5 (`\label{proposition: mal-maj lex division}`, `main.tex:209-219`) ↔
  `mal_or_strongMajority_impliesLex`

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language
open PaperLib PaperLib.CategoryTheory PaperLib.FirstOrder.Language
open PaperLib.FirstOrder.Language.Variety

namespace Papers.arxiv_2401_06414

universe u v

/-! ### Property `(M_n)` and two-fold projection symmetry -/

/-- A finitely complete category `C` satisfies the strong majority property `(M_n)` if for every
internal `n`-ary relation `r : R ⟶ ∏ᶜ X` (`[Mono r]`) and morphism `y : S ⟶ ∏ᶜ X`, having
`y ≫ piTwo X i j` factor through `r ≫ piTwo X i j` for all `i, j : Fin n` implies that `y`
factors through `r`. -/
def HasStrongMajorityProperty (n : ℕ) (C : Type u) [Category.{v} C] [HasFiniteLimits C] : Prop :=
  ∀ ⦃X : Fin n → C⦄ ⦃R : C⦄ (r : R ⟶ ∏ᶜ X) [Mono r] ⦃S : C⦄ (y : S ⟶ ∏ᶜ X),
    (∀ i j : Fin n, FactorsThrough (y ≫ piTwo X i j) (r ≫ piTwo X i j)) → FactorsThrough y r

/-- Definitional unfolding of `HasStrongMajorityProperty`. -/
theorem hasStrongMajorityProperty_def (n : ℕ) (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    HasStrongMajorityProperty n C =
      ∀ ⦃X : Fin n → C⦄ ⦃R : C⦄ (r : R ⟶ ∏ᶜ X) [Mono r] ⦃S : C⦄ (y : S ⟶ ∏ᶜ X),
        (∀ i j : Fin n, FactorsThrough (y ≫ piTwo X i j) (r ≫ piTwo X i j)) →
          FactorsThrough y r := rfl

private theorem exists_other_fin {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∃ j : Fin n, j ≠ i := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  rcases eq_or_ne i f0 with rfl | hi0
  · exact ⟨f1, fun h ↦ by simp [f0, f1, Fin.ext_iff] at h⟩
  · exact ⟨f0, Ne.symm hi0⟩

/-- In `HasStrongMajorityProperty n C` (`2 ≤ n`), it suffices to check two-fold projections for
strictly ordered pairs `i < j`. -/
theorem hasStrongMajorityProperty_iff_lt (n : ℕ) (hn : 2 ≤ n) (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] :
    HasStrongMajorityProperty n C ↔
      ∀ ⦃X : Fin n → C⦄ ⦃R : C⦄ (r : R ⟶ ∏ᶜ X) [Mono r] ⦃S : C⦄ (y : S ⟶ ∏ᶜ X),
        (∀ i j : Fin n, i < j → FactorsThrough (y ≫ piTwo X i j) (r ≫ piTwo X i j)) →
          FactorsThrough y r := by
  refine ⟨fun h X R r _ S y hij ↦ h r y fun i j ↦ ?_,
    fun h X R r _ S y hij ↦ h r y fun i j _ ↦ hij i j⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hij i j hlt
  · obtain ⟨k, hk⟩ := exists_other_fin hn i
    rcases lt_or_gt_of_ne hk with hki | hik
    · exact factorsThrough_piTwo_diag (factorsThrough_piTwo_symm (hij k i hki))
    · exact factorsThrough_piTwo_diag (hij i k hik)
  · exact factorsThrough_piTwo_symm (hij j i hgt)

/-! ### Combinatorics of the strong majority matrix `M_n` -/

/-- Finset of strictly increasing lexicographic pairs `(i, j)` in `Fin n ×ₗ Fin n`. -/
def strictPairFinset (n : ℕ) : Finset (Fin n ×ₗ Fin n) :=
  Finset.univ.filter fun p : Fin n ×ₗ Fin n ↦ (ofLex p).1 < (ofLex p).2

/-- Cardinality of `strictPairFinset n` is `Nat.choose n 2`. -/
theorem card_strictPairFinset (n : ℕ) : (strictPairFinset n).card = Nat.choose n 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let img₁ := (strictPairFinset n).image
      fun p : Fin n ×ₗ Fin n ↦ toLex ((ofLex p).1.castSucc, (ofLex p).2.castSucc)
    let img₂ := (Finset.univ : Finset (Fin n)).image
      fun i : Fin n ↦ toLex (i.castSucc, Fin.last n)
    have hsplit : strictPairFinset (n + 1) = img₁ ∪ img₂ := by
      ext p
      obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
      simp only [strictPairFinset, img₁, img₂, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq]
      refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · refine ⟨fun h ↦ Or.inr ?_, ?_⟩
        · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt h)
          exact ⟨a', rfl, rfl⟩
        · rintro (⟨_, _, _, h⟩ | ⟨a', rfl, _⟩)
          · exact False.elim (Fin.castSucc_ne_last _ h)
          · exact Fin.castSucc_lt_last a'
      · refine ⟨fun h ↦ Or.inl ?_, ?_⟩
        · have hab : a < b'.castSucc := h
          obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr
            (ne_of_lt (lt_trans hab (Fin.castSucc_lt_last b')))
          exact ⟨toLex (a', b'), Fin.castSucc_lt_castSucc_iff.mp hab, rfl, rfl⟩
        · rintro (⟨q, hq, rfl, h2⟩ | ⟨_, _, h2⟩)
          · cases Fin.castSucc_injective _ h2
            exact Fin.castSucc_lt_castSucc_iff.mpr hq
          · exact False.elim (Fin.castSucc_ne_last _ h2.symm)
    have hdisj : Disjoint img₁ img₂ := by
      rw [Finset.disjoint_left]
      rintro _ hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨i, _, h⟩
      exact Fin.castSucc_ne_last _ (Prod.mk.inj (congrArg ofLex h)).2.symm
    have hinj₁ : Function.Injective
        (fun p : Fin n ×ₗ Fin n ↦ toLex ((ofLex p).1.castSucc, (ofLex p).2.castSucc)) := by
      intro p q h
      have h' := Prod.mk.inj (congrArg ofLex h)
      exact ofLex.injective (Prod.ext (Fin.castSucc_injective _ h'.1)
        (Fin.castSucc_injective _ h'.2))
    have hinj₂ : Function.Injective (fun i : Fin n ↦ toLex (i.castSucc, Fin.last n)) :=
      fun _ _ h ↦ Fin.castSucc_injective _ (Prod.mk.inj (congrArg ofLex h)).1
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
      Finset.card_univ, Fintype.card_fin, ih, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.add_comm]

/-- Canonical lexicographic order isomorphism between
`{ p : Fin n ×ₗ Fin n // (ofLex p).1 < (ofLex p).2 }` and `Fin (Nat.choose n 2)`. -/
def lexPairOrderIso (n : ℕ) :
    { p : Fin n ×ₗ Fin n // (ofLex p).1 < (ofLex p).2 } ≃o Fin (Nat.choose n 2) :=
  { toEquiv := (Equiv.subtypeEquivRight fun p ↦ by simp [strictPairFinset]).trans
      (Finset.orderIsoOfFin (strictPairFinset n) (card_strictPairFinset n)).symm.toEquiv
    map_rel_iff' := by
      intro a b
      exact (Finset.orderIsoOfFin (strictPairFinset n) (card_strictPairFinset n)).symm.map_rel_iff }

/-- Finset of left-column indices in `Fin (Nat.choose n 2)` whose pair does not contain row `r`. -/
def nonOneCols (n : ℕ) (r : Fin n) : Finset (Fin (Nat.choose n 2)) :=
  Finset.univ.filter fun c ↦
    r ≠ (ofLex ((lexPairOrderIso n).symm c).1).1 ∧
      r ≠ (ofLex ((lexPairOrderIso n).symm c).1).2

private def insertRowPair {n : ℕ} (r : Fin (n + 1)) (q : Fin n ×ₗ Fin n) :
    Fin (n + 1) ×ₗ Fin (n + 1) :=
  toLex (r.succAbove (ofLex q).1, r.succAbove (ofLex q).2)

private theorem insertRowPair_lt_iff {n : ℕ} (r : Fin (n + 1)) (q : Fin n ×ₗ Fin n) :
    (ofLex (insertRowPair r q)).1 < (ofLex (insertRowPair r q)).2 ↔
      (ofLex q).1 < (ofLex q).2 :=
  Fin.succAbove_lt_succAbove_iff

private theorem insertRowPair_injective {n : ℕ} (r : Fin (n + 1)) :
    Function.Injective (insertRowPair r) := fun _ _ h ↦ by
  have h' := Prod.mk.inj (congrArg ofLex h)
  exact ofLex.injective (Prod.ext (Fin.succAbove_right_injective h'.1)
    (Fin.succAbove_right_injective h'.2))

/-- For `1 ≤ n` and every row `r : Fin n`, there are exactly `Nat.choose (n - 1) 2` left columns
not containing `x_1` in row `r`. -/
theorem card_nonOneCols {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (nonOneCols n r).card = Nat.choose (n - 1) 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let e : { p : Fin (m + 1) ×ₗ Fin (m + 1) // (ofLex p).1 < (ofLex p).2 } ≃
      Fin (Nat.choose (m + 1) 2) := (lexPairOrderIso (m + 1)).toEquiv
  have hmap : nonOneCols (m + 1) r =
      ((strictPairFinset m).image (insertRowPair r)).attach.map
        ⟨fun (x : { q // q ∈ (strictPairFinset m).image (insertRowPair r) }) ↦
          e ⟨x.1, by
            obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp x.2
            rw [← hqx]
            exact (insertRowPair_lt_iff r q).mpr (Finset.mem_filter.mp hq).2⟩,
        fun _ _ h ↦ Subtype.ext
          (congrArg (fun z : { p : Fin (m + 1) ×ₗ Fin (m + 1) // (ofLex p).1 < (ofLex p).2 } ↦ z.1)
            (e.injective h))⟩ := by
    ext c
    simp only [nonOneCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Subtype.exists]
    refine ⟨fun ⟨hr1, hr2⟩ ↦ ?_, ?_⟩
    · obtain ⟨⟨p, hab⟩, hc⟩ := e.surjective c
      obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
      have hab' : a < b := hab
      have hpa : a ≠ r := fun h ↦ hr1 (by simpa [e, ← hc] using h.symm)
      have hpb : b ≠ r := fun h ↦ hr2 (by simpa [e, ← hc] using h.symm)
      obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hpa
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hpb
      have hab'' : a' < b' := (insertRowPair_lt_iff r (toLex (a', b'))).mp hab'
      have hmem : toLex (r.succAbove a', r.succAbove b') ∈
          (strictPairFinset m).image (insertRowPair r) :=
        Finset.mem_image.mpr ⟨toLex (a', b'),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab''⟩, rfl⟩
      refine ⟨toLex (r.succAbove a', r.succAbove b'), hmem, Finset.mem_attach _ _, ?_⟩
      exact hc
    · rintro ⟨_, hmem, _, rfl⟩
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hmem
      simp only [Function.Embedding.coeFn_mk, e, OrderIso.coe_toEquiv,
        OrderIso.symm_apply_apply, insertRowPair, ofLex_toLex]
      exact ⟨(Fin.succAbove_ne r (ofLex q).1).symm, (Fin.succAbove_ne r (ofLex q).2).symm⟩
  rw [hmap, Finset.card_map, Finset.card_attach,
    Finset.card_image_of_injective _ (insertRowPair_injective r), card_strictPairFinset,
    Nat.succ_sub_one]

/-- The strong majority matrix $\mathsf{M}_n \in \mathrm{matr}(n, \binom{n}{2}, \binom{n-1}{2} + 1)$
with $x_1$ (`0`) at positions `(i, c_{i,j})` and `(j, c_{i,j})`, variables $x_2, \dots, x_k$
(`1, ..., Nat.choose (n - 1) 2`) placed in strictly increasing order across the remaining entries
of each row, and constant $x_1$ (`0`) right column. -/
def strongMajorityMatrix (n : ℕ) :
    ExtendedMatrix n (Nat.choose n 2) (Nat.choose (n - 1) 2 + 1) where
  left r c :=
    if h : c ∈ nonOneCols n r then
      let k := (nonOneCols n r).card
      let idx : Fin k := (Finset.orderIsoOfFin (nonOneCols n r) rfl).symm ⟨c, h⟩
      ⟨idx.1 + 1, by
        have hk : k ≤ Nat.choose (n - 1) 2 := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · exact Fin.elim0 r
          · exact le_of_eq (card_nonOneCols hn r)
        exact Nat.succ_lt_succ (lt_of_lt_of_le idx.2 hk)⟩
    else
      0
  right _ := 0

/-- Right column of `strongMajorityMatrix n` is identically `0` ($x_1$). -/
@[simp, grind =]
theorem strongMajorityMatrix_right (n : ℕ) (r : Fin n) :
    (strongMajorityMatrix n).right r = 0 := rfl

/-- Entry of `strongMajorityMatrix n` equals `0` ($x_1$) iff `r` is an endpoint of the pair
corresponding to column `c`. -/
theorem strongMajorityMatrix_left_eq_zero_iff (n : ℕ) (r : Fin n) (c : Fin (Nat.choose n 2)) :
    (strongMajorityMatrix n).left r c = 0 ↔
      r = (ofLex ((lexPairOrderIso n).symm c).1).1 ∨
        r = (ofLex ((lexPairOrderIso n).symm c).1).2 := by
  dsimp only [strongMajorityMatrix]
  split_ifs with h
  · simp only [nonOneCols, Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨fun h0 ↦ False.elim (Nat.succ_ne_zero _ (Fin.mk.inj h0)), fun hor ↦ ?_⟩
    rcases hor with rfl | rfl
    · exact False.elim (h.1 rfl)
    · exact False.elim (h.2 rfl)
  · simp only [nonOneCols, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
      not_ne_iff] at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- At the column `c = lexPairOrderIso n ⟨toLex (i, j), hij⟩`, row `i` equals `0`. -/
theorem strongMajorityMatrix_left_pair_fst {n : ℕ} {i j : Fin n} (hij : i < j) :
    (strongMajorityMatrix n).left i (lexPairOrderIso n ⟨toLex (i, j), hij⟩) = 0 := by
  rw [strongMajorityMatrix_left_eq_zero_iff]; simp

/-- At the column `c = lexPairOrderIso n ⟨toLex (i, j), hij⟩`, row `j` equals `0`. -/
theorem strongMajorityMatrix_left_pair_snd {n : ℕ} {i j : Fin n} (hij : i < j) :
    (strongMajorityMatrix n).left j (lexPairOrderIso n ⟨toLex (i, j), hij⟩) = 0 := by
  rw [strongMajorityMatrix_left_eq_zero_iff]; simp

/-- Distinct non-zero left entries in the same row `r` of `strongMajorityMatrix n` have distinct
variable indices (`x_2, ..., x_k` appear at most once per row). -/
theorem strongMajorityMatrix_left_inj_of_ne_zero {n : ℕ} {r : Fin n}
    {c₁ c₂ : Fin (Nat.choose n 2)} (h₁ : (strongMajorityMatrix n).left r c₁ ≠ 0)
    (heq : (strongMajorityMatrix n).left r c₁ = (strongMajorityMatrix n).left r c₂) :
    c₁ = c₂ := by
  dsimp only [strongMajorityMatrix] at h₁ heq
  split_ifs at h₁ heq with hc₁ hc₂
  · have hval : ((Finset.orderIsoOfFin (nonOneCols n r) rfl).symm ⟨c₁, hc₁⟩).1 + 1 =
        ((Finset.orderIsoOfFin (nonOneCols n r) rfl).symm ⟨c₂, hc₂⟩).1 + 1 :=
      congrArg Fin.val heq
    have hidx : (Finset.orderIsoOfFin (nonOneCols n r) rfl).symm ⟨c₁, hc₁⟩ =
        (Finset.orderIsoOfFin (nonOneCols n r) rfl).symm ⟨c₂, hc₂⟩ :=
      Fin.ext (Nat.succ.inj hval)
    exact Subtype.ext_iff.mp ((Finset.orderIsoOfFin (nonOneCols n r) rfl).symm.injective hidx)
  · exact False.elim (h₁ heq)
  · exact False.elim (h₁ rfl)
  · exact False.elim (h₁ rfl)

private theorem orderIso_fin_val {α : Type*} [Fintype α] [LinearOrder α] {k : ℕ}
    (e : α ≃o Fin k) (x : α) :
    (e x).1 = (Finset.univ.filter fun y : α ↦ y < x).card := by
  have himg : (Finset.univ.filter fun y : α ↦ y < x).image e =
      Finset.univ.filter fun i : Fin k ↦ i < e x := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hi ↦ ⟨e.symm i, by simpa using e.symm.lt_iff_lt.mpr hi, e.apply_symm_apply i⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact e.lt_iff_lt.mpr hy
  rw [← Finset.card_image_of_injective _ e.injective, himg, ← Fin.card_Iio]
  congr 1
  ext i
  simp

private theorem lexPairOrderIso_symm_three (c : Fin (Nat.choose 3 2)) :
    (lexPairOrderIso 3).symm c =
      match c with
      | ⟨0, _⟩ => ⟨toLex (0, 1), by decide⟩
      | ⟨1, _⟩ => ⟨toLex (0, 2), by decide⟩
      | ⟨2, _⟩ => ⟨toLex (1, 2), by decide⟩ := by
  fin_cases c <;>
    exact (lexPairOrderIso 3).symm_apply_eq.mpr (Fin.ext (by rw [orderIso_fin_val]; decide))

private theorem lexPairOrderIso_symm_four (c : Fin (Nat.choose 4 2)) :
    (lexPairOrderIso 4).symm c =
      match c with
      | ⟨0, _⟩ => ⟨toLex (0, 1), by decide⟩
      | ⟨1, _⟩ => ⟨toLex (0, 2), by decide⟩
      | ⟨2, _⟩ => ⟨toLex (0, 3), by decide⟩
      | ⟨3, _⟩ => ⟨toLex (1, 2), by decide⟩
      | ⟨4, _⟩ => ⟨toLex (1, 3), by decide⟩
      | ⟨5, _⟩ => ⟨toLex (2, 3), by decide⟩ := by
  fin_cases c <;>
    exact (lexPairOrderIso 4).symm_apply_eq.mpr (Fin.ext (by rw [orderIso_fin_val]; decide))

private theorem card_filter_lt_subtype {α : Type*} [LinearOrder α] (s : Finset α)
    {j : α} (hj : j ∈ s) :
    (Finset.univ.filter fun y : s ↦ y < ⟨j, hj⟩).card = (s.filter fun c' ↦ c' < j).card := by
  refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨y.2, hy⟩
  · intro y₁ _ y₂ _ heq
    exact Subtype.ext heq
  · intro c' hc'
    simp only [Finset.mem_filter] at hc'
    exact ⟨⟨c', hc'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'.2⟩, rfl⟩

/-- Concrete identity $\mathsf{M}_3 = \mathsf{Maj}$ (`ExtendedMatrix.majority`). -/
theorem strongMajorityMatrix_three_eq_majority :
    strongMajorityMatrix 3 = ExtendedMatrix.majority := by
  ext i j
  · dsimp only [strongMajorityMatrix]
    split_ifs with h
    · dsimp only
      rw [orderIso_fin_val, card_filter_lt_subtype]
      simp only [nonOneCols, lexPairOrderIso_symm_three] at h ⊢
      revert i j h; decide
    · simp only [nonOneCols, lexPairOrderIso_symm_three] at h
      revert i j h; decide
  · revert i; decide

/-- Concrete left submatrix of $\mathsf{M}_4$ matching Section 2 of the paper. -/
theorem strongMajorityMatrix_four_left :
    (strongMajorityMatrix 4).left =
      ![ (![0, 0, 0, 1, 2, 3] : Fin 6 → Fin 4),
         ![0, 1, 2, 0, 0, 3],
         ![1, 0, 2, 0, 3, 0],
         ![1, 2, 0, 3, 0, 0] ] := by
  ext i j
  dsimp only [strongMajorityMatrix]
  split_ifs with h
  · dsimp only
    rw [orderIso_fin_val, card_filter_lt_subtype]
    simp only [nonOneCols, lexPairOrderIso_symm_four] at h ⊢
    revert i j h; decide
  · simp only [nonOneCols, lexPairOrderIso_symm_four] at h
    revert i j h; decide

/-- Concrete right column of $\mathsf{M}_4$. -/
theorem strongMajorityMatrix_four_right :
    (strongMajorityMatrix 4).right = ![0, 0, 0, 0] := by
  ext i; revert i; decide

/-! ### Proposition 2.1: `(M_n)` is equivalent to strict `M_n`-closedness -/

/-- **Proposition 2.1** (`proposition: Mn`): for any integer `n ≥ 3`, a finitely complete category
`C` satisfies `(M_n)` if and only if `C` satisfies the matrix property `strongMajorityMatrix n`. -/
theorem hasStrongMajorityProperty_iff_holdsIn {n : ℕ} (hn : 3 ≤ n)
    (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    HasStrongMajorityProperty n C ↔ (strongMajorityMatrix n).HoldsIn C := by
  refine ⟨fun hMn ↦ ?_, fun hHolds ↦ ?_⟩
  · rw [ExtendedMatrix.holdsIn_iff]
    intro X R r _ S f hr
    rw [hasStrongMajorityProperty_iff_lt n (by omega)] at hMn
    refine hMn r ((strongMajorityMatrix n).interpRightCol f) fun i j hij ↦ ?_
    let c := lexPairOrderIso n ⟨toLex (i, j), hij⟩
    have hproj : (strongMajorityMatrix n).interpRightCol f ≫ piTwo X i j =
        (strongMajorityMatrix n).interpLeftCol f c ≫ piTwo X i j := by
      ext
      · dsimp only [c]
        simp [strongMajorityMatrix_left_pair_fst hij]
      · dsimp only [c]
        simp [strongMajorityMatrix_left_pair_snd hij]
    rw [hproj]
    exact (hr c).comp_right (piTwo X i j)
  · rw [hasStrongMajorityProperty_iff_lt n (by omega)]
    intro X R r _ S y hij
    choose u hu using fun p : { p : Fin n ×ₗ Fin n // (ofLex p).1 < (ofLex p).2 } ↦
      (factorsThrough_iff _ _).mp (hij (ofLex p.1).1 (ofLex p.1).2 p.2)
    let f : ∀ l : Fin n, Fin (Nat.choose (n - 1) 2 + 1) → (S ⟶ X l) := fun l v ↦
      if v = 0 then
        y ≫ Pi.π X l
      else
        if hc : ∃ c : Fin (Nat.choose n 2), (strongMajorityMatrix n).left l c = v then
          (u ((lexPairOrderIso n).symm hc.choose) ≫ r) ≫ Pi.π X l
        else
          y ≫ Pi.π X l
    have hcol (c : Fin (Nat.choose n 2)) :
        FactorsThrough ((strongMajorityMatrix n).interpLeftCol f c) r := by
      refine ⟨u ((lexPairOrderIso n).symm c), ?_⟩
      ext l
      simp only [ExtendedMatrix.interpLeftCol_π, f]
      by_cases hv : (strongMajorityMatrix n).left l c = 0
      · simp only [hv, ↓reduceIte]
        obtain ⟨⟨p, hij⟩, hceq⟩ := (lexPairOrderIso n).surjective c
        obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective p
        have hsymm : (lexPairOrderIso n).symm c = ⟨toLex (i, j), hij⟩ :=
          (lexPairOrderIso n).symm_apply_eq.mpr hceq.symm
        have hor : l = i ∨ l = j := by
          have h0 := (strongMajorityMatrix_left_eq_zero_iff n l c).mp hv
          simpa [hsymm] using h0
        rcases hor with rfl | rfl
        · rw [hsymm]
          simpa [Category.assoc] using hu ⟨toLex (l, j), hij⟩ =≫ Limits.prod.fst
        · rw [hsymm]
          simpa [Category.assoc] using hu ⟨toLex (i, l), hij⟩ =≫ Limits.prod.snd
      · have hex : ∃ c' : Fin (Nat.choose n 2),
            (strongMajorityMatrix n).left l c' = (strongMajorityMatrix n).left l c := ⟨c, rfl⟩
        have hv' : (strongMajorityMatrix n).left l hex.choose ≠ 0 := by
          rwa [hex.choose_spec]
        have hchoose : hex.choose = c :=
          strongMajorityMatrix_left_inj_of_ne_zero hv' hex.choose_spec
        simp [hv, hex, hchoose]
    have hright : (strongMajorityMatrix n).interpRightCol f = y := by
      ext l; simp [f]
    rw [← hright]
    exact hHolds r f hcol

/-! ### Proposition 2.2: Strict implications and non-degeneracy of `(M_n)_{n ≥ 3}` -/

private theorem exists_third_fin {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ r : Fin n, r ≠ i ∧ r ≠ j := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  rcases eq_or_ne i f0 with rfl | hi0
  · rcases eq_or_ne j f1 with rfl | hj1
    · exact ⟨f2, fun h ↦ by simp [f0, f2, Fin.ext_iff] at h,
        fun h ↦ by simp [f1, f2, Fin.ext_iff] at h⟩
    · exact ⟨f1, fun h ↦ by simp [f0, f1, Fin.ext_iff] at h, Ne.symm hj1⟩
  · rcases eq_or_ne j f0 with rfl | hj0
    · rcases eq_or_ne i f1 with rfl | hi1
      · exact ⟨f2, fun h ↦ by simp [f1, f2, Fin.ext_iff] at h,
          fun h ↦ by simp [f0, f2, Fin.ext_iff] at h⟩
      · exact ⟨f1, Ne.symm hi1, fun h ↦ by simp [f0, f1, Fin.ext_iff] at h⟩
    · exact ⟨f0, Ne.symm hi0, Ne.symm hj0⟩

/-- For every `n ≥ 3`, `strongMajorityMatrix n` is not anti-trivial. -/
theorem not_isAntiTrivial_strongMajorityMatrix {n : ℕ} (hn : 3 ≤ n) :
    ¬ (strongMajorityMatrix n).IsAntiTrivial.{u} := by
  rw [ExtendedMatrix.isAntiTrivial_iff_hasRightColInLeft, ExtendedMatrix.hasRightColInLeft_iff]
  rintro ⟨c, hc⟩
  obtain ⟨⟨p, hij⟩, rfl⟩ := (lexPairOrderIso n).surjective c
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective p
  obtain ⟨r, hri, hrj⟩ := exists_third_fin hn i j
  have h0 : (strongMajorityMatrix n).left r (lexPairOrderIso n ⟨toLex (i, j), hij⟩) = 0 := hc r
  rw [strongMajorityMatrix_left_eq_zero_iff] at h0
  simp only [OrderIso.symm_apply_apply, ofLex_toLex] at h0
  rcases h0 with rfl | rfl
  · exact hri rfl
  · exact hrj rfl

/-- For every `n ≥ 3`, `strongMajorityMatrix n` is not trivial. -/
theorem not_isTrivial_strongMajorityMatrix {n : ℕ} (hn : 3 ≤ n) :
    ¬ (strongMajorityMatrix n).IsTrivial.{u} := by
  rw [ExtendedMatrix.isTrivial_iff_not_isBoolNonTrivial, not_not,
    ExtendedMatrix.isBoolNonTrivial_iff]
  intro i₁ i₂ w₁ w₂ hleft
  rcases eq_or_ne i₁ i₂ with rfl | hne
  · simp only [strongMajorityMatrix_right]
    obtain ⟨j, hj⟩ := exists_other_fin (by omega) i₁
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have h0 := hleft (lexPairOrderIso n ⟨toLex (j, i₁), hlt⟩)
      rwa [strongMajorityMatrix_left_pair_snd hlt] at h0
    · have h0 := hleft (lexPairOrderIso n ⟨toLex (i₁, j), hgt⟩)
      rwa [strongMajorityMatrix_left_pair_fst hgt] at h0
  · simp only [strongMajorityMatrix_right]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := hleft (lexPairOrderIso n ⟨toLex (i₁, i₂), hlt⟩)
      rwa [strongMajorityMatrix_left_pair_fst hlt, strongMajorityMatrix_left_pair_snd hlt] at h0
    · have h0 := hleft (lexPairOrderIso n ⟨toLex (i₂, i₁), hgt⟩)
      rwa [strongMajorityMatrix_left_pair_snd hgt, strongMajorityMatrix_left_pair_fst hgt] at h0

/-- For every `n ≥ 3`, `strongMajorityMatrix n` is non-degenerate. -/
theorem not_isDegenerate_strongMajorityMatrix {n : ℕ} (hn : 3 ≤ n) :
    ¬ (strongMajorityMatrix n).IsDegenerate.{u} := by
  rw [ExtendedMatrix.isDegenerate_iff, not_or]
  exact ⟨not_isTrivial_strongMajorityMatrix hn, not_isAntiTrivial_strongMajorityMatrix hn⟩

/-- **Proposition 2.2 (implication direction)**: for every `n ≥ 3`,
`strongMajorityMatrix (n + 1)` $\mathrm{lex}$-implies `strongMajorityMatrix n`. -/
theorem strongMajorityMatrix_succ_impliesLex {n : ℕ} (hn : 3 ≤ n) :
    (strongMajorityMatrix (n + 1)).ImpliesLex.{u} (strongMajorityMatrix n) := by
  intro C _ _ hSucc
  let s : Fin n → Fin (n + 1) := Fin.castSucc
  have hSel : ((strongMajorityMatrix (n + 1)).selectRows s).HoldsIn C :=
    hSucc.selectRows_of_injective (Fin.castSucc_injective n)
  let targetCol (c' : Fin (Nat.choose (n + 1) 2)) : Fin (Nat.choose n 2) :=
    let q := (lexPairOrderIso (n + 1)).symm c'
    let p := ofLex q.1
    have hp : p.1 < p.2 := q.2
    if hlt : p.2 < Fin.last n then
      let a : Fin n := p.1.castPred (ne_of_lt (lt_trans hp hlt))
      let b : Fin n := p.2.castPred (ne_of_lt hlt)
      lexPairOrderIso n ⟨toLex (a, b), by
        change a < b
        rw [Fin.lt_def]
        exact hp⟩
    else
      let a : Fin n := p.1.castPred (ne_of_lt (lt_of_lt_of_le hp (Fin.le_last p.2)))
      let lastN : Fin n := ⟨n - 1, by omega⟩
      if ha : a = lastN then
        lexPairOrderIso n ⟨toLex (⟨0, by omega⟩, lastN), by
          change (⟨0, by omega⟩ : Fin n) < lastN
          rw [Fin.lt_def]; simp only [lastN]; omega⟩
      else
        lexPairOrderIso n ⟨toLex (a, lastN), by
          change a < lastN
          have ha_ne : a.1 ≠ n - 1 := fun heq ↦ ha (Fin.ext heq)
          rw [Fin.lt_def]; simp only [lastN]; omega⟩
  let σ (i : Fin n) (v : Fin (Nat.choose n 2 + 1)) : Fin (Nat.choose (n - 1) 2 + 1) :=
    if v = 0 then 0
    else if hc : ∃ c' : Fin (Nat.choose (n + 1) 2),
        ((strongMajorityMatrix (n + 1)).selectRows s).left i c' = v then
      (strongMajorityMatrix n).left i (targetCol hc.choose)
    else 0
  refine hSel.of_syntacticInterp σ (fun c' ↦ ⟨targetCol c', fun i ↦ ?_⟩)
    (fun i ↦ by simp [σ])
  by_cases hv : ((strongMajorityMatrix (n + 1)).selectRows s).left i c' = 0
  · dsimp only [σ]
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hv)]
    symm
    rw [strongMajorityMatrix_left_eq_zero_iff]
    simp only [ExtendedMatrix.selectRows_left, strongMajorityMatrix_left_eq_zero_iff] at hv
    dsimp only [targetCol]
    split_ifs with hlt ha
    · simp only [OrderIso.symm_apply_apply, ofLex_toLex]
      rcases hv with h1 | h2
      · left; exact Fin.castSucc_injective n h1
      · right; exact Fin.castSucc_injective n h2
    · simp only [OrderIso.symm_apply_apply, ofLex_toLex]
      rcases hv with h1 | h2
      · right
        have h1' : i.1 = (ofLex ((lexPairOrderIso (n + 1)).symm c').1).1.1 :=
          congrArg Fin.val h1
        have ha' : (ofLex ((lexPairOrderIso (n + 1)).symm c').1).1.1 = n - 1 :=
          congrArg Fin.val ha
        exact Fin.ext (by dsimp only [Fin.val_mk]; omega)
      · exact False.elim (hlt (by rw [← h2]; exact Fin.castSucc_lt_last i))
    · simp only [OrderIso.symm_apply_apply, ofLex_toLex]
      rcases hv with h1 | h2
      · left; exact Fin.castSucc_injective n h1
      · exact False.elim (hlt (by rw [← h2]; exact Fin.castSucc_lt_last i))
  · have hex : ∃ c'' : Fin (Nat.choose (n + 1) 2),
        ((strongMajorityMatrix (n + 1)).selectRows s).left i c'' =
          ((strongMajorityMatrix (n + 1)).selectRows s).left i c' := ⟨c', rfl⟩
    dsimp only [σ]
    split_ifs with hv0
    · exact False.elim (hv hv0)
    · congr 2
      have hv' : (strongMajorityMatrix (n + 1)).left (s i) hex.choose ≠ 0 := by
        simpa only [ExtendedMatrix.selectRows_left] using hex.choose_spec.symm ▸ hv
      exact strongMajorityMatrix_left_inj_of_ne_zero hv' hex.choose_spec

private theorem card_zero_rows_of_strongMajorityMatrix_col (n : ℕ) (c : Fin (Nat.choose n 2)) :
    (Finset.univ.filter fun r : Fin n ↦ (strongMajorityMatrix n).left r c = 0).card = 2 := by
  let p := ofLex ((lexPairOrderIso n).symm c).1
  have hp : p.1 ≠ p.2 := ne_of_lt ((lexPairOrderIso n).symm c).2
  have hset : (Finset.univ.filter fun r : Fin n ↦ (strongMajorityMatrix n).left r c = 0) =
      {p.1, p.2} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, strongMajorityMatrix_left_eq_zero_iff]
    rfl
  rw [hset, Finset.card_pair hp]

private theorem card_zero_cols_of_strongMajorityMatrix_row {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (Finset.univ.filter fun c : Fin (Nat.choose n 2) ↦
      (strongMajorityMatrix n).left r c = 0).card = n - 1 := by
  have hcompl : (Finset.univ.filter fun c : Fin (Nat.choose n 2) ↦
      (strongMajorityMatrix n).left r c = 0) = Finset.univ \ nonOneCols n r := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, nonOneCols,
      strongMajorityMatrix_left_eq_zero_iff, not_and_or, not_ne_iff]
  rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    card_nonOneCols hn r]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hrec := Nat.choose_succ_succ m 1
  change Nat.choose (m + 1) 2 = Nat.choose m 1 + Nat.choose m 2 at hrec
  rw [Nat.choose_one_right] at hrec
  omega

private theorem exists_zero_col_pair {n : ℕ} (hn : 2 ≤ n) (r₁ r₂ : Fin n) :
    ∃ c : Fin (Nat.choose n 2),
      (strongMajorityMatrix n).left r₁ c = 0 ∧ (strongMajorityMatrix n).left r₂ c = 0 := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact ⟨lexPairOrderIso n ⟨toLex (r₁, r₂), hlt⟩,
      strongMajorityMatrix_left_pair_fst hlt, strongMajorityMatrix_left_pair_snd hlt⟩
  · obtain ⟨r', hr'⟩ := exists_other_fin hn r₁
    rcases lt_or_gt_of_ne hr' with hlt | hgt
    · exact ⟨lexPairOrderIso n ⟨toLex (r', r₁), hlt⟩,
        strongMajorityMatrix_left_pair_snd hlt, strongMajorityMatrix_left_pair_snd hlt⟩
    · exact ⟨lexPairOrderIso n ⟨toLex (r₁, r'), hgt⟩,
        strongMajorityMatrix_left_pair_fst hgt, strongMajorityMatrix_left_pair_fst hgt⟩
  · exact ⟨lexPairOrderIso n ⟨toLex (r₂, r₁), hgt⟩,
      strongMajorityMatrix_left_pair_snd hgt, strongMajorityMatrix_left_pair_fst hgt⟩

/-- **Proposition 2.2 (strictness direction)**: for every `n ≥ 3`,
`strongMajorityMatrix n` does NOT $\mathrm{lex}$-imply `strongMajorityMatrix (n + 1)`. -/
theorem not_strongMajorityMatrix_impliesLex_succ {n : ℕ} (hn : 3 ≤ n) :
    ¬ (strongMajorityMatrix n).ImpliesLex.{u} (strongMajorityMatrix (n + 1)) := by
  let M := strongMajorityMatrix n
  let N := strongMajorityMatrix (n + 1)
  refine ExtendedMatrix.not_impliesLex_of_exists_isRowClosed (by omega)
    (not_isTrivial_strongMajorityMatrix hn)
    ⟨Set.range N.leftCol, ?_, fun c ↦ ⟨c, rfl⟩, ?_⟩
  · intro w g hleft
    choose d hd using hleft
    by_cases hex : ∃ q : Fin (n + 1), g q 0 ≠ 0
    · obtain ⟨q, hq⟩ := hex
      obtain ⟨c₀', hc₀'⟩ := exists_zero_col_pair (by omega) (w q) (w q)
      refine ⟨d c₀', funext fun q' ↦ ?_⟩
      obtain ⟨c', hc'q, hc'q'⟩ := exists_zero_col_pair (by omega) (w q) (w q')
      have h1 := congr_fun (hd c') q
      have h2 := congr_fun (hd c₀') q
      dsimp only [N, M] at h1 h2
      simp only [ExtendedMatrix.leftCol_apply] at h1 h2
      have hdq : (strongMajorityMatrix (n + 1)).left q (d c') =
          (strongMajorityMatrix (n + 1)).left q (d c₀') := by
        rw [h1, hc'q, h2, hc₀'.1]
      have hne0 : (strongMajorityMatrix (n + 1)).left q (d c') ≠ 0 := by
        rw [h1, hc'q]
        exact hq
      have hdeq : d c' = d c₀' := strongMajorityMatrix_left_inj_of_ne_zero hne0 hdq
      have hq' := congr_fun (hd c') q'
      dsimp only [N, M] at hq' ⊢
      simp only [ExtendedMatrix.leftCol_apply] at hq' ⊢
      rw [← hdeq, hq', hc'q', strongMajorityMatrix_right]
    · push Not at hex
      let S := (Finset.univ : Finset (Fin (n + 1) × Fin (Nat.choose n 2))).filter
        fun p ↦ g p.1 ((strongMajorityMatrix n).left (w p.1) p.2) = 0
      have hbyCol : S.card = 2 * Nat.choose n 2 := by
        have hfib : S.card = ∑ c' : Fin (Nat.choose n 2),
            (Finset.univ.filter fun p : Fin (n + 1) ↦
              g p ((strongMajorityMatrix n).left (w p) c') = 0).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          rw [Finset.card_filter]
        rw [hfib]
        have heach (c' : Fin (Nat.choose n 2)) :
            (Finset.univ.filter fun p : Fin (n + 1) ↦
              g p ((strongMajorityMatrix n).left (w p) c') = 0).card = 2 := by
          have hset : (Finset.univ.filter fun p : Fin (n + 1) ↦
                g p ((strongMajorityMatrix n).left (w p) c') = 0) =
              Finset.univ.filter fun p : Fin (n + 1) ↦
                (strongMajorityMatrix (n + 1)).left p (d c') = 0 := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hp := congr_fun (hd c') p
            dsimp only [N, M] at hp
            simp only [ExtendedMatrix.leftCol_apply] at hp
            rw [hp]
          rw [hset, card_zero_rows_of_strongMajorityMatrix_col]
        simp [heach, Nat.mul_comm]
      have hbyRow : (n + 1) * (n - 1) ≤ S.card := by
        have hfib : S.card = ∑ q : Fin (n + 1),
            (Finset.univ.filter fun c' : Fin (Nat.choose n 2) ↦
              g q ((strongMajorityMatrix n).left (w q) c') = 0).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.card_filter]
        rw [hfib]
        have hle (q : Fin (n + 1)) : n - 1 ≤
            (Finset.univ.filter fun c' : Fin (Nat.choose n 2) ↦
              g q ((strongMajorityMatrix n).left (w q) c') = 0).card := by
          calc n - 1 = (Finset.univ.filter fun c' : Fin (Nat.choose n 2) ↦
                (strongMajorityMatrix n).left (w q) c' = 0).card :=
              (card_zero_cols_of_strongMajorityMatrix_row (by omega) (w q)).symm
            _ ≤ (Finset.univ.filter fun c' : Fin (Nat.choose n 2) ↦
                g q ((strongMajorityMatrix n).left (w q) c') = 0).card := by
              refine Finset.card_le_card fun c' hc' ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
              rw [hc', hex q]
        calc (n + 1) * (n - 1) = ∑ _ : Fin (n + 1), (n - 1) := by simp
          _ ≤ ∑ q : Fin (n + 1), _ := Finset.sum_le_sum fun q _ ↦ hle q
      have hchoose2 : 2 * Nat.choose n 2 = n * (n - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp only [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
      have hgt : n * (n - 1) < (n + 1) * (n - 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) (by omega)
      omega
  · rintro ⟨c, hc⟩
    have hcard := card_zero_rows_of_strongMajorityMatrix_col (n + 1) c
    have hall : (Finset.univ.filter fun r : Fin (n + 1) ↦ N.left r c = 0) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hr := congr_fun hc r
      simpa [N, ExtendedMatrix.leftCol_apply] using hr
    rw [hall, Finset.card_univ, Fintype.card_fin] at hcard
    omega

/-- **Proposition 2.2**: for every `n ≥ 3`, `strongMajorityMatrix n` is non-degenerate and
satisfies `strongMajorityMatrix (n + 1) ⇒_lex strongMajorityMatrix n` strictly. -/
theorem strongMajorityMatrix_strict_chain {n : ℕ} (hn : 3 ≤ n) :
    ¬ (strongMajorityMatrix n).IsDegenerate.{u} ∧
      (strongMajorityMatrix (n + 1)).ImpliesLex.{u} (strongMajorityMatrix n) ∧
      ¬ (strongMajorityMatrix n).ImpliesLex.{u} (strongMajorityMatrix (n + 1)) :=
  ⟨not_isDegenerate_strongMajorityMatrix hn,
    strongMajorityMatrix_succ_impliesLex hn,
    not_strongMajorityMatrix_impliesLex_succ hn⟩

/-! ### Propositions 2.3, 2.4, and 2.5 -/

/-- **Proposition 2.3** (`proposition: non-trivial two row matrix is Mal'tsev`): for any two-row
matrix `M : ExtendedMatrix 2 m k`, its matrix class `mclex (RelMatrix.ofExtended _ M)` is
trivial, anti-trivial, or equal to `mclex RelMatrix.maltsev`. -/
theorem twoRow_trichotomy_mclex {m k : ℕ} (M : ExtendedMatrix 2 m k) :
    M.IsTrivial.{u} ∨ M.IsAntiTrivial.{u} ∨
      mclex.{u} (RelMatrix.ofExtended Nat.zero_lt_two M) = mclex.{u} RelMatrix.maltsev := by
  rcases M.twoRow_trichotomy.{u} with hTriv | hAnti | hEquiv
  · exact Or.inl hTriv
  · exact Or.inr (Or.inl hAnti)
  · exact Or.inr (Or.inr (mclex_eq_mclex_iff.mpr hEquiv))

private theorem holdsIn_majorityVariety_of_forall_twoRow_isAntiTrivial {n m k : ℕ} (hn : 0 < n)
    (M : ExtendedMatrix n m k)
    (hanti : ∀ i j : Fin n, (M.twoRow i j).IsAntiTrivial.{u}) :
    M.HoldsIn (Variety.ModelCat.{0, 0, u} majorityVarietyObj) := by
  classical
  rw [M.holdsIn_iff]
  intro X R r _ S f hr
  have hinj : Function.Injective r.hom :=
    (Quasivariety.ModelCat.mono_iff_injective r).mp inferInstance
  let H : Set (∏ᶜ X : Variety.ModelCat.{0, 0, u} majorityVarietyObj) := Set.range r.hom
  have hH_maj : ∀ (x y z : (∏ᶜ X : Variety.ModelCat.{0, 0, u} majorityVarietyObj)),
      x ∈ H → y ∈ H → z ∈ H →
      @Structure.funMap majorityLanguage _ (∏ᶜ X).str 3 majOp ![x, y, z] ∈ H := by
    rintro _ _ _ ⟨rx, rfl⟩ ⟨ry, rfl⟩ ⟨rz, rfl⟩
    refine ⟨@Structure.funMap majorityLanguage _ R.str 3 majOp ![rx, ry, rz], ?_⟩
    rw [r.hom.map_fun]
    exact congrArg (Structure.funMap majOp) (funext fun t ↦ by fin_cases t <;> rfl)
  have hcol_mem (l : Fin m) (s : S) : (M.interpLeftCol f l).hom s ∈ H := by
    obtain ⟨u, hu⟩ := (factorsThrough_iff _ _).mp (hr l)
    exact ⟨u.hom s, Quasivariety.ModelCat.congr_hom hu s⟩
  have hsubset (s : S) : ∀ (p : ℕ) (J : Finset (Fin n)),
      J.card = p →
      ∃ z ∈ H, ∀ i ∈ J, (Pi.π X i).hom z = (Pi.π X i).hom ((M.interpRightCol f).hom s) := by
    intro p
    induction p with
    | zero =>
      intro J hJ
      obtain rfl := Finset.card_eq_zero.mp hJ
      have hm : 0 < m := by
        have hanti0 : (M.twoRow ⟨0, hn⟩ ⟨0, hn⟩).IsAntiTrivial.{u} := hanti ⟨0, hn⟩ ⟨0, hn⟩
        by_contra hm0
        push Not at hm0
        obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm0
        exact hanti0.not_isTrivial ((ExtendedMatrix.isTrivial_iff _).mpr fun C _ _ hC ↦
          fun X Y ↦ ⟨fun f g ↦ by
            rw [ExtendedMatrix.holdsIn_iff] at hC
            let Z : Fin 2 → C := fun _ ↦ Y
            have hmono : Mono (Pi.lift (fun _ : Fin 2 ↦ 𝟙 Y) : Y ⟶ ∏ᶜ Z) :=
              ⟨fun {W} a b hab ↦ by
                have h1 := congrArg (· ≫ Pi.π Z 0) hab
                simpa [Z] using h1⟩
            obtain ⟨u, hu⟩ := (factorsThrough_iff _ _).mp
              (hC (Pi.lift (fun _ : Fin 2 ↦ 𝟙 Y) : Y ⟶ ∏ᶜ Z)
                (fun i _ ↦ ![f, g] i) (fun l ↦ Fin.elim0 l))
            have h0 := congrArg (· ≫ Pi.π Z 0) hu
            have h1 := congrArg (· ≫ Pi.π Z 1) hu
            simp only [ExtendedMatrix.interpRightCol_π, Category.assoc,
              Matrix.cons_val_zero, Matrix.cons_val_one, Z] at h0 h1
            have h0' : u ≫ 𝟙 Y = f := by simpa using h0
            have h1' : u ≫ 𝟙 Y = g := by simpa using h1
            exact h0'.symm.trans h1'⟩)
      obtain ⟨u, hu⟩ := (factorsThrough_iff _ _).mp (hr ⟨0, hm⟩)
      exact ⟨r.hom (u.hom s), ⟨u.hom s, rfl⟩,
        fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
    | succ p ih =>
      intro J hJ
      rcases le_or_gt (p + 1) 2 with hle2 | hgt2
      · rcases Nat.eq_zero_or_pos p with rfl | hp1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hJ
          obtain ⟨l, hl⟩ :=
            (M.twoRow i i).isAntiTrivial_iff_hasRightColInLeft.mp (hanti i i)
          refine ⟨(M.interpLeftCol f l).hom s, hcol_mem l s, fun a ha ↦ ?_⟩
          obtain rfl := Finset.mem_singleton.mp ha
          have h0 := hl 0
          simp only [ExtendedMatrix.twoRow_left_zero, ExtendedMatrix.twoRow_right_zero] at h0
          change (M.interpLeftCol f l ≫ Pi.π X a).hom s =
            (M.interpRightCol f ≫ Pi.π X a).hom s
          rw [M.interpLeftCol_π, M.interpRightCol_π, h0]
        · have hp2 : J.card = 2 := by omega
          obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hp2
          obtain ⟨l, hl⟩ :=
            (M.twoRow i j).isAntiTrivial_iff_hasRightColInLeft.mp (hanti i j)
          refine ⟨(M.interpLeftCol f l).hom s, hcol_mem l s, fun a ha ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · have h0 := hl 0
            simp only [ExtendedMatrix.twoRow_left_zero, ExtendedMatrix.twoRow_right_zero] at h0
            change (M.interpLeftCol f l ≫ Pi.π X a).hom s =
              (M.interpRightCol f ≫ Pi.π X a).hom s
            rw [M.interpLeftCol_π, M.interpRightCol_π, h0]
          · have h1 := hl 1
            simp only [ExtendedMatrix.twoRow_left_one, ExtendedMatrix.twoRow_right_one] at h1
            change (M.interpLeftCol f l ≫ Pi.π X a).hom s =
              (M.interpRightCol f ≫ Pi.π X a).hom s
            rw [M.interpLeftCol_π, M.interpRightCol_π, h1]
      · obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ :=
          Finset.two_lt_card.mp (by omega : 2 < J.card)
        obtain ⟨z₁, hz₁H, hz₁⟩ := ih (J.erase i₁) (by rw [Finset.card_erase_of_mem hi₁]; omega)
        obtain ⟨z₂, hz₂H, hz₂⟩ := ih (J.erase i₂) (by rw [Finset.card_erase_of_mem hi₂]; omega)
        obtain ⟨z₃, hz₃H, hz₃⟩ := ih (J.erase i₃) (by rw [Finset.card_erase_of_mem hi₃]; omega)
        let z := @Structure.funMap majorityLanguage _ (∏ᶜ X).str 3 majOp ![z₁, z₂, z₃]
        refine ⟨z, hH_maj z₁ z₂ z₃ hz₁H hz₂H hz₃H, fun a ha ↦ ?_⟩
        have hA := (X a).models_variety
        rw [Variety.models_iff, majorityVarietyObj_equations, majorityEquations_def] at hA
        let ya : X a := (Pi.π X a).hom ((M.interpRightCol f).hom s)
        let u₁ : X a := (Pi.π X a).hom z₁
        let u₂ : X a := (Pi.π X a).hom z₂
        let u₃ : X a := (Pi.π X a).hom z₃
        have hπ_eq : (Pi.π X a).hom z =
            @Structure.funMap majorityLanguage _ (X a).str 3 majOp ![u₁, u₂, u₃] := by
          change (Pi.π X a).hom (@Structure.funMap majorityLanguage _ (∏ᶜ X).str 3 majOp
            ![z₁, z₂, z₃]) = _
          rw [(Pi.π X a).hom.map_fun]
          exact congrArg (Structure.funMap majOp) (funext fun t ↦ by fin_cases t <;> rfl)
        rw [hπ_eq]
        by_cases ha1 : a = i₁
        · subst ha1
          have hu₂ : u₂ = ya := hz₂ a (Finset.mem_erase.mpr ⟨h12, ha⟩)
          have hu₃ : u₃ = ya := hz₃ a (Finset.mem_erase.mpr ⟨h13, ha⟩)
          rw [hu₂, hu₃]
          have hmaj := satisfiesEquation_iff.mp (hA _ (.inr (.inr rfl))) ![ya, u₁]
          exact (congrArg (Structure.funMap majOp) (funext fun t ↦ by fin_cases t <;> rfl)).trans
            hmaj
        · by_cases ha2 : a = i₂
          · subst ha2
            have hu₁ : u₁ = ya := hz₁ a (Finset.mem_erase.mpr ⟨Ne.symm h12, ha⟩)
            have hu₃ : u₃ = ya := hz₃ a (Finset.mem_erase.mpr ⟨h23, ha⟩)
            rw [hu₁, hu₃]
            have hmaj := satisfiesEquation_iff.mp (hA _ (.inr (.inl rfl))) ![ya, u₂]
            exact (congrArg (Structure.funMap majOp)
              (funext fun t ↦ by fin_cases t <;> rfl)).trans hmaj
          · have hu₁ : u₁ = ya := hz₁ a (Finset.mem_erase.mpr ⟨ha1, ha⟩)
            have hu₂ : u₂ = ya := hz₂ a (Finset.mem_erase.mpr ⟨ha2, ha⟩)
            rw [hu₁, hu₂]
            have hmaj := satisfiesEquation_iff.mp (hA _ (.inl rfl)) ![ya, u₃]
            exact (congrArg (Structure.funMap majOp)
              (funext fun t ↦ by fin_cases t <;> rfl)).trans hmaj
  have hpi_models : majorityVarietyObj.Models (∀ i : Fin n, X i) := by
    rw [Variety.models_iff]
    intro e he
    rw [satisfiesEquation_iff]
    intro val
    ext i
    have hXi : majorityVarietyObj.Models (X i) := (X i).models_variety
    rw [Variety.models_iff] at hXi
    have hi := satisfiesEquation_iff.mp (hXi e he) (fun v ↦ val v i)
    have hreal (t : majorityLanguage.Term (Fin e.1)) :
        t.realize val i = t.realize (fun v ↦ val v i) := by
      induction t with
      | var _ => rfl
      | func op ts ih =>
        simp only [Term.realize_func]
        exact congrArg (Structure.funMap op) (funext ih)
    rwa [hreal e.2.1, hreal e.2.2]
  let P : Variety.ModelCat.{0, 0, u} majorityVarietyObj :=
    Quasivariety.ModelCat.of majorityVarietyObj.toQuasivariety (∀ i : Fin n, X i)
      ((majorityVarietyObj.toQuasivariety_models_iff _).mpr hpi_models)
  let proj : ∀ i : Fin n, P ⟶ X i := fun i ↦
    Quasivariety.ModelCat.ofHom (Language.Hom.proj majorityLanguage (fun i ↦ (X i : Type u)) i)
  let c : Fan X := Fan.mk P proj
  have hc : IsLimit c := Fan.IsLimit.mk c
    (fun s ↦ Quasivariety.ModelCat.ofHom (Language.Hom.pi fun i ↦ (s.proj i).hom))
    (fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
    (fun _ _ hm ↦ Quasivariety.ModelCat.hom_ext fun a ↦ funext fun i ↦
      Quasivariety.ModelCat.congr_hom (hm i) a)
  let iso : (∏ᶜ X : Variety.ModelCat.{0, 0, u} majorityVarietyObj) ≅ P :=
    (limit.isLimit (Discrete.functor X)).conePointUniqueUpToIso hc
  have hiso_π (i : Fin n) : iso.hom ≫ proj i = Pi.π X i :=
    (limit.isLimit (Discrete.functor X)).conePointUniqueUpToIso_hom_comp hc ⟨i⟩
  have hex_lift (s : S) : ∃ rx : R, r.hom rx = (M.interpRightCol f).hom s := by
    obtain ⟨z, ⟨rx, hrx⟩, hz⟩ := hsubset s n Finset.univ (Finset.card_fin n)
    refine ⟨rx, ?_⟩
    have heq : iso.hom.hom z = iso.hom.hom ((M.interpRightCol f).hom s) := funext fun i ↦ by
      have h₁ := Quasivariety.ModelCat.congr_hom (hiso_π i) z
      have h₂ := Quasivariety.ModelCat.congr_hom (hiso_π i) ((M.interpRightCol f).hom s)
      exact h₁.trans ((hz i (Finset.mem_univ i)).trans h₂.symm)
    have hz_eq : z = (M.interpRightCol f).hom s :=
      (Quasivariety.ModelCat.congr_hom iso.hom_inv_id z).symm.trans
        ((congrArg iso.inv.hom heq).trans
          (Quasivariety.ModelCat.congr_hom iso.hom_inv_id ((M.interpRightCol f).hom s)))
    exact hrx.trans hz_eq
  choose uFun huFun using hex_lift
  let uHom : S →[majorityLanguage] R :=
    { toFun := uFun
      map_fun' := fun {_} op x ↦ hinj <| by
        rw [huFun, (M.interpRightCol f).hom.map_fun, r.hom.map_fun]
        exact congrArg (Structure.funMap op) (funext fun l ↦ (huFun (x l)).symm)
      map_rel' := fun {_} rel _ _ ↦ isEmptyElim rel }
  exact (factorsThrough_iff _ _).mpr ⟨Quasivariety.ModelCat.ofHom uHom,
    Quasivariety.ModelCat.hom_ext huFun⟩

/-- **Proposition 2.4** (`proposition: M implies Mal`): for any extended matrix `M` (`0 < n`),
`M` does NOT $\mathrm{lex}$-imply `ExtendedMatrix.maltsev` if and only if every selection of two
rows from `M` forms an anti-trivial matrix. -/
theorem not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial {n m k : ℕ} (hn : 0 < n)
    (M : ExtendedMatrix n m k) :
    ¬ M.ImpliesLex.{u} ExtendedMatrix.maltsev ↔
      ∀ i j : Fin n, (M.twoRow i j).IsAntiTrivial.{u} := by
  refine ⟨fun hnot i j ↦ ?_, fun hanti hImp ↦ ?_⟩
  · have hM_nonTriv : ¬ M.IsTrivial.{u} := fun hTriv ↦ hnot fun C _ _ hC ↦ by
      have : Quiver.IsThin C := hTriv.isThin C hC
      exact ExtendedMatrix.maltsev.holdsIn_of_isThin (by decide) C
    have htwo_nonTriv : ¬ (M.twoRow i j).IsTrivial.{u} :=
      ExtendedMatrix.not_isTrivial_twoRow hM_nonTriv i j
    rcases (M.twoRow i j).twoRow_trichotomy.{u} with hTriv | hAnti | hEquiv
    · exact False.elim (htwo_nonTriv hTriv)
    · exact hAnti
    · exact False.elim (hnot fun C _ _ hC ↦ hEquiv.1 C (hC.twoRow i j))
  · exact not_isMaltsevCategory_majorityVarietyModelCat.{u}
      ((isMaltsevCategory_iff _).mpr
        (hImp (Variety.ModelCat.{0, 0, u} majorityVarietyObj)
          (holdsIn_majorityVariety_of_forall_twoRow_isAntiTrivial hn M hanti)))

/-- **Proposition 2.5** (`proposition: mal-maj lex division`): given integers `n ≥ 3`, `m ≥ 0`,
`k > 0` and an extended matrix `M : ExtendedMatrix n m k`, either `M` $\mathrm{lex}$-implies
`ExtendedMatrix.maltsev` or `strongMajorityMatrix n` $\mathrm{lex}$-implies `M`, and these two
implications cannot occur simultaneously. -/
theorem mal_or_strongMajority_impliesLex {n m k : ℕ} (hn : 3 ≤ n) (M : ExtendedMatrix n m k) :
    (M.ImpliesLex.{u} ExtendedMatrix.maltsev ∨ (strongMajorityMatrix n).ImpliesLex.{u} M) ∧
      ¬ (M.ImpliesLex.{u} ExtendedMatrix.maltsev ∧ (strongMajorityMatrix n).ImpliesLex.{u} M) := by
  have hMn_not_mal : ¬ (strongMajorityMatrix n).ImpliesLex.{u} ExtendedMatrix.maltsev := by
    rw [not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial (by omega)]
    intro i j
    rw [ExtendedMatrix.isAntiTrivial_iff_hasRightColInLeft, ExtendedMatrix.hasRightColInLeft_iff]
    obtain ⟨c, hci, hcj⟩ := exists_zero_col_pair (by omega) i j
    refine ⟨c, fun a ↦ ?_⟩
    fin_cases a
    · exact hci
    · exact hcj
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ hMn_not_mal (h2.trans h1)⟩
  by_cases hMal : M.ImpliesLex.{u} ExtendedMatrix.maltsev
  · exact Or.inl hMal
  · refine Or.inr fun C _ _ hMn ↦ ?_
    have hanti : ∀ i j : Fin n, (M.twoRow i j).IsAntiTrivial.{u} :=
      (not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial (by omega) M).mp hMal
    have hPropMn : HasStrongMajorityProperty n C :=
      (hasStrongMajorityProperty_iff_holdsIn hn C).mpr hMn
    rw [M.holdsIn_iff]
    intro X R r _ S f hr
    refine hPropMn r (M.interpRightCol f) fun i j ↦ ?_
    obtain ⟨l, hl⟩ := (M.twoRow i j).isAntiTrivial_iff_hasRightColInLeft.mp (hanti i j)
    have h0 : M.left i l = M.right i := by
      simpa only [ExtendedMatrix.twoRow_left_zero, ExtendedMatrix.twoRow_right_zero] using hl 0
    have h1 : M.left j l = M.right j := by
      simpa only [ExtendedMatrix.twoRow_left_one, ExtendedMatrix.twoRow_right_one] using hl 1
    have hproj : M.interpRightCol f ≫ piTwo X i j = M.interpLeftCol f l ≫ piTwo X i j := by
      ext
      · simp [h0]
      · simp [h1]
    rw [hproj]
    exact (hr l).comp_right (piTwo X i j)

end Papers.arxiv_2401_06414
