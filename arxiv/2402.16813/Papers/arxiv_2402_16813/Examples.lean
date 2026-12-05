module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Dalkiran and Murad Özkoç, "On
   e*-topological Rings", arXiv:2402.16813 (2024-02-26), https://arxiv.org/abs/2402.16813.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16813.Defs

/-!
# Finite Separation Examples for e*-Topological Rings

This module constructs the four-element finite non-unital commutative ring
`Papers.arxiv_2402_16813.TwoMulZModFour` on $\{0, 1, 2, 3\} \cong \mathbb{Z}/4\mathbb{Z}$ with
addition modulo $4$, multiplication $(x, y) \mapsto 2xy \pmod 4$, and the chain topology
$\{\emptyset, \{0\}, \{0, 1\}, \{0, 1, 2, 3\}\}$, and formalizes the separation examples from
Sections 3 and 4 of Can Dalkiran and Murad Özkoç, *On $e^*$-topological Rings*
(`arXiv:2402.16813`, 2024-02-26):

1. **Classification of open, closed, $\beta$-open, and $e^*$-open subsets**:
   - `Papers.arxiv_2402_16813.isOpen_twoMulZModFour_iff`: open subsets are
     $\emptyset, \{0\}, \{0, 1\}, \mathrm{univ}$.
   - `Papers.arxiv_2402_16813.isClosed_twoMulZModFour_iff`: closed subsets are
     $\emptyset, \{2, 3\}, \{1, 2, 3\}, \mathrm{univ}$.
   - `Papers.arxiv_2402_16813.isEStarOpen_twoMulZModFour`: every subset is $e^*$-open
     (and hence every subset is $e^*$-closed, with `eStarClosure s = s`).
   - `Papers.arxiv_2402_16813.isBetaOpen_twoMulZModFour_iff`: a subset is $\beta$-open if and
     only if it is empty or contains $0$ (exactly the nine subsets containing $0$, together with
     $\emptyset$).
2. **Strict separation of $e^*$-topological rings from $\beta$-topological rings**:
   `Papers.arxiv_2402_16813.isEStarTopologicalRing_twoMulZModFour` and
   `Papers.arxiv_2402_16813.not_isBetaTopologicalRing_twoMulZModFour` prove that `TwoMulZModFour`
   is an $e^*$-topological ring that fails to be a $\beta$-topological ring.
3. **Failure of the converse inclusion $\overline{A + B} \subseteq e^*\text{-}\mathrm{cl}(A) +
   e^*\text{-}\mathrm{cl}(B)$**:
   for $A = \{0\}$ and $B = \{2\}$, `Papers.arxiv_2402_16813.closure_add_twoMulZModFour_example`
   shows $\overline{\{0\} + \{2\}} = \{2, 3\}$,
   `Papers.arxiv_2402_16813.eStarClosure_add_eStarClosure_twoMulZModFour_example` shows
   $e^*\text{-}\mathrm{cl}(\{0\}) + e^*\text{-}\mathrm{cl}(\{2\}) = \{2\}$, and
   `Papers.arxiv_2402_16813.not_closure_add_subset_eStarClosure_add_twoMulZModFour` concludes
   $\overline{\{0\} + \{2\}} \not\subseteq e^*\text{-}\mathrm{cl}(\{0\}) +
   e^*\text{-}\mathrm{cl}(\{2\})$.

## Main declarations

- `Papers.arxiv_2402_16813.TwoMulZModFour`, `Papers.arxiv_2402_16813.TwoMulZModFour.toFin`,
  `Papers.arxiv_2402_16813.TwoMulZModFour.ofFin`,
  `Papers.arxiv_2402_16813.TwoMulZModFour.equivFin`:
  four-element non-unital commutative ring with chain topology `fin4ChainTopology`.
- `Papers.arxiv_2402_16813.isOpen_twoMulZModFour_iff`,
  `Papers.arxiv_2402_16813.isClosed_twoMulZModFour_iff`:
  classification of open and closed subsets of `TwoMulZModFour`.
- `Papers.arxiv_2402_16813.isEStarOpen_twoMulZModFour`,
  `Papers.arxiv_2402_16813.isEStarClosed_twoMulZModFour`,
  `Papers.arxiv_2402_16813.eStarClosure_twoMulZModFour`: every subset of `TwoMulZModFour` is
  $e^*$-open and $e^*$-closed.
- `Papers.arxiv_2402_16813.isBetaOpen_twoMulZModFour_iff`: classification of $\beta$-open subsets
  of `TwoMulZModFour`.
- `Papers.arxiv_2402_16813.isEStarTopologicalRing_twoMulZModFour`,
  `Papers.arxiv_2402_16813.not_isBetaTopologicalRing_twoMulZModFour`: strict separation of
  `IsEStarTopologicalRing` from `IsBetaTopologicalRing`.
- `Papers.arxiv_2402_16813.closure_add_twoMulZModFour_example`,
  `Papers.arxiv_2402_16813.eStarClosure_add_eStarClosure_twoMulZModFour_example`,
  `Papers.arxiv_2402_16813.not_closure_add_subset_eStarClosure_add_twoMulZModFour`: counterexample
  to the converse closure-sum inclusion.

## Source correspondence

- Source file: `main.tex` (`arXiv:2402.16813`, 2024-02-26).
- Section 3 (Remark 3.2 & Example 3.3, L143–180):
  `Papers.arxiv_2402_16813.TwoMulZModFour`,
  `Papers.arxiv_2402_16813.isOpen_twoMulZModFour_iff`,
  `Papers.arxiv_2402_16813.isClosed_twoMulZModFour_iff`,
  `Papers.arxiv_2402_16813.isEStarOpen_twoMulZModFour`,
  `Papers.arxiv_2402_16813.isBetaOpen_twoMulZModFour_iff`,
  `Papers.arxiv_2402_16813.isEStarTopologicalRing_twoMulZModFour`,
  `Papers.arxiv_2402_16813.not_isBetaTopologicalRing_twoMulZModFour`.
- Section 4 (Remark 4.12 & Example 4.13, L675–710):
  `Papers.arxiv_2402_16813.closure_add_twoMulZModFour_example`,
  `Papers.arxiv_2402_16813.eStarClosure_add_eStarClosure_twoMulZModFour_example`,
  `Papers.arxiv_2402_16813.not_closure_add_subset_eStarClosure_add_twoMulZModFour`.
-/

@[expose] public section

namespace Papers.arxiv_2402_16813

open Set TopologicalSpace
open scoped Pointwise

section TwoMulZModFour

/-- The four-element non-unital commutative ring $\{0, 1, 2, 3\} \cong \mathbb{Z}/4\mathbb{Z}$
with addition modulo $4$, multiplication $(x, y) \mapsto 2xy \pmod 4$, and the chain topology
$\{\emptyset, \{0\}, \{0, 1\}, \{0, 1, 2, 3\}\}$. -/
def TwoMulZModFour : Type := WithTopology (Fin 4) fin4ChainTopology

namespace TwoMulZModFour

/-- Underlying element of `Fin 4` of an element of `TwoMulZModFour`. -/
def toFin (x : TwoMulZModFour) : Fin 4 := WithTopology.ofTopology x

/-- Constructor from `Fin 4` into `TwoMulZModFour`. -/
def ofFin (x : Fin 4) : TwoMulZModFour := WithTopology.toTopology fin4ChainTopology x

/-- Definitional unfolding of `TwoMulZModFour.toFin`. -/
lemma toFin_def (x : TwoMulZModFour) : toFin x = WithTopology.ofTopology x := rfl

/-- Definitional unfolding of `TwoMulZModFour.ofFin`. -/
lemma ofFin_def (x : Fin 4) : ofFin x = WithTopology.toTopology fin4ChainTopology x := rfl

/-- Left inverse cancellation for `toFin ∘ ofFin`. -/
@[simp, grind =]
lemma toFin_ofFin (x : Fin 4) : toFin (ofFin x) = x := rfl

/-- Right inverse cancellation for `ofFin ∘ toFin`. -/
@[simp, grind =]
lemma ofFin_toFin (x : TwoMulZModFour) : ofFin (toFin x) = x := rfl

/-- Injectivity of `TwoMulZModFour.toFin`. -/
lemma toFin_injective : Function.Injective toFin :=
  WithTopology.ofTopology_injective fin4ChainTopology

/-- Surjectivity of `TwoMulZModFour.toFin`. -/
lemma toFin_surjective : Function.Surjective toFin :=
  WithTopology.ofTopology_surjective fin4ChainTopology

/-- Injectivity of `TwoMulZModFour.ofFin`. -/
lemma ofFin_injective : Function.Injective ofFin :=
  WithTopology.toTopology_injective fin4ChainTopology

/-- Surjectivity of `TwoMulZModFour.ofFin`. -/
lemma ofFin_surjective : Function.Surjective ofFin :=
  WithTopology.toTopology_surjective fin4ChainTopology

/-- Extensionality of elements in `TwoMulZModFour` via `toFin`. -/
@[ext]
lemma ext {x y : TwoMulZModFour} (h : toFin x = toFin y) : x = y :=
  toFin_injective h

/-- Equivalence between `TwoMulZModFour` and `Fin 4`. -/
def equivFin : TwoMulZModFour ≃ Fin 4 where
  toFun := toFin
  invFun := ofFin
  left_inv := ofFin_toFin
  right_inv := toFin_ofFin

/-- Forward application of `TwoMulZModFour.equivFin`. -/
@[simp]
lemma equivFin_apply (x : TwoMulZModFour) : equivFin x = toFin x := rfl

/-- Inverse application of `TwoMulZModFour.equivFin`. -/
@[simp]
lemma equivFin_symm_apply (x : Fin 4) : equivFin.symm x = ofFin x := rfl

/-- Chain topology on `TwoMulZModFour` transferred from `fin4ChainTopology`. -/
instance instTopologicalSpace : TopologicalSpace TwoMulZModFour :=
  inferInstanceAs (TopologicalSpace (WithTopology (Fin 4) fin4ChainTopology))

/-- Fintype instance on `TwoMulZModFour`. -/
instance instFintype : Fintype TwoMulZModFour :=
  inferInstanceAs (Fintype (WithTopology (Fin 4) fin4ChainTopology))

/-- Decidable equality on `TwoMulZModFour`. -/
instance instDecidableEq : DecidableEq TwoMulZModFour :=
  inferInstanceAs (DecidableEq (WithTopology (Fin 4) fin4ChainTopology))

/-- Natural-number literal `1` on `TwoMulZModFour`. -/
instance instOfNatOne : OfNat TwoMulZModFour 1 := ⟨ofFin 1⟩

/-- Natural-number literal `2` on `TwoMulZModFour`. -/
instance instOfNatTwo : OfNat TwoMulZModFour 2 := ⟨ofFin 2⟩

/-- Natural-number literal `3` on `TwoMulZModFour`. -/
instance instOfNatThree : OfNat TwoMulZModFour 3 := ⟨ofFin 3⟩

/-- Non-unital commutative ring structure on `TwoMulZModFour` with addition modulo $4$ and
multiplication $(x, y) \mapsto 2xy \pmod 4$. -/
instance instNonUnitalCommRing : NonUnitalCommRing TwoMulZModFour where
  add x y := ofFin (toFin x + toFin y)
  add_assoc x y z := ext <| by
    change (toFin x + toFin y) + toFin z = toFin x + (toFin y + toFin z)
    exact add_assoc _ _ _
  zero := ofFin 0
  zero_add x := ext <| by
    change (0 : Fin 4) + toFin x = toFin x
    exact zero_add _
  add_zero x := ext <| by
    change toFin x + (0 : Fin 4) = toFin x
    exact add_zero _
  nsmul n x := ofFin (n • toFin x)
  nsmul_zero x := ext <| by
    change (0 : ℕ) • toFin x = 0
    exact zero_nsmul _
  nsmul_succ n x := ext <| by
    change (n + 1) • toFin x = n • toFin x + toFin x
    exact succ_nsmul _ _
  neg x := ofFin (-toFin x)
  sub x y := ofFin (toFin x - toFin y)
  sub_eq_add_neg x y := ext <| by
    change toFin x - toFin y = toFin x + -toFin y
    exact sub_eq_add_neg _ _
  zsmul z x := ofFin (z • toFin x)
  zsmul_zero' x := ext <| by
    change (0 : ℤ) • toFin x = 0
    exact zero_zsmul _
  zsmul_succ' n x := ext <| by
    change ((n : ℤ) + 1) • toFin x = (n : ℤ) • toFin x + toFin x
    exact SubNegMonoid.zsmul_succ' n (toFin x)
  zsmul_neg' n x := ext <| by
    change (Int.negSucc n) • toFin x = -((n + 1 : ℕ) • toFin x)
    exact SubNegMonoid.zsmul_neg' n (toFin x)
  neg_add_cancel x := ext <| by
    change -toFin x + toFin x = (0 : Fin 4)
    exact neg_add_cancel _
  add_comm x y := ext <| by
    change toFin x + toFin y = toFin y + toFin x
    exact add_comm _ _
  mul x y := ofFin ((2 : Fin 4) * toFin x * toFin y)
  zero_mul x := ext <| by
    change (2 : Fin 4) * 0 * toFin x = 0
    simp only [mul_zero, zero_mul]
  mul_zero x := ext <| by
    change (2 : Fin 4) * toFin x * 0 = 0
    simp only [mul_zero]
  left_distrib x y z := ext <| by
    change (2 : Fin 4) * toFin x * (toFin y + toFin z) =
      (2 : Fin 4) * toFin x * toFin y + (2 : Fin 4) * toFin x * toFin z
    simp only [mul_add]
  right_distrib x y z := ext <| by
    change (2 : Fin 4) * (toFin x + toFin y) * toFin z =
      (2 : Fin 4) * toFin x * toFin z + (2 : Fin 4) * toFin y * toFin z
    simp only [mul_add, add_mul]
  mul_assoc x y z := ext <| by
    change (2 : Fin 4) * ((2 : Fin 4) * toFin x * toFin y) * toFin z =
      (2 : Fin 4) * toFin x * ((2 : Fin 4) * toFin y * toFin z)
    have h22 : (2 : Fin 4) * 2 = 0 := rfl
    have hl : (2 : Fin 4) * ((2 : Fin 4) * toFin x * toFin y) * toFin z = 0 := by
      calc (2 : Fin 4) * ((2 : Fin 4) * toFin x * toFin y) * toFin z
          = (2 : Fin 4) * ((2 : Fin 4) * (toFin x * (toFin y * toFin z))) := by
              simp only [mul_assoc]
        _ = (2 : Fin 4) * 2 * (toFin x * (toFin y * toFin z)) := by rw [← mul_assoc]
        _ = 0 := by rw [h22, zero_mul]
    have hr : (2 : Fin 4) * toFin x * ((2 : Fin 4) * toFin y * toFin z) = 0 := by
      calc (2 : Fin 4) * toFin x * ((2 : Fin 4) * toFin y * toFin z)
          = (2 : Fin 4) * (toFin x * ((2 : Fin 4) * (toFin y * toFin z))) := by
              simp only [mul_assoc]
        _ = (2 : Fin 4) * ((2 : Fin 4) * (toFin x * (toFin y * toFin z))) := by
              rw [mul_left_comm (toFin x) (2 : Fin 4)]
        _ = (2 : Fin 4) * 2 * (toFin x * (toFin y * toFin z)) := by rw [← mul_assoc]
        _ = 0 := by rw [h22, zero_mul]
    exact hl.trans hr.symm
  mul_comm x y := ext <| by
    change (2 : Fin 4) * toFin x * toFin y = (2 : Fin 4) * toFin y * toFin x
    rw [mul_assoc (2 : Fin 4), mul_comm (toFin x) (toFin y), ← mul_assoc]

/-- Preservation of `0` under `TwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_zero : toFin (0 : TwoMulZModFour) = 0 := rfl

/-- Preservation of `1` under `TwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_one : toFin (1 : TwoMulZModFour) = 1 := rfl

/-- Preservation of `2` under `TwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_two : toFin (2 : TwoMulZModFour) = 2 := rfl

/-- Preservation of `3` under `TwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_three : toFin (3 : TwoMulZModFour) = 3 := rfl

/-- Additivity of `TwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_add (x y : TwoMulZModFour) : toFin (x + y) = toFin x + toFin y := rfl

/-- Negation preservation for `TwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_neg (x : TwoMulZModFour) : toFin (-x) = -toFin x := rfl

/-- Subtraction preservation for `TwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_sub (x y : TwoMulZModFour) : toFin (x - y) = toFin x - toFin y := rfl

/-- Multiplicative image under `TwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_mul (x y : TwoMulZModFour) : toFin (x * y) = (2 : Fin 4) * toFin x * toFin y := rfl

/-- Nontriviality of `TwoMulZModFour` ($0 \ne 1$). -/
instance instNontrivial : Nontrivial TwoMulZModFour :=
  ⟨⟨0, 1, fun h ↦ by
    have h01 : (0 : Fin 4) = 1 := congrArg toFin h
    exact absurd h01 (by decide)⟩⟩

/-- Every element of `TwoMulZModFour` is `0`, `1`, `2`, or `3`. -/
lemma eq_cases (x : TwoMulZModFour) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hx : toFin x = 0 ∨ toFin x = 1 ∨ toFin x = 2 ∨ toFin x = 3 := by
    generalize ha : toFin x = a
    fin_cases a <;> simp
  rcases hx with h | h | h | h
  · exact Or.inl (ext h)
  · exact Or.inr (Or.inl (ext h))
  · exact Or.inr (Or.inr (Or.inl (ext h)))
  · exact Or.inr (Or.inr (Or.inr (ext h)))

end TwoMulZModFour

end TwoMulZModFour

section Classification

private lemma twoMulZModFour_ne_zero_one : (0 : TwoMulZModFour) ≠ 1 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

private lemma twoMulZModFour_ne_zero_two : (0 : TwoMulZModFour) ≠ 2 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

private lemma twoMulZModFour_ne_zero_three : (0 : TwoMulZModFour) ≠ 3 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

private lemma twoMulZModFour_ne_one_two : (1 : TwoMulZModFour) ≠ 2 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

private lemma twoMulZModFour_ne_one_three : (1 : TwoMulZModFour) ≠ 3 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

private lemma twoMulZModFour_ne_two_three : (2 : TwoMulZModFour) ≠ 3 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

/-- A subset of `TwoMulZModFour` is open if and only if it is one of
`∅`, `{0}`, `{0, 1}`, or `Set.univ`. -/
@[grind =]
theorem isOpen_twoMulZModFour_iff {s : Set TwoMulZModFour} :
    IsOpen s ↔ s = ∅ ∨ s = {0} ∨ s = {0, 1} ∨ s = Set.univ := by
  let s' : Set (WithTopology (Fin 4) fin4ChainTopology) := s
  have hopen : IsOpen s ↔ IsOpen s' := Iff.rfl
  rw [hopen, WithTopology.isOpen_iff, isOpen_fin4ChainTopology_iff]
  have hpre : ∀ t : Set (Fin 4),
      (WithTopology.toTopology fin4ChainTopology ⁻¹' s' = t) ↔
      s = TwoMulZModFour.ofFin '' t := by
    intro t
    constructor
    · intro h
      ext x
      have hx : x ∈ s ↔ TwoMulZModFour.toFin x ∈ t := by
        rw [← h]
        rfl
      rw [hx]
      constructor
      · intro hxt
        exact ⟨TwoMulZModFour.toFin x, hxt, TwoMulZModFour.ofFin_toFin x⟩
      · rintro ⟨a, hat, rfl⟩
        simpa only [TwoMulZModFour.toFin_ofFin] using hat
    · rintro rfl
      ext a
      simp only [s']
      constructor
      · rintro ⟨b, hb, hba⟩
        have hab : b = a := TwoMulZModFour.ofFin_injective hba
        exact hab ▸ hb
      · intro ha
        exact ⟨a, ha, rfl⟩
  rw [hpre ∅, hpre {0}, hpre {0, 1}, hpre Set.univ]
  have himg_empty : TwoMulZModFour.ofFin '' (∅ : Set (Fin 4)) = ∅ := image_empty _
  have himg_zero : TwoMulZModFour.ofFin '' ({0} : Set (Fin 4)) = {0} := by
    ext x; simp [TwoMulZModFour.ext_iff]
  have himg_zero_one : TwoMulZModFour.ofFin '' ({0, 1} : Set (Fin 4)) = {0, 1} := by
    ext x; simp [TwoMulZModFour.ext_iff]
  have himg_univ : TwoMulZModFour.ofFin '' (Set.univ : Set (Fin 4)) = Set.univ :=
    TwoMulZModFour.ofFin_surjective.range_eq ▸ image_univ
  rw [himg_empty, himg_zero, himg_zero_one, himg_univ]

/-- A subset of `TwoMulZModFour` is closed if and only if it is one of
`∅`, `{2, 3}`, `{1, 2, 3}`, or `Set.univ`. -/
@[grind =]
theorem isClosed_twoMulZModFour_iff {s : Set TwoMulZModFour} :
    IsClosed s ↔ s = ∅ ∨ s = {2, 3} ∨ s = {1, 2, 3} ∨ s = Set.univ := by
  rw [← isOpen_compl_iff, isOpen_twoMulZModFour_iff]
  have h0c : (sᶜ = ({0} : Set TwoMulZModFour)) ↔ s = {1, 2, 3} := by
    rw [← compl_inj_iff, compl_compl]
    constructor <;> intro h <;> rw [h] <;> ext x <;>
      rcases TwoMulZModFour.eq_cases x with rfl | rfl | rfl | rfl <;>
      simp [twoMulZModFour_ne_zero_one, twoMulZModFour_ne_zero_two, twoMulZModFour_ne_zero_three,
        twoMulZModFour_ne_zero_one.symm, twoMulZModFour_ne_zero_two.symm,
        twoMulZModFour_ne_zero_three.symm]
  have h01c : (sᶜ = ({0, 1} : Set TwoMulZModFour)) ↔ s = {2, 3} := by
    rw [← compl_inj_iff, compl_compl]
    constructor <;> intro h <;> rw [h] <;> ext x <;>
      rcases TwoMulZModFour.eq_cases x with rfl | rfl | rfl | rfl <;>
      simp [twoMulZModFour_ne_zero_one, twoMulZModFour_ne_zero_two, twoMulZModFour_ne_zero_three,
        twoMulZModFour_ne_one_two, twoMulZModFour_ne_one_three,
        twoMulZModFour_ne_zero_two.symm, twoMulZModFour_ne_zero_three.symm,
        twoMulZModFour_ne_one_two.symm, twoMulZModFour_ne_one_three.symm]
  rw [compl_empty_iff, h0c, h01c, compl_univ_iff]
  tauto

private lemma closure_eq_univ_of_zero_mem {s : Set TwoMulZModFour}
    (h0s : (0 : TwoMulZModFour) ∈ s) : closure s = Set.univ := by
  rcases isClosed_twoMulZModFour_iff.mp (isClosed_closure : IsClosed (closure s)) with
    h | h | h | h
  · exact False.elim (by
      have h0 : (0 : TwoMulZModFour) ∈ closure s := subset_closure h0s
      rw [h] at h0
      exact h0)
  · have h0 : (0 : TwoMulZModFour) ∈ ({2, 3} : Set TwoMulZModFour) := h ▸ subset_closure h0s
    rcases h0 with h02 | h03
    · exact False.elim (twoMulZModFour_ne_zero_two h02)
    · exact False.elim (twoMulZModFour_ne_zero_three h03)
  · have h0 : (0 : TwoMulZModFour) ∈ ({1, 2, 3} : Set TwoMulZModFour) := h ▸ subset_closure h0s
    rcases h0 with h01 | h02 | h03
    · exact False.elim (twoMulZModFour_ne_zero_one h01)
    · exact False.elim (twoMulZModFour_ne_zero_two h02)
    · exact False.elim (twoMulZModFour_ne_zero_three h03)
  · exact h

private lemma eq_empty_or_univ_of_isRegularOpen_twoMulZModFour
    {U : Set TwoMulZModFour} (hU : IsRegularOpen U) :
    U = ∅ ∨ U = Set.univ := by
  rcases isOpen_twoMulZModFour_iff.mp hU.isOpen with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · have hcl : closure ({0} : Set TwoMulZModFour) = Set.univ :=
      closure_eq_univ_of_zero_mem (rfl : (0 : TwoMulZModFour) ∈ ({0} : Set TwoMulZModFour))
    have hint := hU.interior_closure
    rw [hcl, interior_univ] at hint
    have h2 : (2 : TwoMulZModFour) ∈ ({0} : Set TwoMulZModFour) := hint ▸ Set.mem_univ 2
    exact False.elim (twoMulZModFour_ne_zero_two h2.symm)
  · have hcl : closure ({0, 1} : Set TwoMulZModFour) = Set.univ :=
      closure_eq_univ_of_zero_mem
        (Or.inl rfl : (0 : TwoMulZModFour) ∈ ({0, 1} : Set TwoMulZModFour))
    have hint := hU.interior_closure
    rw [hcl, interior_univ] at hint
    have h2 : (2 : TwoMulZModFour) ∈ ({0, 1} : Set TwoMulZModFour) := hint ▸ Set.mem_univ 2
    rcases h2 with h20 | h21
    · exact False.elim (twoMulZModFour_ne_zero_two h20.symm)
    · exact False.elim (twoMulZModFour_ne_one_two h21.symm)
  · exact Or.inr rfl

/-- Every subset of `TwoMulZModFour` is $e^*$-open. -/
theorem isEStarOpen_twoMulZModFour (s : Set TwoMulZModFour) : IsEStarOpen s := by
  rcases eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · exact isEStarOpen_empty
  · have hdc : deltaClosure s = Set.univ := by
      refine eq_univ_iff_forall.mpr fun y ↦
        mem_deltaClosure_iff_forall_isRegularOpen.mpr fun U hU hyU ↦ ?_
      rcases eq_empty_or_univ_of_isRegularOpen_twoMulZModFour hU with rfl | rfl
      · exact False.elim hyU
      · exact ⟨x, Set.mem_univ x, hx⟩
    rw [isEStarOpen_iff, hdc, interior_univ, closure_univ]
    exact subset_univ s

/-- Every subset of `TwoMulZModFour` is $e^*$-closed. -/
theorem isEStarClosed_twoMulZModFour (s : Set TwoMulZModFour) : IsEStarClosed s :=
  isEStarClosed_iff.mpr (isEStarOpen_twoMulZModFour sᶜ)

/-- The $e^*$-closure of any subset of `TwoMulZModFour` is itself. -/
@[simp]
theorem eStarClosure_twoMulZModFour (s : Set TwoMulZModFour) : eStarClosure s = s :=
  (isEStarClosed_twoMulZModFour s).eStarClosure_eq

/-- A subset of `TwoMulZModFour` is $\beta$-open if and only if it is empty or contains `0`. -/
theorem isBetaOpen_twoMulZModFour_iff (s : Set TwoMulZModFour) :
    IsBetaOpen s ↔ s = ∅ ∨ (0 : TwoMulZModFour) ∈ s := by
  constructor
  · intro hs
    rcases eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      by_contra h0s
      have hs_sub : s ⊆ ({1, 2, 3} : Set TwoMulZModFour) := by
        intro y hy
        have hyne : y ≠ 0 := fun h ↦ h0s (h ▸ hy)
        rcases TwoMulZModFour.eq_cases y with rfl | rfl | rfl | rfl
        · exact False.elim (hyne rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have h123_closed : IsClosed ({1, 2, 3} : Set TwoMulZModFour) :=
        isClosed_twoMulZModFour_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hcl_sub : closure s ⊆ {1, 2, 3} := closure_minimal hs_sub h123_closed
      have h0_not_cl : (0 : TwoMulZModFour) ∉ closure s := by
        intro h0
        rcases hcl_sub h0 with h01 | h02 | h03
        · exact twoMulZModFour_ne_zero_one h01
        · exact twoMulZModFour_ne_zero_two h02
        · exact twoMulZModFour_ne_zero_three h03
      have hint_empty : interior (closure s) = ∅ := by
        rcases isOpen_twoMulZModFour_iff.mp (isOpen_interior : IsOpen (interior (closure s))) with
          h | h | h | h
        · exact h
        · exact False.elim
            (h0_not_cl (interior_subset
              (h ▸ (rfl : (0 : TwoMulZModFour) ∈ ({0} : Set TwoMulZModFour)))))
        · exact False.elim
            (h0_not_cl (interior_subset
              (h ▸ (Or.inl rfl : (0 : TwoMulZModFour) ∈ ({0, 1} : Set TwoMulZModFour)))))
        · exact False.elim (h0_not_cl (interior_subset (h ▸ Set.mem_univ 0)))
      have hxs : x ∈ closure (interior (closure s)) := isBetaOpen_iff.mp hs hx
      rw [hint_empty, closure_empty] at hxs
      exact hxs
  · rintro (rfl | h0s)
    · exact isBetaOpen_empty
    · have hcl : closure s = Set.univ := closure_eq_univ_of_zero_mem h0s
      rw [isBetaOpen_iff, hcl, interior_univ, closure_univ]
      exact subset_univ s

end Classification

section SeparationWitnesses

/-- The ring `TwoMulZModFour` is an $e^*$-topological ring. -/
theorem isEStarTopologicalRing_twoMulZModFour : IsEStarTopologicalRing TwoMulZModFour := by
  rw [isEStarTopologicalRing_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x y W _ hxy
    refine ⟨{x}, {y}, isEStarOpen_twoMulZModFour _, rfl, isEStarOpen_twoMulZModFour _, rfl, ?_⟩
    simpa only [Set.singleton_add_singleton, Set.singleton_subset_iff] using hxy
  · intro x V _ hx
    refine ⟨{x}, isEStarOpen_twoMulZModFour _, rfl, ?_⟩
    simpa only [Set.neg_singleton, Set.singleton_subset_iff] using hx
  · intro x y W _ hxy
    refine ⟨{x}, {y}, isEStarOpen_twoMulZModFour _, rfl, isEStarOpen_twoMulZModFour _, rfl, ?_⟩
    simpa only [Set.singleton_mul_singleton, Set.singleton_subset_iff] using hxy

/-- The ring `TwoMulZModFour` is not a $\beta$-topological ring: addition fails the
$\beta$-open neighborhood condition at $1 + 3 = 0 \in \{0\}$. -/
theorem not_isBetaTopologicalRing_twoMulZModFour : ¬ IsBetaTopologicalRing TwoMulZModFour := by
  intro h
  have h13 : (1 : TwoMulZModFour) + 3 = 0 := by
    apply TwoMulZModFour.ext
    decide
  have hW : IsOpen ({0} : Set TwoMulZModFour) :=
    isOpen_twoMulZModFour_iff.mpr (Or.inr (Or.inl rfl))
  obtain ⟨U, V, hU, h1U, hV, h3V, hsub⟩ :=
    (isBetaTopologicalRing_iff.mp h).1 1 3 {0} hW (h13 ▸ rfl)
  have h0U : (0 : TwoMulZModFour) ∈ U := by
    rcases (isBetaOpen_twoMulZModFour_iff U).mp hU with rfl | h0U
    · exact False.elim h1U
    · exact h0U
  have h3_mem : (3 : TwoMulZModFour) ∈ U + V := by
    simpa only [zero_add] using Set.add_mem_add h0U h3V
  have h30 : (3 : TwoMulZModFour) = 0 := hsub h3_mem
  exact twoMulZModFour_ne_zero_three h30.symm

end SeparationWitnesses

section ClosureSumCounterexample

/-- In `TwoMulZModFour`, $\overline{\{0\} + \{2\}} = \{2, 3\}$. -/
theorem closure_add_twoMulZModFour_example :
    closure ({(0 : TwoMulZModFour)} + {2} : Set TwoMulZModFour) = {2, 3} := by
  rw [Set.singleton_add_singleton, zero_add]
  refine Subset.antisymm ?_ ?_
  · have h23_closed : IsClosed ({2, 3} : Set TwoMulZModFour) :=
      isClosed_twoMulZModFour_iff.mpr (Or.inr (Or.inl rfl))
    exact closure_minimal (Set.singleton_subset_iff.mpr (Or.inl rfl)) h23_closed
  · rcases isClosed_twoMulZModFour_iff.mp (isClosed_closure :
        IsClosed (closure ({2} : Set TwoMulZModFour))) with h | h | h | h
    · exact False.elim (by
        have h2 : (2 : TwoMulZModFour) ∈ closure ({2} : Set TwoMulZModFour) := subset_closure rfl
        rw [h] at h2
        exact h2)
    · rw [h]
    · rw [h]
      intro x hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rw [h]
      exact subset_univ _

/-- In `TwoMulZModFour`, $e^*\text{-}\mathrm{cl}(\{0\}) + e^*\text{-}\mathrm{cl}(\{2\}) = \{2\}$. -/
theorem eStarClosure_add_eStarClosure_twoMulZModFour_example :
    eStarClosure ({(0 : TwoMulZModFour)}) + eStarClosure {2} = {2} := by
  rw [eStarClosure_twoMulZModFour, eStarClosure_twoMulZModFour, Set.singleton_add_singleton,
    zero_add]

/-- In `TwoMulZModFour`, $\overline{\{0\} + \{2\}} \not\subseteq
e^*\text{-}\mathrm{cl}(\{0\}) + e^*\text{-}\mathrm{cl}(\{2\})$, showing that the converse of
$e^*\text{-}\mathrm{cl}(A) + e^*\text{-}\mathrm{cl}(B) \subseteq \overline{A + B}$ fails in
general for $e^*$-topological rings. -/
theorem not_closure_add_subset_eStarClosure_add_twoMulZModFour :
    ¬ closure ({(0 : TwoMulZModFour)} + {2} : Set TwoMulZModFour) ⊆
      eStarClosure {0} + eStarClosure {2} := by
  rw [closure_add_twoMulZModFour_example, eStarClosure_add_eStarClosure_twoMulZModFour_example]
  intro hsub
  have h32 : (3 : TwoMulZModFour) = 2 := hsub (Or.inr rfl)
  exact twoMulZModFour_ne_two_three h32.symm

end ClosureSumCounterexample

end Papers.arxiv_2402_16813
