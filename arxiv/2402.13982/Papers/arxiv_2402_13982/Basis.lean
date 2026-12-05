module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "Specht
   property for the graded identities of the pair $(M_2(D), sl_2(D))$", arXiv:2402.13982,
   https://arxiv.org/abs/2402.13982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13982.GenericMatrices

/-!
# Canonical Monomial Basis and Finite Basis of Graded Weak Identities for $(M_2(D), sl_2(D))$

Formalization of Section 2 of `main.tex` (lines 140–181 and
line 322): canonical basis indices `GradedPair.BasisIdx`, alternating `z`-lists, quotient
canonicalization ($M = \pm \delta(M)$ modulo $I$), the exact multiplication rule on basis
elements, spanning of $D\langle X\rangle / I$, linear independence and $D$-module basis over
arbitrary commutative rings `D`, completeness of $\{[y_0, y_1], z_0 z_1 z_2 - z_2 z_1 z_0,
y_0 z_0 + z_0 y_0\}$ for $(M_2(D), sl_2(D))$ over infinite integral domains `D`, and a sharpness
counterexample witnessing the necessity of `[Infinite D]` on `ZMod 2`.

## Main declarations

- `GradedPair.IsCanonicalBasisIdx`, `GradedPair.BasisIdx`, `GradedPair.BasisIdx.mk`,
  `GradedPair.BasisIdx.yList`, `GradedPair.BasisIdx.zOddList`, `GradedPair.BasisIdx.zEvenList`,
  `GradedPair.BasisIdx.isPureY`.
- `GradedPair.extractZOdd`, `GradedPair.extractZEven`, `GradedPair.altZList`,
  `GradedPair.toBasisMonomial`, `GradedPair.basisElem`.
- `GradedPair.yListOfWord`, `GradedPair.zListOfWord`, `GradedPair.canonIdx`,
  `GradedPair.canonWordSignExp`, `GradedPair.mk_list_prod_map_ι_eq`,
  `GradedPair.canonMulIdx`, `GradedPair.canonMulSignExp`, `GradedPair.basisElem_mul_basisElem`,
  `GradedPair.span_basisElem_eq_top`.
- `GradedPair.basisIdeal_le_weakId_genPair`, `GradedPair.basisIdeal_le_ker_genMatrixHom`,
  `GradedPair.basisLiftGenMatrixHom`, `GradedPair.monomOfIdx`, `GradedPair.monomOfIdx_injective`,
  `GradedPair.linearIndependent_basisElem`, `GradedPair.weakBasis`,
  `GradedPair.basisElem_injective`, `GradedPair.basisLiftGenMatrixHom_injective`,
  `GradedPair.mem_basisIdeal_iff_genMatrixHom_eq_zero`.
- `GradedPair.basisIdeal_eq_weakId_sl2`, `GradedPair.isWeakConsequence_basisGenerators_iff`,
  `GradedPair.yVar_zero_sq_sub_yVar_zero_mem_weakId_sl2_zmod2`,
  `GradedPair.yVar_zero_sq_sub_yVar_zero_notMem_basisIdeal_zmod2`,
  `GradedPair.basisIdeal_ne_weakId_sl2_zmod2`.

## Source correspondence

- `main.tex` `\label{basisrfa}` (lines 140–145): canonical
  basis monomials `GradedPair.BasisIdx`, `GradedPair.toBasisMonomial`, `GradedPair.basisElem`.
- `main.tex` `\label{span}` (lines 147–153) and line 322:
  quotient canonicalization `GradedPair.mk_list_prod_map_ι_eq`, multiplication law
  `GradedPair.basisElem_mul_basisElem`, and spanning `GradedPair.span_basisElem_eq_top`.
- `main.tex` `Proposition` (lines 154–177): linear independence
  `GradedPair.linearIndependent_basisElem` and $D$-module basis `GradedPair.weakBasis`
  (generalized to every commutative ring `D`).
- `main.tex` `Corollary` (lines 179–181): finite basis
  completeness `GradedPair.basisIdeal_eq_weakId_sl2` and
  `GradedPair.isWeakConsequence_basisGenerators_iff` for $(M_2(D), sl_2(D))$ over an infinite
  integral domain `D`, together with the `ZMod 2` sharpness witness
  `GradedPair.basisIdeal_ne_weakId_sl2_zmod2`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13982

namespace GradedPair

/-! ### 1. Canonical basis index `BasisIdx` and alternating `z`-lists -/

section BasisIndex

/-- Predicate characterizing canonical basis index triples `(ys, cs, ds)`: each component list
is nondecreasing (`List.Pairwise (· ≤ ·)`) and `cs.length` equals `ds.length` or
`ds.length + 1`. -/
def IsCanonicalBasisIdx (r : List ℕ × List ℕ × List ℕ) : Prop :=
  r.1.Pairwise (· ≤ ·) ∧ r.2.1.Pairwise (· ≤ ·) ∧ r.2.2.Pairwise (· ≤ ·) ∧
    (r.2.1.length = r.2.2.length ∨ r.2.1.length = r.2.2.length + 1)

/-- Definitional unfolding of `GradedPair.IsCanonicalBasisIdx`. -/
theorem isCanonicalBasisIdx_def (r : List ℕ × List ℕ × List ℕ) :
    IsCanonicalBasisIdx r = (r.1.Pairwise (· ≤ ·) ∧ r.2.1.Pairwise (· ≤ ·) ∧
      r.2.2.Pairwise (· ≤ ·) ∧ (r.2.1.length = r.2.2.length ∨ r.2.1.length = r.2.2.length + 1)) :=
  rfl

/-- Characterization of `GradedPair.IsCanonicalBasisIdx`. -/
@[simp, grind =] theorem isCanonicalBasisIdx_iff {r : List ℕ × List ℕ × List ℕ} :
    IsCanonicalBasisIdx r ↔ r.1.Pairwise (· ≤ ·) ∧ r.2.1.Pairwise (· ≤ ·) ∧
      r.2.2.Pairwise (· ≤ ·) ∧ (r.2.1.length = r.2.2.length ∨ r.2.1.length = r.2.2.length + 1) :=
  Iff.rfl

/-- Index type for the canonical monomial basis $B$ of $D\langle X\rangle / I$, wrapping a triple
`(yList, zOddList, zEvenList)` satisfying `IsCanonicalBasisIdx`. -/
def BasisIdx : Type := {r : List ℕ × List ℕ × List ℕ // IsCanonicalBasisIdx r}

namespace BasisIdx

/-- Construct a `BasisIdx` from three sorted `ℕ`-lists satisfying the alternating length
invariant. -/
def mk (ys cs ds : List ℕ) (hys : ys.Pairwise (· ≤ ·)) (hcs : cs.Pairwise (· ≤ ·))
    (hds : ds.Pairwise (· ≤ ·)) (hlen : cs.length = ds.length ∨ cs.length = ds.length + 1) :
    BasisIdx :=
  ⟨(ys, cs, ds), hys, hcs, hds, hlen⟩

/-- Nondecreasing list of `y`-variable indices in a canonical basis monomial. -/
def yList (idx : BasisIdx) : List ℕ := idx.1.1

/-- Nondecreasing list of odd-position `z`-variable indices (`z_{i_1}, z_{i_2}, ...`). -/
def zOddList (idx : BasisIdx) : List ℕ := idx.1.2.1

/-- Nondecreasing list of even-position `z`-variable indices (`z_{j_1}, z_{j_2}, ...`). -/
def zEvenList (idx : BasisIdx) : List ℕ := idx.1.2.2

/-- Definitional unfolding of `BasisIdx.yList`. -/
theorem yList_def (idx : BasisIdx) : idx.yList = idx.1.1 := rfl

/-- Definitional unfolding of `BasisIdx.zOddList`. -/
theorem zOddList_def (idx : BasisIdx) : idx.zOddList = idx.1.2.1 := rfl

/-- Definitional unfolding of `BasisIdx.zEvenList`. -/
theorem zEvenList_def (idx : BasisIdx) : idx.zEvenList = idx.1.2.2 := rfl

/-- The `yList` projection of `BasisIdx.mk`. -/
@[simp, grind =] theorem yList_mk (ys cs ds : List ℕ) (hys : ys.Pairwise (· ≤ ·))
    (hcs : cs.Pairwise (· ≤ ·)) (hds : ds.Pairwise (· ≤ ·))
    (hlen : cs.length = ds.length ∨ cs.length = ds.length + 1) :
    (mk ys cs ds hys hcs hds hlen).yList = ys := rfl

/-- The `zOddList` projection of `BasisIdx.mk`. -/
@[simp, grind =] theorem zOddList_mk (ys cs ds : List ℕ) (hys : ys.Pairwise (· ≤ ·))
    (hcs : cs.Pairwise (· ≤ ·)) (hds : ds.Pairwise (· ≤ ·))
    (hlen : cs.length = ds.length ∨ cs.length = ds.length + 1) :
    (mk ys cs ds hys hcs hds hlen).zOddList = cs := rfl

/-- The `zEvenList` projection of `BasisIdx.mk`. -/
@[simp, grind =] theorem zEvenList_mk (ys cs ds : List ℕ) (hys : ys.Pairwise (· ≤ ·))
    (hcs : cs.Pairwise (· ≤ ·)) (hds : ds.Pairwise (· ≤ ·))
    (hlen : cs.length = ds.length ∨ cs.length = ds.length + 1) :
    (mk ys cs ds hys hcs hds hlen).zEvenList = ds := rfl

/-- Two `BasisIdx` values are equal if and only if their three component lists coincide. -/
@[ext] theorem ext {idx₁ idx₂ : BasisIdx} (hy : idx₁.yList = idx₂.yList)
    (hodd : idx₁.zOddList = idx₂.zOddList) (heven : idx₁.zEvenList = idx₂.zEvenList) :
    idx₁ = idx₂ :=
  Subtype.ext (Prod.ext hy (Prod.ext hodd heven))

/-- Canonical empty-word inhabitant `([], [], [])` of `BasisIdx` corresponding to `1`. -/
instance instInhabited : Inhabited BasisIdx :=
  ⟨mk [] [] [] .nil .nil .nil (Or.inl rfl)⟩

/-- Decidable equality on `BasisIdx`. -/
instance instDecidableEq : DecidableEq BasisIdx :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

@[simp] theorem yList_default : (default : BasisIdx).yList = [] := rfl
@[simp] theorem zOddList_default : (default : BasisIdx).zOddList = [] := rfl
@[simp] theorem zEvenList_default : (default : BasisIdx).zEvenList = [] := rfl

/-- `idx.yList` is nondecreasing. -/
theorem yList_pairwise (idx : BasisIdx) : idx.yList.Pairwise (· ≤ ·) := idx.2.1

/-- `idx.zOddList` is nondecreasing. -/
theorem zOddList_pairwise (idx : BasisIdx) : idx.zOddList.Pairwise (· ≤ ·) := idx.2.2.1

/-- `idx.zEvenList` is nondecreasing. -/
theorem zEvenList_pairwise (idx : BasisIdx) : idx.zEvenList.Pairwise (· ≤ ·) := idx.2.2.2.1

/-- Alternating length invariant relating `idx.zOddList` and `idx.zEvenList`. -/
theorem zLength_rel (idx : BasisIdx) :
    idx.zOddList.length = idx.zEvenList.length ∨
      idx.zOddList.length = idx.zEvenList.length + 1 := idx.2.2.2.2

/-- Predicate asserting that `idx : BasisIdx` contains no `z`-variables (`idx.zOddList = []`). -/
def isPureY (idx : BasisIdx) : Prop := idx.zOddList = []

/-- Definitional unfolding of `BasisIdx.isPureY`. -/
theorem isPureY_def (idx : BasisIdx) : idx.isPureY = (idx.zOddList = []) := rfl

/-- Characterization of `BasisIdx.isPureY`. -/
@[simp, grind =] theorem isPureY_iff {idx : BasisIdx} : idx.isPureY ↔ idx.zOddList = [] :=
  Iff.rfl

theorem isPureY_default : (default : BasisIdx).isPureY := rfl

/-- When `idx` is pure in `y` (`idx.zOddList = []`), `idx.zEvenList` is necessarily empty. -/
theorem zEvenList_eq_nil_of_isPureY {idx : BasisIdx} (h : idx.isPureY) :
    idx.zEvenList = [] := by
  have hlen := idx.zLength_rel
  rw [isPureY_iff.mp h, List.length_nil] at hlen
  rcases hlen with h0 | h1
  · exact List.length_eq_zero_iff.mp h0.symm
  · omega

end BasisIdx

mutual
/-- Odd-position `z`-indices (0-based positions `0, 2, 4, ...`) extracted from a `z`-index list. -/
def extractZOdd : List ℕ → List ℕ
  | [] => []
  | x :: xs => x :: extractZEven xs

/-- Even-position `z`-indices (0-based positions `1, 3, 5, ...`) extracted from a `z`-index list. -/
def extractZEven : List ℕ → List ℕ
  | [] => []
  | _ :: xs => extractZOdd xs
end

/-- Definitional unfolding of `GradedPair.extractZOdd`. -/
theorem extractZOdd_def (l : List ℕ) :
    extractZOdd l = match l with | [] => [] | x :: xs => x :: extractZEven xs := by
  cases l <;> rfl

/-- Definitional unfolding of `GradedPair.extractZEven`. -/
theorem extractZEven_def (l : List ℕ) :
    extractZEven l = match l with | [] => [] | _ :: xs => extractZOdd xs := by
  cases l <;> rfl

@[simp, grind =] theorem extractZOdd_nil : extractZOdd [] = [] := rfl
@[simp, grind =] theorem extractZOdd_cons (x : ℕ) (xs : List ℕ) :
    extractZOdd (x :: xs) = x :: extractZEven xs := rfl
@[simp, grind =] theorem extractZEven_nil : extractZEven [] = [] := rfl
@[simp, grind =] theorem extractZEven_cons (x : ℕ) (xs : List ℕ) :
    extractZEven (x :: xs) = extractZOdd xs := rfl

private lemma extractZOdd_and_even_length (zs : List ℕ) :
    (extractZOdd zs).length = (zs.length + 1) / 2 ∧
      (extractZEven zs).length = zs.length / 2 := by
  induction zs with
  | nil => simp
  | cons _ xs ih =>
    simp only [extractZOdd_cons, extractZEven_cons, List.length_cons]
    omega

/-- Length of `extractZOdd zs` equals `(zs.length + 1) / 2`. -/
theorem extractZOdd_length (zs : List ℕ) : (extractZOdd zs).length = (zs.length + 1) / 2 :=
  (extractZOdd_and_even_length zs).1

/-- Length of `extractZEven zs` equals `zs.length / 2`. -/
theorem extractZEven_length (zs : List ℕ) : (extractZEven zs).length = zs.length / 2 :=
  (extractZOdd_and_even_length zs).2

/-- Alternating length invariant for `(extractZOdd zs, extractZEven zs)`. -/
theorem extractZOdd_length_rel (zs : List ℕ) :
    (extractZOdd zs).length = (extractZEven zs).length ∨
      (extractZOdd zs).length = (extractZEven zs).length + 1 := by
  rw [extractZOdd_length, extractZEven_length]
  omega

/-- Total length partition `(extractZOdd zs).length + (extractZEven zs).length = zs.length`. -/
theorem length_extractZOdd_add_extractZEven (zs : List ℕ) :
    (extractZOdd zs).length + (extractZEven zs).length = zs.length := by
  rw [extractZOdd_length, extractZEven_length]
  omega

private lemma extractZ_append_aux (zs₁ zs₂ : List ℕ) :
    (extractZOdd (zs₁ ++ zs₂) = if zs₁.length % 2 = 0 then extractZOdd zs₁ ++ extractZOdd zs₂
        else extractZOdd zs₁ ++ extractZEven zs₂) ∧
      (extractZEven (zs₁ ++ zs₂) = if zs₁.length % 2 = 0 then extractZEven zs₁ ++ extractZEven zs₂
        else extractZEven zs₁ ++ extractZOdd zs₂) := by
  induction zs₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, extractZOdd_cons, extractZEven_cons, List.length_cons]
    rcases ih with ⟨ih₁, ih₂⟩
    by_cases h : xs.length % 2 = 0
    · have h1 : (xs.length + 1) % 2 ≠ 0 := by omega
      simp only [h, h1, ↓reduceIte] at ih₁ ih₂ ⊢
      exact ⟨congrArg (x :: ·) ih₂, ih₁⟩
    · have h1 : (xs.length + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceIte] at ih₁ ih₂ ⊢
      exact ⟨congrArg (x :: ·) ih₂, ih₁⟩

/-- Concatenation law for `extractZOdd`, shifting by the parity of `zs₁.length`. -/
theorem extractZOdd_append (zs₁ zs₂ : List ℕ) :
    extractZOdd (zs₁ ++ zs₂) =
      if zs₁.length % 2 = 0 then extractZOdd zs₁ ++ extractZOdd zs₂
      else extractZOdd zs₁ ++ extractZEven zs₂ :=
  (extractZ_append_aux zs₁ zs₂).1

/-- Concatenation law for `extractZEven`, shifting by the parity of `zs₁.length`. -/
theorem extractZEven_append (zs₁ zs₂ : List ℕ) :
    extractZEven (zs₁ ++ zs₂) =
      if zs₁.length % 2 = 0 then extractZEven zs₁ ++ extractZEven zs₂
      else extractZEven zs₁ ++ extractZOdd zs₂ :=
  (extractZ_append_aux zs₁ zs₂).2

/-- Interleaves `cs` (odd positions) and `ds` (even positions) into `[c₀, d₀, c₁, d₁, ...]`. -/
def altZList : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | c :: _, [] => [c]
  | c :: cs, d :: ds => c :: d :: altZList cs ds

/-- Definitional unfolding of `GradedPair.altZList`. -/
theorem altZList_def (cs ds : List ℕ) :
    altZList cs ds = match cs, ds with
      | [], _ => []
      | c :: _, [] => [c]
      | c :: cs, d :: ds => c :: d :: altZList cs ds := by
  cases cs <;> cases ds <;> rfl

@[simp, grind =] theorem altZList_nil_left (ds : List ℕ) : altZList [] ds = [] := rfl
@[simp, grind =] theorem altZList_cons_nil (c : ℕ) (cs : List ℕ) :
    altZList (c :: cs) [] = [c] := rfl
@[simp, grind =] theorem altZList_cons_cons (c : ℕ) (cs : List ℕ) (d : ℕ) (ds : List ℕ) :
    altZList (c :: cs) (d :: ds) = c :: d :: altZList cs ds := rfl

private lemma extractZ_altZList_aux : ∀ {cs ds : List ℕ},
    (cs.length = ds.length ∨ cs.length = ds.length + 1) →
    extractZOdd (altZList cs ds) = cs ∧ extractZEven (altZList cs ds) = ds := by
  intro cs
  induction cs with
  | nil =>
    intro ds hlen
    have hds : ds = [] := by
      rcases hlen with h | h <;> [exact List.length_eq_zero_iff.mp h.symm; simp at h]
    subst hds; simp
  | cons c cs ih =>
    intro ds hlen
    cases ds with
    | nil =>
      have hcs : cs = [] := by
        rcases hlen with h | h <;> [simp at h; exact List.length_eq_zero_iff.mp (by simpa using h)]
      subst hcs; simp
    | cons d ds =>
      have hlen' : cs.length = ds.length ∨ cs.length = ds.length + 1 := by
        simp only [List.length_cons] at hlen; omega
      obtain ⟨ih₁, ih₂⟩ := ih hlen'
      simp [ih₁, ih₂]

/-- Left inverse property for `extractZOdd` on valid alternating lists `altZList cs ds`. -/
theorem extractZOdd_altZList {cs ds : List ℕ}
    (hlen : cs.length = ds.length ∨ cs.length = ds.length + 1) :
    extractZOdd (altZList cs ds) = cs :=
  (extractZ_altZList_aux hlen).1

/-- Left inverse property for `extractZEven` on valid alternating lists `altZList cs ds`. -/
theorem extractZEven_altZList {cs ds : List ℕ}
    (hlen : cs.length = ds.length ∨ cs.length = ds.length + 1) :
    extractZEven (altZList cs ds) = ds :=
  (extractZ_altZList_aux hlen).2

/-- Reconstructing a list from its odd and even extracts recovers the original list. -/
theorem altZList_extractZ (zs : List ℕ) :
    altZList (extractZOdd zs) (extractZEven zs) = zs := by
  have h : ∀ n (l : List ℕ), l.length ≤ n → altZList (extractZOdd l) (extractZEven l) = l := by
    intro n
    induction n with
    | zero => intro l hl; cases l <;> simp at hl ⊢
    | succ n ih =>
      intro l hl
      rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · simp
      · simp
      · simp only [extractZOdd_cons, extractZEven_cons, altZList_cons_cons]
        rw [ih rest (by simp only [List.length_cons] at hl; omega)]
  exact h zs.length zs le_rfl

/-- `altZList cs ds` is a permutation of `cs ++ ds` under the alternating length invariant. -/
theorem altZList_perm_append {cs ds : List ℕ}
    (hlen : cs.length = ds.length ∨ cs.length = ds.length + 1) :
    List.Perm (altZList cs ds) (cs ++ ds) := by
  induction cs generalizing ds with
  | nil =>
    have hds : ds = [] := by
      rcases hlen with h | h <;> [exact List.length_eq_zero_iff.mp h.symm; simp at h]
    subst hds; simp
  | cons c cs ih =>
    cases ds with
    | nil =>
      have hcs : cs = [] := by
        rcases hlen with h | h <;> [simp at h; exact List.length_eq_zero_iff.mp (by simpa using h)]
      subst hcs; simp
    | cons d ds =>
      have hlen' : cs.length = ds.length ∨ cs.length = ds.length + 1 := by
        simp only [List.length_cons] at hlen; omega
      simp only [altZList_cons_cons, List.cons_append]
      exact (((ih hlen').cons d).trans List.perm_middle.symm).cons c

/-- Length of `altZList cs ds` under the alternating length invariant. -/
theorem altZList_length {cs ds : List ℕ}
    (hlen : cs.length = ds.length ∨ cs.length = ds.length + 1) :
    (altZList cs ds).length = cs.length + ds.length := by
  simpa [List.length_append] using (altZList_perm_append hlen).length_eq

/-- Mapping a function commutes with `altZList`. -/
theorem altZList_map (f : ℕ → ℕ) (cs ds : List ℕ) :
    (altZList cs ds).map f = altZList (cs.map f) (ds.map f) := by
  induction cs generalizing ds with
  | nil => simp
  | cons c cs ih =>
    cases ds with
    | nil => simp
    | cons d ds => simp [ih ds]

/-- Canonical monomial in `FreeAlgebra D (ℕ ⊕ ℕ)` indexed by `idx : BasisIdx`. -/
def toBasisMonomial (D : Type*) [CommSemiring D] (idx : BasisIdx) :
    FreeAlgebra D (ℕ ⊕ ℕ) :=
  (idx.yList.map (yVar D)).prod * ((altZList idx.zOddList idx.zEvenList).map (zVar D)).prod

/-- Definitional unfolding of `GradedPair.toBasisMonomial`. -/
theorem toBasisMonomial_def (D : Type*) [CommSemiring D] (idx : BasisIdx) :
    toBasisMonomial D idx =
      (idx.yList.map (yVar D)).prod * ((altZList idx.zOddList idx.zEvenList).map (zVar D)).prod :=
  rfl

@[simp] theorem toBasisMonomial_default (D : Type*) [CommSemiring D] :
    toBasisMonomial D default = 1 := by
  simp [toBasisMonomial_def]

/-- Every canonical basis monomial `toBasisMonomial D idx` is homogeneous in `freeGrading D`. -/
theorem toBasisMonomial_mem_freeGrading (D : Type*) [CommSemiring D] (idx : BasisIdx) :
    toBasisMonomial D idx ∈
      freeGrading D (((idx.zOddList.length + idx.zEvenList.length : ℕ) : ZMod 2)) := by
  have hy : ∀ ys : List ℕ, (ys.map (yVar D)).prod ∈ freeGrading D 0 := fun ys ↦ by
    induction ys with
    | nil => simpa using SetLike.one_mem_graded (freeGrading D)
    | cons y ys ih =>
      rw [List.map_cons, List.prod_cons]
      exact zero_add (0 : ZMod 2) ▸ SetLike.GradedMul.mul_mem (yVar_mem_freeGrading D y) ih
  have hz : ∀ zs : List ℕ, (zs.map (zVar D)).prod ∈ freeGrading D (zs.length : ZMod 2) :=
    fun zs ↦ by
    induction zs with
    | nil => simpa using SetLike.one_mem_graded (freeGrading D)
    | cons z zs ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact SetLike.GradedMul.mul_mem (zVar_mem_freeGrading D z) ih
  have hz' := hz (altZList idx.zOddList idx.zEvenList)
  rw [altZList_length idx.zLength_rel] at hz'
  rw [toBasisMonomial_def]
  simpa only [zero_add] using SetLike.GradedMul.mul_mem (hy idx.yList) hz'

/-- Canonical image of `toBasisMonomial D idx` in `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal`.
-/
def basisElem (D : Type*) [CommRing D] (idx : BasisIdx) :
    FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal :=
  Ideal.Quotient.mk (basisIdeal D).asIdeal (toBasisMonomial D idx)

/-- Definitional unfolding of `GradedPair.basisElem`. -/
theorem basisElem_def (D : Type*) [CommRing D] (idx : BasisIdx) :
    basisElem D idx = Ideal.Quotient.mk (basisIdeal D).asIdeal (toBasisMonomial D idx) := rfl

@[simp] theorem basisElem_default (D : Type*) [CommRing D] : basisElem D default = 1 := by
  simp [basisElem_def]

end BasisIndex

/-! ### 2. Quotient canonicalization, multiplication rule, and spanning -/

section QuotientCanonicalization

private lemma mk_eq_of_sub_mem {D : Type*} [CommRing D] {a b : FreeAlgebra D (ℕ ⊕ ℕ)}
    (h : a - b ∈ basisIdeal D) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal a = Ideal.Quotient.mk (basisIdeal D).asIdeal b :=
  Ideal.Quotient.eq.mpr (TwoSidedIdeal.mem_asIdeal.mpr h)

/-- Even generators commute in `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal`. -/
theorem mk_yVar_mul_comm (D : Type*) [CommRing D] (i j : ℕ) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal (yVar D i) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal (yVar D j) =
      Ideal.Quotient.mk (basisIdeal D).asIdeal (yVar D j) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal (yVar D i) := by
  simpa only [map_mul] using mk_eq_of_sub_mem (yVar_commutator_mem_basisIdeal D i j)

/-- Even and odd generators anticommute in `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal`:
`yᵢ zⱼ = -(zⱼ yᵢ)`. -/
theorem mk_yVar_mul_zVar (D : Type*) [CommRing D] (i j : ℕ) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal (yVar D i) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D j) =
      -(Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D j) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal (yVar D i)) := by
  have h : yVar D i * zVar D j - -(zVar D j * yVar D i) ∈ basisIdeal D := by
    rw [sub_neg_eq_add]
    exact yVar_zVar_antiComm_mem_basisIdeal D i j
  simpa only [map_mul, map_neg] using mk_eq_of_sub_mem h

/-- Odd and even generators anticommute in `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal`:
`zⱼ yᵢ = -(yᵢ zⱼ)`. -/
theorem mk_zVar_mul_yVar (D : Type*) [CommRing D] (j i : ℕ) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D j) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal (yVar D i) =
      -(Ideal.Quotient.mk (basisIdeal D).asIdeal (yVar D i) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D j)) := by
  have h := congrArg Neg.neg (mk_yVar_mul_zVar D i j)
  simpa only [neg_neg] using h.symm

/-- Odd triples swap outer variables in `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal`:
`zᵢ zⱼ zₖ = zₖ zⱼ zᵢ`. -/
theorem mk_zVar_triple_swap (D : Type*) [CommRing D] (i j k : ℕ) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D i) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D j) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D k) =
      Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D k) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D j) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D i) := by
  simpa only [map_mul] using mk_eq_of_sub_mem (zVar_triple_mem_basisIdeal D i j k)

private lemma mk_yList_perm (D : Type*) [CommRing D] {ys₁ ys₂ : List ℕ} (h : List.Perm ys₁ ys₂) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal ((ys₁.map (yVar D)).prod) =
      Ideal.Quotient.mk (basisIdeal D).asIdeal ((ys₂.map (yVar D)).prod) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, map_mul]; rw [ih]
  | swap x y _ =>
    simp only [List.map_cons, List.prod_cons, map_mul, ← mul_assoc]
    rw [mk_yVar_mul_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma mk_altZList_perm_left (D : Type*) [CommRing D] {cs₁ cs₂ : List ℕ}
    (h : List.Perm cs₁ cs₂) : ∀ {ds : List ℕ},
    (cs₁.length = ds.length ∨ cs₁.length = ds.length + 1) →
    Ideal.Quotient.mk (basisIdeal D).asIdeal (((altZList cs₁ ds).map (zVar D)).prod) =
      Ideal.Quotient.mk (basisIdeal D).asIdeal (((altZList cs₂ ds).map (zVar D)).prod) := by
  induction h with
  | nil => intro _ _; rfl
  | @cons x l₁ l₂ hl ih =>
    intro ds hlen
    cases ds with
    | nil =>
      have hl₁ : l₁ = [] := by
        rcases hlen with h | h <;> [simp at h; exact List.length_eq_zero_iff.mp (by simpa using h)]
      subst hl₁
      have hl₂ : l₂ = [] := List.length_eq_zero_iff.mp hl.length_eq.symm
      subst hl₂; rfl
    | cons d ds =>
      have hlen' : l₁.length = ds.length ∨ l₁.length = ds.length + 1 := by
        simp only [List.length_cons] at hlen; omega
      simp only [altZList_cons_cons, List.map_cons, List.prod_cons, map_mul]
      rw [ih hlen']
  | @swap x y l =>
    intro ds hlen
    rcases ds with _ | ⟨d, ds⟩
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · cases ds with
      | nil =>
        have hl : l = [] := by
          simp only [List.length_cons, List.length_nil] at hlen
          exact List.length_eq_zero_iff.mp (by omega)
        subst hl
        simp only [altZList_cons_cons, altZList_cons_nil, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, map_mul, ← mul_assoc]
        exact mk_zVar_triple_swap D y d x
      | cons d₂ ds =>
        simp only [altZList_cons_cons, List.map_cons, List.prod_cons, map_mul, ← mul_assoc]
        rw [mk_zVar_triple_swap D y d x]
  | trans h₁ _ ih₁ ih₂ =>
    intro ds hlen
    have hlen' : _ := h₁.length_eq ▸ hlen
    exact (ih₁ hlen).trans (ih₂ hlen')

private lemma mk_altZList_perm_right (D : Type*) [CommRing D] {ds₁ ds₂ : List ℕ}
    (h : List.Perm ds₁ ds₂) : ∀ {cs : List ℕ},
    (cs.length = ds₁.length ∨ cs.length = ds₁.length + 1) →
    Ideal.Quotient.mk (basisIdeal D).asIdeal (((altZList cs ds₁).map (zVar D)).prod) =
      Ideal.Quotient.mk (basisIdeal D).asIdeal (((altZList cs ds₂).map (zVar D)).prod) := by
  induction h with
  | nil => intro _ _; rfl
  | @cons d l₁ l₂ _ ih =>
    intro cs hlen
    rcases cs with _ | ⟨c, cs⟩
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · have hlen' : cs.length = l₁.length ∨ cs.length = l₁.length + 1 := by
        simp only [List.length_cons] at hlen; omega
      simp only [altZList_cons_cons, List.map_cons, List.prod_cons, map_mul]
      rw [ih hlen']
  | @swap d₁ d₂ l =>
    intro cs hlen
    rcases cs with _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [altZList_cons_cons, List.map_cons, List.prod_cons, map_mul]
      rw [← mul_assoc (Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D d₂)),
        ← mul_assoc (Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D d₂) *
          Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D c₂)),
        mk_zVar_triple_swap D d₂ c₂ d₁]
      simp only [mul_assoc]
  | trans h₁ _ ih₁ ih₂ =>
    intro cs hlen
    have hlen' : _ := h₁.length_eq ▸ hlen
    exact (ih₁ hlen).trans (ih₂ hlen')

private lemma mk_altZList_perm (D : Type*) [CommRing D] {cs₁ cs₂ ds₁ ds₂ : List ℕ}
    (hc : List.Perm cs₁ cs₂) (hd : List.Perm ds₁ ds₂)
    (hlen : cs₁.length = ds₁.length ∨ cs₁.length = ds₁.length + 1) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal (((altZList cs₁ ds₁).map (zVar D)).prod) =
      Ideal.Quotient.mk (basisIdeal D).asIdeal (((altZList cs₂ ds₂).map (zVar D)).prod) :=
  (mk_altZList_perm_left D hc hlen).trans (mk_altZList_perm_right D hd (hc.length_eq ▸ hlen))

private lemma mk_zVar_mul_yList (D : Type*) [CommRing D] (j : ℕ) (ys : List ℕ) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D j) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal ((ys.map (yVar D)).prod) =
      (-1 : D) ^ ys.length •
        (Ideal.Quotient.mk (basisIdeal D).asIdeal ((ys.map (yVar D)).prod) *
          Ideal.Quotient.mk (basisIdeal D).asIdeal (zVar D j)) := by
  induction ys with
  | nil => simp
  | cons i ys ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ]
    rw [← mul_assoc, mk_zVar_mul_yVar, neg_mul, mul_assoc, ih, Algebra.mul_smul_comm, ← neg_smul,
      ← mul_neg_one ((-1 : D) ^ ys.length), mul_assoc]

private lemma mk_zList_mul_yList (D : Type*) [CommRing D] (zs ys : List ℕ) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal ((zs.map (zVar D)).prod) *
        Ideal.Quotient.mk (basisIdeal D).asIdeal ((ys.map (yVar D)).prod) =
      (-1 : D) ^ (zs.length * ys.length) •
        (Ideal.Quotient.mk (basisIdeal D).asIdeal ((ys.map (yVar D)).prod) *
          Ideal.Quotient.mk (basisIdeal D).asIdeal ((zs.map (zVar D)).prod)) := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons, Nat.succ_mul]
    rw [mul_assoc, ih, Algebra.mul_smul_comm, ← mul_assoc, mk_zVar_mul_yList, smul_mul_assoc,
      smul_smul, ← pow_add, mul_assoc]

/-- Collects the `y`-indices (`Sum.inl i`) appearing in a word `l : List (ℕ ⊕ ℕ)`. -/
def yListOfWord : List (ℕ ⊕ ℕ) → List ℕ
  | [] => []
  | Sum.inl i :: t => i :: yListOfWord t
  | Sum.inr _ :: t => yListOfWord t

/-- Collects the `z`-indices (`Sum.inr j`) appearing in a word `l : List (ℕ ⊕ ℕ)`. -/
def zListOfWord : List (ℕ ⊕ ℕ) → List ℕ
  | [] => []
  | Sum.inl _ :: t => zListOfWord t
  | Sum.inr j :: t => j :: zListOfWord t

/-- Definitional unfolding of `GradedPair.yListOfWord`. -/
theorem yListOfWord_def (l : List (ℕ ⊕ ℕ)) : yListOfWord l = match l with
    | [] => [] | Sum.inl i :: t => i :: yListOfWord t | Sum.inr _ :: t => yListOfWord t := by
  cases l with | nil => rfl | cons x _ => cases x <;> rfl

/-- Definitional unfolding of `GradedPair.zListOfWord`. -/
theorem zListOfWord_def (l : List (ℕ ⊕ ℕ)) : zListOfWord l = match l with
    | [] => [] | Sum.inl _ :: t => zListOfWord t | Sum.inr j :: t => j :: zListOfWord t := by
  cases l with | nil => rfl | cons x _ => cases x <;> rfl

@[simp, grind =] theorem yListOfWord_nil : yListOfWord [] = [] := rfl
@[simp, grind =] theorem yListOfWord_cons_inl (i : ℕ) (t : List (ℕ ⊕ ℕ)) :
    yListOfWord (Sum.inl i :: t) = i :: yListOfWord t := rfl
@[simp, grind =] theorem yListOfWord_cons_inr (j : ℕ) (t : List (ℕ ⊕ ℕ)) :
    yListOfWord (Sum.inr j :: t) = yListOfWord t := rfl
@[simp, grind =] theorem zListOfWord_nil : zListOfWord [] = [] := rfl
@[simp, grind =] theorem zListOfWord_cons_inl (i : ℕ) (t : List (ℕ ⊕ ℕ)) :
    zListOfWord (Sum.inl i :: t) = zListOfWord t := rfl
@[simp, grind =] theorem zListOfWord_cons_inr (j : ℕ) (t : List (ℕ ⊕ ℕ)) :
    zListOfWord (Sum.inr j :: t) = j :: zListOfWord t := rfl

/-- Canonical basis index `δ(l)` associated to a generator word `l : List (ℕ ⊕ ℕ)`. -/
def canonIdx (l : List (ℕ ⊕ ℕ)) : BasisIdx :=
  BasisIdx.mk
    ((yListOfWord l).insertionSort (· ≤ ·))
    ((extractZOdd (zListOfWord l)).insertionSort (· ≤ ·))
    ((extractZEven (zListOfWord l)).insertionSort (· ≤ ·))
    (List.pairwise_insertionSort _ _)
    (List.pairwise_insertionSort _ _)
    (List.pairwise_insertionSort _ _)
    (by simpa [List.length_insertionSort] using extractZOdd_length_rel (zListOfWord l))

/-- Definitional unfolding of `GradedPair.canonIdx`. -/
theorem canonIdx_def (l : List (ℕ ⊕ ℕ)) :
    canonIdx l = BasisIdx.mk
      ((yListOfWord l).insertionSort (· ≤ ·))
      ((extractZOdd (zListOfWord l)).insertionSort (· ≤ ·))
      ((extractZEven (zListOfWord l)).insertionSort (· ≤ ·))
      (List.pairwise_insertionSort _ _)
      (List.pairwise_insertionSort _ _)
      (List.pairwise_insertionSort _ _)
      (by simpa [List.length_insertionSort] using extractZOdd_length_rel (zListOfWord l)) :=
  rfl

/-- Number of `(z, y)` inversions needed to move all `y`-variables to the front of `l`. -/
def canonWordSignExp : List (ℕ ⊕ ℕ) → ℕ
  | [] => 0
  | Sum.inl _ :: t => canonWordSignExp t
  | Sum.inr _ :: t => canonWordSignExp t + (yListOfWord t).length

/-- Definitional unfolding of `GradedPair.canonWordSignExp`. -/
theorem canonWordSignExp_def (l : List (ℕ ⊕ ℕ)) : canonWordSignExp l = match l with
    | [] => 0
    | Sum.inl _ :: t => canonWordSignExp t
    | Sum.inr _ :: t => canonWordSignExp t + (yListOfWord t).length := by
  cases l with | nil => rfl | cons x _ => cases x <;> rfl

@[simp, grind =] theorem canonWordSignExp_nil : canonWordSignExp [] = 0 := rfl
@[simp, grind =] theorem canonWordSignExp_cons_inl (i : ℕ) (t : List (ℕ ⊕ ℕ)) :
    canonWordSignExp (Sum.inl i :: t) = canonWordSignExp t := rfl
@[simp, grind =] theorem canonWordSignExp_cons_inr (j : ℕ) (t : List (ℕ ⊕ ℕ)) :
    canonWordSignExp (Sum.inr j :: t) = canonWordSignExp t + (yListOfWord t).length := rfl

private lemma mk_list_prod_map_ι_separate (D : Type*) [CommRing D] (l : List (ℕ ⊕ ℕ)) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal ((l.map (FreeAlgebra.ι D)).prod) =
      (-1 : D) ^ canonWordSignExp l •
        (Ideal.Quotient.mk (basisIdeal D).asIdeal (((yListOfWord l).map (yVar D)).prod) *
          Ideal.Quotient.mk (basisIdeal D).asIdeal (((zListOfWord l).map (zVar D)).prod)) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih]
    cases x with
    | inl i =>
      rw [← yVar_def, yListOfWord_cons_inl, zListOfWord_cons_inl, canonWordSignExp_cons_inl,
        Algebra.mul_smul_comm, ← mul_assoc]
      simp only [List.map_cons, List.prod_cons, map_mul]
    | inr j =>
      rw [← zVar_def, yListOfWord_cons_inr, zListOfWord_cons_inr, canonWordSignExp_cons_inr,
        Algebra.mul_smul_comm, ← mul_assoc, mk_zVar_mul_yList, smul_mul_assoc, smul_smul,
        ← pow_add, mul_assoc]
      simp only [List.map_cons, List.prod_cons, map_mul]

/-- Word canonicalization in $D\langle X\rangle / I$ ($M = \pm \delta(M)$): every generator word
equals `(-1) ^ canonWordSignExp l • basisElem D (canonIdx l)`. -/
theorem mk_list_prod_map_ι_eq (D : Type*) [CommRing D] (l : List (ℕ ⊕ ℕ)) :
    Ideal.Quotient.mk (basisIdeal D).asIdeal ((l.map (FreeAlgebra.ι D)).prod) =
      (-1 : D) ^ canonWordSignExp l • basisElem D (canonIdx l) := by
  rw [mk_list_prod_map_ι_separate, basisElem_def, toBasisMonomial_def, map_mul]
  congr 2
  · exact mk_yList_perm D (List.perm_insertionSort _ _).symm
  · rw [← altZList_extractZ (zListOfWord l)]
    exact mk_altZList_perm D (List.perm_insertionSort _ _).symm
      (List.perm_insertionSort _ _).symm (extractZOdd_length_rel (zListOfWord l))

/-- Canonical product index of two basis elements `idx₁` and `idx₂` in $D\langle X\rangle / I$. -/
def canonMulIdx (idx₁ idx₂ : BasisIdx) : BasisIdx :=
  let zs := altZList idx₁.zOddList idx₁.zEvenList ++ altZList idx₂.zOddList idx₂.zEvenList
  BasisIdx.mk
    ((idx₁.yList ++ idx₂.yList).insertionSort (· ≤ ·))
    ((extractZOdd zs).insertionSort (· ≤ ·))
    ((extractZEven zs).insertionSort (· ≤ ·))
    (List.pairwise_insertionSort _ _)
    (List.pairwise_insertionSort _ _)
    (List.pairwise_insertionSort _ _)
    (by simpa [List.length_insertionSort] using extractZOdd_length_rel zs)

/-- Definitional unfolding of `GradedPair.canonMulIdx`. -/
theorem canonMulIdx_def (idx₁ idx₂ : BasisIdx) :
    canonMulIdx idx₁ idx₂ =
      let zs := altZList idx₁.zOddList idx₁.zEvenList ++ altZList idx₂.zOddList idx₂.zEvenList
      BasisIdx.mk
        ((idx₁.yList ++ idx₂.yList).insertionSort (· ≤ ·))
        ((extractZOdd zs).insertionSort (· ≤ ·))
        ((extractZEven zs).insertionSort (· ≤ ·))
        (List.pairwise_insertionSort _ _)
        (List.pairwise_insertionSort _ _)
        (List.pairwise_insertionSort _ _)
        (by simpa [List.length_insertionSort] using extractZOdd_length_rel zs) :=
  rfl

/-- Sign exponent `(zLen idx₁) * idx₂.yList.length` produced by multiplying `basisElem D idx₁`
and `basisElem D idx₂`. -/
def canonMulSignExp (idx₁ idx₂ : BasisIdx) : ℕ :=
  (altZList idx₁.zOddList idx₁.zEvenList).length * idx₂.yList.length

/-- Definitional unfolding of `GradedPair.canonMulSignExp`. -/
theorem canonMulSignExp_def (idx₁ idx₂ : BasisIdx) :
    canonMulSignExp idx₁ idx₂ =
      (altZList idx₁.zOddList idx₁.zEvenList).length * idx₂.yList.length :=
  rfl

/-- Explicit length formula for `canonMulSignExp idx₁ idx₂`. -/
theorem canonMulSignExp_eq (idx₁ idx₂ : BasisIdx) :
    canonMulSignExp idx₁ idx₂ =
      (idx₁.zOddList.length + idx₁.zEvenList.length) * idx₂.yList.length := by
  rw [canonMulSignExp_def, altZList_length idx₁.zLength_rel]

/-- Multiplying on the left by a pure-`y` basis element incurs no sign flip. -/
theorem canonMulSignExp_eq_zero_of_pureY {idx₁ : BasisIdx} (h : idx₁.isPureY) (idx₂ : BasisIdx) :
    canonMulSignExp idx₁ idx₂ = 0 := by
  rw [canonMulSignExp_eq, BasisIdx.isPureY_iff.mp h, idx₁.zEvenList_eq_nil_of_isPureY h]
  simp

/-- Multiplying on the right by a pure-`z` basis element incurs no sign flip. -/
theorem canonMulSignExp_eq_zero_of_pureZ (idx₁ : BasisIdx) {idx₂ : BasisIdx}
    (h : idx₂.yList = []) : canonMulSignExp idx₁ idx₂ = 0 := by
  rw [canonMulSignExp_def, h, List.length_nil, mul_zero]

/-- Explicit `yList` of `canonMulIdx idx₁ idx₂`. -/
@[simp] theorem canonMulIdx_yList (idx₁ idx₂ : BasisIdx) :
    (canonMulIdx idx₁ idx₂).yList = (idx₁.yList ++ idx₂.yList).insertionSort (· ≤ ·) := rfl

private lemma altZList_length_mod_two_eq_zero_iff (idx : BasisIdx) :
    (altZList idx.zOddList idx.zEvenList).length % 2 = 0 ↔
      idx.zOddList.length = idx.zEvenList.length := by
  rw [altZList_length idx.zLength_rel]
  rcases idx.zLength_rel with h | h <;> omega

/-- Explicit `zOddList` of `canonMulIdx idx₁ idx₂` when `idx₁` has even `z`-degree. -/
theorem canonMulIdx_zOddList_of_even {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length) (idx₂ : BasisIdx) :
    (canonMulIdx idx₁ idx₂).zOddList =
      (idx₁.zOddList ++ idx₂.zOddList).insertionSort (· ≤ ·) := by
  have hmod : (altZList idx₁.zOddList idx₁.zEvenList).length % 2 = 0 :=
    (altZList_length_mod_two_eq_zero_iff idx₁).mpr h
  simp only [canonMulIdx_def, BasisIdx.zOddList_mk, extractZOdd_append, hmod, ↓reduceIte]
  rw [extractZOdd_altZList idx₁.zLength_rel, extractZOdd_altZList idx₂.zLength_rel]

/-- Explicit `zEvenList` of `canonMulIdx idx₁ idx₂` when `idx₁` has even `z`-degree. -/
theorem canonMulIdx_zEvenList_of_even {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length) (idx₂ : BasisIdx) :
    (canonMulIdx idx₁ idx₂).zEvenList =
      (idx₁.zEvenList ++ idx₂.zEvenList).insertionSort (· ≤ ·) := by
  have hmod : (altZList idx₁.zOddList idx₁.zEvenList).length % 2 = 0 :=
    (altZList_length_mod_two_eq_zero_iff idx₁).mpr h
  simp only [canonMulIdx_def, BasisIdx.zEvenList_mk, extractZEven_append, hmod, ↓reduceIte]
  rw [extractZEven_altZList idx₁.zLength_rel, extractZEven_altZList idx₂.zLength_rel]

/-- Explicit `zOddList` of `canonMulIdx idx₁ idx₂` when `idx₁` has odd `z`-degree. -/
theorem canonMulIdx_zOddList_of_odd {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length + 1) (idx₂ : BasisIdx) :
    (canonMulIdx idx₁ idx₂).zOddList =
      (idx₁.zOddList ++ idx₂.zEvenList).insertionSort (· ≤ ·) := by
  have hmod : (altZList idx₁.zOddList idx₁.zEvenList).length % 2 ≠ 0 := by
    rw [ne_eq, altZList_length_mod_two_eq_zero_iff]; omega
  simp only [canonMulIdx_def, BasisIdx.zOddList_mk, extractZOdd_append, hmod, ↓reduceIte]
  rw [extractZOdd_altZList idx₁.zLength_rel, extractZEven_altZList idx₂.zLength_rel]

/-- Explicit `zEvenList` of `canonMulIdx idx₁ idx₂` when `idx₁` has odd `z`-degree. -/
theorem canonMulIdx_zEvenList_of_odd {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length + 1) (idx₂ : BasisIdx) :
    (canonMulIdx idx₁ idx₂).zEvenList =
      (idx₁.zEvenList ++ idx₂.zOddList).insertionSort (· ≤ ·) := by
  have hmod : (altZList idx₁.zOddList idx₁.zEvenList).length % 2 ≠ 0 := by
    rw [ne_eq, altZList_length_mod_two_eq_zero_iff]; omega
  simp only [canonMulIdx_def, BasisIdx.zEvenList_mk, extractZEven_append, hmod, ↓reduceIte]
  rw [extractZEven_altZList idx₁.zLength_rel, extractZOdd_altZList idx₂.zLength_rel]

/-- Multiplicity of `k` in `(canonMulIdx idx₁ idx₂).yList`. -/
theorem canonMulIdx_yList_count (idx₁ idx₂ : BasisIdx) (k : ℕ) :
    (canonMulIdx idx₁ idx₂).yList.count k = idx₁.yList.count k + idx₂.yList.count k := by
  rw [canonMulIdx_yList, (List.perm_insertionSort _ _).count_eq, List.count_append]

/-- Multiplicity of `k` in `(canonMulIdx idx₁ idx₂).zOddList` when `idx₁` has even `z`-degree. -/
theorem canonMulIdx_zOddList_count_of_even {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length) (idx₂ : BasisIdx) (k : ℕ) :
    (canonMulIdx idx₁ idx₂).zOddList.count k = idx₁.zOddList.count k + idx₂.zOddList.count k := by
  rw [canonMulIdx_zOddList_of_even h, (List.perm_insertionSort _ _).count_eq, List.count_append]

/-- Multiplicity of `k` in `(canonMulIdx idx₁ idx₂).zEvenList` when `idx₁` has even `z`-degree. -/
theorem canonMulIdx_zEvenList_count_of_even {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length) (idx₂ : BasisIdx) (k : ℕ) :
    (canonMulIdx idx₁ idx₂).zEvenList.count k =
      idx₁.zEvenList.count k + idx₂.zEvenList.count k := by
  rw [canonMulIdx_zEvenList_of_even h, (List.perm_insertionSort _ _).count_eq, List.count_append]

/-- Multiplicity of `k` in `(canonMulIdx idx₁ idx₂).zOddList` when `idx₁` has odd `z`-degree. -/
theorem canonMulIdx_zOddList_count_of_odd {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length + 1) (idx₂ : BasisIdx) (k : ℕ) :
    (canonMulIdx idx₁ idx₂).zOddList.count k =
      idx₁.zOddList.count k + idx₂.zEvenList.count k := by
  rw [canonMulIdx_zOddList_of_odd h, (List.perm_insertionSort _ _).count_eq, List.count_append]

/-- Multiplicity of `k` in `(canonMulIdx idx₁ idx₂).zEvenList` when `idx₁` has odd `z`-degree. -/
theorem canonMulIdx_zEvenList_count_of_odd {idx₁ : BasisIdx}
    (h : idx₁.zOddList.length = idx₁.zEvenList.length + 1) (idx₂ : BasisIdx) (k : ℕ) :
    (canonMulIdx idx₁ idx₂).zEvenList.count k =
      idx₁.zEvenList.count k + idx₂.zOddList.count k := by
  rw [canonMulIdx_zEvenList_of_odd h, (List.perm_insertionSort _ _).count_eq, List.count_append]

/-- `canonMulIdx idx₁ idx₂` is pure in `y` if and only if both `idx₁` and `idx₂` are pure in `y`. -/
theorem canonMulIdx_isPureY_iff {idx₁ idx₂ : BasisIdx} :
    (canonMulIdx idx₁ idx₂).isPureY ↔ idx₁.isPureY ∧ idx₂.isPureY := by
  rw [BasisIdx.isPureY_iff, BasisIdx.isPureY_iff, BasisIdx.isPureY_iff]
  rcases idx₁.zLength_rel with h | h
  · rw [canonMulIdx_zOddList_of_even h]
    constructor
    · intro hsort
      have hlen : (idx₁.zOddList ++ idx₂.zOddList).length = 0 := by
        simpa [List.length_insertionSort] using congrArg List.length hsort
      simp only [List.length_append, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at hlen
      exact hlen
    · rintro ⟨h1, h2⟩; simp [h1, h2]
  · rw [canonMulIdx_zOddList_of_odd h]
    constructor
    · intro hsort
      have hlen : (idx₁.zOddList ++ idx₂.zEvenList).length = 0 := by
        simpa [List.length_insertionSort] using congrArg List.length hsort
      simp only [List.length_append, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at hlen
      simp [hlen.1] at h
    · rintro ⟨h1, _⟩; simp [h1] at h

/-- Exact multiplication formula for canonical basis elements in
`FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal`. -/
theorem basisElem_mul_basisElem (D : Type*) [CommRing D] (idx₁ idx₂ : BasisIdx) :
    basisElem D idx₁ * basisElem D idx₂ =
      (-1 : D) ^ canonMulSignExp idx₁ idx₂ • basisElem D (canonMulIdx idx₁ idx₂) := by
  simp only [basisElem_def, toBasisMonomial_def, map_mul]
  let ys₁ := Ideal.Quotient.mk (basisIdeal D).asIdeal ((idx₁.yList.map (yVar D)).prod)
  let zs₁ := Ideal.Quotient.mk (basisIdeal D).asIdeal
    (((altZList idx₁.zOddList idx₁.zEvenList).map (zVar D)).prod)
  let ys₂ := Ideal.Quotient.mk (basisIdeal D).asIdeal ((idx₂.yList.map (yVar D)).prod)
  let zs₂ := Ideal.Quotient.mk (basisIdeal D).asIdeal
    (((altZList idx₂.zOddList idx₂.zEvenList).map (zVar D)).prod)
  calc
    (ys₁ * zs₁) * (ys₂ * zs₂)
      = ys₁ * (zs₁ * ys₂) * zs₂ := by simp only [mul_assoc]
    _ = ys₁ * ((-1 : D) ^ canonMulSignExp idx₁ idx₂ • (ys₂ * zs₁)) * zs₂ := by
          rw [show zs₁ * ys₂ = (-1 : D) ^ canonMulSignExp idx₁ idx₂ • (ys₂ * zs₁) from
            mk_zList_mul_yList D (altZList idx₁.zOddList idx₁.zEvenList) idx₂.yList]
    _ = (-1 : D) ^ canonMulSignExp idx₁ idx₂ • ((ys₁ * ys₂) * (zs₁ * zs₂)) := by
          rw [Algebra.mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    _ = (-1 : D) ^ canonMulSignExp idx₁ idx₂ •
          (Ideal.Quotient.mk (basisIdeal D).asIdeal
              (((canonMulIdx idx₁ idx₂).yList.map (yVar D)).prod) *
            Ideal.Quotient.mk (basisIdeal D).asIdeal
              (((altZList (canonMulIdx idx₁ idx₂).zOddList
                (canonMulIdx idx₁ idx₂).zEvenList).map (zVar D)).prod)) := by
          congr 1; congr 1
          · simp only [ys₁, ys₂, ← map_mul, ← List.prod_append, ← List.map_append]
            exact mk_yList_perm D (List.perm_insertionSort _ _).symm
          · simp only [zs₁, zs₂, ← map_mul, ← List.prod_append, ← List.map_append]
            let zcat := altZList idx₁.zOddList idx₁.zEvenList ++
              altZList idx₂.zOddList idx₂.zEvenList
            change Ideal.Quotient.mk (basisIdeal D).asIdeal ((zcat.map (zVar D)).prod) = _
            conv_lhs => rw [← altZList_extractZ zcat]
            exact mk_altZList_perm D (List.perm_insertionSort _ _).symm
              (List.perm_insertionSort _ _).symm (extractZOdd_length_rel zcat)

/-- Spanning lemma: `basisElem D` spans `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal` as a
`D`-module over every commutative ring `D`. -/
theorem span_basisElem_eq_top (D : Type*) [CommRing D] :
    Submodule.span D (Set.range (basisElem D)) = ⊤ := by
  suffices ∀ f : FreeAlgebra D (ℕ ⊕ ℕ),
      Ideal.Quotient.mk (basisIdeal D).asIdeal f ∈ Submodule.span D (Set.range (basisElem D)) by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact this f
  intro f
  induction f with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, ← Ideal.Quotient.mkₐ_eq_mk D, map_smul, map_one,
      ← basisElem_default D]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨default, rfl⟩)
  | grade1 x =>
    have hx : FreeAlgebra.ι D x = ([x].map (FreeAlgebra.ι D)).prod := by simp
    rw [hx, mk_list_prod_map_ι_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨canonIdx [x], rfl⟩)
  | mul a b ha hb =>
    rw [map_mul]
    generalize Ideal.Quotient.mk (basisIdeal D).asIdeal a = x at ha ⊢
    generalize Ideal.Quotient.mk (basisIdeal D).asIdeal b = y at hb ⊢
    induction ha using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨idx₁, rfl⟩
      induction hb using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨idx₂, rfl⟩
        rw [basisElem_mul_basisElem]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨canonMulIdx idx₁ idx₂, rfl⟩)
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      | smul r _ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h₁
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    | smul r _ _ h₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h₁
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

end QuotientCanonicalization

/-! ### 3. Generic-matrix linear independence and $D$-module basis -/

section LinearIndependenceAndBasis

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma genMatrix_val_inl_eq {D : Type*} [CommRing D]
    {v : ℕ ⊕ ℕ → genMatrixAlgebra D} (hv : IsGradedWeakValuation (genGrading D)
      (genLieSubalgebra D) v) (i : ℕ) :
    ∃ a : MvPolynomial (ℕ × Fin 3) D,
      (v (Sum.inl i) : Matrix (Fin 2) (Fin 2) (MvPolynomial (ℕ × Fin 3) D)) = diagSlMat a :=
  mem_checkerboardGrading_zero_and_sl_iff.mp
    ⟨(mem_genGrading_iff.mp (hv.mem_grade_inl i)),
      genLieSubalgebra_trace_eq_zero (hv.mem_lie (Sum.inl i))⟩

private lemma genMatrix_val_inr_eq {D : Type*} [CommRing D]
    {v : ℕ ⊕ ℕ → genMatrixAlgebra D} (hv : IsGradedWeakValuation (genGrading D)
      (genLieSubalgebra D) v) (j : ℕ) :
    ∃ b c : MvPolynomial (ℕ × Fin 3) D,
      (v (Sum.inr j) : Matrix (Fin 2) (Fin 2) (MvPolynomial (ℕ × Fin 3) D)) = offDiagMat b c :=
  mem_checkerboardGrading_one_and_sl_iff.mp
    ⟨(mem_genGrading_iff.mp (hv.mem_grade_inr j)),
      genLieSubalgebra_trace_eq_zero (hv.mem_lie (Sum.inr j))⟩

/-- Over every commutative ring `D`, the basis ideal `basisIdeal D` vanishes on the generic-matrix
graded pair `(genGrading D, genLieSubalgebra D)`. -/
theorem basisIdeal_le_weakId_genPair (D : Type*) [CommRing D] :
    basisIdeal D ≤ weakId D (genGrading D) (genLieSubalgebra D) := by
  rw [basisIdeal_def, gradedWeakTIdealSpan_le_iff (isGradedWeakTIdeal_weakId _ _)]
  rintro _ (rfl | rfl | rfl) <;> change _ ∈ weakId D _ _ <;> rw [mem_weakId_iff] <;>
    intro v hv <;> apply Subtype.ext
  · obtain ⟨a0, ha0⟩ := genMatrix_val_inl_eq hv 0
    obtain ⟨a1, ha1⟩ := genMatrix_val_inl_eq hv 1
    simp only [commutatorYY_def, map_sub, map_mul, lift_yVar, Subalgebra.coe_zero]
    change (v (Sum.inl 0)).1 * (v (Sum.inl 1)).1 - (v (Sum.inl 1)).1 * (v (Sum.inl 0)).1 = 0
    rw [ha0, ha1]
    refine Matrix.ext fun r s ↦ ?_
    fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply] <;> ring
  · obtain ⟨b0, c0, h0⟩ := genMatrix_val_inr_eq hv 0
    obtain ⟨b1, c1, h1⟩ := genMatrix_val_inr_eq hv 1
    obtain ⟨b2, c2, h2⟩ := genMatrix_val_inr_eq hv 2
    simp only [tripleZZZ_def, map_sub, map_mul, lift_zVar, Subalgebra.coe_zero]
    change (v (Sum.inr 0)).1 * (v (Sum.inr 1)).1 * (v (Sum.inr 2)).1 -
      (v (Sum.inr 2)).1 * (v (Sum.inr 1)).1 * (v (Sum.inr 0)).1 = 0
    rw [h0, h1, h2]
    refine Matrix.ext fun r s ↦ ?_
    fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply] <;> ring
  · obtain ⟨a0, ha0⟩ := genMatrix_val_inl_eq hv 0
    obtain ⟨b0, c0, hb0⟩ := genMatrix_val_inr_eq hv 0
    simp only [antiCommYZ_def, map_add, map_mul, lift_yVar, lift_zVar, Subalgebra.coe_zero]
    change (v (Sum.inl 0)).1 * (v (Sum.inr 0)).1 + (v (Sum.inr 0)).1 * (v (Sum.inl 0)).1 = 0
    rw [ha0, hb0]
    refine Matrix.ext fun r s ↦ ?_
    fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply] <;> ring

/-- Over every commutative ring `D`, every polynomial in `basisIdeal D` lies in the kernel of
`genMatrixHom D`. -/
theorem basisIdeal_le_ker_genMatrixHom (D : Type*) [CommRing D] :
    ∀ f ∈ basisIdeal D, genMatrixHom D f = 0 := by
  intro f hf
  have hweak := mem_weakId_iff.mp (basisIdeal_le_weakId_genPair D hf)
  let v : ℕ ⊕ ℕ → genMatrixAlgebra D :=
    Sum.elim (fun i ↦ ⟨genY D i, genY_mem_genMatrixAlgebra D i⟩)
      (fun j ↦ ⟨genZ D j, genZ_mem_genMatrixAlgebra D j⟩)
  have hv : IsGradedWeakValuation (genGrading D) (genLieSubalgebra D) v :=
    ⟨fun i ↦ ⟨diagSlMat_mem_checkerboardGrading_zero _,
        LieSubalgebra.subset_lieSpan ⟨Sum.inl i, rfl⟩⟩,
     fun j ↦ ⟨offDiagMat_mem_checkerboardGrading_one _ _,
        LieSubalgebra.subset_lieSpan ⟨Sum.inr j, rfl⟩⟩⟩
  have hcomp : (genMatrixAlgebra D).val.comp (FreeAlgebra.lift D v) = genMatrixHom D := by
    refine FreeAlgebra.hom_ext <| funext fun x ↦ ?_
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
    cases x with
    | inl i => rw [← yVar_def, genMatrixHom_yVar]; rfl
    | inr j => rw [← zVar_def, genMatrixHom_zVar]; rfl
  rw [← hcomp, AlgHom.comp_apply, hweak v hv, map_zero]

/-- Canonical `D`-algebra homomorphism from `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal`
into generic `2 × 2` matrices `Matrix (Fin 2) (Fin 2) (MvPolynomial (ℕ × Fin 3) D)`. -/
noncomputable def basisLiftGenMatrixHom (D : Type*) [CommRing D] :
    (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) →ₐ[D]
      Matrix (Fin 2) (Fin 2) (MvPolynomial (ℕ × Fin 3) D) :=
  Ideal.Quotient.liftₐ (basisIdeal D).asIdeal (genMatrixHom D) fun f hf ↦
    basisIdeal_le_ker_genMatrixHom D f (TwoSidedIdeal.mem_asIdeal.mp hf)

/-- Evaluating `basisLiftGenMatrixHom D` on a quotient coset agrees with `genMatrixHom D`. -/
@[simp, grind =] theorem basisLiftGenMatrixHom_mk (D : Type*) [CommRing D]
    (f : FreeAlgebra D (ℕ ⊕ ℕ)) :
    basisLiftGenMatrixHom D (Ideal.Quotient.mk (basisIdeal D).asIdeal f) = genMatrixHom D f :=
  rfl

/-- Evaluating `basisLiftGenMatrixHom D` on `basisElem D idx` yields
`genMatrixHom D (toBasisMonomial D idx)`. -/
@[simp, grind =] theorem basisLiftGenMatrixHom_basisElem (D : Type*) [CommRing D]
    (idx : BasisIdx) :
    basisLiftGenMatrixHom D (basisElem D idx) = genMatrixHom D (toBasisMonomial D idx) :=
  rfl

/-- Exponent vector `(ℕ × Fin 3) →₀ ℕ` recording the multiplicities of `y` (`0`), odd `z` (`1`),
and even `z` (`2`) variables in `idx : BasisIdx`. -/
noncomputable def monomOfIdx (idx : BasisIdx) : (ℕ × Fin 3) →₀ ℕ :=
  (idx.yList.map (fun k ↦ Finsupp.single (k, (0 : Fin 3)) 1)).sum +
    (idx.zOddList.map (fun k ↦ Finsupp.single (k, (1 : Fin 3)) 1)).sum +
    (idx.zEvenList.map (fun k ↦ Finsupp.single (k, (2 : Fin 3)) 1)).sum

/-- Definitional unfolding of `GradedPair.monomOfIdx`. -/
theorem monomOfIdx_def (idx : BasisIdx) :
    monomOfIdx idx =
      (idx.yList.map (fun k ↦ Finsupp.single (k, (0 : Fin 3)) 1)).sum +
        (idx.zOddList.map (fun k ↦ Finsupp.single (k, (1 : Fin 3)) 1)).sum +
        (idx.zEvenList.map (fun k ↦ Finsupp.single (k, (2 : Fin 3)) 1)).sum :=
  rfl

private lemma sum_single_fin_apply (l : List ℕ) (r s : Fin 3) (k : ℕ) :
    ((l.map (fun x ↦ Finsupp.single (x, r) (1 : ℕ))).sum) (k, s) =
      if r = s then l.count k else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hrs : r = s
    · subst hrs
      by_cases hxk : x = k
      · subst hxk; simp [Nat.add_comm]
      · simp [hxk]
    · have hne : (x, r) ≠ (k, s) := fun h ↦ hrs (congrArg Prod.snd h)
      simp [hrs, hne]

@[simp, grind =] theorem monomOfIdx_apply_zero (idx : BasisIdx) (k : ℕ) :
    monomOfIdx idx (k, 0) = idx.yList.count k := by
  simp [monomOfIdx_def, sum_single_fin_apply]

@[simp, grind =] theorem monomOfIdx_apply_one (idx : BasisIdx) (k : ℕ) :
    monomOfIdx idx (k, 1) = idx.zOddList.count k := by
  simp [monomOfIdx_def, sum_single_fin_apply]

@[simp, grind =] theorem monomOfIdx_apply_two (idx : BasisIdx) (k : ℕ) :
    monomOfIdx idx (k, 2) = idx.zEvenList.count k := by
  simp [monomOfIdx_def, sum_single_fin_apply]

/-- The exponent vector map `monomOfIdx : BasisIdx → (ℕ × Fin 3) →₀ ℕ` is injective. -/
theorem monomOfIdx_injective : Function.Injective monomOfIdx := by
  intro idx₁ idx₂ h
  have hy_perm : List.Perm idx₁.yList idx₂.yList := List.perm_iff_count.mpr fun k ↦ by
    simpa only [monomOfIdx_apply_zero] using DFunLike.congr_fun h (k, 0)
  have hodd_perm : List.Perm idx₁.zOddList idx₂.zOddList := List.perm_iff_count.mpr fun k ↦ by
    simpa only [monomOfIdx_apply_one] using DFunLike.congr_fun h (k, 1)
  have heven_perm : List.Perm idx₁.zEvenList idx₂.zEvenList := List.perm_iff_count.mpr fun k ↦ by
    simpa only [monomOfIdx_apply_two] using DFunLike.congr_fun h (k, 2)
  exact BasisIdx.ext
    (hy_perm.eq_of_pairwise' idx₁.yList_pairwise idx₂.yList_pairwise)
    (hodd_perm.eq_of_pairwise' idx₁.zOddList_pairwise idx₂.zOddList_pairwise)
    (heven_perm.eq_of_pairwise' idx₁.zEvenList_pairwise idx₂.zEvenList_pairwise)

private lemma prod_map_X_eq_monomial (D : Type*) [CommRing D] (l : List ℕ) (r : Fin 3) :
    ((l.map (fun k ↦ (MvPolynomial.X (k, r) : MvPolynomial (ℕ × Fin 3) D))).prod) =
      MvPolynomial.monomial ((l.map (fun k ↦ Finsupp.single (k, r) 1)).sum) 1 := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, MvPolynomial.one_def]
  | cons k ks ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma genMatrixHom_yList_row_zero (D : Type*) [CommRing D] (ys : List ℕ) :
    genMatrixHom D ((ys.map (yVar D)).prod) 0 0 =
        (ys.map (fun k ↦ (MvPolynomial.X (k, (0 : Fin 3)) : MvPolynomial (ℕ × Fin 3) D))).prod ∧
      genMatrixHom D ((ys.map (yVar D)).prod) 0 1 = 0 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons, List.prod_cons, map_mul, genMatrixHom_yVar]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, genY_def, diagSlMat_apply]
    simp [ih.1, ih.2]

private lemma genMatrixHom_altZList_row_zero (D : Type*) [CommRing D] : ∀ {cs ds : List ℕ},
    (cs.length = ds.length ∨ cs.length = ds.length + 1) →
    if cs.length = ds.length then
      genMatrixHom D (((altZList cs ds).map (zVar D)).prod) 0 0 =
          (cs.map (fun k ↦ (MvPolynomial.X (k, (1 : Fin 3)) :
              MvPolynomial (ℕ × Fin 3) D))).prod *
            (ds.map (fun k ↦ (MvPolynomial.X (k, (2 : Fin 3)) :
              MvPolynomial (ℕ × Fin 3) D))).prod ∧
        genMatrixHom D (((altZList cs ds).map (zVar D)).prod) 0 1 = 0
    else
      genMatrixHom D (((altZList cs ds).map (zVar D)).prod) 0 0 = 0 ∧
        genMatrixHom D (((altZList cs ds).map (zVar D)).prod) 0 1 =
          (cs.map (fun k ↦ (MvPolynomial.X (k, (1 : Fin 3)) :
              MvPolynomial (ℕ × Fin 3) D))).prod *
            (ds.map (fun k ↦ (MvPolynomial.X (k, (2 : Fin 3)) :
              MvPolynomial (ℕ × Fin 3) D))).prod := by
  intro cs
  induction cs with
  | nil =>
    intro ds hlen
    have hds : ds = [] := by
      rcases hlen with h | h <;> [exact List.length_eq_zero_iff.mp h.symm; simp at h]
    subst hds; simp
  | cons c cs ih =>
    intro ds hlen
    cases ds with
    | nil =>
      have hcs : cs = [] := by
        rcases hlen with h | h <;> [simp at h; exact List.length_eq_zero_iff.mp (by simpa using h)]
      subst hcs
      simp [genZ_def]
    | cons d ds =>
      have hlen' : cs.length = ds.length ∨ cs.length = ds.length + 1 := by
        simp only [List.length_cons] at hlen; omega
      have hprod : genMatrixHom D (((altZList (c :: cs) (d :: ds)).map (zVar D)).prod) =
          (genZ D c * genZ D d) *
            genMatrixHom D (((altZList cs ds).map (zVar D)).prod) := by
        simp only [altZList_cons_cons, List.map_cons, List.prod_cons, map_mul,
          genMatrixHom_zVar, mul_assoc]
      have hz00 : (genZ D c * genZ D d) 0 0 =
          MvPolynomial.X (c, (1 : Fin 3)) * MvPolynomial.X (d, (2 : Fin 3)) := by
        simp [genZ_def, Matrix.mul_apply]
      have hz01 : (genZ D c * genZ D d) 0 1 = 0 := by
        simp [genZ_def, Matrix.mul_apply]
      have hrow0 : ∀ r : Fin 2,
          genMatrixHom D (((altZList (c :: cs) (d :: ds)).map (zVar D)).prod) 0 r =
            (MvPolynomial.X (c, (1 : Fin 3)) * MvPolynomial.X (d, (2 : Fin 3))) *
              genMatrixHom D (((altZList cs ds).map (zVar D)).prod) 0 r := fun r ↦ by
        rw [hprod, Matrix.mul_apply, Fin.sum_univ_two, hz00, hz01, zero_mul, add_zero]
      have ih_res := ih hlen'
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      split_ifs at ih_res ⊢ with heq
      · rw [hrow0 0, hrow0 1, ih_res.1, ih_res.2, mul_zero]
        exact ⟨by simp only [List.map_cons, List.prod_cons]; ring, rfl⟩
      · rw [hrow0 0, hrow0 1, ih_res.1, ih_res.2, mul_zero]
        exact ⟨rfl, by simp only [List.map_cons, List.prod_cons]; ring⟩

/-- Top-row entries `(0, 0)` and `(0, 1)` of `genMatrixHom D (toBasisMonomial D idx)` when
`idx.zOddList.length = idx.zEvenList.length`. -/
theorem genMatrixHom_toBasisMonomial_row_zero_of_even (D : Type*) [CommRing D] {idx : BasisIdx}
    (h : idx.zOddList.length = idx.zEvenList.length) :
    genMatrixHom D (toBasisMonomial D idx) 0 0 = MvPolynomial.monomial (monomOfIdx idx) 1 ∧
      genMatrixHom D (toBasisMonomial D idx) 0 1 = 0 := by
  have hy := genMatrixHom_yList_row_zero D idx.yList
  have hz := genMatrixHom_altZList_row_zero D idx.zLength_rel
  simp only [h, ↓reduceIte] at hz
  rw [toBasisMonomial_def, map_mul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two, hy.1, hy.2, zero_mul, add_zero, hz.1,
      prod_map_X_eq_monomial, prod_map_X_eq_monomial, prod_map_X_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
      ← add_assoc, ← monomOfIdx_def]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, hy.2, hz.2, mul_zero, zero_mul, add_zero]

/-- Top-row entries `(0, 0)` and `(0, 1)` of `genMatrixHom D (toBasisMonomial D idx)` when
`idx.zOddList.length = idx.zEvenList.length + 1`. -/
theorem genMatrixHom_toBasisMonomial_row_zero_of_odd (D : Type*) [CommRing D] {idx : BasisIdx}
    (h : idx.zOddList.length = idx.zEvenList.length + 1) :
    genMatrixHom D (toBasisMonomial D idx) 0 0 = 0 ∧
      genMatrixHom D (toBasisMonomial D idx) 0 1 = MvPolynomial.monomial (monomOfIdx idx) 1 := by
  have hne : idx.zOddList.length ≠ idx.zEvenList.length := by omega
  have hy := genMatrixHom_yList_row_zero D idx.yList
  have hz := genMatrixHom_altZList_row_zero D idx.zLength_rel
  simp only [hne, ↓reduceIte] at hz
  rw [toBasisMonomial_def, map_mul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two, hy.2, hz.1, mul_zero, zero_mul, add_zero]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, hy.1, hy.2, zero_mul, add_zero, hz.2,
      prod_map_X_eq_monomial, prod_map_X_eq_monomial, prod_map_X_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
      ← add_assoc, ← monomOfIdx_def]

private lemma genMatrixHom_toBasisMonomial_row_zero_coeff (D : Type*) [CommRing D]
    (i idx : BasisIdx) (r : Fin 2)
    (hr : (r = 0 ∧ i.zOddList.length = i.zEvenList.length) ∨
      (r = 1 ∧ i.zOddList.length = i.zEvenList.length + 1)) :
    (genMatrixHom D (toBasisMonomial D idx) 0 r).coeff (monomOfIdx i) =
      if idx = i then (1 : D) else 0 := by
  rcases hr with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;> rcases idx.zLength_rel with hidx | hidx
  · rw [(genMatrixHom_toBasisMonomial_row_zero_of_even D hidx).1, MvPolynomial.coeff_monomial]
    by_cases h : idx = i
    · subst h; simp
    · simp [h, monomOfIdx_injective.ne h]
  · rw [(genMatrixHom_toBasisMonomial_row_zero_of_odd D hidx).1]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine (ite_eq_right fun h ↦ ?_).symm
    subst h; omega
  · rw [(genMatrixHom_toBasisMonomial_row_zero_of_even D hidx).2]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine (ite_eq_right fun h ↦ ?_).symm
    subst h; omega
  · rw [(genMatrixHom_toBasisMonomial_row_zero_of_odd D hidx).2, MvPolynomial.coeff_monomial]
    by_cases h : idx = i
    · subst h; simp
    · simp [h, monomOfIdx_injective.ne h]

private lemma linearIndependent_genMatrixHom_toBasisMonomial (D : Type*) [CommRing D] :
    LinearIndependent D (fun idx : BasisIdx ↦ genMatrixHom D (toBasisMonomial D idx)) := by
  classical
  rw [linearIndependent_iff'ₛ]
  intro s f g hfg i hi
  let r : Fin 2 := if i.zOddList.length = i.zEvenList.length then 0 else 1
  have hr : (r = 0 ∧ i.zOddList.length = i.zEvenList.length) ∨
      (r = 1 ∧ i.zOddList.length = i.zEvenList.length + 1) := by
    rcases i.zLength_rel with h | h
    · exact Or.inl ⟨by simp [r, h], h⟩
    · exact Or.inr ⟨by simp [r, show i.zOddList.length ≠ i.zEvenList.length by omega], h⟩
  have hentry : (∑ idx ∈ s, f idx • genMatrixHom D (toBasisMonomial D idx) 0 r) =
      ∑ idx ∈ s, g idx • genMatrixHom D (toBasisMonomial D idx) 0 r := by
    simpa [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply] using
      congrFun (congrFun hfg 0) r
  have hcoeff := congrArg (fun p : MvPolynomial (ℕ × Fin 3) D ↦ p.coeff (monomOfIdx i)) hentry
  have hsum : ∀ hfn : BasisIdx → D,
      (∑ idx ∈ s, hfn idx • genMatrixHom D (toBasisMonomial D idx) 0 r).coeff (monomOfIdx i) =
        hfn i := fun hfn ↦ by
    rw [MvPolynomial.coeff_sum]
    have hsimp : (∑ idx ∈ s, (hfn idx •
        genMatrixHom D (toBasisMonomial D idx) 0 r).coeff (monomOfIdx i)) =
        ∑ idx ∈ s, if idx = i then hfn idx else 0 := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul,
        genMatrixHom_toBasisMonomial_row_zero_coeff D i idx r hr]
      split_ifs <;> simp
    rw [hsimp]
    simp [hi]
  rwa [hsum f, hsum g] at hcoeff

/-- Over every commutative ring `D`, the canonical family `basisElem D` is `D`-linearly
independent in `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal`. -/
theorem linearIndependent_basisElem (D : Type*) [CommRing D] :
    LinearIndependent D (basisElem D) := by
  refine LinearIndependent.of_comp (basisLiftGenMatrixHom D).toLinearMap ?_
  simpa only [Function.comp_def, AlgHom.toLinearMap_apply, basisLiftGenMatrixHom_basisElem] using
    linearIndependent_genMatrixHom_toBasisMonomial D

/-- Canonical `D`-module basis of `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal` indexed by
`BasisIdx`, valid over every commutative ring `D` (generalizing the paper's infinite domain
assumption). -/
noncomputable def weakBasis (D : Type*) [CommRing D] :
    Module.Basis BasisIdx D (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) :=
  Module.Basis.mk (linearIndependent_basisElem D) (span_basisElem_eq_top D).ge

/-- Evaluating `weakBasis D` at `idx` recovers `basisElem D idx`. -/
@[simp, grind =] theorem weakBasis_apply (D : Type*) [CommRing D] (idx : BasisIdx) :
    weakBasis D idx = basisElem D idx :=
  Module.Basis.mk_apply _ _ idx

/-- Over any nontrivial commutative ring `D`, `basisElem D` is injective. -/
theorem basisElem_injective (D : Type*) [CommRing D] [Nontrivial D] :
    Function.Injective (basisElem D) :=
  (linearIndependent_basisElem D).injective

/-- Over every commutative ring `D`, `basisLiftGenMatrixHom D` is injective. -/
theorem basisLiftGenMatrixHom_injective (D : Type*) [CommRing D] :
    Function.Injective (basisLiftGenMatrixHom D) := by
  have h : Function.Injective ((weakBasis D).constr D
      (fun idx : BasisIdx ↦ genMatrixHom D (toBasisMonomial D idx))) :=
    (weakBasis D).injective_constr_of_linearIndependent
      (linearIndependent_genMatrixHom_toBasisMonomial D)
  have hfun : (weakBasis D).constr D
      (fun idx : BasisIdx ↦ genMatrixHom D (toBasisMonomial D idx)) =
      (basisLiftGenMatrixHom D).toLinearMap := by
    apply (weakBasis D).ext
    intro idx
    rw [Module.Basis.constr_basis, AlgHom.toLinearMap_apply, weakBasis_apply,
      basisLiftGenMatrixHom_basisElem]
  rwa [hfun] at h

/-- Over every commutative ring `D`, `f ∈ basisIdeal D` if and only if `genMatrixHom D f = 0`. -/
theorem mem_basisIdeal_iff_genMatrixHom_eq_zero (D : Type*) [CommRing D]
    (f : FreeAlgebra D (ℕ ⊕ ℕ)) : f ∈ basisIdeal D ↔ genMatrixHom D f = 0 := by
  refine ⟨basisIdeal_le_ker_genMatrixHom D f, fun hf ↦ ?_⟩
  have hmk : basisLiftGenMatrixHom D (Ideal.Quotient.mk (basisIdeal D).asIdeal f) =
      basisLiftGenMatrixHom D 0 := by
    rw [basisLiftGenMatrixHom_mk, hf, map_zero]
  exact TwoSidedIdeal.mem_asIdeal.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (basisLiftGenMatrixHom_injective D hmk))

end LinearIndependenceAndBasis

/-! ### 4. Basis completeness for $(M_2(D), sl_2(D))$ and `[Infinite D]` sharpness -/

section CompletenessAndSharpness

/-- Over any infinite integral domain `D`, the graded weak $T$-ideal `basisIdeal D` generated by
`{[y₀, y₁], z₀z₁z₂ - z₂z₁z₀, y₀z₀ + z₀y₀}` equals the graded weak identity ideal of
`(M₂(D), sl₂(D))`. -/
theorem basisIdeal_eq_weakId_sl2 (D : Type*) [CommRing D] [IsDomain D] [Infinite D] :
    basisIdeal D =
      weakId D (Superalgebra.checkerboardGrading D) (LieAlgebra.SpecialLinear.sl (Fin 2) D) := by
  ext f
  rw [mem_basisIdeal_iff_genMatrixHom_eq_zero, ← ker_genMatrixHom_eq_weakId_sl2 D f,
    RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- Over any infinite integral domain `D`, a polynomial `f` is a graded weak consequence of
`{[y₀, y₁], z₀z₁z₂ - z₂z₁z₀, y₀z₀ + z₀y₀}` if and only if it is a graded weak identity of
`(M₂(D), sl₂(D))`. -/
theorem isWeakConsequence_basisGenerators_iff (D : Type*) [CommRing D] [IsDomain D] [Infinite D]
    (f : FreeAlgebra D (ℕ ⊕ ℕ)) :
    IsWeakConsequence D (basisGenerators D) f ↔
      f ∈ weakId D (Superalgebra.checkerboardGrading D)
        (LieAlgebra.SpecialLinear.sl (Fin 2) D) := by
  rw [isWeakConsequence_def, ← basisIdeal_def, basisIdeal_eq_weakId_sl2]

/-- Over `ZMod 2`, `y₀ ^ 2 - y₀` is a graded weak identity of `(M₂(ZMod 2), sl₂(ZMod 2))`. -/
theorem yVar_zero_sq_sub_yVar_zero_mem_weakId_sl2_zmod2 :
    yVar (ZMod 2) 0 ^ 2 - yVar (ZMod 2) 0 ∈
      weakId (ZMod 2) (Superalgebra.checkerboardGrading (ZMod 2))
        (LieAlgebra.SpecialLinear.sl (Fin 2) (ZMod 2)) := by
  rw [mem_weakId_iff]
  intro v hv
  obtain ⟨a, ha⟩ := mem_checkerboardGrading_zero_and_sl_iff.mp (hv.1 0)
  simp only [map_sub, map_pow, lift_yVar, ha]
  ext i j
  have ha_sq : a * a - a = 0 := by fin_cases a <;> decide
  fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, ha_sq]

/-- Over `ZMod 2`, `y₀ ^ 2 - y₀` does not lie in `basisIdeal (ZMod 2)`. -/
theorem yVar_zero_sq_sub_yVar_zero_notMem_basisIdeal_zmod2 :
    yVar (ZMod 2) 0 ^ 2 - yVar (ZMod 2) 0 ∉ basisIdeal (ZMod 2) := by
  rw [mem_basisIdeal_iff_genMatrixHom_eq_zero]
  intro h
  have h00 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) (MvPolynomial (ℕ × Fin 3) (ZMod 2)) ↦
      (M 0 0).coeff (Finsupp.single (0, (0 : Fin 3)) 2)) h
  simp only [map_sub, map_pow, genMatrixHom_yVar, Matrix.sub_apply, Matrix.zero_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h00
  have hsq : ((genY (ZMod 2) 0 ^ 2) 0 0).coeff (Finsupp.single (0, (0 : Fin 3)) 2) = 1 := by
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [genY_def, ← pow_two, MvPolynomial.coeff_X_pow]
  have hlin : (genY (ZMod 2) 0 0 0).coeff (Finsupp.single (0, (0 : Fin 3)) 2) = 0 := by
    classical
    simp only [genY_def, diagSlMat_apply, and_self, ↓reduceIte, MvPolynomial.coeff_X]
    refine ite_eq_right fun heq ↦ ?_
    have h2 := DFunLike.congr_fun heq (0, (0 : Fin 3))
    simp at h2
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hsq, hlin, sub_zero] at h00
  exact one_ne_zero h00

/-- Sharpness of `[Infinite D]`: over `ZMod 2`, `basisIdeal (ZMod 2)` is strictly contained in
the graded weak identity ideal of `(M₂(ZMod 2), sl₂(ZMod 2))`. -/
theorem basisIdeal_ne_weakId_sl2_zmod2 :
    basisIdeal (ZMod 2) ≠
      weakId (ZMod 2) (Superalgebra.checkerboardGrading (ZMod 2))
        (LieAlgebra.SpecialLinear.sl (Fin 2) (ZMod 2)) := fun h ↦
  yVar_zero_sq_sub_yVar_zero_notMem_basisIdeal_zmod2
    (h ▸ yVar_zero_sq_sub_yVar_zero_mem_weakId_sl2_zmod2)

end CompletenessAndSharpness

end GradedPair

end Papers.arxiv_2402_13982
