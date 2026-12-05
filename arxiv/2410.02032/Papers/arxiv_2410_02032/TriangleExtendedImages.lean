module

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.TriangleBasics
public import Papers.arxiv_2410_02032.TriangleExtensions
public import Papers.arxiv_2410_02032.TriangleAgeZeroOne

import Mathlib.Tactic.FinCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Triangle Map `(e, e, e)`: Extended Images and Three-Right-Extension Diagrams

Formalization of Section 6.8 of Garrity–Osterman (`arXiv:2410.02032`), under standard Lean
axioms: characterization of canonical extended images (`prop:ext-img-list`), parity of left
extension sets (`lem:eee-left-ext`), preservation under unique extended images, origination from
`0^{k_r} 2` or `0^{k_r} 2 1^{k_{r+1}}` (`cor:eee-originate`), the six three-right-extension
diagrams (`prop:eee-3-right`), and multiplicity splitting (`prop:eee-non-unique`).

## Main declarations

* `isCanonicalPrefixEEE_nil_of_zero_mem_leftExtensions`, `prop_ext_img_left`, `prop_ext_img_list`:
  left and right boundary characterization for canonical extended images `a ++ G_{k₀}(v) ++ b`
  (`prop:ext-img-list`).
* `lem_eee_left_ext`, `counterexample_lem_eee_left_ext_rep1`: left-extension parity for bispecial
  words (repaired for neutral `1^j` descendants) and counterexample at `seq ≡ 1`.
* `prop_eee_unique_ext_img`: unique bispecial extended image and extension-map bijections when
  `|E⁺(v)| = 2 ∨ k₀ = 0`.
* `cor_eee_originate`: every non-neutral bispecial word of age `≥ 1` descends from `0^{k_r} 2`
  or `0^{k_r} 2 1^{k_{r+1}}` (`cor:eee-originate`).
* `threeRightDiagEEE`, `prop_eee_3_right`, `counterexample_prop_eee_3_right_row_swap`:
  characterization of all `|E⁺(w)| = 3` age-`≥ 1` extension sets and unswapped-row witness.
* `prop_eee_non_unique`, `counterexample_prop_eee_non_unique_k0_pos`: multiplicity splitting when
  `|E⁺(v)| = 3` and explicit witness for non-bispecial `w_-` at `k₀ = 1`.

## Source correspondence

* Section 6.8 (`\ref{sec:eee-ext-img}`): Propositions `\ref{prop:ext-img-list}`,
  `\ref{prop:eee-3-right}`, `\ref{prop:eee-non-unique}`, Lemma `\ref{lem:eee-left-ext}`, and
  Corollary `\ref{cor:eee-originate}`.

## Formalization notes

1. Lemma `\ref{lem:eee-left-ext}` (`L1572`) states that every odd-age bispecial factor has
   `E⁻ = {1, 3}` (`{0, 2}` in `Fin 3`). The neutral age-1 factors `1^j` (`2^j`, `1 ≤ j ≤ k_1`)
   have `E⁻ = {1, 2}` (`{2, 3}`), and their descendants reverse parity
   (`counterexample_lem_eee_left_ext_rep1`); parity holds with respect to the age-1 ancestor.
2. Proposition `\ref{prop:eee-3-right}` (`L1610–1650`) lists only diagrams with rows `(i, 3)`
   (`(i, 2)` in `Fin 3`, `i ∈ {0, 1}`) because `α^L_{1^{k_0}3}` swaps rows `2` and `3`. For
   `seq ≡ 0`, the age-3 factor `[2, 1, 0, 2]` has `E = {(2,0),(2,1),(2,2),(0,0)}`
   (`counterexample_prop_eee_3_right_row_swap`); allowing `(i, 2)` and `(2, i)` repairs it.
3. Line `L1667` writes `k_0 = 0` instead of `k_0 ≥ 1` for the non-bispecial `w_-` remark
   (`counterexample_prop_eee_non_unique_k0_pos` witnesses non-bispecial `w_-` at `k_0 = 1`).
-/

public section

namespace Papers.arxiv_2410_02032

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

private lemma mem_of_isBispecial {seq : ℕ → ℕ} {n : ℕ} {w : Word3}
    (hbis : (gaussLangSeq seq n).IsBispecial w) : w ∈ gaussLangSeq seq n := by
  have hl : (leftExtensions (gaussLangSeq seq n) w).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by have := Language.isLeftSpecial_iff.1 hbis.1; omega)
  obtain ⟨a, ha⟩ := hl
  exact (gaussLangSeq seq n).append_left_mem ha

private lemma nz_of_age_pos {seq : ℕ → ℕ} {v : Word3}
    (hage : 1 ≤ bispecialAgeEEE seq v) : (1 : Fin 3) ∈ v ∨ (2 : Fin 3) ∈ v := by
  by_contra hno
  have hv0 : ∃ j : ℕ, v = List.replicate j 0 := by
    refine ⟨v.length, ?_⟩
    clear hage
    induction v with
    | nil => rfl
    | cons y _ ih =>
      have hy0 : y = 0 := by
        rcases fin3_cases y with rfl | rfl | rfl
        · rfl
        · exact absurd (Or.inl List.mem_cons_self) hno
        · exact absurd (Or.inr List.mem_cons_self) hno
      subst hy0
      rw [List.length_cons, List.replicate_succ, ← ih fun h ↦ hno (h.elim
        (fun h1 ↦ Or.inl (List.mem_cons_of_mem _ h1))
        (fun h2 ↦ Or.inr (List.mem_cons_of_mem _ h2)))]
  have := (bispecialAgeEEE_eq_zero_iff seq v).2 hv0
  omega

private lemma nz_of_subst_nz {k : ℕ} {a v b : Word3}
    (hnz : (1 : Fin 3) ∈ v ∨ (2 : Fin 3) ∈ v) :
    (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE k) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE k) v ++ b := by
  have h2 : ∀ c : Fin 3, c = 1 ∨ c = 2 → (2 : Fin 3) ∈ gaussSubstEEE k c := by
    rintro c (rfl | rfl) <;> simp
  have hmem : (2 : Fin 3) ∈ substWord (gaussSubstEEE k) v := by
    rw [substWord_apply, List.mem_flatMap]
    rcases hnz with h | h
    · exact ⟨1, h, h2 1 (Or.inl rfl)⟩
    · exact ⟨2, h, h2 2 (Or.inr rfl)⟩
  exact Or.inr (List.mem_append_left _ (List.mem_append_right _ hmem))

/-- If `0 ∈ E⁻(v)` in `gaussLangSeq seq 1` and `v` contains `1` or `2`, then `[]` is
automatically the canonical left boundary for `substWord (gaussSubstEEE (seq 0)) v ++ b`. -/
theorem isCanonicalPrefixEEE_nil_of_zero_mem_leftExtensions (seq : ℕ → ℕ) {v b : Word3}
    (h0 : (0 : Fin 3) ∈ leftExtensions (gaussLangSeq seq 1) v)
    (hnz : (1 : Fin 3) ∈ v ∨ (2 : Fin 3) ∈ v) :
    IsCanonicalPrefixEEE (seq 0) [] (substWord (gaussSubstEEE (seq 0)) v ++ b) := by
  rw [isCanonicalPrefixEEE_iff]; intro hpre
  cases v with
  | nil => simp at hnz
  | cons v₀ v' =>
    have hv0 : v₀ ≠ 1 := by
      rintro rfl
      rw [mem_leftExtensions_iff] at h0
      exact not_mem_01_gaussLangSeq seq 1 ((gaussLangSeq seq 1).isPrefix_mem ⟨v', rfl⟩ h0)
    rcases fin3_cases v₀ with rfl | rfl | rfl
    · rw [substWord_cons, gaussSubstEEE_zero] at hpre
      obtain ⟨_, ht⟩ := hpre
      cases hk : seq 0 with
      | zero => simp [hk] at ht
      | succ k' => simp [hk, List.replicate_succ] at ht
    · exact absurd rfl hv0
    · rw [substWord_cons, gaussSubstEEE_two, List.append_assoc, List.append_assoc] at hpre
      obtain ⟨_, ht⟩ := hpre
      simp only [List.replicate_succ', List.append_assoc] at ht
      have hd := congrArg (List.drop (seq 0)) ht
      rw [List.drop_left' List.length_replicate, List.drop_left' List.length_replicate] at hd
      have hhd := congrArg List.head? hd
      simp at hhd

private lemma isCanonicalPrefixEEE_max (k : ℕ) (v b : Word3) :
    IsCanonicalPrefixEEE k (List.replicate k 0 ++ [2])
      ((List.replicate k 0 ++ [2]) ++ substWord (gaussSubstEEE k) v ++ b) := by
  rw [isCanonicalPrefixEEE_iff]; intro _; rfl

private lemma decide_replicate_eq_nil (k : ℕ) :
    decide (List.replicate k (0 : Fin 3) = []) = decide (k = 0) := by cases k <;> simp

private lemma leftExtensions_eq_fst_biExtensions {A : Type*} {L : Language A}
    (hext : L.IsRightExtendable) (w : List A) :
    leftExtensions L w = Prod.fst '' biExtensions L w := by
  ext a; constructor
  · intro h; obtain ⟨b, hb⟩ := hext ([a] ++ w) h
    exact ⟨(a, b), mem_biExtensions_iff.2 (by simpa [List.append_assoc] using hb), rfl⟩
  · rintro ⟨⟨x, b⟩, hxb, rfl⟩; exact L.append_right_mem (mem_biExtensions_iff.1 hxb)

private lemma rightExtensions_eq_snd_biExtensions {A : Type*} {L : Language A}
    (hext : L.IsLeftExtendable) (w : List A) :
    rightExtensions L w = Prod.snd '' biExtensions L w := by
  ext b; constructor
  · intro h; obtain ⟨a, ha⟩ := hext (w ++ [b]) h
    exact ⟨(a, b), mem_biExtensions_iff.2 (by simpa [List.append_assoc] using ha), rfl⟩
  · rintro ⟨⟨a, y⟩, hay, rfl⟩; exact L.append_left_mem (u := [a]) (mem_biExtensions_iff.1 hay)

private def leftExtBool (aEmpty : Bool) (c : Fin 3) : Option (Fin 3) :=
  if aEmpty then match c with | 0 => some 1 | 1 => some 2 | 2 => some 2
  else match c with | 0 => none | 1 => some 2 | 2 => some 0

private def rightExtBool (bEmpty kZero : Bool) (d : Fin 3) : Option (Fin 3) :=
  if bEmpty then
    if kZero then match d with | 0 => some 1 | 1 => some 2 | 2 => some 0
    else match d with | 0 => some 1 | 1 => some 0 | 2 => some 0
  else match d with | 0 => none | 1 => some 2 | 2 => some 0

private lemma leftExtMapEEE_eq_bool (a : Word3) (c : Fin 3) :
    leftExtMapEEE a c = leftExtBool (decide (a = [])) c := by
  by_cases ha : a = [] <;> simp [leftExtMapEEE_apply, leftExtBool, ha] <;> rfl

private lemma rightExtMapEEE_eq_bool (k : ℕ) (b : Word3) (d : Fin 3) :
    rightExtMapEEE k b d = rightExtBool (decide (b = [])) (decide (k = 0)) d := by
  by_cases hb : b = [] <;> by_cases hk : k = 0 <;>
    simp [rightExtMapEEE_apply, rightExtBool, hb, hk] <;> rfl

private def leftImgFinset (aEmpty : Bool) (S : Finset (Fin 3)) : Finset (Fin 3) :=
  S.biUnion fun c ↦ match leftExtBool aEmpty c with | some x => {x} | none => ∅

private def rightImgFinset (bEmpty kZero : Bool) (S : Finset (Fin 3)) : Finset (Fin 3) :=
  S.biUnion fun d ↦ match rightExtBool bEmpty kZero d with | some y => {y} | none => ∅

private def extPairOpt (aEmpty bEmpty kZero : Bool) (cd : Fin 3 × Fin 3) :
    Finset (Fin 3 × Fin 3) :=
  match leftExtBool aEmpty cd.1, rightExtBool bEmpty kZero cd.2 with
  | some x, some y => {(x, y)}
  | _, _ => ∅

private lemma setOf_leftExtMapEEE_eq (a : Word3) (S : Finset (Fin 3)) :
    {x : Fin 3 | ∃ c ∈ (S : Set (Fin 3)), leftExtMapEEE a c = some x} =
      ((leftImgFinset (decide (a = [])) S : Finset (Fin 3)) : Set (Fin 3)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, leftImgFinset, Finset.mem_biUnion,
    leftExtMapEEE_eq_bool]
  refine ⟨fun ⟨c, hc, hcx⟩ ↦ ⟨c, hc, by simp [hcx]⟩, fun ⟨c, hc, hmem⟩ ↦ ?_⟩
  cases h : leftExtBool (decide (a = [])) c with
  | none => simp [h] at hmem
  | some z => simp only [h, Finset.mem_singleton] at hmem; exact ⟨c, hc, hmem ▸ h⟩

private lemma setOf_rightExtMapEEE_eq (k : ℕ) (b : Word3) (S : Finset (Fin 3)) :
    {y : Fin 3 | ∃ d ∈ (S : Set (Fin 3)), rightExtMapEEE k b d = some y} =
      ((rightImgFinset (decide (b = [])) (decide (k = 0)) S : Finset (Fin 3)) : Set (Fin 3)) := by
  ext y
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, rightImgFinset, Finset.mem_biUnion,
    rightExtMapEEE_eq_bool]
  refine ⟨fun ⟨d, hd, hdy⟩ ↦ ⟨d, hd, by simp [hdy]⟩, fun ⟨d, hd, hmem⟩ ↦ ?_⟩
  cases h : rightExtBool (decide (b = [])) (decide (k = 0)) d with
  | none => simp [h] at hmem
  | some z => simp only [h, Finset.mem_singleton] at hmem; exact ⟨d, hd, hmem ▸ h⟩

private lemma extSet_eq_biUnion {a b : Word3} {k : ℕ} {S : Finset (Fin 3 × Fin 3)} :
    {p : Fin 3 × Fin 3 | ∃ c d : Fin 3, (c, d) ∈ (S : Set (Fin 3 × Fin 3)) ∧
      leftExtMapEEE a c = some p.1 ∧ rightExtMapEEE k b d = some p.2} =
      ((S.biUnion (extPairOpt (decide (a = [])) (decide (b = [])) (decide (k = 0))) :
        Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, extPairOpt,
    leftExtMapEEE_eq_bool, rightExtMapEEE_eq_bool]
  refine ⟨fun ⟨c, d, hcd, hc, hd⟩ ↦ ⟨(c, d), hcd, by simp [hc, hd]⟩, fun ⟨⟨c, d⟩, hcd, hmem⟩ ↦ ?_⟩
  cases hc : leftExtBool (decide (a = [])) c <;>
    cases hd : rightExtBool (decide (b = [])) (decide (k = 0)) d <;>
    simp only [hc, hd, Finset.notMem_empty, Finset.mem_singleton, Prod.ext_iff] at hmem
  exact ⟨c, d, hcd, hc.trans (congrArg some hmem.1.symm), hd.trans (congrArg some hmem.2.symm)⟩

private lemma extSet_finset_summary {seq : ℕ → ℕ} {n : ℕ} {w : Word3}
    (T : Finset (Fin 3 × Fin 3))
    (hbi : biExtensions (gaussLangSeq seq n) w = (T : Set (Fin 3 × Fin 3))) :
    leftExtensions (gaussLangSeq seq n) w = ((T.image Prod.fst : Finset (Fin 3)) : Set (Fin 3)) ∧
    rightExtensions (gaussLangSeq seq n) w =
      ((T.image Prod.snd : Finset (Fin 3)) : Set (Fin 3)) ∧
    multiplicity (gaussLangSeq seq n) w =
      (T.card : ℤ) - ((T.image Prod.fst).card : ℤ) - ((T.image Prod.snd).card : ℤ) + 1 := by
  have hext := gaussLangSeq_isExtendable seq n
  have hl : leftExtensions (gaussLangSeq seq n) w =
      ((T.image Prod.fst : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [leftExtensions_eq_fst_biExtensions hext.2 w, hbi, Finset.coe_image]
  have hr : rightExtensions (gaussLangSeq seq n) w =
      ((T.image Prod.snd : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [rightExtensions_eq_snd_biExtensions hext.1 w, hbi, Finset.coe_image]
  refine ⟨hl, hr, ?_⟩
  rw [multiplicity_apply, hbi, hl, hr, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Set.ncard_coe_finset]

private lemma rightExtensions_ante_eq_image (seq : ℕ → ℕ) {a v b : Word3}
    (ha : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2])
    (hb : b = [] ∨ b = List.replicate (seq 0) 0)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b))
    (hleft : ∀ c ∈ leftExtensions (gaussLangSeq seq 1) v, (leftExtMapEEE a c).isSome) :
    rightExtensions (gaussLang seq) (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) =
      {y : Fin 3 | ∃ d ∈ rightExtensions (gaussLangSeq seq 1) v,
        rightExtMapEEE (seq 0) b d = some y} := by
  have hext1 := gaussLangSeq_isExtendable seq 1
  rw [rightExtensions_eq_snd_biExtensions (gaussLang_isExtendable seq).1,
    biExtensions_ante_gaussLang seq ha hb hnz hcan]
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨_, _⟩, ⟨_, d, hcd, _, hd⟩, rfl⟩ ↦ ⟨d, (biExtensions_subset_prod _ _ hcd).2, hd⟩,
    fun ⟨d, hd, hdy⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := hext1.1 (v ++ [d]) hd
  have hcd : (c, d) ∈ biExtensions (gaussLangSeq seq 1) v :=
    mem_biExtensions_iff.2 (by simpa [List.append_assoc] using hc)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hleft c (biExtensions_subset_prod _ _ hcd).1)
  exact ⟨(x, y), ⟨c, d, hcd, hx, hdy⟩, rfl⟩

private lemma leftExtensions_ante_subset (seq : ℕ → ℕ) {a v b : Word3}
    (ha : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2])
    (hb : b = [] ∨ b = List.replicate (seq 0) 0)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)) :
    leftExtensions (gaussLang seq) (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) ⊆
      {x : Fin 3 | ∃ c ∈ leftExtensions (gaussLangSeq seq 1) v, leftExtMapEEE a c = some x} := by
  rw [leftExtensions_eq_fst_biExtensions (gaussLang_isExtendable seq).2,
    biExtensions_ante_gaussLang seq ha hb hnz hcan]
  rintro x ⟨⟨_, _⟩, ⟨c, _, hcd, hcx, _⟩, rfl⟩
  exact ⟨c, (biExtensions_subset_prod _ _ hcd).1, hcx⟩

private lemma leftExtensions_ante_eq_image_of_right (seq : ℕ → ℕ) {a v b : Word3}
    (ha : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2])
    (hb : b = [] ∨ b = List.replicate (seq 0) 0)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b))
    (hright : ∀ c ∈ leftExtensions (gaussLangSeq seq 1) v,
      ∃ d, (c, d) ∈ biExtensions (gaussLangSeq seq 1) v ∧
        (rightExtMapEEE (seq 0) b d).isSome) :
    leftExtensions (gaussLang seq) (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) =
      {x : Fin 3 | ∃ c ∈ leftExtensions (gaussLangSeq seq 1) v,
        leftExtMapEEE a c = some x} := by
  rw [leftExtensions_eq_fst_biExtensions (gaussLang_isExtendable seq).2,
    biExtensions_ante_gaussLang seq ha hb hnz hcan]
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨_, _⟩, ⟨c, _, hcd, hx, _⟩, rfl⟩ ↦ ⟨c, (biExtensions_subset_prod _ _ hcd).1, hx⟩,
    fun ⟨c, hc, hcx⟩ ↦ ?_⟩
  obtain ⟨d, hcd, hd⟩ := hright c hc; obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hd
  exact ⟨(x, y), ⟨c, d, hcd, hcx, hy⟩, rfl⟩

private lemma coe_fin3_univ : (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)) = Set.univ := by
  ext x; fin_cases x <;> simp

private lemma coe_fin3_pair_01 : (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) = {0, 1} := by simp
private lemma coe_fin3_pair_02 : (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) = {0, 2} := by simp
private lemma coe_fin3_pair_12 : (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) = {1, 2} := by simp

private lemma set_fin3_ncard_cases (S : Set (Fin 3)) (h2 : 2 ≤ S.ncard) :
    S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = Set.univ := by
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Fin 3), S = (F : Set (Fin 3)) :=
    ⟨(Set.toFinite S).toFinset, (Set.Finite.coe_toFinset (Set.toFinite S)).symm⟩
  rw [Set.ncard_coe_finset] at h2
  have hc : F = {0, 1} ∨ F = {0, 2} ∨ F = {1, 2} ∨ F = {0, 1, 2} := by revert F h2; decide
  rcases hc with rfl | rfl | rfl | rfl
  exacts [Or.inl coe_fin3_pair_01, Or.inr (Or.inl coe_fin3_pair_02),
    Or.inr (Or.inr (Or.inl coe_fin3_pair_12)), Or.inr (Or.inr (Or.inr coe_fin3_univ))]

private lemma set_fin3_ncard2_cases (S : Set (Fin 3)) (h2 : S.ncard = 2) :
    S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} := by
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Fin 3), S = (F : Set (Fin 3)) :=
    ⟨(Set.toFinite S).toFinset, (Set.Finite.coe_toFinset (Set.toFinite S)).symm⟩
  rw [Set.ncard_coe_finset] at h2
  have hc : F = {0, 1} ∨ F = {0, 2} ∨ F = {1, 2} := by revert F h2; decide
  rcases hc with rfl | rfl | rfl
  exacts [Or.inl coe_fin3_pair_01, Or.inr (Or.inl coe_fin3_pair_02),
    Or.inr (Or.inr coe_fin3_pair_12)]

private lemma set_fin3_ncard3_eq_univ (S : Set (Fin 3)) (h3 : S.ncard = 3) : S = Set.univ := by
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Fin 3), S = (F : Set (Fin 3)) :=
    ⟨(Set.toFinite S).toFinset, (Set.Finite.coe_toFinset (Set.toFinite S)).symm⟩
  rw [Set.ncard_coe_finset] at h3
  have hc : F = {0, 1, 2} := by revert F h3; decide
  rw [hc, coe_fin3_univ]

private lemma pair_02_ne_12 : ({(0 : Fin 3), 2} : Set (Fin 3)) ≠ {1, 2} := by
  intro h; have := Set.ext_iff.1 h 0; simp at this

/-! ### 1. Extended Images of Bispecial Words (`prop:ext-img-list` and `lem:eee-left-ext`) -/

/-- Left-boundary characterization for canonical extended images (`prop:ext-img-list`, part 1).
Note that `IsCanonicalPrefixEEE (seq 0) a w` is essential for `E⁻(v) = {1, 2}`. -/
theorem prop_ext_img_left (seq : ℕ → ℕ) {v a b : Word3}
    (hage : 1 ≤ bispecialAgeEEE (shiftSeq seq 1) v)
    (ha : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2])
    (hb : b = [] ∨ b = List.replicate (seq 0) 0)
    (hcan : IsCanonicalPrefixEEE (seq 0) a (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b))
    (hbis : (gaussLang seq).IsBispecial (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)) :
    (leftExtensions (gaussLangSeq seq 1) v = {0, 2} →
      a = [] ∧ leftExtensions (gaussLang seq) (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) =
        {1, 2}) ∧
    (leftExtensions (gaussLangSeq seq 1) v = {1, 2} →
      a = List.replicate (seq 0) 0 ++ [2] ∧
      leftExtensions (gaussLang seq) (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) =
        {0, 2}) := by
  have hnz := nz_of_subst_nz (k := seq 0) (a := a) (b := b) (nz_of_age_pos hage)
  have hsub := leftExtensions_ante_subset seq ha hb hnz hcan
  have hcard2 : 2 ≤ (leftExtensions (gaussLang seq)
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)).ncard :=
    Language.isLeftSpecial_iff.1 hbis.1
  have himg : ∀ (aEmpty : Bool) (L T : Finset (Fin 3)),
      leftImgFinset aEmpty L = T → T.card ≤ 2 →
      decide (a = []) = aEmpty → leftExtensions (gaussLangSeq seq 1) v = (L : Set (Fin 3)) →
      leftExtensions (gaussLang seq) (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) =
        (T : Set (Fin 3)) := fun aEmpty L T hT hTc hae hLv ↦ by
    have hsub' : leftExtensions (gaussLang seq)
        (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) ⊆ (T : Set (Fin 3)) :=
      hsub.trans (by rw [hLv, setOf_leftExtMapEEE_eq, hae, hT])
    exact Set.eq_of_subset_of_ncard_le hsub' (by rw [Set.ncard_coe_finset]; omega) (Set.toFinite _)
  have hbad : ∀ (aEmpty : Bool) (L : Finset (Fin 3)) (x : Fin 3),
      leftImgFinset aEmpty L = {x} → decide (a = []) = aEmpty →
      leftExtensions (gaussLangSeq seq 1) v = (L : Set (Fin 3)) → False :=
    fun aEmpty L x hT hae hLv ↦ by
      have hsub1 : leftExtensions (gaussLang seq)
          (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) ⊆ ({x} : Finset (Fin 3)) :=
        hsub.trans (by rw [hLv, setOf_leftExtMapEEE_eq, hae, hT])
      have := (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_coe_finset, Finset.card_singleton]); omega
  constructor
  · intro hv02; rcases ha with rfl | rfl
    · exact ⟨rfl, (himg true {0, 2} {1, 2} (by decide) (by decide) rfl
        (hv02.trans coe_fin3_pair_02.symm)).trans coe_fin3_pair_12⟩
    · exact False.elim (hbad false {0, 2} 0 (by decide) (decide_eq_false (by simp))
        (hv02.trans coe_fin3_pair_02.symm))
  · intro hv12; rcases ha with rfl | rfl
    · exact False.elim (hbad true {1, 2} 2 (by decide) rfl (hv12.trans coe_fin3_pair_12.symm))
    · exact ⟨rfl, (himg false {1, 2} {0, 2} (by decide) (by decide) (decide_eq_false (by simp))
        (hv12.trans coe_fin3_pair_12.symm)).trans coe_fin3_pair_02⟩

/-- Full characterization of canonical extended images (`prop:ext-img-list`).
Covers left boundary `a`, right boundary `b`, membership/bispeciality of `w_±`, and exact
formulas for `E⁻(w)` and `E⁺(w)`. -/
theorem prop_ext_img_list (seq : ℕ → ℕ) {v : Word3}
    (_hvb : (gaussLangSeq seq 1).IsBispecial v)
    (hage : 1 ≤ bispecialAgeEEE (shiftSeq seq 1) v)
    (hle : leftExtensions (gaussLangSeq seq 1) v = {0, 2} ∨
           leftExtensions (gaussLangSeq seq 1) v = {1, 2}) :
    let a := if leftExtensions (gaussLangSeq seq 1) v = {0, 2} then []
      else List.replicate (seq 0) 0 ++ [2]
    let w₀ := a ++ substWord (gaussSubstEEE (seq 0)) v
    let w₁ := a ++ substWord (gaussSubstEEE (seq 0)) v ++ List.replicate (seq 0) 0
    (leftExtensions (gaussLangSeq seq 1) v = {0, 2} →
      IsCanonicalPrefixEEE (seq 0) [] (substWord (gaussSubstEEE (seq 0)) v) ∧
      IsCanonicalPrefixEEE (seq 0) []
        (substWord (gaussSubstEEE (seq 0)) v ++ List.replicate (seq 0) 0)) ∧
    (∀ a' b' : Word3,
      (a' = [] ∨ a' = List.replicate (seq 0) 0 ++ [2]) →
      (b' = [] ∨ b' = List.replicate (seq 0) 0) →
      IsCanonicalPrefixEEE (seq 0) a' (a' ++ substWord (gaussSubstEEE (seq 0)) v ++ b') →
      (gaussLang seq).IsBispecial (a' ++ substWord (gaussSubstEEE (seq 0)) v ++ b') →
      a' = a ∧
      leftExtensions (gaussLang seq) (a' ++ substWord (gaussSubstEEE (seq 0)) v ++ b') =
        (if leftExtensions (gaussLangSeq seq 1) v = {0, 2} then {1, 2} else {0, 2}) ∧
      ((rightExtensions (gaussLangSeq seq 1) v = {0, 1} ∨
        rightExtensions (gaussLangSeq seq 1) v = {0, 2}) → b' = []) ∧
      (rightExtensions (gaussLangSeq seq 1) v = {1, 2} → b' = List.replicate (seq 0) 0) ∧
      (rightExtensions (gaussLangSeq seq 1) v = Set.univ → seq 0 = 0 → b' = []) ∧
      (rightExtensions (gaussLangSeq seq 1) v = Set.univ → 1 ≤ seq 0 →
        b' = [] ∨ b' = List.replicate (seq 0) 0)) ∧
    ((rightExtensions (gaussLangSeq seq 1) v = {0, 1} ∨
      rightExtensions (gaussLangSeq seq 1) v = {0, 2}) →
      (gaussLang seq).IsBispecial w₀) ∧
    (rightExtensions (gaussLangSeq seq 1) v = {1, 2} → (gaussLang seq).IsBispecial w₁) ∧
    (rightExtensions (gaussLangSeq seq 1) v = Set.univ → seq 0 = 0 →
      (gaussLang seq).IsBispecial w₀ ∧ rightExtensions (gaussLang seq) w₀ = Set.univ) ∧
    (rightExtensions (gaussLangSeq seq 1) v = Set.univ → 1 ≤ seq 0 →
      (gaussLang seq).IsBispecial w₀ ∧ rightExtensions (gaussLang seq) w₀ = {0, 1} ∧
      w₁ ∈ gaussLang seq ∧ rightExtensions (gaussLang seq) w₁ = {0, 2} ∧
      (gaussLang seq).IsRightSpecial w₁) := by
  intro a w₀ w₁
  have hnz_v := nz_of_age_pos hage
  have ha_mem : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2] := by
    dsimp only [a]; split_ifs <;> simp
  have hcan_for : ∀ b', IsCanonicalPrefixEEE (seq 0) a
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b') := fun b' ↦ by
    dsimp only [a]; split_ifs with h02
    · rw [List.nil_append]
      exact isCanonicalPrefixEEE_nil_of_zero_mem_leftExtensions seq (by rw [h02]; simp) hnz_v
    · exact isCanonicalPrefixEEE_max (seq 0) v b'
  have hleft_some : ∀ c ∈ leftExtensions (gaussLangSeq seq 1) v, (leftExtMapEEE a c).isSome := by
    intro c hc; rw [leftExtMapEEE_eq_bool]; dsimp only [a]; split_ifs with h02
    · rw [h02] at hc; rcases hc with rfl | rfl <;> simp [leftExtBool]
    · rw [hle.resolve_left h02] at hc
      have hne : decide (List.replicate (seq 0) (0 : Fin 3) ++ [2] = []) = false :=
        decide_eq_false (by simp)
      rw [hne]; rcases hc with rfl | rfl <;> simp [leftExtBool]
  have hright_a : ∀ {b'}, (b' = [] ∨ b' = List.replicate (seq 0) 0) →
      rightExtensions (gaussLang seq) (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b') =
        {y : Fin 3 | ∃ d ∈ rightExtensions (gaussLangSeq seq 1) v,
          rightExtMapEEE (seq 0) b' d = some y} := fun {b'} hb' ↦
    rightExtensions_ante_eq_image seq ha_mem hb' (nz_of_subst_nz hnz_v) (hcan_for b') hleft_some
  have hleft_card : ∀ {b'}, (b' = [] ∨ b' = List.replicate (seq 0) 0) →
      (∀ c ∈ leftExtensions (gaussLangSeq seq 1) v,
        ∃ d, (c, d) ∈ biExtensions (gaussLangSeq seq 1) v ∧
          (rightExtMapEEE (seq 0) b' d).isSome) →
      (leftExtensions (gaussLang seq) (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b')).ncard =
        2 := fun {b'} hb' hsurv ↦ by
    rw [leftExtensions_ante_eq_image_of_right seq ha_mem hb' (nz_of_subst_nz hnz_v) (hcan_for b')
      hsurv]
    dsimp only [a]; split_ifs with h02
    · rw [h02, ← coe_fin3_pair_02, setOf_leftExtMapEEE_eq, decide_eq_true rfl,
        show leftImgFinset true {0, 2} = ({1, 2} : Finset (Fin 3)) by decide,
        Set.ncard_coe_finset]; decide
    · have hne : decide (List.replicate (seq 0) (0 : Fin 3) ++ [2] = []) = false :=
        decide_eq_false (by simp)
      rw [hle.resolve_left h02, ← coe_fin3_pair_12, setOf_leftExtMapEEE_eq, hne,
        show leftImgFinset false {1, 2} = ({0, 2} : Finset (Fin 3)) by decide,
        Set.ncard_coe_finset]; decide
  have hsurv_nil : ∀ c ∈ leftExtensions (gaussLangSeq seq 1) v,
      ∃ d, (c, d) ∈ biExtensions (gaussLangSeq seq 1) v ∧
        (rightExtMapEEE (seq 0) [] d).isSome := fun c hc ↦ by
    obtain ⟨d, hd⟩ := (gaussLangSeq_isExtendable seq 1).2 ([c] ++ v) hc
    refine ⟨d, mem_biExtensions_iff.2 (by simpa [List.append_assoc] using hd), ?_⟩
    rw [rightExtMapEEE_eq_bool, decide_eq_true rfl]
    fin_cases d <;> cases decide (seq 0 = 0) <;> decide
  have hright_fin : ∀ {b'} (R : Finset (Fin 3)),
      (b' = [] ∨ b' = List.replicate (seq 0) 0) →
      rightExtensions (gaussLangSeq seq 1) v = (R : Set (Fin 3)) →
      rightExtensions (gaussLang seq) (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b') =
        ((rightImgFinset (decide (b' = [])) (decide (seq 0 = 0)) R : Finset (Fin 3)) :
          Set (Fin 3)) := fun {b'} R hb' hR ↦ by
    rw [hright_a hb', hR, setOf_rightExtMapEEE_eq]
  have hne_rep : 1 ≤ seq 0 → decide (List.replicate (seq 0) (0 : Fin 3) = []) = false :=
    fun hk ↦ decide_eq_false (by simp; omega)
  have hw₀_nil : w₀ = a ++ substWord (gaussSubstEEE (seq 0)) v ++ [] := (List.append_nil _).symm
  have hrc_false : ∀ {b'} (R : Finset (Fin 3)) (x : Fin 3),
      (b' = [] ∨ b' = List.replicate (seq 0) 0) →
      rightExtensions (gaussLangSeq seq 1) v = (R : Set (Fin 3)) →
      rightImgFinset (decide (b' = [])) (decide (seq 0 = 0)) R = {x} →
      ¬ (gaussLang seq).IsRightSpecial (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b') := by
    intro b' R x hb' hR hT hrs
    have hc := Language.isRightSpecial_iff.1 hrs
    rw [hright_fin R hb' hR, hT, Set.ncard_coe_finset, Finset.card_singleton] at hc; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h02
    have hc := isCanonicalPrefixEEE_nil_of_zero_mem_leftExtensions seq
      (b := []) (by rw [h02]; simp) hnz_v
    exact ⟨by simpa using hc,
      isCanonicalPrefixEEE_nil_of_zero_mem_leftExtensions seq (by rw [h02]; simp) hnz_v⟩
  · intro a' b' ha' hb' hcan' hbis'
    have hleft_res := prop_ext_img_left seq hage ha' hb' hcan' hbis'
    have ha_eq : a' = a := by
      dsimp only [a]; split_ifs with h02
      exacts [(hleft_res.1 h02).1, (hleft_res.2 (hle.resolve_left h02)).1]
    have hle_eq : leftExtensions (gaussLang seq)
        (a' ++ substWord (gaussSubstEEE (seq 0)) v ++ b') =
        if leftExtensions (gaussLangSeq seq 1) v = {0, 2} then {1, 2} else {0, 2} := by
      split_ifs with h02
      exacts [(hleft_res.1 h02).2, (hleft_res.2 (hle.resolve_left h02)).2]
    subst ha_eq
    refine ⟨rfl, hle_eq, ?_, ?_, ?_, fun _ _ ↦ hb'⟩
    · rintro (hR | hR) <;> rcases hb' with rfl | rfl
      · rfl
      · by_cases hk : seq 0 = 0
        · simp [hk]
        · exact absurd hbis'.2 (hrc_false {0, 1} 2 (Or.inr rfl)
            (hR.trans coe_fin3_pair_01.symm)
            (by rw [hne_rep (Nat.pos_of_ne_zero hk)]; cases decide (seq 0 = 0) <;> decide))
      · rfl
      · by_cases hk : seq 0 = 0
        · simp [hk]
        · exact absurd hbis'.2 (hrc_false {0, 2} 0 (Or.inr rfl)
            (hR.trans coe_fin3_pair_02.symm)
            (by rw [hne_rep (Nat.pos_of_ne_zero hk)]; cases decide (seq 0 = 0) <;> decide))
    · intro hR; rcases hb' with rfl | rfl
      · by_cases hk : seq 0 = 0
        · simp [hk]
        · exact absurd hbis'.2 (hrc_false {1, 2} 0 (Or.inl rfl)
            (hR.trans coe_fin3_pair_12.symm)
            (by rw [decide_eq_true rfl, decide_eq_false hk]; decide))
      · rfl
    · intro _ hk; rcases hb' with rfl | rfl <;> simp [hk]
  · intro hR
    have hcard_l := hleft_card (Or.inl rfl) hsurv_nil
    have hcard_r : (rightExtensions (gaussLang seq) w₀).ncard = 2 := by
      rw [hw₀_nil]
      rcases hR with hR | hR
      · rw [hright_fin {0, 1} (Or.inl rfl) (hR.trans coe_fin3_pair_01.symm), decide_eq_true rfl,
          Set.ncard_coe_finset]; cases decide (seq 0 = 0) <;> decide
      · rw [hright_fin {0, 2} (Or.inl rfl) (hR.trans coe_fin3_pair_02.symm), decide_eq_true rfl,
          Set.ncard_coe_finset]; cases decide (seq 0 = 0) <;> decide
    rw [hw₀_nil]
    exact ⟨by rw [Language.isLeftSpecial_iff, hcard_l],
      by rw [Language.isRightSpecial_iff, ← hw₀_nil, hcard_r]⟩
  · intro hR
    have hsurv : ∀ c ∈ leftExtensions (gaussLangSeq seq 1) v,
        ∃ d, (c, d) ∈ biExtensions (gaussLangSeq seq 1) v ∧
          (rightExtMapEEE (seq 0) (List.replicate (seq 0) 0) d).isSome := fun c hc ↦ by
      obtain ⟨d, hd⟩ := (gaussLangSeq_isExtendable seq 1).2 ([c] ++ v) hc
      have hcd : (c, d) ∈ biExtensions (gaussLangSeq seq 1) v :=
        mem_biExtensions_iff.2 (by simpa [List.append_assoc] using hd)
      have hdR : d ∈ rightExtensions (gaussLangSeq seq 1) v := (biExtensions_subset_prod _ _ hcd).2
      rw [hR] at hdR; refine ⟨d, hcd, ?_⟩
      rw [rightExtMapEEE_eq_bool, decide_replicate_eq_nil]
      cases decide (seq 0 = 0) <;> rcases hdR with rfl | rfl <;> decide
    have hcard_l := hleft_card (Or.inr rfl) hsurv
    have hcard_r : (rightExtensions (gaussLang seq) w₁).ncard = 2 := by
      rw [hright_fin {1, 2} (Or.inr rfl) (hR.trans coe_fin3_pair_12.symm),
        decide_replicate_eq_nil, Set.ncard_coe_finset]
      cases decide (seq 0 = 0) <;> decide
    exact ⟨by dsimp only [w₁]; rw [Language.isLeftSpecial_iff, hcard_l],
      by rw [Language.isRightSpecial_iff, hcard_r]⟩
  · intro hR hk
    have hcard_l := hleft_card (Or.inl rfl) hsurv_nil
    have hr_eq : rightExtensions (gaussLang seq) w₀ = Set.univ := by
      rw [hw₀_nil, hright_fin {0, 1, 2} (Or.inl rfl) (hR.trans coe_fin3_univ.symm),
        decide_eq_true rfl, decide_eq_true hk,
        show rightImgFinset true true {0, 1, 2} = ({0, 1, 2} : Finset (Fin 3)) by decide,
        coe_fin3_univ]
    refine ⟨⟨by rw [Language.isLeftSpecial_iff]; simpa [w₀] using hcard_l.ge,
      by rw [Language.isRightSpecial_iff, hr_eq, Set.ncard_univ, Nat.card_fin]; decide⟩, hr_eq⟩
  · intro hR hk
    have hcard_l := hleft_card (Or.inl rfl) hsurv_nil
    have hk0 : decide (seq 0 = 0) = false := decide_eq_false (by omega)
    have hr₀ : rightExtensions (gaussLang seq) w₀ = {0, 1} := by
      rw [hw₀_nil, hright_fin {0, 1, 2} (Or.inl rfl) (hR.trans coe_fin3_univ.symm),
        decide_eq_true rfl, hk0,
        show rightImgFinset true false {0, 1, 2} = ({0, 1} : Finset (Fin 3)) by decide,
        coe_fin3_pair_01]
    have hr₁ : rightExtensions (gaussLang seq) w₁ = {0, 2} := by
      rw [hright_fin {0, 1, 2} (Or.inr rfl) (hR.trans coe_fin3_univ.symm), hne_rep hk, hk0,
        show rightImgFinset false false {0, 1, 2} = ({0, 2} : Finset (Fin 3)) by decide,
        coe_fin3_pair_02]
    exact ⟨⟨by rw [Language.isLeftSpecial_iff]; simpa [w₀] using hcard_l.ge,
        by rw [Language.isRightSpecial_iff, hr₀, Set.ncard_pair (by decide)]⟩, hr₀,
      (gaussLang seq).append_right_mem
        (mem_rightExtensions_iff.1 (by rw [hr₁]; exact Set.mem_insert (0 : Fin 3) _)),
      hr₁, by rw [Language.isRightSpecial_iff, hr₁, Set.ncard_pair (by decide)]⟩

private lemma iterAnteEEE_shift_one (seq : ℕ → ℕ) (w : Word3) (m : ℕ) :
    iterAnteEEE (shiftSeq seq 1) (anteMapEEE seq w) m = iterAnteEEE seq w (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterAnteEEE_succ, ih, shiftSeq_add, show 1 + m = m + 1 by omega, ← iterAnteEEE_succ]

/-- Left-extension dichotomy and parity (`lem:eee-left-ext`, repaired for neutral `1^j`
descendants). Every bispecial word `w` of age `m ≥ 1` has `E⁻(w) ∈ {{0, 2}, {1, 2}}`; if its
age-1 ancestor has `E⁻ = {0, 2}`, then odd `m` gives `E⁻(w) = {0, 2}` and even `m` gives
`E⁻(w) = {1, 2}` (and reversed for `1^j`). -/
theorem lem_eee_left_ext (seq : ℕ → ℕ) {w : Word3}
    (hw : w ∈ gaussLang seq) (hbis : (gaussLang seq).IsBispecial w)
    (hage : 1 ≤ bispecialAgeEEE seq w) :
    (leftExtensions (gaussLang seq) w = {0, 2} ∨
     leftExtensions (gaussLang seq) w = {1, 2}) ∧
    (let m := bispecialAgeEEE seq w
     let v₁ := iterAnteEEE seq w (m - 1)
     (leftExtensions (gaussLangSeq seq (m - 1)) v₁ = {0, 2} →
       (m % 2 = 1 → leftExtensions (gaussLang seq) w = {0, 2}) ∧
       (m % 2 = 0 → leftExtensions (gaussLang seq) w = {1, 2})) ∧
     (leftExtensions (gaussLangSeq seq (m - 1)) v₁ = {1, 2} →
       (m % 2 = 1 → leftExtensions (gaussLang seq) w = {1, 2}) ∧
       (m % 2 = 0 → leftExtensions (gaussLang seq) w = {0, 2}))) := by
  have hmain : ∀ m : ℕ, 1 ≤ m → ∀ (seq' : ℕ → ℕ) (u : Word3),
      bispecialAgeEEE seq' u = m → u ∈ gaussLang seq' → (gaussLang seq').IsBispecial u →
      (leftExtensions (gaussLang seq') u = {0, 2} ∨
       leftExtensions (gaussLang seq') u = {1, 2}) ∧
      (leftExtensions (gaussLangSeq seq' (m - 1)) (iterAnteEEE seq' u (m - 1)) = {0, 2} →
        (m % 2 = 1 → leftExtensions (gaussLang seq') u = {0, 2}) ∧
        (m % 2 = 0 → leftExtensions (gaussLang seq') u = {1, 2})) ∧
      (leftExtensions (gaussLangSeq seq' (m - 1)) (iterAnteEEE seq' u (m - 1)) = {1, 2} →
        (m % 2 = 1 → leftExtensions (gaussLang seq') u = {1, 2}) ∧
        (m % 2 = 0 → leftExtensions (gaussLang seq') u = {0, 2})) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm seq' u hm_eq hu hbu
      rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
      · have hdisj : leftExtensions (gaussLang seq') u = {0, 2} ∨
            leftExtensions (gaussLang seq') u = {1, 2} := by
          rcases (eee_age_one_factors seq').1 u hu hbu hm_eq with
            ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩
          exacts [Or.inr h, Or.inl h, Or.inl h, Or.inl h]
        simp only [Nat.sub_self, iterAnteEEE_zero, ← gaussLang_def]
        exact ⟨hdisj, fun h ↦ ⟨fun _ ↦ h, fun hmod ↦ by simp at hmod⟩,
          fun h ↦ ⟨fun _ ↦ h, fun hmod ↦ by simp at hmod⟩⟩
      · have hnz := nz_of_age_pos (by omega : 1 ≤ bispecialAgeEEE seq' u)
        obtain ⟨v, a, b, hvb, ha, hb, hcan, hu_eq⟩ := cor_possible_ext_image seq' hu hnz hbu
        have hv_mem' : v ∈ gaussLang (shiftSeq seq' 1) := by
          rw [← gaussLangSeq_eq_gaussLang_shiftSeq]; exact mem_of_isBispecial hvb
        have hvb' : (gaussLang (shiftSeq seq' 1)).IsBispecial v := by
          rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
        have hv_mem : v ∈ gaussLangSeq seq' 1 := by rwa [gaussLangSeq_eq_gaussLang_shiftSeq]
        have hv_eq : v = anteMapEEE seq' u := (anteMapEEE_eq_of seq' hu hnz hv_mem
          (ha.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _))
          (hb.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
          hcan hu_eq).symm
        have hage_v := bispecialAgeEEE_anteMapEEE seq' hnz
        rw [hm_eq, ← hv_eq] at hage_v
        have hrec := ih (m - 1) (by omega) (by omega) (shiftSeq seq' 1) v (by omega) hv_mem' hvb'
        have hiter : iterAnteEEE (shiftSeq seq' 1) v (m - 1 - 1) = iterAnteEEE seq' u (m - 1) := by
          rw [hv_eq, iterAnteEEE_shift_one, show m - 1 - 1 + 1 = m - 1 by omega]
        have hlang : gaussLangSeq (shiftSeq seq' 1) (m - 1 - 1) = gaussLangSeq seq' (m - 1) := by
          rw [gaussLangSeq_shiftSeq, show 1 + (m - 1 - 1) = m - 1 by omega]
        rw [hiter, hlang, ← gaussLangSeq_eq_gaussLang_shiftSeq] at hrec
        have hleft := prop_ext_img_left seq' (by omega) ha hb (hu_eq ▸ hcan) (hu_eq ▸ hbu)
        refine ⟨?_, ?_, ?_⟩
        · rw [hu_eq]
          exact hrec.1.elim (fun h ↦ Or.inr (hleft.1 h).2) (fun h ↦ Or.inl (hleft.2 h).2)
        all_goals intro hbase; constructor <;> intro hmod <;> rw [hu_eq]
        · exact (hleft.2 ((hrec.2.1 hbase).2 (by omega))).2
        · exact (hleft.1 ((hrec.2.1 hbase).1 (by omega))).2
        · exact (hleft.1 ((hrec.2.2 hbase).2 (by omega))).2
        · exact (hleft.2 ((hrec.2.2 hbase).1 (by omega))).2
  exact hmain (bispecialAgeEEE seq w) hage seq w rfl hw hbis

/-- Errata counterexample refuting the literal odd-age claim of Lemma `\ref{lem:eee-left-ext}`
(`L1572`): for `seq ≡ 1`, `w = [1]` is bispecial of age `1` in `gaussLang seq` with
`E⁻([1]) = {1, 2} ≠ {0, 2}`. -/
theorem counterexample_lem_eee_left_ext_rep1 :
    let seq : ℕ → ℕ := fun _ ↦ 1
    [1] ∈ gaussLang seq ∧ (gaussLang seq).IsBispecial [1] ∧ bispecialAgeEEE seq [1] = 1 ∧
      leftExtensions (gaussLang seq) [1] = {(1 : Fin 3), 2} ∧
      leftExtensions (gaussLang seq) [1] ≠ {(0 : Fin 3), 2} := by
  intro seq
  have h1 := biExtensions_rep1_k1 seq 0 (by simp [seq])
  rw [← gaussLang_def] at h1; simp only [seq, List.replicate_one] at h1
  have hmem : [1] ∈ gaussLang seq := letter_mem_gaussLangSeq seq 0 1
  have hnz : (1 : Fin 3) ∈ ([1] : Word3) ∨ (2 : Fin 3) ∈ ([1] : Word3) := Or.inl (by simp)
  have hante : anteMapEEE seq [1] = [0] := anteMapEEE_eq_of seq hmem hnz
    (letter_mem_gaussLangSeq seq 1 0) (isAnteLeftBoundaryEEE_nil _) (isAnteRightBoundaryEEE_nil _)
    (by rw [isCanonicalPrefixEEE_iff]; intro hp; obtain ⟨_, ht⟩ := hp; simp [seq] at ht)
    (by simp [seq])
  exact ⟨hmem,
    ⟨by rw [Language.isLeftSpecial_iff, h1.2.1, Set.ncard_pair (by decide)],
     by rw [Language.isRightSpecial_iff, h1.2.2.1, Set.ncard_pair (by decide)]⟩,
    by rw [bispecialAgeEEE_anteMapEEE seq hnz, hante,
      (bispecialAgeEEE_eq_zero_iff (shiftSeq seq 1) [0]).2 ⟨1, rfl⟩],
    h1.2.1, fun h ↦ by have := Set.ext_iff.1 (h1.2.1.symm.trans h) 1; simp at this⟩

/-! ### 2. Unique Extended Images and Origination (`cor:eee-originate`) -/

private lemma card_image_prod_eq_of_inj {A B C D : Type*} {S : Set (A × B)}
    {L : Set A} {R : Set B} (hLR : S ⊆ L ×ˢ R)
    {f : A → Option C} {g : B → Option D}
    (hf : ∀ a ∈ L, ∃ c, f a = some c) (hfinj : ∀ a₁ ∈ L, ∀ a₂ ∈ L, f a₁ = f a₂ → a₁ = a₂)
    (hg : ∀ b ∈ R, ∃ d, g b = some d) (hginj : ∀ b₁ ∈ R, ∀ b₂ ∈ R, g b₁ = g b₂ → b₁ = b₂) :
    {p : C × D | ∃ a b, (a, b) ∈ S ∧ f a = some p.1 ∧ g b = some p.2}.ncard = S.ncard := by
  classical
  let φ : {x : A × B // x ∈ S} →
      {p : C × D // p ∈ {p : C × D | ∃ a b, (a, b) ∈ S ∧ f a = some p.1 ∧ g b = some p.2}} :=
    fun ⟨⟨a, b⟩, hab⟩ ↦
      ⟨((hf a (hLR hab).1).choose, (hg b (hLR hab).2).choose),
        a, b, hab, (hf a (hLR hab).1).choose_spec, (hg b (hLR hab).2).choose_spec⟩
  have hbij : Function.Bijective φ := ⟨by
    rintro ⟨⟨a₁, b₁⟩, h1⟩ ⟨⟨a₂, b₂⟩, h2⟩ heq
    have ha : f a₁ = f a₂ := by
      rw [(hf a₁ (hLR h1).1).choose_spec, (hf a₂ (hLR h2).1).choose_spec]
      exact congrArg some (congrArg (fun x ↦ x.1.1) heq)
    have hb : g b₁ = g b₂ := by
      rw [(hg b₁ (hLR h1).2).choose_spec, (hg b₂ (hLR h2).2).choose_spec]
      exact congrArg some (congrArg (fun x ↦ x.1.2) heq)
    exact Subtype.ext (Prod.ext (hfinj a₁ (hLR h1).1 a₂ (hLR h2).1 ha)
      (hginj b₁ (hLR h1).2 b₂ (hLR h2).2 hb)), by
    rintro ⟨⟨c, d⟩, a, b, hab, hfa, hgb⟩
    refine ⟨⟨(a, b), hab⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact Option.some.inj ((hf a (hLR hab).1).choose_spec.symm.trans hfa)
    · exact Option.some.inj ((hg b (hLR hab).2).choose_spec.symm.trans hgb)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective φ hbij).symm

private lemma ncard_image_option_eq {A B : Type*}
    {S : Set A} (f : A → Option B) (hf : ∀ a ∈ S, ∃ c, f a = some c)
    (hfinj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, f a₁ = f a₂ → a₁ = a₂) :
    {c : B | ∃ a ∈ S, f a = some c}.ncard = S.ncard := by
  classical
  let φ : {a : A // a ∈ S} → {c : B // c ∈ {c : B | ∃ a ∈ S, f a = some c}} :=
    fun ⟨a, ha⟩ ↦ ⟨(hf a ha).choose, a, ha, (hf a ha).choose_spec⟩
  have hbij : Function.Bijective φ := ⟨by
    rintro ⟨a₁, h1⟩ ⟨a₂, h2⟩ heq
    have ha : f a₁ = f a₂ := by
      rw [(hf a₁ h1).choose_spec, (hf a₂ h2).choose_spec]
      exact congrArg some (congrArg Subtype.val heq)
    exact Subtype.ext (hfinj a₁ h1 a₂ h2 ha), by
    rintro ⟨c, a, ha, hfa⟩
    exact ⟨⟨a, ha⟩, Subtype.ext (Option.some.inj ((hf a ha).choose_spec.symm.trans hfa))⟩⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective φ hbij).symm

private lemma leftExtBool_inj_02 :
    (∀ c ∈ ({0, 2} : Finset (Fin 3)), (leftExtBool true c).isSome) ∧
    (∀ c₁ ∈ ({0, 2} : Finset (Fin 3)), ∀ c₂ ∈ ({0, 2} : Finset (Fin 3)),
      leftExtBool true c₁ = leftExtBool true c₂ → c₁ = c₂) := by decide

private lemma leftExtBool_inj_12 :
    (∀ c ∈ ({1, 2} : Finset (Fin 3)), (leftExtBool false c).isSome) ∧
    (∀ c₁ ∈ ({1, 2} : Finset (Fin 3)), ∀ c₂ ∈ ({1, 2} : Finset (Fin 3)),
      leftExtBool false c₁ = leftExtBool false c₂ → c₁ = c₂) := by decide

private lemma rightExtBool_inj_12 (b : Bool) :
    (∀ d ∈ ({1, 2} : Finset (Fin 3)), (rightExtBool b b d).isSome) ∧
    (∀ d₁ ∈ ({1, 2} : Finset (Fin 3)), ∀ d₂ ∈ ({1, 2} : Finset (Fin 3)),
      rightExtBool b b d₁ = rightExtBool b b d₂ → d₁ = d₂) := by cases b <;> decide

private lemma rightExtBool_inj_01 (kz : Bool) :
    (∀ d ∈ ({0, 1} : Finset (Fin 3)), (rightExtBool true kz d).isSome) ∧
    (∀ d₁ ∈ ({0, 1} : Finset (Fin 3)), ∀ d₂ ∈ ({0, 1} : Finset (Fin 3)),
      rightExtBool true kz d₁ = rightExtBool true kz d₂ → d₁ = d₂) := by cases kz <;> decide

private lemma rightExtBool_inj_02 (kz : Bool) :
    (∀ d ∈ ({0, 2} : Finset (Fin 3)), (rightExtBool true kz d).isSome) ∧
    (∀ d₁ ∈ ({0, 2} : Finset (Fin 3)), ∀ d₂ ∈ ({0, 2} : Finset (Fin 3)),
      rightExtBool true kz d₁ = rightExtBool true kz d₂ → d₁ = d₂) := by cases kz <;> decide

private lemma rightExtBool_inj_univ :
    (∀ d : Fin 3, (rightExtBool true true d).isSome) ∧
    (∀ d₁ d₂ : Fin 3, rightExtBool true true d₁ = rightExtBool true true d₂ → d₁ = d₂) := by
  decide

/-- Unique extended image theorem (Section 6.8, `L1585`): when `|E⁺(v)| = 2` or `seq 0 = 0`,
there is a unique bispecial canonical extended image `w = a ++ G_{k₀}(v) ++ b` of `v`, and
`leftExtMapEEE a` and `rightExtMapEEE (seq 0) b` restrict to bijections preserving `|E⁺|` and
`multiplicity`. -/
theorem prop_eee_unique_ext_img (seq : ℕ → ℕ) {v : Word3}
    (hvb : (gaussLangSeq seq 1).IsBispecial v)
    (hage : 1 ≤ bispecialAgeEEE (shiftSeq seq 1) v)
    (hun : (rightExtensions (gaussLangSeq seq 1) v).ncard = 2 ∨ seq 0 = 0) :
    (∃! w : Word3, (gaussLang seq).IsBispecial w ∧
      ∃ a b : Word3, (a = [] ∨ a = List.replicate (seq 0) 0 ++ [2]) ∧
        (b = [] ∨ b = List.replicate (seq 0) 0) ∧
        IsCanonicalPrefixEEE (seq 0) a w ∧
        w = a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) ∧
    (∀ w a b : Word3,
      (a = [] ∨ a = List.replicate (seq 0) 0 ++ [2]) →
      (b = [] ∨ b = List.replicate (seq 0) 0) →
      IsCanonicalPrefixEEE (seq 0) a w →
      w = a ++ substWord (gaussSubstEEE (seq 0)) v ++ b →
      (gaussLang seq).IsBispecial w →
      ((rightExtensions (gaussLang seq) w).ncard =
        (rightExtensions (gaussLangSeq seq 1) v).ncard ∧
       multiplicity (gaussLang seq) w = multiplicity (gaussLangSeq seq 1) v) ∧
      (∀ c ∈ leftExtensions (gaussLangSeq seq 1) v,
        ∃ x ∈ leftExtensions (gaussLang seq) w, leftExtMapEEE a c = some x) ∧
      (∀ x ∈ leftExtensions (gaussLang seq) w,
        ∃! c, c ∈ leftExtensions (gaussLangSeq seq 1) v ∧ leftExtMapEEE a c = some x) ∧
      (∀ d ∈ rightExtensions (gaussLangSeq seq 1) v,
        ∃ y ∈ rightExtensions (gaussLang seq) w, rightExtMapEEE (seq 0) b d = some y) ∧
      (∀ y ∈ rightExtensions (gaussLang seq) w,
        ∃! d, d ∈ rightExtensions (gaussLangSeq seq 1) v ∧
          rightExtMapEEE (seq 0) b d = some y)) := by
  have hv_disj : leftExtensions (gaussLangSeq seq 1) v = {0, 2} ∨
      leftExtensions (gaussLangSeq seq 1) v = {1, 2} := by
    have hdisj := (lem_eee_left_ext (shiftSeq seq 1)
      (by rw [← gaussLangSeq_eq_gaussLang_shiftSeq]; exact mem_of_isBispecial hvb)
      (by rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]) hage).1
    rwa [← gaussLangSeq_eq_gaussLang_shiftSeq] at hdisj
  have hlist := prop_ext_img_list seq hvb hage hv_disj
  let a : Word3 := if leftExtensions (gaussLangSeq seq 1) v = {0, 2} then []
    else List.replicate (seq 0) 0 ++ [2]
  let b : Word3 :=
    if rightExtensions (gaussLangSeq seq 1) v = {1, 2} then List.replicate (seq 0) 0 else []
  let w : Word3 := a ++ substWord (gaussSubstEEE (seq 0)) v ++ b
  have ha_mem : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2] := by
    dsimp only [a]; split_ifs <;> simp
  have hb_mem : b = [] ∨ b = List.replicate (seq 0) 0 := by dsimp only [b]; split_ifs <;> simp
  have hnz_v := nz_of_age_pos hage
  have hcan_a : IsCanonicalPrefixEEE (seq 0) a w := by
    dsimp only [w, a]; split_ifs with h02
    · rw [List.nil_append]
      exact isCanonicalPrefixEEE_nil_of_zero_mem_leftExtensions seq (by rw [h02]; simp) hnz_v
    · exact isCanonicalPrefixEEE_max (seq 0) v b
  have hrcard_v : (rightExtensions (gaussLangSeq seq 1) v = {0, 1} ∨
      rightExtensions (gaussLangSeq seq 1) v = {0, 2} ∨
      rightExtensions (gaussLangSeq seq 1) v = {1, 2}) ∨
      (rightExtensions (gaussLangSeq seq 1) v = Set.univ ∧ seq 0 = 0) := by
    rcases hun with hc2 | hk0
    · exact Or.inl (set_fin3_ncard2_cases _ hc2)
    · rcases set_fin3_ncard_cases _ (Language.isRightSpecial_iff.1 hvb.2) with h | h | h | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Or.inl h)),
        Or.inl (Or.inr (Or.inr h)), Or.inr ⟨h, hk0⟩]
  have hbis_w : (gaussLang seq).IsBispecial w := by
    dsimp only [w, b]; split_ifs with h12
    · exact hlist.2.2.2.1 h12
    · rw [List.append_nil]
      rcases hrcard_v with (hR | hR | hR) | ⟨hR, hk0⟩
      exacts [hlist.2.2.1 (Or.inl hR), hlist.2.2.1 (Or.inr hR), absurd hR h12,
        (hlist.2.2.2.2.1 hR hk0).1]
  have hab_eq : ∀ a' b' : Word3,
      (a' = [] ∨ a' = List.replicate (seq 0) 0 ++ [2]) →
      (b' = [] ∨ b' = List.replicate (seq 0) 0) →
      IsCanonicalPrefixEEE (seq 0) a' (a' ++ substWord (gaussSubstEEE (seq 0)) v ++ b') →
      (gaussLang seq).IsBispecial (a' ++ substWord (gaussSubstEEE (seq 0)) v ++ b') →
      a' = a ∧ b' = b := fun a' b' ha' hb' hcan' hbis' ↦ by
    obtain ⟨ha_eq, _, h12, h2, h3, _⟩ := hlist.2.1 a' b' ha' hb' hcan' hbis'
    refine ⟨ha_eq, ?_⟩
    dsimp only [b]; split_ifs with hR12
    · exact h2 hR12
    · rcases hrcard_v with (hR | hR | hR) | ⟨hR, hk0⟩
      exacts [h12 (Or.inl hR), h12 (Or.inr hR), absurd hR hR12, h3 hR hk0]
  refine ⟨⟨w, ⟨hbis_w, a, b, ha_mem, hb_mem, hcan_a, rfl⟩, by
    rintro w' ⟨hbis', a', b', ha', hb', hcan', rfl⟩
    obtain ⟨rfl, rfl⟩ := hab_eq a' b' ha' hb' hcan' hbis'
    rfl⟩, ?_⟩
  intro w' a' b' ha' hb' hcan' hw'_eq hbis'
  obtain ⟨rfl, rfl⟩ := hab_eq a' b' ha' hb' (hw'_eq ▸ hcan') (hw'_eq ▸ hbis')
  subst hw'_eq
  have hleft_inj : ∀ c ∈ leftExtensions (gaussLangSeq seq 1) v, ∃ x, leftExtMapEEE a c = some x :=
    fun c hc ↦ by
      rw [leftExtMapEEE_eq_bool]; dsimp only [a]; split_ifs with h02
      · rw [h02] at hc
        exact Option.isSome_iff_exists.1 (leftExtBool_inj_02.1 c (by simpa using hc))
      · have hv12 := hv_disj.resolve_left h02
        have hne : decide (List.replicate (seq 0) (0 : Fin 3) ++ [2] = []) = false :=
          decide_eq_false (by simp)
        rw [hne]; rw [hv12] at hc
        exact Option.isSome_iff_exists.1 (leftExtBool_inj_12.1 c (by simpa using hc))
  have hleft_inj2 : ∀ c₁ ∈ leftExtensions (gaussLangSeq seq 1) v,
      ∀ c₂ ∈ leftExtensions (gaussLangSeq seq 1) v,
      leftExtMapEEE a c₁ = leftExtMapEEE a c₂ → c₁ = c₂ := fun c₁ hc₁ c₂ hc₂ heq ↦ by
    rw [leftExtMapEEE_eq_bool, leftExtMapEEE_eq_bool] at heq
    dsimp only [a] at heq; split_ifs at heq with h02
    · rw [h02] at hc₁ hc₂; exact leftExtBool_inj_02.2 c₁ (by simpa) c₂ (by simpa) heq
    · have hv12 := hv_disj.resolve_left h02
      have hne : decide (List.replicate (seq 0) (0 : Fin 3) ++ [2] = []) = false :=
        decide_eq_false (by simp)
      rw [hne] at heq; rw [hv12] at hc₁ hc₂
      exact leftExtBool_inj_12.2 c₁ (by simpa) c₂ (by simpa) heq
  have hright_inj : ∀ d ∈ rightExtensions (gaussLangSeq seq 1) v,
      ∃ y, rightExtMapEEE (seq 0) b d = some y := fun d hd ↦ by
    rw [rightExtMapEEE_eq_bool]; dsimp only [b]; split_ifs with h12
    · rw [h12] at hd; rw [decide_replicate_eq_nil]
      exact Option.isSome_iff_exists.1 ((rightExtBool_inj_12 _).1 d (by simpa))
    · rw [decide_eq_true rfl]
      rcases hrcard_v with (hR | hR | hR) | ⟨_, hk0⟩
      · rw [hR] at hd; exact Option.isSome_iff_exists.1 ((rightExtBool_inj_01 _).1 d (by simpa))
      · rw [hR] at hd; exact Option.isSome_iff_exists.1 ((rightExtBool_inj_02 _).1 d (by simpa))
      · exact absurd hR h12
      · rw [decide_eq_true hk0]; exact Option.isSome_iff_exists.1 (rightExtBool_inj_univ.1 d)
  have hright_inj2 : ∀ d₁ ∈ rightExtensions (gaussLangSeq seq 1) v,
      ∀ d₂ ∈ rightExtensions (gaussLangSeq seq 1) v,
      rightExtMapEEE (seq 0) b d₁ = rightExtMapEEE (seq 0) b d₂ → d₁ = d₂ :=
    fun d₁ hd₁ d₂ hd₂ heq ↦ by
      rw [rightExtMapEEE_eq_bool, rightExtMapEEE_eq_bool] at heq
      dsimp only [b] at heq; split_ifs at heq with h12
      · rw [h12] at hd₁ hd₂; rw [decide_replicate_eq_nil] at heq
        exact (rightExtBool_inj_12 _).2 d₁ (by simpa) d₂ (by simpa) heq
      · rw [decide_eq_true rfl] at heq
        rcases hrcard_v with (hR | hR | hR) | ⟨_, hk0⟩
        · rw [hR] at hd₁ hd₂; exact (rightExtBool_inj_01 _).2 d₁ (by simpa) d₂ (by simpa) heq
        · rw [hR] at hd₁ hd₂; exact (rightExtBool_inj_02 _).2 d₁ (by simpa) d₂ (by simpa) heq
        · exact absurd hR h12
        · rw [decide_eq_true hk0] at heq; exact rightExtBool_inj_univ.2 d₁ d₂ heq
  have hL_w : leftExtensions (gaussLang seq) w =
      {x : Fin 3 | ∃ c ∈ leftExtensions (gaussLangSeq seq 1) v, leftExtMapEEE a c = some x} := by
    refine leftExtensions_ante_eq_image_of_right seq ha_mem hb_mem (nz_of_subst_nz hnz_v) hcan_a
      fun c hc ↦ ?_
    obtain ⟨d, hd⟩ := (gaussLangSeq_isExtendable seq 1).2 ([c] ++ v) hc
    have hcd : (c, d) ∈ biExtensions (gaussLangSeq seq 1) v :=
      mem_biExtensions_iff.2 (by simpa [List.append_assoc] using hd)
    obtain ⟨y, hy⟩ := hright_inj d (biExtensions_subset_prod _ _ hcd).2
    exact ⟨d, hcd, Option.isSome_iff_exists.2 ⟨y, hy⟩⟩
  have hR_w : rightExtensions (gaussLang seq) w =
      {y : Fin 3 | ∃ d ∈ rightExtensions (gaussLangSeq seq 1) v,
        rightExtMapEEE (seq 0) b d = some y} :=
    rightExtensions_ante_eq_image seq ha_mem hb_mem (nz_of_subst_nz hnz_v) hcan_a
      fun c hc ↦ Option.isSome_iff_exists.2 (hleft_inj c hc)
  have hcard_bi : (biExtensions (gaussLang seq) w).ncard =
      (biExtensions (gaussLangSeq seq 1) v).ncard := by
    rw [show w = a ++ substWord (gaussSubstEEE (seq 0)) v ++ b from rfl,
      biExtensions_ante_gaussLang seq ha_mem hb_mem (nz_of_subst_nz hnz_v) hcan_a]
    exact card_image_prod_eq_of_inj (biExtensions_subset_prod _ _)
      hleft_inj hleft_inj2 hright_inj hright_inj2
  have hcard_L := hL_w ▸ ncard_image_option_eq _ hleft_inj hleft_inj2
  have hcard_R := hR_w ▸ ncard_image_option_eq _ hright_inj hright_inj2
  refine ⟨⟨hcard_R, by rw [multiplicity_apply, multiplicity_apply, hcard_bi, hcard_L, hcard_R]⟩,
    fun c hc ↦ let ⟨x, hx⟩ := hleft_inj c hc; ⟨x, by rw [hL_w]; exact ⟨c, hc, hx⟩, hx⟩,
    fun x hx ↦ by
      rw [hL_w] at hx; obtain ⟨c, hc, hcx⟩ := hx
      exact ⟨c, ⟨hc, hcx⟩, fun c' ⟨hc', hcx'⟩ ↦ hleft_inj2 c' hc' c hc (hcx'.trans hcx.symm)⟩,
    fun d hd ↦ let ⟨y, hy⟩ := hright_inj d hd; ⟨y, by rw [hR_w]; exact ⟨d, hd, hy⟩, hy⟩,
    fun y hy ↦ by
      rw [hR_w] at hy; obtain ⟨d, hd, hdy⟩ := hy
      exact ⟨d, ⟨hd, hdy⟩, fun d' ⟨hd', hdy'⟩ ↦ hright_inj2 d' hd' d hd (hdy'.trans hdy.symm)⟩⟩

private lemma age_one_orig_aux (seq : ℕ → ℕ) {w : Word3}
    (hw : w ∈ gaussLang seq) (hbis : (gaussLang seq).IsBispecial w)
    (hage : bispecialAgeEEE seq w = 1)
    (hor : multiplicity (gaussLang seq) w ≠ 0 ∨ (rightExtensions (gaussLang seq) w).ncard = 3) :
    w = List.replicate (seq 0) 0 ++ [2] ∨
    (1 ≤ seq 1 ∧ w = List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 1) 1) := by
  rcases (eee_age_one_factors seq).1 w hw hbis hage with
    ⟨j, hj1, hj2, rfl, _⟩ | ⟨hw1, _⟩ | ⟨hk0, h1z, hk2, rfl, _⟩ | ⟨hk1, hw2, _⟩
  · exfalso; rcases hor with hm | hr
    · rcases lt_or_eq_of_le hj2 with hlt | rfl
      · exact hm (by simpa [gaussLang_def] using (biExtensions_rep1_lt seq 0 j hj1 hlt).2.2.2)
      · exact hm (by simpa [gaussLang_def] using (biExtensions_rep1_k1 seq 0 hj1).2.2.2)
    · rw [gaussLang_def] at hr; rcases lt_or_eq_of_le hj2 with hlt | rfl
      · rw [(biExtensions_rep1_lt seq 0 j hj1 hlt).2.2.1, Set.ncard_pair (by decide)] at hr; omega
      · rw [(biExtensions_rep1_k1 seq 0 hj1).2.2.1, Set.ncard_pair (by decide)] at hr; omega
  · exact Or.inl hw1
  · exfalso; rcases hor with hm | hr
    · exact hm (by simpa [gaussLang_def] using (biExtensions_rep0_2_rep0 seq 0 hk0).2.2.2)
    · have hR := (biExtensions_rep0_2_rep0 seq 0 hk0).2.2.1
      rw [← gaussLang_def, h1z] at hR; simp only [↓reduceIte] at hR
      rw [hR, Set.ncard_pair (by decide)] at hr; omega
  · exact Or.inr ⟨hk1, hw2⟩

/-- Every non-neutral (or `|E⁺| = 3`) bispecial factor `w ∈ gaussLang seq` of age `m ≥ 1` has
age-1 ancestor `0^{seq (m - 1)} 2` or `0^{seq (m - 1)} 2 1^{seq m}` (`cor:eee-originate`). -/
theorem cor_eee_originate (seq : ℕ → ℕ) {w : Word3}
    (hw : w ∈ gaussLang seq) (hbis : (gaussLang seq).IsBispecial w)
    (hage : 1 ≤ bispecialAgeEEE seq w)
    (hor : multiplicity (gaussLang seq) w ≠ 0 ∨ (rightExtensions (gaussLang seq) w).ncard = 3) :
    let m := bispecialAgeEEE seq w
    iterAnteEEE seq w (m - 1) = List.replicate (seq (m - 1)) 0 ++ [2] ∨
    (1 ≤ seq m ∧ iterAnteEEE seq w (m - 1) =
      List.replicate (seq (m - 1)) 0 ++ [2] ++ List.replicate (seq m) 1) := by
  have hstep : ∀ m : ℕ, 1 ≤ m → ∀ (seq' : ℕ → ℕ) (u : Word3),
      bispecialAgeEEE seq' u = m → u ∈ gaussLang seq' → (gaussLang seq').IsBispecial u →
      (multiplicity (gaussLang seq') u ≠ 0 ∨
        (rightExtensions (gaussLang seq') u).ncard = 3) →
      iterAnteEEE seq' u (m - 1) = List.replicate (seq' (m - 1)) 0 ++ [2] ∨
      (1 ≤ seq' m ∧ iterAnteEEE seq' u (m - 1) =
        List.replicate (seq' (m - 1)) 0 ++ [2] ++ List.replicate (seq' m) 1) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm seq' u hm_eq hu hbu horu
      rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
      · simp only [Nat.sub_self, iterAnteEEE_zero]; exact age_one_orig_aux seq' hu hbu hm_eq horu
      · have hnz := nz_of_age_pos (by omega : 1 ≤ bispecialAgeEEE seq' u)
        obtain ⟨v, a, b, hvb, ha, hb, hcan, hu_eq⟩ := cor_possible_ext_image seq' hu hnz hbu
        have hv_mem : v ∈ gaussLangSeq seq' 1 := mem_of_isBispecial hvb
        have hv_eq : v = anteMapEEE seq' u := (anteMapEEE_eq_of seq' hu hnz hv_mem
          (ha.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _))
          (hb.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
          hcan hu_eq).symm
        have hage_v := bispecialAgeEEE_anteMapEEE seq' hnz
        rw [hm_eq, ← hv_eq] at hage_v
        have hv_mem' : v ∈ gaussLang (shiftSeq seq' 1) := by
          rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
        have hvb' : (gaussLang (shiftSeq seq' 1)).IsBispecial v := by
          rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
        have hrc_le : (rightExtensions (gaussLangSeq seq' 1) v).ncard ≤ 3 :=
          (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
            (by rw [Set.ncard_univ, Nat.card_fin])
        have hrc_ge := Language.isRightSpecial_iff.1 hvb.2
        have horv : multiplicity (gaussLang (shiftSeq seq' 1)) v ≠ 0 ∨
            (rightExtensions (gaussLang (shiftSeq seq' 1)) v).ncard = 3 := by
          rw [← gaussLangSeq_eq_gaussLang_shiftSeq]
          rcases (by omega : (rightExtensions (gaussLangSeq seq' 1) v).ncard = 2 ∨
              (rightExtensions (gaussLangSeq seq' 1) v).ncard = 3) with hrc2 | hrc3
          · left
            obtain ⟨_, hw₀_pres⟩ := prop_eee_unique_ext_img seq' hvb (by omega) (Or.inl hrc2)
            obtain ⟨⟨hrc_eq, hm_eq_v⟩, _⟩ := hw₀_pres u a b ha hb (hu_eq ▸ hcan) hu_eq hbu
            rcases horu with hm_ne | hr3
            · rw [← hm_eq_v]; exact hm_ne
            · omega
          · exact Or.inr hrc3
        have hrec :=
          ih (m - 1) (by omega) (by omega) (shiftSeq seq' 1) v (by omega) hv_mem' hvb' horv
        have hiter : iterAnteEEE (shiftSeq seq' 1) v (m - 1 - 1) = iterAnteEEE seq' u (m - 1) := by
          rw [hv_eq, iterAnteEEE_shift_one, show m - 1 - 1 + 1 = m - 1 by omega]
        simpa [hiter, shiftSeq_apply, show 1 + (m - 1 - 1) = m - 1 by omega,
          show 1 + (m - 1) = m by omega] using hrec
  exact hstep (bispecialAgeEEE seq w) hage seq w rfl hw hbis hor

/-! ### 3. Three-Right-Extension Diagrams (`prop:eee-3-right`) and Multiplicity Splitting -/

/-- The six extension diagram patterns (`prop:eee-3-right`) parameterized by pattern `p : Fin 6`
and ordered row pair `(r, s) : Fin 3 × Fin 3`. In `gaussLang seq`, bispecial age-`≥ 1` words with
`|E⁺| = 3` realize ordered pairs `(r, s) ∈ {(0, 2), (1, 2), (2, 0), (2, 1)}`. -/
def threeRightDiagEEE (p : Fin 6) (r s : Fin 3) : Finset (Fin 3 × Fin 3) :=
  match p with
  | 0 => {(r, 0), (r, 1), (r, 2), (s, 1)}
  | 1 => {(r, 0), (r, 1), (r, 2), (s, 2)}
  | 2 => {(r, 0), (r, 1), (r, 2), (s, 0)}
  | 3 => {(r, 0), (r, 2), (s, 1), (s, 2)}
  | 4 => {(r, 0), (r, 1), (s, 0), (s, 2)}
  | 5 => {(r, 1), (r, 2), (s, 0), (s, 1)}

theorem threeRightDiagEEE_def (p : Fin 6) (r s : Fin 3) :
    threeRightDiagEEE p r s = match p with
      | 0 => {(r, 0), (r, 1), (r, 2), (s, 1)}
      | 1 => {(r, 0), (r, 1), (r, 2), (s, 2)}
      | 2 => {(r, 0), (r, 1), (r, 2), (s, 0)}
      | 3 => {(r, 0), (r, 2), (s, 1), (s, 2)}
      | 4 => {(r, 0), (r, 1), (s, 0), (s, 2)}
      | 5 => {(r, 1), (r, 2), (s, 0), (s, 1)} := by rfl

@[simp, grind =] theorem threeRightDiagEEE_apply (p : Fin 6) (r s : Fin 3) :
    threeRightDiagEEE p r s = match p with
      | 0 => {(r, 0), (r, 1), (r, 2), (s, 1)}
      | 1 => {(r, 0), (r, 1), (r, 2), (s, 2)}
      | 2 => {(r, 0), (r, 1), (r, 2), (s, 0)}
      | 3 => {(r, 0), (r, 2), (s, 1), (s, 2)}
      | 4 => {(r, 0), (r, 1), (s, 0), (s, 2)}
      | 5 => {(r, 1), (r, 2), (s, 0), (s, 1)} := by rfl

private def step3RightPat : Fin 6 → Fin 6 := ![1, 2, 0, 4, 5, 3]

private lemma threeRightDiag_step_02 (p : Fin 6) :
    (threeRightDiagEEE p 0 2).biUnion (extPairOpt true true true) =
      threeRightDiagEEE (step3RightPat p) 1 2 := by fin_cases p <;> decide

private lemma threeRightDiag_step_20 (p : Fin 6) :
    (threeRightDiagEEE p 2 0).biUnion (extPairOpt true true true) =
      threeRightDiagEEE (step3RightPat p) 2 1 := by fin_cases p <;> decide

private lemma threeRightDiag_step_12 (p : Fin 6) :
    (threeRightDiagEEE p 1 2).biUnion (extPairOpt false true true) =
      threeRightDiagEEE (step3RightPat p) 2 0 := by fin_cases p <;> decide

private lemma threeRightDiag_step_21 (p : Fin 6) :
    (threeRightDiagEEE p 2 1).biUnion (extPairOpt false true true) =
      threeRightDiagEEE (step3RightPat p) 0 2 := by fin_cases p <;> decide

/-- Repaired three-right-extension classification (`prop:eee-3-right`, `L1610`): every bispecial
word `w ∈ gaussLang seq` of age `≥ 1` with `|E⁺(w)| = 3` has extension set equal to
`threeRightDiagEEE p r s` for some `p : Fin 6` and `(r, s) ∈ {(0, 2), (1, 2), (2, 0), (2, 1)}`.
-/
theorem prop_eee_3_right (seq : ℕ → ℕ) {w : Word3}
    (hw : w ∈ gaussLang seq) (hbis : (gaussLang seq).IsBispecial w)
    (hage : 1 ≤ bispecialAgeEEE seq w)
    (hr3 : (rightExtensions (gaussLang seq) w).ncard = 3) :
    ∃ (p : Fin 6) (r s : Fin 3),
      ((r, s) = (0, 2) ∨ (r, s) = (1, 2) ∨ (r, s) = (2, 0) ∨ (r, s) = (2, 1)) ∧
      biExtensions (gaussLang seq) w = (threeRightDiagEEE p r s : Set (Fin 3 × Fin 3)) ∧
      leftExtensions (gaussLang seq) w = ({r, s} : Set (Fin 3)) := by
  have hstep : ∀ m : ℕ, 1 ≤ m → ∀ (seq' : ℕ → ℕ) (u : Word3),
      bispecialAgeEEE seq' u = m → u ∈ gaussLang seq' → (gaussLang seq').IsBispecial u →
      (rightExtensions (gaussLang seq') u).ncard = 3 →
      ∃ (p : Fin 6) (r s : Fin 3),
        ((r, s) = (0, 2) ∨ (r, s) = (1, 2) ∨ (r, s) = (2, 0) ∨ (r, s) = (2, 1)) ∧
        biExtensions (gaussLang seq') u = (threeRightDiagEEE p r s : Set (Fin 3 × Fin 3)) ∧
        leftExtensions (gaussLang seq') u = ({r, s} : Set (Fin 3)) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm seq' u hm_eq hu hbu hru
      rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
      · obtain hu_eq | ⟨hk1, hu_eq⟩ := age_one_orig_aux seq' hu hbu hm_eq (Or.inr hru)
        · have h2 := biExtensions_rep0_2 seq' 0
          rw [← gaussLang_def, ← hu_eq] at h2; rw [h2.2.2.2.1] at hru
          have h00 : seq' 0 = 0 ∧ seq' 1 = 0 := by by_contra hno; simp [hno] at hru
          have hbi2 := h2.1; simp only [h00.1, h00.2, ↓reduceIte] at hbi2
          by_cases h2z : seq' 2 = 0 <;> simp only [h2z, ↓reduceIte] at hbi2
          · exact ⟨0, 0, 2, Or.inl rfl,
              by simpa [threeRightDiagEEE, Finset.coe_insert, Finset.coe_singleton] using hbi2,
              h2.2.1⟩
          · exact ⟨3, 0, 2, Or.inl rfl,
              by simpa [threeRightDiagEEE, Finset.coe_insert, Finset.coe_singleton] using hbi2,
              h2.2.1⟩
        · have hR := (biExtensions_rep0_2_rep1 seq' 0 hk1).2.2.1
          simp only [← gaussLang_def, Nat.zero_add] at hR
          rw [hu_eq, hR, Set.ncard_pair (by decide)] at hru; omega
      · have hnz := nz_of_age_pos (by omega : 1 ≤ bispecialAgeEEE seq' u)
        obtain ⟨v, a₀, b₀, hvb, ha₀_m, hb₀_m, hcan, hu_eq⟩ :=
          cor_possible_ext_image seq' hu hnz hbu
        have hv_mem : v ∈ gaussLangSeq seq' 1 := mem_of_isBispecial hvb
        have hv_eq : v = anteMapEEE seq' u := (anteMapEEE_eq_of seq' hu hnz hv_mem
          (ha₀_m.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _))
          (hb₀_m.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
          hcan hu_eq).symm
        have hage_v := bispecialAgeEEE_anteMapEEE seq' hnz; rw [hm_eq, ← hv_eq] at hage_v
        have hv_mem' : v ∈ gaussLang (shiftSeq seq' 1) := by
          rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
        have hvb' : (gaussLang (shiftSeq seq' 1)).IsBispecial v := by
          rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
        have hrv_ge := (cor_extension_descendent seq' hv_mem
          (ha₀_m.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _))
          (hb₀_m.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
          (hu_eq ▸ hnz) (hu_eq ▸ hcan)).2.1
        rw [← hu_eq] at hrv_ge
        have hrv_le : (rightExtensions (gaussLangSeq seq' 1) v).ncard ≤ 3 :=
          (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
            (by rw [Set.ncard_univ, Nat.card_fin])
        have hrv3 : (rightExtensions (gaussLang (shiftSeq seq' 1)) v).ncard = 3 := by
          rw [← gaussLangSeq_eq_gaussLang_shiftSeq]; omega
        obtain ⟨p, r, s, hrs, hbi_v, hl_v⟩ :=
          ih (m - 1) (by omega) (by omega) (shiftSeq seq' 1) v (by omega) hv_mem' hvb' hrv3
        rw [← gaussLangSeq_eq_gaussLang_shiftSeq] at hbi_v hl_v hrv3
        have hv_disj : leftExtensions (gaussLangSeq seq' 1) v = {0, 2} ∨
            leftExtensions (gaussLangSeq seq' 1) v = {1, 2} := by
          rw [hl_v]; rcases hrs with hrs | hrs | hrs | hrs <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrs
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inl (by ext x; fin_cases x <;> simp)
          · exact Or.inr (by ext x; fin_cases x <;> simp)
        have hlist := prop_ext_img_list seq' hvb (by omega) hv_disj
        have hR_univ := set_fin3_ncard3_eq_univ _ hrv3
        have hk0 : seq' 0 = 0 := by
          by_contra hk0_ne
          have h1 := hlist.2.2.2.2.2 hR_univ (Nat.pos_of_ne_zero hk0_ne)
          obtain ⟨ha₀, _, _, _, _, hb'⟩ :=
            hlist.2.1 a₀ b₀ ha₀_m hb₀_m (hu_eq ▸ hcan) (hu_eq ▸ hbu)
          rcases hb' hR_univ (Nat.pos_of_ne_zero hk0_ne) with rfl | rfl
          · rw [hu_eq, List.append_nil, ha₀, h1.2.1, Set.ncard_pair (by decide)] at hru; omega
          · rw [hu_eq, ha₀, h1.2.2.2.1, Set.ncard_pair (by decide)] at hru; omega
        obtain ⟨ha₀, hlu, _, _, hb0, _⟩ :=
          hlist.2.1 a₀ b₀ ha₀_m hb₀_m (hu_eq ▸ hcan) (hu_eq ▸ hbu)
        obtain rfl : b₀ = [] := hb0 hR_univ hk0; rw [← hu_eq] at hlu
        have hbi_u := biExtensions_ante_gaussLang seq' ha₀_m hb₀_m (hu_eq ▸ hnz) (hu_eq ▸ hcan)
        rw [← hu_eq, ha₀, hbi_v, extSet_eq_biUnion, decide_eq_true hk0,
          decide_eq_true rfl] at hbi_u
        have ha_ne : decide (List.replicate (seq' 0) (0 : Fin 3) ++ [2] = []) = false :=
          decide_eq_false (by simp)
        rcases hrs with hrs | hrs | hrs | hrs <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrs
        · have hl02 : leftExtensions (gaussLangSeq seq' 1) v = {0, 2} := hl_v
          simp only [hl02, ↓reduceIte, decide_true, threeRightDiag_step_02] at hbi_u hlu
          exact ⟨step3RightPat p, 1, 2, Or.inr (Or.inl rfl), hbi_u, hlu⟩
        · have hne02 : leftExtensions (gaussLangSeq seq' 1) v ≠ {0, 2} :=
            hl_v ▸ pair_02_ne_12.symm
          simp only [hne02, ↓reduceIte, ha_ne, threeRightDiag_step_12] at hbi_u hlu
          exact ⟨step3RightPat p, 2, 0, Or.inr (Or.inr (Or.inl rfl)), hbi_u,
            by rw [hlu]; ext x; fin_cases x <;> simp⟩
        · have hl02 : leftExtensions (gaussLangSeq seq' 1) v = {0, 2} := by
            rw [hl_v]; ext x; fin_cases x <;> simp
          simp only [hl02, ↓reduceIte, decide_true, threeRightDiag_step_20] at hbi_u hlu
          exact ⟨step3RightPat p, 2, 1, Or.inr (Or.inr (Or.inr rfl)), hbi_u,
            by rw [hlu]; ext x; fin_cases x <;> simp⟩
        · have hne02 : leftExtensions (gaussLangSeq seq' 1) v ≠ {0, 2} := fun h ↦
            pair_02_ne_12.symm (by rw [hl_v] at h; simpa [Set.pair_comm] using h)
          simp only [hne02, ↓reduceIte, ha_ne, threeRightDiag_step_21] at hbi_u hlu
          exact ⟨step3RightPat p, 0, 2, Or.inl rfl, hbi_u, hlu⟩
  exact hstep (bispecialAgeEEE seq w) hage seq w rfl hw hbis hr3

private lemma witness_2102_const_zero :
    let seq : ℕ → ℕ := fun _ ↦ 0
    let w : Word3 := [2, 1, 0, 2]
    w ∈ gaussLang seq ∧ (gaussLang seq).IsBispecial w ∧ bispecialAgeEEE seq w = 3 ∧
      (rightExtensions (gaussLang seq) w).ncard = 3 ∧
      biExtensions (gaussLang seq) w =
        (threeRightDiagEEE 2 2 0 : Set (Fin 3 × Fin 3)) ∧
      leftExtensions (gaussLang seq) w = {(0 : Fin 3), 2} := by
  intro seq w
  have h0 : biExtensions (gaussLangSeq seq 2) [2] =
      ((threeRightDiagEEE 0 0 2 : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
    have h2 := (biExtensions_rep0_2 seq 2).1
    simp only [seq, ↓reduceIte, List.replicate_zero, List.nil_append] at h2
    rw [h2]; simp [threeRightDiagEEE, Finset.coe_insert, Finset.coe_singleton]
  have h1_eq : [0, 2] = ([] ++ substWord (gaussSubstEEE (shiftSeq seq 1 0)) [2] ++ [] : Word3) :=
    by simp [seq, shiftSeq_apply]
  have hcan1 : IsCanonicalPrefixEEE (shiftSeq seq 1 0) []
      ([] ++ substWord (gaussSubstEEE (shiftSeq seq 1 0)) [2] ++ []) := by
    rw [isCanonicalPrefixEEE_iff]; intro hp; obtain ⟨_, ht⟩ := hp; simp [seq, shiftSeq_apply] at ht
  have h1 : biExtensions (gaussLangSeq seq 1) [0, 2] =
      ((threeRightDiagEEE 1 1 2 : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
    have hbi := biExtensions_ante_gaussLang (shiftSeq seq 1) (a := []) (v := [2]) (b := [])
      (Or.inl rfl) (Or.inl rfl) (Or.inr (by simp [seq, shiftSeq_apply])) hcan1
    rw [← gaussLangSeq_eq_gaussLang_shiftSeq, gaussLangSeq_shiftSeq, show 1 + 1 = 2 by rfl] at hbi
    rw [h1_eq, hbi, h0, extSet_eq_biUnion]
    simp only [seq, shiftSeq_apply, decide_true]
    rw [show (threeRightDiagEEE 0 0 2).biUnion (extPairOpt true true true) =
      threeRightDiagEEE 1 1 2 by decide]
  have h2_eq : w = ([2] ++ substWord (gaussSubstEEE (seq 0)) [0, 2] ++ [] : Word3) := by
    simp [w, seq]
  have hcan2 : IsCanonicalPrefixEEE (seq 0) [2]
      ([2] ++ substWord (gaussSubstEEE (seq 0)) [0, 2] ++ []) := by
    rw [isCanonicalPrefixEEE_iff]; intro _; simp [seq]
  have h2 : biExtensions (gaussLang seq) w =
      ((threeRightDiagEEE 2 2 0 : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
    have hbi := biExtensions_ante_gaussLang seq (a := [2]) (v := [0, 2]) (b := [])
      (Or.inr (by simp [seq])) (Or.inl rfl) (Or.inr (by simp [seq])) hcan2
    rw [h2_eq, hbi, h1, extSet_eq_biUnion]
    have hne : decide (([2] : Word3) = []) = false := by decide
    simp only [seq, decide_true, hne]
    rw [show (threeRightDiagEEE 1 1 2).biUnion (extPairOpt false true true) =
      threeRightDiagEEE 2 2 0 by decide]
  obtain ⟨hl, hr, _⟩ := extSet_finset_summary
    (threeRightDiagEEE 2 2 0) (by simpa [gaussLang_def] using h2)
  rw [← gaussLang_def] at hl hr
  rw [show (threeRightDiagEEE 2 2 0).image Prod.fst = {0, 2} by decide] at hl
  rw [show (threeRightDiagEEE 2 2 0).image Prod.snd = {0, 1, 2} by decide] at hr
  have hbis : (gaussLang seq).IsBispecial w :=
    ⟨by rw [Language.isLeftSpecial_iff, hl, Set.ncard_coe_finset]; decide,
     by rw [Language.isRightSpecial_iff, hr, Set.ncard_coe_finset]; decide⟩
  have hmem : w ∈ gaussLang seq := mem_of_isBispecial hbis
  have hage : bispecialAgeEEE seq w = 3 := by
    have ha0 := anteMapEEE_eq_of seq hmem (Or.inr (by simp [w])) (mem_02_gaussLangSeq seq 1)
      (isAnteLeftBoundaryEEE_max _) (isAnteRightBoundaryEEE_nil _) (h2_eq ▸ hcan2) h2_eq
    have hmem1 : [0, 2] ∈ gaussLang (shiftSeq seq 1) := by
      rw [← gaussLangSeq_eq_gaussLang_shiftSeq]; exact mem_02_gaussLangSeq seq 1
    have ha1 := anteMapEEE_eq_of (shiftSeq seq 1) hmem1 (Or.inr (by simp))
      (letter_mem_gaussLangSeq (shiftSeq seq 1) 1 2)
      (isAnteLeftBoundaryEEE_nil _) (isAnteRightBoundaryEEE_nil _) (h1_eq ▸ hcan1) h1_eq
    have hmem2 : [2] ∈ gaussLang (shiftSeq seq 2) := by
      rw [← gaussLangSeq_eq_gaussLang_shiftSeq]; exact letter_mem_gaussLangSeq seq 2 2
    have h2_nil : ([2] : Word3) = (List.replicate (shiftSeq seq 2 0) 0 ++ [2]) ++
        substWord (gaussSubstEEE (shiftSeq seq 2 0)) [] ++ [] := by simp [seq, shiftSeq_apply]
    have ha2 := anteMapEEE_eq_of (shiftSeq seq 2) hmem2 (Or.inr (by simp))
      (nil_mem_gaussLangSeq (shiftSeq seq 2) 1) (isAnteLeftBoundaryEEE_max _)
      (isAnteRightBoundaryEEE_nil _)
      (by rw [isCanonicalPrefixEEE_iff]; intro _; simp [seq, shiftSeq_apply]) h2_nil
    rw [bispecialAgeEEE_anteMapEEE _ (Or.inr (by simp [w])), ha0,
      bispecialAgeEEE_anteMapEEE _ (Or.inr (by simp)), ha1, shiftSeq_add,
      show (1 + 1 : ℕ) = 2 by rfl, bispecialAgeEEE_anteMapEEE _ (Or.inr (by simp)), ha2,
      (bispecialAgeEEE_eq_zero_iff _ []).2 ⟨0, rfl⟩]
  exact ⟨hmem, hbis, hage, by rw [hr, Set.ncard_coe_finset]; decide, h2, by simpa using hl⟩

/-- Errata counterexample refuting the unswapped `(i, 3)` restriction of Proposition
`\ref{prop:eee-3-right}` (`L1610–1642`): for `seq ≡ 0`, the age-3 bispecial factor `[2, 1, 0, 2]`
has `|E⁺| = 3` and `E = {(2,0),(2,1),(2,2),(0,0)}`, whereas none of the 12 unswapped diagrams
`threeRightDiagEEE p i 2` (`i ∈ {0, 1}`) equals `E`. -/
theorem counterexample_prop_eee_3_right_row_swap :
    let seq : ℕ → ℕ := fun _ ↦ 0
    let w : Word3 := [2, 1, 0, 2]
    w ∈ gaussLang seq ∧ (gaussLang seq).IsBispecial w ∧ bispecialAgeEEE seq w = 3 ∧
      (rightExtensions (gaussLang seq) w).ncard = 3 ∧
      biExtensions (gaussLang seq) w =
        (({(2, (0 : Fin 3)), (2, 1), (2, 2), (0, 0)} : Finset (Fin 3 × Fin 3)) :
          Set (Fin 3 × Fin 3)) ∧
      ∀ (p : Fin 6) (i : Fin 3), (i = 0 ∨ i = 1) →
        biExtensions (gaussLang seq) w ≠
          (threeRightDiagEEE p i 2 : Set (Fin 3 × Fin 3)) := by
  intro seq w
  obtain ⟨hmem, hbis, hage, hrc, hbi, _⟩ := witness_2102_const_zero
  refine ⟨hmem, hbis, hage, hrc,
    by rw [hbi]; simp [threeRightDiagEEE, Finset.coe_insert, Finset.coe_singleton],
    fun p i hi heq ↦ ?_⟩
  rw [hbi, Finset.coe_inj] at heq; rcases hi with rfl | rfl <;> revert p heq <;> decide

private def rsPairFin4 : Fin 4 → Fin 3 × Fin 3
  | 0 => (0, 2) | 1 => (1, 2) | 2 => (2, 0) | 3 => (2, 1)

private lemma prop_eee_non_unique_finset_check (p : Fin 6) (rs : Fin 4) (kZero : Bool) :
    let r := (rsPairFin4 rs).1
    let s := (rsPairFin4 rs).2
    let aEmpty := decide (r = 0 ∨ s = 0)
    let T := threeRightDiagEEE p r s
    let T0 := T.biUnion (extPairOpt aEmpty true kZero)
    let T1 := T.biUnion (extPairOpt aEmpty false kZero)
    let m0 : ℤ := (T0.card : ℤ) - ((T0.image Prod.fst).card : ℤ) -
      ((T0.image Prod.snd).card : ℤ) + 1
    let m1 : ℤ := (T1.card : ℤ) - ((T1.image Prod.fst).card : ℤ) -
      ((T1.image Prod.snd).card : ℤ) + 1
    (kZero → m0 = 0) ∧
    (!kZero →
      (p == 4 → m0 = 1 ∧ m1 = -1) ∧
      (!(p == 4) → m0 = 0 ∧ m1 = 0) ∧
      T0.image Prod.snd = {0, 1} ∧ T1.image Prod.snd = {0, 2}) := by
  fin_cases p <;> fin_cases rs <;> cases kZero <;> decide

/-- Multiplicity splitting for extended images of bispecial factors with `|E⁺(v)| = 3`
(`prop:eee-non-unique`, `L1654`). Covers both `seq 0 = 0` (`m(w_+) = m(w_-) = 0`) and `seq 0 ≥ 1`
(`(m = 0, 0)` or `(m = 1, -1)`), including Pattern 3 (`p = 2`) where `w_-` is not left-special. -/
theorem prop_eee_non_unique (seq : ℕ → ℕ) {v : Word3}
    (hvb : (gaussLangSeq seq 1).IsBispecial v)
    (hage : 1 ≤ bispecialAgeEEE (shiftSeq seq 1) v)
    (hr3 : (rightExtensions (gaussLangSeq seq 1) v).ncard = 3) :
    let a : Word3 := if leftExtensions (gaussLangSeq seq 1) v = {0, 2} then []
      else List.replicate (seq 0) 0 ++ [2]
    let w₀ : Word3 := a ++ substWord (gaussSubstEEE (seq 0)) v
    let w₁ : Word3 := a ++ substWord (gaussSubstEEE (seq 0)) v ++ List.replicate (seq 0) 0
    w₀ ∈ gaussLang seq ∧ w₁ ∈ gaussLang seq ∧
      IsCanonicalPrefixEEE (seq 0) a w₀ ∧ IsCanonicalPrefixEEE (seq 0) a w₁ ∧
      (gaussLang seq).IsBispecial w₀ ∧ (gaussLang seq).IsRightSpecial w₁ ∧
      ((multiplicity (gaussLang seq) w₀ = 0 ∧ multiplicity (gaussLang seq) w₁ = 0) ∨
       (multiplicity (gaussLang seq) w₀ = 1 ∧ multiplicity (gaussLang seq) w₁ = -1)) ∧
      (1 ≤ seq 0 → rightExtensions (gaussLang seq) w₀ = {0, 1} ∧
        rightExtensions (gaussLang seq) w₁ = {0, 2}) := by
  intro a w₀ w₁
  have hv_mem' : v ∈ gaussLang (shiftSeq seq 1) := by
    rw [← gaussLangSeq_eq_gaussLang_shiftSeq]; exact mem_of_isBispecial hvb
  have hvb' : (gaussLang (shiftSeq seq 1)).IsBispecial v := by
    rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
  have hr3' : (rightExtensions (gaussLang (shiftSeq seq 1)) v).ncard = 3 := by
    rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
  obtain ⟨p, r, s, hrs, hbi_v, hl_v⟩ := prop_eee_3_right (shiftSeq seq 1) hv_mem' hvb' hage hr3'
  rw [← gaussLangSeq_eq_gaussLang_shiftSeq] at hbi_v hl_v
  obtain ⟨rs, hrs_eq⟩ : ∃ rs : Fin 4, (r, s) = rsPairFin4 rs := by
    rcases hrs with h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrs_eq
  have hl_disj : leftExtensions (gaussLangSeq seq 1) v = {0, 2} ∨
      leftExtensions (gaussLangSeq seq 1) v = {1, 2} := by
    rw [hl_v]; fin_cases rs <;> dsimp only [rsPairFin4]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl (by ext x; fin_cases x <;> simp)
    · exact Or.inr (by ext x; fin_cases x <;> simp)
  have hlist := prop_ext_img_list seq hvb hage hl_disj
  have ha_mem : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2] := by
    dsimp only [a]; split_ifs <;> simp
  have hnz_v := nz_of_age_pos hage
  have hcan0 : IsCanonicalPrefixEEE (seq 0) a w₀ := by
    dsimp only [w₀, a]; split_ifs with h02
    · exact (hlist.1 h02).1
    · rw [isCanonicalPrefixEEE_iff]; intro _; trivial
  have hcan1 : IsCanonicalPrefixEEE (seq 0) a w₁ := by
    dsimp only [w₁, a]; split_ifs with h02
    · exact (hlist.1 h02).2
    · exact isCanonicalPrefixEEE_max (seq 0) v (List.replicate (seq 0) 0)
  have ha_bool : decide (a = []) = decide ((rsPairFin4 rs).1 = 0 ∨ (rsPairFin4 rs).2 = 0) := by
    fin_cases rs <;> dsimp only [rsPairFin4]
    · simp [a, hl_v]
    · simp [a, hl_v, pair_02_ne_12.symm]
    · have h20 : ({(2 : Fin 3), 0} : Set (Fin 3)) = {0, 2} := by ext x; fin_cases x <;> simp
      simp [a, hl_v, h20]
    · have h21 : ({(2 : Fin 3), 1} : Set (Fin 3)) ≠ {0, 2} := fun h ↦
        pair_02_ne_12.symm (by simpa [Set.pair_comm] using h)
      simp [a, hl_v, h21]
  have hR_univ := set_fin3_ncard3_eq_univ _ hr3
  have hbi0 := biExtensions_ante_gaussLang seq ha_mem (Or.inl rfl)
    (by simpa [w₀] using nz_of_subst_nz (k := seq 0) (a := a) (b := []) hnz_v)
    (by simpa [w₀] using hcan0)
  have hbi1 := biExtensions_ante_gaussLang seq ha_mem (Or.inr rfl) (nz_of_subst_nz hnz_v) hcan1
  rw [List.append_nil] at hbi0
  rw [hbi_v, extSet_eq_biUnion, decide_eq_true rfl, ha_bool] at hbi0
  rw [hbi_v, extSet_eq_biUnion, ha_bool] at hbi1
  have hchk := prop_eee_non_unique_finset_check p rs (decide (seq 0 = 0))
  have hsum_01 : (w₀ ∈ gaussLang seq ∧ (gaussLang seq).IsBispecial w₀) ∧
      (w₁ ∈ gaussLang seq ∧ (gaussLang seq).IsRightSpecial w₁) ∧
      (1 ≤ seq 0 → rightExtensions (gaussLang seq) w₀ = {0, 1} ∧
        rightExtensions (gaussLang seq) w₁ = {0, 2}) := by
    by_cases hk : seq 0 = 0
    · obtain ⟨hb0, _⟩ := hlist.2.2.2.2.1 hR_univ hk
      have hw1_eq : w₁ = w₀ := by simp [w₁, w₀, hk]
      rw [hw1_eq]; exact ⟨⟨mem_of_isBispecial hb0, hb0⟩, ⟨mem_of_isBispecial hb0, hb0.2⟩, by omega⟩
    · obtain ⟨hb0, hr0, hw1m, hr1', hrs1⟩ := hlist.2.2.2.2.2 hR_univ (Nat.pos_of_ne_zero hk)
      exact ⟨⟨mem_of_isBispecial hb0, hb0⟩, ⟨hw1m, hrs1⟩, fun _ ↦ ⟨hr0, hr1'⟩⟩
  have hmult_or : (multiplicity (gaussLang seq) w₀ = 0 ∧ multiplicity (gaussLang seq) w₁ = 0) ∨
      (multiplicity (gaussLang seq) w₀ = 1 ∧ multiplicity (gaussLang seq) w₁ = -1) := by
    let aE := decide ((rsPairFin4 rs).1 = 0 ∨ (rsPairFin4 rs).2 = 0)
    by_cases hk : seq 0 = 0
    · have hkt : decide (seq 0 = 0) = true := decide_eq_true hk
      have h0 := hchk.1 hkt; rw [hkt] at h0 hbi0
      rw [gaussLang_def] at hbi0
      obtain ⟨_, _, hm0⟩ := extSet_finset_summary
        ((threeRightDiagEEE p (rsPairFin4 rs).1 (rsPairFin4 rs).2).biUnion
          (extPairOpt aE true true)) hbi0
      rw [← gaussLang_def] at hm0
      have hw1_eq : w₁ = w₀ := by simp [w₁, w₀, hk]
      left; rw [hw1_eq, hm0]; exact ⟨h0, h0⟩
    · have hkf : decide (seq 0 = 0) = false := decide_eq_false hk
      have hbne : decide (List.replicate (seq 0) (0 : Fin 3) = []) = false :=
        decide_eq_false (by simp [hk])
      rw [hkf] at hbi0 hbi1 hchk; rw [hbne] at hbi1; rw [gaussLang_def] at hbi0 hbi1
      obtain ⟨_, _, hm0⟩ := extSet_finset_summary
        ((threeRightDiagEEE p (rsPairFin4 rs).1 (rsPairFin4 rs).2).biUnion
          (extPairOpt aE true false)) hbi0
      obtain ⟨_, _, hm1⟩ := extSet_finset_summary
        ((threeRightDiagEEE p (rsPairFin4 rs).1 (rsPairFin4 rs).2).biUnion
          (extPairOpt aE false false)) hbi1
      rw [← gaussLang_def] at hm0 hm1
      obtain ⟨hp4, hnp4, _⟩ := hchk.2 rfl
      by_cases hp : p = 4
      · obtain ⟨h0, h1⟩ := hp4 (by simp [hp]); right; rw [hm0, hm1]; exact ⟨h0, h1⟩
      · obtain ⟨h0, h1⟩ := hnp4 (by simp [hp]); left; rw [hm0, hm1]; exact ⟨h0, h1⟩
  exact ⟨hsum_01.1.1, hsum_01.2.1.1, hcan0, hcan1, hsum_01.1.2, hsum_01.2.1.2, hmult_or,
    hsum_01.2.2⟩

/-- Witness for Section 6.8 (`L1667`): for `seq := fun n ↦ if n = 0 then 1 else 0` (`k₀ = 1`),
the age-3 factor `v = [2, 1, 0, 2] ∈ gaussLangSeq seq 1` has `|E⁺(v)| = 3` (Pattern 3,
`threeRightDiagEEE 2 2 0`), and `w_- = G_1(v) ++ [0]` has `|E⁻(w_-)| = 1` (hence not bispecial)
with `m(w_-) = 0`; whereas at `k₀ = 0` (`L1667` typo), `w_- = w_+` is always bispecial. -/
theorem counterexample_prop_eee_non_unique_k0_pos :
    let seq : ℕ → ℕ := fun n ↦ if n = 0 then 1 else 0
    let v : Word3 := [2, 1, 0, 2]
    let w₁ : Word3 := substWord (gaussSubstEEE (seq 0)) v ++ List.replicate (seq 0) 0
    v ∈ gaussLangSeq seq 1 ∧ (gaussLangSeq seq 1).IsBispecial v ∧
      (rightExtensions (gaussLangSeq seq 1) v).ncard = 3 ∧
      w₁ ∈ gaussLang seq ∧ ¬ (gaussLang seq).IsBispecial w₁ ∧
      (leftExtensions (gaussLang seq) w₁).ncard = 1 ∧
      multiplicity (gaussLang seq) w₁ = 0 := by
  intro seq v w₁
  have hsh : shiftSeq seq 1 = fun _ ↦ 0 := by funext n; simp [seq, shiftSeq_apply]
  obtain ⟨hv_mem, hvb, _, hrc, hbi_v, _⟩ := witness_2102_const_zero
  rw [← hsh, ← gaussLangSeq_eq_gaussLang_shiftSeq] at hv_mem hvb hrc hbi_v
  have hcan1 : IsCanonicalPrefixEEE (seq 0) []
      ([] ++ substWord (gaussSubstEEE (seq 0)) v ++ List.replicate (seq 0) 0) := by
    rw [isCanonicalPrefixEEE_iff]; intro hp; obtain ⟨_, ht⟩ := hp; simp [seq, v] at ht
  have hbi1 := biExtensions_ante_gaussLang seq (a := []) (v := v)
    (b := List.replicate (seq 0) 0) (Or.inl rfl) (Or.inr rfl) (Or.inl (by simp [seq, v])) hcan1
  rw [List.nil_append, hbi_v, extSet_eq_biUnion, decide_eq_true rfl] at hbi1
  have hbe : decide (List.replicate (seq 0) (0 : Fin 3) = []) = false := by simp [seq]
  have hk0 : decide (seq 0 = 0) = false := by simp [seq]
  rw [hbe, hk0, show (threeRightDiagEEE 2 2 0).biUnion (extPairOpt true false false) =
    {((2 : Fin 3), 0), (2, 2)} by decide, gaussLang_def] at hbi1
  obtain ⟨hl1, _, hm1⟩ := extSet_finset_summary {((2 : Fin 3), 0), (2, 2)} hbi1
  rw [← gaussLang_def] at hl1 hm1
  rw [show ({((2 : Fin 3), 0), (2, 2)} : Finset (Fin 3 × Fin 3)).image Prod.fst = {2} by decide]
    at hl1
  have hlc : (leftExtensions (gaussLang seq) w₁).ncard = 1 := by
    dsimp only [w₁]; rw [hl1, Set.ncard_coe_finset]; decide
  exact ⟨hv_mem, hvb, hrc,
    (gaussLang seq).append_left_mem (u := [(2 : Fin 3)])
      (mem_leftExtensions_iff.1 (by dsimp only [w₁]; rw [hl1]; simp)),
    fun h ↦ by have := Language.isLeftSpecial_iff.1 h.1; omega, hlc, hm1⟩

end Papers.arxiv_2410_02032
