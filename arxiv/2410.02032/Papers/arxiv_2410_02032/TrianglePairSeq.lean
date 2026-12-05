module

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.TriangleBasics
public import Papers.arxiv_2410_02032.TriangleExtensions
public import Papers.arxiv_2410_02032.TriangleAgeZeroOne
public import Papers.arxiv_2410_02032.TriangleExtendedImages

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
# Triangle Map `(e, e, e)`: Bispecial Pair Sequence `(w_m^+, w_m^-)`

Formalization of Section 6.8 (`L1677–1724`) of Garrity–Osterman (`arXiv:2410.02032`), constructing
the canonical bispecial/right-special pair sequence `(w_m^+(seq), w_m^-(seq))`, its multiplicity
pairing `0 ≤ m(w_m^+) = -m(w_m^-) ≤ 1`, and coverage of all non-neutral bispecial words.
-/

public section

namespace Papers.arxiv_2410_02032

/-! ### 1. Finite Extension-Map Utilities and Sequence `w_m^+, w_m^-` (Section 6.8) -/

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

private lemma mem_of_isBispecial {seq : ℕ → ℕ} {n : ℕ} {w : Word3}
    (hbis : (gaussLangSeq seq n).IsBispecial w) : w ∈ gaussLangSeq seq n := by
  have h1 := Language.isLeftSpecial_iff.1 hbis.1
  have hne : (leftExtensions (gaussLangSeq seq n) w).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at h1
  obtain ⟨a, ha⟩ := hne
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

private lemma isCanonicalPrefixEEE_max (k : ℕ) (v b : Word3) :
    IsCanonicalPrefixEEE k (List.replicate k 0 ++ [2])
      ((List.replicate k 0 ++ [2]) ++ substWord (gaussSubstEEE k) v ++ b) := by
  rw [isCanonicalPrefixEEE_iff]; intro _; rfl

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

private def extPairOpt (aEmpty bEmpty kZero : Bool) (cd : Fin 3 × Fin 3) :
    Finset (Fin 3 × Fin 3) :=
  match leftExtBool aEmpty cd.1, rightExtBool bEmpty kZero cd.2 with
  | some x, some y => {(x, y)}
  | _, _ => ∅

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

private lemma coe_fin3_pair_01 : (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) = {0, 1} := by simp
private lemma coe_fin3_pair_02 : (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) = {0, 2} := by simp
private lemma coe_fin3_pair_12 : (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) = {1, 2} := by simp
lemma pair_02_ne_12 : ({(0 : Fin 3), 2} : Set (Fin 3)) ≠ {1, 2} := by
  intro h; have := Set.ext_iff.1 h 0; simp at this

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
  rw [hc]; ext x; fin_cases x <;> simp

private lemma set_fin3_ncard_cases (S : Set (Fin 3)) (h2 : 2 ≤ S.ncard) :
    S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = Set.univ := by
  have hle : S.ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_fin])
  rcases (by omega : S.ncard = 2 ∨ S.ncard = 3) with hc2 | hc3
  · rcases set_fin3_ncard2_cases S hc2 with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  · exact Or.inr (Or.inr (Or.inr (set_fin3_ncard3_eq_univ S hc3)))

private lemma set_fin3_ncard2_finset (S : Set (Fin 3)) (h2 : S.ncard = 2) :
    ∃ R : Finset (Fin 3), R.card = 2 ∧ S = (R : Set (Fin 3)) := by
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Fin 3), S = (F : Set (Fin 3)) :=
    ⟨(Set.toFinite S).toFinset, (Set.Finite.coe_toFinset (Set.toFinite S)).symm⟩
  rw [Set.ncard_coe_finset] at h2; exact ⟨F, h2, rfl⟩

private lemma set_fin3_ncard1_eq_singleton (S : Set (Fin 3)) (h1 : S.ncard = 1) :
    ∃ x : Fin 3, S = {x} := (Set.ncard_eq_one (s := S)).1 h1

private lemma biExtensions_eq_prod_of_left_singleton {A : Type*} {L : Language A}
    (hext : L.IsLeftExtendable) {w : List A} {x : A} (hl : leftExtensions L w = {x}) :
    biExtensions L w = (fun d : A ↦ (x, d)) '' rightExtensions L w := by
  ext ⟨a, d⟩
  simp only [mem_biExtensions_iff, Set.mem_image, mem_rightExtensions_iff, Prod.mk.injEq]
  refine ⟨fun had ↦ ?_, fun ⟨d', hd', hax, hdd⟩ ↦ ?_⟩
  · have ha : a ∈ leftExtensions L w := L.append_right_mem had
    rw [hl, Set.mem_singleton_iff] at ha
    exact ⟨d, L.append_left_mem (u := [a]) (by simpa [List.append_assoc] using had), ha.symm, rfl⟩
  · subst hax hdd
    obtain ⟨a', ha'⟩ := hext (w ++ [d']) hd'
    have ha'' : a' ∈ leftExtensions L w :=
      L.append_right_mem (v := [d']) (by simpa [List.append_assoc] using ha')
    rw [hl, Set.mem_singleton_iff] at ha''; subst ha''
    simpa [List.append_assoc] using ha'

private lemma singleton_left_ext_img (x : Fin 3) (R : Finset (Fin 3)) (hR : R.card = 2)
    (aEmpty kZero : Bool)
    (hx : if aEmpty then x ∈ ({0, 2} : Finset (Fin 3)) else x ∈ ({1, 2} : Finset (Fin 3))) :
    let bEmpty := decide (R ≠ {1, 2} ∨ kZero = true)
    let T := (R.image fun d ↦ (x, d)).biUnion (extPairOpt aEmpty bEmpty kZero)
    (∃ y : Fin 3, T.image Prod.fst = {y} ∧
      (if aEmpty then y ∈ ({1, 2} : Finset (Fin 3)) else y ∈ ({0, 2} : Finset (Fin 3)))) ∧
    (T.image Prod.snd).card = 2 ∧
    ((T.card : ℤ) - ((T.image Prod.fst).card : ℤ) - ((T.image Prod.snd).card : ℤ) + 1 = 0) := by
  revert x R hR aEmpty kZero hx; decide

/-- Recursive pair `(w_m^+(seq), w_m^-(seq))` in `gaussLang seq` (`L1699–1720`). -/
noncomputable def seqWPairEEE (seq : ℕ → ℕ) : ℕ → Word3 × Word3
  | 0 => ([], List.replicate (seq 0) 0)
  | 1 => (List.replicate (seq 0) 0 ++ [2],
      List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 1) 1)
  | m + 2 =>
    let v := seqWPairEEE (shiftSeq seq 1) (m + 1)
    let a₀ := if leftExtensions (gaussLangSeq seq 1) v.1 = {0, 2} then []
      else List.replicate (seq 0) 0 ++ [2]
    let a₁ := if m % 2 = 0 then [] else List.replicate (seq 0) 0 ++ [2]
    if v.1 = v.2 then
      if (rightExtensions (gaussLangSeq seq 1) v.1).ncard = 2 ∨ seq 0 = 0 then
        let b := if rightExtensions (gaussLangSeq seq 1) v.1 = {1, 2}
          then List.replicate (seq 0) 0 else []
        (a₀ ++ substWord (gaussSubstEEE (seq 0)) v.1 ++ b,
         a₀ ++ substWord (gaussSubstEEE (seq 0)) v.1 ++ b)
      else
        (a₀ ++ substWord (gaussSubstEEE (seq 0)) v.1,
         a₀ ++ substWord (gaussSubstEEE (seq 0)) v.1 ++ List.replicate (seq 0) 0)
    else
      let b₀ := if rightExtensions (gaussLangSeq seq 1) v.1 = {1, 2}
        then List.replicate (seq 0) 0 else []
      let b₁ := if rightExtensions (gaussLangSeq seq 1) v.2 = {1, 2}
        then List.replicate (seq 0) 0 else []
      (a₀ ++ substWord (gaussSubstEEE (seq 0)) v.1 ++ b₀,
       a₁ ++ substWord (gaussSubstEEE (seq 0)) v.2 ++ b₁)

theorem seqWPairEEE_zero (seq : ℕ → ℕ) :
    seqWPairEEE seq 0 = ([], List.replicate (seq 0) 0) := by rfl

theorem seqWPairEEE_one (seq : ℕ → ℕ) :
    seqWPairEEE seq 1 = (List.replicate (seq 0) 0 ++ [2],
      List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 1) 1) := by rfl

theorem seqWPairEEE_succ (seq : ℕ → ℕ) (m : ℕ) :
    seqWPairEEE seq (m + 2) =
      let v := seqWPairEEE (shiftSeq seq 1) (m + 1)
      let a₀ := if leftExtensions (gaussLangSeq seq 1) v.1 = {0, 2} then []
        else List.replicate (seq 0) 0 ++ [2]
      let a₁ := if m % 2 = 0 then [] else List.replicate (seq 0) 0 ++ [2]
      if v.1 = v.2 then
        if (rightExtensions (gaussLangSeq seq 1) v.1).ncard = 2 ∨ seq 0 = 0 then
          let b := if rightExtensions (gaussLangSeq seq 1) v.1 = {1, 2}
            then List.replicate (seq 0) 0 else []
          (a₀ ++ substWord (gaussSubstEEE (seq 0)) v.1 ++ b,
           a₀ ++ substWord (gaussSubstEEE (seq 0)) v.1 ++ b)
        else
          (a₀ ++ substWord (gaussSubstEEE (seq 0)) v.1,
           a₀ ++ substWord (gaussSubstEEE (seq 0)) v.1 ++ List.replicate (seq 0) 0)
      else
        let b₀ := if rightExtensions (gaussLangSeq seq 1) v.1 = {1, 2}
          then List.replicate (seq 0) 0 else []
        let b₁ := if rightExtensions (gaussLangSeq seq 1) v.2 = {1, 2}
          then List.replicate (seq 0) 0 else []
        (a₀ ++ substWord (gaussSubstEEE (seq 0)) v.1 ++ b₀,
         a₁ ++ substWord (gaussSubstEEE (seq 0)) v.2 ++ b₁) := by rfl

/-- The positive-multiplicity sequence `w_m^+(seq)` in `gaussLang seq`. -/
noncomputable def seqWPlusEEE (seq : ℕ → ℕ) (m : ℕ) : Word3 := (seqWPairEEE seq m).1

theorem seqWPlusEEE_def (seq : ℕ → ℕ) (m : ℕ) :
    seqWPlusEEE seq m = (seqWPairEEE seq m).1 := by rfl

@[simp, grind =] theorem seqWPlusEEE_zero (seq : ℕ → ℕ) : seqWPlusEEE seq 0 = [] := by rfl

@[simp, grind =] theorem seqWPlusEEE_one (seq : ℕ → ℕ) :
    seqWPlusEEE seq 1 = List.replicate (seq 0) 0 ++ [2] := by rfl

/-- The nonpositive-multiplicity companion sequence `w_m^-(seq)` in `gaussLang seq`. -/
noncomputable def seqWMinusEEE (seq : ℕ → ℕ) (m : ℕ) : Word3 := (seqWPairEEE seq m).2

theorem seqWMinusEEE_def (seq : ℕ → ℕ) (m : ℕ) :
    seqWMinusEEE seq m = (seqWPairEEE seq m).2 := by rfl

@[simp, grind =] theorem seqWMinusEEE_zero (seq : ℕ → ℕ) :
    seqWMinusEEE seq 0 = List.replicate (seq 0) 0 := by rfl

@[simp, grind =] theorem seqWMinusEEE_one (seq : ℕ → ℕ) :
    seqWMinusEEE seq 1 = List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 1) 1 := by rfl

private lemma isCanonicalPrefixEEE_nil_of_start_zero_or_two (k : ℕ) (w : Word3)
    (hw : ∃ t, w = 0 :: t ∨ w = 2 :: t) :
    IsCanonicalPrefixEEE k [] (substWord (gaussSubstEEE k) w) := by
  rw [isCanonicalPrefixEEE_iff]; rintro ⟨s, hs⟩
  obtain ⟨t, rfl | rfl⟩ := hw
  · rw [substWord_cons, gaussSubstEEE_zero] at hs
    cases k with | zero => simp at hs | succ k' => simp [List.replicate_succ] at hs
  · rw [substWord_cons, gaussSubstEEE_two, List.append_assoc, List.append_assoc] at hs
    simp only [List.replicate_succ', List.append_assoc] at hs
    have hd := congrArg (List.drop k) hs
    rw [List.drop_left' List.length_replicate, List.drop_left' List.length_replicate] at hd
    simp at hd

private lemma isCanonicalPrefixEEE_nil_of_start_zero_or_two_append (k : ℕ) (w b : Word3)
    (hw : ∃ t, w = 0 :: t ∨ w = 2 :: t) :
    IsCanonicalPrefixEEE k [] (substWord (gaussSubstEEE k) w ++ b) := by
  rw [isCanonicalPrefixEEE_iff]; rintro ⟨s, hs⟩
  obtain ⟨t, rfl | rfl⟩ := hw
  · rw [substWord_cons, gaussSubstEEE_zero] at hs
    cases k with | zero => simp at hs | succ k' => simp [List.replicate_succ] at hs
  · rw [substWord_cons, gaussSubstEEE_two, List.append_assoc, List.append_assoc,
      List.append_assoc] at hs
    simp only [List.replicate_succ', List.append_assoc] at hs
    have hd := congrArg (List.drop k) hs
    rw [List.drop_left' List.length_replicate, List.drop_left' List.length_replicate] at hd
    simp at hd

private lemma start_zero_or_two_rep02 (k : ℕ) (t : Word3) :
    ∃ s, List.replicate k (0 : Fin 3) ++ [2] ++ t = 0 :: s ∨
      List.replicate k (0 : Fin 3) ++ [2] ++ t = 2 :: s := by
  cases k with
  | zero => exact ⟨t, Or.inr rfl⟩
  | succ k' => exact ⟨List.replicate k' 0 ++ [2] ++ t, Or.inl (by simp [List.replicate_succ])⟩

private lemma mem_gaussLang_of_nonempty_biExtensions (seq : ℕ → ℕ) {w : Word3} {p : Fin 3 × Fin 3}
    (hp : p ∈ biExtensions (gaussLang seq) w) : w ∈ gaussLang seq := by
  rw [mem_biExtensions_iff] at hp
  exact (gaussLang seq).factor_closed (u := [p.1]) (w := [p.2]) hp

private lemma parity_leftExt_of_sub (seq : ℕ → ℕ) (k : ℕ) {v : Word3}
    (hvb : (gaussLang (shiftSeq seq 1)).IsBispecial v)
    (heven : k % 2 = 0 → leftExtensions (gaussLang (shiftSeq seq 1)) v ⊆ {0, 2})
    (hodd : k % 2 = 1 → leftExtensions (gaussLang (shiftSeq seq 1)) v ⊆ {1, 2}) :
    (k % 2 = 0 → leftExtensions (gaussLangSeq seq 1) v = {0, 2}) ∧
    (k % 2 = 1 → leftExtensions (gaussLangSeq seq 1) v = {1, 2}) := by
  have hl2 := Language.isLeftSpecial_iff.1 hvb.1
  rw [← gaussLangSeq_eq_gaussLang_shiftSeq] at hl2 heven hodd
  refine ⟨fun hk0 ↦ Set.eq_of_subset_of_ncard_le (heven hk0)
    (by rw [Set.ncard_pair (by decide)]; omega) (Set.toFinite _),
    fun hk1 ↦ Set.eq_of_subset_of_ncard_le (hodd hk1)
      (by rw [Set.ncard_pair (by decide)]; omega) (Set.toFinite _)⟩

private lemma unique_ext_img_data (seq : ℕ → ℕ) {v a b w : Word3}
    (hvb : (gaussLangSeq seq 1).IsBispecial v) (hage : 1 ≤ bispecialAgeEEE (shiftSeq seq 1) v)
    (hle : leftExtensions (gaussLangSeq seq 1) v = {0, 2} ∨
      leftExtensions (gaussLangSeq seq 1) v = {1, 2})
    (hun : (rightExtensions (gaussLangSeq seq 1) v).ncard = 2 ∨ seq 0 = 0)
    (ha : a = (if leftExtensions (gaussLangSeq seq 1) v = {0, 2} then []
      else List.replicate (seq 0) 0 ++ [2]))
    (hb : b = (if rightExtensions (gaussLangSeq seq 1) v = {1, 2} then List.replicate (seq 0) 0
      else []))
    (hw : w = a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) :
    (gaussLang seq).IsBispecial w ∧
    IsCanonicalPrefixEEE (seq 0) a w ∧
    (rightExtensions (gaussLang seq) w).ncard = (rightExtensions (gaussLangSeq seq 1) v).ncard ∧
    multiplicity (gaussLang seq) w = multiplicity (gaussLangSeq seq 1) v ∧
    leftExtensions (gaussLang seq) w =
      (if leftExtensions (gaussLangSeq seq 1) v = {0, 2} then {1, 2} else {0, 2}) ∧
    ∀ u, ((gaussLang seq).IsBispecial u ∧ ∃ a' b',
      (a' = [] ∨ a' = List.replicate (seq 0) 0 ++ [2]) ∧
      (b' = [] ∨ b' = List.replicate (seq 0) 0) ∧
      IsCanonicalPrefixEEE (seq 0) a' u ∧
      u = a' ++ substWord (gaussSubstEEE (seq 0)) v ++ b') → u = w := by
  have ha_mem : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2] := by rw [ha]; split_ifs <;> simp
  have hb_mem : b = [] ∨ b = List.replicate (seq 0) 0 := by rw [hb]; split_ifs <;> simp
  have hlist := prop_ext_img_list seq hvb hage hle
  obtain ⟨⟨w', ⟨hbis', a', b', ha', hb', hcan', hw'_eq⟩, hw'_uniq⟩, hw'_pres⟩ :=
    prop_eee_unique_ext_img seq hvb hage hun
  have hab_eq : a' = a ∧ b' = b := by
    obtain ⟨ha_eq, _, h12, h2, h3, _⟩ :=
      hlist.2.1 a' b' ha' hb' (hw'_eq ▸ hcan') (hw'_eq ▸ hbis')
    refine ⟨ha_eq.trans ha.symm, ?_⟩
    rw [hb]; split_ifs with hR12
    · exact h2 hR12
    · rcases hun with hc2 | hk0
      · rcases set_fin3_ncard2_cases _ hc2 with hR | hR | hR
        exacts [h12 (Or.inl hR), h12 (Or.inr hR), absurd hR hR12]
      · rcases set_fin3_ncard_cases _ (Language.isRightSpecial_iff.1 hvb.2) with
          hR | hR | hR | hR
        exacts [h12 (Or.inl hR), h12 (Or.inr hR), absurd hR hR12, h3 hR hk0]
  obtain ⟨rfl, rfl⟩ := hab_eq
  have hw_eq_w' : w' = w := hw'_eq.trans hw.symm
  rw [hw_eq_w'] at hbis' hcan' hw'_uniq
  obtain ⟨⟨hrc_eq, hm_eq⟩, _⟩ :=
    hw'_pres w _ _ ha_mem hb_mem hcan' hw hbis'
  have hleft := (hlist.2.1 _ _ ha_mem hb_mem (hw ▸ hcan') (hw ▸ hbis')).2.1
  rw [← hw] at hleft
  exact ⟨hbis', hcan', hrc_eq, hm_eq, hleft, hw'_uniq⟩

private lemma parity_pair_concl {seq : ℕ → ℕ} {k : ℕ} {v₀ w₀ w₁ : Word3}
    (hv0_even : k % 2 = 0 → leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2})
    (hv0_odd : k % 2 = 1 → leftExtensions (gaussLangSeq seq 1) v₀ = {1, 2})
    (hl0 : leftExtensions (gaussLang seq) w₀ =
      if leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} then {1, 2} else {0, 2})
    (hl1 : leftExtensions (gaussLang seq) w₁ ⊆
      if leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} then {1, 2} else {0, 2})
    (hst0 : k % 2 = 1 → ∃ t, w₀ = 0 :: t ∨ w₀ = 2 :: t)
    (hst1 : k % 2 = 1 → ∃ t, w₁ = 0 :: t ∨ w₁ = 2 :: t) :
    ((k + 1) % 2 = 0 → leftExtensions (gaussLang seq) w₀ = {0, 2} ∧
      (∃ t, w₀ = 0 :: t ∨ w₀ = 2 :: t) ∧
      leftExtensions (gaussLang seq) w₁ ⊆ {0, 2} ∧ (∃ t, w₁ = 0 :: t ∨ w₁ = 2 :: t)) ∧
    ((k + 1) % 2 = 1 → leftExtensions (gaussLang seq) w₀ = {1, 2} ∧
      leftExtensions (gaussLang seq) w₁ ⊆ {1, 2}) := by
  refine ⟨fun hk1_even ↦ ?_, fun hk1_odd ↦ ?_⟩
  · have hodd : k % 2 = 1 := by omega
    have hne02 : leftExtensions (gaussLangSeq seq 1) v₀ ≠ {0, 2} :=
      hv0_odd hodd ▸ pair_02_ne_12.symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne02)] at hl0 hl1
    exact ⟨hl0, hst0 hodd, hl1, hst1 hodd⟩
  · have heven : k % 2 = 0 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hv0_even heven) h)] at hl0 hl1
    exact ⟨hl0, hl1⟩

private lemma non_unique_w1_data (seq : ℕ → ℕ) {k : ℕ} {v₀ v₁ w₁ : Word3}
    (hv_even : k % 2 = 0 → leftExtensions (gaussLang (shiftSeq seq 1)) v₀ = {0, 2} ∧
      (∃ t, v₀ = 0 :: t ∨ v₀ = 2 :: t) ∧
      leftExtensions (gaussLang (shiftSeq seq 1)) v₁ ⊆ {0, 2} ∧ (∃ t, v₁ = 0 :: t ∨ v₁ = 2 :: t))
    (hv_odd : k % 2 = 1 → leftExtensions (gaussLang (shiftSeq seq 1)) v₀ = {1, 2} ∧
      leftExtensions (gaussLang (shiftSeq seq 1)) v₁ ⊆ {1, 2})
    (hv1_mem : v₁ ∈ gaussLangSeq seq 1) (hrc_v1 : (rightExtensions (gaussLangSeq seq 1) v₁).ncard =
      2)
    (hv1_bis : ¬ (gaussLang (shiftSeq seq 1)).IsBispecial v₁)
    (hv1_nz : (1 : Fin 3) ∈ v₁ ∨ (2 : Fin 3) ∈ v₁)
    (hw1_form : w₁ = (if k % 2 = 0 then [] else List.replicate (seq 0) 0 ++ [2]) ++
      substWord (gaussSubstEEE (seq 0)) v₁ ++
      (if rightExtensions (gaussLangSeq seq 1) v₁ = {1, 2} then List.replicate (seq 0) 0 else [])) :
    w₁ ∈ gaussLang seq ∧ ¬ (gaussLang seq).IsBispecial w₁ ∧
    (rightExtensions (gaussLang seq) w₁).ncard = 2 ∧
    multiplicity (gaussLang seq) w₁ = 0 ∧
    (leftExtensions (gaussLang seq) w₁).Nonempty ∧
    (k % 2 = 0 → leftExtensions (gaussLang seq) w₁ ⊆ {1, 2}) ∧
    (k % 2 = 1 → leftExtensions (gaussLang seq) w₁ ⊆ {0, 2}) := by
  let a₁ : Word3 := if k % 2 = 0 then [] else List.replicate (seq 0) 0 ++ [2]
  let b₁ : Word3 := if rightExtensions (gaussLangSeq seq 1) v₁ = {1, 2}
    then List.replicate (seq 0) 0 else []
  have ha1_mem : a₁ = [] ∨ a₁ = List.replicate (seq 0) 0 ++ [2] := by
    dsimp only [a₁]; split_ifs <;> simp
  have hb1_mem : b₁ = [] ∨ b₁ = List.replicate (seq 0) 0 := by
    dsimp only [b₁]; split_ifs <;> simp
  have hnz1 : (1 : Fin 3) ∈ w₁ ∨ (2 : Fin 3) ∈ w₁ := by
    rw [hw1_form]; exact nz_of_subst_nz hv1_nz
  have hcan1 : IsCanonicalPrefixEEE (seq 0) a₁ w₁ := by
    rw [hw1_form]
    by_cases hk0 : k % 2 = 0
    · have ha_nil : a₁ = [] := by simp [a₁, hk0]
      have hb_eq : (if rightExtensions (gaussLangSeq seq 1) v₁ = {1, 2}
          then List.replicate (seq 0) 0 else []) = b₁ := rfl
      rw [ha_nil, hb_eq]
      simp only [hk0, ↓reduceIte, List.nil_append]
      exact isCanonicalPrefixEEE_nil_of_start_zero_or_two_append (seq 0) v₁ b₁
        (hv_even hk0).2.2.2
    · have ha_max : a₁ = List.replicate (seq 0) 0 ++ [2] := by simp [a₁, hk0]
      have hb_eq : (if rightExtensions (gaussLangSeq seq 1) v₁ = {1, 2}
          then List.replicate (seq 0) 0 else []) = b₁ := rfl
      rw [ha_max, hb_eq]
      simp only [hk0, ↓reduceIte]
      exact isCanonicalPrefixEEE_max (seq 0) v₁ b₁
  have hnot_ls : ¬ (gaussLangSeq seq 1).IsLeftSpecial v₁ := fun hls ↦
    hv1_bis ⟨by rwa [← gaussLangSeq_eq_gaussLang_shiftSeq],
      by rw [Language.isRightSpecial_iff, ← gaussLangSeq_eq_gaussLang_shiftSeq, hrc_v1]⟩
  have hlc_v1 : (leftExtensions (gaussLangSeq seq 1) v₁).ncard = 1 := by
    obtain ⟨c, hc⟩ := (gaussLangSeq_isExtendable seq 1).1 v₁ hv1_mem
    have hpos := (show (leftExtensions (gaussLangSeq seq 1) v₁).Nonempty from ⟨c, hc⟩).ncard_pos
    rw [Language.isLeftSpecial_iff] at hnot_ls; omega
  obtain ⟨x, hx_le⟩ := set_fin3_ncard1_eq_singleton _ hlc_v1
  obtain ⟨R, hR_card, hR_eq⟩ := set_fin3_ncard2_finset _ hrc_v1
  have hbi_v1 : biExtensions (gaussLangSeq seq 1) v₁ =
      ((R.image fun d ↦ (x, d) : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
    rw [biExtensions_eq_prod_of_left_singleton (gaussLangSeq_isExtendable seq 1).1 hx_le,
      hR_eq, Finset.coe_image]
  have hbi_w1 := biExtensions_ante_gaussLang seq ha1_mem hb1_mem
    (hw1_form ▸ hnz1) (hw1_form ▸ hcan1)
  rw [← hw1_form, hbi_v1, extSet_eq_biUnion] at hbi_w1
  have hb1_dec : decide (b₁ = []) = decide (R ≠ {1, 2} ∨ decide (seq 0 = 0) = true) := by
    dsimp only [b₁]
    by_cases hR12 : (R : Set (Fin 3)) = {1, 2}
    · have hR' : R = {1, 2} := Finset.coe_inj.1 (by simpa using hR12)
      by_cases hk0 : seq 0 = 0 <;> simp [hR_eq, hR', hk0]
    · have hR' : R ≠ {1, 2} := fun h ↦ hR12 (by simp [h])
      simp [hR_eq, hR12, hR']
  have hx_in : if decide (a₁ = []) then x ∈ ({0, 2} : Finset (Fin 3))
      else x ∈ ({1, 2} : Finset (Fin 3)) := by
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have ha1_nil : a₁ = [] := by simp [a₁, hk0]
      have hsub := (hv_even hk0).2.2.1
      rw [← gaussLangSeq_eq_gaussLang_shiftSeq, hx_le] at hsub
      simp only [ha1_nil, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      simpa using hsub rfl
    · have ha1_ne : a₁ ≠ [] := by simp [a₁, hk1]
      have hsub := (hv_odd hk1).2
      rw [← gaussLangSeq_eq_gaussLang_shiftSeq, hx_le] at hsub
      simp only [decide_eq_false ha1_ne, Finset.mem_insert, Finset.mem_singleton]
      simpa using hsub rfl
  obtain ⟨⟨y, hy_fst, hy_mem⟩, hy_snd_card, hy_mult⟩ :=
    singleton_left_ext_img x R hR_card (decide (a₁ = [])) (decide (seq 0 = 0)) hx_in
  rw [← hb1_dec] at hy_fst hy_snd_card hy_mult
  set T := (R.image fun d ↦ (x, d)).biUnion
    (extPairOpt (decide (a₁ = [])) (decide (b₁ = [])) (decide (seq 0 = 0)))
  rw [gaussLang_def] at hbi_w1
  obtain ⟨hl1, hr1, hm1⟩ := extSet_finset_summary T hbi_w1
  rw [← gaussLang_def] at hl1 hr1 hm1
  have hrc1 : (rightExtensions (gaussLang seq) w₁).ncard = 2 := by
    rw [hr1, Set.ncard_coe_finset, hy_snd_card]
  have hmult1 : multiplicity (gaussLang seq) w₁ = 0 := by rw [hm1, hy_mult]
  have hnot_bis1 : ¬ (gaussLang seq).IsBispecial w₁ := fun hbw1 ↦ by
    have hlc : (leftExtensions (gaussLang seq) w₁).ncard = 1 := by
      rw [hl1, hy_fst, Set.ncard_coe_finset, Finset.card_singleton]
    have := Language.isLeftSpecial_iff.1 hbw1.1; omega
  have hmem1 : w₁ ∈ gaussLang seq := by
    obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < (T.image Prod.snd).card)
    have hmem_bi : (y, d) ∈ biExtensions (gaussLang seq) w₁ := by
      rw [gaussLang_def, hbi_w1, Finset.mem_coe]
      obtain ⟨⟨a', d'⟩, had', rfl⟩ := Finset.mem_image.1 hd
      have ha'_eq : a' = y := by
        rw [← Finset.mem_singleton, ← hy_fst]; exact Finset.mem_image_of_mem _ had'
      rwa [← ha'_eq]
    exact mem_gaussLang_of_nonempty_biExtensions seq hmem_bi
  refine ⟨hmem1, hnot_bis1, hrc1, hmult1, ⟨y, by rw [hl1, hy_fst]; simp⟩, fun hk0 ↦ ?_,
    fun hk1 ↦ ?_⟩
  · have ha1_nil : a₁ = [] := by simp [a₁, hk0]
    simp only [ha1_nil, decide_true, ↓reduceIte] at hy_mem
    rw [hl1, hy_fst, Finset.coe_singleton]; intro z hz
    rw [Set.mem_singleton_iff] at hz; subst hz; simpa using hy_mem
  · have ha1_ne : a₁ ≠ [] := by simp [a₁, hk1]
    simp only [decide_eq_false ha1_ne] at hy_mem
    rw [hl1, hy_fst, Finset.coe_singleton]; intro z hz
    rw [Set.mem_singleton_iff] at hz; subst hz; simpa using hy_mem

private lemma cov_general_step {seq : ℕ → ℕ} {k : ℕ} {v₀ v₁ : Word3}
    (hv_cov : ∀ u ∈ gaussLang (shiftSeq seq 1), (gaussLang (shiftSeq seq 1)).IsBispecial u →
      bispecialAgeEEE (shiftSeq seq 1) u = k + 1 →
      (multiplicity (gaussLang (shiftSeq seq 1)) u ≠ 0 ∨
        (rightExtensions (gaussLang (shiftSeq seq 1)) u).ncard = 3) → u = v₀ ∨ u = v₁)
    {u : Word3} (hu : u ∈ gaussLang seq) (hbu : (gaussLang seq).IsBispecial u)
    (hagu : bispecialAgeEEE seq u = k + 2)
    (horu : multiplicity (gaussLang seq) u ≠ 0 ∨ (rightExtensions (gaussLang seq) u).ncard = 3) :
    ∃ a b : Word3, (a = [] ∨ a = List.replicate (seq 0) 0 ++ [2]) ∧
      (b = [] ∨ b = List.replicate (seq 0) 0) ∧
      IsCanonicalPrefixEEE (seq 0) a u ∧
      u = a ++ substWord (gaussSubstEEE (seq 0)) (anteMapEEE seq u) ++ b ∧
      (anteMapEEE seq u = v₀ ∨ anteMapEEE seq u = v₁) := by
  have hnzu : (1 : Fin 3) ∈ u ∨ (2 : Fin 3) ∈ u := nz_of_age_pos (by rw [hagu]; omega)
  obtain ⟨v, a, b, hvb, ha, hb, hcan, hu_eq⟩ := cor_possible_ext_image seq hu hnzu hbu
  have hv_mem : v ∈ gaussLangSeq seq 1 := mem_of_isBispecial hvb
  have hv_eq : v = anteMapEEE seq u := (anteMapEEE_eq_of seq hu hnzu hv_mem
    (ha.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _))
    (hb.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
    hcan hu_eq).symm
  have hage_v := bispecialAgeEEE_anteMapEEE seq hnzu
  rw [hagu, ← hv_eq] at hage_v
  have hv_mem' : v ∈ gaussLang (shiftSeq seq 1) := by rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
  have hvb' : (gaussLang (shiftSeq seq 1)).IsBispecial v := by
    rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
  have hrc_le : (rightExtensions (gaussLangSeq seq 1) v).ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_fin])
  have hrc_ge := Language.isRightSpecial_iff.1 hvb.2
  have horv : multiplicity (gaussLang (shiftSeq seq 1)) v ≠ 0 ∨
      (rightExtensions (gaussLang (shiftSeq seq 1)) v).ncard = 3 := by
    rw [← gaussLangSeq_eq_gaussLang_shiftSeq]
    rcases (by omega : (rightExtensions (gaussLangSeq seq 1) v).ncard = 2 ∨
        (rightExtensions (gaussLangSeq seq 1) v).ncard = 3) with hrc2 | hrc3
    · left
      obtain ⟨_, hw₀_pres⟩ := prop_eee_unique_ext_img seq hvb (by omega) (Or.inl hrc2)
      obtain ⟨⟨_, hm_eq_v⟩, _⟩ := hw₀_pres u a b ha hb (hu_eq ▸ hcan) hu_eq hbu
      rcases horu with hm_ne | hr3
      · rw [← hm_eq_v]; exact hm_ne
      · omega
    · exact Or.inr hrc3
  have hcov_v := hv_cov v hv_mem' hvb' (by omega) horv
  rw [hv_eq] at hcov_v hu_eq
  exact ⟨a, b, ha, hb, hcan, hu_eq, hcov_v⟩

private lemma leftExtensions_w1_sub_of_non_unique (seq : ℕ → ℕ) {v₀ w₁ : Word3}
    (hv0_disj : leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} ∨
      leftExtensions (gaussLangSeq seq 1) v₀ = {1, 2})
    (hcan1 : IsCanonicalPrefixEEE (seq 0)
      (if leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} then []
        else List.replicate (seq 0) 0 ++ [2]) w₁)
    (hw1_form : w₁ = (if leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} then []
        else List.replicate (seq 0) 0 ++ [2]) ++
      substWord (gaussSubstEEE (seq 0)) v₀ ++ List.replicate (seq 0) 0)
    (hnz1 : (1 : Fin 3) ∈ w₁ ∨ (2 : Fin 3) ∈ w₁) :
    leftExtensions (gaussLang seq) w₁ ⊆
      if leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} then {1, 2} else {0, 2} := by
  let a₀ : Word3 := if leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} then []
    else List.replicate (seq 0) 0 ++ [2]
  have ha0_mem : a₀ = [] ∨ a₀ = List.replicate (seq 0) 0 ++ [2] := by
    dsimp only [a₀]; split_ifs <;> simp
  have hbi := biExtensions_ante_gaussLang seq ha0_mem (Or.inr rfl)
    (hw1_form ▸ hnz1) (hw1_form ▸ hcan1)
  rw [← hw1_form] at hbi
  intro x hx
  rw [leftExtensions_eq_fst_biExtensions (gaussLang_isExtendable seq).2, hbi] at hx
  obtain ⟨⟨x', y'⟩, ⟨c, d, hcd, hcx, _⟩, rfl⟩ := hx
  have hc : c ∈ leftExtensions (gaussLangSeq seq 1) v₀ :=
    (gaussLangSeq seq 1).append_right_mem (mem_biExtensions_iff.1 hcd)
  rw [leftExtMapEEE_eq_bool] at hcx; dsimp only [a₀] at hcx ⊢
  split_ifs with h02
  · simp only [h02, ↓reduceIte, decide_true] at hcx
    rw [h02] at hc; rcases hc with rfl | rfl <;> simp [leftExtBool] at hcx <;> simp [← hcx]
  · have h12 := hv0_disj.resolve_left h02
    have hne : decide (List.replicate (seq 0) (0 : Fin 3) ++ [2] = []) = false :=
      decide_eq_false (by simp)
    simp only [h02, ↓reduceIte, hne] at hcx
    rw [h12] at hc
    rcases hc with rfl | rfl <;> simp [leftExtBool] at hcx <;> simp [← hcx]

private lemma start_zero_or_two_of_a (k : ℕ) (a v b w : Word3)
    (ha : a = List.replicate k 0 ++ [2])
    (hw : w = a ++ substWord (gaussSubstEEE k) v ++ b) :
    ∃ t, w = 0 :: t ∨ w = 2 :: t := by
  rw [hw, ha]; simpa [List.append_assoc] using start_zero_or_two_rep02 k _

theorem seqWPairEEE_ind (k : ℕ) : ∀ seq : ℕ → ℕ,
    let w₀ := seqWPlusEEE seq (k + 1)
    let w₁ := seqWMinusEEE seq (k + 1)
    w₀ ∈ gaussLang seq ∧ (gaussLang seq).IsBispecial w₀ ∧ bispecialAgeEEE seq w₀ = k + 1 ∧
    ((1 : Fin 3) ∈ w₀ ∨ (2 : Fin 3) ∈ w₀) ∧ ((1 : Fin 3) ∈ w₁ ∨ (2 : Fin 3) ∈ w₁) ∧
    (k % 2 = 0 → leftExtensions (gaussLang seq) w₀ = {0, 2} ∧
      (∃ t, w₀ = 0 :: t ∨ w₀ = 2 :: t) ∧
      leftExtensions (gaussLang seq) w₁ ⊆ {0, 2} ∧ (∃ t, w₁ = 0 :: t ∨ w₁ = 2 :: t)) ∧
    (k % 2 = 1 → leftExtensions (gaussLang seq) w₀ = {1, 2} ∧
      leftExtensions (gaussLang seq) w₁ ⊆ {1, 2}) ∧
    w₁ ∈ gaussLang seq ∧ (leftExtensions (gaussLang seq) w₁).Nonempty ∧
    ((rightExtensions (gaussLang seq) w₀).ncard = 2 ∨
      (rightExtensions (gaussLang seq) w₀).ncard = 3) ∧
    ((rightExtensions (gaussLang seq) w₁).ncard = 2 ∨
      (rightExtensions (gaussLang seq) w₁).ncard = 3) ∧
    (w₀ ≠ w₁ → (rightExtensions (gaussLang seq) w₀).ncard = 2 ∧
      (rightExtensions (gaussLang seq) w₁).ncard = 2) ∧
    0 ≤ multiplicity (gaussLang seq) w₀ ∧
    multiplicity (gaussLang seq) w₀ = -multiplicity (gaussLang seq) w₁ ∧
    multiplicity (gaussLang seq) w₀ ≤ 1 ∧
    (w₀ = w₁ → multiplicity (gaussLang seq) w₀ = 0) ∧
    ((gaussLang seq).IsBispecial w₁ → bispecialAgeEEE seq w₁ = k + 1) ∧
    (∀ u ∈ gaussLang seq, (gaussLang seq).IsBispecial u → bispecialAgeEEE seq u = k + 1 →
      (multiplicity (gaussLang seq) u ≠ 0 ∨ (rightExtensions (gaussLang seq) u).ncard = 3) →
      u = w₀ ∨ u = w₁) := by
  induction k with
  | zero =>
    intro seq w₀ w₁
    have hw0_eq : w₀ = List.replicate (seq 0) 0 ++ [2] := rfl
    have hw1_eq : w₁ = List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 1) 1 := rfl
    have h2 := biExtensions_rep0_2 seq 0
    rw [← gaussLang_def, Nat.zero_add, ← hw0_eq] at h2
    have hbis0 : (gaussLang seq).IsBispecial w₀ :=
      ⟨by rw [Language.isLeftSpecial_iff, h2.2.1, Set.ncard_pair (by decide)],
       by rw [Language.isRightSpecial_iff, h2.2.2.2.1]; split_ifs <;> omega⟩
    have hmem0 : w₀ ∈ gaussLang seq := mem_of_isBispecial hbis0
    have hnz0 : (1 : Fin 3) ∈ w₀ ∨ (2 : Fin 3) ∈ w₀ := Or.inr (by simp [hw0_eq])
    have hnz1 : (1 : Fin 3) ∈ w₁ ∨ (2 : Fin 3) ∈ w₁ := Or.inr (by simp [hw1_eq])
    have hcan0 : IsCanonicalPrefixEEE (seq 0) (List.replicate (seq 0) 0 ++ [2]) w₀ := by
      rw [isCanonicalPrefixEEE_iff]; intro _; exact hw0_eq
    have hante0 : anteMapEEE seq w₀ = [] := anteMapEEE_eq_of seq hmem0 hnz0
      (nil_mem_gaussLangSeq seq 1) (isAnteLeftBoundaryEEE_max _) (isAnteRightBoundaryEEE_nil _)
      hcan0 (by simp [hw0_eq])
    have hage0 : bispecialAgeEEE seq w₀ = 1 := by
      rw [bispecialAgeEEE_anteMapEEE seq hnz0, hante0,
        (bispecialAgeEEE_eq_zero_iff (shiftSeq seq 1) []).2 ⟨0, rfl⟩]
    have hst0 : ∃ t, w₀ = 0 :: t ∨ w₀ = 2 :: t := by
      simpa [hw0_eq] using start_zero_or_two_rep02 (seq 0) []
    have hst1 : ∃ t, w₁ = 0 :: t ∨ w₁ = 2 :: t := by
      simpa [hw1_eq,
        List.append_assoc] using start_zero_or_two_rep02 (seq 0) (List.replicate (seq 1) 1)
    have hcov : ∀ u ∈ gaussLang seq, (gaussLang seq).IsBispecial u → bispecialAgeEEE seq u = 1 →
        (multiplicity (gaussLang seq) u ≠ 0 ∨ (rightExtensions (gaussLang seq) u).ncard = 3) →
        u = w₀ ∨ u = w₁ := by
      intro u hu hbu hagu horu
      have him := cor_eee_originate seq hu hbu (hagu ▸ le_rfl) horu
      dsimp only at him
      rw [hagu, Nat.sub_self, iterAnteEEE_zero] at him
      rcases him with h0 | ⟨_, h1⟩
      · exact Or.inl (h0.trans hw0_eq.symm)
      · exact Or.inr (h1.trans hw1_eq.symm)
    rcases Nat.eq_zero_or_pos (seq 1) with hk1 | hk1
    · have hw_eq : w₁ = w₀ := by simp [hw1_eq, hw0_eq, hk1]
      have hcov0 : ∀ u ∈ gaussLang seq, (gaussLang seq).IsBispecial u → bispecialAgeEEE seq u = 1 →
          (multiplicity (gaussLang seq) u ≠ 0 ∨ (rightExtensions (gaussLang seq) u).ncard = 3) →
          u = w₀ ∨ u = w₀ := fun u hu hbu hagu horu ↦ by
        simpa [hw_eq] using hcov u hu hbu hagu horu
      rw [hw_eq]
      refine ⟨hmem0, hbis0, hage0, hnz0, hnz0, fun _ ↦ ⟨h2.2.1, hst0, h2.2.1.subset, hst0⟩,
        fun h ↦ by simp at h, hmem0, ⟨0, by rw [h2.2.1]; simp⟩, ?_, ?_,
        fun h ↦ absurd rfl h, by omega, ?_, by omega, fun _ ↦ ?_, fun _ ↦ hage0, hcov0⟩
      · rw [h2.2.2.2.1]; split_ifs <;> simp
      · rw [h2.2.2.2.1]; split_ifs <;> simp
      · rw [h2.2.2.2.2]; simp [hk1]
      · rw [h2.2.2.2.2]; simp [hk1]
    · have h21 := biExtensions_rep0_2_rep1 seq 0 hk1
      rw [← gaussLang_def, Nat.zero_add, ← hw1_eq] at h21
      have hbis1 : (gaussLang seq).IsBispecial w₁ :=
        ⟨by rw [Language.isLeftSpecial_iff, h21.2.1, Set.ncard_pair (by decide)],
         by rw [Language.isRightSpecial_iff, h21.2.2.1, Set.ncard_pair (by decide)]⟩
      have hmem1 : w₁ ∈ gaussLang seq := mem_of_isBispecial hbis1
      have hne : w₀ ≠ w₁ := fun h ↦ by
        have hl := congrArg List.length h; simp [hw0_eq, hw1_eq] at hl; omega
      have hcan1 : IsCanonicalPrefixEEE (seq 0) (List.replicate (seq 0) 0 ++ [2]) w₁ := by
        rw [isCanonicalPrefixEEE_iff]; intro _; rfl
      have hsub_rep0 : List.replicate (seq 1) (1 : Fin 3) =
          substWord (gaussSubstEEE (seq 0)) (List.replicate (seq 1) 0) := by
        induction seq 1 with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, gaussSubstEEE_zero, ih]
      have hante1 : anteMapEEE seq w₁ = List.replicate (seq 1) 0 := anteMapEEE_eq_of seq hmem1 hnz1
        (by rw [rep0_mem_gaussLangSeq_iff]; exact Nat.le_succ _) (isAnteLeftBoundaryEEE_max _)
        (isAnteRightBoundaryEEE_nil _) hcan1 (by simp [hw1_eq, hsub_rep0])
      have hage1 : bispecialAgeEEE seq w₁ = 1 := by
        rw [bispecialAgeEEE_anteMapEEE seq hnz1, hante1,
          (bispecialAgeEEE_eq_zero_iff (shiftSeq seq 1) _).2 ⟨seq 1, rfl⟩]
      have hrc0 : (rightExtensions (gaussLang seq) w₀).ncard = 2 := by
        rw [h2.2.2.2.1]; have h1 : seq 1 ≠ 0 := by omega
        simp [h1]
      have hrc1 : (rightExtensions (gaussLang seq) w₁).ncard = 2 := by
        rw [h21.2.2.1, Set.ncard_pair (by decide)]
      refine ⟨hmem0, hbis0, hage0, hnz0, hnz1,
        fun _ ↦ ⟨h2.2.1, hst0, h21.2.1.subset, hst1⟩, fun h ↦ by simp at h, hmem1,
        ⟨0, by rw [h21.2.1]; simp⟩, Or.inl hrc0, Or.inl hrc1, fun _ ↦ ⟨hrc0, hrc1⟩, ?_, ?_, ?_,
        fun h ↦ absurd h hne, fun _ ↦ hage1, hcov⟩
      · rw [h2.2.2.2.2]; split_ifs <;> omega
      · rw [h2.2.2.2.2, h21.2.2.2]; split_ifs <;> omega
      · rw [h2.2.2.2.2]; split_ifs <;> omega
  | succ k ih =>
    intro seq w₀ w₁
    have hw0_eq : w₀ = seqWPlusEEE seq (k + 2) := rfl
    have hw1_eq : w₁ = seqWMinusEEE seq (k + 2) := rfl
    obtain ⟨_, hv0_bis', hv0_age, hv0_nz, hv1_nz, hv_even, hv_odd, _, _,
      hv0_rc, _, hv_ne_rc, hm0_nn, hm0_neg, hm0_le, hm_eq0, hv1_age, hv_cov⟩ :=
      ih (shiftSeq seq 1)
    set v₀ := seqWPlusEEE (shiftSeq seq 1) (k + 1)
    set v₁ := seqWMinusEEE (shiftSeq seq 1) (k + 1)
    have hv0_mem : v₀ ∈ gaussLangSeq seq 1 := by rwa [gaussLangSeq_eq_gaussLang_shiftSeq]
    have hv0_bis : (gaussLangSeq seq 1).IsBispecial v₀ := by
      rwa [gaussLangSeq_eq_gaussLang_shiftSeq]
    have hv1_mem : v₁ ∈ gaussLangSeq seq 1 := by rwa [gaussLangSeq_eq_gaussLang_shiftSeq]
    obtain ⟨hv0_even_02, hv0_odd_12⟩ := parity_leftExt_of_sub seq k hv0_bis'
      (fun h ↦ (hv_even h).1.subset) (fun h ↦ (hv_odd h).1.subset)
    have hv0_le_disj : leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} ∨
        leftExtensions (gaussLangSeq seq 1) v₀ = {1, 2} :=
      (Nat.mod_two_eq_zero_or_one k).imp hv0_even_02 hv0_odd_12
    let a₀ : Word3 := if leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} then []
      else List.replicate (seq 0) 0 ++ [2]
    let a₁ : Word3 := if k % 2 = 0 then [] else List.replicate (seq 0) 0 ++ [2]
    have ha0_mem : a₀ = [] ∨ a₀ = List.replicate (seq 0) 0 ++ [2] := by
      dsimp only [a₀]; split_ifs <;> simp
    have ha1_mem : a₁ = [] ∨ a₁ = List.replicate (seq 0) 0 ++ [2] := by
      dsimp only [a₁]; split_ifs <;> simp
    have hcan1_for : ∀ b₁, b₁ = [] ∨ b₁ = List.replicate (seq 0) 0 →
        IsCanonicalPrefixEEE (seq 0) a₁ (a₁ ++ substWord (gaussSubstEEE (seq 0)) v₁ ++ b₁) := by
      intro b₁ _; dsimp only [a₁]; split_ifs with hk0
      · rw [List.nil_append]
        exact isCanonicalPrefixEEE_nil_of_start_zero_or_two_append (seq 0) v₁ b₁ (hv_even hk0).2.2.2
      · exact isCanonicalPrefixEEE_max (seq 0) v₁ b₁
    by_cases hv_eq : v₀ = v₁
    · have hv_eq' : (seqWPairEEE (shiftSeq seq 1) (k + 1)).1 =
          (seqWPairEEE (shiftSeq seq 1) (k + 1)).2 := hv_eq
      by_cases hun : (rightExtensions (gaussLangSeq seq 1) v₀).ncard = 2 ∨ seq 0 = 0
      · have hun' : (rightExtensions (gaussLangSeq seq 1)
            (seqWPairEEE (shiftSeq seq 1) (k + 1)).1).ncard = 2 ∨ seq 0 = 0 := hun
        have hw_same : w₀ = w₁ := by
          rw [hw0_eq, hw1_eq, seqWPlusEEE_def, seqWMinusEEE_def, seqWPairEEE]
          dsimp only
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv_eq' h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hun' h)]
        let b : Word3 := if rightExtensions (gaussLangSeq seq 1) v₀ = {1, 2}
          then List.replicate (seq 0) 0 else []
        have hw0_form : w₀ = a₀ ++ substWord (gaussSubstEEE (seq 0)) v₀ ++ b := by
          rw [hw0_eq, seqWPlusEEE_def, seqWPairEEE]
          dsimp only
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv_eq' h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hun' h)]; rfl
        have hb_mem : b = [] ∨ b = List.replicate (seq 0) 0 := by dsimp only [b]; split_ifs <;> simp
        obtain ⟨hbis', hcan', hrc_eq, hm_eq, hleft0, hw'_uniq⟩ :=
          unique_ext_img_data seq hv0_bis (by omega) hv0_le_disj hun rfl rfl hw0_form
        have hmem0 : w₀ ∈ gaussLang seq := mem_of_isBispecial hbis'
        have hnz0 : (1 : Fin 3) ∈ w₀ ∨ (2 : Fin 3) ∈ w₀ := by
          rw [hw0_form]; exact nz_of_subst_nz hv0_nz
        have hante0 : anteMapEEE seq w₀ = v₀ := by
          refine anteMapEEE_eq_of seq hmem0 hnz0 hv0_mem ?_
            (hb_mem.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
            hcan' hw0_form
          rcases ha0_mem with h | h
          · change IsAnteLeftBoundaryEEE (seq 0) a₀; rw [h]; exact isAnteLeftBoundaryEEE_nil _
          · change IsAnteLeftBoundaryEEE (seq 0) a₀; rw [h]; exact isAnteLeftBoundaryEEE_max _
        have hage0 : bispecialAgeEEE seq w₀ = k + 2 := by
          rw [bispecialAgeEEE_anteMapEEE seq hnz0, hante0, hv0_age]
        have hm0_val : multiplicity (gaussLang seq) w₀ = 0 := by
          rw [hm_eq, gaussLangSeq_eq_gaussLang_shiftSeq]; exact hm_eq0 hv_eq
        have hrc0_cases : (rightExtensions (gaussLang seq) w₀).ncard = 2 ∨
            (rightExtensions (gaussLang seq) w₀).ncard = 3 := by
          rw [hrc_eq, gaussLangSeq_eq_gaussLang_shiftSeq]; exact hv0_rc
        have hst0 : k % 2 = 1 → ∃ t, w₀ = 0 :: t ∨ w₀ = 2 :: t := fun hodd ↦
          start_zero_or_two_of_a (seq 0) a₀ v₀ b w₀
            (by simp [a₀, hv0_odd_12 hodd, pair_02_ne_12.symm]) hw0_form
        obtain ⟨hp_even, hp_odd⟩ := parity_pair_concl hv0_even_02 hv0_odd_12 hleft0 hleft0.subset
          hst0 hst0
        rw [← hw_same]
        refine ⟨hmem0, hbis', hage0, hnz0, hnz0, hp_even, hp_odd,
          hmem0, ⟨2, by rw [hleft0]; split_ifs <;> simp⟩, hrc0_cases, hrc0_cases,
          fun h ↦ absurd rfl h, by omega, by omega, by omega, fun _ ↦ hm0_val, fun _ ↦ hage0,
          fun u hu hbu hagu horu ↦ ?_⟩
        obtain ⟨a, b', ha, hb', hcan_u, hu_eq, hv_u⟩ := cov_general_step hv_cov hu hbu hagu horu
        rw [hv_u.elim id (·.trans hv_eq.symm)] at hu_eq
        exact Or.inl (hw'_uniq u ⟨hbu, a, b', ha, hb', hu_eq ▸ hcan_u, hu_eq⟩)
      · have hun' : ¬ ((rightExtensions (gaussLangSeq seq 1)
            (seqWPairEEE (shiftSeq seq 1) (k + 1)).1).ncard = 2 ∨ seq 0 = 0) := hun
        push Not at hun; rcases hun with ⟨hrc_ne2, hk0_ne⟩
        have hrc3 : (rightExtensions (gaussLangSeq seq 1) v₀).ncard = 3 := by
          rcases hv0_rc with h | h <;> rw [← gaussLangSeq_eq_gaussLang_shiftSeq] at h
          exacts [absurd h hrc_ne2, h]
        have hk0_pos : 1 ≤ seq 0 := Nat.pos_of_ne_zero hk0_ne
        have hw0_form : w₀ = a₀ ++ substWord (gaussSubstEEE (seq 0)) v₀ := by
          rw [hw0_eq, seqWPlusEEE_def, seqWPairEEE]
          dsimp only
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv_eq' h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hun')]; rfl
        have hw1_form : w₁ =
            a₀ ++ substWord (gaussSubstEEE (seq 0)) v₀ ++ List.replicate (seq 0) 0 := by
          rw [hw1_eq, seqWMinusEEE_def, seqWPairEEE]
          dsimp only
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv_eq' h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hun')]; rfl
        have hnu := prop_eee_non_unique seq hv0_bis (by omega) hrc3
        dsimp only at hnu
        have hw1_form' : w₁ = w₀ ++ List.replicate (seq 0) 0 :=
          hw1_form.trans (congrArg (· ++ _) hw0_form.symm)
        rw [← hw0_form, ← hw1_form'] at hnu
        obtain ⟨hmem0, hmem1, hcan0, hcan1, hbis0, _, hm_cases, hr_eqs⟩ := hnu
        change IsCanonicalPrefixEEE (seq 0) a₀ w₀ at hcan0
        change IsCanonicalPrefixEEE (seq 0) a₀ w₁ at hcan1
        obtain ⟨hr0_eq, hr1_eq⟩ := hr_eqs hk0_pos
        have hrc0 : (rightExtensions (gaussLang seq) w₀).ncard = 2 := by
          rw [hr0_eq, Set.ncard_pair (by decide)]
        have hrc1 : (rightExtensions (gaussLang seq) w₁).ncard = 2 := by
          rw [hr1_eq, Set.ncard_pair (by decide)]
        have hnz0 : (1 : Fin 3) ∈ w₀ ∨ (2 : Fin 3) ∈ w₀ := by
          rw [hw0_form, ← List.append_nil (a₀ ++ _)]; exact nz_of_subst_nz hv0_nz
        have hnz1 : (1 : Fin 3) ∈ w₁ ∨ (2 : Fin 3) ∈ w₁ := by
          rw [hw1_form]; exact nz_of_subst_nz hv0_nz
        have hante0 : anteMapEEE seq w₀ = v₀ := anteMapEEE_eq_of seq hmem0 hnz0 hv0_mem
          (ha0_mem.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _))
          (isAnteRightBoundaryEEE_nil _) hcan0 (by simpa using hw0_form)
        have hage0 : bispecialAgeEEE seq w₀ = k + 2 := by
          rw [bispecialAgeEEE_anteMapEEE seq hnz0, hante0, hv0_age]
        have hage1 : (gaussLang seq).IsBispecial w₁ → bispecialAgeEEE seq w₁ = k + 2 := fun _ ↦ by
          have hante1 : anteMapEEE seq w₁ = v₀ := anteMapEEE_eq_of seq hmem1 hnz1 hv0_mem
            (ha0_mem.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _))
            (isAnteRightBoundaryEEE_k _) hcan1 hw1_form
          rw [bispecialAgeEEE_anteMapEEE seq hnz1, hante1, hv0_age]
        have hlist0 := prop_ext_img_list seq hv0_bis (by omega) hv0_le_disj
        have hleft0 := (hlist0.2.1 a₀ [] ha0_mem (Or.inl rfl)
          (by simpa [hw0_form] using hcan0) (by simpa [hw0_form] using hbis0)).2.1
        rw [List.append_nil, ← hw0_form] at hleft0
        have hleft1_sub := leftExtensions_w1_sub_of_non_unique seq hv0_le_disj hcan1 hw1_form hnz1
        have hne_w : w₀ ≠ w₁ := fun h ↦ by
          have hl := congrArg List.length h; simp [hw0_form, hw1_form] at hl; omega
        obtain ⟨y1, hy1⟩ := (gaussLang_isExtendable seq).1 w₁ hmem1
        have hst0 : k % 2 = 1 → ∃ t, w₀ = 0 :: t ∨ w₀ = 2 :: t := fun hodd ↦
          start_zero_or_two_of_a (seq 0) a₀ v₀ [] w₀
            (by simp [a₀, hv0_odd_12 hodd, pair_02_ne_12.symm]) (by simpa using hw0_form)
        have hst1 : k % 2 = 1 → ∃ t, w₁ = 0 :: t ∨ w₁ = 2 :: t := fun hodd ↦
          start_zero_or_two_of_a (seq 0) a₀ v₀ (List.replicate (seq 0) 0) w₁
            (by simp [a₀, hv0_odd_12 hodd, pair_02_ne_12.symm]) hw1_form
        obtain ⟨hp_even, hp_odd⟩ := parity_pair_concl hv0_even_02 hv0_odd_12 hleft0 hleft1_sub
          hst0 hst1
        refine ⟨hmem0, hbis0, hage0, hnz0, hnz1, hp_even, hp_odd,
          hmem1, ⟨y1, hy1⟩, Or.inl hrc0, Or.inl hrc1, fun _ ↦ ⟨hrc0, hrc1⟩, ?_, ?_, ?_,
          fun h ↦ absurd h hne_w, hage1, fun u hu hbu hagu horu ↦ ?_⟩
        · rcases hm_cases with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
        · rcases hm_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
        · rcases hm_cases with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
        · obtain ⟨a, b, ha, hb, hcan_u, hu_eq, hv_u⟩ := cov_general_step hv_cov hu hbu hagu horu
          have hu_eq' : u = a ++ substWord (gaussSubstEEE (seq 0)) v₀ ++ b := by
            rw [hu_eq, hv_u.elim id (·.trans hv_eq.symm)]
          obtain ⟨ha_eq, _, _, _, _, h3_pos⟩ :=
            hlist0.2.1 a b ha hb (hu_eq' ▸ hcan_u) (hu_eq' ▸ hbu)
          have hRUniv : rightExtensions (gaussLangSeq seq 1) v₀ = Set.univ :=
            set_fin3_ncard3_eq_univ _ hrc3
          rcases h3_pos hRUniv hk0_pos with rfl | rfl
          · exact Or.inl (by rw [hu_eq', ha_eq, hw0_form]; simp [a₀])
          · exact Or.inr (by rw [hu_eq', ha_eq, hw1_form])
    · obtain ⟨hrc_v0, hrc_v1⟩ := hv_ne_rc hv_eq
      rw [← gaussLangSeq_eq_gaussLang_shiftSeq] at hrc_v0 hrc_v1
      let b₀ : Word3 := if rightExtensions (gaussLangSeq seq 1) v₀ = {1, 2}
        then List.replicate (seq 0) 0 else []
      let b₁ : Word3 := if rightExtensions (gaussLangSeq seq 1) v₁ = {1, 2}
        then List.replicate (seq 0) 0 else []
      have hv_ne' : (seqWPairEEE (shiftSeq seq 1) (k + 1)).1 ≠
          (seqWPairEEE (shiftSeq seq 1) (k + 1)).2 := hv_eq
      have hw0_form : w₀ = a₀ ++ substWord (gaussSubstEEE (seq 0)) v₀ ++ b₀ := by
        rw [hw0_eq, seqWPlusEEE_def, seqWPairEEE]; simp only [hv_ne', ↓reduceIte]; rfl
      have hw1_form : w₁ = a₁ ++ substWord (gaussSubstEEE (seq 0)) v₁ ++ b₁ := by
        rw [hw1_eq, seqWMinusEEE_def, seqWPairEEE]; simp only [hv_ne', ↓reduceIte]; rfl
      have hb0_mem : b₀ = [] ∨ b₀ = List.replicate (seq 0) 0 := by
        dsimp only [b₀]; split_ifs <;> simp
      have hb1_mem : b₁ = [] ∨ b₁ = List.replicate (seq 0) 0 := by
        dsimp only [b₁]; split_ifs <;> simp
      obtain ⟨hbis', hcan', hrc0_eq, hm0_eq, hleft0, hw'_uniq⟩ :=
        unique_ext_img_data seq hv0_bis (by omega) hv0_le_disj (Or.inl hrc_v0) rfl rfl hw0_form
      have hmem0 : w₀ ∈ gaussLang seq := mem_of_isBispecial hbis'
      have hnz0 : (1 : Fin 3) ∈ w₀ ∨ (2 : Fin 3) ∈ w₀ := by
        rw [hw0_form]; exact nz_of_subst_nz hv0_nz
      have hnz1 : (1 : Fin 3) ∈ w₁ ∨ (2 : Fin 3) ∈ w₁ := by
        rw [hw1_form]; exact nz_of_subst_nz hv1_nz
      have hante0 : anteMapEEE seq w₀ = v₀ := by
        refine anteMapEEE_eq_of seq hmem0 hnz0 hv0_mem ?_
          (hb0_mem.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
          hcan' hw0_form
        rcases ha0_mem with h | h
        · change IsAnteLeftBoundaryEEE (seq 0) a₀; rw [h]; exact isAnteLeftBoundaryEEE_nil _
        · change IsAnteLeftBoundaryEEE (seq 0) a₀; rw [h]; exact isAnteLeftBoundaryEEE_max _
      have hage0 : bispecialAgeEEE seq w₀ = k + 2 := by
        rw [bispecialAgeEEE_anteMapEEE seq hnz0, hante0, hv0_age]
      have hrc0 : (rightExtensions (gaussLang seq) w₀).ncard = 2 := by rw [hrc0_eq, hrc_v0]
      have hcan1 := hcan1_for b₁ hb1_mem
      rw [← hw1_form] at hcan1
      have hst0 : k % 2 = 1 → ∃ t, w₀ = 0 :: t ∨ w₀ = 2 :: t := fun hodd ↦
        start_zero_or_two_of_a (seq 0) a₀ v₀ b₀ w₀
          (by simp [a₀, hv0_odd_12 hodd, pair_02_ne_12.symm]) hw0_form
      have hst1 : k % 2 = 1 → ∃ t, w₁ = 0 :: t ∨ w₁ = 2 :: t := fun hodd ↦
        start_zero_or_two_of_a (seq 0) a₁ v₁ b₁ w₁ (by simp [a₁, hodd]) hw1_form
      by_cases hv1_bis : (gaussLang (shiftSeq seq 1)).IsBispecial v₁
      · have hv1_bis' : (gaussLangSeq seq 1).IsBispecial v₁ := by
          rwa [gaussLangSeq_eq_gaussLang_shiftSeq]
        have hv1_age' : 1 ≤ bispecialAgeEEE (shiftSeq seq 1) v₁ := by rw [hv1_age hv1_bis]; omega
        obtain ⟨hv1_even_02, hv1_odd_12⟩ := parity_leftExt_of_sub seq k hv1_bis
          (fun h ↦ (hv_even h).2.2.1) (fun h ↦ (hv_odd h).2)
        have hv1_le_disj : leftExtensions (gaussLangSeq seq 1) v₁ = {0, 2} ∨
            leftExtensions (gaussLangSeq seq 1) v₁ = {1, 2} :=
          (Nat.mod_two_eq_zero_or_one k).imp hv1_even_02 hv1_odd_12
        have ha1_eq_ite : a₁ = (if leftExtensions (gaussLangSeq seq 1) v₁ = {0, 2} then []
            else List.replicate (seq 0) 0 ++ [2]) := by
          dsimp only [a₁]
          rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
          · simp [hk0, hv1_even_02 hk0]
          · simp [hk1, hv1_odd_12 hk1, pair_02_ne_12.symm]
        obtain ⟨hbis1, _, hrc1_eq, hm1_eq, hleft1, hw1'_uniq⟩ :=
          unique_ext_img_data seq hv1_bis' hv1_age' hv1_le_disj (Or.inl hrc_v1)
            ha1_eq_ite rfl hw1_form
        have hmem1 : w₁ ∈ gaussLang seq := mem_of_isBispecial hbis1
        have hrc1 : (rightExtensions (gaussLang seq) w₁).ncard = 2 := by rw [hrc1_eq, hrc_v1]
        have hante1 : anteMapEEE seq w₁ = v₁ := anteMapEEE_eq_of seq hmem1 hnz1 hv1_mem
          (ha1_mem.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _))
          (hb1_mem.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
          hcan1 hw1_form
        have hage1 : (gaussLang seq).IsBispecial w₁ → bispecialAgeEEE seq w₁ = k + 2 := fun _ ↦ by
          rw [bispecialAgeEEE_anteMapEEE seq hnz1, hante1, hv1_age hv1_bis]
        have hne_w : w₀ ≠ w₁ := fun h ↦ hv_eq (hante0.symm.trans (by rw [h, hante1]))
        have hleft1_sub : leftExtensions (gaussLang seq) w₁ ⊆
            if leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} then {1, 2} else {0, 2} := by
          rw [hleft1]
          rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
          · simp [hv0_even_02 hk0, hv1_even_02 hk0]
          · simp [hv0_odd_12 hk1, hv1_odd_12 hk1, pair_02_ne_12.symm]
        obtain ⟨hp_even, hp_odd⟩ := parity_pair_concl hv0_even_02 hv0_odd_12 hleft0 hleft1_sub
          hst0 hst1
        have hm0_eq' : multiplicity (gaussLang seq) w₀ =
            multiplicity (gaussLang (shiftSeq seq 1)) v₀ := by
          rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
        have hm1_eq' : multiplicity (gaussLang seq) w₁ =
            multiplicity (gaussLang (shiftSeq seq 1)) v₁ := by
          rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
        refine ⟨hmem0, hbis', hage0, hnz0, hnz1, hp_even, hp_odd,
          hmem1, ⟨2, by rw [hleft1]; split_ifs <;> simp⟩, Or.inl hrc0, Or.inl hrc1,
          fun _ ↦ ⟨hrc0, hrc1⟩, by omega, by omega, by omega, fun h ↦ absurd h hne_w, hage1,
          fun u hu hbu hagu horu ↦ ?_⟩
        obtain ⟨a, b, ha, hb, hcan_u, hu_eq, hv_u⟩ := cov_general_step hv_cov hu hbu hagu horu
        rcases hv_u with h | h
        · rw [h] at hu_eq; exact Or.inl (hw'_uniq u ⟨hbu, a, b, ha, hb, hu_eq ▸ hcan_u, hu_eq⟩)
        · rw [h] at hu_eq; exact Or.inr (hw1'_uniq u ⟨hbu, a, b, ha, hb, hu_eq ▸ hcan_u, hu_eq⟩)
      · obtain ⟨hmem1, hnot_bis1, hrc1, hmult1, hle_ne1, hleft1_even, hleft1_odd⟩ :=
          non_unique_w1_data seq hv_even hv_odd hv1_mem hrc_v1 hv1_bis hv1_nz hw1_form
        have hm0_val : multiplicity (gaussLang seq) w₀ = 0 := by
          have hv1_mem' : v₁ ∈ gaussLang (shiftSeq seq 1) := by
            rwa [← gaussLangSeq_eq_gaussLang_shiftSeq]
          have hm1_v : multiplicity (gaussLang (shiftSeq seq 1)) v₁ = 0 :=
            multiplicity_eq_zero_of_not_isBispecial (gaussLang_isExtendable _) hv1_mem' hv1_bis
          rw [hm0_eq, gaussLangSeq_eq_gaussLang_shiftSeq]; omega
        have hne_w : w₀ ≠ w₁ := fun h ↦ hnot_bis1 (h ▸ hbis')
        have hleft1_sub : leftExtensions (gaussLang seq) w₁ ⊆
            if leftExtensions (gaussLangSeq seq 1) v₀ = {0, 2} then {1, 2} else {0, 2} := by
          rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
          · simpa [hv0_even_02 hk0] using hleft1_even hk0
          · simpa [hv0_odd_12 hk1, pair_02_ne_12.symm] using hleft1_odd hk1
        obtain ⟨hp_even, hp_odd⟩ := parity_pair_concl hv0_even_02 hv0_odd_12 hleft0 hleft1_sub
          hst0 hst1
        refine ⟨hmem0, hbis', hage0, hnz0, hnz1, hp_even, hp_odd,
          hmem1, hle_ne1, Or.inl hrc0, Or.inl hrc1, fun _ ↦ ⟨hrc0, hrc1⟩,
          by omega, by omega, by omega, fun h ↦ absurd h hne_w, fun h ↦ absurd h hnot_bis1,
          fun u hu hbu hagu horu ↦ ?_⟩
        obtain ⟨a, b, ha, hb, hcan_u, hu_eq, hv_u⟩ := cov_general_step hv_cov hu hbu hagu horu
        rcases hv_u with h | h
        · rw [h] at hu_eq; exact Or.inl (hw'_uniq u ⟨hbu, a, b, ha, hb, hu_eq ▸ hcan_u, hu_eq⟩)
        · exfalso
          rw [h] at hu_eq
          have hnz_u : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v₁ ++ b ∨
              (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v₁ ++ b := by
            rw [← hu_eq]; exact nz_of_age_pos (by rw [hagu]; omega)
          obtain ⟨_, _, hvb1⟩ := cor_extension_descendent seq hv1_mem
            (ha.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _))
            (hb.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
            hnz_u (hu_eq ▸ hcan_u)
          have hvb1' := hvb1 (hu_eq ▸ hbu)
          rw [gaussLangSeq_eq_gaussLang_shiftSeq] at hvb1'
          exact hv1_bis hvb1'

theorem seqWPlusEEE_mem_gaussLang (seq : ℕ → ℕ) (m : ℕ) :
    seqWPlusEEE seq m ∈ gaussLang seq := by
  cases m with
  | zero => exact nil_mem_gaussLangSeq seq 0
  | succ k => exact (seqWPairEEE_ind k seq).1

theorem seqWPlusEEE_isBispecial (seq : ℕ → ℕ) (m : ℕ) :
    (gaussLang seq).IsBispecial (seqWPlusEEE seq m) := by
  cases m with
  | zero => exact nil_isBispecial_gaussLangSeq seq 0
  | succ k => exact (seqWPairEEE_ind k seq).2.1

theorem bispecialAgeEEE_seqWPlusEEE (seq : ℕ → ℕ) (m : ℕ) :
    bispecialAgeEEE seq (seqWPlusEEE seq m) = m := by
  cases m with
  | zero => exact (bispecialAgeEEE_eq_zero_iff seq []).2 ⟨0, rfl⟩
  | succ k => exact (seqWPairEEE_ind k seq).2.2.1

theorem seqWMinusEEE_mem_gaussLang (seq : ℕ → ℕ) (m : ℕ) :
    seqWMinusEEE seq m ∈ gaussLang seq := by
  cases m with
  | zero => exact (rep0_mem_gaussLangSeq_iff seq 0 (seq 0)).2 (Nat.le_succ _)
  | succ k => exact (seqWPairEEE_ind k seq).2.2.2.2.2.2.2.1

theorem seqWMinusEEE_isBispecial_of_ne (seq : ℕ → ℕ) {m : ℕ}
    (hm : multiplicity (gaussLang seq) (seqWMinusEEE seq m) ≠ 0) :
    (gaussLang seq).IsBispecial (seqWMinusEEE seq m) := by
  by_contra hnot
  exact hm (multiplicity_eq_zero_of_not_isBispecial (gaussLang_isExtendable seq)
    (seqWMinusEEE_mem_gaussLang seq m) hnot)

/-- Multiplicity pairing along `(w_m^+, w_m^-)` (`L1683`):
`0 ≤ m(w_m^+) = -m(w_m^-) ≤ 1` for all `m : ℕ`, and `w_m^+ = w_m^- → m(w_m^+) = 0`. -/
theorem multiplicity_seqWPlusEEE_eq_neg_seqWMinusEEE (seq : ℕ → ℕ) (m : ℕ) :
    0 ≤ multiplicity (gaussLang seq) (seqWPlusEEE seq m) ∧
    multiplicity (gaussLang seq) (seqWPlusEEE seq m) =
      -multiplicity (gaussLang seq) (seqWMinusEEE seq m) ∧
    multiplicity (gaussLang seq) (seqWPlusEEE seq m) ≤ 1 ∧
    (seqWPlusEEE seq m = seqWMinusEEE seq m →
      multiplicity (gaussLang seq) (seqWPlusEEE seq m) = 0) := by
  cases m with
  | zero =>
    simp only [seqWPlusEEE_zero, seqWMinusEEE_zero, multiplicity_nil_gaussLang]
    rcases Nat.eq_zero_or_pos (seq 0) with hk0 | hk0
    · simp only [hk0, lt_self_iff_false, false_and, ↓reduceIte, List.replicate_zero,
        multiplicity_nil_gaussLang, neg_zero, le_refl, zero_le_one, imp_self, and_self]
    · have hm1 := multiplicity_rep0_gaussLangSeq seq 0 (seq 0) hk0 le_rfl
      rw [← gaussLang_def] at hm1
      rw [hm1]
      by_cases hk1 : 0 < seq 1 <;> simp [hk0, hk1]; omega
  | succ k =>
    have h := (seqWPairEEE_ind k seq).2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Right-extension dichotomy for `m ≥ 1` (`L1692`): whenever `w_m^+ ≠ w_m^-`, both have
`|E⁺(w_m^±)| = 2`. -/
theorem rightExtensions_ncard_eq_two_of_seqWPlusEEE_ne (seq : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hne : seqWPlusEEE seq m ≠ seqWMinusEEE seq m) :
    (rightExtensions (gaussLang seq) (seqWPlusEEE seq m)).ncard = 2 ∧
    (rightExtensions (gaussLang seq) (seqWMinusEEE seq m)).ncard = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (seqWPairEEE_ind k seq).2.2.2.2.2.2.2.2.2.2.2.1 hne

/-- Witness for `L1691` refinement: for `seq := fun n ↦ if n = 0 then 1 else 0`, `w_1^+ = w_1^-`
yet `|E⁺(w_1^+)| = 2 ≠ 3`. -/
theorem counterexample_w_eq_ncard_two :
    let seq : ℕ → ℕ := fun n ↦ if n = 0 then 1 else 0
    seqWPlusEEE seq 1 = seqWMinusEEE seq 1 ∧
    (rightExtensions (gaussLang seq) (seqWPlusEEE seq 1)).ncard = 2 := by
  intro seq
  have h1 := biExtensions_rep0_2 seq 0
  rw [← gaussLang_def] at h1
  refine ⟨by simp [seq], ?_⟩
  rw [seqWPlusEEE_one]
  simpa [seq] using h1.2.2.2.1

/-- Coverage of all non-neutral bispecial words in `gaussLang seq` (`L1680`): every bispecial
word `w ∈ gaussLang seq` with `m(w) ≠ 0` (or `|E⁺(w)| = 3`) appears as `w_m^+` or `w_m^-` for
`m = bispecialAgeEEE seq w`. -/
theorem exists_eq_seqWPlusEEE_or_seqWMinusEEE (seq : ℕ → ℕ) {w : Word3}
    (hw : w ∈ gaussLang seq) (hbis : (gaussLang seq).IsBispecial w)
    (hor : multiplicity (gaussLang seq) w ≠ 0 ∨ (rightExtensions (gaussLang seq) w).ncard = 3) :
    w = seqWPlusEEE seq (bispecialAgeEEE seq w) ∨
      w = seqWMinusEEE seq (bispecialAgeEEE seq w) := by
  rcases Nat.eq_zero_or_pos (bispecialAgeEEE seq w) with h0 | hpos
  · rw [h0, seqWPlusEEE_zero, seqWMinusEEE_zero]
    obtain ⟨j, rfl⟩ := (bispecialAgeEEE_eq_zero_iff seq w).1 h0
    have hj_le : j ≤ seq 0 := rep0_isBispecial_le seq 0 j hbis
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact Or.inl rfl
    · rcases lt_or_eq_of_le hj_le with hlt | rfl
      · exfalso; obtain ⟨_, _, hr, hm⟩ := biExtensions_rep0_lt seq 0 j hj1 hlt
        rw [← gaussLang_def] at hr hm
        rcases hor with h | h
        · exact h hm
        · rw [hr, Set.ncard_pair (by decide)] at h; omega
      · exact Or.inr rfl
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos
    rw [hk]
    exact (seqWPairEEE_ind k seq).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w hw hbis hk hor


end Papers.arxiv_2410_02032
