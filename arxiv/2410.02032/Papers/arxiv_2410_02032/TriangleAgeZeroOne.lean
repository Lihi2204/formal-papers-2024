module

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.TriangleBasics
public import Papers.arxiv_2410_02032.TriangleExtensions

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
# Triangle Map `(e, e, e)`: Bispecial Age, Age-0, and Age-1 Factors

Formalization of Sections 6.5–6.7 of Garrity–Osterman (`arXiv:2410.02032`), under standard Lean
axioms: shifted coding languages, the antecedent map `anteMapEEE`, finiteness of bispecial age
(`prop:bispecialage`), age-0 bispecial extension tables (`prop:age0`), all 18 age-1 extension
diagrams (`prop:age one`), and classification of age-1 bispecial words (`prop:eeeageonefactors`).

## Main declarations

* `shiftSeq`, `gaussLangSeq_eq_gaussLang_shiftSeq`, `anteTripleEEE`, `anteMapEEE`,
  `compSubst_gaussSubstEEE`, `length_anteMapEEE_two_step_lt`, `iterAnteEEE`,
  `bispecialAge_exists`, `bispecialAgeEEE`: antecedent map `A` and bispecial age.
* `biExtensions_rep0_k`, `biExtensions_rep0_lt`, `isBispecial_rep0_iff`,
  `multiplicity_rep0_gaussLangSeq`: age-0 bispecial words `0^j` (`1 ≤ j ≤ k₀`).
* `biExtensions_rep1_lt`, `biExtensions_rep1_k1`, `biExtensions_rep0_2`,
  `biExtensions_rep0_2_rep1`, `biExtensions_rep0_2_rep0`, `eee_age_one_factors`: all 18 age-1
  extension diagrams, multiplicities, and age-1 bispecial factor classification.

## Source correspondence

* Section 6.5: Antecedent map `A`, Proposition `\ref{bispecialage}`, and bispecial age.
* Section 6.6 (`\ref{sec:eee-age-0}`): Proposition `\ref{age0}`.
* Section 6.7 (`\ref{sec:eee-age-1}`): Propositions `\ref{eeeageonefactors}` and `\ref{age one}`.
-/

public section

namespace Papers.arxiv_2410_02032

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

private lemma only_zero_eq_rep {l : Word3} (h : ∀ y ∈ l, y = 0) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons y _ ih =>
    obtain rfl : y = 0 := h y List.mem_cons_self
    rw [List.length_cons, List.replicate_succ, ← ih fun z hz ↦ h z (.tail _ hz)]

private lemma not_nz_iff_eq_rep0 {w : Word3} :
    ¬ ((1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) ↔ ∃ j : ℕ, w = List.replicate j 0 := by
  refine ⟨fun h ↦ ⟨w.length, only_zero_eq_rep fun y hy ↦ ?_⟩, ?_⟩
  · rcases fin3_cases y with rfl | rfl | rfl
    · rfl
    · exact absurd (Or.inl hy) h
    · exact absurd (Or.inr hy) h
  · rintro ⟨j, rfl⟩ (h | h) <;> exact absurd (List.mem_replicate.1 h).2 (by decide)

/-! ### 1. Language Shift, Antecedent Map `A`, and Bispecial Age (Section 6.5) -/

/-- Shifted Gauss coding sequence `r ↦ seq (m + r)`. -/
def shiftSeq (seq : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun r ↦ seq (m + r)
theorem shiftSeq_def (seq : ℕ → ℕ) (m : ℕ) : shiftSeq seq m = fun r ↦ seq (m + r) := by rfl
@[simp, grind =] theorem shiftSeq_apply (seq : ℕ → ℕ) (m r : ℕ) :
    shiftSeq seq m r = seq (m + r) := by rfl
@[simp] theorem shiftSeq_zero (seq : ℕ → ℕ) : shiftSeq seq 0 = seq := by funext r; simp
theorem shiftSeq_add (seq : ℕ → ℕ) (m n : ℕ) :
    shiftSeq (shiftSeq seq m) n = shiftSeq seq (m + n) := by funext r; simp [Nat.add_assoc]

theorem gaussLangSeq_shiftSeq (seq : ℕ → ℕ) (m n : ℕ) :
    gaussLangSeq (shiftSeq seq m) n = gaussLangSeq seq (m + n) := by
  rw [gaussLangSeq_def, gaussLangSeq_def]; congr 1; funext r; simp [Nat.add_assoc]

theorem gaussLangSeq_eq_gaussLang_shiftSeq (seq : ℕ → ℕ) (m : ℕ) :
    gaussLangSeq seq m = gaussLang (shiftSeq seq m) := by
  rw [gaussLang_def, gaussLangSeq_shiftSeq, Nat.add_zero]

/-- Canonical antecedent triple `(v, a, b)` for `w ∈ gaussLang seq` containing `1` or `2`. -/
noncomputable def anteTripleEEE (seq : ℕ → ℕ) (w : Word3) : Word3 × Word3 × Word3 :=
  @dite _ (w ∈ gaussLang seq ∧ ((1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_ante_gaussLang seq h.1 h.2)) (fun _ ↦ ([], [], []))

theorem anteTripleEEE_def (seq : ℕ → ℕ) (w : Word3) : anteTripleEEE seq w =
    @dite _ (w ∈ gaussLang seq ∧ ((1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w)) (Classical.propDecidable _)
      (fun h ↦ Classical.choose (existsUnique_ante_gaussLang seq h.1 h.2))
      (fun _ ↦ ([], [], [])) := by rfl

/-- The antecedent map `A(w)` returning the antecedent word `v` of `w`. -/
noncomputable def anteMapEEE (seq : ℕ → ℕ) (w : Word3) : Word3 := (anteTripleEEE seq w).1
theorem anteMapEEE_def (seq : ℕ → ℕ) (w : Word3) :
    anteMapEEE seq w = (anteTripleEEE seq w).1 := by rfl

theorem anteTripleEEE_spec (seq : ℕ → ℕ) {w : Word3} (hw : w ∈ gaussLang seq)
    (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) :
    let t := anteTripleEEE seq w
    t.1 ∈ gaussLangSeq seq 1 ∧ IsAnteLeftBoundaryEEE (seq 0) t.2.1 ∧
      IsAnteRightBoundaryEEE (seq 0) t.2.2 ∧ IsCanonicalPrefixEEE (seq 0) t.2.1 w ∧
      w = t.2.1 ++ substWord (gaussSubstEEE (seq 0)) t.1 ++ t.2.2 := by
  rw [anteTripleEEE_def, dite_eq_left_of_eq_true (eq_true ⟨hw, hnz⟩)]
  exact (Classical.choose_spec (existsUnique_ante_gaussLang seq hw hnz)).1

theorem anteTripleEEE_eq_of (seq : ℕ → ℕ) {w v a b : Word3} (hw : w ∈ gaussLang seq)
    (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) (hv : v ∈ gaussLangSeq seq 1)
    (ha : IsAnteLeftBoundaryEEE (seq 0) a) (hb : IsAnteRightBoundaryEEE (seq 0) b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a w)
    (hweq : w = a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) :
    anteTripleEEE seq w = (v, a, b) := by
  rw [anteTripleEEE_def, dite_eq_left_of_eq_true (eq_true ⟨hw, hnz⟩)]
  exact ((Classical.choose_spec (existsUnique_ante_gaussLang seq hw hnz)).2
    (v, a, b) ⟨hv, ha, hb, hcan, hweq⟩).symm

theorem anteMapEEE_eq_of (seq : ℕ → ℕ) {w v a b : Word3} (hw : w ∈ gaussLang seq)
    (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) (hv : v ∈ gaussLangSeq seq 1)
    (ha : IsAnteLeftBoundaryEEE (seq 0) a) (hb : IsAnteRightBoundaryEEE (seq 0) b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a w)
    (hweq : w = a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) : anteMapEEE seq w = v :=
  congrArg Prod.fst (anteTripleEEE_eq_of seq hw hnz hv ha hb hcan hweq)

private lemma anteMapEEE_isBispecial (seq : ℕ → ℕ) {w : Word3} (hw : w ∈ gaussLang seq)
    (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) (hbis : (gaussLang seq).IsBispecial w) :
    anteMapEEE seq w ∈ gaussLang (shiftSeq seq 1) ∧
      (gaussLang (shiftSeq seq 1)).IsBispecial (anteMapEEE seq w) := by
  obtain ⟨hv, ha, hb, hcan, hweq⟩ := anteTripleEEE_spec seq hw hnz
  have hdes :=
    (cor_extension_descendent seq hv ha hb (hweq ▸ hnz) (hweq ▸ hcan)).2.2 (hweq ▸ hbis)
  rw [gaussLangSeq_eq_gaussLang_shiftSeq, ← anteMapEEE_def] at hv hdes
  exact ⟨hv, hdes⟩

private lemma substWord_rep0_gaussSubstEEE (k m : ℕ) :
    substWord (gaussSubstEEE k) (List.replicate m 0) = List.replicate m 1 := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [List.replicate_succ, substWord_cons, gaussSubstEEE_zero, ih]; rfl

/-- Two-step Gauss substitution formula `G_{k₀} ∘ G_{k₁}` on `Fin 3`. -/
theorem compSubst_gaussSubstEEE (k₀ k₁ : ℕ) (a : Fin 3) :
    compSubst (gaussSubstEEE k₀) (gaussSubstEEE k₁) a = match a with
      | 0 => List.replicate k₀ 0 ++ [2]
      | 1 => List.replicate k₁ 1 ++ List.replicate (k₀ + 1) 0 ++ [2]
      | 2 => List.replicate (k₁ + 1) 1 ++ List.replicate (k₀ + 1) 0 ++ [2] := by
  rcases fin3_cases a with rfl | rfl | rfl <;> dsimp only
  · simp [compSubst_apply]
  · rw [compSubst_apply, gaussSubstEEE_one, substWord_append, substWord_rep0_gaussSubstEEE,
      substWord_singleton, gaussSubstEEE_two, ← List.append_assoc]
  · rw [compSubst_apply, gaussSubstEEE_two, substWord_append, substWord_rep0_gaussSubstEEE,
      substWord_singleton, gaussSubstEEE_two, ← List.append_assoc]

/-- Two antecedent steps strictly decrease length whenever `w₂` still contains `1` or `2`. -/
theorem length_anteMapEEE_two_step_lt (seq : ℕ → ℕ) {w₀ : Word3}
    (hw₀ : w₀ ∈ gaussLang seq) (hnz₀ : (1 : Fin 3) ∈ w₀ ∨ (2 : Fin 3) ∈ w₀)
    (hnz₁ : (1 : Fin 3) ∈ anteMapEEE seq w₀ ∨ (2 : Fin 3) ∈ anteMapEEE seq w₀)
    (hnz₂ : (1 : Fin 3) ∈ anteMapEEE (shiftSeq seq 1) (anteMapEEE seq w₀) ∨
      (2 : Fin 3) ∈ anteMapEEE (shiftSeq seq 1) (anteMapEEE seq w₀)) :
    (anteMapEEE (shiftSeq seq 1) (anteMapEEE seq w₀)).length < w₀.length := by
  set w₁ := anteMapEEE seq w₀; set w₂ := anteMapEEE (shiftSeq seq 1) w₁
  set g := compSubst (gaussSubstEEE (seq 0)) (gaussSubstEEE (seq 1))
  obtain ⟨hv₁, _, _, _, hw₀_eq⟩ := anteTripleEEE_spec seq hw₀ hnz₀
  rw [gaussLangSeq_eq_gaussLang_shiftSeq, ← anteMapEEE_def] at hv₁
  obtain ⟨_, _, _, _, hw₁_eq⟩ := anteTripleEEE_spec (shiftSeq seq 1) hv₁ hnz₁
  rw [← anteMapEEE_def] at hw₀_eq hw₁_eq
  have hw₀_len : (substWord g w₂).length ≤ w₀.length := by
    conv_rhs => rw [hw₀_eq, hw₁_eq]
    rw [substWord_append, substWord_append, substWord_compSubst]
    simp only [List.length_append, shiftSeq_apply, Nat.add_zero, w₁, w₂]; omega
  have hlen_le : ∀ v : Word3, v.length ≤ (substWord g v).length := by
    intro v; induction v with
    | nil => simp
    | cons a _ ih =>
      have ha : 1 ≤ (g a).length := by
        dsimp only [g]; rw [compSubst_gaussSubstEEE]; fin_cases a <;> simp <;> omega
      rw [List.length_cons, substWord_cons, List.length_append]; omega
  have hlt_of : ∀ c ∈ w₂, c = 1 ∨ c = 2 → w₂.length < (substWord g w₂).length := by
    intro c hc h12; obtain ⟨u, t, hut⟩ := List.append_of_mem hc
    have hc2 : 2 ≤ (g c).length := by
      rcases h12 with rfl | rfl <;> dsimp only [g] <;>
        rw [compSubst_gaussSubstEEE] <;> simp <;> omega
    have hu := hlen_le u; have ht := hlen_le t
    rw [hut, substWord_append, substWord_cons]
    simp only [List.length_append, List.length_cons] at *; omega
  exact hnz₂.elim (fun h ↦ (hlt_of 1 h (.inl rfl)).trans_le hw₀_len)
    (fun h ↦ (hlt_of 2 h (.inr rfl)).trans_le hw₀_len)

/-- Iterated antecedent sequence `m ↦ A^m(w)` with shifted coding sequence. -/
noncomputable def iterAnteEEE (seq : ℕ → ℕ) (w : Word3) : ℕ → Word3
  | 0 => w
  | m + 1 => anteMapEEE (shiftSeq seq m) (iterAnteEEE seq w m)

theorem iterAnteEEE_def (seq : ℕ → ℕ) (w : Word3) (m : ℕ) :
    iterAnteEEE seq w m = match m with
      | 0 => w
      | r + 1 => anteMapEEE (shiftSeq seq r) (iterAnteEEE seq w r) := by cases m <;> rfl
@[simp, grind =] theorem iterAnteEEE_zero (seq : ℕ → ℕ) (w : Word3) :
    iterAnteEEE seq w 0 = w := by rfl
@[simp, grind =] theorem iterAnteEEE_succ (seq : ℕ → ℕ) (w : Word3) (m : ℕ) :
    iterAnteEEE seq w (m + 1) = anteMapEEE (shiftSeq seq m) (iterAnteEEE seq w m) := by rfl

private lemma iterAnteEEE_shift_one (seq : ℕ → ℕ) (w : Word3) (m : ℕ) :
    iterAnteEEE (shiftSeq seq 1) (anteMapEEE seq w) m = iterAnteEEE seq w (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterAnteEEE_succ, ih, shiftSeq_add, show 1 + m = m + 1 by omega, ← iterAnteEEE_succ]

private lemma rep0_infix_gaussSubstEEE_le {k j : ℕ} {v : Word3}
    (h : List.replicate j 0 <:+: substWord (gaussSubstEEE k) v) : j ≤ k + 1 := by
  obtain ⟨p, q, hpq⟩ := h
  induction v generalizing p with
  | nil => simp only [substWord_nil] at hpq; have := congrArg List.length hpq; simp at this; omega
  | cons c v ih =>
    rw [substWord_cons] at hpq; set e := gaussSubstEEE k c
    by_cases hp : p.length < e.length
    · have hle_c : e.length ≤ k + 2 := by
        dsimp only [e]; rcases fin3_cases c with rfl | rfl | rfl <;> simp
      have hpos : 0 < e.length := List.length_pos_iff.mpr (gaussSubstEEE_nonErasing k c)
      by_contra! hgt
      have hget : (p ++ (List.replicate j 0 ++ q))[e.length - 1]'(by
          rw [← List.append_assoc, hpq, List.length_append]; omega) =
          e[e.length - 1]'(Nat.sub_lt hpos zero_lt_one) := by
        simpa [← List.append_assoc, hpq] using List.getElem_append_left
          (bs := substWord (gaussSubstEEE k) v) (Nat.sub_lt hpos zero_lt_one)
          (h' := by rw [List.length_append]; omega)
      rw [List.getElem_append_right (by omega),
        List.getElem_append_left (by rw [List.length_replicate]; omega),
        List.getElem_replicate] at hget
      dsimp only [e] at hget
      rcases fin3_cases c with rfl | rfl | rfl
      · simp at hget
      · simp only [gaussSubstEEE_one, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil, Nat.add_sub_cancel] at hget
        rw [List.getElem_append_right (by simp)] at hget; simp at hget
      · simp only [gaussSubstEEE_two, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil, Nat.add_sub_cancel] at hget
        rw [List.getElem_append_right (by simp)] at hget; simp at hget
    · have htake := congrArg (List.take e.length) hpq
      rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_append_of_le_length le_rfl, List.take_length] at htake
      have hs : p = e ++ p.drop e.length := by
        conv_lhs => rw [← List.take_append_drop e.length p, htake]
      rw [hs, List.append_assoc, List.append_assoc, ← List.append_assoc (p.drop _)] at hpq
      exact ih _ (List.append_cancel_left hpq)

/-- `0^j ∈ gaussLangSeq seq n` if and only if `j ≤ seq n + 1`. -/
theorem rep0_mem_gaussLangSeq_iff (seq : ℕ → ℕ) (n j : ℕ) :
    List.replicate j 0 ∈ gaussLangSeq seq n ↔ j ≤ seq n + 1 := by
  constructor
  · intro hj; rw [mem_gaussLangSeq_iff_factor_subst] at hj
    obtain ⟨v, _, hv⟩ := hj; exact rep0_infix_gaussSubstEEE_le hv
  · intro hle
    have h2 : substWord (gaussSubstEEE (seq n)) [2] ∈ gaussLangSeq seq n :=
      gaussLangSeq_succ_subst (letter_mem_gaussLangSeq seq (n + 1) 2)
    rw [substWord_singleton, gaussSubstEEE_two] at h2
    refine (gaussLangSeq seq n).isFactor_mem ⟨[], List.replicate (seq n + 1 - j) 0 ++ [2], ?_⟩ h2
    rw [List.nil_append, ← List.append_assoc, ← List.replicate_add,
      show j + (seq n + 1 - j) = seq n + 1 by omega]

/-- Any bispecial word `0^j` in `gaussLangSeq seq n` satisfies `j ≤ seq n`. -/
theorem rep0_isBispecial_le (seq : ℕ → ℕ) (n j : ℕ)
    (hbis : (gaussLangSeq seq n).IsBispecial (List.replicate j 0)) : j ≤ seq n := by
  by_contra! hgt
  rcases (by omega : j = seq n + 1 ∨ seq n + 2 ≤ j) with rfl | hge
  · have hsub : rightExtensions (gaussLangSeq seq n) (List.replicate (seq n + 1) 0) ⊆ {2} := by
      intro b hb; rw [mem_rightExtensions_iff] at hb
      rcases fin3_cases b with rfl | rfl | rfl
      · rw [← List.replicate_succ', rep0_mem_gaussLangSeq_iff] at hb; omega
      · exfalso; apply not_mem_01_gaussLangSeq seq n
        refine (gaussLangSeq seq n).isSuffix_mem ⟨List.replicate (seq n) 0, ?_⟩ hb
        rw [List.replicate_succ', List.append_assoc]; rfl
      · rfl
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
    have hrs := hbis.2; rw [Language.isRightSpecial_iff] at hrs; omega
  · have hsub : rightExtensions (gaussLangSeq seq n) (List.replicate j 0) = ∅ := by
      ext b; simp only [mem_rightExtensions_iff, Set.mem_empty_iff_false, iff_false]
      intro hb; have hm := (gaussLangSeq seq n).append_right_mem hb
      rw [rep0_mem_gaussLangSeq_iff] at hm; omega
    have hrs := hbis.2; rw [Language.isRightSpecial_iff, hsub, Set.ncard_empty] at hrs; omega

private lemma iterAnteEEE_mem_isBispecial {seq : ℕ → ℕ} {w : Word3} {m : ℕ}
    (hw : w ∈ gaussLang seq) (hbis : (gaussLang seq).IsBispecial w)
    (hnz : ∀ r < m, (1 : Fin 3) ∈ iterAnteEEE seq w r ∨ (2 : Fin 3) ∈ iterAnteEEE seq w r) :
    ∀ r ≤ m, iterAnteEEE seq w r ∈ gaussLangSeq seq r ∧
      (gaussLangSeq seq r).IsBispecial (iterAnteEEE seq w r) := by
  intro r hr; induction r with
  | zero => rw [← gaussLang_def]; exact ⟨hw, hbis⟩
  | succ r ih =>
    obtain ⟨hmem, hbis_r⟩ := ih (Nat.le_of_succ_le hr)
    rw [gaussLangSeq_eq_gaussLang_shiftSeq] at hmem hbis_r
    have hstep := anteMapEEE_isBispecial (shiftSeq seq r) hmem (hnz r hr) hbis_r
    rwa [shiftSeq_add, ← gaussLangSeq_eq_gaussLang_shiftSeq, ← iterAnteEEE_succ] at hstep

private lemma iterAnteEEE_rep0_ind : ∀ n (seq : ℕ → ℕ) (w : Word3), w.length ≤ n →
    ∃ m j, iterAnteEEE seq w m = List.replicate j 0 ∧
      ∀ r < m, (1 : Fin 3) ∈ iterAnteEEE seq w r ∨ (2 : Fin 3) ∈ iterAnteEEE seq w r := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro seq w hlen
    by_cases hnz₀ : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w
    · by_cases hw₀ : w ∈ gaussLang seq
      · set w₁ := anteMapEEE seq w
        by_cases hnz₁ : (1 : Fin 3) ∈ w₁ ∨ (2 : Fin 3) ∈ w₁
        · set w₂ := anteMapEEE (shiftSeq seq 1) w₁
          by_cases hnz₂ : (1 : Fin 3) ∈ w₂ ∨ (2 : Fin 3) ∈ w₂
          · have hlt := length_anteMapEEE_two_step_lt seq hw₀ hnz₀ hnz₁ hnz₂
            obtain ⟨m', j, hrep, hnz_lt⟩ :=
              ih w₂.length (by dsimp only [w₁, w₂]; omega) (shiftSeq seq 2) w₂ le_rfl
            refine ⟨m' + 2, j, ?_, fun r hr ↦ ?_⟩
            · rw [← iterAnteEEE_shift_one, ← iterAnteEEE_shift_one, shiftSeq_add]; exact hrep
            · rcases r with _ | _ | r'
              · exact hnz₀
              · rw [iterAnteEEE_succ, iterAnteEEE_zero, shiftSeq_zero]; exact hnz₁
              · rw [← iterAnteEEE_shift_one, ← iterAnteEEE_shift_one, shiftSeq_add]
                exact hnz_lt r' (by omega)
          · obtain ⟨j, hj⟩ := not_nz_iff_eq_rep0.1 hnz₂
            refine ⟨2, j, by simpa [iterAnteEEE_succ, iterAnteEEE_zero, w₁, w₂] using hj,
              fun r hr ↦ ?_⟩
            rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
            · exact hnz₀
            · rw [iterAnteEEE_succ, iterAnteEEE_zero, shiftSeq_zero]; exact hnz₁
        · obtain ⟨j, hj⟩ := not_nz_iff_eq_rep0.1 hnz₁
          exact ⟨1, j, by simpa [iterAnteEEE_succ, iterAnteEEE_zero, w₁] using hj,
            fun r hr ↦ by cases r with | zero => exact hnz₀ | succ _ => omega⟩
      · refine ⟨1, 0, ?_, fun r hr ↦ by cases r with | zero => exact hnz₀ | succ _ => omega⟩
        rw [iterAnteEEE_succ, iterAnteEEE_zero, shiftSeq_zero, anteMapEEE_def, anteTripleEEE_def,
          dite_eq_right_of_eq_false (eq_false fun hc ↦ hw₀ hc.1)]; rfl
    · obtain ⟨j, hj⟩ := not_nz_iff_eq_rep0.1 hnz₀
      exact ⟨0, j, hj, fun _ hr ↦ by omega⟩

/-- Every bispecial word in `gaussLang seq` reaches `0^j` (`j ≤ seq m`) after finitely many
antecedent steps (`prop:bispecialage`). -/
theorem bispecialAge_exists (seq : ℕ → ℕ) {w : Word3} (hw : w ∈ gaussLang seq)
    (hbis : (gaussLang seq).IsBispecial w) :
    ∃ m j, iterAnteEEE seq w m = List.replicate j 0 ∧ j ≤ seq m ∧
      (∀ r < m, (1 : Fin 3) ∈ iterAnteEEE seq w r ∨ (2 : Fin 3) ∈ iterAnteEEE seq w r) ∧
      (∀ r ≤ m, (gaussLangSeq seq r).IsBispecial (iterAnteEEE seq w r)) := by
  obtain ⟨m, j, hrep, hnz⟩ := iterAnteEEE_rep0_ind w.length seq w le_rfl
  have hmem := iterAnteEEE_mem_isBispecial hw hbis hnz
  exact ⟨m, j, hrep, rep0_isBispecial_le seq m j (hrep ▸ (hmem m le_rfl).2),
    hnz, fun r hr ↦ (hmem r hr).2⟩

/-- Iterated `anteMapEEE` always reaches a `0`-only word in finitely many steps. -/
theorem iterAnteEEE_eventually_rep0 (seq : ℕ → ℕ) (w : Word3) :
    ∃ m j, iterAnteEEE seq w m = List.replicate j 0 := by
  obtain ⟨m, j, hrep, _⟩ := iterAnteEEE_rep0_ind w.length seq w le_rfl; exact ⟨m, j, hrep⟩

/-- The bispecial age `m` of a word `w` with respect to `seq`. -/
noncomputable def bispecialAgeEEE (seq : ℕ → ℕ) (w : Word3) : ℕ :=
  @Nat.find (fun m ↦ ∃ j, iterAnteEEE seq w m = List.replicate j 0)
    (fun _ ↦ Classical.propDecidable _) (iterAnteEEE_eventually_rep0 seq w)

theorem bispecialAgeEEE_def (seq : ℕ → ℕ) (w : Word3) : bispecialAgeEEE seq w =
    @Nat.find (fun m ↦ ∃ j, iterAnteEEE seq w m = List.replicate j 0)
      (fun _ ↦ Classical.propDecidable _) (iterAnteEEE_eventually_rep0 seq w) := by rfl

theorem bispecialAgeEEE_spec (seq : ℕ → ℕ) {w : Word3} (hw : w ∈ gaussLang seq)
    (hbis : (gaussLang seq).IsBispecial w) :
    let m := bispecialAgeEEE seq w
    (∃ j ≤ seq m, iterAnteEEE seq w m = List.replicate j 0) ∧
      (∀ r < m, (1 : Fin 3) ∈ iterAnteEEE seq w r ∨ (2 : Fin 3) ∈ iterAnteEEE seq w r) ∧
      (∀ r ≤ m, (gaussLangSeq seq r).IsBispecial (iterAnteEEE seq w r)) := by
  obtain ⟨m₀, j, hrep, hj, hnz_lt, hbis_le⟩ := bispecialAge_exists seq hw hbis
  have hle : bispecialAgeEEE seq w ≤ m₀ :=
    @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) (iterAnteEEE_eventually_rep0 seq w)
      m₀ ⟨j, hrep⟩
  have hge : m₀ ≤ bispecialAgeEEE seq w := by
    by_contra! hlt
    obtain ⟨j', hj'⟩ :=
      @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (iterAnteEEE_eventually_rep0 seq w)
    exact (not_nz_iff_eq_rep0.2 ⟨j', hj'⟩) (hnz_lt _ hlt)
  have hm : bispecialAgeEEE seq w = m₀ := le_antisymm hle hge
  exact ⟨⟨j, hm ▸ hj, hm ▸ hrep⟩, fun r hr ↦ hnz_lt r (hm ▸ hr), fun r hr ↦ hbis_le r (hm ▸ hr)⟩

theorem bispecialAgeEEE_eq_zero_iff (seq : ℕ → ℕ) (w : Word3) :
    bispecialAgeEEE seq w = 0 ↔ ∃ j : ℕ, w = List.replicate j 0 := by
  rw [bispecialAgeEEE_def]; constructor
  · intro h0
    have hsp := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _)
      (iterAnteEEE_eventually_rep0 seq w)
    rwa [h0, iterAnteEEE_zero] at hsp
  · intro hw
    exact Nat.le_zero.1 (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _)
      (iterAnteEEE_eventually_rep0 seq w) 0 hw)

theorem bispecialAgeEEE_anteMapEEE (seq : ℕ → ℕ) {w : Word3}
    (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) :
    bispecialAgeEEE seq w = bispecialAgeEEE (shiftSeq seq 1) (anteMapEEE seq w) + 1 := by
  have hne0 : bispecialAgeEEE seq w ≠ 0 := fun h0 ↦
    not_nz_iff_eq_rep0.2 ((bispecialAgeEEE_eq_zero_iff seq w).1 h0) hnz
  set m := bispecialAgeEEE seq w - 1; have hm_eq : bispecialAgeEEE seq w = m + 1 := by omega
  have hsp : ∃ j, iterAnteEEE (shiftSeq seq 1) (anteMapEEE seq w) m = List.replicate j 0 := by
    rw [iterAnteEEE_shift_one, ← hm_eq]
    exact @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _)
      (iterAnteEEE_eventually_rep0 seq w)
  have hle : bispecialAgeEEE (shiftSeq seq 1) (anteMapEEE seq w) ≤ m :=
    @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _)
      (iterAnteEEE_eventually_rep0 (shiftSeq seq 1) (anteMapEEE seq w)) m hsp
  have hge : m ≤ bispecialAgeEEE (shiftSeq seq 1) (anteMapEEE seq w) := by
    by_contra! hlt
    obtain ⟨j, hj⟩ := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _)
      (iterAnteEEE_eventually_rep0 (shiftSeq seq 1) (anteMapEEE seq w))
    rw [iterAnteEEE_shift_one] at hj
    have hle' : bispecialAgeEEE seq w ≤
        bispecialAgeEEE (shiftSeq seq 1) (anteMapEEE seq w) + 1 :=
      @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _)
        (iterAnteEEE_eventually_rep0 seq w) _ ⟨j, hj⟩
    omega
  rw [hm_eq, le_antisymm hle hge]

/-! ### 2. Age-0 Bispecial Words (Section 6.6) -/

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

private lemma finset_ext_summary {seq : ℕ → ℕ} {n : ℕ} {w : Word3}
    (T : Finset (Fin 3 × Fin 3)) (L R : Finset (Fin 3)) (m : ℤ)
    (hbi : biExtensions (gaussLangSeq seq n) w = (T : Set (Fin 3 × Fin 3)))
    (hL : T.image Prod.fst = L) (hR : T.image Prod.snd = R)
    (hm : (T.card : ℤ) - (L.card : ℤ) - (R.card : ℤ) + 1 = m) :
    leftExtensions (gaussLangSeq seq n) w = (L : Set (Fin 3)) ∧
    rightExtensions (gaussLangSeq seq n) w = (R : Set (Fin 3)) ∧
    multiplicity (gaussLangSeq seq n) w = m := by
  obtain ⟨hl, hr, hmult⟩ := extSet_finset_summary T hbi
  exact ⟨hl.trans (by rw [hL]), hr.trans (by rw [hR]), by rw [hmult, hL, hR, hm]⟩

private lemma finset_fin3_eq_univ {S : Finset (Fin 3)} (h : S = {0, 1, 2}) :
    (S : Set (Fin 3)) = Set.univ := by subst h; ext x; fin_cases x <;> simp

private lemma biExtensions_eq_finset {L : Language (Fin 3)} {w : Word3}
    {T : Finset (Fin 3 × Fin 3)}
    (h : ∀ a b : Fin 3, (a, b) ∈ biExtensions L w ↔ (a, b) ∈ T) :
    biExtensions L w = (T : Set (Fin 3 × Fin 3)) := by
  ext ⟨a, b⟩; exact (h a b).trans Finset.mem_coe.symm

private lemma biExtensions_rep0_suf01 {seq : ℕ → ℕ} {n j : ℕ} (hj : 1 ≤ j) (a : Fin 3) :
    (a, (1 : Fin 3)) ∉ biExtensions (gaussLangSeq seq n) (List.replicate j 0) := by
  rw [mem_biExtensions_iff]; intro hmem; apply not_mem_01_gaussLangSeq seq n
  refine (gaussLangSeq seq n).isSuffix_mem ⟨[a] ++ List.replicate (j - 1) 0, ?_⟩ hmem
  rw [List.append_assoc, List.append_assoc]; congr 1
  rw [show [0, (1 : Fin 3)] = [0] ++ [1] by rfl, ← List.append_assoc,
    ← List.replicate_succ', show j - 1 + 1 = j by omega]

private lemma mem_02_biExtensions_rep0 {seq : ℕ → ℕ} {n j : ℕ} (hj : j ≤ seq n) :
    ((0 : Fin 3), (2 : Fin 3)) ∈ biExtensions (gaussLangSeq seq n) (List.replicate j 0) := by
  rw [mem_biExtensions_iff]; dsimp only
  have hsub := gaussLangSeq_succ_subst (letter_mem_gaussLangSeq seq (n + 1) 2)
  rw [substWord_singleton, gaussSubstEEE_two] at hsub
  refine (gaussLangSeq seq n).isSuffix_mem ⟨List.replicate (seq n - j) 0, ?_⟩ hsub
  rw [← List.replicate_one]; simp only [← List.append_assoc]
  rw [← List.replicate_add, ← List.replicate_add, show seq n - j + 1 + j = seq n + 1 by omega]

private lemma mem_10_biExtensions_rep0 {seq : ℕ → ℕ} {n j : ℕ} (hj : j ≤ seq n) :
    ((1 : Fin 3), (0 : Fin 3)) ∈ biExtensions (gaussLangSeq seq n) (List.replicate j 0) := by
  rw [mem_biExtensions_iff]; dsimp only
  have hsub := gaussLangSeq_succ_subst (mem_02_gaussLangSeq seq (n + 1))
  refine (gaussLangSeq seq n).isPrefix_mem ⟨List.replicate (seq n - j) 0 ++ [2], ?_⟩ hsub
  rw [substWord_cons, substWord_singleton, gaussSubstEEE_zero, gaussSubstEEE_two,
    List.append_assoc, List.append_assoc]; congr 1
  rw [← List.append_assoc, ← List.replicate_one, ← List.replicate_add,
    ← List.append_assoc, ← List.replicate_add, show j + 1 + (seq n - j) = seq n + 1 by omega]

private def rep0kFinset (b1 : Bool) : Finset (Fin 3 × Fin 3) :=
  if b1 then {((0 : Fin 3), 2), (1, 0), (2, 0), (2, 2)} else {((0 : Fin 3), 2), (1, 0), (2, 2)}

/-- Extension set and multiplicity for `0^{k_n}` (`1 ≤ k_n`) in `gaussLangSeq seq n`
(`prop:age0`, first two rows). -/
theorem biExtensions_rep0_k (seq : ℕ → ℕ) (n : ℕ) (hk : 1 ≤ seq n) :
    biExtensions (gaussLangSeq seq n) (List.replicate (seq n) 0) =
      (if seq (n + 1) = 0 then {((0 : Fin 3), 2), (1, 0), (2, 0), (2, 2)}
       else {((0 : Fin 3), 2), (1, 0), (2, 2)}) ∧
    leftExtensions (gaussLangSeq seq n) (List.replicate (seq n) 0) = Set.univ ∧
    rightExtensions (gaussLangSeq seq n) (List.replicate (seq n) 0) = {(0 : Fin 3), 2} ∧
    multiplicity (gaussLangSeq seq n) (List.replicate (seq n) 0) =
      if seq (n + 1) = 0 then 0 else -1 := by
  set k := seq n
  have h00 : ((0 : Fin 3), (0 : Fin 3)) ∉
      biExtensions (gaussLangSeq seq n) (List.replicate k 0) := by
    rw [mem_biExtensions_iff]; dsimp only; intro hmem
    rw [show [(0 : Fin 3)] ++ List.replicate k 0 ++ [0] = List.replicate (k + 2) 0 by
      rw [← List.replicate_one, ← List.replicate_add, ← List.replicate_add,
        show 1 + k + 1 = k + 2 by omega], rep0_mem_gaussLangSeq_iff] at hmem; omega
  have h02 := mem_02_biExtensions_rep0 (seq := seq) (n := n) (j := k) le_rfl
  have h10 := mem_10_biExtensions_rep0 (seq := seq) (n := n) (j := k) le_rfl
  have h12 : ((1 : Fin 3), (2 : Fin 3)) ∉
      biExtensions (gaussLangSeq seq n) (List.replicate k 0) := by
    rw [mem_biExtensions_iff]; intro hmem
    have hcan : IsCanonicalPrefixEEE (shiftSeq seq n 0) []
        ([] ++ substWord (gaussSubstEEE (shiftSeq seq n 0)) [0, 1] ++ []) := by
      rw [isCanonicalPrefixEEE_iff]; intro hpre
      cases hk0 : seq n with
      | zero => omega
      | succ m => obtain ⟨_, ht⟩ := hpre; simp [hk0, List.replicate_succ] at ht
    have hante := (prop_eee_ante (shiftSeq seq n) (isAnteLeftBoundaryEEE_nil _)
      (isAnteRightBoundaryEEE_nil _) hcan).1 rfl rfl
    rw [← gaussLangSeq_eq_gaussLang_shiftSeq, gaussLangSeq_shiftSeq] at hante
    exact not_mem_01_gaussLangSeq seq (n + 1) (hante.1 (by simpa [substWord_cons] using hmem))
  have h22 : ((2 : Fin 3), (2 : Fin 3)) ∈
      biExtensions (gaussLangSeq seq n) (List.replicate k 0) := by
    rw [mem_biExtensions_iff]; dsimp only
    have hsub := gaussLangSeq_succ_subst (mem_21_gaussLangSeq seq (n + 1))
    refine (gaussLangSeq seq n).isSuffix_mem ⟨List.replicate (k + 1) 0, ?_⟩ hsub
    rw [substWord_cons, substWord_singleton, gaussSubstEEE_two, gaussSubstEEE_one,
      List.append_assoc, List.append_assoc, List.singleton_append]
  have h20 : ((2 : Fin 3), (0 : Fin 3)) ∈
      biExtensions (gaussLangSeq seq n) (List.replicate k 0) ↔ seq (n + 1) = 0 := by
    rw [mem_biExtensions_iff]; dsimp only; constructor
    · intro hmem
      have hcan : IsCanonicalPrefixEEE (shiftSeq seq n 0) [2]
          ([2] ++ substWord (gaussSubstEEE (shiftSeq seq n 0)) [] ++
            List.replicate (shiftSeq seq n 0 + 1) 0) := by
        rw [isCanonicalPrefixEEE_iff]; intro hpre
        cases hk0 : seq n with
        | zero => omega
        | succ m => obtain ⟨_, ht⟩ := hpre; simp [hk0, List.replicate_succ] at ht
      have hante := (prop_eee_ante (shiftSeq seq n)
        ((isAnteLeftBoundaryEEE_iff _ _).2 (Or.inr ⟨0, Nat.zero_le _, rfl⟩))
        (isAnteRightBoundaryEEE_succ _) hcan).2.2.2.2.2 (by simp) rfl
      rw [← gaussLangSeq_eq_gaussLang_shiftSeq, gaussLangSeq_shiftSeq] at hante
      rcases hante.1 (by simpa [List.replicate_succ'] using hmem) with h12' | h22'
      · exact absurd h12' (not_mem_12_gaussLangSeq seq (n + 1))
      · exact (mem_22_gaussLangSeq_iff seq (n + 1)).1 h22'
    · intro hz
      have hsub := gaussLangSeq_succ_subst ((mem_22_gaussLangSeq_iff seq (n + 1)).2 hz)
      refine (gaussLangSeq seq n).isFactor_mem ⟨List.replicate (k + 1) 0, [2], ?_⟩ hsub
      simp only [substWord_cons, substWord_nil, List.append_nil, gaussSubstEEE_two,
        List.replicate_succ', List.append_assoc]; rfl
  have hbi : biExtensions (gaussLangSeq seq n) (List.replicate k 0) =
      (rep0kFinset (decide (seq (n + 1) = 0)) : Set (Fin 3 × Fin 3)) := by
    apply biExtensions_eq_finset; intro a b
    by_cases hz : seq (n + 1) = 0
    · simp only [rep0kFinset, hz, decide_true, ↓reduceIte]
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        first
        | exact iff_of_true (by first | exact h02 | exact h10 | exact h20.2 hz | exact h22)
            (by decide)
        | exact iff_of_false
            (by first | exact h00 | exact h12 | exact biExtensions_rep0_suf01 hk _) (by decide)
    · simp only [rep0kFinset, hz, decide_false]
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        first
        | exact iff_of_true (by first | exact h02 | exact h10 | exact h22) (by decide)
        | exact iff_of_false (by first
            | exact h00 | exact h12 | exact mt h20.1 hz | exact biExtensions_rep0_suf01 hk _)
            (by decide)
  have hFst : ∀ b : Bool, (rep0kFinset b).image Prod.fst = {0, 1, 2} := by decide
  have hSnd : ∀ b : Bool, (rep0kFinset b).image Prod.snd = {0, 2} := by decide
  have hMult : ∀ b : Bool, ((rep0kFinset b).card : ℤ) - ({0, 1, 2} : Finset (Fin 3)).card -
      ({0, 2} : Finset (Fin 3)).card + 1 = if b then 0 else -1 := by decide
  obtain ⟨hl, hr, hm⟩ := finset_ext_summary _ {0, 1, 2} {0, 2} _ hbi (hFst _) (hSnd _) (hMult _)
  refine ⟨?_, hl.trans (finset_fin3_eq_univ rfl), by simpa using hr, ?_⟩
  · rw [hbi]; by_cases hz : seq (n + 1) = 0 <;> simp [rep0kFinset, hz]
  · rw [hm]; by_cases hz : seq (n + 1) = 0 <;> simp [hz]

/-- Extension set and multiplicity for `0^j` (`1 ≤ j < k_n`) in `gaussLangSeq seq n`
(`prop:age0`, third row). -/
theorem biExtensions_rep0_lt (seq : ℕ → ℕ) (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < seq n) :
    biExtensions (gaussLangSeq seq n) (List.replicate j 0) =
      {((0 : Fin 3), 0), (0, 2), (1, 0), (2, 0)} ∧
    leftExtensions (gaussLangSeq seq n) (List.replicate j 0) = Set.univ ∧
    rightExtensions (gaussLangSeq seq n) (List.replicate j 0) = {(0 : Fin 3), 2} ∧
    multiplicity (gaussLangSeq seq n) (List.replicate j 0) = 0 := by
  have h00 : ((0 : Fin 3), (0 : Fin 3)) ∈
      biExtensions (gaussLangSeq seq n) (List.replicate j 0) := by
    rw [mem_biExtensions_iff]; dsimp only
    rw [show [(0 : Fin 3)] ++ List.replicate j 0 ++ [0] = List.replicate (j + 2) 0 by
      rw [← List.replicate_one, ← List.replicate_add, ← List.replicate_add,
        show 1 + j + 1 = j + 2 by omega], rep0_mem_gaussLangSeq_iff]; omega
  have h02 := mem_02_biExtensions_rep0 (seq := seq) (n := n) hj2.le
  have h10 := mem_10_biExtensions_rep0 (seq := seq) (n := n) hj2.le
  have h20 : ((2 : Fin 3), (0 : Fin 3)) ∈
      biExtensions (gaussLangSeq seq n) (List.replicate j 0) := by
    rw [mem_biExtensions_iff]; dsimp only
    have hsub := gaussLangSeq_succ_subst (mem_21_gaussLangSeq seq (n + 1))
    refine (gaussLangSeq seq n).isFactor_mem
      ⟨List.replicate (seq n + 1) 0, List.replicate (seq n - j - 1) 0 ++ [2], ?_⟩ hsub
    rw [substWord_cons, substWord_singleton, gaussSubstEEE_two, gaussSubstEEE_one]
    simp only [List.append_assoc]; congr 2
    rw [← List.replicate_one, ← List.append_assoc, ← List.append_assoc,
      ← List.replicate_add, ← List.replicate_add, show j + 1 + (seq n - j - 1) = seq n by omega]
  have hno_2 : ∀ x : Fin 3, x ≠ 0 →
      (x, (2 : Fin 3)) ∉ biExtensions (gaussLangSeq seq n) (List.replicate j 0) := by
    intro x hx hmem
    have hls : (gaussLang (shiftSeq seq n)).IsLeftSpecial (List.replicate j 0 ++ [2]) := by
      rw [← gaussLangSeq_eq_gaussLang_shiftSeq, Language.isLeftSpecial_iff]
      have hsub : {0, x} ⊆ leftExtensions (gaussLangSeq seq n) (List.replicate j 0 ++ [2]) := by
        intro z hz; rcases hz with rfl | rfl
        · simpa [mem_leftExtensions_iff, List.append_assoc] using (mem_biExtensions_iff.1 h02)
        · simpa [mem_leftExtensions_iff, List.append_assoc] using (mem_biExtensions_iff.1 hmem)
      exact (Set.ncard_pair hx.symm).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
    have hle := leftSpecial_ante_eq_gaussLang (shiftSeq seq n) (v := []) (b := [])
      ((isAnteLeftBoundaryEEE_iff _ _).2 (Or.inr ⟨j, hj2.le, rfl⟩))
      (by simpa [shiftSeq_apply] using hls)
    rcases hle with hnil | heq
    · simp at hnil
    · have := congrArg List.length heq; simp [shiftSeq_apply] at this; omega
  have hbi : biExtensions (gaussLangSeq seq n) (List.replicate j 0) =
      (({((0 : Fin 3), 0), (0, 2), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 3)) :
        Set (Fin 3 × Fin 3)) := by
    apply biExtensions_eq_finset; intro a b
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
      first
      | exact iff_of_true (by first | exact h00 | exact h02 | exact h10 | exact h20) (by decide)
      | exact iff_of_false (by
          first | exact biExtensions_rep0_suf01 hj1 _ | exact hno_2 _ (by decide)) (by decide)
  obtain ⟨hl, hr, hm⟩ := finset_ext_summary _ {0, 1, 2} {0, 2} 0 hbi
    (by decide) (by decide) (by decide)
  exact ⟨by simpa using hbi, hl.trans (finset_fin3_eq_univ rfl), by simpa using hr, hm⟩

/-- `0^j` is bispecial in `gaussLangSeq seq n` if and only if `j ≤ seq n`. -/
theorem isBispecial_rep0_iff (seq : ℕ → ℕ) (n j : ℕ) :
    (gaussLangSeq seq n).IsBispecial (List.replicate j 0) ↔ j ≤ seq n := by
  refine ⟨rep0_isBispecial_le seq n j, fun hle ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact nil_isBispecial_gaussLangSeq seq n
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · obtain ⟨_, hl, hr, _⟩ := biExtensions_rep0_lt seq n j hj1 hlt
      simp [Language.isBispecial_iff, hl, hr]
    · obtain ⟨_, hl, hr, _⟩ := biExtensions_rep0_k seq n hj1
      simp [Language.isBispecial_iff, hl, hr]

/-- Multiplicity of `0^j` (`1 ≤ j ≤ seq n`) in `gaussLangSeq seq n` (`prop:age0`). -/
theorem multiplicity_rep0_gaussLangSeq (seq : ℕ → ℕ) (n j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ seq n) :
    multiplicity (gaussLangSeq seq n) (List.replicate j 0) =
      if j = seq n ∧ 0 < seq (n + 1) then -1 else 0 := by
  rcases lt_or_eq_of_le hj2 with hlt | rfl
  · obtain ⟨_, _, _, hm⟩ := biExtensions_rep0_lt seq n j hj1 hlt; rw [hm]; simp [hlt.ne]
  · obtain ⟨_, _, _, hm⟩ := biExtensions_rep0_k seq n hj1; rw [hm]; split_ifs <;> omega

/-! ### 3. Age-1 Bispecial Words and All 18 Extension Diagrams (Section 6.7) -/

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
  constructor
  · rintro ⟨c, d, hcd, hc, hd⟩; exact ⟨(c, d), hcd, by simp [hc, hd]⟩
  · rintro ⟨⟨c, d⟩, hcd, hmem⟩
    cases hc : leftExtBool (decide (a = [])) c <;>
      cases hd : rightExtBool (decide (b = [])) (decide (k = 0)) d
    · simp only [hc, hd, Finset.notMem_empty] at hmem
    · simp only [hc, hd, Finset.notMem_empty] at hmem
    · simp only [hc, hd, Finset.notMem_empty] at hmem
    · simp only [hc, hd, Finset.mem_singleton, Prod.ext_iff] at hmem
      exact ⟨c, d, hcd, hc.trans (congrArg some hmem.1.symm), hd.trans (congrArg some hmem.2.symm)⟩

private lemma biExtensions_ante_gaussLangSeq (seq : ℕ → ℕ) (n : ℕ) {a v b : Word3}
    (ha : a = [] ∨ a = List.replicate (seq n) 0 ++ [2])
    (hb : b = [] ∨ b = List.replicate (seq n) 0)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq n)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq n)) v ++ b)
    (hcan : IsCanonicalPrefixEEE (seq n) a
      (a ++ substWord (gaussSubstEEE (seq n)) v ++ b)) :
    biExtensions (gaussLangSeq seq n) (a ++ substWord (gaussSubstEEE (seq n)) v ++ b) =
      {p : Fin 3 × Fin 3 | ∃ c d : Fin 3,
        (c, d) ∈ biExtensions (gaussLangSeq seq (n + 1)) v ∧
        leftExtMapEEE a c = some p.1 ∧ rightExtMapEEE (seq n) b d = some p.2} := by
  have h := biExtensions_ante_gaussLang (shiftSeq seq n) (a := a) (v := v) (b := b)
    (by simpa [shiftSeq_apply] using ha) (by simpa [shiftSeq_apply] using hb)
    (by simpa [shiftSeq_apply] using hnz) (by simpa [shiftSeq_apply] using hcan)
  simpa [← gaussLangSeq_eq_gaussLang_shiftSeq, gaussLangSeq_shiftSeq, shiftSeq_apply] using h

private lemma isCanonicalPrefixEEE_rep1 (k j : ℕ) :
    IsCanonicalPrefixEEE k [] (List.replicate j 1) := by
  rw [isCanonicalPrefixEEE_iff]; intro hpre
  exact absurd (List.mem_replicate.1 (hpre.subset (by simp : (2 : Fin 3) ∈ _))).2 (by decide)

private def nilBiFinset (b0 b1 : Bool) : Finset (Fin 3 × Fin 3) :=
  if b0 then
    if b1 then {((0 : Fin 3), 2), (1, 0), (2, 0), (2, 1), (2, 2)}
    else {((0 : Fin 3), 2), (1, 0), (1, 1), (2, 1), (2, 2)}
  else
    if b1 then {((0 : Fin 3), 0), (0, 2), (1, 0), (2, 0), (2, 1)}
    else {((0 : Fin 3), 0), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1)}

private lemma biExtensions_nil_finset (seq : ℕ → ℕ) (n : ℕ) :
    biExtensions (gaussLangSeq seq n) [] =
      (nilBiFinset (decide (seq n = 0)) (decide (seq (n + 1) = 0)) : Set (Fin 3 × Fin 3)) := by
  apply biExtensions_eq_finset; intro a b
  rw [mem_biExtensions_iff, List.append_nil, List.singleton_append, mem_gaussLangSeq_length_two_iff]
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    by_cases h0 : seq n = 0 <;> by_cases h1 : seq (n + 1) = 0 <;>
    simp [nilBiFinset, h0, h1, Nat.pos_of_ne_zero]

private lemma ante_rep1_aux (seq : ℕ → ℕ) (n j : ℕ) (hj : 1 ≤ j) (S : Finset (Fin 3 × Fin 3))
    (hv : biExtensions (gaussLangSeq seq (n + 1)) (List.replicate j 0) =
      (S : Set (Fin 3 × Fin 3))) :
    biExtensions (gaussLangSeq seq n) (List.replicate j 1) =
      ((S.biUnion (extPairOpt true true (decide (seq n = 0))) :
        Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
  have hnz : (1 : Fin 3) ∈ ([] ++ substWord (gaussSubstEEE (seq n)) (List.replicate j 0) ++ []) ∨
      (2 : Fin 3) ∈ ([] ++ substWord (gaussSubstEEE (seq n)) (List.replicate j 0) ++ []) :=
    Or.inl (by rw [substWord_rep0_gaussSubstEEE]; simp; omega)
  have hcan : IsCanonicalPrefixEEE (seq n) []
      ([] ++ substWord (gaussSubstEEE (seq n)) (List.replicate j 0) ++ []) := by
    rw [substWord_rep0_gaussSubstEEE, List.nil_append, List.append_nil]
    exact isCanonicalPrefixEEE_rep1 (seq n) j
  have h := biExtensions_ante_gaussLangSeq seq n (a := []) (v := List.replicate j 0) (b := [])
    (Or.inl rfl) (Or.inl rfl) hnz hcan
  rwa [substWord_rep0_gaussSubstEEE, List.nil_append, List.append_nil, hv, extSet_eq_biUnion] at h

private lemma ante_rep02_rep1_aux (seq : ℕ → ℕ) (n j : ℕ) (S : Finset (Fin 3 × Fin 3))
    (hv : biExtensions (gaussLangSeq seq (n + 1)) (List.replicate j 0) =
      (S : Set (Fin 3 × Fin 3))) :
    biExtensions (gaussLangSeq seq n) (List.replicate (seq n) 0 ++ [2] ++ List.replicate j 1) =
      ((S.biUnion (extPairOpt false true (decide (seq n = 0))) :
        Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
  set a := List.replicate (seq n) (0 : Fin 3) ++ [2]
  have hcan : IsCanonicalPrefixEEE (seq n) a
      (a ++ substWord (gaussSubstEEE (seq n)) (List.replicate j 0) ++ []) := by
    rw [isCanonicalPrefixEEE_iff]; intro _; rfl
  have h := biExtensions_ante_gaussLangSeq seq n (a := a) (v := List.replicate j 0) (b := [])
    (Or.inr rfl) (Or.inl rfl) (Or.inr (by simp [a])) hcan
  rw [substWord_rep0_gaussSubstEEE, List.append_nil, hv, extSet_eq_biUnion] at h
  have hne : decide (a = []) = false := decide_eq_false (by simp [a])
  rwa [hne] at h

/-- Extension set and multiplicity for `1^j` (`1 ≤ j < k_{n+1}`) (`prop:age one`, diagram 1). -/
theorem biExtensions_rep1_lt (seq : ℕ → ℕ) (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < seq (n + 1)) :
    biExtensions (gaussLangSeq seq n) (List.replicate j 1) =
      {((1 : Fin 3), 0), (1, 1), (2, 1)} ∧
    leftExtensions (gaussLangSeq seq n) (List.replicate j 1) = {(1 : Fin 3), 2} ∧
    rightExtensions (gaussLangSeq seq n) (List.replicate j 1) = {(0 : Fin 3), 1} ∧
    multiplicity (gaussLangSeq seq n) (List.replicate j 1) = 0 := by
  have hdec : ∀ b0 : Bool, ({((0 : Fin 3), 0), (0, 2), (1, 0), (2, 0)} :
      Finset (Fin 3 × Fin 3)).biUnion (extPairOpt true true b0) =
      {((1 : Fin 3), 0), (1, 1), (2, 1)} := by decide
  have hv : biExtensions (gaussLangSeq seq (n + 1)) (List.replicate j 0) =
      (({((0 : Fin 3), 0), (0, 2), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 3)) :
        Set (Fin 3 × Fin 3)) := by
    rw [(biExtensions_rep0_lt seq (n + 1) j hj1 hj2).1]
    simp only [Finset.coe_insert, Finset.coe_singleton]
  have hbi : biExtensions (gaussLangSeq seq n) (List.replicate j 1) =
      (({((1 : Fin 3), 0), (1, 1), (2, 1)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
    rw [ante_rep1_aux seq n j hj1 _ hv, hdec]
  obtain ⟨hl, hr, hm⟩ := finset_ext_summary _ {1, 2} {0, 1} 0 hbi
    (by decide) (by decide) (by decide)
  exact ⟨by simpa using hbi, by simpa using hl, by simpa using hr, hm⟩

/-- Extension set and multiplicity for `1^{k_{n+1}}` (`1 ≤ k_{n+1}`)
(`prop:age one`, diagram 2). -/
theorem biExtensions_rep1_k1 (seq : ℕ → ℕ) (n : ℕ) (hk1 : 1 ≤ seq (n + 1)) :
    biExtensions (gaussLangSeq seq n) (List.replicate (seq (n + 1)) 1) =
      {((1 : Fin 3), 0), (2, 0), (2, 1)} ∧
    leftExtensions (gaussLangSeq seq n) (List.replicate (seq (n + 1)) 1) = {(1 : Fin 3), 2} ∧
    rightExtensions (gaussLangSeq seq n) (List.replicate (seq (n + 1)) 1) = {(0 : Fin 3), 1} ∧
    multiplicity (gaussLangSeq seq n) (List.replicate (seq (n + 1)) 1) = 0 := by
  have hv := (biExtensions_rep0_k seq (n + 1) hk1).1
  rw [show n + 1 + 1 = n + 2 by omega] at hv
  have hv' : biExtensions (gaussLangSeq seq (n + 1)) (List.replicate (seq (n + 1)) 0) =
      (rep0kFinset (decide (seq (n + 2) = 0)) : Set (Fin 3 × Fin 3)) := by
    rw [hv]; by_cases h2 : seq (n + 2) = 0 <;> simp [rep0kFinset, h2]
  have hdec : ∀ b0 b2 : Bool, (rep0kFinset b2).biUnion (extPairOpt true true b0) =
      {((1 : Fin 3), 0), (2, 0), (2, 1)} := by decide
  have hbi : biExtensions (gaussLangSeq seq n) (List.replicate (seq (n + 1)) 1) =
      (({((1 : Fin 3), 0), (2, 0), (2, 1)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
    rw [ante_rep1_aux seq n (seq (n + 1)) hk1 _ hv', hdec]
  obtain ⟨hl, hr, hm⟩ := finset_ext_summary _ {1, 2} {0, 1} 0 hbi
    (by decide) (by decide) (by decide)
  exact ⟨by simpa using hbi, by simpa using hl, by simpa using hr, hm⟩

private def rep02Finset (b0 b1 b2 : Bool) : Finset (Fin 3 × Fin 3) :=
  if b0 then
    if b1 then
      if b2 then {((0 : Fin 3), 0), (0, 1), (0, 2), (2, 1)}
      else {((0 : Fin 3), 0), (0, 2), (2, 1), (2, 2)}
    else
      if b2 then {((0 : Fin 3), 1), (0, 2), (2, 1)}
      else {((0 : Fin 3), 1), (0, 2), (2, 1), (2, 2)}
  else
    if b1 then
      if b2 then {((0 : Fin 3), 0), (0, 1), (2, 1)}
      else {((0 : Fin 3), 0), (2, 0), (2, 1)}
    else
      if b2 then {((0 : Fin 3), 0), (0, 1), (2, 1)}
      else {((0 : Fin 3), 0), (0, 1), (2, 0), (2, 1)}

/-- All 8 extension diagrams, left/right extension sets, and multiplicity for `0^{k_n} 2`
(`prop:age one`). -/
theorem biExtensions_rep0_2 (seq : ℕ → ℕ) (n : ℕ) :
    let w := List.replicate (seq n) 0 ++ [2]
    biExtensions (gaussLangSeq seq n) w =
      (if seq n = 0 then
        if seq (n + 1) = 0 then
          if seq (n + 2) = 0 then {((0 : Fin 3), 0), (0, 1), (0, 2), (2, 1)}
          else {((0 : Fin 3), 0), (0, 2), (2, 1), (2, 2)}
        else
          if seq (n + 2) = 0 then {((0 : Fin 3), 1), (0, 2), (2, 1)}
          else {((0 : Fin 3), 1), (0, 2), (2, 1), (2, 2)}
      else
        if seq (n + 1) = 0 then
          if seq (n + 2) = 0 then {((0 : Fin 3), 0), (0, 1), (2, 1)}
          else {((0 : Fin 3), 0), (2, 0), (2, 1)}
        else
          if seq (n + 2) = 0 then {((0 : Fin 3), 0), (0, 1), (2, 1)}
          else {((0 : Fin 3), 0), (0, 1), (2, 0), (2, 1)}) ∧
    leftExtensions (gaussLangSeq seq n) w = {(0 : Fin 3), 2} ∧
    rightExtensions (gaussLangSeq seq n) w =
      (if seq n = 0 then
        if seq (n + 1) = 0 then Set.univ else {(1 : Fin 3), 2}
       else {(0 : Fin 3), 1}) ∧
    (rightExtensions (gaussLangSeq seq n) w).ncard =
      (if seq n = 0 ∧ seq (n + 1) = 0 then 3 else 2) ∧
    multiplicity (gaussLangSeq seq n) w =
      (if 1 ≤ seq (n + 1) ∧ 1 ≤ seq (n + 2) then 1 else 0) := by
  intro w
  have hdec1 : ∀ b0 b1 b2 : Bool,
      (nilBiFinset b1 b2).biUnion (extPairOpt false true b0) = rep02Finset b0 b1 b2 := by decide
  have hFst : ∀ b0 b1 b2 : Bool, (rep02Finset b0 b1 b2).image Prod.fst = {0, 2} := by decide
  have hSnd : ∀ b0 b1 b2 : Bool, (rep02Finset b0 b1 b2).image Prod.snd =
      if b0 then if b1 then {0, 1, 2} else {1, 2} else {0, 1} := by decide
  have hCard : ∀ b0 b1 : Bool,
      (if b0 then if b1 then ({0, 1, 2} : Finset (Fin 3)) else {1, 2} else {0, 1}).card =
        if b0 && b1 then 3 else 2 := by decide
  have hMult : ∀ b0 b1 b2 : Bool, ((rep02Finset b0 b1 b2).card : ℤ) -
      ({0, 2} : Finset (Fin 3)).card -
      ((if b0 then if b1 then ({0, 1, 2} : Finset (Fin 3)) else {1, 2} else {0, 1}).card : ℤ) +
      1 = if !b1 && !b2 then 1 else 0 := by decide
  have hante := ante_rep02_rep1_aux seq n 0 _ (biExtensions_nil_finset seq (n + 1))
  rw [show n + 1 + 1 = n + 2 by omega, List.replicate_zero, List.append_nil] at hante
  have hbi : biExtensions (gaussLangSeq seq n) w =
      (rep02Finset (decide (seq n = 0)) (decide (seq (n + 1) = 0)) (decide (seq (n + 2) = 0)) :
        Set (Fin 3 × Fin 3)) := by rw [hante, hdec1]
  obtain ⟨hl, hr, hm⟩ := finset_ext_summary _ _ _ _ hbi (hFst _ _ _) (hSnd _ _ _) (hMult _ _ _)
  refine ⟨?_, by simpa using hl, ?_, ?_, ?_⟩
  · rw [hbi]; by_cases h0 : seq n = 0 <;> by_cases h1 : seq (n + 1) = 0 <;>
      by_cases h2 : seq (n + 2) = 0 <;> simp [rep02Finset, h0, h1, h2]
  · rw [hr]; by_cases h0 : seq n = 0
    · by_cases h1 : seq (n + 1) = 0
      · simp only [h0, h1, decide_true, ↓reduceIte]; exact finset_fin3_eq_univ rfl
      · simp [h0, h1]
    · simp [h0]
  · rw [hr, Set.ncard_coe_finset, hCard]
    by_cases h0 : seq n = 0 <;> by_cases h1 : seq (n + 1) = 0 <;> simp [h0, h1]
  · rw [hm]; by_cases h1 : seq (n + 1) = 0 <;> by_cases h2 : seq (n + 2) = 0 <;> simp [h1, h2]

private def rep02Rep1Finset (b2 : Bool) : Finset (Fin 3 × Fin 3) :=
  if b2 then {((0 : Fin 3), 0), (0, 1), (2, 1)} else {((0 : Fin 3), 0), (2, 1)}

/-- All 4 extension diagrams, extension sets, and multiplicity for `0^{k_n} 2 1^{k_{n+1}}`
(`1 ≤ k_{n+1}`, `prop:age one`). -/
theorem biExtensions_rep0_2_rep1 (seq : ℕ → ℕ) (n : ℕ) (hk1 : 1 ≤ seq (n + 1)) :
    let w := List.replicate (seq n) 0 ++ [2] ++ List.replicate (seq (n + 1)) 1
    biExtensions (gaussLangSeq seq n) w =
      (if seq (n + 2) = 0 then {((0 : Fin 3), 0), (0, 1), (2, 1)}
       else {((0 : Fin 3), 0), (2, 1)}) ∧
    leftExtensions (gaussLangSeq seq n) w = {(0 : Fin 3), 2} ∧
    rightExtensions (gaussLangSeq seq n) w = {(0 : Fin 3), 1} ∧
    multiplicity (gaussLangSeq seq n) w = (if 1 ≤ seq (n + 2) then -1 else 0) := by
  intro w
  have hv := (biExtensions_rep0_k seq (n + 1) hk1).1
  rw [show n + 1 + 1 = n + 2 by omega] at hv
  have hv' : biExtensions (gaussLangSeq seq (n + 1)) (List.replicate (seq (n + 1)) 0) =
      (rep0kFinset (decide (seq (n + 2) = 0)) : Set (Fin 3 × Fin 3)) := by
    rw [hv]; by_cases h2 : seq (n + 2) = 0 <;> simp [rep0kFinset, h2]
  have hdec : ∀ b0 b2 : Bool,
      (rep0kFinset b2).biUnion (extPairOpt false true b0) = rep02Rep1Finset b2 := by decide
  have hFst : ∀ b : Bool, (rep02Rep1Finset b).image Prod.fst = {0, 2} := by decide
  have hSnd : ∀ b : Bool, (rep02Rep1Finset b).image Prod.snd = {0, 1} := by decide
  have hMult : ∀ b : Bool, ((rep02Rep1Finset b).card : ℤ) - ({0, 2} : Finset (Fin 3)).card -
      ({0, 1} : Finset (Fin 3)).card + 1 = if !b then -1 else 0 := by decide
  have hbi : biExtensions (gaussLangSeq seq n) w =
      (rep02Rep1Finset (decide (seq (n + 2) = 0)) : Set (Fin 3 × Fin 3)) := by
    rw [ante_rep02_rep1_aux seq n (seq (n + 1)) _ hv', hdec]
  obtain ⟨hl, hr, hm⟩ := finset_ext_summary _ _ _ _ hbi (hFst _) (hSnd _) (hMult _)
  refine ⟨?_, by simpa using hl, by simpa using hr, ?_⟩
  · rw [hbi]; by_cases h2 : seq (n + 2) = 0 <;> simp [rep02Rep1Finset, h2]
  · rw [hm]; by_cases h2 : seq (n + 2) = 0 <;> simp [h2]

private def rep02Rep0Finset (b1 b2 : Bool) : Finset (Fin 3 × Fin 3) :=
  if b1 then
    if b2 then {((0 : Fin 3), 0), (0, 2)} else {((0 : Fin 3), 0), (0, 2), (2, 2)}
  else
    if b2 then {((0 : Fin 3), 2)} else {((0 : Fin 3), 2), (2, 2)}

/-- All 4 extension diagrams, extension sets, and multiplicity `0` for `0^{k_n} 2 0^{k_n}`
(`1 ≤ k_n`, `prop:age one`). -/
theorem biExtensions_rep0_2_rep0 (seq : ℕ → ℕ) (n : ℕ) (hk0 : 1 ≤ seq n) :
    let w := List.replicate (seq n) 0 ++ [2] ++ List.replicate (seq n) 0
    biExtensions (gaussLangSeq seq n) w =
      (if seq (n + 1) = 0 then
        if seq (n + 2) = 0 then {((0 : Fin 3), 0), (0, 2)}
        else {((0 : Fin 3), 0), (0, 2), (2, 2)}
      else
        if seq (n + 2) = 0 then {((0 : Fin 3), 2)}
        else {((0 : Fin 3), 2), (2, 2)}) ∧
    leftExtensions (gaussLangSeq seq n) w =
      (if 1 ≤ seq (n + 2) then {(0 : Fin 3), 2} else {0}) ∧
    rightExtensions (gaussLangSeq seq n) w =
      (if seq (n + 1) = 0 then {(0 : Fin 3), 2} else {2}) ∧
    multiplicity (gaussLangSeq seq n) w = 0 := by
  intro w
  set a := List.replicate (seq n) (0 : Fin 3) ++ [2]
  set b := List.replicate (seq n) (0 : Fin 3)
  have hcan : IsCanonicalPrefixEEE (seq n) a
      (a ++ substWord (gaussSubstEEE (seq n)) [] ++ b) := by
    rw [isCanonicalPrefixEEE_iff]; intro _; rfl
  have hante := biExtensions_ante_gaussLangSeq seq n (a := a) (v := []) (b := b)
    (Or.inr rfl) (Or.inr rfl) (Or.inr (by simp [a])) hcan
  rw [substWord_nil, List.append_nil, biExtensions_nil_finset, extSet_eq_biUnion] at hante
  have hane : decide (a = []) = false := decide_eq_false (by simp [a])
  have hbne : decide (b = []) = false := decide_eq_false (by simp [b]; omega)
  have hdec1 : ∀ b0 b1 b2 : Bool,
      (nilBiFinset b1 b2).biUnion (extPairOpt false false b0) = rep02Rep0Finset b1 b2 := by decide
  have hFst : ∀ b1 b2 : Bool, (rep02Rep0Finset b1 b2).image Prod.fst =
      if !b2 then {0, 2} else {0} := by decide
  have hSnd : ∀ b1 b2 : Bool, (rep02Rep0Finset b1 b2).image Prod.snd =
      if b1 then {0, 2} else {2} := by decide
  have hMult : ∀ b1 b2 : Bool, ((rep02Rep0Finset b1 b2).card : ℤ) -
      ((if !b2 then ({0, 2} : Finset (Fin 3)) else {0}).card : ℤ) -
      ((if b1 then ({0, 2} : Finset (Fin 3)) else {2}).card : ℤ) + 1 = 0 := by decide
  have hbi : biExtensions (gaussLangSeq seq n) w =
      (rep02Rep0Finset (decide (seq (n + 1) = 0)) (decide (seq (n + 2) = 0)) :
        Set (Fin 3 × Fin 3)) := by rw [show w = a ++ b by rfl, hante, hane, hbne, hdec1]
  obtain ⟨hl, hr, hm⟩ := finset_ext_summary _ _ _ _ hbi (hFst _ _) (hSnd _ _) (hMult _ _)
  refine ⟨?_, ?_, ?_, hm⟩
  · rw [hbi]; by_cases h1 : seq (n + 1) = 0 <;> by_cases h2 : seq (n + 2) = 0 <;>
      simp [rep02Rep0Finset, h1, h2]
  · rw [hl]; by_cases h2 : 1 ≤ seq (n + 2)
    · simp [h2, show seq (n + 2) ≠ 0 by omega]
    · simp [show seq (n + 2) = 0 by omega]
  · rw [hr]; by_cases h1 : seq (n + 1) = 0 <;> simp [h1]

private lemma not_rs_rep1_rep0 (seq : ℕ → ℕ) {a : Word3} {j : ℕ}
    (ha : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2])
    (hk0 : 1 ≤ seq 0) (hj1 : 1 ≤ j) (hj2 : j ≤ seq 1) :
    ¬ (gaussLang seq).IsRightSpecial (a ++ List.replicate j 1 ++ List.replicate (seq 0) 0) := by
  have ha_b : IsAnteLeftBoundaryEEE (seq 0) a :=
    ha.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _)
  have hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) (List.replicate j 0) ++
      List.replicate (seq 0) 0 ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) (List.replicate j 0) ++
      List.replicate (seq 0) 0 :=
    Or.inl (by rw [substWord_rep0_gaussSubstEEE]; simp; omega)
  have hcan : IsCanonicalPrefixEEE (seq 0) a (a ++ substWord (gaussSubstEEE (seq 0))
      (List.replicate j 0) ++ List.replicate (seq 0) 0) := by
    rw [isCanonicalPrefixEEE_iff]; intro hpre; rcases ha with rfl | rfl
    · rw [List.nil_append, substWord_rep0_gaussSubstEEE] at hpre
      obtain ⟨_, ht⟩ := hpre; have hhd := congrArg List.head? ht
      rw [show seq 0 = (seq 0 - 1) + 1 by omega, show j = (j - 1) + 1 by omega,
        List.replicate_succ, List.replicate_succ] at hhd; simp at hhd
    · rfl
  have hr1 : rightExtensions (gaussLangSeq seq 1) (List.replicate j 0) = {(0 : Fin 3), 2} := by
    rcases lt_or_eq_of_le hj2 with hlt | rfl
    · exact (biExtensions_rep0_lt seq 1 j hj1 hlt).2.2.1
    · exact (biExtensions_rep0_k seq 1 hj1).2.2.1
  have hb_ne : List.replicate (seq 0) (0 : Fin 3) ≠ [] := by simp; omega
  have hsub : rightExtensions (gaussLang seq)
      (a ++ List.replicate j 1 ++ List.replicate (seq 0) 0) ⊆ {0} := by
    intro y hy; rw [← substWord_rep0_gaussSubstEEE (seq 0) j] at hy
    obtain ⟨d, hd, hmap⟩ :=
      rightExtensions_ante_gaussLang_subset seq ha_b (Or.inr rfl) hnz hcan hy
    rw [hr1] at hd; rw [rightExtMapEEE_nonempty (seq 0) hb_ne d] at hmap
    rcases hd with rfl | rfl
    · simp at hmap
    · simp only [Option.some.injEq] at hmap; rw [← hmap]; rfl
  intro hrs; rw [Language.isRightSpecial_iff] at hrs
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton _); omega

private lemma not_rs_rep0_2_rep1_lt (seq : ℕ → ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < seq 1) :
    ¬ (gaussLang seq).IsRightSpecial
      (List.replicate (seq 0) 0 ++ [2] ++ List.replicate j 1) := by
  have hdec : ∀ b0 : Bool, ({((0 : Fin 3), 0), (0, 2), (1, 0), (2, 0)} :
      Finset (Fin 3 × Fin 3)).biUnion (extPairOpt false true b0) =
      {((0 : Fin 3), 1), (2, 1)} := by decide
  have hv' : biExtensions (gaussLangSeq seq 1) (List.replicate j 0) =
      (({((0 : Fin 3), 0), (0, 2), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 3)) :
        Set (Fin 3 × Fin 3)) := by
    rw [(biExtensions_rep0_lt seq 1 j hj1 hj2).1]
    simp only [Finset.coe_insert, Finset.coe_singleton]
  have hT : biExtensions (gaussLangSeq seq 0)
      (List.replicate (seq 0) 0 ++ [2] ++ List.replicate j 1) =
      (({((0 : Fin 3), 1), (2, 1)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
    rw [ante_rep02_rep1_aux seq 0 j _ hv', hdec]
  obtain ⟨_, hr, _⟩ := extSet_finset_summary _ hT
  have hrc : (rightExtensions (gaussLang seq)
      (List.replicate (seq 0) 0 ++ [2] ++ List.replicate j 1)).ncard = 1 := by
    rw [gaussLang_def, hr, Set.ncard_coe_finset]; decide
  intro hrs; rw [Language.isRightSpecial_iff, hrc] at hrs; omega

/-- Every bispecial factor of age `1` in `gaussLang seq` has one of four explicit forms,
with `multiplicity = 1` on `0^{k₀} 2` and `-1` on `0^{k₀} 2 1^{k₁}` when `k₁, k₂ ≥ 1` and `0`
elsewhere (`prop:eeeageonefactors`). -/
theorem eee_age_one_factors (seq : ℕ → ℕ) :
    (∀ w ∈ gaussLang seq, (gaussLang seq).IsBispecial w → bispecialAgeEEE seq w = 1 →
      ((∃ j, 1 ≤ j ∧ j ≤ seq 1 ∧ w = List.replicate j 1 ∧
          leftExtensions (gaussLang seq) w = {(1 : Fin 3), 2}) ∨
       (w = List.replicate (seq 0) 0 ++ [2] ∧
          leftExtensions (gaussLang seq) w = {(0 : Fin 3), 2}) ∨
       (1 ≤ seq 0 ∧ seq 1 = 0 ∧ 1 ≤ seq 2 ∧
          w = List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 0) 0 ∧
          leftExtensions (gaussLang seq) w = {(0 : Fin 3), 2}) ∨
       (1 ≤ seq 1 ∧
          w = List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 1) 1 ∧
          leftExtensions (gaussLang seq) w = {(0 : Fin 3), 2}))) ∧
    (1 ≤ seq 1 → 1 ≤ seq 2 →
      multiplicity (gaussLang seq) (List.replicate (seq 0) 0 ++ [2]) = 1 ∧
      multiplicity (gaussLang seq)
        (List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 1) 1) = -1 ∧
      ∀ w ∈ gaussLang seq, (gaussLang seq).IsBispecial w → bispecialAgeEEE seq w = 1 →
        w ≠ List.replicate (seq 0) 0 ++ [2] →
        w ≠ List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 1) 1 →
        multiplicity (gaussLang seq) w = 0) ∧
    (seq 1 = 0 ∨ seq 2 = 0 →
      ∀ w ∈ gaussLang seq, (gaussLang seq).IsBispecial w → bispecialAgeEEE seq w = 1 →
        multiplicity (gaussLang seq) w = 0) := by
  have hclass : ∀ w ∈ gaussLang seq, (gaussLang seq).IsBispecial w → bispecialAgeEEE seq w = 1 →
      (∃ j, 1 ≤ j ∧ j ≤ seq 1 ∧ w = List.replicate j 1 ∧
          leftExtensions (gaussLang seq) w = {(1 : Fin 3), 2}) ∨
       (w = List.replicate (seq 0) 0 ++ [2] ∧
          leftExtensions (gaussLang seq) w = {(0 : Fin 3), 2}) ∨
       (1 ≤ seq 0 ∧ seq 1 = 0 ∧ 1 ≤ seq 2 ∧
          w = List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 0) 0 ∧
          leftExtensions (gaussLang seq) w = {(0 : Fin 3), 2}) ∨
       (1 ≤ seq 1 ∧
          w = List.replicate (seq 0) 0 ++ [2] ++ List.replicate (seq 1) 1 ∧
          leftExtensions (gaussLang seq) w = {(0 : Fin 3), 2}) := by
    intro w hw hbis hage
    have hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w := by
      by_contra hno; obtain ⟨j, hj⟩ := not_nz_iff_eq_rep0.1 hno
      have h0 := (bispecialAgeEEE_eq_zero_iff seq w).2 ⟨j, hj⟩; omega
    obtain ⟨v, a, b, hvb, ha, hb, hcan, hw_eq⟩ := cor_possible_ext_image seq hw hnz hbis
    have hv_mem : v ∈ gaussLangSeq seq 1 := by
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero
        (s := leftExtensions (gaussLangSeq seq 1) v)
        (by have := Language.isLeftSpecial_iff.1 hvb.1; omega)
      exact (gaussLangSeq seq 1).append_left_mem hx
    have hv_eq : v = anteMapEEE seq w := (anteMapEEE_eq_of seq hw hnz hv_mem
      (ha.elim (· ▸ isAnteLeftBoundaryEEE_nil _) (· ▸ isAnteLeftBoundaryEEE_max _))
      (hb.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
      hcan hw_eq).symm
    have hage1 := bispecialAgeEEE_anteMapEEE seq hnz; rw [hage, ← hv_eq] at hage1
    obtain ⟨j, rfl⟩ := (bispecialAgeEEE_eq_zero_iff (shiftSeq seq 1) v).1 (by omega)
    have hj_le : j ≤ seq 1 := rep0_isBispecial_le seq 1 j hvb
    rw [substWord_rep0_gaussSubstEEE] at hw_eq
    have hb' : b = [] ∨ (b = List.replicate (seq 0) 0 ∧ 1 ≤ seq 0) := by
      rcases hb with rfl | rfl
      · exact Or.inl rfl
      · rcases Nat.eq_zero_or_pos (seq 0) with h0 | h0
        · exact Or.inl (by simp [h0])
        · exact Or.inr ⟨rfl, h0⟩
    rcases ha with rfl | rfl <;> rcases hb' with rfl | ⟨rfl, h0⟩
    · rw [List.nil_append, List.append_nil] at hw_eq
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [List.replicate_zero] at hw_eq; subst hw_eq; simp at hnz
      · refine Or.inl ⟨j, hj1, hj_le, hw_eq, ?_⟩
        rw [hw_eq, gaussLang_def]
        rcases lt_or_eq_of_le hj_le with hlt | rfl
        · exact (biExtensions_rep1_lt seq 0 j hj1 hlt).2.1
        · exact (biExtensions_rep1_k1 seq 0 hj1).2.1
    · rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [List.nil_append, List.replicate_zero, List.nil_append] at hw_eq
        subst hw_eq; simp at hnz
      · exact absurd (hw_eq ▸ hbis.2) (not_rs_rep1_rep0 seq (Or.inl rfl) h0 hj1 hj_le)
    · rw [List.append_nil] at hw_eq
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [List.replicate_zero, List.append_nil] at hw_eq
        exact Or.inr (Or.inl ⟨hw_eq,
          by rw [hw_eq, gaussLang_def]; exact (biExtensions_rep0_2 seq 0).2.1⟩)
      · rcases lt_or_eq_of_le hj_le with hlt | rfl
        · exact absurd (hw_eq ▸ hbis.2) (not_rs_rep0_2_rep1_lt seq hj1 hlt)
        · exact Or.inr (Or.inr (Or.inr ⟨hj1, hw_eq,
            by rw [hw_eq, gaussLang_def]; exact (biExtensions_rep0_2_rep1 seq 0 hj1).2.1⟩))
    · rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [List.replicate_zero, List.append_nil] at hw_eq
        have hrep := biExtensions_rep0_2_rep0 seq 0 h0
        rw [← gaussLang_def] at hrep
        have hl2 := Language.isLeftSpecial_iff.1 hbis.1
        have hr2 := Language.isRightSpecial_iff.1 hbis.2
        rw [hw_eq, hrep.2.1] at hl2; rw [hw_eq, hrep.2.2.1] at hr2
        have h2p : 1 ≤ seq 2 := by
          by_contra hno; simp only [hno, ↓reduceIte, Set.ncard_singleton] at hl2; omega
        have h1z : seq 1 = 0 := by
          by_contra hno; simp only [hno, ↓reduceIte, Set.ncard_singleton] at hr2; omega
        exact Or.inr (Or.inr (Or.inl ⟨h0, h1z, h2p, hw_eq,
          by simp only [hw_eq, hrep.2.1, h2p, ↓reduceIte]⟩))
      · exact absurd (hw_eq ▸ hbis.2) (not_rs_rep1_rep0 seq (Or.inr rfl) h0 hj1 hj_le)
  have hmult_rep1 : ∀ j, 1 ≤ j → j ≤ seq 1 →
      multiplicity (gaussLang seq) (List.replicate j 1) = 0 := by
    intro j hj1 hj2; rcases lt_or_eq_of_le hj2 with hlt | rfl
    · exact (biExtensions_rep1_lt seq 0 j hj1 hlt).2.2.2
    · exact (biExtensions_rep1_k1 seq 0 hj1).2.2.2
  refine ⟨hclass, ?_, ?_⟩
  · intro h1p h2p
    refine ⟨by simpa [gaussLang_def, h1p, h2p] using (biExtensions_rep0_2 seq 0).2.2.2.2,
      by simpa [gaussLang_def, h2p] using (biExtensions_rep0_2_rep1 seq 0 h1p).2.2.2, ?_⟩
    intro w hw hbis hage hne1 hne2
    rcases hclass w hw hbis hage with
      ⟨j, hj1, hj2, rfl, _⟩ | ⟨hw', _⟩ | ⟨_, h1z, _, rfl, _⟩ | ⟨_, hw', _⟩
    · exact hmult_rep1 j hj1 hj2
    · exact absurd hw' hne1
    · exact absurd h1z (by omega)
    · exact absurd hw' hne2
  · intro h0 w hw hbis hage
    rcases hclass w hw hbis hage with
      ⟨j, hj1, hj2, rfl, _⟩ | ⟨rfl, _⟩ | ⟨h0p, _, _, rfl, _⟩ | ⟨hk1, rfl, _⟩
    · exact hmult_rep1 j hj1 hj2
    · have hm := (biExtensions_rep0_2 seq 0).2.2.2.2
      rw [← gaussLang_def] at hm; rw [hm]; rcases h0 with h0 | h0 <;> simp [h0]
    · exact (biExtensions_rep0_2_rep0 seq 0 h0p).2.2.2
    · rcases h0 with h0 | h0
      · omega
      · have hm := (biExtensions_rep0_2_rep1 seq 0 hk1).2.2.2
        rw [← gaussLang_def] at hm; rw [hm]; simp [h0]

end Papers.arxiv_2410_02032
