module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Agent-Knowledge Logic for
   Alternative Epistemic Logic", arXiv:2405.13398, https://arxiv.org/abs/2405.13398, DOI:
   https://doi.org/10.4204/EPTCS.415.10. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13398.Tableau

/-!
# Refutations of Section 5.2 Completeness Claims

This module proves counterexamples (under standard Lean axioms) refuting the completeness claims
in Section 5.2 of Yuki Nishimura, *Agent-Knowledge Logic for Alternative Epistemic Logic*
(arXiv:2405.13398, EPTCS 415, 2024, pp. 77–92), for the literal tableau calculus
$\mathbf{T}_{\mathrm{AK}}$ (Definitions 5.1–5.4, Figure 3):

- **Equivalence-relation claim** (`main.tex:686`): `disproof_equiv_rel_A` and
  `disproof_equiv_rel_K` exhibit finite, open, saturated branches on which $\sim^A_\Theta$ and
  $\sim^K_\Theta$ respectively fail to be transitive.
- **Lemma 5.13** (`lemmodelexist`, `main.tex:706-712`): `disproof_lem_5_13` exhibits a finite,
  open, saturated branch $\Theta$ (on which both $\sim^A_\Theta$ and $\sim^K_\Theta$ are
  equivalence relations) and a subformula $@_1 @_2 \neg p_0 \in \Theta$ of the root that is
  falsified at $(u_\Theta(1), u_\Theta(2))$ in $\mathcal{M}_{\mathrm{AK}}^\Theta$.
- **Theorem 5.14** (`main.tex:716-718`): `disproof_thm_5_14` exhibits a valid formula
  $\varphi \in \mathcal{L}_{\mathrm{AK}}$ (`ValidAK φ`) that is not provable in
  $\mathbf{T}_{\mathrm{AK}}$ (`¬ Provable φ`).
-/

namespace Papers.arxiv_2405_13398

public section

private abbrev PF := PrefixedFormula ℕ ℕ ℕ ℕ
private abbrev TE := TableauEntry ℕ ℕ ℕ ℕ
private abbrev RK := RuleKind ℕ ℕ ℕ ℕ

/-! ### Verified Reflective Checker for Simple Finite Linear Tableaux -/

private def nomAOccursB (a : ℕ) : AKTabFormula ℕ ℕ ℕ ℕ → Bool
  | .varA _ | .varK _ | .nomK _ => false
  | .nomA b => a == b
  | .neg φ | .boxA φ | .boxK φ | .diaA φ | .diaK φ | .atK _ φ => nomAOccursB a φ
  | .and φ ψ | .or φ ψ => nomAOccursB a φ || nomAOccursB a ψ
  | .atA b φ => (a == b) || nomAOccursB a φ

private lemma nomAOccursB_iff (a : ℕ) (φ : AKTabFormula ℕ ℕ ℕ ℕ) :
    nomAOccursB a φ = true ↔ φ.nomAOccurs a := by
  induction φ with
  | varA _ | varK _ | nomK _ => simp [nomAOccursB]
  | nomA b => simp [nomAOccursB]
  | neg φ ih | boxA φ ih | boxK φ ih | diaA φ ih | diaK φ ih | atK _ φ ih =>
      simpa [nomAOccursB] using ih
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      simp [nomAOccursB, ih1, ih2]
  | atA b φ ih =>
      simp [nomAOccursB, ih]

private def nomKOccursB (k : ℕ) : AKTabFormula ℕ ℕ ℕ ℕ → Bool
  | .varA _ | .varK _ | .nomA _ => false
  | .nomK l => k == l
  | .neg φ | .boxA φ | .boxK φ | .diaA φ | .diaK φ | .atA _ φ => nomKOccursB k φ
  | .and φ ψ | .or φ ψ => nomKOccursB k φ || nomKOccursB k ψ
  | .atK l φ => (k == l) || nomKOccursB k φ

private lemma nomKOccursB_iff (k : ℕ) (φ : AKTabFormula ℕ ℕ ℕ ℕ) :
    nomKOccursB k φ = true ↔ φ.nomKOccurs k := by
  induction φ with
  | varA _ | varK _ | nomA _ => simp [nomKOccursB]
  | nomK l => simp [nomKOccursB]
  | neg φ ih | boxA φ ih | boxK φ ih | diaA φ ih | diaK φ ih | atA _ φ ih =>
      simpa [nomKOccursB] using ih
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      simp [nomKOccursB, ih1, ih2]
  | atK l φ ih =>
      simp [nomKOccursB, ih]

private def pfNomAOccursB (a : ℕ) (pf : PF) : Bool :=
  (a == pf.nomA) || nomAOccursB a pf.body

private lemma pfNomAOccursB_iff (a : ℕ) (pf : PF) :
    pfNomAOccursB a pf = true ↔ pf.nomAOccurs a := by
  simp [pfNomAOccursB, nomAOccursB_iff]

private def pfNomKOccursB (k : ℕ) (pf : PF) : Bool :=
  (k == pf.nomK) || nomKOccursB k pf.body

private lemma pfNomKOccursB_iff (k : ℕ) (pf : PF) :
    pfNomKOccursB k pf = true ↔ pf.nomKOccurs k := by
  simp [pfNomKOccursB, nomKOccursB_iff]

private def maxNomALeB (m : ℕ) : AKTabFormula ℕ ℕ ℕ ℕ → Bool
  | .varA _ | .varK _ | .nomK _ => true
  | .nomA b => decide (b ≤ m)
  | .neg φ | .boxA φ | .boxK φ | .diaA φ | .diaK φ | .atK _ φ => maxNomALeB m φ
  | .and φ ψ | .or φ ψ => maxNomALeB m φ && maxNomALeB m ψ
  | .atA b φ => decide (b ≤ m) && maxNomALeB m φ

private lemma maxNomALeB_sound (m : ℕ) (φ : AKTabFormula ℕ ℕ ℕ ℕ)
    (h : maxNomALeB m φ = true) : ∀ a, φ.nomAOccurs a → a ≤ m := by
  induction φ with
  | varA _ | varK _ | nomK _ => intro a ha; simp at ha
  | nomA b =>
      intro a ha; simp only [AKTabFormula.nomAOccurs_nomA] at ha; subst ha
      simpa [maxNomALeB] using h
  | neg φ ih | boxA φ ih | boxK φ ih | diaA φ ih | diaK φ ih | atK _ φ ih =>
      intro a ha; exact ih h a (by simpa using ha)
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      simp only [maxNomALeB, Bool.and_eq_true] at h
      intro a ha
      rcases (by simpa using ha : φ.nomAOccurs a ∨ ψ.nomAOccurs a) with h1 | h2
      · exact ih1 h.1 a h1
      · exact ih2 h.2 a h2
  | atA b φ ih =>
      simp only [maxNomALeB, Bool.and_eq_true, decide_eq_true_eq] at h
      intro a ha
      rcases (by simpa using ha : a = b ∨ φ.nomAOccurs a) with rfl | h1
      · exact h.1
      · exact ih h.2 a h1

private def maxNomKLeB (m : ℕ) : AKTabFormula ℕ ℕ ℕ ℕ → Bool
  | .varA _ | .varK _ | .nomA _ => true
  | .nomK l => decide (l ≤ m)
  | .neg φ | .boxA φ | .boxK φ | .diaA φ | .diaK φ | .atA _ φ => maxNomKLeB m φ
  | .and φ ψ | .or φ ψ => maxNomKLeB m φ && maxNomKLeB m ψ
  | .atK l φ => decide (l ≤ m) && maxNomKLeB m φ

private lemma maxNomKLeB_sound (m : ℕ) (φ : AKTabFormula ℕ ℕ ℕ ℕ)
    (h : maxNomKLeB m φ = true) : ∀ k, φ.nomKOccurs k → k ≤ m := by
  induction φ with
  | varA _ | varK _ | nomA _ => intro k hk; simp at hk
  | nomK l =>
      intro k hk; simp only [AKTabFormula.nomKOccurs_nomK] at hk; subst hk
      simpa [maxNomKLeB] using h
  | neg φ ih | boxA φ ih | boxK φ ih | diaA φ ih | diaK φ ih | atA _ φ ih =>
      intro k hk; exact ih h k (by simpa using hk)
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      simp only [maxNomKLeB, Bool.and_eq_true] at h
      intro k hk
      rcases (by simpa using hk : φ.nomKOccurs k ∨ ψ.nomKOccurs k) with h1 | h2
      · exact ih1 h.1 k h1
      · exact ih2 h.2 k h2
  | atK l φ ih =>
      simp only [maxNomKLeB, Bool.and_eq_true, decide_eq_true_eq] at h
      intro k hk
      rcases (by simpa using hk : k = l ∨ φ.nomKOccurs k) with rfl | h1
      · exact h.1
      · exact ih h.2 k h1

private def beqForm : AKTabFormula ℕ ℕ ℕ ℕ → AKTabFormula ℕ ℕ ℕ ℕ → Bool
  | .varA p₁, .varA p₂ => p₁ == p₂
  | .varK p₁, .varK p₂ => p₁ == p₂
  | .nomA a₁, .nomA a₂ => a₁ == a₂
  | .nomK k₁, .nomK k₂ => k₁ == k₂
  | .neg φ₁, .neg φ₂ => beqForm φ₁ φ₂
  | .and φ₁ ψ₁, .and φ₂ ψ₂ => beqForm φ₁ φ₂ && beqForm ψ₁ ψ₂
  | .or φ₁ ψ₁, .or φ₂ ψ₂ => beqForm φ₁ φ₂ && beqForm ψ₁ ψ₂
  | .boxA φ₁, .boxA φ₂ => beqForm φ₁ φ₂
  | .boxK φ₁, .boxK φ₂ => beqForm φ₁ φ₂
  | .diaA φ₁, .diaA φ₂ => beqForm φ₁ φ₂
  | .diaK φ₁, .diaK φ₂ => beqForm φ₁ φ₂
  | .atA a₁ φ₁, .atA a₂ φ₂ => (a₁ == a₂) && beqForm φ₁ φ₂
  | .atK k₁ φ₁, .atK k₂ φ₂ => (k₁ == k₂) && beqForm φ₁ φ₂
  | _, _ => false

private lemma beqForm_iff (φ ψ : AKTabFormula ℕ ℕ ℕ ℕ) : beqForm φ ψ = true ↔ φ = ψ := by
  induction φ generalizing ψ with
  | varA p => cases ψ <;> simp [beqForm]
  | varK p => cases ψ <;> simp [beqForm]
  | nomA a => cases ψ <;> simp [beqForm]
  | nomK k => cases ψ <;> simp [beqForm]
  | neg φ ih => cases ψ <;> simp [beqForm, ih]
  | and φ₁ φ₂ ih1 ih2 => cases ψ <;> simp [beqForm, ih1, ih2]
  | or φ₁ φ₂ ih1 ih2 => cases ψ <;> simp [beqForm, ih1, ih2]
  | boxA φ ih => cases ψ <;> simp [beqForm, ih]
  | boxK φ ih => cases ψ <;> simp [beqForm, ih]
  | diaA φ ih => cases ψ <;> simp [beqForm, ih]
  | diaK φ ih => cases ψ <;> simp [beqForm, ih]
  | atA a φ ih => cases ψ <;> simp [beqForm, ih]
  | atK k φ ih => cases ψ <;> simp [beqForm, ih]

private def beqPF (pf₁ pf₂ : PF) : Bool :=
  (pf₁.nomA == pf₂.nomA) && (pf₁.nomK == pf₂.nomK) && beqForm pf₁.body pf₂.body

private lemma beqPF_iff (pf₁ pf₂ : PF) : beqPF pf₁ pf₂ = true ↔ pf₁ = pf₂ := by
  cases pf₁; cases pf₂
  simp [beqPF, beqForm_iff, and_assoc]

private def beqTE (e₁ e₂ : TE) : Bool :=
  beqPF e₁.formula e₂.formula && (e₁.isAcc == e₂.isAcc)

private lemma beqTE_iff (e₁ e₂ : TE) : beqTE e₁ e₂ = true ↔ e₁ = e₂ := by
  cases e₁; cases e₂
  simp [beqTE, beqPF_iff]

private def hasPFB (hist : List TE) (pf : PF) : Bool :=
  hist.any (fun e => beqPF e.formula pf)

private lemma hasPFB_iff (hist : List TE) (pf : PF) :
    hasPFB hist pf = true ↔ pf ∈ entriesFormulaSet hist := by
  simp only [hasPFB, List.any_eq_true, beqPF_iff, mem_entriesFormulaSet_iff]

private def hasEntryB (hist : List TE) (e : TE) : Bool :=
  hist.any (fun e' => beqTE e' e)

private lemma hasEntryB_iff (hist : List TE) (e : TE) :
    hasEntryB hist e = true ↔ e ∈ hist := by
  simp only [hasEntryB, List.any_eq_true, beqTE_iff]
  constructor
  · rintro ⟨e', he', rfl⟩; exact he'
  · intro he; exact ⟨e, he, rfl⟩

private def pairOpenB (pf₁ pf₂ : PF) : Bool :=
  match pf₁.body, pf₂.body with
  | .varA p₁, .neg (.varA p₂) => !(pf₁.nomA == pf₂.nomA && p₁ == p₂)
  | .varK p₁, .neg (.varK p₂) => !(pf₁.nomK == pf₂.nomK && p₁ == p₂)
  | .nomA b₁, .neg (.nomA b₂) => !(pf₁.nomA == pf₂.nomA && b₁ == b₂)
  | .nomK l₁, .neg (.nomK l₂) => !(pf₁.nomK == pf₂.nomK && l₁ == l₂)
  | _, _ => true

private def entriesOpenB (hist : List TE) : Bool :=
  hist.all (fun e₁ => hist.all (fun e₂ => pairOpenB e₁.formula e₂.formula))

private lemma entriesOpenB_sound (hist : List TE) (h : entriesOpenB hist = true) :
    ¬ SetClosed (entriesFormulaSet hist) := by
  simp only [entriesOpenB, List.all_eq_true] at h
  rw [setClosed_iff]
  rintro (⟨a, k, l, p, h1, h2⟩ | ⟨a, b, k, p, h1, h2⟩ |
    ⟨a, b, k, l, h1, h2⟩ | ⟨a, b, k, l, h1, h2⟩)
  · rw [mem_entriesFormulaSet_iff] at h1 h2
    rcases h1 with ⟨e₁, he₁, hf₁⟩; rcases h2 with ⟨e₂, he₂, hf₂⟩
    have := h e₁ he₁ e₂ he₂
    rw [hf₁, hf₂] at this
    simp [pairOpenB] at this
  · rw [mem_entriesFormulaSet_iff] at h1 h2
    rcases h1 with ⟨e₁, he₁, hf₁⟩; rcases h2 with ⟨e₂, he₂, hf₂⟩
    have := h e₁ he₁ e₂ he₂
    rw [hf₁, hf₂] at this
    simp [pairOpenB] at this
  · rw [mem_entriesFormulaSet_iff] at h1 h2
    rcases h1 with ⟨e₁, he₁, hf₁⟩; rcases h2 with ⟨e₂, he₂, hf₂⟩
    have := h e₁ he₁ e₂ he₂
    rw [hf₁, hf₂] at this
    simp [pairOpenB] at this
  · rw [mem_entriesFormulaSet_iff] at h1 h2
    rcases h1 with ⟨e₁, he₁, hf₁⟩; rcases h2 with ⟨e₂, he₂, hf₂⟩
    have := h e₁ he₁ e₂ he₂
    rw [hf₁, hf₂] at this
    simp [pairOpenB] at this

private def checkSimpleRuleB (hist : List TE) (r : RK) : Bool :=
  let premOk :=
    match r with
    | .refA a k => hist.any (fun e => pfNomAOccursB a e.formula) &&
        hist.any (fun e => pfNomKOccursB k e.formula)
    | .refK a k => hist.any (fun e => pfNomAOccursB a e.formula) &&
        hist.any (fun e => pfNomKOccursB k e.formula)
    | .and a k φ ψ => hasEntryB hist ⟨⟨a, k, .and φ ψ⟩, false⟩
    | .atA a b k φ => hasEntryB hist ⟨⟨a, k, .atA b φ⟩, false⟩
    | .atK a k l φ => hasEntryB hist ⟨⟨a, k, .atK l φ⟩, false⟩
    | .idA a b k φ => hasEntryB hist ⟨⟨a, k, φ⟩, false⟩ &&
        hasEntryB hist ⟨⟨a, k, .nomA b⟩, false⟩
    | .idK a k l φ => hasEntryB hist ⟨⟨a, k, φ⟩, false⟩ &&
        hasEntryB hist ⟨⟨a, k, .nomK l⟩, false⟩
    | _ => false
  let addOk :=
    match r.childEntries false with
    | some c => c.any (fun e => !hasPFB hist e.formula)
    | none => false
  entriesOpenB hist && premOk && addOk

private lemma checkSimpleRuleB_sound (hist : List TE) (past : List RK) (r : RK)
    (h : checkSimpleRuleB hist r = true) :
    r.Applicable hist past ∧ r.childEntries true = none ∧ (r.childEntries false).isSome := by
  unfold checkSimpleRuleB at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hopen, hprem⟩, hadd⟩
  have hnoTrue : r.childEntries true = none := by
    cases r <;> simp at hprem <;> rfl
  have hhasFalse : (r.childEntries false).isSome := by
    cases r <;> simp at hprem <;> rfl
  refine ⟨(RuleKind.applicable_iff hist past r).2
    ⟨entriesOpenB_sound hist hopen, ?_, ?_⟩, hnoTrue, hhasFalse⟩
  · cases r with
    | refA a k | refK a k =>
        simp only [Bool.and_eq_true, List.any_eq_true, pfNomAOccursB_iff,
          pfNomKOccursB_iff] at hprem
        exact ⟨(nomAOccursInEntries_iff _ _).2 hprem.1, (nomKOccursInEntries_iff _ _).2 hprem.2⟩
    | and a k φ ψ | atA a b k φ | atK a k l φ =>
        simpa [hasEntryB_iff] using hprem
    | idA a b k φ | idK a k l φ =>
        simpa [Bool.and_eq_true, hasEntryB_iff] using hprem
    | _ => simp at hprem
  · rw [RuleKind.addsNew_iff]
    cases hc : r.childEntries false with
    | none => simp [hc] at hadd
    | some c =>
        rw [hc] at hadd
        simp only [List.any_eq_true, Bool.not_eq_true'] at hadd
        rcases hadd with ⟨e, he, hnot⟩
        refine ⟨false, c, hc, e, he, ?_⟩
        intro hmem
        have := (hasPFB_iff hist e.formula).2 hmem
        rw [hnot] at this
        cases this

private def checkSimpleSatB (maxA maxK : ℕ) (hist : List TE) : Bool :=
  let nomBounds := hist.all (fun e =>
    decide (e.formula.nomA ≤ maxA) && maxNomALeB maxA e.formula.body &&
    decide (e.formula.nomK ≤ maxK) && maxNomKLeB maxK e.formula.body)
  let refsOk := (List.range (maxA + 1)).all (fun a =>
    (List.range (maxK + 1)).all (fun k =>
      hasPFB hist ⟨a, k, .nomA a⟩ && hasPFB hist ⟨a, k, .nomK k⟩))
  let rulesOk := hist.all (fun e₁ =>
    if e₁.isAcc then false
    else
      let singleOk :=
        match e₁.formula.body with
        | .neg (.neg _) | .or _ _ | .diaA _ | .diaK _ | .boxA _ | .boxK _ => false
        | .and φ ψ =>
            hasPFB hist ⟨e₁.formula.nomA, e₁.formula.nomK, φ⟩ &&
            hasPFB hist ⟨e₁.formula.nomA, e₁.formula.nomK, ψ⟩
        | .atA b φ => hasPFB hist ⟨b, e₁.formula.nomK, φ⟩
        | .atK l φ => hasPFB hist ⟨e₁.formula.nomA, l, φ⟩
        | _ => true
      let idOk := hist.all (fun e₂ =>
        if e₂.isAcc then false
        else
          match e₂.formula.body with
          | .nomA b =>
              if e₁.formula.nomA == e₂.formula.nomA && e₁.formula.nomK == e₂.formula.nomK then
                hasPFB hist ⟨b, e₁.formula.nomK, e₁.formula.body⟩
              else true
          | .nomK l =>
              if e₁.formula.nomA == e₂.formula.nomA && e₁.formula.nomK == e₂.formula.nomK then
                hasPFB hist ⟨e₁.formula.nomA, l, e₁.formula.body⟩
              else true
          | _ => true)
      singleOk && idOk)
  nomBounds && refsOk && rulesOk

private lemma checkSimpleSatB_sound (maxA maxK : ℕ) (hist : List TE)
    (h : checkSimpleSatB maxA maxK hist = true) :
    ∀ (r : RK) (past : List RK), ¬ r.Applicable hist past := by
  unfold checkSimpleSatB at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hnom, hrefs⟩, hrules⟩
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnom hrefs
  simp only [List.all_eq_true] at hrules
  intro r past hr
  rw [RuleKind.applicable_iff] at hr
  rcases hr with ⟨_, hprem, hnew⟩
  rw [RuleKind.addsNew_iff] at hnew
  rcases hnew with ⟨b, c, hc, eNew, heNew, hnot⟩
  have hmemA : ∀ a, nomAOccursInEntries a hist → a ≤ maxA := by
    intro a ha
    rw [nomAOccursInEntries_iff] at ha
    rcases ha with ⟨e, he, hocc⟩
    rw [PrefixedFormula.nomAOccurs_iff] at hocc
    have hnb := hnom e he
    rcases hocc with rfl | hbody
    · exact hnb.1.1.1
    · exact maxNomALeB_sound maxA e.formula.body hnb.1.1.2 a hbody
  have hmemK : ∀ k, nomKOccursInEntries k hist → k ≤ maxK := by
    intro k hk
    rw [nomKOccursInEntries_iff] at hk
    rcases hk with ⟨e, he, hocc⟩
    rw [PrefixedFormula.nomKOccurs_iff] at hocc
    have hnb := hnom e he
    rcases hocc with rfl | hbody
    · exact hnb.1.2
    · exact maxNomKLeB_sound maxK e.formula.body hnb.2 k hbody
  cases r with
  | refA a k =>
      cases b
      · simp only [RuleKind.childEntries_refA_false, Option.some.injEq] at hc; subst hc
        simp only [List.mem_singleton] at heNew; subst heNew
        have ha : a ∈ List.range (maxA + 1) :=
          List.mem_range.2 (Nat.lt_succ_of_le (hmemA a hprem.1))
        have hk : k ∈ List.range (maxK + 1) :=
          List.mem_range.2 (Nat.lt_succ_of_le (hmemK k hprem.2))
        exact hnot ((hasPFB_iff _ _).1 (hrefs a ha k hk).1)
      · simp only [RuleKind.childEntries_refA_true] at hc; cases hc
  | refK a k =>
      cases b
      · simp only [RuleKind.childEntries_refK_false, Option.some.injEq] at hc; subst hc
        simp only [List.mem_singleton] at heNew; subst heNew
        have ha : a ∈ List.range (maxA + 1) :=
          List.mem_range.2 (Nat.lt_succ_of_le (hmemA a hprem.1))
        have hk : k ∈ List.range (maxK + 1) :=
          List.mem_range.2 (Nat.lt_succ_of_le (hmemK k hprem.2))
        exact hnot ((hasPFB_iff _ _).1 (hrefs a ha k hk).2)
      · simp only [RuleKind.childEntries_refK_true] at hc; cases hc
  | negNeg a k φ =>
      have h1 := hrules _ hprem
      simp at h1
  | and a k φ ψ =>
      have h1 := hrules _ hprem
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
      cases b
      · simp only [RuleKind.childEntries_and_false, Option.some.injEq] at hc; subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at heNew
        rcases heNew with rfl | rfl
        · exact hnot ((hasPFB_iff _ _).1 h1.1.1)
        · exact hnot ((hasPFB_iff _ _).1 h1.1.2)
      · simp only [RuleKind.childEntries_and_true] at hc; cases hc
  | or a k φ ψ =>
      have h1 := hrules _ hprem
      simp at h1
  | diaA a k φ d =>
      have h1 := hrules _ hprem.1
      simp at h1
  | diaK a k φ l =>
      have h1 := hrules _ hprem.1
      simp at h1
  | boxA a d k φ =>
      have h1 := hrules _ hprem.1
      simp at h1
  | boxK a k l φ =>
      have h1 := hrules _ hprem.1
      simp at h1
  | atA a d k φ =>
      have h1 := hrules _ hprem
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
      cases b
      · simp only [RuleKind.childEntries_atA_false, Option.some.injEq] at hc; subst hc
        simp only [List.mem_singleton] at heNew; subst heNew
        exact hnot ((hasPFB_iff _ _).1 h1.1)
      · simp only [RuleKind.childEntries_atA_true] at hc; cases hc
  | atK a k l φ =>
      have h1 := hrules _ hprem
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
      cases b
      · simp only [RuleKind.childEntries_atK_false, Option.some.injEq] at hc; subst hc
        simp only [List.mem_singleton] at heNew; subst heNew
        exact hnot ((hasPFB_iff _ _).1 h1.1)
      · simp only [RuleKind.childEntries_atK_true] at hc; cases hc
  | idA a d k φ =>
      have h1 := hrules _ hprem.1
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h1
      have h2 := h1.2 _ hprem.2
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h2
      cases b
      · simp only [RuleKind.childEntries_idA_false, Option.some.injEq] at hc; subst hc
        simp only [List.mem_singleton] at heNew; subst heNew
        exact hnot ((hasPFB_iff _ _).1 h2)
      · simp only [RuleKind.childEntries_idA_true] at hc; cases hc
  | idK a k l φ =>
      have h1 := hrules _ hprem.1
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h1
      have h2 := h1.2 _ hprem.2
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h2
      cases b
      · simp only [RuleKind.childEntries_idK_false, Option.some.injEq] at hc; subst hc
        simp only [List.mem_singleton] at heNew; subst heNew
        exact hnot ((hasPFB_iff _ _).1 h2)
      · simp only [RuleKind.childEntries_idK_true] at hc; cases hc

private def linState (root : PF) (rules : List RK) : ℕ → List TE × List RK
  | 0 => ([⟨root, false⟩], [])
  | n + 1 =>
      let st := linState root rules n
      match rules[n]? with
      | none => st
      | some r =>
          match r.childEntries false with
          | none => st
          | some c => (st.1 ++ c, st.2 ++ [r])

private def linRuleAt (rules : List RK) (p : List Bool) : Option RK :=
  if p.all (· == false) then rules[p.length]? else none

private def checkLinStepsB (root : PF) (rules : List RK) : ℕ → Bool
  | 0 => true
  | n + 1 =>
      checkLinStepsB root rules n &&
      match rules[n]? with
      | none => false
      | some r => checkSimpleRuleB (linState root rules n).1 r

private lemma checkLinStepsB_sound (root : PF) (rules : List RK) :
    ∀ k, checkLinStepsB root rules k = true →
      ∀ n < k, ∃ r, rules[n]? = some r ∧
        checkSimpleRuleB (linState root rules n).1 r = true := by
  intro k hk
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
      simp only [checkLinStepsB, Bool.and_eq_true] at hk
      intro n hn
      by_cases hlt : n < k
      · exact ih hk.1 n hlt
      · have heq : n = k := by omega
        subst heq
        cases hr : rules[n]? with
        | none => simp [hr] at hk
        | some r =>
            rw [hr] at hk
            exact ⟨r, rfl, hk.2⟩

private lemma lin_pathState_eq (root : PF) (rules : List RK)
    (hsteps : checkLinStepsB root rules rules.length = true)
    (p : List Bool) (st : List TE × List RK)
    (h : pathState root (linRuleAt rules) p = some st) :
    p.all (· == false) = true ∧ p.length ≤ rules.length ∧ st = linState root rules p.length := by
  induction p generalizing st with
  | nil =>
      simp only [pathState_nil, Option.some.injEq] at h
      exact ⟨rfl, Nat.zero_le _, h.symm⟩
  | cons b rest ih =>
      rw [pathState_cons] at h
      cases hp : pathState root (linRuleAt rules) rest with
      | none => simp [hp] at h
      | some st' =>
          rw [hp] at h
          rcases ih st' hp with ⟨hall, _, rfl⟩
          have hrule : linRuleAt rules rest = rules[rest.length]? := by
            simp only [linRuleAt, hall, ↓reduceIte]
          rw [hrule] at h
          cases hr : rules[rest.length]? with
          | none => simp [hr] at h
          | some r =>
              rw [hr] at h
              have hlt : rest.length < rules.length := by
                by_contra hge
                simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hr
              rcases checkLinStepsB_sound root rules rules.length hsteps rest.length hlt with
                ⟨r', hr', hchk⟩
              rw [hr] at hr'
              rcases Option.some.inj hr' with rfl
              have hsound := checkSimpleRuleB_sound _ (linState root rules rest.length).2 r hchk
              cases b with
              | true => simp [hsound.2.1] at h
              | false =>
                  cases hc : r.childEntries false with
                  | none => simp [hc] at h
                  | some c =>
                      dsimp only at h
                      rw [hc] at h
                      simp only [Option.some.injEq] at h
                      refine ⟨by simp only [List.all_cons, beq_self_eq_true, Bool.true_and, hall],
                        by simpa using Nat.succ_le_of_lt hlt, ?_⟩
                      simp [linState, hr, hc, h]

private lemma lin_pathState_leaf (root : PF) (rules : List RK)
    (hsteps : checkLinStepsB root rules rules.length = true) :
    pathState root (linRuleAt rules) (List.replicate rules.length false) =
      some (linState root rules rules.length) := by
  have hgo : ∀ k ≤ rules.length,
      pathState root (linRuleAt rules) (List.replicate k false) = some (linState root rules k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        have hk' : k < rules.length := by omega
        have hlen : (List.replicate k false).length = k := by simp
        rcases checkLinStepsB_sound root rules rules.length hsteps k hk' with ⟨r, hr, hchk⟩
        have hsound := checkSimpleRuleB_sound _ (linState root rules k).2 r hchk
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsound.2.2
        simp [List.replicate_succ, pathState_cons, ih (Nat.le_of_lt hk'), linRuleAt, hlen,
          hr, hc, linState]
  exact hgo rules.length (le_refl _)

private lemma exists_linear_open_sat_branch (root : PF) (rules : List RK) (maxA maxK : ℕ)
    (hfreshA : nomAOccursB root.nomA root.body = false)
    (hfreshK : nomKOccursB root.nomK root.body = false)
    (hsteps : checkLinStepsB root rules rules.length = true)
    (hopen : entriesOpenB (linState root rules rules.length).1 = true)
    (hsat : checkSimpleSatB maxA maxK (linState root rules rules.length).1 = true) :
    ∃ (T : Tableau root) (Θ : T.Branch),
      Θ.IsFinite ∧ Θ.IsOpen ∧ Θ.IsSaturated ∧
      ∀ pf, pf ∈ Θ.formulas ↔ pf ∈ entriesFormulaSet (linState root rules rules.length).1 := by
  let T : Tableau root :=
    { ruleAt := linRuleAt rules
      root_freshA := by
        intro hocc
        have := (nomAOccursB_iff root.nomA root.body).2 hocc
        rw [hfreshA] at this; cases this
      root_freshK := by
        intro hocc
        have := (nomKOccursB_iff root.nomK root.body).2 hocc
        rw [hfreshK] at this; cases this
      step_valid := by
        intro p hist past r hp hr
        rcases lin_pathState_eq root rules hsteps p (hist, past) hp with ⟨hall, _, hst⟩
        simp only [linRuleAt, hall, ↓reduceIte] at hr
        have hlt : p.length < rules.length := by
          by_contra hge
          simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hr
        rcases checkLinStepsB_sound root rules rules.length hsteps p.length hlt with
          ⟨r', hr', hchk⟩
        rw [hr] at hr'
        rcases Option.some.inj hr' with rfl
        have h1 : hist = (linState root rules p.length).1 := congrArg Prod.fst hst
        have h2 : past = (linState root rules p.length).2 := congrArg Prod.snd hst
        rw [h1, h2]
        exact (checkSimpleRuleB_sound _ _ r hchk).1
      leaf_stopped := by
        intro p hist past hp hr
        rcases lin_pathState_eq root rules hsteps p (hist, past) hp with ⟨hall, hle, hst⟩
        simp only [linRuleAt, hall, ↓reduceIte] at hr
        have hge : rules.length ≤ p.length := List.getElem?_eq_none_iff.1 hr
        have heq : p.length = rules.length := le_antisymm hle hge
        have h1 : hist = (linState root rules rules.length).1 := by
          rw [← heq]; exact congrArg Prod.fst hst
        rw [h1]
        exact Or.inr (fun r => checkSimpleSatB_sound maxA maxK _ hsat r past) }
  have hleaf : T.IsLeaf (List.replicate rules.length false) :=
    (Tableau.isLeaf_iff T _).2
      ⟨by simp [T, lin_pathState_leaf root rules hsteps], by simp [T, linRuleAt]⟩
  let Θ : T.Branch := .finite (List.replicate rules.length false) hleaf
  have hMem : ∀ pf, pf ∈ Θ.formulas ↔
      pf ∈ entriesFormulaSet (linState root rules rules.length).1 := by
    intro pf
    simp only [Θ, Tableau.Branch.mem_formulas_iff, Tableau.Branch.mem_entries_finite,
      mem_entriesFormulaSet_iff]
    constructor
    · rintro ⟨e, ⟨hist, past, hp, he⟩, rfl⟩
      change pathState root (linRuleAt rules) (List.replicate rules.length false) = _ at hp
      rw [lin_pathState_leaf root rules hsteps] at hp
      have h1 : hist = (linState root rules rules.length).1 :=
        (congrArg Prod.fst (Option.some.inj hp)).symm
      exact ⟨e, h1 ▸ he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, ⟨_, _, lin_pathState_leaf root rules hsteps, he⟩, rfl⟩
  have hOpenΘ : Θ.IsOpen := by
    rw [Tableau.Branch.isOpen_iff, Tableau.Branch.isClosed_iff]
    intro hcl
    exact entriesOpenB_sound _ hopen (setClosed_mono (fun pf hpf => (hMem pf).1 hpf) hcl)
  exact ⟨T, Θ, by simp [Θ], hOpenΘ, Tableau.Branch.isSaturated_of_finite_open _ _ hOpenΘ, hMem⟩

/-! ### Part 1: Non-Transitivity of `~^A_Θ` and `~^K_Θ` (`main.tex:686`) -/

private def eqARoot : PF :=
  ⟨0, 0, .and (.atA 1 (.atK 1 (.nomA 2))) (.atA 2 (.atK 2 (.nomA 3)))⟩

private def eqASourceFormula : AKFormula ℕ ℕ ℕ ℕ :=
  .neg (.and (.atA 1 (.atK 1 (.nomA 2))) (.atA 2 (.atK 2 (.nomA 3))))

private def eqARules : List RK :=
  [ .and 0 0 (.atA 1 (.atK 1 (.nomA 2))) (.atA 2 (.atK 2 (.nomA 3))),
    .atA 0 1 0 (.atK 1 (.nomA 2)),
    .atK 1 0 1 (.nomA 2),
    .atA 0 2 0 (.atK 2 (.nomA 3)),
    .atK 2 0 2 (.nomA 3) ] ++
  ((List.range 4).flatMap fun a => (List.range 3).map fun k => RuleKind.refA a k) ++
  ((List.range 4).flatMap fun a => (List.range 3).map fun k => RuleKind.refK a k) ++
  [ .idA 1 2 1 (.nomA 1),
    .idA 2 3 2 (.nomA 2) ]

/-- **Refutation of the $\sim^A_\Theta$ equivalence-relation claim** (`main.tex:686`): there exists
a valid tableau whose root is the NNF of a negated $\mathcal{L}_{\mathrm{AK}}$-formula and a
finite, open, saturated branch $\Theta$ on which $1 \sim^A_\Theta 2$ and $2 \sim^A_\Theta 3$ hold
yet $\neg (1 \sim^A_\Theta 3)$, so $\sim^A_\Theta$ is not transitive. -/
theorem disproof_equiv_rel_A :
    ∃ (root : PrefixedFormula ℕ ℕ ℕ ℕ) (T : Tableau root) (Θ : T.Branch),
      (∃ φ : AKFormula ℕ ℕ ℕ ℕ,
        ¬ φ.nomAOccurs root.nomA ∧ ¬ φ.nomKOccurs root.nomK ∧ root.body = toNNFNeg φ) ∧
      root.body.IsNNF ∧
      Θ.IsFinite ∧ Θ.IsOpen ∧ Θ.IsSaturated ∧
      NomAEquiv Θ 1 2 ∧ NomAEquiv Θ 2 3 ∧ ¬ NomAEquiv Θ 1 3 := by
  have hEqBody : eqARoot.body = toNNFNeg eqASourceFormula := by
    simp [eqASourceFormula, eqARoot]
  rcases exists_linear_open_sat_branch eqARoot eqARules 3 2
      (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨T, Θ, hFin, hOpen, hSat, hMem⟩
  refine ⟨eqARoot, T, Θ, ?_, ?_, hFin, hOpen, hSat, ?_, ?_, ?_⟩
  · exact ⟨eqASourceFormula, by simp [eqASourceFormula, eqARoot],
      by simp [eqASourceFormula, eqARoot], hEqBody⟩
  · rw [hEqBody]; exact (isNNF_toNNF_and_neg eqASourceFormula).2
  · rw [nomAEquiv_iff]
    exact ⟨1, (hMem _).2 ((hasPFB_iff _ _).1 (by decide))⟩
  · rw [nomAEquiv_iff]
    exact ⟨2, (hMem _).2 ((hasPFB_iff _ _).1 (by decide))⟩
  · rw [nomAEquiv_iff]
    rintro ⟨k, hk⟩
    have hmem := (hMem _).1 hk
    rw [mem_entriesFormulaSet_iff] at hmem
    rcases hmem with ⟨e, he, hEq⟩
    have hall : (linState eqARoot eqARules eqARules.length).1.all
        (fun e' => !(e'.formula.nomA == 1 && beqForm e'.formula.body (.nomA 3))) = true := by
      decide
    have := List.all_eq_true.1 hall e he
    rw [hEq] at this
    simp [beqForm] at this

/-- Direct negation of the $\sim^A_\Theta$ equivalence-relation claim (`main.tex:686`): it is false
that $\sim^A_\Theta$ is transitive on occurring nominals of every finite, open, saturated branch
$\Theta$. -/
theorem not_equiv_rel_A :
    ¬ ∀ (root : PrefixedFormula ℕ ℕ ℕ ℕ) (T : Tableau root) (Θ : T.Branch),
      (∃ φ : AKFormula ℕ ℕ ℕ ℕ,
        ¬ φ.nomAOccurs root.nomA ∧ ¬ φ.nomKOccurs root.nomK ∧ root.body = toNNFNeg φ) →
      root.body.IsNNF →
      Θ.IsFinite → Θ.IsOpen → Θ.IsSaturated →
      ∀ a b c : ℕ, NomAOccursOn Θ a → NomAOccursOn Θ b → NomAOccursOn Θ c →
        NomAEquiv Θ a b → NomAEquiv Θ b c → NomAEquiv Θ a c := by
  intro h
  rcases disproof_equiv_rel_A with ⟨root, T, Θ, hRoot, hNNF, hFin, hOpen, hSat, h12, h23, h13⟩
  rcases (nomAEquiv_iff Θ 1 2).1 h12 with ⟨k₁, hk₁⟩
  rcases (nomAEquiv_iff Θ 2 3).1 h23 with ⟨k₂, hk₂⟩
  have hOcc1 : NomAOccursOn Θ 1 :=
    (nomAOccursOn_iff Θ 1).2 ⟨_, hk₁, (PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inl rfl)⟩
  have hOcc2 : NomAOccursOn Θ 2 :=
    (nomAOccursOn_iff Θ 2).2 ⟨_, hk₂, (PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inl rfl)⟩
  have hOcc3 : NomAOccursOn Θ 3 :=
    (nomAOccursOn_iff Θ 3).2 ⟨_, hk₂, (PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inr (by simp))⟩
  exact h13 (h root T Θ hRoot hNNF hFin hOpen hSat 1 2 3 hOcc1 hOcc2 hOcc3 h12 h23)

private def eqKRoot : PF :=
  ⟨0, 0, .and (.atA 1 (.atK 1 (.nomK 2))) (.atA 2 (.atK 2 (.nomK 3)))⟩

private def eqKSourceFormula : AKFormula ℕ ℕ ℕ ℕ :=
  .neg (.and (.atA 1 (.atK 1 (.nomK 2))) (.atA 2 (.atK 2 (.nomK 3))))

private def eqKRules : List RK :=
  [ .and 0 0 (.atA 1 (.atK 1 (.nomK 2))) (.atA 2 (.atK 2 (.nomK 3))),
    .atA 0 1 0 (.atK 1 (.nomK 2)),
    .atK 1 0 1 (.nomK 2),
    .atA 0 2 0 (.atK 2 (.nomK 3)),
    .atK 2 0 2 (.nomK 3) ] ++
  ((List.range 3).flatMap fun a => (List.range 4).map fun k => RuleKind.refA a k) ++
  ((List.range 3).flatMap fun a => (List.range 4).map fun k => RuleKind.refK a k) ++
  [ .idK 1 1 2 (.nomK 1),
    .idK 2 2 3 (.nomK 2) ]

/-- **Refutation of the $\sim^K_\Theta$ equivalence-relation claim** (`main.tex:686`): there exists
a valid tableau whose root is the NNF of a negated $\mathcal{L}_{\mathrm{AK}}$-formula and a
finite, open, saturated branch $\Theta$ on which $1 \sim^K_\Theta 2$ and $2 \sim^K_\Theta 3$ hold
yet $\neg (1 \sim^K_\Theta 3)$, so $\sim^K_\Theta$ is not transitive. -/
theorem disproof_equiv_rel_K :
    ∃ (root : PrefixedFormula ℕ ℕ ℕ ℕ) (T : Tableau root) (Θ : T.Branch),
      (∃ φ : AKFormula ℕ ℕ ℕ ℕ,
        ¬ φ.nomAOccurs root.nomA ∧ ¬ φ.nomKOccurs root.nomK ∧ root.body = toNNFNeg φ) ∧
      root.body.IsNNF ∧
      Θ.IsFinite ∧ Θ.IsOpen ∧ Θ.IsSaturated ∧
      NomKEquiv Θ 1 2 ∧ NomKEquiv Θ 2 3 ∧ ¬ NomKEquiv Θ 1 3 := by
  have hEqBody : eqKRoot.body = toNNFNeg eqKSourceFormula := by
    simp [eqKSourceFormula, eqKRoot]
  rcases exists_linear_open_sat_branch eqKRoot eqKRules 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨T, Θ, hFin, hOpen, hSat, hMem⟩
  refine ⟨eqKRoot, T, Θ, ?_, ?_, hFin, hOpen, hSat, ?_, ?_, ?_⟩
  · exact ⟨eqKSourceFormula, by simp [eqKSourceFormula, eqKRoot],
      by simp [eqKSourceFormula, eqKRoot], hEqBody⟩
  · rw [hEqBody]; exact (isNNF_toNNF_and_neg eqKSourceFormula).2
  · rw [nomKEquiv_iff]
    exact ⟨1, (hMem _).2 ((hasPFB_iff _ _).1 (by decide))⟩
  · rw [nomKEquiv_iff]
    exact ⟨2, (hMem _).2 ((hasPFB_iff _ _).1 (by decide))⟩
  · rw [nomKEquiv_iff]
    rintro ⟨a, ha⟩
    have hmem := (hMem _).1 ha
    rw [mem_entriesFormulaSet_iff] at hmem
    rcases hmem with ⟨e, he, hEq⟩
    have hall : (linState eqKRoot eqKRules eqKRules.length).1.all
        (fun e' => !(e'.formula.nomK == 1 && beqForm e'.formula.body (.nomK 3))) = true := by
      decide
    have := List.all_eq_true.1 hall e he
    rw [hEq] at this
    simp [beqForm] at this

/-- Direct negation of the $\sim^K_\Theta$ equivalence-relation claim (`main.tex:686`): it is false
that $\sim^K_\Theta$ is transitive on occurring nominals of every finite, open, saturated branch
$\Theta$. -/
theorem not_equiv_rel_K :
    ¬ ∀ (root : PrefixedFormula ℕ ℕ ℕ ℕ) (T : Tableau root) (Θ : T.Branch),
      (∃ φ : AKFormula ℕ ℕ ℕ ℕ,
        ¬ φ.nomAOccurs root.nomA ∧ ¬ φ.nomKOccurs root.nomK ∧ root.body = toNNFNeg φ) →
      root.body.IsNNF →
      Θ.IsFinite → Θ.IsOpen → Θ.IsSaturated →
      ∀ k l m : ℕ, NomKOccursOn Θ k → NomKOccursOn Θ l → NomKOccursOn Θ m →
        NomKEquiv Θ k l → NomKEquiv Θ l m → NomKEquiv Θ k m := by
  intro h
  rcases disproof_equiv_rel_K with ⟨root, T, Θ, hRoot, hNNF, hFin, hOpen, hSat, h12, h23, h13⟩
  rcases (nomKEquiv_iff Θ 1 2).1 h12 with ⟨a₁, ha₁⟩
  rcases (nomKEquiv_iff Θ 2 3).1 h23 with ⟨a₂, ha₂⟩
  have hOcc1 : NomKOccursOn Θ 1 :=
    (nomKOccursOn_iff Θ 1).2 ⟨_, ha₁, (PrefixedFormula.nomKOccurs_iff _ _).2 (Or.inl rfl)⟩
  have hOcc2 : NomKOccursOn Θ 2 :=
    (nomKOccursOn_iff Θ 2).2 ⟨_, ha₂, (PrefixedFormula.nomKOccurs_iff _ _).2 (Or.inl rfl)⟩
  have hOcc3 : NomKOccursOn Θ 3 :=
    (nomKOccursOn_iff Θ 3).2 ⟨_, ha₂, (PrefixedFormula.nomKOccurs_iff _ _).2 (Or.inr (by simp))⟩
  exact h13 (h root T Θ hRoot hNNF hFin hOpen hSat 1 2 3 hOcc1 hOcc2 hOcc3 h12 h23)

/-! ### Part 2: Refutation of the Model Existence Lemma (Lemma 5.13, `main.tex:706-712`) -/

private def compSourceFormula : AKFormula ℕ ℕ ℕ ℕ :=
  .neg (.and (.atA 1 (.atK 1 (.nomA 2)))
    (.and (.atA 2 (.atK 2 (.varA 0)))
      (.atA 1 (.atK 2 (.neg (.varA 0))))))

private def meRootBody : AKTabFormula ℕ ℕ ℕ ℕ :=
  .and (.atA 1 (.atK 1 (.nomA 2)))
    (.and (.atA 2 (.atK 2 (.varA 0)))
      (.atA 1 (.atK 2 (.neg (.varA 0)))))

private def meRoot : PF :=
  ⟨0, 0, meRootBody⟩

private def meRules : List RK :=
  [ .and 0 0 (.atA 1 (.atK 1 (.nomA 2)))
      (.and (.atA 2 (.atK 2 (.varA 0))) (.atA 1 (.atK 2 (.neg (.varA 0))))),
    .and 0 0 (.atA 2 (.atK 2 (.varA 0))) (.atA 1 (.atK 2 (.neg (.varA 0)))),
    .atA 0 1 0 (.atK 1 (.nomA 2)),
    .atK 1 0 1 (.nomA 2),
    .atA 0 2 0 (.atK 2 (.varA 0)),
    .atK 2 0 2 (.varA 0),
    .atA 0 1 0 (.atK 2 (.neg (.varA 0))),
    .atK 1 0 2 (.neg (.varA 0)) ] ++
  ((List.range 3).flatMap fun a => (List.range 3).map fun k => RuleKind.refA a k) ++
  ((List.range 3).flatMap fun a => (List.range 3).map fun k => RuleKind.refK a k) ++
  [ .idA 1 2 1 (.nomA 1) ]

/-- **Refutation of Lemma 5.13** (`lemmodelexist`, `main.tex:706-712`): there exists a valid
tableau whose root is the NNF of a negated $\mathcal{L}_{\mathrm{AK}}$-formula, a finite, open,
saturated branch $\Theta$ (on which both $\sim^A_\Theta$ and $\sim^K_\Theta$ are transitive
equivalence relations on the occurring nominals), and a subformula
$@_1 @_2 \neg p_0 \in \Theta$ of the root such that
$\mathcal{M}_{\mathrm{AK}}^\Theta, (u_\Theta(1), u_\Theta(2)) \not\models \neg p_0$. -/
theorem disproof_lem_5_13 :
    ∃ (root : PrefixedFormula ℕ ℕ ℕ ℕ) (T : Tableau root) (Θ : T.Branch)
      (pf : PrefixedFormula ℕ ℕ ℕ ℕ),
      (∃ φ : AKFormula ℕ ℕ ℕ ℕ,
        ¬ φ.nomAOccurs root.nomA ∧ ¬ φ.nomKOccurs root.nomK ∧ root.body = toNNFNeg φ) ∧
      root.body.IsNNF ∧
      Θ.IsFinite ∧ Θ.IsOpen ∧ Θ.IsSaturated ∧
      pf.IsSubformula root ∧
      pf ∈ Θ.formulas ∧
      ¬ AKTabFormula.Satisfies (branchModel Θ)
        ((branchModel Θ).nomValA pf.nomA, (branchModel Θ).nomValK pf.nomK) pf.body := by
  have hEqBody : meRoot.body = toNNFNeg compSourceFormula := by
    simp [compSourceFormula, meRoot, meRootBody]
  rcases exists_linear_open_sat_branch meRoot meRules 2 2
      (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨T, Θ, hFin, hOpen, hSat, hMem⟩
  let pf : PF := ⟨1, 2, .neg (.varA 0)⟩
  have hSub : pf.IsSubformula meRoot := by
    simp [pf, meRoot, meRootBody, AKTabFormula.isSubformula_refl]
  have hPfMem : pf ∈ Θ.formulas :=
    (hMem pf).2 ((hasPFB_iff _ _).1 (by decide))
  have hVarMem : (⟨2, 2, .varA 0⟩ : PF) ∈ Θ.formulas :=
    (hMem _).2 ((hasPFB_iff _ _).1 (by decide))
  have hOcc1 : NomAOccursOn Θ 1 :=
    (nomAOccursOn_iff Θ 1).2 ⟨pf, hPfMem, (PrefixedFormula.nomAOccurs_iff _ _).2 (Or.inl rfl)⟩
  have hEq11 : NomAEquiv Θ 1 1 :=
    (nomAEquiv_iff Θ 1 1).2 ⟨1, (hMem _).2 ((hasPFB_iff _ _).1 (by decide))⟩
  have hEq21 : NomAEquiv Θ 2 1 :=
    (nomAEquiv_iff Θ 2 1).2 ⟨1, (hMem _).2 ((hasPFB_iff _ _).1 (by decide))⟩
  have hNo10 : ¬ NomAEquiv Θ 1 0 := by
    rw [nomAEquiv_iff]
    rintro ⟨k, hk⟩
    have hmem := (hMem _).1 hk
    rw [mem_entriesFormulaSet_iff] at hmem
    rcases hmem with ⟨e, he, hEq⟩
    have hall : (linState meRoot meRules meRules.length).1.all
        (fun e' => !(e'.formula.nomA == 1 && beqForm e'.formula.body (.nomA 0))) = true := by
      decide
    have := List.all_eq_true.1 hall e he
    rw [hEq] at this; simp [beqForm] at this
  have hNo20 : ¬ NomAEquiv Θ 2 0 := by
    rw [nomAEquiv_iff]
    rintro ⟨k, hk⟩
    have hmem := (hMem _).1 hk
    rw [mem_entriesFormulaSet_iff] at hmem
    rcases hmem with ⟨e, he, hEq⟩
    have hall : (linState meRoot meRules meRules.length).1.all
        (fun e' => !(e'.formula.nomA == 2 && beqForm e'.formula.body (.nomA 0))) = true := by
      decide
    have := List.all_eq_true.1 hall e he
    rw [hEq] at this; simp [beqForm] at this
  have hu1 : urfatherA Θ 1 = 1 := by
    rw [urfatherA_def]
    apply le_antisymm
    · exact Nat.sInf_le hEq11
    · apply le_csInf ⟨1, hEq11⟩
      intro b hb
      cases b with
      | zero => exact absurd hb hNo10
      | succ _ => omega
  have hu2 : urfatherA Θ 2 = 1 := by
    rw [urfatherA_def]
    apply le_antisymm
    · exact Nat.sInf_le hEq21
    · apply le_csInf ⟨1, hEq21⟩
      intro b hb
      cases b with
      | zero => exact absurd hb hNo20
      | succ _ => omega
  refine ⟨meRoot, T, Θ, pf, ?_, ?_, hFin, hOpen, hSat, hSub, hPfMem, ?_⟩
  · exact ⟨compSourceFormula, by simp [compSourceFormula, meRoot],
      by simp [compSourceFormula, meRoot], hEqBody⟩
  · rw [hEqBody]; exact (isNNF_toNNF_and_neg compSourceFormula).2
  · simp only [pf, AKTabFormula.satisfies_neg, AKTabFormula.satisfies_varA, not_not]
    rw [branchModel_mem_valA_iff]
    refine ⟨2, 2, hVarMem, ?_⟩
    rw [branchModel_nomValA_val_of_occurs Θ hOcc1, hu1, hu2]

/-- Direct negation of **Lemma 5.13** (`lemmodelexist`, `main.tex:706-712`): it is false that
every root subformula $@_a @_k \varphi$ occurring on a finite, open, saturated branch $\Theta$ is
satisfied at $(u_\Theta(a), u_\Theta(k))$ in $\mathcal{M}_{\mathrm{AK}}^\Theta$. -/
theorem not_lem_5_13 :
    ¬ ∀ (root : PrefixedFormula ℕ ℕ ℕ ℕ) (T : Tableau root) (Θ : T.Branch)
      (pf : PrefixedFormula ℕ ℕ ℕ ℕ),
      (∃ φ : AKFormula ℕ ℕ ℕ ℕ,
        ¬ φ.nomAOccurs root.nomA ∧ ¬ φ.nomKOccurs root.nomK ∧ root.body = toNNFNeg φ) →
      root.body.IsNNF →
      Θ.IsFinite → Θ.IsOpen → Θ.IsSaturated →
      pf.IsSubformula root → pf ∈ Θ.formulas →
      AKTabFormula.Satisfies (branchModel Θ)
        ((branchModel Θ).nomValA pf.nomA, (branchModel Θ).nomValK pf.nomK) pf.body := by
  intro h
  rcases disproof_lem_5_13 with ⟨root, T, Θ, pf, hRoot, hNNF, hFin, hOpen, hSat, hSub, hMem, hNot⟩
  exact hNot (h root T Θ pf hRoot hNNF hFin hOpen hSat hSub hMem)

/-! ### Part 3: Refutation of Completeness of `T_AK` (Theorem 5.14, `main.tex:716-718`) -/

private def compInv (a₀ k₀ : ℕ) (pf : PF) : Prop :=
  (pf.nomA = a₀ ∧ pf.nomK = k₀ ∧
    (pf.body = meRootBody ∨
     pf.body = .atA 1 (.atK 1 (.nomA 2)) ∨
     pf.body = .and (.atA 2 (.atK 2 (.varA 0))) (.atA 1 (.atK 2 (.neg (.varA 0)))) ∨
     pf.body = .atA 2 (.atK 2 (.varA 0)) ∨
     pf.body = .atA 1 (.atK 2 (.neg (.varA 0))))) ∨
  (pf.nomA = 1 ∧ pf.nomK = k₀ ∧ pf.body = .atK 1 (.nomA 2)) ∨
  (pf.nomA = 2 ∧ pf.nomK = k₀ ∧ pf.body = .atK 2 (.varA 0)) ∨
  (pf.nomA = 1 ∧ pf.nomK = k₀ ∧ pf.body = .atK 2 (.neg (.varA 0))) ∨
  (pf.nomA = 2 ∧ pf.nomK = 2 ∧ pf.body = .varA 0) ∨
  (pf.nomA = 1 ∧ pf.nomK = 2 ∧ pf.body = .neg (.varA 0)) ∨
  (∃ b, (pf.nomA = a₀ ∨ pf.nomA = 1 ∨ pf.nomA = 2) ∧
    (pf.nomK = k₀ ∨ pf.nomK = 1 ∨ pf.nomK = 2) ∧
    pf.body = .nomA b ∧
    (b = pf.nomA ∨ (pf.nomK = 1 ∧ (pf.nomA = 1 ∨ pf.nomA = 2) ∧ (b = 1 ∨ b = 2)))) ∨
  ((pf.nomA = a₀ ∨ pf.nomA = 1 ∨ pf.nomA = 2) ∧
    (pf.nomK = k₀ ∨ pf.nomK = 1 ∨ pf.nomK = 2) ∧
    pf.body = .nomK pf.nomK)

private lemma compInv_nomA_mem {a₀ k₀ : ℕ} {pf : PF} (h : compInv a₀ k₀ pf) :
    ∀ a, pf.nomAOccurs a → a = a₀ ∨ a = 1 ∨ a = 2 := by
  intro a ha
  rcases h with
    ⟨ha0, _, hbody⟩ | ⟨ha1, _, hbody⟩ | ⟨ha2, _, hbody⟩ | ⟨ha1, _, hbody⟩ |
    ⟨ha2, _, hbody⟩ | ⟨ha1, _, hbody⟩ | ⟨b, haS, _, hbody, hb⟩ | ⟨haS, _, hbody⟩
  · rcases hbody with hbody | hbody | hbody | hbody | hbody <;>
      simp [PrefixedFormula.nomAOccurs_iff, ha0, hbody, meRootBody] at ha <;> omega
  · simp [PrefixedFormula.nomAOccurs_iff, ha1, hbody] at ha; omega
  · simp [PrefixedFormula.nomAOccurs_iff, ha2, hbody] at ha; omega
  · simp [PrefixedFormula.nomAOccurs_iff, ha1, hbody] at ha; omega
  · simp [PrefixedFormula.nomAOccurs_iff, ha2, hbody] at ha; omega
  · simp [PrefixedFormula.nomAOccurs_iff, ha1, hbody] at ha; omega
  · simp only [PrefixedFormula.nomAOccurs_iff, hbody, AKTabFormula.nomAOccurs_nomA] at ha
    rcases ha with rfl | rfl
    · exact haS
    · rcases hb with rfl | ⟨_, _, hb'⟩
      · exact haS
      · rcases hb' with rfl | rfl <;> omega
  · simp only [PrefixedFormula.nomAOccurs_iff, hbody, AKTabFormula.nomAOccurs_nomK,
      or_false] at ha
    subst ha; exact haS

private lemma compInv_nomK_mem {a₀ k₀ : ℕ} {pf : PF} (h : compInv a₀ k₀ pf) :
    ∀ k, pf.nomKOccurs k → k = k₀ ∨ k = 1 ∨ k = 2 := by
  intro k hk
  rcases h with
    ⟨_, hk0, hbody⟩ | ⟨_, hk0, hbody⟩ | ⟨_, hk0, hbody⟩ | ⟨_, hk0, hbody⟩ |
    ⟨_, hk2, hbody⟩ | ⟨_, hk2, hbody⟩ | ⟨b, _, hkS, hbody, _⟩ | ⟨_, hkS, hbody⟩
  · rcases hbody with hbody | hbody | hbody | hbody | hbody <;>
      simp [PrefixedFormula.nomKOccurs_iff, hk0, hbody, meRootBody] at hk <;> omega
  · simp [PrefixedFormula.nomKOccurs_iff, hk0, hbody] at hk; omega
  · simp [PrefixedFormula.nomKOccurs_iff, hk0, hbody] at hk; omega
  · simp [PrefixedFormula.nomKOccurs_iff, hk0, hbody] at hk; omega
  · simp [PrefixedFormula.nomKOccurs_iff, hk2, hbody] at hk; omega
  · simp [PrefixedFormula.nomKOccurs_iff, hk2, hbody] at hk; omega
  · simp only [PrefixedFormula.nomKOccurs_iff, hbody, AKTabFormula.nomKOccurs_nomA,
      or_false] at hk
    subst hk; exact hkS
  · simp only [PrefixedFormula.nomKOccurs_iff, hbody, AKTabFormula.nomKOccurs_nomK] at hk
    rcases hk with rfl | rfl <;> exact hkS

private lemma compInv_open {a₀ k₀ : ℕ} : ¬ SetClosed {pf | compInv a₀ k₀ pf} := by
  rw [setClosed_iff]
  rintro (⟨a, k, l, p, h1, h2⟩ | ⟨a, b, k, p, h1, _⟩ |
    ⟨a, b, k, l, _, h2⟩ | ⟨a, b, k, l, _, h2⟩)
  · have ha2 : a = 2 := by
      rcases h1 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
        ⟨ha, _, _⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
      · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · exact ha
      · simp at hb
      · simp at hb
      · simp at hb
    have ha1 : a = 1 := by
      rcases h2 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
        ⟨_, _, hb⟩ | ⟨ha, _, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
      · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · exact ha
      · simp at hb
      · simp at hb
    omega
  · rcases h1 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
      ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
    · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
  · rcases h2 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
      ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
    · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
  · rcases h2 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
      ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
    · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb
    · simp at hb

private lemma compInv_step {a₀ k₀ : ℕ} (hk01 : k₀ ≠ 1) {hist : List TE} {past : List RK}
    {r : RK} {b : Bool} {added : List TE}
    (hInv : ∀ e ∈ hist, compInv a₀ k₀ e.formula)
    (hPrem : r.PremisesValid hist past)
    (hChild : r.childEntries b = some added) :
    ∀ e ∈ added, compInv a₀ k₀ e.formula := by
  cases r with
  | refA a k =>
      cases b
      · simp only [RuleKind.childEntries_refA_false, Option.some.injEq] at hChild; subst hChild
        intro e he; simp only [List.mem_singleton] at he; subst he
        have ha := hPrem.1
        rw [nomAOccursInEntries_iff] at ha
        rcases ha with ⟨e1, he1, hocc1⟩
        have hk := hPrem.2
        rw [nomKOccursInEntries_iff] at hk
        rcases hk with ⟨e2, he2, hocc2⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a, compInv_nomA_mem (hInv e1 he1) a hocc1,
            compInv_nomK_mem (hInv e2 he2) k hocc2, rfl, Or.inl rfl⟩))))))
      · simp only [RuleKind.childEntries_refA_true] at hChild; cases hChild
  | refK a k =>
      cases b
      · simp only [RuleKind.childEntries_refK_false, Option.some.injEq] at hChild; subst hChild
        intro e he; simp only [List.mem_singleton] at he; subst he
        have ha := hPrem.1
        rw [nomAOccursInEntries_iff] at ha
        rcases ha with ⟨e1, he1, hocc1⟩
        have hk := hPrem.2
        rw [nomKOccursInEntries_iff] at hk
        rcases hk with ⟨e2, he2, hocc2⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨compInv_nomA_mem (hInv e1 he1) a hocc1,
            compInv_nomK_mem (hInv e2 he2) k hocc2, rfl⟩))))))
      · simp only [RuleKind.childEntries_refK_true] at hChild; cases hChild
  | negNeg a k φ =>
      have h1 := hInv _ hPrem
      rcases h1 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
        ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
      · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
  | and a k φ ψ =>
      have h1 := hInv _ hPrem
      cases b
      · simp only [RuleKind.childEntries_and_false, Option.some.injEq] at hChild; subst hChild
        rcases h1 with ⟨ha0, hk0, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
          ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
        · rcases hb with hb | hb | hb | hb | hb
          · simp only [meRootBody, AKTabFormula.and.injEq] at hb
            rcases hb with ⟨rfl, rfl⟩
            intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact Or.inl ⟨ha0, hk0, Or.inr (Or.inl rfl)⟩
            · exact Or.inl ⟨ha0, hk0, Or.inr (Or.inr (Or.inl rfl))⟩
          · simp at hb
          · simp only [AKTabFormula.and.injEq] at hb
            rcases hb with ⟨rfl, rfl⟩
            intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact Or.inl ⟨ha0, hk0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
            · exact Or.inl ⟨ha0, hk0, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
          · simp at hb
          · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
      · simp only [RuleKind.childEntries_and_true] at hChild; cases hChild
  | or a k φ ψ =>
      have h1 := hInv _ hPrem
      rcases h1 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
        ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
      · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
  | diaA a k φ d =>
      have h1 := hInv _ hPrem.1
      rcases h1 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
        ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
      · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
  | diaK a k φ l =>
      have h1 := hInv _ hPrem.1
      rcases h1 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
        ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
      · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
  | boxA a d k φ =>
      have h1 := hInv _ hPrem.1
      rcases h1 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
        ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
      · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
  | boxK a k l φ =>
      have h1 := hInv _ hPrem.1
      rcases h1 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
        ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
      · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
      · simp at hb
  | atA a d k φ =>
      have h1 := hInv _ hPrem
      cases b
      · simp only [RuleKind.childEntries_atA_false, Option.some.injEq] at hChild; subst hChild
        intro e he; simp only [List.mem_singleton] at he; subst he
        rcases h1 with ⟨_, hk0, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
          ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
        · rcases hb with hb | hb | hb | hb | hb
          · simp [meRootBody] at hb
          · simp only [AKTabFormula.atA.injEq] at hb
            rcases hb with ⟨rfl, rfl⟩
            exact Or.inr (Or.inl ⟨rfl, hk0, rfl⟩)
          · simp at hb
          · simp only [AKTabFormula.atA.injEq] at hb
            rcases hb with ⟨rfl, rfl⟩
            exact Or.inr (Or.inr (Or.inl ⟨rfl, hk0, rfl⟩))
          · simp only [AKTabFormula.atA.injEq] at hb
            rcases hb with ⟨rfl, rfl⟩
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hk0, rfl⟩)))
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
      · simp only [RuleKind.childEntries_atA_true] at hChild; cases hChild
  | atK a k l φ =>
      have h1 := hInv _ hPrem
      cases b
      · simp only [RuleKind.childEntries_atK_false, Option.some.injEq] at hChild; subst hChild
        intro e he; simp only [List.mem_singleton] at he; subst he
        rcases h1 with ⟨_, _, hb⟩ | ⟨ha1, _, hb⟩ | ⟨ha2, _, hb⟩ | ⟨ha1, _, hb⟩ |
          ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
        · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
        · simp only [AKTabFormula.atK.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨2, Or.inr (Or.inl ha1), Or.inr (Or.inl rfl), rfl,
              Or.inr ⟨rfl, Or.inl ha1, Or.inr rfl⟩⟩))))))
        · simp only [AKTabFormula.atK.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, rfl, rfl⟩))))
        · simp only [AKTabFormula.atK.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, rfl, rfl⟩)))))
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
      · simp only [RuleKind.childEntries_atK_true] at hChild; cases hChild
  | idA a d k φ =>
      have h1 := hInv _ hPrem.1
      have h2 := hInv _ hPrem.2
      cases b
      · simp only [RuleKind.childEntries_idA_false, Option.some.injEq] at hChild; subst hChild
        intro e he; simp only [List.mem_singleton] at he; subst he
        rcases h2 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
          ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨c, _, _, hb, hc⟩ | ⟨_, _, hb⟩
        · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp only [AKTabFormula.nomA.injEq] at hb
          subst hb
          rcases hc with rfl | ⟨hk1, ha12, hd12⟩
          · exact h1
          · rcases h1 with ⟨_, hk0, _⟩ | ⟨_, hk0, _⟩ | ⟨_, hk0, _⟩ | ⟨_, hk0, _⟩ |
              ⟨_, hk2, _⟩ | ⟨_, hk2, _⟩ | ⟨c', _, _, hbody', hc'⟩ | ⟨_, _, hbody'⟩
            · exact absurd (hk0.symm.trans hk1) hk01
            · exact absurd (hk0.symm.trans hk1) hk01
            · exact absurd (hk0.symm.trans hk1) hk01
            · exact absurd (hk0.symm.trans hk1) hk01
            · exact absurd (hk2.symm.trans hk1) (by decide)
            · exact absurd (hk2.symm.trans hk1) (by decide)
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨c', ?_, Or.inr (Or.inl hk1), hbody', Or.inr ⟨hk1, hd12, ?_⟩⟩))))))
              · rcases hd12 with rfl | rfl <;> simp
              · rcases hc' with rfl | ⟨_, _, hc12⟩
                · exact ha12
                · exact hc12
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨?_, Or.inr (Or.inl hk1), hbody'⟩))))))
              rcases hd12 with rfl | rfl <;> simp
        · simp at hb
      · simp only [RuleKind.childEntries_idA_true] at hChild; cases hChild
  | idK a k l φ =>
      have h1 := hInv _ hPrem.1
      have h2 := hInv _ hPrem.2
      cases b
      · simp only [RuleKind.childEntries_idK_false, Option.some.injEq] at hChild; subst hChild
        intro e he; simp only [List.mem_singleton] at he; subst he
        rcases h2 with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ |
          ⟨_, _, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb⟩
        · rcases hb with hb | hb | hb | hb | hb <;> simp [meRootBody] at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp at hb
        · simp only [AKTabFormula.nomK.injEq] at hb
          subst hb
          exact h1
      · simp only [RuleKind.childEntries_idK_true] at hChild; cases hChild

private lemma tableau_exists_branch {root : PF} (T : Tableau root) : Nonempty T.Branch := by
  classical
  have hFalseSome : ∀ r : RK, (r.childEntries false).isSome := by
    intro r; cases r <;> rfl
  by_cases hStop : ∃ n : ℕ, T.ruleAt (Tableau.revPrefix (fun _ => false) n) = none
  · let n := Nat.find hStop
    have hNone : T.ruleAt (Tableau.revPrefix (fun _ => false) n) = none := Nat.find_spec hStop
    have hReach : ∀ m ≤ n,
        (pathState root T.ruleAt (Tableau.revPrefix (fun _ => false) m)).isSome := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
          have hlt : m < n := Nat.lt_of_succ_le hm
          obtain ⟨⟨hist, past⟩, hp⟩ := Option.isSome_iff_exists.1 (ih (Nat.le_of_lt hlt))
          have hne : T.ruleAt (Tableau.revPrefix (fun _ => false) m) ≠ none :=
            Nat.find_min hStop hlt
          obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hne
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hFalseSome r)
          simp [Tableau.revPrefix_succ, pathState_cons, hp, hr, hc]
    exact ⟨.finite (Tableau.revPrefix (fun _ => false) n)
      ((Tableau.isLeaf_iff T _).2 ⟨hReach n (le_refl _), hNone⟩)⟩
  · push Not at hStop
    have hReach : ∀ m : ℕ,
        (pathState root T.ruleAt (Tableau.revPrefix (fun _ => false) m)).isSome := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
          obtain ⟨⟨hist, past⟩, hp⟩ := Option.isSome_iff_exists.1 ih
          obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (hStop m)
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hFalseSome r)
          simp [Tableau.revPrefix_succ, pathState_cons, hp, hr, hc]
    exact ⟨.infinite (fun _ => false) hReach⟩

/-- **Refutation of Theorem 5.14** (`main.tex:716-718`): the tableau calculus
$\mathbf{T}_{\mathrm{AK}}$ is incomplete for the class of all AK models; specifically,
$\varphi = \neg(@_1 @_1 2 \land @_2 @_2 p_0 \land @_1 @_2 \neg p_0)$ is valid in all AK models yet
not provable in $\mathbf{T}_{\mathrm{AK}}$. -/
theorem disproof_thm_5_14 :
    ∃ φ : AKFormula ℕ ℕ ℕ ℕ, ValidAK φ ∧ ¬ Provable φ := by
  refine ⟨compSourceFormula, ?_, ?_⟩
  · rw [validAK_iff]
    intro M x y
    simp only [compSourceFormula, AKModel.satisfies_neg, AKModel.satisfies_and,
      AKModel.satisfies_atA, AKModel.satisfies_atK, AKModel.satisfies_nomA,
      AKModel.satisfies_varA]
    rintro ⟨h12, h2, h1⟩
    rw [h12] at h1
    exact h1 h2
  · rw [provable_iff]
    rintro ⟨a₀, k₀, hfa, hfk, T, hClosed⟩
    have hk01 : k₀ ≠ 1 := by
      intro hEq
      apply hfk
      simp [compSourceFormula, hEq]
    have hEqBody : toNNFNeg compSourceFormula = meRootBody := by
      simp [compSourceFormula, meRootBody]
    have hPathInv : ∀ p hist past,
        pathState ⟨a₀, k₀, toNNFNeg compSourceFormula⟩ T.ruleAt p = some (hist, past) →
        ∀ e ∈ hist, compInv a₀ k₀ e.formula := by
      intro p
      induction p with
      | nil =>
          intro hist past hp e he
          simp only [pathState_nil, Option.some.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          simp only [List.mem_singleton] at he
          subst he
          exact Or.inl ⟨rfl, rfl, Or.inl hEqBody⟩
      | cons b rest ih =>
          intro hist past hp e he
          rw [pathState_cons] at hp
          cases hpre : pathState ⟨a₀, k₀, toNNFNeg compSourceFormula⟩ T.ruleAt rest with
          | none => simp [hpre] at hp
          | some st =>
              rw [hpre] at hp
              rcases st with ⟨h', p'⟩
              cases hr : T.ruleAt rest with
              | none => simp [hr] at hp
              | some r =>
                  rw [hr] at hp
                  cases hc : r.childEntries b with
                  | none => simp [hc] at hp
                  | some added =>
                      dsimp only at hp
                      rw [hc] at hp
                      simp only [Option.some.injEq] at hp
                      rcases hp with ⟨rfl, _⟩
                      have hInvPrev := ih h' p' hpre
                      have hApp := T.step_valid rest h' p' r hpre hr
                      rw [RuleKind.applicable_iff] at hApp
                      rcases List.mem_append.1 he with hOld | hNew
                      · exact hInvPrev e hOld
                      · exact compInv_step hk01 hInvPrev hApp.2.1 hc e hNew
    obtain ⟨Θ⟩ := tableau_exists_branch T
    rw [Tableau.isClosed_iff] at hClosed
    have hΘClosed : SetClosed Θ.formulas := (Tableau.Branch.isClosed_iff Θ).1 (hClosed Θ)
    have hSub : Θ.formulas ⊆ {pf | compInv a₀ k₀ pf} := by
      intro pf hpf
      rw [Tableau.Branch.mem_formulas_iff] at hpf
      rcases hpf with ⟨e, he, rfl⟩
      cases Θ with
      | finite p _ =>
          rw [Tableau.Branch.mem_entries_finite] at he
          rcases he with ⟨hist, past, hp, he'⟩
          exact hPathInv p hist past hp e he'
      | infinite β _ =>
          rw [Tableau.Branch.mem_entries_infinite] at he
          rcases he with ⟨n, hist, past, hp, he'⟩
          exact hPathInv (Tableau.revPrefix β n) hist past hp e he'
    exact compInv_open (setClosed_mono hSub hΘClosed)

/-- Direct negation of **Theorem 5.14** (`main.tex:716-718`): it is false that every valid
$\mathcal{L}_{\mathrm{AK}}$-formula is provable in $\mathbf{T}_{\mathrm{AK}}$. -/
theorem not_thm_5_14 : ¬ ∀ φ : AKFormula ℕ ℕ ℕ ℕ, ValidAK φ → Provable φ := by
  intro h
  rcases disproof_thm_5_14 with ⟨φ, hVal, hNotProv⟩
  exact hNotProv (h φ hVal)

end

end Papers.arxiv_2405_13398
