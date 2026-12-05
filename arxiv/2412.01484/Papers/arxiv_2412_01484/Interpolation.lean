module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Michał Zawidzki,
   "Definite Descriptions and Hybrid Tense Logic", arXiv:2412.01484 (v1),
   https://arxiv.org/abs/2412.01484v1, DOI: https://doi.org/10.1007/s11229-023-04319-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01484.BiasedOnePremise
public import Papers.arxiv_2412_01484.BiasedTwoPremise
public import Papers.arxiv_2412_01484.BiasedFreshPremise
public import Papers.arxiv_2412_01484.BiasedIotaRules
public import Papers.arxiv_2412_01484.Completeness

/-!
# Constructive Craig Interpolation for $\mathscr{TC}'(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$

This module completes the constructive proof of the Craig Interpolation Theorem for the repaired
tableau calculus
$\mathscr{TC}'(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$ with $@_{\bm{j}}\bot/\bot$
(`CalculusVariant.tchflkPrimeAtBot`), together with its extension to elementary frame classes
definable by nominal-free pure hybrid sentences (`\label{sec::Completeness}` and
`\label{sec::Interpolation}`).

## Main declarations

- `Papers.arxiv_2412_01484.biasedInterp_of_closedTab`: bottom-up constructive extraction of a
  biased interpolant from any closed `tchflkPrimeAtBot` tableau on a biased split `(L, R)`.
- `Papers.arxiv_2412_01484.craig_interpolation_of_closedTab`: constructive Craig interpolant
  extraction from any closed `tchflkPrimeAtBot` tableau starting at
  $\{@_{\bm{j}}\varphi, \neg@_{\bm{j}}\psi\}$ with $\bm{j} \notin \mathrm{NOM}(\varphi) \cup
  \mathrm{NOM}(\psi)$.
- `craig_interpolation`: Craig Interpolation Theorem for arbitrary `NoFreeBinders` formulas over
  an infinite nominal
  vocabulary.
- `Papers.arxiv_2412_01484.craig_interpolation_sentence`: sentence specialization of Craig
  interpolation.
- `Papers.arxiv_2412_01484.Form.IsPureHybrid`, `Papers.arxiv_2412_01484.FrameClass`,
  `Papers.arxiv_2412_01484.completeness_frameClass`,
  `Papers.arxiv_2412_01484.craig_interpolation_frameClass`: completeness and Craig interpolation
  extensions to frame classes definable by finitely many nominal-free pure hybrid sentences.

## Source correspondence

- `main.tex`: constructive biased-tableau Craig interpolation and pure-hybrid
  frame-class extensions.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

/-! ### Biased Tableau Interpolant Extraction -/

section BiasedExtraction

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

private lemma noFreeBinders_eq_of_isFreeOrCons {b₁ b₂ : ObjAtom Cons}
    (hb₁ : b₁.isFreeOrCons = true) (hb₂ : b₂.isFreeOrCons = true) :
    (.eq b₁ b₂ : Form Pred Cons Nom).NoFreeBinders := by
  have hbvar : ∀ b : ObjAtom Cons, b.isFreeOrCons = true → b.bvarSet = ∅ := by
    intro b hb
    cases b with
    | fvar _ | cons _ => simp
    | bvar _ => simp at hb
  rw [Form.noFreeBinders_iff]
  simp [hbvar b₁ hb₁, hbvar b₂ hb₂]

private lemma noFreeBinders_neq_of_isFreeOrCons {b₁ b₂ : ObjAtom Cons}
    (hb₁ : b₁.isFreeOrCons = true) (hb₂ : b₂.isFreeOrCons = true) :
    (.neq b₁ b₂ : Form Pred Cons Nom).NoFreeBinders := by
  have hbvar : ∀ b : ObjAtom Cons, b.isFreeOrCons = true → b.bvarSet = ∅ := by
    intro b hb
    cases b with
    | fvar _ | cons _ => simp
    | bvar _ => simp at hb
  rw [Form.noFreeBinders_iff]
  simp [hbvar b₁ hb₁, hbvar b₂ hb₂]

private lemma noFreeBinders_tenseIota_of_sub {x : ℕ} {φ : Form Pred Cons Nom}
    (hb : φ.freeBVars = ∅) (ht : φ.freeTVars ⊆ {x}) :
    (.tenseIota x φ : Form Pred Cons Nom).NoFreeBinders := by
  rw [Form.noFreeBinders_iff]
  simp [hb, Set.sdiff_eq_empty.mpr ht]

private lemma isBiasedBranch_union_left_singleton {L R : Set (Form Pred Cons Nom)}
    (hBR : IsBiasedBranch L R) {γ : Form Pred Cons Nom}
    (hnfb : γ.NoFreeBinders) (hbf : IsBranchForm γ) :
    IsBiasedBranch (L ∪ {γ}) R :=
  isBiasedBranch_union_left hBR fun _ h ↦ by
    rcases Set.mem_singleton_iff.mp h with rfl; exact ⟨hnfb, hbf⟩

private lemma isBiasedBranch_union_right_singleton {L R : Set (Form Pred Cons Nom)}
    (hBR : IsBiasedBranch L R) {δ : Form Pred Cons Nom}
    (hnfb : δ.NoFreeBinders) (hbf : IsBranchForm δ) :
    IsBiasedBranch L (R ∪ {δ}) :=
  isBiasedBranch_union_right hBR fun _ h ↦ by
    rcases Set.mem_singleton_iff.mp h with rfl; exact ⟨hnfb, hbf⟩

private lemma isBiasedBranch_union_left_pair {L R : Set (Form Pred Cons Nom)}
    (hBR : IsBiasedBranch L R) {γ₁ γ₂ : Form Pred Cons Nom}
    (hn1 : γ₁.NoFreeBinders) (hb1 : IsBranchForm γ₁)
    (hn2 : γ₂.NoFreeBinders) (hb2 : IsBranchForm γ₂) :
    IsBiasedBranch (L ∪ {γ₁, γ₂}) R :=
  isBiasedBranch_union_left hBR fun _ h ↦ by
    rcases h with rfl | rfl
    · exact ⟨hn1, hb1⟩
    · exact ⟨hn2, hb2⟩

private lemma isBiasedBranch_union_right_pair {L R : Set (Form Pred Cons Nom)}
    (hBR : IsBiasedBranch L R) {δ₁ δ₂ : Form Pred Cons Nom}
    (hn1 : δ₁.NoFreeBinders) (hb1 : IsBranchForm δ₁)
    (hn2 : δ₂.NoFreeBinders) (hb2 : IsBranchForm δ₂) :
    IsBiasedBranch L (R ∪ {δ₁, δ₂}) :=
  isBiasedBranch_union_right hBR fun _ h ↦ by
    rcases h with rfl | rfl
    · exact ⟨hn1, hb1⟩
    · exact ⟨hn2, hb2⟩

private lemma biased_mem_nfb {L R : Set (Form Pred Cons Nom)} (hBR : IsBiasedBranch L R)
    {φ : Form Pred Cons Nom} (h : φ ∈ L ∪ R) :
    (φ ∈ L ∧ φ.NoFreeBinders ∧ IsBranchForm φ) ∨
      (φ ∈ R ∧ φ.NoFreeBinders ∧ IsBranchForm φ) :=
  h.elim (fun hL ↦ .inl ⟨hL, hBR.mem_left hL⟩) (fun hR ↦ .inr ⟨hR, hBR.mem_right hR⟩)

/-- Constructive bottom-up extraction of a biased Craig interpolant from any closed
`tchflkPrimeAtBot` tableau on a biased branch split `(L, R)`. -/
theorem biasedInterp_of_closedTab {B : Set (Form Pred Cons Nom)}
    (hclosed : ClosedTab .tchflkPrimeAtBot B) :
    ∀ {L R : Set (Form Pred Cons Nom)}, L ∪ R = B → IsBiasedBranch L R →
      ∃ χ : Form Pred Cons Nom, IsBiasedInterp.{u, v, w, u₁, u₂} L R χ := by
  classical
  induction hclosed with
  | closed B hbot =>
    intro L R hEq _
    subst hEq
    rcases hbot with hL | hR
    · exact ⟨.bot, biasedInterp_bot_left hL⟩
    · exact ⟨.top, biasedInterp_bot_right hR⟩
  | step B cs hstep _ ih =>
    intro L R hEq hBR
    have stepL {C : Set (Form Pred Cons Nom)} (hC : C ∈ cs)
        (hInv : IsBiasedBranch (L ∪ C) R) :
        ∃ χ : Form Pred Cons Nom, IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ C) R χ :=
      ih C hC (hEq ▸ Set.union_right_comm L C R) hInv
    have stepR {C : Set (Form Pred Cons Nom)} (hC : C ∈ cs)
        (hInv : IsBiasedBranch L (R ∪ C)) :
        ∃ χ : Form Pred Cons Nom, IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ C) χ :=
      ih C hC (hEq ▸ (Set.union_assoc L R C).symm) hInv
    subst hEq
    cases hstep with
    | close φ h₁ h₂ =>
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact ⟨.bot, biasedInterp_close_ll h₁ h₂⟩
      · exact ⟨φ, biasedInterp_close_lr hBR h₁ h₂⟩
      · exact ⟨.neg φ, biasedInterp_close_rl hBR h₁ h₂⟩
      · exact ⟨.top, biasedInterp_close_rr h₁ h₂⟩
    | closeAt j _ h₁ =>
      rcases h₁ with h₁ | h₁
      · exact ⟨.bot, biasedInterp_closeAt_left h₁⟩
      · exact ⟨.top, biasedInterp_closeAt_right h₁⟩
    | negElim j φ h₁ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have hn := noFreeBinders_neg_atNom_of_nfb (j := j)
          (noFreeBinders_neg_mp (noFreeBinders_atNom_mp hnfb))
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.negAtNom j φ)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negElim_left hL hχ⟩
      · have hn := noFreeBinders_neg_atNom_of_nfb (j := j)
          (noFreeBinders_neg_mp (noFreeBinders_atNom_mp hnfb))
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.negAtNom j φ)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negElim_right hR hχ⟩
    | negNeg j φ h₁ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have hn := noFreeBinders_atNom_of_nfb (j := j)
          (noFreeBinders_neg_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb)))
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.atNom j φ)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negNeg_left hL hχ⟩
      · have hn := noFreeBinders_atNom_of_nfb (j := j)
          (noFreeBinders_neg_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb)))
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.atNom j φ)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negNeg_right hR hχ⟩
    | conj j φ ψ h₁ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have h0 := noFreeBinders_atNom_mp hnfb
        have hφ := noFreeBinders_atNom_of_nfb (j := j) (noFreeBinders_and_left h0)
        have hψ := noFreeBinders_atNom_of_nfb (j := j) (noFreeBinders_and_right h0)
        rcases stepL (by simp)
            (isBiasedBranch_union_left_pair hBR hφ (.atNom j φ) hψ (.atNom j ψ)) with ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_conj_left hL hχ⟩
      · have h0 := noFreeBinders_atNom_mp hnfb
        have hφ := noFreeBinders_atNom_of_nfb (j := j) (noFreeBinders_and_left h0)
        have hψ := noFreeBinders_atNom_of_nfb (j := j) (noFreeBinders_and_right h0)
        rcases stepR (by simp)
            (isBiasedBranch_union_right_pair hBR hφ (.atNom j φ) hψ (.atNom j ψ)) with ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_conj_right hR hχ⟩
    | negConj j φ ψ h₁ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have h0 := noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb)
        have hφ := noFreeBinders_neg_atNom_of_nfb (j := j) (noFreeBinders_and_left h0)
        have hψ := noFreeBinders_neg_atNom_of_nfb (j := j) (noFreeBinders_and_right h0)
        rcases stepL (by simp)
            (isBiasedBranch_union_left_singleton hBR hφ (.negAtNom j φ)) with ⟨χ₁, hχ₁⟩
        rcases stepL (by simp)
            (isBiasedBranch_union_left_singleton hBR hψ (.negAtNom j ψ)) with ⟨χ₂, hχ₂⟩
        exact ⟨χ₁.or χ₂, biasedInterp_negConj_left hL hχ₁ hχ₂⟩
      · have h0 := noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb)
        have hφ := noFreeBinders_neg_atNom_of_nfb (j := j) (noFreeBinders_and_left h0)
        have hψ := noFreeBinders_neg_atNom_of_nfb (j := j) (noFreeBinders_and_right h0)
        rcases stepR (by simp)
            (isBiasedBranch_union_right_singleton hBR hφ (.negAtNom j φ)) with ⟨χ₁, hχ₁⟩
        rcases stepR (by simp)
            (isBiasedBranch_union_right_singleton hBR hψ (.negAtNom j ψ)) with ⟨χ₂, hχ₂⟩
        exact ⟨χ₁.and χ₂, biasedInterp_negConj_right hR hχ₁ hχ₂⟩
    | ex j x a φ h₁ ha =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have ⟨hfb, hft⟩ := noFreeBinders_ex_mp (noFreeBinders_atNom_mp hnfb)
        have hn := noFreeBinders_atNom_substBVar (j := j) (b := .fvar a) (by simp) hfb hft
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_ex_left hL ha hχ⟩
      · have ⟨hfb, hft⟩ := noFreeBinders_ex_mp (noFreeBinders_atNom_mp hnfb)
        have hn := noFreeBinders_atNom_substBVar (j := j) (b := .fvar a) (by simp) hfb hft
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_ex_right hR ha hχ⟩
    | negEx j x b φ h₁ hb =>
      have hb_fc := mem_branchObjAtoms_isFreeOrCons hb
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have ⟨hfb, hft⟩ := noFreeBinders_ex_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb))
        have hn := noFreeBinders_neg_atNom_substBVar (j := j) hb_fc hfb hft
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.negAtNom j _)) with
          ⟨χ, hχ⟩
        exact biasedInterp_negEx_left hL hb hχ
      · have ⟨hfb, hft⟩ := noFreeBinders_ex_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb))
        have hn := noFreeBinders_neg_atNom_substBVar (j := j) hb_fc hfb hft
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.negAtNom j _)) with
          ⟨χ, hχ⟩
        exact biasedInterp_negEx_right hR hb hχ
    | future j i φ h₁ hi =>
      have hnF : (.atNom j (.future (.tenseAtom (.nom i))) : Form Pred Cons Nom).NoFreeBinders := by
        rw [Form.noFreeBinders_iff]; simp
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have hn := noFreeBinders_atNom_of_nfb (j := i)
          (noFreeBinders_future_mp (noFreeBinders_atNom_mp hnfb))
        rcases stepL (by simp)
            (isBiasedBranch_union_left_pair hBR hnF (.atNom j _) hn (.atNom i φ)) with ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_future_left hL hi hχ⟩
      · have hn := noFreeBinders_atNom_of_nfb (j := i)
          (noFreeBinders_future_mp (noFreeBinders_atNom_mp hnfb))
        rcases stepR (by simp)
            (isBiasedBranch_union_right_pair hBR hnF (.atNom j _) hn (.atNom i φ)) with ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_future_right hR hi hχ⟩
    | negFuture j₁ j₂ φ h₁ h₂ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL₁, hnfb₁, _⟩ | ⟨hR₁, hnfb₁, _⟩
      · have hn := noFreeBinders_neg_atNom_of_nfb (j := j₂)
          (noFreeBinders_future_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb₁)))
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.negAtNom j₂ φ)) with
          ⟨χ, hχ⟩
        rcases h₂ with hL₂ | hR₂
        · exact ⟨χ, biasedInterp_negFuture_ll hL₁ hL₂ hχ⟩
        · exact biasedInterp_negFuture_lr hL₁ hR₂ hχ
      · have hn := noFreeBinders_neg_atNom_of_nfb (j := j₂)
          (noFreeBinders_future_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb₁)))
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.negAtNom j₂ φ)) with
          ⟨χ, hχ⟩
        rcases h₂ with hL₂ | hR₂
        · exact biasedInterp_negFuture_rl hR₁ hL₂ hχ
        · exact ⟨χ, biasedInterp_negFuture_rr hR₁ hR₂ hχ⟩
    | past j i φ h₁ hi =>
      have hnP : (.atNom i (.future (.tenseAtom (.nom j))) : Form Pred Cons Nom).NoFreeBinders := by
        rw [Form.noFreeBinders_iff]; simp
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have hn := noFreeBinders_atNom_of_nfb (j := i)
          (noFreeBinders_past_mp (noFreeBinders_atNom_mp hnfb))
        rcases stepL (by simp)
            (isBiasedBranch_union_left_pair hBR hnP (.atNom i _) hn (.atNom i φ)) with ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_past_left hL hi hχ⟩
      · have hn := noFreeBinders_atNom_of_nfb (j := i)
          (noFreeBinders_past_mp (noFreeBinders_atNom_mp hnfb))
        rcases stepR (by simp)
            (isBiasedBranch_union_right_pair hBR hnP (.atNom i _) hn (.atNom i φ)) with ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_past_right hR hi hχ⟩
    | negPast j₁ j₂ φ h₁ h₂ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL₁, hnfb₁, _⟩ | ⟨hR₁, hnfb₁, _⟩
      · have hn := noFreeBinders_neg_atNom_of_nfb (j := j₂)
          (noFreeBinders_past_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb₁)))
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.negAtNom j₂ φ)) with
          ⟨χ, hχ⟩
        rcases h₂ with hL₂ | hR₂
        · exact ⟨χ, biasedInterp_negPast_ll hL₁ hL₂ hχ⟩
        · exact biasedInterp_negPast_lr hL₁ hR₂ hχ
      · have hn := noFreeBinders_neg_atNom_of_nfb (j := j₂)
          (noFreeBinders_past_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb₁)))
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.negAtNom j₂ φ)) with
          ⟨χ, hχ⟩
        rcases h₂ with hL₂ | hR₂
        · exact biasedInterp_negPast_rl hR₁ hL₂ hχ
        · exact ⟨χ, biasedInterp_negPast_rr hR₁ hR₂ hχ⟩
    | gl j₁ j₂ φ h₁ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have hn := noFreeBinders_atNom_mp hnfb
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.atNom j₂ φ)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_gl_left hL hχ⟩
      · have hn := noFreeBinders_atNom_mp hnfb
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.atNom j₂ φ)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_gl_right hR hχ⟩
    | negGl j₁ j₂ φ h₁ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have hn := noFreeBinders_neg_atNom_of_nfb (j := j₂)
          (noFreeBinders_atNom_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb)))
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.negAtNom j₂ φ)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negGl_left hL hχ⟩
      · have hn := noFreeBinders_neg_atNom_of_nfb (j := j₂)
          (noFreeBinders_atNom_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb)))
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.negAtNom j₂ φ)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negGl_right hR hχ⟩
    | refJ j hj =>
      have hn : (.atNom j (.tenseAtom (.nom j)) : Form Pred Cons Nom).NoFreeBinders := by
        rw [Form.noFreeBinders_iff]; simp
      rcases mem_branchNoms_union.mp hj with hjL | hjR
      · rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_refJ_left hjL hχ⟩
      · rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_refJ_right hjR hχ⟩
    | nomRule j₁ j₂ φ h₁ h₂ =>
      rcases biased_mem_nfb hBR h₂ with ⟨hL₂, hnfb₂, _⟩ | ⟨hR₂, hnfb₂, _⟩
      · have hn := noFreeBinders_atNom_of_nfb (j := j₂) (noFreeBinders_atNom_mp hnfb₂)
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.atNom j₂ φ)) with
          ⟨χ, hχ⟩
        rcases h₁ with hL₁ | hR₁
        · exact ⟨χ, biasedInterp_nomRule_ll hL₁ hL₂ hχ⟩
        · exact biasedInterp_nomRule_rl hR₁ hL₂ hχ
      · have hn := noFreeBinders_atNom_of_nfb (j := j₂) (noFreeBinders_atNom_mp hnfb₂)
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.atNom j₂ φ)) with
          ⟨χ, hχ⟩
        rcases h₁ with hL₁ | hR₁
        · exact biasedInterp_nomRule_lr hL₁ hR₂ hχ
        · exact ⟨χ, biasedInterp_nomRule_rr hR₁ hR₂ hχ⟩
    | bridge j₁ j₂ j₃ h₁ h₂ =>
      have hn : (.atNom j₃ (.future (.tenseAtom (.nom j₂))) :
          Form Pred Cons Nom).NoFreeBinders := by
        rw [Form.noFreeBinders_iff]; simp
      rcases h₂ with hL₂ | hR₂
      · rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.atNom j₃ _)) with
          ⟨χ, hχ⟩
        rcases h₁ with hL₁ | hR₁
        · exact ⟨χ, biasedInterp_bridge_ll hL₁ hL₂ hχ⟩
        · exact biasedInterp_bridge_rl hR₁ hL₂ hχ
      · rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.atNom j₃ _)) with
          ⟨χ, hχ⟩
        rcases h₁ with hL₁ | hR₁
        · exact biasedInterp_bridge_lr hL₁ hR₂ hχ
        · exact ⟨χ, biasedInterp_bridge_rr hR₁ hR₂ hχ⟩
    | down j x φ h₁ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have ⟨hb, ht⟩ := noFreeBinders_down_mp (noFreeBinders_atNom_mp hnfb)
        have hn := noFreeBinders_atNom_substTVar_nom (j := j) (k := j) hb ht
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_down_left hL hχ⟩
      · have ⟨hb, ht⟩ := noFreeBinders_down_mp (noFreeBinders_atNom_mp hnfb)
        have hn := noFreeBinders_atNom_substTVar_nom (j := j) (k := j) hb ht
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_down_right hR hχ⟩
    | negDown j x φ h₁ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have ⟨hb, ht⟩ := noFreeBinders_down_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb))
        have hn := noFreeBinders_neg_atNom_substTVar_nom (j := j) (k := j) hb ht
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.negAtNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negDown_left hL hχ⟩
      · have ⟨hb, ht⟩ := noFreeBinders_down_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb))
        have hn := noFreeBinders_neg_atNom_substTVar_nom (j := j) (k := j) hb ht
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.negAtNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negDown_right hR hχ⟩
    | eqRule j b₁ b₂ h₁ hb₁ hb₂ =>
      have hn := noFreeBinders_eq_of_isFreeOrCons (Pred := Pred) (Nom := Nom) hb₁ hb₂
      rcases h₁ with hL | hR
      · rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.eq b₁ b₂)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_eqRule_left hL hχ⟩
      · rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.eq b₁ b₂)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_eqRule_right hR hχ⟩
    | negEq j b₁ b₂ h₁ hb₁ hb₂ =>
      have hn := noFreeBinders_neq_of_isFreeOrCons (Pred := Pred) (Nom := Nom) hb₁ hb₂
      rcases h₁ with hL | hR
      · rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.neq b₁ b₂)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negEq_left hL hχ⟩
      · rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.neq b₁ b₂)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negEq_right hR hχ⟩
    | iota1O j x y a ψ φ h₁ ha =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have h0 := noFreeBinders_atNom_mp hnfb
        have ⟨hψb, hψt⟩ := noFreeBinders_lambdaIota_left h0
        have ⟨hφb, hφt⟩ := noFreeBinders_lambdaIota_right h0
        have hnφ := noFreeBinders_atNom_substBVar (j := j) (b := .fvar a) (by simp) hφb hφt
        have hnψ := noFreeBinders_atNom_substBVar (j := j) (b := .fvar a) (by simp) hψb hψt
        rcases stepL (by simp)
            (isBiasedBranch_union_left_pair hBR hnφ (.atNom j _) hnψ (.atNom j _)) with ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_iota1O_left hL ha hχ⟩
      · have h0 := noFreeBinders_atNom_mp hnfb
        have ⟨hψb, hψt⟩ := noFreeBinders_lambdaIota_left h0
        have ⟨hφb, hφt⟩ := noFreeBinders_lambdaIota_right h0
        have hnφ := noFreeBinders_atNom_substBVar (j := j) (b := .fvar a) (by simp) hφb hφt
        have hnψ := noFreeBinders_atNom_substBVar (j := j) (b := .fvar a) (by simp) hψb hψt
        rcases stepR (by simp)
            (isBiasedBranch_union_right_pair hBR hnφ (.atNom j _) hnψ (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_iota1O_right hR ha hχ⟩
    | iota2O _ _ _ _ _ _ _ hv _ _ _ _ _ => cases hv
    | iota2OPrime j x y b₁ b₂ ψ φ _ h₁ hb₁ hb₂ =>
      have hb₁_fc := mem_branchObjAtoms_isFreeOrCons hb₁
      have hb₂_fc := mem_branchObjAtoms_isFreeOrCons hb₂
      have heq := noFreeBinders_eq_of_isFreeOrCons (Pred := Pred) (Nom := Nom) hb₁_fc hb₂_fc
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have ⟨hφb, hφt⟩ := noFreeBinders_lambdaIota_right (noFreeBinders_atNom_mp hnfb)
        have hn1 := noFreeBinders_neg_atNom_substBVar (j := j) hb₁_fc hφb hφt
        have hn2 := noFreeBinders_neg_atNom_substBVar (j := j) hb₂_fc hφb hφt
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn1 (.negAtNom j _)) with
          ⟨χ₁, hχ₁⟩
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn2 (.negAtNom j _)) with
          ⟨χ₂, hχ₂⟩
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR heq (.eq b₁ b₂)) with
          ⟨χ₃, hχ₃⟩
        exact biasedInterp_iota2OPrime_left hL hb₁ hb₂ hχ₁ hχ₂ hχ₃
      · have ⟨hφb, hφt⟩ := noFreeBinders_lambdaIota_right (noFreeBinders_atNom_mp hnfb)
        have hn1 := noFreeBinders_neg_atNom_substBVar (j := j) hb₁_fc hφb hφt
        have hn2 := noFreeBinders_neg_atNom_substBVar (j := j) hb₂_fc hφb hφt
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn1 (.negAtNom j _)) with
          ⟨χ₁, hχ₁⟩
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn2 (.negAtNom j _)) with
          ⟨χ₂, hχ₂⟩
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR heq (.eq b₁ b₂)) with
          ⟨χ₃, hχ₃⟩
        exact biasedInterp_iota2OPrime_right hR hb₁ hb₂ hχ₁ hχ₂ hχ₃
    | negIotaO j x y a b ψ φ h₁ hb ha =>
      have hb_fc := mem_branchObjAtoms_isFreeOrCons hb
      have hneq := noFreeBinders_neq_of_isFreeOrCons (Pred := Pred) (Nom := Nom)
        (b₁ := .fvar a) (ObjAtom.isFreeOrCons_fvar a) hb_fc
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have h0 := noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb)
        have ⟨hψb, hψt⟩ := noFreeBinders_lambdaIota_left h0
        have ⟨hφb, hφt⟩ := noFreeBinders_lambdaIota_right h0
        have hn1 := noFreeBinders_neg_atNom_substBVar (j := j) hb_fc hψb hψt
        have hn2 := noFreeBinders_neg_atNom_substBVar (j := j) hb_fc hφb hφt
        have hn3 := noFreeBinders_atNom_substBVar (j := j) (b := .fvar a) (by simp) hφb hφt
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn1 (.negAtNom j _)) with
          ⟨χ₁, hχ₁⟩
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn2 (.negAtNom j _)) with
          ⟨χ₂, hχ₂⟩
        rcases stepL (by simp)
            (isBiasedBranch_union_left_pair hBR hn3 (.atNom j _) hneq (.neq (.fvar a) b)) with
          ⟨χ₃, hχ₃⟩
        exact biasedInterp_negIotaO_left hL hb ha hχ₁ hχ₂ hχ₃
      · have h0 := noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb)
        have ⟨hψb, hψt⟩ := noFreeBinders_lambdaIota_left h0
        have ⟨hφb, hφt⟩ := noFreeBinders_lambdaIota_right h0
        have hn1 := noFreeBinders_neg_atNom_substBVar (j := j) hb_fc hψb hψt
        have hn2 := noFreeBinders_neg_atNom_substBVar (j := j) hb_fc hφb hφt
        have hn3 := noFreeBinders_atNom_substBVar (j := j) (b := .fvar a) (by simp) hφb hφt
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn1 (.negAtNom j _)) with
          ⟨χ₁, hχ₁⟩
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn2 (.negAtNom j _)) with
          ⟨χ₂, hχ₂⟩
        rcases stepR (by simp)
            (isBiasedBranch_union_right_pair hBR hn3 (.atNom j _) hneq (.neq (.fvar a) b)) with
          ⟨χ₃, hχ₃⟩
        exact biasedInterp_negIotaO_right hR hb ha hχ₁ hχ₂ hχ₃
    | iota1T j x φ h₁ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have ⟨hb, ht⟩ := noFreeBinders_tenseIota_mp (noFreeBinders_atNom_mp hnfb)
        have hn := noFreeBinders_atNom_substTVar_nom (j := j) (k := j) hb ht
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_iota1T_left hL hχ⟩
      · have ⟨hb, ht⟩ := noFreeBinders_tenseIota_mp (noFreeBinders_atNom_mp hnfb)
        have hn := noFreeBinders_atNom_substTVar_nom (j := j) (k := j) hb ht
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_iota1T_right hR hχ⟩
    | iota2T _ _ _ _ hv _ _ _ => cases hv
    | iota2TPrime j₁ j₂ x φ _ h₁ hj₂ =>
      have hnJ : (.atNom j₁ (.tenseAtom (.nom j₂)) : Form Pred Cons Nom).NoFreeBinders := by
        rw [Form.noFreeBinders_iff]; simp
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have ⟨hb, ht⟩ := noFreeBinders_tenseIota_mp (noFreeBinders_atNom_mp hnfb)
        have hn := noFreeBinders_neg_atNom_substTVar_nom (j := j₂) (k := j₂) hb ht
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.negAtNom j₂ _)) with
          ⟨χ₁, hχ₁⟩
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hnJ (.atNom j₁ _)) with
          ⟨χ₂, hχ₂⟩
        exact biasedInterp_iota2TPrime_left hL hj₂ hχ₁ hχ₂
      · have ⟨hb, ht⟩ := noFreeBinders_tenseIota_mp (noFreeBinders_atNom_mp hnfb)
        have hn := noFreeBinders_neg_atNom_substTVar_nom (j := j₂) (k := j₂) hb ht
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.negAtNom j₂ _)) with
          ⟨χ₁, hχ₁⟩
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hnJ (.atNom j₁ _)) with
          ⟨χ₂, hχ₂⟩
        exact biasedInterp_iota2TPrime_right hR hj₂ hχ₁ hχ₂
    | negIotaT j i x φ h₁ hi =>
      have hnJ : (.neg (.atNom j (.tenseAtom (.nom i))) :
          Form Pred Cons Nom).NoFreeBinders := by
        rw [Form.noFreeBinders_iff]; simp
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have ⟨hb, ht⟩ :=
          noFreeBinders_tenseIota_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb))
        have hn1 := noFreeBinders_neg_atNom_substTVar_nom (j := j) (k := j) hb ht
        have hn2 := noFreeBinders_atNom_substTVar_nom (j := i) (k := i) hb ht
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn1 (.negAtNom j _)) with
          ⟨χ₁, hχ₁⟩
        rcases stepL (by simp)
            (isBiasedBranch_union_left_pair hBR hn2 (.atNom i _) hnJ (.negAtNom j _)) with
          ⟨χ₂, hχ₂⟩
        exact ⟨_, biasedInterp_negIotaT_left hL hi hχ₁ hχ₂⟩
      · have ⟨hb, ht⟩ :=
          noFreeBinders_tenseIota_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb))
        have hn1 := noFreeBinders_neg_atNom_substTVar_nom (j := j) (k := j) hb ht
        have hn2 := noFreeBinders_atNom_substTVar_nom (j := i) (k := i) hb ht
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn1 (.negAtNom j _)) with
          ⟨χ₁, hχ₁⟩
        rcases stepR (by simp)
            (isBiasedBranch_union_right_pair hBR hn2 (.atNom i _) hnJ (.negAtNom j _)) with
          ⟨χ₂, hχ₂⟩
        exact ⟨_, biasedInterp_negIotaT_right hR hi hχ₁ hχ₂⟩
    | atIotaT j i x φ ψ h₁ hi =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have h0 := noFreeBinders_atNom_mp hnfb
        have ⟨hb, ht⟩ := noFreeBinders_atIota_left h0
        have hn1 := noFreeBinders_atNom_of_nfb (j := i) (noFreeBinders_tenseIota_of_sub hb ht)
        have hn2 := noFreeBinders_atNom_of_nfb (j := i) (noFreeBinders_atIota_right h0)
        rcases stepL (by simp)
            (isBiasedBranch_union_left_pair hBR hn1 (.atNom i _) hn2 (.atNom i ψ)) with ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_atIotaT_left hL hi hχ⟩
      · have h0 := noFreeBinders_atNom_mp hnfb
        have ⟨hb, ht⟩ := noFreeBinders_atIota_left h0
        have hn1 := noFreeBinders_atNom_of_nfb (j := i) (noFreeBinders_tenseIota_of_sub hb ht)
        have hn2 := noFreeBinders_atNom_of_nfb (j := i) (noFreeBinders_atIota_right h0)
        rcases stepR (by simp)
            (isBiasedBranch_union_right_pair hBR hn1 (.atNom i _) hn2 (.atNom i ψ)) with ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_atIotaT_right hR hi hχ⟩
    | negAtIotaT j₁ j₂ x φ ψ h₁ hj₂ =>
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have h0 := noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb)
        have ⟨hb, ht⟩ := noFreeBinders_atIota_left h0
        have hn1 := noFreeBinders_neg_atNom_of_nfb (j := j₂) (noFreeBinders_tenseIota_of_sub hb ht)
        have hn2 := noFreeBinders_neg_atNom_of_nfb (j := j₂) (noFreeBinders_atIota_right h0)
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn1 (.negAtNom j₂ _)) with
          ⟨χ₁, hχ₁⟩
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn2 (.negAtNom j₂ ψ)) with
          ⟨χ₂, hχ₂⟩
        exact biasedInterp_negAtIotaT_left hL hj₂ hχ₁ hχ₂
      · have h0 := noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb)
        have ⟨hb, ht⟩ := noFreeBinders_atIota_left h0
        have hn1 := noFreeBinders_neg_atNom_of_nfb (j := j₂) (noFreeBinders_tenseIota_of_sub hb ht)
        have hn2 := noFreeBinders_neg_atNom_of_nfb (j := j₂) (noFreeBinders_atIota_right h0)
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn1 (.negAtNom j₂ _)) with
          ⟨χ₁, hχ₁⟩
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn2 (.negAtNom j₂ ψ)) with
          ⟨χ₂, hχ₂⟩
        exact biasedInterp_negAtIotaT_right hR hj₂ hχ₁ hχ₂
    | lambdaRule j x b ψ h₁ hb =>
      have hb_fc := mem_branchObjAtoms_isFreeOrCons hb
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have ⟨hfb, hft⟩ := noFreeBinders_lambdaAtom_mp (noFreeBinders_atNom_mp hnfb)
        have hn := noFreeBinders_atNom_substBVar (j := j) hb_fc hfb hft
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_lambdaRule_left hL hb hχ⟩
      · have ⟨hfb, hft⟩ := noFreeBinders_lambdaAtom_mp (noFreeBinders_atNom_mp hnfb)
        have hn := noFreeBinders_atNom_substBVar (j := j) hb_fc hfb hft
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.atNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_lambdaRule_right hR hb hχ⟩
    | negLambda j x b ψ h₁ hb =>
      have hb_fc := mem_branchObjAtoms_isFreeOrCons hb
      rcases biased_mem_nfb hBR h₁ with ⟨hL, hnfb, _⟩ | ⟨hR, hnfb, _⟩
      · have ⟨hfb, hft⟩ :=
          noFreeBinders_lambdaAtom_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb))
        have hn := noFreeBinders_neg_atNom_substBVar (j := j) hb_fc hfb hft
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.negAtNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negLambda_left hL hb hχ⟩
      · have ⟨hfb, hft⟩ :=
          noFreeBinders_lambdaAtom_mp (noFreeBinders_atNom_mp (noFreeBinders_neg_mp hnfb))
        have hn := noFreeBinders_neg_atNom_substBVar (j := j) hb_fc hfb hft
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.negAtNom j _)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_negLambda_right hR hb hχ⟩
    | refObj b hb =>
      have hb_fc := mem_branchObjAtoms_isFreeOrCons hb
      have hn := noFreeBinders_eq_of_isFreeOrCons (Pred := Pred) (Nom := Nom) hb_fc hb_fc
      rcases mem_branchObjAtoms_union.mp hb with hbL | hbR
      · rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn (.eq b b)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_refObj_left hbL hχ⟩
      · rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn (.eq b b)) with
          ⟨χ, hχ⟩
        exact ⟨χ, biasedInterp_refObj_right hbR hχ⟩
    | replRule b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl =>
      have hb₁_fc := mem_branchObjAtoms_isFreeOrCons hb₁
      have hb₂_fc := mem_branchObjAtoms_isFreeOrCons hb₂
      rcases biased_mem_nfb hBR h₁ with ⟨hL₁, hnfb₁, hbf₁⟩ | ⟨hR₁, hnfb₁, hbf₁⟩
      · have hn := hrepl.noFreeBinders hb₁_fc hb₂_fc hnfb₁
        have hbf := hbf₁.of_isObjRepl hrepl
        rcases stepL (by simp) (isBiasedBranch_union_left_singleton hBR hn hbf) with ⟨χ, hχ⟩
        rcases h₂ with hL₂ | hR₂
        · exact ⟨χ, biasedInterp_replRule_ll hL₁ hL₂ hb₁ hb₂ hrepl hχ⟩
        · exact biasedInterp_replRule_lr hL₁ hR₂ hb₁ hb₂ hrepl hχ
      · have hn := hrepl.noFreeBinders hb₁_fc hb₂_fc hnfb₁
        have hbf := hbf₁.of_isObjRepl hrepl
        rcases stepR (by simp) (isBiasedBranch_union_right_singleton hBR hn hbf) with ⟨χ, hχ⟩
        rcases h₂ with hL₂ | hR₂
        · exact biasedInterp_replRule_rl hR₁ hL₂ hb₁ hb₂ hrepl hχ
        · exact ⟨χ, biasedInterp_replRule_rr hR₁ hR₂ hb₁ hb₂ hrepl hχ⟩
    | ned a ha =>
      have hn := noFreeBinders_eq_of_isFreeOrCons (Pred := Pred) (Cons := Cons) (Nom := Nom)
        (b₁ := .fvar a) (b₂ := .fvar a) (by simp) (by simp)
      rcases stepL (by simp)
          (isBiasedBranch_union_left_singleton hBR hn (.eq (.fvar a) (.fvar a))) with ⟨χ, hχ⟩
      exact ⟨χ, biasedInterp_ned ha hχ⟩
    | cut _ hc => cases hc

end BiasedExtraction

/-! ### Craig Interpolation Theorem -/

section CraigInterpolation

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Constructive Craig interpolant extraction from any closed `tchflkPrimeAtBot` tableau
starting at $\{@_{\bm{j}}\varphi, \neg@_{\bm{j}}\psi\}$ with
$\bm{j} \notin \mathrm{NOM}(\varphi) \cup \mathrm{NOM}(\psi)$. -/
theorem craig_interpolation_of_closedTab {φ ψ : Form Pred Cons Nom}
    (hφ : φ.NoFreeBinders) (hψ : ψ.NoFreeBinders)
    {j : Nom} (hjφ : j ∉ φ.noms) (hjψ : j ∉ ψ.noms)
    (hclosed : ClosedTab .tchflkPrimeAtBot {.atNom j φ, .neg (.atNom j ψ)}) :
    ∃ χ : Form Pred Cons Nom,
      χ.NoFreeBinders ∧
      χ.preds ⊆ φ.preds ∩ ψ.preds ∧
      χ.consSet ⊆ φ.consSet ∩ ψ.consSet ∧
      χ.fvars ⊆ φ.fvars ∩ ψ.fvars ∧
      χ.noms ⊆ φ.noms ∩ ψ.noms ∧
      Valid.{u, v, w, u₁, u₂} (φ.imp χ) ∧
      Valid.{u, v, w, u₁, u₂} (χ.imp ψ) := by
  classical
  let L : Set (Form Pred Cons Nom) := {.atNom j φ}
  let R : Set (Form Pred Cons Nom) := {.neg (.atNom j ψ)}
  have hEq : L ∪ R = {.atNom j φ, .neg (.atNom j ψ)} := by
    ext θ; simp [L, R, or_comm]
  have hBR : IsBiasedBranch L R := by
    rw [isBiasedBranch_iff]
    refine ⟨fun γ hγ ↦ ?_, fun δ hδ ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hγ with rfl
      exact ⟨noFreeBinders_atNom_of_nfb hφ, .atNom j φ⟩
    · rcases Set.mem_singleton_iff.mp hδ with rfl
      exact ⟨noFreeBinders_neg_atNom_of_nfb hψ, .negAtNom j ψ⟩
  rcases biasedInterp_of_closedTab.{u, v, w, u₁, u₂} hclosed hEq hBR with ⟨χ₀, hχ₀⟩
  refine ⟨bindDownNom j χ₀, bindDownNom_noFreeBinders j hχ₀.noFreeBinders, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bindDownNom_preds]
    intro p hp
    have h0 := hχ₀.preds_subset hp
    have hL : BranchPreds L = φ.preds := by ext q; simp [L]
    have hR : BranchPreds R = ψ.preds := by ext q; simp [R]
    rwa [hL, hR] at h0
  · rw [bindDownNom_consSet]
    intro c hc
    have h0 := hχ₀.consSet_subset hc
    have hL : BranchCons L = φ.consSet := by ext d; simp [L]
    have hR : BranchCons R = ψ.consSet := by ext d; simp [R]
    rwa [hL, hR] at h0
  · rw [bindDownNom_fvars]
    intro a ha
    have h0 := hχ₀.fvars_subset ha
    have hL : BranchFVars L = φ.fvars := by ext b; simp [L]
    have hR : BranchFVars R = ψ.fvars := by ext b; simp [R]
    rwa [hL, hR] at h0
  · intro k hk
    have hs := bindDownNom_noms_subset j χ₀ hk
    have h0 := hχ₀.noms_subset hs.1
    have hL : BranchNoms L = insert j φ.noms := by ext m; simp [L]
    have hR : BranchNoms R = insert j ψ.noms := by ext m; simp [R]
    rw [hL, hR] at h0
    exact ⟨h0.1.resolve_left hs.2, h0.2.resolve_left hs.2⟩
  · rw [valid_iff]
    intro M val t
    rw [sat_imp, sat_bindDownNom]
    intro hsatφ
    refine hχ₀.left_entails (M.withNom j t) t val fun γ hγ ↦ ?_
    rcases Set.mem_singleton_iff.mp hγ with rfl
    exact (sat_atAtom (M.withNom j t) t val (.nom j) φ).mpr
      (by
        rw [evalTenseAtom_nom (M.withNom j t) val j, TenseModel.withNom_interpNom_self]
        exact (sat_withNom_of_notMem hjφ).mpr hsatφ)
  · rw [valid_iff]
    intro M val t
    rw [sat_imp, sat_bindDownNom]
    intro hsatχ
    have hnr := hχ₀.right_refutes (M.withNom j t) t val hsatχ
    have hψ' : Sat (M.withNom j t) t val ψ := by
      by_contra hnot
      refine hnr fun δ hδ ↦ ?_
      rcases Set.mem_singleton_iff.mp hδ with rfl
      exact (sat_neg (M.withNom j t) t val (.atNom j ψ)).mpr fun hsat ↦ by
        have h1 := (sat_atAtom (M.withNom j t) t val (.nom j) ψ).mp hsat
        rw [evalTenseAtom_nom (M.withNom j t) val j, TenseModel.withNom_interpNom_self] at h1
        exact hnot h1
    exact (sat_withNom_of_notMem hjψ).mp hψ'

/-- Craig Interpolation Theorem: if $\varphi \to \psi$ is valid
over `NoFreeBinders` formulas in a signature with infinitely many nominals, then there exists a
`NoFreeBinders` interpolant $\chi$ in the shared signature of $\varphi$ and $\psi$ such that both
$\varphi \to \chi$ and $\chi \to \psi$ are valid. -/
theorem craig_interpolation [Infinite Nom] {φ ψ : Form Pred Cons Nom}
    (hφ : φ.NoFreeBinders) (hψ : ψ.NoFreeBinders)
    (hvalid : Valid.{u, v, w, u₁, u₂} (φ.imp ψ)) :
    ∃ χ : Form Pred Cons Nom,
      χ.NoFreeBinders ∧
      χ.preds ⊆ φ.preds ∩ ψ.preds ∧
      χ.consSet ⊆ φ.consSet ∩ ψ.consSet ∧
      χ.fvars ⊆ φ.fvars ∩ ψ.fvars ∧
      χ.noms ⊆ φ.noms ∩ ψ.noms ∧
      Valid.{u, v, w, u₁, u₂} (φ.imp χ) ∧
      Valid.{u, v, w, u₁, u₂} (χ.imp ψ) := by
  classical
  rcases Infinite.exists_notMem_finset (φ.finite_noms.union ψ.finite_noms).toFinset with ⟨j, hj⟩
  have hjφ : j ∉ φ.noms := fun hm ↦ hj (by simp [hm])
  have hjψ : j ∉ ψ.noms := fun hm ↦ hj (by simp [hm])
  exact craig_interpolation_of_closedTab hφ hψ hjφ hjψ
    (closedTab_tchflkPrimeAtBot_imp hφ hψ hvalid j)

/-- Craig Interpolation Theorem specialized to sentences
(`IsSentence`): if $\varphi \to \psi$ is valid for sentences $\varphi, \psi$, then there exists
a sentence interpolant $\chi$ in their shared vocabulary (`preds`, `consSet`, `noms`) such that
$\varphi \to \chi$ and $\chi \to \psi$ are valid. -/
theorem craig_interpolation_sentence [Infinite Nom] {φ ψ : Form Pred Cons Nom}
    (hφ : φ.IsSentence) (hψ : ψ.IsSentence)
    (hvalid : Valid.{u, v, w, u₁, u₂} (φ.imp ψ)) :
    ∃ χ : Form Pred Cons Nom,
      χ.IsSentence ∧
      χ.preds ⊆ φ.preds ∩ ψ.preds ∧
      χ.consSet ⊆ φ.consSet ∩ ψ.consSet ∧
      χ.noms ⊆ φ.noms ∩ ψ.noms ∧
      Valid.{u, v, w, u₁, u₂} (φ.imp χ) ∧
      Valid.{u, v, w, u₁, u₂} (χ.imp ψ) := by
  rcases craig_interpolation hφ.noFreeBinders hψ.noFreeBinders hvalid with
    ⟨χ, hnfb, hp, hc, hf, hn, h1, h2⟩
  rw [Form.isSentence_iff] at hφ
  rw [Form.noFreeBinders_iff] at hnfb
  have hf_empty : χ.fvars = ∅ := by
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have hm := (hf ha).1
    rw [hφ.2.2] at hm
    exact hm
  refine ⟨χ, ?_, hp, hc, hn, h1, h2⟩
  rw [Form.isSentence_iff]
  exact ⟨hnfb.1, hnfb.2, hf_empty⟩

end CraigInterpolation

/-! ### Extensions to Pure Hybrid Frame Classes -/

section PureFrameExtensions

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- A formula is a nominal-free pure hybrid sentence if it has no free binders and mentions no
predicates, individual constants, free object variables, or nominals. -/
def Form.IsPureHybrid (α : Form Pred Cons Nom) : Prop :=
  α.NoFreeBinders ∧ α.preds = ∅ ∧ α.consSet = ∅ ∧ α.fvars = ∅ ∧ α.noms = ∅

/-- Frame validity of $\alpha$ on a tense frame $F$. -/
def FrameValid (F : TenseFrame.{u₁, u₂}) (α : Form Pred Cons Nom) : Prop :=
  ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom),
    M.frame = F → ∀ (v : Assignment M.frame) (t : M.frame.Time), Sat M t v α

/-- Semantic validity of $\varphi$ across a class of tense frames $K$. -/
def ValidOnFrames (K : Set TenseFrame.{u₁, u₂}) (φ : Form Pred Cons Nom) : Prop :=
  ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom),
    M.frame ∈ K → ∀ (v : Assignment M.frame) (t : M.frame.Time), Sat M t v φ

/-- Elementary frame class defined by a set `Ax` of hybrid axioms. -/
def FrameClass (Ax : Set (Form Pred Cons Nom)) : Set TenseFrame.{u₁, u₂} :=
  {F | ∀ α ∈ Ax, FrameValid.{u, v, w, u₁, u₂} F α}

/-- Universal world quantification $\mathsf{A}_{\bm{x}} @_{\bm{x}} \alpha$: holds at a world iff
$\alpha$ holds globally across all worlds of the model. -/
noncomputable def pureGlobalBox (α : Form Pred Cons Nom) : Form Pred Cons Nom :=
  Form.univWorld 0 (.atAtom (.tvar 0) α)

/-- Conjunction of `pureGlobalBox α` over a finite axiom list `Ax`. -/
noncomputable def pureAxConj : List (Form Pred Cons Nom) → Form Pred Cons Nom
  | [] => .top
  | α :: Ax => .and (pureGlobalBox α) (pureAxConj Ax)

private lemma pureGlobalBox_noFreeBinders {α : Form Pred Cons Nom} (hα : α.NoFreeBinders) :
    (pureGlobalBox α).NoFreeBinders := by
  rw [Form.noFreeBinders_iff] at hα
  exact NoFreeBinders.univWorld (by simp [hα.1]) (by simp [hα.2])

private lemma pureGlobalBox_preds (α : Form Pred Cons Nom) :
    (pureGlobalBox α).preds = α.preds := by
  simp [pureGlobalBox, preds_univWorld]

private lemma pureGlobalBox_consSet (α : Form Pred Cons Nom) :
    (pureGlobalBox α).consSet = α.consSet := by
  simp [pureGlobalBox, consSet_univWorld]

private lemma pureGlobalBox_fvars (α : Form Pred Cons Nom) :
    (pureGlobalBox α).fvars = α.fvars := by
  simp [pureGlobalBox, fvars_univWorld]

private lemma pureGlobalBox_noms (α : Form Pred Cons Nom) :
    (pureGlobalBox α).noms = α.noms := by
  simp [pureGlobalBox, noms_univWorld]

private lemma pureAxConj_noFreeBinders {Ax : List (Form Pred Cons Nom)}
    (hAx : ∀ α ∈ Ax, α.IsPureHybrid) : (pureAxConj Ax).NoFreeBinders := by
  induction Ax with
  | nil => simp [pureAxConj]
  | cons α Ax ih =>
    have hn1 := pureGlobalBox_noFreeBinders (hAx α (by simp)).1
    have hn2 := ih fun β hβ ↦ hAx β (by simp [hβ])
    rw [pureAxConj, Form.noFreeBinders_iff] at *
    simp [hn1.1, hn1.2, hn2.1, hn2.2]

private lemma pureAxConj_preds {Ax : List (Form Pred Cons Nom)}
    (hAx : ∀ α ∈ Ax, α.IsPureHybrid) : (pureAxConj Ax).preds = ∅ := by
  induction Ax with
  | nil => simp [pureAxConj]
  | cons α Ax ih =>
    simp [pureAxConj, pureGlobalBox_preds, (hAx α (by simp)).2.1,
      ih fun β hβ ↦ hAx β (by simp [hβ])]

private lemma pureAxConj_consSet {Ax : List (Form Pred Cons Nom)}
    (hAx : ∀ α ∈ Ax, α.IsPureHybrid) : (pureAxConj Ax).consSet = ∅ := by
  induction Ax with
  | nil => simp [pureAxConj]
  | cons α Ax ih =>
    simp [pureAxConj, pureGlobalBox_consSet, (hAx α (by simp)).2.2.1,
      ih fun β hβ ↦ hAx β (by simp [hβ])]

private lemma pureAxConj_fvars {Ax : List (Form Pred Cons Nom)}
    (hAx : ∀ α ∈ Ax, α.IsPureHybrid) : (pureAxConj Ax).fvars = ∅ := by
  induction Ax with
  | nil => simp [pureAxConj]
  | cons α Ax ih =>
    simp [pureAxConj, pureGlobalBox_fvars, (hAx α (by simp)).2.2.2.1,
      ih fun β hβ ↦ hAx β (by simp [hβ])]

private lemma pureAxConj_noms {Ax : List (Form Pred Cons Nom)}
    (hAx : ∀ α ∈ Ax, α.IsPureHybrid) : (pureAxConj Ax).noms = ∅ := by
  induction Ax with
  | nil => simp [pureAxConj]
  | cons α Ax ih =>
    simp [pureAxConj, pureGlobalBox_noms, (hAx α (by simp)).2.2.2.2,
      ih fun β hβ ↦ hAx β (by simp [hβ])]

private lemma sat_pureGlobalBox_iff {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {α : Form Pred Cons Nom}
    (hα : α.NoFreeBinders) :
    Sat M t v (pureGlobalBox α) ↔ ∀ s : M.frame.Time, Sat M s v α := by
  rw [Form.noFreeBinders_iff] at hα
  rw [pureGlobalBox, sat_univWorld]
  refine forall_congr' fun s ↦ ?_
  rw [sat_atAtom, evalTenseAtom_tvar, Assignment.updateTVar_tvarVal_self]
  exact sat_updateTVar_of_notMem (by simp [hα.2])

private lemma sat_pure_same_frame {M₁ M₂ : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    (hframe : M₁.frame = M₂.frame) {t₁ : M₁.frame.Time} {t₂ : M₂.frame.Time}
    (ht : HEq t₁ t₂) (v₁ : Assignment M₁.frame) (v₂ : Assignment M₂.frame)
    {α : Form Pred Cons Nom} (hα : α.IsPureHybrid) :
    Sat M₁ t₁ v₁ α ↔ Sat M₂ t₂ v₂ α := by
  rcases M₁ with ⟨F, iN1, iC1, iP1⟩
  rcases M₂ with ⟨F₂, iN2, iC2, iP2⟩
  dsimp only at hframe
  subst hframe
  cases ht
  let M₂' : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom :=
    { frame := F, interpNom := iN2, interpCons := iC2, interpPred := iP2 }
  have hm : Sat { frame := F, interpNom := iN1, interpCons := iC1, interpPred := iP1 } t₁ v₁ α ↔
      Sat M₂' t₁ v₁ α :=
    sat_model_coincidence (F := F)
      (fun j hj ↦ by rw [hα.2.2.2.2] at hj; exact absurd hj (Set.notMem_empty _))
      (fun c hc ↦ by rw [hα.2.2.1] at hc; exact absurd hc (Set.notMem_empty _))
      (fun n P hP ↦ by rw [hα.2.1] at hP; exact absurd hP (Set.notMem_empty _))
  have hnfb : α.freeBVars = ∅ ∧ α.freeTVars = ∅ := (Form.noFreeBinders_iff α).mp hα.1
  have ha : Sat M₂' t₁ v₁ α ↔ Sat M₂' t₁ v₂ α :=
    sat_coincidence
      (fun x hx ↦ by rw [hnfb.1] at hx; exact absurd hx (Set.notMem_empty _))
      (fun a ha ↦ by rw [hα.2.2.2.1] at ha; exact absurd ha (Set.notMem_empty _))
      (fun x hx ↦ by rw [hnfb.2] at hx; exact absurd hx (Set.notMem_empty _))
  exact hm.trans ha

private lemma sat_pureAxConj_iff_frameValid {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {Ax : List (Form Pred Cons Nom)}
    (hAx : ∀ α ∈ Ax, α.IsPureHybrid) :
    Sat M t v (pureAxConj Ax) ↔ M.frame ∈ FrameClass.{u, v, w, u₁, u₂} {α | α ∈ Ax} := by
  induction Ax with
  | nil => simp [pureAxConj, FrameClass]
  | cons α Ax ih =>
    rw [pureAxConj, sat_and, sat_pureGlobalBox_iff (hAx α (by simp)).1,
      ih fun β hβ ↦ hAx β (by simp [hβ])]
    constructor
    · rintro ⟨hαsat, hAxsat⟩ β hβ
      simp only [Set.mem_ofPred_eq, List.mem_cons] at hβ
      rcases hβ with rfl | hβ'
      · intro M' hF v' s
        rcases M' with ⟨F', iN', iC', iP'⟩
        dsimp only at hF
        cases hF
        exact (sat_pure_same_frame (M₁ := M)
          (M₂ := { frame := M.frame, interpNom := iN', interpCons := iC', interpPred := iP' })
          rfl (HEq.refl s) v v' (hAx β (by simp))).mp (hαsat s)
      · exact hAxsat β hβ'
    · intro hF
      refine ⟨fun s ↦ hF α (by simp) M rfl v s, fun β hβ ↦ hF β ?_⟩
      simp only [Set.mem_ofPred_eq, List.mem_cons] at hβ ⊢
      exact .inr hβ

/-- Semantic reduction for finite sets of nominal-free pure hybrid sentences: validity on
`FrameClass {α | α ∈ Ax}` coincides with unrestricted validity of `(pureAxConj Ax).imp φ`. -/
theorem validOnFrames_iff_valid_pureAxConj {Ax : List (Form Pred Cons Nom)}
    (hAx : ∀ α ∈ Ax, α.IsPureHybrid) (φ : Form Pred Cons Nom) :
    ValidOnFrames.{u, v, w, u₁, u₂} (FrameClass.{u, v, w, u₁, u₂} {α | α ∈ Ax}) φ ↔
      Valid.{u, v, w, u₁, u₂} ((pureAxConj Ax).imp φ) := by
  rw [ValidOnFrames, valid_iff]
  constructor
  · intro h M v t
    rw [sat_imp, sat_pureAxConj_iff_frameValid hAx]
    intro hF
    exact h M hF v t
  · intro h M hF v t
    have h0 := (sat_imp M t v _ _).mp (h M v t)
    exact h0 ((sat_pureAxConj_iff_frameValid hAx).mpr hF)

/-- Completeness for frame classes defined by finitely many nominal-free pure hybrid sentences:
every `NoFreeBinders` formula valid on `FrameClass {α | α ∈ Ax}` has a cut-free `tchflkPrimeAtBot`
proof relative to `pureAxConj Ax`. -/
theorem completeness_frameClass [Infinite Nom] {Ax : List (Form Pred Cons Nom)}
    (hAx : ∀ α ∈ Ax, α.IsPureHybrid) {φ : Form Pred Cons Nom} (hnfb : φ.NoFreeBinders)
    (hvalid : ValidOnFrames.{u, v, w, u₁, u₂} (FrameClass.{u, v, w, u₁, u₂} {α | α ∈ Ax}) φ) :
    TabProof .tchflkPrimeAtBot ((pureAxConj Ax).imp φ) := by
  have hnfbImp : ((pureAxConj Ax).imp φ).NoFreeBinders := by
    have h1 := pureAxConj_noFreeBinders hAx
    rw [Form.noFreeBinders_iff] at h1 hnfb ⊢
    simp [h1.1, h1.2, hnfb.1, hnfb.2]
  exact completeness_tchflkPrimeAtBot hnfbImp
    ((validOnFrames_iff_valid_pureAxConj hAx φ).mp hvalid)

/-- Craig Interpolation for frame classes defined by finitely many nominal-free pure hybrid
sentences (`\label{sec::Interpolation}`, final remark). -/
theorem craig_interpolation_frameClass [Infinite Nom] {Ax : List (Form Pred Cons Nom)}
    (hAx : ∀ α ∈ Ax, α.IsPureHybrid) {φ ψ : Form Pred Cons Nom}
    (hφ : φ.NoFreeBinders) (hψ : ψ.NoFreeBinders)
    (hvalid : ValidOnFrames.{u, v, w, u₁, u₂} (FrameClass.{u, v, w, u₁, u₂} {α | α ∈ Ax})
      (φ.imp ψ)) :
    ∃ χ : Form Pred Cons Nom,
      χ.NoFreeBinders ∧
      χ.preds ⊆ φ.preds ∩ ψ.preds ∧
      χ.consSet ⊆ φ.consSet ∩ ψ.consSet ∧
      χ.fvars ⊆ φ.fvars ∩ ψ.fvars ∧
      χ.noms ⊆ φ.noms ∩ ψ.noms ∧
      ValidOnFrames.{u, v, w, u₁, u₂} (FrameClass.{u, v, w, u₁, u₂} {α | α ∈ Ax}) (φ.imp χ) ∧
      ValidOnFrames.{u, v, w, u₁, u₂} (FrameClass.{u, v, w, u₁, u₂} {α | α ∈ Ax}) (χ.imp ψ) := by
  have hvalid' : Valid.{u, v, w, u₁, u₂} (((pureAxConj Ax).and φ).imp ψ) := by
    rw [valid_iff]
    intro M v t
    rw [sat_imp, sat_and, sat_pureAxConj_iff_frameValid hAx]
    rintro ⟨hF, hφsat⟩
    exact (sat_imp M t v φ ψ).mp (hvalid M hF v t) hφsat
  have hAxφ : ((pureAxConj Ax).and φ).NoFreeBinders := by
    have h1 := pureAxConj_noFreeBinders hAx
    rw [Form.noFreeBinders_iff] at h1 hφ ⊢
    simp [h1.1, h1.2, hφ.1, hφ.2]
  rcases craig_interpolation hAxφ hψ hvalid' with ⟨χ, hnfb, hp, hc, hf, hn, h1, h2⟩
  refine ⟨χ, hnfb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [pureAxConj_preds hAx] using hp
  · simpa [pureAxConj_consSet hAx] using hc
  · simpa [pureAxConj_fvars hAx] using hf
  · simpa [pureAxConj_noms hAx] using hn
  · intro M hF v t
    rw [sat_imp]
    intro hφsat
    have hax := (sat_pureAxConj_iff_frameValid (M := M) (t := t) (v := v) hAx).mpr hF
    exact (sat_imp M t v _ χ).mp (h1.sat M t v) ((sat_and M t v _ _).mpr ⟨hax, hφsat⟩)
  · intro M _ v t
    exact h2.sat M t v

/-- Hybrid irreflexivity axiom $\downarrow_{\bm{x}} \neg \mathsf{F}\bm{x}$, a canonical non-trivial
nominal-free pure hybrid sentence (`Form.IsPureHybrid`). -/
def irreflPureAxiom : Form Pred Cons Nom :=
  .down 0 (.neg (.future (.tenseAtom (.tvar 0))))

theorem irreflPureAxiom_isPureHybrid : (irreflPureAxiom : Form Pred Cons Nom).IsPureHybrid := by
  refine ⟨?_, by simp [irreflPureAxiom], by simp [irreflPureAxiom],
    by simp [irreflPureAxiom], by simp [irreflPureAxiom]⟩
  rw [Form.noFreeBinders_iff]
  simp [irreflPureAxiom]

theorem frameValid_irreflPureAxiom_iff (F : TenseFrame.{u₁, u₂}) :
    FrameValid.{u, v, w, u₁, u₂} F (irreflPureAxiom : Form Pred Cons Nom) ↔
      ∀ t : F.Time, (t, t) ∉ F.prec := by
  constructor
  · intro h t hself
    let M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom :=
      { frame := F
        interpNom := fun _ ↦ Classical.choice F.nonemptyTime
        interpCons := fun _ ↦ Classical.choice F.nonemptyObj
        interpPred := fun _ _ ↦ ∅ }
    have hsat := h M rfl (Assignment.default F) t
    rw [irreflPureAxiom, sat_down, sat_neg, sat_future] at hsat
    refine hsat ⟨t, hself, ?_⟩
    rw [sat_tenseAtom, evalTenseAtom_tvar, Assignment.updateTVar_tvarVal_self]
  · intro hirr M hF v t
    rw [irreflPureAxiom, sat_down, sat_neg, sat_future]
    rintro ⟨s, hprec, heq⟩
    rw [sat_tenseAtom, evalTenseAtom_tvar, Assignment.updateTVar_tvarVal_self] at heq
    subst heq
    cases hF
    exact hirr s hprec

/-- Non-degenerate joint-hypothesis witness for `completeness_frameClass` and
`craig_interpolation_frameClass` on a non-empty pure-hybrid axiom list `[irreflPureAxiom]` and
non-trivial 2-world/2-object frames, strictly separating `FrameClass` validity from unrestricted
validity. -/
theorem frameClass_irrefl_witness :
    let Ax : List (Form (fun _ : ℕ ↦ ℕ) ℕ ℕ) := [irreflPureAxiom]
    let φ : Form (fun _ : ℕ ↦ ℕ) ℕ ℕ :=
      .and (.and (.tenseAtom (.nom 0)) (.future (.tenseAtom (.nom 1))))
        (.pred (n := 1) 0 (fun _ ↦ .cons 0))
    let ψ : Form (fun _ : ℕ ↦ ℕ) ℕ ℕ :=
      .or (.neg (.tenseAtom (.nom 1))) (.pred (n := 1) 1 (fun _ ↦ .cons 1))
    Ax ≠ [] ∧
    (∀ α ∈ Ax, α.IsPureHybrid) ∧
    (FrameClass.{0, 0, 0, 0, 0} {α | α ∈ Ax}).Nonempty ∧
    φ.IsSentence ∧
    ψ.IsSentence ∧
    ValidOnFrames.{0, 0, 0, 0, 0} (FrameClass.{0, 0, 0, 0, 0} {α | α ∈ Ax}) (φ.imp ψ) ∧
    ¬ Valid.{0, 0, 0, 0, 0} (φ.imp ψ) ∧
    (∃ M : TenseModel.{0, 0, 0, 0, 0} (fun _ : ℕ ↦ ℕ) ℕ ℕ,
      M.frame ∈ FrameClass.{0, 0, 0, 0, 0} {α | α ∈ Ax} ∧
      ∃ v t, Sat M t v φ ∧ Sat M t v ψ) ∧
    TabProof .tchflkPrimeAtBot ((pureAxConj Ax).imp (φ.imp ψ)) := by
  intro Ax φ ψ
  have hAx : ∀ α ∈ Ax, α.IsPureHybrid := fun α hα ↦ by
    simp only [Ax, List.mem_singleton] at hα
    subst hα
    exact irreflPureAxiom_isPureHybrid
  have hφ : φ.IsSentence := by rw [Form.isSentence_iff]; simp [φ]
  have hψ : ψ.IsSentence := by rw [Form.isSentence_iff]; simp [ψ]
  let F0 : TenseFrame.{0, 0} :=
    { Time := Fin 2
      Obj := Fin 2
      prec := {(0, 1)}
      nonemptyTime := ⟨0⟩
      nonemptyObj := ⟨0⟩ }
  have hF0 : F0 ∈ FrameClass.{0, 0, 0, 0, 0} {α | α ∈ Ax} := by
    intro α hα
    have hα' : α = irreflPureAxiom := by simpa [Ax] using hα
    subst hα'
    refine (frameValid_irreflPureAxiom_iff F0).mpr fun t ht ↦ ?_
    simp only [F0, Set.mem_singleton_iff, Prod.mk.injEq] at ht
    exact absurd (ht.1.symm.trans ht.2) (by decide)
  have hVal : ValidOnFrames.{0, 0, 0, 0, 0}
      (FrameClass.{0, 0, 0, 0, 0} {α | α ∈ Ax}) (φ.imp ψ) := by
    intro M hM v t
    have hirr : ∀ s : M.frame.Time, (s, s) ∉ M.frame.prec :=
      (frameValid_irreflPureAxiom_iff M.frame).mp (hM irreflPureAxiom (by simp [Ax]))
    rw [sat_imp, sat_and, sat_and, sat_future]
    rintro ⟨⟨ht0, s, hs, h1⟩, _⟩
    rw [sat_tenseAtom, evalTenseAtom_nom] at ht0 h1
    rw [sat_or, sat_neg, sat_tenseAtom, evalTenseAtom_nom]
    left
    intro hteq
    rw [hteq] at hs
    exact hirr (M.interpNom 1) (by simpa [h1] using hs)
  have hNotVal : ¬ Valid.{0, 0, 0, 0, 0} (φ.imp ψ) := by
    intro hvalid
    let Frefl : TenseFrame.{0, 0} :=
      { Time := Unit
        Obj := Unit
        prec := {((), ())}
        nonemptyTime := ⟨()⟩
        nonemptyObj := ⟨()⟩ }
    let Mrefl : TenseModel.{0, 0, 0, 0, 0} (fun _ : ℕ ↦ ℕ) ℕ ℕ :=
      { frame := Frefl
        interpNom := fun _ ↦ ()
        interpCons := fun _ ↦ ()
        interpPred := fun p _ ↦ if p = 0 then Set.univ else ∅ }
    have hsat := (sat_imp Mrefl () (Assignment.default Frefl) φ ψ).mp
      (hvalid.sat Mrefl () (Assignment.default Frefl))
    have hφsat : Sat Mrefl () (Assignment.default Frefl) φ := by
      simp [φ, sat_and, sat_future, sat_tenseAtom, sat_pred, evalTenseAtom_nom, Mrefl, Frefl]
    have hψsat := hsat hφsat
    simp [ψ, sat_or, sat_neg, sat_tenseAtom, sat_pred, evalTenseAtom_nom, Mrefl] at hψsat
  let M0 : TenseModel.{0, 0, 0, 0, 0} (fun _ : ℕ ↦ ℕ) ℕ ℕ :=
    { frame := F0
      interpNom := fun j ↦ if j = 1 then 1 else 0
      interpCons := fun _ ↦ 0
      interpPred := fun _ _ ↦ Set.univ }
  have hSatM0 : ∃ v t, Sat M0 t v φ ∧ Sat M0 t v ψ := by
    refine ⟨Assignment.default F0, 0, ?_, ?_⟩
    · simp [φ, sat_and, sat_future, sat_tenseAtom, sat_pred, evalTenseAtom_nom, M0, F0]
    · simp [ψ, sat_or, sat_neg, sat_tenseAtom, evalTenseAtom_nom, M0]
  have hnfbImp : (φ.imp ψ).NoFreeBinders := by
    have hφn := (Form.noFreeBinders_iff φ).mp hφ.noFreeBinders
    have hψn := (Form.noFreeBinders_iff ψ).mp hψ.noFreeBinders
    rw [Form.noFreeBinders_iff]
    simp [hφn.1, hφn.2, hψn.1, hψn.2]
  exact ⟨List.cons_ne_nil _ _, hAx, ⟨F0, hF0⟩, hφ, hψ, hVal, hNotVal, ⟨M0, hF0, hSatM0⟩,
    completeness_frameClass hAx hnfbImp hVal⟩

end PureFrameExtensions

end Papers.arxiv_2412_01484
