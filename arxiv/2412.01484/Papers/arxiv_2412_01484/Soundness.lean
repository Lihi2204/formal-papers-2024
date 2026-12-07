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

public import Papers.arxiv_2412_01484.TableauRules
public import Papers.arxiv_2412_01484.SubstSemantics

/-!
# Soundness of $\mathscr{TC}(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$ and
$\mathscr{TC}'(\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota})$

This module formalizes Lemma 3 and Theorem 4 of Indrzejczak and Zawidzki (`arXiv:2412.01484v1`),
proving that every
rule of $\mathscr{TC}$, $\mathscr{TC} + (\mathsf{cut})$, and $\mathscr{TC}'$ preserves
satisfiability, and hence every closed tableau proof proves a valid formula.

## Main declarations

- `Papers.arxiv_2412_01484.RuleSound`: semantic soundness of a tableau rule step (whenever the
  branch `B` is simultaneously satisfiable under a model `M`, world `t`, and assignment `v`, there
  exists a conclusion branch `C ∈ cs` such that `B ∪ C` is simultaneously satisfiable).
- `Papers.arxiv_2412_01484.ruleStep_sound`, `Papers.arxiv_2412_01484.ruleStep_sound_onFrame`:
  soundness of all rules (`main.tex:537`, Lemma 3) across all calculus variants.
- `Papers.arxiv_2412_01484.closedTab_unsat`: any branch with a closed tableau is unsatisfiable.
- `Papers.arxiv_2412_01484.tabProof_valid`: Soundness Theorem (`main.tex:569`, Theorem 4).

## Source correspondence

- `main.tex:533-574`: soundness of tableau rules and of the tableau calculus.

## Formalization Notes

- For `(iota2T)`, soundness uses `@_{\bm{j}_2} \varphi[\bm{x}/\bm{j}_2]`
  as the second premise (matching `main.tex:552` and `(\imath_2^t)'` rather than the
  unsubstituted `@_{\bm{j}_2}\varphi` misprinted in `main.tex:363`).
- Soundness holds unconditionally for `B`, `M`, `t`, `v` across all variants including the
  additional single-premise rules `(\imath_2^o)'`, `(\imath_2^t)'`, `@_j ⊥ / ⊥`, and
  `(\mathsf{cut})`.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

section Soundness

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Semantic soundness of a rule step `B / cs`: if `B` is satisfiable, then `B ∪ C` is satisfiable
for some conclusion set `C ∈ cs`. -/
def RuleSound (B : Set (Form Pred Cons Nom)) (cs : List (Set (Form Pred Cons Nom))) : Prop :=
  SetSatisfiable.{u, v, w, u₁, u₂} B → ∃ C ∈ cs, SetSatisfiable.{u, v, w, u₁, u₂} (B ∪ C)

/-- Simultaneous satisfiability of `Γ` on a fixed tense frame `F`. -/
def SetSatisfiableOnFrame (F : TenseFrame.{u₁, u₂}) (Γ : Set (Form Pred Cons Nom)) : Prop :=
  ∃ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
    (v : Assignment M.frame), M.frame = F ∧ ∀ φ ∈ Γ, Sat M t v φ

/-- Frame-preserving semantic soundness of a rule step `B / cs` on a fixed frame `F`. -/
def RuleSoundOnFrame (F : TenseFrame.{u₁, u₂}) (B : Set (Form Pred Cons Nom))
    (cs : List (Set (Form Pred Cons Nom))) : Prop :=
  SetSatisfiableOnFrame.{u, v, w, u₁, u₂} F B →
    ∃ C ∈ cs, SetSatisfiableOnFrame.{u, v, w, u₁, u₂} F (B ∪ C)

lemma ruleSound_iff (B : Set (Form Pred Cons Nom)) (cs : List (Set (Form Pred Cons Nom))) :
    RuleSound.{u, v, w, u₁, u₂} B cs ↔
      (SetSatisfiable.{u, v, w, u₁, u₂} B → ∃ C ∈ cs, SetSatisfiable.{u, v, w, u₁, u₂} (B ∪ C)) :=
  Iff.rfl

lemma setSatisfiableOnFrame_iff (F : TenseFrame.{u₁, u₂}) (Γ : Set (Form Pred Cons Nom)) :
    SetSatisfiableOnFrame.{u, v, w, u₁, u₂} F Γ ↔
      ∃ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
        (v : Assignment M.frame), M.frame = F ∧ ∀ φ ∈ Γ, Sat M t v φ :=
  by rfl

lemma ruleSoundOnFrame_iff (F : TenseFrame.{u₁, u₂}) (B : Set (Form Pred Cons Nom))
    (cs : List (Set (Form Pred Cons Nom))) :
    RuleSoundOnFrame.{u, v, w, u₁, u₂} F B cs ↔
      (SetSatisfiableOnFrame.{u, v, w, u₁, u₂} F B →
        ∃ C ∈ cs, SetSatisfiableOnFrame.{u, v, w, u₁, u₂} F (B ∪ C)) :=
  by rfl

private lemma sat_of_branch {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time}
    {v : Assignment M.frame} {B : Set (Form Pred Cons Nom)}
    (hB : ∀ ψ ∈ B, Sat M t v ψ) {φ : Form Pred Cons Nom} (hφ : φ ∈ B) : Sat M t v φ :=
  hB φ hφ

private lemma union_singleton_sat {F : TenseFrame.{u₁, u₂}}
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} (hF : M.frame = F)
    {t : M.frame.Time} {v : Assignment M.frame} {B : Set (Form Pred Cons Nom)}
    (hB : ∀ ψ ∈ B, Sat M t v ψ) {φ : Form Pred Cons Nom} (hφ : Sat M t v φ) :
    SetSatisfiableOnFrame.{u, v, w, u₁, u₂} F (B ∪ {φ}) :=
  ⟨M, t, v, hF, fun ψ hψ ↦ by
    rcases hψ with hψ | rfl
    · exact hB ψ hψ
    · exact hφ⟩

private lemma union_pair_sat {F : TenseFrame.{u₁, u₂}}
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} (hF : M.frame = F)
    {t : M.frame.Time} {v : Assignment M.frame} {B : Set (Form Pred Cons Nom)}
    (hB : ∀ ψ ∈ B, Sat M t v ψ) {φ₁ φ₂ : Form Pred Cons Nom}
    (h₁ : Sat M t v φ₁) (h₂ : Sat M t v φ₂) :
    SetSatisfiableOnFrame.{u, v, w, u₁, u₂} F (B ∪ {φ₁, φ₂}) :=
  ⟨M, t, v, hF, fun ψ hψ ↦ by
    rcases hψ with hψ | hpair
    · exact hB ψ hψ
    · rcases hpair with rfl | rfl
      · exact h₁
      · exact h₂⟩

private lemma sat_withNom_branch [DecidableEq Nom]
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time}
    {v : Assignment M.frame} {B : Set (Form Pred Cons Nom)}
    (hB : ∀ ψ ∈ B, Sat M t v ψ) {i : Nom} (hi : i ∉ BranchNoms B) (s : M.frame.Time) :
    ∀ ψ ∈ B, Sat (M.withNom i s) t v ψ := by
  intro ψ hψ
  have hni : i ∉ ψ.noms := fun hm ↦ hi (mem_branchNoms_iff.mpr ⟨ψ, hψ, hm⟩)
  exact (sat_withNom_of_notMem hni).mpr (hB ψ hψ)

private lemma sat_updateFVar_branch
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t : M.frame.Time}
    {v : Assignment M.frame} {B : Set (Form Pred Cons Nom)}
    (hB : ∀ ψ ∈ B, Sat M t v ψ) {a : ℕ} (ha : a ∉ BranchFVars B) (o : M.frame.Obj) :
    ∀ ψ ∈ B, Sat M t (v.updateFVar a o) ψ := by
  intro ψ hψ
  have hna : a ∉ ψ.fvars := fun hm ↦ ha (mem_branchFVars_iff.mpr ⟨ψ, hψ, hm⟩)
  exact (sat_updateFVar_of_notMem hna).mpr (hB ψ hψ)

private lemma union_singleton_updateFVar_sat {F : TenseFrame.{u₁, u₂}}
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} (hF : M.frame = F)
    {t : M.frame.Time} {v : Assignment M.frame} {B : Set (Form Pred Cons Nom)}
    (hB : ∀ ψ ∈ B, Sat M t v ψ) {a : ℕ} (ha : a ∉ BranchFVars B) (o : M.frame.Obj)
    {φ : Form Pred Cons Nom} (hφ : Sat M t (v.updateFVar a o) φ) :
    SetSatisfiableOnFrame.{u, v, w, u₁, u₂} F (B ∪ {φ}) :=
  ⟨M, t, v.updateFVar a o, hF, fun ψ hψ ↦ by
    rcases hψ with hψ | rfl
    · exact sat_updateFVar_branch hB ha o ψ hψ
    · exact hφ⟩

private lemma union_pair_updateFVar_sat {F : TenseFrame.{u₁, u₂}}
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} (hF : M.frame = F)
    {t : M.frame.Time} {v : Assignment M.frame} {B : Set (Form Pred Cons Nom)}
    (hB : ∀ ψ ∈ B, Sat M t v ψ) {a : ℕ} (ha : a ∉ BranchFVars B) (o : M.frame.Obj)
    {φ₁ φ₂ : Form Pred Cons Nom}
    (h₁ : Sat M t (v.updateFVar a o) φ₁) (h₂ : Sat M t (v.updateFVar a o) φ₂) :
    SetSatisfiableOnFrame.{u, v, w, u₁, u₂} F (B ∪ {φ₁, φ₂}) :=
  ⟨M, t, v.updateFVar a o, hF, fun ψ hψ ↦ by
    rcases hψ with hψ | hpair
    · exact sat_updateFVar_branch hB ha o ψ hψ
    · rcases hpair with rfl | rfl
      · exact h₁
      · exact h₂⟩

private lemma union_pair_withNom_sat [DecidableEq Nom] {F : TenseFrame.{u₁, u₂}}
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} (hF : M.frame = F)
    {t : M.frame.Time} {v : Assignment M.frame} {B : Set (Form Pred Cons Nom)}
    (hB : ∀ ψ ∈ B, Sat M t v ψ) {i : Nom} (hi : i ∉ BranchNoms B) (s : M.frame.Time)
    {φ₁ φ₂ : Form Pred Cons Nom}
    (h₁ : Sat (M.withNom i s) t v φ₁)
    (h₂ : Sat (M.withNom i s) t v φ₂) :
    SetSatisfiableOnFrame.{u, v, w, u₁, u₂} F (B ∪ {φ₁, φ₂}) :=
  ⟨M.withNom i s, t, v, (M.withNom_frame i s).trans hF, fun ψ hψ ↦ by
    rcases hψ with hψ | hpair
    · exact sat_withNom_branch hB hi s ψ hψ
    · rcases hpair with rfl | rfl
      · exact h₁
      · exact h₂⟩

private lemma withNom_prec_iff [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (i : Nom) (s a b : M.frame.Time) :
    ((a : (M.withNom i s).frame.Time), (b : (M.withNom i s).frame.Time)) ∈
      (M.withNom i s).frame.prec ↔ (a, b) ∈ M.frame.prec := Iff.rfl

private lemma sat_atNom_mpr (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (t : M.frame.Time) (v : Assignment M.frame) (j : Nom) (φ : Form Pred Cons Nom)
    (h : Sat M (M.interpNom j) v φ) : Sat M t v (.atNom j φ) := by
  rw [sat_atAtom, evalTenseAtom_nom]; exact h

private lemma sat_atNom_mp {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j : Nom} {φ : Form Pred Cons Nom}
    (h : Sat M t v (.atNom j φ)) : Sat M (M.interpNom j) v φ := by
  rwa [sat_atAtom, evalTenseAtom_nom] at h

private lemma sat_tenseNom_mpr (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (t : M.frame.Time) (v : Assignment M.frame) (j : Nom) (h : t = M.interpNom j) :
    Sat M t v (.tenseAtom (.nom j)) := by
  rwa [sat_tenseAtom, evalTenseAtom_nom]

private lemma sat_tenseNom_mp {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j : Nom}
    (h : Sat M t v (.tenseAtom (.nom j))) : t = M.interpNom j := by
  rwa [sat_tenseAtom, evalTenseAtom_nom] at h

private lemma sat_withNom_atNom_self [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (i : Nom) (s t : M.frame.Time)
    (v : Assignment M.frame) (φ : Form Pred Cons Nom)
    (h : Sat (M.withNom i s) s v φ) : Sat (M.withNom i s) t v (.atNom i φ) := by
  refine sat_atNom_mpr (M.withNom i s) t v i φ ?_
  rwa [TenseModel.withNom_interpNom_self]

private lemma sat_withNom_atNom_self_mp [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (i : Nom) (s t : M.frame.Time)
    (v : Assignment M.frame) (φ : Form Pred Cons Nom)
    (h : Sat (M.withNom i s) t v (.atNom i φ)) : Sat (M.withNom i s) s v φ := by
  have h' := sat_atNom_mp h
  rwa [TenseModel.withNom_interpNom_self] at h'

private lemma sat_withNom_atNom_ne_mpr [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) {i j : Nom} (hne : j ≠ i)
    (s t : M.frame.Time) (v : Assignment M.frame) (φ : Form Pred Cons Nom)
    (h : Sat (M.withNom i s) (M.interpNom j) v φ) : Sat (M.withNom i s) t v (.atNom j φ) := by
  refine sat_atNom_mpr (M.withNom i s) t v j φ ?_
  rwa [TenseModel.withNom_interpNom_of_ne M hne s]

private lemma sat_withNom_atNom_ne_tenseNom_neg [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) {i j : Nom} (hne : j ≠ i)
    (s t : M.frame.Time) (v : Assignment M.frame) (hneTime : s ≠ M.interpNom j) :
    Sat (M.withNom i s) t v (.neg (.atNom j (.tenseAtom (.nom i)))) :=
  (sat_neg (M.withNom i s) t v _).mpr fun hsat ↦ by
    have h1 := sat_atNom_mp hsat
    have h2 : (M.withNom i s).interpNom j = (M.withNom i s).interpNom i := sat_tenseNom_mp h1
    rw [TenseModel.withNom_interpNom_of_ne M hne s, TenseModel.withNom_interpNom_self] at h2
    exact hneTime h2.symm

private lemma evalObjAtom_updateFVar_self {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    (v : Assignment M.frame) (a : ℕ) (o : M.frame.Obj) :
    evalObjAtom M (v.updateFVar a o) (.fvar a) = o := by
  rw [evalObjAtom_fvar, Assignment.updateFVar_fvarVal_self]

private lemma evalObjAtom_updateFVar_of_notMem
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} (v : Assignment M.frame)
    {a : ℕ} (o : M.frame.Obj) {b : ObjAtom Cons} (hb : a ∉ b.fvarSet) :
    evalObjAtom M (v.updateFVar a o) b = evalObjAtom M v b := by
  cases b with
  | fvar c =>
    have hca : c ≠ a := fun h ↦ hb (by simp [h])
    simp [hca]
  | cons _ | bvar _ => simp

private lemma sat_atNom_substBVar_iff {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j : Nom} {x : ℕ} {η : ObjAtom Cons}
    (hη : η.isFreeOrCons = true) {φ : Form Pred Cons Nom} :
    Sat M t v (.atNom j (φ.substBVar x η)) ↔
      Sat M (M.interpNom j) (v.updateBVar x (evalObjAtom M v η)) φ := by
  rw [sat_atAtom, evalTenseAtom_nom]
  exact sat_substBVar_of_isFreeOrCons hη φ

private lemma sat_atNom_substTVar_iff {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom}
    {t : M.frame.Time} {v : Assignment M.frame} {j k : Nom} {x : ℕ} {φ : Form Pred Cons Nom} :
    Sat M t v (.atNom j (φ.substTVar x (.nom k))) ↔
      Sat M (M.interpNom j) (v.updateTVar x (M.interpNom k)) φ := by
  rw [sat_atAtom, evalTenseAtom_nom]
  exact sat_substTVar_nom x k φ

/-- Frame-preserving soundness of all rules in $\mathscr{TC}$, $\mathscr{TC} + (\mathsf{cut})$, and
$\mathscr{TC}'$. -/
theorem ruleStep_sound_onFrame {F : TenseFrame.{u₁, u₂}} {v : CalculusVariant}
    {B : Set (Form Pred Cons Nom)} {cs : List (Set (Form Pred Cons Nom))}
    (h : RuleStep v B cs) : RuleSoundOnFrame.{u, v, w, u₁, u₂} F B cs := by
  classical
  intro hsat
  rcases hsat with ⟨M, t, val, hF, hB⟩
  cases h with
  | close φ h₁ h₂ =>
    exact absurd (hB φ h₁) (by simpa [sat_neg] using hB (.neg φ) h₂)
  | closeAt j _ h₁ =>
    exact absurd (hB (.atNom j .bot) h₁) (by simp [sat_atAtom])
  | negElim j φ h₁ =>
    refine ⟨{.neg (.atNom j φ)}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_neg, sat_atAtom] using hB (.atNom j (.neg φ)) h₁
  | negNeg j φ h₁ =>
    refine ⟨{.atNom j φ}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_neg, sat_atAtom] using hB (.neg (.atNom j (.neg φ))) h₁
  | conj j φ ψ h₁ =>
    have hc : Sat M (M.interpNom j) val φ ∧ Sat M (M.interpNom j) val ψ := by
      simpa [sat_atAtom, sat_and, evalTenseAtom_nom] using hB (.atNom j (.and φ ψ)) h₁
    refine ⟨{.atNom j φ, .atNom j ψ}, by simp, union_pair_sat hF hB ?_ ?_⟩
    · simpa [sat_atAtom, evalTenseAtom_nom] using hc.1
    · simpa [sat_atAtom, evalTenseAtom_nom] using hc.2
  | negConj j φ ψ h₁ =>
    have hc : ¬ (Sat M (M.interpNom j) val φ ∧ Sat M (M.interpNom j) val ψ) := by
      simpa [sat_neg, sat_atAtom, sat_and, evalTenseAtom_nom] using
        hB (.neg (.atNom j (.and φ ψ))) h₁
    by_cases hφ : Sat M (M.interpNom j) val φ
    · refine ⟨{.neg (.atNom j ψ)}, by simp, union_singleton_sat hF hB ?_⟩
      simpa [sat_neg, sat_atAtom, evalTenseAtom_nom] using fun hψ ↦ hc ⟨hφ, hψ⟩
    · refine ⟨{.neg (.atNom j φ)}, by simp, union_singleton_sat hF hB ?_⟩
      simpa [sat_neg, sat_atAtom, evalTenseAtom_nom] using hφ
  | ex j x a φ h₁ ha =>
    have hex : ∃ o : M.frame.Obj, Sat M (M.interpNom j) (val.updateBVar x o) φ := by
      simpa [sat_atAtom, sat_ex, evalTenseAtom_nom] using hB (.atNom j (.ex x φ)) h₁
    rcases hex with ⟨o, ho⟩
    refine ⟨{.atNom j (φ.substBVar x (.fvar a))}, by simp,
      union_singleton_updateFVar_sat hF hB ha o ?_⟩
    rw [sat_atNom_substBVar_iff (by simp), evalObjAtom_updateFVar_self]
    have hna : a ∉ φ.fvars := fun hm ↦
      ha (mem_branchFVars_iff.mpr ⟨.atNom j (.ex x φ), h₁, by simpa using hm⟩)
    rw [Assignment.updateFVar_updateBVar]
    exact (sat_updateFVar_of_notMem hna).mpr ho
  | negEx j x b φ h₁ hb =>
    have hnex : ∀ o : M.frame.Obj, ¬ Sat M (M.interpNom j) (val.updateBVar x o) φ := by
      simpa [sat_neg, sat_atAtom, sat_ex, evalTenseAtom_nom] using
        hB (.neg (.atNom j (.ex x φ))) h₁
    refine ⟨{.neg (.atNom j (φ.substBVar x b))}, by simp, union_singleton_sat hF hB ?_⟩
    rw [sat_neg, sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb)]
    exact hnex (evalObjAtom M val b)
  | future j i φ h₁ hi =>
    have hfut : ∃ s : M.frame.Time, (M.interpNom j, s) ∈ M.frame.prec ∧ Sat M s val φ := by
      simpa [sat_atAtom, sat_future, evalTenseAtom_nom] using hB (.atNom j (.future φ)) h₁
    rcases hfut with ⟨s, hprec, hs⟩
    have hni : i ∉ φ.noms := fun hm ↦
      hi (mem_branchNoms_iff.mpr ⟨.atNom j (.future φ), h₁, by simp [hm]⟩)
    have hne : j ≠ i := fun hje ↦
      hi (mem_branchNoms_iff.mpr ⟨.atNom j (.future φ), h₁, by subst hje; simp⟩)
    have h1 : Sat (M.withNom i s) t val (.atNom j (.future (.tenseAtom (.nom i)))) :=
      sat_withNom_atNom_ne_mpr M hne s t val _ <|
        (sat_future (M.withNom i s) (M.interpNom j) val _).mpr
          ⟨s, (withNom_prec_iff M i s _ _).mpr hprec,
            sat_tenseNom_mpr (M.withNom i s) s val i
              (TenseModel.withNom_interpNom_self M i s).symm⟩
    have h2 : Sat (M.withNom i s) t val (.atNom i φ) :=
      sat_withNom_atNom_self M i s t val φ ((sat_withNom_of_notMem hni).mpr hs)
    exact ⟨{.atNom j (.future (.tenseAtom (.nom i))), .atNom i φ}, by simp,
      union_pair_withNom_sat hF hB hi s h1 h2⟩
  | negFuture j₁ j₂ φ h₁ h₂ =>
    have hnfut : ∀ s, (M.interpNom j₁, s) ∈ M.frame.prec → ¬ Sat M s val φ := by
      simpa [sat_neg, sat_atAtom, sat_future, evalTenseAtom_nom] using
        hB (.neg (.atNom j₁ (.future φ))) h₁
    have hrel : (M.interpNom j₁, M.interpNom j₂) ∈ M.frame.prec := by
      simpa [sat_atAtom, sat_future, sat_tenseAtom, evalTenseAtom_nom] using
        hB (.atNom j₁ (.future (.tenseAtom (.nom j₂)))) h₂
    refine ⟨{.neg (.atNom j₂ φ)}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_neg, sat_atAtom, evalTenseAtom_nom] using hnfut (M.interpNom j₂) hrel
  | past j i φ h₁ hi =>
    have hpast : ∃ s : M.frame.Time, (s, M.interpNom j) ∈ M.frame.prec ∧ Sat M s val φ := by
      simpa [sat_atAtom, sat_past, evalTenseAtom_nom] using hB (.atNom j (.past φ)) h₁
    rcases hpast with ⟨s, hprec, hs⟩
    have hni : i ∉ φ.noms := fun hm ↦
      hi (mem_branchNoms_iff.mpr ⟨.atNom j (.past φ), h₁, by simp [hm]⟩)
    have hne : j ≠ i := fun hje ↦
      hi (mem_branchNoms_iff.mpr ⟨.atNom j (.past φ), h₁, by subst hje; simp⟩)
    have h1 : Sat (M.withNom i s) t val (.atNom i (.future (.tenseAtom (.nom j)))) :=
      sat_withNom_atNom_self M i s t val _ <|
        (sat_future (M.withNom i s) s val _).mpr
          ⟨M.interpNom j, (withNom_prec_iff M i s _ _).mpr hprec,
            sat_tenseNom_mpr (M.withNom i s) (M.interpNom j) val j
              (TenseModel.withNom_interpNom_of_ne M hne s).symm⟩
    have h2 : Sat (M.withNom i s) t val (.atNom i φ) :=
      sat_withNom_atNom_self M i s t val φ ((sat_withNom_of_notMem hni).mpr hs)
    exact ⟨{.atNom i (.future (.tenseAtom (.nom j))), .atNom i φ}, by simp,
      union_pair_withNom_sat hF hB hi s h1 h2⟩
  | negPast j₁ j₂ φ h₁ h₂ =>
    have hnpast : ∀ s, (s, M.interpNom j₁) ∈ M.frame.prec → ¬ Sat M s val φ := by
      simpa [sat_neg, sat_atAtom, sat_past, evalTenseAtom_nom] using
        hB (.neg (.atNom j₁ (.past φ))) h₁
    have hrel : (M.interpNom j₂, M.interpNom j₁) ∈ M.frame.prec := by
      simpa [sat_atAtom, sat_future, sat_tenseAtom, evalTenseAtom_nom] using
        hB (.atNom j₂ (.future (.tenseAtom (.nom j₁)))) h₂
    refine ⟨{.neg (.atNom j₂ φ)}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_neg, sat_atAtom, evalTenseAtom_nom] using hnpast (M.interpNom j₂) hrel
  | gl j₁ j₂ φ h₁ =>
    refine ⟨{.atNom j₂ φ}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_atAtom, evalTenseAtom_nom] using hB (.atNom j₁ (.atNom j₂ φ)) h₁
  | negGl j₁ j₂ φ h₁ =>
    refine ⟨{.neg (.atNom j₂ φ)}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_neg, sat_atAtom, evalTenseAtom_nom] using hB (.neg (.atNom j₁ (.atNom j₂ φ))) h₁
  | refJ j _ =>
    refine ⟨{.atNom j (.tenseAtom (.nom j))}, by simp, union_singleton_sat hF hB ?_⟩
    simp [sat_atAtom, sat_tenseAtom]
  | nomRule j₁ j₂ φ h₁ h₂ =>
    have heq : M.interpNom j₁ = M.interpNom j₂ := by
      simpa [sat_atAtom, sat_tenseAtom, evalTenseAtom_nom] using
        hB (.atNom j₁ (.tenseAtom (.nom j₂))) h₁
    have hsat : Sat M (M.interpNom j₁) val φ := by
      simpa [sat_atAtom, evalTenseAtom_nom] using hB (.atNom j₁ φ) h₂
    refine ⟨{.atNom j₂ φ}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_atAtom, evalTenseAtom_nom, ← heq] using hsat
  | bridge j₁ j₂ j₃ h₁ h₂ =>
    have heq : M.interpNom j₁ = M.interpNom j₂ := by
      simpa [sat_atAtom, sat_tenseAtom, evalTenseAtom_nom] using
        hB (.atNom j₁ (.tenseAtom (.nom j₂))) h₁
    have hrel : (M.interpNom j₃, M.interpNom j₁) ∈ M.frame.prec := by
      simpa [sat_atAtom, sat_future, sat_tenseAtom, evalTenseAtom_nom] using
        hB (.atNom j₃ (.future (.tenseAtom (.nom j₁)))) h₂
    refine ⟨{.atNom j₃ (.future (.tenseAtom (.nom j₂)))}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_atAtom, sat_future, sat_tenseAtom, evalTenseAtom_nom, ← heq] using hrel
  | down j x φ h₁ =>
    refine ⟨{.atNom j (φ.substTVar x (.nom j))}, by simp, union_singleton_sat hF hB ?_⟩
    rw [sat_atNom_substTVar_iff]
    simpa [sat_atAtom, sat_down, evalTenseAtom_nom] using hB (.atNom j (.down x φ)) h₁
  | negDown j x φ h₁ =>
    refine ⟨{.neg (.atNom j (φ.substTVar x (.nom j)))}, by simp, union_singleton_sat hF hB ?_⟩
    rw [sat_neg, sat_atNom_substTVar_iff]
    simpa [sat_neg, sat_atAtom, sat_down, evalTenseAtom_nom] using
      hB (.neg (.atNom j (.down x φ))) h₁
  | eqRule j b₁ b₂ h₁ _ _ =>
    refine ⟨{.eq b₁ b₂}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_atAtom, sat_eq] using hB (.atNom j (.eq b₁ b₂)) h₁
  | negEq j b₁ b₂ h₁ _ _ =>
    refine ⟨{.neq b₁ b₂}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_neg, sat_atAtom, sat_eq, sat_neq] using hB (.neg (.atNom j (.eq b₁ b₂))) h₁
  | iota1O j x y a ψ φ h₁ ha =>
    have hlam : ∃ o : M.frame.Obj,
        Sat M (M.interpNom j) (val.updateBVar y o) φ ∧
        Sat M (M.interpNom j) (val.updateBVar x o) ψ ∧
        ∀ o', Sat M (M.interpNom j) (val.updateBVar y o') φ → o' = o := by
      simpa [sat_atAtom, sat_lambdaIota, evalTenseAtom_nom] using
        hB (.atNom j (.lambdaIota x ψ y φ)) h₁
    rcases hlam with ⟨o, hφ, hψ, _⟩
    have hnaφ : a ∉ φ.fvars := fun hm ↦
      ha (mem_branchFVars_iff.mpr ⟨.atNom j (.lambdaIota x ψ y φ), h₁, by simp [hm]⟩)
    have hnaψ : a ∉ ψ.fvars := fun hm ↦
      ha (mem_branchFVars_iff.mpr ⟨.atNom j (.lambdaIota x ψ y φ), h₁, by simp [hm]⟩)
    refine ⟨{.atNom j (φ.substBVar y (.fvar a)), .atNom j (ψ.substBVar x (.fvar a))}, by simp,
      union_pair_updateFVar_sat hF hB ha o ?_ ?_⟩
    · rw [sat_atNom_substBVar_iff (by simp), evalObjAtom_updateFVar_self]
      rw [Assignment.updateFVar_updateBVar]
      exact (sat_updateFVar_of_notMem hnaφ).mpr hφ
    · rw [sat_atNom_substBVar_iff (by simp), evalObjAtom_updateFVar_self]
      rw [Assignment.updateFVar_updateBVar]
      exact (sat_updateFVar_of_notMem hnaψ).mpr hψ
  | iota2O j x y b₁ b₂ ψ φ _ h₁ h₂ hb₁ h₃ hb₂ =>
    have hlam : ∃ o : M.frame.Obj,
        Sat M (M.interpNom j) (val.updateBVar y o) φ ∧
        Sat M (M.interpNom j) (val.updateBVar x o) ψ ∧
        ∀ o', Sat M (M.interpNom j) (val.updateBVar y o') φ → o' = o := by
      simpa [sat_atAtom, sat_lambdaIota, evalTenseAtom_nom] using
        hB (.atNom j (.lambdaIota x ψ y φ)) h₁
    rcases hlam with ⟨o, _, _, huniq⟩
    have ho₁ : Sat M (M.interpNom j) (val.updateBVar y (evalObjAtom M val b₁)) φ :=
      (sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb₁)).mp
        (hB (.atNom j (φ.substBVar y b₁)) h₂)
    have ho₂ : Sat M (M.interpNom j) (val.updateBVar y (evalObjAtom M val b₂)) φ :=
      (sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb₂)).mp
        (hB (.atNom j (φ.substBVar y b₂)) h₃)
    refine ⟨{.eq b₁ b₂}, by simp, union_singleton_sat hF hB ?_⟩
    rw [sat_eq, huniq _ ho₁, huniq _ ho₂]
  | iota2OPrime j x y b₁ b₂ ψ φ _ h₁ hb₁ hb₂ =>
    have hlam : ∃ o : M.frame.Obj,
        Sat M (M.interpNom j) (val.updateBVar y o) φ ∧
        Sat M (M.interpNom j) (val.updateBVar x o) ψ ∧
        ∀ o', Sat M (M.interpNom j) (val.updateBVar y o') φ → o' = o := by
      simpa [sat_atAtom, sat_lambdaIota, evalTenseAtom_nom] using
        hB (.atNom j (.lambdaIota x ψ y φ)) h₁
    rcases hlam with ⟨o, _, _, huniq⟩
    by_cases hφ₁ : Sat M t val (.atNom j (φ.substBVar y b₁))
    · by_cases hφ₂ : Sat M t val (.atNom j (φ.substBVar y b₂))
      · refine ⟨{.eq b₁ b₂}, by simp, union_singleton_sat hF hB ?_⟩
        rw [sat_eq]
        have ho₁ := (sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb₁)).mp hφ₁
        have ho₂ := (sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb₂)).mp hφ₂
        rw [huniq _ ho₁, huniq _ ho₂]
      · refine ⟨{.neg (.atNom j (φ.substBVar y b₂))}, by simp, union_singleton_sat hF hB ?_⟩
        exact (sat_neg _ _ _ _).mpr hφ₂
    · refine ⟨{.neg (.atNom j (φ.substBVar y b₁))}, by simp, union_singleton_sat hF hB ?_⟩
      exact (sat_neg _ _ _ _).mpr hφ₁
  | negIotaO j x y a b ψ φ h₁ hb ha =>
    have hnlam : ¬ ∃ o : M.frame.Obj,
        Sat M (M.interpNom j) (val.updateBVar y o) φ ∧
        Sat M (M.interpNom j) (val.updateBVar x o) ψ ∧
        ∀ o', Sat M (M.interpNom j) (val.updateBVar y o') φ → o' = o := by
      simpa [sat_neg, sat_atAtom, sat_lambdaIota, evalTenseAtom_nom] using
        hB (.neg (.atNom j (.lambdaIota x ψ y φ))) h₁
    by_cases hψ : Sat M (M.interpNom j) (val.updateBVar x (evalObjAtom M val b)) ψ
    · by_cases hφ : Sat M (M.interpNom j) (val.updateBVar y (evalObjAtom M val b)) φ
      · have hnot : ¬ ∀ o', Sat M (M.interpNom j) (val.updateBVar y o') φ →
            o' = evalObjAtom M val b :=
          fun huniq ↦ hnlam ⟨evalObjAtom M val b, hφ, hψ, huniq⟩
        push Not at hnot
        rcases hnot with ⟨o', ho', hne⟩
        have hnaφ : a ∉ φ.fvars := fun hm ↦
          ha (mem_branchFVars_iff.mpr ⟨.neg (.atNom j (.lambdaIota x ψ y φ)), h₁, by simp [hm]⟩)
        have hnab : a ∉ b.fvarSet := fun hm ↦ by
          rw [mem_branchObjAtoms_iff] at hb
          rcases hb with ⟨a', rfl, ha'⟩ | ⟨c, rfl, _⟩
          · simp only [ObjAtom.fvarSet_fvar, Set.mem_singleton_iff] at hm
            exact ha (hm ▸ ha')
          · simp at hm
        refine ⟨{.atNom j (φ.substBVar y (.fvar a)), .neq (.fvar a) b}, by simp,
          union_pair_updateFVar_sat hF hB ha o' ?_ ?_⟩
        · rw [sat_atNom_substBVar_iff (by simp), evalObjAtom_updateFVar_self]
          rw [Assignment.updateFVar_updateBVar]
          exact (sat_updateFVar_of_notMem hnaφ).mpr ho'
        · rw [sat_neq, evalObjAtom_updateFVar_self, evalObjAtom_updateFVar_of_notMem val o' hnab]
          exact hne
      · refine ⟨{.neg (.atNom j (φ.substBVar y b))}, by simp, union_singleton_sat hF hB ?_⟩
        rw [sat_neg, sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb)]
        exact hφ
    · refine ⟨{.neg (.atNom j (ψ.substBVar x b))}, by simp, union_singleton_sat hF hB ?_⟩
      rw [sat_neg, sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb)]
      exact hψ
  | iota1T j x φ h₁ =>
    have hiota : Sat M (M.interpNom j) (val.updateTVar x (M.interpNom j)) φ := by
      have hm : Sat M (M.interpNom j) val (.tenseIota x φ) := by
        simpa [sat_atAtom, evalTenseAtom_nom] using hB (.atNom j (.tenseIota x φ)) h₁
      exact ((sat_tenseIota M (M.interpNom j) val x φ).mp hm).1
    refine ⟨{.atNom j (φ.substTVar x (.nom j))}, by simp, union_singleton_sat hF hB ?_⟩
    rwa [sat_atNom_substTVar_iff]
  | iota2T j₁ j₂ x φ _ h₁ h₂ _ =>
    have hiota : ∀ s, Sat M s (val.updateTVar x s) φ → s = M.interpNom j₁ := by
      have hm : Sat M (M.interpNom j₁) val (.tenseIota x φ) := by
        simpa [sat_atAtom, evalTenseAtom_nom] using hB (.atNom j₁ (.tenseIota x φ)) h₁
      exact ((sat_tenseIota M (M.interpNom j₁) val x φ).mp hm).2
    have h2 : Sat M (M.interpNom j₂) (val.updateTVar x (M.interpNom j₂)) φ :=
      sat_atNom_substTVar_iff.mp (hB (.atNom j₂ (φ.substTVar x (.nom j₂))) h₂)
    refine ⟨{.atNom j₁ (.tenseAtom (.nom j₂))}, by simp, union_singleton_sat hF hB ?_⟩
    simpa [sat_atAtom, sat_tenseAtom, evalTenseAtom_nom] using (hiota (M.interpNom j₂) h2).symm
  | iota2TPrime j₁ j₂ x φ _ h₁ _ =>
    have hiota : ∀ s, Sat M s (val.updateTVar x s) φ → s = M.interpNom j₁ := by
      have hm : Sat M (M.interpNom j₁) val (.tenseIota x φ) := by
        simpa [sat_atAtom, evalTenseAtom_nom] using hB (.atNom j₁ (.tenseIota x φ)) h₁
      exact ((sat_tenseIota M (M.interpNom j₁) val x φ).mp hm).2
    by_cases h2 : Sat M t val (.atNom j₂ (φ.substTVar x (.nom j₂)))
    · refine ⟨{.atNom j₁ (.tenseAtom (.nom j₂))}, by simp, union_singleton_sat hF hB ?_⟩
      simpa [sat_atAtom, sat_tenseAtom, evalTenseAtom_nom] using
        (hiota (M.interpNom j₂) (sat_atNom_substTVar_iff.mp h2)).symm
    · refine ⟨{.neg (.atNom j₂ (φ.substTVar x (.nom j₂)))}, by simp, union_singleton_sat hF hB ?_⟩
      exact (sat_neg _ _ _ _).mpr h2
  | negIotaT j i x φ h₁ hi =>
    have hniota : ¬ (Sat M (M.interpNom j) (val.updateTVar x (M.interpNom j)) φ ∧
        ∀ s, Sat M s (val.updateTVar x s) φ → s = M.interpNom j) := by
      simpa [sat_neg, sat_atAtom, sat_tenseIota, evalTenseAtom_nom] using
        hB (.neg (.atNom j (.tenseIota x φ))) h₁
    by_cases hj : Sat M (M.interpNom j) (val.updateTVar x (M.interpNom j)) φ
    · have hnot : ¬ ∀ s, Sat M s (val.updateTVar x s) φ → s = M.interpNom j :=
        fun huniq ↦ hniota ⟨hj, huniq⟩
      push Not at hnot
      rcases hnot with ⟨s, hs, hne⟩
      have hni : i ∉ φ.noms := fun hm ↦
        hi (mem_branchNoms_iff.mpr ⟨.neg (.atNom j (.tenseIota x φ)), h₁, by simp [hm]⟩)
      have hnji : j ≠ i := fun hje ↦
        hi (mem_branchNoms_iff.mpr ⟨.neg (.atNom j (.tenseIota x φ)), h₁, by subst hje; simp⟩)
      have h1 : Sat (M.withNom i s) t val (.atNom i (φ.substTVar x (.nom i))) :=
        sat_withNom_atNom_self M i s t val _ <|
          (sat_substTVar_nom (M := M.withNom i s) x i φ).mpr <| by
            have heq : (M.withNom i s).interpNom i = s := TenseModel.withNom_interpNom_self M i s
            rw [heq]
            exact (sat_withNom_of_notMem hni).mpr hs
      have h2 : Sat (M.withNom i s) t val (.neg (.atNom j (.tenseAtom (.nom i)))) :=
        sat_withNom_atNom_ne_tenseNom_neg M hnji s t val hne
      exact ⟨{.atNom i (φ.substTVar x (.nom i)), .neg (.atNom j (.tenseAtom (.nom i)))},
        by simp, union_pair_withNom_sat hF hB hi s h1 h2⟩
    · refine ⟨{.neg (.atNom j (φ.substTVar x (.nom j)))}, by simp, union_singleton_sat hF hB ?_⟩
      rwa [sat_neg, sat_atNom_substTVar_iff]
  | atIotaT j i x φ ψ h₁ hi =>
    have hat : ∃ s : M.frame.Time, Sat M s val (.tenseIota x φ) ∧ Sat M s val ψ := by
      simpa [sat_atAtom, sat_atIota] using hB (.atNom j (.atIota x φ ψ)) h₁
    rcases hat with ⟨s, hφ, hψ⟩
    have hniφ : i ∉ φ.noms := fun hm ↦
      hi (mem_branchNoms_iff.mpr ⟨.atNom j (.atIota x φ ψ), h₁, by simp [hm]⟩)
    have hniψ : i ∉ ψ.noms := fun hm ↦
      hi (mem_branchNoms_iff.mpr ⟨.atNom j (.atIota x φ ψ), h₁, by simp [hm]⟩)
    have h1 : Sat (M.withNom i s) t val (.atNom i (.tenseIota x φ)) :=
      sat_withNom_atNom_self M i s t val (.tenseIota x φ) <|
        (sat_withNom_of_notMem (φ := .tenseIota x φ) (by simpa using hniφ)).mpr hφ
    have h2 : Sat (M.withNom i s) t val (.atNom i ψ) :=
      sat_withNom_atNom_self M i s t val ψ ((sat_withNom_of_notMem hniψ).mpr hψ)
    exact ⟨{.atNom i (.tenseIota x φ), .atNom i ψ}, by simp,
      union_pair_withNom_sat hF hB hi s h1 h2⟩
  | negAtIotaT j₁ j₂ x φ ψ h₁ _ =>
    have hnat : ∀ s : M.frame.Time, ¬ (Sat M s val (.tenseIota x φ) ∧ Sat M s val ψ) := by
      simpa [sat_neg, sat_atAtom, sat_atIota] using hB (.neg (.atNom j₁ (.atIota x φ ψ))) h₁
    by_cases hφ : Sat M (M.interpNom j₂) val (.tenseIota x φ)
    · refine ⟨{.neg (.atNom j₂ ψ)}, by simp, union_singleton_sat hF hB ?_⟩
      simpa [sat_neg, sat_atAtom, evalTenseAtom_nom] using fun hψ ↦ hnat (M.interpNom j₂) ⟨hφ, hψ⟩
    · refine ⟨{.neg (.atNom j₂ (.tenseIota x φ))}, by simp, union_singleton_sat hF hB ?_⟩
      simpa [sat_neg, sat_atAtom, evalTenseAtom_nom] using hφ
  | lambdaRule j x b ψ h₁ hb =>
    refine ⟨{.atNom j (ψ.substBVar x b)}, by simp, union_singleton_sat hF hB ?_⟩
    rw [sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb)]
    simpa [sat_atAtom, sat_lambdaAtom, evalTenseAtom_nom] using hB (.atNom j (.lambdaAtom x ψ b)) h₁
  | negLambda j x b ψ h₁ hb =>
    refine ⟨{.neg (.atNom j (ψ.substBVar x b))}, by simp, union_singleton_sat hF hB ?_⟩
    rw [sat_neg, sat_atNom_substBVar_iff (mem_branchObjAtoms_isFreeOrCons hb)]
    simpa [sat_neg, sat_atAtom, sat_lambdaAtom, evalTenseAtom_nom] using
      hB (.neg (.atNom j (.lambdaAtom x ψ b))) h₁
  | refObj b _ =>
    refine ⟨{.eq b b}, by simp, union_singleton_sat hF hB ?_⟩
    simp
  | replRule b₁ b₂ φ φ' h₁ h₂ hb₁ hb₂ hrepl =>
    have heq : evalObjAtom M val b₁ = evalObjAtom M val b₂ := by
      simpa [sat_eq] using hB (.eq b₁ b₂) h₂
    refine ⟨{φ'}, by simp, union_singleton_sat hF hB ?_⟩
    exact (sat_isObjRepl (mem_branchObjAtoms_isFreeOrCons hb₁)
      (mem_branchObjAtoms_isFreeOrCons hb₂) heq hrepl).mp (hB φ h₁)
  | ned a ha =>
    refine ⟨{.eq (.fvar a) (.fvar a)}, by simp, union_singleton_sat hF hB ?_⟩
    simp
  | cut φ _ =>
    by_cases hφ : Sat M t val φ
    · refine ⟨{φ}, by simp, union_singleton_sat hF hB hφ⟩
    · refine ⟨{.neg φ}, by simp, union_singleton_sat hF hB ?_⟩
      simpa [sat_neg] using hφ

/-- Soundness of all rules in $\mathscr{TC}$, $\mathscr{TC} + (\mathsf{cut})$, and
$\mathscr{TC}'$. -/
theorem ruleStep_sound {v : CalculusVariant}
    {B : Set (Form Pred Cons Nom)} {cs : List (Set (Form Pred Cons Nom))}
    (h : RuleStep v B cs) : RuleSound.{u, v, w, u₁, u₂} B cs := by
  intro hsat
  rw [setSatisfiable_iff] at hsat
  rcases hsat with ⟨M, t, val, hB⟩
  rcases ruleStep_sound_onFrame h ⟨M, t, val, rfl, hB⟩ with ⟨C, hC, M', t', val', _, hsat'⟩
  exact ⟨C, hC, (setSatisfiable_iff _).mpr ⟨M', t', val', hsat'⟩⟩

theorem ruleStep_sound_sat {v : CalculusVariant}
    {B : Set (Form Pred Cons Nom)} {cs : List (Set (Form Pred Cons Nom))}
    (h : RuleStep v B cs) (hsat : SetSatisfiable.{u, v, w, u₁, u₂} B) :
    ∃ C ∈ cs, SetSatisfiable.{u, v, w, u₁, u₂} (B ∪ C) :=
  ruleStep_sound h hsat

/-- Any branch with a closed tableau is unsatisfiable. -/
theorem closedTab_unsat {v : CalculusVariant} {B : Set (Form Pred Cons Nom)}
    (h : ClosedTab v B) : ¬ SetSatisfiable.{u, v, w, u₁, u₂} B := by
  classical
  induction h with
  | closed B hbot =>
    intro hsat
    rw [setSatisfiable_iff] at hsat
    rcases hsat with ⟨M, t, val, hB⟩
    exact absurd (hB .bot hbot) (by simp)
  | step B cs hstep _ ih =>
    intro hsat
    rcases ruleStep_sound hstep hsat with ⟨C, hC, hCsat⟩
    exact ih C hC hCsat

/-- Soundness Theorem: if $\varphi$ has a closed tableau proof in
`tchflk`, `tchflkCut`, or `tchflkPrime`, then $\varphi$ is valid in all tense models. -/
theorem tabProof_valid {v : CalculusVariant} {φ : Form Pred Cons Nom}
    (h : TabProof v φ) : Valid.{u, v, w, u₁, u₂} φ := by
  classical
  rw [tabProof_iff] at h
  rcases h with ⟨j, hj, hclosed⟩
  rw [valid_iff]
  intro M val t
  by_contra hnsat
  apply closedTab_unsat hclosed
  rw [setSatisfiable_iff]
  refine ⟨M.withNom j t, t, val, fun ψ hψ ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hψ with rfl
  exact (sat_neg (M.withNom j t) t val _).mpr fun hsat ↦
    hnsat ((sat_withNom_of_notMem hj).mp (sat_withNom_atNom_self_mp M j t t val φ hsat))

end Soundness

end Papers.arxiv_2412_01484
