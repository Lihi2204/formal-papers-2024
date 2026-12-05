module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Blomet and Paul Égré, "ST and TS as Product and Sum", arXiv:2401.03436 (2024-01-07),
https://arxiv.org/abs/2401.03436. Original paper copyright (c) 2024 Quentin Blomet and Paul
Égré, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2401_03436.Defs
public import Mathlib.Data.Fintype.Pi

/-!
# $\mathbb{ST}^+$ as the Relational Product of $\mathbb{K}_3^+$ and $\mathbb{LP}^+$

This module formalizes Section 4 (`\label{sec:st}`) of Quentin Blomet and Paul Égré,
*"ST and TS as Product and Sum"* (`arXiv:2401.03436`, 2024-01-07), proving the extensional
relational product identity $\mathbb{ST}^+ = \mathbb{K}_3^+ \mid \mathbb{LP}^+$ over
`KleeneThreeChain`.

## Main declarations

- **Partial sharpenings**: `Papers.arxiv_2401_03436.IsPartialSharpening`,
  `Papers.arxiv_2401_03436.IsPartialSharpening.mono`,
  `Papers.arxiv_2401_03436.IsPartialSharpening.union`, and
  `Papers.arxiv_2401_03436.SKFormula.eval_eq_of_isPartialSharpening`.
- **$\Gamma, v$-conjunction and $\mathsf{K}_3$ disjunctive normal form**:
  `Papers.arxiv_2401_03436.literalOfValuation`, `Papers.arxiv_2401_03436.conjOfValuation`,
  `Papers.arxiv_2401_03436.extendVal`, `Papers.arxiv_2401_03436.k3DNF`,
  `Papers.arxiv_2401_03436.eval_conjOfValuation_eq_top`, and
  `Papers.arxiv_2401_03436.k3Valid_k3DNF_of_nonempty`.
- **Relational product theorem and Ripley's example**:
  `Papers.arxiv_2401_03436.stValidSet_eq_relProd`,
  `Papers.arxiv_2401_03436.k3Valid_ripley_connecting`,
  `Papers.arxiv_2401_03436.lpValid_ripley_connecting`, `Papers.arxiv_2401_03436.stValid_ripley`,
  `Papers.arxiv_2401_03436.eval_k3DNF_ripley`, `Papers.arxiv_2401_03436.k3Valid_ripley_k3DNF`,
  `Papers.arxiv_2401_03436.lpValid_ripley_k3DNF`, and
  `Papers.arxiv_2401_03436.atoms_k3DNF_ripley_subset`.

## Source correspondence

All anchors refer to `STTS.tex` (`arXiv:2401.03436`, Section 4
`\label{sec:st}`):

- Definition (`\label{D1}`): `Papers.arxiv_2401_03436.IsPartialSharpening`.
- Corollary (`\label{C1}`): `Papers.arxiv_2401_03436.IsPartialSharpening.mono`.
- Corollary (`\label{C2}`): `Papers.arxiv_2401_03436.IsPartialSharpening.union`.
- Lemma (`\label{L1}`): `Papers.arxiv_2401_03436.SKFormula.eval_eq_of_isPartialSharpening`.
- Definition (`\label{DefConj}`): `Papers.arxiv_2401_03436.literalOfValuation`,
  `Papers.arxiv_2401_03436.conjOfValuation`.
- Definition (`\label{DefDNF}`): `Papers.arxiv_2401_03436.extendVal`,
  `Papers.arxiv_2401_03436.k3DNF`.
- Unlabelled lemma (ll. 414–418): `Papers.arxiv_2401_03436.eval_conjOfValuation_eq_top`.
- Lemma (`\label{Lab1}`): `Papers.arxiv_2401_03436.k3Valid_k3DNF_of_nonempty`.
- Theorem (`\label{thm:st}`, `\label{ThST}`): `Papers.arxiv_2401_03436.stValidSet_eq_relProd`.
- Concrete illustration (l. 468): `Papers.arxiv_2401_03436.k3Valid_ripley_connecting`,
  `Papers.arxiv_2401_03436.lpValid_ripley_connecting`, `Papers.arxiv_2401_03436.stValid_ripley`,
  `Papers.arxiv_2401_03436.eval_k3DNF_ripley`, `Papers.arxiv_2401_03436.k3Valid_ripley_k3DNF`,
  `Papers.arxiv_2401_03436.lpValid_ripley_k3DNF`,
  `Papers.arxiv_2401_03436.atoms_k3DNF_ripley_subset`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03436

section PartialSharpening

/-- An SK-valuation `v'` is a partial sharpening of `v` with respect to a set of atoms `S` if
`a.eval v' = a.eval v` for every atom `a ∈ S` with a classical value (`a.eval v ≠ .mid`). -/
def IsPartialSharpening {α : Type*} (v v' : α → KleeneThreeChain)
    (S : Set (SKAtom α)) : Prop :=
  ∀ a ∈ S, a.eval v ≠ .mid → a.eval v' = a.eval v

lemma isPartialSharpening_def {α : Type*} (v v' : α → KleeneThreeChain)
    (S : Set (SKAtom α)) :
    IsPartialSharpening v v' S = ∀ a ∈ S, a.eval v ≠ .mid → a.eval v' = a.eval v :=
  rfl

@[simp, grind =] lemma isPartialSharpening_iff {α : Type*} (v v' : α → KleeneThreeChain)
    (S : Set (SKAtom α)) :
    IsPartialSharpening v v' S ↔ ∀ a ∈ S, a.eval v ≠ .mid → a.eval v' = a.eval v :=
  Iff.rfl

/-- Every SK-valuation is a partial sharpening of itself on any set of atoms. -/
lemma IsPartialSharpening.refl {α : Type*} (v : α → KleeneThreeChain) (S : Set (SKAtom α)) :
    IsPartialSharpening v v S :=
  fun _ _ _ ↦ rfl

/-- Partial sharpening is monotone (antitone in the atom set): if `v'` is a partial sharpening of
`v` wrt `S` and `T ⊆ S`, then `v'` is a partial sharpening of `v` wrt `T`. -/
theorem IsPartialSharpening.mono {α : Type*} {v v' : α → KleeneThreeChain}
    {S T : Set (SKAtom α)} (h : IsPartialSharpening v v' S) (hsub : T ⊆ S) :
    IsPartialSharpening v v' T :=
  fun a ha hne ↦ h a (hsub ha) hne

/-- Partial sharpening is closed under finite unions: if `v'` is a partial sharpening of `v` wrt
`S` and wrt `T`, then `v'` is a partial sharpening of `v` wrt `S ∪ T`. -/
theorem IsPartialSharpening.union {α : Type*} {v v' : α → KleeneThreeChain}
    {S T : Set (SKAtom α)} (h₁ : IsPartialSharpening v v' S)
    (h₂ : IsPartialSharpening v v' T) :
    IsPartialSharpening v v' (S ∪ T) := by
  intro a ha hne
  rcases ha with ha | ha
  · exact h₁ a ha hne
  · exact h₂ a ha hne

lemma isPartialSharpening_union_iff {α : Type*} {v v' : α → KleeneThreeChain}
    {S T : Set (SKAtom α)} :
    IsPartialSharpening v v' (S ∪ T) ↔
      IsPartialSharpening v v' S ∧ IsPartialSharpening v v' T :=
  ⟨fun h ↦ ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩, fun h ↦ h.1.union h.2⟩

/-- Monotonicity of the Strong Kleene scheme: if `φ.eval v ≠ .mid` and `v'` is a partial
sharpening of `v` wrt `↑φ.atoms`, then `φ.eval v' = φ.eval v`. -/
theorem SKFormula.eval_eq_of_isPartialSharpening {α : Type*} [DecidableEq α]
    {v v' : α → KleeneThreeChain} {φ : SKFormula α}
    (hval : φ.eval v ≠ .mid)
    (hsharp : IsPartialSharpening v v' (φ.atoms : Set (SKAtom α))) :
    φ.eval v' = φ.eval v := by
  induction φ with
  | var p =>
    have hp : (SKAtom.var p).eval v ≠ .mid := by simpa using hval
    simpa using hsharp (.var p) (by simp) hp
  | top | bot => simp
  | lambda => simp at hval
  | neg ψ ih =>
    have hψ : ψ.eval v ≠ .mid := fun hmid ↦ hval (by simp [hmid])
    simp [ih hψ (hsharp.mono (by simp))]
  | or ψ χ ih₁ ih₂ =>
    have hs₁ := hsharp.mono (Finset.coe_subset.mpr (by simp : ψ.atoms ⊆ (ψ.or χ).atoms))
    have hs₂ := hsharp.mono (Finset.coe_subset.mpr (by simp : χ.atoms ⊆ (ψ.or χ).atoms))
    rcases hk : ψ.eval v ⊔ χ.eval v with hbot | hmid | htop
    · have hboth := kleeneThreeChain_sup_eq_bot_iff.mp hk
      simp [ih₁ (by simp [hboth.1]) hs₁, ih₂ (by simp [hboth.2]) hs₂, hboth.1, hboth.2]
    · exact absurd hk (by simpa using hval)
    · rcases kleeneThreeChain_sup_eq_top_iff.mp hk with h1 | h2
      · rw [SKFormula.eval_or, ih₁ (by simp [h1]) hs₁, h1, SKFormula.eval_or, hk]
        cases χ.eval v' <;> rfl
      · rw [SKFormula.eval_or, ih₂ (by simp [h2]) hs₂, h2, SKFormula.eval_or, hk]
        cases ψ.eval v' <;> rfl
  | and ψ χ ih₁ ih₂ =>
    have hs₁ := hsharp.mono (Finset.coe_subset.mpr (by simp : ψ.atoms ⊆ (ψ.and χ).atoms))
    have hs₂ := hsharp.mono (Finset.coe_subset.mpr (by simp : χ.atoms ⊆ (ψ.and χ).atoms))
    rcases hk : ψ.eval v ⊓ χ.eval v with hbot | hmid | htop
    · rcases kleeneThreeChain_inf_eq_bot_iff.mp hk with h1 | h2
      · rw [SKFormula.eval_and, ih₁ (by simp [h1]) hs₁, h1, SKFormula.eval_and, hk]
        cases χ.eval v' <;> rfl
      · rw [SKFormula.eval_and, ih₂ (by simp [h2]) hs₂, h2, SKFormula.eval_and, hk]
        cases ψ.eval v' <;> rfl
    · exact absurd hk (by simpa using hval)
    · have hboth := kleeneThreeChain_inf_eq_top_iff.mp hk
      simp [ih₁ (by simp [hboth.1]) hs₁, ih₂ (by simp [hboth.2]) hs₂, hboth.1, hboth.2]

end PartialSharpening

section K3DNF

@[simp, grind =] lemma SKAtom.atoms_toFormula {α : Type*} [DecidableEq α] (a : SKAtom α) :
    a.toFormula.atoms = {a} := by cases a <;> simp

/-- If every atom of `φ` evaluates to `.mid` under `v`, then `φ` itself evaluates to `.mid`. -/
lemma SKFormula.eval_eq_mid_of_atoms_eval_eq_mid {α : Type*} [DecidableEq α]
    {v : α → KleeneThreeChain} {φ : SKFormula α}
    (h : ∀ a ∈ φ.atoms, a.eval v = .mid) : φ.eval v = .mid := by
  induction φ with
  | var p => simpa using h (.var p) (by simp)
  | top => have ht := h .top (by simp); simp at ht
  | bot => have hb := h .bot (by simp); simp at hb
  | lambda => simp
  | neg ψ ih => simp [ih fun a ha ↦ h a (by simpa using ha)]
  | or ψ χ ih₁ ih₂ =>
    simp [ih₁ fun a ha ↦ h a (by simp [ha]), ih₂ fun a ha ↦ h a (by simp [ha])]
  | and ψ χ ih₁ ih₂ =>
    simp [ih₁ fun a ha ↦ h a (by simp [ha]), ih₂ fun a ha ↦ h a (by simp [ha])]

/-- Whenever `Γ` is nonempty and every `γ ∈ Γ` evaluates to `.top` under `v`, at least one atom
in `Finset.skAtoms Γ` takes a classical truth value (`≠ .mid`) under `v`. -/
theorem exists_atom_eval_ne_mid_of_nonempty {α : Type*} [DecidableEq α]
    {Γ : Finset (SKFormula α)} {v : α → KleeneThreeChain}
    (hΓ : Γ.Nonempty) (hv : ∀ γ ∈ Γ, γ.eval v = .top) :
    ∃ a ∈ Finset.skAtoms Γ, a.eval v ≠ .mid := by
  by_contra! hall
  obtain ⟨γ, hγ⟩ := hΓ
  have hmid := SKFormula.eval_eq_mid_of_atoms_eval_eq_mid fun a ha ↦
    hall a (Finset.atoms_subset_skAtoms hγ ha)
  rw [hv γ hγ] at hmid
  exact absurd hmid (by decide)

/-- The literal $\alpha^\sim$ associated to an atom `a` under valuation `v`: `a.toFormula` if
`a.eval v = .top`, and `.neg a.toFormula` otherwise. -/
def literalOfValuation {α : Type*} (v : α → KleeneThreeChain) (a : SKAtom α) : SKFormula α :=
  if a.eval v = .top then a.toFormula else .neg a.toFormula

lemma literalOfValuation_def {α : Type*} (v : α → KleeneThreeChain) (a : SKAtom α) :
    literalOfValuation v a = if a.eval v = .top then a.toFormula else .neg a.toFormula :=
  rfl

lemma literalOfValuation_of_eq_top {α : Type*} {v : α → KleeneThreeChain} {a : SKAtom α}
    (h : a.eval v = .top) : literalOfValuation v a = a.toFormula := by
  simp [literalOfValuation_def, h]

lemma literalOfValuation_of_ne_top {α : Type*} {v : α → KleeneThreeChain} {a : SKAtom α}
    (h : a.eval v ≠ .top) : literalOfValuation v a = .neg a.toFormula := by
  simp [literalOfValuation_def, h]

@[simp, grind =] lemma atoms_literalOfValuation {α : Type*} [DecidableEq α]
    (v : α → KleeneThreeChain) (a : SKAtom α) : (literalOfValuation v a).atoms = {a} := by
  by_cases h : a.eval v = .top <;> simp [literalOfValuation_def, h]

private lemma vars_literalOfValuation_subset {α : Type*} [DecidableEq α]
    {Γ : Finset (SKFormula α)} {v : α → KleeneThreeChain} {a : SKAtom α}
    (ha : a ∈ Finset.skAtoms Γ) : (literalOfValuation v a).vars ⊆ Finset.skVars Γ := by
  intro p hp
  have hpa : SKAtom.var p ∈ (literalOfValuation v a).atoms :=
    (SKFormula.mem_vars_iff_var_mem_atoms _ p).mp hp
  rw [atoms_literalOfValuation, Finset.mem_singleton] at hpa
  subst hpa
  obtain ⟨γ, hγ, hmem⟩ := (Finset.mem_skAtoms_iff Γ (.var p)).mp ha
  exact Finset.vars_subset_skVars hγ ((SKFormula.mem_vars_iff_var_mem_atoms γ p).mpr hmem)

lemma eval_literalOfValuation_eq_top_iff {α : Type*} {v v' : α → KleeneThreeChain}
    {a : SKAtom α} (h : a.eval v ≠ .mid) :
    (literalOfValuation v a).eval v' = .top ↔ a.eval v' = a.eval v := by
  cases hv : a.eval v with
  | mid => exact absurd hv h
  | top => simp [literalOfValuation_of_eq_top hv]
  | bot => rw [literalOfValuation_of_ne_top (by rw [hv]; decide)]; simp

lemma eval_literalOfValuation_ne_bot_iff {α : Type*} {v v' : α → KleeneThreeChain}
    {a : SKAtom α} (h : a.eval v ≠ .mid) :
    (literalOfValuation v a).eval v' ≠ .bot ↔ a.eval v' = a.eval v ∨ a.eval v' = .mid := by
  cases hv : a.eval v with
  | mid => exact absurd hv h
  | top => rw [literalOfValuation_of_eq_top hv, SKAtom.eval_toFormula]; cases a.eval v' <;> decide
  | bot =>
    rw [literalOfValuation_of_ne_top (by rw [hv]; decide), SKFormula.eval_neg,
      SKAtom.eval_toFormula]
    cases a.eval v' <;> decide

/-- The $\Gamma, v$-conjunction $C_{\Gamma, v} := \bigwedge_{v(\alpha) \neq 1/2} \alpha^\sim$
over $\alpha \in \mathrm{At}(\Gamma)$ when `Γ` is nonempty and every `γ ∈ Γ` evaluates to `.top`
under `v`, defaulting to `.bot` outside that domain. -/
noncomputable def conjOfValuation {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α))
    (v : α → KleeneThreeChain) : SKFormula α :=
  if Γ.Nonempty ∧ ∀ γ ∈ Γ, γ.eval v = .top then
    SKFormula.finAnd
      (((Finset.skAtoms Γ).filter fun a ↦ a.eval v ≠ .mid).image (literalOfValuation v))
  else .bot

lemma conjOfValuation_def {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α))
    (v : α → KleeneThreeChain) :
    conjOfValuation Γ v =
      if Γ.Nonempty ∧ ∀ γ ∈ Γ, γ.eval v = .top then
        SKFormula.finAnd
          (((Finset.skAtoms Γ).filter fun a ↦ a.eval v ≠ .mid).image (literalOfValuation v))
      else .bot :=
  rfl

lemma conjOfValuation_eq_of_nonempty {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    {v : α → KleeneThreeChain} (hΓ : Γ.Nonempty) (hv : ∀ γ ∈ Γ, γ.eval v = .top) :
    conjOfValuation Γ v =
      SKFormula.finAnd
        (((Finset.skAtoms Γ).filter fun a ↦ a.eval v ≠ .mid).image (literalOfValuation v)) := by
  rw [conjOfValuation_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hΓ, hv⟩ h

lemma conjOfValuation_eq_bot_of_not {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    {v : α → KleeneThreeChain} (h : ¬(Γ.Nonempty ∧ ∀ γ ∈ Γ, γ.eval v = .top)) :
    conjOfValuation Γ v = .bot := by
  simp [conjOfValuation_def, h]

/-- When `Γ` is nonempty and `v` strictly satisfies every `γ ∈ Γ`, the atoms of
`conjOfValuation Γ v` are precisely the atoms of `Γ` taking a classical value under `v`. -/
lemma atoms_conjOfValuation_eq {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    {v : α → KleeneThreeChain} (hΓ : Γ.Nonempty) (hv : ∀ γ ∈ Γ, γ.eval v = .top) :
    (conjOfValuation Γ v).atoms = (Finset.skAtoms Γ).filter fun a ↦ a.eval v ≠ .mid := by
  have hneS : ((Finset.skAtoms Γ).filter fun a ↦ a.eval v ≠ .mid).Nonempty :=
    let ⟨a, ha, hne⟩ := exists_atom_eval_ne_mid_of_nonempty hΓ hv
    ⟨a, Finset.mem_filter.mpr ⟨ha, hne⟩⟩
  rw [conjOfValuation_eq_of_nonempty hΓ hv, SKFormula.atoms_finAnd_of_nonempty (hneS.image _)]
  ext a; simp

/-- When `Γ` is nonempty and `v` strictly satisfies every `γ ∈ Γ`, all atoms of
`conjOfValuation Γ v` belong to `Finset.skAtoms Γ`. -/
lemma atoms_conjOfValuation_subset {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    {v : α → KleeneThreeChain} (hΓ : Γ.Nonempty) (hv : ∀ γ ∈ Γ, γ.eval v = .top) :
    (conjOfValuation Γ v).atoms ⊆ Finset.skAtoms Γ :=
  (atoms_conjOfValuation_eq hΓ hv).symm ▸ Finset.filter_subset _ _

/-- The propositional variables of `conjOfValuation Γ v` are contained in `Finset.skVars Γ`. -/
lemma vars_conjOfValuation_subset {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α))
    (v : α → KleeneThreeChain) : (conjOfValuation Γ v).vars ⊆ Finset.skVars Γ := by
  by_cases h : Γ.Nonempty ∧ ∀ γ ∈ Γ, γ.eval v = .top
  · rw [conjOfValuation_eq_of_nonempty h.1 h.2]
    intro p hp
    obtain ⟨φ, hφ, hφp⟩ := (Finset.mem_skVars_iff _ _).mp (SKFormula.vars_finAnd_subset _ hp)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hφ
    exact vars_literalOfValuation_subset (Finset.mem_filter.mp ha).1 hφp
  · rw [conjOfValuation_eq_bot_of_not h]; simp

private lemma forall_mem_literals_iff {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α))
    (v : α → KleeneThreeChain) (P : SKFormula α → Prop) :
    (∀ φ ∈ ((Finset.skAtoms Γ).filter fun a ↦ a.eval v ≠ .mid).image (literalOfValuation v), P φ) ↔
      ∀ a ∈ Finset.skAtoms Γ, a.eval v ≠ .mid → P (literalOfValuation v a) := by
  simp only [Finset.mem_image, Finset.mem_filter, forall_exists_index, and_imp]
  exact ⟨fun h a ha hne ↦ h _ a ha hne rfl, fun h φ a ha hne hEq ↦ hEq ▸ h a ha hne⟩

/-- A valuation `v'` strictly satisfies `conjOfValuation Γ v` iff `v'` is a partial sharpening of
`v` wrt `↑(Finset.skAtoms Γ)` (assuming `Γ` is nonempty and `v` strictly satisfies `Γ`). -/
theorem eval_conjOfValuation_eq_top_iff {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    {v v' : α → KleeneThreeChain} (hΓ : Γ.Nonempty) (hv : ∀ γ ∈ Γ, γ.eval v = .top) :
    (conjOfValuation Γ v).eval v' = .top ↔
      IsPartialSharpening v v' (Finset.skAtoms Γ : Set (SKAtom α)) := by
  rw [conjOfValuation_eq_of_nonempty hΓ hv, SKFormula.eval_finAnd_eq_top_iff,
    forall_mem_literals_iff, isPartialSharpening_iff]
  exact forall₂_congr fun a _ ↦ forall_congr' fun hne ↦ eval_literalOfValuation_eq_top_iff hne

/-- Characterization of when `conjOfValuation Γ v` is tolerantly satisfied by `v'`. -/
lemma eval_conjOfValuation_ne_bot_iff {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    {v v' : α → KleeneThreeChain} (hΓ : Γ.Nonempty) (hv : ∀ γ ∈ Γ, γ.eval v = .top) :
    (conjOfValuation Γ v).eval v' ≠ .bot ↔
      ∀ a ∈ Finset.skAtoms Γ, a.eval v ≠ .mid → a.eval v' = a.eval v ∨ a.eval v' = .mid := by
  rw [conjOfValuation_eq_of_nonempty hΓ hv, SKFormula.eval_finAnd_ne_bot_iff,
    forall_mem_literals_iff]
  exact forall₂_congr fun a _ ↦ forall_congr' fun hne ↦ eval_literalOfValuation_ne_bot_iff hne

/-- If `Γ` is nonempty and `(SKFormula.finAnd Γ).eval v = .top`, then
`(conjOfValuation Γ v).eval v = .top`. -/
theorem eval_conjOfValuation_eq_top {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    {v : α → KleeneThreeChain} (hΓ : Γ.Nonempty) (hv : (SKFormula.finAnd Γ).eval v = .top) :
    (conjOfValuation Γ v).eval v = .top :=
  (eval_conjOfValuation_eq_top_iff hΓ ((SKFormula.eval_finAnd_eq_top_iff v Γ).mp hv)).mpr
    (IsPartialSharpening.refl v _)

/-- Extension of a finite-support valuation `w : Finset.skVars Γ → KleeneThreeChain` to all of
`α` by assigning `.mid` to variables outside `Finset.skVars Γ`. -/
def extendVal {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α))
    (w : Finset.skVars Γ → KleeneThreeChain) (p : α) : KleeneThreeChain :=
  if hp : p ∈ Finset.skVars Γ then w ⟨p, hp⟩ else .mid

lemma extendVal_def {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α))
    (w : Finset.skVars Γ → KleeneThreeChain) :
    extendVal Γ w = fun p ↦ if hp : p ∈ Finset.skVars Γ then w ⟨p, hp⟩ else .mid := rfl

@[simp, grind =] lemma extendVal_apply_of_mem {α : Type*} [DecidableEq α]
    {Γ : Finset (SKFormula α)} (w : Finset.skVars Γ → KleeneThreeChain)
    {p : α} (hp : p ∈ Finset.skVars Γ) :
    extendVal Γ w p = w ⟨p, hp⟩ := by simp [extendVal_def, hp]

@[simp, grind =] lemma extendVal_apply_of_notMem {α : Type*} [DecidableEq α]
    {Γ : Finset (SKFormula α)} (w : Finset.skVars Γ → KleeneThreeChain)
    {p : α} (hp : p ∉ Finset.skVars Γ) :
    extendVal Γ w p = .mid := by simp [extendVal_def, hp]

private def restrictVal {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α))
    (v : α → KleeneThreeChain) : Finset.skVars Γ → KleeneThreeChain :=
  fun p ↦ v p.1

private lemma eval_extendVal_restrictVal {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    {γ : SKFormula α} (hγ : γ ∈ Γ) (v : α → KleeneThreeChain) :
    γ.eval (extendVal Γ (restrictVal Γ v)) = γ.eval v :=
  SKFormula.eval_eq_of_eqOn_vars fun p hp ↦ by
    rw [extendVal_apply_of_mem _ (Finset.vars_subset_skVars hγ hp), restrictVal]

private lemma atom_eval_extendVal_restrictVal {α : Type*} [DecidableEq α]
    {Γ : Finset (SKFormula α)} {a : SKAtom α} (ha : a ∈ Finset.skAtoms Γ)
    (v : α → KleeneThreeChain) :
    a.eval (extendVal Γ (restrictVal Γ v)) = a.eval v := by
  cases a with
  | var p =>
    obtain ⟨γ, hγ, hmem⟩ := (Finset.mem_skAtoms_iff Γ (.var p)).mp ha
    have hp : p ∈ Finset.skVars Γ :=
      Finset.vars_subset_skVars hγ ((SKFormula.mem_vars_iff_var_mem_atoms γ p).mpr hmem)
    simp [hp, restrictVal]
  | top | bot | lambda => simp

private lemma conjOfValuation_extendVal_restrictVal {α : Type*} [DecidableEq α]
    (Γ : Finset (SKFormula α)) (v : α → KleeneThreeChain) :
    conjOfValuation Γ (extendVal Γ (restrictVal Γ v)) = conjOfValuation Γ v := by
  by_cases h : Γ.Nonempty ∧ ∀ γ ∈ Γ, γ.eval v = .top
  · have h' : ∀ γ ∈ Γ, γ.eval (extendVal Γ (restrictVal Γ v)) = .top := fun γ hγ ↦ by
      rw [eval_extendVal_restrictVal hγ, h.2 γ hγ]
    rw [conjOfValuation_eq_of_nonempty h.1 h', conjOfValuation_eq_of_nonempty h.1 h.2]
    congr 1
    rw [Finset.filter_congr fun a ha ↦ by rw [atom_eval_extendVal_restrictVal ha]]
    exact Finset.image_congr fun a ha ↦ by
      simp only [literalOfValuation_def,
        atom_eval_extendVal_restrictVal (Finset.mem_filter.mp ha).1]
  · have h' : ¬(Γ.Nonempty ∧ ∀ γ ∈ Γ, γ.eval (extendVal Γ (restrictVal Γ v)) = .top) :=
      fun ⟨hΓ, hall⟩ ↦ h ⟨hΓ, fun γ hγ ↦ by simpa [eval_extendVal_restrictVal hγ] using hall γ hγ⟩
    rw [conjOfValuation_eq_bot_of_not h', conjOfValuation_eq_bot_of_not h]

/-- The $\mathsf{K}_3$ disjunctive normal form $D_\Gamma := \bigvee_{v(\bigwedge \Gamma) = 1}
C_{\Gamma, v}$ for nonempty `Γ` (quantifying over all finite-support assignments on
`Finset.skVars Γ`, and returning `.bot` if no strictly satisfying valuation exists or `Γ = ∅`). -/
noncomputable def k3DNF {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α)) : SKFormula α :=
  if Γ.Nonempty then
    SKFormula.finOr
      (((Finset.univ : Finset (Finset.skVars Γ → KleeneThreeChain)).filter
        fun w ↦ ∀ γ ∈ Γ, γ.eval (extendVal Γ w) = .top).image
          fun w ↦ conjOfValuation Γ (extendVal Γ w))
  else .bot

lemma k3DNF_def {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α)) :
    k3DNF Γ =
      if Γ.Nonempty then
        SKFormula.finOr
          (((Finset.univ : Finset (Finset.skVars Γ → KleeneThreeChain)).filter
            fun w ↦ ∀ γ ∈ Γ, γ.eval (extendVal Γ w) = .top).image
              fun w ↦ conjOfValuation Γ (extendVal Γ w))
      else .bot :=
  rfl

lemma k3DNF_eq_of_nonempty {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    (hΓ : Γ.Nonempty) :
    k3DNF Γ =
      SKFormula.finOr
        (((Finset.univ : Finset (Finset.skVars Γ → KleeneThreeChain)).filter
          fun w ↦ ∀ γ ∈ Γ, γ.eval (extendVal Γ w) = .top).image
            fun w ↦ conjOfValuation Γ (extendVal Γ w)) := by
  simp [k3DNF_def, hΓ]

@[simp] lemma k3DNF_empty {α : Type*} [DecidableEq α] :
    k3DNF (∅ : Finset (SKFormula α)) = .bot := by simp [k3DNF_def]

/-- If no valuation strictly satisfies `Γ`, then `k3DNF Γ = .bot`. -/
lemma k3DNF_eq_bot_of_not_satisfiable {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    (hsat : ¬ ∃ v : α → KleeneThreeChain, ∀ γ ∈ Γ, γ.eval v = .top) :
    k3DNF Γ = .bot := by
  by_cases hΓ : Γ.Nonempty
  · rw [k3DNF_eq_of_nonempty hΓ]
    have hfilt : ((Finset.univ : Finset (Finset.skVars Γ → KleeneThreeChain)).filter
        fun w ↦ ∀ γ ∈ Γ, γ.eval (extendVal Γ w) = .top) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun w _ hw ↦ hsat ⟨extendVal Γ w, hw⟩
    rw [hfilt, Finset.image_empty, SKFormula.finOr_def, Finset.toList_empty,
      SKFormula.finOrList_nil]
  · simp [k3DNF_def, hΓ]

private lemma exists_k3DNF_disjunct_iff {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α))
    (P : SKFormula α → Prop) :
    (∃ φ ∈ ((Finset.univ : Finset (Finset.skVars Γ → KleeneThreeChain)).filter
        fun w ↦ ∀ γ ∈ Γ, γ.eval (extendVal Γ w) = .top).image
          fun w ↦ conjOfValuation Γ (extendVal Γ w), P φ) ↔
      ∃ v : α → KleeneThreeChain, (∀ γ ∈ Γ, γ.eval v = .top) ∧ P (conjOfValuation Γ v) := by
  constructor
  · rintro ⟨φ, hφ, hp⟩
    rw [Finset.mem_image] at hφ
    obtain ⟨w, hw, rfl⟩ := hφ
    rw [Finset.mem_filter] at hw
    exact ⟨extendVal Γ w, hw.2, hp⟩
  · rintro ⟨v, hv, hp⟩
    refine ⟨conjOfValuation Γ v, Finset.mem_image.mpr ?_, hp⟩
    refine ⟨restrictVal Γ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      conjOfValuation_extendVal_restrictVal Γ v⟩
    intro γ hγ
    rw [eval_extendVal_restrictVal hγ, hv γ hγ]

/-- `k3DNF Γ` evaluates to `.top` under `v'` iff `Γ` is nonempty and some valuation `v` strictly
satisfying `Γ` yields `(conjOfValuation Γ v).eval v' = .top`. -/
theorem eval_k3DNF_eq_top_iff {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α))
    (v' : α → KleeneThreeChain) :
    (k3DNF Γ).eval v' = .top ↔
      Γ.Nonempty ∧ ∃ v : α → KleeneThreeChain,
        (∀ γ ∈ Γ, γ.eval v = .top) ∧ (conjOfValuation Γ v).eval v' = .top := by
  by_cases hΓ : Γ.Nonempty
  · rw [k3DNF_eq_of_nonempty hΓ, SKFormula.eval_finOr_eq_top_iff, exists_k3DNF_disjunct_iff]
    exact (and_iff_right hΓ).symm
  · simp [k3DNF_def, hΓ]

/-- `k3DNF Γ` does not evaluate to `.bot` under `v'` iff `Γ` is nonempty and some valuation `v`
strictly satisfying `Γ` yields `(conjOfValuation Γ v).eval v' ≠ .bot`. -/
theorem eval_k3DNF_ne_bot_iff {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α))
    (v' : α → KleeneThreeChain) :
    (k3DNF Γ).eval v' ≠ .bot ↔
      Γ.Nonempty ∧ ∃ v : α → KleeneThreeChain,
        (∀ γ ∈ Γ, γ.eval v = .top) ∧ (conjOfValuation Γ v).eval v' ≠ .bot := by
  by_cases hΓ : Γ.Nonempty
  · rw [k3DNF_eq_of_nonempty hΓ, SKFormula.eval_finOr_ne_bot_iff, exists_k3DNF_disjunct_iff]
    exact (and_iff_right hΓ).symm
  · simp [k3DNF_def, hΓ]

/-- The propositional variables of `k3DNF Γ` are contained in `Finset.skVars Γ`. -/
lemma vars_k3DNF_subset {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α)) :
    (k3DNF Γ).vars ⊆ Finset.skVars Γ := by
  by_cases hΓ : Γ.Nonempty
  · rw [k3DNF_eq_of_nonempty hΓ]
    intro p hp
    obtain ⟨φ, hφ, hφp⟩ := (Finset.mem_skVars_iff _ _).mp (SKFormula.vars_finOr_subset _ hp)
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hφ
    exact vars_conjOfValuation_subset Γ (extendVal Γ w) hφp
  · simp [k3DNF_def, hΓ]

/-- When `Γ` is nonempty and strictly satisfiable, all atoms of `k3DNF Γ` belong to
`Finset.skAtoms Γ`. -/
lemma atoms_k3DNF_subset {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    (hΓ : Γ.Nonempty) (hsat : ∃ v : α → KleeneThreeChain, ∀ γ ∈ Γ, γ.eval v = .top) :
    (k3DNF Γ).atoms ⊆ Finset.skAtoms Γ := by
  obtain ⟨v, hv⟩ := hsat
  have hne : (((Finset.univ : Finset (Finset.skVars Γ → KleeneThreeChain)).filter
      fun w ↦ ∀ γ ∈ Γ, γ.eval (extendVal Γ w) = .top).image
        fun w ↦ conjOfValuation Γ (extendVal Γ w)).Nonempty :=
    ⟨_, Finset.mem_image.mpr ⟨restrictVal Γ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun γ hγ ↦ by rw [eval_extendVal_restrictVal hγ, hv γ hγ]⟩, rfl⟩⟩
  rw [k3DNF_eq_of_nonempty hΓ, SKFormula.atoms_finOr_of_nonempty hne]
  intro a ha
  obtain ⟨φ, hφ, hfa⟩ := (Finset.mem_skAtoms_iff _ _).mp ha
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hφ
  exact atoms_conjOfValuation_subset hΓ (Finset.mem_filter.mp hw).2 hfa

/-- `Γ` $\mathsf{K}_3$-entails its $\mathsf{K}_3$-DNF `k3DNF Γ` when `Γ` is nonempty. -/
theorem k3Valid_self_k3DNF {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    (hΓ : Γ.Nonempty) : k3Valid Γ {k3DNF Γ} := by
  rw [k3Valid_iff]; intro v; rw [k3Satisfies_iff]; intro hv
  simp only [Finset.mem_singleton, exists_eq_left]
  rw [eval_k3DNF_eq_top_iff]
  exact ⟨hΓ, v, hv, eval_conjOfValuation_eq_top hΓ ((SKFormula.eval_finAnd_eq_top_iff v Γ).mpr hv)⟩

/-- `k3DNF Γ` $\mathsf{K}_3$-entails `SKFormula.finAnd Γ`. -/
theorem k3Valid_k3DNF_finAnd {α : Type*} [DecidableEq α] (Γ : Finset (SKFormula α)) :
    k3Valid {k3DNF Γ} {SKFormula.finAnd Γ} := by
  rw [k3Valid_iff]; intro v'; rw [k3Satisfies_iff]; intro hv'
  simp only [Finset.mem_singleton, forall_eq, exists_eq_left] at hv' ⊢
  rw [eval_k3DNF_eq_top_iff] at hv'
  obtain ⟨hΓ, v, hv, hctop⟩ := hv'
  have hsharp := (eval_conjOfValuation_eq_top_iff hΓ hv).mp hctop
  rw [SKFormula.eval_finAnd_eq_top_iff]
  intro γ hγ
  have hγsharp := hsharp.mono (Finset.coe_subset.mpr (Finset.atoms_subset_skAtoms hγ))
  rw [SKFormula.eval_eq_of_isPartialSharpening (by simp [hv γ hγ]) hγsharp, hv γ hγ]

/-- For any nonempty finite set `Γ`, `k3DNF Γ` is $\mathsf{K}_3$-interderivable with `Γ` and
`SKFormula.finAnd Γ`: `k3Valid Γ {k3DNF Γ}` and `k3Valid {k3DNF Γ} {SKFormula.finAnd Γ}`. -/
theorem k3Valid_k3DNF_of_nonempty {α : Type*} [DecidableEq α] {Γ : Finset (SKFormula α)}
    (hΓ : Γ.Nonempty) :
    k3Valid Γ {k3DNF Γ} ∧ k3Valid {k3DNF Γ} {SKFormula.finAnd Γ} :=
  ⟨k3Valid_self_k3DNF hΓ, k3Valid_k3DNF_finAnd Γ⟩

end K3DNF

section MainTheorem

private def sharpenOn {α : Type*} [DecidableEq α] (C : SKFormula α)
    (v v' : α → KleeneThreeChain) (p : α) : KleeneThreeChain :=
  if SKAtom.var p ∈ C.atoms ∧ v p = .mid then v' p else v p

private lemma sharpenOn_isPartialSharpening_atoms {α : Type*} [DecidableEq α]
    (C : SKFormula α) (v v' : α → KleeneThreeChain) :
    IsPartialSharpening v (sharpenOn C v v') (C.atoms : Set (SKAtom α)) := by
  intro a _ hne
  cases a with
  | var p => simp [sharpenOn, show v p ≠ .mid by simpa using hne]
  | top | bot | lambda => simp

private lemma sharpenOn_isPartialSharpening_sdiff {α : Type*} [DecidableEq α]
    (C : SKFormula α) (Δ : Finset (SKFormula α)) (v v' : α → KleeneThreeChain) :
    IsPartialSharpening v (sharpenOn C v v')
      ((Finset.skAtoms Δ : Set (SKAtom α)) \ (C.atoms : Set (SKAtom α))) := by
  intro a ha _
  cases a with
  | var p => simp [sharpenOn, show SKAtom.var p ∉ C.atoms by simpa using ha.2]
  | top | bot | lambda => simp

private lemma sharpenOn_isPartialSharpening_of_ne_bot {α : Type*} [DecidableEq α]
    {Γ : Finset (SKFormula α)} (hΓ : Γ.Nonempty) {v v' : α → KleeneThreeChain}
    (hv' : ∀ γ ∈ Γ, γ.eval v' = .top) (hc : (conjOfValuation Γ v').eval v ≠ .bot) :
    IsPartialSharpening v' (sharpenOn (conjOfValuation Γ v') v v')
      (Finset.skAtoms Γ : Set (SKAtom α)) := by
  have hne := (eval_conjOfValuation_ne_bot_iff hΓ hv').mp hc
  have hatoms := atoms_conjOfValuation_eq hΓ hv'
  intro a ha hne'
  cases a with
  | var p =>
    have hmem : SKAtom.var p ∈ (conjOfValuation Γ v').atoms := by
      rw [hatoms, Finset.mem_filter]; exact ⟨ha, hne'⟩
    have hcases : v p = v' p ∨ v p = .mid := by simpa using hne (.var p) ha hne'
    by_cases hmid : v p = .mid
    · simp [sharpenOn, hmem, hmid]
    · rcases hcases with heq | hmid'
      · simp [sharpenOn, heq]
      · exact absurd hmid' hmid
  | top | bot | lambda => simp

/-- The set of $\mathsf{ST}$-valid inferences equals the relative product of $\mathbb{K}_3^+$
and $\mathbb{LP}^+$ over singleton formulas, $\mathbb{ST}^+ = \mathbb{K}_3^+ \mid \mathbb{LP}^+$. -/
theorem stValidSet_eq_relProd (α : Type*) :
    stValidSet α = relProd (singletonInferences (SKFormula α)) (k3ValidSet α) (lpValidSet α) := by
  classical
  ext ⟨Γ, Δ⟩
  rw [mem_stValidSet_iff, mem_relProd_iff]
  constructor
  · intro hst
    by_cases hΓ : Γ.Nonempty
    · refine ⟨{k3DNF Γ}, singleton_mem_singletonInferences _, ?_, ?_⟩
      · rw [mem_k3ValidSet_iff]; exact k3Valid_self_k3DNF hΓ
      · rw [mem_lpValidSet_iff, lpValid_iff]
        by_contra! hnot
        obtain ⟨v, hsat⟩ := hnot
        rw [lpSatisfies_iff] at hsat
        simp only [Finset.mem_singleton, forall_eq, not_imp, not_exists,
          not_and, not_ne_iff] at hsat
        obtain ⟨hDne, hΔbot⟩ := hsat
        rw [eval_k3DNF_ne_bot_iff] at hDne
        obtain ⟨_, v', hv', hcne⟩ := hDne
        let vStar := sharpenOn (conjOfValuation Γ v') v v'
        have hsharpΔ : IsPartialSharpening v vStar (Finset.skAtoms Δ : Set (SKAtom α)) :=
          ((sharpenOn_isPartialSharpening_atoms _ v v').union
            (sharpenOn_isPartialSharpening_sdiff _ Δ v v')).mono fun a ha ↦ by
            by_cases hc : a ∈ (conjOfValuation Γ v').atoms <;> simp [ha, hc]
        have hΔStar : ∀ δ ∈ Δ, δ.eval vStar = .bot := by
          intro δ hδ
          have hbot := hΔbot δ hδ
          have hδsharp := hsharpΔ.mono (Finset.coe_subset.mpr (Finset.atoms_subset_skAtoms hδ))
          rw [SKFormula.eval_eq_of_isPartialSharpening (by simp [hbot]) hδsharp, hbot]
        have hCStar : (conjOfValuation Γ v').eval vStar = .top :=
          (eval_conjOfValuation_eq_top_iff hΓ hv').mpr
            (sharpenOn_isPartialSharpening_of_ne_bot hΓ hv' hcne)
        have hDStar : (k3DNF Γ).eval vStar = .top :=
          (eval_k3DNF_eq_top_iff Γ vStar).mpr ⟨hΓ, v', hv', hCStar⟩
        have hfinAndStar : (SKFormula.finAnd Γ).eval vStar = .top := by
          have hk := (k3Valid_iff _ _).mp (k3Valid_k3DNF_finAnd Γ) vStar
          rw [k3Satisfies_iff] at hk
          simp only [Finset.mem_singleton, forall_eq, exists_eq_left] at hk
          exact hk hDStar
        have hstStar := (stValid_iff _ _).mp hst vStar
        rw [stSatisfies_iff] at hstStar
        obtain ⟨δ, hδ, hnebot⟩ :=
          hstStar ((SKFormula.eval_finAnd_eq_top_iff vStar Γ).mp hfinAndStar)
        exact hnebot (hΔStar δ hδ)
    · rw [Finset.not_nonempty_iff_eq_empty] at hΓ; subst hΓ
      refine ⟨{.top}, singleton_mem_singletonInferences _, ?_, ?_⟩
      · rw [mem_k3ValidSet_iff, k3Valid_iff]; intro v; rw [k3Satisfies_iff]; intro _; simp
      · rw [mem_lpValidSet_iff, lpValid_iff]; intro v; rw [lpSatisfies_iff]; intro _
        have hst' := (stValid_iff ∅ Δ).mp hst v
        rw [stSatisfies_iff] at hst'
        exact hst' (by simp)
  · rintro ⟨Θ, hΘ, hk3, hlp⟩
    obtain ⟨φ, rfl⟩ := mem_singletonInferences_iff.mp hΘ
    rw [mem_k3ValidSet_iff, k3Valid_iff] at hk3
    rw [mem_lpValidSet_iff, lpValid_iff] at hlp
    rw [stValid_iff]; intro v; rw [stSatisfies_iff]; intro hv
    have hk := hk3 v; rw [k3Satisfies_iff] at hk
    simp only [Finset.mem_singleton, exists_eq_left] at hk
    have hl := hlp v; rw [lpSatisfies_iff] at hl
    simp only [Finset.mem_singleton, forall_eq] at hl
    exact hl (by simp [hk hv])

end MainTheorem

section RipleyExample

private lemma eval_ripley_lhs_eq_top_iff {α : Type*} (p q : α) (v : α → KleeneThreeChain) :
    (SKFormula.or (.var p) (.and (.var q) (.neg (.var q)))).eval v = .top ↔ v p = .top := by
  simp only [SKFormula.eval_or, SKFormula.eval_and, SKFormula.eval_neg, SKFormula.eval_var]
  cases v p <;> cases v q <;> decide

private lemma eval_ripley_rhs_ne_bot_iff {α : Type*} (p q : α) (v : α → KleeneThreeChain) :
    (SKFormula.and (.var p) (.or (.var q) (.neg (.var q)))).eval v ≠ .bot ↔ v p ≠ .bot := by
  simp only [SKFormula.eval_and, SKFormula.eval_or, SKFormula.eval_neg, SKFormula.eval_var]
  cases v p <;> cases v q <;> decide

private lemma eval_ripley_connecting {α : Type*} (p q : α) (v : α → KleeneThreeChain) :
    (SKFormula.or (.and (.var p) (.var q))
      (.or (.and (.var p) (.neg (.var q))) (.var p))).eval v = v p := by
  simp only [SKFormula.eval_or, SKFormula.eval_and, SKFormula.eval_neg, SKFormula.eval_var]
  cases v p <;> cases v q <;> decide

/-- Ripley's premise $p \lor (q \land \neg q)$ $\mathsf{K}_3$-entails the connecting formula
$(p \land q) \lor (p \land \neg q) \lor p$. -/
theorem k3Valid_ripley_connecting {α : Type*} (p q : α) :
    k3Valid {.or (.var p) (.and (.var q) (.neg (.var q)))}
      {.or (.and (.var p) (.var q)) (.or (.and (.var p) (.neg (.var q))) (.var p))} := by
  rw [k3Valid_iff]
  intro v; rw [k3Satisfies_iff]
  simp only [Finset.mem_singleton, forall_eq, exists_eq_left,
    eval_ripley_lhs_eq_top_iff, eval_ripley_connecting]
  exact id

/-- The connecting formula $(p \land q) \lor (p \land \neg q) \lor p$ $\mathsf{LP}$-entails
Ripley's conclusion $p \land (q \lor \neg q)$. -/
theorem lpValid_ripley_connecting {α : Type*} (p q : α) :
    lpValid {.or (.and (.var p) (.var q)) (.or (.and (.var p) (.neg (.var q))) (.var p))}
      {.and (.var p) (.or (.var q) (.neg (.var q)))} := by
  rw [lpValid_iff]
  intro v; rw [lpSatisfies_iff]
  simp only [Finset.mem_singleton, forall_eq, exists_eq_left,
    eval_ripley_connecting, eval_ripley_rhs_ne_bot_iff]
  exact id

/-- Ripley's inference $p \lor (q \land \neg q) \Rightarrow p \land (q \lor \neg q)$ is
$\mathsf{ST}$-valid (and lies in $\mathbb{K}_3^+ \mid \mathbb{LP}^+$ via the connecting formula). -/
theorem stValid_ripley {α : Type*} (p q : α) :
    stValid {.or (.var p) (.and (.var q) (.neg (.var q)))}
      {.and (.var p) (.or (.var q) (.neg (.var q)))} := by
  rw [← mem_stValidSet_iff, stValidSet_eq_relProd, mem_relProd_iff]
  refine ⟨{.or (.and (.var p) (.var q)) (.or (.and (.var p) (.neg (.var q))) (.var p))},
    singleton_mem_singletonInferences _, ?_, ?_⟩
  · rw [mem_k3ValidSet_iff]; exact k3Valid_ripley_connecting p q
  · rw [mem_lpValidSet_iff]; exact lpValid_ripley_connecting p q

/-- Under every valuation `v`, the $\mathsf{K}_3$-DNF of $\{p \lor (q \land \neg q)\}$
evaluates identically to $(p \land q) \lor (p \land \neg q) \lor p$ (and to $v(p)$). -/
theorem eval_k3DNF_ripley {α : Type*} [DecidableEq α] (p q : α) (v : α → KleeneThreeChain) :
    (k3DNF {.or (.var p) (.and (.var q) (.neg (.var q)))}).eval v =
      (.or (.and (.var p) (.var q))
        (.or (.and (.var p) (.neg (.var q))) (.var p)) : SKFormula α).eval v := by
  let Γ : Finset (SKFormula α) := {.or (.var p) (.and (.var q) (.neg (.var q)))}
  rw [eval_ripley_connecting]
  have hΓ : Γ.Nonempty := ⟨_, Finset.mem_singleton_self _⟩
  cases hv : v p with
  | top =>
    have hsat : ∀ γ ∈ Γ, γ.eval v = .top := fun γ hγ ↦ by
      rw [Finset.mem_singleton] at hγ; subst hγ
      exact (eval_ripley_lhs_eq_top_iff p q v).mpr hv
    rw [eval_k3DNF_eq_top_iff]
    exact ⟨hΓ, v, hsat, eval_conjOfValuation_eq_top hΓ
      ((SKFormula.eval_finAnd_eq_top_iff v Γ).mpr hsat)⟩
  | mid =>
    have hne : (k3DNF Γ).eval v ≠ .bot := by
      rw [eval_k3DNF_ne_bot_iff]
      let v' : α → KleeneThreeChain := fun x ↦ if x = p then .top else .mid
      have hv' : ∀ γ ∈ Γ, γ.eval v' = .top := fun γ hγ ↦ by
        rw [Finset.mem_singleton] at hγ; subst hγ
        exact (eval_ripley_lhs_eq_top_iff p q v').mpr (by simp [v'])
      refine ⟨hΓ, v', hv', ?_⟩
      rw [eval_conjOfValuation_ne_bot_iff hΓ hv']
      intro a ha hne'
      simp only [Γ, Finset.skAtoms_singleton, SKFormula.atoms_or, SKFormula.atoms_and,
        SKFormula.atoms_neg, SKFormula.atoms_var, Finset.mem_union,
        Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · right; simp [hv]
      · exact if hqp : q = p then Or.inr (by simp [hqp, hv])
          else False.elim (hne' (by simp [v', hqp]))
      · exact if hqp : q = p then Or.inr (by simp [hqp, hv])
          else False.elim (hne' (by simp [v', hqp]))
    have hntop : (k3DNF Γ).eval v ≠ .top := by
      intro htop
      have hk := (k3Valid_iff _ _).mp (k3Valid_k3DNF_finAnd Γ) v
      rw [k3Satisfies_iff] at hk
      simp only [Finset.mem_singleton, forall_eq, exists_eq_left,
        SKFormula.eval_finAnd_eq_top_iff] at hk
      have hp := (eval_ripley_lhs_eq_top_iff p q v).mp (hk htop _ (Finset.mem_singleton_self _))
      rw [hv] at hp
      exact absurd hp (by decide)
    cases hD : (k3DNF Γ).eval v with
    | bot => exact absurd hD hne
    | mid => rfl
    | top => exact absurd hD hntop
  | bot =>
    by_contra hne
    change (k3DNF Γ).eval v ≠ .bot at hne
    rw [eval_k3DNF_ne_bot_iff] at hne
    obtain ⟨_, v', hv', hcne⟩ := hne
    have hv'p := (eval_ripley_lhs_eq_top_iff p q v').mp (hv' _ (Finset.mem_singleton_self _))
    have hsat := (eval_conjOfValuation_ne_bot_iff hΓ hv').mp hcne (.var p)
      (by simp [Γ]) (by simp [hv'p])
    simp [hv, hv'p] at hsat

/-- `k3DNF {p ∨ (q ∧ ¬q)}` serves directly as a $\mathsf{K}_3$-consequent for Ripley's premise. -/
theorem k3Valid_ripley_k3DNF {α : Type*} [DecidableEq α] (p q : α) :
    k3Valid {.or (.var p) (.and (.var q) (.neg (.var q)))}
      {k3DNF {.or (.var p) (.and (.var q) (.neg (.var q)))}} :=
  k3Valid_self_k3DNF ⟨_, Finset.mem_singleton_self _⟩

/-- `k3DNF {p ∨ (q ∧ ¬q)}` $\mathsf{LP}$-entails Ripley's conclusion $p \land (q \lor \neg q)$. -/
theorem lpValid_ripley_k3DNF {α : Type*} [DecidableEq α] (p q : α) :
    lpValid {k3DNF {.or (.var p) (.and (.var q) (.neg (.var q)))}}
      {.and (.var p) (.or (.var q) (.neg (.var q)))} := by
  rw [lpValid_iff]
  intro v; rw [lpSatisfies_iff]
  simp only [Finset.mem_singleton, forall_eq, exists_eq_left,
    eval_k3DNF_ripley p q v, eval_ripley_connecting, eval_ripley_rhs_ne_bot_iff]
  exact id

/-- Every atom appearing in `k3DNF {p ∨ (q ∧ ¬q)}` is common to Ripley's premise and conclusion,
witnessing Craig variable- and atom-sharing for the canonical connecting formula. -/
theorem atoms_k3DNF_ripley_subset {α : Type*} [DecidableEq α] (p q : α) :
    (k3DNF {.or (.var p) (.and (.var q) (.neg (.var q)))}).atoms ⊆
      Finset.skAtoms ({.or (.var p) (.and (.var q) (.neg (.var q)))} : Finset (SKFormula α)) ∩
        Finset.skAtoms ({.and (.var p) (.or (.var q) (.neg (.var q)))} : Finset (SKFormula α)) := by
  have hsub : (k3DNF {.or (.var p) (.and (.var q) (.neg (.var q)))}).atoms ⊆
      Finset.skAtoms ({.or (.var p) (.and (.var q) (.neg (.var q)))} : Finset (SKFormula α)) := by
    refine atoms_k3DNF_subset ⟨_, Finset.mem_singleton_self _⟩ ⟨fun _ ↦ .top, ?_⟩
    intro γ hγ
    rw [Finset.mem_singleton] at hγ; subst hγ
    exact (eval_ripley_lhs_eq_top_iff p q _).mpr rfl
  intro a ha
  refine Finset.mem_inter.mpr ⟨hsub ha, ?_⟩
  simpa [Finset.skAtoms_singleton] using hsub ha

end RipleyExample

end Papers.arxiv_2401_03436
