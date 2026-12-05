module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Marin, Paaras Padhiar, "Nested
   Sequents for Quasi-transitive Modal Logics", arXiv:2406.09300 (v1),
   https://arxiv.org/abs/2406.09300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09300.Hilbert

/-!
# Nested Sequent Calculi, Generalized Identity, and Chain-Box Decomposition

This module formalizes Definitions 6–9, Figures 1–3, the `gid` component of **Proposition 1**
(`\label{prop:invadm}`, lines 173–364), and the chain-box overlap decomposition used in
admissibility proofs of Sonia Marin and Paaras Padhiar, *"Nested Sequents for Quasi-transitive
Modal Logics"* (`arXiv:2406.09300v1`):

- Nested sequent derivation trees `Deriv Krules F4rules cutBound Γ` with inductive height
  `Deriv.height` (Definition 7), degree-based cut-rank `Deriv.cutRank` (Definition 8), and
  structural cut-complexity bound `Deriv.maxCutSize`.
- Provability predicates `NKProves` ($\mathsf{nK} + \Diamond_{\mathsf{k}\mathsf{X}}$),
  `NKCutProves` ($\mathsf{nK} + \Diamond_{\mathsf{k}\mathsf{X}} + \mathsf{cut}$),
  `NKCutSizeProves` ($\mathsf{nK} + \Diamond_{\mathsf{k}\mathsf{X}} + \mathsf{cut}_r$), and
  `N4Proves` ($\mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}}$).
- Admissibility of $\mathsf{gid}$ (`gid_admissible`) and chain-box overlap decomposition
  (`ChainBoxShift`, `chain_box_shift`).

## Main declarations

- `Deriv`, `Deriv.height`, `Deriv.cutRank`, `Deriv.maxCutSize`, `NKProves`, `NKCutProves`,
  `NKCutSizeProves`, `N4Proves`, `CutBoundLe`, `Deriv.weakenCutBound`, `Deriv.monoRules`,
  `Deriv.toBoundedMaxCutSize`.
- `gid_admissible`, `ChainBoxShift`, `chain_box_shift`.

## Source correspondence

- `main.tex` (`\label{sec:prelim}`, lines 173–364):
  - Definitions 6–9 & Figures 1–3 (lines 173–290): `Deriv`, `Deriv.height`, `Deriv.cutRank`.
  - Proposition 1 (`\label{prop:invadm}`, lines 291–364): `gid_admissible`.

## Formalization Notes

- Definition 2 (`main.tex:127`) defines `deg(B ∧ C) = deg(B ∨ C) = deg B + deg C` without `+ 1`,
  under which `deg(p ∧ q) = 0`. In `Deriv`, `cutBound : Option ℕ` bounds cut-formula structural
  complexity `Formula.size` (so `some 0` forbids all cuts since `1 ≤ A.size`, while `some (r + 1)`
  reduces to `some r` on strict subformulas), while `Deriv.cutRank` records the paper's `degree`
  supremum verbatim.
-/

namespace Papers.arxiv_2406_09300

universe u

@[expose] public section

/-! ### Nested Sequent Derivation Trees (Definitions 6–8, Figures 1, 2, 4) -/

/-- Nested sequent derivation trees for `nK` extended with `◇_{k n}` (`n ∈ Krules`),
`◇_{4 n}` (`n ∈ F4rules`), and `cut` bounded by `cutBound` on `Formula.size`
(`some 0` = cut-free; `some r` = cuts of `size ≤ r`; `none` = unrestricted cuts). -/
inductive Deriv {Atm : Type u} (Krules F4rules : Set ℕ) (cutBound : Option ℕ) :
    NestedSequent Atm → Type u
  /-- Identity axiom `id`: `Γ { p, \bar{p}, Δ }`. -/
  | id (C : Context Atm) (p : Atm) (Δ : NestedSequent Atm) :
      Deriv Krules F4rules cutBound
        (C.fill (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ))
  /-- Disjunction rule `∨`: `Γ { A, B, Δ } / Γ { A ∨ B, Δ }`. -/
  | or (C : Context Atm) (A B : Formula Atm) (Δ : NestedSequent Atm) :
      Deriv Krules F4rules cutBound
        (C.fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ)) →
      Deriv Krules F4rules cutBound (C.fill (NestedSequent.singleton (.or A B) + Δ))
  /-- Conjunction rule `∧`: `Γ { A, Δ } , Γ { B, Δ } / Γ { A ∧ B, Δ }`. -/
  | and (C : Context Atm) (A B : Formula Atm) (Δ : NestedSequent Atm) :
      Deriv Krules F4rules cutBound (C.fill (NestedSequent.singleton A + Δ)) →
      Deriv Krules F4rules cutBound (C.fill (NestedSequent.singleton B + Δ)) →
      Deriv Krules F4rules cutBound (C.fill (NestedSequent.singleton (.and A B) + Δ))
  /-- Necessity rule `□`: `Γ { [A], Δ } / Γ { □ A, Δ }`. -/
  | box (C : Context Atm) (A : Formula Atm) (Δ : NestedSequent Atm) :
      Deriv Krules F4rules cutBound
        (C.fill (NestedSequent.box (NestedSequent.singleton A) + Δ)) →
      Deriv Krules F4rules cutBound (C.fill (NestedSequent.singleton (.box A) + Δ))
  /-- Possibility rule `◇`: `Γ { ◇ A, [A, Δ], Ξ } / Γ { ◇ A, [Δ], Ξ }`. -/
  | dia (C : Context Atm) (A : Formula Atm) (Δ Ξ : NestedSequent Atm) :
      Deriv Krules F4rules cutBound
        (C.fill (NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ) + Ξ)) →
      Deriv Krules F4rules cutBound
        (C.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ + Ξ))
  /-- Quasi-transitive propagation rule `◇_{k n}` (`n ∈ Krules`, `n = Δs.length + 1 ≥ 1`). -/
  | diak {n : ℕ} (hn : n ∈ Krules) (C : Context Atm) (A : Formula Atm)
      (Δs : List (NestedSequent Atm)) (Δ_last Ξ : NestedSequent Atm)
      (hlen : Δs.length + 1 = n) :
      Deriv Krules F4rules cutBound
        (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ)) →
      Deriv Krules F4rules cutBound
        (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ))
  /-- Modular propagation rule `◇_{4 n}` (`n ∈ F4rules`, `n = Δs.length + 2 > 1`, Fig. 4). -/
  | dia4 {n : ℕ} (hn : n ∈ F4rules) (C : Context Atm) (A : Formula Atm)
      (Δs : List (NestedSequent Atm)) (Δ_last Ξ : NestedSequent Atm)
      (hlen : Δs.length + 2 = n) :
      Deriv Krules F4rules cutBound
        (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) + Ξ)) →
      Deriv Krules F4rules cutBound
        (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ))
  /-- Cut rule `cut`: `Γ { A, Δ } , Γ { \bar{A}, Δ } / Γ { Δ }`. -/
  | cut (C : Context Atm) (A : Formula Atm) (Δ : NestedSequent Atm)
      (hbound : ∀ r : ℕ, cutBound = some r → A.size ≤ r) :
      Deriv Krules F4rules cutBound (C.fill (NestedSequent.singleton A + Δ)) →
      Deriv Krules F4rules cutBound (C.fill (NestedSequent.singleton A.neg + Δ)) →
      Deriv Krules F4rules cutBound (C.fill Δ)

section CalculusProperties

variable {Atm : Type u}

/-- Height `h(π)` of a derivation tree (Definition 7, `main.tex:189-205`). -/
def Deriv.height {Krules F4rules : Set ℕ} {cutBound : Option ℕ} {Γ : NestedSequent Atm} :
    Deriv Krules F4rules cutBound Γ → ℕ
  | .id _ _ _ => 0
  | .or _ _ _ _ d => 1 + d.height
  | .and _ _ _ _ d₁ d₂ => 1 + max d₁.height d₂.height
  | .box _ _ _ d => 1 + d.height
  | .dia _ _ _ _ d => 1 + d.height
  | .diak _ _ _ _ _ _ _ d => 1 + d.height
  | .dia4 _ _ _ _ _ _ _ d => 1 + d.height
  | .cut _ _ _ _ d₁ d₂ => 1 + max d₁.height d₂.height

@[simp] theorem Deriv.height_eqRec {Krules F4rules : Set ℕ} {b : Option ℕ}
    {Γ₁ Γ₂ : NestedSequent Atm} (h : Γ₁ = Γ₂) (d : Deriv Krules F4rules b Γ₂) :
    (h ▸ d).height = d.height := by
  subst h; rfl

@[simp] theorem Deriv.height_id {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (p : Atm) (Δ : NestedSequent Atm) :
    (Deriv.id (Krules := Krules) (F4rules := F4rules) (cutBound := b) C p Δ).height = 0 := rfl

@[simp] theorem Deriv.height_or {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A B : Formula Atm) (Δ : NestedSequent Atm)
    (d : Deriv Krules F4rules b
      (C.fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ))) :
    (Deriv.or C A B Δ d).height = 1 + d.height := rfl

@[simp] theorem Deriv.height_and {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A B : Formula Atm) (Δ : NestedSequent Atm)
    (d₁ : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A + Δ)))
    (d₂ : Deriv Krules F4rules b (C.fill (NestedSequent.singleton B + Δ))) :
    (Deriv.and C A B Δ d₁ d₂).height = 1 + max d₁.height d₂.height := rfl

@[simp] theorem Deriv.height_box {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A : Formula Atm) (Δ : NestedSequent Atm)
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.box (NestedSequent.singleton A) + Δ))) :
    (Deriv.box C A Δ d).height = 1 + d.height := rfl

@[simp] theorem Deriv.height_dia {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A : Formula Atm) (Δ Ξ : NestedSequent Atm)
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      NestedSequent.box (NestedSequent.singleton A + Δ) + Ξ))) :
    (Deriv.dia C A Δ Ξ d).height = 1 + d.height := rfl

@[simp] theorem Deriv.height_diak {Krules F4rules : Set ℕ} {b : Option ℕ} {n : ℕ}
    (hn : n ∈ Krules) (C : Context Atm) (A : Formula Atm)
    (Δs : List (NestedSequent Atm)) (Δ_last Ξ : NestedSequent Atm) (hlen : Δs.length + 1 = n)
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ))) :
    (Deriv.diak hn C A Δs Δ_last Ξ hlen d).height = 1 + d.height := rfl

@[simp] theorem Deriv.height_dia4 {Krules F4rules : Set ℕ} {b : Option ℕ} {n : ℕ}
    (hn : n ∈ F4rules) (C : Context Atm) (A : Formula Atm)
    (Δs : List (NestedSequent Atm)) (Δ_last Ξ : NestedSequent Atm) (hlen : Δs.length + 2 = n)
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) +
        Ξ))) :
    (Deriv.dia4 hn C A Δs Δ_last Ξ hlen d).height = 1 + d.height := rfl

@[simp] theorem Deriv.height_cut {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A : Formula Atm) (Δ : NestedSequent Atm)
    (hbound : ∀ r : ℕ, b = some r → A.size ≤ r)
    (d₁ : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A + Δ)))
    (d₂ : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A.neg + Δ))) :
    (Deriv.cut C A Δ hbound d₁ d₂).height = 1 + max d₁.height d₂.height := rfl

/-- Degree-based cut-rank `r(π)` of a derivation tree (Definition 8, `main.tex:243-249`). -/
def Deriv.cutRank {Krules F4rules : Set ℕ} {cutBound : Option ℕ} {Γ : NestedSequent Atm} :
    Deriv Krules F4rules cutBound Γ → ℕ
  | .id _ _ _ => 0
  | .or _ _ _ _ d => d.cutRank
  | .and _ _ _ _ d₁ d₂ => max d₁.cutRank d₂.cutRank
  | .box _ _ _ d => d.cutRank
  | .dia _ _ _ _ d => d.cutRank
  | .diak _ _ _ _ _ _ _ d => d.cutRank
  | .dia4 _ _ _ _ _ _ _ d => d.cutRank
  | .cut _ A _ _ d₁ d₂ => max A.degree (max d₁.cutRank d₂.cutRank)

@[simp] theorem Deriv.cutRank_eqRec {Krules F4rules : Set ℕ} {b : Option ℕ}
    {Γ₁ Γ₂ : NestedSequent Atm} (h : Γ₁ = Γ₂) (d : Deriv Krules F4rules b Γ₂) :
    (h ▸ d).cutRank = d.cutRank := by
  subst h; rfl

@[simp] theorem Deriv.cutRank_id {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (p : Atm) (Δ : NestedSequent Atm) :
    (Deriv.id (Krules := Krules) (F4rules := F4rules) (cutBound := b) C p Δ).cutRank = 0 := rfl

@[simp] theorem Deriv.cutRank_or {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A B : Formula Atm) (Δ : NestedSequent Atm)
    (d : Deriv Krules F4rules b
      (C.fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ))) :
    (Deriv.or C A B Δ d).cutRank = d.cutRank := rfl

@[simp] theorem Deriv.cutRank_and {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A B : Formula Atm) (Δ : NestedSequent Atm)
    (d₁ : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A + Δ)))
    (d₂ : Deriv Krules F4rules b (C.fill (NestedSequent.singleton B + Δ))) :
    (Deriv.and C A B Δ d₁ d₂).cutRank = max d₁.cutRank d₂.cutRank := rfl

@[simp] theorem Deriv.cutRank_box {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A : Formula Atm) (Δ : NestedSequent Atm)
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.box (NestedSequent.singleton A) + Δ))) :
    (Deriv.box C A Δ d).cutRank = d.cutRank := rfl

@[simp] theorem Deriv.cutRank_dia {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A : Formula Atm) (Δ Ξ : NestedSequent Atm)
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      NestedSequent.box (NestedSequent.singleton A + Δ) + Ξ))) :
    (Deriv.dia C A Δ Ξ d).cutRank = d.cutRank := rfl

@[simp] theorem Deriv.cutRank_diak {Krules F4rules : Set ℕ} {b : Option ℕ} {n : ℕ}
    (hn : n ∈ Krules) (C : Context Atm) (A : Formula Atm)
    (Δs : List (NestedSequent Atm)) (Δ_last Ξ : NestedSequent Atm) (hlen : Δs.length + 1 = n)
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ))) :
    (Deriv.diak hn C A Δs Δ_last Ξ hlen d).cutRank = d.cutRank := rfl

@[simp] theorem Deriv.cutRank_dia4 {Krules F4rules : Set ℕ} {b : Option ℕ} {n : ℕ}
    (hn : n ∈ F4rules) (C : Context Atm) (A : Formula Atm)
    (Δs : List (NestedSequent Atm)) (Δ_last Ξ : NestedSequent Atm) (hlen : Δs.length + 2 = n)
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) +
        Ξ))) :
    (Deriv.dia4 hn C A Δs Δ_last Ξ hlen d).cutRank = d.cutRank := rfl

@[simp] theorem Deriv.cutRank_cut {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A : Formula Atm) (Δ : NestedSequent Atm)
    (hbound : ∀ r : ℕ, b = some r → A.size ≤ r)
    (d₁ : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A + Δ)))
    (d₂ : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A.neg + Δ))) :
    (Deriv.cut C A Δ hbound d₁ d₂).cutRank = max A.degree (max d₁.cutRank d₂.cutRank) := rfl

/-- Maximum structural `Formula.size` of any cut-formula in `π` (`0` if cut-free). -/
def Deriv.maxCutSize {Krules F4rules : Set ℕ} {cutBound : Option ℕ} {Γ : NestedSequent Atm} :
    Deriv Krules F4rules cutBound Γ → ℕ
  | .id _ _ _ => 0
  | .or _ _ _ _ d => d.maxCutSize
  | .and _ _ _ _ d₁ d₂ => max d₁.maxCutSize d₂.maxCutSize
  | .box _ _ _ d => d.maxCutSize
  | .dia _ _ _ _ d => d.maxCutSize
  | .diak _ _ _ _ _ _ _ d => d.maxCutSize
  | .dia4 _ _ _ _ _ _ _ d => d.maxCutSize
  | .cut _ A _ _ d₁ d₂ => max A.size (max d₁.maxCutSize d₂.maxCutSize)

@[simp] theorem Deriv.maxCutSize_cut {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C : Context Atm) (A : Formula Atm) (Δ : NestedSequent Atm)
    (hbound : ∀ r : ℕ, b = some r → A.size ≤ r)
    (d₁ : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A + Δ)))
    (d₂ : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A.neg + Δ))) :
    (Deriv.cut C A Δ hbound d₁ d₂).maxCutSize =
      max A.size (max d₁.maxCutSize d₂.maxCutSize) := rfl

/-- Cut-free provability in `nK + ◇_{k X}`. -/
def NKProves (X : Set ℕ) (Γ : NestedSequent Atm) : Prop :=
  Nonempty (Deriv X ∅ (some 0) Γ)

/-- Provability with unrestricted cuts in `nK + ◇_{k X} + cut`. -/
def NKCutProves (X : Set ℕ) (Γ : NestedSequent Atm) : Prop :=
  Nonempty (Deriv X ∅ none Γ)

/-- Provability with cut complexity bounded by `r` in `nK + ◇_{k X} + cut_r`. -/
def NKCutSizeProves (X : Set ℕ) (r : ℕ) (Γ : NestedSequent Atm) : Prop :=
  Nonempty (Deriv X ∅ (some r) Γ)

/-- Cut-free provability in the modular system `nK + ◇_{4 X}`. -/
def N4Proves (X : Set ℕ) (Γ : NestedSequent Atm) : Prop :=
  Nonempty (Deriv ∅ X (some 0) Γ)

/-- Ordering on `Option ℕ` cut bounds (`some r₁ ≤ some r₂` for `r₁ ≤ r₂`, and `b ≤ none`). -/
def CutBoundLe : Option ℕ → Option ℕ → Prop
  | _, none => True
  | none, some _ => False
  | some r₁, some r₂ => r₁ ≤ r₂

/-- Weakening the cut-complexity bound preserves height and cut-rank. -/
theorem Deriv.weakenCutBound {Krules F4rules : Set ℕ} {b₁ b₂ : Option ℕ} (hb : CutBoundLe b₁ b₂)
    {Γ : NestedSequent Atm} (d : Deriv Krules F4rules b₁ Γ) :
    ∃ d' : Deriv Krules F4rules b₂ Γ, d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  induction d with
  | id C p Δ => exact ⟨.id C p Δ, le_rfl, le_rfl⟩
  | or C A B Δ d ih =>
    rcases ih with ⟨d', hh, hr⟩
    exact ⟨.or C A B Δ d', by simp [Deriv.height]; omega, hr⟩
  | and C A B Δ d₁ d₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hh₁, hr₁⟩
    rcases ih₂ with ⟨d₂', hh₂, hr₂⟩
    exact ⟨.and C A B Δ d₁' d₂', by simp [Deriv.height]; omega, by simp [Deriv.cutRank]; omega⟩
  | box C A Δ d ih =>
    rcases ih with ⟨d', hh, hr⟩
    exact ⟨.box C A Δ d', by simp [Deriv.height]; omega, hr⟩
  | dia C A Δ Ξ d ih =>
    rcases ih with ⟨d', hh, hr⟩
    exact ⟨.dia C A Δ Ξ d', by simp [Deriv.height]; omega, hr⟩
  | diak hn C A Δs Δ_last Ξ hlen d ih =>
    rcases ih with ⟨d', hh, hr⟩
    exact ⟨.diak hn C A Δs Δ_last Ξ hlen d', by simp [Deriv.height]; omega, hr⟩
  | dia4 hn C A Δs Δ_last Ξ hlen d ih =>
    rcases ih with ⟨d', hh, hr⟩
    exact ⟨.dia4 hn C A Δs Δ_last Ξ hlen d', by simp [Deriv.height]; omega, hr⟩
  | cut C A Δ hbound d₁ d₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hh₁, hr₁⟩
    rcases ih₂ with ⟨d₂', hh₂, hr₂⟩
    have hbound' : ∀ r : ℕ, b₂ = some r → A.size ≤ r := by
      intro r hr
      subst hr
      cases b₁ with
      | none => exact False.elim hb
      | some r₁ => exact (hbound r₁ rfl).trans hb
    exact ⟨.cut C A Δ hbound' d₁' d₂',
      by simp [Deriv.height]; omega, by simp [Deriv.cutRank]; omega⟩

/-- Monotonicity of rule sets in `Deriv`. -/
theorem Deriv.monoRules {K₁ K₂ F₁ F₂ : Set ℕ} (hK : K₁ ⊆ K₂) (hF : F₁ ⊆ F₂)
    {b : Option ℕ} {Γ : NestedSequent Atm} (d : Deriv K₁ F₁ b Γ) :
    ∃ d' : Deriv K₂ F₂ b Γ, d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  induction d with
  | id C p Δ => exact ⟨.id C p Δ, le_rfl, le_rfl⟩
  | or C A B Δ d ih =>
    rcases ih with ⟨d', hh, hr⟩
    exact ⟨.or C A B Δ d', by simp [Deriv.height]; omega, hr⟩
  | and C A B Δ d₁ d₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hh₁, hr₁⟩
    rcases ih₂ with ⟨d₂', hh₂, hr₂⟩
    exact ⟨.and C A B Δ d₁' d₂', by simp [Deriv.height]; omega, by simp [Deriv.cutRank]; omega⟩
  | box C A Δ d ih =>
    rcases ih with ⟨d', hh, hr⟩
    exact ⟨.box C A Δ d', by simp [Deriv.height]; omega, hr⟩
  | dia C A Δ Ξ d ih =>
    rcases ih with ⟨d', hh, hr⟩
    exact ⟨.dia C A Δ Ξ d', by simp [Deriv.height]; omega, hr⟩
  | diak hn C A Δs Δ_last Ξ hlen d ih =>
    rcases ih with ⟨d', hh, hr⟩
    exact ⟨.diak (hK hn) C A Δs Δ_last Ξ hlen d', by simp [Deriv.height]; omega, hr⟩
  | dia4 hn C A Δs Δ_last Ξ hlen d ih =>
    rcases ih with ⟨d', hh, hr⟩
    exact ⟨.dia4 (hF hn) C A Δs Δ_last Ξ hlen d', by simp [Deriv.height]; omega, hr⟩
  | cut C A Δ hbound d₁ d₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hh₁, hr₁⟩
    rcases ih₂ with ⟨d₂', hh₂, hr₂⟩
    exact ⟨.cut C A Δ hbound d₁' d₂',
      by simp [Deriv.height]; omega, by simp [Deriv.cutRank]; omega⟩

/-- Every derivation `d : Deriv Krules F4rules b Γ` embeds into `some d.maxCutSize`. -/
theorem Deriv.toBoundedMaxCutSize {Krules F4rules : Set ℕ} {b : Option ℕ} {Γ : NestedSequent Atm}
    (d : Deriv Krules F4rules b Γ) :
    ∃ d' : Deriv Krules F4rules (some d.maxCutSize) Γ, d'.height ≤ d.height := by
  induction d with
  | id C p Δ => exact ⟨.id C p Δ, le_rfl⟩
  | or C A B Δ d ih =>
    rcases ih with ⟨d', hh⟩
    exact ⟨.or C A B Δ d', Nat.add_le_add_left hh 1⟩
  | and C A B Δ d₁ d₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hh₁⟩
    rcases ih₂ with ⟨d₂', hh₂⟩
    obtain ⟨w₁, hw₁, _⟩ := d₁'.weakenCutBound (b₂ := some (max d₁.maxCutSize d₂.maxCutSize))
      (Nat.le_max_left _ _)
    obtain ⟨w₂, hw₂, _⟩ := d₂'.weakenCutBound (b₂ := some (max d₁.maxCutSize d₂.maxCutSize))
      (Nat.le_max_right _ _)
    exact ⟨.and C A B Δ w₁ w₂,
      Nat.add_le_add_left (Nat.max_le.mpr
        ⟨(hw₁.trans hh₁).trans (Nat.le_max_left _ _),
         (hw₂.trans hh₂).trans (Nat.le_max_right _ _)⟩) 1⟩
  | box C A Δ d ih =>
    rcases ih with ⟨d', hh⟩
    exact ⟨.box C A Δ d', Nat.add_le_add_left hh 1⟩
  | dia C A Δ Ξ d ih =>
    rcases ih with ⟨d', hh⟩
    exact ⟨.dia C A Δ Ξ d', Nat.add_le_add_left hh 1⟩
  | diak hn C A Δs Δ_last Ξ hlen d ih =>
    rcases ih with ⟨d', hh⟩
    exact ⟨.diak hn C A Δs Δ_last Ξ hlen d', Nat.add_le_add_left hh 1⟩
  | dia4 hn C A Δs Δ_last Ξ hlen d ih =>
    rcases ih with ⟨d', hh⟩
    exact ⟨.dia4 hn C A Δs Δ_last Ξ hlen d', Nat.add_le_add_left hh 1⟩
  | cut C A Δ _ d₁ d₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁', hh₁⟩
    rcases ih₂ with ⟨d₂', hh₂⟩
    let m := max A.size (max d₁.maxCutSize d₂.maxCutSize)
    obtain ⟨w₁, hw₁, _⟩ := d₁'.weakenCutBound (b₂ := some m)
      ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
    obtain ⟨w₂, hw₂, _⟩ := d₂'.weakenCutBound (b₂ := some m)
      ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
    have hbound' : ∀ r : ℕ, some m = some r → A.size ≤ r := by
      intro r hr
      injection hr with hr'
      subst hr'
      exact Nat.le_max_left _ _
    exact ⟨.cut C A Δ hbound' w₁ w₂,
      Nat.add_le_add_left (Nat.max_le.mpr
        ⟨(hw₁.trans hh₁).trans (Nat.le_max_left _ _),
         (hw₂.trans hh₂).trans (Nat.le_max_right _ _)⟩) 1⟩

/-! ### Generalized Identity `gid` (Proposition 1, Part 1) -/

/-- **Proposition 1 (Part 1)** (`prop:invadm`, `main.tex:294, 300-364`): the generalized
identity rule `gid : Γ { A, \bar{A}, Δ }` is admissible in `nK + ◇_{k X}` (and in every
`Deriv Krules F4rules b`). -/
theorem gid_admissible {Krules F4rules : Set ℕ} {b : Option ℕ} :
    ∀ (s : ℕ) (A : Formula Atm) (C : Context Atm) (Δ : NestedSequent Atm),
      A.size ≤ s →
      Nonempty (Deriv Krules F4rules b
        (C.fill (NestedSequent.singleton A + NestedSequent.singleton A.neg + Δ)))
  | 0, A, _, _, hs => absurd (Formula.size_pos A) (by omega)
  | s + 1, .var p, C, Δ, _ => ⟨.id C p Δ⟩
  | s + 1, .negVar p, C, Δ, _ => by
    have hcomm : C.fill (NestedSequent.singleton (Formula.negVar p) +
        NestedSequent.singleton (Formula.negVar p).neg + Δ) =
        C.fill (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ) := by
      simp only [Formula.neg_negVar]
      congr 1; ac_rfl
    exact ⟨hcomm ▸ .id C p Δ⟩
  | s + 1, .and B D, C, Δ, hs => by
    simp only [Formula.size_and] at hs
    obtain ⟨ihB⟩ := gid_admissible (Krules := Krules) (F4rules := F4rules) (b := b)
      s B C (NestedSequent.singleton D.neg + Δ) (by omega)
    obtain ⟨ihD⟩ := gid_admissible (Krules := Krules) (F4rules := F4rules) (b := b)
      s D C (NestedSequent.singleton B.neg + Δ) (by omega)
    have hB : C.fill (NestedSequent.singleton B +
        (NestedSequent.singleton B.neg + NestedSequent.singleton D.neg + Δ)) =
        C.fill (NestedSequent.singleton B + NestedSequent.singleton B.neg +
          (NestedSequent.singleton D.neg + Δ)) := by
      congr 1; ac_rfl
    have hD : C.fill (NestedSequent.singleton D +
        (NestedSequent.singleton B.neg + NestedSequent.singleton D.neg + Δ)) =
        C.fill (NestedSequent.singleton D + NestedSequent.singleton D.neg +
          (NestedSequent.singleton B.neg + Δ)) := by
      congr 1; ac_rfl
    have hand := Deriv.and C B D (NestedSequent.singleton B.neg + NestedSequent.singleton D.neg + Δ)
      (hB ▸ ihB) (hD ▸ ihD)
    have hor_pre : C.fill (NestedSequent.singleton B.neg + NestedSequent.singleton D.neg +
        (NestedSequent.singleton (Formula.and B D) + Δ)) =
        C.fill (NestedSequent.singleton (Formula.and B D) +
          (NestedSequent.singleton B.neg + NestedSequent.singleton D.neg + Δ)) := by
      congr 1; ac_rfl
    have hor := Deriv.or C B.neg D.neg
      (NestedSequent.singleton (Formula.and B D) + Δ) (hor_pre ▸ hand)
    have hconcl : C.fill (NestedSequent.singleton (Formula.and B D) +
        NestedSequent.singleton (Formula.and B D).neg + Δ) =
        C.fill (NestedSequent.singleton (Formula.or B.neg D.neg) +
          (NestedSequent.singleton (Formula.and B D) + Δ)) := by
      simp only [Formula.neg_and]; congr 1; ac_rfl
    exact ⟨hconcl ▸ hor⟩
  | s + 1, .or B D, C, Δ, hs => by
    simp only [Formula.size_or] at hs
    obtain ⟨ihB⟩ := gid_admissible (Krules := Krules) (F4rules := F4rules) (b := b)
      s B C (NestedSequent.singleton D + Δ) (by omega)
    obtain ⟨ihD⟩ := gid_admissible (Krules := Krules) (F4rules := F4rules) (b := b)
      s D C (NestedSequent.singleton B + Δ) (by omega)
    have hB : C.fill (NestedSequent.singleton B.neg +
        (NestedSequent.singleton B + NestedSequent.singleton D + Δ)) =
        C.fill (NestedSequent.singleton B + NestedSequent.singleton B.neg +
          (NestedSequent.singleton D + Δ)) := by
      congr 1; ac_rfl
    have hD : C.fill (NestedSequent.singleton D.neg +
        (NestedSequent.singleton B + NestedSequent.singleton D + Δ)) =
        C.fill (NestedSequent.singleton D + NestedSequent.singleton D.neg +
          (NestedSequent.singleton B + Δ)) := by
      congr 1; ac_rfl
    have hand := Deriv.and C B.neg D.neg
      (NestedSequent.singleton B + NestedSequent.singleton D + Δ) (hB ▸ ihB) (hD ▸ ihD)
    have hor_pre : C.fill (NestedSequent.singleton B + NestedSequent.singleton D +
        (NestedSequent.singleton (Formula.and B.neg D.neg) + Δ)) =
        C.fill (NestedSequent.singleton (Formula.and B.neg D.neg) +
          (NestedSequent.singleton B + NestedSequent.singleton D + Δ)) := by
      congr 1; ac_rfl
    have hor := Deriv.or C B D
      (NestedSequent.singleton (Formula.and B.neg D.neg) + Δ) (hor_pre ▸ hand)
    have hconcl : C.fill (NestedSequent.singleton (Formula.or B D) +
        NestedSequent.singleton (Formula.or B D).neg + Δ) =
        C.fill (NestedSequent.singleton (Formula.or B D) +
          (NestedSequent.singleton (Formula.and B.neg D.neg) + Δ)) := by
      simp only [Formula.neg_or]; congr 1; ac_rfl
    exact ⟨hconcl ▸ hor⟩
  | s + 1, .box B, C, Δ, hs => by
    simp only [Formula.size_box] at hs
    let C' := C.compose (.box (NestedSequent.singleton (.dia B.neg) + Δ) (.hole 0))
    obtain ⟨ih⟩ := gid_admissible (Krules := Krules) (F4rules := F4rules) (b := b)
      s B C' 0 (by omega)
    have h1 : C.fill (NestedSequent.singleton (.dia B.neg) +
        NestedSequent.box (NestedSequent.singleton B.neg + NestedSequent.singleton B) + Δ) =
        C'.fill (NestedSequent.singleton B + NestedSequent.singleton B.neg + 0) := by
      simp only [C', Context.fill_compose, Context.fill_box, Context.fill_hole]
      congr 1; ac_rfl
    have hdia := Deriv.dia C B.neg (NestedSequent.singleton B) Δ (h1 ▸ ih)
    have h2 : C.fill (NestedSequent.box (NestedSequent.singleton B) +
        (NestedSequent.singleton (.dia B.neg) + Δ)) =
        C.fill (NestedSequent.singleton (.dia B.neg) +
          NestedSequent.box (NestedSequent.singleton B) + Δ) := by
      congr 1; ac_rfl
    have hbox := Deriv.box C B (NestedSequent.singleton (.dia B.neg) + Δ) (h2 ▸ hdia)
    have hconcl : C.fill (NestedSequent.singleton (Formula.box B) +
        NestedSequent.singleton (Formula.box B).neg + Δ) =
        C.fill (NestedSequent.singleton (Formula.box B) +
          (NestedSequent.singleton (.dia B.neg) + Δ)) := by
      simp only [Formula.neg_box]; congr 1; ac_rfl
    exact ⟨hconcl ▸ hbox⟩
  | s + 1, .dia B, C, Δ, hs => by
    simp only [Formula.size_dia] at hs
    let C' := C.compose (.box (NestedSequent.singleton (.dia B) + Δ) (.hole 0))
    obtain ⟨ih⟩ := gid_admissible (Krules := Krules) (F4rules := F4rules) (b := b)
      s B C' 0 (by omega)
    have h1 : C.fill (NestedSequent.singleton (.dia B) +
        NestedSequent.box (NestedSequent.singleton B + NestedSequent.singleton B.neg) + Δ) =
        C'.fill (NestedSequent.singleton B + NestedSequent.singleton B.neg + 0) := by
      simp only [C', Context.fill_compose, Context.fill_box, Context.fill_hole]
      congr 1; ac_rfl
    have hdia := Deriv.dia C B (NestedSequent.singleton B.neg) Δ (h1 ▸ ih)
    have h2 : C.fill (NestedSequent.box (NestedSequent.singleton B.neg) +
        (NestedSequent.singleton (.dia B) + Δ)) =
        C.fill (NestedSequent.singleton (.dia B) +
          NestedSequent.box (NestedSequent.singleton B.neg) + Δ) := by
      congr 1; ac_rfl
    have hbox := Deriv.box C B.neg (NestedSequent.singleton (.dia B) + Δ) (h2 ▸ hdia)
    have hconcl : C.fill (NestedSequent.singleton (Formula.dia B) +
        NestedSequent.singleton (Formula.dia B).neg + Δ) =
        C.fill (NestedSequent.singleton (Formula.dia B).neg +
          (NestedSequent.singleton (Formula.dia B) + Δ)) := by
      simp only [Formula.neg_dia]; congr 1; ac_rfl
    exact ⟨hconcl ▸ hbox⟩

/-! ### Chain-Box Overlap Decomposition -/

theorem fill_chain_append (Δs₁ Δs₂ : List (NestedSequent Atm)) (Γ' : NestedSequent Atm) :
    (Context.chain (Δs₁ ++ Δs₂)).fill Γ' =
      (Context.chain Δs₁).fill ((Context.chain Δs₂).fill Γ') := by
  induction Δs₁ with
  | nil => simp
  | cons Δ Δs₁ ih => simp [ih]

theorem chain_box_eq (Δs : List (NestedSequent Atm)) (Δ_last : NestedSequent Atm) :
    ∃ M : NestedSequent Atm, (Context.chain Δs).fill (NestedSequent.box Δ_last) =
      NestedSequent.box M := by
  cases Δs with
  | nil => exact ⟨Δ_last, by simp⟩
  | cons d ds => exact ⟨d + (Context.chain ds).fill (NestedSequent.box Δ_last), by simp⟩

/-- Positional classification of a hole `C_in.fill X` inside an iterated chain box
`(Context.chain Δs).fill (NestedSequent.box Δ_last)`. -/
inductive ChainBoxShift (F : Formula Atm)
    (Δs : List (NestedSequent Atm)) (Δ_last : NestedSequent Atm)
    (C_in : Context Atm) (X Y : NestedSequent Atm) : Prop
  /-- The hole is the trivial root `.hole 0` matching the entire chain box. -/
  | root :
      C_in = .hole 0 →
      X = (Context.chain Δs).fill (NestedSequent.box Δ_last) →
      ChainBoxShift F Δs Δ_last C_in X Y
  /-- The hole sits at the outer box itself, so `C_in.fill Y` only appends `Δ_out`. -/
  | outer (Δ_out : NestedSequent Atm) :
      C_in.fill Y = (Context.chain Δs).fill (NestedSequent.box Δ_last) + Δ_out →
      ChainBoxShift F Δs Δ_last C_in X Y
  /-- The hole lies strictly inside one of the side sequents `Δ_i` or inside `Δ_last`. -/
  | inner (Δs' : List (NestedSequent Atm)) (Δ_last' : NestedSequent Atm) (C_pre : Context Atm) :
      Δs'.length = Δs.length →
      C_pre.fill X =
        (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton F + Δ_last)) →
      C_pre.fill Y =
        (Context.chain Δs').fill (NestedSequent.box (NestedSequent.singleton F + Δ_last')) →
      C_in.fill Y = (Context.chain Δs').fill (NestedSequent.box Δ_last') →
      ChainBoxShift F Δs Δ_last C_in X Y
  /-- The hole sits at the root of a chain node `Δ_mid + box M_tail` and swallows `box M_tail`. -/
  | swallow (Δs_pre : List (NestedSequent Atm)) (Δ_mid : NestedSequent Atm)
      (Δs_tail : List (NestedSequent Atm)) (Γ₁ X' : NestedSequent Atm) :
      Δs = Δs_pre ++ (Δ_mid :: Δs_tail) →
      Δ_mid = Γ₁ + X' →
      X = X' + (Context.chain Δs_tail).fill (NestedSequent.box Δ_last) →
      C_in.fill Y = (Context.chain Δs_pre).fill (NestedSequent.box (Γ₁ + Y)) →
      ChainBoxShift F Δs Δ_last C_in X Y

/-- Structural decomposition when
`(Context.chain Δs).fill (NestedSequent.box Δ_last) = C_in.fill X`. -/
theorem chain_box_shift (F : Formula Atm)
    (Δs : List (NestedSequent Atm)) (Δ_last : NestedSequent Atm)
    (C_in : Context Atm) (X Y : NestedSequent Atm)
    (h : (Context.chain Δs).fill (NestedSequent.box Δ_last) = C_in.fill X) :
    ChainBoxShift F Δs Δ_last C_in X Y := by
  induction Δs generalizing C_in with
  | nil =>
    simp only [Context.fill_chain_nil] at h ⊢
    cases C_in with
    | hole Ξ =>
      simp only [Context.fill_hole] at h ⊢
      have hm : Δ_last ∈ Ξ.boxes + X.boxes := by
        have hb := congrArg NestedSequent.boxes h
        simp only [NestedSequent.boxes_box, NestedSequent.boxes_add] at hb
        have hmem : Δ_last ∈ ({Δ_last} : Multiset (NestedSequent Atm)) := by simp
        rwa [hb] at hmem
      rcases Multiset.mem_add.mp hm with hΞ | hX
      · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_boxes_iff.mp hΞ
        refine .outer (Ξ' + Y) ?_
        simp only [Context.fill_hole, Context.fill_chain_nil, hΞ']
        ac_rfl
      · obtain ⟨X', hX'⟩ := NestedSequent.mem_boxes_iff.mp hX
        have h0 : Ξ + X' = 0 := by
          apply NestedSequent.add_right_cancel (Δ := NestedSequent.box Δ_last)
          calc
            (Ξ + X') + NestedSequent.box Δ_last = Ξ + (NestedSequent.box Δ_last + X') := by ac_rfl
            _ = Ξ + X := by rw [← hX']
            _ = NestedSequent.box Δ_last := h.symm
            _ = 0 + NestedSequent.box Δ_last := by rw [zero_add]
        rcases NestedSequent.add_eq_zero_iff.mp h0 with ⟨hΞ0, hX'0⟩
        exact .root (by rw [hΞ0]) (by simp [hX', hX'0])
    | box Ξ C_last =>
      simp only [Context.fill_box] at h ⊢
      have h' : NestedSequent.box Δ_last + 0 = NestedSequent.box (C_last.fill X) + Ξ := by
        simpa [add_comm] using h
      rcases NestedSequent.box_add_eq_box_add h' with ⟨hΔ, hΞ0⟩ | ⟨Γ, h0, _⟩
      · subst hΞ0
        refine .inner [] (C_last.fill Y)
          (.box 0 (C_last.addOuter (NestedSequent.singleton F)))
          rfl ?_ ?_ ?_
        · simp [hΔ]
        · simp
        · simp
      · exfalso
        exact NestedSequent.box_ne_zero _ (NestedSequent.add_eq_zero_iff.mp h0.symm).1
  | cons Δ₀ Δs ih =>
    simp only [Context.fill_chain_cons] at h ⊢
    cases C_in with
    | hole Ξ =>
      simp only [Context.fill_hole] at h ⊢
      let M := Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last)
      change NestedSequent.box M = Ξ + X at h
      have hm : M ∈ Ξ.boxes + X.boxes := by
        have hb := congrArg NestedSequent.boxes h
        simp only [NestedSequent.boxes_box, NestedSequent.boxes_add] at hb
        have hmem : M ∈ ({M} : Multiset (NestedSequent Atm)) := by simp
        rwa [hb] at hmem
      rcases Multiset.mem_add.mp hm with hΞ | hX
      · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_boxes_iff.mp hΞ
        refine .outer (Ξ' + Y) ?_
        simp only [Context.fill_hole, Context.fill_chain_cons, hΞ', M]
        ac_rfl
      · obtain ⟨X', hX'⟩ := NestedSequent.mem_boxes_iff.mp hX
        have h0 : Ξ + X' = 0 := by
          apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M)
          calc
            (Ξ + X') + NestedSequent.box M = Ξ + (NestedSequent.box M + X') := by ac_rfl
            _ = Ξ + X := by rw [← hX']
            _ = NestedSequent.box M := h.symm
            _ = 0 + NestedSequent.box M := by rw [zero_add]
        rcases NestedSequent.add_eq_zero_iff.mp h0 with ⟨hΞ0, hX'0⟩
        exact .root (by rw [hΞ0])
          (by rw [hX', hX'0, add_zero]; simp only [Context.fill_chain_cons, M])
    | box Ξ C_in' =>
      simp only [Context.fill_box] at h ⊢
      have h' : NestedSequent.box (Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last)) + 0 =
          NestedSequent.box (C_in'.fill X) + Ξ := by
        simpa [add_comm] using h
      rcases NestedSequent.box_add_eq_box_add h' with ⟨hin, hΞ0⟩ | ⟨Γ, h0, _⟩
      · subst hΞ0
        let B_tail := (Context.chain Δs).fill (NestedSequent.box Δ_last)
        rcases chain_box_eq Δs Δ_last with ⟨M_tail, hM_tail⟩
        cases C_in' with
        | hole Γ₁ =>
          simp only [Context.fill_hole] at hin
          have hm : M_tail ∈ Γ₁.boxes + X.boxes := by
            have hb := congrArg NestedSequent.boxes hin
            simp only [NestedSequent.boxes_add, hM_tail, NestedSequent.boxes_box] at hb
            have hmem : M_tail ∈ Δ₀.boxes + {M_tail} := by simp
            rwa [hb] at hmem
          rcases Multiset.mem_add.mp hm with hΓ₁ | hX
          · obtain ⟨Γ₁', hΓ₁'⟩ := NestedSequent.mem_boxes_iff.mp hΓ₁
            have hΔ₀ : Δ₀ = Γ₁' + X := by
              apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M_tail)
              calc
                Δ₀ + NestedSequent.box M_tail = Δ₀ + B_tail := by
                  dsimp only [B_tail]; rw [hM_tail]
                _ = Γ₁ + X := hin
                _ = (NestedSequent.box M_tail + Γ₁') + X := by rw [hΓ₁']
                _ = (Γ₁' + X) + NestedSequent.box M_tail := by ac_rfl
            refine .inner ((Γ₁' + Y) :: Δs) Δ_last
              (.box 0 (.hole (Γ₁' + (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F + Δ_last)))))
              rfl ?_ ?_ ?_
            · simp only [Context.fill_box, Context.fill_hole, Context.fill_chain_cons, zero_add]
              congr 1
              calc
                Γ₁' + (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F + Δ_last)) + X
                  = (Γ₁' + X) + (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F + Δ_last)) := by ac_rfl
                _ = Δ₀ + (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F + Δ_last)) := by rw [hΔ₀]
            · simp only [Context.fill_box, Context.fill_hole, Context.fill_chain_cons, zero_add]
              congr 1; ac_rfl
            · simp only [Context.fill_box, Context.fill_hole, Context.fill_chain_cons, zero_add,
                hΓ₁', hM_tail]
              congr 1; ac_rfl
          · obtain ⟨X', hX'⟩ := NestedSequent.mem_boxes_iff.mp hX
            have hΔ₀ : Δ₀ = Γ₁ + X' := by
              apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M_tail)
              calc
                Δ₀ + NestedSequent.box M_tail = Δ₀ + B_tail := by
                  dsimp only [B_tail]; rw [hM_tail]
                _ = Γ₁ + X := hin
                _ = Γ₁ + (NestedSequent.box M_tail + X') := by rw [hX']
                _ = (Γ₁ + X') + NestedSequent.box M_tail := by ac_rfl
            refine .swallow [] Δ₀ Δs Γ₁ X' rfl hΔ₀ ?_ ?_
            · rw [hX', hM_tail, add_comm]
            · simp
        | box Γ₁ C_sub =>
          simp only [Context.fill_box] at hin
          have hm : C_sub.fill X ∈ Δ₀.boxes + B_tail.boxes := by
            have hb := congrArg NestedSequent.boxes hin
            simp only [NestedSequent.boxes_add, NestedSequent.boxes_box] at hb
            have hmem : C_sub.fill X ∈ Γ₁.boxes + {C_sub.fill X} := by simp
            rwa [← hb] at hmem
          rcases Multiset.mem_add.mp hm with hΔ₀ | hB
          · obtain ⟨Δ₀', hΔ₀'⟩ := NestedSequent.mem_boxes_iff.mp hΔ₀
            have hΓ₁ : Γ₁ = Δ₀' + B_tail := by
              apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C_sub.fill X))
              calc
                Γ₁ + NestedSequent.box (C_sub.fill X) = Δ₀ + B_tail := hin.symm
                _ = (NestedSequent.box (C_sub.fill X) + Δ₀') + B_tail := by rw [hΔ₀']
                _ = (Δ₀' + B_tail) + NestedSequent.box (C_sub.fill X) := by ac_rfl
            let Δ₀_new := Δ₀' + NestedSequent.box (C_sub.fill Y)
            refine .inner (Δ₀_new :: Δs) Δ_last
              (.box 0 (.box (Δ₀' + (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F + Δ_last))) C_sub))
              rfl ?_ ?_ ?_
            · simp only [Context.fill_box, Context.fill_chain_cons, zero_add, hΔ₀']
              congr 1; ac_rfl
            · simp only [Δ₀_new, Context.fill_box, Context.fill_chain_cons, zero_add]
              congr 1; ac_rfl
            · simp only [Δ₀_new, B_tail, Context.fill_box, Context.fill_chain_cons, zero_add, hΓ₁]
              congr 1; ac_rfl
          · have hB_eq : B_tail = NestedSequent.box (C_sub.fill X) := by
              dsimp only [B_tail] at hB ⊢
              rw [hM_tail, NestedSequent.boxes_box, Multiset.mem_singleton] at hB
              rw [hM_tail, hB]
            have hΓ₁ : Γ₁ = Δ₀ := by
              apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C_sub.fill X))
              calc
                Γ₁ + NestedSequent.box (C_sub.fill X) = Δ₀ + B_tail := hin.symm
                _ = Δ₀ + NestedSequent.box (C_sub.fill X) := by rw [hB_eq]
            rcases ih (.box 0 C_sub) (by simpa using hB_eq) with
              ⟨hroot, _⟩ |
              ⟨Δ_out, h_out⟩ |
              ⟨Δs', Δ_last', C_pre_sub, hlen', hpreX, hpreY, hinY⟩ |
              ⟨Δs_pre, Δ_mid, Δs_t, Γ₁_i, X'_i, hΔs_eq, hΔ_mid, hX_i, hinY⟩
            · cases hroot
            · have h_out' : NestedSequent.box (C_sub.fill Y) + 0 =
                  NestedSequent.box M_tail + Δ_out := by
                simpa [hM_tail] using h_out
              rcases NestedSequent.box_add_eq_box_add h_out' with ⟨hsub, hΔout0⟩ | ⟨Γ, h0, _⟩
              · subst hΔout0
                refine .outer 0 ?_
                simp only [Context.fill_box, Context.fill_chain_cons, zero_add, add_zero, hΓ₁,
                  hsub, hM_tail]
              · exfalso
                exact NestedSequent.box_ne_zero _ (NestedSequent.add_eq_zero_iff.mp h0.symm).1
            · refine .inner (Δ₀ :: Δs') Δ_last'
                (.box 0 (C_pre_sub.addOuter Δ₀))
                (by simp [hlen']) ?_ ?_ ?_
              · simp only [Context.fill_box, Context.fill_addOuter, Context.fill_chain_cons,
                  zero_add, hpreX]
              · simp only [Context.fill_box, Context.fill_addOuter, Context.fill_chain_cons,
                  zero_add, hpreY]
              · simp only [Context.fill_box, Context.fill_chain_cons, zero_add, hΓ₁]
                have hinY' : NestedSequent.box (C_sub.fill Y) =
                    (Context.chain Δs').fill (NestedSequent.box Δ_last') := by
                  simpa using hinY
                rw [hinY']
            · refine .swallow (Δ₀ :: Δs_pre) Δ_mid Δs_t Γ₁_i X'_i
                (by simp [hΔs_eq]) hΔ_mid hX_i ?_
              simp only [Context.fill_box, Context.fill_chain_cons, zero_add] at hinY ⊢
              rw [hΓ₁, hinY]
      · exfalso
        exact NestedSequent.box_ne_zero _ (NestedSequent.add_eq_zero_iff.mp h0.symm).1

end CalculusProperties

end

end Papers.arxiv_2406_09300
