module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim K. Weinstein, Tamara Alshammari,
   Kalle G. Timperi, Mehdi Bennis, Steven M. LaValle, "An Internal Model Principle For Robots",
   arXiv:2406.11237 (v1), https://arxiv.org/abs/2406.11237. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11237.Coupling
public import Papers.arxiv_2406_11237.Refinement
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Find

/-!
# Internal Model Principle, Chirality, Pointed Sensors, and Group Actions

This module formalizes Section 3 (*Application to Internal and External Systems*) of
Weinstein--Alshammari--Timperi--Bennis--LaValle, *An Internal Model Principle For Robots*
(`arXiv:2406.11237v1`):

- **Main Equivalence Theorem (`thm:Main1`, `main_internal_external_quotient_iso`)**:
  for a strongly connected external system `E : TauCeti.DFAO U X Y`, an initial state `x₀ : X`,
  and any equivalence relation `R : Setoid X`, the internal minimal sufficient refinement quotient
  `(DFAO.free U).quotient ((DFAO.free U).msr (R.comap (historyHom E x₀))) _` is
  transition-isomorphic to `E.quotient (E.msr R) _`.
- **Symmetry theorem**: `E` admits a non-trivial autobisimulation iff `E.msr E.outputKer ≠ ⊥`,
  and admitting a non-trivial automorphism implies `E.msr E.outputKer ≠ ⊥`.
- **Chirality (`IsChiral`)** and **Chiral internal model recovery (`cor:ReversibleID`,
  `chiral_internal_model_iso`)**: when `E` is strongly connected and chiral
  (`E.msr E.outputKer = ⊥`), the exploratory quotient `(DFAO.free U) / msr (ker (h ∘ f̂_{x₀}))`
  is transition-isomorphic to `E` itself.
- **Surpriselessness of the chiral internal quotient (`chiral_quotient_surpriseless`)**:
  viewing the quotient `(DFAO.free U) / msr (ker (h ∘ f̂_{x₀}))` as an exploratory internal
  system via `ofExploratory`, its coupling with `E` starting at `(x₀, ⟦[]⟧)` is surpriseless
  (matching `MAth.tex:729-736`).
- **Minimal distinguishability & pointedness (`IsMinimallyDistinguishing`, `IsPointedEquiv`,
  `IsPointedLabel`, `thm:Pointed`, `cor:Main1`)**:
  every strongly connected minimally distinguishing system with a pointed equivalence relation
  satisfies `M.msr R = ⊥` (fixing the benign `$X$`/`$S$` notation slip in the source statement),
  so every strongly connected minimally distinguishing external system with a pointed sensor map
  recovers `E` up to isomorphism from its internal sensory indistinguishability quotient.
- **Group action corollary (`cor:GroupAction`)**:
  in the source paper (`MAth.tex:855-864`), `cor:GroupAction` assumes only that `U ⊆ G` generates
  `G` as a *group* (`Subgroup.closure U = ⊤`), whereas transition actions of words `List U` only
  apply positive powers of elements of `U`. When `U` does not generate `G` as a monoid (for
  example `G = ℤ`, `U = {1}` acting transitively by translation), the DTS restricted to `X × U` is
  not even strongly connected (`Examples.lean` exhibits the compiling counterexample). We
  formalize three sharp, true versions:
  - `groupAction_internal_model_of_submonoid_closure`: when `U` generates `G` as a *monoid*
    (`Submonoid.closure (U : Set G) = ⊤`), the restricted external system is strongly connected
    and minimally distinguishing, so internal model recovery applies;
  - `groupAction_internal_model_of_symm`: when `U` is symmetric (`∀ u ∈ U, u⁻¹ ∈ U`) and
    generates `G` as a group, `Submonoid.closure U = ⊤` follows without torsion;
  - `groupAction_internal_model_of_isTorsion`: for a torsion group (in particular any finite
    group, matching Fig. 2's `ℤ/4ℤ`), `Subgroup.closure U = ⊤` implies
    `Submonoid.closure U = ⊤`, recovering the exact conclusion for finite/periodic groups.

## Main declarations

- `Papers.arxiv_2406_11237.main_internal_external_quotient_iso` (`thm:Main1`)
- `Papers.arxiv_2406_11237.exists_nontrivial_autobisimulation_iff` (`thm:Symmetry`)
- `Papers.arxiv_2406_11237.IsChiral`, `Papers.arxiv_2406_11237.chiral_internal_model_iso`
  (`cor:ReversibleID`), `Papers.arxiv_2406_11237.chiral_quotient_surpriseless`
- `Papers.arxiv_2406_11237.IsMinimallyDistinguishing`,
  `Papers.arxiv_2406_11237.IsPointedEquiv`,
  `Papers.arxiv_2406_11237.IsPointedLabel`
- `Papers.arxiv_2406_11237.msr_eq_bot_of_minimallyDistinguishing_of_pointed` (`thm:Pointed`)
- `Papers.arxiv_2406_11237.pointed_minimallyDistinguishing_internal_model_iso` (`cor:Main1`)
- `Papers.arxiv_2406_11237.groupAction_internal_model_of_submonoid_closure`,
  `Papers.arxiv_2406_11237.groupAction_internal_model_of_symm`,
  `Papers.arxiv_2406_11237.groupAction_internal_model_of_isTorsion` (`cor:GroupAction`)

## Source correspondence

Corresponds to `MAth.tex`, Section 3 (L594–L871):
- `MAth.tex:644-651` (`thm:Main1`): `main_internal_external_quotient_iso`
- `MAth.tex:666-678` (`thm:Symmetry`, automorphism theorem):
  `exists_nontrivial_autobisimulation_iff`, `automorphism_msr_ne_bot`
- `MAth.tex:695-736` (chiral, `cor:ReversibleID`, surpriseless quotient corollary):
  `IsChiral`, `chiral_internal_model_iso`, `chiral_quotient_surpriseless`
- `MAth.tex:740-756` (pointed, minimally distinguishing, `thm:Pointed`):
  `IsPointedEquiv`, `IsMinimallyDistinguishing`,
  `msr_eq_bot_of_minimallyDistinguishing_of_pointed`
- `MAth.tex:827-837` (`cor:Main1`):
  `IsPointedLabel`, `pointed_minimallyDistinguishing_internal_model_iso`
- `MAth.tex:855-864` (`cor:GroupAction`):
  `groupAction_internal_model_of_submonoid_closure`,
  `groupAction_internal_model_of_symm`, `groupAction_internal_model_of_isTorsion`

## Formalization Notes

- `MAth.tex:855-864` (`cor:GroupAction`): group generation `Subgroup.closure U = ⊤` alone does
  not imply reachability by positive-length words over `U` when elements of `U` have infinite
  order and `U ≠ U⁻¹` (counterexample with `G = ℤ`, `U = {1}` in `Examples.lean`). Adding
  monoid generation `Submonoid.closure (U : Set G) = ⊤`, symmetric generators, or
  torsion/finiteness restores strong connectedness and the full conclusion.
-/

@[expose] public section

namespace Papers.arxiv_2406_11237

open TauCeti

section Applications

universe u v w z

variable {U : Type u} {Y : Type v} {X : Type w} {Δ : Type z}

/-- Let `E : DFAO U X Y` be strongly connected with initial state `x₀ : X`, and let `R : Setoid X`
be any equivalence relation on `X`. Writing `E_I = (DFAO.free U).msr (R.comap (historyHom E x₀))`
and `E_X = E.msr R`, the quotient `(DFAO.free U) / E_I` is transition-isomorphic to
`E / E_X`. -/
noncomputable def main_internal_external_quotient_iso (E : DFAO U X Y)
    (hconn : E.IsStronglyConnected) (x₀ : X) (R : Setoid X) :
    DFAO.Iso
      ((DFAO.free U).quotient ((DFAO.free U).msr (R.comap (historyHom E x₀)))
        ((DFAO.free U).isSufficient_msr _))
      (E.quotient (E.msr R) (E.isSufficient_msr R)) := by
  let f := historyHom E x₀
  have hf : f.IsEpimorphism := historyHom_epimorphism E hconn x₀
  have hcomm :
      (DFAO.free U).msr (R.comap f) = (E.msr R).comap f :=
    msr_comap_commute f hf R
  have hIso := (DFAO.free U).quotientComapIso f hf (E.msr R) (E.isSufficient_msr R)
  let eCongr :
      DFAO.Iso
        ((DFAO.free U).quotient ((DFAO.free U).msr (R.comap f)) ((DFAO.free U).isSufficient_msr _))
        ((DFAO.free U).quotient ((E.msr R).comap f)
          ((DFAO.free U).isSufficient_comap f (E.isSufficient_msr R))) :=
    { toEquiv := Quotient.congr (Equiv.refl (List U)) (fun {a b} ↦ by rw [hcomm]; rfl)
      map_step' := fun q u ↦ by
        induction q using Quotient.inductionOn with
        | h w => rfl }
  exact eCongr.trans hIso

/-- Evaluation of `main_internal_external_quotient_iso` on a word class `⟦w⟧`. -/
@[simp]
theorem main_internal_external_quotient_iso_apply_mk (E : DFAO U X Y)
    (hconn : E.IsStronglyConnected) (x₀ : X) (R : Setoid X) (w : List U) :
    main_internal_external_quotient_iso E hconn x₀ R (Quotient.mk _ w) =
      Quotient.mk (E.msr R) (E.evalFrom x₀ w) := by
  dsimp [main_internal_external_quotient_iso]
  change (DFAO.free U).quotientComapIso (historyHom E x₀) (historyHom_epimorphism E hconn x₀)
      (E.msr R) (E.isSufficient_msr R)
      (Quotient.mk ((E.msr R).comap (historyHom E x₀)) w) = _
  rw [DFAO.quotientComapIso_apply_mk]
  rfl

/-- An environment `E` has a non-trivial autobisimulation iff `E.msr E.outputKer ≠ ⊥`. -/
theorem exists_nontrivial_autobisimulation_iff (E : DFAO U X Y) :
    (∃ R : SetRel X X, E.IsAutobisimulation R ∧ ∃ x x' : X, x ≠ x' ∧ (x, x') ∈ R) ↔
      E.msr E.outputKer ≠ ⊥ :=
  E.exists_nontrivial_autobisimulation_iff_msr_ne_bot

/-- If there is a non-trivial transition automorphism of `E` preserving `E.output`, then
`E.msr E.outputKer ≠ ⊥`. -/
theorem automorphism_msr_ne_bot (E : DFAO U X Y) (e : DFAO.Iso E E)
    (hlab : ∀ x : X, E.output (e x) = E.output x) (hne : ∃ x : X, e x ≠ x) :
    E.msr E.outputKer ≠ ⊥ :=
  E.msr_ne_bot_of_nontrivial_automorphism e hlab hne

/-- An external system `E` is *chiral* (`IsChiral`) when `E.msr E.outputKer = ⊥`. -/
def IsChiral (E : DFAO U X Y) : Prop :=
  E.msr E.outputKer = ⊥

/-- Definitional expansion of `IsChiral`. -/
lemma isChiral_def (E : DFAO U X Y) : IsChiral E = (E.msr E.outputKer = ⊥) := rfl

/-- Characterization of `IsChiral`. -/
@[simp]
theorem isChiral_iff (E : DFAO U X Y) : IsChiral E ↔ E.msr E.outputKer = ⊥ := Iff.rfl

/-- Sensory indistinguishability relation on `List U` induced by `E` starting at `x₀`:
two action histories `w, w'` are related iff
`E.output (E.evalFrom x₀ w) = E.output (E.evalFrom x₀ w')`. -/
def sensoryIndistinguishability (E : DFAO U X Y) (x₀ : X) : Setoid (List U) :=
  E.outputKer.comap (historyHom E x₀)

/-- Membership in `sensoryIndistinguishability E x₀`. -/
@[simp]
theorem sensoryIndistinguishability_iff (E : DFAO U X Y) (x₀ : X) {w w' : List U} :
    sensoryIndistinguishability E x₀ w w' ↔
      E.output (E.evalFrom x₀ w) = E.output (E.evalFrom x₀ w') :=
  Iff.rfl

/-- If `E` is strongly connected and chiral (`E.msr E.outputKer = ⊥`), then
`(DFAO.free U) / msr (sensoryIndistinguishability E x₀)` is transition-isomorphic to `E`. -/
noncomputable def chiral_internal_model_iso (E : DFAO U X Y)
    (hconn : E.IsStronglyConnected) (x₀ : X) (hchiral : IsChiral E) :
    DFAO.Iso
      ((DFAO.free U).quotient ((DFAO.free U).msr (sensoryIndistinguishability E x₀))
        ((DFAO.free U).isSufficient_msr _))
      E := by
  have hMain := main_internal_external_quotient_iso E hconn x₀ E.outputKer
  have hbot : E.msr E.outputKer = ⊥ := hchiral
  let eCongr :
      DFAO.Iso
        (E.quotient (E.msr E.outputKer) (E.isSufficient_msr E.outputKer))
        (E.quotient ⊥ E.isSufficient_bot) :=
    { toEquiv := Quotient.congr (Equiv.refl X) (fun {a b} ↦ by rw [hbot]; rfl)
      map_step' := fun q u ↦ by
        induction q using Quotient.inductionOn with
        | h x => rfl }
  exact (hMain.trans eCongr).trans E.quotientBotIso

/-- Evaluation of `chiral_internal_model_iso` on a word class `⟦w⟧`. -/
@[simp]
theorem chiral_internal_model_iso_apply_mk (E : DFAO U X Y)
    (hconn : E.IsStronglyConnected) (x₀ : X) (hchiral : IsChiral E) (w : List U) :
    chiral_internal_model_iso E hconn x₀ hchiral (Quotient.mk _ w) = E.evalFrom x₀ w := by
  have hMain := main_internal_external_quotient_iso_apply_mk E hconn x₀ E.outputKer w
  change E.quotientBotIso
      (Quotient.congr (Equiv.refl X) (fun {a b} ↦ by rw [hchiral]; rfl)
        (main_internal_external_quotient_iso E hconn x₀ E.outputKer (Quotient.mk _ w))) = _
  rw [hMain]
  rfl

/-- Viewing `Q := (DFAO.free U) / msr (sensoryIndistinguishability E x₀)` as an exploratory
internal system `ofExploratory Q`, the pair `(x₀, ⟦[]⟧)` is always surpriseless in
`coupledSystem E (ofExploratory Q)`. -/
theorem quotient_sensoryIndistinguishability_surpriseless (E : DFAO U X Y) (x₀ : X) :
    let Q := (DFAO.free U).quotient ((DFAO.free U).msr (sensoryIndistinguishability E x₀))
      ((DFAO.free U).isSufficient_msr _)
    IsSurpriseless E (ofExploratory (Y := Y) Q) x₀ (Quotient.mk _ []) := by
  intro Q w w' heq
  rw [intDiamond_ofExploratory, intDiamond_ofExploratory] at heq
  have hmk : ∀ v : List U, Q.evalFrom (Quotient.mk _ []) v = Quotient.mk _ v := by
    intro v
    have hq := (DFAO.free U).quotient_evalFrom
      ((DFAO.free U).msr (sensoryIndistinguishability E x₀))
      ((DFAO.free U).isSufficient_msr _) [] v
    simp [Q]
  rw [hmk w, hmk w'] at heq
  have hmsr :
      (DFAO.free U).msr (sensoryIndistinguishability E x₀) w w' :=
    Quotient.exact heq
  have hnil := hmsr []
  simpa [sensoryIndistinguishability] using hnil

/-- Under `hconn : E.IsStronglyConnected` and `hchiral : IsChiral E`, let
`Q := (DFAO.free U) / msr (sensoryIndistinguishability E x₀)` and let
`e : DFAO.Iso Q E := chiral_internal_model_iso E hconn x₀ hchiral`. Viewing `e` as a bisimulation
in `coupledSystem E (ofExploratory Q)` over the induced labeling `E.output ∘ e`, `(x₀, ⟦[]⟧)` is
bisimulation-equivalent and surpriseless. -/
theorem chiral_quotient_surpriseless (E : DFAO U X Y)
    (hconn : E.IsStronglyConnected) (x₀ : X) (hchiral : IsChiral E) :
    let Q := (DFAO.free U).quotient ((DFAO.free U).msr (sensoryIndistinguishability E x₀))
      ((DFAO.free U).isSufficient_msr _)
    let e := chiral_internal_model_iso E hconn x₀ hchiral
    IsBisimulationEquiv E (ofExploratory (Y := Y) Q) (E.output ∘ e) x₀ (Quotient.mk _ []) ∧
      IsSurpriseless E (ofExploratory (Y := Y) Q) x₀ (Quotient.mk _ []) := by
  intro Q e
  have he₀ : e (Quotient.mk _ []) = x₀ := by
    change chiral_internal_model_iso E hconn x₀ hchiral (Quotient.mk _ []) = x₀
    rw [chiral_internal_model_iso_apply_mk, DFAO.evalFrom_nil]
  have hbis : IsBisimulationEquiv E (ofExploratory (Y := Y) Q) (E.output ∘ e) x₀
      (Quotient.mk _ []) := by
    let R : SetRel X (Quotient ((DFAO.free U).msr (sensoryIndistinguishability E x₀))) :=
      {p | p.1 = e p.2}
    refine ⟨R, he₀.symm, ?_, ?_⟩
    · intro x q hxq u
      change x = e q at hxq
      change E.step x u = e ((ofExploratory (Y := Y) Q).step q (u, E.output x))
      rw [ofExploratory_step, hxq, e.map_step]
    · intro x q hxq
      change x = e q at hxq
      rw [hxq]
      rfl
  exact ⟨hbis, (isSurpriseless_of_isBisimulationEquiv E (ofExploratory (Y := Y) Q) hbis).2⟩

/-- An equivalence relation `R` on `X` is *pointed* (`IsPointedEquiv`) if it has a singleton
equivalence class `{x₀}`. -/
def IsPointedEquiv (R : Setoid X) : Prop :=
  ∃ x₀ : X, ∀ x : X, R x₀ x → x = x₀

/-- Definitional expansion of `IsPointedEquiv`. -/
lemma isPointedEquiv_def (R : Setoid X) :
    IsPointedEquiv R = ∃ x₀ : X, ∀ x : X, R x₀ x → x = x₀ := rfl

/-- Characterization of `IsPointedEquiv`. -/
@[simp]
theorem isPointedEquiv_iff (R : Setoid X) :
    IsPointedEquiv R ↔ ∃ x₀ : X, ∀ x : X, R x₀ x → x = x₀ := Iff.rfl

/-- A labeling `h : X → Y` is *pointed* (`IsPointedLabel`) if `Setoid.ker h` is pointed, i.e.,
there is some `y : Y` with a unique preimage (or `x₀ : X` uniquely identified by `h x₀`). -/
def IsPointedLabel (h : X → Y) : Prop :=
  IsPointedEquiv (Setoid.ker h)

/-- Characterization of `IsPointedLabel`. -/
theorem isPointedLabel_iff (h : X → Y) :
    IsPointedLabel h ↔ ∃ x₀ : X, ∀ x : X, h x₀ = h x → x = x₀ := Iff.rfl

/-- A DTS (modeled by `M : DFAO α σ Δ`) is *minimally distinguishing* (`IsMinimallyDistinguishing`)
if whenever `M.step s₁ a = M.step s₂ a = s₀`, at least one of `s₀ = s₁`, `s₁ = s₂`, or `s₀ = s₂`
holds. -/
def IsMinimallyDistinguishing {α : Type u} {σ : Type w} {Δ : Type z}
    (M : DFAO α σ Δ) : Prop :=
  ∀ s₀ s₁ s₂ : σ, ∀ a : α, M.step s₁ a = s₀ → M.step s₂ a = s₀ →
    s₀ = s₁ ∨ s₁ = s₂ ∨ s₀ = s₂

/-- Definitional expansion of `IsMinimallyDistinguishing`. -/
lemma isMinimallyDistinguishing_def {α : Type u} {σ : Type w} {Δ : Type z}
    (M : DFAO α σ Δ) :
    IsMinimallyDistinguishing M =
      ∀ s₀ s₁ s₂ : σ, ∀ a : α, M.step s₁ a = s₀ → M.step s₂ a = s₀ →
        s₀ = s₁ ∨ s₁ = s₂ ∨ s₀ = s₂ := rfl

/-- Characterization of `IsMinimallyDistinguishing`. -/
@[simp]
theorem isMinimallyDistinguishing_iff {α : Type u} {σ : Type w} {Δ : Type z}
    (M : DFAO α σ Δ) :
    IsMinimallyDistinguishing M ↔
      ∀ s₀ s₁ s₂ : σ, ∀ a : α, M.step s₁ a = s₀ → M.step s₂ a = s₀ →
        s₀ = s₁ ∨ s₁ = s₂ ∨ s₀ = s₂ := Iff.rfl

private lemma exists_min_length_path {α : Type u} {σ : Type w} {Δ : Type z}
    (M : DFAO α σ Δ) (hconn : M.IsStronglyConnected) (s s₀ : σ) :
    ∃ w : List α, M.evalFrom s w = s₀ ∧
      ∀ w' : List α, M.evalFrom s w' = s₀ → w.length ≤ w'.length := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ M.evalFrom s w = s₀ := by
    obtain ⟨w, hw⟩ := hconn s s₀
    exact ⟨w.length, w, rfl, hw⟩
  obtain ⟨w, hwlen, hweval⟩ := Nat.find_spec hex
  refine ⟨w, hweval, fun w' hw' ↦ ?_⟩
  rw [hwlen]
  exact Nat.find_min' hex ⟨w', rfl, hw'⟩

private lemma min_path_drop_last_eq {α : Type u} {σ : Type w} {Δ : Type z}
    (M : DFAO α σ Δ) (s₀ : σ) :
    ∀ k : ℕ, ∀ s₁ s₂ : σ, ∀ w : List α,
      w.length = k →
      M.evalFrom s₁ w = s₀ →
      M.evalFrom s₂ w = s₀ →
      (∀ w' : List α, M.evalFrom s₁ w' = s₀ → w.length ≤ w'.length) →
      (∀ w' : List α, M.evalFrom s₂ w' = s₀ → w.length ≤ w'.length) →
      IsMinimallyDistinguishing M →
      s₁ = s₂ := by
  intro k
  induction k with
  | zero =>
    intro s₁ s₂ w hw h1 h2 _ _ _
    have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil
    simp only [DFAO.evalFrom_nil] at h1 h2
    exact h1.trans h2.symm
  | succ k ih =>
    intro s₁ s₂ w hw h1 h2 hmin₁ hmin₂ hmd
    cases w with
    | nil => simp at hw
    | cons a t =>
      have ht : t.length = k := by simpa using hw
      have h1' : M.evalFrom (M.step s₁ a) t = s₀ := by
        simpa [DFAO.evalFrom_cons] using h1
      have h2' : M.evalFrom (M.step s₂ a) t = s₀ := by
        simpa [DFAO.evalFrom_cons] using h2
      have hmin₁' : ∀ w', M.evalFrom (M.step s₁ a) w' = s₀ → t.length ≤ w'.length := by
        intro w' hw'
        have hle := hmin₁ (a :: w') (by simpa [DFAO.evalFrom_cons] using hw')
        simpa using hle
      have hmin₂' : ∀ w', M.evalFrom (M.step s₂ a) w' = s₀ → t.length ≤ w'.length := by
        intro w' hw'
        have hle := hmin₂ (a :: w') (by simpa [DFAO.evalFrom_cons] using hw')
        simpa using hle
      have hstep_eq : M.step s₁ a = M.step s₂ a :=
        ih (M.step s₁ a) (M.step s₂ a) t ht h1' h2' hmin₁' hmin₂' hmd
      rcases hmd (M.step s₁ a) s₁ s₂ a rfl hstep_eq.symm with h01 | h12 | h02
      · have hle := hmin₁ t (by rw [← h01]; exact h1')
        omega
      · exact h12
      · have hle := hmin₂ t (by rw [← h02, hstep_eq]; exact h2')
        omega

/-- Let `M` be strongly connected and minimally distinguishing. If `R` is a pointed equivalence
relation on `σ`, then `M.msr R = ⊥`. -/
theorem msr_eq_bot_of_minimallyDistinguishing_of_pointed {α : Type u} {σ : Type w} {Δ : Type z}
    (M : DFAO α σ Δ) (hconn : M.IsStronglyConnected) (hmin : IsMinimallyDistinguishing M)
    {R : Setoid σ} (hpt : IsPointedEquiv R) :
    M.msr R = ⊥ := by
  obtain ⟨s₀, hs₀⟩ := hpt
  ext s₁ s₂
  refine ⟨fun hmsr ↦ ?_, fun h ↦ by subst h; exact (M.msr R).refl _⟩
  obtain ⟨w₁, hw₁, hmin₁⟩ := exists_min_length_path M hconn s₁ s₀
  obtain ⟨w₂, hw₂, hmin₂⟩ := exists_min_length_path M hconn s₂ s₀
  rcases le_total w₁.length w₂.length with hle | hle
  · have hrel : R (M.evalFrom s₁ w₁) (M.evalFrom s₂ w₁) := (M.msr_iff R).mp hmsr w₁
    rw [hw₁] at hrel
    have hw₂' : M.evalFrom s₂ w₁ = s₀ := hs₀ _ hrel
    have heqlen : w₁.length = w₂.length := le_antisymm hle (hmin₂ w₁ hw₂')
    have hmin₂' : ∀ w' : List α, M.evalFrom s₂ w' = s₀ → w₁.length ≤ w'.length := by
      intro w' hw'
      rw [heqlen]
      exact hmin₂ w' hw'
    exact min_path_drop_last_eq M s₀ w₁.length s₁ s₂ w₁ rfl hw₁ hw₂' hmin₁ hmin₂' hmin
  · have hrel : R (M.evalFrom s₂ w₂) (M.evalFrom s₁ w₂) := R.symm ((M.msr_iff R).mp hmsr w₂)
    rw [hw₂] at hrel
    have hw₁' : M.evalFrom s₁ w₂ = s₀ := hs₀ _ hrel
    have heqlen : w₂.length = w₁.length := le_antisymm hle (hmin₁ w₂ hw₁')
    have hmin₁' : ∀ w' : List α, M.evalFrom s₁ w' = s₀ → w₂.length ≤ w'.length := by
      intro w' hw'
      rw [heqlen]
      exact hmin₁ w' hw'
    exact (min_path_drop_last_eq M s₀ w₂.length s₂ s₁ w₂ rfl hw₂ hw₁' hmin₂ hmin₁' hmin).symm

/-- Let `E` be a strongly connected, minimally distinguishing external system with initial state
`x₀ : X` and pointed sensor mapping `IsPointedLabel E.output`. Then
`(DFAO.free U) / msr (sensoryIndistinguishability E x₀)` is transition-isomorphic to `E`. -/
noncomputable def pointed_minimallyDistinguishing_internal_model_iso (E : DFAO U X Y)
    (hconn : E.IsStronglyConnected) (hmin : IsMinimallyDistinguishing E)
    (hpt : IsPointedLabel E.output) (x₀ : X) :
    DFAO.Iso
      ((DFAO.free U).quotient ((DFAO.free U).msr (sensoryIndistinguishability E x₀))
        ((DFAO.free U).isSufficient_msr _))
      E :=
  chiral_internal_model_iso E hconn x₀
    (msr_eq_bot_of_minimallyDistinguishing_of_pointed E hconn hmin hpt)

section GroupActions

/-- External system on `X` induced by a right action map `X → G → X` restricted to generators
`U : Set G`, with sensor map `h : X → Y` and initial state `x₀ : X`. -/
def groupActionExternal {G : Type u} (U : Set G) (act : X → G → X)
    (x₀ : X) (h : X → Y) : DFAO U X Y where
  step x u := act x u.1
  start := x₀
  output := h

/-- Step of `groupActionExternal`. -/
@[simp]
theorem groupActionExternal_step {G : Type u} (U : Set G) (act : X → G → X)
    (x₀ : X) (h : X → Y) (x : X) (u : U) :
    (groupActionExternal U act x₀ h).step x u = act x u.1 := rfl

private lemma groupActionExternal_evalFrom {G : Type u} [Group G] (U : Set G) (act : X → G → X)
    (h_one : ∀ x : X, act x 1 = x)
    (h_mul : ∀ (x : X) (g₁ g₂ : G), act (act x g₁) g₂ = act x (g₁ * g₂))
    (x₀ : X) (h : X → Y) (x : X) (w : List U) :
    (groupActionExternal U act x₀ h).evalFrom x w =
      act x (w.map Subtype.val).prod := by
  induction w generalizing x with
  | nil => simp [h_one]
  | cons u w ih =>
    rw [DFAO.evalFrom_cons, groupActionExternal_step, ih, List.map_cons, List.prod_cons, h_mul]

/-- Every right group action restricted to a subset `U ⊆ G` is minimally distinguishing (since
right multiplication by `u⁻¹` makes transitions injective in the state). -/
theorem groupActionExternal_isMinimallyDistinguishing {G : Type u} [Group G]
    (U : Set G) (act : X → G → X)
    (h_one : ∀ x : X, act x 1 = x)
    (h_mul : ∀ (x : X) (g₁ g₂ : G), act (act x g₁) g₂ = act x (g₁ * g₂))
    (x₀ : X) (h : X → Y) :
    IsMinimallyDistinguishing (groupActionExternal U act x₀ h) := by
  intro s₀ s₁ s₂ u hs₁ hs₂
  right; left
  have h1 : act s₁ u.1 = s₀ := hs₁
  have h2 : act s₂ u.1 = s₀ := hs₂
  calc
    s₁ = act s₁ (u.1 * u.1⁻¹) := by rw [mul_inv_cancel, h_one]
    _ = act (act s₁ u.1) u.1⁻¹ := (h_mul s₁ u.1 u.1⁻¹).symm
    _ = act (act s₂ u.1) u.1⁻¹ := by rw [h1, h2]
    _ = act s₂ (u.1 * u.1⁻¹) := h_mul s₂ u.1 u.1⁻¹
    _ = s₂ := by rw [mul_inv_cancel, h_one]

private lemma exists_word_of_mem_submonoid_closure {G : Type u} [Monoid G] (U : Set G)
    {g : G} (hg : g ∈ Submonoid.closure U) :
    ∃ w : List U, (w.map Subtype.val).prod = g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact ⟨[⟨x, hx⟩], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨wx, rfl⟩ := ihx
    obtain ⟨wy, rfl⟩ := ihy
    exact ⟨wx ++ wy, by simp⟩

/-- When `U` generates `G` as a monoid and `act` is transitive, `groupActionExternal` is
strongly connected. -/
theorem groupActionExternal_isStronglyConnected {G : Type u} [Group G]
    (U : Set G) (hgen : Submonoid.closure U = ⊤)
    (act : X → G → X)
    (h_one : ∀ x : X, act x 1 = x)
    (h_mul : ∀ (x : X) (g₁ g₂ : G), act (act x g₁) g₂ = act x (g₁ * g₂))
    (htrans : ∀ x₁ x₂ : X, ∃ g : G, act x₁ g = x₂)
    (x₀ : X) (h : X → Y) :
    (groupActionExternal U act x₀ h).IsStronglyConnected := by
  intro x₁ x₂
  obtain ⟨g, hg⟩ := htrans x₁ x₂
  have hmem : g ∈ Submonoid.closure U := by rw [hgen]; trivial
  obtain ⟨w, hw⟩ := exists_word_of_mem_submonoid_closure U hmem
  refine ⟨w, ?_⟩
  rw [groupActionExternal_evalFrom U act h_one h_mul, hw, hg]

/-- Suppose `G` is a group generated as a monoid by `U ⊆ G`, acting transitively on `X` on the
right, with a pointed sensor map `h : X → Y`. Then the exploratory quotient
`(DFAO.free U) / msr (sensoryIndistinguishability (groupActionExternal U act x₀ h) x₀)` is
transition-isomorphic to `groupActionExternal U act x₀ h`. -/
noncomputable def groupAction_internal_model_of_submonoid_closure {G : Type u} [Group G]
    (U : Set G) (hgen : Submonoid.closure U = ⊤)
    (act : X → G → X)
    (h_one : ∀ x : X, act x 1 = x)
    (h_mul : ∀ (x : X) (g₁ g₂ : G), act (act x g₁) g₂ = act x (g₁ * g₂))
    (htrans : ∀ x₁ x₂ : X, ∃ g : G, act x₁ g = x₂)
    (h : X → Y) (hpt : IsPointedLabel h) (x₀ : X) :
    DFAO.Iso
      ((DFAO.free U).quotient
        ((DFAO.free U).msr (sensoryIndistinguishability (groupActionExternal U act x₀ h) x₀))
        ((DFAO.free U).isSufficient_msr _))
      (groupActionExternal U act x₀ h) :=
  pointed_minimallyDistinguishing_internal_model_iso
    (groupActionExternal U act x₀ h)
    (groupActionExternal_isStronglyConnected U hgen act h_one h_mul htrans x₀ h)
    (groupActionExternal_isMinimallyDistinguishing U act h_one h_mul x₀ h)
    hpt x₀

private lemma mem_submonoid_of_isTorsion {G : Type u} [Group G]
    (htor : ∀ g : G, IsOfFinOrder g) (U : Set G) {g : G} (hg : g ∈ Subgroup.closure U) :
    g ∈ Submonoid.closure U := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact Submonoid.subset_closure hx
  | one => exact one_mem _
  | mul x y _ _ ihx ihy => exact mul_mem ihx ihy
  | inv x _ ihx =>
    obtain ⟨n, hnpos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor x)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
    have hpow : x⁻¹ = x ^ k := by
      have : x * x ^ k = 1 := by
        calc
          x * x ^ k = x ^ (k + 1) := (pow_succ' x k).symm
          _ = x ^ n := by rw [hk]
          _ = 1 := hn
      exact inv_eq_of_mul_eq_one_right this
    rw [hpow]
    exact pow_mem ihx k

/-- For a torsion group (every element has finite order, in particular every finite group),
group-closure `Subgroup.closure U = ⊤` implies monoid-closure `Submonoid.closure U = ⊤`. -/
theorem submonoid_closure_eq_top_of_isTorsion {G : Type u} [Group G]
    (htor : ∀ g : G, IsOfFinOrder g) (U : Set G) (hgen : Subgroup.closure U = ⊤) :
    Submonoid.closure U = ⊤ := by
  rw [eq_top_iff]
  intro g _
  exact mem_submonoid_of_isTorsion htor U (by rw [hgen]; trivial)

/-- When `G` is a torsion group (for instance any finite group) generated as a group by `U ⊆ G`,
a transitive right group action restricted to `U` with a pointed sensor map recovers the
environment from the exploratory quotient. -/
noncomputable def groupAction_internal_model_of_isTorsion {G : Type u} [Group G]
    (htor : ∀ g : G, IsOfFinOrder g) (U : Set G) (hgen : Subgroup.closure U = ⊤)
    (act : X → G → X)
    (h_one : ∀ x : X, act x 1 = x)
    (h_mul : ∀ (x : X) (g₁ g₂ : G), act (act x g₁) g₂ = act x (g₁ * g₂))
    (htrans : ∀ x₁ x₂ : X, ∃ g : G, act x₁ g = x₂)
    (h : X → Y) (hpt : IsPointedLabel h) (x₀ : X) :
    DFAO.Iso
      ((DFAO.free U).quotient
        ((DFAO.free U).msr (sensoryIndistinguishability (groupActionExternal U act x₀ h) x₀))
        ((DFAO.free U).isSufficient_msr _))
      (groupActionExternal U act x₀ h) :=
  groupAction_internal_model_of_submonoid_closure U
    (submonoid_closure_eq_top_of_isTorsion htor U hgen) act h_one h_mul htrans h hpt x₀

/-- For a symmetric generating subset `U ⊆ G` (`∀ u ∈ U, u⁻¹ ∈ U`), group-closure
`Subgroup.closure U = ⊤` implies monoid-closure `Submonoid.closure U = ⊤`. -/
theorem submonoid_closure_eq_top_of_symm {G : Type u} [Group G]
    (U : Set G) (hsymm : ∀ u ∈ U, u⁻¹ ∈ U) (hgen : Subgroup.closure U = ⊤) :
    Submonoid.closure U = ⊤ := by
  have hinv : ∀ x ∈ Submonoid.closure U, x⁻¹ ∈ Submonoid.closure U := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem u hu => exact Submonoid.subset_closure (hsymm u hu)
    | one => simp
    | mul x y _ _ ihx ihy =>
      rw [mul_inv_rev]
      exact mul_mem ihy ihx
  let S : Subgroup G :=
    { toSubmonoid := Submonoid.closure U
      inv_mem' := fun hx ↦ hinv _ hx }
  have hle : Subgroup.closure U ≤ S :=
    Subgroup.closure_le (K := S) |>.mpr fun u hu ↦ Submonoid.subset_closure hu
  rw [eq_top_iff]
  intro g _
  exact hle (by rw [hgen]; trivial)

/-- When `U ⊆ G` is symmetric (`∀ u ∈ U, u⁻¹ ∈ U`) and generates `G` as a group,
`Submonoid.closure U = ⊤`, so the internal model isomorphism holds without any torsion
hypothesis. -/
noncomputable def groupAction_internal_model_of_symm {G : Type u} [Group G]
    (U : Set G) (hsymm : ∀ u ∈ U, u⁻¹ ∈ U) (hgen : Subgroup.closure U = ⊤)
    (act : X → G → X)
    (h_one : ∀ x : X, act x 1 = x)
    (h_mul : ∀ (x : X) (g₁ g₂ : G), act (act x g₁) g₂ = act x (g₁ * g₂))
    (htrans : ∀ x₁ x₂ : X, ∃ g : G, act x₁ g = x₂)
    (h : X → Y) (hpt : IsPointedLabel h) (x₀ : X) :
    DFAO.Iso
      ((DFAO.free U).quotient
        ((DFAO.free U).msr (sensoryIndistinguishability (groupActionExternal U act x₀ h) x₀))
        ((DFAO.free U).isSufficient_msr _))
      (groupActionExternal U act x₀ h) :=
  groupAction_internal_model_of_submonoid_closure U
    (submonoid_closure_eq_top_of_symm U hsymm hgen)
    act h_one h_mul htrans h hpt x₀

end GroupActions

end Applications

end Papers.arxiv_2406_11237
