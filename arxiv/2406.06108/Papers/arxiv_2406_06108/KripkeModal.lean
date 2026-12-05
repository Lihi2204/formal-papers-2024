module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoff Sutcliffe, Alexander Steen, Pascal
   Fontaine, Lydia Kondylidou, "The TPTP Format for Interpretations", arXiv:2406.06108,
   https://arxiv.org/abs/2406.06108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06108.TFFManySorted
public import Cslib.Logics.Modal.Unimodal.Cube
import Mathlib.Data.Fintype.Pi

/-!
# First-Order Modal Kripke Interpretations (NXF / TXF)

This module formalizes the TPTP format for first-order modal Kripke interpretations, actualist
world-domain semantics, global and local satisfaction, splitting and world-universal compaction,
modal logic underspecification (using `Cslib.Logics.Modal.Unimodal.Cube`), and relational classical
verification soundness and completeness from Geoff Sutcliffe, Alexander Steen, Pascal Fontaine,
and Lydia Kondylidou, *"The TPTP Format for Interpretations"* (`arXiv:2406.06108`, Section 2.2
`main.tex:314-332` and Section 4 `main.tex:895-1180`).

## Main definitions

- `Papers.arxiv_2406_06108.FOKripkeModel`, `FOKripkeEquiv`: many-sorted first-order Kripke
  models with worlds (`$world`), accessibility (`$accessible_world`), distinguished local world
  (`$local_world`), outer domains, actualist per-world existence (`inWorldDom`), and per-world
  function and predicate interpretations (`main.tex:314-332`, `main.tex:904-928`, `982-986`).
- `Papers.arxiv_2406_06108.FOKripkeModel.HasConstantDomains`, `HasCumulativeDomains`,
  `HasRigidDesignation`: modal domain and designation conditions (`main.tex:321-326`).
- `Papers.arxiv_2406_06108.ModalFOFormula`, `ModalFOSentence`, `ModalFOTheory`,
  `IsKripkeCountermodel`: first-order modal logic with actualist quantification, `$necessary`
  (`□`), `$possible` (`◇`), global satisfaction (`axiom`/`conjecture-global`), and local
  satisfaction (`axiom-local`/`conjecture-local`).
- `Papers.arxiv_2406_06108.kripkeVerifySig`, `embedModalFormula`, `embedGlobal`, `embedLocal`,
  `kripkeToClassical`: standard relational embedding of first-order modal logic into classical
  many-sorted logic (`main.tex:1052-1097`).
- `Papers.arxiv_2406_06108.kripkeInterpSig`, `kripkeWorldsTheory`, `kripkeDomainsTheory`,
  `kripkeMappingsTheory`, `kripkeInterpTheory`: purely syntactic finite-finite Kripke
  interpretation-formulae (`main.tex:916-928`, `966-986`, `999-1046`).

## Main results

- `Papers.arxiv_2406_06108.modal_diamond_dual`: `◇φ ↔ ¬□¬φ` in every first-order Kripke model.
- `Papers.arxiv_2406_06108.FOKripkeEquiv.realize_global` and `realize_local`: Kripke isomorphism
  preserves global and local sentence truth.
- `Papers.arxiv_2406_06108.kripke_embedding_faithful`: faithfulness of the classical relational
  embedding (`embedModalFormula`, `embedGlobal`, `embedLocal`).
- `Papers.arxiv_2406_06108.kripkeInterp_categoricity`: every classical model of the finite-finite
  Kripke interpretation-formulae has its verification reduct isomorphic to `kripkeToClassical K`.
- `Papers.arxiv_2406_06108.kripke_verification_sound_and_complete`: soundness and completeness of
  Kripke countermodel verification via classical entailment (`main.tex:1052-1097`).
- `Papers.arxiv_2406_06108.kripke_split_equiv` and
  `kripke_compaction_constant_domains_equiv`: semantic equivalence of medium/fine splitting and
  world-universal compaction (`main.tex:999-1046`).
- `Papers.arxiv_2406_06108.kripke_logic_underspecification`: formalizes `main.tex:939-942` via
  `Cslib.Logic.Modal.Unimodal.{K, T, S4, S5}` — any model with an equivalence accessibility
  relation simultaneously validates `K`, `T`, `S4`, and `S5`.
- `Papers.arxiv_2406_06108.kripke_nxf_three_world_witness`: unconditional 3-world witness
  reproducing `NXF_Finite-Finite-Global.s` (`main.tex:966-986`, `1079-1091`), also proving its
  frame is serial (`D`) yet not reflexive (`¬T`).
-/

public section

namespace Papers.arxiv_2406_06108

section FirstOrderKripke

universe u v w w₁ w₂

/-- A many-sorted first-order modal Kripke interpretation (`§2.2`, `main.tex:314-332`,
`main.tex:904-928`, `main.tex:982-986`): worlds (`$world`), accessibility (`$accessible_world`),
distinguished local world (`$local_world`), outer domains, actualist per-world existence
(`inWorldDom`), and per-world function and relation interpretations. -/
structure FOKripkeModel {S : Type u} (sig : MSSignature.{u, v} S) :
    Type (max u v (w + 1)) where
  /-- Set of possible worlds (`$world`). -/
  World : Type w
  /-- Binary accessibility relation (`$accessible_world`). -/
  accessible : World → World → Prop
  /-- Distinguished local world (`$local_world`), also witnessing nonemptiness of `World`. -/
  localWorld : World
  /-- Outer (union) domain for each sort `s : S`. -/
  outerDom : S → Type w
  /-- Actualist domain of elements of sort `s` existing in world `w` (`main.tex:982-986`). -/
  inWorldDom : World → ∀ s : S, Set (outerDom s)
  /-- Each sort has at least one existing element in every world. -/
  worldDomNonempty : ∀ (w : World) (s : S), (inWorldDom w s).Nonempty
  /-- Per-world interpretation of function symbols (non-rigid in general). -/
  worldFun : ∀ (_ : World) {n : ℕ} {argSorts : Fin n → S} {res : S},
    sig.Functions argSorts res → (∀ i : Fin n, outerDom (argSorts i)) → outerDom res
  /-- Per-world interpretation of predicate symbols. -/
  worldRel : ∀ (_ : World) {n : ℕ} {argSorts : Fin n → S},
    sig.Relations argSorts → (∀ i : Fin n, outerDom (argSorts i)) → Prop

/-- Constant domains: every element of the outer domain exists in every world
(`main.tex:321-323`). -/
def FOKripkeModel.HasConstantDomains {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) : Prop :=
  ∀ (w : K.World) (s : S), K.inWorldDom w s = Set.univ

/-- Cumulative (monotone) domains: accessible worlds extend existing domains
(`main.tex:321-323`). -/
def FOKripkeModel.HasCumulativeDomains {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) : Prop :=
  ∀ (w₁ w₂ : K.World), K.accessible w₁ w₂ → ∀ s : S, K.inWorldDom w₁ s ⊆ K.inWorldDom w₂ s

/-- Rigid designation: function and constant symbols have identical denotation across all worlds
(`main.tex:324-326`). -/
def FOKripkeModel.HasRigidDesignation {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) : Prop :=
  ∀ (w₁ w₂ : K.World) {n : ℕ} {argSorts : Fin n → S} {res : S}
    (f : sig.Functions argSorts res) (xs : ∀ i : Fin n, K.outerDom (argSorts i)),
    K.worldFun w₁ f xs = K.worldFun w₂ f xs

/-- Constant domains imply cumulative domains. -/
theorem FOKripkeModel.HasConstantDomains.cumulative {S : Type u} {sig : MSSignature.{u, v} S}
    {K : FOKripkeModel.{u, v, w} sig} (h : K.HasConstantDomains) : K.HasCumulativeDomains := by
  intro w₁ w₂ _ s x _
  rw [h w₂ s]
  exact Set.mem_univ x

/-- Isomorphism between first-order Kripke models preserving worlds, accessibility, local world,
outer domains, per-world existence, functions, and predicates. -/
structure FOKripkeEquiv {S : Type u} {sig : MSSignature.{u, v} S}
    (K₁ : FOKripkeModel.{u, v, w₁} sig) (K₂ : FOKripkeModel.{u, v, w₂} sig) :
    Type (max u v w₁ w₂) where
  /-- Bijection on worlds. -/
  worldEquiv : K₁.World ≃ K₂.World
  /-- Preservation of accessibility. -/
  map_acc : ∀ w w' : K₁.World,
    K₂.accessible (worldEquiv w) (worldEquiv w') ↔ K₁.accessible w w'
  /-- Preservation of `$local_world`. -/
  map_local : worldEquiv K₁.localWorld = K₂.localWorld
  /-- Sortwise bijections on outer domains. -/
  domEquiv : ∀ s : S, K₁.outerDom s ≃ K₂.outerDom s
  /-- Preservation of actualist per-world existence. -/
  map_inWorldDom : ∀ (w : K₁.World) (s : S) (x : K₁.outerDom s),
    domEquiv s x ∈ K₂.inWorldDom (worldEquiv w) s ↔ x ∈ K₁.inWorldDom w s
  /-- Preservation of per-world function interpretations. -/
  map_fun : ∀ (w : K₁.World) {n : ℕ} {argSorts : Fin n → S} {res : S}
    (f : sig.Functions argSorts res) (xs : ∀ i : Fin n, K₁.outerDom (argSorts i)),
    domEquiv res (K₁.worldFun w f xs) =
      K₂.worldFun (worldEquiv w) f (fun i => domEquiv (argSorts i) (xs i))
  /-- Preservation of per-world predicate interpretations. -/
  map_rel : ∀ (w : K₁.World) {n : ℕ} {argSorts : Fin n → S}
    (R : sig.Relations argSorts) (xs : ∀ i : Fin n, K₁.outerDom (argSorts i)),
    K₂.worldRel (worldEquiv w) R (fun i => domEquiv (argSorts i) (xs i)) ↔ K₁.worldRel w R xs

/-- Many-sorted first-order modal formulae (`NXF` / `TXF` with `$necessary` and `$possible`,
`main.tex:982-986`, `1052-1097`). -/
inductive ModalFOFormula {S : Type u} (sig : MSSignature.{u, v} S) : List S → Type (max u v)
  | bot {Γ} : ModalFOFormula sig Γ
  | equal {Γ} {s : S} (t₁ t₂ : MSTerm sig Γ s) : ModalFOFormula sig Γ
  | rel {Γ} {n : ℕ} {argSorts : Fin n → S}
      (R : sig.Relations argSorts)
      (ts : ∀ i : Fin n, MSTerm sig Γ (argSorts i)) : ModalFOFormula sig Γ
  | imp {Γ} (φ ψ : ModalFOFormula sig Γ) : ModalFOFormula sig Γ
  | all {Γ} (s : S) (φ : ModalFOFormula sig (s :: Γ)) : ModalFOFormula sig Γ
  | box {Γ} (φ : ModalFOFormula sig Γ) : ModalFOFormula sig Γ
  | diamond {Γ} (φ : ModalFOFormula sig Γ) : ModalFOFormula sig Γ

/-- Negation of a modal FO formula. -/
def ModalFOFormula.not {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (φ : ModalFOFormula sig Γ) : ModalFOFormula sig Γ :=
  φ.imp .bot

/-- Conjunction of modal FO formulae. -/
def ModalFOFormula.and {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (φ ψ : ModalFOFormula sig Γ) : ModalFOFormula sig Γ :=
  (φ.imp ψ.not).not

/-- Disjunction of modal FO formulae. -/
def ModalFOFormula.or {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (φ ψ : ModalFOFormula sig Γ) : ModalFOFormula sig Γ :=
  φ.not.imp ψ

/-- Actualist existential quantification over sort `s`. -/
def ModalFOFormula.ex {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (s : S) (φ : ModalFOFormula sig (s :: Γ)) : ModalFOFormula sig Γ :=
  (ModalFOFormula.all s φ.not).not

/-- A closed first-order modal sentence. -/
abbrev ModalFOSentence {S : Type u} (sig : MSSignature.{u, v} S) : Type (max u v) :=
  ModalFOFormula sig []

/-- A set of first-order modal sentences. -/
abbrev ModalFOTheory {S : Type u} (sig : MSSignature.{u, v} S) : Type (max u v) :=
  Set (ModalFOSentence sig)

/-- Term evaluation at world `w` in a first-order Kripke model `K`. -/
def MSTerm.evalInWorld {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (K : FOKripkeModel.{u, v, w} sig) (wd : K.World) (ρ : MSEnv K.outerDom Γ) :
    ∀ {s : S}, MSTerm sig Γ s → K.outerDom s
  | s, .var v => ρ s v
  | _, .func f ts => K.worldFun wd f (fun i => (ts i).evalInWorld K wd ρ)

/-- Actualist Kripke satisfaction of a modal FO formula at world `wd` under assignment `ρ`:
quantifiers range over `K.inWorldDom wd s` (`main.tex:984-986`), `box` quantifies over all
accessible worlds, and `diamond` quantifies over some accessible world. -/
def ModalFOFormula.Realize {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) :
    ∀ {Γ : List S}, K.World → MSEnv K.outerDom Γ → ModalFOFormula sig Γ → Prop
  | _, _, _, .bot => False
  | _, wd, ρ, .equal t₁ t₂ => t₁.evalInWorld K wd ρ = t₂.evalInWorld K wd ρ
  | _, wd, ρ, .rel R ts => K.worldRel wd R (fun i => (ts i).evalInWorld K wd ρ)
  | _, wd, ρ, .imp φ ψ => φ.Realize K wd ρ → ψ.Realize K wd ρ
  | _, wd, ρ, .all s φ => ∀ a ∈ K.inWorldDom wd s, φ.Realize K wd (msCons a ρ)
  | _, wd, ρ, .box φ => ∀ w', K.accessible wd w' → φ.Realize K w' ρ
  | _, wd, ρ, .diamond φ => ∃ w', K.accessible wd w' ∧ φ.Realize K w' ρ

@[simp]
theorem ModalFOFormula.realize_not {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (K : FOKripkeModel.{u, v, w} sig) (wd : K.World) (ρ : MSEnv K.outerDom Γ)
    (φ : ModalFOFormula sig Γ) :
    φ.not.Realize K wd ρ ↔ ¬ φ.Realize K wd ρ :=
  Iff.rfl

@[simp]
theorem ModalFOFormula.realize_and {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (K : FOKripkeModel.{u, v, w} sig) (wd : K.World) (ρ : MSEnv K.outerDom Γ)
    (φ ψ : ModalFOFormula sig Γ) :
    (φ.and ψ).Realize K wd ρ ↔ φ.Realize K wd ρ ∧ ψ.Realize K wd ρ := by
  classical
  simp only [ModalFOFormula.and, ModalFOFormula.Realize, ModalFOFormula.realize_not]
  tauto

@[simp]
theorem ModalFOFormula.realize_or {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (K : FOKripkeModel.{u, v, w} sig) (wd : K.World) (ρ : MSEnv K.outerDom Γ)
    (φ ψ : ModalFOFormula sig Γ) :
    (φ.or ψ).Realize K wd ρ ↔ φ.Realize K wd ρ ∨ ψ.Realize K wd ρ := by
  classical
  simp only [ModalFOFormula.or, ModalFOFormula.Realize, ModalFOFormula.realize_not]
  tauto

@[simp]
theorem ModalFOFormula.realize_ex {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (K : FOKripkeModel.{u, v, w} sig) (wd : K.World) (ρ : MSEnv K.outerDom Γ)
    (s : S) (φ : ModalFOFormula sig (s :: Γ)) :
    (ModalFOFormula.ex s φ).Realize K wd ρ ↔
      ∃ a ∈ K.inWorldDom wd s, φ.Realize K wd (msCons a ρ) := by
  classical
  simp only [ModalFOFormula.ex, ModalFOFormula.realize_not, ModalFOFormula.Realize,
    not_forall, not_not, exists_prop]

/-- Duality between `$possible` (`◇`) and `$necessary` (`□`) in every first-order Kripke model. -/
theorem modal_diamond_dual {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (K : FOKripkeModel.{u, v, w} sig) (wd : K.World) (ρ : MSEnv K.outerDom Γ)
    (φ : ModalFOFormula sig Γ) :
    (ModalFOFormula.diamond φ).Realize K wd ρ ↔
      (ModalFOFormula.not (.box φ.not)).Realize K wd ρ := by
  classical
  simp only [ModalFOFormula.Realize, ModalFOFormula.realize_not, not_forall, not_not, exists_prop]

/-- Sentence satisfaction at a specific world `wd`. -/
def ModalFOSentence.RealizeAt {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) (wd : K.World) (φ : ModalFOSentence sig) : Prop :=
  φ.Realize K wd msEmpty

/-- Global satisfaction (`axiom` / `conjecture-global`, `main.tex:1079-1084`): true in every
world. -/
def ModalFOSentence.RealizeGlobal {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) (φ : ModalFOSentence sig) : Prop :=
  ∀ wd : K.World, φ.RealizeAt K wd

/-- Local satisfaction (`axiom-local` / `conjecture-local`, `main.tex:993-994`, `1085-1091`):
true in `$local_world`. -/
def ModalFOSentence.RealizeLocal {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) (φ : ModalFOSentence sig) : Prop :=
  φ.RealizeAt K K.localWorld

/-- A Kripke countermodel satisfies all global axioms in all worlds, all local axioms in
`$local_world`, and falsifies the conjecture (locally if `conjIsLocal = true`, globally
otherwise; `main.tex:965`, `990-994`, `1075-1091`). -/
def IsKripkeCountermodel {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig)
    (AxGlobal AxLocal : ModalFOTheory sig) (conj : ModalFOSentence sig)
    (conjIsLocal : Bool) : Prop :=
  (∀ φ ∈ AxGlobal, φ.RealizeGlobal K) ∧
    (∀ φ ∈ AxLocal, φ.RealizeLocal K) ∧
    (if conjIsLocal then ¬ conj.RealizeLocal K else ¬ conj.RealizeGlobal K)

/-- Kripke isomorphism commutes with per-world term evaluation. -/
theorem FOKripkeEquiv.eval_term {S : Type u} {sig : MSSignature.{u, v} S}
    {K₁ : FOKripkeModel.{u, v, w₁} sig} {K₂ : FOKripkeModel.{u, v, w₂} sig}
    (e : FOKripkeEquiv K₁ K₂) {Γ : List S} (wd : K₁.World) (ρ : MSEnv K₁.outerDom Γ) :
    ∀ {s : S} (t : MSTerm sig Γ s),
      e.domEquiv s (t.evalInWorld K₁ wd ρ) =
        t.evalInWorld K₂ (e.worldEquiv wd) (fun r v => e.domEquiv r (ρ r v))
  | _, .var _ => rfl
  | _, .func f ts => by
    simp only [MSTerm.evalInWorld, e.map_fun]
    congr 1
    funext i
    exact e.eval_term wd ρ (ts i)

/-- Kripke isomorphism preserves satisfaction of every modal FO formula. -/
theorem FOKripkeEquiv.realize_formula {S : Type u} {sig : MSSignature.{u, v} S}
    {K₁ : FOKripkeModel.{u, v, w₁} sig} {K₂ : FOKripkeModel.{u, v, w₂} sig}
    (e : FOKripkeEquiv K₁ K₂) :
    ∀ {Γ : List S} (wd : K₁.World) (ρ : MSEnv K₁.outerDom Γ) (φ : ModalFOFormula sig Γ),
      φ.Realize K₂ (e.worldEquiv wd) (fun r v => e.domEquiv r (ρ r v)) ↔ φ.Realize K₁ wd ρ
  | _, _, _, .bot => Iff.rfl
  | _, wd, ρ, .equal (s := s) t₁ t₂ => by
    simp only [ModalFOFormula.Realize, ← e.eval_term wd ρ t₁, ← e.eval_term wd ρ t₂]
    exact (e.domEquiv s).apply_eq_iff_eq
  | _, wd, ρ, .rel R ts => by
    simp only [ModalFOFormula.Realize]
    have hts : (fun i => (ts i).evalInWorld K₂ (e.worldEquiv wd)
        (fun r v => e.domEquiv r (ρ r v))) =
        (fun i => e.domEquiv _ ((ts i).evalInWorld K₁ wd ρ)) := by
      funext i
      exact (e.eval_term wd ρ (ts i)).symm
    rw [hts]
    exact e.map_rel wd R _
  | _, wd, ρ, .imp φ ψ => by
    simp only [ModalFOFormula.Realize, e.realize_formula wd ρ φ, e.realize_formula wd ρ ψ]
  | _, wd, ρ, .all s φ => by
    simp only [ModalFOFormula.Realize]
    constructor
    · intro h a ha
      have ha' : e.domEquiv s a ∈ K₂.inWorldDom (e.worldEquiv wd) s :=
        (e.map_inWorldDom wd s a).2 ha
      have hbody := (e.realize_formula wd (msCons a ρ) φ).1
      have hcons :
          (fun r (v : MSVar (s :: _) r) => e.domEquiv r (msCons a ρ r v)) =
          msCons (e.domEquiv s a) (fun r v => e.domEquiv r (ρ r v)) := by
        funext r v
        cases v <;> simp
      rw [hcons] at hbody
      exact hbody (h _ ha')
    · intro h b hb
      let a := (e.domEquiv s).symm b
      have ha : a ∈ K₁.inWorldDom wd s := by
        rw [← e.map_inWorldDom wd s a]
        simpa [a] using hb
      have hbody := (e.realize_formula wd (msCons a ρ) φ).2 (h a ha)
      have hcons :
          (fun r (v : MSVar (s :: _) r) => e.domEquiv r (msCons a ρ r v)) =
          msCons b (fun r v => e.domEquiv r (ρ r v)) := by
        funext r v
        cases v with
        | zero => simp [a]
        | succ v => simp
      rwa [hcons] at hbody
  | _, wd, ρ, .box φ => by
    simp only [ModalFOFormula.Realize]
    constructor
    · intro h w' hacc
      have hacc' : K₂.accessible (e.worldEquiv wd) (e.worldEquiv w') := (e.map_acc wd w').2 hacc
      exact (e.realize_formula w' ρ φ).1 (h _ hacc')
    · intro h w₂ hacc₂
      let w₁ := e.worldEquiv.symm w₂
      have hacc₁ : K₁.accessible wd w₁ := by
        rw [← e.map_acc wd w₁]
        simpa [w₁] using hacc₂
      have hsat := (e.realize_formula w₁ ρ φ).2 (h w₁ hacc₁)
      simpa [w₁] using hsat
  | _, wd, ρ, .diamond φ => by
    simp only [ModalFOFormula.Realize]
    constructor
    · rintro ⟨w₂, hacc₂, hsat⟩
      let w₁ := e.worldEquiv.symm w₂
      have hacc₁ : K₁.accessible wd w₁ := by
        rw [← e.map_acc wd w₁]
        simpa [w₁] using hacc₂
      refine ⟨w₁, hacc₁, (e.realize_formula w₁ ρ φ).1 ?_⟩
      simpa [w₁] using hsat
    · rintro ⟨w₁, hacc₁, hsat⟩
      exact ⟨e.worldEquiv w₁, (e.map_acc wd w₁).2 hacc₁, (e.realize_formula w₁ ρ φ).2 hsat⟩

/-- Kripke isomorphism preserves sentence truth at corresponding worlds. -/
theorem FOKripkeEquiv.realizeAt {S : Type u} {sig : MSSignature.{u, v} S}
    {K₁ : FOKripkeModel.{u, v, w₁} sig} {K₂ : FOKripkeModel.{u, v, w₂} sig}
    (e : FOKripkeEquiv K₁ K₂) (wd : K₁.World) (φ : ModalFOSentence sig) :
    φ.RealizeAt K₂ (e.worldEquiv wd) ↔ φ.RealizeAt K₁ wd := by
  have hemp : (fun r (v : MSVar [] r) => e.domEquiv r (msEmpty r v)) = msEmpty := by
    funext r v; exact nomatch v
  have h := e.realize_formula wd msEmpty φ
  rwa [hemp] at h

/-- Kripke isomorphism preserves global sentence truth. -/
theorem FOKripkeEquiv.realize_global {S : Type u} {sig : MSSignature.{u, v} S}
    {K₁ : FOKripkeModel.{u, v, w₁} sig} {K₂ : FOKripkeModel.{u, v, w₂} sig}
    (e : FOKripkeEquiv K₁ K₂) (φ : ModalFOSentence sig) :
    φ.RealizeGlobal K₂ ↔ φ.RealizeGlobal K₁ := by
  constructor
  · intro h wd
    exact (e.realizeAt wd φ).1 (h (e.worldEquiv wd))
  · intro h w₂
    have hsat := (e.realizeAt (e.worldEquiv.symm w₂) φ).2 (h (e.worldEquiv.symm w₂))
    simpa using hsat

/-- Kripke isomorphism preserves local sentence truth. -/
theorem FOKripkeEquiv.realize_local {S : Type u} {sig : MSSignature.{u, v} S}
    {K₁ : FOKripkeModel.{u, v, w₁} sig} {K₂ : FOKripkeModel.{u, v, w₂} sig}
    (e : FOKripkeEquiv K₁ K₂) (φ : ModalFOSentence sig) :
    φ.RealizeLocal K₂ ↔ φ.RealizeLocal K₁ := by
  unfold ModalFOSentence.RealizeLocal
  rw [← e.map_local]
  exact e.realizeAt K₁.localWorld φ

end FirstOrderKripke

section ClassicalEmbeddingAndInterpretationFormulae

universe u v w w'

/-- Binary sort tuple `(s₁, s₂) : Fin 2 → S` defined via `Fin.cases` for definitional reduction. -/
abbrev pairSort {S : Type u} (s₁ s₂ : S) : Fin 2 → S :=
  Fin.cases s₁ (fun _ => s₂)

/-- Binary term tuple matching `pairSort s₁ s₂`. -/
def pairTerm {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S} {s₁ s₂ : S}
    (t₁ : MSTerm sig Γ s₁) (t₂ : MSTerm sig Γ s₂) :
    ∀ i : Fin 2, MSTerm sig Γ (pairSort s₁ s₂ i) :=
  Fin.cases t₁ (fun _ => t₂)

/-- Prepend the world sort `none` (`$world`) to a problem argument sort tuple. -/
abbrev prependWorldSort {S : Type u} {n : ℕ} (argSorts : Fin n → S) :
    Fin (n + 1) → Option S :=
  Fin.cases none (fun i => some (argSorts i))

/-- Prepend a world term to an argument term tuple matching `prependWorldSort`. -/
def prependWorldTerm {S : Type u} {sig : MSSignature.{u, v} (Option S)} {Γ : List (Option S)}
    {n : ℕ} {argSorts : Fin n → S}
    (tw : MSTerm sig Γ none)
    (ts : ∀ i : Fin n, MSTerm sig Γ (some (argSorts i))) :
    ∀ i : Fin (n + 1), MSTerm sig Γ (prependWorldSort argSorts i) :=
  Fin.cases tw ts

/-- Function symbols of the classical relational verification signature (`main.tex:904-914`,
`main.tex:1052-1097`) over sorts `Option S` (`none` = `$world`, `some s` = domain sort `s`):
`$local_world` and world-parameterized problem functions. -/
inductive KripkeVerifyFunc {S : Type u} (sig : MSSignature.{u, v} S) :
    ∀ {n : ℕ}, (Fin n → Option S) → Option S → Type (max u v)
  | localWorld : KripkeVerifyFunc sig Fin.elim0 none
  | worldFun {n : ℕ} {argSorts : Fin n → S} {res : S}
      (f : sig.Functions argSorts res) :
      KripkeVerifyFunc sig (prependWorldSort argSorts) (some res)

/-- Relation symbols of the classical relational verification signature (`main.tex:904-914`):
`$accessible_world`, actualist per-world domain existence `inWorldDom s`, and world-parameterized
problem predicates. -/
inductive KripkeVerifyRel {S : Type u} (sig : MSSignature.{u, v} S) :
    ∀ {n : ℕ}, (Fin n → Option S) → Type (max u v)
  | accessibleWorld : KripkeVerifyRel sig (pairSort none none)
  | inWorldDom (s : S) : KripkeVerifyRel sig (pairSort none (some s))
  | worldRel {n : ℕ} {argSorts : Fin n → S} (R : sig.Relations argSorts) :
      KripkeVerifyRel sig (prependWorldSort argSorts)

/-- Classical relational verification signature over sorts `Option S` (`none` = `$world`,
`some s` = sort `s`). -/
abbrev kripkeVerifySig {S : Type u} (sig : MSSignature.{u, v} S) :
    MSSignature.{u, max u v} (Option S) where
  Functions := KripkeVerifyFunc sig
  Relations := KripkeVerifyRel sig

/-- Carrier family of the classical structure associated to a first-order Kripke model `K`. -/
@[expose] def kripkeCarrier {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) : Option S → Type w
  | none => K.World
  | some s => K.outerDom s

/-- Classical many-sorted structure over `kripkeVerifySig sig` encoding a Kripke model `K`
(`main.tex:1052-1097`). -/
@[expose] def kripkeToClassical {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) : MSStructure.{u, max u v, w} (kripkeVerifySig sig) where
  Carrier := kripkeCarrier K
  nonempty := fun s =>
    match s with
    | none => ⟨K.localWorld⟩
    | some s =>
        let ⟨a, _⟩ := K.worldDomNonempty K.localWorld s
        ⟨a⟩
  funMap := fun f xs =>
    match f with
    | .localWorld => K.localWorld
    | .worldFun f₀ => K.worldFun (xs 0) f₀ (fun i => xs i.succ)
  relMap := fun R xs =>
    match R with
    | .accessibleWorld => K.accessible (xs 0) (xs 1)
    | .inWorldDom s => xs 1 ∈ K.inWorldDom (xs 0) s
    | .worldRel R₀ => K.worldRel (xs 0) R₀ (fun i => xs i.succ)

/-- Standard relational translation of modal terms into `kripkeVerifySig sig` relative to a
current world variable `w : MSVar Δ none` (`main.tex:1093-1097`). -/
def embedModalTerm {S : Type u} {sig : MSSignature.{u, v} S}
    {Γ : List S} {Δ : List (Option S)}
    (w : MSVar Δ none) (vm : ∀ {s}, MSVar Γ s → MSVar Δ (some s)) :
    ∀ {s : S}, MSTerm sig Γ s → MSTerm (kripkeVerifySig sig) Δ (some s)
  | _, .var v => .var (vm v)
  | _, .func f ts =>
      .func (.worldFun f) (prependWorldTerm (.var w) (fun i => embedModalTerm w vm (ts i)))

private def liftModalVarMap {S : Type u} {Γ : List S} {Δ : List (Option S)} {s : S}
    (vm : ∀ {r}, MSVar Γ r → MSVar Δ (some r)) :
    ∀ {r}, MSVar (s :: Γ) r → MSVar (some s :: Δ) (some r)
  | _, .zero => .zero
  | _, .succ v => (vm v).succ

private def emptyModalVarMap {S : Type u} {Δ : List (Option S)} :
    ∀ {r : S}, MSVar [] r → MSVar Δ (some r)
  | _, v => nomatch v

/-- Standard relational translation of first-order modal formulae into classical many-sorted
formulae over `kripkeVerifySig sig` (`main.tex:1052-1097`): actualist quantification is guarded
by `inWorldDom(w, x)`, `□` translates via `$accessible_world`, and `◇` via existential
accessibility. -/
def embedModalFormula {S : Type u} {sig : MSSignature.{u, v} S} :
    ∀ {Γ : List S} {Δ : List (Option S)},
      MSVar Δ none → (∀ {s}, MSVar Γ s → MSVar Δ (some s)) →
      ModalFOFormula sig Γ → MSFormula (kripkeVerifySig sig) Δ
  | _, _, _, _, .bot => .bot
  | _, _, w, vm, .equal t₁ t₂ => .equal (embedModalTerm w vm t₁) (embedModalTerm w vm t₂)
  | _, _, w, vm, .rel R ts =>
      .rel (.worldRel R) (prependWorldTerm (.var w) (fun i => embedModalTerm w vm (ts i)))
  | _, _, w, vm, .imp φ ψ => .imp (embedModalFormula w vm φ) (embedModalFormula w vm ψ)
  | _, _, w, vm, .all s φ =>
      .all (some s)
        (.imp (.rel (.inWorldDom s) (pairTerm (.var w.succ) (.var .zero)))
          (embedModalFormula w.succ (liftModalVarMap vm) φ))
  | _, _, w, vm, .box φ =>
      .all none
        (.imp (.rel .accessibleWorld (pairTerm (.var w.succ) (.var .zero)))
          (embedModalFormula .zero (fun v => (vm v).succ) φ))
  | _, _, w, vm, .diamond φ =>
      MSFormula.ex none
        (MSFormula.and (.rel .accessibleWorld (pairTerm (.var w.succ) (.var .zero)))
          (embedModalFormula .zero (fun v => (vm v).succ) φ))

/-- Global verification obligation (`conjecture-global`, `main.tex:1079-1084`):
`! [W : $world] : ⟦φ⟧(W)`. -/
def embedGlobal {S : Type u} {sig : MSSignature.{u, v} S} (φ : ModalFOSentence sig) :
    MSSentence (kripkeVerifySig sig) :=
  .all none (embedModalFormula .zero emptyModalVarMap φ)

/-- Local verification obligation (`conjecture-local`, `main.tex:1085-1091`):
`! [W : $world] : W = $local_world => ⟦φ⟧(W)`. -/
def embedLocal {S : Type u} {sig : MSSignature.{u, v} S} (φ : ModalFOSentence sig) :
    MSSentence (kripkeVerifySig sig) :=
  .all none
    (.imp (.equal (.var .zero) (.func .localWorld (fun i => i.elim0)))
      (embedModalFormula .zero emptyModalVarMap φ))

/-- Term evaluation agrees between a Kripke model `K` and its classical encoding
`kripkeToClassical K`. -/
theorem embedModalTerm_eval {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig)
    {Γ : List S} {Δ : List (Option S)}
    (w : MSVar Δ none) (vm : ∀ {s}, MSVar Γ s → MSVar Δ (some s))
    (ρ : MSEnv (kripkeToClassical K).Carrier Δ) :
    ∀ {s : S} (t : MSTerm sig Γ s),
      (embedModalTerm w vm t).eval (kripkeToClassical K) ρ =
        t.evalInWorld K (ρ none w) (fun r v => ρ (some r) (vm v))
  | _, .var _ => by simp [embedModalTerm, MSTerm.evalInWorld]
  | _, .func f ts => by
    rw [embedModalTerm, MSTerm.eval_func]
    change K.worldFun (ρ none w) f
        (fun i => (embedModalTerm w vm (ts i)).eval (kripkeToClassical K) ρ) =
      K.worldFun (ρ none w) f
        (fun i => (ts i).evalInWorld K (ρ none w) (fun r v => ρ (some r) (vm v)))
    congr 1
    funext i
    exact embedModalTerm_eval K w vm ρ (ts i)

/-- Faithfulness of the standard relational embedding (`main.tex:1052-1097`): a modal formula
holds at world `ρ none w` in `K` iff its classical translation holds in `kripkeToClassical K`. -/
theorem kripke_embedding_faithful {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) :
    ∀ {Γ : List S} {Δ : List (Option S)}
      (w : MSVar Δ none) (vm : ∀ {s}, MSVar Γ s → MSVar Δ (some s))
      (ρ : MSEnv (kripkeToClassical K).Carrier Δ) (φ : ModalFOFormula sig Γ),
      (embedModalFormula w vm φ).Realize (kripkeToClassical K) ρ ↔
        φ.Realize K (ρ none w) (fun r v => ρ (some r) (vm v))
  | _, _, _, _, _, .bot => by simp [embedModalFormula, ModalFOFormula.Realize]
  | _, _, w, vm, ρ, .equal t₁ t₂ => by
    simp only [embedModalFormula, MSFormula.realize_equal, ModalFOFormula.Realize,
      embedModalTerm_eval]
    exact Iff.rfl
  | _, _, w, vm, ρ, .rel R ts => by
    rw [embedModalFormula, MSFormula.realize_rel]
    change K.worldRel (ρ none w) R
        (fun i => (embedModalTerm w vm (ts i)).eval (kripkeToClassical K) ρ) ↔
      K.worldRel (ρ none w) R
        (fun i => (ts i).evalInWorld K (ρ none w) (fun r v => ρ (some r) (vm v)))
    have hts :
        (fun i => (embedModalTerm w vm (ts i)).eval (kripkeToClassical K) ρ) =
        (fun i => (ts i).evalInWorld K (ρ none w) (fun r v => ρ (some r) (vm v))) := by
      funext i
      exact embedModalTerm_eval K w vm ρ (ts i)
    rw [hts]
  | _, _, w, vm, ρ, .imp φ ψ => by
    simp only [embedModalFormula, MSFormula.realize_imp, ModalFOFormula.Realize,
      kripke_embedding_faithful K w vm ρ φ, kripke_embedding_faithful K w vm ρ ψ]
  | _, _, w, vm, ρ, .all s φ => by
    rw [embedModalFormula, MSFormula.realize_all]
    simp only [MSFormula.realize_imp, MSFormula.realize_rel, ModalFOFormula.Realize]
    constructor <;> intro h a ha
    · have h1 := h a ha
      rw [kripke_embedding_faithful] at h1
      have hcons :
          (fun (r : S) v => msCons (C := (kripkeToClassical K).Carrier) (t := some s) a ρ (some r)
            (liftModalVarMap vm v)) =
          msCons (C := K.outerDom) a (fun (r : S) v => ρ (some r) (vm v)) := by
        funext r v
        cases v <;> rfl
      rw [hcons] at h1
      exact h1
    · rw [kripke_embedding_faithful]
      have hcons :
          (fun (r : S) v => msCons (C := (kripkeToClassical K).Carrier) (t := some s) a ρ (some r)
            (liftModalVarMap vm v)) =
          msCons (C := K.outerDom) a (fun (r : S) v => ρ (some r) (vm v)) := by
        funext r v
        cases v <;> rfl
      rw [hcons]
      exact h a ha
  | _, _, w, vm, ρ, .box φ => by
    rw [embedModalFormula, MSFormula.realize_all]
    simp only [MSFormula.realize_imp, MSFormula.realize_rel, ModalFOFormula.Realize]
    constructor <;> intro h w' hacc
    · have h1 := h w' hacc
      rw [kripke_embedding_faithful] at h1
      exact h1
    · rw [kripke_embedding_faithful]
      exact h w' hacc
  | _, _, w, vm, ρ, .diamond φ => by
    rw [embedModalFormula, MSFormula.realize_ex]
    simp only [MSFormula.realize_and, MSFormula.realize_rel, ModalFOFormula.Realize]
    constructor
    · rintro ⟨w', hacc, hsat⟩
      rw [kripke_embedding_faithful] at hsat
      exact ⟨w', hacc, hsat⟩
    · rintro ⟨w', hacc, hsat⟩
      refine ⟨w', hacc, ?_⟩
      rw [kripke_embedding_faithful]
      exact hsat

/-- `embedGlobal φ` holds in `kripkeToClassical K` iff `φ` holds globally in `K`. -/
theorem kripke_embedGlobal_iff {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) (φ : ModalFOSentence sig) :
    (embedGlobal φ).Realize (kripkeToClassical K) ↔ φ.RealizeGlobal K := by
  rw [MSSentence.realize_eq_formula, embedGlobal, MSFormula.realize_all]
  simp only [ModalFOSentence.RealizeGlobal, ModalFOSentence.RealizeAt]
  constructor <;> intro h wd
  · have h1 := h wd
    rw [kripke_embedding_faithful] at h1
    have hemp :
        (fun (r : S) (v : MSVar [] r) =>
          msCons (C := (kripkeToClassical K).Carrier) (t := none) wd msEmpty (some r)
            (emptyModalVarMap v)) = msEmpty := by
      funext r v; exact nomatch v
    rw [hemp] at h1
    exact h1
  · rw [kripke_embedding_faithful]
    have hemp :
        (fun (r : S) (v : MSVar [] r) =>
          msCons (C := (kripkeToClassical K).Carrier) (t := none) wd msEmpty (some r)
            (emptyModalVarMap v)) = msEmpty := by
      funext r v; exact nomatch v
    rw [hemp]
    exact h wd

/-- `embedLocal φ` holds in `kripkeToClassical K` iff `φ` holds locally at `$local_world` in `K`. -/
theorem kripke_embedLocal_iff {S : Type u} {sig : MSSignature.{u, v} S}
    (K : FOKripkeModel.{u, v, w} sig) (φ : ModalFOSentence sig) :
    (embedLocal φ).Realize (kripkeToClassical K) ↔ φ.RealizeLocal K := by
  rw [MSSentence.realize_eq_formula, embedLocal, MSFormula.realize_all]
  simp only [MSFormula.realize_imp, MSFormula.realize_equal, MSTerm.eval_var, MSTerm.eval_func,
    msCons_zero, ModalFOSentence.RealizeLocal, ModalFOSentence.RealizeAt]
  constructor
  · intro h
    have h1 := h K.localWorld rfl
    rw [kripke_embedding_faithful] at h1
    have hemp :
        (fun (r : S) (v : MSVar [] r) =>
          msCons (C := (kripkeToClassical K).Carrier) (t := none) K.localWorld msEmpty (some r)
            (emptyModalVarMap v)) = msEmpty := by
      funext r v; exact nomatch v
    rw [hemp] at h1
    exact h1
  · intro h wd hwd
    have hwd' : wd = K.localWorld := hwd
    subst hwd'
    rw [kripke_embedding_faithful]
    have hemp :
        (fun (r : S) (v : MSVar [] r) =>
          msCons (C := (kripkeToClassical K).Carrier) (t := none) K.localWorld msEmpty (some r)
            (emptyModalVarMap v)) = msEmpty := by
      funext r v; exact nomatch v
    rw [hemp]
    exact h

section FiniteFiniteKripkeInterpretation

variable {S : Type u} (sig : MSSignature.{u, v} S) (K : FOKripkeModel.{u, v, w} sig)

/-- Function symbols of the finite-finite Kripke interpretation signature (`main.tex:904-933`):
all `kripkeVerifySig` functions plus explicit world constants `w : K.World` of sort `$world` and
outer-domain constants `d : K.outerDom s` of sort `some s`. -/
inductive KripkeInterpFunc : ∀ {n : ℕ}, (Fin n → Option S) → Option S → Type (max u v w)
  | base {n : ℕ} {argSorts : Fin n → Option S} {res : Option S}
      (f : KripkeVerifyFunc sig argSorts res) : KripkeInterpFunc argSorts res
  | worldConst (wd : K.World) : KripkeInterpFunc Fin.elim0 none
  | domConst {s : S} (d : K.outerDom s) : KripkeInterpFunc Fin.elim0 (some s)

/-- Classical interpretation signature for finite-finite Kripke model `K`. -/
abbrev kripkeInterpSig : MSSignature.{u, max u v w} (Option S) where
  Functions := KripkeInterpFunc sig K
  Relations := fun argSorts => ULift.{w} (KripkeVerifyRel sig argSorts)

/-- Inclusion of `kripkeVerifySig sig` into `kripkeInterpSig sig K`. -/
@[expose] def kripkeVerifyToInterpHom :
    MSSigHom (kripkeVerifySig sig) (kripkeInterpSig sig K) where
  onSort := id
  onFun := fun f => .base f
  onRel := fun R => ULift.up R

/-- World-constant term `c_w : $world`. -/
def kripkeWorldTerm {Γ : List (Option S)} (wd : K.World) :
    MSTerm (kripkeInterpSig sig K) Γ none :=
  .func (.worldConst wd) (fun i => i.elim0)

/-- Outer-domain constant term `c_d : some s`. -/
def kripkeDomTerm {Γ : List (Option S)} {s : S} (d : K.outerDom s) :
    MSTerm (kripkeInterpSig sig K) Γ (some s) :=
  .func (.domConst d) (fun i => i.elim0)

/-- `interpretation-worlds` subtheory (`main.tex:966-976`, `1008-1012`):
finite world coverage, explicit world distinctness, full accessibility relation diagram, and
`$local_world = c_{K.localWorld}`. -/
def kripkeWorldsTheory [Fintype K.World] : MSTheory (kripkeInterpSig sig K) :=
  { φ |
    φ = .all none (MSFormula.disjList
          ((Finset.univ : Finset K.World).toList.map fun wd =>
            .equal (.var .zero) (kripkeWorldTerm sig K wd))) ∨
    (∃ w₁ w₂ : K.World, w₁ ≠ w₂ ∧
      φ = MSFormula.not (.equal (kripkeWorldTerm sig K w₁) (kripkeWorldTerm sig K w₂))) ∨
    (∃ w₁ w₂ : K.World, K.accessible w₁ w₂ ∧
      φ = .rel (ULift.up .accessibleWorld)
            (pairTerm (kripkeWorldTerm sig K w₁) (kripkeWorldTerm sig K w₂))) ∨
    (∃ w₁ w₂ : K.World, ¬ K.accessible w₁ w₂ ∧
      φ = MSFormula.not (.rel (ULift.up .accessibleWorld)
            (pairTerm (kripkeWorldTerm sig K w₁) (kripkeWorldTerm sig K w₂)))) ∨
    φ = .equal (.func (.base .localWorld) (fun i => i.elim0))
          (kripkeWorldTerm sig K K.localWorld) }

/-- `interpretation-domains` subtheory (`main.tex:982-986`, `1017`):
outer-domain coverage and distinctness for each sort `s`, plus per-world actualist existence
specifications (`inWorldDom(c_w, c_d)` or `¬ inWorldDom(c_w, c_d)`). -/
def kripkeDomainsTheory [∀ s, Fintype (K.outerDom s)] : MSTheory (kripkeInterpSig sig K) :=
  { φ |
    (∃ s : S, φ = .all (some s) (MSFormula.disjList
      ((Finset.univ : Finset (K.outerDom s)).toList.map fun d =>
        .equal (.var .zero) (kripkeDomTerm sig K d)))) ∨
    (∃ (s : S) (d₁ d₂ : K.outerDom s), d₁ ≠ d₂ ∧
      φ = MSFormula.not (.equal (kripkeDomTerm sig K d₁) (kripkeDomTerm sig K d₂))) ∨
    (∃ (wd : K.World) (s : S) (d : K.outerDom s), d ∈ K.inWorldDom wd s ∧
      φ = .rel (ULift.up (.inWorldDom s))
            (pairTerm (kripkeWorldTerm sig K wd) (kripkeDomTerm sig K d))) ∨
    (∃ (wd : K.World) (s : S) (d : K.outerDom s), d ∉ K.inWorldDom wd s ∧
      φ = MSFormula.not (.rel (ULift.up (.inWorldDom s))
            (pairTerm (kripkeWorldTerm sig K wd) (kripkeDomTerm sig K d)))) }

/-- `interpretation-mappings` subtheory (`main.tex:977-981`, `1019-1022`):
per-world function and predicate mapping tables across all worlds and domain tuples. -/
def kripkeMappingsTheory : MSTheory (kripkeInterpSig sig K) :=
  { φ |
    (∃ (wd : K.World) (n : ℕ) (argSorts : Fin n → S) (res : S)
      (f : sig.Functions argSorts res) (xs : ∀ i : Fin n, K.outerDom (argSorts i)),
      φ = .equal
            (.func (.base (.worldFun f))
              (prependWorldTerm (kripkeWorldTerm sig K wd) (fun i => kripkeDomTerm sig K (xs i))))
            (kripkeDomTerm sig K (K.worldFun wd f xs))) ∨
    (∃ (wd : K.World) (n : ℕ) (argSorts : Fin n → S)
      (R : sig.Relations argSorts) (xs : ∀ i : Fin n, K.outerDom (argSorts i)),
      K.worldRel wd R xs ∧
      φ = .rel (ULift.up (.worldRel R))
            (prependWorldTerm (kripkeWorldTerm sig K wd) (fun i => kripkeDomTerm sig K (xs i)))) ∨
    (∃ (wd : K.World) (n : ℕ) (argSorts : Fin n → S)
      (R : sig.Relations argSorts) (xs : ∀ i : Fin n, K.outerDom (argSorts i)),
      ¬ K.worldRel wd R xs ∧
      φ = MSFormula.not (.rel (ULift.up (.worldRel R))
            (prependWorldTerm (kripkeWorldTerm sig K wd) (fun i => kripkeDomTerm sig K (xs i))))) }

/-- Complete finite-finite Kripke interpretation theory (`main.tex:916-928`, `966-986`):
union of `interpretation-worlds`, `interpretation-domains`, and `interpretation-mappings`. -/
def kripkeInterpTheory [Fintype K.World] [∀ s, Fintype (K.outerDom s)] :
    MSTheory (kripkeInterpSig sig K) :=
  kripkeWorldsTheory sig K ∪ kripkeDomainsTheory sig K ∪ kripkeMappingsTheory sig K

/-- Splitting equivalence (`§4.2`, `main.tex:999-1022`): a model satisfies the unified Kripke
interpretation-formula iff it simultaneously satisfies the split `interpretation-worlds`,
`interpretation-domains`, and `interpretation-mappings` subtheories. -/
theorem kripke_split_equiv [Fintype K.World] [∀ s, Fintype (K.outerDom s)]
    (M : MSStructure.{u, max u v w, w'} (kripkeInterpSig sig K)) :
    (kripkeInterpTheory sig K).Models M ↔
      (kripkeWorldsTheory sig K).Models M ∧
        (kripkeDomainsTheory sig K).Models M ∧
        (kripkeMappingsTheory sig K).Models M := by
  simp only [MSTheory.models_iff, kripkeInterpTheory, Set.mem_union]
  constructor
  · intro h
    exact ⟨fun φ hφ => h φ (Or.inl (Or.inl hφ)),
      fun φ hφ => h φ (Or.inl (Or.inr hφ)),
      fun φ hφ => h φ (Or.inr hφ)⟩
  · rintro ⟨h1, h2, h3⟩ φ ((hφ | hφ) | hφ)
    · exact h1 φ hφ
    · exact h2 φ hφ
    · exact h3 φ hφ

/-- Compacted world-universal constant-domain sentence (`main.tex:1024-1032`):
`! [W : $world] : ! [X : s] : inWorldDom(W, X)`. -/
def kripkeCompactedConstDomAxiom (s : S) : MSSentence (kripkeInterpSig sig K) :=
  .all none (.all (some s)
    (.rel (ULift.up (.inWorldDom s)) (pairTerm (.var (.succ .zero)) (.var .zero))))

/-- Compacted `interpretation-domains` subtheory for constant-domain Kripke models
(`§4.2`, `main.tex:1024-1032`): outer-domain coverage and distinctness plus the compacted
world-universal sentence `! [W : $world] : ! [X : s] : inWorldDom(W, X)` for each sort `s`. -/
def kripkeCompactedDomainsTheory [∀ s, Fintype (K.outerDom s)] :
    MSTheory (kripkeInterpSig sig K) :=
  { φ |
    (∃ s : S, φ = .all (some s) (MSFormula.disjList
      ((Finset.univ : Finset (K.outerDom s)).toList.map fun d =>
        .equal (.var .zero) (kripkeDomTerm sig K d)))) ∨
    (∃ (s : S) (d₁ d₂ : K.outerDom s), d₁ ≠ d₂ ∧
      φ = MSFormula.not (.equal (kripkeDomTerm sig K d₁) (kripkeDomTerm sig K d₂))) ∨
    (∃ s : S, φ = kripkeCompactedConstDomAxiom sig K s) }

@[simp]
private lemma eval_kripkeWorldTerm {Γ : List (Option S)}
    (M : MSStructure.{u, max u v w, w'} (kripkeInterpSig sig K))
    (ρ : MSEnv M.Carrier Γ) (wd : K.World) :
    (kripkeWorldTerm sig K wd).eval M ρ = M.funMap (.worldConst wd) (fun i => i.elim0) := by
  simp only [kripkeWorldTerm, MSTerm.eval_func]
  congr 1; funext i; exact i.elim0

@[simp]
private lemma eval_kripkeDomTerm {Γ : List (Option S)} {s : S}
    (M : MSStructure.{u, max u v w, w'} (kripkeInterpSig sig K))
    (ρ : MSEnv M.Carrier Γ) (d : K.outerDom s) :
    (kripkeDomTerm sig K d).eval M ρ = M.funMap (.domConst d) (fun i => i.elim0) := by
  simp only [kripkeDomTerm, MSTerm.eval_func]
  congr 1; funext i; exact i.elim0

/-- Compaction equivalence for constant domains (`§4.2`, `main.tex:1024-1032`): when
`K.HasConstantDomains`, any model of `kripkeWorldsTheory sig K` satisfies the compacted
world-universal domain theory `kripkeCompactedDomainsTheory sig K` iff it satisfies the full
world-by-world `kripkeDomainsTheory sig K`. -/
theorem kripke_compaction_constant_domains_equiv [Fintype K.World] [∀ s, Fintype (K.outerDom s)]
    (hconst : K.HasConstantDomains)
    (M : MSStructure.{u, max u v w, w'} (kripkeInterpSig sig K))
    (hw : (kripkeWorldsTheory sig K).Models M) :
    (kripkeCompactedDomainsTheory sig K).Models M ↔
      (kripkeDomainsTheory sig K).Models M := by
  rw [MSTheory.models_iff] at hw
  have hwCov : ∀ w : M.Carrier none,
      ∃ wd : K.World, w = M.funMap (.worldConst wd) (fun i => i.elim0) := by
    intro w
    have h := hw _ (Or.inl rfl)
    rw [MSSentence.realize_eq_formula, MSFormula.realize_all] at h
    have h' := h w
    rw [MSFormula.realize_disjList] at h'
    rcases h' with ⟨_, hmem, hw'⟩
    rcases List.mem_map.1 hmem with ⟨wd, _, rfl⟩
    simp only [MSFormula.realize_equal, MSTerm.eval_var, msCons_zero, eval_kripkeWorldTerm] at hw'
    exact ⟨wd, hw'⟩
  have hpairEq : ∀ (wd : K.World) (s : S) (d : K.outerDom s),
      (fun i : Fin 2 => (pairTerm (kripkeWorldTerm sig K wd) (kripkeDomTerm sig K d) i).eval M
        msEmpty) =
      (fun i : Fin 2 => (pairTerm (.var (.succ .zero)) (.var .zero) i).eval M
        (msCons (M.funMap (.domConst d) (fun i => i.elim0))
          (msCons (M.funMap (.worldConst wd) (fun i => i.elim0)) msEmpty))) := by
    intro wd s d
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact eval_kripkeWorldTerm sig K M msEmpty wd
    · exact eval_kripkeDomTerm sig K M msEmpty d
  rw [MSTheory.models_iff, MSTheory.models_iff]
  constructor
  · intro hcomp φ hφ
    rcases hφ with ⟨s, rfl⟩ | ⟨s, d₁, d₂, hne, rfl⟩ | ⟨wd, s, d, _, rfl⟩ |
      ⟨wd, s, d, hnmem, rfl⟩
    · exact hcomp _ (Or.inl ⟨s, rfl⟩)
    · exact hcomp _ (Or.inr (Or.inl ⟨s, d₁, d₂, hne, rfl⟩))
    · have hall := hcomp _ (Or.inr (Or.inr ⟨s, rfl⟩))
      rw [MSSentence.realize_eq_formula, kripkeCompactedConstDomAxiom, MSFormula.realize_all]
        at hall
      have hall1 := hall (M.funMap (.worldConst wd) (fun i => i.elim0))
      rw [MSFormula.realize_all] at hall1
      have hall2 := hall1 (M.funMap (.domConst d) (fun i => i.elim0))
      simp only [MSFormula.realize_rel] at hall2
      rw [MSSentence.realize_eq_formula]
      simp only [MSFormula.realize_rel]
      rw [hpairEq wd s d]
      exact hall2
    · exfalso
      apply hnmem
      rw [hconst wd s]
      exact Set.mem_univ d
  · intro hdom φ hφ
    rcases hφ with ⟨s, rfl⟩ | ⟨s, d₁, d₂, hne, rfl⟩ | ⟨s, rfl⟩
    · exact hdom _ (Or.inl ⟨s, rfl⟩)
    · exact hdom _ (Or.inr (Or.inl ⟨s, d₁, d₂, hne, rfl⟩))
    · rw [MSSentence.realize_eq_formula, kripkeCompactedConstDomAxiom, MSFormula.realize_all]
      intro w
      rw [MSFormula.realize_all]
      intro x
      rcases hwCov w with ⟨wd, rfl⟩
      have hxCov := hdom _ (Or.inl ⟨s, rfl⟩)
      rw [MSSentence.realize_eq_formula, MSFormula.realize_all] at hxCov
      have hxCov' := hxCov x
      rw [MSFormula.realize_disjList] at hxCov'
      rcases hxCov' with ⟨_, hmem, hx'⟩
      rcases List.mem_map.1 hmem with ⟨d, _, rfl⟩
      simp only [MSFormula.realize_equal, MSTerm.eval_var, msCons_zero, eval_kripkeDomTerm] at hx'
      rw [hx']
      have hdMem : d ∈ K.inWorldDom wd s := by rw [hconst wd s]; exact Set.mem_univ d
      have hinst := hdom _ (Or.inr (Or.inr (Or.inl ⟨wd, s, d, hdMem, rfl⟩)))
      rw [MSSentence.realize_eq_formula] at hinst
      simp only [MSFormula.realize_rel] at hinst ⊢
      rw [← hpairEq wd s d]
      exact hinst

/-- Canonical classical expansion of a Kripke model `K` to `kripkeInterpSig sig K`. -/
@[expose] def kripkeCanonicalClassical :
    MSStructure.{u, max u v w, w} (kripkeInterpSig sig K) where
  Carrier := kripkeCarrier K
  nonempty := (kripkeToClassical K).nonempty
  funMap := fun f xs =>
    match f with
    | .base f₀ => (kripkeToClassical K).funMap f₀ xs
    | .worldConst wd => wd
    | .domConst d => d
  relMap := fun R xs => (kripkeToClassical K).relMap R.down xs

/-- The canonical classical expansion of `K` satisfies `kripkeInterpTheory sig K`. -/
theorem kripkeCanonicalClassical_models [Fintype K.World] [∀ s, Fintype (K.outerDom s)] :
    (kripkeInterpTheory sig K).Models (kripkeCanonicalClassical sig K) := by
  rw [kripke_split_equiv, MSTheory.models_iff, MSTheory.models_iff, MSTheory.models_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ
    rcases hφ with rfl | ⟨w₁, w₂, hne, rfl⟩ | ⟨w₁, w₂, hacc, rfl⟩ | ⟨w₁, w₂, hnacc, rfl⟩ | rfl
    · rw [MSSentence.realize_eq_formula, MSFormula.realize_all]
      intro (wd : K.World)
      rw [MSFormula.realize_disjList]
      refine ⟨_, List.mem_map.2 ⟨wd, Finset.mem_toList.2 (Finset.mem_univ wd), rfl⟩, ?_⟩
      rw [MSFormula.realize_equal]
      rfl
    · rw [MSSentence.realize_eq_formula, MSFormula.realize_not, MSFormula.realize_equal]
      exact hne
    · rw [MSSentence.realize_eq_formula]
      simp only [MSFormula.realize_rel]
      exact hacc
    · rw [MSSentence.realize_eq_formula]
      simp only [MSFormula.realize_not, MSFormula.realize_rel]
      exact hnacc
    · rw [MSSentence.realize_eq_formula, MSFormula.realize_equal]
      rfl
  · intro φ hφ
    rcases hφ with ⟨s, rfl⟩ | ⟨s, d₁, d₂, hne, rfl⟩ | ⟨wd, s, d, hmem, rfl⟩ |
      ⟨wd, s, d, hnmem, rfl⟩
    · rw [MSSentence.realize_eq_formula, MSFormula.realize_all]
      intro (d : K.outerDom s)
      rw [MSFormula.realize_disjList]
      refine ⟨_, List.mem_map.2 ⟨d, Finset.mem_toList.2 (Finset.mem_univ d), rfl⟩, ?_⟩
      rw [MSFormula.realize_equal]
      rfl
    · rw [MSSentence.realize_eq_formula, MSFormula.realize_not, MSFormula.realize_equal]
      exact hne
    · rw [MSSentence.realize_eq_formula]
      simp only [MSFormula.realize_rel]
      exact hmem
    · rw [MSSentence.realize_eq_formula]
      simp only [MSFormula.realize_not, MSFormula.realize_rel]
      exact hnmem
  · intro φ hφ
    rcases hφ with ⟨wd, n, argSorts, res, f, xs, rfl⟩ |
      ⟨wd, n, argSorts, R, xs, hR, rfl⟩ |
      ⟨wd, n, argSorts, R, xs, hnR, rfl⟩
    · rw [MSSentence.realize_eq_formula, MSFormula.realize_equal]
      rfl
    · rw [MSSentence.realize_eq_formula]
      simp only [MSFormula.realize_rel]
      exact hR
    · rw [MSSentence.realize_eq_formula]
      simp only [MSFormula.realize_not, MSFormula.realize_rel]
      exact hnR

/-- Categoricity of finite-finite Kripke interpretation-formulae (`main.tex:966-986`,
`1052-1097`): every classical model `M` of `kripkeInterpTheory sig K` has its
`kripkeVerifySig`-reduct isomorphic (`MSEquiv`) to `kripkeToClassical K`. -/
noncomputable def kripkeInterp_categoricity [Fintype K.World] [∀ s, Fintype (K.outerDom s)]
    (M : MSStructure.{u, max u v w, w'} (kripkeInterpSig sig K))
    (hM : (kripkeInterpTheory sig K).Models M) :
    MSEquiv (kripkeToClassical K) ((kripkeVerifyToInterpHom sig K).reduct M) := by
  have ⟨hw, hd, hm⟩ := (kripke_split_equiv sig K M).1 hM
  rw [MSTheory.models_iff] at hw hd hm
  have hwBij : Function.Bijective
      (fun wd : K.World => M.funMap (.worldConst wd) (fun i => i.elim0)) := by
    constructor
    · intro w₁ w₂ heq
      by_contra hne
      have hdis := hw _ (Or.inr (Or.inl ⟨w₁, w₂, hne, rfl⟩))
      rw [MSSentence.realize_eq_formula, MSFormula.realize_not, MSFormula.realize_equal,
        eval_kripkeWorldTerm, eval_kripkeWorldTerm] at hdis
      exact hdis heq
    · intro x
      have hcov := hw _ (Or.inl rfl)
      rw [MSSentence.realize_eq_formula, MSFormula.realize_all] at hcov
      have hcov' := hcov x
      rw [MSFormula.realize_disjList] at hcov'
      rcases hcov' with ⟨_, hmem, hx⟩
      rcases List.mem_map.1 hmem with ⟨wd, _, rfl⟩
      simp only [MSFormula.realize_equal, MSTerm.eval_var, msCons_zero, eval_kripkeWorldTerm] at hx
      exact ⟨wd, hx.symm⟩
  have hdBij : ∀ s : S, Function.Bijective
      (fun d : K.outerDom s => M.funMap (.domConst d) (fun i => i.elim0)) := by
    intro s
    constructor
    · intro d₁ d₂ heq
      by_contra hne
      have hdis := hd _ (Or.inr (Or.inl ⟨s, d₁, d₂, hne, rfl⟩))
      rw [MSSentence.realize_eq_formula, MSFormula.realize_not, MSFormula.realize_equal,
        eval_kripkeDomTerm, eval_kripkeDomTerm] at hdis
      exact hdis heq
    · intro x
      have hcov := hd _ (Or.inl ⟨s, rfl⟩)
      rw [MSSentence.realize_eq_formula, MSFormula.realize_all] at hcov
      have hcov' := hcov x
      rw [MSFormula.realize_disjList] at hcov'
      rcases hcov' with ⟨_, hmem, hx⟩
      rcases List.mem_map.1 hmem with ⟨d, _, rfl⟩
      simp only [MSFormula.realize_equal, MSTerm.eval_var, msCons_zero, eval_kripkeDomTerm] at hx
      exact ⟨d, hx.symm⟩
  let e : ∀ s : Option S, kripkeCarrier K s ≃ M.Carrier s := fun s =>
    match s with
    | none => Equiv.ofBijective _ hwBij
    | some s => Equiv.ofBijective _ (hdBij s)
  refine ⟨e, ?_, ?_⟩
  · intro n argSorts res f xs
    cases f with
    | localWorld =>
      have hloc := hw _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rw [MSSentence.realize_eq_formula, MSFormula.realize_equal, MSTerm.eval_func,
        eval_kripkeWorldTerm] at hloc
      change M.funMap (.worldConst K.localWorld) (fun i => i.elim0) =
        M.funMap (.base .localWorld) (fun i => e (Fin.elim0 i) (xs i))
      rw [← hloc]
      congr 1; funext i; exact i.elim0
    | @worldFun n' argSorts' res' f₀ =>
      let wd : K.World := xs 0
      let args : ∀ i : Fin n', K.outerDom (argSorts' i) := fun i => xs i.succ
      have hfn := hm _ (Or.inl ⟨wd, n', argSorts', res', f₀, args, rfl⟩)
      rw [MSSentence.realize_eq_formula, MSFormula.realize_equal, MSTerm.eval_func,
        eval_kripkeDomTerm] at hfn
      change M.funMap (.domConst (K.worldFun wd f₀ args)) (fun i => i.elim0) =
        M.funMap (.base (.worldFun f₀)) (fun i => e _ (xs i))
      rw [← hfn]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact eval_kripkeWorldTerm sig K M msEmpty wd
      · exact eval_kripkeDomTerm sig K M msEmpty (args j)
  · intro n argSorts R xs
    cases R with
    | accessibleWorld =>
      let w₁ : K.World := xs 0
      let w₂ : K.World := xs 1
      have hargs :
          (fun i : Fin 2 => e (pairSort none none i) (xs i)) =
          (fun i : Fin 2 => (pairTerm (kripkeWorldTerm sig K w₁)
            (kripkeWorldTerm sig K w₂) i).eval M msEmpty) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (eval_kripkeWorldTerm sig K M msEmpty w₁).symm
        · have hj : j = 0 := Fin.eq_zero j
          subst hj
          exact (eval_kripkeWorldTerm sig K M msEmpty w₂).symm
      change M.relMap (ULift.up .accessibleWorld) (fun i => e (pairSort none none i) (xs i)) ↔
        K.accessible w₁ w₂
      rw [hargs]
      by_cases hacc : K.accessible w₁ w₂
      · have hpos := hw _ (Or.inr (Or.inr (Or.inl ⟨w₁, w₂, hacc, rfl⟩)))
        rw [MSSentence.realize_eq_formula] at hpos
        simp only [MSFormula.realize_rel] at hpos
        exact iff_of_true hpos hacc
      · have hneg := hw _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨w₁, w₂, hacc, rfl⟩))))
        rw [MSSentence.realize_eq_formula] at hneg
        simp only [MSFormula.realize_not, MSFormula.realize_rel] at hneg
        exact iff_of_false hneg hacc
    | inWorldDom s =>
      let wd : K.World := xs 0
      let d : K.outerDom s := xs 1
      have hargs :
          (fun i : Fin 2 => e (pairSort none (some s) i) (xs i)) =
          (fun i : Fin 2 => (pairTerm (kripkeWorldTerm sig K wd)
            (kripkeDomTerm sig K d) i).eval M msEmpty) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (eval_kripkeWorldTerm sig K M msEmpty wd).symm
        · have hj : j = 0 := Fin.eq_zero j
          subst hj
          exact (eval_kripkeDomTerm sig K M msEmpty d).symm
      change M.relMap (ULift.up (.inWorldDom s)) (fun i => e (pairSort none (some s) i) (xs i)) ↔
        d ∈ K.inWorldDom wd s
      rw [hargs]
      by_cases hmem : d ∈ K.inWorldDom wd s
      · have hpos := hd _ (Or.inr (Or.inr (Or.inl ⟨wd, s, d, hmem, rfl⟩)))
        rw [MSSentence.realize_eq_formula] at hpos
        simp only [MSFormula.realize_rel] at hpos
        exact iff_of_true hpos hmem
      · have hneg := hd _ (Or.inr (Or.inr (Or.inr ⟨wd, s, d, hmem, rfl⟩)))
        rw [MSSentence.realize_eq_formula] at hneg
        simp only [MSFormula.realize_not, MSFormula.realize_rel] at hneg
        exact iff_of_false hneg hmem
    | @worldRel n' argSorts' R₀ =>
      let wd : K.World := xs 0
      let args : ∀ i : Fin n', K.outerDom (argSorts' i) := fun i => xs i.succ
      have hargs :
          (fun i => e (prependWorldSort argSorts' i) (xs i)) =
          (fun i => (prependWorldTerm (kripkeWorldTerm sig K wd)
            (fun j => kripkeDomTerm sig K (args j)) i).eval M msEmpty) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (eval_kripkeWorldTerm sig K M msEmpty wd).symm
        · exact (eval_kripkeDomTerm sig K M msEmpty (args j)).symm
      change M.relMap (ULift.up (.worldRel R₀)) (fun i => e _ (xs i)) ↔ K.worldRel wd R₀ args
      rw [hargs]
      by_cases hR : K.worldRel wd R₀ args
      · have hpos := hm _ (Or.inr (Or.inl ⟨wd, n', argSorts', R₀, args, hR, rfl⟩))
        rw [MSSentence.realize_eq_formula] at hpos
        simp only [MSFormula.realize_rel] at hpos
        exact iff_of_true hpos hR
      · have hneg := hm _ (Or.inr (Or.inr ⟨wd, n', argSorts', R₀, args, hR, rfl⟩))
        rw [MSSentence.realize_eq_formula] at hneg
        simp only [MSFormula.realize_not, MSFormula.realize_rel] at hneg
        exact iff_of_false hneg hR

/-- Soundness and completeness of Kripke countermodel verification (`§4.3`, `main.tex:1052-1097`):
a finite-finite Kripke model `K` is a countermodel to `(AxGlobal, AxLocal, conj)` iff the purely
syntactic Kripke interpretation-formulae `kripkeInterpTheory sig K` classically entail every
embedded global axiom (`embedGlobal`), every embedded local axiom (`embedLocal`), and the
embedded negated conjecture (`embedLocal conj.not` for local conjectures, `(embedGlobal conj).not`
for global conjectures). -/
theorem kripke_verification_sound_and_complete [Fintype K.World] [∀ s, Fintype (K.outerDom s)]
    (AxGlobal AxLocal : ModalFOTheory sig) (conj : ModalFOSentence sig) (conjIsLocal : Bool) :
    ((∀ φ ∈ AxGlobal, MSTheory.Entails.{u, max u v w, w} (kripkeInterpTheory sig K)
        ((kripkeVerifyToInterpHom sig K).onSentence (embedGlobal φ))) ∧
     (∀ φ ∈ AxLocal, MSTheory.Entails.{u, max u v w, w} (kripkeInterpTheory sig K)
        ((kripkeVerifyToInterpHom sig K).onSentence (embedLocal φ))) ∧
     (if conjIsLocal then
        MSTheory.Entails.{u, max u v w, w} (kripkeInterpTheory sig K)
          ((kripkeVerifyToInterpHom sig K).onSentence (embedLocal conj.not))
      else
        MSTheory.Entails.{u, max u v w, w} (kripkeInterpTheory sig K)
          ((kripkeVerifyToInterpHom sig K).onSentence (embedGlobal conj).not))) ↔
      IsKripkeCountermodel K AxGlobal AxLocal conj conjIsLocal := by
  have hentIff : ∀ ψ : MSSentence (kripkeVerifySig sig),
      MSTheory.Entails.{u, max u v w, w} (kripkeInterpTheory sig K)
        ((kripkeVerifyToInterpHom sig K).onSentence ψ) ↔
        ψ.Realize (kripkeToClassical K) := by
    intro ψ
    rw [MSTheory.entails_iff]
    constructor
    · intro hent
      have hsat := hent (kripkeCanonicalClassical sig K) (kripkeCanonicalClassical_models sig K)
      rw [(kripkeVerifyToInterpHom sig K).realize_onSentence] at hsat
      exact (kripkeInterp_categoricity sig K _
        (kripkeCanonicalClassical_models sig K)).realize_sentence ψ |>.1 hsat
    · intro hsat M hM
      rw [(kripkeVerifyToInterpHom sig K).realize_onSentence]
      exact (kripkeInterp_categoricity sig K M hM).realize_sentence ψ |>.2 hsat
  simp only [IsKripkeCountermodel, hentIff, kripke_embedGlobal_iff, kripke_embedLocal_iff]
  cases conjIsLocal with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [MSSentence.realize_eq_formula, MSFormula.realize_not, ← MSSentence.realize_eq_formula,
      kripke_embedGlobal_iff]
  | true =>
    simp only [↓reduceIte, ModalFOSentence.RealizeLocal, ModalFOSentence.RealizeAt,
      ModalFOFormula.realize_not]

end FiniteFiniteKripkeInterpretation

end ClassicalEmbeddingAndInterpretationFormulae

section ModalLogicUnderspecification

universe u v

open Cslib.Logic.Modal Cslib.Logic.Modal.Unimodal

/-- Formalization of the modal-logic underspecification property (`§4`, `main.tex:939-942`) using
upstream `Cslib.Logic.Modal.Unimodal.{K, T, S4, S5}`:
1. `K ⊆ T ⊆ S4 ⊆ S5`;
2. any unimodal Kripke model whose accessibility relation is an equivalence relation validates
   every proposition in `K`, `T`, `S4`, and `S5` simultaneously, so the interpretation-formula
   alone underspecifies the modal logic without an explicit `logic` specification. -/
theorem kripke_logic_underspecification (World : Type u) (Atom : Type v) :
    (K World Atom ⊆ T World Atom ∧
     T World Atom ⊆ S4 World Atom ∧
     S4 World Atom ⊆ S5 World Atom) ∧
    (∀ (m : Cslib.Logic.Modal.Unimodal.Model World Atom),
      Equivalence m.rel →
      ∀ φ ∈ S5 World Atom, ∀ w : World, Cslib.Logic.Modal.Satisfies m w φ) := by
  refine ⟨⟨k_subset_t, ?_, ?_⟩, ?_⟩
  · intro φ hφ m hm w
    exact hφ m hm.1 w
  · intro φ hφ m hm w
    exact hφ m ⟨hm.1, hm.2.1⟩ w
  · intro m heq φ hφ w
    have hrefl : Std.Refl m.rel := ⟨heq.refl⟩
    have htrans : IsTrans World m.rel := ⟨fun _ _ _ => heq.trans⟩
    have heuc : Relation.RightEuclidean m.rel :=
      ⟨fun h₁ h₂ => heq.trans (heq.symm h₁) h₂⟩
    exact hφ m ⟨hrefl, htrans, heuc⟩ w

/-- Non-degenerate 2-world witness for `kripke_logic_underspecification` (`main.tex:939-942`):
the universal equivalence relation on `Bool` simultaneously yields a valid model for modal logics
`K`, `T`, `S4`, and `S5`. -/
theorem kripke_underspecification_witness :
    let m : Cslib.Logic.Modal.Unimodal.Model Bool Unit :=
      ⟨Cslib.Frame.ofRelation (τ := Cslib.Logic.Modal.τUnimodal Unit) (fun _ _ => True),
       fun w _ => w = true⟩
    Equivalence m.rel ∧
      (∀ φ ∈ K Bool Unit, ∀ w, Cslib.Logic.Modal.Satisfies m w φ) ∧
      (∀ φ ∈ S5 Bool Unit, ∀ w, Cslib.Logic.Modal.Satisfies m w φ) := by
  let m : Cslib.Logic.Modal.Unimodal.Model Bool Unit :=
    ⟨Cslib.Frame.ofRelation (τ := Cslib.Logic.Modal.τUnimodal Unit) (fun _ _ => True),
     fun w _ => w = true⟩
  have heq : Equivalence m.rel := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  have ⟨⟨hKT, hTS4, hS4S5⟩, hS5⟩ := kripke_logic_underspecification Bool Unit
  refine ⟨heq, fun φ hφ => hS5 m heq φ (hS4S5 (hTS4 (hKT hφ))), hS5 m heq⟩

end ModalLogicUnderspecification

section NXFThreeWorldWitness

/-- The three worlds `{w1, w2, w3}` of `NXF_Finite-Finite-Global.s` (`main.tex:966-976`). -/
inductive NXF3World : Type
  | w1
  | w2
  | w3
  deriving DecidableEq

instance : Fintype NXF3World where
  elems := {.w1, .w2, .w3}
  complete := fun x => by cases x <;> simp

/-- Exact accessibility relation of `NXF_Finite-Finite-Global.s` (`main.tex:970-974`):
`{(w1,w1), (w2,w2), (w1,w2), (w2,w3), (w3,w1)}`. -/
@[expose] def nxf3Accessible : NXF3World → NXF3World → Prop
  | .w1, .w1 => True
  | .w2, .w2 => True
  | .w1, .w2 => True
  | .w2, .w3 => True
  | .w3, .w1 => True
  | _, _ => False

/-- The 3-world frame of `NXF_Finite-Finite-Global.s` (`main.tex:970-974`) is serial (validating
modal logic `D`), yet NOT reflexive (not a `T`-frame because `¬ accessible(w3, w3)`). -/
theorem nxf3Accessible_serial_not_refl :
    Relation.Serial nxf3Accessible ∧ ¬ Std.Refl nxf3Accessible := by
  constructor
  · refine ⟨fun w => ?_⟩
    cases w with
    | w1 => exact ⟨.w1, trivial⟩
    | w2 => exact ⟨.w2, trivial⟩
    | w3 => exact ⟨.w1, trivial⟩
  · intro h
    exact h.refl .w3

/-- Two sorts `child` and `adult` for `NXF_Finite-Finite-Global.p` (`main.tex:1080-1081`). -/
inductive NXF3Sort : Type
  | child
  | adult
  deriving DecidableEq

/-- Two-element child domain `{charly, alex}` (non-degenerate, `main.tex:1019`, `1037`). -/
inductive ChildDom : Type
  | charly
  | alex
  deriving DecidableEq

instance : Fintype ChildDom where
  elems := {.charly, .alex}
  complete := fun x => by cases x <;> simp

/-- Two-element adult domain `{alice, bob}` (non-degenerate, `main.tex:1081`). -/
inductive AdultDom : Type
  | alice
  | bob
  deriving DecidableEq

instance : Fintype AdultDom where
  elems := {.alice, .bob}
  complete := fun x => by cases x <;> simp

/-- Relations of `NXF_Finite-Finite-Global.p`: `quiet(child)`, `sleepy(adult)`, and nullary
`rains` (`main.tex:1080-1088`). -/
inductive NXF3Rel : ∀ {n : ℕ}, (Fin n → NXF3Sort) → Type
  | quiet : NXF3Rel (fun _ : Fin 1 => NXF3Sort.child)
  | sleepy : NXF3Rel (fun _ : Fin 1 => NXF3Sort.adult)
  | rains : NXF3Rel Fin.elim0

/-- Many-sorted signature for `NXF_Finite-Finite-Global.p`. -/
@[expose] def nxf3Sig : MSSignature.{0, 0} NXF3Sort where
  Functions := fun _ _ => PEmpty
  Relations := NXF3Rel

/-- Outer domain family for `nxf3Sig`. -/
@[expose] def nxf3OuterDom : NXF3Sort → Type
  | .child => ChildDom
  | .adult => AdultDom

/-- Concrete 3-world constant-domain Kripke countermodel reproducing `NXF_Finite-Finite-Global.s`
(`main.tex:966-986`, `1041-1046`, `1079-1091`): `localWorld = w1`, `rains` holds in all 3 worlds,
`quiet` holds of all children, and `sleepy` holds of `alice`. -/
@[expose] def nxf3Model : FOKripkeModel.{0, 0, 0} nxf3Sig where
  World := NXF3World
  accessible := nxf3Accessible
  localWorld := .w1
  outerDom := nxf3OuterDom
  inWorldDom := fun _ _ => Set.univ
  worldDomNonempty := fun _ s => by
    cases s with
    | child => exact ⟨.charly, Set.mem_univ _⟩
    | adult => exact ⟨.alice, Set.mem_univ _⟩
  worldFun := fun _ {_ _ _} f => nomatch f
  worldRel := fun _ {_ _} R xs =>
    match R with
    | .quiet => True
    | .sleepy => xs 0 = AdultDom.alice
    | .rains => True

instance : Fintype nxf3Model.World := inferInstanceAs (Fintype NXF3World)

instance : ∀ s : NXF3Sort, Fintype (nxf3Model.outerDom s)
  | .child => inferInstanceAs (Fintype ChildDom)
  | .adult => inferInstanceAs (Fintype AdultDom)

/-- Unconditional non-degenerate 3-world Kripke verification witness reproducing
`NXF_Finite-Finite-Global.p` and `NXF_Finite-Finite-Global.s` (`main.tex:966-986`, `1079-1091`):
- global axiom `a1`: `! [C : child] : ¬ (¬ quiet(C) ∧ ? [A : adult] : sleepy(A))` holds in all
  3 worlds;
- local conjecture `c`: `{$possible} @ (~ rains)` is false at `$local_world = w1`;
- `kripkeInterpTheory nxf3Sig nxf3Model` classically entails both verification obligations. -/
theorem kripke_nxf_three_world_witness :
    let a1 : ModalFOSentence nxf3Sig :=
      .all .child
        (ModalFOFormula.not
          (ModalFOFormula.and
            (ModalFOFormula.not (.rel .quiet (fun _ => .var .zero)))
            (ModalFOFormula.ex .adult (.rel .sleepy (fun _ => .var .zero)))))
    let conj : ModalFOSentence nxf3Sig :=
      .diamond (ModalFOFormula.not (.rel .rains (fun i => i.elim0)))
    IsKripkeCountermodel nxf3Model {a1} ∅ conj true ∧
      MSTheory.Entails.{0, 0, 0} (kripkeInterpTheory nxf3Sig nxf3Model)
        ((kripkeVerifyToInterpHom nxf3Sig nxf3Model).onSentence (embedGlobal a1)) ∧
      MSTheory.Entails.{0, 0, 0} (kripkeInterpTheory nxf3Sig nxf3Model)
        ((kripkeVerifyToInterpHom nxf3Sig nxf3Model).onSentence (embedLocal conj.not)) := by
  let a1 : ModalFOSentence nxf3Sig :=
    .all .child
      (ModalFOFormula.not
        (ModalFOFormula.and
          (ModalFOFormula.not (.rel .quiet (fun _ => .var .zero)))
          (ModalFOFormula.ex .adult (.rel .sleepy (fun _ => .var .zero)))))
  let conj : ModalFOSentence nxf3Sig :=
    .diamond (ModalFOFormula.not (.rel .rains (fun i => i.elim0)))
  have hcm : IsKripkeCountermodel nxf3Model {a1} ∅ conj true := by
    refine ⟨?_, fun _ h => False.elim h, ?_⟩
    · intro φ hφ wd
      rw [Set.mem_singleton_iff.1 hφ]
      intro c _
      simp only [ModalFOFormula.realize_not, ModalFOFormula.realize_and, not_and]
      intro hnq
      exact False.elim (hnq trivial)
    · dsimp only [conj]
      simp only [↓reduceIte, ModalFOSentence.RealizeLocal, ModalFOSentence.RealizeAt,
        ModalFOFormula.Realize, ModalFOFormula.realize_not, not_exists, not_and, not_not]
      intro _ _
      trivial
  have hent := (kripke_verification_sound_and_complete nxf3Sig nxf3Model {a1} ∅ conj true).2 hcm
  exact ⟨hcm, hent.1 a1 (Set.mem_singleton a1), hent.2.2⟩

end NXFThreeWorldWitness

end Papers.arxiv_2406_06108
