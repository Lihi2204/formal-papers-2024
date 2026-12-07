module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Takahashi, "Interpretation of
   Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe", arXiv:2402.15074 (v5),
   https://arxiv.org/abs/2402.15074v5, DOI: https://doi.org/10.46298/lmcs-21(4:16)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15074.Universes
public import PaperLib.Data.W.Basic
public import PaperLib.Data.W.Bisim

/-!
# Aczel's Iterative Sets, Transitive Closure, and Accessibility over Tarski Universes

This module formalizes Aczel's iterative sets, propositions-as-types formula interpretation,
set-theoretic operations, transitive closure, and inductive accessibility from Section 3.2 and
Appendix B of Yuta Takahashi,
*Interpretation of Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe*
(`arXiv:2402.15074v5`), parameterized over any `TarskiUniverse.{u, v} U` so all results apply
both to a Mahlo universe `M` and to every reflected subuniverse `MahloUniverse.SubU f`.

## Main declarations
* `Papers.arxiv_2402_15074.IterativeSet`, `Papers.arxiv_2402_15074.BAll`,
  `Papers.arxiv_2402_15074.BEx`, `Papers.arxiv_2402_15074.tiIterativeSet`
* `Papers.arxiv_2402_15074.BisimType`, `Papers.arxiv_2402_15074.MemType`,
  `Papers.arxiv_2402_15074.SubsetType`, `Papers.arxiv_2402_15074.nonempty_bisimType_iff_bisim`
* `Papers.arxiv_2402_15074.CZFFormula`, `Papers.arxiv_2402_15074.czfInterp`,
  `Papers.arxiv_2402_15074.czfInterp_ext`, `Papers.arxiv_2402_15074.mk_transportEl_eq`
* `Papers.arxiv_2402_15074.emptyV`, `Papers.arxiv_2402_15074.upairV`,
  `Papers.arxiv_2402_15074.singletonV`, `Papers.arxiv_2402_15074.kpairV`,
  `Papers.arxiv_2402_15074.bisimType_of_kpairV_bisimType`, `Papers.arxiv_2402_15074.sUnionV`,
  `Papers.arxiv_2402_15074.bUnionV`, `Papers.arxiv_2402_15074.prodV`,
  `Papers.arxiv_2402_15074.omegaV`
* `Papers.arxiv_2402_15074.tcV`, `Papers.arxiv_2402_15074.tcVMkHeadEquiv`,
  `Papers.arxiv_2402_15074.IsTransitiveV`, `Papers.arxiv_2402_15074.tiTc`,
  `Papers.arxiv_2402_15074.TcAcc`, `Papers.arxiv_2402_15074.elimTcAcc`,
  `Papers.arxiv_2402_15074.invTcAcc`, `Papers.arxiv_2402_15074.accTcAcc`

## Source correspondence
* `mahlo_czf_final.tex`:
  - Section 3.2 (lines 758–820): `IterativeSet`, `idxV`, `BarV`, `predV`, `BAll`, `BEx`,
    `tiIterativeSet`, `sUnionV`, `bUnionV`.
  - Section 3.2 (lines 824–865, 928–941, 1158–1180): `tcV` (Def. 3.12), `TcAcc`,
    `mk_transportEl_eq`, `invTcAcc` & `accTcAcc`.
  - Appendix B (`\label{lem:tctrans}`, lines 1730–1735): `tiTc`, `tiTc_eq`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_15074

universe u v w u₁ u₂
open TarskiUniverse

/-- Aczel's type `𝕍 := W_{(x : U)} El x` of iterative sets. -/
abbrev IterativeSet (U : Type v) [TarskiUniverse.{u, v} U] : Type (max u v) :=
  WType (TarskiUniverse.El (U := U))

/-- Propositions-as-types bi-implication `(A → B) × (B → A)`. -/
abbrev TypeIff (A : Type u₁) (B : Type u₂) : Type (max u₁ u₂) := (A → B) × (B → A)

/-- First-order `CZF` formulas over `n` free variables. -/
inductive CZFFormula : ℕ → Type
  | eq {n : ℕ} : Fin n → Fin n → CZFFormula n
  | mem {n : ℕ} : Fin n → Fin n → CZFFormula n
  | bot {n : ℕ} : CZFFormula n
  | conj {n : ℕ} : CZFFormula n → CZFFormula n → CZFFormula n
  | disj {n : ℕ} : CZFFormula n → CZFFormula n → CZFFormula n
  | imp {n : ℕ} : CZFFormula n → CZFFormula n → CZFFormula n
  | ball {n : ℕ} : Fin n → CZFFormula (n + 1) → CZFFormula n
  | bex {n : ℕ} : Fin n → CZFFormula (n + 1) → CZFFormula n
  | all {n : ℕ} : CZFFormula (n + 1) → CZFFormula n
  | ex {n : ℕ} : CZFFormula (n + 1) → CZFFormula n

section IterativeSetTheory
variable {U : Type v} [TarskiUniverse.{u, v} U]

/-! ### 1. Projections, Bounded Quantifiers, and Transfinite Induction -/

/-- Root index `idx α : U` of an iterative set `α`. -/
abbrev idxV (α : IterativeSet U) : U := α.head
/-- Decoded branching type `ᾱ := El (idx α)` of `α`. -/
abbrev BarV (α : IterativeSet U) : Type u := El α.head
/-- Immediate-element family `pred α : ᾱ → IterativeSet U`. -/
abbrev predV (α : IterativeSet U) : BarV α → IterativeSet U := α.child

/-- Bounded universal quantification `∀ β ∈ α, F β`. -/
abbrev BAll (α : IterativeSet U) (F : IterativeSet U → Type w) : Type (max u w) :=
  ∀ x : El α.head, F (α.child x)

/-- Bounded existential quantification `∃ β ∈ α, F β`. -/
abbrev BEx (α : IterativeSet U) (F : IterativeSet U → Type w) : Type (max u w) :=
  Σ x : El α.head, F (α.child x)

/-- Transfinite induction combinator `TI_F` on `IterativeSet U`. -/
def tiIterativeSet {F : IterativeSet U → Type w}
    (step : ∀ α : IterativeSet U, BAll α F → F α) : ∀ α : IterativeSet U, F α
  | ⟨a, f⟩ => step ⟨a, f⟩ (fun x ↦ tiIterativeSet step (f x))

/-- Computation equation for `tiIterativeSet` on `WType.mk a f`. -/
@[simp] theorem tiIterativeSet_mk {F : IterativeSet U → Type w}
    (step : ∀ α : IterativeSet U, BAll α F → F α) (a : U) (f : El a → IterativeSet U) :
    tiIterativeSet step (WType.mk a f) =
      step (WType.mk a f) (fun x ↦ tiIterativeSet step (f x)) := by rfl

/-! ### 2. Bisimulation, Membership, Formula Extensionality, and Transport -/

/-- Constructive bisimulation `α ≐ β` on `IterativeSet U`. -/
@[expose] def BisimType : IterativeSet U → IterativeSet U → Type u
  | ⟨a, f⟩, ⟨b, g⟩ =>
    (∀ x : El a, Σ y : El b, BisimType (f x) (g y)) ×
      (∀ y : El b, Σ x : El a, BisimType (f x) (g y))

/-- Unfolding equation for `BisimType` on constructor trees `WType.mk a f` and `WType.mk b g`. -/
@[simp] theorem bisimType_mk (a : U) (f : El a → IterativeSet U) (b : U)
    (g : El b → IterativeSet U) :
    BisimType (WType.mk a f) (WType.mk b g) =
      ((∀ x : El a, Σ y : El b, BisimType (f x) (g y)) ×
        (∀ y : El b, Σ x : El a, BisimType (f x) (g y))) := by rfl

/-- Forward child-matching component of `h : BisimType α β`. -/
def BisimType.fwd {α β : IterativeSet U} (h : BisimType α β) (x : El α.head) :
    Σ y : El β.head, BisimType (α.child x) (β.child y) :=
  match α, β, h with | ⟨_, _⟩, ⟨_, _⟩, hp => hp.1 x

/-- Backward child-matching component of `h : BisimType α β`. -/
def BisimType.bwd {α β : IterativeSet U} (h : BisimType α β) (y : El β.head) :
    Σ x : El α.head, BisimType (α.child x) (β.child y) :=
  match α, β, h with | ⟨_, _⟩, ⟨_, _⟩, hp => hp.2 y

/-- Introduction constructor for `BisimType α β` from forward and backward child witnesses. -/
def BisimType.intro {α β : IterativeSet U}
    (fwd : ∀ x : El α.head, Σ y : El β.head, BisimType (α.child x) (β.child y))
    (bwd : ∀ y : El β.head, Σ x : El α.head, BisimType (α.child x) (β.child y)) :
    BisimType α β :=
  match α, β, fwd, bwd with | ⟨_, _⟩, ⟨_, _⟩, fwd, bwd => ⟨fwd, bwd⟩

/-- Reflexivity of constructive bisimulation `BisimType`. -/
def BisimType.refl : ∀ α : IterativeSet U, BisimType α α
  | ⟨_, f⟩ => ⟨fun x ↦ ⟨x, BisimType.refl (f x)⟩, fun x ↦ ⟨x, BisimType.refl (f x)⟩⟩

/-- Symmetry of constructive bisimulation `BisimType`. -/
def BisimType.symm : ∀ {α β : IterativeSet U}, BisimType α β → BisimType β α
  | ⟨_, _⟩, ⟨_, _⟩, ⟨h₁, h₂⟩ =>
    ⟨fun y ↦ let ⟨x, hxy⟩ := h₂ y; ⟨x, BisimType.symm hxy⟩,
     fun x ↦ let ⟨y, hxy⟩ := h₁ x; ⟨y, BisimType.symm hxy⟩⟩

/-- Transitivity of constructive bisimulation `BisimType`. -/
def BisimType.trans :
    ∀ {α β γ : IterativeSet U}, BisimType α β → BisimType β γ → BisimType α γ
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨hab₁, hab₂⟩, ⟨hbc₁, hbc₂⟩ =>
    ⟨fun x ↦ let ⟨y, hxy⟩ := hab₁ x; let ⟨z, hyz⟩ := hbc₁ y; ⟨z, BisimType.trans hxy hyz⟩,
     fun z ↦ let ⟨y, hyz⟩ := hbc₂ z; let ⟨x, hxy⟩ := hab₂ y; ⟨x, BisimType.trans hxy hyz⟩⟩

/-- Identity-to-bisimulation coercion turning `α = β` into `BisimType α β`. -/
def bisimType_of_eq {α β : IterativeSet U} (h : α = β) : BisimType α β := h ▸ BisimType.refl α

/-- Every constructive witness `BisimType α β` induces relational `WType.Bisim α β`. -/
theorem BisimType.toBisim {α β : IterativeSet U} (h : BisimType α β) : WType.Bisim α β := by
  induction α generalizing β with
  | mk a f ih =>
    rcases β with ⟨b, g⟩
    exact (WType.bisim_mk_iff a f b g).mpr
      ⟨fun x ↦ let ⟨y, hxy⟩ := h.1 x; ⟨y, ih x hxy⟩,
       fun y ↦ let ⟨x, hxy⟩ := h.2 y; ⟨x, ih x hxy⟩⟩

/-- Inhabitation of `BisimType α β` coincides with relational `WType.Bisim α β`. -/
theorem nonempty_bisimType_iff_bisim (α β : IterativeSet U) :
    Nonempty (BisimType α β) ↔ WType.Bisim α β := by
  refine ⟨fun ⟨h⟩ ↦ h.toBisim, ?_⟩
  induction α generalizing β with
  | mk a f ih =>
    rcases β with ⟨b, g⟩; intro h
    obtain ⟨h₁, h₂⟩ := (WType.bisim_mk_iff a f b g).mp h
    have hf : ∀ x : El a, Nonempty (Σ y : El b, BisimType (f x) (g y)) := fun x ↦ by
      obtain ⟨y, hxy⟩ := h₁ x; obtain ⟨w⟩ := ih x (g y) hxy; exact ⟨⟨y, w⟩⟩
    have hb : ∀ y : El b, Nonempty (Σ x : El a, BisimType (f x) (g y)) := fun y ↦ by
      obtain ⟨x, hxy⟩ := h₂ y; obtain ⟨w⟩ := ih x (g y) hxy; exact ⟨⟨x, w⟩⟩
    exact ⟨⟨fun x ↦ Classical.choice (hf x), fun y ↦ Classical.choice (hb y)⟩⟩

/-- Constructive membership `α ∈ β := ∃ γ ∈ β, α ≐ γ`. -/
@[expose] def MemType (α β : IterativeSet U) : Type u := BEx β (fun γ ↦ BisimType α γ)

/-- Every immediate subtree `α.child x` belongs to `α` via `MemType`. -/
def memType_child (α : IterativeSet U) (x : El α.head) : MemType (α.child x) α :=
  ⟨x, BisimType.refl (α.child x)⟩

/-- Constructive set inclusion `α ⊆ β := Π γ : 𝕍, γ ∈ α → γ ∈ β`. -/
@[expose] def SubsetType (α β : IterativeSet U) : Type (max u v) :=
  ∀ γ : IterativeSet U, MemType γ α → MemType γ β

/-- Constructive equivalence between `SubsetType α β` and bounded `BAll α (MemType · β)`. -/
def subsetTypeEquivBAll (α β : IterativeSet U) :
    TypeIff (SubsetType α β) (BAll α (fun γ ↦ MemType γ β)) :=
  ⟨fun h x ↦ h (α.child x) (memType_child α x),
   fun h _ ⟨x, hγ⟩ ↦ let ⟨y, hy⟩ := h x; ⟨y, hγ.trans hy⟩⟩

/-- Eta identity `α = WType.mk (idx α) (pred α)` on `IterativeSet U`. -/
theorem eta_iterativeSet (α : IterativeSet U) : α = WType.mk α.head α.child := by
  exact (WType.mk_head_child α).symm

/-- Constructive bisimulation companion `α ≐ WType.mk (idx α) (pred α)`. -/
def bisimType_eta (α : IterativeSet U) : BisimType α (WType.mk α.head α.child) :=
  bisimType_of_eq (eta_iterativeSet α)

/-- Right extensionality of `MemType` under bisimulation (`α ≐ β → γ ∈ α → γ ∈ β`). -/
def memType_of_bisimType_right {α β : IterativeSet U} (h : BisimType α β) (γ : IterativeSet U) :
    MemType γ α → MemType γ β :=
  fun ⟨x, hγx⟩ ↦ let ⟨y, hxy⟩ := h.fwd x; ⟨y, hγx.trans hxy⟩

/-- Left extensionality of `MemType` (`α ≐ β → α ∈ γ → β ∈ γ`). -/
def memType_of_bisimType_left {α β γ : IterativeSet U} (h : BisimType α β) :
    MemType α γ → MemType β γ :=
  fun ⟨z, haz⟩ ↦ ⟨z, h.symm.trans haz⟩

/-- Pointwise bisimilar families yield `WType.mk a f ≐ WType.mk a g`. -/
def bisimType_mk_of_pointwise (a : U) (f g : El a → IterativeSet U)
    (h : ∀ x : El a, BisimType (f x) (g x)) : BisimType (WType.mk a f) (WType.mk a g) :=
  ⟨fun x ↦ ⟨x, h x⟩, fun y ↦ ⟨y, h y⟩⟩

/-- Extensionality characterization of `BisimType` on `IterativeSet U` from mutual membership
inclusion. -/
def bisimType_of_ext {α β : IterativeSet U}
    (h₁ : ∀ γ : IterativeSet U, MemType γ α → MemType γ β)
    (h₂ : ∀ γ : IterativeSet U, MemType γ β → MemType γ α) : BisimType α β :=
  match α, β, h₁, h₂ with
  | ⟨_, f⟩, ⟨_, g⟩, h₁, h₂ =>
    ⟨fun x ↦ h₁ (f x) ⟨x, BisimType.refl (f x)⟩,
     fun y ↦ let ⟨x, hyx⟩ := h₂ (g y) ⟨y, BisimType.refl (g y)⟩; ⟨x, hyx.symm⟩⟩

/-- Aczel's interpretation `φ*` of `CZFFormula n` on `IterativeSet U`. -/
@[expose] def czfInterp : {n : ℕ} → CZFFormula n → (Fin n → IterativeSet U) → Type (max u v)
  | _, .eq i j, ρ => ULift.{v} (BisimType (ρ i) (ρ j))
  | _, .mem i j, ρ => ULift.{v} (MemType (ρ i) (ρ j))
  | _, .bot, _ => ULift.{v} (El (finCode (U := U) 0))
  | _, .conj φ ψ, ρ => czfInterp φ ρ × czfInterp ψ ρ
  | _, .disj φ ψ, ρ => czfInterp φ ρ ⊕ czfInterp ψ ρ
  | _, .imp φ ψ, ρ => czfInterp φ ρ → czfInterp ψ ρ
  | _, .ball i φ, ρ => BAll (ρ i) (fun β ↦ czfInterp φ (Fin.cases β ρ))
  | _, .bex i φ, ρ => BEx (ρ i) (fun β ↦ czfInterp φ (Fin.cases β ρ))
  | _, .all φ, ρ => ∀ α : IterativeSet U, czfInterp φ (Fin.cases α ρ)
  | _, .ex φ, ρ => Σ α : IterativeSet U, czfInterp φ (Fin.cases α ρ)

/-- Pointwise bisimilar variable assignments preserve `czfInterp`. -/
def czfInterp_congr :
    ∀ {n : ℕ} (φ : CZFFormula n) {ρ₁ ρ₂ : Fin n → IterativeSet U},
      (∀ i : Fin n, BisimType (ρ₁ i) (ρ₂ i)) → czfInterp φ ρ₁ → czfInterp φ ρ₂
  | _, .eq i j, _, _, hρ => fun hij ↦ ⟨(hρ i).symm.trans (hij.down.trans (hρ j))⟩
  | _, .mem i j, _, _, hρ => fun hm ↦
    ⟨memType_of_bisimType_right (hρ j) _ (memType_of_bisimType_left (hρ i) hm.down)⟩
  | _, .bot, _, _, _ => id
  | _, .conj φ ψ, _, _, hρ => fun hp ↦ ⟨czfInterp_congr φ hρ hp.1, czfInterp_congr ψ hρ hp.2⟩
  | _, .disj φ ψ, _, _, hρ =>
    Sum.elim (fun hp ↦ .inl (czfInterp_congr φ hρ hp)) (fun hq ↦ .inr (czfInterp_congr ψ hρ hq))
  | _, .imp φ ψ, _, _, hρ => fun hf hφ₂ ↦
    czfInterp_congr ψ hρ (hf (czfInterp_congr φ (fun i ↦ (hρ i).symm) hφ₂))
  | _, .ball i φ, _, _, hρ => fun hb y ↦
    let ⟨x, hxy⟩ := (hρ i).bwd y; czfInterp_congr φ (Fin.cases hxy hρ) (hb x)
  | _, .bex i φ, _, _, hρ => fun ⟨x, hx⟩ ↦
    let ⟨y, hxy⟩ := (hρ i).fwd x; ⟨y, czfInterp_congr φ (Fin.cases hxy hρ) hx⟩
  | _, .all φ, _, _, hρ => fun ha α ↦
    czfInterp_congr φ (Fin.cases (BisimType.refl α) hρ) (ha α)
  | _, .ex φ, _, _, hρ => fun ⟨α, hα⟩ ↦
    ⟨α, czfInterp_congr φ (Fin.cases (BisimType.refl α) hρ) hα⟩

/-- Extensionality of `czfInterp`: `y ≐ z` transports `φ*[x₁, …, xₙ, y]` to
`φ*[x₁, …, xₙ, z]`. -/
def czfInterp_ext {n : ℕ} (φ : CZFFormula (n + 1)) (xs : Fin n → IterativeSet U)
    {y z : IterativeSet U} (hyz : BisimType y z) :
    czfInterp φ (Fin.lastCases y xs) → czfInterp φ (Fin.lastCases z xs) :=
  czfInterp_congr φ <|
    Fin.lastCases (motive := fun i ↦ BisimType (Fin.lastCases y xs i) (Fin.lastCases z xs i))
      (by rw [Fin.lastCases_last, Fin.lastCases_last]; exact hyz)
      (fun i ↦ by
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; exact BisimType.refl (xs i))

/-- Transport `transport^{El} : a = b → El a → El b` along equal codes in `U`. -/
@[expose] def transportEl {a b : U} (p : a = b) : El a → El b := fun x ↦ p ▸ x

/-- Invariance of `WType.mk` under code equality via `transportEl`. -/
theorem mk_transportEl_eq {a b : U} (p : a = b) (g : El b → IterativeSet U) :
    WType.mk a (fun x ↦ g (transportEl p x)) = WType.mk b g := by cases p; rfl

/-- Bisimulation invariance of `WType.mk` under code equality via `transportEl`. -/
def bisimType_mk_transportEl {a b : U} (p : a = b) (g : El b → IterativeSet U) :
    BisimType (WType.mk a (fun x ↦ g (transportEl p x))) (WType.mk b g) :=
  bisimType_of_eq (mk_transportEl_eq p g)

/-! ### 3. Constructive Set Operations on `IterativeSet U` -/

/-- The empty iterative set `∅` indexed by `finCode 0`. -/
@[expose] def emptyV : IterativeSet U :=
  WType.mk (finCode (U := U) 0) (fun x ↦ Fin.elim0 (finEquiv 0 x))

/-- Elimination rule `MemType γ emptyV → Empty`. -/
def memType_emptyV_elim {γ : IterativeSet U} (h : MemType γ (emptyV (U := U))) : Empty :=
  Fin.elim0 (finEquiv 0 h.1)

/-- Constructive unordered pair `{α, β}` indexed by `finCode 2`. -/
@[expose] def upairV (α β : IterativeSet U) : IterativeSet U :=
  WType.mk (finCode 2) (fun i ↦ match finEquiv 2 i with | ⟨0, _⟩ => α | ⟨_ + 1, _⟩ => β)

/-- Left element introduction `α ∈ {α, β}` for `upairV`. -/
def memType_upairV_left (α β : IterativeSet U) : MemType α (upairV α β) :=
  ⟨(finEquiv 2).symm 0, bisimType_of_eq (by simp [upairV])⟩

/-- Right element introduction `β ∈ {α, β}` for `upairV`. -/
def memType_upairV_right (α β : IterativeSet U) : MemType β (upairV α β) :=
  ⟨(finEquiv 2).symm 1, bisimType_of_eq (by simp [upairV])⟩

/-- Constructive case analysis on `γ ∈ {α, β}` yielding `(γ ≐ α) ⊕ (γ ≐ β)`. -/
def memType_upairV_elim {γ α β : IterativeSet U} (h : MemType γ (upairV α β)) :
    BisimType γ α ⊕ BisimType γ β :=
  match hm : finEquiv 2 h.1 with
  | ⟨0, _⟩ => .inl (h.2.trans (bisimType_of_eq (by simp [upairV, hm])))
  | ⟨_ + 1, _⟩ => .inr (h.2.trans (bisimType_of_eq (by simp [upairV, hm])))

/-- Bidirectional characterization `γ ∈ {α, β} ↔ (γ ≐ α) ⊕ (γ ≐ β)`. -/
def memType_upairV_iff (γ α β : IterativeSet U) :
    TypeIff (MemType γ (upairV α β)) (BisimType γ α ⊕ BisimType γ β) :=
  ⟨memType_upairV_elim, Sum.elim
    (fun hα ↦ memType_of_bisimType_left hα.symm (memType_upairV_left α β))
    (fun hβ ↦ memType_of_bisimType_left hβ.symm (memType_upairV_right α β))⟩

/-- Bisimulation congruence for unordered pairs `upairV`. -/
def bisimType_upairV_congr {α₁ α₂ β₁ β₂ : IterativeSet U}
    (hα : BisimType α₁ α₂) (hβ : BisimType β₁ β₂) :
    BisimType (upairV α₁ β₁) (upairV α₂ β₂) :=
  bisimType_of_ext
    (fun _ h ↦ (memType_upairV_iff _ α₂ β₂).2
      ((memType_upairV_elim h).map (·.trans hα) (·.trans hβ)))
    (fun _ h ↦ (memType_upairV_iff _ α₁ β₁).2
      ((memType_upairV_elim h).map (·.trans hα.symm) (·.trans hβ.symm)))

/-- Constructive singleton `{α}` indexed by `finCode 1`. -/
@[expose] def singletonV (α : IterativeSet U) : IterativeSet U := WType.mk (finCode 1) (fun _ ↦ α)

/-- Canonical membership witness `α ∈ {α}` for `singletonV`. -/
def memType_singletonV_self (α : IterativeSet U) : MemType α (singletonV α) :=
  ⟨(finEquiv 1).symm 0, BisimType.refl α⟩

/-- Bidirectional characterization `γ ∈ {α} ↔ γ ≐ α` for `singletonV`. -/
def memType_singletonV_iff (γ α : IterativeSet U) :
    TypeIff (MemType γ (singletonV α)) (BisimType γ α) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(finEquiv 1).symm 0, h⟩⟩

/-- Bisimulation congruence for `singletonV`. -/
def bisimType_singletonV_congr {α β : IterativeSet U} (h : BisimType α β) :
    BisimType (singletonV α) (singletonV β) :=
  bisimType_mk_of_pointwise (finCode 1) (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ h)

/-- Constructive injectivity `{α} ≐ {β} → α ≐ β` for `singletonV`. -/
def bisimType_of_singletonV_bisimType {α β : IterativeSet U}
    (h : BisimType (singletonV α) (singletonV β)) : BisimType α β :=
  (memType_of_bisimType_right h α (memType_singletonV_self α)).2

/-- Kuratowski ordered pair `⟨α, β⟩ := {{α}, {α, β}}` on `IterativeSet U`. -/
@[expose] def kpairV (α β : IterativeSet U) : IterativeSet U := upairV (singletonV α) (upairV α β)

/-- Bisimulation congruence for Kuratowski ordered pairs `kpairV`. -/
def bisimType_kpairV_congr {α₁ α₂ β₁ β₂ : IterativeSet U}
    (hα : BisimType α₁ α₂) (hβ : BisimType β₁ β₂) :
    BisimType (kpairV α₁ β₁) (kpairV α₂ β₂) :=
  bisimType_upairV_congr (bisimType_singletonV_congr hα) (bisimType_upairV_congr hα hβ)

/-- Constructive Kuratowski pair injectivity `⟨α₁, β₁⟩ ≐ ⟨α₂, β₂⟩ → (α₁ ≐ α₂) × (β₁ ≐ β₂)`
without excluded middle, proved by `Fin 2` index case analysis on `upairV`. -/
def bisimType_of_kpairV_bisimType {α₁ β₁ α₂ β₂ : IterativeSet U}
    (h : BisimType (kpairV α₁ β₁) (kpairV α₂ β₂)) :
    BisimType α₁ α₂ × BisimType β₁ β₂ :=
  let hα : BisimType α₁ α₂ :=
    match memType_upairV_elim (memType_of_bisimType_right h _ (memType_upairV_left _ _)) with
    | .inl hs => bisimType_of_singletonV_bisimType hs
    | .inr hu => (memType_of_bisimType_right hu.symm α₂ (memType_upairV_left α₂ β₂)).2.symm
  let hβ : BisimType β₁ β₂ :=
    match memType_upairV_elim (memType_of_bisimType_right h _ (memType_upairV_right _ _)) with
    | .inl hu₁s₂ =>
      let hβ₁α₂ := (memType_of_bisimType_right hu₁s₂ β₁ (memType_upairV_right α₁ β₁)).2
      match memType_upairV_elim
          (memType_of_bisimType_right h.symm _ (memType_upairV_right _ _)) with
      | .inl hu₂s₁ =>
        hβ₁α₂.trans (hα.symm.trans
          (memType_of_bisimType_right hu₂s₁ β₂ (memType_upairV_right α₂ β₂)).2.symm)
      | .inr hu₂u₁ =>
        hβ₁α₂.trans
          (memType_of_bisimType_right (hu₂u₁.trans hu₁s₂) β₂ (memType_upairV_right α₂ β₂)).2.symm
    | .inr hu₁u₂ =>
      match memType_upairV_elim
          (memType_of_bisimType_right hu₁u₂ β₁ (memType_upairV_right α₁ β₁)) with
      | .inr hβ₁β₂ => hβ₁β₂
      | .inl hβ₁α₂ =>
        match memType_upairV_elim
            (memType_of_bisimType_right hu₁u₂.symm β₂ (memType_upairV_right α₂ β₂)) with
        | .inl hβ₂α₁ => hβ₁α₂.trans (hα.symm.trans hβ₂α₁.symm)
        | .inr hβ₂β₁ => hβ₂β₁.symm
  ⟨hα, hβ⟩

/-- Set union operator `⋃ α` indexed by `sigmaCode α.head (λ x. (α.child x).head)`. -/
@[expose] def sUnionV (α : IterativeSet U) : IterativeSet U :=
  WType.mk (sigmaCode α.head (fun x ↦ (α.child x).head)) (fun p ↦
    let xy := sigmaEquiv α.head (fun x ↦ (α.child x).head) p; (α.child xy.1).child xy.2)

/-- Elimination `γ ∈ ⋃ α → ∃ δ ∈ α, γ ∈ δ`. -/
def memType_sUnionV_elim {γ α : IterativeSet U} (h : MemType γ (sUnionV α)) :
    BEx α (fun δ ↦ MemType γ δ) :=
  let xy := sigmaEquiv α.head (fun x ↦ (α.child x).head) h.1; ⟨xy.1, ⟨xy.2, h.2⟩⟩

/-- Introduction `(∃ δ ∈ α, γ ∈ δ) → γ ∈ ⋃ α`. -/
def memType_sUnionV_intro {γ α : IterativeSet U} (h : BEx α (fun δ ↦ MemType γ δ)) :
    MemType γ (sUnionV α) :=
  ⟨(sigmaEquiv α.head (fun x ↦ (α.child x).head)).symm ⟨h.1, h.2.1⟩,
    h.2.2.trans <| bisimType_of_eq <| by
      dsimp only [sUnionV, WType.child_mk]; rw [Equiv.apply_symm_apply]⟩

/-- Characterization `γ ∈ ⋃ α ↔ ∃ δ ∈ α, γ ∈ δ`. -/
def memType_sUnionV_iff (α γ : IterativeSet U) :
    TypeIff (MemType γ (sUnionV α)) (BEx α (fun δ ↦ MemType γ δ)) :=
  ⟨memType_sUnionV_elim, memType_sUnionV_intro⟩

/-- Unbounded witness introduction `γ ∈ δ → δ ∈ α → γ ∈ ⋃ α`. -/
def memType_sUnionV_of_memType {γ δ α : IterativeSet U}
    (hγδ : MemType γ δ) (hδα : MemType δ α) : MemType γ (sUnionV α) :=
  memType_sUnionV_intro ⟨hδα.1, memType_of_bisimType_right hδα.2 γ hγδ⟩

/-- Bisimulation congruence for `sUnionV`. -/
def bisimType_sUnionV_congr {α β : IterativeSet U} (h : BisimType α β) :
    BisimType (sUnionV α) (sUnionV β) :=
  bisimType_of_ext
    (fun γ hm ↦ let ⟨x, hγx⟩ := memType_sUnionV_elim hm; let ⟨y, hxy⟩ := h.fwd x
      memType_sUnionV_intro ⟨y, memType_of_bisimType_right hxy γ hγx⟩)
    (fun γ hm ↦ let ⟨y, hγy⟩ := memType_sUnionV_elim hm; let ⟨x, hxy⟩ := h.bwd y
      memType_sUnionV_intro ⟨x, memType_of_bisimType_right hxy.symm γ hγy⟩)

/-- Binary union `α₁ ∪ α₂` indexed by `sumCode α₁.head α₂.head`. -/
@[expose] def bUnionV (α₁ α₂ : IterativeSet U) : IterativeSet U :=
  WType.mk (sumCode α₁.head α₂.head)
    (fun s ↦ Sum.elim α₁.child α₂.child (sumEquiv α₁.head α₂.head s))

/-- Left inclusion `γ ∈ α₁ → γ ∈ α₁ ∪ α₂` for `bUnionV`. -/
def memType_bUnionV_left {γ : IterativeSet U} (α₁ α₂ : IterativeSet U) (h : MemType γ α₁) :
    MemType γ (bUnionV α₁ α₂) :=
  ⟨(sumEquiv α₁.head α₂.head).symm (.inl h.1), h.2.trans (bisimType_of_eq (by simp [bUnionV]))⟩

/-- Right inclusion `γ ∈ α₂ → γ ∈ α₁ ∪ α₂` for `bUnionV`. -/
def memType_bUnionV_right {γ : IterativeSet U} (α₁ α₂ : IterativeSet U) (h : MemType γ α₂) :
    MemType γ (bUnionV α₁ α₂) :=
  ⟨(sumEquiv α₁.head α₂.head).symm (.inr h.1), h.2.trans (bisimType_of_eq (by simp [bUnionV]))⟩

/-- Elimination `γ ∈ α₁ ∪ α₂ → (γ ∈ α₁) ⊕ (γ ∈ α₂)`. -/
def memType_bUnionV_elim {γ α₁ α₂ : IterativeSet U} (h : MemType γ (bUnionV α₁ α₂)) :
    MemType γ α₁ ⊕ MemType γ α₂ :=
  match hm : sumEquiv α₁.head α₂.head h.1 with
  | .inl x => .inl ⟨x, h.2.trans (bisimType_of_eq (by simp [bUnionV, hm]))⟩
  | .inr y => .inr ⟨y, h.2.trans (bisimType_of_eq (by simp [bUnionV, hm]))⟩

/-- Characterization `γ ∈ α₁ ∪ α₂ ↔ (γ ∈ α₁) ⊕ (γ ∈ α₂)`. -/
def memType_bUnionV_iff (α₁ α₂ γ : IterativeSet U) :
    TypeIff (MemType γ (bUnionV α₁ α₂)) (MemType γ α₁ ⊕ MemType γ α₂) :=
  ⟨memType_bUnionV_elim, Sum.elim (memType_bUnionV_left α₁ α₂) (memType_bUnionV_right α₁ α₂)⟩

/-- Bisimulation congruence for binary union `bUnionV`. -/
def bisimType_bUnionV_congr {α₁ α₂ β₁ β₂ : IterativeSet U}
    (hα : BisimType α₁ α₂) (hβ : BisimType β₁ β₂) :
    BisimType (bUnionV α₁ β₁) (bUnionV α₂ β₂) :=
  bisimType_of_ext
    (fun γ hm ↦ (memType_bUnionV_iff α₂ β₂ γ).2
      ((memType_bUnionV_elim hm).map
        (memType_of_bisimType_right hα γ) (memType_of_bisimType_right hβ γ)))
    (fun γ hm ↦ (memType_bUnionV_iff α₁ β₁ γ).2
      ((memType_bUnionV_elim hm).map
        (memType_of_bisimType_right hα.symm γ) (memType_of_bisimType_right hβ.symm γ)))

/-- Constructive Cartesian product `α × β` with Kuratowski pair children `kpairV`. -/
@[expose] def prodV (α β : IterativeSet U) : IterativeSet U :=
  WType.mk (sigmaCode α.head (fun _ ↦ β.head)) (fun p ↦
    let ij := sigmaEquiv α.head (fun _ ↦ β.head) p; kpairV (α.child ij.1) (β.child ij.2))

/-- Ordered-pair introduction `ξ ∈ α → η ∈ β → ⟨ξ, η⟩ ∈ α × β` for `prodV`. -/
def kpairV_memType_prodV {ξ η α β : IterativeSet U}
    (hξ : MemType ξ α) (hη : MemType η β) : MemType (kpairV ξ η) (prodV α β) :=
  ⟨(sigmaEquiv α.head (fun _ ↦ β.head)).symm ⟨hξ.1, hη.1⟩,
    (bisimType_kpairV_congr hξ.2 hη.2).trans <| bisimType_of_eq <| by
      dsimp only [prodV, WType.child_mk]; rw [Equiv.apply_symm_apply]⟩

/-- Bidirectional characterization of membership in `prodV α β`. -/
def memType_prodV_iff (α β γ : IterativeSet U) :
    TypeIff (MemType γ (prodV α β)) (BEx α (fun ξ ↦ BEx β (fun η ↦ BisimType γ (kpairV ξ η)))) :=
  ⟨fun h ↦ let ij := sigmaEquiv α.head (fun _ ↦ β.head) h.1; ⟨ij.1, ⟨ij.2, h.2⟩⟩,
   fun ⟨i, ⟨j, hγ⟩⟩ ↦ memType_of_bisimType_left hγ.symm
      (kpairV_memType_prodV (memType_child α i) (memType_child β j))⟩

/-- Bidirectional characterization `⟨ξ, η⟩ ∈ α × β ↔ (ξ ∈ α) × (η ∈ β)`. -/
def kpairV_memType_prodV_iff (α β ξ η : IterativeSet U) :
    TypeIff (MemType (kpairV ξ η) (prodV α β)) (MemType ξ α × MemType η β) :=
  ⟨fun h ↦ let ⟨i, ⟨j, hp⟩⟩ := (memType_prodV_iff α β _).1 h
    let ⟨hξ, hη⟩ := bisimType_of_kpairV_bisimType hp; ⟨⟨i, hξ⟩, ⟨j, hη⟩⟩,
   fun ⟨hξ, hη⟩ ↦ kpairV_memType_prodV hξ hη⟩

/-- Finite von Neumann ordinals `n ↦ {0, …, n - 1}` in `IterativeSet U`. -/
@[expose] def natToV : ℕ → IterativeSet U
  | 0 => emptyV (U := U)
  | n + 1 => bUnionV (natToV n) (singletonV (natToV n))

/-- The infinite set `ω` indexed by `natCode` with children `natToV` (`CZF` Infinity). -/
@[expose] def omegaV : IterativeSet U := WType.mk (natCode (U := U)) (fun x ↦ natToV (natEquiv x))

/-- Every finite von Neumann iterative set `natToV n` belongs to `omegaV`. -/
def memType_natToV_omegaV (n : ℕ) : MemType (natToV (U := U) n) omegaV :=
  ⟨natEquiv.symm n, bisimType_of_eq (by simp [omegaV])⟩

/-- Bidirectional characterization of membership in `omegaV`. -/
def memType_omegaV_iff (γ : IterativeSet U) :
    TypeIff (MemType γ (omegaV (U := U))) (Σ n : ℕ, BisimType γ (natToV n)) :=
  ⟨fun h ↦ ⟨natEquiv h.1, h.2⟩,
   fun ⟨n, hn⟩ ↦ memType_of_bisimType_left hn.symm (memType_natToV_omegaV n)⟩

/-- Inductive closure of `omegaV` under `α ↦ α ∪ {α}` (`CZF` Infinity interpretation). -/
def memType_succ_omegaV {α : IterativeSet U} (h : MemType α omegaV) :
    MemType (bUnionV α (singletonV α)) omegaV :=
  let ⟨n, hn⟩ := (memType_omegaV_iff α).1 h
  memType_of_bisimType_left
    (bisimType_bUnionV_congr hn (bisimType_singletonV_congr hn)).symm
    (memType_natToV_omegaV (n + 1))

/-! ### 4. Transitive Closure `tcV`, Strong Induction `tiTc`, and Accessibility `TcAcc` -/

/-- Transitive closure `tc(sup(a, f)) := sup(a, f) ∪ ⋃ sup(a, λ x. tc(f x))`. -/
@[expose] def tcV : IterativeSet U → IterativeSet U
  | ⟨a, f⟩ => bUnionV ⟨a, f⟩ (sUnionV ⟨a, fun x ↦ tcV (f x)⟩)

/-- Structural unfolding equation for `tcV` on `WType.mk a f`. -/
theorem tcV_mk (a : U) (f : El a → IterativeSet U) :
    tcV (WType.mk a f) =
      bUnionV (WType.mk a f) (sUnionV (WType.mk a (fun x ↦ tcV (f x)))) := by rfl

/-- Canonical branching-domain equivalence for `tcV (WType.mk a f)`. -/
@[expose] def tcVMkHeadEquiv (a : U) (f : El a → IterativeSet U) :
    El (tcV (WType.mk a f)).head ≃ El a ⊕ Σ z : El a, El (tcV (f z)).head :=
  (sumEquiv a (sigmaCode a (fun z ↦ (tcV (f z)).head))).trans
    (Equiv.sumCongr (Equiv.refl (El a)) (sigmaEquiv a (fun z ↦ (tcV (f z)).head)))

/-- Left child equation `pred (tc (sup(a, f))) (i z) = f z`. -/
@[simp] theorem tcV_mk_child_inl (a : U) (f : El a → IterativeSet U) (z : El a) :
    (tcV (WType.mk a f)).child ((tcVMkHeadEquiv a f).symm (.inl z)) = f z := by
  let sc := sigmaCode a (fun z ↦ (tcV (f z)).head)
  let se := sigmaEquiv a (fun z ↦ (tcV (f z)).head)
  change Sum.elim f (fun p ↦ (tcV (f (se p).1)).child (se p).2)
    (sumEquiv a sc ((sumEquiv a sc).symm (.inl z))) = f z
  rw [Equiv.apply_symm_apply]; rfl

/-- Right child equation `pred (tc (sup(a, f))) (j w) = pred (tc (f w.1)) w.2`. -/
@[simp] theorem tcV_mk_child_inr (a : U) (f : El a → IterativeSet U)
    (w : Σ z : El a, El (tcV (f z)).head) :
    (tcV (WType.mk a f)).child ((tcVMkHeadEquiv a f).symm (.inr w)) =
      (tcV (f w.1)).child w.2 := by
  let sc := sigmaCode a (fun z ↦ (tcV (f z)).head)
  let se := sigmaEquiv a (fun z ↦ (tcV (f z)).head)
  change Sum.elim f (fun p ↦ (tcV (f (se p).1)).child (se p).2)
    (sumEquiv a sc ((sumEquiv a sc).symm (.inr (se.symm w)))) = (tcV (f w.1)).child w.2
  rw [Equiv.apply_symm_apply]; dsimp only [Sum.elim_inr]; rw [Equiv.apply_symm_apply]

/-- Cast-free dependent case-split combinator over `x : El (tcV (WType.mk a f)).head`. -/
@[expose] def tcVMkCases {P : IterativeSet U → Sort w} (a : U) (f : El a → IterativeSet U)
    (inlCase : ∀ z : El a, P (f z))
    (inrCase : ∀ (z : El a) (y : El (tcV (f z)).head), P ((tcV (f z)).child y))
    (x : El (tcV (WType.mk a f)).head) : P ((tcV (WType.mk a f)).child x) :=
  let se := sigmaEquiv a (fun z ↦ (tcV (f z)).head)
  @Sum.casesOn _ _
    (fun s ↦ P (Sum.elim f (fun p ↦ (tcV (f (se p).1)).child (se p).2) s))
    (sumEquiv a (sigmaCode a (fun z ↦ (tcV (f z)).head)) x) inlCase (fun _ ↦ inrCase _ _)

/-- Constructive transitivity predicate `∀ β ∈ α, ∀ γ ∈ β, γ ∈ α`. -/
@[expose] def IsTransitiveV (α : IterativeSet U) : Type u :=
  BAll α (fun β ↦ BAll β (fun γ ↦ MemType γ α))

/-- Unbounded membership transitivity `γ ∈ β → β ∈ α → γ ∈ α` from `IsTransitiveV α`. -/
def IsTransitiveV.memType_trans {α β γ : IterativeSet U}
    (hα : IsTransitiveV α) (hγβ : MemType γ β) (hβα : MemType β α) : MemType γ α :=
  let ⟨y, hγy⟩ := memType_of_bisimType_right hβα.2 γ hγβ
  let ⟨z, hyz⟩ := hα hβα.1 y; ⟨z, hγy.trans hyz⟩

/-- Bisimulation invariance of `IsTransitiveV`. -/
def IsTransitiveV.congr {α β : IterativeSet U} (h : BisimType α β) (hα : IsTransitiveV α) :
    IsTransitiveV β :=
  fun y z ↦ memType_of_bisimType_right h _
    (hα.memType_trans (memType_child (β.child y) z)
      (memType_of_bisimType_right h.symm (β.child y) (memType_child β y)))

/-- Bisimulation congruence for `tcV`. -/
def bisimType_tcV_congr : ∀ {α β : IterativeSet U}, BisimType α β → BisimType (tcV α) (tcV β)
  | ⟨_, _⟩, ⟨_, _⟩, ⟨h₁, h₂⟩ =>
    bisimType_bUnionV_congr ⟨h₁, h₂⟩ (bisimType_sUnionV_congr
      ⟨fun x ↦ let ⟨y, hxy⟩ := h₁ x; ⟨y, bisimType_tcV_congr hxy⟩,
       fun y ↦ let ⟨x, hxy⟩ := h₂ y; ⟨x, bisimType_tcV_congr hxy⟩⟩)

/-- Inclusion `β ∈ α → β ∈ tcV α`. -/
def memType_tcV_of_memType {α β : IterativeSet U} (h : MemType β α) : MemType β (tcV α) :=
  match α, h with | ⟨a, f⟩, hm => memType_bUnionV_left ⟨a, f⟩ (sUnionV ⟨a, fun x ↦ tcV (f x)⟩) hm

private def memType_tcV_step :
    ∀ (α : IterativeSet U) {β γ : IterativeSet U},
      MemType γ β → MemType β (tcV α) → MemType γ (tcV α)
  | ⟨a, f⟩, _, γ, hγβ, hβ =>
    match memType_bUnionV_elim hβ with
    | .inl ⟨x, hβx⟩ =>
      memType_bUnionV_right ⟨a, f⟩ _ (memType_sUnionV_intro ⟨x,
        memType_of_bisimType_right (bisimType_tcV_congr hβx) γ (memType_tcV_of_memType hγβ)⟩)
    | .inr hβ_su =>
      let ⟨x, hβ_fx⟩ := memType_sUnionV_elim hβ_su
      memType_bUnionV_right ⟨a, f⟩ _ (memType_sUnionV_intro ⟨x, memType_tcV_step (f x) hγβ hβ_fx⟩)

/-- Every transitive closure `tcV α` is a transitive iterative set (`IsTransitiveV (tcV α)`). -/
def isTransitiveV_tcV (α : IterativeSet U) : IsTransitiveV (tcV α) :=
  fun x y ↦ memType_tcV_step α (memType_child ((tcV α).child x) y) (memType_child (tcV α) x)

/-- Transitivity across nested transitive closures: `γ ∈ tcV β → β ∈ tcV α → γ ∈ tcV α`. -/
def memType_tcV_trans :
    ∀ {α β γ : IterativeSet U}, MemType γ (tcV β) → MemType β (tcV α) → MemType γ (tcV α)
  | α, ⟨b, g⟩, _, h₁, h₂ =>
    match memType_bUnionV_elim h₁ with
    | .inl hγβ => (isTransitiveV_tcV α).memType_trans hγβ h₂
    | .inr hγ_su =>
      let ⟨y, hγ_gy⟩ := memType_sUnionV_elim hγ_su
      memType_tcV_trans hγ_gy ((isTransitiveV_tcV α).memType_trans (memType_child ⟨b, g⟩ y) h₂)

private def tiTcAux {F : IterativeSet U → Type w}
    (step : ∀ α : IterativeSet U, BAll (tcV α) F → F α) :
    ∀ α : IterativeSet U, F α × BAll (tcV α) F
  | ⟨a, f⟩ =>
    let ih := fun z ↦ tiTcAux step (f z)
    let htc : BAll (tcV ⟨a, f⟩) F := tcVMkCases a f (fun z ↦ (ih z).1) (fun z y ↦ (ih z).2 y)
    ⟨step ⟨a, f⟩ htc, htc⟩

/-- Strong transfinite induction `TI^{tc}` along transitive closures `tcV α` in intensional
Martin-Löf type theory. -/
def tiTc {F : IterativeSet U → Type w}
    (step : ∀ α : IterativeSet U, BAll (tcV α) F → F α) (α : IterativeSet U) : F α :=
  (tiTcAux step α).1

private lemma tiTcAux_snd_eq {F : IterativeSet U → Type w}
    (step : ∀ α : IterativeSet U, BAll (tcV α) F → F α) (α : IterativeSet U) :
    ∀ x : El (tcV α).head, (tiTcAux step α).2 x = (tiTcAux step ((tcV α).child x)).1 := by
  induction α with
  | mk a f ih =>
    intro x
    let sc := sigmaCode a (fun z ↦ (tcV (f z)).head)
    let se := sigmaEquiv a (fun z ↦ (tcV (f z)).head)
    change Sum.casesOn (sumEquiv a sc x) (fun z ↦ (tiTcAux step (f z)).1)
        (fun p ↦ (tiTcAux step (f (se p).1)).2 (se p).2) =
      (tiTcAux step (Sum.elim f (fun p ↦ (tcV (f (se p).1)).child (se p).2) (sumEquiv a sc x))).1
    rcases sumEquiv a sc x with z | p
    · rfl
    · exact ih _ _

/-- Fixpoint unfolding equation for `tiTc` (`TI^{tc}`). -/
theorem tiTc_eq {F : IterativeSet U → Type w}
    (step : ∀ α : IterativeSet U, BAll (tcV α) F → F α) (α : IterativeSet U) :
    tiTc step α = step α (fun x ↦ tiTc step ((tcV α).child x)) := by
  rcases α with ⟨a, f⟩
  change step ⟨a, f⟩ (tiTcAux step ⟨a, f⟩).2 =
    step ⟨a, f⟩ (fun x ↦ (tiTcAux step ((tcV ⟨a, f⟩).child x)).1)
  congr 1; funext x; exact tiTcAux_snd_eq step ⟨a, f⟩ x

/-- Inductive accessibility predicate `TcAcc α` along transitive closures `tcV α`. -/
inductive TcAcc : IterativeSet U → Type (max u v)
  | prog {α : IterativeSet U} (f : ∀ x : El (tcV α).head, TcAcc ((tcV α).child x)) : TcAcc α

/-- Elimination combinator `E_{Acc}` for `TcAcc`. -/
@[expose] def elimTcAcc {C : ∀ β : IterativeSet U, TcAcc β → Sort w} (α : IterativeSet U)
    (t : TcAcc α)
    (g : ∀ (γ : IterativeSet U) (f : ∀ y : El (tcV γ).head, TcAcc ((tcV γ).child y)),
      (∀ y : El (tcV γ).head, C ((tcV γ).child y) (f y)) → C γ (TcAcc.prog f)) : C α t :=
  match t with | .prog f => g α f (fun y ↦ elimTcAcc ((tcV α).child y) (f y) g)

/-- Computation rule `Acc-eq` for `elimTcAcc`. -/
@[simp] theorem elimTcAcc_prog {C : ∀ β : IterativeSet U, TcAcc β → Sort w} (α : IterativeSet U)
    (f : ∀ y : El (tcV α).head, TcAcc ((tcV α).child y))
    (g : ∀ (γ : IterativeSet U) (f' : ∀ y : El (tcV γ).head, TcAcc ((tcV γ).child y)),
      (∀ y : El (tcV γ).head, C ((tcV γ).child y) (f' y)) → C γ (TcAcc.prog f')) :
    elimTcAcc α (TcAcc.prog f) g = g α f (fun y ↦ elimTcAcc ((tcV α).child y) (f y) g) := by rfl

/-- Inversion combinator `inv` extracting child accessibility witnesses from `TcAcc α`. -/
@[expose] def invTcAcc (α : IterativeSet U) (t : TcAcc α) :
    ∀ x : El (tcV α).head, TcAcc ((tcV α).child x) :=
  match t with | .prog f => f

/-- Computation equation `invTcAcc α (TcAcc.prog f) = f`. -/
@[simp] theorem invTcAcc_prog (α : IterativeSet U)
    (f : ∀ x : El (tcV α).head, TcAcc ((tcV α).child x)) : invTcAcc α (TcAcc.prog f) = f := by rfl

/-- Universal accessibility term `acc : Π (α : 𝕍), TcAcc α` constructed by `WType` recursion
using `invTcAcc`. -/
def accTcAcc : ∀ α : IterativeSet U, TcAcc α
  | ⟨a, f⟩ =>
    TcAcc.prog (tcVMkCases a f
      (fun z ↦ accTcAcc (f z)) (fun z y ↦ invTcAcc (f z) (accTcAcc (f z)) y))

/-- Left branch equation `g (i z) = acc (f z)` in `accTcAcc`. -/
theorem invTcAcc_accTcAcc_inl (a : U) (f : El a → IterativeSet U) (z : El a) :
    HEq (invTcAcc (WType.mk a f) (accTcAcc (WType.mk a f)) ((tcVMkHeadEquiv a f).symm (.inl z)))
      (accTcAcc (f z)) := by
  let sc := sigmaCode a (fun z ↦ (tcV (f z)).head)
  let se := sigmaEquiv a (fun z ↦ (tcV (f z)).head)
  change HEq (@Sum.casesOn _ _
      (fun s ↦ TcAcc (Sum.elim f (fun p ↦ (tcV (f (se p).1)).child (se p).2) s))
      (sumEquiv a sc ((sumEquiv a sc).symm (.inl z)))
      (fun z ↦ accTcAcc (f z)) (fun _ ↦ invTcAcc _ (accTcAcc _) _)) (accTcAcc (f z))
  rw [Equiv.apply_symm_apply]; rfl

/-- Right branch equation `g (j w) = inv (f w.1) (acc (f w.1)) w.2` in `accTcAcc`. -/
theorem invTcAcc_accTcAcc_inr (a : U) (f : El a → IterativeSet U)
    (w : Σ z : El a, El (tcV (f z)).head) :
    HEq (invTcAcc (WType.mk a f) (accTcAcc (WType.mk a f)) ((tcVMkHeadEquiv a f).symm (.inr w)))
      (invTcAcc (f w.1) (accTcAcc (f w.1)) w.2) := by
  let sc := sigmaCode a (fun z ↦ (tcV (f z)).head)
  let se := sigmaEquiv a (fun z ↦ (tcV (f z)).head)
  change HEq (@Sum.casesOn _ _
      (fun s ↦ TcAcc (Sum.elim f (fun p ↦ (tcV (f (se p).1)).child (se p).2) s))
      (sumEquiv a sc ((sumEquiv a sc).symm (.inr (se.symm w))))
      (fun z ↦ accTcAcc (f z)) (fun _ ↦ invTcAcc _ (accTcAcc _) _))
    (invTcAcc (f w.1) (accTcAcc (f w.1)) w.2)
  rw [Equiv.apply_symm_apply]; dsimp only [Sum.elim_inr]; rw [Equiv.apply_symm_apply]

end IterativeSetTheory

end Papers.arxiv_2402_15074
