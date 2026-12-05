module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó,
   "Continuous and algebraic domains in univalent foundations", arXiv:2407.06956,
   https://arxiv.org/abs/2407.06956, DOI: https://doi.org/10.1016/j.jpaa.2025.108072. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06956.Continuity

/-!
# Pseudocontinuity and Poset Reflection of the Ind-Completion (Section 6.2)

Formalization of poset reflections of preorders, the quotient supremum map
`⊔_≈ : Ind_V(D)/≈ → D`, pseudocontinuity, its choice-dependent relationship to continuity,
and the unique-left-adjoint characterization on the poset reflection from Section 6.2
(`\label{sec:pseudocontinuity}`, lines 2465–2668) of Tom de Jong and Martín Hötzel Escardó,
*Continuous and algebraic domains in univalent foundations*
(`submission.tex`, `arXiv:2407.06956`).

## Main declarations

- **Poset reflection of a preorder** (Sec. 6.2, ll. 2475–2478, 2505–2516):
  `Preorder.EquivRel`, `Preorder.equivRel_iff`, `Preorder.equivRel_refl`,
  `Preorder.equivRel_symm`, `Preorder.equivRel_trans`, `PosetReflection`,
  `PosetReflection.mk`, `PosetReflection.mk_surjective`, `PosetReflection.le`,
  `PosetReflection.toPoset`, `PosetReflection.le_mk`, `PosetReflection.mk_eq_iff`,
  `PosetReflection.isSet`, `PosetReflection.liftToPoset`, `PosetReflection.liftToPoset_mk`,
  `PosetReflection.liftToPoset_monotone`, `PosetReflection.liftToPoset_unique`.
- **Ind-completion poset reflection and `⊔_≈`** (Sec. 6.2, ll. 2505–2516):
  `indQuotPoset`, `indQuotMk`, `indQuotMk_surjective`, `indQuot_ind`, `indQuotPoset_le_mk`,
  `indQuotMk_eq_iff`, `indQuotPoset_isSet`, `indSupQuotMap` (`⊔_≈`), `indSupQuotMap_mk`
  (`\eqref{supremum-map-quotient-comm}`), `indSupQuotMap_monotone`, `indSupQuotMap_unique`.
- **Pseudocontinuity and comparison with continuity** (Sec. 6.2, ll. 2480–2504, 2644–2667):
  `IsPseudocontinuous`, `isPseudocontinuous_iff`, `isPseudocontinuous_isProp`,
  `IsPseudocontinuousTrunc`, `isPseudocontinuousTrunc_isProp`, `isPseudocontinuous_iff_trunc`,
  `ContinuityData.isPseudocontinuous`, `IsContinuous.isPseudocontinuous`,
  `ContinuityData.isPseudocontinuousTrunc`, `IsContinuousTrunc.isPseudocontinuousTrunc`,
  `TypeTheoreticChoice`, `isContinuousTrunc_of_pseudocontinuousTrunc_of_choice`,
  `isPseudocontinuous_iff_isContinuous_of_choice`,
  `isPseudocontinuous_iff_isContinuous_classical`.
- **Unique left adjoint on the poset reflection** (Sec. 6.2, ll. 2518–2610):
  `IsLeftAdjointToSupQuot`, `isLeftAdjointToSupQuot_iff`, `isLeftAdjointToSupQuot_iff_adj`,
  `isLeftAdjointToSupQuot_unique`, `isLeftAdjointToSupQuot_isProp`, `ApproxSpace`,
  `approxSpace_to_indQuotMk_const`, `leftAdjointQuotAtTrunc`,
  `leftAdjointQuot_of_pseudocontinuousTrunc`,
  `isPseudocontinuousTrunc_iff_hasLeftAdjoint_quotient`,
  `isPseudocontinuous_iff_hasLeftAdjoint_quotient` (Prop. ll. 2518–2610).
- **Concrete benchmarks**: `omegaDCPO_isPseudocontinuous`, `omegaDCPO_leftAdjointQuot_unique`,
  `indQuotPoset_identifies_mutually_exceeding`.

## Source correspondence

- Section 6.2 (`\label{sec:pseudocontinuity}`, ll. 2465–2668):
  - Poset reflection `Ind_V(D)/≈` (ll. 2475–2478, 2505–2516) -> `PosetReflection`,
    `PosetReflection.toPoset`, `indQuotPoset`, `indQuotMk`.
  - Pseudocontinuity definition (ll. 2486–2496) -> `IsPseudocontinuous`,
    `IsPseudocontinuousTrunc`.
  - Hierarchy `ContinuityData → IsContinuous → IsPseudocontinuous` and choice reversal
    (ll. 2498–2503, `\label{pseudocontinuous-choice-issues}` ll. 2644–2667) ->
    `ContinuityData.isPseudocontinuous`, `IsContinuous.isPseudocontinuous`,
    `TypeTheoreticChoice`, `isPseudocontinuous_iff_isContinuous_of_choice`,
    `isPseudocontinuous_iff_isContinuous_classical`.
  - Quotient supremum map `\eqref{supremum-map-quotient-comm}` (ll. 2505–2516) ->
    `indSupQuotMap`, `indSupQuotMap_mk`, `indSupQuotMap_monotone`, `indSupQuotMap_unique`.
  - Left adjoint proposition (ll. 2518–2610) -> `IsLeftAdjointToSupQuot`,
    `isLeftAdjointToSupQuot_isProp`, `leftAdjointQuot_of_pseudocontinuousTrunc`,
    `isPseudocontinuous_iff_hasLeftAdjoint_quotient`.
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

universe v u t u' t'

/-! ### Poset reflection of a preorder (Sec. 6.2, ll. 2475–2478, 2505–2516) -/

/-- Bilateral order equivalence `x ≈ y` (`P.Le x y ∧ P.Le y x`) on a preorder `P`. -/
def Preorder.EquivRel (P : Preorder.{u, t}) (x y : P.carrier) : Prop :=
  P.Le x y ∧ P.Le y x

theorem Preorder.equivRel_iff (P : Preorder.{u, t}) (x y : P.carrier) :
    P.EquivRel x y ↔ P.Le x y ∧ P.Le y x :=
  Iff.rfl

theorem Preorder.equivRel_refl (P : Preorder.{u, t}) (x : P.carrier) :
    P.EquivRel x x :=
  ⟨P.le_refl x, P.le_refl x⟩

theorem Preorder.equivRel_symm {P : Preorder.{u, t}} {x y : P.carrier}
    (h : P.EquivRel x y) : P.EquivRel y x :=
  ⟨h.2, h.1⟩

theorem Preorder.equivRel_trans {P : Preorder.{u, t}} {x y z : P.carrier}
    (hxy : P.EquivRel x y) (hyz : P.EquivRel y z) : P.EquivRel x z :=
  ⟨P.le_trans hxy.1 hyz.1, P.le_trans hyz.2 hxy.2⟩

/-- The poset reflection `P / ≈` of a preorder `P`, quotiented by `P.EquivRel`. -/
def PosetReflection (P : Preorder.{u, t}) : Type u :=
  Quot (Preorder.EquivRel P)

/-- Quotient projection `[-] : P → P / ≈`. -/
def PosetReflection.mk {P : Preorder.{u, t}} (x : P.carrier) : PosetReflection P :=
  Quot.mk _ x

/-- Surjectivity of `PosetReflection.mk`. -/
theorem PosetReflection.mk_surjective (P : Preorder.{u, t}) :
    Function.Surjective (PosetReflection.mk (P := P)) :=
  fun q ↦ Quot.inductionOn q fun x ↦ ⟨x, rfl⟩

/-- Order relation on `PosetReflection P` taking values in `Omega.{t}`. -/
def PosetReflection.le (P : Preorder.{u, t}) :
    PosetReflection P → PosetReflection P → Omega.{t} :=
  Quot.lift
    (fun x ↦ Quot.lift (fun y ↦ P.le x y)
      (fun _ _ hy ↦ Omega.ext
        ⟨fun h ↦ P.le_trans h hy.1, fun h ↦ P.le_trans h hy.2⟩))
    (fun _ _ hx ↦ funext fun q ↦ Quot.inductionOn q fun _ ↦ Omega.ext
      ⟨fun h ↦ P.le_trans hx.2 h, fun h ↦ P.le_trans hx.1 h⟩)

/-- The poset `(P / ≈, ≤)` on `PosetReflection P`. -/
def PosetReflection.toPoset (P : Preorder.{u, t}) : Poset.{u, t} where
  toPreorder :=
    { carrier := PosetReflection P
      le := PosetReflection.le P
      leRefl := fun q ↦ Omega.witnessOfHolds (Quot.inductionOn q fun x ↦ P.le_refl x)
      leTrans := fun q₁ q₂ q₃ h₁₂ h₂₃ ↦ Omega.witnessOfHolds (by
        have hp₁₂ : (PosetReflection.le P q₁ q₂).Holds := Omega.holdsOfWitness h₁₂
        have hp₂₃ : (PosetReflection.le P q₂ q₃).Holds := Omega.holdsOfWitness h₂₃
        refine Quot.inductionOn q₁ (fun x₁ h12 h23 ↦ ?_) hp₁₂ hp₂₃
        · refine Quot.inductionOn q₂ (fun x₂ h12' h23' ↦ ?_) h12 h23
          · refine Quot.inductionOn q₃ (fun x₃ h12'' h23'' ↦ ?_) h12' h23'
            exact P.le_trans h12'' h23'') }
  leAntisymm := fun q₁ q₂ h₁₂ h₂₁ ↦ PLift.up (by
    have hp₁₂ : (PosetReflection.le P q₁ q₂).Holds := Omega.holdsOfWitness h₁₂
    have hp₂₁ : (PosetReflection.le P q₂ q₁).Holds := Omega.holdsOfWitness h₂₁
    refine Quot.inductionOn q₁ (fun x₁ h12 h21 ↦ ?_) hp₁₂ hp₂₁
    · refine Quot.inductionOn q₂ (fun x₂ h12' h21' ↦ ?_) h12 h21
      · exact Quot.sound ⟨h12', h21'⟩)

@[simp] theorem PosetReflection.le_mk (P : Preorder.{u, t}) (x y : P.carrier) :
    (PosetReflection.toPoset P).Le (PosetReflection.mk x) (PosetReflection.mk y) ↔ P.Le x y :=
  Iff.rfl

theorem PosetReflection.mk_eq_iff (P : Preorder.{u, t}) (x y : P.carrier) :
    PosetReflection.mk x = PosetReflection.mk y ↔ P.Le x y ∧ P.Le y x := by
  constructor
  · intro h
    have h1 : (PosetReflection.toPoset P).Le (PosetReflection.mk x) (PosetReflection.mk y) := by
      rw [h]
      exact (PosetReflection.toPoset P).le_refl _
    have h2 : (PosetReflection.toPoset P).Le (PosetReflection.mk y) (PosetReflection.mk x) := by
      rw [h]
      exact (PosetReflection.toPoset P).le_refl _
    exact ⟨(PosetReflection.le_mk P x y).mp h1, (PosetReflection.le_mk P y x).mp h2⟩
  · intro h
    exact Quot.sound h

/-- Every poset reflection is a set (`posets_are_sets`). -/
theorem PosetReflection.isSet (P : Preorder.{u, t}) : IsSet (PosetReflection P) :=
  posets_are_sets (PosetReflection.toPoset P)

/-- Universal property of `PosetReflection`: every monotone map from `P` into a poset `Q`
factors through `PosetReflection.mk`. -/
def PosetReflection.liftToPoset {P : Preorder.{u, t}} {Q : Poset.{u', t'}}
    (f : P.carrier → Q.carrier) (hf : IsMonotonePreorder P Q.toPreorder f) :
    (PosetReflection.toPoset P).carrier → Q.carrier :=
  Quot.lift f (fun _ _ h ↦ Q.le_antisymm (hf _ _ h.1) (hf _ _ h.2))

@[simp] theorem PosetReflection.liftToPoset_mk {P : Preorder.{u, t}} {Q : Poset.{u', t'}}
    (f : P.carrier → Q.carrier) (hf : IsMonotonePreorder P Q.toPreorder f) (x : P.carrier) :
    PosetReflection.liftToPoset f hf (PosetReflection.mk x) = f x :=
  rfl

theorem PosetReflection.liftToPoset_monotone {P : Preorder.{u, t}} {Q : Poset.{u', t'}}
    (f : P.carrier → Q.carrier) (hf : IsMonotonePreorder P Q.toPreorder f) :
    IsMonotonePreorder (PosetReflection.toPoset P).toPreorder Q.toPreorder
      (PosetReflection.liftToPoset f hf) := by
  intro q₁ q₂ hle
  refine Quot.inductionOn q₁ (fun x₁ ↦ ?_) q₂ hle
  intro y₂ hy
  exact Quot.inductionOn y₂ (fun x₂ h ↦ hf x₁ x₂ h) hy

theorem PosetReflection.liftToPoset_unique {P : Preorder.{u, t}} {Q : Poset.{u', t'}}
    (f : P.carrier → Q.carrier) (hf : IsMonotonePreorder P Q.toPreorder f)
    (g : (PosetReflection.toPoset P).carrier → Q.carrier)
    (hg : ∀ x : P.carrier, g (PosetReflection.mk x) = f x) :
    g = PosetReflection.liftToPoset f hf :=
  funext fun q ↦ Quot.inductionOn q fun x ↦ hg x

/-! ### Poset reflection of the ind-completion and `⊔_≈` (Sec. 6.2, ll. 2505–2516) -/

/-- Poset reflection `Ind_V(D) / ≈` of the `v`-ind-completion of a `v`-dcpo `D`. -/
def indQuotPoset (D : DCPO.{v, u, t}) : Poset.{max (v + 1) u, max v t} :=
  PosetReflection.toPoset (indPreorder.{v} D.toPoset.toPreorder)

/-- Quotient projection `[-] : Ind_V(D) → Ind_V(D) / ≈`. -/
def indQuotMk {D : DCPO.{v, u, t}} (α : IndFam.{v} D.toPoset.toPreorder) :
    (indQuotPoset D).carrier :=
  PosetReflection.mk α

theorem indQuotMk_surjective (D : DCPO.{v, u, t}) :
    Function.Surjective (indQuotMk (D := D)) :=
  PosetReflection.mk_surjective (indPreorder.{v} D.toPoset.toPreorder)

/-- Induction principle on `(indQuotPoset D).carrier` exposing `IndFam.{v} D.toPoset.toPreorder`. -/
theorem indQuot_ind {D : DCPO.{v, u, t}} {motive : (indQuotPoset D).carrier → Prop}
    (h : ∀ α : IndFam.{v} D.toPoset.toPreorder, motive (indQuotMk α))
    (q : (indQuotPoset D).carrier) : motive q :=
  Quot.inductionOn q h

theorem indQuotPoset_le_mk (D : DCPO.{v, u, t})
    (α β : IndFam.{v} D.toPoset.toPreorder) :
    (indQuotPoset D).Le (indQuotMk α) (indQuotMk β) ↔ Exceeds α β :=
  (PosetReflection.le_mk (indPreorder.{v} D.toPoset.toPreorder) α β).trans
    (indPreorder_le_iff α β)

theorem indQuotMk_eq_iff (D : DCPO.{v, u, t}) (α β : IndFam.{v} D.toPoset.toPreorder) :
    indQuotMk α = indQuotMk β ↔ Exceeds α β ∧ Exceeds β α := by
  refine (PosetReflection.mk_eq_iff (indPreorder.{v} D.toPoset.toPreorder) α β).trans ?_
  rw [indPreorder_le_iff, indPreorder_le_iff]

theorem indQuotPoset_isSet (D : DCPO.{v, u, t}) : IsSet (indQuotPoset D).carrier :=
  posets_are_sets (indQuotPoset D)

/-- The induced directed-supremum map `⊔_≈ : Ind_V(D)/≈ → D`
(`\eqref{supremum-map-quotient-comm}`, Sec. 6.2, ll. 2505–2516). -/
def indSupQuotMap (D : DCPO.{v, u, t}) : (indQuotPoset D).carrier → D.carrier :=
  PosetReflection.liftToPoset (indSupMap D) (indSupMap_monotone D)

@[simp] theorem indSupQuotMap_mk (D : DCPO.{v, u, t})
    (α : IndFam.{v} D.toPoset.toPreorder) :
    indSupQuotMap D (indQuotMk α) = indSupMap D α :=
  rfl

/-- `indSupQuotMap D` is monotone. -/
theorem indSupQuotMap_monotone (D : DCPO.{v, u, t}) :
    IsMonotonePreorder (indQuotPoset D).toPreorder D.toPoset.toPreorder (indSupQuotMap D) :=
  PosetReflection.liftToPoset_monotone
    (P := indPreorder.{v} D.toPoset.toPreorder) (Q := D.toPoset)
    (indSupMap D) (indSupMap_monotone D)

/-- `indSupQuotMap D` is the unique map making `\eqref{supremum-map-quotient-comm}` commute. -/
theorem indSupQuotMap_unique (D : DCPO.{v, u, t})
    (g : (indQuotPoset D).carrier → D.carrier)
    (hg : ∀ α : IndFam.{v} D.toPoset.toPreorder, g (indQuotMk α) = indSupMap D α) :
    g = indSupQuotMap D :=
  PosetReflection.liftToPoset_unique
    (P := indPreorder.{v} D.toPoset.toPreorder) (Q := D.toPoset)
    (indSupMap D) (indSupMap_monotone D) g hg

/-! ### Pseudocontinuity and comparison with continuity (Sec. 6.2, ll. 2480–2504) -/

/-- Definition (Sec. 6.2, ll. 2493–2496): a `v`-dcpo `D` is *pseudocontinuous* if for every
`x : D.carrier` there exists an approximating `Type v`-indexed directed family for `x`. -/
def IsPseudocontinuous (D : DCPO.{v, u, t}) : Prop :=
  ∀ x : D.carrier, ∃ α : IndFam.{v} D.toPoset.toPreorder, Approximates D x α

theorem isPseudocontinuous_iff (D : DCPO.{v, u, t}) :
    IsPseudocontinuous D ↔
      ∀ x : D.carrier, ∃ α : IndFam.{v} D.toPoset.toPreorder, Approximates D x α :=
  Iff.rfl

theorem isPseudocontinuous_isProp (D : DCPO.{v, u, t}) : IsProp (IsPseudocontinuous D) :=
  isProp_of_prop _

/-- Type `A_x` of directed families approximating `x` (Sec. 6.2, ll. 2557–2560). -/
def ApproxSpace (D : DCPO.{v, u, t}) (x : D.carrier) : Type (max (v + 1) u) :=
  Σ α : IndFam.{v} D.toPoset.toPreorder, PLift (Approximates D x α)

/-- Truncated type-theoretic formulation `Π_{x : D} ‖Σ α : Ind_V(D), Approximates D x α‖`
(Sec. 6.2, l. 2488 and Table 1). -/
def IsPseudocontinuousTrunc (D : DCPO.{v, u, t}) : Type (max (v + 1) u) :=
  (x : D.carrier) → PropTrunc (ApproxSpace D x)

theorem isPseudocontinuousTrunc_isProp (D : DCPO.{v, u, t}) :
    IsProp (IsPseudocontinuousTrunc D) :=
  isProp_pi fun _ ↦ PropTrunc.isProp _

theorem isPseudocontinuous_iff_trunc (D : DCPO.{v, u, t}) :
    IsPseudocontinuous D ↔ Nonempty (IsPseudocontinuousTrunc D) := by
  constructor
  · intro hp
    refine ⟨fun x ↦ ?_⟩
    classical
    have hx := hp x
    exact PropTrunc.mk ⟨Classical.choose hx, PLift.up (Classical.choose_spec hx)⟩
  · rintro ⟨ht⟩ x
    exact PropTrunc.rec (fun p ↦ ⟨p.1, p.2.down⟩) (ht x)

/-- Continuity data implies pseudocontinuity (Sec. 6.2, l. 2498). -/
theorem ContinuityData.isPseudocontinuous {D : DCPO.{v, u, t}} (C : ContinuityData D) :
    IsPseudocontinuous D :=
  fun x ↦ ⟨C.approxFam x, C.approximates x⟩

/-- Continuity implies pseudocontinuity (Sec. 6.2, l. 2498), constructively via `PropTrunc.rec`. -/
theorem IsContinuous.isPseudocontinuous {D : DCPO.{v, u, t}} (hD : IsContinuous D) :
    IsPseudocontinuous D := by
  rcases (isContinuous_iff_trunc D).mp hD with ⟨t⟩
  exact PropTrunc.rec (fun C ↦ C.isPseudocontinuous) t

/-- Continuity data yields `IsPseudocontinuousTrunc D` constructively. -/
def ContinuityData.isPseudocontinuousTrunc {D : DCPO.{v, u, t}} (C : ContinuityData D) :
    IsPseudocontinuousTrunc D :=
  fun x ↦ PropTrunc.mk ⟨C.approxFam x, PLift.up (C.approximates x)⟩

/-- `IsContinuousTrunc D` yields `IsPseudocontinuousTrunc D` constructively. -/
def IsContinuousTrunc.isPseudocontinuousTrunc {D : DCPO.{v, u, t}}
    (t : IsContinuousTrunc D) : IsPseudocontinuousTrunc D :=
  fun x ↦ PropTrunc.elim (PropTrunc.isProp _)
    (fun C ↦ PropTrunc.mk ⟨C.approxFam x, PLift.up (C.approximates x)⟩) t

/-- Type-theoretic axiom of choice on `X` for family `Y` (`Π_x ‖Y x‖ → ‖Π_x Y x‖`). -/
def TypeTheoreticChoice (X : Type u) (Y : X → Type u') : Type (max u u') :=
  ((x : X) → PropTrunc (Y x)) → PropTrunc ((x : X) → Y x)

/-- Under type-theoretic choice on `D.carrier`, `IsPseudocontinuousTrunc D` implies
`IsContinuousTrunc D` constructively (Sec. 6.2, ll. 2500–2502). -/
def isContinuousTrunc_of_pseudocontinuousTrunc_of_choice {D : DCPO.{v, u, t}}
    (hc : TypeTheoreticChoice D.carrier (ApproxSpace D))
    (hp : IsPseudocontinuousTrunc D) : IsContinuousTrunc D :=
  hc hp

/-- Under type-theoretic choice on `D.carrier`, `IsPseudocontinuousTrunc D` is inhabited iff `D`
is continuous (Sec. 6.2, ll. 2500–2502), without invoking `Classical.choice`. -/
theorem isPseudocontinuous_iff_isContinuous_of_choice {D : DCPO.{v, u, t}}
    (hc : TypeTheoreticChoice D.carrier (ApproxSpace D)) :
    Nonempty (IsPseudocontinuousTrunc D) ↔ IsContinuous D := by
  constructor
  · rintro ⟨hp⟩
    exact (isContinuous_iff_trunc D).mpr ⟨hc hp⟩
  · intro hD
    rcases (isContinuous_iff_trunc D).mp hD with ⟨t⟩
    exact ⟨IsContinuousTrunc.isPseudocontinuousTrunc t⟩

/-- Classical equivalence `IsPseudocontinuous D ↔ IsContinuous D` via `Classical.choice`. -/
theorem isPseudocontinuous_iff_isContinuous_classical (D : DCPO.{v, u, t}) :
    IsPseudocontinuous D ↔ IsContinuous D := by
  constructor
  · intro hp
    classical
    refine (isContinuous_iff_nonempty D).mpr ⟨fun x ↦ ?_⟩
    exact ⟨Classical.choose (hp x), PLift.up (Classical.choose_spec (hp x))⟩
  · exact IsContinuous.isPseudocontinuous

/-! ### Left adjoint to `⊔_≈` on the poset reflection (Sec. 6.2, ll. 2518–2610) -/

/-- Predicate expressing that `L : D.carrier → (indQuotPoset D).carrier` is a left adjoint to
`indSupQuotMap D : Ind_V(D)/≈ → D`. -/
def IsLeftAdjointToSupQuot (D : DCPO.{v, u, t})
    (L : D.carrier → (indQuotPoset D).carrier) : Prop :=
  IsLeftAdjointPreorder D.toPoset.toPreorder (indQuotPoset D).toPreorder L (indSupQuotMap D)

theorem isLeftAdjointToSupQuot_iff (D : DCPO.{v, u, t})
    (L : D.carrier → (indQuotPoset D).carrier) :
    IsLeftAdjointToSupQuot D L ↔
      IsLeftAdjointPreorder D.toPoset.toPreorder (indQuotPoset D).toPreorder L (indSupQuotMap D) :=
  Iff.rfl

theorem isLeftAdjointToSupQuot_iff_adj (D : DCPO.{v, u, t})
    (L : D.carrier → (indQuotPoset D).carrier) :
    IsLeftAdjointToSupQuot D L ↔
      ∀ (x : D.carrier) (q : (indQuotPoset D).carrier),
        (indQuotPoset D).Le (L x) q ↔ D.Le x (indSupQuotMap D q) :=
  ⟨fun h ↦ h.2.2, isLeftAdjointPreorder_of_iff⟩

/-- Any two left adjoints to `indSupQuotMap D` are equal, because `indQuotPoset D` is a poset
(Sec. 6.2, ll. 2524–2529). -/
theorem isLeftAdjointToSupQuot_unique {D : DCPO.{v, u, t}}
    {L₁ L₂ : D.carrier → (indQuotPoset D).carrier}
    (h₁ : IsLeftAdjointToSupQuot D L₁) (h₂ : IsLeftAdjointToSupQuot D L₂) :
    L₁ = L₂ := by
  funext x
  have hadj₁ := (isLeftAdjointToSupQuot_iff_adj D L₁).mp h₁
  have hadj₂ := (isLeftAdjointToSupQuot_iff_adj D L₂).mp h₂
  have hx₁ : D.Le x (indSupQuotMap D (L₁ x)) :=
    (hadj₁ x (L₁ x)).mp ((indQuotPoset D).le_refl (L₁ x))
  have hx₂ : D.Le x (indSupQuotMap D (L₂ x)) :=
    (hadj₂ x (L₂ x)).mp ((indQuotPoset D).le_refl (L₂ x))
  exact (indQuotPoset D).le_antisymm ((hadj₁ x (L₂ x)).mpr hx₂) ((hadj₂ x (L₁ x)).mpr hx₁)

/-- The type of left adjoints to `indSupQuotMap D` is a proposition (ll. 2524–2529). -/
theorem isLeftAdjointToSupQuot_isProp (D : DCPO.{v, u, t}) :
    IsProp (Σ L : D.carrier → (indQuotPoset D).carrier, PLift (IsLeftAdjointToSupQuot D L)) := by
  rintro ⟨L₁, ⟨h₁⟩⟩ ⟨L₂, ⟨h₂⟩⟩
  obtain rfl : L₁ = L₂ := isLeftAdjointToSupQuot_unique h₁ h₂
  rfl

/-- Passing `ApproxSpace D x → Ind_V(D) / ≈` yields a constant map (ll. 2562–2570). -/
theorem approxSpace_to_indQuotMk_const (D : DCPO.{v, u, t}) (x : D.carrier) :
    IsConstMap (fun p : ApproxSpace D x ↦ indQuotMk p.1) := fun p₁ p₂ ↦
  (indQuotMk_eq_iff D p₁.1 p₂.1).mpr (approximates_mutually_exceeds p₁.2.down p₂.2.down)

/-- Factored map `ψ_x : ‖A_x‖ → Ind_V(D)/≈` constructed via
`\label{constant-map-to-set-factors-through-truncation}` and `posets_are_sets` (ll. 2571–2582). -/
def leftAdjointQuotAtTrunc (D : DCPO.{v, u, t}) (x : D.carrier) :
    PropTrunc (ApproxSpace D x) → (indQuotPoset D).carrier :=
  (constant_map_to_set_factors_through_truncation
    (fun p : ApproxSpace D x ↦ indQuotMk p.1) (approxSpace_to_indQuotMk_const D x)).1

@[simp] theorem leftAdjointQuotAtTrunc_mk (D : DCPO.{v, u, t}) (x : D.carrier)
    (p : ApproxSpace D x) :
    leftAdjointQuotAtTrunc D x (PropTrunc.mk p) = indQuotMk p.1 :=
  rfl

/-- Constructive left adjoint `L : D → Ind_V(D)/≈` from `IsPseudocontinuousTrunc D`
(ll. 2584–2609), using zero `Classical.choice`. -/
def leftAdjointQuot_of_pseudocontinuousTrunc {D : DCPO.{v, u, t}}
    (ht : IsPseudocontinuousTrunc D) :
    Σ L : D.carrier → (indQuotPoset D).carrier, PLift (IsLeftAdjointToSupQuot D L) :=
  let L : D.carrier → (indQuotPoset D).carrier := fun x ↦ leftAdjointQuotAtTrunc D x (ht x)
  ⟨L, PLift.up ((isLeftAdjointToSupQuot_iff_adj D L).mpr fun x q ↦ by
    refine PropTrunc.rec (fun p ↦ ?_) (ht x)
    have hLx : L x = indQuotMk p.1 := by
      have heq : ht x = PropTrunc.mk p := PropTrunc.isProp _ _ _
      change leftAdjointQuotAtTrunc D x (ht x) = indQuotMk p.1
      rw [heq, leftAdjointQuotAtTrunc_mk]
    rw [hLx]
    induction q using indQuot_ind with
    | _ β =>
      calc
        (indQuotPoset D).Le (indQuotMk p.1) (indQuotMk β)
          ↔ Exceeds p.1 β := indQuotPoset_le_mk D p.1 β
        _ ↔ D.Le x (indSupMap D β) := (approximates_iff_isLeftAdjunct D x p.1).mp p.2.down β
        _ ↔ D.Le x (indSupQuotMap D (indQuotMk β)) := by rw [indSupQuotMap_mk])⟩

/-- Truncated equivalence: `IsPseudocontinuousTrunc D` is inhabited iff `⊔_≈` has a left
adjoint. -/
theorem isPseudocontinuousTrunc_iff_hasLeftAdjoint_quotient (D : DCPO.{v, u, t}) :
    Nonempty (IsPseudocontinuousTrunc D) ↔
      Nonempty
        (Σ L : D.carrier → (indQuotPoset D).carrier, PLift (IsLeftAdjointToSupQuot D L)) := by
  constructor
  · rintro ⟨ht⟩
    exact ⟨leftAdjointQuot_of_pseudocontinuousTrunc ht⟩
  · rintro ⟨⟨L, ⟨hL⟩⟩⟩
    refine ⟨fun x ↦ ?_⟩
    have hadj := (isLeftAdjointToSupQuot_iff_adj D L).mp hL
    have hex : ∃ α : IndFam.{v} D.toPoset.toPreorder, indQuotMk α = L x :=
      indQuotMk_surjective D (L x)
    classical
    let α := Classical.choose hex
    have hα_eq : indQuotMk α = L x := Classical.choose_spec hex
    have happrox : Approximates D x α := (approximates_iff_isLeftAdjunct D x α).mpr fun β ↦ by
      rw [← indQuotPoset_le_mk D α β, hα_eq, hadj x (indQuotMk β), indSupQuotMap_mk]
    exact PropTrunc.mk ⟨α, PLift.up happrox⟩

/-- Proposition (Sec. 6.2, ll. 2518–2610): a `v`-dcpo `D` is pseudocontinuous iff
`⊔_≈ : Ind_V(D)/≈ → D` has a necessarily unique left adjoint. -/
theorem isPseudocontinuous_iff_hasLeftAdjoint_quotient (D : DCPO.{v, u, t}) :
    IsPseudocontinuous D ↔
      ∃! L : D.carrier → (indQuotPoset D).carrier, IsLeftAdjointToSupQuot D L := by
  constructor
  · intro hp
    rcases (isPseudocontinuous_iff_trunc D).mp hp with ⟨ht⟩
    rcases leftAdjointQuot_of_pseudocontinuousTrunc ht with ⟨L, ⟨hL⟩⟩
    exact ⟨L, hL, fun _ hL' ↦ isLeftAdjointToSupQuot_unique hL' hL⟩
  · rintro ⟨L, hL, _⟩ x
    have hadj := (isLeftAdjointToSupQuot_iff_adj D L).mp hL
    rcases indQuotMk_surjective D (L x) with ⟨α, hα_eq⟩
    refine ⟨α, (approximates_iff_isLeftAdjunct D x α).mpr fun β ↦ ?_⟩
    rw [← indQuotPoset_le_mk D α β, hα_eq, hadj x (indQuotMk β), indSupQuotMap_mk]

/-! ### Concrete non-vacuity and poset-reflection benchmarks -/

/-- `omegaDCPO.{v}` is pseudocontinuous. -/
theorem omegaDCPO_isPseudocontinuous : IsPseudocontinuous omegaDCPO.{v}.toDCPO :=
  omegaDCPO_isContinuous.isPseudocontinuous

/-- The unique left adjoint to `indSupQuotMap` on `omegaDCPO.{v}` maps each `P` to
`indQuotMk (omegaDCPO_leftAdjoint P)`. -/
theorem omegaDCPO_leftAdjointQuot_unique :
    ∃! L : omegaDCPO.{v}.toDCPO.carrier → (indQuotPoset omegaDCPO.{v}.toDCPO).carrier,
      IsLeftAdjointToSupQuot omegaDCPO.{v}.toDCPO L ∧
        ∀ P : Omega.{v}, L P = indQuotMk (omegaDCPO_leftAdjoint.{v} P) := by
  let L₀ : omegaDCPO.{v}.toDCPO.carrier → (indQuotPoset omegaDCPO.{v}.toDCPO).carrier :=
    fun P ↦ indQuotMk (omegaDCPO_leftAdjoint.{v} P)
  have hL₀ : IsLeftAdjointToSupQuot omegaDCPO.{v}.toDCPO L₀ := by
    refine (isLeftAdjointToSupQuot_iff_adj _ _).mpr fun P q ↦ ?_
    induction q using indQuot_ind with
    | _ β =>
      have happrox : Approximates omegaDCPO.{v}.toDCPO P (omegaDCPO_leftAdjoint.{v} P) :=
        (isLeftAdjointToSup_iff_approximates _ _).mp omegaDCPO_leftAdjoint_isLeftAdjointToSup P
      change (indQuotPoset omegaDCPO.{v}.toDCPO).Le (indQuotMk (omegaDCPO_leftAdjoint.{v} P))
        (indQuotMk β) ↔
        omegaDCPO.{v}.toDCPO.Le P (indSupQuotMap omegaDCPO.{v}.toDCPO (indQuotMk β))
      rw [indQuotPoset_le_mk, indSupQuotMap_mk]
      exact (approximates_iff_isLeftAdjunct _ _ _).mp happrox β
  refine ⟨L₀, ⟨hL₀, fun _ ↦ rfl⟩, fun L' ⟨hL', _⟩ ↦ isLeftAdjointToSupQuot_unique hL' hL₀⟩

/-- Positive contrast to `indPreorder_not_antisymmetric`: in `indQuotPoset omegaDCPO.{0}.toDCPO`,
the mutually exceeding families `IndFam.singleton _ Omega.one` and `omegaDCPO_leftAdjoint Omega.one`
become equal (`indQuotMk α = indQuotMk β`). -/
theorem indQuotPoset_identifies_mutually_exceeding :
    indQuotMk (D := omegaDCPO.{0}.toDCPO) (IndFam.singleton.{0} _ Omega.one.{0}) =
      indQuotMk (D := omegaDCPO.{0}.toDCPO) (omegaDCPO_leftAdjoint.{0} Omega.one.{0}) := by
  refine (indQuotMk_eq_iff _ _ _).mpr ⟨fun _ ↦ ?_, fun i ↦ ?_⟩
  · exact ⟨Sum.inl (Omega.witnessOfHolds Omega.holds_one_intro),
      omegaDCPO.{0}.toDCPO.le_refl _⟩
  · rcases i with _ | _
    · exact ⟨OneU.star, omegaDCPO.{0}.toDCPO.le_refl _⟩
    · exact ⟨OneU.star, (omegaDCPO_le_iff _ _).mpr fun h ↦ False.elim (Omega.holds_zero h)⟩

end
end Papers.arxiv_2407_06956
