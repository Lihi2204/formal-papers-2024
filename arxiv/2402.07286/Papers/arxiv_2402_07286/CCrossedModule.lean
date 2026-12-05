module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tamar Datuashvili, Osman Mucuk, Nazmiye Alemdar, Tunçar Şahan,
"From cssc-crossed modules to categorical groups", arXiv:2402.07286v1,
https://arxiv.org/abs/2402.07286v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_07286.CGroup
public import Papers.arxiv_2402_07286.CategoricalGroup

/-!
# Actions and Crossed Modules in $\mathsf{cGr}$ (`cssc`-Crossed Modules)

This module formalizes Section 2.3 of Datuashvili, Mucuk, Alemdar, and Şahan,
*From cssc-crossed modules to categorical groups* (`arXiv:2402.07286`).

We formalize:
- **Left actions** of a c-group `B` on a c-group `A` (`CGroupAction`, Definition 2.5);
- **Semi-direct product** `B ⋊_c A` (`CSemidirect`, Section 2.3) together with the canonical
  projection `CSemidirect.proj`, kernel projection `CSemidirect.kerProj`, and the c-isomorphism
  $\mathrm{cKer}(p') \mathrel{\tilde{\approx}} A$ (`CSemidirect.kerIncl_isCGroupIso`,
  `CSemidirect.kerIncl_isCGroupIso_of_addGroup`);
- **c-crossed modules** (`CCrossedModule`, Definition 2.7), **c-crossed module morphisms**
  (`CCrossedModuleHom`), and the category `CCrossedModuleCat`;
- **Perfect normal c-subgroups** as c-crossed modules via conjugation (Lemma 2.8);
- **Connected**, **strict**, and **special** c-crossed modules (`IsConnected`, `IsStrict`,
  `IsSpecial`, `IsCSSC`, Definitions 2.9, 2.11, 2.12, 2.13) and **weak special congruences**
  (`WeakSpecialCong`);
- The **categorical-group constructions** of Section 2.3:
  - the c-group structure on objects `CatGroupObj C` ($C_0$) and on arrows `CatGroupArr C` ($C_1$),
  - the split extension $\mathrm{cKer}\, d_0 \to C_1 \to C_0$, the conjugation action of $C_0$ on
    $\mathrm{cKer}\, d_0$ (Proposition 2.6), and the connected c-crossed module
    $(\mathrm{cKer}\, d_0, C_0, d_1|_{\mathrm{cKer}\, d_0})$ (Proposition 2.10).

## Main declarations

- `CGroupAction`: left action of a c-group `B` on a c-group `A` (Definition 2.5).
- `CSemidirect`, `CSemidirect.proj`, `CSemidirect.kerIncl`, `CSemidirect.kerProj`,
  `CSemidirect.kerIncl_isCGroupIso`, `CSemidirect.kerIncl_isCGroupIso_of_addGroup`:
  semi-direct product $B \ltimes A$ and $\mathrm{cKer}(p') \mathrel{\tilde{\approx}} A$.
- `CCrossedModule`, `CCrossedModuleHom`, `CCrossedModuleCat`: c-crossed modules (Definition 2.7).
- `CSubgroup.conjAction`, `CSubgroup.toCCrossedModule`: Lemma 2.8.
- `CCrossedModule.IsConnected` (Definition 2.9), `CCrossedModule.IsStrict` (Definition 2.11),
  `CCrossedModule.WeakSpecialCong` (Definition 2.12), `CCrossedModule.IsSpecial` (Definition 2.13),
  `CCrossedModule.IsCSSC`.
- `CategoricalGroup.CatGroupObj`, `CategoricalGroup.CatGroupArr`,
  `CategoricalGroup.kerDomSubgroup`,
  `CategoricalGroup.kerDomAction` (Proposition 2.6),
  `CategoricalGroup.kerDomCrossedModule` (Proposition 2.10).

## Source correspondence

- `main.tex` Section 2.3 and Section 3:
  - Definition 2.5: `CGroupAction`.
  - Semi-direct product and $\mathrm{cKer}(p') \mathrel{\tilde{\approx}} A$ (Section 2.3):
    `CSemidirect`, `CSemidirect.proj`, `CSemidirect.kerIncl`, `CSemidirect.kerProj`,
    `CSemidirect.kerIncl_isCGroupIso`, `CSemidirect.kerIncl_isCGroupIso_of_addGroup`.
  - Proposition 2.6: `CategoricalGroup.kerDomAction`.
  - Definition 2.7: `CCrossedModule`, `CCrossedModuleHom`, `CCrossedModuleCat`.
  - Lemma 2.8: `CSubgroup.conjAction`, `CSubgroup.toCCrossedModule`.
  - Definition 2.9: `CCrossedModule.IsConnected`.
  - Proposition 2.10: `CategoricalGroup.kerDomCrossedModule`.
  - Definition 2.11: `CCrossedModule.IsStrict`.
  - Definition 2.12: `CCrossedModule.WeakSpecialCong`.
  - Definition 2.13: `CCrossedModule.IsSpecial`, `CCrossedModule.IsCSSC`.
  - Lemma 3.1: `CCrossedModule.bdy_zero_specialCong`.
  - Lemma 3.2: `CCrossedModule.existsUnique_of_specialCong`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2402_07286

/-- A **left action** of a c-group `B` on a c-group `A`:
a map `act : B → A → A` satisfying additivity, associativity, unit, and congruence compatibility
up to `CGroup.rel`. -/
class CGroupAction (B : Type u) (A : Type v) [CGroup B] [CGroup A] where
  /-- Action of `b : B` on `a : A`, written $b \cdot a$. -/
  act : B → A → A
  /-- Additivity in the acted-on argument: $b \cdot (a + a_1) \sim (b \cdot a) + (b \cdot a_1)$. -/
  act_add : ∀ (b : B) (a a₁ : A), CGroup.rel (act b (a + a₁)) (act b a + act b a₁)
  /-- Associativity of the action: $(b + b_1) \cdot a \sim b \cdot (b_1 \cdot a)$. -/
  add_act : ∀ (b b₁ : B) (a : A), CGroup.rel (act (b + b₁) a) (act b (act b₁ a))
  /-- Unit law: $0 \cdot a \sim a$. -/
  zero_act : ∀ a : A, CGroup.rel (act 0 a) a
  /-- Congruence preservation: if $b \sim b_1$ and $a \sim a_1$,
  then $b \cdot a \sim b_1 \cdot a_1$. -/
  act_congr : ∀ {b b₁ : B} {a a₁ : A},
    CGroup.rel b b₁ → CGroup.rel a a₁ → CGroup.rel (act b a) (act b₁ a₁)

namespace CGroupAction

variable {B : Type u} {A : Type v} [CGroup B] [CGroup A] [CGroupAction B A]

/-- Action on zero: $b \cdot 0 \sim 0$. -/
theorem act_zero (b : B) : CGroup.rel (act b (0 : A)) 0 := by
  apply CGroup.rel_of_add_right (c := act b (0 : A))
  have h1 : CGroup.rel (act b (0 : A) + act b (0 : A)) (act b ((0 : A) + (0 : A))) :=
    CGroup.rel_symm (act_add b (0 : A) (0 : A))
  have h2 : CGroup.rel (act b ((0 : A) + (0 : A))) (act b (0 : A)) :=
    act_congr (CGroup.rel_refl b) (CGroup.add_zero_rel (0 : A))
  exact CGroup.rel_trans (CGroup.rel_trans h1 h2)
    (CGroup.rel_symm (CGroup.zero_add_rel (act b (0 : A))))

/-- Action on negation: $b \cdot (-a) \sim -(b \cdot a)$. -/
theorem act_neg (b : B) (a : A) : CGroup.rel (act b (-a)) (-(act b a)) := by
  apply CGroup.rel_of_add_left (c := act b a)
  have h1 : CGroup.rel (act b a + act b (-a)) (act b (a + (-a))) :=
    CGroup.rel_symm (act_add b a (-a))
  have h2 : CGroup.rel (act b (a + (-a))) 0 :=
    CGroup.rel_trans (act_congr (CGroup.rel_refl b) (CGroup.add_neg_rel a)) (act_zero b)
  exact CGroup.rel_trans (CGroup.rel_trans h1 h2) (CGroup.rel_symm (CGroup.add_neg_rel (act b a)))

/-- Cancellation of opposite actions: $b \cdot ((-b) \cdot a) \sim a$. -/
theorem act_neg_act (b : B) (a : A) : CGroup.rel (act b (act (-b) a)) a :=
  CGroup.rel_trans (CGroup.rel_symm (add_act b (-b) a))
    (CGroup.rel_trans (act_congr (CGroup.add_neg_rel b) (CGroup.rel_refl a)) (zero_act a))

/-- Cancellation of opposite actions on the left: $(-b) \cdot (b \cdot a) \sim a$. -/
theorem neg_act_act (b : B) (a : A) : CGroup.rel (act (-b) (act b a)) a :=
  CGroup.rel_trans (CGroup.rel_symm (add_act (-b) b a))
    (CGroup.rel_trans (act_congr (CGroup.neg_add_rel b) (CGroup.rel_refl a)) (zero_act a))

end CGroupAction

/-- **Semi-direct product** $B \ltimes A$ of c-groups `B` and `A` with a left action of `B` on `A`:
underlying carrier `B × A` with $(b', a') + (b, a) = (b' + b, a' + b' \cdot a)$
and the product congruence relation. -/
@[ext]
structure CSemidirect (B : Type u) (A : Type v) [CGroup B] [CGroup A] [CGroupAction B A] where
  /-- First component in `B`. -/
  fst : B
  /-- Second component in `A`. -/
  snd : A

namespace CSemidirect

variable {B : Type u} {A : Type v} [CGroup B] [CGroup A] [CGroupAction B A]

/-- `CGroup` instance on the semi-direct product `CSemidirect B A`. -/
instance instCGroup : CGroup (CSemidirect B A) where
  add x y := ⟨x.fst + y.fst, x.snd + CGroupAction.act x.fst y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, CGroupAction.act (-x.fst) (-x.snd)⟩
  rel x y := CGroup.rel x.fst y.fst ∧ CGroup.rel x.snd y.snd
  rel_equiv := ⟨fun x => ⟨CGroup.rel_refl _, CGroup.rel_refl _⟩,
    fun h => ⟨CGroup.rel_symm h.1, CGroup.rel_symm h.2⟩,
    fun h₁ h₂ => ⟨CGroup.rel_trans h₁.1 h₂.1, CGroup.rel_trans h₁.2 h₂.2⟩⟩
  add_congr := by
    rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ ⟨b₃, a₃⟩ ⟨b₄, a₄⟩ ⟨hb₁, ha₁⟩ ⟨hb₂, ha₂⟩
    exact ⟨CGroup.add_congr hb₁ hb₂,
      CGroup.add_congr ha₁ (CGroupAction.act_congr hb₁ ha₂)⟩
  add_assoc_rel := by
    rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ ⟨b₃, a₃⟩
    refine ⟨CGroup.add_assoc_rel b₁ b₂ b₃, ?_⟩
    have h1 : CGroup.rel (a₁ + CGroupAction.act b₁ (a₂ + CGroupAction.act b₂ a₃))
        (a₁ + (CGroupAction.act b₁ a₂ + CGroupAction.act b₁ (CGroupAction.act b₂ a₃))) :=
      CGroup.add_congr (CGroup.rel_refl a₁) (CGroupAction.act_add b₁ a₂ (CGroupAction.act b₂ a₃))
    have h2 : CGroup.rel
        (a₁ + (CGroupAction.act b₁ a₂ + CGroupAction.act b₁ (CGroupAction.act b₂ a₃)))
        ((a₁ + CGroupAction.act b₁ a₂) + CGroupAction.act b₁ (CGroupAction.act b₂ a₃)) :=
      CGroup.add_assoc_rel a₁ (CGroupAction.act b₁ a₂)
        (CGroupAction.act b₁ (CGroupAction.act b₂ a₃))
    have h3 : CGroup.rel
        ((a₁ + CGroupAction.act b₁ a₂) + CGroupAction.act b₁ (CGroupAction.act b₂ a₃))
        ((a₁ + CGroupAction.act b₁ a₂) + CGroupAction.act (b₁ + b₂) a₃) :=
      CGroup.add_congr (CGroup.rel_refl _) (CGroup.rel_symm (CGroupAction.add_act b₁ b₂ a₃))
    exact CGroup.rel_trans h1 (CGroup.rel_trans h2 h3)
  add_zero_rel := by
    rintro ⟨b, a⟩
    exact ⟨CGroup.add_zero_rel b,
      CGroup.rel_trans (CGroup.add_congr (CGroup.rel_refl a) (CGroupAction.act_zero b))
        (CGroup.add_zero_rel a)⟩
  zero_add_rel := by
    rintro ⟨b, a⟩
    exact ⟨CGroup.zero_add_rel b,
      CGroup.rel_trans (CGroup.add_congr (CGroup.rel_refl 0) (CGroupAction.zero_act a))
        (CGroup.zero_add_rel a)⟩
  add_neg_rel := by
    rintro ⟨b, a⟩
    refine ⟨CGroup.add_neg_rel b, ?_⟩
    have h1 : CGroup.rel (CGroupAction.act b (CGroupAction.act (-b) (-a))) (-a) :=
      CGroupAction.act_neg_act b (-a)
    exact CGroup.rel_trans (CGroup.add_congr (CGroup.rel_refl a) h1) (CGroup.add_neg_rel a)
  neg_add_rel := by
    rintro ⟨b, a⟩
    refine ⟨CGroup.neg_add_rel b, ?_⟩
    have h1 : CGroup.rel (CGroupAction.act (-b) (-a) + CGroupAction.act (-b) a)
        (CGroupAction.act (-b) ((-a) + a)) :=
      CGroup.rel_symm (CGroupAction.act_add (-b) (-a) a)
    exact CGroup.rel_trans h1
      (CGroup.rel_trans (CGroupAction.act_congr (CGroup.rel_refl _) (CGroup.neg_add_rel a))
        (CGroupAction.act_zero (-b)))

@[simp]
theorem add_fst (x y : CSemidirect B A) : (x + y).fst = x.fst + y.fst := rfl

@[simp]
theorem add_snd (x y : CSemidirect B A) :
    (x + y).snd = x.snd + CGroupAction.act x.fst y.snd := rfl

@[simp]
theorem zero_fst : (0 : CSemidirect B A).fst = 0 := rfl

@[simp]
theorem zero_snd : (0 : CSemidirect B A).snd = 0 := rfl

@[simp]
theorem neg_fst (x : CSemidirect B A) : (-x).fst = -x.fst := rfl

@[simp]
theorem neg_snd (x : CSemidirect B A) : (-x).snd = CGroupAction.act (-x.fst) (-x.snd) := rfl

/-- Natural projection $p' : B \ltimes A \to B$. -/
def proj : CGroupHom (CSemidirect B A) B :=
  CGroupHom.ofMapZeroNegSpecial
    (fun x => x.fst)
    (fun h => h.1)
    (fun _ _ => rfl)
    (CGroup.SpecialCong.refl 0)
    (fun _ => CGroup.SpecialCong.refl _)

@[simp]
theorem proj_apply (x : CSemidirect B A) : proj x = x.fst := rfl

/-- When `0 + 0 = 0` in `B`, `0 · a = a` in `A`, and `-0 = 0` in `B` (as in an ordinary group
or strict action), the inclusion $a \mapsto (0, a)$ is a `CGroupHom` $A \to \mathrm{cKer}(p')$. -/
def kerIncl (h0 : (0 : B) + 0 = 0) (hact : ∀ a : A, CGroupAction.act (0 : B) a = a)
    (hneg0 : -(0 : B) = 0) :
    CGroupHom A (proj (B := B) (A := A)).cKerSubgroup :=
  CGroupHom.ofMapZeroNegSpecial
    (fun a => ⟨⟨0, a⟩, CGroup.rel_refl 0⟩)
    (fun h => ⟨CGroup.rel_refl 0, h⟩)
    (fun a₁ a₂ => by
      apply Subtype.ext
      ext
      · change (0 : B) = 0 + 0
        exact h0.symm
      · change a₁ + a₂ = a₁ + CGroupAction.act (0 : B) a₂
        rw [hact])
    (CGroup.SpecialCong.refl _)
    (fun a => by
      have h : (⟨⟨0, -a⟩, CGroup.rel_refl 0⟩ : (proj (B := B) (A := A)).cKerSubgroup) =
          -(⟨⟨0, a⟩, CGroup.rel_refl 0⟩ : (proj (B := B) (A := A)).cKerSubgroup) := by
        apply Subtype.ext
        ext
        · change (0 : B) = -(0 : B)
          exact hneg0.symm
        · change -a = CGroupAction.act (-(0 : B)) (-a)
          rw [hneg0, hact]
      rw [h]
      exact CGroup.SpecialCong.refl _)

@[simp]
theorem kerIncl_apply (h0 : (0 : B) + 0 = 0) (hact : ∀ a : A, CGroupAction.act (0 : B) a = a)
    (hneg0 : -(0 : B) = 0) (a : A) :
    (kerIncl h0 hact hneg0 a : CSemidirect B A) = ⟨0, a⟩ := rfl

/-- When every `b ~ 0` in `B` acts strictly as the identity on `A` and preserves `0` and `-0` up to
special congruence in `A` (in particular whenever `0 ~ b` implies `b · a = a`, such as when `B` is
an ordinary `AddGroup` with `0 · a = a`), the second-coordinate projection
`(b, a) ↦ a` defines a `CGroupHom` $\mathrm{cKer}(p') \to A$. -/
def kerProj (hker_act : ∀ b : B, CGroup.rel b 0 → ∀ a : A, CGroupAction.act b a = a) :
    CGroupHom (proj (B := B) (A := A)).cKerSubgroup A :=
  CGroupHom.ofMapZeroNegSpecial
    (fun x => x.1.snd)
    (fun h => h.2)
    (fun x y => by
      change (x.1.snd + CGroupAction.act x.1.fst y.1.snd) = x.1.snd + y.1.snd
      rw [hker_act x.1.fst x.2 y.1.snd])
    (CGroup.SpecialCong.refl 0)
    (fun x => by
      have hxneg : CGroup.rel (-x.1.fst) 0 :=
        CGroup.rel_trans (CGroup.neg_congr x.2) CGroup.neg_zero_rel
      change CGroup.SpecialCong (CGroupAction.act (-x.1.fst) (-x.1.snd)) (-x.1.snd)
      rw [hker_act (-x.1.fst) hxneg (-x.1.snd)]
      exact CGroup.SpecialCong.refl _)

@[simp]
theorem kerProj_apply (hker_act : ∀ b : B, CGroup.rel b 0 → ∀ a : A, CGroupAction.act b a = a)
    (x : (proj (B := B) (A := A)).cKerSubgroup) :
    kerProj hker_act x = x.1.snd := rfl

/-- Under strict identity and kernel-action laws (`0 + 0 = 0`, `-0 = 0`, and `b ~ 0 → b · a = a`),
`kerIncl` is a **c-isomorphism** $\mathrm{cKer}(p') \mathrel{\tilde{\approx}} A$. -/
theorem kerIncl_isCGroupIso (h0 : (0 : B) + 0 = 0) (hneg0 : -(0 : B) = 0)
    (hker_act : ∀ b : B, CGroup.rel b 0 → ∀ a : A, CGroupAction.act b a = a) :
    (kerIncl h0 (hker_act 0 (CGroup.rel_refl 0)) hneg0).IsCGroupIso := by
  refine ⟨kerProj hker_act, ?_, ?_⟩
  · intro x
    refine ⟨CGroup.rel_symm x.2, CGroup.rel_refl _⟩
  · intro a
    exact CGroup.rel_refl a

end CSemidirect

namespace CSemidirect

/-- When `B` is an `AddGroup` (viewed as `CGroup.ofAddGroup B`, so `rel = Eq`) and `0 · a = a`
strictly on `A`, the kernel inclusion `kerIncl` is a **c-isomorphism**
$\mathrm{cKer}(p') \mathrel{\tilde{\approx}} A$. -/
theorem kerIncl_isCGroupIso_of_addGroup {B : Type u} {A : Type v} [AddGroup B] [CGroup A]
    [instAct : @CGroupAction B A (CGroup.ofAddGroup B) _]
    (hact : ∀ a : A, @CGroupAction.act B A (CGroup.ofAddGroup B) _ instAct (0 : B) a = a) :
    @CGroupHom.IsCGroupIso A _ _ _
      (@kerIncl B A (CGroup.ofAddGroup B) _ instAct (add_zero (0 : B)) hact
        ((zero_add (-(0 : B))).symm.trans (add_neg_cancel (0 : B)))) := by
  let _ : CGroup B := CGroup.ofAddGroup B
  refine @kerIncl_isCGroupIso B A (CGroup.ofAddGroup B) _ instAct
    (add_zero (0 : B)) ((zero_add (-(0 : B))).symm.trans (add_neg_cancel (0 : B))) ?_
  intro b hb a
  change b = 0 at hb
  subst hb
  exact hact a

end CSemidirect

/-- A **c-crossed module** $(G, H, \partial)$: a c-group morphism
$\partial : G \to H$ together with a left action of $H$ on $G$ satisfying
1. Equivariance: $\partial(b \cdot a) = b + (\partial(a) + (-b))$;
2. Peiffer congruence: $\partial(a) \cdot a_1 \sim a + (a_1 + (-a))$. -/
structure CCrossedModule (G : Type u) (H : Type v) [CGroup G] [CGroup H] [CGroupAction H G] where
  /-- Boundary c-group morphism $\partial : G \to H$. -/
  bdy : CGroupHom G H
  /-- Equivariance: $\partial(b \cdot a) = b + (\partial(a) + (-b))$. -/
  bdy_act : ∀ (b : H) (a : G), bdy (CGroupAction.act b a) = b + (bdy a + (-b))
  /-- Peiffer identity up to congruence: $\partial(a) \cdot a_1 \sim a + (a_1 + (-a))$. -/
  peiffer_rel : ∀ a a₁ : G, CGroup.rel (CGroupAction.act (bdy a) a₁) (a + (a₁ + (-a)))

/-- A **c-crossed module morphism**
$\langle f, g \rangle : (G, H, \partial) \to (G', H', \partial')$. -/
@[ext]
structure CCrossedModuleHom {G : Type u} {H : Type v} {G' : Type u} {H' : Type v}
    [CGroup G] [CGroup H] [CGroupAction H G] [CGroup G'] [CGroup H'] [CGroupAction H' G']
    (X : CCrossedModule G H) (Y : CCrossedModule G' H') where
  /-- Component morphism $f : G \to G'$. -/
  fst : CGroupHom G G'
  /-- Component morphism $g : H \to H'$. -/
  snd : CGroupHom H H'
  /-- Boundary compatibility: $g \circ \partial = \partial' \circ f$. -/
  comm : ∀ a : G, snd (X.bdy a) = Y.bdy (fst a)
  /-- Action compatibility: $f(b \cdot a) = g(b) \cdot f(a)$. -/
  map_act : ∀ (b : H) (a : G), fst (CGroupAction.act b a) = CGroupAction.act (snd b) (fst a)

/-- Identity c-crossed module morphism. -/
def CCrossedModuleHom.id {G : Type u} {H : Type v} [CGroup G] [CGroup H] [CGroupAction H G]
    (X : CCrossedModule G H) : CCrossedModuleHom X X where
  fst := CGroupHom.id
  snd := CGroupHom.id
  comm _ := rfl
  map_act _ _ := rfl

/-- Composition of c-crossed module morphisms. -/
def CCrossedModuleHom.comp {G₁ G₂ G₃ : Type u} {H₁ H₂ H₃ : Type v}
    [CGroup G₁] [CGroup H₁] [CGroupAction H₁ G₁]
    [CGroup G₂] [CGroup H₂] [CGroupAction H₂ G₂]
    [CGroup G₃] [CGroup H₃] [CGroupAction H₃ G₃]
    {X : CCrossedModule G₁ H₁} {Y : CCrossedModule G₂ H₂} {Z : CCrossedModule G₃ H₃}
    (ψ : CCrossedModuleHom Y Z) (φ : CCrossedModuleHom X Y) : CCrossedModuleHom X Z where
  fst := ψ.fst.comp φ.fst
  snd := ψ.snd.comp φ.snd
  comm a := by simp only [CGroupHom.comp_apply, φ.comm, ψ.comm]
  map_act b a := by simp only [CGroupHom.comp_apply, φ.map_act, ψ.map_act]

/-- Bundled category of c-crossed modules. -/
structure CCrossedModuleCat : Type (max u v + 1) where
  /-- Domain c-group carrier. -/
  dom : Type u
  /-- Codomain c-group carrier. -/
  cod : Type v
  /-- `CGroup` on domain. -/
  [instDom : CGroup dom]
  /-- `CGroup` on codomain. -/
  [instCod : CGroup cod]
  /-- Action of codomain on domain. -/
  [instAct : CGroupAction cod dom]
  /-- Crossed module structure. -/
  str : CCrossedModule dom cod

attribute [local instance] CCrossedModuleCat.instDom CCrossedModuleCat.instCod
  CCrossedModuleCat.instAct

instance : CategoryTheory.Category CCrossedModuleCat.{u, v} where
  Hom X Y := CCrossedModuleHom X.str Y.str
  id X := CCrossedModuleHom.id X.str
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace CCrossedModule

section Predicates

variable {G : Type u} {H : Type v} [CGroup G] [CGroup H] [CGroupAction H G]

/-- A c-crossed module $(G, H, \partial)$ is **connected** if `G` is a connected c-group. -/
class IsConnected (X : CCrossedModule G H) : Prop where
  /-- The domain c-group `G` is connected. -/
  connected : CGroup.IsConnected G

/-- Unfolding lemma for `CCrossedModule.IsConnected`. -/
@[simp]
theorem isConnected_iff (X : CCrossedModule G H) :
    X.IsConnected ↔ CGroup.IsConnected G :=
  ⟨fun h => h.connected, fun h => ⟨h⟩⟩

/-- A c-crossed module $(G, H, \partial)$ is **strict** if the Peiffer identity holds on the
nose: $\partial(a) \cdot a_1 = a + (a_1 + (-a))$. -/
class IsStrict (X : CCrossedModule G H) : Prop where
  /-- Strict Peiffer identity: $\partial(a) \cdot a_1 = a + (a_1 + (-a))$. -/
  peiffer_eq : ∀ a a₁ : G, CGroupAction.act (X.bdy a) a₁ = a + (a₁ + (-a))

/-- Unfolding lemma for `CCrossedModule.IsStrict`. -/
@[simp]
theorem isStrict_iff (X : CCrossedModule G H) :
    X.IsStrict ↔ ∀ a a₁ : G, CGroupAction.act (X.bdy a) a₁ = a + (a₁ + (-a)) :=
  ⟨fun h => h.peiffer_eq, fun h => ⟨h⟩⟩

/-- A **weak special congruence** $g \sim g'$ in a c-crossed module $(G, H, \partial)$:
$g \sim_G g'$ and $\partial(g) \approx \partial(g')$ is a special congruence in $H$. -/
def WeakSpecialCong (X : CCrossedModule G H) (g g' : G) : Prop :=
  CGroup.rel g g' ∧ CGroup.SpecialCong (X.bdy g) (X.bdy g')

/-- Definitional unfolding of `WeakSpecialCong`. -/
theorem weakSpecialCong_def (X : CCrossedModule G H) (g g' : G) :
    X.WeakSpecialCong g g' ↔ CGroup.rel g g' ∧ CGroup.SpecialCong (X.bdy g) (X.bdy g') :=
  Iff.rfl

/-- Every special congruence in $G$ is a weak special congruence. -/
theorem weakSpecialCong_of_specialCong (X : CCrossedModule G H) {g g' : G}
    (h : CGroup.SpecialCong g g') : X.WeakSpecialCong g g' :=
  ⟨h.to_rel, X.bdy.map_specialCong h⟩

/-- `WeakSpecialCong` is an equivalence relation. -/
theorem weakSpecialCong_equivalence (X : CCrossedModule G H) :
    Equivalence X.WeakSpecialCong where
  refl g := ⟨CGroup.rel_refl g, CGroup.SpecialCong.refl _⟩
  symm h := ⟨CGroup.rel_symm h.1, CGroup.SpecialCong.symm h.2⟩
  trans h₁ h₂ := ⟨CGroup.rel_trans h₁.1 h₂.1, CGroup.SpecialCong.trans h₁.2 h₂.2⟩

/-- `WeakSpecialCong` is preserved under addition. -/
theorem weakSpecialCong_add (X : CCrossedModule G H) {a₁ a₂ b₁ b₂ : G}
    (ha : X.WeakSpecialCong a₁ a₂) (hb : X.WeakSpecialCong b₁ b₂) :
    X.WeakSpecialCong (a₁ + b₁) (a₂ + b₂) :=
  ⟨CGroup.add_congr ha.1 hb.1, by
    rw [X.bdy.map_add, X.bdy.map_add]
    exact CGroup.SpecialCong.add ha.2 hb.2⟩

/-- `WeakSpecialCong` is preserved under negation. -/
theorem weakSpecialCong_neg (X : CCrossedModule G H) {a b : G}
    (h : X.WeakSpecialCong a b) : X.WeakSpecialCong (-a) (-b) :=
  ⟨CGroup.neg_congr h.1,
    CGroup.SpecialCong.trans (X.bdy.map_neg_specialCong a)
      (CGroup.SpecialCong.trans (CGroup.SpecialCong.neg h.2)
        (CGroup.SpecialCong.symm (X.bdy.map_neg_specialCong b)))⟩

/-- `WeakSpecialCong` is preserved under the $H$-action in both arguments (when $b \approx b'$
specially and $a \sim a'$ weakly specially). -/
theorem weakSpecialCong_act (X : CCrossedModule G H) {b b' : H} {a a' : G}
    (hb : CGroup.SpecialCong b b') (ha : X.WeakSpecialCong a a') :
    X.WeakSpecialCong (CGroupAction.act b a) (CGroupAction.act b' a') := by
  refine ⟨CGroupAction.act_congr hb.to_rel ha.1, ?_⟩
  rw [X.bdy_act, X.bdy_act]
  exact CGroup.SpecialCong.add hb (CGroup.SpecialCong.add ha.2 (CGroup.SpecialCong.neg hb))

/-- Action laws hold up to `WeakSpecialCong`:
$b \cdot (a + a_1) \sim_{\mathrm{ws}} (b \cdot a) + (b \cdot a_1)$. -/
theorem weakSpecialCong_act_add (X : CCrossedModule G H) (b : H) (a a₁ : G) :
    X.WeakSpecialCong (CGroupAction.act b (a + a₁))
      (CGroupAction.act b a + CGroupAction.act b a₁) := by
  refine ⟨CGroupAction.act_add b a a₁, ?_⟩
  rw [X.bdy_act, X.bdy.map_add, X.bdy.map_add, X.bdy_act, X.bdy_act]
  have hstep1 : CGroup.SpecialCong (X.bdy a + X.bdy a₁)
      (X.bdy a + (((-b) + b) + X.bdy a₁)) := by
    apply CGroup.SpecialCong.add (CGroup.SpecialCong.refl _)
    exact CGroup.SpecialCong.symm
      (CGroup.SpecialCong.trans
        (CGroup.SpecialCong.add (CGroup.SpecialCong.neg_add b) (CGroup.SpecialCong.refl _))
        (CGroup.SpecialCong.zero_add _))
  have hstep2 : CGroup.SpecialCong (X.bdy a + (((-b) + b) + X.bdy a₁))
      ((X.bdy a + (-b)) + (b + X.bdy a₁)) :=
    CGroup.SpecialCong.trans
      (CGroup.SpecialCong.add (CGroup.SpecialCong.refl _)
        (CGroup.SpecialCong.symm (CGroup.SpecialCong.assoc (-b) b (X.bdy a₁))))
      (CGroup.SpecialCong.assoc (X.bdy a) (-b) (b + X.bdy a₁))
  have hstep3 : CGroup.SpecialCong (((X.bdy a + (-b)) + (b + X.bdy a₁)) + (-b))
      ((X.bdy a + (-b)) + (b + (X.bdy a₁ + (-b)))) :=
    CGroup.SpecialCong.trans
      (CGroup.SpecialCong.symm (CGroup.SpecialCong.assoc (X.bdy a + (-b)) (b + X.bdy a₁) (-b)))
      (CGroup.SpecialCong.add (CGroup.SpecialCong.refl _)
        (CGroup.SpecialCong.symm (CGroup.SpecialCong.assoc b (X.bdy a₁) (-b))))
  have hmid : CGroup.SpecialCong ((X.bdy a + X.bdy a₁) + (-b))
      ((X.bdy a + (-b)) + (b + (X.bdy a₁ + (-b)))) :=
    CGroup.SpecialCong.trans
      (CGroup.SpecialCong.add (CGroup.SpecialCong.trans hstep1 hstep2) (CGroup.SpecialCong.refl _))
      hstep3
  exact CGroup.SpecialCong.trans (CGroup.SpecialCong.add (CGroup.SpecialCong.refl b) hmid)
    (CGroup.SpecialCong.assoc b (X.bdy a + (-b)) (b + (X.bdy a₁ + (-b))))

/-- Associativity of the $H$-action holds up to `WeakSpecialCong`:
$(b + b_1) \cdot a \sim_{\mathrm{ws}} b \cdot (b_1 \cdot a)$. -/
theorem weakSpecialCong_add_act (X : CCrossedModule G H) (b b₁ : H) (a : G) :
    X.WeakSpecialCong (CGroupAction.act (b + b₁) a)
      (CGroupAction.act b (CGroupAction.act b₁ a)) := by
  refine ⟨CGroupAction.add_act b b₁ a, ?_⟩
  rw [X.bdy_act, X.bdy_act, X.bdy_act]
  have h1 : CGroup.SpecialCong (X.bdy a + (-(b + b₁))) (X.bdy a + ((-b₁) + (-b))) :=
    CGroup.SpecialCong.add (CGroup.SpecialCong.refl _) (CGroup.SpecialCong.neg_add_rev b b₁)
  have h2 : CGroup.SpecialCong (X.bdy a + ((-b₁) + (-b))) ((X.bdy a + (-b₁)) + (-b)) :=
    CGroup.SpecialCong.assoc (X.bdy a) (-b₁) (-b)
  have h3 : CGroup.SpecialCong ((b + b₁) + ((X.bdy a + (-b₁)) + (-b)))
      (b + (b₁ + ((X.bdy a + (-b₁)) + (-b)))) :=
    CGroup.SpecialCong.symm (CGroup.SpecialCong.assoc b b₁ ((X.bdy a + (-b₁)) + (-b)))
  have h4 : CGroup.SpecialCong (b₁ + ((X.bdy a + (-b₁)) + (-b)))
      ((b₁ + (X.bdy a + (-b₁))) + (-b)) :=
    CGroup.SpecialCong.assoc b₁ (X.bdy a + (-b₁)) (-b)
  exact CGroup.SpecialCong.trans
    (CGroup.SpecialCong.add (CGroup.SpecialCong.refl _) (CGroup.SpecialCong.trans h1 h2))
    (CGroup.SpecialCong.trans h3 (CGroup.SpecialCong.add (CGroup.SpecialCong.refl b) h4))

/-- Unit law of the $H$-action holds up to `WeakSpecialCong`: $0 \cdot a \sim_{\mathrm{ws}} a$. -/
theorem weakSpecialCong_zero_act (X : CCrossedModule G H) (a : G) :
    X.WeakSpecialCong (CGroupAction.act (0 : H) a) a := by
  refine ⟨CGroupAction.zero_act a, ?_⟩
  rw [X.bdy_act]
  have h1 : CGroup.SpecialCong (X.bdy a + (-(0 : H))) (X.bdy a) :=
    CGroup.SpecialCong.trans
      (CGroup.SpecialCong.add (CGroup.SpecialCong.refl _) CGroup.SpecialCong.neg_zero)
      (CGroup.SpecialCong.add_zero _)
  exact CGroup.SpecialCong.trans (CGroup.SpecialCong.zero_add _) h1

/-- In any c-crossed module $(G, H, \partial)$, $\partial(0) \approx 0$ is a special congruence
in $H$. -/
theorem bdy_zero_specialCong (X : CCrossedModule G H) :
    CGroup.SpecialCong (X.bdy 0) 0 :=
  X.bdy.map_zero_specialCong

/-- Action on zero holds up to `WeakSpecialCong`: $b \cdot 0 \sim_{\mathrm{ws}} 0$. -/
theorem weakSpecialCong_act_zero (X : CCrossedModule G H) (b : H) :
    X.WeakSpecialCong (CGroupAction.act b 0) 0 := by
  refine ⟨CGroupAction.act_zero b, ?_⟩
  rw [X.bdy_act]
  have h1 : CGroup.SpecialCong (b + (X.bdy 0 + (-b))) (b + (-b)) :=
    CGroup.SpecialCong.add (CGroup.SpecialCong.refl b)
      (CGroup.SpecialCong.trans
        (CGroup.SpecialCong.add X.bdy_zero_specialCong (CGroup.SpecialCong.refl (-b)))
        (CGroup.SpecialCong.zero_add (-b)))
  exact CGroup.SpecialCong.trans h1
    (CGroup.SpecialCong.trans (CGroup.SpecialCong.add_neg b)
      (CGroup.SpecialCong.symm X.bdy_zero_specialCong))

/-- Opposite action cancellation up to `WeakSpecialCong`:
$b \cdot ((-b) \cdot a) \sim_{\mathrm{ws}} a$. -/
theorem weakSpecialCong_act_neg_act (X : CCrossedModule G H) (b : H) (a : G) :
    X.WeakSpecialCong (CGroupAction.act b (CGroupAction.act (-b) a)) a :=
  X.weakSpecialCong_equivalence.trans
    (X.weakSpecialCong_equivalence.symm (X.weakSpecialCong_add_act b (-b) a))
    (X.weakSpecialCong_equivalence.trans
      (X.weakSpecialCong_act (CGroup.SpecialCong.add_neg b)
        (X.weakSpecialCong_equivalence.refl a))
      (X.weakSpecialCong_zero_act a))

/-- A c-crossed module $(G, H, \partial)$ is **special**:
1. For any congruence $\partial(c) \sim r$, there exists $c' \sim c$ with $\partial(c') = r$.
2. If $\partial(c) \approx r$ is a special congruence, then $c'$ is unique among elements weakly
   specially congruent to $c$ with $\partial(c') = r$. -/
class IsSpecial (X : CCrossedModule G H) : Prop where
  /-- Lifting congruences along $\partial$. -/
  lift_rel : ∀ (c : G) (r : H), CGroup.rel (X.bdy c) r → ∃ c' : G, CGroup.rel c' c ∧ X.bdy c' = r
  /-- Uniqueness of special lifts: if $c_1, c_2$ are weakly specially congruent to $c$ and have
  the same image under $\partial$, then $c_1 = c_2$. -/
  unique_special : ∀ {c c₁ c₂ : G},
    X.WeakSpecialCong c₁ c → X.WeakSpecialCong c₂ c → X.bdy c₁ = X.bdy c₂ → c₁ = c₂

/-- Unfolding lemma for `CCrossedModule.IsSpecial`. -/
@[simp]
theorem isSpecial_iff (X : CCrossedModule G H) :
    X.IsSpecial ↔
      (∀ (c : G) (r : H), CGroup.rel (X.bdy c) r → ∃ c' : G, CGroup.rel c' c ∧ X.bdy c' = r) ∧
      (∀ {c c₁ c₂ : G},
        X.WeakSpecialCong c₁ c → X.WeakSpecialCong c₂ c → X.bdy c₁ = X.bdy c₂ → c₁ = c₂) :=
  ⟨fun h => ⟨h.lift_rel, fun h₁ h₂ hb => h.unique_special h₁ h₂ hb⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun h₁ h₂ hb => h2 h₁ h₂ hb⟩⟩

/-- Equivalently, in a special c-crossed module, any two weakly specially congruent elements with
the same boundary are equal. -/
theorem eq_of_weakSpecialCong_of_bdy_eq (X : CCrossedModule G H) [X.IsSpecial] {c₁ c₂ : G}
    (h : X.WeakSpecialCong c₁ c₂) (hbdy : X.bdy c₁ = X.bdy c₂) : c₁ = c₂ :=
  IsSpecial.unique_special (X := X) h (X.weakSpecialCong_equivalence.refl c₂) hbdy

/-- A **cssc-crossed module** is a connected, strict, and special c-crossed module. -/
class IsCSSC (X : CCrossedModule G H) : Prop extends
    X.IsConnected, X.IsStrict, X.IsSpecial

/-- Unfolding lemma for `CCrossedModule.IsCSSC`. -/
@[simp]
theorem isCSSC_iff (X : CCrossedModule G H) :
    X.IsCSSC ↔ X.IsConnected ∧ X.IsStrict ∧ X.IsSpecial :=
  ⟨fun h => ⟨h.toIsConnected, h.toIsStrict, h.toIsSpecial⟩,
   fun ⟨hconn, hstrict, hspec⟩ => IsCSSC.mk (toIsConnected := hconn) (toIsStrict := hstrict)
     (toIsSpecial := hspec)⟩

/-- Let $\partial : M \to N$ be a cssc-crossed module and $r \approx r'$ a special congruence
in $N$. Then there exists a unique $c \in M$ that is weakly specially congruent to $0$ and
satisfies $\partial(c) = r' + (-r)$. -/
theorem existsUnique_of_specialCong (X : CCrossedModule G H) [X.IsCSSC] {r r' : H}
    (h : CGroup.SpecialCong r r') :
    ∃! c : G, X.WeakSpecialCong c 0 ∧ X.bdy c = r' + (-r) := by
  have h0 : CGroup.SpecialCong (X.bdy 0) (r' + (-r)) :=
    CGroup.SpecialCong.trans X.bdy_zero_specialCong
      (CGroup.SpecialCong.symm (CGroup.SpecialCong.sub_eq_zero_of_specialCong h))
  obtain ⟨c, hc_rel, hc_bdy⟩ := IsSpecial.lift_rel (X := X) 0 (r' + (-r)) h0.to_rel
  have hc_ws : X.WeakSpecialCong c 0 :=
    ⟨hc_rel, by rw [hc_bdy]; exact CGroup.SpecialCong.symm h0⟩
  refine ⟨c, ⟨hc_ws, hc_bdy⟩, ?_⟩
  rintro c' ⟨hc'_ws, hc'_bdy⟩
  exact IsSpecial.unique_special (X := X) hc'_ws hc_ws (hc'_bdy.trans hc_bdy.symm)

/-- In a connected c-crossed module, `WeakSpecialCong g g'` is equivalent simply to
`CGroup.SpecialCong (X.bdy g) (X.bdy g')`. -/
theorem weakSpecialCong_iff_of_isConnected (X : CCrossedModule G H) [X.IsConnected] (g g' : G) :
    X.WeakSpecialCong g g' ↔ CGroup.SpecialCong (X.bdy g) (X.bdy g') :=
  ⟨fun h => h.2, fun h => ⟨(IsConnected.connected (X := X)).rel_all g g', h⟩⟩

end Predicates

end CCrossedModule

namespace CSubgroup

variable {G : Type u} [CGroup G]

/-- If $H$ is a perfect normal c-subgroup of a c-group $G$, conjugation
$g \cdot h = g + (h + (-g))$ defines a left action of $G$ on $H$ in $\mathsf{cGr}$. -/
@[instance_reducible]
def conjAction (H : CSubgroup G) [H.IsNormal] [H.IsPerfect] : CGroupAction G H where
  act g h := ⟨g + (h.1 + (-g)), H.conj_mem g h.2⟩
  act_add := by
    intro g h₁ h₂
    change CGroup.rel (g + ((h₁.1 + h₂.1) + (-g)))
      ((g + (h₁.1 + (-g))) + (g + (h₂.1 + (-g))))
    have hstep1 : CGroup.rel (h₁.1 + h₂.1) (h₁.1 + (((-g) + g) + h₂.1)) := by
      apply CGroup.add_congr (CGroup.rel_refl _)
      exact CGroup.rel_symm
        (CGroup.rel_trans (CGroup.add_congr (CGroup.neg_add_rel g) (CGroup.rel_refl _))
          (CGroup.zero_add_rel h₂.1))
    have hstep2 : CGroup.rel (h₁.1 + (((-g) + g) + h₂.1))
        ((h₁.1 + (-g)) + (g + h₂.1)) := by
      refine CGroup.rel_trans
        (CGroup.add_congr (CGroup.rel_refl _) (CGroup.rel_symm (CGroup.add_assoc_rel (-g) g h₂.1)))
        ?_
      exact CGroup.add_assoc_rel h₁.1 (-g) (g + h₂.1)
    have hstep3 : CGroup.rel (((h₁.1 + (-g)) + (g + h₂.1)) + (-g))
        ((h₁.1 + (-g)) + (g + (h₂.1 + (-g)))) := by
      refine CGroup.rel_trans
        (CGroup.rel_symm (CGroup.add_assoc_rel (h₁.1 + (-g)) (g + h₂.1) (-g))) ?_
      exact CGroup.add_congr (CGroup.rel_refl _)
        (CGroup.rel_symm (CGroup.add_assoc_rel g h₂.1 (-g)))
    have hmid : CGroup.rel ((h₁.1 + h₂.1) + (-g))
        ((h₁.1 + (-g)) + (g + (h₂.1 + (-g)))) :=
      CGroup.rel_trans (CGroup.add_congr (CGroup.rel_trans hstep1 hstep2) (CGroup.rel_refl _))
        hstep3
    exact CGroup.rel_trans (CGroup.add_congr (CGroup.rel_refl g) hmid)
      (CGroup.add_assoc_rel g (h₁.1 + (-g)) (g + (h₂.1 + (-g))))
  add_act := by
    intro g₁ g₂ h
    change CGroup.rel ((g₁ + g₂) + (h.1 + (-(g₁ + g₂))))
      (g₁ + ((g₂ + (h.1 + (-g₂))) + (-g₁)))
    have h1 : CGroup.rel (h.1 + (-(g₁ + g₂))) (h.1 + ((-g₂) + (-g₁))) :=
      CGroup.add_congr (CGroup.rel_refl _) (CGroup.neg_add_rev_rel g₁ g₂)
    have h2 : CGroup.rel (h.1 + ((-g₂) + (-g₁))) ((h.1 + (-g₂)) + (-g₁)) :=
      CGroup.add_assoc_rel h.1 (-g₂) (-g₁)
    have h3 : CGroup.rel ((g₁ + g₂) + ((h.1 + (-g₂)) + (-g₁)))
        (g₁ + (g₂ + ((h.1 + (-g₂)) + (-g₁)))) :=
      CGroup.rel_symm (CGroup.add_assoc_rel g₁ g₂ ((h.1 + (-g₂)) + (-g₁)))
    have h4 : CGroup.rel (g₂ + ((h.1 + (-g₂)) + (-g₁))) ((g₂ + (h.1 + (-g₂))) + (-g₁)) :=
      CGroup.add_assoc_rel g₂ (h.1 + (-g₂)) (-g₁)
    exact CGroup.rel_trans (CGroup.add_congr (CGroup.rel_refl _) (CGroup.rel_trans h1 h2))
      (CGroup.rel_trans h3 (CGroup.add_congr (CGroup.rel_refl g₁) h4))
  zero_act := by
    intro h
    change CGroup.rel (0 + (h.1 + (-(0 : G)))) h.1
    have h1 : CGroup.rel (h.1 + (-(0 : G))) h.1 :=
      CGroup.rel_trans (CGroup.add_congr (CGroup.rel_refl _) CGroup.neg_zero_rel)
        (CGroup.add_zero_rel h.1)
    exact CGroup.rel_trans (CGroup.zero_add_rel _) h1
  act_congr := by
    intro g₁ g₂ h₁ h₂ hg hh
    exact CGroup.add_congr hg (CGroup.add_congr hh (CGroup.neg_congr hg))

/-- The inclusion morphism `H.subtype : H → G` of a perfect normal c-subgroup
defines a strict c-crossed module. -/
def toCCrossedModule (H : CSubgroup G) [H.IsNormal] [H.IsPerfect] :
    @CCrossedModule H G _ _ (H.conjAction) :=
  @CCrossedModule.mk H G _ _ H.conjAction H.subtype (fun _ _ => rfl) (fun _ _ => CGroup.rel_refl _)

end CSubgroup

namespace CategoricalGroup

open CategoryTheory MonoidalCategory

section CatGroupToCrossedModule

variable (C : Type u) [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C]

/-- Wrapper type for the c-group of objects $C_0$ of a categorical group `C`,
where addition is $\otimes$, zero is $\mathbb{1}_C$, negation is `invObj`, and the congruence
relation is existence of an isomorphism `Nonempty (x ≅ y)`. -/
@[ext]
structure CatGroupObj where
  /-- Underlying object of `C`. -/
  obj : C

/-- `CGroup` structure on the objects $C_0$ of a categorical group `C`. -/
instance instCGroupCatGroupObj : CGroup (CatGroupObj C) where
  add x y := ⟨x.obj ⊗ y.obj⟩
  zero := ⟨𝟙_ C⟩
  neg x := ⟨invObj x.obj⟩
  rel x y := Nonempty (x.obj ≅ y.obj)
  rel_equiv := ⟨fun x => ⟨Iso.refl x.obj⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁ ≪≫ e₂⟩⟩
  add_congr := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁ ⊗ᵢ e₂⟩
  add_assoc_rel x y z := ⟨(α_ x.obj y.obj z.obj).symm⟩
  add_zero_rel x := ⟨ρ_ x.obj⟩
  zero_add_rel x := ⟨λ_ x.obj⟩
  add_neg_rel x := ⟨rightInvIso x.obj⟩
  neg_add_rel x := ⟨leftInvIso x.obj⟩

/-- Wrapper type for the c-group of arrows $C_1$ of a categorical group `C`,
where addition is tensor product of morphisms, zero is $\mathrm{id}_{\mathbb{1}}$, negation is
`invHom`, and congruence is `IsMorphIso`. -/
@[ext]
structure CatGroupArr where
  /-- Underlying bundled arrow in $C_1$. -/
  arr : ArrowObj C

/-- `CGroup` structure on the arrows $C_1$ of a categorical group `C`. -/
instance instCGroupCatGroupArr : CGroup (CatGroupArr C) where
  add f g := ⟨⟨f.arr.dom ⊗ g.arr.dom, f.arr.cod ⊗ g.arr.cod, f.arr.hom ⊗ₘ g.arr.hom⟩⟩
  zero := ⟨⟨𝟙_ C, 𝟙_ C, 𝟙 (𝟙_ C)⟩⟩
  neg f := ⟨⟨invObj f.arr.dom, invObj f.arr.cod, invHom f.arr.hom⟩⟩
  rel f g := IsMorphIso f.arr.hom g.arr.hom
  rel_equiv := by
    refine ⟨fun f => ⟨Iso.refl _, Iso.refl _, by simp⟩, ?_, ?_⟩
    · rintro f g ⟨θ₀, θ₁, h⟩
      refine ⟨θ₀.symm, θ₁.symm, ?_⟩
      calc
        g.arr.hom ≫ θ₁.inv = (θ₀.inv ≫ θ₀.hom) ≫ g.arr.hom ≫ θ₁.inv := by
          rw [Iso.inv_hom_id, Category.id_comp]
        _ = θ₀.inv ≫ (θ₀.hom ≫ g.arr.hom) ≫ θ₁.inv := by
          simp only [Category.assoc]
        _ = θ₀.inv ≫ (f.arr.hom ≫ θ₁.hom) ≫ θ₁.inv := by rw [← h]
        _ = θ₀.inv ≫ f.arr.hom := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rintro f g k ⟨θ₀, θ₁, h₁⟩ ⟨η₀, η₁, h₂⟩
      refine ⟨θ₀ ≪≫ η₀, θ₁ ≪≫ η₁, ?_⟩
      change f.arr.hom ≫ (θ₁.hom ≫ η₁.hom) = (θ₀.hom ≫ η₀.hom) ≫ k.arr.hom
      rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]
  add_congr := by
    rintro f₁ f₂ g₁ g₂ ⟨θ₀, θ₁, hf⟩ ⟨η₀, η₁, hg⟩
    refine ⟨θ₀ ⊗ᵢ η₀, θ₁ ⊗ᵢ η₁, ?_⟩
    change (f₁.arr.hom ⊗ₘ g₁.arr.hom) ≫ (θ₁.hom ⊗ₘ η₁.hom) =
      (θ₀.hom ⊗ₘ η₀.hom) ≫ (f₂.arr.hom ⊗ₘ g₂.arr.hom)
    rw [tensorHom_comp_tensorHom, hf, hg, ← tensorHom_comp_tensorHom]
  add_assoc_rel f g k :=
    ⟨(α_ f.arr.dom g.arr.dom k.arr.dom).symm, (α_ f.arr.cod g.arr.cod k.arr.cod).symm, by
      change (f.arr.hom ⊗ₘ (g.arr.hom ⊗ₘ k.arr.hom)) ≫ (α_ f.arr.cod g.arr.cod k.arr.cod).inv =
        (α_ f.arr.dom g.arr.dom k.arr.dom).inv ≫ ((f.arr.hom ⊗ₘ g.arr.hom) ⊗ₘ k.arr.hom)
      exact associator_inv_naturality f.arr.hom g.arr.hom k.arr.hom⟩
  add_zero_rel f :=
    ⟨ρ_ f.arr.dom, ρ_ f.arr.cod, by
      change (f.arr.hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ f.arr.cod).hom = (ρ_ f.arr.dom).hom ≫ f.arr.hom
      rw [tensorHom_id, rightUnitor_naturality]⟩
  zero_add_rel f :=
    ⟨λ_ f.arr.dom, λ_ f.arr.cod, by
      change (𝟙 (𝟙_ C) ⊗ₘ f.arr.hom) ≫ (λ_ f.arr.cod).hom = (λ_ f.arr.dom).hom ≫ f.arr.hom
      rw [id_tensorHom, leftUnitor_naturality]⟩
  add_neg_rel f :=
    ⟨rightInvIso f.arr.dom, rightInvIso f.arr.cod, by
      change (f.arr.hom ⊗ₘ invHom f.arr.hom) ≫ (rightInvIso f.arr.cod).hom =
        (rightInvIso f.arr.dom).hom ≫ 𝟙 (𝟙_ C)
      rw [Category.comp_id, rightInv_hom_naturality]⟩
  neg_add_rel f :=
    ⟨leftInvIso f.arr.dom, leftInvIso f.arr.cod, by
      change (invHom f.arr.hom ⊗ₘ f.arr.hom) ≫ (leftInvIso f.arr.cod).hom =
        (leftInvIso f.arr.dom).hom ≫ 𝟙 (𝟙_ C)
      rw [Category.comp_id, leftInv_hom_naturality]⟩

/-- Domain projection $d_0 : C_1 \to C_0$ as a `CGroupHom`. -/
def domHom : CGroupHom (CatGroupArr C) (CatGroupObj C) :=
  CGroupHom.ofMapZeroNegSpecial
    (fun f => ⟨f.arr.dom⟩)
    (fun ⟨θ₀, _, _⟩ => ⟨θ₀⟩)
    (fun _ _ => rfl)
    (CGroup.SpecialCong.refl _)
    (fun _ => CGroup.SpecialCong.refl _)

/-- Codomain projection $d_1 : C_1 \to C_0$ as a `CGroupHom`. -/
def codHom : CGroupHom (CatGroupArr C) (CatGroupObj C) :=
  CGroupHom.ofMapZeroNegSpecial
    (fun f => ⟨f.arr.cod⟩)
    (fun ⟨_, θ₁, _⟩ => ⟨θ₁⟩)
    (fun _ _ => rfl)
    (CGroup.SpecialCong.refl _)
    (fun _ => CGroup.SpecialCong.refl _)

/-- Identity section $i : C_0 \to C_1$ sending $x \mapsto \mathrm{id}_x$ as a `CGroupHom`. -/
def idHom : CGroupHom (CatGroupObj C) (CatGroupArr C) :=
  CGroupHom.ofMapZeroNegSpecial
    (fun x => ⟨⟨x.obj, x.obj, 𝟙 x.obj⟩⟩)
    (fun ⟨e⟩ => ⟨e, e, by simp⟩)
    (fun x y => by
      change CatGroupArr.mk ⟨x.obj ⊗ y.obj, x.obj ⊗ y.obj, 𝟙 (x.obj ⊗ y.obj)⟩ =
        CatGroupArr.mk ⟨x.obj ⊗ y.obj, x.obj ⊗ y.obj, 𝟙 x.obj ⊗ₘ 𝟙 y.obj⟩
      rw [tensorHom_id, id_whiskerRight])
    (CGroup.SpecialCong.refl _)
    (fun x => by
      have h : CatGroupArr.mk ⟨invObj x.obj, invObj x.obj, 𝟙 (invObj x.obj)⟩ =
          CatGroupArr.mk ⟨invObj x.obj, invObj x.obj, invHom (𝟙 x.obj)⟩ := by
        rw [invHom_id]
      change CGroup.SpecialCong (CatGroupArr.mk ⟨invObj x.obj, invObj x.obj, 𝟙 (invObj x.obj)⟩)
        (CatGroupArr.mk ⟨invObj x.obj, invObj x.obj, invHom (𝟙 x.obj)⟩)
      rw [h]
      exact CGroup.SpecialCong.refl _)

/-- The c-kernel $\mathrm{cKer}\, d_0$ as a `CSubgroup` of `CatGroupArr C`. -/
abbrev kerDomSubgroup : CSubgroup (CatGroupArr C) :=
  (domHom C).cKerSubgroup

/-- The action $r \cdot c = i(r) + (c + (-i(r)))$ of $C_0$ on $\mathrm{cKer}\, d_0$
satisfies the conditions of a c-group action in $\mathsf{cGr}$. -/
@[instance_reducible]
def kerDomAction : CGroupAction (CatGroupObj C) (kerDomSubgroup C) where
  act r c := ⟨idHom C r + (c.1 + (-idHom C r)),
    (kerDomSubgroup C).conj_mem (idHom C r) c.2⟩
  act_add r c₁ c₂ :=
    (kerDomSubgroup C).conjAction.act_add (idHom C r) c₁ c₂
  add_act r₁ r₂ c := by
    change CGroup.rel (idHom C (r₁ + r₂) + (c.1 + (-idHom C (r₁ + r₂))))
      (idHom C r₁ + ((idHom C r₂ + (c.1 + (-idHom C r₂))) + (-idHom C r₁)))
    rw [(idHom C).map_add]
    exact (kerDomSubgroup C).conjAction.add_act (idHom C r₁) (idHom C r₂) c
  zero_act c :=
    (kerDomSubgroup C).conjAction.zero_act c
  act_congr hr hc :=
    (kerDomSubgroup C).conjAction.act_congr ((idHom C).map_rel hr) hc

/-- For any categorical group `C`, $(\mathrm{cKer}\, d_0, C_0, d)$
is a c-crossed module, where $d = d_1|_{\mathrm{cKer}\, d_0}$. -/
def kerDomCrossedModule :
    @CCrossedModule (kerDomSubgroup C) (CatGroupObj C) _ _ (kerDomAction C) :=
  @CCrossedModule.mk (kerDomSubgroup C) (CatGroupObj C) _ _ (kerDomAction C)
    ((codHom C).comp (kerDomSubgroup C).subtype)
    (fun _ _ => rfl)
    (by
      intro a a₁
      let d_lhs := a.1.arr.cod ⊗ (a₁.1.arr.dom ⊗ invObj a.1.arr.cod)
      let d_rhs := a.1.arr.dom ⊗ (a₁.1.arr.dom ⊗ invObj a.1.arr.dom)
      let θ₀ : d_lhs ≅ d_rhs :=
        ((asIso a.1.arr.hom).symm) ⊗ᵢ (Iso.refl a₁.1.arr.dom ⊗ᵢ
          ⟨invHom (Groupoid.inv a.1.arr.hom), invHom a.1.arr.hom,
            by rw [← invHom_comp, Groupoid.inv_comp, invHom_id],
            by rw [← invHom_comp, Groupoid.comp_inv, invHom_id]⟩)
      let f_lhs : d_lhs ⟶ a.1.arr.cod ⊗ (a₁.1.arr.cod ⊗ invObj a.1.arr.cod) :=
        𝟙 a.1.arr.cod ⊗ₘ (a₁.1.arr.hom ⊗ₘ invHom (𝟙 a.1.arr.cod))
      let f_rhs : d_rhs ⟶ a.1.arr.cod ⊗ (a₁.1.arr.cod ⊗ invObj a.1.arr.cod) :=
        a.1.arr.hom ⊗ₘ (a₁.1.arr.hom ⊗ₘ invHom a.1.arr.hom)
      let θ₁ : a.1.arr.cod ⊗ (a₁.1.arr.cod ⊗ invObj a.1.arr.cod) ≅
          a.1.arr.cod ⊗ (a₁.1.arr.cod ⊗ invObj a.1.arr.cod) :=
        (asIso f_lhs).symm ≪≫ θ₀ ≪≫ asIso f_rhs
      refine ⟨θ₀, θ₁, ?_⟩
      change f_lhs ≫ θ₁.hom = θ₀.hom ≫ f_rhs
      simp only [θ₁, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, IsIso.hom_inv_id_assoc])

/-- The c-crossed module $(\mathrm{cKer}\, d_0, C_0, d)$ is connected. -/
theorem kerDomCrossedModule_isConnected :
    @CCrossedModule.IsConnected (kerDomSubgroup C) (CatGroupObj C) _ _ (kerDomAction C)
      (kerDomCrossedModule C) :=
  @CCrossedModule.IsConnected.mk _ _ _ _ (kerDomAction C) (kerDomCrossedModule C) ⟨by
    intro f g
    rcases f.2 with ⟨ef⟩
    rcases g.2 with ⟨eg⟩
    let θ₀ : f.1.arr.dom ≅ g.1.arr.dom := ef ≪≫ eg.symm
    let θ₁ : f.1.arr.cod ≅ g.1.arr.cod := (asIso f.1.arr.hom).symm ≪≫ θ₀ ≪≫ asIso g.1.arr.hom
    exact ⟨θ₀, θ₁, by simp [θ₁]⟩⟩

end CatGroupToCrossedModule

end CategoricalGroup

end Papers.arxiv_2402_07286
