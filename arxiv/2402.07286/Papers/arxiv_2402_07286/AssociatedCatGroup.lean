module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tamar Datuashvili, Osman Mucuk, Nazmiye Alemdar, Tunçar Şahan,
"From cssc-crossed modules to categorical groups", arXiv:2402.07286v1,
https://arxiv.org/abs/2402.07286v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_07286.AssociatedGroupoid
public import Papers.arxiv_2402_07286.StarCrossedModule

/-!
# Monoidal Sum, Opposite Arrows, and the Coherent Categorical Group $\mathbb{G}$

This module formalizes Section 6 (including the main theorem, Theorem 6.8) of
Datuashvili, Mucuk, Alemdar, and Şahan,
*From cssc-crossed modules to categorical groups* (`arXiv:2402.07286`).

Given a cssc-crossed module $X = (M, N, \partial)$, we equip the groupoid
`AssociatedCatGroup X` ($\mathbb{G}$) constructed in `AssociatedGroupoid.lean` with:
- **Addition of arrows** (`addHom`, Section 6):
  $$\beta_1(r_1, c_1)\alpha_1 + \beta_2(r_2, c_2)\alpha_2 =
    (\beta_1 + \beta_2)\theta(r_1 + r_2, c_1 + r_1 \cdot c_2)(\alpha_1 + \alpha_2),$$
  proved well-defined under Identification I (Proposition 6.1, `addHom_ofSpecial`) and
  Identification II (Proposition 6.2, `PreArrow.add_respects`);
- **Associativity of arrow addition up to isomorphism** (Proposition 6.3 `\label{prop:assoc}`,
  `addHom_assoc_iso`):
  `((f + g) + h)` and `f + (g + h)` are isomorphic as morphisms via the special associator;
- **Zero object and zero arrow** ($\sigma(0, 0) = 1_0$, Proposition 6.4 `\label{prop:zeromorph}`,
  `addHom_zero_right_iso`, `addHom_zero_left_iso`);
- **Opposite arrows** (`negHom`, Section 6):
  $$-(\beta(r, c)\alpha) = (-\beta)\varepsilon(-r, (-r) \cdot (-c))(-\alpha),$$
  satisfying Proposition 6.5 (`\label{prop:oppoarrow}`, `addHom_neg_self_iso`,
  `neg_addHom_self_iso`) and well-definedness under Identifications I and II
  (Propositions 6.6 & 6.7, `negHom_ofSpecial`, `PreArrow.neg_respects`);
- **Main Theorem (Theorem 6.8)**: `instMonoidalCategory`, `instCategoricalGroup`, and
  `instIsCoherent`, proving that $\mathbb{G} = (\mathbb{G}_0, \mathbb{G}_1, d_0, d_1, i, m)$
  is a **coherent categorical group**, including functoriality of addition (the interchange law,
  `addHom_comp_addHom` and `addHom_id`) and naturality of $\alpha, \lambda, \rho, \varepsilon,
  \delta$.

## Main declarations

- `CCrossedModule.AssociatedCatGroup.PreArrow.add`,
  `CCrossedModule.AssociatedCatGroup.addHom`: addition of arrows in $\mathbb{G}_1$.
- `CCrossedModule.AssociatedCatGroup.addHom_ofSpecial`: Proposition 6.1.
- `CCrossedModule.AssociatedCatGroup.PreArrow.add_respects`: Proposition 6.2.
- `CCrossedModule.AssociatedCatGroup.addHom_assoc_iso`: Proposition 6.3 (`\label{prop:assoc}`).
- `CCrossedModule.AssociatedCatGroup.zeroArrow`,
  `CCrossedModule.AssociatedCatGroup.addHom_zero_right_iso`,
  `CCrossedModule.AssociatedCatGroup.addHom_zero_left_iso`: Proposition 6.4
  (`\label{prop:zeromorph}`).
- `CCrossedModule.AssociatedCatGroup.PreArrow.neg`,
  `CCrossedModule.AssociatedCatGroup.negHom`: opposite arrows in $\mathbb{G}_1$.
- `CCrossedModule.AssociatedCatGroup.addHom_neg_self_iso`,
  `CCrossedModule.AssociatedCatGroup.neg_addHom_self_iso`: Proposition 6.5
  (`\label{prop:oppoarrow}`).
- `CCrossedModule.AssociatedCatGroup.negHom_ofSpecial`: Proposition 6.6.
- `CCrossedModule.AssociatedCatGroup.PreArrow.neg_respects`: Proposition 6.7.
- `CCrossedModule.AssociatedCatGroup.addHom_comp_addHom`,
  `CCrossedModule.AssociatedCatGroup.addHom_id`: functoriality / interchange law (Theorem 6.8).
- `CCrossedModule.AssociatedCatGroup.instMonoidalCategory`,
  `CCrossedModule.AssociatedCatGroup.instCategoricalGroup`,
  `CCrossedModule.AssociatedCatGroup.instIsCoherent`: Theorem 6.8 (coherent categorical group).

## Source correspondence

- `main.tex` Section 6:
  - Proposition 6.1: `addHom_ofSpecial`.
  - Proposition 6.2: `PreArrow.add_respects`, `addHom_identII_left`, `addHom_identII_right`.
  - Proposition 6.3: `addHom_assoc_iso`.
  - Proposition 6.4: `addHom_zero_right_iso`, `addHom_zero_left_iso`.
  - Proposition 6.5: `addHom_neg_self_iso`, `neg_addHom_self_iso`.
  - Proposition 6.6: `negHom_ofSpecial`.
  - Proposition 6.7: `PreArrow.neg_respects`, `negHom_identII`.
  - Theorem 6.8: `addHom_comp_addHom`, `addHom_id`, `instMonoidalCategory`,
    `instCategoricalGroup`, `instIsCoherent`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2402_07286

namespace CCrossedModule

namespace AssociatedCatGroup

open CategoryTheory

section MonoidalAndCatGroup

variable {M : Type u} {N : Type v} [CGroup M] [CGroup N] [CGroupAction N M]
variable {X : CCrossedModule M N} [X.IsCSSC]

/-- Special congruence $\theta : (\partial(c_1) + (r_1 + (\partial(c_2) + (-r_1)))) + (r_1 + r_2)
\approx (\partial(c_1) + r_1) + (\partial(c_2) + r_2)$ used in the definition of arrow addition. -/
theorem theta_specialCong (X : CCrossedModule M N) (r₁ r₂ : N) (c₁ c₂ : M) :
    CGroup.SpecialCong
      (X.bdy (c₁ + CGroupAction.act r₁ c₂) + (r₁ + r₂))
      ((X.bdy c₁ + r₁) + (X.bdy c₂ + r₂)) := by
  rw [X.bdy.map_add, X.bdy_act]
  have h1 : CGroup.SpecialCong
      ((r₁ + (X.bdy c₂ + (-r₁))) + (r₁ + r₂))
      (r₁ + (X.bdy c₂ + r₂)) := by
    have ha : CGroup.SpecialCong
        ((r₁ + (X.bdy c₂ + (-r₁))) + (r₁ + r₂))
        (r₁ + ((X.bdy c₂ + (-r₁)) + (r₁ + r₂))) :=
      CGroup.SpecialCong.symm (CGroup.SpecialCong.assoc r₁ (X.bdy c₂ + (-r₁)) (r₁ + r₂))
    have hb : CGroup.SpecialCong
        ((X.bdy c₂ + (-r₁)) + (r₁ + r₂))
        (((X.bdy c₂ + (-r₁)) + r₁) + r₂) :=
      CGroup.SpecialCong.assoc (X.bdy c₂ + (-r₁)) r₁ r₂
    have hc : CGroup.SpecialCong (((X.bdy c₂ + (-r₁)) + r₁) + r₂) (X.bdy c₂ + r₂) :=
      CGroup.SpecialCong.add (CGroup.SpecialCong.sub_add_cancel (X.bdy c₂) r₁)
        (CGroup.SpecialCong.refl r₂)
    exact CGroup.SpecialCong.trans ha
      (CGroup.SpecialCong.add (CGroup.SpecialCong.refl r₁) (CGroup.SpecialCong.trans hb hc))
  have h2 : CGroup.SpecialCong
      ((X.bdy c₁ + (r₁ + (X.bdy c₂ + (-r₁)))) + (r₁ + r₂))
      (X.bdy c₁ + ((r₁ + (X.bdy c₂ + (-r₁))) + (r₁ + r₂))) :=
    CGroup.SpecialCong.symm (CGroup.SpecialCong.assoc _ _ _)
  have h3 : CGroup.SpecialCong
      (X.bdy c₁ + (r₁ + (X.bdy c₂ + r₂)))
      ((X.bdy c₁ + r₁) + (X.bdy c₂ + r₂)) :=
    CGroup.SpecialCong.assoc (X.bdy c₁) r₁ (X.bdy c₂ + r₂)
  exact CGroup.SpecialCong.trans h2
    (CGroup.SpecialCong.trans (CGroup.SpecialCong.add (CGroup.SpecialCong.refl _) h1) h3)

/-- Monoidal sum on objects of $\mathbb{G}$: $r_1 + r_2$ in $N$. -/
abbrev addObj (r₁ r₂ : AssociatedCatGroup X) : AssociatedCatGroup X :=
  ⟨r₁.obj + r₂.obj⟩

/-- Zero object of $\mathbb{G}$: $0 \in N$. -/
abbrev zeroObj (X : CCrossedModule M N) [X.IsCSSC] : AssociatedCatGroup X :=
  ⟨0⟩

/-- Opposite object of $\mathbb{G}$: $-r \in N$. -/
abbrev negObj (r : AssociatedCatGroup X) : AssociatedCatGroup X :=
  ⟨-r.obj⟩

/-- Addition of arrow representatives
$$\beta_1(r_1, c_1)\alpha_1 + \beta_2(r_2, c_2)\alpha_2 =
  (\beta_1 + \beta_2)\theta(r_1 + r_2, c_1 + r_1 \cdot c_2)(\alpha_1 + \alpha_2).$$ -/
def PreArrow.add {x₁ y₁ x₂ y₂ : AssociatedCatGroup X}
    (p₁ : PreArrow (X := X) x₁ y₁) (p₂ : PreArrow (X := X) x₂ y₂) :
    PreArrow (X := X) (addObj x₁ x₂) (addObj y₁ y₂) where
  mid := p₁.mid + p₂.mid
  lbl := p₁.lbl + CGroupAction.act p₁.mid p₂.lbl
  leftCong := CGroup.SpecialCong.add p₁.leftCong p₂.leftCong
  rightCong :=
    CGroup.SpecialCong.trans (theta_specialCong X p₁.mid p₂.mid p₁.lbl p₂.lbl)
      (CGroup.SpecialCong.add p₁.rightCong p₂.rightCong)

/-- Arrow addition respects `ArrowRel` in both arguments. -/
theorem PreArrow.add_respects {x₁ y₁ x₂ y₂ : AssociatedCatGroup X}
    {p₁ q₁ : PreArrow (X := X) x₁ y₁} {p₂ q₂ : PreArrow (X := X) x₂ y₂}
    (h₁ : ArrowRel p₁ q₁) (h₂ : ArrowRel p₂ q₂) :
    ArrowRel (p₁.add p₂) (q₁.add q₂) := by
  rw [arrowRel_iff]
  have hmid : CGroup.SpecialCong p₁.mid q₁.mid :=
    CGroup.SpecialCong.trans (CGroup.SpecialCong.symm p₁.leftCong) q₁.leftCong
  exact X.weakSpecialCong_add h₁.to_weakSpecialCong
    (X.weakSpecialCong_act hmid h₂.to_weakSpecialCong)

/-- Addition of arrows in $\mathbb{G}_1$. -/
def addHom {x₁ y₁ x₂ y₂ : AssociatedCatGroup X}
    (f : Hom x₁ y₁) (g : Hom x₂ y₂) : Hom (addObj x₁ x₂) (addObj y₁ y₂) :=
  Quotient.lift₂ (fun p₁ p₂ => mkHom (p₁.add p₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (PreArrow.add_respects h₁ h₂))
    f g

@[simp]
theorem addHom_mkHom {x₁ y₁ x₂ y₂ : AssociatedCatGroup X}
    (p₁ : PreArrow (X := X) x₁ y₁) (p₂ : PreArrow (X := X) x₂ y₂) :
    addHom (mkHom p₁) (mkHom p₂) = mkHom (p₁.add p₂) :=
  rfl

/-- Addition of special isomorphisms via Identification I agrees with the sum of special
congruences: `addHom (ofSpecial α) (ofSpecial β) = ofSpecial (SpecialCong.add α β)`. -/
theorem addHom_ofSpecial {x₁ y₁ x₂ y₂ : AssociatedCatGroup X}
    (α : CGroup.SpecialCong x₁.obj y₁.obj) (β : CGroup.SpecialCong x₂.obj y₂.obj) :
    addHom (ofSpecial (X := X) α) (ofSpecial (X := X) β) =
      ofSpecial (X := X) (CGroup.SpecialCong.add α β) := by
  change mkHom ((PreArrow.ofSpecial α).add (PreArrow.ofSpecial β)) =
    mkHom (PreArrow.ofSpecial (CGroup.SpecialCong.add α β))
  apply hom_eq_of_weakSpecialCong
  have hc₁ : X.WeakSpecialCong (identIChoice (X := X) α) 0 := (identIChoice_spec (X := X) α).1
  have hc₂ : X.WeakSpecialCong (identIChoice (X := X) β) 0 := (identIChoice_spec (X := X) β).1
  have hc₁₂ : X.WeakSpecialCong (identIChoice (X := X) (CGroup.SpecialCong.add α β)) 0 :=
    (identIChoice_spec (X := X) (CGroup.SpecialCong.add α β)).1
  have hact : X.WeakSpecialCong (CGroupAction.act x₁.obj (identIChoice (X := X) β)) 0 :=
    X.weakSpecialCong_equivalence.trans
      (X.weakSpecialCong_act (CGroup.SpecialCong.refl x₁.obj) hc₂)
      (X.weakSpecialCong_act_zero x₁.obj)
  have hsum : X.WeakSpecialCong
      (identIChoice (X := X) α + CGroupAction.act x₁.obj (identIChoice (X := X) β)) 0 :=
    X.weakSpecialCong_equivalence.trans (X.weakSpecialCong_add hc₁ hact)
      (X.weakSpecialCong_of_specialCong (CGroup.SpecialCong.add_zero 0))
  exact X.weakSpecialCong_equivalence.trans hsum (X.weakSpecialCong_equivalence.symm hc₁₂)

/-- Explicit Identification II invariance of arrow addition on the left. -/
theorem addHom_identII_left {x₁ y₁ x₂ y₂ : AssociatedCatGroup X}
    {p₁ q₁ : PreArrow (X := X) x₁ y₁} (p₂ : PreArrow (X := X) x₂ y₂)
    (h : X.WeakSpecialCong p₁.lbl q₁.lbl) :
    addHom (mkHom p₁) (mkHom p₂) = addHom (mkHom q₁) (mkHom p₂) := by
  rw [hom_eq_of_weakSpecialCong p₁ q₁ h]

/-- Explicit Identification II invariance of arrow addition on the right. -/
theorem addHom_identII_right {x₁ y₁ x₂ y₂ : AssociatedCatGroup X}
    (p₁ : PreArrow (X := X) x₁ y₁) {p₂ q₂ : PreArrow (X := X) x₂ y₂}
    (h : X.WeakSpecialCong p₂.lbl q₂.lbl) :
    addHom (mkHom p₁) (mkHom p₂) = addHom (mkHom p₁) (mkHom q₂) := by
  rw [hom_eq_of_weakSpecialCong p₂ q₂ h]

/-- Associator isomorphism $\alpha_{x, y, z} : (x + y) + z \cong x + (y + z)$ in $\mathbb{G}$,
induced by the special associativity congruence in $N$. -/
noncomputable def associatorIso (x y z : AssociatedCatGroup X) :
    addObj (addObj x y) z ≅ addObj x (addObj y z) :=
  specialIso (CGroup.SpecialCong.symm (CGroup.SpecialCong.assoc x.obj y.obj z.obj))

/-- Left unitor isomorphism $\lambda_x : 0 + x \cong x$ in $\mathbb{G}$. -/
noncomputable def leftUnitorIso (x : AssociatedCatGroup X) :
    addObj (zeroObj X) x ≅ x :=
  specialIso (CGroup.SpecialCong.zero_add x.obj)

/-- Right unitor isomorphism $\rho_x : x + 0 \cong x$ in $\mathbb{G}$. -/
noncomputable def rightUnitorIso (x : AssociatedCatGroup X) :
    addObj x (zeroObj X) ≅ x :=
  specialIso (CGroup.SpecialCong.add_zero x.obj)

/-- Left inverse isomorphism $\varepsilon_x : (-x) + x \cong 0$ in $\mathbb{G}$. -/
noncomputable def leftInvObjIso (x : AssociatedCatGroup X) :
    addObj (negObj x) x ≅ zeroObj X :=
  specialIso (CGroup.SpecialCong.neg_add x.obj)

/-- Right inverse isomorphism $\delta_x : x + (-x) \cong 0$ in $\mathbb{G}$. -/
noncomputable def rightInvObjIso (x : AssociatedCatGroup X) :
    addObj x (negObj x) ≅ zeroObj X :=
  specialIso (CGroup.SpecialCong.add_neg x.obj)

/-- Naturality of the associator: for any three arrows $f_1, f_2, f_3$ in $\mathbb{G}_1$,
$((f_1 + f_2) + f_3) \gg \alpha = \alpha \gg (f_1 + (f_2 + f_3))$. -/
theorem associator_naturality_addHom {x₁ y₁ x₂ y₂ x₃ y₃ : AssociatedCatGroup X}
    (f₁ : Hom x₁ y₁) (f₂ : Hom x₂ y₂) (f₃ : Hom x₃ y₃) :
    comp (addHom (addHom f₁ f₂) f₃) (associatorIso y₁ y₂ y₃).hom =
      comp (associatorIso x₁ x₂ x₃).hom (addHom f₁ (addHom f₂ f₃)) := by
  refine Quotient.inductionOn₃ f₁ f₂ f₃ fun p₁ p₂ p₃ => ?_
  change comp (mkHom ((p₁.add p₂).add p₃)) (ofSpecial _) =
    comp (ofSpecial _) (mkHom (p₁.add (p₂.add p₃)))
  rw [comp_ofSpecial_right, comp_ofSpecial_left]
  apply hom_eq_of_weakSpecialCong
  change X.WeakSpecialCong
    ((p₁.lbl + CGroupAction.act p₁.mid p₂.lbl) + CGroupAction.act (p₁.mid + p₂.mid) p₃.lbl)
    (p₁.lbl + CGroupAction.act p₁.mid (p₂.lbl + CGroupAction.act p₂.mid p₃.lbl))
  have h1 : X.WeakSpecialCong
      ((p₁.lbl + CGroupAction.act p₁.mid p₂.lbl) + CGroupAction.act (p₁.mid + p₂.mid) p₃.lbl)
      (p₁.lbl + (CGroupAction.act p₁.mid p₂.lbl + CGroupAction.act (p₁.mid + p₂.mid) p₃.lbl)) :=
    X.weakSpecialCong_equivalence.symm
      (X.weakSpecialCong_of_specialCong (CGroup.SpecialCong.assoc _ _ _))
  have h2 : X.WeakSpecialCong
      (CGroupAction.act (p₁.mid + p₂.mid) p₃.lbl)
      (CGroupAction.act p₁.mid (CGroupAction.act p₂.mid p₃.lbl)) :=
    X.weakSpecialCong_add_act p₁.mid p₂.mid p₃.lbl
  have h3 : X.WeakSpecialCong
      (CGroupAction.act p₁.mid p₂.lbl + CGroupAction.act p₁.mid (CGroupAction.act p₂.mid p₃.lbl))
      (CGroupAction.act p₁.mid (p₂.lbl + CGroupAction.act p₂.mid p₃.lbl)) :=
    X.weakSpecialCong_equivalence.symm
      (X.weakSpecialCong_act_add p₁.mid p₂.lbl (CGroupAction.act p₂.mid p₃.lbl))
  exact X.weakSpecialCong_equivalence.trans h1
    (X.weakSpecialCong_add (X.weakSpecialCong_equivalence.refl p₁.lbl)
      (X.weakSpecialCong_equivalence.trans
        (X.weakSpecialCong_add (X.weakSpecialCong_equivalence.refl _) h2) h3))

/-- Associativity up to isomorphism of arrow addition: for any three arrows $f_1, f_2, f_3$ in
$\mathbb{G}_1$, $((f_1 + f_2) + f_3) \approx f_1 + (f_2 + f_3)$ as morphisms in $\mathbb{G}$. -/
theorem addHom_assoc_iso {x₁ y₁ x₂ y₂ x₃ y₃ : AssociatedCatGroup X}
    (f₁ : Hom x₁ y₁) (f₂ : Hom x₂ y₂) (f₃ : Hom x₃ y₃) :
    CategoricalGroup.IsMorphIso (D := AssociatedCatGroup X)
      (x := addObj (addObj x₁ x₂) x₃) (x' := addObj (addObj y₁ y₂) y₃)
      (y := addObj x₁ (addObj x₂ x₃)) (y' := addObj y₁ (addObj y₂ y₃))
      (addHom (addHom f₁ f₂) f₃) (addHom f₁ (addHom f₂ f₃)) :=
  ⟨associatorIso x₁ x₂ x₃, associatorIso y₁ y₂ y₃, associator_naturality_addHom f₁ f₂ f₃⟩

/-- Zero arrow $\sigma(0, 0) = 1_0 : 0 \to 0$ in $\mathbb{G}_1$. -/
abbrev zeroArrow (X : CCrossedModule M N) [X.IsCSSC] : Hom (zeroObj X) (zeroObj X) :=
  idArrow (zeroObj X)

/-- Naturality of the right unitor: $(f + 1_0) \gg \rho_y = \rho_x \gg f$. -/
theorem rightUnitor_naturality_addHom {x y : AssociatedCatGroup X} (f : Hom x y) :
    comp (addHom f (zeroArrow X)) (rightUnitorIso y).hom =
      comp (rightUnitorIso x).hom f := by
  refine Quotient.inductionOn f fun p => ?_
  change comp (mkHom (p.add (PreArrow.id (zeroObj X)))) (ofSpecial _) =
    comp (ofSpecial _) (mkHom p)
  rw [comp_ofSpecial_right, comp_ofSpecial_left]
  apply hom_eq_of_weakSpecialCong
  change X.WeakSpecialCong (p.lbl + CGroupAction.act p.mid 0) p.lbl
  exact X.weakSpecialCong_equivalence.trans
    (X.weakSpecialCong_add (X.weakSpecialCong_equivalence.refl p.lbl)
      (X.weakSpecialCong_act_zero p.mid))
    (X.weakSpecialCong_of_specialCong (CGroup.SpecialCong.add_zero p.lbl))

/-- Naturality of the left unitor: $(1_0 + f) \gg \lambda_y = \lambda_x \gg f$. -/
theorem leftUnitor_naturality_addHom {x y : AssociatedCatGroup X} (f : Hom x y) :
    comp (addHom (zeroArrow X) f) (leftUnitorIso y).hom =
      comp (leftUnitorIso x).hom f := by
  refine Quotient.inductionOn f fun p => ?_
  change comp (mkHom ((PreArrow.id (zeroObj X)).add p)) (ofSpecial _) =
    comp (ofSpecial _) (mkHom p)
  rw [comp_ofSpecial_right, comp_ofSpecial_left]
  apply hom_eq_of_weakSpecialCong
  change X.WeakSpecialCong (0 + CGroupAction.act (0 : N) p.lbl) p.lbl
  exact X.weakSpecialCong_equivalence.trans
    (X.weakSpecialCong_of_specialCong (CGroup.SpecialCong.zero_add _))
    (X.weakSpecialCong_zero_act p.lbl)

/-- Right zero-arrow isomorphism: $f + \sigma(0, 0) \approx f$. -/
theorem addHom_zero_right_iso {x y : AssociatedCatGroup X} (f : Hom x y) :
    CategoricalGroup.IsMorphIso (D := AssociatedCatGroup X)
      (x := addObj x (zeroObj X)) (x' := addObj y (zeroObj X)) (y := x) (y' := y)
      (addHom f (zeroArrow X)) f :=
  ⟨rightUnitorIso x, rightUnitorIso y, rightUnitor_naturality_addHom f⟩

/-- Left zero-arrow isomorphism: $\sigma(0, 0) + f \approx f$. -/
theorem addHom_zero_left_iso {x y : AssociatedCatGroup X} (f : Hom x y) :
    CategoricalGroup.IsMorphIso (D := AssociatedCatGroup X)
      (x := addObj (zeroObj X) x) (x' := addObj (zeroObj X) y) (y := x) (y' := y)
      (addHom (zeroArrow X) f) f :=
  ⟨leftUnitorIso x, leftUnitorIso y, leftUnitor_naturality_addHom f⟩

/-- Special congruence $\varepsilon : ((-r) + (\partial(-c) + (-(-r)))) + (-r) \approx
-(\partial(c) + r)$ used in the definition of opposite arrows. -/
theorem opp_specialCong (X : CCrossedModule M N) (r : N) (c : M) :
    CGroup.SpecialCong
      (X.bdy (CGroupAction.act (-r) (-c)) + (-r))
      (-(X.bdy c + r)) := by
  rw [X.bdy_act]
  have h1 : CGroup.SpecialCong (X.bdy (-c) + (-(-r))) ((-X.bdy c) + r) :=
    CGroup.SpecialCong.add (X.bdy.map_neg_specialCong c) (CGroup.SpecialCong.neg_neg r)
  have h2 : CGroup.SpecialCong (((-r) + ((-X.bdy c) + r)) + (-r)) ((-r) + (-X.bdy c)) := by
    have ha : CGroup.SpecialCong (((-r) + ((-X.bdy c) + r)) + (-r))
        ((((-r) + (-X.bdy c)) + r) + (-r)) :=
      CGroup.SpecialCong.add (CGroup.SpecialCong.assoc (-r) (-X.bdy c) r)
        (CGroup.SpecialCong.refl (-r))
    exact CGroup.SpecialCong.trans ha (CGroup.SpecialCong.add_sub_cancel _ r)
  exact CGroup.SpecialCong.trans
    (CGroup.SpecialCong.add
      (CGroup.SpecialCong.add (CGroup.SpecialCong.refl (-r)) h1)
      (CGroup.SpecialCong.refl (-r)))
    (CGroup.SpecialCong.trans h2
      (CGroup.SpecialCong.symm (CGroup.SpecialCong.neg_add_rev (X.bdy c) r)))

/-- Opposite arrow representative
$-(\beta(r, c)\alpha) = (-\beta)\varepsilon(-r, (-r) \cdot (-c))(-\alpha)$. -/
def PreArrow.neg {x y : AssociatedCatGroup X} (p : PreArrow (X := X) x y) :
    PreArrow (X := X) (negObj x) (negObj y) where
  mid := -p.mid
  lbl := CGroupAction.act (-p.mid) (-p.lbl)
  leftCong := CGroup.SpecialCong.neg p.leftCong
  rightCong :=
    CGroup.SpecialCong.trans (opp_specialCong X p.mid p.lbl)
      (CGroup.SpecialCong.neg p.rightCong)

/-- Opposite arrow respects `ArrowRel`. -/
theorem PreArrow.neg_respects {x y : AssociatedCatGroup X}
    {p q : PreArrow (X := X) x y} (h : ArrowRel p q) :
    ArrowRel p.neg q.neg := by
  rw [arrowRel_iff]
  have hmid : CGroup.SpecialCong (-p.mid) (-q.mid) :=
    CGroup.SpecialCong.neg
      (CGroup.SpecialCong.trans (CGroup.SpecialCong.symm p.leftCong) q.leftCong)
  exact X.weakSpecialCong_act hmid (X.weakSpecialCong_neg h.to_weakSpecialCong)

/-- Opposite arrow $-f : -x \to -y$ in $\mathbb{G}_1$. -/
def negHom {x y : AssociatedCatGroup X} (f : Hom x y) : Hom (negObj x) (negObj y) :=
  Quotient.lift (fun p => mkHom p.neg)
    (fun _ _ h => Quotient.sound (PreArrow.neg_respects h))
    f

@[simp]
theorem negHom_mkHom {x y : AssociatedCatGroup X} (p : PreArrow (X := X) x y) :
    negHom (mkHom p) = mkHom p.neg :=
  rfl

/-- Explicit Identification II invariance of opposite arrows:
$-(\beta'(r, c')\alpha) = -(\beta(r, c)\alpha)$ for $c \sim_{\mathrm{ws}} c'$. -/
theorem negHom_identII {x y : AssociatedCatGroup X}
    {p q : PreArrow (X := X) x y} (h : X.WeakSpecialCong p.lbl q.lbl) :
    negHom (mkHom p) = negHom (mkHom q) := by
  rw [hom_eq_of_weakSpecialCong p q h]

/-- For any special isomorphism $\alpha : x \to y$ in $\mathbb{G}_1$,
`negHom (ofSpecial α) = ofSpecial (SpecialCong.neg α)`. -/
theorem negHom_ofSpecial {x y : AssociatedCatGroup X}
    (α : CGroup.SpecialCong x.obj y.obj) :
    negHom (ofSpecial (X := X) α) = ofSpecial (X := X) (CGroup.SpecialCong.neg α) := by
  change mkHom (PreArrow.ofSpecial α).neg = mkHom (PreArrow.ofSpecial (CGroup.SpecialCong.neg α))
  apply hom_eq_of_weakSpecialCong
  have hc : X.WeakSpecialCong (identIChoice (X := X) α) 0 := (identIChoice_spec (X := X) α).1
  have hc' : X.WeakSpecialCong (identIChoice (X := X) (CGroup.SpecialCong.neg α)) 0 :=
    (identIChoice_spec (X := X) (CGroup.SpecialCong.neg α)).1
  have hneg : X.WeakSpecialCong (-identIChoice (X := X) α) 0 :=
    X.weakSpecialCong_equivalence.trans (X.weakSpecialCong_neg hc)
      (X.weakSpecialCong_of_specialCong CGroup.SpecialCong.neg_zero)
  have hact : X.WeakSpecialCong (CGroupAction.act (-x.obj) (-identIChoice (X := X) α)) 0 :=
    X.weakSpecialCong_equivalence.trans
      (X.weakSpecialCong_act (CGroup.SpecialCong.refl (-x.obj)) hneg)
      (X.weakSpecialCong_act_zero (-x.obj))
  exact X.weakSpecialCong_equivalence.trans hact (X.weakSpecialCong_equivalence.symm hc')

/-- Naturality of the right inverse isomorphism $\delta$:
$(f + (-f)) \gg \delta_y = \delta_x \gg 1_0$. -/
theorem rightInv_naturality_addHom {x y : AssociatedCatGroup X} (f : Hom x y) :
    comp (addHom f (negHom f)) (rightInvObjIso y).hom =
      comp (rightInvObjIso x).hom (zeroArrow X) := by
  refine Quotient.inductionOn f fun p => ?_
  rw [comp_id]
  change comp (mkHom (p.add p.neg)) (ofSpecial _) = ofSpecial _
  rw [comp_ofSpecial_right]
  apply hom_eq_of_weakSpecialCong
  have hc' : X.WeakSpecialCong
      (identIChoice (X := X) (CGroup.SpecialCong.add_neg x.obj)) 0 :=
    (identIChoice_spec (X := X) (CGroup.SpecialCong.add_neg x.obj)).1
  have h1 : X.WeakSpecialCong
      (p.lbl + CGroupAction.act p.mid (CGroupAction.act (-p.mid) (-p.lbl))) 0 :=
    X.weakSpecialCong_equivalence.trans
      (X.weakSpecialCong_add (X.weakSpecialCong_equivalence.refl p.lbl)
        (X.weakSpecialCong_act_neg_act p.mid (-p.lbl)))
      (X.weakSpecialCong_of_specialCong (CGroup.SpecialCong.add_neg p.lbl))
  exact X.weakSpecialCong_equivalence.trans h1 (X.weakSpecialCong_equivalence.symm hc')

/-- Naturality of the left inverse isomorphism $\varepsilon$:
$((-f) + f) \gg \varepsilon_y = \varepsilon_x \gg 1_0$. -/
theorem leftInv_naturality_addHom {x y : AssociatedCatGroup X} (f : Hom x y) :
    comp (addHom (negHom f) f) (leftInvObjIso y).hom =
      comp (leftInvObjIso x).hom (zeroArrow X) := by
  refine Quotient.inductionOn f fun p => ?_
  rw [comp_id]
  change comp (mkHom (p.neg.add p)) (ofSpecial _) = ofSpecial _
  rw [comp_ofSpecial_right]
  apply hom_eq_of_weakSpecialCong
  have hc' : X.WeakSpecialCong
      (identIChoice (X := X) (CGroup.SpecialCong.neg_add x.obj)) 0 :=
    (identIChoice_spec (X := X) (CGroup.SpecialCong.neg_add x.obj)).1
  have h1 : X.WeakSpecialCong
      (CGroupAction.act (-p.mid) (-p.lbl) + CGroupAction.act (-p.mid) p.lbl) 0 :=
    X.weakSpecialCong_equivalence.trans
      (X.weakSpecialCong_equivalence.symm (X.weakSpecialCong_act_add (-p.mid) (-p.lbl) p.lbl))
      (X.weakSpecialCong_equivalence.trans
        (X.weakSpecialCong_act (CGroup.SpecialCong.refl _)
          (X.weakSpecialCong_of_specialCong (CGroup.SpecialCong.neg_add p.lbl)))
        (X.weakSpecialCong_act_zero (-p.mid)))
  exact X.weakSpecialCong_equivalence.trans h1 (X.weakSpecialCong_equivalence.symm hc')

/-- Right opposite-arrow isomorphism: $f + (-f) \approx \sigma(0, 0)$. -/
theorem addHom_neg_self_iso {x y : AssociatedCatGroup X} (f : Hom x y) :
    CategoricalGroup.IsMorphIso (D := AssociatedCatGroup X)
      (x := addObj x (negObj x)) (x' := addObj y (negObj y))
      (y := zeroObj X) (y' := zeroObj X)
      (addHom f (negHom f)) (zeroArrow X) :=
  ⟨rightInvObjIso x, rightInvObjIso y, rightInv_naturality_addHom f⟩

/-- Left opposite-arrow isomorphism: $(-f) + f \approx \sigma(0, 0)$. -/
theorem neg_addHom_self_iso {x y : AssociatedCatGroup X} (f : Hom x y) :
    CategoricalGroup.IsMorphIso (D := AssociatedCatGroup X)
      (x := addObj (negObj x) x) (x' := addObj (negObj y) y)
      (y := zeroObj X) (y' := zeroObj X)
      (addHom (negHom f) f) (zeroArrow X) :=
  ⟨leftInvObjIso x, leftInvObjIso y, leftInv_naturality_addHom f⟩

/-- Identity preservation of arrow addition: $1_r + 1_{r'} = 1_{r + r'}$. -/
theorem addHom_id (r r' : AssociatedCatGroup X) :
    addHom (idArrow r) (idArrow r') = idArrow (addObj r r') := by
  change mkHom ((PreArrow.id r).add (PreArrow.id r')) = mkHom (PreArrow.id (addObj r r'))
  apply hom_eq_of_weakSpecialCong
  change X.WeakSpecialCong (0 + CGroupAction.act r.obj 0) 0
  exact X.weakSpecialCong_equivalence.trans
    (X.weakSpecialCong_of_specialCong (CGroup.SpecialCong.zero_add _))
    (X.weakSpecialCong_act_zero r.obj)

/-- Interchange law / functoriality of arrow addition on compositions:
$$(f_1 \gg g_1) + (f_2 \gg g_2) = (f_1 + f_2) \gg (g_1 + g_2).$$
Uses the strict Peiffer identity (`IsStrict.peiffer_eq`) of $X$. -/
theorem addHom_comp_addHom {x₁ y₁ z₁ x₂ y₂ z₂ : AssociatedCatGroup X}
    (f₁ : Hom x₁ y₁) (g₁ : Hom y₁ z₁) (f₂ : Hom x₂ y₂) (g₂ : Hom y₂ z₂) :
    addHom (comp f₁ g₁) (comp f₂ g₂) = comp (addHom f₁ f₂) (addHom g₁ g₂) := by
  refine Quotient.inductionOn₂ f₁ g₁ fun p₁ q₁ =>
    Quotient.inductionOn₂ f₂ g₂ fun p₂ q₂ => ?_
  change mkHom ((p₁.comp q₁).add (p₂.comp q₂)) = mkHom ((p₁.add p₂).comp (q₁.add q₂))
  apply hom_eq_of_weakSpecialCong
  let c := p₁.lbl
  let c₁ := q₁.lbl
  let d := CGroupAction.act p₁.mid p₂.lbl
  let d₁ := CGroupAction.act p₁.mid q₂.lbl
  have hmid_spec : CGroup.SpecialCong q₁.mid (X.bdy c + p₁.mid) :=
    CGroup.SpecialCong.symm (CGroup.SpecialCong.trans p₁.rightCong q₁.leftCong)
  have hlhs : X.WeakSpecialCong
      ((c₁ + c) + CGroupAction.act p₁.mid (q₂.lbl + p₂.lbl))
      ((c₁ + c) + (d₁ + d)) :=
    X.weakSpecialCong_add (X.weakSpecialCong_equivalence.refl _)
      (X.weakSpecialCong_act_add p₁.mid q₂.lbl p₂.lbl)
  have hpeiff : X.WeakSpecialCong
      (CGroupAction.act q₁.mid q₂.lbl)
      (c + (d₁ + (-c))) := by
    have hstep1 : X.WeakSpecialCong
        (CGroupAction.act q₁.mid q₂.lbl)
        (CGroupAction.act (X.bdy c + p₁.mid) q₂.lbl) :=
      X.weakSpecialCong_act hmid_spec (X.weakSpecialCong_equivalence.refl _)
    have hstep2 : X.WeakSpecialCong
        (CGroupAction.act (X.bdy c + p₁.mid) q₂.lbl)
        (CGroupAction.act (X.bdy c) d₁) :=
      X.weakSpecialCong_add_act (X.bdy c) p₁.mid q₂.lbl
    rw [← CCrossedModule.IsStrict.peiffer_eq (X := X) c d₁]
    exact X.weakSpecialCong_equivalence.trans hstep1 hstep2
  have hrhs1 : X.WeakSpecialCong
      ((c₁ + CGroupAction.act q₁.mid q₂.lbl) + (c + d))
      ((c₁ + (c + (d₁ + (-c)))) + (c + d)) :=
    X.weakSpecialCong_add
      (X.weakSpecialCong_add (X.weakSpecialCong_equivalence.refl c₁) hpeiff)
      (X.weakSpecialCong_equivalence.refl (c + d))
  have hspec_M : CGroup.SpecialCong
      ((c₁ + (c + (d₁ + (-c)))) + (c + d))
      ((c₁ + c) + (d₁ + d)) := by
    have s1 : CGroup.SpecialCong (c + (d₁ + (-c))) ((c + d₁) + (-c)) :=
      CGroup.SpecialCong.assoc c d₁ (-c)
    have s2 : CGroup.SpecialCong (c₁ + ((c + d₁) + (-c))) ((c₁ + (c + d₁)) + (-c)) :=
      CGroup.SpecialCong.assoc c₁ (c + d₁) (-c)
    have s3 : CGroup.SpecialCong (((c₁ + (c + d₁)) + (-c)) + (c + d))
        ((c₁ + (c + d₁)) + ((-c) + (c + d))) :=
      CGroup.SpecialCong.symm (CGroup.SpecialCong.assoc (c₁ + (c + d₁)) (-c) (c + d))
    have s4 : CGroup.SpecialCong ((-c) + (c + d)) d :=
      CGroup.SpecialCong.neg_add_cancel_left c d
    have s5 : CGroup.SpecialCong (c₁ + (c + d₁)) ((c₁ + c) + d₁) :=
      CGroup.SpecialCong.assoc c₁ c d₁
    have s6 : CGroup.SpecialCong (((c₁ + c) + d₁) + d) ((c₁ + c) + (d₁ + d)) :=
      CGroup.SpecialCong.symm (CGroup.SpecialCong.assoc (c₁ + c) d₁ d)
    exact CGroup.SpecialCong.trans
      (CGroup.SpecialCong.add
        (CGroup.SpecialCong.trans (CGroup.SpecialCong.add (CGroup.SpecialCong.refl c₁) s1) s2)
        (CGroup.SpecialCong.refl (c + d)))
      (CGroup.SpecialCong.trans s3
        (CGroup.SpecialCong.trans
          (CGroup.SpecialCong.add s5 s4) s6))
  exact X.weakSpecialCong_equivalence.trans hlhs
    (X.weakSpecialCong_equivalence.symm
      (X.weakSpecialCong_equivalence.trans hrhs1 (X.weakSpecialCong_of_specialCong hspec_M)))

/-- `MonoidalCategoryStruct` on `AssociatedCatGroup X` ($\mathbb{G}$). -/
@[instance_reducible]
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (AssociatedCatGroup X) where
  tensorObj := addObj
  whiskerLeft x _ _ g := addHom (idArrow x) g
  whiskerRight f y := addHom f (idArrow y)
  tensorHom := addHom
  tensorUnit := zeroObj X
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

/-- Monoidal category structure on `AssociatedCatGroup X` ($\mathbb{G}$) under `addObj`,
`addHom`, `zeroObj`, and the special structural isomorphisms `associatorIso`, `leftUnitorIso`,
`rightUnitorIso`. -/
@[instance_reducible]
noncomputable instance instMonoidalCategory :
    MonoidalCategory (AssociatedCatGroup X) where
  tensorHom_def f g := by
    change addHom f g = comp (addHom f (idArrow _)) (addHom (idArrow _) g)
    rw [← addHom_comp_addHom, comp_id, id_comp]
  id_tensorHom_id x y := addHom_id x y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := (addHom_comp_addHom f₁ g₁ f₂ g₂).symm
  whiskerLeft_id x y := addHom_id x y
  id_whiskerRight x y := addHom_id x y
  associator_naturality f₁ f₂ f₃ := associator_naturality_addHom f₁ f₂ f₃
  leftUnitor_naturality f := leftUnitor_naturality_addHom f
  rightUnitor_naturality f := rightUnitor_naturality_addHom f
  pentagon w x y z := by
    change comp (addHom (ofSpecial (X := X) _) (idArrow z))
        (comp (ofSpecial (X := X) _) (addHom (idArrow w) (ofSpecial (X := X) _))) =
      comp (ofSpecial (X := X) _) (ofSpecial (X := X) _)
    have hid_z : idArrow z = ofSpecial (X := X) (CGroup.SpecialCong.refl z.obj) :=
      (ofSpecial_refl z).symm
    have hid_w : idArrow w = ofSpecial (X := X) (CGroup.SpecialCong.refl w.obj) :=
      (ofSpecial_refl w).symm
    rw [hid_z, hid_w, addHom_ofSpecial, addHom_ofSpecial,
      comp_special_wellDefined, comp_special_wellDefined, comp_special_wellDefined]
  triangle x y := by
    change comp (ofSpecial (X := X) _) (addHom (idArrow x) (ofSpecial (X := X) _)) =
      addHom (ofSpecial (X := X) _) (idArrow y)
    have hid_x : idArrow x = ofSpecial (X := X) (CGroup.SpecialCong.refl x.obj) :=
      (ofSpecial_refl x).symm
    have hid_y : idArrow y = ofSpecial (X := X) (CGroup.SpecialCong.refl y.obj) :=
      (ofSpecial_refl y).symm
    rw [hid_x, hid_y, addHom_ofSpecial, addHom_ofSpecial, comp_special_wellDefined]

/-- For any cssc-crossed module $X = (M, N, \partial)$, the associated category
$\mathbb{G} = \text{`AssociatedCatGroup X`}$ is a **categorical group**. -/
@[instance_reducible]
noncomputable instance instCategoricalGroup :
    CategoricalGroup (AssociatedCatGroup X) where
  invObj := negObj
  leftInvIso := leftInvObjIso
  rightInvIso := rightInvObjIso
  zigzag_left x := by
    change comp (addHom (ofSpecial (X := X) _) (idArrow x))
        (comp (ofSpecial (X := X) _) (addHom (idArrow x) (ofSpecial (X := X) _))) =
      comp (ofSpecial (X := X) _) (ofSpecial (X := X) _)
    have hid_x : idArrow x = ofSpecial (X := X) (CGroup.SpecialCong.refl x.obj) :=
      (ofSpecial_refl x).symm
    rw [hid_x, addHom_ofSpecial, addHom_ofSpecial,
      comp_special_wellDefined, comp_special_wellDefined, comp_special_wellDefined]
  zigzag_right x := by
    change comp (addHom (idArrow (negObj x)) (ofSpecial (X := X) _))
        (comp (ofSpecial (X := X) _) (addHom (ofSpecial (X := X) _) (idArrow (negObj x)))) =
      comp (ofSpecial (X := X) _) (ofSpecial (X := X) _)
    have hid_nx : idArrow (negObj x) = ofSpecial (X := X) (CGroup.SpecialCong.refl (-x.obj)) :=
      (ofSpecial_refl (negObj x)).symm
    rw [hid_nx, addHom_ofSpecial, addHom_ofSpecial,
      comp_special_wellDefined, comp_special_wellDefined, comp_special_wellDefined]

/-- Every `CategoricalGroup.SpecialMorphism` in `AssociatedCatGroup X` is of the form
`ofSpecial h` for some `CGroup.SpecialCong` in $N$. -/
theorem exists_ofSpecial_of_specialMorphism {x y : AssociatedCatGroup X}
    {f : x ⟶ y} (hf : CategoricalGroup.SpecialMorphism f) :
    ∃ h : CGroup.SpecialCong x.obj y.obj, f = ofSpecial (X := X) h := by
  induction hf with
  | id a => exact ⟨CGroup.SpecialCong.refl a.obj, (ofSpecial_refl a).symm⟩
  | assoc a b c => exact ⟨CGroup.SpecialCong.symm (CGroup.SpecialCong.assoc a.obj b.obj c.obj), rfl⟩
  | leftUnitor a => exact ⟨CGroup.SpecialCong.zero_add a.obj, rfl⟩
  | rightUnitor a => exact ⟨CGroup.SpecialCong.add_zero a.obj, rfl⟩
  | leftInv a => exact ⟨CGroup.SpecialCong.neg_add a.obj, rfl⟩
  | rightInv a => exact ⟨CGroup.SpecialCong.add_neg a.obj, rfl⟩
  | inv _ ih =>
    rcases ih with ⟨h, rfl⟩
    exact ⟨CGroup.SpecialCong.symm h, inv_ofSpecial h⟩
  | comp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨h₁, rfl⟩
    rcases ih₂ with ⟨h₂, rfl⟩
    exact ⟨CGroup.SpecialCong.trans h₁ h₂, comp_special_wellDefined h₁ h₂⟩
  | tensor _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨h₁, rfl⟩
    rcases ih₂ with ⟨h₂, rfl⟩
    exact ⟨CGroup.SpecialCong.add h₁ h₂, addHom_ofSpecial h₁ h₂⟩

/-- `AssociatedCatGroup X` ($\mathbb{G}$) is a **coherent** categorical group:
every two parallel special isomorphisms are equal (`IsCoherent`). -/
instance instIsCoherent : CategoricalGroup.IsCoherent (AssociatedCatGroup X) where
  special_eq hf hg := by
    obtain ⟨h₁, rfl⟩ := exists_ofSpecial_of_specialMorphism hf
    obtain ⟨h₂, rfl⟩ := exists_ofSpecial_of_specialMorphism hg
    exact ofSpecial_eq h₁ h₂

/-- `negHom f` agrees with the canonical categorical-group opposite morphism
`CategoricalGroup.invHom f`. -/
theorem negHom_eq_invHom {x y : AssociatedCatGroup X} (f : x ⟶ y) :
    negHom f = CategoricalGroup.invHom f := by
  apply CategoricalGroup.eq_invHom_of_leftInv (C := AssociatedCatGroup X)
  have h := leftInv_naturality_addHom f
  rw [comp_id] at h
  exact h

end MonoidalAndCatGroup

end AssociatedCatGroup

end CCrossedModule

end Papers.arxiv_2402_07286
