module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Globalization of Partial Actions of Ordered Groupoids on Rings",
   arXiv:2402.16758, https://arxiv.org/abs/2402.16758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Groupoid.InductiveGroupoid
public import PaperLib.GroupTheory.Semigroup.InversePremorphism

/-!
# Inductive Groupoid Premorphisms and the ESN Correspondence

Formalizes the categorical and semigroup-theoretic foundations of Subsection 5.2 of
Lautenschlaeger and Tamusiunas (`arXiv:2402.16758`, lines 725–767):
- Inductive groupoid premorphisms (`IsInductiveGroupoidPremorphism`) and their pseudoproduct,
  domain, and range identities (`pseudoproduct_eq`, `dom_le`, `ran_le`).
- Gould–Hollings strong inductive groupoid premorphisms (`IsStrongInductiveGroupoidPremorphism`)
  satisfying restriction-meet compatibility (`dom_restrict_eq`, `ran_corestrict_eq`), together
  with a counterexample (`exists_inductiveGroupoidPremorphism_not_dom_restrict_eq`) showing why
  conditions (i)–(iii) alone do not imply restriction-meet compatibility and a non-vacuity witness
  (`nonvacuous_strongInductiveGroupoidPremorphism`).
- Inverse semigroup premorphisms (`IsInverseSemigroupPremorphism`) and the Ehresmann–Schein–
  Nambooripad equivalences for homomorphisms (`esn_hom_equiv`) and premorphisms
  (`esn_premorphism_equiv`).

## Main declarations
- `Papers.arxiv_2402_16758.IsInductiveGroupoidPremorphism`
- `Papers.arxiv_2402_16758.IsInductiveGroupoidPremorphism.pseudoproduct_eq`,
  `Papers.arxiv_2402_16758.IsInductiveGroupoidPremorphism.dom_le`,
  `Papers.arxiv_2402_16758.IsInductiveGroupoidPremorphism.ran_le`
- `Papers.arxiv_2402_16758.IsStrongInductiveGroupoidPremorphism`,
  `Papers.arxiv_2402_16758.IsStrongInductiveGroupoidPremorphism.dom_restrict_eq`,
  `Papers.arxiv_2402_16758.IsStrongInductiveGroupoidPremorphism.ran_corestrict_eq`
- `Papers.arxiv_2402_16758.IsInverseSemigroupPremorphism`
- `Papers.arxiv_2402_16758.esn_hom_equiv`, `Papers.arxiv_2402_16758.esn_premorphism_equiv`
- `Papers.arxiv_2402_16758.exists_inductiveGroupoidPremorphism_not_dom_restrict_eq`,
  `Papers.arxiv_2402_16758.nonvacuous_strongInductiveGroupoidPremorphism`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Subsection 5.2, Definition 5.3 (lines 729–738): `IsInductiveGroupoidPremorphism`.
  - Subsection 5.2, Remark 5.4 (`\label{obspreforte}`, lines 740–744):
    `IsInductiveGroupoidPremorphism.pseudoproduct_eq`, `IsInductiveGroupoidPremorphism.dom_le`,
    `IsInductiveGroupoidPremorphism.ran_le`, `IsStrongInductiveGroupoidPremorphism`,
    `IsStrongInductiveGroupoidPremorphism.dom_restrict_eq`,
    `IsStrongInductiveGroupoidPremorphism.ran_corestrict_eq`.
  - Subsection 5.2, Definition 5.5 (`\label{defpremorfseminv}`, lines 748–757):
    `IsInverseSemigroupPremorphism`.
  - Subsection 5.2, Theorem 5.6 (`\label{teoesn}`, lines 761–767): `esn_hom_equiv`,
    `esn_premorphism_equiv`.

## Formalization Notes
- Definition 5.3 (`main.tex:729–738`) quotes Gilbert (2005, p. 184), whose three axioms `(i)–(iii)`
  omit the Gould–Hollings restriction-meet axiom $d(\psi(g \mid (e \wedge d(g)))) = \psi(e) \wedge
  d(\psi(g))$ (Gould–Hollings 2011, Definition 2.6; Hollings 2010, Definition 5.3). Remark 5.4(3)
  (`main.tex:743`) and Theorem 5.6(ii) (`main.tex:765`) require this Gould–Hollings condition
  (`IsStrongInductiveGroupoidPremorphism`), as witnessed by
  `exists_inductiveGroupoidPremorphism_not_dom_restrict_eq`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid InverseSemigroup

universe u v w

/-! ### 1. Inductive Groupoid Premorphisms -/

/-- A map $\psi : \mathcal{G} \to \mathcal{H}$ between inductive groupoids is an *inductive
groupoid premorphism* if:
- (i) $\psi(g) * \psi(h) \le \psi(gh)$ for all composable $(g, h) \in \mathcal{G}_2$,
- (ii) $\psi(g)^{-1} = \psi(g^{-1})$ for all $g \in \mathcal{G}$, and
- (iii) $\psi$ preserves orders (`Monotone ψ`). -/
@[expose] def IsInductiveGroupoidPremorphism {G : Type u} {H : Type v}
    {𝒢 : PartialGroupoid G} [PartialOrder G] (_hI1 : 𝒢.IsInductiveGroupoid)
    {ℋ : PartialGroupoid H} [PartialOrder H] (hI2 : ℋ.IsInductiveGroupoid)
    (ψ : G → H) : Prop :=
  (∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h), hI2.pseudoproduct (ψ g) (ψ h) ≤ ψ (𝒢.mul g h hgh)) ∧
  (∀ g : G, ℋ.inv (ψ g) = ψ (𝒢.inv g)) ∧
  Monotone ψ

lemma isInductiveGroupoidPremorphism_def {G : Type u} {H : Type v}
    {𝒢 : PartialGroupoid G} [PartialOrder G] (hI1 : 𝒢.IsInductiveGroupoid)
    {ℋ : PartialGroupoid H} [PartialOrder H] (hI2 : ℋ.IsInductiveGroupoid)
    (ψ : G → H) :
    IsInductiveGroupoidPremorphism hI1 hI2 ψ =
      ((∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h), hI2.pseudoproduct (ψ g) (ψ h) ≤ ψ (𝒢.mul g h hgh)) ∧
       (∀ g : G, ℋ.inv (ψ g) = ψ (𝒢.inv g)) ∧
       Monotone ψ) := rfl

@[simp] theorem isInductiveGroupoidPremorphism_iff {G : Type u} {H : Type v}
    {𝒢 : PartialGroupoid G} [PartialOrder G] {hI1 : 𝒢.IsInductiveGroupoid}
    {ℋ : PartialGroupoid H} [PartialOrder H] {hI2 : ℋ.IsInductiveGroupoid}
    {ψ : G → H} :
    IsInductiveGroupoidPremorphism hI1 hI2 ψ ↔
      (∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h), hI2.pseudoproduct (ψ g) (ψ h) ≤ ψ (𝒢.mul g h hgh)) ∧
      (∀ g : G, ℋ.inv (ψ g) = ψ (𝒢.inv g)) ∧
      Monotone ψ := Iff.rfl

namespace IsInductiveGroupoidPremorphism

section Properties

variable {G : Type u} {H : Type v}
  {𝒢 : PartialGroupoid G} [PartialOrder G] {hI1 : 𝒢.IsInductiveGroupoid}
  {ℋ : PartialGroupoid H} [PartialOrder H] {hI2 : ℋ.IsInductiveGroupoid}
  {ψ : G → H} (hψ : IsInductiveGroupoidPremorphism hI1 hI2 ψ)

include hψ

lemma pseudoproduct_le {g h : G} (hgh : 𝒢.Comp g h) :
    hI2.pseudoproduct (ψ g) (ψ h) ≤ ψ (𝒢.mul g h hgh) := hψ.1 hgh

lemma inv_map (g : G) : ℋ.inv (ψ g) = ψ (𝒢.inv g) := hψ.2.1 g

lemma map_inv (g : G) : ψ (𝒢.inv g) = ℋ.inv (ψ g) := (hψ.2.1 g).symm

lemma monotone : Monotone ψ := hψ.2.2

/-- Domain inequality $d(\psi(g)) \le \psi(d(g))$ for every $g \in \mathcal{G}$. -/
theorem dom_le (g : G) : ℋ.dom (ψ g) ≤ ψ (𝒢.dom g) := by
  calc ℋ.dom (ψ g)
      = ℋ.mul (ℋ.inv (ψ g)) (ψ g) (ℋ.comp_inv_self (ψ g)) := (ℋ.mul_inv_self (ψ g)).symm
    _ = hI2.pseudoproduct (ℋ.inv (ψ g)) (ψ g) :=
          (hI2.pseudoproduct_eq_mul (ℋ.comp_inv_self (ψ g))).symm
    _ = hI2.pseudoproduct (ψ (𝒢.inv g)) (ψ g) := by rw [hψ.inv_map g]
    _ ≤ ψ (𝒢.mul (𝒢.inv g) g (𝒢.comp_inv_self g)) := hψ.pseudoproduct_le (𝒢.comp_inv_self g)
    _ = ψ (𝒢.dom g) := by rw [𝒢.mul_inv_self g]

/-- Range inequality $r(\psi(g)) \le \psi(r(g))$ for every $g \in \mathcal{G}$. -/
theorem ran_le (g : G) : ℋ.ran (ψ g) ≤ ψ (𝒢.ran g) := by
  have h := hψ.dom_le (𝒢.inv g)
  rwa [← hψ.inv_map g, ℋ.dom_inv, 𝒢.dom_inv] at h

/-- Every inductive groupoid premorphism maps identities of $\mathcal{G}$ to identities of
$\mathcal{H}$. -/
theorem map_isIdentity {e : G} (he : 𝒢.IsIdentity e) : ℋ.IsIdentity (ψ e) := by
  have hr : ℋ.ran (ψ e) ≤ ψ e := by
    simpa only [𝒢.ran_eq_of_isIdentity he] using hψ.ran_le e
  have hcorest := hI2.toIsOrderedGroupoid.corestrict_unique
    (ℋ.isIdentity_ran (ψ e)) le_rfl hr (ℋ.ran_ran (ψ e))
  have hran_eq : ℋ.ran (ψ e) = ψ e :=
    hcorest.trans (hI2.toIsOrderedGroupoid.corestrict_ran (ψ e))
  exact (ℋ.isIdentity_iff_eq_ran).mpr hran_eq.symm

/-- Strong pseudoproduct identity $\psi(g) * \psi(h) = \psi(gh) * d(\psi(h))$ for all composable
$(g, h) \in \mathcal{G}_2$. -/
theorem pseudoproduct_eq {g h : G} (hgh : 𝒢.Comp g h) :
    hI2.pseudoproduct (ψ g) (ψ h) =
      hI2.pseudoproduct (ψ (𝒢.mul g h hgh)) (ℋ.dom (ψ h)) := by
  let _ : InverseSemigroup H := hI2.toInverseSemigroup
  have hmul_def : ∀ x y : H, x * y = hI2.pseudoproduct x y := fun _ _ ↦ rfl
  have hstar_def : ∀ x : H, star x = ℋ.inv x := fun _ ↦ rfl
  have hdom_eq : ℋ.dom (ψ h) = star (ψ h) * ψ h := by
    rw [hmul_def, hstar_def, hI2.pseudoproduct_eq_mul (ℋ.comp_inv_self (ψ h)), ℋ.mul_inv_self]
  have hle₁ : NaturalLE (ψ g * ψ h) (ψ (𝒢.mul g h hgh) * ℋ.dom (ψ h)) := by
    have h1 : NaturalLE (ψ g * ψ h) (ψ (𝒢.mul g h hgh)) :=
      hI2.naturalLE_toInverseSemigroup_iff.mpr (hψ.pseudoproduct_le hgh)
    have h2 : NaturalLE ((ψ g * ψ h) * (star (ψ h) * ψ h))
        (ψ (𝒢.mul g h hgh) * (star (ψ h) * ψ h)) :=
      h1.mul_mono (NaturalLE.refl _)
    have hassoc : (ψ g * ψ h) * (star (ψ h) * ψ h) = ψ g * ψ h := by
      rw [_root_.mul_assoc (ψ g), ← _root_.mul_assoc (ψ h), InverseSemigroup.mul_star_mul_self]
    rwa [hassoc, ← hdom_eq] at h2
  have hle₂ : NaturalLE (ψ (𝒢.mul g h hgh) * ℋ.dom (ψ h)) (ψ g * ψ h) := by
    have hcomp' : 𝒢.Comp (𝒢.mul g h hgh) (𝒢.inv h) :=
      𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_mul hgh).trans (𝒢.ran_inv h).symm)
    have hprod_g : 𝒢.mul (𝒢.mul g h hgh) (𝒢.inv h) hcomp' = g := by
      have hassoc := 𝒢.mul_assoc hgh (𝒢.comp_self_inv h)
      have hid : 𝒢.mul g (𝒢.mul h (𝒢.inv h) (𝒢.comp_self_inv h))
          (𝒢.comp_mul_right hgh (𝒢.comp_self_inv h)) = g := by
        rw [𝒢.mul_eq_iff, 𝒢.mul_self_inv, ← 𝒢.comp_iff_dom_eq_ran.mp hgh, 𝒢.mul?_dom]
      exact hassoc.symm.trans hid
    have h1 : NaturalLE (ψ (𝒢.mul g h hgh) * star (ψ h)) (ψ g) := by
      have hle_raw := hψ.pseudoproduct_le hcomp'
      rw [hprod_g, ← hψ.inv_map h] at hle_raw
      exact hI2.naturalLE_toInverseSemigroup_iff.mpr hle_raw
    have h2 : NaturalLE ((ψ (𝒢.mul g h hgh) * star (ψ h)) * ψ h) (ψ g * ψ h) :=
      h1.mul_mono (NaturalLE.refl (ψ h))
    rwa [_root_.mul_assoc, ← hdom_eq] at h2
  exact NaturalLE.antisymm hle₁ hle₂

end Properties

end IsInductiveGroupoidPremorphism

/-! ### 2. Gould–Hollings Strong Inductive Groupoid Premorphisms -/

/-- Gould–Hollings strong inductive groupoid premorphism: an inductive groupoid premorphism
$\psi : \mathcal{G} \to \mathcal{H}$ additionally satisfying the restriction-meet compatibility
$d(\psi(g \mid (e \wedge d(g)))) = \psi(e) \wedge d(\psi(g))$ for all $e \in \mathcal{G}_0$ and
$g \in \mathcal{G}$. -/
@[expose] def IsStrongInductiveGroupoidPremorphism {G : Type u} {H : Type v}
    {𝒢 : PartialGroupoid G} [PartialOrder G] (hI1 : 𝒢.IsInductiveGroupoid)
    {ℋ : PartialGroupoid H} [PartialOrder H] (hI2 : ℋ.IsInductiveGroupoid)
    (ψ : G → H) : Prop :=
  ∃ hψ : IsInductiveGroupoidPremorphism hI1 hI2 ψ,
    ∀ (g e : G) (he : 𝒢.IsIdentity e),
      ℋ.dom (ψ (hI1.toIsOrderedGroupoid.restrict g
        (hI1.idemInf e (𝒢.dom g) he (𝒢.isIdentity_dom g))
        (hI1.idemInf_isIdentity e (𝒢.dom g) he (𝒢.isIdentity_dom g))
        (hI1.idemInf_le_right e (𝒢.dom g) he (𝒢.isIdentity_dom g)))) =
      hI2.idemInf (ψ e) (ℋ.dom (ψ g)) (hψ.map_isIdentity he) (ℋ.isIdentity_dom (ψ g))

namespace IsStrongInductiveGroupoidPremorphism

variable {G : Type u} {H : Type v}
  {𝒢 : PartialGroupoid G} [PartialOrder G] {hI1 : 𝒢.IsInductiveGroupoid}
  {ℋ : PartialGroupoid H} [PartialOrder H] {hI2 : ℋ.IsInductiveGroupoid}
  {ψ : G → H} (hψ : IsStrongInductiveGroupoidPremorphism hI1 hI2 ψ)

include hψ

lemma toIsInductiveGroupoidPremorphism : IsInductiveGroupoidPremorphism hI1 hI2 ψ := hψ.1

/-- Preservation of binary identity meets: $\psi(e \wedge f) = \psi(e) \wedge \psi(f)$. -/
theorem map_idemInf {e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f) :
    ψ (hI1.idemInf e f he hf) =
      hI2.idemInf (ψ e) (ψ f)
        (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity he)
        (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity hf) := by
  have h1 := hψ.2 f e he
  have hdom_f : 𝒢.dom f = f := 𝒢.dom_eq_of_isIdentity hf
  have hdom_ψf : ℋ.dom (ψ f) = ψ f :=
    ℋ.dom_eq_of_isIdentity (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity hf)
  have hinf_eq : hI1.idemInf e (𝒢.dom f) he (𝒢.isIdentity_dom f) = hI1.idemInf e f he hf :=
    hI1.idemInf_unique he hf
      (hI1.idemInf_le_left e (𝒢.dom f) he (𝒢.isIdentity_dom f))
      ((hI1.idemInf_le_right e (𝒢.dom f) he (𝒢.isIdentity_dom f)).trans_eq hdom_f)
      fun _ _ hue huf ↦ hI1.le_idemInf he (𝒢.isIdentity_dom f) hue (huf.trans_eq hdom_f.symm)
  have hrest_eq : hI1.toIsOrderedGroupoid.restrict f
      (hI1.idemInf e (𝒢.dom f) he (𝒢.isIdentity_dom f))
      (hI1.idemInf_isIdentity e (𝒢.dom f) he (𝒢.isIdentity_dom f))
      (hI1.idemInf_le_right e (𝒢.dom f) he (𝒢.isIdentity_dom f)) =
      hI1.idemInf e f he hf :=
    (hI1.toIsOrderedGroupoid.restrict_of_isIdentity hf
      (hI1.idemInf_isIdentity e (𝒢.dom f) he (𝒢.isIdentity_dom f)) _).trans hinf_eq
  rw [hrest_eq,
    ℋ.dom_eq_of_isIdentity (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity
      (hI1.idemInf_isIdentity e f he hf))] at h1
  refine h1.trans (hI2.idemInf_unique
    (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity he)
    (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity hf)
    (hI2.idemInf_le_left _ _ _ _)
    ((hI2.idemInf_le_right _ _ _ _).trans_eq hdom_ψf) fun u _ hue huf ↦ ?_)
  exact hI2.le_idemInf (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity he)
    (ℋ.isIdentity_dom (ψ f)) hue (huf.trans_eq hdom_ψf.symm)

/-- Restriction-domain formula: for $e \in \mathcal{G}_0$ with $e \le d(g)$,
$d(\psi(g \mid e)) = \psi(e) \wedge d(\psi(g))$. -/
theorem dom_restrict_eq {g e : G} (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom g) :
    ℋ.dom (ψ (hI1.toIsOrderedGroupoid.restrict g e he hle)) =
      hI2.idemInf (ψ e) (ℋ.dom (ψ g))
        (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity he)
        (ℋ.isIdentity_dom (ψ g)) := by
  have hinf := hI1.idemInf_eq_left_of_le he (𝒢.isIdentity_dom g) hle
  have hcongr := hI1.toIsOrderedGroupoid.restrict_congr hinf
    (hI1.idemInf_isIdentity e (𝒢.dom g) he (𝒢.isIdentity_dom g))
    (hI1.idemInf_le_right e (𝒢.dom g) he (𝒢.isIdentity_dom g)) he hle
  rw [← hcongr]
  exact hψ.2 g e he

/-- Corestriction-range formula: for $e \in \mathcal{G}_0$ with $e \le r(g)$,
$r(\psi(e \mid g)) = \psi(e) \wedge r(\psi(g))$. -/
theorem ran_corestrict_eq {g e : G} (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran g) :
    ℋ.ran (ψ (hI1.toIsOrderedGroupoid.corestrict g e he hle)) =
      hI2.idemInf (ψ e) (ℋ.ran (ψ g))
        (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity he)
        (ℋ.isIdentity_ran (ψ g)) := by
  have hcorest : hI1.toIsOrderedGroupoid.corestrict g e he hle =
      𝒢.inv (hI1.toIsOrderedGroupoid.restrict (𝒢.inv g) e he (by rw [𝒢.dom_inv]; exact hle)) :=
    rfl
  rw [hcorest, hψ.toIsInductiveGroupoidPremorphism.map_inv, ℋ.ran_inv,
    hψ.dom_restrict_eq he (by rw [𝒢.dom_inv]; exact hle)]
  have hdom_inv : ℋ.dom (ψ (𝒢.inv g)) = ℋ.ran (ψ g) := by
    rw [hψ.toIsInductiveGroupoidPremorphism.map_inv, ℋ.dom_inv]
  refine hI2.idemInf_unique
    (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity he)
    (ℋ.isIdentity_ran (ψ g))
    (hI2.idemInf_le_left _ _ _ _)
    ((hI2.idemInf_le_right _ _ _ _).trans_eq hdom_inv) fun u _ hue hur ↦ ?_
  exact hI2.le_idemInf
    (hψ.toIsInductiveGroupoidPremorphism.map_isIdentity he)
    (ℋ.isIdentity_dom (ψ (𝒢.inv g))) hue (hur.trans_eq hdom_inv.symm)

end IsStrongInductiveGroupoidPremorphism

/-- Every inductive groupoid homomorphism is an inductive groupoid premorphism. -/
theorem isInductiveGroupoidPremorphism_of_isInductiveHom
    {G : Type u} {H : Type v}
    {𝒢 : PartialGroupoid G} [PartialOrder G] {hI1 : 𝒢.IsInductiveGroupoid}
    {ℋ : PartialGroupoid H} [PartialOrder H] {hI2 : ℋ.IsInductiveGroupoid}
    {φ : G → H} (hφ : 𝒢.IsInductiveHom ℋ hI1 hI2 φ) :
    IsInductiveGroupoidPremorphism hI1 hI2 φ :=
  ⟨fun g h hgh ↦ by
    rw [← (isInductiveHom_iff_map_pseudoproduct hI1 hI2).mp hφ g h,
      hI1.pseudoproduct_eq_mul hgh],
   fun g ↦ (hφ.1.1.map_inv g).symm,
   hφ.1.2⟩

/-- Every inductive groupoid homomorphism is a strong inductive groupoid premorphism. -/
theorem isStrongInductiveGroupoidPremorphism_of_isInductiveHom
    {G : Type u} {H : Type v}
    {𝒢 : PartialGroupoid G} [PartialOrder G] {hI1 : 𝒢.IsInductiveGroupoid}
    {ℋ : PartialGroupoid H} [PartialOrder H] {hI2 : ℋ.IsInductiveGroupoid}
    {φ : G → H} (hφ : 𝒢.IsInductiveHom ℋ hI1 hI2 φ) :
    IsStrongInductiveGroupoidPremorphism hI1 hI2 φ :=
  ⟨isInductiveGroupoidPremorphism_of_isInductiveHom hφ, fun g e he ↦ by
    rw [IsOrderedHom.map_restrict hI1.toIsOrderedGroupoid hI2.toIsOrderedGroupoid hφ.1,
      hI2.toIsOrderedGroupoid.dom_restrict, IsInductiveHom.map_idemInf hφ he (𝒢.isIdentity_dom g)]
    refine hI2.idemInf_unique _ (ℋ.isIdentity_dom (φ g))
      (hI2.idemInf_le_left _ _ _ _)
      ((hI2.idemInf_le_right _ _ _ _).trans_eq (hφ.1.1.map_dom g)) fun u _ hue hud ↦ ?_
    exact hI2.le_idemInf _ _ hue (hud.trans_eq (hφ.1.1.map_dom g).symm)⟩

/-! ### 3. Inverse Semigroup Premorphisms -/

/-- A map $\psi : S \to T$ between inverse semigroups is an *inverse semigroup premorphism* if
$\psi(s)\psi(t) \preceq \psi(st)$, $\psi(s)^{-1} = \psi(s^{-1})$, and $s \preceq t \implies
\psi(s) \preceq \psi(t)$, coinciding with `InverseSemigroup.IsStrongPremorphism`. -/
abbrev IsInverseSemigroupPremorphism {S : Type u} {T : Type v}
    [InverseSemigroup S] [InverseSemigroup T] (ψ : S → T) : Prop :=
  InverseSemigroup.IsStrongPremorphism ψ

lemma isInverseSemigroupPremorphism_def {S : Type u} {T : Type v}
    [InverseSemigroup S] [InverseSemigroup T] (ψ : S → T) :
    IsInverseSemigroupPremorphism ψ = InverseSemigroup.IsStrongPremorphism ψ := rfl

theorem isInverseSemigroupPremorphism_iff {S : Type u} {T : Type v}
    [InverseSemigroup S] [InverseSemigroup T] {ψ : S → T} :
    IsInverseSemigroupPremorphism ψ ↔
      (∀ s : S, ψ (star s) = star (ψ s)) ∧
      (∀ s t : S, NaturalLE (ψ s * ψ t) (ψ (s * t))) ∧
      (∀ s t : S, NaturalLE s t → NaturalLE (ψ s) (ψ t)) :=
  ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-! ### 4. Ehresmann–Schein–Nambooripad (ESN) Equivalence -/

/-- Equivalence between inverse semigroup homomorphisms $S \to_{\mathrm{n}*} T$ and inductive
groupoid homomorphisms $\mathcal{G}(S) \to \mathcal{G}(T)$ (Lawson 1998, Theorem 4.1.8). -/
def esn_hom_equiv (S : Type u) (T : Type v) [InverseSemigroup S] [InverseSemigroup T] :
    (S →ₙ* T) ≃ {φ : S → T //
      @IsInductiveHom S T (ofInverseSemigroup S) (naturalPartialOrder S)
        (ofInverseSemigroup T) (naturalPartialOrder T)
        (ofInverseSemigroup_isInductiveGroupoid S) (ofInverseSemigroup_isInductiveGroupoid T) φ} :=
  CategoryTheory.PartialGroupoid.mulHomEquivInductiveHom S T

/-- Equivalence between inverse semigroup premorphisms and strong inductive groupoid premorphisms
for arbitrary compatible partial orders on `S` and `T` (Hollings 2010, Theorem 6.1). -/
def esn_premorphism_equiv_of_le {S : Type u} {T : Type v}
    [InverseSemigroup S] [PartialOrder S] (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b)
    [InverseSemigroup T] [PartialOrder T] (hT : ∀ a b : T, a ≤ b ↔ NaturalLE a b) :
    {ψ : S → T // IsInverseSemigroupPremorphism ψ} ≃
      {ψ : S → T // IsStrongInductiveGroupoidPremorphism
        (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)
        (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hT) ψ} where
  toFun ψ := by
    refine ⟨ψ.1, ⟨⟨fun g h hgh ↦ ?_, fun g ↦ ?_, fun a b hab ↦ ?_⟩, fun g e he ↦ ?_⟩⟩
    · rw [ofInverseSemigroup_pseudoproduct_eq hT, ofInverseSemigroup_mul, hT]
      exact ψ.2.1.mul_le g h
    · rw [ofInverseSemigroup_inv, ofInverseSemigroup_inv, ψ.2.1.map_star g]
    · rw [hT]
      exact ψ.2.mono ((hS a b).mp hab)
    · have he_idem : e ∈ idempotents S := ofInverseSemigroup_isIdentity_iff.mp he
      have hψe_idem : ψ.1 e ∈ idempotents T := ψ.2.1.map_mem_idempotents he_idem
      have hinf_S : (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).idemInf e
          ((ofInverseSemigroup S).dom g) he ((ofInverseSemigroup S).isIdentity_dom g) =
          e * (star g * g) := by
        rw [ofInverseSemigroup_idemInf_eq hS, ofInverseSemigroup_dom]
      have hrest :
          (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).toIsOrderedGroupoid.restrict
          g (e * (star g * g))
          (ofInverseSemigroup_isIdentity_iff.mpr
            (mul_mem_idempotents he_idem (star_mul_self_mem_idempotents g)))
          ((hS _ _).mpr (naturalLE_iff.mpr ((exists_idempotent_mul_iff (e * (star g * g))
            ((ofInverseSemigroup S).dom g)).mp
            ⟨e, he_idem, by rw [ofInverseSemigroup_dom]⟩))) = g * e := by
        rw [ofInverseSemigroup_restrict_eq hS]
        calc g * (e * (star g * g))
            = g * ((star g * g) * e) := by
                rw [InverseSemigroup.comm_of_idempotent he_idem (star_mul_self_mem_idempotents g)]
          _ = (g * star g * g) * e := by simp only [_root_.mul_assoc]
          _ = g * e := by rw [InverseSemigroup.mul_star_mul_self]
      have hrest_congr :
          (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).toIsOrderedGroupoid.restrict g
            ((ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).idemInf e
              ((ofInverseSemigroup S).dom g) he ((ofInverseSemigroup S).isIdentity_dom g))
            ((ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).idemInf_isIdentity _ _ _ _)
            ((ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).idemInf_le_right _ _ _ _) =
          g * e :=
        ((ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).toIsOrderedGroupoid.restrict_congr
          hinf_S _ _ _ _).trans hrest
      have hidem_mul : ψ.1 (g * e) = ψ.1 g * ψ.1 e := by
        have hidem := ((ψ.2.1.mono_tfae).out 1 2).mp (fun _ _ h ↦ ψ.2.mono h)
        have h1 := hidem e he_idem (star g)
        have h2 := congrArg star h1
        simpa only [star_mul, star_star, star_eq_self_of_mem_idempotents he_idem,
          ← ψ.2.1.map_star] using h2
      rw [hrest_congr, hidem_mul, ofInverseSemigroup_dom, ofInverseSemigroup_idemInf_eq hT,
        ofInverseSemigroup_dom, star_mul, star_eq_self_of_mem_idempotents hψe_idem]
      calc ψ.1 e * star (ψ.1 g) * (ψ.1 g * ψ.1 e)
          = ψ.1 e * ((star (ψ.1 g) * ψ.1 g) * ψ.1 e) := by simp only [_root_.mul_assoc]
        _ = ψ.1 e * (ψ.1 e * (star (ψ.1 g) * ψ.1 g)) := by
              rw [InverseSemigroup.comm_of_idempotent
                (star_mul_self_mem_idempotents (ψ.1 g)) hψe_idem]
        _ = (ψ.1 e * ψ.1 e) * (star (ψ.1 g) * ψ.1 g) := by simp only [_root_.mul_assoc]
        _ = ψ.1 e * (star (ψ.1 g) * ψ.1 g) := by rw [mem_idempotents_iff.mp hψe_idem]
  invFun ψ := by
    refine ⟨ψ.1, ⟨⟨fun s ↦ ?_, fun s t ↦ ?_⟩, fun s t hst ↦ ?_⟩⟩
    · have h := (ψ.2.1.2.1 s).symm
      rwa [ofInverseSemigroup_inv, ofInverseSemigroup_inv] at h
    · let e := (star s * s) * (t * star t)
      have he_idem : e ∈ idempotents S :=
        mul_mem_idempotents (star_mul_self_mem_idempotents s) (mul_star_self_mem_idempotents t)
      have he_id : (ofInverseSemigroup S).IsIdentity e :=
        ofInverseSemigroup_isIdentity_iff.mpr he_idem
      have he_dom_s : e ≤ (ofInverseSemigroup S).dom s := by
        rw [hS, ofInverseSemigroup_dom]
        exact naturalLE_iff.mpr ((exists_mul_idempotent_iff e (star s * s)).mp
          ⟨t * star t, mul_star_self_mem_idempotents t, rfl⟩)
      have he_ran_t : e ≤ (ofInverseSemigroup S).ran t := by
        rw [hS, ofInverseSemigroup_ran]
        exact naturalLE_iff.mpr ((exists_idempotent_mul_iff e (t * star t)).mp
          ⟨star s * s, star_mul_self_mem_idempotents s, rfl⟩)
      let s' := (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).toIsOrderedGroupoid.restrict
        s e he_id he_dom_s
      let t' := (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).toIsOrderedGroupoid.corestrict
        t e he_id he_ran_t
      have hs'_eq : s' = s * e := ofInverseSemigroup_restrict_eq hS s e he_id he_dom_s
      have ht'_eq : t' = e * t := ofInverseSemigroup_corestrict_eq hS t e he_id he_ran_t
      have hs't'_comp : (ofInverseSemigroup S).Comp s' t' :=
        (ofInverseSemigroup S).comp_iff_dom_eq_ran.mpr
          (((ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).toIsOrderedGroupoid.dom_restrict
            s e he_id he_dom_s).trans
          ((ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).toIsOrderedGroupoid.ran_corestrict
            t e he_id he_ran_t).symm)
      have hs't'_mul : (ofInverseSemigroup S).mul s' t' hs't'_comp = s * t := by
        rw [ofInverseSemigroup_mul, hs'_eq, ht'_eq]
        calc (s * e) * (e * t)
            = s * ((e * e) * t) := by simp only [_root_.mul_assoc]
          _ = s * (e * t) := by rw [mem_idempotents_iff.mp he_idem]
          _ = (s * star s * s) * (t * star t * t) := by simp only [e, _root_.mul_assoc]
          _ = s * t := by
                rw [InverseSemigroup.mul_star_mul_self, InverseSemigroup.mul_star_mul_self]
      have hψ_s't' : NaturalLE (ψ.1 s' * ψ.1 t') (ψ.1 (s * t)) := by
        have h1 := (hT _ _).mp (ψ.2.1.1 hs't'_comp)
        rwa [ofInverseSemigroup_pseudoproduct_eq hT, hs't'_mul] at h1
      have hψe_eq : ψ.1 e = ψ.1 (star s * s) * ψ.1 (t * star t) := by
        have hinf_eq : (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).idemInf
            (star s * s) (t * star t)
            (ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
            (ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents t)) = e :=
          ofInverseSemigroup_idemInf_eq hS (star s * s) (t * star t) _ _
        have hmap := ψ.2.map_idemInf
          (ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
          (ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents t))
        simp only [hinf_eq, ofInverseSemigroup_idemInf_eq hT] at hmap
        exact hmap
      have hdom_ψs' : star (ψ.1 s') * ψ.1 s' = ψ.1 e * (star (ψ.1 s) * ψ.1 s) := by
        have h1 := ψ.2.dom_restrict_eq he_id he_dom_s
        simp only [ofInverseSemigroup_dom, ofInverseSemigroup_idemInf_eq hT] at h1
        exact h1
      have hran_ψt' : ψ.1 t' * star (ψ.1 t') = ψ.1 e * (ψ.1 t * star (ψ.1 t)) := by
        have h1 := ψ.2.ran_corestrict_eq he_id he_ran_t
        simp only [ofInverseSemigroup_ran, ofInverseSemigroup_idemInf_eq hT] at h1
        exact h1
      let f := (star (ψ.1 s) * ψ.1 s) * (ψ.1 t * star (ψ.1 t))
      have hf_idem : f ∈ idempotents T :=
        mul_mem_idempotents (star_mul_self_mem_idempotents (ψ.1 s))
          (mul_star_self_mem_idempotents (ψ.1 t))
      have hψ_dom_le : NaturalLE (star (ψ.1 s) * ψ.1 s) (ψ.1 (star s * s)) := by
        have h1 := (hT _ _).mp (ψ.2.1.dom_le s)
        rwa [ofInverseSemigroup_dom, ofInverseSemigroup_dom] at h1
      have hψ_ran_le : NaturalLE (ψ.1 t * star (ψ.1 t)) (ψ.1 (t * star t)) := by
        have h1 := (hT _ _).mp (ψ.2.1.ran_le t)
        rwa [ofInverseSemigroup_ran, ofInverseSemigroup_ran] at h1
      have hf_le_ψe : NaturalLE f (ψ.1 e) := by
        rw [hψe_eq]
        exact hψ_dom_le.mul_mono hψ_ran_le
      have hψe_idem : ψ.1 e ∈ idempotents T :=
        ofInverseSemigroup_isIdentity_iff.mp (ψ.2.1.map_isIdentity he_id)
      have hf_eq_f_ψe : f = f * ψ.1 e := by
        have h1 := naturalLE_iff.mp hf_le_ψe
        rw [star_eq_self_of_mem_idempotents hf_idem, _root_.mul_assoc,
          mem_idempotents_iff.mp hf_idem,
          InverseSemigroup.comm_of_idempotent hψe_idem hf_idem] at h1
        exact h1
      have hψs'_le : NaturalLE (ψ.1 s') (ψ.1 s) :=
        (hT _ _).mp (ψ.2.1.2.2
          ((ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).toIsOrderedGroupoid.restrict_le
            s e he_id he_dom_s))
      have hψt'_le : NaturalLE (ψ.1 t') (ψ.1 t) :=
        (hT _ _).mp (ψ.2.1.2.2
          ((ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS).toIsOrderedGroupoid.corestrict_le
            t e he_id he_ran_t))
      have hs'_fix : ψ.1 s' = ψ.1 s * (star (ψ.1 s') * ψ.1 s') :=
        (naturalLE_iff.mp hψs'_le).trans (_root_.mul_assoc _ _ _)
      have ht'_fix : ψ.1 t' = (ψ.1 t' * star (ψ.1 t')) * ψ.1 t := by
        obtain ⟨u, hu_idem, hu_eq⟩ := (exists_idempotent_mul_iff (ψ.1 t') (ψ.1 t)).mpr
          (naturalLE_iff.mp hψt'_le)
        rw [hu_eq, star_mul, star_eq_self_of_mem_idempotents hu_idem]
        have hu_comm : u * (ψ.1 t * star (ψ.1 t)) = (ψ.1 t * star (ψ.1 t)) * u :=
          InverseSemigroup.comm_of_idempotent hu_idem (mul_star_self_mem_idempotents (ψ.1 t))
        calc u * ψ.1 t
            = (u * (ψ.1 t * star (ψ.1 t))) * ψ.1 t := by
                rw [_root_.mul_assoc, InverseSemigroup.mul_star_mul_self]
          _ = ((ψ.1 t * star (ψ.1 t)) * u) * ψ.1 t := by rw [hu_comm]
          _ = ((u * (ψ.1 t * star (ψ.1 t))) * u) * ψ.1 t := by
                conv_lhs =>
                  rw [← mem_idempotents_iff.mp hu_idem,
                    ← _root_.mul_assoc (ψ.1 t * star (ψ.1 t)) u u, ← hu_comm]
          _ = u * ψ.1 t * (star (ψ.1 t) * u) * ψ.1 t := by simp only [_root_.mul_assoc]
      have hsf_le : NaturalLE (ψ.1 s * f) (ψ.1 s') := by
        have hsf_eq : ψ.1 s * f = ψ.1 s' * (ψ.1 t * star (ψ.1 t)) := by
          calc ψ.1 s * f
              = ψ.1 s * (f * ψ.1 e) := by rw [← hf_eq_f_ψe]
            _ = ψ.1 s * (ψ.1 e * f) := by
                  rw [InverseSemigroup.comm_of_idempotent hf_idem hψe_idem]
            _ = (ψ.1 s * (ψ.1 e * (star (ψ.1 s) * ψ.1 s))) * (ψ.1 t * star (ψ.1 t)) := by
                  simp only [f, _root_.mul_assoc]
            _ = ψ.1 s' * (ψ.1 t * star (ψ.1 t)) := by rw [← hdom_ψs', ← hs'_fix]
        rw [hsf_eq]
        exact naturalLE_iff.mpr ((exists_mul_idempotent_iff
          (ψ.1 s' * (ψ.1 t * star (ψ.1 t))) (ψ.1 s')).mp
          ⟨ψ.1 t * star (ψ.1 t), mul_star_self_mem_idempotents (ψ.1 t), rfl⟩)
      have hft_le : NaturalLE (f * ψ.1 t) (ψ.1 t') := by
        have hft_eq : f * ψ.1 t = (star (ψ.1 s) * ψ.1 s) * ψ.1 t' := by
          calc f * ψ.1 t
              = (f * ψ.1 e) * ψ.1 t := by rw [← hf_eq_f_ψe]
            _ = (star (ψ.1 s) * ψ.1 s) * ((ψ.1 t * star (ψ.1 t)) * ψ.1 e) * ψ.1 t := by
                  simp only [f, _root_.mul_assoc]
            _ = (star (ψ.1 s) * ψ.1 s) * (ψ.1 e * (ψ.1 t * star (ψ.1 t))) * ψ.1 t := by
                  rw [InverseSemigroup.comm_of_idempotent
                    (mul_star_self_mem_idempotents (ψ.1 t)) hψe_idem]
            _ = (star (ψ.1 s) * ψ.1 s) * ψ.1 t' := by
                  rw [← hran_ψt', _root_.mul_assoc, ← ht'_fix]
        rw [hft_eq]
        exact naturalLE_iff.mpr ((exists_idempotent_mul_iff
          ((star (ψ.1 s) * ψ.1 s) * ψ.1 t') (ψ.1 t')).mp
          ⟨star (ψ.1 s) * ψ.1 s, star_mul_self_mem_idempotents (ψ.1 s), rfl⟩)
      have hst_split : ψ.1 s * ψ.1 t = (ψ.1 s * f) * (f * ψ.1 t) := by
        calc ψ.1 s * ψ.1 t
            = (ψ.1 s * star (ψ.1 s) * ψ.1 s) * (ψ.1 t * star (ψ.1 t) * ψ.1 t) := by
                rw [InverseSemigroup.mul_star_mul_self, InverseSemigroup.mul_star_mul_self]
          _ = ψ.1 s * ((star (ψ.1 s) * ψ.1 s) * (ψ.1 t * star (ψ.1 t))) * ψ.1 t := by
                simp only [_root_.mul_assoc]
          _ = ψ.1 s * (f * f) * ψ.1 t := by rw [mem_idempotents_iff.mp hf_idem]
          _ = (ψ.1 s * f) * (f * ψ.1 t) := by simp only [_root_.mul_assoc]
      exact (hst_split ▸ hsf_le.mul_mono hft_le).trans hψ_s't'
    · exact (hT _ _).mp (ψ.2.1.2.2 ((hS s t).mpr hst))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit equivalence between inverse semigroup premorphisms $S \to T$ and strong inductive
groupoid premorphisms $\mathcal{G}(S) \to \mathcal{G}(T)$ under the natural partial orders
(Hollings 2010, Theorem 6.1). -/
def esn_premorphism_equiv (S : Type u) (T : Type v) [InverseSemigroup S] [InverseSemigroup T] :
    {ψ : S → T // IsInverseSemigroupPremorphism ψ} ≃
      {ψ : S → T //
        @IsStrongInductiveGroupoidPremorphism S T (ofInverseSemigroup S) (naturalPartialOrder S)
          (ofInverseSemigroup_isInductiveGroupoid S)
          (ofInverseSemigroup T) (naturalPartialOrder T)
          (ofInverseSemigroup_isInductiveGroupoid T) ψ} :=
  @esn_premorphism_equiv_of_le S T _ (naturalPartialOrder S) (fun _ _ ↦ Iff.rfl)
    _ (naturalPartialOrder T) (fun _ _ ↦ Iff.rfl)

/-- Under ESN, an inverse semigroup premorphism $\psi : S \to T$ is a semigroup homomorphism if
and only if the associated inductive groupoid premorphism is an inductive functor. -/
theorem esn_premorphism_isInductiveHom_iff {S : Type u} {T : Type v}
    [InverseSemigroup S] [InverseSemigroup T] {ψ : S → T} :
    (∀ x y : S, ψ (x * y) = ψ x * ψ y) ↔
      @IsInductiveHom S T (ofInverseSemigroup S) (naturalPartialOrder S)
        (ofInverseSemigroup T) (naturalPartialOrder T)
        (ofInverseSemigroup_isInductiveGroupoid S)
        (ofInverseSemigroup_isInductiveGroupoid T) ψ :=
  @isMulHom_iff_isInductiveHom S T _ (naturalPartialOrder S) (fun _ _ ↦ Iff.rfl)
    _ (naturalPartialOrder T) (fun _ _ ↦ Iff.rfl) ψ

/-! ### 5. Counterexample Without Gould–Hollings Restriction Compatibility and Non-Vacuity -/

private inductive CounterexampleSemigroup : Type
  | zero | e1 | e12 | f1 | f12 | g | g' | ginv | g'inv
  deriving DecidableEq

private instance instFintypeCounterexampleSemigroup : Fintype CounterexampleSemigroup :=
  ⟨{.zero, .e1, .e12, .f1, .f12, .g, .g', .ginv, .g'inv}, fun x ↦ by cases x <;> simp⟩

private def CounterexampleSemigroup.mul :
    CounterexampleSemigroup → CounterexampleSemigroup → CounterexampleSemigroup
  | .e1, .e1 => .e1
  | .e1, .e12 => .e1
  | .e12, .e1 => .e1
  | .e12, .e12 => .e12
  | .f1, .f1 => .f1
  | .f1, .f12 => .f1
  | .f12, .f1 => .f1
  | .f12, .f12 => .f12
  | .f1, .g => .g'
  | .f1, .g' => .g'
  | .f12, .g => .g
  | .f12, .g' => .g'
  | .g, .e1 => .g'
  | .g, .e12 => .g
  | .g', .e1 => .g'
  | .g', .e12 => .g'
  | .e1, .ginv => .g'inv
  | .e1, .g'inv => .g'inv
  | .e12, .ginv => .ginv
  | .e12, .g'inv => .g'inv
  | .ginv, .f1 => .g'inv
  | .ginv, .f12 => .ginv
  | .g'inv, .f1 => .g'inv
  | .g'inv, .f12 => .g'inv
  | .ginv, .g => .e12
  | .ginv, .g' => .e1
  | .g'inv, .g => .e1
  | .g'inv, .g' => .e1
  | .g, .ginv => .f12
  | .g, .g'inv => .f1
  | .g', .ginv => .f1
  | .g', .g'inv => .f1
  | _, _ => .zero

private def CounterexampleSemigroup.star : CounterexampleSemigroup → CounterexampleSemigroup
  | .g => .ginv
  | .ginv => .g
  | .g' => .g'inv
  | .g'inv => .g'
  | x => x

private instance : InverseSemigroup CounterexampleSemigroup where
  mul := CounterexampleSemigroup.mul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> decide
  star := CounterexampleSemigroup.star
  star_involutive a := by cases a <;> decide
  star_mul a b := by cases a <;> cases b <;> decide
  mul_star_mul_self a := by cases a <;> decide
  comm_of_idempotent {e f} he hf := by cases e <;> cases f <;> revert he hf <;> decide

private def counterexamplePsi : CounterexampleSemigroup → CounterexampleSemigroup
  | .g => .g'
  | .ginv => .g'inv
  | .g' => .zero
  | .g'inv => .zero
  | x => x

/-- Counterexample showing that conditions `(i)–(iii)` of `IsInductiveGroupoidPremorphism` alone
do not imply the restriction-domain identity $d(\psi(g \mid e)) = \psi(e) \wedge d(\psi(g))$: on
the 9-element inverse semigroup `CounterexampleSemigroup`, sending $g \mapsto g'$,
$g^{-1} \mapsto (g')^{-1}$, $g', (g')^{-1} \mapsto 0$, and fixing all idempotents satisfies
`IsInductiveGroupoidPremorphism`, yet $d(\psi(g \mid e_1)) = 0 \ne e_1 = \psi(e_1) \wedge
d(\psi(g))$. -/
theorem exists_inductiveGroupoidPremorphism_not_dom_restrict_eq :
    ∃ (G : Type) (𝒢 : PartialGroupoid G) (instPO : PartialOrder G) (hI : 𝒢.IsInductiveGroupoid)
      (ψ : G → G) (hψ : @IsInductiveGroupoidPremorphism G G 𝒢 instPO hI 𝒢 instPO hI ψ)
      (g e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom g),
      𝒢.dom (ψ (@IsOrderedGroupoid.restrict G 𝒢 instPO hI.toIsOrderedGroupoid g e he hle)) ≠
        @IsInductiveGroupoid.idemInf G 𝒢 instPO hI (ψ e) (𝒢.dom (ψ g))
          (hψ.map_isIdentity he) (𝒢.isIdentity_dom (ψ g)) := by
  let S := CounterexampleSemigroup
  let 𝒢 := ofInverseSemigroup S
  let instPO := naturalPartialOrder S
  let hI := ofInverseSemigroup_isInductiveGroupoid S
  have hle_iff : ∀ a b : S, @LE.le S instPO.toLE a b ↔ NaturalLE a b := fun _ _ ↦ Iff.rfl
  have hψ : @IsInductiveGroupoidPremorphism S S 𝒢 instPO hI 𝒢 instPO hI counterexamplePsi := by
    refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [ofInverseSemigroup_pseudoproduct_eq hle_iff, ofInverseSemigroup_mul, hle_iff,
        naturalLE_iff]
      have hcomp : star a * a = b * star b := ofInverseSemigroup_comp_iff.mp hab
      cases a <;> cases b <;> revert hcomp <;> decide
    · rw [ofInverseSemigroup_inv, ofInverseSemigroup_inv]
      cases a <;> decide
    · rw [hle_iff, naturalLE_iff] at hab ⊢
      cases a <;> cases b <;> revert hab <;> decide
  have he : 𝒢.IsIdentity CounterexampleSemigroup.e1 :=
    ofInverseSemigroup_isIdentity_iff.mpr (mem_idempotents_iff.mpr (by decide))
  have hle : @LE.le S instPO.toLE CounterexampleSemigroup.e1
      (𝒢.dom CounterexampleSemigroup.g) := by
    rw [hle_iff, naturalLE_iff, ofInverseSemigroup_dom]; decide
  refine ⟨S, 𝒢, instPO, hI, counterexamplePsi, hψ,
    CounterexampleSemigroup.g, CounterexampleSemigroup.e1, he, hle, ?_⟩
  have hrest : @IsOrderedGroupoid.restrict S 𝒢 instPO hI.toIsOrderedGroupoid
      CounterexampleSemigroup.g CounterexampleSemigroup.e1 he hle =
      CounterexampleSemigroup.g' :=
    (ofInverseSemigroup_restrict_eq hle_iff CounterexampleSemigroup.g
      CounterexampleSemigroup.e1 he hle).trans (by decide)
  have hinf : @IsInductiveGroupoid.idemInf S 𝒢 instPO hI
      (counterexamplePsi CounterexampleSemigroup.e1)
      (𝒢.dom (counterexamplePsi CounterexampleSemigroup.g))
      (hψ.map_isIdentity he) (𝒢.isIdentity_dom (counterexamplePsi CounterexampleSemigroup.g)) =
      counterexamplePsi CounterexampleSemigroup.e1 *
        𝒢.dom (counterexamplePsi CounterexampleSemigroup.g) :=
    ofInverseSemigroup_idemInf_eq hle_iff _ _ _ _
  rw [hrest, hinf, ofInverseSemigroup_dom, ofInverseSemigroup_dom]
  decide

private def strictStrongPsi : CounterexampleSemigroup → CounterexampleSemigroup
  | .g | .g' | .ginv | .g'inv => .zero
  | x => x

/-- Non-vacuity witness: there exist a finite nontrivial inductive groupoid $\mathcal{G}$ and a
map $\psi : \mathcal{G} \to \mathcal{G}$ satisfying `IsStrongInductiveGroupoidPremorphism` that is
not an inductive groupoid functor (`¬ IsInductiveHom`). -/
theorem nonvacuous_strongInductiveGroupoidPremorphism :
    ∃ (G : Type) (_ : Fintype G) (_ : Nontrivial G) (𝒢 : PartialGroupoid G)
      (instPO : PartialOrder G) (hI : 𝒢.IsInductiveGroupoid) (ψ : G → G),
      @IsStrongInductiveGroupoidPremorphism G G 𝒢 instPO hI 𝒢 instPO hI ψ ∧
      ¬ @IsInductiveHom G G 𝒢 instPO 𝒢 instPO hI hI ψ := by
  let S := CounterexampleSemigroup
  have hNontriv : Nontrivial S := ⟨⟨.zero, .e1, by decide⟩⟩
  have hIS : IsInverseSemigroupPremorphism strictStrongPsi := by
    rw [isInverseSemigroupPremorphism_iff]
    refine ⟨fun s ↦ by cases s <;> decide,
      fun s t ↦ by rw [naturalLE_iff]; cases s <;> cases t <;> decide,
      fun s t hst ↦ by rw [naturalLE_iff] at hst ⊢; cases s <;> cases t <;> revert hst <;> decide⟩
  refine ⟨S, inferInstance, hNontriv, ofInverseSemigroup S, naturalPartialOrder S,
    ofInverseSemigroup_isInductiveGroupoid S, strictStrongPsi,
    (esn_premorphism_equiv S S ⟨strictStrongPsi, hIS⟩).2, ?_⟩
  rw [← esn_premorphism_isInductiveHom_iff]
  intro hmul
  have hbad := hmul .g .ginv
  revert hbad; decide

end Papers.arxiv_2402_16758
