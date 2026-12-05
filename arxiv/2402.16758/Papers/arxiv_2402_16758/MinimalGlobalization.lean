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

public import Papers.arxiv_2402_16758.Uniqueness

/-!
# Minimal Ordered Globalizations: Necessity, Uniqueness, and Counterexample to Existence

Formalizes the sound results on minimal ordered globalizations in Section 4 of Lautenschlaeger
and Tamusiunas (`arXiv:2402.16758`), together with a standard-Lean-axioms disproof of the
existence direction of Theorem 4.7:
- **Necessity** (`isUnital_of_isMinimalGlobalization`): any preunital partial ordered action
  admitting a minimal globalization is unital.
- **Uniqueness up to equivalence** (`poActionEquiv_of_isMinimalGlobalization`): any two minimal
  globalizations of a preunital partial ordered action $\alpha$ of an ordered groupoid
  $\mathcal{G}$ on a ring $A$ are equivalent (`POActionEquiv`), generalizing Bagio–Paques
  Theorem 2.1 to ordered groupoids.
- **Refutation of universal minimal-globalization existence**
  (`not_forall_exists_isMinimalGlobalization_iff_isUnital`) and joint non-vacuity witness
  (`nonvacuous_minimalGlobalization_hypotheses`): on a 6-element finite inductive (hence
  pseudoassociative) groupoid acting on $\mathbb{Z}$, there exists a unital, preunital, strong,
  meet-preserving, pseudomultiplicative partial ordered action that admits no minimal
  globalization because monotonicity $B_e \subseteq B_f$ across $e < f$ conflicts with the strict
  range-equality condition $r(h) = f$ in `IsMinimalGlobalization`.

## Main declarations
- `Papers.arxiv_2402_16758.isUnital_of_isMinimalGlobalization`
- `Papers.arxiv_2402_16758.poActionEquiv_of_isMinimalGlobalization`
- `Papers.arxiv_2402_16758.not_forall_exists_isMinimalGlobalization_iff_isUnital`
- `Papers.arxiv_2402_16758.nonvacuous_minimalGlobalization_hypotheses`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Section 4, Theorem 4.7 (`\label{teounicglob}`, lines 508–666):
    - Sound necessity & uniqueness claims: `isUnital_of_isMinimalGlobalization`,
      `poActionEquiv_of_isMinimalGlobalization`.
    - Refuted existence claim: `not_forall_exists_isMinimalGlobalization_iff_isUnital`,
      `nonvacuous_minimalGlobalization_hypotheses`.

## Formalization Notes
- Theorem 4.7 (`\label{teounicglob}`, `main.tex:508–510`) asserts that every preunital, strong
  P.O. action of a pseudoassociative groupoid $\mathcal{G}$ on a ring $A$ admits a minimal
  globalization if and only if $\alpha$ is unital. In the proof (`main.tex:540–581`), condition
  `(PO)` ($g \le h \implies B_g \subseteq B_h$) is not checked for the proposed minimal carrier
  $B_g = \sum_{r(h) = r(g)} \gamma_h(\psi_{d(h)}(A_{d(h)}))$. When $e < f$ in $\mathcal{G}_0$ and
  an arrow $k$ has $r(k) = e$ with $A_{d(k)} \neq 0$ while no arrow $h$ with $r(h) = f$ has
  $A_{d(h)} \neq 0$, any minimal globalization must satisfy $0 \neq B_e \subseteq B_f = 0$, a
  contradiction (`not_forall_exists_isMinimalGlobalization_iff_isUnital`). Necessity and
  uniqueness up to `POActionEquiv` hold unconditionally; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

universe u v w₁ w₂

/-! ### 1. Necessity of Unitality for Minimal Globalizations -/

/-- If a preunital partial ordered action $\alpha$ of an ordered groupoid $\mathcal{G}$ admits a
minimal globalization, then $\alpha$ is unital. -/
theorem isUnital_of_isMinimalGlobalization {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    (hOG : 𝒢.IsOrderedGroupoid) {A : Type v} [NonUnitalRing A]
    {α : PartialOrderedAction 𝒢 A} (hp : α.IsPreunital)
    {B : Type w₁} [NonUnitalRing B] {β : PartialOrderedAction 𝒢 B}
    (hmin : IsMinimalGlobalization hOG α B β) : α.IsUnital :=
  isUnital_of_isGlobalization hOG hp hmin.toIsGlobalization

/-! ### 2. Uniqueness of Minimal Globalizations up to Equivalence -/

section UniquenessProof

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
  (hOG : 𝒢.IsOrderedGroupoid) {A : Type v} [NonUnitalRing A]
  {α : PartialOrderedAction 𝒢 A}

private lemma emb_val_congr {B : Type w₁} [NonUnitalRing B] {β : PartialOrderedAction 𝒢 B}
    (hglob : IsGlobalization hOG α B β) {e₁ e₂ : 𝒢.identities} (he : e₁ = e₂)
    {d₁ : α.carrier e₁.1} {d₂ : α.carrier e₂.1} (hd : d₁.1 = d₂.1) :
    (hglob.emb e₁ d₁).1 = (hglob.emb e₂ d₂).1 := by
  rcases e₁ with ⟨x₁, hx₁⟩; rcases e₂ with ⟨x₂, hx₂⟩
  have hx : x₁ = x₂ := congrArg Subtype.val he
  subst hx
  have hsub : d₁ = d₂ := Subtype.ext hd
  subst hsub; rfl

/-- Generator element $\beta_h(\varphi_{d(h)}(d)) \in B$ in a globalization. -/
noncomputable def globGenVal {B : Type w₁} [NonUnitalRing B] {β : PartialOrderedAction 𝒢 B}
    (hglob : IsGlobalization hOG α B β) (h : G) (d : α.carrier (𝒢.dom h)) : B :=
  β.actVal h (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1
    (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal h
      (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2)

private lemma globGenVal_mem_ran {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β)
    (h : G) (d : α.carrier (𝒢.dom h)) :
    globGenVal hOG hglob h d ∈ β.carrier (𝒢.ran h) := by
  have hm := β.actVal_mem h (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1
    (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal h
      (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2)
  rwa [hglob.isGlobal h] at hm

private lemma globGenVal_zero {B : Type w₁} [NonUnitalRing B] {β : PartialOrderedAction 𝒢 B}
    (hglob : IsGlobalization hOG α B β) (h : G) :
    globGenVal hOG hglob h 0 = 0 := by
  unfold globGenVal
  have hz : (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ 0).1 = 0 :=
    congrArg Subtype.val (map_zero (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩))
  exact (β.actVal_congr hz _ (β.carrier (𝒢.inv h)).zero_mem).trans (β.actVal_zero h)

private lemma globGenVal_add {B : Type w₁} [NonUnitalRing B] {β : PartialOrderedAction 𝒢 B}
    (hglob : IsGlobalization hOG α B β) (h : G) (d₁ d₂ : α.carrier (𝒢.dom h)) :
    globGenVal hOG hglob h (d₁ + d₂) =
      globGenVal hOG hglob h d₁ + globGenVal hOG hglob h d₂ := by
  unfold globGenVal
  have hadd : (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ (d₁ + d₂)).1 =
      (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d₁).1 +
        (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d₂).1 :=
    congrArg Subtype.val (map_add (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩) d₁ d₂)
  exact (β.actVal_congr hadd _ _).trans (β.actVal_add h _ _)

private lemma globGenVal_neg {B : Type w₁} [NonUnitalRing B] {β : PartialOrderedAction 𝒢 B}
    (hglob : IsGlobalization hOG α B β) (h : G) (d : α.carrier (𝒢.dom h)) :
    globGenVal hOG hglob h (-d) = -globGenVal hOG hglob h d := by
  unfold globGenVal
  have hneg : (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ (-d)).1 =
      -(hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 :=
    congrArg Subtype.val (map_neg (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩) d)
  exact (β.actVal_congr hneg _ _).trans (β.actVal_neg h _)

private lemma globGenVal_mul_same {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β)
    (h : G) (d₁ d₂ : α.carrier (𝒢.dom h)) :
    globGenVal hOG hglob h (d₁ * d₂) =
      globGenVal hOG hglob h d₁ * globGenVal hOG hglob h d₂ := by
  unfold globGenVal
  have hmul : (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ (d₁ * d₂)).1 =
      (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d₁).1 *
        (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d₂).1 :=
    congrArg Subtype.val (map_mul (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩) d₁ d₂)
  exact (β.actVal_congr hmul _ _).trans (β.actVal_mul h _ _)

private lemma globGenVal_injective {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (h : G) :
    Function.Injective (globGenVal hOG hglob h) := by
  intro d₁ d₂ heq
  unfold globGenVal at heq
  have hinj := β.actVal_injective h heq
  exact hglob.emb_injective ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ (Subtype.ext hinj)

private lemma globGenVal_comp {B : Type w₁} [NonUnitalRing B] {β : PartialOrderedAction 𝒢 B}
    (hglob : IsGlobalization hOG α B β) {g h : G} (hgh : 𝒢.Comp g h)
    (d : α.carrier (𝒢.dom h))
    (hmem : globGenVal hOG hglob h d ∈ β.carrier (𝒢.inv g)) :
    β.actVal g (globGenVal hOG hglob h d) hmem =
      globGenVal hOG hglob (𝒢.mul g h hgh)
        ⟨d.1, (𝒢.dom_mul hgh).symm ▸ d.2⟩ := by
  unfold globGenVal
  let dv : A := d.1
  have hdv : dv ∈ α.carrier (𝒢.dom (𝒢.mul g h hgh)) := by rw [𝒢.dom_mul hgh]; exact d.2
  let emb_d : B := (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1
  have hemb_mem : emb_d ∈ β.carrier (𝒢.dom h) :=
    (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2
  have hd_dom : emb_d ∈ β.carrier (𝒢.dom (𝒢.mul g h hgh)) := by
    rw [𝒢.dom_mul hgh]; exact hemb_mem
  have hd_inv : emb_d ∈ β.carrier (𝒢.inv (𝒢.mul g h hgh)) :=
    mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal (𝒢.mul g h hgh) hd_dom
  have hd_eq :
      (hglob.emb ⟨𝒢.dom (𝒢.mul g h hgh), 𝒢.isIdentity_dom _⟩ ⟨dv, hdv⟩).1 = emb_d :=
    emb_val_congr hOG hglob (Subtype.ext (𝒢.dom_mul hgh)) rfl
  exact (β.act_comp hgh _ hmem hd_inv).trans (β.actVal_congr hd_eq.symm hd_inv _)

private lemma globGenVal_mul_emb {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (hα : α.IsUnital)
    (k : G) (a : α.carrier (𝒢.dom k)) (c : α.carrier (𝒢.ran k)) :
    globGenVal hOG hglob k a *
      (hglob.emb ⟨𝒢.ran k, 𝒢.isIdentity_ran k⟩ c).1 =
      (hglob.emb ⟨𝒢.ran k, 𝒢.isIdentity_ran k⟩
        ⟨α.actVal k (a.1 * α.unit hα (𝒢.inv k))
            (mul_unit_mem_carrier_self α hα a.1 (𝒢.inv k)) * c.1,
          (α.carrier (𝒢.ran k)).mul_mem
            (α.le_ran k (α.actVal_mem k _ _)) c.2⟩).1 := by
  let ek : 𝒢.identities := ⟨𝒢.ran k, 𝒢.isIdentity_ran k⟩
  let dk : 𝒢.identities := ⟨𝒢.dom k, 𝒢.isIdentity_dom k⟩
  let u_dk : α.carrier dk.1 := ⟨α.unit hα dk.1, α.unit_mem hα dk.1⟩
  have hu_mem : globGenVal hOG hglob k u_dk ∈ β.carrier ek.1 :=
    globGenVal_mem_ran hOG hglob k u_dk
  let w : β.carrier ek.1 :=
    ⟨globGenVal hOG hglob k u_dk * (hglob.emb ek c).1,
     (β.carrier ek.1).mul_mem hu_mem (hglob.emb ek c).2⟩
  have hw_range : w ∈ Set.range (hglob.emb ek) := by
    obtain ⟨c', hc'⟩ := (hglob.emb_ideal ek ⟨globGenVal hOG hglob k u_dk, hu_mem⟩ c).1
    exact ⟨c', hc'⟩
  have hc_inv : (hglob.emb ek c).1 ∈ β.carrier (𝒢.inv (𝒢.inv k)) := by
    rw [𝒢.inv_inv, hglob.isGlobal k]; exact (hglob.emb ek c).2
  have hact_c_mem : β.actVal (𝒢.inv k) (hglob.emb ek c).1 hc_inv ∈ β.carrier dk.1 := by
    have hm := β.actVal_mem (𝒢.inv k) (hglob.emb ek c).1 hc_inv
    rw [hglob.isGlobal (𝒢.inv k), 𝒢.ran_inv] at hm; exact hm
  obtain ⟨d', hd'⟩ := (hglob.emb_ideal dk ⟨_, hact_c_mem⟩ u_dk).2
  have hw_im : ∃ d'' : α.carrier dk.1,
      β.actVal k (hglob.emb dk d'').1
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal k
          (hglob.emb dk d'').2) = w.1 := by
    refine ⟨d', ?_⟩
    have hd'_val : (hglob.emb dk u_dk).1 * β.actVal (𝒢.inv k) (hglob.emb ek c).1 hc_inv =
        (hglob.emb dk d').1 := (congrArg Subtype.val hd').symm
    have h1 := β.actVal_congr hd'_val.symm
      (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal k (hglob.emb dk d').2)
      ((β.carrier (𝒢.inv k)).mul_mem
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal k (hglob.emb dk u_dk).2)
        (β.actVal_mem (𝒢.inv k) (hglob.emb ek c).1 hc_inv))
    rw [β.actVal_mul k
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal k (hglob.emb dk u_dk).2)
        (β.actVal_mem (𝒢.inv k) (hglob.emb ek c).1 hc_inv),
      β.actVal_actVal_inv k (hglob.emb ek c).1
        (by rw [hglob.isGlobal k]; exact (hglob.emb ek c).2)] at h1
    exact h1
  have hw_inter : w ∈ Set.range (hglob.emb ek) ∩
      {b : β.carrier (𝒢.ran k) | ∃ d'' : α.carrier (𝒢.dom k),
        β.actVal k (hglob.emb dk d'').1
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal k
            (hglob.emb dk d'').2) = b.1} := ⟨hw_range, hw_im⟩
  rw [← hglob.emb_carrier k] at hw_inter
  obtain ⟨x, hx_k, hwx⟩ := hw_inter
  let uk_ran : α.carrier ek.1 := ⟨α.unit hα k, α.le_ran k (α.unit_mem hα k)⟩
  have hw_unit : w.1 * (hglob.emb ek uk_ran).1 = w.1 := by
    have hsub : w * hglob.emb ek uk_ran = w := by
      rw [← hwx, ← map_mul]
      congr 1; apply Subtype.ext
      exact α.mul_unit_of_mem hα hx_k
    exact congrArg Subtype.val hsub
  have hcuk_mem : c.1 * α.unit hα k ∈ α.carrier k := mul_unit_mem_carrier_self α hα c.1 k
  let y_val := α.actVal (𝒢.inv k) (c.1 * α.unit hα k) (α.mem_inv_inv hcuk_mem)
  have hy_mem_inv : y_val ∈ α.carrier (𝒢.inv k) := α.actVal_mem _ _ _
  have hy_mem_dom : y_val ∈ α.carrier (𝒢.dom k) := by
    rw [← 𝒢.ran_inv k]; exact α.le_ran _ hy_mem_inv
  let y : α.carrier dk.1 := ⟨y_val, hy_mem_dom⟩
  have hy_equiv : globGenVal hOG hglob k y =
      (hglob.emb ek ⟨c.1 * α.unit hα k, α.le_ran k hcuk_mem⟩).1 := by
    unfold globGenVal
    have heq := hglob.emb_equivariant k y_val hy_mem_inv
    have hact_y : α.actVal k y_val hy_mem_inv = c.1 * α.unit hα k :=
      α.actVal_actVal_inv k _ hcuk_mem
    exact heq.trans (emb_val_congr hOG hglob rfl hact_y)
  have hw_eq_gen : w.1 = globGenVal hOG hglob k y := by
    calc w.1 = w.1 * (hglob.emb ek uk_ran).1 := hw_unit.symm
      _ = globGenVal hOG hglob k u_dk * ((hglob.emb ek c).1 * (hglob.emb ek uk_ran).1) :=
          _root_.mul_assoc _ _ _
      _ = globGenVal hOG hglob k u_dk *
          (hglob.emb ek ⟨c.1 * α.unit hα k, α.le_ran k hcuk_mem⟩).1 := by
          have hm : (hglob.emb ek c).1 * (hglob.emb ek uk_ran).1 =
              (hglob.emb ek (c * uk_ran)).1 :=
            (congrArg Subtype.val (map_mul (hglob.emb ek) c uk_ran)).symm
          rw [hm]; rfl
      _ = globGenVal hOG hglob k u_dk * globGenVal hOG hglob k y := by rw [← hy_equiv]
      _ = globGenVal hOG hglob k (u_dk * y) := (globGenVal_mul_same hOG hglob k u_dk y).symm
      _ = globGenVal hOG hglob k y := by
          congr 1; apply Subtype.ext
          exact α.unit_mul_of_mem hα y.2
  have ha_unit : globGenVal hOG hglob k a =
      globGenVal hOG hglob k a * globGenVal hOG hglob k u_dk := by
    rw [← globGenVal_mul_same]
    congr 1; apply Subtype.ext
    exact (α.mul_unit_of_mem hα a.2).symm
  have hay_mem : a.1 * y_val ∈ α.carrier (𝒢.inv k) := by
    have ha_ran : a.1 ∈ α.carrier (𝒢.ran (𝒢.inv k)) := by rw [𝒢.ran_inv]; exact a.2
    exact (α.ideal_ran (𝒢.inv k) ha_ran hy_mem_inv).1
  have hay_eq : a.1 * y_val = (a.1 * α.unit hα (𝒢.inv k)) * y_val := by
    rw [_root_.mul_assoc, α.unit_mul_of_mem hα hy_mem_inv]
  have hact_ay : α.actVal k (a.1 * y_val) hay_mem =
      α.actVal k (a.1 * α.unit hα (𝒢.inv k))
        (mul_unit_mem_carrier_self α hα a.1 (𝒢.inv k)) * c.1 := by
    have hm1 := α.actVal_congr hay_eq hay_mem
      ((α.carrier (𝒢.inv k)).mul_mem
        (mul_unit_mem_carrier_self α hα a.1 (𝒢.inv k)) hy_mem_inv)
    rw [hm1, α.actVal_mul k (mul_unit_mem_carrier_self α hα a.1 (𝒢.inv k)) hy_mem_inv,
      α.actVal_actVal_inv k _ hcuk_mem]
    have hc_comm : c.1 * α.unit hα k = α.unit hα k * c.1 :=
      ((α.unit_central_idempotent hα k).2 c.1).symm
    rw [hc_comm, ← _root_.mul_assoc, α.mul_unit_of_mem hα (α.actVal_mem k _ _)]
  calc globGenVal hOG hglob k a * (hglob.emb ek c).1
      = (globGenVal hOG hglob k a * globGenVal hOG hglob k u_dk) * (hglob.emb ek c).1 := by
          rw [← ha_unit]
    _ = globGenVal hOG hglob k a * w.1 := _root_.mul_assoc _ _ _
    _ = globGenVal hOG hglob k a * globGenVal hOG hglob k y := by rw [hw_eq_gen]
    _ = globGenVal hOG hglob k (a * y) := (globGenVal_mul_same hOG hglob k a y).symm
    _ = (hglob.emb ek ⟨α.actVal k (a.1 * y_val) hay_mem,
          α.le_ran k (α.actVal_mem k _ hay_mem)⟩).1 :=
          hglob.emb_equivariant k (a.1 * y_val) hay_mem
    _ = _ := emb_val_congr hOG hglob rfl hact_ay

/-- Intrinsic product coefficient in $A_{d(h_2)}$ for two fiber generators with
$r(h_1) = r(h_2)$. -/
noncomputable def fiberMulCoeff (hα : α.IsUnital) {h₁ h₂ : G}
    (hr : 𝒢.ran h₁ = 𝒢.ran h₂) (d₁ : α.carrier (𝒢.dom h₁))
    (d₂ : α.carrier (𝒢.dom h₂)) : α.carrier (𝒢.dom h₂) :=
  let hcomp : 𝒢.Comp (𝒢.inv h₂) h₁ :=
    𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv h₂).trans hr.symm)
  let k := 𝒢.mul (𝒢.inv h₂) h₁ hcomp
  have hk_ran : 𝒢.ran k = 𝒢.dom h₂ := (𝒢.ran_mul hcomp).trans (𝒢.ran_inv h₂)
  ⟨α.actVal k (d₁.1 * α.unit hα (𝒢.inv k))
      (mul_unit_mem_carrier_self α hα d₁.1 (𝒢.inv k)) * d₂.1,
    (α.carrier (𝒢.dom h₂)).mul_mem
      (hk_ran ▸ α.le_ran k (α.actVal_mem k _ _)) d₂.2⟩

private lemma globGenVal_mul_of_ran_eq {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (hα : α.IsUnital)
    {h₁ h₂ : G} (hr : 𝒢.ran h₁ = 𝒢.ran h₂)
    (d₁ : α.carrier (𝒢.dom h₁)) (d₂ : α.carrier (𝒢.dom h₂)) :
    globGenVal hOG hglob h₁ d₁ * globGenVal hOG hglob h₂ d₂ =
      globGenVal hOG hglob h₂ (fiberMulCoeff hα hr d₁ d₂) := by
  let hcomp : 𝒢.Comp (𝒢.inv h₂) h₁ :=
    𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv h₂).trans hr.symm)
  let k := 𝒢.mul (𝒢.inv h₂) h₁ hcomp
  have h1_mem : globGenVal hOG hglob h₁ d₁ ∈ β.carrier (𝒢.inv (𝒢.inv h₂)) := by
    rw [𝒢.inv_inv, hglob.isGlobal h₂, ← hr]
    exact globGenVal_mem_ran hOG hglob h₁ d₁
  have h2_mem : globGenVal hOG hglob h₂ d₂ ∈ β.carrier (𝒢.inv (𝒢.inv h₂)) := by
    rw [𝒢.inv_inv]
    exact β.actVal_mem h₂ _ _
  have hpull1 : β.actVal (𝒢.inv h₂) (globGenVal hOG hglob h₁ d₁) h1_mem =
      globGenVal hOG hglob k ⟨d₁.1, (𝒢.dom_mul hcomp).symm ▸ d₁.2⟩ :=
    globGenVal_comp hOG hglob hcomp d₁ h1_mem
  have hpull2 : β.actVal (𝒢.inv h₂) (globGenVal hOG hglob h₂ d₂) h2_mem =
      (hglob.emb ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d₂).1 :=
    β.actVal_inv_actVal h₂ _ _
  have hk_ran : 𝒢.ran k = 𝒢.dom h₂ := (𝒢.ran_mul hcomp).trans (𝒢.ran_inv h₂)
  let d₂v : A := d₂.1
  have hd₂_ran : d₂v ∈ α.carrier (𝒢.ran k) := by rw [hk_ran]; exact d₂.2
  have hemb_d2 : (hglob.emb ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ d₂).1 =
      (hglob.emb ⟨𝒢.ran k, 𝒢.isIdentity_ran k⟩ ⟨d₂v, hd₂_ran⟩).1 :=
    emb_val_congr hOG hglob (Subtype.ext hk_ran.symm) rfl
  have hmul_pull : β.actVal (𝒢.inv h₂)
      (globGenVal hOG hglob h₁ d₁ * globGenVal hOG hglob h₂ d₂)
      ((β.carrier (𝒢.inv (𝒢.inv h₂))).mul_mem h1_mem h2_mem) =
      (hglob.emb ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩
        (fiberMulCoeff hα hr d₁ d₂)).1 := by
    rw [β.actVal_mul (𝒢.inv h₂) h1_mem h2_mem, hpull1, hpull2, hemb_d2,
      globGenVal_mul_emb hOG hglob hα k]
    exact emb_val_congr hOG hglob (Subtype.ext hk_ran) rfl
  have hpush := β.actVal_congr hmul_pull
    (β.actVal_mem (𝒢.inv h₂) _ _)
    (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal h₂
      (hglob.emb ⟨𝒢.dom h₂, 𝒢.isIdentity_dom h₂⟩ (fiberMulCoeff hα hr d₁ d₂)).2)
  exact (β.actVal_actVal_inv h₂ _
    ((β.carrier h₂).mul_mem
      (by rw [hglob.isGlobal h₂, ← hr]; exact globGenVal_mem_ran _ _ _ _)
      (β.actVal_mem h₂ _ _))).symm.trans hpush

/-- Formal fiber generator pair $(h, d)$ with $r(h) = e$ and $d \in A_{d(h)}$. -/
private abbrev FiberGen (𝒢 : PartialGroupoid G) (α : PartialOrderedAction 𝒢 A) (e : G) :=
  Σ (h : {h : G // 𝒢.ran h = e}), α.carrier (𝒢.dom h.1)

private noncomputable def evalFiberList {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (e : G) :
    List (FiberGen 𝒢 α e) → β.carrier e
  | [] => 0
  | ⟨⟨h, hrh⟩, d⟩ :: L =>
    ⟨globGenVal hOG hglob h d, hrh ▸ globGenVal_mem_ran hOG hglob h d⟩ +
      evalFiberList hglob e L

private lemma evalFiberList_append {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (e : G)
    (L₁ L₂ : List (FiberGen 𝒢 α e)) :
    evalFiberList hOG hglob e (L₁ ++ L₂) =
      evalFiberList hOG hglob e L₁ + evalFiberList hOG hglob e L₂ := by
  induction L₁ with
  | nil => simp [evalFiberList]
  | cons x L₁ ih =>
    rcases x with ⟨⟨h, hrh⟩, d⟩
    simp only [List.cons_append, evalFiberList, ih, add_assoc]

private noncomputable def negFiberList {e : G} :
    List (FiberGen 𝒢 α e) → List (FiberGen 𝒢 α e)
  | [] => []
  | ⟨h, d⟩ :: L => ⟨h, -d⟩ :: negFiberList L

private lemma evalFiberList_neg {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (e : G)
    (L : List (FiberGen 𝒢 α e)) :
    evalFiberList hOG hglob e (negFiberList L) = -evalFiberList hOG hglob e L := by
  induction L with
  | nil => simp [negFiberList, evalFiberList]
  | cons x L ih =>
    rcases x with ⟨⟨h, hrh⟩, d⟩
    simp only [negFiberList, evalFiberList, ih]
    apply Subtype.ext
    simp only [AddMemClass.coe_add, NegMemClass.coe_neg, globGenVal_neg]
    abel

private noncomputable def mulFiberTerm (hα : α.IsUnital) {e : G}
    (x : FiberGen 𝒢 α e) : List (FiberGen 𝒢 α e) → List (FiberGen 𝒢 α e)
  | [] => []
  | ⟨⟨h₂, hr₂⟩, d₂⟩ :: L =>
    ⟨⟨h₂, hr₂⟩, fiberMulCoeff hα (x.1.2.trans hr₂.symm) x.2 d₂⟩ ::
      mulFiberTerm hα x L

private noncomputable def mulFiberList (hα : α.IsUnital) {e : G} :
    List (FiberGen 𝒢 α e) → List (FiberGen 𝒢 α e) → List (FiberGen 𝒢 α e)
  | [], _ => []
  | x :: L₁, L₂ => mulFiberTerm hα x L₂ ++ mulFiberList hα L₁ L₂

private lemma evalFiberList_mulTerm {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (hα : α.IsUnital)
    (e : G) (x : FiberGen 𝒢 α e) (L₂ : List (FiberGen 𝒢 α e)) :
    evalFiberList hOG hglob e (mulFiberTerm hα x L₂) =
      ⟨globGenVal hOG hglob x.1.1 x.2,
        by have hm := globGenVal_mem_ran hOG hglob x.1.1 x.2; rwa [x.1.2] at hm⟩ *
        evalFiberList hOG hglob e L₂ := by
  rcases x with ⟨⟨h₁, hr₁⟩, d₁⟩
  induction L₂ with
  | nil => simp [mulFiberTerm, evalFiberList]
  | cons y L₂ ih =>
    rcases y with ⟨⟨h₂, hr₂⟩, d₂⟩
    simp only [mulFiberTerm, evalFiberList, _root_.mul_add]
    rw [ih]
    congr 1
    apply Subtype.ext
    exact (globGenVal_mul_of_ran_eq hOG hglob hα (hr₁.trans hr₂.symm) d₁ d₂).symm

private lemma evalFiberList_mul {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (hα : α.IsUnital)
    (e : G) (L₁ L₂ : List (FiberGen 𝒢 α e)) :
    evalFiberList hOG hglob e (mulFiberList hα L₁ L₂) =
      evalFiberList hOG hglob e L₁ * evalFiberList hOG hglob e L₂ := by
  induction L₁ with
  | nil => simp [mulFiberList, evalFiberList]
  | cons x L₁ ih =>
    rcases x with ⟨⟨h₁, hr₁⟩, d₁⟩
    simp only [mulFiberList, evalFiberList, evalFiberList_append, evalFiberList_mulTerm, ih,
      _root_.add_mul]

private noncomputable def actFiberList (g : G) :
    List (FiberGen 𝒢 α (𝒢.dom g)) → List (FiberGen 𝒢 α (𝒢.ran g))
  | [] => []
  | ⟨⟨h, hrh⟩, d⟩ :: L =>
    let hgh : 𝒢.Comp g h := 𝒢.comp_iff_dom_eq_ran.mpr hrh.symm
    ⟨⟨𝒢.mul g h hgh, 𝒢.ran_mul hgh⟩, ⟨d.1, (𝒢.dom_mul hgh).symm ▸ d.2⟩⟩ ::
      actFiberList g L

private lemma evalFiberList_act {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (g : G)
    (L : List (FiberGen 𝒢 α (𝒢.dom g))) :
    (evalFiberList hOG hglob (𝒢.ran g) (actFiberList g L)).1 =
      β.actVal g (evalFiberList hOG hglob (𝒢.dom g) L).1
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
          (evalFiberList hOG hglob (𝒢.dom g) L).2) := by
  induction L with
  | nil =>
    simp only [actFiberList, evalFiberList, ZeroMemClass.coe_zero]
    exact (β.actVal_zero g).symm
  | cons x L ih =>
    rcases x with ⟨⟨h, hrh⟩, d⟩
    simp only [actFiberList, evalFiberList, AddMemClass.coe_add]
    have hgh : 𝒢.Comp g h := 𝒢.comp_iff_dom_eq_ran.mpr hrh.symm
    have hdom_mem : globGenVal hOG hglob h d ∈ β.carrier (𝒢.dom g) :=
      hrh ▸ globGenVal_mem_ran hOG hglob h d
    have h1_mem : globGenVal hOG hglob h d ∈ β.carrier (𝒢.inv g) :=
      mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g hdom_mem
    have h2_mem : (evalFiberList hOG hglob (𝒢.dom g) L).1 ∈ β.carrier (𝒢.inv g) :=
      mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
        (evalFiberList hOG hglob (𝒢.dom g) L).2
    rw [β.actVal_add g h1_mem h2_mem, ← ih, globGenVal_comp hOG hglob hgh d h1_mem]

private lemma evalFiberList_surjective {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hmin : IsMinimalGlobalization hOG α B β)
    {e : G} (he : 𝒢.IsIdentity e) :
    Function.Surjective (evalFiberList hOG hmin.toIsGlobalization e) := by
  intro ⟨x, hx⟩
  have hx_add : x ∈ (β.carrier e).toAddSubgroup := hx
  rw [hmin.min_span_eq e] at hx_add
  have h_ind : ∀ y, y ∈ AddSubgroup.closure
      {b : B | ∃ (h : G) (_ : 𝒢.ran h = 𝒢.ran e) (d : α.carrier (𝒢.dom h)),
        b = globGenVal hOG hmin.toIsGlobalization h d} →
      ∃ L : List (FiberGen 𝒢 α e),
        (evalFiberList hOG hmin.toIsGlobalization e L).1 = y := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨h, hrh, d, rfl⟩ := hb
      rw [𝒢.ran_eq_of_isIdentity he] at hrh
      exact ⟨[⟨⟨h, hrh⟩, d⟩], by simp [evalFiberList]⟩
    | zero => exact ⟨[], rfl⟩
    | add u v _ _ ihu ihv =>
      obtain ⟨L₁, hL₁⟩ := ihu
      obtain ⟨L₂, hL₂⟩ := ihv
      refine ⟨L₁ ++ L₂, ?_⟩
      rw [evalFiberList_append, AddMemClass.coe_add, hL₁, hL₂]
    | neg u _ ihu =>
      obtain ⟨L, hL⟩ := ihu
      refine ⟨negFiberList L, ?_⟩
      rw [evalFiberList_neg, NegMemClass.coe_neg, hL]
  obtain ⟨L, hL⟩ := h_ind x hx_add
  exact ⟨L, Subtype.ext hL⟩

private noncomputable def intrinsicPair (hα : α.IsUnital) {e : G} :
    List (FiberGen 𝒢 α e) →
      ∀ (k : G), 𝒢.ran k = e → α.carrier (𝒢.dom k) → α.carrier (𝒢.dom k)
  | [], _, _, _ => 0
  | ⟨⟨_, hrh⟩, d⟩ :: L, k, hrk, c =>
    fiberMulCoeff hα (hrh.trans hrk.symm) d c + intrinsicPair hα L k hrk c

private lemma evalFiberList_mul_gen {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (hα : α.IsUnital)
    {e : G} (L : List (FiberGen 𝒢 α e)) {k : G} (hrk : 𝒢.ran k = e)
    (c : α.carrier (𝒢.dom k)) :
    (evalFiberList hOG hglob e L).1 * globGenVal hOG hglob k c =
      globGenVal hOG hglob k (intrinsicPair hα L k hrk c) := by
  induction L with
  | nil =>
    simp only [evalFiberList, ZeroMemClass.coe_zero, zero_mul, intrinsicPair]
    exact (globGenVal_zero hOG hglob k).symm
  | cons x L ih =>
    rcases x with ⟨⟨h, hrh⟩, d⟩
    simp only [evalFiberList, AddMemClass.coe_add, _root_.add_mul, intrinsicPair]
    rw [globGenVal_add, ih, globGenVal_mul_of_ran_eq hOG hglob hα (hrh.trans hrk.symm) d c]

private lemma fiber_unit_central_idempotent {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (hα : α.IsUnital)
    {e h : G} (hrh : 𝒢.ran h = e) :
    let u : β.carrier e :=
      ⟨globGenVal hOG hglob h ⟨α.unit hα (𝒢.dom h), α.unit_mem hα (𝒢.dom h)⟩,
       hrh ▸ globGenVal_mem_ran hOG hglob h _⟩
    u * u = u ∧ ∀ z : β.carrier e, u * z = z * u := by
  intro u
  let S : NonUnitalSubring (β.carrier e) :=
    { carrier := {z : β.carrier e | ∃ d : α.carrier (𝒢.dom h),
        z.1 = globGenVal hOG hglob h d}
      zero_mem' := ⟨0, (globGenVal_zero hOG hglob h).symm⟩
      add_mem' := fun ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ↦
        ⟨d₁ + d₂, by simp only [AddMemClass.coe_add, hd₁, hd₂, globGenVal_add]⟩
      neg_mem' := fun ⟨d, hd⟩ ↦
        ⟨-d, by simp only [NegMemClass.coe_neg, hd, globGenVal_neg]⟩
      mul_mem' := fun ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ↦
        ⟨d₁ * d₂, by simp only [MulMemClass.coe_mul, hd₁, hd₂, globGenVal_mul_same]⟩ }
  have hS_ideal : ∀ ⦃z w : β.carrier e⦄, w ∈ S → z * w ∈ S ∧ w * z ∈ S := by
    intro z w ⟨d, hd⟩
    have hz_inv : z.1 ∈ β.carrier (𝒢.inv (𝒢.inv h)) := by
      rw [𝒢.inv_inv, hglob.isGlobal h, hrh]; exact z.2
    have hpull_z_mem : β.actVal (𝒢.inv h) z.1 hz_inv ∈ β.carrier (𝒢.dom h) := by
      have hm := β.actVal_mem (𝒢.inv h) z.1 hz_inv
      rwa [hglob.isGlobal (𝒢.inv h), 𝒢.ran_inv] at hm
    have hid := hglob.emb_ideal ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ ⟨_, hpull_z_mem⟩ d
    obtain ⟨dL, hdL⟩ := hid.1
    obtain ⟨dR, hdR⟩ := hid.2
    refine ⟨⟨dL, ?_⟩, ⟨dR, ?_⟩⟩
    · have h1 : β.actVal (𝒢.inv h) z.1 hz_inv *
          (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 =
          (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ dL).1 :=
        (congrArg Subtype.val hdL).symm
      have hpush := β.actVal_congr h1
        ((β.carrier (𝒢.inv h)).mul_mem (β.actVal_mem (𝒢.inv h) z.1 hz_inv)
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal h
            (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2))
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal h
          (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ dL).2)
      rw [β.actVal_mul h (β.actVal_mem (𝒢.inv h) z.1 hz_inv)
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal h
            (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2),
        β.actVal_actVal_inv h z.1 (by rw [hglob.isGlobal h, hrh]; exact z.2)] at hpush
      change z.1 * w.1 = globGenVal hOG hglob h dL
      rw [hd]; exact hpush
    · have h1 : (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 *
          β.actVal (𝒢.inv h) z.1 hz_inv =
          (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ dR).1 :=
        (congrArg Subtype.val hdR).symm
      have hpush := β.actVal_congr h1
        ((β.carrier (𝒢.inv h)).mul_mem
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal h
            (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2)
          (β.actVal_mem (𝒢.inv h) z.1 hz_inv))
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal h
          (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ dR).2)
      rw [β.actVal_mul h
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal h
            (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2)
          (β.actVal_mem (𝒢.inv h) z.1 hz_inv),
        β.actVal_actVal_inv h z.1 (by rw [hglob.isGlobal h, hrh]; exact z.2)] at hpush
      change w.1 * z.1 = globGenVal hOG hglob h dR
      rw [hd]; exact hpush
  have hu_unit : PartialGroupoidAction.IsRingUnit S u := by
    refine ⟨⟨⟨α.unit hα (𝒢.dom h), α.unit_mem hα (𝒢.dom h)⟩, rfl⟩, ?_⟩
    rintro z ⟨d, hd⟩
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change globGenVal hOG hglob h _ * z.1 = z.1
      rw [hd, ← globGenVal_mul_same]
      congr 1; apply Subtype.ext; exact α.unit_mul_of_mem hα d.2
    · change z.1 * globGenVal hOG hglob h _ = z.1
      rw [hd, ← globGenVal_mul_same]
      congr 1; apply Subtype.ext; exact α.mul_unit_of_mem hα d.2
  exact PartialGroupoidAction.IsRingUnit.central_idempotent_of_ideal hS_ideal hu_unit

private lemma fiber_eq_zero_of_mul_gen_eq_zero {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hmin : IsMinimalGlobalization hOG α B β)
    (hα : α.IsUnital) {e : G} (he : 𝒢.IsIdentity e) (z : β.carrier e)
    (hann : ∀ (k : G), 𝒢.ran k = e → ∀ c : α.carrier (𝒢.dom k),
      z.1 * globGenVal hOG hmin.toIsGlobalization k c = 0) :
    z = 0 := by
  let E : Set (β.carrier e) :=
    {u : β.carrier e | u * u = u ∧ (∀ w : β.carrier e, u * w = w * u) ∧ z * u = 0}
  have hE_join : ∀ u₁ ∈ E, ∀ u₂ ∈ E, u₁ + u₂ - u₁ * u₂ ∈ E := by
    intro u₁ hu₁ u₂ hu₂
    have hc : u₁ * u₂ = u₂ * u₁ := hu₁.2.1 u₂
    refine ⟨?_, fun w ↦ ?_, ?_⟩
    · calc (u₁ + u₂ - u₁ * u₂) * (u₁ + u₂ - u₁ * u₂)
          = u₁ * u₁ + u₂ * u₁ - u₁ * (u₂ * u₁) +
            (u₁ * u₂ + u₂ * u₂ - u₁ * (u₂ * u₂)) -
            (u₁ * (u₁ * u₂) + u₂ * (u₁ * u₂) - u₁ * (u₂ * (u₁ * u₂))) := by
              simp only [sub_mul, add_mul, mul_sub, mul_add, _root_.mul_assoc]
        _ = u₁ + u₁ * u₂ - u₁ * (u₁ * u₂) +
            (u₁ * u₂ + u₂ - u₁ * u₂) -
            (u₁ * u₂ + u₁ * (u₂ * u₂) - u₁ * (u₁ * (u₂ * u₂))) := by
              rw [hu₁.1, hu₂.1, hc, ← _root_.mul_assoc u₂ u₂ u₁, hu₂.1, ← hc,
                ← _root_.mul_assoc u₁ u₁ u₂, hu₁.1]
        _ = u₁ + u₂ - u₁ * u₂ := by
              rw [hu₂.1, ← _root_.mul_assoc u₁ u₁ u₂, hu₁.1]; abel
    · calc (u₁ + u₂ - u₁ * u₂) * w = u₁ * w + u₂ * w - u₁ * (u₂ * w) := by
            rw [sub_mul, add_mul, _root_.mul_assoc]
        _ = w * u₁ + w * u₂ - (w * u₂) * u₁ := by
            rw [hu₁.2.1 w, hu₂.2.1 w, hu₁.2.1 (w * u₂)]
        _ = w * (u₁ + u₂ - u₁ * u₂) := by
            rw [mul_sub, mul_add, _root_.mul_assoc w u₂ u₁, ← hc, ← _root_.mul_assoc]
    · rw [mul_sub, mul_add, ← _root_.mul_assoc z u₁ u₂, hu₁.2.2, hu₂.2.2, zero_mul]
      abel
  have hz_add : z.1 ∈ (β.carrier e).toAddSubgroup := z.2
  rw [hmin.min_span_eq e] at hz_add
  have h_local : ∀ y, y ∈ AddSubgroup.closure
      {b : B | ∃ (h : G) (_ : 𝒢.ran h = 𝒢.ran e) (d : α.carrier (𝒢.dom h)),
        b = globGenVal hOG hmin.toIsGlobalization h d} →
      ∃ (hy : y ∈ β.carrier e), ∃ u ∈ E,
        u * (⟨y, hy⟩ : β.carrier e) = ⟨y, hy⟩ := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨h, hrh, d, rfl⟩ := hb
      rw [𝒢.ran_eq_of_isIdentity he] at hrh
      have hb_mem : globGenVal hOG hmin.toIsGlobalization h d ∈ β.carrier e :=
        hrh ▸ globGenVal_mem_ran hOG hmin.toIsGlobalization h d
      let uh : β.carrier e :=
        ⟨globGenVal hOG hmin.toIsGlobalization h
          ⟨α.unit hα (𝒢.dom h), α.unit_mem hα _⟩,
         hrh ▸ globGenVal_mem_ran hOG hmin.toIsGlobalization h _⟩
      have huh_ci := fiber_unit_central_idempotent hOG hmin.toIsGlobalization hα hrh
      have huh_ann : z * uh = 0 :=
        Subtype.ext (hann h hrh ⟨α.unit hα (𝒢.dom h), α.unit_mem hα _⟩)
      have huh_fix : uh * ⟨_, hb_mem⟩ = ⟨_, hb_mem⟩ := by
        apply Subtype.ext
        change globGenVal hOG hmin.toIsGlobalization h _ *
          globGenVal hOG hmin.toIsGlobalization h d = _
        rw [← globGenVal_mul_same]
        congr 1; apply Subtype.ext; exact α.unit_mul_of_mem hα d.2
      exact ⟨hb_mem, uh, ⟨huh_ci.1, huh_ci.2, huh_ann⟩, huh_fix⟩
    | zero =>
      exact ⟨(β.carrier e).zero_mem, 0,
        ⟨zero_mul 0, fun w ↦ by rw [zero_mul, mul_zero], mul_zero z⟩, mul_zero 0⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨hx₁, u₁, hu₁, hfix₁⟩ := ih₁
      obtain ⟨hx₂, u₂, hu₂, hfix₂⟩ := ih₂
      refine ⟨(β.carrier e).add_mem hx₁ hx₂, u₁ + u₂ - u₁ * u₂,
        hE_join u₁ hu₁ u₂ hu₂, ?_⟩
      let s₁ : β.carrier e := ⟨x₁, hx₁⟩
      let s₂ : β.carrier e := ⟨x₂, hx₂⟩
      calc (u₁ + u₂ - u₁ * u₂) * (s₁ + s₂)
          = (u₁ * s₁ + u₂ * s₁ - (u₁ * u₂) * s₁) +
            (u₁ * s₂ + u₂ * s₂ - u₁ * (u₂ * s₂)) := by
              rw [mul_add, sub_mul, add_mul, sub_mul, add_mul,
                _root_.mul_assoc u₁ u₂ s₂]
        _ = (s₁ + u₂ * s₁ - (u₂ * u₁) * s₁) +
            (u₁ * s₂ + s₂ - u₁ * s₂) := by
              rw [hfix₁, hfix₂, hu₁.2.1 u₂]
        _ = (s₁ + u₂ * s₁ - u₂ * (u₁ * s₁)) +
            (u₁ * s₂ + s₂ - u₁ * s₂) := by
              rw [_root_.mul_assoc u₂ u₁ s₁]
        _ = s₁ + s₂ := by rw [hfix₁]; abel
    | neg x₁ _ ih₁ =>
      obtain ⟨hx₁, u₁, hu₁, hfix₁⟩ := ih₁
      exact ⟨(β.carrier e).neg_mem hx₁, u₁, hu₁,
        (mul_neg u₁ ⟨x₁, hx₁⟩).trans (congrArg Neg.neg hfix₁)⟩
  obtain ⟨_, u, hu, hfix⟩ := h_local z.1 hz_add
  have hzu : u * z = z := hfix
  rw [← hzu, hu.2.1 z, hu.2.2]

private lemma evalFiberList_eq_zero_iff {B : Type w₁} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hmin : IsMinimalGlobalization hOG α B β)
    (hα : α.IsUnital) {e : G} (he : 𝒢.IsIdentity e) (L : List (FiberGen 𝒢 α e)) :
    evalFiberList hOG hmin.toIsGlobalization e L = 0 ↔
      ∀ (k : G) (hrk : 𝒢.ran k = e) (c : α.carrier (𝒢.dom k)),
        intrinsicPair hα L k hrk c = 0 := by
  refine ⟨fun h0 k hrk c ↦ ?_, fun hall ↦ ?_⟩
  · apply globGenVal_injective hOG hmin.toIsGlobalization k
    rw [← evalFiberList_mul_gen hOG hmin.toIsGlobalization hα L hrk c, h0,
      ZeroMemClass.coe_zero, zero_mul, globGenVal_zero]
  · refine fiber_eq_zero_of_mul_gen_eq_zero hOG hmin hα he _ fun k hrk c ↦ ?_
    rw [evalFiberList_mul_gen hOG hmin.toIsGlobalization hα L hrk c, hall k hrk c,
      globGenVal_zero]

private lemma evalFiberList_eq_iff {B₁ : Type w₁} [NonUnitalRing B₁]
    {β₁ : PartialOrderedAction 𝒢 B₁} (hmin₁ : IsMinimalGlobalization hOG α B₁ β₁)
    {B₂ : Type w₂} [NonUnitalRing B₂] {β₂ : PartialOrderedAction 𝒢 B₂}
    (hmin₂ : IsMinimalGlobalization hOG α B₂ β₂) (hα : α.IsUnital)
    {e : G} (he : 𝒢.IsIdentity e) (L₁ L₂ : List (FiberGen 𝒢 α e)) :
    evalFiberList hOG hmin₁.toIsGlobalization e L₁ =
      evalFiberList hOG hmin₁.toIsGlobalization e L₂ ↔
    evalFiberList hOG hmin₂.toIsGlobalization e L₁ =
      evalFiberList hOG hmin₂.toIsGlobalization e L₂ := by
  rw [← sub_eq_zero, sub_eq_add_neg, ← evalFiberList_neg, ← evalFiberList_append,
    evalFiberList_eq_zero_iff hOG hmin₁ hα he,
    ← evalFiberList_eq_zero_iff hOG hmin₂ hα he,
    evalFiberList_append, evalFiberList_neg, ← sub_eq_add_neg, sub_eq_zero]

/-- Any two minimal ordered globalizations of a preunital partial ordered action $\alpha$ of an
ordered groupoid $\mathcal{G}$ on a ring $A$ are equivalent (`POActionEquiv`). -/
theorem poActionEquiv_of_isMinimalGlobalization (hp : α.IsPreunital)
    {B₁ : Type w₁} [NonUnitalRing B₁] {β₁ : PartialOrderedAction 𝒢 B₁}
    (hmin₁ : IsMinimalGlobalization hOG α B₁ β₁)
    {B₂ : Type w₂} [NonUnitalRing B₂] {β₂ : PartialOrderedAction 𝒢 B₂}
    (hmin₂ : IsMinimalGlobalization hOG α B₂ β₂) :
    POActionEquiv β₁ β₂ := by
  have hα : α.IsUnital := isUnital_of_isMinimalGlobalization hOG hp hmin₁
  let chooseL₁ :
      ∀ (e : G), 𝒢.IsIdentity e → β₁.carrier e → List (FiberGen 𝒢 α e) :=
    fun e he x ↦ Classical.choose (evalFiberList_surjective hOG hmin₁ he x)
  have hchooseL₁ : ∀ (e : G) (he : 𝒢.IsIdentity e) (x : β₁.carrier e),
      evalFiberList hOG hmin₁.toIsGlobalization e (chooseL₁ e he x) = x :=
    fun e he x ↦ Classical.choose_spec (evalFiberList_surjective hOG hmin₁ he x)
  let chooseL₂ :
      ∀ (e : G), 𝒢.IsIdentity e → β₂.carrier e → List (FiberGen 𝒢 α e) :=
    fun e he y ↦ Classical.choose (evalFiberList_surjective hOG hmin₂ he y)
  have hchooseL₂ : ∀ (e : G) (he : 𝒢.IsIdentity e) (y : β₂.carrier e),
      evalFiberList hOG hmin₂.toIsGlobalization e (chooseL₂ e he y) = y :=
    fun e he y ↦ Classical.choose_spec (evalFiberList_surjective hOG hmin₂ he y)
  let Φ : ∀ (e : G), 𝒢.IsIdentity e → β₁.carrier e ≃+* β₂.carrier e := fun e he ↦
    { toFun := fun x ↦ evalFiberList hOG hmin₂.toIsGlobalization e (chooseL₁ e he x)
      invFun := fun y ↦ evalFiberList hOG hmin₁.toIsGlobalization e (chooseL₂ e he y)
      left_inv := fun x ↦ by
        let y := evalFiberList hOG hmin₂.toIsGlobalization e (chooseL₁ e he x)
        have heq₂ : evalFiberList hOG hmin₂.toIsGlobalization e (chooseL₂ e he y) =
            evalFiberList hOG hmin₂.toIsGlobalization e (chooseL₁ e he x) := hchooseL₂ e he y
        exact ((evalFiberList_eq_iff hOG hmin₁ hmin₂ hα he _ _).mpr heq₂).trans
          (hchooseL₁ e he x)
      right_inv := fun y ↦ by
        let x := evalFiberList hOG hmin₁.toIsGlobalization e (chooseL₂ e he y)
        have heq₁ : evalFiberList hOG hmin₁.toIsGlobalization e (chooseL₁ e he x) =
            evalFiberList hOG hmin₁.toIsGlobalization e (chooseL₂ e he y) := hchooseL₁ e he x
        exact ((evalFiberList_eq_iff hOG hmin₁ hmin₂ hα he _ _).mp heq₁).trans
          (hchooseL₂ e he y)
      map_mul' := fun x₁ x₂ ↦ by
        have hm₁ : evalFiberList hOG hmin₁.toIsGlobalization e (chooseL₁ e he (x₁ * x₂)) =
            evalFiberList hOG hmin₁.toIsGlobalization e
              (mulFiberList hα (chooseL₁ e he x₁) (chooseL₁ e he x₂)) := by
          rw [hchooseL₁ e he, evalFiberList_mul, hchooseL₁ e he, hchooseL₁ e he]
        exact ((evalFiberList_eq_iff hOG hmin₁ hmin₂ hα he _ _).mp hm₁).trans
          (evalFiberList_mul hOG hmin₂.toIsGlobalization hα e _ _)
      map_add' := fun x₁ x₂ ↦ by
        have ha₁ : evalFiberList hOG hmin₁.toIsGlobalization e (chooseL₁ e he (x₁ + x₂)) =
            evalFiberList hOG hmin₁.toIsGlobalization e
              (chooseL₁ e he x₁ ++ chooseL₁ e he x₂) := by
          rw [hchooseL₁ e he, evalFiberList_append, hchooseL₁ e he, hchooseL₁ e he]
        exact ((evalFiberList_eq_iff hOG hmin₁ hmin₂ hα he _ _).mp ha₁).trans
          (evalFiberList_append hOG hmin₂.toIsGlobalization e _ _) }
  refine ⟨Φ, fun g y ↦ ?_, fun g a ha hφa ↦ ?_⟩
  · constructor
    · intro hy
      have hy_ran : y ∈ β₂.carrier (𝒢.ran g) := by rwa [← hmin₂.isGlobal g]
      let x := (Φ (𝒢.ran g) (𝒢.isIdentity_ran g)).symm ⟨y, hy_ran⟩
      refine ⟨x.1, by rw [hmin₁.isGlobal g]; exact x.2, ?_⟩
      change (Φ (𝒢.ran g) (𝒢.isIdentity_ran g) x : B₂) = y
      exact congrArg Subtype.val
        ((Φ (𝒢.ran g) (𝒢.isIdentity_ran g)).apply_symm_apply ⟨y, hy_ran⟩)
    · rintro ⟨x, hx, rfl⟩
      rw [hmin₂.isGlobal g]
      exact (Φ (𝒢.ran g) (𝒢.isIdentity_ran g) ⟨x, β₁.le_ran g hx⟩).2
  · let a_dom : β₁.carrier (𝒢.dom g) := ⟨a, β₁.le_dom g ha⟩
    let L := chooseL₁ (𝒢.dom g) (𝒢.isIdentity_dom g) a_dom
    have hL₁ : (evalFiberList hOG hmin₁.toIsGlobalization (𝒢.dom g) L).1 = a :=
      congrArg Subtype.val (hchooseL₁ (𝒢.dom g) (𝒢.isIdentity_dom g) a_dom)
    have hact_L₁ : evalFiberList hOG hmin₁.toIsGlobalization (𝒢.ran g) (actFiberList g L) =
        ⟨β₁.actVal g a ha, β₁.le_ran g (β₁.actVal_mem g a ha)⟩ := by
      apply Subtype.ext
      exact (evalFiberList_act hOG hmin₁.toIsGlobalization g L).trans
        (β₁.actVal_congr hL₁ _ ha)
    have hchoose_act : evalFiberList hOG hmin₁.toIsGlobalization (𝒢.ran g)
        (chooseL₁ (𝒢.ran g) (𝒢.isIdentity_ran g)
          ⟨β₁.actVal g a ha, β₁.le_ran g (β₁.actVal_mem g a ha)⟩) =
        evalFiberList hOG hmin₁.toIsGlobalization (𝒢.ran g) (actFiberList g L) := by
      rw [hchooseL₁ (𝒢.ran g) (𝒢.isIdentity_ran g), hact_L₁]
    have hchoose_act₂ :=
      (evalFiberList_eq_iff hOG hmin₁ hmin₂ hα (𝒢.isIdentity_ran g) _ _).mp hchoose_act
    change (evalFiberList hOG hmin₂.toIsGlobalization (𝒢.ran g)
        (chooseL₁ (𝒢.ran g) (𝒢.isIdentity_ran g)
          ⟨β₁.actVal g a ha, β₁.le_ran g (β₁.actVal_mem g a ha)⟩)).1 =
      β₂.actVal g (evalFiberList hOG hmin₂.toIsGlobalization (𝒢.dom g) L).1 hφa
    rw [hchoose_act₂]
    exact (evalFiberList_act hOG hmin₂.toIsGlobalization g L).trans
      (β₂.actVal_congr rfl _ hφa)

end UniquenessProof

/-! ### 3. Disproof of Universal Minimal-Globalization Existence (Theorem 4.7) -/

section CounterexampleExistence

private inductive MinCounterG : Type
  | zero | idD | idE | idF | morK | morKInv
  deriving DecidableEq

private instance instFintypeMinCounterG : Fintype MinCounterG :=
  ⟨{.zero, .idD, .idE, .idF, .morK, .morKInv}, fun x ↦ by cases x <;> simp⟩

private def minCounterLE : MinCounterG → MinCounterG → Prop
  | .zero, _ => True
  | .idD, .idD => True
  | .idE, .idE => True
  | .idE, .idF => True
  | .idF, .idF => True
  | .morK, .morK => True
  | .morKInv, .morKInv => True
  | _, _ => False

private instance instPartialOrderMinCounterG : PartialOrder MinCounterG where
  le := minCounterLE
  le_refl x := by cases x <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> first | rfl | exact False.elim hab | exact False.elim hba

private lemma minCounter_le_iff (a b : MinCounterG) : a ≤ b ↔ minCounterLE a b := Iff.rfl

private def minCounterMul? : MinCounterG → MinCounterG → Option MinCounterG
  | .zero, .zero => some .zero
  | .idD, .idD => some .idD
  | .idD, .morKInv => some .morKInv
  | .idE, .idE => some .idE
  | .idE, .morK => some .morK
  | .idF, .idF => some .idF
  | .morK, .idD => some .morK
  | .morK, .morKInv => some .idE
  | .morKInv, .idE => some .morKInv
  | .morKInv, .morK => some .idD
  | _, _ => none

private def minCounterInvFun : MinCounterG → MinCounterG
  | .zero => .zero
  | .idD => .idD
  | .idE => .idE
  | .idF => .idF
  | .morK => .morKInv
  | .morKInv => .morK

private def minCounterDomFun : MinCounterG → MinCounterG
  | .zero => .zero
  | .idD => .idD
  | .idE => .idE
  | .idF => .idF
  | .morK => .idD
  | .morKInv => .idE

private def minCounterRanFun : MinCounterG → MinCounterG
  | .zero => .zero
  | .idD => .idD
  | .idE => .idE
  | .idF => .idF
  | .morK => .idE
  | .morKInv => .idD

private lemma isPartialIdentity_minCounter :
    ∀ e ∈ ({.zero, .idD, .idE, .idF} : Set MinCounterG),
      IsPartialIdentity minCounterMul? e := by
  intro e he
  rcases he with rfl | rfl | rfl | rfl <;>
    exact ⟨fun g hg ↦ by cases g <;> first | rfl | simp [minCounterMul?] at hg,
           fun g hg ↦ by cases g <;> first | rfl | simp [minCounterMul?] at hg⟩

private def minCounterPG : PartialGroupoid MinCounterG where
  mul? := minCounterMul?
  mul?_assoc g h l := by cases g <;> cases h <;> cases l <;> rfl
  comp_assoc_iff g h l := by cases g <;> cases h <;> cases l <;> decide
  exists_left_right_id g := by
    refine ⟨⟨minCounterRanFun g, ?_, ?_⟩, ⟨minCounterDomFun g, ?_, ?_⟩⟩
    · cases g <;> exact isPartialIdentity_minCounter _ (by simp [minCounterRanFun])
    · cases g <;> rfl
    · cases g <;> exact isPartialIdentity_minCounter _ (by simp [minCounterDomFun])
    · cases g <;> rfl
  exists_inv g := by
    refine ⟨minCounterInvFun g,
      ⟨minCounterDomFun g, ?_, ?_⟩, ⟨minCounterRanFun g, ?_, ?_⟩⟩
    · cases g <;> exact isPartialIdentity_minCounter _ (by simp [minCounterDomFun])
    · cases g <;> rfl
    · cases g <;> exact isPartialIdentity_minCounter _ (by simp [minCounterRanFun])
    · cases g <;> rfl

private lemma minCounterPG_isIdentity_iff (g : MinCounterG) :
    minCounterPG.IsIdentity g ↔ g = .zero ∨ g = .idD ∨ g = .idE ∨ g = .idF := by
  constructor
  · intro hg
    cases g with
    | zero => exact Or.inl rfl
    | idD => exact Or.inr (Or.inl rfl)
    | idE => exact Or.inr (Or.inr (Or.inl rfl))
    | idF => exact Or.inr (Or.inr (Or.inr rfl))
    | morK =>
      have h := hg.1 .morKInv (by simp [minCounterPG, minCounterMul?])
      simp [minCounterPG, minCounterMul?] at h
    | morKInv =>
      have h := hg.1 .morK (by simp [minCounterPG, minCounterMul?])
      simp [minCounterPG, minCounterMul?] at h
  · exact isPartialIdentity_minCounter g

private lemma minCounterPG_dom (g : MinCounterG) : minCounterPG.dom g = minCounterDomFun g := by
  symm
  refine minCounterPG.dom_unique
    (by cases g <;> exact isPartialIdentity_minCounter _ (by simp [minCounterDomFun])) ?_
  rw [PartialGroupoid.comp_iff_isSome]
  cases g <;> rfl

private lemma minCounterPG_ran (g : MinCounterG) : minCounterPG.ran g = minCounterRanFun g := by
  symm
  refine minCounterPG.ran_unique
    (by cases g <;> exact isPartialIdentity_minCounter _ (by simp [minCounterRanFun])) ?_
  rw [PartialGroupoid.comp_iff_isSome]
  cases g <;> rfl

private lemma minCounterPG_inv (g : MinCounterG) : minCounterPG.inv g = minCounterInvFun g := by
  symm
  refine minCounterPG.inv_eq_of_mul?_eq_some_dom ?_
  rw [minCounterPG_dom]
  cases g <;> rfl

private lemma minCounterPG_isInductive : minCounterPG.IsInductiveGroupoid := by
  refine ⟨⟨fun x y hxy ↦ ?_, fun x y u v hxy huv hxu hyv ↦ ?_, fun x e he hle ↦ ?_⟩,
    fun e f he hf ↦ ?_⟩
  · rw [minCounterPG_inv, minCounterPG_inv]
    cases x <;> cases y <;> simp_all [minCounterInvFun, minCounter_le_iff, minCounterLE]
  · have hmul_val : ∀ (a b : MinCounterG) (hab : minCounterPG.Comp a b),
        minCounterPG.mul a b hab = (minCounterMul? a b).get hab := fun _ _ _ ↦ rfl
    have hle_c : ∀ {a b : MinCounterG}, a ≤ b →
        a = .zero ∨ a = b ∨ (a = .idE ∧ b = .idF) := by
      intro a b hab
      cases a <;> cases b <;>
        first | exact False.elim hab | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    rcases hle_c hxu with rfl | rfl | ⟨rfl, rfl⟩
    · have hy : y = .zero := by
        cases y <;>
          first | rfl | simp [PartialGroupoid.comp_iff_isSome, minCounterPG, minCounterMul?] at hxy
      subst hy; rw [hmul_val]; trivial
    · rcases hle_c hyv with rfl | rfl | ⟨rfl, rfl⟩
      · have hu : x = .zero := by
          cases x <;>
            first | rfl |
              simp [PartialGroupoid.comp_iff_isSome, minCounterPG, minCounterMul?] at hxy
        subst hu; rw [hmul_val]; trivial
      · exact le_rfl
      · cases x <;>
          first
          | (simp [PartialGroupoid.comp_iff_isSome, minCounterPG, minCounterMul?] at hxy; done)
          | simp [PartialGroupoid.comp_iff_isSome, minCounterPG, minCounterMul?] at huv
    · rcases hle_c hyv with rfl | rfl | ⟨rfl, rfl⟩
      · simp [PartialGroupoid.comp_iff_isSome, minCounterPG, minCounterMul?] at hxy
      · cases y <;>
          first
          | (simp [PartialGroupoid.comp_iff_isSome, minCounterPG, minCounterMul?] at hxy; done)
          | simp [PartialGroupoid.comp_iff_isSome, minCounterPG, minCounterMul?] at huv
      · rw [hmul_val, hmul_val]; trivial
  · rw [minCounterPG_dom] at hle
    rcases (minCounterPG_isIdentity_iff e).mp he with rfl | rfl | rfl | rfl
    · refine ⟨.zero, ⟨trivial, minCounterPG_dom .zero⟩, fun y ⟨_, hdy⟩ ↦ ?_⟩
      rw [minCounterPG_dom] at hdy
      cases y <;> simp_all [minCounterDomFun]
    · cases x with
      | idD =>
        refine ⟨.idD, ⟨le_rfl, minCounterPG_dom .idD⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [minCounterPG_dom] at hdy
        cases y <;> simp_all [minCounterDomFun, minCounter_le_iff, minCounterLE]
      | morK =>
        refine ⟨.morK, ⟨le_rfl, minCounterPG_dom .morK⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [minCounterPG_dom] at hdy
        cases y <;> simp_all [minCounterDomFun, minCounter_le_iff, minCounterLE]
      | zero | idE | idF | morKInv => exact False.elim hle
    · cases x with
      | idE =>
        refine ⟨.idE, ⟨le_rfl, minCounterPG_dom .idE⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [minCounterPG_dom] at hdy
        cases y <;> simp_all [minCounterDomFun, minCounter_le_iff, minCounterLE]
      | idF =>
        refine ⟨.idE, ⟨trivial, minCounterPG_dom .idE⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [minCounterPG_dom] at hdy
        cases y <;> simp_all [minCounterDomFun, minCounter_le_iff, minCounterLE]
      | morKInv =>
        refine ⟨.morKInv, ⟨le_rfl, minCounterPG_dom .morKInv⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [minCounterPG_dom] at hdy
        cases y <;> simp_all [minCounterDomFun, minCounter_le_iff, minCounterLE]
      | zero | idD | morK => exact False.elim hle
    · cases x with
      | idF =>
        refine ⟨.idF, ⟨le_rfl, minCounterPG_dom .idF⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [minCounterPG_dom] at hdy
        cases y <;> simp_all [minCounterDomFun, minCounter_le_iff, minCounterLE]
      | zero | idD | idE | morK | morKInv => exact False.elim hle
  · by_cases hef : e = f
    · subst hef
      exact ⟨e, he, le_rfl, le_rfl, fun _ _ h1 _ ↦ h1⟩
    · rcases (minCounterPG_isIdentity_iff e).mp he with rfl | rfl | rfl | rfl <;>
      rcases (minCounterPG_isIdentity_iff f).mp hf with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (hef rfl)
        | (refine ⟨.idE, (minCounterPG_isIdentity_iff .idE).mpr (Or.inr (Or.inr (Or.inl rfl))),
              trivial, trivial, fun u _ h1 h2 ↦ ?_⟩
           cases u <;> simp_all [minCounter_le_iff, minCounterLE])
        | (refine ⟨.zero, (minCounterPG_isIdentity_iff .zero).mpr (Or.inl rfl),
              trivial, trivial, fun u _ h1 h2 ↦ ?_⟩
           cases u <;> simp_all [minCounter_le_iff, minCounterLE])

private def minCounterCarrier : MinCounterG → NonUnitalSubring ℤ
  | .idD => ⊤
  | _ => ⊥

private noncomputable def minCounterAction : PartialOrderedAction minCounterPG ℤ where
  carrier := minCounterCarrier
  act g :=
    { toFun := fun x ↦ ⟨x.1, by
        let xv : ℤ := x.1
        have h : xv ∈ minCounterCarrier (minCounterPG.inv g) := x.2
        rw [minCounterPG_inv] at h
        cases g <;> exact h⟩
      invFun := fun x ↦ ⟨x.1, by
        let xv : ℤ := x.1
        have h : xv ∈ minCounterCarrier g := x.2
        rw [minCounterPG_inv]
        cases g <;> exact h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  ran_ideal g := fun ⦃x a⦄ ha ↦ by
    rw [minCounterPG_ran] at ha ⊢
    cases g <;> first
      | exact ⟨trivial, trivial⟩
      | (have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
         subst ha0; simp only [mul_zero, zero_mul]
         exact ⟨(⊥ : NonUnitalSubring ℤ).zero_mem, (⊥ : NonUnitalSubring ℤ).zero_mem⟩)
  le_ran g := fun ⦃a⦄ ha ↦ by
    rw [minCounterPG_ran]
    cases g <;> first | exact ha | exact trivial
  ideal_ran g := fun ⦃x a⦄ _ ha ↦ by
    cases g <;> first
      | exact ⟨trivial, trivial⟩
      | (have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
         subst ha0; simp only [mul_zero, zero_mul]
         exact ⟨(⊥ : NonUnitalSubring ℤ).zero_mem, (⊥ : NonUnitalSubring ℤ).zero_mem⟩)
  act_id := fun ⦃_⦄ _ _ ↦ rfl
  iSup_identities := eq_top_iff.mpr
    (le_iSup₂_of_le MinCounterG.idD
      ((minCounterPG_isIdentity_iff .idD).mpr (Or.inr (Or.inl rfl))) le_rfl)
  preimage_subset := fun ⦃g h⦄ hgh ⦃a⦄ ha hact ↦ by
    have hmul_val : minCounterPG.mul g h hgh = (minCounterMul? g h).get hgh := rfl
    change a ∈ minCounterCarrier (minCounterPG.inv g) at hact
    rw [hmul_val]; rw [minCounterPG_inv] at ha hact ⊢
    cases g <;> cases h <;>
      first
      | (simp [PartialGroupoid.comp_iff_isSome, minCounterPG, minCounterMul?] at hgh; done)
      | (dsimp only [minCounterMul?, Option.get_some, minCounterInvFun] at ha hact ⊢
         dsimp only [minCounterCarrier] at ha hact ⊢
         trivial)
  act_comp := fun ⦃_ _⦄ _ ⦃_⦄ _ _ _ ↦ rfl
  carrier_mono := fun ⦃g h⦄ hgh ⦃a⦄ ha ↦ by
    cases g <;> cases h <;>
      first | exact ha | exact False.elim hgh |
        (have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
         subst ha0; exact NonUnitalSubring.zero_mem _)
  act_mono := fun ⦃_ _⦄ _ ⦃_⦄ _ _ ↦ rfl

private lemma minCounterAction_isUnital : minCounterAction.IsUnital := fun g ↦ by
  cases g <;>
    first
    | exact ⟨1, trivial, fun a _ ↦ ⟨one_mul a, mul_one a⟩⟩
    | (refine ⟨0, (⊥ : NonUnitalSubring ℤ).zero_mem, fun a ha ↦ ?_⟩
       have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
       subst ha0; exact ⟨zero_mul 0, mul_zero 0⟩)

private lemma minCounterAction_isStrong :
    minCounterAction.IsStrong minCounterPG_isInductive.toIsOrderedGroupoid := by
  intro g e he hle
  let hOG := minCounterPG_isInductive.toIsOrderedGroupoid
  refine le_antisymm
    (le_inf ((minCounterAction.le_ran _).trans_eq
      (congrArg minCounterAction.carrier (hOG.ran_corestrict g e he hle)))
      (minCounterAction.carrier_mono (hOG.corestrict_le g e he hle))) ?_
  intro x ⟨hxe, hxg⟩
  have hle' : e ≤ minCounterRanFun g := by rwa [minCounterPG_ran] at hle
  rcases (minCounterPG_isIdentity_iff e).mp he with rfl | rfl | rfl | rfl
  · have hx0 : x = 0 := NonUnitalSubring.mem_bot.mp hxe
    subst hx0; exact NonUnitalSubring.zero_mem _
  · cases g with
    | idD =>
      have hcor : hOG.corestrict .idD .idD he hle = .idD :=
        (hOG.corestrict_unique he hle le_rfl (minCounterPG_ran .idD)).symm
      rwa [hcor]
    | morKInv =>
      have hx0 : x = 0 := NonUnitalSubring.mem_bot.mp hxg
      subst hx0; exact NonUnitalSubring.zero_mem _
    | zero | idE | idF | morK => exact False.elim hle'
  · have hx0 : x = 0 := NonUnitalSubring.mem_bot.mp hxe
    subst hx0; exact NonUnitalSubring.zero_mem _
  · have hx0 : x = 0 := NonUnitalSubring.mem_bot.mp hxe
    subst hx0; exact NonUnitalSubring.zero_mem _

private lemma minCounterAction_preservesIdemInf :
    minCounterAction.PreservesIdemInf minCounterPG_isInductive.toIsOrderedGroupoid := by
  rw [PartialOrderedAction.preservesIdemInf_iff]
  intro e f m he hf _ hme hmf hglb
  refine le_antisymm (le_inf (minCounterAction.carrier_mono hme)
    (minCounterAction.carrier_mono hmf)) ?_
  intro x ⟨hxe, hxf⟩
  rcases (minCounterPG_isIdentity_iff e).mp he with rfl | rfl | rfl | rfl
  · have hx0 : x = 0 := NonUnitalSubring.mem_bot.mp hxe
    subst hx0; exact NonUnitalSubring.zero_mem _
  · rcases (minCounterPG_isIdentity_iff f).mp hf with rfl | rfl | rfl | rfl
    · have hx0 : x = 0 := NonUnitalSubring.mem_bot.mp hxf
      subst hx0; exact NonUnitalSubring.zero_mem _
    · have hm_eq : m = .idD := le_antisymm hme (hglb .idD he le_rfl le_rfl)
      subst hm_eq; exact hxe
    · have hx0 : x = 0 := NonUnitalSubring.mem_bot.mp hxf
      subst hx0; exact NonUnitalSubring.zero_mem _
    · have hx0 : x = 0 := NonUnitalSubring.mem_bot.mp hxf
      subst hx0; exact NonUnitalSubring.zero_mem _
  · have hx0 : x = 0 := NonUnitalSubring.mem_bot.mp hxe
    subst hx0; exact NonUnitalSubring.zero_mem _
  · have hx0 : x = 0 := NonUnitalSubring.mem_bot.mp hxe
    subst hx0; exact NonUnitalSubring.zero_mem _

private lemma not_exists_isMinimalGlobalization_minCounter :
    ∀ (B : Type*) [NonUnitalRing B] (β : PartialOrderedAction minCounterPG B),
      IsEmpty (IsMinimalGlobalization minCounterPG_isInductive.toIsOrderedGroupoid
        minCounterAction B β) := by
  intro B _ β
  refine ⟨fun hmin ↦ ?_⟩
  let ed : minCounterPG.identities :=
    ⟨.idD, (minCounterPG_isIdentity_iff .idD).mpr (Or.inr (Or.inl rfl))⟩
  let x := hmin.emb ed ⟨1, trivial⟩
  have hx_ne : x.1 ≠ 0 := by
    intro hx0
    have hsub : x = 0 := Subtype.ext hx0
    rw [← map_zero (hmin.emb ed)] at hsub
    have h10 := congrArg Subtype.val (hmin.emb_injective ed hsub)
    exact one_ne_zero h10
  have hx_dom_morK : x.1 ∈ β.carrier (minCounterPG.dom .morK) := by
    have hm : x.1 ∈ β.carrier .idD := x.2
    rwa [minCounterPG_dom]
  have hx_inv : x.1 ∈ β.carrier (minCounterPG.inv .morK) :=
    mem_inv_of_mem_dom_id β.toPartialGroupoidAction hmin.isGlobal .morK hx_dom_morK
  let y := β.actVal .morK x.1 hx_inv
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h0 := (β.actVal_zero .morK).symm
    exact hx_ne (β.actVal_injective .morK (hy0.trans h0))
  have hy_idE : y ∈ β.carrier .idE := by
    have hm := β.actVal_mem .morK x.1 hx_inv
    rwa [hmin.isGlobal .morK, minCounterPG_ran] at hm
  have hy_idF : y ∈ (β.carrier .idF).toAddSubgroup :=
    β.carrier_mono (show (.idE : MinCounterG) ≤ .idF from trivial) hy_idE
  rw [hmin.min_span_eq .idF] at hy_idF
  have hy_zero : ∀ z, z ∈ AddSubgroup.closure
      {b : B | ∃ (h : MinCounterG) (_ : minCounterPG.ran h = minCounterPG.ran .idF)
        (d : minCounterAction.carrier (minCounterPG.dom h)),
        b = β.actVal h (hmin.emb ⟨minCounterPG.dom h, minCounterPG.isIdentity_dom h⟩ d).1
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hmin.isGlobal h
            (hmin.emb ⟨minCounterPG.dom h, minCounterPG.isIdentity_dom h⟩ d).2)} →
      z = 0 := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨h, hrh, d, rfl⟩ := hb
      rw [minCounterPG_ran, minCounterPG_ran] at hrh
      have hh : h = .idF := by
        cases h <;> first | rfl | simp [minCounterRanFun] at hrh
      subst hh
      have hd0 : d = 0 := by
        apply Subtype.ext
        let dv : ℤ := d.1
        have hd_mem : dv ∈ minCounterAction.carrier (minCounterPG.dom .idF) := d.2
        rw [minCounterPG_dom] at hd_mem
        exact NonUnitalSubring.mem_bot.mp hd_mem
      subst hd0
      have hz_emb :
          (hmin.emb ⟨minCounterPG.dom .idF, minCounterPG.isIdentity_dom .idF⟩ 0).1 = 0 :=
        congrArg Subtype.val (map_zero _)
      exact (β.actVal_congr hz_emb _ (β.carrier _).zero_mem).trans (β.actVal_zero .idF)
    | zero => rfl
    | add _ _ _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    | neg _ _ ih => rw [ih, neg_zero]
  exact hy_ne (hy_zero y hy_idF)

/-- Non-vacuity witness: there exist a finite nontrivial inductive (hence pseudoassociative)
groupoid $\mathcal{G}$, a nontrivial commutative ring $A$, and a preunital, unital, strong,
meet-preserving, pseudomultiplicative partial ordered action $\alpha$ of $\mathcal{G}$ on $A$. -/
theorem nonvacuous_minimalGlobalization_hypotheses :
    ∃ (G : Type) (_ : Fintype G) (_ : Nontrivial G) (𝒢 : PartialGroupoid G)
      (_ : PartialOrder G) (hI : 𝒢.IsInductiveGroupoid) (A : Type) (_ : CommRing A)
      (_ : Nontrivial A) (α : PartialOrderedAction 𝒢 A),
      IsPseudoassociative hI.toIsOrderedGroupoid ∧
      α.IsPreunital ∧ α.IsUnital ∧ α.IsStrong hI.toIsOrderedGroupoid ∧
      α.PreservesIdemInf hI.toIsOrderedGroupoid ∧
      α.IsPseudomultiplicative hI.toIsOrderedGroupoid := by
  have hNontrivG : Nontrivial MinCounterG := ⟨⟨.zero, .idD, by decide⟩⟩
  exact ⟨MinCounterG, inferInstance, hNontrivG, minCounterPG, inferInstance,
    minCounterPG_isInductive, ℤ, inferInstance, inferInstance, minCounterAction,
    IsInductiveGroupoid.isPseudoassociative minCounterPG_isInductive,
    minCounterAction_isUnital.toIsPreunital, minCounterAction_isUnital,
    minCounterAction_isStrong, minCounterAction_preservesIdemInf,
    isPseudomultiplicative_of_isStrong_preservesIdemInf
      minCounterPG_isInductive.toIsOrderedGroupoid minCounterAction
      minCounterAction_isStrong minCounterAction_preservesIdemInf⟩

/-- Disproof of universal minimal-globalization existence: it is not the case that every unital
(hence preunital), strong, meet-preserving, pseudomultiplicative partial ordered action of a
pseudoassociative (even finite inductive) ordered groupoid on a commutative ring admits a minimal
globalization. -/
theorem not_forall_exists_isMinimalGlobalization_iff_isUnital :
    ¬ (∀ (G : Type) (𝒢 : PartialGroupoid G) [PartialOrder G] (hOG : 𝒢.IsOrderedGroupoid)
        (A : Type) [NonUnitalRing A] (α : PartialOrderedAction 𝒢 A),
        IsPseudoassociative hOG → α.IsPreunital → α.IsStrong hOG →
        α.PreservesIdemInf hOG → α.IsPseudomultiplicative hOG →
        ((∃ (B : Type) (_ : NonUnitalRing B) (β : PartialOrderedAction 𝒢 B),
          Nonempty (IsMinimalGlobalization hOG α B β)) ↔ α.IsUnital)) := by
  intro hall
  have hiff := hall MinCounterG minCounterPG minCounterPG_isInductive.toIsOrderedGroupoid
    ℤ minCounterAction (IsInductiveGroupoid.isPseudoassociative minCounterPG_isInductive)
    minCounterAction_isUnital.toIsPreunital minCounterAction_isStrong
    minCounterAction_preservesIdemInf
    (isPseudomultiplicative_of_isStrong_preservesIdemInf
      minCounterPG_isInductive.toIsOrderedGroupoid minCounterAction
      minCounterAction_isStrong minCounterAction_preservesIdemInf)
  obtain ⟨B, _, β, ⟨hmin⟩⟩ := hiff.mpr minCounterAction_isUnital
  exact (not_exists_isMinimalGlobalization_minCounter B β).false hmin

end CounterexampleExistence

end Papers.arxiv_2402_16758
