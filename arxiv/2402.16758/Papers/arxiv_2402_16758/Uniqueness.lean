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

public import Papers.arxiv_2402_16758.CanonicalExistence

/-!
# Minimal Globalizations, Pseudoproducts, Strong Actions, and Pseudoassociativity

Formalizes minimal ordered globalizations, partial pseudoproducts on ordered groupoids,
pseudomultiplicative and strong partial ordered actions, and pseudoassociative ordered groupoids:
- Minimal ordered globalization (`IsMinimalGlobalization`,
  `IsMinimalGlobalization.carrier_eq_closure`).
- Partial pseudoproduct $*$ on an ordered groupoid (`HasPseudoproduct`, `meetDomRan`,
  `pseudoproduct`, `pseudoproduct_eq_mul_of_comp`, `pseudoproduct_of_isIdentity_left`,
  `pseudoproduct_of_isIdentity_right`, `inv_pseudoproduct`).
- Pseudomultiplicativity (`PartialOrderedAction.IsPseudomultiplicative`), meet preservation on
  identities (`PartialOrderedAction.PreservesIdemInf`), their equivalence with strong actions,
  counterexample showing `PreservesIdemInf` cannot be omitted, and restriction/meet carrier
  identities (`PartialOrderedAction.carrier_restrict_eq_inf`,
  `PartialOrderedAction.carrier_idemInf_eq_inf`).
- Pseudoassociative ordered groupoids (`IsPseudoassociative`,
  `IsOrderedGroupoid.pseudoproduct_assoc`, `IsPseudoassociative.pseudoproduct_assoc`,
  `IsInductiveGroupoid.isPseudoassociative`) and ambient translation maps (`minDomSet`,
  `minAmbientCarrier`, `minAmbientActVal`).

## Main declarations
- `Papers.arxiv_2402_16758.IsMinimalGlobalization`
- `Papers.arxiv_2402_16758.HasPseudoproduct`, `Papers.arxiv_2402_16758.pseudoproduct`
- `Papers.arxiv_2402_16758.PartialOrderedAction.IsPseudomultiplicative`
- `Papers.arxiv_2402_16758.PartialOrderedAction.PreservesIdemInf`
- `Papers.arxiv_2402_16758.isPseudomultiplicative_iff_isStrong_and_preservesIdemInf`
- `Papers.arxiv_2402_16758.exists_isStrong_not_isPseudomultiplicative_and_not_preservesIdemInf`
- `Papers.arxiv_2402_16758.PartialOrderedAction.carrier_restrict_eq_inf`
- `Papers.arxiv_2402_16758.IsPseudoassociative`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Section 4, Definition 4.1 (lines 416–422): `IsMinimalGlobalization`.
  - Section 4, pseudoproduct (lines 426–432): `HasPseudoproduct`, `meetDomRan`, `pseudoproduct`,
    `pseudoproduct_eq_mul_of_comp`, `pseudoproduct_of_isIdentity_left`,
    `pseudoproduct_of_isIdentity_right`, `inv_pseudoproduct`.
  - Section 4, Lemma 4.2 (`\label{condequivacparcialforte}`, lines 434–476):
    `PartialOrderedAction.IsPseudomultiplicative`, `PartialOrderedAction.PreservesIdemInf`,
    `isPseudomultiplicative_of_isStrong_preservesIdemInf`,
    `isStrong_and_preservesIdemInf_of_isPseudomultiplicative`,
    `isStrong_of_isPseudomultiplicative`,
    `isPseudomultiplicative_iff_isStrong_and_preservesIdemInf`,
    `exists_isStrong_not_isPseudomultiplicative_and_not_preservesIdemInf`.
  - Section 4, Remark 4.3 & trivial-order note (lines 478–483): `mem_inf_pseudoproduct_iff`,
    `PartialOrderedAction.isStrong_of_le_imp_eq`.
  - Section 4, Lemma 4.4 (`\label{lemaacforte}`, lines 484–496):
    `PartialOrderedAction.carrier_restrict_eq_inf`,
    `PartialOrderedAction.carrier_idemInf_eq_inf`.
  - Section 4, Definition 4.5 & Remark 4.6 (lines 498–504): `IsPseudoassociative`,
    `IsOrderedGroupoid.pseudoproduct_assoc`, `IsPseudoassociative.pseudoproduct_assoc`,
    `IsInductiveGroupoid.isPseudoassociative`.
  - Section 4, ambient pseudoproduct translation maps (lines 512–529): `minDomSet`,
    `minAmbientCarrier`, `minAmbientActVal`, `minAmbientActVal_pseudoproduct_apply`,
    `minAmbientActVal_mul_apply`.

## Formalization Notes
- In Lemma 4.2 (`\label{condequivacparcialforte}`, `main.tex:434–468`) and Lemma 4.4(ii)
  (`\label{lemaacforte}`, `main.tex:489–495`), the proof of the forward implication (`IsStrong`
  implies condition `(PS)`) invokes $A_{d(g) \wedge r(h)} = A_{d(g)} \cap A_{r(h)}$ at line 451,
  while the proof of Lemma 4.4(ii) derives $A_{e \wedge f} = A_e \cap A_f$ from `(PS)` at line
  495. Without explicit meet preservation on identities (`PreservesIdemInf`), a global unital
  strong P.O. action of the 3-element inductive groupoid $\{0, e, f\}$ ($e \wedge f = 0$) on
  $\mathbb{Z}$ with $A_0 = \bot$ and $A_e = A_f = \top$ refutes both literal statements
  (`exists_isStrong_not_isPseudomultiplicative_and_not_preservesIdemInf`). Adding
  `PreservesIdemInf` yields the exact equivalence
  `isPseudomultiplicative_iff_isStrong_and_preservesIdemInf`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

universe u v w

/-! ### 1. Minimal Ordered Globalization -/

/-- An ordered globalization $\beta = (B_g, \beta_g)_{g \in \mathcal{G}}$ of a partial ordered
action $\alpha$ on $A$ is a *minimal globalization* if
$B_g = \sum_{r(h) = r(g)} \beta_h(\varphi_{d(h)}(A_{d(h)}))$ for every $g \in \mathcal{G}$. -/
structure IsMinimalGlobalization {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    (hOG : 𝒢.IsOrderedGroupoid) {A : Type v} [NonUnitalRing A]
    (α : PartialOrderedAction 𝒢 A) (B : Type w) [NonUnitalRing B]
    (β : PartialOrderedAction 𝒢 B) extends IsGlobalization hOG α B β where
  /-- Additive generation $B_g = \sum_{r(h) = r(g)} \beta_h(\varphi_{d(h)}(A_{d(h)}))$. -/
  min_span_eq : ∀ g : G,
    (β.carrier g).toAddSubgroup = AddSubgroup.closure
      {b : B | ∃ (h : G) (_ : 𝒢.ran h = 𝒢.ran g) (d : α.carrier (𝒢.dom h)),
        b = β.actVal h (emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction isGlobal h
            (emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2)}

/-- Subring closure formulation implied by `IsMinimalGlobalization.min_span_eq`. -/
lemma IsMinimalGlobalization.carrier_eq_closure {G : Type u} {𝒢 : PartialGroupoid G}
    [PartialOrder G] {hOG : 𝒢.IsOrderedGroupoid} {A : Type v} [NonUnitalRing A]
    {α : PartialOrderedAction 𝒢 A} {B : Type w} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hmin : IsMinimalGlobalization hOG α B β) (g : G) :
    β.carrier g = NonUnitalSubring.closure
      {b : B | ∃ (h : G) (_ : 𝒢.ran h = 𝒢.ran g) (d : α.carrier (𝒢.dom h)),
        b = β.actVal h (hmin.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hmin.isGlobal h
            (hmin.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2)} := by
  apply le_antisymm
  · intro x hx
    have hx_add : x ∈ (β.carrier g).toAddSubgroup := hx
    clear hx
    rw [hmin.min_span_eq g] at hx_add
    induction hx_add using AddSubgroup.closure_induction with
    | mem b hb => exact NonUnitalSubring.subset_closure hb
    | zero => exact NonUnitalSubring.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => exact NonUnitalSubring.add_mem _ ih₁ ih₂
    | neg _ _ ih => exact NonUnitalSubring.neg_mem _ ih
  · refine NonUnitalSubring.closure_le.mpr fun b hb ↦ ?_
    have hb_add : b ∈ AddSubgroup.closure _ := AddSubgroup.subset_closure hb
    rwa [← hmin.min_span_eq g] at hb_add

/-! ### 2. Pseudoproduct on Ordered Groupoids -/

section Pseudoproduct

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]

/-- Existence of a greatest lower bound in $\mathcal{G}_0$ for $d(g)$ and $r(h)$, i.e. the
condition that the pseudoproduct $g * h$ is defined. -/
def HasPseudoproduct (_hOG : 𝒢.IsOrderedGroupoid) (g h : G) : Prop :=
  ∃ m : G, 𝒢.IsIdentity m ∧ m ≤ 𝒢.dom g ∧ m ≤ 𝒢.ran h ∧
    ∀ u : G, 𝒢.IsIdentity u → u ≤ 𝒢.dom g → u ≤ 𝒢.ran h → u ≤ m

@[simp] lemma hasPseudoproduct_iff (hOG : 𝒢.IsOrderedGroupoid) (g h : G) :
    HasPseudoproduct hOG g h ↔
      ∃ m : G, 𝒢.IsIdentity m ∧ m ≤ 𝒢.dom g ∧ m ≤ 𝒢.ran h ∧
        ∀ u : G, 𝒢.IsIdentity u → u ≤ 𝒢.dom g → u ≤ 𝒢.ran h → u ≤ m := by
  unfold HasPseudoproduct; rfl

/-- Greatest lower bound $d(g) \wedge r(h) \in \mathcal{G}_0$ when `HasPseudoproduct hOG g h`. -/
noncomputable def meetDomRan (hOG : 𝒢.IsOrderedGroupoid) (g h : G)
    (hp : HasPseudoproduct hOG g h) : G :=
  Classical.choose hp

lemma meetDomRan_isIdentity (hOG : 𝒢.IsOrderedGroupoid) (g h : G) (hp : HasPseudoproduct hOG g h) :
    𝒢.IsIdentity (meetDomRan hOG g h hp) := (Classical.choose_spec hp).1

lemma meetDomRan_le_dom (hOG : 𝒢.IsOrderedGroupoid) (g h : G) (hp : HasPseudoproduct hOG g h) :
    meetDomRan hOG g h hp ≤ 𝒢.dom g := (Classical.choose_spec hp).2.1

lemma meetDomRan_le_ran (hOG : 𝒢.IsOrderedGroupoid) (g h : G) (hp : HasPseudoproduct hOG g h) :
    meetDomRan hOG g h hp ≤ 𝒢.ran h := (Classical.choose_spec hp).2.2.1

lemma le_meetDomRan (hOG : 𝒢.IsOrderedGroupoid) {g h u : G}
    (hp : HasPseudoproduct hOG g h) (hud : u ≤ 𝒢.dom g) (hur : u ≤ 𝒢.ran h) :
    u ≤ meetDomRan hOG g h hp :=
  (Classical.choose_spec hp).2.2.2 u
    (hOG.isIdentity_of_le hud (𝒢.isIdentity_dom g)) hud hur

lemma meetDomRan_unique (hOG : 𝒢.IsOrderedGroupoid) {g h m : G}
    (hp : HasPseudoproduct hOG g h) (hmd : m ≤ 𝒢.dom g) (hmr : m ≤ 𝒢.ran h)
    (hglb : ∀ u : G, 𝒢.IsIdentity u → u ≤ 𝒢.dom g → u ≤ 𝒢.ran h → u ≤ m) :
    m = meetDomRan hOG g h hp :=
  le_antisymm (le_meetDomRan hOG hp hmd hmr)
    (hglb _ (meetDomRan_isIdentity hOG g h hp)
      (meetDomRan_le_dom hOG g h hp) (meetDomRan_le_ran hOG g h hp))

lemma hasPseudoproduct_inv_iff (hOG : 𝒢.IsOrderedGroupoid) (g h : G) :
    HasPseudoproduct hOG (𝒢.inv h) (𝒢.inv g) ↔ HasPseudoproduct hOG g h := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, hmd, hmr, hglb⟩
    rw [𝒢.dom_inv] at hmd; rw [𝒢.ran_inv] at hmr
    exact ⟨m, hm, hmr, hmd, fun u hu hud hur ↦
      hglb u hu (by rw [𝒢.dom_inv]; exact hur) (by rw [𝒢.ran_inv]; exact hud)⟩
  · rintro ⟨m, hm, hmd, hmr, hglb⟩
    exact ⟨m, hm, by rw [𝒢.dom_inv]; exact hmr, by rw [𝒢.ran_inv]; exact hmd,
      fun u hu hud hur ↦ hglb u hu (by rwa [𝒢.ran_inv] at hur) (by rwa [𝒢.dom_inv] at hud)⟩

lemma meetDomRan_inv (hOG : 𝒢.IsOrderedGroupoid) (g h : G) (hp : HasPseudoproduct hOG g h)
    (hp' : HasPseudoproduct hOG (𝒢.inv h) (𝒢.inv g) := (hasPseudoproduct_inv_iff hOG g h).mpr hp) :
    meetDomRan hOG (𝒢.inv h) (𝒢.inv g) hp' = meetDomRan hOG g h hp :=
  meetDomRan_unique hOG hp
    (by rw [← 𝒢.ran_inv g]; exact meetDomRan_le_ran hOG (𝒢.inv h) (𝒢.inv g) hp')
    (by rw [← 𝒢.dom_inv h]; exact meetDomRan_le_dom hOG (𝒢.inv h) (𝒢.inv g) hp')
    (fun _ _ hud hur ↦ le_meetDomRan hOG hp'
      (by rw [𝒢.dom_inv]; exact hur) (by rw [𝒢.ran_inv]; exact hud))

lemma hasPseudoproduct_of_comp (hOG : 𝒢.IsOrderedGroupoid) {g h : G} (hgh : 𝒢.Comp g h) :
    HasPseudoproduct hOG g h :=
  ⟨𝒢.dom g, 𝒢.isIdentity_dom g, le_rfl, (𝒢.comp_iff_dom_eq_ran.mp hgh).le, fun _ _ hud _ ↦ hud⟩

lemma meetDomRan_of_comp (hOG : 𝒢.IsOrderedGroupoid) {g h : G} (hgh : 𝒢.Comp g h)
    (hp : HasPseudoproduct hOG g h := hasPseudoproduct_of_comp hOG hgh) :
    meetDomRan hOG g h hp = 𝒢.dom g :=
  (meetDomRan_unique hOG hp le_rfl (𝒢.comp_iff_dom_eq_ran.mp hgh).le
    (fun _ _ hud _ ↦ hud)).symm

/-- Partial pseudoproduct $g * h := (g \mid e)(e \mid h)$ where $e = d(g) \wedge r(h)$. -/
noncomputable def pseudoproduct (hOG : 𝒢.IsOrderedGroupoid) (g h : G)
    (hp : HasPseudoproduct hOG g h) : G :=
  let e := meetDomRan hOG g h hp
  have he : 𝒢.IsIdentity e := meetDomRan_isIdentity hOG g h hp
  𝒢.mul (hOG.restrict g e he (meetDomRan_le_dom hOG g h hp))
    (hOG.corestrict h e he (meetDomRan_le_ran hOG g h hp))
    (𝒢.comp_iff_dom_eq_ran.mpr ((hOG.dom_restrict g e he _).trans
      (hOG.ran_corestrict h e he _).symm))

lemma pseudoproduct_def (hOG : 𝒢.IsOrderedGroupoid) (g h : G)
    (hp : HasPseudoproduct hOG g h) :
    pseudoproduct hOG g h hp =
      let e := meetDomRan hOG g h hp
      let he := meetDomRan_isIdentity hOG g h hp
      𝒢.mul (hOG.restrict g e he (meetDomRan_le_dom hOG g h hp))
        (hOG.corestrict h e he (meetDomRan_le_ran hOG g h hp))
        (𝒢.comp_iff_dom_eq_ran.mpr ((hOG.dom_restrict g e he _).trans
          (hOG.ran_corestrict h e he _).symm)) := by
  unfold pseudoproduct; rfl

lemma dom_pseudoproduct (hOG : 𝒢.IsOrderedGroupoid) (g h : G)
    (hp : HasPseudoproduct hOG g h) :
    𝒢.dom (pseudoproduct hOG g h hp) =
      𝒢.dom (hOG.corestrict h (meetDomRan hOG g h hp)
        (meetDomRan_isIdentity hOG g h hp) (meetDomRan_le_ran hOG g h hp)) := by
  simp only [pseudoproduct_def, 𝒢.dom_mul]

lemma ran_pseudoproduct (hOG : 𝒢.IsOrderedGroupoid) (g h : G)
    (hp : HasPseudoproduct hOG g h) :
    𝒢.ran (pseudoproduct hOG g h hp) =
      𝒢.ran (hOG.restrict g (meetDomRan hOG g h hp)
        (meetDomRan_isIdentity hOG g h hp) (meetDomRan_le_dom hOG g h hp)) := by
  simp only [pseudoproduct_def, 𝒢.ran_mul]

omit [PartialOrder G] in
private lemma partial_mul_eq_of_eq {a₁ a₂ b₁ b₂ : G}
    (h1 : 𝒢.Comp a₁ b₁) (h2 : 𝒢.Comp a₂ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    𝒢.mul a₁ b₁ h1 = 𝒢.mul a₂ b₂ h2 := by
  subst ha; subst hb; rfl

/-- On composable pairs $(g, h) \in \mathcal{G}_2$, the pseudoproduct $g * h$ coincides with the
groupoid product $gh$. -/
theorem pseudoproduct_eq_mul_of_comp (hOG : 𝒢.IsOrderedGroupoid) {g h : G}
    (hgh : 𝒢.Comp g h)
    (hp : HasPseudoproduct hOG g h := hasPseudoproduct_of_comp hOG hgh) :
    pseudoproduct hOG g h hp = 𝒢.mul g h hgh := by
  have he_eq : meetDomRan hOG g h hp = 𝒢.dom g := meetDomRan_of_comp hOG hgh hp
  exact partial_mul_eq_of_eq _ hgh
    (hOG.restrict_unique _ _ le_rfl he_eq.symm).symm
    (hOG.corestrict_unique _ _ le_rfl
      ((𝒢.comp_iff_dom_eq_ran.mp hgh).symm.trans he_eq.symm)).symm

/-- Left pseudoproduct with an identity $e \in \mathcal{G}_0$: $e * h = ((e \wedge r(h)) \mid h)$.
-/
theorem pseudoproduct_of_isIdentity_left (hOG : 𝒢.IsOrderedGroupoid) {e h : G}
    (he : 𝒢.IsIdentity e) (hp : HasPseudoproduct hOG e h) :
    pseudoproduct hOG e h hp =
      hOG.corestrict h (meetDomRan hOG e h hp)
        (meetDomRan_isIdentity hOG e h hp) (meetDomRan_le_ran hOG e h hp) := by
  let m := meetDomRan hOG e h hp
  have hm_id := meetDomRan_isIdentity hOG e h hp
  have hmc : 𝒢.Comp m (hOG.corestrict h m hm_id (meetDomRan_le_ran hOG e h hp)) :=
    𝒢.comp_iff_dom_eq_ran.mpr
      ((𝒢.dom_eq_of_isIdentity hm_id).trans (hOG.ran_corestrict h m hm_id _).symm)
  exact (partial_mul_eq_of_eq _ hmc (hOG.restrict_of_isIdentity he hm_id _) rfl).trans
    (𝒢.mul_left_of_isIdentity hm_id hmc)

lemma hasPseudoproduct_of_isIdentity_le_left (hOG : 𝒢.IsOrderedGroupoid) {e h : G}
    (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran h) : HasPseudoproduct hOG e h :=
  ⟨e, he, (𝒢.dom_eq_of_isIdentity he).ge, hle,
    fun _ _ hud _ ↦ hud.trans_eq (𝒢.dom_eq_of_isIdentity he)⟩

/-- Left pseudoproduct with an identity $e \le r(h)$: $e * h = (e \mid h)$. -/
theorem pseudoproduct_of_isIdentity_le_left (hOG : 𝒢.IsOrderedGroupoid) {e h : G}
    (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran h)
    (hp : HasPseudoproduct hOG e h := hasPseudoproduct_of_isIdentity_le_left hOG he hle) :
    pseudoproduct hOG e h hp = hOG.corestrict h e he hle := by
  have hm_eq : meetDomRan hOG e h hp = e :=
    (meetDomRan_unique hOG hp (𝒢.dom_eq_of_isIdentity he).ge hle
      (fun _ _ hud _ ↦ hud.trans_eq (𝒢.dom_eq_of_isIdentity he))).symm
  exact (pseudoproduct_of_isIdentity_left hOG he hp).trans
    (hOG.corestrict_unique he hle (hOG.corestrict_le h _ _ _)
      ((hOG.ran_corestrict h _ _ _).trans hm_eq))

/-- Right pseudoproduct with an identity $f \in \mathcal{G}_0$: $g * f = (g \mid (d(g) \wedge f))$.
-/
theorem pseudoproduct_of_isIdentity_right (hOG : 𝒢.IsOrderedGroupoid) {g f : G}
    (hf : 𝒢.IsIdentity f) (hp : HasPseudoproduct hOG g f) :
    pseudoproduct hOG g f hp =
      hOG.restrict g (meetDomRan hOG g f hp)
        (meetDomRan_isIdentity hOG g f hp) (meetDomRan_le_dom hOG g f hp) := by
  let m := meetDomRan hOG g f hp
  have hm_id := meetDomRan_isIdentity hOG g f hp
  have hrm : 𝒢.Comp (hOG.restrict g m hm_id (meetDomRan_le_dom hOG g f hp)) m :=
    𝒢.comp_iff_dom_eq_ran.mpr
      ((hOG.dom_restrict g m hm_id _).trans (𝒢.ran_eq_of_isIdentity hm_id).symm)
  exact (partial_mul_eq_of_eq _ hrm rfl (hOG.corestrict_of_isIdentity hf hm_id _)).trans
    (𝒢.mul_right_of_isIdentity hm_id hrm)

lemma hasPseudoproduct_of_isIdentity_le_right (hOG : 𝒢.IsOrderedGroupoid) {g f : G}
    (hf : 𝒢.IsIdentity f) (hle : f ≤ 𝒢.dom g) : HasPseudoproduct hOG g f :=
  ⟨f, hf, hle, (𝒢.ran_eq_of_isIdentity hf).ge,
    fun _ _ _ hur ↦ hur.trans_eq (𝒢.ran_eq_of_isIdentity hf)⟩

/-- Right pseudoproduct with an identity $f \le d(g)$: $g * f = (g \mid f)$. -/
theorem pseudoproduct_of_isIdentity_le_right (hOG : 𝒢.IsOrderedGroupoid) {g f : G}
    (hf : 𝒢.IsIdentity f) (hle : f ≤ 𝒢.dom g)
    (hp : HasPseudoproduct hOG g f := hasPseudoproduct_of_isIdentity_le_right hOG hf hle) :
    pseudoproduct hOG g f hp = hOG.restrict g f hf hle := by
  have hm_eq : meetDomRan hOG g f hp = f :=
    (meetDomRan_unique hOG hp hle (𝒢.ran_eq_of_isIdentity hf).ge
      (fun _ _ _ hur ↦ hur.trans_eq (𝒢.ran_eq_of_isIdentity hf))).symm
  exact (pseudoproduct_of_isIdentity_right hOG hf hp).trans
    (hOG.restrict_unique hf hle (hOG.restrict_le g _ _ _)
      ((hOG.dom_restrict g _ _ _).trans hm_eq))

/-- Anti-multiplicativity of inversion on pseudoproducts: $(g * h)^{-1} = h^{-1} * g^{-1}$. -/
theorem inv_pseudoproduct (hOG : 𝒢.IsOrderedGroupoid) (g h : G)
    (hp : HasPseudoproduct hOG g h)
    (hp' : HasPseudoproduct hOG (𝒢.inv h) (𝒢.inv g) :=
      (hasPseudoproduct_inv_iff hOG g h).mpr hp) :
    𝒢.inv (pseudoproduct hOG g h hp) = pseudoproduct hOG (𝒢.inv h) (𝒢.inv g) hp' := by
  have hef := (meetDomRan_inv hOG g h hp hp').symm
  rw [pseudoproduct_def, 𝒢.inv_mul, pseudoproduct_def]
  exact partial_mul_eq_of_eq _ _
    (hOG.restrict_unique _ _ (by rw [hOG.inv_corestrict]; exact hOG.restrict_le _ _ _ _)
      (by rw [𝒢.dom_inv, hOG.ran_corestrict]; exact hef))
    (hOG.corestrict_unique _ _ (by rw [hOG.inv_restrict]; exact hOG.corestrict_le _ _ _ _)
      (by rw [𝒢.ran_inv, hOG.dom_restrict]; exact hef))

end Pseudoproduct

/-! ### 3. Pseudomultiplicativity, Meet Preservation, and Strong P.O. Actions -/

section ConditionPS

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
  {A : Type v} [NonUnitalRing A]

/-- A partial ordered action $\alpha$ is *pseudomultiplicative* (condition `(PS)`) if
$\alpha_g \circ \alpha_h = \alpha_{g*h} \circ \mathrm{Id}_{A_{h^{-1}}}$ whenever $g * h$ is
defined. -/
def PartialOrderedAction.IsPseudomultiplicative (hOG : 𝒢.IsOrderedGroupoid)
    (α : PartialOrderedAction 𝒢 A) : Prop :=
  ∀ (g h : G) (hp : HasPseudoproduct hOG g h),
    let gh := pseudoproduct hOG g h hp
    (∀ ⦃a : A⦄ (ha : a ∈ α.carrier (𝒢.inv h)),
      α.actVal h a ha ∈ α.carrier (𝒢.inv g) ↔ a ∈ α.carrier (𝒢.inv gh)) ∧
    (∀ ⦃a : A⦄ (ha : a ∈ α.carrier (𝒢.inv h))
      (hha : α.actVal h a ha ∈ α.carrier (𝒢.inv g))
      (hgha : a ∈ α.carrier (𝒢.inv gh)),
      α.actVal g (α.actVal h a ha) hha = α.actVal gh a hgha)

@[simp] lemma PartialOrderedAction.isPseudomultiplicative_iff (hOG : 𝒢.IsOrderedGroupoid)
    (α : PartialOrderedAction 𝒢 A) :
    α.IsPseudomultiplicative hOG ↔
      ∀ (g h : G) (hp : HasPseudoproduct hOG g h),
        let gh := pseudoproduct hOG g h hp
        (∀ ⦃a : A⦄ (ha : a ∈ α.carrier (𝒢.inv h)),
          α.actVal h a ha ∈ α.carrier (𝒢.inv g) ↔ a ∈ α.carrier (𝒢.inv gh)) ∧
        (∀ ⦃a : A⦄ (ha : a ∈ α.carrier (𝒢.inv h))
          (hha : α.actVal h a ha ∈ α.carrier (𝒢.inv g))
          (hgha : a ∈ α.carrier (𝒢.inv gh)),
          α.actVal g (α.actVal h a ha) hha = α.actVal gh a hgha) := Iff.rfl

/-- Meet-preservation on identities: $A_{e \wedge f} = A_e \cap A_f$ whenever $e, f \in
\mathcal{G}_0$ admit a greatest lower bound $e \wedge f$ in $\mathcal{G}_0$. -/
def PartialOrderedAction.PreservesIdemInf (_hOG : 𝒢.IsOrderedGroupoid)
    (α : PartialOrderedAction 𝒢 A) : Prop :=
  ∀ (e f m : G) (_he : 𝒢.IsIdentity e) (_hf : 𝒢.IsIdentity f),
    𝒢.IsIdentity m → m ≤ e → m ≤ f →
    (∀ u : G, 𝒢.IsIdentity u → u ≤ e → u ≤ f → u ≤ m) →
    α.carrier m = α.carrier e ⊓ α.carrier f

@[simp] lemma PartialOrderedAction.preservesIdemInf_iff (hOG : 𝒢.IsOrderedGroupoid)
    (α : PartialOrderedAction 𝒢 A) :
    α.PreservesIdemInf hOG ↔
      ∀ (e f m : G) (_he : 𝒢.IsIdentity e) (_hf : 𝒢.IsIdentity f),
        𝒢.IsIdentity m → m ≤ e → m ≤ f →
        (∀ u : G, 𝒢.IsIdentity u → u ≤ e → u ≤ f → u ≤ m) →
        α.carrier m = α.carrier e ⊓ α.carrier f := Iff.rfl

lemma PartialOrderedAction.preservesIdemInf_apply {hOG : 𝒢.IsOrderedGroupoid}
    {α : PartialOrderedAction 𝒢 A} (hInf : α.PreservesIdemInf hOG)
    {e f m : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f)
    (hm_id : 𝒢.IsIdentity m) (hme : m ≤ e) (hmf : m ≤ f)
    (hglb : ∀ u : G, 𝒢.IsIdentity u → u ≤ e → u ≤ f → u ≤ m) :
    α.carrier m = α.carrier e ⊓ α.carrier f :=
  hInf e f m he hf hm_id hme hmf hglb

/-- When $\mathcal{G}$ is trivially ordered ($x \le y \implies x = y$), every partial ordered
action of $\mathcal{G}$ is strong. -/
theorem PartialOrderedAction.isStrong_of_le_imp_eq (hOG : 𝒢.IsOrderedGroupoid)
    (α : PartialOrderedAction 𝒢 A) (htriv : ∀ ⦃x y : G⦄, x ≤ y → x = y) :
    α.IsStrong hOG := by
  intro g e he hle
  have he_eq : e = 𝒢.ran g := htriv hle
  have hcor : hOG.corestrict g e he hle = g :=
    (hOG.corestrict_unique he hle le_rfl he_eq.symm).symm
  rw [hcor, he_eq]
  exact (inf_eq_right.mpr (α.le_ran g)).symm

/-- If $\alpha$ is strong and $e \le d(g)$, then $A_{(g \mid e)} = A_g \cap A_{r(g \mid e)}$. -/
theorem PartialOrderedAction.carrier_restrict_eq_inf (hOG : 𝒢.IsOrderedGroupoid)
    {α : PartialOrderedAction 𝒢 A} (hStrong : α.IsStrong hOG)
    (g e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom g) :
    α.carrier (hOG.restrict g e he hle) =
      α.carrier g ⊓ α.carrier (𝒢.ran (hOG.restrict g e he hle)) := by
  conv_lhs => rw [← hOG.corestrict_ran_restrict g e he hle]
  rw [hStrong g _ (𝒢.isIdentity_ran _) (hOG.ran_mono (hOG.restrict_le g e he hle)), inf_comm]

/-- If $\alpha$ is strong and preserves meets of identities, then $A_{e \wedge f} = A_e \cap A_f$.
-/
theorem PartialOrderedAction.carrier_idemInf_eq_inf (hOG : 𝒢.IsOrderedGroupoid)
    {α : PartialOrderedAction 𝒢 A} (_hStrong : α.IsStrong hOG)
    (hInf : α.PreservesIdemInf hOG)
    {e f m : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f)
    (hm_id : 𝒢.IsIdentity m) (hme : m ≤ e) (hmf : m ≤ f)
    (hglb : ∀ u : G, 𝒢.IsIdentity u → u ≤ e → u ≤ f → u ≤ m) :
    α.carrier m = α.carrier e ⊓ α.carrier f :=
  hInf e f m he hf hm_id hme hmf hglb

private lemma carrier_inv_inf_eq_restricted (hOG : 𝒢.IsOrderedGroupoid)
    {α : PartialOrderedAction 𝒢 A} (hStrong : α.IsStrong hOG) (hInf : α.PreservesIdemInf hOG)
    (g h : G) (hp : HasPseudoproduct hOG g h) :
    let e := meetDomRan hOG g h hp
    let he := meetDomRan_isIdentity hOG g h hp
    α.carrier (𝒢.inv g) ⊓ α.carrier h =
      α.carrier (𝒢.inv (hOG.restrict g e he (meetDomRan_le_dom hOG g h hp))) ⊓
        α.carrier (hOG.corestrict h e he (meetDomRan_le_ran hOG g h hp)) := by
  intro e he
  have he_inf := hInf (𝒢.dom g) (𝒢.ran h) e (𝒢.isIdentity_dom g) (𝒢.isIdentity_ran h) he
    (meetDomRan_le_dom hOG g h hp) (meetDomRan_le_ran hOG g h hp)
    (fun _ _ hud hur ↦ le_meetDomRan hOG hp hud hur)
  have hge_inv : α.carrier (𝒢.inv (hOG.restrict g e he (meetDomRan_le_dom hOG g h hp))) =
      α.carrier e ⊓ α.carrier (𝒢.inv g) := by
    rw [hOG.inv_restrict g e he _]
    exact hStrong (𝒢.inv g) e he (by rw [𝒢.ran_inv]; exact meetDomRan_le_dom hOG g h hp)
  rw [hge_inv, hStrong h e he (meetDomRan_le_ran hOG g h hp)]
  refine le_antisymm ?_ fun x ⟨⟨_, hxg⟩, ⟨_, hxh⟩⟩ ↦ ⟨hxg, hxh⟩
  intro x ⟨hxg, hxh⟩
  have hxe : x ∈ α.carrier e := he_inf ▸ ⟨α.le_dom g hxg, α.le_ran h hxh⟩
  exact ⟨⟨hxe, hxg⟩, ⟨hxe, hxh⟩⟩

/-- Every strong, meet-preserving partial ordered action is pseudomultiplicative. -/
theorem isPseudomultiplicative_of_isStrong_preservesIdemInf (hOG : 𝒢.IsOrderedGroupoid)
    (α : PartialOrderedAction 𝒢 A) (hStrong : α.IsStrong hOG)
    (hInf : α.PreservesIdemInf hOG) :
    α.IsPseudomultiplicative hOG := by
  intro g h hp
  let e := meetDomRan hOG g h hp
  have he := meetDomRan_isIdentity hOG g h hp
  let ge := hOG.restrict g e he (meetDomRan_le_dom hOG g h hp)
  let eh := hOG.corestrict h e he (meetDomRan_le_ran hOG g h hp)
  have hcomp : 𝒢.Comp ge eh :=
    𝒢.comp_iff_dom_eq_ran.mpr ((hOG.dom_restrict g e he _).trans (hOG.ran_corestrict h e he _).symm)
  have hgh_eq : pseudoproduct hOG g h hp = 𝒢.mul ge eh hcomp := rfl
  have hge_le : ge ≤ g := hOG.restrict_le g e he (meetDomRan_le_dom hOG g h hp)
  have heh_le : eh ≤ h := hOG.corestrict_le h e he (meetDomRan_le_ran hOG g h hp)
  have hinf_eq := carrier_inv_inf_eq_restricted hOG hStrong hInf g h hp
  have hstep : ∀ {a : A} (ha : a ∈ α.carrier (𝒢.inv h))
      (hha : α.actVal h a ha ∈ α.carrier (𝒢.inv g)),
      ∃ (ha_eh : a ∈ α.carrier (𝒢.inv eh)), α.actVal eh a ha_eh ∈ α.carrier (𝒢.inv ge) := by
    intro a ha hha
    have hmem1 : α.actVal h a ha ∈ α.carrier (𝒢.inv ge) ⊓ α.carrier eh :=
      hinf_eq ▸ ⟨hha, α.actVal_mem h a ha⟩
    have ha_eh : a ∈ α.carrier (𝒢.inv eh) := by
      have hm := α.actVal_mem (𝒢.inv eh) (α.actVal h a ha) (α.mem_inv_inv hmem1.2)
      have heq := (α.actVal_eq_of_le hOG (hOG.inv_mono heh_le) (α.actVal h a ha)
        (α.mem_inv_inv hmem1.2) (α.mem_inv_inv (α.actVal_mem h a ha))).trans
        (α.actVal_inv_actVal h a ha)
      rwa [heq] at hm
    exact ⟨ha_eh, by rw [α.actVal_eq_of_le hOG heh_le a ha_eh ha]; exact hmem1.1⟩
  refine ⟨fun a ha ↦ ⟨fun hha ↦ ?_, fun hgha ↦ ?_⟩, fun a ha hha hgha ↦ ?_⟩
  · obtain ⟨ha_eh, hact_eh⟩ := hstep ha hha
    exact hgh_eq.symm ▸ α.preimage_subset hcomp ha_eh hact_eh
  · rw [hgh_eq] at hgha
    have ha_eh : a ∈ α.carrier (𝒢.inv eh) := by
      have hinv_eq := hOG.inv_corestrict h e he (meetDomRan_le_ran hOG g h hp)
      change a ∈ α.carrier (𝒢.inv (hOG.corestrict h e he _))
      rw [hinv_eq, α.carrier_restrict_eq_inf hOG hStrong (𝒢.inv h) e he
        (by rw [𝒢.dom_inv]; exact meetDomRan_le_ran hOG g h hp)]
      refine ⟨ha, ?_⟩
      rw [← hinv_eq, 𝒢.ran_inv, ← 𝒢.dom_mul hcomp]
      exact α.le_dom (𝒢.mul ge eh hcomp) hgha
    have hcomp_inv : 𝒢.Comp (𝒢.inv eh) (𝒢.inv ge) := 𝒢.comp_inv_iff.mpr hcomp
    obtain ⟨_, _, hact_ge⟩ := (α.mem_inf_mul_iff hcomp_inv).mp
      ⟨ha_eh, (𝒢.inv_mul hcomp).symm ▸ hgha⟩
    have hact_eh : α.actVal eh a ha_eh ∈ α.carrier (𝒢.inv ge) := by
      rwa [α.actVal_heq (𝒢.inv_inv eh) (α.mem_inv_inv ha_eh) ha_eh] at hact_ge
    have hmem2 : α.actVal h a ha ∈ α.carrier (𝒢.inv ge) ⊓ α.carrier eh := by
      rw [← α.actVal_eq_of_le hOG heh_le a ha_eh ha]
      exact ⟨hact_eh, α.actVal_mem eh a ha_eh⟩
    exact (hinf_eq ▸ hmem2).1
  · obtain ⟨ha_eh, hact_eh⟩ := hstep ha hha
    have hgha' : a ∈ α.carrier (𝒢.inv (𝒢.mul ge eh hcomp)) := hgh_eq ▸ hgha
    have heh_eq := α.actVal_eq_of_le hOG heh_le a ha_eh ha
    calc α.actVal g (α.actVal h a ha) hha
        = α.actVal ge (α.actVal eh a ha_eh) hact_eh :=
            (α.actVal_congr heh_eq.symm hha (heh_eq ▸ hha)).trans
              (α.actVal_eq_of_le hOG hge_le _ hact_eh (heh_eq ▸ hha)).symm
      _ = α.actVal (pseudoproduct hOG g h hp) a hgha :=
            (α.act_comp hcomp ha_eh hact_eh hgha').trans (α.actVal_heq hgh_eq.symm hgha' hgha)

/-- Every pseudomultiplicative partial ordered action is strong and preserves meets of identities.
-/
theorem isStrong_and_preservesIdemInf_of_isPseudomultiplicative (hOG : 𝒢.IsOrderedGroupoid)
    (α : PartialOrderedAction 𝒢 A) (hPS : α.IsPseudomultiplicative hOG) :
    α.IsStrong hOG ∧ α.PreservesIdemInf hOG := by
  refine ⟨fun g e he hle ↦ le_antisymm
    (le_inf ((α.le_ran _).trans_eq (congrArg α.carrier (hOG.ran_corestrict g e he hle)))
      (α.carrier_mono (hOG.corestrict_le g e he hle))) ?_, fun e f m he hf hm_id hme hmf hglb ↦
    le_antisymm (le_inf (α.carrier_mono hme) (α.carrier_mono hmf)) ?_⟩
  · intro x ⟨hxe, hxg⟩
    have hp := hasPseudoproduct_of_isIdentity_le_left hOG he hle
    let a := α.actVal (𝒢.inv g) x (α.mem_inv_inv hxg)
    have ha := α.actVal_mem (𝒢.inv g) x (α.mem_inv_inv hxg)
    have hact_a := α.actVal_actVal_inv g x hxg
    have ha_prod : a ∈ α.carrier (𝒢.inv (pseudoproduct hOG e g hp)) :=
      ((hPS e g hp).1 ha).mp (by rw [hact_a, 𝒢.inv_eq_of_isIdentity he]; exact hxe)
    rw [pseudoproduct_of_isIdentity_le_left hOG he hle hp] at ha_prod
    have hx_mem := α.actVal_mem (hOG.corestrict g e he hle) a ha_prod
    rwa [α.actVal_eq_of_le hOG (hOG.corestrict_le g e he hle) a ha_prod ha, hact_a] at hx_mem
  · intro x ⟨hxe, hxf⟩
    have hp : HasPseudoproduct hOG e f :=
      ⟨m, hm_id, hme.trans_eq (𝒢.dom_eq_of_isIdentity he).symm,
        hmf.trans_eq (𝒢.ran_eq_of_isIdentity hf).symm,
        fun u hu hud hur ↦ hglb u hu
          (hud.trans_eq (𝒢.dom_eq_of_isIdentity he)) (hur.trans_eq (𝒢.ran_eq_of_isIdentity hf))⟩
    have hm_eq : meetDomRan hOG e f hp = m :=
      (meetDomRan_unique hOG hp (hme.trans_eq (𝒢.dom_eq_of_isIdentity he).symm)
        (hmf.trans_eq (𝒢.ran_eq_of_isIdentity hf).symm)
        (fun u hu hud hur ↦ hglb u hu
          (hud.trans_eq (𝒢.dom_eq_of_isIdentity he))
          (hur.trans_eq (𝒢.ran_eq_of_isIdentity hf)))).symm
    have hef_eq : pseudoproduct hOG e f hp = m :=
      (pseudoproduct_of_isIdentity_left hOG he hp).trans
        ((hOG.corestrict_unique hm_id (hmf.trans_eq (𝒢.ran_eq_of_isIdentity hf).symm)
          (hOG.corestrict_le f _ _ _) ((hOG.ran_corestrict f _ _ _).trans hm_eq)).trans
          (hOG.corestrict_of_isIdentity hf hm_id _))
    have hxf_inv : x ∈ α.carrier (𝒢.inv f) := by rwa [𝒢.inv_eq_of_isIdentity hf]
    have hx_prod := ((hPS e f hp).1 hxf_inv).mp
      (by rw [α.actVal_id hf x hxf_inv, 𝒢.inv_eq_of_isIdentity he]; exact hxe)
    rwa [hef_eq, 𝒢.inv_eq_of_isIdentity hm_id] at hx_prod

/-- Every pseudomultiplicative partial ordered action is strong. -/
theorem isStrong_of_isPseudomultiplicative (hOG : 𝒢.IsOrderedGroupoid)
    (α : PartialOrderedAction 𝒢 A) (hPS : α.IsPseudomultiplicative hOG) :
    α.IsStrong hOG :=
  (isStrong_and_preservesIdemInf_of_isPseudomultiplicative hOG α hPS).1

/-- A partial ordered action is pseudomultiplicative if and only if it is strong and preserves
meets of identities. -/
theorem isPseudomultiplicative_iff_isStrong_and_preservesIdemInf (hOG : 𝒢.IsOrderedGroupoid)
    (α : PartialOrderedAction 𝒢 A) :
    α.IsPseudomultiplicative hOG ↔ α.IsStrong hOG ∧ α.PreservesIdemInf hOG :=
  ⟨isStrong_and_preservesIdemInf_of_isPseudomultiplicative hOG α,
   fun ⟨hs, hi⟩ ↦ isPseudomultiplicative_of_isStrong_preservesIdemInf hOG α hs hi⟩

/-- When $\alpha$ is pseudomultiplicative and $g * h$ is defined,
$\alpha_g(A_{g^{-1}} \cap A_h) = A_g \cap A_{g*h}$. -/
theorem mem_inf_pseudoproduct_iff (hOG : 𝒢.IsOrderedGroupoid)
    {α : PartialOrderedAction 𝒢 A} (hPS : α.IsPseudomultiplicative hOG)
    {g h : G} (hp : HasPseudoproduct hOG g h) {b : A} :
    b ∈ α.carrier g ⊓ α.carrier (pseudoproduct hOG g h hp) ↔
      ∃ (hb : b ∈ α.carrier g),
        α.actVal (𝒢.inv g) b (α.mem_inv_inv hb) ∈ α.carrier (𝒢.inv g) ⊓ α.carrier h := by
  obtain ⟨hStrong, hInf⟩ := isStrong_and_preservesIdemInf_of_isPseudomultiplicative hOG α hPS
  let e := meetDomRan hOG g h hp
  have he := meetDomRan_isIdentity hOG g h hp
  let ge := hOG.restrict g e he (meetDomRan_le_dom hOG g h hp)
  let eh := hOG.corestrict h e he (meetDomRan_le_ran hOG g h hp)
  have hcomp : 𝒢.Comp ge eh :=
    𝒢.comp_iff_dom_eq_ran.mpr ((hOG.dom_restrict g e he _).trans (hOG.ran_corestrict h e he _).symm)
  have hge_le : ge ≤ g := hOG.restrict_le g e he (meetDomRan_le_dom hOG g h hp)
  have hcar_eq : α.carrier g ⊓ α.carrier (pseudoproduct hOG g h hp) =
      α.carrier ge ⊓ α.carrier (𝒢.mul ge eh hcomp) := by
    refine le_antisymm (fun x ⟨hxg, hxgh⟩ ↦ ⟨?_, hxgh⟩)
      (fun x ⟨hxge, hxgh⟩ ↦ ⟨α.carrier_mono hge_le hxge, hxgh⟩)
    rw [α.carrier_restrict_eq_inf hOG hStrong g e he (meetDomRan_le_dom hOG g h hp),
      ← 𝒢.ran_mul hcomp]
    exact ⟨hxg, α.le_ran _ hxgh⟩
  have hinf_eq := carrier_inv_inf_eq_restricted hOG hStrong hInf g h hp
  rw [hcar_eq, α.mem_inf_mul_iff hcomp]
  refine ⟨?_, ?_⟩
  · rintro ⟨hb_ge, hinv_mem⟩
    have hb_g := α.carrier_mono hge_le hb_ge
    refine ⟨hb_g, ?_⟩
    rw [hinf_eq, ← α.actVal_eq_of_le hOG (hOG.inv_mono hge_le) b
      (α.mem_inv_inv hb_ge) (α.mem_inv_inv hb_g)]
    exact hinv_mem
  · rintro ⟨hb_g, hinv_mem⟩
    rw [hinf_eq] at hinv_mem
    have hb_ge : b ∈ α.carrier ge := by
      have hm := α.actVal_mem ge (α.actVal (𝒢.inv g) b (α.mem_inv_inv hb_g)) hinv_mem.1
      have heq2 := (α.actVal_eq_of_le hOG hge_le _ hinv_mem.1
        (α.actVal_mem (𝒢.inv g) b (α.mem_inv_inv hb_g))).trans (α.actVal_actVal_inv g b hb_g)
      rwa [heq2] at hm
    refine ⟨hb_ge, ?_⟩
    rwa [α.actVal_eq_of_le hOG (hOG.inv_mono hge_le) b
      (α.mem_inv_inv hb_ge) (α.mem_inv_inv hb_g)]

end ConditionPS

/-! ### 4. Counterexample Showing `IsStrong` Alone Does Not Imply `PreservesIdemInf` -/

section CounterexampleMeet

private inductive Vee3 : Type
  | bot | left | right
  deriving DecidableEq

private instance instFintypeVee3 : Fintype Vee3 :=
  ⟨{.bot, .left, .right}, fun x ↦ by cases x <;> simp⟩

private def vee3LE : Vee3 → Vee3 → Prop
  | .bot, _ => True
  | .left, .left => True
  | .right, .right => True
  | _, _ => False

private instance instDecidableRelVee3LE : DecidableRel vee3LE
  | .bot, _ => isTrue trivial
  | .left, .left => isTrue trivial
  | .left, .bot => isFalse id
  | .left, .right => isFalse id
  | .right, .right => isTrue trivial
  | .right, .bot => isFalse id
  | .right, .left => isFalse id

private instance instPartialOrderVee3 : PartialOrder Vee3 where
  le := vee3LE
  le_refl x := by cases x <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> first | rfl | exact False.elim hab | exact False.elim hba

private lemma isPartialIdentity_vee3 (g : Vee3) :
    IsPartialIdentity (fun x y : Vee3 ↦ if x = y then some x else none) g :=
  ⟨fun y hk ↦ by
     dsimp only at hk ⊢; split_ifs at hk ⊢ with h
     · exact congrArg some h
     · simp at hk,
   fun y hk ↦ by
     dsimp only at hk ⊢; split_ifs at hk ⊢ with h
     · rfl
     · simp at hk⟩

private def vee3PG : PartialGroupoid Vee3 where
  mul? x y := if x = y then some x else none
  mul?_assoc g h l := by cases g <;> cases h <;> cases l <;> rfl
  comp_assoc_iff g h l := by cases g <;> cases h <;> cases l <;> decide
  exists_left_right_id g :=
    ⟨⟨g, isPartialIdentity_vee3 g, by simp⟩, ⟨g, isPartialIdentity_vee3 g, by simp⟩⟩
  exists_inv g :=
    ⟨g, ⟨g, isPartialIdentity_vee3 g, by simp⟩, ⟨g, isPartialIdentity_vee3 g, by simp⟩⟩

private lemma vee3PG_isIdentity (g : Vee3) : vee3PG.IsIdentity g := isPartialIdentity_vee3 g
private lemma vee3PG_dom (g : Vee3) : vee3PG.dom g = g :=
  vee3PG.dom_eq_of_isIdentity (vee3PG_isIdentity g)
private lemma vee3PG_ran (g : Vee3) : vee3PG.ran g = g :=
  vee3PG.ran_eq_of_isIdentity (vee3PG_isIdentity g)
private lemma vee3PG_inv (g : Vee3) : vee3PG.inv g = g :=
  vee3PG.inv_eq_of_isIdentity (vee3PG_isIdentity g)

private lemma vee3PG_comp_iff {x y : Vee3} : vee3PG.Comp x y ↔ x = y := by
  rw [PartialGroupoid.comp_iff_isSome]
  cases x <;> cases y <;> simp [vee3PG]

private lemma vee3PG_isInductive : vee3PG.IsInductiveGroupoid := by
  refine ⟨⟨fun x y hxy ↦ ?_, fun x y u v hxy huv hxu hyv ↦ ?_, fun x e _ he ↦ ?_⟩,
    fun e f _ _ ↦ ?_⟩
  · rw [vee3PG_inv, vee3PG_inv]; exact hxy
  · have hxy' : x = y := vee3PG_comp_iff.mp hxy
    have huv' : u = v := vee3PG_comp_iff.mp huv
    have hx_mul : vee3PG.mul x y hxy = x := by
      subst hxy'; exact vee3PG.mul_left_of_isIdentity (vee3PG_isIdentity x) hxy
    have hu_mul : vee3PG.mul u v huv = u := by
      subst huv'; exact vee3PG.mul_left_of_isIdentity (vee3PG_isIdentity u) huv
    rw [hx_mul, hu_mul]; exact hxu
  · rw [vee3PG_dom] at he
    exact ⟨e, ⟨he, vee3PG_dom e⟩, fun y ⟨_, hdy⟩ ↦ by rw [vee3PG_dom] at hdy; exact hdy⟩
  · cases e <;> cases f
    · exact ⟨.bot, vee3PG_isIdentity _, le_rfl, le_rfl, fun _ _ h _ ↦ h⟩
    · exact ⟨.bot, vee3PG_isIdentity _, le_rfl, trivial, fun _ _ h _ ↦ h⟩
    · exact ⟨.bot, vee3PG_isIdentity _, le_rfl, trivial, fun _ _ h _ ↦ h⟩
    · exact ⟨.bot, vee3PG_isIdentity _, trivial, le_rfl, fun _ _ _ h ↦ h⟩
    · exact ⟨.left, vee3PG_isIdentity _, le_rfl, le_rfl, fun _ _ h _ ↦ h⟩
    · exact ⟨.bot, vee3PG_isIdentity _, trivial, trivial,
        fun u _ hl hr ↦ by
          cases u <;> first | exact le_rfl | exact False.elim hr | exact False.elim hl⟩
    · exact ⟨.bot, vee3PG_isIdentity _, trivial, le_rfl, fun _ _ _ h ↦ h⟩
    · exact ⟨.bot, vee3PG_isIdentity _, trivial, trivial,
        fun u _ hl hr ↦ by
          cases u <;> first | exact le_rfl | exact False.elim hl | exact False.elim hr⟩
    · exact ⟨.right, vee3PG_isIdentity _, le_rfl, le_rfl, fun _ _ h _ ↦ h⟩

private def vee3Carrier : Vee3 → NonUnitalSubring ℤ
  | .bot => ⊥
  | .left => ⊤
  | .right => ⊤

private noncomputable def vee3Action : PartialOrderedAction vee3PG ℤ where
  carrier := vee3Carrier
  act g :=
    { toFun := fun x ↦ ⟨x.1, by
        let xv : ℤ := x.1
        have h : xv ∈ vee3Carrier (vee3PG.inv g) := x.2
        rwa [vee3PG_inv] at h⟩
      invFun := fun x ↦ ⟨x.1, by
        let xv : ℤ := x.1
        have h : xv ∈ vee3Carrier g := x.2
        rwa [vee3PG_inv]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  ran_ideal g := fun ⦃x a⦄ ha ↦ by
    rw [vee3PG_ran] at ha ⊢
    cases g with
    | bot =>
      have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
      subst ha0; simp only [mul_zero, zero_mul]
      exact ⟨(⊥ : NonUnitalSubring ℤ).zero_mem, (⊥ : NonUnitalSubring ℤ).zero_mem⟩
    | left => exact ⟨trivial, trivial⟩
    | right => exact ⟨trivial, trivial⟩
  le_ran g := by rw [vee3PG_ran]
  ideal_ran g := fun ⦃_ a⦄ _ ha ↦ by
    cases g with
    | bot =>
      have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
      subst ha0; simp only [mul_zero, zero_mul]
      exact ⟨(⊥ : NonUnitalSubring ℤ).zero_mem, (⊥ : NonUnitalSubring ℤ).zero_mem⟩
    | left => exact ⟨trivial, trivial⟩
    | right => exact ⟨trivial, trivial⟩
  act_id := fun ⦃_⦄ _ _ ↦ rfl
  iSup_identities := eq_top_iff.mpr
    (le_iSup₂_of_le Vee3.left (vee3PG_isIdentity .left) le_rfl)
  preimage_subset := fun ⦃g h⦄ hgh ⦃a⦄ ha _ ↦ by
    have hgh' : g = h := vee3PG_comp_iff.mp hgh
    subst hgh'
    have hmul : vee3PG.mul g g hgh = g :=
      vee3PG.mul_left_of_isIdentity (vee3PG_isIdentity g) hgh
    rwa [hmul]
  act_comp := fun ⦃_ _⦄ _ ⦃_⦄ _ _ _ ↦ rfl
  carrier_mono := fun ⦃g h⦄ hgh ⦃a⦄ ha ↦ by
    cases g <;> cases h <;>
      first | exact ha | exact False.elim hgh |
        (have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
         subst ha0; exact (⊤ : NonUnitalSubring ℤ).zero_mem)
  act_mono := fun ⦃_ _⦄ _ ⦃_⦄ _ _ ↦ rfl

private lemma vee3Action_isGlobal : vee3Action.IsGlobal := fun g ↦ by
  change vee3Carrier g = vee3Carrier (vee3PG.ran g)
  rw [vee3PG_ran]

private lemma vee3Action_isUnital : vee3Action.IsUnital := fun g ↦ by
  cases g with
  | bot =>
    refine ⟨0, (⊥ : NonUnitalSubring ℤ).zero_mem, fun a ha ↦ ?_⟩
    have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
    subst ha0; exact ⟨zero_mul 0, mul_zero 0⟩
  | left => exact ⟨1, trivial, fun a _ ↦ ⟨one_mul a, mul_one a⟩⟩
  | right => exact ⟨1, trivial, fun a _ ↦ ⟨one_mul a, mul_one a⟩⟩

/-- Counterexample showing that a global, unital, strong partial ordered action of a finite
inductive groupoid on $\mathbb{Z}$ need not preserve meets of identities and hence need not be
pseudomultiplicative. -/
theorem exists_isStrong_not_isPseudomultiplicative_and_not_preservesIdemInf :
    ∃ (G : Type) (_ : Fintype G) (𝒢 : PartialGroupoid G) (_ : PartialOrder G)
      (hI : 𝒢.IsInductiveGroupoid) (A : Type) (_ : CommRing A)
      (α : PartialOrderedAction 𝒢 A),
      α.IsGlobal ∧ α.IsUnital ∧ α.IsStrong hI.toIsOrderedGroupoid ∧
      ¬ α.PreservesIdemInf hI.toIsOrderedGroupoid ∧
      ¬ α.IsPseudomultiplicative hI.toIsOrderedGroupoid := by
  refine ⟨Vee3, inferInstance, vee3PG, inferInstance, vee3PG_isInductive, ℤ, inferInstance,
    vee3Action, vee3Action_isGlobal, vee3Action_isUnital,
    PartialOrderedAction.IsGlobal.isStrong vee3PG_isInductive.toIsOrderedGroupoid
      vee3Action_isGlobal, ?_, ?_⟩
  · intro hInf
    have heq := hInf .left .right .bot (vee3PG_isIdentity .left) (vee3PG_isIdentity .right)
      (vee3PG_isIdentity .bot) trivial trivial
      (fun u _ hl hr ↦ by
        cases u <;> first | exact le_rfl | exact False.elim hr | exact False.elim hl)
    have h1 : (1 : ℤ) ∈ vee3Action.carrier .left ⊓ vee3Action.carrier .right := ⟨trivial, trivial⟩
    rw [← heq] at h1
    exact one_ne_zero (NonUnitalSubring.mem_bot.mp h1)
  · intro hPS
    have hInf := (isStrong_and_preservesIdemInf_of_isPseudomultiplicative
      vee3PG_isInductive.toIsOrderedGroupoid vee3Action hPS).2
    have heq := hInf .left .right .bot (vee3PG_isIdentity .left) (vee3PG_isIdentity .right)
      (vee3PG_isIdentity .bot) trivial trivial
      (fun u _ hl hr ↦ by
        cases u <;> first | exact le_rfl | exact False.elim hr | exact False.elim hl)
    have h1 : (1 : ℤ) ∈ vee3Action.carrier .left ⊓ vee3Action.carrier .right := ⟨trivial, trivial⟩
    rw [← heq] at h1
    exact one_ne_zero (NonUnitalSubring.mem_bot.mp h1)

/-- Non-vacuity witness: there exists a non-global, unital, strong, meet-preserving (hence
pseudomultiplicative) partial ordered action of a nontrivial inductive groupoid on $\mathbb{Z}
\times \mathbb{Z}$. -/
theorem nonvacuous_isStrong_preservesIdemInf :
    ∃ (G : Type) (_ : Fintype G) (_ : Nontrivial G) (𝒢 : PartialGroupoid G) (_ : PartialOrder G)
      (hI : 𝒢.IsInductiveGroupoid) (A : Type) (_ : CommRing A) (_ : Nontrivial A)
      (α : PartialOrderedAction 𝒢 A),
      α.IsUnital ∧ α.IsStrong hI.toIsOrderedGroupoid ∧
      α.PreservesIdemInf hI.toIsOrderedGroupoid ∧
      α.IsPseudomultiplicative hI.toIsOrderedGroupoid := by
  let subL : NonUnitalSubring (ℤ × ℤ) :=
    { carrier := {p | p.2 = 0}
      zero_mem' := rfl
      add_mem' := fun h1 h2 ↦ by change _ + _ = 0; rw [h1, h2, add_zero]
      neg_mem' := fun h1 ↦ by change -_ = 0; rw [h1, neg_zero]
      mul_mem' := fun h1 _ ↦ by change _ * _ = 0; rw [h1, zero_mul] }
  let subR : NonUnitalSubring (ℤ × ℤ) :=
    { carrier := {p | p.1 = 0}
      zero_mem' := rfl
      add_mem' := fun h1 h2 ↦ by change _ + _ = 0; rw [h1, h2, add_zero]
      neg_mem' := fun h1 ↦ by change -_ = 0; rw [h1, neg_zero]
      mul_mem' := fun h1 _ ↦ by change _ * _ = 0; rw [h1, zero_mul] }
  let car : Vee3 → NonUnitalSubring (ℤ × ℤ)
    | .bot => ⊥
    | .left => subL
    | .right => subR
  let act : PartialOrderedAction vee3PG (ℤ × ℤ) :=
    { carrier := car
      act := fun g ↦
        { toFun := fun x ↦ ⟨x.1, by
            let xv : ℤ × ℤ := x.1
            have h : xv ∈ car (vee3PG.inv g) := x.2
            rwa [vee3PG_inv] at h⟩
          invFun := fun x ↦ ⟨x.1, by
            let xv : ℤ × ℤ := x.1
            have h : xv ∈ car g := x.2
            rwa [vee3PG_inv]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      ran_ideal := fun g ⦃x a⦄ ha ↦ by
        rw [vee3PG_ran] at ha ⊢
        cases g with
        | bot =>
          have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
          subst ha0; simp only [mul_zero, zero_mul]
          exact ⟨(⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem, (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem⟩
        | left =>
          change a.2 = 0 at ha
          exact ⟨by change x.2 * a.2 = 0; rw [ha, mul_zero],
                 by change a.2 * x.2 = 0; rw [ha, zero_mul]⟩
        | right =>
          change a.1 = 0 at ha
          exact ⟨by change x.1 * a.1 = 0; rw [ha, mul_zero],
                 by change a.1 * x.1 = 0; rw [ha, zero_mul]⟩
      le_ran := fun g ↦ by rw [vee3PG_ran]
      ideal_ran := fun g ⦃x a⦄ _ ha ↦ by
        cases g with
        | bot =>
          have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
          subst ha0; simp only [mul_zero, zero_mul]
          exact ⟨(⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem, (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem⟩
        | left =>
          change a.2 = 0 at ha
          exact ⟨by change x.2 * a.2 = 0; rw [ha, mul_zero],
                 by change a.2 * x.2 = 0; rw [ha, zero_mul]⟩
        | right =>
          change a.1 = 0 at ha
          exact ⟨by change x.1 * a.1 = 0; rw [ha, mul_zero],
                 by change a.1 * x.1 = 0; rw [ha, zero_mul]⟩
      act_id := fun ⦃_⦄ _ _ ↦ rfl
      iSup_identities := eq_top_iff.mpr fun ⟨a, b⟩ _ ↦ by
        have hdecomp : (a, b) = (a, 0) + (0, b) := by ext <;> simp
        have hleL : (car Vee3.left).toAddSubgroup ≤
            ⨆ (e : Vee3) (_ : vee3PG.IsIdentity e), (car e).toAddSubgroup :=
          le_iSup₂_of_le Vee3.left (vee3PG_isIdentity .left) le_rfl
        have hleR : (car Vee3.right).toAddSubgroup ≤
            ⨆ (e : Vee3) (_ : vee3PG.IsIdentity e), (car e).toAddSubgroup :=
          le_iSup₂_of_le Vee3.right (vee3PG_isIdentity .right) le_rfl
        rw [hdecomp]
        exact AddSubgroup.add_mem _ (hleL (rfl : (a, (0 : ℤ)).2 = 0))
          (hleR (rfl : ((0 : ℤ), b).1 = 0))
      preimage_subset := fun ⦃g h⦄ hgh ⦃a⦄ ha _ ↦ by
        have hgh' : g = h := vee3PG_comp_iff.mp hgh
        subst hgh'
        have hmul : vee3PG.mul g g hgh = g :=
          vee3PG.mul_left_of_isIdentity (vee3PG_isIdentity g) hgh
        rwa [hmul]
      act_comp := fun ⦃_ _⦄ _ ⦃_⦄ _ _ _ ↦ rfl
      carrier_mono := fun ⦃g h⦄ hgh ⦃a⦄ ha ↦ by
        cases g <;> cases h <;>
          first | exact ha | exact False.elim hgh |
            (have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
             subst ha0; exact NonUnitalSubring.zero_mem _)
      act_mono := fun ⦃_ _⦄ _ ⦃_⦄ _ _ ↦ rfl }
  have hStrong : act.IsStrong vee3PG_isInductive.toIsOrderedGroupoid :=
    PartialOrderedAction.IsGlobal.isStrong vee3PG_isInductive.toIsOrderedGroupoid
      (fun g ↦ by change car g = car (vee3PG.ran g); rw [vee3PG_ran])
  have hInf : act.PreservesIdemInf vee3PG_isInductive.toIsOrderedGroupoid := by
    intro e f m _ _ _ hme hmf hglb
    cases e <;> cases f
    · have hm : m = .bot := le_antisymm hme trivial
      subst hm; exact (inf_idem _).symm
    · have hm : m = .bot := le_antisymm hme trivial
      subst hm
      exact le_antisymm (le_inf bot_le bot_le) (fun x hx ↦ hx.1)
    · have hm : m = .bot := le_antisymm hme trivial
      subst hm
      exact le_antisymm (le_inf bot_le bot_le) (fun x hx ↦ hx.1)
    · have hm : m = .bot := le_antisymm hmf trivial
      subst hm
      exact le_antisymm (le_inf bot_le bot_le) (fun x hx ↦ hx.2)
    · have hm : m = .left := le_antisymm hme (hglb .left (vee3PG_isIdentity _) le_rfl le_rfl)
      subst hm; exact (inf_idem _).symm
    · have hm : m = .bot := by
        cases m <;> first | rfl | exact False.elim hmf | exact False.elim hme
      subst hm
      refine le_antisymm bot_le ?_
      rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      change x₂ = 0 at hx₁; change x₁ = 0 at hx₂
      subst hx₁; subst hx₂; exact (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem
    · have hm : m = .bot := le_antisymm hmf trivial
      subst hm
      exact le_antisymm (le_inf bot_le bot_le) (fun x hx ↦ hx.2)
    · have hm : m = .bot := by
        cases m <;> first | rfl | exact False.elim hme | exact False.elim hmf
      subst hm
      refine le_antisymm bot_le ?_
      rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      change x₁ = 0 at hx₁; change x₂ = 0 at hx₂
      subst hx₁; subst hx₂; exact (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem
    · have hm : m = .right := le_antisymm hme (hglb .right (vee3PG_isIdentity _) le_rfl le_rfl)
      subst hm; exact (inf_idem _).symm
  have hUnital : act.IsUnital := fun g ↦ by
    cases g with
    | bot =>
      refine ⟨0, (⊥ : NonUnitalSubring (ℤ × ℤ)).zero_mem, fun a ha ↦ ?_⟩
      have ha0 : a = 0 := NonUnitalSubring.mem_bot.mp ha
      subst ha0; exact ⟨zero_mul 0, mul_zero 0⟩
    | left =>
      refine ⟨(1, 0), rfl, fun ⟨a, b⟩ hab ↦ ?_⟩
      change b = 0 at hab; subst hab
      exact ⟨by ext <;> simp, by ext <;> simp⟩
    | right =>
      refine ⟨(0, 1), rfl, fun ⟨a, b⟩ hab ↦ ?_⟩
      change a = 0 at hab; subst hab
      exact ⟨by ext <;> simp, by ext <;> simp⟩
  have hNontrivVee3 : Nontrivial Vee3 := ⟨⟨.bot, .left, by decide⟩⟩
  exact ⟨Vee3, inferInstance, hNontrivVee3, vee3PG, inferInstance, vee3PG_isInductive,
    ℤ × ℤ, inferInstance, inferInstance, act, hUnital, hStrong, hInf,
    isPseudomultiplicative_of_isStrong_preservesIdemInf
      vee3PG_isInductive.toIsOrderedGroupoid act hStrong hInf⟩

end CounterexampleMeet

/-! ### 5. Pseudoassociative Ordered Groupoids -/

section Pseudoassociativity

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]

/-- An ordered groupoid $\mathcal{G}$ is *pseudoassociative* if
$\exists (g * h) * k \iff \exists g * (h * k)$ for all $g, h, k \in \mathcal{G}$. -/
def IsPseudoassociative (hOG : 𝒢.IsOrderedGroupoid) : Prop :=
  ∀ g h k : G,
    (∃ hp : HasPseudoproduct hOG g h, HasPseudoproduct hOG (pseudoproduct hOG g h hp) k) ↔
    (∃ hp : HasPseudoproduct hOG h k, HasPseudoproduct hOG g (pseudoproduct hOG h k hp))

@[simp] lemma isPseudoassociative_iff (hOG : 𝒢.IsOrderedGroupoid) :
    IsPseudoassociative hOG ↔
      ∀ g h k : G,
        (∃ hp : HasPseudoproduct hOG g h, HasPseudoproduct hOG (pseudoproduct hOG g h hp) k) ↔
        (∃ hp : HasPseudoproduct hOG h k,
          HasPseudoproduct hOG g (pseudoproduct hOG h k hp)) := Iff.rfl

lemma IsPseudoassociative.iff_exists {hOG : 𝒢.IsOrderedGroupoid}
    (hPA : IsPseudoassociative hOG) (g h k : G) :
    (∃ hp : HasPseudoproduct hOG g h, HasPseudoproduct hOG (pseudoproduct hOG g h hp) k) ↔
    (∃ hp : HasPseudoproduct hOG h k, HasPseudoproduct hOG g (pseudoproduct hOG h k hp)) :=
  hPA g h k

private lemma ran_restrict_meet (hOG : 𝒢.IsOrderedGroupoid) (x : G)
    {e₁ e₂ u m : G} (he₁ : 𝒢.IsIdentity e₁) (he₂ : 𝒢.IsIdentity e₂)
    (hle₁ : e₁ ≤ 𝒢.dom x) (hle₂ : e₂ ≤ 𝒢.dom x)
    (hu_id : 𝒢.IsIdentity u) (hu₁ : u ≤ e₁) (hu₂ : u ≤ e₂)
    (hu_glb : ∀ t : G, 𝒢.IsIdentity t → t ≤ e₁ → t ≤ e₂ → t ≤ u)
    (hm_id : 𝒢.IsIdentity m)
    (hm₁ : m ≤ 𝒢.ran (hOG.restrict x e₁ he₁ hle₁))
    (hm₂ : m ≤ 𝒢.ran (hOG.restrict x e₂ he₂ hle₂))
    (hm_glb : ∀ t : G, 𝒢.IsIdentity t →
      t ≤ 𝒢.ran (hOG.restrict x e₁ he₁ hle₁) →
      t ≤ 𝒢.ran (hOG.restrict x e₂ he₂ hle₂) → t ≤ m) :
    𝒢.ran (hOG.restrict x u hu_id (hu₁.trans hle₁)) = m := by
  refine le_antisymm
    (hm_glb _ (𝒢.isIdentity_ran _)
      (hOG.ran_mono (hOG.restrict_mono hu_id he₁ (hu₁.trans hle₁) hle₁ le_rfl hu₁))
      (hOG.ran_mono (hOG.restrict_mono hu_id he₂ (hu₁.trans hle₁) hle₂ le_rfl hu₂))) ?_
  have hm_rx : m ≤ 𝒢.ran x := hm₁.trans (hOG.ran_mono (hOG.restrict_le x e₁ he₁ hle₁))
  let d := 𝒢.dom (hOG.corestrict x m hm_id hm_rx)
  have hd : ∀ {e : G} (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom x),
      m ≤ 𝒢.ran (hOG.restrict x e he hle) → d ≤ e := by
    intro e he hle hme
    have h1 := hOG.corestrict_mono hm_id (𝒢.isIdentity_ran _) hm_rx
      (hOG.ran_mono (hOG.restrict_le x e he hle)) le_rfl hme
    rw [hOG.corestrict_ran_restrict] at h1
    simpa only [d, hOG.dom_restrict] using hOG.dom_mono h1
  have hle_m := hOG.restrict_mono (𝒢.isIdentity_dom _) hu_id
    (hOG.dom_mono (hOG.corestrict_le x m hm_id hm_rx))
    (hu₁.trans hle₁) le_rfl (hu_glb d (𝒢.isIdentity_dom _) (hd he₁ hle₁ hm₁) (hd he₂ hle₂ hm₂))
  rw [hOG.restrict_dom_corestrict] at hle_m
  simpa only [hOG.ran_corestrict] using hOG.ran_mono hle_m

/-- Whenever both $(g * h) * k$ and $g * (h * k)$ are defined in an ordered groupoid, they
coincide (Lawson, *Inverse Semigroups*, Lemma 4.1.6). -/
theorem IsOrderedGroupoid.pseudoproduct_assoc (hOG : 𝒢.IsOrderedGroupoid) {g h k : G}
    (hp1 : HasPseudoproduct hOG g h)
    (hp12 : HasPseudoproduct hOG (pseudoproduct hOG g h hp1) k)
    (hp2 : HasPseudoproduct hOG h k)
    (hp21 : HasPseudoproduct hOG g (pseudoproduct hOG h k hp2)) :
    pseudoproduct hOG (pseudoproduct hOG g h hp1) k hp12 =
      pseudoproduct hOG g (pseudoproduct hOG h k hp2) hp21 := by
  let e₁ := meetDomRan hOG g h hp1
  have he₁ := meetDomRan_isIdentity hOG g h hp1
  let e₂ := meetDomRan hOG h k hp2
  have he₂ := meetDomRan_isIdentity hOG h k hp2
  let x₁ := hOG.restrict g e₁ he₁ (meetDomRan_le_dom hOG g h hp1)
  let y₁ := hOG.corestrict h e₁ he₁ (meetDomRan_le_ran hOG g h hp1)
  let y₂ := hOG.restrict h e₂ he₂ (meetDomRan_le_dom hOG h k hp2)
  let z₂ := hOG.corestrict k e₂ he₂ (meetDomRan_le_ran hOG h k hp2)
  let u := meetDomRan hOG (pseudoproduct hOG g h hp1) k hp12
  have hu := meetDomRan_isIdentity hOG _ k hp12
  have hdom_gh := dom_pseudoproduct hOG g h hp1
  have hran_hk := ran_pseudoproduct hOG h k hp2
  have hu_le_dgh : u ≤ 𝒢.dom (pseudoproduct hOG g h hp1) := meetDomRan_le_dom hOG _ k hp12
  have hu_le_rk : u ≤ 𝒢.ran k := meetDomRan_le_ran hOG _ k hp12
  have hu_le_dy₁ : u ≤ 𝒢.dom y₁ := hdom_gh ▸ hu_le_dgh
  have hu_le_dh : u ≤ 𝒢.dom h := hu_le_dy₁.trans (hOG.dom_mono (hOG.corestrict_le h e₁ he₁ _))
  have hu_le_e₂ : u ≤ e₂ := le_meetDomRan hOG hp2 hu_le_dh hu_le_rk
  have hu_glb : ∀ t : G, 𝒢.IsIdentity t → t ≤ 𝒢.dom y₁ → t ≤ e₂ → t ≤ u := fun t _ ht₁ ht₂ ↦
    le_meetDomRan hOG hp12 (hdom_gh.symm ▸ ht₁) (ht₂.trans (meetDomRan_le_ran hOG h k hp2))
  let w := meetDomRan hOG g (pseudoproduct hOG h k hp2) hp21
  have hw := meetDomRan_isIdentity hOG g _ hp21
  have hw_le_dg : w ≤ 𝒢.dom g := meetDomRan_le_dom hOG g _ hp21
  have hw_le_rhk : w ≤ 𝒢.ran (pseudoproduct hOG h k hp2) := meetDomRan_le_ran hOG g _ hp21
  have hw_le_ry₂ : w ≤ 𝒢.ran y₂ := hran_hk ▸ hw_le_rhk
  have hw_le_e₁ : w ≤ e₁ :=
    le_meetDomRan hOG hp1 hw_le_dg (hw_le_ry₂.trans (hOG.ran_mono (hOG.restrict_le h e₂ he₂ _)))
  have hw_glb : ∀ t : G, 𝒢.IsIdentity t → t ≤ e₁ → t ≤ 𝒢.ran y₂ → t ≤ w := fun t _ ht₁ ht₂ ↦
    le_meetDomRan hOG hp21 (ht₁.trans (meetDomRan_le_dom hOG g h hp1)) (hran_hk.symm ▸ ht₂)
  let v := 𝒢.ran (hOG.restrict h u hu hu_le_dh)
  have hv_id : 𝒢.IsIdentity v := 𝒢.isIdentity_ran _
  have hv_eq_w : v = w := by
    have hleft : 𝒢.ran (hOG.restrict h (𝒢.dom y₁) (𝒢.isIdentity_dom y₁)
        (hOG.dom_mono (hOG.corestrict_le h e₁ he₁ _))) = e₁ := by
      rw [hOG.restrict_dom_corestrict, hOG.ran_corestrict]
    exact ran_restrict_meet hOG h (𝒢.isIdentity_dom y₁) he₂
      (hOG.dom_mono (hOG.corestrict_le h e₁ he₁ _)) (meetDomRan_le_dom hOG h k hp2)
      hu hu_le_dy₁ hu_le_e₂ hu_glb hw (hleft.symm ▸ hw_le_e₁) hw_le_ry₂
      (fun t ht ht₁ ht₂ ↦ hw_glb t ht (hleft ▸ ht₁) ht₂)
  have hv_le_dg : v ≤ 𝒢.dom g := hv_eq_w ▸ hw_le_dg
  have hv_le_rh : v ≤ 𝒢.ran h := hOG.ran_mono (hOG.restrict_le h u hu hu_le_dh)
  let a := hOG.restrict g v hv_id hv_le_dg
  let b := hOG.restrict h u hu hu_le_dh
  let c := hOG.corestrict k u hu hu_le_rk
  have hab : 𝒢.Comp a b := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict g v hv_id hv_le_dg)
  have hbc : 𝒢.Comp b c := 𝒢.comp_iff_dom_eq_ran.mpr
    ((hOG.dom_restrict h u hu hu_le_dh).trans (hOG.ran_corestrict k u hu _).symm)
  have hxy_comp : 𝒢.Comp x₁ y₁ := 𝒢.comp_iff_dom_eq_ran.mpr
    ((hOG.dom_restrict g e₁ he₁ _).trans (hOG.ran_corestrict h e₁ he₁ _).symm)
  have hyz_comp : 𝒢.Comp y₂ z₂ := 𝒢.comp_iff_dom_eq_ran.mpr
    ((hOG.dom_restrict h e₂ he₂ _).trans (hOG.ran_corestrict k e₂ he₂ _).symm)
  have hLHS : hOG.restrict (pseudoproduct hOG g h hp1) u hu hu_le_dgh = 𝒢.mul a b hab := by
    have hb_eq : hOG.restrict y₁ u hu hu_le_dy₁ = b := hOG.restrict_unique hu hu_le_dh
      ((hOG.restrict_le y₁ u hu _).trans (hOG.corestrict_le h e₁ he₁ _))
      (hOG.dom_restrict y₁ u hu _)
    have ha_eq : hOG.restrict x₁ (𝒢.ran (hOG.restrict y₁ u hu hu_le_dy₁)) (𝒢.isIdentity_ran _)
        ((hOG.ran_mono (hOG.restrict_le y₁ u hu _)).trans_eq
          (𝒢.comp_iff_dom_eq_ran.mp hxy_comp).symm) = a :=
      hOG.restrict_unique hv_id hv_le_dg
        ((hOG.restrict_le _ _ _ _).trans (hOG.restrict_le g e₁ he₁ _))
        (by rw [hOG.dom_restrict, hb_eq])
    exact (hOG.restrict_mul hxy_comp hu hu_le_dgh).trans (partial_mul_eq_of_eq _ hab ha_eq hb_eq)
  have hRHS : hOG.corestrict (pseudoproduct hOG h k hp2) w hw hw_le_rhk = 𝒢.mul b c hbc := by
    have hb_eq : hOG.corestrict y₂ w hw hw_le_ry₂ = b :=
      (hOG.corestrict_unique hv_id hv_le_rh
        ((hOG.corestrict_le y₂ w _ _).trans (hOG.restrict_le h e₂ he₂ _))
        (by rw [hOG.ran_corestrict, hv_eq_w])).trans (hOG.corestrict_ran_restrict h u hu hu_le_dh)
    have hc_eq : hOG.corestrict z₂
        (𝒢.dom (hOG.corestrict y₂ w hw hw_le_ry₂)) (𝒢.isIdentity_dom _)
        ((hOG.dom_mono (hOG.corestrict_le y₂ w _ _)).trans_eq
          (𝒢.comp_iff_dom_eq_ran.mp hyz_comp)) = c :=
      hOG.corestrict_unique hu hu_le_rk
        ((hOG.corestrict_le _ _ _ _).trans (hOG.corestrict_le k e₂ he₂ _))
        (by rw [hOG.ran_corestrict, hb_eq, hOG.dom_restrict])
    exact (hOG.corestrict_mul hyz_comp hw hw_le_rhk).trans
      (partial_mul_eq_of_eq _ hbc hb_eq hc_eq)
  calc pseudoproduct hOG (pseudoproduct hOG g h hp1) k hp12
      = 𝒢.mul (𝒢.mul a b hab) c (𝒢.comp_mul_left hab hbc) := partial_mul_eq_of_eq _ _ hLHS rfl
    _ = 𝒢.mul a (𝒢.mul b c hbc) (𝒢.comp_mul_right hab hbc) := (𝒢.mul_assoc hab hbc).symm
    _ = pseudoproduct hOG g (pseudoproduct hOG h k hp2) hp21 :=
          (partial_mul_eq_of_eq _ _ (hOG.restrict_congr hv_eq_w.symm _ _ _ _) hRHS).symm

/-- In a pseudoassociative ordered groupoid, whenever both $(g * h) * k$ and $g * (h * k)$ are
defined, they coincide. -/
theorem IsPseudoassociative.pseudoproduct_assoc {hOG : 𝒢.IsOrderedGroupoid}
    (_hPA : IsPseudoassociative hOG) {g h k : G} (hp1 : HasPseudoproduct hOG g h)
    (hp12 : HasPseudoproduct hOG (pseudoproduct hOG g h hp1) k) (hp2 : HasPseudoproduct hOG h k)
    (hp21 : HasPseudoproduct hOG g (pseudoproduct hOG h k hp2)) :
    pseudoproduct hOG (pseudoproduct hOG g h hp1) k hp12 =
      pseudoproduct hOG g (pseudoproduct hOG h k hp2) hp21 :=
  IsOrderedGroupoid.pseudoproduct_assoc hOG hp1 hp12 hp2 hp21

/-- Every inductive groupoid is pseudoassociative. -/
theorem IsInductiveGroupoid.isPseudoassociative (hI : 𝒢.IsInductiveGroupoid) :
    IsPseudoassociative hI.toIsOrderedGroupoid := by
  have hall : ∀ x y : G, HasPseudoproduct hI.toIsOrderedGroupoid x y := fun x y ↦
    ⟨hI.idemInf (𝒢.dom x) (𝒢.ran y) (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y),
      hI.idemInf_isIdentity _ _ _ _, hI.idemInf_le_left _ _ _ _, hI.idemInf_le_right _ _ _ _,
      fun _ _ hud hur ↦ hI.le_idemInf (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y) hud hur⟩
  exact fun g h k ↦ ⟨fun _ ↦ ⟨hall h k, hall g _⟩, fun _ ↦ ⟨hall g h, hall _ k⟩⟩

end Pseudoassociativity

/-! ### 6. Ambient Pseudoproduct Domain and Translation Maps -/

section MinimalAmbient

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G] (hOG : 𝒢.IsOrderedGroupoid)

/-- Domain set $\mathcal{E}_g = \{h \in \mathcal{G} \mid \exists g^{-1} * h\}$. -/
def minDomSet (g : G) : Set G := {h : G | HasPseudoproduct hOG (𝒢.inv g) h}

lemma mem_minDomSet_iff (g h : G) :
    h ∈ minDomSet hOG g ↔ HasPseudoproduct hOG (𝒢.inv g) h := Iff.rfl

/-- Ideal $F_g = \{f : \mathcal{G} \to A \mid f(h) = 0 \text{ for all } h \notin \mathcal{E}_g\}$.
-/
def minAmbientCarrier (A : Type v) [NonUnitalRing A] (g : G) : NonUnitalSubring (G → A) where
  carrier := {f : G → A | ∀ h : G, h ∉ minDomSet hOG g → f h = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb h nh := by simp only [Pi.add_apply, ha h nh, hb h nh, add_zero]
  neg_mem' ha h nh := by simp only [Pi.neg_apply, ha h nh, neg_zero]
  mul_mem' ha _ h nh := by simp only [Pi.mul_apply, ha h nh, zero_mul]

lemma mem_minAmbientCarrier_iff {A : Type v} [NonUnitalRing A] (g : G) (f : G → A) :
    f ∈ minAmbientCarrier hOG A g ↔ ∀ h : G, h ∉ minDomSet hOG g → f h = 0 := Iff.rfl

variable {A : Type v} [NonUnitalRing A]

/-- Ambient translation $\gamma_g(f)(h) = f(g^{-1} * h)$ if $h \in \mathcal{E}_g$, and $0$
otherwise. -/
noncomputable def minAmbientActVal (g : G) (f : G → A) (h : G) : A := by
  classical
  exact if hp : HasPseudoproduct hOG (𝒢.inv g) h then f (pseudoproduct hOG (𝒢.inv g) h hp) else 0

lemma minAmbientActVal_of_has (g : G) (f : G → A) {h : G}
    (hp : HasPseudoproduct hOG (𝒢.inv g) h) :
    minAmbientActVal hOG g f h = f (pseudoproduct hOG (𝒢.inv g) h hp) := by
  unfold minAmbientActVal; split_ifs; rfl

lemma minAmbientActVal_of_not_has (g : G) (f : G → A) {h : G}
    (nh : ¬HasPseudoproduct hOG (𝒢.inv g) h) : minAmbientActVal hOG g f h = 0 := by
  unfold minAmbientActVal; split_ifs; rfl

lemma minAmbientActVal_zero (g : G) : minAmbientActVal hOG g (0 : G → A) = 0 := by
  ext h; unfold minAmbientActVal; split_ifs <;> rfl

lemma minAmbientActVal_add (g : G) (f₁ f₂ : G → A) :
    minAmbientActVal hOG g (f₁ + f₂) = minAmbientActVal hOG g f₁ + minAmbientActVal hOG g f₂ := by
  ext h; simp only [Pi.add_apply]; unfold minAmbientActVal; split_ifs; · rfl
  · exact (add_zero _).symm

lemma minAmbientActVal_neg (g : G) (f : G → A) :
    minAmbientActVal hOG g (-f) = -minAmbientActVal hOG g f := by
  ext h; simp only [Pi.neg_apply]; unfold minAmbientActVal; split_ifs; · rfl
  · exact neg_zero.symm

lemma minAmbientActVal_mul (g : G) (f₁ f₂ : G → A) :
    minAmbientActVal hOG g (f₁ * f₂) = minAmbientActVal hOG g f₁ * minAmbientActVal hOG g f₂ := by
  ext h; simp only [Pi.mul_apply]; unfold minAmbientActVal; split_ifs; · rfl
  · exact (mul_zero _).symm

/-- If $\mathcal{G}$ is pseudoassociative and $\exists g * h$, then
$\gamma_g(\gamma_h(f)) = \gamma_{g*h}(f)$ for all $f : \mathcal{G} \to A$. -/
lemma minAmbientActVal_pseudoproduct_apply (hPA : IsPseudoassociative hOG) {g h : G}
    (hp : HasPseudoproduct hOG g h) (f : G → A) :
    minAmbientActVal hOG g (minAmbientActVal hOG h f) =
      minAmbientActVal hOG (pseudoproduct hOG g h hp) f := by
  ext l
  have hp_inv := (hasPseudoproduct_inv_iff hOG g h).mpr hp
  have hinv_gh := inv_pseudoproduct hOG g h hp hp_inv
  by_cases hgl : HasPseudoproduct hOG (𝒢.inv g) l
  · by_cases hghl : HasPseudoproduct hOG (𝒢.inv (pseudoproduct hOG g h hp)) l
    · obtain ⟨_, hp_right⟩ := (hPA.iff_exists (𝒢.inv h) (𝒢.inv g) l).mp ⟨hp_inv, hinv_gh ▸ hghl⟩
      rw [minAmbientActVal_of_has hOG g _ hgl, minAmbientActVal_of_has hOG h f hp_right,
        minAmbientActVal_of_has hOG (pseudoproduct hOG g h hp) f hghl,
        ← hPA.pseudoproduct_assoc hp_inv (hinv_gh ▸ hghl) hgl hp_right]
      congr 2; exact hinv_gh.symm
    · rw [minAmbientActVal_of_not_has hOG (pseudoproduct hOG g h hp) f hghl,
        minAmbientActVal_of_has hOG g _ hgl]
      refine minAmbientActVal_of_not_has hOG h f fun hp_right ↦ hghl ?_
      obtain ⟨hp_inv', hp_left⟩ := (hPA.iff_exists (𝒢.inv h) (𝒢.inv g) l).mpr ⟨hgl, hp_right⟩
      exact (inv_pseudoproduct hOG g h hp hp_inv').symm ▸ hp_left
  · rw [minAmbientActVal_of_not_has hOG g _ hgl]
    by_cases hghl : HasPseudoproduct hOG (𝒢.inv (pseudoproduct hOG g h hp)) l
    · obtain ⟨hgl', _⟩ := (hPA.iff_exists (𝒢.inv h) (𝒢.inv g) l).mp ⟨hp_inv, hinv_gh ▸ hghl⟩
      exact False.elim (hgl hgl')
    · exact (minAmbientActVal_of_not_has hOG (pseudoproduct hOG g h hp) f hghl).symm

/-- On composable pairs $(g, h) \in \mathcal{G}_2$ in a pseudoassociative ordered groupoid,
$\gamma_g(\gamma_h(f)) = \gamma_{gh}(f)$. -/
lemma minAmbientActVal_mul_apply (hPA : IsPseudoassociative hOG) {g h : G} (hgh : 𝒢.Comp g h)
    (f : G → A) :
    minAmbientActVal hOG g (minAmbientActVal hOG h f) =
      minAmbientActVal hOG (𝒢.mul g h hgh) f := by
  have hp := hasPseudoproduct_of_comp hOG hgh
  exact (minAmbientActVal_pseudoproduct_apply hOG hPA hp f).trans
    (by rw [pseudoproduct_eq_mul_of_comp hOG hgh hp])

end MinimalAmbient

end Papers.arxiv_2402_16758
