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

public import Papers.arxiv_2402_16758.InverseSemigroupAction
public import Papers.arxiv_2402_16758.MinimalGlobalization

/-!
# ESN Correspondence for Partial Actions of Inverse Semigroups

Formalizes the Ehresmann–Schein–Nambooripad (ESN) translation between partial actions of an
inverse semigroup $S$ on a ring $A$ and partial ordered actions of $\mathbb{G}(S)$ on $A$
satisfying condition `(PS)`, together with local-unit inheritance for globalizations from
Subsection 5.2 of Lautenschlaeger and Tamusiunas (`arXiv:2402.16758`, lines 816–829):
- `PartialInverseSemigroupAction.toPartialOrderedAction`, `isStrong_toPartialOrderedAction`, and
  `isPseudomultiplicative_toPartialOrderedAction`.
- `PartialOrderedAction.toPartialInverseSemigroupAction` (from any partial ordered action on
  $\mathbb{G}(S)$ satisfying `(PS)`).
- `isPreunital_toPartialOrderedAction_iff`, `isUnital_toPartialOrderedAction_iff`,
  `isGlobal_toPartialOrderedAction_iff`, `isActionEquiv_iff_poActionEquiv`, and
  `isISGlobalization_iff_isMinimalGlobalization`.
- `IsISGlobalization.hasLocalUnits`: every inverse-semigroup globalization $\beta$ of a unital
  partial action $\alpha$ has local units in every ideal $B_s$.

## Main declarations
- `Papers.arxiv_2402_16758.PartialInverseSemigroupAction.toPartialOrderedAction`
- `Papers.arxiv_2402_16758.PartialOrderedAction.toPartialInverseSemigroupAction`
- `Papers.arxiv_2402_16758.isActionEquiv_iff_poActionEquiv`
- `Papers.arxiv_2402_16758.isISGlobalization_iff_isMinimalGlobalization`
- `Papers.arxiv_2402_16758.IsISGlobalization.hasLocalUnits`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Subsection 5.2, ESN translation (lines 816–829):
    `PartialInverseSemigroupAction.toPartialOrderedAction`,
    `PartialOrderedAction.toPartialInverseSemigroupAction`,
    `isActionEquiv_iff_poActionEquiv`,
    `isISGlobalization_iff_isMinimalGlobalization`.

## Formalization Notes
None in this module (see `InverseSemigroupGlobalization.lean` and `README.md#formalization-notes`
for Theorems 5.10
and 5.11).
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid InverseSemigroup
open PartialInverseSemigroupAction

universe u v w

/-- Transport a `RingEquiv` along an equality of `NonUnitalSubring`s. -/
@[expose] def subringEquivOfEq {R : Type*} [NonUnitalRing R] {S₁ S₂ : NonUnitalSubring R}
    (h : S₁ = S₂) : S₁ ≃+* S₂ := by
  subst h; exact RingEquiv.refl _

lemma subringEquivOfEq_apply {R : Type*} [NonUnitalRing R] {S₁ S₂ : NonUnitalSubring R}
    (h : S₁ = S₂) (x : S₁) : (subringEquivOfEq h x : R) = x.1 := by
  subst h; rfl

/-! ### 1. ESN Translation Between Inverse Semigroup Actions and `(PS)` Ordered Actions -/

section ESNTranslation

variable {S : Type u} [InverseSemigroup S] {A : Type v} [NonUnitalRing A]

attribute [local instance] naturalPartialOrder

/-- Translate a partial inverse semigroup action $\alpha$ of $S$ into a partial ordered action
$\omega_\alpha$ on the inductive groupoid $\mathbb{G}(S) = \mathrm{ofInverseSemigroup}(S)$. -/
@[expose] noncomputable def PartialInverseSemigroupAction.toPartialOrderedAction
    (α : PartialInverseSemigroupAction S A) :
    PartialOrderedAction (ofInverseSemigroup S) A where
  carrier := α.carrier
  act s :=
    (subringEquivOfEq (congrArg α.carrier (ofInverseSemigroup_inv s))).trans (α.act s)
  ran_ideal s x a ha := by
    rw [ofInverseSemigroup_ran] at ha ⊢
    exact α.mul_star_ideal s ha
  le_ran s := by
    rw [ofInverseSemigroup_ran]
    exact α.le_mul_star s
  ideal_ran s x a hx ha := by
    rw [ofInverseSemigroup_ran] at hx
    exact α.ideal_mul_star s hx ha
  act_id {e} he a := by
    have ha' : a.1 ∈ α.carrier (star e) := by rw [← ofInverseSemigroup_inv]; exact a.2
    have h1 : ((subringEquivOfEq (congrArg α.carrier (ofInverseSemigroup_inv e))).trans
        (α.act e) a : A) = α.actVal e a.1 ha' :=
      congrArg (fun x : α.carrier (star e) ↦ (α.act e x : A))
        (Subtype.ext (subringEquivOfEq_apply _ a))
    exact h1.trans (α.actVal_idempotent (ofInverseSemigroup_isIdentity_iff.mp he) a.1 ha')
  iSup_identities := by
    simpa only [ofInverseSemigroup_isIdentity_iff] using α.iSup_idempotents
  preimage_subset {s t} _ {a} hat hact := by
    have hat' : a ∈ α.carrier (star t) := by rwa [← ofInverseSemigroup_inv]
    have hact_eq : ((subringEquivOfEq (congrArg α.carrier (ofInverseSemigroup_inv t))).trans
        (α.act t) ⟨a, hat⟩ : A) = α.actVal t a hat' :=
      congrArg (fun x : α.carrier (star t) ↦ (α.act t x : A))
        (Subtype.ext (subringEquivOfEq_apply _ ⟨a, hat⟩))
    have hact' : α.actVal t a hat' ∈ α.carrier (star s) := by
      rw [← ofInverseSemigroup_inv, ← hact_eq]; exact hact
    have hmem : a ∈ ((α.carrier (star t) ⊓ α.carrier (star t * star s) : NonUnitalSubring A) :
        Set A) := by
      rw [← α.image_inf_eq (star t) (star s)]
      refine ⟨⟨α.actVal t a hat', α.mem_star_star (α.actVal_mem t a hat')⟩, hact', ?_⟩
      exact α.actVal_star_actVal t a hat'
    rw [ofInverseSemigroup_inv, ofInverseSemigroup_mul, star_mul]
    exact hmem.2
  act_comp {s t} hst {a} hat hact hast := by
    have hat' : a ∈ α.carrier (star t) := by rwa [← ofInverseSemigroup_inv]
    have hact_eq : ((subringEquivOfEq (congrArg α.carrier (ofInverseSemigroup_inv t))).trans
        (α.act t) ⟨a, hat⟩ : A) = α.actVal t a hat' :=
      congrArg (fun x : α.carrier (star t) ↦ (α.act t x : A))
        (Subtype.ext (subringEquivOfEq_apply _ ⟨a, hat⟩))
    have hact' : α.actVal t a hat' ∈ α.carrier (star s) := by
      rw [← ofInverseSemigroup_inv, ← hact_eq]; exact hact
    have hast' : a ∈ α.carrier (star (s * t)) := by
      rw [← ofInverseSemigroup_inv, ← ofInverseSemigroup_mul hst]; exact hast
    have h_lhs : ((subringEquivOfEq (congrArg α.carrier (ofInverseSemigroup_inv s))).trans
        (α.act s) ⟨_, hact⟩ : A) = α.actVal s (α.actVal t a hat') hact' :=
      congrArg (fun x : α.carrier (star s) ↦ (α.act s x : A))
        (Subtype.ext ((subringEquivOfEq_apply _ _).trans hact_eq))
    have h_rhs : ((subringEquivOfEq (congrArg α.carrier (ofInverseSemigroup_inv
        ((ofInverseSemigroup S).mul s t hst)))).trans
        (α.act ((ofInverseSemigroup S).mul s t hst)) ⟨a, hast⟩ : A) =
        α.actVal ((ofInverseSemigroup S).mul s t hst) a
          (by rwa [← ofInverseSemigroup_inv]) :=
      congrArg (fun x : α.carrier (star ((ofInverseSemigroup S).mul s t hst)) ↦
        (α.act ((ofInverseSemigroup S).mul s t hst) x : A))
        (Subtype.ext (subringEquivOfEq_apply _ ⟨a, hast⟩))
    exact h_lhs.trans ((α.act_comp hat' hact' hast').trans
      ((α.actVal_heq (ofInverseSemigroup_mul hst).symm hast' _).trans h_rhs.symm))
  carrier_mono {s t} hst := α.carrier_mono hst
  act_mono {s t} hst {a} has hat := by
    have has' : a ∈ α.carrier (star s) := by rwa [← ofInverseSemigroup_inv]
    have hat' : a ∈ α.carrier (star t) := by rwa [← ofInverseSemigroup_inv]
    have h_lhs : ((subringEquivOfEq (congrArg α.carrier (ofInverseSemigroup_inv s))).trans
        (α.act s) ⟨a, has⟩ : A) = α.actVal s a has' :=
      congrArg (fun x : α.carrier (star s) ↦ (α.act s x : A))
        (Subtype.ext (subringEquivOfEq_apply _ ⟨a, has⟩))
    have h_rhs : ((subringEquivOfEq (congrArg α.carrier (ofInverseSemigroup_inv t))).trans
        (α.act t) ⟨a, hat⟩ : A) = α.actVal t a hat' :=
      congrArg (fun x : α.carrier (star t) ↦ (α.act t x : A))
        (Subtype.ext (subringEquivOfEq_apply _ ⟨a, hat⟩))
    exact h_lhs.trans ((α.actVal_eq_of_naturalLE hst a has' hat').trans h_rhs.symm)

@[simp] lemma toPartialOrderedAction_actVal (α : PartialInverseSemigroupAction S A) (s : S)
    (a : A) (ha : a ∈ α.toPartialOrderedAction.carrier ((ofInverseSemigroup S).inv s)) :
    α.toPartialOrderedAction.actVal s a ha =
      α.actVal s a (by rwa [← ofInverseSemigroup_inv]) :=
  congrArg (fun x : α.carrier (star s) ↦ (α.act s x : A))
    (Subtype.ext (subringEquivOfEq_apply _ ⟨a, ha⟩))

/-- The translated partial ordered action $\omega_\alpha$ on $\mathbb{G}(S)$ is always strong. -/
theorem PartialInverseSemigroupAction.isStrong_toPartialOrderedAction
    (α : PartialInverseSemigroupAction S A) :
    α.toPartialOrderedAction.IsStrong
      (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid := by
  intro s e he hle
  have he_idem : e ∈ idempotents S := ofInverseSemigroup_isIdentity_iff.mp he
  have hcorest : (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.corestrict
      s e he hle = e * s :=
    ofInverseSemigroup_corestrict_eq (fun _ _ ↦ Iff.rfl) s e he hle
  change α.carrier _ = α.carrier e ⊓ α.carrier s
  rw [hcorest]
  ext a
  have himg := α.image_inf_eq e s
  have he_star : star e = e := star_eq_self_of_mem_idempotents he_idem
  constructor
  · intro ha
    have hmem : a ∈ ((α.carrier e ⊓ α.carrier (e * s) : NonUnitalSubring A) : Set A) :=
      ⟨by
        have h1 : α.carrier (e * s) ≤ α.carrier ((e * s) * star (e * s)) := α.le_mul_star (e * s)
        have hmul_eq : (e * s) * star (e * s) = e * (s * star s) := by
          calc (e * s) * star (e * s)
              = e * ((s * star s) * e) := by rw [star_mul, he_star]; simp only [_root_.mul_assoc]
            _ = (e * e) * (s * star s) := by
                  rw [InverseSemigroup.comm_of_idempotent
                    (mul_star_self_mem_idempotents s) he_idem]
                  simp only [_root_.mul_assoc]
            _ = e * (s * star s) := by rw [mem_idempotents_iff.mp he_idem]
        have hle_e : NaturalLE ((e * s) * star (e * s)) e := by
          rw [hmul_eq]
          exact (exists_mul_idempotent_iff (e * (s * star s)) e).mp
            ⟨s * star s, mul_star_self_mem_idempotents s, rfl⟩
        exact α.carrier_mono hle_e (h1 ha), ha⟩
    rw [← himg] at hmem
    obtain ⟨x, hxs, hx_eq⟩ := hmem
    let x0 : A := x.1
    have hxe : x0 ∈ α.carrier e := by
      have hx2 : x0 ∈ α.carrier (star e) := x.2
      rwa [he_star] at hx2
    have hid : α.actVal e x0 x.2 = x0 := α.actVal_idempotent he_idem x0 x.2
    have hxa : x0 = a := hid.symm.trans hx_eq
    exact ⟨hxa ▸ hxe, hxa ▸ hxs⟩
  · rintro ⟨hae, has⟩
    have ha_star : a ∈ α.carrier (star e) := by rw [he_star]; exact hae
    have hmem : a ∈ Set.image (fun x : α.carrier (star e) ↦ (α.act e x : A))
        {x : α.carrier (star e) | x.1 ∈ α.carrier s} :=
      ⟨⟨a, ha_star⟩, has, α.actVal_idempotent he_idem a ha_star⟩
    rw [himg] at hmem
    exact hmem.2

/-- The translated partial ordered action $\omega_\alpha$ on $\mathbb{G}(S)$ preserves meets of
identities and is pseudomultiplicative. -/
theorem PartialInverseSemigroupAction.isPseudomultiplicative_toPartialOrderedAction
    (α : PartialInverseSemigroupAction S A) :
    α.toPartialOrderedAction.IsPseudomultiplicative
      (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid := by
  refine isPseudomultiplicative_of_isStrong_preservesIdemInf
    (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid
    α.toPartialOrderedAction α.isStrong_toPartialOrderedAction
    ((PartialOrderedAction.preservesIdemInf_iff _ _).mpr ?_)
  intro e f m he hf _ hme hmf hglb
  have hm_eq : m = e * f := by
    have hinf := (ofInverseSemigroup_isInductiveGroupoid S).idemInf_unique he hf hme hmf hglb
    rwa [ofInverseSemigroup_idemInf_eq (fun _ _ ↦ Iff.rfl)] at hinf
  have he_idem : e ∈ idempotents S := ofInverseSemigroup_isIdentity_iff.mp he
  have he_star : star e = e := star_eq_self_of_mem_idempotents he_idem
  change α.carrier m = α.carrier e ⊓ α.carrier f
  rw [hm_eq]
  ext a
  have himg := α.image_inf_eq e f
  constructor
  · intro ha
    have ha_e : a ∈ α.carrier e := by
      have h1 : NaturalLE (e * f) e :=
        (exists_mul_idempotent_iff (e * f) e).mp
          ⟨f, ofInverseSemigroup_isIdentity_iff.mp hf, rfl⟩
      exact α.carrier_mono h1 ha
    have hmem : a ∈ ((α.carrier e ⊓ α.carrier (e * f) : NonUnitalSubring A) : Set A) :=
      ⟨ha_e, ha⟩
    rw [← himg] at hmem
    obtain ⟨x, hxf, hx_eq⟩ := hmem
    let x0 : A := x.1
    have hxe : x0 ∈ α.carrier e := by
      have hx2 : x0 ∈ α.carrier (star e) := x.2
      rwa [he_star] at hx2
    have hid : α.actVal e x0 x.2 = x0 := α.actVal_idempotent he_idem x0 x.2
    have hxa : x0 = a := hid.symm.trans hx_eq
    exact ⟨hxa ▸ hxe, hxa ▸ hxf⟩
  · rintro ⟨hae, haf⟩
    have ha_star : a ∈ α.carrier (star e) := by rw [he_star]; exact hae
    have hmem : a ∈ Set.image (fun x : α.carrier (star e) ↦ (α.act e x : A))
        {x : α.carrier (star e) | x.1 ∈ α.carrier f} :=
      ⟨⟨a, ha_star⟩, haf, α.actVal_idempotent he_idem a ha_star⟩
    rw [himg] at hmem
    exact hmem.2

private lemma ofIS_restrict_mul_star_eq (s t : S) :
    let e := (star s * s) * (t * star t)
    have he_id : (ofInverseSemigroup S).IsIdentity e :=
      ofInverseSemigroup_isIdentity_iff.mpr
        (mul_mem_idempotents (star_mul_self_mem_idempotents s) (mul_star_self_mem_idempotents t))
    have he_dom_s : e ≤ (ofInverseSemigroup S).dom s := by
      rw [ofInverseSemigroup_dom]
      exact (exists_mul_idempotent_iff e (star s * s)).mp
        ⟨t * star t, mul_star_self_mem_idempotents t, rfl⟩
    let s' := (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.restrict
      s e he_id he_dom_s
    s' * star s' = (s * t) * star (s * t) := by
  intro e he_id he_dom_s s'
  have he_idem : e ∈ idempotents S :=
    mul_mem_idempotents (star_mul_self_mem_idempotents s) (mul_star_self_mem_idempotents t)
  have hs'_eq : s' = s * e :=
    ofInverseSemigroup_restrict_eq (fun _ _ ↦ Iff.rfl) s e he_id he_dom_s
  rw [hs'_eq, star_mul s e, star_eq_self_of_mem_idempotents he_idem, star_mul s t]
  calc (s * e) * (e * star s)
      = s * (e * e) * star s := by simp only [_root_.mul_assoc]
    _ = s * ((star s * s) * (t * star t)) * star s := by
          rw [mem_idempotents_iff.mp he_idem]
    _ = (s * star s * s) * ((t * star t) * star s) := by simp only [_root_.mul_assoc]
    _ = (s * t) * (star t * star s) := by
          rw [InverseSemigroup.mul_star_mul_self]; simp only [_root_.mul_assoc]

private lemma ofIS_image_inf_eq
    (ω : PartialOrderedAction (ofInverseSemigroup S) A)
    (hPS : ω.IsPseudomultiplicative
      (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid)
    (s t : S) :
    Set.image
      (fun x : ω.carrier (star s) ↦
        ((subringEquivOfEq (congrArg ω.carrier (ofInverseSemigroup_inv s).symm)).trans
          (ω.act s) x : A))
      {x : ω.carrier (star s) | x.1 ∈ ω.carrier t} =
      ((ω.carrier s ⊓ ω.carrier (s * t) : NonUnitalSubring A) : Set A) := by
  obtain ⟨hStrong, hInf⟩ := isStrong_and_preservesIdemInf_of_isPseudomultiplicative
    (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid ω hPS
  let e : S := (star s * s) * (t * star t)
  have he_idem : e ∈ idempotents S :=
    mul_mem_idempotents (star_mul_self_mem_idempotents s) (mul_star_self_mem_idempotents t)
  have he_id : (ofInverseSemigroup S).IsIdentity e := ofInverseSemigroup_isIdentity_iff.mpr he_idem
  have he_dom_s : e ≤ (ofInverseSemigroup S).dom s := by
    rw [ofInverseSemigroup_dom]
    exact (exists_mul_idempotent_iff e (star s * s)).mp
      ⟨t * star t, mul_star_self_mem_idempotents t, rfl⟩
  have he_ran_t : e ≤ (ofInverseSemigroup S).ran t := by
    rw [ofInverseSemigroup_ran]
    exact (exists_idempotent_mul_iff e (t * star t)).mp
      ⟨star s * s, star_mul_self_mem_idempotents s, rfl⟩
  let s' := (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.restrict
    s e he_id he_dom_s
  let t' := (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.corestrict
    t e he_id he_ran_t
  have hs't'_comp : (ofInverseSemigroup S).Comp s' t' :=
    (ofInverseSemigroup S).comp_iff_dom_eq_ran.mpr
      (((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.dom_restrict
        s e he_id he_dom_s).trans
        ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.ran_corestrict
          t e he_id he_ran_t).symm)
  have hs't'_mul : (ofInverseSemigroup S).mul s' t' hs't'_comp = s * t := by
    rw [ofInverseSemigroup_mul hs't'_comp]
    dsimp only [s', t']
    rw [ofInverseSemigroup_restrict_eq (fun _ _ ↦ Iff.rfl) s e he_id he_dom_s,
      ofInverseSemigroup_corestrict_eq (fun _ _ ↦ Iff.rfl) t e he_id he_ran_t]
    calc (s * e) * (e * t)
        = s * ((e * e) * t) := by simp only [_root_.mul_assoc]
      _ = s * (e * t) := by rw [mem_idempotents_iff.mp he_idem]
      _ = (s * star s * s) * (t * star t * t) := by simp only [e, _root_.mul_assoc]
      _ = s * t := by
            rw [InverseSemigroup.mul_star_mul_self, InverseSemigroup.mul_star_mul_self]
  ext b
  simp only [Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨a, has, hat, rfl⟩
    have hae : a ∈ ω.carrier e := by
      have he_inf : ω.carrier e = ω.carrier (star s * s) ⊓ ω.carrier (t * star t) :=
        PartialOrderedAction.preservesIdemInf_apply hInf
          (ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
          (ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents t))
          he_id (by rwa [← ofInverseSemigroup_dom]) (by rwa [← ofInverseSemigroup_ran])
          (fun u _ hud hur ↦ by
            have h2 := (ofInverseSemigroup_isInductiveGroupoid S).le_idemInf
              (ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
              (ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents t))
              hud hur
            rwa [ofInverseSemigroup_idemInf_eq (fun _ _ ↦ Iff.rfl)] at h2)
      rw [he_inf]
      refine ⟨?_, ?_⟩
      · have hd := ω.le_dom s (by rwa [ofInverseSemigroup_inv])
        rwa [ofInverseSemigroup_dom] at hd
      · have hr := ω.le_ran t hat
        rwa [ofInverseSemigroup_ran] at hr
    have ha_s'inv : a ∈ ω.carrier ((ofInverseSemigroup S).inv s') := by
      have hle_ran : e ≤ (ofInverseSemigroup S).ran (star s) := by
        rw [ofInverseSemigroup_ran, star_star]
        have hd := he_dom_s
        rwa [ofInverseSemigroup_dom] at hd
      have hinv_eq : (ofInverseSemigroup S).inv s' =
          (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.corestrict
            (star s) e he_id hle_ran := by
        have h1 := (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.inv_restrict
          s e he_id he_dom_s
        simp only [ofInverseSemigroup_inv] at h1 ⊢
        exact h1
      rw [hinv_eq, hStrong]
      exact ⟨hae, has⟩
    have ha_t' : a ∈ ω.carrier t' := by
      rw [hStrong]
      exact ⟨hae, hat⟩
    have h_inf_mul := (ω.mem_inf_mul_iff hs't'_comp).mpr
      ⟨ω.actVal_mem s' a ha_s'inv, by rw [ω.actVal_inv_actVal]; exact ⟨ha_s'inv, ha_t'⟩⟩
    rw [hs't'_mul] at h_inf_mul
    have hact_eq : ((subringEquivOfEq (congrArg ω.carrier (ofInverseSemigroup_inv s).symm)).trans
        (ω.act s) ⟨a, has⟩ : A) = ω.actVal s' a ha_s'inv := by
      have h1 : ((subringEquivOfEq (congrArg ω.carrier (ofInverseSemigroup_inv s).symm)).trans
          (ω.act s) ⟨a, has⟩ : A) = ω.actVal s a (by rwa [ofInverseSemigroup_inv]) :=
        congrArg (fun x : ω.carrier ((ofInverseSemigroup S).inv s) ↦ (ω.act s x : A))
          (Subtype.ext (subringEquivOfEq_apply _ ⟨a, has⟩))
      exact h1.trans (ω.actVal_eq_of_le
        (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid
        ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.restrict_le
          s e he_id he_dom_s) a ha_s'inv _).symm
    rw [hact_eq]
    exact ⟨ω.carrier_mono
      ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.restrict_le
        s e he_id he_dom_s) h_inf_mul.1, h_inf_mul.2⟩
  · rintro ⟨hbs, hbst⟩
    have hbs' : b ∈ ω.carrier s' := by
      have hs'_corest : s' =
          (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.corestrict
            s ((ofInverseSemigroup S).ran s') ((ofInverseSemigroup S).isIdentity_ran s')
            ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.ran_mono
              ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.restrict_le
                s e he_id he_dom_s)) :=
        (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.corestrict_unique
          ((ofInverseSemigroup S).isIdentity_ran s')
          ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.ran_mono
            ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.restrict_le
              s e he_id he_dom_s))
          ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.restrict_le
            s e he_id he_dom_s) rfl
      rw [hs'_corest, hStrong]
      refine ⟨?_, hbs⟩
      have h1 := ω.le_ran (s * t) hbst
      rw [ofInverseSemigroup_ran, ← ofIS_restrict_mul_star_eq s t, ← ofInverseSemigroup_ran] at h1
      exact h1
    obtain ⟨_, ha_inf⟩ := (ω.mem_inf_mul_iff hs't'_comp).mp ⟨hbs', hs't'_mul.symm ▸ hbst⟩
    have ha_sstar : ω.actVal ((ofInverseSemigroup S).inv s') b (ω.mem_inv_inv hbs') ∈
        ω.carrier (star s) := by
      have h1 := ω.carrier_mono
        ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.inv_mono
          ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.restrict_le
            s e he_id he_dom_s)) ha_inf.1
      rwa [ofInverseSemigroup_inv] at h1
    have ha_t : ω.actVal ((ofInverseSemigroup S).inv s') b (ω.mem_inv_inv hbs') ∈
        ω.carrier t :=
      ω.carrier_mono
        ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.corestrict_le
          t e he_id he_ran_t) ha_inf.2
    refine ⟨_, ha_sstar, ha_t, ?_⟩
    have hact_eq : ((subringEquivOfEq (congrArg ω.carrier (ofInverseSemigroup_inv s).symm)).trans
        (ω.act s) ⟨_, ha_sstar⟩ : A) =
        ω.actVal s' (ω.actVal ((ofInverseSemigroup S).inv s') b (ω.mem_inv_inv hbs'))
          ha_inf.1 := by
      have h1 : ((subringEquivOfEq (congrArg ω.carrier (ofInverseSemigroup_inv s).symm)).trans
          (ω.act s) ⟨_, ha_sstar⟩ : A) = ω.actVal s _ (by rwa [ofInverseSemigroup_inv]) :=
        congrArg (fun x : ω.carrier ((ofInverseSemigroup S).inv s) ↦ (ω.act s x : A))
          (Subtype.ext (subringEquivOfEq_apply _ ⟨_, ha_sstar⟩))
      exact h1.trans (ω.actVal_eq_of_le
        (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid
        ((ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid.restrict_le
          s e he_id he_dom_s) _ ha_inf.1 _).symm
    exact hact_eq.trans (ω.actVal_actVal_inv s' b hbs')

/-- Translate a partial ordered action $\omega$ on $\mathbb{G}(S)$ satisfying `(PS)` back to a
partial inverse semigroup action on $S$. -/
noncomputable def PartialOrderedAction.toPartialInverseSemigroupAction
    (ω : PartialOrderedAction (ofInverseSemigroup S) A)
    (hPS : ω.IsPseudomultiplicative
      (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid) :
    PartialInverseSemigroupAction S A where
  carrier := ω.carrier
  act s :=
    (subringEquivOfEq (congrArg ω.carrier (ofInverseSemigroup_inv s).symm)).trans (ω.act s)
  mul_star_ideal s x a ha := by
    have h1 := ω.ran_ideal s (x := x) (by rwa [ofInverseSemigroup_ran])
    rwa [ofInverseSemigroup_ran] at h1
  le_mul_star s := by simpa only [ofInverseSemigroup_ran] using ω.le_ran s
  ideal_mul_star s x a hx ha := ω.ideal_ran s (by rwa [ofInverseSemigroup_ran]) ha
  iSup_idempotents := by
    simpa only [ofInverseSemigroup_isIdentity_iff] using ω.iSup_identities
  image_inf_eq := ofIS_image_inf_eq ω hPS
  act_comp {s t} {a} hat hact hast := by
    obtain ⟨hStrong, hInf⟩ := isStrong_and_preservesIdemInf_of_isPseudomultiplicative
      (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid ω hPS
    have hat' : a ∈ ω.carrier ((ofInverseSemigroup S).inv t) := by
      rwa [ofInverseSemigroup_inv]
    have hact_eq : ((subringEquivOfEq (congrArg ω.carrier (ofInverseSemigroup_inv t).symm)).trans
        (ω.act t) ⟨a, hat⟩ : A) = ω.actVal t a hat' :=
      congrArg (fun x : ω.carrier ((ofInverseSemigroup S).inv t) ↦ (ω.act t x : A))
        (Subtype.ext (subringEquivOfEq_apply _ ⟨a, hat⟩))
    have hact' : ω.actVal t a hat' ∈ ω.carrier ((ofInverseSemigroup S).inv s) := by
      rw [ofInverseSemigroup_inv, ← hact_eq]; exact hact
    have h_lhs : ((subringEquivOfEq (congrArg ω.carrier (ofInverseSemigroup_inv s).symm)).trans
        (ω.act s) ⟨_, hact⟩ : A) = ω.actVal s (ω.actVal t a hat') hact' :=
      congrArg (fun x : ω.carrier ((ofInverseSemigroup S).inv s) ↦ (ω.act s x : A))
        (Subtype.ext ((subringEquivOfEq_apply _ _).trans hact_eq))
    have h_rhs : ((subringEquivOfEq (congrArg ω.carrier
        (ofInverseSemigroup_inv (s * t)).symm)).trans (ω.act (s * t)) ⟨a, hast⟩ : A) =
        ω.actVal (s * t) a (by rwa [ofInverseSemigroup_inv]) :=
      congrArg (fun x : ω.carrier ((ofInverseSemigroup S).inv (s * t)) ↦ (ω.act (s * t) x : A))
        (Subtype.ext (subringEquivOfEq_apply _ ⟨a, hast⟩))
    let hOG := (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid
    let e : S := (star s * s) * (t * star t)
    have he_idem : e ∈ idempotents S :=
      mul_mem_idempotents (star_mul_self_mem_idempotents s) (mul_star_self_mem_idempotents t)
    have he_id : (ofInverseSemigroup S).IsIdentity e :=
      ofInverseSemigroup_isIdentity_iff.mpr he_idem
    have he_dom_s : e ≤ (ofInverseSemigroup S).dom s := by
      rw [ofInverseSemigroup_dom]
      exact (exists_mul_idempotent_iff e (star s * s)).mp
        ⟨t * star t, mul_star_self_mem_idempotents t, rfl⟩
    have he_ran_t : e ≤ (ofInverseSemigroup S).ran t := by
      rw [ofInverseSemigroup_ran]
      exact (exists_idempotent_mul_iff e (t * star t)).mp
        ⟨star s * s, star_mul_self_mem_idempotents s, rfl⟩
    let s' := hOG.restrict s e he_id he_dom_s
    let t' := hOG.corestrict t e he_id he_ran_t
    have hs't'_comp : (ofInverseSemigroup S).Comp s' t' :=
      (ofInverseSemigroup S).comp_iff_dom_eq_ran.mpr
        ((hOG.dom_restrict s e he_id he_dom_s).trans (hOG.ran_corestrict t e he_id he_ran_t).symm)
    have hs't'_mul : (ofInverseSemigroup S).mul s' t' hs't'_comp = s * t := by
      rw [ofInverseSemigroup_mul hs't'_comp]
      dsimp only [s', t']
      rw [ofInverseSemigroup_restrict_eq (fun _ _ ↦ Iff.rfl) s e he_id he_dom_s,
        ofInverseSemigroup_corestrict_eq (fun _ _ ↦ Iff.rfl) t e he_id he_ran_t]
      calc (s * e) * (e * t)
          = s * ((e * e) * t) := by simp only [_root_.mul_assoc]
        _ = s * (e * t) := by rw [mem_idempotents_iff.mp he_idem]
        _ = (s * star s * s) * (t * star t * t) := by simp only [e, _root_.mul_assoc]
        _ = s * t := by
              rw [InverseSemigroup.mul_star_mul_self, InverseSemigroup.mul_star_mul_self]
    have hye : ω.actVal t a hat' ∈ ω.carrier e := by
      have he_inf : ω.carrier e = ω.carrier (star s * s) ⊓ ω.carrier (t * star t) :=
        PartialOrderedAction.preservesIdemInf_apply hInf
          (ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
          (ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents t))
          he_id (by rwa [← ofInverseSemigroup_dom]) (by rwa [← ofInverseSemigroup_ran])
          (fun u _ hud hur ↦ by
            have h2 := (ofInverseSemigroup_isInductiveGroupoid S).le_idemInf
              (ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
              (ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents t))
              hud hur
            rwa [ofInverseSemigroup_idemInf_eq (fun _ _ ↦ Iff.rfl)] at h2)
      rw [he_inf]
      refine ⟨?_, ?_⟩
      · have hd := ω.le_dom s hact'
        rwa [ofInverseSemigroup_dom] at hd
      · have hr := ω.le_ran t (ω.actVal_mem t a hat')
        rwa [ofInverseSemigroup_ran] at hr
    have hyt' : ω.actVal t a hat' ∈ ω.carrier t' := by
      rw [hStrong]
      exact ⟨hye, ω.actVal_mem t a hat'⟩
    have ha_inv_t' : a ∈ ω.carrier ((ofInverseSemigroup S).inv t') := by
      have hback := ω.actVal_mem ((ofInverseSemigroup S).inv t') (ω.actVal t a hat')
        (ω.mem_inv_inv hyt')
      have heq := (ω.actVal_eq_of_le hOG (hOG.inv_mono (hOG.corestrict_le t e he_id he_ran_t))
        (ω.actVal t a hat') (ω.mem_inv_inv hyt')
        (ω.mem_inv_inv (ω.actVal_mem t a hat'))).trans
        (ω.actVal_inv_actVal t a hat')
      rwa [heq] at hback
    have hact_t'_eq : ω.actVal t' a ha_inv_t' = ω.actVal t a hat' :=
      ω.actVal_eq_of_le hOG (hOG.corestrict_le t e he_id he_ran_t) a ha_inv_t' hat'
    have hact_inv_s' : ω.actVal t' a ha_inv_t' ∈ ω.carrier ((ofInverseSemigroup S).inv s') := by
      have hle_ran : e ≤ (ofInverseSemigroup S).ran (star s) := by
        rw [ofInverseSemigroup_ran, star_star]
        have hd := he_dom_s
        rwa [ofInverseSemigroup_dom] at hd
      have hinv_s' : (ofInverseSemigroup S).inv s' =
          hOG.corestrict (star s) e he_id hle_ran := by
        have h1 := hOG.inv_restrict s e he_id he_dom_s
        simp only [ofInverseSemigroup_inv] at h1 ⊢
        exact h1
      rw [hinv_s', hStrong, hact_t'_eq]
      refine ⟨hye, ?_⟩
      rw [← ofInverseSemigroup_inv]
      exact hact'
    have ha_inv_s't' :
        a ∈ ω.carrier ((ofInverseSemigroup S).inv ((ofInverseSemigroup S).mul s' t' hs't'_comp)) :=
      ω.preimage_subset hs't'_comp ha_inv_t' hact_inv_s'
    have hcomp_s't' := ω.act_comp hs't'_comp ha_inv_t' hact_inv_s' ha_inv_s't'
    have hact_s'_eq : ω.actVal s' (ω.actVal t' a ha_inv_t') hact_inv_s' =
        ω.actVal s (ω.actVal t a hat') hact' :=
      (ω.actVal_congr hact_t'_eq hact_inv_s'
        (hact_t'_eq.symm ▸ hact_inv_s')).trans
        (ω.actVal_eq_of_le hOG (hOG.restrict_le s e he_id he_dom_s) _ _ hact')
    calc ((subringEquivOfEq (congrArg ω.carrier (ofInverseSemigroup_inv s).symm)).trans
          (ω.act s) ⟨_, hact⟩ : A)
        = ω.actVal s (ω.actVal t a hat') hact' := h_lhs
      _ = ω.actVal s' (ω.actVal t' a ha_inv_t') hact_inv_s' := hact_s'_eq.symm
      _ = ω.actVal ((ofInverseSemigroup S).mul s' t' hs't'_comp) a ha_inv_s't' := hcomp_s't'
      _ = ω.actVal (s * t) a (by rwa [ofInverseSemigroup_inv]) :=
            ω.actVal_heq hs't'_mul ha_inv_s't' _
      _ = ((subringEquivOfEq (congrArg ω.carrier
            (ofInverseSemigroup_inv (s * t)).symm)).trans (ω.act (s * t)) ⟨a, hast⟩ : A) :=
            h_rhs.symm

/-- Preunitality of $\alpha$ coincides with preunitality of $\omega_\alpha$ on $\mathbb{G}(S)$. -/
lemma isPreunital_toPartialOrderedAction_iff (α : PartialInverseSemigroupAction S A) :
    α.toPartialOrderedAction.IsPreunital ↔ α.IsPreunital := by
  change (∀ e : S, (ofInverseSemigroup S).IsIdentity e →
      ∃ u : A, PartialGroupoidAction.IsRingUnit (α.carrier e) u) ↔
    ∀ e : S, e ∈ idempotents S → ∃ u : A, PartialGroupoidAction.IsRingUnit (α.carrier e) u
  simp only [ofInverseSemigroup_isIdentity_iff]

/-- Unitality of $\alpha$ coincides with unitality of $\omega_\alpha$ on $\mathbb{G}(S)$. -/
lemma isUnital_toPartialOrderedAction_iff (α : PartialInverseSemigroupAction S A) :
    α.toPartialOrderedAction.IsUnital ↔ α.IsUnital := Iff.rfl

/-- Globality of $\alpha$ coincides with globality of $\omega_\alpha$ on $\mathbb{G}(S)$. -/
lemma isGlobal_toPartialOrderedAction_iff (α : PartialInverseSemigroupAction S A) :
    α.toPartialOrderedAction.IsGlobal ↔ α.IsGlobal := by
  change (∀ s : S, α.carrier s = α.carrier ((ofInverseSemigroup S).ran s)) ↔
    ∀ s : S, α.carrier s = α.carrier (s * star s)
  simp only [ofInverseSemigroup_ran]

private lemma ringEquiv_idem_congr {C : Type w} [NonUnitalRing C]
    {α : PartialInverseSemigroupAction S A} {γ : PartialInverseSemigroupAction S C}
    (φ : ∀ e : S, e ∈ idempotents S → α.carrier e ≃+* γ.carrier e)
    {e₁ e₂ : S} {he₁ : e₁ ∈ idempotents S} {he₂ : e₂ ∈ idempotents S} (h : e₁ = e₂)
    {x₁ : α.carrier e₁} {x₂ : α.carrier e₂} (hx : x₁.1 = x₂.1) :
    (φ e₁ he₁ x₁ : C) = (φ e₂ he₂ x₂ : C) := by
  subst h
  have hh : he₁ = he₂ := Subsingleton.elim _ _
  subst hh
  exact congrArg Subtype.val (congrArg (φ e₁ he₁) (Subtype.ext hx))

private lemma ringEquiv_id_congr {C : Type w} [NonUnitalRing C]
    {α : PartialInverseSemigroupAction S A} {γ : PartialInverseSemigroupAction S C}
    (ψ : ∀ e : S, (ofInverseSemigroup S).IsIdentity e → α.carrier e ≃+* γ.carrier e)
    {e₁ e₂ : S} {he₁ : (ofInverseSemigroup S).IsIdentity e₁}
    {he₂ : (ofInverseSemigroup S).IsIdentity e₂} (h : e₁ = e₂)
    {x₁ : α.carrier e₁} {x₂ : α.carrier e₂} (hx : x₁.1 = x₂.1) :
    (ψ e₁ he₁ x₁ : C) = (ψ e₂ he₂ x₂ : C) := by
  subst h
  have hh : he₁ = he₂ := Subsingleton.elim _ _
  subst hh
  exact congrArg Subtype.val (congrArg (ψ e₁ he₁) (Subtype.ext hx))

/-- Two partial inverse semigroup actions are equivalent if and only if their translated partial
ordered actions on $\mathbb{G}(S)$ are equivalent. -/
theorem isActionEquiv_iff_poActionEquiv {C : Type w} [NonUnitalRing C]
    (α : PartialInverseSemigroupAction S A) (γ : PartialInverseSemigroupAction S C) :
    ISActionEquiv α γ ↔ POActionEquiv α.toPartialOrderedAction γ.toPartialOrderedAction := by
  constructor
  · rintro ⟨φ, hcar, hact⟩
    refine ⟨fun e he ↦ φ e (ofInverseSemigroup_isIdentity_iff.mp he),
      fun s c ↦ ?_, fun s a ha hφa ↦ ?_⟩
    · change c ∈ γ.carrier s ↔ ∃ (a : A) (ha : a ∈ α.carrier s),
        (φ ((ofInverseSemigroup S).ran s)
          (ofInverseSemigroup_isIdentity_iff.mp ((ofInverseSemigroup S).isIdentity_ran s))
          ⟨a, α.toPartialOrderedAction.le_ran s ha⟩ : C) = c
      rw [hcar s c]
      refine exists_congr fun a ↦ exists_congr fun ha ↦ ?_
      have heq : (φ ((ofInverseSemigroup S).ran s)
          (ofInverseSemigroup_isIdentity_iff.mp ((ofInverseSemigroup S).isIdentity_ran s))
          ⟨a, α.toPartialOrderedAction.le_ran s ha⟩ : C) =
          (φ (s * star s) (mul_star_self_mem_idempotents s)
            ⟨a, α.le_mul_star s ha⟩ : C) :=
        ringEquiv_idem_congr φ (ofInverseSemigroup_ran s) rfl
      rw [heq]
    · have ha' : a ∈ α.carrier (star s) := by
        change a ∈ α.carrier ((ofInverseSemigroup S).inv s) at ha
        rwa [ofInverseSemigroup_inv] at ha
      have hdom_eq := ringEquiv_idem_congr φ
        (he₁ := ofInverseSemigroup_isIdentity_iff.mp ((ofInverseSemigroup S).isIdentity_dom s))
        (he₂ := star_mul_self_mem_idempotents s) (ofInverseSemigroup_dom s)
        (x₁ := ⟨a, α.toPartialOrderedAction.le_dom s ha⟩)
        (x₂ := ⟨a, α.le_star_mul s ha'⟩) rfl
      have hφa' : (φ (star s * s) (star_mul_self_mem_idempotents s)
          ⟨a, α.le_star_mul s ha'⟩ : C) ∈ γ.carrier (star s) := by
        change (φ ((ofInverseSemigroup S).dom s)
          (ofInverseSemigroup_isIdentity_iff.mp ((ofInverseSemigroup S).isIdentity_dom s))
          ⟨a, α.toPartialOrderedAction.le_dom s ha⟩ : C) ∈
          γ.carrier ((ofInverseSemigroup S).inv s) at hφa
        rw [ofInverseSemigroup_inv, hdom_eq] at hφa
        exact hφa
      have hlhs : (φ ((ofInverseSemigroup S).ran s)
          (ofInverseSemigroup_isIdentity_iff.mp ((ofInverseSemigroup S).isIdentity_ran s))
          ⟨α.toPartialOrderedAction.actVal s a ha,
            α.toPartialOrderedAction.le_ran s
              (α.toPartialOrderedAction.actVal_mem s a ha)⟩ : C) =
          (φ (s * star s) (mul_star_self_mem_idempotents s)
            ⟨α.actVal s a ha', α.le_mul_star s (α.actVal_mem s a ha')⟩ : C) :=
        ringEquiv_idem_congr φ (ofInverseSemigroup_ran s)
          (toPartialOrderedAction_actVal α s a ha)
      have hrhs : γ.toPartialOrderedAction.actVal s _ hφa =
          γ.actVal s (φ (star s * s) (star_mul_self_mem_idempotents s)
            ⟨a, α.le_star_mul s ha'⟩ : C) hφa' :=
        (toPartialOrderedAction_actVal γ s _ hφa).trans (γ.actVal_congr hdom_eq _ hφa')
      exact hlhs.trans ((hact s a ha' hφa').trans hrhs.symm)
  · rintro ⟨ψ, hcar, hact⟩
    have hcar' : ∀ (g : S) (c : C), c ∈ γ.carrier g ↔
        ∃ (a : A) (ha : a ∈ α.carrier g),
          (ψ ((ofInverseSemigroup S).ran g) ((ofInverseSemigroup S).isIdentity_ran g)
            ⟨a, α.toPartialOrderedAction.le_ran g ha⟩ : C) = c := hcar
    have hact' : ∀ (g : S) (a : A)
        (ha : a ∈ α.toPartialOrderedAction.carrier ((ofInverseSemigroup S).inv g))
        (hψa : (ψ ((ofInverseSemigroup S).dom g) ((ofInverseSemigroup S).isIdentity_dom g)
          ⟨a, α.toPartialOrderedAction.le_dom g ha⟩ : C) ∈
          γ.toPartialOrderedAction.carrier ((ofInverseSemigroup S).inv g)),
        (ψ ((ofInverseSemigroup S).ran g) ((ofInverseSemigroup S).isIdentity_ran g)
          ⟨α.toPartialOrderedAction.actVal g a ha,
            α.toPartialOrderedAction.le_ran g
              (α.toPartialOrderedAction.actVal_mem g a ha)⟩ : C) =
          γ.toPartialOrderedAction.actVal g
            (ψ ((ofInverseSemigroup S).dom g) ((ofInverseSemigroup S).isIdentity_dom g)
              ⟨a, α.toPartialOrderedAction.le_dom g ha⟩ : C) hψa := hact
    refine ⟨fun e he ↦ ψ e (ofInverseSemigroup_isIdentity_iff.mpr he),
      fun s c ↦ ?_, fun s a ha hψa ↦ ?_⟩
    · change c ∈ γ.carrier s ↔ ∃ (a : A) (ha : a ∈ α.carrier s),
        (ψ (s * star s)
          (ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents s))
          ⟨a, α.le_mul_star s ha⟩ : C) = c
      rw [hcar' s c]
      refine exists_congr fun a ↦ exists_congr fun ha ↦ ?_
      have heq : (ψ ((ofInverseSemigroup S).ran s) ((ofInverseSemigroup S).isIdentity_ran s)
          ⟨a, α.toPartialOrderedAction.le_ran s ha⟩ : C) =
          (ψ (s * star s)
            (ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents s))
            ⟨a, α.le_mul_star s ha⟩ : C) :=
        ringEquiv_id_congr ψ (ofInverseSemigroup_ran s) rfl
      rw [heq]
    · have ha' : a ∈ α.toPartialOrderedAction.carrier ((ofInverseSemigroup S).inv s) := by
        change a ∈ α.carrier ((ofInverseSemigroup S).inv s)
        rwa [ofInverseSemigroup_inv]
      have hdom_eq := ringEquiv_id_congr ψ
        (he₁ := ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
        (he₂ := (ofInverseSemigroup S).isIdentity_dom s) (ofInverseSemigroup_dom s).symm
        (x₁ := ⟨a, α.le_star_mul s ha⟩)
        (x₂ := ⟨a, α.toPartialOrderedAction.le_dom s ha'⟩) rfl
      have hψa' : (ψ ((ofInverseSemigroup S).dom s) ((ofInverseSemigroup S).isIdentity_dom s)
          ⟨a, α.toPartialOrderedAction.le_dom s ha'⟩ : C) ∈
          γ.toPartialOrderedAction.carrier ((ofInverseSemigroup S).inv s) := by
        change (ψ (star s * s)
          (ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
          ⟨a, α.le_star_mul s ha⟩ : C) ∈ γ.carrier (star s) at hψa
        have h1 : (ψ ((ofInverseSemigroup S).dom s) ((ofInverseSemigroup S).isIdentity_dom s)
            ⟨a, α.toPartialOrderedAction.le_dom s ha'⟩ : C) ∈ γ.carrier (star s) :=
          hdom_eq ▸ hψa
        change _ ∈ γ.carrier ((ofInverseSemigroup S).inv s)
        rwa [ofInverseSemigroup_inv]
      have hlhs : (ψ (s * star s)
          (ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents s))
          ⟨α.actVal s a ha, α.le_mul_star s (α.actVal_mem s a ha)⟩ : C) =
          (ψ ((ofInverseSemigroup S).ran s) ((ofInverseSemigroup S).isIdentity_ran s)
            ⟨α.toPartialOrderedAction.actVal s a ha',
              α.toPartialOrderedAction.le_ran s
                (α.toPartialOrderedAction.actVal_mem s a ha')⟩ : C) :=
        ringEquiv_id_congr ψ (ofInverseSemigroup_ran s).symm
          (toPartialOrderedAction_actVal α s a ha').symm
      have hrhs : γ.toPartialOrderedAction.actVal s _ hψa' =
          γ.actVal s (ψ (star s * s)
            (ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
            ⟨a, α.le_star_mul s ha⟩ : C) hψa :=
        (toPartialOrderedAction_actVal γ s _ hψa').trans (γ.actVal_congr hdom_eq.symm _ hψa)
      exact hlhs.trans ((hact' s a ha' hψa').trans hrhs)

private lemma map_idem_eq {B : Type w} [NonUnitalRing B]
    {α : PartialInverseSemigroupAction S A} {β : PartialInverseSemigroupAction S B}
    (φ : ∀ e : idempotents S, α.carrier e.1 →ₙ+* β.carrier e.1)
    {e₁ e₂ : S} {he₁ : e₁ ∈ idempotents S} {he₂ : e₂ ∈ idempotents S} (h : e₁ = e₂)
    (a : α.carrier e₁) :
    (φ ⟨e₁, he₁⟩ a : B) = (φ ⟨e₂, he₂⟩ ⟨a.1, h ▸ a.2⟩ : B) := by
  subst h; rfl

private lemma actVal_map_idem_eq {B : Type w} [NonUnitalRing B]
    {α : PartialInverseSemigroupAction S A} {β : PartialInverseSemigroupAction S B}
    (φ : ∀ e : idempotents S, α.carrier e.1 →ₙ+* β.carrier e.1)
    (t : S) {e₁ e₂ : S} {he₁ : e₁ ∈ idempotents S} {he₂ : e₂ ∈ idempotents S} (h : e₁ = e₂)
    (a : α.carrier e₁)
    (hx₁ : (φ ⟨e₁, he₁⟩ a : B) ∈ β.carrier (star t))
    (hx₂ : (φ ⟨e₂, he₂⟩ ⟨a.1, h ▸ a.2⟩ : B) ∈ β.carrier (star t)) :
    β.actVal t (φ ⟨e₁, he₁⟩ a : B) hx₁ =
      β.actVal t (φ ⟨e₂, he₂⟩ ⟨a.1, h ▸ a.2⟩ : B) hx₂ := by
  subst h; rfl

private lemma emb_carrier_congr_idem {B : Type w} [NonUnitalRing B]
    {α : PartialInverseSemigroupAction S A} {β : PartialInverseSemigroupAction S B}
    (φ : ∀ e : idempotents S, α.carrier e.1 →ₙ+* β.carrier e.1)
    {e₁ e₂ : S} {he₁ : e₁ ∈ idempotents S} {he₂ : e₂ ∈ idempotents S} (he : e₁ = e₂)
    {d₁ d₂ : S} {hd₁ : d₁ ∈ idempotents S} {hd₂ : d₂ ∈ idempotents S} (hd : d₁ = d₂)
    (s : S)
    {hx₁ : ∀ d : α.carrier d₁, (φ ⟨d₁, hd₁⟩ d).1 ∈ β.carrier (star s)}
    {hx₂ : ∀ d : α.carrier d₂, (φ ⟨d₂, hd₂⟩ d).1 ∈ β.carrier (star s)} :
    (Set.image (φ ⟨e₁, he₁⟩) {a : α.carrier e₁ | a.1 ∈ α.carrier s} =
      Set.range (φ ⟨e₁, he₁⟩) ∩
        {b : β.carrier e₁ | ∃ d : α.carrier d₁,
          β.actVal s (φ ⟨d₁, hd₁⟩ d).1 (hx₁ d) = b.1}) ↔
    (Set.image (φ ⟨e₂, he₂⟩) {a : α.carrier e₂ | a.1 ∈ α.carrier s} =
      Set.range (φ ⟨e₂, he₂⟩) ∩
        {b : β.carrier e₂ | ∃ d : α.carrier d₂,
          β.actVal s (φ ⟨d₂, hd₂⟩ d).1 (hx₂ d) = b.1}) := by
  subst he hd; exact Iff.rfl

private lemma map_id_eq {B : Type w} [NonUnitalRing B]
    {α : PartialInverseSemigroupAction S A} {β : PartialInverseSemigroupAction S B}
    (ψ : ∀ e : (ofInverseSemigroup S).identities,
      α.toPartialOrderedAction.carrier e.1 →ₙ+* β.toPartialOrderedAction.carrier e.1)
    {e₁ e₂ : S} {he₁ : (ofInverseSemigroup S).IsIdentity e₁}
    {he₂ : (ofInverseSemigroup S).IsIdentity e₂} (h : e₁ = e₂)
    (a : α.toPartialOrderedAction.carrier e₁) :
    (ψ ⟨e₁, he₁⟩ a : B) = (ψ ⟨e₂, he₂⟩ ⟨a.1, h ▸ a.2⟩ : B) := by
  subst h; rfl

private lemma actVal_map_id_eq {B : Type w} [NonUnitalRing B]
    {α : PartialInverseSemigroupAction S A} {β : PartialInverseSemigroupAction S B}
    (ψ : ∀ e : (ofInverseSemigroup S).identities,
      α.toPartialOrderedAction.carrier e.1 →ₙ+* β.toPartialOrderedAction.carrier e.1)
    (t : S) {e₁ e₂ : S} {he₁ : (ofInverseSemigroup S).IsIdentity e₁}
    {he₂ : (ofInverseSemigroup S).IsIdentity e₂} (h : e₁ = e₂)
    (a : α.toPartialOrderedAction.carrier e₁)
    (hx₁ : (ψ ⟨e₁, he₁⟩ a : B) ∈ β.carrier (star t))
    (hx₂ : (ψ ⟨e₂, he₂⟩ ⟨a.1, h ▸ a.2⟩ : B) ∈ β.carrier (star t)) :
    β.actVal t (ψ ⟨e₁, he₁⟩ a : B) hx₁ =
      β.actVal t (ψ ⟨e₂, he₂⟩ ⟨a.1, h ▸ a.2⟩ : B) hx₂ := by
  subst h; rfl

private lemma emb_carrier_congr_id {B : Type w} [NonUnitalRing B]
    {α : PartialInverseSemigroupAction S A} {β : PartialInverseSemigroupAction S B}
    (ψ : ∀ e : (ofInverseSemigroup S).identities,
      α.toPartialOrderedAction.carrier e.1 →ₙ+* β.toPartialOrderedAction.carrier e.1)
    {e₁ e₂ : S} {he₁ : (ofInverseSemigroup S).IsIdentity e₁}
    {he₂ : (ofInverseSemigroup S).IsIdentity e₂} (he : e₁ = e₂)
    {d₁ d₂ : S} {hd₁ : (ofInverseSemigroup S).IsIdentity d₁}
    {hd₂ : (ofInverseSemigroup S).IsIdentity d₂} (hd : d₁ = d₂)
    (s : S)
    {hx₁ : ∀ d : α.toPartialOrderedAction.carrier d₁, (ψ ⟨d₁, hd₁⟩ d).1 ∈ β.carrier (star s)}
    {hx₂ : ∀ d : α.toPartialOrderedAction.carrier d₂, (ψ ⟨d₂, hd₂⟩ d).1 ∈ β.carrier (star s)} :
    (Set.image (ψ ⟨e₁, he₁⟩) {a : α.toPartialOrderedAction.carrier e₁ | a.1 ∈ α.carrier s} =
      Set.range (ψ ⟨e₁, he₁⟩) ∩
        {b : β.toPartialOrderedAction.carrier e₁ | ∃ d : α.toPartialOrderedAction.carrier d₁,
          β.actVal s (ψ ⟨d₁, hd₁⟩ d).1 (hx₁ d) = b.1}) ↔
    (Set.image (ψ ⟨e₂, he₂⟩) {a : α.toPartialOrderedAction.carrier e₂ | a.1 ∈ α.carrier s} =
      Set.range (ψ ⟨e₂, he₂⟩) ∩
        {b : β.toPartialOrderedAction.carrier e₂ | ∃ d : α.toPartialOrderedAction.carrier d₂,
          β.actVal s (ψ ⟨d₂, hd₂⟩ d).1 (hx₂ d) = b.1}) := by
  subst he hd; exact Iff.rfl

/-- Globalization of partial inverse semigroup actions (`IsISGlobalization`) coincides with minimal
ordered globalization (`IsMinimalGlobalization`) of their translated actions on $\mathbb{G}(S)$. -/
theorem isISGlobalization_iff_isMinimalGlobalization {B : Type w} [NonUnitalRing B]
    (α : PartialInverseSemigroupAction S A) (β : PartialInverseSemigroupAction S B) :
    IsISGlobalization S α B β ↔
      Nonempty (IsMinimalGlobalization
        (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid
        α.toPartialOrderedAction B β.toPartialOrderedAction) := by
  rw [isISGlobalization_iff]
  constructor
  · rintro ⟨hglob, φ, hinj, hideal, hcar, hequiv, hspan⟩
    refine ⟨{
      isGlobal := (isGlobal_toPartialOrderedAction_iff β).mpr hglob
      emb := fun e ↦ φ ⟨e.1, ofInverseSemigroup_isIdentity_iff.mp e.2⟩
      emb_injective := fun e ↦ hinj ⟨e.1, ofInverseSemigroup_isIdentity_iff.mp e.2⟩
      emb_ideal := fun e b a ↦ hideal ⟨e.1, ofInverseSemigroup_isIdentity_iff.mp e.2⟩ b a
      emb_carrier := fun s ↦ by
        simp only [toPartialOrderedAction_actVal]
        exact (emb_carrier_congr_idem φ (he₂ := mul_star_self_mem_idempotents s)
          (ofInverseSemigroup_ran s) (hd₂ := star_mul_self_mem_idempotents s)
          (ofInverseSemigroup_dom s) s).mpr (hcar s)
      emb_equivariant := fun s a ha ↦ by
        have ha' : a ∈ α.carrier (star s) := by rwa [← ofInverseSemigroup_inv]
        simp only [toPartialOrderedAction_actVal]
        suffices h_eq :
            (φ ⟨s * star s, mul_star_self_mem_idempotents s⟩
              ⟨α.actVal s a ha', α.le_mul_star s (α.actVal_mem s a ha')⟩ : B) =
            (φ ⟨(ofInverseSemigroup S).ran s,
              ofInverseSemigroup_isIdentity_iff.mp ((ofInverseSemigroup S).isIdentity_ran s)⟩
              ⟨α.actVal s a ha', _⟩ : B) from
          (actVal_map_idem_eq φ s (he₂ := star_mul_self_mem_idempotents s)
            (ofInverseSemigroup_dom s) _ _ _).trans ((hequiv s a ha').trans h_eq)
        exact (map_idem_eq φ
          (he₁ := ofInverseSemigroup_isIdentity_iff.mp ((ofInverseSemigroup S).isIdentity_ran s))
          (he₂ := mul_star_self_mem_idempotents s)
          (ofInverseSemigroup_ran s) ⟨α.actVal s a ha', _⟩).symm
      span_eq := fun s ↦ by
        apply le_antisymm
        · change (β.carrier s).toAddSubgroup ≤ _
          rw [hspan s]
          refine AddSubgroup.closure_mono fun b ⟨t, ht, d, hb⟩ ↦ ?_
          simp only [toPartialOrderedAction_actVal]
          have hd' : d.1 ∈ α.carrier ((ofInverseSemigroup S).dom t) := by
            rw [ofInverseSemigroup_dom]; exact d.2
          refine ⟨t, by
            change NaturalLE ((ofInverseSemigroup S).ran t) ((ofInverseSemigroup S).ran s)
            rw [ofInverseSemigroup_ran, ofInverseSemigroup_ran]; exact ht.le,
            ⟨d.1, hd'⟩, ?_⟩
          exact hb.trans (actVal_map_idem_eq φ t (he₂ := star_mul_self_mem_idempotents t)
            (ofInverseSemigroup_dom t) ⟨d.1, hd'⟩ _ _).symm
        · refine (AddSubgroup.closure_le _).mpr ?_
          rintro b ⟨t, ht, d, rfl⟩
          have ht' : NaturalLE (t * star t) (s * star s) := by
            change NaturalLE ((ofInverseSemigroup S).ran t) ((ofInverseSemigroup S).ran s) at ht
            rwa [ofInverseSemigroup_ran, ofInverseSemigroup_ran] at ht
          have hmem : β.toPartialOrderedAction.actVal t
              (φ ⟨(ofInverseSemigroup S).dom t,
                ofInverseSemigroup_isIdentity_iff.mp ((ofInverseSemigroup S).isIdentity_dom t)⟩ d).1
              (mem_inv_of_mem_dom_id
                β.toPartialOrderedAction.toPartialGroupoidAction
                ((isGlobal_toPartialOrderedAction_iff β).mpr hglob) t
                (φ ⟨(ofInverseSemigroup S).dom t,
                  ofInverseSemigroup_isIdentity_iff.mp
                    ((ofInverseSemigroup S).isIdentity_dom t)⟩ d).2) ∈ β.carrier t :=
            β.toPartialOrderedAction.actVal_mem _ _ _
          change β.toPartialOrderedAction.actVal t _ _ ∈ β.carrier s
          exact (hglob s).symm ▸ ((β.le_mul_star t).trans (β.carrier_mono ht')) hmem
      min_span_eq := fun s ↦ by
        change (β.carrier s).toAddSubgroup = AddSubgroup.closure _
        rw [hspan s]
        congr 1
        ext b
        constructor
        · rintro ⟨t, ht, d, rfl⟩
          simp only [toPartialOrderedAction_actVal]
          have hd' : d.1 ∈ α.carrier ((ofInverseSemigroup S).dom t) := by
            rw [ofInverseSemigroup_dom]; exact d.2
          refine ⟨t, by rw [ofInverseSemigroup_ran, ofInverseSemigroup_ran]; exact ht,
            ⟨d.1, hd'⟩, ?_⟩
          exact (actVal_map_idem_eq φ t (he₂ := star_mul_self_mem_idempotents t)
            (ofInverseSemigroup_dom t) ⟨d.1, hd'⟩ _ _).symm
        · rintro ⟨t, ht, d, rfl⟩
          simp only [toPartialOrderedAction_actVal]
          have ht' : t * star t = s * star s := by
            simpa only [ofInverseSemigroup_ran] using ht
          let x : A := d.1
          have hx : x ∈ α.carrier ((ofInverseSemigroup S).dom t) := d.2
          rw [ofInverseSemigroup_dom] at hx
          refine ⟨t, ht', ⟨x, hx⟩, ?_⟩
          exact actVal_map_idem_eq φ t (he₂ := star_mul_self_mem_idempotents t)
            (ofInverseSemigroup_dom t) d _ _
    }⟩
  · rintro ⟨hm⟩
    refine ⟨(isGlobal_toPartialOrderedAction_iff β).mp hm.isGlobal,
      fun e ↦ hm.emb ⟨e.1, ofInverseSemigroup_isIdentity_iff.mpr e.2⟩,
      fun e ↦ hm.emb_injective ⟨e.1, ofInverseSemigroup_isIdentity_iff.mpr e.2⟩,
      fun e b a ↦ hm.emb_ideal ⟨e.1, ofInverseSemigroup_isIdentity_iff.mpr e.2⟩ b a,
      fun s ↦ by
        have h := hm.emb_carrier s
        simp only [toPartialOrderedAction_actVal] at h
        exact (emb_carrier_congr_id hm.emb
          (he₂ := ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents s))
          (ofInverseSemigroup_ran s)
          (hd₂ := ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
          (ofInverseSemigroup_dom s) s).mp h,
      fun s a ha ↦ by
        have ha' : a ∈ α.toPartialOrderedAction.carrier ((ofInverseSemigroup S).inv s) := by
          change a ∈ α.carrier ((ofInverseSemigroup S).inv s)
          rw [ofInverseSemigroup_inv]; exact ha
        have h := hm.emb_equivariant s a ha'
        simp only [toPartialOrderedAction_actVal] at h
        rw [actVal_map_id_eq hm.emb s
            (he₂ := ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents s))
            (ofInverseSemigroup_dom s),
          map_id_eq hm.emb
            (he₂ := ofInverseSemigroup_isIdentity_iff.mpr (mul_star_self_mem_idempotents s))
            (ofInverseSemigroup_ran s)] at h
        exact h.trans (congrArg Subtype.val (congrArg _ (Subtype.ext
          (α.actVal_congr rfl _ _)))),
      fun s ↦ by
        have h := hm.min_span_eq s
        change (β.carrier s).toAddSubgroup = AddSubgroup.closure _ at h
        rw [h]
        congr 1
        ext b
        constructor
        · rintro ⟨t, ht, d, rfl⟩
          simp only [toPartialOrderedAction_actVal]
          have ht' : t * star t = s * star s := by
            simpa only [ofInverseSemigroup_ran] using ht
          let x : A := d.1
          have hx : x ∈ α.carrier ((ofInverseSemigroup S).dom t) := d.2
          rw [ofInverseSemigroup_dom] at hx
          refine ⟨t, ht', ⟨x, hx⟩, ?_⟩
          rw [actVal_map_id_eq hm.emb t
            (he₂ := ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents t))
            (ofInverseSemigroup_dom t)]
          rfl
        · rintro ⟨t, ht, d, rfl⟩
          simp only [toPartialOrderedAction_actVal]
          refine ⟨t, by rw [ofInverseSemigroup_ran, ofInverseSemigroup_ran]; exact ht,
            ⟨d.1, by change d.1 ∈ α.carrier ((ofInverseSemigroup S).dom t)
                     rw [ofInverseSemigroup_dom]; exact d.2⟩, ?_⟩
          rw [actVal_map_id_eq hm.emb t
            (he₂ := ofInverseSemigroup_isIdentity_iff.mpr (star_mul_self_mem_idempotents t))
            (ofInverseSemigroup_dom t)]
          rfl⟩

end ESNTranslation

/-! ### 2. Local Units of Inverse Semigroup Globalizations -/

section LocalUnits

lemma centralIdempotent_sup {R : Type*} [NonUnitalRing R] {e₁ e₂ : R}
    (h₁ : e₁ * e₁ = e₁ ∧ ∀ z : R, e₁ * z = z * e₁)
    (h₂ : e₂ * e₂ = e₂ ∧ ∀ z : R, e₂ * z = z * e₂) :
    let u := e₁ + e₂ - e₁ * e₂
    (u * u = u ∧ ∀ z : R, u * z = z * u) ∧
      (∀ x : R, e₁ * x = x → u * x = x) ∧
      (∀ y : R, e₂ * y = y → u * y = y) := by
  intro u
  have he12_comm : e₁ * e₂ = e₂ * e₁ := h₁.2 e₂
  have hfix₁ : ∀ x : R, e₁ * x = x → u * x = x := fun x hx ↦ by
    have hmul : (e₁ * e₂) * x = e₂ * x := by rw [he12_comm, _root_.mul_assoc, hx]
    calc u * x = e₁ * x + e₂ * x - (e₁ * e₂) * x := by
          simp only [u, sub_mul, add_mul]
      _ = x + e₂ * x - e₂ * x := by rw [hx, hmul]
      _ = x := add_sub_cancel_right x (e₂ * x)
  have hfix₂ : ∀ y : R, e₂ * y = y → u * y = y := fun y hy ↦ by
    have hmul : (e₁ * e₂) * y = e₁ * y := by rw [_root_.mul_assoc, hy]
    calc u * y = e₁ * y + e₂ * y - (e₁ * e₂) * y := by
          simp only [u, sub_mul, add_mul]
      _ = e₁ * y + y - e₁ * y := by rw [hy, hmul]
      _ = y := add_sub_cancel_left (e₁ * y) y
  have hue₁ : u * e₁ = e₁ := hfix₁ e₁ h₁.1
  have hue₂ : u * e₂ = e₂ := hfix₂ e₂ h₂.1
  refine ⟨⟨?_, fun z ↦ ?_⟩, hfix₁, hfix₂⟩
  · calc u * u = u * e₁ + u * e₂ - u * (e₁ * e₂) := by
          simp only [u, mul_sub, mul_add]
      _ = e₁ + e₂ - (u * e₁) * e₂ := by rw [← _root_.mul_assoc, hue₁, hue₂]
      _ = u := by rw [hue₁]
  · have h12z : (e₁ * e₂) * z = z * (e₁ * e₂) := by
      rw [_root_.mul_assoc, h₂.2 z, ← _root_.mul_assoc, h₁.2 z, _root_.mul_assoc]
    calc u * z = e₁ * z + e₂ * z - (e₁ * e₂) * z := by simp only [u, sub_mul, add_mul]
      _ = z * e₁ + z * e₂ - z * (e₁ * e₂) := by rw [h₁.2 z, h₂.2 z, h12z]
      _ = z * u := by simp only [u, mul_sub, mul_add]

/-- Every inverse-semigroup globalization $\beta$ of a unital partial action $\alpha$ has local
units in each ideal $B_s$ ($s \in S$). -/
theorem IsISGlobalization.hasLocalUnits {S : Type u} [InverseSemigroup S]
    {A : Type v} [NonUnitalRing A] {α : PartialInverseSemigroupAction S A} (hu : α.IsUnital)
    {B : Type w} [NonUnitalRing B] {β : PartialInverseSemigroupAction S B}
    (hglob : IsISGlobalization S α B β) (s : S) :
    PartialGroupoidAction.HasLocalUnits (β.carrier s) := by
  obtain ⟨hβ_glob, φ, _, hideal, _, _, hspan⟩ := hglob
  let E : Set (β.carrier s) := {e | e * e = e ∧ ∀ z : β.carrier s, e * z = z * e}
  refine ⟨E, fun _ he ↦ he, ?_⟩
  rintro ⟨b, hb⟩
  have hb_add : b ∈ (β.carrier s).toAddSubgroup := hb
  rw [hspan s] at hb_add
  suffices hP : ∀ x ∈ AddSubgroup.closure
      {b : B | ∃ (t : S) (_ : t * star t = s * star s) (d : α.carrier (star t * t)),
        b = β.actVal t (φ ⟨star t * t, star_mul_self_mem_idempotents t⟩ d).1
          (by rw [hβ_glob (star t), star_star]
              exact (φ ⟨star t * t, star_mul_self_mem_idempotents t⟩ d).2)},
      ∀ hx : x ∈ β.carrier s, ∃ e ∈ E, e * ⟨x, hx⟩ = ⟨x, hx⟩ from hP b hb_add hb
  intro x hx_cl
  induction hx_cl using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨t, ht, d, rfl⟩ := hy
    intro hy_s
    let ed : idempotents S := ⟨star t * t, star_mul_self_mem_idempotents t⟩
    let u₀ : α.carrier ed.1 := ⟨α.unit hu ed.1, α.unit_mem hu ed.1⟩
    have hu₀_idem : φ ed u₀ * φ ed u₀ = φ ed u₀ := by
      rw [← map_mul]; congr 1; exact Subtype.ext (α.unit_mul_of_mem hu u₀.2)
    have hu₀_d : φ ed u₀ * φ ed d = φ ed d := by
      rw [← map_mul]; congr 1; exact Subtype.ext (α.unit_mul_of_mem hu d.2)
    have hu_dom : (φ ed u₀).1 ∈ β.carrier (star t) := by
      rw [hβ_glob (star t), star_star]; exact (φ ed u₀).2
    have hd_dom : (φ ed d).1 ∈ β.carrier (star t) := by
      rw [hβ_glob (star t), star_star]; exact (φ ed d).2
    have hcar_eq : β.carrier t = β.carrier s :=
      (hβ_glob t).trans (ht ▸ (hβ_glob s).symm)
    let u_val : B := β.actVal t (φ ed u₀).1 hu_dom
    have hu_s : u_val ∈ β.carrier s := hcar_eq ▸ β.actVal_mem t (φ ed u₀).1 hu_dom
    refine ⟨⟨u_val, hu_s⟩, ⟨Subtype.ext ?_, fun z ↦ Subtype.ext ?_⟩, Subtype.ext ?_⟩
    · change u_val * u_val = u_val
      rw [← β.actVal_mul t hu_dom hu_dom]
      exact β.actVal_congr (congrArg Subtype.val hu₀_idem) _ hu_dom
    · have hz_t : z.1 ∈ β.carrier t := hcar_eq.symm ▸ z.2
      let z' : B := β.actVal (star t) z.1 (β.mem_star_star hz_t)
      have hz'_star : z' ∈ β.carrier (star t) := β.actVal_mem _ _ _
      have hz'_ed : z' ∈ β.carrier ed.1 := by
        have h1 : β.carrier (star t) = β.carrier (star t * t) := by
          rw [hβ_glob (star t), star_star]
        exact h1 ▸ hz'_star
      obtain ⟨⟨cL, hcL⟩, ⟨cR, hcR⟩⟩ := hideal ed ⟨z', hz'_ed⟩ u₀
      have hcL_fix : φ ed cL * φ ed u₀ = φ ed cL := by
        rw [← map_mul]; congr 1; exact Subtype.ext (α.mul_unit_of_mem hu cL.2)
      have hcR_fix : φ ed u₀ * φ ed cR = φ ed cR := by
        rw [← map_mul]; congr 1; exact Subtype.ext (α.unit_mul_of_mem hu cR.2)
      have hcomm_ed : φ ed u₀ * ⟨z', hz'_ed⟩ = ⟨z', hz'_ed⟩ * φ ed u₀ := by
        calc φ ed u₀ * ⟨z', hz'_ed⟩
            = φ ed cR := hcR.symm
          _ = φ ed cR * φ ed u₀ := by
                rw [← map_mul]; congr 1; exact Subtype.ext (α.mul_unit_of_mem hu cR.2).symm
          _ = (φ ed u₀ * ⟨z', hz'_ed⟩) * φ ed u₀ := by rw [hcR]
          _ = φ ed u₀ * (⟨z', hz'_ed⟩ * φ ed u₀) := _root_.mul_assoc _ _ _
          _ = φ ed u₀ * φ ed cL := by rw [← hcL]
          _ = φ ed cL := by
                rw [← map_mul]; congr 1; exact Subtype.ext (α.unit_mul_of_mem hu cL.2)
          _ = ⟨z', hz'_ed⟩ * φ ed u₀ := hcL
      have hcomm_val : (φ ed u₀).1 * z' = z' * (φ ed u₀).1 := congrArg Subtype.val hcomm_ed
      change u_val * z.1 = z.1 * u_val
      have hz_act : β.actVal t z' hz'_star = z.1 := β.actVal_actVal_star t z.1 hz_t
      calc u_val * z.1
          = β.actVal t (φ ed u₀).1 hu_dom * β.actVal t z' hz'_star := by rw [hz_act]
        _ = β.actVal t ((φ ed u₀).1 * z') ((β.carrier (star t)).mul_mem hu_dom hz'_star) :=
              (β.actVal_mul t hu_dom hz'_star).symm
        _ = β.actVal t (z' * (φ ed u₀).1) ((β.carrier (star t)).mul_mem hz'_star hu_dom) :=
              β.actVal_congr hcomm_val _ _
        _ = β.actVal t z' hz'_star * u_val := β.actVal_mul t hz'_star hu_dom
        _ = z.1 * u_val := by rw [hz_act]
    · change u_val * β.actVal t (φ ed d).1 hd_dom = β.actVal t (φ ed d).1 hd_dom
      rw [← β.actVal_mul t hu_dom hd_dom]
      exact β.actVal_congr (congrArg Subtype.val hu₀_d) _ hd_dom
  | zero =>
    intro h0
    exact ⟨0, ⟨zero_mul 0, fun w ↦ (zero_mul w).trans (mul_zero w).symm⟩, zero_mul _⟩
  | add x₁ x₂ hx₁_cl hx₂_cl ih₁ ih₂ =>
    have hmem_of_cl : ∀ w ∈ AddSubgroup.closure
        {b : B | ∃ (t : S) (_ : t * star t = s * star s) (d : α.carrier (star t * t)),
          b = β.actVal t (φ ⟨star t * t, star_mul_self_mem_idempotents t⟩ d).1
            (by rw [hβ_glob (star t), star_star]
                exact (φ ⟨star t * t, star_mul_self_mem_idempotents t⟩ d).2)},
        w ∈ β.carrier s := by
      rw [← hspan s]; exact fun _ hw ↦ hw
    intro h12
    obtain ⟨e₁, he₁, hfix₁⟩ := ih₁ (hmem_of_cl x₁ hx₁_cl)
    obtain ⟨e₂, he₂, hfix₂⟩ := ih₂ (hmem_of_cl x₂ hx₂_cl)
    obtain ⟨hu, hu₁, hu₂⟩ := centralIdempotent_sup he₁ he₂
    refine ⟨e₁ + e₂ - e₁ * e₂, hu, ?_⟩
    have hsum : (⟨x₁ + x₂, h12⟩ : β.carrier s) =
        ⟨x₁, hmem_of_cl x₁ hx₁_cl⟩ + ⟨x₂, hmem_of_cl x₂ hx₂_cl⟩ := rfl
    rw [hsum, mul_add, hu₁ _ hfix₁, hu₂ _ hfix₂]
  | neg x _ ih =>
    intro hnx
    have hx : x ∈ β.carrier s := by simpa only [neg_neg] using (β.carrier s).neg_mem hnx
    obtain ⟨e, he, hfix⟩ := ih hx
    refine ⟨e, he, ?_⟩
    have hneg : (⟨-x, hnx⟩ : β.carrier s) = -⟨x, hx⟩ := rfl
    rw [hneg, mul_neg, hfix]

end LocalUnits

end Papers.arxiv_2402_16758
