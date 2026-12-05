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

public import Papers.arxiv_2402_16758.Defs
public import Papers.arxiv_2402_16758.InverseSemigroupPremorphism
public import PaperLib.GroupTheory.Semigroup.InversePremorphism

/-!
# Partial Actions of Inverse Semigroups on Rings

Formalizes partial actions of inverse semigroups on rings, their globalizations, and the induced
premorphism into the symmetric inverse semigroup from Subsection 5.2 of Lautenschlaeger and
Tamusiunas (`arXiv:2402.16758`, lines 769–808):
- Partial actions of inverse semigroups on rings (`PartialInverseSemigroupAction`) and the
  Beuter–Gonçalves Proposition 2.2 identities (`actVal_idempotent`, `actVal_star_actVal`,
  `actVal_actVal_star`, `carrier_mono`, `actVal_eq_of_naturalLE`).
- Preunital, unital, and global inverse semigroup actions, action equivalence (`ISActionEquiv`),
  and globalization (`IsISGlobalization`).
- Induced inverse semigroup premorphism $\gamma_\alpha : S \to \mathcal{I}(A)$
  (`inducedPremorphism`, `isInverseSemigroupPremorphism_inducedPremorphism`).

## Main declarations
- `Papers.arxiv_2402_16758.PartialInverseSemigroupAction`
- `Papers.arxiv_2402_16758.PartialInverseSemigroupAction.ISActionEquiv`,
  `Papers.arxiv_2402_16758.PartialInverseSemigroupAction.IsISGlobalization`
- `PartialInverseSemigroupAction.inducedPremorphism`,
  `PartialInverseSemigroupAction.isInverseSemigroupPremorphism_inducedPremorphism`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Subsection 5.2, Definition 5.7 (lines 771–779): `PartialInverseSemigroupAction`.
  - Subsection 5.2, Definition 5.8 (`\label{defglobseminv}`, lines 782–793):
    `PartialInverseSemigroupAction.IsISGlobalization`.
  - Subsection 5.2, Lemma 5.9 (`\label{alpha_induz}`, lines 803–808):
    `PartialInverseSemigroupAction.inducedPremorphism`,
    `PartialInverseSemigroupAction.isInverseSemigroupPremorphism_inducedPremorphism`.

## Formalization Notes
None in Definitions 5.7–5.8 or Lemma 5.9.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid InverseSemigroup

universe u v w

/-! ### 1. Partial Inverse Semigroup Actions and Basic Identities -/

/-- A *partial action* $\alpha = (A_s, \alpha_s)_{s \in S}$ of an inverse semigroup $S$ on a
possibly non-unital associative ring $A$ consists of two-sided ideals $A_{s s^*} \triangleleft A$,
two-sided ideals $A_s \triangleleft A_{s s^*}$, and ring isomorphisms $\alpha_s : A_{s^*} \simeq+*
A_s$ satisfying (P1'), (P2'), and (P3'). -/
structure PartialInverseSemigroupAction (S : Type u) [InverseSemigroup S]
    (A : Type v) [NonUnitalRing A] where
  /-- Ideal/subring $A_s \subseteq A$ associated to each element $s \in S$. -/
  carrier : S → NonUnitalSubring A
  /-- Ring isomorphism $\alpha_s : A_{s^*} \simeq+* A_s$ for each $s \in S$. -/
  act : ∀ s : S, carrier (star s) ≃+* carrier s
  /-- $A_{s s^*}$ is a two-sided ideal of $A$ for all $s \in S$. -/
  mul_star_ideal : ∀ s : S, ∀ ⦃x a : A⦄, a ∈ carrier (s * star s) →
    x * a ∈ carrier (s * star s) ∧ a * x ∈ carrier (s * star s)
  /-- $A_s \subseteq A_{s s^*}$ for all $s \in S$. -/
  le_mul_star : ∀ s : S, carrier s ≤ carrier (s * star s)
  /-- $A_s$ is a two-sided ideal of $A_{s s^*}$ for all $s \in S$. -/
  ideal_mul_star : ∀ s : S, ∀ ⦃x a : A⦄, x ∈ carrier (s * star s) → a ∈ carrier s →
    x * a ∈ carrier s ∧ a * x ∈ carrier s
  /-- (P1') $A = \sum_{e \in E(S)} A_e$. -/
  iSup_idempotents : (⨆ (e : S) (_ : e ∈ idempotents S), (carrier e).toAddSubgroup) = ⊤
  /-- (P2') $\alpha_s(A_{s^*} \cap A_t) = A_s \cap A_{st}$ for all $s, t \in S$. -/
  image_inf_eq : ∀ s t : S,
    Set.image (fun x : carrier (star s) ↦ (act s x : A))
      {x : carrier (star s) | x.1 ∈ carrier t} =
      ((carrier s ⊓ carrier (s * t) : NonUnitalSubring A) : Set A)
  /-- (P3') $\alpha_s(\alpha_t(a)) = \alpha_{st}(a)$ on $A_{t^*} \cap A_{(st)^*}$. -/
  act_comp : ∀ ⦃s t : S⦄ ⦃a : A⦄ (hat : a ∈ carrier (star t))
    (hact : (act t ⟨a, hat⟩ : A) ∈ carrier (star s))
    (hast : a ∈ carrier (star (s * t))),
    (act s ⟨(act t ⟨a, hat⟩ : A), hact⟩ : A) = (act (s * t) ⟨a, hast⟩ : A)

namespace PartialInverseSemigroupAction

section Basic

variable {S : Type u} [InverseSemigroup S] {A : Type v} [NonUnitalRing A]
  (α : PartialInverseSemigroupAction S A)

lemma mem_star_star {s : S} {a : A} (ha : a ∈ α.carrier s) :
    a ∈ α.carrier (star (star s)) := by
  rw [star_star]; exact ha

/-- Evaluate $\alpha_s(a) \in A_s$ on an element $a \in A_{s^*}$ with explicit proof `ha`. -/
@[expose] def actVal (s : S) (a : A) (ha : a ∈ α.carrier (star s)) : A :=
  (α.act s ⟨a, ha⟩ : A)

lemma actVal_def (s : S) (a : A) (ha : a ∈ α.carrier (star s)) :
    α.actVal s a ha = (α.act s ⟨a, ha⟩ : A) := rfl

@[simp] lemma actVal_mem (s : S) (a : A) (ha : a ∈ α.carrier (star s)) :
    α.actVal s a ha ∈ α.carrier s :=
  (α.act s ⟨a, ha⟩).2

lemma actVal_congr {s : S} {a b : A} (hab : a = b) (ha : a ∈ α.carrier (star s))
    (hb : b ∈ α.carrier (star s)) : α.actVal s a ha = α.actVal s b hb := by
  subst hab; rfl

lemma actVal_heq {s t : S} (hst : s = t) {a : A} (has : a ∈ α.carrier (star s))
    (hat : a ∈ α.carrier (star t)) : α.actVal s a has = α.actVal t a hat := by
  subst hst; rfl

lemma actVal_injective (s : S) {a b : A} {ha : a ∈ α.carrier (star s)}
    {hb : b ∈ α.carrier (star s)} (h : α.actVal s a ha = α.actVal s b hb) : a = b :=
  congrArg Subtype.val ((α.act s).injective (Subtype.ext h))

@[simp] lemma actVal_zero (s : S) :
    α.actVal s 0 (α.carrier (star s)).zero_mem = 0 := by
  simp only [actVal_def]; exact congrArg Subtype.val (map_zero (α.act s))

@[simp] lemma actVal_add (s : S) {a b : A} (ha : a ∈ α.carrier (star s))
    (hb : b ∈ α.carrier (star s)) :
    α.actVal s (a + b) ((α.carrier (star s)).add_mem ha hb) =
      α.actVal s a ha + α.actVal s b hb := by
  simp only [actVal_def]; exact congrArg Subtype.val (map_add (α.act s) ⟨a, ha⟩ ⟨b, hb⟩)

@[simp] lemma actVal_neg (s : S) {a : A} (ha : a ∈ α.carrier (star s)) :
    α.actVal s (-a) ((α.carrier (star s)).neg_mem ha) = -α.actVal s a ha := by
  simp only [actVal_def]; exact congrArg Subtype.val (map_neg (α.act s) ⟨a, ha⟩)

@[simp] lemma actVal_sub (s : S) {a b : A} (ha : a ∈ α.carrier (star s))
    (hb : b ∈ α.carrier (star s)) :
    α.actVal s (a - b) ((α.carrier (star s)).sub_mem ha hb) =
      α.actVal s a ha - α.actVal s b hb := by
  simp only [actVal_def]; exact congrArg Subtype.val (map_sub (α.act s) ⟨a, ha⟩ ⟨b, hb⟩)

@[simp] lemma actVal_mul (s : S) {a b : A} (ha : a ∈ α.carrier (star s))
    (hb : b ∈ α.carrier (star s)) :
    α.actVal s (a * b) ((α.carrier (star s)).mul_mem ha hb) =
      α.actVal s a ha * α.actVal s b hb := by
  simp only [actVal_def]; exact congrArg Subtype.val (map_mul (α.act s) ⟨a, ha⟩ ⟨b, hb⟩)

/-- $A_{s^*} \subseteq A_{s^* s}$ for all $s \in S$. -/
lemma le_star_mul (s : S) : α.carrier (star s) ≤ α.carrier (star s * s) := by
  simpa only [star_star] using α.le_mul_star (star s)

/-- $A_{s^* s}$ is a two-sided ideal of $A$ for all $s \in S$. -/
lemma star_mul_ideal (s : S) {x a : A} (ha : a ∈ α.carrier (star s * s)) :
    x * a ∈ α.carrier (star s * s) ∧ a * x ∈ α.carrier (star s * s) := by
  have ha' : a ∈ α.carrier (star s * star (star s)) := by simpa only [star_star] using ha
  simpa only [star_star] using α.mul_star_ideal (star s) ha'

/-- Idempotents $e \in E(S)$ act as the identity on $A_e$. -/
@[simp] theorem actVal_idempotent {e : S} (he : e ∈ idempotents S) (a : A)
    (ha : a ∈ α.carrier (star e)) : α.actVal e a ha = a := by
  have he_star : star e = e := star_eq_self_of_mem_idempotents he
  have hact_star : α.actVal e a ha ∈ α.carrier (star e) := he_star.symm ▸ α.actVal_mem e a ha
  have ha_ee : a ∈ α.carrier (star (e * e)) := by
    rw [mem_idempotents_iff.mp he]; exact ha
  have hcomp := α.act_comp ha hact_star ha_ee
  have hmul : α.actVal e (α.actVal e a ha) hact_star = α.actVal e a ha :=
    hcomp.trans (α.actVal_heq (mem_idempotents_iff.mp he) ha_ee ha)
  have hsub : α.act e ⟨α.actVal e a ha, hact_star⟩ = α.act e ⟨a, ha⟩ := Subtype.ext hmul
  exact congrArg Subtype.val ((α.act e).injective hsub)

/-- Inverse-action cancellation $\alpha_{s^*}(\alpha_s(a)) = a$ for $a \in A_{s^*}$. -/
@[simp] theorem actVal_star_actVal (s : S) (a : A) (ha : a ∈ α.carrier (star s)) :
    α.actVal (star s) (α.actVal s a ha) (α.mem_star_star (α.actVal_mem s a ha)) = a := by
  have hact_s : α.actVal s a ha ∈ α.carrier (star (star s)) :=
    α.mem_star_star (α.actVal_mem s a ha)
  have ha_mul : a ∈ α.carrier (star (star s * s)) := by
    rw [star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents s)]
    exact α.le_star_mul s ha
  have hcomp := α.act_comp ha hact_s ha_mul
  exact hcomp.trans (α.actVal_idempotent (star_mul_self_mem_idempotents s) a ha_mul)

/-- Dual inverse-action cancellation $\alpha_s(\alpha_{s^*}(b)) = b$ for $b \in A_s$. -/
@[simp] theorem actVal_actVal_star (s : S) (b : A) (hb : b ∈ α.carrier s) :
    α.actVal s (α.actVal (star s) b (α.mem_star_star hb))
      (α.actVal_mem (star s) b (α.mem_star_star hb)) = b := by
  have hb' : b ∈ α.carrier (star (star s)) := α.mem_star_star hb
  simpa only [star_star] using α.actVal_star_actVal (star s) b hb'

/-- Monotonicity $s \preceq t \implies A_s \subseteq A_t$. -/
theorem carrier_mono {s t : S} (hst : NaturalLE s t) : α.carrier s ≤ α.carrier t := by
  intro b hb
  have hst_eq : s = t * (star s * s) := (naturalLE_iff.mp hst).trans (_root_.mul_assoc t _ _)
  have hstar_eq : star s = (star s * s) * star t := by
    calc star s = star (t * (star s * s)) := congrArg star hst_eq
      _ = star (star s * s) * star t := star_mul t (star s * s)
      _ = (star s * s) * star t := by
            rw [star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents s)]
  set a : A := α.actVal (star s) b (α.mem_star_star hb)
  have ha_sstar : a ∈ α.carrier (star s) := α.actVal_mem (star s) b (α.mem_star_star hb)
  have ha_ss : a ∈ α.carrier (star s * s) := α.le_star_mul s ha_sstar
  have ha_tstar : a ∈ α.carrier (star t) := by
    have hmem_inf : a ∈ ((α.carrier (star s * s) ⊓
        α.carrier ((star s * s) * star t) : NonUnitalSubring A) : Set A) :=
      ⟨ha_ss, hstar_eq ▸ ha_sstar⟩
    rw [← α.image_inf_eq (star s * s) (star t)] at hmem_inf
    obtain ⟨x, hx_t, hx_eq⟩ := hmem_inf
    have hid := α.actVal_idempotent (star_mul_self_mem_idempotents s) x.1 x.2
    have hxa : x.1 = a := hid.symm.trans hx_eq
    exact hxa ▸ hx_t
  have hmem_t : α.actVal t a ha_tstar ∈
      ((α.carrier t ⊓ α.carrier (t * (star s * s)) : NonUnitalSubring A) : Set A) := by
    rw [← α.image_inf_eq t (star s * s)]
    exact ⟨⟨a, ha_tstar⟩, ha_ss, rfl⟩
  have hact_eq : α.actVal t a ha_tstar = b := by
    have ha_ss_star : a ∈ α.carrier (star (star s * s)) := by
      rw [star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents s)]
      exact ha_ss
    have hid : α.actVal (star s * s) a ha_ss_star = a :=
      α.actVal_idempotent (star_mul_self_mem_idempotents s) a ha_ss_star
    have hact_t : α.actVal (star s * s) a ha_ss_star ∈ α.carrier (star t) := by
      rw [hid]; exact ha_tstar
    have ha_ts : a ∈ α.carrier (star (t * (star s * s))) := hst_eq ▸ ha_sstar
    have hcomp := α.act_comp ha_ss_star hact_t ha_ts
    calc α.actVal t a ha_tstar
        = α.actVal t (α.actVal (star s * s) a ha_ss_star) hact_t :=
            (α.actVal_congr hid hact_t ha_tstar).symm
      _ = α.actVal (t * (star s * s)) a ha_ts := hcomp
      _ = α.actVal s a ha_sstar := α.actVal_heq hst_eq.symm ha_ts ha_sstar
      _ = b := α.actVal_actVal_star s b hb
  exact hact_eq ▸ hmem_t.1

lemma naturalLE_star {s t : S} (hst : NaturalLE s t) : NaturalLE (star s) (star t) := by
  let _ : PartialOrder S := naturalPartialOrder S
  have h1 := @IsOrderedGroupoid.inv_mono S (ofInverseSemigroup S) (naturalPartialOrder S)
    (ofInverseSemigroup_isInductiveGroupoid S).toIsOrderedGroupoid s t hst
  rwa [ofInverseSemigroup_inv, ofInverseSemigroup_inv] at h1

/-- Order compatibility $s \preceq t \implies \alpha_s = \alpha_t|_{A_{s^*}}$. -/
theorem actVal_eq_of_naturalLE {s t : S} (hst : NaturalLE s t) (a : A)
    (has : a ∈ α.carrier (star s))
    (hat : a ∈ α.carrier (star t) := α.carrier_mono (naturalLE_star hst) has) :
    α.actVal s a has = α.actVal t a hat := by
  have hst_eq : t * (star s * s) = s := ((naturalLE_iff.mp hst).trans (_root_.mul_assoc t _ _)).symm
  have ha_ss : a ∈ α.carrier (star (star s * s)) := by
    rw [star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents s)]
    exact α.le_star_mul s has
  have hid : α.actVal (star s * s) a ha_ss = a :=
    α.actVal_idempotent (star_mul_self_mem_idempotents s) a ha_ss
  have hact_t : α.actVal (star s * s) a ha_ss ∈ α.carrier (star t) := by
    rw [hid]; exact hat
  have ha_ts : a ∈ α.carrier (star (t * (star s * s))) := hst_eq.symm ▸ has
  have hcomp := α.act_comp ha_ss hact_t ha_ts
  calc α.actVal s a has
      = α.actVal (t * (star s * s)) a ha_ts := α.actVal_heq hst_eq.symm has ha_ts
    _ = α.actVal t (α.actVal (star s * s) a ha_ss) hact_t := hcomp.symm
    _ = α.actVal t a hat := α.actVal_congr hid hact_t hat

/-- Unrestricted `(P3')`: $\alpha_s(\alpha_t(a)) = \alpha_{st}(a)$ whenever
$a \in A_{t^*} \cap A_{(st)^*}$. -/
theorem actVal_comp_of_mem_inf {s t : S} {a : A} (hat : a ∈ α.carrier (star t))
    (hast : a ∈ α.carrier (star (s * t))) :
    ∃ (hact : α.actVal t a hat ∈ α.carrier (star s)),
      α.actVal s (α.actVal t a hat) hact = α.actVal (s * t) a hast := by
  have ha_mem : a ∈ ((α.carrier (star t) ⊓ α.carrier (star t * star s) : NonUnitalSubring A) :
      Set A) := ⟨hat, by rwa [← star_mul]⟩
  rw [← α.image_inf_eq (star t) (star s)] at ha_mem
  obtain ⟨y, hy_s, hy_eq⟩ := ha_mem
  let y0 : A := y.1
  have hy_t : y0 ∈ α.carrier t := by
    have h2 : y0 ∈ α.carrier (star (star t)) := y.2
    rwa [star_star] at h2
  have hy_val : α.actVal t a hat = y0 := by
    have h3 : α.actVal t (α.actVal (star t) y0 (α.mem_star_star hy_t))
        (α.actVal_mem (star t) y0 (α.mem_star_star hy_t)) = y0 :=
      α.actVal_actVal_star t y0 hy_t
    calc α.actVal t a hat
        = α.actVal t (α.actVal (star t) y0 y.2) (α.actVal_mem (star t) y0 y.2) :=
            α.actVal_congr hy_eq.symm hat (α.actVal_mem (star t) y0 y.2)
      _ = α.actVal t (α.actVal (star t) y0 (α.mem_star_star hy_t))
            (α.actVal_mem (star t) y0 (α.mem_star_star hy_t)) :=
            α.actVal_congr rfl _ _
      _ = y0 := h3
  have hact : α.actVal t a hat ∈ α.carrier (star s) := hy_val.symm ▸ hy_s
  exact ⟨hact, α.act_comp hat hact hast⟩

/-- Whenever `α.carrier s` has local units, it is automatically a two-sided ideal of `A`
(since $A_s \triangleleft A_{s s^*} \triangleleft A$). -/
lemma carrier_ideal_of_hasLocalUnits {s : S}
    (hloc : PartialGroupoidAction.HasLocalUnits (α.carrier s)) {x a : A}
    (ha : a ∈ α.carrier s) : x * a ∈ α.carrier s ∧ a * x ∈ α.carrier s := by
  obtain ⟨E, hE_ci, hE_fix⟩ := hloc
  obtain ⟨u, huE, hua⟩ := hE_fix ⟨a, ha⟩
  have hua_left : u.1 * a = a := congrArg Subtype.val hua
  have hua_right : a * u.1 = a :=
    congrArg Subtype.val (((hE_ci u huE).2 ⟨a, ha⟩).symm.trans hua)
  have hu_ss : u.1 ∈ α.carrier (s * star s) := α.le_mul_star s u.2
  have hxu : x * u.1 ∈ α.carrier (s * star s) := (α.mul_star_ideal s hu_ss).1
  have hux : u.1 * x ∈ α.carrier (s * star s) := (α.mul_star_ideal s hu_ss).2
  refine ⟨?_, ?_⟩
  · have hm : (x * u.1) * a ∈ α.carrier s := (α.ideal_mul_star s hxu ha).1
    rwa [_root_.mul_assoc, hua_left] at hm
  · have hm : a * (u.1 * x) ∈ α.carrier s := (α.ideal_mul_star s hux ha).2
    rwa [← _root_.mul_assoc, hua_right] at hm

end Basic

/-! ### 2. Preunital, Unital, Global Actions, Equivalence, and Globalization -/

section Definitions

variable {S : Type u} [InverseSemigroup S] {A : Type v} [NonUnitalRing A]

/-- $\alpha$ is *preunital* if each $A_e$ ($e \in E(S)$) is a unital ring. -/
@[expose] def IsPreunital (α : PartialInverseSemigroupAction S A) : Prop :=
  ∀ e : S, e ∈ idempotents S → ∃ u : A, PartialGroupoidAction.IsRingUnit (α.carrier e) u

/-- $\alpha$ is *unital* if each $A_s$ ($s \in S$) is a unital ring. -/
@[expose] def IsUnital (α : PartialInverseSemigroupAction S A) : Prop :=
  ∀ s : S, ∃ u : A, PartialGroupoidAction.IsRingUnit (α.carrier s) u

lemma IsUnital.toIsPreunital {α : PartialInverseSemigroupAction S A} (h : α.IsUnital) :
    α.IsPreunital :=
  fun e _ ↦ h e

/-- Canonical unit $1_s \in A_s$ of a unital partial inverse semigroup action. -/
noncomputable def unit (α : PartialInverseSemigroupAction S A) (h : α.IsUnital) (s : S) : A :=
  Classical.choose (h s)

lemma unit_spec (α : PartialInverseSemigroupAction S A) (h : α.IsUnital) (s : S) :
    PartialGroupoidAction.IsRingUnit (α.carrier s) (α.unit h s) :=
  Classical.choose_spec (h s)

lemma unit_mem (α : PartialInverseSemigroupAction S A) (h : α.IsUnital) (s : S) :
    α.unit h s ∈ α.carrier s :=
  (α.unit_spec h s).1

lemma unit_mul_of_mem (α : PartialInverseSemigroupAction S A) (h : α.IsUnital) {s : S} {a : A}
    (ha : a ∈ α.carrier s) : α.unit h s * a = a :=
  ((α.unit_spec h s).2 a ha).1

lemma mul_unit_of_mem (α : PartialInverseSemigroupAction S A) (h : α.IsUnital) {s : S} {a : A}
    (ha : a ∈ α.carrier s) : a * α.unit h s = a :=
  ((α.unit_spec h s).2 a ha).2

lemma hasLocalUnits_of_isUnital (α : PartialInverseSemigroupAction S A) (h : α.IsUnital)
    (s : S) : PartialGroupoidAction.HasLocalUnits (α.carrier s) := by
  let u : α.carrier s := ⟨α.unit h s, α.unit_mem h s⟩
  refine ⟨{u}, fun x hx ↦ ?_, fun x ↦ ⟨u, rfl, Subtype.ext (α.unit_mul_of_mem h x.2)⟩⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨Subtype.ext (α.unit_mul_of_mem h u.2), fun w ↦
    Subtype.ext ((α.unit_mul_of_mem h w.2).trans (α.mul_unit_of_mem h w.2).symm)⟩

/-- $\alpha$ is *global* if $A_s = A_{s s^*}$ for every $s \in S$. -/
@[expose] def IsGlobal (α : PartialInverseSemigroupAction S A) : Prop :=
  ∀ s : S, α.carrier s = α.carrier (s * star s)

lemma isGlobal_def (α : PartialInverseSemigroupAction S A) :
    α.IsGlobal = ∀ s : S, α.carrier s = α.carrier (s * star s) := rfl

end Definitions

/-- Equivalence $\alpha \simeq \gamma$ of two partial actions of an inverse semigroup $S$ on rings
`A` and `C`. -/
@[expose] def ISActionEquiv {S : Type u} [InverseSemigroup S]
    {A : Type v} [NonUnitalRing A] {C : Type w} [NonUnitalRing C]
    (α : PartialInverseSemigroupAction S A) (γ : PartialInverseSemigroupAction S C) : Prop :=
  ∃ φ : ∀ e : S, e ∈ idempotents S → α.carrier e ≃+* γ.carrier e,
    (∀ (s : S) (c : C), c ∈ γ.carrier s ↔
      ∃ (a : A) (ha : a ∈ α.carrier s),
        (φ (s * star s) (mul_star_self_mem_idempotents s) ⟨a, α.le_mul_star s ha⟩ : C) = c) ∧
    (∀ (s : S) (a : A) (ha : a ∈ α.carrier (star s))
      (hφa : (φ (star s * s) (star_mul_self_mem_idempotents s) ⟨a, α.le_star_mul s ha⟩ : C) ∈
        γ.carrier (star s)),
      (φ (s * star s) (mul_star_self_mem_idempotents s)
        ⟨α.actVal s a ha, α.le_mul_star s (α.actVal_mem s a ha)⟩ : C) =
        γ.actVal s (φ (star s * s) (star_mul_self_mem_idempotents s)
          ⟨a, α.le_star_mul s ha⟩ : C) hφa)

lemma isActionEquiv_iff {S : Type u} [InverseSemigroup S]
    {A : Type v} [NonUnitalRing A] {C : Type w} [NonUnitalRing C]
    (α : PartialInverseSemigroupAction S A) (γ : PartialInverseSemigroupAction S C) :
    ISActionEquiv α γ ↔
      ∃ φ : ∀ e : S, e ∈ idempotents S → α.carrier e ≃+* γ.carrier e,
        (∀ (s : S) (c : C), c ∈ γ.carrier s ↔
          ∃ (a : A) (ha : a ∈ α.carrier s),
            (φ (s * star s) (mul_star_self_mem_idempotents s) ⟨a, α.le_mul_star s ha⟩ : C) = c) ∧
        (∀ (s : S) (a : A) (ha : a ∈ α.carrier (star s))
          (hφa : (φ (star s * s) (star_mul_self_mem_idempotents s) ⟨a, α.le_star_mul s ha⟩ : C) ∈
            γ.carrier (star s)),
          (φ (s * star s) (mul_star_self_mem_idempotents s)
            ⟨α.actVal s a ha, α.le_mul_star s (α.actVal_mem s a ha)⟩ : C) =
            γ.actVal s (φ (star s * s) (star_mul_self_mem_idempotents s)
              ⟨a, α.le_star_mul s ha⟩ : C) hφa) :=
  Iff.rfl

/-- A global action $\beta = (B_s, \beta_s)_{s \in S}$ of an inverse semigroup $S$ on a ring $B$
is a *globalization* of $\alpha$ if for every $e \in E(S)$ there exists a ring monomorphism
$\varphi_e : A_e \to B_e$ satisfying conditions (i)–(iv), with additive generation
$B_s = \sum_{t t^* = s s^*} \beta_t(\varphi_{t^* t}(A_{t^* t}))$. -/
@[expose] def IsISGlobalization (S : Type u) [InverseSemigroup S]
    {A : Type v} [NonUnitalRing A] (α : PartialInverseSemigroupAction S A)
    (B : Type w) [NonUnitalRing B] (β : PartialInverseSemigroupAction S B) : Prop :=
  ∃ (hglob : β.IsGlobal)
    (φ : ∀ e : idempotents S, α.carrier e.1 →ₙ+* β.carrier e.1),
    (∀ e : idempotents S, Function.Injective (φ e)) ∧
    (∀ (e : idempotents S) (b : β.carrier e.1) (a : α.carrier e.1),
      (b * φ e a ∈ Set.range (φ e)) ∧ (φ e a * b ∈ Set.range (φ e))) ∧
    (∀ s : S,
      Set.image (φ ⟨s * star s, mul_star_self_mem_idempotents s⟩)
        {a : α.carrier (s * star s) | a.1 ∈ α.carrier s} =
        Set.range (φ ⟨s * star s, mul_star_self_mem_idempotents s⟩) ∩
          {b : β.carrier (s * star s) | ∃ d : α.carrier (star s * s),
            β.actVal s (φ ⟨star s * s, star_mul_self_mem_idempotents s⟩ d).1
              (by rw [hglob (star s), star_star]
                  exact (φ ⟨star s * s, star_mul_self_mem_idempotents s⟩ d).2) = b.1}) ∧
    (∀ (s : S) (a : A) (ha : a ∈ α.carrier (star s)),
      β.actVal s (φ ⟨star s * s, star_mul_self_mem_idempotents s⟩ ⟨a, α.le_star_mul s ha⟩).1
        (by rw [hglob (star s), star_star]
            exact (φ ⟨star s * s, star_mul_self_mem_idempotents s⟩ ⟨a, α.le_star_mul s ha⟩).2) =
        (φ ⟨s * star s, mul_star_self_mem_idempotents s⟩
          ⟨α.actVal s a ha, α.le_mul_star s (α.actVal_mem s a ha)⟩).1) ∧
    (∀ s : S,
      (β.carrier s).toAddSubgroup = AddSubgroup.closure
        {b : B | ∃ (t : S) (_ : t * star t = s * star s) (d : α.carrier (star t * t)),
          b = β.actVal t (φ ⟨star t * t, star_mul_self_mem_idempotents t⟩ d).1
            (by rw [hglob (star t), star_star]
                exact (φ ⟨star t * t, star_mul_self_mem_idempotents t⟩ d).2)})

lemma isISGlobalization_iff (S : Type u) [InverseSemigroup S]
    {A : Type v} [NonUnitalRing A] (α : PartialInverseSemigroupAction S A)
    (B : Type w) [NonUnitalRing B] (β : PartialInverseSemigroupAction S B) :
    IsISGlobalization S α B β ↔
      ∃ (hglob : β.IsGlobal)
        (φ : ∀ e : idempotents S, α.carrier e.1 →ₙ+* β.carrier e.1),
        (∀ e : idempotents S, Function.Injective (φ e)) ∧
        (∀ (e : idempotents S) (b : β.carrier e.1) (a : α.carrier e.1),
          (b * φ e a ∈ Set.range (φ e)) ∧ (φ e a * b ∈ Set.range (φ e))) ∧
        (∀ s : S,
          Set.image (φ ⟨s * star s, mul_star_self_mem_idempotents s⟩)
            {a : α.carrier (s * star s) | a.1 ∈ α.carrier s} =
            Set.range (φ ⟨s * star s, mul_star_self_mem_idempotents s⟩) ∩
              {b : β.carrier (s * star s) | ∃ d : α.carrier (star s * s),
                β.actVal s (φ ⟨star s * s, star_mul_self_mem_idempotents s⟩ d).1
                  (by rw [hglob (star s), star_star]
                      exact (φ ⟨star s * s, star_mul_self_mem_idempotents s⟩ d).2) = b.1}) ∧
        (∀ (s : S) (a : A) (ha : a ∈ α.carrier (star s)),
          β.actVal s (φ ⟨star s * s, star_mul_self_mem_idempotents s⟩ ⟨a, α.le_star_mul s ha⟩).1
            (by rw [hglob (star s), star_star]
                exact (φ ⟨star s * s, star_mul_self_mem_idempotents s⟩ ⟨a, α.le_star_mul s ha⟩).2) =
            (φ ⟨s * star s, mul_star_self_mem_idempotents s⟩
              ⟨α.actVal s a ha, α.le_mul_star s (α.actVal_mem s a ha)⟩).1) ∧
        (∀ s : S,
          (β.carrier s).toAddSubgroup = AddSubgroup.closure
            {b : B | ∃ (t : S) (_ : t * star t = s * star s) (d : α.carrier (star t * t)),
              b = β.actVal t (φ ⟨star t * t, star_mul_self_mem_idempotents t⟩ d).1
                (by rw [hglob (star t), star_star]
                    exact (φ ⟨star t * t, star_mul_self_mem_idempotents t⟩ d).2)}) :=
  Iff.rfl

/-! ### 3. Induced Premorphism $\gamma_\alpha : S \to \mathcal{I}(A)$ -/

section InducedPremorphism

variable {S : Type u} [InverseSemigroup S] {A : Type v} [NonUnitalRing A]

/-- Partial bijection $\alpha_s : A_{s^*} \to A_s$ in $\mathcal{I}(A)$. -/
noncomputable def inducedPartialPerm (α : PartialInverseSemigroupAction S A) (s : S) :
    PartialPerm A := by
  classical
  exact
    { toPEquiv :=
        { toFun := fun a ↦ if ha : a ∈ α.carrier (star s) then some (α.actVal s a ha) else none
          invFun := fun b ↦
            if hb : b ∈ α.carrier s then some (α.actVal (star s) b (α.mem_star_star hb)) else none
          inv := fun a b ↦ by
            split_ifs with hb ha1 ha2
            · simp only [Option.some.injEq]
              refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · exact (α.actVal_congr h.symm _ _).trans (α.actVal_actVal_star s b hb)
              · exact (α.actVal_congr h.symm _ _).trans (α.actVal_star_actVal s a ha1)
            · simp only [Option.some.injEq, iff_false]
              intro h; exact ha1 (h ▸ α.actVal_mem (star s) b (α.mem_star_star hb))
            · simp only [Option.some.injEq, false_iff]
              intro h; exact hb (h ▸ α.actVal_mem s a ha2)
            · simp only } }

lemma mem_inducedPartialPerm_iff (α : PartialInverseSemigroupAction S A) (s : S) (a b : A) :
    b ∈ (inducedPartialPerm α s).toPEquiv a ↔
      ∃ ha : a ∈ α.carrier (star s), α.actVal s a ha = b := by
  classical
  change (if ha : a ∈ α.carrier (star s) then some (α.actVal s a ha) else none) = some b ↔ _
  split_ifs with ha
  · simp [ha]
  · simp [ha]

/-- The map $\gamma_\alpha : S \to \mathcal{I}(A)$ sending $s \mapsto \alpha_s$ (with left-to-right
functional composition in `(PartialPerm A)ᵐᵒᵖ`). -/
noncomputable def inducedPremorphism (α : PartialInverseSemigroupAction S A) :
    S → (PartialPerm A)ᵐᵒᵖ :=
  fun s ↦ MulOpposite.op (inducedPartialPerm α s)

/-- The map $\gamma_\alpha : S \to \mathcal{I}(A)$ induced by a partial action $\alpha$ of an
inverse semigroup $S$ on a ring $A$ is an inverse semigroup premorphism. -/
theorem isInverseSemigroupPremorphism_inducedPremorphism
    (α : PartialInverseSemigroupAction S A) :
    IsInverseSemigroupPremorphism (inducedPremorphism α) := by
  rw [isInverseSemigroupPremorphism_iff]
  refine ⟨fun s ↦ ?_, fun s t ↦ ?_, fun s t hst ↦ ?_⟩
  · apply MulOpposite.unop_injective
    rw [MulOpposite.unop_star]
    refine PartialPerm.ext (PEquiv.ext fun a ↦ Option.ext fun b ↦ ?_)
    simp only [inducedPremorphism, MulOpposite.unop_op, PartialPerm.toPEquiv_star]
    rw [← Option.mem_def, ← Option.mem_def, PEquiv.mem_iff_mem,
      mem_inducedPartialPerm_iff, mem_inducedPartialPerm_iff]
    refine ⟨fun ⟨ha, h⟩ ↦ ⟨h ▸ α.actVal_mem (star s) a ha, ?_⟩,
      fun ⟨hb, h⟩ ↦ ⟨h ▸ α.mem_star_star (α.actVal_mem s b hb), ?_⟩⟩
    · have ha' : a ∈ α.carrier s := by rwa [star_star] at ha
      exact (α.actVal_congr h.symm _ _).trans (α.actVal_actVal_star s a ha')
    · exact (α.actVal_congr h.symm _ _).trans (α.actVal_star_actVal s b hb)
  · rw [PartialPerm.naturalLE_mulOpposite_iff_le]
    refine MulOpposite.unop_le_unop.mp (PartialPerm.le_iff_mem.mpr fun a c hac ↦ ?_)
    rw [PartialPerm.mem_unop_mul_iff] at hac
    obtain ⟨b, hb_t, hc_s⟩ := hac
    rw [inducedPremorphism, MulOpposite.unop_op, mem_inducedPartialPerm_iff] at hb_t hc_s ⊢
    obtain ⟨hat, rfl⟩ := hb_t
    obtain ⟨hbs, rfl⟩ := hc_s
    have ha_star_st : a ∈ α.carrier (star (s * t)) := by
      have h1 : α.actVal (star t) (α.actVal t a hat)
          (α.mem_star_star (α.actVal_mem t a hat)) ∈
          Set.image (fun x : α.carrier (star (star t)) ↦ (α.act (star t) x : A))
            {x : α.carrier (star (star t)) | x.1 ∈ α.carrier (star s)} :=
        ⟨⟨α.actVal t a hat, α.mem_star_star (α.actVal_mem t a hat)⟩, hbs, rfl⟩
      rw [α.image_inf_eq (star t) (star s), α.actVal_star_actVal t a hat] at h1
      rw [star_mul]
      exact h1.2
    exact ⟨ha_star_st, (α.act_comp hat hbs ha_star_st).symm⟩
  · rw [PartialPerm.naturalLE_mulOpposite_iff_le]
    refine MulOpposite.unop_le_unop.mp (PartialPerm.le_iff_mem.mpr fun a b hab ↦ ?_)
    rw [inducedPremorphism, MulOpposite.unop_op, mem_inducedPartialPerm_iff] at hab ⊢
    obtain ⟨has, rfl⟩ := hab
    have hat : a ∈ α.carrier (star t) := α.carrier_mono (naturalLE_star hst) has
    exact ⟨hat, (α.actVal_eq_of_naturalLE hst a has hat).symm⟩

end InducedPremorphism

end PartialInverseSemigroupAction

end Papers.arxiv_2402_16758
