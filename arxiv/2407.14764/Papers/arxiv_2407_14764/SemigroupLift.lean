module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Gouveia, Amy Wiebe, "A Yannakakis-type
   theorem for lifts of affine semigroups", arXiv:2407.14764, https://arxiv.org/abs/2407.14764,
   DOI: https://doi.org/10.1137/24m1683470. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2407_14764.SemigroupDuality

/-!
# Lifts of Affine Semigroups, Linear Slice Representation, and Integer Linear Programming

Theory of lifts of positive affine semigroups in `EuclideanSpace ℝ (Fin n)` under standard Lean
axioms: adjoint pullbacks (`liftAdjoint`), lifts (`IsSemigroupLift`), lift size (`liftSize`),
minimal lift size (`minLiftSize`), lift injectivity (`IsSemigroupLift.injective`), the planar
inclusion lift (`ex42Semigroup`, `ex42LiftSemigroup`), the spatial dimension-increasing lift
(`ex43Semigroup`, `ex43LiftSemigroup`, `ex43LiftHom`), the linear slice theorem (`liftSpan`,
`IsSemigroupLift.equivInfLiftSpan`, `IsSemigroupLift.realCone_inf_liftSpan`) and ray-slice
non-converse (`not_isSemigroupLift_nonConverseInclusionHom`), and equivalence of dual-semigroup
integer linear programs under lifts (`ilpMatrixObjectiveSet`, `ilpObjectiveSet`,
`ilpObjectiveSet_lift_eq`, `isLeast_ilpObjectiveSet_lift_iff`,
`sInf_ereal_ilpObjectiveSet_lift_eq`).

## Main declarations

- `Papers.«arxiv-2407.14764».liftAdjoint`, `Papers.«arxiv-2407.14764».IsSemigroupLift`,
  `Papers.«arxiv-2407.14764».liftSize`, `Papers.«arxiv-2407.14764».minLiftSize`,
  `Papers.«arxiv-2407.14764».IsSemigroupLift.injective`
- `Papers.«arxiv-2407.14764».ex42Semigroup`, `Papers.«arxiv-2407.14764».ex42LiftSemigroup`,
  `Papers.«arxiv-2407.14764».ex43Semigroup`, `Papers.«arxiv-2407.14764».ex43LiftSemigroup`,
  `Papers.«arxiv-2407.14764».ex43LiftHom`,
  `Papers.«arxiv-2407.14764».isSemigroupLift_ex43LiftHom`,
  `Papers.«arxiv-2407.14764».card_minGenSet_eq_five_of_isSemigroupLift_ex43Semigroup`
- `Papers.«arxiv-2407.14764».liftSpan`,
  `Papers.«arxiv-2407.14764».IsSemigroupLift.equivInfLiftSpan`,
  `Papers.«arxiv-2407.14764».IsSemigroupLift.realCone_inf_liftSpan`,
  `Papers.«arxiv-2407.14764».linear_slice_converse_counterexample`
- `Papers.«arxiv-2407.14764».ilpMatrixObjectiveSet`, `Papers.«arxiv-2407.14764».ilpObjectiveSet`,
  `Papers.«arxiv-2407.14764».ilpObjectiveSet_lift_eq`,
  `Papers.«arxiv-2407.14764».isLeast_ilpObjectiveSet_lift_iff`,
  `Papers.«arxiv-2407.14764».sInf_ereal_ilpObjectiveSet_lift_eq`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`):
- Section 4 (`\label{sec:lift}`), Definition 4.1 (`\label{def:lift}`, lines 331–337):
  `liftAdjoint`, `IsSemigroupLift`, `liftSize`, `minLiftSize`, `IsSemigroupLift.injective`.
- Example 4.2 (lines 339–341) & Example 4.3 (`\label{ex:lift}`, lines 345–369): `ex42Semigroup`,
  `ex42LiftSemigroup`, `isSemigroupLift_ex42InclusionHom`, `ex43Semigroup`, `ex43LiftSemigroup`,
  `ex43LiftHom`, `isSemigroupLift_ex43LiftHom`, `liftSpan_ex43LiftHom`,
  `card_minGenSet_eq_five_of_isSemigroupLift_ex43Semigroup`.
- Theorem 4.4 and non-converse (lines 374–393): `liftSpan`, `IsSemigroupLift.equivInfLiftSpan`,
  `IsSemigroupLift.realCone_inf_liftSpan`, `linear_slice_converse_counterexample`.
- Subsection 4.1 (`\label{EQ:int_prog}`, `\label{EQ:int_prog_2}`, `\label{EQ:int_prog_lift}`,
  Proposition 4.8, lines 445–486): `ilpMatrixObjectiveSet`, `ilpObjectiveSet`,
  `ilpMatrixObjectiveSet_eq_ilpObjectiveSet`, `ilpObjectiveSet_lift_eq`,
  `isLeast_ilpObjectiveSet_lift_iff`, `sInf_ereal_ilpObjectiveSet_lift_eq`.
-/

public section

namespace Papers.arxiv_2407_14764

open Function Matrix
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ

/-! ### 1. Adjoint Pullbacks, Semigroup Lifts, Lift Size, and Injectivity -/

section SemigroupLifts
variable {n m p : ℕ}

private lemma inner_eq_zero_of_mem_span {S : Set (E (Fin n))} {u z : E (Fin n)}
    (hS : ∀ x ∈ S, ⟪u, x⟫_ℝ = 0) (hz : z ∈ Submodule.span ℝ S) : ⟪u, z⟫_ℝ = 0 :=
  Submodule.span_induction hS (inner_zero_right u)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun r _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hz

/-- Two elements of `dualSemigroup Γ` are equal iff they agree on every element of `Γ`. -/
theorem dualSemigroup_ext_iff {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsAffineSemigroup Γ)
    {y₁ y₂ : dualSemigroup Γ} : y₁ = y₂ ↔ ∀ x : Γ,
      ⟪(x : E (Fin n)), (y₁ : E (Fin n))⟫_ℝ = ⟪(x : E (Fin n)), (y₂ : E (Fin n))⟫_ℝ := by
  refine ⟨fun h _ ↦ by rw [h], fun h ↦ (dualSemigroupEquivHom hΓ).injective ?_⟩
  ext x; rw [dualSemigroupEquivHom_apply, dualSemigroupEquivHom_apply, h x]

/-- Adjoint pullback homomorphism `ι* : Γ'* →+ Γ*` induced by `ι : Γ →+ Γ'`. -/
noncomputable def liftAdjoint {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))}
    (hΓ : IsAffineSemigroup Γ) (hΓ' : IsAffineSemigroup Γ') (ι : Γ →+ Γ') :
    dualSemigroup Γ' →+ dualSemigroup Γ where
  toFun y := (dualSemigroupEquivHom hΓ).symm ((dualSemigroupEquivHom hΓ' y).comp ι)
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, AddMonoidHom.add_comp, map_add]
lemma liftAdjoint_def {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))}
    (hΓ : IsAffineSemigroup Γ) (hΓ' : IsAffineSemigroup Γ') (ι : Γ →+ Γ')
    (y : dualSemigroup Γ') : liftAdjoint hΓ hΓ' ι y =
      (dualSemigroupEquivHom hΓ).symm ((dualSemigroupEquivHom hΓ' y).comp ι) := by rfl

/-- Under `dualSemigroupEquivHom`, `liftAdjoint` corresponds to precomposition with `ι`. -/
@[simp] theorem dualSemigroupEquivHom_liftAdjoint {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} (hΓ : IsAffineSemigroup Γ) (hΓ' : IsAffineSemigroup Γ')
    (ι : Γ →+ Γ') (y : dualSemigroup Γ') :
    dualSemigroupEquivHom hΓ (liftAdjoint hΓ hΓ' ι y) = (dualSemigroupEquivHom hΓ' y).comp ι := by
  rw [liftAdjoint_def, AddEquiv.apply_symm_apply]

/-- Adjointness identity `⟨x, ι*(y)⟩ = ⟨ι(x), y⟩` for `x ∈ Γ` and `y ∈ dualSemigroup Γ'`. -/
@[simp, grind =] theorem inner_liftAdjoint {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} (hΓ : IsAffineSemigroup Γ) (hΓ' : IsAffineSemigroup Γ')
    (ι : Γ →+ Γ') (y : dualSemigroup Γ') (x : Γ) :
    ⟪(x : E (Fin n)), (liftAdjoint hΓ hΓ' ι y : E (Fin n))⟫_ℝ =
      ⟪(ι x : E (Fin m)), (y : E (Fin m))⟫_ℝ := by
  rw [liftAdjoint_def, inner_dualSemigroupEquivHom_symm, AddMonoidHom.comp_apply,
    coe_dualSemigroupEquivHom_apply]

/-- `liftAdjoint hΓ hΓ' ι y = z` iff `⟨x, z⟩ = ⟨ι(x), y⟩` for all `x ∈ Γ`. -/
theorem liftAdjoint_eq_iff {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))}
    (hΓ : IsAffineSemigroup Γ) (hΓ' : IsAffineSemigroup Γ') (ι : Γ →+ Γ')
    (y : dualSemigroup Γ') (z : dualSemigroup Γ) : liftAdjoint hΓ hΓ' ι y = z ↔
      ∀ x : Γ, ⟪(x : E (Fin n)), (z : E (Fin n))⟫_ℝ = ⟪(ι x : E (Fin m)), (y : E (Fin m))⟫_ℝ :=
  (dualSemigroup_ext_iff hΓ).trans ⟨fun h x ↦ (h x).symm.trans (inner_liftAdjoint hΓ hΓ' ι y x),
    fun h x ↦ (inner_liftAdjoint hΓ hΓ' ι y x).trans (h x).symm⟩

/-- `ι : Γ →+ Γ'` makes `Γ'` a *lift* of `Γ` if both `Γ` and `Γ'` are positive affine semigroups
and every `ℕ`-valued homomorphism on `Γ` extends along `ι` to `Γ'`. -/
def IsSemigroupLift (Γ : AddSubmonoid (E (Fin n))) (Γ' : AddSubmonoid (E (Fin m)))
    (ι : Γ →+ Γ') : Prop :=
  IsPositiveAffineSemigroup Γ ∧ IsPositiveAffineSemigroup Γ' ∧
    Surjective (fun φ : Γ' →+ ℕ ↦ φ.comp ι)
lemma isSemigroupLift_def (Γ : AddSubmonoid (E (Fin n))) (Γ' : AddSubmonoid (E (Fin m)))
    (ι : Γ →+ Γ') : IsSemigroupLift Γ Γ' ι = (IsPositiveAffineSemigroup Γ ∧
      IsPositiveAffineSemigroup Γ' ∧ Surjective (fun φ : Γ' →+ ℕ ↦ φ.comp ι)) := by rfl
@[grind =] lemma isSemigroupLift_iff {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'} : IsSemigroupLift Γ Γ' ι ↔
      IsPositiveAffineSemigroup Γ ∧ IsPositiveAffineSemigroup Γ' ∧
        Surjective (fun φ : Γ' →+ ℕ ↦ φ.comp ι) := by rfl

/-- For positive affine semigroups `Γ` and `Γ'`, `IsSemigroupLift Γ Γ' ι` holds iff `liftAdjoint`
from `dualSemigroup Γ'` to `dualSemigroup Γ` is surjective. -/
@[grind =] theorem isSemigroupLift_iff_surjective_liftAdjoint {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} (hΓ : IsPositiveAffineSemigroup Γ)
    (hΓ' : IsPositiveAffineSemigroup Γ') (ι : Γ →+ Γ') :
    IsSemigroupLift Γ Γ' ι ↔ Surjective (liftAdjoint hΓ.1 hΓ'.1 ι) := by
  rw [isSemigroupLift_iff, and_iff_right hΓ, and_iff_right hΓ']
  refine ⟨fun hsurj z ↦ ?_, fun hsurj φ ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := hsurj (dualSemigroupEquivHom hΓ.1 z)
    refine ⟨(dualSemigroupEquivHom hΓ'.1).symm φ, (dualSemigroupEquivHom hΓ.1).injective ?_⟩
    rw [dualSemigroupEquivHom_liftAdjoint, AddEquiv.apply_symm_apply]; exact hφ
  · obtain ⟨y, hy⟩ := hsurj ((dualSemigroupEquivHom hΓ.1).symm φ)
    exact ⟨dualSemigroupEquivHom hΓ'.1 y, by
      simpa [dualSemigroupEquivHom_liftAdjoint] using congrArg (dualSemigroupEquivHom hΓ.1) hy⟩

/-- Dual-vector characterization of lifts: every `b ∈ dualSemigroup Γ` is the pullback along `ι`
of some `b' ∈ dualSemigroup Γ'`. -/
theorem isSemigroupLift_iff_forall_dualSemigroup {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} (hΓ : IsPositiveAffineSemigroup Γ)
    (hΓ' : IsPositiveAffineSemigroup Γ') (ι : Γ →+ Γ') : IsSemigroupLift Γ Γ' ι ↔
      ∀ b ∈ dualSemigroup Γ, ∃ b' ∈ dualSemigroup Γ',
        ∀ (x : E (Fin n)) (hx : x ∈ Γ), ⟪x, b⟫_ℝ = ⟪(ι ⟨x, hx⟩ : E (Fin m)), b'⟫_ℝ := by
  rw [isSemigroupLift_iff_surjective_liftAdjoint hΓ hΓ']
  refine ⟨fun hsurj b hb ↦ ?_, fun hall z ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hsurj ⟨b, hb⟩
    exact ⟨y.1, y.2, fun x hx ↦ (liftAdjoint_eq_iff hΓ.1 hΓ'.1 ι y ⟨b, hb⟩).mp hy ⟨x, hx⟩⟩
  · obtain ⟨b', hb', hpair⟩ := hall z.1 z.2
    exact ⟨⟨b', hb'⟩, (liftAdjoint_eq_iff hΓ.1 hΓ'.1 ι ⟨b', hb'⟩ z).mpr fun x ↦ hpair x.1 x.2⟩

/-- To verify `IsSemigroupLift Γ Γ' ι`, it suffices to exhibit pullback preimages in
`dualSemigroup Γ'` for a generating set `B` of `dualSemigroup Γ`. -/
theorem isSemigroupLift_of_forall_mem_closure {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} (hΓ : IsPositiveAffineSemigroup Γ)
    (hΓ' : IsPositiveAffineSemigroup Γ') (ι : Γ →+ Γ') {B : Set (E (Fin n))}
    (hB : AddSubmonoid.closure B = dualSemigroup Γ)
    (hgen : ∀ b ∈ B, ∃ b' ∈ dualSemigroup Γ',
      ∀ x : Γ, ⟪(x : E (Fin n)), b⟫_ℝ = ⟪(ι x : E (Fin m)), b'⟫_ℝ) :
    IsSemigroupLift Γ Γ' ι := by
  rw [isSemigroupLift_iff_surjective_liftAdjoint hΓ hΓ']
  let R := AddSubmonoid.map ((dualSemigroup Γ).subtype.comp (liftAdjoint hΓ.1 hΓ'.1 ι)) ⊤
  have hle : AddSubmonoid.closure B ≤ R := AddSubmonoid.closure_le.mpr fun b hb ↦ by
    obtain ⟨b', hb', hpair⟩ := hgen b hb
    exact ⟨⟨b', hb'⟩, trivial, congrArg Subtype.val ((liftAdjoint_eq_iff hΓ.1 hΓ'.1 ι ⟨b', hb'⟩
      ⟨b, hB ▸ AddSubmonoid.subset_closure hb⟩).mpr hpair)⟩
  intro z; obtain ⟨y, -, hyz⟩ := hle (by rw [hB]; exact z.2); exact ⟨y, Subtype.ext hyz⟩

/-- Additive monoid isomorphisms between positive affine semigroups preserve minimal generating
set cardinality. -/
theorem card_minGenSet_eq_of_addEquiv {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} (hΓ : IsPositiveAffineSemigroup Γ)
    (hΓ' : IsPositiveAffineSemigroup Γ') (e : Γ ≃+ Γ') :
    (minGenSet Γ).card = (minGenSet Γ').card := by
  have hirr : ∀ {k : ℕ} {S : AddSubmonoid (E (Fin k))} (hS : IsPositiveAffineSemigroup S) (u : S),
      (u : E (Fin k)) ∈ minGenSet S ↔ u ≠ 0 ∧ ∀ v w : S, v + w = u → v = 0 ∨ w = 0 := fun hS u ↦ by
    rw [mem_minGenSet_iff hS, and_iff_right u.2]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun hu ↦ hne (congrArg Subtype.val hu), fun v w hvw ↦
        (h v.1 v.2 w.1 w.2 (congrArg Subtype.val hvw)).imp Subtype.ext Subtype.ext⟩,
      fun ⟨hne, h⟩ ↦ ⟨fun hu ↦ hne (Subtype.ext hu), fun y hy z hz hyz ↦
        (h ⟨y, hy⟩ ⟨z, hz⟩ (Subtype.ext hyz)).imp (congrArg Subtype.val) (congrArg Subtype.val)⟩⟩
  refine Finset.card_bij (fun x hx ↦ (e ⟨x, ((mem_minGenSet_iff hΓ).mp hx).1⟩ : E (Fin m)))
    (fun x hx ↦ ?_) (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective (Subtype.ext heq)))
    (fun y hy ↦ ?_)
  · have hx' := (hirr hΓ ⟨x, ((mem_minGenSet_iff hΓ).mp hx).1⟩).mp hx
    exact (hirr hΓ' _).mpr ⟨by simpa using hx'.1, fun v w hvw ↦ by
      simpa using hx'.2 (e.symm v) (e.symm w) (e.injective (by simp [map_add, hvw]))⟩
  · let u' : Γ' := ⟨y, ((mem_minGenSet_iff hΓ').mp hy).1⟩
    have hy' := (hirr hΓ' u').mp hy
    refine ⟨(e.symm u' : E (Fin n)), (hirr hΓ (e.symm u')).mpr ⟨by simpa using hy'.1,
      fun v w hvw ↦ ?_⟩, by simp [u']⟩
    simpa using hy'.2 (e v) (e w) (e.symm.injective (by simp [map_add, hvw]))

/-- The *size* of a lift `Γ'` is the cardinality of its unique minimal generating set. -/
noncomputable def liftSize (Γ' : AddSubmonoid (E (Fin m))) : ℕ := (minGenSet Γ').card
lemma liftSize_def (Γ' : AddSubmonoid (E (Fin m))) : liftSize Γ' = (minGenSet Γ').card := by rfl
@[simp, grind =] theorem liftSize_eq_card_minGenSet (Γ' : AddSubmonoid (E (Fin m))) :
    liftSize Γ' = (minGenSet Γ').card := by rfl

/-- The identity homomorphism is a lift of any positive affine semigroup `Γ`. -/
theorem IsPositiveAffineSemigroup.isSemigroupLift_id {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) : IsSemigroupLift Γ Γ (AddMonoidHom.id Γ) :=
  ⟨hΓ, hΓ, fun φ ↦ ⟨φ, AddMonoidHom.comp_id φ⟩⟩

/-- Every additive isomorphism between positive affine semigroups is a semigroup lift. -/
theorem IsSemigroupLift.of_addEquiv {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} (hΓ : IsPositiveAffineSemigroup Γ)
    (hΓ' : IsPositiveAffineSemigroup Γ') (e : Γ ≃+ Γ') : IsSemigroupLift Γ Γ' e.toAddMonoidHom :=
  ⟨hΓ, hΓ', fun φ ↦ ⟨φ.comp e.symm.toAddMonoidHom, by ext x; simp⟩⟩

/-- Composition of affine semigroup lifts is an affine semigroup lift. -/
theorem IsSemigroupLift.comp {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))}
    {Γ'' : AddSubmonoid (E (Fin p))} {ι : Γ →+ Γ'} {ι' : Γ' →+ Γ''}
    (h₁ : IsSemigroupLift Γ Γ' ι) (h₂ : IsSemigroupLift Γ' Γ'' ι') :
    IsSemigroupLift Γ Γ'' (ι'.comp ι) :=
  ⟨h₁.1, h₂.2.1, fun φ ↦ by
    obtain ⟨ψ, rfl⟩ := h₁.2.2 φ; obtain ⟨χ, rfl⟩ := h₂.2.2 ψ; exact ⟨χ, by rfl⟩⟩

/-- Minimal size `(minGenSet Γ').card` among all affine semigroup lifts `ι : Γ →+ Γ'`. -/
noncomputable def minLiftSize (Γ : AddSubmonoid (E (Fin n))) : ℕ :=
  sInf {k : ℕ | ∃ (m : ℕ) (Γ' : AddSubmonoid (E (Fin m))) (ι : Γ →+ Γ'),
    IsSemigroupLift Γ Γ' ι ∧ (minGenSet Γ').card = k}
lemma minLiftSize_def (Γ : AddSubmonoid (E (Fin n))) :
    minLiftSize Γ = sInf {k : ℕ | ∃ (m : ℕ) (Γ' : AddSubmonoid (E (Fin m))) (ι : Γ →+ Γ'),
      IsSemigroupLift Γ Γ' ι ∧ (minGenSet Γ').card = k} := by rfl

/-- Any lift `ι : Γ →+ Γ'` bounds `minLiftSize Γ` above by `(minGenSet Γ').card`. -/
theorem minLiftSize_le_of_isSemigroupLift {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'} (h : IsSemigroupLift Γ Γ' ι) :
    minLiftSize Γ ≤ (minGenSet Γ').card := Nat.sInf_le ⟨m, Γ', ι, h, rfl⟩

/-- Every positive affine semigroup admits a lift achieving `minLiftSize Γ`. -/
theorem exists_isSemigroupLift_minLiftSize {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) :
    ∃ (m : ℕ) (Γ' : AddSubmonoid (E (Fin m))) (ι : Γ →+ Γ'),
      IsSemigroupLift Γ Γ' ι ∧ (minGenSet Γ').card = minLiftSize Γ :=
  Nat.sInf_mem (s := {k : ℕ | ∃ (m : ℕ) (Γ' : AddSubmonoid (E (Fin m))) (ι : Γ →+ Γ'),
    IsSemigroupLift Γ Γ' ι ∧ (minGenSet Γ').card = k})
    ⟨(minGenSet Γ).card, n, Γ, AddMonoidHom.id Γ, hΓ.isSemigroupLift_id, rfl⟩

/-- The minimal lift size of a positive affine semigroup is at most `(minGenSet Γ).card`. -/
theorem minLiftSize_le_card_minGenSet {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) : minLiftSize Γ ≤ (minGenSet Γ).card :=
  minLiftSize_le_of_isSemigroupLift hΓ.isSemigroupLift_id

/-- Distinct elements of a positive affine semigroup are separated by some dual element. -/
theorem exists_dualSemigroup_ne_of_ne {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {x y : Γ} (hxy : x ≠ y) :
    ∃ b ∈ dualSemigroup Γ, ⟪(x : E (Fin n)), b⟫_ℝ ≠ ⟪(y : E (Fin n)), b⟫_ℝ := by
  by_contra! hall
  have horth : ∀ b ∈ (dualSemigroup Γ : Set (E (Fin n))), ⟪x.1 - y.1, b⟫_ℝ = 0 := fun b hb ↦ by
    rw [inner_sub_left, hall b hb, sub_self]
  have hmem : x.1 - y.1 ∈ Submodule.span ℝ (dualSemigroup Γ : Set (E (Fin n))) := by
    rw [← latticeSpan_diffLattice (dualSemigroup Γ), diffLattice_dualSemigroup hΓ,
      hΓ.1.2.latticeSpan_dualLattice]
    exact Submodule.subset_span (mem_diffLattice_iff.mpr ⟨x.1, x.2, y.1, y.2, rfl⟩)
  exact hxy (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp
    (inner_eq_zero_of_mem_span horth hmem))))

/-- Every affine semigroup lift homomorphism is injective. -/
theorem IsSemigroupLift.injective {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))}
    {ι : Γ →+ Γ'} (h : IsSemigroupLift Γ Γ' ι) : Injective ι := fun x y hι ↦ by
  by_contra hxy; obtain ⟨b, hb, hne⟩ := exists_dualSemigroup_ne_of_ne h.1 hxy
  obtain ⟨b', hb', hpair⟩ := (isSemigroupLift_iff_forall_dualSemigroup h.1 h.2.1 ι).mp h b hb
  exact hne (by rw [hpair x.1 x.2, hpair y.1 y.2, hι])

end SemigroupLifts

/-! ### 2. Planar Non-Normal Inclusion Lift and Spatial Dimension-Increasing Lift -/

section LiftExamples

private lemma intVec_ne {n : ℕ} {u v : Fin n → ℤ} (h : u ≠ v) :
    intVecToEuclidean u ≠ intVecToEuclidean v := intVecToEuclidean_injective.ne h

private lemma mem_minGenSet_intVec {n : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {P : (Fin n → ℤ) → Prop}
    (hP : ∀ u ∈ Γ, ∃ z : Fin n → ℤ, intVecToEuclidean z = u ∧ P z) {g : Fin n → ℤ} (hg0 : g ≠ 0)
    (hgΓ : intVecToEuclidean g ∈ Γ)
    (hirr : ∀ zy zw : Fin n → ℤ, P zy → P zw → zy + zw = g → zy = 0 ∨ zw = 0) :
    intVecToEuclidean g ∈ minGenSet Γ := by
  rw [mem_minGenSet_iff hΓ]
  refine ⟨hgΓ, by rw [← map_zero intVecToEuclidean]; exact intVec_ne hg0, fun y hy w hw hyw ↦ ?_⟩
  obtain ⟨zy, rfl, hPy⟩ := hP y hy; obtain ⟨zw, rfl, hPw⟩ := hP w hw
  exact (hirr zy zw hPy hPw (intVecToEuclidean_injective
    ((map_add intVecToEuclidean zy zw).trans hyw))).imp
    (fun h ↦ by rw [h, map_zero]) (fun h ↦ by rw [h, map_zero])

private lemma eq_zero_vec2 (z : Fin 2 → ℤ) (h : z 0 = 0 ∧ z 1 = 0) : z = 0 := by
  ext i; fin_cases i <;> simp [h.1, h.2]

private lemma diffLattice_eq_stdLattice_two {Γ : AddSubmonoid (E (Fin 2))}
    (hsub : ∀ x ∈ Γ, x ∈ stdLattice 2) (h10 : intVecToEuclidean ![1, 0] ∈ diffLattice Γ)
    (h01 : intVecToEuclidean ![0, 1] ∈ diffLattice Γ) : diffLattice Γ = stdLattice 2 := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr hsub) ?_
  rintro _ ⟨z, rfl⟩
  rw [show intVecToEuclidean z = z 0 • intVecToEuclidean ![1, 0] +
      z 1 • intVecToEuclidean ![0, 1] by
    rw [← map_zsmul, ← map_zsmul, ← map_add]; congr 1; ext j; fin_cases j <;> simp]
  exact add_mem (zsmul_mem h10 _) (zsmul_mem h01 _)

/-- The nonnegative integer quadrant `ℤ₊² ⊆ ℝ²` serving as an inclusion lift. -/
noncomputable def ex42LiftSemigroup : AddSubmonoid (E (Fin 2)) where
  carrier := {v | ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 0 ≤ z 0 ∧ 0 ≤ z 1}
  zero_mem' := ⟨0, by simp, le_rfl, le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨z₁, rfl, h₁0, h₁1⟩ ⟨z₂, rfl, h₂0, h₂1⟩
    exact ⟨z₁ + z₂, map_add _ z₁ z₂, by simp; omega, by simp; omega⟩
lemma ex42LiftSemigroup_def : (ex42LiftSemigroup : Set (E (Fin 2))) =
    {v | ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 0 ≤ z 0 ∧ 0 ≤ z 1} := by rfl
@[simp, grind =] lemma mem_ex42LiftSemigroup_iff {v : E (Fin 2)} :
    v ∈ ex42LiftSemigroup ↔ ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 0 ≤ z 0 ∧ 0 ≤ z 1 := by rfl

/-- `ex42LiftSemigroup` is generated by `(1, 0)` and `(0, 1)`. -/
theorem ex42LiftSemigroup_eq_closure : ex42LiftSemigroup =
    AddSubmonoid.closure {intVecToEuclidean ![1, 0], intVecToEuclidean ![0, 1]} := by
  refine le_antisymm ?_ (AddSubmonoid.closure_le.mpr ?_)
  · rintro _ ⟨z, rfl, hz0, hz1⟩
    have hv : intVecToEuclidean z = (z 0).toNat • intVecToEuclidean ![1, 0] +
        (z 1).toNat • intVecToEuclidean ![0, 1] := by
      rw [← map_nsmul, ← map_nsmul, ← map_add]; congr 1; ext i; fin_cases i <;> simp <;> omega
    exact hv ▸ add_mem (nsmul_mem (AddSubmonoid.subset_closure (Or.inl rfl)) _)
      (nsmul_mem (AddSubmonoid.subset_closure (Or.inr rfl)) _)
  · rintro v (rfl | rfl) <;> exact ⟨_, rfl, by decide, by decide⟩

private lemma diffLattice_ex42LiftSemigroup : diffLattice ex42LiftSemigroup = stdLattice 2 :=
  diffLattice_eq_stdLattice_two (by rintro _ ⟨z, rfl, _, _⟩; exact ⟨z, rfl⟩)
    (AddSubgroup.subset_closure ⟨![1, 0], rfl, by decide, by decide⟩)
    (AddSubgroup.subset_closure ⟨![0, 1], rfl, by decide, by decide⟩)

/-- `ex42LiftSemigroup` (`ℤ₊²`) is a positive affine semigroup in `ℝ²`. -/
theorem isPositiveAffineSemigroup_ex42LiftSemigroup :
    IsPositiveAffineSemigroup ex42LiftSemigroup := by
  classical
  refine ⟨⟨AddSubmonoid.isAddFG_iff.mpr ⟨{intVecToEuclidean ![1, 0], intVecToEuclidean ![0, 1]},
    by simpa using ex42LiftSemigroup_eq_closure.symm⟩,
    diffLattice_ex42LiftSemigroup.symm ▸ isEuclideanLattice_stdLattice 2⟩, ?_⟩
  rintro _ ⟨z, rfl, hz0, hz1⟩ ⟨w, hw, hw0, hw1⟩
  have hzw : w = -z := intVecToEuclidean_injective (hw.trans (map_neg intVecToEuclidean z).symm)
  subst hzw; simp at hw0 hw1; rw [eq_zero_vec2 z ⟨by omega, by omega⟩, map_zero]

/-- `ex42LiftSemigroup` (`ℤ₊²`) is self-dual. -/
theorem dualSemigroup_ex42LiftSemigroup :
    dualSemigroup ex42LiftSemigroup = ex42LiftSemigroup := by
  ext y; rw [mem_dualSemigroup_iff, diffLattice_ex42LiftSemigroup, dualLattice_stdLattice,
    ex42LiftSemigroup_eq_closure, realCone_closure, mem_ambientDualCone_hull_iff,
    ← ex42LiftSemigroup_eq_closure, mem_ex42LiftSemigroup_iff, mem_stdLattice_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨z, rfl⟩, hc⟩; refine ⟨z, rfl, ?_, ?_⟩
    · have h := hc (intVecToEuclidean ![1, 0]) (Or.inl rfl); rw [inner_intVecToEuclidean] at h
      exact_mod_cast (by simpa [dotProduct] using h : (0 : ℝ) ≤ z 0)
    · have h := hc (intVecToEuclidean ![0, 1]) (Or.inr rfl); rw [inner_intVecToEuclidean] at h
      exact_mod_cast (by simpa [dotProduct] using h : (0 : ℝ) ≤ z 1)
  · rintro ⟨z, rfl, hz0, hz1⟩; refine ⟨⟨z, rfl⟩, ?_⟩; rintro x (rfl | rfl) <;>
      rw [inner_intVecToEuclidean]
    · simpa [dotProduct] using (by exact_mod_cast hz0 : (0 : ℝ) ≤ z 0)
    · simpa [dotProduct] using (by exact_mod_cast hz1 : (0 : ℝ) ≤ z 1)

/-- `ex42LiftSemigroup` (`ℤ₊²`) is a normal affine semigroup. -/
theorem isNormalSemigroup_ex42LiftSemigroup : IsNormalSemigroup ex42LiftSemigroup :=
  dualSemigroup_ex42LiftSemigroup ▸ isNormalSemigroup_dualSemigroup ex42LiftSemigroup

/-- Minimal generating set of `ex42LiftSemigroup` (`{(1, 0), (0, 1)}`). -/
theorem minGenSet_ex42LiftSemigroup :
    minGenSet ex42LiftSemigroup = {intVecToEuclidean ![1, 0], intVecToEuclidean ![0, 1]} := by
  let S : Finset (E (Fin 2)) := {intVecToEuclidean ![1, 0], intVecToEuclidean ![0, 1]}
  have hcl : AddSubmonoid.closure (S : Set (E (Fin 2))) = ex42LiftSemigroup := by
    simpa [S] using ex42LiftSemigroup_eq_closure.symm
  refine Finset.Subset.antisymm (Finset.coe_subset.mp
    (minGenSet_subset_of_closure_eq isPositiveAffineSemigroup_ex42LiftSemigroup hcl)) fun g hg ↦ ?_
  have hmem : g ∈ ex42LiftSemigroup := hcl ▸ AddSubmonoid.subset_closure hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;>
    refine mem_minGenSet_intVec isPositiveAffineSemigroup_ex42LiftSemigroup (fun _ hu ↦ hu)
      (by decide) hmem fun zy zw ⟨hy0, hy1⟩ ⟨hw0, hw1⟩ heq ↦ ?_
  all_goals
    have h0 := congrFun heq 0; have h1 := congrFun heq 1; simp at h0 h1
    exact ((by omega : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0))).imp
      (eq_zero_vec2 zy) (eq_zero_vec2 zw)

/-- `ex42LiftSemigroup` (`ℤ₊²`) has minimal generating set cardinality `2`. -/
theorem card_minGenSet_ex42LiftSemigroup : (minGenSet ex42LiftSemigroup).card = 2 := by
  rw [minGenSet_ex42LiftSemigroup, Finset.card_pair (intVec_ne (by decide))]

/-- The planar affine semigroup generated by `(1, 0)`, `(1, 1)`, and `(0, 2)`. -/
noncomputable def ex42Semigroup : AddSubmonoid (E (Fin 2)) :=
  AddSubmonoid.closure {intVecToEuclidean ![1, 0], intVecToEuclidean ![1, 1],
    intVecToEuclidean ![0, 2]}
lemma ex42Semigroup_def : ex42Semigroup = AddSubmonoid.closure
    {intVecToEuclidean ![1, 0], intVecToEuclidean ![1, 1], intVecToEuclidean ![0, 2]} := by rfl

/-- `ex42Semigroup` consists of all points `(x, y) ∈ ℤ₊²` except `(0, k)` with `k` odd. -/
theorem ex42Semigroup_eq_set : (ex42Semigroup : Set (E (Fin 2))) = {v | ∃ z : Fin 2 → ℤ,
    intVecToEuclidean z = v ∧ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ¬ (z 0 = 0 ∧ Odd (z 1))} := by
  ext v; refine ⟨fun hv ↦ ?_, ?_⟩
  · refine AddSubmonoid.closure_induction
      (motive := fun x _ ↦ ∃ z : Fin 2 → ℤ, intVecToEuclidean z = x ∧ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧
        ¬ (z 0 = 0 ∧ Odd (z 1)))
      (fun x hx ↦ ?_) ⟨0, by simp, le_rfl, le_rfl, fun ⟨_, ⟨k, hk⟩⟩ ↦ by simp at hk; omega⟩ ?_ hv
    · rcases hx with rfl | rfl | rfl
      · exact ⟨![1, 0], rfl, by decide, by decide, fun ⟨h0, _⟩ ↦ by simp at h0⟩
      · exact ⟨![1, 1], rfl, by decide, by decide, fun ⟨h0, _⟩ ↦ by simp at h0⟩
      · exact ⟨![0, 2], rfl, by decide, by decide, fun ⟨_, ⟨k, hk⟩⟩ ↦ by simp at hk; omega⟩
    · rintro _ _ _ _ ⟨z₁, rfl, h₁0, h₁1, h₁p⟩ ⟨z₂, rfl, h₂0, h₂1, h₂p⟩
      refine ⟨z₁ + z₂, map_add _ z₁ z₂, by simp; omega, by simp; omega, fun ⟨hz0, hodd⟩ ↦ ?_⟩
      simp only [Pi.add_apply] at hz0 hodd
      exact Int.not_odd_iff_even.mpr ((Int.not_odd_iff_even.mp fun ho ↦ h₁p ⟨by omega, ho⟩).add
        (Int.not_odd_iff_even.mp fun ho ↦ h₂p ⟨by omega, ho⟩)) hodd
  · rintro ⟨z, rfl, hz0, hz1, hnot⟩
    rcases Int.even_or_odd (z 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hv : intVecToEuclidean z = (z 0).toNat • intVecToEuclidean ![1, 0] +
          k.toNat • intVecToEuclidean ![0, 2] := by
        rw [← map_nsmul, ← map_nsmul, ← map_add]; congr 1; ext i; fin_cases i <;> simp <;> omega
      exact hv ▸ add_mem (nsmul_mem (AddSubmonoid.subset_closure (Or.inl rfl)) _)
        (nsmul_mem (AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))) _)
    · have hz01 : 1 ≤ z 0 := by by_contra! hlt; exact hnot ⟨by omega, ⟨k, hk⟩⟩
      have hv : intVecToEuclidean z = (z 0 - 1).toNat • intVecToEuclidean ![1, 0] +
          intVecToEuclidean ![1, 1] + k.toNat • intVecToEuclidean ![0, 2] := by
        rw [← map_nsmul, ← map_nsmul, ← map_add, ← map_add]
        congr 1; ext i; fin_cases i <;> simp <;> omega
      exact hv ▸ add_mem (add_mem (nsmul_mem (AddSubmonoid.subset_closure (Or.inl rfl)) _)
        (AddSubmonoid.subset_closure (Or.inr (Or.inl rfl))))
        (nsmul_mem (AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))) _)

/-- `ex42Semigroup` is contained in `ex42LiftSemigroup` (`ℤ₊²`). -/
theorem ex42Semigroup_le_ex42LiftSemigroup : ex42Semigroup ≤ ex42LiftSemigroup := fun v hv ↦ by
  obtain ⟨z, rfl, hz0, hz1, _⟩ := (Set.ext_iff.mp ex42Semigroup_eq_set v).mp hv
  exact ⟨z, rfl, hz0, hz1⟩

private lemma diffLattice_ex42Semigroup : diffLattice ex42Semigroup = stdLattice 2 :=
  diffLattice_eq_stdLattice_two (fun _ hx ↦ diffLattice_ex42LiftSemigroup ▸
    AddSubgroup.subset_closure (ex42Semigroup_le_ex42LiftSemigroup hx))
    (AddSubgroup.subset_closure (AddSubmonoid.subset_closure (Or.inl rfl))) <| by
      rw [show intVecToEuclidean ![0, 1] =
          intVecToEuclidean ![1, 1] - intVecToEuclidean ![1, 0] by
        rw [← map_sub]; congr 1; ext j; fin_cases j <;> decide]
      exact sub_mem (AddSubgroup.subset_closure (AddSubmonoid.subset_closure (Or.inr (Or.inl rfl))))
        (AddSubgroup.subset_closure (AddSubmonoid.subset_closure (Or.inl rfl)))

private lemma realCone_ex42Semigroup : realCone ex42Semigroup = realCone ex42LiftSemigroup := by
  refine le_antisymm (Submodule.span_mono ex42Semigroup_le_ex42LiftSemigroup) ?_
  rw [ex42LiftSemigroup_eq_closure, realCone_closure]; refine Submodule.span_le.mpr ?_
  rintro v (rfl | rfl)
  · exact PointedCone.subset_hull (AddSubmonoid.subset_closure (Or.inl rfl))
  · rw [show intVecToEuclidean ![0, 1] = (1 / 2 : ℝ) • intVecToEuclidean ![0, 2] by
      ext i; fin_cases i <;> simp]
    exact PointedCone.smul_mem _ (by norm_num)
      (PointedCone.subset_hull (AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))))

/-- `ex42Semigroup` is a positive affine semigroup in `ℝ²`. -/
theorem isPositiveAffineSemigroup_ex42Semigroup : IsPositiveAffineSemigroup ex42Semigroup := by
  classical
  exact ⟨⟨AddSubmonoid.isAddFG_iff.mpr
    ⟨{intVecToEuclidean ![1, 0], intVecToEuclidean ![1, 1], intVecToEuclidean ![0, 2]},
      by simp [ex42Semigroup_def]⟩,
    diffLattice_ex42Semigroup.symm ▸ isEuclideanLattice_stdLattice 2⟩,
    fun x hx hnx ↦ isPositiveAffineSemigroup_ex42LiftSemigroup.2 x
      (ex42Semigroup_le_ex42LiftSemigroup hx) (ex42Semigroup_le_ex42LiftSemigroup hnx)⟩

/-- `ex42Semigroup` and `ex42LiftSemigroup` (`ℤ₊²`) have the exact same dual semigroup. -/
theorem dualSemigroup_ex42Semigroup_eq :
    dualSemigroup ex42Semigroup = dualSemigroup ex42LiftSemigroup := by
  rw [dualSemigroup_def, dualSemigroup_def, diffLattice_ex42Semigroup,
    diffLattice_ex42LiftSemigroup, realCone_ex42Semigroup]

/-- Inclusion homomorphism `ex42Semigroup →+ ex42LiftSemigroup`. -/
def ex42InclusionHom : ex42Semigroup →+ ex42LiftSemigroup where
  toFun x := ⟨x.1, ex42Semigroup_le_ex42LiftSemigroup x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl
@[simp, grind =] theorem coe_ex42InclusionHom (x : ex42Semigroup) :
    (ex42InclusionHom x : E (Fin 2)) = x.1 := by rfl

/-- The inclusion `ex42Semigroup →+ ex42LiftSemigroup` is an affine semigroup lift. -/
theorem isSemigroupLift_ex42InclusionHom :
    IsSemigroupLift ex42Semigroup ex42LiftSemigroup ex42InclusionHom := by
  rw [isSemigroupLift_iff_forall_dualSemigroup isPositiveAffineSemigroup_ex42Semigroup
    isPositiveAffineSemigroup_ex42LiftSemigroup]
  exact fun b hb ↦ ⟨b, dualSemigroup_ex42Semigroup_eq ▸ hb, fun _ _ ↦ rfl⟩

/-- Minimal generating set of `ex42Semigroup` (`{(1, 0), (1, 1), (0, 2)}`). -/
theorem minGenSet_ex42Semigroup : minGenSet ex42Semigroup =
    {intVecToEuclidean ![1, 0], intVecToEuclidean ![1, 1], intVecToEuclidean ![0, 2]} := by
  let S : Finset (E (Fin 2)) :=
    {intVecToEuclidean ![1, 0], intVecToEuclidean ![1, 1], intVecToEuclidean ![0, 2]}
  have hcl : AddSubmonoid.closure (S : Set (E (Fin 2))) = ex42Semigroup := by
    simp [S, ex42Semigroup_def]
  refine Finset.Subset.antisymm (Finset.coe_subset.mp
    (minGenSet_subset_of_closure_eq isPositiveAffineSemigroup_ex42Semigroup hcl)) fun g hg ↦ ?_
  have hmem : g ∈ ex42Semigroup := hcl ▸ AddSubmonoid.subset_closure hg
  have hcoords : ∀ u ∈ ex42Semigroup, ∃ z : Fin 2 → ℤ, intVecToEuclidean z = u ∧
      (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ¬ (z 0 = 0 ∧ Odd (z 1))) := fun u hu ↦
    (Set.ext_iff.mp ex42Semigroup_eq_set u).mp hu
  change g ∈ S at hg; dsimp only [S] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl <;>
    refine mem_minGenSet_intVec isPositiveAffineSemigroup_ex42Semigroup hcoords (by decide) hmem
      fun zy zw ⟨hy0, hy1, hny⟩ ⟨hw0, hw1, hnw⟩ heq ↦ ?_
  all_goals have h0 := congrFun heq 0; have h1 := congrFun heq 1; simp at h0 h1
  · exact ((by omega : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0))).imp
      (eq_zero_vec2 zy) (eq_zero_vec2 zw)
  · have : ¬ (zy 0 = 0 ∧ zy 1 = 1) := fun ⟨h, h'⟩ ↦ hny ⟨h, h' ▸ odd_one⟩
    have : ¬ (zw 0 = 0 ∧ zw 1 = 1) := fun ⟨h, h'⟩ ↦ hnw ⟨h, h' ▸ odd_one⟩
    exact ((by omega : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0))).imp
      (eq_zero_vec2 zy) (eq_zero_vec2 zw)
  · have : zy 1 ≠ 1 := fun h' ↦ hny ⟨by omega, h' ▸ odd_one⟩
    exact ((by omega : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0))).imp
      (eq_zero_vec2 zy) (eq_zero_vec2 zw)

/-- `ex42Semigroup` has minimal generating set cardinality `3`. -/
theorem card_minGenSet_ex42Semigroup : (minGenSet ex42Semigroup).card = 3 := by
  rw [minGenSet_ex42Semigroup, Finset.card_insert_of_notMem,
    Finset.card_pair (intVec_ne (by decide))]
  simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
  exact ⟨intVec_ne (by decide), intVec_ne (by decide)⟩

/-- The normal planar semigroup `{(x, y) ∈ ℤ² | 0 ≤ y ∧ 5 y ≤ 12 x}`. -/
noncomputable def ex43Semigroup : AddSubmonoid (E (Fin 2)) where
  carrier := {v | ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 0 ≤ z 1 ∧ 5 * z 1 ≤ 12 * z 0}
  zero_mem' := ⟨0, by simp, le_rfl, le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨z₁, rfl, h₁y, h₁xy⟩ ⟨z₂, rfl, h₂y, h₂xy⟩
    exact ⟨z₁ + z₂, map_add _ z₁ z₂, by simp; omega, by simp; omega⟩
lemma ex43Semigroup_def : (ex43Semigroup : Set (E (Fin 2))) =
    {v | ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 0 ≤ z 1 ∧ 5 * z 1 ≤ 12 * z 0} := by rfl
@[simp, grind =] lemma mem_ex43Semigroup_iff {v : E (Fin 2)} :
    v ∈ ex43Semigroup ↔ ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 0 ≤ z 1 ∧ 5 * z 1 ≤ 12 * z 0 :=
  by rfl

/-- Five-element generating Finset `{(1, 0), (5, 12), (3, 7), (1, 2), (1, 1)}` of
`ex43Semigroup`. -/
noncomputable def ex43GenSet : Finset (E (Fin 2)) :=
  {intVecToEuclidean ![1, 0], intVecToEuclidean ![5, 12], intVecToEuclidean ![3, 7],
    intVecToEuclidean ![1, 2], intVecToEuclidean ![1, 1]}

private lemma closure_ex43GenSet :
    AddSubmonoid.closure (ex43GenSet : Set (E (Fin 2))) = ex43Semigroup := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun x hx ↦ ?_) ?_
  · simp only [ex43GenSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide, by decide⟩
  · rintro _ ⟨z, rfl, hzy, hzxy⟩
    let q : ℤ := z 1 / 12; let r : ℤ := z 1 % 12
    have hqr : 12 * q + r = z 1 ∧ 0 ≤ q ∧ 0 ≤ r ∧ r < 12 := by dsimp only [q, r]; omega
    let c37 : ℤ := if 7 ≤ r then 1 else 0; let r' : ℤ := r - 7 * c37
    have hr' : (c37 = 0 ∧ r' = r ∧ r < 7) ∨ (c37 = 1 ∧ r' = r - 7 ∧ 7 ≤ r) := by
      dsimp only [c37, r']; split_ifs <;> omega
    let c12 : ℤ := r' / 2; let c11 : ℤ := r' % 2
    have hc12 : 2 * c12 + c11 = r' ∧ 0 ≤ c12 ∧ 0 ≤ c11 ∧ c11 < 2 := by dsimp only [c12, c11]; omega
    let c10 : ℤ := z 0 - 5 * q - 3 * c37 - c12 - c11
    have hc10 : 0 ≤ c10 ∧ z 0 = c10 + 5 * q + 3 * c37 + c12 + c11 := by
      refine ⟨?_, by dsimp only [c10]; omega⟩; dsimp only [c10]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
        _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> omega
    have hv_eq : intVecToEuclidean z =
        c10.toNat • intVecToEuclidean ![1, 0] + q.toNat • intVecToEuclidean ![5, 12] +
          c37.toNat • intVecToEuclidean ![3, 7] + c12.toNat • intVecToEuclidean ![1, 2] +
          c11.toNat • intVecToEuclidean ![1, 1] := by
      simp only [← map_nsmul, ← map_add]; congr 1; ext i; fin_cases i <;> simp <;> omega
    have hm : ∀ g ∈ ex43GenSet, g ∈ AddSubmonoid.closure (ex43GenSet : Set (E (Fin 2))) :=
      fun _ hg ↦ AddSubmonoid.subset_closure hg
    exact hv_eq ▸ add_mem (add_mem (add_mem
      (add_mem (nsmul_mem (hm _ (by simp [ex43GenSet])) _)
        (nsmul_mem (hm _ (by simp [ex43GenSet])) _))
      (nsmul_mem (hm _ (by simp [ex43GenSet])) _)) (nsmul_mem (hm _ (by simp [ex43GenSet])) _))
      (nsmul_mem (hm _ (by simp [ex43GenSet])) _)

private lemma diffLattice_ex43Semigroup : diffLattice ex43Semigroup = stdLattice 2 :=
  diffLattice_eq_stdLattice_two (by rintro _ ⟨z, rfl, _, _⟩; exact ⟨z, rfl⟩)
    (AddSubgroup.subset_closure (mem_ex43Semigroup_iff.mpr ⟨![1, 0], rfl, by decide, by decide⟩))
    (by
      rw [show intVecToEuclidean ![0, 1] =
          intVecToEuclidean ![1, 1] - intVecToEuclidean ![1, 0] by
        rw [← map_sub]; congr 1; ext j; fin_cases j <;> decide]
      exact sub_mem (AddSubgroup.subset_closure
        (mem_ex43Semigroup_iff.mpr ⟨![1, 1], rfl, by decide, by decide⟩))
        (AddSubgroup.subset_closure
          (mem_ex43Semigroup_iff.mpr ⟨![1, 0], rfl, by decide, by decide⟩)))

private lemma realCone_ex43Semigroup : realCone ex43Semigroup =
    PointedCone.hull ℝ {intVecToEuclidean ![1, 0], intVecToEuclidean ![5, 12]} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨z, rfl, hzy, hzxy⟩
    have ha : (0 : ℝ) ≤ ((12 : ℝ) * z 0 - 5 * z 1) / 12 := by
      have : 5 * (z 1 : ℝ) ≤ 12 * z 0 := by exact_mod_cast hzxy
      linarith
    have hb : (0 : ℝ) ≤ (z 1 : ℝ) / 12 := by
      have : (0 : ℝ) ≤ z 1 := by exact_mod_cast hzy
      linarith
    rw [show intVecToEuclidean z =
        (((12 : ℝ) * z 0 - 5 * z 1) / 12) • intVecToEuclidean ![1, 0] +
          ((z 1 : ℝ) / 12) • intVecToEuclidean ![5, 12] by (ext i; fin_cases i <;> simp; ring)]
    exact add_mem (PointedCone.smul_mem _ ha (PointedCone.subset_hull (Or.inl rfl)))
      (PointedCone.smul_mem _ hb (PointedCone.subset_hull (Or.inr rfl)))
  · rintro v (rfl | rfl) <;> exact ⟨_, rfl, by decide, by decide⟩

/-- `ex43Semigroup` is a positive affine semigroup in `ℝ²`. -/
theorem isPositiveAffineSemigroup_ex43Semigroup : IsPositiveAffineSemigroup ex43Semigroup := by
  refine ⟨⟨AddSubmonoid.isAddFG_iff.mpr ⟨ex43GenSet, closure_ex43GenSet⟩,
    diffLattice_ex43Semigroup.symm ▸ isEuclideanLattice_stdLattice 2⟩, ?_⟩
  rintro _ ⟨z, rfl, hzy, hzxy⟩ ⟨w, hw, hwy, hwxy⟩
  have hzw : w = -z := intVecToEuclidean_injective (hw.trans (map_neg intVecToEuclidean z).symm)
  subst hzw; simp at hwy hwxy; rw [eq_zero_vec2 z ⟨by omega, by omega⟩, map_zero]

/-- `ex43Semigroup` is a normal affine semigroup. -/
theorem isNormalSemigroup_ex43Semigroup : IsNormalSemigroup ex43Semigroup := by
  refine le_antisymm (le_semigroupNormalization _) fun v hv ↦ ?_
  rw [mem_semigroupNormalization_iff, diffLattice_ex43Semigroup, mem_stdLattice_iff,
    realCone_ex43Semigroup] at hv
  obtain ⟨⟨z, rfl⟩, hcone⟩ := hv
  have hf1 : intVecToEuclidean ![0, 1] ∈ ambientDualCone
      (PointedCone.hull ℝ {intVecToEuclidean ![1, 0], intVecToEuclidean ![5, 12]}) := by
    rw [mem_ambientDualCone_hull_iff]; rintro x (rfl | rfl) <;> simp [dotProduct]
  have hf2 : intVecToEuclidean ![12, -5] ∈ ambientDualCone
      (PointedCone.hull ℝ {intVecToEuclidean ![1, 0], intVecToEuclidean ![5, 12]}) := by
    rw [mem_ambientDualCone_hull_iff]; rintro x (rfl | rfl) <;> simp [dotProduct]
  have h1R := hf1 _ hcone; have h2R := hf2 _ hcone; rw [inner_intVecToEuclidean] at h1R h2R
  have hz1 : 0 ≤ z 1 := by exact_mod_cast (by simpa [dotProduct] using h1R : (0 : ℝ) ≤ z 1)
  have hz2 : 5 * (z 1 : ℝ) ≤ 12 * (z 0 : ℝ) := by
    have := (by simpa [dotProduct] using h2R : (0 : ℝ) ≤ (z 0 : ℝ) * 12 + (z 1 : ℝ) * (-5))
    linarith
  exact ⟨z, rfl, hz1, by exact_mod_cast hz2⟩

/-- Minimal generating set of `ex43Semigroup` (`{(1, 0), (5, 12), (3, 7), (1, 2), (1, 1)}`). -/
theorem minGenSet_ex43Semigroup : minGenSet ex43Semigroup = ex43GenSet := by
  refine Finset.Subset.antisymm (Finset.coe_subset.mp
    (minGenSet_subset_of_closure_eq isPositiveAffineSemigroup_ex43Semigroup closure_ex43GenSet))
    fun g hg ↦ ?_
  have hmem : g ∈ ex43Semigroup := closure_ex43GenSet ▸ AddSubmonoid.subset_closure hg
  simp only [ex43GenSet, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    refine mem_minGenSet_intVec isPositiveAffineSemigroup_ex43Semigroup (fun _ hu ↦ hu)
      (by decide) hmem fun zy zw ⟨hy1, hy2⟩ ⟨hw1, hw2⟩ heq ↦ ?_
  all_goals
    have h0 := congrFun heq 0; have h1 := congrFun heq 1; simp at h0 h1
    try
      exact ((by omega : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0))).imp
        (eq_zero_vec2 zy) (eq_zero_vec2 zw)
  have hor : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0) := by
    rcases (by omega : zy 0 = 0 ∨ zy 0 = 1 ∨ zy 0 = 2 ∨ zy 0 = 3) with _ | _ | _ | _ <;> omega
  exact hor.imp (eq_zero_vec2 zy) (eq_zero_vec2 zw)

/-- `ex43Semigroup` has minimal generating set cardinality `5`. -/
theorem card_minGenSet_ex43Semigroup : (minGenSet ex43Semigroup).card = 5 := by
  rw [minGenSet_ex43Semigroup]; unfold ex43GenSet; repeat rw [Finset.card_insert_of_notMem]
  · rfl
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    repeat' constructor
    all_goals exact intVec_ne (by decide)

/-- Five-element generating Finset `{(0, 1), (12, -5), (1, 0), (3, -1), (5, -2)}` of
`dualSemigroup ex43Semigroup`. -/
noncomputable def ex43DualGenSet : Finset (E (Fin 2)) :=
  {intVecToEuclidean ![0, 1], intVecToEuclidean ![12, -5], intVecToEuclidean ![1, 0],
    intVecToEuclidean ![3, -1], intVecToEuclidean ![5, -2]}

private lemma mem_dualSemigroup_ex43Semigroup_iff {y : E (Fin 2)} :
    y ∈ dualSemigroup ex43Semigroup ↔
      ∃ w : Fin 2 → ℤ, intVecToEuclidean w = y ∧ 0 ≤ w 0 ∧ 0 ≤ 5 * w 0 + 12 * w 1 := by
  rw [mem_dualSemigroup_iff, diffLattice_ex43Semigroup, dualLattice_stdLattice, mem_stdLattice_iff,
    realCone_ex43Semigroup, mem_ambientDualCone_hull_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨w, rfl⟩, hc⟩; refine ⟨w, rfl, ?_, ?_⟩
    · have h := hc (intVecToEuclidean ![1, 0]) (Or.inl rfl); rw [inner_intVecToEuclidean] at h
      exact_mod_cast (by simpa [dotProduct] using h : (0 : ℝ) ≤ w 0)
    · have h := hc (intVecToEuclidean ![5, 12]) (Or.inr rfl); rw [inner_intVecToEuclidean] at h
      exact_mod_cast (by simpa [dotProduct] using h : (0 : ℝ) ≤ 5 * (w 0 : ℝ) + 12 * w 1)
  · rintro ⟨w, rfl, hw0, hw12⟩; refine ⟨⟨w, rfl⟩, ?_⟩
    rintro x (rfl | rfl) <;> rw [inner_intVecToEuclidean]
    · simpa [dotProduct] using (by exact_mod_cast hw0 : (0 : ℝ) ≤ w 0)
    · simpa [dotProduct] using (by exact_mod_cast hw12 : (0 : ℝ) ≤ 5 * (w 0 : ℝ) + 12 * w 1)

private lemma closure_ex43DualGenSet :
    AddSubmonoid.closure (ex43DualGenSet : Set (E (Fin 2))) = dualSemigroup ex43Semigroup := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun b hb ↦ ?_) fun y hy ↦ ?_
  · simp only [ex43DualGenSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hb
    rw [SetLike.mem_coe, mem_dualSemigroup_ex43Semigroup_iff]
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide, by decide⟩
  · obtain ⟨w, rfl, hw0, hw12⟩ := mem_dualSemigroup_ex43Semigroup_iff.mp hy
    let d12 : ℤ := w 0 / 12; let r : ℤ := w 0 % 12
    have hqr : 12 * d12 + r = w 0 ∧ 0 ≤ d12 ∧ 0 ≤ r ∧ r < 12 := by dsimp only [d12, r]; omega
    let d52 : ℤ := r / 5; let r' : ℤ := r % 5
    have hr' : 5 * d52 + r' = r ∧ 0 ≤ d52 ∧ 0 ≤ r' ∧ r' < 5 := by dsimp only [d52, r']; omega
    let d31 : ℤ := r' / 3; let d10 : ℤ := r' % 3
    have hr'' : 3 * d31 + d10 = r' ∧ 0 ≤ d31 ∧ 0 ≤ d10 ∧ d10 < 3 := by dsimp only [d31, d10]; omega
    let d01 : ℤ := w 1 + 5 * d12 + 2 * d52 + d31
    have hd01 : 0 ≤ d01 ∧ w 1 = d01 - 5 * d12 - 2 * d52 - d31 := by
      refine ⟨?_, by dsimp only [d01]; omega⟩; dsimp only [d01]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
        _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> omega
    have hw_eq : intVecToEuclidean w = d01.toNat • intVecToEuclidean ![0, 1] +
        d12.toNat • intVecToEuclidean ![12, -5] + d10.toNat • intVecToEuclidean ![1, 0] +
        d31.toNat • intVecToEuclidean ![3, -1] + d52.toNat • intVecToEuclidean ![5, -2] := by
      simp only [← map_nsmul, ← map_add]; congr 1; ext i; fin_cases i <;> simp <;> omega
    have hm : ∀ g ∈ ex43DualGenSet, g ∈ AddSubmonoid.closure (ex43DualGenSet : Set (E (Fin 2))) :=
      fun _ hg ↦ AddSubmonoid.subset_closure hg
    exact hw_eq ▸ add_mem (add_mem (add_mem (add_mem (nsmul_mem (hm _ (by simp [ex43DualGenSet])) _)
      (nsmul_mem (hm _ (by simp [ex43DualGenSet])) _))
      (nsmul_mem (hm _ (by simp [ex43DualGenSet])) _))
      (nsmul_mem (hm _ (by simp [ex43DualGenSet])) _))
      (nsmul_mem (hm _ (by simp [ex43DualGenSet])) _)

/-- Minimal generating set of `dualSemigroup ex43Semigroup`
(`{(0, 1), (12, -5), (1, 0), (3, -1), (5, -2)}`). -/
theorem minGenSet_dualSemigroup_ex43Semigroup :
    minGenSet (dualSemigroup ex43Semigroup) = ex43DualGenSet := by
  have hdpos := isPositiveAffineSemigroup_ex43Semigroup.dualSemigroup
  refine Finset.Subset.antisymm
    (Finset.coe_subset.mp (minGenSet_subset_of_closure_eq hdpos closure_ex43DualGenSet))
    fun g hg ↦ ?_
  have hmem : g ∈ dualSemigroup ex43Semigroup :=
    closure_ex43DualGenSet ▸ AddSubmonoid.subset_closure hg
  simp only [ex43DualGenSet, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    refine mem_minGenSet_intVec hdpos (fun _ hu ↦ mem_dualSemigroup_ex43Semigroup_iff.mp hu)
      (by decide) hmem fun zy zw ⟨hy1, hy2⟩ ⟨hw1, hw2⟩ heq ↦ ?_
  all_goals
    have h0 := congrFun heq 0; have h1 := congrFun heq 1; simp at h0 h1
    try
      exact ((by omega : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0))).imp
        (eq_zero_vec2 zy) (eq_zero_vec2 zw)
  · have hor : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0) := by
      rcases (by omega : zy 0 = 0 ∨ zy 0 = 1 ∨ zy 0 = 2 ∨ zy 0 = 3) with _ | _ | _ | _ <;> omega
    exact hor.imp (eq_zero_vec2 zy) (eq_zero_vec2 zw)
  · have hor : (zy 0 = 0 ∧ zy 1 = 0) ∨ (zw 0 = 0 ∧ zw 1 = 0) := by
      rcases (by omega : zy 0 = 0 ∨ zy 0 = 1 ∨ zy 0 = 2 ∨ zy 0 = 3 ∨ zy 0 = 4 ∨ zy 0 = 5) with
        _ | _ | _ | _ | _ | _ <;> omega
    exact hor.imp (eq_zero_vec2 zy) (eq_zero_vec2 zw)

/-- `dualSemigroup ex43Semigroup` has minimal generating set cardinality `5`. -/
theorem card_minGenSet_dualSemigroup_ex43Semigroup :
    (minGenSet (dualSemigroup ex43Semigroup)).card = 5 := by
  rw [minGenSet_dualSemigroup_ex43Semigroup]; unfold ex43DualGenSet
  repeat rw [Finset.card_insert_of_notMem]
  · rfl
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    repeat' constructor
    all_goals exact intVec_ne (by decide)

/-- Four-element generating Finset `{(1, 0, 0), (6, 0, 1), (0, 2, 1), (0, 1, 1)}` in `ℝ³`. -/
noncomputable def ex43LiftGenSet : Finset (E (Fin 3)) :=
  {intVecToEuclidean ![1, 0, 0], intVecToEuclidean ![6, 0, 1],
    intVecToEuclidean ![0, 2, 1], intVecToEuclidean ![0, 1, 1]}

/-- The spatial affine semigroup in `ℝ³` generated by `(1, 0, 0)`, `(6, 0, 1)`, `(0, 2, 1)`, and
`(0, 1, 1)`. -/
noncomputable def ex43LiftSemigroup : AddSubmonoid (E (Fin 3)) :=
  AddSubmonoid.closure (ex43LiftGenSet : Set (E (Fin 3)))
lemma ex43LiftSemigroup_def :
    ex43LiftSemigroup = AddSubmonoid.closure (ex43LiftGenSet : Set (E (Fin 3))) := by rfl

private lemma coords_of_mem_ex43LiftSemigroup {v : E (Fin 3)} (hv : v ∈ ex43LiftSemigroup) :
    ∃ z : Fin 3 → ℤ, intVecToEuclidean z = v ∧ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧
      z 1 ≤ 2 * z 2 ∧ 0 ≤ z 0 + 6 * z 1 - 6 * z 2 := by
  refine AddSubmonoid.closure_induction
    (motive := fun x _ ↦ ∃ z : Fin 3 → ℤ, intVecToEuclidean z = x ∧ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧
      0 ≤ z 2 ∧ z 1 ≤ 2 * z 2 ∧ 0 ≤ z 0 + 6 * z 1 - 6 * z 2)
    (fun x hx ↦ ?_) ⟨0, by simp, le_rfl, le_rfl, le_rfl, by decide, by decide⟩ ?_ hv
  · simp only [ex43LiftGenSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl, by decide, by decide, by decide, by decide, by decide⟩
  · rintro _ _ _ _ ⟨z₁, rfl, h₁0, h₁1, h₁2, h₁a, h₁b⟩ ⟨z₂, rfl, h₂0, h₂1, h₂2, h₂a, h₂b⟩
    exact ⟨z₁ + z₂, map_add _ z₁ z₂, by simp; omega, by simp; omega, by simp; omega,
      by simp; omega, by simp; omega⟩

private lemma diffLattice_ex43LiftSemigroup : diffLattice ex43LiftSemigroup = stdLattice 3 := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr fun _ hv ↦ ?_) ?_
  · obtain ⟨z, rfl, _⟩ := coords_of_mem_ex43LiftSemigroup hv; exact ⟨z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    have hg : ∀ u ∈ ex43LiftGenSet, u ∈ diffLattice ex43LiftSemigroup := fun _ hu ↦
      AddSubgroup.subset_closure (AddSubmonoid.subset_closure hu)
    have hg0 := hg _ (by simp [ex43LiftGenSet] : intVecToEuclidean ![1, 0, 0] ∈ ex43LiftGenSet)
    have hg2 := hg _ (by simp [ex43LiftGenSet] : intVecToEuclidean ![0, 2, 1] ∈ ex43LiftGenSet)
    have hg3 := hg _ (by simp [ex43LiftGenSet] : intVecToEuclidean ![0, 1, 1] ∈ ex43LiftGenSet)
    rw [show intVecToEuclidean z = z 0 • intVecToEuclidean ![1, 0, 0] +
        (z 1 - z 2) • intVecToEuclidean ![0, 2, 1] +
        (2 * z 2 - z 1) • intVecToEuclidean ![0, 1, 1] by
      simp only [← map_zsmul, ← map_add]; congr 1; ext j; fin_cases j <;> simp <;> ring]
    exact add_mem (add_mem (zsmul_mem hg0 _) (zsmul_mem hg2 _)) (zsmul_mem hg3 _)

private lemma mem_ex43LiftSemigroup_of_facet_ineqs (z : Fin 3 → ℤ) (hz0 : 0 ≤ z 0)
    (hz1 : 0 ≤ z 1) (hf3 : z 1 ≤ 2 * z 2) (hf4 : 0 ≤ z 0 + 6 * z 1 - 6 * z 2) :
    intVecToEuclidean z ∈ ex43LiftSemigroup := by
  have hm : ∀ g ∈ ex43LiftGenSet, g ∈ ex43LiftSemigroup := fun _ hg ↦ AddSubmonoid.subset_closure hg
  rcases le_or_gt (z 2) (z 1) with hle | hgt
  · have hz_eq : intVecToEuclidean z = (z 0).toNat • intVecToEuclidean ![1, 0, 0] +
        (z 1 - z 2).toNat • intVecToEuclidean ![0, 2, 1] +
        (2 * z 2 - z 1).toNat • intVecToEuclidean ![0, 1, 1] := by
      simp only [← map_nsmul, ← map_add]; congr 1; ext i; fin_cases i <;> simp <;> omega
    exact hz_eq ▸ add_mem (add_mem (nsmul_mem (hm _ (by simp [ex43LiftGenSet])) _)
      (nsmul_mem (hm _ (by simp [ex43LiftGenSet])) _))
      (nsmul_mem (hm _ (by simp [ex43LiftGenSet])) _)
  · have hz_eq : intVecToEuclidean z =
        (z 0 - 6 * (z 2 - z 1)).toNat • intVecToEuclidean ![1, 0, 0] +
        (z 2 - z 1).toNat • intVecToEuclidean ![6, 0, 1] +
        (z 1).toNat • intVecToEuclidean ![0, 1, 1] := by
      simp only [← map_nsmul, ← map_add]; congr 1; ext i; fin_cases i <;> simp <;> omega
    exact hz_eq ▸ add_mem (add_mem (nsmul_mem (hm _ (by simp [ex43LiftGenSet])) _)
      (nsmul_mem (hm _ (by simp [ex43LiftGenSet])) _))
      (nsmul_mem (hm _ (by simp [ex43LiftGenSet])) _)

/-- `ex43LiftSemigroup` is a positive affine semigroup in `ℝ³`. -/
theorem isPositiveAffineSemigroup_ex43LiftSemigroup :
    IsPositiveAffineSemigroup ex43LiftSemigroup := by
  refine ⟨⟨AddSubmonoid.isAddFG_iff.mpr ⟨ex43LiftGenSet, rfl⟩,
    diffLattice_ex43LiftSemigroup.symm ▸ isEuclideanLattice_stdLattice 3⟩, fun v hv hnv ↦ ?_⟩
  obtain ⟨z, rfl, hz0, hz1, hz2, _, _⟩ := coords_of_mem_ex43LiftSemigroup hv
  obtain ⟨w, hw, hw0, hw1, hw2, _, _⟩ := coords_of_mem_ex43LiftSemigroup hnv
  have hzw : w = -z := intVecToEuclidean_injective (hw.trans (map_neg intVecToEuclidean z).symm)
  subst hzw; simp at hw0 hw1 hw2
  rw [show z = 0 by ext i; fin_cases i <;> simp <;> omega, map_zero]

private lemma mem_dualSemigroup_ex43LiftSemigroup_of_vec (w : Fin 3 → ℤ)
    (hw : 0 ≤ w 0 ∧ 0 ≤ 6 * w 0 + w 2 ∧ 0 ≤ 2 * w 1 + w 2 ∧ 0 ≤ w 1 + w 2) :
    intVecToEuclidean w ∈ dualSemigroup ex43LiftSemigroup := by
  rw [mem_dualSemigroup_iff, diffLattice_ex43LiftSemigroup, dualLattice_stdLattice,
    ex43LiftSemigroup_def, realCone_closure, mem_ambientDualCone_hull_iff]
  refine ⟨⟨w, rfl⟩, fun x hx ↦ ?_⟩
  simp only [ex43LiftGenSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rw [inner_intVecToEuclidean]
  · simpa [dotProduct, Fin.sum_univ_three] using (by exact_mod_cast hw.1 : (0 : ℝ) ≤ w 0)
  · simpa [dotProduct, Fin.sum_univ_three] using
      (by exact_mod_cast hw.2.1 : (0 : ℝ) ≤ 6 * (w 0 : ℝ) + w 2)
  · simpa [dotProduct, Fin.sum_univ_three] using
      (by exact_mod_cast hw.2.2.1 : (0 : ℝ) ≤ 2 * (w 1 : ℝ) + w 2)
  · simpa [dotProduct, Fin.sum_univ_three] using
      (by exact_mod_cast hw.2.2.2 : (0 : ℝ) ≤ (w 1 : ℝ) + w 2)

/-- `ex43LiftSemigroup` is a normal affine semigroup in `ℝ³`. -/
theorem isNormalSemigroup_ex43LiftSemigroup : IsNormalSemigroup ex43LiftSemigroup := by
  refine le_antisymm (le_semigroupNormalization _) fun v hv ↦ ?_
  rw [mem_semigroupNormalization_iff, diffLattice_ex43LiftSemigroup, mem_stdLattice_iff] at hv
  obtain ⟨⟨z, rfl⟩, hcone⟩ := hv
  have hfacet : ∀ w : Fin 3 → ℤ,
      0 ≤ w 0 ∧ 0 ≤ 6 * w 0 + w 2 ∧ 0 ≤ 2 * w 1 + w 2 ∧ 0 ≤ w 1 + w 2 → 0 ≤ z ⬝ᵥ w :=
    fun w hw ↦ by
      have h := (mem_dualSemigroup_iff.mp
        (mem_dualSemigroup_ex43LiftSemigroup_of_vec w hw)).2 _ hcone
      rw [inner_intVecToEuclidean] at h; exact_mod_cast h
  have hf1 := hfacet ![1, 0, 0] (by decide); have hf2 := hfacet ![0, 1, 0] (by decide)
  have hf3 := hfacet ![0, -1, 2] (by decide); have hf4 := hfacet ![1, 6, -6] (by decide)
  simp [dotProduct, Fin.sum_univ_three] at hf1 hf2 hf3 hf4
  exact mem_ex43LiftSemigroup_of_facet_ineqs z (by omega) (by omega) (by omega) (by omega)

/-- Minimal generating set of `ex43LiftSemigroup`
(`{(1, 0, 0), (6, 0, 1), (0, 2, 1), (0, 1, 1)}`). -/
theorem minGenSet_ex43LiftSemigroup : minGenSet ex43LiftSemigroup = ex43LiftGenSet := by
  refine Finset.Subset.antisymm (Finset.coe_subset.mp
    (minGenSet_subset_of_closure_eq isPositiveAffineSemigroup_ex43LiftSemigroup rfl)) fun g hg ↦ ?_
  have hmem : g ∈ ex43LiftSemigroup := AddSubmonoid.subset_closure hg
  simp only [ex43LiftGenSet, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    refine mem_minGenSet_intVec isPositiveAffineSemigroup_ex43LiftSemigroup
      (fun _ hu ↦ coords_of_mem_ex43LiftSemigroup hu) (by decide) hmem
      fun zy zw ⟨hy0, hy1, hy2, hya, hyb⟩ ⟨hw0, hw1, hw2, hwa, hwb⟩ heq ↦ ?_
  all_goals
    have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
    simp at h0 h1 h2
    rcases (by omega : (zy 0 = 0 ∧ zy 1 = 0 ∧ zy 2 = 0) ∨
        (zw 0 = 0 ∧ zw 1 = 0 ∧ zw 2 = 0)) with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
    · left; ext i; fin_cases i <;> simp [hx, hy, hz]
    · right; ext i; fin_cases i <;> simp [hx, hy, hz]

/-- `ex43LiftSemigroup` has minimal generating set cardinality `4`. -/
theorem card_minGenSet_ex43LiftSemigroup : (minGenSet ex43LiftSemigroup).card = 4 := by
  rw [minGenSet_ex43LiftSemigroup]; unfold ex43LiftGenSet; repeat rw [Finset.card_insert_of_notMem]
  · rfl
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    repeat' constructor
    all_goals exact intVec_ne (by decide)

/-- Spatial lift homomorphism `(x, y) ↦ (12 x - 5 y, x, 3 x - y)` from `ex43Semigroup` into
`ex43LiftSemigroup`. -/
noncomputable def ex43LiftHom : ex43Semigroup →+ ex43LiftSemigroup where
  toFun u := ⟨realVecToEuclidean ![12 * u.1 0 - 5 * u.1 1, u.1 0, 3 * u.1 0 - u.1 1], by
    obtain ⟨z, hzu, hzy, hzxy⟩ := u.2
    rw [← hzu, show realVecToEuclidean ![12 * (intVecToEuclidean z) 0 -
          5 * (intVecToEuclidean z) 1, (intVecToEuclidean z) 0,
          3 * (intVecToEuclidean z) 0 - (intVecToEuclidean z) 1] =
        intVecToEuclidean ![12 * z 0 - 5 * z 1, z 0, 3 * z 0 - z 1] by ext i; fin_cases i <;> simp]
    exact mem_ex43LiftSemigroup_of_facet_ineqs ![12 * z 0 - 5 * z 1, z 0, 3 * z 0 - z 1]
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)⟩
  map_zero' := Subtype.ext <| by ext i; fin_cases i <;> simp
  map_add' u v := Subtype.ext <| by ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem coe_ex43LiftHom (u : ex43Semigroup) :
    (ex43LiftHom u : E (Fin 3)) =
      realVecToEuclidean ![12 * u.1 0 - 5 * u.1 1, u.1 0, 3 * u.1 0 - u.1 1] := by rfl

/-- `ex43LiftHom : ex43Semigroup →+ ex43LiftSemigroup` is an affine semigroup lift of size `4`. -/
theorem isSemigroupLift_ex43LiftHom :
    IsSemigroupLift ex43Semigroup ex43LiftSemigroup ex43LiftHom := by
  have mk (w : Fin 3 → ℤ) (b : Fin 2 → ℤ)
      (hw : 0 ≤ w 0 ∧ 0 ≤ 6 * w 0 + w 2 ∧ 0 ≤ 2 * w 1 + w 2 ∧ 0 ≤ w 1 + w 2)
      (hp : ∀ x y : ℝ, x * (b 0 : ℝ) + y * (b 1 : ℝ) =
        (12 * x - 5 * y) * (w 0 : ℝ) + x * (w 1 : ℝ) + (3 * x - y) * (w 2 : ℝ)) :
      ∃ b' ∈ dualSemigroup ex43LiftSemigroup, ∀ u : ex43Semigroup,
        ⟪(u : E (Fin 2)), intVecToEuclidean b⟫_ℝ = ⟪(ex43LiftHom u : E (Fin 3)), b'⟫_ℝ :=
    ⟨intVecToEuclidean w, mem_dualSemigroup_ex43LiftSemigroup_of_vec w hw, fun u ↦ by
      have := hp (u.1 0) (u.1 1)
      simp [coe_ex43LiftHom, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three]
      linarith⟩
  refine isSemigroupLift_of_forall_mem_closure isPositiveAffineSemigroup_ex43Semigroup
    isPositiveAffineSemigroup_ex43LiftSemigroup ex43LiftHom closure_ex43DualGenSet fun b hb ↦ ?_
  simp only [ex43DualGenSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact mk ![1, 6, -6] _ (by decide) fun _ _ ↦ by norm_num; ring
  · exact mk ![1, 0, 0] _ (by decide) fun _ _ ↦ by norm_num; ring
  · exact mk ![0, 1, 0] _ (by decide) fun _ _ ↦ by norm_num
  · exact mk ![0, 0, 1] _ (by decide) fun _ _ ↦ by norm_num; ring
  · exact mk ![0, -1, 2] _ (by decide) fun _ _ ↦ by norm_num; ring

/-- The minimal lift size of `ex43Semigroup` is at most `4`. -/
theorem minLiftSize_ex43Semigroup_le_four : minLiftSize ex43Semigroup ≤ 4 := by
  simpa [card_minGenSet_ex43LiftSemigroup] using
    minLiftSize_le_of_isSemigroupLift isSemigroupLift_ex43LiftHom

end LiftExamples

/-! ### 3. Linear Slice Representation of Lifts of Normal Semigroups and Non-Converse -/

section LinearSliceTheorem
variable {n m : ℕ}

/-- Real linear subspace `span_ℝ(ι(Γ)) ⊆ ℝᵐ` spanned by the image of a semigroup homomorphism. -/
noncomputable def liftSpan {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))}
    (ι : Γ →+ Γ') : Submodule ℝ (E (Fin m)) :=
  Submodule.span ℝ (Set.range fun x : Γ ↦ (ι x : E (Fin m)))
lemma liftSpan_def {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))} (ι : Γ →+ Γ') :
    liftSpan ι = Submodule.span ℝ (Set.range fun x : Γ ↦ (ι x : E (Fin m))) := by rfl
@[simp, grind =] lemma mem_liftSpan_iff {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'} {y : E (Fin m)} :
    y ∈ liftSpan ι ↔ y ∈ Submodule.span ℝ (Set.range fun x : Γ ↦ (ι x : E (Fin m))) := by rfl

private lemma exists_linearExtension_to_latticeSpan {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} (hΓ : IsAffineSemigroup Γ) (ι : Γ →+ Γ') :
    ∃ F : latticeSpan (diffLattice Γ) →ₗ[ℝ] E (Fin m),
      (∀ x : Γ, F ⟨x.1, Submodule.subset_span (AddSubgroup.subset_closure x.2)⟩ =
        (ι x : E (Fin m))) ∧ LinearMap.range F = liftSpan ι := by
  classical
  choose a ha b hb hab using fun z : diffLattice Γ ↦ mem_diffLattice_iff.mp z.2
  have hwd : ∀ (z : diffLattice Γ) {x₁ x₂ : E (Fin n)} (hx₁ : x₁ ∈ Γ) (hx₂ : x₂ ∈ Γ),
      z.1 = x₁ - x₂ → (ι ⟨a z, ha z⟩ : E (Fin m)) - (ι ⟨b z, hb z⟩ : E (Fin m)) =
        (ι ⟨x₁, hx₁⟩ : E (Fin m)) - (ι ⟨x₂, hx₂⟩ : E (Fin m)) := fun z _ _ hx₁ hx₂ hz ↦ by
    have heq : (⟨a z, ha z⟩ : Γ) + ⟨_, hx₂⟩ = ⟨_, hx₁⟩ + ⟨b z, hb z⟩ :=
      Subtype.ext (sub_eq_sub_iff_add_eq_add.mp ((hab z).symm.trans hz))
    have hι := congrArg (fun u : Γ' ↦ (u : E (Fin m))) (congrArg ι heq)
    simp only [map_add, AddSubmonoid.coe_add] at hι; exact sub_eq_sub_iff_add_eq_add.mpr hι
  let fZ : diffLattice Γ →+ E (Fin m) :=
    { toFun := fun z ↦ (ι ⟨a z, ha z⟩ : E (Fin m)) - (ι ⟨b z, hb z⟩ : E (Fin m))
      map_zero' := by rw [hwd 0 Γ.zero_mem Γ.zero_mem (sub_self 0).symm, sub_self]
      map_add' := fun z₁ z₂ ↦ by
        rw [hwd (z₁ + z₂) (Γ.add_mem (ha z₁) (ha z₂)) (Γ.add_mem (hb z₁) (hb z₂))
            (by change z₁.1 + z₂.1 = _; rw [hab z₁, hab z₂]; abel),
          show (⟨a z₁ + a z₂, Γ.add_mem (ha z₁) (ha z₂)⟩ : Γ) = ⟨a z₁, ha z₁⟩ + ⟨a z₂, ha z₂⟩
            from rfl, map_add, AddSubmonoid.coe_add,
          show (⟨b z₁ + b z₂, Γ.add_mem (hb z₁) (hb z₂)⟩ : Γ) = ⟨b z₁, hb z₁⟩ + ⟨b z₂, hb z₂⟩
            from rfl, map_add, AddSubmonoid.coe_add]; abel }
  have hfZ_mem : ∀ z : diffLattice Γ, fZ z ∈ liftSpan ι := fun z ↦
    sub_mem (Submodule.subset_span ⟨⟨a z, ha z⟩, rfl⟩) (Submodule.subset_span ⟨⟨b z, hb z⟩, rfl⟩)
  have hfZ : ∀ x : Γ, fZ ⟨x.1, AddSubgroup.subset_closure x.2⟩ = (ι x : E (Fin m)) := fun x ↦ by
    change (ι ⟨a _, ha _⟩ : E (Fin m)) - (ι ⟨b _, hb _⟩ : E (Fin m)) = (ι x : E (Fin m))
    rw [hwd ⟨x.1, AddSubgroup.subset_closure x.2⟩ x.2 Γ.zero_mem (sub_zero x.1).symm,
      show (⟨0, Γ.zero_mem⟩ : Γ) = 0 from rfl, map_zero, AddSubmonoid.coe_zero, sub_zero]
  obtain ⟨v, hv⟩ := hΓ.2.exists_isLatticeBasis
  let cB := Module.Basis.span hv.1
  let eW := LinearEquiv.ofEq (latticeSpan (diffLattice Γ)) _ hv.latticeSpan_eq
  let F : latticeSpan (diffLattice Γ) →ₗ[ℝ] E (Fin m) :=
    (cB.constr ℝ fun i ↦ fZ ⟨v i, hv.apply_mem i⟩).comp eW.toLinearMap
  have hF_eval : ∀ x : Γ,
      F ⟨x.1, Submodule.subset_span (AddSubgroup.subset_closure x.2)⟩ = (ι x : E (Fin m)) := by
    intro x; obtain ⟨c, hc⟩ := (hv.2 x.1).mp (AddSubgroup.subset_closure x.2)
    have hxB : eW ⟨x.1, Submodule.subset_span (AddSubgroup.subset_closure x.2)⟩ =
        ∑ i, (c i : ℝ) • cB i := Subtype.ext <| by
      change x.1 = (Submodule.span ℝ (Set.range v)).subtype (∑ i, (c i : ℝ) • cB i)
      rw [map_sum, hc]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, Submodule.coe_subtype, Module.Basis.coe_span_apply hv.1 i,
          Int.cast_smul_eq_zsmul]
    have hxZ : (⟨x.1, AddSubgroup.subset_closure x.2⟩ : diffLattice Γ) =
        ∑ i, c i • (⟨v i, hv.apply_mem i⟩ : diffLattice Γ) := Subtype.ext <| by
      change x.1 = (diffLattice Γ).subtype (∑ i, c i • ⟨v i, hv.apply_mem i⟩)
      simpa [map_sum, map_zsmul] using hc
    change (cB.constr ℝ fun i ↦ fZ ⟨v i, hv.apply_mem i⟩) (eW _) = _
    rw [hxB, map_sum, ← hfZ x, hxZ, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Module.Basis.constr_basis, Int.cast_smul_eq_zsmul, map_zsmul]
  refine ⟨F, hF_eval, le_antisymm ?_ (Submodule.span_le.mpr ?_)⟩
  · rintro _ ⟨w, rfl⟩; change (cB.constr ℝ fun i ↦ fZ ⟨v i, hv.apply_mem i⟩) (eW w) ∈ liftSpan ι
    rw [← cB.sum_repr (eW w), map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, Module.Basis.constr_basis]; exact Submodule.smul_mem _ _ (hfZ_mem _)
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.1, Submodule.subset_span (AddSubgroup.subset_closure x.2)⟩, hF_eval x⟩

private lemma inner_liftAdjoint_linearExtension {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} (hΓ : IsAffineSemigroup Γ) (hΓ' : IsAffineSemigroup Γ')
    (ι : Γ →+ Γ') {F : latticeSpan (diffLattice Γ) →ₗ[ℝ] E (Fin m)}
    (hF : ∀ x : Γ, F ⟨x.1, Submodule.subset_span (AddSubgroup.subset_closure x.2)⟩ =
      (ι x : E (Fin m))) (w : latticeSpan (diffLattice Γ)) (y : dualSemigroup Γ') :
    ⟪w.1, (liftAdjoint hΓ hΓ' ι y : E (Fin n))⟫_ℝ = ⟪F w, (y : E (Fin m))⟫_ℝ := by
  have hwΓ : w.1 ∈ Submodule.span ℝ (Γ : Set (E (Fin n))) := latticeSpan_diffLattice Γ ▸ w.2
  exact Submodule.span_induction
    (p := fun u _ ↦ ∀ hu : u ∈ latticeSpan (diffLattice Γ),
      ⟪u, (liftAdjoint hΓ hΓ' ι y : E (Fin n))⟫_ℝ = ⟪F ⟨u, hu⟩, (y : E (Fin m))⟫_ℝ)
    (fun u huΓ hu ↦ by
      have : (⟨u, hu⟩ : latticeSpan (diffLattice Γ)) =
          ⟨u, Submodule.subset_span (AddSubgroup.subset_closure huΓ)⟩ := rfl
      rw [this, hF ⟨u, huΓ⟩, inner_liftAdjoint hΓ hΓ' ι y ⟨u, huΓ⟩])
    (fun _ ↦ by simp [show (⟨0, _⟩ : latticeSpan (diffLattice Γ)) = 0 from rfl])
    (fun u₁ u₂ hu₁ hu₂ ih₁ ih₂ hu ↦ by
      have hu₁W : u₁ ∈ latticeSpan (diffLattice Γ) := latticeSpan_diffLattice Γ ▸ hu₁
      have hu₂W : u₂ ∈ latticeSpan (diffLattice Γ) := latticeSpan_diffLattice Γ ▸ hu₂
      rw [inner_add_left, ih₁ hu₁W, ih₂ hu₂W,
        show (⟨u₁ + u₂, hu⟩ : latticeSpan (diffLattice Γ)) = ⟨u₁, hu₁W⟩ + ⟨u₂, hu₂W⟩ from rfl,
        map_add, inner_add_left])
    (fun r u hu₀ ih hu ↦ by
      have huW : u ∈ latticeSpan (diffLattice Γ) := latticeSpan_diffLattice Γ ▸ hu₀
      rw [inner_smul_left, RCLike.conj_to_real, ih huW,
        show (⟨r • u, hu⟩ : latticeSpan (diffLattice Γ)) = r • ⟨u, huW⟩ from rfl,
        map_smul, inner_smul_left, RCLike.conj_to_real])
    hwΓ w.2

private lemma injective_linearExtension {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'} (h : IsSemigroupLift Γ Γ' ι)
    {F : latticeSpan (diffLattice Γ) →ₗ[ℝ] E (Fin m)}
    (hF : ∀ x : Γ, F ⟨x.1, Submodule.subset_span (AddSubgroup.subset_closure x.2)⟩ =
      (ι x : E (Fin m))) : Injective F := fun w₁ w₂ hFw ↦ by
  let w := w₁ - w₂
  have horth : ∀ b ∈ (dualSemigroup Γ : Set (E (Fin n))), ⟪w.1, b⟫_ℝ = 0 := fun b hb ↦ by
    obtain ⟨y, hy⟩ := (isSemigroupLift_iff_surjective_liftAdjoint h.1 h.2.1 ι).mp h ⟨b, hb⟩
    rw [← show (liftAdjoint h.1.1 h.2.1.1 ι y : E (Fin n)) = b from congrArg Subtype.val hy,
      inner_liftAdjoint_linearExtension h.1.1 h.2.1.1 ι hF w y, map_sub, hFw, sub_self,
      inner_zero_left]
  have hmem : w.1 ∈ Submodule.span ℝ (dualSemigroup Γ : Set (E (Fin n))) := by
    rw [← latticeSpan_diffLattice (dualSemigroup Γ), diffLattice_dualSemigroup h.1,
      h.1.1.2.latticeSpan_dualLattice]
    exact w.2
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp (inner_eq_zero_of_mem_span horth hmem)))

/-- If `Γ'` is a lift of a normal positive affine semigroup `Γ` via `ι`, then `ι` induces an
additive isomorphism `Γ ≃+ ↥(Γ' ⊓ (liftSpan ι).toAddSubmonoid)`. -/
noncomputable def IsSemigroupLift.equivInfLiftSpan {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'} (h : IsSemigroupLift Γ Γ' ι)
    (hN : IsNormalSemigroup Γ) : Γ ≃+ ↥(Γ' ⊓ (liftSpan ι).toAddSubmonoid) :=
  let toSlice : Γ →+ ↥(Γ' ⊓ (liftSpan ι).toAddSubmonoid) :=
    { toFun := fun x ↦ ⟨(ι x : E (Fin m)), (ι x).2, Submodule.subset_span ⟨x, rfl⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  AddEquiv.ofBijective toSlice
    ⟨fun x₁ x₂ hxy ↦ h.injective (Subtype.ext (congrArg (Subtype.val :
       ↥(Γ' ⊓ (liftSpan ι).toAddSubmonoid) → E (Fin m)) hxy)),
     fun ⟨y, hyΓ', hyL⟩ ↦ by
      obtain ⟨F, hF, hFrange⟩ := exists_linearExtension_to_latticeSpan h.1.1 ι
      obtain ⟨w, rfl⟩ : y ∈ LinearMap.range F := hFrange.symm ▸ hyL
      have hpair : ∀ b ∈ dualSemigroup Γ, ∃ n₀ : ℕ, ⟪w.1, b⟫_ℝ = (n₀ : ℝ) := fun b hb ↦ by
        obtain ⟨y', hy'⟩ := (isSemigroupLift_iff_surjective_liftAdjoint h.1 h.2.1 ι).mp h ⟨b, hb⟩
        rw [← show (liftAdjoint h.1.1 h.2.1.1 ι y' : E (Fin n)) = b from congrArg Subtype.val hy',
          inner_liftAdjoint_linearExtension h.1.1 h.2.1.1 ι hF w y']
        exact ⟨⌊⟪F w, y'.1⟫_ℝ⌋₊, (coe_natFloor_inner_dualSemigroup y' ⟨F w, hyΓ'⟩).symm⟩
      have hw_dd : w.1 ∈ dualSemigroup (dualSemigroup Γ) := by
        rw [mem_dualSemigroup_iff_forall_mem, mem_dualLattice_iff]
        refine ⟨⟨by rw [diffLattice_dualSemigroup h.1, h.1.1.2.latticeSpan_dualLattice]; exact w.2,
          fun v hv ↦ ?_⟩, fun b hb ↦ ?_⟩
        · induction hv using AddSubgroup.closure_induction with
          | mem b hb => obtain ⟨n₀, hn₀⟩ := hpair b hb; exact ⟨n₀, by exact_mod_cast hn₀⟩
          | zero => exact ⟨0, by simp⟩
          | add _ _ _ _ ih₁ ih₂ =>
            obtain ⟨k₁, hk₁⟩ := ih₁; obtain ⟨k₂, hk₂⟩ := ih₂
            exact ⟨k₁ + k₂, by rw [inner_add_right, hk₁, hk₂, Int.cast_add]⟩
          | neg _ _ ih =>
            obtain ⟨k, hk⟩ := ih; exact ⟨-k, by rw [inner_neg_right, hk, Int.cast_neg]⟩
        · obtain ⟨n₀, hn₀⟩ := hpair b hb; rw [real_inner_comm, hn₀]; exact Nat.cast_nonneg n₀
      rw [dualSemigroup_dualSemigroup_of_isNormal h.1 hN] at hw_dd
      exact ⟨⟨w.1, hw_dd⟩, Subtype.ext (hF ⟨w.1, hw_dd⟩).symm⟩⟩

@[simp, grind =] theorem IsSemigroupLift.coe_equivInfLiftSpan {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'} (h : IsSemigroupLift Γ Γ' ι)
    (hN : IsNormalSemigroup Γ) (x : Γ) :
    (h.equivInfLiftSpan hN x : E (Fin m)) = (ι x : E (Fin m)) := by
  simp only [IsSemigroupLift.equivInfLiftSpan]; rfl

/-- For any affine semigroup lift `ι : Γ →+ Γ'`, the real cone of the linear slice
`Γ' ⊓ (liftSpan ι)` equals `realCone Γ' ⊓ liftSpan ι`. -/
theorem IsSemigroupLift.realCone_inf_liftSpan {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'} (h : IsSemigroupLift Γ Γ' ι) :
    realCone (Γ' ⊓ (liftSpan ι).toAddSubmonoid) =
      realCone Γ' ⊓ PointedCone.ofSubmodule (liftSpan ι) := by
  refine le_antisymm (le_inf (Submodule.span_mono inf_le_left)
    (Submodule.span_le.mpr fun _ hx ↦ hx.2)) fun y ⟨hy_cone, hy_L⟩ ↦ ?_
  obtain ⟨F, hF, hFrange⟩ := exists_linearExtension_to_latticeSpan h.1.1 ι
  obtain ⟨w, rfl⟩ : y ∈ LinearMap.range F := hFrange.symm ▸ hy_L
  have hw_rc : w.1 ∈ realCone Γ := by
    rw [← realCone_semigroupNormalization, ← dualSemigroup_dualSemigroup h.1,
      realCone_dualSemigroup h.1.dualSemigroup, mem_dualCone_iff]
    refine ⟨by rw [diffLattice_dualSemigroup h.1, h.1.1.2.latticeSpan_dualLattice]; exact w.2, ?_⟩
    have hdu : w.1 ∈ ambientDualCone (realCone (dualSemigroup Γ)) := by
      rw [realCone_def, mem_ambientDualCone_hull_iff]; intro b hb
      obtain ⟨y', hy'⟩ := (isSemigroupLift_iff_surjective_liftAdjoint h.1 h.2.1 ι).mp h ⟨b, hb⟩
      rw [real_inner_comm, ← show (liftAdjoint h.1.1 h.2.1.1 ι y' : E (Fin n)) = b from
        congrArg Subtype.val hy', inner_liftAdjoint_linearExtension h.1.1 h.2.1.1 ι hF w y']
      exact (mem_dualSemigroup_iff.mp y'.2).2 (F w) hy_cone
    exact fun z hz ↦ hdu z hz
  exact Submodule.span_induction
    (p := fun u _ ↦ ∀ hu : u ∈ latticeSpan (diffLattice Γ),
      F ⟨u, hu⟩ ∈ realCone (Γ' ⊓ (liftSpan ι).toAddSubmonoid))
    (fun u huΓ hu ↦ by
      have : (⟨u, hu⟩ : latticeSpan (diffLattice Γ)) =
          ⟨u, Submodule.subset_span (AddSubgroup.subset_closure huΓ)⟩ := rfl
      rw [this, hF ⟨u, huΓ⟩]
      exact PointedCone.subset_hull ⟨(ι ⟨u, huΓ⟩).2, Submodule.subset_span ⟨⟨u, huΓ⟩, rfl⟩⟩)
    (fun _ ↦ by simp [show (⟨0, _⟩ : latticeSpan (diffLattice Γ)) = 0 from rfl])
    (fun u₁ u₂ hu₁ hu₂ ih₁ ih₂ hu ↦ by
      have hu₁W : u₁ ∈ latticeSpan (diffLattice Γ) := span_realCone Γ ▸ Submodule.subset_span hu₁
      have hu₂W : u₂ ∈ latticeSpan (diffLattice Γ) := span_realCone Γ ▸ Submodule.subset_span hu₂
      rw [show (⟨u₁ + u₂, hu⟩ : latticeSpan (diffLattice Γ)) = ⟨u₁, hu₁W⟩ + ⟨u₂, hu₂W⟩ from rfl,
        map_add]
      exact add_mem (ih₁ hu₁W) (ih₂ hu₂W))
    (fun c u hu₀ ih hu ↦ by
      have huW : u ∈ latticeSpan (diffLattice Γ) := span_realCone Γ ▸ Submodule.subset_span hu₀
      have hsc : (⟨c • u, hu⟩ : latticeSpan (diffLattice Γ)) = (c : ℝ) • ⟨u, huW⟩ := rfl
      rw [hsc, map_smul]; exact PointedCone.smul_mem _ c.2 (ih huW))
    hw_rc w.2

/-- If `Γ'` is a lift of a normal positive affine semigroup `Γ`, then there exists a linear
subspace `L ⊆ ℝᵐ` such that `Γ ≃+ ↥(Γ' ⊓ L.toAddSubmonoid)` and
`realCone (Γ' ⊓ L.toAddSubmonoid) = realCone Γ' ⊓ PointedCone.ofSubmodule L`. -/
theorem IsSemigroupLift.exists_submodule_equiv_inf_and_realCone_eq
    {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'}
    (h : IsSemigroupLift Γ Γ' ι) (hN : IsNormalSemigroup Γ) :
    ∃ L : Submodule ℝ (E (Fin m)),
      Nonempty (Γ ≃+ ↥(Γ' ⊓ L.toAddSubmonoid)) ∧
        realCone (Γ' ⊓ L.toAddSubmonoid) = realCone Γ' ⊓ PointedCone.ofSubmodule L :=
  ⟨liftSpan ι, ⟨h.equivInfLiftSpan hN⟩, h.realCone_inf_liftSpan⟩

/-- The image of `ex43LiftHom` spans the plane in `ℝ³` generated by `(12, 1, 3)` and `(5, 0, 1)`. -/
theorem liftSpan_ex43LiftHom : liftSpan ex43LiftHom =
    Submodule.span ℝ {intVecToEuclidean ![12, 1, 3], intVecToEuclidean ![5, 0, 1]} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨u, rfl⟩; dsimp only
    rw [coe_ex43LiftHom, show realVecToEuclidean ![12 * u.1 0 - 5 * u.1 1, u.1 0,
          3 * u.1 0 - u.1 1] = u.1 0 • intVecToEuclidean ![12, 1, 3] -
            u.1 1 • intVecToEuclidean ![5, 0, 1] by ext i; fin_cases i <;> simp <;> ring]
    exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  · have hu0 : intVecToEuclidean ![12, 1, 3] ∈ liftSpan ex43LiftHom :=
      Submodule.subset_span ⟨⟨intVecToEuclidean ![1, 0], ⟨![1, 0], rfl, by decide, by decide⟩⟩,
        by ext i; fin_cases i <;> norm_num⟩
    have hu1 : intVecToEuclidean ![7, 1, 2] ∈ liftSpan ex43LiftHom :=
      Submodule.subset_span ⟨⟨intVecToEuclidean ![1, 1], ⟨![1, 1], rfl, by decide, by decide⟩⟩,
        by ext i; fin_cases i <;> norm_num⟩
    rintro v (rfl | rfl)
    · exact hu0
    · rw [show intVecToEuclidean ![5, 0, 1] = intVecToEuclidean ![12, 1, 3] -
          intVecToEuclidean ![7, 1, 2] by ext i; fin_cases i <;> norm_num]
      exact sub_mem hu0 hu1

/-- Every lift `Γ' ⊆ ℝ²` of `ex43Semigroup` in ambient dimension `2` has minimal generating set
cardinality `5` (no planar lift of `ex43Semigroup` has fewer than `5` generators). -/
theorem card_minGenSet_eq_five_of_isSemigroupLift_ex43Semigroup
    {Γ' : AddSubmonoid (E (Fin 2))} {ι : ex43Semigroup →+ Γ'}
    (h : IsSemigroupLift ex43Semigroup Γ' ι) : (minGenSet Γ').card = 5 := by
  obtain ⟨F, hF, hFrange⟩ := exists_linearExtension_to_latticeSpan h.1.1 ι
  have htopW : latticeSpan (diffLattice ex43Semigroup) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [diffLattice_ex43Semigroup, show v = v 0 • intVecToEuclidean ![1, 0] +
        v 1 • intVecToEuclidean ![0, 1] by ext i; fin_cases i <;> simp]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨![1, 0], rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨![0, 1], rfl⟩))
  let eTop : E (Fin 2) ≃ₗ[ℝ] latticeSpan (diffLattice ex43Semigroup) :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ _ htopW.symm)
  have hsurj : Surjective (F.comp eTop.toLinearMap) :=
    LinearMap.surjective_of_injective ((injective_linearExtension h hF).comp eTop.injective)
  have hLtop : liftSpan ι = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨u, rfl⟩ := hsurj y; rw [← hFrange]; exact ⟨eTop u, rfl⟩
  let eSlice : ↥(Γ' ⊓ (liftSpan ι).toAddSubmonoid) ≃+ Γ' :=
    { toFun := fun x ↦ ⟨x.1, x.2.1⟩, invFun := fun x ↦ ⟨x.1, x.2, hLtop.symm ▸ Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  rw [← card_minGenSet_eq_of_addEquiv h.1 h.2.1
    ((h.equivInfLiftSpan isNormalSemigroup_ex43Semigroup).trans eSlice),
    card_minGenSet_ex43Semigroup]

/-- One-dimensional linear subspace `ℝ ∙ (2, 3) ⊆ ℝ²` witnessing failure of the converse to the
linear slice theorem. -/
noncomputable def nonConverseSubspace : Submodule ℝ (E (Fin 2)) := ℝ ∙ intVecToEuclidean ![2, 3]

/-- Ray semigroup `ℤ₊² ∩ (ℝ ∙ (2, 3)) = ℤ₊ ∙ (2, 3)` in `ℝ²`. -/
noncomputable def nonConverseSemigroup : AddSubmonoid (E (Fin 2)) :=
  ex42LiftSemigroup ⊓ nonConverseSubspace.toAddSubmonoid

/-- `nonConverseSemigroup` equals `AddSubmonoid.closure {(2, 3)}`. -/
theorem nonConverseSemigroup_eq_closure :
    nonConverseSemigroup = AddSubmonoid.closure {intVecToEuclidean ![2, 3]} := by
  refine le_antisymm ?_ (AddSubmonoid.closure_le.mpr ?_)
  · rintro v ⟨⟨z, rfl, hz0, _⟩, hspan⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    have hc0 : c * 2 = (z 0 : ℝ) := by simpa using congrArg (fun x : E (Fin 2) ↦ x 0) hc
    have hc1 : c * 3 = (z 1 : ℝ) := by simpa using congrArg (fun x : E (Fin 2) ↦ x 1) hc
    have hrel : 3 * z 0 = 2 * z 1 := by exact_mod_cast (show 3 * (z 0 : ℝ) = 2 * z 1 by linarith)
    have hv : intVecToEuclidean z = (z 1 - z 0).toNat • intVecToEuclidean ![2, 3] := by
      rw [← map_nsmul]; congr 1; ext i; fin_cases i <;> simp <;> omega
    exact hv ▸ nsmul_mem (AddSubmonoid.subset_closure rfl) _
  · rintro _ rfl; exact ⟨⟨![2, 3], rfl, by decide, by decide⟩, Submodule.mem_span_singleton_self _⟩

/-- Inclusion homomorphism `nonConverseSemigroup →+ ex42LiftSemigroup`. -/
def nonConverseInclusionHom : nonConverseSemigroup →+ ex42LiftSemigroup where
  toFun x := ⟨x.1, x.2.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma nonneg_coord0_of_mem_hull {S : Set (E (Fin 2))} (hS : ∀ u ∈ S, 0 ≤ u 0)
    {v : E (Fin 2)} (hv : v ∈ PointedCone.hull ℝ S) : 0 ≤ v 0 :=
  Submodule.span_induction (p := fun u _ ↦ 0 ≤ u 0) hS (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [PiLp.add_apply]; linarith)
    (fun c u _ hu ↦ by
      change 0 ≤ ((c : ℝ) • u) 0; rw [PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg c.2 hu) hv

private lemma isPositiveAffine_and_normal_nonConverseSemigroup :
    IsPositiveAffineSemigroup nonConverseSemigroup ∧ IsNormalSemigroup nonConverseSemigroup := by
  have hbasis : IsLatticeBasis (diffLattice nonConverseSemigroup) ![intVecToEuclidean ![2, 3]] := by
    refine ⟨Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_, fun x ↦ ?_⟩
    · fin_cases i; simpa using congrArg (fun u : E (Fin 2) ↦ u 0) hc
    · rw [nonConverseSemigroup_eq_closure, diffLattice_closure]
      refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
      · induction hx using AddSubgroup.closure_induction with
        | mem _ h => exact ⟨![1], by rw [Set.mem_singleton_iff.mp h]; simp⟩
        | zero => exact ⟨0, by simp⟩
        | add _ _ _ _ ih₁ ih₂ =>
          obtain ⟨m₁, hm₁⟩ := ih₁; obtain ⟨m₂, hm₂⟩ := ih₂
          exact ⟨m₁ + m₂, by simp [hm₁, hm₂, add_zsmul]⟩
        | neg _ _ ih => obtain ⟨m, hm⟩ := ih; exact ⟨-m, by simp [hm]⟩
      · rw [hm, Fin.sum_univ_one, Matrix.cons_val_zero]
        exact zsmul_mem (AddSubgroup.subset_closure rfl) (m 0)
  have hpos : IsPositiveAffineSemigroup nonConverseSemigroup := by
    classical
    exact ⟨⟨AddSubmonoid.isAddFG_iff.mpr ⟨{intVecToEuclidean ![2, 3]},
      by simpa using nonConverseSemigroup_eq_closure.symm⟩, hbasis.isEuclideanLattice⟩,
      fun x hx hnx ↦ isPositiveAffineSemigroup_ex42LiftSemigroup.2 x hx.1 hnx.1⟩
  refine ⟨hpos, le_antisymm (le_semigroupNormalization _) fun v ⟨hv_lat, hv_cone⟩ ↦ ?_⟩
  rw [nonConverseSemigroup_eq_closure, realCone_closure] at hv_cone
  have hv0 := nonneg_coord0_of_mem_hull (fun _ h ↦ by rw [Set.mem_singleton_iff.mp h]; simp) hv_cone
  obtain ⟨m, rfl⟩ := (hbasis.2 v).mp hv_lat
  have hm0 : 0 ≤ m 0 := by
    have hR : (0 : ℝ) ≤ m 0 * 2 := by simpa [← Int.cast_smul_eq_zsmul ℝ] using hv0
    exact_mod_cast (show (0 : ℝ) ≤ m 0 by linarith)
  rw [nonConverseSemigroup_eq_closure, Fin.sum_univ_one, Matrix.cons_val_zero,
    show m 0 • intVecToEuclidean ![2, 3] = (m 0).toNat • intVecToEuclidean ![2, 3] by
      rw [← map_zsmul, ← map_nsmul]; congr 1; ext i; fin_cases i <;> simp <;> omega]
  exact nsmul_mem (AddSubmonoid.subset_closure rfl) _

/-- The inclusion `nonConverseSemigroup →+ ex42LiftSemigroup` is NOT an affine semigroup lift,
because the generator character `k • (2, 3) ↦ k` cannot extend to `ℤ₊²` (`2 a + 3 b ≠ 1`). -/
theorem not_isSemigroupLift_nonConverseInclusionHom :
    ¬ IsSemigroupLift nonConverseSemigroup ex42LiftSemigroup nonConverseInclusionHom := by
  intro hlift
  have hval : ∀ x : nonConverseSemigroup, ((⌊x.1 1 - x.1 0⌋₊ : ℕ) : ℝ) = x.1 1 - x.1 0 := fun x ↦ by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, x.1 = k • intVecToEuclidean ![2, 3] :=
      AddSubmonoid.closure_induction
        (motive := fun u _ ↦ ∃ k : ℕ, u = k • intVecToEuclidean ![2, 3])
        (fun _ h ↦ ⟨1, by rw [Set.mem_singleton_iff.mp h, one_nsmul]⟩) ⟨0, by simp⟩
        (fun _ _ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by rw [hk₁, hk₂, add_nsmul]⟩)
        (by rw [← nonConverseSemigroup_eq_closure]; exact x.2)
    have hdiff : x.1 1 - x.1 0 = (k : ℝ) := by rw [hk, ← Nat.cast_smul_eq_nsmul ℝ]; simp; ring
    rw [hdiff, Nat.floor_natCast]
  let φ : nonConverseSemigroup →+ ℕ :=
    { toFun := fun x ↦ ⌊x.1 1 - x.1 0⌋₊, map_zero' := by simp
      map_add' := fun x₁ x₂ ↦ Nat.cast_injective (R := ℝ) (by
        rw [Nat.cast_add, hval (x₁ + x₂), hval x₁, hval x₂]; simp; ring) }
  obtain ⟨ψ, hψ⟩ := hlift.2.2 φ
  let g : nonConverseSemigroup := ⟨intVecToEuclidean ![2, 3],
    by rw [nonConverseSemigroup_eq_closure]; exact AddSubmonoid.subset_closure rfl⟩
  let e₀ : ex42LiftSemigroup := ⟨intVecToEuclidean ![1, 0], ⟨![1, 0], rfl, by decide, by decide⟩⟩
  let e₁ : ex42LiftSemigroup := ⟨intVecToEuclidean ![0, 1], ⟨![0, 1], rfl, by decide, by decide⟩⟩
  have hg_eq : nonConverseInclusionHom g = 2 • e₀ + 3 • e₁ := Subtype.ext <| by
    change intVecToEuclidean ![2, 3] = 2 • intVecToEuclidean ![1, 0] + 3 • intVecToEuclidean ![0, 1]
    rw [← map_nsmul, ← map_nsmul, ← map_add]; congr 1; ext i; fin_cases i <;> decide
  have hφg : φ g = 1 := by
    change ⌊(intVecToEuclidean ![2, 3]) 1 - (intVecToEuclidean ![2, 3]) 0⌋₊ = 1; norm_num
  have h1 := DFunLike.congr_fun hψ g
  rw [AddMonoidHom.comp_apply, hg_eq, map_add, map_nsmul, map_nsmul, hφg] at h1
  change 2 * ψ e₀ + 3 * ψ e₁ = 1 at h1; omega

/-- Complete counterexample to the converse of the linear slice theorem: `nonConverseSemigroup`
and `ex42LiftSemigroup` are normal positive affine semigroups with
`nonConverseSemigroup = ex42LiftSemigroup ⊓ nonConverseSubspace` and
`realCone nonConverseSemigroup = realCone ex42LiftSemigroup ⊓ nonConverseSubspace`, yet the
inclusion is not a semigroup lift. -/
theorem linear_slice_converse_counterexample :
    IsPositiveAffineSemigroup nonConverseSemigroup ∧ IsNormalSemigroup nonConverseSemigroup ∧
      IsPositiveAffineSemigroup ex42LiftSemigroup ∧ IsNormalSemigroup ex42LiftSemigroup ∧
      nonConverseSemigroup = ex42LiftSemigroup ⊓ nonConverseSubspace.toAddSubmonoid ∧
      realCone nonConverseSemigroup =
        realCone ex42LiftSemigroup ⊓ PointedCone.ofSubmodule nonConverseSubspace ∧
      ¬ IsSemigroupLift nonConverseSemigroup ex42LiftSemigroup nonConverseInclusionHom := by
  refine ⟨isPositiveAffine_and_normal_nonConverseSemigroup.1,
    isPositiveAffine_and_normal_nonConverseSemigroup.2,
    isPositiveAffineSemigroup_ex42LiftSemigroup, isNormalSemigroup_ex42LiftSemigroup, rfl,
    le_antisymm (le_inf (Submodule.span_mono inf_le_left)
      (Submodule.span_le.mpr fun _ hx ↦ hx.2)) fun y ⟨hy_cone, hy_L⟩ ↦ ?_,
    not_isSemigroupLift_nonConverseInclusionHom⟩
  rw [ex42LiftSemigroup_eq_closure, realCone_closure] at hy_cone
  have hy0 := nonneg_coord0_of_mem_hull (by rintro _ (rfl | rfl) <;> simp) hy_cone
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_L
  have hc2 : 0 ≤ c * 2 := by simpa using hy0
  rw [nonConverseSemigroup_eq_closure, realCone_closure]
  exact PointedCone.smul_mem _ (by linarith) (PointedCone.subset_hull rfl)

end LinearSliceTheorem

/-! ### 4. Equivalence of Integer Linear Programs under Semigroup Lifts -/

section IntegerLinearProgramming
variable {r n m : ℕ}

/-- Objective-value set `{cᵀ x | x ∈ ℤⁿ, A x ≥ 0, dᵀ x = e}` of a matrix-form ILP. -/
def ilpMatrixObjectiveSet (A : Matrix (Fin r) (Fin n) ℤ) (cVec dVec : Fin n → ℤ) (e : ℤ) :
    Set ℤ :=
  {v : ℤ | ∃ x : Fin n → ℤ, (∀ i : Fin r, 0 ≤ (A *ᵥ x) i) ∧ dVec ⬝ᵥ x = e ∧ cVec ⬝ᵥ x = v}
lemma ilpMatrixObjectiveSet_def (A : Matrix (Fin r) (Fin n) ℤ) (cVec dVec : Fin n → ℤ) (e : ℤ) :
    ilpMatrixObjectiveSet A cVec dVec e = {v : ℤ | ∃ x : Fin n → ℤ,
      (∀ i : Fin r, 0 ≤ (A *ᵥ x) i) ∧ dVec ⬝ᵥ x = e ∧ cVec ⬝ᵥ x = v} := by rfl
@[simp, grind =] lemma mem_ilpMatrixObjectiveSet_iff {A : Matrix (Fin r) (Fin n) ℤ}
    {cVec dVec : Fin n → ℤ} {e v : ℤ} : v ∈ ilpMatrixObjectiveSet A cVec dVec e ↔
      ∃ x : Fin n → ℤ, (∀ i : Fin r, 0 ≤ (A *ᵥ x) i) ∧ dVec ⬝ᵥ x = e ∧ cVec ⬝ᵥ x = v := by rfl

/-- Objective-value set `{∑ i, cᵢ ⟨aᵢ, x⟩ | x ∈ Γ*, ∑ i, dᵢ ⟨aᵢ, x⟩ = e}` of a dual-semigroup
integer linear program. -/
def ilpObjectiveSet (Γ : AddSubmonoid (E (Fin n))) (a : Fin r → Γ) (c d : Fin r → ℤ) (e : ℤ) :
    Set ℤ :=
  {v : ℤ | ∃ x ∈ dualSemigroup Γ, (∑ i, (d i : ℝ) * ⟪(a i : E (Fin n)), x⟫_ℝ = (e : ℝ)) ∧
    (∑ i, (c i : ℝ) * ⟪(a i : E (Fin n)), x⟫_ℝ = (v : ℝ))}
lemma ilpObjectiveSet_def (Γ : AddSubmonoid (E (Fin n))) (a : Fin r → Γ) (c d : Fin r → ℤ)
    (e : ℤ) : ilpObjectiveSet Γ a c d e = {v : ℤ | ∃ x ∈ dualSemigroup Γ,
      (∑ i, (d i : ℝ) * ⟪(a i : E (Fin n)), x⟫_ℝ = (e : ℝ)) ∧
        (∑ i, (c i : ℝ) * ⟪(a i : E (Fin n)), x⟫_ℝ = (v : ℝ))} := by rfl
@[simp, grind =] lemma mem_ilpObjectiveSet_iff {Γ : AddSubmonoid (E (Fin n))} {a : Fin r → Γ}
    {c d : Fin r → ℤ} {e v : ℤ} : v ∈ ilpObjectiveSet Γ a c d e ↔ ∃ x ∈ dualSemigroup Γ,
      (∑ i, (d i : ℝ) * ⟪(a i : E (Fin n)), x⟫_ℝ = (e : ℝ)) ∧
        (∑ i, (c i : ℝ) * ⟪(a i : E (Fin n)), x⟫_ℝ = (v : ℝ)) := by rfl

/-- Equivalent integer formulation of `ilpObjectiveSet` via `dualSemigroupEquivHom`. -/
theorem mem_ilpObjectiveSet_iff_dualSemigroupEquivHom {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsAffineSemigroup Γ) {a : Fin r → Γ} {c d : Fin r → ℤ} {e v : ℤ} :
    v ∈ ilpObjectiveSet Γ a c d e ↔ ∃ y : dualSemigroup Γ,
      (∑ i, d i * (dualSemigroupEquivHom hΓ y (a i) : ℤ) = e) ∧
        (∑ i, c i * (dualSemigroupEquivHom hΓ y (a i) : ℤ) = v) := by
  have hcast : ∀ (y : dualSemigroup Γ) (coeff : Fin r → ℤ),
      ((∑ i, coeff i * (dualSemigroupEquivHom hΓ y (a i) : ℤ) : ℤ) : ℝ) =
        ∑ i, (coeff i : ℝ) * ⟪(a i : E (Fin n)), (y : E (Fin n))⟫_ℝ := fun y coeff ↦ by
    push_cast; exact Finset.sum_congr rfl fun i _ ↦ by rw [coe_dualSemigroupEquivHom_apply hΓ y]
  rw [mem_ilpObjectiveSet_iff]
  exact ⟨fun ⟨x, hx, hd, hc⟩ ↦ ⟨⟨x, hx⟩, Int.cast_injective ((hcast ⟨x, hx⟩ d).trans hd),
      Int.cast_injective ((hcast ⟨x, hx⟩ c).trans hc)⟩,
    fun ⟨y, hd, hc⟩ ↦ ⟨y.1, y.2, (hcast y d).symm.trans (by rw [hd]),
      (hcast y c).symm.trans (by rw [hc])⟩⟩

/-- When the rows of `A ∈ ℤ^{r × n}` generate `Γ` and `diffLattice Γ = stdLattice n`, rewriting
`cVec = ∑ i, c i • A i` and `dVec = ∑ i, d i • A i` identifies the matrix ILP with the
dual-semigroup ILP on `Γ*`. -/
theorem ilpMatrixObjectiveSet_eq_ilpObjectiveSet (A : Matrix (Fin r) (Fin n) ℤ)
    (Γ : AddSubmonoid (E (Fin n)))
    (hΓ : AddSubmonoid.closure (Set.range fun i : Fin r ↦ intVecToEuclidean (A i)) = Γ)
    (hΛ : diffLattice Γ = stdLattice n) (c d : Fin r → ℤ) (e : ℤ) :
    ilpMatrixObjectiveSet A (∑ i, c i • A i) (∑ i, d i • A i) e = ilpObjectiveSet Γ
      (fun i ↦ ⟨intVecToEuclidean (A i), hΓ ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩⟩) c d e := by
  have hsum_dot : ∀ (coeff : Fin r → ℤ) (x : Fin n → ℤ),
      (((∑ i, coeff i • A i) ⬝ᵥ x : ℤ) : ℝ) =
        ∑ i, (coeff i : ℝ) * ⟪intVecToEuclidean (A i), intVecToEuclidean x⟫_ℝ := fun coeff x ↦ by
    rw [sum_dotProduct, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdot : (coeff i • A i) ⬝ᵥ x = coeff i * (A i ⬝ᵥ x) := by
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    rw [hdot, Int.cast_mul, inner_intVecToEuclidean]
  ext v; rw [mem_ilpMatrixObjectiveSet_iff, mem_ilpObjectiveSet_iff]
  refine ⟨fun ⟨x, hAx, hd, hc⟩ ↦ ⟨intVecToEuclidean x, ?_, (hsum_dot d x).symm.trans (by rw [hd]),
    (hsum_dot c x).symm.trans (by rw [hc])⟩, fun ⟨y, hy, hd, hc⟩ ↦ ?_⟩
  · rw [mem_dualSemigroup_iff, hΛ, dualLattice_stdLattice, ← hΓ, realCone_closure,
      mem_ambientDualCone_hull_iff]
    refine ⟨⟨x, rfl⟩, ?_⟩; rintro _ ⟨i, rfl⟩; rw [inner_intVecToEuclidean]
    exact_mod_cast (show 0 ≤ A i ⬝ᵥ x from hAx i)
  · rw [mem_dualSemigroup_iff, hΛ, dualLattice_stdLattice, mem_stdLattice_iff, ← hΓ,
      realCone_closure, mem_ambientDualCone_hull_iff] at hy
    obtain ⟨⟨x, rfl⟩, hcone⟩ := hy
    refine ⟨x, fun i ↦ ?_, Int.cast_injective ((hsum_dot d x).trans hd),
      Int.cast_injective ((hsum_dot c x).trans hc)⟩
    have hi := hcone (intVecToEuclidean (A i)) ⟨i, rfl⟩; rw [inner_intVecToEuclidean] at hi
    exact_mod_cast (show (0 : ℝ) ≤ ((A i ⬝ᵥ x : ℤ) : ℝ) from hi)

/-- When the rows of `A ∈ ℤ^{r × n}` generate `Γ` with `diffLattice Γ = stdLattice n`, any integer
vectors `cVec, dVec ∈ ℤⁿ` admit row-combination coefficients `c, d ∈ ℤʳ` expressing
`ilpMatrixObjectiveSet A cVec dVec e` as `ilpObjectiveSet Γ a c d e`. -/
theorem exists_ilpMatrixObjectiveSet_eq_ilpObjectiveSet (A : Matrix (Fin r) (Fin n) ℤ)
    (Γ : AddSubmonoid (E (Fin n)))
    (hΓ : AddSubmonoid.closure (Set.range fun i : Fin r ↦ intVecToEuclidean (A i)) = Γ)
    (hΛ : diffLattice Γ = stdLattice n) (cVec dVec : Fin n → ℤ) (e : ℤ) :
    ∃ c d : Fin r → ℤ, cVec = ∑ i, c i • A i ∧ dVec = ∑ i, d i • A i ∧
      ilpMatrixObjectiveSet A cVec dVec e = ilpObjectiveSet Γ
        (fun i ↦ ⟨intVecToEuclidean (A i), hΓ ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩⟩) c d e := by
  have hex : ∀ u ∈ AddSubgroup.closure (Set.range fun i : Fin r ↦ intVecToEuclidean (A i)),
      ∃ coeff : Fin r → ℤ, u = ∑ i, coeff i • intVecToEuclidean (A i) := fun u hu ↦ by
    induction hu using AddSubgroup.closure_induction with
    | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁⟩ := ih₁; obtain ⟨c₂, hc₂⟩ := ih₂
      exact ⟨c₁ + c₂, by simp [hc₁, hc₂, add_zsmul, Finset.sum_add_distrib]⟩
    | neg _ _ ih => obtain ⟨c₁, hc₁⟩ := ih; exact ⟨-c₁, by simp [hc₁]⟩
  have hspan : ∀ w : Fin n → ℤ, ∃ coeff : Fin r → ℤ, w = ∑ i, coeff i • A i := fun w ↦ by
    have hw : intVecToEuclidean w ∈
        AddSubgroup.closure (Set.range fun i : Fin r ↦ intVecToEuclidean (A i)) := by
      rw [← diffLattice_closure, hΓ, hΛ]; exact ⟨w, rfl⟩
    obtain ⟨coeff, hcoeff⟩ := hex _ hw
    have hmap : intVecToEuclidean (∑ i, coeff i • A i) =
        ∑ i, coeff i • intVecToEuclidean (A i) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_zsmul _ _ _
    exact ⟨coeff, intVecToEuclidean_injective (hcoeff.trans hmap.symm)⟩
  obtain ⟨c, rfl⟩ := hspan cVec; obtain ⟨d, rfl⟩ := hspan dVec
  exact ⟨c, d, rfl, rfl, ilpMatrixObjectiveSet_eq_ilpObjectiveSet A Γ hΓ hΛ c d e⟩

/-- If `ι : Γ →+ Γ'` is an affine semigroup lift, then the dual-semigroup ILP on `Γ*` and its
lifted ILP on `Γ'*` achieve the exact same set of integer objective values. -/
theorem ilpObjectiveSet_lift_eq {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))}
    {ι : Γ →+ Γ'} (h : IsSemigroupLift Γ Γ' ι) (a : Fin r → Γ) (c d : Fin r → ℤ) (e : ℤ) :
    ilpObjectiveSet Γ a c d e = ilpObjectiveSet Γ' (fun i ↦ ι (a i)) c d e := by
  ext v; rw [mem_ilpObjectiveSet_iff, mem_ilpObjectiveSet_iff]
  refine ⟨fun ⟨x, hx, hd, hc⟩ ↦ ?_, fun ⟨y, hy, hd, hc⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (isSemigroupLift_iff_surjective_liftAdjoint h.1 h.2.1 ι).mp h ⟨x, hx⟩
    have hpair : ∀ i, ⟪(a i : E (Fin n)), x⟫_ℝ = ⟪(ι (a i) : E (Fin m)), y.1⟫_ℝ := fun i ↦ by
      rw [← show (liftAdjoint h.1.1 h.2.1.1 ι y : E (Fin n)) = x from congrArg Subtype.val hy,
        inner_liftAdjoint]
    exact ⟨y.1, y.2, by simpa only [hpair] using hd, by simpa only [hpair] using hc⟩
  · let x := liftAdjoint h.1.1 h.2.1.1 ι ⟨y, hy⟩
    have hpair : ∀ i, ⟪(a i : E (Fin n)), x.1⟫_ℝ = ⟪(ι (a i) : E (Fin m)), y⟫_ℝ := fun i ↦
      inner_liftAdjoint h.1.1 h.2.1.1 ι ⟨y, hy⟩ (a i)
    exact ⟨x.1, x.2, by simpa only [hpair] using hd, by simpa only [hpair] using hc⟩

/-- Under an affine semigroup lift `ι : Γ →+ Γ'`, an integer `s : ℤ` is the minimum objective
value (`IsLeast`) of the ILP on `Γ*` iff it is the minimum objective value of the lifted ILP. -/
theorem isLeast_ilpObjectiveSet_lift_iff {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'} (h : IsSemigroupLift Γ Γ' ι)
    (a : Fin r → Γ) (c d : Fin r → ℤ) (e s : ℤ) :
    IsLeast (ilpObjectiveSet Γ a c d e) s ↔
      IsLeast (ilpObjectiveSet Γ' (fun i ↦ ι (a i)) c d e) s := by
  rw [ilpObjectiveSet_lift_eq h]

/-- Under an affine semigroup lift `ι : Γ →+ Γ'`, the extended-real infima of the original and
lifted ILPs coincide. -/
theorem sInf_ereal_ilpObjectiveSet_lift_eq {Γ : AddSubmonoid (E (Fin n))}
    {Γ' : AddSubmonoid (E (Fin m))} {ι : Γ →+ Γ'} (h : IsSemigroupLift Γ Γ' ι)
    (a : Fin r → Γ) (c d : Fin r → ℤ) (e : ℤ) :
    sInf ((fun z : ℤ ↦ ((z : ℝ) : EReal)) '' ilpObjectiveSet Γ a c d e) =
      sInf ((fun z : ℤ ↦ ((z : ℝ) : EReal)) ''
        ilpObjectiveSet Γ' (fun i ↦ ι (a i)) c d e) := by
  rw [ilpObjectiveSet_lift_eq h]

/-- Whenever `s : ℤ` is the least element of a set `S : Set ℤ`, its extended-real infimum equals
`((s : ℝ) : EReal)`. -/
theorem sInf_ereal_eq_of_isLeast {S : Set ℤ} {s : ℤ} (hs : IsLeast S s) :
    sInf ((fun z : ℤ ↦ ((z : ℝ) : EReal)) '' S) = ((s : ℝ) : EReal) :=
  le_antisymm (sInf_le ⟨s, hs.1, rfl⟩) <| le_sInf <| by
    rintro _ ⟨z, hz, rfl⟩; exact EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr (hs.2 hz))

end IntegerLinearProgramming

end Papers.arxiv_2407_14764
