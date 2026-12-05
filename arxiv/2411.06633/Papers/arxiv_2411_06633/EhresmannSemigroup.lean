module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Matthias Fresacher, P.A. Azeef
   Muhammed, Timothy Stokes, "Categorical representation of DRC-semigroups", arXiv:2411.06633,
   https://arxiv.org/abs/2411.06633, DOI: https://doi.org/10.1016/j.jalgebra.2025.11.006.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Defs.Lattice
public import Papers.arxiv_2411_06633.Correspondence

/-!
# Ehresmann Semigroups

Formalization of `\label{subsect:E}` (`EhresmannSemigroup`) from `DRC.tex`: equivalence of left
and right projection commutativity, the 4-way commuting-projection characterization
`\label{prop:pqqp}` and its meet / $\mathcal{F}$-triviality corollary `\label{cor:pqqp}`, the
meet-semilattice `instSemilatticeInfProjEhresmann` and subsemigroup `projSubsemigroup` of
projections, collapse of `ChainCat (Proj S)` to the discrete biordered poset category
`DiscretePosetCat (Proj S)`, collapse of `projE`/`projE1`/`projE2` and
`projFFinal`/`projF1`/`projF2` with the double-restriction identity `\eqref{eq:lamrhoE}`,
commutativity of `leql` and `leqr` under relation composition (`ehresmann_leql_comp_leqr_eq`),
Lawson's natural partial order `ehresmannLE` and two-sided restriction factorization, simplified
product `ehresmann_cpcMul_eq_comp`, and a nontrivial 3-element non-restriction witness
`ThreeElemEhresmann`.

## Main declarations

- **Ehresmann semigroups and commuting projections**: `d_mul_d_comm_iff_r_mul_r_comm`,
  `d_mul_d_comm_iff_proj_mul_comm`, `EhresmannSemigroup`, `EhresmannSemigroup.ext`,
  `EhresmannSemigroup.ext_of_drc`, `EhresmannSemigroup.r_mul_r_comm`,
  `EhresmannSemigroup.proj_mul_comm`, `EhresmannSemigroup.instMulOpposite`.
- **Commuting projection pairs (`prop:pqqp`, `cor:pqqp`)**: `proj_comm_tfae`,
  `proj_comm_iff_theta_delta_eq`, `proj_comm_iff_all_eq`, `mul_mem_projSet_of_comm`,
  `isGLB_proj_mul_of_comm`, `projF_iff_eq_of_comm`.
- **Meet-semilattice and chain-category collapse**: `instMinProjEhresmann`,
  `instSemilatticeInfProjEhresmann`, `projSubsemigroup`, `ehresmann_projF_iff`,
  `ehresmann_chainOf_surjective`, `DiscretePosetCat`, `DiscretePosetCat.instBiorderedCat`,
  `ehresmannChainCatEquiv`.
- **Chained-category simplifications and Lawson order**: `ehresmann_projE_eq_projE1`,
  `ehresmann_projE_eq_projE2`, `ehresmann_projFFinal_eq_projF1`,
  `ehresmann_projFFinal_eq_projF2`, `ehresmann_double_restrict_eq`,
  `ehresmann_leql_comp_leqr_eq`, `ehresmannLE`, `ehresmannPartialOrder`,
  `ehresmannLE_iff_eq_mul`, `ehresmannLE_eq_rightRestrict_leftRestrict`,
  `ehresmannLE_eq_leftRestrict_rightRestrict`, `ehresmann_cpcMul_eq_comp`.
- **Witness**: `ThreeElemEhresmann`, `ThreeElemEhresmann.instEhresmannSemigroup`,
  `ThreeElemEhresmann.exists_leql_not_leqr`.

## Source correspondence

- `DRC.tex`, Subsection `\label{subsect:E}` (lines 3272–3371):
  - Equivalence of $D$- and $R$-commutativity and definition of Ehresmann semigroups
    (lines 3276–3280): `d_mul_d_comm_iff_r_mul_r_comm`, `d_mul_d_comm_iff_proj_mul_comm`,
    `EhresmannSemigroup`, `EhresmannSemigroup.r_mul_r_comm`.
  - `\label{prop:pqqp}` (`\label{pqqp1}`–`\label{pqqp4}`, lines 3284–3303): `proj_comm_tfae`,
    `proj_comm_iff_theta_delta_eq`, `proj_comm_iff_all_eq`.
  - `\label{cor:pqqp}` (`\label{pqqp5}`–`\label{pqqp6}`, lines 3307–3319):
    `mul_mem_projSet_of_comm`, `isGLB_proj_mul_of_comm`, `projF_iff_eq_of_comm`.
  - Semilattice, subsemigroup, trivial $\mathcal{F}$, and chain category collapse
    (lines 3322–3323): `instSemilatticeInfProjEhresmann`, `projSubsemigroup`,
    `ehresmann_projF_iff`, `ehresmann_chainOf_surjective`, `DiscretePosetCat`,
    `ehresmannChainCatEquiv`.
  - Double-restriction identity `\eqref{eq:lamrhoE}` (lines 3324–3327):
    `ehresmann_projE_eq_projE1`, `ehresmann_projE_eq_projE2`, `ehresmann_projFFinal_eq_projF1`,
    `ehresmann_projFFinal_eq_projF2`, `ehresmann_double_restrict_eq`.
  - Commutation of $\le_l$ and $\le_r$ (lines 3330–3357): `ehresmann_leql_comp_leqr_eq`.
  - Lawson's order $\le_e$ and restriction formula (lines 3361–3365): `ehresmannLE`,
    `ehresmannPartialOrder`, `ehresmannLE_iff_eq_mul`,
    `ehresmannLE_eq_rightRestrict_leftRestrict`, `ehresmannLE_eq_leftRestrict_rightRestrict`.
  - Simplified product formula (lines 3367–3370): `ehresmann_cpcMul_eq_comp`.

## Formalization Notes

None. All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open CategoryTheory
open ProjectionAlgebra (th de)

universe u v

/-! ### 1. Ehresmann semigroups -/

section EhresmannClass

variable {S : Type u} [DRCSemigroup S]

/-- In any DRC-semigroup, commutativity of all domain projections is equivalent to commutativity
of all range projections. -/
theorem d_mul_d_comm_iff_r_mul_r_comm :
    (∀ a b : S, DRCSemigroup.d a * DRCSemigroup.d b = DRCSemigroup.d b * DRCSemigroup.d a) ↔
      (∀ a b : S, DRCSemigroup.r a * DRCSemigroup.r b = DRCSemigroup.r b * DRCSemigroup.r a) := by
  constructor
  · intro h a b
    simpa only [DRCSemigroup.d_r] using h (DRCSemigroup.r a) (DRCSemigroup.r b)
  · intro h a b
    simpa only [DRCSemigroup.r_d] using h (DRCSemigroup.d a) (DRCSemigroup.d b)

/-- In any DRC-semigroup, commutativity of all domain projections is equivalent to commutativity
of all pairs of projections in `Proj S`. -/
theorem d_mul_d_comm_iff_proj_mul_comm :
    (∀ a b : S, DRCSemigroup.d a * DRCSemigroup.d b = DRCSemigroup.d b * DRCSemigroup.d a) ↔
      (∀ p q : Proj S, p.1 * q.1 = q.1 * p.1) := by
  refine ⟨fun h p q ↦ ?_, fun h a b ↦ ?_⟩
  · rw [← p.2, ← q.2]; exact h p.1 q.1
  · exact h ⟨DRCSemigroup.d a, d_mem_projSet a⟩ ⟨DRCSemigroup.d b, d_mem_projSet b⟩

end EhresmannClass

/-- An Ehresmann semigroup: a DRC-semigroup whose domain projections commute. -/
class EhresmannSemigroup (S : Type u) extends DRCSemigroup S where
  /-- Commutativity of domain projections: `d a * d b = d b * d a`. -/
  d_mul_d_comm : ∀ a b : S, d a * d b = d b * d a

namespace EhresmannSemigroup

/-- Extensionality for `EhresmannSemigroup` structures on the same carrier `S`. -/
@[ext] theorem ext {S : Type u} {e₁ e₂ : EhresmannSemigroup S}
    (hmul : ∀ a b : S, e₁.mul a b = e₂.mul a b)
    (hd : ∀ a : S, e₁.d a = e₂.d a) (hr : ∀ a : S, e₁.r a = e₂.r a) : e₁ = e₂ := by
  have hdrc : e₁.toDRCSemigroup = e₂.toDRCSemigroup := DRCSemigroup.ext hmul hd hr
  cases e₁; cases e₂; dsimp only at hdrc; subst hdrc; rfl

/-- Extensionality for `EhresmannSemigroup` structures sharing a given `DRCSemigroup` instance.
-/
theorem ext_of_drc {S : Type u} [drc : DRCSemigroup S] {e₁ e₂ : EhresmannSemigroup S}
    (h₁ : e₁.toDRCSemigroup = drc := by rfl) (h₂ : e₂.toDRCSemigroup = drc := by rfl) :
    e₁ = e₂ := by
  have hdrc : e₁.toDRCSemigroup = e₂.toDRCSemigroup := h₁.trans h₂.symm
  cases e₁; cases e₂; dsimp only at hdrc; subst hdrc; rfl

section Laws
variable {S : Type u} [EhresmannSemigroup S]

/-- Commutativity of range projections in an Ehresmann semigroup. -/
theorem r_mul_r_comm (a b : S) : DRCSemigroup.r a * DRCSemigroup.r b =
    DRCSemigroup.r b * DRCSemigroup.r a :=
  d_mul_d_comm_iff_r_mul_r_comm.mp d_mul_d_comm a b

/-- Any two projections in an Ehresmann semigroup commute. -/
theorem proj_mul_comm (p q : Proj S) : p.1 * q.1 = q.1 * p.1 :=
  d_mul_d_comm_iff_proj_mul_comm.mp d_mul_d_comm p q

/-- Any two elements of `projSet S` in an Ehresmann semigroup commute. -/
theorem projSet_mul_comm {p q : S} (hp : p ∈ projSet S) (hq : q ∈ projSet S) : p * q = q * p :=
  proj_mul_comm ⟨p, hp⟩ ⟨q, hq⟩

end Laws

/-- Opposite Ehresmann semigroup structure on `Sᵐᵒᵖ`. -/
instance instMulOpposite {S : Type u} [EhresmannSemigroup S] : EhresmannSemigroup Sᵐᵒᵖ where
  d_mul_d_comm x y := congrArg MulOpposite.op (r_mul_r_comm y.unop x.unop)

end EhresmannSemigroup

/-! ### 2. Commuting projection pairs -/

section PropAndCorPqqp

variable {S : Type u} [DRCSemigroup S]

private lemma proj_comm_one_imp_four {p q : Proj S} (hpq : p.1 * q.1 = q.1 * p.1) :
    (drcTheta q p).1 = p.1 * q.1 ∧ (drcTheta p q).1 = p.1 * q.1 ∧
      (drcDelta q p).1 = p.1 * q.1 ∧ (drcDelta p q).1 = p.1 * q.1 ∧
      p.1 * q.1 = q.1 * p.1 := by
  have hdpq : (drcDelta p q).1 = p.1 * q.1 := by
    have h1 : DRCSemigroup.d (p.1 * q.1) = DRCSemigroup.d (p.1 * q.1) * p.1 :=
      (d_proj_mul p.2 q.1).2
    have h2 : DRCSemigroup.d (p.1 * q.1) = DRCSemigroup.d (p.1 * q.1) * q.1 := by
      rw [hpq]; exact (d_proj_mul q.2 p.1).2
    rw [drcDelta_val]
    calc DRCSemigroup.d (p.1 * q.1)
        = DRCSemigroup.d (p.1 * q.1) * q.1 := h2
      _ = (DRCSemigroup.d (p.1 * q.1) * p.1) * q.1 := by rw [← h1]
      _ = DRCSemigroup.d (p.1 * q.1) * (p.1 * q.1) := mul_assoc _ _ _
      _ = p.1 * q.1 := DRCSemigroup.d_mul _
  have hdqp : (drcDelta q p).1 = p.1 * q.1 := by
    rw [drcDelta_val, ← hpq]; exact hdpq
  have htqp : (drcTheta q p).1 = p.1 * q.1 := by
    have h1 : DRCSemigroup.r (p.1 * q.1) = q.1 * DRCSemigroup.r (p.1 * q.1) :=
      (r_mul_proj q.2 p.1).1
    have h2 : DRCSemigroup.r (p.1 * q.1) = p.1 * DRCSemigroup.r (p.1 * q.1) := by
      rw [hpq]; exact (r_mul_proj p.2 q.1).1
    rw [drcTheta_val]
    calc DRCSemigroup.r (p.1 * q.1)
        = p.1 * DRCSemigroup.r (p.1 * q.1) := h2
      _ = p.1 * (q.1 * DRCSemigroup.r (p.1 * q.1)) := by rw [← h1]
      _ = (p.1 * q.1) * DRCSemigroup.r (p.1 * q.1) := (mul_assoc _ _ _).symm
      _ = p.1 * q.1 := DRCSemigroup.mul_r _
  have htpq : (drcTheta p q).1 = p.1 * q.1 := by
    rw [drcTheta_val, ← hpq]; exact htqp
  exact ⟨htqp, htpq, hdqp, hdpq, hpq⟩

private lemma proj_comm_two_imp_one {p q : Proj S}
    (h : drcTheta q p = drcTheta p q ∧ drcDelta q p = drcDelta p q) : p.1 * q.1 = q.1 * p.1 := by
  have htr : DRCSemigroup.r (p.1 * q.1) = DRCSemigroup.r (q.1 * p.1) :=
    congrArg Subtype.val h.1
  have hdd : DRCSemigroup.d (q.1 * p.1) = DRCSemigroup.d (p.1 * q.1) :=
    congrArg Subtype.val h.2
  calc p.1 * q.1
      = DRCSemigroup.d (p.1 * q.1) * DRCSemigroup.r (p.1 * q.1) := (d_mul_r_mul_eq_mul p q).symm
    _ = DRCSemigroup.d (q.1 * p.1) * DRCSemigroup.r (q.1 * p.1) := by rw [htr, hdd]
    _ = q.1 * p.1 := d_mul_r_mul_eq_mul q p

/-- Four-way characterization of commuting projections in a DRC-semigroup. -/
theorem proj_comm_tfae (p q : Proj S) :
    List.TFAE [
      p.1 * q.1 = q.1 * p.1,
      drcTheta q p = drcTheta p q ∧ drcDelta q p = drcDelta p q,
      drcTheta q p = drcTheta p q ∧ drcTheta p q = drcDelta q p ∧ drcDelta q p = drcDelta p q,
      (drcTheta q p).1 = p.1 * q.1 ∧ (drcTheta p q).1 = p.1 * q.1 ∧
        (drcDelta q p).1 = p.1 * q.1 ∧ (drcDelta p q).1 = p.1 * q.1 ∧
        p.1 * q.1 = q.1 * p.1
    ] := by
  refine List.tfae_of_forall (b := p.1 * q.1 = q.1 * p.1) fun x hx ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨proj_comm_two_imp_one, fun h ↦ let t := proj_comm_one_imp_four h
      ⟨Proj.ext (t.1.trans t.2.1.symm), Proj.ext (t.2.2.1.trans t.2.2.2.1.symm)⟩⟩
  · exact ⟨fun h ↦ proj_comm_two_imp_one ⟨h.1, h.2.2⟩,
      fun h ↦ let t := proj_comm_one_imp_four h
        ⟨Proj.ext (t.1.trans t.2.1.symm), Proj.ext (t.2.1.trans t.2.2.1.symm),
          Proj.ext (t.2.2.1.trans t.2.2.2.1.symm)⟩⟩
  · exact ⟨fun h ↦ h.2.2.2.2, proj_comm_one_imp_four⟩

/-- Commuting projections in terms of equality of `drcTheta` and `drcDelta`. -/
theorem proj_comm_iff_theta_delta_eq (p q : Proj S) :
    p.1 * q.1 = q.1 * p.1 ↔ drcTheta q p = drcTheta p q ∧ drcDelta q p = drcDelta p q :=
  (proj_comm_tfae p q).out 1 2

/-- Commuting projections in terms of simultaneous equality of all four projection actions. -/
theorem proj_comm_iff_three_eq (p q : Proj S) :
    p.1 * q.1 = q.1 * p.1 ↔
      drcTheta q p = drcTheta p q ∧ drcTheta p q = drcDelta q p ∧ drcDelta q p = drcDelta p q :=
  (proj_comm_tfae p q).out 1 3

/-- Commuting projections in terms of four-way equality to `p.1 * q.1`. -/
theorem proj_comm_iff_all_eq (p q : Proj S) :
    p.1 * q.1 = q.1 * p.1 ↔
      (drcTheta q p).1 = p.1 * q.1 ∧ (drcTheta p q).1 = p.1 * q.1 ∧
        (drcDelta q p).1 = p.1 * q.1 ∧ (drcDelta p q).1 = p.1 * q.1 ∧
        p.1 * q.1 = q.1 * p.1 :=
  (proj_comm_tfae p q).out 1 4

/-- The product of two commuting projections in a DRC-semigroup is a projection. -/
theorem mul_mem_projSet_of_comm {p q : Proj S} (h : p.1 * q.1 = q.1 * p.1) :
    p.1 * q.1 ∈ projSet S := by
  have ht := ((proj_comm_iff_all_eq p q).mp h).1
  rw [← ht]
  exact (drcTheta q p).2

/-- If two projections commute in a DRC-semigroup, their product `p * q` is their greatest lower
bound in `(Proj S, projPartialOrder S)`. -/
theorem isGLB_proj_mul_of_comm {p q : Proj S} (h : p.1 * q.1 = q.1 * p.1) :
    @IsGLB (Proj S) (projPartialOrder S).toLE {p, q}
      ⟨p.1 * q.1, mul_mem_projSet_of_comm h⟩ := by
  let _ := projPartialOrder S
  let m : Proj S := ⟨p.1 * q.1, mul_mem_projSet_of_comm h⟩
  have hall := (proj_comm_iff_all_eq p q).mp h
  have hmp : m ≤ p := (projLE_iff_mul_left m.2 p.2).mpr (by
    change p.1 * q.1 = (p.1 * q.1) * p.1
    calc p.1 * q.1 = q.1 * p.1 := h
      _ = q.1 * (p.1 * p.1) := by rw [p.mul_self]
      _ = (q.1 * p.1) * p.1 := (mul_assoc _ _ _).symm
      _ = (p.1 * q.1) * p.1 := by rw [← h])
  have hmq : m ≤ q := (projLE_iff_mul_left m.2 q.2).mpr (by
    change p.1 * q.1 = (p.1 * q.1) * q.1
    rw [mul_assoc, q.mul_self])
  refine ⟨?_, ?_⟩
  · rintro r (rfl | rfl) <;> [exact hmp; exact hmq]
  · intro r hr
    have hrp : projLE r.1 p.1 := hr (Or.inl rfl)
    have hrq : projLE r.1 q.1 := hr (Or.inr rfl)
    refine (projLE_iff_mul_both r.2 m.2).mpr ?_
    have hrpq : r.1 = r.1 * p.1 := (projLE_iff_mul_left r.2 p.2).mp hrp
    have hrqq : r.1 = r.1 * q.1 := (projLE_iff_mul_left r.2 q.2).mp hrq
    have hpr : r.1 = p.1 * r.1 := (projLE_iff_mul_right r.2 p.2).mp hrp
    have hqr : r.1 = q.1 * r.1 := (projLE_iff_mul_right r.2 q.2).mp hrq
    exact ⟨by calc r.1 = r.1 * q.1 := hrqq
        _ = (r.1 * p.1) * q.1 := by rw [← hrpq]
        _ = r.1 * (p.1 * q.1) := mul_assoc _ _ _,
      by calc r.1 = q.1 * r.1 := hqr
        _ = q.1 * (p.1 * r.1) := by rw [← hpr]
        _ = (q.1 * p.1) * r.1 := (mul_assoc _ _ _).symm
        _ = (p.1 * q.1) * r.1 := by rw [← h]⟩

/-- For commuting projections in a DRC-semigroup, the relation `projF` reduces to equality. -/
theorem projF_iff_eq_of_comm {p q : Proj S} (h : p.1 * q.1 = q.1 * p.1) :
    @projF (Proj S) (drcProjAlg S) p q ↔ p = q := by
  let _ := drcProjAlg S
  refine ⟨fun hpq ↦ ?_, fun hEq ↦ hEq ▸ projF_refl p⟩
  have h1 : p = drcDelta p q := hpq.1
  have h2 : q = drcTheta q p := hpq.2
  have h3 : drcTheta q p = drcDelta p q := by
    have hall := (proj_comm_iff_all_eq p q).mp h
    exact Proj.ext (hall.1.trans hall.2.2.2.1.symm)
  exact h1.trans (h3.symm.trans h2.symm)

end PropAndCorPqqp

/-! ### 3. Meet-semilattice, subsemigroup, and chain-category collapse -/

section SemilatticeAndCollapse

variable {S : Type u} [EhresmannSemigroup S]

/-- `Min` operation on `Proj S` given by projection multiplication `(p ⊓ q).1 = p.1 * q.1`.
Separated from `SemilatticeInf` so that `p ⊓ q` is globally available on `SmallAlgCat.Obj S`
without creating a `PartialOrder` diamond with `instPartialOrderObj`. -/
@[instance_reducible]
instance instMinProjEhresmann : Min (Proj S) where
  min p q := ⟨p.1 * q.1, mul_mem_projSet_of_comm (EhresmannSemigroup.proj_mul_comm p q)⟩

/-- Underlying element of a meet of projections in an Ehresmann semigroup is `p.1 * q.1`. -/
@[simp, grind =] lemma ehresmann_projInf_val (p q : Proj S) : (p ⊓ q).1 = p.1 * q.1 := rfl

variable (S) in
/-- Meet-semilattice structure on `(Proj S, projPartialOrder S)` in an Ehresmann semigroup.
Marked `@[instance_reducible] def` extending `projPartialOrder S` to avoid a `PartialOrder`
diamond with `instPartialOrderObj`. -/
@[instance_reducible]
def instSemilatticeInfProjEhresmann : SemilatticeInf (Proj S) :=
  { projPartialOrder S with
    inf := (· ⊓ ·)
    inf_le_left := fun p q ↦
      (isGLB_proj_mul_of_comm (EhresmannSemigroup.proj_mul_comm p q)).1 (Or.inl rfl)
    inf_le_right := fun p q ↦
      (isGLB_proj_mul_of_comm (EhresmannSemigroup.proj_mul_comm p q)).1 (Or.inr rfl)
    le_inf := fun p q r hpr hqr ↦
      (isGLB_proj_mul_of_comm (EhresmannSemigroup.proj_mul_comm q r)).2
        (by rintro s (rfl | rfl) <;> assumption) }

variable (S) in
/-- The subsemigroup of projections `projSet S` in an Ehresmann semigroup `S`. -/
def projSubsemigroup : Subsemigroup S where
  carrier := projSet S
  mul_mem' hp hq :=
    mul_mem_projSet_of_comm (p := ⟨_, hp⟩) (q := ⟨_, hq⟩)
      (EhresmannSemigroup.projSet_mul_comm hp hq)

/-- Coercion of `projSubsemigroup S` to `Set S` is `projSet S`. -/
@[simp, grind =] lemma coe_projSubsemigroup : (projSubsemigroup S : Set S) = projSet S := rfl

/-- Membership in `projSubsemigroup S` coincides with `projSet S`. -/
@[simp, grind =] lemma mem_projSubsemigroup_iff {p : S} :
    p ∈ projSubsemigroup S ↔ p ∈ projSet S := Iff.rfl

/-- In an Ehresmann semigroup, `d a * d b` is a projection. -/
theorem ehresmann_d_mul_d_mem_projSet (a b : S) :
    DRCSemigroup.d a * DRCSemigroup.d b ∈ projSet S :=
  mul_mem_projSet_of_comm (p := ⟨_, d_mem_projSet a⟩) (q := ⟨_, d_mem_projSet b⟩)
    (EhresmannSemigroup.d_mul_d_comm a b)

/-- In an Ehresmann semigroup, `r a * r b` is a projection. -/
theorem ehresmann_r_mul_r_mem_projSet (a b : S) :
    DRCSemigroup.r a * DRCSemigroup.r b ∈ projSet S :=
  mul_mem_projSet_of_comm (p := ⟨_, r_mem_projSet a⟩) (q := ⟨_, r_mem_projSet b⟩)
    (EhresmannSemigroup.r_mul_r_comm a b)

/-- In an Ehresmann semigroup, `projF` on `drcProjAlg S` coincides with equality. -/
theorem ehresmann_projF_iff (p q : Proj S) :
    @projF (Proj S) (drcProjAlg S) p q ↔ p = q :=
  projF_iff_eq_of_comm (EhresmannSemigroup.proj_mul_comm p q)

private lemma chainRel_singleton_of_projF_eq {P : Type u} [ProjectionAlgebra P]
    (hF : ∀ p q : P, projF p q → p = q) (a : PathCat P) :
    ChainRel a (PathCat.singleton a.head) := by
  rcases a with ⟨p, ps, hc⟩
  induction ps generalizing p with
  | nil => exact ChainRel.refl _
  | cons q qs ih =>
    have hpq : p = q := hF p q hc.1
    subst hpq
    change ChainRel (⟨p, p :: qs, hc⟩ : PathCat P) (PathCat.singleton p)
    have hsplit : (⟨p, p :: qs, hc⟩ : PathCat P) =
        SmallAlgCat.comp (PathCat.pair (projF_refl p)) ⟨p, qs, hc.2⟩ rfl := rfl
    have hsing : SmallAlgCat.comp (PathCat.singleton p) (PathCat.singleton p) rfl =
        PathCat.singleton p := rfl
    rw [hsplit]
    conv_rhs => rw [← hsing]
    exact ChainRel.comp (ChainRel.of p) (ih p hc.2) rfl rfl

private lemma head_eq_chainLast_of_projF_eq {P : Type u} [ProjectionAlgebra P]
    (hF : ∀ p q : P, projF p q → p = q) {p : P} {ps : List P} (hc : IsProjChain p ps) :
    p = chainLast p ps := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    have hpq : p = q := hF p q hc.1
    rw [chainLast_cons]
    exact hpq.trans (ih hc.2)

/-- In an Ehresmann semigroup, every morphism of `ChainCat (Proj S)` is a singleton object
`chainOf p`. -/
theorem ehresmann_chainOf_surjective :
    Function.Surjective (@chainOf (Proj S) (drcProjAlg S)) := by
  let _ := drcProjAlg S
  intro α
  induction α using Quotient.inductionOn with
  | _ a =>
    refine ⟨a.head, ?_⟩
    exact (chainMk_eq_iff.mpr
      (chainRel_singleton_of_projF_eq (fun p q h ↦ (ehresmann_projF_iff p q).mp h) a)).symm

end SemilatticeAndCollapse

/-- The discrete biordered poset category on a partial order `P`, whose only compositions are
`p ∘ p = p` and whose left and right orders both coincide with `≤`. -/
@[ext] structure DiscretePosetCat (P : Type u) : Type u where
  /-- Construct an object/morphism of `DiscretePosetCat P`. -/ of ::
  /-- Underlying element of `P`. -/ val : P

namespace DiscretePosetCat

/-- Extracting `.val` from `DiscretePosetCat.of p` yields `p`. -/
@[simp] lemma val_of {P : Type u} (p : P) : (of p).val = p := rfl

/-- Single-sorted small category structure on `DiscretePosetCat P` with only identity
compositions `p ∘ p = p`. -/
instance instSmallAlgCat {P : Type u} : SmallAlgCat (DiscretePosetCat P) where
  dom x := x
  ran x := x
  comp x _ _ := x
  dom_comp _ := rfl
  ran_comp h := h
  dom_dom _ := rfl
  ran_dom _ := rfl
  dom_ran _ := rfl
  ran_ran _ := rfl
  dom_comp_self _ := rfl
  comp_ran_self _ := rfl
  comp_assoc _ _ := rfl

/-- Domain of a morphism in `DiscretePosetCat P` is itself. -/
@[simp, grind =] lemma dom_eq {P : Type u} (x : DiscretePosetCat P) :
    SmallAlgCat.dom x = x := rfl

/-- Range of a morphism in `DiscretePosetCat P` is itself. -/
@[simp, grind =] lemma ran_eq {P : Type u} (x : DiscretePosetCat P) :
    SmallAlgCat.ran x = x := rfl

/-- Composition in `DiscretePosetCat P` returns the first argument. -/
@[simp, grind =] lemma comp_eq {P : Type u} (x y : DiscretePosetCat P)
    (h : SmallAlgCat.ran x = SmallAlgCat.dom y) :
    SmallAlgCat.comp x y h = x := rfl

/-- Two morphisms in `DiscretePosetCat P` are composable iff they are equal. -/
lemma composable_iff {P : Type u} (x y : DiscretePosetCat P) :
    SmallAlgCat.ran x = SmallAlgCat.dom y ↔ x = y := Iff.rfl

/-- Biordered category structure on `DiscretePosetCat P` for a partial order `P`, where both
`leql` and `leqr` coincide with `≤` on `P`. -/
@[instance_reducible]
def instBiorderedCat {P : Type u} [PartialOrder P] : BiorderedCat (DiscretePosetCat P) where
  leql x y := x.val ≤ y.val
  leql_refl _ := le_rfl
  leql_antisymm h₁ h₂ := DiscretePosetCat.ext (le_antisymm h₁ h₂)
  leql_trans := le_trans
  dom_mono_left h := h
  ran_mono_left h := h
  comp_mono_left h _ _ _ := h
  existsUnique_leftRestrict _ p hpa := ⟨p.1, ⟨hpa, rfl⟩, fun _ hu ↦ hu.2⟩
  leqr x y := x.val ≤ y.val
  leqr_refl _ := le_rfl
  leqr_antisymm h₁ h₂ := DiscretePosetCat.ext (le_antisymm h₁ h₂)
  leqr_trans := le_trans
  dom_mono_right h := h
  ran_mono_right h := h
  comp_mono_right h _ _ _ := h
  existsUnique_rightRestrict _ q hqa := ⟨q.1, ⟨hqa, rfl⟩, fun _ hv ↦ hv.2⟩
  leql_obj_iff_leqr_obj _ _ := Iff.rfl

/-- Characterization of `leql` in `DiscretePosetCat P`. -/
lemma leql_iff {P : Type u} [PartialOrder P] (x y : DiscretePosetCat P) :
    @LeftOrderedCat.leql (DiscretePosetCat P) instBiorderedCat.toLeftOrderedCat x y ↔
      x.val ≤ y.val := Iff.rfl

/-- Characterization of `leqr` in `DiscretePosetCat P`. -/
lemma leqr_iff {P : Type u} [PartialOrder P] (x y : DiscretePosetCat P) :
    @RightOrderedCat.leqr (DiscretePosetCat P) instBiorderedCat.toRightOrderedCat x y ↔
      x.val ≤ y.val := Iff.rfl

end DiscretePosetCat

private lemma chainMk_eq_chainOf_of_projF_eq {P : Type u} [ProjectionAlgebra P]
    (hF : ∀ p q : P, projF p q → p = q) (a : PathCat P) :
    chainMk a = chainOf a.head :=
  chainMk_eq_iff.mpr (chainRel_singleton_of_projF_eq hF a)

/-- In an Ehresmann semigroup `S`, `ChainCat (Proj S)` is biordered-equivalent to the discrete
biordered poset category on `(Proj S, projPartialOrder S)`. -/
noncomputable def ehresmannChainCatEquiv (S : Type u) [EhresmannSemigroup S] :
    @BiorderedEquiv (@ChainCat (Proj S) (drcProjAlg S)) (DiscretePosetCat (Proj S))
      (@instBiorderedCatQuotient _ _ _ (@instIsBiorderedCongruenceChainRel _ (drcProjAlg S)))
      (@DiscretePosetCat.instBiorderedCat (Proj S) (projPartialOrder S)) :=
  let _ := drcProjAlg S
  let _ := projPartialOrder S
  let _ := @instBiorderedCatQuotient _ _ _ (@instIsBiorderedCongruenceChainRel _ (drcProjAlg S))
  let _ := @DiscretePosetCat.instBiorderedCat (Proj S) (projPartialOrder S)
  { toFun := Quotient.lift (fun a ↦ DiscretePosetCat.of a.head)
      (fun _ _ h ↦ congrArg DiscretePosetCat.of h.head_eq)
    invFun := fun x ↦ chainOf x.val
    left_inv := fun α ↦ by
      refine Quotient.inductionOn α fun a ↦ ?_
      exact (chainMk_eq_chainOf_of_projF_eq (fun p q h ↦ (ehresmann_projF_iff p q).mp h) a).symm
    right_inv := fun _ ↦ rfl
    map_dom' := fun α ↦ Quotient.inductionOn α fun _ ↦ rfl
    map_ran' := fun α ↦ by
      refine Quotient.inductionOn α fun a ↦ ?_
      exact congrArg DiscretePosetCat.of
        (head_eq_chainLast_of_projF_eq (fun p q h ↦ (ehresmann_projF_iff p q).mp h) a.chain).symm
    map_comp' := fun {α β} h ↦ by
      induction α using Quotient.inductionOn with | _ a =>
      induction β using Quotient.inductionOn with | _ b =>
      have hab := QuotientBiordered.ran_mk_eq_dom_mk (@ChainRel (Proj S) (drcProjAlg S)) h
      have hcomp : SmallAlgCat.comp ⟦a⟧ ⟦b⟧ h = chainMk (SmallAlgCat.comp a b hab) :=
        chainCat_comp_chainMk_of hab h
      rw [hcomp]
      rfl
    map_leql_iff' := fun {α β} ↦ by
      induction α using Quotient.inductionOn with | _ a =>
      induction β using Quotient.inductionOn with | _ b =>
      have ha := chainMk_eq_chainOf_of_projF_eq (fun p q h ↦ (ehresmann_projF_iff p q).mp h) a
      have hb := chainMk_eq_chainOf_of_projF_eq (fun p q h ↦ (ehresmann_projF_iff p q).mp h) b
      change a.head ≤ b.head ↔ LeftOrderedCat.leql (chainMk a) (chainMk b)
      rw [ha, hb]
      have hobj : LeftOrderedCat.leql (chainOf a.head) (chainOf b.head) ↔
          (chainObjEquiv (Proj S)).symm a.head ≤ (chainObjEquiv (Proj S)).symm b.head :=
        (@obj_le_iff_leql (ChainCat (Proj S)) _
          ((chainObjEquiv (Proj S)).symm a.head) ((chainObjEquiv (Proj S)).symm b.head)).symm
      rw [hobj, chainObj_le_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        drcProjAlg_paLE_iff]
      rfl
    map_leqr_iff' := fun {α β} ↦ by
      induction α using Quotient.inductionOn with | _ a =>
      induction β using Quotient.inductionOn with | _ b =>
      have ha := chainMk_eq_chainOf_of_projF_eq (fun p q h ↦ (ehresmann_projF_iff p q).mp h) a
      have hb := chainMk_eq_chainOf_of_projF_eq (fun p q h ↦ (ehresmann_projF_iff p q).mp h) b
      change a.head ≤ b.head ↔ RightOrderedCat.leqr (chainMk a) (chainMk b)
      rw [ha, hb]
      have hobj : RightOrderedCat.leqr (chainOf a.head) (chainOf b.head) ↔
          (chainObjEquiv (Proj S)).symm a.head ≤ (chainObjEquiv (Proj S)).symm b.head :=
        (@obj_le_iff_leqr (ChainCat (Proj S)) _
          ((chainObjEquiv (Proj S)).symm a.head) ((chainObjEquiv (Proj S)).symm b.head)).symm
      rw [hobj, chainObj_le_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        drcProjAlg_paLE_iff]
      rfl }

/-! ### 4. Chained-category simplifications, `\eqref{eq:lamrhoE}`, and Lawson's order -/

section EhresmannSimplifications

variable {S : Type u} [EhresmannSemigroup S]

/-- In an Ehresmann semigroup, $e(p, b, s) = e_1(p, b, s)$. -/
theorem ehresmann_projE_eq_projE1 (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    projE p b s = projE1 p b s :=
  let _ := drcChainedProjCat S
  (ehresmann_projF_iff _ _).mp (projF_projE_projE1 p b s)

/-- In an Ehresmann semigroup, $e(p, b, s) = e_2(p, b, s)$. -/
theorem ehresmann_projE_eq_projE2 (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    projE p b s = projE2 p b s :=
  let _ := drcChainedProjCat S
  (ehresmann_projF_iff _ _).mp (projF_projE_projE2 p b s)

/-- In an Ehresmann semigroup, $f(p, b, s) = f_1(p, b, s)$. -/
theorem ehresmann_projFFinal_eq_projF1 (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    projFFinal p b s = projF1 p b s :=
  let _ := drcChainedProjCat S
  ((ehresmann_projF_iff _ _).mp (projF_projF1_projFFinal p b s)).symm

/-- In an Ehresmann semigroup, $f(p, b, s) = f_2(p, b, s)$. -/
theorem ehresmann_projFFinal_eq_projF2 (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    projFFinal p b s = projF2 p b s :=
  let _ := drcChainedProjCat S
  ((ehresmann_projF_iff _ _).mp (projF_projF2_projFFinal p b s)).symm

private lemma chainPair_congr_ehresmann {P : Type u} [ProjectionAlgebra P]
    {p₁ p₂ q₁ q₂ : P} (hp : p₁ = p₂) (hq : q₁ = q₂) (h₁ : projF p₁ q₁) (h₂ : projF p₂ q₂) :
    chainPair h₁ = chainPair h₂ := by
  subst hp hq; rfl

private lemma leftRestrict_congr_ehresmann {C : Type u} [LeftOrderedCat C]
    {p₁ p₂ : SmallAlgCat.Obj C} {a₁ a₂ : C} (hp : p₁ = p₂) (ha : a₁ = a₂)
    (h₁ : LeftOrderedCat.leql p₁.1 (SmallAlgCat.dom a₁))
    (h₂ : LeftOrderedCat.leql p₂.1 (SmallAlgCat.dom a₂)) :
    leftRestrict p₁ a₁ h₁ = leftRestrict p₂ a₂ h₂ := by
  subst hp ha; rfl

private lemma rightRestrict_congr_ehresmann {C : Type u} [RightOrderedCat C]
    {a₁ a₂ : C} {q₁ q₂ : SmallAlgCat.Obj C} (ha : a₁ = a₂) (hq : q₁ = q₂)
    (h₁ : RightOrderedCat.leqr q₁.1 (SmallAlgCat.ran a₁))
    (h₂ : RightOrderedCat.leqr q₂.1 (SmallAlgCat.ran a₂)) :
    rightRestrict a₁ q₁ h₁ = rightRestrict a₂ q₂ h₂ := by
  subst ha hq; rfl

/-- Right-order bound for `projFFinal p b s` below `ran (leftRestrict (th q p) b _)`. -/
lemma leqr_projFFinal_ran_leftRestrict (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    RightOrderedCat.leqr (projFFinal p b s).1
      (SmallAlgCat.ran (leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b))) := by
  let _ := drcChainedProjCat S
  change RightOrderedCat.leqr (@projFFinal S (drcChainedProjCat S).toWeakProjCat p b s).1 _
  rw [ehresmann_projFFinal_eq_projF1 p b s]
  exact leqr_projF1_ran_leftRestrict p b s

/-- Left-order bound for `projE p b s` below `dom (rightRestrict b (de r s) _)`. -/
lemma leql_projE_dom_rightRestrict (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    LeftOrderedCat.leql (projE p b s).1
      (SmallAlgCat.dom (rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s))) := by
  let _ := drcChainedProjCat S
  change LeftOrderedCat.leql (@projE S (drcChainedProjCat S).toWeakProjCat p b s).1 _
  rw [ehresmann_projE_eq_projE2 p b s]
  exact leql_projE2_dom_rightRestrict p b s

/-- Double-restriction compatibility in an Ehresmann semigroup:
$({}_{p\theta_q}\downharpoonleft b)\downharpoonright_f =
{}_e\downharpoonleft (b\downharpoonright_{s\delta_r})$. -/
theorem ehresmann_double_restrict_eq (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    rightRestrict (leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b))
      (projFFinal p b s) (leqr_projFFinal_ran_leftRestrict p b s) =
      leftRestrict (projE p b s)
        (rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s))
        (leql_projE_dom_rightRestrict p b s) := by
  let _ := drcChainedProjCat S
  set e := projE p b s
  set f := projFFinal p b s
  have he1 : e = projE1 p b s := ehresmann_projE_eq_projE1 p b s
  have he2 : e = projE2 p b s := ehresmann_projE_eq_projE2 p b s
  have hf1 : f = projF1 p b s := ehresmann_projFFinal_eq_projF1 p b s
  have hf2 : f = projF2 p b s := ehresmann_projFFinal_eq_projF2 p b s
  set b' := rightRestrict (leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b))
    (projF1 p b s) (leqr_projF1_ran_leftRestrict p b s)
  set b'' := leftRestrict (projE2 p b s)
    (rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s))
    (leql_projE2_dom_rightRestrict p b s)
  have hmid1 : WeakChainedProjCat.eval (chainPair (projF_projE_projE1 p b s)) = e.1 := by
    rw [chainPair_congr_ehresmann rfl he1.symm _ (projF_refl e), eval_chainPair_self]
  have hmid2 : WeakChainedProjCat.eval (chainPair (projF_projF1_projFFinal p b s)) = f.1 := by
    rw [chainPair_congr_ehresmann hf1.symm rfl _ (projF_refl f), eval_chainPair_self]
  have hlam : lamMor p b s = b' := by
    have h1 : SmallAlgCat.comp
        (WeakChainedProjCat.eval (chainPair (projF_projE_projE1 p b s))) b'
        ((ran_eval_chainPair WeakChainedProjCat.eval (projF_projE_projE1 p b s)).trans
          (congrArg Subtype.val (projE1_eq_domObj_rightRestrict_leftRestrict p b s))) = b' := by
      refine (SmallAlgCat.comp_congr hmid1 rfl _ ?_).trans (SmallAlgCat.obj_comp_left _)
      rw [SmallAlgCat.Obj.ran_eq]
      exact (congrArg Subtype.val he1).trans
        (congrArg Subtype.val (projE1_eq_domObj_rightRestrict_leftRestrict p b s))
    refine (SmallAlgCat.comp_congr h1 hmid2 _ ?_).trans (SmallAlgCat.comp_obj_right _)
    rw [rightRestrict_ran, SmallAlgCat.Obj.dom_eq]
    exact congrArg Subtype.val hf1.symm
  have hmid3 : WeakChainedProjCat.eval (chainPair (projF_projE_projE2 p b s)) = e.1 := by
    rw [chainPair_congr_ehresmann rfl he2.symm _ (projF_refl e), eval_chainPair_self]
  have hmid4 : WeakChainedProjCat.eval (chainPair (projF_projF2_projFFinal p b s)) = f.1 := by
    rw [chainPair_congr_ehresmann hf2.symm rfl _ (projF_refl f), eval_chainPair_self]
  have hrho : rhoMor p b s = b'' := by
    have h1 : SmallAlgCat.comp
        (WeakChainedProjCat.eval (chainPair (projF_projE_projE2 p b s))) b''
        ((ran_eval_chainPair WeakChainedProjCat.eval (projF_projE_projE2 p b s)).trans
          (leftRestrict_dom _).symm) = b'' := by
      refine (SmallAlgCat.comp_congr hmid3 rfl _ ?_).trans (SmallAlgCat.obj_comp_left _)
      rw [SmallAlgCat.Obj.ran_eq, leftRestrict_dom]
      exact congrArg Subtype.val he2
    refine (SmallAlgCat.comp_congr h1 hmid4 _ ?_).trans (SmallAlgCat.comp_obj_right _)
    rw [SmallAlgCat.Obj.dom_eq]
    exact (congrArg Subtype.val (projF2_eq_ranObj_leftRestrict_rightRestrict p b s).symm).trans
      (congrArg Subtype.val hf2.symm)
  have hbb : b' = b'' := (hlam.symm.trans (ChainedProjCat.lam_eq_rho p b s)).trans hrho
  refine (rightRestrict_congr_ehresmann rfl hf1 _ _).trans (hbb.trans ?_)
  exact leftRestrict_congr_ehresmann he2.symm rfl _ _

private lemma ehresmann_leql_comp_leqr_sub_aux {T : Type u} [EhresmannSemigroup T]
    {a b : T} :
    Relation.Comp (@LeftOrderedCat.leql T (catOfDRC T).toLeftOrderedCat)
      (@RightOrderedCat.leqr T (catOfDRC T).toRightOrderedCat) a b →
    Relation.Comp (@RightOrderedCat.leqr T (catOfDRC T).toRightOrderedCat)
      (@LeftOrderedCat.leql T (catOfDRC T).toLeftOrderedCat) a b := by
  let _ := drcChainedProjCat T
  rintro ⟨u, hau, hub⟩
  obtain ⟨s, hs, hu⟩ := leqr_iff_rightRestrict.1.mp hub
  obtain ⟨p, hp, ha⟩ := leql_iff_leftRestrict.1.mp hau
  set q := SmallAlgCat.domObj b
  set r := SmallAlgCat.ranObj b
  have hp_le_q : p ≤ q := by
    have hdu : SmallAlgCat.domObj u ≤ q := by
      rw [hu]; exact obj_le_iff_leqr.mpr (rightRestrict_dom_leqr _)
    exact hp.trans hdu
  have hth_qp : th q p = p := (paLE_eq_th ((WeakProjCat.obj_le_iff_paLE p q).mp hp_le_q)).symm
  have hde_rs : de r s = s := (paLE_eq_de ((WeakProjCat.obj_le_iff_paLE s r).mp hs)).symm
  have hde_bs : deMap b s = SmallAlgCat.domObj u := by
    rw [deMap_eq_vdMap b hs, vdMap_val, ← hu]
  have he_eq : projE p b s = p := by
    rw [projE_def, hde_bs]
    exact (paLE_eq_de_symm ((WeakProjCat.obj_le_iff_paLE p (SmallAlgCat.domObj u)).mp hp)).symm
  have hlr : leftRestrict (th q p) b (leql_th_domObj p b) =
      leftRestrict p b (obj_le_iff_leql.mp hp_le_q) :=
    leftRestrict_congr_ehresmann hth_qp rfl _ _
  have hrr : rightRestrict b (de r s) (leqr_de_ranObj b s) = u :=
    (rightRestrict_congr_ehresmann rfl hde_rs _ (obj_le_iff_leqr.mp hs)).trans hu.symm
  have hf_ran : RightOrderedCat.leqr (projFFinal p b s).1
      (SmallAlgCat.ran (leftRestrict p b (obj_le_iff_leql.mp hp_le_q))) := by
    rw [← hlr]; exact leqr_projFFinal_ran_leftRestrict p b s
  have hp_dom : LeftOrderedCat.leql p.1 (SmallAlgCat.dom u) := obj_le_iff_leql.mp hp
  have hLHS : rightRestrict (leftRestrict (th q p) b (leql_th_domObj p b))
      (projFFinal p b s) (leqr_projFFinal_ran_leftRestrict p b s) =
      rightRestrict (leftRestrict p b (obj_le_iff_leql.mp hp_le_q))
        (projFFinal p b s) hf_ran :=
    rightRestrict_congr_ehresmann hlr rfl _ _
  have hRHS : leftRestrict (projE p b s) (rightRestrict b (de r s) (leqr_de_ranObj b s))
      (leql_projE_dom_rightRestrict p b s) = a :=
    (leftRestrict_congr_ehresmann he_eq hrr _ hp_dom).trans ha.symm
  have ha_eq : a = rightRestrict (leftRestrict p b (obj_le_iff_leql.mp hp_le_q))
      (projFFinal p b s) hf_ran :=
    hRHS.symm.trans ((ehresmann_double_restrict_eq p b s).symm.trans hLHS)
  exact ⟨leftRestrict p b (obj_le_iff_leql.mp hp_le_q),
    ha_eq ▸ rightRestrict_leqr hf_ran, leftRestrict_leql (obj_le_iff_leql.mp hp_le_q)⟩

private lemma mem_projSet_op_iff {T : Type u} [DRCSemigroup T] {x : T} :
    MulOpposite.op x ∈ projSet Tᵐᵒᵖ ↔ x ∈ projSet T := by
  rw [mem_projSet_iff_d_eq, DRCSemigroup.d_op, MulOpposite.op_inj, mem_projSet_iff_r_eq]

private lemma projLE_op_iff {T : Type u} [DRCSemigroup T] {x y : T} :
    projLE (MulOpposite.op x) (MulOpposite.op y) ↔ projLE x y := by
  rw [projLE_def, projLE_def, mem_projSet_op_iff, mem_projSet_op_iff]
  simp only [← MulOpposite.op_mul, MulOpposite.op_inj, mul_assoc]

private lemma catOfDRC_leql_op_iff {a b : S} :
    @LeftOrderedCat.leql Sᵐᵒᵖ (catOfDRC Sᵐᵒᵖ).toLeftOrderedCat
      (MulOpposite.op a) (MulOpposite.op b) ↔
      @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat a b := by
  rw [catOfDRC_leql_iff, catOfDRC_leqr_iff, DRCSemigroup.d_op, DRCSemigroup.d_op, projLE_op_iff,
    ← MulOpposite.op_mul, MulOpposite.op_inj]

private lemma catOfDRC_leqr_op_iff {a b : S} :
    @RightOrderedCat.leqr Sᵐᵒᵖ (catOfDRC Sᵐᵒᵖ).toRightOrderedCat
      (MulOpposite.op a) (MulOpposite.op b) ↔
      @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat a b := by
  rw [catOfDRC_leqr_iff, catOfDRC_leql_iff, DRCSemigroup.r_op, DRCSemigroup.r_op, projLE_op_iff,
    ← MulOpposite.op_mul, MulOpposite.op_inj]

/-- In an Ehresmann semigroup `S`, the left and right orders on `catOfDRC S` commute under
relational composition: `Relation.Comp leql leqr = Relation.Comp leqr leql`. -/
theorem ehresmann_leql_comp_leqr_eq :
    Relation.Comp (@LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat)
        (@RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat) =
      Relation.Comp (@RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat)
        (@LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat) := by
  funext a b
  apply propext
  refine ⟨ehresmann_leql_comp_leqr_sub_aux, ?_⟩
  rintro ⟨u, hau, hub⟩
  have hop : Relation.Comp (@LeftOrderedCat.leql Sᵐᵒᵖ (catOfDRC Sᵐᵒᵖ).toLeftOrderedCat)
      (@RightOrderedCat.leqr Sᵐᵒᵖ (catOfDRC Sᵐᵒᵖ).toRightOrderedCat)
      (MulOpposite.op a) (MulOpposite.op b) :=
    ⟨MulOpposite.op u, catOfDRC_leql_op_iff.mpr hau, catOfDRC_leqr_op_iff.mpr hub⟩
  obtain ⟨v', hav', hv'b⟩ := ehresmann_leql_comp_leqr_sub_aux hop
  exact ⟨v'.unop,
    catOfDRC_leqr_op_iff.mp (by simpa only [MulOpposite.op_unop] using hav'),
    catOfDRC_leql_op_iff.mp (by simpa only [MulOpposite.op_unop] using hv'b)⟩

/-- Lawson's natural order $\le_e = {\le_l} \circ {\le_r}$ on an Ehresmann semigroup `S`. -/
def ehresmannLE (a b : S) : Prop :=
  Relation.Comp (@LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat)
    (@RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat) a b

/-- Definitional unfolding of `ehresmannLE`. -/
lemma ehresmannLE_def (a b : S) :
    ehresmannLE a b = Relation.Comp (@LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat)
      (@RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat) a b := rfl

/-- Characterization of `ehresmannLE` via `leql` and `leqr`. -/
@[simp, grind =] theorem ehresmannLE_iff (a b : S) :
    ehresmannLE a b ↔ ∃ u : S,
      @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat a u ∧
        @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat u b := Iff.rfl

/-- Symmetric characterization of `ehresmannLE` as ${\le_r} \circ {\le_l}$. -/
theorem ehresmannLE_iff_comp_leqr_leql (a b : S) :
    ehresmannLE a b ↔ ∃ v : S,
      @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat a v ∧
        @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat v b := by
  change Relation.Comp _ _ a b ↔ _
  rw [ehresmann_leql_comp_leqr_eq]
  rfl

private lemma obj_leql_of_leqr {C : Type u} [BiorderedCat C] {p q : SmallAlgCat.Obj C}
    (h : RightOrderedCat.leqr p.1 q.1) : LeftOrderedCat.leql p.1 q.1 :=
  obj_le_iff_leql.mp (obj_le_iff_leqr.mpr h)

private lemma obj_leqr_of_leql {C : Type u} [BiorderedCat C] {p q : SmallAlgCat.Obj C}
    (h : LeftOrderedCat.leql p.1 q.1) : RightOrderedCat.leqr p.1 q.1 :=
  obj_le_iff_leqr.mp (obj_le_iff_leql.mpr h)

/-- Algebraic characterization of Lawson's order in an Ehresmann semigroup:
$a \le_e b \iff a = D(a) b R(a)$. -/
theorem ehresmannLE_iff_eq_mul (a b : S) :
    ehresmannLE a b ↔ a = DRCSemigroup.d a * b * DRCSemigroup.r a := by
  let _ := catOfDRC S
  constructor
  · rintro ⟨u, hau, hub⟩
    obtain ⟨_, ha⟩ := catOfDRC_leql_iff.mp hau
    obtain ⟨_, hu⟩ := catOfDRC_leqr_iff.mp hub
    have hra : projLE (DRCSemigroup.r a) (DRCSemigroup.r u) := by
      have hle := LeftOrderedCat.ran_mono_left hau
      exact catOfDRC_obj_le_iff.mp (show SmallAlgCat.ranObj a ≤ SmallAlgCat.ranObj u from hle)
    have hmul : DRCSemigroup.r u * DRCSemigroup.r a = DRCSemigroup.r a :=
      ((projLE_iff_mul_right (r_mem_projSet a) (r_mem_projSet u)).mp hra).symm
    calc a = a * DRCSemigroup.r a := (DRCSemigroup.mul_r a).symm
      _ = (DRCSemigroup.d a * u) * DRCSemigroup.r a := by rw [← ha]
      _ = (DRCSemigroup.d a * (b * DRCSemigroup.r u)) * DRCSemigroup.r a := by rw [← hu]
      _ = DRCSemigroup.d a * b * (DRCSemigroup.r u * DRCSemigroup.r a) := by
          simp only [mul_assoc]
      _ = DRCSemigroup.d a * b * DRCSemigroup.r a := by rw [hmul]
  · intro hab
    have hd_sub : projLE (DRCSemigroup.d a) (DRCSemigroup.d b) := by
      refine (projLE_iff_mul_right (d_mem_projSet a) (d_mem_projSet b)).mpr ?_
      have hm : DRCSemigroup.d a * DRCSemigroup.d (b * DRCSemigroup.r a) ∈ projSet S :=
        ehresmann_d_mul_d_mem_projSet a (b * DRCSemigroup.r a)
      have hda : DRCSemigroup.d a = DRCSemigroup.d a * DRCSemigroup.d (b * DRCSemigroup.r a) := by
        calc DRCSemigroup.d a
            = DRCSemigroup.d (DRCSemigroup.d a * (b * DRCSemigroup.r a)) := by
              conv_lhs => rw [hab, mul_assoc]
          _ = DRCSemigroup.d (DRCSemigroup.d a * DRCSemigroup.d (b * DRCSemigroup.r a)) :=
              DRCSemigroup.d_mul_eq _ _
          _ = DRCSemigroup.d a * DRCSemigroup.d (b * DRCSemigroup.r a) := hm
      calc DRCSemigroup.d a
          = DRCSemigroup.d a * DRCSemigroup.d (b * DRCSemigroup.r a) := hda
        _ = DRCSemigroup.d a * (DRCSemigroup.d b * DRCSemigroup.d (b * DRCSemigroup.r a)) := by
            rw [← d_mul_eq_d_left b (DRCSemigroup.r a)]
        _ = (DRCSemigroup.d a * DRCSemigroup.d b) * DRCSemigroup.d (b * DRCSemigroup.r a) :=
            (mul_assoc _ _ _).symm
        _ = DRCSemigroup.d b * (DRCSemigroup.d a * DRCSemigroup.d (b * DRCSemigroup.r a)) := by
            rw [EhresmannSemigroup.d_mul_d_comm a b, mul_assoc]
        _ = DRCSemigroup.d b * DRCSemigroup.d a := by rw [← hda]
    set u := DRCSemigroup.d a * b
    have hub : LeftOrderedCat.leql u b :=
      catOfDRC_leql_iff_exists.mpr ⟨DRCSemigroup.d a, d_mem_projSet a, hd_sub, rfl⟩
    have hru : DRCSemigroup.r u * DRCSemigroup.r a ∈ projSet S :=
      ehresmann_r_mul_r_mem_projSet u a
    have hraru : projLE (DRCSemigroup.r a) (DRCSemigroup.r u) := by
      refine (projLE_iff_mul_right (r_mem_projSet a) (r_mem_projSet u)).mpr ?_
      calc DRCSemigroup.r a = DRCSemigroup.r (u * DRCSemigroup.r a) := by rw [← hab]
        _ = DRCSemigroup.r (DRCSemigroup.r u * DRCSemigroup.r a) := DRCSemigroup.r_mul_eq _ _
        _ = DRCSemigroup.r u * DRCSemigroup.r a := mem_projSet_iff_r_eq.mp hru
    have hau : RightOrderedCat.leqr a u := catOfDRC_leqr_iff.mpr ⟨hraru, hab⟩
    exact (ehresmannLE_iff_comp_leqr_leql a b).mpr ⟨u, hau, hub⟩

/-- Left-order domain inequality `dom a ≤ₗ dom b` when `ehresmannLE a b`. -/
lemma leql_dom_of_ehresmannLE {a b : S} (h : ehresmannLE a b) :
    let _ := drcChainedProjCat S
    LeftOrderedCat.leql (SmallAlgCat.domObj a).1 (SmallAlgCat.dom b) := by
  let _ := drcChainedProjCat S
  obtain ⟨u, hau, hub⟩ := h
  exact LeftOrderedCat.leql_trans (LeftOrderedCat.dom_mono_left hau)
    (obj_leql_of_leqr (p := SmallAlgCat.domObj u) (q := SmallAlgCat.domObj b)
      (RightOrderedCat.dom_mono_right hub))

/-- Right-order range inequality `ran a ≤ᵣ ran (leftRestrict (domObj a) b _)` when
`ehresmannLE a b`. -/
lemma leqr_ran_leftRestrict_of_ehresmannLE {a b : S} (h : ehresmannLE a b) :
    let _ := drcChainedProjCat S
    RightOrderedCat.leqr (SmallAlgCat.ranObj a).1
      (SmallAlgCat.ran (leftRestrict (SmallAlgCat.domObj a) b (leql_dom_of_ehresmannLE h))) := by
  let _ := drcChainedProjCat S
  dsimp only
  rw [catOfDRC_leftRestrict, catOfDRC_ran, SmallAlgCat.ranObj_val, SmallAlgCat.domObj_val,
    catOfDRC_ran, catOfDRC_dom]
  have hr_u : DRCSemigroup.d a * b * DRCSemigroup.r a = a :=
    ((ehresmannLE_iff_eq_mul a b).mp h).symm
  refine (obj_le_iff_leqr (p := ⟨DRCSemigroup.r a, r_mem_projSet a⟩)
    (q := ⟨DRCSemigroup.r (DRCSemigroup.d a * b), r_mem_projSet _⟩)).mp
    (catOfDRC_obj_le_iff.mpr ((projLE_iff_mul_right (r_mem_projSet a) (r_mem_projSet _)).mpr ?_))
  calc DRCSemigroup.r a = DRCSemigroup.r ((DRCSemigroup.d a * b) * DRCSemigroup.r a) := by
        rw [hr_u]
    _ = DRCSemigroup.r (DRCSemigroup.r (DRCSemigroup.d a * b) * DRCSemigroup.r a) :=
        DRCSemigroup.r_mul_eq _ _
    _ = DRCSemigroup.r (DRCSemigroup.d a * b) * DRCSemigroup.r a :=
        mem_projSet_iff_r_eq.mp (ehresmann_r_mul_r_mem_projSet (DRCSemigroup.d a * b) a)

/-- First restriction formula for Lawson's order (Lawson): if $a \le_e b$, then
$a = ({}_{\mathbf{d}(a)}\downharpoonleft b)\downharpoonright_{\mathbf{r}(a)}$. -/
theorem ehresmannLE_eq_rightRestrict_leftRestrict {a b : S} (h : ehresmannLE a b) :
    let _ := drcChainedProjCat S
    a = rightRestrict (leftRestrict (SmallAlgCat.domObj a) b (leql_dom_of_ehresmannLE h))
      (SmallAlgCat.ranObj a) (leqr_ran_leftRestrict_of_ehresmannLE h) := by
  let _ := drcChainedProjCat S
  dsimp only
  rw [catOfDRC_rightRestrict, catOfDRC_leftRestrict, SmallAlgCat.domObj_val,
    SmallAlgCat.ranObj_val, catOfDRC_dom, catOfDRC_ran]
  exact (ehresmannLE_iff_eq_mul a b).mp h

/-- Right-order range inequality `ran a ≤ᵣ ran b` when `ehresmannLE a b`. -/
lemma leqr_ran_of_ehresmannLE {a b : S} (h : ehresmannLE a b) :
    let _ := drcChainedProjCat S
    RightOrderedCat.leqr (SmallAlgCat.ranObj a).1 (SmallAlgCat.ran b) := by
  let _ := drcChainedProjCat S
  obtain ⟨u, hau, hub⟩ := h
  exact RightOrderedCat.leqr_trans
    (obj_leqr_of_leql (p := SmallAlgCat.ranObj a) (q := SmallAlgCat.ranObj u)
      (LeftOrderedCat.ran_mono_left hau))
    (RightOrderedCat.ran_mono_right hub)

/-- Left-order domain inequality `dom a ≤ₗ dom (rightRestrict b (ranObj a) _)` when
`ehresmannLE a b`. -/
lemma leql_dom_rightRestrict_of_ehresmannLE {a b : S} (h : ehresmannLE a b) :
    let _ := drcChainedProjCat S
    LeftOrderedCat.leql (SmallAlgCat.domObj a).1
      (SmallAlgCat.dom (rightRestrict b (SmallAlgCat.ranObj a) (leqr_ran_of_ehresmannLE h))) := by
  let _ := drcChainedProjCat S
  dsimp only
  rw [catOfDRC_rightRestrict, catOfDRC_dom, SmallAlgCat.domObj_val, SmallAlgCat.ranObj_val,
    catOfDRC_dom, catOfDRC_ran]
  have hd_ab : DRCSemigroup.d a * b * DRCSemigroup.r a = a :=
    ((ehresmannLE_iff_eq_mul a b).mp h).symm
  refine (obj_le_iff_leql (p := ⟨DRCSemigroup.d a, d_mem_projSet a⟩)
    (q := ⟨DRCSemigroup.d (b * DRCSemigroup.r a), d_mem_projSet _⟩)).mp
    (catOfDRC_obj_le_iff.mpr ((projLE_iff_mul_left (d_mem_projSet a) (d_mem_projSet _)).mpr ?_))
  calc DRCSemigroup.d a = DRCSemigroup.d (DRCSemigroup.d a * (b * DRCSemigroup.r a)) := by
        rw [← mul_assoc, hd_ab]
    _ = DRCSemigroup.d (DRCSemigroup.d a * DRCSemigroup.d (b * DRCSemigroup.r a)) :=
        DRCSemigroup.d_mul_eq _ _
    _ = DRCSemigroup.d a * DRCSemigroup.d (b * DRCSemigroup.r a) :=
        ehresmann_d_mul_d_mem_projSet a (b * DRCSemigroup.r a)

/-- Second restriction formula for Lawson's order (Lawson): if $a \le_e b$, then
$a = {}_{\mathbf{d}(a)}\downharpoonleft (b\downharpoonright_{\mathbf{r}(a)})$. -/
theorem ehresmannLE_eq_leftRestrict_rightRestrict {a b : S} (h : ehresmannLE a b) :
    let _ := drcChainedProjCat S
    a = leftRestrict (SmallAlgCat.domObj a)
      (rightRestrict b (SmallAlgCat.ranObj a) (leqr_ran_of_ehresmannLE h))
      (leql_dom_rightRestrict_of_ehresmannLE h) := by
  let _ := drcChainedProjCat S
  dsimp only
  rw [catOfDRC_leftRestrict, catOfDRC_rightRestrict, SmallAlgCat.domObj_val,
    SmallAlgCat.ranObj_val, catOfDRC_dom, catOfDRC_ran, ← mul_assoc]
  exact (ehresmannLE_iff_eq_mul a b).mp h

variable (S) in
/-- Lawson's partial order on an Ehresmann semigroup `S` induced by `ehresmannLE`.
Marked `@[instance_reducible] def` to avoid global `PartialOrder` conflicts on `S`. -/
@[instance_reducible]
def ehresmannPartialOrder : PartialOrder S where
  le := ehresmannLE
  le_refl a := ⟨a, @LeftOrderedCat.leql_refl S (catOfDRC S).toLeftOrderedCat a,
    @RightOrderedCat.leqr_refl S (catOfDRC S).toRightOrderedCat a⟩
  le_trans a b c := by
    rintro ⟨u, hau, hub⟩ ⟨v, hbv, hvc⟩
    have hbu : Relation.Comp (@RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat)
        (@LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat) u v := ⟨b, hub, hbv⟩
    rw [← ehresmann_leql_comp_leqr_eq] at hbu
    rcases hbu with ⟨w, huw, hwv⟩
    exact ⟨w, @LeftOrderedCat.leql_trans S (catOfDRC S).toLeftOrderedCat _ _ _ hau huw,
      @RightOrderedCat.leqr_trans S (catOfDRC S).toRightOrderedCat _ _ _ hwv hvc⟩
  le_antisymm a b hab hba := by
    let _ := catOfDRC S
    have ha := (ehresmannLE_iff_eq_mul a b).mp hab
    obtain ⟨u, hau, hub⟩ := hab
    obtain ⟨v, hbv, hva⟩ := hba
    have hda : DRCSemigroup.d a = DRCSemigroup.d b := LeftOrderedCat.leql_antisymm
      (LeftOrderedCat.leql_trans (LeftOrderedCat.dom_mono_left hau)
        (obj_leql_of_leqr (p := SmallAlgCat.domObj u) (q := SmallAlgCat.domObj b)
          (RightOrderedCat.dom_mono_right hub)))
      (LeftOrderedCat.leql_trans (LeftOrderedCat.dom_mono_left hbv)
        (obj_leql_of_leqr (p := SmallAlgCat.domObj v) (q := SmallAlgCat.domObj a)
          (RightOrderedCat.dom_mono_right hva)))
    have hra : DRCSemigroup.r a = DRCSemigroup.r b := RightOrderedCat.leqr_antisymm
      (RightOrderedCat.leqr_trans
        (obj_leqr_of_leql (p := SmallAlgCat.ranObj a) (q := SmallAlgCat.ranObj u)
          (LeftOrderedCat.ran_mono_left hau))
        (RightOrderedCat.ran_mono_right hub))
      (RightOrderedCat.leqr_trans
        (obj_leqr_of_leql (p := SmallAlgCat.ranObj b) (q := SmallAlgCat.ranObj v)
          (LeftOrderedCat.ran_mono_left hbv))
        (RightOrderedCat.ran_mono_right hva))
    rw [ha, hda, hra, DRCSemigroup.d_mul, DRCSemigroup.mul_r]

/-- Reflexivity of `ehresmannLE`. -/
lemma ehresmannLE_refl (a : S) : ehresmannLE a a := (ehresmannPartialOrder S).le_refl a

/-- Transitivity of `ehresmannLE`. -/
lemma ehresmannLE_trans {a b c : S} (hab : ehresmannLE a b) (hbc : ehresmannLE b c) :
    ehresmannLE a c := (ehresmannPartialOrder S).le_trans a b c hab hbc

/-- Antisymmetry of `ehresmannLE`. -/
lemma ehresmannLE_antisymm {a b : S} (hab : ehresmannLE a b) (hba : ehresmannLE b a) :
    a = b := (ehresmannPartialOrder S).le_antisymm a b hab hba

/-- Right-order bound `(ranObj a ⊓ domObj b) ≤ᵣ ran a` for the meet in `EhresmannSemigroup`. -/
lemma leqr_inf_ran_left (a b : S) :
    let _ := drcChainedProjCat S
    RightOrderedCat.leqr (SmallAlgCat.ranObj a ⊓ SmallAlgCat.domObj b).1 (SmallAlgCat.ran a) := by
  let _ := drcChainedProjCat S
  dsimp only
  have hpq := (proj_comm_iff_all_eq (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b)).mp
    (EhresmannSemigroup.proj_mul_comm _ _)
  have he : SmallAlgCat.ranObj a ⊓ SmallAlgCat.domObj b =
      de (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b) := Proj.ext hpq.2.2.2.1.symm
  rw [he]
  exact leqr_de_ranObj a (SmallAlgCat.domObj b)

/-- Left-order bound `(ranObj a ⊓ domObj b) ≤ₗ dom b` for the meet in `EhresmannSemigroup`. -/
lemma leql_inf_dom_right (a b : S) :
    let _ := drcChainedProjCat S
    LeftOrderedCat.leql (SmallAlgCat.ranObj a ⊓ SmallAlgCat.domObj b).1 (SmallAlgCat.dom b) := by
  let _ := drcChainedProjCat S
  dsimp only
  have hpq := (proj_comm_iff_all_eq (SmallAlgCat.ranObj a) (SmallAlgCat.domObj b)).mp
    (EhresmannSemigroup.proj_mul_comm _ _)
  have he : SmallAlgCat.ranObj a ⊓ SmallAlgCat.domObj b =
      th (SmallAlgCat.domObj b) (SmallAlgCat.ranObj a) := Proj.ext hpq.1.symm
  rw [he]
  exact leql_th_domObj (SmallAlgCat.ranObj a) b

/-- Simplified product formula in `drcChainedProjCat S` for an Ehresmann semigroup:
$a \star b = (a\downharpoonright_e) \circ ({}_e\downharpoonleft b)$ where
$e = \mathbf{r}(a) \wedge \mathbf{d}(b)$. -/
theorem ehresmann_cpcMul_eq_comp (a b : S) :
    let _ := drcChainedProjCat S
    let e := SmallAlgCat.ranObj a ⊓ SmallAlgCat.domObj b
    cpcMul a b = SmallAlgCat.comp (rightRestrict a e (leqr_inf_ran_left a b))
      (leftRestrict e b (leql_inf_dom_right a b))
      ((rightRestrict_ran _).trans (leftRestrict_dom _).symm) := by
  let _ := drcChainedProjCat S
  dsimp only
  set p := SmallAlgCat.ranObj a
  set q := SmallAlgCat.domObj b
  set e := p ⊓ q
  have hpq := (proj_comm_iff_all_eq p q).mp (EhresmannSemigroup.proj_mul_comm p q)
  have hde : de p q = e := Proj.ext hpq.2.2.2.1
  have hth : th q p = e := Proj.ext hpq.1
  have hmid : WeakChainedProjCat.eval (chainPair (projF_de_th p q)) = e.1 := by
    rw [chainPair_congr_ehresmann hde hth _ (projF_refl e), eval_chainPair_self]
  rw [cpcMul_def]
  have har : rightRestrict a (de p q) (leqr_de_ranObj a q) =
      rightRestrict a e (leqr_inf_ran_left a b) :=
    rightRestrict_congr_ehresmann rfl hde _ _
  have hbl : leftRestrict (th q p) b (leql_th_domObj p b) =
      leftRestrict e b (leql_inf_dom_right a b) :=
    leftRestrict_congr_ehresmann hth rfl _ _
  have hstep1 : SmallAlgCat.comp (rightRestrict a (de p q) (leqr_de_ranObj a q))
      (WeakChainedProjCat.eval (chainPair (projF_de_th p q)))
      ((rightRestrict_ran _).trans (dom_eval_chainPair _ _).symm) =
      rightRestrict a e (leqr_inf_ran_left a b) := by
    refine (SmallAlgCat.comp_congr har hmid _ ?_).trans (SmallAlgCat.comp_obj_right _)
    rw [rightRestrict_ran, SmallAlgCat.Obj.dom_eq]
  exact SmallAlgCat.comp_congr hstep1 hbl _ _

end EhresmannSimplifications

/-! ### 5. Concrete nontrivial non-restriction Ehresmann witness (`ThreeElemEhresmann`) -/

/-- Three-element Ehresmann monoid `{1, e, a}` formed by adjoining an identity `1` to the
2-element left-zero band `{e, a}`, with `d 1 = 1, r 1 = 1, d e = e, r e = e, d a = 1, r a = e`.
This witnesses a nontrivial Ehresmann semigroup in which `leql e a` holds while `¬ leqr e a`. -/
inductive ThreeElemEhresmann : Type
  /-- Identity element `1`. -/ | one
  /-- Idempotent projection `e`. -/ | e
  /-- Non-projection element `a` with `d a = 1` and `r a = e`. -/ | a
  deriving DecidableEq

namespace ThreeElemEhresmann

/-- `ThreeElemEhresmann` is nontrivial. -/
instance instNontrivial : Nontrivial ThreeElemEhresmann := ⟨⟨one, e, by decide⟩⟩

/-- Multiplication table on `ThreeElemEhresmann`: `one` is identity and `{e, a}` is left-zero. -/
def mulFun : ThreeElemEhresmann → ThreeElemEhresmann → ThreeElemEhresmann
  | one, y => y
  | x, one => x
  | e, _ => e
  | a, _ => a

/-- Domain projection on `ThreeElemEhresmann`. -/
def dFun : ThreeElemEhresmann → ThreeElemEhresmann
  | one => one
  | e => e
  | a => one

/-- Range projection on `ThreeElemEhresmann`. -/
def rFun : ThreeElemEhresmann → ThreeElemEhresmann
  | one => one
  | e => e
  | a => e

/-- `EhresmannSemigroup` structure on `ThreeElemEhresmann`. -/
instance instEhresmannSemigroup : EhresmannSemigroup ThreeElemEhresmann where
  mul := mulFun
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  d := dFun
  r := rFun
  d_mul x := by cases x <;> rfl
  mul_r x := by cases x <;> rfl
  d_mul_eq x y := by cases x <;> cases y <;> rfl
  r_mul_eq x y := by cases x <;> cases y <;> rfl
  d_mul_sandwich x y := by cases x <;> cases y <;> rfl
  r_mul_sandwich x y := by cases x <;> cases y <;> rfl
  r_d x := by cases x <;> rfl
  d_r x := by cases x <;> rfl
  d_mul_d_comm x y := by cases x <;> cases y <;> rfl

/-- Witness that `ThreeElemEhresmann` is a nontrivial Ehresmann semigroup in which `leql` and
`leqr` do not coincide (`e ≤ₗ a` while `¬ e ≤ᵣ a`). -/
theorem exists_leql_not_leqr :
    Nontrivial ThreeElemEhresmann ∧
      @LeftOrderedCat.leql ThreeElemEhresmann (catOfDRC ThreeElemEhresmann).toLeftOrderedCat
        e a ∧
      ¬ @RightOrderedCat.leqr ThreeElemEhresmann (catOfDRC ThreeElemEhresmann).toRightOrderedCat
        e a := by
  refine ⟨instNontrivial, ?_, ?_⟩
  · exact catOfDRC_leql_iff.mpr
      ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  · intro h
    obtain ⟨_, hmul⟩ := catOfDRC_leqr_iff.mp h
    have heq : e = a := hmul.trans rfl
    exact absurd heq (by decide)

end ThreeElemEhresmann

end Papers.arxiv_2411_06633
