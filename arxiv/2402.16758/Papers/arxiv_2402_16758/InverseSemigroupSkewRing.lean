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

public import Papers.arxiv_2402_16758.InverseSemigroupESN
public import Mathlib.Data.DFinsupp.BigOperators
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Partial Skew Inverse Semigroup Rings

Formalizes the partial skew inverse semigroup ring $A \ltimes_\alpha S = \mathcal{L}/\mathcal{N}$
from Subsection 5.2 of Lautenschlaeger and Tamusiunas (`arXiv:2402.16758`, lines 831–833):
- `PartialSkewInverseSemigroupRingPre`: the pre-quotient direct sum
  $\mathcal{L} = \bigoplus_{s \in S} A_s \delta_s$ with multiplication
  $(a_s \delta_s)(b_t \delta_t) = \alpha_s(\alpha_{s^*}(a_s) b_t) \delta_{st}$, proved associative
  whenever every ideal $A_s$ has local units (including both unital partial actions and all
  inverse-semigroup globalizations of unital partial actions by `IsISGlobalization.hasLocalUnits`).
- `skewInverseOrderIdeal`: the two-sided ideal
  $\mathcal{N} = \langle a \delta_s - a \delta_t : s \le t, a \in A_s \rangle$.
- `PartialSkewInverseSemigroupRing`: the quotient ring
  $A \ltimes_\alpha S = \mathcal{L}/\mathcal{N}$ and its universal descent and induction API
  (`mkSingle`, `mkSingle_eq_of_naturalLE`, `mkSingle_mul_mkSingle`, `liftFromSingle`,
  `induction_on`).

## Main declarations
- `Papers.arxiv_2402_16758.PartialSkewInverseSemigroupRingPre`
- `Papers.arxiv_2402_16758.skewInverseOrderIdeal`
- `Papers.arxiv_2402_16758.PartialSkewInverseSemigroupRing`
- `Papers.arxiv_2402_16758.PartialSkewInverseSemigroupRing.mkSingle`
- `Papers.arxiv_2402_16758.PartialSkewInverseSemigroupRing.liftFromSingle`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Subsection 5.2, partial skew inverse semigroup ring (lines 831–833):
    `PartialSkewInverseSemigroupRingPre`, `skewInverseOrderIdeal`,
    `PartialSkewInverseSemigroupRing`.

## Formalization Notes
None in the definition of $A \ltimes_\alpha S$ itself (see `InverseSemigroupGlobalization.lean` and
`README.md#formalization-notes` for Theorem 5.11).
-/

public section

namespace Papers.arxiv_2402_16758

open InverseSemigroup PartialInverseSemigroupAction

universe u v

/-- Pre-quotient direct sum $\mathcal{L} = \bigoplus_{s \in S} A_s \delta_s$ underlying the partial
skew inverse semigroup ring when every ideal $A_s$ has local units. -/
structure PartialSkewInverseSemigroupRingPre (S : Type u) [InverseSemigroup S]
    {A : Type v} [NonUnitalRing A] (α : PartialInverseSemigroupAction S A)
    (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x)) where
  /-- Underlying finitely supported family in $\bigoplus_{s \in S} A_s$. -/
  raw : Π₀ s : S, α.carrier s

namespace PartialSkewInverseSemigroupRingPre

section Construction

variable {S : Type u} [InverseSemigroup S] {A : Type v} [NonUnitalRing A]
  {α : PartialInverseSemigroupAction S A}
  {hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x)}

@[ext] lemma ext {x y : PartialSkewInverseSemigroupRingPre S α hloc} (h : x.raw = y.raw) :
    x = y := by
  cases x; cases y; congr

noncomputable instance instAddCommGroup :
    AddCommGroup (PartialSkewInverseSemigroupRingPre S α hloc) where
  zero := ⟨0⟩
  add x y := ⟨x.raw + y.raw⟩
  neg x := ⟨-x.raw⟩
  sub x y := ⟨x.raw - y.raw⟩
  nsmul n x := ⟨n • x.raw⟩
  zsmul z x := ⟨z • x.raw⟩
  add_assoc x y z := ext (add_assoc x.raw y.raw z.raw)
  zero_add x := ext (zero_add x.raw)
  add_zero x := ext (add_zero x.raw)
  nsmul_zero x := ext (zero_nsmul x.raw)
  nsmul_succ n x := ext (succ_nsmul x.raw n)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.raw y.raw)
  zsmul_zero' x := ext (zero_zsmul x.raw)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.raw)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.raw)
  neg_add_cancel x := ext (neg_add_cancel x.raw)
  add_comm x y := ext (add_comm x.raw y.raw)

/-- Monomial $a \delta_s \in \mathcal{L}$ for $s \in S$ and $a \in A_s$. -/
@[expose] noncomputable def single
    (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x))
    (s : S) (a : A) (ha : a ∈ α.carrier s) :
    PartialSkewInverseSemigroupRingPre S α hloc := by
  classical
  exact ⟨DFinsupp.single s ⟨a, ha⟩⟩

private lemma mulCoeff_arg_mem (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x))
    {r s : S} (a : α.carrier r) (b : α.carrier s) :
    α.actVal (star r) a.1 (α.mem_star_star a.2) * b.1 ∈ α.carrier (star r) ∧
      α.actVal (star r) a.1 (α.mem_star_star a.2) * b.1 ∈ α.carrier s :=
  ⟨(α.carrier_ideal_of_hasLocalUnits (hloc (star r))
      (α.actVal_mem (star r) a.1 (α.mem_star_star a.2))).2,
    (α.carrier_ideal_of_hasLocalUnits (hloc s) b.2).1⟩

private lemma mulCoeff_mem (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x))
    {r s : S} (a : α.carrier r) (b : α.carrier s) :
    α.actVal r (α.actVal (star r) a.1 (α.mem_star_star a.2) * b.1)
      (mulCoeff_arg_mem hloc a b).1 ∈ α.carrier (r * s) := by
  have himg : α.actVal r (α.actVal (star r) a.1 (α.mem_star_star a.2) * b.1)
      (mulCoeff_arg_mem hloc a b).1 ∈
      Set.image (fun x : α.carrier (star r) ↦ (α.act r x : A))
        {x : α.carrier (star r) | x.1 ∈ α.carrier s} :=
    ⟨⟨_, (mulCoeff_arg_mem hloc a b).1⟩, (mulCoeff_arg_mem hloc a b).2, rfl⟩
  rw [α.image_inf_eq r s] at himg
  exact himg.2

/-- Product coefficient $\alpha_r(\alpha_{r^*}(a) b) \in A_{rs}$ under local units. -/
noncomputable def mulCoeff (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x))
    (r s : S) (a : α.carrier r) (b : α.carrier s) : α.carrier (r * s) :=
  ⟨α.actVal r (α.actVal (star r) a.1 (α.mem_star_star a.2) * b.1)
    (mulCoeff_arg_mem hloc a b).1, mulCoeff_mem hloc a b⟩

lemma mulCoeff_val (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x))
    (r s : S) (a : α.carrier r) (b : α.carrier s) :
    (mulCoeff hloc r s a b).1 =
      α.actVal r (α.actVal (star r) a.1 (α.mem_star_star a.2) * b.1)
        ((α.carrier_ideal_of_hasLocalUnits (hloc (star r))
          (α.actVal_mem (star r) a.1 (α.mem_star_star a.2))).2) := by
  rfl

/-- Raw bilinear pre-multiplication $L_0 \to+ L_0 \to+ L_0$ induced by `mulCoeff` before
quotienting by the natural-order identification ideal $\mathcal{N}$. -/
noncomputable def rawMulHom
    (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x)) :
    (Π₀ s : S, α.carrier s) →+ (Π₀ s : S, α.carrier s) →+ (Π₀ s : S, α.carrier s) := by
  classical
  refine DFinsupp.liftAddHom fun r ↦
    AddMonoidHom.mk' (fun a ↦ DFinsupp.liftAddHom fun s ↦
      AddMonoidHom.mk' (fun b ↦ DFinsupp.single (r * s) (mulCoeff hloc r s a b)) ?_) ?_
  · intro b₁ b₂
    have hval : (mulCoeff hloc r s a (b₁ + b₂)).1 =
        (mulCoeff hloc r s a b₁ + mulCoeff hloc r s a b₂).1 := by
      dsimp only [mulCoeff]
      have h1 : α.actVal (star r) a.1 (α.mem_star_star a.2) * (b₁ + b₂).1 =
          α.actVal (star r) a.1 (α.mem_star_star a.2) * b₁.1 +
          α.actVal (star r) a.1 (α.mem_star_star a.2) * b₂.1 := _root_.mul_add _ _ _
      exact (α.actVal_congr h1 _
        ((α.carrier (star r)).add_mem (mulCoeff_arg_mem hloc a b₁).1
          (mulCoeff_arg_mem hloc a b₂).1)).trans
        (α.actVal_add r (mulCoeff_arg_mem hloc a b₁).1 (mulCoeff_arg_mem hloc a b₂).1)
    rw [Subtype.ext hval, DFinsupp.single_add]
  · intro a₁ a₂
    refine DFinsupp.addHom_ext' fun s ↦ AddMonoidHom.ext fun b ↦ ?_
    simp only [AddMonoidHom.comp_apply, DFinsupp.singleAddHom_apply,
      AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, DFinsupp.liftAddHom_apply_single]
    have hval : (mulCoeff hloc r s (a₁ + a₂) b).1 =
        (mulCoeff hloc r s a₁ b + mulCoeff hloc r s a₂ b).1 := by
      dsimp only [mulCoeff]
      have h1 : α.actVal (star r) (a₁ + a₂).1 (α.mem_star_star (a₁ + a₂).2) * b.1 =
          α.actVal (star r) a₁.1 (α.mem_star_star a₁.2) * b.1 +
          α.actVal (star r) a₂.1 (α.mem_star_star a₂.2) * b.1 := by
        change α.actVal (star r) (a₁.1 + a₂.1) _ * b.1 = _
        rw [α.actVal_add (star r) (α.mem_star_star a₁.2) (α.mem_star_star a₂.2), _root_.add_mul]
      exact (α.actVal_congr h1 _
        ((α.carrier (star r)).add_mem (mulCoeff_arg_mem hloc a₁ b).1
          (mulCoeff_arg_mem hloc a₂ b).1)).trans
        (α.actVal_add r (mulCoeff_arg_mem hloc a₁ b).1 (mulCoeff_arg_mem hloc a₂ b).1)
    rw [Subtype.ext hval, DFinsupp.single_add]

private lemma dfinsupp_single_heq [DecidableEq S] {s₁ s₂ : S} (h : s₁ = s₂)
    (v₁ : α.carrier s₁) (v₂ : α.carrier s₂) (hv : v₁.1 = v₂.1) :
    (DFinsupp.single s₁ v₁ : Π₀ s : S, α.carrier s) = DFinsupp.single s₂ v₂ := by
  subst h
  congr 1
  exact Subtype.ext hv

private lemma mulCoeff_assoc_val
    (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x))
    (r s t : S) (a : α.carrier r) (b : α.carrier s) (c : α.carrier t) :
    (mulCoeff hloc (r * s) t (mulCoeff hloc r s a b) c).1 =
      (mulCoeff hloc r (s * t) a (mulCoeff hloc s t b c)).1 := by
  set a' : A := α.actVal (star r) a.1 (α.mem_star_star a.2)
  set b' : A := α.actVal (star s) b.1 (α.mem_star_star b.2)
  have ha'b_r : a' * b.1 ∈ α.carrier (star r) := (mulCoeff_arg_mem hloc a b).1
  have ha'b_s : a' * b.1 ∈ α.carrier s := (mulCoeff_arg_mem hloc a b).2
  have hb'c_s : b' * c.1 ∈ α.carrier (star s) := (mulCoeff_arg_mem hloc b c).1
  set d_st : A := α.actVal s (b' * c.1) hb'c_s
  have hd_st_s : d_st ∈ α.carrier s := α.actVal_mem _ _ _
  obtain ⟨E_s, hE_s, hcov_s⟩ := hloc s
  obtain ⟨e₁, he₁, hfix_b⟩ := hcov_s b
  obtain ⟨e₂, he₂, hfix_d⟩ := hcov_s ⟨d_st, hd_st_s⟩
  obtain ⟨_, hu_fix₁, hu_fix₂⟩ := centralIdempotent_sup (hE_s e₁ he₁) (hE_s e₂ he₂)
  set u : α.carrier s := e₁ + e₂ - e₁ * e₂
  have hub : u.1 * b.1 = b.1 := congrArg Subtype.val (hu_fix₁ b hfix_b)
  have hud : u.1 * d_st = d_st := congrArg Subtype.val (hu_fix₂ ⟨d_st, hd_st_s⟩ hfix_d)
  set y₁ : A := α.actVal (star s) (a' * b.1) (α.mem_star_star ha'b_s)
  have hy₁_sstar : y₁ ∈ α.carrier (star s) := α.actVal_mem _ _ _
  have hy₁_act : α.actVal s y₁ hy₁_sstar = a' * b.1 := α.actVal_actVal_star s (a' * b.1) ha'b_s
  have hy₁_rsstar : y₁ ∈ α.carrier (star (r * s)) := by
    have himg : y₁ ∈ Set.image (fun x : α.carrier (star (star s)) ↦ (α.act (star s) x : A))
        {x : α.carrier (star (star s)) | x.1 ∈ α.carrier (star r)} :=
      ⟨⟨a' * b.1, α.mem_star_star ha'b_s⟩, ha'b_r, rfl⟩
    rw [α.image_inf_eq (star s) (star r), ← star_mul] at himg
    exact himg.2
  have h1 : α.actVal (star (r * s)) (mulCoeff hloc r s a b).1
      (α.mem_star_star (mulCoeff hloc r s a b).2) = y₁ := by
    have hact_s : α.actVal s y₁ hy₁_sstar ∈ α.carrier (star r) := hy₁_act.symm ▸ ha'b_r
    have hc := α.act_comp hy₁_sstar hact_s hy₁_rsstar
    have heq_ab : (mulCoeff hloc r s a b).1 = α.actVal (r * s) y₁ hy₁_rsstar :=
      (α.actVal_congr hy₁_act.symm ha'b_r hact_s).trans hc
    exact (α.actVal_congr heq_ab _ _).trans (α.actVal_star_actVal (r * s) y₁ hy₁_rsstar)
  have ha'u_s : a' * u.1 ∈ α.carrier s := (α.carrier_ideal_of_hasLocalUnits (hloc s) u.2).1
  set u' : A := α.actVal (star s) (a' * u.1) (α.mem_star_star ha'u_s)
  have hu'_sstar : u' ∈ α.carrier (star s) := α.actVal_mem _ _ _
  have hy₁_eq : y₁ = u' * b' := by
    have ha'b_eq : a' * b.1 = (a' * u.1) * b.1 := by rw [_root_.mul_assoc, hub]
    exact (α.actVal_congr ha'b_eq _
      (α.mem_star_star ((α.carrier s).mul_mem ha'u_s b.2))).trans
      (α.actVal_mul (star s) (α.mem_star_star ha'u_s) (α.mem_star_star b.2))
  have hy₁c_sstar : y₁ * c.1 ∈ α.carrier (star s) :=
    (α.carrier_ideal_of_hasLocalUnits (hloc (star s)) hy₁_sstar).2
  have hy₁c_rsstar : y₁ * c.1 ∈ α.carrier (star (r * s)) :=
    (α.carrier_ideal_of_hasLocalUnits (hloc (star (r * s))) hy₁_rsstar).2
  have hact_y₁c : α.actVal s (y₁ * c.1) hy₁c_sstar = a' * d_st := by
    have hy₁c_eq : y₁ * c.1 = u' * (b' * c.1) := by rw [hy₁_eq, _root_.mul_assoc]
    calc α.actVal s (y₁ * c.1) hy₁c_sstar
        = α.actVal s (u' * (b' * c.1)) ((α.carrier (star s)).mul_mem hu'_sstar hb'c_s) :=
            α.actVal_congr hy₁c_eq _ _
      _ = α.actVal s u' hu'_sstar * d_st := α.actVal_mul s hu'_sstar hb'c_s
      _ = (a' * u.1) * d_st := by rw [α.actVal_actVal_star s (a' * u.1) ha'u_s]
      _ = a' * (u.1 * d_st) := _root_.mul_assoc _ _ _
      _ = a' * d_st := by rw [hud]
  have ha'd_r : a' * d_st ∈ α.carrier (star r) :=
    (mulCoeff_arg_mem hloc a (mulCoeff hloc s t b c)).1
  have hact_y₁c_r : α.actVal s (y₁ * c.1) hy₁c_sstar ∈ α.carrier (star r) :=
    hact_y₁c.symm ▸ ha'd_r
  have hc_final := α.act_comp hy₁c_sstar hact_y₁c_r hy₁c_rsstar
  dsimp only [mulCoeff]
  exact (α.actVal_congr (congrArg (· * c.1) h1) _ hy₁c_rsstar).trans
    (hc_final.symm.trans (α.actVal_congr hact_y₁c hact_y₁c_r ha'd_r))

/-- `NonUnitalRing` structure on $\mathcal{L} = \bigoplus_{s \in S} A_s \delta_s$ whenever every
ideal $A_s$ has local units. -/
noncomputable instance instNonUnitalRing :
    NonUnitalRing (PartialSkewInverseSemigroupRingPre S α hloc) where
  toAddCommGroup := instAddCommGroup
  mul x y := ⟨rawMulHom hloc x.raw y.raw⟩
  left_distrib x y z := ext (map_add (rawMulHom hloc x.raw) y.raw z.raw)
  right_distrib x y z := ext (by
    change (rawMulHom hloc (x.raw + y.raw)) z.raw =
      rawMulHom hloc x.raw z.raw + rawMulHom hloc y.raw z.raw
    rw [map_add, AddMonoidHom.add_apply])
  zero_mul x := ext (by
    change (rawMulHom hloc 0) x.raw = 0
    rw [map_zero, AddMonoidHom.zero_apply])
  mul_zero x := ext (map_zero (rawMulHom hloc x.raw))
  mul_assoc x y z := ext (by
    classical
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    change rawMulHom hloc (rawMulHom hloc x y) z = rawMulHom hloc x (rawMulHom hloc y z)
    induction x using DFinsupp.induction generalizing y z with
    | h0 => simp only [map_zero, AddMonoidHom.zero_apply]
    | ha r a x' _ _ ihx =>
      simp only [map_add, AddMonoidHom.add_apply, ihx y z]
      congr 1
      induction y using DFinsupp.induction generalizing z with
      | h0 => simp only [map_zero, AddMonoidHom.zero_apply]
      | ha s b y' _ _ ihy =>
        simp only [map_add, AddMonoidHom.add_apply, ihy z]
        congr 1
        induction z using DFinsupp.induction with
        | h0 => simp only [map_zero]
        | ha t c z' _ _ ihz =>
          simp only [map_add, ihz]
          congr 1
          simp only [rawMulHom, DFinsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply]
          exact dfinsupp_single_heq (_root_.mul_assoc r s t) _ _
            (mulCoeff_assoc_val hloc r s t a b c))

lemma single_mul_single_of_eq
    (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x))
    (r s : S) {a b c : A} (ha : a ∈ α.carrier r) (hb : b ∈ α.carrier s)
    (hc : c ∈ α.carrier (r * s))
    (heq : ∀ (ha' : α.actVal (star r) a (α.mem_star_star ha) * b ∈ α.carrier (star r)),
      α.actVal r (α.actVal (star r) a (α.mem_star_star ha) * b) ha' = c) :
    single hloc r a ha * single hloc s b hb = single hloc (r * s) c hc := by
  classical
  apply ext
  change rawMulHom hloc (single hloc r a ha).raw (single hloc s b hb).raw =
    (single hloc (r * s) c hc).raw
  have hr : (single hloc r a ha).raw = DFinsupp.single r ⟨a, ha⟩ := by simp only [single]
  have hs : (single hloc s b hb).raw = DFinsupp.single s ⟨b, hb⟩ := by simp only [single]
  have hrs : (single hloc (r * s) c hc).raw = DFinsupp.single (r * s) ⟨c, hc⟩ := by
    simp only [single]
  rw [hr, hs, hrs]
  simp only [rawMulHom, DFinsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply]
  congr 1
  exact Subtype.ext (heq _)

end Construction

end PartialSkewInverseSemigroupRingPre

/-- Order-compatibility ideal $\mathcal{N} = \langle a \delta_s - a \delta_t : s \le t,
a \in A_s \rangle$ of $\mathcal{L} = \bigoplus_{s \in S} A_s \delta_s$. -/
@[expose] noncomputable def skewInverseOrderIdeal (S : Type u) [InverseSemigroup S]
    {A : Type v} [NonUnitalRing A] (α : PartialInverseSemigroupAction S A)
    (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x)) :
    TwoSidedIdeal (PartialSkewInverseSemigroupRingPre S α hloc) :=
  TwoSidedIdeal.span
    {x : PartialSkewInverseSemigroupRingPre S α hloc |
      ∃ (s t : S) (hle : NaturalLE s t) (a : A) (ha : a ∈ α.carrier s),
        x = PartialSkewInverseSemigroupRingPre.single hloc s a ha -
          PartialSkewInverseSemigroupRingPre.single hloc t a (α.carrier_mono hle ha)}

/-- The *partial skew inverse semigroup ring* $A \ltimes_\alpha S = \mathcal{L}/\mathcal{N}$ for
any partial action $\alpha$ whose ideals $A_s$ have local units. -/
@[expose] def PartialSkewInverseSemigroupRing (S : Type u) [InverseSemigroup S]
    {A : Type v} [NonUnitalRing A] (α : PartialInverseSemigroupAction S A)
    (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x)) : Type (max u v) :=
  PartialSkewInverseSemigroupRingPre S α hloc ⧸ skewInverseOrderIdeal S α hloc

/-- `NonUnitalRing` structure on $A \ltimes_\alpha S = \mathcal{L}/\mathcal{N}$. -/
noncomputable instance instNonUnitalRingPartialSkewInverseSemigroupRing
    (S : Type u) [InverseSemigroup S] {A : Type v} [NonUnitalRing A]
    (α : PartialInverseSemigroupAction S A)
    (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x)) :
    NonUnitalRing (PartialSkewInverseSemigroupRing S α hloc) :=
  TwoSidedIdeal.Quotient.nonUnitalRing (skewInverseOrderIdeal S α hloc)

namespace PartialSkewInverseSemigroupRing

section API

variable (S : Type u) [InverseSemigroup S] {A : Type v} [NonUnitalRing A]
  (α : PartialInverseSemigroupAction S A)
  (hloc : ∀ x : S, PartialGroupoidAction.HasLocalUnits (α.carrier x))

/-- Canonical quotient map $\mathcal{L} \to A \ltimes_\alpha S$. -/
@[expose] noncomputable def mk :
    PartialSkewInverseSemigroupRingPre S α hloc →ₙ+*
      PartialSkewInverseSemigroupRing S α hloc :=
  TwoSidedIdeal.Quotient.mk (skewInverseOrderIdeal S α hloc)

lemma mk_surjective : Function.Surjective (mk S α hloc) :=
  TwoSidedIdeal.Quotient.mk_surjective (skewInverseOrderIdeal S α hloc)

/-- Image $\overline{a \delta_s} \in A \ltimes_\alpha S$ of a monomial $a \delta_s$. -/
@[expose] noncomputable def mkSingle (s : S) (a : A) (ha : a ∈ α.carrier s) :
    PartialSkewInverseSemigroupRing S α hloc :=
  mk S α hloc (PartialSkewInverseSemigroupRingPre.single hloc s a ha)

@[simp] lemma mkSingle_zero (s : S) :
    mkSingle S α hloc s 0 (α.carrier s).zero_mem = 0 := by
  have h0 : PartialSkewInverseSemigroupRingPre.single hloc s 0 (α.carrier s).zero_mem = 0 := by
    classical
    apply PartialSkewInverseSemigroupRingPre.ext
    have hs : (PartialSkewInverseSemigroupRingPre.single hloc s 0 (α.carrier s).zero_mem).raw =
        DFinsupp.single s 0 := by simp only [PartialSkewInverseSemigroupRingPre.single]; rfl
    exact hs.trans (DFinsupp.single_zero s)
  change mk S α hloc _ = 0
  rw [h0, map_zero]

lemma mkSingle_add (s : S) {a b : A} (ha : a ∈ α.carrier s) (hb : b ∈ α.carrier s) :
    mkSingle S α hloc s (a + b) ((α.carrier s).add_mem ha hb) =
      mkSingle S α hloc s a ha + mkSingle S α hloc s b hb := by
  have hadd : PartialSkewInverseSemigroupRingPre.single hloc s (a + b)
      ((α.carrier s).add_mem ha hb) =
      PartialSkewInverseSemigroupRingPre.single hloc s a ha +
        PartialSkewInverseSemigroupRingPre.single hloc s b hb := by
    classical
    apply PartialSkewInverseSemigroupRingPre.ext
    let xa : α.carrier s := ⟨a, ha⟩
    let xb : α.carrier s := ⟨b, hb⟩
    have hab : (PartialSkewInverseSemigroupRingPre.single hloc s (a + b)
        ((α.carrier s).add_mem ha hb)).raw = DFinsupp.single s (xa + xb) := by
      simp only [PartialSkewInverseSemigroupRingPre.single]; rfl
    have ha' : (PartialSkewInverseSemigroupRingPre.single hloc s a ha).raw =
        DFinsupp.single s xa := by simp only [PartialSkewInverseSemigroupRingPre.single]; rfl
    have hb' : (PartialSkewInverseSemigroupRingPre.single hloc s b hb).raw =
        DFinsupp.single s xb := by simp only [PartialSkewInverseSemigroupRingPre.single]; rfl
    change (PartialSkewInverseSemigroupRingPre.single hloc s (a + b) _).raw =
      (PartialSkewInverseSemigroupRingPre.single hloc s a ha).raw +
        (PartialSkewInverseSemigroupRingPre.single hloc s b hb).raw
    rw [hab, ha', hb', DFinsupp.single_add]
  change mk S α hloc _ = mk S α hloc _ + mk S α hloc _
  rw [hadd, map_add]

lemma mkSingle_eq_of_naturalLE {s t : S} (hle : NaturalLE s t) {a : A} (ha : a ∈ α.carrier s) :
    mkSingle S α hloc s a ha = mkSingle S α hloc t a (α.carrier_mono hle ha) :=
  (TwoSidedIdeal.Quotient.eq (I := skewInverseOrderIdeal S α hloc)).mpr
    (TwoSidedIdeal.subset_span ⟨s, t, hle, a, ha, rfl⟩)

lemma mkSingle_mul_mkSingle (r s : S) {a b c : A}
    (ha : a ∈ α.carrier r) (hb : b ∈ α.carrier s) (hc : c ∈ α.carrier (r * s))
    (heq : ∀ (ha' : α.actVal (star r) a (α.mem_star_star ha) * b ∈ α.carrier (star r)),
      α.actVal r (α.actVal (star r) a (α.mem_star_star ha) * b) ha' = c) :
    mkSingle S α hloc r a ha * mkSingle S α hloc s b hb = mkSingle S α hloc (r * s) c hc := by
  change mk S α hloc _ * mk S α hloc _ = mk S α hloc _
  rw [← map_mul, PartialSkewInverseSemigroupRingPre.single_mul_single_of_eq hloc r s ha hb hc heq]

/-- Pre-quotient ring homomorphism $\mathcal{L} \to C$ induced by an order- and product-compatible
family of additive maps $A_s \to C$. -/
noncomputable def liftPreHom {C : Type*} [NonUnitalRing C]
    (f : ∀ s : S, α.carrier s →+ C)
    (hmul : ∀ (r s : S) (a : α.carrier r) (b : α.carrier s),
      f (r * s) (PartialSkewInverseSemigroupRingPre.mulCoeff hloc r s a b) = f r a * f s b) :
    PartialSkewInverseSemigroupRingPre S α hloc →ₙ+* C := by
  classical
  exact
    { toFun := fun x ↦ DFinsupp.liftAddHom f x.raw
      map_zero' := map_zero (DFinsupp.liftAddHom f)
      map_add' := fun x y ↦ map_add (DFinsupp.liftAddHom f) x.raw y.raw
      map_mul' := fun x y ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        change DFinsupp.liftAddHom f (PartialSkewInverseSemigroupRingPre.rawMulHom hloc x y) =
          DFinsupp.liftAddHom f x * DFinsupp.liftAddHom f y
        induction x using DFinsupp.induction generalizing y with
        | h0 => simp only [map_zero, AddMonoidHom.zero_apply, zero_mul]
        | ha r a x' _ _ ihx =>
          simp only [map_add, AddMonoidHom.add_apply, add_mul, ihx y]
          congr 1
          induction y using DFinsupp.induction with
          | h0 => simp only [map_zero, mul_zero]
          | ha s b y' _ _ ihy =>
            simp only [map_add, mul_add, ihy]
            congr 1
            simp only [PartialSkewInverseSemigroupRingPre.rawMulHom,
              DFinsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply]
            exact hmul r s a b }

private lemma liftPreHom_single {C : Type*} [NonUnitalRing C]
    (f : ∀ s : S, α.carrier s →+ C)
    (hmul : ∀ (r s : S) (a : α.carrier r) (b : α.carrier s),
      f (r * s) (PartialSkewInverseSemigroupRingPre.mulCoeff hloc r s a b) = f r a * f s b)
    (s : S) (a : A) (ha : a ∈ α.carrier s) :
    liftPreHom S α hloc f hmul (PartialSkewInverseSemigroupRingPre.single hloc s a ha) =
      f s ⟨a, ha⟩ := by
  classical
  unfold liftPreHom
  change DFinsupp.liftAddHom f (PartialSkewInverseSemigroupRingPre.single hloc s a ha).raw =
    f s ⟨a, ha⟩
  have hs : (PartialSkewInverseSemigroupRingPre.single hloc s a ha).raw =
      DFinsupp.single s ⟨a, ha⟩ := by simp only [PartialSkewInverseSemigroupRingPre.single]
  rw [hs, DFinsupp.liftAddHom_apply_single]

/-- Universal descent of a non-unital ring homomorphism out of $A \ltimes_\alpha S$ from its values
on monomials $a \delta_s$. -/
noncomputable def liftFromSingle {C : Type*} [NonUnitalRing C]
    (f : ∀ s : S, α.carrier s →+ C)
    (hmul : ∀ (r s : S) (a : α.carrier r) (b : α.carrier s),
      f (r * s) (PartialSkewInverseSemigroupRingPre.mulCoeff hloc r s a b) = f r a * f s b)
    (hord : ∀ ⦃s t : S⦄ (hle : NaturalLE s t) (a : A) (ha : a ∈ α.carrier s),
      f s ⟨a, ha⟩ = f t ⟨a, α.carrier_mono hle ha⟩) :
    PartialSkewInverseSemigroupRing S α hloc →ₙ+* C := by
  refine TwoSidedIdeal.Quotient.lift (skewInverseOrderIdeal S α hloc)
    (liftPreHom S α hloc f hmul) fun x hx ↦ ?_
  induction hx using TwoSidedIdeal.span_induction with
  | mem y hy =>
    obtain ⟨s, t, hle, a, ha, rfl⟩ := hy
    rw [map_sub, liftPreHom_single, liftPreHom_single, hord hle a ha, sub_self]
  | zero => exact map_zero _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | neg _ _ ih => rw [map_neg, ih, neg_zero]
  | left_absorb _ _ _ ih => simp only [map_mul, ih, mul_zero]
  | right_absorb _ _ _ ih => simp only [map_mul, ih, zero_mul]

lemma liftFromSingle_mkSingle {C : Type*} [NonUnitalRing C]
    (f : ∀ s : S, α.carrier s →+ C)
    (hmul : ∀ (r s : S) (a : α.carrier r) (b : α.carrier s),
      f (r * s) (PartialSkewInverseSemigroupRingPre.mulCoeff hloc r s a b) = f r a * f s b)
    (hord : ∀ ⦃s t : S⦄ (hle : NaturalLE s t) (a : A) (ha : a ∈ α.carrier s),
      f s ⟨a, ha⟩ = f t ⟨a, α.carrier_mono hle ha⟩)
    (s : S) (a : A) (ha : a ∈ α.carrier s) :
    liftFromSingle S α hloc f hmul hord (mkSingle S α hloc s a ha) = f s ⟨a, ha⟩ :=
  (TwoSidedIdeal.Quotient.lift_mk (skewInverseOrderIdeal S α hloc)
    (liftPreHom S α hloc f hmul) _
    (PartialSkewInverseSemigroupRingPre.single hloc s a ha)).trans
    (liftPreHom_single S α hloc f hmul s a ha)

lemma induction_on {P : PartialSkewInverseSemigroupRing S α hloc → Prop}
    (h0 : P 0) (hsingle : ∀ (s : S) (a : A) (ha : a ∈ α.carrier s), P (mkSingle S α hloc s a ha))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (z : PartialSkewInverseSemigroupRing S α hloc) : P z := by
  classical
  obtain ⟨⟨x⟩, rfl⟩ := mk_surjective S α hloc z
  induction x using DFinsupp.induction with
  | h0 => exact (map_zero (mk S α hloc)) ▸ h0
  | ha s a x' _ _ ih =>
    have hsum : (⟨DFinsupp.single s a + x'⟩ : PartialSkewInverseSemigroupRingPre S α hloc) =
        PartialSkewInverseSemigroupRingPre.single hloc s a.1 a.2 + ⟨x'⟩ := by
      apply PartialSkewInverseSemigroupRingPre.ext
      change DFinsupp.single s a + x' =
        (PartialSkewInverseSemigroupRingPre.single hloc s a.1 a.2).raw + x'
      have hs : (PartialSkewInverseSemigroupRingPre.single hloc s a.1 a.2).raw =
          DFinsupp.single s a := by simp only [PartialSkewInverseSemigroupRingPre.single]
      rw [hs]
    rw [hsum, map_add]
    exact hadd _ _ (hsingle s a.1 a.2) ih

end API

end PartialSkewInverseSemigroupRing

end Papers.arxiv_2402_16758
