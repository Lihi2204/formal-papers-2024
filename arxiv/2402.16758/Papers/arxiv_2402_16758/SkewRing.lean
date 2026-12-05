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
public import Mathlib.Data.DFinsupp.BigOperators
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Partial Skew Groupoid Rings and Partial Skew Ordered Groupoid Rings

Formalizes the partial skew groupoid ring $A \ltimes_\alpha \mathcal{G} = \bigoplus_{g \in
\mathcal{G}} A_g \delta_g$, its associativity under unitality or globality, its multiplicative
identity when $\mathcal{G}_0$ is finite, and the partial skew ordered groupoid ring
$A \ltimes_\alpha^o \mathcal{G} = (A \ltimes_\alpha \mathcal{G}) / N$ from Section 2 of
Lautenschlaeger and Tamusiunas (`arXiv:2402.16758`).

## Main declarations
- `Papers.arxiv_2402_16758.PartialSkewGroupoidRing`: $A \ltimes_\alpha \mathcal{G}$.
- `Papers.arxiv_2402_16758.PartialSkewGroupoidRing.single`: monomial $a \delta_g$.
- `Papers.arxiv_2402_16758.PartialSkewGroupoidRing.mul_assoc_of_isUnital`: associativity
  when $\alpha$ is unital.
- `Papers.arxiv_2402_16758.PartialSkewGroupoidRing.nonUnitalRingOfIsUnital`,
  `Papers.arxiv_2402_16758.PartialSkewGroupoidRing.ringOfIsUnitalFinite`: ring structures.
- `Papers.arxiv_2402_16758.skewOrderIdeal`,
  `Papers.arxiv_2402_16758.PartialSkewOrderedGroupoidRing`: $A \ltimes_\alpha^o \mathcal{G}$.
- `Papers.arxiv_2402_16758.instRingSkewOrderedOfFinite`: unital ring structure on
  $A \ltimes_\alpha^o \mathcal{G}$ when $\alpha$ is unital and $\mathcal{G}_0$ is finite.

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Section 2, partial skew groupoid ring & Definition 2.3 (lines 144–156):
    `PartialSkewGroupoidRing`, `PartialSkewGroupoidRing.mul_assoc_of_isUnital`,
    `PartialSkewGroupoidRing.ringOfIsUnitalFinite`, `skewOrderIdeal`,
    `PartialSkewOrderedGroupoidRing`, `instRingSkewOrderedOfFinite`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

universe u v

/-- The *partial skew groupoid ring* $A \ltimes_\alpha \mathcal{G} = \bigoplus_{g \in \mathcal{G}}
A_g \delta_g$, modeled as finitely supported dependent functions `Π₀ g : G, α.carrier g`. -/
abbrev PartialSkewGroupoidRing {G : Type u} (𝒢 : PartialGroupoid G)
    {A : Type v} [NonUnitalRing A] (α : PartialGroupoidAction 𝒢 A) :=
  Π₀ g : G, α.carrier g

namespace PartialSkewGroupoidRing

section Construction

variable {G : Type u} {𝒢 : PartialGroupoid G} {A : Type v} [NonUnitalRing A]
  {α : PartialGroupoidAction 𝒢 A}

/-- Monomial element $a \delta_g \in A \ltimes_\alpha \mathcal{G}$ for $a \in A_g$. -/
noncomputable def single (g : G) (a : A) (ha : a ∈ α.carrier g) : PartialSkewGroupoidRing 𝒢 α := by
  classical exact DFinsupp.single g ⟨a, ha⟩

lemma single_add (g : G) {a b : A} (ha : a ∈ α.carrier g) (hb : b ∈ α.carrier g) :
    single (α := α) g (a + b) ((α.carrier g).add_mem ha hb) =
      single g a ha + single g b hb := by
  classical
  simp only [single, ← DFinsupp.single_add]
  rfl

lemma single_zero (g : G) :
    single (α := α) g 0 (α.carrier g).zero_mem = 0 := by
  classical
  simp only [single]
  exact DFinsupp.single_zero g

lemma single_heq {g₁ g₂ : G} (hg : g₁ = g₂) {a₁ a₂ : A} (ha : a₁ = a₂)
    (h₁ : a₁ ∈ α.carrier g₁) (h₂ : a₂ ∈ α.carrier g₂) :
    single (α := α) g₁ a₁ h₁ = single g₂ a₂ h₂ := by
  subst hg; subst ha; rfl

/-- Auxiliary product coefficient $\alpha_g(\alpha_{g^{-1}}(a) b) \in A_{gh}$ for composable
$(g, h) \in \mathcal{G}_2$, $a \in A_g$, $b \in A_h$. -/
noncomputable def mulCoeff {g h : G} (hgh : 𝒢.Comp g h) (a : α.carrier g) (b : α.carrier h) :
    α.carrier (𝒢.mul g h hgh) :=
  let a' : A := α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2)
  have ha'_inv : a' ∈ α.carrier (𝒢.inv g) := α.actVal_mem (𝒢.inv g) a.1 (α.mem_inv_inv a.2)
  have hb_ran : b.1 ∈ α.carrier (𝒢.ran (𝒢.inv g)) := by
    rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_ran h b.2
  have ha'b_inv : a' * b.1 ∈ α.carrier (𝒢.inv g) := (α.ideal_ran (𝒢.inv g) hb_ran ha'_inv).2
  have ha'_ran_h : a' ∈ α.carrier (𝒢.ran h) := by
    rw [← 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_dom g ha'_inv
  have ha'b_h : a' * b.1 ∈ α.carrier h := (α.ideal_ran h ha'_ran_h b.2).1
  ⟨α.actVal g (a' * b.1) ha'b_inv,
    ((α.mem_inf_mul_iff hgh).mpr ⟨α.actVal_mem g _ ha'b_inv, by
      rw [α.actVal_inv_actVal]; exact ⟨ha'b_inv, ha'b_h⟩⟩).2⟩

lemma mulCoeff_val {g h : G} (hgh : 𝒢.Comp g h) (a : α.carrier g) (b : α.carrier h)
    (hprod : α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2) * b.1 ∈ α.carrier (𝒢.inv g)) :
    (mulCoeff hgh a b).1 =
      α.actVal g (α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2) * b.1) hprod :=
  α.actVal_congr rfl _ hprod

/-- Product of two monomials $(a \delta_g)(b \delta_h)$ in $A \ltimes_\alpha \mathcal{G}$. -/
noncomputable def singleMul (g h : G) (a : α.carrier g) (b : α.carrier h) :
    PartialSkewGroupoidRing 𝒢 α := by
  classical
  exact if hgh : 𝒢.Comp g h then DFinsupp.single (𝒢.mul g h hgh) (mulCoeff hgh a b) else 0

private noncomputable def mulRightAddHom (g : G) (a : α.carrier g) :
    PartialSkewGroupoidRing 𝒢 α →+ PartialSkewGroupoidRing 𝒢 α := by
  classical
  exact DFinsupp.sumAddHom fun h ↦
    { toFun := fun b ↦ singleMul g h a b
      map_zero' := by
        simp only [singleMul]
        split_ifs with hgh
        · have : mulCoeff hgh a 0 = 0 := Subtype.ext (by simp [mulCoeff])
          rw [this, DFinsupp.single_zero]
        · rfl
      map_add' := fun b₁ b₂ ↦ by
        simp only [singleMul]
        split_ifs with hgh
        · rw [← DFinsupp.single_add]
          congr 1
          refine Subtype.ext ?_
          have h1 := (α.ideal_ran (𝒢.inv g)
            (by rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_ran h b₁.2)
            (α.actVal_mem (𝒢.inv g) a.1 (α.mem_inv_inv a.2))).2
          have h2 := (α.ideal_ran (𝒢.inv g)
            (by rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_ran h b₂.2)
            (α.actVal_mem (𝒢.inv g) a.1 (α.mem_inv_inv a.2))).2
          exact (α.actVal_congr (_root_.mul_add _ _ _) _
            ((α.carrier (𝒢.inv g)).add_mem h1 h2)).trans (α.actVal_add g h1 h2)
        · rw [add_zero] }

/-- Biadditive multiplication homomorphism on $A \ltimes_\alpha \mathcal{G}$. -/
noncomputable def mulBilin :
    PartialSkewGroupoidRing 𝒢 α →+
      (PartialSkewGroupoidRing 𝒢 α →+ PartialSkewGroupoidRing 𝒢 α) := by
  classical
  exact DFinsupp.sumAddHom fun g ↦
    { toFun := fun a ↦ mulRightAddHom g a
      map_zero' := by
        refine AddMonoidHom.ext fun x ↦ ?_
        dsimp only [mulRightAddHom]
        simp only [DFinsupp.sumAddHom_apply, singleMul, DFinsupp.sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        split_ifs with hgh
        · have : mulCoeff hgh 0 (x k) = 0 := Subtype.ext (by simp [mulCoeff])
          rw [this, DFinsupp.single_zero]
        · rfl
      map_add' := fun a₁ a₂ ↦ by
        refine AddMonoidHom.ext fun x ↦ ?_
        dsimp only [mulRightAddHom]
        simp only [DFinsupp.sumAddHom_apply, AddMonoidHom.add_apply, singleMul]
        rw [← DFinsupp.sum_add]
        dsimp only [DFinsupp.sum, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hgh
        · rw [← DFinsupp.single_add]
          congr 1
          refine Subtype.ext ?_
          have ha1 := α.actVal_mem (𝒢.inv g) a₁.1 (α.mem_inv_inv a₁.2)
          have ha2 := α.actVal_mem (𝒢.inv g) a₂.1 (α.mem_inv_inv a₂.2)
          have hxk : (x k).1 ∈ α.carrier (𝒢.ran (𝒢.inv g)) := by
            rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_ran k (x k).2
          have h1 := (α.ideal_ran (𝒢.inv g) hxk ha1).2
          have h2 := (α.ideal_ran (𝒢.inv g) hxk ha2).2
          have heq : α.actVal (𝒢.inv g) (a₁.1 + a₂.1) (α.mem_inv_inv (a₁ + a₂).2) * (x k).1 =
              α.actVal (𝒢.inv g) a₁.1 (α.mem_inv_inv a₁.2) * (x k).1 +
                α.actVal (𝒢.inv g) a₂.1 (α.mem_inv_inv a₂.2) * (x k).1 := by
            rw [α.actVal_add (𝒢.inv g) (α.mem_inv_inv a₁.2) (α.mem_inv_inv a₂.2), _root_.add_mul]
          exact (α.actVal_congr heq _ ((α.carrier (𝒢.inv g)).add_mem h1 h2)).trans
            (α.actVal_add g h1 h2)
        · rw [add_zero] }

/-- Multiplication on $A \ltimes_\alpha \mathcal{G}$ (not yet assumed associative). -/
noncomputable instance instMul : Mul (PartialSkewGroupoidRing 𝒢 α) where
  mul x y := mulBilin x y

lemma mul_def (x y : PartialSkewGroupoidRing 𝒢 α) : x * y = mulBilin x y := rfl

lemma mul_zero_right (x : PartialSkewGroupoidRing 𝒢 α) : x * 0 = 0 :=
  map_zero (mulBilin x)

lemma zero_mul_left (y : PartialSkewGroupoidRing 𝒢 α) :
    (0 : PartialSkewGroupoidRing 𝒢 α) * y = 0 := by
  simp [mul_def]

lemma mul_add_right (x y z : PartialSkewGroupoidRing 𝒢 α) : x * (y + z) = x * y + x * z :=
  map_add (mulBilin x) y z

lemma add_mul_left (x y z : PartialSkewGroupoidRing 𝒢 α) : (x + y) * z = x * z + y * z := by
  simp [mul_def]

noncomputable instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (PartialSkewGroupoidRing 𝒢 α) where
  left_distrib := mul_add_right
  right_distrib := add_mul_left
  zero_mul := zero_mul_left
  mul_zero := mul_zero_right

lemma single_mul_single [DecidableEq G] (g h : G) (a : α.carrier g) (b : α.carrier h) :
    (DFinsupp.single g a : PartialSkewGroupoidRing 𝒢 α) * DFinsupp.single h b =
      singleMul g h a b := by
  have hdec : ‹DecidableEq G› = Classical.decEq G := Subsingleton.elim _ _
  subst hdec
  simp only [mul_def, mulBilin, mulRightAddHom, DFinsupp.sumAddHom_single, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]

private lemma single_heq_of_eq [DecidableEq G] {m1 m2 : G} (hm : m1 = m2)
    (v1 : α.carrier m1) (v2 : α.carrier m2) (hv : v1.1 = v2.1) :
    (DFinsupp.single m1 v1 : PartialSkewGroupoidRing 𝒢 α) = DFinsupp.single m2 v2 := by
  subst hm
  congr 1
  exact Subtype.ext hv

private lemma mulCoeff_assoc_val (hu : α.IsUnital) {g h k : G}
    (hgh : 𝒢.Comp g h) (hhk : 𝒢.Comp h k)
    (hghk : 𝒢.Comp (𝒢.mul g h hgh) k) (hgk : 𝒢.Comp g (𝒢.mul h k hhk))
    (a : α.carrier g) (b : α.carrier h) (c : α.carrier k) :
    (mulCoeff hghk (mulCoeff hgh a b) c : A) = (mulCoeff hgk a (mulCoeff hhk b c) : A) := by
  set a' := α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2)
  set b' := α.actVal (𝒢.inv h) b.1 (α.mem_inv_inv b.2)
  have ha'_inv : a' ∈ α.carrier (𝒢.inv g) := α.actVal_mem _ _ _
  have hb'_inv : b' ∈ α.carrier (𝒢.inv h) := α.actVal_mem _ _ _
  have ha'b_inv : a' * b.1 ∈ α.carrier (𝒢.inv g) :=
    (α.ideal_ran (𝒢.inv g) (by rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_ran h b.2)
      ha'_inv).2
  have ha'b_h : a' * b.1 ∈ α.carrier h :=
    (α.ideal_ran h (by rw [← 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_dom g ha'_inv) b.2).1
  have hb'c_inv : b' * c.1 ∈ α.carrier (𝒢.inv h) :=
    (α.ideal_ran (𝒢.inv h) (by rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hhk]; exact α.le_ran k c.2)
      hb'_inv).2
  have hb'c_k : b' * c.1 ∈ α.carrier k :=
    (α.ideal_ran k (by rw [← 𝒢.comp_iff_dom_eq_ran.mp hhk]; exact α.le_dom h hb'_inv) c.2).1
  set y1 := α.actVal (𝒢.inv h) (a' * b.1) (α.mem_inv_inv ha'b_h)
  have hy1_hinv : y1 ∈ α.carrier (𝒢.inv h) := α.actVal_mem _ _ _
  have hy1_act : α.actVal h y1 hy1_hinv = a' * b.1 := α.actVal_actVal_inv h (a' * b.1) ha'b_h
  have hy1_act_ginv : α.actVal h y1 hy1_hinv ∈ α.carrier (𝒢.inv g) := by
    rw [hy1_act]; exact ha'b_inv
  have hy1_gh_inv : y1 ∈ α.carrier (𝒢.inv (𝒢.mul g h hgh)) :=
    α.preimage_subset hgh hy1_hinv hy1_act_ginv
  have h1 : α.actVal (𝒢.inv (𝒢.mul g h hgh)) (α.actVal g (a' * b.1) ha'b_inv)
      (α.mem_inv_inv ((α.mem_inf_mul_iff hgh).mpr ⟨α.actVal_mem g _ ha'b_inv, by
        rw [α.actVal_inv_actVal]; exact ⟨ha'b_inv, ha'b_h⟩⟩).2) = y1 := by
    have hc1 := α.act_comp hgh hy1_hinv hy1_act_ginv hy1_gh_inv
    have hc2 : α.actVal g (a' * b.1) ha'b_inv = α.actVal (𝒢.mul g h hgh) y1 hy1_gh_inv :=
      (α.actVal_congr hy1_act _ ha'b_inv).symm.trans hc1
    have hinv_l := α.actVal_inv_actVal (𝒢.mul g h hgh) y1 hy1_gh_inv
    exact (α.actVal_congr hc2 _ _).trans hinv_l
  set w := y1 * c.1
  have hw_hinv : w ∈ α.carrier (𝒢.inv h) :=
    (α.ideal_ran (𝒢.inv h) (by rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hhk]; exact α.le_ran k c.2)
      hy1_hinv).2
  have hw_k : w ∈ α.carrier k :=
    (α.ideal_ran k (by rw [← 𝒢.comp_iff_dom_eq_ran.mp hhk]; exact α.le_dom h hy1_hinv) c.2).1
  have ha'1_h : a' * α.unit hu h ∈ α.carrier h :=
    (α.ideal_ran h (by rw [← 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_dom g ha'_inv)
      (α.unit_mem hu h)).1
  have ha'1_hinv : α.actVal (𝒢.inv h) (a' * α.unit hu h) (α.mem_inv_inv ha'1_h) ∈
      α.carrier (𝒢.inv h) :=
    α.actVal_mem _ _ _
  have ha'b_eq : a' * b.1 = (a' * α.unit hu h) * b.1 := by
    rw [_root_.mul_assoc, α.unit_mul_of_mem hu b.2]
  have hw_eq : w = α.actVal (𝒢.inv h) (a' * α.unit hu h) (α.mem_inv_inv ha'1_h) * (b' * c.1) := by
    dsimp only [w, y1, b']
    rw [α.actVal_congr ha'b_eq (α.mem_inv_inv ha'b_h)
      (α.mem_inv_inv ((α.carrier h).mul_mem ha'1_h b.2)),
      α.actVal_mul (𝒢.inv h) (α.mem_inv_inv ha'1_h) (α.mem_inv_inv b.2), _root_.mul_assoc]
  have hact_w : α.actVal h w hw_hinv = a' * α.actVal h (b' * c.1) hb'c_inv := by
    rw [α.actVal_congr hw_eq hw_hinv ((α.carrier (𝒢.inv h)).mul_mem ha'1_hinv hb'c_inv),
      α.actVal_mul h ha'1_hinv hb'c_inv, α.actVal_actVal_inv h _ ha'1_h, _root_.mul_assoc,
      α.unit_mul_of_mem hu (((α.mem_inf_mul_iff hhk).mpr ⟨α.actVal_mem h _ hb'c_inv, by
        rw [α.actVal_inv_actVal]; exact ⟨hb'c_inv, hb'c_k⟩⟩).1)]
  have hact_w_ginv : α.actVal h w hw_hinv ∈ α.carrier (𝒢.inv g) := by
    rw [hact_w]
    exact (α.ideal_ran (𝒢.inv g) (by
      rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]
      exact α.le_ran h (α.actVal_mem h (b' * c.1) hb'c_inv)) ha'_inv).2
  have hpre2 := α.preimage_subset hgh hw_hinv hact_w_ginv
  have hc4 := α.act_comp hgh hw_hinv hact_w_ginv hpre2
  have hc5 : α.actVal g (α.actVal h w hw_hinv) hact_w_ginv =
      α.actVal g (a' * α.actVal h (b' * c.1) hb'c_inv)
        ((α.ideal_ran (𝒢.inv g) (by
          rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]
          exact α.le_ran h (α.actVal_mem h (b' * c.1) hb'c_inv)) ha'_inv).2) :=
    α.actVal_congr hact_w hact_w_ginv _
  change α.actVal (𝒢.mul g h hgh) (α.actVal (𝒢.inv (𝒢.mul g h hgh))
      (α.actVal g (a' * b.1) ha'b_inv)
      (α.mem_inv_inv ((α.mem_inf_mul_iff hgh).mpr ⟨α.actVal_mem g _ ha'b_inv, by
        rw [α.actVal_inv_actVal]; exact ⟨ha'b_inv, ha'b_h⟩⟩).2) * c.1)
      ((α.ideal_ran (𝒢.inv (𝒢.mul g h hgh)) (by
        rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hghk]; exact α.le_ran k c.2)
        (α.actVal_mem _ _ _)).2) = _
  exact (α.actVal_congr (congrArg (· * c.1) h1) _
    ((α.ideal_ran (𝒢.inv (𝒢.mul g h hgh)) (by
      rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hghk]; exact α.le_ran k c.2)
      hy1_gh_inv).2)).trans (hc4.symm.trans hc5)

/-- Associativity of multiplication in $A \ltimes_\alpha \mathcal{G}$ when $\alpha$ is unital. -/
theorem mul_assoc_of_isUnital (hu : α.IsUnital) (x y z : PartialSkewGroupoidRing 𝒢 α) :
    (x * y) * z = x * (y * z) := by
  classical
  induction x using DFinsupp.induction generalizing y z with
  | h0 => simp only [zero_mul_left]
  | ha g a x' _ _ ihx =>
    rw [add_mul_left, add_mul_left, add_mul_left, ihx]
    congr 1
    induction y using DFinsupp.induction generalizing z with
    | h0 => simp only [mul_zero_right, zero_mul_left]
    | ha h b y' _ _ ihy =>
      rw [mul_add_right, add_mul_left, add_mul_left, mul_add_right, ihy]
      congr 1
      induction z using DFinsupp.induction with
      | h0 => simp only [mul_zero_right]
      | ha k c z' _ _ ihz =>
        rw [mul_add_right, mul_add_right, mul_add_right, ihz]
        congr 1
        simp only [single_mul_single, singleMul]
        by_cases hgh : 𝒢.Comp g h <;> by_cases hhk : 𝒢.Comp h k
        · simp only [hgh, hhk, ↓reduceDIte, single_mul_single, singleMul]
          have hghk := 𝒢.comp_mul_left hgh hhk
          have hgk := 𝒢.comp_mul_right hgh hhk
          simp only [hghk, hgk, ↓reduceDIte]
          exact single_heq_of_eq (𝒢.mul_assoc hgh hhk).symm _ _
            (mulCoeff_assoc_val hu hgh hhk hghk hgk a b c)
        · simp only [hgh, hhk, ↓reduceDIte, single_mul_single, singleMul]
          have hnot : ¬ 𝒢.Comp (𝒢.mul g h hgh) k := fun h1 ↦
            hhk ((𝒢.comp_assoc_left_iff g h k).mp (by
              simpa [𝒢.comp_def, 𝒢.mul?_eq_some hgh] using h1)).2
          simp only [hnot, ↓reduceDIte]
          exact (mul_zero_right _).symm
        · simp only [hgh, hhk, ↓reduceDIte, single_mul_single, singleMul]
          have hnot : ¬ 𝒢.Comp g (𝒢.mul h k hhk) := fun h1 ↦
            hgh ((𝒢.comp_assoc_iff g h k).mp (by
              simpa [𝒢.comp_def, 𝒢.mul?_eq_some hhk] using h1)).1
          simp only [hnot, ↓reduceDIte]
          exact zero_mul_left _
        · simp only [hgh, hhk, ↓reduceDIte]
          exact (zero_mul_left _).trans (mul_zero_right _).symm

/-- `NonUnitalRing` structure on $A \ltimes_\alpha \mathcal{G}$ when $\alpha$ is unital. -/
@[expose, instance_reducible] noncomputable def nonUnitalRingOfIsUnital (hu : α.IsUnital) :
    NonUnitalRing (PartialSkewGroupoidRing 𝒢 α) where
  toNonUnitalNonAssocRing := instNonUnitalNonAssocRing
  mul_assoc := mul_assoc_of_isUnital hu

/-- Multiplicative identity $1_{A \ltimes_\alpha \mathcal{G}} = \sum_{e \in \mathcal{G}_0}
1_e \delta_e$ when $\alpha$ is unital and $\mathcal{G}_0$ is finite. -/
@[expose] noncomputable def oneOfFinite (hu : α.IsUnital) [Fintype 𝒢.identities] :
    PartialSkewGroupoidRing 𝒢 α :=
  ∑ e : 𝒢.identities, single e.1 (α.unit hu e.1) (α.unit_mem hu e.1)

/-- `Ring` structure on $A \ltimes_\alpha \mathcal{G}$ when $\alpha$ is unital and
$\mathcal{G}_0$ is finite. -/
@[expose, instance_reducible] noncomputable def ringOfIsUnitalFinite (hu : α.IsUnital)
    [Fintype 𝒢.identities] : Ring (PartialSkewGroupoidRing 𝒢 α) :=
  let _ := nonUnitalRingOfIsUnital (α := α) hu
  { one := oneOfFinite (α := α) hu
    one_mul := fun x ↦ by
      classical
      induction x using DFinsupp.induction with
      | h0 => exact mul_zero _
      | ha g a x' _ _ ih =>
        rw [mul_add, ih]
        congr 1
        change oneOfFinite (α := α) hu * DFinsupp.single g a = DFinsupp.single g a
        rw [oneOfFinite, Finset.sum_mul]
        simp only [single]
        rw [Finset.sum_eq_single ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩]
        · simp only [single_mul_single, singleMul, 𝒢.comp_ran g, ↓reduceDIte]
          have hval :
              (mulCoeff (𝒢.comp_ran g) ⟨α.unit hu (𝒢.ran g), α.unit_mem hu (𝒢.ran g)⟩ a : A) =
                a.1 := by
            simp only [mulCoeff, α.actVal_id (𝒢.isIdentity_ran g)]
            have hinv_ran : 𝒢.inv (𝒢.ran g) = 𝒢.ran g :=
              ((𝒢.mul_left_of_isIdentity (𝒢.isIdentity_ran g)
                (𝒢.comp_self_inv (𝒢.ran g))).symm.trans (𝒢.mul_self_inv (𝒢.ran g))).trans
                (𝒢.ran_ran g)
            rw [α.actVal_id (by rw [hinv_ran]; exact 𝒢.isIdentity_ran g)]
            exact α.unit_mul_of_mem hu (α.le_ran g a.2)
          exact single_heq_of_eq (𝒢.mul_ran g (𝒢.comp_ran g)) _ _ hval
        · intro e _ hne
          simp only [single_mul_single, singleMul]
          split_ifs with hc
          · exact False.elim (hne (Subtype.ext (𝒢.ran_unique e.2 hc)))
          · rfl
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    mul_one := fun x ↦ by
      classical
      induction x using DFinsupp.induction with
      | h0 => exact zero_mul _
      | ha g a x' _ _ ih =>
        rw [add_mul, ih]
        congr 1
        change DFinsupp.single g a * oneOfFinite (α := α) hu = DFinsupp.single g a
        rw [oneOfFinite, Finset.mul_sum]
        simp only [single]
        rw [Finset.sum_eq_single ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩]
        · simp only [single_mul_single, singleMul, 𝒢.comp_dom g, ↓reduceDIte]
          have hval :
              (mulCoeff (𝒢.comp_dom g) a ⟨α.unit hu (𝒢.dom g), α.unit_mem hu (𝒢.dom g)⟩ : A) =
                a.1 := by
            simp only [mulCoeff]
            have hmul_u : α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2) * α.unit hu (𝒢.dom g) =
                α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2) :=
              α.mul_unit_of_mem hu (α.le_dom g (α.actVal_mem _ _ _))
            rw [α.actVal_congr hmul_u _ (α.actVal_mem _ _ _), α.actVal_actVal_inv g a.1 a.2]
          exact single_heq_of_eq (𝒢.mul_dom g (𝒢.comp_dom g)) _ _ hval
        · intro e _ hne
          simp only [single_mul_single, singleMul]
          split_ifs with hc
          · exact False.elim (hne (Subtype.ext (𝒢.dom_unique e.2 hc)))
          · rfl
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _)) }

lemma single_congr {g : G} {a b : A} (hab : a = b) (ha : a ∈ α.carrier g) (hb : b ∈ α.carrier g) :
    single (α := α) g a ha = single g b hb := by
  subst hab; rfl

lemma single_eq_dfinsupp (g : G) (a : A) (ha : a ∈ α.carrier g) :
    single (α := α) g a ha =
      @DFinsupp.single G (fun k ↦ α.carrier k) _ (Classical.decEq G) g ⟨a, ha⟩ := by
  unfold single; rfl

lemma single_mul_single_of_comp {g h : G} (hgh : 𝒢.Comp g h)
    (a : A) (ha : a ∈ α.carrier g) (b : A) (hb : b ∈ α.carrier h) :
    single (α := α) g a ha * single h b hb =
      single (𝒢.mul g h hgh) (mulCoeff hgh ⟨a, ha⟩ ⟨b, hb⟩).1
        (mulCoeff hgh ⟨a, ha⟩ ⟨b, hb⟩).2 := by
  classical
  simp only [single, single_mul_single, singleMul, hgh, ↓reduceDIte]

lemma single_mul_single_of_not_comp {g h : G} (hgh : ¬ 𝒢.Comp g h)
    (a : A) (ha : a ∈ α.carrier g) (b : A) (hb : b ∈ α.carrier h) :
    single (α := α) g a ha * single h b hb = 0 := by
  classical
  simp only [single, single_mul_single, singleMul, hgh, ↓reduceDIte]

lemma oneOfFinite_eq (hu : α.IsUnital) [Fintype 𝒢.identities] :
    oneOfFinite (α := α) hu =
      ∑ e : 𝒢.identities, single e.1 (α.unit hu e.1) (α.unit_mem hu e.1) := rfl

lemma mulCoeff_of_isGlobal (hg : α.IsGlobal) {g h : G} (hgh : 𝒢.Comp g h)
    (a : α.carrier g) (b : α.carrier h) :
    (mulCoeff hgh a b : A) =
      a.1 * α.actVal g b.1 (by
        rw [hg (𝒢.inv g), 𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]
        exact α.le_ran h b.2) := by
  have hb_inv : b.1 ∈ α.carrier (𝒢.inv g) := by
    rw [hg (𝒢.inv g), 𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_ran h b.2
  simp only [mulCoeff]
  rw [α.actVal_mul g (α.actVal_mem (𝒢.inv g) a.1 (α.mem_inv_inv a.2)) hb_inv,
    α.actVal_actVal_inv g a.1 a.2]

private lemma mulCoeff_assoc_val_of_isGlobal (hg : α.IsGlobal) {g h k : G}
    (hgh : 𝒢.Comp g h) (hhk : 𝒢.Comp h k)
    (hghk : 𝒢.Comp (𝒢.mul g h hgh) k) (hgk : 𝒢.Comp g (𝒢.mul h k hhk))
    (a : α.carrier g) (b : α.carrier h) (c : α.carrier k) :
    (mulCoeff hghk (mulCoeff hgh a b) c : A) = (mulCoeff hgk a (mulCoeff hhk b c) : A) := by
  have hb_inv : b.1 ∈ α.carrier (𝒢.inv g) := by
    rw [hg (𝒢.inv g), 𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_ran h b.2
  have hc_inv_h : c.1 ∈ α.carrier (𝒢.inv h) := by
    rw [hg (𝒢.inv h), 𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hhk]; exact α.le_ran k c.2
  have hc_inv_gh : c.1 ∈ α.carrier (𝒢.inv (𝒢.mul g h hgh)) := by
    rw [hg (𝒢.inv (𝒢.mul g h hgh)), 𝒢.ran_inv, 𝒢.dom_mul hgh, 𝒢.comp_iff_dom_eq_ran.mp hhk]
    exact α.le_ran k c.2
  have hact_c_inv_g : α.actVal h c.1 hc_inv_h ∈ α.carrier (𝒢.inv g) := by
    rw [hg (𝒢.inv g), 𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]
    exact α.le_ran h (α.actVal_mem h c.1 hc_inv_h)
  have hbc_inv : (mulCoeff hhk b c).1 ∈ α.carrier (𝒢.inv g) := by
    rw [hg (𝒢.inv g), 𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh, ← 𝒢.ran_mul hhk]
    exact α.le_ran (𝒢.mul h k hhk) (mulCoeff hhk b c).2
  have hcomp : α.actVal g (α.actVal h c.1 hc_inv_h) hact_c_inv_g =
      α.actVal (𝒢.mul g h hgh) c.1 hc_inv_gh := by
    simpa only [PartialGroupoidAction.actVal_def] using
      α.act_comp hgh hc_inv_h hact_c_inv_g hc_inv_gh
  rw [mulCoeff_of_isGlobal hg hghk, mulCoeff_of_isGlobal hg hgh,
    mulCoeff_of_isGlobal hg hgk,
    α.actVal_congr (mulCoeff_of_isGlobal hg hhk b c) hbc_inv
      ((α.carrier (𝒢.inv g)).mul_mem hb_inv hact_c_inv_g),
    α.actVal_mul g hb_inv hact_c_inv_g, hcomp, _root_.mul_assoc]

/-- Associativity of the skew groupoid ring $B \ltimes_\beta \mathcal{G}$ for any global action
$\beta$ (without requiring $\beta$ to be unital). -/
theorem mul_assoc_of_isGlobal (hg : α.IsGlobal) (x y z : PartialSkewGroupoidRing 𝒢 α) :
    (x * y) * z = x * (y * z) := by
  classical
  induction x using DFinsupp.induction generalizing y z with
  | h0 => simp only [zero_mul_left]
  | ha g a x' _ _ ihx =>
    rw [add_mul_left, add_mul_left, add_mul_left, ihx]
    congr 1
    induction y using DFinsupp.induction generalizing z with
    | h0 => simp only [mul_zero_right, zero_mul_left]
    | ha h b y' _ _ ihy =>
      rw [mul_add_right, add_mul_left, add_mul_left, mul_add_right, ihy]
      congr 1
      induction z using DFinsupp.induction with
      | h0 => simp only [mul_zero_right]
      | ha k c z' _ _ ihz =>
        rw [mul_add_right, mul_add_right, mul_add_right, ihz]
        congr 1
        simp only [single_mul_single, singleMul]
        by_cases hgh : 𝒢.Comp g h <;> by_cases hhk : 𝒢.Comp h k
        · simp only [hgh, hhk, ↓reduceDIte, single_mul_single, singleMul]
          have hghk := 𝒢.comp_mul_left hgh hhk
          have hgk := 𝒢.comp_mul_right hgh hhk
          simp only [hghk, hgk, ↓reduceDIte]
          exact single_heq_of_eq (𝒢.mul_assoc hgh hhk).symm _ _
            (mulCoeff_assoc_val_of_isGlobal hg hgh hhk hghk hgk a b c)
        · simp only [hgh, hhk, ↓reduceDIte, single_mul_single, singleMul]
          have hnot : ¬ 𝒢.Comp (𝒢.mul g h hgh) k := fun h1 ↦
            hhk ((𝒢.comp_assoc_left_iff g h k).mp (by
              simpa [𝒢.comp_def, 𝒢.mul?_eq_some hgh] using h1)).2
          simp only [hnot, ↓reduceDIte]
          exact (mul_zero_right _).symm
        · simp only [hgh, hhk, ↓reduceDIte, single_mul_single, singleMul]
          have hnot : ¬ 𝒢.Comp g (𝒢.mul h k hhk) := fun h1 ↦
            hgh ((𝒢.comp_assoc_iff g h k).mp (by
              simpa [𝒢.comp_def, 𝒢.mul?_eq_some hhk] using h1)).1
          simp only [hnot, ↓reduceDIte]
          exact zero_mul_left _
        · simp only [hgh, hhk, ↓reduceDIte]
          exact (zero_mul_left _).trans (mul_zero_right _).symm

/-- `NonUnitalRing` structure on $B \ltimes_\beta \mathcal{G}$ for any global action $\beta$. -/
@[expose, instance_reducible] noncomputable def nonUnitalRingOfIsGlobal (hg : α.IsGlobal) :
    NonUnitalRing (PartialSkewGroupoidRing 𝒢 α) where
  toNonUnitalNonAssocRing := instNonUnitalNonAssocRing
  mul_assoc := mul_assoc_of_isGlobal hg

end Construction
end PartialSkewGroupoidRing

/-! ### Partial Skew Ordered Groupoid Ring -/

/-- The order-compatibility ideal $N = \langle a\delta_g - a\delta_h : g \le h, a \in A_g
\subseteq A_h \rangle$ of $A \ltimes_\alpha \mathcal{G}$. -/
@[expose] noncomputable def skewOrderIdeal {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {A : Type v} [NonUnitalRing A] (α : PartialOrderedAction 𝒢 A) (hu : α.IsUnital) :
    @TwoSidedIdeal (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
      (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
        (α := α.toPartialGroupoidAction) hu).toNonUnitalNonAssocRing :=
  @TwoSidedIdeal.span (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
      (α := α.toPartialGroupoidAction) hu).toNonUnitalNonAssocRing
    {x : PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction |
      ∃ (g h : G) (hle : g ≤ h) (a : A) (ha : a ∈ α.carrier g),
        x = PartialSkewGroupoidRing.single g a ha -
          PartialSkewGroupoidRing.single h a (α.carrier_mono hle ha)}

/-- The *partial skew ordered groupoid ring* $A \ltimes_\alpha^o \mathcal{G} =
(A \ltimes_\alpha \mathcal{G}) / N$. -/
@[expose] def PartialSkewOrderedGroupoidRing {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {A : Type v} [NonUnitalRing A] (α : PartialOrderedAction 𝒢 A) (hu : α.IsUnital) :
    Type (max u v) :=
  @HasQuotient.Quotient (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
    (@TwoSidedIdeal (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
      (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
        (α := α.toPartialGroupoidAction) hu).toNonUnitalNonAssocRing)
    (@TwoSidedIdeal.instHasQuotient (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
      (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
        (α := α.toPartialGroupoidAction) hu))
    (skewOrderIdeal 𝒢 α hu)

/-- `NonUnitalRing` structure on $A \ltimes_\alpha^o \mathcal{G}$ when $\alpha$ is unital. -/
noncomputable instance instNonUnitalRingSkewOrdered
    {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {A : Type v} [NonUnitalRing A] (α : PartialOrderedAction 𝒢 A) (hu : α.IsUnital) :
    NonUnitalRing (PartialSkewOrderedGroupoidRing 𝒢 α hu) :=
  @TwoSidedIdeal.Quotient.nonUnitalRing (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital (α := α.toPartialGroupoidAction) hu)
    (skewOrderIdeal 𝒢 α hu)

/-- Unital `Ring` structure on $A \ltimes_\alpha^o \mathcal{G}$ when $\alpha$ is unital and
$\mathcal{G}_0$ is finite. -/
noncomputable instance instRingSkewOrderedOfFinite
    {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G] [Fintype 𝒢.identities]
    {A : Type v} [NonUnitalRing A] (α : PartialOrderedAction 𝒢 A) (hu : α.IsUnital) :
    Ring (PartialSkewOrderedGroupoidRing 𝒢 α hu) :=
  @TwoSidedIdeal.Quotient.ring (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.ringOfIsUnitalFinite (α := α.toPartialGroupoidAction) hu)
    (skewOrderIdeal 𝒢 α hu)

namespace PartialSkewOrderedGroupoidRing

/-- Canonical quotient map $A \ltimes_\alpha \mathcal{G} \to A \ltimes_\alpha^o \mathcal{G}$. -/
@[expose] noncomputable def mk {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {A : Type v} [NonUnitalRing A] (α : PartialOrderedAction 𝒢 A) (hu : α.IsUnital) :
    @NonUnitalRingHom (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
      (PartialSkewOrderedGroupoidRing 𝒢 α hu)
      (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
        (α := α.toPartialGroupoidAction) hu).toNonUnitalNonAssocSemiring
      inferInstance :=
  @TwoSidedIdeal.Quotient.mk (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital (α := α.toPartialGroupoidAction) hu)
    (skewOrderIdeal 𝒢 α hu)

/-- Universal descent of a non-unital ring homomorphism out of $A \ltimes_\alpha^o \mathcal{G}$. -/
@[expose] noncomputable def lift {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {A : Type v} [NonUnitalRing A] (α : PartialOrderedAction 𝒢 A) (hu : α.IsUnital)
    {C : Type*} [NonUnitalNonAssocSemiring C]
    (f : @NonUnitalRingHom (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction) C
      (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
        (α := α.toPartialGroupoidAction) hu).toNonUnitalNonAssocSemiring inferInstance)
    (hf : ∀ x ∈ skewOrderIdeal 𝒢 α hu, f x = 0) :
    PartialSkewOrderedGroupoidRing 𝒢 α hu →ₙ+* C :=
  @TwoSidedIdeal.Quotient.lift (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction) C
    (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital (α := α.toPartialGroupoidAction) hu)
    (skewOrderIdeal 𝒢 α hu) _ f hf

@[simp] lemma lift_mk {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {A : Type v} [NonUnitalRing A] (α : PartialOrderedAction 𝒢 A) (hu : α.IsUnital)
    {C : Type*} [NonUnitalNonAssocSemiring C]
    (f : @NonUnitalRingHom (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction) C
      (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
        (α := α.toPartialGroupoidAction) hu).toNonUnitalNonAssocSemiring inferInstance)
    (hf : ∀ x ∈ skewOrderIdeal 𝒢 α hu, f x = 0)
    (x : PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction) :
    lift 𝒢 α hu f hf (mk 𝒢 α hu x) = f x :=
  @TwoSidedIdeal.Quotient.lift_mk (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction) C
    (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital (α := α.toPartialGroupoidAction) hu)
    (skewOrderIdeal 𝒢 α hu) _ f hf x

lemma one_eq_mk {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G] [Fintype 𝒢.identities]
    {A : Type v} [NonUnitalRing A] (α : PartialOrderedAction 𝒢 A) (hu : α.IsUnital) :
    (1 : PartialSkewOrderedGroupoidRing 𝒢 α hu) =
      mk 𝒢 α hu (PartialSkewGroupoidRing.oneOfFinite hu) :=
  (@TwoSidedIdeal.Quotient.mk_one (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.ringOfIsUnitalFinite (α := α.toPartialGroupoidAction) hu)
    (skewOrderIdeal 𝒢 α hu)).symm

end PartialSkewOrderedGroupoidRing

/-- The order-compatibility ideal $N$ of $B \ltimes_\beta \mathcal{G}$ for any global ordered
action $\beta$ (without assuming $\beta$ is unital). -/
@[expose] noncomputable def skewOrderIdealOfIsGlobal {G : Type u} (𝒢 : PartialGroupoid G)
    [PartialOrder G]
    {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B) (hg : β.IsGlobal) :
    @TwoSidedIdeal (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
      (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal
        (α := β.toPartialGroupoidAction) hg).toNonUnitalNonAssocRing :=
  @TwoSidedIdeal.span (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal
      (α := β.toPartialGroupoidAction) hg).toNonUnitalNonAssocRing
    {x : PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction |
      ∃ (g h : G) (hle : g ≤ h) (b : B) (hb : b ∈ β.carrier g),
        x = PartialSkewGroupoidRing.single g b hb -
          PartialSkewGroupoidRing.single h b (β.carrier_mono hle hb)}

/-- The skew ordered groupoid ring $B \ltimes_\beta^o \mathcal{G}$ for any global ordered action
$\beta$ (without assuming $\beta$ is unital). -/
@[expose] def PartialSkewOrderedGroupoidRingOfIsGlobal {G : Type u} (𝒢 : PartialGroupoid G)
    [PartialOrder G] {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B)
    (hg : β.IsGlobal) : Type (max u v) :=
  @HasQuotient.Quotient (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
    (@TwoSidedIdeal (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
      (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal
        (α := β.toPartialGroupoidAction) hg).toNonUnitalNonAssocRing)
    (@TwoSidedIdeal.instHasQuotient (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
      (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal
        (α := β.toPartialGroupoidAction) hg))
    (skewOrderIdealOfIsGlobal 𝒢 β hg)

/-- `NonUnitalRing` structure on $B \ltimes_\beta^o \mathcal{G}$ for any global ordered action
$\beta$. -/
noncomputable instance instNonUnitalRingSkewOrderedOfIsGlobal
    {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B) (hg : β.IsGlobal) :
    NonUnitalRing (PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hg) :=
  @TwoSidedIdeal.Quotient.nonUnitalRing (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal (α := β.toPartialGroupoidAction) hg)
    (skewOrderIdealOfIsGlobal 𝒢 β hg)

namespace PartialSkewOrderedGroupoidRingOfIsGlobal

/-- Canonical quotient map $B \ltimes_\beta \mathcal{G} \to B \ltimes_\beta^o \mathcal{G}$. -/
@[expose] noncomputable def mk {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B) (hg : β.IsGlobal) :
    @NonUnitalRingHom (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
      (PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hg)
      (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal
        (α := β.toPartialGroupoidAction) hg).toNonUnitalNonAssocSemiring
      inferInstance :=
  @TwoSidedIdeal.Quotient.mk (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal (α := β.toPartialGroupoidAction) hg)
    (skewOrderIdealOfIsGlobal 𝒢 β hg)

lemma mk_surjective {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B) (hg : β.IsGlobal) :
    Function.Surjective (mk 𝒢 β hg) :=
  @TwoSidedIdeal.Quotient.mk_surjective (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal (α := β.toPartialGroupoidAction) hg)
    (skewOrderIdealOfIsGlobal 𝒢 β hg)

@[simp] lemma eq_zero_iff_mem {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    {B : Type v} [NonUnitalRing B] {β : PartialOrderedAction 𝒢 B} {hg : β.IsGlobal}
    {x : PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction} :
    mk 𝒢 β hg x = 0 ↔ x ∈ skewOrderIdealOfIsGlobal 𝒢 β hg :=
  @TwoSidedIdeal.Quotient.eq_zero_iff_mem (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal (α := β.toPartialGroupoidAction) hg)
    (skewOrderIdealOfIsGlobal 𝒢 β hg) x

lemma mk_eq_mk_iff {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    {B : Type v} [NonUnitalRing B] {β : PartialOrderedAction 𝒢 B} {hg : β.IsGlobal}
    {x y : PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction} :
    mk 𝒢 β hg x = mk 𝒢 β hg y ↔ x - y ∈ skewOrderIdealOfIsGlobal 𝒢 β hg :=
  @TwoSidedIdeal.Quotient.eq (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
    (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal (α := β.toPartialGroupoidAction) hg)
    (skewOrderIdealOfIsGlobal 𝒢 β hg) x y

lemma mk_zero {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B) (hg : β.IsGlobal) :
    mk 𝒢 β hg 0 = 0 :=
  (mk 𝒢 β hg).toZeroHom.map_zero'

lemma mk_add {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B) (hg : β.IsGlobal)
    (x y : PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction) :
    mk 𝒢 β hg (x + y) = mk 𝒢 β hg x + mk 𝒢 β hg y :=
  (mk 𝒢 β hg).toAddHom.map_add' x y

lemma mk_mul {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B) (hg : β.IsGlobal)
    (x y : PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction) :
    mk 𝒢 β hg (x * y) = mk 𝒢 β hg x * mk 𝒢 β hg y :=
  (mk 𝒢 β hg).map_mul' x y

lemma mk_neg {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B) (hg : β.IsGlobal)
    (x : PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction) :
    mk 𝒢 β hg (-x) = -mk 𝒢 β hg x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mk_add, neg_add_cancel, mk_zero]

end PartialSkewOrderedGroupoidRingOfIsGlobal

end Papers.arxiv_2402_16758
