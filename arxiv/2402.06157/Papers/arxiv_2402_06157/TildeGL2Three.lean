module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David G. Costanzo, Mark L. Lewis, Stefano
   Schmidt, Eyob Tsegaye, Gabe Udell, "Characterizing finite groups whose enhanced power graphs
   have universal vertices", arXiv:2402.06157, https://arxiv.org/abs/2402.06157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.PCriterion
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2402_06157.GeneralizedQuaternion
public import Papers.arxiv_2402_06157.TildeGL2ThreeCore

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Isoclinism and Recognition of $\mathrm{SL}(2, 3)$ and $\widetilde{\mathrm{GL}}_2(3)$

This module proves that the matrix group `TildeGL2Three` ($\widetilde{\mathrm{GL}}_2(3)$)
constructed in `Papers.arxiv_2402_06157.TildeGL2ThreeCore` is isoclinic to $\mathrm{GL}(2, 3)$,
establishes $|\mathrm{Aut}(Q_8)| = 24$ via the projective action of $\mathrm{GL}(2, 3)$ on
$\mathbb{P}^1(\mathbb{F}_3)$, and proves the recognition theorem identifying any finite group
$G$ with $O_2(G) \cong Q_8$, $C_G(O_2(G)) \le O_2(G)$, $O_2(G) \ne G$, and generalized
quaternion Sylow $2$-subgroups as either $\mathrm{SL}(2, 3)$ or $\widetilde{\mathrm{GL}}_2(3)$.

## Main declarations

- `IsIsoclinic`, `isIsoclinic_def`, `isIsoclinic_iff`, `isIsoclinic_tildeGL2Three_gl2_three`:
  group isoclinism and proof that $\widetilde{\mathrm{GL}}_2(3)$ is isoclinic to
  $\mathrm{GL}(2, 3)$.
- `natCard_mulAut_quaternionGroup_two`,
  `gl2_three_quotient_center_mulEquiv_perm_fin_four`: $|\mathrm{Aut}(Q_8)| = 24$ and
  $\mathrm{GL}(2, 3) / Z(\mathrm{GL}(2, 3)) \simeq_* S_4$.
- `nonempty_mulEquiv_sl2_three_or_tildeGL2Three_of_pCore_two_mulEquiv_q8`: recognition of
  $\mathrm{SL}(2, 3)$ and $\widetilde{\mathrm{GL}}_2(3)$ from $O_2(G) \cong Q_8$,
  $C_G(O_2(G)) \le O_2(G)$, $O_2(G) \ne G$, and generalized quaternion Sylow $2$-subgroups.

## Source correspondence

- `main.tex`:
  - Section 2 (line 116): $\widetilde{\mathrm{GL}}_2(3)$ is isoclinic to $\mathrm{GL}_2(3)$ with
    Sylow $2$-subgroups isomorphic to $Q_{16}$.
  - Section 2 (line 169, proof of Theorem A): recognition of $G / O_{2'}(G)$ with
    $O_2 \cong Q_8$, self-centralizing $O_2$, $O_2 \ne G$, and generalized quaternion
    Sylow $2$-subgroup as $\mathrm{SL}_2(3)$ or $\widetilde{\mathrm{GL}}_2(3)$.

## Formalization Notes

None.
-/

public section

open scoped MatrixGroups commutatorElement

namespace Papers.arxiv_2402_06157

private noncomputable def mulEquivRangeOfInjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective (f.codRestrict f.range fun a ↦ ⟨a, rfl⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

/-! ### 1. Isoclinism between `TildeGL2Three` and $\mathrm{GL}(2, 3)$ -/

/-- Two groups $G$ and $H$ are *isoclinic* (`IsIsoclinic G H`) if there exist group
isomorphisms $\varphi : G / Z(G) \simeq^* H / Z(H)$ and $\psi : [G, G] \simeq^* [H, H]$
intertwining the commutator bracket: whenever $\varphi([g_1]) = [h_1]$ and
$\varphi([g_2]) = [h_2]$, one has $\psi([g_1, g_2]) = [h_1, h_2]$. -/
def IsIsoclinic (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (φ : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H))
    (ψ : _root_.commutator G ≃* _root_.commutator H),
    ∀ g₁ g₂ : G, ∀ h₁ h₂ : H,
      φ (QuotientGroup.mk g₁) = QuotientGroup.mk h₁ →
      φ (QuotientGroup.mk g₂) = QuotientGroup.mk h₂ →
      (ψ ⟨⁅g₁, g₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁)
        (Subgroup.mem_top g₂)⟩ : H) = ⁅h₁, h₂⁆

/-- Definitional unfolding of `IsIsoclinic`. -/
theorem isIsoclinic_def (G H : Type*) [Group G] [Group H] :
    IsIsoclinic G H =
      (∃ (φ : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H))
        (ψ : _root_.commutator G ≃* _root_.commutator H),
        ∀ g₁ g₂ : G, ∀ h₁ h₂ : H,
          φ (QuotientGroup.mk g₁) = QuotientGroup.mk h₁ →
          φ (QuotientGroup.mk g₂) = QuotientGroup.mk h₂ →
          (ψ ⟨⁅g₁, g₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁)
            (Subgroup.mem_top g₂)⟩ : H) = ⁅h₁, h₂⁆) := by rfl

/-- Characterization of `IsIsoclinic`. -/
@[simp, grind =]
theorem isIsoclinic_iff (G H : Type*) [Group G] [Group H] :
    IsIsoclinic G H ↔
      ∃ (φ : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H))
        (ψ : _root_.commutator G ≃* _root_.commutator H),
        ∀ g₁ g₂ : G, ∀ h₁ h₂ : H,
          φ (QuotientGroup.mk g₁) = QuotientGroup.mk h₁ →
          φ (QuotientGroup.mk g₂) = QuotientGroup.mk h₂ →
          (ψ ⟨⁅g₁, g₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁)
            (Subgroup.mem_top g₂)⟩ : H) = ⁅h₁, h₂⁆ := Iff.rfl

/-- $\widetilde{\mathrm{GL}}_2(3)$ is isoclinic to $\mathrm{GL}(2, 3)$. -/
theorem isIsoclinic_tildeGL2Three_gl2_three :
    IsIsoclinic TildeGL2Three (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
  let φ : (TildeGL2Three ⧸ Subgroup.center TildeGL2Three) ≃*
      (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ⧸
        Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) :=
    (QuotientGroup.quotientMulEquivOfEq ker_toQuotCenterGL.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective toQuotCenterGL toQuotCenterGL_surjective)
  let e1 : _root_.commutator TildeGL2Three ≃* SL(2, ZMod 3) :=
    (MulEquiv.subgroupCongr commutator_tildeGL2Three_eq).trans
      (mulEquivRangeOfInjective slToTilde slToTilde_injective).symm
  let e2 : SL(2, ZMod 3) ≃* _root_.commutator (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
    (mulEquivRangeOfInjective Matrix.SpecialLinearGroup.toGL
      Matrix.SpecialLinearGroup.toGL_injective).trans
      (MulEquiv.subgroupCongr commutator_gl2_three_eq.symm)
  let ψ : _root_.commutator TildeGL2Three ≃*
      _root_.commutator (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := e1.trans e2
  refine ⟨φ, ψ, fun g₁ g₂ h₁ h₂ hφ₁ hφ₂ ↦ ?_⟩
  let s := e1 ⟨⁅g₁, g₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁)
    (Subgroup.mem_top g₂)⟩
  have hs : slToTilde s = ⁅g₁, g₂⁆ :=
    congrArg Subtype.val ((mulEquivRangeOfInjective slToTilde slToTilde_injective).apply_symm_apply
      ((MulEquiv.subgroupCongr commutator_tildeGL2Three_eq) ⟨⁅g₁, g₂⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)⟩))
  have hψ : (ψ ⟨⁅g₁, g₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁)
      (Subgroup.mem_top g₂)⟩ : GL (Fin 2) (ZMod 3)) = Matrix.SpecialLinearGroup.toGL s := rfl
  rw [hψ]
  exact commutator_tilde_eq_toGL g₁ g₂ h₁ h₂ hφ₁ hφ₂ s hs

/-! ### 2. The Automorphism Group $\mathrm{Aut}(Q_8) \cong \mathrm{PGL}_2(3) \cong S_4$ -/

private def p1Rep : Fin 4 → (Fin 2 → ZMod 3)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]
  | 3 => ![1, 2]

private def p1Class (v : Fin 2 → ZMod 3) : Fin 4 :=
  if v 1 = 0 then 0 else if v 0 = 0 then 1 else if v 0 = v 1 then 2 else 3

private lemma p1Rep_ne_zero : ∀ i : Fin 4, p1Rep i ≠ 0 := by decide

private lemma p1Class_p1Rep : ∀ i : Fin 4, p1Class (p1Rep i) = i := by decide

private lemma p1Class_smul :
    ∀ (c : (ZMod 3)ˣ) (v : Fin 2 → ZMod 3), v ≠ 0 → p1Class ((c : ZMod 3) • v) = p1Class v := by
  decide

private lemma p1Class_eq_iff :
    ∀ (v : Fin 2 → ZMod 3) (i : Fin 4),
      v ≠ 0 → (p1Class v = i ↔ ∃ c : (ZMod 3)ˣ, v = (c : ZMod 3) • p1Rep i) := by
  decide

private lemma gl_mulVec_ne_zero (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    {v : Fin 2 → ZMod 3} (hv : v ≠ 0) : Matrix.mulVec g.1 v ≠ 0 := by
  intro h
  apply hv
  calc v = Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) v := (Matrix.one_mulVec v).symm
    _ = Matrix.mulVec (g⁻¹.1 * g.1) v := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl
    _ = Matrix.mulVec g⁻¹.1 (Matrix.mulVec g.1 v) := (Matrix.mulVec_mulVec v g⁻¹.1 g.1).symm
    _ = 0 := by rw [h, Matrix.mulVec_zero]

private def glAction (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (i : Fin 4) : Fin 4 :=
  p1Class (Matrix.mulVec g.1 (p1Rep i))

private lemma glAction_one (i : Fin 4) : glAction 1 i = i := by
  change p1Class (Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) (p1Rep i)) = i
  rw [Matrix.one_mulVec, p1Class_p1Rep]

private lemma glAction_mul (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (i : Fin 4) :
    glAction (g₁ * g₂) i = glAction g₁ (glAction g₂ i) := by
  have hnz : Matrix.mulVec g₂.1 (p1Rep i) ≠ 0 := gl_mulVec_ne_zero g₂ (p1Rep_ne_zero i)
  obtain ⟨c, hc⟩ := (p1Class_eq_iff (Matrix.mulVec g₂.1 (p1Rep i)) (glAction g₂ i) hnz).mp rfl
  have hnz' : Matrix.mulVec g₁.1 (p1Rep (glAction g₂ i)) ≠ 0 :=
    gl_mulVec_ne_zero g₁ (p1Rep_ne_zero (glAction g₂ i))
  calc glAction (g₁ * g₂) i
      = p1Class (Matrix.mulVec g₁.1 (Matrix.mulVec g₂.1 (p1Rep i))) := by
        simp [glAction, Matrix.mulVec_mulVec]
    _ = p1Class ((c : ZMod 3) • Matrix.mulVec g₁.1 (p1Rep (glAction g₂ i))) := by
        rw [hc, Matrix.mulVec_smul]
    _ = glAction g₁ (glAction g₂ i) := p1Class_smul c _ hnz'

private def glToPerm : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* Equiv.Perm (Fin 4) where
  toFun g :=
    { toFun := glAction g
      invFun := glAction g⁻¹
      left_inv := fun i ↦ by rw [← glAction_mul, inv_mul_cancel, glAction_one]
      right_inv := fun i ↦ by rw [← glAction_mul, mul_inv_cancel, glAction_one] }
  map_one' := Equiv.ext glAction_one
  map_mul' g₁ g₂ := Equiv.ext (glAction_mul g₁ g₂)

private lemma ker_glToPerm :
    glToPerm.ker = Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    have hfix (i : Fin 4) : p1Class (Matrix.mulVec g.1 (p1Rep i)) = i :=
      congrArg (fun p : Equiv.Perm (Fin 4) ↦ p i) hg
    obtain ⟨c0, hc0⟩ :=
      (p1Class_eq_iff _ 0 (gl_mulVec_ne_zero g (p1Rep_ne_zero 0))).mp (hfix 0)
    obtain ⟨c1, hc1⟩ :=
      (p1Class_eq_iff _ 1 (gl_mulVec_ne_zero g (p1Rep_ne_zero 1))).mp (hfix 1)
    obtain ⟨c2, hc2⟩ :=
      (p1Class_eq_iff _ 2 (gl_mulVec_ne_zero g (p1Rep_ne_zero 2))).mp (hfix 2)
    have hc0_1 := congrFun hc0 1
    have hc1_0 := congrFun hc1 0
    have hc0_0 := congrFun hc0 0
    have hc1_1 := congrFun hc1 1
    have hc2_0 := congrFun hc2 0
    have hc2_1 := congrFun hc2 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p1Rep, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at hc0_1 hc0_0 hc2_0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p1Rep, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add] at hc1_0 hc1_1 hc2_1
    have h10 : g.1 1 0 = 0 := hc0_1
    have h01 : g.1 0 1 = 0 := hc1_0
    have h00 : g.1 0 0 = g.1 1 1 := by
      rw [h01, add_zero] at hc2_0
      rw [h10, zero_add] at hc2_1
      exact hc2_0.trans hc2_1.symm
    exact mem_center_gl2_three_of_scalar g h10 h01 h00
  · intro hg
    rw [mem_center_gl2_three_iff] at hg
    rcases hg with rfl | rfl
    · exact map_one glToPerm
    · refine Equiv.ext fun i ↦ ?_
      change p1Class (Matrix.mulVec glNegOne.1 (p1Rep i)) = i
      have hneg : Matrix.mulVec glNegOne.1 (p1Rep i) = ((-1 : (ZMod 3)ˣ) : ZMod 3) • p1Rep i := by
        rw [glNegOne_val]
        fin_cases i <;> decide
      rw [hneg, p1Class_smul (-1) _ (p1Rep_ne_zero i), p1Class_p1Rep]

private lemma glToPerm_surjective : Function.Surjective glToPerm := by
  have hcardZ : Nat.card (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) = 2 := by
    let e : Bool ≃ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
      { toFun := fun b ↦
          if b then ⟨glNegOne, (mem_center_gl2_three_iff _).mpr (Or.inr rfl)⟩
          else ⟨1, Subgroup.one_mem _⟩
        invFun := fun z ↦ decide (z.1 = glNegOne)
        left_inv := fun b ↦ by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
            exact fun h ↦ glNegOne_ne_one h.symm
          · simp
        right_inv := fun ⟨z, hz⟩ ↦ by
          rcases (mem_center_gl2_three_iff z).mp hz with rfl | rfl
          · change (if decide ((1 : GL (Fin 2) (ZMod 3)) = glNegOne) then _ else _) = _
            rw [decide_eq_false (fun h ↦ glNegOne_ne_one h.symm)]
            rfl
          · simp }
    rw [← Nat.card_congr e]; simp
  have eQ : (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) ≃* glToPerm.range :=
    (QuotientGroup.quotientMulEquivOfEq ker_glToPerm.symm).trans
      (QuotientGroup.quotientKerEquivRange glToPerm)
  have hmul : Nat.card glToPerm.ker * Nat.card glToPerm.range = 48 := by
    rw [← Nat.card_congr eQ.toEquiv, ker_glToPerm, ← Subgroup.index_eq_card,
      Subgroup.card_mul_index, natCard_gl2_three]
  have hcard_range : Nat.card glToPerm.range = 24 := by
    rw [ker_glToPerm, hcardZ] at hmul; omega
  have htop : glToPerm.range = ⊤ := Subgroup.eq_top_of_card_eq _
    (by rw [hcard_range, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl)
  intro p
  have hp : p ∈ glToPerm.range := htop ▸ Subgroup.mem_top p
  exact hp

private noncomputable def glQuotEquivPerm4 :
    (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) ≃* Equiv.Perm (Fin 4) :=
  (QuotientGroup.quotientMulEquivOfEq ker_glToPerm.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective glToPerm glToPerm_surjective)

private noncomputable def mulAutCongr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    MulAut A ≃* MulAut B where
  toFun α := (e.symm.trans α).trans e
  invFun β := (e.trans β).trans e.symm
  left_inv α := MulEquiv.ext fun x ↦ by simp
  right_inv β := MulEquiv.ext fun y ↦ by simp
  map_mul' α₁ α₂ := MulEquiv.ext fun y ↦ by simp

private noncomputable def glConjSLQ0 (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (q : slQ0) : slQ0 :=
  have hmem : g * Matrix.SpecialLinearGroup.toGL q.1 * g⁻¹ ∈
      slQ0.map Matrix.SpecialLinearGroup.toGL :=
    slQ0GL_normal.conj_mem _ (Subgroup.mem_map_of_mem _ q.2) g
  ⟨Classical.choose hmem, (Classical.choose_spec hmem).1⟩

private lemma glConjSLQ0_toGL (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (q : slQ0) :
    Matrix.SpecialLinearGroup.toGL (glConjSLQ0 g q).1 =
      g * Matrix.SpecialLinearGroup.toGL q.1 * g⁻¹ :=
  (Classical.choose_spec
    (slQ0GL_normal.conj_mem (Matrix.SpecialLinearGroup.toGL q.1)
      (Subgroup.mem_map_of_mem _ q.2) g)).2

private noncomputable def glToAut : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* MulAut slQ0 where
  toFun g :=
    let conjFun : slQ0 →* slQ0 :=
      { toFun := glConjSLQ0 g
        map_one' := Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective (by
          rw [glConjSLQ0_toGL]; simp))
        map_mul' := fun a b ↦ Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective (by
          rw [glConjSLQ0_toGL, Subgroup.coe_mul, map_mul, Subgroup.coe_mul, map_mul,
            glConjSLQ0_toGL, glConjSLQ0_toGL]
          group)) }
    have hbij : Function.Bijective conjFun :=
      (Finite.injective_iff_bijective).mp fun a b hab ↦ Subtype.ext (by
        have heq := congrArg (fun z : slQ0 ↦ Matrix.SpecialLinearGroup.toGL z.1) hab
        change Matrix.SpecialLinearGroup.toGL (glConjSLQ0 g a).1 =
          Matrix.SpecialLinearGroup.toGL (glConjSLQ0 g b).1 at heq
        rw [glConjSLQ0_toGL, glConjSLQ0_toGL] at heq
        exact Matrix.SpecialLinearGroup.toGL_injective (by
          calc Matrix.SpecialLinearGroup.toGL a.1
              = g⁻¹ * (g * Matrix.SpecialLinearGroup.toGL a.1 * g⁻¹) * g := by group
            _ = g⁻¹ * (g * Matrix.SpecialLinearGroup.toGL b.1 * g⁻¹) * g := by rw [heq]
            _ = Matrix.SpecialLinearGroup.toGL b.1 := by group))
    MulEquiv.ofBijective conjFun hbij
  map_one' := MulEquiv.ext fun q ↦ Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective (by
    change Matrix.SpecialLinearGroup.toGL (glConjSLQ0 1 q).1 = _
    rw [glConjSLQ0_toGL]; simp))
  map_mul' g₁ g₂ := MulEquiv.ext fun q ↦ Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective (by
    change Matrix.SpecialLinearGroup.toGL (glConjSLQ0 (g₁ * g₂) q).1 =
      Matrix.SpecialLinearGroup.toGL (glConjSLQ0 g₁ (glConjSLQ0 g₂ q)).1
    rw [glConjSLQ0_toGL, glConjSLQ0_toGL, glConjSLQ0_toGL]; group))

private lemma glToAut_apply (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (q : slQ0) :
    Matrix.SpecialLinearGroup.toGL ((glToAut g q).1) =
      g * Matrix.SpecialLinearGroup.toGL q.1 * g⁻¹ :=
  glConjSLQ0_toGL g q

private lemma ker_glToAut :
    glToAut.ker = Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    refine centralizer_slQ0_gl2_three g fun q hq ↦ ?_
    have hfix := congrArg (fun α : MulAut slQ0 ↦ α ⟨q, hq⟩) hg
    have hgl := congrArg (fun z : slQ0 ↦ Matrix.SpecialLinearGroup.toGL z.1) hfix
    change Matrix.SpecialLinearGroup.toGL ((glToAut g) ⟨q, hq⟩).1 =
      Matrix.SpecialLinearGroup.toGL q at hgl
    rw [glToAut_apply] at hgl
    exact mul_inv_eq_iff_eq_mul.mp hgl
  · intro hg
    refine MulEquiv.ext fun q ↦ Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective ?_)
    change Matrix.SpecialLinearGroup.toGL ((glToAut g) q).1 =
      Matrix.SpecialLinearGroup.toGL q.1
    rw [glToAut_apply, ← Subgroup.mem_center_iff.mp hg _, mul_inv_cancel_right]

private lemma card_mulAut_q8_le_24 : Nat.card (MulAut (QuaternionGroup 2)) ≤ 24 := by
  have hgen : Subgroup.closure
      ({QuaternionGroup.a (1 : ZMod 4), QuaternionGroup.xa (0 : ZMod 4)} :
        Set (QuaternionGroup 2)) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have ha1 : QuaternionGroup.a (1 : ZMod 4) ∈
        Subgroup.closure ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup 2)) :=
      Subgroup.subset_closure (by simp)
    have hxa0 : QuaternionGroup.xa (0 : ZMod 4) ∈
        Subgroup.closure ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup 2)) :=
      Subgroup.subset_closure (by simp)
    have h4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    cases x with
    | a k =>
      rcases h4 k with rfl | rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact ha1
      · rw [show (QuaternionGroup.a 2 : QuaternionGroup 2) =
          QuaternionGroup.a 1 * QuaternionGroup.a 1 by decide]
        exact Subgroup.mul_mem _ ha1 ha1
      · rw [show (QuaternionGroup.a 3 : QuaternionGroup 2) =
          QuaternionGroup.a 1 * QuaternionGroup.a 1 * QuaternionGroup.a 1 by decide]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ha1 ha1) ha1
    | xa k =>
      rcases h4 k with rfl | rfl | rfl | rfl
      · exact hxa0
      · rw [show (QuaternionGroup.xa 1 : QuaternionGroup 2) =
          QuaternionGroup.xa 0 * QuaternionGroup.a 1 by decide]
        exact Subgroup.mul_mem _ hxa0 ha1
      · rw [show (QuaternionGroup.xa 2 : QuaternionGroup 2) =
          QuaternionGroup.xa 0 * (QuaternionGroup.a 1 * QuaternionGroup.a 1) by decide]
        exact Subgroup.mul_mem _ hxa0 (Subgroup.mul_mem _ ha1 ha1)
      · rw [show (QuaternionGroup.xa 3 : QuaternionGroup 2) =
          QuaternionGroup.xa 0 * (QuaternionGroup.a 1 * QuaternionGroup.a 1 * QuaternionGroup.a 1)
          by decide]
        exact Subgroup.mul_mem _ hxa0 (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha1 ha1) ha1)
  let S : Finset (QuaternionGroup 2 × QuaternionGroup 2) := Finset.univ.filter fun p ↦
    (p.1 ^ 4 = 1 ∧ p.1 ^ 2 ≠ 1) ∧ (p.2 ^ 4 = 1 ∧ p.2 ^ 2 ≠ 1) ∧ p.2 * p.1 * p.2⁻¹ = p.1⁻¹
  have hScard : S.card = 24 := by decide
  let f : MulAut (QuaternionGroup 2) → S := fun α ↦
    ⟨(α (QuaternionGroup.a 1), α (QuaternionGroup.xa 0)), by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have ha4 : (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2) ^ 4 = 1 := by decide
      have ha2 : (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2) ^ 2 ≠ 1 := by decide
      have hx4 : (QuaternionGroup.xa (0 : ZMod 4) : QuaternionGroup 2) ^ 4 = 1 := by decide
      have hx2 : (QuaternionGroup.xa (0 : ZMod 4) : QuaternionGroup 2) ^ 2 ≠ 1 := by decide
      have hconj : (QuaternionGroup.xa (0 : ZMod 4) : QuaternionGroup 2) *
          (QuaternionGroup.a 1 : QuaternionGroup 2) *
          (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ =
          (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ := by decide
      refine ⟨⟨by rw [← map_pow, ha4, map_one], fun h ↦ ha2 (α.injective (by
        rw [← map_pow] at h; exact h.trans (map_one _).symm))⟩,
        ⟨by rw [← map_pow, hx4, map_one], fun h ↦ hx2 (α.injective (by
          rw [← map_pow] at h; exact h.trans (map_one _).symm))⟩, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul, hconj, map_inv]⟩
  have hf_inj : Function.Injective f := by
    intro α₁ α₂ h
    have h1 : α₁ (QuaternionGroup.a 1) = α₂ (QuaternionGroup.a 1) :=
      congrArg (fun z : S ↦ z.1.1) h
    have h2 : α₁ (QuaternionGroup.xa 0) = α₂ (QuaternionGroup.xa 0) :=
      congrArg (fun z : S ↦ z.1.2) h
    have hle : Subgroup.closure
        ({QuaternionGroup.a (1 : ZMod 4), QuaternionGroup.xa (0 : ZMod 4)} :
          Set (QuaternionGroup 2)) ≤
        MonoidHom.eqLocus α₁.toMonoidHom α₂.toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact h1
      · exact h2
    rw [hgen, top_le_iff] at hle
    exact MulEquiv.ext fun x ↦ by
      have hx : x ∈ MonoidHom.eqLocus α₁.toMonoidHom α₂.toMonoidHom := hle ▸ Subgroup.mem_top x
      exact hx
  calc Nat.card (MulAut (QuaternionGroup 2))
      ≤ Nat.card S := Nat.card_le_card_of_injective f hf_inj
    _ = 24 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hScard]

private lemma glToAut_range_card : Nat.card glToAut.range = 24 := by
  have eR : (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) ≃* glToAut.range :=
    (QuotientGroup.quotientMulEquivOfEq ker_glToAut.symm).trans
      (QuotientGroup.quotientKerEquivRange glToAut)
  rw [← Nat.card_congr eR.toEquiv, Nat.card_congr glQuotEquivPerm4.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma natCard_mulAut_slQ0 : Nat.card (MulAut slQ0) = 24 := by
  obtain ⟨eQ⟩ := slQ0_mulEquiv_q8
  have hle24 : Nat.card (MulAut slQ0) ≤ 24 := by
    rw [Nat.card_congr (mulAutCongr eQ).symm.toEquiv]
    exact card_mulAut_q8_le_24
  have hge24 : 24 ≤ Nat.card (MulAut slQ0) := by
    rw [← glToAut_range_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
  exact le_antisymm hle24 hge24

private lemma glToAut_surjective : Function.Surjective glToAut := by
  have htop : glToAut.range = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (glToAut_range_card.trans natCard_mulAut_slQ0.symm)
  intro α
  have hmem : α ∈ glToAut.range := htop ▸ Subgroup.mem_top α
  exact hmem

private noncomputable def glQuotEquivAutSLQ0 :
    (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) ≃* MulAut slQ0 :=
  (QuotientGroup.quotientMulEquivOfEq ker_glToAut.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective glToAut glToAut_surjective)

/-- Exact cardinality of the automorphism group of $Q_8$: $|\mathrm{Aut}(Q_8)| = 24$. -/
theorem natCard_mulAut_quaternionGroup_two :
    Nat.card (MulAut (QuaternionGroup 2)) = 24 := by
  obtain ⟨eQ⟩ := slQ0_mulEquiv_q8
  rw [Nat.card_congr (mulAutCongr eQ).toEquiv, natCard_mulAut_slQ0]

/-- The central quotient $\mathrm{GL}(2, 3) / Z(\mathrm{GL}(2, 3))$ is isomorphic to $S_4$
(`Equiv.Perm (Fin 4)`). -/
theorem gl2_three_quotient_center_mulEquiv_perm_fin_four :
    Nonempty ((Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) ≃* Equiv.Perm (Fin 4)) :=
  ⟨glQuotEquivPerm4⟩

/-! ### 3. Recognition of $\mathrm{SL}(2, 3)$ and $\widetilde{\mathrm{GL}}_2(3)$ -/

private lemma perm4_three_cycle_conj :
    ∀ τ : Equiv.Perm (Fin 4), τ ^ 3 = 1 → τ ≠ 1 →
      ∃ γ : Equiv.Perm (Fin 4), γ * τ * γ⁻¹ = glToPerm (Matrix.SpecialLinearGroup.toGL slT0) := by
  have hτ0 : glToPerm (Matrix.SpecialLinearGroup.toGL slT0) =
      Equiv.swap 1 3 * Equiv.swap 1 2 := by
    refine Equiv.ext fun i ↦ ?_
    change p1Class (Matrix.mulVec (Matrix.SpecialLinearGroup.toGL slT0).1 (p1Rep i)) = _
    have hs : (Matrix.SpecialLinearGroup.toGL slT0).1 = !![1, 1; 0, 1] := slT0_val
    rw [hs]
    fin_cases i <;> decide
  have hlist : ∀ τ : Equiv.Perm (Fin 4), τ ^ 3 = 1 → τ ≠ 1 →
      τ = Equiv.swap 1 3 * Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 1 3 ∨
      τ = Equiv.swap 0 3 * Equiv.swap 0 2 ∨ τ = Equiv.swap 0 2 * Equiv.swap 0 3 ∨
      τ = Equiv.swap 0 3 * Equiv.swap 0 1 ∨ τ = Equiv.swap 0 1 * Equiv.swap 0 3 ∨
      τ = Equiv.swap 0 2 * Equiv.swap 0 1 ∨ τ = Equiv.swap 0 1 * Equiv.swap 0 2 := by decide
  intro τ h3 hne
  rw [hτ0]
  rcases hlist τ h3 hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨Equiv.swap 2 3, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.swap 2 3 * Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.swap 2 3 * (Equiv.swap 0 2 * Equiv.swap 0 1), by decide⟩
  · exact ⟨Equiv.swap 0 3 * (Equiv.swap 0 2 * Equiv.swap 0 1), by decide⟩
  · exact ⟨Equiv.swap 2 3 * (Equiv.swap 0 3 * (Equiv.swap 0 2 * Equiv.swap 0 1)), by decide⟩

/-- **Recognition theorem (Section 2, Theorem A proof):** Any finite group $G$ satisfying
$O_2(G) \cong Q_8$, $C_G(O_2(G)) \le O_2(G)$, $O_2(G) \ne G$, and having generalized quaternion
Sylow $2$-subgroups is isomorphic to either $\mathrm{SL}(2, 3)$ or
$\widetilde{\mathrm{GL}}_2(3)$. -/
theorem nonempty_mulEquiv_sl2_three_or_tildeGL2Three_of_pCore_two_mulEquiv_q8
    {G : Type*} [Group G] [Finite G]
    (hQ : Nonempty (Subgroup.pCore 2 G ≃* QuaternionGroup 2))
    (hC : Subgroup.centralizer (Subgroup.pCore 2 G : Set G) ≤ Subgroup.pCore 2 G)
    (hne : Subgroup.pCore 2 G ≠ ⊤)
    (hSyl : ∀ P : Sylow 2 G, IsGeneralizedQuaternion P) :
    Nonempty (G ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∨
      Nonempty (G ≃* TildeGL2Three) := by
  classical
  let Q := Subgroup.pCore 2 G
  have hQN : Q.Normal := inferInstance
  have hcardQ : Nat.card Q = 8 := by
    obtain ⟨e⟩ := hQ
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  obtain ⟨eQ00⟩ := hQ
  obtain ⟨eSLQ⟩ := slQ0_mulEquiv_q8
  let eQ0 : slQ0 ≃* Q := eSLQ.symm.trans eQ00.symm
  let conjQ : G →* MulAut Q :=
    { toFun := fun g ↦
        { toFun := fun q ↦ ⟨g * q.1 * g⁻¹, hQN.conj_mem q.1 q.2 g⟩
          invFun := fun q ↦ ⟨g⁻¹ * q.1 * g, by simpa using hQN.conj_mem q.1 q.2 g⁻¹⟩
          left_inv := fun q ↦ Subtype.ext (by
            simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left])
          right_inv := fun q ↦ Subtype.ext (by
            simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left])
          map_mul' := fun a b ↦ Subtype.ext (by simp [Subgroup.coe_mul, mul_assoc]) }
      map_one' := MulEquiv.ext fun q ↦ Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ MulEquiv.ext fun q ↦ Subtype.ext (by
        change g₁ * g₂ * q.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * q.1 * g₂⁻¹) * g₁⁻¹
        simp [mul_assoc]) }
  let mkPsi : (slQ0 ≃* Q) → (G →* Equiv.Perm (Fin 4)) := fun e ↦
    glQuotEquivPerm4.toMonoidHom.comp
      (glQuotEquivAutSLQ0.symm.toMonoidHom.comp ((mulAutCongr e.symm).toMonoidHom.comp conjQ))
  let ψ₀ := mkPsi eQ0
  have hker_psi (e : slQ0 ≃* Q) : (mkPsi e).ker = Subgroup.centralizer (Q : Set G) := by
    ext g
    simp only [mkPsi, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, EmbeddingLike.map_eq_one_iff]
    constructor
    · intro hg q hq
      have h1 := congrArg (fun α : MulAut Q ↦ (α ⟨q, hq⟩).1) hg
      exact (mul_inv_eq_iff_eq_mul.mp h1).symm
    · intro hg
      refine MulEquiv.ext fun q ↦ Subtype.ext ?_
      change g * q.1 * g⁻¹ = q.1
      rw [(hg q.1 q.2).symm, mul_inv_cancel_right]
  have hker0_le : ψ₀.ker ≤ Q := (hker_psi eQ0).symm ▸ hC
  have hcard_ker0 : Nat.card ψ₀.ker = 2 := by
    have hZ_sub : ψ₀.ker.subgroupOf Q = Subgroup.center Q := by
      ext ⟨q, hq⟩
      rw [Subgroup.mem_subgroupOf, hker_psi eQ0, Subgroup.mem_center_iff]
      exact ⟨fun h y ↦ Subtype.ext (h y.1 y.2), fun h x hx ↦
        congrArg Subtype.val (h ⟨x, hx⟩)⟩
    have eK : ψ₀.ker ≃ Subgroup.center Q :=
      (Equiv.ofBijective (fun x ↦ ⟨⟨x.1, hker0_le x.2⟩, by
          change x.1 ∈ ψ₀.ker; exact x.2⟩ : ψ₀.ker → ψ₀.ker.subgroupOf Q)
        ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z : ψ₀.ker.subgroupOf Q ↦ (z : G)) h),
          fun ⟨⟨x, hxQ⟩, hxK⟩ ↦ ⟨⟨x, hxK⟩, rfl⟩⟩).trans
        (Equiv.subtypeEquivRight fun z ↦ by rw [hZ_sub])
    rw [Nat.card_congr eK, Nat.card_congr (Subgroup.centerCongr eQ00).toEquiv,
      QuaternionGroup.natCard_center (by decide)]
  have hcard_Qmap : Nat.card (Q.map ψ₀) = 4 := by
    let ψQ : Q →* Equiv.Perm (Fin 4) := ψ₀.comp Q.subtype
    have hkerQ : ψQ.ker = Subgroup.center Q := by
      ext ⟨q, hq⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← MonoidHom.mem_ker,
        hker_psi eQ0, Subgroup.mem_center_iff]
      exact ⟨fun h y ↦ Subtype.ext (h y.1 y.2), fun h x hx ↦
        congrArg Subtype.val (h ⟨x, hx⟩)⟩
    have hrangeQ : ψQ.range = Q.map ψ₀ := by
      ext p; simp [ψQ, MonoidHom.mem_range, Subgroup.mem_map]
    have hmulQ : Nat.card ψQ.ker * Nat.card ψQ.range = 8 := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange ψQ).toEquiv,
        ← Subgroup.index_eq_card, Subgroup.card_mul_index, hcardQ]
    rw [hkerQ, hrangeQ, Nat.card_congr (Subgroup.centerCongr eQ00).toEquiv,
      QuaternionGroup.natCard_center (by decide)] at hmulQ
    omega
  have hcardG_eq : Nat.card G = 2 * Nat.card ψ₀.range := by
    have hmul : Nat.card ψ₀.ker * Nat.card ψ₀.range = Nat.card G := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ₀).toEquiv,
        ← Subgroup.index_eq_card, Subgroup.card_mul_index]
    rw [hcard_ker0] at hmul
    exact hmul.symm
  have hdvd_range : Nat.card ψ₀.range ∣ 24 := by
    have hd : Nat.card ψ₀.range ∣ Nat.card (Equiv.Perm (Fin 4)) :=
      Subgroup.card_subgroup_dvd_card ψ₀.range
    rwa [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 4)), Fintype.card_perm,
      Fintype.card_fin] at hd
  have h4_dvd : 4 ∣ Nat.card ψ₀.range := by
    have hle : Q.map ψ₀ ≤ ψ₀.range := by rintro _ ⟨q, _, rfl⟩; exact ⟨q, rfl⟩
    conv_lhs => rw [← hcard_Qmap]
    exact Subgroup.card_dvd_of_le hle
  have hne4 : Nat.card ψ₀.range ≠ 4 := by
    intro h4
    rw [h4] at hcardG_eq
    exact hne (Subgroup.eq_top_of_card_eq _ (by rw [hcardQ, hcardG_eq]))
  have hne8 : Nat.card ψ₀.range ≠ 8 := by
    intro h8
    rw [h8] at hcardG_eq
    have h2G : IsPGroup 2 G := IsPGroup.of_card (n := 4) (by rw [hcardG_eq]; decide)
    exact hne (Subgroup.pCore_eq_top_iff.mpr h2G)
  have h12_or_24 : Nat.card ψ₀.range = 12 ∨ Nat.card ψ₀.range = 24 := by
    have hle24 : Nat.card ψ₀.range ≤ 24 := Nat.le_of_dvd (by decide) hdvd_range
    rcases h4_dvd with ⟨m, hm⟩
    have hm_le : m ≤ 6 := by omega
    rw [hm] at hle24 hdvd_range hne4 hne8
    interval_cases m <;> simp_all
  have h3_dvd_G : 3 ∣ Nat.card G := by
    rcases h12_or_24 with h | h <;> rw [hcardG_eq, h] <;> decide
  obtain ⟨t₀, ht₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 h3_dvd_G
  have ht₀_3 : t₀ ^ 3 = 1 := ht₀_ord ▸ pow_orderOf_eq_one t₀
  have hψt₀_3 : (ψ₀ t₀) ^ 3 = 1 := by rw [← map_pow, ht₀_3, map_one]
  have hψt₀_ne : ψ₀ t₀ ≠ 1 := by
    intro h1
    have hmem : t₀ ∈ ψ₀.ker := h1
    have hdvd : orderOf (⟨t₀, hmem⟩ : ψ₀.ker) ∣ Nat.card ψ₀.ker := orderOf_dvd_natCard _
    have hcoe : orderOf (⟨t₀, hmem⟩ : ψ₀.ker) = orderOf t₀ := Subgroup.orderOf_mk t₀ hmem
    rw [hcoe, ht₀_ord, hcard_ker0] at hdvd
    exact absurd hdvd (by decide)
  obtain ⟨γ, hγ⟩ := perm4_three_cycle_conj (ψ₀ t₀) hψt₀_3 hψt₀_ne
  let αγ : MulAut slQ0 := glQuotEquivAutSLQ0 (glQuotEquivPerm4.symm γ)
  let eQ : slQ0 ≃* Q := αγ.symm.trans eQ0
  let ψ := mkPsi eQ
  have hψ_conj (g : G) : ψ g = γ * ψ₀ g * γ⁻¹ := by
    have hact : (mulAutCongr eQ.symm) (conjQ g) =
        αγ * ((mulAutCongr eQ0.symm) (conjQ g)) * αγ⁻¹ := by
      ext q; rfl
    have hmid : glQuotEquivAutSLQ0.symm ((mulAutCongr eQ.symm) (conjQ g)) =
        (glQuotEquivPerm4.symm γ) *
          glQuotEquivAutSLQ0.symm ((mulAutCongr eQ0.symm) (conjQ g)) *
          (glQuotEquivPerm4.symm γ)⁻¹ := by
      rw [hact, map_mul, map_mul, map_inv]
      simp [αγ]
    change glQuotEquivPerm4 (glQuotEquivAutSLQ0.symm ((mulAutCongr eQ.symm) (conjQ g))) = _
    rw [hmid, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    rfl
  have hψt₀_eq : ψ t₀ = glToPerm (Matrix.SpecialLinearGroup.toGL slT0) := by
    rw [hψ_conj t₀, hγ]
  have hconj_t₀ (q : slQ0) :
      t₀ * (eQ q).1 * t₀⁻¹ =
        (eQ ⟨slT0 * q.1 * slT0⁻¹, slQ0_normal.conj_mem q.1 q.2 slT0⟩).1 := by
    have heq_aut : (mulAutCongr eQ.symm) (conjQ t₀) =
        glToAut (Matrix.SpecialLinearGroup.toGL slT0) := by
      apply glQuotEquivAutSLQ0.symm.injective
      apply glQuotEquivPerm4.injective
      change ψ t₀ = glQuotEquivPerm4 (glQuotEquivAutSLQ0.symm
        (glToAut (Matrix.SpecialLinearGroup.toGL slT0)))
      rw [hψt₀_eq]
      have hq : glQuotEquivAutSLQ0.symm (glToAut (Matrix.SpecialLinearGroup.toGL slT0)) =
          QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL slT0) := by
        apply glQuotEquivAutSLQ0.injective
        rw [MulEquiv.apply_symm_apply]
        rfl
      rw [hq]
      rfl
    have hq_eq := congrArg (fun a : MulAut slQ0 ↦ a q) heq_aut
    have hgl_eq := congrArg (fun z : slQ0 ↦ Matrix.SpecialLinearGroup.toGL z.1) hq_eq
    rw [glToAut_apply] at hgl_eq
    have hsl_eq : ((mulAutCongr eQ.symm) (conjQ t₀) q).1 = slT0 * q.1 * slT0⁻¹ :=
      Matrix.SpecialLinearGroup.toGL_injective (by
        simpa [map_mul, map_inv] using hgl_eq)
    have hsub : (mulAutCongr eQ.symm) (conjQ t₀) q =
        ⟨slT0 * q.1 * slT0⁻¹, slQ0_normal.conj_mem q.1 q.2 slT0⟩ := Subtype.ext hsl_eq
    have hval := congrArg (fun z : slQ0 ↦ (eQ z).1) hsub
    rw [← hval]
    exact congrArg (fun z : Q ↦ z.1) (eQ.apply_symm_apply ((conjQ t₀) (eQ q))).symm
  have hconj_t₀_pow (k : ℕ) (q : slQ0) :
      t₀ ^ k * (eQ q).1 * (t₀ ^ k)⁻¹ =
        (eQ ⟨slT0 ^ k * q.1 * (slT0 ^ k)⁻¹, slQ0_normal.conj_mem q.1 q.2 (slT0 ^ k)⟩).1 := by
    induction k generalizing q with
    | zero => simp
    | succ k ih =>
      have h1 : t₀ ^ (k + 1) * (eQ q).1 * (t₀ ^ (k + 1))⁻¹ =
          t₀ * (t₀ ^ k * (eQ q).1 * (t₀ ^ k)⁻¹) * t₀⁻¹ := by
        rw [pow_succ', mul_inv_rev]; group
      rw [h1, ih q, hconj_t₀]
      refine congrArg (fun z : slQ0 ↦ (eQ z).1) (Subtype.ext ?_)
      simp only [pow_succ', mul_inv_rev, mul_assoc]
  let pairToSL : slQ0 × Fin 3 → SL(2, ZMod 3) := fun p ↦ p.1.1 * slT0 ^ p.2.val
  have pairToSL_inj : Function.Injective pairToSL := by
    rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h
    dsimp [pairToSL] at h
    have hmem : q₂.1⁻¹ * q₁.1 = slT0 ^ k₂.val * (slT0 ^ k₁.val)⁻¹ := by
      calc q₂.1⁻¹ * q₁.1 = q₂.1⁻¹ * (q₁.1 * slT0 ^ k₁.val) * (slT0 ^ k₁.val)⁻¹ := by group
        _ = q₂.1⁻¹ * (q₂.1 * slT0 ^ k₂.val) * (slT0 ^ k₁.val)⁻¹ := by rw [h]
        _ = slT0 ^ k₂.val * (slT0 ^ k₁.val)⁻¹ := by group
    have hbot : q₂.1⁻¹ * q₁.1 ∈ slQ0 ⊓ Subgroup.zpowers slT0 :=
      ⟨slQ0.mul_mem (slQ0.inv_mem q₂.2) q₁.2, by
        rw [hmem]
        exact (Subgroup.zpowers slT0).mul_mem ((Subgroup.zpowers slT0).pow_mem
          (Subgroup.mem_zpowers _) _) ((Subgroup.zpowers slT0).inv_mem
          ((Subgroup.zpowers slT0).pow_mem (Subgroup.mem_zpowers _) _))⟩
    rw [slQ0_disjoint_zpowers_slT0.eq_bot, Subgroup.mem_bot] at hbot
    have hq : q₁ = q₂ := Subtype.ext (eq_of_inv_mul_eq_one hbot).symm
    have hpow : slT0 ^ k₁.val = slT0 ^ k₂.val := by
      have h1 : slT0 ^ k₂.val * (slT0 ^ k₁.val)⁻¹ = 1 := hmem.symm.trans hbot
      exact (eq_of_mul_inv_eq_one h1).symm
    have hk : k₁ = k₂ := Fin.ext ((orderOf_slT0 ▸ pow_injOn_Iio_orderOf) k₁.isLt k₂.isLt hpow)
    exact Prod.ext hq hk
  have pairToSL_bij : Function.Bijective pairToSL := by
    let _ := Fintype.ofFinite (slQ0 × Fin 3)
    let _ := Fintype.ofFinite (SL(2, ZMod 3))
    refine (Fintype.bijective_iff_injective_and_card pairToSL).mpr ⟨pairToSL_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, natCard_slQ0,
      Nat.card_eq_fintype_card, Fintype.card_fin, natCard_sl2_three]
  let splitSL : SL(2, ZMod 3) ≃ slQ0 × Fin 3 := (Equiv.ofBijective pairToSL pairToSL_bij).symm
  let fSL_fun : SL(2, ZMod 3) → G := fun s ↦ (eQ (splitSL s).1).1 * t₀ ^ (splitSL s).2.val
  have hfSL_pair (q : slQ0) (k : Fin 3) : fSL_fun (q.1 * slT0 ^ k.val) = (eQ q).1 * t₀ ^ k.val := by
    change fSL_fun (pairToSL (q, k)) = _
    dsimp [fSL_fun, splitSL]
    rw [Equiv.ofBijective_symm_apply_apply]
  have hfSL_nat (q : slQ0) (n : ℕ) : fSL_fun (q.1 * slT0 ^ n) = (eQ q).1 * t₀ ^ n := by
    let k : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩
    have hpow_sl : slT0 ^ n = slT0 ^ k.val := by
      conv_lhs => rw [← Nat.div_add_mod n 3]
      rw [pow_add, pow_mul, slT0_pow_three, one_pow, one_mul]
    have hpow_t : t₀ ^ n = t₀ ^ k.val := by
      conv_lhs => rw [← Nat.div_add_mod n 3]
      rw [pow_add, pow_mul, ht₀_3, one_pow, one_mul]
    rw [hpow_sl, hpow_t, hfSL_pair]
  let fSL : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) →* G :=
    { toFun := fSL_fun
      map_one' := by simpa using hfSL_nat 1 0
      map_mul' := fun s₁ s₂ ↦ by
        let q₁ := (splitSL s₁).1
        let k₁ := (splitSL s₁).2
        let q₂ := (splitSL s₂).1
        let k₂ := (splitSL s₂).2
        have h₁ : s₁ = q₁.1 * slT0 ^ k₁.val :=
          (Equiv.ofBijective_apply_symm_apply pairToSL pairToSL_bij s₁).symm
        have h₂ : s₂ = q₂.1 * slT0 ^ k₂.val :=
          (Equiv.ofBijective_apply_symm_apply pairToSL pairToSL_bij s₂).symm
        have hmul_sl : s₁ * s₂ =
            (q₁ * ⟨slT0 ^ k₁.val * q₂.1 * (slT0 ^ k₁.val)⁻¹,
              slQ0_normal.conj_mem q₂.1 q₂.2 _⟩).1 * slT0 ^ (k₁.val + k₂.val) := by
          rw [h₁, h₂, pow_add]
          change _ = (q₁.1 * (slT0 ^ k₁.val * q₂.1 * (slT0 ^ k₁.val)⁻¹)) * _; group
        rw [hmul_sl, hfSL_nat, h₁, h₂, hfSL_pair, hfSL_pair, map_mul, Subgroup.coe_mul,
          ← hconj_t₀_pow, pow_add]
        group }
  have hfSL_inj : Function.Injective fSL := by
    intro s₁ s₂ h
    let q₁ := (splitSL s₁).1
    let k₁ := (splitSL s₁).2
    let q₂ := (splitSL s₂).1
    let k₂ := (splitSL s₂).2
    have h₁ : s₁ = q₁.1 * slT0 ^ k₁.val :=
      (Equiv.ofBijective_apply_symm_apply pairToSL pairToSL_bij s₁).symm
    have h₂ : s₂ = q₂.1 * slT0 ^ k₂.val :=
      (Equiv.ofBijective_apply_symm_apply pairToSL pairToSL_bij s₂).symm
    have hf1 : fSL s₁ = (eQ q₁).1 * t₀ ^ k₁.val := by rw [h₁]; exact hfSL_pair q₁ k₁
    have hf2 : fSL s₂ = (eQ q₂).1 * t₀ ^ k₂.val := by rw [h₂]; exact hfSL_pair q₂ k₂
    rw [hf1, hf2] at h
    have hdisj : Disjoint Q (Subgroup.zpowers t₀) :=
      Subgroup.disjoint_of_coprime_natCard
        (by rw [hcardQ, Nat.card_zpowers, ht₀_ord]; decide)
    have hq_mem : (eQ (q₂⁻¹ * q₁)).1 = t₀ ^ k₂.val * (t₀ ^ k₁.val)⁻¹ := by
      rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      calc (eQ q₂).1⁻¹ * (eQ q₁).1
          = (eQ q₂).1⁻¹ * ((eQ q₁).1 * t₀ ^ k₁.val) * (t₀ ^ k₁.val)⁻¹ := by group
        _ = (eQ q₂).1⁻¹ * ((eQ q₂).1 * t₀ ^ k₂.val) * (t₀ ^ k₁.val)⁻¹ := by rw [h]
        _ = t₀ ^ k₂.val * (t₀ ^ k₁.val)⁻¹ := by group
    have hbot : (eQ (q₂⁻¹ * q₁)).1 ∈ Q ⊓ Subgroup.zpowers t₀ :=
      ⟨(eQ _).2, by
        rw [hq_mem]
        exact (Subgroup.zpowers t₀).mul_mem ((Subgroup.zpowers t₀).pow_mem
          (Subgroup.mem_zpowers _) _) ((Subgroup.zpowers t₀).inv_mem
          ((Subgroup.zpowers t₀).pow_mem (Subgroup.mem_zpowers _) _))⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hbot
    have hq_eq : q₁ = q₂ := by
      have he : eQ (q₂⁻¹ * q₁) = 1 := Subtype.ext hbot
      have he' := congrArg Subtype.val (eQ.injective (he.trans (map_one eQ).symm))
      exact Subtype.ext (eq_of_inv_mul_eq_one he').symm
    have ht_pow : t₀ ^ k₁.val = t₀ ^ k₂.val := by
      have h1 : t₀ ^ k₂.val * (t₀ ^ k₁.val)⁻¹ = 1 := hq_mem.symm.trans hbot
      exact (eq_of_mul_inv_eq_one h1).symm
    have hk_eq : k₁ = k₂ := Fin.ext ((ht₀_ord ▸ pow_injOn_Iio_orderOf) k₁.isLt k₂.isLt ht_pow)
    rw [h₁, h₂, hq_eq, hk_eq]
  have hcard_fSL : Nat.card fSL.range = 24 := by
    rw [← Nat.card_congr (mulEquivRangeOfInjective fSL hfSL_inj).toEquiv, natCard_sl2_three]
  rcases h12_or_24 with h12 | h24
  · left
    have hcardG24 : Nat.card G = 24 := by rw [hcardG_eq, h12]
    have htop : fSL.range = ⊤ := Subgroup.eq_top_of_card_eq _ (hcard_fSL.trans hcardG24.symm)
    have hsurj : Function.Surjective fSL := fun g ↦
      have hm : g ∈ fSL.range := htop ▸ Subgroup.mem_top g
      hm
    exact ⟨(MulEquiv.ofBijective fSL ⟨hfSL_inj, hsurj⟩).symm⟩
  · right
    have hcardG48 : Nat.card G = 48 := by rw [hcardG_eq, h24]
    have hker_eq : ψ.ker = ψ₀.ker := (hker_psi eQ).trans (hker_psi eQ0).symm
    have hcard_ker : Nat.card ψ.ker = 2 := by rw [hker_eq, hcard_ker0]
    have hψ_card : Nat.card ψ.range = 24 := by
      have hmul : Nat.card ψ.ker * Nat.card ψ.range = 48 := by
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv,
          ← Subgroup.index_eq_card, Subgroup.card_mul_index, hcardG48]
      rw [hcard_ker] at hmul; omega
    have hψ_top : ψ.range = ⊤ := Subgroup.eq_top_of_card_eq _
      (by rw [hψ_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl)
    obtain ⟨u₀, hu₀_eq⟩ : ∃ u₀ : G, ψ u₀ = glToPerm glU1 := by
      have hm : glToPerm glU1 ∈ ψ.range := hψ_top ▸ Subgroup.mem_top _
      exact hm
    have hsgn_sl : ∀ s : SL(2, ZMod 3),
        Equiv.Perm.sign (glToPerm (Matrix.SpecialLinearGroup.toGL s)) = 1 := by
      let sgnHom : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* ℤˣ :=
        Equiv.Perm.sign.comp glToPerm
      have hle_ker :
          _root_.commutator (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ≤ sgnHom.ker := by
        rw [_root_.commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        change sgnHom ⁅a, b⁆ = 1
        rw [map_commutatorElement, commutatorElement_def, mul_comm (sgnHom a),
          mul_inv_cancel_right, mul_inv_cancel]
      rw [commutator_gl2_three_eq] at hle_ker
      intro s
      exact hle_ker ⟨s, rfl⟩
    have hψ_q (q : slQ0) : ψ (eQ q).1 = glToPerm (Matrix.SpecialLinearGroup.toGL q.1) := by
      have hact_q : (mulAutCongr eQ.symm) (conjQ (eQ q).1) =
          glToAut (Matrix.SpecialLinearGroup.toGL q.1) := by
        refine MulEquiv.ext fun q' ↦ Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective ?_)
        change Matrix.SpecialLinearGroup.toGL (((mulAutCongr eQ.symm) (conjQ (eQ q).1)) q').1 =
          Matrix.SpecialLinearGroup.toGL ((glToAut (Matrix.SpecialLinearGroup.toGL q.1)) q').1
        rw [glToAut_apply]
        have he1 : ((mulAutCongr eQ.symm) (conjQ (eQ q).1) q').1 = q.1 * q'.1 * q.1⁻¹ := by
          have hq_eq : conjQ (eQ q).1 (eQ q') = eQ (q * q' * q⁻¹) := Subtype.ext (by
            change (eQ q).1 * (eQ q').1 * (eQ q).1⁻¹ = (eQ (q * q' * q⁻¹)).1
            simp [map_mul, map_inv])
          change (eQ.symm (conjQ (eQ q).1 (eQ q'))).1 = (q * q' * q⁻¹).1
          rw [hq_eq, eQ.symm_apply_apply]
        rw [he1]; simp [map_mul, map_inv]
      change glQuotEquivPerm4 (glQuotEquivAutSLQ0.symm ((mulAutCongr eQ.symm) (conjQ (eQ q).1))) = _
      rw [hact_q]
      have hqm : glQuotEquivAutSLQ0.symm (glToAut (Matrix.SpecialLinearGroup.toGL q.1)) =
          QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL q.1) := by
        apply glQuotEquivAutSLQ0.injective; rw [MulEquiv.apply_symm_apply]; rfl
      rw [hqm]; rfl
    have hglU1_perm : glToPerm glU1 = Equiv.swap 2 3 := by
      refine Equiv.ext fun i ↦ ?_
      change p1Class (Matrix.mulVec glU1.1 (p1Rep i)) = _
      rw [glU1_val]
      fin_cases i <;> decide
    have hu₀_notMem_fSL : u₀ ∉ fSL.range := by
      rintro ⟨s, hs⟩
      let q := (splitSL s).1
      let k := (splitSL s).2
      have hs_eq : s = q.1 * slT0 ^ k.val :=
        (Equiv.ofBijective_apply_symm_apply pairToSL pairToSL_bij s).symm
      have hf_val : fSL s = (eQ q).1 * t₀ ^ k.val := by rw [hs_eq]; exact hfSL_pair q k
      have hsgn_lhs : Equiv.Perm.sign (ψ (fSL s)) = 1 := by
        rw [hf_val, map_mul, map_pow, map_mul, map_pow, hψ_q q, hψt₀_eq, hsgn_sl q.1,
          hsgn_sl slT0, one_pow, mul_one]
      have hsgn_rhs : Equiv.Perm.sign (ψ u₀) = -1 := by
        rw [hu₀_eq, hglU1_perm, Equiv.Perm.sign_swap (by decide)]
      rw [hs, hsgn_rhs] at hsgn_lhs
      exact absurd hsgn_lhs (by decide)
    have hu₀_notMem_Q : u₀ ∉ Q := fun hq ↦ hu₀_notMem_fSL
      ⟨(eQ.symm ⟨u₀, hq⟩).1, by
        have hp : pairToSL (eQ.symm ⟨u₀, hq⟩, 0) = (eQ.symm ⟨u₀, hq⟩).1 := by
          dsimp [pairToSL]; simp
        rw [← hp]; change fSL_fun _ = _; rw [hfSL_pair]; simp⟩
    let z₀ : G := (eQ ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩).1
    have hz₀_mem_Q : z₀ ∈ Q := (eQ _).2
    have hz₀_ne_one : z₀ ≠ 1 := fun h ↦ slX0_sq_ne_one (by
      have h1 : (eQ ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩ : Q) = 1 := Subtype.ext h
      exact congrArg Subtype.val (eQ.injective (h1.trans (map_one eQ).symm)))
    have hz₀_sq : z₀ ^ 2 = 1 := by
      change (eQ ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩).1 ^ 2 = 1
      rw [← Subgroup.coe_pow, ← map_pow]
      have h4 : (⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩ : slQ0) ^ 2 = 1 := Subtype.ext (by
        change (slX0 ^ 2) ^ 2 = 1; rw [← pow_mul]; exact slX0_pow_four)
      rw [h4, map_one, Subgroup.coe_one]
    have hz₀_ker : z₀ ∈ ψ.ker := by
      rw [hker_psi eQ]
      intro y hy
      have hz_gl : Matrix.SpecialLinearGroup.toGL (slX0 ^ 2) ∈
          Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
        rw [← glNegOne_eq_toGL]
        exact (mem_center_gl2_three_iff _).mpr (Or.inr rfl)
      have hcomm_sl : (eQ.symm ⟨y, hy⟩).1 * (slX0 ^ 2) = (slX0 ^ 2) * (eQ.symm ⟨y, hy⟩).1 :=
        Matrix.SpecialLinearGroup.toGL_injective (by
          simpa [map_mul] using Subgroup.mem_center_iff.mp hz_gl
            (Matrix.SpecialLinearGroup.toGL (eQ.symm ⟨y, hy⟩).1))
      have hcomm_q := congrArg (fun x : slQ0 ↦ (eQ x).1)
        (Subtype.ext hcomm_sl : eQ.symm ⟨y, hy⟩ * ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩ =
          ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩ * eQ.symm ⟨y, hy⟩)
      simpa [z₀, map_mul] using hcomm_q
    have hker_mem_iff : ∀ x ∈ ψ.ker, x = 1 ∨ x = z₀ := by
      intro x hx
      by_contra hneither
      push Not at hneither
      let g3 : Fin 3 → ψ.ker
        | 0 => ⟨1, ψ.ker.one_mem⟩
        | 1 => ⟨z₀, hz₀_ker⟩
        | 2 => ⟨x, hx⟩
      have hg3_inj : Function.Injective g3 := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp only [g3, Subtype.mk.injEq] at hab <;>
          first | rfl | exact absurd hab hz₀_ne_one.symm | exact absurd hab hz₀_ne_one |
            exact absurd hab hneither.1.symm | exact absurd hab hneither.1 |
            exact absurd hab hneither.2.symm | exact absurd hab hneither.2
      have h3le := Nat.card_le_card_of_injective g3 hg3_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hcard_ker] at h3le
      omega
    have hz₀_center : ∀ g : G, g * z₀ = z₀ * g := by
      intro g
      obtain ⟨q_gl, hq_gl⟩ := QuotientGroup.mk_surjective
        (glQuotEquivAutSLQ0.symm ((mulAutCongr eQ.symm) (conjQ g)))
      have hact_g : (mulAutCongr eQ.symm) (conjQ g) = glToAut q_gl := by
        apply glQuotEquivAutSLQ0.symm.injective
        rw [← hq_gl]
        apply glQuotEquivAutSLQ0.injective
        rw [MulEquiv.apply_symm_apply]
        rfl
      have hfix := congrArg (fun a : MulAut slQ0 ↦ a ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩) hact_g
      have hgl_fix := congrArg (fun z : slQ0 ↦ Matrix.SpecialLinearGroup.toGL z.1) hfix
      rw [glToAut_apply, ← glNegOne_eq_toGL] at hgl_fix
      have hcent_gl : glNegOne ∈
          Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
        (mem_center_gl2_three_iff _).mpr (Or.inr rfl)
      rw [Subgroup.mem_center_iff.mp hcent_gl q_gl, mul_inv_cancel_right] at hgl_fix
      have hsl_fix : ((mulAutCongr eQ.symm) (conjQ g) ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩).1 =
          slX0 ^ 2 :=
        Matrix.SpecialLinearGroup.toGL_injective (hgl_fix.trans glNegOne_eq_toGL)
      have hsub : ((mulAutCongr eQ.symm) (conjQ g) ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩) =
          ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩ := Subtype.ext hsl_fix
      have hq_fix := congrArg (fun z : slQ0 ↦ (eQ z).1) hsub
      have hq_fix' : g * z₀ * g⁻¹ = z₀ := by
        dsimp only [z₀]
        have hstep : ((conjQ g) (eQ ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩)).1 =
            (eQ (((mulAutCongr eQ.symm) (conjQ g)) ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩)).1 :=
          congrArg (fun z : Q ↦ z.1)
            (eQ.apply_symm_apply ((conjQ g) (eQ ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩))).symm
        exact hstep.trans hq_fix
      exact mul_inv_eq_iff_eq_mul.mp hq_fix'
    have hu₀_sq_ker : u₀ ^ 2 ∈ ψ.ker := by
      change ψ (u₀ ^ 2) = 1
      rw [map_pow, hu₀_eq, ← map_pow, glU1_sq, map_one]
    have hu₀_sq : u₀ ^ 2 = z₀ := by
      rcases hker_mem_iff _ hu₀_sq_ker with hu1 | huz
      · exfalso
        let S2 : Subgroup G :=
          { carrier := {x | x ∈ Q ∨ ∃ q ∈ Q, x = q * u₀}
            one_mem' := Or.inl Q.one_mem
            mul_mem' := by
              rintro a b (ha | ⟨qa, hqa, rfl⟩) (hb | ⟨qb, hqb, rfl⟩)
              · exact Or.inl (Q.mul_mem ha hb)
              · exact Or.inr ⟨a * qb, Q.mul_mem ha hqb, by group⟩
              · refine Or.inr ⟨qa * (u₀ * b * u₀⁻¹), Q.mul_mem hqa (hQN.conj_mem b hb u₀), ?_⟩
                group
              · refine Or.inl ?_
                rw [show (qa * u₀) * (qb * u₀) = qa * (u₀ * qb * u₀⁻¹) * u₀ ^ 2 by
                  rw [sq]; group, hu1, mul_one]
                exact Q.mul_mem hqa (hQN.conj_mem qb hqb u₀)
            inv_mem' := by
              rintro a (ha | ⟨qa, hqa, rfl⟩)
              · exact Or.inl (Q.inv_mem ha)
              · refine Or.inr ⟨u₀⁻¹ * qa⁻¹ * u₀, ?_, ?_⟩
                · simpa using hQN.conj_mem qa⁻¹ (Q.inv_mem hqa) u₀⁻¹
                · rw [mul_inv_rev, mul_assoc _ u₀ u₀, ← sq u₀, hu1, mul_one] }
        have hS2_eq : S2 = Q ⊔ Subgroup.zpowers u₀ := by
          refine le_antisymm ?_ (sup_le (fun q hq ↦ Or.inl hq)
            (Subgroup.zpowers_le.mpr (Or.inr ⟨1, Q.one_mem, (one_mul u₀).symm⟩)))
          rintro x (hx | ⟨q, hq, rfl⟩)
          · exact Subgroup.mem_sup_left hx
          · exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hq)
              (Subgroup.mem_sup_right (Subgroup.mem_zpowers u₀))
        let f2 : Q × Bool → S2
          | (q, false) => ⟨q.1, Or.inl q.2⟩
          | (q, true) => ⟨q.1 * u₀, Or.inr ⟨q.1, q.2, rfl⟩⟩
        have hf2_bij : Function.Bijective f2 := by
          constructor
          · rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h
            cases b₁ <;> cases b₂ <;> simp only [f2, Subtype.mk.injEq] at h
            · exact Prod.ext (Subtype.ext h) rfl
            · exfalso; apply hu₀_notMem_Q
              have hmem_q : u₀ = q₂.1⁻¹ * q₁.1 := by
                calc u₀ = q₂.1⁻¹ * (q₂.1 * u₀) := by group
                  _ = q₂.1⁻¹ * q₁.1 := by rw [← h]
              exact hmem_q ▸ Q.mul_mem (Q.inv_mem q₂.2) q₁.2
            · exfalso; apply hu₀_notMem_Q
              have hmem_q : u₀ = q₁.1⁻¹ * q₂.1 := by
                calc u₀ = q₁.1⁻¹ * (q₁.1 * u₀) := by group
                  _ = q₁.1⁻¹ * q₂.1 := by rw [h]
              exact hmem_q ▸ Q.mul_mem (Q.inv_mem q₁.2) q₂.2
            · exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
          · rintro ⟨x, hx | ⟨q, hq, rfl⟩⟩
            · exact ⟨(⟨x, hx⟩, false), rfl⟩
            · exact ⟨(⟨q, hq⟩, true), rfl⟩
        have hcardS2 : Nat.card S2 = 16 := by
          rw [← Nat.card_congr (Equiv.ofBijective f2 hf2_bij), Nat.card_prod, hcardQ,
            Nat.card_eq_fintype_card, Fintype.card_bool]
        have hfact48 : (Nat.card G).factorization 2 = 4 := by
          rw [hcardG48, show (48 : ℕ) = 2 ^ 4 * 3 from rfl,
            Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (by decide)]
          simp
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        let P2 : Sylow 2 G := Sylow.ofCard S2 (by rw [hcardS2, hfact48]; decide)
        have hG_S2 : IsGeneralizedQuaternion P2 := hSyl P2
        have hu_mem : u₀ ∈ S2 := Or.inr ⟨1, Q.one_mem, (one_mul u₀).symm⟩
        have hz_mem : z₀ ∈ S2 := Or.inl hz₀_mem_Q
        have hord_u : orderOf (⟨u₀, hu_mem⟩ : S2) = 2 := by
          refine orderOf_eq_prime (Subtype.ext hu1) fun h1 ↦ hu₀_notMem_Q ?_
          have hu_eq1 : u₀ = 1 := congrArg Subtype.val h1
          exact hu_eq1 ▸ Q.one_mem
        have hord_z : orderOf (⟨z₀, hz_mem⟩ : S2) = 2 :=
          orderOf_eq_prime (Subtype.ext hz₀_sq) fun h1 ↦ hz₀_ne_one (congrArg Subtype.val h1)
        have hcard_Hu : Nat.card (Subgroup.zpowers (⟨u₀, hu_mem⟩ : S2)) = 2 := by
          rw [Nat.card_zpowers, hord_u]
        have hcard_Hz : Nat.card (Subgroup.zpowers (⟨z₀, hz_mem⟩ : S2)) = 2 := by
          rw [Nat.card_zpowers, hord_z]
        have heq_Z : Subgroup.zpowers (⟨u₀, hu_mem⟩ : S2) =
            Subgroup.zpowers (⟨z₀, hz_mem⟩ : S2) :=
          (hG_S2.subgroup_card_two_iff_eq_center.mp hcard_Hu).trans
            (hG_S2.subgroup_card_two_iff_eq_center.mp hcard_Hz).symm
        have hu_in_z : (⟨u₀, hu_mem⟩ : S2) ∈ Subgroup.zpowers (⟨z₀, hz_mem⟩ : S2) :=
          heq_Z ▸ Subgroup.mem_zpowers _
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu_in_z
        have hu_eq_zk : u₀ = z₀ ^ k := (congrArg Subtype.val hk).symm
        exact hu₀_notMem_Q (hu_eq_zk ▸ Q.zpow_mem hz₀_mem_Q k)
      · exact huz
    have hu₀_conj_t₀ : u₀ * t₀ * u₀⁻¹ = t₀⁻¹ := by
      have hgl_conj : glU1 * Matrix.SpecialLinearGroup.toGL slT0 * glU1⁻¹ =
          (Matrix.SpecialLinearGroup.toGL slT0)⁻¹ := by
        have hglU1_inv : glU1⁻¹ = glU1 := inv_eq_of_mul_eq_one_right (sq glU1 ▸ glU1_sq)
        refine eq_inv_of_mul_eq_one_left ?_
        apply Units.ext; ext i j
        change (glU1.1 * (Matrix.SpecialLinearGroup.toGL slT0).1 * glU1⁻¹.1 *
          (Matrix.SpecialLinearGroup.toGL slT0).1) i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j
        rw [hglU1_inv, glU1_val, show (Matrix.SpecialLinearGroup.toGL slT0).1 = slT0.1 from rfl,
          slT0_val]
        fin_cases i <;> fin_cases j <;> decide
      have hψ_conj_t : ψ (u₀ * t₀ * u₀⁻¹) = ψ t₀⁻¹ := by
        rw [map_mul, map_mul, map_inv, map_inv, hu₀_eq, hψt₀_eq, ← map_inv, ← map_mul,
          ← map_mul, hgl_conj, map_inv]
      have hmem_ker : (u₀ * t₀ * u₀⁻¹) * t₀ ∈ ψ.ker := by
        change ψ ((u₀ * t₀ * u₀⁻¹) * t₀) = 1
        rw [map_mul, hψ_conj_t, ← map_mul, inv_mul_cancel, map_one]
      rcases hker_mem_iff _ hmem_ker with h1 | hz
      · exact eq_inv_of_mul_eq_one_left h1
      · exfalso
        have hconj_eq : u₀ * t₀ * u₀⁻¹ = z₀ * t₀⁻¹ := eq_mul_inv_of_mul_eq hz
        have hcube_lhs : (u₀ * t₀ * u₀⁻¹) ^ 3 = 1 := by
          rw [conj_pow, ht₀_3, mul_one, mul_inv_cancel]
        have hcube_rhs : (z₀ * t₀⁻¹) ^ 3 = z₀ := by
          have hcomm : Commute z₀ t₀⁻¹ := (hz₀_center t₀⁻¹).symm
          rw [hcomm.mul_pow, show t₀⁻¹ ^ 3 = 1 from by rw [inv_pow, ht₀_3, inv_one], mul_one,
            show z₀ ^ 3 = z₀ * z₀ ^ 2 by group, hz₀_sq, mul_one]
        rw [hconj_eq, hcube_rhs] at hcube_lhs
        exact hz₀_ne_one hcube_lhs
    have hcard_slRange : Nat.card slToTilde.range = 24 := by
      rw [← Nat.card_congr (mulEquivRangeOfInjective slToTilde slToTilde_injective).toEquiv,
        natCard_sl2_three]
    have hnorm_slRange : slToTilde.range.Normal := Subgroup.normal_of_index_eq_two (by
      have hmul := slToTilde.range.card_mul_index
      rw [hcard_slRange, natCard_tildeGL2Three] at hmul; omega)
    have hnorm_fSLRange : fSL.range.Normal := Subgroup.normal_of_index_eq_two (by
      have hmul := fSL.range.card_mul_index
      rw [hcard_fSL, hcardG48] at hmul; omega)
    let eS : SL(2, ZMod 3) ≃* slToTilde.range :=
      mulEquivRangeOfInjective slToTilde slToTilde_injective
    let eF : SL(2, ZMod 3) ≃* fSL.range := mulEquivRangeOfInjective fSL hfSL_inj
    let conjByTildeU1Fun : SL(2, ZMod 3) → SL(2, ZMod 3) := fun s ↦
      eS.symm ⟨tildeU1 * slToTilde s * tildeU1⁻¹, hnorm_slRange.conj_mem _ ⟨s, rfl⟩ tildeU1⟩
    have hconjTildeU1_apply (s : SL(2, ZMod 3)) :
        slToTilde (conjByTildeU1Fun s) = tildeU1 * slToTilde s * tildeU1⁻¹ :=
      congrArg Subtype.val (eS.apply_symm_apply _)
    let conjByTildeU1 : SL(2, ZMod 3) →* SL(2, ZMod 3) :=
      { toFun := conjByTildeU1Fun
        map_one' := slToTilde_injective (by rw [hconjTildeU1_apply, map_one]; simp)
        map_mul' := fun a b ↦ slToTilde_injective (by
          rw [map_mul, hconjTildeU1_apply, hconjTildeU1_apply, hconjTildeU1_apply, map_mul]
          group) }
    let conjByU0Fun : SL(2, ZMod 3) → SL(2, ZMod 3) := fun s ↦
      eF.symm ⟨u₀ * fSL s * u₀⁻¹, hnorm_fSLRange.conj_mem _ ⟨s, rfl⟩ u₀⟩
    have hconjU0_apply (s : SL(2, ZMod 3)) :
        fSL (conjByU0Fun s) = u₀ * fSL s * u₀⁻¹ :=
      congrArg Subtype.val (eF.apply_symm_apply _)
    let conjByU0 : SL(2, ZMod 3) →* SL(2, ZMod 3) :=
      { toFun := conjByU0Fun
        map_one' := hfSL_inj (by rw [hconjU0_apply, map_one]; simp)
        map_mul' := fun a b ↦ hfSL_inj (by
          rw [map_mul, hconjU0_apply, hconjU0_apply, hconjU0_apply, map_mul]; group) }
    have hconj_tildeU1_spec (s : SL(2, ZMod 3)) :
        slToTilde (conjByTildeU1 s) = tildeU1 * slToTilde s * tildeU1⁻¹ :=
      hconjTildeU1_apply s
    have hconj_u0_spec (s : SL(2, ZMod 3)) :
        fSL (conjByU0 s) = u₀ * fSL s * u₀⁻¹ :=
      hconjU0_apply s
    have hfSL_q (q : slQ0) : fSL q.1 = (eQ q).1 := by
      have hp : pairToSL (q, 0) = q.1 := by dsimp [pairToSL]; simp
      rw [← hp]; change fSL_fun _ = _; rw [hfSL_pair]; simp
    have hfSL_slT0 : fSL slT0 = t₀ := by
      have hp : pairToSL (1, 1) = slT0 := by dsimp [pairToSL]; simp
      rw [← hp]; change fSL_fun _ = _; rw [hfSL_pair]; simp
    have hconj_eq : conjByU0 = conjByTildeU1 := by
      have hle : slQ0 ⊔ Subgroup.zpowers slT0 ≤ MonoidHom.eqLocus conjByU0 conjByTildeU1 := by
        refine sup_le ?_ (Subgroup.zpowers_le.mpr ?_)
        · intro x hx
          change conjByU0 x = conjByTildeU1 x
          let q : slQ0 := ⟨x, hx⟩
          have hmem_Q : u₀ * (eQ q).1 * u₀⁻¹ ∈ Q := hQN.conj_mem _ (eQ q).2 u₀
          let q' : slQ0 := eQ.symm ⟨u₀ * (eQ q).1 * u₀⁻¹, hmem_Q⟩
          have hq'_eq : (eQ q').1 = u₀ * (eQ q).1 * u₀⁻¹ :=
            congrArg Subtype.val (eQ.apply_symm_apply ⟨u₀ * (eQ q).1 * u₀⁻¹, hmem_Q⟩)
          have hq'_gl : Matrix.SpecialLinearGroup.toGL q'.1 =
              glU1 * Matrix.SpecialLinearGroup.toGL q.1 * glU1⁻¹ := by
            have heq_aut : (mulAutCongr eQ.symm) (conjQ u₀) = glToAut glU1 := by
              apply glQuotEquivAutSLQ0.symm.injective
              apply glQuotEquivPerm4.injective
              change ψ u₀ = glQuotEquivPerm4 (glQuotEquivAutSLQ0.symm (glToAut glU1))
              rw [hu₀_eq]
              have hq : glQuotEquivAutSLQ0.symm (glToAut glU1) = QuotientGroup.mk glU1 := by
                apply glQuotEquivAutSLQ0.injective
                rw [MulEquiv.apply_symm_apply]
                rfl
              rw [hq]; rfl
            have hq_aut := congrArg (fun a : MulAut slQ0 ↦ a q) heq_aut
            have hq'_eq_aut : q' = glToAut glU1 q := by
              rw [← hq_aut]; rfl
            rw [hq'_eq_aut, glToAut_apply]
          have htilde_q' : slToTilde q'.1 = tildeU1 * slToTilde q.1 * tildeU1⁻¹ :=
            glU1_conj_slQ0_eq_tildeU1_conj q q' hq'_gl
          have h1 : conjByU0 q.1 = q'.1 := hfSL_inj (by
            rw [hconj_u0_spec q.1, hfSL_q q, hfSL_q q', hq'_eq])
          have h2 : conjByTildeU1 q.1 = q'.1 := slToTilde_injective (by
            rw [hconj_tildeU1_spec q.1, htilde_q'])
          exact h1.trans h2.symm
        · change conjByU0 slT0 = conjByTildeU1 slT0
          have h1 : conjByU0 slT0 = slT0⁻¹ := hfSL_inj (by
            rw [hconj_u0_spec slT0, map_inv, hfSL_slT0, hu₀_conj_t₀])
          have h2 : conjByTildeU1 slT0 = slT0⁻¹ := slToTilde_injective (by
            rw [hconj_tildeU1_spec slT0, map_inv, tildeU1_conj_T0])
          exact h1.trans h2.symm
      rw [sl2_three_eq_slQ0_sup_zpowers_slT0, top_le_iff] at hle
      exact MonoidHom.ext fun x ↦
        have hx : x ∈ MonoidHom.eqLocus conjByU0 conjByTildeU1 := hle ▸ Subgroup.mem_top x
        hx
    let pairToTilde : SL(2, ZMod 3) × Bool → TildeGL2Three
      | (s, false) => slToTilde s
      | (s, true) => slToTilde s * tildeU1
    have pairToTilde_inj : Function.Injective pairToTilde := by
      rintro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ h
      cases b₁ <;> cases b₂ <;> dsimp [pairToTilde] at h
      · exact Prod.ext (slToTilde_injective h) rfl
      · exfalso; apply tildeU1_notMem_slToTilde_range
        refine ⟨s₂⁻¹ * s₁, ?_⟩
        calc slToTilde (s₂⁻¹ * s₁) = (slToTilde s₂)⁻¹ * slToTilde s₁ := by rw [map_mul, map_inv]
          _ = (slToTilde s₂)⁻¹ * (slToTilde s₂ * tildeU1) := by rw [h]
          _ = tildeU1 := by group
      · exfalso; apply tildeU1_notMem_slToTilde_range
        refine ⟨s₁⁻¹ * s₂, ?_⟩
        calc slToTilde (s₁⁻¹ * s₂) = (slToTilde s₁)⁻¹ * slToTilde s₂ := by rw [map_mul, map_inv]
          _ = (slToTilde s₁)⁻¹ * (slToTilde s₁ * tildeU1) := by rw [← h]
          _ = tildeU1 := by group
      · exact Prod.ext (slToTilde_injective (mul_right_cancel h)) rfl
    have pairToTilde_bij : Function.Bijective pairToTilde := by
      let _ := Fintype.ofFinite (SL(2, ZMod 3) × Bool)
      let _ := Fintype.ofFinite TildeGL2Three
      refine (Fintype.bijective_iff_injective_and_card pairToTilde).mpr ⟨pairToTilde_inj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
        natCard_sl2_three, Nat.card_eq_fintype_card, Fintype.card_bool, natCard_tildeGL2Three]
    let splitTilde : TildeGL2Three ≃ SL(2, ZMod 3) × Bool :=
      (Equiv.ofBijective pairToTilde pairToTilde_bij).symm
    let fTilde_fun : TildeGL2Three → G := fun A ↦
      if (splitTilde A).2 then fSL (splitTilde A).1 * u₀ else fSL (splitTilde A).1
    have hfTilde_false (s : SL(2, ZMod 3)) : fTilde_fun (slToTilde s) = fSL s := by
      change fTilde_fun (pairToTilde (s, false)) = fSL s
      dsimp [fTilde_fun]
      rw [show splitTilde (pairToTilde (s, false)) = (s, false) from
        (Equiv.ofBijective pairToTilde pairToTilde_bij).symm_apply_apply (s, false)]
      rfl
    have hfTilde_true (s : SL(2, ZMod 3)) : fTilde_fun (slToTilde s * tildeU1) = fSL s * u₀ := by
      change fTilde_fun (pairToTilde (s, true)) = fSL s * u₀
      dsimp [fTilde_fun]
      rw [show splitTilde (pairToTilde (s, true)) = (s, true) from
        (Equiv.ofBijective pairToTilde pairToTilde_bij).symm_apply_apply (s, true)]
      rfl
    let fTilde : TildeGL2Three →* G :=
      { toFun := fTilde_fun
        map_one' := by rw [← map_one slToTilde, hfTilde_false, map_one]
        map_mul' := fun A₁ A₂ ↦ by
          let s₁ := (splitTilde A₁).1
          let b₁ := (splitTilde A₁).2
          let s₂ := (splitTilde A₂).1
          let b₂ := (splitTilde A₂).2
          have hA₁ : A₁ = pairToTilde (s₁, b₁) :=
            (Equiv.ofBijective_apply_symm_apply pairToTilde pairToTilde_bij A₁).symm
          have hA₂ : A₂ = pairToTilde (s₂, b₂) :=
            (Equiv.ofBijective_apply_symm_apply pairToTilde pairToTilde_bij A₂).symm
          rw [hA₁, hA₂]
          have hconj_s₂ : u₀ * fSL s₂ = fSL (conjByTildeU1 s₂) * u₀ := by
            rw [← hconj_eq, hconj_u0_spec s₂]; group
          have hconj_tilde_s₂ : tildeU1 * slToTilde s₂ =
              slToTilde (conjByTildeU1 s₂) * tildeU1 := by
            rw [hconj_tildeU1_spec s₂]; group
          have hu₀_sq_fSL : u₀ * u₀ = fSL (slX0 ^ 2) := by
            rw [← sq, hu₀_sq]
            dsimp only [z₀]
            rw [← hfSL_q ⟨slX0 ^ 2, slX0_sq_mem_slQ0⟩]
          have htilde_sq_sl : tildeU1 * tildeU1 = slToTilde (slX0 ^ 2) := by
            rw [← sq, tildeU1_sq_eq_slX0_sq]
          cases b₁ <;> cases b₂ <;> dsimp [pairToTilde]
          · rw [← map_mul, hfTilde_false, hfTilde_false, hfTilde_false, map_mul]
          · rw [← mul_assoc, ← map_mul, hfTilde_true, hfTilde_false, hfTilde_true, map_mul,
              mul_assoc]
          · rw [mul_assoc (slToTilde s₁) tildeU1 (slToTilde s₂), hconj_tilde_s₂, ← mul_assoc,
              ← map_mul, hfTilde_true, hfTilde_true, hfTilde_false,
              mul_assoc (fSL s₁) u₀ (fSL s₂), hconj_s₂, ← mul_assoc, ← map_mul]
          · rw [mul_assoc (slToTilde s₁) tildeU1 (slToTilde s₂ * tildeU1),
              ← mul_assoc tildeU1 (slToTilde s₂) tildeU1, hconj_tilde_s₂,
              mul_assoc (slToTilde (conjByTildeU1 s₂)) tildeU1 tildeU1, htilde_sq_sl,
              ← mul_assoc, ← map_mul, ← map_mul, hfTilde_false, hfTilde_true, hfTilde_true]
            rw [mul_assoc (fSL s₁) u₀ (fSL s₂ * u₀), ← mul_assoc u₀ (fSL s₂) u₀, hconj_s₂,
              mul_assoc (fSL (conjByTildeU1 s₂)) u₀ u₀, hu₀_sq_fSL, ← mul_assoc, ← map_mul,
              ← map_mul] }
    have hfTilde_inj : Function.Injective fTilde := by
      intro A₁ A₂ h
      obtain ⟨⟨s₁, b₁⟩, hA₁⟩ : ∃ p, A₁ = pairToTilde p :=
        ⟨splitTilde A₁, (Equiv.ofBijective_apply_symm_apply pairToTilde pairToTilde_bij A₁).symm⟩
      obtain ⟨⟨s₂, b₂⟩, hA₂⟩ : ∃ p, A₂ = pairToTilde p :=
        ⟨splitTilde A₂, (Equiv.ofBijective_apply_symm_apply pairToTilde pairToTilde_bij A₂).symm⟩
      have h' : fTilde_fun (pairToTilde (s₁, b₁)) = fTilde_fun (pairToTilde (s₂, b₂)) := by
        rw [← hA₁, ← hA₂]; exact h
      rw [hA₁, hA₂]
      cases b₁ <;> cases b₂ <;> dsimp only [pairToTilde] at h' ⊢
      · rw [hfTilde_false, hfTilde_false] at h'
        rw [hfSL_inj h']
      · exfalso
        rw [hfTilde_false, hfTilde_true] at h'
        exact hu₀_notMem_fSL ⟨s₂⁻¹ * s₁, by rw [map_mul, map_inv, h']; group⟩
      · exfalso
        rw [hfTilde_true, hfTilde_false] at h'
        exact hu₀_notMem_fSL ⟨s₁⁻¹ * s₂, by rw [map_mul, map_inv, ← h']; group⟩
      · rw [hfTilde_true, hfTilde_true] at h'
        rw [hfSL_inj (mul_right_cancel h')]
    have hfTilde_bij : Function.Bijective fTilde := by
      let _ := Fintype.ofFinite TildeGL2Three
      let _ := Fintype.ofFinite G
      refine (Fintype.bijective_iff_injective_and_card fTilde).mpr ⟨hfTilde_inj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_tildeGL2Three, hcardG48]
    exact ⟨(MulEquiv.ofBijective fTilde hfTilde_bij).symm⟩

end Papers.arxiv_2402_06157

end
