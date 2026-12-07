module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Roberto Civino, Riccardo
   Invernizzi, "Optimal s-boxes against alternative operations and linear propagation",
   arXiv:2403.20059 (v3), https://arxiv.org/abs/2403.20059, DOI:
   https://doi.org/10.1016/j.disc.2025.114870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20059.AltOperation
public import Papers.arxiv_2403_20059.SBoxTables
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_20059.Idea2LocalHelpers

/-!
# Alternative Differential Uniformity and Dimension-4 Operation Classification

This module formalizes the first part of Section 3 (`sec3_sbox.tex`) of Calderini, Civino, and
Invernizzi (*Optimal s-boxes against alternative operations and linear propagation*,
`arXiv:2403.20059v3`):

1. **`∘`-DDT and `∘`-differential uniformity**: `liftAlt`, `altDDTEntry`,
   `altDDTEntry_eq_card_filter`, `altDifferentialUniformity`, and bound/attainment lemmas.
2. **Classification and count on $\mathbb{F}_2^4$ (`prop:dim4alt` & Erratum 2)**:
   `isDualTranslationSubgroup_of_finrank_le_four`, `prop_dim4alt_structure`,
   `finrank_weakKeySubspace_xorTranslationSubgroup_bitVec4`,
   `card_nonclassical_regularElemAbelianTwoSubgroup_bitVec4` (`105` non-classical subgroups of
   $\mathrm{AGL}(\mathbb{F}_2^4, +)$), and `card_regularElemAbelianTwoSubgroup_bitVec4` (`106`
   total including $T_+$).

Affine invariance, $H_\circ$-coset invariance, and the nonexistence of $\delta^\circ_f \in
\{2, 14\}$ on $\mathbb{F}_2^4$ are in `Papers.arxiv_2403_20059.OptimalSBoxesInvariance`.

All results are proved under standard Lean axioms.
-/

public section

open scoped Affine

namespace Papers.arxiv_2403_20059

section ZMod2Helpers

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h1, zero_smul]

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

end ZMod2Helpers

/-! ### `∘`-DDT and `∘`-Differential Uniformity (`sec3_sbox.tex`) -/

section AltDifferential

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {T : Subgroup (V ≃ᵃ[ZMod 2] V)}

/-- Lift a function `f : V → V` to `WithAltOp hT → WithAltOp hT`. -/
def liftAlt (hT : IsRegularElemAbelianTwoSubgroup T) (f : V → V) :
    WithAltOp hT → WithAltOp hT :=
  fun x ↦ WithAltOp.ofVal (f x.val)

theorem liftAlt_def (hT : IsRegularElemAbelianTwoSubgroup T) (f : V → V) :
    liftAlt hT f = fun x ↦ WithAltOp.ofVal (f x.val) := by ext x; rw [liftAlt]

@[simp]
theorem liftAlt_apply (hT : IsRegularElemAbelianTwoSubgroup T) (f : V → V) (x : WithAltOp hT) :
    liftAlt hT f x = WithAltOp.ofVal (f x.val) := by rw [liftAlt_def]

private def withAltOpEquiv (hT : IsRegularElemAbelianTwoSubgroup T) : WithAltOp hT ≃ V where
  toFun := WithAltOp.val
  invFun := WithAltOp.ofVal
  left_inv := WithAltOp.ofVal_val hT
  right_inv := WithAltOp.val_ofVal hT

/-- Entry `(a, b)` of the difference distribution table of `f : V → V` with respect to `∘`. -/
noncomputable def altDDTEntry (hT : IsRegularElemAbelianTwoSubgroup T)
    (f : V → V) (a b : V) : ℕ :=
  BooleanFunction.ddtEntry (liftAlt hT f) (WithAltOp.ofVal a) (WithAltOp.ofVal b)

theorem altDDTEntry_def (hT : IsRegularElemAbelianTwoSubgroup T) (f : V → V) (a b : V) :
    altDDTEntry hT f a b =
      BooleanFunction.ddtEntry (liftAlt hT f) (WithAltOp.ofVal a) (WithAltOp.ofVal b) := by
  rw [altDDTEntry]

@[simp]
theorem altDDTEntry_eq_card_filter [Fintype V] [DecidableEq V]
    (hT : IsRegularElemAbelianTwoSubgroup T) (f : V → V) (a b : V) :
    altDDTEntry hT f a b =
      (Finset.univ.filter fun x : V ↦ altAdd hT (f x) (f (altAdd hT x a)) = b).card := by
  classical
  have hfin : Fintype (WithAltOp hT) := Fintype.ofEquiv V (withAltOpEquiv hT).symm
  rw [altDDTEntry_def, BooleanFunction.ddtEntry_def,
    @Nat.card_eq_fintype_card _ (Subtype.fintype _), Fintype.card_subtype, Finset.card_filter,
    Finset.card_filter]
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ h ↦ WithAltOp.ext hT h)
    (fun y _ ↦ ⟨WithAltOp.ofVal y, Finset.mem_univ _, rfl⟩) (fun x _ ↦ ?_)
  have hiff :
      liftAlt hT f (x + WithAltOp.ofVal a) - liftAlt hT f x = WithAltOp.ofVal b ↔
        altAdd hT (f x.val) (f (altAdd hT x.val a)) = b :=
    ⟨fun hx ↦ by simpa [altAdd_comm hT] using congrArg WithAltOp.val hx,
     fun hy ↦ by apply WithAltOp.ext hT; simpa [altAdd_comm hT] using hy⟩
  by_cases h1 : liftAlt hT f (x + WithAltOp.ofVal a) - liftAlt hT f x = WithAltOp.ofVal b
  · have h2 := hiff.mp h1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
  · have h2 : ¬ altAdd hT (f x.val) (f (altAdd hT x.val a)) = b := fun h2 ↦ h1 (hiff.mpr h2)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

/-- The `∘`-differential uniformity `δ^∘_f` of `f : V → V`. -/
noncomputable def altDifferentialUniformity (hT : IsRegularElemAbelianTwoSubgroup T)
    (f : V → V) : ℕ :=
  BooleanFunction.differentialUniformity (liftAlt hT f)

theorem altDifferentialUniformity_def (hT : IsRegularElemAbelianTwoSubgroup T) (f : V → V) :
    altDifferentialUniformity hT f =
      BooleanFunction.differentialUniformity (liftAlt hT f) := by
  rw [altDifferentialUniformity]

theorem altDDTEntry_le_altDifferentialUniformity [Finite V]
    (hT : IsRegularElemAbelianTwoSubgroup T) {f : V → V} {a : V} (ha : a ≠ 0) (b : V) :
    altDDTEntry hT f a b ≤ altDifferentialUniformity hT f := by
  have hfin : Finite (WithAltOp hT) := Finite.of_equiv V (withAltOpEquiv hT).symm
  have ha' : (WithAltOp.ofVal (hT := hT) a) ≠ 0 := fun h0 ↦ ha (congrArg WithAltOp.val h0)
  exact @BooleanFunction.ddtEntry_le_differentialUniformity _ _ _ _ hfin _ _ ha' (WithAltOp.ofVal b)

theorem altDifferentialUniformity_le_iff [Finite V]
    (hT : IsRegularElemAbelianTwoSubgroup T) {f : V → V} {k : ℕ} :
    altDifferentialUniformity hT f ≤ k ↔
      ∀ a : V, a ≠ 0 → ∀ b : V, altDDTEntry hT f a b ≤ k := by
  have hfin : Finite (WithAltOp hT) := Finite.of_equiv V (withAltOpEquiv hT).symm
  rw [altDifferentialUniformity_def, @BooleanFunction.differentialUniformity_le_iff _ _ _ _ hfin]
  refine ⟨fun h a ha b ↦ h (WithAltOp.ofVal a) (fun h0 ↦ ha (congrArg WithAltOp.val h0))
    (WithAltOp.ofVal b), fun h a ha b ↦ ?_⟩
  have hval : a.val ≠ 0 := fun h0 ↦ ha (WithAltOp.ext hT h0)
  simpa [altDDTEntry_def] using h a.val hval b.val

end AltDifferential

/-! ### Classification and Count of Alternative Operations on $\mathbb{F}_2^4$ (`prop:dim4alt`) -/

section Dim4Classification

private noncomputable def altMulLin {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)
    (a : V) : V →ₗ[ZMod 2] V where
  toFun x := altMul hT x a
  map_add' x y := altMul_add_left hT x y a
  map_smul' c x := altMul_smul_left hT c x a

private lemma altMulLin_comp_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)
    (a x : V) : altMulLin hT a (altMulLin hT a x) = 0 := by
  simp only [altMulLin, LinearMap.coe_mk, AddHom.coe_mk, altMul_eq_linearPart_add_self, map_add]
  have h1 : altLinearPart hT a (altLinearPart hT a x) = x :=
    congrArg (fun e : V ≃ₗ[ZMod 2] V ↦ e x) (altLinearPart_mul_self hT a)
  rw [h1]
  calc (x + altLinearPart hT a x) + (altLinearPart hT a x + x)
        = (x + x) + (altLinearPart hT a x + altLinearPart hT a x) := by abel
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

private lemma altMulLin_comm {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)
    (a b x : V) : altMulLin hT a (altMulLin hT b x) = altMulLin hT b (altMulLin hT a x) := by
  have hcomm :
      altLinearPart hT a * altLinearPart hT b = altLinearPart hT b * altLinearPart hT a := by
    rw [← altLinearPart_altAdd, altAdd_comm hT a b, altLinearPart_altAdd]
  have hlin :
      altLinearPart hT a (altLinearPart hT b x) = altLinearPart hT b (altLinearPart hT a x) := by
    simpa [mul_apply_eq_comp] using congrArg (fun e : V ≃ₗ[ZMod 2] V ↦ e x) hcomm
  simp only [altMulLin, LinearMap.coe_mk, AddHom.coe_mk, altMul_eq_linearPart_add_self,
    map_add, hlin]; abel

private lemma isDualTranslationSubgroup_of_forall_altMul_mem
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)
    (hmul : ∀ a b : V, altMul hT a b ∈ weakKeySubspace hT) :
    IsDualTranslationSubgroup hT := by
  rw [isDualTranslationSubgroup_def]
  rintro _ ⟨τ₀, hτ₀, rfl⟩
  rcases mem_xorTranslationSubgroup_iff.mp hτ₀ with ⟨a, rfl⟩
  rw [altAGLPerm_def, Subgroup.mem_normalizer_iff]
  have hconj : ∀ τ ∈ T,
      ∃ τ' ∈ T, affineToPerm (xorTrans a) * affineToPerm τ * (affineToPerm (xorTrans a))⁻¹ =
        affineToPerm τ' := by
    intro τ hτ
    have hw := hmul a (τ 0)
    have hlin_w := (mem_weakKeySubspace_iff_altLinearPart_eq_one hT).mp hw
    have heq_sum : altAdd hT a (τ 0) + a = altAdd hT (τ 0) (altMul hT a (τ 0)) := by
      rw [(mem_weakKeySubspace_iff hT).mp hw (τ 0), altMul_def]
      calc altAdd hT a (τ 0) + a = (τ 0 + τ 0) + (altAdd hT a (τ 0) + a) := by
            rw [zmod2_add_self, zero_add]
        _ = τ 0 + (a + τ 0 + altAdd hT a (τ 0)) := by abel
    have hlin_eq : altLinearPart hT (altAdd hT a (τ 0) + a) = altLinearPart hT (τ 0) := by
      rw [heq_sum, altLinearPart_altAdd, hlin_w, mul_one]
    refine ⟨altTrans hT (altAdd hT a (τ 0) + a), altTrans_mem hT _, ?_⟩; ext x
    have hperm_symm : (Equiv.symm (affineToPerm (xorTrans a))) x = x + a := by
      rw [Equiv.symm_apply_eq, affineToPerm_apply, xorTrans_apply, add_assoc, zmod2_add_self,
        add_zero]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, affineToPerm_apply, Equiv.Perm.inv_def]
    conv_lhs => rw [hperm_symm, ← (altTrans_eq_iff hT).mpr ⟨hτ, rfl⟩]
    have hv1 : altTrans hT (altAdd hT a (τ 0) + a) x =
        altLinearPart hT (altAdd hT a (τ 0) + a) x + (altAdd hT a (τ 0) + a) := by
      simpa [altAdd_def] using altAdd_eq_linearPart_add hT x (altAdd hT a (τ 0) + a)
    have hv2 : altTrans hT (τ 0) (x + a) = altLinearPart hT (τ 0) (x + a) + τ 0 := by
      simpa [altAdd_def] using altAdd_eq_linearPart_add hT (x + a) (τ 0)
    rw [hv1, hv2, hlin_eq, altAdd_eq_linearPart_add, (altLinearPart hT (τ 0)).map_add,
      xorTrans_apply]; abel
  intro π; refine ⟨?_, ?_⟩
  · rintro ⟨τ, hτ, rfl⟩; obtain ⟨τ', hτ', h⟩ := hconj τ hτ; exact ⟨τ', hτ', h.symm⟩
  · rintro ⟨τ, hτ, hτeq⟩; obtain ⟨τ', hτ', h⟩ := hconj τ hτ; refine ⟨τ', hτ', ?_⟩
    have hsq : affineToPerm (xorTrans a) * affineToPerm (xorTrans a) = 1 := by
      ext x; simp [add_assoc, zmod2_add_self]
    calc affineToPerm τ' = affineToPerm (xorTrans a) * affineToPerm τ *
          (affineToPerm (xorTrans a))⁻¹ := h.symm
      _ = ((affineToPerm (xorTrans a) * affineToPerm (xorTrans a)) * π) *
          (affineToPerm (xorTrans a) * affineToPerm (xorTrans a))⁻¹ := by rw [hτeq]; group
      _ = π := by rw [hsq, one_mul, inv_one, mul_one]

/-- Every regular elementary abelian $2$-subgroup `T ≤ AGL(V, +)` on a space of dimension `≤ 4`
automatically satisfies the dual translation condition `T_+ < AGL(V, ∘)`. -/
theorem isDualTranslationSubgroup_of_finrank_le_four
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (hdim : Module.finrank (ZMod 2) V ≤ 4)
    {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T) :
    IsDualTranslationSubgroup hT := by
  apply isDualTranslationSubgroup_of_forall_altMul_mem hT
  intro a b; by_contra hw_not
  let w : V := altMul hT a b
  have hsymm : ∀ x y : V, altMulLin hT x y = altMulLin hT y x := fun x y ↦ altMul_comm hT y x
  have hself : ∀ x : V, altMulLin hT x x = 0 := fun x ↦ altMul_self hT x
  have hw_ab : altMulLin hT a b = w := altMul_comm hT b a
  have hw_ba : altMulLin hT b a = w := rfl
  have hw_ne : w ≠ 0 := fun h0 ↦
    hw_not (by dsimp [w] at h0; rw [h0]; exact (weakKeySubspace hT).zero_mem)
  have hsmul0 : ∀ {c : ZMod 2} {z : V}, z ≠ 0 → c • z = 0 → c = 0 := by
    intro c z hz hcz; rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rfl
    · exact absurd (by simpa using hcz) hz
  obtain ⟨c, hc_ne⟩ : ∃ c : V, altMulLin hT w c ≠ 0 := by
    by_contra hall; push Not at hall; apply hw_not
    rw [mem_weakKeySubspace_iff]; intro x
    have hm : altMul hT x w = 0 := by change altMulLin hT w x = 0; exact hall x
    rw [altMul_def] at hm
    calc altAdd hT x w = altAdd hT x w + ((x + w) + (x + w)) := by rw [zmod2_add_self, add_zero]
      _ = (x + w + altAdd hT x w) + (x + w) := by abel
      _ = x + w := by rw [hm, zero_add]
  have hwa : altMulLin hT w a = 0 := by rw [hsymm w a, ← hw_ab]; exact altMulLin_comp_self hT a b
  have hwb : altMulLin hT w b = 0 := by
    rw [hsymm w b, ← hw_ba, altMulLin_comm hT b b a]; exact altMulLin_comp_self hT b a
  have hww : altMulLin hT w w = 0 := hself w
  have haw : altMulLin hT a w = 0 := by rw [hsymm a w]; exact hwa
  have hbw : altMulLin hT b w = 0 := by rw [hsymm b w]; exact hwb
  have hbwc : altMulLin hT b (altMulLin hT w c) = 0 := by
    rw [hsymm w c, ← hw_ba, altMulLin_comm hT c b a]; exact altMulLin_comp_self hT b _
  have hli_abw : LinearIndependent (ZMod 2) ![a, b, w] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hg
    have hga : g 1 = 0 :=
      hsmul0 hw_ne (by simpa [hself, hw_ab, haw] using congrArg (altMulLin hT a) hg)
    have hgb : g 0 = 0 :=
      hsmul0 hw_ne (by simpa [hself, hw_ba, hbw] using congrArg (altMulLin hT b) hg)
    have hgc : g 2 = 0 := hsmul0 hw_ne (by simpa [hgb, hga] using hg)
    intro i; fin_cases i <;> assumption
  have hker_ge : 3 ≤ Module.finrank (ZMod 2) (LinearMap.ker (altMulLin hT w)) := by
    have hle : Submodule.span (ZMod 2) (Set.range ![a, b, w]) ≤ LinearMap.ker (altMulLin hT w) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    have h1 := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card hli_abw, Fintype.card_fin] at h1
  have hrk := LinearMap.finrank_range_add_finrank_ker (altMulLin hT w)
  have hrange_a_le_ker : LinearMap.range (altMulLin hT a) ≤ LinearMap.ker (altMulLin hT a) := by
    rintro _ ⟨x, rfl⟩; exact altMulLin_comp_self hT a x
  have hrk_a := LinearMap.finrank_range_add_finrank_ker (altMulLin hT a)
  have hrange_a_mono := Submodule.finrank_mono hrange_a_le_ker
  have hwc_in_ra : altMulLin hT w c ∈ LinearMap.range (altMulLin hT a) := by
    refine ⟨altMulLin hT c b, ?_⟩
    rw [hsymm w c, ← hw_ab, altMulLin_comm hT c a b]
  have hw_in_ra : w ∈ LinearMap.range (altMulLin hT a) := ⟨b, hw_ab⟩
  have hcontra_cw : altMulLin hT w c = w → False := fun hcw' ↦ by
    have hcw : altMulLin hT c w = w := by rw [hsymm c w]; exact hcw'
    have h0 := altMulLin_comp_self hT c w; rw [hcw, hcw] at h0; exact hw_ne h0
  have hwc_span : altMulLin hT w c ∈ Submodule.span (ZMod 2) ({a, w} : Set V) := by
    by_cases hra2 : Module.finrank (ZMod 2) (LinearMap.range (altMulLin hT a)) = 2
    · have hker_a_eq : LinearMap.range (altMulLin hT a) = LinearMap.ker (altMulLin hT a) :=
        Submodule.eq_of_le_of_finrank_eq hrange_a_le_ker (by omega)
      have ha_in_ra : a ∈ LinearMap.range (altMulLin hT a) := by rw [hker_a_eq]; exact hself a
      have hli_aw : LinearIndependent (ZMod 2) ![a, w] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have hg0 : g 0 = 0 :=
          hsmul0 hw_ne (by simpa [hw_ba, hbw] using congrArg (altMulLin hT b) hg)
        have hg1 : g 1 = 0 := hsmul0 hw_ne (by simpa [hg0] using hg)
        intro i; fin_cases i <;> assumption
      have hspan_aw :
          Submodule.span (ZMod 2) (Set.range ![a, w]) = LinearMap.range (altMulLin hT a) := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
        · rw [finrank_span_eq_card hli_aw, Fintype.card_fin, hra2]
      have hpair : Set.range ![a, w] = ({a, w} : Set V) := by
        ext z; refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], ?_⟩
        rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      rw [← hpair, hspan_aw]; exact hwc_in_ra
    · have hra1 : Module.finrank (ZMod 2) (LinearMap.range (altMulLin hT a)) = 1 := by
        have hne0 : Module.finrank (ZMod 2) (LinearMap.range (altMulLin hT a)) ≠ 0 := fun h0 ↦
          hw_ne ((Submodule.finrank_eq_zero.mp h0 ▸ hw_in_ra : w ∈ (⊥ : Submodule (ZMod 2) V)))
        omega
      have hspan_w : Submodule.span (ZMod 2) ({w} : Set V) = LinearMap.range (altMulLin hT a) :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_in_ra))
          (by rw [finrank_span_singleton hw_ne, hra1])
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp)) (hspan_w ▸ hwc_in_ra)
  rw [Submodule.mem_span_pair] at hwc_span
  obtain ⟨α, β, hαβ⟩ := hwc_span
  have hα : α = 0 := hsmul0 hw_ne (by
    simpa [hbwc, hw_ba, hbw] using congrArg (altMulLin hT b) hαβ)
  rw [hα, zero_smul, zero_add] at hαβ
  rcases zmod2_eq_zero_or_one β with rfl | rfl
  · rw [zero_smul] at hαβ; exact hc_ne hαβ.symm
  · rw [one_smul] at hαβ; exact hcontra_cw hαβ.symm

/-- Proposition `prop:dim4alt` (structural part): every non-classical regular elementary abelian
$2$-subgroup `T` of `AGL(BitVec4, +)` satisfies `T_+ < AGL(BitVec4, ∘)` and `dim W_∘ = 2`. -/
theorem prop_dim4alt_structure {T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hne : T ≠ xorTranslationSubgroup BitVec4) :
    IsDualTranslationSubgroup hT ∧ Module.finrank (ZMod 2) (weakKeySubspace hT) = 2 := by
  have hdim4 : Module.finrank (ZMod 2) BitVec4 = 4 := by rw [Module.finrank_pi, Fintype.card_fin]
  have hdual := isDualTranslationSubgroup_of_finrank_le_four (by omega) hT
  have hle := finrank_weakKeySubspace_le_sub_two hT hne
  have hge := two_sub_mod_le_finrank_weakKeySubspace hT (by omega) hdual
  exact ⟨hdual, by omega⟩

/-- Erratum 2 witness: the classical XOR translation subgroup `T_+` is a regular elementary abelian
$2$-subgroup of `AGL(BitVec4, +)` with `dim W_+ = 4 ≠ 2`. -/
theorem finrank_weakKeySubspace_xorTranslationSubgroup_bitVec4 :
    Module.finrank (ZMod 2)
      (weakKeySubspace
        (isRegularElemAbelianTwoSubgroup_xorTranslationSubgroup (V := BitVec4))) = 4 := by
  have htop :
      weakKeySubspace
        (isRegularElemAbelianTwoSubgroup_xorTranslationSubgroup (V := BitVec4)) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro k; rw [mem_weakKeySubspace_iff]; intro x; rw [altAdd_def]
    have heq :
        altTrans (isRegularElemAbelianTwoSubgroup_xorTranslationSubgroup (V := BitVec4)) k =
          xorTrans k :=
      (altTrans_eq_iff _).mpr ⟨xorTrans_mem_xorTranslationSubgroup k, by simp⟩
    rw [heq, xorTrans_apply]
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

private noncomputable def quotSympForm
    (W : Submodule (ZMod 2) BitVec4) (hdimW : Module.finrank (ZMod 2) W = 2) :
    BitVec4 → BitVec4 → ZMod 2 :=
  have hdim4 : Module.finrank (ZMod 2) BitVec4 = 4 := by rw [Module.finrank_pi, Fintype.card_fin]
  have hq : Module.finrank (ZMod 2) (BitVec4 ⧸ W) = 2 := by
    have := Submodule.finrank_quotient_add_finrank W; omega
  let qB := Module.finBasisOfFinrankEq (ZMod 2) (BitVec4 ⧸ W) hq
  fun x y ↦ qB.repr (Submodule.mkQ W x) 0 * qB.repr (Submodule.mkQ W y) 1 +
    qB.repr (Submodule.mkQ W x) 1 * qB.repr (Submodule.mkQ W y) 0

private lemma quotSympForm_props
    (W : Submodule (ZMod 2) BitVec4) (hdimW : Module.finrank (ZMod 2) W = 2) :
    let ω := quotSympForm W hdimW
    (∀ x₁ x₂ y, ω (x₁ + x₂) y = ω x₁ y + ω x₂ y) ∧
    (∀ x y₁ y₂, ω x (y₁ + y₂) = ω x y₁ + ω x y₂) ∧
    (∀ (c : ZMod 2) x y, ω (c • x) y = c * ω x y) ∧
    (∀ x, ω x x = 0) ∧
    (∀ w ∈ W, ∀ x, ω w x = 0) ∧
    (∀ x, ∀ w ∈ W, ω x w = 0) ∧
    (∃ u₀ u₁ : BitVec4, ω u₀ u₁ = 1 ∧
      ∀ z : BitVec4, ∃ w ∈ W, z = ω z u₁ • u₀ + ω u₀ z • u₁ + w) ∧
    (∀ a : BitVec4, (∀ x : BitVec4, ω x a = 0) → a ∈ W) := by
  dsimp only [quotSympForm]
  have hdim4 : Module.finrank (ZMod 2) BitVec4 = 4 := by rw [Module.finrank_pi, Fintype.card_fin]
  have hq : Module.finrank (ZMod 2) (BitVec4 ⧸ W) = 2 := by
    have := Submodule.finrank_quotient_add_finrank W; omega
  let qB := Module.finBasisOfFinrankEq (ZMod 2) (BitVec4 ⧸ W) hq
  let π := Submodule.mkQ W
  set ω : BitVec4 → BitVec4 → ZMod 2 := fun x y ↦
    qB.repr (π x) 0 * qB.repr (π y) 1 + qB.repr (π x) 1 * qB.repr (π y) 0
  have h1 : ∀ x₁ x₂ y, ω (x₁ + x₂) y = ω x₁ y + ω x₂ y := fun _ _ _ ↦ by
    simp only [ω, map_add, Finsupp.add_apply]; ring
  have h2 : ∀ x y₁ y₂, ω x (y₁ + y₂) = ω x y₁ + ω x y₂ := fun _ _ _ ↦ by
    simp only [ω, map_add, Finsupp.add_apply]; ring
  have h3 : ∀ (c : ZMod 2) x y, ω (c • x) y = c * ω x y := fun _ _ _ ↦ by
    simp only [ω, map_smul, Finsupp.smul_apply, smul_eq_mul]; ring
  have h4 : ∀ x, ω x x = 0 := fun x ↦ by
    dsimp [ω]; rw [mul_comm (qB.repr (π x) 1)]; exact zmod2_add_self _
  have h5 : ∀ w ∈ W, ∀ x, ω w x = 0 := fun w hw x ↦ by
    have hπ : π w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw; simp [ω, hπ]
  have h6 : ∀ x, ∀ w ∈ W, ω x w = 0 := fun x w hw ↦ by
    have hπ : π w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw; simp [ω, hπ]
  obtain ⟨u₀, hu₀⟩ := Submodule.mkQ_surjective W (qB 0)
  obtain ⟨u₁, hu₁⟩ := Submodule.mkQ_surjective W (qB 1)
  have hu₀' : π u₀ = qB 0 := hu₀
  have hu₁' : π u₁ = qB 1 := hu₁
  have h01 : ω u₀ u₁ = 1 := by
    simp [ω, hu₀', hu₁', Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  refine ⟨h1, h2, h3, h4, h5, h6, ⟨u₀, u₁, h01, fun z ↦ ?_⟩, fun a ha ↦ ?_⟩
  · have hzu1 : ω z u₁ = qB.repr (π z) 0 := by
      simp [ω, hu₁']
    have hu0z : ω u₀ z = qB.repr (π z) 1 := by
      simp [ω, hu₀', Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    change ∃ w ∈ W, z = ω z u₁ • u₀ + ω u₀ z • u₁ + w
    rw [hzu1, hu0z]
    have hq_eq : π z = π (qB.repr (π z) 0 • u₀ + qB.repr (π z) 1 • u₁) := by
      have hsum := (qB.sum_repr (π z)).symm
      rw [Fin.sum_univ_two] at hsum; simpa [π, hu₀', hu₁', map_add, map_smul] using hsum
    have hw : z + (qB.repr (π z) 0 • u₀ + qB.repr (π z) 1 • u₁) ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change π (z + (qB.repr (π z) 0 • u₀ + qB.repr (π z) 1 • u₁)) = 0
      rw [map_add, ← hq_eq, zmod2_add_self]
    refine ⟨_, hw, ?_⟩
    calc z = z + ((qB.repr (π z) 0 • u₀ + qB.repr (π z) 1 • u₁) +
          (qB.repr (π z) 0 • u₀ + qB.repr (π z) 1 • u₁)) := by rw [zmod2_add_self, add_zero]
      _ = _ := by abel
  · change ∀ x : BitVec4, ω x a = 0 at ha
    rw [← Submodule.Quotient.mk_eq_zero]; change π a = 0; apply qB.repr.injective
    have ha0 := ha u₁; have ha1 := ha u₀
    simp only [ω, hu₀', hu₁', Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      one_mul, zero_mul, add_zero, zero_add] at ha0 ha1
    ext i; simp only [map_zero, Finsupp.zero_apply]; fin_cases i <;> assumption

private lemma altMul_eq_quotSympForm_smul {T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hdimW : Module.finrank (ZMod 2) (weakKeySubspace hT) = 2) :
    ∃ u₀ u₁ : BitVec4,
      quotSympForm (weakKeySubspace hT) hdimW u₀ u₁ = 1 ∧
      ∀ x y : BitVec4,
        altMul hT x y = quotSympForm (weakKeySubspace hT) hdimW x y • altMul hT u₀ u₁ := by
  obtain ⟨_, _, _, _, _, _, ⟨u₀, u₁, h01, hdecomp⟩, _⟩ :=
    quotSympForm_props (weakKeySubspace hT) hdimW
  refine ⟨u₀, u₁, h01, fun x y ↦ ?_⟩
  obtain ⟨wx, hwx, hx_eq⟩ := hdecomp x; obtain ⟨wy, hwy, hy_eq⟩ := hdecomp y
  have hmul0 : ∀ w ∈ weakKeySubspace hT, ∀ z : BitVec4, altMul hT w z = 0 := fun w hw z ↦ by
    rw [altMul_comm, altMul_def, (mem_weakKeySubspace_iff hT).mp hw z]; exact zmod2_add_self _
  have hw_r : ∀ z : BitVec4, altMul hT z wy = 0 := fun z ↦ by rw [altMul_comm]; exact hmul0 wy hwy z
  set ω := quotSympForm (weakKeySubspace hT) hdimW
  calc altMul hT x y = altMul hT (ω x u₁ • u₀ + ω u₀ x • u₁ + wx)
        (ω y u₁ • u₀ + ω u₀ y • u₁ + wy) := by rw [← hx_eq, ← hy_eq]
    _ = (ω x u₁ * ω u₀ y + ω u₀ x * ω y u₁) • altMul hT u₀ u₁ := by
      simp only [altMul_add_left, altMul_add_right, altMul_smul_left, altMul_smul_right,
        altMul_self, hmul0 wx hwx, hw_r, smul_zero, add_zero, zero_add,
        altMul_comm hT u₁ u₀, add_smul, smul_smul]
      rw [mul_comm (ω y u₁), mul_comm (ω u₀ y)]; abel
    _ = ω x y • altMul hT u₀ u₁ := by
      congr 1; dsimp only [ω, quotSympForm] at h01 ⊢
      set qB := Module.finBasisOfFinrankEq (ZMod 2) (BitVec4 ⧸ weakKeySubspace hT) _
      let px0 := qB.repr (Submodule.Quotient.mk x) 0
      let px1 := qB.repr (Submodule.Quotient.mk x) 1
      let py0 := qB.repr (Submodule.Quotient.mk y) 0
      let py1 := qB.repr (Submodule.Quotient.mk y) 1
      let pu0 := qB.repr (Submodule.Quotient.mk u₀) 0
      let pu1 := qB.repr (Submodule.Quotient.mk u₀) 1
      let pv0 := qB.repr (Submodule.Quotient.mk u₁) 0
      let pv1 := qB.repr (Submodule.Quotient.mk u₁) 1
      change (px0 * pv1 + px1 * pv0) * (pu0 * py1 + pu1 * py0) +
          (pu0 * px1 + pu1 * px0) * (py0 * pv1 + py1 * pv0) = px0 * py1 + px1 * py0
      have h01' : pu0 * pv1 + pu1 * pv0 = 1 := h01
      have hchar2 : (2 : ZMod 2) = 0 := by decide
      calc (px0 * pv1 + px1 * pv0) * (pu0 * py1 + pu1 * py0) +
            (pu0 * px1 + pu1 * px0) * (py0 * pv1 + py1 * pv0)
          = (px0 * py1 + px1 * py0) * (pu0 * pv1 + pu1 * pv0) +
            2 * (px0 * py0 * pu1 * pv1 + px1 * py1 * pu0 * pv0) := by ring
        _ = px0 * py1 + px1 * py0 := by rw [h01', hchar2]; ring

private lemma exists_unique_error_generator_of_finrank_eq_two
    {T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hdimW : Module.finrank (ZMod 2) (weakKeySubspace hT) = 2) :
    ∃! b : BitVec4, b ∈ weakKeySubspace hT ∧ b ≠ 0 ∧ errorSet hT = ({0, b} : Set BitVec4) := by
  have hdim4 : Module.finrank (ZMod 2) BitVec4 = 4 := by rw [Module.finrank_pi, Fintype.card_fin]
  have hdual := isDualTranslationSubgroup_of_finrank_le_four (by omega) hT
  obtain ⟨u₀, u₁, _, hform⟩ := altMul_eq_quotSympForm_smul hT hdimW
  let b := altMul hT u₀ u₁
  have hb_mem : b ∈ weakKeySubspace hT := altMul_mem_weakKeySubspace hT hdual u₀ u₁
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have htop : weakKeySubspace hT = ⊤ := by
      rw [Submodule.eq_top_iff']; intro k; rw [mem_weakKeySubspace_iff]; intro x
      have hc := hform x k; change altMul hT x k = _ • b at hc
      rw [hb0, smul_zero, altMul_def] at hc
      calc altAdd hT x k = altAdd hT x k + ((x + k) + (x + k)) := by rw [zmod2_add_self, add_zero]
        _ = (x + k + altAdd hT x k) + (x + k) := by abel
        _ = x + k := by rw [hc, zero_add]
    have : Module.finrank (ZMod 2) (weakKeySubspace hT) = 4 := by rw [htop, finrank_top, hdim4]
    omega
  have herr_eq : errorSet hT = ({0, b} : Set BitVec4) := by
    ext y; simp only [mem_errorSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, z, rfl⟩; rw [hform x z]
      rcases zmod2_eq_zero_or_one (quotSympForm (weakKeySubspace hT) hdimW x z) with h | h
      · left; rw [h, zero_smul]
      · right; rw [h, one_smul]
    · rintro (rfl | rfl)
      · exact ⟨0, 0, altMul_zero hT 0⟩
      · exact ⟨u₀, u₁, rfl⟩
  refine ⟨b, ⟨hb_mem, hb_ne, herr_eq⟩, fun b' ⟨_, hb'ne, herr'⟩ ↦ ?_⟩
  have hb'_in : b' ∈ ({0, b} : Set BitVec4) := by rw [← herr_eq, herr']; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hb'ne, false_or] at hb'_in; exact hb'_in

private lemma eq_of_weakKeySubspace_eq_of_errorSet_eq
    {T₁ T₂ : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4)}
    (hT₁ : IsRegularElemAbelianTwoSubgroup T₁) (hT₂ : IsRegularElemAbelianTwoSubgroup T₂)
    (hW : weakKeySubspace hT₁ = weakKeySubspace hT₂)
    (hdimW : Module.finrank (ZMod 2) (weakKeySubspace hT₁) = 2)
    (b : BitVec4) (hb0 : b ≠ 0)
    (herr₁ : errorSet hT₁ = ({0, b} : Set BitVec4))
    (herr₂ : errorSet hT₂ = ({0, b} : Set BitVec4)) : T₁ = T₂ := by
  have hgen_of : ∀ {T' : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4)}
      (hT' : IsRegularElemAbelianTwoSubgroup T') (herr' : errorSet hT' = ({0, b} : Set BitVec4))
      (w₀ w₁ : BitVec4)
      (hform' : ∀ x y : BitVec4, ∃ c : ZMod 2, altMul hT' x y = c • altMul hT' w₀ w₁),
      altMul hT' w₀ w₁ = b := by
    intro T' hT' herr' w₀ w₁ hform'
    have hne : altMul hT' w₀ w₁ ≠ 0 := fun h0 ↦ by
      rcases (mem_errorSet_iff hT').mp (by rw [herr']; simp : b ∈ errorSet hT') with ⟨x', y', hxy⟩
      obtain ⟨c, hc⟩ := hform' x' y'; rw [h0, smul_zero] at hc; exact hb0 (hxy.symm.trans hc)
    have hmem : altMul hT' w₀ w₁ ∈ ({0, b} : Set BitVec4) := by
      rw [← herr']; exact altMul_mem_errorSet hT' w₀ w₁
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hne, false_or] at hmem; exact hmem
  obtain ⟨u₀, u₁, _, hform₁⟩ := altMul_eq_quotSympForm_smul hT₁ hdimW
  have hgen₁ := hgen_of hT₁ herr₁ u₀ u₁ (fun x y ↦ ⟨_, hform₁ x y⟩)
  obtain ⟨v₀, v₁, _, hform₂⟩ := altMul_eq_quotSympForm_smul hT₂ (hW ▸ hdimW)
  have hgen₂ := hgen_of hT₂ herr₂ v₀ v₁ (fun x y ↦ ⟨_, hform₂ x y⟩)
  have hmul_eq : ∀ x y : BitVec4, altMul hT₁ x y = altMul hT₂ x y := fun x y ↦ by
    have hω_eq : quotSympForm (weakKeySubspace hT₁) hdimW x y =
        quotSympForm (weakKeySubspace hT₂) (hW ▸ hdimW) x y := by
      have hcongr : ∀ (W₁ W₂ : Submodule (ZMod 2) BitVec4) (h : W₁ = W₂)
          (hd : Module.finrank (ZMod 2) W₁ = 2),
          quotSympForm W₁ hd x y = quotSympForm W₂ (h ▸ hd) x y := by
        rintro W₁ _ rfl hd; rfl
      exact hcongr _ _ hW hdimW
    rw [hform₁ x y, hgen₁, hform₂ x y, hgen₂, hω_eq]
  have htrans_eq : ∀ a : BitVec4, altTrans hT₁ a = altTrans hT₂ a := fun a ↦ by
    refine AffineEquiv.ext fun x ↦ ?_
    have hm := hmul_eq x a; simp only [altMul_def, altAdd_def] at hm; exact add_left_cancel hm
  ext τ; refine ⟨?_, ?_⟩
  · intro hτ; rw [← (altTrans_eq_iff hT₁).mpr ⟨hτ, rfl⟩, htrans_eq]; exact altTrans_mem hT₂ _
  · intro hτ; rw [← (altTrans_eq_iff hT₂).mpr ⟨hτ, rfl⟩, ← htrans_eq]; exact altTrans_mem hT₁ _

private noncomputable def altSubgroupOfSubspacePoint
    (W : Submodule (ZMod 2) BitVec4) (hdimW : Module.finrank (ZMod 2) W = 2)
    (b : BitVec4) (hbW : b ∈ W) (hb0 : b ≠ 0) :
    { T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4) //
        ∃ hT : IsRegularElemAbelianTwoSubgroup T,
          T ≠ xorTranslationSubgroup BitVec4 ∧
          weakKeySubspace hT = W ∧
          errorSet hT = ({0, b} : Set BitVec4) } := by
  have hdim4 : Module.finrank (ZMod 2) BitVec4 = 4 := by rw [Module.finrank_pi, Fintype.card_fin]
  let ω := quotSympForm W hdimW
  rcases quotSympForm_props W hdimW with ⟨hω_add_left, hω_add_right, hω_smul_left, hω_self,
    hω_memW, hω_memW_right, hex_u, hω_ker⟩
  have hcancel : ∀ x z : BitVec4, x + z + (x + z + ω x z • b) = ω x z • b := fun x z ↦ by
    rw [← add_assoc, zmod2_add_self, zero_add]
  have hinv_fn : ∀ a x : BitVec4, (x + a + ω x a • b) + a + ω (x + a + ω x a • b) a • b = x := by
    intro a x
    have hω_eval : ω (x + a + ω x a • b) a = ω x a := by
      change quotSympForm W hdimW (x + a + ω x a • b) a = quotSympForm W hdimW x a
      rw [hω_add_left, hω_add_left, hω_self, add_zero, hω_memW _ (W.smul_mem _ hbW), add_zero]
    rw [hω_eval]
    calc (x + a + ω x a • b) + a + ω x a • b
          = x + (a + a) + (ω x a • b + ω x a • b) := by abel
      _ = x := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  let τ : BitVec4 → (BitVec4 ≃ᵃ[ZMod 2] BitVec4) := fun a ↦
    { toFun := fun x ↦ x + a + ω x a • b
      invFun := fun x ↦ x + a + ω x a • b
      left_inv := hinv_fn a
      right_inv := hinv_fn a
      linear :=
        { toFun := fun x ↦ x + ω x a • b
          invFun := fun x ↦ x + ω x a • b
          left_inv := fun x ↦ by
            dsimp only
            have hω_eval : ω (x + ω x a • b) a = ω x a := by
              change quotSympForm W hdimW (x + ω x a • b) a = quotSympForm W hdimW x a
              rw [hω_add_left, hω_memW _ (W.smul_mem _ hbW), add_zero]
            rw [hω_eval, add_assoc, zmod2_add_self, add_zero]
          right_inv := fun x ↦ by
            dsimp only
            have hω_eval : ω (x + ω x a • b) a = ω x a := by
              change quotSympForm W hdimW (x + ω x a • b) a = quotSympForm W hdimW x a
              rw [hω_add_left, hω_memW _ (W.smul_mem _ hbW), add_zero]
            rw [hω_eval, add_assoc, zmod2_add_self, add_zero]
          map_add' := fun x y ↦ by
            change (x + y) + quotSympForm W hdimW (x + y) a • b =
              (x + ω x a • b) + (y + ω y a • b)
            rw [hω_add_left, add_smul]; abel
          map_smul' := fun c x ↦ by
            change (c • x) + quotSympForm W hdimW (c • x) a • b = c • (x + ω x a • b)
            rw [hω_smul_left, mul_smul]; simp only [smul_add]; rfl }
      map_vadd' := fun p v ↦ by
        change (v + p) + a + quotSympForm W hdimW (v + p) a • b =
          (v + ω v a • b) + (p + a + ω p a • b)
        rw [hω_add_left, add_smul]; abel }
  have hτ_mul : ∀ a c : BitVec4, τ a * τ c = τ (a + c + ω c a • b) := by
    intro a c; refine AffineEquiv.ext fun x ↦ funext fun i ↦ ?_
    simp only [τ, AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_mk, Equiv.coe_fn_mk]
    have h1 : ω (x + c + ω x c • b) a = ω x a + ω c a := by
      change quotSympForm W hdimW (x + c + ω x c • b) a = ω x a + ω c a
      rw [hω_add_left, hω_add_left, hω_memW _ (W.smul_mem _ hbW), add_zero]
    have h2 : ω x (a + c + ω c a • b) = ω x a + ω x c := by
      change quotSympForm W hdimW x (a + c + ω c a • b) = ω x a + ω x c
      rw [hω_add_right, hω_add_right, hω_memW_right _ _ (W.smul_mem _ hbW), add_zero]
    rw [h1, h2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hτ_zero : τ 0 = 1 := by
    ext x
    change (x + 0 + quotSympForm W hdimW x 0 • b) _ = x _
    rw [hω_memW_right x 0 W.zero_mem, zero_smul, add_zero, add_zero]
  have hτ_self : ∀ a : BitVec4, τ a * τ a = 1 := fun a ↦ by
    have haa : ω a a = 0 := hω_self a
    rw [hτ_mul, haa, zero_smul, add_zero, zmod2_add_self, hτ_zero]
  let T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4) :=
    { carrier := Set.range τ
      one_mem' := ⟨0, hτ_zero⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨c, rfl⟩; exact ⟨_, (hτ_mul a c).symm⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a, mul_eq_one_iff_eq_inv.mp (hτ_self a)⟩ }
  have hT_reg : IsRegularElemAbelianTwoSubgroup T := by
    refine ⟨?_, fun a ↦ ⟨τ a, ⟨⟨a, rfl⟩, ?_⟩, ?_⟩⟩
    · rintro _ ⟨a, rfl⟩; exact hτ_self a
    · change 0 + a + quotSympForm W hdimW 0 a • b = a
      rw [hω_memW 0 W.zero_mem a, zero_smul, add_zero, zero_add]
    · rintro _ ⟨⟨c, rfl⟩, hc0⟩
      change 0 + c + quotSympForm W hdimW 0 c • b = a at hc0
      rw [hω_memW 0 W.zero_mem c, zero_smul, add_zero, zero_add] at hc0; rw [hc0]
  have htrans_eq : ∀ a : BitVec4, altTrans hT_reg a = τ a := fun a ↦
    (altTrans_eq_iff hT_reg).mpr ⟨⟨a, rfl⟩, by
      change 0 + a + quotSympForm W hdimW 0 a • b = a
      rw [hω_memW 0 W.zero_mem a, zero_smul, add_zero, zero_add]⟩
  have hW_eq : weakKeySubspace hT_reg = W := by
    ext a; rw [mem_weakKeySubspace_iff]
    refine ⟨fun ha ↦ hω_ker a fun x ↦ ?_, fun ha x ↦ ?_⟩
    · have h0 := ha x; rw [altAdd_def, htrans_eq] at h0
      simp only [τ, AffineEquiv.coe_mk, Equiv.coe_fn_mk] at h0
      have hsmul0 : ω x a • b = 0 := by
        calc ω x a • b = (x + a) + (x + a + ω x a • b) := by
              rw [← add_assoc, zmod2_add_self, zero_add]
          _ = 0 := by rw [h0, zmod2_add_self]
      rcases zmod2_eq_zero_or_one (ω x a) with h1 | h1
      · exact h1
      · rw [h1, one_smul] at hsmul0; exact absurd hsmul0 hb0
    · rw [altAdd_def, htrans_eq]
      change x + a + quotSympForm W hdimW x a • b = x + a
      rw [hω_memW_right x a ha, zero_smul, add_zero]
  have hne : T ≠ xorTranslationSubgroup BitVec4 := fun heq ↦ by
    have htop : weakKeySubspace hT_reg = ⊤ := by
      rw [Submodule.eq_top_iff']; intro k; rw [mem_weakKeySubspace_iff]; intro x; rw [altAdd_def]
      have hmem : xorTrans k ∈ T := by rw [heq]; exact xorTrans_mem_xorTranslationSubgroup k
      rw [(altTrans_eq_iff hT_reg).mpr ⟨hmem, by simp⟩, xorTrans_apply]
    have hdim4' : Module.finrank (ZMod 2) (weakKeySubspace hT_reg) = 4 := by
      rw [htop, finrank_top, hdim4]
    rw [hW_eq, hdimW] at hdim4'; omega
  have herr_eq : errorSet hT_reg = ({0, b} : Set BitVec4) := by
    obtain ⟨u₀, u₁, hω01, _⟩ := hex_u
    ext y; simp only [mem_errorSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, z, rfl⟩; rw [altMul_def, altAdd_def, htrans_eq]
      simp only [τ, AffineEquiv.coe_mk, Equiv.coe_fn_mk, hcancel]
      rcases zmod2_eq_zero_or_one (ω x z) with h | h
      · left; rw [h, zero_smul]
      · right; rw [h, one_smul]
    · rintro (rfl | hy)
      · exact ⟨0, 0, altMul_zero hT_reg 0⟩
      · rw [hy]; refine ⟨u₀, u₁, ?_⟩; rw [altMul_def, altAdd_def, htrans_eq]
        change (u₀ + u₁) + (u₀ + u₁ + quotSympForm W hdimW u₀ u₁ • b) = b
        rw [hcancel]
        change quotSympForm W hdimW u₀ u₁ • b = b
        rw [show quotSympForm W hdimW u₀ u₁ = 1 from hω01, one_smul]
  exact ⟨T, hT_reg, hne, hW_eq, herr_eq⟩

private lemma linearIndependent_pair_zmod2_iff {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (x y : M) : LinearIndependent (ZMod 2) ![x, y] ↔ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hli ↦ ⟨fun hx0 ↦ ?_, fun hy0 ↦ ?_, fun hxy ↦ ?_⟩, ?_⟩
  · exact absurd (hli ![1, 0] (by simp [Fin.sum_univ_two, hx0]) 0) (by decide)
  · exact absurd (hli ![0, 1] (by simp [Fin.sum_univ_two, hy0]) 1) (by decide)
  · exact absurd (hli ![1, 1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
      rw [hxy]; exact zmod2_add_self y) 0) (by decide)
  · rintro ⟨hx0, hy0, hxy⟩ g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    rcases zmod2_eq_zero_or_one (g 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (g 1) with h1 | h1
    · intro i; fin_cases i <;> assumption
    · rw [h0, h1, zero_smul, one_smul, zero_add] at hg; exact absurd hg hy0
    · rw [h0, h1, one_smul, zero_smul, add_zero] at hg; exact absurd hg hx0
    · rw [h0, h1, one_smul, one_smul] at hg; exfalso; apply hxy
      calc x = (x + y) + y := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = y := by rw [hg, zero_add]

private lemma card_pair_distinct_nonzero {M : Type*} [Fintype M] [DecidableEq M] [Zero M]
    (hcard : Fintype.card M = 4) :
    (Finset.univ.filter fun r : M × M ↦ r.1 ≠ 0 ∧ r.2 ≠ 0 ∧ r.1 ≠ r.2).card = 6 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ x : M,
      (∑ y : M, if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then 1 else 0) = if x = 0 then 0 else 2 := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      have heq : (∑ y : M, if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then 1 else 0) =
          ((Finset.univ : Finset M) \ {0, x}).card := by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y
        simp only [hx, not_false_eq_true, true_and, ne_eq, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]; grind
      rw [heq, Finset.card_sdiff]
      have hinter : ({0, x} : Finset M) ∩ Finset.univ = {0, x} := Finset.inter_univ _
      rw [hinter, Finset.card_univ, hcard, Finset.card_pair (Ne.symm hx)]
  simp_rw [hrow, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard,
    smul_eq_mul]

private lemma card_subspace_finrank_two_bitVec4 :
    Nat.card { W : Submodule (ZMod 2) BitVec4 // Module.finrank (ZMod 2) W = 2 } = 35 := by
  classical
  let LinS := Finset.univ.filter fun p : BitVec4 × BitVec4 ↦ LinearIndependent (ZMod 2) ![p.1, p.2]
  let SubS := Finset.univ.filter fun W : Submodule (ZMod 2) BitVec4 ↦ Module.finrank (ZMod 2) W = 2
  let f : BitVec4 × BitVec4 → Submodule (ZMod 2) BitVec4 := fun p ↦
    Submodule.span (ZMod 2) (Set.range ![p.1, p.2])
  have hcard_bv4 : (Finset.univ : Finset BitVec4).card = 16 := by decide
  have hlin : LinS.card = 210 := by
    have hlin_eq : LinS = Finset.univ.filter fun r : BitVec4 × BitVec4 ↦
        r.1 ≠ 0 ∧ r.2 ≠ 0 ∧ r.1 ≠ r.2 := by
      ext p; simp only [LinS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact linearIndependent_pair_zmod2_iff p.1 p.2
    rw [hlin_eq, Finset.card_filter, Fintype.sum_prod_type]
    have hrow : ∀ x : BitVec4,
        (∑ y : BitVec4, if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then 1 else 0) = if x = 0 then 0 else 14 := by
      intro x; by_cases hx : x = 0
      · simp [hx]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
        have heq : (∑ y : BitVec4, if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then 1 else 0) =
            ((Finset.univ : Finset BitVec4) \ {0, x}).card := by
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y
          simp only [hx, not_false_eq_true, true_and, ne_eq, Finset.mem_filter, Finset.mem_univ,
            Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]; grind
        have hinter : ({0, x} : Finset BitVec4) ∩ Finset.univ = {0, x} := Finset.inter_univ _
        rw [heq, Finset.card_sdiff, hinter, hcard_bv4, Finset.card_pair (Ne.symm hx)]
    simp_rw [hrow, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), hcard_bv4, smul_eq_mul]
  have hfiber : ∀ W ∈ SubS, (LinS.filter fun p ↦ f p = W).card = 6 := by
    intro W hW
    have hdimW : Module.finrank (ZMod 2) W = 2 := (Finset.mem_filter.mp hW).2
    have hcardW : Fintype.card W = 4 := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), hdimW, ZMod.card]; norm_num
    rw [← card_pair_distinct_nonzero hcardW]
    refine Finset.card_bij
      (fun p (hp : p ∈ LinS.filter fun p ↦ f p = W) ↦
        have hpW : f p = W := (Finset.mem_filter.mp hp).2
        (⟨p.1, hpW ▸ Submodule.subset_span ⟨0, rfl⟩⟩,
         ⟨p.2, hpW ▸ Submodule.subset_span ⟨1, rfl⟩⟩))
      (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.ext (congrArg Subtype.val (Prod.mk.inj h).1)
        (congrArg Subtype.val (Prod.mk.inj h).2)) (fun q hq ↦ ?_)
    · obtain ⟨h1, h2, h12⟩ := (linearIndependent_pair_zmod2_iff p.1 p.2).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Subtype.mk.injEq,
        Submodule.mk_eq_zero]
      exact ⟨h1, h2, h12⟩
    · obtain ⟨h1, h2, h12⟩ := (Finset.mem_filter.mp hq).2
      have hliV : LinearIndependent (ZMod 2) ![q.1.1, q.2.1] :=
        (linearIndependent_pair_zmod2_iff q.1.1 q.2.1).mpr
          ⟨fun h ↦ h1 (Subtype.ext h), fun h ↦ h2 (Subtype.ext h), fun h ↦ h12 (Subtype.ext h)⟩
      have hfW : f (q.1.1, q.2.1) = W := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
          · exact q.1.2
          · exact q.2.2
        · rw [finrank_span_eq_card hliV, Fintype.card_fin, hdimW]
      exact ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hliV⟩,
        hfW⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
  have hmaps : ∀ p ∈ LinS, f p ∈ SubS := fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [finrank_span_eq_card (Finset.mem_filter.mp hp).2, Fintype.card_fin]⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hlin, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hsum
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; change SubS.card = 35; omega

/-- Proposition `prop:dim4alt` (counting part): there are exactly `105` non-classical regular
elementary abelian $2$-subgroups in $\mathrm{AGL}(\mathbb{F}_2^4, +)$. -/
theorem card_nonclassical_regularElemAbelianTwoSubgroup_bitVec4 :
    Nat.card { T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4) //
      IsRegularElemAbelianTwoSubgroup T ∧ T ≠ xorTranslationSubgroup BitVec4 } = 105 := by
  classical
  let Sub2 := { W : Submodule (ZMod 2) BitVec4 // Module.finrank (ZMod 2) W = 2 }
  let Pair := { p : Sub2 × BitVec4 // p.2 ∈ p.1.1 ∧ p.2 ≠ 0 }
  let NonClass := { T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4) //
    IsRegularElemAbelianTwoSubgroup T ∧ T ≠ xorTranslationSubgroup BitVec4 }
  have hbij : NonClass ≃ Pair :=
    { toFun := fun T ↦
        let hW := (prop_dim4alt_structure T.2.1 T.2.2).2
        let hb := Classical.choose (exists_unique_error_generator_of_finrank_eq_two T.2.1 hW)
        let hbs := Classical.choose_spec (exists_unique_error_generator_of_finrank_eq_two T.2.1 hW)
        ⟨⟨⟨weakKeySubspace T.2.1, hW⟩, hb⟩, hbs.1.1, hbs.1.2.1⟩
      invFun := fun p ↦
        let res := altSubgroupOfSubspacePoint p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2
        ⟨res.1, res.2.choose, res.2.choose_spec.1⟩
      right_inv := fun p ↦ by
        dsimp only
        let res := altSubgroupOfSubspacePoint p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2
        have hspec := res.2.choose_spec; have hW' := hspec.2.1
        have huniq := (Classical.choose_spec
          (exists_unique_error_generator_of_finrank_eq_two res.2.choose
            (prop_dim4alt_structure res.2.choose hspec.1).2)).2
        ext1; exact Prod.ext (Subtype.ext hW')
          (huniq p.1.2 ⟨hW'.symm ▸ p.2.1, p.2.2, hspec.2.2⟩).symm
      left_inv := fun T ↦ by
        dsimp only
        let hW := (prop_dim4alt_structure T.2.1 T.2.2).2
        let b := Classical.choose (exists_unique_error_generator_of_finrank_eq_two T.2.1 hW)
        have hbs := Classical.choose_spec (exists_unique_error_generator_of_finrank_eq_two T.2.1 hW)
        let res := altSubgroupOfSubspacePoint (weakKeySubspace T.2.1) hW b hbs.1.1 hbs.1.2.1
        have hspec := res.2.choose_spec; ext1
        exact eq_of_weakKeySubspace_eq_of_errorSet_eq res.2.choose T.2.1 hspec.2.1
          (by rw [hspec.2.1, hW]) b hbs.1.2.1 hspec.2.2 hbs.1.2.2 }
  have hpair_sigma : Pair ≃ Σ W : Sub2, { b : BitVec4 // b ∈ W.1 ∧ b ≠ 0 } :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2.1, p.2.2⟩⟩,
      invFun := fun s ↦ ⟨⟨s.1, s.2.1⟩, s.2.2.1, s.2.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfiber3 : ∀ W : Sub2, Nat.card { b : BitVec4 // b ∈ W.1 ∧ b ≠ 0 } = 3 := fun W ↦ by
    have hcardW : Fintype.card W.1 = 4 := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), W.2, ZMod.card]; norm_num
    have heq : { b : BitVec4 // b ∈ W.1 ∧ b ≠ 0 } ≃ { v : W.1 // v ≠ 0 } :=
      { toFun := fun b ↦ ⟨⟨b.1, b.2.1⟩, fun hv ↦ b.2.2 (congrArg Subtype.val hv)⟩,
        invFun := fun v ↦ ⟨v.1.1, v.1.2, fun hb0 ↦ v.2 (Subtype.ext hb0)⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcard_ne : Fintype.card { v : W.1 // v ≠ 0 } = 3 := by
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hcardW]
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, hcard_ne]
  rw [Nat.card_congr hbij, Nat.card_congr hpair_sigma, Nat.card_sigma]
  have hsub2 : Nat.card Sub2 = 35 := card_subspace_finrank_two_bitVec4
  simp_rw [hfiber3, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, hsub2]

/-- Total count (Erratum 2 context): there are `106` regular elementary abelian $2$-subgroups in
$\mathrm{AGL}(\mathbb{F}_2^4, +)$, consisting of the `105` non-classical subgroups plus `T_+`. -/
theorem card_regularElemAbelianTwoSubgroup_bitVec4 :
    Nat.card { T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4) //
      IsRegularElemAbelianTwoSubgroup T } = 106 := by
  classical
  let All := { T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4) // IsRegularElemAbelianTwoSubgroup T }
  let NonClass := { T : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4) //
    IsRegularElemAbelianTwoSubgroup T ∧ T ≠ xorTranslationSubgroup BitVec4 }
  have : Finite (BitVec4 ≃ᵃ[ZMod 2] BitVec4) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite (Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4)) :=
    Finite.of_injective (SetLike.coe : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4) →
      Set (BitVec4 ≃ᵃ[ZMod 2] BitVec4)) SetLike.coe_injective
  have : Finite NonClass := Subtype.finite
  have hsum : All ≃ NonClass ⊕ Unit :=
    { toFun := fun T ↦
        if h : T.1 = xorTranslationSubgroup BitVec4 then Sum.inr () else Sum.inl ⟨T.1, T.2, h⟩
      invFun := fun
        | Sum.inl T => ⟨T.1, T.2.1⟩
        | Sum.inr () => ⟨xorTranslationSubgroup BitVec4,
            isRegularElemAbelianTwoSubgroup_xorTranslationSubgroup⟩
      left_inv := fun T ↦ by
        dsimp only; split_ifs with h
        · ext1; exact h.symm
        · rfl
      right_inv := fun
        | Sum.inl T => by
          dsimp only; split_ifs with h
          · exact absurd h T.2.2
          · rfl
        | Sum.inr () => by
          dsimp only; split_ifs with h
          · rfl
          · exact absurd rfl h }
  rw [Nat.card_congr hsum, Nat.card_sum, card_nonclassical_regularElemAbelianTwoSubgroup_bitVec4,
    Nat.card_unique]

end Dim4Classification

end Papers.arxiv_2403_20059
