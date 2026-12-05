module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Nola, Giacomo Lenzi, Brunella
   Gerla, "Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic
   perspective", arXiv:2409.08682 (v1), https://arxiv.org/abs/2409.08682. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08682.LBisemiring

/-!
# Characterization of $\theta(A)$ via Boolean–Radical Gluing

Formalizes Lemma 3.2 and Lemma 3.3 (`lemma:nablageom`) of Section 3.2 (`arXiv:2409.08682v1`,
`main.tex:345-364`) under standard Lean axioms:

- **Lemma 3.2**: sharp Boolean–radical gluing `boolean_radical_gluing_sharp`.
- **Lemma 3.3 (`lemma:nablageom`)**: `LBisemiring.Inf`, `LBisemiring.Bool`, forward theorems on
  `ThetaSub A`, and sharp repaired converses
  (`exists_isPerfect_lbisemiringEquiv_theta_of_bool_eq_bot_top`,
  `exists_isInVC_lbisemiringEquiv_theta_of_decomposable`, `isThetaGlued_booleanRadicalGlue`).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2409_08682

open CategoryTheory MVAlgebra

/-! ### Lemma 3.2: Sharp Boolean–Radical Gluing in $V(C)$ -/

section Lemma32

/-- In any MV-algebra `A ∈ V(C)`, the Łukasiewicz product of two radical elements vanishes. -/
theorem mvMul_eq_zero_of_mem_radical {A : Type*} [MVAlgebra A] (hA : IsInVC A) {x y : A}
    (hx : x ∈ radical A) (hy : y ∈ radical A) : mvMul x y = mvZero := by
  have hsq := hA.mem_radical_iff_mvMul_self_eq_zero.mp ((radical A).mvSup_mem_iff.mpr ⟨hx, hy⟩)
  exact mvLe_zero_iff.mp (hsq ▸ mvMul_mono (mvLe_mvSup_left x y) (mvLe_mvSup_right x y))

/-- Sharp Lemma 3.2: for any nontrivial Boolean algebra `B` and perfect MV-algebra `P`, there
exists `A ∈ V(C)` with `BooleanSkeleton A ≃o B` and `radical A ≃ radical P`. -/
theorem boolean_radical_gluing_sharp {B : Type u} {P : Type v}
    [BooleanAlgebra B] [Nontrivial B] [MVAlgebra P] (hP : IsPerfect P) :
    ∃ (A : Type (max u v)) (_ : MVAlgebra A), IsInVC A ∧
      Nonempty (BooleanSkeleton A ≃o B) ∧
      Nonempty (@MVEquiv (BooleanSkeleton A) B
        (ofBooleanAlgebra (BooleanSkeleton A)) (ofBooleanAlgebra B)) ∧
      ∃ e : radical A ≃ radical P,
        (∀ x y : radical A, mvLe x.1 y.1 ↔ mvLe (e x).1 (e y).1) ∧
        (e ⟨mvZero, (radical A).mvZero_mem⟩).1 = mvZero ∧
        (∀ x y : radical A,
          (e ⟨mvAdd x.1 y.1, (radical A).mvAdd_mem x.2 y.2⟩).1 = mvAdd (e x).1 (e y).1) ∧
        (∀ x y : radical A,
          (e ⟨mvMul x.1 y.1, (radical A).mem_of_mvLe (mvMul_le_left x.1 y.1) x.2⟩).1 =
            mvMul (e x).1 (e y).1) ∧
        (∀ x y : radical A,
          (e ⟨mvInf x.1 y.1, (radical A).mvInf_mem_left x.2 y.1⟩).1 = mvInf (e x).1 (e y).1) ∧
        (∀ x y : radical A,
          (e ⟨mvSup x.1 y.1, (radical A).mvSup_mem_iff.mpr ⟨x.2, y.2⟩⟩).1 =
            mvSup (e x).1 (e y).1) := by
  let _ : MVAlgebra B := ofBooleanAlgebra B
  obtain ⟨A, instA, hVC, ⟨eBMV⟩, _, e, hle, h0, hadd, hinf, hsup, _, _⟩ :=
    MVAlgebra.boolean_radical_gluing (B := B) hP
  let _ : MVAlgebra A := instA
  let _ : MVAlgebra (BooleanSkeleton A) := ofBooleanAlgebra (BooleanSkeleton A)
  have he_val : ∀ z : radical A, (e (e.symm z)).1 = z.1 :=
    fun z ↦ congrArg Subtype.val (e.apply_symm_apply z)
  let eB : BooleanSkeleton A ≃o B :=
    { toEquiv := eBMV.symm.toEquiv,
      map_rel_iff' := fun {x y} ↦ by
        have hmv := eBMV.symm.map_mvLe_iff (x := x) (y := y)
        rwa [ofBooleanAlgebra_mvLe_iff, ofBooleanAlgebra_mvLe_iff] at hmv }
  have h0_symm : (e.symm ⟨mvZero, (radical A).mvZero_mem⟩).1 = mvZero := by
    have h := congrArg e.symm (Subtype.ext h0 :
      e ⟨mvZero, (radical P).mvZero_mem⟩ = ⟨mvZero, (radical A).mvZero_mem⟩)
    rw [e.symm_apply_apply] at h; exact congrArg Subtype.val h.symm
  have pres : ∀ (opA : A → A → A) (opP : P → P → P)
      (hA_cl : ∀ x y : radical A, opA x.1 y.1 ∈ radical A)
      (hP_cl : ∀ p q : radical P, opP p.1 q.1 ∈ radical P),
      (∀ p q : radical P, (e ⟨opP p.1 q.1, hP_cl p q⟩).1 = opA (e p).1 (e q).1) →
      ∀ x y : radical A, (e.symm ⟨opA x.1 y.1, hA_cl x y⟩).1 =
        opP (e.symm x).1 (e.symm y).1 := fun opA opP hA_cl hP_cl hop x y ↦ by
    have h1 : (⟨opA (e (e.symm x)).1 (e (e.symm y)).1, hA_cl _ _⟩ : radical A) =
        ⟨opA x.1 y.1, hA_cl x y⟩ := Subtype.ext (congrArg₂ opA (he_val x) (he_val y))
    have h2 := congrArg e.symm ((Subtype.ext (hop (e.symm x) (e.symm y))).trans h1)
    rw [e.symm_apply_apply] at h2; exact congrArg Subtype.val h2.symm
  refine ⟨A, instA, hVC, ⟨eB⟩, ⟨eBMV.symm⟩, e.symm, ?_, h0_symm,
    pres mvAdd mvAdd _ _ hadd, fun x y ↦ ?_, pres mvInf mvInf _ _ hinf,
    pres mvSup mvSup _ _ hsup⟩
  · intro x y; have h := hle (e.symm x) (e.symm y); rw [he_val x, he_val y] at h; exact h
  · rw [show (⟨mvMul x.1 y.1, (radical A).mem_of_mvLe (mvMul_le_left x.1 y.1) x.2⟩ : radical A) =
        ⟨mvZero, (radical A).mvZero_mem⟩ from
        Subtype.ext (mvMul_eq_zero_of_mem_radical hVC x.2 y.2),
      mvMul_eq_zero_of_mem_radical hP.isInVC (e.symm x).2 (e.symm y).2]
    exact h0_symm

end Lemma32

/-! ### Lemma 3.3 (`lemma:nablageom`): Infinitesimal and Boolean Subsets, Forward & Converses -/

section Lemma33

namespace LBisemiring

/-- The infinitesimal subset `Inf S = {x : S | x ⊙ x = ⊥}` of an $\ell$-bisemiring `S`. -/
def Inf (S : Type*) [LBisemiring S] : Set S := {x : S | odot x x = ⊥}
theorem Inf_def (S : Type*) [LBisemiring S] : Inf S = {x : S | odot x x = ⊥} := rfl
@[simp, grind =] theorem mem_Inf_iff {S : Type*} [LBisemiring S] {x : S} :
    x ∈ Inf S ↔ odot x x = ⊥ := Iff.rfl

/-- The Boolean subset `Bool S = {x : S | x ⊙ x = x}` of an $\ell$-bisemiring `S`. -/
def Bool (S : Type*) [LBisemiring S] : Set S := {x : S | odot x x = x}
theorem Bool_def (S : Type*) [LBisemiring S] : Bool S = {x : S | odot x x = x} := rfl
@[simp, grind =] theorem mem_Bool_iff {S : Type*} [LBisemiring S] {x : S} :
    x ∈ Bool S ↔ odot x x = x := Iff.rfl

section GeneralSubsets
variable {S : Type*} [LBisemiring S]

theorem bot_mem_Inf : (⊥ : S) ∈ Inf S := bot_odot ⊥
theorem Inf_mem_of_le {x y : S} (hx : x ∈ Inf S) (hy : y ≤ x) : y ∈ Inf S :=
  le_bot_iff.mp ((odot_mono hy hy).trans (mem_Inf_iff.mp hx).le)
theorem inf_mem_Inf {x y : S} (hx : x ∈ Inf S) (_ : y ∈ Inf S) : x ⊓ y ∈ Inf S :=
  Inf_mem_of_le hx inf_le_left
theorem odot_eq_bot_of_mem_Inf_of_oplus_mem_Inf {x y : S} (h : oplus x y ∈ Inf S) :
    odot x y = ⊥ :=
  le_bot_iff.mp ((odot_mono (le_oplus_left x y) (le_oplus_right x y)).trans (mem_Inf_iff.mp h).le)
theorem bot_mem_Bool : (⊥ : S) ∈ Bool S := bot_odot ⊥
theorem top_mem_Bool : (⊤ : S) ∈ Bool S := top_odot ⊤
theorem odot_mem_Bool {x y : S} (hx : x ∈ Bool S) (hy : y ∈ Bool S) : odot x y ∈ Bool S := by
  rw [mem_Bool_iff] at hx hy ⊢
  calc odot (odot x y) (odot x y)
      = odot (odot x x) (odot y y) := by
          rw [odot_assoc, ← odot_assoc y x y, odot_comm y x, odot_assoc, ← odot_assoc]
    _ = odot x y := by rw [hx, hy]
theorem top_notMem_Inf [Nontrivial S] : (⊤ : S) ∉ Inf S := fun h ↦ by
  rw [mem_Inf_iff, top_odot] at h; exact bot_ne_top h.symm

end GeneralSubsets

end LBisemiring

section ForwardThetaStructure
variable {A : Type*} [MVAlgebra A] (hA : IsInVC A)

/-- In `ThetaSub A` (`A ∈ V(C)`), `x ∈ LBisemiring.Inf` iff `x.val ∈ radical A`. -/
theorem mem_Inf_thetaSub_iff {x : ThetaSub A} :
    x ∈ @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hA) ↔ x.val ∈ radical A := by
  rw [@LBisemiring.mem_Inf_iff (ThetaSub A) (thetaLBisemiring hA), ThetaSub.ext_iff]
  exact hA.mem_radical_iff_mvMul_self_eq_zero.symm

/-- In `ThetaSub A` (`A ∈ V(C)`), `x ∈ LBisemiring.Bool` iff `IsBoolean x.val`. -/
theorem mem_Bool_thetaSub_iff {x : ThetaSub A} :
    x ∈ @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA) ↔ IsBoolean x.val := by
  rw [@LBisemiring.mem_Bool_iff (ThetaSub A) (thetaLBisemiring hA), ThetaSub.ext_iff]
  exact ((isBoolean_tfae x.val).out 1 2).symm

/-- `LBisemiring.Inf (ThetaSub A)` is closed under `oplus`. -/
theorem theta_inf_oplus_mem {x y : ThetaSub A}
    (hx : x ∈ @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hA))
    (hy : y ∈ @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hA)) :
    @LBisemiring.oplus (ThetaSub A) (thetaLBisemiring hA) x y ∈
      @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hA) := by
  rw [mem_Inf_thetaSub_iff] at hx hy ⊢; exact (radical A).mvAdd_mem hx hy

/-- Canonical equivalence between `LBisemiring.Inf (ThetaSub A)` and `radical A`. -/
def thetaInfEquivRadical : @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hA) ≃ radical A :=
  { toFun := fun x ↦ ⟨x.1.val, (mem_Inf_thetaSub_iff hA).mp x.2⟩,
    invFun := fun y ↦ ⟨⟨y.1, mem_theta_of_mem_radical y.2⟩, (mem_Inf_thetaSub_iff hA).mpr y.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

theorem thetaInfEquivRadical_le_iff (x y : @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hA)) :
    @LE.le (ThetaSub A) (thetaLBisemiring hA).toLE x.1 y.1 ↔
      mvLe (thetaInfEquivRadical hA x).1 (thetaInfEquivRadical hA y).1 := Iff.rfl
theorem thetaInfEquivRadical_bot :
    (thetaInfEquivRadical hA ⟨@Bot.bot (ThetaSub A) (thetaLBisemiring hA).toBot,
      @LBisemiring.bot_mem_Inf (ThetaSub A) (thetaLBisemiring hA)⟩).1 = mvZero := rfl
theorem thetaInfEquivRadical_oplus (x y : @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hA)) :
    (thetaInfEquivRadical hA ⟨@LBisemiring.oplus (ThetaSub A) (thetaLBisemiring hA) x.1 y.1,
      theta_inf_oplus_mem hA x.2 y.2⟩).1 =
      mvAdd (thetaInfEquivRadical hA x).1 (thetaInfEquivRadical hA y).1 := rfl
theorem thetaInfEquivRadical_odot (x y : @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hA)) :
    (thetaInfEquivRadical hA ⟨@LBisemiring.odot (ThetaSub A) (thetaLBisemiring hA) x.1 y.1,
      @LBisemiring.Inf_mem_of_le (ThetaSub A) (thetaLBisemiring hA) _ _ x.2
        (@LBisemiring.odot_le_left (ThetaSub A) (thetaLBisemiring hA) x.1 y.1)⟩).1 =
      mvMul (thetaInfEquivRadical hA x).1 (thetaInfEquivRadical hA y).1 := rfl
theorem thetaInfEquivRadical_inf (x y : @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hA)) :
    (thetaInfEquivRadical hA ⟨@Min.min (ThetaSub A) (thetaLBisemiring hA).toMin x.1 y.1,
      @LBisemiring.inf_mem_Inf (ThetaSub A) (thetaLBisemiring hA) x.1 y.1 x.2 y.2⟩).1 =
      mvInf (thetaInfEquivRadical hA x).1 (thetaInfEquivRadical hA y).1 := rfl
theorem thetaInfEquivRadical_sup (x y : @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hA)) :
    (thetaInfEquivRadical hA ⟨@Max.max (ThetaSub A) (thetaLBisemiring hA).toMax x.1 y.1,
      @LBisemiring.Inf_mem_of_le (ThetaSub A) (thetaLBisemiring hA) _ _
        (theta_inf_oplus_mem hA x.2 y.2)
        (@sup_le (ThetaSub A) (thetaLBisemiring hA).toSemilatticeSup _ _ _
          (@LBisemiring.le_oplus_left (ThetaSub A) (thetaLBisemiring hA) x.1 y.1)
          (@LBisemiring.le_oplus_right (ThetaSub A) (thetaLBisemiring hA) x.1 y.1))⟩).1 =
      mvSup (thetaInfEquivRadical hA x).1 (thetaInfEquivRadical hA y).1 := rfl

/-- `LBisemiring.Bool (ThetaSub A)` is closed under `oplus`. -/
theorem theta_bool_oplus_mem {x y : ThetaSub A}
    (hx : x ∈ @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA))
    (hy : y ∈ @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA)) :
    @LBisemiring.oplus (ThetaSub A) (thetaLBisemiring hA) x y ∈
      @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA) := by
  rw [mem_Bool_thetaSub_iff] at hx hy ⊢; exact hx.mvAdd hy

/-- On `LBisemiring.Bool (ThetaSub A)`, `⊔` coincides with `oplus`. -/
theorem theta_bool_sup_eq_oplus {x y : ThetaSub A}
    (hx : x ∈ @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA))
    (_ : y ∈ @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA)) :
    @Max.max (ThetaSub A) (thetaLBisemiring hA).toMax x y =
      @LBisemiring.oplus (ThetaSub A) (thetaLBisemiring hA) x y := by
  rw [mem_Bool_thetaSub_iff] at hx; exact ThetaSub.ext (hx.mvAdd_eq_mvSup y.val).symm

/-- On `LBisemiring.Bool (ThetaSub A)`, `⊓` coincides with `odot`. -/
theorem theta_bool_inf_eq_odot {x y : ThetaSub A}
    (hx : x ∈ @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA))
    (_ : y ∈ @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA)) :
    @Min.min (ThetaSub A) (thetaLBisemiring hA).toMin x y =
      @LBisemiring.odot (ThetaSub A) (thetaLBisemiring hA) x y := by
  rw [mem_Bool_thetaSub_iff] at hx; exact ThetaSub.ext (hx.mvMul_eq_mvInf y.val).symm

/-- Canonical `BooleanAlgebra` on `LBisemiring.Bool (ThetaSub A)` with `⊔ = oplus`, `⊓ = odot`. -/
@[instance_reducible] def thetaBoolBooleanAlgebra :
    BooleanAlgebra (@LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA)) :=
  let _ := thetaLBisemiring hA
  { le := fun x y ↦ x.1 ≤ y.1, le_refl := fun x ↦ le_refl x.1,
    le_trans := fun _ _ _ ↦ le_trans,
    le_antisymm := fun _ _ h1 h2 ↦ Subtype.ext (le_antisymm h1 h2),
    sup := fun x y ↦ ⟨LBisemiring.oplus x.1 y.1, theta_bool_oplus_mem hA x.2 y.2⟩,
    le_sup_left := fun x y ↦ by
      change x.1 ≤ LBisemiring.oplus x.1 y.1; rw [← theta_bool_sup_eq_oplus hA x.2 y.2]
      exact le_sup_left,
    le_sup_right := fun x y ↦ by
      change y.1 ≤ LBisemiring.oplus x.1 y.1; rw [← theta_bool_sup_eq_oplus hA x.2 y.2]
      exact le_sup_right,
    sup_le := fun x y z hxz hyz ↦ by
      change LBisemiring.oplus x.1 y.1 ≤ z.1; rw [← theta_bool_sup_eq_oplus hA x.2 y.2]
      exact sup_le hxz hyz,
    inf := fun x y ↦ ⟨LBisemiring.odot x.1 y.1, LBisemiring.odot_mem_Bool x.2 y.2⟩,
    inf_le_left := fun x y ↦ by
      change LBisemiring.odot x.1 y.1 ≤ x.1; rw [← theta_bool_inf_eq_odot hA x.2 y.2]
      exact inf_le_left,
    inf_le_right := fun x y ↦ by
      change LBisemiring.odot x.1 y.1 ≤ y.1; rw [← theta_bool_inf_eq_odot hA x.2 y.2]
      exact inf_le_right,
    le_inf := fun x y z hxy hxz ↦ by
      change x.1 ≤ LBisemiring.odot y.1 z.1; rw [← theta_bool_inf_eq_odot hA y.2 z.2]
      exact le_inf hxy hxz,
    le_sup_inf := fun x y z ↦ by
      change LBisemiring.odot (LBisemiring.oplus x.1 y.1) (LBisemiring.oplus x.1 z.1) ≤
        LBisemiring.oplus x.1 (LBisemiring.odot y.1 z.1)
      rw [← theta_bool_inf_eq_odot hA (theta_bool_oplus_mem hA x.2 y.2)
          (theta_bool_oplus_mem hA x.2 z.2),
        ← theta_bool_sup_eq_oplus hA x.2 y.2, ← theta_bool_sup_eq_oplus hA x.2 z.2,
        ← theta_bool_sup_eq_oplus hA x.2 (LBisemiring.odot_mem_Bool y.2 z.2),
        ← theta_bool_inf_eq_odot hA y.2 z.2]
      exact le_sup_inf,
    top := ⟨⊤, LBisemiring.top_mem_Bool⟩, le_top := fun x ↦ le_top (a := x.1),
    bot := ⟨⊥, LBisemiring.bot_mem_Bool⟩, bot_le := fun x ↦ bot_le (a := x.1),
    compl := fun x ↦
      ⟨⟨mvNeg x.1.val, IsBoolean.mem_theta ((mem_Bool_thetaSub_iff hA).mp x.2).mvNeg⟩,
        (mem_Bool_thetaSub_iff hA).mpr ((mem_Bool_thetaSub_iff hA).mp x.2).mvNeg⟩,
    sdiff := fun x y ↦
      ⟨LBisemiring.odot x.1
          ⟨mvNeg y.1.val, IsBoolean.mem_theta ((mem_Bool_thetaSub_iff hA).mp y.2).mvNeg⟩,
        LBisemiring.odot_mem_Bool x.2
          ((mem_Bool_thetaSub_iff hA).mpr ((mem_Bool_thetaSub_iff hA).mp y.2).mvNeg)⟩,
    himp := fun x y ↦
      ⟨LBisemiring.oplus
          ⟨mvNeg x.1.val, IsBoolean.mem_theta ((mem_Bool_thetaSub_iff hA).mp x.2).mvNeg⟩ y.1,
        theta_bool_oplus_mem hA
          ((mem_Bool_thetaSub_iff hA).mpr ((mem_Bool_thetaSub_iff hA).mp x.2).mvNeg) y.2⟩,
    inf_compl_le_bot := fun x ↦ by
      change mvLe (mvMul x.1.val (mvNeg x.1.val)) mvZero
      rw [mvMul_mvNeg_self]; exact mvLe_refl _,
    top_le_sup_compl := fun x ↦ by
      change mvLe mvOne (mvAdd x.1.val (mvNeg x.1.val))
      rw [mvAdd_mvNeg_self]; exact mvLe_refl _,
    sdiff_eq := fun _ _ ↦ rfl,
    himp_eq := fun x y ↦ Subtype.ext (ThetaSub.ext (mvAdd_comm (mvNeg x.1.val) y.1.val)) }

/-- Order isomorphism between `LBisemiring.Bool (ThetaSub A)` and `BooleanSkeleton A`. -/
def thetaBoolOrderIsoSkeleton :
    @OrderIso (@LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA)) (BooleanSkeleton A)
      (thetaBoolBooleanAlgebra hA).toLE inferInstance :=
  { toFun := fun x ↦ ⟨x.1.val, (mem_Bool_thetaSub_iff hA).mp x.2⟩,
    invFun := fun b ↦ ⟨⟨b.1, IsBoolean.mem_theta b.2⟩, (mem_Bool_thetaSub_iff hA).mpr b.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- When `A` is a perfect MV-algebra, `LBisemiring.Bool (ThetaSub A) = {⊥, ⊤}`. -/
theorem thetaBool_eq_bot_top_of_isPerfect (hperf : IsPerfect A) :
    @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hperf.isInVC) =
      {(@Bot.bot (ThetaSub A) (thetaLBisemiring hperf.isInVC).toBot),
       (@Top.top (ThetaSub A) (thetaLBisemiring hperf.isInVC).toTop)} := by
  ext x; rw [mem_Bool_thetaSub_iff, hperf.isBoolean_iff]; simp [ThetaSub.ext_iff]

/-- When `A` is a perfect MV-algebra, every `x : ThetaSub A` lies in `Inf` or equals `⊤`. -/
theorem thetaSub_mem_Inf_or_eq_top_of_isPerfect (hperf : IsPerfect A) (x : ThetaSub A) :
    x ∈ @LBisemiring.Inf (ThetaSub A) (thetaLBisemiring hperf.isInVC) ∨ x =
      @Top.top (ThetaSub A) (thetaLBisemiring hperf.isInVC).toTop := by
  rw [mem_Inf_thetaSub_iff]
  rcases hperf.mem_radical_or_coradical x.val with hrad | hcor
  · exact Or.inl hrad
  · exact Or.inr (ThetaSub.ext (mem_coradical_and_mem_theta_iff.mp ⟨hcor, x.mem⟩))

end ForwardThetaStructure

section SharpConverses

theorem eR_bot_eq_zero {S : Type u} [LBisemiring S] {P : Type v} [MVAlgebra P]
    (eR : LBisemiring.Inf S ≃ radical P)
    (heR_le : ∀ x y : LBisemiring.Inf S, x.1 ≤ y.1 ↔ mvLe (eR x).1 (eR y).1) :
    (eR ⟨⊥, LBisemiring.bot_mem_Inf⟩).1 = mvZero := by
  have hle := (heR_le ⟨⊥, LBisemiring.bot_mem_Inf⟩ (eR.symm ⟨mvZero, (radical P).mvZero_mem⟩)).mp
    (bot_le : (⊥ : S) ≤ _)
  rwa [congrArg Subtype.val (eR.apply_symm_apply _), mvLe_zero_iff] at hle

/-- Explicit $\ell$-bisemiring isomorphism `S ≃ ThetaSub P` for perfect `P`. -/
noncomputable def thetaEquivOfBoolEqBotTop {S : Type u} [LBisemiring S] [Nontrivial S]
    {P : Type v} [MVAlgebra P] (hP : IsPerfect P)
    (hbool : LBisemiring.Bool S = {(⊥ : S), ⊤})
    (hdich : ∀ x : S, x ∈ LBisemiring.Inf S ∨ x = ⊤)
    (hInf_oplus : ∀ {x y : S}, x ∈ LBisemiring.Inf S → y ∈ LBisemiring.Inf S →
      LBisemiring.oplus x y ∈ LBisemiring.Inf S)
    (eR : LBisemiring.Inf S ≃ radical P)
    (heR_le : ∀ x y : LBisemiring.Inf S, x.1 ≤ y.1 ↔ mvLe (eR x).1 (eR y).1)
    (heR_oplus : ∀ x y : LBisemiring.Inf S,
      (eR ⟨LBisemiring.oplus x.1 y.1, hInf_oplus x.2 y.2⟩).1 = mvAdd (eR x).1 (eR y).1) :
    @LBisemiringEquiv S (ThetaSub P) _ (thetaLBisemiring hP.isInVC) := by
  classical
  let _ := thetaLBisemiring hP.isInVC; let _ : Nontrivial P := hP.nontrivial
  have h1_not_rad : (mvOne : P) ∉ radical P :=
    mt mem_radical_iff_isInfinitesimal.mp not_isInfinitesimal_one
  have htop_not_Inf : (⊤ : S) ∉ LBisemiring.Inf S := fun hinf ↦
    bot_ne_top ((LBisemiring.mem_Inf_iff.mp hinf).symm.trans
      (LBisemiring.mem_Bool_iff.mp (hbool ▸ Set.mem_insert_of_mem _ rfl)))
  let fwd : S → ThetaSub P := fun x ↦ if hx : x ∈ LBisemiring.Inf S
    then ⟨(eR ⟨x, hx⟩).1, mem_theta_of_mem_radical (eR ⟨x, hx⟩).2⟩ else ⟨mvOne, mvOne_mem_theta⟩
  let bwd : ThetaSub P → S := fun y ↦
    if hy : y.val ∈ radical P then (eR.symm ⟨y.val, hy⟩).1 else ⊤
  have hfwd_mem : ∀ (x : S) (hx : x ∈ LBisemiring.Inf S),
      fwd x = ⟨(eR ⟨x, hx⟩).1, mem_theta_of_mem_radical (eR ⟨x, hx⟩).2⟩ := fun x hx ↦ by
    dsimp only [fwd]; split_ifs; rfl
  have hfwd_top : fwd (⊤ : S) = ⟨mvOne, mvOne_mem_theta⟩ := by dsimp only [fwd]; split_ifs; rfl
  have hbot : (eR ⟨⊥, LBisemiring.bot_mem_Inf⟩).1 = mvZero := eR_bot_eq_zero eR heR_le
  have hleft : ∀ x : S, bwd (fwd x) = x := fun x ↦ by
    rcases hdich x with hx | rfl
    · rw [hfwd_mem x hx]; dsimp only [bwd]
      split_ifs with h
      · exact congrArg Subtype.val (eR.symm_apply_apply ⟨x, hx⟩)
      · exact absurd (eR ⟨x, hx⟩).2 h
    · rw [hfwd_top]; dsimp only [bwd]; split_ifs; rfl
  have hright : ∀ y : ThetaSub P, fwd (bwd y) = y := fun y ↦ by
    rcases hP.mem_radical_or_coradical y.val with hy | hcor
    · have hbwd : bwd y = (eR.symm ⟨y.val, hy⟩).1 := by dsimp only [bwd]; split_ifs; rfl
      rw [hbwd, hfwd_mem _ (eR.symm ⟨y.val, hy⟩).2]
      exact ThetaSub.ext (congrArg Subtype.val (eR.apply_symm_apply ⟨y.val, hy⟩))
    · have hy1 : y.val = mvOne := mem_coradical_and_mem_theta_iff.mp ⟨hcor, y.mem⟩
      have hbwd : bwd y = ⊤ := by
        dsimp only [bwd]; split_ifs with h
        · exact absurd (hy1 ▸ h) h1_not_rad
        · rfl
      rw [hbwd, hfwd_top]; exact ThetaSub.ext hy1.symm
  have hle_iff : ∀ x y : S, x ≤ y ↔ fwd x ≤ fwd y := fun x y ↦ by
    rcases hdich x with hx | rfl <;> rcases hdich y with hy | rfl
    · rw [hfwd_mem x hx, hfwd_mem y hy]; exact heR_le ⟨x, hx⟩ ⟨y, hy⟩
    · rw [hfwd_mem x hx, hfwd_top]; exact iff_of_true le_top (mvLe_one _)
    · rw [hfwd_top, hfwd_mem y hy]
      exact iff_of_false (fun h ↦ htop_not_Inf (top_le_iff.mp h ▸ hy))
        fun h1 ↦ h1_not_rad ((one_mvLe_iff.mp h1) ▸ (eR ⟨y, hy⟩).2)
    · exact iff_of_true le_rfl le_rfl
  let eqv : S ≃o ThetaSub P :=
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
      map_rel_iff' := fun {x y} ↦ (hle_iff x y).symm }
  exact
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
      map_bot' := by
        rw [hfwd_mem _ LBisemiring.bot_mem_Inf]; exact ThetaSub.ext hbot,
      map_top' := hfwd_top, map_inf' := eqv.map_inf, map_sup' := eqv.map_sup,
      map_oplus' := fun x y ↦ by
        change fwd (LBisemiring.oplus x y) = LBisemiring.oplus (fwd x) (fwd y)
        rcases hdich x with hx | rfl
        · rcases hdich y with hy | rfl
          · rw [hfwd_mem x hx, hfwd_mem y hy, hfwd_mem _ (hInf_oplus hx hy)]
            exact ThetaSub.ext (heR_oplus ⟨x, hx⟩ ⟨y, hy⟩)
          · rw [LBisemiring.oplus_top, hfwd_top]; exact ThetaSub.ext (mvAdd_one _).symm
        · rw [LBisemiring.top_oplus, hfwd_top]; exact ThetaSub.ext (mvOne_mvAdd _).symm,
      map_odot' := fun x y ↦ by
        change fwd (LBisemiring.odot x y) = LBisemiring.odot (fwd x) (fwd y)
        rcases hdich x with hx | rfl
        · rcases hdich y with hy | rfl
          · rw [LBisemiring.odot_eq_bot_of_mem_Inf_of_oplus_mem_Inf (hInf_oplus hx hy),
              hfwd_mem _ LBisemiring.bot_mem_Inf, hfwd_mem x hx, hfwd_mem y hy]
            exact ThetaSub.ext
              (hbot.trans (mvMul_eq_zero_of_mem_radical hP.isInVC (eR _).2 (eR _).2).symm)
          · rw [LBisemiring.odot_top, hfwd_top]; exact ThetaSub.ext (mvMul_one _).symm
        · rw [LBisemiring.top_odot, hfwd_top]; exact ThetaSub.ext (one_mvMul _).symm }

/-- Sharp repaired converse to Lemma 3.3 (perfect case). -/
theorem exists_isPerfect_lbisemiringEquiv_theta_of_bool_eq_bot_top
    {S : Type u} [LBisemiring S] [Nontrivial S]
    (hbool : LBisemiring.Bool S = {(⊥ : S), ⊤})
    (hdich : ∀ x : S, x ∈ LBisemiring.Inf S ∨ x = ⊤)
    (hInf_oplus : ∀ {x y : S}, x ∈ LBisemiring.Inf S → y ∈ LBisemiring.Inf S →
      LBisemiring.oplus x y ∈ LBisemiring.Inf S)
    (hInf : ∃ (P : Type v) (_ : MVAlgebra P), IsPerfect P ∧
      ∃ eR : LBisemiring.Inf S ≃ radical P,
        (∀ x y : LBisemiring.Inf S, x.1 ≤ y.1 ↔ mvLe (eR x).1 (eR y).1) ∧
        (∀ x y : LBisemiring.Inf S,
          (eR ⟨LBisemiring.oplus x.1 y.1, hInf_oplus x.2 y.2⟩).1 = mvAdd (eR x).1 (eR y).1)) :
    ∃ (P : Type v) (instP : MVAlgebra P) (hP : IsPerfect P),
      Nonempty (@LBisemiringEquiv S (ThetaSub P) _ (@thetaLBisemiring P instP hP.isInVC)) := by
  obtain ⟨P, instP, hP, eR, heR_le, heR_oplus⟩ := hInf
  let _ : MVAlgebra P := instP
  exact ⟨P, instP, hP, ⟨thetaEquivOfBoolEqBotTop hP hbool hdich hInf_oplus eR heR_le heR_oplus⟩⟩

/-- Boolean–radical ultrafilter decomposition compatibility of an $\ell$-bisemiring `S`. -/
def IsThetaGlued (S : Type*) [LBisemiring S] {B : Type*} [BooleanAlgebra B]
    (eB : B ≃o LBisemiring.Bool S) (u₀ : StoneSpectrum B) : Prop :=
  (∀ x : S, ∃ b : B, ∃ ε : LBisemiring.Inf S, x = LBisemiring.oplus (eB b).1 ε.1) ∧
  (∀ (b₁ b₂ : B) (ε₁ ε₂ : LBisemiring.Inf S),
    LBisemiring.oplus (eB b₁).1 ε₁.1 ≤ LBisemiring.oplus (eB b₂).1 ε₂.1 ↔
      b₁ ≤ b₂ ∧ (b₁ ∉ u₀ → b₂ ∉ u₀ → ε₁.1 ≤ ε₂.1))

theorem beta_map_bot {S : Type*} [LBisemiring S] {B : Type*} [BooleanAlgebra B]
    (eB : B ≃o LBisemiring.Bool S) : (eB ⊥).1 = (⊥ : S) :=
  le_bot_iff.mp (show eB ⊥ ≤ ⟨⊥, LBisemiring.bot_mem_Bool⟩ from eB.le_symm_apply.mp bot_le)

theorem beta_map_top {S : Type*} [LBisemiring S] {B : Type*} [BooleanAlgebra B]
    (eB : B ≃o LBisemiring.Bool S) : (eB ⊤).1 = (⊤ : S) :=
  top_le_iff.mp (show ⟨⊤, LBisemiring.top_mem_Bool⟩ ≤ eB ⊤ from eB.symm_apply_le.mp le_top)

theorem beta_map_sup {S : Type*} [LBisemiring S] {B : Type*} [BooleanAlgebra B]
    (eB : B ≃o LBisemiring.Bool S)
    (hBool_oplus : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      LBisemiring.oplus x y ∈ LBisemiring.Bool S)
    (hBool_sup : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      x ⊔ y = LBisemiring.oplus x y)
    (a b : B) : (eB (a ⊔ b)).1 = LBisemiring.oplus (eB a).1 (eB b).1 := by
  have hmem : (eB a).1 ⊔ (eB b).1 ∈ LBisemiring.Bool S := by
    rw [hBool_sup (eB a).2 (eB b).2]; exact hBool_oplus (eB a).2 (eB b).2
  let j : LBisemiring.Bool S := ⟨(eB a).1 ⊔ (eB b).1, hmem⟩
  have hle : eB (a ⊔ b) = j := le_antisymm
    (eB.le_symm_apply.mp (sup_le (eB.le_symm_apply.mpr le_sup_left)
      (eB.le_symm_apply.mpr le_sup_right)))
    (show (eB a).1 ⊔ (eB b).1 ≤ (eB (a ⊔ b)).1 from
      sup_le (eB.map_rel_iff.mpr le_sup_left) (eB.map_rel_iff.mpr le_sup_right))
  rw [← hBool_sup (eB a).2 (eB b).2]; exact congrArg Subtype.val hle

theorem beta_map_inf {S : Type*} [LBisemiring S] {B : Type*} [BooleanAlgebra B]
    (eB : B ≃o LBisemiring.Bool S)
    (hBool_inf : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      x ⊓ y = LBisemiring.odot x y)
    (a b : B) : (eB (a ⊓ b)).1 = LBisemiring.odot (eB a).1 (eB b).1 := by
  have hmem : (eB a).1 ⊓ (eB b).1 ∈ LBisemiring.Bool S := by
    rw [hBool_inf (eB a).2 (eB b).2]; exact LBisemiring.odot_mem_Bool (eB a).2 (eB b).2
  let m : LBisemiring.Bool S := ⟨(eB a).1 ⊓ (eB b).1, hmem⟩
  have hle : eB (a ⊓ b) = m := le_antisymm
    (show (eB (a ⊓ b)).1 ≤ (eB a).1 ⊓ (eB b).1 from
      le_inf (eB.map_rel_iff.mpr inf_le_left) (eB.map_rel_iff.mpr inf_le_right))
    (eB.symm_apply_le.mp (le_inf (eB.symm_apply_le.mpr inf_le_left)
      (eB.symm_apply_le.mpr inf_le_right)))
  rw [← hBool_inf (eB a).2 (eB b).2]; exact congrArg Subtype.val hle

theorem beta_oplus_eq_sup {S : Type*} [LBisemiring S] {B : Type*} [BooleanAlgebra B]
    (eB : B ≃o LBisemiring.Bool S) (u₀ : StoneSpectrum B) (hglue : IsThetaGlued S eB u₀)
    (b : B) (ε : LBisemiring.Inf S) : LBisemiring.oplus (eB b).1 ε.1 = (eB b).1 ⊔ ε.1 := by
  refine le_antisymm ?_ (sup_le (LBisemiring.le_oplus_left _ _) (LBisemiring.le_oplus_right _ _))
  obtain ⟨c, δ, hcd⟩ := hglue.1 ((eB b).1 ⊔ ε.1)
  have hb_le : LBisemiring.oplus (eB b).1 (⟨⊥, LBisemiring.bot_mem_Inf⟩ : LBisemiring.Inf S).1 ≤
      LBisemiring.oplus (eB c).1 δ.1 := by
    change LBisemiring.oplus (eB b).1 ⊥ ≤ _; rw [LBisemiring.oplus_bot, ← hcd]; exact le_sup_left
  have hε_le : LBisemiring.oplus (eB ⊥).1 ε.1 ≤ LBisemiring.oplus (eB c).1 δ.1 := by
    rw [beta_map_bot eB, LBisemiring.bot_oplus, ← hcd]; exact le_sup_right
  exact hcd.symm ▸ (hglue.2 b c ε δ).mpr ⟨((hglue.2 b c _ δ).mp hb_le).1,
    fun _ hc ↦ ((hglue.2 ⊥ c ε δ).mp hε_le).2 u₀.bot_notMem hc⟩

theorem beta_odot_inf_of_notMem {S : Type*} [LBisemiring S] {B : Type*} [BooleanAlgebra B]
    (eB : B ≃o LBisemiring.Bool S) (u₀ : StoneSpectrum B) (hglue : IsThetaGlued S eB u₀)
    {b : B} (hb : b ∉ u₀) (ε : LBisemiring.Inf S) : LBisemiring.odot (eB b).1 ε.1 = ⊥ := by
  let δ : LBisemiring.Inf S :=
    ⟨LBisemiring.odot (eB b).1 ε.1, LBisemiring.Inf_mem_of_le ε.2 (LBisemiring.odot_le_right _ _)⟩
  have hle : LBisemiring.oplus (eB ⊥).1 δ.1 ≤
      LBisemiring.oplus (eB b).1 (⟨⊥, LBisemiring.bot_mem_Inf⟩ : LBisemiring.Inf S).1 := by
    change _ ≤ LBisemiring.oplus (eB b).1 ⊥
    rw [beta_map_bot eB, LBisemiring.bot_oplus, LBisemiring.oplus_bot]
    exact LBisemiring.odot_le_left _ _
  exact le_bot_iff.mp (((hglue.2 ⊥ b δ ⟨⊥, LBisemiring.bot_mem_Inf⟩).mp hle).2 u₀.bot_notMem hb)

theorem beta_odot_inf_of_mem {S : Type*} [LBisemiring S] {B : Type*} [BooleanAlgebra B]
    (eB : B ≃o LBisemiring.Bool S)
    (hBool_oplus : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      LBisemiring.oplus x y ∈ LBisemiring.Bool S)
    (hBool_sup : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      x ⊔ y = LBisemiring.oplus x y)
    (u₀ : StoneSpectrum B) (hglue : IsThetaGlued S eB u₀)
    {b : B} (hb : b ∈ u₀) (ε : LBisemiring.Inf S) : LBisemiring.odot (eB b).1 ε.1 = ε.1 := by
  have hzero := beta_odot_inf_of_notMem eB u₀ hglue (fun h ↦ (u₀.compl_mem_iff.mp h) hb) ε
  have htop : (eB b).1 ⊔ (eB bᶜ).1 = ⊤ := by
    rw [hBool_sup (eB b).2 (eB bᶜ).2, ← beta_map_sup eB hBool_oplus hBool_sup b bᶜ,
      sup_compl_eq_top, beta_map_top eB]
  calc LBisemiring.odot (eB b).1 ε.1
      = LBisemiring.odot (eB b).1 ε.1 ⊔ LBisemiring.odot (eB bᶜ).1 ε.1 := by
          rw [hzero, sup_bot_eq]
    _ = LBisemiring.odot ((eB b).1 ⊔ (eB bᶜ).1) ε.1 :=
        (LBisemiring.odot_sup_distrib_right _ _ _).symm
    _ = ε.1 := by rw [htop, LBisemiring.top_odot]

theorem bool_ofBooleanAlgebra_mvAdd (x y : Bool) :
    @mvAdd Bool (ofBooleanAlgebra Bool) x y = (x || y) := by cases x <;> cases y <;> decide

theorem bool_ofBooleanAlgebra_mvMul (x y : Bool) :
    @mvMul Bool (ofBooleanAlgebra Bool) x y = (x && y) := by cases x <;> cases y <;> decide

theorem stone_indicator_mvAdd {B : Type*} [BooleanAlgebra B] (u : StoneSpectrum B) (a b : B) :
    @mvAdd Bool (ofBooleanAlgebra Bool) (u.indicator a) (u.indicator b) =
      u.indicator (a ⊔ b) := by
  rw [bool_ofBooleanAlgebra_mvAdd, Bool.eq_iff_iff, Bool.or_eq_true, u.indicator_eq_true_iff,
    u.indicator_eq_true_iff, u.indicator_eq_true_iff, u.sup_mem_iff]

theorem stone_indicator_mvMul {B : Type*} [BooleanAlgebra B] (u : StoneSpectrum B) (a b : B) :
    @mvMul Bool (ofBooleanAlgebra Bool) (u.indicator a) (u.indicator b) =
      u.indicator (a ⊓ b) := by
  rw [bool_ofBooleanAlgebra_mvMul, Bool.eq_iff_iff, Bool.and_eq_true, u.indicator_eq_true_iff,
    u.indicator_eq_true_iff, u.indicator_eq_true_iff, u.inf_mem_iff]

theorem glue_element_mem_theta {B : Type*} [BooleanAlgebra B] (u₀ : StoneSpectrum B)
    {P : Type*} [MVAlgebra P] (hP : IsPerfect P) (b : B) (p : P) (hp : p ∈ theta P)
    (hmatch : u₀.indicator b = hP.toBoolHom p) :
    let _ := glueAmbientMVAlgebra B u₀ P
    (⟨(fun u : {u : StoneSpectrum B // u ≠ u₀} ↦ u.1.indicator b, p),
      ⟨b, Prod.ext rfl hmatch⟩⟩ : booleanRadicalGlue B u₀ P hP) ∈
        theta (booleanRadicalGlue B u₀ P hP) := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool; let _ := glueAmbientMVAlgebra B u₀ P
  rw [mem_theta_iff, mvLe_mvSubalgebra_iff (booleanRadicalGlue B u₀ P hP), mvLe_prod_iff,
    mvLe_pi_iff]
  exact ⟨fun u ↦ @mem_theta_iff Bool (ofBooleanAlgebra Bool) _ |>.mp
    (@IsBoolean.mem_theta Bool (ofBooleanAlgebra Bool) _ (isBoolean_ofBooleanAlgebra _)),
    mem_theta_iff.mp hp⟩

theorem glue_mvLe_iff {B : Type*} [BooleanAlgebra B] (u₀ : StoneSpectrum B)
    {P : Type*} [MVAlgebra P] (hP : IsPerfect P) (b₁ b₂ : B) (p₁ p₂ : P)
    (hm₁ : u₀.indicator b₁ = hP.toBoolHom p₁) (hm₂ : u₀.indicator b₂ = hP.toBoolHom p₂) :
    (∀ u : {u : StoneSpectrum B // u ≠ u₀},
      @mvLe Bool (ofBooleanAlgebra Bool) (u.1.indicator b₁) (u.1.indicator b₂)) ∧ mvLe p₁ p₂ ↔
      b₁ ≤ b₂ ∧ mvLe p₁ p₂ := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  refine ⟨fun ⟨hrest, hp⟩ ↦ ⟨?_, hp⟩, fun ⟨hb, hp⟩ ↦ ⟨fun u ↦ ?_, hp⟩⟩
  · apply StoneSpectrum.basicSet_subset_iff.mp; intro u hu
    rw [StoneSpectrum.mem_basicSet, ← StoneSpectrum.indicator_eq_true_iff] at hu ⊢
    have h2_true : ∀ z : Bool, @mvLe Bool (ofBooleanAlgebra Bool) true z → z = true :=
      fun z hz ↦ by
        cases z with
        | false => exfalso; rw [ofBooleanAlgebra_mvLe_iff] at hz; exact absurd hz (by decide)
        | true => rfl
    by_cases heq : u = u₀
    · subst heq; have hleB := hP.toBoolHom.map_mvLe hp; rw [← hm₁, ← hm₂, hu] at hleB
      exact h2_true _ hleB
    · have hleB := hrest ⟨u, heq⟩; rw [hu] at hleB; exact h2_true _ hleB
  · by_cases h1 : u.1.indicator b₁ = true
    · rw [h1, StoneSpectrum.indicator_eq_true_iff.mpr
        (u.1.mem_of_le hb (StoneSpectrum.indicator_eq_true_iff.mp h1))]
      exact @mvLe_refl Bool (ofBooleanAlgebra Bool) _
    · rw [Bool.eq_false_iff.mpr h1]; exact @zero_mvLe Bool (ofBooleanAlgebra Bool) _

/-- Explicit $\ell$-bisemiring isomorphism `S ≃ ThetaSub (booleanRadicalGlue B u₀ P hP)`. -/
noncomputable def thetaEquivOfDecomposable {S : Type u} [LBisemiring S]
    {B : Type v} [BooleanAlgebra B] {P : Type w} [MVAlgebra P] (hP : IsPerfect P)
    (u₀ : StoneSpectrum B) (eB : B ≃o LBisemiring.Bool S)
    (hBool_oplus : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      LBisemiring.oplus x y ∈ LBisemiring.Bool S)
    (hBool_sup : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      x ⊔ y = LBisemiring.oplus x y)
    (hBool_inf : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      x ⊓ y = LBisemiring.odot x y)
    (hInf_oplus : ∀ {x y : S}, x ∈ LBisemiring.Inf S → y ∈ LBisemiring.Inf S →
      LBisemiring.oplus x y ∈ LBisemiring.Inf S)
    (eR : LBisemiring.Inf S ≃ radical P)
    (heR_le : ∀ x y : LBisemiring.Inf S, x.1 ≤ y.1 ↔ mvLe (eR x).1 (eR y).1)
    (heR_oplus : ∀ x y : LBisemiring.Inf S,
      (eR ⟨LBisemiring.oplus x.1 y.1, hInf_oplus x.2 y.2⟩).1 = mvAdd (eR x).1 (eR y).1)
    (hglue : IsThetaGlued S eB u₀) :
    @LBisemiringEquiv S (ThetaSub (booleanRadicalGlue B u₀ P hP)) _
      (thetaLBisemiring (isInVC_booleanRadicalGlue B u₀ P hP)) := by
  classical
  let _ := thetaLBisemiring (isInVC_booleanRadicalGlue B u₀ P hP)
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  let _ := glueAmbientMVAlgebra B u₀ P; let _ : Nontrivial P := hP.nontrivial
  have h1_not_rad : (mvOne : P) ∉ radical P :=
    mt mem_radical_iff_isInfinitesimal.mp not_isInfinitesimal_one
  have hP_match : ∀ (b : B) (ε : LBisemiring.Inf S),
      u₀.indicator b = hP.toBoolHom (if b ∈ u₀ then (mvOne : P) else (eR ε).1) := fun b ε ↦ by
    split_ifs with hb
    · rw [u₀.indicator_eq_true_iff.mpr hb, hP.toBoolHom.map_mvOne]; rfl
    · rw [u₀.indicator_eq_false_iff.mpr hb, hP.toBoolHom_eq_false_iff.mpr (eR ε).2]
  have hP_theta : ∀ (b : B) (ε : LBisemiring.Inf S),
      (if b ∈ u₀ then (mvOne : P) else (eR ε).1) ∈ theta P := fun b ε ↦ by
    split_ifs <;> [exact mvOne_mem_theta; exact mem_theta_of_mem_radical (eR ε).2]
  let glueMk : B → LBisemiring.Inf S → ThetaSub (booleanRadicalGlue B u₀ P hP) := fun b ε ↦
    ⟨⟨(fun u ↦ u.1.indicator b, if b ∈ u₀ then (mvOne : P) else (eR ε).1),
        ⟨b, Prod.ext rfl (hP_match b ε)⟩⟩,
      glue_element_mem_theta u₀ hP b _ (hP_theta b ε) (hP_match b ε)⟩
  have hglueMk_eq : ∀ {b₁ b₂ : B} {ε₁ ε₂ : LBisemiring.Inf S},
      LBisemiring.oplus (eB b₁).1 ε₁.1 = LBisemiring.oplus (eB b₂).1 ε₂.1 →
      glueMk b₁ ε₁ = glueMk b₂ ε₂ := fun {b₁ b₂ ε₁ ε₂} heq ↦ by
    have h12 := (hglue.2 b₁ b₂ ε₁ ε₂).mp heq.le; have h21 := (hglue.2 b₂ b₁ ε₂ ε₁).mp heq.symm.le
    obtain rfl : b₁ = b₂ := le_antisymm h12.1 h21.1
    refine ThetaSub.ext (Subtype.ext (Prod.ext rfl ?_))
    by_cases hb : b₁ ∈ u₀
    · simp [glueMk, hb]
    · have hε : ε₁ = ε₂ := Subtype.ext (le_antisymm (h12.2 hb hb) (h21.2 hb hb))
      simp [glueMk, hb, hε]
  let fwd : S → ThetaSub (booleanRadicalGlue B u₀ P hP) := fun x ↦
    let h := hglue.1 x; glueMk (Classical.choose h) (Classical.choose (Classical.choose_spec h))
  have hfwd_eq : ∀ (b : B) (ε : LBisemiring.Inf S),
      fwd (LBisemiring.oplus (eB b).1 ε.1) = glueMk b ε := fun b ε ↦
    hglueMk_eq (Classical.choose_spec (Classical.choose_spec (hglue.1 _))).symm
  let bwd : ThetaSub (booleanRadicalGlue B u₀ P hP) → S := fun y ↦
    let b := Classical.choose y.val.2
    if hy : y.val.1.2 ∈ radical P
      then LBisemiring.oplus (eB b).1 (eR.symm ⟨y.val.1.2, hy⟩).1 else (eB b).1
  have hglue_mem : ∀ (c : B), c ∈ u₀ → ∀ (δ : LBisemiring.Inf S),
      LBisemiring.oplus (eB c).1 δ.1 = (eB c).1 := fun c hc δ ↦ le_antisymm (by
    have h : LBisemiring.oplus (eB c).1 δ.1 ≤ LBisemiring.oplus (eB c).1 (⊥ : S) :=
      (hglue.2 c c δ ⟨⊥, LBisemiring.bot_mem_Inf⟩).mpr ⟨le_rfl, fun h _ ↦ absurd hc h⟩
    rwa [LBisemiring.oplus_bot] at h) (LBisemiring.le_oplus_left _ _)
  have hleft : ∀ x : S, bwd (fwd x) = x := fun x ↦ by
    obtain ⟨b, ε, rfl⟩ := hglue.1 x; rw [hfwd_eq b ε]
    have hb_eq : Classical.choose (glueMk b ε).val.2 = b := by
      have hs := Classical.choose_spec (glueMk b ε).val.2
      exact stoneSplitEmbedding_injective B u₀
        (hs.trans (Prod.ext rfl (hP_match b ε).symm))
    by_cases hb : b ∈ u₀
    · have hnot : (glueMk b ε).val.1.2 ∉ radical P := by
        change (if b ∈ u₀ then (mvOne : P) else (eR ε).1) ∉ radical P; split_ifs; exact h1_not_rad
      simp only [bwd, hb_eq, hnot, ↓reduceDIte]; exact (hglue_mem b hb ε).symm
    · have hy : (glueMk b ε).val.1.2 ∈ radical P := by
        change (if b ∈ u₀ then (mvOne : P) else (eR ε).1) ∈ radical P; split_ifs; exact (eR ε).2
      simp only [bwd, hb_eq, hy, ↓reduceDIte]
      have hsub : (⟨(glueMk b ε).val.1.2, hy⟩ : radical P) = eR ε :=
        Subtype.ext (by change (if b ∈ u₀ then (mvOne : P) else (eR ε).1) = _; split_ifs; rfl)
      rw [hsub, eR.symm_apply_apply]
  have hright : ∀ y : ThetaSub (booleanRadicalGlue B u₀ P hP), fwd (bwd y) = y := fun y ↦ by
    let b := Classical.choose y.val.2; have hs := Classical.choose_spec y.val.2
    have hfst : (fun u : {u : StoneSpectrum B // u ≠ u₀} ↦ u.1.indicator b) = y.val.1.1 :=
      congrArg Prod.fst hs
    have hsnd : u₀.indicator b = hP.toBoolHom y.val.1.2 := congrArg Prod.snd hs
    dsimp only [bwd]; split_ifs with hy
    · rw [hfwd_eq]
      have hbu : b ∉ u₀ := by
        rw [← StoneSpectrum.indicator_eq_false_iff, hsnd, hP.toBoolHom_eq_false_iff.mpr hy]
      refine ThetaSub.ext (Subtype.ext (Prod.ext hfst ?_))
      change (if b ∈ u₀ then (mvOne : P) else (eR (eR.symm ⟨y.val.1.2, hy⟩)).1) = y.val.1.2
      split_ifs; exact congrArg Subtype.val (eR.apply_symm_apply _)
    · have hy_theta : y.val.1.2 ∈ theta P := by
        have hm := mem_theta_iff.mp y.mem
        rw [mvLe_mvSubalgebra_iff (booleanRadicalGlue B u₀ P hP), mvLe_prod_iff] at hm
        exact mem_theta_iff.mpr hm.2
      have hy1 : y.val.1.2 = mvOne := mem_coradical_and_mem_theta_iff.mp
        ⟨(hP.mem_radical_or_coradical y.val.1.2).resolve_left hy, hy_theta⟩
      have hbu : b ∈ u₀ := by
        rw [← StoneSpectrum.indicator_eq_true_iff, hsnd, hy1, hP.toBoolHom.map_mvOne]; rfl
      change fwd (eB b).1 = y
      rw [show (eB b).1 = LBisemiring.oplus (eB b).1
        (⟨⊥, LBisemiring.bot_mem_Inf⟩ : LBisemiring.Inf S).1 from (LBisemiring.oplus_bot _).symm,
        hfwd_eq]
      refine ThetaSub.ext (Subtype.ext (Prod.ext hfst ?_))
      change (if b ∈ u₀ then (mvOne : P) else _) = y.val.1.2; split_ifs; exact hy1.symm
  have hle_iff : ∀ x y : S, x ≤ y ↔ fwd x ≤ fwd y := fun x y ↦ by
    obtain ⟨b₁, ε₁, rfl⟩ := hglue.1 x; obtain ⟨b₂, ε₂, rfl⟩ := hglue.1 y
    rw [hfwd_eq b₁ ε₁, hfwd_eq b₂ ε₂, hglue.2 b₁ b₂ ε₁ ε₂]
    change _ ↔ mvLe (glueMk b₁ ε₁).val (glueMk b₂ ε₂).val
    rw [mvLe_mvSubalgebra_iff (booleanRadicalGlue B u₀ P hP), mvLe_prod_iff, mvLe_pi_iff,
      glue_mvLe_iff u₀ hP b₁ b₂ _ _ (hP_match b₁ ε₁) (hP_match b₂ ε₂)]
    refine ⟨fun ⟨hb, hε⟩ ↦ ⟨hb, ?_⟩, fun ⟨hb, hε⟩ ↦ ⟨hb, ?_⟩⟩
    · by_cases hb1 : b₁ ∈ u₀
      · simp [hb1, u₀.mem_of_le hb hb1, mvLe_refl]
      · by_cases hb2 : b₂ ∈ u₀
        · simp only [hb1, hb2, ↓reduceIte, mvLe_one]
        · simp only [hb1, hb2, ↓reduceIte]; exact (heR_le ε₁ ε₂).mp (hε hb1 hb2)
    · intro hb1 hb2; simp only [hb1, hb2, ↓reduceIte] at hε; exact (heR_le ε₁ ε₂).mpr hε
  let eqv : S ≃o ThetaSub (booleanRadicalGlue B u₀ P hP) :=
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
      map_rel_iff' := fun {x y} ↦ (hle_iff x y).symm }
  have hbotR : (eR ⟨⊥, LBisemiring.bot_mem_Inf⟩).1 = mvZero := eR_bot_eq_zero eR heR_le
  exact
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
      map_bot' := by
        change fwd ⊥ = _; rw [show (⊥ : S) = LBisemiring.oplus (eB ⊥).1
            (⟨⊥, LBisemiring.bot_mem_Inf⟩ : LBisemiring.Inf S).1 from by
          change (⊥ : S) = LBisemiring.oplus (eB ⊥).1 ⊥; rw [beta_map_bot eB,
            LBisemiring.bot_oplus], hfwd_eq]
        refine ThetaSub.ext (Subtype.ext (Prod.ext
          (funext fun u ↦ u.1.indicator_eq_false_iff.mpr u.1.bot_notMem) ?_))
        change (if (⊥ : B) ∈ u₀ then (mvOne : P) else (eR _).1) = mvZero
        split_ifs with h <;> [exact absurd h u₀.bot_notMem; exact hbotR],
      map_top' := by
        change fwd ⊤ = _; rw [show (⊤ : S) = LBisemiring.oplus (eB ⊤).1
            (⟨⊥, LBisemiring.bot_mem_Inf⟩ : LBisemiring.Inf S).1 from by
          change (⊤ : S) = LBisemiring.oplus (eB ⊤).1 ⊥; rw [beta_map_top eB,
            LBisemiring.top_oplus], hfwd_eq]
        refine ThetaSub.ext (Subtype.ext (Prod.ext
          (funext fun u ↦ u.1.indicator_eq_true_iff.mpr u.1.top_mem) ?_))
        change (if (⊤ : B) ∈ u₀ then (mvOne : P) else _) = mvOne
        split_ifs <;> [rfl; exact absurd u₀.top_mem ‹_›],
      map_inf' := eqv.map_inf, map_sup' := eqv.map_sup,
      map_oplus' := fun x y ↦ by
        change fwd (LBisemiring.oplus x y) = LBisemiring.oplus (fwd x) (fwd y)
        obtain ⟨b₁, ε₁, rfl⟩ := hglue.1 x; obtain ⟨b₂, ε₂, rfl⟩ := hglue.1 y
        have hsum : LBisemiring.oplus (LBisemiring.oplus (eB b₁).1 ε₁.1)
            (LBisemiring.oplus (eB b₂).1 ε₂.1) = LBisemiring.oplus (eB (b₁ ⊔ b₂)).1
              (⟨LBisemiring.oplus ε₁.1 ε₂.1, hInf_oplus ε₁.2 ε₂.2⟩ : LBisemiring.Inf S).1 := by
          rw [beta_map_sup eB hBool_oplus hBool_sup b₁ b₂, LBisemiring.oplus_assoc (eB b₁).1,
            ← LBisemiring.oplus_assoc ε₁.1, LBisemiring.oplus_comm ε₁.1 (eB b₂).1,
            LBisemiring.oplus_assoc (eB b₂).1, ← LBisemiring.oplus_assoc (eB b₁).1]
        rw [hsum, hfwd_eq, hfwd_eq, hfwd_eq]
        refine ThetaSub.ext (Subtype.ext (Prod.ext
          (funext fun u ↦ (stone_indicator_mvAdd u.1 b₁ b₂).symm) ?_))
        change (if b₁ ⊔ b₂ ∈ u₀ then (mvOne : P)
              else (eR ⟨LBisemiring.oplus ε₁.1 ε₂.1, hInf_oplus ε₁.2 ε₂.2⟩).1) =
            mvAdd (if b₁ ∈ u₀ then mvOne else (eR ε₁).1) (if b₂ ∈ u₀ then mvOne else (eR ε₂).1)
        by_cases hb1 : b₁ ∈ u₀ <;> by_cases hb2 : b₂ ∈ u₀
        · simp [hb1, hb2, u₀.sup_mem_iff.mpr (Or.inl hb1), mvAdd_one]
        · simp [hb1, hb2, u₀.sup_mem_iff.mpr (Or.inl hb1), mvOne_mvAdd]
        · simp [hb1, hb2, u₀.sup_mem_iff.mpr (Or.inr hb2), mvAdd_one]
        · simp [hb1, hb2, heR_oplus],
      map_odot' := fun x y ↦ by
        change fwd (LBisemiring.odot x y) = LBisemiring.odot (fwd x) (fwd y)
        obtain ⟨b₁, ε₁, rfl⟩ := hglue.1 x; obtain ⟨b₂, ε₂, rfl⟩ := hglue.1 y
        have hbot12 := LBisemiring.odot_eq_bot_of_mem_Inf_of_oplus_mem_Inf (hInf_oplus ε₁.2 ε₂.2)
        have hmul : LBisemiring.odot (LBisemiring.oplus (eB b₁).1 ε₁.1)
            (LBisemiring.oplus (eB b₂).1 ε₂.1) = ((eB (b₁ ⊓ b₂)).1 ⊔
              LBisemiring.odot (eB b₁).1 ε₂.1) ⊔ LBisemiring.odot (eB b₂).1 ε₁.1 := by
          rw [beta_oplus_eq_sup eB u₀ hglue b₁ ε₁, beta_oplus_eq_sup eB u₀ hglue b₂ ε₂,
            LBisemiring.odot_sup_distrib_right, LBisemiring.odot_sup_distrib_left,
            LBisemiring.odot_sup_distrib_left, beta_map_inf eB hBool_inf b₁ b₂,
            LBisemiring.odot_comm ε₁.1 (eB b₂).1, hbot12, sup_bot_eq, sup_assoc]
        rw [hfwd_eq, hfwd_eq]
        have mk_eq : ∀ (δ : LBisemiring.Inf S), LBisemiring.odot
            (LBisemiring.oplus (eB b₁).1 ε₁.1) (LBisemiring.oplus (eB b₂).1 ε₂.1) =
            LBisemiring.oplus (eB (b₁ ⊓ b₂)).1 δ.1 →
            (if b₁ ⊓ b₂ ∈ u₀ then (mvOne : P) else (eR δ).1) =
              mvMul (if b₁ ∈ u₀ then mvOne else (eR ε₁).1)
                (if b₂ ∈ u₀ then mvOne else (eR ε₂).1) →
            fwd (LBisemiring.odot (LBisemiring.oplus (eB b₁).1 ε₁.1)
              (LBisemiring.oplus (eB b₂).1 ε₂.1)) =
              LBisemiring.odot (glueMk b₁ ε₁) (glueMk b₂ ε₂) := fun δ hprod hsnd ↦ by
          rw [hprod, hfwd_eq]; exact ThetaSub.ext (Subtype.ext (Prod.ext
            (funext fun u ↦ (stone_indicator_mvMul u.1 b₁ b₂).symm) hsnd))
        by_cases hb1 : b₁ ∈ u₀ <;> by_cases hb2 : b₂ ∈ u₀
        · have hb12 : b₁ ⊓ b₂ ∈ u₀ := u₀.inf_mem_iff.mpr ⟨hb1, hb2⟩
          refine mk_eq ⟨⊥, LBisemiring.bot_mem_Inf⟩ ?_ (by simp [hb1, hb2, hb12, mvMul_one])
          rw [hmul, beta_odot_inf_of_mem eB hBool_oplus hBool_sup u₀ hglue hb1 ε₂,
            beta_odot_inf_of_mem eB hBool_oplus hBool_sup u₀ hglue hb2 ε₁,
            ← beta_oplus_eq_sup eB u₀ hglue _ ε₂, hglue_mem _ hb12 ε₂,
            ← beta_oplus_eq_sup eB u₀ hglue _ ε₁, hglue_mem _ hb12 ε₁, LBisemiring.oplus_bot]
        · refine mk_eq ε₂ (by rw [hmul, beta_odot_inf_of_mem eB hBool_oplus hBool_sup u₀ hglue
            hb1 ε₂, beta_odot_inf_of_notMem eB u₀ hglue hb2 ε₁, sup_bot_eq,
            ← beta_oplus_eq_sup eB u₀ hglue _ ε₂]) (by simp [hb1, hb2, one_mvMul])
        · refine mk_eq ε₁ (by rw [hmul, beta_odot_inf_of_notMem eB u₀ hglue hb1 ε₂,
            beta_odot_inf_of_mem eB hBool_oplus hBool_sup u₀ hglue hb2 ε₁, sup_bot_eq,
            ← beta_oplus_eq_sup eB u₀ hglue _ ε₁]) (by simp [hb1, hb2, mvMul_one])
        · have hb12 : b₁ ⊓ b₂ ∉ u₀ := fun h ↦ hb1 (u₀.inf_mem_iff.mp h).1
          refine mk_eq ⟨⊥, LBisemiring.bot_mem_Inf⟩ (by rw [hmul, beta_odot_inf_of_notMem eB u₀
            hglue hb1 ε₂, beta_odot_inf_of_notMem eB u₀ hglue hb2 ε₁, sup_bot_eq, sup_bot_eq,
            LBisemiring.oplus_bot]) ?_
          simp only [hb1, hb2, hb12, ↓reduceIte]
          rw [hbotR, mvMul_eq_zero_of_mem_radical hP.isInVC (eR ε₁).2 (eR ε₂).2] }

/-- Sharp repaired converse to Lemma 3.3 (general `V(C)` case). -/
theorem exists_isInVC_lbisemiringEquiv_theta_of_decomposable {S : Type u} [LBisemiring S]
    {B : Type v} [BooleanAlgebra B] {P : Type w} [MVAlgebra P] (hP : IsPerfect P)
    (u₀ : StoneSpectrum B) (eB : B ≃o LBisemiring.Bool S)
    (hBool_oplus : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      LBisemiring.oplus x y ∈ LBisemiring.Bool S)
    (hBool_sup : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      x ⊔ y = LBisemiring.oplus x y)
    (hBool_inf : ∀ {x y : S}, x ∈ LBisemiring.Bool S → y ∈ LBisemiring.Bool S →
      x ⊓ y = LBisemiring.odot x y)
    (hInf_oplus : ∀ {x y : S}, x ∈ LBisemiring.Inf S → y ∈ LBisemiring.Inf S →
      LBisemiring.oplus x y ∈ LBisemiring.Inf S)
    (eR : LBisemiring.Inf S ≃ radical P)
    (heR_le : ∀ x y : LBisemiring.Inf S, x.1 ≤ y.1 ↔ mvLe (eR x).1 (eR y).1)
    (heR_oplus : ∀ x y : LBisemiring.Inf S,
      (eR ⟨LBisemiring.oplus x.1 y.1, hInf_oplus x.2 y.2⟩).1 = mvAdd (eR x).1 (eR y).1)
    (hglue : IsThetaGlued S eB u₀) :
    ∃ (A : Type (max v w)) (instA : MVAlgebra A) (hA : IsInVC A),
      Nonempty (@LBisemiringEquiv S (ThetaSub A) _ (@thetaLBisemiring A instA hA)) :=
  ⟨booleanRadicalGlue B u₀ P hP, inferInstance, isInVC_booleanRadicalGlue B u₀ P hP,
    ⟨thetaEquivOfDecomposable hP u₀ eB hBool_oplus hBool_sup hBool_inf
      hInf_oplus eR heR_le heR_oplus hglue⟩⟩

/-- Non-vacuity witness: `ThetaSub (booleanRadicalGlue B u₀ P hP)` satisfies `IsThetaGlued`. -/
theorem isThetaGlued_booleanRadicalGlue {B : Type u} [BooleanAlgebra B]
    (u₀ : StoneSpectrum B) {P : Type v} [MVAlgebra P] (hP : IsPerfect P) :
    let _ : MVAlgebra B := ofBooleanAlgebra B
    let A := booleanRadicalGlue B u₀ P hP
    let hA := isInVC_booleanRadicalGlue B u₀ P hP
    let _ := thetaLBisemiring hA
    let _ : MVAlgebra (BooleanSkeleton A) := ofBooleanAlgebra (BooleanSkeleton A)
    let eB : B ≃o @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA) :=
      { toFun := fun b ↦
          let s := booleanRadicalGlueSkeletonEquiv B u₀ P hP b
          ⟨⟨s.1, IsBoolean.mem_theta s.2⟩, (mem_Bool_thetaSub_iff hA).mpr s.2⟩,
        invFun := fun x ↦ (booleanRadicalGlueSkeletonEquiv B u₀ P hP).symm
          ⟨x.1.val, (mem_Bool_thetaSub_iff hA).mp x.2⟩,
        left_inv := fun b ↦ (booleanRadicalGlueSkeletonEquiv B u₀ P hP).left_inv b,
        right_inv := fun x ↦ Subtype.ext (ThetaSub.ext (congrArg Subtype.val
          ((booleanRadicalGlueSkeletonEquiv B u₀ P hP).apply_symm_apply _))),
        map_rel_iff' := fun {b₁ b₂} ↦ by
          have heqv := (booleanRadicalGlueSkeletonEquiv B u₀ P hP).map_mvLe_iff
            (x := b₁) (y := b₂)
          rw [ofBooleanAlgebra_mvLe_iff, ofBooleanAlgebra_mvLe_iff,
            BooleanSkeleton.le_iff] at heqv
          exact heqv }
    IsThetaGlued (ThetaSub A) eB u₀ := by
  intro _ A hA instTh _ eB
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool; let _ := glueAmbientMVAlgebra B u₀ P
  have hrad_coords : ∀ (ε : @LBisemiring.Inf (ThetaSub A) instTh),
      ε.1.val.1.1 = (fun _ ↦ false) ∧ ε.1.val.1.2 ∈ radical P := fun ε ↦ by
    let r := (booleanRadicalGlueRadicalEquiv B u₀ P hP).symm
      ⟨ε.1.val, (mem_Inf_thetaSub_iff hA).mp ε.2⟩
    have hrad : (booleanRadicalGlueRadicalEquiv B u₀ P hP r).1 = ε.1.val :=
      congrArg Subtype.val ((booleanRadicalGlueRadicalEquiv B u₀ P hP).apply_symm_apply _)
    exact ⟨(congrArg (fun z : A ↦ z.1.1) hrad).symm, r.2⟩
  refine ⟨fun x ↦ ?_, fun b₁ b₂ ε₁ ε₂ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := x.val.2; rw [stoneSplitEmbedding_apply] at hb
    have hfst : x.val.1.1 = fun u ↦ (stoneSplitEmbedding B u₀ b).1 u || false := funext fun u ↦ by
      rw [stoneSplitEmbedding_apply, congrArg Prod.fst hb, Bool.or_false]
    have hx_theta : x.val.1.2 ∈ theta P := by
      have hm := mem_theta_iff.mp x.mem; rw [mvLe_mvSubalgebra_iff A, mvLe_prod_iff] at hm
      exact mem_theta_iff.mpr hm.2
    rcases hP.mem_radical_or_coradical x.val.1.2 with hrad | hcor
    · have hbu : u₀.indicator b = false :=
        (congrArg Prod.snd hb).trans (hP.toBoolHom_eq_false_iff.mpr hrad)
      let r := booleanRadicalGlueRadicalEquiv B u₀ P hP ⟨x.val.1.2, hrad⟩
      refine ⟨b, ⟨⟨r.1, mem_theta_of_mem_radical r.2⟩, (mem_Inf_thetaSub_iff hA).mpr r.2⟩,
        ThetaSub.ext (Subtype.ext (Prod.ext hfst ?_))⟩
      change x.val.1.2 = mvAdd (if (stoneSplitEmbedding B u₀ b).2 then (mvOne : P) else mvZero) _
      rw [stoneSplitEmbedding_apply, hbu]; simp [zero_mvAdd]; rfl
    · have hx1 : x.val.1.2 = mvOne := mem_coradical_and_mem_theta_iff.mp ⟨hcor, hx_theta⟩
      have hbu : u₀.indicator b = true :=
        (congrArg Prod.snd hb).trans (by rw [hx1, hP.toBoolHom.map_mvOne]; rfl)
      refine ⟨b, ⟨⊥, LBisemiring.bot_mem_Inf⟩, ThetaSub.ext (Subtype.ext (Prod.ext hfst ?_))⟩
      change x.val.1.2 =
        mvAdd (if (stoneSplitEmbedding B u₀ b).2 then (mvOne : P) else mvZero) mvZero
      rw [stoneSplitEmbedding_apply, hbu, hx1]; simp [mvAdd_zero]
  · obtain ⟨hε₁_fst, hε₁_P⟩ := hrad_coords ε₁; obtain ⟨hε₂_fst, hε₂_P⟩ := hrad_coords ε₂
    have hm_match : ∀ (b : B) (ε : @LBisemiring.Inf (ThetaSub A) instTh),
        ε.1.val.1.2 ∈ radical P → u₀.indicator b = hP.toBoolHom
          (mvAdd (if u₀.indicator b then (mvOne : P) else mvZero) ε.1.val.1.2) :=
      fun b ε hP_ε ↦ by
        by_cases hb : b ∈ u₀
        · simp [u₀.indicator_eq_true_iff.mpr hb, mvOne_mvAdd, hP.toBoolHom.map_mvOne]; rfl
        · simp [u₀.indicator_eq_false_iff.mpr hb, zero_mvAdd, hP.toBoolHom_eq_false_iff.mpr hP_ε]
    change @mvLe A _ _ _ ↔ b₁ ≤ b₂ ∧ (b₁ ∉ u₀ → b₂ ∉ u₀ → mvLe ε₁.1.val ε₂.1.val)
    rw [mvLe_mvSubalgebra_iff A, mvLe_prod_iff, mvLe_pi_iff]
    have hfst_eq : ∀ (b : B) (ε : @LBisemiring.Inf (ThetaSub A) instTh),
        ε.1.val.1.1 = (fun _ ↦ false) → (LBisemiring.oplus (eB b).1 ε.1).val.1.1 =
          fun u : {u : StoneSpectrum B // u ≠ u₀} ↦ u.1.indicator b := fun b ε hfst ↦
      funext fun u ↦ by
        change ((stoneSplitEmbedding B u₀ b).1 u || ε.1.val.1.1 u) = u.1.indicator b
        rw [hfst, stoneSplitEmbedding_apply, Bool.or_false]
    rw [hfst_eq b₁ ε₁ hε₁_fst, hfst_eq b₂ ε₂ hε₂_fst]
    change (∀ u, @mvLe Bool (ofBooleanAlgebra Bool) _ _) ∧
        mvLe (mvAdd (if u₀.indicator b₁ then mvOne else mvZero) ε₁.1.val.1.2)
          (mvAdd (if u₀.indicator b₂ then mvOne else mvZero) ε₂.1.val.1.2) ↔ _
    rw [glue_mvLe_iff u₀ hP b₁ b₂ _ _ (hm_match b₁ ε₁ hε₁_P) (hm_match b₂ ε₂ hε₂_P)]
    refine ⟨fun ⟨hb, hp⟩ ↦ ⟨hb, fun h1 h2 ↦ ?_⟩, fun ⟨hb, hp⟩ ↦ ⟨hb, ?_⟩⟩
    · rw [u₀.indicator_eq_false_iff.mpr h1, u₀.indicator_eq_false_iff.mpr h2] at hp
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mvAdd] at hp
      rw [mvLe_mvSubalgebra_iff A, mvLe_prod_iff, hε₁_fst, hε₂_fst]
      exact ⟨@mvLe_refl _ (boolPiMVAlgebra _) _, hp⟩
    · by_cases h1 : b₁ ∈ u₀
      · simp [u₀.indicator_eq_true_iff.mpr h1, u₀.indicator_eq_true_iff.mpr (u₀.mem_of_le hb h1),
          mvOne_mvAdd, mvLe_refl]
      · by_cases h2 : b₂ ∈ u₀
        · simp [u₀.indicator_eq_true_iff.mpr h2, mvOne_mvAdd, mvLe_one]
        · simp only [u₀.indicator_eq_false_iff.mpr h1, u₀.indicator_eq_false_iff.mpr h2,
            Bool.false_eq_true, ↓reduceIte, zero_mvAdd]
          exact (mvLe_mvSubalgebra_iff A _ _ |>.mp (hp h1 h2) |> mvLe_prod_iff.mp).2

end SharpConverses

end Lemma33

end Papers.arxiv_2409_08682
