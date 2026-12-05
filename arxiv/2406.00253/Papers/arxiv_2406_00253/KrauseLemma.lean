module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Guo, "Symmetry of Derived Delooping
   Level", arXiv:2406.00253 (v2), https://arxiv.org/abs/2406.00253v2, DOI:
   https://doi.org/10.1007/s10468-025-10355-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00253.TriangularExtension
public import TauCeti.RingTheory.Jacobson.MulOpposite

import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Krause's Lemma for the Triangular Matrix Extension

This module formalizes Krause's lemma (Section 2, `Submission_v3.tex:272-299` of Ruoyu Guo's
*Symmetry of Derived Delooping Level*, `arXiv:2406.00253v2`): every simple left module over
`Λ = [[A, S̄], [0, B]]` embeds into `Λ`, hence `dell Λᵒᵖ ≤ 0` and `ddell Λᵒᵖ ≤ 0` for any Artin
algebra `A`, and `dell Λᵒᵖ = 0` and `ddell Λᵒᵖ = 0` when `A` is nontrivial.

## Main definitions and results

* `simple_embeds_triangularExtAlg`: every simple left `Λ`-module embeds `Λ`-linearly into `Λ`
  for any semiprimary ring `A`.
* `dellMod_triangularExtAlg_op_le_zero`: every simple right `Λᵒᵖ`-module `S` satisfies
  `dellMod Λᵒᵖ S ≤ 0` when `Λ` is left Noetherian.
* `dellAlg_triangularExtAlg_op_le_zero`, `ddellAlg_triangularExtAlg_op_le_zero`: `dell Λᵒᵖ ≤ 0`
  and `ddell Λᵒᵖ ≤ 0` for any Artin `R`-algebra `A`.
* `dellAlg_triangularExtAlg_op_eq_zero`, `ddellAlg_triangularExtAlg_op_eq_zero`: `dell Λᵒᵖ = 0`
  and `ddell Λᵒᵖ = 0` for any nontrivial Artin `R`-algebra `A`.

## Source correspondence

* `Submission_v3.tex` (`arXiv:2406.00253v2`, lines 272–299):
  `dell Λᵒᵖ = ddell Λᵒᵖ = 0` since every simple `Λᵒᵖ`-module embeds in a projective `Λᵒᵖ`-module
  (citing Cummings and Krause, Lemma 2).
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open MulOpposite

universe u v

instance instIsSemiprimaryRingTriangularExtAlg (A : Type u) [Ring A] [IsSemiprimaryRing A] :
    IsSemiprimaryRing (TriangularExtAlg A) := by
  have hss : IsSemisimpleRing (TopAlg A) := inferInstance
  let J : Ideal (TriangularExtAlg A) :=
    { carrier := { r | r.fst ∈ Ring.jacobson A ∧ r.snd.fst = 0 }
      add_mem' := fun {a b} hr1 hr2 ↦
        ⟨Submodule.add_mem _ hr1.1 hr2.1,
         by change (a.snd + b.snd).fst = 0; rw [TrivExtTopAlg.add_fst, hr1.2, hr2.2, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, rfl⟩
      smul_mem' := fun c {r} hr ↦ ⟨Ideal.mul_mem_left _ c.fst hr.1,
        by change c.snd.fst * r.snd.fst = 0; simp [hr.2]⟩ }
  rcases IsSemiprimaryRing.isNilpotent (R := A) with ⟨k, hk⟩
  have hJk : ∀ z ∈ J ^ k, z.fst = 0 ∧ z.snd.fst = 0 := by
    have hpow : ∀ m : ℕ, ∀ w ∈ J ^ m, w.fst ∈ Ring.jacobson A ^ m ∧ (m = 0 ∨ w.snd.fst = 0) := by
      intro m
      induction m with
      | zero =>
        intro w _
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        exact ⟨trivial, Or.inl rfl⟩
      | succ m ih =>
        intro w hw
        rw [Submodule.pow_succ] at hw
        refine Submodule.mul_induction_on hw ?_ ?_
        · intro r₁ hr₁ r₂ hr₂
          refine ⟨Ideal.mul_mem_mul (ih r₁ hr₁).1 hr₂.1, Or.inr ?_⟩
          change r₁.snd.fst * r₂.snd.fst = 0
          simp [hr₂.2]
        · intro x y hx hy
          refine ⟨Submodule.add_mem _ hx.1 hy.1, Or.inr ?_⟩
          rcases hx.2 with h0 | hx2 <;> [exact absurd h0 (Nat.succ_ne_zero m); skip]
          rcases hy.2 with h0 | hy2 <;> [exact absurd h0 (Nat.succ_ne_zero m); skip]
          simp [hx2, hy2]
    intro z hz
    rcases hpow k z hz with ⟨ha, hb⟩
    rw [hk] at ha
    change z.fst ∈ (⊥ : Ideal A) at ha
    rw [Submodule.mem_bot] at ha
    rcases hb with rfl | hb0
    · rw [Submodule.pow_zero, Ideal.one_eq_top, Ideal.zero_eq_bot] at hk
      have h10 : (1 : A) = 0 :=
        (Submodule.mem_bot A).mp (hk ▸ (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A)))
      have h1top : (1 : TopAlg A) = 0 := by
        change topAlgMkHom A 1 = topAlgMkHom A 0
        rw [h10]
      exact ⟨ha, by calc z.snd.fst = 1 * z.snd.fst := (one_mul _).symm
        _ = 0 * z.snd.fst := by rw [h1top]
        _ = 0 := zero_mul _⟩
    · exact ⟨ha, hb0⟩
  have hJ_nil : J ^ (k + k) = ⊥ := by
    by_cases hk0 : k = 0
    · subst hk0
      rw [Submodule.pow_zero, Ideal.one_eq_top, Ideal.zero_eq_bot] at hk
      rw [Nat.zero_add, Submodule.pow_zero, Ideal.one_eq_top]
      have h10 : (1 : A) = 0 :=
        (Submodule.mem_bot A).mp (hk ▸ (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A)))
      have h1top : (1 : TopAlg A) = 0 := by
        change topAlgMkHom A 1 = topAlgMkHom A 0
        rw [h10]
      have h1Λ : (1 : TriangularExtAlg A) = 0 := by
        apply FormalTriangular.ext
        · exact h10
        · rfl
        · apply TrivExtTopAlg.ext'
          · exact h1top
          · rfl
      rw [eq_bot_iff]
      intro z _
      rw [Submodule.mem_bot]
      calc z = 1 * z := (one_mul z).symm
        _ = 0 * z := by rw [h1Λ]
        _ = 0 := zero_mul z
    · rw [Submodule.pow_add J hk0, eq_bot_iff, Ideal.mul_le]
      intro r₁ hr₁ r₂ hr₂
      rw [Submodule.mem_bot]
      obtain ⟨ha1, hb1⟩ := hJk r₁ hr₁
      obtain ⟨ha2, hb2⟩ := hJk r₂ hr₂
      apply FormalTriangular.ext
      · change r₁.fst * r₂.fst = 0; rw [ha1, zero_mul]
      · change r₁.fst • r₂.offDiag + op r₂.snd • r₁.offDiag = 0
        rw [ha1, show (0 : A) • r₂.offDiag = 0 from zero_smul A r₂.offDiag, zero_add]
        change r₁.offDiag * r₂.snd.fst = 0
        rw [hb2, mul_zero]
      · apply TrivExtTopAlg.ext'
        · change r₁.snd.fst * r₂.snd.fst = 0; rw [hb1, zero_mul]
        · change r₁.snd.fst * r₂.snd.snd + r₁.snd.snd * r₂.snd.fst = 0
          rw [hb1, hb2, zero_mul, mul_zero, add_zero]
  let π : TriangularExtAlg A →+* TopAlg A × TopAlg A :=
    { toFun := fun r ↦ (topAlgMkHom A r.fst, r.snd.fst)
      map_one' := Prod.ext (map_one _) rfl
      map_mul' := fun r₁ r₂ ↦ Prod.ext (map_mul _ _ _) rfl
      map_zero' := Prod.ext (map_zero _) rfl
      map_add' := fun r₁ r₂ ↦ Prod.ext (map_add _ _ _) rfl }
  have hπ_surj : Function.Surjective π := fun ⟨s₁, s₂⟩ ↦ by
    obtain ⟨a, rfl⟩ := topAlgMkHom_surjective A s₁
    exact ⟨⟨a, 0, TrivExtTopAlg.inl s₂⟩, rfl⟩
  have hkerπ : RingHom.ker π = J := by
    ext r
    rw [RingHom.mem_ker, Prod.ext_iff]
    exact and_congr (topAlgMkHom_eq_zero_iff A) Iff.rfl
  have hJ_le : J ≤ Ring.jacobson (TriangularExtAlg A) := by
    rw [Ring.jacobson]
    refine le_sInf fun I hImax z hz ↦ ?_
    have hImax' : I.IsMaximal := ⟨hImax.1, fun K hIK ↦ hImax.2 K hIK⟩
    by_contra hzI
    have htop : I ⊔ Ideal.span {z} = ⊤ := by
      by_contra hne
      have heq : I = I ⊔ Ideal.span {z} := hImax'.eq_of_le hne le_sup_left
      exact hzI (heq ▸ Submodule.mem_sup_right (Ideal.subset_span rfl))
    have h1 : (1 : TriangularExtAlg A) ∈ I ⊔ Ideal.span {z} := htop ▸ trivial
    rw [Submodule.mem_sup] at h1
    rcases h1 with ⟨y, hyI, w, hw, hyw⟩
    have hwJ : w ∈ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz) hw
    have hnil_w : w ^ (k + k) = 0 := by
      have hmem : w ^ (k + k) ∈ J ^ (k + k) := Ideal.pow_mem_pow hwJ _
      rw [hJ_nil, Submodule.mem_bot] at hmem
      exact hmem
    let u : TriangularExtAlg A := ∑ i ∈ Finset.range (k + k), w ^ i
    have hu : u * (1 - w) = 1 :=
      (geom_sum_mul_neg w (k + k)).trans (by rw [hnil_w, sub_zero])
    have hy_eq : 1 - w = y := by
      calc 1 - w = (y + w) - w := by rw [hyw]
        _ = y := add_sub_cancel_right y w
    have h1I : (1 : TriangularExtAlg A) ∈ I := by
      rw [← hu, hy_eq]
      exact I.mul_mem_left u hyI
    exact hImax'.ne_top (Ideal.eq_top_of_isUnit_mem I h1I isUnit_one)
  have hssProd : IsSemisimpleRing (TopAlg A × TopAlg A) := inferInstance
  have hjac_le : Ring.jacobson (TriangularExtAlg A) ≤ J := by
    rw [← hkerπ]
    intro x hx
    rw [RingHom.mem_ker]
    have hjac0 : Ring.jacobson (TopAlg A × TopAlg A) = ⊥ :=
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mp hssProd
    have hmem_jac : π x ∈ Ring.jacobson (TopAlg A × TopAlg A) := by
      change π x ∈ sInf {J : Ideal (TopAlg A × TopAlg A) | IsCoatom J}
      refine Submodule.mem_sInf.mpr fun M hMmax ↦ ?_
      have hcomapMax : (Ideal.comap π M).IsMaximal := by
        rw [Ideal.isMaximal_def]
        refine ⟨fun htop ↦ hMmax.1 (le_antisymm le_top fun y _ ↦ ?_), fun K hK ↦ ?_⟩
        · obtain ⟨x', rfl⟩ := hπ_surj y
          have hx' : x' ∈ Ideal.comap π M := htop ▸ Submodule.mem_top
          exact hx'
        · by_contra hKtop
          have hmap_eq : M = Ideal.map π K := by
            by_contra hne
            have hle : M ≤ Ideal.map π K := fun y hy ↦ by
              obtain ⟨z, rfl⟩ := hπ_surj y
              exact Ideal.mem_map_of_mem π (hK.1 hy)
            have htop' : Ideal.map π K = ⊤ := hMmax.2 _ (lt_of_le_of_ne hle hne)
            exact hKtop (eq_top_iff.mpr fun z _ ↦ by
              obtain ⟨w, hwK, hwz⟩ := (Ideal.mem_map_iff_of_surjective π hπ_surj).mp
                (htop' ▸ (Submodule.mem_top : π z ∈ ⊤))
              have hsub : z - w ∈ Ideal.comap π M := by
                change π (z - w) ∈ M
                rw [map_sub, hwz, sub_self]
                exact M.zero_mem
              simpa using K.add_mem hwK (hK.1 hsub))
          obtain ⟨z, hzK, hznot⟩ := IsConcreteLE.exists_of_lt hK
          exact hznot (hmap_eq ▸ Ideal.mem_map_of_mem π hzK)
      exact Ideal.mem_comap.mp (Submodule.mem_sInf.mp hx _ (Ideal.isMaximal_def.mp hcomapMax))
    rw [hjac0, Submodule.mem_bot] at hmem_jac
    exact hmem_jac
  have hjac_eq : Ring.jacobson (TriangularExtAlg A) = J := le_antisymm hjac_le hJ_le
  have eQuot : (TriangularExtAlg A ⧸ Ring.jacobson (TriangularExtAlg A)) ≃+*
      TopAlg A × TopAlg A :=
    (Ideal.quotEquivOfEq (hjac_eq.trans hkerπ.symm)).trans
      (RingHom.quotientKerEquivOfSurjective hπ_surj)
  exact ⟨eQuot.isSemisimpleRing_iff.mpr hssProd, ⟨k + k, by rw [hjac_eq]; exact hJ_nil⟩⟩

instance instIsSemiprimaryRingTriangularExtAlgOpOp (A : Type u) [Ring A] [IsSemiprimaryRing A] :
    IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ :=
  (TauCeti.isSemiprimaryRing_mulOpposite_iff (R := (TriangularExtAlg A)ᵐᵒᵖ)).mpr
    ((TauCeti.isSemiprimaryRing_mulOpposite_iff (R := TriangularExtAlg A)).mpr
      (instIsSemiprimaryRingTriangularExtAlg A))

section KrauseLemma

private lemma nilpotent_ideal_smul_eq_zero {Λ : Type u} [Ring Λ]
    (J : Ideal Λ) {n : ℕ} (hn : J ^ n = ⊥)
    (S : Type v) [AddCommGroup S] [Module Λ S] [IsSimpleModule Λ S] :
    ∀ z ∈ J, ∀ x : S, z • x = 0 := by
  have _ : Nontrivial S := IsSimpleModule.nontrivial Λ S
  let M : Submodule Λ S := J • (⊤ : Submodule Λ S)
  rcases eq_bot_or_eq_top M with hbot | htop
  · intro z hz x
    have hmem : z • x ∈ M := Submodule.smul_mem_smul hz trivial
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · exfalso
    have hpow_top : ∀ k : ℕ, (J ^ k) • (⊤ : Submodule Λ S) = ⊤ := by
      intro k
      induction k with
      | zero =>
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        exact le_antisymm le_top fun x _ ↦ by
          rw [← one_smul Λ x]
          exact Submodule.smul_mem_smul trivial trivial
      | succ k ih =>
        rw [Submodule.pow_succ, Submodule.mul_smul]
        change (J ^ k) • M = ⊤
        rw [htop]
        exact ih
    have hbot_eq := hpow_top n
    rw [hn, Submodule.bot_smul] at hbot_eq
    exact bot_ne_top hbot_eq

/-- Every simple left `Λ`-module over `Λ = TriangularExtAlg A` (with `A` semiprimary) embeds
`Λ`-linearly into `Λ`. -/
theorem simple_embeds_triangularExtAlg (A : Type u) [Ring A] [IsSemiprimaryRing A]
    (S : Type v) [AddCommGroup S] [Module (TriangularExtAlg A) S]
    [IsSimpleModule (TriangularExtAlg A) S] :
    ∃ ι : S →ₗ[TriangularExtAlg A] TriangularExtAlg A, Function.Injective ι := by
  classical
  let Λ := TriangularExtAlg A
  have hss : IsSemisimpleRing (TopAlg A) := inferInstance
  let e₁ : Λ := FormalTriangular.idemLeft A (TrivExtTopAlg A) (TopAlg A)
  let e₂ : Λ := FormalTriangular.idemRight A (TrivExtTopAlg A) (TopAlg A)
  have he12 : e₁ + e₂ = 1 := FormalTriangular.idemLeft_add_idemRight
  have _ : Nontrivial S := IsSimpleModule.nontrivial Λ S
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : S)
  let M₁ : Submodule Λ S :=
    { carrier := Set.range (fun x : S ↦ e₁ • x)
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, smul_add e₁ x y⟩
      zero_mem' := ⟨0, smul_zero e₁⟩
      smul_mem' := by
        rintro r _ ⟨x, rfl⟩
        refine ⟨(⟨r.fst, 0, 0⟩ : Λ) • x, ?_⟩
        dsimp only
        rw [← mul_smul, ← mul_smul]
        congr 1
        rw [FormalTriangular.mul_idemLeft, FormalTriangular.idemLeft_mul] }
  rcases eq_bot_or_eq_top M₁ with hM₁_bot | hM₁_top
  · -- Case 1: `e₁ • S = ⊥`, so `S` is a simple quotient of `TopAlg A` via `snd.fst`
    have he1_zero : ∀ x : S, e₁ • x = 0 := fun x ↦ by
      have hx : e₁ • x ∈ M₁ := ⟨x, rfl⟩
      rw [hM₁_bot, Submodule.mem_bot] at hx
      exact hx
    have he2_x₀ : e₂ • x₀ = x₀ := by
      calc e₂ • x₀ = 0 + e₂ • x₀ := (zero_add _).symm
        _ = (e₁ + e₂) • x₀ := by rw [← he1_zero x₀, ← add_smul]
        _ = (1 : Λ) • x₀ := by rw [he12]
        _ = x₀ := one_smul Λ x₀
    let Nrad : Ideal Λ :=
      { carrier := { r : Λ | r.fst = 0 ∧ r.snd.fst = 0 }
        add_mem' := fun {a b} hr1 hr2 ↦
          ⟨by change a.fst + b.fst = 0; rw [hr1.1, hr2.1, add_zero],
           by change (a.snd + b.snd).fst = 0; rw [TrivExtTopAlg.add_fst, hr1.2, hr2.2, add_zero]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun c {r} hr ↦
          ⟨by change c.fst * r.fst = 0; rw [hr.1, mul_zero],
           by change c.snd.fst * r.snd.fst = 0; rw [hr.2, mul_zero]⟩ }
    have hNrad_sq : Nrad * Nrad = ⊥ := by
      rw [eq_bot_iff, Ideal.mul_le]
      intro r₁ hr₁ r₂ hr₂
      rw [Submodule.mem_bot]
      apply FormalTriangular.ext
      · change r₁.fst * r₂.fst = 0; rw [hr₁.1, zero_mul]
      · change r₁.fst • r₂.offDiag + op r₂.snd • r₁.offDiag = 0
        rw [hr₁.1, show (0 : A) • r₂.offDiag = 0 from zero_smul A r₂.offDiag, zero_add]
        change r₁.offDiag * r₂.snd.fst = 0
        rw [hr₂.2, mul_zero]
      · apply TrivExtTopAlg.ext'
        · change r₁.snd.fst * r₂.snd.fst = 0; rw [hr₁.2, zero_mul]
        · change r₁.snd.fst * r₂.snd.snd + r₁.snd.snd * r₂.snd.fst = 0
          rw [hr₁.2, hr₂.2, zero_mul, mul_zero, add_zero]
    have hNrad_kill : ∀ r ∈ Nrad, ∀ x : S, r • x = 0 :=
      nilpotent_ideal_smul_eq_zero Nrad (n := 2)
        (by change Nrad ^ (1 + 1) = ⊥; rw [Submodule.pow_succ, Submodule.pow_one]; exact hNrad_sq) S
    have hact1 : ∀ (r : Λ) (x : S),
        r • x = (⟨0, 0, TrivExtTopAlg.inl r.snd.fst⟩ : Λ) • x := by
      intro r x
      have hdecomp : r = r * e₁ +
          ⟨0, 0, TrivExtTopAlg.inl r.snd.fst⟩ +
          ⟨0, r.offDiag, TrivExtTopAlg.inr r.snd.snd⟩ := by
        rw [FormalTriangular.mul_idemLeft]
        apply FormalTriangular.ext
        · change r.fst = r.fst + 0 + 0; rw [add_zero, add_zero]
        · change r.offDiag = 0 + 0 + r.offDiag; rw [zero_add, zero_add]
        · apply TrivExtTopAlg.ext'
          · change r.snd.fst = 0 + r.snd.fst + 0; rw [zero_add, add_zero]
          · change r.snd.snd = 0 + 0 + r.snd.snd; rw [zero_add, zero_add]
      have hkill_e1 : (r * e₁) • x = 0 := by rw [mul_smul, he1_zero x, smul_zero]
      have hkill_n : (⟨0, r.offDiag, TrivExtTopAlg.inr r.snd.snd⟩ : Λ) • x = 0 :=
        hNrad_kill _ ⟨rfl, rfl⟩ x
      calc r • x = (r * e₁ + ⟨0, 0, TrivExtTopAlg.inl r.snd.fst⟩ +
              ⟨0, r.offDiag, TrivExtTopAlg.inr r.snd.snd⟩) • x := congr_arg (· • x) hdecomp
        _ = (r * e₁) • x + (⟨0, 0, TrivExtTopAlg.inl r.snd.fst⟩ : Λ) • x +
              (⟨0, r.offDiag, TrivExtTopAlg.inr r.snd.snd⟩ : Λ) • x := by rw [add_smul, add_smul]
        _ = (⟨0, 0, TrivExtTopAlg.inl r.snd.fst⟩ : Λ) • x := by
          rw [hkill_e1, hkill_n, zero_add, add_zero]
    let modS1 : Module (TopAlg A) S :=
      { smul := fun s x ↦ (⟨0, 0, TrivExtTopAlg.inl s⟩ : Λ) • x
        one_smul := fun x ↦ by
          have he2 : (⟨0, 0, TrivExtTopAlg.inl (1 : TopAlg A)⟩ : Λ) = e₂ := by
            apply FormalTriangular.ext
            · rfl
            · rfl
            · exact TrivExtTopAlg.inl_one
          calc (⟨0, 0, TrivExtTopAlg.inl (1 : TopAlg A)⟩ : Λ) • x = e₂ • x := by rw [he2]
            _ = 0 + e₂ • x := (zero_add _).symm
            _ = (e₁ + e₂) • x := by rw [← he1_zero x, ← add_smul]
            _ = (1 : Λ) • x := by rw [he12]
            _ = x := one_smul Λ x
        mul_smul := fun s₁ s₂ x ↦ by
          change (⟨0, 0, TrivExtTopAlg.inl (s₁ * s₂)⟩ : Λ) • x =
            (⟨0, 0, TrivExtTopAlg.inl s₁⟩ : Λ) • ((⟨0, 0, TrivExtTopAlg.inl s₂⟩ : Λ) • x)
          rw [← mul_smul]
          congr 1
          apply FormalTriangular.ext
          · exact (zero_mul 0).symm
          · change (0 : TopAlg A) = (0 : A) • (0 : TopAlg A) +
              op (TrivExtTopAlg.inl s₂) • (0 : TopAlg A)
            rw [smul_zero, smul_zero, add_zero]
          · exact TrivExtTopAlg.inl_mul s₁ s₂
        smul_zero := fun _ ↦ smul_zero _
        smul_add := fun _ x y ↦ smul_add _ x y
        add_smul := fun s₁ s₂ x ↦ by
          change (⟨0, 0, TrivExtTopAlg.inl (s₁ + s₂)⟩ : Λ) • x =
            (⟨0, 0, TrivExtTopAlg.inl s₁⟩ : Λ) • x + (⟨0, 0, TrivExtTopAlg.inl s₂⟩ : Λ) • x
          have hadd : (⟨0, 0, TrivExtTopAlg.inl (s₁ + s₂)⟩ : Λ) =
              ⟨0, 0, TrivExtTopAlg.inl s₁⟩ + ⟨0, 0, TrivExtTopAlg.inl s₂⟩ := by
            apply FormalTriangular.ext
            · exact (add_zero 0).symm
            · exact (add_zero 0).symm
            · exact TrivExtTopAlg.inl_add s₁ s₂
          rw [hadd, add_smul]
        zero_smul := fun x ↦ by
          change (⟨0, 0, TrivExtTopAlg.inl (0 : TopAlg A)⟩ : Λ) • x = 0
          have h0 : (⟨0, 0, TrivExtTopAlg.inl (0 : TopAlg A)⟩ : Λ) = 0 := by
            apply FormalTriangular.ext
            · rfl
            · rfl
            · exact TrivExtTopAlg.inl_zero
          rw [h0, zero_smul] }
    let ψ : @LinearMap (TopAlg A) (TopAlg A) _ _ (RingHom.id (TopAlg A))
        (TopAlg A) S _ _ _ modS1 :=
      { toFun := fun s ↦ modS1.smul s x₀
        map_add' := fun s₁ s₂ ↦ modS1.add_smul s₁ s₂ x₀
        map_smul' := fun c s ↦ modS1.mul_smul c s x₀ }
    have hψ_surj : Function.Surjective ψ := by
      have hne : LinearMap.range ψ ≠ ⊥ := by
        intro hbot
        have h1 : ψ 1 ∈ LinearMap.range ψ := ⟨1, rfl⟩
        rw [hbot, Submodule.mem_bot] at h1
        exact hx₀ (modS1.one_smul x₀ ▸ h1)
      let Rsub : Submodule Λ S :=
        { carrier := LinearMap.range ψ
          add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
          zero_mem' := Submodule.zero_mem _
          smul_mem' := by
            rintro r _ ⟨s, rfl⟩
            refine ⟨r.snd.fst * s, ?_⟩
            rw [hact1 r (ψ s)]
            exact ψ.map_smul r.snd.fst s }
      have htop : Rsub = ⊤ :=
        (eq_bot_or_eq_top Rsub).resolve_left
          fun h ↦ hne (Submodule.ext fun x ↦ by
            have hsub := Submodule.ext_iff.mp h x
            simpa [Rsub] using hsub)
      intro x
      have hx : x ∈ Rsub := htop ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule Λ S))
      exact hx
    have hproj1 : @Module.Projective (TopAlg A) _ S _ modS1 :=
      @Module.projective_of_isSemisimpleRing (TopAlg A) _ hss S _ modS1
    obtain ⟨sec, hsec⟩ :=
      @LinearMap.exists_rightInverse_of_surjective (M := TopAlg A) (P := S)
        _ _ _ _ _ _ hproj1 ψ (LinearMap.range_eq_top.mpr hψ_surj)
    refine ⟨
      { toFun := fun x ↦ ⟨0, 0, TrivExtTopAlg.inr (sec x)⟩
        map_add' := fun x y ↦ by
          apply FormalTriangular.ext
          · exact (add_zero 0).symm
          · exact (add_zero 0).symm
          · rw [map_add]; exact TrivExtTopAlg.inr_add (sec x) (sec y)
        map_smul' := fun r x ↦ by
          have hsec_eq : sec (r • x) = r.snd.fst * sec x := by
            rw [hact1 r x]
            exact sec.map_smul r.snd.fst x
          apply FormalTriangular.ext
          · change (0 : A) = r.fst * 0
            rw [mul_zero]
          · change (0 : TopAlg A) = r.fst • (0 : TopAlg A) +
              op (TrivExtTopAlg.inr (sec x)) • r.offDiag
            rw [smul_zero, zero_add]
            change 0 = r.offDiag * (TrivExtTopAlg.inr (sec x)).fst
            simp
          · apply TrivExtTopAlg.ext'
            · change (0 : TopAlg A) = r.snd.fst * 0
              rw [mul_zero]
            · change (TrivExtTopAlg.inr (sec (r • x))).snd =
                r.snd.fst * sec x + r.snd.snd * 0
              rw [hsec_eq]
              simp },
      fun x y hxy ↦ by
        have hsec_xy : sec x = sec y := by
          have hb := congr_arg (fun z : Λ ↦ z.snd.snd) hxy
          simpa using hb
        calc x = ψ (sec x) := (LinearMap.congr_fun hsec x).symm
          _ = ψ (sec y) := congr_arg ψ hsec_xy
          _ = y := LinearMap.congr_fun hsec y⟩
  · -- Case 2: `e₁ • S = ⊤`, so `e₂ • S = 0` and `S` is a simple quotient of `TopAlg A` via `fst`
    have hx₀_e1 : e₁ • x₀ = x₀ := by
      have hx : x₀ ∈ M₁ := hM₁_top ▸ trivial
      rcases hx with ⟨y, rfl⟩
      dsimp only
      rw [← mul_smul, FormalTriangular.idemLeft_mul_idemLeft]
    have he2_x₀ : e₂ • x₀ = 0 := by
      calc e₂ • x₀ = e₂ • (e₁ • x₀) := by rw [hx₀_e1]
        _ = (e₂ * e₁) • x₀ := (mul_smul _ _ _).symm
        _ = (0 : Λ) • x₀ := by rw [FormalTriangular.idemRight_mul_idemLeft]
        _ = 0 := zero_smul Λ x₀
    let Ijac : Ideal Λ :=
      { carrier := { r : Λ | r.fst ∈ Ring.jacobson A ∧ r.offDiag = 0 ∧ r.snd = 0 }
        add_mem' := fun {a b} hr1 hr2 ↦ ⟨Submodule.add_mem _ hr1.1 hr2.1,
          by change a.offDiag + b.offDiag = 0; rw [hr1.2.1, hr2.2.1, add_zero],
          by change a.snd + b.snd = 0; rw [hr1.2.2, hr2.2.2, add_zero]⟩
        zero_mem' := ⟨Submodule.zero_mem _, rfl, rfl⟩
        smul_mem' := fun c {r} hr ↦ ⟨Ideal.mul_mem_left _ c.fst hr.1,
          by
            change c.fst • r.offDiag + op r.snd • c.offDiag = 0
            rw [hr.2.1, hr.2.2, op_zero, smul_zero, zero_smul, add_zero],
          by
            change c.snd * r.snd = 0
            rw [hr.2.2, mul_zero]⟩ }
    rcases IsSemiprimaryRing.isNilpotent (R := A) with ⟨k, hk⟩
    have hIjac_nil : Ijac ^ k = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hpow : ∀ m : ℕ, ∀ w ∈ Ijac ^ m,
          w.fst ∈ Ring.jacobson A ^ m ∧ (m = 0 ∨ (w.offDiag = 0 ∧ w.snd = 0)) := by
        intro m
        induction m with
        | zero =>
          intro w _
          rw [Submodule.pow_zero, Ideal.one_eq_top]
          exact ⟨trivial, Or.inl rfl⟩
        | succ m ih =>
          intro w hw
          rw [Submodule.pow_succ] at hw
          refine Submodule.mul_induction_on hw ?_ ?_
          · intro r₁ hr₁ r₂ hr₂
            refine ⟨Ideal.mul_mem_mul (ih r₁ hr₁).1 hr₂.1, Or.inr ⟨?_, ?_⟩⟩
            · change r₁.fst • r₂.offDiag + op r₂.snd • r₁.offDiag = 0
              rw [hr₂.2.1, hr₂.2.2, op_zero, smul_zero, zero_smul, add_zero]
            · change r₁.snd * r₂.snd = 0
              rw [hr₂.2.2, mul_zero]
          · intro x y hx hy
            refine ⟨Submodule.add_mem _ hx.1 hy.1, Or.inr ⟨?_, ?_⟩⟩
            · rcases hx.2 with h0 | ⟨hx1, _⟩
              · exact absurd h0 (Nat.succ_ne_zero m)
              rcases hy.2 with h0 | ⟨hy1, _⟩
              · exact absurd h0 (Nat.succ_ne_zero m)
              change x.offDiag + y.offDiag = 0
              rw [hx1, hy1, add_zero]
            · rcases hx.2 with h0 | ⟨_, hx2⟩
              · exact absurd h0 (Nat.succ_ne_zero m)
              rcases hy.2 with h0 | ⟨_, hy2⟩
              · exact absurd h0 (Nat.succ_ne_zero m)
              change x.snd + y.snd = 0
              rw [hx2, hy2, add_zero]
      rcases hpow k z hz with ⟨ha_mem, hmb⟩
      rw [hk] at ha_mem
      change z.fst ∈ (⊥ : Ideal A) at ha_mem
      rw [Submodule.mem_bot A] at ha_mem
      rw [Submodule.mem_bot Λ]
      rcases hmb with rfl | ⟨hm0, hb0⟩
      · rw [Submodule.pow_zero, Ideal.one_eq_top, Ideal.zero_eq_bot] at hk
        have h10 : (1 : A) = 0 :=
          (Submodule.mem_bot A).mp (hk ▸ (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A)))
        have h1top : (1 : TopAlg A) = 0 := by
          change topAlgMkHom A 1 = topAlgMkHom A 0
          rw [h10]
        apply FormalTriangular.ext
        · exact ha_mem
        · change z.offDiag = 0
          calc z.offDiag = 1 * z.offDiag := (one_mul z.offDiag).symm
            _ = 0 * z.offDiag := by rw [h1top]
            _ = 0 := zero_mul z.offDiag
        · apply TrivExtTopAlg.ext'
          · calc z.snd.fst = 1 * z.snd.fst := (one_mul _).symm
              _ = 0 * z.snd.fst := by rw [h1top]
              _ = 0 := zero_mul _
          · calc z.snd.snd = 1 * z.snd.snd := (one_mul _).symm
              _ = 0 * z.snd.snd := by rw [h1top]
              _ = 0 := zero_mul _
      · apply FormalTriangular.ext <;> assumption
    have hIjac_kill : ∀ r ∈ Ijac, ∀ x : S, r • x = 0 :=
      nilpotent_ideal_smul_eq_zero Ijac hIjac_nil S
    have hact2 : ∀ (r : Λ) (x : S),
        r • x = (⟨r.fst, 0, 0⟩ : Λ) • x := by
      intro r x
      have hdecomp : r = ⟨r.fst, 0, 0⟩ + r * e₂ := by
        rw [FormalTriangular.mul_idemRight]
        apply FormalTriangular.ext
        · change r.fst = r.fst + 0; rw [add_zero]
        · change r.offDiag = 0 + r.offDiag; rw [zero_add]
        · change r.snd = 0 + r.snd; rw [zero_add]
      have he2_x : e₂ • x = 0 := by
        have hx : x ∈ M₁ := hM₁_top ▸ trivial
        rcases hx with ⟨y, rfl⟩
        dsimp only
        rw [← mul_smul, FormalTriangular.idemRight_mul_idemLeft, zero_smul]
      calc r • x = (⟨r.fst, 0, 0⟩ + r * e₂) • x := congr_arg (· • x) hdecomp
        _ = (⟨r.fst, 0, 0⟩ : Λ) • x + r • (e₂ • x) := by rw [add_smul, mul_smul]
        _ = (⟨r.fst, 0, 0⟩ : Λ) • x := by rw [he2_x, smul_zero, add_zero]
    let modS2 : Module (TopAlg A) S :=
      { smul := fun s x ↦ Quotient.liftOn' s.toQuot (fun a ↦ (⟨a, 0, 0⟩ : Λ) • x)
          fun a₁ a₂ hrel ↦ by
            rw [Submodule.quotientRel_def] at hrel
            have hmem : (⟨a₁ - a₂, 0, 0⟩ : Λ) ∈ Ijac := ⟨hrel, rfl, rfl⟩
            have h0 := hIjac_kill _ hmem x
            have hsub : (⟨a₁ - a₂, 0, 0⟩ : Λ) = ⟨a₁, 0, 0⟩ - ⟨a₂, 0, 0⟩ := by
              apply FormalTriangular.ext
              · rfl
              · exact (sub_zero 0).symm
              · exact (sub_zero 0).symm
            rw [hsub, sub_smul, sub_eq_zero] at h0
            exact h0
        one_smul := fun x ↦ by
          have hx : x ∈ M₁ := hM₁_top ▸ trivial
          rcases hx with ⟨y, rfl⟩
          change e₁ • (e₁ • y) = e₁ • y
          rw [← mul_smul, FormalTriangular.idemLeft_mul_idemLeft]
        mul_smul := fun c s x ↦ by
          rcases c with ⟨qc⟩
          rcases s with ⟨qs⟩
          refine Quotient.inductionOn₂' qc qs (fun a₁ a₂ ↦ ?_)
          change (⟨a₁ * a₂, 0, 0⟩ : Λ) • x =
            (⟨a₁, 0, 0⟩ : Λ) • ((⟨a₂, 0, 0⟩ : Λ) • x)
          rw [← mul_smul]
          congr 1
          apply FormalTriangular.ext
          · rfl
          · change (0 : TopAlg A) = a₁ • (0 : TopAlg A) + op (0 : TrivExtTopAlg A) • (0 : TopAlg A)
            rw [op_zero, zero_smul, add_zero]
            exact (smul_zero a₁).symm
          · change (0 : TrivExtTopAlg A) = 0 * 0; rw [mul_zero]
        smul_zero := fun s ↦ by
          rcases s with ⟨qs⟩
          exact Quotient.inductionOn' qs fun a ↦ smul_zero (M := Λ) _
        smul_add := fun s x y ↦ by
          rcases s with ⟨qs⟩
          exact Quotient.inductionOn' qs fun a ↦ smul_add (M := Λ) _ x y
        add_smul := fun s₁ s₂ x ↦ by
          rcases s₁ with ⟨q₁⟩
          rcases s₂ with ⟨q₂⟩
          refine Quotient.inductionOn₂' q₁ q₂ (fun a₁ a₂ ↦ ?_)
          change (⟨a₁ + a₂, 0, 0⟩ : Λ) • x = (⟨a₁, 0, 0⟩ : Λ) • x + (⟨a₂, 0, 0⟩ : Λ) • x
          have hadd : (⟨a₁ + a₂, 0, 0⟩ : Λ) = ⟨a₁, 0, 0⟩ + ⟨a₂, 0, 0⟩ := by
            apply FormalTriangular.ext
            · rfl
            · exact (add_zero 0).symm
            · exact (add_zero 0).symm
          rw [hadd, add_smul]
        zero_smul := fun x ↦ by
          change (⟨0, 0, 0⟩ : Λ) • x = 0
          have h0 : (⟨0, 0, 0⟩ : Λ) = 0 := rfl
          rw [h0, zero_smul] }
    let ψ₂ : @LinearMap (TopAlg A) (TopAlg A) _ _ (RingHom.id (TopAlg A))
        (TopAlg A) S _ _ _ modS2 :=
      { toFun := fun s ↦ modS2.smul s x₀
        map_add' := fun s₁ s₂ ↦ modS2.add_smul s₁ s₂ x₀
        map_smul' := fun c s ↦ modS2.mul_smul c s x₀ }
    have hψ₂_surj : Function.Surjective ψ₂ := by
      have hne : LinearMap.range ψ₂ ≠ ⊥ := by
        intro hbot
        have h1 : ψ₂ 1 ∈ LinearMap.range ψ₂ := ⟨1, rfl⟩
        rw [hbot, Submodule.mem_bot] at h1
        exact hx₀ (modS2.one_smul x₀ ▸ h1)
      let Rsub : Submodule Λ S :=
        { carrier := LinearMap.range ψ₂
          add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
          zero_mem' := Submodule.zero_mem _
          smul_mem' := by
            rintro r _ ⟨s, rfl⟩
            refine ⟨topAlgMkHom A r.fst * s, ?_⟩
            rw [hact2 r (ψ₂ s)]
            exact ψ₂.map_smul (topAlgMkHom A r.fst) s }
      have htop : Rsub = ⊤ :=
        (eq_bot_or_eq_top Rsub).resolve_left
          fun h ↦ hne (Submodule.ext fun x ↦ by
            have hsub := Submodule.ext_iff.mp h x
            simpa [Rsub] using hsub)
      intro x
      have hx : x ∈ Rsub := htop ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule Λ S))
      exact hx
    have hproj2 : @Module.Projective (TopAlg A) _ S _ modS2 :=
      @Module.projective_of_isSemisimpleRing (TopAlg A) _ hss S _ modS2
    obtain ⟨sec, hsec⟩ :=
      @LinearMap.exists_rightInverse_of_surjective (M := TopAlg A) (P := S)
        _ _ _ _ _ _ hproj2 ψ₂ (LinearMap.range_eq_top.mpr hψ₂_surj)
    refine ⟨
      { toFun := fun x ↦ ⟨0, sec x, 0⟩
        map_add' := fun x y ↦ by
          apply FormalTriangular.ext
          · exact (add_zero 0).symm
          · exact map_add sec x y
          · exact (add_zero 0).symm
        map_smul' := fun r x ↦ by
          have hsec_eq : sec (r • x) = topAlgMkHom A r.fst * sec x := by
            rw [hact2 r x]
            exact sec.map_smul (topAlgMkHom A r.fst) x
          apply FormalTriangular.ext
          · change (0 : A) = r.fst * 0
            rw [mul_zero]
          · change sec (r • x) = r.fst • sec x + op (0 : TrivExtTopAlg A) • r.offDiag
            rw [hsec_eq, op_zero, zero_smul, add_zero]
            rfl
          · apply TrivExtTopAlg.ext'
            · change (0 : TopAlg A) = r.snd.fst * 0
              rw [mul_zero]
            · change (0 : TopAlg A) = r.snd.fst * 0 + r.snd.snd * 0
              rw [mul_zero, mul_zero, add_zero] },
      fun x y hxy ↦ by
        have hsec_xy : sec x = sec y := congr_arg FormalTriangular.offDiag hxy
        calc x = ψ₂ (sec x) := (LinearMap.congr_fun hsec x).symm
          _ = ψ₂ (sec y) := congr_arg ψ₂ hsec_xy
          _ = y := LinearMap.congr_fun hsec y⟩

/-- For any semiprimary ring `A` such that `Λ = TriangularExtAlg A` is left Noetherian, every
simple right `Λᵒᵖ`-module `S` satisfies `dellMod Λᵒᵖ S ≤ 0`. -/
theorem dellMod_triangularExtAlg_op_le_zero (A : Type u) [Ring A] [IsSemiprimaryRing A]
    [IsNoetherianRing (TriangularExtAlg A)]
    (S : Type v) [AddCommGroup S] [Module (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ S]
    [IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ S] :
    dellMod (TriangularExtAlg A)ᵐᵒᵖ S ≤ 0 := by
  let R := (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ
  let e : R ≃+* TriangularExtAlg A := (RingEquiv.opOp (TriangularExtAlg A)).symm
  have _ : RingHomInvPair (RingHomClass.toRingHom e) (RingHomClass.toRingHom e.symm) :=
    RingHomInvPair.of_ringEquiv e
  have _ : RingHomInvPair (RingHomClass.toRingHom e.symm) (RingHomClass.toRingHom e) :=
    RingHomInvPair.of_ringEquiv e.symm
  let modSΛ : Module (TriangularExtAlg A) S := Module.compHom S e.symm.toRingHom
  have hsimpleΛ : @IsSimpleModule (TriangularExtAlg A) _ S _ modSΛ := by
    have hSimpleOrder : IsSimpleOrder (Submodule R S) := inferInstance
    let isoOrder : Submodule R S ≃o @Submodule (TriangularExtAlg A) S _ _ modSΛ :=
      { toFun := fun N ↦
          { carrier := N
            add_mem' := N.add_mem'
            zero_mem' := N.zero_mem'
            smul_mem' := fun r x hx ↦ N.smul_mem (e.symm r) hx }
        invFun := fun N ↦
          { carrier := N
            add_mem' := N.add_mem'
            zero_mem' := N.zero_mem'
            smul_mem' := fun r x hx ↦ N.smul_mem (e r) hx }
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact
      { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ hSimpleOrder.bot_ne_top (congr_arg isoOrder.symm h)⟩
        eq_bot_or_eq_top := fun N ↦ by
          rcases hSimpleOrder.eq_bot_or_eq_top (isoOrder.symm N) with h0 | h1
          · left; exact isoOrder.symm.injective (h0.trans (isoOrder.symm_apply_apply ⊥).symm)
          · right; exact isoOrder.symm.injective (h1.trans (isoOrder.symm_apply_apply ⊤).symm) }
  obtain ⟨ιΛ, hιΛ⟩ := @simple_embeds_triangularExtAlg A _ _ S _ modSΛ hsimpleΛ
  let ι : S →ₗ[R] R :=
    { toFun := fun x ↦ e.symm (ιΛ x)
      map_add' := fun x y ↦ by rw [ιΛ.map_add, map_add]
      map_smul' := fun r x ↦ by
        change e.symm (ιΛ (e r • x)) = r * e.symm (ιΛ x)
        rw [ιΛ.map_smul (e r) x]
        change e.symm (e r * ιΛ x) = r * e.symm (ιΛ x)
        rw [map_mul, e.symm_apply_apply] }
  have hι : Function.Injective ι := e.symm.injective.comp hιΛ
  let Q := R ⧸ LinearMap.range ι
  have hnoeth : IsNoetherianRing R := by
    rw [isNoetherianRing_iff_ideal_fg] at *
    intro I
    obtain ⟨s, hs⟩ := ‹∀ J : Ideal (TriangularExtAlg A), J.FG› (Ideal.map e.toRingHom I)
    refine ⟨s.preimage e e.injective.injOn, ?_⟩
    have hcomap : Ideal.comap e.toRingHom (Ideal.map e.toRingHom I) = I := by
      ext x
      simp only [Ideal.mem_comap]
      exact ⟨fun hx ↦ by
        rcases Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective |>.mp hx with ⟨y, hy, hyx⟩
        exact e.injective hyx ▸ hy, fun hx ↦ Ideal.mem_map_of_mem e.toRingHom hx⟩
    rw [← hcomap, ← hs]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x hx
      rw [Finset.mem_coe, Finset.mem_preimage] at hx
      exact Ideal.subset_span hx
    · intro x hx
      rw [Ideal.mem_comap] at hx
      generalize hy_eq : e.toRingHom x = y at hx ⊢
      induction hx using Submodule.span_induction generalizing x with
      | mem u hu =>
        rw [Finset.mem_coe] at hu
        exact Ideal.subset_span (Finset.mem_preimage.mpr (hy_eq ▸ hu))
      | zero =>
        have hx0 : x = 0 := e.injective (hy_eq.trans (map_zero e.toRingHom).symm)
        subst hx0
        exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        have hxab : x = e.symm a + e.symm b := by
          apply e.injective
          calc e x = e.toRingHom x := rfl
            _ = a + b := hy_eq
            _ = e (e.symm a) + e (e.symm b) := by rw [e.apply_symm_apply, e.apply_symm_apply]
            _ = e (e.symm a + e.symm b) := (map_add e _ _).symm
        subst hxab
        exact Submodule.add_mem _ (ha (e.apply_symm_apply a)) (hb (e.apply_symm_apply b))
      | smul r a _ ha =>
        have hxra : x = e.symm r * e.symm a := by
          apply e.injective
          calc e x = e.toRingHom x := rfl
            _ = r • a := hy_eq
            _ = r * a := smul_eq_mul r a
            _ = e (e.symm r) * e (e.symm a) := by rw [e.apply_symm_apply, e.apply_symm_apply]
            _ = e (e.symm r * e.symm a) := (map_mul e _ _).symm
        subst hxra
        exact Ideal.mul_mem_left _ (e.symm r) (ha (e.apply_symm_apply a))
  have hfinTop : Module.Finite R (⊤ : Submodule R Q) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hfinQ : Module.Finite R Q := Module.Finite.equiv Submodule.topEquiv
  have hker_eq : LinearMap.ker (LinearMap.range ι).mkQ = LinearMap.range ι :=
    Submodule.ker_mkQ _
  have eKer : LinearMap.ker (LinearMap.range ι).mkQ ≃ₗ[R] S :=
    (LinearEquiv.ofEq _ _ hker_eq).trans (LinearEquiv.ofInjective ι hι).symm
  have hS_syz1 : IsStableDirectSummand R S (syzygy1 R Q) := by
    have hPcov_proj : Module.Projective R (projCoverMod R Q) :=
      (isProjectiveCover_projCoverMap R Q).projective
    have hrange_eq : LinearMap.range (projCoverMap R Q) =
        LinearMap.range (LinearMap.range ι).mkQ := by
      rw [LinearMap.range_eq_top.mpr (isProjectiveCover_projCoverMap R Q).surjective,
        LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
    obtain ⟨θ, hθ⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp hrange_eq
    have hθ_apply : ∀ u, projCoverMap R Q u.1 = (LinearMap.range ι).mkQ (θ u).2 := fun u ↦ by
      have h1 := LinearMap.congr_fun hθ u
      exact h1
    let eKers : (syzygy1 R Q × R) ≃ₗ[R]
        (projCoverMod R Q × LinearMap.ker (LinearMap.range ι).mkQ) :=
      { toFun := fun p ↦ ⟨(θ (p.1.1, p.2)).1, ⟨(θ (p.1.1, p.2)).2, by
          rw [LinearMap.mem_ker, ← hθ_apply]
          exact LinearMap.mem_ker.mp p.1.2⟩⟩
        invFun := fun q ↦ ⟨⟨(θ.symm (q.1, q.2.1)).1, by
          rw [LinearMap.mem_ker, hθ_apply, θ.apply_symm_apply]
          exact LinearMap.mem_ker.mp q.2.2⟩, (θ.symm (q.1, q.2.1)).2⟩
        left_inv := fun p ↦ by
          have h := θ.symm_apply_apply (p.1.1, p.2)
          apply Prod.ext
          · apply Subtype.ext
            change (θ.symm (θ (p.1.1, p.2))).1 = p.1.1
            exact congr_arg Prod.fst h
          · change (θ.symm (θ (p.1.1, p.2))).2 = p.2
            exact congr_arg Prod.snd h
        right_inv := fun q ↦ by
          have h := θ.apply_symm_apply (q.1, q.2.1)
          apply Prod.ext
          · change (θ (θ.symm (q.1, q.2.1))).1 = q.1
            exact congr_arg Prod.fst h
          · apply Subtype.ext
            change (θ (θ.symm (q.1, q.2.1))).2 = q.2.1
            exact congr_arg Prod.snd h
        map_add' := fun p₁ p₂ ↦ by
          have h := θ.map_add (p₁.1.1, p₁.2) (p₂.1.1, p₂.2)
          apply Prod.ext
          · change (θ (p₁.1.1 + p₂.1.1, p₁.2 + p₂.2)).1 =
              (θ (p₁.1.1, p₁.2) + θ (p₂.1.1, p₂.2)).1
            exact congr_arg Prod.fst h
          · apply Subtype.ext
            change (θ (p₁.1.1 + p₂.1.1, p₁.2 + p₂.2)).2 =
              (θ (p₁.1.1, p₁.2) + θ (p₂.1.1, p₂.2)).2
            exact congr_arg Prod.snd h
        map_smul' := fun r p ↦ by
          have h := θ.map_smul r (p.1.1, p.2)
          apply Prod.ext
          · change (θ (r • p.1.1, r • p.2)).1 = (r • θ (p.1.1, p.2)).1
            exact congr_arg Prod.fst h
          · apply Subtype.ext
            change (θ (r • p.1.1, r • p.2)).2 = (r • θ (p.1.1, p.2)).2
            exact congr_arg Prod.snd h }
    have hKer_ds : IsDirectSummand R (LinearMap.ker (LinearMap.range ι).mkQ)
        (syzygy1 R Q × R) :=
      (IsDirectSummand.inr_prod R (projCoverMod R Q)
        (LinearMap.ker (LinearMap.range ι).mkQ)).of_linearEquiv_right eKers.symm
    exact ⟨R, inferInstance, inferInstance, Module.Finite.self R, inferInstance,
      hKer_ds.of_linearEquiv_left eKer.symm⟩
  obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv R (syzygyZeroEquiv R Q)
  have e1' : syzygy R 1 Q ≃ₗ[R] syzygy1 R Q := (syzygySuccEquiv R 0 Q).trans e1
  have hS_zero : IsStableDirectSummand R (syzygy R 0 S) (syzygy R (0 + 1) Q) := by
    rw [zero_add]
    exact (hS_syz1.of_linearEquiv_right e1'.symm).of_linearEquiv_left (syzygyZeroEquiv R S)
  exact kdellMod_le_of_exists (TriangularExtAlg A)ᵐᵒᵖ Q hS_zero

/-- Any Artin `R`-algebra `A` is a semiprimary ring. -/
theorem isSemiprimaryRing_of_artinAlg (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    IsSemiprimaryRing A := by
  have _ : IsArtinianRing A :=
    ⟨(isArtinian_of_tower R (S := A) isArtinian_of_fg_of_artinian').apply⟩
  exact inferInstance

/-- Any Artin `R`-algebra `A` has Artinian opposite ring `Aᵐᵒᵖ`. -/
theorem isArtinianRing_op_of_artinAlg (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    IsArtinianRing Aᵐᵒᵖ := by
  have _ : Module.Finite R Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  exact ⟨(isArtinian_of_tower R (S := Aᵐᵒᵖ) isArtinian_of_fg_of_artinian').apply⟩

/-- Any Artin `R`-algebra `A` has semiprimary opposite ring `Aᵐᵒᵖ`. -/
theorem isSemiprimaryRing_op_of_artinAlg (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    IsSemiprimaryRing Aᵐᵒᵖ :=
  (TauCeti.isSemiprimaryRing_mulOpposite_iff A).mpr (isSemiprimaryRing_of_artinAlg R A)

/-- For any Artin `R`-algebra `A`, `(TriangularExtAlg A)ᵐᵒᵖ` is a semiprimary ring. -/
theorem isSemiprimaryRing_triangularExtAlg_op_of_artinAlg
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
  (TauCeti.isSemiprimaryRing_mulOpposite_iff (TriangularExtAlg A)).mpr
    (@instIsSemiprimaryRingTriangularExtAlg A _ (isSemiprimaryRing_of_artinAlg R A))

private lemma exists_maximal_ideal_triangularExtAlg_op_op (A : Type u) [Ring A] [Nontrivial A] :
    ∃ M₀ : Ideal (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ, M₀.IsMaximal := by
  have _ : Nontrivial (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one
      (congr_arg (fun z : (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ↦ (unop (unop z)).fst) h)⟩⟩
  exact Ideal.exists_maximal (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ

/-- For any Artin `R`-algebra `A`, the delooping level of `(TriangularExtAlg A)ᵐᵒᵖ` satisfies
`dellAlg (TriangularExtAlg A)ᵐᵒᵖ ≤ 0`. -/
theorem dellAlg_triangularExtAlg_op_le_zero (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    @dellAlg (TriangularExtAlg A)ᵐᵒᵖ _
      (@instIsSemiprimaryRingTriangularExtAlgOpOp A _
        (isSemiprimaryRing_of_artinAlg R A)) ≤ 0 := by
  have _ : IsArtinianRing (TriangularExtAlg A) := isArtinianRing_triangularExtAlg R A
  refine iSup_le fun S ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
  exact WithBot.coe_le_coe.mpr
    (@dellMod_triangularExtAlg_op_le_zero A _ (isSemiprimaryRing_of_artinAlg R A) _ S _ _ _)

/-- For any Artin `R`-algebra `A`, the derived delooping level of `(TriangularExtAlg A)ᵐᵒᵖ`
satisfies `ddellAlg (TriangularExtAlg A)ᵐᵒᵖ ≤ 0`. -/
theorem ddellAlg_triangularExtAlg_op_le_zero (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    @ddellAlg (TriangularExtAlg A)ᵐᵒᵖ _
      (@instIsSemiprimaryRingTriangularExtAlgOpOp A _
        (isSemiprimaryRing_of_artinAlg R A)) ≤ 0 := by
  have _ : IsArtinianRing (TriangularExtAlg A) := isArtinianRing_triangularExtAlg R A
  have _ : IsArtinianRing (TriangularExtAlg A)ᵐᵒᵖ := isArtinianRing_triangularExtAlg_op R A
  exact le_trans
    (@ddellAlg_le_dellAlg (TriangularExtAlg A)ᵐᵒᵖ _
      (@instIsSemiprimaryRingTriangularExtAlgOpOp A _ (isSemiprimaryRing_of_artinAlg R A)))
    (dellAlg_triangularExtAlg_op_le_zero R A)

/-- For any nontrivial Artin `R`-algebra `A`, the delooping level of `(TriangularExtAlg A)ᵐᵒᵖ`
equals `0` (`dellAlg (TriangularExtAlg A)ᵐᵒᵖ = (0 : ℕ)` in `WithBot ℕ∞`). -/
theorem dellAlg_triangularExtAlg_op_eq_zero (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] [Nontrivial A] :
    @dellAlg (TriangularExtAlg A)ᵐᵒᵖ _
      (@instIsSemiprimaryRingTriangularExtAlgOpOp A _
        (isSemiprimaryRing_of_artinAlg R A)) = (0 : ℕ) := by
  obtain ⟨M₀, hM₀_max⟩ := exists_maximal_ideal_triangularExtAlg_op_op A
  have hS : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ((TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ⧸ M₀) :=
    isSimpleModule_quotient_of_isMaximal (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ M₀ hM₀_max
  let instSP := @instIsSemiprimaryRingTriangularExtAlgOpOp A _ (isSemiprimaryRing_of_artinAlg R A)
  have hge : (0 : WithBot ℕ∞) ≤ @dellAlg (TriangularExtAlg A)ᵐᵒᵖ _ instSP := by
    have h0 : (0 : WithBot ℕ∞) ≤ (@dellMod (TriangularExtAlg A)ᵐᵒᵖ _ instSP
        ((TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ⧸ M₀) _ _ : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr zero_le
    refine h0.trans (le_iSup_of_le ((TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ⧸ M₀)
      (le_iSup_of_le inferInstance (le_iSup_of_le inferInstance ?_)))
    exact le_iSup (fun _ : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ
      ((TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ⧸ M₀) ↦
      (@dellMod (TriangularExtAlg A)ᵐᵒᵖ _ instSP
        ((TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ⧸ M₀) _ _ : WithBot ℕ∞)) hS
  have heq : @dellAlg (TriangularExtAlg A)ᵐᵒᵖ _ instSP = (0 : WithBot ℕ∞) :=
    le_antisymm (dellAlg_triangularExtAlg_op_le_zero R A) hge
  exact heq.trans Nat.cast_zero.symm

/-- For any nontrivial Artin `R`-algebra `A`, the derived delooping level of
`(TriangularExtAlg A)ᵐᵒᵖ` equals `0` (`ddellAlg (TriangularExtAlg A)ᵐᵒᵖ = (0 : ℕ)` in
`WithBot ℕ∞`). -/
theorem ddellAlg_triangularExtAlg_op_eq_zero (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] [Nontrivial A] :
    @ddellAlg (TriangularExtAlg A)ᵐᵒᵖ _
      (@instIsSemiprimaryRingTriangularExtAlgOpOp A _
        (isSemiprimaryRing_of_artinAlg R A)) = (0 : ℕ) := by
  obtain ⟨M₀, hM₀_max⟩ := exists_maximal_ideal_triangularExtAlg_op_op A
  have hS : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ((TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ⧸ M₀) :=
    isSimpleModule_quotient_of_isMaximal (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ M₀ hM₀_max
  let instSP := @instIsSemiprimaryRingTriangularExtAlgOpOp A _ (isSemiprimaryRing_of_artinAlg R A)
  have hge : (0 : WithBot ℕ∞) ≤ @ddellAlg (TriangularExtAlg A)ᵐᵒᵖ _ instSP := by
    have h0 : (0 : WithBot ℕ∞) ≤ (@ddellMod (TriangularExtAlg A)ᵐᵒᵖ _ instSP
        ((TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ⧸ M₀) _ _ : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr zero_le
    refine h0.trans (le_iSup_of_le ((TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ⧸ M₀)
      (le_iSup_of_le inferInstance (le_iSup_of_le inferInstance ?_)))
    exact le_iSup (fun _ : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ
      ((TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ⧸ M₀) ↦
      (@ddellMod (TriangularExtAlg A)ᵐᵒᵖ _ instSP
        ((TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ ⧸ M₀) _ _ : WithBot ℕ∞)) hS
  have heq : @ddellAlg (TriangularExtAlg A)ᵐᵒᵖ _ instSP = (0 : WithBot ℕ∞) :=
    le_antisymm (ddellAlg_triangularExtAlg_op_le_zero R A) hge
  exact heq.trans Nat.cast_zero.symm

end KrauseLemma

end Papers.arxiv_2406_00253
