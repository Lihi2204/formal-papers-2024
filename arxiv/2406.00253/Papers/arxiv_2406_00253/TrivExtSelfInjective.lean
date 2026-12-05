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

public import Papers.arxiv_2406_00253.KrauseLemma

import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Self-Injectivity and Infinite Deloopability over `T(top A)`

This module establishes the self-injectivity and infinite deloopability properties of the trivial
extension `B = T(S̄)` (`S̄ = top A = A / rad A`) used in Lemma 3.2(1) of Ruoyu Guo's
*Symmetry of Derived Delooping Level* (`arXiv:2406.00253v2`).

## Main results

* `baer_trivExtTopAlg`, `injective_trivExtTopAlg`: `Bᵐᵒᵖ` is self-injective
  (`Module.Injective Bᵐᵒᵖ Bᵐᵒᵖ`) whenever `A` is semiprimary.
* `simple_embeds_trivExtTopAlg`: every simple right `B`-module embeds `Bᵐᵒᵖ`-linearly into `Bᵐᵒᵖ`.
* `finite_embeds_fin_trivExtTopAlg`: over an Artin `R`-algebra `A`, every finitely generated
  right `B`-module `Z` embeds `Bᵐᵒᵖ`-linearly into `Fin r → Bᵐᵒᵖ` for some `r : ℕ`.
* `exists_isStableDirectSummand_syzygy1_trivExtTopAlg`, `isInfinitelyDeloopable_trivExtTopAlg`:
  every finitely generated right `B`-module `Z` is a stable direct summand of `Ω¹_B W` for some
  `W ∈ mod B`, and hence is infinitely deloopable (`IsInfinitelyDeloopable B Z`).
* `exists_isDirectSummand_trivExtTopAlg_prod_topAlg`: every finitely generated right `B`-module
  `Z` belongs to `add(B ⊕ top B)`, i.e., is a direct summand of `(Fin r → Bᵐᵒᵖ) × (Fin s → top B)`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open MulOpposite

universe u v w

/-! ### 1. Self-Injectivity of `B = T(S̄)` via Baer's Criterion -/

section BaerTrivExt

private lemma op_triv_ext {A : Type u} [Ring A]
    {x y : TrivExtTopAlg A} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    op x = op y :=
  congr_arg op (TrivExtTopAlg.ext' h1 h2)

/-- Baer's criterion for `Bᵐᵒᵖ` where `B = T(S̄)` is the trivial square-zero extension of the
semisimple ring `S̄ = top A`. -/
theorem baer_trivExtTopAlg (A : Type u) [Ring A] [IsSemiprimaryRing A] :
    Module.Baer (TrivExtTopAlg A)ᵐᵒᵖ (TrivExtTopAlg A)ᵐᵒᵖ := by
  have hS_ss : IsSemisimpleRing (TopAlg A) := inferInstance
  have hSop_ss : IsSemisimpleRing (TopAlg A)ᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hS_ss
  have hSop_inj : Module.Injective (TopAlg A)ᵐᵒᵖ (TopAlg A)ᵐᵒᵖ :=
    Module.injective_of_isSemisimpleRing (TopAlg A)ᵐᵒᵖ (TopAlg A)ᵐᵒᵖ
  intro I g
  let Inil : Ideal (TopAlg A)ᵐᵒᵖ :=
    { carrier := { u | op (TrivExtTopAlg.inr (unop u)) ∈ I }
      add_mem' := fun {u₁ u₂} h₁ h₂ ↦ by
        change op (TrivExtTopAlg.inr (unop (u₁ + u₂))) ∈ I
        have hsum := I.add_mem h₁ h₂
        have heq : op (TrivExtTopAlg.inr (unop u₁)) + op (TrivExtTopAlg.inr (unop u₂)) =
            op (TrivExtTopAlg.inr (unop (u₁ + u₂))) := by
          rw [← op_add]
          exact op_triv_ext (by simp) (by simp)
        rwa [← heq]
      zero_mem' := by
        change op (TrivExtTopAlg.inr (unop (0 : (TopAlg A)ᵐᵒᵖ))) ∈ I
        have heq : (0 : (TrivExtTopAlg A)ᵐᵒᵖ) =
            op (TrivExtTopAlg.inr (unop (0 : (TopAlg A)ᵐᵒᵖ))) := by
          rw [← op_zero]
          exact op_triv_ext (by simp) (by simp)
        rw [← heq]
        exact I.zero_mem
      smul_mem' := fun s {u} hu ↦ by
        change op (TrivExtTopAlg.inr (unop (s • u))) ∈ I
        have hmul := I.smul_mem (op (TrivExtTopAlg.inl (unop s))) hu
        have heq : op (TrivExtTopAlg.inl (unop s)) • op (TrivExtTopAlg.inr (unop u)) =
            op (TrivExtTopAlg.inr (unop (s • u))) := by
          rw [smul_eq_mul, ← op_mul]
          exact op_triv_ext (by simp) (by simp)
        rwa [← heq] }
  let ψ : Inil →ₗ[(TopAlg A)ᵐᵒᵖ] (TopAlg A)ᵐᵒᵖ :=
    { toFun := fun u ↦ op (unop (g ⟨op (TrivExtTopAlg.inr (unop u.1)), u.2⟩)).snd
      map_add' := fun u₁ u₂ ↦ by
        have hsub : (⟨op (TrivExtTopAlg.inr (unop (u₁ + u₂).1)), (u₁ + u₂).2⟩ : I) =
            ⟨op (TrivExtTopAlg.inr (unop u₁.1)), u₁.2⟩ +
              ⟨op (TrivExtTopAlg.inr (unop u₂.1)), u₂.2⟩ := by
          apply Subtype.ext
          change op (TrivExtTopAlg.inr (unop (u₁ + u₂).1)) =
            op (TrivExtTopAlg.inr (unop u₁.1)) + op (TrivExtTopAlg.inr (unop u₂.1))
          rw [← op_add]
          exact op_triv_ext (by simp) (by simp)
        rw [hsub, map_add]
        rfl
      map_smul' := fun s u ↦ by
        rw [RingHom.id_apply]
        have hsub : (⟨op (TrivExtTopAlg.inr (unop (s • u).1)), (s • u).2⟩ : I) =
            op (TrivExtTopAlg.inl (unop s)) • ⟨op (TrivExtTopAlg.inr (unop u.1)), u.2⟩ := by
          apply Subtype.ext
          change op (TrivExtTopAlg.inr (unop (s • u).1)) =
            op (TrivExtTopAlg.inl (unop s)) * op (TrivExtTopAlg.inr (unop u.1))
          rw [← op_mul]
          exact op_triv_ext (by simp) (by simp)
        rw [hsub, map_smul]
        apply unop_injective
        change (unop (g ⟨op (TrivExtTopAlg.inr (unop u.1)), u.2⟩) *
            TrivExtTopAlg.inl (unop s)).snd =
          (unop (g ⟨op (TrivExtTopAlg.inr (unop u.1)), u.2⟩)).snd * unop s
        simp }
  obtain ⟨ψ', hψ'⟩ := Module.Injective.out Inil.subtype Subtype.val_injective ψ
  let y₁ : TopAlg A := unop (ψ' 1)
  have hy₁_nil : ∀ (c : TopAlg A) (hc : op (TrivExtTopAlg.inr c) ∈ I),
      y₁ * c = (unop (g ⟨op (TrivExtTopAlg.inr c), hc⟩)).snd := by
    intro c hc
    have h1 : ψ' (Inil.subtype ⟨op c, hc⟩) = ψ ⟨op c, hc⟩ := hψ' ⟨op c, hc⟩
    have h2 : ψ' (op c) = op c • ψ' 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have h3 : unop (op c • ψ' 1) = y₁ * c := rfl
    rw [← h3, ← h2]
    exact congr_arg unop h1
  have hy₁_fst : ∀ (x : I), y₁ * (unop x.1).fst = (unop (g x)).fst := by
    intro x
    let a : TopAlg A := (unop x.1).fst
    have hmul_eq : op (TrivExtTopAlg.inr (1 : TopAlg A)) • x.1 = op (TrivExtTopAlg.inr a) := by
      have hx_op : x.1 = op (unop x.1) := (op_unop x.1).symm
      rw [hx_op, smul_eq_mul, ← op_mul]
      exact op_triv_ext (by simp) (by simp [a])
    have ha_mem : op (TrivExtTopAlg.inr a) ∈ I := by
      rw [← hmul_eq]
      exact I.smul_mem (op (TrivExtTopAlg.inr (1 : TopAlg A))) x.2
    have hsub : (⟨op (TrivExtTopAlg.inr a), ha_mem⟩ : I) =
        op (TrivExtTopAlg.inr (1 : TopAlg A)) • x :=
      Subtype.ext hmul_eq.symm
    rw [hy₁_nil a ha_mem, hsub, map_smul]
    change (unop (g x) * TrivExtTopAlg.inr (1 : TopAlg A)).snd = (unop (g x)).fst
    simp
  let I₀ : Ideal (TopAlg A)ᵐᵒᵖ :=
    { carrier := { u | ∃ c : TopAlg A, op (TrivExtTopAlg.inl (unop u) + TrivExtTopAlg.inr c) ∈ I }
      add_mem' := fun {u₁ u₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ by
        refine ⟨c₁ + c₂, ?_⟩
        have hsum := I.add_mem h₁ h₂
        have heq : op (TrivExtTopAlg.inl (unop u₁) + TrivExtTopAlg.inr c₁) +
              op (TrivExtTopAlg.inl (unop u₂) + TrivExtTopAlg.inr c₂) =
            op (TrivExtTopAlg.inl (unop (u₁ + u₂)) + TrivExtTopAlg.inr (c₁ + c₂)) := by
          rw [← op_add]
          exact op_triv_ext (by simp) (by simp)
        rwa [← heq]
      zero_mem' := ⟨0, by
        have heq : (0 : (TrivExtTopAlg A)ᵐᵒᵖ) =
            op (TrivExtTopAlg.inl (unop (0 : (TopAlg A)ᵐᵒᵖ)) + TrivExtTopAlg.inr 0) := by
          rw [← op_zero]
          exact op_triv_ext (by simp) (by simp)
        rw [← heq]
        exact I.zero_mem⟩
      smul_mem' := fun s {u} ⟨c, h⟩ ↦ by
        refine ⟨c * unop s, ?_⟩
        have hmul := I.smul_mem (op (TrivExtTopAlg.inl (unop s))) h
        have heq : op (TrivExtTopAlg.inl (unop s)) •
              op (TrivExtTopAlg.inl (unop u) + TrivExtTopAlg.inr c) =
            op (TrivExtTopAlg.inl (unop (s • u)) + TrivExtTopAlg.inr (c * unop s)) := by
          rw [smul_eq_mul, ← op_mul]
          exact op_triv_ext (by simp) (by simp)
        rwa [← heq] }
  have hθ_indep : ∀ (a c₁ c₂ : TopAlg A)
      (h₁ : op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₁) ∈ I)
      (h₂ : op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₂) ∈ I),
      (unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₁), h₁⟩)).snd - y₁ * c₁ =
      (unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₂), h₂⟩)).snd - y₁ * c₂ := by
    intro a c₁ c₂ h₁ h₂
    have hdiff_eq : op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₁) -
          op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₂) =
        op (TrivExtTopAlg.inr (c₁ - c₂)) := by
      rw [← op_sub]
      exact op_triv_ext (by simp) (by simp)
    have hdiff_mem : op (TrivExtTopAlg.inr (c₁ - c₂)) ∈ I := by
      rw [← hdiff_eq]
      exact I.sub_mem h₁ h₂
    have hsub2 : (⟨op (TrivExtTopAlg.inr (c₁ - c₂)), hdiff_mem⟩ : I) =
        ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₁), h₁⟩ -
          ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₂), h₂⟩ :=
      Subtype.ext hdiff_eq.symm
    have hval := hy₁_nil (c₁ - c₂) hdiff_mem
    rw [hsub2, map_sub] at hval
    have hval' : y₁ * c₁ - y₁ * c₂ =
        (unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₁), h₁⟩)).snd -
        (unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₂), h₂⟩)).snd := by
      rw [← mul_sub, hval]
      rfl
    exact sub_eq_iff_eq_add.mpr (by
      calc (unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₁), h₁⟩)).snd
          = ((unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₁), h₁⟩)).snd -
              (unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₂), h₂⟩)).snd) +
            (unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₂), h₂⟩)).snd :=
            (sub_add_cancel _ _).symm
        _ = (y₁ * c₁ - y₁ * c₂) +
            (unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₂), h₂⟩)).snd := by rw [← hval']
        _ = ((unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c₂), h₂⟩)).snd - y₁ * c₂) +
            y₁ * c₁ := by abel)
  let θ : I₀ →ₗ[(TopAlg A)ᵐᵒᵖ] (TopAlg A)ᵐᵒᵖ :=
    { toFun := fun u ↦
        let c := Classical.choose u.2
        let hc := Classical.choose_spec u.2
        op ((unop (g ⟨op (TrivExtTopAlg.inl (unop u.1) + TrivExtTopAlg.inr c), hc⟩)).snd - y₁ * c)
      map_add' := fun u₁ u₂ ↦ by
        let c₁ := Classical.choose u₁.2
        let hc₁ := Classical.choose_spec u₁.2
        let c₂ := Classical.choose u₂.2
        let hc₂ := Classical.choose_spec u₂.2
        let c₁₂ := Classical.choose (u₁ + u₂).2
        let hc₁₂ := Classical.choose_spec (u₁ + u₂).2
        have hsum_eq : op (TrivExtTopAlg.inl (unop u₁.1) + TrivExtTopAlg.inr c₁) +
              op (TrivExtTopAlg.inl (unop u₂.1) + TrivExtTopAlg.inr c₂) =
            op (TrivExtTopAlg.inl (unop (u₁ + u₂).1) + TrivExtTopAlg.inr (c₁ + c₂)) := by
          rw [← op_add]
          exact op_triv_ext (by simp) (by simp)
        have hsum_mem :
            op (TrivExtTopAlg.inl (unop (u₁ + u₂).1) + TrivExtTopAlg.inr (c₁ + c₂)) ∈ I := by
          rw [← hsum_eq]
          exact I.add_mem hc₁ hc₂
        apply unop_injective
        change (unop (g ⟨op (TrivExtTopAlg.inl (unop (u₁ + u₂).1) +
            TrivExtTopAlg.inr c₁₂), hc₁₂⟩)).snd - y₁ * c₁₂ =
          ((unop (g ⟨op (TrivExtTopAlg.inl (unop u₁.1) + TrivExtTopAlg.inr c₁), hc₁⟩)).snd -
            y₁ * c₁) +
          ((unop (g ⟨op (TrivExtTopAlg.inl (unop u₂.1) + TrivExtTopAlg.inr c₂), hc₂⟩)).snd -
            y₁ * c₂)
        rw [hθ_indep (unop (u₁ + u₂).1) c₁₂ (c₁ + c₂) hc₁₂ hsum_mem]
        have hsub : (⟨op (TrivExtTopAlg.inl (unop (u₁ + u₂).1) + TrivExtTopAlg.inr (c₁ + c₂)),
            hsum_mem⟩ : I) =
            ⟨op (TrivExtTopAlg.inl (unop u₁.1) + TrivExtTopAlg.inr c₁), hc₁⟩ +
              ⟨op (TrivExtTopAlg.inl (unop u₂.1) + TrivExtTopAlg.inr c₂), hc₂⟩ :=
          Subtype.ext hsum_eq.symm
        rw [hsub, map_add, mul_add]
        change ((unop (g ⟨op (TrivExtTopAlg.inl (unop u₁.1) + TrivExtTopAlg.inr c₁), hc₁⟩)).snd +
          (unop (g ⟨op (TrivExtTopAlg.inl (unop u₂.1) + TrivExtTopAlg.inr c₂), hc₂⟩)).snd) -
          (y₁ * c₁ + y₁ * c₂) = _
        abel
      map_smul' := fun s u ↦ by
        rw [RingHom.id_apply]
        let c := Classical.choose u.2
        let hc := Classical.choose_spec u.2
        let cs := Classical.choose (s • u).2
        let hcs := Classical.choose_spec (s • u).2
        have hmul_eq : op (TrivExtTopAlg.inl (unop s)) •
              op (TrivExtTopAlg.inl (unop u.1) + TrivExtTopAlg.inr c) =
            op (TrivExtTopAlg.inl (unop (s • u).1) + TrivExtTopAlg.inr (c * unop s)) := by
          rw [smul_eq_mul, ← op_mul]
          exact op_triv_ext (by simp) (by simp)
        have hmul_mem :
            op (TrivExtTopAlg.inl (unop (s • u).1) + TrivExtTopAlg.inr (c * unop s)) ∈ I := by
          rw [← hmul_eq]
          exact I.smul_mem (op (TrivExtTopAlg.inl (unop s))) hc
        apply unop_injective
        change (unop (g ⟨op (TrivExtTopAlg.inl (unop (s • u).1) +
            TrivExtTopAlg.inr cs), hcs⟩)).snd - y₁ * cs =
          ((unop (g ⟨op (TrivExtTopAlg.inl (unop u.1) + TrivExtTopAlg.inr c), hc⟩)).snd -
            y₁ * c) * unop s
        rw [hθ_indep (unop (s • u).1) cs (c * unop s) hcs hmul_mem]
        have hsub : (⟨op (TrivExtTopAlg.inl (unop (s • u).1) + TrivExtTopAlg.inr (c * unop s)),
            hmul_mem⟩ : I) =
            op (TrivExtTopAlg.inl (unop s)) •
              ⟨op (TrivExtTopAlg.inl (unop u.1) + TrivExtTopAlg.inr c), hc⟩ :=
          Subtype.ext hmul_eq.symm
        rw [hsub, map_smul]
        change (unop (g ⟨op (TrivExtTopAlg.inl (unop u.1) + TrivExtTopAlg.inr c), hc⟩) *
            TrivExtTopAlg.inl (unop s)).snd -
          y₁ * (c * unop s) = _
        simp [mul_assoc, sub_mul] }
  obtain ⟨θ', hθ'⟩ := Module.Injective.out I₀.subtype Subtype.val_injective θ
  let y₂ : TopAlg A := unop (θ' 1)
  refine ⟨LinearMap.mulRight (TrivExtTopAlg A)ᵐᵒᵖ
    (op (TrivExtTopAlg.inl y₁ + TrivExtTopAlg.inr y₂)), fun x hx ↦ ?_⟩
  let a : TopAlg A := (unop x).fst
  let c : TopAlg A := (unop x).snd
  have hx_eq : x = op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c) := by
    rw [← op_unop x]
    exact op_triv_ext (by simp [a]) (by simp [c])
  have ha_mem : op a ∈ I₀ := ⟨c, hx_eq ▸ hx⟩
  have h1 : unop (θ' (op a)) =
      (unop (g ⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr (Classical.choose ha_mem)),
        Classical.choose_spec ha_mem⟩)).snd - y₁ * Classical.choose ha_mem :=
    congr_arg unop (hθ' ⟨op a, ha_mem⟩)
  have h1' : unop (θ' (op a)) = (unop (g ⟨x, hx⟩)).snd - y₁ * c := by
    rw [h1, hθ_indep a (Classical.choose ha_mem) c (Classical.choose_spec ha_mem) (hx_eq ▸ hx)]
    have hsubx : (⟨op (TrivExtTopAlg.inl a + TrivExtTopAlg.inr c), hx_eq ▸ hx⟩ : I) =
        ⟨x, hx⟩ :=
      Subtype.ext hx_eq.symm
    rw [hsubx]
  have h2 : θ' (op a) = op a • θ' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have hy₂_a : y₂ * a = (unop (g ⟨x, hx⟩)).snd - y₁ * c := by
    have h3 : unop (op a • θ' 1) = y₂ * a := rfl
    rw [← h3, ← h2]
    exact h1'
  have hprod_eq : LinearMap.mulRight (TrivExtTopAlg A)ᵐᵒᵖ
      (op (TrivExtTopAlg.inl y₁ + TrivExtTopAlg.inr y₂)) x =
      op ((TrivExtTopAlg.inl y₁ + TrivExtTopAlg.inr y₂) * unop x) := by
    change x * op (TrivExtTopAlg.inl y₁ + TrivExtTopAlg.inr y₂) = _
    conv_lhs => rw [← op_unop x]
    rw [← op_mul]
  rw [hprod_eq, ← op_unop (g ⟨x, hx⟩)]
  apply op_triv_ext
  · simp only [TrivExtTopAlg.mul_fst, TrivExtTopAlg.add_fst, TrivExtTopAlg.inl_fst,
      TrivExtTopAlg.inr_fst, add_zero]
    exact hy₁_fst ⟨x, hx⟩
  · simp only [TrivExtTopAlg.mul_snd, TrivExtTopAlg.add_fst, TrivExtTopAlg.inl_fst,
      TrivExtTopAlg.inr_fst, add_zero, TrivExtTopAlg.add_snd, TrivExtTopAlg.inl_snd,
      TrivExtTopAlg.inr_snd, zero_add]
    change y₁ * c + y₂ * a = (unop (g ⟨x, hx⟩)).snd
    rw [hy₂_a]
    exact add_sub_cancel _ _

/-- `Bᵐᵒᵖ` is self-injective (`Module.Injective Bᵐᵒᵖ Bᵐᵒᵖ`) for any semiprimary ring `A`. -/
theorem injective_trivExtTopAlg (A : Type u) [Ring A] [IsSemiprimaryRing A] :
    Module.Injective (TrivExtTopAlg A)ᵐᵒᵖ (TrivExtTopAlg A)ᵐᵒᵖ :=
  (baer_trivExtTopAlg A).injective

end BaerTrivExt

/-! ### 2. Embedding Finitely Generated Right `B`-Modules into Projectives -/

section InfiniteDeloopTrivExt

/-- Canonical injective `(TrivExtTopAlg A)ᵐᵒᵖ`-linear map `(TopAlg A)ᵐᵒᵖ →ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ` sending
`op s` to `op (inr s)`. -/
def topAlgOpToTrivExtOp (A : Type u) [Ring A] :
    (TopAlg A)ᵐᵒᵖ →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] (TrivExtTopAlg A)ᵐᵒᵖ where
  toFun u := op (TrivExtTopAlg.inr (unop u))
  map_add' u₁ u₂ := by
    rw [← op_add]
    exact congr_arg op (TrivExtTopAlg.ext' (by simp) rfl)
  map_smul' b u := by
    change op (TrivExtTopAlg.inr (unop u * (unop b).fst)) =
      b * op (TrivExtTopAlg.inr (unop u))
    rw [← op_unop b, ← op_mul]
    exact congr_arg op (TrivExtTopAlg.ext' (by simp) (by simp))

theorem topAlgOpToTrivExtOp_injective (A : Type u) [Ring A] :
    Function.Injective (topAlgOpToTrivExtOp A) := by
  intro u₁ u₂ h
  apply unop_injective
  have h' : TrivExtTopAlg.inr (unop u₁) = TrivExtTopAlg.inr (unop u₂) := congr_arg unop h
  exact congr_arg TrivExtTopAlg.snd h'

/-- Every simple right `B`-module `S` embeds `Bᵐᵒᵖ`-linearly into `Bᵐᵒᵖ`. -/
theorem simple_embeds_trivExtTopAlg (A : Type u) [Ring A] [IsSemiprimaryRing A]
    (S : Type v) [AddCommGroup S] [Module (TrivExtTopAlg A)ᵐᵒᵖ S]
    [IsSimpleModule (TrivExtTopAlg A)ᵐᵒᵖ S] :
    ∃ ι : S →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] (TrivExtTopAlg A)ᵐᵒᵖ, Function.Injective ι := by
  have hS_nontriv : Nontrivial S := IsSimpleModule.nontrivial (TrivExtTopAlg A)ᵐᵒᵖ S
  have hnil : ∀ (c : TopAlg A) (s : S),
      op (TrivExtTopAlg.inr c : TrivExtTopAlg A) • s = 0 := by
    intro c s
    by_contra hne
    let b_c : (TrivExtTopAlg A)ᵐᵒᵖ := op (TrivExtTopAlg.inr c : TrivExtTopAlg A)
    let M : Submodule (TrivExtTopAlg A)ᵐᵒᵖ S :=
      Submodule.span (TrivExtTopAlg A)ᵐᵒᵖ {b_c • s}
    have hM_ne : M ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨b_c • s, Submodule.subset_span rfl, hne⟩
    have hM_top : M = ⊤ := (eq_bot_or_eq_top M).resolve_left hM_ne
    have hs_mem : s ∈ M := hM_top ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hs_mem
    rcases hs_mem with ⟨b, hb⟩
    have hsq2 : (b * b_c) * (b * b_c) = 0 := by
      change (b * op (TrivExtTopAlg.inr c : TrivExtTopAlg A)) *
        (b * op (TrivExtTopAlg.inr c : TrivExtTopAlg A)) = 0
      rw [← op_unop b, ← op_mul, ← op_mul, ← op_zero]
      exact congr_arg op (TrivExtTopAlg.ext' (by simp) (by simp))
    have hcontra : s = 0 := by
      calc s = b • (b_c • s) := hb.symm
        _ = (b * b_c) • s := (mul_smul _ _ _).symm
        _ = (b * b_c) • (b • (b_c • s)) := by
          congr 1
          exact hb.symm
        _ = ((b * b_c) * b) • (b_c • s) := (mul_smul _ _ _).symm
        _ = ((b * b_c) * (b * b_c)) • s := by rw [← mul_smul, ← mul_assoc]
        _ = (0 : (TrivExtTopAlg A)ᵐᵒᵖ) • s := by rw [hsq2]
        _ = 0 := zero_smul _ _
    exact hne (by rw [hcontra, smul_zero])
  let smulSop : (TopAlg A)ᵐᵒᵖ → S → S := fun u x ↦ op (TrivExtTopAlg.inl (unop u)) • x
  let modSop : Module (TopAlg A)ᵐᵒᵖ S :=
    { smul := smulSop
      one_smul := fun x ↦ by
        change smulSop 1 x = x
        dsimp only [smulSop]
        have h1 : op (TrivExtTopAlg.inl (unop (1 : (TopAlg A)ᵐᵒᵖ))) =
            (1 : (TrivExtTopAlg A)ᵐᵒᵖ) :=
          op_triv_ext (by simp) (by simp)
        rw [h1, one_smul]
      mul_smul := fun u₁ u₂ x ↦ by
        change smulSop (u₁ * u₂) x = smulSop u₁ (smulSop u₂ x)
        dsimp only [smulSop]
        have hm : op (TrivExtTopAlg.inl (unop (u₁ * u₂))) =
            op (TrivExtTopAlg.inl (unop u₁)) * op (TrivExtTopAlg.inl (unop u₂)) := by
          rw [← op_mul]
          exact op_triv_ext (by simp) (by simp)
        rw [hm, mul_smul]
      smul_zero := fun u ↦ smul_zero _
      smul_add := fun u x₁ x₂ ↦ smul_add _ _ _
      add_smul := fun u₁ u₂ x ↦ by
        change smulSop (u₁ + u₂) x = smulSop u₁ x + smulSop u₂ x
        dsimp only [smulSop]
        have ha : op (TrivExtTopAlg.inl (unop (u₁ + u₂))) =
            op (TrivExtTopAlg.inl (unop u₁)) + op (TrivExtTopAlg.inl (unop u₂)) := by
          rw [← op_add]
          exact op_triv_ext (by simp) (by simp)
        rw [ha, add_smul]
      zero_smul := fun x ↦ by
        change smulSop 0 x = 0
        dsimp only [smulSop]
        have hz : op (TrivExtTopAlg.inl (unop (0 : (TopAlg A)ᵐᵒᵖ))) =
            (0 : (TrivExtTopAlg A)ᵐᵒᵖ) := by
          rw [← op_zero]
          exact op_triv_ext (by simp) (by simp)
        rw [hz, zero_smul] }
  let _ : Module (TopAlg A)ᵐᵒᵖ S := modSop
  have hS_simple_Sbar : IsSimpleModule (TopAlg A)ᵐᵒᵖ S := by
    have _ : IsSimpleOrder (Submodule (TopAlg A)ᵐᵒᵖ S) := by
      refine ⟨fun N ↦ ?_⟩
      let N' : Submodule (TrivExtTopAlg A)ᵐᵒᵖ S :=
        { carrier := N
          add_mem' := N.add_mem'
          zero_mem' := N.zero_mem'
          smul_mem' := fun b {x} hx ↦ by
            have hb_eq : b = op (TrivExtTopAlg.inl (unop b).fst) +
                op (TrivExtTopAlg.inr (unop b).snd) := by
              rw [← op_add, ← op_unop b]
              exact op_triv_ext (by simp) (by simp)
            rw [hb_eq, add_smul, hnil (unop b).snd x, add_zero]
            have hmem := N.smul_mem (op (unop b).fst) hx
            exact hmem }
      rcases eq_bot_or_eq_top N' with hbot | htop
      · left; ext x; exact SetLike.ext_iff.mp hbot x
      · right; ext x; exact SetLike.ext_iff.mp htop x
    exact ⟨⟩
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  let φ : (TopAlg A)ᵐᵒᵖ →ₗ[(TopAlg A)ᵐᵒᵖ] S := LinearMap.toSpanSingleton (TopAlg A)ᵐᵒᵖ S s₀
  have hφ_surj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left ?_
    change LinearMap.range φ ≠ ⊥
    rw [Submodule.ne_bot_iff]
    refine ⟨s₀, ⟨1, ?_⟩, hs₀⟩
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  have hSbarop_ss : IsSemisimpleRing (TopAlg A)ᵐᵒᵖ :=
    isSemisimpleRing_mulOpposite_iff.mpr inferInstance
  have hS_proj : Module.Projective (TopAlg A)ᵐᵒᵖ S :=
    Module.projective_of_isSemisimpleRing (TopAlg A)ᵐᵒᵖ S
  obtain ⟨sec, hsec⟩ := @LinearMap.exists_rightInverse_of_surjective
    (M := (TopAlg A)ᵐᵒᵖ) (P := S) _ _ _ _ _ _ hS_proj φ (LinearMap.range_eq_top.mpr hφ_surj)
  let secB : S →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] (TopAlg A)ᵐᵒᵖ :=
    { toFun := sec
      map_add' := sec.map_add
      map_smul' := fun b s ↦ by
        rw [RingHom.id_apply]
        have hb_eq : b = op (TrivExtTopAlg.inl (unop b).fst) +
            op (TrivExtTopAlg.inr (unop b).snd) := by
          rw [← op_add, ← op_unop b]
          exact op_triv_ext (by simp) (by simp)
        calc sec (b • s) = sec ((op (TrivExtTopAlg.inl (unop b).fst) +
                op (TrivExtTopAlg.inr (unop b).snd)) • s) := by rw [← hb_eq]
          _ = sec (op (TrivExtTopAlg.inl (unop b).fst) • s) := by
            rw [add_smul, hnil (unop b).snd s, add_zero]
          _ = sec (op (unop b).fst • s) := rfl
          _ = op (unop b).fst • sec s := sec.map_smul (op (unop b).fst) s
          _ = b • sec s := rfl }
  have hsec_inj : Function.Injective secB := by
    intro s₁ s₂ h
    calc s₁ = φ (sec s₁) := (LinearMap.congr_fun hsec s₁).symm
      _ = φ (sec s₂) := congr_arg φ h
      _ = s₂ := LinearMap.congr_fun hsec s₂
  exact ⟨(topAlgOpToTrivExtOp A).comp secB, (topAlgOpToTrivExtOp_injective A).comp hsec_inj⟩

/-- `B = T(top A)` is an Artinian ring whenever `A` is an Artin `R`-algebra. -/
theorem isArtinianRing_trivExtTopAlg (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    IsArtinianRing (TrivExtTopAlg A) := by
  have _ : IsArtinianRing (TriangularExtAlg A) := isArtinianRing_triangularExtAlg R A
  let πB : (TriangularExtAlg A) →+* (TrivExtTopAlg A) :=
    { toFun := fun r ↦ r.snd
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let _ : Module (TriangularExtAlg A) (TrivExtTopAlg A) := Module.compHom (TrivExtTopAlg A) πB
  have _ : IsScalarTower (TriangularExtAlg A) (TrivExtTopAlg A) (TrivExtTopAlg A) :=
    ⟨fun r b z ↦ by
      change (r.snd * b) * z = r.snd * (b * z)
      exact mul_assoc _ _ _⟩
  have hfin : Module.Finite (TriangularExtAlg A) (TrivExtTopAlg A) :=
    ⟨⟨{1}, by
      rw [eq_top_iff]
      intro x _
      rw [Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨⟨0, 0, x⟩, by change x * 1 = x; exact mul_one x⟩⟩⟩
  exact ⟨(isArtinian_of_tower (TriangularExtAlg A) (S := TrivExtTopAlg A)
    isArtinian_of_fg_of_artinian').apply⟩

/-- `Bᵐᵒᵖ` is an Artinian ring whenever `A` is an Artin `R`-algebra. -/
theorem isArtinianRing_trivExtTopAlg_op (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    IsArtinianRing (TrivExtTopAlg A)ᵐᵒᵖ := by
  have _ : IsArtinianRing (TriangularExtAlg A)ᵐᵒᵖ := isArtinianRing_triangularExtAlg_op R A
  let πB : (TriangularExtAlg A)ᵐᵒᵖ →+* (TrivExtTopAlg A)ᵐᵒᵖ :=
    { toFun := fun r ↦ op (unop r).snd
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let _ : Module (TriangularExtAlg A)ᵐᵒᵖ (TrivExtTopAlg A)ᵐᵒᵖ :=
    Module.compHom (TrivExtTopAlg A)ᵐᵒᵖ πB
  have _ : IsScalarTower (TriangularExtAlg A)ᵐᵒᵖ (TrivExtTopAlg A)ᵐᵒᵖ
      (TrivExtTopAlg A)ᵐᵒᵖ :=
    ⟨fun r b z ↦ by
      change (op (unop r).snd * b) * z = op (unop r).snd * (b * z)
      exact mul_assoc _ _ _⟩
  have hfin : Module.Finite (TriangularExtAlg A)ᵐᵒᵖ (TrivExtTopAlg A)ᵐᵒᵖ :=
    ⟨⟨{1}, by
      rw [eq_top_iff]
      intro x _
      rw [Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨op ⟨0, 0, unop x⟩, by change x * 1 = x; exact mul_one x⟩⟩⟩
  exact ⟨(isArtinian_of_tower (TriangularExtAlg A)ᵐᵒᵖ (S := (TrivExtTopAlg A)ᵐᵒᵖ)
    isArtinian_of_fg_of_artinian').apply⟩

/-- Over an Artin `R`-algebra `A`, every finitely generated right `B`-module `Z` embeds
`Bᵐᵒᵖ`-linearly into a finite free module `Fin r → Bᵐᵒᵖ`. -/
theorem finite_embeds_fin_trivExtTopAlg (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (Z : Type w) [AddCommGroup Z] [Module (TrivExtTopAlg A)ᵐᵒᵖ Z]
    [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Z] :
    ∃ (r : ℕ) (ι : Z →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] (Fin r → (TrivExtTopAlg A)ᵐᵒᵖ)),
      Function.Injective ι := by
  let B := TrivExtTopAlg A
  have hA_sp : IsSemiprimaryRing A := isSemiprimaryRing_of_artinAlg R A
  have hB_inj : Module.Injective Bᵐᵒᵖ Bᵐᵒᵖ := injective_trivExtTopAlg A
  have _ : IsArtinianRing Bᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
  rcases exists_finite_model_linearEquiv Bᵐᵒᵖ Z with ⟨Z₀, _, _, hZ₀_fin, ⟨eZ⟩⟩
  have hZ_fl : IsFiniteLength Bᵐᵒᵖ Z₀ := TauCeti.isFiniteLength_of_finite Bᵐᵒᵖ Z₀
  have hlen_lt_top : Module.length Bᵐᵒᵖ Z₀ ≠ ⊤ := Module.length_ne_top_iff.mpr hZ_fl
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hlen_lt_top
  have hmain : ∀ (m : ℕ) (M : Type u) [AddCommGroup M] [Module Bᵐᵒᵖ M],
      IsFiniteLength Bᵐᵒᵖ M → Module.length Bᵐᵒᵖ M ≤ m →
      ∃ (r : ℕ) (ι : M →ₗ[Bᵐᵒᵖ] (Fin r → Bᵐᵒᵖ)), Function.Injective ι := by
    intro m
    induction m with
    | zero =>
      intro M _ _ _ hlen
      have hlen0 : Module.length Bᵐᵒᵖ M = 0 := nonpos_iff_eq_zero.mp hlen
      have hsub : Subsingleton M := Module.length_eq_zero_iff.mp hlen0
      exact ⟨0, 0, fun x y _ ↦ Subsingleton.elim x y⟩
    | succ m ih =>
      intro M _ _ hM_fl hlen
      have _ : IsArtinian Bᵐᵒᵖ M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM_fl).2
      by_cases hsub : Subsingleton M
      · exact ⟨0, 0, fun x y _ ↦ Subsingleton.elim x y⟩
      · have hne_bot : (⊤ : Submodule Bᵐᵒᵖ M) ≠ ⊥ := by
          intro htop
          apply hsub
          refine ⟨fun x y ↦ ?_⟩
          have hx : x ∈ (⊥ : Submodule Bᵐᵒᵖ M) := htop ▸ Submodule.mem_top
          have hy : y ∈ (⊥ : Submodule Bᵐᵒᵖ M) := htop ▸ Submodule.mem_top
          rw [Submodule.mem_bot] at hx hy
          exact hx.trans hy.symm
        let Sset : Set (Submodule Bᵐᵒᵖ M) := { L | L ≠ ⊥ }
        have hSset_ne : Sset.Nonempty := ⟨⊤, hne_bot⟩
        let S : Submodule Bᵐᵒᵖ M := WellFounded.min wellFounded_lt Sset hSset_ne
        have hS_ne : S ≠ ⊥ := WellFounded.min_mem wellFounded_lt Sset hSset_ne
        have hS_simple : IsSimpleModule Bᵐᵒᵖ S := by
          obtain ⟨s_ne, hs_ne_mem, hs_ne0⟩ := (Submodule.ne_bot_iff S).mp hS_ne
          have hS_nontriv : Nontrivial S :=
            ⟨⟨⟨s_ne, hs_ne_mem⟩, 0, fun h ↦ hs_ne0 (congr_arg Subtype.val h)⟩⟩
          rw [isSimpleModule_iff]
          refine ⟨fun K ↦ ?_⟩
          let K' : Submodule Bᵐᵒᵖ M := K.map S.subtype
          by_cases hK' : K' = ⊥
          · left
            ext ⟨x, hx⟩
            refine ⟨fun hxK ↦ ?_, fun hx0 ↦ ?_⟩
            · have hx_mem : x ∈ K' := Submodule.mem_map.mpr ⟨⟨x, hx⟩, hxK, rfl⟩
              rw [hK', Submodule.mem_bot] at hx_mem
              rw [Submodule.mem_bot]
              exact Subtype.ext hx_mem
            · rw [Submodule.mem_bot] at hx0
              rw [hx0]
              exact K.zero_mem
          · right
            have hle : K' ≤ S := Submodule.map_subtype_le S K
            have heq : K' = S := eq_of_le_of_not_lt hle
              (fun hlt ↦ WellFounded.not_lt_min wellFounded_lt Sset hK' hlt)
            ext ⟨x, hx⟩
            refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
            have hxK' : x ∈ K' := heq.symm ▸ hx
            rcases Submodule.mem_map.mp hxK' with ⟨y, hyK, hyx⟩
            have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
            exact hy_eq ▸ hyK
        obtain ⟨ιS, hιS_inj⟩ := simple_embeds_trivExtTopAlg A S
        obtain ⟨gExt, hgExt⟩ := Module.Injective.out S.subtype Subtype.val_injective ιS
        have hadd := Module.length_eq_add_of_exact S.subtype S.mkQ
          (Submodule.subtype_injective S) (Submodule.mkQ_surjective S)
          (LinearMap.exact_subtype_mkQ S)
        have hlenS : Module.length Bᵐᵒᵖ S = 1 := Module.length_eq_one_iff.mpr hS_simple
        rw [hlenS] at hadd
        have hlenQ : Module.length Bᵐᵒᵖ (M ⧸ S) ≤ m := by
          rw [hadd] at hlen
          cases hq : Module.length Bᵐᵒᵖ (M ⧸ S) with
          | top => simp [hq] at hlen
          | coe k =>
            simp only [hq] at hlen ⊢
            exact WithTop.coe_le_coe.mpr (by
              have hk : 1 + k ≤ m + 1 := WithTop.coe_le_coe.mp hlen
              omega)
        have hQ_fl : IsFiniteLength Bᵐᵒᵖ (M ⧸ S) :=
          IsFiniteLength.of_surjective (f := S.mkQ) hM_fl (Submodule.mkQ_surjective S)
        obtain ⟨r, ιQ, hιQ_inj⟩ := ih (M ⧸ S) hQ_fl hlenQ
        let eFin : (Bᵐᵒᵖ × (Fin r → Bᵐᵒᵖ)) ≃ₗ[Bᵐᵒᵖ] (Fin (r + 1) → Bᵐᵒᵖ) :=
          { toFun := fun p ↦ Fin.cons p.1 p.2
            invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
            left_inv := fun ⟨a, v⟩ ↦ by ext <;> rfl
            right_inv := fun f ↦ by
              ext i
              refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
            map_add' := fun p₁ p₂ ↦ by
              ext i
              refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
            map_smul' := fun r' p ↦ by
              ext i
              refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl }
        let φ : M →ₗ[Bᵐᵒᵖ] (Fin (r + 1) → Bᵐᵒᵖ) :=
          eFin.toLinearMap.comp (gExt.prod (ιQ.comp S.mkQ))
        refine ⟨r + 1, φ, fun x₁ x₂ h ↦ ?_⟩
        have hp : gExt.prod (ιQ.comp S.mkQ) x₁ = gExt.prod (ιQ.comp S.mkQ) x₂ :=
          eFin.injective h
        have hq : S.mkQ x₁ = S.mkQ x₂ := hιQ_inj (congr_arg Prod.snd hp)
        have hdiff_mem : x₁ - x₂ ∈ S := (Submodule.Quotient.eq S).mp hq
        have hg_diff : gExt (x₁ - x₂) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congr_arg Prod.fst hp
        have hι_diff : ιS ⟨x₁ - x₂, hdiff_mem⟩ = 0 := by
          rw [← hgExt ⟨x₁ - x₂, hdiff_mem⟩]
          exact hg_diff
        have hsub0 : (⟨x₁ - x₂, hdiff_mem⟩ : S) = 0 :=
          hιS_inj (hι_diff.trans (map_zero ιS).symm)
        exact sub_eq_zero.mp (congr_arg Subtype.val hsub0)
  obtain ⟨r, ι₀, hι₀⟩ := hmain n Z₀ hZ_fl (hn ▸ le_rfl)
  exact ⟨r, ι₀.comp eZ.toLinearMap, hι₀.comp eZ.injective⟩

/-- Every finitely generated right `B`-module `Z` is a stable direct summand of `Ω¹_B W` for some
finitely generated right `B`-module `W`. -/
theorem exists_isStableDirectSummand_syzygy1_trivExtTopAlg
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (Z : Type w) [AddCommGroup Z] [Module (TrivExtTopAlg A)ᵐᵒᵖ Z]
    [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Z] :
    have _ : IsArtinianRing (TrivExtTopAlg A)ᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module (TrivExtTopAlg A)ᵐᵒᵖ W)
      (_ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ W),
      IsStableDirectSummand (TrivExtTopAlg A)ᵐᵒᵖ Z (syzygy1 (TrivExtTopAlg A)ᵐᵒᵖ W) := by
  let B := TrivExtTopAlg A
  have _ : IsArtinianRing (TrivExtTopAlg A)ᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
  have _ : IsArtinianRing Bᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
  obtain ⟨r, ι, hι_inj⟩ := finite_embeds_fin_trivExtTopAlg R A Z
  let F := Fin r → Bᵐᵒᵖ
  let Q := F ⧸ LinearMap.range ι
  have hfinTop : Module.Finite Bᵐᵒᵖ (⊤ : Submodule Bᵐᵒᵖ Q) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hfinQ : Module.Finite Bᵐᵒᵖ Q := Module.Finite.equiv Submodule.topEquiv
  have hker_eq : LinearMap.ker (LinearMap.range ι).mkQ = LinearMap.range ι :=
    Submodule.ker_mkQ _
  have eKer : LinearMap.ker (LinearMap.range ι).mkQ ≃ₗ[Bᵐᵒᵖ] Z :=
    (LinearEquiv.ofEq _ _ hker_eq).trans (LinearEquiv.ofInjective ι hι_inj).symm
  have hPcov_proj : Module.Projective Bᵐᵒᵖ (projCoverMod Bᵐᵒᵖ Q) :=
    (isProjectiveCover_projCoverMap Bᵐᵒᵖ Q).projective
  have hrange_eq : LinearMap.range (projCoverMap Bᵐᵒᵖ Q) =
      LinearMap.range (LinearMap.range ι).mkQ := by
    rw [LinearMap.range_eq_top.mpr (isProjectiveCover_projCoverMap Bᵐᵒᵖ Q).surjective,
      LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
  obtain ⟨θ, hθ⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp hrange_eq
  have hθ_apply : ∀ u, projCoverMap Bᵐᵒᵖ Q u.1 = (LinearMap.range ι).mkQ (θ u).2 := fun u ↦
    LinearMap.congr_fun hθ u
  let eKers : (syzygy1 Bᵐᵒᵖ Q × F) ≃ₗ[Bᵐᵒᵖ]
      (projCoverMod Bᵐᵒᵖ Q × LinearMap.ker (LinearMap.range ι).mkQ) :=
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
      map_smul' := fun r' p ↦ by
        have h := θ.map_smul r' (p.1.1, p.2)
        apply Prod.ext
        · change (θ (r' • p.1.1, r' • p.2)).1 = (r' • θ (p.1.1, p.2)).1
          exact congr_arg Prod.fst h
        · apply Subtype.ext
          change (θ (r' • p.1.1, r' • p.2)).2 = (r' • θ (p.1.1, p.2)).2
          exact congr_arg Prod.snd h }
  have hKer_ds : IsDirectSummand Bᵐᵒᵖ (LinearMap.ker (LinearMap.range ι).mkQ)
      (syzygy1 Bᵐᵒᵖ Q × F) :=
    (IsDirectSummand.inr_prod Bᵐᵒᵖ (projCoverMod Bᵐᵒᵖ Q)
      (LinearMap.ker (LinearMap.range ι).mkQ)).of_linearEquiv_right eKers.symm
  refine ⟨Q, inferInstance, inferInstance, hfinQ, F, inferInstance, inferInstance,
    inferInstance, inferInstance, hKer_ds.of_linearEquiv_left eKer.symm⟩

/-- Taking `Ω¹` preserves `IsStableDirectSummand` over a semiprimary ring. -/
theorem IsStableDirectSummand.map_syzygy1 {S : Type u} [Ring S] [IsSemiprimaryRing S]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (h : IsStableDirectSummand S M N) :
    IsStableDirectSummand S (syzygy1 S M) (syzygy1 S N) := by
  rcases h with ⟨P, _, _, hP_fin, hP_proj, hsum⟩
  rcases hsum.exists_prod_linearEquiv with ⟨K, ⟨eK⟩⟩
  obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S eK
  obtain ⟨eprodMK⟩ := syzygy1_prod_nonempty_linearEquiv S M K
  obtain ⟨eprod⟩ := syzygy1_prod_nonempty_linearEquiv S N P
  have hsum' : IsStableDirectSummand S (syzygy1 S M) (syzygy1 S N × syzygy1 S P) :=
    ((IsDirectSummand.inl_prod S (syzygy1 S M) (syzygy1 S K)).of_linearEquiv_right
      (eprodMK.symm.trans (e1.symm.trans eprod))).isStableDirectSummand
  have hPcov_fin : Module.Finite S (projCoverMod S P) := instModuleFiniteProjCoverMod S P
  have hsyzP_ds : IsDirectSummand S (syzygy1 S P) (projCoverMod S P) := by
    have hcov_top : LinearMap.range (projCoverMap S P) = ⊤ :=
      LinearMap.range_eq_top.mpr (isProjectiveCover_projCoverMap S P).surjective
    obtain ⟨sec, hsec⟩ := @LinearMap.exists_rightInverse_of_surjective
      (M := projCoverMod S P) (P := P) _ _ _ _ _ _ hP_proj (projCoverMap S P) hcov_top
    let r : projCoverMod S P →ₗ[S] syzygy1 S P :=
      (LinearMap.id - sec.comp (projCoverMap S P)).codRestrict
        (LinearMap.ker (projCoverMap S P)) fun x ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
          map_sub]
        have hsec_apply : projCoverMap S P (sec (projCoverMap S P x)) = projCoverMap S P x :=
          LinearMap.congr_fun hsec ((projCoverMap S P) x)
        rw [hsec_apply, sub_self]
    refine ⟨syzygy1Subtype S P, r, ?_⟩
    ext x
    apply Subtype.ext
    change x.1 - sec ((projCoverMap S P) x.1) = x.1
    rw [LinearMap.mem_ker.mp x.2, map_zero, sub_zero]
  have hsyzP_proj : Module.Projective S (syzygy1 S P) := by
    obtain ⟨K', ⟨eK'⟩⟩ := hsyzP_ds.exists_prod_linearEquiv
    have _ : Module.Projective S (syzygy1 S P × K') := Module.Projective.of_equiv eK'
    exact Module.Projective.of_split (LinearMap.inl S (syzygy1 S P) K')
      (LinearMap.fst S (syzygy1 S P) K') rfl
  have hsyzP_fin : Module.Finite S (syzygy1 S P) := by
    obtain ⟨K', ⟨eK'⟩⟩ := hsyzP_ds.exists_prod_linearEquiv
    have _ : Module.Finite S (syzygy1 S P × K') := Module.Finite.equiv eK'
    exact Module.Finite.of_surjective (LinearMap.fst S (syzygy1 S P) K') Prod.fst_surjective
  have hsyzP_st : IsStableDirectSummand S (syzygy1 S P) (PUnit.{u + 1}) :=
    IsStableDirectSummand.of_projective S (syzygy1 S P) (PUnit.{u + 1})
  rcases hsum' with ⟨Q₁, _, _, hQ₁_fin, hQ₁_proj, hd1⟩
  rcases hsyzP_st with ⟨Q₂, _, _, hQ₂_fin, hQ₂_proj, hd2⟩
  refine ⟨Q₂ × Q₁, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have hstep1 : IsDirectSummand S ((syzygy1 S N × syzygy1 S P) × Q₁)
      ((syzygy1 S N × (PUnit.{u + 1} × Q₂)) × Q₁) :=
    ((IsDirectSummand.refl S (syzygy1 S N)).prodMap hd2).prodMap (IsDirectSummand.refl S Q₁)
  let eShuffle : ((syzygy1 S N × (PUnit.{u + 1} × Q₂)) × Q₁) ≃ₗ[S]
      (syzygy1 S N × (Q₂ × Q₁)) :=
    { toFun := fun x ↦ (x.1.1, (x.1.2.2, x.2))
      invFun := fun y ↦ ((y.1, (PUnit.unit, y.2.1)), y.2.2)
      left_inv := fun ⟨⟨a, ⟨⟨⟩, b⟩⟩, c⟩ ↦ rfl
      right_inv := fun ⟨a, ⟨b, c⟩⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (hd1.trans hstep1).of_linearEquiv_right eShuffle

/-- Taking `Ωⁿ` preserves `IsStableDirectSummand` over a semiprimary ring. -/
theorem IsStableDirectSummand.map_syzygy {S : Type u} [Ring S] [IsSemiprimaryRing S]
    (n : ℕ) {M : Type v} {N : Type w} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (h : IsStableDirectSummand S M N) :
    IsStableDirectSummand S (syzygy S n M) (syzygy S n N) := by
  induction n with
  | zero =>
    exact (h.of_linearEquiv_left (syzygyZeroEquiv S M)).of_linearEquiv_right
      (syzygyZeroEquiv S N).symm
  | succ n ih =>
    exact (ih.map_syzygy1.of_linearEquiv_left (syzygySuccEquiv S n M)).of_linearEquiv_right
      (syzygySuccEquiv S n N).symm

/-- Every finitely generated right `B`-module `Z` (`B = T(top A)`) is infinitely deloopable
(`k-dell_B Z = 0` for all `k ≥ 1`). -/
theorem isInfinitelyDeloopable_trivExtTopAlg
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (Z : Type w) [AddCommGroup Z] [Module (TrivExtTopAlg A)ᵐᵒᵖ Z]
    [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Z] :
    have _ : IsArtinianRing (TrivExtTopAlg A) := isArtinianRing_trivExtTopAlg R A
    have _ : IsArtinianRing (TrivExtTopAlg A)ᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
    IsInfinitelyDeloopable (TrivExtTopAlg A) Z := by
  intro _ _
  let B := TrivExtTopAlg A
  have _ : IsArtinianRing (TrivExtTopAlg A) := isArtinianRing_trivExtTopAlg R A
  have _ : IsArtinianRing (TrivExtTopAlg A)ᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
  have _ : IsArtinianRing B := isArtinianRing_trivExtTopAlg R A
  have _ : IsArtinianRing Bᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
  rcases exists_finite_model_linearEquiv Bᵐᵒᵖ Z with ⟨Z₀, _, _, hZ₀_fin, ⟨eZ⟩⟩
  have hstep : ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M],
      ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module Bᵐᵒᵖ W) (_ : Module.Finite Bᵐᵒᵖ W),
        IsStableDirectSummand Bᵐᵒᵖ M (syzygy Bᵐᵒᵖ k W) := by
    intro k
    induction k with
    | zero =>
      intro M _ _ _
      exact ⟨M, inferInstance, inferInstance, inferInstance,
        (IsDirectSummand.refl Bᵐᵒᵖ M).isStableDirectSummand.of_linearEquiv_right
          (syzygyZeroEquiv Bᵐᵒᵖ M).symm⟩
    | succ k ih =>
      intro M _ _ _
      obtain ⟨W₁, _, _, _, hM_W₁⟩ := exists_isStableDirectSummand_syzygy1_trivExtTopAlg R A M
      obtain ⟨W, _, _, _, hW₁_W⟩ := ih W₁
      obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv Bᵐᵒᵖ (syzygyZeroEquiv Bᵐᵒᵖ W₁)
      have e1' : syzygy Bᵐᵒᵖ 1 W₁ ≃ₗ[Bᵐᵒᵖ] syzygy1 Bᵐᵒᵖ W₁ := (syzygySuccEquiv Bᵐᵒᵖ 0 W₁).trans e1
      have hM_syz1 : IsStableDirectSummand Bᵐᵒᵖ M (syzygy Bᵐᵒᵖ 1 W₁) :=
        hM_W₁.of_linearEquiv_right e1'.symm
      have hW₁_syz1 : IsStableDirectSummand Bᵐᵒᵖ (syzygy Bᵐᵒᵖ 1 W₁)
          (syzygy Bᵐᵒᵖ 1 (syzygy Bᵐᵒᵖ k W)) :=
        hW₁_W.map_syzygy 1
      obtain ⟨eadd⟩ := syzygy_add_nonempty_linearEquiv Bᵐᵒᵖ 1 k W
      have hW₁_syz : IsStableDirectSummand Bᵐᵒᵖ (syzygy Bᵐᵒᵖ 1 W₁) (syzygy Bᵐᵒᵖ (k + 1) W) :=
        (hW₁_syz1.of_linearEquiv_right eadd.symm).of_linearEquiv_right
          (syzygyEquivOfEq Bᵐᵒᵖ (Nat.add_comm 1 k) W)
      exact ⟨W, inferInstance, inferInstance, inferInstance, hM_syz1.trans hW₁_syz⟩
  intro k _
  rw [← nonpos_iff_eq_zero]
  obtain ⟨W, _, _, _, hZ⟩ := hstep k Z₀
  rw [kdellMod_eq_of_linearEquiv B k eZ]
  exact kdellMod_le_of_exists B W
    ((hZ.of_linearEquiv_left (syzygyZeroEquiv Bᵐᵒᵖ Z₀)).of_linearEquiv_right
      (syzygyEquivOfEq Bᵐᵒᵖ (Nat.zero_add k).symm W))

end InfiniteDeloopTrivExt

/-! ### 3. Membership `Z ∈ add(B ⊕ top B)` for Finitely Generated Right `B`-Modules -/

section AddBTopB

private lemma trivExtTopAlg_inr_one_op_comm {A : Type u} [Ring A]
    (b : (TrivExtTopAlg A)ᵐᵒᵖ) :
    op (TrivExtTopAlg.inr (1 : TopAlg A)) * b =
      b * op (TrivExtTopAlg.inr (1 : TopAlg A)) := by
  apply unop_injective
  apply TrivExtTopAlg.ext' <;> simp

private lemma trivExtTopAlg_inr_one_op_sq {A : Type u} [Ring A] :
    (op (TrivExtTopAlg.inr (1 : TopAlg A)) : (TrivExtTopAlg A)ᵐᵒᵖ) *
      op (TrivExtTopAlg.inr (1 : TopAlg A)) = 0 := by
  apply unop_injective
  apply TrivExtTopAlg.ext' <;> simp

private lemma trivExtTopAlg_op_decomp {A : Type u} [Ring A] (b : (TrivExtTopAlg A)ᵐᵒᵖ) :
    b = op (TrivExtTopAlg.inl (unop b).fst) +
      op (TrivExtTopAlg.inl (unop b).snd) * op (TrivExtTopAlg.inr (1 : TopAlg A)) := by
  apply unop_injective
  apply TrivExtTopAlg.ext' <;> simp

private structure KilledSopMod (A : Type u) (M : Type u) where
  ofVal ::
  val : M

private instance instAddCommGroupKilledSopMod (A : Type u) (M : Type u) [AddCommGroup M] :
    AddCommGroup (KilledSopMod A M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := congr_arg KilledSopMod.ofVal (add_assoc _ _ _)
  zero_add _ := congr_arg KilledSopMod.ofVal (zero_add _)
  add_zero _ := congr_arg KilledSopMod.ofVal (add_zero _)
  nsmul_zero _ := congr_arg KilledSopMod.ofVal (zero_nsmul _)
  nsmul_succ _ _ := congr_arg KilledSopMod.ofVal (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congr_arg KilledSopMod.ofVal (sub_eq_add_neg _ _)
  zsmul_zero' _ := congr_arg KilledSopMod.ofVal (zero_zsmul _)
  zsmul_succ' _ _ := congr_arg KilledSopMod.ofVal (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congr_arg KilledSopMod.ofVal (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congr_arg KilledSopMod.ofVal (neg_add_cancel _)
  add_comm _ _ := congr_arg KilledSopMod.ofVal (add_comm _ _)

private instance instModuleKilledSopMod (A : Type u) [Ring A] (M : Type u)
    [AddCommGroup M] [Module (TrivExtTopAlg A)ᵐᵒᵖ M] :
    Module (TopAlg A)ᵐᵒᵖ (KilledSopMod A M) where
  smul s x := ⟨(op (TrivExtTopAlg.inl (unop s)) : (TrivExtTopAlg A)ᵐᵒᵖ) • x.val⟩
  one_smul x := congr_arg KilledSopMod.ofVal (by
    have h1 : (op (TrivExtTopAlg.inl (unop (1 : (TopAlg A)ᵐᵒᵖ))) : (TrivExtTopAlg A)ᵐᵒᵖ) = 1 :=
      op_triv_ext (by simp) (by simp)
    rw [h1, one_smul])
  mul_smul s₁ s₂ x := congr_arg KilledSopMod.ofVal (by
    have hm : (op (TrivExtTopAlg.inl (unop (s₁ * s₂))) : (TrivExtTopAlg A)ᵐᵒᵖ) =
        op (TrivExtTopAlg.inl (unop s₁)) * op (TrivExtTopAlg.inl (unop s₂)) := by
      rw [← op_mul]
      exact op_triv_ext (by simp) (by simp)
    rw [hm, mul_smul]
    rfl)
  smul_zero _ := congr_arg KilledSopMod.ofVal (smul_zero _)
  smul_add _ _ _ := congr_arg KilledSopMod.ofVal (smul_add _ _ _)
  add_smul s₁ s₂ x := congr_arg KilledSopMod.ofVal (by
    have ha : (op (TrivExtTopAlg.inl (unop (s₁ + s₂))) : (TrivExtTopAlg A)ᵐᵒᵖ) =
        op (TrivExtTopAlg.inl (unop s₁)) + op (TrivExtTopAlg.inl (unop s₂)) := by
      rw [← op_add]
      exact op_triv_ext (by simp) (by simp)
    rw [ha, add_smul]
    rfl)
  zero_smul x := congr_arg KilledSopMod.ofVal (by
    have hz : (op (TrivExtTopAlg.inl (unop (0 : (TopAlg A)ᵐᵒᵖ))) : (TrivExtTopAlg A)ᵐᵒᵖ) = 0 := by
      rw [← op_zero]
      exact op_triv_ext (by simp) (by simp)
    rw [hz, zero_smul])

private lemma smul_trivExt_eq_of_killed {A : Type u} [Ring A] {M : Type u} [AddCommGroup M]
    [Module (TrivExtTopAlg A)ᵐᵒᵖ M]
    (hkill : ∀ x : M, (op (TrivExtTopAlg.inr (1 : TopAlg A)) : (TrivExtTopAlg A)ᵐᵒᵖ) • x = 0)
    (b : (TrivExtTopAlg A)ᵐᵒᵖ) (x : M) :
    b • x = (op (TrivExtTopAlg.inl (unop b).fst) : (TrivExtTopAlg A)ᵐᵒᵖ) • x := by
  conv_lhs =>
    rw [trivExtTopAlg_op_decomp b, add_smul, mul_smul, hkill x, smul_zero, add_zero]

private def toBLinearOfSop {A : Type u} [Ring A] {M₁ M₂ : Type u}
    [AddCommGroup M₁] [Module (TrivExtTopAlg A)ᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module (TrivExtTopAlg A)ᵐᵒᵖ M₂]
    (hkill₁ : ∀ x : M₁, (op (TrivExtTopAlg.inr (1 : TopAlg A)) : (TrivExtTopAlg A)ᵐᵒᵖ) • x = 0)
    (hkill₂ : ∀ y : M₂, (op (TrivExtTopAlg.inr (1 : TopAlg A)) : (TrivExtTopAlg A)ᵐᵒᵖ) • y = 0)
    (g : KilledSopMod A M₁ →ₗ[(TopAlg A)ᵐᵒᵖ] KilledSopMod A M₂) :
    M₁ →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] M₂ where
  toFun x := (g ⟨x⟩).val
  map_add' x₁ x₂ := congr_arg KilledSopMod.val (g.map_add ⟨x₁⟩ ⟨x₂⟩)
  map_smul' b x := by
    rw [RingHom.id_apply, smul_trivExt_eq_of_killed hkill₁, smul_trivExt_eq_of_killed hkill₂]
    have hsm := congr_arg KilledSopMod.val (g.map_smul (op (unop b).fst) ⟨x⟩)
    exact hsm

private def toSopLinearOfB {A : Type u} [Ring A] {M₁ M₂ : Type u}
    [AddCommGroup M₁] [Module (TrivExtTopAlg A)ᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module (TrivExtTopAlg A)ᵐᵒᵖ M₂]
    (g : M₁ →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] M₂) :
    KilledSopMod A M₁ →ₗ[(TopAlg A)ᵐᵒᵖ] KilledSopMod A M₂ where
  toFun x := ⟨g x.val⟩
  map_add' x₁ x₂ := congr_arg KilledSopMod.ofVal (g.map_add x₁.val x₂.val)
  map_smul' _ x := congr_arg KilledSopMod.ofVal (g.map_smul _ x.val)

private lemma jacobson_le_range_inrOne {A : Type u} [Ring A] [IsSemiprimaryRing A]
    (P : Type u) [AddCommGroup P] [Module (TrivExtTopAlg A)ᵐᵒᵖ P] :
    let φ : P →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] P :=
      { toFun := fun p ↦ (op (TrivExtTopAlg.inr (1 : TopAlg A)) : (TrivExtTopAlg A)ᵐᵒᵖ) • p
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun b p ↦ by
          rw [RingHom.id_apply, ← mul_smul, trivExtTopAlg_inr_one_op_comm, mul_smul] }
    Module.jacobson (TrivExtTopAlg A)ᵐᵒᵖ P ≤ LinearMap.range φ := by
  intro φ
  let U := LinearMap.range φ
  let Q := P ⧸ U
  let ε : (TrivExtTopAlg A)ᵐᵒᵖ := op (TrivExtTopAlg.inr (1 : TopAlg A))
  have hkillQ : ∀ q : Q, ε • q = 0 := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | _ p =>
      change U.mkQ (ε • p) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨p, rfl⟩
  have hS_ss : IsSemisimpleRing (TopAlg A) := inferInstance
  have hSop_ss : IsSemisimpleRing (TopAlg A)ᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hS_ss
  have _ : IsSemisimpleModule (TopAlg A)ᵐᵒᵖ (KilledSopMod A Q) :=
    IsSemisimpleRing.isSemisimpleModule
  let fhom : (TrivExtTopAlg A)ᵐᵒᵖ →+* (TopAlg A)ᵐᵒᵖ := (trivExtTopAlgFstHom A).op
  have _ : RingHomSurjective fhom := ⟨fun s ↦
    ⟨op (TrivExtTopAlg.inl (unop s)), unop_injective rfl⟩⟩
  let fQ : P →ₛₗ[fhom] KilledSopMod A Q :=
    { toFun := fun p ↦ ⟨U.mkQ p⟩
      map_add' := fun p₁ p₂ ↦ congr_arg KilledSopMod.ofVal (U.mkQ.map_add p₁ p₂)
      map_smul' := fun b p ↦ congr_arg KilledSopMod.ofVal (by
        rw [U.mkQ.map_smul, smul_trivExt_eq_of_killed hkillQ]
        rfl) }
  have hle : Module.jacobson (TrivExtTopAlg A)ᵐᵒᵖ P ≤ LinearMap.ker fQ :=
    IsSemisimpleModule.jacobson_le_ker (f := fQ)
  have hker : LinearMap.ker fQ = U := by
    ext p
    simp only [LinearMap.mem_ker, fQ]
    constructor
    · intro hp
      exact (Submodule.mkQ_apply U p ▸ Submodule.Quotient.mk_eq_zero U).mp
        (congr_arg KilledSopMod.val hp)
    · intro hp
      exact congr_arg KilledSopMod.ofVal
        ((Submodule.mkQ_apply U p ▸ Submodule.Quotient.mk_eq_zero U).mpr hp)
  rwa [hker] at hle

/-- Every finitely generated right `B`-module `Z` (`B = T(top A)`) lies in `add(B ⊕ top B)`, i.e.,
is a direct summand of `(Fin r → Bᵐᵒᵖ) × (Fin s → TopAlg A)` for some `r, s : ℕ`. -/
theorem exists_isDirectSummand_trivExtTopAlg_prod_topAlg
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (Z : Type w) [AddCommGroup Z] [Module (TrivExtTopAlg A)ᵐᵒᵖ Z]
    [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Z] :
    ∃ (r s : ℕ), IsDirectSummand (TrivExtTopAlg A)ᵐᵒᵖ Z
      ((Fin r → (TrivExtTopAlg A)ᵐᵒᵖ) × (Fin s → TopAlg A)) := by
  let B := TrivExtTopAlg A
  let ε : Bᵐᵒᵖ := op (TrivExtTopAlg.inr (1 : TopAlg A))
  have hA_sp : IsSemiprimaryRing A := isSemiprimaryRing_of_artinAlg R A
  have _ : IsArtinianRing Bᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
  have hS_ss : IsSemisimpleRing (TopAlg A) := inferInstance
  have hSop_ss : IsSemisimpleRing (TopAlg A)ᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hS_ss
  rcases exists_finite_model_linearEquiv Bᵐᵒᵖ Z with ⟨Z₀, _, _, hZ₀_fin, ⟨eZ⟩⟩
  let φ : Z₀ →ₗ[Bᵐᵒᵖ] Z₀ :=
    { toFun := fun z ↦ ε • z
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun b z ↦ by
        rw [RingHom.id_apply, ← mul_smul, trivExtTopAlg_inr_one_op_comm, mul_smul] }
  let U : Submodule Bᵐᵒᵖ Z₀ := LinearMap.range φ
  let K : Submodule Bᵐᵒᵖ Z₀ := LinearMap.ker φ
  let Q := Z₀ ⧸ U
  let Kbar : Submodule Bᵐᵒᵖ Q := K.map U.mkQ
  have hkillK : ∀ x : K, ε • x = 0 := fun ⟨x, hx⟩ ↦ Subtype.ext (LinearMap.mem_ker.mp hx)
  have hkillQ : ∀ x : Q, ε • x = 0 := fun x ↦ by
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      change U.mkQ (ε • z) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨z, rfl⟩
  have hkillKbar : ∀ x : Kbar, ε • x = 0 := fun ⟨x, _⟩ ↦ Subtype.ext (hkillQ x)
  have _ : Module.Injective (TopAlg A)ᵐᵒᵖ (KilledSopMod A Kbar) :=
    Module.injective_of_isSemisimpleRing _ _
  have _ : Module.Projective (TopAlg A)ᵐᵒᵖ (KilledSopMod A Kbar) :=
    Module.projective_of_isSemisimpleRing _ _
  let subKbarS : KilledSopMod A Kbar →ₗ[(TopAlg A)ᵐᵒᵖ] KilledSopMod A Q :=
    toSopLinearOfB Kbar.subtype
  have hsub_inj : Function.Injective subKbarS := fun _ _ h ↦
    congr_arg KilledSopMod.ofVal (Subtype.ext (congr_arg KilledSopMod.val h))
  obtain ⟨ρ₀, hρ₀⟩ := Module.Injective.out subKbarS hsub_inj LinearMap.id
  let ρ : Q →ₗ[Bᵐᵒᵖ] Kbar := toBLinearOfSop hkillQ hkillKbar ρ₀
  let p : Z₀ →ₗ[Bᵐᵒᵖ] Kbar := ρ.comp U.mkQ
  let πK : KilledSopMod A K →ₗ[(TopAlg A)ᵐᵒᵖ] KilledSopMod A Kbar :=
    { toFun := fun x ↦ ⟨⟨U.mkQ x.val.1, Submodule.mem_map.mpr ⟨x.val.1, x.val.2, rfl⟩⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπK_surj : Function.Surjective πK := by
    rintro ⟨⟨q, z, hz, rfl⟩⟩
    exact ⟨⟨⟨z, hz⟩⟩, rfl⟩
  obtain ⟨σK, hσK⟩ := Module.projective_lifting_property πK LinearMap.id hπK_surj
  let ι : Kbar →ₗ[Bᵐᵒᵖ] Z₀ := K.subtype.comp (toBLinearOfSop hkillKbar hkillK σK)
  have hpi : p.comp ι = LinearMap.id := LinearMap.ext fun y ↦ by
    have hcomp : πK (σK ⟨y⟩) = ⟨y⟩ := LinearMap.congr_fun hσK ⟨y⟩
    have hsub : subKbarS (πK (σK ⟨y⟩)) = ⟨U.mkQ (ι y)⟩ := rfl
    change (ρ₀ ⟨U.mkQ (ι y)⟩).val = y
    have hρ := congr_arg KilledSopMod.val (hρ₀ (πK (σK ⟨y⟩)))
    rw [← hsub, hρ, hcomp]
    rfl
  let Z' := LinearMap.ker p
  let eSplit : Z₀ ≃ₗ[Bᵐᵒᵖ] (Z' × Kbar) :=
    { toFun := fun z ↦ (⟨z - ι (p z), by
        rw [LinearMap.mem_ker, map_sub]
        change p z - (p.comp ι) (p z) = 0
        rw [hpi, LinearMap.id_apply, sub_self]⟩, p z)
      invFun := fun q ↦ q.1.1 + ι q.2
      left_inv := fun z ↦ sub_add_cancel z (ι (p z))
      right_inv := fun ⟨⟨z, hz⟩, y⟩ ↦ by
        have hpy : p (z + ι y) = y := by
          rw [map_add, LinearMap.mem_ker.mp hz, zero_add]
          exact LinearMap.congr_fun hpi y
        apply Prod.ext
        · apply Subtype.ext
          change (z + ι y) - ι (p (z + ι y)) = z
          rw [hpy, add_sub_cancel_right]
        · exact hpy
      map_add' := fun z₁ z₂ ↦ by
        apply Prod.ext
        · apply Subtype.ext
          change (z₁ + z₂) - ι (p (z₁ + z₂)) = (z₁ - ι (p z₁)) + (z₂ - ι (p z₂))
          rw [map_add, map_add]
          abel
        · exact map_add p z₁ z₂
      map_smul' := fun b z ↦ by
        rw [RingHom.id_apply]
        apply Prod.ext
        · apply Subtype.ext
          change b • z - ι (p (b • z)) = b • (z - ι (p z))
          rw [map_smul, map_smul, smul_sub]
        · exact map_smul p b z }
  have hprod_fin : Module.Finite Bᵐᵒᵖ (Z' × Kbar) := Module.Finite.equiv eSplit
  have hZ'_fin : Module.Finite Bᵐᵒᵖ Z' :=
    Module.Finite.of_surjective (LinearMap.fst Bᵐᵒᵖ Z' Kbar) Prod.fst_surjective
  have hKbar_fin : Module.Finite Bᵐᵒᵖ Kbar :=
    Module.Finite.of_surjective (LinearMap.snd Bᵐᵒᵖ Z' Kbar) Prod.snd_surjective
  have hZ'_exact : ∀ z' : Z', ε • z' = 0 → ∃ w' : Z', ε • w' = z' := by
    intro ⟨z, hz_ker⟩ hεz
    have hzK : z ∈ K := LinearMap.mem_ker.mpr (congr_arg Subtype.val hεz)
    let y : Kbar := ⟨U.mkQ z, Submodule.mem_map.mpr ⟨z, hzK, rfl⟩⟩
    have hy0 : y = 0 := by
      have h1 : (ρ₀ (subKbarS ⟨y⟩)).val = y := congr_arg KilledSopMod.val (hρ₀ ⟨y⟩)
      have h2 : (ρ₀ (subKbarS ⟨y⟩)).val = p z := rfl
      rw [← h1, h2]
      exact LinearMap.mem_ker.mp hz_ker
    have hmk0 : U.mkQ z = 0 := congr_arg Subtype.val hy0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk0
    rcases hmk0 with ⟨w, hw⟩
    refine ⟨⟨w - ι (p w), by
      rw [LinearMap.mem_ker, map_sub]
      change p w - (p.comp ι) (p w) = 0
      rw [hpi, LinearMap.id_apply, sub_self]⟩, ?_⟩
    apply Subtype.ext
    have hkill_ι : ε • ι (p w) = 0 := LinearMap.mem_ker.mp (σK ⟨p w⟩).val.2
    change ε • (w - ι (p w)) = z
    rw [smul_sub, hkill_ι, sub_zero]
    exact hw
  let P := projCoverMod Bᵐᵒᵖ Z'
  let π := projCoverMap Bᵐᵒᵖ Z'
  have hcov := isProjectiveCover_projCoverMap Bᵐᵒᵖ Z'
  have hkerπ_bot : LinearMap.ker π = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    obtain ⟨q, hq₀⟩ := jacobson_le_range_inrOne P (hcov.ker_le_jacobson hx)
    have hq : ε • q = x := hq₀
    have hεπq : ε • π q = 0 := by
      rw [← map_smul, hq, LinearMap.mem_ker.mp hx]
    obtain ⟨w', hw'⟩ := hZ'_exact (π q) hεπq
    obtain ⟨q', hq'⟩ := hcov.surjective w'
    have hdiff_ker : q - ε • q' ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hq', hw', sub_self]
    obtain ⟨q'', hq''₀⟩ := jacobson_le_range_inrOne P (hcov.ker_le_jacobson hdiff_ker)
    have hq'' : ε • q'' = q - ε • q' := hq''₀
    have hq_eq : q = ε • q' + ε • q'' := by
      calc q = (q - ε • q') + ε • q' := (sub_add_cancel _ _).symm
        _ = ε • q'' + ε • q' := by rw [hq'']
        _ = ε • q' + ε • q'' := add_comm _ _
    calc x = ε • q := hq.symm
      _ = ε • (ε • q' + ε • q'') := by rw [hq_eq]
      _ = (ε * ε) • q' + (ε * ε) • q'' := by rw [smul_add, mul_smul, mul_smul]
      _ = 0 := by rw [trivExtTopAlg_inr_one_op_sq, zero_smul, zero_smul, add_zero]
  have ePZ' : P ≃ₗ[Bᵐᵒᵖ] Z' :=
    LinearEquiv.ofBijective π ⟨LinearMap.ker_eq_bot.mp hkerπ_bot, hcov.surjective⟩
  have _ : Module.Projective Bᵐᵒᵖ P := hcov.projective
  have hZ'_proj : Module.Projective Bᵐᵒᵖ Z' := Module.Projective.of_equiv ePZ'
  obtain ⟨r, π_r, hπ_r⟩ := Module.Finite.exists_fin' Bᵐᵒᵖ Z'
  obtain ⟨σ_r, hσ_r⟩ := Module.projective_lifting_property π_r LinearMap.id hπ_r
  have hdZ' : IsDirectSummand Bᵐᵒᵖ Z' (Fin r → Bᵐᵒᵖ) := ⟨σ_r, π_r, hσ_r⟩
  obtain ⟨s, π_s0, hπ_s0⟩ := Module.Finite.exists_fin' Bᵐᵒᵖ Kbar
  have hkillTop : ∀ v : Fin s → TopAlg A, ε • v = 0 := fun v ↦ funext fun i ↦ by
    change v i * (TrivExtTopAlg.inr (1 : TopAlg A)).fst = 0
    simp
  let π_s : (Fin s → TopAlg A) →ₗ[Bᵐᵒᵖ] Kbar :=
    { toFun := fun v ↦ π_s0 (fun i ↦ op (TrivExtTopAlg.inl (v i)))
      map_add' := fun v₁ v₂ ↦ by
        have hadd : (fun i ↦ (op (TrivExtTopAlg.inl (v₁ i + v₂ i)) : Bᵐᵒᵖ)) =
            (fun i ↦ op (TrivExtTopAlg.inl (v₁ i))) + (fun i ↦ op (TrivExtTopAlg.inl (v₂ i))) :=
          funext fun i ↦ by
            rw [Pi.add_apply, ← op_add]
            exact op_triv_ext (by simp) (by simp)
        change π_s0 (fun i ↦ op (TrivExtTopAlg.inl (v₁ i + v₂ i))) = _
        rw [hadd, map_add]
      map_smul' := fun b v ↦ by
        rw [RingHom.id_apply]
        have hsm : (fun i ↦ (op (TrivExtTopAlg.inl ((b • v) i)) : Bᵐᵒᵖ)) =
            op (TrivExtTopAlg.inl (unop b).fst) •
              (fun i ↦ op (TrivExtTopAlg.inl (v i))) := funext fun i ↦ by
          change op (TrivExtTopAlg.inl (v i * (unop b).fst)) =
            op (TrivExtTopAlg.inl (unop b).fst) * op (TrivExtTopAlg.inl (v i))
          rw [← op_mul]
          exact op_triv_ext (by simp) (by simp)
        rw [hsm, map_smul, ← smul_trivExt_eq_of_killed hkillKbar b] }
  have hπ_s_surj : Function.Surjective π_s := fun y ↦ by
    obtain ⟨w, hw⟩ := hπ_s0 y
    refine ⟨fun i ↦ (unop (w i)).fst, ?_⟩
    have hw_eq : w = (fun i ↦ op (TrivExtTopAlg.inl (unop (w i)).fst)) +
        ε • (fun i ↦ op (TrivExtTopAlg.inl (unop (w i)).snd)) := funext fun i ↦ by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, trivExtTopAlg_inr_one_op_comm]
      exact trivExtTopAlg_op_decomp (w i)
    change π_s0 (fun i ↦ op (TrivExtTopAlg.inl (unop (w i)).fst)) = y
    calc π_s0 (fun i ↦ op (TrivExtTopAlg.inl (unop (w i)).fst))
        = π_s0 (fun i ↦ op (TrivExtTopAlg.inl (unop (w i)).fst)) +
            ε • π_s0 (fun i ↦ op (TrivExtTopAlg.inl (unop (w i)).snd)) := by
          rw [hkillKbar, add_zero]
      _ = π_s0 w := by
          conv_rhs => rw [hw_eq, map_add, map_smul]
      _ = y := hw
  let π_sS : KilledSopMod A (Fin s → TopAlg A) →ₗ[(TopAlg A)ᵐᵒᵖ] KilledSopMod A Kbar :=
    toSopLinearOfB π_s
  have hπ_sS_surj : Function.Surjective π_sS := fun ⟨y⟩ ↦ by
    obtain ⟨v, hv⟩ := hπ_s_surj y
    exact ⟨⟨v⟩, congr_arg KilledSopMod.ofVal hv⟩
  obtain ⟨σ_sS, hσ_sS⟩ := Module.projective_lifting_property π_sS LinearMap.id hπ_sS_surj
  let σ_s : Kbar →ₗ[Bᵐᵒᵖ] (Fin s → TopAlg A) := toBLinearOfSop hkillKbar hkillTop σ_sS
  have hσ_s : π_s.comp σ_s = LinearMap.id := LinearMap.ext fun y ↦
    congr_arg KilledSopMod.val (LinearMap.congr_fun hσ_sS ⟨y⟩)
  have hdKbar : IsDirectSummand Bᵐᵒᵖ Kbar (Fin s → TopAlg A) := ⟨σ_s, π_s, hσ_s⟩
  exact ⟨r, s, (hdZ'.prodMap hdKbar).of_linearEquiv_left (eZ.trans eSplit)⟩

end AddBTopB

end Papers.arxiv_2406_00253
