module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Abbe, Colin Sandon, Vladyslav
   Shashkov, Maryna Viazovska, "Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon
   capacity", arXiv:2411.13493 (v1), https://arxiv.org/abs/2411.13493. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SubspaceCode
public import Papers.arxiv_2411_13493.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Subspace Coupling Distance, Small Orbit Localization, and Reed–Muller Irreducibility

Formalization of Section 6.1 of `arXiv:2411.13493v1`: Wasserstein-1 coupling distance with respect
to `SubspaceCode.subspaceDist` (`IsCoupling`, `subspacePMFDist`), the Small Orbit Localization
Lemma (`nearSymSubspace`, `nearSymSubspace_fin`), Corollary `cor:general_dist_bound`, Claim 6.7
(`gCoefR_irreducible`, `gl_reedMullerQuotient_irreducible`), and Corollary `cor:dist_bound`
(`cor_dist_bound`, `cor_dist_bound_quotient`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_13493

open Finset Matrix Submodule SubspaceCode
open scoped BigOperators ENNReal Matrix

/-! ### 1. Local helper lemmas for `SubspaceCode.subspaceDist` -/

section SubspaceDistance

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma subspaceDist_of_le {A B : Submodule F V} (h : A ≤ B) :
    subspaceDist A B = Module.finrank F B - Module.finrank F A := by
  rw [subspaceDist_def, sup_eq_right.mpr h, inf_eq_left.mpr h]

private lemma subspaceDist_of_ge {A B : Submodule F V} (h : B ≤ A) :
    subspaceDist A B = Module.finrank F A - Module.finrank F B := by
  rw [subspaceDist_comm, subspaceDist_of_le h]

private lemma subspaceDist_top (A : Submodule F V) :
    subspaceDist A ⊤ = Module.finrank F V - Module.finrank F A := by
  rw [subspaceDist_of_le le_top, finrank_top]

variable [FiniteDimensional F V]

private lemma subspaceDist_cast_sup (A B : Submodule F V) :
    (subspaceDist A B : ℝ) =
      2 * (Module.finrank F ↥(A ⊔ B) : ℝ) - Module.finrank F A - Module.finrank F B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  have := Submodule.finrank_mono (inf_le_sup : A ⊓ B ≤ A ⊔ B)
  have hreal : (subspaceDist A B : ℝ) + Module.finrank F A + Module.finrank F B =
      2 * (Module.finrank F ↥(A ⊔ B) : ℝ) := by
    exact_mod_cast (by rw [subspaceDist_def]; omega :
      subspaceDist A B + Module.finrank F A + Module.finrank F B =
        2 * Module.finrank F ↥(A ⊔ B))
  linarith

private lemma subspaceDist_cast_inf (A B : Submodule F V) :
    (subspaceDist A B : ℝ) =
      (Module.finrank F A : ℝ) + Module.finrank F B - 2 * Module.finrank F ↥(A ⊓ B) := by
  have hreal : (subspaceDist A B : ℝ) + 2 * Module.finrank F ↥(A ⊓ B) =
      (Module.finrank F A : ℝ) + Module.finrank F B := by
    exact_mod_cast subspaceDist_add_two_mul_finrank_inf A B
  linarith

private lemma one_le_subspaceDist_of_ne {A B : Submodule F V} (h : A ≠ B) :
    1 ≤ subspaceDist A B :=
  Nat.one_le_iff_ne_zero.mpr (mt subspaceDist_eq_zero_iff.mp h)

private lemma subspaceDist_le_finrank (A B : Submodule F V) :
    subspaceDist A B ≤ Module.finrank F V := by
  rw [subspaceDist_def]
  exact (Nat.sub_le _ _).trans (Submodule.finrank_le (A ⊔ B))

end SubspaceDistance

/-! ### 2. Coupling (Wasserstein-1) distance on `PMF (Submodule F V)` -/

section CouplingDistance

private lemma finite_vectorSpace {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] : Finite V :=
  Finite.of_equiv _ (Module.finBasis F V).equivFun.symm.toEquiv

private lemma finite_submodule {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] : Finite (Submodule F V) := by
  have : Finite V := finite_vectorSpace (F := F)
  exact Finite.of_injective (SetLike.coe : Submodule F V → Set V) SetLike.coe_injective

private lemma map_symm_map {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (S : Submodule F V) :
    (S.map e.toLinearMap).map e.symm.toLinearMap = S := by
  ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
    fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

private lemma map_map_symm {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (S : Submodule F W) :
    (S.map e.symm.toLinearMap).map e.toLinearMap = S := map_symm_map e.symm S

private lemma pmf_map_id_fn {α : Type*} (p : PMF α) : p.map (fun x ↦ x) = p := by
  ext a; classical
  rw [PMF.map_apply, tsum_eq_single a (fun x hx ↦ ite_eq_right (Ne.symm hx))]; simp

private lemma pmf_map_const_fn {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ ↦ b) = PMF.pure b := by
  ext y; classical
  rw [PMF.map_apply, PMF.pure_apply]; by_cases h : y = b <;> simp [h, p.tsum_coe]

private lemma pmf_map_pure {α β : Type*} (a : α) (f : α → β) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext b; classical
  rw [PMF.map_apply, PMF.pure_apply,
    tsum_eq_single a (fun x hx ↦ by simp [PMF.pure_apply, hx])]; simp

private lemma sum_pmf_mul_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    ∑ x : α, (p x).toReal * c = c := by rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]

private lemma sum_pmf_drop {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ)
    (hf : ∀ x, f x = (p x).toReal * c) : ∑ x : α, f x = c := by
  simp_rw [hf]; exact sum_pmf_mul_const p c

private lemma sum_pmf_prod_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) (f : α → β → ℝ) :
    (∑ a, ∑ b, (p a).toReal * (q b).toReal * f a b) =
      ∑ a, (p a).toReal * ∑ b, (q b).toReal * f a b :=
  Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_pmf_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, (p.map f b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have hval : ∀ b : β, (p.map f b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
    intro b; rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top])]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hval, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [show ∀ b : β, (if b = f a then (p a).toReal else 0) * g b =
    if b = f a then (p a).toReal * g b else 0 from fun b ↦ by split_ifs <;> simp]; simp

private lemma sum_pmf_bind_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (g : β → ℝ) :
    ∑ b : β, (p.bind q b).toReal * g b =
      ∑ a : α, (p a).toReal * ∑ b : β, (q a b).toReal * g b := by
  have hval : ∀ b : β, (p.bind q b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := fun b ↦ by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b))]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hval, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]; congr 1; ext b; ring

private lemma pmf_bind_map_fst {α β : Type*} (p : PMF α) (q : α → PMF β) :
    (p.bind fun a ↦ (q a).map fun b ↦ (a, b)).map Prod.fst = p := by
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const_fn, PMF.bind_pure]

private lemma pmf_prod_map_snd {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.bind fun a ↦ q.map fun b ↦ (a, b)).map Prod.snd = q := by
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_id_fn, PMF.bind_const]

/-- A joint distribution `π : PMF (α × α)` is a coupling of `W` and `W'` if its first and second
marginals are `W` and `W'`. -/
def IsCoupling {α : Type*} (W W' : PMF α) (π : PMF (α × α)) : Prop :=
  π.map Prod.fst = W ∧ π.map Prod.snd = W'

/-- Coupling (Wasserstein-1) distance between distributions over subspaces. -/
def subspacePMFDist {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W W' : PMF (Submodule F V)) : ℝ :=
  sInf {d : ℝ | ∃ π : PMF (Submodule F V × Submodule F V), IsCoupling W W' π ∧
    d = ∑' p : Submodule F V × Submodule F V, (π p).toReal * (subspaceDist p.1 p.2 : ℝ)}

section CouplingProps

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma couplingSet_nonempty (W W' : PMF (Submodule F V)) :
    {d : ℝ | ∃ π : PMF (Submodule F V × Submodule F V), IsCoupling W W' π ∧
      d = ∑' p : Submodule F V × Submodule F V,
        (π p).toReal * (subspaceDist p.1 p.2 : ℝ)}.Nonempty :=
  ⟨_, W.bind fun A ↦ W'.map fun B ↦ (A, B), ⟨pmf_bind_map_fst W _, pmf_prod_map_snd W W'⟩, rfl⟩

private lemma couplingSet_bddBelow (W W' : PMF (Submodule F V)) :
    BddBelow {d : ℝ | ∃ π : PMF (Submodule F V × Submodule F V), IsCoupling W W' π ∧
      d = ∑' p : Submodule F V × Submodule F V,
        (π p).toReal * (subspaceDist p.1 p.2 : ℝ)} :=
  ⟨0, fun _ ⟨_, _, hd⟩ ↦
    hd ▸ tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)⟩

/-- Any coupling `π` of `(W, W')` upper-bounds `subspacePMFDist W W'`. -/
theorem subspacePMFDist_le_of_coupling {W W' : PMF (Submodule F V)}
    {π : PMF (Submodule F V × Submodule F V)} (hπ : IsCoupling W W' π) :
    subspacePMFDist W W' ≤
      ∑' p : Submodule F V × Submodule F V, (π p).toReal * (subspaceDist p.1 p.2 : ℝ) :=
  csInf_le (couplingSet_bddBelow W W') ⟨π, hπ, rfl⟩

theorem subspacePMFDist_nonneg (W W' : PMF (Submodule F V)) : 0 ≤ subspacePMFDist W W' :=
  le_csInf (couplingSet_nonempty W W') fun _ ⟨_, _, hd⟩ ↦
    hd ▸ tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

variable [Finite F] [FiniteDimensional F V]

theorem subspacePMFDist_comm (W W' : PMF (Submodule F V)) :
    subspacePMFDist W W' = subspacePMFDist W' W := by
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  have hle : ∀ U U' : PMF (Submodule F V), subspacePMFDist U U' ≤ subspacePMFDist U' U := by
    intro U U'; refine le_csInf (couplingSet_nonempty U' U) ?_; rintro d ⟨π, hπ, rfl⟩
    have hswap : IsCoupling U U' (π.map Prod.swap) :=
      ⟨by simpa [PMF.map_comp, Function.comp_def] using hπ.2,
       by simpa [PMF.map_comp, Function.comp_def] using hπ.1⟩
    refine (subspacePMFDist_le_of_coupling hswap).trans_eq ?_
    rw [tsum_fintype, tsum_fintype, sum_pmf_map_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Prod.swap, subspaceDist_comm]
  exact le_antisymm (hle W W') (hle W' W)

@[simp] theorem subspacePMFDist_self (W : PMF (Submodule F V)) : subspacePMFDist W W = 0 := by
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  refine le_antisymm ?_ (subspacePMFDist_nonneg W W)
  have hdiag : IsCoupling W W (W.map fun A ↦ (A, A)) :=
    ⟨by simp [PMF.map_comp, Function.comp_def, pmf_map_id_fn],
     by simp [PMF.map_comp, Function.comp_def, pmf_map_id_fn]⟩
  refine (subspacePMFDist_le_of_coupling hdiag).trans_eq ?_
  rw [tsum_fintype, sum_pmf_map_mul]; simp

private lemma sub_le_subspacePMFDist (W W' : PMF (Submodule F V)) (G : Submodule F V) :
    (W G).toReal - (W' G).toReal ≤ subspacePMFDist W W' := by
  classical
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  refine le_csInf (couplingSet_nonempty W W') ?_; rintro d ⟨π, hπ, rfl⟩; rw [tsum_fintype]
  have hfst : (W G).toReal = ∑ B, (π (G, B)).toReal := by
    rw [← hπ.1, PMF.map_fst_apply_fintype, ENNReal.toReal_sum (fun _ _ ↦ π.apply_ne_top _)]
  have hsnd : (W' G).toReal = ∑ A, (π (A, G)).toReal := by
    rw [← hπ.2, PMF.map_snd_apply_fintype, ENNReal.toReal_sum (fun _ _ ↦ π.apply_ne_top _)]
  have hdiag_le : (π (G, G)).toReal ≤ (W' G).toReal := by
    rw [hsnd]; exact Finset.single_le_sum (f := fun A ↦ (π (A, G)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ G)
  have hsplit : (W G).toReal - (π (G, G)).toReal = ∑ B ∈ Finset.univ.erase G, (π (G, B)).toReal :=
    by rw [hfst, ← Finset.add_sum_erase _ _ (Finset.mem_univ G)]; ring
  calc (W G).toReal - (W' G).toReal ≤ (W G).toReal - (π (G, G)).toReal := by linarith
    _ = ∑ B ∈ Finset.univ.erase G, (π (G, B)).toReal := hsplit
    _ ≤ ∑ B, (π (G, B)).toReal * (subspaceDist G B : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G), subspaceDist_self, Nat.cast_zero,
          mul_zero, zero_add]
        refine Finset.sum_le_sum fun B hB ↦ ?_
        have h1 : (1 : ℝ) ≤ subspaceDist G B := by
          exact_mod_cast one_le_subspaceDist_of_ne (Finset.ne_of_mem_erase hB).symm
        nlinarith [ENNReal.toReal_nonneg (a := π (G, B))]
    _ ≤ ∑ A, ∑ B, (π (A, B)).toReal * (subspaceDist A B : ℝ) := Finset.single_le_sum
        (f := fun A ↦ ∑ B, (π (A, B)).toReal * (subspaceDist A B : ℝ))
        (fun A _ ↦ Finset.sum_nonneg fun B _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (Finset.mem_univ G)
    _ = ∑ p, (π p).toReal * (subspaceDist p.1 p.2 : ℝ) :=
        (Fintype.sum_prod_type fun p : Submodule F V × Submodule F V ↦
          (π p).toReal * (subspaceDist p.1 p.2 : ℝ)).symm

/-- Probability mass difference at any subspace is bounded by `subspacePMFDist`. -/
theorem abs_sub_le_subspacePMFDist (W W' : PMF (Submodule F V)) (G : Submodule F V) :
    |(W G).toReal - (W' G).toReal| ≤ subspacePMFDist W W' :=
  abs_le.mpr ⟨by linarith [sub_le_subspacePMFDist W' W G, subspacePMFDist_comm W W'],
    sub_le_subspacePMFDist W W' G⟩

theorem subspacePMFDist_eq_zero_iff {W W' : PMF (Submodule F V)} :
    subspacePMFDist W W' = 0 ↔ W = W' := by
  refine ⟨fun h ↦ PMF.ext fun G ↦ ?_, fun h ↦ h ▸ subspacePMFDist_self W⟩
  have h0 : |(W G).toReal - (W' G).toReal| ≤ 0 := h ▸ abs_sub_le_subspacePMFDist W W' G
  exact (ENNReal.toReal_eq_toReal_iff' (W.apply_ne_top G) (W'.apply_ne_top G)).mp
    (sub_eq_zero.mp (abs_nonpos_iff.mp h0))

/-- Gluing lemma for couplings: triangle inequality for `subspacePMFDist`. -/
theorem subspacePMFDist_triangle (W W' W'' : PMF (Submodule F V)) :
    subspacePMFDist W W'' ≤ subspacePMFDist W W' + subspacePMFDist W' W'' := by
  classical
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  have hpair : ∀ π₁ π₂ : PMF (Submodule F V × Submodule F V),
      IsCoupling W W' π₁ → IsCoupling W' W'' π₂ →
      subspacePMFDist W W'' ≤
        (∑' p, (π₁ p).toReal * (subspaceDist p.1 p.2 : ℝ)) +
          (∑' p, (π₂ p).toReal * (subspaceDist p.1 p.2 : ℝ)) := by
    intro π₁ π₂ ⟨h1_fst, h1_snd⟩ ⟨h2_fst, h2_snd⟩
    let q : Submodule F V → PMF (Submodule F V × Submodule F V × Submodule F V) := fun B ↦
      if hb : W' B ≠ 0 then
        ((π₁.fiberCond Prod.snd B (by rwa [h1_snd])).map Prod.fst).bind fun A ↦
          ((π₂.fiberCond Prod.fst B (by rwa [h2_fst])).map Prod.snd).map fun C ↦ (A, B, C)
      else PMF.pure (B, B, B)
    let μ := W'.bind q
    have hfiber_fst : ∀ B (hb : W' B ≠ 0) A,
        ((π₁.fiberCond Prod.snd B (by rwa [h1_snd])).map Prod.fst) A = π₁ (A, B) * (W' B)⁻¹ :=
      fun B hb A ↦ by
        rw [PMF.map_apply, tsum_eq_single (A, B)]
        · simp [PMF.fiberCond_apply, h1_snd]
        · intro p hp; by_cases hA : A = p.1
          · simp [PMF.fiberCond_apply, show p.2 ≠ B from fun h ↦ hp (Prod.ext hA.symm h)]
          · rw [ite_eq_right hA]
    have hfiber_snd : ∀ B (hb : W' B ≠ 0) C,
        ((π₂.fiberCond Prod.fst B (by rwa [h2_fst])).map Prod.snd) C = π₂ (B, C) * (W' B)⁻¹ :=
      fun B hb C ↦ by
        rw [PMF.map_apply, tsum_eq_single (B, C)]
        · simp [PMF.fiberCond_apply, h2_fst]
        · intro p hp; by_cases hC : C = p.2
          · simp [PMF.fiberCond_apply, show p.1 ≠ B from fun h ↦ hp (Prod.ext h hC.symm)]
          · rw [ite_eq_right hC]
    have hμ_val : ∀ A B C, μ (A, B, C) =
        if W' B ≠ 0 then π₁ (A, B) * π₂ (B, C) * (W' B)⁻¹ else 0 := fun A B C ↦ by
      rw [PMF.bind_apply, tsum_eq_single B]
      · by_cases hb : W' B ≠ 0
        · dsimp only [q]; rw [dite_eq_left hb, ite_eq_left hb, PMF.bind_apply, tsum_eq_single A]
          · rw [hfiber_fst B hb A, PMF.map_apply, tsum_eq_single C]
            · simp only [↓reduceIte, hfiber_snd B hb C]
              rw [show W' B * (π₁ (A, B) * (W' B)⁻¹ * (π₂ (B, C) * (W' B)⁻¹)) =
                  (W' B * (W' B)⁻¹) * (π₁ (A, B) * π₂ (B, C) * (W' B)⁻¹) by ring,
                ENNReal.mul_inv_cancel hb (W'.apply_ne_top B), one_mul]
            · intro c hc; rw [ite_eq_right fun h ↦ hc (congrArg (fun t ↦ t.2.2) h).symm]
          · intro a ha; refine mul_eq_zero_of_right _ ?_; rw [PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun c ↦ ite_eq_right fun h ↦ ha (congrArg Prod.fst h).symm
        · push Not at hb; simp [hb]
      · intro b hb; by_cases hbw : W' b ≠ 0
        · dsimp only [q]; rw [dite_eq_left hbw]
          refine mul_eq_zero_of_right _ ?_; rw [PMF.bind_apply]
          refine tsum_eq_zero_iff.mpr fun a ↦ mul_eq_zero_of_right _ ?_; rw [PMF.map_apply]
          exact tsum_eq_zero_iff.mpr fun c ↦
            ite_eq_right fun h ↦ hb (congrArg (fun t ↦ t.2.1) h).symm
        · push Not at hbw; simp [hbw]
    have hμ12 : μ.map (fun t ↦ (t.1, t.2.1)) = π₁ := by
      ext ⟨A, B⟩; rw [PMF.map_apply, tsum_fintype]
      trans ∑ C, μ (A, B, C)
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single A]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single B]
          · exact Finset.sum_congr rfl fun _ _ ↦ by simp
          · exact fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb.symm]
          · simp
        · exact fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]
        · simp
      · by_cases hb : W' B ≠ 0
        · simp_rw [hμ_val, ite_eq_left hb, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
            show ∑ C, π₂ (B, C) = W' B by rw [← h2_fst, PMF.map_fst_apply_fintype],
            ENNReal.mul_inv_cancel hb (W'.apply_ne_top B), mul_one]
        · push Not at hb; simp_rw [hμ_val, ite_eq_right (not_not.mpr hb), Finset.sum_const_zero]
          have hle : π₁ (A, B) ≤ W' B := by
            rw [← h1_snd, PMF.map_snd_apply_fintype]
            exact Finset.single_le_sum (f := fun a ↦ π₁ (a, B)) (fun _ _ ↦ zero_le) (mem_univ A)
          exact (nonpos_iff_eq_zero.mp (hle.trans_eq hb)).symm
    have hμ23 : μ.map (fun t ↦ (t.2.1, t.2.2)) = π₂ := by
      ext ⟨B, C⟩; rw [PMF.map_apply, tsum_fintype]
      trans ∑ A, μ (A, B, C)
      · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single B]
        · rw [Finset.sum_eq_single C]
          · simp
          · exact fun c _ hc ↦ by simp [hc.symm]
          · simp
        · exact fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb.symm]
        · simp
      · by_cases hb : W' B ≠ 0
        · simp_rw [hμ_val, ite_eq_left hb, ← Finset.sum_mul,
            show ∑ A, π₁ (A, B) = W' B by rw [← h1_snd, PMF.map_snd_apply_fintype],
            mul_right_comm, ENNReal.mul_inv_cancel hb (W'.apply_ne_top B), one_mul]
        · push Not at hb; simp_rw [hμ_val, ite_eq_right (not_not.mpr hb), Finset.sum_const_zero]
          have hle : π₂ (B, C) ≤ W' B := by
            rw [← h2_fst, PMF.map_fst_apply_fintype]
            exact Finset.single_le_sum (f := fun c ↦ π₂ (B, c)) (fun _ _ ↦ zero_le) (mem_univ C)
          exact (nonpos_iff_eq_zero.mp (hle.trans_eq hb)).symm
    have h13 : IsCoupling W W'' (μ.map fun t ↦ (t.1, t.2.2)) :=
      ⟨by simpa [PMF.map_comp, Function.comp_def, h1_fst] using congrArg (PMF.map Prod.fst) hμ12,
       by simpa [PMF.map_comp, Function.comp_def, h2_snd] using congrArg (PMF.map Prod.snd) hμ23⟩
    refine (subspacePMFDist_le_of_coupling h13).trans ?_
    rw [tsum_fintype, tsum_fintype, tsum_fintype, sum_pmf_map_mul, ← hμ12, ← hμ23,
      sum_pmf_map_mul, sum_pmf_map_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have htri : (subspaceDist t.1 t.2.2 : ℝ) ≤ subspaceDist t.1 t.2.1 + subspaceDist t.2.1 t.2.2 :=
      by exact_mod_cast subspaceDist_triangle t.1 t.2.1 t.2.2
    nlinarith [ENNReal.toReal_nonneg (a := μ t)]
  have hfin : subspacePMFDist W W'' - subspacePMFDist W' W'' ≤ subspacePMFDist W W' :=
    le_csInf (couplingSet_nonempty W W') fun d₁ ⟨π₁, hπ₁, hd₁⟩ ↦ by
      have h2 : subspacePMFDist W W'' - ∑' p, (π₁ p).toReal * (subspaceDist p.1 p.2 : ℝ) ≤
          subspacePMFDist W' W'' :=
        le_csInf (couplingSet_nonempty W' W'') fun d₂ ⟨π₂, hπ₂, hd₂⟩ ↦ by
          rw [hd₂]; linarith [hpair π₁ π₂ hπ₁ hπ₂]
      linarith
  linarith

/-- Distance from `W` to a point mass `PMF.pure Gstar` equals the expected distance
$\mathbb{E}_{G \sim W}[\mathrm{dist}(G, G^\star)]$. -/
theorem subspacePMFDist_pure_right (W : PMF (Submodule F V)) (Gstar : Submodule F V) :
    subspacePMFDist W (PMF.pure Gstar) =
      ∑' G : Submodule F V, (W G).toReal * (subspaceDist G Gstar : ℝ) := by
  classical
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  have hprod : IsCoupling W (PMF.pure Gstar) (W.map fun G ↦ (G, Gstar)) :=
    ⟨by simp [PMF.map_comp, Function.comp_def, pmf_map_id_fn],
     by simp [PMF.map_comp, Function.comp_def, pmf_map_const_fn]⟩
  refine le_antisymm ((subspacePMFDist_le_of_coupling hprod).trans_eq
    (by rw [tsum_fintype, tsum_fintype, sum_pmf_map_mul])) ?_
  refine le_csInf (couplingSet_nonempty W (PMF.pure Gstar)) fun d ⟨π, hπ, hd⟩ ↦ ?_
  rw [hd, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun G _ ↦ ?_
  have hzero : ∀ B, B ≠ Gstar → π (G, B) = 0 := fun B hB ↦ by
    have hle : π (G, B) ≤ (PMF.pure Gstar) B := by
      rw [← hπ.2, PMF.map_snd_apply_fintype]
      exact Finset.single_le_sum (f := fun A ↦ π (A, B)) (fun _ _ ↦ zero_le) (mem_univ G)
    rw [PMF.pure_apply, ite_eq_right hB] at hle; exact nonpos_iff_eq_zero.mp hle
  have hWG : π (G, Gstar) = W G := by
    rw [← hπ.1, PMF.map_fst_apply_fintype,
      Finset.sum_eq_single Gstar (fun B _ hB ↦ hzero B hB) (by simp)]
  rw [Finset.sum_eq_single Gstar (fun B _ hB ↦ by simp [hzero B hB]) (by simp), hWG]

end CouplingProps

end CouplingDistance

/-! ### 3. Small Orbit Localization Lemma (`nearSymSubspace`) -/

section SmallOrbitLocalization

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A distribution `W` over subspaces is `T`-invariant if `W G₀ = W (G₀.map t)` for all `t ∈ T`. -/
def IsSubspacePMFInv (T : Set (V ≃ₗ[F] V)) (W : PMF (Submodule F V)) : Prop :=
  ∀ t ∈ T, ∀ G₀ : Submodule F V, W G₀ = W (G₀.map t.toLinearMap)

/-- Expected dimension $\dim(\mathcal{W}) = \mathbb{E}_{G \sim \mathcal{W}}[\dim(G)]$. -/
def subspacePMFDim (W : PMF (Submodule F V)) : ℝ :=
  ∑' G : Submodule F V, (W G).toReal * (Module.finrank F G : ℝ)

/-- Expected pairwise distance
$\Delta \mathcal{W} = \mathbb{E}_{G, G' \sim \mathcal{W}}[\mathrm{dist}(G, G')]$. -/
def subspacePMFDelta (W : PMF (Submodule F V)) : ℝ :=
  ∑' G : Submodule F V, ∑' G' : Submodule F V,
    (W G).toReal * (W G').toReal * (subspaceDist G G' : ℝ)

/-- Law of the sum $G_1 + \cdots + G_k$ of $k$ independent draws from `W`. -/
def supPowPMF (W : PMF (Submodule F V)) : ℕ → PMF (Submodule F V)
  | 0 => PMF.pure ⊥
  | k + 1 => (supPowPMF W k).bind fun A ↦ W.map fun B ↦ A ⊔ B

/-- Incremental expected dimension
$d_i = \mathbb{E}[\dim(G_1 + \cdots + G_{i+1}) - \dim(G_1 + \cdots + G_i)]$. -/
def subspaceDeltaStep (W : PMF (Submodule F V)) (i : ℕ) : ℝ :=
  subspacePMFDim (supPowPMF W (i + 1)) - subspacePMFDim (supPowPMF W i)

/-- Candidate distribution $\mathcal{W}^\star$ of $G_1 + G_2$ for independent $G_1, G_2 \sim W$. -/
def supTwoPMF (W : PMF (Submodule F V)) : PMF (Submodule F V) := supPowPMF W 2

/-- Candidate distribution $\mathcal{W}^{(i)}$ of $G_0 \cap (G_1 + \cdots + G_i)$ for independent
$G_0, \dots, G_i \sim W$. -/
def infSupPowPMF (W : PMF (Submodule F V)) (i : ℕ) : PMF (Submodule F V) :=
  W.bind fun G₀ ↦ (supPowPMF W i).map fun S ↦ G₀ ⊓ S

private lemma map_subspace_bijective (t : V ≃ₗ[F] V) :
    Function.Bijective (fun G : Submodule F V ↦ G.map t.toLinearMap) :=
  ⟨fun A B h ↦ by simpa only [map_symm_map] using congrArg (Submodule.map t.symm.toLinearMap) h,
   fun B ↦ ⟨B.map t.symm.toLinearMap, map_map_symm t B⟩⟩

private lemma map_inf_equiv (t : V ≃ₗ[F] V) (A B : Submodule F V) :
    (A ⊓ B).map t.toLinearMap = A.map t.toLinearMap ⊓ B.map t.toLinearMap := by
  ext x; simp only [Submodule.mem_map, Submodule.mem_inf]
  exact ⟨fun ⟨y, ⟨hyA, hyB⟩, h⟩ ↦ ⟨⟨y, hyA, h⟩, ⟨y, hyB, h⟩⟩,
    fun ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩ ↦ ⟨y₁, ⟨hy₁, t.injective (h1.trans h2.symm) ▸ hy₂⟩, h1⟩⟩

private lemma isSubspacePMFInv_iff_map (T : Set (V ≃ₗ[F] V)) (W : PMF (Submodule F V)) :
    IsSubspacePMFInv T W ↔ ∀ t ∈ T, W.map (fun G ↦ G.map t.toLinearMap) = W := by
  have hval : ∀ (t : V ≃ₗ[F] V) (G₀ : Submodule F V),
      (W.map fun G ↦ G.map t.toLinearMap) (G₀.map t.toLinearMap) = W G₀ := fun t G₀ ↦ by
    classical
    rw [PMF.map_apply, tsum_eq_single G₀]
    · simp
    · intro G hG; exact ite_eq_right fun h ↦ hG ((map_subspace_bijective t).1 h.symm)
  refine ⟨fun h t ht ↦ PMF.ext fun G ↦ ?_, fun h t ht G₀ ↦ by rw [← hval t G₀, h t ht]⟩
  obtain ⟨G₀, rfl⟩ := (map_subspace_bijective t).2 G; rw [hval t G₀, h t ht G₀]

private lemma pmf_bind_map_equiv {α β : Type*} (p : PMF α) (q : PMF β)
    (f : α → β → α) (e : α → α) (g : β → β)
    (hp : p.map e = p) (hq : q.map g = q) (heq : ∀ a b, e (f a b) = f (e a) (g b)) :
    (p.bind fun a ↦ q.map fun b ↦ f a b).map e = p.bind fun a ↦ q.map fun b ↦ f a b := by
  conv_rhs => rw [← hp, ← hq]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, heq]

private lemma isSubspacePMFInv_supPowPMF {T : Set (V ≃ₗ[F] V)} {W : PMF (Submodule F V)}
    (hW : IsSubspacePMFInv T W) (k : ℕ) : IsSubspacePMFInv T (supPowPMF W k) := by
  rw [isSubspacePMFInv_iff_map] at hW ⊢
  induction k with
  | zero => intro t _; simp [supPowPMF, pmf_map_pure]
  | succ k ih =>
    intro t ht; exact pmf_bind_map_equiv (supPowPMF W k) W (· ⊔ ·) _ _ (ih t ht) (hW t ht)
      (fun A B ↦ Submodule.map_sup A B t.toLinearMap)

private lemma isSubspacePMFInv_infSupPowPMF {T : Set (V ≃ₗ[F] V)} {W : PMF (Submodule F V)}
    (hW : IsSubspacePMFInv T W) (i : ℕ) : IsSubspacePMFInv T (infSupPowPMF W i) := by
  have hS := (isSubspacePMFInv_iff_map T _).mp (isSubspacePMFInv_supPowPMF hW i)
  rw [isSubspacePMFInv_iff_map] at hW ⊢
  intro t ht; exact pmf_bind_map_equiv W (supPowPMF W i) (· ⊓ ·) _ _ (hW t ht) (hS t ht)
    (map_inf_equiv t)

private lemma supPowPMF_one (W : PMF (Submodule F V)) : supPowPMF W 1 = W := by
  simp [supPowPMF, PMF.pure_bind, pmf_map_id_fn]

private lemma supPowPMF_two (W : PMF (Submodule F V)) :
    supPowPMF W 2 = W.bind fun A ↦ W.map fun B ↦ A ⊔ B := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, supPowPMF, supPowPMF_one]

private lemma supPowPMF_add (W : PMF (Submodule F V)) (a b : ℕ) :
    (supPowPMF W a).bind (fun A ↦ (supPowPMF W b).map fun B ↦ A ⊔ B) = supPowPMF W (a + b) := by
  induction b with
  | zero => simp [supPowPMF, pmf_map_pure, PMF.bind_pure]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 from rfl,
      show supPowPMF W ((a + b) + 1) = (supPowPMF W (a + b)).bind (fun A ↦ W.map fun B ↦ A ⊔ B)
        from rfl, ← ih,
      show supPowPMF W (b + 1) = (supPowPMF W b).bind (fun A ↦ W.map fun B ↦ A ⊔ B) from rfl]
    simp only [PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.map_comp,
      Function.comp_def, sup_assoc]

private lemma supPowPMF_succ_comm (W : PMF (Submodule F V)) (i : ℕ) :
    W.bind (fun G₀ ↦ (supPowPMF W i).map fun S ↦ G₀ ⊔ S) = supPowPMF W (i + 1) := by
  rw [show W.bind (fun G₀ ↦ (supPowPMF W i).map fun S ↦ G₀ ⊔ S) =
      (supPowPMF W 1).bind (fun G₀ ↦ (supPowPMF W i).map fun S ↦ G₀ ⊔ S) by rw [supPowPMF_one],
    supPowPMF_add, Nat.add_comm]

private lemma subspacePMFDim_bind_map [Fintype (Submodule F V)] (p q : PMF (Submodule F V))
    (φ : Submodule F V → Submodule F V → Submodule F V) :
    subspacePMFDim (p.bind fun a ↦ q.map fun b ↦ φ a b) =
      ∑ a, ∑ b, (p a).toReal * (q b).toReal * (Module.finrank F ↥(φ a b) : ℝ) := by
  rw [subspacePMFDim, tsum_fintype, sum_pmf_bind_mul, sum_pmf_prod_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [sum_pmf_map_mul]

private lemma sum_pmf_pair_left (W : PMF (Submodule F V)) [Fintype (Submodule F V)]
    (f : Submodule F V → ℝ) :
    (∑ A, ∑ B, (W A).toReal * (W B).toReal * f A) = ∑ A, (W A).toReal * f A :=
  Finset.sum_congr rfl fun A _ ↦ sum_pmf_drop W _ _ fun B ↦ by ring

private lemma sum_pmf_pair_right (W : PMF (Submodule F V)) [Fintype (Submodule F V)]
    (f : Submodule F V → ℝ) :
    (∑ A, ∑ B, (W A).toReal * (W B).toReal * f B) = ∑ B, (W B).toReal * f B := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun B _ ↦ sum_pmf_drop W _ _ fun A ↦ by ring

private lemma sum_pmf_pair_two (W : PMF (Submodule F V)) [Fintype (Submodule F V)]
    (f : Submodule F V → Submodule F V → ℝ) :
    (∑ A, ∑ B, (W A).toReal * (W B).toReal * (2 * f A B)) =
      2 * ∑ A, ∑ B, (W A).toReal * (W B).toReal * f A B := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ by ring

section OrbitProofs

variable [FiniteDimensional F V]

private lemma finrank_four_inf_ge (G₀ G₀' S S' : Submodule F V) :
    (Module.finrank F ↥(G₀ ⊓ G₀') : ℝ) + Module.finrank F ↥(G₀' ⊓ S) +
      Module.finrank F ↥(G₀' ⊓ S') - Module.finrank F ↥(G₀' ⊓ (G₀ ⊔ S)) -
      Module.finrank F ↥(G₀' ⊓ (G₀ ⊔ S')) ≤ Module.finrank F ↥((G₀ ⊓ S) ⊓ (G₀' ⊓ S')) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (G₀ ⊓ G₀' ⊓ S) (G₀ ⊓ G₀' ⊓ S')
  have := Submodule.finrank_mono (sup_le inf_le_left inf_le_left :
    (G₀ ⊓ G₀' ⊓ S) ⊔ (G₀ ⊓ G₀' ⊓ S') ≤ G₀ ⊓ G₀')
  have hpair : ∀ X : Submodule F V,
      Module.finrank F ↥(G₀ ⊓ G₀') + Module.finrank F ↥(G₀' ⊓ X) ≤
        Module.finrank F ↥(G₀' ⊓ (G₀ ⊔ X)) + Module.finrank F ↥(G₀ ⊓ G₀' ⊓ X) := fun X ↦ by
    have hm := Submodule.finrank_sup_add_finrank_inf_eq (G₀ ⊓ G₀') (G₀' ⊓ X)
    have := Submodule.finrank_mono (sup_le (le_inf inf_le_right (le_sup_of_le_left inf_le_left))
      (le_inf inf_le_left (le_sup_of_le_right inf_le_right)) :
      (G₀ ⊓ G₀') ⊔ (G₀' ⊓ X) ≤ G₀' ⊓ (G₀ ⊔ X))
    rw [show (G₀ ⊓ G₀') ⊓ (G₀' ⊓ X) = G₀ ⊓ G₀' ⊓ X by
      ext x; simp only [Submodule.mem_inf]; tauto] at hm
    omega
  rw [show (G₀ ⊓ G₀' ⊓ S) ⊓ (G₀ ⊓ G₀' ⊓ S') = (G₀ ⊓ S) ⊓ (G₀' ⊓ S') by
    ext x; simp only [Submodule.mem_inf]; tauto] at h1
  have := hpair S; have := hpair S'
  have hreal : (Module.finrank F ↥(G₀ ⊓ G₀') : ℝ) + Module.finrank F ↥(G₀' ⊓ S) +
      Module.finrank F ↥(G₀' ⊓ S') ≤ (Module.finrank F ↥((G₀ ⊓ S) ⊓ (G₀' ⊓ S')) : ℝ) +
      Module.finrank F ↥(G₀' ⊓ (G₀ ⊔ S)) + Module.finrank F ↥(G₀' ⊓ (G₀ ⊔ S')) := by
    exact_mod_cast (by omega : Module.finrank F ↥(G₀ ⊓ G₀') + Module.finrank F ↥(G₀' ⊓ S) +
      Module.finrank F ↥(G₀' ⊓ S') ≤ Module.finrank F ↥((G₀ ⊓ S) ⊓ (G₀' ⊓ S')) +
      Module.finrank F ↥(G₀' ⊓ (G₀ ⊔ S)) + Module.finrank F ↥(G₀' ⊓ (G₀ ⊔ S')))
  linarith

variable [Finite F]

private lemma subspaceDeltaStep_zero (W : PMF (Submodule F V)) :
    subspaceDeltaStep W 0 = subspacePMFDim W := by
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  rw [subspaceDeltaStep, supPowPMF_one, show subspacePMFDim (supPowPMF W 0) = 0 by
    rw [subspacePMFDim, tsum_fintype, supPowPMF, Finset.sum_eq_single (⊥ : Submodule F V)
      (fun G _ hG ↦ by simp [PMF.pure_apply, hG]) (by simp)]; simp, sub_zero]

private lemma subspacePMFDelta_eq_two_mul_sup_sub (W : PMF (Submodule F V)) :
    subspacePMFDelta W = 2 * (subspacePMFDim (supTwoPMF W) - subspacePMFDim W) := by
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  rw [subspacePMFDelta, tsum_fintype, supTwoPMF, supPowPMF_two, subspacePMFDim_bind_map,
    subspacePMFDim, tsum_fintype]
  simp_rw [tsum_fintype, subspaceDist_cast_sup, mul_sub, Finset.sum_sub_distrib]
  rw [sum_pmf_pair_two, sum_pmf_pair_left, sum_pmf_pair_right]; ring

/-- $\Delta \mathcal{W} = 2 d_1$. -/
theorem subspacePMFDelta_eq_two_mul_step_one (W : PMF (Submodule F V)) :
    subspacePMFDelta W = 2 * subspaceDeltaStep W 1 := by
  rw [subspacePMFDelta_eq_two_mul_sup_sub, subspaceDeltaStep, supTwoPMF, supPowPMF_one]

/-- $\Delta \mathcal{W}^\star = 2 d_2 + 2 d_3$. -/
theorem subspacePMFDelta_supTwoPMF (W : PMF (Submodule F V)) :
    subspacePMFDelta (supTwoPMF W) = 2 * subspaceDeltaStep W 2 + 2 * subspaceDeltaStep W 3 := by
  rw [subspacePMFDelta_eq_two_mul_sup_sub, supTwoPMF, supTwoPMF, supPowPMF_two, supPowPMF_add]
  simp only [subspaceDeltaStep]; ring

/-- $\mathrm{dist}(\mathcal{W}^\star, \mathcal{W}) \le d_1$. -/
theorem subspacePMFDist_supTwoPMF_le (W : PMF (Submodule F V)) :
    subspacePMFDist (supTwoPMF W) W ≤ subspaceDeltaStep W 1 := by
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  let π := W.bind fun A ↦ W.map fun B ↦ (A ⊔ B, A)
  have hπ : IsCoupling (supTwoPMF W) W π :=
    ⟨by simp [π, supTwoPMF, supPowPMF_two, PMF.map_bind, PMF.map_comp, Function.comp_def],
     by simp [π, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const_fn, PMF.bind_pure]⟩
  refine (subspacePMFDist_le_of_coupling hπ).trans_eq ?_
  rw [tsum_fintype, sum_pmf_bind_mul, subspaceDeltaStep, supPowPMF_one, supPowPMF_two,
    subspacePMFDim_bind_map, subspacePMFDim, tsum_fintype]
  have hterm : ∀ A : Submodule F V,
      (∑ p : Submodule F V × Submodule F V,
        ((W.map fun B ↦ (A ⊔ B, A)) p).toReal * (subspaceDist p.1 p.2 : ℝ)) =
      ∑ B, (W B).toReal * ((Module.finrank F ↥(A ⊔ B) : ℝ) - Module.finrank F A) := fun A ↦ by
    rw [sum_pmf_map_mul]; refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [subspaceDist_of_ge le_sup_left,
      Nat.cast_sub (Submodule.finrank_mono (le_sup_left : A ≤ A ⊔ B))]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by ring
  · exact Finset.sum_congr rfl fun A _ ↦ sum_pmf_drop W _ _ fun B ↦ by ring

/-- Diminishing increments $d_{i + 1} \le d_i$. -/
theorem subspaceDeltaStep_antitone (W : PMF (Submodule F V)) (i : ℕ) :
    subspaceDeltaStep W (i + 1) ≤ subspaceDeltaStep W i := by
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  have hstep : ∀ k : ℕ, subspaceDeltaStep W k =
      ∑ S, ∑ G, (supPowPMF W k S).toReal * (W G).toReal *
        ((Module.finrank F ↥(S ⊔ G) : ℝ) - Module.finrank F S) := fun k ↦ by
    rw [subspaceDeltaStep, supPowPMF, subspacePMFDim_bind_map, subspacePMFDim, tsum_fintype]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun S _ ↦ (sum_pmf_drop W _ _ fun G ↦ by ring).symm
  rw [hstep (i + 1), hstep i, show (∑ S, ∑ G', (supPowPMF W (i + 1) S).toReal * (W G').toReal *
      ((Module.finrank F ↥(S ⊔ G') : ℝ) - Module.finrank F S)) =
      ∑ S, ∑ G, ∑ G', (supPowPMF W i S).toReal * (W G).toReal * (W G').toReal *
        ((Module.finrank F ↥(S ⊔ G ⊔ G') : ℝ) - Module.finrank F ↥(S ⊔ G)) by
    rw [sum_pmf_prod_mul, supPowPMF, sum_pmf_bind_mul]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [sum_pmf_map_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun G' _ ↦ by ring,
    show (∑ S, ∑ G', (supPowPMF W i S).toReal * (W G').toReal *
      ((Module.finrank F ↥(S ⊔ G') : ℝ) - Module.finrank F S)) =
      ∑ S, ∑ G, ∑ G', (supPowPMF W i S).toReal * (W G).toReal * (W G').toReal *
        ((Module.finrank F ↥(S ⊔ G') : ℝ) - Module.finrank F S) by
    refine Finset.sum_congr rfl fun S _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun G' _ ↦ (sum_pmf_drop W _ _ fun G ↦ by ring).symm]
  refine Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun G _ ↦ Finset.sum_le_sum fun G' _ ↦ ?_
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (S ⊔ G) (S ⊔ G')
  have hinf := Submodule.finrank_mono (le_inf le_sup_left le_sup_left : S ≤ (S ⊔ G) ⊓ (S ⊔ G'))
  rw [show (S ⊔ G) ⊔ (S ⊔ G') = S ⊔ G ⊔ G' by
    rw [sup_assoc, sup_left_comm G S G', ← sup_assoc S S, sup_idem, ← sup_assoc]] at hmod
  have hreal : (Module.finrank F ↥(S ⊔ G ⊔ G') : ℝ) + Module.finrank F S ≤
      (Module.finrank F ↥(S ⊔ G) : ℝ) + Module.finrank F ↥(S ⊔ G') := by
    exact_mod_cast (by omega : Module.finrank F ↥(S ⊔ G ⊔ G') + Module.finrank F S ≤
      Module.finrank F ↥(S ⊔ G) + Module.finrank F ↥(S ⊔ G'))
  exact mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)

private lemma subspacePMFDim_infSupPowPMF (W : PMF (Submodule F V)) (i : ℕ) :
    subspacePMFDim (infSupPowPMF W i) = subspaceDeltaStep W 0 - subspaceDeltaStep W i := by
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  have hpt : ∀ G₀ S : Submodule F V,
      (Module.finrank F ↥(G₀ ⊓ S) : ℝ) =
        (Module.finrank F G₀ : ℝ) + Module.finrank F S - Module.finrank F ↥(G₀ ⊔ S) := fun G₀ S ↦ by
    have hreal : (Module.finrank F ↥(G₀ ⊔ S) : ℝ) + Module.finrank F ↥(G₀ ⊓ S) =
        (Module.finrank F G₀ : ℝ) + Module.finrank F S := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq G₀ S
    linarith
  rw [subspaceDeltaStep_zero, subspaceDeltaStep, show subspacePMFDim (infSupPowPMF W i) =
      subspacePMFDim W + subspacePMFDim (supPowPMF W i) - subspacePMFDim (supPowPMF W (i + 1)) by
    rw [infSupPowPMF, subspacePMFDim_bind_map, ← supPowPMF_succ_comm W i, subspacePMFDim_bind_map,
      subspacePMFDim, subspacePMFDim, tsum_fintype, tsum_fintype]
    simp_rw [hpt, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun G₀ _ ↦ sum_pmf_drop (supPowPMF W i) _ _ fun S ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ ↦ sum_pmf_drop W _ _ fun G₀ ↦ by ring]
  ring

/-- $\mathrm{dist}(\mathcal{W}^{(i)}, \mathcal{W}) \le d_i$. -/
theorem subspacePMFDist_infSupPowPMF_le (W : PMF (Submodule F V)) (i : ℕ) :
    subspacePMFDist (infSupPowPMF W i) W ≤ subspaceDeltaStep W i := by
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  let π := W.bind fun G₀ ↦ (supPowPMF W i).map fun S ↦ (G₀ ⊓ S, G₀)
  have hπ : IsCoupling (infSupPowPMF W i) W π :=
    ⟨by simp [π, infSupPowPMF, PMF.map_bind, PMF.map_comp, Function.comp_def],
     by simp [π, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const_fn, PMF.bind_pure]⟩
  refine (subspacePMFDist_le_of_coupling hπ).trans_eq ?_
  rw [tsum_fintype, sum_pmf_bind_mul]
  have h1 : (∑ G₀, (W G₀).toReal * ∑ p : Submodule F V × Submodule F V,
        (((supPowPMF W i).map fun S ↦ (G₀ ⊓ S, G₀)) p).toReal * (subspaceDist p.1 p.2 : ℝ)) =
      subspacePMFDim W - subspacePMFDim (infSupPowPMF W i) := by
    rw [infSupPowPMF, subspacePMFDim_bind_map, sum_pmf_prod_mul, subspacePMFDim, tsum_fintype]
    simp_rw [sum_pmf_map_mul, subspaceDist_of_le (inf_le_left : _ ⊓ _ ≤ _),
      Nat.cast_sub (Submodule.finrank_mono (inf_le_left : _ ⊓ _ ≤ _)), mul_sub,
      Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun G₀ _ ↦ by rw [sum_pmf_mul_const]
  rw [h1, subspacePMFDim_infSupPowPMF, subspaceDeltaStep_zero]; ring

/-- Variance bound $\Delta \mathcal{W}^{(i)} \le 2 d_1 + 2 d_i - 4 d_{i + 1}$. -/
theorem subspacePMFDelta_infSupPowPMF_le (W : PMF (Submodule F V)) (i : ℕ) :
    subspacePMFDelta (infSupPowPMF W i) ≤
      2 * subspaceDeltaStep W 1 + 2 * subspaceDeltaStep W i - 4 * subspaceDeltaStep W (i + 1) := by
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  let Q := supPowPMF W i; let U := infSupPowPMF W i
  have hΔ : subspacePMFDelta U = 2 * subspacePMFDim U -
      2 * ∑ A, ∑ B, (U A).toReal * (U B).toReal * (Module.finrank F ↥(A ⊓ B) : ℝ) := by
    rw [subspacePMFDelta, tsum_fintype]
    simp_rw [tsum_fintype, subspaceDist_cast_inf, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, subspacePMFDim, tsum_fintype]
    rw [sum_pmf_pair_left, sum_pmf_pair_right, sum_pmf_pair_two]; ring
  have hexpand : (∑ A, ∑ B, (U A).toReal * (U B).toReal * (Module.finrank F ↥(A ⊓ B) : ℝ)) =
      ∑ G₀, ∑ G₀', ∑ S, ∑ S', (W G₀).toReal * (W G₀').toReal * (Q S).toReal * (Q S').toReal *
        (Module.finrank F ↥((G₀ ⊓ S) ⊓ (G₀' ⊓ S')) : ℝ) := by
    rw [sum_pmf_prod_mul, show U = W.bind fun G₀ ↦ Q.map fun S ↦ G₀ ⊓ S from rfl, sum_pmf_bind_mul]
    refine Finset.sum_congr rfl fun G₀ _ ↦ ?_
    rw [sum_pmf_map_mul]; simp_rw [sum_pmf_bind_mul, sum_pmf_map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun G₀' _ ↦ Finset.sum_congr rfl fun S _ ↦
      Finset.sum_congr rfl fun S' _ ↦ by ring
  have hinf_exp : ∀ k : ℕ, (∑ A, ∑ B, (W A).toReal * (supPowPMF W k B).toReal *
      (Module.finrank F ↥(A ⊓ B) : ℝ)) = subspaceDeltaStep W 0 - subspaceDeltaStep W k := fun k ↦ by
    rw [← subspacePMFDim_infSupPowPMF W k, infSupPowPMF, subspacePMFDim_bind_map]
  have hinf_next : (∑ G₀, ∑ G₀', ∑ S, (W G₀).toReal * (W G₀').toReal * (Q S).toReal *
        (Module.finrank F ↥(G₀' ⊓ (G₀ ⊔ S)) : ℝ)) =
      subspaceDeltaStep W 0 - subspaceDeltaStep W (i + 1) := by
    rw [← hinf_exp (i + 1), ← supPowPMF_succ_comm W i, sum_pmf_prod_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun G₀' _ ↦ ?_
    rw [sum_pmf_bind_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun G₀ _ ↦ ?_
    rw [sum_pmf_map_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  have hlb : subspaceDeltaStep W 0 - subspaceDeltaStep W 1 -
      2 * (subspaceDeltaStep W i - subspaceDeltaStep W (i + 1)) ≤
      ∑ A, ∑ B, (U A).toReal * (U B).toReal * (Module.finrank F ↥(A ⊓ B) : ℝ) := by
    rw [hexpand]
    refine le_trans ?_ (Finset.sum_le_sum fun G₀ _ ↦ Finset.sum_le_sum fun G₀' _ ↦
      Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun S' _ ↦
        mul_le_mul_of_nonneg_left (finrank_four_inf_ge G₀ G₀' S S')
          (mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsw : ∀ f : Submodule F V → Submodule F V → Submodule F V → ℝ,
        (∑ G₀, ∑ G₀', ∑ S, ∑ S', (W G₀).toReal * (W G₀').toReal * (Q S).toReal * (Q S').toReal *
          f G₀ G₀' S') = ∑ G₀, ∑ G₀', ∑ S, ∑ S', (W G₀).toReal * (W G₀').toReal * (Q S).toReal *
          (Q S').toReal * f G₀ G₀' S := fun f ↦ Finset.sum_congr rfl fun G₀ _ ↦
      Finset.sum_congr rfl fun G₀' _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun S' _ ↦
          by ring
    rw [hsw fun _ G₀' S ↦ (Module.finrank F ↥(G₀' ⊓ S) : ℝ),
      hsw fun G₀ G₀' S ↦ (Module.finrank F ↥(G₀' ⊓ (G₀ ⊔ S)) : ℝ),
      show (∑ G₀, ∑ G₀', ∑ S, ∑ S', (W G₀).toReal * (W G₀').toReal * (Q S).toReal * (Q S').toReal *
          (Module.finrank F ↥(G₀ ⊓ G₀') : ℝ)) = subspaceDeltaStep W 0 - subspaceDeltaStep W 1 by
        rw [← hinf_exp 1, supPowPMF_one]; exact Finset.sum_congr rfl fun G₀ _ ↦
          Finset.sum_congr rfl fun G₀' _ ↦ sum_pmf_drop Q _ _ fun S ↦ sum_pmf_drop Q _ _ fun S' ↦
            by ring,
      show (∑ G₀, ∑ G₀', ∑ S, ∑ S', (W G₀).toReal * (W G₀').toReal * (Q S).toReal * (Q S').toReal *
          (Module.finrank F ↥(G₀' ⊓ S) : ℝ)) = subspaceDeltaStep W 0 - subspaceDeltaStep W i by
        rw [← hinf_exp i, Finset.sum_comm]; refine Finset.sum_congr rfl fun G₀' _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ ↦
          sum_pmf_drop W _ _ fun G₀ ↦ sum_pmf_drop Q _ _ fun S' ↦ by ring,
      show (∑ G₀, ∑ G₀', ∑ S, ∑ S', (W G₀).toReal * (W G₀').toReal * (Q S).toReal * (Q S').toReal *
          (Module.finrank F ↥(G₀' ⊓ (G₀ ⊔ S)) : ℝ)) =
          subspaceDeltaStep W 0 - subspaceDeltaStep W (i + 1) by
        rw [← hinf_next]; exact Finset.sum_congr rfl fun G₀ _ ↦ Finset.sum_congr rfl fun G₀' _ ↦
          Finset.sum_congr rfl fun S _ ↦ sum_pmf_drop Q _ _ fun S' ↦ by ring]
    linarith
  rw [hΔ, subspacePMFDim_infSupPowPMF W i]; linarith

private lemma one_step_contraction (T : Set (V ≃ₗ[F] V)) (W : PMF (Submodule F V))
    (hW : IsSubspacePMFInv T W) :
    ∃ W' : PMF (Submodule F V), IsSubspacePMFInv T W' ∧
      subspacePMFDelta W' ≤ (8 / 9 : ℝ) * subspacePMFDelta W ∧
      subspacePMFDist W W' ≤ subspacePMFDelta W / 2 := by
  have hΔ := subspacePMFDelta_eq_two_mul_step_one W; have hd21 := subspaceDeltaStep_antitone W 1
  by_cases h1 : (5 / 9 : ℝ) * subspaceDeltaStep W 1 ≤ subspaceDeltaStep W 2
  · exact ⟨infSupPowPMF W 1, isSubspacePMFInv_infSupPowPMF hW 1,
      by linarith [subspacePMFDelta_infSupPowPMF_le W 1],
      by rw [subspacePMFDist_comm]; linarith [subspacePMFDist_infSupPowPMF_le W 1]⟩
  · by_cases h2 : (1 / 3 : ℝ) * subspaceDeltaStep W 1 ≤ subspaceDeltaStep W 3
    · exact ⟨infSupPowPMF W 2, isSubspacePMFInv_infSupPowPMF hW 2,
        by linarith [subspacePMFDelta_infSupPowPMF_le W 2],
        by rw [subspacePMFDist_comm]; linarith [subspacePMFDist_infSupPowPMF_le W 2]⟩
    · exact ⟨supTwoPMF W, isSubspacePMFInv_supPowPMF hW 2,
        by linarith [subspacePMFDelta_supTwoPMF W],
        by rw [subspacePMFDist_comm]; linarith [subspacePMFDist_supTwoPMF_le W]⟩

private lemma exists_high_prob_atom (U : PMF (Submodule F V)) :
    ∃ G₀ : Submodule F V, 1 - subspacePMFDelta U ≤ (U G₀).toReal := by
  classical
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  obtain ⟨G₀, _, hmax⟩ := Finset.exists_max_image univ (fun G ↦ (U G).toReal) ⟨⊥, mem_univ _⟩
  refine ⟨G₀, ?_⟩
  have hle : 1 - (U G₀).toReal ≤ subspacePMFDelta U := by
    rw [subspacePMFDelta, tsum_fintype]
    calc 1 - (U G₀).toReal = ∑ G, (U G).toReal * (1 - (U G₀).toReal) := (sum_pmf_mul_const U _).symm
      _ ≤ ∑ G, (U G).toReal * (1 - (U G).toReal) := Finset.sum_le_sum fun G _ ↦
            mul_le_mul_of_nonneg_left (by linarith [hmax G (mem_univ G)]) ENNReal.toReal_nonneg
      _ = ∑ G, (U G).toReal * ∑ G' ∈ univ.erase G, (U G').toReal := Finset.sum_congr rfl fun G _ ↦
            by have hs := U.sum_toReal_eq_one; rw [← add_sum_erase _ _ (mem_univ G)] at hs
               congr 1; linarith
      _ ≤ ∑ G, ∑' G', (U G).toReal * (U G').toReal * (subspaceDist G G' : ℝ) :=
            Finset.sum_le_sum fun G _ ↦ by
              rw [tsum_fintype, ← add_sum_erase _ _ (mem_univ G), subspaceDist_self, Nat.cast_zero,
                mul_zero, zero_add, Finset.mul_sum]
              refine Finset.sum_le_sum fun G' hG' ↦ ?_
              have h1 : (1 : ℝ) ≤ subspaceDist G G' := by
                exact_mod_cast one_le_subspaceDist_of_ne (ne_of_mem_erase hG').symm
              nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := U G))
                (ENNReal.toReal_nonneg (a := U G'))]
  linarith

/-- Small orbit localization: for any `T`-invariant distribution `W` over subspaces of a
finite-dimensional vector space `V` over a finite field `F`, there exists a `T`-invariant subspace
`Gstar` with $\mathbb{E}_{G \sim W}[\mathrm{dist}(G, G^\star)] \le \frac{9}{2} \Delta W$. -/
theorem nearSymSubspace (T : Set (V ≃ₗ[F] V)) (W : PMF (Submodule F V))
    (hW : IsSubspacePMFInv T W) :
    ∃ Gstar : Submodule F V, (∀ t ∈ T, Gstar.map t.toLinearMap = Gstar) ∧
      (∑' G : Submodule F V, (W G).toReal * (subspaceDist G Gstar : ℝ)) ≤
        (9 / 2 : ℝ) * subspacePMFDelta W := by
  classical
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  let Wseq : ℕ → {U : PMF (Submodule F V) // IsSubspacePMFInv T U} := Nat.rec ⟨W, hW⟩ fun _ c ↦
    ⟨(one_step_contraction T c.1 c.2).choose, (one_step_contraction T c.1 c.2).choose_spec.1⟩
  have hΔ_nonneg : 0 ≤ subspacePMFDelta W := tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
  have hΔ_pow : ∀ k, subspacePMFDelta (Wseq k).1 ≤ (8 / 9 : ℝ) ^ k * subspacePMFDelta W := by
    intro k; induction k with
    | zero => simp [Wseq]
    | succ k ih =>
      have := (one_step_contraction T (Wseq k).1 (Wseq k).2).choose_spec.2.1
      rw [pow_succ']; linarith
  have hdist_le : ∀ k, subspacePMFDist W (Wseq k).1 ≤
      (9 / 2 : ℝ) * (1 - (8 / 9 : ℝ) ^ k) * subspacePMFDelta W := fun k ↦ by
    induction k with
    | zero => simp [Wseq]
    | succ k ih =>
      have := (one_step_contraction T (Wseq k).1 (Wseq k).2).choose_spec.2.2
      have := subspacePMFDist_triangle W (Wseq k).1 (Wseq (k + 1)).1
      have := hΔ_pow k; rw [pow_succ']; linarith
  let Sinv := Finset.univ.filter fun G : Submodule F V ↦ ∀ t ∈ T, G.map t.toLinearMap = G
  obtain ⟨Gstar, hGstar_mem, hGstar_min⟩ := Finset.exists_min_image Sinv
    (fun G ↦ subspacePMFDist W (PMF.pure G))
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ Submodule.map_bot _⟩⟩
  refine ⟨Gstar, (Finset.mem_filter.mp hGstar_mem).2, ?_⟩
  rw [← subspacePMFDist_pure_right]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let M : ℝ := max (subspacePMFDelta W) 1 * ((Module.finrank F V : ℝ) + 1)
  have hM_pos : 0 < M := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (div_pos (lt_min (show (0 : ℝ) < 1 / 2 by norm_num) hε) hM_pos)
    (show (8 / 9 : ℝ) < 1 by norm_num)
  have hk_mul : (8 / 9 : ℝ) ^ k * M < min (1 / 2) ε := (lt_div_iff₀ hM_pos).mp hk
  have hdim_nn : (0 : ℝ) ≤ Module.finrank F V := Nat.cast_nonneg _
  have hΔk_lt_half : subspacePMFDelta (Wseq k).1 < 1 / 2 :=
    lt_of_le_of_lt ((hΔ_pow k).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [le_max_left (subspacePMFDelta W) 1, le_max_right (subspacePMFDelta W) 1])
      (by positivity))) (lt_of_lt_of_le hk_mul (min_le_left _ _))
  obtain ⟨Gk, hGk_prob⟩ := exists_high_prob_atom (Wseq k).1
  have hGk_inv : Gk ∈ Sinv := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ↦ ?_⟩; by_contra hne
    have heq : ((Wseq k).1 (Gk.map t.toLinearMap)).toReal = ((Wseq k).1 Gk).toReal := by
      rw [← (Wseq k).2 t ht Gk]
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun G ↦ ((Wseq k).1 G).toReal)
      (Finset.subset_univ ({Gk, Gk.map t.toLinearMap} : Finset (Submodule F V)))
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    rw [Finset.sum_pair (Ne.symm hne), (Wseq k).1.sum_toReal_eq_one] at hsum_le; linarith
  have hdist_k_pure : subspacePMFDist (Wseq k).1 (PMF.pure Gk) ≤ ε := by
    rw [subspacePMFDist_pure_right, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ Gk),
      subspaceDist_self, Nat.cast_zero, mul_zero, zero_add]
    calc ∑ G ∈ Finset.univ.erase Gk, ((Wseq k).1 G).toReal * (subspaceDist G Gk : ℝ)
        ≤ ∑ G ∈ Finset.univ.erase Gk, ((Wseq k).1 G).toReal * (Module.finrank F V : ℝ) :=
          Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast subspaceDist_le_finrank G Gk) ENNReal.toReal_nonneg
      _ = (1 - ((Wseq k).1 Gk).toReal) * (Module.finrank F V : ℝ) := by
          rw [← Finset.sum_mul]; have hs := (Wseq k).1.sum_toReal_eq_one
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Gk)] at hs; congr 1; linarith
      _ ≤ subspacePMFDelta (Wseq k).1 * (Module.finrank F V : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hdim_nn
      _ ≤ (8 / 9 : ℝ) ^ k * M := by
          have := mul_le_mul_of_nonneg_right (hΔ_pow k) hdim_nn
          have := mul_le_mul_of_nonneg_left (show subspacePMFDelta W * (Module.finrank F V : ℝ) ≤ M
            by nlinarith [le_max_left (subspacePMFDelta W) 1, le_max_right (subspacePMFDelta W) 1])
            (show (0 : ℝ) ≤ (8 / 9 : ℝ) ^ k by positivity)
          linarith
      _ ≤ ε := (lt_of_lt_of_le hk_mul (min_le_right _ _)).le
  have := hGstar_min Gk hGk_inv; have := subspacePMFDist_triangle W (Wseq k).1 (PMF.pure Gk)
  have := hdist_le k; have : 0 ≤ (8 / 9 : ℝ) ^ k * subspacePMFDelta W := by positivity
  linarith

/-- Specialization of `nearSymSubspace` to `Fin n → F`. -/
theorem nearSymSubspace_fin (n : ℕ) (T : Set ((Fin n → F) ≃ₗ[F] (Fin n → F)))
    (W : PMF (Submodule F (Fin n → F))) (hW : IsSubspacePMFInv T W) :
    ∃ Gstar : Submodule F (Fin n → F), (∀ t ∈ T, Gstar.map t.toLinearMap = Gstar) ∧
      (∑' G : Submodule F (Fin n → F), (W G).toReal * (subspaceDist G Gstar : ℝ)) ≤
        (9 / 2 : ℝ) * subspacePMFDelta W :=
  nearSymSubspace T W hW

end OrbitProofs

end SmallOrbitLocalization

/-! ### 4. Corollary `cor:general_dist_bound` -/

section GeneralDistBound

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma finite_linearEquiv : Finite (V ≃ₗ[F] V) := by
  have : Finite V := finite_vectorSpace (F := F)
  exact Finite.of_injective (fun e : V ≃ₗ[F] V ↦ (e : V → V)) DFunLike.coe_injective

/-- Supremum-form orbit distance bound: for any finite subgroup `T ≤ GL(V)` and subspace `G`,
there exists a `T`-invariant subspace `Gstar` with
$\mathrm{dist}(G, G^\star) \le \frac{9}{2} \max_{t \in T} \mathrm{dist}(G, t G)$. -/
theorem cor_general_dist_bound_sup' (T : Subgroup (V ≃ₗ[F] V)) [Fintype T] (G : Submodule F V) :
    ∃ Gstar : Submodule F V, (∀ t ∈ T, Gstar.map t.toLinearMap = Gstar) ∧
      (subspaceDist G Gstar : ℝ) ≤ (9 / 2 : ℝ) * (Finset.univ.sup' ⟨1, Finset.mem_univ _⟩
        fun t : T ↦ (subspaceDist G (G.map t.1.toLinearMap) : ℝ)) := by
  have : Finite (Submodule F V) := finite_submodule
  let _ : Fintype (Submodule F V) := Fintype.ofFinite _
  let W := (PMF.uniformFintype T).map fun t : T ↦ G.map t.1.toLinearMap
  have hW_inv : IsSubspacePMFInv (T : Set (V ≃ₗ[F] V)) W := by
    rw [isSubspacePMFInv_iff_map]; intro t ht
    let L : Equiv.Perm T := Equiv.mulLeft ⟨t, ht⟩
    have hunif : (PMF.uniformFintype T).map L = PMF.uniformFintype T := by
      ext s; conv_lhs => rw [show s = L (L.symm s) from (L.apply_symm_apply s).symm]
      classical
      rw [PMF.map_apply, tsum_eq_single (L.symm s)]
      · simp [PMF.uniformFintype_apply]
      · intro x hx; exact ite_eq_right fun h ↦ hx (L.injective h.symm)
    rw [show W.map (fun H ↦ H.map t.toLinearMap) =
        ((PMF.uniformFintype T).map L).map fun s : T ↦ G.map s.1.toLinearMap by
      rw [PMF.map_comp, PMF.map_comp]; congr 1; funext s
      change (G.map s.1.toLinearMap).map t.toLinearMap = G.map (t * s.1).toLinearMap
      rw [← Submodule.map_comp]; rfl, hunif]
  obtain ⟨Gstar, hGstar_inv, hbound⟩ := nearSymSubspace (T : Set (V ≃ₗ[F] V)) W hW_inv
  refine ⟨Gstar, hGstar_inv, ?_⟩
  have hlhs : (∑' H, (W H).toReal * (subspaceDist H Gstar : ℝ)) = (subspaceDist G Gstar : ℝ) := by
    rw [tsum_fintype, sum_pmf_map_mul]
    exact sum_pmf_drop (PMF.uniformFintype T) _ _ fun t ↦ by
      congr 1; conv_lhs => rw [← hGstar_inv t.1 t.2]
      exact congrArg Nat.cast (subspaceDist_map t.1 G Gstar)
  let M : ℝ := Finset.univ.sup' ⟨1, Finset.mem_univ _⟩
    fun t : T ↦ (subspaceDist G (G.map t.1.toLinearMap) : ℝ)
  have hrhs : subspacePMFDelta W ≤ M := by
    rw [subspacePMFDelta, tsum_fintype]; simp_rw [tsum_fintype]
    rw [sum_pmf_prod_mul, show W = (PMF.uniformFintype T).map fun t : T ↦ G.map t.1.toLinearMap
        from rfl, sum_pmf_map_mul]
    simp_rw [sum_pmf_map_mul, ← sum_pmf_prod_mul]
    calc _ ≤ ∑ t₁ : T, ∑ t₂ : T,
            (PMF.uniformFintype T t₁).toReal * (PMF.uniformFintype T t₂).toReal * M := by
          refine Finset.sum_le_sum fun t₁ _ ↦ Finset.sum_le_sum fun t₂ _ ↦
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          rw [show subspaceDist (G.map t₁.1.toLinearMap) (G.map t₂.1.toLinearMap) =
              subspaceDist G (G.map (t₁⁻¹ * t₂).1.toLinearMap) by
            rw [← subspaceDist_map t₁.1.symm, map_symm_map]; congr 1
            rw [← Submodule.map_comp]; rfl]
          exact Finset.le_sup' (f := fun t : T ↦ (subspaceDist G (G.map t.1.toLinearMap) : ℝ))
            (Finset.mem_univ (t₁⁻¹ * t₂))
      _ = M := sum_pmf_drop (PMF.uniformFintype T) _ _ fun t₁ ↦
            sum_pmf_drop (PMF.uniformFintype T) _ _ fun t₂ ↦ by ring
  rw [hlhs] at hbound; linarith

/-- Existential-form orbit distance bound: for any subgroup `T ≤ GL(V)` and subspace `G`, there
exist a `T`-invariant subspace `Gstar` and `t ∈ T` with
$\mathrm{dist}(G, G^\star) \le \frac{9}{2} \mathrm{dist}(G, t G)$. -/
theorem cor_general_dist_bound (T : Subgroup (V ≃ₗ[F] V)) (G : Submodule F V) :
    ∃ Gstar : Submodule F V, (∀ t ∈ T, Gstar.map t.toLinearMap = Gstar) ∧
      ∃ t ∈ T, (subspaceDist G Gstar : ℝ) ≤
        (9 / 2 : ℝ) * (subspaceDist G (G.map t.toLinearMap) : ℝ) := by
  have : Finite (V ≃ₗ[F] V) := finite_linearEquiv
  let _ : Fintype T := Fintype.ofFinite T
  obtain ⟨Gstar, hinv, hle⟩ := cor_general_dist_bound_sup' T G
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' ⟨1, Finset.mem_univ _⟩
    (fun s : T ↦ (subspaceDist G (G.map s.1.toLinearMap) : ℝ))
  exact ⟨Gstar, hinv, t.1, t.2, ht ▸ hle⟩

/-- Specialization of `cor_general_dist_bound` to `Fin n → F`. -/
theorem cor_general_dist_bound_fin (n : ℕ) (T : Subgroup ((Fin n → F) ≃ₗ[F] (Fin n → F)))
    (G : Submodule F (Fin n → F)) :
    ∃ Gstar : Submodule F (Fin n → F), (∀ t ∈ T, Gstar.map t.toLinearMap = Gstar) ∧
      ∃ t ∈ T, (subspaceDist G Gstar : ℝ) ≤
        (9 / 2 : ℝ) * (subspaceDist G (G.map t.toLinearMap) : ℝ) :=
  cor_general_dist_bound T G

end GeneralDistBound

/-! ### 5. Claim 6.7: Irreducibility of $\mathrm{GL}_m(\mathbb{F}_2)$ on $\mathcal{P}_{m, r}$ -/

section Irreducibility

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

/-- Permutation matrix in `GL (Fin m) (ZMod 2)` with `(permGL σ).val *ᵥ x = x ∘ σ`. -/
def permGL {m : ℕ} (σ : Equiv.Perm (Fin m)) : GL (Fin m) (ZMod 2) where
  val := Matrix.of fun a b ↦ if b = σ a then 1 else 0
  inv := Matrix.of fun a b ↦ if b = σ.symm a then 1 else 0
  val_inv := by
    ext a c; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a) (fun b _ hb ↦ by simp [hb]) (by simp)]; simp [eq_comm]
  inv_val := by
    ext a c; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm a) (fun b _ hb ↦ by simp [hb]) (by simp)]; simp [eq_comm]

@[simp] theorem permGL_mulVec {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m → ZMod 2) (a : Fin m) :
    ((permGL σ).val *ᵥ x) a = x (σ a) := by
  simp only [Matrix.mulVec, dotProduct, permGL, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ a) (fun b _ hb ↦ by simp [hb]) (by simp)]; simp

/-- Coordinate-swap transformation $T_{i, j} \in \mathrm{GL}_m(\mathbb{F}_2)$. -/
def swapGL {m : ℕ} (i j : Fin m) : GL (Fin m) (ZMod 2) := permGL (Equiv.swap i j)

private lemma sum_pair_disj_zero {m : ℕ} {i j : Fin m} (hij : i ≠ j) (f : Fin m → ZMod 2) :
    (∑ b : Fin m, (if b = i ∨ b = j then (1 : ZMod 2) else 0) * f b) = f i + f j := by
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin m))) (fun b _ hb ↦ by
    have : ¬(b = i ∨ b = j) := by simpa using hb
    simp [this]), Finset.sum_pair hij]; simp

/-- Shear-swap transformation $T'_{i, j} \in \mathrm{GL}_m(\mathbb{F}_2)$ mapping
$x_i \mapsto x_i + x_j$, $x_j \mapsto x_i$, and fixing all other coordinates. -/
def shearSwapGL {m : ℕ} {i j : Fin m} (hij : i ≠ j) : GL (Fin m) (ZMod 2) where
  val := Matrix.of fun a b ↦
    if a = i then (if b = i ∨ b = j then 1 else 0)
    else if a = j then (if b = i then 1 else 0) else if b = a then 1 else 0
  inv := Matrix.of fun a b ↦
    if a = i then (if b = j then 1 else 0)
    else if a = j then (if b = i ∨ b = j then 1 else 0) else if b = a then 1 else 0
  val_inv := by
    ext a c; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hai : a = i
    · subst a; simp only [↓reduceIte]; rw [sum_pair_disj_zero hij]
      by_cases hci : c = i; · subst c; simp [hij, hij.symm]
      · by_cases hcj : c = j; · subst c; simp [hij, hij.symm, CharTwo.add_self_eq_zero]
        · simp [hij.symm, hci, hcj, Ne.symm]
    · by_cases haj : a = j
      · subst a; simp only [hij.symm, ↓reduceIte]
        rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]; simp [eq_comm]
      · simp only [hai, haj, ↓reduceIte]
        rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]; simp [hai, haj, eq_comm]
  inv_val := by
    ext a c; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hai : a = i
    · subst a; simp only [↓reduceIte]
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]; simp [hij.symm, eq_comm]
    · by_cases haj : a = j
      · subst a; simp only [hij.symm, ↓reduceIte]; rw [sum_pair_disj_zero hij]
        by_cases hci : c = i; · subst c; simp [hij, hij.symm, CharTwo.add_self_eq_zero]
        · by_cases hcj : c = j; · subst c; simp [hij.symm]
          · simp [hij.symm, hci, hcj, Ne.symm]
      · simp only [hai, haj, ↓reduceIte]
        rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]; simp [hai, haj, eq_comm]

theorem shearSwapGL_mulVec {m : ℕ} {i j : Fin m} (hij : i ≠ j) (x : Fin m → ZMod 2) (a : Fin m) :
    ((shearSwapGL hij).val *ᵥ x) a =
      if a = i then x i + x j else if a = j then x i else x a := by
  simp only [Matrix.mulVec, dotProduct, shearSwapGL, Matrix.of_apply]
  by_cases hai : a = i
  · subst a; simp only [↓reduceIte]; exact sum_pair_disj_zero hij x
  · by_cases haj : a = j
    · subst a; simp only [hij.symm, ↓reduceIte]
      rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
    · simp only [hai, haj, ↓reduceIte]
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]; simp

private lemma prod_shearSwap_of_not_mem {m : ℕ} {i j : Fin m} (hij : i ≠ j) (x : Fin m → ZMod 2)
    {T : Finset (Fin m)} (hi : i ∉ T) (hj : j ∉ T) :
    (∏ k ∈ T, ((shearSwapGL hij).val *ᵥ x) k) = ∏ k ∈ T, x k :=
  Finset.prod_congr rfl fun k hk ↦ by
    rw [shearSwapGL_mulVec hij x k, ite_eq_right (fun h : k = i ↦ hi (h ▸ hk)),
      ite_eq_right (fun h : k = j ↦ hj (h ▸ hk))]

private lemma image_swap_of_mem_not_mem {m : ℕ} {i j : Fin m} {T : Finset (Fin m)}
    (hi : i ∈ T) (hj : j ∉ T) : T.image (Equiv.swap i j) = insert j (T.erase i) := by
  ext k; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_cases h1 : a = i; · subst h1; left; simp
    · right; rw [Equiv.swap_apply_of_ne_of_ne h1 (fun h : a = j ↦ hj (h ▸ ha))]; exact ⟨h1, ha⟩
  · rintro (rfl | ⟨hki, hkT⟩)
    · exact ⟨i, hi, by simp⟩
    · exact ⟨k, hkT, Equiv.swap_apply_of_ne_of_ne hki (fun h : k = j ↦ hj (h ▸ hkT))⟩

private lemma gEval_permGL (m : ℕ) (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) :
    gEval m (permGL σ) (monomialEval S) = monomialEval (S.image σ) := funext fun x ↦ by
  rw [gEval_apply, monomialEval_def, monomialEval_def,
    Finset.prod_image (fun _ _ _ _ h ↦ σ.injective h)]
  exact Finset.prod_congr rfl fun k _ ↦ permGL_mulVec σ x k

private lemma gCoefR_single_eq (m r : ℕ) (A : GL (Fin m) (ZMod 2)) (S : layerSet m r) :
    gCoefR m r A (Pi.single S 1) =
      projFull (layerSet m r) ((rmEncoder m).symm (gEval m A (monomialEval S.1))) := by
  rw [gCoefR_apply, gCoef_apply, show inclFull (layerSet m r) (Pi.single S 1) = Pi.single S.1 1 by
    ext T; by_cases hT : T ∈ layerSet m r
    · simp only [inclFull_apply, hT, ↓reduceDIte]
      by_cases hEq : T = S.1; · subst hEq; simp
      · rw [Pi.single_eq_of_ne (show (⟨T, hT⟩ : layerSet m r) ≠ S from fun h ↦ hEq (congrArg
          Subtype.val h)), Pi.single_eq_of_ne hEq]
    · simp only [inclFull_apply, hT, ↓reduceDIte]
      rw [Pi.single_eq_of_ne (show T ≠ S.1 from fun h ↦ hT (h ▸ S.2))], rmEncoder_single]

private lemma gCoefR_permGL_single (m r : ℕ) (σ : Equiv.Perm (Fin m)) (S : layerSet m r) :
    gCoefR m r (permGL σ) (Pi.single S 1) =
      Pi.single ⟨S.1.image σ, by
        rw [mem_layerSet_iff, Finset.card_image_of_injective _ σ.injective]
        exact mem_layerSet_iff.mp S.2⟩ 1 := by
  have hmem : S.1.image σ ∈ layerSet m r := by
    rw [mem_layerSet_iff, Finset.card_image_of_injective _ σ.injective]
    exact mem_layerSet_iff.mp S.2
  rw [gCoefR_single_eq, gEval_permGL, rmEncoder_symm_monomialEval]
  ext T; simp only [projFull_apply]
  by_cases hEq : T.1 = S.1.image σ
  · have hT : T = ⟨S.1.image σ, hmem⟩ := Subtype.ext hEq; subst hT; simp
  · rw [Pi.single_eq_of_ne hEq,
      Pi.single_eq_of_ne (show T ≠ _ from fun h ↦ hEq (congrArg Subtype.val h))]

private lemma swap_add_shearSwap_single (m r : ℕ) {i j : Fin m} (hij : i ≠ j)
    (S : layerSet m r) :
    gCoefR m r (swapGL i j) (Pi.single S 1) + gCoefR m r (shearSwapGL hij) (Pi.single S 1) =
      if i ∈ S.1 ∧ j ∉ S.1 then Pi.single S 1 else 0 := by
  have hswap : gEval m (swapGL i j) (monomialEval S.1) =
      monomialEval (S.1.image (Equiv.swap i j)) := gEval_permGL m (Equiv.swap i j) S.1
  rw [gCoefR_single_eq, gCoefR_single_eq, ← map_add, ← map_add]
  by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1
  · simp only [hi, hj, not_true_eq_false, and_false, ↓reduceIte]
    rw [show gEval m (swapGL i j) (monomialEval S.1) +
        gEval m (shearSwapGL hij) (monomialEval S.1) = monomialEval (S.1.erase j) by
      ext x
      have himg : S.1.image (Equiv.swap i j) = S.1 := by
        ext k; simp only [Finset.mem_image]
        have hsw : ∀ a ∈ S.1, Equiv.swap i j a ∈ S.1 := fun a ha ↦ by
          by_cases h1 : a = i; · simpa [h1] using hj
          · by_cases h2 : a = j; · simpa [h2] using hi
            · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ hsw a ha,
          fun hk ↦ ⟨Equiv.swap i j k, hsw k hk, Equiv.swap_apply_self i j k⟩⟩
      have hshear : gEval m (shearSwapGL hij) (monomialEval S.1) x =
          monomialEval S.1 x + monomialEval (S.1.erase j) x := by
        rw [gEval_apply, monomialEval_def, ← Finset.mul_prod_erase S.1 _ hj,
          ← Finset.mul_prod_erase (S.1.erase j) _ (Finset.mem_erase.mpr ⟨hij, hi⟩),
          shearSwapGL_mulVec hij x j, shearSwapGL_mulVec hij x i,
          prod_shearSwap_of_not_mem hij x (by simp) (by simp)]
        simp only [hij.symm, ↓reduceIte]
        rw [monomialEval_def, ← Finset.mul_prod_erase S.1 _ hj,
          ← Finset.mul_prod_erase (S.1.erase j) _ (Finset.mem_erase.mpr ⟨hij, hi⟩),
          monomialEval_def,
          ← Finset.mul_prod_erase (S.1.erase j) _ (Finset.mem_erase.mpr ⟨hij, hi⟩)]
        have hx : x i * (x i + x j) = x j * x i + x i := by
          rw [mul_add, zmod2_mul_self, mul_comm (x i) (x j), add_comm]
        calc _ = (x i * (x i + x j)) * ∏ k ∈ (S.1.erase j).erase i, x k := by ring
          _ = (x j * x i + x i) * ∏ k ∈ (S.1.erase j).erase i, x k := by rw [hx]
          _ = _ := by ring
      rw [Pi.add_apply, hswap, himg, hshear, ← add_assoc, CharTwo.add_self_eq_zero, zero_add],
      rmEncoder_symm_monomialEval]
    ext T
    have hne : T.1 ≠ S.1.erase j := fun h ↦ by
      have h1 := mem_layerSet_iff.mp T.2; have h2 := mem_layerSet_iff.mp S.2
      have := Finset.card_pos.mpr ⟨j, hj⟩; rw [h, Finset.card_erase_of_mem hj] at h1; omega
    simp [Pi.single_eq_of_ne hne]
  · simp only [hi, hj, not_false_eq_true, and_self, ↓reduceIte]
    rw [show gEval m (swapGL i j) (monomialEval S.1) +
        gEval m (shearSwapGL hij) (monomialEval S.1) = monomialEval S.1 by
      ext x
      have hshear : gEval m (shearSwapGL hij) (monomialEval S.1) x =
          monomialEval S.1 x + monomialEval (insert j (S.1.erase i)) x := by
        rw [gEval_apply, monomialEval_def, ← Finset.mul_prod_erase S.1 _ hi,
          shearSwapGL_mulVec hij x i, ite_eq_left rfl,
          prod_shearSwap_of_not_mem hij x (by simp) (by simp [hj]), add_mul, monomialEval_def,
          ← Finset.mul_prod_erase S.1 _ hi, monomialEval_def, Finset.prod_insert (by simp [hj])]
      rw [Pi.add_apply, hswap, image_swap_of_mem_not_mem hi hj, hshear,
        add_comm (monomialEval S.1 x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add],
      rmEncoder_symm_monomialEval]
    ext T; simp only [projFull_apply]
    by_cases hEq : T = S; · subst hEq; simp
    · rw [Pi.single_eq_of_ne (show T.1 ≠ S.1 from fun h ↦ hEq (Subtype.ext h)),
        Pi.single_eq_of_ne hEq]
  · simp only [hi, false_and, ↓reduceIte]
    rw [show gEval m (swapGL i j) (monomialEval S.1) +
        gEval m (shearSwapGL hij) (monomialEval S.1) = 0 by
      ext x
      have hshear : gEval m (shearSwapGL hij) (monomialEval S.1) x =
          monomialEval (insert i (S.1.erase j)) x := by
        rw [gEval_apply, monomialEval_def, ← Finset.mul_prod_erase S.1 _ hj,
          shearSwapGL_mulVec hij x j, ite_eq_right hij.symm, ite_eq_left rfl,
          prod_shearSwap_of_not_mem hij x (by simp [hi]) (by simp),
          monomialEval_def, Finset.prod_insert (by simp [hi])]
      rw [Pi.add_apply, Pi.zero_apply, hswap, Equiv.swap_comm, image_swap_of_mem_not_mem hj hi,
        hshear, CharTwo.add_self_eq_zero], map_zero, map_zero]
  · simp only [hi, false_and, ↓reduceIte]
    rw [show gEval m (swapGL i j) (monomialEval S.1) +
        gEval m (shearSwapGL hij) (monomialEval S.1) = 0 by
      ext x; rw [Pi.add_apply, Pi.zero_apply,
        show gEval m (swapGL i j) (monomialEval S.1) x = monomialEval S.1 x by
          rw [gEval_apply, monomialEval_def, monomialEval_def]
          exact Finset.prod_congr rfl fun k hk ↦ by
            rw [swapGL, permGL_mulVec, Equiv.swap_apply_of_ne_of_ne
              (fun h : k = i ↦ hi (h ▸ hk)) (fun h : k = j ↦ hj (h ▸ hk))],
        show gEval m (shearSwapGL hij) (monomialEval S.1) x = monomialEval S.1 x by
          rw [gEval_apply, monomialEval_def, monomialEval_def]
          exact prod_shearSwap_of_not_mem hij x hi hj, CharTwo.add_self_eq_zero],
      map_zero, map_zero]

private lemma swap_add_shearSwap_apply (m r : ℕ) {i j : Fin m} (hij : i ≠ j)
    (v : layerSet m r → ZMod 2) (S : layerSet m r) :
    (gCoefR m r (swapGL i j) v + gCoefR m r (shearSwapGL hij) v) S =
      if i ∈ S.1 ∧ j ∉ S.1 then v S else 0 := by
  have hv : v = ∑ T : layerSet m r, v T • Pi.single T 1 := by
    ext U; rw [Finset.sum_apply, Finset.sum_eq_single U
      (fun T _ hT ↦ by simp [Pi.single_eq_of_ne (Ne.symm hT)]) (by simp)]; simp
  conv_lhs => rw [hv]
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  simp_rw [map_smul, ← smul_add, swap_add_shearSwap_single]
  rw [Finset.sum_apply, Finset.sum_eq_single S]
  · by_cases h : i ∈ S.1 ∧ j ∉ S.1 <;> simp [h]
  · intro T _ hT; by_cases h : i ∈ T.1 ∧ j ∉ T.1 <;> simp [h, Pi.single_eq_of_ne (Ne.symm hT)]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma exists_perm_image_eq {m : ℕ} {I J : Finset (Fin m)} (h : I.card = J.card) :
    ∃ σ : Equiv.Perm (Fin m), I.image σ = J := by
  let e1 : ↥I ≃ ↥J := Fintype.equivOfCardEq (by simp [Fintype.card_coe, h])
  let e2 : ↥(Iᶜ) ≃ ↥(Jᶜ) := Fintype.equivOfCardEq (by simp [Fintype.card_coe, h])
  refine ⟨{
    toFun := fun k ↦ if hk : k ∈ I then (e1 ⟨k, hk⟩).1 else (e2 ⟨k, Finset.mem_compl.mpr hk⟩).1
    invFun := fun k ↦ if hk : k ∈ J then (e1.symm ⟨k, hk⟩).1 else
      (e2.symm ⟨k, Finset.mem_compl.mpr hk⟩).1
    left_inv := fun k ↦ by
      by_cases hk : k ∈ I
      · simp only [hk, ↓reduceDIte, (e1 ⟨k, hk⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      · simp only [hk, Finset.mem_compl.mp (e2 ⟨k, Finset.mem_compl.mpr hk⟩).2, ↓reduceDIte,
          Subtype.coe_eta, Equiv.symm_apply_apply]
    right_inv := fun k ↦ by
      by_cases hk : k ∈ J
      · simp only [hk, ↓reduceDIte, (e1.symm ⟨k, hk⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
      · simp only [hk, Finset.mem_compl.mp (e2.symm ⟨k, Finset.mem_compl.mpr hk⟩).2, ↓reduceDIte,
          Subtype.coe_eta, Equiv.apply_symm_apply] }, ?_⟩
  ext k; simp only [Finset.mem_image, Equiv.coe_fn_mk]
  refine ⟨fun ⟨a, ha, h⟩ ↦ by subst h; simp only [ha, ↓reduceDIte]; exact (e1 ⟨a, ha⟩).2,
    fun hk ↦ ⟨(e1.symm ⟨k, hk⟩).1, (e1.symm ⟨k, hk⟩).2,
      by simp only [(e1.symm ⟨k, hk⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]⟩⟩

/-- Irreducibility of the $\mathrm{GL}_m(\mathbb{F}_2)$ action on homogeneous degree-$r$
coefficients: any subspace of `layerSet m r → ZMod 2` invariant under `gCoefR m r A` for all
`A : GL (Fin m) (ZMod 2)` is either `⊥` or `⊤`. -/
theorem gCoefR_irreducible (m r : ℕ) (G : Submodule (ZMod 2) (layerSet m r → ZMod 2))
    (hG : ∀ A : GL (Fin m) (ZMod 2), G.map (gCoefR m r A).toLinearMap = G) :
    G = ⊥ ∨ G = ⊤ := by
  by_cases hbot : G = ⊥
  · exact Or.inl hbot
  · right
    have hmem_act : ∀ (A : GL (Fin m) (ZMod 2)) {v}, v ∈ G → gCoefR m r A v ∈ G :=
      fun A v hv ↦ by rw [← hG A]; exact ⟨v, hv, rfl⟩
    obtain ⟨v, hvG, hv0⟩ : ∃ v ∈ G, v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbot (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot (ZMod 2)).mpr (hall x hx))
    obtain ⟨S₀, hS₀⟩ : ∃ S₀ : layerSet m r, v S₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (funext hall)
    have hvS₀ : v S₀ = 1 := by
      generalize hb : v S₀ = b at hS₀ ⊢
      fin_cases b
      · exact absurd rfl hS₀
      · rfl
    let stepPair : (layerSet m r → ZMod 2) → (Fin m × Fin m) → (layerSet m r → ZMod 2) :=
      fun acc p ↦ if h : p.1 ≠ p.2 then
        gCoefR m r (swapGL p.1 p.2) acc + gCoefR m r (shearSwapGL h) acc else acc
    have hfold : ∀ (L : List (Fin m × Fin m)) (u : layerSet m r → ZMod 2),
        (∀ p ∈ L, p.1 ≠ p.2) → u ∈ G → L.foldl stepPair u ∈ G ∧
          ∀ S : layerSet m r, (L.foldl stepPair u) S =
            if ∀ p ∈ L, p.1 ∈ S.1 ∧ p.2 ∉ S.1 then u S else 0 := by
      intro L; induction L with
      | nil => intro u _ hu; exact ⟨hu, fun _ ↦ by simp⟩
      | cons p ps ih =>
        intro u hne hu; have hp_ne : p.1 ≠ p.2 := hne p List.mem_cons_self
        have hu' : stepPair u p ∈ G := by
          dsimp only [stepPair]; rw [dite_eq_left hp_ne]
          exact G.add_mem (hmem_act _ hu) (hmem_act _ hu)
        obtain ⟨hmem_ps, hval_ps⟩ :=
          ih (stepPair u p) (fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)) hu'
        refine ⟨hmem_ps, fun S ↦ ?_⟩
        rw [List.foldl_cons, hval_ps S, show stepPair u p S = if p.1 ∈ S.1 ∧ p.2 ∉ S.1 then
            u S else 0 by
          dsimp only [stepPair]; rw [dite_eq_left hp_ne]; exact swap_add_shearSwap_apply ..]
        have hcons : (∀ q ∈ p :: ps, q.1 ∈ S.1 ∧ q.2 ∉ S.1) ↔
            (p.1 ∈ S.1 ∧ p.2 ∉ S.1) ∧ ∀ q ∈ ps, q.1 ∈ S.1 ∧ q.2 ∉ S.1 := List.forall_mem_cons
        by_cases hps : ∀ q ∈ ps, q.1 ∈ S.1 ∧ q.2 ∉ S.1
        · by_cases hp : p.1 ∈ S.1 ∧ p.2 ∉ S.1
          · rw [ite_eq_left hps, ite_eq_left hp, ite_eq_left (hcons.mpr ⟨hp, hps⟩)]
          · rw [ite_eq_left hps, ite_eq_right hp, ite_eq_right fun h ↦ hp (hcons.mp h).1]
        · rw [ite_eq_right hps, ite_eq_right fun h ↦ hps (hcons.mp h).2]
    let pairs : List (Fin m × Fin m) := (S₀.1 ×ˢ S₀.1ᶜ).toList
    obtain ⟨hwG, hw_val⟩ := hfold pairs v (fun p hp ↦ by
      rw [Finset.mem_toList, Finset.mem_product, Finset.mem_compl] at hp
      exact fun heq ↦ hp.2 (heq ▸ hp.1)) hvG
    have hw_single : pairs.foldl stepPair v = Pi.single S₀ 1 := by
      ext S; rw [hw_val S]; by_cases hS : S = S₀
      · subst hS
        rw [ite_eq_left (fun p hp ↦ by
          simpa [pairs, Finset.mem_toList, Finset.mem_product, Finset.mem_compl] using hp), hvS₀]
        simp
      · have hnot : ¬(∀ p ∈ pairs, p.1 ∈ S.1 ∧ p.2 ∉ S.1) := fun hall ↦ by
          have hsub : S₀.1 ⊆ S.1 := by
            by_contra hnsub; obtain ⟨i, hiS₀, hiS⟩ := Finset.not_subset.mp hnsub
            have hnsub' : ¬(S.1 ⊆ S₀.1) := fun hss ↦ hS (Subtype.ext (Finset.eq_of_subset_of_card_le
              hss (by rw [mem_layerSet_iff.mp S₀.2, mem_layerSet_iff.mp S.2])))
            obtain ⟨j, hjS, hjS₀⟩ := Finset.not_subset.mp hnsub'
            exact hiS (hall (i, j) (by
              rw [Finset.mem_toList, Finset.mem_product, Finset.mem_compl]; exact ⟨hiS₀, hjS₀⟩)).1
          exact hS (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
            (by rw [mem_layerSet_iff.mp S₀.2, mem_layerSet_iff.mp S.2])).symm)
        rw [ite_eq_right hnot, Pi.single_eq_of_ne hS]
    have hall_single : ∀ S : layerSet m r, Pi.single S 1 ∈ G := fun S ↦ by
      obtain ⟨σ, hσ⟩ := exists_perm_image_eq
        ((mem_layerSet_iff.mp S₀.2).trans (mem_layerSet_iff.mp S.2).symm)
      have hact := hmem_act (permGL σ) (hw_single ▸ hwG)
      rw [gCoefR_permGL_single] at hact; convert hact using 2; exact Subtype.ext hσ.symm
    rw [eq_top_iff]; intro u _
    rw [show u = ∑ S : layerSet m r, u S • Pi.single S 1 by
      ext T; rw [Finset.sum_apply, Finset.sum_eq_single T
        (fun S _ hS ↦ by simp [Pi.single_eq_of_ne (Ne.symm hS)]) (by simp)]; simp]
    exact Submodule.sum_mem G fun S _ ↦ G.smul_mem (u S) (hall_single S)

/-- Irreducibility of the $\mathrm{GL}_m(\mathbb{F}_2)$ action on the Reed–Muller layer quotient:
any subspace of `TauCeti.reedMullerQuotient (ZMod 2) r m` invariant under
`TauCeti.glReedMullerQuotientRep` is either `⊥` or `⊤`. -/
theorem gl_reedMullerQuotient_irreducible (m r : ℕ)
    (G : Submodule (ZMod 2) (TauCeti.reedMullerQuotient (ZMod 2) r m))
    (hG : ∀ A : GL (Fin m) (ZMod 2),
      G.map (TauCeti.glReedMullerQuotientRep (ZMod 2) r m A) = G) :
    G = ⊥ ∨ G = ⊤ := by
  let e := rmQuotientEquiv m r
  let H : Submodule (ZMod 2) (layerSet m r → ZMod 2) := G.map e.symm.toLinearMap
  have hH_inv : ∀ A : GL (Fin m) (ZMod 2), H.map (gCoefR m r A).toLinearMap = H := fun A ↦ by
    ext v; simp only [H, Submodule.mem_map, LinearEquiv.coe_coe]; constructor
    · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨TauCeti.glReedMullerQuotientRep (ZMod 2) r m (glTranspose A) q,
        by rw [← hG (glTranspose A)]; exact ⟨q, hq, rfl⟩, e.injective ?_⟩
      rw [LinearEquiv.apply_symm_apply, rmQuotientEquiv_gCoefR, LinearEquiv.apply_symm_apply]
    · rintro ⟨q, hq, rfl⟩
      rcases ((hG (glTranspose A)).symm ▸ hq :
          q ∈ G.map (TauCeti.glReedMullerQuotientRep (ZMod 2) r m (glTranspose A)))
        with ⟨q₀, hq₀, rfl⟩
      refine ⟨e.symm q₀, ⟨q₀, hq₀, rfl⟩, e.injective ?_⟩
      rw [rmQuotientEquiv_gCoefR, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rcases gCoefR_irreducible m r H hH_inv with hbot | htop
  · left; refine eq_bot_iff.mpr fun q hq ↦ (Submodule.mem_bot (ZMod 2)).mpr (e.symm.injective ?_)
    have hmem : e.symm q ∈ (⊥ : Submodule (ZMod 2) _) := hbot ▸ ⟨q, hq, rfl⟩
    simpa using (Submodule.mem_bot (ZMod 2)).mp hmem
  · right; refine eq_top_iff.mpr fun q _ ↦ ?_
    rcases (htop ▸ Submodule.mem_top : e.symm q ∈ H) with ⟨q', hq', heq⟩
    exact e.symm.injective heq ▸ hq'

end Irreducibility

/-! ### 6. Corollary `cor:dist_bound` -/

section DistBound

/-- Orbital subspace distance lower bound on homogeneous degree-$r$ coefficients: for every
subspace `G : Submodule (ZMod 2) (layerSet m r → ZMod 2)`, there exists `A : GL (Fin m) (ZMod 2)`
satisfying
$\frac{2}{9} \min(\dim G, \binom{m}{r} - \dim G)
  \le \mathrm{dist}(G, g_{A, r}^{\mathrm{coef}} G)$. -/
theorem cor_dist_bound (m r : ℕ) (G : Submodule (ZMod 2) (layerSet m r → ZMod 2)) :
    ∃ A : GL (Fin m) (ZMod 2),
      (2 / 9 : ℝ) * min (Module.finrank (ZMod 2) G : ℝ)
        ((Nat.choose m r : ℝ) - Module.finrank (ZMod 2) G) ≤
        (subspaceDist G (G.map (gCoefR m r A).toLinearMap) : ℝ) := by
  obtain ⟨Gstar, hGstar_inv, t, ⟨Aop, rfl⟩, hle⟩ := cor_general_dist_bound (gCoefRHom m r).range G
  have hGstar_all : ∀ B : GL (Fin m) (ZMod 2), Gstar.map (gCoefR m r B).toLinearMap = Gstar :=
    fun B ↦ hGstar_inv (gCoefR m r B) ⟨MulOpposite.op B, gCoefRHom_apply m r B⟩
  refine ⟨Aop.unop, ?_⟩
  have hdim_V : Module.finrank (ZMod 2) (layerSet m r → ZMod 2) = Nat.choose m r := by
    rw [Module.finrank_pi, Fintype.card_coe, card_layerSet]
  have hdist_ge : min (Module.finrank (ZMod 2) G : ℝ)
      ((Nat.choose m r : ℝ) - Module.finrank (ZMod 2) G) ≤ (subspaceDist G Gstar : ℝ) := by
    rcases gCoefR_irreducible m r Gstar hGstar_all with rfl | rfl
    · rw [subspaceDist_bot_right]; exact min_le_left _ _
    · rw [subspaceDist_top, Nat.cast_sub (Submodule.finrank_le G), hdim_V]; exact min_le_right _ _
  rw [show gCoefRHom m r Aop = gCoefR m r Aop.unop by
    conv_lhs => rw [← MulOpposite.op_unop Aop]; exact gCoefRHom_apply m r Aop.unop] at hle
  linarith

/-- Orbital subspace distance lower bound on `TauCeti.reedMullerQuotient (ZMod 2) r m`: for every
subspace `G`, there exists `A : GL (Fin m) (ZMod 2)` moving `G` by subspace distance at least
$\frac{2}{9} \min(\dim G, \binom{m}{r} - \dim G)$. -/
theorem cor_dist_bound_quotient (m r : ℕ)
    (G : Submodule (ZMod 2) (TauCeti.reedMullerQuotient (ZMod 2) r m)) :
    ∃ A : GL (Fin m) (ZMod 2),
      (2 / 9 : ℝ) * min (Module.finrank (ZMod 2) G : ℝ)
        ((Nat.choose m r : ℝ) - Module.finrank (ZMod 2) G) ≤
        (subspaceDist G
          (G.map (TauCeti.glReedMullerQuotientRep (ZMod 2) r m A)) : ℝ) := by
  let e := rmQuotientEquiv m r
  let H : Submodule (ZMod 2) (layerSet m r → ZMod 2) := G.map e.symm.toLinearMap
  obtain ⟨A, hA⟩ := cor_dist_bound m r H; refine ⟨glTranspose A, ?_⟩
  have hfin : Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) G :=
    (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective G).finrank_eq.symm
  have hmap_eq : (H.map (gCoefR m r A).toLinearMap).map e.toLinearMap =
      G.map (TauCeti.glReedMullerQuotientRep (ZMod 2) r m (glTranspose A)) := by
    ext q; simp only [H, Submodule.mem_map, LinearEquiv.coe_coe]; constructor
    · rintro ⟨_, ⟨_, ⟨q₀, hq₀, rfl⟩, rfl⟩, rfl⟩
      exact ⟨q₀, hq₀, by rw [rmQuotientEquiv_gCoefR, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨q₀, hq₀, rfl⟩
      exact ⟨gCoefR m r A (e.symm q₀), ⟨e.symm q₀, ⟨q₀, hq₀, rfl⟩, rfl⟩,
        by rw [rmQuotientEquiv_gCoefR, LinearEquiv.apply_symm_apply]⟩
  have hdist_eq : subspaceDist H (H.map (gCoefR m r A).toLinearMap) =
      subspaceDist G (G.map (TauCeti.glReedMullerQuotientRep (ZMod 2) r m (glTranspose A))) := by
    rw [← subspaceDist_map e H (H.map (gCoefR m r A).toLinearMap), hmap_eq, map_map_symm e G]
  rw [← hdist_eq, ← hfin]; exact hA

end DistBound

end Papers.arxiv_2411_13493
end
