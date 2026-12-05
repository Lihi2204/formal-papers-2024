module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Roberto Civino, Riccardo
   Invernizzi, "Optimal s-boxes against alternative operations and linear propagation",
   arXiv:2403.20059 (v1), https://arxiv.org/abs/2403.20059, DOI:
   https://doi.org/10.1016/j.disc.2025.114870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20059.AltOperation
public import Papers.arxiv_2403_20059.DefiningMatrix
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Codimension-Three Alternative Operations and Automorphism Group Characterization

This module formalizes the codimension-three structural theory ($\dim(W_\circ) = s - 3$, $s \ge 5$)
from Calderini, Civino, and Invernizzi (*Optimal s-boxes against alternative operations and
linear propagation*, `arXiv:2403.20059v1`, Section 5 / Appendix `sec:n3`):

1. **Error-space dimension & pure-product equality**: `prop_errorSubspace_finrank_codimThree`
   ($\dim(U_\circ) \in \{2, 3\}$) and
   `errorSet_eq_errorSubspace_of_finrank_weakKeySubspace_eq_sub_three`
   ($U_\circ = \mathrm{span}(U_\circ)$).
2. **Characterization of $H_\circ$ (`thm:caratt_ho_n3` & Erratum 4)**: `codimThreeBlockMatrix`,
   `codimThreeCompat`, `erratum4_symm_double_sum_eq_zero`, `thm_caratt_ho_n3`,
   `thm_caratt_ho_n3_matrix`, and `altAutGroupCodimThreeEquiv`.

The 6-bit examples and conjugacy classification are formalized in
`Papers.arxiv_2403_20059.CodimThreeExamples` and `Papers.arxiv_2403_20059.CodimThreeConjugacy`.
All results are proved under standard Lean axioms.
-/

public section

open scoped Affine Matrix

namespace Papers.arxiv_2403_20059

section Helpers

private lemma zmod2_add_self'' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = ((1 : ZMod 2) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [h1, zero_smul]

private lemma zmod2_eq_of_add_eq_zero'' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {u v : M} (h : u + v = 0) : v = u := by
  calc v = (u + v) + u := by rw [add_comm u v, add_assoc, zmod2_add_self'', add_zero]
    _ = u := by rw [h, zero_add]

private lemma zmod2_cases' (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

lemma sum_Ioi_fin3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → M) :
    (∑ k₁ : Fin 3, ∑ k₂ ∈ Finset.Ioi k₁, f k₁ k₂) = f 0 1 + f 0 2 + f 1 2 := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  simp [Fin.sum_univ_three, h0, h1, h2, add_assoc]

lemma toAffineEquiv_symm {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) : (g.toAffineEquiv)⁻¹ = g.symm.toAffineEquiv := by ext x; rfl

lemma conj_toAffineEquiv_apply {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) (τ : V ≃ᵃ[ZMod 2] V) (x : V) :
    (MulAut.conj g.toAffineEquiv τ) x = g (τ (g.symm x)) := by
  rw [MulAut.conj_apply, AffineEquiv.coe_mul, AffineEquiv.coe_mul, Function.comp_apply,
    Function.comp_apply, toAffineEquiv_symm]; rfl

private noncomputable def glOfLinearEquiv {n : ℕ} (f : Vec n ≃ₗ[ZMod 2] Vec n) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ f (stdBasis n i) j
  let N : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ f.symm (stdBasis n i) j
  have hact : ∀ (g : Vec n ≃ₗ[ZMod 2] Vec n) (A : Matrix (Fin n) (Fin n) (ZMod 2)),
      A = Matrix.of (fun i j ↦ g (stdBasis n i) j) → ∀ v : Vec n, g v = Matrix.vecMul v A := by
    rintro g A rfl v; conv_lhs => rw [vec_eq_sum_stdBasis v]
    rw [map_sum]; ext j; simp [Matrix.vecMul, dotProduct]
  ⟨M, N,
    by ext i j; rw [← vecMul_stdBasis (M * N) i, ← Matrix.vecMul_vecMul, ← hact f M rfl,
         ← hact f.symm N rfl, f.symm_apply_apply]; simp [stdBasis_apply, Matrix.one_apply, eq_comm],
    by ext i j; rw [← vecMul_stdBasis (N * M) i, ← Matrix.vecMul_vecMul, ← hact f.symm N rfl,
         ← hact f M rfl, f.apply_symm_apply]; simp [stdBasis_apply, Matrix.one_apply, eq_comm]⟩

private lemma rowLinearEquiv_glOfLinearEquiv {n : ℕ} (f : Vec n ≃ₗ[ZMod 2] Vec n) :
    rowLinearEquiv (glOfLinearEquiv f) = f := by
  ext v j; rw [rowLinearEquiv_apply]; conv_rhs => rw [vec_eq_sum_stdBasis v]
  rw [map_sum]; simp [Matrix.vecMul, dotProduct, glOfLinearEquiv]

/-- Conjugation of an affine subgroup `T` by `g ∈ GL(V, +)`, denoted `T^g`. -/
abbrev conjAffineSubgroup {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) (T : Subgroup (V ≃ᵃ[ZMod 2] V)) : Subgroup (V ≃ᵃ[ZMod 2] V) :=
  T.map (MulAut.conj g.toAffineEquiv).toMonoidHom

lemma isRegularElemAbelianTwoSubgroup_conj {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) :
    IsRegularElemAbelianTwoSubgroup (conjAffineSubgroup g T) := by
  refine ⟨?_, fun a ↦ ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩; rw [← map_mul, hT.1 τ hτ, map_one]
  · refine ⟨MulAut.conj g.toAffineEquiv (altTrans hT (g.symm a)),
      ⟨⟨altTrans hT (g.symm a), altTrans_mem hT _, rfl⟩, ?_⟩, ?_⟩
    · rw [conj_toAffineEquiv_apply, map_zero, altTrans_apply_zero, g.apply_symm_apply]
    · rintro _ ⟨⟨τ, hτ, rfl⟩, ha⟩; simp only [MulEquiv.coe_toMonoidHom] at ha ⊢
      rw [conj_toAffineEquiv_apply, map_zero] at ha
      rw [(altTrans_eq_iff hT).mpr ⟨hτ, g.injective (by rw [g.apply_symm_apply]; exact ha)⟩]

lemma altAdd_conj {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (a b : V) :
    altAdd (isRegularElemAbelianTwoSubgroup_conj g hT) a b =
      g (altAdd hT (g.symm a) (g.symm b)) := by
  have htrans := (altTrans_eq_iff (isRegularElemAbelianTwoSubgroup_conj g hT)).mpr
    ⟨⟨altTrans hT (g.symm b), altTrans_mem hT _, rfl⟩, by
      simp only [MulEquiv.coe_toMonoidHom]
      rw [conj_toAffineEquiv_apply, map_zero, altTrans_apply_zero, g.apply_symm_apply]⟩
  have happ := congrArg (fun τ : V ≃ᵃ[ZMod 2] V ↦ τ a) htrans
  simp only [MulEquiv.coe_toMonoidHom] at happ
  rw [altAdd_def, happ, conj_toAffineEquiv_apply, altAdd_def]

lemma altMul_conj {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (a b : V) :
    altMul (isRegularElemAbelianTwoSubgroup_conj g hT) a b =
      g (altMul hT (g.symm a) (g.symm b)) := by
  rw [altMul_def, altMul_def, altAdd_conj, map_add, map_add, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

lemma isDualTranslationSubgroup_conj {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hDual : IsDualTranslationSubgroup hT) :
    IsDualTranslationSubgroup (isRegularElemAbelianTwoSubgroup_conj g hT) := by
  rw [isDualTranslationSubgroup_def, Subgroup.map_le_iff_le_comap]; intro τ hτ
  rcases mem_xorTranslationSubgroup_iff.mp hτ with ⟨a, rfl⟩
  rw [Subgroup.mem_comap, altAGLPerm_def, Subgroup.mem_normalizer_iff]
  let c := affineToPerm g.toAffineEquiv
  have hcinv : ∀ x : V, (c⁻¹ : Equiv.Perm V) x = g.symm x := fun x ↦
    c.symm_apply_eq.mpr (by simp [c, affineToPerm_apply])
  have hconj_xor : affineToPerm (xorTrans a) = c * affineToPerm (xorTrans (g.symm a)) * c⁻¹ := by
    ext x; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hcinv, affineToPerm_apply,
      xorTrans_apply]
    calc x + a = g (g.symm x) + g (g.symm a) := by rw [g.apply_symm_apply, g.apply_symm_apply]
      _ = c (g.symm x + g.symm a) := by rw [← map_add]; simp [c, affineToPerm_apply]
  have hconj_σ : ∀ σ : V ≃ᵃ[ZMod 2] V,
      affineToPerm (MulAut.conj g.toAffineEquiv σ) = c * affineToPerm σ * c⁻¹ := fun σ ↦ by
    ext x; simp only [Equiv.Perm.coe_mul, Function.comp_apply, hcinv, affineToPerm_apply]
    rw [conj_toAffineEquiv_apply]; simp [c, affineToPerm_apply]
  have hmem := hDual ⟨xorTrans (g.symm a), xorTrans_mem_xorTranslationSubgroup _, rfl⟩
  rw [altAGLPerm_def, Subgroup.mem_normalizer_iff] at hmem
  intro π; constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩; simp only [MulEquiv.coe_toMonoidHom]
    rcases (hmem (affineToPerm σ)).mp ⟨σ, hσ, rfl⟩ with ⟨σ', hσ', hσ'eq⟩
    refine ⟨MulAut.conj g.toAffineEquiv σ', ⟨σ', hσ', rfl⟩, ?_⟩
    rw [hconj_σ σ, hconj_σ σ', hconj_xor, hσ'eq]; group
  · rintro ⟨_, ⟨σ', hσ', rfl⟩, hπeq⟩; simp only [MulEquiv.coe_toMonoidHom] at hπeq
    have hpre : affineToPerm (xorTrans (g.symm a)) * (c⁻¹ * π * c) *
        (affineToPerm (xorTrans (g.symm a)))⁻¹ ∈ T.map affineToPerm := by
      refine ⟨σ', hσ', ?_⟩
      have h1 : c⁻¹ * (affineToPerm (xorTrans a) * π * (affineToPerm (xorTrans a))⁻¹) * c =
          c⁻¹ * affineToPerm (MulAut.conj g.toAffineEquiv σ') * c :=
        congrArg (fun ρ ↦ c⁻¹ * ρ * c) hπeq.symm
      rw [hconj_xor, hconj_σ] at h1; group at h1 ⊢; exact h1.symm
    rcases (hmem _).mpr hpre with ⟨σ, hσ, hσeq⟩
    refine ⟨MulAut.conj g.toAffineEquiv σ, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [hconj_σ, hσeq]; group

lemma weakKeySubspace_conj {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) :
    weakKeySubspace (isRegularElemAbelianTwoSubgroup_conj g hT) =
      Submodule.map g.toLinearMap (weakKeySubspace hT) := by
  ext k
  rw [mem_weakKeySubspace_iff (isRegularElemAbelianTwoSubgroup_conj g hT), Submodule.mem_map]
  constructor
  · intro hk
    refine ⟨g.symm k, (mem_weakKeySubspace_iff hT).mpr fun x ↦ ?_, g.apply_symm_apply k⟩
    have h1 := hk (g x); rw [altAdd_conj, LinearEquiv.symm_apply_apply] at h1
    exact g.injective (by simpa only [map_add, g.apply_symm_apply] using h1)
  · rintro ⟨w, hw, rfl⟩ x; simp only [LinearEquiv.coe_toLinearMap]
    rw [mem_weakKeySubspace_iff hT] at hw
    rw [altAdd_conj g hT, LinearEquiv.symm_apply_apply, hw, map_add, LinearEquiv.apply_symm_apply]

lemma errorSet_conj {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) :
    errorSet (isRegularElemAbelianTwoSubgroup_conj g hT) = g '' errorSet hT := by
  ext w; rw [mem_errorSet_iff (isRegularElemAbelianTwoSubgroup_conj g hT), Set.mem_image]
  constructor
  · rintro ⟨a, b, rfl⟩; rw [altMul_conj g hT]
    exact ⟨altMul hT (g.symm a) (g.symm b), (mem_errorSet_iff hT).mpr ⟨_, _, rfl⟩, rfl⟩
  · rintro ⟨_, hw, rfl⟩; rcases (mem_errorSet_iff hT).mp hw with ⟨a, b, rfl⟩
    refine ⟨g a, g b, ?_⟩
    rw [altMul_conj g hT, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

lemma errorSubspace_conj {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) :
    errorSubspace (isRegularElemAbelianTwoSubgroup_conj g hT) =
      Submodule.map g.toLinearMap (errorSubspace hT) := by
  rw [errorSubspace_def, errorSubspace_def, errorSet_conj, Submodule.map_span]; rfl

private lemma finrank_map_linearEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) (S : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) (Submodule.map g.toLinearMap S) = Module.finrank (ZMod 2) S :=
  LinearEquiv.finrank_eq (Submodule.equivMapOfInjective g.toLinearMap g.injective S).symm

lemma exists_gl_map_basis_to_stdBasis {d r : ℕ} (hr : r ≤ d)
    (v : Fin r → Vec d) (hli : LinearIndependent (ZMod 2) v) :
    ∃ uD : Matrix.GeneralLinearGroup (Fin d) (ZMod 2),
      ∀ k : Fin r, Matrix.vecMul (v k) uD.val = stdBasis d ⟨k.val, by omega⟩ := by
  let S := Submodule.span (ZMod 2) (Set.range v)
  obtain ⟨C, hCompl⟩ := Submodule.exists_isCompl S
  have hDimSum := Submodule.finrank_sup_add_finrank_inf_eq S C
  rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, finrank_top, finrank_bot,
    Module.finrank_pi, Fintype.card_fin, finrank_span_eq_card hli, Fintype.card_fin] at hDimSum
  let bC : Module.Basis (Fin (d - r)) (ZMod 2) C :=
    (Module.finBasis (ZMod 2) C).reindex (finCongr (by omega))
  let w : Fin d → Vec d := fun idx ↦
    if h : idx.val < r then v ⟨idx.val, h⟩ else (bC ⟨idx.val - r, by omega⟩ : Vec d)
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (by omega : r + (d - r) = d))
  have hw_inl : ∀ k : Fin r, w (e (Sum.inl k)) = v k := fun k ↦ by
    have hk : (e (Sum.inl k)).val < r := by dsimp [e]; omega
    simp only [w, hk, ↓reduceDIte]; rfl
  have hw_inr : ∀ a : Fin (d - r), w (e (Sum.inr a)) = (bC a : Vec d) := fun a ↦ by
    have ha : ¬ (e (Sum.inr a)).val < r := by dsimp [e]; omega
    have hsub : (e (Sum.inr a)).val - r = a.val := by dsimp [e]; omega
    simp only [w, ha, ↓reduceDIte, hsub]
  have hw_li : LinearIndependent (ZMod 2) w := by
    rw [Fintype.linearIndependent_iff]; intro coeff hsum
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hsum; simp_rw [hw_inl, hw_inr] at hsum
    set sumS := ∑ k : Fin r, coeff (e (Sum.inl k)) • v k
    set sumC := ∑ a : Fin (d - r), coeff (e (Sum.inr a)) • (bC a : Vec d)
    have hsumC_mem : sumC ∈ C := Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (bC a).2
    have hsumS_mem : sumS ∈ S :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have heq_SC : sumC = sumS := zmod2_eq_of_add_eq_zero'' hsum
    have hbot : sumC = 0 := by
      have hm : sumC ∈ S ⊓ C := ⟨heq_SC ▸ hsumS_mem, hsumC_mem⟩
      rwa [hCompl.inf_eq_bot, Submodule.mem_bot] at hm
    intro idx; rcases e.surjective idx with ⟨k | a, rfl⟩
    · exact Fintype.linearIndependent_iff.mp hli _ (heq_SC.symm.trans hbot) k
    · exact Fintype.linearIndependent_iff.mp bC.linearIndependent _
        (Subtype.ext (by simpa [sumC] using hbot)) a
  have hw_sp : ⊤ ≤ Submodule.span (ZMod 2) (Set.range w) := by
    intro x _; have hx : x ∈ S ⊔ C := by rw [hCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, c, hc, rfl⟩
    refine Submodule.add_mem _ ?_ ?_
    · rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy; rcases hy with ⟨coeff, rfl⟩
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨e (Sum.inl k), hw_inl k⟩)
    · have hc_eq : c = (⟨c, hc⟩ : C).val := rfl
      rw [hc_eq, ← bC.sum_repr ⟨c, hc⟩, Submodule.coe_sum]
      exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨e (Sum.inr a), hw_inr a⟩)
  let B : Module.Basis (Fin d) (ZMod 2) (Vec d) := Module.Basis.mk hw_li hw_sp
  refine ⟨glOfLinearEquiv (B.equiv (Pi.basisFun (ZMod 2) (Fin d)) (Equiv.refl (Fin d))), fun k ↦ ?_⟩
  rw [← rowLinearEquiv_apply, rowLinearEquiv_glOfLinearEquiv]
  have hBk : B ⟨k.val, by omega⟩ = v k := by rw [Module.Basis.mk_apply]; simp [w, k.isLt]
  rw [← hBk, Module.Basis.equiv_apply, Equiv.refl_apply]
  ext j; simp [stdBasis_apply, Pi.basisFun_apply, Pi.single_apply]

lemma exists_conj_canonicalWeakKeySubspace {s d : ℕ} (hd : d ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hW : Module.finrank (ZMod 2) (weakKeySubspace hT) = d) :
    ∃ g : Vec s ≃ₗ[ZMod 2] Vec s,
      weakKeySubspace (isRegularElemAbelianTwoSubgroup_conj g hT) =
        canonicalWeakKeySubspace s d hd := by
  let bW : Module.Basis (Fin d) (ZMod 2) (weakKeySubspace hT) :=
    (Module.finBasis (ZMod 2) (weakKeySubspace hT)).reindex (finCongr hW)
  let v : Fin d → Vec s := fun k ↦ (bW k : Vec s)
  obtain ⟨uD, huD⟩ := exists_gl_map_basis_to_stdBasis hd v
    (bW.linearIndependent.map' (weakKeySubspace hT).subtype (Submodule.ker_subtype _))
  let perm : Equiv.Perm (Fin s) :=
    { toFun := fun j ↦ if hj : j.val < d then ⟨(s - d) + j.val, by omega⟩ else ⟨j.val - d, by omega⟩
      invFun := fun j ↦
        if hj : s - d ≤ j.val then ⟨j.val - (s - d), by omega⟩ else ⟨j.val + d, by omega⟩
      left_inv := fun j ↦ by
        have hj := j.isLt; dsimp only
        by_cases h1 : j.val < d
        · have h2 : s - d ≤ (s - d) + j.val := by omega
          simp only [h1, h2, ↓reduceDIte]; ext; dsimp only; omega
        · have h2 : ¬ s - d ≤ j.val - d := by omega
          simp only [h1, h2, ↓reduceDIte]; ext; dsimp only; omega
      right_inv := fun j ↦ by
        have hj := j.isLt; dsimp only
        by_cases h1 : s - d ≤ j.val
        · have h2 : j.val - (s - d) < d := by omega
          simp only [h1, h2, ↓reduceDIte]; ext; dsimp only; omega
        · have h2 : ¬ j.val + d < d := by omega
          simp only [h1, h2, ↓reduceDIte]; ext; dsimp only; omega }
  let g : Vec s ≃ₗ[ZMod 2] Vec s :=
    (rowLinearEquiv uD).trans (LinearEquiv.piCongrLeft' (ZMod 2) (fun _ ↦ ZMod 2) perm)
  have hg_std : ∀ k : Fin d, g.toLinearMap (v k) = stdBasis s ⟨(s - d) + k.val, by omega⟩ :=
    fun k ↦ by
      ext j; simp only [g, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        rowLinearEquiv_apply, huD k, LinearEquiv.piCongrLeft'_apply, stdBasis_apply]
      have hk := k.isLt
      have hp : perm.symm j = ⟨k.val, by omega⟩ ↔ j = ⟨(s - d) + k.val, by omega⟩ := by
        constructor
        · intro h; calc j = perm (perm.symm j) := (perm.apply_symm_apply j).symm
            _ = perm ⟨k.val, by omega⟩ := congrArg perm h
            _ = ⟨(s - d) + k.val, by omega⟩ := by
              simp only [perm, Equiv.coe_fn_mk, hk, ↓reduceDIte]
        · rintro rfl
          have hsd : s - d ≤ (s - d) + k.val := by omega
          simp only [perm, Equiv.coe_fn_symm_mk, hsd, ↓reduceDIte]
          ext; dsimp only; omega
      simp_rw [hp]
  refine ⟨g, ?_⟩
  rw [weakKeySubspace_conj g hT, canonicalWeakKeySubspace_eq_span]; apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    have hw_eq : w = (⟨w, hw⟩ : weakKeySubspace hT).val := rfl
    rw [hw_eq, ← bW.sum_repr ⟨w, hw⟩, Submodule.coe_sum, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    change g.toLinearMap ((bW.repr ⟨w, hw⟩) k • (bW k : Vec s)) ∈ _
    rw [map_smul, hg_std k]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨(s - d) + k.val, by omega⟩, by dsimp; omega, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
    let k : Fin d := ⟨i.val - (s - d), by omega⟩
    have hi_eq : (⟨(s - d) + k.val, by omega⟩ : Fin s) = i := by ext; dsimp [k]; omega
    exact ⟨v k, (bW k).2, by rw [hg_std k, hi_eq]⟩

/-- Index in `Fin (s - (s - 3))` corresponding to `i : Fin 3` for `s ≥ 5`. -/
abbrev codimThreeIdx {s : ℕ} (_hs : 5 ≤ s) (i : Fin 3) : Fin (s - (s - 3)) :=
  ⟨i.val, by omega⟩

/-- The `(i, j)` entry of the defining matrix `Θ_∘` as a vector in `Vec (s - 3)`. -/
noncomputable def codimThreeEntry {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (i j : Fin 3) : Vec (s - 3) :=
  definingMatrix hT (by omega : s - 3 ≤ s) (codimThreeIdx hs i) (codimThreeIdx hs j)

theorem codimThreeEntry_def {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (i j : Fin 3) :
    codimThreeEntry hs hT i j =
      definingMatrix hT (by omega : s - 3 ≤ s) (codimThreeIdx hs i) (codimThreeIdx hs j) := by
  rw [codimThreeEntry]

lemma codimThreeEntry_tailVec_eq {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (i j : Fin 3) :
    codimThreeEntry hs hT i j =
      tailVec (by omega : s - 3 ≤ s)
        (altMul hT (stdBasis s ⟨j.val, by omega⟩) (stdBasis s ⟨i.val, by omega⟩)) := by
  ext m; rw [codimThreeEntry_def, definingMatrix_eq_altMul_tail, tailVec_apply]

lemma codimThreeEntry_diag {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (i : Fin 3) : codimThreeEntry hs hT i i = 0 := by
  rw [codimThreeEntry_def]
  exact definingMatrix_diag hT (by omega : s - 3 ≤ s) (codimThreeIdx hs i)

lemma codimThreeEntry_symm {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (i j : Fin 3) :
    codimThreeEntry hs hT i j = codimThreeEntry hs hT j i := by
  rw [codimThreeEntry_def, codimThreeEntry_def]
  exact definingMatrix_symm hT (by omega : s - 3 ≤ s) (codimThreeIdx hs i) (codimThreeIdx hs j)

lemma definingSpan_codimThree_eq {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)} (hT : IsRegularElemAbelianTwoSubgroup T) :
    definingSpan (definingMatrix hT (by omega : s - 3 ≤ s)) =
      Submodule.span (ZMod 2)
        (Set.range ![codimThreeEntry hs hT 0 1, codimThreeEntry hs hT 0 2,
          codimThreeEntry hs hT 1 2]) := by
  rw [definingSpan_def]; apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨⟨⟨rv, hrv⟩, ⟨cv, hcv⟩⟩, rfl⟩; dsimp only
    have hrv3 : rv < 3 := by omega
    have hcv3 : cv < 3 := by omega
    rw [show definingMatrix hT (by omega : s - 3 ≤ s) ⟨rv, hrv⟩ ⟨cv, hcv⟩ =
        codimThreeEntry hs hT ⟨rv, hrv3⟩ ⟨cv, hcv3⟩ from by rw [codimThreeEntry_def]]
    interval_cases rv <;> interval_cases cv
    · rw [codimThreeEntry_diag hs hT ⟨0, hrv3⟩]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · rw [codimThreeEntry_symm hs hT ⟨1, hrv3⟩ ⟨0, hcv3⟩]; exact Submodule.subset_span ⟨0, rfl⟩
    · rw [codimThreeEntry_diag hs hT ⟨1, hrv3⟩]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨2, rfl⟩
    · rw [codimThreeEntry_symm hs hT ⟨2, hrv3⟩ ⟨0, hcv3⟩]; exact Submodule.subset_span ⟨1, rfl⟩
    · rw [codimThreeEntry_symm hs hT ⟨2, hrv3⟩ ⟨1, hcv3⟩]; exact Submodule.subset_span ⟨2, rfl⟩
    · rw [codimThreeEntry_diag hs hT ⟨2, hrv3⟩]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
    · exact Submodule.subset_span ⟨(codimThreeIdx hs 0, codimThreeIdx hs 1),
        (codimThreeEntry_def hs hT 0 1).symm⟩
    · exact Submodule.subset_span ⟨(codimThreeIdx hs 0, codimThreeIdx hs 2),
        (codimThreeEntry_def hs hT 0 2).symm⟩
    · exact Submodule.subset_span ⟨(codimThreeIdx hs 1, codimThreeIdx hs 2),
        (codimThreeEntry_def hs hT 1 2).symm⟩

end Helpers

/-! ### Error-Space Dimension and Pure-Product Property (`sec5_n3.tex` L60–65) -/

section ErrorSpaceDim

private lemma finrank_definingSpan_codimThree {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega)) :
    Module.finrank (ZMod 2) (definingSpan (definingMatrix hT (by omega : s - 3 ≤ s))) ∈
      ({2, 3} : Set ℕ) := by
  have hd : s - 3 ≤ s := by omega
  have hForm := hasCanonicalBlockForm_of_weakKeySubspace_eq hT hd hDual hW
  rcases (thm_theta hT (by omega : s - 3 ≤ s - 2) hForm).mp
    ⟨by rw [hW, finrank_canonicalWeakKeySubspace], hDual, hW⟩ with ⟨_, _, hIndep⟩
  let b01 := codimThreeEntry hs hT 0 1
  let b02 := codimThreeEntry hs hT 0 2
  let b12 := codimThreeEntry hs hT 1 2
  have hspan_eq := definingSpan_codimThree_eq hs hT
  have hle3 : Module.finrank (ZMod 2) (definingSpan (definingMatrix hT hd)) ≤ 3 := by
    rw [hspan_eq]; exact (finrank_span_le_card _).trans
      (by simp only [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
  have hne0 : Module.finrank (ZMod 2) (definingSpan (definingMatrix hT hd)) ≠ 0 := by
    intro h0; have hbot : definingSpan (definingMatrix hT hd) = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hb01 : b01 = 0 :=
      (Submodule.mem_bot (ZMod 2)).mp (hbot ▸ hspan_eq ▸ Submodule.subset_span ⟨0, rfl⟩)
    have hb02 : b02 = 0 :=
      (Submodule.mem_bot (ZMod 2)).mp (hbot ▸ hspan_eq ▸ Submodule.subset_span ⟨1, rfl⟩)
    have hcol0 : (fun r : Fin (s - (s - 3)) ↦ definingMatrix hT hd r (codimThreeIdx hs 0)) = 0 := by
      ext ⟨rv, hrv⟩ m
      have hrv3 : rv < 3 := by omega
      rw [show definingMatrix hT hd ⟨rv, hrv⟩ (codimThreeIdx hs 0) =
          codimThreeEntry hs hT ⟨rv, hrv3⟩ 0 from by rw [codimThreeEntry_def]]
      interval_cases rv
      · rw [show (⟨0, hrv3⟩ : Fin 3) = 0 from rfl, codimThreeEntry_diag hs hT 0]; rfl
      · rw [codimThreeEntry_symm hs hT ⟨1, hrv3⟩ 0]; exact congrFun hb01 m
      · rw [codimThreeEntry_symm hs hT ⟨2, hrv3⟩ 0]; exact congrFun hb02 m
    exact hIndep.ne_zero (codimThreeIdx hs 0) hcol0
  have hne1 : Module.finrank (ZMod 2) (definingSpan (definingMatrix hT hd)) ≠ 1 := by
    intro h1
    obtain ⟨z, hz_mem, hz_ne⟩ : ∃ z ∈ definingSpan (definingMatrix hT hd), z ≠ 0 := by
      by_contra hall; push Not at hall
      rw [(Submodule.eq_bot_iff _).mpr hall, finrank_bot] at h1; omega
    have hspan_z : definingSpan (definingMatrix hT hd) = Submodule.span (ZMod 2) {z} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem))
        (by rw [finrank_span_singleton hz_ne, h1])).symm
    have hcases_vec : ∀ v ∈ definingSpan (definingMatrix hT hd), v = 0 ∨ v = z := fun v hv ↦ by
      rw [hspan_z, Submodule.mem_span_singleton] at hv; obtain ⟨c, rfl⟩ := hv
      rcases zmod2_cases' c with rfl | rfl <;> simp
    have hcol_rel : ∀ (c0 c1 c2 : ZMod 2),
        c1 • b01 + c2 • b02 = 0 → c0 • b01 + c2 • b12 = 0 → c0 • b02 + c1 • b12 = 0 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
      intro c0 c1 c2 h_0 h_1 h_2
      let coeff : Fin (s - (s - 3)) → ZMod 2 := fun j ↦
        if j.val = 0 then c0 else if j.val = 1 then c1 else c2
      have hsum : ∑ j : Fin (s - (s - 3)), coeff j • (fun r ↦ definingMatrix hT hd r j) = 0 := by
        ext r m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        obtain ⟨i, rfl⟩ : ∃ i : Fin 3, codimThreeIdx hs i = r := ⟨⟨r.val, by omega⟩, Fin.ext rfl⟩
        let e3 : Fin 3 ≃ Fin (s - (s - 3)) := finCongr (by omega)
        rw [← Equiv.sum_comp e3, Fin.sum_univ_three]
        have hterm : ∀ k : Fin 3,
            coeff (e3 k) * definingMatrix hT hd (codimThreeIdx hs i) (e3 k) m =
              ![c0, c1, c2] k * codimThreeEntry hs hT i k m := fun k ↦ by
          rw [codimThreeEntry_def]; fin_cases k <;> rfl
        simp_rw [hterm]
        fin_cases i
        · have h0' := congrFun h_0 m
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0'
          have hd0 : codimThreeEntry hs hT 0 0 m = 0 := by
            rw [codimThreeEntry_diag hs hT 0]; rfl
          simpa [hd0] using h0'
        · have h1' := congrFun h_1 m
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1'
          have hd1 : codimThreeEntry hs hT 1 1 m = 0 := by
            rw [codimThreeEntry_diag hs hT 1]; rfl
          have hs10 : codimThreeEntry hs hT 1 0 m = b01 m := by
            rw [codimThreeEntry_symm hs hT 1 0]
          simpa [hd1, hs10] using h1'
        · have h2' := congrFun h_2 m
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2'
          have hd2 : codimThreeEntry hs hT 2 2 m = 0 := by
            rw [codimThreeEntry_diag hs hT 2]; rfl
          have hs20 : codimThreeEntry hs hT 2 0 m = b02 m := by
            rw [codimThreeEntry_symm hs hT 2 0]
          have hs21 : codimThreeEntry hs hT 2 1 m = b12 m := by
            rw [codimThreeEntry_symm hs hT 2 1]
          simpa [hd2, hs20, hs21] using h2'
      have hall0 := Fintype.linearIndependent_iff.mp hIndep coeff hsum
      exact ⟨hall0 (codimThreeIdx hs 0), hall0 (codimThreeIdx hs 1), hall0 (codimThreeIdx hs 2)⟩
    rcases hcases_vec b01 (hspan_eq ▸ Submodule.subset_span ⟨0, rfl⟩) with hb1 | hb1 <;>
      rcases hcases_vec b02 (hspan_eq ▸ Submodule.subset_span ⟨1, rfl⟩) with hb2 | hb2 <;>
      rcases hcases_vec b12 (hspan_eq ▸ Submodule.subset_span ⟨2, rfl⟩) with hb3 | hb3 <;>
      simp only [hb1, hb2, hb3] at hcol_rel
    · exact absurd (hcol_rel 1 0 0 (by simp) (by simp) (by simp)).1 (by decide)
    · exact absurd (hcol_rel 1 0 0 (by simp) (by simp) (by simp)).1 (by decide)
    · exact absurd (hcol_rel 0 1 0 (by simp) (by simp) (by simp)).2.1 (by decide)
    · exact absurd (hcol_rel 1 1 0 (by simp) (by simp) (by simp [zmod2_add_self''])).1 (by decide)
    · exact absurd (hcol_rel 0 0 1 (by simp) (by simp) (by simp)).2.2 (by decide)
    · exact absurd (hcol_rel 1 0 1 (by simp) (by simp [zmod2_add_self'']) (by simp)).1 (by decide)
    · exact absurd (hcol_rel 0 1 1 (by simp [zmod2_add_self'']) (by simp) (by simp)).2.1 (by decide)
    · exact absurd (hcol_rel 1 1 1 (by simp [zmod2_add_self'']) (by simp [zmod2_add_self''])
        (by simp [zmod2_add_self''])).1 (by decide)
  change Module.finrank (ZMod 2) (definingSpan (definingMatrix hT hd)) = 2 ∨
    Module.finrank (ZMod 2) (definingSpan (definingMatrix hT hd)) = 3
  omega

lemma finrank_errorSubspace_eq_finrank_definingSpan {s : ℕ} (_hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega)) :
    Module.finrank (ZMod 2) (errorSubspace hT) =
      Module.finrank (ZMod 2) (definingSpan (definingMatrix hT (by omega : s - 3 ≤ s))) := by
  have hd : s - 3 ≤ s := by omega
  have hForm := hasCanonicalBlockForm_of_weakKeySubspace_eq hT hd hDual hW
  let φ : errorSubspace hT →ₗ[ZMod 2] definingSpan (definingMatrix hT hd) :=
    { toFun := fun w ↦ ⟨tailVec hd w.1,
        ((mem_errorSubspace_iff_tailVec_mem_definingSpan hT hd hForm hDual w.1).mp w.2).2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hφ_inj : Function.Injective φ := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    exact Subtype.ext (eq_of_mem_canonicalWeakKeySubspace_of_tailVec_eq hd
      (hW ▸ errorSubspace_le_weakKeySubspace hT hDual hu)
      (hW ▸ errorSubspace_le_weakKeySubspace hT hDual hv) (congrArg Subtype.val huv))
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨u, hu⟩
    let w : Vec s := fun r ↦ if hr : r.val < 3 then 0 else u ⟨r.val - 3, by omega⟩
    have hw_can : w ∈ canonicalWeakKeySubspace s (s - 3) hd := by
      rw [mem_canonicalWeakKeySubspace_iff]; intro r hr; have hr3 : r.val < 3 := by omega
      simp [w, hr3]
    have hw_tail : tailVec hd w = u := by
      ext k; rw [tailVec_apply]; have hnot : ¬ ((s - (s - 3)) + k.val < 3) := by omega
      simp only [w, hnot, ↓reduceDIte]; exact congrArg u (Fin.ext (by dsimp; omega))
    refine ⟨⟨w, (mem_errorSubspace_iff_tailVec_mem_definingSpan hT hd hForm hDual w).mpr
      ⟨hw_can, hw_tail ▸ hu⟩⟩, Subtype.ext hw_tail⟩
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)

/-- Pure-product property (`sec5_n3.tex` L60–65): for `s ≥ 5` and an operation `∘` on `Vec s`
with `dim(W_∘) = s - 3`, every element of `span(U_∘)` is a single product `x · y`, so
`U_∘ = span(U_∘)`. -/
theorem errorSet_eq_errorSubspace_of_finrank_weakKeySubspace_eq_sub_three {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : Module.finrank (ZMod 2) (weakKeySubspace hT) = s - 3) :
    errorSet hT = (errorSubspace hT : Set (Vec s)) := by
  have hd : s - 3 ≤ s := by omega
  obtain ⟨g, hg⟩ := exists_conj_canonicalWeakKeySubspace hd hT hW
  let hT' := isRegularElemAbelianTwoSubgroup_conj g hT
  have hDual' := isDualTranslationSubgroup_conj g hT hDual
  have hForm' := hasCanonicalBlockForm_of_weakKeySubspace_eq hT' hd hDual' hg
  have heq' : errorSet hT' = (errorSubspace hT' : Set (Vec s)) :=
    errorSet_eq_errorSubspace_of_sub_le_three hT' hd (by omega) hForm' hDual'
  ext w; have hw_iff : g w ∈ errorSet hT' ↔ g w ∈ errorSubspace hT' := by rw [heq', SetLike.mem_coe]
  rw [errorSet_conj g hT, errorSubspace_conj g hT] at hw_iff
  simpa only [Set.mem_image, Submodule.mem_map, LinearEquiv.coe_toLinearMap, SetLike.mem_coe,
    g.injective.eq_iff, exists_eq_right] using hw_iff

/-- Proposition (`sec5_n3.tex` L60–65): for `s ≥ 5` and an operation `∘` on `Vec s` with
`dim(W_∘) = s - 3`, the error subspace `span(U_∘)` has dimension `2` or `3`. -/
theorem prop_errorSubspace_finrank_codimThree {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : Module.finrank (ZMod 2) (weakKeySubspace hT) = s - 3) :
    Module.finrank (ZMod 2) (errorSubspace hT) ∈ ({2, 3} : Set ℕ) := by
  have hd : s - 3 ≤ s := by omega
  obtain ⟨g, hg⟩ := exists_conj_canonicalWeakKeySubspace hd hT hW
  let hT' := isRegularElemAbelianTwoSubgroup_conj g hT
  have hDual' := isDualTranslationSubgroup_conj g hT hDual
  have hdim_eq : Module.finrank (ZMod 2) (errorSubspace hT') =
      Module.finrank (ZMod 2) (errorSubspace hT) := by
    rw [errorSubspace_conj]; exact finrank_map_linearEquiv g (errorSubspace hT)
  rw [← hdim_eq, finrank_errorSubspace_eq_finrank_definingSpan hs hT' hDual' hg]
  exact finrank_definingSpan_codimThree hs hT' hDual' hg

end ErrorSpaceDim

/-! ### Block Characterization of $H_\circ$ (`thm:caratt_ho_n3` & Erratum 4, `sec5_n3.tex`) -/

section BlockCharacterization

/-- Block upper-triangular `s × s` matrix `[[A, B], [0_{d, 3}, D]]` (`d = s - 3`, `s ≥ 5`) of
Theorem `thm:caratt_ho_n3`. -/
def codimThreeBlockMatrix {s : ℕ} (hs : 5 ≤ s)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)) :
    Matrix (Fin s) (Fin s) (ZMod 2) :=
  Matrix.of fun i j ↦
    if hi : i.val < 3 then
      if hj : j.val < 3 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩
    else
      if hj : j.val < 3 then 0
      else D ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩

theorem codimThreeBlockMatrix_def {s : ℕ} (hs : 5 ≤ s)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)) :
    codimThreeBlockMatrix hs A B D = Matrix.of fun i j ↦
      if hi : i.val < 3 then
        if hj : j.val < 3 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else B ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩
      else
        if hj : j.val < 3 then 0
        else D ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩ := by
  rw [codimThreeBlockMatrix]

@[simp]
theorem codimThreeBlockMatrix_apply {s : ℕ} (hs : 5 ≤ s)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)) (i j : Fin s) :
    codimThreeBlockMatrix hs A B D i j =
      if hi : i.val < 3 then
        if hj : j.val < 3 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else B ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩
      else
        if hj : j.val < 3 then 0
        else D ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩ := by
  rw [codimThreeBlockMatrix_def, Matrix.of_apply]

private lemma sum_fin_split3 {s : ℕ} (hs : 5 ≤ s) (f : Fin s → ZMod 2) :
    ∑ k : Fin s, f k =
      (∑ a : Fin 3, f ⟨a.val, by omega⟩) + (∑ b : Fin (s - 3), f ⟨3 + b.val, by omega⟩) := by
  let e : Fin 3 ⊕ Fin (s - 3) ≃ Fin s :=
    finSumFinEquiv.trans (finCongr (by omega : 3 + (s - 3) = s))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; rfl

theorem codimThreeBlockMatrix_mul {s : ℕ} (hs : 5 ≤ s)
    (A₁ A₂ : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (B₁ B₂ : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    (D₁ D₂ : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)) :
    codimThreeBlockMatrix hs A₁ B₁ D₁ * codimThreeBlockMatrix hs A₂ B₂ D₂ =
      codimThreeBlockMatrix hs (A₁ * A₂) (A₁ * B₂ + B₁ * D₂) (D₁ * D₂) := by
  ext i j; simp only [Matrix.mul_apply, codimThreeBlockMatrix_apply, Matrix.add_apply]
  rw [sum_fin_split3 hs]
  have hb3 : ∀ b : Fin (s - 3), ¬ (3 + b.val) < 3 := fun _ ↦ by omega
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> simp [hi, hj, hb3]

theorem codimThreeBlockMatrix_one {s : ℕ} (hs : 5 ≤ s) :
    codimThreeBlockMatrix hs (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 1 = 1 := by
  ext i j; simp only [codimThreeBlockMatrix_apply, Matrix.one_apply, Matrix.zero_apply]
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> by_cases hij : i = j
  · subst hij; simp [hi]
  · have hne : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := fun h ↦
      hij (Fin.ext (by simpa using congrArg (Fin.val (n := 3)) h))
    simp [hi, hj, hij, hne]
  · subst hij; omega
  · simp [hi, hj, hij]
  · subst hij; omega
  · simp [hi, hj, hij]
  · subst hij; simp [hi]
  · have hne : (⟨i.val - 3, by omega⟩ : Fin (s - 3)) ≠ ⟨j.val - 3, by omega⟩ := fun h ↦
      hij (Fin.ext (by have := congrArg (Fin.val (n := s - 3)) h; dsimp at this; omega))
    simp [hi, hj, hij, hne]

private lemma codimThreeBlockMatrix_extract {s : ℕ} (hs : 5 ≤ s)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)) :
    (Matrix.of fun i j : Fin 3 ↦
      codimThreeBlockMatrix hs A B D ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = A ∧
    (Matrix.of fun (i : Fin 3) (m : Fin (s - 3)) ↦
      codimThreeBlockMatrix hs A B D ⟨i.val, by omega⟩ ⟨3 + m.val, by omega⟩) = B ∧
    (Matrix.of fun l m : Fin (s - 3) ↦
      codimThreeBlockMatrix hs A B D ⟨3 + l.val, by omega⟩ ⟨3 + m.val, by omega⟩) = D := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; simp [codimThreeBlockMatrix_apply]
  · ext i m; simp [codimThreeBlockMatrix_apply]
  · ext l m; simp [codimThreeBlockMatrix_apply]

lemma isUnit_codimThreeBlockMatrix_of_isUnit {s : ℕ} (hs : 5 ≤ s)
    {A : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    {D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)}
    (hA : IsUnit A) (hD : IsUnit D) :
    IsUnit (codimThreeBlockMatrix hs A B D) := by
  rcases hA with ⟨uA, rfl⟩; rcases hD with ⟨uD, rfl⟩
  let B' := uA⁻¹.val * B * uD⁻¹.val
  refine ⟨⟨codimThreeBlockMatrix hs uA.val B uD.val,
    codimThreeBlockMatrix hs uA⁻¹.val B' uD⁻¹.val, ?_, ?_⟩, rfl⟩
  · rw [codimThreeBlockMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hB : uA.val * B' + B * uD⁻¹.val = 0 := by
      dsimp [B']; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.one_mul]; exact zmod2_add_self'' _
    rw [hB, codimThreeBlockMatrix_one]
  · rw [codimThreeBlockMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hB : uA⁻¹.val * B + B' * uD.val = 0 := by
      dsimp [B']; rw [Matrix.mul_assoc (uA⁻¹.val * B), ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.mul_one]; exact zmod2_add_self'' _
    rw [hB, codimThreeBlockMatrix_one]

lemma codimThreeBlockMatrix_blockDiag_inv {s : ℕ} (hs : 5 ≤ s)
    (uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))
    (uD : Matrix.GeneralLinearGroup (Fin (s - 3)) (ZMod 2)) :
    (Classical.choose
      (isUnit_codimThreeBlockMatrix_of_isUnit hs (0 : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
        uA.isUnit uD.isUnit))⁻¹.val =
      codimThreeBlockMatrix hs uA⁻¹.val 0 uD⁻¹.val := by
  let u := Classical.choose
    (isUnit_codimThreeBlockMatrix_of_isUnit hs (0 : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
      uA.isUnit uD.isUnit)
  have hu_eq : u.val = codimThreeBlockMatrix hs uA.val 0 uD.val :=
    Classical.choose_spec (isUnit_codimThreeBlockMatrix_of_isUnit hs 0 uA.isUnit uD.isUnit)
  have hmul : codimThreeBlockMatrix hs uA.val 0 uD.val *
      codimThreeBlockMatrix hs uA⁻¹.val 0 uD⁻¹.val = 1 := by
    rw [codimThreeBlockMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, codimThreeBlockMatrix_one]
  have hmul' : codimThreeBlockMatrix hs uA⁻¹.val 0 uD⁻¹.val *
      codimThreeBlockMatrix hs uA.val 0 uD.val = 1 := by
    rw [codimThreeBlockMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, codimThreeBlockMatrix_one]
  let uinv : Matrix.GeneralLinearGroup (Fin s) (ZMod 2) :=
    ⟨codimThreeBlockMatrix hs uA⁻¹.val 0 uD⁻¹.val,
      codimThreeBlockMatrix hs uA.val 0 uD.val, hmul', hmul⟩
  exact congrArg Units.val (inv_eq_of_mul_eq_one_right
    (Units.ext (by change u.val * uinv.val = 1; rw [hu_eq]; exact hmul)))

lemma vecMul_codimThreeBlockMatrix_head {s : ℕ} (hs : 5 ≤ s)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2))
    (v : Vec s) (r : Fin 3) :
    Matrix.vecMul v (codimThreeBlockMatrix hs A B D) ⟨r.val, by omega⟩ =
      ∑ k : Fin 3, v ⟨k.val, by omega⟩ * A k r := by
  simp only [Matrix.vecMul, dotProduct]; rw [sum_fin_split3 hs]
  have hb3 : ∀ b : Fin (s - 3), ¬ (3 + b.val) < 3 := fun _ ↦ by omega
  simp [codimThreeBlockMatrix_apply, hb3]

private lemma vecMul_codimThreeBlockMatrix_tail {s : ℕ} (hs : 5 ≤ s)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2))
    (v : Vec s) (m : Fin (s - 3)) :
    Matrix.vecMul v (codimThreeBlockMatrix hs A B D) ⟨(s - (s - 3)) + m.val, by omega⟩ =
      (∑ k : Fin 3, v ⟨k.val, by omega⟩ * B k m) +
      (∑ l : Fin (s - 3), v ⟨(s - (s - 3)) + l.val, by omega⟩ * D l m) := by
  have hm : ¬ ((s - (s - 3)) + m.val) < 3 := by omega
  have hsub_m : ((s - (s - 3)) + m.val) - 3 = m.val := by omega
  have hb3 : ∀ b : Fin (s - 3), ¬ (3 + b.val) < 3 := fun _ ↦ by omega
  have hsub : ∀ b : Fin (s - 3), (3 + b.val) - 3 = b.val := fun _ ↦ by omega
  simp only [Matrix.vecMul, dotProduct]; rw [sum_fin_split3 hs]
  simp only [codimThreeBlockMatrix_apply, Fin.isLt, hb3, hm, ↓reduceDIte, hsub, hsub_m]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl : (⟨3 + l.val, by omega⟩ : Fin s) = ⟨(s - (s - 3)) + l.val, by omega⟩ := by
    ext; dsimp; omega
  exact congrArg (fun idx ↦ v idx * D l m) hl

lemma tailVec_vecMul_codimThreeBlockMatrix_of_mem_canonical {s : ℕ} (hs : 5 ≤ s)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2))
    {w : Vec s} (hw : w ∈ canonicalWeakKeySubspace s (s - 3) (by omega)) :
    tailVec (by omega : s - 3 ≤ s) (Matrix.vecMul w (codimThreeBlockMatrix hs A B D)) =
      Matrix.vecMul (tailVec (by omega : s - 3 ≤ s) w) D := by
  ext m; rw [tailVec_apply, vecMul_codimThreeBlockMatrix_tail]
  have hzero : ∑ k : Fin 3, w ⟨k.val, by omega⟩ * B k m = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [mem_canonicalWeakKeySubspace_iff.mp hw ⟨k.val, by omega⟩ (by dsimp; omega), zero_mul]
  rw [hzero, zero_add]; simp [Matrix.vecMul, dotProduct, tailVec_apply]

/-- Compatibility equations of Theorem `thm:caratt_ho_n3` (`sec5_n3.tex` L79, L95) between
`A ∈ GL(3, 𝔽_2)` and `D ∈ GL(d, 𝔽_2)` (`d = s - 3`), summed over ordered pairs `k₁ < k₂`. -/
def codimThreeCompat {s : ℕ} (hs : 5 ≤ s)
    (Θ : Matrix (Fin (s - (s - 3))) (Fin (s - (s - 3))) (Vec (s - 3)))
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)) : Prop :=
  ∀ i j : Fin 3, i ≠ j →
    Matrix.vecMul (Θ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) D =
      ∑ k₁ : Fin 3, ∑ k₂ ∈ Finset.Ioi k₁,
        (A i k₁ * A j k₂ + A i k₂ * A j k₁) • Θ ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩

theorem codimThreeCompat_def {s : ℕ} (hs : 5 ≤ s)
    (Θ : Matrix (Fin (s - (s - 3))) (Fin (s - (s - 3))) (Vec (s - 3)))
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)) :
    codimThreeCompat hs Θ A D =
      (∀ i j : Fin 3, i ≠ j →
        Matrix.vecMul (Θ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) D =
          ∑ k₁ : Fin 3, ∑ k₂ ∈ Finset.Ioi k₁,
            (A i k₁ * A j k₂ + A i k₂ * A j k₁) • Θ ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩) := by
  rw [codimThreeCompat]

/-- Erratum 4 (`sec5_n3.tex` L79, L95): summing `(A_{i k₁} A_{j k₂} + A_{i k₂} A_{j k₁}) b_{k₁, k₂}`
over all ordered pairs `(k₁, k₂) ∈ Fin 3 × Fin 3` (rather than `k₁ < k₂`) doubles every unordered
pair and vanishes identically in characteristic `2`. -/
theorem erratum4_symm_double_sum_eq_zero {s : ℕ} (hs : 5 ≤ s)
    {Θ : Matrix (Fin (s - (s - 3))) (Fin (s - (s - 3))) (Vec (s - 3))}
    (hDiag : ∀ k, Θ k k = 0) (hSym : ∀ k₁ k₂, Θ k₁ k₂ = Θ k₂ k₁)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (i j : Fin 3) :
    ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
      (A i k₁ * A j k₂ + A i k₂ * A j k₁) • Θ ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ = 0 := by
  ext m
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hd0 : Θ ⟨0, by omega⟩ ⟨0, by omega⟩ m = 0 := by rw [hDiag]; rfl
  have hd1 : Θ ⟨1, by omega⟩ ⟨1, by omega⟩ m = 0 := by rw [hDiag]; rfl
  have hd2 : Θ ⟨2, by omega⟩ ⟨2, by omega⟩ m = 0 := by rw [hDiag]; rfl
  have hs10 : Θ ⟨1, by omega⟩ ⟨0, by omega⟩ m = Θ ⟨0, by omega⟩ ⟨1, by omega⟩ m := by rw [hSym]
  have hs20 : Θ ⟨2, by omega⟩ ⟨0, by omega⟩ m = Θ ⟨0, by omega⟩ ⟨2, by omega⟩ m := by rw [hSym]
  have hs21 : Θ ⟨2, by omega⟩ ⟨1, by omega⟩ m = Θ ⟨1, by omega⟩ ⟨2, by omega⟩ m := by rw [hSym]
  have htwo : (2 : ZMod 2) = 0 := by decide
  rw [hd0, hd1, hd2, hs10, hs20, hs21]
  calc _ = 2 * ((A i 0 * A j 1 + A i 1 * A j 0) * Θ ⟨0, by omega⟩ ⟨1, by omega⟩ m +
               (A i 0 * A j 2 + A i 2 * A j 0) * Θ ⟨0, by omega⟩ ⟨2, by omega⟩ m +
               (A i 1 * A j 2 + A i 2 * A j 1) * Θ ⟨1, by omega⟩ ⟨2, by omega⟩ m) := by ring
    _ = 0 := by rw [htwo, zero_mul]

private lemma ordered_pair_sum_eq_full_sum {s : ℕ} (hs : 5 ≤ s)
    {Θ : Matrix (Fin (s - (s - 3))) (Fin (s - (s - 3))) (Vec (s - 3))}
    (hDiag : ∀ k, Θ k k = 0) (hSym : ∀ k₁ k₂, Θ k₁ k₂ = Θ k₂ k₁)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (i j : Fin 3) :
    (∑ k₁ : Fin 3, ∑ k₂ ∈ Finset.Ioi k₁,
      (A i k₁ * A j k₂ + A i k₂ * A j k₁) • Θ ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩) =
    ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
      (A i k₁ * A j k₂) • Θ ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ := by
  rw [sum_Ioi_fin3]; ext m
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hd0 : Θ ⟨0, by omega⟩ ⟨0, by omega⟩ m = 0 := by rw [hDiag]; rfl
  have hd1 : Θ ⟨1, by omega⟩ ⟨1, by omega⟩ m = 0 := by rw [hDiag]; rfl
  have hd2 : Θ ⟨2, by omega⟩ ⟨2, by omega⟩ m = 0 := by rw [hDiag]; rfl
  have hs10 : Θ ⟨1, by omega⟩ ⟨0, by omega⟩ m = Θ ⟨0, by omega⟩ ⟨1, by omega⟩ m := by rw [hSym]
  have hs20 : Θ ⟨2, by omega⟩ ⟨0, by omega⟩ m = Θ ⟨0, by omega⟩ ⟨2, by omega⟩ m := by rw [hSym]
  have hs21 : Θ ⟨2, by omega⟩ ⟨1, by omega⟩ m = Θ ⟨1, by omega⟩ ⟨2, by omega⟩ m := by rw [hSym]
  rw [hd0, hd1, hd2, hs10, hs20, hs21]; ring

private lemma altMul_sum_left {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)
    {ι : Type*} (S : Finset ι) (f : ι → V) (y : V) :
    altMul hT (∑ i ∈ S, f i) y = ∑ i ∈ S, altMul hT (f i) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, altMul_add_left, ih, Finset.sum_insert ha]

private lemma altMul_sum_right {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)
    {ι : Type*} (x : V) (S : Finset ι) (f : ι → V) :
    altMul hT x (∑ i ∈ S, f i) = ∑ i ∈ S, altMul hT x (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, altMul_add_right, ih, Finset.sum_insert ha]

private lemma eq_codimThreeBlockMatrix_of_stab {s : ℕ} (hs : 5 ≤ s)
    (M : Matrix (Fin s) (Fin s) (ZMod 2))
    (hstab : ∀ i : Fin s, ¬ i.val < 3 →
      Matrix.vecMul (stdBasis s i) M ∈ canonicalWeakKeySubspace s (s - 3) (by omega)) :
    M = codimThreeBlockMatrix hs
      (Matrix.of fun i j ↦ M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
      (Matrix.of fun i m ↦ M ⟨i.val, by omega⟩ ⟨3 + m.val, by omega⟩)
      (Matrix.of fun l m ↦ M ⟨3 + l.val, by omega⟩ ⟨3 + m.val, by omega⟩) := by
  ext i j; simp only [codimThreeBlockMatrix_apply, Matrix.of_apply]
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceDIte]; exact congrArg (M i) (Fin.ext (by dsimp; omega))
  · simp only [hi, hj, ↓reduceDIte]
    have h0 := mem_canonicalWeakKeySubspace_iff.mp (hstab i hi) j (by omega)
    rwa [vecMul_stdBasis] at h0
  · simp only [hi, hj, ↓reduceDIte]
    exact congrArg₂ M (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

private lemma tailVec_altMul_rowLinearEquiv_codimThree {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega))
    {u : Matrix.GeneralLinearGroup (Fin s) (ZMod 2)}
    {A : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    {B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2)}
    {D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)}
    (hu_eq : u.val = codimThreeBlockMatrix hs A B D) (i j : Fin 3) :
    tailVec (by omega : s - 3 ≤ s)
      (altMul hT (rowLinearEquiv u (stdBasis s ⟨i.val, by omega⟩))
        (rowLinearEquiv u (stdBasis s ⟨j.val, by omega⟩))) =
      ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
        (A i k₁ * A j k₂) •
          definingMatrix hT (by omega : s - 3 ≤ s) ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ := by
  have hd : s - 3 ≤ s := by omega
  have hForm := hasCanonicalBlockForm_of_weakKeySubspace_eq hT hd hDual hW
  have hSym := definingMatrix_symm hT hd
  ext m; rw [altMul_tailVec_sum_eq hT hd hForm hDual]
  let e3 : Fin 3 ≃ Fin (s - (s - 3)) := finCongr (by omega)
  rw [← Equiv.sum_comp e3]; simp_rw [← Equiv.sum_comp e3]; rw [Finset.sum_comm]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  have hfe : ∀ (r k : Fin 3),
      rowLinearEquiv u (stdBasis s ⟨r.val, by omega⟩) ⟨(e3 k).val, by omega⟩ = A r k := fun r k ↦ by
    rw [rowLinearEquiv_stdBasis, hu_eq]
    have hr3 : (⟨r.val, by omega⟩ : Fin s).val < 3 := r.isLt
    have hk3 : (e3 k).val < 3 := by dsimp [e3]; omega
    simp only [codimThreeBlockMatrix_apply, hr3, hk3, ↓reduceDIte]; rfl
  have hTheta_eq : definingMatrix hT hd (e3 k₂) (e3 k₁) =
      definingMatrix hT hd ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ := by rw [hSym]; rfl
  rw [hfe i k₁, hfe j k₂, hTheta_eq]

lemma rowLinearEquiv_mem_altAutGroup_iff_compat {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega))
    (u : Matrix.GeneralLinearGroup (Fin s) (ZMod 2)) :
    rowLinearEquiv u ∈ altAutGroup hT ↔
      ∃ (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
        (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
        (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)),
        IsUnit A ∧ IsUnit D ∧ u.val = codimThreeBlockMatrix hs A B D ∧
        codimThreeCompat hs (definingMatrix hT (by omega : s - 3 ≤ s)) A D := by
  have hd : s - 3 ≤ s := by omega
  have hForm := hasCanonicalBlockForm_of_weakKeySubspace_eq hT hd hDual hW
  rcases (thm_theta hT (by omega : s - 3 ≤ s - 2) hForm).mp
    ⟨by rw [hW, finrank_canonicalWeakKeySubspace], hDual, hW⟩ with ⟨hDiag, hSym, _⟩
  constructor
  · intro hf
    have hstab_of : ∀ v : Matrix.GeneralLinearGroup (Fin s) (ZMod 2),
        rowLinearEquiv v ∈ altAutGroup hT → ∀ i : Fin s, ¬ i.val < 3 →
        Matrix.vecMul (stdBasis s i) v.val ∈ canonicalWeakKeySubspace s (s - 3) hd :=
      fun v hv i hi ↦ by
        have hmap := weakKeySubspace_map_eq_of_mem_altAutGroup hT hv
        rw [hW] at hmap; rw [← rowLinearEquiv_apply, ← hmap]
        exact ⟨stdBasis s i, stdBasis_mem_canonicalWeakKeySubspace hd (by omega), rfl⟩
    let A := Matrix.of fun i j : Fin 3 ↦ u.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    let B := Matrix.of fun (i : Fin 3) (m : Fin (s - 3)) ↦
      u.val ⟨i.val, by omega⟩ ⟨3 + m.val, by omega⟩
    let D := Matrix.of fun l m : Fin (s - 3) ↦ u.val ⟨3 + l.val, by omega⟩ ⟨3 + m.val, by omega⟩
    have hu_eq : u.val = codimThreeBlockMatrix hs A B D :=
      eq_codimThreeBlockMatrix_of_stab hs u.val (hstab_of u hf)
    have hinv_mem : rowLinearEquiv u⁻¹ ∈ altAutGroup hT := by
      rw [← rowLinearEquiv_symm]; exact (altAutGroup hT).inv_mem hf
    let A' := Matrix.of fun i j : Fin 3 ↦ u⁻¹.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    let B' := Matrix.of fun (i : Fin 3) (m : Fin (s - 3)) ↦
      u⁻¹.val ⟨i.val, by omega⟩ ⟨3 + m.val, by omega⟩
    let D' := Matrix.of fun l m : Fin (s - 3) ↦
      u⁻¹.val ⟨3 + l.val, by omega⟩ ⟨3 + m.val, by omega⟩
    have huinv_eq : u⁻¹.val = codimThreeBlockMatrix hs A' B' D' :=
      eq_codimThreeBlockMatrix_of_stab hs u⁻¹.val (hstab_of u⁻¹ hinv_mem)
    have hmul1 : codimThreeBlockMatrix hs (A * A') (A * B' + B * D') (D * D') =
        codimThreeBlockMatrix hs 1 0 1 := by
      rw [← codimThreeBlockMatrix_mul, ← hu_eq, ← huinv_eq, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, codimThreeBlockMatrix_one]
    have hmul2 : codimThreeBlockMatrix hs (A' * A) (A' * B + B' * D) (D' * D) =
        codimThreeBlockMatrix hs 1 0 1 := by
      rw [← codimThreeBlockMatrix_mul, ← huinv_eq, ← hu_eq, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, codimThreeBlockMatrix_one]
    have hAA' : A * A' = 1 := (codimThreeBlockMatrix_extract hs (A * A') _ _).1.symm.trans
      (hmul1 ▸ (codimThreeBlockMatrix_extract hs 1 0 1).1)
    have hA'A : A' * A = 1 := (codimThreeBlockMatrix_extract hs (A' * A) _ _).1.symm.trans
      (hmul2 ▸ (codimThreeBlockMatrix_extract hs 1 0 1).1)
    have hDD' : D * D' = 1 := (codimThreeBlockMatrix_extract hs _ _ (D * D')).2.2.symm.trans
      (hmul1 ▸ (codimThreeBlockMatrix_extract hs 1 0 1).2.2)
    have hD'D : D' * D = 1 := (codimThreeBlockMatrix_extract hs _ _ (D' * D)).2.2.symm.trans
      (hmul2 ▸ (codimThreeBlockMatrix_extract hs 1 0 1).2.2)
    refine ⟨A, B, D, ⟨⟨A, A', hAA', hA'A⟩, rfl⟩, ⟨⟨D, D', hDD', hD'D⟩, rfl⟩, hu_eq, ?_⟩
    intro i j _; rw [ordered_pair_sum_eq_full_sum hs hDiag hSym]
    have htail := congrArg (tailVec hd) ((mem_altAutGroup_iff_altMul hT).mp hf
      (stdBasis s ⟨i.val, by omega⟩) (stdBasis s ⟨j.val, by omega⟩))
    rw [rowLinearEquiv_apply, hu_eq, tailVec_vecMul_codimThreeBlockMatrix_of_mem_canonical hs A B D
        (altMul_mem_canonicalWeakKeySubspace hT hd hForm _ _),
      altMul_stdBasis_head hT hd hForm ⟨j.val, by omega⟩ ⟨i.val, by omega⟩,
      hSym ⟨j.val, by omega⟩ ⟨i.val, by omega⟩,
      tailVec_altMul_rowLinearEquiv_codimThree hs hT hDual hW hu_eq i j] at htail
    exact htail
  · rintro ⟨A, B, D, _, _, hu_eq, hCompat⟩; rw [mem_altAutGroup_iff_altMul]
    have hmem_weak_of_ge : ∀ r : Fin s, ¬ r.val < 3 →
        rowLinearEquiv u (stdBasis s r) ∈ weakKeySubspace hT := fun r hr_ge ↦ by
      rw [hW, mem_canonicalWeakKeySubspace_iff]; intro idx hidx
      have hidx_eq : (⟨(⟨idx.val, by omega⟩ : Fin 3).val, by omega⟩ : Fin s) = idx := rfl
      rw [rowLinearEquiv_apply, hu_eq, ← hidx_eq, vecMul_codimThreeBlockMatrix_head]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [stdBasis_ne s (fun h : (⟨k.val, by omega⟩ : Fin s) = r ↦
          hr_ge (by rw [← h]; exact k.isLt)), zero_mul]
    have hbasis : ∀ r₁ r₂ : Fin s,
        rowLinearEquiv u (altMul hT (stdBasis s r₁) (stdBasis s r₂)) =
        altMul hT (rowLinearEquiv u (stdBasis s r₁)) (rowLinearEquiv u (stdBasis s r₂)) := by
      intro r₁ r₂; by_cases hr1 : r₁.val < 3 <;> by_cases hr2 : r₂.val < 3
      · obtain ⟨i, hi⟩ : ∃ i : Fin 3, (⟨i.val, by omega⟩ : Fin s) = r₁ := ⟨⟨r₁.val, hr1⟩, rfl⟩
        obtain ⟨j, hj⟩ : ∃ j : Fin 3, (⟨j.val, by omega⟩ : Fin s) = r₂ := ⟨⟨r₂.val, hr2⟩, rfl⟩
        rw [← hi, ← hj]
        have hLHS_can : rowLinearEquiv u (altMul hT (stdBasis s ⟨i.val, by omega⟩)
            (stdBasis s ⟨j.val, by omega⟩)) ∈ canonicalWeakKeySubspace s (s - 3) hd := by
          rw [mem_canonicalWeakKeySubspace_iff]; intro r hr
          have hr_eq : (⟨(⟨r.val, by omega⟩ : Fin 3).val, by omega⟩ : Fin s) = r := rfl
          rw [rowLinearEquiv_apply, hu_eq, ← hr_eq, vecMul_codimThreeBlockMatrix_head]
          exact Finset.sum_eq_zero fun k _ ↦ by
            rw [altMul_apply_lt_of_hasCanonicalBlockForm hT hd hForm _ _ (by dsimp; omega),
              zero_mul]
        apply eq_of_mem_canonicalWeakKeySubspace_of_tailVec_eq hd hLHS_can
          (altMul_mem_canonicalWeakKeySubspace hT hd hForm _ _)
        rw [rowLinearEquiv_apply, hu_eq,
          tailVec_vecMul_codimThreeBlockMatrix_of_mem_canonical hs A B D
            (altMul_mem_canonicalWeakKeySubspace hT hd hForm _ _),
          altMul_stdBasis_head hT hd hForm ⟨j.val, by omega⟩ ⟨i.val, by omega⟩,
          hSym ⟨j.val, by omega⟩ ⟨i.val, by omega⟩,
          tailVec_altMul_rowLinearEquiv_codimThree hs hT hDual hW hu_eq i j]
        by_cases hij : i = j
        · subst hij
          rw [hDiag, Matrix.zero_vecMul, ← ordered_pair_sum_eq_full_sum hs hDiag hSym]
          refine (Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_).symm
          rw [mul_comm (A i k₂) (A i k₁), zmod2_add_self'', zero_smul]
        · rw [hCompat i j hij, ordered_pair_sum_eq_full_sum hs hDiag hSym]
      · rw [altMul_stdBasis_eq_zero_of_ge hT hd hForm (Or.inr (by omega)), map_zero, altMul_def,
          (mem_weakKeySubspace_iff (hT := hT)).mp (hmem_weak_of_ge r₂ hr2) _, zmod2_add_self'']
      · rw [altMul_stdBasis_eq_zero_of_ge hT hd hForm (Or.inl (by omega)), map_zero, altMul_comm,
          altMul_def, (mem_weakKeySubspace_iff (hT := hT)).mp (hmem_weak_of_ge r₁ hr1) _,
          zmod2_add_self'']
      · rw [altMul_stdBasis_eq_zero_of_ge hT hd hForm (Or.inl (by omega)), map_zero, altMul_comm,
          altMul_def, (mem_weakKeySubspace_iff (hT := hT)).mp (hmem_weak_of_ge r₁ hr1) _,
          zmod2_add_self'']
    intro x y
    conv_lhs => rw [vec_eq_sum_stdBasis x, vec_eq_sum_stdBasis y, altMul_sum_left]
    rw [map_sum]
    conv_rhs =>
      rw [vec_eq_sum_stdBasis x, vec_eq_sum_stdBasis y, map_sum, map_sum, altMul_sum_left]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [altMul_sum_right, map_sum, altMul_sum_right]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rcases zmod2_cases' (x r₁) with h0 | h1 <;> rcases zmod2_cases' (y r₂) with h0' | h1'
    · simp [h0, h0']
    · simp [h0, h1']
    · simp [h1, h0']
    · simp only [h1, h1', one_smul]; exact hbasis r₁ r₂

/-- Theorem `thm:caratt_ho_n3` (`sec5_n3.tex` L67–100, matrix form): a matrix `Λ : (ZMod 2)^{s × s}`
defines an element of `altAutGroup hT` if and only if `Λ = [[A, B], [0_{d, 3}, D]]` with
`IsUnit A`, `IsUnit D`, and the compatibility equations hold. -/
theorem thm_caratt_ho_n3_matrix {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega))
    (Λ : Matrix (Fin s) (Fin s) (ZMod 2)) :
    (∃ u : Matrix.GeneralLinearGroup (Fin s) (ZMod 2),
        u.val = Λ ∧ rowLinearEquiv u ∈ altAutGroup hT) ↔
      ∃ (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
        (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
        (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)),
        IsUnit A ∧ IsUnit D ∧ Λ = codimThreeBlockMatrix hs A B D ∧
        codimThreeCompat hs (definingMatrix hT (by omega : s - 3 ≤ s)) A D := by
  constructor
  · rintro ⟨u, rfl, hu⟩; exact (rowLinearEquiv_mem_altAutGroup_iff_compat hs hT hDual hW u).mp hu
  · rintro ⟨A, B, D, hA, hD, rfl, hCompat⟩
    rcases isUnit_codimThreeBlockMatrix_of_isUnit hs B hA hD with ⟨u, hu⟩
    refine ⟨u, hu, (rowLinearEquiv_mem_altAutGroup_iff_compat hs hT hDual hW u).mpr
      ⟨A, B, D, hA, hD, hu, hCompat⟩⟩

/-- Theorem `thm:caratt_ho_n3` (`sec5_n3.tex` L67–100, linear-equivalence form): `f ∈ GL(Vec s, +)`
belongs to `altAutGroup hT` if and only if `f` acts as right multiplication by
`[[A, B], [0_{d, 3}, D]]` with `IsUnit A`, `IsUnit D`, and the compatibility equations hold. -/
theorem thm_caratt_ho_n3 {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega))
    (f : Vec s ≃ₗ[ZMod 2] Vec s) :
    f ∈ altAutGroup hT ↔
      ∃ (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
        (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
        (D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2)),
        IsUnit A ∧ IsUnit D ∧
        (∀ v : Vec s, f v = Matrix.vecMul v (codimThreeBlockMatrix hs A B D)) ∧
        codimThreeCompat hs (definingMatrix hT (by omega : s - 3 ≤ s)) A D := by
  rw [← rowLinearEquiv_glOfLinearEquiv f, rowLinearEquiv_mem_altAutGroup_iff_compat hs hT hDual hW]
  constructor
  · rintro ⟨A, B, D, hA, hD, hu_eq, hCompat⟩
    exact ⟨A, B, D, hA, hD, fun v ↦ by rw [rowLinearEquiv_apply, hu_eq], hCompat⟩
  · rintro ⟨A, B, D, hA, hD, hact, hCompat⟩; refine ⟨A, B, D, hA, hD, ?_, hCompat⟩
    ext i j; have h := congrFun (hact (stdBasis s i)) j
    rwa [rowLinearEquiv_stdBasis, vecMul_stdBasis] at h

/-- Canonical choice of `GL(m, 𝔽_2)` witness from an `IsUnit` proof on a `ZMod 2` matrix. -/
noncomputable def unitOfIsUnit {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2))
    (h : IsUnit M) : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) := Classical.choose h

theorem unitOfIsUnit_def {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) (h : IsUnit M) :
    unitOfIsUnit M h = Classical.choose h := by rw [unitOfIsUnit]

lemma unitOfIsUnit_val {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) (h : IsUnit M) :
    (unitOfIsUnit M h).val = M := by rw [unitOfIsUnit_def]; exact Classical.choose_spec h

lemma unitOfIsUnit_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) (h : IsUnit M)
    (u : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) (hu : u.val = M) :
    unitOfIsUnit M h = u := Units.ext ((unitOfIsUnit_val M h).trans hu.symm)

private noncomputable def codimThreeOfBlocks {s : ℕ} (hs : 5 ≤ s)
    (uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))
    (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    (uD : Matrix.GeneralLinearGroup (Fin (s - 3)) (ZMod 2)) : Vec s ≃ₗ[ZMod 2] Vec s :=
  rowLinearEquiv (unitOfIsUnit (codimThreeBlockMatrix hs uA.val B uD.val)
    (isUnit_codimThreeBlockMatrix_of_isUnit hs B uA.isUnit uD.isUnit))

private lemma codimThreeOfBlocks_apply {s : ℕ} (hs : 5 ≤ s)
    (uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))
    (B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
    (uD : Matrix.GeneralLinearGroup (Fin (s - 3)) (ZMod 2)) (v : Vec s) :
    codimThreeOfBlocks hs uA B uD v =
      Matrix.vecMul v (codimThreeBlockMatrix hs uA.val B uD.val) := by
  rw [codimThreeOfBlocks, rowLinearEquiv_apply, unitOfIsUnit_val]

/-- Explicit bijection between `altAutGroup hT` and valid block triples `(A, D, B)` in
codimension `3`. -/
noncomputable def altAutGroupCodimThreeEquiv {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega)) :
    altAutGroup hT ≃
      { p : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) ×
            Matrix.GeneralLinearGroup (Fin (s - 3)) (ZMod 2) //
        codimThreeCompat hs (definingMatrix hT (by omega : s - 3 ≤ s)) p.1.val p.2.val } ×
      Matrix (Fin 3) (Fin (s - 3)) (ZMod 2) where
  toFun f :=
    let A := Matrix.of fun i j : Fin 3 ↦ f.1 (stdBasis s ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
    let B := Matrix.of fun (i : Fin 3) (m : Fin (s - 3)) ↦
      f.1 (stdBasis s ⟨i.val, by omega⟩) ⟨3 + m.val, by omega⟩
    let D := Matrix.of fun l m : Fin (s - 3) ↦
      f.1 (stdBasis s ⟨3 + l.val, by omega⟩) ⟨3 + m.val, by omega⟩
    have hABD : ∃ (hA : IsUnit A) (hD : IsUnit D),
        codimThreeCompat hs (definingMatrix hT (by omega : s - 3 ≤ s)) A D := by
      rcases (thm_caratt_ho_n3 hs hT hDual hW f.1).mp f.2 with
        ⟨A', B', D', hA', hD', hact, hCompat⟩
      have hA_eq : A = A' := by ext i j; simp [A, hact, vecMul_stdBasis]
      have hD_eq : D = D' := by ext l m; simp [D, hact, vecMul_stdBasis]
      rw [hA_eq, hD_eq]; exact ⟨hA', hD', hCompat⟩
    (⟨(unitOfIsUnit A hABD.1, unitOfIsUnit D hABD.2.1), by
        rw [unitOfIsUnit_val, unitOfIsUnit_val]; exact hABD.2.2⟩, B)
  invFun q :=
    ⟨codimThreeOfBlocks hs q.1.1.1 q.2 q.1.1.2,
      (rowLinearEquiv_mem_altAutGroup_iff_compat hs hT hDual hW _).mpr
        ⟨q.1.1.1.val, q.2, q.1.1.2.val, q.1.1.1.isUnit, q.1.1.2.isUnit,
          unitOfIsUnit_val _ _, q.1.2⟩⟩
  left_inv f := by
    apply Subtype.ext; apply LinearEquiv.ext; intro v
    rcases (thm_caratt_ho_n3 hs hT hDual hW f.1).mp f.2 with ⟨A', B', D', _, _, hact, _⟩
    dsimp only; rw [codimThreeOfBlocks_apply, unitOfIsUnit_val, unitOfIsUnit_val]
    let A := Matrix.of fun i j : Fin 3 ↦ f.1 (stdBasis s ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
    let B := Matrix.of fun (i : Fin 3) (m : Fin (s - 3)) ↦
      f.1 (stdBasis s ⟨i.val, by omega⟩) ⟨3 + m.val, by omega⟩
    let D := Matrix.of fun l m : Fin (s - 3) ↦
      f.1 (stdBasis s ⟨3 + l.val, by omega⟩) ⟨3 + m.val, by omega⟩
    have hbasis_eq : ∀ idx : Fin s,
        Matrix.vecMul (stdBasis s idx) (codimThreeBlockMatrix hs A B D) = f.1 (stdBasis s idx) := by
      intro idx; ext j; rw [vecMul_stdBasis, codimThreeBlockMatrix_apply]
      by_cases hi : idx.val < 3 <;> by_cases hj : j.val < 3
      · simp only [hi, hj, ↓reduceDIte, A, Matrix.of_apply]
      · simp only [hi, hj, ↓reduceDIte, B, Matrix.of_apply]
        exact congrArg (f.1 (stdBasis s ⟨idx.val, by omega⟩)) (Fin.ext (by dsimp; omega))
      · simp only [hi, hj, ↓reduceDIte]; rw [hact, vecMul_stdBasis, codimThreeBlockMatrix_apply]
        simp [hi, hj]
      · simp only [hi, hj, ↓reduceDIte, D, Matrix.of_apply]
        exact congrArg₂ (fun a b ↦ f.1 (stdBasis s a) b)
          (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    conv_lhs => rw [vec_eq_sum_stdBasis v, Matrix.sum_vecMul]
    conv_rhs => rw [vec_eq_sum_stdBasis v, map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Matrix.smul_vecMul, map_smul, hbasis_eq]
  right_inv q := by
    rcases q with ⟨⟨⟨uA, uD⟩, hCompat⟩, B⟩
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
    · refine unitOfIsUnit_eq _ _ uA (by ext i j; simp [codimThreeOfBlocks_apply, vecMul_stdBasis])
    · refine unitOfIsUnit_eq _ _ uD
        (by ext l m; simp [codimThreeOfBlocks_apply, vecMul_stdBasis])
    · ext i m; simp [codimThreeOfBlocks_apply, vecMul_stdBasis]

end BlockCharacterization

end Papers.arxiv_2403_20059

