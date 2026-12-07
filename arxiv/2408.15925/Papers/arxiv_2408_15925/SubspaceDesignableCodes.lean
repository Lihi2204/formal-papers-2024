module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeyuan Chen, Zihan Zhang, "Explicit Folded
   Reed-Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds",
   arXiv:2408.15925 (v3), https://arxiv.org/abs/2408.15925v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AverageRadius
public import PaperLib.InformationTheory.Coding.FoldedReedSolomon
public import PaperLib.InformationTheory.Coding.ListRecovery
public import PaperLib.InformationTheory.Coding.MultiplicityCode
public import PaperLib.InformationTheory.Coding.SubspaceDesign
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_15925.AffineHypergraph
public import Papers.arxiv_2408_15925.LossBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strong Subspace Designable Codes and Modular List-Decoding

This module formalizes Appendix B of Chen and Zhang (`arXiv:2408.15925v3`), bridging
`InformationTheory.IsStrongSubspaceDesign` to linear evaluation codes via coordinate kernel
subspaces `evalKernelSubspace`, proving the subspace-design lower bound (`thm:lowerbounddesign`),
non-distinctness lemma (`lem:non-distinctdesign`), and general list-decoding theorem
(`thm:generalize`), together with modular specializations recovering `thm:main` (folded
Reed–Solomon codes) and `thm:main_mul` (univariate multiplicity codes) and a concrete `ZMod 7`
witness.
-/

namespace Papers.arxiv_2408_15925

public section

open InformationTheory

/-! ### Strong subspace designable codes (`def:designcodes`) -/

section DesignableCodes

/-- The `i`-th coordinate evaluation kernel subspace of a linear encoder `enc : V →ₗ[F] (ι → α)`,
consisting of all messages `v : V` satisfying `enc v i = 0`. -/
def evalKernelSubspace {F V ι α : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    [AddCommMonoid α] [Module F α] (enc : V →ₗ[F] (ι → α)) (i : ι) : Submodule F V :=
  LinearMap.ker ((LinearMap.proj i).comp enc)

/-- Definitional expansion of `evalKernelSubspace`. -/
theorem evalKernelSubspace_def {F V ι α : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    [AddCommMonoid α] [Module F α] (enc : V →ₗ[F] (ι → α)) (i : ι) :
    evalKernelSubspace enc i = LinearMap.ker ((LinearMap.proj i).comp enc) := by
  rw [evalKernelSubspace]

/-- A message `v` lies in `evalKernelSubspace enc i` if and only if `enc v i = 0`. -/
@[simp, grind =]
theorem mem_evalKernelSubspace {F V ι α : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    [AddCommMonoid α] [Module F α] {enc : V →ₗ[F] (ι → α)} {i : ι} {v : V} :
    v ∈ evalKernelSubspace enc i ↔ enc v i = 0 := by
  simp [evalKernelSubspace_def]

/-- A linear encoder `enc : V →ₗ[F] (ι → α)` forms an **`(ℓ, A)`-strong subspace designable
code** (`def:designcodes`) if its coordinate kernel subspaces `evalKernelSubspace enc` form an
`(ℓ, A)`-strong subspace design (`InformationTheory.IsStrongSubspaceDesign`). -/
def IsStrongSubspaceDesignableCode {F V ι α : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup α] [Module F α] [Fintype ι]
    (enc : V →ₗ[F] (ι → α)) (ℓ : ℕ) (A : ℝ) : Prop :=
  IsStrongSubspaceDesign (evalKernelSubspace enc) ℓ A

/-- Definitional expansion of `IsStrongSubspaceDesignableCode`. -/
theorem isStrongSubspaceDesignableCode_def {F V ι α : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup α] [Module F α] [Fintype ι]
    (enc : V →ₗ[F] (ι → α)) (ℓ : ℕ) (A : ℝ) :
    IsStrongSubspaceDesignableCode enc ℓ A =
      IsStrongSubspaceDesign (evalKernelSubspace enc) ℓ A := by
  rw [IsStrongSubspaceDesignableCode]

/-- Unfolding equivalence for `IsStrongSubspaceDesignableCode`. -/
@[simp, grind =]
theorem isStrongSubspaceDesignableCode_iff {F V ι α : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup α] [Module F α] [Fintype ι]
    {enc : V →ₗ[F] (ι → α)} {ℓ : ℕ} {A : ℝ} :
    IsStrongSubspaceDesignableCode enc ℓ A ↔
      IsStrongSubspaceDesign (evalKernelSubspace enc) ℓ A := by
  rw [isStrongSubspaceDesignableCode_def]

/-- The coordinate kernel subspaces of `frsEvalLinearMap` coincide with `frsKernelSubspace`. -/
theorem evalKernelSubspace_frsEvalLinearMap {ι F : Type*} [CommSemiring F]
    (s : ℕ) (γ : F) (α : ι → F) (k : ℕ) :
    evalKernelSubspace (frsEvalLinearMap s γ α k) = frsKernelSubspace s γ α k := by
  funext i
  ext f
  simp [mem_evalKernelSubspace, mem_frsKernelSubspace, funext_iff]

/-- The coordinate kernel subspaces of `multEvalLinearMap` coincide with `multKernelSubspace`. -/
theorem evalKernelSubspace_multEvalLinearMap {ι F : Type*} [CommSemiring F]
    (s : ℕ) (α : ι → F) (k : ℕ) :
    evalKernelSubspace (multEvalLinearMap s α k) = multKernelSubspace s α k := by
  funext i
  ext f
  simp [mem_evalKernelSubspace, mem_multKernelSubspace, funext_iff]

/-- Over any field `F` where `d ↦ γ ^ d` is injective on `Fin k`, `frsEvalLinearMap s γ α k` is an
`(ℓ, ℓ * (k - 1) / (s - ℓ + 1))`-strong subspace designable code for all `ℓ ≤ s`. -/
theorem frs_isStrongSubspaceDesignableCode_of_injective_pow {ι F : Type*} [Field F] [Fintype ι]
    {s k ℓ : ℕ} {γ : F} {α : ι → F}
    (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (hα : IsAppropriateEvalPoints s γ α) (hℓ : ℓ ≤ s) :
    IsStrongSubspaceDesignableCode (frsEvalLinearMap s γ α k) ℓ
      (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ)) := by
  rw [isStrongSubspaceDesignableCode_iff, evalKernelSubspace_frsEvalLinearMap]
  exact isStrongSubspaceDesign_frsKernelSubspace hγ hα hℓ

/-- Over a finite field `F` with multiplicative generator `γ : Fˣ` and `k < Fintype.card F`,
`frsEvalLinearMap s (γ : F) α k` is an `(ℓ, ℓ * (k - 1) / (s - ℓ + 1))`-strong subspace
designable code for all `ℓ ≤ s`. -/
theorem frs_isStrongSubspaceDesignableCode {ι F : Type*} [Field F] [Fintype F] [Fintype ι]
    {s k ℓ : ℕ} {γ : Fˣ} (hγ : Subgroup.zpowers γ = ⊤) (hk : k < Fintype.card F)
    {α : ι → F} (hα : IsAppropriateEvalPoints s (γ : F) α) (hℓ : ℓ ≤ s) :
    IsStrongSubspaceDesignableCode (frsEvalLinearMap s (γ : F) α k) ℓ
      (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ)) := by
  rw [isStrongSubspaceDesignableCode_iff, evalKernelSubspace_frsEvalLinearMap]
  exact isStrongSubspaceDesign_frsKernelSubspace_of_isGenerator hγ hk hα hℓ

/-- Over any field `F` with `ringChar F = 0 ∨ k ≤ ringChar F`, `multEvalLinearMap s α k` is an
`(ℓ, ℓ * (k - 1) / (s - ℓ + 1))`-strong subspace designable code for all `ℓ ≤ s`. -/
theorem mult_isStrongSubspaceDesignableCode {ι F : Type*} [Field F] [Fintype ι]
    {s k ℓ : ℕ} {α : ι → F} (hα : Function.Injective α)
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F) (hℓ : ℓ ≤ s) :
    IsStrongSubspaceDesignableCode (multEvalLinearMap s α k) ℓ
      (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ)) := by
  rw [isStrongSubspaceDesignableCode_iff, evalKernelSubspace_multEvalLinearMap]
  exact isStrongSubspaceDesign_multKernelSubspace hα hchar hℓ

/-- Over `ZMod p` with `k ≤ p`, `multEvalLinearMap s α k` is an
`(ℓ, ℓ * (k - 1) / (s - ℓ + 1))`-strong subspace designable code for all `ℓ ≤ s`. -/
theorem mult_isStrongSubspaceDesignableCode_zmod {ι : Type*} [Fintype ι] {p s k ℓ : ℕ}
    [Fact p.Prime] {α : ι → ZMod p} (hα : Function.Injective α) (hk : k ≤ p) (hℓ : ℓ ≤ s) :
    IsStrongSubspaceDesignableCode (multEvalLinearMap s α k) ℓ
      (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ)) := by
  rw [isStrongSubspaceDesignableCode_iff, evalKernelSubspace_multEvalLinearMap]
  exact isStrongSubspaceDesign_multKernelSubspace_zmod hα hk hℓ

end DesignableCodes

/-! ### Subspace-intersection lower bound (`thm:lowerbounddesign`) -/

section LowerBoundDesign

/-- Pointwise form of `thm:lowerbounddesign`: for each coordinate `i : ι`, the affine dimension of
the agreement hyperedge `agreementEdge enc y (insert 0 S) i` is at most
`Module.finrank F ↥(evalKernelSubspace enc i ⊓ Submodule.span F (S : Set V))`. -/
theorem affineDim_agreementEdge_le_finrank_inf {F V ι α : Type*}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup α] [Module F α]
    [DecidableEq V] [DecidableEq α]
    (enc : V →ₗ[F] (ι → α)) (S : Finset V) (y : ι → α) (i : ι) :
    affineDim F (agreementEdge enc y (insert (0 : V) S) i) ≤
      Module.finrank F ↥(evalKernelSubspace enc i ⊓ Submodule.span F (S : Set V)) := by
  set W : Submodule F V := Submodule.span F (S : Set V)
  set E_i : Finset V := agreementEdge enc y (insert (0 : V) S) i
  set t : ℕ := affineDim F E_i
  rcases E_i.eq_empty_or_nonempty with hEe | hEne
  · simp [t, hEe]
  obtain ⟨g₀, hg₀, g, hg, hli⟩ := exists_linearIndependent_sub_of_affineDim F hEne (t := t) rfl
  have hg₀mem := mem_agreementEdge.mp hg₀
  have hg₀W : g₀ ∈ W := by
    rcases Finset.mem_insert.mp hg₀mem.1 with rfl | hS
    · exact W.zero_mem
    · exact Submodule.subset_span hS
  have hmem : ∀ a : Fin t, g a - g₀ ∈ evalKernelSubspace enc i ⊓ W := fun a ↦ by
    have hga := mem_agreementEdge.mp (hg a)
    have hker : g a - g₀ ∈ evalKernelSubspace enc i := by
      rw [mem_evalKernelSubspace, map_sub, Pi.sub_apply, hga.2, hg₀mem.2, sub_self]
    have hgaW : g a ∈ W := by
      rcases Finset.mem_insert.mp hga.1 with h0 | hS
      · rw [h0]; exact W.zero_mem
      · exact Submodule.subset_span hS
    exact ⟨hker, W.sub_mem hgaW hg₀W⟩
  let hvec : Fin t → ↥(evalKernelSubspace enc i ⊓ W) := fun a ↦ ⟨g a - g₀, hmem a⟩
  have hli_sub : LinearIndependent F hvec :=
    hli.of_comp (evalKernelSubspace enc i ⊓ W).subtype
  have : Module.Finite F W := Module.Finite.span_of_finite F S.finite_toSet
  have : Module.Finite F ↥(evalKernelSubspace enc i ⊓ W) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective _)
  let U : Submodule F ↥(evalKernelSubspace enc i ⊓ W) := Submodule.span F (Set.range hvec)
  let bU : Module.Basis (Fin t) F U := Module.Basis.span hli_sub
  have hUdim : Module.finrank F U = t := by
    rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
  calc
    t = Module.finrank F U := hUdim.symm
    _ ≤ Module.finrank F ↥(evalKernelSubspace enc i ⊓ W) := Submodule.finrank_le U

/-- Sum form of `thm:lowerbounddesign`:
`∑ i, affineDim F (agreementEdge enc y (insert 0 S) i) ≤ ∑ i, dim_F (H i ⊓ W)`. -/
theorem thm_lowerbounddesign {F V ι α : Type*}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup α] [Module F α]
    [Fintype ι] [DecidableEq V] [DecidableEq α]
    (enc : V →ₗ[F] (ι → α)) (S : Finset V) (y : ι → α) :
    let W : Submodule F V := Submodule.span F (S : Set V)
    let E : ι → Finset V := agreementEdge enc y (insert (0 : V) S)
    ∑ i : ι, affineDim F (E i) ≤
      ∑ i : ι, Module.finrank F ↥(evalKernelSubspace enc i ⊓ W) := by
  dsimp only
  exact Finset.sum_le_sum fun i _ ↦ affineDim_agreementEdge_le_finrank_inf enc S y i

end LowerBoundDesign

/-! ### Non-distinctness and general list-decoding theorem (`thm:generalize`) -/

section Generalize

/-- Non-distinctness lemma for strong subspace designable codes (`lem:non-distinctdesign`): if
`enc : V →ₗ[F] (ι → α)` is an `(ℓ, ℓ * (k - 1) / (s - ℓ + 1))`-strong subspace designable code
for `1 ≤ ℓ ≤ min s (S.card - 1)` (where `k = dim_F V`), then a set `S` of cardinality
`2 ≤ S.card ≤ s + 1` cannot have hypergraph weight at least `(S.card - 1) * k / (s + 2 - S.card)`.
-/
theorem lem_non_distinctdesign {F V ι α : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup α] [Module F α] [Fintype ι] [DecidableEq α]
    (enc : V →ₗ[F] (ι → α)) {s k : ℕ} (hk : Module.finrank F V = k)
    {y : ι → α} {S : Finset V} (hS2 : 2 ≤ S.card) (hSs : S.card ≤ s + 1)
    (hdesign : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ min s (S.card - 1) →
      IsStrongSubspaceDesignableCode enc ℓ (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ)))
    (hheavy : ((S.card - 1 : ℕ) : ℝ) * (k : ℝ) / ((s + 2 - S.card : ℕ) : ℝ) ≤
      (hypergraphWeight (agreementEdge enc y S) : ℝ)) :
    False := by
  classical
  obtain ⟨S₀, hS₀S, hS₀2, hS₀heavy, hS₀proper⟩ :=
    exists_minimal_heavy_subset S hS2 s (k : ℝ)
      (agreementEdge enc y S) (agreementEdge_subset _ _ _) hheavy
  have hS₀s : S₀.card ≤ s + 1 := (Finset.card_le_card hS₀S).trans hSs
  have hS₀_restrict :
      restrictEdges (agreementEdge enc y S) S₀ = agreementEdge enc y S₀ := by
    funext i
    exact restrictEdges_agreementEdge _ _ hS₀S i
  rw [hS₀_restrict] at hS₀heavy
  have hS₀proper' : ∀ H : Finset V, H ⊂ S₀ → 2 ≤ H.card →
      (hypergraphWeight (restrictEdges (agreementEdge enc y S₀) H) : ℝ) <
        ((H.card - 1 : ℕ) : ℝ) * (k : ℝ) / ((s + 2 - H.card : ℕ) : ℝ) := by
    intro H hHS₀ hH2
    have hreq : restrictEdges (agreementEdge enc y S₀) H =
        restrictEdges (agreementEdge enc y S) H := by
      funext i
      rw [restrictEdges_agreementEdge _ _ hHS₀.subset i,
        restrictEdges_agreementEdge _ _ (hHS₀.subset.trans hS₀S) i]
    rw [hreq]
    exact hS₀proper H hHS₀ hH2
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
  have hshift := minimal_heavy_shift_sub hv₀ s (k : ℝ)
    (agreementEdge_subset enc y S₀) hS₀heavy hS₀proper'
  dsimp only at hshift
  obtain ⟨h0F, hFcard, hins, hE'sub, hFheavy, hFproper⟩ := hshift
  set F_set : Finset V := (S₀.erase v₀).image (· - v₀)
  set E' : ι → Finset V := fun i ↦ (agreementEdge enc y S₀ i).image (· - v₀)
  set y' : ι → α := y - enc v₀
  have hE'_eq : E' = agreementEdge enc y' (insert (0 : V) F_set) := by
    funext i
    rw [hins]
    exact (agreementEdge_image_sub enc y S₀ v₀ i).symm
  have hL1 : 1 ≤ F_set.card := by omega
  have hLs : F_set.card ≤ s := by omega
  have hden_eq : s + 1 - F_set.card = s - F_set.card + 1 := by omega
  rw [hden_eq] at hFheavy
  have hbound := mul_sum_affineDim_ge_of_minimal_heavy F F_set h0F hL1 hLs
    (Nat.cast_nonneg k) E' hE'sub hFheavy hFproper
  set W : Submodule F V := Submodule.span F (F_set : Set V)
  set ℓ : ℕ := Module.finrank F W
  have : Module.Finite F W := Module.Finite.span_of_finite F F_set.finite_toSet
  have hℓpos : 1 ≤ ℓ := by
    obtain ⟨v, hvF⟩ := Finset.card_pos.mp (by omega : 0 < F_set.card)
    have hvne : v ≠ 0 := h0F v hvF
    have hle : (F ∙ v) ≤ W := (Submodule.span_singleton_le_iff_mem v _).mpr
      (Submodule.subset_span hvF)
    have h1 := finrank_le_of_le_of_finite hle
    rwa [finrank_span_singleton hvne] at h1
  have hℓleF : ℓ ≤ F_set.card := finrank_span_finset_le_card F_set
  have hℓs : ℓ ≤ s := hℓleF.trans hLs
  have hℓS : ℓ ≤ S.card - 1 := by
    have := Finset.card_le_card hS₀S
    omega
  have hℓk : ℓ ≤ k := by
    rw [← hk]
    exact Submodule.finrank_le W
  have hkpos : 1 ≤ k := hℓpos.trans hℓk
  have hbound_nat : ℓ * k ≤ (s - ℓ + 1) * ∑ i : ι, affineDim F (E' i) := by
    exact_mod_cast hbound
  have hlow := thm_lowerbounddesign enc F_set y'
  rw [← hE'_eq] at hlow
  have hdes := (hdesign ℓ hℓpos (le_min hℓs hℓS)).sum_finrank_inf_le W rfl
  have hsL_pos : (0 : ℝ) < ((s - ℓ + 1 : ℕ) : ℝ) := by positivity
  have hmul_des :
      ((s - ℓ + 1 : ℕ) : ℝ) * ∑ i : ι, (Module.finrank F ↥(evalKernelSubspace enc i ⊓ W) : ℝ) ≤
        ((ℓ * (k - 1) : ℕ) : ℝ) :=
    (le_div_iff₀' hsL_pos).mp hdes
  have hdes_nat :
      (s - ℓ + 1) * ∑ i : ι, Module.finrank F ↥(evalKernelSubspace enc i ⊓ W) ≤ ℓ * (k - 1) := by
    exact_mod_cast hmul_des
  have hcontra : ℓ * k ≤ ℓ * (k - 1) :=
    hbound_nat.trans ((Nat.mul_le_mul_left (s - ℓ + 1) hlow).trans hdes_nat)
  have hlt : ℓ * (k - 1) < ℓ * k := Nat.mul_lt_mul_of_pos_left (by omega) hℓpos
  omega

/-- Sharp form of `thm:generalize` requiring the subspace design bound only for `1 ≤ ℓ ≤ L` and
handling both `k = 0` and `1 ≤ k`. -/
theorem isAverageRadiusListDecodable_of_strongSubspaceDesignable {F V ι α : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup α] [Module F α] [Fintype ι] [Nonempty ι] [DecidableEq α]
    (enc : V →ₗ[F] (ι → α)) (henc : Function.Injective enc)
    {s k L : ℕ} (hk : Module.finrank F V = k) (hL1 : 1 ≤ L) (hLs : L ≤ s)
    (hdesign : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L →
      IsStrongSubspaceDesignableCode enc ℓ (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ))) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsAverageRadiusListDecodable (LinearMap.range enc : Set (ι → α))
      ((L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) L := by
  classical
  dsimp only
  set n : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hs_pos : 0 < s := by omega
  set R : ℝ := (k : ℝ) / ((s * n : ℕ) : ℝ)
  set ρ : ℝ := (L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hk
    rw [isAverageRadiusListDecodable_iff]
    intro y T hTC hTcard
    exfalso
    have hT2 : 2 ≤ T.card := by omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hT2
    obtain ⟨v₁, rfl⟩ := hTC hx₁
    obtain ⟨v₂, rfl⟩ := hTC hx₂
    exact hne (congrArg enc (Subsingleton.elim v₁ v₂))
  rw [isAverageRadiusListDecodable_iff_sum_agreement_lt]
  intro y T hTC hTcard
  by_contra hnotlt
  push Not at hnotlt
  let e : V ≃ₗ[F] LinearMap.range enc := LinearEquiv.ofInjective enc henc
  let S : Finset V := T.attach.image fun x ↦ e.symm ⟨x.1, hTC x.2⟩
  have hSinj : Function.Injective (fun x : {x // x ∈ T} ↦ e.symm ⟨x.1, hTC x.2⟩) := by
    intro x₁ x₂ heq
    exact Subtype.ext (congrArg (fun z : LinearMap.range enc ↦ (z : ι → α)) (e.symm.injective heq))
  have hScard : S.card = L + 1 := by
    rw [Finset.card_image_of_injective _ hSinj, Finset.card_attach, hTcard]
  have hsum_eq :
      ∑ v ∈ S, (Finset.univ.filter fun i ↦ enc v i = y i).card =
        ∑ x ∈ T, (agreementFinset x (fun i ↦ {y i})).card := by
    dsimp only [S]
    rw [Finset.sum_image (fun x₁ _ x₂ _ heq ↦ hSinj heq), ← Finset.sum_attach T]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have he_apply : enc (e.symm ⟨x.1, hTC x.2⟩) = x.1 := by
      change (e (e.symm ⟨x.1, hTC x.2⟩) : ι → α) = x.1
      rw [LinearEquiv.apply_symm_apply]
    rw [he_apply]
    congr 1
    ext i
    simp [agreementFinset_def]
  have hagree := sum_card_agreement_le_hypergraphWeight_add enc y S
  rw [hsum_eq] at hagree
  have hagreeR :
      (∑ x ∈ T, ((agreementFinset x (fun i ↦ {y i})).card : ℝ)) ≤
        (hypergraphWeight (agreementEdge enc y S) : ℝ) + (n : ℝ) := by
    exact_mod_cast hagree
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hL1_ne : (L : ℝ) + 1 ≠ 0 := by positivity
  have hsL_ne : ((s - L + 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : s - L + 1 ≠ 0)
  have hsR : (s : ℝ) * R = (k : ℝ) / (n : ℝ) := by
    dsimp only [R]
    rw [Nat.cast_mul]
    field_simp [hs_ne, hn_ne]
  have hcalc :
      (L + 1 : ℝ) * (1 - ρ) * (n : ℝ) =
        (n : ℝ) + (L : ℝ) * (k : ℝ) / ((s - L + 1 : ℕ) : ℝ) := by
    dsimp only [ρ]
    rw [hsR]
    field_simp [hL1_ne, hsL_ne, hn_ne]
    ring
  have hheavy_L :
      (L : ℝ) * (k : ℝ) / ((s - L + 1 : ℕ) : ℝ) ≤
        (hypergraphWeight (agreementEdge enc y S) : ℝ) := by
    linarith
  have hS_sub : S.card - 1 = L := by omega
  have hS_den : s + 2 - S.card = s - L + 1 := by omega
  have hheavy :
      ((S.card - 1 : ℕ) : ℝ) * (k : ℝ) / ((s + 2 - S.card : ℕ) : ℝ) ≤
        (hypergraphWeight (agreementEdge enc y S) : ℝ) := by
    rwa [hS_sub, hS_den]
  exact lem_non_distinctdesign enc hk (by omega) (by omega)
    (fun ℓ hℓ1 hℓm ↦ hdesign ℓ hℓ1 (by omega)) hheavy

/-- General list-decoding theorem for strong subspace designable codes (`thm:generalize`):
any injective `F`-linear encoder `enc : V →ₗ[F] (ι → α)` from a `k`-dimensional space that is an
`(ℓ, ℓ * (k - 1) / (s - ℓ + 1))`-strong subspace designable code for all `ℓ ≤ s` is
`((L / (L + 1)) * (1 - s * R / (s - L + 1)), L)`-(average-radius) list-decodable for `1 ≤ L ≤ s`.
-/
theorem thm_generalize {F V ι α : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup α] [Module F α] [Fintype ι] [Nonempty ι] [DecidableEq α]
    (enc : V →ₗ[F] (ι → α)) (henc : Function.Injective enc)
    {s k L : ℕ} (hk : Module.finrank F V = k) (hL1 : 1 ≤ L) (hLs : L ≤ s)
    (hdesign : ∀ ℓ : ℕ, ℓ ≤ s →
      IsStrongSubspaceDesignableCode enc ℓ (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ))) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    let ρ : ℝ := (L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))
    IsAverageRadiusListDecodable (LinearMap.range enc : Set (ι → α)) ρ L ∧
      IsListDecodable (LinearMap.range enc : Set (ι → α)) ρ L := by
  have havg := isAverageRadiusListDecodable_of_strongSubspaceDesignable
    enc henc hk hL1 hLs fun ℓ _ hℓL ↦ hdesign ℓ (hℓL.trans hLs)
  exact ⟨havg, havg.isListDecodable⟩

/-- Variant of `thm_generalize` with `1 ≤ k` deriving `Module.Finite F V` automatically. -/
theorem thm_generalize_of_pos {F V ι α : Type*}
    [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup α] [Module F α] [Fintype ι] [Nonempty ι] [DecidableEq α]
    (enc : V →ₗ[F] (ι → α)) (henc : Function.Injective enc)
    {s k L : ℕ} (hk : Module.finrank F V = k) (hk1 : 1 ≤ k) (hL1 : 1 ≤ L) (hLs : L ≤ s)
    (hdesign : ∀ ℓ : ℕ, ℓ ≤ s →
      IsStrongSubspaceDesignableCode enc ℓ (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ))) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    let ρ : ℝ := (L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))
    IsAverageRadiusListDecodable (LinearMap.range enc : Set (ι → α)) ρ L ∧
      IsListDecodable (LinearMap.range enc : Set (ι → α)) ρ L := by
  have : Module.Finite F V := Module.finite_of_finrank_pos (by omega)
  exact thm_generalize enc henc hk hL1 hLs hdesign

/-! ### Modular specializations to FRS (`thm:main`) and multiplicity (`thm:main_mul`) codes -/

/-- Modular proof of `thm:main` for folded Reed–Solomon codes via `thm_generalize` and
`frs_isStrongSubspaceDesignableCode`. -/
theorem thm_main_frs_from_generalize {ι F : Type*} [Field F] [Fintype F] [Fintype ι]
    [Nonempty ι] [DecidableEq F] {s k L : ℕ} {γ : Fˣ} (hγ : Subgroup.zpowers γ = ⊤)
    (hkF : k < Fintype.card F) {α : ι → F} (hα : IsAppropriateEvalPoints s (γ : F) α)
    (hL1 : 1 ≤ L) (hLs : L ≤ s) (hk : k ≤ s * Fintype.card ι) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    let ρ : ℝ := (L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))
    IsAverageRadiusListDecodable
        (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F)) ρ L ∧
      IsListDecodable
        (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F)) ρ L := by
  have : Module.Finite F (Polynomial.degreeLT F k) :=
    Module.Finite.of_injective (Polynomial.degreeLTEquiv F k).toLinearMap
      (Polynomial.degreeLTEquiv F k).injective
  have hfin : Module.finrank F (Polynomial.degreeLT F k) = k := by
    rw [(Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]
  have henc := injective_frsEvalLinearMap hα hk
  have hres := thm_generalize (frsEvalLinearMap s (γ : F) α k) henc hfin hL1 hLs
    fun ℓ hℓs ↦ frs_isStrongSubspaceDesignableCode hγ hkF hα hℓs
  simpa [foldedReedSolomonCode_def] using hres

/-- Modular proof of `thm:main_mul` for univariate multiplicity codes over `ZMod p` (repaired
`k ≤ s * n, k ≤ p` form) via `thm_generalize` and `mult_isStrongSubspaceDesignableCode_zmod`. -/
theorem thm_main_mul_from_generalize {ι : Type*} [Fintype ι] [Nonempty ι]
    {p s k L : ℕ} [Fact p.Prime] {α : ι → ZMod p} (hα : Function.Injective α)
    (hL1 : 1 ≤ L) (hLs : L ≤ s) (hk : k ≤ s * Fintype.card ι) (hkp : k ≤ p) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    let ρ : ℝ := (L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))
    IsAverageRadiusListDecodable
        (multiplicityCode s α k : Set (ι → Fin s → ZMod p)) ρ L ∧
      IsListDecodable
        (multiplicityCode s α k : Set (ι → Fin s → ZMod p)) ρ L := by
  have : Module.Finite (ZMod p) (Polynomial.degreeLT (ZMod p) k) :=
    Module.Finite.of_injective (Polynomial.degreeLTEquiv (ZMod p) k).toLinearMap
      (Polynomial.degreeLTEquiv (ZMod p) k).injective
  have hfin : Module.finrank (ZMod p) (Polynomial.degreeLT (ZMod p) k) = k := by
    rw [(Polynomial.degreeLTEquiv (ZMod p) k).finrank_eq, Module.finrank_fin_fun]
  have henc := injective_multEvalLinearMap hα hk
  have hres := thm_generalize (multEvalLinearMap s α k) henc hfin hL1 hLs
    fun ℓ hℓs ↦ mult_isStrongSubspaceDesignableCode_zmod hα hkp hℓs
  simpa [multiplicityCode_def] using hres

/-! ### Concrete `ZMod 7` witness verifying joint satisfiability of `thm_generalize` -/

local instance instFactPrimeSevenSD : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-vacuity witness instantiating `thm_generalize` via `thm_main_frs_from_generalize`: over
`ZMod 7` with generator `3`, folding `s = 2`, evaluation points `![1, 2, 4]`, dimension `k = 3`,
and list size `L = 1` (so `R = 1 / 2` and `ρ = 1 / 4 > 0`), the folded Reed–Solomon code
`foldedReedSolomonCode 2 3 ![1, 2, 4] 3` is `(1 / 4, 1)`-(average-radius) list-decodable. -/
theorem zmod_seven_frs_listDecodable_from_generalize :
    let γ : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 rfl
    Subgroup.zpowers γ = ⊤ ∧
      IsAppropriateEvalPoints 2 (γ : ZMod 7) (![1, 2, 4] : Fin 3 → ZMod 7) ∧
      IsAverageRadiusListDecodable
        (foldedReedSolomonCode 2 (3 : ZMod 7) ![1, 2, 4] 3 : Set (Fin 3 → Fin 2 → ZMod 7))
        (1 / 4) 1 ∧
      IsListDecodable
        (foldedReedSolomonCode 2 (3 : ZMod 7) ![1, 2, 4] 3 : Set (Fin 3 → Fin 2 → ZMod 7))
        (1 / 4) 1 := by
  dsimp only
  let γ : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 rfl
  have hγ : Subgroup.zpowers γ = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro u
    have hu : u ∈ ({1, γ, γ ^ 2, γ ^ 3, γ ^ 4, γ ^ 5} : Finset (ZMod 7)ˣ) := by
      have h6 : (Finset.univ : Finset (ZMod 7)ˣ).card = 6 := by decide
      have hc : ({1, γ, γ ^ 2, γ ^ 3, γ ^ 4, γ ^ 5} : Finset (ZMod 7)ˣ).card = 6 := by decide
      exact Finset.eq_univ_of_card _ (hc.trans h6.symm) ▸ Finset.mem_univ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers γ
    · exact pow_mem (Subgroup.mem_zpowers γ) 2
    · exact pow_mem (Subgroup.mem_zpowers γ) 3
    · exact pow_mem (Subgroup.mem_zpowers γ) 4
    · exact pow_mem (Subgroup.mem_zpowers γ) 5
  have hα : IsAppropriateEvalPoints 2 (γ : ZMod 7) (![1, 2, 4] : Fin 3 → ZMod 7) := by
    simpa [γ] using isAppropriateEvalPoints_zmod_seven
  have hmain := thm_main_frs_from_generalize hγ (by decide : 3 < Fintype.card (ZMod 7)) hα
    (L := 1) (by omega) (by omega) (by decide)
  dsimp only at hmain
  have havg :
      IsAverageRadiusListDecodable
        (foldedReedSolomonCode 2 (3 : ZMod 7) ![1, 2, 4] 3 : Set (Fin 3 → Fin 2 → ZMod 7))
        (1 / 4) 1 := by
    have h1 := hmain.1
    have hγval : (γ : ZMod 7) = 3 := rfl
    have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    have hρ :
        (1 : ℝ) / ((1 : ℝ) + 1) *
            (1 - (2 : ℝ) * ((3 : ℝ) / ((2 * 3 : ℕ) : ℝ)) / ((2 - 1 + 1 : ℕ) : ℝ)) = 1 / 4 := by
      norm_num
    rw [hγval, hcard] at h1
    simp only [Nat.cast_ofNat, Nat.cast_one] at h1
    rw [hρ] at h1
    exact h1
  exact ⟨hγ, hα, havg, havg.isListDecodable⟩

end Generalize

end

end Papers.arxiv_2408_15925
