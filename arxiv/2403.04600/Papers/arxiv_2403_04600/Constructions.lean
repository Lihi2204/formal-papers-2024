module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Farzad Padashnick, Pedro
   M. Crespo, Markus Grassl, Javad Sharafi, "Equivalence of constacyclic codes with shift
   constants of different orders", arXiv:2403.04600 (v1), https://arxiv.org/abs/2403.04600, DOI:
   https://doi.org/10.1007/s10623-024-01512-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
public import TauCeti.InformationTheory.Coding.Puncture.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Quotient.Basic

import Papers.arxiv_2403_04600.Defs
import PaperLib.InformationTheory.Coding.PlotkinGriesmer
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# General Code Constructions and Parameter Propagation

Formalization of the general linear code constructions and propagation lemmas applied in Section 5
of Dastbasteh, Padashnick, Crespo, Grassl, and Sharafi (`arXiv:2403.04600v1`):

1. **Construction X** (`constructionXCode`, `exists_constructionX_code`): dimension and minimum
   distance lower bound `min d(C₂) (d(C₁) + d(C₃)) ≤ d(E)`.
2. **Construction XX** (`constructionXXCode`, `le_hammingMinDist_constructionXXCode`,
   `exists_constructionXX_code_repaired`): sharp repaired distance bound with `d(C₁) + d(D₂)` and
   `d(C₂) + d(D₁)`, together with two concrete counterexamples disproving the literal swapped
   bound (`d(C₁) + d(D₁)` and `d(C₂) + d(D₂)`).
3. **Standard propagation lemmas**: iterated shortening for any `i < finrank F C`, iterated
   puncturing, subcodes, and zero-pad lengthening.

## Source correspondence

* `arXiv:2403.04600`
  `Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`:
  Section 5 (lines 728–745, 793–795, 849–866).
-/

public section

namespace Papers.arxiv_2403_04600

open Finset Submodule TauCeti

/-! ### Shared coordinate-concatenation and quotient-equivalence helpers -/

section SharedHelpers

private lemma hammingNorm_append {A : Type*} [Zero A] [DecidableEq A] {m n : ℕ}
    (x : Fin m → A) (y : Fin n → A) :
    hammingNorm (Fin.append x y) = hammingNorm x + hammingNorm y := by
  have hc : Fin.append x y ∘ finSumFinEquiv = Sum.elim x y := Fin.append_comp_sumElim
  rw [← Equiv.hammingNorm_comp finSumFinEquiv (Fin.append x y), hc, hammingNorm_sumElim]

private def appendLinearMap {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {m n : ℕ} (f₁ : V →ₗ[F] (Fin m → F)) (f₂ : V →ₗ[F] (Fin n → F)) :
    V →ₗ[F] (Fin (m + n) → F) where
  toFun v := Fin.append (f₁ v) (f₂ v)
  map_add' _ _ := by
    ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;>
      simp [Fin.append_left, Fin.append_right]
  map_smul' _ _ := by
    ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;>
      simp [Fin.append_left, Fin.append_right]

private lemma appendLinearMap_injective {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {m n : ℕ} {f₁ : V →ₗ[F] (Fin m → F)} {f₂ : V →ₗ[F] (Fin n → F)}
    (h : Function.Injective f₁) : Function.Injective (appendLinearMap f₁ f₂) := fun _ _ hxy ↦
  h <| funext fun i ↦ by
    simpa [appendLinearMap, Fin.append_left] using congrFun hxy (Fin.castAdd n i)

private lemma range_ne_bot_of_inj {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {C : Submodule F V} (hC : C ≠ ⊥)
    {f : C →ₗ[F] W} (hinj : Function.Injective f) : LinearMap.range f ≠ ⊥ := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  intro hbot; have hm : f ⟨c, hc⟩ ∈ LinearMap.range f := ⟨⟨c, hc⟩, rfl⟩
  rw [hbot, Submodule.mem_bot] at hm
  exact hc0 (congrArg Subtype.val (hinj (hm.trans (map_zero f).symm)))

/-- Whenever `C₂ ≤ C₁` and `dim C₁ = dim C₂ + dim C₃`, there is an `F`-linear isomorphism
between `C₁ ⧸ C₂.comap C₁.subtype` and `C₃`. -/
theorem exists_linearEquiv_quotient_of_finrank_eq {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] [FiniteDimensional F W]
    {C₁ C₂ : Submodule F V} {C₃ : Submodule F W} (hsub : C₂ ≤ C₁)
    (hdim : Module.finrank F C₁ = Module.finrank F C₂ + Module.finrank F C₃) :
    Nonempty ((C₁ ⧸ C₂.comap C₁.subtype) ≃ₗ[F] C₃) := by
  have hfc : Module.finrank F (C₂.comap C₁.subtype) = Module.finrank F C₂ := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_of_le_right hsub]
  have hq := Submodule.finrank_quotient_add_finrank (C₂.comap C₁.subtype)
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by omega)⟩

end SharedHelpers

/-! ### 1. Construction X -/
section ConstructionX
variable {F : Type*} [Field F]

/-- Linear encoder sending `c ∈ C₁` to `Fin.append c (ψ [c]) : Fin (n + n₃) → F`. -/
def constructionXMap {n n₃ : ℕ} (C₁ C₂ : LinearCode F (Fin n))
    (C₃ : LinearCode F (Fin n₃)) (ψ : (C₁ ⧸ C₂.comap C₁.subtype) ≃ₗ[F] C₃) :
    C₁ →ₗ[F] (Fin (n + n₃) → F) where
  toFun c := Fin.append (c : Fin n → F) (ψ (Submodule.Quotient.mk c) : Fin n₃ → F)
  map_add' _ _ := by
    ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ ?_) k
    simp [Submodule.Quotient.mk_add, map_add, Fin.append_right]
  map_smul' _ _ := by
    ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ ?_) k
    simp [Submodule.Quotient.mk_smul, Fin.append_right]

/-- **Construction X**: given `C₂ ≤ C₁ : LinearCode F (Fin n)`, `C₃ : LinearCode F (Fin n₃)`,
and a linear isomorphism `ψ : (C₁ ⧸ C₂.comap C₁.subtype) ≃ₗ[F] C₃`, `constructionXCode`
consists of all concatenated vectors `(c, ψ [c])` for `c ∈ C₁`. -/
def constructionXCode {n n₃ : ℕ} (C₁ C₂ : LinearCode F (Fin n))
    (C₃ : LinearCode F (Fin n₃)) (ψ : (C₁ ⧸ C₂.comap C₁.subtype) ≃ₗ[F] C₃) :
    LinearCode F (Fin (n + n₃)) :=
  LinearMap.range (constructionXMap C₁ C₂ C₃ ψ)

/-- Definitional equation for `constructionXCode`. -/
theorem constructionXCode_def {n n₃ : ℕ} (C₁ C₂ : LinearCode F (Fin n))
    (C₃ : LinearCode F (Fin n₃)) (ψ : (C₁ ⧸ C₂.comap C₁.subtype) ≃ₗ[F] C₃) :
    constructionXCode C₁ C₂ C₃ ψ = LinearMap.range (constructionXMap C₁ C₂ C₃ ψ) := by rfl

/-- Membership characterization for `constructionXCode`. -/
@[simp, grind =]
theorem mem_constructionXCode {n n₃ : ℕ} {C₁ C₂ : LinearCode F (Fin n)}
    {C₃ : LinearCode F (Fin n₃)} {ψ : (C₁ ⧸ C₂.comap C₁.subtype) ≃ₗ[F] C₃}
    {v : Fin (n + n₃) → F} :
    v ∈ constructionXCode C₁ C₂ C₃ ψ ↔
      ∃ c : C₁,
        Fin.append (c : Fin n → F) (ψ (Submodule.Quotient.mk c) : Fin n₃ → F) = v := Iff.rfl

private lemma constructionXMap_injective {n n₃ : ℕ} {C₁ C₂ : LinearCode F (Fin n)}
    {C₃ : LinearCode F (Fin n₃)} (ψ : (C₁ ⧸ C₂.comap C₁.subtype) ≃ₗ[F] C₃) :
    Function.Injective (constructionXMap C₁ C₂ C₃ ψ) := fun _ _ hxy ↦ Subtype.ext <| funext
  fun i ↦ by simpa [constructionXMap, Fin.append_left] using congrFun hxy (Fin.castAdd n₃ i)

/-- The dimension of `constructionXCode C₁ C₂ C₃ ψ` equals `Module.finrank F C₁`. -/
theorem finrank_constructionXCode {n n₃ : ℕ} (C₁ C₂ : LinearCode F (Fin n))
    (C₃ : LinearCode F (Fin n₃)) (ψ : (C₁ ⧸ C₂.comap C₁.subtype) ≃ₗ[F] C₃) :
    Module.finrank F (constructionXCode C₁ C₂ C₃ ψ) = Module.finrank F C₁ :=
  LinearMap.finrank_range_of_inj (constructionXMap_injective ψ)

/-- Minimum distance lower bound for Construction X: when `C₁ ≠ ⊥`,
`min d(C₂) (d(C₁) + d(C₃)) ≤ d(constructionXCode C₁ C₂ C₃ ψ)`. -/
theorem le_hammingMinDist_constructionXCode [DecidableEq F] {n n₃ : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {C₃ : LinearCode F (Fin n₃)}
    (ψ : (C₁ ⧸ C₂.comap C₁.subtype) ≃ₗ[F] C₃) (hC₁ : C₁ ≠ ⊥) :
    min (C₂ : Set (Fin n → F)).hammingMinDist
        ((C₁ : Set (Fin n → F)).hammingMinDist + (C₃ : Set (Fin n₃ → F)).hammingMinDist) ≤
      (constructionXCode C₁ C₂ C₃ ψ : Set (Fin (n + n₃) → F)).hammingMinDist := by
  refine (Set.le_hammingMinDist_iff_hammingNorm fun h ↦ range_ne_bot_of_inj hC₁
    (constructionXMap_injective ψ) (Submodule.toAddSubgroup_injective h)).mpr fun v hv hv0 ↦ ?_
  obtain ⟨c, rfl⟩ := mem_constructionXCode.mp hv
  have hc0 : (c : Fin n → F) ≠ 0 := fun hc0 ↦ hv0 <| by
    have : c = 0 := Subtype.ext hc0; subst this; exact map_zero (constructionXMap C₁ C₂ C₃ ψ)
  rw [hammingNorm_append]
  by_cases hcC₂ : (c : Fin n → F) ∈ C₂
  · exact min_le_of_left_le
      ((Set.hammingMinDist_le_hammingNorm C₂.zero_mem hcC₂ hc0).trans (Nat.le_add_right _ _))
  · have hz0 : (ψ (Submodule.Quotient.mk c) : Fin n₃ → F) ≠ 0 := fun hz ↦ hcC₂ <|
      (Submodule.Quotient.mk_eq_zero (C₂.comap C₁.subtype)).mp <|
        ψ.injective (Subtype.ext (hz.trans (congrArg Subtype.val (map_zero ψ)).symm))
    exact min_le_of_right_le <| Nat.add_le_add
      (Set.hammingMinDist_le_hammingNorm C₁.zero_mem c.2 hc0)
      (Set.hammingMinDist_le_hammingNorm C₃.zero_mem (ψ (Submodule.Quotient.mk c)).2 hz0)

/-- Existence form of Construction X: given `C₂ ≤ C₁ : LinearCode F (Fin n)` with `C₁ ≠ ⊥` and
`C₃ : LinearCode F (Fin n₃)` satisfying `dim C₁ = dim C₂ + dim C₃`, there exists a linear code
`E : LinearCode F (Fin (n + n₃))` of dimension `dim C₁` and minimum distance at least
`min d(C₂) (d(C₁) + d(C₃))`. -/
theorem exists_constructionX_code [DecidableEq F] {n n₃ : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {C₃ : LinearCode F (Fin n₃)}
    (hsub : C₂ ≤ C₁) (hC₁ : C₁ ≠ ⊥)
    (hdim : Module.finrank F C₁ = Module.finrank F C₂ + Module.finrank F C₃) :
    ∃ E : LinearCode F (Fin (n + n₃)),
      Module.finrank F E = Module.finrank F C₁ ∧
      min (C₂ : Set (Fin n → F)).hammingMinDist
          ((C₁ : Set (Fin n → F)).hammingMinDist + (C₃ : Set (Fin n₃ → F)).hammingMinDist) ≤
        (E : Set (Fin (n + n₃) → F)).hammingMinDist :=
  let ⟨ψ⟩ := exists_linearEquiv_quotient_of_finrank_eq hsub hdim
  ⟨constructionXCode C₁ C₂ C₃ ψ, finrank_constructionXCode _ _ _ ψ,
    le_hammingMinDist_constructionXCode ψ hC₁⟩

end ConstructionX

/-! ### 2. Construction XX: Sharp Repaired Theorem and Counterexamples -/
section ConstructionXX
variable {F : Type*} [Field F]

/-- Linear encoder for Construction XX sending `c ∈ C` to `(c, (ψ₁ [c], ψ₂ [c]))`. -/
def constructionXXMap {n n₁ n₂ : ℕ} (C C₁ C₂ : LinearCode F (Fin n))
    (D₁ : LinearCode F (Fin n₁)) (D₂ : LinearCode F (Fin n₂))
    (ψ₁ : (C ⧸ C₁.comap C.subtype) ≃ₗ[F] D₁)
    (ψ₂ : (C ⧸ C₂.comap C.subtype) ≃ₗ[F] D₂) :
    C →ₗ[F] (Fin (n + (n₁ + n₂)) → F) where
  toFun c := Fin.append (c : Fin n → F)
    (Fin.append (ψ₁ (Submodule.Quotient.mk c) : Fin n₁ → F)
      (ψ₂ (Submodule.Quotient.mk c) : Fin n₂ → F))
  map_add' _ _ := by
    ext k; refine Fin.addCases (fun _ ↦ by simp) (Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_)) k <;>
      simp [Submodule.Quotient.mk_add, map_add, Fin.append_left, Fin.append_right]
  map_smul' _ _ := by
    ext k; refine Fin.addCases (fun _ ↦ by simp) (Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_)) k <;>
      simp [Submodule.Quotient.mk_smul, Fin.append_left, Fin.append_right]

/-- **Construction XX**: given `C₁ C₂ ≤ C : LinearCode F (Fin n)`, auxiliary codes `D₁, D₂`,
and linear isomorphisms `ψ₁ : (C ⧸ C₁.comap C.subtype) ≃ₗ[F] D₁` and
`ψ₂ : (C ⧸ C₂.comap C.subtype) ≃ₗ[F] D₂`, maps `c ∈ C` to `(c, ψ₁ [c], ψ₂ [c])`. -/
def constructionXXCode {n n₁ n₂ : ℕ} (C C₁ C₂ : LinearCode F (Fin n))
    (D₁ : LinearCode F (Fin n₁)) (D₂ : LinearCode F (Fin n₂))
    (ψ₁ : (C ⧸ C₁.comap C.subtype) ≃ₗ[F] D₁)
    (ψ₂ : (C ⧸ C₂.comap C.subtype) ≃ₗ[F] D₂) :
    LinearCode F (Fin (n + (n₁ + n₂))) :=
  LinearMap.range (constructionXXMap C C₁ C₂ D₁ D₂ ψ₁ ψ₂)

/-- Definitional equation for `constructionXXCode`. -/
theorem constructionXXCode_def {n n₁ n₂ : ℕ} (C C₁ C₂ : LinearCode F (Fin n))
    (D₁ : LinearCode F (Fin n₁)) (D₂ : LinearCode F (Fin n₂))
    (ψ₁ : (C ⧸ C₁.comap C.subtype) ≃ₗ[F] D₁)
    (ψ₂ : (C ⧸ C₂.comap C.subtype) ≃ₗ[F] D₂) :
    constructionXXCode C C₁ C₂ D₁ D₂ ψ₁ ψ₂ =
      LinearMap.range (constructionXXMap C C₁ C₂ D₁ D₂ ψ₁ ψ₂) := by rfl

/-- Membership characterization for `constructionXXCode`. -/
@[simp, grind =]
theorem mem_constructionXXCode {n n₁ n₂ : ℕ} {C C₁ C₂ : LinearCode F (Fin n)}
    {D₁ : LinearCode F (Fin n₁)} {D₂ : LinearCode F (Fin n₂)}
    {ψ₁ : (C ⧸ C₁.comap C.subtype) ≃ₗ[F] D₁}
    {ψ₂ : (C ⧸ C₂.comap C.subtype) ≃ₗ[F] D₂} {v : Fin (n + (n₁ + n₂)) → F} :
    v ∈ constructionXXCode C C₁ C₂ D₁ D₂ ψ₁ ψ₂ ↔
      ∃ c : C,
        Fin.append (c : Fin n → F)
          (Fin.append (ψ₁ (Submodule.Quotient.mk c) : Fin n₁ → F)
            (ψ₂ (Submodule.Quotient.mk c) : Fin n₂ → F)) = v := Iff.rfl

private lemma constructionXXMap_injective {n n₁ n₂ : ℕ} {C C₁ C₂ : LinearCode F (Fin n)}
    {D₁ : LinearCode F (Fin n₁)} {D₂ : LinearCode F (Fin n₂)}
    (ψ₁ : (C ⧸ C₁.comap C.subtype) ≃ₗ[F] D₁)
    (ψ₂ : (C ⧸ C₂.comap C.subtype) ≃ₗ[F] D₂) :
    Function.Injective (constructionXXMap C C₁ C₂ D₁ D₂ ψ₁ ψ₂) := fun _ _ hxy ↦
  Subtype.ext <| funext fun i ↦ by
    simpa [constructionXXMap, Fin.append_left] using congrFun hxy (Fin.castAdd (n₁ + n₂) i)

/-- The dimension of `constructionXXCode C C₁ C₂ D₁ D₂ ψ₁ ψ₂` equals `Module.finrank F C`. -/
theorem finrank_constructionXXCode {n n₁ n₂ : ℕ} (C C₁ C₂ : LinearCode F (Fin n))
    (D₁ : LinearCode F (Fin n₁)) (D₂ : LinearCode F (Fin n₂))
    (ψ₁ : (C ⧸ C₁.comap C.subtype) ≃ₗ[F] D₁)
    (ψ₂ : (C ⧸ C₂.comap C.subtype) ≃ₗ[F] D₂) :
    Module.finrank F (constructionXXCode C C₁ C₂ D₁ D₂ ψ₁ ψ₂) = Module.finrank F C :=
  LinearMap.finrank_range_of_inj (constructionXXMap_injective ψ₁ ψ₂)

/-- Sharp repaired minimum-distance lower bound for Construction XX (`C ≠ ⊥`):
`min d(C₁ ⊓ C₂) (min (d(C₁) + d(D₂)) (min (d(C₂) + d(D₁)) (d(C) + d(D₁) + d(D₂)))) ≤ d(E)`. -/
theorem le_hammingMinDist_constructionXXCode [DecidableEq F] {n n₁ n₂ : ℕ}
    {C C₁ C₂ : LinearCode F (Fin n)} {D₁ : LinearCode F (Fin n₁)} {D₂ : LinearCode F (Fin n₂)}
    (ψ₁ : (C ⧸ C₁.comap C.subtype) ≃ₗ[F] D₁)
    (ψ₂ : (C ⧸ C₂.comap C.subtype) ≃ₗ[F] D₂) (hC : C ≠ ⊥) :
    min ((C₁ ⊓ C₂ : LinearCode F (Fin n)) : Set (Fin n → F)).hammingMinDist
        (min ((C₁ : Set (Fin n → F)).hammingMinDist + (D₂ : Set (Fin n₂ → F)).hammingMinDist)
          (min ((C₂ : Set (Fin n → F)).hammingMinDist + (D₁ : Set (Fin n₁ → F)).hammingMinDist)
            ((C : Set (Fin n → F)).hammingMinDist +
              (D₁ : Set (Fin n₁ → F)).hammingMinDist +
              (D₂ : Set (Fin n₂ → F)).hammingMinDist))) ≤
      (constructionXXCode C C₁ C₂ D₁ D₂ ψ₁ ψ₂ :
        Set (Fin (n + (n₁ + n₂)) → F)).hammingMinDist := by
  refine (Set.le_hammingMinDist_iff_hammingNorm fun h ↦ range_ne_bot_of_inj hC
    (constructionXXMap_injective ψ₁ ψ₂) (Submodule.toAddSubgroup_injective h)).mpr
      fun v hv hv0 ↦ ?_
  obtain ⟨c, rfl⟩ := mem_constructionXXCode.mp hv
  have hc0 : (c : Fin n → F) ≠ 0 := fun hc0 ↦ hv0 <| by
    have : c = 0 := Subtype.ext hc0; subst this
    exact map_zero (constructionXXMap C C₁ C₂ D₁ D₂ ψ₁ ψ₂)
  rw [hammingNorm_append, hammingNorm_append]
  have hq : ∀ {C' : LinearCode F (Fin n)} {n' : ℕ} {D' : LinearCode F (Fin n')}
      (ψ : (C ⧸ C'.comap C.subtype) ≃ₗ[F] D'), (c : Fin n → F) ∉ C' →
      (D' : Set (Fin n' → F)).hammingMinDist ≤
        hammingNorm (ψ (Submodule.Quotient.mk c) : Fin n' → F) := fun {C' _ _} ψ hnot ↦
    Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) (ψ _).2 fun hz ↦ hnot <|
      (Submodule.Quotient.mk_eq_zero (C'.comap C.subtype)).mp <|
        ψ.injective (Subtype.ext (hz.trans (congrArg Subtype.val (map_zero ψ)).symm))
  by_cases hc₁ : (c : Fin n → F) ∈ C₁ <;> by_cases hc₂ : (c : Fin n → F) ∈ C₂
  · exact min_le_of_left_le <| (Set.hammingMinDist_le_hammingNorm (C₁ ⊓ C₂).zero_mem
      ⟨hc₁, hc₂⟩ hc0).trans (Nat.le_add_right _ _)
  · have h₁ := Set.hammingMinDist_le_hammingNorm C₁.zero_mem hc₁ hc0
    have h₂ := hq ψ₂ hc₂; exact min_le_of_right_le (min_le_of_left_le (by omega))
  · have h₁ := Set.hammingMinDist_le_hammingNorm C₂.zero_mem hc₂ hc0
    have h₂ := hq ψ₁ hc₁
    exact min_le_of_right_le (min_le_of_right_le (min_le_of_left_le (by omega)))
  · have h₀ := Set.hammingMinDist_le_hammingNorm C.zero_mem c.2 hc0
    have h₁ := hq ψ₁ hc₁; have h₂ := hq ψ₂ hc₂
    exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (by omega)))

/-- Existence form of the sharp repaired Construction XX bound. -/
theorem exists_constructionXX_code_repaired [DecidableEq F] {n n₁ n₂ : ℕ}
    {C C₁ C₂ : LinearCode F (Fin n)} {D₁ : LinearCode F (Fin n₁)} {D₂ : LinearCode F (Fin n₂)}
    (h₁ : C₁ ≤ C) (h₂ : C₂ ≤ C) (hC : C ≠ ⊥)
    (hdim₁ : Module.finrank F C = Module.finrank F C₁ + Module.finrank F D₁)
    (hdim₂ : Module.finrank F C = Module.finrank F C₂ + Module.finrank F D₂) :
    ∃ E : LinearCode F (Fin (n + (n₁ + n₂))),
      Module.finrank F E = Module.finrank F C ∧
      min ((C₁ ⊓ C₂ : LinearCode F (Fin n)) : Set (Fin n → F)).hammingMinDist
          (min ((C₁ : Set (Fin n → F)).hammingMinDist + (D₂ : Set (Fin n₂ → F)).hammingMinDist)
            (min ((C₂ : Set (Fin n → F)).hammingMinDist + (D₁ : Set (Fin n₁ → F)).hammingMinDist)
              ((C : Set (Fin n → F)).hammingMinDist +
                (D₁ : Set (Fin n₁ → F)).hammingMinDist +
                (D₂ : Set (Fin n₂ → F)).hammingMinDist))) ≤
        (E : Set (Fin (n + (n₁ + n₂)) → F)).hammingMinDist :=
  let ⟨ψ₁⟩ := exists_linearEquiv_quotient_of_finrank_eq h₁ hdim₁
  let ⟨ψ₂⟩ := exists_linearEquiv_quotient_of_finrank_eq h₂ hdim₂
  ⟨constructionXXCode C C₁ C₂ D₁ D₂ ψ₁ ψ₂,
    finrank_constructionXXCode C C₁ C₂ D₁ D₂ ψ₁ ψ₂,
    le_hammingMinDist_constructionXXCode ψ₁ ψ₂ hC⟩

end ConstructionXX

/-! ### 2b. Counterexamples Refuting the Literal Construction XX Formula -/
section ConstructionXXCounterexamples

private def zmod2GenMap {k n : ℕ} (rows : Fin k → Fin n → ZMod 2) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun c j := ∑ i : Fin k, c i * rows i j
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_assoc, Finset.mul_sum]

private lemma range_zmod2GenMap_le {k₁ k₂ n : ℕ} {r₁ : Fin k₁ → Fin n → ZMod 2}
    {r₂ : Fin k₂ → Fin n → ZMod 2} (h : ∀ c, ∃ c', zmod2GenMap r₂ c' = zmod2GenMap r₁ c) :
    LinearMap.range (zmod2GenMap r₁) ≤ LinearMap.range (zmod2GenMap r₂) :=
  fun _ ⟨c, hc⟩ ↦ hc ▸ h c

private lemma range_zmod2GenMap_ne_bot {k n : ℕ} (r : Fin k → Fin n → ZMod 2)
    (c : Fin k → ZMod 2) (hc : zmod2GenMap r c ≠ 0) :
    LinearMap.range (zmod2GenMap r) ≠ ⊥ := fun h ↦ hc <| by
  have hm : zmod2GenMap r c ∈ LinearMap.range (zmod2GenMap r) := ⟨c, rfl⟩
  rwa [h, Submodule.mem_bot] at hm

private lemma zmod2GenMap_range_params {k n d : ℕ} (rows : Fin k → Fin n → ZMod 2)
    (hinj : Function.Injective (zmod2GenMap rows))
    (hc0 : ∃ c : Fin k → ZMod 2, zmod2GenMap rows c ≠ 0 ∧ hammingNorm (zmod2GenMap rows c) = d)
    (hlo : ∀ c : Fin k → ZMod 2, zmod2GenMap rows c ≠ 0 → d ≤ hammingNorm (zmod2GenMap rows c)) :
    let C := LinearMap.range (zmod2GenMap rows)
    Module.finrank (ZMod 2) C = k ∧ (C : Set (Fin n → ZMod 2)).hammingMinDist = d := by
  obtain ⟨c₀, hc₀_ne, hc₀_wt⟩ := hc0
  exact ⟨(LinearMap.finrank_range_of_inj hinj).trans (Module.finrank_fin_fun (ZMod 2)),
    le_antisymm
      (hc₀_wt ▸ Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) ⟨c₀, rfl⟩ hc₀_ne)
      ((Set.le_hammingMinDist_iff_hammingNorm fun h ↦
        range_zmod2GenMap_ne_bot rows c₀ hc₀_ne (Submodule.toAddSubgroup_injective h)).mpr
        fun _ ⟨c, hc⟩ hx0 ↦ hc ▸ hlo c (hc.symm ▸ hx0))⟩

/-- Direct Construction XX counterexample refuting the literal formula from `arXiv:2403.04600v1`
lines 852–863 (`d₁ + δ₁, d₂ + δ₂`): over `ZMod 2`, `[7,3,2]_2` code `C` with subcodes
`[7,2,2]_2`, `[7,2,4]_2`, intersection `[7,1,6]_2`, and `[4,1,4]_2`, `[1,1,1]_2` yields literal
claimed bound `5` whereas `hammingMinDist E = 3 < 5`. -/
theorem constructionXX_literal_counterexample_direct :
    ∃ (C C₁ C₂ : LinearCode (ZMod 2) (Fin 7))
      (D₁ : LinearCode (ZMod 2) (Fin 4)) (D₂ : LinearCode (ZMod 2) (Fin 1))
      (ψ₁ : (C ⧸ C₁.comap C.subtype) ≃ₗ[ZMod 2] D₁)
      (ψ₂ : (C ⧸ C₂.comap C.subtype) ≃ₗ[ZMod 2] D₂),
      C₁ ≤ C ∧ C₂ ≤ C ∧ C ≠ ⊥ ∧ C₁ ⊓ C₂ ≠ ⊥ ∧
      Module.finrank (ZMod 2) C = 3 ∧
      Module.finrank (ZMod 2) C₁ = 2 ∧ Module.finrank (ZMod 2) C₂ = 2 ∧
      Module.finrank (ZMod 2) D₁ = 1 ∧ Module.finrank (ZMod 2) D₂ = 1 ∧
      (C : Set (Fin 7 → ZMod 2)).hammingMinDist = 2 ∧
      (C₁ : Set (Fin 7 → ZMod 2)).hammingMinDist = 2 ∧
      (C₂ : Set (Fin 7 → ZMod 2)).hammingMinDist = 4 ∧
      ((C₁ ⊓ C₂ : LinearCode (ZMod 2) (Fin 7)) : Set (Fin 7 → ZMod 2)).hammingMinDist = 6 ∧
      (D₁ : Set (Fin 4 → ZMod 2)).hammingMinDist = 4 ∧
      (D₂ : Set (Fin 1 → ZMod 2)).hammingMinDist = 1 ∧
      let E := constructionXXCode C C₁ C₂ D₁ D₂ ψ₁ ψ₂
      Module.finrank (ZMod 2) E = 3 ∧
      (E : Set (Fin (7 + (4 + 1)) → ZMod 2)).hammingMinDist = 3 ∧
      (E : Set (Fin (7 + (4 + 1)) → ZMod 2)).hammingMinDist <
        min ((C₁ ⊓ C₂ : LinearCode (ZMod 2) (Fin 7)) : Set (Fin 7 → ZMod 2)).hammingMinDist
          (min ((C₁ : Set (Fin 7 → ZMod 2)).hammingMinDist +
                  (D₁ : Set (Fin 4 → ZMod 2)).hammingMinDist)
            (min ((C₂ : Set (Fin 7 → ZMod 2)).hammingMinDist +
                    (D₂ : Set (Fin 1 → ZMod 2)).hammingMinDist)
              ((C : Set (Fin 7 → ZMod 2)).hammingMinDist +
                (D₁ : Set (Fin 4 → ZMod 2)).hammingMinDist +
                (D₂ : Set (Fin 1 → ZMod 2)).hammingMinDist))) := by
  let u₀ : Fin 7 → ZMod 2 := ![1, 1, 1, 1, 1, 1, 0]
  let u₁ : Fin 7 → ZMod 2 := ![1, 1, 0, 0, 0, 0, 0]
  let u₂ : Fin 7 → ZMod 2 := ![0, 0, 0, 1, 1, 1, 1]
  let rC := ![u₀, u₁, u₂]; let r₁ := ![u₀, u₁]; let r₂ := ![u₀, u₂]; let r₀ := ![u₀]
  let C := LinearMap.range (zmod2GenMap rC); let C₁ := LinearMap.range (zmod2GenMap r₁)
  let C₂ := LinearMap.range (zmod2GenMap r₂); let C₀ := LinearMap.range (zmod2GenMap r₀)
  let D₁ := LinearMap.range (zmod2GenMap (![![1, 1, 1, 1]] : Fin 1 → Fin 4 → ZMod 2))
  let D₂ := LinearMap.range (zmod2GenMap (![![1]] : Fin 1 → Fin 1 → ZMod 2))
  have hC1 : C₁ ≤ C := range_zmod2GenMap_le (by decide)
  have hC2 : C₂ ≤ C := range_zmod2GenMap_le (by decide)
  obtain ⟨hkC, hdC⟩ := zmod2GenMap_range_params (d := 2) rC (by decide) (by decide) (by decide)
  obtain ⟨hk1, hd1⟩ := zmod2GenMap_range_params (d := 2) r₁ (by decide) (by decide) (by decide)
  obtain ⟨hk2, hd2⟩ := zmod2GenMap_range_params (d := 4) r₂ (by decide) (by decide) (by decide)
  obtain ⟨hkd1, hdd1⟩ := zmod2GenMap_range_params (d := 4)
    (![![1, 1, 1, 1]] : Fin 1 → Fin 4 → ZMod 2) (by decide) (by decide) (by decide)
  obtain ⟨hkd2, hdd2⟩ := zmod2GenMap_range_params (d := 1)
    (![![1]] : Fin 1 → Fin 1 → ZMod 2) (by decide) (by decide) (by decide)
  obtain ⟨ψ₁⟩ := exists_linearEquiv_quotient_of_finrank_eq hC1 (by
    change Module.finrank (ZMod 2) (LinearMap.range (zmod2GenMap rC)) =
      Module.finrank (ZMod 2) (LinearMap.range (zmod2GenMap r₁)) +
      Module.finrank (ZMod 2) (LinearMap.range (zmod2GenMap (![![1, 1, 1, 1]] :
        Fin 1 → Fin 4 → ZMod 2)))
    rw [hkC, hk1, hkd1])
  obtain ⟨ψ₂⟩ := exists_linearEquiv_quotient_of_finrank_eq hC2 (by
    change Module.finrank (ZMod 2) (LinearMap.range (zmod2GenMap rC)) =
      Module.finrank (ZMod 2) (LinearMap.range (zmod2GenMap r₂)) +
      Module.finrank (ZMod 2) (LinearMap.range (zmod2GenMap (![![1]] : Fin 1 → Fin 1 → ZMod 2)))
    rw [hkC, hk2, hkd2])
  have hC_ne : C ≠ ⊥ := range_zmod2GenMap_ne_bot rC ![1, 0, 0] (by decide)
  have hinf : C₁ ⊓ C₂ = C₀ := le_antisymm
    (fun _ ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩⟩ ↦ (by decide : ∀ c₁ c₂ : Fin 2 → ZMod 2,
      zmod2GenMap r₂ c₂ = zmod2GenMap r₁ c₁ → ∃ c₀, zmod2GenMap r₀ c₀ = zmod2GenMap r₁ c₁)
      c₁ c₂ (h2.trans h1.symm) |>.elim fun c₀ hc₀ ↦ ⟨c₀, hc₀.trans h1⟩)
    (le_inf (range_zmod2GenMap_le (by decide)) (range_zmod2GenMap_le (by decide)))
  obtain ⟨_, hd0'⟩ := zmod2GenMap_range_params (d := 6) r₀ (by decide) (by decide) (by decide)
  have hd0 : ((C₁ ⊓ C₂ : LinearCode (ZMod 2) (Fin 7)) : Set (Fin 7 → ZMod 2)).hammingMinDist =
      6 := hinf ▸ hd0'
  let E := constructionXXCode C C₁ C₂ D₁ D₂ ψ₁ ψ₂
  have hdE_ge : 3 ≤ (E : Set (Fin (7 + (4 + 1)) → ZMod 2)).hammingMinDist := by
    have hrep := le_hammingMinDist_constructionXXCode ψ₁ ψ₂ hC_ne
    rw [hd0, hd1, hd2, hdC, hdd1, hdd2] at hrep; exact (by decide : 3 ≤ _).trans hrep
  have hdE_le : (E : Set (Fin (7 + (4 + 1)) → ZMod 2)).hammingMinDist ≤ 3 := by
    let c₁ : C := ⟨u₁, ⟨![0, 1, 0], by decide⟩⟩
    have hψ₁ : (ψ₁ (Submodule.Quotient.mk c₁) : Fin 4 → ZMod 2) = 0 := by
      rw [(Submodule.Quotient.mk_eq_zero _).mpr (⟨![0, 1], by decide⟩ : u₁ ∈ C₁), map_zero]; rfl
    refine (Set.hammingMinDist_le_hammingNorm E.zero_mem ⟨c₁, rfl⟩ fun h ↦
      (by decide : u₁ ≠ 0) <| congrArg Subtype.val <|
        constructionXXMap_injective ψ₁ ψ₂ (h.trans (map_zero _).symm)).trans ?_
    change hammingNorm (Fin.append u₁ (Fin.append (ψ₁ _ : Fin 4 → ZMod 2)
      (ψ₂ (Submodule.Quotient.mk c₁) : Fin 1 → ZMod 2))) ≤ 3
    rw [hammingNorm_append, hammingNorm_append, hψ₁, hammingNorm_zero, zero_add]
    have hψ₂ : hammingNorm (ψ₂ (Submodule.Quotient.mk c₁) : Fin 1 → ZMod 2) ≤ 1 :=
      hammingNorm_le_card_fintype
    have hnu₁ : hammingNorm u₁ = 2 := by decide
    omega
  have hdE_eq := le_antisymm hdE_le hdE_ge
  refine ⟨C, C₁, C₂, D₁, D₂, ψ₁, ψ₂, hC1, hC2, hC_ne,
    hinf ▸ range_zmod2GenMap_ne_bot r₀ ![1] (by decide), hkC, hk1, hk2, hkd1, hkd2, hdC, hd1, hd2,
    hd0, hdd1, hdd2, (finrank_constructionXXCode _ _ _ _ _ ψ₁ ψ₂).trans hkC, hdE_eq, ?_⟩
  rw [hdE_eq, hd0, hd1, hdd1, hd2, hdd2, hdC]; decide

/-- Plotkin impossibility counterexample refuting the literal Construction XX bound at
`n = 12, k = 3, k₁ = 1, k₂ = 2, n₁ = 5, n₂ = 2`: there exist `[12,3,6]_2`, `[12,2,6]_2`,
`[12,1,12]_2`, `[5,1,5]_2`, `[2,2,1]_2` giving literal bound `11`, yet **no** `[19, 3, ≥ 11]_2`
binary linear code exists (Plotkin bound forces `7 * d ≤ 76`, so `d ≤ 10`). -/
theorem not_exists_binary_linearCode_length_nineteen_dim_three_dist_eleven :
    (∃ (C C₁ C₂ : LinearCode (ZMod 2) (Fin 12))
      (D₁ : LinearCode (ZMod 2) (Fin 5)) (D₂ : LinearCode (ZMod 2) (Fin 2)),
      C₁ ≤ C ∧ C₂ ≤ C ∧ C ≠ ⊥ ∧ C₁ ⊓ C₂ ≠ ⊥ ∧
      Module.finrank (ZMod 2) C = 3 ∧
      Module.finrank (ZMod 2) C₁ = 2 ∧ Module.finrank (ZMod 2) C₂ = 1 ∧
      Module.finrank (ZMod 2) D₁ = 1 ∧ Module.finrank (ZMod 2) D₂ = 2 ∧
      (C : Set (Fin 12 → ZMod 2)).hammingMinDist = 6 ∧
      (C₁ : Set (Fin 12 → ZMod 2)).hammingMinDist = 6 ∧
      (C₂ : Set (Fin 12 → ZMod 2)).hammingMinDist = 12 ∧
      ((C₁ ⊓ C₂ : LinearCode (ZMod 2) (Fin 12)) : Set (Fin 12 → ZMod 2)).hammingMinDist = 12 ∧
      (D₁ : Set (Fin 5 → ZMod 2)).hammingMinDist = 5 ∧
      (D₂ : Set (Fin 2 → ZMod 2)).hammingMinDist = 1 ∧
      min ((C₁ ⊓ C₂ : LinearCode (ZMod 2) (Fin 12)) : Set (Fin 12 → ZMod 2)).hammingMinDist
        (min ((C₁ : Set (Fin 12 → ZMod 2)).hammingMinDist +
                (D₁ : Set (Fin 5 → ZMod 2)).hammingMinDist)
          (min ((C₂ : Set (Fin 12 → ZMod 2)).hammingMinDist +
                  (D₂ : Set (Fin 2 → ZMod 2)).hammingMinDist)
            ((C : Set (Fin 12 → ZMod 2)).hammingMinDist +
              (D₁ : Set (Fin 5 → ZMod 2)).hammingMinDist +
              (D₂ : Set (Fin 2 → ZMod 2)).hammingMinDist))) = 11) ∧
    ¬ ∃ E : LinearCode (ZMod 2) (Fin 19),
        Module.finrank (ZMod 2) E = 3 ∧
        11 ≤ (E : Set (Fin 19 → ZMod 2)).hammingMinDist := by
  constructor
  · let rC : Fin 3 → Fin 12 → ZMod 2 :=
      ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        ![1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0]]
    let r₁ := ![rC 0, rC 1]; let r₂ := ![rC 0]
    let C := LinearMap.range (zmod2GenMap rC); let C₁ := LinearMap.range (zmod2GenMap r₁)
    let C₂ := LinearMap.range (zmod2GenMap r₂)
    let D₁ := LinearMap.range (zmod2GenMap (![![1, 1, 1, 1, 1]] : Fin 1 → Fin 5 → ZMod 2))
    let D₂ := LinearMap.range (zmod2GenMap (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ZMod 2))
    have hC1 : C₁ ≤ C := range_zmod2GenMap_le (by decide)
    have hC2 : C₂ ≤ C₁ := range_zmod2GenMap_le (by decide)
    have hinf : C₁ ⊓ C₂ = C₂ := inf_of_le_right hC2
    obtain ⟨hkC, hdC⟩ := zmod2GenMap_range_params (d := 6) rC (by decide) (by decide) (by decide)
    obtain ⟨hk1, hd1⟩ := zmod2GenMap_range_params (d := 6) r₁ (by decide) (by decide) (by decide)
    obtain ⟨hk2, hd2⟩ := zmod2GenMap_range_params (d := 12) r₂ (by decide) (by decide) (by decide)
    obtain ⟨hkd1, hdd1⟩ := zmod2GenMap_range_params (d := 5)
      (![![1, 1, 1, 1, 1]] : Fin 1 → Fin 5 → ZMod 2) (by decide) (by decide) (by decide)
    obtain ⟨hkd2, hdd2⟩ := zmod2GenMap_range_params (d := 1)
      (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ZMod 2) (by decide) (by decide) (by decide)
    refine ⟨C, C₁, C₂, D₁, D₂, hC1, hC2.trans hC1,
      range_zmod2GenMap_ne_bot rC ![1, 0, 0] (by decide),
      hinf.symm ▸ range_zmod2GenMap_ne_bot r₂ ![1] (by decide),
      hkC, hk1, hk2, hkd1, hkd2, hdC, hd1, hd2, hinf.symm ▸ hd2, hdd1, hdd2, ?_⟩
    rw [hinf, hd2, hd1, hdd1, hdd2, hdC]; decide
  · rintro ⟨E, hdim, hd⟩
    have hcard : Nat.card (E : Set (Fin 19 → ZMod 2)) = 2 * 4 := by
      let _ : Fintype E := Fintype.ofFinite E
      have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
      rw [ZMod.card, hdim] at hpow
      change Nat.card E = 2 * 4; rw [Nat.card_eq_fintype_card, hpow]; decide
    have hplot := TauCeti.plotkin_binary_even (C := (E : Set (Fin 19 → ZMod 2)))
      (ZMod.card 2) hcard (by omega)
    rw [Fintype.card_fin] at hplot; omega

end ConstructionXXCounterexamples

/-! ### 3. Standard Code Propagation Lemmas (Shortening, Puncturing, Subcode, Lengthening) -/

section CodePropagation
variable {F ι : Type*} [Field F] [Fintype ι]

/-- **Subcode propagation**: passing to a nonzero subcode `D ≤ C` of dimension `k'` yields a
code of length `|ι|`, dimension `k'`, and minimum distance at least `d(C)`. -/
theorem exists_subcode_parameters [DecidableEq F] (C : LinearCode F ι) {k' : ℕ}
    (hk'0 : 0 < k') (hk' : k' ≤ Module.finrank F C) :
    ∃ D : LinearCode F ι, D ≤ C ∧ Module.finrank F D = k' ∧
      (C : Set (ι → F)).hammingMinDist ≤ (D : Set (ι → F)).hammingMinDist := by
  let b := Module.finBasis F C
  let D : LinearCode F ι :=
    (Submodule.span F (Set.range fun j : Fin k' ↦ b (Fin.castLE hk' j))).map C.subtype
  have hli : LinearIndependent F (fun j : Fin k' ↦ b (Fin.castLE hk' j)) :=
    b.linearIndependent.comp (Fin.castLE hk') (Fin.castLE_injective hk')
  have hDdim : Module.finrank F D = k' := by
    rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hD_le : D ≤ C := Submodule.map_subtype_le C _
  refine ⟨D, hD_le, hDdim, (Set.le_hammingMinDist_iff_hammingNorm fun h ↦ by
    have hDbot : D = ⊥ := Submodule.toAddSubgroup_injective h
    rw [hDbot, finrank_bot] at hDdim; omega).mpr fun v hv hv0 ↦
    Set.hammingMinDist_le_hammingNorm C.zero_mem (hD_le hv) hv0⟩

private def zeroPadLinearMap (n m : ℕ) : (Fin n → F) →ₗ[F] (Fin (n + m) → F) :=
  appendLinearMap LinearMap.id 0

private lemma hammingMinDist_map_zeroPad [DecidableEq F] {n m : ℕ} (C : LinearCode F (Fin n)) :
    (C.map (zeroPadLinearMap (F := F) n m) : Set (Fin (n + m) → F)).hammingMinDist =
      (C : Set (Fin n → F)).hammingMinDist := by
  have hf_img : (zeroPadLinearMap (F := F) n m : (Fin n → F) → (Fin (n + m) → F)) ''
      (C : Set (Fin n → F)) = (C.map (zeroPadLinearMap (F := F) n m) : Set _) := by ext w; simp
  rw [← hf_img]; refine Set.hammingMinDist_image _ fun x _ y _ _ ↦ ?_
  rw [hammingDist_eq_hammingNorm_sub, hammingDist_eq_hammingNorm_sub, ← map_sub]
  change hammingNorm (Fin.append (x - y) (0 : Fin m → F)) = hammingNorm (x - y)
  rw [hammingNorm_append, hammingNorm_zero, add_zero]

/-- **Single-step lengthening (zero-padding)**: appending a zero coordinate to every codeword of
`C : LinearCode F (Fin n)` embeds `C` as an `[n + 1, k, d]_F` code of the same dimension and
same minimum distance. -/
def zeroPadCode {n : ℕ} (C : LinearCode F (Fin n)) : LinearCode F (Fin (n + 1)) :=
  C.map (zeroPadLinearMap (F := F) n 1)

/-- `zeroPadCode C` has the same dimension as `C`. -/
theorem finrank_zeroPadCode {n : ℕ} (C : LinearCode F (Fin n)) :
    Module.finrank F (zeroPadCode C) = Module.finrank F C :=
  (C.equivMapOfInjective _ (appendLinearMap_injective Function.injective_id)).finrank_eq.symm

/-- `zeroPadCode C` has the same minimum Hamming distance as `C`. -/
theorem hammingMinDist_zeroPadCode [DecidableEq F] {n : ℕ} (C : LinearCode F (Fin n)) :
    (zeroPadCode C : Set (Fin (n + 1) → F)).hammingMinDist =
      (C : Set (Fin n → F)).hammingMinDist := hammingMinDist_map_zeroPad C

/-- **Iterated lengthening (zero-padding)**: appending `m` zero coordinates preserves dimension
and minimum distance. -/
theorem exists_lengthen_parameters [DecidableEq F] {n : ℕ} (C : LinearCode F (Fin n)) (m : ℕ) :
    ∃ E : LinearCode F (Fin (n + m)),
      Module.finrank F E = Module.finrank F C ∧
      (C : Set (Fin n → F)).hammingMinDist =
        (E : Set (Fin (n + m) → F)).hammingMinDist :=
  ⟨C.map (zeroPadLinearMap (F := F) n m),
    (C.equivMapOfInjective _ (appendLinearMap_injective Function.injective_id)).finrank_eq.symm,
    (hammingMinDist_map_zeroPad C).symm⟩

/-- **Iterated puncturing**: deleting `i` coordinates from an `[n, k, d]_F` code with `i < d`
gives an `[n - i, k, ≥ d - i]_F` code (for `i ≤ n`). -/
theorem exists_puncture_parameters [DecidableEq F] {n : ℕ} (C : LinearCode F (Fin n)) {i : ℕ}
    (hin : i ≤ n) (hid : i < (C : Set (Fin n → F)).hammingMinDist) :
    ∃ E : LinearCode F (Fin (n - i)),
      Module.finrank F E = Module.finrank F C ∧
      (C : Set (Fin n → F)).hammingMinDist - i ≤
        (E : Set (Fin (n - i) → F)).hammingMinDist := by
  classical
  let Sset : Set (Fin n) := {j : Fin n | (j : ℕ) < n - i}
  let e : Fin (n - i) ≃ Sset := ⟨fun a ↦ ⟨Fin.castLE (Nat.sub_le n i) a, a.2⟩,
    fun b ↦ ⟨b.1.1, b.2⟩, fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  have hcompl_card : Fintype.card ↥(Ssetᶜ) = i := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr e, Fintype.card_fin, Fintype.card_fin]; omega
  have hdimP : Module.finrank F (puncture C Sset) = Module.finrank F C :=
    finrank_puncture_eq C Sset fun x hx hx0 ↦ by_contra fun hxne ↦ by
      have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hx hxne
      have hnorm : hammingNorm x ≤ i := by
        rw [TauCeti.hammingNorm_eq_ncard_support]
        calc (Function.support x).ncard ≤ (Ssetᶜ).ncard :=
              Set.ncard_le_ncard fun j hj hjS ↦ hj (hx0 ⟨j, hjS⟩)
          _ = i := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcompl_card]
      omega
  have hdistP := hammingMinDist_le_hammingMinDist_puncture_add_card_compl C Sset
  rw [hcompl_card] at hdistP
  refine ⟨reindex (puncture C Sset) e, (finrank_reindex _ e).trans hdimP, ?_⟩
  rw [hammingMinDist_reindex _ e]; omega

private lemma exists_finset_finrank_shorten_compl {n : ℕ} (C : LinearCode F (Fin n)) :
    ∀ {i : ℕ}, i ≤ Module.finrank F C →
      ∃ J : Finset (Fin n), J.card = i ∧
        Module.finrank F (shorten C ((J : Set (Fin n))ᶜ)) = Module.finrank F C - i := by
  intro i; induction i with
  | zero =>
    intro _; refine ⟨∅, Finset.card_empty, ?_⟩
    rw [show ((∅ : Finset (Fin n)) : Set (Fin n))ᶜ = Set.univ by simp, finrank_shorten_eq,
      show (Submodule.pi (Set.univ : Set (Fin n))ᶜ fun _ ↦ (⊥ : Submodule F F)) = ⊤ by
        ext; simp, inf_top_eq, Nat.sub_zero]
  | succ m ih =>
    intro hm; obtain ⟨J, hJcard, hJdim⟩ := ih (Nat.le_of_succ_le hm)
    set S : LinearCode F (Fin n) := C ⊓ Submodule.pi (J : Set (Fin n)) fun _ ↦ (⊥ : Submodule F F)
    have hSdim : Module.finrank F S = Module.finrank F C - m := by
      have hsh := finrank_shorten_eq C ((J : Set (Fin n))ᶜ); rw [compl_compl] at hsh
      exact hsh.symm.trans hJdim
    have hS_ne : S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hSdim; omega
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    have hjJ : j ∉ J := fun hjJ ↦ hj (Submodule.mem_pi.mp hxS.2 j hjJ)
    refine ⟨insert j J, (Finset.card_insert_of_notMem hjJ).trans (congrArg (· + 1) hJcard), ?_⟩
    rw [finrank_shorten_eq, show ((insert j J : Finset (Fin n)) : Set (Fin n))ᶜᶜ =
        insert j (J : Set (Fin n)) by rw [compl_compl, Finset.coe_insert]]
    let evj : S →ₗ[F] F := ⟨⟨fun v ↦ (v : Fin n → F) j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hevj_range : LinearMap.range evj = ⊤ := eq_top_iff.mpr fun a _ ↦
      ⟨(a * (x j)⁻¹) • ⟨x, hxS⟩,
        by simpa [evj, mul_assoc] using congrArg (a * ·) (inv_mul_cancel₀ hj)⟩
    have hker_eq : (LinearMap.ker evj).map S.subtype =
        C ⊓ Submodule.pi (insert j (J : Set (Fin n))) fun _ ↦ (⊥ : Submodule F F) := by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
        Submodule.mem_inf, Submodule.mem_pi, Set.mem_insert_iff, Submodule.mem_bot]
      exact ⟨fun ⟨⟨z, hzC, hzJ⟩, hzj, hyz⟩ ↦ ⟨hyz ▸ hzC, fun k hk ↦ hk.elim
          (fun hkj ↦ hyz ▸ hkj ▸ hzj) (fun hk' ↦ hyz ▸ hzJ k hk')⟩,
        fun ⟨hyC, hyJ⟩ ↦ ⟨⟨y, hyC, fun k hk ↦ hyJ k (Or.inr hk)⟩, hyJ j (Or.inl rfl), rfl⟩⟩
    have hrn := evj.finrank_range_add_finrank_ker
    rw [hevj_range, finrank_top, Module.finrank_self] at hrn
    rw [← hker_eq, Submodule.finrank_map_subtype_eq]; omega

/-- **Iterated shortening**: for any `i < Module.finrank F C` (so the resulting code is nonzero),
there exists a shortened code of length `n - i`, dimension `Module.finrank F C - i`, and
minimum distance at least `(C : Set (Fin n → F)).hammingMinDist`. -/
theorem exists_shorten_parameters [DecidableEq F] {n : ℕ} (C : LinearCode F (Fin n)) {i : ℕ}
    (hik : i < Module.finrank F C) :
    ∃ E : LinearCode F (Fin (n - i)),
      Module.finrank F E = Module.finrank F C - i ∧
      (C : Set (Fin n → F)).hammingMinDist ≤ (E : Set (Fin (n - i) → F)).hammingMinDist := by
  classical
  obtain ⟨J, hJcard, hJdim⟩ := exists_finset_finrank_shorten_compl C hik.le
  have hcompl_card : (Finset.univ \ J).card = n - i := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hJcard]
  let eFin := Finset.equivFinOfCardEq hcompl_card
  let e : Fin (n - i) ≃ ↥((J : Set (Fin n))ᶜ) :=
    ⟨fun a ↦ ⟨(eFin.symm a).1, (Finset.mem_sdiff.mp (eFin.symm a).2).2⟩,
      fun b ↦ eFin ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, b.2⟩⟩,
      fun _ ↦ by simp, fun _ ↦ Subtype.ext (by simp)⟩
  let S : LinearCode F ↥((J : Set (Fin n))ᶜ) := shorten C ((J : Set (Fin n))ᶜ)
  have hS_ne : S ≠ ⊥ := fun hbot ↦ by
    change Module.finrank F S = Module.finrank F C - i at hJdim
    rw [hbot, finrank_bot] at hJdim; omega
  refine ⟨reindex S e, (finrank_reindex S e).trans hJdim, ?_⟩
  rw [hammingMinDist_reindex S e]; exact hammingMinDist_le_hammingMinDist_shorten C _ hS_ne

end CodePropagation

end Papers.arxiv_2403_04600
