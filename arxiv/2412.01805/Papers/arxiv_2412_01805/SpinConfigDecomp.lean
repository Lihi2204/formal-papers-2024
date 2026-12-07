module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SU2.TensorBranching
public import Papers.arxiv_2412_01805.FermionAlgebra
public import Papers.arxiv_2412_01805.SpinMultiplicities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spin-Configuration Decomposition of `FermionHilbertSpace` and Highest-Weight Uniqueness

Connects `FermionHilbertSpace N d` (`FermionAlgebra.lean`) to `OrbitalConfig N d` and
`SpinConfigState N twoS d` (`SpinMultiplicities.lean`) from Sections 2.1 and 3.1 of
`w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Spatial configuration subspaces (`configSubspace`)**: orthogonal decomposition by
   `slaterConfig`, diagonal action of `uGenOp N d i i`, and invariance under `spinSzOp`,
   `spinSpOp`, `spinSmOp`, and `spinCasimirOp`.
2. **Exact isometric `sl₂` intertwining (`configSubspaceEquivTensor`)**: unitary equivalence
   `configSubspace N d c ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin c.unpairedCount → Fin 2)` intertwining
   `(spinSzOp, spinSpOp, spinSmOp)` with `(spinHalfTensorSz, spinHalfTensorSp, spinHalfTensorSm)`.
3. **Configuration orthonormal basis (`spinConfigBasis`)**: exact dimension formulas
   `finrank_symmSector_inter_configSubspace` and `finrank_symmSector_eq_card_spinConfigState`,
   orthonormal basis `spinConfigBasis` adapted to `configSubspace`, and `uGenOp` eigenvalues.
4. **Highest-weight uniqueness (`highestWeightState_unique`)**: Cartan characterization of
   the unique highest-weight Slater determinant `highestWeightSlater`
   (`w-spin-v5quantum.tex:345–359`).

## Formalization Notes

None in this module; see `ConfigurationPoset.lean` for line 358 (`sumOrder`).
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2412_01805

open Finset

section ConfigurationSubspaces

private lemma basisFun_apply_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    EuclideanSpace.basisFun ι ℂ a b = if a = b then (1 : ℂ) else 0 := by
  rw [EuclideanSpace.basisFun_apply]; simp [EuclideanSpace.single, eq_comm]

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma eq_sum_basisFun {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ψ = ∑ s : ι, ψ s • EuclideanSpace.basisFun ι ℂ s := by
  classical
  ext t
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    basisFun_apply_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Spatial orbital occupation configuration induced by an `N`-particle Slater index set `s`. -/
def slaterConfig (N d : ℕ) (s : { s : Finset (SpinOrbital d) // s.card = N }) :
    OrbitalConfig N d :=
  OrbitalConfig.ofOcc (fun i ↦ orbitalCount i s.1)
    (fun i ↦ orbitalCount_le_two i s.1) ((sum_orbitalCount_eq_card s.1).trans s.2)

/-- Definitional unfolding of `slaterConfig`. -/
theorem slaterConfig_def (N d : ℕ) (s : { s : Finset (SpinOrbital d) // s.card = N }) :
    slaterConfig N d s = OrbitalConfig.ofOcc (fun i ↦ orbitalCount i s.1)
      (fun i ↦ orbitalCount_le_two i s.1) ((sum_orbitalCount_eq_card s.1).trans s.2) := by
  rw [slaterConfig]

/-- Spatial occupation numbers of `slaterConfig N d s`. -/
@[simp] theorem slaterConfig_occ (N d : ℕ) (s : { s : Finset (SpinOrbital d) // s.card = N })
    (i : Fin d) : (slaterConfig N d s).occ i = orbitalCount i s.1 :=
  OrbitalConfig.occ_ofOcc _ _ _ i

/-- Equality of `slaterConfig N d s` and `c` via spatial occupation numbers. -/
theorem slaterConfig_eq_iff (N d : ℕ) (s : { s : Finset (SpinOrbital d) // s.card = N })
    (c : OrbitalConfig N d) :
    slaterConfig N d s = c ↔ ∀ i : Fin d, orbitalCount i s.1 = c.occ i :=
  ⟨fun h i ↦ by rw [← h, slaterConfig_occ],
   fun h ↦ OrbitalConfig.occ_injective (funext fun i ↦ (slaterConfig_occ N d s i).trans (h i))⟩

/-- Subspace of `FermionHilbertSpace N d` spanned by Slater determinants with profile `c`. -/
noncomputable def configSubspace (N d : ℕ) (c : OrbitalConfig N d) :
    Submodule ℂ (FermionHilbertSpace N d) :=
  Submodule.span ℂ ((EuclideanSpace.basisFun
    { s : Finset (SpinOrbital d) // s.card = N } ℂ) '' { s | slaterConfig N d s = c })

/-- Definitional unfolding of `configSubspace`. -/
theorem configSubspace_def (N d : ℕ) (c : OrbitalConfig N d) :
    configSubspace N d c = Submodule.span ℂ ((EuclideanSpace.basisFun
      { s : Finset (SpinOrbital d) // s.card = N } ℂ) '' { s | slaterConfig N d s = c }) := by
  show configSubspace N d c = _
  rw [configSubspace]

/-- Coordinatewise support characterization of `configSubspace`. -/
@[simp, grind =] theorem mem_configSubspace_iff {N d : ℕ} {c : OrbitalConfig N d}
    {ψ : FermionHilbertSpace N d} :
    ψ ∈ configSubspace N d c ↔
      ∀ s : { s : Finset (SpinOrbital d) // s.card = N }, slaterConfig N d s ≠ c → ψ s = 0 := by
  constructor
  · intro hψ; rw [configSubspace_def] at hψ
    refine Submodule.span_induction (fun v hv s hs ↦ ?_) (fun _ _ ↦ rfl)
      (fun x y _ _ hx hy s hs ↦ by simp [hx s hs, hy s hs])
      (fun a x _ hx s hs ↦ by simp [hx s hs]) hψ
    rcases hv with ⟨t, htc, rfl⟩; rw [basisFun_apply_ite]
    split_ifs with hts
    · exact absurd (hts ▸ htc) hs
    · rfl
  · intro hψ; rw [eq_sum_basisFun ψ, configSubspace_def]
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    by_cases hsc : slaterConfig N d s = c
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hsc, rfl⟩)
    · rw [hψ s hsc, zero_smul]; exact Submodule.zero_mem _

/-- Every Slater basis state with `slaterConfig N d s = c` lies in `configSubspace N d c`. -/
theorem basisFun_mem_configSubspace {N d : ℕ} {c : OrbitalConfig N d}
    {s : { s : Finset (SpinOrbital d) // s.card = N }} (hs : slaterConfig N d s = c) :
    EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ s ∈
      configSubspace N d c := by
  rw [configSubspace_def]; exact Submodule.subset_span ⟨s, hs, rfl⟩

/-- Distinct configuration subspaces `configSubspace N d c` are pairwise orthogonal. -/
theorem orthogonalFamily_configSubspace (N d : ℕ) :
    OrthogonalFamily ℂ (fun c : OrbitalConfig N d ↦ ↥(configSubspace N d c))
      (fun c ↦ (configSubspace N d c).subtypeₗᵢ) := by
  intro c₁ c₂ hne x y
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, PiLp.inner_apply,
    RCLike.inner_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases h1 : slaterConfig N d s = c₁
  · rw [mem_configSubspace_iff.mp y.2 s (fun h ↦ hne (h1.symm.trans h)), zero_mul]
  · rw [mem_configSubspace_iff.mp x.2 s h1, map_zero, mul_zero]

/-- `FermionHilbertSpace N d` is the orthogonal direct sum of all `configSubspace N d c`. -/
theorem iSup_configSubspace_eq_top (N d : ℕ) :
    ⨆ c : OrbitalConfig N d, configSubspace N d c = ⊤ := by
  rw [eq_top_iff]; intro ψ _; rw [eq_sum_basisFun ψ]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (slaterConfig N d s) (basisFun_mem_configSubspace rfl))

/-- Diagonal `U(d)` generator `E_{ii}` acts on `configSubspace N d c` by `c.occ i`. -/
theorem uGenOp_diag_smul_of_mem_configSubspace {N d : ℕ} {c : OrbitalConfig N d} (i : Fin d)
    {ψ : FermionHilbertSpace N d} (hψ : ψ ∈ configSubspace N d c) :
    uGenOp N d i i ψ = (c.occ i : ℂ) • ψ := by
  ext s; rw [uGenOp_def, LinearMap.add_apply, PiLp.add_apply, oneBodyFermionOp_self_apply,
    oneBodyFermionOp_self_apply, PiLp.smul_apply, smul_eq_mul]
  have horb : (if toLex (i, (0 : Fin 2)) ∈ s.1 then ψ s else 0) +
      (if toLex (i, (1 : Fin 2)) ∈ s.1 then ψ s else 0) = (orbitalCount i s.1 : ℂ) * ψ s := by
    rw [orbitalCount_eq_ite]; push_cast; split_ifs <;> ring
  rw [horb]; by_cases hs : slaterConfig N d s = c
  · rw [← hs, slaterConfig_occ]
  · rw [mem_configSubspace_iff.mp hψ s hs, mul_zero, mul_zero]

/-- Diagonal orbital Hamiltonian `∑ i, η_i E_{ii}` acts on `configSubspace N d c` by
`∑ i, η_i * c.occVec i`. -/
theorem sum_uGenOp_diag_smul_of_mem_configSubspace {N d : ℕ} {c : OrbitalConfig N d}
    (η : Fin d → ℝ) {ψ : FermionHilbertSpace N d} (hψ : ψ ∈ configSubspace N d c) :
    (∑ i : Fin d, (η i : ℂ) • uGenOp N d i i) ψ =
      ((∑ i : Fin d, η i * c.occVec i : ℝ) : ℂ) • ψ := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  have hterm : ∀ i : Fin d, (η i : ℂ) • uGenOp N d i i ψ =
      (((η i * c.occVec i : ℝ) : ℂ)) • ψ := fun i ↦ by
    rw [uGenOp_diag_smul_of_mem_configSubspace i hψ, smul_smul, OrbitalConfig.occVec_apply]
    push_cast; rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_smul, Complex.ofReal_sum]

private lemma orbitalCount_insert_erase_same_orbital {d : ℕ} (i : Fin d) (σ τ : Fin 2)
    {s : Finset (SpinOrbital d)} (hp : toLex (i, σ) ∈ s)
    (hq : toLex (i, τ) ∉ s.erase (toLex (i, σ))) (j : Fin d) :
    orbitalCount j (insert (toLex (i, τ)) (s.erase (toLex (i, σ)))) = orbitalCount j s := by
  by_cases hστ : σ = τ
  · subst hστ; rw [Finset.insert_erase hp]
  · have hne : toLex (i, τ) ≠ toLex (i, σ) := fun h ↦ hστ (Prod.mk.inj (toLex_inj.mp h)).2.symm
    have hqn : toLex (i, τ) ∉ s := fun h ↦ hq (Finset.mem_erase.mpr ⟨hne, h⟩)
    rw [orbitalCount_eq_ite, orbitalCount_eq_ite]
    by_cases hji : j = i
    · subst hji
      rcases fin2_eq_zero_or_one σ with rfl | rfl <;>
        rcases fin2_eq_zero_or_one τ with rfl | rfl <;>
        first | exact absurd rfl hστ | simp [hp, hqn]
    · simp [hji]

/-- Every intra-orbital bilinear operator `f_{iσ}^† f_{iτ}` preserves `configSubspace N d c`. -/
theorem oneBodyFermionOp_sameOrbital_mem_configSubspace {N d : ℕ} {c : OrbitalConfig N d}
    (i : Fin d) (σ τ : Fin 2) {ψ : FermionHilbertSpace N d} (hψ : ψ ∈ configSubspace N d c) :
    oneBodyFermionOp N d (toLex (i, σ)) (toLex (i, τ)) ψ ∈ configSubspace N d c := by
  rw [mem_configSubspace_iff]; intro s hsc; rw [oneBodyFermionOp_apply]
  split_ifs with hp hq <;> try rfl
  have hne : slaterConfig N d ⟨insert (toLex (i, τ)) (s.1.erase (toLex (i, σ))), by
      rw [Finset.card_insert_of_notMem hq, Finset.card_erase_add_one hp, s.2]⟩ ≠ c := by
    intro heq; apply hsc; rw [slaterConfig_eq_iff] at heq ⊢
    intro j; have hj := heq j; dsimp only at hj
    rwa [orbitalCount_insert_erase_same_orbital i σ τ hp hq j] at hj
  rw [mem_configSubspace_iff.mp hψ _ hne, mul_zero]

/-- `spinSzOp N d` preserves every `configSubspace N d c`. -/
theorem spinSzOp_mem_configSubspace {N d : ℕ} {c : OrbitalConfig N d}
    {ψ : FermionHilbertSpace N d} (hψ : ψ ∈ configSubspace N d c) :
    spinSzOp N d ψ ∈ configSubspace N d c := by
  rw [spinSzOp_def, LinearMap.smul_apply, LinearMap.sum_apply]
  exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ ↦ Submodule.sub_mem _
    (oneBodyFermionOp_sameOrbital_mem_configSubspace i 0 0 hψ)
    (oneBodyFermionOp_sameOrbital_mem_configSubspace i 1 1 hψ)

/-- `spinSpOp N d` preserves every `configSubspace N d c`. -/
theorem spinSpOp_mem_configSubspace {N d : ℕ} {c : OrbitalConfig N d}
    {ψ : FermionHilbertSpace N d} (hψ : ψ ∈ configSubspace N d c) :
    spinSpOp N d ψ ∈ configSubspace N d c := by
  rw [spinSpOp_def, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ ↦ oneBodyFermionOp_sameOrbital_mem_configSubspace i 0 1 hψ

/-- `spinSmOp N d` preserves every `configSubspace N d c`. -/
theorem spinSmOp_mem_configSubspace {N d : ℕ} {c : OrbitalConfig N d}
    {ψ : FermionHilbertSpace N d} (hψ : ψ ∈ configSubspace N d c) :
    spinSmOp N d ψ ∈ configSubspace N d c := by
  rw [spinSmOp_def, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ ↦ oneBodyFermionOp_sameOrbital_mem_configSubspace i 1 0 hψ

/-- `spinCasimirOp N d` preserves every `configSubspace N d c`. -/
theorem spinCasimirOp_mem_configSubspace {N d : ℕ} {c : OrbitalConfig N d}
    {ψ : FermionHilbertSpace N d} (hψ : ψ ∈ configSubspace N d c) :
    spinCasimirOp N d ψ ∈ configSubspace N d c := by
  rw [spinCasimirOp_def, Sl2StarRep.casimirOp_apply]
  exact Submodule.add_mem _ (spinSzOp_mem_configSubspace (spinSzOp_mem_configSubspace hψ))
    (Submodule.smul_mem _ _ (Submodule.add_mem _
      (spinSpOp_mem_configSubspace (spinSmOp_mem_configSubspace hψ))
      (spinSmOp_mem_configSubspace (spinSpOp_mem_configSubspace hψ))))

end ConfigurationSubspaces

section TensorIntertwining

private def uOrbEnum {N d : ℕ} (c : OrbitalConfig N d) :
    Fin c.unpairedCount ≃o Finset.univ.filter (fun i : Fin d ↦ c.occ i = 1) :=
  (Finset.univ.filter fun i : Fin d ↦ c.occ i = 1).orderIsoOfFin
    (OrbitalConfig.unpairedCount_def c).symm

private lemma uOrbEnum_occ {N d : ℕ} (c : OrbitalConfig N d) (k : Fin c.unpairedCount) :
    c.occ (uOrbEnum c k).1 = 1 :=
  (Finset.mem_filter.mp (uOrbEnum c k).2).2

private def uOrbIdx {N d : ℕ} (c : OrbitalConfig N d) (i : Fin d) (hi : c.occ i = 1) :
    Fin c.unpairedCount :=
  (uOrbEnum c).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private lemma uOrbEnum_uOrbIdx {N d : ℕ} (c : OrbitalConfig N d) (i : Fin d) (hi : c.occ i = 1) :
    (uOrbEnum c (uOrbIdx c i hi)).1 = i :=
  congrArg Subtype.val ((uOrbEnum c).apply_symm_apply _)

private def doubleSpinOrbs {N d : ℕ} (c : OrbitalConfig N d) : Finset (SpinOrbital d) :=
  ((Finset.univ.filter fun i : Fin d ↦ c.occ i = 2) ×ˢ (Finset.univ : Finset (Fin 2))).map
    ⟨fun p ↦ toLex p, fun _ _ h ↦ toLex.injective h⟩

private def singleSpinOrbs {N d : ℕ} (c : OrbitalConfig N d)
    (σ : Fin c.unpairedCount → Fin 2) : Finset (SpinOrbital d) :=
  Finset.univ.map ⟨fun k ↦ toLex ((uOrbEnum c k).1, σ k), fun _ _ h ↦
    (uOrbEnum c).injective (Subtype.ext (Prod.mk.inj (toLex_inj.mp h)).1)⟩

private lemma disjoint_double_singleSpinOrbs {N d : ℕ} (c : OrbitalConfig N d)
    (σ : Fin c.unpairedCount → Fin 2) : Disjoint (doubleSpinOrbs c) (singleSpinOrbs c σ) := by
  rw [Finset.disjoint_left]; intro p hp₁ hp₂
  simp only [doubleSpinOrbs, singleSpinOrbs, Finset.mem_map, Finset.mem_product, Finset.mem_univ,
    and_true, Finset.mem_filter, true_and] at hp₁ hp₂
  rcases hp₁ with ⟨⟨i, _⟩, hi, rfl⟩; rcases hp₂ with ⟨k, hk⟩
  have h1 := uOrbEnum_occ c k; rw [(Prod.mk.inj (toLex_inj.mp hk)).1] at h1
  have h2 : c.occ i = 2 := hi; omega

/-- Canonical `N`-particle Slater index set built from orbital configuration `c` and spin
assignment `σ : Fin c.unpairedCount → Fin 2` on the singly occupied orbitals. -/
def configSlater {N d : ℕ} (c : OrbitalConfig N d) (σ : Fin c.unpairedCount → Fin 2) :
    { s : Finset (SpinOrbital d) // s.card = N } :=
  ⟨(doubleSpinOrbs c).disjUnion (singleSpinOrbs c σ) (disjoint_double_singleSpinOrbs c σ), by
    rw [Finset.card_disjUnion, doubleSpinOrbs, Finset.card_map, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, singleSpinOrbs, Finset.card_map, Finset.card_univ,
      Fintype.card_fin, mul_comm, add_comm]
    exact c.occ_decomposition⟩

private lemma mem_configSlater_iff {N d : ℕ} (c : OrbitalConfig N d)
    (σ : Fin c.unpairedCount → Fin 2) (i : Fin d) (τ : Fin 2) :
    toLex (i, τ) ∈ (configSlater c σ).1 ↔
      c.occ i = 2 ∨ ∃ k : Fin c.unpairedCount, (uOrbEnum c k).1 = i ∧ τ = σ k := by
  simp only [configSlater, Finset.mem_disjUnion, doubleSpinOrbs, singleSpinOrbs, Finset.mem_map,
    Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  constructor
  · rintro (⟨⟨j, κ⟩, hj, h⟩ | ⟨k, h⟩)
    · exact Or.inl ((Prod.mk.inj (toLex_inj.mp h)).1 ▸ hj)
    · have hp := Prod.mk.inj (toLex_inj.mp h); exact Or.inr ⟨k, hp.1, hp.2.symm⟩
  · rintro (hi | ⟨k, hk, hτ⟩)
    · exact Or.inl ⟨(i, τ), hi, rfl⟩
    · exact Or.inr ⟨k, by change toLex ((uOrbEnum c k).1, σ k) = toLex (i, τ); rw [hk, hτ]⟩

private lemma mem_configSlater_of_occ_eq_one {N d : ℕ} (c : OrbitalConfig N d)
    (σ : Fin c.unpairedCount → Fin 2) (k : Fin c.unpairedCount) (τ : Fin 2) :
    toLex ((uOrbEnum c k).1, τ) ∈ (configSlater c σ).1 ↔ τ = σ k := by
  rw [mem_configSlater_iff]; have h1 := uOrbEnum_occ c k
  constructor
  · rintro (h2 | ⟨k', hk', hτ⟩)
    · omega
    · exact ((uOrbEnum c).injective (Subtype.ext hk')) ▸ hτ
  · exact fun hτ ↦ Or.inr ⟨k, rfl, hτ⟩

private lemma notMem_configSlater_of_occ_eq_zero {N d : ℕ} (c : OrbitalConfig N d)
    (σ : Fin c.unpairedCount → Fin 2) {i : Fin d} (hi : c.occ i = 0) (τ : Fin 2) :
    toLex (i, τ) ∉ (configSlater c σ).1 := by
  rw [mem_configSlater_iff]; rintro (h2 | ⟨k, hk, _⟩)
  · omega
  · have := uOrbEnum_occ c k; rw [hk] at this; omega

/-- Every `configSlater c σ` realizes the spatial configuration `c`. -/
@[simp] theorem slaterConfig_configSlater {N d : ℕ} (c : OrbitalConfig N d)
    (σ : Fin c.unpairedCount → Fin 2) : slaterConfig N d (configSlater c σ) = c := by
  rw [slaterConfig_eq_iff]; intro i; rw [orbitalCount_eq_ite]; have hi := c.occ_le_two i
  rcases (by omega : c.occ i = 0 ∨ c.occ i = 1 ∨ c.occ i = 2) with h0 | h1 | h2
  · simp [notMem_configSlater_of_occ_eq_zero c σ h0 0,
      notMem_configSlater_of_occ_eq_zero c σ h0 1, h0]
  · let k := uOrbIdx c i h1; have hki := uOrbEnum_uOrbIdx c i h1
    have hm (τ : Fin 2) : toLex (i, τ) ∈ (configSlater c σ).1 ↔ τ = σ k := by
      rw [← hki]; exact mem_configSlater_of_occ_eq_one c σ k τ
    simp only [hm 0, hm 1, h1]
    rcases fin2_eq_zero_or_one (σ k) with hk | hk <;> simp [hk]
  · have hm (τ : Fin 2) : toLex (i, τ) ∈ (configSlater c σ).1 :=
      (mem_configSlater_iff c σ i τ).mpr (Or.inl h2)
    simp [hm 0, hm 1, h2]

private def slaterSpinAssign {N d : ℕ} (c : OrbitalConfig N d)
    (s : { s : Finset (SpinOrbital d) // s.card = N }) : Fin c.unpairedCount → Fin 2 :=
  fun k ↦ if toLex ((uOrbEnum c k).1, (0 : Fin 2)) ∈ s.1 then 0 else 1

private lemma slaterSpinAssign_configSlater {N d : ℕ} (c : OrbitalConfig N d)
    (σ : Fin c.unpairedCount → Fin 2) : slaterSpinAssign c (configSlater c σ) = σ := by
  funext k; simp only [slaterSpinAssign, mem_configSlater_of_occ_eq_one]
  rcases fin2_eq_zero_or_one (σ k) with h | h <;> simp [h]

private lemma configSlater_slaterSpinAssign {N d : ℕ} (c : OrbitalConfig N d)
    {s : { s : Finset (SpinOrbital d) // s.card = N }} (hs : slaterConfig N d s = c) :
    configSlater c (slaterSpinAssign c s) = s := by
  ext p; obtain ⟨⟨i, τ⟩, rfl⟩ : ∃ q : Fin d × Fin 2, toLex q = p := ⟨ofLex p, toLex_ofLex p⟩
  have horb : orbitalCount i s.1 = c.occ i := by rw [← hs, slaterConfig_occ]
  rw [orbitalCount_eq_ite] at horb; have hi := c.occ_le_two i
  rcases (by omega : c.occ i = 0 ∨ c.occ i = 1 ∨ c.occ i = 2) with h0 | h1 | h2
  · have hm (κ : Fin 2) : toLex (i, κ) ∉ s.1 := by
      rcases fin2_eq_zero_or_one κ with rfl | rfl <;> intro h <;> simp [h] at horb <;> omega
    exact iff_of_false (notMem_configSlater_of_occ_eq_zero c _ h0 τ) (hm τ)
  · let k := uOrbIdx c i h1; have hki := uOrbEnum_uOrbIdx c i h1
    have hm : toLex (i, τ) ∈ (configSlater c (slaterSpinAssign c s)).1 ↔
        τ = slaterSpinAssign c s k := by
      rw [← hki]; exact mem_configSlater_of_occ_eq_one c (slaterSpinAssign c s) k τ
    rw [hm, slaterSpinAssign, hki]
    rcases fin2_eq_zero_or_one τ with rfl | rfl <;>
      by_cases h0s : toLex (i, (0 : Fin 2)) ∈ s.1 <;>
      by_cases h1s : toLex (i, (1 : Fin 2)) ∈ s.1 <;> simp [h0s, h1s] at horb ⊢ <;> omega
  · have hm : toLex (i, τ) ∈ s.1 := by
      rcases fin2_eq_zero_or_one τ with rfl | rfl <;> by_contra hn <;>
        simp [hn] at horb <;> split_ifs at horb <;> omega
    exact iff_of_true ((mem_configSlater_iff c _ i τ).mpr (Or.inl h2)) hm

/-- Injectivity of `configSlater c`. -/
theorem configSlater_injective {N d : ℕ} (c : OrbitalConfig N d) :
    Function.Injective (configSlater c) := fun σ₁ σ₂ h ↦ by
  have := congrArg (slaterSpinAssign c) h; simpa [slaterSpinAssign_configSlater] using this

/-- Exact linear isometric equivalence between `configSubspace N d c` and the
`c.unpairedCount`-site spin-`1/2` tensor space
`EuclideanSpace ℂ (Fin c.unpairedCount → Fin 2)`. -/
noncomputable def configSubspaceEquivTensor {N d : ℕ} (c : OrbitalConfig N d) :
    configSubspace N d c ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin c.unpairedCount → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦ v.1 (configSlater c σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨WithLp.toLp 2 fun s ↦
    if slaterConfig N d s = c then w (slaterSpinAssign c s) else 0,
    mem_configSubspace_iff.mpr fun s hs ↦ by simp [hs]⟩
  left_inv v := Subtype.ext <| PiLp.ext fun s ↦ by
    by_cases hs : slaterConfig N d s = c
    · simp [hs, configSlater_slaterSpinAssign c hs]
    · simp [hs, mem_configSubspace_iff.mp v.2 s hs]
  right_inv w := PiLp.ext fun σ ↦ by
    simp [slaterConfig_configSlater, slaterSpinAssign_configSlater]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe v,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ σ : Fin c.unpairedCount → Fin 2, ‖v.1 (configSlater c σ)‖ ^ 2
        = ∑ s ∈ Finset.univ.filter (fun s ↦ slaterConfig N d s = c), ‖v.1 s‖ ^ 2 :=
          Finset.sum_bij (fun σ _ ↦ configSlater c σ)
            (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, slaterConfig_configSlater c σ⟩)
            (fun _ _ _ _ h ↦ configSlater_injective c h)
            (fun s hs ↦ ⟨slaterSpinAssign c s, Finset.mem_univ _,
              configSlater_slaterSpinAssign c (Finset.mem_filter.mp hs).2⟩) fun _ _ ↦ rfl
      _ = ∑ s : { s : Finset (SpinOrbital d) // s.card = N }, ‖v.1 s‖ ^ 2 :=
          Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ by
            simp [mem_configSubspace_iff.mp v.2 s
              (fun h ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]

/-- Coordinatewise evaluation of `configSubspaceEquivTensor`. -/
@[simp] theorem configSubspaceEquivTensor_apply {N d : ℕ} (c : OrbitalConfig N d)
    (v : configSubspace N d c) (σ : Fin c.unpairedCount → Fin 2) :
    configSubspaceEquivTensor c v σ = v.1 (configSlater c σ) := by
  exact show configSubspaceEquivTensor c v σ = v.1 (configSlater c σ) by
    rw [configSubspaceEquivTensor]; rfl

/-- Coordinatewise evaluation of `(configSubspaceEquivTensor c).symm`. -/
@[simp] theorem configSubspaceEquivTensor_symm_apply {N d : ℕ} (c : OrbitalConfig N d)
    (w : EuclideanSpace ℂ (Fin c.unpairedCount → Fin 2)) (σ : Fin c.unpairedCount → Fin 2) :
    ((configSubspaceEquivTensor c).symm w : FermionHilbertSpace N d)
        (configSlater c σ) = w σ := by
  change (if slaterConfig N d (configSlater c σ) = c then
    w (slaterSpinAssign c (configSlater c σ)) else 0) = w σ
  simp [slaterConfig_configSlater, slaterSpinAssign_configSlater]

/-- `configSubspaceEquivTensor` intertwines `spinSzOp` with `Sl2StarRep.spinHalfTensorSz`. -/
theorem configSubspaceEquivTensor_spinSzOp {N d : ℕ} (c : OrbitalConfig N d)
    (v : configSubspace N d c) :
    configSubspaceEquivTensor c ⟨spinSzOp N d v.1, spinSzOp_mem_configSubspace v.2⟩ =
      Sl2StarRep.spinHalfTensorSz c.unpairedCount (configSubspaceEquivTensor c v) := by
  ext σ; rw [configSubspaceEquivTensor_apply, Sl2StarRep.spinHalfTensorSz_apply,
    Sl2StarRep.spinHalfSzWeight_apply, configSubspaceEquivTensor_apply]
  let s := configSlater c σ; change spinSzOp N d v.1 s = _
  rw [spinSzOp_def, LinearMap.smul_apply, PiLp.smul_apply, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ i : Fin d,
      ((oneBodyFermionOp N d (toLex (i, (0 : Fin 2))) (toLex (i, (0 : Fin 2))) -
          oneBodyFermionOp N d (toLex (i, (1 : Fin 2))) (toLex (i, (1 : Fin 2)))) v.1) s =
        if c.occ i = 1 then
          ((if toLex (i, (0 : Fin 2)) ∈ s.1 then (1 : ℂ) else -1) * v.1 s) else 0 := fun i ↦ by
    rw [LinearMap.sub_apply, PiLp.sub_apply, oneBodyFermionOp_self_apply,
      oneBodyFermionOp_self_apply]
    have hi := c.occ_le_two i
    rcases (by omega : c.occ i = 0 ∨ c.occ i = 1 ∨ c.occ i = 2) with h0 | h1 | h2
    · simp only [s, notMem_configSlater_of_occ_eq_zero c σ h0, ↓reduceIte, sub_self, h0]; rfl
    · let k := uOrbIdx c i h1; have hki := uOrbEnum_uOrbIdx c i h1
      have hm (τ : Fin 2) : toLex (i, τ) ∈ s.1 ↔ τ = σ k := by
        rw [← hki]; exact mem_configSlater_of_occ_eq_one c σ k τ
      simp only [h1, ↓reduceIte, hm 0, hm 1]
      rcases fin2_eq_zero_or_one (σ k) with hk | hk <;> simp [hk]
    · have hm (τ : Fin 2) : toLex (i, τ) ∈ s.1 :=
        (mem_configSlater_iff c σ i τ).mpr (Or.inl h2)
      simp [hm 0, hm 1, h2]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter, Finset.mul_sum,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_bij (fun i hi ↦ uOrbIdx c i (Finset.mem_filter.mp hi).2)
    (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h' := congrArg (fun k ↦ (uOrbEnum c k).1) h
      rwa [uOrbEnum_uOrbIdx, uOrbEnum_uOrbIdx] at h')
    (fun k _ ↦ ⟨(uOrbEnum c k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, uOrbEnum_occ c k⟩,
      (uOrbEnum c).symm_apply_apply _⟩) fun i hi ↦ ?_
  have h1 : c.occ i = 1 := (Finset.mem_filter.mp hi).2
  have hm0 : toLex (i, (0 : Fin 2)) ∈ s.1 ↔ σ (uOrbIdx c i h1) = 0 := by
    conv_lhs => rw [← uOrbEnum_uOrbIdx c i h1]
    simpa [s, eq_comm] using mem_configSlater_of_occ_eq_one c σ (uOrbIdx c i h1) 0
  simp only [hm0, s]; split_ifs <;> push_cast <;> ring

private lemma lt_toLex_iff {d : ℕ} (x : SpinOrbital d) (i : Fin d) (τ : Fin 2) :
    x < toLex (i, τ) ↔ (ofLex x).1 < i ∨ ((ofLex x).1 = i ∧ (ofLex x).2 < τ) := by
  conv_lhs => rw [← toLex_ofLex x]
  exact Prod.Lex.toLex_lt_toLex

private lemma filter_lt_eq_filter_erase_lt {d : ℕ} {s : Finset (SpinOrbital d)} {i : Fin d}
    {a b : Fin 2} (hab : a ≠ b) (hb : toLex (i, b) ∉ s) :
    s.filter (fun x ↦ x < toLex (i, a)) =
      (s.erase (toLex (i, a))).filter (fun x ↦ x < toLex (i, b)) := by
  have horb : ∀ x ∈ s, x ≠ toLex (i, a) → (ofLex x).1 ≠ i := fun x hxs hne hxi ↦ by
    have hx : x = toLex (i, (ofLex x).2) := by
      rw [← toLex_ofLex x]; exact congrArg toLex (Prod.ext hxi rfl)
    have h2 : (ofLex x).2 = a ∨ (ofLex x).2 = b := by
      have ha := a.isLt; have hblt := b.isLt; have hx2 := (ofLex x).2.isLt
      have hne' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
      rcases (by omega : (ofLex x).2.1 = a.1 ∨ (ofLex x).2.1 = b.1) with h | h <;>
        [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    rcases h2 with h2 | h2
    · exact hne (hx.trans (congrArg (fun τ ↦ toLex (i, τ)) h2))
    · exact hb ((hx.trans (congrArg (fun τ ↦ toLex (i, τ)) h2)) ▸ hxs)
  ext x; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨hxs, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hxs⟩, (lt_toLex_iff x i b).mpr
      (Or.inl (((lt_toLex_iff x i a).mp hlt).resolve_right
        fun h ↦ horb x hxs (ne_of_lt hlt) h.1))⟩,
    fun ⟨⟨hne, hxs⟩, hlt⟩ ↦ ⟨hxs, (lt_toLex_iff x i a).mpr
      (Or.inl (((lt_toLex_iff x i b).mp hlt).resolve_right fun h ↦ horb x hxs hne h.1))⟩⟩

private lemma configSlater_insert_erase {N d : ℕ} (c : OrbitalConfig N d)
    (σ : Fin c.unpairedCount → Fin 2) (k : Fin c.unpairedCount) {a b : Fin 2}
    (hk : σ k = a) (_hab : a ≠ b)
    (hcard : (insert (toLex ((uOrbEnum c k).1, b))
      ((configSlater c σ).1.erase (toLex ((uOrbEnum c k).1, a)))).card = N) :
    (⟨insert (toLex ((uOrbEnum c k).1, b))
      ((configSlater c σ).1.erase (toLex ((uOrbEnum c k).1, a))), hcard⟩ :
        { s : Finset (SpinOrbital d) // s.card = N }) =
      configSlater c (Function.update σ k b) := by
  ext p; obtain ⟨⟨j, τ⟩, rfl⟩ : ∃ q : Fin d × Fin 2, toLex q = p := ⟨ofLex p, toLex_ofLex p⟩
  change toLex (j, τ) ∈ insert _ _ ↔ _
  by_cases hjk : j = (uOrbEnum c k).1
  · subst hjk; rw [mem_configSlater_of_occ_eq_one, Function.update_self, Finset.mem_insert,
      Finset.mem_erase, toLex_inj, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨hne, hm⟩)
      · exact h.2
      · exact absurd (congrArg (fun t ↦ toLex ((uOrbEnum c k).1, t))
          (((mem_configSlater_of_occ_eq_one c σ k τ).mp hm).trans hk)) hne
    · exact fun h ↦ Or.inl ⟨rfl, h⟩
  · simp only [Finset.mem_insert, Finset.mem_erase, toLex_inj, Prod.mk.injEq, hjk, false_and,
      false_or, ne_eq, not_false_eq_true, true_and, mem_configSlater_iff]
    refine or_congr_right (exists_congr fun k' ↦ and_congr_right fun hk' ↦ ?_)
    rw [Function.update_of_ne (show k' ≠ k from
      fun heq ↦ hjk (hk'.symm.trans (congrArg (fun x ↦ (uOrbEnum c x).1) heq)))]

private lemma sum_oneBody_sameOrb {N d : ℕ} (c : OrbitalConfig N d)
    (v : configSubspace N d c) (σ : Fin c.unpairedCount → Fin 2) {a b : Fin 2} (hab : a ≠ b) :
    (∑ i : Fin d, oneBodyFermionOp N d (toLex (i, a)) (toLex (i, b)) v.1) (configSlater c σ) =
      ∑ k : Fin c.unpairedCount,
        if σ k = a then configSubspaceEquivTensor c v (Function.update σ k b) else 0 := by
  rw [WithLp.ofLp_sum, Finset.sum_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ c.occ i = 1)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ c.occ i = 1),
      oneBodyFermionOp N d (toLex (i, a)) (toLex (i, b)) v.1 (configSlater c σ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hne := (Finset.mem_filter.mp hi).2; have hle := c.occ_le_two i
      rw [oneBodyFermionOp_apply]
      rcases (by omega : c.occ i = 0 ∨ c.occ i = 2) with h0 | h2
      · simp [notMem_configSlater_of_occ_eq_zero c σ h0 a]
      · simp [(mem_configSlater_iff c σ i a).mpr (Or.inl h2),
          Finset.mem_erase.mpr ⟨fun h ↦ hab (Prod.mk.inj (toLex_inj.mp h)).2.symm,
            (mem_configSlater_iff c σ i b).mpr (Or.inl h2)⟩]
  rw [hzero, add_zero]; symm
  refine Finset.sum_bij (fun k _ ↦ (uOrbEnum c k).1) (fun k _ ↦ (uOrbEnum c k).2)
    (fun _ _ _ _ h ↦ (uOrbEnum c).injective (Subtype.ext h))
    (fun i hi ↦ ⟨uOrbIdx c i (Finset.mem_filter.mp hi).2, Finset.mem_univ _,
      uOrbEnum_uOrbIdx c i _⟩) fun k _ ↦ ?_
  rw [oneBodyFermionOp_apply]; by_cases hk : σ k = a
  · have ha : toLex ((uOrbEnum c k).1, a) ∈ (configSlater c σ).1 :=
      (mem_configSlater_of_occ_eq_one c σ k a).mpr hk.symm
    have hnb : toLex ((uOrbEnum c k).1, b) ∉ (configSlater c σ).1 := by
      rw [mem_configSlater_of_occ_eq_one]; exact fun h ↦ hab (hk.symm.trans h.symm)
    have hnb' : toLex ((uOrbEnum c k).1, b) ∉
        (configSlater c σ).1.erase (toLex ((uOrbEnum c k).1, a)) :=
      fun h ↦ hnb (Finset.mem_of_mem_erase h)
    simp only [ha, ↓reduceDIte, hnb', ↓reduceIte, hk]
    rw [filter_lt_eq_filter_erase_lt hab hnb, ← sq, pow_right_comm, neg_one_sq, one_pow,
      one_mul, configSlater_insert_erase c σ k hk hab, configSubspaceEquivTensor_apply]
  · have hna : toLex ((uOrbEnum c k).1, a) ∉ (configSlater c σ).1 := by
      rw [mem_configSlater_of_occ_eq_one]; exact Ne.symm hk
    simp [hna, hk]

/-- `configSubspaceEquivTensor` intertwines `spinSpOp` with `Sl2StarRep.spinHalfTensorSp`. -/
theorem configSubspaceEquivTensor_spinSpOp {N d : ℕ} (c : OrbitalConfig N d)
    (v : configSubspace N d c) :
    configSubspaceEquivTensor c ⟨spinSpOp N d v.1, spinSpOp_mem_configSubspace v.2⟩ =
      Sl2StarRep.spinHalfTensorSp c.unpairedCount (configSubspaceEquivTensor c v) := by
  ext σ; rw [configSubspaceEquivTensor_apply, Sl2StarRep.spinHalfTensorSp_apply]
  change (spinSpOp N d v.1) (configSlater c σ) = _
  rw [spinSpOp_def, LinearMap.sum_apply]; exact sum_oneBody_sameOrb c v σ (by decide)

/-- `configSubspaceEquivTensor` intertwines `spinSmOp` with `Sl2StarRep.spinHalfTensorSm`. -/
theorem configSubspaceEquivTensor_spinSmOp {N d : ℕ} (c : OrbitalConfig N d)
    (v : configSubspace N d c) :
    configSubspaceEquivTensor c ⟨spinSmOp N d v.1, spinSmOp_mem_configSubspace v.2⟩ =
      Sl2StarRep.spinHalfTensorSm c.unpairedCount (configSubspaceEquivTensor c v) := by
  ext σ; rw [configSubspaceEquivTensor_apply, Sl2StarRep.spinHalfTensorSm_apply]
  change (spinSmOp N d v.1) (configSlater c σ) = _
  rw [spinSmOp_def, LinearMap.sum_apply]; exact sum_oneBody_sameOrb c v σ (by decide)

/-- `configSubspaceEquivTensor` intertwines `spinCasimirOp` with the tensor Casimir operator. -/
theorem configSubspaceEquivTensor_spinCasimirOp {N d : ℕ} (c : OrbitalConfig N d)
    (v : configSubspace N d c) :
    configSubspaceEquivTensor c ⟨spinCasimirOp N d v.1, spinCasimirOp_mem_configSubspace v.2⟩ =
      Sl2StarRep.casimirOp (Sl2StarRep.spinHalfTensorSz c.unpairedCount)
        (Sl2StarRep.spinHalfTensorSp c.unpairedCount)
        (Sl2StarRep.spinHalfTensorSm c.unpairedCount) (configSubspaceEquivTensor c v) := by
  let vz : configSubspace N d c := ⟨spinSzOp N d v.1, spinSzOp_mem_configSubspace v.2⟩
  let vp : configSubspace N d c := ⟨spinSpOp N d v.1, spinSpOp_mem_configSubspace v.2⟩
  let vm : configSubspace N d c := ⟨spinSmOp N d v.1, spinSmOp_mem_configSubspace v.2⟩
  have hsub : (⟨spinCasimirOp N d v.1, spinCasimirOp_mem_configSubspace v.2⟩ :
      configSubspace N d c) =
      ⟨spinSzOp N d vz.1, spinSzOp_mem_configSubspace vz.2⟩ + (1 / 2 : ℂ) •
        (⟨spinSpOp N d vm.1, spinSpOp_mem_configSubspace vm.2⟩ +
          ⟨spinSmOp N d vp.1, spinSmOp_mem_configSubspace vp.2⟩) := Subtype.ext <| by
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, spinCasimirOp_def,
      Sl2StarRep.casimirOp_apply, vz, vp, vm]
  rw [hsub, map_add, map_smul, map_add, configSubspaceEquivTensor_spinSzOp,
    configSubspaceEquivTensor_spinSzOp, configSubspaceEquivTensor_spinSpOp,
    configSubspaceEquivTensor_spinSmOp, configSubspaceEquivTensor_spinSmOp,
    configSubspaceEquivTensor_spinSpOp, Sl2StarRep.casimirOp_apply]

/-- Membership of `v ∈ configSubspace N d c` in `symmSector N twoS twoM d` via
`configSubspaceEquivTensor`. -/
theorem mem_symmSector_iff_configSubspaceEquivTensor {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {c : OrbitalConfig N d} (v : configSubspace N d c) :
    v.1 ∈ symmSector N twoS twoM d ↔
      configSubspaceEquivTensor c v ∈
        Sl2StarRep.sector (Sl2StarRep.spinHalfTensorSz c.unpairedCount)
          (Sl2StarRep.spinHalfTensorSp c.unpairedCount)
          (Sl2StarRep.spinHalfTensorSm c.unpairedCount) twoS twoM := by
  have heig : ∀ {T : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d}
      {S : EuclideanSpace ℂ (Fin c.unpairedCount → Fin 2) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin c.unpairedCount → Fin 2)}
      (hm : ∀ u : configSubspace N d c, T u.1 ∈ configSubspace N d c)
      (hi : ∀ u : configSubspace N d c,
        configSubspaceEquivTensor c ⟨T u.1, hm u⟩ = S (configSubspaceEquivTensor c u)) (a : ℂ),
      T v.1 = a • v.1 ↔
        S (configSubspaceEquivTensor c v) = a • (configSubspaceEquivTensor c v) := by
    intro T S hm hi a; rw [← hi v]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : (⟨T v.1, hm v⟩ : configSubspace N d c) = a • v := Subtype.ext h
      rw [h', map_smul]
    · rw [← map_smul] at h
      exact congrArg Subtype.val ((configSubspaceEquivTensor c).injective h)
  rw [mem_symmSector_iff, Sl2StarRep.mem_sector_iff]
  exact and_congr
    (heig (fun u ↦ spinCasimirOp_mem_configSubspace u.2)
      (configSubspaceEquivTensor_spinCasimirOp c) _)
    (heig (fun u ↦ spinSzOp_mem_configSubspace u.2) (configSubspaceEquivTensor_spinSzOp c) _)

/-- Linear isometric equivalence between `symmSector N twoS twoM d ⊓ configSubspace N d c` and
the `(twoS, twoM)` sector of `EuclideanSpace ℂ (Fin c.unpairedCount → Fin 2)`. -/
noncomputable def symmSectorInterConfigEquivTensor (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (c : OrbitalConfig N d) :
    ↥(symmSector N twoS twoM d ⊓ configSubspace N d c) ≃ₗᵢ[ℂ]
      ↥(Sl2StarRep.sector (Sl2StarRep.spinHalfTensorSz c.unpairedCount)
        (Sl2StarRep.spinHalfTensorSp c.unpairedCount)
        (Sl2StarRep.spinHalfTensorSm c.unpairedCount) twoS twoM) where
  toFun v := ⟨configSubspaceEquivTensor c ⟨v.1, v.2.2⟩,
    (mem_symmSector_iff_configSubspaceEquivTensor ⟨v.1, v.2.2⟩).mp v.2.1⟩
  map_add' x y := Subtype.ext (map_add (configSubspaceEquivTensor c) ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩)
  map_smul' a v := Subtype.ext <| by
    change configSubspaceEquivTensor c (a • ⟨v.1, v.2.2⟩) = _; rw [map_smul]; rfl
  invFun w := ⟨((configSubspaceEquivTensor c).symm w.1).1,
    (mem_symmSector_iff_configSubspaceEquivTensor _).mpr (by simp),
    ((configSubspaceEquivTensor c).symm w.1).2⟩
  left_inv v := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val ((configSubspaceEquivTensor c).symm_apply_apply _)
  right_inv w := Subtype.ext <| by
    dsimp only; exact (configSubspaceEquivTensor c).apply_symm_apply w.1
  norm_map' v := (configSubspaceEquivTensor c).norm_map ⟨v.1, v.2.2⟩

end TensorIntertwining

section SpinConfigBasis

/-- Exact dimension of `symmSector N twoS twoM d ⊓ configSubspace N d c`. -/
theorem finrank_symmSector_inter_configSubspace (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (c : OrbitalConfig N d) :
    Module.finrank ℂ ↥(symmSector N twoS twoM d ⊓ configSubspace N d c) =
      if -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) then
        spinMultiplicity twoS c
      else 0 := by
  split_ifs with hvalid
  · rcases hvalid with ⟨hlo, hhi, hpar⟩
    rw [(symmSectorInterConfigEquivTensor N twoS twoM d c).toLinearEquiv.finrank_eq,
      ((Sl2StarRep.spinHalfTensorStarRep c.unpairedCount).raiseToTopIsometry
        twoS twoM hlo hhi hpar).toLinearEquiv.finrank_eq,
      Sl2StarRep.finrank_sector_top_spinHalfTensor, spinMultiplicity_def]
    simp only [OrbitalConfig.isSpinValid_def]
  · rw [symmSector_eq_bot_of_not_valid N twoS twoM d hvalid, bot_inf_eq, finrank_bot]

private noncomputable def configProj (N d : ℕ) (c : OrbitalConfig N d) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d where
  toFun ψ := WithLp.toLp 2 fun s ↦ if slaterConfig N d s = c then ψ s else 0
  map_add' x y := by ext s; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' a x := by ext s; simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma configProj_apply (N d : ℕ) (c : OrbitalConfig N d)
    (ψ : FermionHilbertSpace N d) (s : { s : Finset (SpinOrbital d) // s.card = N }) :
    configProj N d c ψ s = if slaterConfig N d s = c then ψ s else 0 := rfl

private lemma configProj_mem_configSubspace (N d : ℕ) (c : OrbitalConfig N d)
    (ψ : FermionHilbertSpace N d) : configProj N d c ψ ∈ configSubspace N d c :=
  mem_configSubspace_iff.mpr fun s hs ↦ by simp [configProj_apply, hs]

private lemma sum_configProj (N d : ℕ) (ψ : FermionHilbertSpace N d) :
    ∑ c : OrbitalConfig N d, configProj N d c ψ = ψ := by
  ext s; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp only [configProj_apply]
  rw [Finset.sum_eq_single (slaterConfig N d s)
    (fun _ _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma configProj_comm {N d : ℕ} (c : OrbitalConfig N d)
    {T : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d}
    (hT : ∀ c' ψ, ψ ∈ configSubspace N d c' → T ψ ∈ configSubspace N d c')
    (ψ : FermionHilbertSpace N d) : configProj N d c (T ψ) = T (configProj N d c ψ) := by
  conv_lhs => rw [← sum_configProj N d ψ, map_sum, map_sum]
  rw [Finset.sum_eq_single c]
  · ext s; rw [configProj_apply]; by_cases hs : slaterConfig N d s = c
    · simp [hs]
    · simp [hs, mem_configSubspace_iff.mp (hT c _ (configProj_mem_configSubspace N d c ψ)) s hs]
  · intro c' _ hne; ext s; rw [configProj_apply, PiLp.zero_apply]; split_ifs with hs
    · exact mem_configSubspace_iff.mp (hT c' _ (configProj_mem_configSubspace N d c' ψ)) s
        fun h ↦ hne (h.symm.trans hs)
    · rfl
  · intro h; exact absurd (Finset.mem_univ c) h

private lemma configProj_mem_symmSector {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    (c : OrbitalConfig N d) {ψ : FermionHilbertSpace N d} (hψ : ψ ∈ symmSector N twoS twoM d) :
    configProj N d c ψ ∈ symmSector N twoS twoM d := by
  rcases mem_symmSector_iff.mp hψ with ⟨hcas, hsz⟩
  refine mem_symmSector_iff.mpr ⟨?_, ?_⟩
  · rw [← configProj_comm c (fun _ _ ↦ spinCasimirOp_mem_configSubspace), hcas, map_smul]
  · rw [← configProj_comm c (fun _ _ ↦ spinSzOp_mem_configSubspace), hsz, map_smul]

/-- Every `(twoS, twoM)` symmetry sector decomposes as the supremum of its configuration
intersections `symmSector N twoS twoM d ⊓ configSubspace N d c`. -/
theorem symmSector_eq_iSup_inter_configSubspace (N twoS : ℕ) (twoM : ℤ) (d : ℕ) :
    symmSector N twoS twoM d =
      ⨆ c : OrbitalConfig N d, symmSector N twoS twoM d ⊓ configSubspace N d c := by
  refine le_antisymm (fun ψ hψ ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
  rw [← sum_configProj N d ψ]
  exact Submodule.sum_mem _ fun c _ ↦ Submodule.mem_iSup_of_mem c
    ⟨configProj_mem_symmSector c hψ, configProj_mem_configSubspace N d c ψ⟩

private noncomputable def sectorConfigBasis {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (c : OrbitalConfig N d) :
    OrthonormalBasis (Fin (spinMultiplicity twoS c)) ℂ
      ↥(symmSector N twoS twoM d ⊓ configSubspace N d c) :=
  (stdOrthonormalBasis ℂ ↥(symmSector N twoS twoM d ⊓ configSubspace N d c)).reindex
    (finCongr (by rw [finrank_symmSector_inter_configSubspace,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlo, hhi, hpar⟩ h]))

private noncomputable def spinConfigVec (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (s : SpinConfigState N twoS d) :
    ↥(symmSector N twoS twoM d) :=
  ⟨(sectorConfigBasis hlo hhi hpar s.1.1 s.2 : FermionHilbertSpace N d),
    (sectorConfigBasis hlo hhi hpar s.1.1 s.2).2.1⟩

private lemma orthonormal_spinConfigVec (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) :
    Orthonormal ℂ (spinConfigVec N twoS twoM d hlo hhi hpar) := by
  rw [orthonormal_iff_ite]; intro s₁ s₂
  by_cases hc : s₁.1 = s₂.1
  · rcases s₁ with ⟨c₁, i₁⟩; rcases s₂ with ⟨c₂, i₂⟩; dsimp only at hc; subst hc
    let b := sectorConfigBasis hlo hhi hpar c₁.1
    have hinner : ⟪spinConfigVec N twoS twoM d hlo hhi hpar ⟨c₁, i₁⟩,
        spinConfigVec N twoS twoM d hlo hhi hpar ⟨c₁, i₂⟩⟫_ℂ = ⟪b i₁, b i₂⟫_ℂ := rfl
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  · have hne : s₁.1.1 ≠ s₂.1.1 := fun h ↦ hc (Subtype.ext h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h) hc]
    exact orthogonalFamily_configSubspace N d hne
      ⟨_, (sectorConfigBasis hlo hhi hpar s₁.1.1 s₁.2).2.2⟩
      ⟨_, (sectorConfigBasis hlo hhi hpar s₂.1.1 s₂.2).2.2⟩

private lemma top_le_span_spinConfigVec (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) :
    ⊤ ≤ Submodule.span ℂ (Set.range (spinConfigVec N twoS twoM d hlo hhi hpar)) := by
  rintro ⟨ψ, hψ⟩ _
  have hzero : ∀ c : OrbitalConfig N d, ¬ c.IsSpinValid twoS → configProj N d c ψ = 0 := by
    intro c hc
    have hbot : symmSector N twoS twoM d ⊓ configSubspace N d c = ⊥ :=
      Submodule.finrank_eq_zero.mp (by
        rw [finrank_symmSector_inter_configSubspace,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlo, hhi, hpar⟩ h, spinMultiplicity_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h hc])
    exact (Submodule.eq_bot_iff _).mp hbot (configProj N d c ψ)
      ⟨configProj_mem_symmSector c hψ, configProj_mem_configSubspace N d c ψ⟩
  have hrest : ∑ c ∈ Finset.univ.filter (fun c : OrbitalConfig N d ↦ ¬ c.IsSpinValid twoS),
      configProj N d c ψ = 0 :=
    Finset.sum_eq_zero fun c hc ↦ hzero c (Finset.mem_filter.mp hc).2
  have hsum : (⟨ψ, hψ⟩ : symmSector N twoS twoM d) =
      ∑ c : { c : OrbitalConfig N d // c.IsSpinValid twoS },
        ⟨configProj N d c.1 ψ, configProj_mem_symmSector c.1 hψ⟩ := by
    apply Subtype.ext; rw [Submodule.coe_sum]; dsimp only
    conv_lhs => rw [← sum_configProj N d ψ, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : OrbitalConfig N d ↦ c.IsSpinValid twoS)]
    rw [hrest, add_zero]
    exact Finset.sum_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩) fun _ _ ↦ rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun c _ ↦ ?_
  let b := sectorConfigBasis hlo hhi hpar c.1
  let w : ↥(symmSector N twoS twoM d ⊓ configSubspace N d c.1) :=
    ⟨configProj N d c.1 ψ, configProj_mem_symmSector c.1 hψ,
      configProj_mem_configSubspace N d c.1 ψ⟩
  have hw : (⟨configProj N d c.1 ψ, configProj_mem_symmSector c.1 hψ⟩ :
      ↥(symmSector N twoS twoM d)) = ∑ idx : Fin (spinMultiplicity twoS c.1),
        b.repr w idx • spinConfigVec N twoS twoM d hlo hhi hpar ⟨c, idx⟩ := Subtype.ext <| by
    have hrep := congrArg Subtype.val (b.sum_repr w)
    rw [Submodule.coe_sum] at hrep ⊢; exact hrep.symm
  rw [hw]
  exact Submodule.sum_mem _ fun idx _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c, idx⟩, rfl⟩)

/-- Explicit orthonormal basis of `symmSector N twoS twoM d` indexed by
`SpinConfigState N twoS d`, such that each basis state for `(c, idx)` lies inside
`configSubspace N d c`. -/
noncomputable def spinConfigBasis (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    OrthonormalBasis (SpinConfigState N twoS d) ℂ ↥(symmSector N twoS twoM d) :=
  OrthonormalBasis.mk (orthonormal_spinConfigVec N twoS twoM d hlo hhi hpar)
    (top_le_span_spinConfigVec N twoS twoM d hlo hhi hpar)

/-- Each vector of `spinConfigBasis` belongs to its labeled `configSubspace`. -/
theorem spinConfigBasis_mem_configSubspace (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (s : SpinConfigState N twoS d) :
    ((spinConfigBasis N twoS twoM d hlo hhi hpar s : symmSector N twoS twoM d) :
      FermionHilbertSpace N d) ∈ configSubspace N d s.1.1 := by
  rw [spinConfigBasis, OrthonormalBasis.coe_mk]
  exact (sectorConfigBasis hlo hhi hpar s.1.1 s.2).2.2

/-- Dimension of `symmSector N twoS twoM d` equals `Fintype.card (SpinConfigState N twoS d)`. -/
theorem finrank_symmSector_eq_card_spinConfigState (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    Module.finrank ℂ ↥(symmSector N twoS twoM d) = Fintype.card (SpinConfigState N twoS d) :=
  Module.finrank_eq_card_basis (spinConfigBasis N twoS twoM d hlo hhi hpar).toBasis

/-- Dimension of `symmSector N twoS twoM d` equals `∑ c, spinMultiplicity twoS c`. -/
theorem finrank_symmSector_eq_sum_spinMultiplicity (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    Module.finrank ℂ ↥(symmSector N twoS twoM d) =
      ∑ c : OrbitalConfig N d, spinMultiplicity twoS c := by
  rw [finrank_symmSector_eq_card_spinConfigState N twoS twoM d hlo hhi hpar, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hzero : ∑ c ∈ Finset.univ.filter (fun c : OrbitalConfig N d ↦ ¬ c.IsSpinValid twoS),
      spinMultiplicity twoS c = 0 :=
    Finset.sum_eq_zero fun c hc ↦ by
      rw [spinMultiplicity_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hc).2]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : OrbitalConfig N d ↦ c.IsSpinValid twoS), hzero, add_zero]
  symm
  exact Finset.sum_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩) fun _ _ ↦ rfl

/-- Diagonal `U(d)` generator `E_{ii}` acts on `spinConfigBasis ... s` by `s.1.1.occ i`. -/
theorem uGenOp_diag_spinConfigBasis (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (i : Fin d) (s : SpinConfigState N twoS d) :
    uGenOp N d i i ((spinConfigBasis N twoS twoM d hlo hhi hpar s : symmSector N twoS twoM d) :
        FermionHilbertSpace N d) =
      (s.1.1.occ i : ℂ) •
        ((spinConfigBasis N twoS twoM d hlo hhi hpar s : symmSector N twoS twoM d) :
          FermionHilbertSpace N d) :=
  uGenOp_diag_smul_of_mem_configSubspace i
    (spinConfigBasis_mem_configSubspace N twoS twoM d hlo hhi hpar s)

/-- Diagonal Hamiltonian `∑ i, η_i E_{ii}` acts on `spinConfigBasis ... s` by
`∑ i, η_i * s.1.1.occVec i`. -/
theorem sum_uGenOp_diag_spinConfigBasis (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (η : Fin d → ℝ) (s : SpinConfigState N twoS d) :
    (∑ i : Fin d, (η i : ℂ) • uGenOp N d i i)
        ((spinConfigBasis N twoS twoM d hlo hhi hpar s : symmSector N twoS twoM d) :
          FermionHilbertSpace N d) =
      ((∑ i : Fin d, η i * s.1.1.occVec i : ℝ) : ℂ) •
        ((spinConfigBasis N twoS twoM d hlo hhi hpar s : symmSector N twoS twoM d) :
          FermionHilbertSpace N d) :=
  sum_uGenOp_diag_smul_of_mem_configSubspace η
    (spinConfigBasis_mem_configSubspace N twoS twoM d hlo hhi hpar s)

/-- Diagonal expectation value `⟪b s, E_{ii} (b s)⟫ = s.1.1.occ i` on `spinConfigBasis`. -/
theorem inner_spinConfigBasis_uGenOp_diag (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (i : Fin d) (s : SpinConfigState N twoS d) :
    ⟪((spinConfigBasis N twoS twoM d hlo hhi hpar s : symmSector N twoS twoM d) :
        FermionHilbertSpace N d),
      uGenOp N d i i ((spinConfigBasis N twoS twoM d hlo hhi hpar s : symmSector N twoS twoM d) :
        FermionHilbertSpace N d)⟫_ℂ = (s.1.1.occ i : ℂ) := by
  let b := spinConfigBasis N twoS twoM d hlo hhi hpar
  rw [uGenOp_diag_spinConfigBasis, inner_smul_right]
  change _ * ⟪b s, b s⟫_ℂ = _; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 s]

/-- Diagonal energy expectation `⟪b s, (∑ i, η_i E_{ii}) (b s)⟫ = ∑ i, η_i * s.1.1.occVec i`. -/
theorem inner_spinConfigBasis_sum_uGenOp_diag (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (η : Fin d → ℝ) (s : SpinConfigState N twoS d) :
    ⟪((spinConfigBasis N twoS twoM d hlo hhi hpar s : symmSector N twoS twoM d) :
        FermionHilbertSpace N d),
      (∑ i : Fin d, (η i : ℂ) • uGenOp N d i i)
        ((spinConfigBasis N twoS twoM d hlo hhi hpar s : symmSector N twoS twoM d) :
          FermionHilbertSpace N d)⟫_ℂ = ((∑ i : Fin d, η i * s.1.1.occVec i : ℝ) : ℂ) := by
  let b := spinConfigBasis N twoS twoM d hlo hhi hpar
  rw [sum_uGenOp_diag_spinConfigBasis, inner_smul_right]
  change _ * ⟪b s, b s⟫_ℂ = _; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 s]

end SpinConfigBasis

section HighestWeightUniqueness

/-- Explicit Slater index set of `|1α, 1β, ..., Kα, Kβ, (K+1)α, ..., Jα⟩`. -/
def highestWeightSlaterSet (N twoS d : ℕ) (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) : { s : Finset (SpinOrbital d) // s.card = N } :=
  configSlater (highestWeightConfig N twoS d hle heven hd) (fun _ ↦ 0)

/-- Explicit highest-weight Slater determinant `|Λ_{S, S}⟩`. -/
noncomputable def highestWeightSlater (N twoS d : ℕ) (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) : FermionHilbertSpace N d :=
  EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ
    (highestWeightSlaterSet N twoS d hle heven hd)

/-- Membership characterization for `highestWeightSlaterSet`. -/
theorem mem_highestWeightSlaterSet_iff (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) (i : Fin d) (τ : Fin 2) :
    toLex (i, τ) ∈ (highestWeightSlaterSet N twoS d hle heven hd).1 ↔
      i.1 < (N - twoS) / 2 ∨ (i.1 < (N + twoS) / 2 ∧ τ = 0) := by
  rw [highestWeightSlaterSet, mem_configSlater_iff, highestWeightConfig_occ]
  constructor
  · rintro (h2 | ⟨k, hk, hτ⟩)
    · by_cases hK : i.1 < (N - twoS) / 2; · exact Or.inl hK
      by_cases hJ : i.1 < (N + twoS) / 2 <;> simp [hK, hJ] at h2
    · have h1 := uOrbEnum_occ (highestWeightConfig N twoS d hle heven hd) k
      rw [highestWeightConfig_occ, hk] at h1
      by_cases hK : i.1 < (N - twoS) / 2; · simp [hK] at h1
      by_cases hJ : i.1 < (N + twoS) / 2; · exact Or.inr ⟨hJ, hτ⟩
      simp [hK, hJ] at h1
  · rintro (hK | ⟨hJ, rfl⟩)
    · exact Or.inl (ite_eq_left_iff.mpr fun h ↦ absurd hK h)
    · by_cases hK : i.1 < (N - twoS) / 2
      · exact Or.inl (ite_eq_left_iff.mpr fun h ↦ absurd hK h)
      · have hocc : (highestWeightConfig N twoS d hle heven hd).occ i = 1 := by
          rw [highestWeightConfig_occ, ite_eq_right_iff.mpr fun h ↦ absurd h hK,
            ite_eq_left_iff.mpr fun h ↦ absurd hJ h]
        exact Or.inr ⟨uOrbIdx _ i hocc, uOrbEnum_uOrbIdx _ i hocc, rfl⟩

/-- `highestWeightSlater` lies in `configSubspace N d (highestWeightConfig ...)`. -/
theorem highestWeightSlater_mem_configSubspace (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    highestWeightSlater N twoS d hle heven hd ∈
      configSubspace N d (highestWeightConfig N twoS d hle heven hd) :=
  basisFun_mem_configSubspace (slaterConfig_configSlater _ _)

private lemma configSubspaceEquivTensor_highestWeightSlater (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    configSubspaceEquivTensor (highestWeightConfig N twoS d hle heven hd)
        ⟨highestWeightSlater N twoS d hle heven hd,
          highestWeightSlater_mem_configSubspace N twoS d hle heven hd⟩ =
      EuclideanSpace.basisFun _ ℂ (fun _ ↦ 0) := by
  let c₀ := highestWeightConfig N twoS d hle heven hd
  ext σ; rw [configSubspaceEquivTensor_apply, basisFun_apply_ite]
  change EuclideanSpace.basisFun _ ℂ (highestWeightSlaterSet N twoS d hle heven hd)
      (configSlater c₀ σ) = _
  rw [basisFun_apply_ite, highestWeightSlaterSet]
  refine if_congr ⟨fun h ↦ configSlater_injective c₀ h, fun h ↦ congrArg (configSlater c₀) h⟩
    rfl rfl

/-- `highestWeightSlater` is annihilated by `spinSpOp N d`. -/
theorem highestWeightSlater_spinSpOp (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    spinSpOp N d (highestWeightSlater N twoS d hle heven hd) = 0 := by
  let c₀ := highestWeightConfig N twoS d hle heven hd
  let v : configSubspace N d c₀ :=
    ⟨_, highestWeightSlater_mem_configSubspace N twoS d hle heven hd⟩
  have hzero : configSubspaceEquivTensor c₀
      ⟨spinSpOp N d v.1, spinSpOp_mem_configSubspace v.2⟩ = 0 := by
    rw [configSubspaceEquivTensor_spinSpOp, configSubspaceEquivTensor_highestWeightSlater]
    ext σ; rw [Sl2StarRep.spinHalfTensorSp_apply, PiLp.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      split_ifs with h0
      · rw [basisFun_apply_ite, ite_eq_right_iff.mpr fun h ↦ by simpa using congrFun h k]
      · rfl
  exact congrArg Subtype.val ((LinearIsometryEquiv.map_eq_zero_iff _).mp hzero)

/-- `highestWeightSlater` has doubled `spinSzOp`-weight `twoS`. -/
theorem highestWeightSlater_two_smul_spinSzOp (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    (2 : ℂ) • spinSzOp N d (highestWeightSlater N twoS d hle heven hd) =
      (twoS : ℂ) • highestWeightSlater N twoS d hle heven hd := by
  let c₀ := highestWeightConfig N twoS d hle heven hd
  let v : configSubspace N d c₀ :=
    ⟨_, highestWeightSlater_mem_configSubspace N twoS d hle heven hd⟩
  have hwt : (2 : ℂ) * ((Sl2StarRep.spinHalfSzWeight c₀.unpairedCount (fun _ ↦ 0) : ℝ) : ℂ) =
      (twoS : ℂ) := by
    rw [Sl2StarRep.spinHalfSzWeight_apply]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [highestWeightConfig_unpairedCount]; push_cast; ring
  have heq : configSubspaceEquivTensor c₀
      ((2 : ℂ) • ⟨spinSzOp N d v.1, spinSzOp_mem_configSubspace v.2⟩) =
      configSubspaceEquivTensor c₀ ((twoS : ℂ) • v) := by
    rw [map_smul, map_smul, configSubspaceEquivTensor_spinSzOp,
      configSubspaceEquivTensor_highestWeightSlater]
    ext σ; simp only [PiLp.smul_apply, Sl2StarRep.spinHalfTensorSz_apply, smul_eq_mul,
      basisFun_apply_ite]
    split_ifs with h
    · subst h; rw [mul_one, mul_one, hwt]
    · simp
  exact congrArg Subtype.val ((configSubspaceEquivTensor c₀).injective heq)

/-- `highestWeightSlater` lies in the top symmetry sector `symmSector N twoS (twoS : ℤ) d`. -/
theorem highestWeightSlater_mem_symmSector (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    highestWeightSlater N twoS d hle heven hd ∈ symmSector N twoS (twoS : ℤ) d :=
  (isSl2StarRep_fermionSpin N d).mem_sector_top_iff_sp_eq_zero.mpr
    ⟨highestWeightSlater_spinSpOp N twoS d hle heven hd,
     highestWeightSlater_two_smul_spinSzOp N twoS d hle heven hd⟩

/-- `highestWeightSlater` is annihilated by positive `U(d)` root operators `E_{ij}` (`j < i`). -/
theorem highestWeightSlater_annihilated_uGenOp (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) (j i : Fin d) (hji : j < i) :
    uGenOp N d i j (highestWeightSlater N twoS d hle heven hd) = 0 := by
  have hterm (τ : Fin 2) :
      oneBodyFermionOp N d (toLex (j, τ)) (toLex (i, τ))
        (highestWeightSlater N twoS d hle heven hd) = 0 := by
    rw [highestWeightSlater, oneBodyFermionOp_basisFun]
    split_ifs with hi hj <;> try rfl
    exfalso; apply hj
    refine Finset.mem_erase.mpr ⟨fun h ↦ hji.ne (Prod.mk.inj (toLex_inj.mp h)).1, ?_⟩
    rw [mem_highestWeightSlaterSet_iff] at hi ⊢
    rcases fin2_eq_zero_or_one τ with rfl | rfl <;> rcases hi with hK | ⟨hJ, hτ⟩
    · exact Or.inl (lt_trans hji hK)
    · exact Or.inr ⟨lt_trans hji hJ, rfl⟩
    · exact Or.inl (lt_trans hji hK)
    · exact absurd hτ (by decide)
  rw [uGenOp_def, LinearMap.add_apply, hterm 0, hterm 1, add_zero]

/-- The highest-weight intersection `symmSector N twoS (twoS : ℤ) d ⊓ configSubspace N d c₀`
has dimension `1`. -/
theorem finrank_symmSector_top_inter_highestWeightConfig (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    Module.finrank ℂ ↥(symmSector N twoS (twoS : ℤ) d ⊓
        configSubspace N d (highestWeightConfig N twoS d hle heven hd)) = 1 := by
  rw [finrank_symmSector_inter_configSubspace,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, le_rfl, by simp⟩ h,
    spinMultiplicity_highestWeightConfig_eq_one]

private lemma slaterConfig_move_eq {N d : ℕ} (s : { s : Finset (SpinOrbital d) // s.card = N })
    {j i : Fin d} (hji : j < i) (σ₁ σ₂ : Fin 2)
    (hp₁ : toLex (j, σ₁) ∈ s.1) (hq₁ : toLex (i, σ₁) ∉ s.1.erase (toLex (j, σ₁)))
    (hp₂ : toLex (j, σ₂) ∈ s.1) (hq₂ : toLex (i, σ₂) ∉ s.1.erase (toLex (j, σ₂))) :
    slaterConfig N d ⟨insert (toLex (i, σ₁)) (s.1.erase (toLex (j, σ₁))), by
        rw [Finset.card_insert_of_notMem hq₁, Finset.card_erase_add_one hp₁, s.2]⟩ =
      slaterConfig N d ⟨insert (toLex (i, σ₂)) (s.1.erase (toLex (j, σ₂))), by
        rw [Finset.card_insert_of_notMem hq₂, Finset.card_erase_add_one hp₂, s.2]⟩ := by
  have hocc : ∀ (σ : Fin 2) (hp : toLex (j, σ) ∈ s.1)
      (hq : toLex (i, σ) ∉ s.1.erase (toLex (j, σ))) (r : Fin d),
      orbitalCount r (insert (toLex (i, σ)) (s.1.erase (toLex (j, σ)))) =
        if r = i then orbitalCount i s.1 + 1 else
          if r = j then orbitalCount j s.1 - 1 else orbitalCount r s.1 := fun σ hp hq r ↦ by
    have hqi : toLex (i, σ) ∉ s.1 := fun h ↦
      hq (Finset.mem_erase.mpr ⟨fun heq ↦ hji.ne (Prod.mk.inj (toLex_inj.mp heq)).1.symm, h⟩)
    by_cases hri : r = i
    · subst hri; simp only [↓reduceIte, orbitalCount_eq_ite]
      rcases fin2_eq_zero_or_one σ with rfl | rfl <;>
        simp [hji.ne', hqi, Finset.mem_insert, Finset.mem_erase, add_comm]
    · by_cases hrj : r = j
      · subst hrj; simp only [hri, ↓reduceIte, orbitalCount_eq_ite]
        rcases fin2_eq_zero_or_one σ with rfl | rfl <;>
          simp [hji.ne, hp, Finset.mem_insert, Finset.mem_erase]
      · simp only [hri, hrj, ↓reduceIte, orbitalCount_eq_ite, Finset.mem_insert, Finset.mem_erase]
        simp [hri, hrj]
  exact OrbitalConfig.occ_injective (funext fun r ↦ by
    rw [slaterConfig_occ, slaterConfig_occ, hocc σ₁ hp₁ hq₁ r, hocc σ₂ hp₂ hq₂ r])

private lemma oneBody_eq_zero_of_not_active {N d : ℕ} (p q : SpinOrbital d)
    (f : FermionHilbertSpace N d) (s : { s : Finset (SpinOrbital d) // s.card = N })
    (h : ¬ (p ∈ s.1 ∧ q ∉ s.1.erase p)) :
    oneBodyFermionOp N d p q f s = 0 := by
  rw [oneBodyFermionOp_apply]
  by_cases hp : p ∈ s.1
  · simp [hp, not_not.mp fun hn ↦ h ⟨hp, hn⟩]
  · simp [hp]

private lemma oneBody_configProj_of_active {N d : ℕ} (c : OrbitalConfig N d)
    (ψ : FermionHilbertSpace N d) (p q : SpinOrbital d)
    (s : { s : Finset (SpinOrbital d) // s.card = N })
    (hp : p ∈ s.1) (hq : q ∉ s.1.erase p) :
    oneBodyFermionOp N d p q (configProj N d c ψ) s =
      if slaterConfig N d ⟨insert q (s.1.erase p), by
          rw [Finset.card_insert_of_notMem hq, Finset.card_erase_add_one hp, s.2]⟩ = c then
        oneBodyFermionOp N d p q ψ s
      else 0 := by
  simp only [oneBodyFermionOp_apply, hp, hq, ↓reduceDIte, configProj_apply]
  split_ifs <;> simp

private lemma uGenOp_lower_configProj_eq_zero {N d : ℕ} {ψ : FermionHilbertSpace N d}
    (hu : ∀ j i : Fin d, j < i → uGenOp N d i j ψ = 0)
    (c : OrbitalConfig N d) (j i : Fin d) (hji : j < i) :
    uGenOp N d i j (configProj N d c ψ) = 0 := by
  ext s
  have hfull := congrArg (fun x : FermionHilbertSpace N d ↦ x s) (hu j i hji)
  rw [PiLp.zero_apply, uGenOp_def, LinearMap.add_apply, PiLp.add_apply] at hfull ⊢
  by_cases ha0 :
      toLex (j, (0 : Fin 2)) ∈ s.1 ∧ toLex (i, (0 : Fin 2)) ∉ s.1.erase (toLex (j, 0))
  · rw [oneBody_configProj_of_active c ψ _ _ s ha0.1 ha0.2]
    by_cases ha1 :
        toLex (j, (1 : Fin 2)) ∈ s.1 ∧ toLex (i, (1 : Fin 2)) ∉ s.1.erase (toLex (j, 1))
    · rw [oneBody_configProj_of_active c ψ _ _ s ha1.1 ha1.2,
        slaterConfig_move_eq s hji 1 0 ha1.1 ha1.2 ha0.1 ha0.2]
      split_ifs <;> first | exact hfull | simp
    · rw [oneBody_eq_zero_of_not_active _ _ _ s ha1, add_zero] at hfull ⊢
      split_ifs <;> first | exact hfull | rfl
  · rw [oneBody_eq_zero_of_not_active _ _ _ s ha0, zero_add] at hfull ⊢
    by_cases ha1 :
        toLex (j, (1 : Fin 2)) ∈ s.1 ∧ toLex (i, (1 : Fin 2)) ∉ s.1.erase (toLex (j, 1))
    · rw [oneBody_configProj_of_active c ψ _ _ s ha1.1 ha1.2]
      split_ifs <;> first | exact hfull | rfl
    · rw [oneBody_eq_zero_of_not_active _ _ _ s ha1]

private lemma occ_antitone_of_annihilated_uGenOp {N d : ℕ} {c : OrbitalConfig N d}
    {ψ : FermionHilbertSpace N d} (hψ_mem : ψ ∈ configSubspace N d c) (hψ0 : ψ ≠ 0)
    (hu : ∀ j i : Fin d, j < i → uGenOp N d i j ψ = 0) : Antitone c.occ := by
  intro j i hij; rcases eq_or_lt_of_le hij with rfl | hji
  · exact le_rfl
  · have hcomm := LinearMap.congr_fun (uGenOp_comp_sub_comm N d i j j i) ψ
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, ↓reduceIte, hu j i hji, map_zero,
      sub_zero] at hcomm
    have hdiag : uGenOp N d i j (uGenOp N d j i ψ) = ((c.occ j : ℂ) - (c.occ i : ℂ)) • ψ := by
      rw [hcomm, uGenOp_diag_smul_of_mem_configSubspace j hψ_mem,
        uGenOp_diag_smul_of_mem_configSubspace i hψ_mem, sub_smul]
    have hinner : ((‖uGenOp N d j i ψ‖ ^ 2 : ℝ) : ℂ) =
        (((c.occ j : ℝ) - (c.occ i : ℝ)) * ‖ψ‖ ^ 2 : ℝ) := by
      calc ((‖uGenOp N d j i ψ‖ ^ 2 : ℝ) : ℂ)
          = ⟪uGenOp N d j i ψ, uGenOp N d j i ψ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪ψ, uGenOp N d i j (uGenOp N d j i ψ)⟫_ℂ := inner_uGenOp_eq N d j i ψ _
        _ = (((c.occ j : ℝ) - (c.occ i : ℝ)) * ‖ψ‖ ^ 2 : ℝ) := by
            rw [hdiag, inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; simp
    have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ0)
    have hle : (0 : ℝ) ≤ ((c.occ j : ℝ) - (c.occ i : ℝ)) * ‖ψ‖ ^ 2 := by
      rw [← Complex.ofReal_injective hinner]; exact sq_nonneg _
    exact Nat.cast_le.mp (sub_nonneg.mp (nonneg_of_mul_nonneg_left hle hpos))

private lemma filter_lt_one_eq_filter_lt_zero {d : ℕ} (s : Finset (SpinOrbital d)) (r : Fin d) :
    s.filter (fun x ↦ x < toLex (r, (1 : Fin 2))) =
      if toLex (r, (0 : Fin 2)) ∈ s then
        insert (toLex (r, (0 : Fin 2))) (s.filter (fun x ↦ x < toLex (r, (0 : Fin 2))))
      else s.filter (fun x ↦ x < toLex (r, (0 : Fin 2))) := by
  split_ifs with hr0 <;> ext x <;> simp only [Finset.mem_filter, Finset.mem_insert]
  · constructor
    · rintro ⟨hxs, hlt⟩
      rcases (lt_toLex_iff x r 1).mp hlt with hx1 | ⟨hx1, hx2⟩
      · exact Or.inr ⟨hxs, (lt_toLex_iff x r 0).mpr (Or.inl hx1)⟩
      · have hx0 : (ofLex x).2 = 0 := by omega
        exact Or.inl (by have hp : ofLex x = (r, 0) := Prod.ext hx1 hx0; rw [← toLex_ofLex x, hp])
    · rintro (rfl | ⟨hxs, hlt⟩)
      · exact ⟨hr0, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Fin.zero_lt_one⟩)⟩
      · exact ⟨hxs, hlt.trans (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Fin.zero_lt_one⟩))⟩
  · refine ⟨fun ⟨hxs, hlt⟩ ↦ ⟨hxs, ?_⟩, fun ⟨hxs, hlt⟩ ↦
      ⟨hxs, hlt.trans (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Fin.zero_lt_one⟩))⟩⟩
    rcases (lt_toLex_iff x r 1).mp hlt with hx1 | ⟨hx1, hx2⟩
    · exact (lt_toLex_iff x r 0).mpr (Or.inl hx1)
    · have hx0 : (ofLex x).2 = 0 := by omega
      have hp : ofLex x = (r, 0) := Prod.ext hx1 hx0
      exact absurd ((by rw [← toLex_ofLex x, hp] : x = toLex (r, 0)) ▸ hxs) hr0

private lemma tensor_swap_of_zero_one {N d : ℕ} {c : OrbitalConfig N d}
    {ψ : FermionHilbertSpace N d} (hψ_mem : ψ ∈ configSubspace N d c)
    (hu : ∀ j i : Fin d, j < i → uGenOp N d i j ψ = 0)
    {k₁ k₂ : Fin c.unpairedCount} (hlt : k₁ < k₂)
    {σ : Fin c.unpairedCount → Fin 2} (h1 : σ k₁ = 0) (h2 : σ k₂ = 1) :
    configSubspaceEquivTensor c ⟨ψ, hψ_mem⟩ (σ ∘ Equiv.swap k₁ k₂) =
      configSubspaceEquivTensor c ⟨ψ, hψ_mem⟩ σ := by
  let j := (uOrbEnum c k₁).1; let i := (uOrbEnum c k₂).1
  have hji : j < i := (uOrbEnum c).strictMono hlt
  let t : Finset (SpinOrbital d) :=
    insert (toLex (j, (1 : Fin 2))) ((configSlater c σ).1.erase (toLex (i, (1 : Fin 2))))
  have hi1_mem : toLex (i, (1 : Fin 2)) ∈ (configSlater c σ).1 :=
    (mem_configSlater_of_occ_eq_one c σ k₂ 1).mpr h2.symm
  have hj1_nmem :
      toLex (j, (1 : Fin 2)) ∉ (configSlater c σ).1.erase (toLex (i, (1 : Fin 2))) := fun h ↦ by
    have := (mem_configSlater_of_occ_eq_one c σ k₁ 1).mp (Finset.mem_of_mem_erase h); omega
  let ts : { s : Finset (SpinOrbital d) // s.card = N } := ⟨t, by
    rw [Finset.card_insert_of_notMem hj1_nmem, Finset.card_erase_add_one hi1_mem,
      (configSlater c σ).2]⟩
  have hts_zero : uGenOp N d i j ψ ts = 0 := by rw [hu j i hji]; rfl
  have hj0_mem : toLex (j, (0 : Fin 2)) ∈ ts.1 := Finset.mem_insert_of_mem <|
    Finset.mem_erase.mpr ⟨fun h ↦ hji.ne (Prod.mk.inj (toLex_inj.mp h)).1,
      (mem_configSlater_of_occ_eq_one c σ k₁ 0).mpr h1.symm⟩
  have hj1_mem : toLex (j, (1 : Fin 2)) ∈ ts.1 := Finset.mem_insert_self _ _
  have hi_nmem : ∀ τ : Fin 2, toLex (i, τ) ∉ ts.1 := fun τ hmem ↦ by
    rcases Finset.mem_insert.mp hmem with heq | hmem'
    · exact hji.ne (Prod.mk.inj (toLex_inj.mp heq)).1.symm
    · rcases fin2_eq_zero_or_one τ with rfl | rfl
      · have := (mem_configSlater_of_occ_eq_one c σ k₂ 0).mp (Finset.mem_of_mem_erase hmem')
        omega
      · exact Finset.notMem_erase _ _ hmem'
  have hq0 : toLex (i, (0 : Fin 2)) ∉ ts.1.erase (toLex (j, 0)) :=
    fun h ↦ hi_nmem 0 (Finset.mem_of_mem_erase h)
  have hq1 : toLex (i, (1 : Fin 2)) ∉ ts.1.erase (toLex (j, 1)) :=
    fun h ↦ hi_nmem 1 (Finset.mem_of_mem_erase h)
  have hcard0 : (ts.1.filter (fun x ↦ x < toLex (j, (0 : Fin 2)))).card + 1 =
      (ts.1.filter (fun x ↦ x < toLex (j, (1 : Fin 2)))).card := by
    rw [filter_lt_one_eq_filter_lt_zero, ite_eq_left_iff.mpr fun h ↦ absurd hj0_mem h,
      Finset.card_insert_of_notMem (by simp)]
  have hcard_i : ((ts.1.erase (toLex (j, (0 : Fin 2)))).filter (fun x ↦ x < toLex (i, 0))).card =
      ((ts.1.erase (toLex (j, (1 : Fin 2)))).filter (fun x ↦ x < toLex (i, 1))).card := by
    have hel (τ : Fin 2) (hm : toLex (j, τ) ∈ ts.1) :
        ((ts.1.erase (toLex (j, τ))).filter (fun x ↦ x < toLex (i, τ))).card + 1 =
          (ts.1.filter (fun x ↦ x < toLex (i, τ))).card := by
      rw [Finset.filter_erase]
      exact Finset.card_erase_add_one
        (Finset.mem_filter.mpr ⟨hm, Prod.Lex.toLex_lt_toLex.mpr (Or.inl hji)⟩)
    have hel0 := hel 0 hj0_mem; have hel1 := hel 1 hj1_mem
    rw [filter_lt_one_eq_filter_lt_zero ts.1 i, ite_eq_right_iff.mpr fun h ↦ absurd h (hi_nmem 0)]
      at hel1; omega
  have hset0 : (⟨insert (toLex (i, (0 : Fin 2))) (ts.1.erase (toLex (j, (0 : Fin 2)))), by
      rw [Finset.card_insert_of_notMem hq0, Finset.card_erase_add_one hj0_mem, ts.2]⟩ :
        { s : Finset (SpinOrbital d) // s.card = N }) =
      configSlater c (σ ∘ Equiv.swap k₁ k₂) := by
    ext p; obtain ⟨⟨r, τ⟩, rfl⟩ : ∃ q : Fin d × Fin 2, toLex q = p := ⟨ofLex p, toLex_ofLex p⟩
    change toLex (r, τ) ∈ insert _ _ ↔ _
    rcases eq_or_ne r j with rfl | hrj
    · rw [mem_configSlater_of_occ_eq_one, Function.comp_apply, Equiv.swap_apply_left, h2]
      simp only [Finset.mem_insert, Finset.mem_erase, toLex_inj, Prod.mk.injEq, hji.ne, false_and,
        false_or]
      rcases fin2_eq_zero_or_one τ with rfl | rfl <;> simp [hj1_mem]
    · rcases eq_or_ne r i with rfl | hri
      · rw [mem_configSlater_of_occ_eq_one, Function.comp_apply, Equiv.swap_apply_right, h1]
        simp only [Finset.mem_insert, Finset.mem_erase, toLex_inj, Prod.mk.injEq, true_and]
        exact ⟨fun h ↦ h.elim (fun h ↦ h ▸ rfl) fun ⟨_, h⟩ ↦ absurd h (hi_nmem τ),
          fun h ↦ Or.inl h⟩
      · simp only [Finset.mem_insert, Finset.mem_erase, toLex_inj, Prod.mk.injEq, hri, hrj,
          false_and, false_or, ne_eq, not_false_eq_true, true_and]
        change toLex (r, τ) ∈ t ↔ _
        simp only [t, Finset.mem_insert, Finset.mem_erase, toLex_inj, Prod.mk.injEq, hrj, hri,
          false_and, false_or, ne_eq, not_false_eq_true, true_and, mem_configSlater_iff]
        refine or_congr_right (exists_congr fun k' ↦ and_congr_right fun hk' ↦ ?_)
        simp [Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hrj (hk'.symm.trans (congrArg (fun x ↦ (uOrbEnum c x).1) h)))
          (fun h ↦ hri (hk'.symm.trans (congrArg (fun x ↦ (uOrbEnum c x).1) h)))]
  have hset1 : (⟨insert (toLex (i, (1 : Fin 2))) (ts.1.erase (toLex (j, (1 : Fin 2)))), by
      rw [Finset.card_insert_of_notMem hq1, Finset.card_erase_add_one hj1_mem, ts.2]⟩ :
        { s : Finset (SpinOrbital d) // s.card = N }) = configSlater c σ := Subtype.ext (by
    change insert (toLex (i, (1 : Fin 2))) (t.erase (toLex (j, (1 : Fin 2)))) = _
    rw [Finset.erase_insert hj1_nmem, Finset.insert_erase hi1_mem])
  rw [uGenOp_def, LinearMap.add_apply, PiLp.add_apply, oneBodyFermionOp_apply,
    oneBodyFermionOp_apply] at hts_zero
  simp only [hj0_mem, hq0, hj1_mem, hq1, ↓reduceDIte, hset0, hset1] at hts_zero
  rw [← hcard0, hcard_i] at hts_zero
  set b := ((ts.1.erase (toLex (j, (1 : Fin 2)))).filter
    (fun x ↦ x < toLex (i, (1 : Fin 2)))).card
  set a := (ts.1.filter (fun x ↦ x < toLex (j, (0 : Fin 2)))).card
  have hsign : (-1 : ℂ) ^ a * (-1 : ℂ) ^ b ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hfactor : ((-1 : ℂ) ^ a * (-1 : ℂ) ^ b) *
      (ψ (configSlater c (σ ∘ Equiv.swap k₁ k₂)) - ψ (configSlater c σ)) = 0 := by
    calc _ = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b * ψ (configSlater c (σ ∘ Equiv.swap k₁ k₂)) +
          (-1 : ℂ) ^ (a + 1) * (-1 : ℂ) ^ b * ψ (configSlater c σ) := by rw [pow_succ]; ring
      _ = 0 := hts_zero
  simpa [configSubspaceEquivTensor_apply, sub_eq_zero] using
    (mul_eq_zero.mp hfactor).resolve_left hsign

private lemma tensor_swap_invariant_of_annihilated_uGenOp {N d : ℕ} {c : OrbitalConfig N d}
    {ψ : FermionHilbertSpace N d} (hψ_mem : ψ ∈ configSubspace N d c)
    (hu : ∀ j i : Fin d, j < i → uGenOp N d i j ψ = 0)
    (k₁ k₂ : Fin c.unpairedCount) (σ : Fin c.unpairedCount → Fin 2) :
    configSubspaceEquivTensor c ⟨ψ, hψ_mem⟩ (σ ∘ Equiv.swap k₁ k₂) =
      configSubspaceEquivTensor c ⟨ψ, hψ_mem⟩ σ := by
  have hconst : ∀ {a b : Fin c.unpairedCount} {τ : Fin c.unpairedCount → Fin 2},
      τ a = τ b → τ ∘ Equiv.swap a b = τ := fun {a b τ} hab ↦ funext fun k ↦ by
    by_cases ha : k = a; · simp [ha, hab]
    by_cases hb : k = b; · simp [hb, hab]
    exact congrArg τ (Equiv.swap_apply_of_ne_of_ne ha hb)
  have hlt_case : ∀ {a b : Fin c.unpairedCount} (hab : a < b) (τ : Fin c.unpairedCount → Fin 2),
      configSubspaceEquivTensor c ⟨ψ, hψ_mem⟩ (τ ∘ Equiv.swap a b) =
        configSubspaceEquivTensor c ⟨ψ, hψ_mem⟩ τ := fun {a b} hab τ ↦ by
    rcases fin2_eq_zero_or_one (τ a) with h1 | h1 <;>
      rcases fin2_eq_zero_or_one (τ b) with h2 | h2
    · rw [hconst (h1.trans h2.symm)]
    · exact tensor_swap_of_zero_one hψ_mem hu hab h1 h2
    · have hinv := tensor_swap_of_zero_one hψ_mem hu hab
        (σ := τ ∘ Equiv.swap a b) (by simp [h2]) (by simp [h1])
      have hid : (τ ∘ Equiv.swap a b) ∘ Equiv.swap a b = τ := funext fun k ↦ by simp
      rw [hid] at hinv; exact hinv.symm
    · rw [hconst (h1.trans h2.symm)]
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hlt_case hlt σ
  · simp
  · rw [Equiv.swap_comm]; exact hlt_case hgt σ

private def spinCountDown {n : ℕ} (σ : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ σ k = 1).card

private lemma two_mul_spinHalfSzWeight_eq {n : ℕ} (σ : Fin n → Fin 2) :
    2 * Sl2StarRep.spinHalfSzWeight n σ = ((n : ℤ) - 2 * (spinCountDown σ : ℤ) : ℤ) := by
  have hterm : ∀ i : Fin n,
      (if σ i = 0 then (1 : ℝ) else -1) = 1 - 2 * (if σ i = 1 then (1 : ℝ) else 0) := fun i ↦ by
    rcases fin2_eq_zero_or_one (σ i) with hi | hi <;> simp [hi]; norm_num
  have hsum : 2 * Sl2StarRep.spinHalfSzWeight n σ =
      ∑ i : Fin n, (if σ i = 0 then (1 : ℝ) else -1) := by
    rw [Sl2StarRep.spinHalfSzWeight_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hsum]; simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, spinCountDown]
  push_cast; ring

private lemma card_filter_lt_fin {d m : ℕ} (hm : m ≤ d) :
    (Finset.univ.filter fun k : Fin d ↦ k.1 < m).card = m := by
  have hfilt : (Finset.univ.filter fun k : Fin d ↦ k.1 < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hkm ↦ ⟨⟨k.1, hkm⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hfilt, Finset.card_map, Finset.card_fin]

private lemma tensor_eq_zero_of_swap_invariant_of_top_sector {n twoS : ℕ} (hlt : twoS < n)
    (heven : Even (n - twoS)) (w : EuclideanSpace ℂ (Fin n → Fin 2))
    (hw : w ∈ Sl2StarRep.sector (Sl2StarRep.spinHalfTensorSz n)
      (Sl2StarRep.spinHalfTensorSp n) (Sl2StarRep.spinHalfTensorSm n) twoS (twoS : ℤ))
    (hswap : ∀ (k₁ k₂ : Fin n) (σ : Fin n → Fin 2), w (σ ∘ Equiv.swap k₁ k₂) = w σ) :
    w = 0 := by
  have hperm : ∀ (π : Equiv.Perm (Fin n)) (σ : Fin n → Fin 2), w (σ ∘ π) = w σ := fun π ↦
    Equiv.Perm.swap_induction_on π (fun _ ↦ rfl) fun _ a b _ ih σ ↦
      (ih (σ ∘ Equiv.swap a b)).trans (hswap a b σ)
  have hcd : ∀ σ₁ σ₂ : Fin n → Fin 2, spinCountDown σ₁ = spinCountDown σ₂ → w σ₁ = w σ₂ := by
    intro σ₁ σ₂ hcount
    have hc1 :
        Fintype.card { k : Fin n // σ₂ k = 1 } = Fintype.card { k : Fin n // σ₁ k = 1 } := by
      simpa only [Fintype.card_subtype, spinCountDown] using hcount.symm
    have hc0 : Fintype.card { k : Fin n // ¬ σ₂ k = 1 } =
        Fintype.card { k : Fin n // ¬ σ₁ k = 1 } := by
      simp only [Fintype.card_subtype_compl]
      have := hc1; simp only [Fintype.card_subtype] at this; omega
    let e₁ := Fintype.equivOfCardEq hc1; let e₀ := Fintype.equivOfCardEq hc0
    let π : Equiv.Perm (Fin n) :=
      ((Equiv.sumCompl (fun k : Fin n ↦ σ₂ k = 1)).symm.trans (Equiv.sumCongr e₁ e₀)).trans
        (Equiv.sumCompl (fun k : Fin n ↦ σ₁ k = 1))
    have hcomp : σ₁ ∘ π = σ₂ := funext fun k ↦ by
      by_cases hk : σ₂ k = 1
      · have hπ : π k = (e₁ ⟨k, hk⟩).1 := by simp [π, Equiv.sumCompl_symm_apply_of_pos, hk]
        rw [Function.comp_apply, hπ, (e₁ ⟨k, hk⟩).2, hk]
      · have hπ : π k = (e₀ ⟨k, hk⟩).1 := by simp [π, Equiv.sumCompl_symm_apply_of_neg, hk]
        rw [Function.comp_apply, (fin2_eq_zero_or_one (σ₁ (π k))).resolve_right
          (by rw [hπ]; exact (e₀ ⟨k, hk⟩).2), (fin2_eq_zero_or_one (σ₂ k)).resolve_right hk]
    rw [← hcomp, hperm π σ₁]
  obtain ⟨m, hm⟩ := heven
  let τ : Fin n → Fin 2 := fun k ↦ if k.1 < m - 1 then 1 else 0
  let σ₀ : Fin n → Fin 2 := fun k ↦ if k.1 < m then 1 else 0
  have hcd_lt : ∀ (k : ℕ), k ≤ n →
      spinCountDown (fun i : Fin n ↦ if i.1 < k then 1 else 0) = k := fun k hk ↦ by
    have h : (Finset.univ.filter fun i : Fin n ↦ (if i.1 < k then (1 : Fin 2) else 0) = 1) =
        Finset.univ.filter fun i : Fin n ↦ i.1 < k := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp [*]
    rw [spinCountDown, h, card_filter_lt_fin hk]
  have hτ_cd : spinCountDown τ = m - 1 := hcd_lt (m - 1) (by omega)
  have hσ₀_cd : spinCountDown σ₀ = m := hcd_lt m (by omega)
  have htop := (Sl2StarRep.spinHalfTensorStarRep n).mem_sector_top_iff_sp_eq_zero.mp hw
  have hspτ := congrArg (fun x : EuclideanSpace ℂ (Fin n → Fin 2) ↦ x τ) htop.1
  rw [Sl2StarRep.spinHalfTensorSp_apply, PiLp.zero_apply] at hspτ
  have hterm : ∀ k : Fin n, (if τ k = 0 then w (Function.update τ k 1) else 0) =
      if τ k = 0 then w σ₀ else 0 := fun k ↦ by
    split_ifs with hk0
    · refine hcd _ σ₀ ?_
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ Function.update τ k 1 j = 1) =
          insert k (Finset.univ.filter fun j : Fin n ↦ τ j = 1) := by
        ext j; by_cases hjk : j = k <;> simp [hjk, Function.update_of_ne]
      rw [spinCountDown, hfilt, Finset.card_insert_of_notMem (by simp [hk0]),
        ← spinCountDown, hτ_cd, hσ₀_cd]; omega
    · rfl
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at hspτ
  have hcard_pos : 0 < (Finset.univ.filter fun k : Fin n ↦ τ k = 0).card :=
    Finset.card_pos.mpr
      ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [τ]⟩⟩
  have hwσ₀ : w σ₀ = 0 := (mul_eq_zero.mp hspτ).resolve_left (Nat.cast_ne_zero.mpr hcard_pos.ne')
  ext σ; rw [PiLp.zero_apply]
  by_cases hσ : spinCountDown σ = m
  · rw [hcd σ σ₀ (hσ.trans hσ₀_cd.symm), hwσ₀]
  · have hszσ := congrArg (fun x : EuclideanSpace ℂ (Fin n → Fin 2) ↦ x σ) htop.2
    simp only [PiLp.smul_apply, Sl2StarRep.spinHalfTensorSz_apply, smul_eq_mul] at hszσ
    have hmul : ((((n : ℤ) - 2 * (spinCountDown σ : ℤ) - (twoS : ℤ) : ℤ) : ℂ)) * w σ = 0 := by
      have h2 := congrArg (fun r : ℝ ↦ (r : ℂ)) (two_mul_spinHalfSzWeight_eq σ)
      push_cast at h2 ⊢; rw [← mul_assoc] at hszσ; rw [sub_mul, ← h2]
      linear_combination hszσ
    exact (mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr (by omega))

private lemma highestWeightConfig_eq_of_antitone_unpairedCount {N twoS d : ℕ}
    (hle : twoS ≤ N) (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d)
    {c : OrbitalConfig N d} (hanti : Antitone c.occ) (hunp : c.unpairedCount = twoS) :
    c = highestWeightConfig N twoS d hle heven hd := by
  let K := (N - twoS) / 2; let J := (N + twoS) / 2
  let S₁ := Finset.univ.filter fun j : Fin d ↦ c.occ j = 1
  let S₂ := Finset.univ.filter fun j : Fin d ↦ c.occ j = 2
  have hS₁ : S₁.card = twoS := by simpa [S₁, OrbitalConfig.unpairedCount_def] using hunp
  have hS₂ : S₂.card = K := by
    have hdec := c.occ_decomposition; change c.unpairedCount + 2 * S₂.card = N at hdec; omega
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hJK : K + twoS = J := by obtain ⟨r, hr⟩ := heven; omega
  have hS₂_eq : S₂ = Finset.univ.filter (fun i : Fin d ↦ i.1 < K) := by
    refine Finset.eq_of_subset_of_card_le
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (by rw [card_filter_lt_fin (by omega), hS₂])
    by_contra hnot
    have hsub : Finset.Iic i ⊆ S₂ := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := hanti (Finset.mem_Iic.mp hj); have := (Finset.mem_filter.mp hi).2
      have := c.occ_le_two j; omega⟩
    have hcard := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub); omega
  have hS₁₂_eq : S₁ ∪ S₂ = Finset.univ.filter (fun i : Fin d ↦ i.1 < J) := by
    refine Finset.eq_of_subset_of_card_le
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (by rw [card_filter_lt_fin hd, Finset.card_union_of_disjoint hdisj, hS₁, hS₂]; omega)
    by_contra hnot
    have hi1 : 1 ≤ c.occ i := by rcases Finset.mem_union.mp hi with h | h <;>
      have := (Finset.mem_filter.mp h).2 <;> omega
    have hsub : Finset.Iic i ⊆ S₁ ∪ S₂ := fun j hj ↦ Finset.mem_union.mpr <| by
      have := hanti (Finset.mem_Iic.mp hj); have := c.occ_le_two j
      rcases (by omega : c.occ j = 1 ∨ c.occ j = 2) with h1 | h2 <;>
        [exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩);
         exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)]
    have hcard := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub)
    rw [Finset.card_union_of_disjoint hdisj, hS₁, hS₂] at hcard; omega
  refine OrbitalConfig.occ_injective (funext fun i ↦ ?_); rw [highestWeightConfig_occ]
  have h2 : i.1 < K ↔ c.occ i = 2 := by
    simpa [S₂] using congrArg (fun s : Finset (Fin d) ↦ i ∈ s) hS₂_eq.symm
  have h12 : i.1 < J ↔ c.occ i = 1 ∨ c.occ i = 2 := by
    simpa [S₁, S₂] using congrArg (fun s : Finset (Fin d) ↦ i ∈ s) hS₁₂_eq.symm
  have hle2 := c.occ_le_two i; split_ifs <;> omega

/-- **Highest-weight uniqueness**: any `ψ ∈ FermionHilbertSpace N d` annihilated by all
`E_{ij}` (`j < i`) and `spinSpOp` with `2 • spinSzOp ψ = twoS • ψ` is a scalar multiple of
`highestWeightSlater N twoS d hle heven hd`. -/
theorem highestWeightState_unique (N twoS d : ℕ) (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) {ψ : FermionHilbertSpace N d}
    (hu : ∀ j i : Fin d, j < i → uGenOp N d i j ψ = 0)
    (hsp : spinSpOp N d ψ = 0) (hsz : (2 : ℂ) • spinSzOp N d ψ = (twoS : ℂ) • ψ) :
    ∃ α : ℂ, ψ = α • highestWeightSlater N twoS d hle heven hd := by
  let c₀ := highestWeightConfig N twoS d hle heven hd
  have hψ_sec : ψ ∈ symmSector N twoS (twoS : ℤ) d :=
    (isSl2StarRep_fermionSpin N d).mem_sector_top_iff_sp_eq_zero.mpr ⟨hsp, hsz⟩
  have hc_zero : ∀ c : OrbitalConfig N d, c ≠ c₀ → configProj N d c ψ = 0 := by
    intro c hc_ne; by_contra hnz; let ψc := configProj N d c ψ
    have hψc_cfg : ψc ∈ configSubspace N d c := configProj_mem_configSubspace N d c ψ
    have hψc_sec : ψc ∈ symmSector N twoS (twoS : ℤ) d := configProj_mem_symmSector c hψ_sec
    have hanti : Antitone c.occ :=
      occ_antitone_of_annihilated_uGenOp hψc_cfg hnz (uGenOp_lower_configProj_eq_zero hu c)
    have hfin_pos :
        0 < Module.finrank ℂ ↥(symmSector N twoS (twoS : ℤ) d ⊓ configSubspace N d c) :=
      Nat.pos_of_ne_zero fun h0 ↦ hnz <|
        (Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp h0) _ ⟨hψc_sec, hψc_cfg⟩
    rw [finrank_symmSector_inter_configSubspace,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, le_rfl, by simp⟩ h,
      spinMultiplicity_pos_iff] at hfin_pos
    rcases eq_or_lt_of_le hfin_pos.1 with hunp | hlt
    · exact hc_ne (highestWeightConfig_eq_of_antitone_unpairedCount hle heven hd hanti hunp.symm)
    · have hw_zero : configSubspaceEquivTensor c ⟨ψc, hψc_cfg⟩ = 0 :=
        tensor_eq_zero_of_swap_invariant_of_top_sector hlt hfin_pos.2
          (configSubspaceEquivTensor c ⟨ψc, hψc_cfg⟩)
          ((mem_symmSector_iff_configSubspaceEquivTensor ⟨ψc, hψc_cfg⟩).mp hψc_sec)
          (tensor_swap_invariant_of_annihilated_uGenOp hψc_cfg
            (uGenOp_lower_configProj_eq_zero hu c))
      exact hnz (congrArg Subtype.val ((LinearIsometryEquiv.map_eq_zero_iff _).mp hw_zero))
  have hψ_c₀ : ψ ∈ configSubspace N d c₀ := by
    have hsum : ψ = configProj N d c₀ ψ := by
      conv_lhs => rw [← sum_configProj N d ψ]
      exact Finset.sum_eq_single c₀ (fun c _ hne ↦ hc_zero c hne)
        (fun h ↦ absurd (Finset.mem_univ c₀) h)
    rw [hsum]; exact configProj_mem_configSubspace N d c₀ ψ
  let hw : ↥(symmSector N twoS (twoS : ℤ) d ⊓ configSubspace N d c₀) :=
    ⟨highestWeightSlater N twoS d hle heven hd,
      highestWeightSlater_mem_symmSector N twoS d hle heven hd,
      highestWeightSlater_mem_configSubspace N twoS d hle heven hd⟩
  have hhw_nz : hw ≠ 0 := fun h0 ↦ by
    have hval := congrArg
      (fun x : ↥(symmSector N twoS (twoS : ℤ) d ⊓ configSubspace N d c₀) ↦
        x.1 (highestWeightSlaterSet N twoS d hle heven hd)) h0
    simp [hw, highestWeightSlater] at hval
  obtain ⟨α, hα⟩ := (_root_.finrank_eq_one_iff_of_ne_zero' hw hhw_nz).mp
    (finrank_symmSector_top_inter_highestWeightConfig N twoS d hle heven hd) ⟨ψ, hψ_sec, hψ_c₀⟩
  exact ⟨α, (congrArg Subtype.val hα).symm⟩

/-- Equivalence characterization of the unique highest-weight state. -/
theorem highestWeightState_iff (N twoS d : ℕ) (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (ψ : FermionHilbertSpace N d) :
    ((∀ j i : Fin d, j < i → uGenOp N d i j ψ = 0) ∧
        spinSpOp N d ψ = 0 ∧ (2 : ℂ) • spinSzOp N d ψ = (twoS : ℂ) • ψ) ↔
      ∃ α : ℂ, ψ = α • highestWeightSlater N twoS d hle heven hd := by
  constructor
  · rintro ⟨hu, hsp, hsz⟩; exact highestWeightState_unique N twoS d hle heven hd hu hsp hsz
  · rintro ⟨α, rfl⟩
    refine ⟨fun j i hji ↦ ?_, ?_, ?_⟩
    · rw [map_smul, highestWeightSlater_annihilated_uGenOp N twoS d hle heven hd j i hji,
        smul_zero]
    · rw [map_smul, highestWeightSlater_spinSpOp, smul_zero]
    · rw [map_smul, smul_comm (2 : ℂ) α, highestWeightSlater_two_smul_spinSzOp,
        smul_comm (twoS : ℂ) α]

end HighestWeightUniqueness

end Papers.arxiv_2412_01805
