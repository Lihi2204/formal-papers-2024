module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.ExteriorAlgebra.Berezin
public import Papers.arxiv_2408_12066.CycleWinding
public import Papers.arxiv_2408_12066.SurfaceSpin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic

/-!
# Rank-1 Kasteleyn Theory, Berezin Integrals, and Surface Dimer Counts

Formalizes Section III (`\label{sec:rank_1_dimer}`, lines 406–654) and Appendix A
(`\label{app:grassmann}`, lines 982–1101) of Sri Tata, *Rank-$N$ Dimer Models on Surfaces*
(`arXiv:2408.12066v1`):

1. **Berezin determinant representation (Appendix A, `\ref{prop:grassmanInt_equals_det}`)**:
   exports `berezinIntegral_prod_one_sub_eq_det`, `berezinIntegral_nilpotentExp_eq_det`, and
   `berezinIntegral_exp_eq_det` wrapping `ExteriorAlgebra.berezinPairInt_*`.
2. **Kasteleyn matrix and Leibniz dimer expansion**: defines the multigraph-safe
   `kasteleynMatrix R ε bIdx wIdx`, proves vertex gauge covariance under `(gB, gW)`, and expands
   `det(kasteleynMatrix)` over `DimerCover Γ` (`det_kasteleynMatrix_eq_sum_dimerCover`).
3. **Alternating-cycle Grassmann sign identity (Lemma `\ref{lem:grassmann_equals_winding}`)**:
   specializes `ExteriorAlgebra.prod_alternatingCycle_grassmann` to `κ := Γ.B ⊕ Γ.W`, verifies
   the doubled-edge `m = 1` base case, proves `alternatingCycle_grassmann_coeff_eq_loopSpinSign`
   and `prod_alternatingCycle_grassmann_eq_loopSpinSign` on `AlternatingCycle` using
   `C.relativeWinding ε` (the `PoincareHopf.relativeWinding` of the Section II.B continuous vector
   field from `CycleWinding`), and establishes the dimer-pair Grassmann and Berezin evaluations of
   Eqs. (20)–(21).
4. **Rank-1 Kasteleyn theorem on surfaces (`det_kasteleynMatrix_eq_spin_sum`)**: proves
   `det(kasteleynMatrix S ε bIdx wIdx) = refSign₁ bIdx wIdx R ε * ∑ M, (-1)^q_η([M ⊔ R])` over
   any commutative ring `S`.
5. **Planar and higher-genus dimer counts (Sections III.A–III.B)**: proves Kasteleyn's planar
   theorem (`det_kasteleynMatrix_of_genus_zero`, `natAbs_det_kasteleynMatrix_of_genus_zero`),
   homology-class dimer counts (`homologyDimerCount_eq_spin_sum`), and the surface Arf sum
   formula (`card_dimerCover_eq_arf_sum`).
6. **Non-vacuity on `TauCeti.BipartiteRibbonGraph.torusDessin` (`g = 1`)**: proves `4` dimer
   covers, explicit determinant expansion and magnitude `2` on `torusOddSigning`, verifies
   `card_dimerCover_eq_arf_sum` explicitly over `ℚ`, and checks `AlternatingCycle` winding on
   `torusDessin`.

## Main declarations

- `Papers.arxiv_2408_12066.berezinIntegral_prod_one_sub_eq_det`,
  `Papers.arxiv_2408_12066.berezinIntegral_nilpotentExp_eq_det`,
  `Papers.arxiv_2408_12066.berezinIntegral_exp_eq_det`
- `Papers.arxiv_2408_12066.kasteleynMatrix`,
  `Papers.arxiv_2408_12066.det_kasteleynMatrix_eq_sum_dimerCover`,
  `Papers.arxiv_2408_12066.det_kasteleynMatrix_gauge`
- `Papers.arxiv_2408_12066.prod_alternatingCycle_grassmann_kasteleyn`,
  `Papers.arxiv_2408_12066.alternatingCycle_grassmann_coeff_eq_loopSpinSign`,
  `Papers.arxiv_2408_12066.prod_alternatingCycle_grassmann_eq_loopSpinSign`,
  `Papers.arxiv_2408_12066.dimerDiffCycle`,
  `Papers.arxiv_2408_12066.dimerPairGrassmann_eq_quadRefinement`,
  `Papers.arxiv_2408_12066.berezinIntegral_dimerPairGrassmann_eq_quadRefinement`
- `Papers.arxiv_2408_12066.refSign₁`,
  `Papers.arxiv_2408_12066.det_kasteleynMatrix_eq_spin_sum`
- `Papers.arxiv_2408_12066.det_kasteleynMatrix_of_genus_zero`,
  `Papers.arxiv_2408_12066.natAbs_det_kasteleynMatrix_of_genus_zero`,
  `Papers.arxiv_2408_12066.homologyDimerCount`,
  `Papers.arxiv_2408_12066.signingOfSpin`,
  `Papers.arxiv_2408_12066.homologyDimerCount_eq_spin_sum`,
  `Papers.arxiv_2408_12066.card_dimerCover_eq_arf_sum`
- `Papers.arxiv_2408_12066.card_dimerCover_torusDessin`,
  `Papers.arxiv_2408_12066.det_kasteleynMatrix_torusDessin_eq_sum`,
  `Papers.arxiv_2408_12066.det_kasteleynMatrix_torusDessin_torusOddSigning`,
  `Papers.arxiv_2408_12066.natAbs_det_kasteleynMatrix_torusDessin_torusOddSigning`,
  `Papers.arxiv_2408_12066.card_dimerCover_torusDessin_eq_arf_sum`,
  `Papers.arxiv_2408_12066.alternatingCycle_torusDessin_verification`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Section III
  (lines 406–654, Lemma `\ref{lem:grassmann_equals_winding}`, Eqs. (20)–(21)) and Appendix A
  (lines 982–1101, Proposition `\ref{prop:grassmanInt_equals_det}`).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv PaperLib PaperLib.SpinStructure TauCeti
open scoped BigOperators Matrix

universe u

section Helpers

private lemma zmod2_eq_zero_or_one_rk1 (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma units_int_cast_mul (R : Type*) [CommRing R] (u v : ℤˣ) :
    ((u * v : ℤˣ) : R) = (u : R) * (v : R) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp

private lemma units_int_cast_sq (R : Type*) [CommRing R] (u : ℤˣ) :
    (u : R) * (u : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_int_cast_prod {ι : Type*} (R : Type*) [CommRing R]
    (s : Finset ι) (f : ι → ℤˣ) :
    ((∏ i ∈ s, f i : ℤˣ) : R) = ∏ i ∈ s, (f i : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, units_int_cast_mul, ih]

private lemma neg_one_pow_zmod2_val_add_rk1 (R : Type*) [CommRing R] (a b : ZMod 2) :
    (-1 : R) ^ (a + b).val = (-1 : R) ^ a.val * (-1 : R) ^ b.val := by
  rcases zmod2_eq_zero_or_one_rk1 a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_rk1 b with rfl | rfl <;>
    simp [ZMod.val_add, ZMod.val_one, ZMod.val_zero]

private lemma neg_one_pow_zmod2_val_sum_rk1 {ι : Type*} (R : Type*) [CommRing R]
    (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : R) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : R) ^ (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, neg_one_pow_zmod2_val_add_rk1, ih, Finset.prod_insert ha]

private lemma neg_one_pow_permSignZ2 {α : Type*} [Fintype α] [DecidableEq α]
    (R : Type*) [CommRing R] (σ : Equiv.Perm α) :
    (-1 : R) ^ (permSignZ2 σ).val = (σ.sign : R) := by
  rw [permSignZ2_def]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h, ZMod.val_one]

private lemma neg_one_pow_bit_eq_sign {Γ : BipartiteRibbonGraph.{u}} (R : Type*) [CommRing R]
    (ε : KasteleynSigning Γ) (e : Γ.E) :
    (-1 : R) ^ (ε.bit e).val = (ε.sign e : R) := by
  have h := ε.sign_eq_neg_one_pow_bit e
  rcases zmod2_eq_zero_or_one_rk1 (ε.bit e) with hb | hb <;>
    (rw [hb] at h ⊢; simp [h, ZMod.val_one, ZMod.val_zero])

private lemma prod_blackEdge_eq_prod_edges {Γ : BipartiteRibbonGraph.{u}} {M : Type*}
    [CommMonoid M] (D : DimerCover Γ) (f : Γ.E → M) :
    (∏ b : Γ.B, f (D.blackEdge b).1) = ∏ e ∈ D.edges, f e :=
  Finset.prod_bij (fun b _ ↦ (D.blackEdge b).1) (fun b _ ↦ D.blackEdge_mem b)
    (fun _ _ _ _ h ↦ (D.blackEdge _).2.symm.trans (h ▸ (D.blackEdge _).2))
    (fun e he ↦ ⟨Γ.blackEnd e, Finset.mem_univ _, (D.eq_blackEdge_of_mem he rfl).symm⟩)
    fun _ _ ↦ rfl

end Helpers

/-! ### 1. Berezin Determinant Representation -/

section BerezinDeterminant

/-- Product form of the paired Berezin integral determinant identity over any commutative
ring `R`. -/
theorem berezinIntegral_prod_one_sub_eq_det {R V κ : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis (κ ⊕ κ) R V) (A : Matrix κ κ R)
    {hinner : ∀ i : κ, (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun j₁ j₂ ↦
      Commute
        (1 - A i j₁ • (ExteriorAlgebra.grassmannConjGen b i * ExteriorAlgebra.grassmannGen b j₁))
        (1 - A i j₂ • (ExteriorAlgebra.grassmannConjGen b i * ExteriorAlgebra.grassmannGen b j₂))}
    {houter : (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun i₁ i₂ ↦
      Commute
        (Finset.univ.noncommProd (fun j ↦
          1 - A i₁ j • (ExteriorAlgebra.grassmannConjGen b i₁ * ExteriorAlgebra.grassmannGen b j))
          (hinner i₁))
        (Finset.univ.noncommProd (fun j ↦
          1 - A i₂ j • (ExteriorAlgebra.grassmannConjGen b i₂ * ExteriorAlgebra.grassmannGen b j))
          (hinner i₂))} :
    ExteriorAlgebra.berezinPairInt b
      (Finset.univ.noncommProd (fun i ↦ Finset.univ.noncommProd (fun j ↦
        1 - A i j • (ExteriorAlgebra.grassmannConjGen b i * ExteriorAlgebra.grassmannGen b j))
        (hinner i)) houter) = A.det :=
  ExteriorAlgebra.berezinPairInt_prod_one_sub_eq_det b A

/-- Exponential Berezin integral determinant identity over any commutative `ℚ`-algebra `R` using
the truncated nilpotent exponential. -/
theorem berezinIntegral_nilpotentExp_eq_det {R V κ : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis (κ ⊕ κ) R V) (A : Matrix κ κ R) :
    ExteriorAlgebra.berezinPairInt b
      (ExteriorAlgebra.nilpotentExp (R := R)
        (-(∑ i : κ, ∑ j : κ, A i j •
          (ExteriorAlgebra.grassmannConjGen b i * ExteriorAlgebra.grassmannGen b j)))) =
      A.det :=
  ExteriorAlgebra.berezinPairInt_nilpotentExp_neg_sum_eq_det b A

/-- Complex exponential Berezin integral determinant identity using `NormedSpace.exp`. -/
theorem berezinIntegral_exp_eq_det {V κ : Type*} [AddCommGroup V] [Module ℂ V]
    (t : TopologicalSpace (ExteriorAlgebra ℂ V))
    (ht : @IsTopologicalRing (ExteriorAlgebra ℂ V) t _)
    [Fintype κ] [DecidableEq κ]
    (b : Module.Basis (κ ⊕ κ) ℂ V) (A : Matrix κ κ ℂ) :
    ExteriorAlgebra.berezinPairInt b
      (@NormedSpace.exp (ExteriorAlgebra ℂ V) _ t ht
        (-(∑ i : κ, ∑ j : κ, A i j •
          (ExteriorAlgebra.grassmannConjGen b i * ExteriorAlgebra.grassmannGen b j)))) =
      A.det :=
  ExteriorAlgebra.berezinPairInt_exp_neg_sum_eq_det t ht b A

end BerezinDeterminant

/-! ### 2. Kasteleyn Matrix, Gauge Covariance, and Leibniz Dimer Expansion -/

section KasteleynMatrix

/-- **Kasteleyn matrix** of a Kasteleyn signing `ε` with respect to black and white vertex
enumerations `bIdx : Fin n ≃ Γ.B` and `wIdx : Fin n ≃ Γ.W`, summing `(ε.sign e : R)` over all
edges `e` joining `bIdx i` to `wIdx j` (supporting parallel edges in multigraphs). -/
noncomputable def kasteleynMatrix (R : Type*) [CommRing R] {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦
      bIdx.symm (Γ.blackEnd e) = i ∧ wIdx.symm (Γ.whiteEnd e) = j), (ε.sign e : R)

/-- Definitional unfolding of `kasteleynMatrix`. -/
theorem kasteleynMatrix_def (R : Type*) [CommRing R] {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) :
    kasteleynMatrix R ε bIdx wIdx = Matrix.of fun i j ↦
      ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦
        bIdx.symm (Γ.blackEnd e) = i ∧ wIdx.symm (Γ.whiteEnd e) = j), (ε.sign e : R) := by
  rfl

/-- Entrywise evaluation of `kasteleynMatrix` using vertex-index preimages. -/
@[simp]
theorem kasteleynMatrix_apply (R : Type*) [CommRing R] {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (i j : Fin n) :
    kasteleynMatrix R ε bIdx wIdx i j =
      ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦
        bIdx.symm (Γ.blackEnd e) = i ∧ wIdx.symm (Γ.whiteEnd e) = j), (ε.sign e : R) := by
  rfl

/-- Entrywise evaluation of `kasteleynMatrix` directly by `Γ.blackEnd e = bIdx i` and
`Γ.whiteEnd e = wIdx j`. -/
theorem kasteleynMatrix_apply_eq_sum_filter (R : Type*) [CommRing R]
    {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ) {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) [DecidableEq Γ.B] [DecidableEq Γ.W]
    (i j : Fin n) :
    kasteleynMatrix R ε bIdx wIdx i j =
      ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦
        Γ.blackEnd e = bIdx i ∧ Γ.whiteEnd e = wIdx j), (ε.sign e : R) := by
  rw [kasteleynMatrix_apply]
  congr 1; ext e
  simp [bIdx.symm_apply_eq, wIdx.symm_apply_eq]

/-- Matrix transformation of `kasteleynMatrix` under a vertex gauge transformation `(gB, gW)`. -/
theorem kasteleynMatrix_gauge (R : Type*) [CommRing R] {Γ : BipartiteRibbonGraph.{u}}
    (gB : Γ.B → ℤˣ) (gW : Γ.W → ℤˣ) (ε : KasteleynSigning Γ) {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) :
    kasteleynMatrix R (gaugeKasteleynSigning gB gW ε) bIdx wIdx =
      Matrix.diagonal (fun i ↦ (gB (bIdx i) : R)) * kasteleynMatrix R ε bIdx wIdx *
        Matrix.diagonal (fun j ↦ (gW (wIdx j) : R)) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, kasteleynMatrix_apply,
    kasteleynMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨hb, hw⟩ := (Finset.mem_filter.mp he).2
  have hb' : Γ.blackEnd e = bIdx i := bIdx.symm_apply_eq.mp hb
  have hw' : Γ.whiteEnd e = wIdx j := wIdx.symm_apply_eq.mp hw
  rw [gaugeKasteleynSigning_sign, hb', hw', units_int_cast_mul, units_int_cast_mul]
  ring

/-- Determinant covariance of `kasteleynMatrix` under a vertex gauge transformation `(gB, gW)`. -/
theorem det_kasteleynMatrix_gauge (R : Type*) [CommRing R] {Γ : BipartiteRibbonGraph.{u}}
    (gB : Γ.B → ℤˣ) (gW : Γ.W → ℤˣ) (ε : KasteleynSigning Γ) {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) :
    (kasteleynMatrix R (gaugeKasteleynSigning gB gW ε) bIdx wIdx).det =
      (∏ b : Γ.B, (gB b : R)) * (∏ w : Γ.W, (gW w : R)) *
        (kasteleynMatrix R ε bIdx wIdx).det := by
  rw [kasteleynMatrix_gauge, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, bIdx.prod_comp (fun b ↦ (gB b : R)),
    wIdx.prod_comp (fun w ↦ (gW w : R))]
  ring

private noncomputable def dimerCoverOfChoice {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (σ : Equiv.Perm (Fin n))
    (f : Fin n → Γ.E)
    (hfB : ∀ i, bIdx.symm (Γ.blackEnd (f i)) = i)
    (hfW : ∀ i, wIdx.symm (Γ.whiteEnd (f i)) = σ i) : DimerCover Γ where
  edges := Finset.univ.image f
  existsUnique_black b := by
    let i := bIdx.symm b
    refine ⟨f i, ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),
      bIdx.symm.injective (hfB i)⟩, fun e ⟨he, hbe⟩ ↦ ?_⟩
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp he
    exact congrArg f (by rw [← hfB i', hbe])
  existsUnique_white w := by
    let i := σ⁻¹ (wIdx.symm w)
    refine ⟨f i, ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),
      wIdx.symm.injective ((hfW i).trans (σ.apply_symm_apply _))⟩, fun e ⟨he, hwe⟩ ↦ ?_⟩
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp he
    exact congrArg f (σ.injective (by rw [← hfW i', hwe]; exact (σ.apply_symm_apply _).symm))

/-- **Leibniz dimer-cover expansion** of the Kasteleyn determinant over any commutative ring `R`,
including multigraphs with parallel edges. -/
theorem det_kasteleynMatrix_eq_sum_dimerCover (R : Type*) [CommRing R]
    {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ) {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) :
    (kasteleynMatrix R ε bIdx wIdx).det =
      ∑ M : DimerCover Γ, ((M.matchingPerm bIdx wIdx).sign : R) *
        ∏ e ∈ M.edges, (ε.sign e : R) := by
  classical
  let E_ij (i j : Fin n) : Finset Γ.E :=
    Finset.univ.filter fun e : Γ.E ↦
      bIdx.symm (Γ.blackEnd e) = i ∧ wIdx.symm (Γ.whiteEnd e) = j
  rw [← Matrix.det_transpose (kasteleynMatrix R ε bIdx wIdx), Matrix.det_apply]
  have htrans : (∑ σ : Equiv.Perm (Fin n),
      σ.sign • ∏ i : Fin n, (kasteleynMatrix R ε bIdx wIdx)ᵀ (σ i) i) =
      ∑ σ : Equiv.Perm (Fin n), ∑ f : (i : Fin n) → E_ij i (σ i),
        (σ.sign : R) * ∏ i : Fin n, (ε.sign (f i).1 : R) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod : (∏ i : Fin n, (kasteleynMatrix R ε bIdx wIdx)ᵀ (σ i) i) =
        ∑ f : (i : Fin n) → E_ij i (σ i), ∏ i : Fin n, (ε.sign (f i).1 : R) := by
      simp only [Matrix.transpose_apply, kasteleynMatrix_apply]
      change (∏ i : Fin n, ∑ e ∈ E_ij i (σ i), (ε.sign e : R)) = _
      rw [Finset.prod_univ_sum (fun i ↦ E_ij i (σ i)) (fun _ e ↦ (ε.sign e : R)),
        ← Finset.sum_coe_sort]
      refine Fintype.sum_equiv
        { toFun := fun f i ↦ ⟨f.1 i, (Fintype.mem_piFinset.mp f.2) i⟩
          invFun := fun f ↦ ⟨fun i ↦ (f i).1, Fintype.mem_piFinset.mpr fun i ↦ (f i).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
    rw [hprod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def]
  rw [htrans, ← Fintype.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦
      dimerCoverOfChoice bIdx wIdx p.1 (fun i ↦ (p.2 i).1)
        (fun i ↦ (Finset.mem_filter.mp (p.2 i).2).2.1)
        (fun i ↦ (Finset.mem_filter.mp (p.2 i).2).2.2))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨σ₁, f₁⟩ _ ⟨σ₂, f₂⟩ _ heq
    have hE : Finset.univ.image (fun i ↦ (f₁ i).1) = Finset.univ.image (fun i ↦ (f₂ i).1) :=
      congrArg DimerCover.edges heq
    have hM : ∀ i, (f₁ i).1 = (f₂ i).1 := fun i ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
        (hE ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hij : j = i := by
        rw [← (Finset.mem_filter.mp (f₂ j).2).2.1, hj, (Finset.mem_filter.mp (f₁ i).2).2.1]
      exact hj.symm.trans (congrArg (fun k ↦ (f₂ k).1) hij)
    have hσ : σ₁ = σ₂ := Equiv.ext fun i ↦ by
      rw [← (Finset.mem_filter.mp (f₁ i).2).2.2, hM i, (Finset.mem_filter.mp (f₂ i).2).2.2]
    subst hσ; exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ Subtype.ext (hM i)))
  · intro M _
    refine ⟨⟨M.matchingPerm bIdx wIdx, fun i ↦ ⟨(M.blackEdge (bIdx i)).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩⟩, Finset.mem_univ _, ?_⟩
    · rw [(M.blackEdge (bIdx i)).2, bIdx.symm_apply_apply]
    · rw [DimerCover.matchingPerm_apply, DimerCover.toEquiv_apply]
    · ext e; simp only [dimerCoverOfChoice, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ M.blackEdge_mem (bIdx i), fun he ↦
        ⟨bIdx.symm (Γ.blackEnd e), by
          rw [bIdx.apply_symm_apply]; exact (M.eq_blackEdge_of_mem he rfl).symm⟩⟩
  · rintro ⟨σ, f⟩ _
    dsimp only
    let M := dimerCoverOfChoice bIdx wIdx σ (fun i ↦ (f i).1)
      (fun i ↦ (Finset.mem_filter.mp (f i).2).2.1)
      (fun i ↦ (Finset.mem_filter.mp (f i).2).2.2)
    have hperm : M.matchingPerm bIdx wIdx = σ := Equiv.ext fun i ↦ by
      have hbe : Γ.blackEnd (f i).1 = bIdx i := bIdx.symm.injective
        ((Finset.mem_filter.mp (f i).2).2.1.trans (bIdx.symm_apply_apply i).symm)
      have hwe : (M.blackEdge (bIdx i)).1 = (f i).1 :=
        (M.eq_blackEdge_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hbe).symm
      rw [DimerCover.matchingPerm_apply, DimerCover.toEquiv_apply, hwe]
      exact (Finset.mem_filter.mp (f i).2).2.2
    have hinj : Function.Injective (fun i ↦ (f i).1) := fun i₁ i₂ h ↦ by
      dsimp only at h
      have h1 := (Finset.mem_filter.mp (f i₁).2).2.1
      have h2 := (Finset.mem_filter.mp (f i₂).2).2.1
      rw [← h1, h, h2]
    rw [hperm]
    change _ = (σ.sign : R) * ∏ e ∈ Finset.univ.image (fun i ↦ (f i).1), (ε.sign e : R)
    rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]

end KasteleynMatrix

/-! ### 3. Alternating-Cycle Grassmann Sign Identity and Dimer-Pair Evaluation -/

section GrassmannAndWinding

/-- **Alternating-cycle Grassmann sign identity**: on `κ := Γ.B ⊕ Γ.W`, collapsing an alternating
cycle of `m ≥ 1` steps with even edges `eEven` (black-to-white) and odd reference edges `eOdd`
(white-to-black) extracts `(-1)^(m + 1) * ∏ k, ε(eEven k) * ε(eOdd k)` times the ordered
`ψ_b ψ̄_b ψ_w ψ̄_w` monomial. -/
theorem prod_alternatingCycle_grassmann_kasteleyn
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) R V)
    {m : ℕ} (hm : 1 ≤ m) (wb : Fin m → Γ.B) (ww : Fin m → Γ.W)
    (eEven eOdd : Fin m → Γ.E) :
    (List.ofFn fun k : Fin m ↦
      ((-(ε.sign (eEven k) : R)) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb k)) *
          ExteriorAlgebra.grassmannGen b
            (Sum.inr (ww ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩)))) *
      ((ε.sign (eOdd k) : R) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr (ww k)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (wb k))))).prod =
      ((-1 : R) ^ (m + 1) *
        ∏ k : Fin m, (ε.sign (eEven k) : R) * (ε.sign (eOdd k) : R)) •
        (List.ofFn fun k : Fin m ↦
          (ExteriorAlgebra.grassmannGen b (Sum.inl (wb k)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (wb k))) *
          (ExteriorAlgebra.grassmannGen b (Sum.inr (ww k)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inr (ww k)))).prod :=
  ExteriorAlgebra.prod_alternatingCycle_grassmann b hm (fun k ↦ Sum.inl (wb k))
    (fun k ↦ Sum.inr (ww k)) (fun k ↦ (ε.sign (eEven k) : R)) (fun k ↦ (ε.sign (eOdd k) : R))

/-- **Doubled-edge (`m = 1`) Grassmann identity**: when a single edge `e` joins `b₀` and `w₀` in
both matchings, the two opposite Grassmann steps cancel to `+1` times the paired vertex monomial
`(ψ_{b₀} ψ̄_{b₀}) (ψ_{w₀} ψ̄_{w₀})`. -/
theorem prod_doubledEdge_grassmann_kasteleyn
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) R V)
    (e : Γ.E) :
    ((-(ε.sign e : R)) •
      (ExteriorAlgebra.grassmannConjGen b (Sum.inl (Γ.blackEnd e)) *
        ExteriorAlgebra.grassmannGen b (Sum.inr (Γ.whiteEnd e)))) *
      ((ε.sign e : R) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr (Γ.whiteEnd e)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (Γ.blackEnd e)))) =
      (ExteriorAlgebra.grassmannGen b (Sum.inl (Γ.blackEnd e)) *
        ExteriorAlgebra.grassmannConjGen b (Sum.inl (Γ.blackEnd e))) *
      (ExteriorAlgebra.grassmannGen b (Sum.inr (Γ.whiteEnd e)) *
        ExteriorAlgebra.grassmannConjGen b (Sum.inr (Γ.whiteEnd e))) := by
  have h := prod_alternatingCycle_grassmann_kasteleyn ε b (m := 1) le_rfl
    (fun _ ↦ Γ.blackEnd e) (fun _ ↦ Γ.whiteEnd e) (fun _ ↦ e) (fun _ ↦ e)
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.prod_univ_one, Nat.reduceAdd, neg_one_sq, units_int_cast_sq, one_smul] at h
  exact h

/-- **Winding-to-Grassmann sign matching** (`lem:grassmann_equals_winding`,
`main.tex:498–524`): for any bipartite alternating cycle `C : AlternatingCycle Γ R₀ m`
(`m ≥ 1`), the Grassmann cycle coefficient equals
`(PoincareHopf.loopSpinSign (C.relativeWinding ε) : R)`, where `C.relativeWinding ε` is the
`PoincareHopf.relativeWinding` of the continuous Section II.B vector field along `C`. -/
theorem alternatingCycle_grassmann_coeff_eq_loopSpinSign
    (R : Type*) [CommRing R] {Γ : BipartiteRibbonGraph.{u}} {R₀ : DimerCover Γ}
    (ε : KasteleynSigning Γ) {m : ℕ} (C : AlternatingCycle Γ R₀ m) :
    ((-1 : R) ^ (m + 1) *
      ∏ k : Fin m, (ε.sign (C.evenEdge k) : R) * (ε.sign (C.oddEdge k) : R)) =
      (PoincareHopf.loopSpinSign (C.relativeWinding ε) : R) := by
  have hZ := C.loopSpinSign_relativeWinding ε
  have hcast := congrArg (Int.castRingHom R) hZ
  simpa using hcast.symm

/-- **Alternating-cycle Grassmann equals winding** (`lem:grassmann_equals_winding`,
`main.tex:504–524`): for any bipartite alternating cycle `C : AlternatingCycle Γ R₀ m`, the
Grassmann product along `C` equals `(PoincareHopf.loopSpinSign (C.relativeWinding ε) : R)` times
the ordered vertex monomial `∏ k, (ψ_{b_k} ψ̄_{b_k})(ψ_{w_k} ψ̄_{w_k})`. -/
theorem prod_alternatingCycle_grassmann_eq_loopSpinSign
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {R₀ : DimerCover Γ} (ε : KasteleynSigning Γ)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) R V)
    {m : ℕ} (C : AlternatingCycle Γ R₀ m) :
    (List.ofFn fun k : Fin m ↦
      ((-(ε.sign (C.evenEdge k) : R)) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inl (C.blackVert k)) *
          ExteriorAlgebra.grassmannGen b
            (Sum.inr (C.whiteVert ⟨(k.1 + 1) % m, Nat.mod_lt _ C.pos⟩)))) *
      ((ε.sign (C.oddEdge k) : R) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr (C.whiteVert k)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (C.blackVert k))))).prod =
      (PoincareHopf.loopSpinSign (C.relativeWinding ε) : R) •
        (List.ofFn fun k : Fin m ↦
          (ExteriorAlgebra.grassmannGen b (Sum.inl (C.blackVert k)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (C.blackVert k))) *
          (ExteriorAlgebra.grassmannGen b (Sum.inr (C.whiteVert k)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inr (C.whiteVert k)))).prod := by
  rw [prod_alternatingCycle_grassmann_kasteleyn ε b C.pos C.blackVert C.whiteVert
    C.evenEdge C.oddEdge, alternatingCycle_grassmann_coeff_eq_loopSpinSign R ε C]

/-- Symmetric-difference 1-cycle `dimerChain M + dimerChain R ∈ CycleSubmodule Γ` of two dimer
covers `M, R : DimerCover Γ`. -/
noncomputable def dimerDiffCycle {Γ : BipartiteRibbonGraph.{u}} (M R : DimerCover Γ) :
    CycleSubmodule Γ :=
  ⟨dimerChain M + dimerChain R, dimerChain_add_mem_cycleSubmodule M R⟩

/-- Definitional unfolding of `dimerDiffCycle`. -/
theorem dimerDiffCycle_def {Γ : BipartiteRibbonGraph.{u}} (M R : DimerCover Γ) :
    dimerDiffCycle M R =
      ⟨dimerChain M + dimerChain R, dimerChain_add_mem_cycleSubmodule M R⟩ := by
  rfl

/-- Underlying 1-chain of `dimerDiffCycle M R`. -/
@[simp]
theorem coe_dimerDiffCycle {Γ : BipartiteRibbonGraph.{u}} (M R : DimerCover Γ) :
    (dimerDiffCycle M R).1 = dimerChain M + dimerChain R := by
  rfl

private lemma neg_one_pow_sum_dimerChain_mul_bit {Γ : BipartiteRibbonGraph.{u}}
    (S : Type*) [CommRing S] (D : DimerCover Γ) (ε : KasteleynSigning Γ) :
    (-1 : S) ^ (∑ e : Γ.E, dimerChain D e * ε.bit e).val = ∏ e ∈ D.edges, (ε.sign e : S) := by
  classical
  rw [neg_one_pow_zmod2_val_sum_rk1]
  have hterm : ∀ e : Γ.E, (-1 : S) ^ (dimerChain D e * ε.bit e).val =
      if e ∈ D.edges then (ε.sign e : S) else 1 := fun e ↦ by
    rw [dimerChain_apply]
    by_cases he : e ∈ D.edges
    · simp only [he, ↓reduceIte, one_mul, neg_one_pow_bit_eq_sign]
    · simp [he]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1; ext e; simp

/-- **Spin sign factorization on `dimerDiffCycle`**: `(-1) ^ q_{R, ε}([M ⊔ R])` factors as the
loop-system spin sign times the Kasteleyn edge-sign products on `M` and `R` (or on their symmetric
difference). -/
theorem neg_one_pow_kasteleynQuadRefinement_dimerDiff (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (M R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    (-1 : S) ^ (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (dimerDiffCycle M R))).val =
      ((M.matchingPerm bIdx wIdx).sign : S) * ((R.matchingPerm bIdx wIdx).sign : S) *
        (∏ e ∈ M.edges, (ε.sign e : S)) * (∏ e ∈ R.edges, (ε.sign e : S)) := by
  rw [kasteleynQuadRefinement_apply, dimerDiffCycle_def, invQuadForm_dimer_diff bIdx wIdx M R]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [neg_one_pow_zmod2_val_add_rk1, neg_one_pow_zmod2_val_add_rk1, neg_one_pow_zmod2_val_add_rk1,
    neg_one_pow_permSignZ2, neg_one_pow_permSignZ2,
    neg_one_pow_sum_dimerChain_mul_bit, neg_one_pow_sum_dimerChain_mul_bit]
  ring

private def bwSumEquiv {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) :
    ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) ≃ ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) where
  toFun
    | Sum.inl (Sum.inl b) => Sum.inl (Sum.inl (bIdx.symm b))
    | Sum.inl (Sum.inr w) => Sum.inr (Sum.inr (wIdx.symm w))
    | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr (bIdx.symm b))
    | Sum.inr (Sum.inr w) => Sum.inr (Sum.inl (wIdx.symm w))
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (bIdx i))
    | Sum.inl (Sum.inr i) => Sum.inr (Sum.inl (bIdx i))
    | Sum.inr (Sum.inl j) => Sum.inr (Sum.inr (wIdx j))
    | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr (wIdx j))
  left_inv := by rintro ((b | w) | (b | w)) <;> simp
  right_inv := by rintro ((i | i) | (j | j)) <;> simp

private lemma list_ofFn_smul_comm {R M : Type*} [CommRing R] [Ring M] [Algebra R M]
    {n : ℕ} (c : Fin n → R) (f : Fin n → M) :
    (List.ofFn fun i : Fin n ↦ c i • f i).prod = (∏ i : Fin n, c i) • (List.ofFn f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ,
      ih (fun i ↦ c i.succ) (fun i ↦ f i.succ), smul_mul_smul_comm]

private lemma list_ofFn_mul_of_comm_rk1 {M : Type*} [Monoid M] :
    ∀ (n : ℕ) (f g : Fin n → M), (∀ a c, Commute (g a) (f c)) →
      (List.ofFn fun k ↦ f k * g k).prod = (List.ofFn f).prod * (List.ofFn g).prod
  | 0, _, _, _ => by simp
  | n + 1, f, g, hcomm => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, list_ofFn_mul_of_comm_rk1 n _ _ (fun a c ↦ hcomm a.succ c.succ)]
    have hc : Commute (g 0) (List.ofFn fun k ↦ f k.succ).prod :=
      Commute.list_prod_right _ _ fun x hx ↦
        let ⟨c, hc⟩ := List.mem_ofFn.mp hx; hc ▸ hcomm 0 c.succ
    set FP := (List.ofFn fun k ↦ f k.succ).prod
    rw [mul_assoc (f 0), ← mul_assoc (g 0), hc.eq, mul_assoc FP, ← mul_assoc (f 0)]

/-- Grassmann product `∏_{i} (-ε(e_i) ψ̄_{b_i} ψ_{w_{σ(i)}})` associated to a dimer cover `M`. -/
noncomputable def dimerGrassmannProd {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) R V)
    (M : DimerCover Γ) (ε : KasteleynSigning Γ) : ExteriorAlgebra R V :=
  (List.ofFn fun i : Fin n ↦
    (-(ε.sign (M.blackEdge (bIdx i)).1 : R)) •
      (ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i)) *
        ExteriorAlgebra.grassmannGen b (Sum.inr (M.toEquiv (bIdx i))))).prod

/-- Definitional unfolding of `dimerGrassmannProd`. -/
theorem dimerGrassmannProd_def {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) R V)
    (M : DimerCover Γ) (ε : KasteleynSigning Γ) :
    dimerGrassmannProd bIdx b M ε =
      (List.ofFn fun i : Fin n ↦
        (-(ε.sign (M.blackEdge (bIdx i)).1 : R)) •
          (ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i)) *
            ExteriorAlgebra.grassmannGen b (Sum.inr (M.toEquiv (bIdx i))))).prod := by
  rfl

/-- Companion Grassmann product `∏_{i} (ε(e_i) ψ̄_{w_{τ(i)}} ψ_{b_i})` associated to the
reference dimer cover `R` in the auxiliary variables `(ψ̄_w, ψ_b)`. -/
noncomputable def refDimerConjGrassmannProd {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) S V)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) : ExteriorAlgebra S V :=
  (List.ofFn fun i : Fin n ↦
    (ε.sign (R.blackEdge (bIdx i)).1 : S) •
      (ExteriorAlgebra.grassmannConjGen b (Sum.inr (R.toEquiv (bIdx i))) *
        ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i)))).prod

/-- Definitional unfolding of `refDimerConjGrassmannProd`. -/
theorem refDimerConjGrassmannProd_def {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) S V)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    refDimerConjGrassmannProd bIdx b R ε =
      (List.ofFn fun i : Fin n ↦
        (ε.sign (R.blackEdge (bIdx i)).1 : S) •
          (ExteriorAlgebra.grassmannConjGen b (Sum.inr (R.toEquiv (bIdx i))) *
            ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i)))).prod := by
  rfl

/-- Sign rewrite between `-ψ_{b_i} ψ̄_{w_{τ(i)}}` and `+ψ̄_{w_{τ(i)}} ψ_{b_i}` in the auxiliary
Grassmann variables. -/
theorem refDimerConjGrassmannProd_eq_neg_swap {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) S V)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    (List.ofFn fun i : Fin n ↦
      (-(ε.sign (R.blackEdge (bIdx i)).1 : S)) •
        (ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inr (R.toEquiv (bIdx i))))).prod =
      refDimerConjGrassmannProd bIdx b R ε := by
  rw [refDimerConjGrassmannProd_def]
  congr 1; congr 1; funext i
  rw [neg_smul, ← smul_neg]
  congr 1
  simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def]
  exact neg_eq_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- Permutation sign expansion of `dimerGrassmannProd`. -/
theorem dimerGrassmannProd_eq_perm_sign {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) R V)
    (M : DimerCover Γ) (ε : KasteleynSigning Γ) :
    dimerGrassmannProd bIdx b M ε =
      (((M.matchingPerm bIdx wIdx).sign : R) * ∏ e ∈ M.edges, (ε.sign e : R)) •
        (List.ofFn fun i : Fin n ↦
          ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx i)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i))).prod := by
  rw [dimerGrassmannProd_def]
  have hflip : ∀ i : Fin n,
      (-(ε.sign (M.blackEdge (bIdx i)).1 : R)) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i)) *
          ExteriorAlgebra.grassmannGen b (Sum.inr (M.toEquiv (bIdx i)))) =
      (ε.sign (M.blackEdge (bIdx i)).1 : R) •
        (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx (M.matchingPerm bIdx wIdx i))) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i))) := fun i ↦ by
    rw [DimerCover.matchingPerm_apply, wIdx.apply_symm_apply, neg_smul, ← smul_neg]
    congr 1
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def]
    exact neg_eq_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := R)
      (b (Sum.inl (Sum.inl (bIdx i))))
      (b (Sum.inr (Sum.inr (M.toEquiv (bIdx i))))))
  simp_rw [hflip, list_ofFn_smul_comm]
  rw [bIdx.prod_comp (fun x ↦ (ε.sign (M.blackEdge x).1 : R)),
    prod_blackEdge_eq_prod_edges M (fun e ↦ (ε.sign e : R))]
  let b1 := b.reindex (bwSumEquiv bIdx wIdx)
  have hperm := ExteriorAlgebra.list_prod_grassmannGen_mul_grassmannConjGen_perm b1
    (l := (List.finRange n).map Sum.inl) ((List.nodup_finRange n).map Sum.inl_injective)
    ((M.matchingPerm bIdx wIdx).sumCongr (1 : Equiv.Perm (Fin n))) fun x hx ↦ by
      rcases x with i | j
      · exact absurd (List.mem_map_of_mem (List.mem_finRange i)) hx
      · rfl
  have hl1 : (((List.finRange n).map Sum.inl).map fun x ↦
      ExteriorAlgebra.grassmannGen b1 (((M.matchingPerm bIdx wIdx).sumCongr 1) x) *
      ExteriorAlgebra.grassmannConjGen b1 x) = List.ofFn fun i : Fin n ↦
        ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx (M.matchingPerm bIdx wIdx i))) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i)) := by
    rw [List.ofFn_eq_map, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def, b1,
      Module.Basis.reindex_apply]; rfl
  have hl2 : (((List.finRange n).map Sum.inl).map fun x ↦
      ExteriorAlgebra.grassmannGen b1 x * ExteriorAlgebra.grassmannConjGen b1 x) =
      List.ofFn fun i : Fin n ↦ ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx i)) *
        ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i)) := by
    rw [List.ofFn_eq_map, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def, b1,
      Module.Basis.reindex_apply]; rfl
  rw [hl1, hl2, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one] at hperm
  rw [hperm, smul_smul, mul_comm]

private theorem refDimerConjGrassmannProd_eq_perm_sign {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) S V)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    refDimerConjGrassmannProd bIdx b R ε =
      (((R.matchingPerm bIdx wIdx).sign : S) * ∏ e ∈ R.edges, (ε.sign e : S)) •
        (List.ofFn fun i : Fin n ↦
          ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx i)) *
            ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i))).prod := by
  rw [refDimerConjGrassmannProd_def]
  have hrw : ∀ i : Fin n,
      (ε.sign (R.blackEdge (bIdx i)).1 : S) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr (R.toEquiv (bIdx i))) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i))) =
      (ε.sign (R.blackEdge (bIdx i)).1 : S) •
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx (R.matchingPerm bIdx wIdx i))) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i))) := fun i ↦ by
    rw [DimerCover.matchingPerm_apply, wIdx.apply_symm_apply]
  simp_rw [hrw, list_ofFn_smul_comm]
  rw [bIdx.prod_comp (fun x ↦ (ε.sign (R.blackEdge x).1 : S)),
    prod_blackEdge_eq_prod_edges R (fun e ↦ (ε.sign e : S))]
  let b1 := b.reindex (bwSumEquiv bIdx wIdx)
  have hperm := ExteriorAlgebra.list_prod_grassmannGen_mul_grassmannConjGen_perm b1
    (l := (List.finRange n).map Sum.inr) ((List.nodup_finRange n).map Sum.inr_injective)
    ((1 : Equiv.Perm (Fin n)).sumCongr (R.matchingPerm bIdx wIdx)) fun x hx ↦ by
      rcases x with i | j
      · rfl
      · exact absurd (List.mem_map_of_mem (List.mem_finRange j)) hx
  have hl1 : (((List.finRange n).map Sum.inr).map fun x ↦
      ExteriorAlgebra.grassmannGen b1
        (((1 : Equiv.Perm (Fin n)).sumCongr (R.matchingPerm bIdx wIdx)) x) *
      ExteriorAlgebra.grassmannConjGen b1 x) = List.ofFn fun i : Fin n ↦
        ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx (R.matchingPerm bIdx wIdx i))) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i)) := by
    rw [List.ofFn_eq_map, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def, b1,
      Module.Basis.reindex_apply]; rfl
  have hl2 : (((List.finRange n).map Sum.inr).map fun x ↦
      ExteriorAlgebra.grassmannGen b1 x * ExteriorAlgebra.grassmannConjGen b1 x) =
      List.ofFn fun i : Fin n ↦ ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx i)) *
        ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i)) := by
    rw [List.ofFn_eq_map, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def, b1,
      Module.Basis.reindex_apply]; rfl
  rw [hl1, hl2, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, one_mul] at hperm
  rw [hperm, smul_smul, mul_comm]

private lemma list_ofFn_pair_reorder {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) R V) :
    (List.ofFn fun i : Fin n ↦
        ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx i)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i))).prod *
      (List.ofFn fun i : Fin n ↦
        ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx i)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i))).prod =
      (List.ofFn fun i : Fin n ↦
        (ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i))) *
        (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx i)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx i)))).prod := by
  have hstep : ∀ i : Fin n,
      (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx i)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i))) *
        (ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx i)) *
          ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i))) =
        (ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i))) *
        (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx i)) *
          ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx i))) := fun i ↦ by
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def]
    set a := ExteriorAlgebra.ι R (b (Sum.inr (Sum.inr (wIdx i))))
    set b' := ExteriorAlgebra.ι R (b (Sum.inl (Sum.inl (bIdx i))))
    set c := ExteriorAlgebra.ι R (b (Sum.inl (Sum.inr (wIdx i))))
    set d := ExteriorAlgebra.ι R (b (Sum.inr (Sum.inl (bIdx i))))
    have hbc : b' * c = -(c * b') :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    have hbd : b' * d = -(d * b') :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    have hc : Commute (a * c) (d * b') := ExteriorAlgebra.commute_ι_mul_ι _ _ _
    rw [← mul_assoc (a * b') c d, mul_assoc a b' c, hbc, mul_neg, neg_mul, ← mul_assoc a c b',
      mul_assoc (a * c) b' d, hbd, mul_neg, neg_neg, hc.eq]
  rw [← list_ofFn_mul_of_comm_rk1 n _ _ (fun _ _ ↦ by
    simp only [ExteriorAlgebra.grassmannGen_def, ExteriorAlgebra.grassmannConjGen_def]
    exact ExteriorAlgebra.commute_ι_mul_ι _ _ _)]
  congr 1; congr 1; funext i; exact hstep i

private lemma coe_finset_prod_center_rk1 {R V α : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (s : Finset α) (f : α → Subalgebra.center R (ExteriorAlgebra R V))
    (hcomm : (↑s : Set α).Pairwise fun i j ↦ Commute (f i : ExteriorAlgebra R V) (f j)) :
    ((∏ i ∈ s, f i : Subalgebra.center R (ExteriorAlgebra R V)) : ExteriorAlgebra R V) =
      s.noncommProd (fun i ↦ (f i : ExteriorAlgebra R V)) hcomm := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Subalgebra.coe_mul, ih]

private lemma list_ofFn_prod_eq_noncommProd_univ {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B)
    (wIdx : Fin n ≃ Γ.W) (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) R V)
    {hcomm : (↑(Finset.univ : Finset (Γ.B ⊕ Γ.W)) : Set (Γ.B ⊕ Γ.W)).Pairwise fun i j ↦
      Commute (ExteriorAlgebra.grassmannGen b i * ExteriorAlgebra.grassmannConjGen b i)
        (ExteriorAlgebra.grassmannGen b j * ExteriorAlgebra.grassmannConjGen b j)} :
    (List.ofFn fun i : Fin n ↦
      (ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i)) *
        ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i))) *
      (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx i)) *
        ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx i)))).prod =
      Finset.univ.noncommProd (fun v : Γ.B ⊕ Γ.W ↦
        ExteriorAlgebra.grassmannGen b v * ExteriorAlgebra.grassmannConjGen b v) hcomm := by
  classical
  let C := Subalgebra.center R (ExteriorAlgebra R V)
  let c : (Γ.B ⊕ Γ.W) → C := fun v ↦
    ⟨ExteriorAlgebra.grassmannGen b v * ExteriorAlgebra.grassmannConjGen b v,
      Subalgebra.mem_center_iff.mpr fun x ↦
        (ExteriorAlgebra.commute_grassmannGen_mul_grassmannConjGen b v v x).symm⟩
  have hprod_coe : ∀ l : List C, (l.map Subtype.val).prod = (l.prod : ExteriorAlgebra R V) :=
    fun l ↦ by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.prod_cons, Subalgebra.coe_mul, ih]
  have h1 : (List.ofFn fun i : Fin n ↦
      (c (Sum.inl (bIdx i)) : ExteriorAlgebra R V) * c (Sum.inr (wIdx i))).prod =
      ((∏ i : Fin n, c (Sum.inl (bIdx i)) * c (Sum.inr (wIdx i)) : C) :
        ExteriorAlgebra R V) := by
    have hmap : (List.ofFn fun i : Fin n ↦
        (c (Sum.inl (bIdx i)) : ExteriorAlgebra R V) * c (Sum.inr (wIdx i))).prod =
        ((List.ofFn fun i : Fin n ↦ c (Sum.inl (bIdx i)) * c (Sum.inr (wIdx i))).prod :
          ExteriorAlgebra R V) := by
      rw [← hprod_coe, List.map_ofFn]; simp only [Function.comp_def, Subalgebra.coe_mul]
    rw [hmap, List.ofFn_eq_map, Fin.prod_univ_def]
  have hprodC : (∏ i : Fin n, c (Sum.inl (bIdx i)) * c (Sum.inr (wIdx i))) =
      ∏ v : Γ.B ⊕ Γ.W, c v := by
    rw [Finset.prod_mul_distrib, bIdx.prod_comp (fun x ↦ c (Sum.inl x)),
      wIdx.prod_comp (fun y ↦ c (Sum.inr y)), Fintype.prod_sum_type]
  change (List.ofFn fun i : Fin n ↦
    (c (Sum.inl (bIdx i)) : ExteriorAlgebra R V) * c (Sum.inr (wIdx i))).prod = _
  rw [h1, hprodC]; exact coe_finset_prod_center_rk1 Finset.univ c hcomm

/-- **Dimer-pair Grassmann identity**: multiplying `dimerGrassmannProd` for `M` and
`refDimerConjGrassmannProd` for `R` reproduces `(-1) ^ q_η([M ⊔ R])` times the ordered top
monomial on `Γ.B ⊕ Γ.W`. -/
theorem dimerPairGrassmann_eq_quadRefinement {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) S V)
    (M R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    dimerGrassmannProd bIdx b M ε * refDimerConjGrassmannProd bIdx b R ε =
      (-1 : S) ^ (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (dimerDiffCycle M R))).val •
        (List.ofFn fun i : Fin n ↦
          (ExteriorAlgebra.grassmannGen b (Sum.inl (bIdx i)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inl (bIdx i))) *
          (ExteriorAlgebra.grassmannGen b (Sum.inr (wIdx i)) *
            ExteriorAlgebra.grassmannConjGen b (Sum.inr (wIdx i)))).prod := by
  rw [dimerGrassmannProd_eq_perm_sign bIdx wIdx b M ε,
    refDimerConjGrassmannProd_eq_perm_sign bIdx wIdx b R ε, smul_mul_smul_comm,
    list_ofFn_pair_reorder bIdx wIdx b, neg_one_pow_kasteleynQuadRefinement_dimerDiff S bIdx wIdx]
  congr 1; ring

/-- **Dimer-pair Berezin evaluation**: the paired Berezin integral of
`dimerGrassmannProd bIdx b M ε * refDimerConjGrassmannProd bIdx b R ε` equals
`(-1) ^ q_η([M ⊔ R])`. -/
theorem berezinIntegral_dimerPairGrassmann_eq_quadRefinement {S V : Type*} [CommRing S]
    [AddCommGroup V] [Module S V] {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis ((Γ.B ⊕ Γ.W) ⊕ (Γ.B ⊕ Γ.W)) S V)
    (M R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    ExteriorAlgebra.berezinPairInt b
        (dimerGrassmannProd bIdx b M ε * refDimerConjGrassmannProd bIdx b R ε) =
      (-1 : S) ^
        (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (dimerDiffCycle M R))).val := by
  have hcomm : (↑(Finset.univ : Finset (Γ.B ⊕ Γ.W)) : Set (Γ.B ⊕ Γ.W)).Pairwise fun i j ↦
      Commute (ExteriorAlgebra.grassmannGen b i * ExteriorAlgebra.grassmannConjGen b i)
        (ExteriorAlgebra.grassmannGen b j * ExteriorAlgebra.grassmannConjGen b j) :=
    fun i _ j _ _ ↦ ExteriorAlgebra.commute_grassmannGen_mul_grassmannConjGen b i i _
  rw [dimerPairGrassmann_eq_quadRefinement bIdx wIdx b M R ε, map_smul,
    list_ofFn_prod_eq_noncommProd_univ bIdx wIdx b (hcomm := hcomm),
    ExteriorAlgebra.berezinPairInt_prod_univ b, smul_eq_mul, mul_one]

/-- Berezin exponential evaluation of `det(kasteleynMatrix)` directly from the edge-weighted
Grassmann sum over all edges of `Γ`. -/
theorem berezinIntegral_kasteleyn_nilpotentExp_eq_det {R V : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (b : Module.Basis (Fin n ⊕ Fin n) R V) (ε : KasteleynSigning Γ) :
    ExteriorAlgebra.berezinPairInt b
      (ExteriorAlgebra.nilpotentExp (R := R)
        (-(∑ e : Γ.E, (ε.sign e : R) •
          (ExteriorAlgebra.grassmannConjGen b (bIdx.symm (Γ.blackEnd e)) *
            ExteriorAlgebra.grassmannGen b (wIdx.symm (Γ.whiteEnd e)))))) =
      (kasteleynMatrix R ε bIdx wIdx).det := by
  have hsum : (∑ e : Γ.E, (ε.sign e : R) •
      (ExteriorAlgebra.grassmannConjGen b (bIdx.symm (Γ.blackEnd e)) *
        ExteriorAlgebra.grassmannGen b (wIdx.symm (Γ.whiteEnd e)))) =
      ∑ i : Fin n, ∑ j : Fin n, (kasteleynMatrix R ε bIdx wIdx i j) •
        (ExteriorAlgebra.grassmannConjGen b i * ExteriorAlgebra.grassmannGen b j) := by
    rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n ↦
      (kasteleynMatrix R ε bIdx wIdx p.1 p.2) •
        (ExteriorAlgebra.grassmannConjGen b p.1 * ExteriorAlgebra.grassmannGen b p.2))]
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset Γ.E)
      (fun e : Γ.E ↦ (bIdx.symm (Γ.blackEnd e), wIdx.symm (Γ.whiteEnd e)))
      (fun e : Γ.E ↦ (ε.sign e : R) •
        (ExteriorAlgebra.grassmannConjGen b (bIdx.symm (Γ.blackEnd e)) *
          ExteriorAlgebra.grassmannGen b (wIdx.symm (Γ.whiteEnd e))))
    rw [← hfib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [kasteleynMatrix_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨hb, hw⟩ := (Finset.mem_filter.mp he).2
    rw [hb, hw]
  rw [hsum, berezinIntegral_nilpotentExp_eq_det]

end GrassmannAndWinding

/-! ### 4. Rank-1 Kasteleyn Theorem on Surfaces -/

section RankOneTheorem

/-- Reference sign factor `(-1)^τ ∏_{e ∈ R} ε_e ∈ ℤˣ` associated to a reference matching `R`
and Kasteleyn signing `ε` under vertex labelings `bIdx, wIdx`. -/
noncomputable def refSign₁ {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ)
    (ε : KasteleynSigning Γ) : ℤˣ :=
  (R.matchingPerm bIdx wIdx).sign * ∏ e ∈ R.edges, ε.sign e

/-- Definitional unfolding of `refSign₁`. -/
theorem refSign₁_def {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ)
    (ε : KasteleynSigning Γ) :
    refSign₁ bIdx wIdx R ε = (R.matchingPerm bIdx wIdx).sign * ∏ e ∈ R.edges, ε.sign e := by
  rfl

/-- Covariance of `refSign₁` under vertex gauge transformations `(gB, gW)`. -/
theorem refSign₁_gauge {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ)
    (gB : Γ.B → ℤˣ) (gW : Γ.W → ℤˣ) (ε : KasteleynSigning Γ) :
    refSign₁ bIdx wIdx R (gaugeKasteleynSigning gB gW ε) =
      (∏ b : Γ.B, gB b) * (∏ w : Γ.W, gW w) * refSign₁ bIdx wIdx R ε := by
  rw [refSign₁_def, refSign₁_def]
  have h1 : ∀ e ∈ R.edges, (gaugeKasteleynSigning gB gW ε).sign e =
      gB (Γ.blackEnd e) * gW (Γ.whiteEnd e) * ε.sign e := fun e _ ↦ by
    rw [gaugeKasteleynSigning_sign, mul_assoc, mul_comm (ε.sign e), ← mul_assoc]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hB : (∏ e ∈ R.edges, gB (Γ.blackEnd e)) = ∏ b : Γ.B, gB b := by
    rw [← prod_blackEdge_eq_prod_edges R (fun e ↦ gB (Γ.blackEnd e))]
    exact Finset.prod_congr rfl fun b _ ↦ congrArg gB (R.blackEdge b).2
  have hW : (∏ e ∈ R.edges, gW (Γ.whiteEnd e)) = ∏ w : Γ.W, gW w := by
    rw [← prod_blackEdge_eq_prod_edges R (fun e ↦ gW (Γ.whiteEnd e))]
    simpa [DimerCover.toEquiv_apply] using Fintype.prod_equiv R.toEquiv _ _ fun _ ↦ rfl
  rw [hB, hW, mul_left_comm ((R.matchingPerm bIdx wIdx).sign), mul_assoc]

/-- When `ε` equals `+1` on all edges of `R`, `refSign₁` depends only on `R.matchingPerm`. -/
theorem refSign₁_eq_of_sign_eq_one {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ)
    (ε : KasteleynSigning Γ) (hR : ∀ e ∈ R.edges, ε.sign e = 1) :
    refSign₁ bIdx wIdx R ε = (R.matchingPerm bIdx wIdx).sign := by
  rw [refSign₁_def, Finset.prod_eq_one hR, mul_one]

/-- **Rank-1 Kasteleyn theorem on surfaces**: over any commutative ring `S`, the Kasteleyn
determinant equals `refSign₁ bIdx wIdx R ε` times the spin-weighted sum over dimer covers of `Γ`.
-/
theorem det_kasteleynMatrix_eq_spin_sum (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    (kasteleynMatrix S ε bIdx wIdx).det =
      (refSign₁ bIdx wIdx R ε : S) *
        ∑ M : DimerCover Γ,
          (-1 : S) ^
            (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (dimerDiffCycle M R))).val := by
  rw [det_kasteleynMatrix_eq_sum_dimerCover, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [neg_one_pow_kasteleynQuadRefinement_dimerDiff S bIdx wIdx M R ε, refSign₁_def,
    units_int_cast_mul, units_int_cast_prod]
  have hr_sq : ((R.matchingPerm bIdx wIdx).sign : S) *
      ((R.matchingPerm bIdx wIdx).sign : S) = 1 := units_int_cast_sq S _
  have he_sq : (∏ e ∈ R.edges, (ε.sign e : S)) * (∏ e ∈ R.edges, (ε.sign e : S)) = 1 := by
    rw [← units_int_cast_prod]; exact units_int_cast_sq S _
  have hring : ((M.matchingPerm bIdx wIdx).sign : S) * ∏ e ∈ M.edges, (ε.sign e : S) =
      (((M.matchingPerm bIdx wIdx).sign : S) * ∏ e ∈ M.edges, (ε.sign e : S)) *
        ((((R.matchingPerm bIdx wIdx).sign : S) * ((R.matchingPerm bIdx wIdx).sign : S)) *
          ((∏ e ∈ R.edges, (ε.sign e : S)) * (∏ e ∈ R.edges, (ε.sign e : S)))) := by
    rw [hr_sq, he_sq, mul_one, mul_one]
  rw [hring]; ring

/-- Specialization of `det_kasteleynMatrix_eq_spin_sum` over `ℤ`. -/
theorem det_kasteleynMatrix_int_eq_spin_sum
    {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    (kasteleynMatrix ℤ ε bIdx wIdx).det =
      (refSign₁ bIdx wIdx R ε : ℤ) *
        ∑ M : DimerCover Γ,
          (-1 : ℤ) ^
            (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (dimerDiffCycle M R))).val :=
  det_kasteleynMatrix_eq_spin_sum ℤ bIdx wIdx R ε

end RankOneTheorem

/-! ### 5. Planar Kasteleyn Theorem and Higher-Genus Surface Dimer Counts -/

section PlanarAndSurfaceCounts

/-- **Planar Kasteleyn theorem**: on a connected genus-zero bipartite ribbon graph `Γ`,
`SurfaceHomologyZ2 Γ` is trivial, so every `q_η([M ⊔ R]) = 0` and the Kasteleyn determinant
equals `refSign₁ bIdx wIdx R ε * Fintype.card (DimerCover Γ)`. -/
theorem det_kasteleynMatrix_of_genus_zero (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) (hgenus : Γ.genus = 0)
    {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    (kasteleynMatrix S ε bIdx wIdx).det =
      (refSign₁ bIdx wIdx R ε : S) * (Fintype.card (DimerCover Γ) : S) := by
  have hfin0 : Module.finrank (ZMod 2) (SurfaceHomologyZ2 Γ) = 0 := by
    rw [finrank_surfaceHomologyZ2 hΓ, hgenus, mul_zero]
  have _ : Subsingleton (SurfaceHomologyZ2 Γ) := Module.finrank_zero_iff.mp hfin0
  rw [det_kasteleynMatrix_eq_spin_sum S bIdx wIdx R ε]
  congr 1
  have hterm : ∀ M : DimerCover Γ,
      (-1 : S) ^ (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (dimerDiffCycle M R))).val =
        1 := fun M ↦ by
    have hz : toSurfaceHomology Γ (dimerDiffCycle M R) = 0 := Subsingleton.elim _ _
    rw [hz, QuadraticRefinement.map_zero, ZMod.val_zero, pow_zero]
  simp_rw [hterm]; simp

/-- **Unsigned planar Kasteleyn theorem**: on a connected genus-zero bipartite ribbon graph `Γ`,
the absolute value `(kasteleynMatrix ℤ ε bIdx wIdx).det.natAbs` equals the exact number of dimer
covers `Fintype.card (DimerCover Γ)`. -/
theorem natAbs_det_kasteleynMatrix_of_genus_zero
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) (hgenus : Γ.genus = 0)
    {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (ε : KasteleynSigning Γ) :
    (kasteleynMatrix ℤ ε bIdx wIdx).det.natAbs = Fintype.card (DimerCover Γ) := by
  by_cases hne : Nonempty (DimerCover Γ)
  · obtain ⟨R⟩ := hne
    rw [det_kasteleynMatrix_of_genus_zero ℤ hΓ hgenus bIdx wIdx R ε, Int.natAbs_mul]
    rcases Int.units_eq_one_or (refSign₁ bIdx wIdx R ε) with h | h <;> rw [h] <;> simp
  · have hzero : Fintype.card (DimerCover Γ) = 0 :=
      @Fintype.card_eq_zero _ _ (not_nonempty_iff.mp hne)
    rw [det_kasteleynMatrix_eq_sum_dimerCover ℤ ε bIdx wIdx,
      Finset.sum_eq_zero (fun M _ ↦ False.elim (hne ⟨M⟩)), Int.natAbs_zero, hzero]

/-- Number `Z_ξ` of dimer covers `M` whose symmetric difference `[M ⊔ R]` with a reference
dimer cover `R` represents the homology class `ξ ∈ H_1(Σ, ZMod 2)`. -/
noncomputable def homologyDimerCount {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (ξ : SurfaceHomologyZ2 Γ) : ℕ :=
  Fintype.card {M : DimerCover Γ // toSurfaceHomology Γ (dimerDiffCycle M R) = ξ}

/-- Definitional unfolding of `homologyDimerCount`. -/
theorem homologyDimerCount_def {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (ξ : SurfaceHomologyZ2 Γ) :
    homologyDimerCount R ξ =
      Fintype.card {M : DimerCover Γ // toSurfaceHomology Γ (dimerDiffCycle M R) = ξ} := by
  rfl

/-- Partitioning `DimerCover Γ` by `[M ⊔ R] ∈ H_1(Σ, ZMod 2)` sums `homologyDimerCount R ξ` to
`Fintype.card (DimerCover Γ)`. -/
theorem sum_homologyDimerCount {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ) :
    ∑ ξ : SurfaceHomologyZ2 Γ, homologyDimerCount R ξ = Fintype.card (DimerCover Γ) := by
  simp_rw [homologyDimerCount_def, ← Fintype.card_sigma]
  exact Fintype.card_congr
    (Equiv.sigmaFiberEquiv fun M : DimerCover Γ ↦ toSurfaceHomology Γ (dimerDiffCycle M R))

/-- Gauge-fixed Kasteleyn signing realizing a spin quadratic refinement `η`, taking value `+1` on
every edge of the reference matching `R`. -/
noncomputable def signingOfSpin {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) : KasteleynSigning Γ :=
  (exists_kasteleynSigning_ref_one R η).choose

/-- Definitional unfolding of `signingOfSpin`. -/
theorem signingOfSpin_def {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) :
    signingOfSpin R η = (exists_kasteleynSigning_ref_one R η).choose := by
  rfl

/-- `signingOfSpin R η` realizes the spin quadratic refinement `η`. -/
@[simp]
theorem kasteleynQuadRefinement_signingOfSpin {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) :
    kasteleynQuadRefinement R (signingOfSpin R η) = η :=
  (exists_kasteleynSigning_ref_one R η).choose_spec.1

/-- `signingOfSpin R η` evaluates to `+1` on every edge of `R.edges`. -/
@[simp]
theorem signingOfSpin_sign_of_mem {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) {e : Γ.E} (he : e ∈ R.edges) :
    (signingOfSpin R η).sign e = 1 :=
  (exists_kasteleynSigning_ref_one R η).choose_spec.2 e he

/-- Because `signingOfSpin R η` is gauge-fixed to `+1` on `R.edges`, `refSign₁` is independent
of `η` and equals `(R.matchingPerm bIdx wIdx).sign`. -/
@[simp]
theorem refSign₁_signingOfSpin {Γ : BipartiteRibbonGraph.{u}} {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) :
    refSign₁ bIdx wIdx R (signingOfSpin R η) = (R.matchingPerm bIdx wIdx).sign :=
  refSign₁_eq_of_sign_eq_one bIdx wIdx R (signingOfSpin R η)
    (fun _ he ↦ signingOfSpin_sign_of_mem R η he)

private lemma det_signingOfSpin_eq_homology_sum (S : Type*) [CommRing S]
    {Γ : BipartiteRibbonGraph.{u}} {n : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) (η : QuadraticRefinement (surfaceIntersectionForm Γ)) :
    (kasteleynMatrix S (signingOfSpin R η) bIdx wIdx).det =
      ((R.matchingPerm bIdx wIdx).sign : S) *
        ∑ ξ : SurfaceHomologyZ2 Γ, (-1 : S) ^ (η ξ).val * (homologyDimerCount R ξ : S) := by
  classical
  rw [det_kasteleynMatrix_eq_spin_sum S bIdx wIdx R (signingOfSpin R η), refSign₁_signingOfSpin,
    kasteleynQuadRefinement_signingOfSpin]
  congr 1
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (DimerCover Γ))
    (fun M ↦ toSurfaceHomology Γ (dimerDiffCycle M R))
    (fun M ↦ (-1 : S) ^ (η (toSurfaceHomology Γ (dimerDiffCycle M R))).val)]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Finset.sum_congr rfl (fun M hM ↦ by rw [(Finset.mem_filter.mp hM).2]),
    Finset.sum_const, nsmul_eq_mul, mul_comm, homologyDimerCount_def, Fintype.card_subtype]

private lemma spin_orthogonality_homology (S : Type*) [CommRing S] [Invertible (2 : S)]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) (ξ₁ ξ₂ : SurfaceHomologyZ2 Γ) :
    ∑ η : QuadraticRefinement (surfaceIntersectionForm Γ),
      (-1 : S) ^ (η ξ₁).val * (-1 : S) ^ (η ξ₂).val =
      if ξ₁ = ξ₂ then (2 : S) ^ (2 * Γ.genus) else 0 := by
  obtain ⟨η₀⟩ := QuadraticRefinement.exists_quadraticRefinement (surfaceIntersectionForm_isAlt Γ)
  let hB_nd := surfaceIntersectionForm_nondegenerate hΓ
  let e := toHomology hB_nd η₀
  let A := spinPairingMatrix S hB_nd η₀
  have h2 : IsUnit (2 : S) := isUnit_of_invertible (2 : S)
  have hA : ∀ η ξ : QuadraticRefinement (surfaceIntersectionForm Γ),
      A η ξ = (-1 : S) ^ (η (e ξ)).val := fun η ξ ↦ spinPairingMatrix_apply S hB_nd η₀ η ξ
  have hleft : A * A⁻¹ = 1 := by
    ext η η'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinv_eq : ∀ ξ, A⁻¹ ξ η' = Ring.inverse ((2 : S) ^ (2 * Γ.genus)) *
        (-1 : S) ^ (η' (e ξ)).val := fun ξ ↦ surfaceSpinPairingMatrix_inv_apply S hΓ h2 η₀ ξ η'
    simp_rw [hinv_eq, hA, mul_left_comm ((-1 : S) ^ (η (e _)).val), ← Finset.mul_sum]
    by_cases h : η = η'
    · subst h; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      have hsq : ∀ ξ, (-1 : S) ^ (η (e ξ)).val * (-1 : S) ^ (η (e ξ)).val = 1 := fun ξ ↦ by
        rcases zmod2_eq_zero_or_one_rk1 (η (e ξ)) with hz | hz <;>
          simp [hz, ZMod.val_one, ZMod.val_zero]
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, card_surfaceSpinStructure hΓ,
        nsmul_eq_mul, mul_one]
      rw [show ((2 ^ (2 * Γ.genus) : ℕ) : S) = (2 : S) ^ (2 * Γ.genus) by push_cast; rfl]
      exact Ring.inverse_mul_cancel _ (h2.pow _)
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
      have horth := surfaceSpinPairingMatrix_row_orthogonal S hΓ η₀ h
      simp only [spinPairingMatrix_apply] at horth
      change Ring.inverse ((2 : S) ^ (2 * Γ.genus)) *
        ∑ ξ : QuadraticRefinement (surfaceIntersectionForm Γ),
          (-1 : S) ^ (η (e ξ)).val * (-1 : S) ^ (η' (e ξ)).val = 0
      rw [horth, mul_zero]
  have hdet : IsUnit A.det := isUnit_iff_exists_inv.mpr
    ⟨A⁻¹.det, by rw [← Matrix.det_mul, hleft, Matrix.det_one]⟩
  have hentry := congrArg (fun M : Matrix _ _ S ↦ M (e.symm ξ₁) (e.symm ξ₂))
    (Matrix.nonsing_inv_mul A hdet)
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  have hinv_eq : ∀ η, A⁻¹ (e.symm ξ₁) η =
      Ring.inverse ((2 : S) ^ (2 * Γ.genus)) * (-1 : S) ^ (η ξ₁).val := fun η ↦ by
    rw [surfaceSpinPairingMatrix_inv_apply S hΓ h2 η₀ (e.symm ξ₁) η, e.apply_symm_apply]
  have hA_eq : ∀ η, A η (e.symm ξ₂) = (-1 : S) ^ (η ξ₂).val := fun η ↦ by
    rw [hA, e.apply_symm_apply]
  simp_rw [hinv_eq, hA_eq, mul_assoc, ← Finset.mul_sum] at hentry
  have hm := congrArg ((2 : S) ^ (2 * Γ.genus) * ·) hentry
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (h2.pow _), one_mul] at hm
  rw [hm]; simp only [e.symm.injective.eq_iff]; split_ifs <;> simp

/-- **Homology-class dimer count**: on any connected surface graph `Γ`, the number of dimer
covers `Z_ξ` in homology class `ξ ∈ H_1(Σ, ZMod 2)` is recovered by inverting the spin pairing
matrix against the gauge-fixed Kasteleyn determinants. -/
theorem homologyDimerCount_eq_spin_sum (S : Type*) [CommRing S] [Invertible (2 : S)]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ)
    (ξ : SurfaceHomologyZ2 Γ) :
    (homologyDimerCount R ξ : S) =
      ((R.matchingPerm bIdx wIdx).sign : S) * (⅟(2 : S)) ^ (2 * Γ.genus) *
        ∑ η : QuadraticRefinement (surfaceIntersectionForm Γ),
          (-1 : S) ^ (η ξ).val * (kasteleynMatrix S (signingOfSpin R η) bIdx wIdx).det := by
  have hmul : ∀ η : QuadraticRefinement (surfaceIntersectionForm Γ),
      (-1 : S) ^ (η ξ).val * (kasteleynMatrix S (signingOfSpin R η) bIdx wIdx).det =
      ((R.matchingPerm bIdx wIdx).sign : S) *
        ∑ ξ' : SurfaceHomologyZ2 Γ,
          ((-1 : S) ^ (η ξ).val * (-1 : S) ^ (η ξ').val) * (homologyDimerCount R ξ' : S) :=
    fun η ↦ by
      rw [det_signingOfSpin_eq_homology_sum S bIdx wIdx R η,
        mul_left_comm ((-1 : S) ^ (η ξ).val) _, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun ξ' _ ↦ by ring
  simp_rw [hmul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, spin_orthogonality_homology S hΓ ξ, ite_mul, zero_mul,
    Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ ξ) h)]
  have hsign_sq : ((R.matchingPerm bIdx wIdx).sign : S) *
      ((R.matchingPerm bIdx wIdx).sign : S) = 1 := units_int_cast_sq S _
  have htwo_inv : (⅟(2 : S)) ^ (2 * Γ.genus) * (2 : S) ^ (2 * Γ.genus) = 1 := by
    rw [← mul_pow, invOf_mul_self, one_pow]
  have hring : ((R.matchingPerm bIdx wIdx).sign : S) * (⅟(2 : S)) ^ (2 * Γ.genus) *
      (((R.matchingPerm bIdx wIdx).sign : S) *
        ((2 : S) ^ (2 * Γ.genus) * (homologyDimerCount R ξ : S))) =
      (((R.matchingPerm bIdx wIdx).sign : S) * ((R.matchingPerm bIdx wIdx).sign : S)) *
        ((⅟(2 : S)) ^ (2 * Γ.genus) * (2 : S) ^ (2 * Γ.genus)) *
        (homologyDimerCount R ξ : S) := by ring
  rw [hring, hsign_sq, htwo_inv, one_mul, one_mul]

/-- **Surface dimer count Arf sum formula**: on any connected surface graph `Γ`, the total number
of dimer covers equals `± (1 / 2^g) ∑_η Arf(η) det(K_η)` over all `2^(2g)` spin structures `η`,
using gauge-fixed Kasteleyn signings `signingOfSpin R η`. -/
theorem card_dimerCover_eq_arf_sum (S : Type*) [CommRing S] [Invertible (2 : S)]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) {n : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ) :
    (Fintype.card (DimerCover Γ) : S) =
      ((R.matchingPerm bIdx wIdx).sign : S) * (⅟(2 : S)) ^ Γ.genus *
        ∑ η : QuadraticRefinement (surfaceIntersectionForm Γ),
          arfInvariant S Γ.genus η *
            (kasteleynMatrix S (signingOfSpin R η) bIdx wIdx).det := by
  rw [show (Fintype.card (DimerCover Γ) : S) = ∑ ξ : SurfaceHomologyZ2 Γ,
    (homologyDimerCount R ξ : S) by rw [← Nat.cast_sum, sum_homologyDimerCount]]
  simp_rw [homologyDimerCount_eq_spin_sum S hΓ bIdx wIdx R, ← Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
  have harf_eq : ∀ η : QuadraticRefinement (surfaceIntersectionForm Γ),
      (∑ ξ : SurfaceHomologyZ2 Γ, (-1 : S) ^ (η ξ).val) =
        (2 : S) ^ Γ.genus * arfInvariant S Γ.genus η := fun η ↦ by
    rw [arfInvariant_def]
    have hgauss : (arfGaussSum η : S) = ∑ ξ : SurfaceHomologyZ2 Γ, (-1 : S) ^ (η ξ).val := by
      rw [arfGaussSum_def, Int.cast_sum]; exact Finset.sum_congr rfl fun ξ _ ↦ by simp
    rw [hgauss, ← mul_assoc, ← mul_pow, mul_invOf_self, one_pow, one_mul]
  simp_rw [harf_eq, mul_assoc]
  rw [← Finset.mul_sum]
  have hpow : (⅟(2 : S)) ^ (2 * Γ.genus) * (2 : S) ^ Γ.genus = (⅟(2 : S)) ^ Γ.genus := by
    rw [two_mul, pow_add, mul_assoc, ← mul_pow, invOf_mul_self, one_pow, mul_one]
  rw [← mul_assoc (⅟(2 : S) ^ _), hpow]

end PlanarAndSurfaceCounts

/-! ### 6. Non-Vacuity Verification on `torusDessin` (`g = 1`) -/

section TorusNonVacuity

private lemma torusDessin_black_uniq (b₁ b₂ : BipartiteRibbonGraph.torusDessin.B) : b₁ = b₂ :=
  (Fintype.card_le_one_iff.mp BipartiteRibbonGraph.card_B_torusDessin.le) b₁ b₂

private lemma torusDessin_white_uniq (w₁ w₂ : BipartiteRibbonGraph.torusDessin.W) : w₁ = w₂ :=
  (Fintype.card_le_one_iff.mp BipartiteRibbonGraph.card_W_torusDessin.le) w₁ w₂

private noncomputable def torusDimerOfFin4 (e : Fin 4) :
    DimerCover BipartiteRibbonGraph.torusDessin where
  edges := {(e : BipartiteRibbonGraph.torusDessin.E)}
  existsUnique_black _b := ⟨e, ⟨Finset.mem_singleton_self _, torusDessin_black_uniq _ _⟩,
    fun _ ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩
  existsUnique_white _w := ⟨e, ⟨Finset.mem_singleton_self _, torusDessin_white_uniq _ _⟩,
    fun _ ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩

private noncomputable def torusDimerEquivFin4 :
    DimerCover BipartiteRibbonGraph.torusDessin ≃ Fin 4 where
  toFun M := (M.blackEdge (BipartiteRibbonGraph.torusDessin.blackEnd (0 : Fin 4))).1
  invFun := torusDimerOfFin4
  left_inv M := by
    ext e; let b₀ := BipartiteRibbonGraph.torusDessin.blackEnd (0 : Fin 4)
    change e ∈ ({(M.blackEdge b₀).1} : Finset BipartiteRibbonGraph.torusDessin.E) ↔ e ∈ M.edges
    rw [Finset.mem_singleton]
    exact ⟨fun he ↦ he ▸ M.blackEdge_mem b₀,
      fun he ↦ M.eq_blackEdge_of_mem he (torusDessin_black_uniq _ _)⟩
  right_inv e :=
    ((torusDimerOfFin4 e).eq_blackEdge_of_mem (Finset.mem_singleton_self _)
      (torusDessin_black_uniq _ _)).symm

/-- `TauCeti.BipartiteRibbonGraph.torusDessin` has exactly `4` dimer covers. -/
theorem card_dimerCover_torusDessin :
    Fintype.card (DimerCover BipartiteRibbonGraph.torusDessin) = 4 := by
  rw [Fintype.card_congr torusDimerEquivFin4, Fintype.card_fin]

/-- Explicit `1 × 1` determinant evaluation on `torusDessin` for any Kasteleyn signing `ε`. -/
theorem det_kasteleynMatrix_torusDessin_eq_sum (S : Type*) [CommRing S]
    (ε : KasteleynSigning BipartiteRibbonGraph.torusDessin)
    (bIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.B)
    (wIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.W) :
    (kasteleynMatrix S ε bIdx wIdx).det = ∑ e : Fin 4, (ε.sign e : S) := by
  rw [Matrix.det_fin_one, kasteleynMatrix_apply]
  have hfilt : Finset.univ.filter (fun e : BipartiteRibbonGraph.torusDessin.E ↦
      bIdx.symm (BipartiteRibbonGraph.torusDessin.blackEnd e) = 0 ∧
      wIdx.symm (BipartiteRibbonGraph.torusDessin.whiteEnd e) = 0) = Finset.univ := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨bIdx.injective (by rw [bIdx.apply_symm_apply]; exact torusDessin_black_uniq _ _),
      wIdx.injective (by rw [wIdx.apply_symm_apply]; exact torusDessin_white_uniq _ _)⟩
  rw [hfilt]; rfl

/-- Exact Kasteleyn determinant of `torusOddSigning` on `torusDessin` over `ℤ`:
`1 - 1 - 1 - 1 = -2`. -/
theorem det_kasteleynMatrix_torusDessin_torusOddSigning
    (bIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.B)
    (wIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.W) :
    (kasteleynMatrix ℤ torusOddSigning bIdx wIdx).det = -2 := by
  have h : (∑ e : Fin 4, ((torusOddSigning.sign e : ℤˣ) : ℤ)) =
      ∑ e : Fin 4, ((![(1 : ℤˣ), -1, -1, -1] e : ℤˣ) : ℤ) :=
    Finset.sum_congr rfl fun e _ ↦ congrArg Units.val (torusOddSigning_sign e)
  exact (det_kasteleynMatrix_torusDessin_eq_sum ℤ torusOddSigning bIdx wIdx).trans
    (h.trans (by decide))

private lemma torusDessin_homology_inj (R : DimerCover BipartiteRibbonGraph.torusDessin) :
    Function.Injective fun M : DimerCover BipartiteRibbonGraph.torusDessin ↦
      toSurfaceHomology BipartiteRibbonGraph.torusDessin (dimerDiffCycle M R) := by
  let toEdge : Fin 4 → BipartiteRibbonGraph.torusDessin.E := fun x ↦ x
  intro M₁ M₂ h
  have hdiff : dimerDiffCycle M₁ R - dimerDiffCycle M₂ R ∈
      BoundarySubmodule BipartiteRibbonGraph.torusDessin := by
    rw [← toSurfaceHomology_eq_zero_iff, map_sub]; exact sub_eq_zero.mpr h
  obtain ⟨u, hu⟩ := (mem_boundarySubmodule_iff BipartiteRibbonGraph.torusDessin).mp hdiff
  have hsum_eq : ∀ e : Fin 4, dimerChain M₁ (toEdge e) + dimerChain M₂ (toEdge e) =
      u (Quotient.mk'' (toEdge e)) +
        u (Quotient.mk'' (BipartiteRibbonGraph.torusDessin.rotW (toEdge e))) := fun e ↦ by
    have hc := congrFun hu (toEdge e)
    change (chainBoundary2 BipartiteRibbonGraph.torusDessin) u (toEdge e) =
      (dimerChain M₁ (toEdge e) + dimerChain R (toEdge e)) -
        (dimerChain M₂ (toEdge e) + dimerChain R (toEdge e)) at hc
    rw [chainBoundary2_apply] at hc
    rw [hc, add_sub_add_right_eq_sub, sub_eq_add_neg, CharTwo.neg_eq]
  have hface_rot2 : ∀ e : Fin 4,
      (Quotient.mk'' (toEdge ((finRotate 4 ^ 2) e)) :
        BipartiteRibbonGraph.torusDessin.Face) = Quotient.mk'' (toEdge e) := fun e ↦
    Quotient.sound ⟨1, by
      have hfp : BipartiteRibbonGraph.torusDessin.facePerm = (finRotate 4 ^ 2)⁻¹ := by
        rw [BipartiteRibbonGraph.facePerm_def]; rfl
      rw [zpow_one]
      change BipartiteRibbonGraph.torusDessin.facePerm (toEdge ((finRotate 4 ^ 2) e)) = toEdge e
      rw [hfp]; exact (finRotate 4 ^ 2).symm_apply_apply e⟩
  have hconst : ∀ e : Fin 4,
      u (Quotient.mk'' (toEdge e)) +
        u (Quotient.mk'' (BipartiteRibbonGraph.torusDessin.rotW (toEdge e))) =
      u (Quotient.mk'' (toEdge 0)) +
        u (Quotient.mk'' (BipartiteRibbonGraph.torusDessin.rotW (toEdge 0))) := fun e ↦ by
    have he0 : Quotient.mk'' (toEdge 0) = Quotient.mk'' (toEdge 2) := (hface_rot2 0).symm
    have he1 : Quotient.mk'' (toEdge 1) = Quotient.mk'' (toEdge 3) := (hface_rot2 1).symm
    change u (Quotient.mk'' (toEdge e)) + u (Quotient.mk'' (toEdge (finRotate 4 e))) =
      u (Quotient.mk'' (toEdge 0)) + u (Quotient.mk'' (toEdge 1))
    fin_cases e
    · rfl
    · change u (Quotient.mk'' (toEdge 1)) + u (Quotient.mk'' (toEdge 2)) = _; rw [he0, add_comm]
    · change u (Quotient.mk'' (toEdge 2)) + u (Quotient.mk'' (toEdge 3)) = _; rw [he0, he1]
    · change u (Quotient.mk'' (toEdge 3)) + u (Quotient.mk'' (toEdge 0)) = _; rw [he1, add_comm]
  have hchain_const : ∀ e : Fin 4, dimerChain M₁ (toEdge e) + dimerChain M₂ (toEdge e) =
      dimerChain M₁ (toEdge 0) + dimerChain M₂ (toEdge 0) := fun e ↦ by
    rw [hsum_eq e, hconst e, ← hsum_eq 0]
  obtain ⟨x, rfl⟩ := torusDimerEquivFin4.symm.surjective M₁
  obtain ⟨y, rfl⟩ := torusDimerEquivFin4.symm.surjective M₂
  have hm_e : ∀ (z e : Fin 4),
      dimerChain (torusDimerEquivFin4.symm z) (toEdge e) = if e = z then (1 : ZMod 2) else 0 :=
    fun z e ↦ by
      change dimerChain (torusDimerOfFin4 z) (toEdge e) = _
      rw [dimerChain_apply]
      change (if toEdge e ∈ ({toEdge z} : Finset BipartiteRibbonGraph.torusDessin.E)
        then (1 : ZMod 2) else 0) = _
      simp only [Finset.mem_singleton]
      by_cases h : e = z <;> simp only [h, show toEdge e = toEdge z ↔ e = z from Iff.rfl,
        ↓reduceIte]
  simp_rw [hm_e] at hchain_const
  congr 1; fin_cases x <;> fin_cases y
  all_goals first | rfl | (
    have hc1 := hchain_const 1; have hc2 := hchain_const 2; have hc3 := hchain_const 3
    exfalso; revert hc1 hc2 hc3; decide)

private noncomputable def torusDimerHomologyEquiv
    (R : DimerCover BipartiteRibbonGraph.torusDessin) :
    DimerCover BipartiteRibbonGraph.torusDessin ≃
      SurfaceHomologyZ2 BipartiteRibbonGraph.torusDessin :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨torusDessin_homology_inj R, by
      let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [card_dimerCover_torusDessin,
        Module.card_eq_pow_finrank (K := ZMod 2)
          (V := SurfaceHomologyZ2 BipartiteRibbonGraph.torusDessin),
        ZMod.card, finrank_surfaceHomologyZ2 BipartiteRibbonGraph.isConnected_torusDessin,
        BipartiteRibbonGraph.genus_torusDessin]
      decide⟩)

private lemma torusDessin_det_eq_twice_arf (bIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.B)
    (wIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.W)
    (R : DimerCover BipartiteRibbonGraph.torusDessin)
    (ε : KasteleynSigning BipartiteRibbonGraph.torusDessin)
    (hR : ∀ e ∈ R.edges, ε.sign e = 1) :
    (kasteleynMatrix ℚ ε bIdx wIdx).det =
      2 * arfInvariant ℚ BipartiteRibbonGraph.torusDessin.genus
        (kasteleynQuadRefinement R ε) := by
  rw [det_kasteleynMatrix_eq_spin_sum ℚ bIdx wIdx R ε]
  have href : refSign₁ bIdx wIdx R ε = 1 := by
    rw [refSign₁_eq_of_sign_eq_one bIdx wIdx R ε hR,
      show R.matchingPerm bIdx wIdx = 1 from Subsingleton.elim _ _, Equiv.Perm.sign_one]
  rw [href, Units.val_one, Int.cast_one, one_mul]
  have hsum : (∑ M : DimerCover BipartiteRibbonGraph.torusDessin,
      (-1 : ℚ) ^ (kasteleynQuadRefinement R ε
        (toSurfaceHomology BipartiteRibbonGraph.torusDessin (dimerDiffCycle M R))).val) =
      (arfGaussSum (kasteleynQuadRefinement R ε) : ℚ) := by
    rw [arfGaussSum_def, Int.cast_sum]
    refine Fintype.sum_equiv (torusDimerHomologyEquiv R) _ _ fun M ↦ ?_
    change (-1 : ℚ) ^ (kasteleynQuadRefinement R ε ((torusDimerHomologyEquiv R) M)).val = _
    simp
  rw [hsum, arfInvariant_def, BipartiteRibbonGraph.genus_torusDessin, pow_one, ← mul_assoc]
  norm_num

/-- Magnitude of the Kasteleyn determinant of `torusOddSigning` on `torusDessin` equals `2`. -/
theorem natAbs_det_kasteleynMatrix_torusDessin_torusOddSigning
    (bIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.B)
    (wIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.W) :
    (kasteleynMatrix ℤ torusOddSigning bIdx wIdx).det.natAbs = 2 := by
  obtain ⟨gB, hgB⟩ := exists_gaugeKasteleynSigning_one_on_ref torusRefDimer torusOddSigning
  let ε' := gaugeKasteleynSigning gB (fun _ ↦ 1) torusOddSigning
  have h2 := torusDessin_det_eq_twice_arf bIdx wIdx torusRefDimer ε' hgB
  rw [kasteleynQuadRefinement_gauge] at h2
  have hq : ((kasteleynMatrix ℤ ε' bIdx wIdx).det : ℚ) =
      (kasteleynMatrix ℚ ε' bIdx wIdx).det := by simp
  have hε'_abs : (kasteleynMatrix ℤ ε' bIdx wIdx).det.natAbs = 2 := by
    rcases surfaceArfInvariant_eq_one_or_neg_one ℚ BipartiteRibbonGraph.isConnected_torusDessin
        (kasteleynQuadRefinement torusRefDimer torusOddSigning) with harf | harf
    · have hq2 : ((kasteleynMatrix ℤ ε' bIdx wIdx).det : ℚ) = ((2 : ℤ) : ℚ) := by
        rw [hq, h2, harf]; norm_num
      rw [Int.cast_inj.mp hq2]; decide
    · have hq2 : ((kasteleynMatrix ℤ ε' bIdx wIdx).det : ℚ) = ((-2 : ℤ) : ℚ) := by
        rw [hq, h2, harf]; norm_num
      rw [Int.cast_inj.mp hq2]; decide
  have hg := det_kasteleynMatrix_gauge ℤ gB (fun _ ↦ 1) torusOddSigning bIdx wIdx
  change (kasteleynMatrix ℤ ε' bIdx wIdx).det =
    (∏ b : BipartiteRibbonGraph.torusDessin.B, (gB b : ℤ)) *
      (∏ _w : BipartiteRibbonGraph.torusDessin.W, ((1 : ℤˣ) : ℤ)) *
      (kasteleynMatrix ℤ torusOddSigning bIdx wIdx).det at hg
  rw [← bIdx.prod_comp (fun b ↦ (gB b : ℤ)), Fin.prod_univ_one,
    ← wIdx.prod_comp (fun _ ↦ ((1 : ℤˣ) : ℤ)), Fin.prod_univ_one,
    Units.val_one, mul_one] at hg
  rcases Int.units_eq_one_or (gB (bIdx 0)) with h | h
  · rw [h, Units.val_one, one_mul] at hg; rw [← hg]; exact hε'_abs
  · rw [h, Units.val_neg, Units.val_one, neg_one_mul] at hg
    rw [hg, Int.natAbs_neg] at hε'_abs; exact hε'_abs

/-- Explicit verification of `card_dimerCover_eq_arf_sum` on `torusDessin` over `ℚ`: each of the
`4` spin structures contributes `arfInvariant ℚ 1 η * det(K_η) = 2`, summing to `8` and yielding
`(1/2) * 8 = 4`. -/
theorem card_dimerCover_torusDessin_eq_arf_sum
    (bIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.B)
    (wIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.W) :
    (Fintype.card (DimerCover BipartiteRibbonGraph.torusDessin) : ℚ) =
      ((torusRefDimer.matchingPerm bIdx wIdx).sign : ℚ) *
        (⅟(2 : ℚ)) ^ BipartiteRibbonGraph.torusDessin.genus *
        ∑ η : QuadraticRefinement
            (surfaceIntersectionForm BipartiteRibbonGraph.torusDessin),
          arfInvariant ℚ BipartiteRibbonGraph.torusDessin.genus η *
            (kasteleynMatrix ℚ (signingOfSpin torusRefDimer η) bIdx wIdx).det ∧
    (∀ η : QuadraticRefinement (surfaceIntersectionForm BipartiteRibbonGraph.torusDessin),
      arfInvariant ℚ BipartiteRibbonGraph.torusDessin.genus η *
        (kasteleynMatrix ℚ (signingOfSpin torusRefDimer η) bIdx wIdx).det = 2) ∧
    ((torusRefDimer.matchingPerm bIdx wIdx).sign : ℚ) *
        (⅟(2 : ℚ)) ^ BipartiteRibbonGraph.torusDessin.genus *
        ∑ η : QuadraticRefinement
            (surfaceIntersectionForm BipartiteRibbonGraph.torusDessin),
          arfInvariant ℚ BipartiteRibbonGraph.torusDessin.genus η *
            (kasteleynMatrix ℚ (signingOfSpin torusRefDimer η) bIdx wIdx).det = 4 := by
  have hmain := card_dimerCover_eq_arf_sum ℚ BipartiteRibbonGraph.isConnected_torusDessin
    bIdx wIdx torusRefDimer
  have hterm : ∀ η : QuadraticRefinement
      (surfaceIntersectionForm BipartiteRibbonGraph.torusDessin),
      arfInvariant ℚ BipartiteRibbonGraph.torusDessin.genus η *
        (kasteleynMatrix ℚ (signingOfSpin torusRefDimer η) bIdx wIdx).det = 2 := fun η ↦ by
    have h2 := torusDessin_det_eq_twice_arf bIdx wIdx torusRefDimer
      (signingOfSpin torusRefDimer η) (fun _ he ↦ signingOfSpin_sign_of_mem torusRefDimer η he)
    rw [kasteleynQuadRefinement_signingOfSpin] at h2
    rw [h2, mul_left_comm, ← sq]
    have harf_sq : (arfInvariant ℚ BipartiteRibbonGraph.torusDessin.genus η) ^ 2 = 1 := by
      rcases surfaceArfInvariant_eq_one_or_neg_one ℚ BipartiteRibbonGraph.isConnected_torusDessin
        η with h | h <;> rw [h] <;> norm_num
    rw [harf_sq, mul_one]
  refine ⟨hmain, hterm, ?_⟩
  rw [Finset.sum_congr rfl fun η _ ↦ hterm η, Finset.sum_const, Finset.card_univ,
    card_surfaceSpinStructure BipartiteRibbonGraph.isConnected_torusDessin,
    BipartiteRibbonGraph.genus_torusDessin,
    show torusRefDimer.matchingPerm bIdx wIdx = 1 from Subsingleton.elim _ _]
  norm_num

/-- Non-vacuity check on `torusDessin`: constructs an `AlternatingCycle` on `torusRefDimer`
with `relativeWinding torusOddSigning = 0`, `loopSpinSign = -1`, and matching Grassmann sign. -/
theorem alternatingCycle_torusDessin_verification :
    ∃ C : AlternatingCycle BipartiteRibbonGraph.torusDessin torusRefDimer 1,
      C.relativeWinding torusOddSigning = 0 ∧
      PoincareHopf.loopSpinSign (C.relativeWinding torusOddSigning) = -1 ∧
      ((-1 : ℤ) ^ 2 * ∏ k : Fin 1, (torusOddSigning.sign (C.evenEdge k) : ℤ) *
        (torusOddSigning.sign (C.oddEdge k) : ℤ)) = -1 := by
  let C : AlternatingCycle BipartiteRibbonGraph.torusDessin torusRefDimer 1 :=
    ⟨le_rfl, fun _ ↦ BipartiteRibbonGraph.torusDessin.blackEnd (0 : Fin 4),
      fun _ ↦ BipartiteRibbonGraph.torusDessin.whiteEnd (0 : Fin 4),
      fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ (0 : Fin 4),
      fun _ ↦ (1 : Fin 4), fun _ ↦ torusRefDimer_edges ▸ Finset.mem_singleton_self (0 : Fin 4),
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ torusDessin_black_uniq _ _,
      fun _ ↦ torusDessin_white_uniq _ _⟩
  have hrw : C.relativeWinding torusOddSigning = 0 := by
    rw [AlternatingCycle.relativeWinding_eq]; simp [C, torusOddSigning_sign]
  have hm := alternatingCycle_grassmann_coeff_eq_loopSpinSign ℤ torusOddSigning C
  have hs : PoincareHopf.loopSpinSign 0 = -1 := by rw [PoincareHopf.loopSpinSign_def]; decide
  exact ⟨C, hrw, hrw ▸ hs, hm.trans (hrw ▸ hs)⟩

end TorusNonVacuity

end Papers.arxiv_2408_12066
end
