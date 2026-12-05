module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang, "Cokernels of random matrix
   products and flag Cohen--Lenstra heuristic", arXiv:2403.09909,
   https://arxiv.org/abs/2403.09909v1, DOI: https://doi.org/10.1515/forum-2024-0129. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.HaarMatrix
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2403_09909.Defs
public import Papers.arxiv_2403_09909.QuotientCount

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Flag Haar Distributions for Random Matrix Products

Formalization of the main probability theorems and supporting image-flag lemmas in Yifeng Huang,
*Cokernels of random matrix products and flag Cohen--Lenstra heuristic* (`arXiv:2403.09909`):

- **Lemma 4.1**: probability that composing a fixed surjection
  $f : B \twoheadrightarrow A$ between finite-rank free $\mathbb{Z}_p$-modules with a Haar-random
  linear map $g : C \to B$ is surjective (`prob_surjective_comp_free_padicInt`,
  `prob_surjective_comp_free_padicInt_of_le`).
- **Lemma 4.2 and
  Lemma 3.2**: exact Haar probability that a chain of independent
  non-square or square $p$-adic random matrices has a prescribed injective image flag
  (`measurableSet_imFlag_eq`, `addHaarProb_imFlag_nonsquare_eq`, `prob_imFlag_nonsquare_eq`,
  `prob_imFlag_sq_eq`).
- **Almost-sure finiteness (Remark after Theorem 1.2)**: independent non-square matrix chains of
  dimensions $(n + u_{i-1}) \times (n + u_i)$ have finite top cokernel almost surely
  (`addHaarProb_infinite_cokerFlag_nonsquare`, `ae_finite_cokerFlag_nonsquare`).
- **Theorem 1.2**: exact finite-$n$ and $n \to \infty$ flag cokernel
  distributions for non-square matrix chains, together with total-mass normalization
  (`prob_cokerFlag_nonsquare_eq`, `prob_cokerFlag_nonsquare_equiv_eq`,
  `tendsto_prob_cokerFlag_nonsquare`, `hasSum_prob_cokerFlag_nonsquare_one`).
- **Theorem 1.1 and Remark**: exact finite-$n$ and
  $n \to \infty$ flag Cohen--Lenstra distribution for independent Haar-random square matrices
  (`prob_cokerFlag_sq_eq`, `prob_cokerFlag_sq_eq_zero_of_infinite_or_lt_rank`,
  `tendsto_prob_cokerFlag_sq`).

## Main declarations

- `prob_surjective_comp_free_padicInt`, `prob_surjective_comp_free_padicInt_of_le`.
- `measurableSet_imFlag_eq`, `addHaarProb_imFlag_nonsquare_eq`, `prob_imFlag_nonsquare_eq`,
  `prob_imFlag_sq_eq`.
- `addHaarProb_infinite_cokerFlag_nonsquare`, `ae_finite_cokerFlag_nonsquare`.
- `prob_cokerFlag_nonsquare_eq`, `prob_cokerFlag_nonsquare_equiv_eq`,
  `tendsto_prob_cokerFlag_nonsquare`, `hasSum_prob_cokerFlag_nonsquare_one`.
- `prob_cokerFlag_sq_eq`, `prob_cokerFlag_sq_eq_zero_of_infinite_or_lt_rank`,
  `tendsto_prob_cokerFlag_sq`, `prob_cokerFlag_sq_equiv_eq`,
  `prob_cokerFlag_sq_equiv_eq_zero_of_infinite_or_lt_rank`, `tendsto_prob_cokerFlag_sq_equiv`.

## Source correspondence

- `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909`):
  - Section 1.3 Theorem 1.1 and Remark:
    `prob_cokerFlag_sq_eq`, `prob_cokerFlag_sq_eq_zero_of_infinite_or_lt_rank`,
    `tendsto_prob_cokerFlag_sq`, `prob_cokerFlag_sq_equiv_eq`,
    `prob_cokerFlag_sq_equiv_eq_zero_of_infinite_or_lt_rank`, `tendsto_prob_cokerFlag_sq_equiv`.
  - Section 1.4 Theorem 1.2 and Remark: `addHaarProb_infinite_cokerFlag_nonsquare`,
    `ae_finite_cokerFlag_nonsquare`, `prob_cokerFlag_nonsquare_eq`,
    `prob_cokerFlag_nonsquare_equiv_eq`, `tendsto_prob_cokerFlag_nonsquare`,
    `hasSum_prob_cokerFlag_nonsquare_one`.
  - Section 3 Lemma 3.2: `prob_imFlag_sq_eq`.
  - Section 4 Lemma 4.1: `prob_surjective_comp_free_padicInt`,
    `prob_surjective_comp_free_padicInt_of_le`.
  - Section 4 Lemma 4.2:
    `addHaarProb_imFlag_nonsquare_eq`, `prob_imFlag_nonsquare_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09909

open MeasureTheory Set
open scoped ENNReal Matrix PadicInt Pointwise Topology

/-! ### 1. Arithmetic Product Helpers and Lemma 4.1 -/

private lemma prod_Icc_one_sub_prime_inv_nonneg {p : ℕ} [hp : Fact p.Prime] (a c : ℕ) :
    0 ≤ ∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i) := by
  by_cases hac : a ≤ c
  · refine Finset.prod_nonneg fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    have hi0 : 0 ≤ i := by omega
    lift i to ℕ using hi0
    have hpow : (p : ℝ)⁻¹ ^ i ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))
    simpa using sub_nonneg.mpr hpow
  · exact (Finset.prod_eq_zero (Finset.mem_Icc.mpr (by omega) : (0 : ℤ) ∈ _) (by simp)).ge

private lemma prod_Icc_int_eq_nat {p : ℕ} {a c : ℕ} (hac : a ≤ c) :
    (∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i)) =
      ∏ i ∈ Finset.Icc (c - a + 1) c, (1 - (p : ℝ)⁻¹ ^ i) := by
  refine (Finset.prod_bij (fun (i : ℕ) _ ↦ (i : ℤ))
    (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun z hz ↦ by
      simp only [Finset.mem_Icc] at hz
      exact ⟨z.toNat, Finset.mem_Icc.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩)
    (fun i _ ↦ by rw [zpow_natCast])).symm

private lemma prod_Icc_shift (p n u : ℕ) :
    (∏ i ∈ Finset.Icc (((n + u : ℕ) : ℤ) - n + 1) ((n + u : ℕ) : ℤ), (1 - (p : ℝ)⁻¹ ^ i)) =
      ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + u)) := by
  rw [prod_Icc_int_eq_nat (Nat.le_add_right n u)]
  refine (Finset.prod_bij (fun i _ ↦ i + u)
    (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - u, Finset.mem_Icc.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)).symm

/-- **Lemma 4.1**: for a surjective $\mathbb{Z}_p$-linear map
$f : B \twoheadrightarrow A$ between finite-rank free $\mathbb{Z}_p$-modules and a compact
topological group model $H \simeq_+ \mathrm{Hom}_{\mathbb{Z}_p}(C, B)$ for a finite-rank free
$\mathbb{Z}_p$-module $C$, a Haar-random linear map $g : C \to B$ satisfies
$\mathbb{P}(\mathrm{im}(f \circ g) = A) = \prod_{i = c - a + 1}^{c} (1 - p^{-i})$. -/
theorem prob_surjective_comp_free_padicInt (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {A B C H : Type*}
    [AddCommGroup A] [Module ℤ_[p] A] [Module.Free ℤ_[p] A] [Module.Finite ℤ_[p] A]
    [AddCommGroup B] [Module ℤ_[p] B] [Module.Free ℤ_[p] B] [Module.Finite ℤ_[p] B]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [IsTopologicalAddGroup B]
    [ContinuousSMul ℤ_[p] B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    [AddCommGroup C] [Module ℤ_[p] C] [Module.Free ℤ_[p] C] [Module.Finite ℤ_[p] C]
    [AddCommGroup H] [TopologicalSpace H] [CompactSpace H] [IsTopologicalAddGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (f : B →ₗ[ℤ_[p]] A) (hf : Function.Surjective f)
    (ψ : H ≃+ (C →ₗ[ℤ_[p]] B)) (hψ : ∀ x : C, Continuous fun h ↦ ψ h x) :
    (Measure.addHaarProb H).real {h | Function.Surjective (f ∘ₗ ψ h)} =
      ∏ i ∈ Finset.Icc
        ((Module.finrank ℤ_[p] C : ℤ) - Module.finrank ℤ_[p] A + 1)
        (Module.finrank ℤ_[p] C : ℤ), (1 - (p : ℝ)⁻¹ ^ i) := by
  rw [measureReal_def, Measure.addHaarProb_surjective_comp_addEquiv f hf ψ hψ,
    ENNReal.toReal_ofReal (prod_Icc_one_sub_prime_inv_nonneg _ _)]

/-- Natural-indexed form of Lemma 4.1 when
$\mathrm{rank}_{\mathbb{Z}_p}(A) \le \mathrm{rank}_{\mathbb{Z}_p}(C)$. -/
theorem prob_surjective_comp_free_padicInt_of_le (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {A B C H : Type*}
    [AddCommGroup A] [Module ℤ_[p] A] [Module.Free ℤ_[p] A] [Module.Finite ℤ_[p] A]
    [AddCommGroup B] [Module ℤ_[p] B] [Module.Free ℤ_[p] B] [Module.Finite ℤ_[p] B]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [IsTopologicalAddGroup B]
    [ContinuousSMul ℤ_[p] B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    [AddCommGroup C] [Module ℤ_[p] C] [Module.Free ℤ_[p] C] [Module.Finite ℤ_[p] C]
    [AddCommGroup H] [TopologicalSpace H] [CompactSpace H] [IsTopologicalAddGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (f : B →ₗ[ℤ_[p]] A) (hf : Function.Surjective f)
    (ψ : H ≃+ (C →ₗ[ℤ_[p]] B)) (hψ : ∀ x : C, Continuous fun h ↦ ψ h x)
    (hle : Module.finrank ℤ_[p] A ≤ Module.finrank ℤ_[p] C) :
    (Measure.addHaarProb H).real {h | Function.Surjective (f ∘ₗ ψ h)} =
      ∏ i ∈ Finset.Icc
        (Module.finrank ℤ_[p] C - Module.finrank ℤ_[p] A + 1)
        (Module.finrank ℤ_[p] C), (1 - (p : ℝ)⁻¹ ^ i) := by
  rw [prob_surjective_comp_free_padicInt p f hf ψ hψ, prod_Icc_int_eq_nat hle]

/-! ### 2. Measurability, Subgroup-Restriction Haar Identity, and One-Step Probability -/

private lemma mulVecLin_eq_sum_col {R : Type*} [CommSemiring R] {n c : ℕ}
    (M : Matrix (Fin n) (Fin c) R) (v : Fin c → R) :
    M.mulVecLin v = ∑ j : Fin c, v j • M.col j := by
  ext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma continuous_linearMap_from_pi {p : ℕ} [Fact p.Prime] {B : Type*} [AddCommGroup B]
    [Module ℤ_[p] B] [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousSMul ℤ_[p] B]
    {b : ℕ} (g : (Fin b → ℤ_[p]) →ₗ[ℤ_[p]] B) : Continuous g := by
  have hg : ⇑g = fun x : Fin b → ℤ_[p] ↦ ∑ j : Fin b, x j • g (Pi.single j 1) := by
    ext x
    conv_lhs => rw [← (Pi.basisFun ℤ_[p] (Fin b)).sum_equivFun x]
    simp [map_smul]
  rw [hg]
  exact continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).smul continuous_const

private lemma isOpen_surjective_mulVecLin {p : ℕ} [Fact p.Prime] {m n : Type*} [Finite m]
    [Fintype n] : IsOpen {M : Matrix m n ℤ_[p] | Function.Surjective M.mulVecLin} := by
  have hpre : {M : Matrix m n ℤ_[p] | Function.Surjective M.mulVecLin} =
      (fun M : Matrix m n ℤ_[p] ↦ M.map (PadicInt.toZMod (p := p))) ⁻¹'
        {A : Matrix m n (ZMod p) | Function.Surjective A.mulVecLin} :=
    Set.ext fun M ↦ Matrix.surjective_mulVecLin_iff_map_toZMod M
  rw [hpre]
  exact (isOpen_discrete _).preimage (continuous_id.matrix_map PadicInt.continuous_toZMod)

private lemma measurableSet_range_eq_of_continuous {p : ℕ} [Fact p.Prime]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {n c : ℕ}
    {Φ : X → Matrix (Fin n) (Fin c) ℤ_[p]} (hΦ : Continuous Φ)
    (S : Submodule ℤ_[p] (Fin n → ℤ_[p])) :
    MeasurableSet {x : X | LinearMap.range (Φ x).mulVecLin = S} := by
  have : Module.Free ℤ_[p] S := PadicInt.module_free_submodule_padicInt S
  have : Module.Finite ℤ_[p] S := PadicInt.module_finite_submodule_padicInt S
  let U : Set X := {x : X | LinearMap.range (Φ x).mulVecLin ≤ S}
  have hU_closed : IsClosed U := by
    have hU : U = ⋂ j : Fin c, (fun x ↦ (Φ x).col j) ⁻¹' (S : Set (Fin n → ℤ_[p])) :=
      Set.ext fun x ↦ by simp [U, Matrix.range_mulVecLin_le_iff_forall_col_mem]
    rw [hU]
    exact isClosed_iInter fun j ↦ (PadicInt.isClosed_submodule_padicInt S).preimage
      (continuous_pi fun i ↦ hΦ.matrix_elem i j)
  let r := Module.finrank ℤ_[p] S
  let eS : (Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] S := (Module.finBasis ℤ_[p] S).equivFun.symm
  let hS := (continuous_linearMap_from_pi eS.toLinearMap).homeoOfEquivCompactToT2 (f := eS.toEquiv)
  let ψ : U → Matrix (Fin r) (Fin c) ℤ_[p] := fun x ↦
    Matrix.of fun i j ↦ eS.symm ⟨(Φ x.1).col j,
      (Matrix.range_mulVecLin_le_iff_forall_col_mem (Φ x.1) S).mp x.2 j⟩ i
  have hψ_cont : Continuous ψ :=
    continuous_matrix fun i j ↦ (continuous_apply i).comp (hS.symm.continuous.comp
      (Continuous.subtype_mk
        (continuous_pi fun l ↦ (hΦ.comp continuous_subtype_val).matrix_elem l j) _))
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_surjective_mulVecLin.preimage hψ_cont)
  have hmul : ∀ (x : U) (v : Fin c → ℤ_[p]),
      (eS ((ψ x).mulVecLin v) : Fin n → ℤ_[p]) = (Φ x.1).mulVecLin v := fun x v ↦ by
    rw [mulVecLin_eq_sum_col, mulVecLin_eq_sum_col, map_sum,
      show (∑ j : Fin c, eS (v j • (ψ x).col j) : S).1 =
        S.subtype (∑ j : Fin c, eS (v j • (ψ x).col j)) from rfl, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]
    exact congrArg (v j • ·) (congrArg Subtype.val (eS.apply_symm_apply _))
  have heq : {x : X | LinearMap.range (Φ x).mulVecLin = S} = U ∩ W := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.le, ?_⟩
      change (⟨x, hx.le⟩ : U) ∈ Subtype.val ⁻¹' W
      rw [hW_eq]
      intro w
      have hw : (eS w : Fin n → ℤ_[p]) ∈ LinearMap.range (Φ x).mulVecLin := hx.symm ▸ (eS w).2
      obtain ⟨v, hv⟩ := hw
      exact ⟨v, eS.injective (Subtype.ext ((hmul ⟨x, hx.le⟩ v).trans hv))⟩
    · rintro ⟨hxU, hxW⟩
      have hsurj : Function.Surjective (ψ ⟨x, hxU⟩).mulVecLin := by
        have : (⟨x, hxU⟩ : U) ∈ Subtype.val ⁻¹' W := hxW
        rwa [hW_eq] at this
      refine le_antisymm hxU fun y hy ↦ ?_
      obtain ⟨v, hv⟩ := hsurj (eS.symm ⟨y, hy⟩)
      exact ⟨v, (hmul ⟨x, hxU⟩ v).symm.trans (by rw [hv, eS.apply_symm_apply])⟩
  rw [heq]
  exact hU_closed.measurableSet.inter hW_open.measurableSet

private lemma continuous_toMatrix'_chainProdLin {p : ℕ} [Fact p.Prime] {k : ℕ}
    {d : Fin (k + 1) → ℕ} (i : Fin (k + 1)) :
    Continuous (fun M : MatrixChain ℤ_[p] d ↦ LinearMap.toMatrix' (chainProdLin M i)) := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) i
  · simp_rw [chainProdLin_zero]
    exact continuous_const
  · simp_rw [chainProdLin_succ, LinearMap.toMatrix'_comp,
      show ∀ A : Matrix (Fin (d j.castSucc)) (Fin (d j.succ)) ℤ_[p],
        LinearMap.toMatrix' A.mulVecLin = A from fun A ↦ by
          ext r c; simp [LinearMap.toMatrix'_apply, Matrix.mulVec_single]]
    exact ih.matrix_mul (continuous_apply j)

/-- For any matrix chain dimensions `d` and any injective flag `F`, the fiber
`{M : MatrixChain ℤ_[p] d | imFlag M = F}` is Borel measurable. -/
theorem measurableSet_imFlag_eq (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {k : ℕ} {d : Fin (k + 1) → ℕ} (F : InjFlag ℤ_[p] (d 0) k) :
    MeasurableSet {M : MatrixChain ℤ_[p] d | imFlag M = F} := by
  have heq : {M : MatrixChain ℤ_[p] d | imFlag M = F} =
      ⋂ i : Fin (k + 1),
        {M | LinearMap.range (LinearMap.toMatrix' (chainProdLin M i)).mulVecLin = F.sub i} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    exact ⟨fun h i ↦ by rw [← h]; rfl, fun h ↦ by ext i v; rw [imFlag_sub, h i]⟩
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_range_eq_of_continuous (continuous_toMatrix'_chainProdLin i) (F.sub i)

private lemma addHaarProb_comap_submodule_pi {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {b c : ℕ}
    (B : Submodule ℤ_[p] (Fin b → ℤ_[p])) (hfin : Finite ((Fin b → ℤ_[p]) ⧸ B))
    (E : Set (Fin c → B)) :
    Measure.addHaarProb (Fin c → Fin b → ℤ_[p])
        ((fun (v : Fin c → B) (j : Fin c) ↦ (v j : Fin b → ℤ_[p])) '' E) =
      (Nat.card ((Fin b → ℤ_[p]) ⧸ B) : ℝ≥0∞)⁻¹ ^ c * Measure.addHaarProb (Fin c → B) E := by
  let ι : (Fin c → B) →+ (Fin c → Fin b → ℤ_[p]) :=
    { toFun := fun v j ↦ (v j : Fin b → ℤ_[p]), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hι_cont : Continuous ι :=
    continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)
  have hι_inj : Function.Injective ι := fun _ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j)
  have hι_me : MeasurableEmbedding ι := (hι_cont.isClosedEmbedding hι_inj).measurableEmbedding
  let N : ℕ := Nat.card ((Fin b → ℤ_[p]) ⧸ B) ^ c
  have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos Nat.card_pos c).ne'
  have hN_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  let μ₀ := Measure.addHaarProb (Fin c → Fin b → ℤ_[p])
  let ν : Measure (Fin c → B) := (N : ℝ≥0∞) • μ₀.comap ι
  have hrange : ι '' Set.univ = Set.univ.pi (fun _ : Fin c ↦ (B : Set (Fin b → ℤ_[p]))) := by
    ext w
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_pi, SetLike.mem_coe]
    exact ⟨fun ⟨v, hv⟩ j _ ↦ hv ▸ (v j).2, fun hw ↦ ⟨fun j ↦ ⟨w j, hw j trivial⟩, rfl⟩⟩
  have hμ₀_range : μ₀ (ι '' Set.univ) = (N : ℝ≥0∞)⁻¹ := by
    rw [hrange, show μ₀ = Measure.pi (fun _ : Fin c ↦ Measure.addHaarProb (Fin b → ℤ_[p])) from
        Measure.addHaarProb_fun (G := Fin b → ℤ_[p]) c, Measure.pi_pi]
    simp [Measure.addHaarProb_submodule_of_finite_quotient B hfin, N, ENNReal.inv_pow]
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul, hι_me.comap_apply, hμ₀_range]
    exact ENNReal.mul_inv_cancel hN_ne0 hN_top⟩
  have : (μ₀.comap ι).IsAddLeftInvariant :=
    ⟨fun v ↦ Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (continuous_const_add v).measurable hs, hι_me.comap_apply,
        hι_me.comap_apply]
      have htrans : ι '' ((v + ·) ⁻¹' s) = (ι v + ·) ⁻¹' (ι '' s) := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨u, hu, hy⟩ ↦ ⟨v + u, hu, hy ▸ map_add ι v u⟩,
          fun ⟨w, hw, hEq⟩ ↦ ⟨w - v, by simpa [add_sub_cancel] using hw, by
            rw [map_sub, hEq, add_sub_cancel_left]⟩⟩
      rw [htrans, measure_preimage_add]⟩
  have : ν.IsAddLeftInvariant := isAddLeftInvariant_smul (N : ℝ≥0∞)
  have : ν.IsOpenPosMeasure :=
    isOpenPosMeasure_of_addLeftInvariant_of_compact Set.univ isCompact_univ (by simp)
  have : ν.IsAddHaarMeasure := ⟨⟩
  have hν_eq : ν = Measure.addHaarProb (Fin c → B) :=
    Measure.addHaarProb_eq_of_isProbabilityMeasure ν
  have hE : (N : ℝ≥0∞) * μ₀ (ι '' E) = Measure.addHaarProb (Fin c → B) E := by
    rw [← hν_eq]; simp [ν, hι_me.comap_apply]
  calc μ₀ (ι '' E) = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * μ₀ (ι '' E)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN_ne0 hN_top, one_mul]
    _ = (Nat.card ((Fin b → ℤ_[p]) ⧸ B) : ℝ≥0∞)⁻¹ ^ c * Measure.addHaarProb (Fin c → B) E := by
        rw [hE, show (N : ℝ≥0∞)⁻¹ = (Nat.card ((Fin b → ℤ_[p]) ⧸ B) : ℝ≥0∞)⁻¹ ^ c by
          simp [N, ENNReal.inv_pow]]

private lemma comap_quotient_equiv_ker_factor {R : Type*} [CommRing R] {b n : ℕ}
    (L : (Fin b → R) →ₗ[R] (Fin n → R)) {F_next : Submodule R (Fin n → R)}
    (hle : F_next ≤ LinearMap.range L) :
    Nonempty (((Fin b → R) ⧸ Submodule.comap L F_next) ≃ₗ[R]
      LinearMap.ker (Submodule.factor hle)) := by
  let q : (Fin b → R) →ₗ[R] ((Fin n → R) ⧸ F_next) := F_next.mkQ.comp L
  have hker : LinearMap.ker q = Submodule.comap L F_next := by
    ext x; simp [q, Submodule.Quotient.mk_eq_zero]
  have hrange : LinearMap.range q = LinearMap.ker (Submodule.factor hle) := by
    ext z
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective F_next z
    change (∃ x, F_next.mkQ (L x) = F_next.mkQ v) ↔ (LinearMap.range L).mkQ v = 0
    rw [show (LinearMap.range L).mkQ v = 0 ↔ v ∈ LinearMap.range L from
      Submodule.Quotient.mk_eq_zero _]
    exact ⟨fun ⟨x, hx⟩ ↦ by
      have hv : v = L x - (L x - v) := by abel
      rw [hv]
      exact (LinearMap.range L).sub_mem ⟨x, rfl⟩ (hle ((Submodule.Quotient.eq F_next).mp hx)),
      fun ⟨x, hx⟩ ↦ ⟨x, congrArg F_next.mkQ hx⟩⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (q.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))⟩

private lemma equiv_prod_ker_of_surjective {R A B : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] (φ : A →ₗ[R] B) (hφ : Function.Surjective φ) :
    Nonempty (A ≃ B × LinearMap.ker φ) := by
  let s : B → A := Function.surjInv hφ
  have hs : ∀ b, φ (s b) = b := Function.surjInv_eq hφ
  exact ⟨{
    toFun := fun a ↦ (φ a, ⟨a - s (φ a), by rw [LinearMap.mem_ker, map_sub, hs, sub_self]⟩)
    invFun := fun ⟨b, ⟨k, _⟩⟩ ↦ s b + k
    left_inv := fun a ↦ add_sub_cancel _ a
    right_inv := fun ⟨b, ⟨k, hk⟩⟩ ↦ by
      ext
      · simp [hs, LinearMap.mem_ker.mp hk]
      · simp [hs, LinearMap.mem_ker.mp hk] }⟩

private lemma addHaarProb_range_comp_eq_of_finite {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {b c n : ℕ}
    (L : (Fin b → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℤ_[p]))
    {F_next : Submodule ℤ_[p] (Fin n → ℤ_[p])} (hle : F_next ≤ LinearMap.range L)
    (hfin : Finite ((Fin n → ℤ_[p]) ⧸ F_next)) :
    Measure.addHaarProb (Matrix (Fin b) (Fin c) ℤ_[p])
        {M | LinearMap.range (L.comp M.mulVecLin) = F_next} =
      ENNReal.ofReal
        (((Nat.card ((Fin n → ℤ_[p]) ⧸ F_next) : ℝ) /
            (Nat.card ((Fin n → ℤ_[p]) ⧸ LinearMap.range L) : ℝ))⁻¹ ^ c *
          ∏ i ∈ Finset.Icc ((c : ℤ) - n + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i)) := by
  let B : Submodule ℤ_[p] (Fin b → ℤ_[p]) := Submodule.comap L F_next
  obtain ⟨eQ⟩ := comap_quotient_equiv_ker_factor L hle
  have : Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range L) :=
    Finite.of_surjective _ (Submodule.factor_surjective hle)
  have hfinB : Finite ((Fin b → ℤ_[p]) ⧸ B) := Finite.of_equiv _ eQ.symm.toEquiv
  obtain ⟨eProd⟩ := equiv_prod_ker_of_surjective (Submodule.factor hle)
    (Submodule.factor_surjective hle)
  have hcard_mul : Nat.card ((Fin n → ℤ_[p]) ⧸ F_next) =
      Nat.card ((Fin n → ℤ_[p]) ⧸ LinearMap.range L) * Nat.card ((Fin b → ℤ_[p]) ⧸ B) := by
    rw [Nat.card_congr eProd, Nat.card_prod, Nat.card_congr eQ.toEquiv]
  let f : B →ₗ[ℤ_[p]] F_next := L.restrict (p := B) (q := F_next) fun _ hx ↦ hx
  have hf : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx⟩ := hle hy
    exact ⟨⟨x, by simpa [B, hx] using hy⟩, Subtype.ext hx⟩
  let E : Set (Fin c → B) :=
    {v | Function.Surjective (f ∘ₗ (Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v)}
  let ι : (Fin c → B) → (Fin c → Fin b → ℤ_[p]) := fun v j ↦ (v j : Fin b → ℤ_[p])
  have hconstr_coe : ∀ (v : Fin c → B) (M : Matrix (Fin b) (Fin c) ℤ_[p]),
      ι v = Matrix.colAddEquivHaarMatrix (Fin b) (Fin c) ℤ_[p] M →
      ∀ x, (((Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v) x : Fin b → ℤ_[p]) = M.mulVecLin x := by
    intro v M hMv x
    rw [mulVecLin_eq_sum_col]
    have h1 : ((Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v) x = ∑ j : Fin c, x j • v j := by
      simp [Pi.basisFun_equivFun]
    rw [h1, show (∑ j : Fin c, x j • v j : B).1 = B.subtype (∑ j : Fin c, x j • v j) from rfl,
      map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    exact congrArg (x j • ·) (congrFun hMv j)
  have hpre : {M : Matrix (Fin b) (Fin c) ℤ_[p] | LinearMap.range (L.comp M.mulVecLin) = F_next} =
      Matrix.colAddEquivHaarMatrix (Fin b) (Fin c) ℤ_[p] ⁻¹' (ι '' E) := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
    constructor
    · intro hEq
      let v : Fin c → B := fun j ↦ ⟨M.col j, by
        change L (M.col j) ∈ F_next
        rw [← hEq]
        exact ⟨Pi.single j 1, by simp [Matrix.mulVec_single]⟩⟩
      refine ⟨v, fun ⟨y, hy⟩ ↦ ?_, rfl⟩
      obtain ⟨x, hx⟩ := hEq.symm ▸ hy
      refine ⟨x, Subtype.ext ?_⟩
      change L ((((Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v) x : B) : Fin b → ℤ_[p]) = y
      rw [hconstr_coe v M rfl x]
      exact hx
    · rintro ⟨v, hv, hMv⟩
      refine le_antisymm ?_ fun y hy ↦ ?_
      · rintro _ ⟨x, rfl⟩
        rw [LinearMap.comp_apply, ← hconstr_coe v M hMv x]
        exact (f (((Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v) x)).2
      · obtain ⟨x, hx⟩ := hv ⟨y, hy⟩
        refine ⟨x, ?_⟩
        rw [LinearMap.comp_apply, ← hconstr_coe v M hMv x]
        exact congrArg Subtype.val hx
  have : Module.Free ℤ_[p] F_next := PadicInt.module_free_submodule_padicInt F_next
  have : Module.Finite ℤ_[p] F_next := PadicInt.module_finite_submodule_padicInt F_next
  rw [hpre, (Matrix.colAddEquivHaarMatrix (Fin b) (Fin c) ℤ_[p]).addHaarProb_preimage
      Matrix.continuous_colAddEquiv Matrix.continuous_colAddEquiv_symm,
    addHaarProb_comap_submodule_pi B hfinB E,
    Measure.addHaarProb_surjective_comp_submodule b c B f hf,
    PadicInt.finrank_submodule_pi_eq_of_finite_quotient hfin]
  have hB_eq : (Nat.card ((Fin b → ℤ_[p]) ⧸ B) : ℝ) =
      (Nat.card ((Fin n → ℤ_[p]) ⧸ F_next) : ℝ) /
        (Nat.card ((Fin n → ℤ_[p]) ⧸ LinearMap.range L) : ℝ) :=
    (eq_div_iff (Nat.cast_pos.mpr Nat.card_pos).ne').mpr (by
      have hmulR : (Nat.card ((Fin n → ℤ_[p]) ⧸ F_next) : ℝ) =
          (Nat.card ((Fin n → ℤ_[p]) ⧸ LinearMap.range L) : ℝ) *
            (Nat.card ((Fin b → ℤ_[p]) ⧸ B) : ℝ) := by exact_mod_cast hcard_mul
      linarith)
  rw [show (Nat.card ((Fin b → ℤ_[p]) ⧸ B) : ℝ≥0∞)⁻¹ ^ c =
        ENNReal.ofReal (((Nat.card ((Fin n → ℤ_[p]) ⧸ F_next) : ℝ) /
          (Nat.card ((Fin n → ℤ_[p]) ⧸ LinearMap.range L) : ℝ))⁻¹ ^ c) by
      rw [← hB_eq, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos), ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity)]

private lemma addHaarProb_range_comp_eq_zero_of_infinite {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {b c n : ℕ}
    (L : (Fin b → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℤ_[p]))
    {F_next : Submodule ℤ_[p] (Fin n → ℤ_[p])} (hle : F_next ≤ LinearMap.range L)
    (hfin_prev : Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range L))
    (hinf : Infinite ((Fin n → ℤ_[p]) ⧸ F_next)) (hc : 1 ≤ c) :
    Measure.addHaarProb (Matrix (Fin b) (Fin c) ℤ_[p])
        {M | LinearMap.range (L.comp M.mulVecLin) = F_next} = 0 := by
  let B : Submodule ℤ_[p] (Fin b → ℤ_[p]) := Submodule.comap L F_next
  obtain ⟨eQ⟩ := comap_quotient_equiv_ker_factor L hle
  obtain ⟨eProd⟩ := equiv_prod_ker_of_surjective (Submodule.factor hle)
    (Submodule.factor_surjective hle)
  have hinfB : Infinite ((Fin b → ℤ_[p]) ⧸ B) := by
    by_contra hnot
    have : Finite ((Fin b → ℤ_[p]) ⧸ B) := not_infinite_iff_finite.mp hnot
    have : Finite (LinearMap.ker (Submodule.factor hle)) := Finite.of_equiv _ eQ.toEquiv
    exact (not_finite_iff_infinite.mpr hinf) (Finite.of_equiv _ eProd.symm)
  have hsub : {M : Matrix (Fin b) (Fin c) ℤ_[p] | LinearMap.range (L.comp M.mulVecLin) = F_next} ⊆
      {M | LinearMap.range M.mulVecLin ≤ B} := fun M hM _ ⟨x, hx⟩ ↦ by
    change L _ ∈ F_next; rw [← hx, ← hM]; exact ⟨x, rfl⟩
  rw [← le_zero_iff]
  exact (measure_mono hsub).trans (by
    rw [Measure.addHaarProb_range_mulVecLin_le_of_infinite B hinfB]
    simp [Nat.ne_of_gt hc])

/-! ### 3. Lemma 4.2 and Lemma 3.2 -/

private def matrixChainSplitEquiv {R : Type*} [Add R] {k : ℕ} (d : Fin (k + 2) → ℕ) :
    MatrixChain R d ≃+
      MatrixChain R (fun i : Fin (k + 1) ↦ d i.castSucc) ×
        Matrix (Fin (d (Fin.last k).castSucc)) (Fin (d (Fin.last (k + 1)))) R where
  toFun M := (fun i : Fin k ↦ M i.castSucc, M (Fin.last k))
  invFun P j := Fin.lastCases
    (motive := fun j : Fin (k + 1) ↦ Matrix (Fin (d j.castSucc)) (Fin (d j.succ)) R)
    P.2 (fun i ↦ P.1 i) j
  left_inv M := funext fun j ↦ by refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  right_inv P := by rcases P with ⟨M₁, M₂⟩; exact Prod.ext (funext fun i ↦ by simp) (by simp)
  map_add' _ _ := Prod.ext rfl rfl

private lemma continuous_matrixChainSplitEquiv {p : ℕ} [Fact p.Prime] {k : ℕ}
    (d : Fin (k + 2) → ℕ) : Continuous (matrixChainSplitEquiv (R := ℤ_[p]) d) :=
  (continuous_pi fun i ↦ continuous_apply i.castSucc).prodMk (continuous_apply (Fin.last k))

private lemma continuous_matrixChainSplitEquiv_symm {p : ℕ} [Fact p.Prime] {k : ℕ}
    (d : Fin (k + 2) → ℕ) : Continuous (matrixChainSplitEquiv (R := ℤ_[p]) d).symm := by
  refine continuous_pi fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hfn : (fun P ↦ (matrixChainSplitEquiv (R := ℤ_[p]) d).symm P (Fin.last k)) =
        Prod.snd := funext fun P ↦ by simp [matrixChainSplitEquiv]
    rw [hfn]
    exact continuous_snd
  · have hfn : (fun P ↦ (matrixChainSplitEquiv (R := ℤ_[p]) d).symm P i.castSucc) =
        fun P ↦ P.1 i := funext fun P ↦ by simp [matrixChainSplitEquiv]
    rw [hfn]
    exact (continuous_apply i).comp continuous_fst

private lemma chainProdLin_split_castSucc {R : Type*} [CommRing R] {k : ℕ} (d : Fin (k + 2) → ℕ)
    (M₁ : MatrixChain R (fun i : Fin (k + 1) ↦ d i.castSucc))
    (M₂ : Matrix (Fin (d (Fin.last k).castSucc)) (Fin (d (Fin.last (k + 1)))) R)
    (i : Fin (k + 1)) :
    chainProdLin ((matrixChainSplitEquiv d).symm (M₁, M₂)) i.castSucc = chainProdLin M₁ i := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) i
  · apply LinearMap.ext; intro v
    change chainProdLin ((matrixChainSplitEquiv d).symm (M₁, M₂)) 0 v = chainProdLin M₁ 0 v
    rw [chainProdLin_zero, chainProdLin_zero]
    rfl
  · have hstep : ((matrixChainSplitEquiv d).symm (M₁, M₂)) j.castSucc = M₁ j := by
      simp [matrixChainSplitEquiv]
    apply LinearMap.ext; intro v
    change chainProdLin ((matrixChainSplitEquiv d).symm (M₁, M₂)) j.castSucc.succ v =
      chainProdLin M₁ j.succ v
    rw [chainProdLin_succ, chainProdLin_succ, LinearMap.comp_apply, LinearMap.comp_apply, hstep]
    exact LinearMap.congr_fun ih ((M₁ j).mulVecLin v)

private lemma chainProdLin_split_last {R : Type*} [CommRing R] {k : ℕ} (d : Fin (k + 2) → ℕ)
    (M₁ : MatrixChain R (fun i : Fin (k + 1) ↦ d i.castSucc))
    (M₂ : Matrix (Fin (d (Fin.last k).castSucc)) (Fin (d (Fin.last (k + 1)))) R) :
    chainProdLin ((matrixChainSplitEquiv d).symm (M₁, M₂)) (Fin.last (k + 1)) =
      (chainProdLin M₁ (Fin.last k)).comp M₂.mulVecLin := by
  have hlast : ((matrixChainSplitEquiv d).symm (M₁, M₂)) (Fin.last k) = M₂ := by
    simp [matrixChainSplitEquiv]
  apply LinearMap.ext; intro v
  change chainProdLin ((matrixChainSplitEquiv d).symm (M₁, M₂)) (Fin.last k).succ v =
    chainProdLin M₁ (Fin.last k) (M₂.mulVecLin v)
  rw [chainProdLin_succ, LinearMap.comp_apply, hlast]
  exact LinearMap.congr_fun (chainProdLin_split_castSucc d M₁ M₂ (Fin.last k)) (M₂.mulVecLin v)

private lemma addHaarProb_imFlag_general {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    ∀ {k : ℕ} (d : Fin (k + 1) → ℕ) (_hd : ∀ j : Fin k, d 0 ≤ d j.succ)
      (F : InjFlag ℤ_[p] (d 0) k),
      Measure.addHaarProb (MatrixChain ℤ_[p] d) {M | imFlag M = F} =
        @ite _ (Finite ((Fin (d 0) → ℤ_[p]) ⧸ F.sub (Fin.last k))) (Classical.propDecidable _)
          (ENNReal.ofReal
            ((∏ j : Fin k,
                ((Nat.card ((Fin (d 0) → ℤ_[p]) ⧸ F.sub j.succ) : ℝ) /
                  (Nat.card ((Fin (d 0) → ℤ_[p]) ⧸ F.sub j.castSucc) : ℝ))⁻¹ ^ d j.succ) *
              (∏ j : Fin k,
                ∏ i ∈ Finset.Icc ((d j.succ : ℤ) - d 0 + 1) (d j.succ : ℤ),
                  (1 - (p : ℝ)⁻¹ ^ i))))
          0
  | 0, d, _, F => by
    have hfin : Finite ((Fin (d 0) → ℤ_[p]) ⧸ F.sub (Fin.last 0)) := by
      change Finite ((Fin (d 0) → ℤ_[p]) ⧸ F.sub 0)
      rw [F.sub_zero]
      have : Subsingleton ((Fin (d 0) → ℤ_[p]) ⧸ (⊤ : Submodule ℤ_[p] (Fin (d 0) → ℤ_[p]))) :=
        ⟨fun x y ↦ by
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective ⊤ x
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective ⊤ y
          exact (Submodule.Quotient.eq ⊤).mpr trivial⟩
      infer_instance
    have huniv : {M : MatrixChain ℤ_[p] d | imFlag M = F} = Set.univ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      ext i v
      rcases i with ⟨i, hi⟩
      obtain rfl : i = 0 := by omega
      change v ∈ LinearMap.range (chainProdLin M 0) ↔ v ∈ F.sub 0
      rw [chainProdLin_zero, LinearMap.range_id, F.sub_zero]
    rw [huniv, Measure.addHaarProb_univ]
    split_ifs
    simp
  | k + 1, d, hd, F => by
    let d_init : Fin (k + 1) → ℕ := fun i ↦ d i.castSucc
    let F_init : InjFlag ℤ_[p] (d_init 0) k :=
      { sub := fun i ↦ F.sub i.castSucc
        sub_zero := F.sub_zero
        step_le := fun i ↦ F.step_le i.castSucc }
    have hd_init : ∀ j : Fin k, d_init 0 ≤ d_init j.succ := fun j ↦ hd j.castSucc
    let e := matrixChainSplitEquiv (R := ℤ_[p]) d
    let S : Set (MatrixChain ℤ_[p] d_init ×
        Matrix (Fin (d (Fin.last k).castSucc)) (Fin (d (Fin.last (k + 1)))) ℤ_[p]) :=
      e.symm ⁻¹' {M | imFlag M = F}
    have hS_meas : MeasurableSet S :=
      (measurableSet_imFlag_eq p F).preimage (continuous_matrixChainSplitEquiv_symm d).measurable
    have hS_iff : ∀ M₁ M₂, (M₁, M₂) ∈ S ↔
        imFlag M₁ = F_init ∧
          LinearMap.range ((chainProdLin M₁ (Fin.last k)).comp M₂.mulVecLin) =
            F.sub (Fin.last (k + 1)) := fun M₁ M₂ ↦ by
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro hEq
        refine ⟨?_, ?_⟩
        · ext i v
          have hi := congrArg (fun G : InjFlag ℤ_[p] (d 0) (k + 1) ↦ G.sub i.castSucc) hEq
          rw [imFlag_sub, chainProdLin_split_castSucc] at hi
          exact SetLike.ext_iff.mp hi v
        · have hl := congrArg (fun G : InjFlag ℤ_[p] (d 0) (k + 1) ↦ G.sub (Fin.last (k + 1))) hEq
          rw [imFlag_sub, chainProdLin_split_last] at hl
          exact hl
      · rintro ⟨h1, h2⟩
        ext i v
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [imFlag_sub, chainProdLin_split_last]
          exact SetLike.ext_iff.mp h2 v
        · have hj := congrArg (fun G : InjFlag ℤ_[p] (d_init 0) k ↦ G.sub j) h1
          rw [imFlag_sub, chainProdLin_split_castSucc]
          exact SetLike.ext_iff.mp hj v
    have hprod : Measure.addHaarProb (MatrixChain ℤ_[p] d) {M | imFlag M = F} =
        ∫⁻ M₁, Measure.addHaarProb
            (Matrix (Fin (d (Fin.last k).castSucc)) (Fin (d (Fin.last (k + 1)))) ℤ_[p])
            (Prod.mk M₁ ⁻¹' S) ∂Measure.addHaarProb (MatrixChain ℤ_[p] d_init) := by
      rw [← e.symm.addHaarProb_preimage (continuous_matrixChainSplitEquiv_symm d)
            (continuous_matrixChainSplitEquiv d),
          Measure.addHaarProb_prod, Measure.prod_apply hS_meas]
    have hIH := addHaarProb_imFlag_general d_init hd_init F_init
    split_ifs with hfin
    · have : Finite ((Fin (d 0) → ℤ_[p]) ⧸ F.sub (Fin.last k).succ) := hfin
      have hfin_prev : Finite ((Fin (d_init 0) → ℤ_[p]) ⧸ F_init.sub (Fin.last k)) :=
        Finite.of_surjective _ (Submodule.factor_surjective (F.step_le (Fin.last k)))
      let c_step : ℝ≥0∞ := ENNReal.ofReal
        (((Nat.card ((Fin (d 0) → ℤ_[p]) ⧸ F.sub (Fin.last (k + 1))) : ℝ) /
            (Nat.card ((Fin (d 0) → ℤ_[p]) ⧸ F.sub (Fin.last k).castSucc) : ℝ))⁻¹ ^
              d (Fin.last (k + 1)) *
          ∏ i ∈ Finset.Icc ((d (Fin.last (k + 1)) : ℤ) - d 0 + 1) (d (Fin.last (k + 1)) : ℤ),
            (1 - (p : ℝ)⁻¹ ^ i))
      have hint_eq : ∀ M₁, Measure.addHaarProb
          (Matrix (Fin (d (Fin.last k).castSucc)) (Fin (d (Fin.last (k + 1)))) ℤ_[p])
          (Prod.mk M₁ ⁻¹' S) =
          Set.indicator {M₁ | imFlag M₁ = F_init} (fun _ ↦ c_step) M₁ := fun M₁ ↦ by
        by_cases hM₁ : imFlag M₁ = F_init
        · rw [Set.indicator_of_mem hM₁]
          have hrange : LinearMap.range (chainProdLin M₁ (Fin.last k)) =
              F.sub (Fin.last k).castSucc :=
            congrArg (fun G : InjFlag ℤ_[p] (d_init 0) k ↦ G.sub (Fin.last k)) hM₁
          have hslice : Prod.mk M₁ ⁻¹' S =
              {M₂ | LinearMap.range ((chainProdLin M₁ (Fin.last k)).comp M₂.mulVecLin) =
                F.sub (Fin.last (k + 1))} := Set.ext fun M₂ ↦ by simp [hS_iff, hM₁]
          rw [hslice, addHaarProb_range_comp_eq_of_finite (chainProdLin M₁ (Fin.last k))
            (by rw [hrange]; exact F.step_le (Fin.last k)) hfin, hrange]
          rfl
        · rw [Set.indicator_of_notMem hM₁,
            show Prod.mk M₁ ⁻¹' S = ∅ from Set.ext fun M₂ ↦ by simp [hS_iff, hM₁], measure_empty]
      rw [hprod, lintegral_congr hint_eq,
        lintegral_indicator_const (measurableSet_imFlag_eq p F_init), hIH]
      split_ifs
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity)
        (prod_Icc_one_sub_prime_inv_nonneg _ _))]
      congr 1
      dsimp only [c_step, d_init, F_init, Fin.castSucc_zero]
      have hlast_eq : Fin.last (k + 1) = (Fin.last k).succ := rfl
      rw [hlast_eq, Fin.prod_univ_castSucc (n := k), Fin.prod_univ_castSucc (n := k)]
      simp_rw [Fin.succ_castSucc]
      rw [mul_comm]
      exact mul_mul_mul_comm _ _ _ _
    · have hinf : Infinite ((Fin (d 0) → ℤ_[p]) ⧸ F.sub (Fin.last (k + 1))) :=
        not_finite_iff_infinite.mp hfin
      rcases finite_or_infinite ((Fin (d_init 0) → ℤ_[p]) ⧸ F_init.sub (Fin.last k)) with
        hfin_prev | hinf_prev
      · have hd0_pos : 1 ≤ d 0 := by
          by_contra h0
          have hd0 : d 0 = 0 := by omega
          have : Finite (Fin (d 0) → ℤ_[p]) := by rw [hd0]; infer_instance
          exact hfin (Finite.of_surjective _ (Submodule.mkQ_surjective _))
        have hzero : ∀ M₁, Measure.addHaarProb
            (Matrix (Fin (d (Fin.last k).castSucc)) (Fin (d (Fin.last (k + 1)))) ℤ_[p])
            (Prod.mk M₁ ⁻¹' S) = 0 := fun M₁ ↦ by
          by_cases hM₁ : imFlag M₁ = F_init
          · have hrange : LinearMap.range (chainProdLin M₁ (Fin.last k)) =
                F.sub (Fin.last k).castSucc :=
              congrArg (fun G : InjFlag ℤ_[p] (d_init 0) k ↦ G.sub (Fin.last k)) hM₁
            rw [show Prod.mk M₁ ⁻¹' S = {M₂ | LinearMap.range
                ((chainProdLin M₁ (Fin.last k)).comp M₂.mulVecLin) = F.sub (Fin.last (k + 1))}
              from Set.ext fun M₂ ↦ by simp [hS_iff, hM₁]]
            exact addHaarProb_range_comp_eq_zero_of_infinite (chainProdLin M₁ (Fin.last k))
              (by rw [hrange]; exact F.step_le (Fin.last k))
              (by rwa [hrange]) hinf (hd0_pos.trans (hd (Fin.last k)))
          · rw [show Prod.mk M₁ ⁻¹' S = ∅ from Set.ext fun M₂ ↦ by simp [hS_iff, hM₁],
              measure_empty]
        rw [hprod, lintegral_congr hzero, lintegral_zero]
      · have hzero : Measure.addHaarProb (MatrixChain ℤ_[p] d_init)
            {M₁ | imFlag M₁ = F_init} = 0 := by
          rw [hIH]
          split_ifs with hfp
          · exact absurd hfp (not_finite_iff_infinite.mpr hinf_prev)
          · rfl
        rw [← le_zero_iff]
        calc Measure.addHaarProb (MatrixChain ℤ_[p] d) {M | imFlag M = F}
            ≤ ∫⁻ M₁, Set.indicator {M₁ | imFlag M₁ = F_init} (fun _ ↦ 1) M₁
                ∂Measure.addHaarProb (MatrixChain ℤ_[p] d_init) := by
              rw [hprod]
              refine lintegral_mono fun M₁ ↦ ?_
              by_cases hM₁ : imFlag M₁ = F_init
              · rw [Set.indicator_of_mem hM₁]; exact prob_le_one
              · rw [Set.indicator_of_notMem hM₁,
                  show Prod.mk M₁ ⁻¹' S = ∅ from Set.ext fun M₂ ↦ by simp [hS_iff, hM₁],
                  measure_empty]
          _ = 0 := by
              rw [lintegral_indicator_const (measurableSet_imFlag_eq p F_init), hzero, mul_zero]

private lemma prod_quotCard_ratio_telescope {p : ℕ} [Fact p.Prime] {n k : ℕ}
    (F : InjFlag ℤ_[p] n k) (hfin : Finite ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k))) :
    (∏ j : Fin k,
      ((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.succ) : ℝ) /
        (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.castSucc) : ℝ))⁻¹ ^ n) =
      (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k)) : ℝ)⁻¹ ^ n := by
  have hcard_pos : ∀ i : Fin (k + 1), (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub i) : ℝ) ≠ 0 := fun i ↦ by
    have : Finite ((Fin n → ℤ_[p]) ⧸ F.sub i) :=
      Finite.of_surjective _ (Submodule.factor_surjective (F.antitone_sub (Fin.le_last i)))
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have htel : (∏ j : Fin k,
      ((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.succ) : ℝ) /
        (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.castSucc) : ℝ))) =
      (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k)) : ℝ) := by
    suffices h : ∀ (m : ℕ) (hm : m ≤ k),
        (∏ j : Fin m,
          ((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub ⟨j.1 + 1, by omega⟩) : ℝ) /
            (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub ⟨j.1, by omega⟩) : ℝ))) =
          (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub ⟨m, Nat.lt_succ_of_le hm⟩) : ℝ) by
      exact (Finset.prod_congr rfl fun _ _ ↦ rfl).trans (h k le_rfl)
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      change (1 : ℝ) = (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub 0) : ℝ)
      rw [F.sub_zero]
      have : Unique ((Fin n → ℤ_[p]) ⧸ (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p]))) :=
        ⟨⟨0⟩, fun x ↦ by
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective ⊤ x
          exact (Submodule.Quotient.eq ⊤).mpr trivial⟩
      simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm)]
      exact mul_div_cancel₀ _ (hcard_pos ⟨m, by omega⟩)
  rw [Finset.prod_pow, Finset.prod_inv_distrib, htel]

/-- **Lemma 4.2** in
`ℝ≥0∞`: Haar probability that a non-square matrix chain $(M_1, \dots, M_k)$ of dimensions
$(n + u_{i-1}) \times (n + u_i)$ has image flag $\mathcal{F}$. -/
theorem addHaarProb_imFlag_nonsquare_eq (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (u : Fin k → ℕ)
    (F : InjFlag ℤ_[p] n k) :
    Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i)) {M | imFlag M = F} =
      @ite _ (Finite ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k))) (Classical.propDecidable _)
        (ENNReal.ofReal
          (((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k)) : ℝ)⁻¹ ^ n) *
            (∏ j : Fin k,
              ((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.succ) : ℝ) /
                (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.castSucc) : ℝ))⁻¹ ^ u j) *
            (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + u j)))))
        0 := by
  let d : Fin (k + 1) → ℕ := fun i ↦ n + uExt u i
  rw [addHaarProb_imFlag_general d (fun j ↦ by simp [d]) F]
  change @ite _ (Finite ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k))) (Classical.propDecidable _)
      (ENNReal.ofReal
        ((∏ j : Fin k,
            ((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.succ) : ℝ) /
              (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.castSucc) : ℝ))⁻¹ ^ (n + u j)) *
          (∏ j : Fin k,
            ∏ i ∈ Finset.Icc (((n + u j : ℕ) : ℤ) - n + 1) ((n + u j : ℕ) : ℤ),
              (1 - (p : ℝ)⁻¹ ^ i))))
      0 = _
  split_ifs with hfin
  · congr 1
    have hpow : (∏ j : Fin k,
        ((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.succ) : ℝ) /
          (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.castSucc) : ℝ))⁻¹ ^ (n + u j)) =
        ((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k)) : ℝ)⁻¹ ^ n) *
          (∏ j : Fin k,
            ((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.succ) : ℝ) /
              (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.castSucc) : ℝ))⁻¹ ^ u j) := by
      simp_rw [pow_add, Finset.prod_mul_distrib, prod_quotCard_ratio_telescope F hfin]
    have hshift : (∏ j : Fin k,
        ∏ i ∈ Finset.Icc (((n + u j : ℕ) : ℤ) - n + 1) ((n + u j : ℕ) : ℤ),
          (1 - (p : ℝ)⁻¹ ^ i)) =
        ∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + u j)) :=
      Finset.prod_congr rfl fun j _ ↦ prod_Icc_shift p n (u j)
    rw [hpow, hshift]
  · rfl

/-- **Lemma 4.2**:
real-valued Haar probability that a non-square matrix chain $(M_1, \dots, M_k)$ of dimensions
$(n + u_{i-1}) \times (n + u_i)$ has image flag $\mathcal{F}$. -/
theorem prob_imFlag_nonsquare_eq (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (u : Fin k → ℕ)
    (F : InjFlag ℤ_[p] n k) :
    (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real {M | imFlag M = F} =
      @ite _ (Finite ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k))) (Classical.propDecidable _)
        (((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k)) : ℝ)⁻¹ ^ n) *
          (∏ j : Fin k,
            ((Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.succ) : ℝ) /
              (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub j.castSucc) : ℝ))⁻¹ ^ u j) *
          (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + u j))))
        0 := by
  rw [measureReal_def, addHaarProb_imFlag_nonsquare_eq p n k u F]
  split_ifs with hfin
  · refine ENNReal.toReal_ofReal (mul_nonneg
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (Finset.prod_nonneg fun j _ ↦ ?_))
    rw [← prod_Icc_shift p n (u j)]
    exact prod_Icc_one_sub_prime_inv_nonneg n (n + u j)
  · simp

/-- **Lemma 3.2**: for a $k$-injective flag $\mathcal{F}$ in
$\mathbb{Z}_p^n$ with finite top quotient $G_k = \mathbb{Z}_p^n / F_k$, independent Haar-random
matrices $M_1, \dots, M_k \in \mathrm{Mat}_n(\mathbb{Z}_p)$ satisfy
$\mathbb{P}(\mathit{im}(M_1, \dots, M_k) = \mathcal{F}) = |G_k|^{-n} \prod_{i=1}^n (1 - p^{-i})^k$.
-/
theorem prob_imFlag_sq_eq (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (n k : ℕ) (F : InjFlag ℤ_[p] n k)
    (hfin : Finite ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k))) :
    (Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p])).real
        {M | imFlag (d := fun _ ↦ n) M = F} =
      (Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k)) : ℝ)⁻¹ ^ n *
        (∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i)) ^ k := by
  rw [measureReal_def, addHaarProb_imFlag_general (fun _ : Fin (k + 1) ↦ n) (fun _ ↦ le_rfl) F]
  split_ifs
  have hprod_eq : (∏ j : Fin k,
      ∏ i ∈ Finset.Icc ((n : ℤ) - n + 1) (n : ℤ), (1 - (p : ℝ)⁻¹ ^ i)) =
      (∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i)) ^ k := by
    rw [Finset.prod_const, Finset.card_fin]
    congr 1
    simpa using prod_Icc_shift p n 0
  rw [prod_quotCard_ratio_telescope F hfin, hprod_eq, ENNReal.toReal_ofReal]
  refine mul_nonneg (by positivity) (pow_nonneg ?_ k)
  have h0 : 0 ≤ ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + 0)) := by
    rw [← prod_Icc_shift p n 0]
    exact prod_Icc_one_sub_prime_inv_nonneg n n
  simpa only [add_zero] using h0

/-! ### 4. Almost-Sure Finiteness of Cokernels (Remark after Theorem 1.2) -/

private lemma finite_quotient_range_of_det_ne_zero {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} (hdet : A.det ≠ 0) :
    Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range A.mulVecLin) := by
  let S : Submodule ℤ_[p] (Fin n → ℤ_[p]) := (p : ℤ_[p]) ^ A.det.valuation • ⊤
  have : Finite ((Fin n → ℤ_[p]) ⧸ S) :=
    Nat.finite_of_card_ne_zero (by
      rw [PadicInt.natCard_quotient_pPow_smul_top]
      exact pow_ne_zero _ hp.out.ne_zero)
  have hle : S ≤ LinearMap.range A.mulVecLin := by
    intro w hw
    rw [Submodule.mem_smul_pointwise_iff_exists] at hw
    obtain ⟨v, -, rfl⟩ := hw
    have hunit : (p : ℤ_[p]) ^ A.det.valuation = ↑(PadicInt.unitCoeff hdet)⁻¹ * A.det := by
      rw [eq_comm, Units.inv_mul_eq_iff_eq_mul]; exact PadicInt.unitCoeff_spec hdet
    refine ⟨(↑(PadicInt.unitCoeff hdet)⁻¹ : ℤ_[p]) • A.adjugate.mulVec v, ?_⟩
    rw [LinearMap.map_smul, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, ← hunit]
  exact Finite.of_surjective _ (Submodule.factor_surjective hle)

private lemma addHaarProb_infinite_range_comp {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {b c n : ℕ}
    (L : (Fin b → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℤ_[p]))
    (hfin : Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range L)) (hnc : n ≤ c) :
    Measure.addHaarProb (Matrix (Fin b) (Fin c) ℤ_[p])
        {M | Infinite ((Fin n → ℤ_[p]) ⧸ LinearMap.range (L.comp M.mulVecLin))} = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show {M : Matrix (Fin b) (Fin c) ℤ_[p] |
        Infinite ((Fin 0 → ℤ_[p]) ⧸ LinearMap.range (L.comp M.mulVecLin))} = ∅ from
      Set.ext fun M ↦ by
        have : Finite ((Fin 0 → ℤ_[p]) ⧸ LinearMap.range (L.comp M.mulVecLin)) :=
          Finite.of_surjective _ (Submodule.mkQ_surjective _)
        simp [not_infinite_iff_finite.mpr this], measure_empty]
  · let F := LinearMap.range L
    have : Module.Free ℤ_[p] F := PadicInt.module_free_submodule_padicInt F
    have : Module.Finite ℤ_[p] F := PadicInt.module_finite_submodule_padicInt F
    let eF : F ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p]) :=
      (Module.finBasis ℤ_[p] F).equivFun.trans
        (LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p]
          (finCongr (PadicInt.finrank_submodule_pi_eq_of_finite_quotient hfin).symm))
    let f : (Fin b → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℤ_[p]) := eF.toLinearMap.comp L.rangeRestrict
    have hf : Function.Surjective f := eF.surjective.comp fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    let Fmat : Matrix (Fin n) (Fin b) ℤ_[p] := LinearMap.toMatrix' f
    have hFmat : Fmat.mulVecLin = f := Matrix.toLin'_toMatrix' f
    choose v hv using fun i : Fin n ↦ hf (Pi.single i (1 : ℤ_[p]))
    let s := (Pi.basisFun ℤ_[p] (Fin n)).constr ℤ_[p] v
    let Smat : Matrix (Fin b) (Fin n) ℤ_[p] := LinearMap.toMatrix' s
    have hFS : Fmat * Smat = 1 := Matrix.toLin'.injective <| by
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_apply', hFmat]
      simpa [Smat, Matrix.toLin'_toMatrix'] using
        ((Pi.basisFun ℤ_[p] (Fin n)).ext fun i ↦ by simp [s, hv] : f ∘ₗ s = LinearMap.id)
    let proj : Matrix (Fin b) (Fin c) ℤ_[p] →+ Matrix (Fin n) (Fin n) ℤ_[p] :=
      { toFun := fun M ↦ (Fmat * M).submatrix id (Fin.castLE hnc)
        map_zero' := by ext i j; simp
        map_add' := fun M N ↦ by ext i j; simp [Matrix.mul_add] }
    have hproj_cont : Continuous proj :=
      (continuous_const.matrix_mul continuous_id).matrix_submatrix id (Fin.castLE hnc)
    have hproj_surj : Function.Surjective proj := fun A ↦
      ⟨Smat * Matrix.of fun i (j : Fin c) ↦ if hj : j.1 < n then A i ⟨j.1, hj⟩ else 0, by
        ext i j
        have hmul : Fmat * (Smat * Matrix.of fun i (j : Fin c) ↦
            if hj : j.1 < n then A i ⟨j.1, hj⟩ else 0) =
            Matrix.of fun i (j : Fin c) ↦ if hj : j.1 < n then A i ⟨j.1, hj⟩ else 0 := by
          rw [← Matrix.mul_assoc, hFS, Matrix.one_mul]
        simp [proj, hmul, j.2]⟩
    have hsub : {M : Matrix (Fin b) (Fin c) ℤ_[p] |
          Infinite ((Fin n → ℤ_[p]) ⧸ LinearMap.range (L.comp M.mulVecLin))} ⊆
        proj ⁻¹' {A : Matrix (Fin n) (Fin n) ℤ_[p] | A.det = 0} := by
      intro M hM; change (proj M).det = 0; by_contra hdet
      have : Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range (proj M).mulVecLin) :=
        finite_quotient_range_of_det_ne_zero hdet
      have hleA : LinearMap.range (proj M).mulVecLin ≤ LinearMap.range (f.comp M.mulVecLin) := by
        rintro _ ⟨x, rfl⟩
        let x' : Fin c → ℤ_[p] := fun j ↦ if hj : j.1 < n then x ⟨j.1, hj⟩ else 0
        refine ⟨x', ?_⟩
        rw [LinearMap.comp_apply, ← hFmat, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul]
        apply funext; intro i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, proj, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, Matrix.submatrix_apply, id_eq]
        let t : Finset (Fin c) := Finset.univ.map ⟨Fin.castLE hnc, Fin.castLE_injective hnc⟩
        calc ∑ j : Fin c, (Fmat * M) i j * x' j
            = ∑ j ∈ t, (Fmat * M) i j * x' j :=
              (Finset.sum_subset (Finset.subset_univ t) fun j _ hj ↦ by
                have hnot : ¬ j.1 < n := fun hlt ↦ hj (Finset.mem_map.mpr
                  ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                simp [x', hnot]).symm
          _ = ∑ j : Fin n, (Fmat * M) i (Fin.castLE hnc j) * x' (Fin.castLE hnc j) :=
              Finset.sum_map _ _ _
          _ = ∑ j : Fin n, (Fmat * M) i (Fin.castLE hnc j) * x j :=
              Finset.sum_congr rfl fun j _ ↦ by simp [x', j.2]
      have : Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range (f.comp M.mulVecLin)) :=
        Finite.of_surjective _ (Submodule.factor_surjective hleA)
      let K : Submodule ℤ_[p] (Fin n → ℤ_[p]) := LinearMap.range (L.comp M.mulVecLin)
      have hKF : K ≤ F := LinearMap.range_comp_le_range M.mulVecLin L
      let φ : ((Fin n → ℤ_[p]) ⧸ K) →ₗ[ℤ_[p]] ((Fin n → ℤ_[p]) ⧸ F) := Submodule.factor hKF
      obtain ⟨eProd⟩ := equiv_prod_ker_of_surjective φ (Submodule.factor_surjective hKF)
      let g : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] LinearMap.ker φ :=
        (K.mkQ.comp (F.subtype.comp eF.symm.toLinearMap)).codRestrict (LinearMap.ker φ) fun w ↦ by
          change Submodule.factor hKF (K.mkQ (eF.symm w : Fin n → ℤ_[p])) = 0
          rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact (eF.symm w).2
      have hg_ker : LinearMap.range (f.comp M.mulVecLin) ≤ LinearMap.ker g := by
        rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]; apply Subtype.ext
        change K.mkQ (eF.symm (eF (L.rangeRestrict (M.mulVecLin x))) : Fin n → ℤ_[p]) = 0
        rw [eF.symm_apply_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨x, rfl⟩
      have : Finite (LinearMap.ker φ) := Finite.of_surjective (Submodule.liftQ _ g hg_ker) <| by
        rintro ⟨z, hz⟩
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K z
        have hvF : v ∈ F := (Submodule.Quotient.mk_eq_zero F).mp hz
        refine ⟨Submodule.Quotient.mk (eF ⟨v, hvF⟩), Subtype.ext ?_⟩
        change K.mkQ (eF.symm (eF ⟨v, hvF⟩) : Fin n → ℤ_[p]) = K.mkQ v
        rw [eF.symm_apply_apply]
      exact (not_finite_iff_infinite.mpr hM) (Finite.of_equiv _ eProd.symm)
    rw [← le_zero_iff]
    calc Measure.addHaarProb (Matrix (Fin b) (Fin c) ℤ_[p])
            {M | Infinite ((Fin n → ℤ_[p]) ⧸ LinearMap.range (L.comp M.mulVecLin))}
        ≤ Measure.addHaarProb (Matrix (Fin b) (Fin c) ℤ_[p])
            (proj ⁻¹' {A : Matrix (Fin n) (Fin n) ℤ_[p] | A.det = 0}) := measure_mono hsub
      _ = Measure.addHaarProb (Matrix (Fin n) (Fin n) ℤ_[p]) {A | A.det = 0} :=
          Measure.addHaarProb_preimage_of_surjective hproj_cont hproj_surj
            (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet
      _ = 0 := Measure.addHaarProb_det_eq_zero hn

private lemma measurableSet_infinite_cokerFlag {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {k : ℕ} (d : Fin (k + 1) → ℕ) :
    MeasurableSet {M : MatrixChain ℤ_[p] d | Infinite ((cokerFlag M).obj (Fin.last k))} := by
  have hcompl : {M : MatrixChain ℤ_[p] d | Infinite ((cokerFlag M).obj (Fin.last k))} =
      (⋃ (x : {x : FlagClass ℤ_[p] k // x.IsFinite}),
        ⋃ (F : {F : InjFlag ℤ_[p] (d 0) k // toFlagClass (quotFlag F) = x.1}),
          {M : MatrixChain ℤ_[p] d | imFlag M = F.1})ᶜ := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact ⟨fun hinf x F hM ↦ (not_finite_iff_infinite.mpr hinf) (by
        rw [← FlagClass.isFinite_toFlagClass_iff, cokerFlag_eq_quotFlag_imFlag, hM, F.2]
        exact x.2),
      fun h ↦ by
        by_contra hnot
        have hfin : Finite ((cokerFlag M).obj (Fin.last k)) := not_infinite_iff_finite.mp hnot
        exact h ⟨toFlagClass (cokerFlag M),
          (FlagClass.isFinite_toFlagClass_iff (cokerFlag M)).mpr hfin⟩ ⟨imFlag M, rfl⟩ rfl⟩
  rw [hcompl]
  have : Countable {x : FlagClass ℤ_[p] k // x.IsFinite} := countable_flagClass_isFinite k
  refine (MeasurableSet.iUnion fun x ↦ ?_).compl
  have : Finite {F : InjFlag ℤ_[p] (d 0) k // toFlagClass (quotFlag F) = x.1} :=
    finite_injFlag_toFlagClass_eq x.1 x.2
  exact MeasurableSet.iUnion fun F ↦ measurableSet_imFlag_eq p F.1

private lemma addHaarProb_infinite_cokerFlag_general {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    ∀ {k : ℕ} (d : Fin (k + 1) → ℕ) (_hd : ∀ j : Fin k, d 0 ≤ d j.succ),
      Measure.addHaarProb (MatrixChain ℤ_[p] d)
        {M | Infinite ((cokerFlag M).obj (Fin.last k))} = 0
  | 0, d, _ => by
    rw [show {M : MatrixChain ℤ_[p] d | Infinite ((cokerFlag M).obj (Fin.last 0))} = ∅ from
      Set.ext fun M ↦ by
        have hfin : Finite ((cokerFlag M).obj (Fin.last 0)) := by
          change Finite ((cokerFlag M).obj 0); exact Finite.of_subsingleton
        exact ⟨fun hinf ↦ (not_finite_iff_infinite.mpr hinf) hfin, False.elim⟩, measure_empty]
  | k + 1, d, hd => by
    let d_init : Fin (k + 1) → ℕ := fun i ↦ d i.castSucc
    let e := matrixChainSplitEquiv (R := ℤ_[p]) d
    let S : Set (MatrixChain ℤ_[p] d_init ×
        Matrix (Fin (d (Fin.last k).castSucc)) (Fin (d (Fin.last (k + 1)))) ℤ_[p]) :=
      e.symm ⁻¹' {M | Infinite ((cokerFlag M).obj (Fin.last (k + 1)))}
    have hS_meas : MeasurableSet S :=
      (measurableSet_infinite_cokerFlag d).preimage
        (continuous_matrixChainSplitEquiv_symm d).measurable
    have hprod : Measure.addHaarProb (MatrixChain ℤ_[p] d)
        {M | Infinite ((cokerFlag M).obj (Fin.last (k + 1)))} =
        ∫⁻ M₁, Measure.addHaarProb
            (Matrix (Fin (d (Fin.last k).castSucc)) (Fin (d (Fin.last (k + 1)))) ℤ_[p])
            (Prod.mk M₁ ⁻¹' S) ∂Measure.addHaarProb (MatrixChain ℤ_[p] d_init) := by
      rw [← e.symm.addHaarProb_preimage (continuous_matrixChainSplitEquiv_symm d)
            (continuous_matrixChainSplitEquiv d),
          Measure.addHaarProb_prod, Measure.prod_apply hS_meas]
    have hIH_ae : ∀ᵐ M₁ ∂Measure.addHaarProb (MatrixChain ℤ_[p] d_init),
        Finite ((Fin (d_init 0) → ℤ_[p]) ⧸ LinearMap.range (chainProdLin M₁ (Fin.last k))) := by
      refine ae_iff.mpr ?_
      have h0 := addHaarProb_infinite_cokerFlag_general (p := p) d_init (fun j ↦ hd j.castSucc)
      simpa only [not_finite_iff_infinite, cokerFlag_eq_quotFlag_imFlag, quotFlag_obj,
        imFlag_sub] using h0
    rw [hprod, lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS_meas).aemeasurable]
    filter_upwards [hIH_ae] with M₁ hM₁
    have hslice : Prod.mk M₁ ⁻¹' S =
        {M₂ | Infinite ((Fin (d_init 0) → ℤ_[p]) ⧸
          LinearMap.range ((chainProdLin M₁ (Fin.last k)).comp M₂.mulVecLin))} := by
      ext M₂
      change Infinite ((Fin (d 0) → ℤ_[p]) ⧸
          LinearMap.range (chainProdLin (e.symm (M₁, M₂)) (Fin.last (k + 1)))) ↔ _
      rw [chainProdLin_split_last]
      rfl
    rw [hslice]
    exact addHaarProb_infinite_range_comp (chainProdLin M₁ (Fin.last k)) hM₁ (hd (Fin.last k))

/-- **Remark after Theorem 1.2**: for non-square Haar-random matrix chains of dimensions
$(n + u_{i-1}) \times (n + u_i)$, the locus where $|\mathrm{cok}(M_1 \cdots M_k)| = \infty$ has
Haar measure $0$. -/
theorem addHaarProb_infinite_cokerFlag_nonsquare (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (u : Fin k → ℕ) :
    Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))
      {M | Infinite ((cokerFlag M).obj (Fin.last k))} = 0 :=
  addHaarProb_infinite_cokerFlag_general (fun i ↦ n + uExt u i) (fun j ↦ by simp)

/-- **Remark after Theorem 1.2 (almost-sure finiteness)**: independent Haar-random matrices
$M_i \in \mathrm{Mat}_{(n + u_{i-1}) \times (n + u_i)}(\mathbb{Z}_p)$ almost surely have finite
top cokernel $|\mathrm{cok}(M_1 \cdots M_k)| < \infty$. -/
theorem ae_finite_cokerFlag_nonsquare (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (u : Fin k → ℕ) :
    ∀ᵐ M ∂Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i)),
      Finite ((cokerFlag M).obj (Fin.last k)) := by
  refine ae_iff.mpr ?_
  simpa only [not_finite_iff_infinite] using addHaarProb_infinite_cokerFlag_nonsquare p n k u

/-! ### 5. Theorem 1.2 and Total Mass -/

private lemma measurableSet_cokerFlag_eq_of_isFinite {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {k : ℕ} (d : Fin (k + 1) → ℕ)
    {x : FlagClass ℤ_[p] k} (hfin : x.IsFinite) :
    MeasurableSet {M : MatrixChain ℤ_[p] d | toFlagClass (cokerFlag M) = x} := by
  have : Finite {F : InjFlag ℤ_[p] (d 0) k // toFlagClass (quotFlag F) = x} :=
    finite_injFlag_toFlagClass_eq x hfin
  rw [show {M : MatrixChain ℤ_[p] d | toFlagClass (cokerFlag M) = x} =
      ⋃ F : {F : InjFlag ℤ_[p] (d 0) k // toFlagClass (quotFlag F) = x}, {M | imFlag M = F.1} from
    Set.ext fun M ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cokerFlag_eq_quotFlag_imFlag]
      exact ⟨fun h ↦ ⟨⟨imFlag M, h⟩, rfl⟩, fun ⟨F, hF⟩ ↦ hF ▸ F.2⟩]
  exact MeasurableSet.iUnion fun F ↦ measurableSet_imFlag_eq p F.1

private lemma prob_cokerFlag_general_eq_zero_of_not {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {k : ℕ} (d : Fin (k + 1) → ℕ)
    (hd : ∀ j : Fin k, d 0 ≤ d j.succ) {x : FlagClass ℤ_[p] k}
    (hnot : ¬ (x.IsFinite ∧ x.rank p ≤ d 0)) :
    (Measure.addHaarProb (MatrixChain ℤ_[p] d)).real {M | toFlagClass (cokerFlag M) = x} = 0 := by
  by_cases hfin : x.IsFinite
  · have hlt : d 0 < x.rank p := lt_of_not_ge fun hle ↦ hnot ⟨hfin, hle⟩
    rw [show {M : MatrixChain ℤ_[p] d | toFlagClass (cokerFlag M) = x} = ∅ from
      Set.ext fun M ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hM
        have : Finite {F : InjFlag ℤ_[p] (d 0) k // toFlagClass (quotFlag F) = x} :=
          finite_injFlag_toFlagClass_eq x hfin
        exact (Nat.card_pos_iff.mpr ⟨⟨⟨imFlag M, hM⟩⟩, inferInstance⟩).ne'
          (natCard_injFlag_toFlagClass_eq_zero_of_lt_rank x hfin hlt), measureReal_empty]
  · have hsub : {M : MatrixChain ℤ_[p] d | toFlagClass (cokerFlag M) = x} ⊆
        {M | Infinite ((cokerFlag M).obj (Fin.last k))} := fun M hM ↦ by
      change Infinite _
      rw [← not_finite_iff_infinite]
      intro hfinM
      exact hfin (hM ▸ (FlagClass.isFinite_toFlagClass_iff (cokerFlag M)).mpr hfinM)
    rw [measureReal_def, ← ENNReal.toReal_zero]
    exact congrArg ENNReal.toReal
      (le_zero_iff.mp ((measure_mono hsub).trans (addHaarProb_infinite_cokerFlag_general d hd).le))

private lemma prob_cokerFlag_general_eq_mul_of_const {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {k : ℕ} (d : Fin (k + 1) → ℕ)
    {x : FlagClass ℤ_[p] k} (hfin : x.IsFinite) (hrk : x.rank p ≤ d 0) (c : ℝ)
    (hc : ∀ F : InjFlag ℤ_[p] (d 0) k, toFlagClass (quotFlag F) = x →
      (Measure.addHaarProb (MatrixChain ℤ_[p] d)).real {M | imFlag M = F} =
        (x.objCard (Fin.last k) : ℝ)⁻¹ ^ d 0 * c) :
    (Measure.addHaarProb (MatrixChain ℤ_[p] d)).real {M | toFlagClass (cokerFlag M) = x} =
      (c / (x.autCard : ℝ)) *
        ∏ i ∈ Finset.Icc (d 0 - x.rank p + 1) (d 0), (1 - (p : ℝ)⁻¹ ^ i) := by
  have : Finite {F : InjFlag ℤ_[p] (d 0) k // toFlagClass (quotFlag F) = x} :=
    finite_injFlag_toFlagClass_eq x hfin
  let _ : Fintype {F : InjFlag ℤ_[p] (d 0) k // toFlagClass (quotFlag F) = x} := Fintype.ofFinite _
  have hunion : {M : MatrixChain ℤ_[p] d | toFlagClass (cokerFlag M) = x} =
      ⋃ F : {F : InjFlag ℤ_[p] (d 0) k // toFlagClass (quotFlag F) = x}, {M | imFlag M = F.1} := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cokerFlag_eq_quotFlag_imFlag]
    exact ⟨fun h ↦ ⟨⟨imFlag M, h⟩, rfl⟩, fun ⟨F, hF⟩ ↦ hF ▸ F.2⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun F :
      {F : InjFlag ℤ_[p] (d 0) k // toFlagClass (quotFlag F) = x} ↦
        {M : MatrixChain ℤ_[p] d | imFlag M = F.1}) := fun F₁ F₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; exact fun M h1 h2 ↦ hne (Subtype.ext (h1.symm.trans h2))
  rw [hunion, measureReal_iUnion_fintype hdisj (fun F ↦ measurableSet_imFlag_eq p F.1)]
  simp_rw [fun F : {F : InjFlag ℤ_[p] (d 0) k // toFlagClass (quotFlag F) = x} ↦ hc F.1 F.2,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    natCard_injFlag_toFlagClass_eq x hfin hrk]
  have hcard_ne : (x.objCard (Fin.last k) : ℝ) ≠ 0 := by
    have : Finite (x.rep.obj (Fin.last k)) :=
      (FlagClass.isFinite_toFlagClass_iff x.rep).mp (by rwa [toFlagClass_rep])
    rw [show x.objCard (Fin.last k) = Nat.card (x.rep.obj (Fin.last k)) by
      simpa [toFlagClass_rep] using FlagClass.objCard_toFlagClass x.rep (Fin.last k)]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcancel : (x.objCard (Fin.last k) : ℝ) ^ d 0 * (x.objCard (Fin.last k) : ℝ)⁻¹ ^ d 0 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hcard_ne, one_pow]
  calc ((x.objCard (Fin.last k) : ℝ) ^ d 0 / (x.autCard : ℝ)) *
        (∏ i ∈ Finset.Icc (d 0 - x.rank p + 1) (d 0), (1 - (p : ℝ)⁻¹ ^ i)) *
        ((x.objCard (Fin.last k) : ℝ)⁻¹ ^ d 0 * c)
      = ((x.objCard (Fin.last k) : ℝ) ^ d 0 * (x.objCard (Fin.last k) : ℝ)⁻¹ ^ d 0) *
        ((c / (x.autCard : ℝ)) *
          ∏ i ∈ Finset.Icc (d 0 - x.rank p + 1) (d 0), (1 - (p : ℝ)⁻¹ ^ i)) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- **Theorem 1.2** (flag-class form):
for $M_i \in \mathrm{Mat}_{(n + u_{i-1}) \times (n + u_i)}(\mathbb{Z}_p)$ independent and
Haar-random ($u_0 = 0$) and any flag isomorphism class $x \in \mathbf{Fl}_k(\mathbb{Z}_p)$,
$\mathbb{P}(\mathbf{cok}(M_1, \dots, M_k) = x)$ equals the exact product formula when
$|G_k| < \infty$ and $r(G_k) \le n$, and $0$ otherwise. -/
theorem prob_cokerFlag_nonsquare_eq (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (u : Fin k → ℕ)
    (x : FlagClass ℤ_[p] k) :
    (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
        {M | toFlagClass (cokerFlag M) = x} =
      @ite _ (x.IsFinite ∧ x.rank p ≤ n) (Classical.propDecidable _)
        (((∏ j : Fin k, ((x.objCard j.succ : ℝ) / (x.objCard j.castSucc : ℝ))⁻¹ ^ u j) /
            (x.autCard : ℝ)) *
          (∏ i ∈ Finset.Icc (n - x.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i)) *
          (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + u j))))
        0 := by
  split_ifs with hcond
  · rcases hcond with ⟨hfin, hrk⟩
    have hmul := prob_cokerFlag_general_eq_mul_of_const (p := p) (fun i ↦ n + uExt u i) hfin
      (by simpa using hrk)
      ((∏ j : Fin k, ((x.objCard j.succ : ℝ) / (x.objCard j.castSucc : ℝ))⁻¹ ^ u j) *
        (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + u j))))
      (fun F hF ↦ by
        let F' : InjFlag ℤ_[p] n k := F
        have hF' : toFlagClass (quotFlag F') = x := hF
        have hfinF : Finite ((Fin n → ℤ_[p]) ⧸ F'.sub (Fin.last k)) := by
          rw [← quotFlag_obj F' (Fin.last k), ← FlagClass.isFinite_toFlagClass_iff, hF']
          exact hfin
        have hcardF : ∀ i : Fin (k + 1),
            Nat.card ((Fin n → ℤ_[p]) ⧸ F'.sub i) = x.objCard i := fun i ↦ by
          rw [← quotFlag_obj F' i, ← FlagClass.objCard_toFlagClass, hF']
        change (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
            {M | imFlag M = F'} =
          (x.objCard (Fin.last k) : ℝ)⁻¹ ^ n * _
        rw [prob_imFlag_nonsquare_eq p n k u F']
        split_ifs
        simp_rw [hcardF]; ring)
    rw [hmul]
    simp only [uExt_zero, add_zero]
    ring
  · exact prob_cokerFlag_general_eq_zero_of_not (fun i ↦ n + uExt u i) (fun j ↦ by simp) hcond

/-- **Theorem 1.2** (concrete surjective
flag form): exact probability that $\mathbf{cok}(M_1, \dots, M_k) \simeq \mathbf{G}$. -/
theorem prob_cokerFlag_nonsquare_equiv_eq (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (u : Fin k → ℕ)
    (G : SurjFlag ℤ_[p] k) :
    (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
        {M | Nonempty (SurjFlagEquiv (cokerFlag M) G)} =
      @ite _ (Finite (G.obj (Fin.last k)) ∧ padicRank p (G.obj (Fin.last k)) ≤ n)
        (Classical.propDecidable _)
        (((∏ j : Fin k, ((Nat.card (G.obj j.succ) : ℝ) /
            (Nat.card (G.obj j.castSucc) : ℝ))⁻¹ ^ u j) /
            (Nat.card (SurjFlagAut G) : ℝ)) *
          (∏ i ∈ Finset.Icc (n - padicRank p (G.obj (Fin.last k)) + 1) n, (1 - (p : ℝ)⁻¹ ^ i)) *
          (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + u j))))
        0 := by
  have hset : {M : MatrixChain ℤ_[p] (fun i ↦ n + uExt u i) |
      Nonempty (SurjFlagEquiv (cokerFlag M) G)} =
      {M | toFlagClass (cokerFlag M) = toFlagClass G} :=
    Set.ext fun M ↦ (toFlagClass_eq_iff (cokerFlag M) G).symm
  rw [hset, prob_cokerFlag_nonsquare_eq p n k u (toFlagClass G)]
  have hiff : ((toFlagClass G).IsFinite ∧ (toFlagClass G).rank p ≤ n) ↔
      (Finite (G.obj (Fin.last k)) ∧ padicRank p (G.obj (Fin.last k)) ≤ n) := by
    rw [FlagClass.isFinite_toFlagClass_iff, FlagClass.rank_toFlagClass]
  split_ifs with h1 h2 h2
  · simp only [FlagClass.rank_toFlagClass, FlagClass.objCard_toFlagClass,
      FlagClass.autCard_toFlagClass]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

private lemma tendsto_finset_prod_real {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n ↦ ∏ i ∈ s, f i n) Filter.atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_tail_one {p : ℕ} [hp : Fact p.Prime] (r : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∏ i ∈ Finset.Icc (n - r + 1) n, (1 - (p : ℝ)⁻¹ ^ i))
      Filter.atTop (nhds 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hterm : ∀ m : Fin r, Filter.Tendsto (fun n : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ (n - (m : ℕ)))
      Filter.atTop (nhds 1) := fun m ↦ by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (p : ℝ)⁻¹ ^ (n - (m : ℕ))) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt).comp
        (Filter.tendsto_sub_atTop_nat (m : ℕ))
    simpa using tendsto_const_nhds.sub hpow
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ ∏ m : Fin r, (1 - (p : ℝ)⁻¹ ^ (n - (m : ℕ)))) Filter.atTop (nhds 1) := by
    simpa using tendsto_finset_prod_real Finset.univ _ (fun _ ↦ 1) fun m _ ↦ hterm m
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop r] with n hn
  refine Finset.prod_bij (fun (m : Fin r) _ ↦ n - (m : ℕ))
    (fun m _ ↦ Finset.mem_Icc.mpr (by have := m.isLt; omega))
    (fun m₁ _ m₂ _ h ↦ Fin.ext (by have := m₁.isLt; have := m₂.isLt; omega))
    (fun i hi ↦ by
      simp only [Finset.mem_Icc] at hi
      exact ⟨⟨n - i, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

private lemma tendsto_prod_one_sub_shift {p : ℕ} [hp : Fact p.Prime] (u : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + u)))
      Filter.atTop (nhds (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1 + u)))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hsum : Summable (fun i : ℕ ↦ ‖(p : ℝ)⁻¹ ^ (i + 1 + u)‖) := by
    refine ((summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left
      (((p : ℝ)⁻¹) ^ (1 + u))).congr fun i ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), ← pow_add, add_comm (1 + u) i, add_assoc]
  refine (multipliable_one_sub_of_summable hsum).hasProd.tendsto_prod_nat.congr fun n ↦ ?_
  exact Finset.prod_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

/-- **Theorem 1.2**: limiting flag cokernel distribution as
$n \to \infty$ for non-square matrix chains with excess parameters $u_1, \dots, u_k \in \mathbb{N}$.
-/
theorem tendsto_prob_cokerFlag_nonsquare (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (k : ℕ) (u : Fin k → ℕ)
    (x : FlagClass ℤ_[p] k) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
        {M | toFlagClass (cokerFlag M) = x})
      Filter.atTop
      (nhds (@ite _ x.IsFinite (Classical.propDecidable _)
        (((∏ j : Fin k, ((x.objCard j.succ : ℝ) / (x.objCard j.castSucc : ℝ))⁻¹ ^ u j) /
            (x.autCard : ℝ)) *
          (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1 + u j))))
        0)) := by
  split_ifs with hfin
  · let C : ℝ :=
      (∏ j : Fin k, ((x.objCard j.succ : ℝ) / (x.objCard j.castSucc : ℝ))⁻¹ ^ u j) /
        (x.autCard : ℝ)
    have hprod_inf : Filter.Tendsto
        (fun n : ℕ ↦ ∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + u j)))
        Filter.atTop (nhds (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1 + u j)))) :=
      tendsto_finset_prod_real Finset.univ _ _ fun j _ ↦ tendsto_prod_one_sub_shift (p := p) (u j)
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ C * (∏ i ∈ Finset.Icc (n - x.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i)) *
          (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ (i + u j))))
        Filter.atTop (nhds (C * ∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1 + u j)))) := by
      simpa only [mul_one] using
        (tendsto_const_nhds.mul (tendsto_prod_tail_one (p := p) (x.rank p))).mul hprod_inf
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (x.rank p)] with n hn
    rw [prob_cokerFlag_nonsquare_eq p n k u x]
    split_ifs with h
    · rfl
    · exact absurd ⟨hfin, hn⟩ h
  · have hzero : ∀ n : ℕ,
        (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
          {M | toFlagClass (cokerFlag M) = x} = 0 := fun n ↦ by
      rw [prob_cokerFlag_nonsquare_eq p n k u x]
      split_ifs with h
      · exact absurd h.1 hfin
      · rfl
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- **Total-mass normalization for non-square matrix chains**: the flag cokernel probabilities
over all isomorphism classes $x \in \mathbf{Fl}_k(\mathbb{Z}_p)$ sum to $1$. -/
theorem hasSum_prob_cokerFlag_nonsquare_one (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (u : Fin k → ℕ) :
    HasSum
      (fun x : FlagClass ℤ_[p] k ↦
        (Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))).real
          {M | toFlagClass (cokerFlag M) = x})
      1 := by
  let μ := Measure.addHaarProb (MatrixChain ℤ_[p] (fun i ↦ n + uExt u i))
  let S : Set (FlagClass ℤ_[p] k) := {x | x.IsFinite}
  rw [← hasSum_subtype_iff_of_support_subset (s := S) (fun x hx ↦ by
    by_contra hnot
    exact hx (by
      change μ.real {M | toFlagClass (cokerFlag M) = x} = 0
      rw [prob_cokerFlag_nonsquare_eq p n k u x]
      split_ifs with h
      · exact absurd h.1 hnot
      · rfl))]
  have : Countable S := countable_flagClass_isFinite k
  have hdisj : Pairwise (Function.onFun Disjoint fun x : S ↦
      {M : MatrixChain ℤ_[p] (fun i ↦ n + uExt u i) | toFlagClass (cokerFlag M) = x.1}) :=
    fun x₁ x₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      exact fun M h1 h2 ↦ hne (Subtype.ext (h1.symm.trans h2))
  have hunion : (⋃ x : S, {M : MatrixChain ℤ_[p] (fun i ↦ n + uExt u i) |
        toFlagClass (cokerFlag M) = x.1}) =
      {M | Infinite ((cokerFlag M).obj (Fin.last k))}ᶜ := by
    ext M
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, not_infinite_iff_finite]
    exact ⟨fun ⟨x, hx⟩ ↦ (FlagClass.isFinite_toFlagClass_iff (cokerFlag M)).mp (hx ▸ x.2),
      fun hfin ↦ ⟨⟨toFlagClass (cokerFlag M),
        (FlagClass.isFinite_toFlagClass_iff (cokerFlag M)).mpr hfin⟩, rfl⟩⟩
  have htsum_enn : (∑' x : S, μ {M | toFlagClass (cokerFlag M) = x.1}) = 1 := by
    rw [← MeasureTheory.measure_iUnion hdisj fun x ↦ measurableSet_cokerFlag_eq_of_isFinite _ x.2,
      hunion, measure_compl (measurableSet_infinite_cokerFlag _) (measure_ne_top μ _),
      Measure.addHaarProb_univ, addHaarProb_infinite_cokerFlag_nonsquare p n k u, tsub_zero]
  have hhas_enn : HasSum (fun x : S ↦ μ {M | toFlagClass (cokerFlag M) = x.1}) 1 := by
    rw [← htsum_enn]; exact CompleteLattice.summable.hasSum
  have htend := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hhas_enn
  rw [ENNReal.toReal_one] at htend
  refine htend.congr fun s ↦ ?_
  simp only [Function.comp_apply, measureReal_def]
  exact ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ _

/-! ### 6. Theorem 1.1 and Remark -/

/-- **Theorem 1.1**: for independent Haar-random
matrices $M_1, \dots, M_k \in \mathrm{Mat}_n(\mathbb{Z}_p)$ and a finite flag class
$x \in \mathbf{Fl}_k(\mathbb{Z}_p)$ with $r(x) \le n$,
$\mathbb{P}(\mathbf{cok}(M_1, \dots, M_k) = x) = |\mathrm{Aut}(x)|^{-1}
\left(\prod_{i = n - r(x) + 1}^n (1 - p^{-i})\right) \left(\prod_{i = 1}^n (1 - p^{-i})\right)^k$.
-/
theorem prob_cokerFlag_sq_eq (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ)
    {x : FlagClass ℤ_[p] k} (hfin : x.IsFinite) (hn : x.rank p ≤ n) :
    (Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p])).real
        {M | toFlagClass (cokerFlag (d := fun _ ↦ n) M) = x} =
      (x.autCard : ℝ)⁻¹ *
        (∏ i ∈ Finset.Icc (n - x.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i)) *
        (∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i)) ^ k := by
  rw [prob_cokerFlag_general_eq_mul_of_const (fun _ : Fin (k + 1) ↦ n) hfin hn
    ((∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i)) ^ k) fun F hF ↦ ?_]
  · ring
  · have hfinF : Finite ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k)) := by
      rw [← quotFlag_obj F (Fin.last k), ← FlagClass.isFinite_toFlagClass_iff, hF]; exact hfin
    have hcardF : Nat.card ((Fin n → ℤ_[p]) ⧸ F.sub (Fin.last k)) = x.objCard (Fin.last k) := by
      rw [← quotFlag_obj F (Fin.last k), ← FlagClass.objCard_toFlagClass, hF]
    rw [prob_imFlag_sq_eq p n k F hfinF, hcardF]

/-- **Remark after Theorem 1.1**: if $|G_k| = \infty$ or $n < r(G_k)$, then
$\mathbb{P}_{M_1, \dots, M_k \in \mathrm{Mat}_n(\mathbb{Z}_p)}(\mathbf{cok}(M_1, \dots, M_k) = x)
= 0$. -/
theorem prob_cokerFlag_sq_eq_zero_of_infinite_or_lt_rank (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ)
    {x : FlagClass ℤ_[p] k} (h : ¬ x.IsFinite ∨ n < x.rank p) :
    (Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p])).real
        {M | toFlagClass (cokerFlag (d := fun _ ↦ n) M) = x} = 0 :=
  prob_cokerFlag_general_eq_zero_of_not (fun _ : Fin (k + 1) ↦ n) (fun _ ↦ le_rfl)
    (fun ⟨hfin, hrk⟩ ↦ h.elim (fun hnf ↦ hnf hfin) (fun hlt ↦ hrk.not_gt hlt))

/-- **Theorem 1.1 (limiting flag Cohen--Lenstra distribution)**: as $n \to \infty$, for any
finite flag class $x \in \mathbf{Fl}_k(\mathbb{Z}_p)$,
$\mathbb{P}_{M_1, \dots, M_k \in \mathrm{Mat}_n(\mathbb{Z}_p)}(\mathbf{cok}(M_1, \dots, M_k) = x)
\to |\mathrm{Aut}(x)|^{-1} \left(\prod_{i = 1}^\infty (1 - p^{-i})\right)^k$. -/
theorem tendsto_prob_cokerFlag_sq (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (k : ℕ)
    {x : FlagClass ℤ_[p] k} (hfin : x.IsFinite) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p])).real
        {M | toFlagClass (cokerFlag (d := fun _ ↦ n) M) = x})
      Filter.atTop
      (nhds ((x.autCard : ℝ)⁻¹ * (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1))) ^ k)) := by
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ (∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i)) ^ k)
      Filter.atTop (nhds ((∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1))) ^ k)) := by
    simpa only [add_zero] using (tendsto_prod_one_sub_shift (p := p) 0).pow k
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (x.autCard : ℝ)⁻¹ *
        (∏ i ∈ Finset.Icc (n - x.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i)) *
        (∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i)) ^ k)
      Filter.atTop (nhds ((x.autCard : ℝ)⁻¹ * (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1))) ^ k)) := by
    simpa only [mul_one] using
      (tendsto_const_nhds.mul (tendsto_prod_tail_one (p := p) (x.rank p))).mul hprod
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (x.rank p)] with n hn
  exact (prob_cokerFlag_sq_eq p n k hfin hn).symm

/-- **Theorem 1.1** (concrete surjective flag form):
exact probability that $\mathbf{cok}(M_1, \dots, M_k) \simeq \mathbf{G}$ for independent
Haar-random matrices $M_1, \dots, M_k \in \mathrm{Mat}_n(\mathbb{Z}_p)$. -/
theorem prob_cokerFlag_sq_equiv_eq (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (G : SurjFlag ℤ_[p] k)
    (hfin : Finite (G.obj (Fin.last k))) (hn : padicRank p (G.obj (Fin.last k)) ≤ n) :
    (Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p])).real
        {M | Nonempty (SurjFlagEquiv (cokerFlag (d := fun _ ↦ n) M) G)} =
      (Nat.card (SurjFlagAut G) : ℝ)⁻¹ *
        (∏ i ∈ Finset.Icc (n - padicRank p (G.obj (Fin.last k)) + 1) n, (1 - (p : ℝ)⁻¹ ^ i)) *
        (∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i)) ^ k := by
  have hset : {M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p] |
      Nonempty (SurjFlagEquiv (cokerFlag (d := fun _ ↦ n) M) G)} =
      {M | toFlagClass (cokerFlag (d := fun _ ↦ n) M) = toFlagClass G} :=
    Set.ext fun M ↦ (toFlagClass_eq_iff (cokerFlag (d := fun _ ↦ n) M) G).symm
  rw [hset, prob_cokerFlag_sq_eq p n k ((FlagClass.isFinite_toFlagClass_iff G).mpr hfin)
    (by rwa [FlagClass.rank_toFlagClass]),
    FlagClass.autCard_toFlagClass, FlagClass.rank_toFlagClass]

/-- **Remark after Theorem 1.1** (concrete surjective flag form): if $|G_k| = \infty$ or
$n < r(G_k)$, then $\mathbb{P}(\mathbf{cok}(M_1, \dots, M_k) \simeq \mathbf{G}) = 0$. -/
theorem prob_cokerFlag_sq_equiv_eq_zero_of_infinite_or_lt_rank (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (G : SurjFlag ℤ_[p] k)
    (h : ¬ Finite (G.obj (Fin.last k)) ∨ n < padicRank p (G.obj (Fin.last k))) :
    (Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p])).real
        {M | Nonempty (SurjFlagEquiv (cokerFlag (d := fun _ ↦ n) M) G)} = 0 := by
  have hset : {M : Fin k → Matrix (Fin n) (Fin n) ℤ_[p] |
      Nonempty (SurjFlagEquiv (cokerFlag (d := fun _ ↦ n) M) G)} =
      {M | toFlagClass (cokerFlag (d := fun _ ↦ n) M) = toFlagClass G} :=
    Set.ext fun M ↦ (toFlagClass_eq_iff (cokerFlag (d := fun _ ↦ n) M) G).symm
  rw [hset]
  refine prob_cokerFlag_sq_eq_zero_of_infinite_or_lt_rank p n k ?_
  rw [FlagClass.isFinite_toFlagClass_iff, FlagClass.rank_toFlagClass]
  exact h

/-- **Theorem 1.1 (limiting flag Cohen--Lenstra distribution, concrete surjective flag form)**:
as $n \to \infty$, for any $k$-surjective flag $\mathbf{G}$ with $|G_k| < \infty$,
$\mathbb{P}_{M_1, \dots, M_k \in \mathrm{Mat}_n(\mathbb{Z}_p)}(\mathbf{cok}(M_1, \dots, M_k) \simeq
\mathbf{G}) \to |\mathrm{Aut}(\mathbf{G})|^{-1} \left(\prod_{i = 1}^\infty (1 - p^{-i})\right)^k$.
-/
theorem tendsto_prob_cokerFlag_sq_equiv (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (k : ℕ) (G : SurjFlag ℤ_[p] k)
    (hfin : Finite (G.obj (Fin.last k))) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p])).real
        {M | Nonempty (SurjFlagEquiv (cokerFlag (d := fun _ ↦ n) M) G)})
      Filter.atTop
      (nhds ((Nat.card (SurjFlagAut G) : ℝ)⁻¹ *
        (∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1))) ^ k)) := by
  have htend := tendsto_prob_cokerFlag_sq p k ((FlagClass.isFinite_toFlagClass_iff G).mpr hfin)
  rw [FlagClass.autCard_toFlagClass] at htend
  refine htend.congr fun n ↦ ?_
  exact congrArg _ (Set.ext fun M ↦ (toFlagClass_eq_iff (cokerFlag (d := fun _ ↦ n) M) G))

end Papers.arxiv_2403_09909
