module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "On properties of Schmidt
   Decomposition", arXiv:2411.05703 (v2), https://arxiv.org/abs/2411.05703. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05703.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases

/-!
# Local Unitary Equivalence, Qubit Schmidt Bases, System Partitions, and Purifications

Formalizes **Theorem 3** (`\label{thm:multiUnitary}`), **Observations 1, 2, and 3** (two-qubit and
three-qubit Schmidt bases and general $n$-qubit partition bounds), canonical spectral purifications,
**Lemma 1** (`\label{thm:twopure}`), and **Theorem 10** (invariance of multipartite Schmidt
decomposability across purifications) of Mithilesh Kumar, *"On properties of Schmidt
Decomposition"*, `arXiv:2411.05703v2`.

## Main declarations

- `Papers.«arxiv-2411.05703».IsSchmidtDecomposition.localUnitaryAct`,
  `hasSchmidtCoeffs_unique`, `exists_localUnitaryAct_eq_iff_same_schmidtCoeffs`: local unitary
  preservation of Schmidt decompositions, intrinsic uniqueness of Schmidt coefficient multisets,
  and **Theorem 3** (`\label{thm:multiUnitary}`).
- `Papers.«arxiv-2411.05703».twoQubitStdBasis1`, `twoQubitStdBasis2`,
  `two_qubit_schmidtBasis_rank_one`, `two_qubit_schmidtBasis_rank_two`,
  `not_two_qubit_schmidtBasis_of_gt_two`: **Observation 1** and three-qubit analogues.
- `Papers.«arxiv-2411.05703».PartFiber`, `no_schmidtRank_three_three_qubits`,
  `schmidtRank_le_two_pow_div_two_qubits`,
  `exists_balanced_bipartition_state_achieving_two_pow_div_two`: **Observations 2 and 3**.
- `Papers.«arxiv-2411.05703».exists_isPurification`, `exists_unitary_of_isPurification`,
  `purification_schmidtDecomposable_dichotomy`,
  `isSchmidtDecomposable_purification_iff_across_spaces`,
  `exists_two_qubit_purification_dichotomy_witnesses`: **Lemma 1** (`\label{thm:twopure}`) and
  **Theorem 10** with non-vacuous two-qubit witnesses.

## Source correspondence

- `main.tex`, Section II (`Theorem 3`, lines 244–268;
  `Observations 1–3`, lines 277–286) and Section III (`Lemma 1` and `Theorem 10`, lines 444–479).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_05703

open Matrix
open QuantumInformation (IsNormalizedState isNormalizedState_iff)
open scoped ComplexInnerProductSpace ComplexOrder Kronecker MatrixOrder

universe u

/-! ### 1. Local Unitary Equivalence and Theorem 3 (`\label{thm:multiUnitary}`) -/

section LocalUnitary

private def finCardEmb {β : Type*} [Fintype β] {r : ℕ} (hr : r ≤ Fintype.card β) : Fin r ↪ β :=
  ⟨fun l ↦ (Fintype.equivFin β).symm (Fin.castLE hr l),
    (Fintype.equivFin β).symm.injective.comp (Fin.castLE_injective hr)⟩

private theorem euclid_sum_apply {β κ : Type*} (s : Finset κ)
    (f : κ → EuclideanSpace ℂ β) (x : β) :
    (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_extend_zero {α β M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] (emb : α ↪ β) (g : β → M)
    (h0 : ∀ b, (¬ ∃ a, emb a = b) → g b = 0) :
    (∑ b : β, g b) = ∑ a : α, g (emb a) := by
  classical
  let S := Finset.univ.image emb
  have hsub : (∑ b : β, g b) = ∑ b ∈ S, g b := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun b _ hb ↦ ?_
    exact h0 b (by simpa [S] using hb)
  rw [hsub, Finset.sum_image fun _ _ _ _ h ↦ emb.injective h]

private theorem orthonormal_domRestrict_extend {β : Type*} [Fintype β] {r : ℕ}
    (emb : Fin r ↪ β) {e : Fin r → EuclideanSpace ℂ β} (he : Orthonormal ℂ e) :
    Orthonormal ℂ ((Set.range emb).domRestrict (Function.extend emb e 0)) := by
  let eqv : Fin r ≃ Set.range emb := Equiv.ofInjective emb emb.injective
  have hcomp : (Set.range emb).domRestrict (Function.extend emb e 0) = e ∘ eqv.symm := by
    funext x
    obtain ⟨l, hl⟩ := x.2
    have hsymm : eqv.symm x = l := eqv.symm_apply_eq.mpr (Subtype.ext hl.symm)
    simp [hsymm, ← hl, emb.injective.extend_apply]
  rw [hcomp]
  exact he.comp eqv.symm eqv.symm.injective

private theorem exists_unitary_extending_orthonormal {β : Type*} [Fintype β] [DecidableEq β]
    {r : ℕ} {e₁ e₂ : Fin r → EuclideanSpace ℂ β}
    (he₁ : Orthonormal ℂ e₁) (he₂ : Orthonormal ℂ e₂) :
    ∃ U : Matrix.unitaryGroup β ℂ, ∀ l : Fin r, unitaryVecAct U (e₂ l) = e₁ l := by
  have hr : r ≤ Fintype.card β := by
    simpa [finrank_euclideanSpace] using he₁.linearIndependent.fintype_card_le_finrank
  let emb := finCardEmb hr
  obtain ⟨B₁, hB₁⟩ :=
    (orthonormal_domRestrict_extend emb he₁).exists_orthonormalBasis_extension_of_card_eq
      (finrank_euclideanSpace (𝕜 := ℂ) (ι := β))
  obtain ⟨B₂, hB₂⟩ :=
    (orthonormal_domRestrict_extend emb he₂).exists_orthonormalBasis_extension_of_card_eq
      (finrank_euclideanSpace (𝕜 := ℂ) (ι := β))
  let stdB := EuclideanSpace.basisFun β ℂ
  let W₁ : Matrix.unitaryGroup β ℂ :=
    ⟨stdB.toBasis.toMatrix B₁.toBasis, stdB.toMatrix_orthonormalBasis_mem_unitary B₁⟩
  let W₂ : Matrix.unitaryGroup β ℂ :=
    ⟨stdB.toBasis.toMatrix B₂.toBasis, stdB.toMatrix_orthonormalBasis_mem_unitary B₂⟩
  have hcol : ∀ (B : OrthonormalBasis β ℂ (EuclideanSpace ℂ β)) (b : β),
      (stdB.toBasis.toMatrix B.toBasis) *ᵥ Pi.single b 1 = (B b).ofLp := fun B b ↦ by
    ext x; rw [Matrix.mulVec_single_one]; rfl
  refine ⟨W₁ * star W₂, fun l ↦ ?_⟩
  have hl₁ : B₁ (emb l) = e₁ l := (hB₁ (emb l) ⟨l, rfl⟩).trans (emb.injective.extend_apply e₁ 0 l)
  have hl₂ : B₂ (emb l) = e₂ l := (hB₂ (emb l) ⟨l, rfl⟩).trans (emb.injective.extend_apply e₂ 0 l)
  have hstar : (star (W₂ : Matrix β β ℂ)) *ᵥ (B₂ (emb l)).ofLp = Pi.single (emb l) 1 := by
    rw [← hcol B₂ (emb l), Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
  rw [← hl₁, ← hl₂, unitaryVecAct_def]
  apply WithLp.ofLp_injective 2
  change ((W₁ : Matrix β β ℂ) * star (W₂ : Matrix β β ℂ)) *ᵥ (B₂ (emb l)).ofLp = (B₁ (emb l)).ofLp
  rw [← Matrix.mulVec_mulVec, hstar, hcol B₁ (emb l)]

private theorem exists_perm_of_ofFn_multiset_eq {r₁ r₂ : ℕ} {f : Fin r₁ → ℝ} {g : Fin r₂ → ℝ}
    (h : (List.ofFn f : Multiset ℝ) = (List.ofFn g : Multiset ℝ)) :
    ∃ hr : r₁ = r₂, ∃ σ : Equiv.Perm (Fin r₁), ∀ l, f (σ l) = g (Fin.cast hr l) := by
  have hperm : List.Perm (List.ofFn f) (List.ofFn g) := Multiset.coe_eq_coe.mp h
  have hr : r₁ = r₂ := by simpa using hperm.length_eq
  subst hr
  refine ⟨rfl, Tuple.sort f * (Tuple.sort g)⁻¹, fun l ↦ ?_⟩
  have hp := ((Tuple.sort f).ofFn_comp_perm f).trans
    (hperm.trans ((Tuple.sort g).ofFn_comp_perm g).symm)
  have heq : f ∘ Tuple.sort f = g ∘ Tuple.sort g :=
    List.ofFn_injective <| hp.eq_of_pairwise'
      (Tuple.monotone_sort f).sortedLE_ofFn.pairwise (Tuple.monotone_sort g).sortedLE_ofFn.pairwise
  simpa [Equiv.Perm.mul_apply] using congrFun heq ((Tuple.sort g).symm l)

/-- Separable local unitary transforms preserve positive-coefficient Schmidt decompositions. -/
theorem IsSchmidtDecomposition.localUnitaryAct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {r : ℕ}
    {φ : EuclideanSpace ℂ (∀ i, α i)} {lam : Fin r → ℝ}
    {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)}
    (h : IsSchmidtDecomposition φ lam e) (U : ∀ i, Matrix.unitaryGroup (α i) ℂ) :
    IsSchmidtDecomposition (Papers.arxiv_2411_05703.localUnitaryAct U φ) lam
      (fun i l ↦ unitaryVecAct (U i) (e i l)) := by
  rw [isSchmidtDecomposition_iff] at h ⊢
  obtain ⟨hpos, horth, hsum⟩ := h
  refine ⟨hpos, fun i ↦ orthonormal_unitaryVecAct (U i) (horth i), ?_⟩
  rw [hsum, localUnitaryAct_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [localUnitaryAct_smul, localUnitaryAct_piKet]

private theorem localUnitaryAct_star_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ) (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    localUnitaryAct (fun i ↦ star (U i)) (localUnitaryAct U ψ) = ψ := by
  rw [← localUnitaryAct_mul, show (fun i ↦ star (U i) * U i) = fun _ ↦ 1 from
    funext fun i ↦ Unitary.star_mul_self (U i), localUnitaryAct_one]

/-- Separable local unitary transforms preserve Schmidt rank. -/
theorem hasSchmidtRank_localUnitaryAct_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ) (ψ : EuclideanSpace ℂ (∀ i, α i)) (r : ℕ) :
    HasSchmidtRank (localUnitaryAct U ψ) r ↔ HasSchmidtRank ψ r := by
  rw [hasSchmidtRank_iff, hasSchmidtRank_iff]
  constructor
  · rintro ⟨lam, e, h⟩
    have h' := h.localUnitaryAct (fun i ↦ star (U i))
    rw [localUnitaryAct_star_cancel] at h'
    exact ⟨lam, _, h'⟩
  · rintro ⟨lam, e, h⟩
    exact ⟨lam, _, h.localUnitaryAct U⟩

/-- Separable local unitary transforms preserve multipartite Schmidt decomposability. -/
theorem isSchmidtDecomposable_localUnitaryAct_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ) (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    IsSchmidtDecomposable (localUnitaryAct U ψ) ↔ IsSchmidtDecomposable ψ := by
  rw [isSchmidtDecomposable_iff, isSchmidtDecomposable_iff]
  exact exists_congr fun r ↦ hasSchmidtRank_localUnitaryAct_iff U ψ r

/-- Separable local unitary transforms preserve Schmidt coefficient multisets. -/
theorem hasSchmidtCoeffs_localUnitaryAct_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix.unitaryGroup (α i) ℂ) (ψ : EuclideanSpace ℂ (∀ i, α i)) (s : Multiset ℝ) :
    HasSchmidtCoeffs (localUnitaryAct U ψ) s ↔ HasSchmidtCoeffs ψ s := by
  rw [hasSchmidtCoeffs_iff, hasSchmidtCoeffs_iff]
  constructor
  · rintro ⟨r, lam, e, h, hs⟩
    have h' := h.localUnitaryAct (fun i ↦ star (U i))
    rw [localUnitaryAct_star_cancel] at h'
    exact ⟨r, lam, _, h', hs⟩
  · rintro ⟨r, lam, e, h, hs⟩
    exact ⟨r, lam, _, h.localUnitaryAct U, hs⟩

private theorem norm_sq_of_isSchmidtDecomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ}
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {lam : Fin r → ℝ}
    {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)} (h : IsSchmidtDecomposition ψ lam e) :
    ‖ψ‖ ^ 2 = ∑ l : Fin r, lam l ^ 2 := by
  obtain ⟨_, horth, rfl⟩ := isSchmidtDecomposition_iff.mp h
  have hb : Orthonormal ℂ (fun l : Fin r ↦ piKet (fun i ↦ e i l)) :=
    orthonormal_piKet_of_nonempty horth
  rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hb,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Complex.conj_ofReal, sq]
  push_cast; rfl

private def matLin {β : Type*} [Fintype β] (M : Matrix β β ℂ) :
    EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ β where
  toFun v := WithLp.toLp 2 (M *ᵥ v.ofLp)
  map_add' _ _ := by ext; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

private theorem reducedDensityMatrix_schmidt_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ}
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {lam : Fin r → ℝ}
    {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)}
    (h : IsSchmidtDecomposition ψ lam e) (S : Finset ι) (hSc : Sᶜ.Nonempty)
    (v : EuclideanSpace ℂ (∀ i : S, α i)) :
    matLin (reducedDensityMatrix S (pureDensityMatrix ψ)) v =
      ∑ l : Fin r,
        (((lam l ^ 2 : ℝ) : ℂ) * ⟪piKet (fun i : S ↦ e i.1 l), v⟫) •
          piKet (fun i : S ↦ e i.1 l) := by
  obtain ⟨_, horth, hsum⟩ := isSchmidtDecomposition_iff.mp h
  let u : Fin r → EuclideanSpace ℂ (∀ i : S, α i) := fun l ↦ piKet (fun i : S ↦ e i.1 l)
  let w : Fin r → EuclideanSpace ℂ (∀ j : ↥Sᶜ, α j) := fun l ↦ piKet (fun j : ↥Sᶜ ↦ e j.1 l)
  have : Nonempty ↥Sᶜ := hSc.to_subtype
  have hw : Orthonormal ℂ w := orthonormal_piKet_of_nonempty (fun j : ↥Sᶜ ↦ horth j.1)
  have hM : ∀ x y : ∀ i : S, α i,
      reducedDensityMatrix S (pureDensityMatrix ψ) x y =
        ∑ l : Fin r, ((lam l ^ 2 : ℝ) : ℂ) * u l x * star (u l y) := by
    intro x y
    have hval : ∀ x' z, ψ ((subsetSplit S α).symm (x', z)) =
        ∑ l : Fin r, (lam l : ℂ) * u l x' * w l z := fun x' z ↦ by
      rw [hsum, euclid_sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, piKet_apply, ← Finset.prod_compl_mul_prod S,
        ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sᶜ]
      have hpS : (∏ i : S, e i.1 l ((subsetSplit S α).symm (x', z) i.1)) = u l x' := by
        dsimp only [u]; rw [piKet_apply]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [subsetSplit_symm_apply_mem S (x', z) i.2]
      have hpSc : (∏ j : ↥Sᶜ, e j.1 l ((subsetSplit S α).symm (x', z) j.1)) = w l z := by
        dsimp only [w]; rw [piKet_apply]
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [subsetSplit_symm_apply_notMem S (x', z) (Finset.mem_compl.mp j.2)]
      rw [hpSc, hpS]; ring
    rw [reducedDensityMatrix_apply]
    simp_rw [pureDensityMatrix_apply, hval, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ m : Fin r,
        (∑ z, (lam l : ℂ) * u l x * w l z * star ((lam m : ℂ) * u m y * w m z)) =
          (lam l : ℂ) * star (lam m : ℂ) * u l x * star (u m y) * ⟪w m, w l⟫ := fun m ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner, orthonormal_iff_ite.mp hw]
    rw [Finset.sum_eq_single l (fun m _ hm ↦ by simp [hm]) (by simp)]
    simp only [↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  ext x
  change (∑ y, reducedDensityMatrix S (pureDensityMatrix ψ) x y * v y) = _
  rw [euclid_sum_apply]
  simp_rw [hM, Finset.sum_mul, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem count_ofFn_eq_finrank_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ}
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {lam : Fin r → ℝ}
    {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)}
    (h : IsSchmidtDecomposition ψ lam e) {S : Finset ι} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (t : ℝ) :
    Multiset.count t (List.ofFn lam : Multiset ℝ) =
      if 0 < t then
        Module.finrank ℂ
          (LinearMap.ker
            (matLin (reducedDensityMatrix S (pureDensityMatrix ψ)) -
              ((t ^ 2 : ℝ) : ℂ) • LinearMap.id))
      else 0 := by
  classical
  have hpos : ∀ l, 0 < lam l := (isSchmidtDecomposition_iff.mp h).1
  have horth : ∀ i, Orthonormal ℂ (e i) := (isSchmidtDecomposition_iff.mp h).2.1
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]
    let u : Fin r → EuclideanSpace ℂ (∀ i : S, α i) := fun l ↦ piKet (fun i : S ↦ e i.1 l)
    have : Nonempty S := hS.to_subtype
    have hu : Orthonormal ℂ u := orthonormal_piKet_of_nonempty (fun i : S ↦ horth i.1)
    let T := matLin (reducedDensityMatrix S (pureDensityMatrix ψ))
    let F := Finset.univ.filter fun l : Fin r ↦ lam l = t
    have hTv_u : ∀ v, T v = ∑ l : Fin r, (((lam l ^ 2 : ℝ) : ℂ) * ⟪u l, v⟫) • u l :=
      reducedDensityMatrix_schmidt_mulVec h S hSc
    have hker : LinearMap.ker (T - ((t ^ 2 : ℝ) : ℂ) • LinearMap.id) =
        Submodule.span ℂ (Set.range (u ∘ (Subtype.val : F → Fin r))) := by
      apply le_antisymm
      · intro v hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at hv
        have horth_zero : ∀ k : Fin r, lam k ≠ t → ⟪u k, v⟫ = 0 := fun k hk ↦ by
          have h1 : ⟪u k, T v⟫ = ((lam k ^ 2 : ℝ) : ℂ) * ⟪u k, v⟫ := by
            rw [hTv_u v, inner_sum, Finset.sum_eq_single k
              (fun l _ hl ↦ by rw [inner_smul_right, orthonormal_iff_ite.mp hu k l]; simp [hl.symm])
              (by simp)]
            rw [inner_smul_right, orthonormal_iff_ite.mp hu k k]; simp
          have h2 : ⟪u k, T v⟫ = ((t ^ 2 : ℝ) : ℂ) * ⟪u k, v⟫ := by rw [hv, inner_smul_right]
          have hsub : (((lam k ^ 2 : ℝ) : ℂ) - ((t ^ 2 : ℝ) : ℂ)) * ⟪u k, v⟫ = 0 := by
            rw [sub_mul, sub_eq_zero]
            exact h1.symm.trans h2
          refine (mul_eq_zero.mp hsub).resolve_left fun hsq ↦ hk ?_
          have hre : lam k ^ 2 = t ^ 2 := by exact_mod_cast sub_eq_zero.mp hsq
          exact (sq_eq_sq₀ (hpos k).le ht.le).mp hre
        have ht2_ne : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos ht 2).ne'
        have hv_eq : v = (((t ^ 2 : ℝ) : ℂ)⁻¹) • T v := by
          rw [hv, smul_smul, inv_mul_cancel₀ ht2_ne, one_smul]
        rw [hv_eq, hTv_u v, Finset.smul_sum]
        refine Submodule.sum_mem _ fun l _ ↦ ?_
        by_cases hlt : lam l = t
        · refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
          exact ⟨⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩⟩, rfl⟩
        · rw [horth_zero l hlt, mul_zero, zero_smul, smul_zero]
          exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨⟨l, hl⟩, rfl⟩
        have hlt : lam l = t := (Finset.mem_filter.mp hl).2
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero]
        dsimp only [Function.comp_apply]
        change T (u l) = _
        rw [hTv_u (u l), Finset.sum_eq_single l
          (fun k _ hk ↦ by rw [orthonormal_iff_ite.mp hu k l]; simp [hk]) (by simp)]
        simp [hu.1 l, hlt]
    rw [hker, finrank_span_eq_card (hu.linearIndependent.comp Subtype.val Subtype.val_injective),
      Fintype.card_coe, Multiset.coe_count, List.count_ofFn]
  · simp only [ht, ↓reduceIte, Multiset.count_eq_zero]
    intro hmem
    rw [Multiset.mem_coe, List.mem_ofFn] at hmem
    obtain ⟨l, rfl⟩ := hmem
    exact ht (hpos l)

/-- Intrinsic uniqueness of positive Schmidt coefficient multisets for composite systems
(`Nontrivial ι`). -/
theorem hasSchmidtCoeffs_unique {ι : Type*} [Fintype ι] [Nontrivial ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {s₁ s₂ : Multiset ℝ}
    (h₁ : HasSchmidtCoeffs ψ s₁) (h₂ : HasSchmidtCoeffs ψ s₂) : s₁ = s₂ := by
  classical
  obtain ⟨r₁, lam₁, e₁, hd₁, rfl⟩ := hasSchmidtCoeffs_iff.mp h₁
  obtain ⟨r₂, lam₂, e₂, hd₂, rfl⟩ := hasSchmidtCoeffs_iff.mp h₂
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀
  have hS : ({i₀} : Finset ι).Nonempty := Finset.singleton_nonempty i₀
  have hSc : ({i₀} : Finset ι)ᶜ.Nonempty :=
    ⟨i₁, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hi₁)⟩
  ext t
  rw [count_ofFn_eq_finrank_ker hd₁ hS hSc t, count_ofFn_eq_finrank_ker hd₂ hS hSc t]

/-- Intrinsic uniqueness of Schmidt rank for composite systems (`Nontrivial ι`). -/
theorem hasSchmidtRank_unique {ι : Type*} [Fintype ι] [Nontrivial ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {r₁ r₂ : ℕ}
    (h₁ : HasSchmidtRank ψ r₁) (h₂ : HasSchmidtRank ψ r₂) : r₁ = r₂ := by
  obtain ⟨lam₁, e₁, hd₁⟩ := hasSchmidtRank_iff.mp h₁
  obtain ⟨lam₂, e₂, hd₂⟩ := hasSchmidtRank_iff.mp h₂
  have hms := hasSchmidtCoeffs_unique
    (hasSchmidtCoeffs_iff.mpr ⟨r₁, lam₁, e₁, hd₁, rfl⟩)
    (hasSchmidtCoeffs_iff.mpr ⟨r₂, lam₂, e₂, hd₂, rfl⟩)
  simpa using congrArg Multiset.card hms

private theorem schmidtNumber_eq_of_rank {ι : Type*} [Fintype ι] [Nontrivial ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {r : ℕ} (hr : HasSchmidtRank ψ r) :
    schmidtNumber ψ = r :=
  hasSchmidtRank_unique (hasSchmidtRank_schmidtNumber (isSchmidtDecomposable_iff.mpr ⟨r, hr⟩)) hr

/-- Existential form of **Theorem 3** (`\label{thm:multiUnitary}`, `main.tex`, lines 244–268): two
Schmidt decomposable multipartite states are related by a separable local unitary transform if and
only if they share a multiset of Schmidt coefficients. -/
theorem exists_localUnitaryAct_eq_iff_exists_same_schmidtCoeffs
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {ψ φ : EuclideanSpace ℂ (∀ i, α i)} (hφ : IsSchmidtDecomposable φ) :
    (∃ U : ∀ i, Matrix.unitaryGroup (α i) ℂ, ψ = localUnitaryAct U φ) ↔
      (∃ s, HasSchmidtCoeffs ψ s ∧ HasSchmidtCoeffs φ s) := by
  constructor
  · rintro ⟨U, rfl⟩
    obtain ⟨r, hr⟩ := isSchmidtDecomposable_iff.mp hφ
    obtain ⟨lam, e, hd⟩ := hasSchmidtRank_iff.mp hr
    exact ⟨(List.ofFn lam : Multiset ℝ),
      hasSchmidtCoeffs_iff.mpr ⟨r, lam, _, hd.localUnitaryAct U, rfl⟩,
      hasSchmidtCoeffs_iff.mpr ⟨r, lam, e, hd, rfl⟩⟩
  · rintro ⟨s, hs₁, hs₂⟩
    obtain ⟨r₁, lam₁, e₁, hd₁, rfl⟩ := hasSchmidtCoeffs_iff.mp hs₁
    obtain ⟨r₂, lam₂, e₂, hd₂, heq⟩ := hasSchmidtCoeffs_iff.mp hs₂
    obtain ⟨hr, σ, hσ⟩ := exists_perm_of_ofFn_multiset_eq heq.symm
    subst hr
    obtain ⟨_, horth₁, hsum₁⟩ := isSchmidtDecomposition_iff.mp hd₁
    obtain ⟨_, horth₂, hsum₂⟩ := isSchmidtDecomposition_iff.mp hd₂
    choose U hU using fun i ↦
      exists_unitary_extending_orthonormal ((horth₁ i).comp σ σ.injective) (horth₂ i)
    refine ⟨U, ?_⟩
    rw [hsum₁, hsum₂, localUnitaryAct_sum,
      ← Equiv.sum_comp σ fun l ↦ (lam₁ l : ℂ) • piKet (fun i ↦ e₁ i l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [localUnitaryAct_smul, localUnitaryAct_piKet, hσ l]
    congr 1; ext x; simp [hU]

/-- **Theorem 3** (`\label{thm:multiUnitary}`, `main.tex`, lines 244–268): For Schmidt decomposable
multipartite states $\lvert\psi\rangle$ and $\lvert\phi\rangle$ on the same composite Hilbert space,
$\lvert\psi\rangle = (U_1 \otimes \cdots \otimes U_n)\lvert\phi\rangle$ for local unitaries $U_i$
if and only if $\lvert\psi\rangle$ and $\lvert\phi\rangle$ have the same Schmidt coefficients. -/
theorem exists_localUnitaryAct_eq_iff_same_schmidtCoeffs
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {ψ φ : EuclideanSpace ℂ (∀ i, α i)}
    (hψ : IsSchmidtDecomposable ψ) (hφ : IsSchmidtDecomposable φ) :
    (∃ U : ∀ i, Matrix.unitaryGroup (α i) ℂ, ψ = localUnitaryAct U φ) ↔
      (∀ s, HasSchmidtCoeffs ψ s ↔ HasSchmidtCoeffs φ s) := by
  rw [exists_localUnitaryAct_eq_iff_exists_same_schmidtCoeffs hφ]
  constructor
  · rintro ⟨s₀, hsψ, hsφ⟩ s
    exact ⟨fun hs ↦ hasSchmidtCoeffs_unique hs hsψ ▸ hsφ,
      fun hs ↦ hasSchmidtCoeffs_unique hs hsφ ▸ hsψ⟩
  · intro hall
    obtain ⟨r, hr⟩ := isSchmidtDecomposable_iff.mp hψ
    obtain ⟨lam, e, hd⟩ := hasSchmidtRank_iff.mp hr
    have hsψ := hasSchmidtCoeffs_iff.mpr ⟨r, lam, e, hd, rfl⟩
    exact ⟨(List.ofFn lam : Multiset ℝ), hsψ, (hall _).mp hsψ⟩

end LocalUnitary

/-! ### 2. Schmidt Basis Equivalence and Observation 1 (`main.tex`, lines 277–280) -/

section QubitBases

/-- Local unitary equivalence of Schmidt bases is symmetric. -/
theorem SchmidtBasisEquiv.symm {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {r : ℕ}
    {b₁ b₂ : Fin r → EuclideanSpace ℂ (∀ i, α i)} (h : SchmidtBasisEquiv b₁ b₂) :
    SchmidtBasisEquiv b₂ b₁ := by
  rw [schmidtBasisEquiv_def] at h ⊢
  obtain ⟨U, hU⟩ := h
  exact ⟨fun i ↦ star (U i), fun l ↦ by rw [← hU l, localUnitaryAct_star_cancel]⟩

/-- Any two $r$-element Schmidt bases on the same multipartite system are locally unitarily
equivalent. -/
theorem schmidtBasisEquiv_of_isSchmidtBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {r : ℕ}
    {b₁ b₂ : Fin r → EuclideanSpace ℂ (∀ i, α i)}
    (hb₁ : IsSchmidtBasis b₁) (hb₂ : IsSchmidtBasis b₂) :
    SchmidtBasisEquiv b₁ b₂ := by
  rw [isSchmidtBasis_def] at hb₁ hb₂
  obtain ⟨e₁, horth₁, heq₁⟩ := hb₁
  obtain ⟨e₂, horth₂, heq₂⟩ := hb₂
  choose U hU using fun i ↦ exists_unitary_extending_orthonormal (horth₂ i) (horth₁ i)
  rw [schmidtBasisEquiv_def]
  refine ⟨U, fun l ↦ ?_⟩
  rw [heq₁ l, heq₂ l, localUnitaryAct_piKet]
  ext x; simp [hU]

/-- The size of any Schmidt basis is bounded by every local subsystem Hilbert dimension. -/
theorem card_le_of_isSchmidtBasis {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ}
    {b : Fin r → EuclideanSpace ℂ (∀ i, α i)} (hb : IsSchmidtBasis b) (i : ι) :
    r ≤ Fintype.card (α i) := by
  rw [isSchmidtBasis_def] at hb
  obtain ⟨e, horth, _⟩ := hb
  simpa [finrank_euclideanSpace] using (horth i).linearIndependent.fintype_card_le_finrank

/-- Canonical rank-$1$ two-qubit Schmidt basis $\{\lvert 00\rangle\}$. -/
def twoQubitStdBasis1 : Fin 1 → EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  fun _ ↦ piKet (fun _ ↦ stdKet 0)

theorem twoQubitStdBasis1_def :
    twoQubitStdBasis1 = fun _ ↦ piKet (fun _ ↦ stdKet 0) := by rfl

/-- Canonical rank-$2$ two-qubit Schmidt basis $\{\lvert 00\rangle, \lvert 11\rangle\}$. -/
def twoQubitStdBasis2 : Fin 2 → EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  fun l ↦ piKet (fun _ ↦ stdKet l)

theorem twoQubitStdBasis2_def :
    twoQubitStdBasis2 = fun l ↦ piKet (fun _ ↦ stdKet l) := by rfl

theorem isSchmidtBasis_twoQubitStdBasis1 : IsSchmidtBasis twoQubitStdBasis1 := by
  rw [isSchmidtBasis_def]
  exact ⟨fun _ _ ↦ stdKet 0, fun _ ↦ orthonormal_stdKet.comp (fun _ : Fin 1 ↦ (0 : Fin 2))
    (Function.injective_of_subsingleton _), fun _ ↦ rfl⟩

theorem isSchmidtBasis_twoQubitStdBasis2 : IsSchmidtBasis twoQubitStdBasis2 := by
  rw [isSchmidtBasis_def]
  exact ⟨fun _ l ↦ stdKet l, fun _ ↦ orthonormal_stdKet, fun _ ↦ rfl⟩

/-- **Observation 1, rank 1** (`main.tex`, lines 277–279): Every two-qubit Schmidt basis of size
$1$ is locally unitarily equivalent to $\{\lvert 00\rangle\}$. -/
theorem two_qubit_schmidtBasis_rank_one {b : Fin 1 → EuclideanSpace ℂ (Fin 2 → Fin 2)}
    (hb : IsSchmidtBasis b) :
    SchmidtBasisEquiv twoQubitStdBasis1 b ∧ SchmidtBasisEquiv b twoQubitStdBasis1 :=
  ⟨schmidtBasisEquiv_of_isSchmidtBasis isSchmidtBasis_twoQubitStdBasis1 hb,
    schmidtBasisEquiv_of_isSchmidtBasis hb isSchmidtBasis_twoQubitStdBasis1⟩

/-- **Observation 1, rank 2** (`main.tex`, lines 277–279): Every two-qubit Schmidt basis of size
$2$ is locally unitarily equivalent to $\{\lvert 00\rangle, \lvert 11\rangle\}$. -/
theorem two_qubit_schmidtBasis_rank_two {b : Fin 2 → EuclideanSpace ℂ (Fin 2 → Fin 2)}
    (hb : IsSchmidtBasis b) :
    SchmidtBasisEquiv twoQubitStdBasis2 b ∧ SchmidtBasisEquiv b twoQubitStdBasis2 :=
  ⟨schmidtBasisEquiv_of_isSchmidtBasis isSchmidtBasis_twoQubitStdBasis2 hb,
    schmidtBasisEquiv_of_isSchmidtBasis hb isSchmidtBasis_twoQubitStdBasis2⟩

/-- No two-qubit Schmidt basis can have more than $2$ elements. -/
theorem not_two_qubit_schmidtBasis_of_gt_two {r : ℕ} (hr : 2 < r) :
    ¬ ∃ b : Fin r → EuclideanSpace ℂ (Fin 2 → Fin 2), IsSchmidtBasis b := by
  rintro ⟨b, hb⟩
  have hle : r ≤ 2 := by simpa using card_le_of_isSchmidtBasis hb 0
  omega

/-- Canonical rank-$1$ three-qubit tripartite Schmidt basis $\{\lvert 000\rangle\}$. -/
def threeQubitTriBasis1 : Fin 1 → EuclideanSpace ℂ (Fin 3 → Fin 2) :=
  fun _ ↦ piKet (fun _ ↦ stdKet 0)

/-- Canonical rank-$2$ three-qubit tripartite Schmidt basis
$\{\lvert 000\rangle, \lvert 111\rangle\}$. -/
def threeQubitTriBasis2 : Fin 2 → EuclideanSpace ℂ (Fin 3 → Fin 2) :=
  fun l ↦ piKet (fun _ ↦ stdKet l)

/-- Three-qubit remark (`main.tex`, line 280), tripartition $(1,1,1)$: rank-$1$ and rank-$2$
Schmidt bases are locally unitarily equivalent to $\{\lvert 000\rangle\}$ and
$\{\lvert 000\rangle, \lvert 111\rangle\}$. -/
theorem three_qubit_tri_schmidtBasis_equiv :
    (∀ b : Fin 1 → EuclideanSpace ℂ (Fin 3 → Fin 2),
      IsSchmidtBasis b → SchmidtBasisEquiv threeQubitTriBasis1 b) ∧
    (∀ b : Fin 2 → EuclideanSpace ℂ (Fin 3 → Fin 2),
      IsSchmidtBasis b → SchmidtBasisEquiv threeQubitTriBasis2 b) := by
  have hb₁ : IsSchmidtBasis threeQubitTriBasis1 := by
    rw [isSchmidtBasis_def]
    exact ⟨fun _ _ ↦ stdKet 0, fun _ ↦ orthonormal_stdKet.comp
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (Function.injective_of_subsingleton _), fun _ ↦ rfl⟩
  have hb₂ : IsSchmidtBasis threeQubitTriBasis2 := by
    rw [isSchmidtBasis_def]
    exact ⟨fun _ l ↦ stdKet l, fun _ ↦ orthonormal_stdKet, fun _ ↦ rfl⟩
  exact ⟨fun _ hb ↦ schmidtBasisEquiv_of_isSchmidtBasis hb₁ hb,
    fun _ hb ↦ schmidtBasisEquiv_of_isSchmidtBasis hb₂ hb⟩

private def biLocalKet (l : Fin 2) : ∀ i, EuclideanSpace ℂ (TwoPart (Fin 2) (Fin 2 × Fin 2) i)
  | 0 => stdKet (α := Fin 2) l
  | 1 => stdKet (α := Fin 2 × Fin 2) (l, l)

/-- Canonical rank-$1$ three-qubit $(1,2)$-bipartite Schmidt basis
$\{\lvert 0\rangle\lvert 00\rangle\}$. -/
def threeQubitBiBasis1 : Fin 1 → EuclideanSpace ℂ (∀ i, TwoPart (Fin 2) (Fin 2 × Fin 2) i) :=
  fun _ ↦ piKet (biLocalKet 0)

/-- Canonical rank-$2$ three-qubit $(1,2)$-bipartite Schmidt basis
$\{\lvert 0\rangle\lvert 00\rangle, \lvert 1\rangle\lvert 11\rangle\}$. -/
def threeQubitBiBasis2 : Fin 2 → EuclideanSpace ℂ (∀ i, TwoPart (Fin 2) (Fin 2 × Fin 2) i) :=
  fun l ↦ piKet (biLocalKet l)

private theorem orthonormal_biLocalKet :
    ∀ i, Orthonormal ℂ (fun l : Fin 2 ↦ biLocalKet l i) := by
  intro i
  fin_cases i
  · exact orthonormal_stdKet (α := Fin 2)
  · exact (orthonormal_stdKet (α := Fin 2 × Fin 2)).comp (fun l : Fin 2 ↦ (l, l))
      fun _ _ h ↦ (Prod.mk.inj h).1

/-- Three-qubit remark (`main.tex`, line 280), bipartition $(1,2)$: rank-$1$ and rank-$2$ Schmidt
bases are locally unitarily equivalent to $\{\lvert 0\rangle\lvert 00\rangle\}$ and
$\{\lvert 0\rangle\lvert 00\rangle, \lvert 1\rangle\lvert 11\rangle\}$. -/
theorem three_qubit_bi_schmidtBasis_equiv :
    (∀ b : Fin 1 → EuclideanSpace ℂ (∀ i, TwoPart (Fin 2) (Fin 2 × Fin 2) i),
      IsSchmidtBasis b → SchmidtBasisEquiv threeQubitBiBasis1 b) ∧
    (∀ b : Fin 2 → EuclideanSpace ℂ (∀ i, TwoPart (Fin 2) (Fin 2 × Fin 2) i),
      IsSchmidtBasis b → SchmidtBasisEquiv threeQubitBiBasis2 b) := by
  have hb₁ : IsSchmidtBasis threeQubitBiBasis1 := by
    rw [isSchmidtBasis_def]
    exact ⟨fun i _ ↦ biLocalKet 0 i, fun i ↦ (orthonormal_biLocalKet i).comp
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (Function.injective_of_subsingleton _), fun _ ↦ rfl⟩
  have hb₂ : IsSchmidtBasis threeQubitBiBasis2 := by
    rw [isSchmidtBasis_def]
    exact ⟨fun i l ↦ biLocalKet l i, orthonormal_biLocalKet, fun _ ↦ rfl⟩
  exact ⟨fun _ hb ↦ schmidtBasisEquiv_of_isSchmidtBasis hb₁ hb,
    fun _ hb ↦ schmidtBasisEquiv_of_isSchmidtBasis hb₂ hb⟩

end QubitBases

/-! ### 3. System Partitions and Observations 2 and 3 (`main.tex`, lines 281–286) -/

section Partitions

/-- Subsystem configuration type of part `j : Fin m` under a partition map `p : Fin n → Fin m`. -/
@[expose]
def PartFiber {n m : ℕ} (p : Fin n → Fin m) (α : Fin n → Type u) (j : Fin m) : Type u :=
  ∀ i : {i : Fin n // p i = j}, α i.1

instance instFintypePartFiber {n m : ℕ} (p : Fin n → Fin m) (α : Fin n → Type u)
    [∀ i, Fintype (α i)] (j : Fin m) : Fintype (PartFiber p α j) :=
  Pi.instFintype

instance instDecidableEqPartFiber {n m : ℕ} (p : Fin n → Fin m) (α : Fin n → Type u)
    [∀ i, DecidableEq (α i)] (j : Fin m) : DecidableEq (PartFiber p α j) :=
  inferInstanceAs (DecidableEq (∀ i : {i : Fin n // p i = j}, α i.1))

/-- Coordinate equivalence between an $m$-part grouped configuration and the underlying $n$-site
configuration. -/
def partFiberEquiv {n m : ℕ} (p : Fin n → Fin m) (α : Fin n → Type u) :
    (∀ j : Fin m, PartFiber p α j) ≃ (∀ i : Fin n, α i) where
  toFun g i := g (p i) ⟨i, rfl⟩
  invFun f j i := f i.1
  left_inv g := by funext j ⟨i, hi⟩; subst hi; rfl
  right_inv _ := rfl

/-- Isometric equivalence between states on an $n$-site system and states on its $m$-part
partition `PartFiber p α`. -/
def partFiberStateEquiv {n m : ℕ} (p : Fin n → Fin m) (α : Fin n → Type u)
    [∀ i, Fintype (α i)] :
    EuclideanSpace ℂ (∀ i : Fin n, α i) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (∀ j : Fin m, PartFiber p α j) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (partFiberEquiv p α)).symm

private theorem exists_part_card_le_div_two {n m : ℕ} (hm : 2 ≤ m) (p : Fin n → Fin m) :
    ∃ j : Fin m, Fintype.card {i : Fin n // p i = j} ≤ n / 2 := by
  by_contra! hgt
  have hsum : ∑ _ : Fin m, (n / 2 + 1) ≤ ∑ j : Fin m, Fintype.card {i : Fin n // p i = j} :=
    Finset.sum_le_sum fun j _ ↦ hgt j
  have htot : (∑ j : Fin m, Fintype.card {i : Fin n // p i = j}) = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_fin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, htot] at hsum
  have h2 : 2 * (n / 2 + 1) ≤ m * (n / 2 + 1) := Nat.mul_le_mul_right _ hm
  omega

/-- Every surjective partition of $3$ sites into $m \ge 2$ nonempty parts has at least one part of
size exactly $1$. -/
theorem exists_part_card_eq_one_of_surjective_three {m : ℕ} (hm : 2 ≤ m)
    {p : Fin 3 → Fin m} (hp : Function.Surjective p) :
    ∃ j : Fin m, Fintype.card {i : Fin 3 // p i = j} = 1 := by
  obtain ⟨j, hj⟩ := exists_part_card_le_div_two hm p
  obtain ⟨i, hi⟩ := hp j
  have hpos : 1 ≤ Fintype.card {x : Fin 3 // p x = j} := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  exact ⟨j, by omega⟩

/-- **Observation 2** (`main.tex`, lines 281–283): For any surjective partition of a three-qubit
system into $m \ge 2$ parts, no state has Schmidt rank $3$. -/
theorem no_schmidtRank_three_three_qubits {m : ℕ} (hm : 2 ≤ m)
    {p : Fin 3 → Fin m} (hp : Function.Surjective p)
    (ψ : EuclideanSpace ℂ (∀ j : Fin m, PartFiber p (fun _ ↦ Fin 2) j)) :
    ¬ HasSchmidtRank ψ 3 := by
  obtain ⟨j, hj⟩ := exists_part_card_eq_one_of_surjective_three hm hp
  intro hr
  obtain ⟨lam, e, hd⟩ := hasSchmidtRank_iff.mp hr
  have horth : Orthonormal ℂ (e j) := (isSchmidtDecomposition_iff.mp hd).2.1 j
  have hle : 3 ≤ Fintype.card (PartFiber p (fun _ ↦ Fin 2) j) := by
    simpa [finrank_euclideanSpace] using horth.linearIndependent.fintype_card_le_finrank
  have hcard : Fintype.card (PartFiber p (fun _ ↦ Fin 2) j) = 2 := by simp [PartFiber, hj]
  omega

/-- **Observation 3, upper bound** (`main.tex`, lines 284–285): Under any partition of $n$ qubits
into $m \ge 2$ parts, every Schmidt rank of a state is at most $2^{\lfloor n / 2 \rfloor}$. -/
theorem schmidtRank_le_two_pow_div_two_qubits {n m r : ℕ} (hm : 2 ≤ m) (p : Fin n → Fin m)
    {ψ : EuclideanSpace ℂ (∀ j : Fin m, PartFiber p (fun _ ↦ Fin 2) j)}
    (hψ : HasSchmidtRank ψ r) : r ≤ 2 ^ (n / 2) := by
  obtain ⟨j, hj⟩ := exists_part_card_le_div_two hm p
  obtain ⟨lam, e, hd⟩ := hasSchmidtRank_iff.mp hψ
  have horth : Orthonormal ℂ (e j) := (isSchmidtDecomposition_iff.mp hd).2.1 j
  have hle : r ≤ Fintype.card (PartFiber p (fun _ ↦ Fin 2) j) := by
    simpa [finrank_euclideanSpace] using horth.linearIndependent.fintype_card_le_finrank
  have hcard : Fintype.card (PartFiber p (fun _ ↦ Fin 2) j) =
      2 ^ Fintype.card {i : Fin n // p i = j} := by simp [PartFiber]
  exact hle.trans (hcard ▸ Nat.pow_le_pow_right (by omega) hj)

/-- Schmidt-number form of **Observation 3** (`main.tex`, line 285). -/
theorem schmidtNumber_le_two_pow_div_two_qubits {n m : ℕ} (hm : 2 ≤ m) (p : Fin n → Fin m)
    (ψ : EuclideanSpace ℂ (∀ j : Fin m, PartFiber p (fun _ ↦ Fin 2) j)) :
    schmidtNumber ψ ≤ 2 ^ (n / 2) := by
  by_cases h : IsSchmidtDecomposable ψ
  · exact schmidtRank_le_two_pow_div_two_qubits hm p (hasSchmidtRank_schmidtNumber h)
  · classical
    have hnot : ¬ ∃ r, HasSchmidtRank ψ r := mt isSchmidtDecomposable_iff.mpr h
    simp only [schmidtNumber_def, hnot, ↓reduceDIte, zero_le]

/-- Balanced ("equal") bipartition of $n$ qubits placing the first $\lfloor n / 2 \rfloor$ qubits
in part `0` and the remaining $n - \lfloor n / 2 \rfloor$ qubits in part `1`. -/
def balancedBipartition (n : ℕ) (i : Fin n) : Fin 2 :=
  if (i : ℕ) < n / 2 then 0 else 1

theorem balancedBipartition_def (n : ℕ) (i : Fin n) :
    balancedBipartition n i = if (i : ℕ) < n / 2 then 0 else 1 := by rfl

@[simp]
theorem balancedBipartition_apply (n : ℕ) (i : Fin n) :
    balancedBipartition n i = if (i : ℕ) < n / 2 then 0 else 1 := by rfl

/-- **Observation 3, tightness** (`main.tex`, lines 285–286): For every $n \ge 2$, the balanced
bipartition of $n$ qubits is surjective and admits a normalized state achieving the maximum Schmidt
number $2^{\lfloor n / 2 \rfloor}$. -/
theorem exists_balanced_bipartition_state_achieving_two_pow_div_two {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (balancedBipartition n) ∧
      ∃ ψ : EuclideanSpace ℂ
          (∀ j : Fin 2, PartFiber (balancedBipartition n) (fun _ ↦ Fin 2) j),
        IsNormalizedState ψ ∧ HasSchmidtRank ψ (2 ^ (n / 2)) ∧
          schmidtNumber ψ = 2 ^ (n / 2) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j
    · exact ⟨⟨0, by omega⟩, by simp [balancedBipartition_apply, show 0 < n / 2 by omega]⟩
    · exact ⟨⟨n - 1, by omega⟩,
        by simp [balancedBipartition_apply, show ¬ (n - 1 < n / 2) by omega]⟩
  · let p := balancedBipartition n
    let r := 2 ^ (n / 2)
    have eqv0 : {i : Fin n // p i = 0} ≃ Fin (n / 2) :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1, by
          by_contra hge; simp [p, balancedBipartition_apply, hge] at hi⟩
        invFun := fun k ↦ ⟨⟨k.1, by omega⟩, by simp [p, balancedBipartition_apply, k.2]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have eqv1 : {i : Fin n // p i = 1} ≃ Fin (n - n / 2) :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1 - n / 2, by
          have hge : ¬ ((i : ℕ) < n / 2) := fun hlt ↦ by
            simp [p, balancedBipartition_apply, hlt] at hi
          omega⟩
        invFun := fun k ↦ ⟨⟨n / 2 + k.1, by omega⟩, by
          simp [p, balancedBipartition_apply, show ¬ (n / 2 + k.1 < n / 2) by omega]⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          apply Subtype.ext; apply Fin.ext
          have hge : ¬ ((i : ℕ) < n / 2) := fun hlt ↦ by
            simp [p, balancedBipartition_apply, hlt] at hi
          dsimp; omega
        right_inv := fun _ ↦ by apply Fin.ext; dsimp; omega }
    have hcard : ∀ j : Fin 2, r ≤ Fintype.card (PartFiber p (fun _ ↦ Fin 2) j) := fun j ↦ by
      fin_cases j
      · change r ≤ Fintype.card (PartFiber p (fun _ ↦ Fin 2) 0)
        have hc := (Fintype.card_congr eqv0).trans (Fintype.card_fin _)
        simp [PartFiber, r, hc]
      · change r ≤ Fintype.card (PartFiber p (fun _ ↦ Fin 2) 1)
        have hc := (Fintype.card_congr eqv1).trans (Fintype.card_fin _)
        simp only [PartFiber, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
          Finset.card_univ, hc, r]
        exact Nat.pow_le_pow_right (by omega) (by omega)
    let emb : ∀ j : Fin 2, Fin r ↪ PartFiber p (fun _ ↦ Fin 2) j := fun j ↦ finCardEmb (hcard j)
    let e : ∀ j : Fin 2, Fin r → EuclideanSpace ℂ (PartFiber p (fun _ ↦ Fin 2) j) :=
      fun j l ↦ stdKet (emb j l)
    have hr_pos : 0 < (r : ℝ) := by exact_mod_cast Nat.two_pow_pos (n / 2)
    let c : ℝ := 1 / Real.sqrt (r : ℝ)
    have hc_pos : 0 < c := div_pos one_pos (Real.sqrt_pos.mpr hr_pos)
    let lam : Fin r → ℝ := fun _ ↦ c
    let ψ := ∑ l : Fin r, (lam l : ℂ) • piKet (fun j ↦ e j l)
    have horth : ∀ j : Fin 2, Orthonormal ℂ (e j) := fun j ↦
      orthonormal_stdKet.comp (emb j) (emb j).injective
    have hd : IsSchmidtDecomposition ψ lam e :=
      isSchmidtDecomposition_iff.mpr ⟨fun _ ↦ hc_pos, horth, rfl⟩
    have hrank : HasSchmidtRank ψ r := hasSchmidtRank_iff.mpr ⟨lam, e, hd⟩
    refine ⟨ψ, (isNormalizedState_iff ψ).mpr ?_, hrank, schmidtNumber_eq_of_rank hrank⟩
    have hsq := norm_sq_of_isSchmidtDecomposition hd
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, lam, c,
      div_pow, one_pow, Real.sq_sqrt hr_pos.le, mul_one_div_cancel hr_pos.ne'] at hsq
    nlinarith [norm_nonneg ψ]

end Partitions

/-! ### 4. Purifications, Lemma 1 (`\label{thm:twopure}`), and Theorem 10 (`main.tex`, 444–479) -/

section Purification

private theorem partialTraceRight_pure_eq_coeffMatrix_mul_conjTranspose {α R : Type*} [Fintype R]
    (ψ : EuclideanSpace ℂ (α × R)) :
    Matrix.partialTraceRight (pureDensityMatrix ψ) = coeffMatrix ψ * (coeffMatrix ψ)ᴴ := by
  ext x y; simp [Matrix.partialTraceRight_apply, pureDensityMatrix_apply, Matrix.mul_apply]

/-- Canonical spectral purification (`main.tex`, lines 447–450): every density matrix $\rho$ on
$\alpha$ admits a normalized purification
$\lvert AR\rangle \in \mathbb{C}^{\alpha \times \alpha}$. -/
theorem exists_isPurification {α : Type*} [Fintype α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ ψ : EuclideanSpace ℂ (α × α), IsPurification ρ ψ ∧ IsNormalizedState ψ := by
  classical
  let hH := hρ.isHermitian; let b := hH.eigenvectorBasis; let μ := hH.eigenvalues
  let ψ : EuclideanSpace ℂ (α × α) := ∑ k : α, (Real.sqrt (μ k) : ℂ) • ketProd (b k) (b k)
  have hpur : IsPurification ρ ψ := by
    rw [isPurification_iff]
    have hN : Matrix.partialTraceRight (pureDensityMatrix ψ) =
        Matrix.of fun x y ↦ ∑ k : α, (μ k : ℂ) * b k x * star (b k y) := by
      ext x y
      have hψ : ∀ z r, ψ (z, r) = ∑ k : α, (Real.sqrt (μ k) : ℂ) * b k z * b k r := fun z r ↦ by
        rw [euclid_sum_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [PiLp.smul_apply, ketProd_apply, smul_eq_mul]; ring
      rw [Matrix.partialTraceRight_apply]
      simp_rw [pureDensityMatrix_apply, hψ, star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner : ∀ l : α,
          (∑ r : α, (Real.sqrt (μ k) : ℂ) * b k x * b k r *
            star ((Real.sqrt (μ l) : ℂ) * b l y * b l r)) =
            (Real.sqrt (μ k) : ℂ) * star (Real.sqrt (μ l) : ℂ) * b k x * star (b l y) *
              ⟪b l, b k⟫ := fun l ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
      rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl]) (by simp)]
      have hnn : 0 ≤ μ k := hρ.posSemidef.eigenvalues_nonneg k
      have hsq : (Real.sqrt (μ k) : ℂ) * star (Real.sqrt (μ k) : ℂ) = (μ k : ℂ) := by
        simp [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
      simp only [↓reduceIte, mul_one]
      linear_combination b k x * star (b k y) * hsq
    rw [hN]
    apply Matrix.toEuclideanLin.injective
    refine b.toBasis.ext fun j ↦ ?_
    ext x
    rw [OrthonormalBasis.coe_toBasis]
    have hrhs := congrFun (hH.mulVec_eigenvectorBasis j) x
    change ((Matrix.of fun x y ↦ ∑ k : α, (μ k : ℂ) * b k x * star (b k y)) *ᵥ (b j).ofLp) x =
      (ρ *ᵥ (b j).ofLp) x
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ k : α,
        (∑ y : α, (μ k : ℂ) * b k x * star (b k y) * b j y) =
          (μ k : ℂ) * b k x * ⟪b k, b j⟫ := fun k ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hterm, orthonormal_iff_ite.mp b.orthonormal]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp only [↓reduceIte, mul_one]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hrhs.symm
  exact ⟨ψ, hpur, hpur.isNormalizedState_of_isDensityMatrix hρ⟩

private theorem purification_spectral_expansion {α R : Type*} [Fintype α] [DecidableEq α]
    [Fintype R] {H : Matrix α α ℂ} (hPSD : H.PosSemidef)
    {ψ : EuclideanSpace ℂ (α × R)} (hM : coeffMatrix ψ * (coeffMatrix ψ)ᴴ = H)
    {P : Finset α} (hP : ∀ k, k ∈ P ↔ 0 < hPSD.isHermitian.eigenvalues k) :
    ∃ v : P → EuclideanSpace ℂ R, Orthonormal ℂ v ∧
      ψ = ∑ k : P, (Real.sqrt (hPSD.isHermitian.eigenvalues k.1) : ℂ) •
        ketProd (hPSD.isHermitian.eigenvectorBasis k.1) (v k) := by
  let b := hPSD.isHermitian.eigenvectorBasis; let μ := hPSD.isHermitian.eigenvalues
  let M := coeffMatrix ψ
  let w : α → EuclideanSpace ℂ R := fun k ↦ WithLp.toLp 2 (star (Mᴴ *ᵥ (b k).ofLp))
  have hw_inner : ∀ k l : α, ⟪w l, w k⟫ = if l = k then (μ k : ℂ) else 0 := fun k l ↦ by
    have hdot : ⟪w l, w k⟫ = star (Mᴴ *ᵥ (b k).ofLp) ⬝ᵥ (Mᴴ *ᵥ (b l).ofLp) := by
      simp [w, PiLp.inner_apply, RCLike.inner_apply, dotProduct]
    rw [hdot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, hM,
      hPSD.isHermitian.mulVec_eigenvectorBasis l]
    have hbkl : star (b k).ofLp ⬝ᵥ ((μ l : ℝ) • (b l).ofLp) = (μ l : ℂ) * ⟪b k, b l⟫ := by
      simp [Complex.real_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hbkl, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk, Ne.symm hlk]
  have hsum_all : ψ = ∑ k : α, ketProd (b k) (w k) := by
    ext ⟨x, r⟩
    let col_r : EuclideanSpace ℂ α := WithLp.toLp 2 (fun y ↦ M y r)
    have hrepr := congrArg (fun u : EuclideanSpace ℂ α ↦ u x) (b.sum_repr' col_r)
    rw [euclid_sum_apply] at hrepr ⊢
    rw [← coeffMatrix_apply ψ x r, show coeffMatrix ψ x r = col_r x from rfl, ← hrepr]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hwk : w k r = ⟪b k, col_r⟫ := by
      simp [w, col_r, PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [PiLp.smul_apply, smul_eq_mul, ketProd_apply, hwk, mul_comm]
  let v : P → EuclideanSpace ℂ R := fun k ↦ ((1 / Real.sqrt (μ k.1) : ℝ) : ℂ) • w k.1
  refine ⟨v, orthonormal_iff_ite.mpr fun k₁ k₂ ↦ ?_, ?_⟩
  · simp only [v, inner_smul_left, inner_smul_right, hw_inner, Subtype.ext_iff]
    by_cases hk : k₁.1 = k₂.1
    · simp only [hk, ↓reduceIte, Complex.conj_ofReal]
      have hpos : 0 < μ k₂.1 := (hP k₂.1).mp k₂.2
      have hne : (Real.sqrt (μ k₂.1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      push_cast; field_simp [hne]; exact_mod_cast (Real.sq_sqrt hpos.le).symm
    · simp [hk]
  · rw [hsum_all]
    let emb : P ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
    rw [sum_extend_zero emb (fun k ↦ ketProd (b k) (w k))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpos : 0 < μ k.1 := (hP k.1).mp k.2
      have hne : (Real.sqrt (μ k.1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      have hvk : (Real.sqrt (μ k.1) : ℂ) • v k = w k.1 := by
        simp only [v, smul_smul]
        have h1 : (Real.sqrt (μ k.1) : ℂ) * ((1 / Real.sqrt (μ k.1) : ℝ) : ℂ) = 1 := by
          push_cast; exact mul_one_div_cancel hne
        rw [h1, one_smul]
      ext ⟨x, r⟩
      simp only [emb, Function.Embedding.coeFn_mk, PiLp.smul_apply, ketProd_apply, smul_eq_mul,
        ← hvk]
      ring
    · intro k hk
      have hle : μ k ≤ 0 := not_lt.mp fun hgt ↦ hk ⟨⟨k, (hP k).mpr hgt⟩, rfl⟩
      have hz : μ k = 0 := le_antisymm hle (hPSD.eigenvalues_nonneg k)
      have hw0 : w k = 0 := inner_self_eq_zero.mp (by rw [hw_inner k k]; simp [hz])
      ext ⟨x, r⟩; simp [hw0]

private theorem bipartiteUnitaryAct_sum {α β κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : Matrix.unitaryGroup α ℂ) (V : Matrix.unitaryGroup β ℂ)
    (s : Finset κ) (f : κ → EuclideanSpace ℂ (α × β)) :
    bipartiteUnitaryAct U V (∑ k ∈ s, f k) = ∑ k ∈ s, bipartiteUnitaryAct U V (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p; simp [bipartiteUnitaryAct_apply]
  | insert a s ha ih =>
    have hadd : ∀ x y, bipartiteUnitaryAct U V (x + y) =
        bipartiteUnitaryAct U V x + bipartiteUnitaryAct U V y := fun x y ↦ by
      ext p; simp [bipartiteUnitaryAct_apply, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]

/-- **Lemma 1** (`\label{thm:twopure}`, `main.tex`, lines 455–473): Any two purifications
$\lvert AR_1\rangle, \lvert AR_2\rangle \in \mathbb{C}^{\alpha \times R}$ of the same matrix
$\rho$ are related by a local unitary $U_R \in U(R)$ on the purifying system:
$\lvert AR_1\rangle = (I \otimes U_R)\lvert AR_2\rangle$. -/
theorem exists_unitary_of_isPurification {α R : Type*} [Fintype α] [DecidableEq α]
    [Fintype R] [DecidableEq R] {ρ : Matrix α α ℂ}
    {ψ₁ ψ₂ : EuclideanSpace ℂ (α × R)}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂) :
    ∃ U_R : Matrix.unitaryGroup R ℂ, ψ₁ = bipartiteUnitaryAct 1 U_R ψ₂ := by
  classical
  rw [isPurification_iff, partialTraceRight_pure_eq_coeffMatrix_mul_conjTranspose] at h₁ h₂
  let H := coeffMatrix ψ₁ * (coeffMatrix ψ₁)ᴴ
  have hPSD : H.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (coeffMatrix ψ₁)
  let P := Finset.univ.filter fun k : α ↦ 0 < hPSD.isHermitian.eigenvalues k
  have hP : ∀ k, k ∈ P ↔ 0 < hPSD.isHermitian.eigenvalues k := fun k ↦ by simp [P]
  obtain ⟨v₁, hv₁, hsum₁⟩ := purification_spectral_expansion hPSD rfl hP
  obtain ⟨v₂, hv₂, hsum₂⟩ := purification_spectral_expansion hPSD (h₂.trans h₁.symm) hP
  let eqv := Fintype.equivFin P
  obtain ⟨U_R, hU⟩ := exists_unitary_extending_orthonormal
    (hv₁.comp eqv.symm eqv.symm.injective) (hv₂.comp eqv.symm eqv.symm.injective)
  refine ⟨U_R, ?_⟩
  rw [hsum₁, hsum₂, bipartiteUnitaryAct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul : ∀ (c : ℂ) (φ : EuclideanSpace ℂ (α × R)),
      bipartiteUnitaryAct 1 U_R (c • φ) = c • bipartiteUnitaryAct 1 U_R φ := fun c φ ↦ by
    ext p; simp [bipartiteUnitaryAct_apply, Finset.mul_sum, mul_left_comm]
  have hk : unitaryVecAct U_R (v₂ k) = v₁ k := by simpa using hU (eqv k)
  rw [hsmul, bipartiteUnitaryAct_ketProd, unitaryVecAct_one, hk]

private def padRefVec {R₁ R₂ : Type*} [Fintype R₁] [DecidableEq R₁] [Fintype R₂]
    (emb : R₂ ↪ R₁) : EuclideanSpace ℂ R₂ →ₗᵢ[ℂ] EuclideanSpace ℂ R₁ where
  toFun u := WithLp.toLp 2 (Function.extend emb u.ofLp 0)
  map_add' u v := by
    ext r₁
    by_cases h : ∃ r₂, emb r₂ = r₁
    · obtain ⟨r₂, rfl⟩ := h; simp [emb.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_smul' c u := by
    ext r₁
    by_cases h : ∃ r₂, emb r₂ = r₁
    · obtain ⟨r₂, rfl⟩ := h; simp [emb.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  norm_map' u := by
    have hsq : ‖(WithLp.toLp 2 (Function.extend emb u.ofLp 0) : EuclideanSpace ℂ R₁)‖ ^ 2 =
        ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        sum_extend_zero emb _ fun _ h ↦ by simp [Function.extend_apply' _ _ _ h]]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [emb.injective.extend_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def padPurification {α R₁ R₂ : Type*}
    (emb : R₂ ↪ R₁) (ψ : EuclideanSpace ℂ (α × R₂)) : EuclideanSpace ℂ (α × R₁) :=
  WithLp.toLp 2 fun p : α × R₁ ↦ Function.extend emb (fun r₂ ↦ ψ (p.1, r₂)) 0 p.2

private theorem isPurification_padPurification {α R₁ R₂ : Type*} [Fintype R₁]
    [Fintype R₂] {ρ : Matrix α α ℂ} {ψ : EuclideanSpace ℂ (α × R₂)}
    (emb : R₂ ↪ R₁) (hψ : IsPurification ρ ψ) :
    IsPurification ρ (padPurification emb ψ) := by
  classical
  rw [isPurification_iff] at hψ ⊢
  rw [← hψ]
  ext x y
  simp only [Matrix.partialTraceRight_apply, pureDensityMatrix_apply, padPurification]
  rw [sum_extend_zero emb _ fun _ h ↦ by simp [Function.extend_apply' _ _ _ h]]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [emb.injective.extend_apply]

/-- Isometric generalization of **Lemma 1** across distinct purifying spaces when
`Fintype.card R₂ ≤ Fintype.card R₁`: there exists a linear isometry
$V : \mathbb{C}^{R_2} \to \mathbb{C}^{R_1}$ sending $\lvert AR_2\rangle$ to
$\lvert AR_1\rangle$ via $(I \otimes V)$. -/
theorem exists_isometry_of_isPurification {α R₁ R₂ : Type*} [Finite α]
    [Fintype R₁] [Fintype R₂] [DecidableEq R₂]
    (hcard : Fintype.card R₂ ≤ Fintype.card R₁) {ρ : Matrix α α ℂ}
    {ψ₁ : EuclideanSpace ℂ (α × R₁)} {ψ₂ : EuclideanSpace ℂ (α × R₂)}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂) :
    ∃ V : EuclideanSpace ℂ R₂ →ₗᵢ[ℂ] EuclideanSpace ℂ R₁,
      ∀ (x : α) (r₁ : R₁),
        ψ₁ (x, r₁) = ∑ r₂ : R₂, V (stdKet r₂) r₁ * ψ₂ (x, r₂) := by
  cases nonempty_fintype α
  classical
  let emb : R₂ ↪ R₁ := (Fintype.equivFin R₂).toEmbedding.trans (finCardEmb hcard)
  obtain ⟨U₁, hU₁⟩ := exists_unitary_of_isPurification h₁ (isPurification_padPurification emb h₂)
  let Ulin : EuclideanSpace ℂ R₁ →ₗᵢ[ℂ] EuclideanSpace ℂ R₁ :=
    { toFun := unitaryVecAct U₁
      map_add' := unitaryVecAct_add U₁
      map_smul' := unitaryVecAct_smul U₁
      norm_map' := norm_unitaryVecAct U₁ }
  have hpad_ket : ∀ r₂ : R₂, padRefVec emb (stdKet r₂) = stdKet (emb r₂) := fun r₂ ↦ by
    ext q
    change Function.extend emb (stdKet r₂).ofLp 0 q = stdKet (emb r₂) q
    by_cases hex : ∃ r', emb r' = q
    · obtain ⟨r', rfl⟩ := hex
      simp [emb.injective.extend_apply, stdKet_apply, emb.injective.eq_iff]
    · have hne : q ≠ emb r₂ := fun h ↦ hex ⟨r₂, h.symm⟩
      simp [Function.extend_apply' _ _ _ hex, stdKet_apply, hne]
  refine ⟨Ulin.comp (padRefVec emb), fun x r₁ ↦ ?_⟩
  rw [hU₁, bipartiteUnitaryAct_apply]
  simp only [Submonoid.coe_one, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'.symm]) (by simp)]
  simp only [↓reduceIte, one_mul, padPurification]
  rw [sum_extend_zero emb _ fun _ h ↦ by simp [Function.extend_apply' _ _ _ h]]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [emb.injective.extend_apply]
  congr 1
  change (U₁ : Matrix R₁ R₁ ℂ) r₁ (emb r₂) = unitaryVecAct U₁ (padRefVec emb (stdKet r₂)) r₁
  rw [hpad_ket, unitaryVecAct_apply]
  simp [stdKet_apply]

private theorem purificationMultiEquiv_bipartiteUnitaryAct_one
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {R : Type u} [Fintype R] [DecidableEq R]
    (U_R : Matrix.unitaryGroup R ℂ) (ψ : EuclideanSpace ℂ ((∀ i, α i) × R)) :
    purificationMultiEquiv α R (bipartiteUnitaryAct 1 U_R ψ) =
      localUnitaryAct (fun o : Option ι ↦ match o with | none => U_R | some _ => 1)
        (purificationMultiEquiv α R ψ) := by
  ext x
  rw [purificationMultiEquiv_apply, bipartiteUnitaryAct_apply, localUnitaryAct_apply,
    Fintype.sum_prod_type]
  let xS : ∀ i, α i := fun i ↦ x (some i)
  let eV : Option ι → Type u := AppendPart α R
  let mkY : (∀ i, α i) → R → ∀ o : Option ι, eV o := fun a r o ↦
    match o with | none => r | some i => a i
  have hmkY_bij : Function.Bijective (Function.uncurry mkY) := by
    refine ⟨fun ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h ↦ ?_, fun y ↦ ⟨(fun i ↦ y (some i), y none), ?_⟩⟩
    · exact Prod.ext (funext fun i ↦ congrFun h (some i)) (congrFun h none)
    · funext o; cases o <;> rfl
  change ∑ a : ∀ i, α i, ∑ r : R,
      (1 : Matrix (∀ i, α i) (∀ i, α i) ℂ) xS a * (U_R : Matrix R R ℂ) (x none) r * ψ (a, r) = _
  rw [Finset.sum_eq_single xS (fun a _ ha ↦ Finset.sum_eq_zero fun r _ ↦ by
    simp [ha.symm]) (by simp)]
  simp only [Matrix.one_apply, ↓reduceIte, one_mul]
  symm
  rw [← hmkY_bij.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single xS]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.prod_option, purificationMultiEquiv_apply]
    simp [Function.uncurry, mkY, xS]
  · intro a _ ha
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha.symm
    have hzero : (∏ o : Option ι,
        ((match o with | none => U_R | some _ => 1 : Matrix.unitaryGroup (eV o) ℂ) :
          Matrix (eV o) (eV o) ℂ) (x o) (mkY a r o)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (some i₀)) (Matrix.one_apply_ne (n := α i₀) hi₀)
    simpa [Function.uncurry] using mul_eq_zero_of_left hzero _
  · simp

/-- **Theorem 10** (`main.tex`, lines 474–479): On any fixed purifying system $R$, either every
purification of a multipartite matrix $\rho$ is $(n+1)$-partite Schmidt decomposable or no
purification of $\rho$ is $(n+1)$-partite Schmidt decomposable. -/
theorem purification_schmidtDecomposable_dichotomy
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, Fintype (α i)]
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (R : Type u) [Fintype R] :
    (∀ ψ : EuclideanSpace ℂ ((∀ i, α i) × R),
        IsPurification ρ ψ → IsSchmidtDecomposable (purificationMultiEquiv α R ψ)) ∨
      (∀ ψ : EuclideanSpace ℂ ((∀ i, α i) × R),
        IsPurification ρ ψ → ¬ IsSchmidtDecomposable (purificationMultiEquiv α R ψ)) := by
  classical
  by_cases hex : ∃ ψ₀ : EuclideanSpace ℂ ((∀ i, α i) × R),
      IsPurification ρ ψ₀ ∧ IsSchmidtDecomposable (purificationMultiEquiv α R ψ₀)
  · left
    obtain ⟨ψ₀, hpur₀, hsch₀⟩ := hex
    intro ψ hpur
    obtain ⟨U_R, rfl⟩ := exists_unitary_of_isPurification hpur hpur₀
    rwa [purificationMultiEquiv_bipartiteUnitaryAct_one, isSchmidtDecomposable_localUnitaryAct_iff]
  · right
    exact fun ψ hpur hsch ↦ hex ⟨ψ, hpur, hsch⟩

private theorem isSchmidtDecomposable_of_isEmpty_base
    {ι : Type u} [Fintype ι] [IsEmpty ι] {α : ι → Type u} [∀ i, Fintype (α i)]
    {R : Type u} [Fintype R] (Φ : EuclideanSpace ℂ (∀ o : Option ι, AppendPart α R o)) :
    IsSchmidtDecomposable Φ := by
  rw [isSchmidtDecomposable_iff]
  by_cases h0 : Φ = 0
  · refine ⟨0, hasSchmidtRank_iff.mpr ⟨Fin.elim0, fun _ ↦ Fin.elim0, ?_⟩⟩
    exact isSchmidtDecomposition_iff.mpr
      ⟨fun l ↦ Fin.elim0 l, fun _ ↦ orthonormal_iff_ite.mpr fun l ↦ Fin.elim0 l, by simp [h0]⟩
  · let eqv : (∀ o : Option ι, AppendPart α R o) ≃ R :=
      { toFun := fun x ↦ x none
        invFun := fun r o ↦ match o with | none => r | some i => isEmptyElim i
        left_inv := fun x ↦ funext fun | none => rfl | some i => isEmptyElim i
        right_inv := fun _ ↦ rfl }
    let L : EuclideanSpace ℂ (∀ o : Option ι, AppendPart α R o) ≃ₗᵢ[ℂ] EuclideanSpace ℂ R :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eqv
    have hnorm_pos : 0 < ‖Φ‖ := norm_pos_iff.mpr h0
    let u : EuclideanSpace ℂ R := ((‖Φ‖⁻¹ : ℝ) : ℂ) • L Φ
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        L.norm_map, inv_mul_cancel₀ hnorm_pos.ne']
    refine ⟨1, hasSchmidtRank_iff.mpr ⟨fun _ ↦ ‖Φ‖,
      fun o _ ↦ match o with | none => u | some i => isEmptyElim i,
      isSchmidtDecomposition_iff.mpr ⟨fun _ ↦ hnorm_pos, ?_, ?_⟩⟩⟩
    · intro o
      cases o with
      | none =>
        refine orthonormal_iff_ite.mpr fun a b ↦ ?_
        fin_cases a; fin_cases b
        change ⟪u, u⟫ = if (0 : Fin 1) = 0 then 1 else 0
        simp [inner_self_eq_norm_sq_to_K, hu_norm]
      | some i => exact isEmptyElim i
    · ext x
      rw [Fin.sum_univ_one, PiLp.smul_apply, piKet_apply, Fintype.prod_option,
        Finset.prod_eq_one fun i _ ↦ isEmptyElim i, mul_one, smul_eq_mul]
      have hx : (L Φ) (x none) = Φ x := congrArg (fun f ↦ Φ f) (eqv.left_inv x)
      change Φ x = (‖Φ‖ : ℂ) * (((‖Φ‖⁻¹ : ℝ) : ℂ) * (L Φ) (x none))
      rw [hx, ← mul_assoc]
      have h1 : (‖Φ‖ : ℂ) * ((‖Φ‖⁻¹ : ℝ) : ℂ) = 1 := by
        push_cast; exact mul_inv_cancel₀ (by exact_mod_cast hnorm_pos.ne')
      rw [h1, one_mul]

private theorem isSchmidtDecomposable_padPurification_iff
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, Fintype (α i)]
    {R₁ R₂ : Type u} [Fintype R₁] [Fintype R₂]
    (emb : R₂ ↪ R₁) (ψ : EuclideanSpace ℂ ((∀ i, α i) × R₂)) :
    IsSchmidtDecomposable (purificationMultiEquiv α R₁ (padPurification emb ψ)) ↔
      IsSchmidtDecomposable (purificationMultiEquiv α R₂ ψ) := by
  classical
  by_cases hne : Nonempty ι
  · rw [isSchmidtDecomposable_iff, isSchmidtDecomposable_iff]
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨lam, e, hd⟩ := hasSchmidtRank_iff.mp hr
      obtain ⟨hpos, horth, hsum⟩ := isSchmidtDecomposition_iff.mp hd
      let eR : Fin r → EuclideanSpace ℂ R₁ := e none
      let es : ∀ i, Fin r → EuclideanSpace ℂ (α i) := fun i ↦ e (some i)
      have horthR : Orthonormal ℂ eR := horth none
      have horths : ∀ i, Orthonormal ℂ (es i) := fun i ↦ horth (some i)
      have hu : Orthonormal ℂ (fun l : Fin r ↦ piKet (fun i : ι ↦ es i l)) :=
        orthonormal_piKet_of_nonempty horths
      let mk1 : (∀ i, α i) → R₁ → ∀ o : Option ι, AppendPart α R₁ o := fun a r₁ o ↦
        match o with | none => r₁ | some i => a i
      have hvanish : ∀ (l : Fin r) (r₁ : R₁), (¬ ∃ r₂, emb r₂ = r₁) → eR l r₁ = 0 := by
        intro k r₁ hr₁
        have hzero : (∑ a : ∀ i, α i,
            star (piKet (fun i ↦ es i k) a) *
              purificationMultiEquiv α R₁ (padPurification emb ψ) (mk1 a r₁)) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            rw [purificationMultiEquiv_apply]
            change _ * Function.extend emb (fun r₂ ↦ ψ (a, r₂)) 0 r₁ = 0
            rw [Function.extend_apply' _ _ _ hr₁, Pi.zero_apply, mul_zero]
        rw [hsum] at hzero
        simp_rw [euclid_sum_apply, PiLp.smul_apply, piKet_apply, Fintype.prod_option,
          smul_eq_mul] at hzero
        change (∑ a : ∀ i, α i, star (∏ i : ι, es i k (a i)) *
            ∑ l : Fin r, (lam l : ℂ) * (eR l r₁ * ∏ i : ι, es i l (a i))) = 0 at hzero
        simp_rw [Finset.mul_sum] at hzero
        rw [Finset.sum_comm] at hzero
        have hterm : ∀ l : Fin r,
            (∑ a : ∀ i, α i, star (∏ i : ι, es i k (a i)) *
              ((lam l : ℂ) * (eR l r₁ * ∏ i : ι, es i l (a i)))) =
              (lam l : ℂ) * eR l r₁ *
                ⟪piKet (fun i ↦ es i k), piKet (fun i ↦ es i l)⟫ := fun l ↦ by
          simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, piKet_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hterm, orthonormal_iff_ite.mp hu] at hzero
        rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl.symm]) (by simp)] at hzero
        simp only [↓reduceIte, mul_one] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast (hpos k).ne')
      let eR' : Fin r → EuclideanSpace ℂ R₂ := fun l ↦ WithLp.toLp 2 (fun r₂ ↦ eR l (emb r₂))
      let e' : ∀ o : Option ι, Fin r → EuclideanSpace ℂ (AppendPart α R₂ o) := fun o l ↦
        match o with | none => eR' l | some i => es i l
      refine ⟨r, hasSchmidtRank_iff.mpr ⟨lam, e', isSchmidtDecomposition_iff.mpr ⟨hpos, ?_, ?_⟩⟩⟩
      · intro o
        cases o with
        | some i => exact horths i
        | none =>
          refine orthonormal_iff_ite.mpr fun k l ↦ ?_
          change ⟪eR' k, eR' l⟫ = if k = l then 1 else 0
          rw [← orthonormal_iff_ite.mp horthR k l]
          simp only [eR', PiLp.inner_apply, RCLike.inner_apply]
          exact (sum_extend_zero emb
            (fun r₁ ↦ (eR l).ofLp r₁ * (starRingEnd ℂ) ((eR k).ofLp r₁))
            fun r₁ h ↦ by rw [hvanish l r₁ h, zero_mul]).symm
      · ext x
        let xS : ∀ i, α i := fun i ↦ x (some i)
        let r₂ : R₂ := x none
        have hx := congrArg (fun u ↦ u (mk1 xS (emb r₂))) hsum
        rw [purificationMultiEquiv_apply, euclid_sum_apply] at hx
        have hpad_x : (padPurification emb ψ) (xS, emb r₂) = ψ (xS, r₂) := by
          change Function.extend emb (fun r ↦ ψ (xS, r)) 0 (emb r₂) = ψ (xS, r₂)
          exact emb.injective.extend_apply _ _ r₂
        rw [purificationMultiEquiv_apply, euclid_sum_apply]
        change ψ (xS, r₂) = _
        rw [← hpad_x, show (padPurification emb ψ) (xS, emb r₂) = _ from hx]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [PiLp.smul_apply, piKet_apply, Fintype.prod_option, smul_eq_mul]
        rfl
    · rintro ⟨r, hr⟩
      obtain ⟨lam, e, hd⟩ := hasSchmidtRank_iff.mp hr
      obtain ⟨hpos, horth, hsum⟩ := isSchmidtDecomposition_iff.mp hd
      let eR : Fin r → EuclideanSpace ℂ R₂ := e none
      let es : ∀ i, Fin r → EuclideanSpace ℂ (α i) := fun i ↦ e (some i)
      let e' : ∀ o : Option ι, Fin r → EuclideanSpace ℂ (AppendPart α R₁ o) := fun o l ↦
        match o with | none => padRefVec emb (eR l) | some i => es i l
      refine ⟨r, hasSchmidtRank_iff.mpr ⟨lam, e', isSchmidtDecomposition_iff.mpr ⟨hpos, ?_, ?_⟩⟩⟩
      · intro o
        cases o with
        | some i => exact horth (some i)
        | none => exact (padRefVec emb).orthonormal_comp_iff.mpr (horth none)
      · ext x
        let xS : ∀ i, α i := fun i ↦ x (some i)
        let r₁ : R₁ := x none
        rw [purificationMultiEquiv_apply, euclid_sum_apply]
        change Function.extend emb (fun r₂ ↦ ψ (xS, r₂)) (0 : R₁ → ℂ) r₁ = _
        by_cases hex : ∃ r₂, emb r₂ = r₁
        · obtain ⟨r₂, hr₂⟩ := hex
          let x₂ : ∀ o : Option ι, AppendPart α R₂ o := fun o ↦
            match o with | none => r₂ | some i => xS i
          have hx := congrArg (fun u ↦ u x₂) hsum
          rw [purificationMultiEquiv_apply, euclid_sum_apply] at hx
          rw [← hr₂, emb.injective.extend_apply, show ψ (xS, r₂) = _ from hx]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [PiLp.smul_apply, piKet_apply, Fintype.prod_option, smul_eq_mul]
          congr 2
          change eR l r₂ = Function.extend emb (eR l).ofLp (0 : R₁ → ℂ) r₁
          rw [← hr₂, emb.injective.extend_apply]
        · rw [Function.extend_apply' _ _ _ hex, Pi.zero_apply]
          symm
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          simp only [PiLp.smul_apply, piKet_apply, Fintype.prod_option, smul_eq_mul]
          have hz : padRefVec emb (eR l) r₁ = 0 := by
            change Function.extend emb (eR l).ofLp (0 : R₁ → ℂ) r₁ = 0
            rw [Function.extend_apply' _ _ _ hex, Pi.zero_apply]
          change (lam l : ℂ) * (padRefVec emb (eR l) r₁ * _) = 0
          rw [hz, zero_mul, mul_zero]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨fun _ ↦ isSchmidtDecomposable_of_isEmpty_base _,
      fun _ ↦ isSchmidtDecomposable_of_isEmpty_base _⟩

/-- Cross-reference-space form of **Theorem 10** (`main.tex`, lines 474–479): Any two purifications
$\lvert AR_1\rangle \in \mathbb{C}^{(\prod_i \alpha_i) \times R_1}$ and
$\lvert AR_2\rangle \in \mathbb{C}^{(\prod_i \alpha_i) \times R_2}$ of the same multipartite matrix
$\rho$ (across arbitrary finite purifying spaces $R_1, R_2$) are simultaneously $(n+1)$-partite
Schmidt decomposable or simultaneously not $(n+1)$-partite Schmidt decomposable. -/
theorem isSchmidtDecomposable_purification_iff_across_spaces
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, Fintype (α i)]
    {R₁ R₂ : Type u} [Fintype R₁] [Fintype R₂]
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {ψ₁ : EuclideanSpace ℂ ((∀ i, α i) × R₁)}
    {ψ₂ : EuclideanSpace ℂ ((∀ i, α i) × R₂)}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂) :
    IsSchmidtDecomposable (purificationMultiEquiv α R₁ ψ₁) ↔
      IsSchmidtDecomposable (purificationMultiEquiv α R₂ ψ₂) := by
  classical
  rcases le_total (Fintype.card R₂) (Fintype.card R₁) with hle | hle
  · let emb : R₂ ↪ R₁ := (Fintype.equivFin R₂).toEmbedding.trans (finCardEmb hle)
    obtain ⟨U₁, rfl⟩ := exists_unitary_of_isPurification h₁ (isPurification_padPurification emb h₂)
    rw [purificationMultiEquiv_bipartiteUnitaryAct_one, isSchmidtDecomposable_localUnitaryAct_iff]
    exact isSchmidtDecomposable_padPurification_iff emb ψ₂
  · let emb : R₁ ↪ R₂ := (Fintype.equivFin R₁).toEmbedding.trans (finCardEmb hle)
    obtain ⟨U₂, rfl⟩ := exists_unitary_of_isPurification h₂ (isPurification_padPurification emb h₁)
    rw [purificationMultiEquiv_bipartiteUnitaryAct_one, isSchmidtDecomposable_localUnitaryAct_iff]
    exact (isSchmidtDecomposable_padPurification_iff emb ψ₁).symm

private def twoQubitKet (a b c : Fin 2) : EuclideanSpace ℂ ((Fin 2 → Fin 2) × Fin 2) :=
  ketProd (piKet fun | 0 => stdKet a | 1 => stdKet b) (stdKet c)

private theorem inner_twoQubitKet (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 2) :
    ⟪twoQubitKet a₁ b₁ c₁, twoQubitKet a₂ b₂ c₂⟫ =
      if a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ then 1 else 0 := by
  rw [twoQubitKet, twoQubitKet, inner_ketProd, inner_piKet, Fin.prod_univ_two,
    orthonormal_iff_ite.mp orthonormal_stdKet a₁ a₂,
    orthonormal_iff_ite.mp orthonormal_stdKet b₁ b₂,
    orthonormal_iff_ite.mp orthonormal_stdKet c₁ c₂]
  split_ifs <;> simp_all

private def twoQubitWPurification : EuclideanSpace ℂ ((Fin 2 → Fin 2) × Fin 2) :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) •
    (twoQubitKet 0 0 1 + twoQubitKet 0 1 0 + twoQubitKet 1 0 0)

private theorem not_isSchmidtDecomposable_twoQubitWPurification :
    ¬ IsSchmidtDecomposable
      (purificationMultiEquiv (fun _ : Fin 2 ↦ Fin 2) (Fin 2) twoQubitWPurification) := by
  let Φ := purificationMultiEquiv (fun _ : Fin 2 ↦ Fin 2) (Fin 2) twoQubitWPurification
  let mkOpt : Fin 2 → Fin 2 → Fin 2 →
      (∀ o : Option (Fin 2), AppendPart (fun _ ↦ Fin 2) (Fin 2) o)
    | a, b, c, none => c | a, b, c, some 0 => a | a, b, c, some 1 => b
  let c₃ : ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ)
  have hc_ne : c₃ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hket_apply : ∀ a b c x y z : Fin 2,
      twoQubitKet x y z (fun | 0 => a | 1 => b, c) =
        (if a = x then 1 else 0) * (if b = y then 1 else 0) * (if c = z then 1 else 0) := by
    intro a b c x y z; rw [twoQubitKet, ketProd_apply, piKet_apply, Fin.prod_univ_two]
    simp [stdKet_apply]
  have hΦ_eq : ∀ a b c : Fin 2, Φ (mkOpt a b c) =
      c₃ * (twoQubitKet 0 0 1 (fun | 0 => a | 1 => b, c) +
        twoQubitKet 0 1 0 (fun | 0 => a | 1 => b, c) +
        twoQubitKet 1 0 0 (fun | 0 => a | 1 => b, c)) := fun a b c ↦ by
    have hfun : (fun i : Fin 2 ↦ mkOpt a b c (some i)) = fun | 0 => a | 1 => b := by
      funext i; fin_cases i <;> rfl
    dsimp only [Φ]; rw [purificationMultiEquiv_apply, hfun]
    simp only [twoQubitWPurification, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; rfl
  have hv001 : Φ (mkOpt 0 0 1) = c₃ := by rw [hΦ_eq]; simp [hket_apply]
  have hv010 : Φ (mkOpt 0 1 0) = c₃ := by rw [hΦ_eq]; simp [hket_apply]
  have hv100 : Φ (mkOpt 1 0 0) = c₃ := by rw [hΦ_eq]; simp [hket_apply]
  have hv101 : Φ (mkOpt 1 0 1) = 0 := by rw [hΦ_eq]; simp [hket_apply]
  have hv110 : Φ (mkOpt 1 1 0) = 0 := by rw [hΦ_eq]; simp [hket_apply]
  have hv111 : Φ (mkOpt 1 1 1) = 0 := by rw [hΦ_eq]; simp [hket_apply]
  intro hsch
  obtain ⟨r, hr⟩ := isSchmidtDecomposable_iff.mp hsch
  obtain ⟨lam, e, hd⟩ := hasSchmidtRank_iff.mp hr
  obtain ⟨_, horth, hsum⟩ := isSchmidtDecomposition_iff.mp hd
  let e₀ : Fin r → EuclideanSpace ℂ (Fin 2) := e (some 0)
  let e₁ : Fin r → EuclideanSpace ℂ (Fin 2) := e (some 1)
  let eR : Fin r → EuclideanSpace ℂ (Fin 2) := e none
  have horth₁ : Orthonormal ℂ e₁ := horth (some 1)
  have horthR : Orthonormal ℂ eR := horth none
  have hr_le : r ≤ 2 := by
    simpa [finrank_euclideanSpace] using horthR.linearIndependent.fintype_card_le_finrank
  have hΦ_sum : ∀ a b c : Fin 2, Φ (mkOpt a b c) =
      ∑ l : Fin r, (lam l : ℂ) * e₀ l a * e₁ l b * eR l c := fun a b c ↦ by
    have hx := congrArg (fun u ↦ u (mkOpt a b c)) hsum
    rw [euclid_sum_apply] at hx; rw [hx]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [PiLp.smul_apply, piKet_apply, Fintype.prod_option, Fin.prod_univ_two, smul_eq_mul]
    change (lam l : ℂ) * (eR l c * (e₀ l a * e₁ l b)) = _; ring
  interval_cases r
  · have h100 := hv100.symm.trans (hΦ_sum 1 0 0)
    rw [Fin.sum_univ_zero] at h100; exact hc_ne h100
  · have h010 := hv010.symm.trans (hΦ_sum 0 1 0)
    have h100 := hv100.symm.trans (hΦ_sum 1 0 0)
    have h110 := hv110.symm.trans (hΦ_sum 1 1 0)
    rw [Fin.sum_univ_one] at h010 h100 h110
    have hprod : c₃ * c₃ = 0 := by
      calc c₃ * c₃
        _ = ((lam 0 : ℂ) * e₀ 0 0 * e₁ 0 1 * eR 0 0) *
              ((lam 0 : ℂ) * e₀ 0 1 * e₁ 0 0 * eR 0 0) := congrArg₂ (· * ·) h010 h100
        _ = 0 := by linear_combination ((lam 0 : ℂ) * e₀ 0 0 * e₁ 0 0 * eR 0 0) * h110.symm
    exact mul_ne_zero hc_ne hc_ne hprod
  · let slice₁ : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 fun p ↦ Φ (mkOpt 1 p.1 p.2)
    have hslice₁ : slice₁ =
        ((lam 0 : ℂ) * e₀ 0 1) • ketProd (e₁ 0) (eR 0) +
          ((lam 1 : ℂ) * e₀ 1 1) • ketProd (e₁ 1) (eR 1) := by
      ext ⟨b, c⟩; have hx := hΦ_sum 1 b c; rw [Fin.sum_univ_two] at hx
      simpa [slice₁, ketProd_apply, mul_assoc] using hx
    have h_inner_slice : ∀ k m : Fin 2, k ≠ m →
        star (e₁ k 0) * star (eR m 0) * c₃ = 0 := fun k m hkm ↦ by
      calc star (e₁ k 0) * star (eR m 0) * c₃
        _ = ⟪ketProd (e₁ k) (eR m), slice₁⟫ := by
            rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
              Fin.sum_univ_two]
            dsimp only [slice₁]
            simp only [ketProd_apply, RCLike.inner_apply, hv100, hv101, hv110, hv111,
              Complex.star_def, map_mul]; ring
        _ = 0 := by
            rw [hslice₁, inner_add_right, inner_smul_right, inner_smul_right, inner_ketProd,
              inner_ketProd]
            fin_cases k <;> fin_cases m <;>
              simp [orthonormal_iff_ite.mp horth₁, orthonormal_iff_ite.mp horthR] at hkm ⊢
    have hc1 : e₁ 0 0 = 0 ∨ eR 1 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (h_inner_slice 0 1 (by decide))).resolve_right hc_ne)).imp
        star_eq_zero.mp star_eq_zero.mp
    have hc2 : e₁ 1 0 = 0 ∨ eR 0 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (h_inner_slice 1 0 (by decide))).resolve_right hc_ne)).imp
        star_eq_zero.mp star_eq_zero.mp
    have h100 := hv100.symm.trans (hΦ_sum 1 0 0)
    have h001 := hv001.symm.trans (hΦ_sum 0 0 1)
    rw [Fin.sum_univ_two] at h100 h001
    have horth_step : ∀ (f : Fin 2 → EuclideanSpace ℂ (Fin 2)), Orthonormal ℂ f →
        ∀ k l : Fin 2, k ≠ l → f k 0 = 0 → f l 1 = 0 := fun f hf k l hkl hk0 ↦ by
      have hnorm : ‖f k‖ ^ 2 = 1 := by simp [hf.1 k]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hk0] at hnorm
      have hk1 : f k 1 ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
      have hin : ⟪f k, f l⟫ = 0 := by simp [orthonormal_iff_ite.mp hf k l, hkl]
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hin
      simp only [RCLike.inner_apply, hk0, map_zero, mul_zero, zero_add, ← Complex.star_def] at hin
      exact (mul_eq_zero.mp hin).resolve_right (star_ne_zero.mpr hk1)
    rcases hc1 with he100 | heR10 <;> rcases hc2 with he110 | heR00
    · rw [he100, he110] at h100; ring_nf at h100; exact hc_ne h100
    · rw [he100, horth_step eR horthR 0 1 (by decide) heR00] at h001
      ring_nf at h001; exact hc_ne h001
    · rw [horth_step eR horthR 1 0 (by decide) heR10, he110] at h001
      ring_nf at h001; exact hc_ne h001
    · rw [heR10, heR00] at h100; ring_nf at h100; exact hc_ne h100

/-- Non-vacuity of **Theorem 10**: There exist two two-qubit density matrices $\rho_{\mathrm{pos}}$
and $\rho_{\mathrm{neg}}$ (specifically $\frac{1}{2}(\lvert 00\rangle\langle 00\rvert +
\lvert 11\rangle\langle 11\rvert)$ and the two-qubit marginal of $\lvert W\rangle$) such that
**every** purification of $\rho_{\mathrm{pos}}$ on any finite reference space is $3$-partite
Schmidt decomposable, while **no** purification of $\rho_{\mathrm{neg}}$ on any finite reference
space is $3$-partite Schmidt decomposable. -/
theorem exists_two_qubit_purification_dichotomy_witnesses :
    ∃ ρ_pos ρ_neg : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      ρ_pos.IsDensityMatrix ∧ ρ_neg.IsDensityMatrix ∧
      (∀ (R : Type) [Fintype R] (ψ : EuclideanSpace ℂ ((Fin 2 → Fin 2) × R)),
          IsPurification ρ_pos ψ →
            IsSchmidtDecomposable (purificationMultiEquiv (fun _ : Fin 2 ↦ Fin 2) R ψ)) ∧
      (∀ (R : Type) [Fintype R] (ψ : EuclideanSpace ℂ ((Fin 2 → Fin 2) × R)),
          IsPurification ρ_neg ψ →
            ¬ IsSchmidtDecomposable (purificationMultiEquiv (fun _ : Fin 2 ↦ Fin 2) R ψ)) := by
  let ψ_pos : EuclideanSpace ℂ ((Fin 2 → Fin 2) × Fin 2) :=
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • (twoQubitKet 0 0 0 + twoQubitKet 1 1 1)
  let ρ_pos := Matrix.partialTraceRight (pureDensityMatrix ψ_pos)
  let ρ_neg := Matrix.partialTraceRight (pureDensityMatrix twoQubitWPurification)
  have hd_pos : IsSchmidtDecomposition
      (purificationMultiEquiv (fun _ : Fin 2 ↦ Fin 2) (Fin 2) ψ_pos)
      (fun _ : Fin 2 ↦ 1 / Real.sqrt 2)
      (fun o (l : Fin 2) ↦ match o with | none => stdKet l | some _ => stdKet l) := by
    refine isSchmidtDecomposition_iff.mpr ⟨fun _ ↦ by positivity, fun o ↦ ?_, ?_⟩
    · cases o <;> exact orthonormal_stdKet
    · ext x
      let a : Fin 2 := x (some 0); let b : Fin 2 := x (some 1); let c : Fin 2 := x none
      have hxS : (fun i : Fin 2 ↦ (x (some i) : Fin 2)) = fun | 0 => a | 1 => b := by
        funext i; fin_cases i <;> rfl
      have hket : ∀ p q r : Fin 2, twoQubitKet p q r (fun | 0 => a | 1 => b, c) =
          stdKet p a * stdKet q b * stdKet r c := fun p q r ↦ by
        rw [twoQubitKet, ketProd_apply, piKet_apply, Fin.prod_univ_two]
      have hrhs : ∀ l : Fin 2, (((1 / Real.sqrt 2 : ℝ) : ℂ) •
          piKet (fun o : Option (Fin 2) ↦
            (match o with | none => stdKet l | some _ => stdKet l :
              EuclideanSpace ℂ (AppendPart (fun _ ↦ Fin 2) (Fin 2) o)))) x =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (stdKet l c * (stdKet l a * stdKet l b)) := fun l ↦ by
        rw [PiLp.smul_apply, piKet_apply, Fintype.prod_option, Fin.prod_univ_two, smul_eq_mul]; rfl
      rw [purificationMultiEquiv_apply, hxS, Fin.sum_univ_two, PiLp.add_apply, hrhs 0, hrhs 1]
      change (((1 / Real.sqrt 2 : ℝ) : ℂ) • (twoQubitKet 0 0 0 + twoQubitKet 1 1 1))
          (fun | 0 => a | 1 => b, c) = _
      rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hket 0 0 0, hket 1 1 1]; ring
  have hnorm_pos : IsNormalizedState ψ_pos := by
    rw [isNormalizedState_iff]
    have hsq := norm_sq_of_isSchmidtDecomposition hd_pos
    rw [(purificationMultiEquiv (fun _ : Fin 2 ↦ Fin 2) (Fin 2)).norm_map,
      Fin.sum_univ_two, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq; exact hsq.resolve_right (by linarith [norm_nonneg ψ_pos])
  have hnorm_neg : IsNormalizedState twoQubitWPurification := by
    rw [isNormalizedState_iff]
    have hsq : ‖twoQubitWPurification‖ ^ 2 = 1 := by
      rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
      simp only [twoQubitWPurification, inner_smul_left, inner_smul_right, inner_add_left,
        inner_add_right, inner_twoQubitKet]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hne : (Real.sqrt 3 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      simp only [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, and_false,
        false_and, and_self, ↓reduceIte, Complex.conj_ofReal]
      push_cast; field_simp [hne]; norm_cast; norm_num [h3]
    nlinarith [norm_nonneg twoQubitWPurification]
  have hdm : ∀ {ψ : EuclideanSpace ℂ ((Fin 2 → Fin 2) × Fin 2)}, IsNormalizedState ψ →
      (Matrix.partialTraceRight (pureDensityMatrix ψ)).IsDensityMatrix := fun h ↦ by
    have hp := isDensityMatrix_pureDensityMatrix_iff.mpr h
    exact Matrix.isDensityMatrix_iff.mpr
      ⟨hp.posSemidef.partialTraceRight, (Matrix.trace_partialTraceRight _).trans hp.trace⟩
  have hsch_pos : IsSchmidtDecomposable
      (purificationMultiEquiv (fun _ : Fin 2 ↦ Fin 2) (Fin 2) ψ_pos) :=
    isSchmidtDecomposable_iff.mpr ⟨2, hasSchmidtRank_iff.mpr ⟨_, _, hd_pos⟩⟩
  refine ⟨ρ_pos, ρ_neg, hdm hnorm_pos, hdm hnorm_neg, fun R _ ψ hpur ↦ ?_, fun R _ ψ hpur ↦ ?_⟩
  · exact (isSchmidtDecomposable_purification_iff_across_spaces hpur
      (isPurification_iff.mpr rfl)).mpr hsch_pos
  · rw [isSchmidtDecomposable_purification_iff_across_spaces hpur (isPurification_iff.mpr rfl)]
    exact not_isSchmidtDecomposable_twoQubitWPurification

end Purification

end Papers.arxiv_2411_05703
