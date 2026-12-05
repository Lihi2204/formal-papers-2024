module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleon Bach, Matthias Beck, Sophie Rehberg,
   "Acyclotopes and Tocyclotopes", arXiv:2409.15227, https://arxiv.org/abs/2409.15227. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Sum
public import Papers.arxiv_2409_15227.BinetMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Lattice Gale Duality, Signed Flow Space Bijection, and Component Products

Formalization of the lattice Gale duality verification for Binet signed dual matrices, the signed
flow-space bijection, and the connected-component product
decompositions from Section 6 of Eleon Bach, Matthias Beck, and Sophie
Rehberg, *Acyclotopes and Tocyclotopes* (`arXiv:2409.15227v1`, lines 1139–1166 and 1261–1307)
under standard Lean axioms:

- **Lattice Gale duality for Binet signed duals**:
  `signedDualMatrix_transpose_mulVec_of_notMem`, `signedDualMatrix_transpose_mulVec_of_mem`,
  `signedDualMatrix_transpose_mulVec_injective`, `incidenceMatrix_mul_signedDualMatrix_transpose`,
  `signedDualMatrix_minorGcd`, `mem_ker_incidenceMatrix_iff_exists_signedDualMatrix_transpose`,
  `isLatticeGaleDual_signedDualMatrix_transpose`,
  `isLatticeGaleDual_signedDualMatrix_transpose_equivFin`,
  `signedDualMatrix_rank_eq`, `ker_incidenceMatrix_map_eq_range_signedDualMatrix_transpose_map`,
  and `ehrCount_signedTocyclotope_eq_ehrCount_submatrix`.
- **Signed flow-space bijection**:
  `signedDualMatrix_bijOn_flowSpace`, `signedFlowSpaceEquiv`, `signedFlowSpaceEquiv_apply`,
  `signedDualMatrix_col_eq_zero_iff_isColoop`, `signedDualMatrix_col_ne_zero_of_not_isColoop`,
  and `signedDualMatrix_bijOn_flowSpace_of_no_coloops`.
- **Connected-component product decompositions**:
  block-diagonal incidence matrix decomposition, Cartesian product and Ehrhart product of signed
  acyclotopes (`acyc_zonotope_eq_reindex_piPolytope`, `ehrCount_acyc_eq_prod_components`),
  direct-sum decomposition of `Γ.signedMatroid` and its dual `(Γ.signedMatroid)✶`, componentwise
  integral Binet bases (`compUnionEdges`, `isInvertibleBasisSubmatrix_compUnionEdges`,
  `isIntegralBinet_compUnionEdges`), block decomposition of `signedDualMatrix`, and Cartesian
  product and Ehrhart product of signed tocyclotopes
  (`signedTocyclotope_compUnionEdges_eq_reindex_piPolytope`,
  `ehrCount_signedTocyclotope_compUnionEdges`).
- **Concrete non-vacuous witness**: `witnessSignedGraph` and `signedDualFlow_witness`.

## Formalization Notes

None.
-/

public section

open Matrix Set Function
open scoped Graph Matrix BigOperators

namespace Papers.arxiv_2409_15227

open SignedGraph

private lemma map_mul_intCast {R : Type*} [Ring R] {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℤ) (B : Matrix β γ ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

private lemma mulVec_eq_basisIncidenceMatrix_of_compl_zero {V E R : Type*}
    [DecidableEq V] [Fintype E] [CommRing R]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) [Fintype T]
    (y : E → R) (hy : ∀ e ∉ T, y e = 0) :
    (Γ.incidenceMatrix τ).map (Int.cast : ℤ → R) *ᵥ y =
      (basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → R) *ᵥ (fun t : T ↦ y t.1) := by
  classical
  ext v
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← (edgeSplitEquiv T).sum_comp, Fintype.sum_sum_type]
  have hL : (∑ r : (Tᶜ : Set E),
      ((Γ.incidenceMatrix τ v (edgeSplitEquiv T (.inl r)) : ℤ) : R) *
        y (edgeSplitEquiv T (.inl r))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [hy r.1 r.2]
  rw [hL, zero_add]
  exact Finset.sum_congr rfl fun t _ ↦ by simp

private lemma mulVec_submatrix_eq {α β α' β' R : Type*} [Fintype β] [Fintype β']
    [CommRing R] (M : Matrix α β R) (e₁ : α' ≃ α) (e₂ : β' ≃ β) (x : β' → R) :
    M.submatrix e₁ e₂ *ᵥ x = (M *ᵥ (x ∘ e₂.symm)) ∘ e₁ := by
  ext i
  simp only [Function.comp_def, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e₂ (fun j ↦ M (e₁ i) (e₂ j) * x j)
    (fun b ↦ M (e₁ i) b * x (e₂.symm b)) (fun _ ↦ by simp)

private lemma zonotope_submatrix_equiv {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] (M : Matrix ι₂ κ₂ ℝ) (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) :
    (M.submatrix e₁ e₂).zonotope = LatticePolytope.reindexPolytope e₁.symm M.zonotope := by
  ext y
  rw [Matrix.mem_zonotope_iff, LatticePolytope.mem_reindexPolytope, Matrix.mem_zonotope_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ e₂.symm, fun k ↦ hc (e₂.symm k), ?_⟩
    ext i₂
    simp only [Function.comp_def, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    simpa using (e₂.sum_comp (fun k ↦ M i₂ k * c (e₂.symm k))).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by simp)
  · rintro ⟨c, hc, hy⟩
    refine ⟨c ∘ e₂, fun j ↦ hc (e₂ j), ?_⟩
    ext i₁
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    simpa [Function.comp_def] using (e₂.sum_comp (fun k ↦ M (e₁ i₁) k * c k)).trans
      (congrFun hy (e₁ i₁))

/-! ### 1. Lattice Gale Dual Verification for Binet Signed Dual Matrices -/

section LatticeGaleVerification

/-- On a non-basis edge `e ∉ T`, multiplying `(signedDualMatrix hInt)ᵀ` by `u` recovers `u ⟨e, he⟩`.
-/
@[simp]
theorem signedDualMatrix_transpose_mulVec_of_notMem {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [Fintype (Tᶜ : Set E)] (hInt : IsIntegralBinet Γ τ T) (u : (Tᶜ : Set E) → ℤ)
    {e : E} (he : e ∉ T) :
    ((signedDualMatrix hInt)ᵀ *ᵥ u) e = u ⟨e, he⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    signedDualMatrix_apply_of_notMem hInt _ he, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- On a basis edge `e ∈ T`, multiplying `(signedDualMatrix hInt)ᵀ` by `u` evaluates to
`-(intBinetMatrix hInt *ᵥ u) ⟨e, he⟩`. -/
theorem signedDualMatrix_transpose_mulVec_of_mem {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [Fintype (Tᶜ : Set E)] (hInt : IsIntegralBinet Γ τ T) (u : (Tᶜ : Set E) → ℤ)
    {e : E} (he : e ∈ T) :
    ((signedDualMatrix hInt)ᵀ *ᵥ u) e = -(intBinetMatrix hInt *ᵥ u) ⟨e, he⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    signedDualMatrix_apply_of_mem hInt _ he, neg_mul, Finset.sum_neg_distrib]

/-- The transpose `(signedDualMatrix hInt)ᵀ` has injective `mulVec` over `ℤ`. -/
theorem signedDualMatrix_transpose_mulVec_injective {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [Fintype (Tᶜ : Set E)] (hInt : IsIntegralBinet Γ τ T) :
    Function.Injective (signedDualMatrix hInt)ᵀ.mulVec := by
  intro u₁ u₂ hu
  ext r
  simpa [signedDualMatrix_transpose_mulVec_of_notMem hInt _ r.2] using congrFun hu r.1

/-- Orthogonality $\mathbf{A}_\Gamma \mathbf{D} = \mathbf{0}$ between the incidence matrix
`Γ.incidenceMatrix τ` and `(signedDualMatrix hInt)ᵀ`. -/
theorem incidenceMatrix_mul_signedDualMatrix_transpose {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hInt : IsIntegralBinet Γ τ T) :
    Γ.incidenceMatrix τ * (signedDualMatrix hInt)ᵀ = 0 := by
  classical
  let _ : Fintype T := Subtype.fintype _
  let _ : Fintype (Tᶜ : Set E) := Subtype.fintype _
  ext v r
  rw [Matrix.mul_apply, Matrix.zero_apply, ← (edgeSplitEquiv T).sum_comp, Fintype.sum_sum_type]
  have hL : (∑ r' : (Tᶜ : Set E),
      Γ.incidenceMatrix τ v r'.1 * signedDualMatrix hInt r r'.1) =
      nonBasisIncidenceMatrix Γ τ T v r := by
    simp_rw [fun r' : (Tᶜ : Set E) ↦ signedDualMatrix_apply_of_notMem hInt r r'.2]
    simp [mul_ite, nonBasisIncidenceMatrix_apply]
  have hR : (∑ t : T, Γ.incidenceMatrix τ v t.1 * signedDualMatrix hInt r t.1) =
      -(basisIncidenceMatrix Γ τ T * intBinetMatrix hInt) v r := by
    simp_rw [fun t : T ↦ signedDualMatrix_apply_of_mem hInt r t.2]
    simp [mul_neg, Finset.sum_neg_distrib, basisIncidenceMatrix_apply, Matrix.mul_apply]
  simp only [edgeSplitEquiv_inl, edgeSplitEquiv_inr, Matrix.transpose_apply]
  rw [hL, hR, basisIncidenceMatrix_mul_intBinetMatrix hInv hInt, add_neg_cancel]

/-- Primitivity $g([\mathbf{I} \mid -\mathbf{B}^T]) = 1$ of the Binet signed dual matrix
(`arXiv:2409.15227v1`, line 1145). -/
theorem signedDualMatrix_minorGcd {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [Fintype (Tᶜ : Set E)] (hInt : IsIntegralBinet Γ τ T) :
    (signedDualMatrix hInt).minorGcd = 1 := by
  let emb : (Tᶜ : Set E) ↪ E := Function.Embedding.subtype _
  have hsub : (signedDualMatrix hInt).submatrix id emb = 1 := by
    ext r₁ r₂
    simp [emb, signedDualMatrix_apply_of_notMem hInt r₁ r₂.2, Matrix.one_apply]
  have hdvd : (signedDualMatrix hInt).minorGcd ∣ (1 : ℤ) := by
    simpa [hsub] using Matrix.minorGcd_dvd (signedDualMatrix hInt) emb
  exact Int.eq_one_of_dvd_one (Matrix.minorGcd_nonneg _) hdvd

/-- Type-level lattice basis characterization (`arXiv:2409.15227v1`, line 1146): the columns of
`(signedDualMatrix hInt)ᵀ` form a $\mathbb{Z}$-basis of $\ker(\mathbf{A}_\Gamma) \cap \mathbb{Z}^E$.
-/
theorem mem_ker_incidenceMatrix_iff_exists_signedDualMatrix_transpose {V E : Type*}
    [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E} [Fintype (Tᶜ : Set E)]
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hInt : IsIntegralBinet Γ τ T) (x : E → ℤ) :
    Γ.incidenceMatrix τ *ᵥ x = 0 ↔
      ∃ u : (Tᶜ : Set E) → ℤ, (signedDualMatrix hInt)ᵀ *ᵥ u = x := by
  classical
  let _ : Fintype T := Subtype.fintype _
  refine ⟨fun hx ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · let u : (Tᶜ : Set E) → ℤ := fun r ↦ x r.1
    let y : E → ℤ := x - (signedDualMatrix hInt)ᵀ *ᵥ u
    have hy_notMem : ∀ e ∉ T, y e = 0 := fun e he ↦ by
      simp [y, u, signedDualMatrix_transpose_mulVec_of_notMem hInt u he]
    have hy_ker : (Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℤ) *ᵥ y = 0 := by
      have h1 : Γ.incidenceMatrix τ *ᵥ y = 0 := by
        rw [Matrix.mulVec_sub, hx, Matrix.mulVec_mulVec,
          incidenceMatrix_mul_signedDualMatrix_transpose hInv hInt, Matrix.zero_mulVec, sub_zero]
      rwa [show (Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℤ) = Γ.incidenceMatrix τ by ext; simp]
    rw [mulVec_eq_basisIncidenceMatrix_of_compl_zero Γ τ T y hy_notMem] at hy_ker
    have hy_R : ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)) *ᵥ
        (fun t : T ↦ (y t.1 : ℝ)) =
        ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)) *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      ext v
      have hv := congrArg (Int.cast : ℤ → ℝ) (congrFun hy_ker v)
      simpa [Matrix.mulVec, dotProduct] using hv
    have hy_mem : ∀ t : T, y t.1 = 0 := fun t ↦ Int.cast_injective (α := ℝ)
      (by simpa using congrFun (hInv.mulVec_injective hy_R) t)
    refine ⟨u, funext fun e ↦ ?_⟩
    by_cases he : e ∈ T
    · exact (sub_eq_zero.mp (hy_mem ⟨e, he⟩)).symm
    · exact (sub_eq_zero.mp (hy_notMem e he)).symm
  · rw [← hu, Matrix.mulVec_mulVec, incidenceMatrix_mul_signedDualMatrix_transpose hInv hInt,
      Matrix.zero_mulVec]

/-- **Lattice Gale duality for Binet signed duals** (`arXiv:2409.15227v1`, line 1148):
under any vertex/edge/non-basis enumerations, `(signedDualMatrix hInt)ᵀ` is a lattice Gale dual
of `Γ.incidenceMatrix τ`. -/
theorem isLatticeGaleDual_signedDualMatrix_transpose {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hInt : IsIntegralBinet Γ τ T)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E))
    (eTc : (Tᶜ : Set E) ≃ Fin (Fintype.card E - Fintype.card V)) :
    IsLatticeGaleDual ((Γ.incidenceMatrix τ).submatrix eV.symm eE.symm)
      ((signedDualMatrix hInt)ᵀ.submatrix eE.symm eTc.symm) := by
  classical
  let _ : Fintype (Tᶜ : Set E) := Subtype.fintype _
  have hA'_mulVec (x' : Fin (Fintype.card E) → ℤ) :
      (Γ.incidenceMatrix τ).submatrix eV.symm eE.symm *ᵥ x' =
        (Γ.incidenceMatrix τ *ᵥ (x' ∘ eE)) ∘ eV.symm := by
    simpa using mulVec_submatrix_eq (Γ.incidenceMatrix τ) eV.symm eE.symm x'
  have hD'_mulVec (u' : Fin (Fintype.card E - Fintype.card V) → ℤ) :
      (signedDualMatrix hInt)ᵀ.submatrix eE.symm eTc.symm *ᵥ u' =
        ((signedDualMatrix hInt)ᵀ *ᵥ (u' ∘ eTc)) ∘ eE.symm := by
    simpa using mulVec_submatrix_eq (signedDualMatrix hInt)ᵀ eE.symm eTc.symm u'
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun x' ↦ ?_⟩
  · rw [hD'_mulVec, hD'_mulVec] at hu
    have hu_comp : u₁ ∘ eTc = u₂ ∘ eTc :=
      signedDualMatrix_transpose_mulVec_injective hInt
        (funext fun e ↦ by simpa using congrFun hu (eE e))
    ext k
    simpa using congrFun hu_comp (eTc.symm k)
  · rw [hA'_mulVec]
    have hzero : ((Γ.incidenceMatrix τ *ᵥ (x' ∘ eE)) ∘ eV.symm = 0) ↔
        Γ.incidenceMatrix τ *ᵥ (x' ∘ eE) = 0 :=
      ⟨fun h ↦ funext fun v ↦ by simpa using congrFun h (eV v), fun h ↦ by rw [h]; rfl⟩
    rw [hzero, mem_ker_incidenceMatrix_iff_exists_signedDualMatrix_transpose hInv hInt]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u ∘ eTc.symm, ?_⟩, fun ⟨u', hu'⟩ ↦ ⟨u' ∘ eTc, ?_⟩⟩
    · rw [hD'_mulVec, show (u ∘ eTc.symm) ∘ eTc = u from funext fun r ↦ by simp, hu]
      ext j; simp
    · rw [hD'_mulVec] at hu'
      ext e
      simpa using congrFun hu' (eE e)

/-- Canonical `Fintype.equivFin` specialization of `isLatticeGaleDual_signedDualMatrix_transpose`.
-/
theorem isLatticeGaleDual_signedDualMatrix_transpose_equivFin {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    {T : Set E} [Fintype (Tᶜ : Set E)] (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) :
    IsLatticeGaleDual
      ((Γ.incidenceMatrix τ).submatrix (Fintype.equivFin V).symm (Fintype.equivFin E).symm)
      ((signedDualMatrix hInt)ᵀ.submatrix (Fintype.equivFin E).symm
        (Fintype.equivFinOfCardEq hInv.card_compl_eq).symm) :=
  isLatticeGaleDual_signedDualMatrix_transpose hInv hInt (Fintype.equivFin V)
    (Fintype.equivFin E) (Fintype.equivFinOfCardEq hInv.card_compl_eq)

/-- Real rank of `signedDualMatrix hInt` equals `|E| - |V|` (`arXiv:2409.15227v1`, line 1142). -/
theorem signedDualMatrix_rank_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hInt : IsIntegralBinet Γ τ T) :
    ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)).rank = Fintype.card E - Fintype.card V := by
  classical
  let _ : Fintype (Tᶜ : Set E) := Subtype.fintype _
  have hD := isLatticeGaleDual_signedDualMatrix_transpose_equivFin hInv hInt
  have hrk := hD.rank_transpose_eq
  have hsub : (((signedDualMatrix hInt)ᵀ.submatrix (Fintype.equivFin E).symm
      (Fintype.equivFinOfCardEq hInv.card_compl_eq).symm)ᵀ.map (Int.cast : ℤ → ℝ)) =
      ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)).submatrix
        (Fintype.equivFinOfCardEq hInv.card_compl_eq).symm (Fintype.equivFin E).symm := by
    ext i j; rfl
  rwa [hsub, Matrix.rank_submatrix] at hrk

/-- Over $\mathbb{R}$, the column range of `(signedDualMatrix hInt)ᵀ` equals
$\ker(\mathbf{A}_\Gamma)$. -/
theorem ker_incidenceMatrix_map_eq_range_signedDualMatrix_transpose_map {V E : Type*}
    [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E} [Fintype (Tᶜ : Set E)]
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hInt : IsIntegralBinet Γ τ T) :
    LinearMap.ker ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin =
      LinearMap.range ((signedDualMatrix hInt)ᵀ.map (Int.cast : ℤ → ℝ)).mulVecLin := by
  let _ : Fintype V := Fintype.ofFinite V
  have hD := isLatticeGaleDual_signedDualMatrix_transpose_equivFin hInv hInt
  have hker := hD.ker_map_eq_range_map
  let eE := Fintype.equivFin E
  let eV := Fintype.equivFin V
  let eTc := Fintype.equivFinOfCardEq hInv.card_compl_eq
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
  have h1 : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 ↔
      (((Γ.incidenceMatrix τ).submatrix eV.symm eE.symm).map (Int.cast : ℤ → ℝ)) *ᵥ
        (x ∘ eE.symm) = 0 := by
    have hmap : ((Γ.incidenceMatrix τ).submatrix eV.symm eE.symm).map (Int.cast : ℤ → ℝ) =
        ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).submatrix eV.symm eE.symm := rfl
    rw [hmap, mulVec_submatrix_eq, eE.symm_symm,
      show (x ∘ eE.symm) ∘ eE = x from funext fun e ↦ by simp]
    exact ⟨fun hx ↦ by rw [hx]; rfl, fun hx ↦ funext fun v ↦ by simpa using congrFun hx (eV v)⟩
  rw [h1]
  have hmem : (((Γ.incidenceMatrix τ).submatrix eV.symm eE.symm).map (Int.cast : ℤ → ℝ)) *ᵥ
      (x ∘ eE.symm) = 0 ↔
      x ∘ eE.symm ∈ LinearMap.ker
        (((Γ.incidenceMatrix τ).submatrix eV.symm eE.symm).map (Int.cast : ℤ → ℝ)).mulVecLin :=
    Iff.rfl
  rw [hmem, hker, LinearMap.mem_range]
  have hmapD : ((signedDualMatrix hInt)ᵀ.submatrix eE.symm eTc.symm).map (Int.cast : ℤ → ℝ) =
      ((signedDualMatrix hInt)ᵀ.map (Int.cast : ℤ → ℝ)).submatrix eE.symm eTc.symm := rfl
  refine ⟨fun ⟨u', hu'⟩ ↦ ⟨u' ∘ eTc, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u ∘ eTc.symm, ?_⟩⟩
  · rw [Matrix.mulVecLin_apply, hmapD, mulVec_submatrix_eq, Equiv.symm_symm] at hu'
    ext e
    simpa [Function.comp_apply] using congrFun hu' (eE e)
  · rw [Matrix.mulVecLin_apply] at hu
    rw [Matrix.mulVecLin_apply, hmapD, mulVec_submatrix_eq, Equiv.symm_symm,
      show (u ∘ eTc.symm) ∘ eTc = u from funext fun r ↦ congrArg u (eTc.symm_apply_apply r), hu]

/-- Equivalence invariance of the Ehrhart lattice-point count of `signedTocyclotope hInt` under
coordinate reindexing to `Fin (Fintype.card E - Fintype.card V)`. -/
theorem ehrCount_signedTocyclotope_eq_ehrCount_submatrix {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) (eE : E ≃ Fin (Fintype.card E))
    (eTc : (Tᶜ : Set E) ≃ Fin (Fintype.card E - Fintype.card V)) (t : ℕ) :
    LatticePolytope.ehrCount (signedTocyclotope hInt) t =
      LatticePolytope.ehrCount
        (Matrix.zonotope (((signedDualMatrix hInt).submatrix eTc.symm eE.symm).map
          (Int.cast : ℤ → ℝ))) t := by
  let _ : Fintype (Tᶜ : Set E) := Fintype.ofFinite _
  rw [signedTocyclotope_eq_zonotope_signedDualMatrix hInt]
  have hsub : ((signedDualMatrix hInt).submatrix eTc.symm eE.symm).map (Int.cast : ℤ → ℝ) =
      ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)).submatrix eTc.symm eE.symm := rfl
  rw [hsub, zonotope_submatrix_equiv, eTc.symm_symm, LatticePolytope.ehrCount_reindexPolytope]

end LatticeGaleVerification

/-! ### 2. Signed Flow Space Bijection -/

section SignedFlowSpace

private lemma incidenceMatrix_mul_signedDualMatrix_transpose_real {V E : Type*} [Finite V]
    [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) :
    ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)) *
      ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ))ᵀ = 0 := by
  have h0 := congrArg (Matrix.map · (Int.castRingHom ℝ))
    (incidenceMatrix_mul_signedDualMatrix_transpose hInv hInt)
  have ht : (signedDualMatrix hInt)ᵀ.map (Int.castRingHom ℝ) =
      ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ))ᵀ := rfl
  rw [Matrix.map_mul, ht] at h0
  simpa using h0

private lemma ker_incidenceMatrix_eq_dual_mulVec {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [Fintype (Tᶜ : Set E)] (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) {x : E → ℝ}
    (hx : (Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ) *ᵥ x = 0) :
    ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ (fun r : (Tᶜ : Set E) ↦ x r.1) = x := by
  classical
  let _ : Fintype T := Subtype.fintype _
  let D_R : Matrix (Tᶜ : Set E) E ℝ := (signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)
  let u : (Tᶜ : Set E) → ℝ := fun r ↦ x r.1
  let y : E → ℝ := x - D_Rᵀ *ᵥ u
  have hy_notMem : ∀ e ∉ T, y e = 0 := fun e he ↦ by
    have hmul : (D_Rᵀ *ᵥ u) e = u ⟨e, he⟩ := by
      simp only [D_R, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        signedDualMatrix_apply_of_notMem hInt _ he, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [y, u, hmul]
  have hy_ker : (Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ) *ᵥ y = 0 := by
    rw [Matrix.mulVec_sub, hx, Matrix.mulVec_mulVec,
      incidenceMatrix_mul_signedDualMatrix_transpose_real hInv hInt, Matrix.zero_mulVec, sub_zero]
  rw [mulVec_eq_basisIncidenceMatrix_of_compl_zero Γ τ T y hy_notMem] at hy_ker
  have hy_mem : ∀ t : T, y t.1 = 0 := fun t ↦
    congrFun (hInv.mulVec_injective (hy_ker.trans (Matrix.mulVec_zero _).symm)) t
  ext e
  by_cases he : e ∈ T
  · exact (sub_eq_zero.mp (hy_mem ⟨e, he⟩)).symm
  · exact (sub_eq_zero.mp (hy_notMem e he)).symm

/-- Unconditional flow-space bijection: for any invertible basis submatrix `T` with integral
Binet matrix, `(signedDualMatrix hInt).map Int.cast` maps $\ker(\mathbf{A}_\Gamma) \subseteq
\mathbb{R}^E$ bijectively onto $\mathbb{R}^{E \setminus T}$. -/
theorem signedDualMatrix_bijOn_flowSpace {V E : Type*} [Finite V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hInt : IsIntegralBinet Γ τ T) :
    Set.BijOn ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)).mulVecLin
      (LinearMap.ker ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin) Set.univ := by
  classical
  let _ : Fintype (Tᶜ : Set E) := Subtype.fintype _
  let A_R : Matrix V E ℝ := (Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)
  let D_R : Matrix (Tᶜ : Set E) E ℝ := (signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)
  let φ : LinearMap.ker A_R.mulVecLin →ₗ[ℝ] ((Tᶜ : Set E) → ℝ) :=
    D_R.mulVecLin.comp (LinearMap.ker A_R.mulVecLin).subtype
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ hφx
    ext e
    have hx' := ker_incidenceMatrix_eq_dual_mulVec hInv hInt (LinearMap.mem_ker.mp hx)
    have hDx : D_R *ᵥ x = 0 := hφx
    have hdot : x ⬝ᵥ x = 0 := by
      calc x ⬝ᵥ x
          = x ⬝ᵥ (D_Rᵀ *ᵥ fun r ↦ x r.1) := by nth_rw 2 [← hx']
        _ = (D_R *ᵥ x) ⬝ᵥ fun r ↦ x r.1 := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = 0 := by rw [hDx, zero_dotProduct]
    have hsq : ∑ e' : E, (x e') ^ 2 = 0 := by simpa [dotProduct, sq] using hdot
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq e
      (Finset.mem_univ e))
  let ψ : ((Tᶜ : Set E) → ℝ) ≃ₗ[ℝ] LinearMap.ker A_R.mulVecLin :=
    { toFun := fun y ↦ ⟨D_Rᵀ *ᵥ y, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          incidenceMatrix_mul_signedDualMatrix_transpose_real hInv hInt, Matrix.zero_mulVec]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mulVec_smul _ _ _)
      invFun := fun x r ↦ x.1 r.1
      left_inv := fun y ↦ by
        ext r
        simp only [D_R, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
          signedDualMatrix_apply_of_notMem hInt _ r.2, Int.cast_ite, Int.cast_one, Int.cast_zero,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      right_inv := fun ⟨x, hx⟩ ↦
        Subtype.ext (ker_incidenceMatrix_eq_dual_mulVec hInv hInt (LinearMap.mem_ker.mp hx)) }
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ψ.symm.finrank_eq).mp hφ_inj⟩
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun x₁ hx₁ x₂ hx₂ heq ↦
    congrArg Subtype.val (hφ_bij.1 (a₁ := ⟨x₁, hx₁⟩) (a₂ := ⟨x₂, hx₂⟩) heq), fun y _ ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hφ_bij.2 y
  exact ⟨x, hx, rfl⟩

/-- Packaged $\mathbb{R}$-linear equivalence between the signed flow space
$\ker(\mathbf{A}_\Gamma)$ and $\mathbb{R}^{E \setminus T}$ induced by `signedDualMatrix hInt`. -/
noncomputable def signedFlowSpaceEquiv {V E : Type*} [Finite V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hInt : IsIntegralBinet Γ τ T) :
    LinearMap.ker ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin ≃ₗ[ℝ]
      ((Tᶜ : Set E) → ℝ) :=
  let φ : LinearMap.ker ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin →ₗ[ℝ]
      ((Tᶜ : Set E) → ℝ) :=
    ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)).mulVecLin.comp
      (LinearMap.ker ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin).subtype
  have hbij := signedDualMatrix_bijOn_flowSpace hInv hInt
  LinearEquiv.ofBijective φ
    ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ heq ↦ Subtype.ext (hbij.injOn hx hy heq),
      fun y ↦ by obtain ⟨x, hx, rfl⟩ := hbij.2.2 (Set.mem_univ y); exact ⟨⟨x, hx⟩, rfl⟩⟩

/-- Evaluation of `signedFlowSpaceEquiv` on an element of the flow space. -/
@[simp]
theorem signedFlowSpaceEquiv_apply {V E : Type*} [Finite V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hInt : IsIntegralBinet Γ τ T)
    (x : LinearMap.ker ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin) :
    signedFlowSpaceEquiv hInv hInt x =
      ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)) *ᵥ x.1 := by
  rfl

/-- Column `e` of `signedDualMatrix hInt` vanishes if and only if `e` is a coloop of
`Γ.signedMatroid`. -/
theorem signedDualMatrix_col_eq_zero_iff_isColoop {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) (e : E) :
    (signedDualMatrix hInt).col e = 0 ↔ Γ.signedMatroid.IsColoop e := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype E
  let A_R : Matrix V E ℝ := (Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)
  let B_R : Matrix V T ℝ := (basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)
  have hcol_BA : ∀ t : T, B_R.col t = A_R.col t.1 := fun t ↦ by ext v; simp [A_R, B_R]
  have hcol_R : ∀ r : (Tᶜ : Set E),
      A_R.col r.1 = ∑ t : T, (intBinetMatrix hInt t r : ℝ) • B_R.col t := fun r ↦ by
    ext v
    have hmul := congrArg (Int.cast : ℤ → ℝ)
      (congrFun (congrFun (basisIncidenceMatrix_mul_intBinetMatrix hInv hInt) v) r)
    simpa [A_R, B_R, Matrix.mul_apply, Finset.sum_apply, mul_comm] using hmul.symm
  constructor
  · intro he0
    have heT : e ∈ T := by
      by_contra hnot
      have h1 := signedDualMatrix_apply_of_notMem hInt ⟨e, hnot⟩ hnot
      have h0 : signedDualMatrix hInt ⟨e, hnot⟩ e = 0 := congrFun he0 ⟨e, hnot⟩
      rw [h1] at h0; simp at h0
    have hzero : ∀ r : (Tᶜ : Set E), intBinetMatrix hInt ⟨e, heT⟩ r = 0 := fun r ↦ by
      have h1 := signedDualMatrix_apply_of_mem hInt r heT
      have h0 : signedDualMatrix hInt r e = 0 := congrFun he0 r
      rw [h1] at h0; exact neg_eq_zero.mp h0
    by_contra hnc
    have hcl := (Matroid.isColoop_iff_sdiff_closure).not.mp hnc
    push Not at hcl
    rw [signedMatroid_eq_vectorMatroid_real Γ τ] at hcl
    have he_mem : e ∈ (Matroid.vectorMatroid ℝ A_R.col Set.univ).closure
        ((Matroid.vectorMatroid ℝ A_R.col Set.univ).E \ {e}) := by
      rw [hcl]; exact Set.mem_univ e
    rw [Matroid.vectorMatroid_ground, Matroid.vectorMatroid_closure_eq, Set.inter_univ] at he_mem
    have hspan_le : Submodule.span ℝ (A_R.col '' (Set.univ \ {e})) ≤
        Submodule.span ℝ (B_R.col '' ({⟨e, heT⟩}ᶜ : Set T)) := by
      rw [Submodule.span_le]
      rintro _ ⟨c, ⟨_, hc_ne⟩, rfl⟩
      by_cases hcT : c ∈ T
      · rw [← hcol_BA ⟨c, hcT⟩]
        exact Submodule.subset_span ⟨⟨c, hcT⟩, fun h ↦ hc_ne (congrArg Subtype.val h), rfl⟩
      · rw [show A_R.col c = A_R.col (⟨c, hcT⟩ : (Tᶜ : Set E)).1 from rfl, hcol_R]
        refine Submodule.sum_mem _ fun t _ ↦ ?_
        by_cases ht : t = ⟨e, heT⟩
        · simp [ht, hzero ⟨c, hcT⟩]
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
    have hmem_B : B_R.col ⟨e, heT⟩ ∈ Submodule.span ℝ (B_R.col '' ({⟨e, heT⟩}ᶜ : Set T)) := by
      rw [hcol_BA]; exact hspan_le he_mem.2
    exact hInv.linearIndependent_col.notMem_span ⟨e, heT⟩ hmem_B
  · intro he_col
    have hBaseT : Γ.signedMatroid.IsBase T :=
      (isInvertibleBasisSubmatrix_iff_isBase Γ τ hInv.incidenceMatrix_rank_eq T).mp hInv
    have heT : e ∈ T := he_col.mem_of_isBase hBaseT
    ext r
    rw [Matrix.col_apply, Pi.zero_apply, signedDualMatrix_apply_of_mem hInt r heT, neg_eq_zero]
    by_contra hnz
    let T' : Set E := insert r.1 (T \ {e})
    let _ : Fintype T' := Subtype.fintype _
    have her : e ≠ r.1 := fun h ↦ r.2 (h ▸ heT)
    let σ : T ≃ T' :=
      { toFun := fun t ↦ if h : t.1 = e then ⟨r.1, Set.mem_insert r.1 _⟩
          else ⟨t.1, Set.mem_insert_of_mem _ ⟨t.2, h⟩⟩
        invFun := fun t' ↦ if h : t'.1 = r.1 then ⟨e, heT⟩
          else ⟨t'.1, t'.2.elim (fun hr ↦ absurd hr h) And.left⟩
        left_inv := fun t ↦ Subtype.ext (by
          dsimp only
          by_cases h1 : t.1 = e
          · simp [h1]
          · have h2 : t.1 ≠ r.1 := fun h ↦ r.2 (h ▸ t.2); simp [h1, h2])
        right_inv := fun t' ↦ Subtype.ext (by
          dsimp only
          by_cases h1 : t'.1 = r.1
          · simp [h1]
          · have h2 : t'.1 ≠ e := t'.2.elim (fun hr ↦ absurd hr h1) And.right
            simp [h1, h2]) }
    have hcard' : Fintype.card T' = Fintype.card V :=
      (Fintype.card_congr σ).symm.trans hInv.card_eq
    let B'_R : Matrix V T' ℝ := (basisIncidenceMatrix Γ τ T').map (Int.cast : ℤ → ℝ)
    have hli' : LinearIndependent ℝ B'_R.col := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      let x : E → ℝ := fun c ↦ if hc : c ∈ T' then a ⟨c, hc⟩ else 0
      have hx_ker : A_R *ᵥ x = 0 := by
        ext v
        have hv := congrFun ha v
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
        rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← hv]
        refine ((Finset.sum_bij (g := fun c ↦ A_R v c * x c)
          (fun t' _ ↦ t'.1) (fun t' _ ↦ Set.mem_toFinset.mpr t'.2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun c hc ↦ ⟨⟨c, Set.mem_toFinset.mp hc⟩, Finset.mem_univ _, rfl⟩)
          (fun t' _ ↦ ?_)).trans
          (Finset.sum_subset (Finset.subset_univ T'.toFinset) fun c _ hc ↦ ?_)).symm
        · simp [x, t'.2, B'_R, A_R, mul_comm]
        · simp [x, show c ∉ T' by simpa using hc]
      have hx_dual := ker_incidenceMatrix_eq_dual_mulVec hInv hInt hx_ker
      have hx_single : ∀ c : E, x c = (signedDualMatrix hInt r c : ℝ) * x r.1 := fun c ↦ by
        have hc := congrFun hx_dual c
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply] at hc
        rw [← hc, Fintype.sum_eq_single r]
        intro r' hr'
        have hr'_not : r'.1 ∉ T' :=
          fun h ↦ h.elim (fun heq ↦ hr' (Subtype.ext heq)) (fun hT ↦ r'.2 hT.1)
        simp [x, hr'_not]
      have he_not : e ∉ T' := fun h ↦ h.elim her (fun hne ↦ hne.2 rfl)
      have hxr0 : x r.1 = 0 := by
        have hxe := hx_single e
        simp only [x, he_not, ↓reduceDIte] at hxe
        rw [signedDualMatrix_apply_of_mem hInt r heT, Int.cast_neg, neg_mul,
          zero_eq_neg, mul_eq_zero, Int.cast_eq_zero] at hxe
        exact hxe.resolve_left hnz
      intro t'
      have ht' := hx_single t'.1
      rw [hxr0, mul_zero] at ht'
      simpa [x, t'.2] using ht'
    have hInv' : IsInvertibleBasisSubmatrix Γ τ T' :=
      (isInvertibleBasisSubmatrix_iff Γ τ T').mpr ⟨hcard', hli'⟩
    have hBase' : Γ.signedMatroid.IsBase T' :=
      (isInvertibleBasisSubmatrix_iff_isBase Γ τ hInv.incidenceMatrix_rank_eq T').mp hInv'
    rcases he_col.mem_of_isBase hBase' with h1 | ⟨_, h2⟩
    · exact her h1
    · exact h2 rfl

/-- If `e` is not a coloop of `Γ.signedMatroid`, column `e` of `signedDualMatrix hInt` is nonzero.
-/
theorem signedDualMatrix_col_ne_zero_of_not_isColoop {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) (e : E) (hnc : ¬ Γ.signedMatroid.IsColoop e) :
    (signedDualMatrix hInt).col e ≠ 0 :=
  (signedDualMatrix_col_eq_zero_iff_isColoop Γ τ hInv hInt e).not.mpr hnc

/-- **Signed Flow Space Bijection** (`\label{lem:signed_flow_space}`, `arXiv:2409.15227v1`,
lines 1161–1166): for a coloop-free signed bidirected graph `Γ`, `(signedDualMatrix hInt).map
Int.cast` maps the flow space $\ker(\mathbf{A}_\Gamma)$ bijectively onto $\mathbb{R}^{E \setminus
T}$ and every column of `signedDualMatrix hInt` is nonzero. -/
theorem signedDualMatrix_bijOn_flowSpace_of_no_coloops {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) {T : Set E} (hInv : IsInvertibleBasisSubmatrix Γ τ T)
    (hInt : IsIntegralBinet Γ τ T) (hcoloop : ∀ e : E, ¬ Γ.signedMatroid.IsColoop e) :
    Set.BijOn ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)).mulVecLin
        (LinearMap.ker ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin) Set.univ ∧
      ∀ e : E, (signedDualMatrix hInt).col e ≠ 0 :=
  ⟨signedDualMatrix_bijOn_flowSpace hInv hInt,
    fun e ↦ signedDualMatrix_col_ne_zero_of_not_isColoop Γ τ hInv hInt e (hcoloop e)⟩

end SignedFlowSpace

/-! ### 3. Connected-Component Decomposition and Ehrhart Products -/

section ConnectedComponentProducts

private lemma incidenceCol_induceComponent {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (K : Γ.toLinkGraph.ConnectedComponent)
    (τ : E → Bool) (e : Γ.compEdges K) (x : V(K.1)) :
    (Γ.induceComponent K).incidenceCol (fun f ↦ τ f.1) e x = Γ.incidenceCol τ e.1 x.1 := by
  have hed : (Γ.induceComponent K).edge e =
      match h : Γ.edge e.1 with
      | .posLink u v => .posLink ⟨u, e.2 u (by rw [h]; exact Or.inl rfl)⟩
          ⟨v, e.2 v (by rw [h]; exact Or.inr rfl)⟩
      | .negLink u v => .negLink ⟨u, e.2 u (by rw [h]; exact Or.inl rfl)⟩
          ⟨v, e.2 v (by rw [h]; exact Or.inr rfl)⟩
      | .negLoop v => .negLoop ⟨v, e.2 v (by rw [h]; rfl)⟩
      | .halfedge v => .halfedge ⟨v, e.2 v (by rw [h]; rfl)⟩ := rfl
  split at hed <;> rename_i h
  · rw [(Γ.induceComponent K).incidenceCol_posLink _ hed, Γ.incidenceCol_posLink _ h]
    simp [Subtype.ext_iff]
  · rw [(Γ.induceComponent K).incidenceCol_negLink _ hed, Γ.incidenceCol_negLink _ h]
    simp [Subtype.ext_iff]
  · rw [(Γ.induceComponent K).incidenceCol_negLoop _ hed, Γ.incidenceCol_negLoop _ h]
    simp [Subtype.ext_iff]
  · rw [(Γ.induceComponent K).incidenceCol_halfedge _ hed, Γ.incidenceCol_halfedge _ h]
    simp [Subtype.ext_iff]

/-- Off-diagonal component blocks of `Γ.incidenceMatrix τ` vanish. -/
theorem incidenceMatrix_submatrix_compSigmaEquiv_of_ne {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool)
    {K₁ K₂ : Γ.toLinkGraph.ConnectedComponent} (hne : K₁ ≠ K₂)
    (v : V(K₁.1)) (e : Γ.compEdges K₂) :
    (Γ.incidenceMatrix τ).submatrix Γ.compVertexSigmaEquiv Γ.compEdgeSigmaEquiv
      ⟨K₁, v⟩ ⟨K₂, e⟩ = 0 := by
  change Γ.incidenceCol τ e.1 v.1 = 0
  refine Γ.incidenceCol_eq_zero_of_not_isIncident τ fun hinc ↦ hne ?_
  exact Graph.ConnectedComponent.eq_of_mem_of_mem v.2 (e.2 v.1 hinc)

/-- Diagonal component block `K` of `Γ.incidenceMatrix τ` equals the incidence matrix of
`Γ.induceComponent K`. -/
theorem incidenceMatrix_submatrix_compSigmaEquiv_diag {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (K : Γ.toLinkGraph.ConnectedComponent) :
    ((Γ.incidenceMatrix τ).submatrix Γ.compVertexSigmaEquiv Γ.compEdgeSigmaEquiv).submatrix
        (Sigma.mk K) (Sigma.mk K) =
      (Γ.induceComponent K).incidenceMatrix (fun e ↦ τ e.1) := by
  ext v e
  exact (incidenceCol_induceComponent Γ K τ e v).symm

/-- Indexed `Sigma`-block decomposition of `Matrix.zonotope` into `LatticePolytope.piPolytope`. -/
theorem zonotope_sigma_block {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Fintype (β i)]
    (M : Matrix (Σ i, α i) (Σ i, β i) ℝ)
    (hblock : ∀ ⦃i j : ι⦄ (a : α i) (b : β j), i ≠ j → M ⟨i, a⟩ ⟨j, b⟩ = 0) :
    M.zonotope =
      LatticePolytope.piPolytope (fun i ↦ (M.submatrix (Sigma.mk i) (Sigma.mk i)).zonotope) := by
  classical
  ext x
  rw [Matrix.mem_zonotope_iff, LatticePolytope.mem_piPolytope]
  simp_rw [Matrix.mem_zonotope_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    refine ⟨fun b ↦ c ⟨i, b⟩, fun b ↦ hc ⟨i, b⟩, ?_⟩
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, ← Finset.univ_sigma_univ,
      Finset.sum_sigma]
    rw [Fintype.sum_eq_single i]
    intro j hj
    exact Finset.sum_eq_zero fun b _ ↦ by rw [hblock a b hj.symm, zero_mul]
  · intro hx
    choose c hc hmul using hx
    refine ⟨fun p ↦ c p.1 p.2, fun ⟨i, b⟩ ↦ hc i b, ?_⟩
    ext ⟨i, a⟩
    simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Fintype.sum_eq_single i]
    · simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using congrFun (hmul i) a
    · intro j hj
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hblock a b hj.symm, zero_mul]

/-- Indexed `Sigma`-block multiplicativity of `LatticePolytope.ehrCount` for matrix zonotopes. -/
theorem ehrCount_zonotope_sigma_block {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Finite (α i)] [∀ i, Fintype (β i)]
    (M : Matrix (Σ i, α i) (Σ i, β i) ℝ)
    (hblock : ∀ ⦃i j : ι⦄ (a : α i) (b : β j), i ≠ j → M ⟨i, a⟩ ⟨j, b⟩ = 0) (t : ℕ) :
    LatticePolytope.ehrCount M.zonotope t =
      ∏ i : ι, LatticePolytope.ehrCount (M.submatrix (Sigma.mk i) (Sigma.mk i)).zonotope t := by
  rw [zonotope_sigma_block M hblock]
  exact LatticePolytope.ehrCount_piPolytope (fun i ↦ Matrix.isBounded_zonotope _) t

private lemma zonotope_map_intCast_block {α β ι : Type*} {γ δ : ι → Type*}
    [Fintype β] [Finite ι] [∀ i, Fintype (δ i)]
    (A : Matrix α β ℤ) (e₁ : (Σ i, γ i) ≃ α) (e₂ : (Σ i, δ i) ≃ β)
    (B : ∀ i, Matrix (γ i) (δ i) ℤ)
    (hoff : ∀ ⦃i j : ι⦄ (c : γ i) (d : δ j), i ≠ j → A.submatrix e₁ e₂ ⟨i, c⟩ ⟨j, d⟩ = 0)
    (hdiag : ∀ i : ι, (A.submatrix e₁ e₂).submatrix (Sigma.mk i) (Sigma.mk i) = B i) :
    (A.map (Int.cast : ℤ → ℝ)).zonotope =
      LatticePolytope.reindexPolytope e₁
        (LatticePolytope.piPolytope fun i ↦ ((B i).map (Int.cast : ℤ → ℝ)).zonotope) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let A_R : Matrix α β ℝ := A.map (Int.cast : ℤ → ℝ)
  let M : Matrix (Σ i, γ i) (Σ i, δ i) ℝ := A_R.submatrix e₁ e₂
  have hreidx : A_R.zonotope = LatticePolytope.reindexPolytope e₁ M.zonotope := by
    rw [zonotope_submatrix_equiv A_R e₁ e₂]; ext x; simp [Function.comp_def]
  have hblock : ∀ ⦃i j : ι⦄ (c : γ i) (d : δ j), i ≠ j → M ⟨i, c⟩ ⟨j, d⟩ = 0 :=
    fun i j c d hne ↦ by simpa [M, A_R] using congrArg (Int.cast : ℤ → ℝ) (hoff c d hne)
  rw [hreidx, zonotope_sigma_block M hblock]
  refine congrArg (LatticePolytope.reindexPolytope e₁)
    (congrArg LatticePolytope.piPolytope (funext fun i ↦ ?_))
  have hd : M.submatrix (Sigma.mk i) (Sigma.mk i) = (B i).map (Int.cast : ℤ → ℝ) := by
    ext c d
    simpa [M, A_R] using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (hdiag i) c) d)
  rw [hd]

/-- Cartesian product decomposition of the signed acyclotope across connected components
(`arXiv:2409.15227v1`, Remark `\label{wlogproducts}`, line 1275). -/
theorem acyc_zonotope_eq_reindex_piPolytope {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) (τ : E → Bool)
    [∀ K : Γ.toLinkGraph.ConnectedComponent, Fintype (Γ.compEdges K)] :
    Matrix.zonotope ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)) =
      LatticePolytope.reindexPolytope Γ.compVertexSigmaEquiv
        (LatticePolytope.piPolytope fun K : Γ.toLinkGraph.ConnectedComponent ↦
          Matrix.zonotope
            (((Γ.induceComponent K).incidenceMatrix (fun e ↦ τ e.1)).map (Int.cast : ℤ → ℝ))) := by
  classical
  let _ : Fintype Γ.toLinkGraph.ConnectedComponent := Fintype.ofFinite _
  exact zonotope_map_intCast_block (Γ.incidenceMatrix τ) Γ.compVertexSigmaEquiv
    Γ.compEdgeSigmaEquiv (fun K ↦ (Γ.induceComponent K).incidenceMatrix (fun e ↦ τ e.1))
    (fun _ _ c d hne ↦ incidenceMatrix_submatrix_compSigmaEquiv_of_ne Γ τ hne c d)
    (incidenceMatrix_submatrix_compSigmaEquiv_diag Γ τ)

/-- Ehrhart polynomial product formula for the signed acyclotope across connected components
(`arXiv:2409.15227v1`, Remark `\label{wlogproducts}`, line 1279). -/
theorem ehrCount_acyc_eq_prod_components {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) (τ : E → Bool)
    [Fintype Γ.toLinkGraph.ConnectedComponent]
    [∀ K : Γ.toLinkGraph.ConnectedComponent, Fintype (Γ.compEdges K)] (t : ℕ) :
    LatticePolytope.ehrCount
        (Matrix.zonotope ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ))) t =
      ∏ K : Γ.toLinkGraph.ConnectedComponent,
        LatticePolytope.ehrCount
          (Matrix.zonotope
            (((Γ.induceComponent K).incidenceMatrix (fun e ↦ τ e.1)).map
              (Int.cast : ℤ → ℝ))) t := by
  rw [acyc_zonotope_eq_reindex_piPolytope Γ τ, LatticePolytope.ehrCount_reindexPolytope]
  exact LatticePolytope.ehrCount_piPolytope (fun _ ↦ Matrix.isBounded_zonotope _) t

private lemma sigma_dual {ι : Type*} {α : ι → Type*} (M : (i : ι) → Matroid (α i)) :
    (Matroid.sigma M)✶ = Matroid.sigma (fun i ↦ (M i)✶) := by
  refine Matroid.ext_isBase (by simp) fun B hBE ↦ ?_
  have hBE' : B ⊆ Set.univ.sigma fun i ↦ (M i).E := by simpa using hBE
  rw [Matroid.dual_isBase_iff (Matroid.sigma_ground_eq.symm ▸ hBE'), Matroid.sigma_ground_eq,
    Matroid.sigma_isBase_iff, Matroid.sigma_isBase_iff]
  refine forall_congr' fun i ↦ ?_
  have hpre : (Sigma.mk i : α i → Σ j, α j) ⁻¹' ((Set.univ.sigma fun j ↦ (M j).E) \ B) =
      (M i).E \ ((Sigma.mk i : α i → Σ j, α j) ⁻¹' B) := by ext x; simp
  have hsub : (Sigma.mk i : α i → Σ j, α j) ⁻¹' B ⊆ (M i).E := fun x hx ↦ by
    simpa using hBE' hx
  rw [hpre, ← Matroid.dual_isBase_iff hsub]

private lemma disjointSigma_dual {ι α : Type*} (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M hdisj)✶ =
      Matroid.disjointSigma (fun i ↦ (M i)✶) (by simpa only [Matroid.dual_ground] using hdisj) := by
  refine Matroid.ext_isBase (by simp) fun B hBE ↦ ?_
  have hBE' : B ⊆ ⋃ i, (M i).E := by
    simpa only [Matroid.dual_ground, Matroid.disjointSigma_ground_eq] using hBE
  rw [Matroid.dual_isBase_iff (Matroid.disjointSigma_ground_eq.symm ▸ hBE'),
    Matroid.disjointSigma_ground_eq, Matroid.disjointSigma_isBase_iff,
    Matroid.disjointSigma_isBase_iff]
  simp only [Matroid.dual_ground, and_iff_left sdiff_subset, and_iff_left hBE']
  refine forall_congr' fun i ↦ ?_
  have hsdiff : ((⋃ j, (M j).E) \ B) ∩ (M i).E = (M i).E \ (B ∩ (M i).E) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion]
    exact ⟨fun ⟨⟨_, hxB⟩, hxi⟩ ↦ ⟨hxi, fun h ↦ hxB h.1⟩,
      fun ⟨hxi, hnot⟩ ↦ ⟨⟨⟨i, hxi⟩, fun hxB ↦ hnot ⟨hxB, hxi⟩⟩, hxi⟩⟩
  rw [hsdiff, ← Matroid.dual_isBase_iff inter_subset_right]

private lemma mem_compEdges_of_isIncident {V E : Type*} (Γ : SignedBidirectedGraph V E)
    {K : Γ.toLinkGraph.ConnectedComponent} {v : V} (hv : v ∈ V(K.1))
    {e : E} (hinc : (Γ.edge e).IsIncident v) : e ∈ Γ.compEdges K := by
  have hex : e ∈ ⋃ K', Γ.compEdges K' := by rw [Γ.iUnion_compEdges]; trivial
  rcases Set.mem_iUnion.mp hex with ⟨K', heK'⟩
  rw [Γ.compEdges_def] at heK'
  rwa [← Graph.ConnectedComponent.eq_of_mem_of_mem ((Set.mem_ofPred.mp heK') v hinc) hv]

private lemma preimage_compEdgeSigmaEquiv {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) (I : Set E) :
    (fun e : Γ.compEdges K ↦ (⟨K, e⟩ : Σ K', Γ.compEdges K')) ⁻¹'
      (Γ.compEdgeSigmaEquiv.symm '' I) = {e : Γ.compEdges K | e.1 ∈ I} := by
  ext e
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hxI, hx_eq⟩ ↦ ?_, fun heI ↦ ⟨e.1, heI, ?_⟩⟩
  · have hx1 : x = e.1 :=
      (Γ.compEdgeSigmaEquiv.apply_symm_apply x).symm.trans (congrArg Γ.compEdgeSigmaEquiv hx_eq)
    rwa [← hx1]
  · apply Γ.compEdgeSigmaEquiv.injective
    rw [Γ.compEdgeSigmaEquiv.apply_symm_apply]
    rfl

private lemma signedMatroid_ground_eq_univ {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) : Γ.signedMatroid.E = Set.univ :=
  rfl

/-- Exact transport of `Γ.signedMatroid` as the `Matroid.sigma` direct sum of component signed
matroids along `Γ.compEdgeSigmaEquiv`. -/
theorem signedMatroid_eq_mapEquiv_sigma {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) :
    Γ.signedMatroid =
      (Matroid.sigma fun K : Γ.toLinkGraph.ConnectedComponent ↦
        (Γ.induceComponent K).signedMatroid).mapEquiv Γ.compEdgeSigmaEquiv := by
  classical
  have hE : Γ.signedMatroid.E =
      ((Matroid.sigma fun K : Γ.toLinkGraph.ConnectedComponent ↦
        (Γ.induceComponent K).signedMatroid).mapEquiv Γ.compEdgeSigmaEquiv).E := by
    ext e
    simp only [signedMatroid_ground_eq_univ, Set.mem_univ, Matroid.mapEquiv_ground_eq,
      Matroid.sigma_ground_eq, true_iff]
    exact ⟨Γ.compEdgeSigmaEquiv.symm e, by simp, Γ.compEdgeSigmaEquiv.apply_symm_apply e⟩
  refine Matroid.ext_indep hE fun I _ ↦ ?_
  rw [Matroid.mapEquiv_indep_iff, Matroid.sigma_indep_iff]
  change (Matroid.vectorMatroid ℚ
      (fun e v ↦ (Γ.incidenceCol (fun _ ↦ true) e v : ℚ)) Set.univ).Indep I ↔
    ∀ K : Γ.toLinkGraph.ConnectedComponent,
      (Matroid.vectorMatroid ℚ
        (fun e v ↦ ((Γ.induceComponent K).incidenceCol (fun _ ↦ true) e v : ℚ)) Set.univ).Indep
        ((fun e : Γ.compEdges K ↦ (⟨K, e⟩ : Σ K', Γ.compEdges K')) ⁻¹'
          (Γ.compEdgeSigmaEquiv.symm '' I))
  rw [Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ I)]
  simp_rw [preimage_compEdgeSigmaEquiv, Matroid.vectorMatroid_indep_iff,
    and_iff_right (Set.subset_univ _)]
  constructor
  · intro hli K
    rw [linearIndependent_iff'] at hli ⊢
    intro s c hc e₀ he₀
    let f : {e : Γ.compEdges K | e.1 ∈ I} → I := fun e ↦ ⟨e.1.1, e.2⟩
    have hf_inj : Function.Injective f :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : I ↦ x.1) h))
    let c' : I → ℚ := fun x ↦ if hx : ∃ e, f e = x then c hx.choose else 0
    have hc'_f : ∀ e, c' (f e) = c e := fun e ↦ by
      have hex : ∃ e', f e' = f e := ⟨e, rfl⟩
      simp only [c', hex, ↓reduceDIte]
      exact congrArg c (hf_inj hex.choose_spec)
    have hsum' : ∑ x ∈ s.image f,
        c' x • (fun v : V ↦ (Γ.incidenceCol (fun _ ↦ true) x.1 v : ℚ)) = 0 := by
      rw [Finset.sum_image hf_inj.injOn]
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc'_f]
      by_cases hv : v ∈ V(K.1)
      · have hv_sum := congrFun hc ⟨v, hv⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv_sum
        refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans hv_sum
        rw [incidenceCol_induceComponent Γ K (fun _ ↦ true) e.1 ⟨v, hv⟩]
      · refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [Γ.incidenceCol_eq_zero_of_not_isIncident _ fun hinc ↦ hv (e.1.2 v hinc)]
        simp
    have hres := hli (s.image f) c' hsum' (f e₀) (Finset.mem_image_of_mem f he₀)
    rwa [hc'_f] at hres
  · intro hliK
    rw [linearIndependent_iff']
    intro s c hc x₀ hx₀
    rcases hp₀ : Γ.compEdgeSigmaEquiv.symm x₀.1 with ⟨K₀, e₀'⟩
    have hx₀_mem : x₀.1 ∈ Γ.compEdges K₀ := by
      have hp : e₀'.1 = x₀.1 :=
        (congrArg Γ.compEdgeSigmaEquiv hp₀).symm.trans (Γ.compEdgeSigmaEquiv.apply_symm_apply x₀.1)
      exact hp ▸ e₀'.2
    let e₀ : {e : Γ.compEdges K₀ | e.1 ∈ I} := ⟨⟨x₀.1, hx₀_mem⟩, x₀.2⟩
    let tSet (x : I) : Finset {e : Γ.compEdges K₀ | e.1 ∈ I} :=
      if hx : x.1 ∈ Γ.compEdges K₀ then {⟨⟨x.1, hx⟩, x.2⟩} else ∅
    let s₀ : Finset {e : Γ.compEdges K₀ | e.1 ∈ I} := s.biUnion tSet
    let c₀ : {e : Γ.compEdges K₀ | e.1 ∈ I} → ℚ := fun e ↦ c ⟨e.1.1, e.2⟩
    have hdisj : Set.PairwiseDisjoint (s : Set I) tSet := by
      intro x _ y _ hxy
      change Disjoint (tSet x) (tSet y)
      dsimp only [tSet]
      split_ifs with hx hy
      · rw [Finset.disjoint_singleton]
        intro h
        exact hxy (Subtype.ext (congrArg (fun z : {e : Γ.compEdges K₀ | e.1 ∈ I} ↦ z.1.1) h))
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    have hsum₀ : ∑ e ∈ s₀,
        c₀ e • (fun v : V(K₀.1) ↦ ((Γ.induceComponent K₀).incidenceCol (fun _ ↦ true) e.1 v : ℚ)) =
        0 := by
      ext v
      have hv_sum := congrFun hc v.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, s₀] at hv_sum ⊢
      rw [Finset.sum_biUnion hdisj]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hv_sum
      dsimp only [tSet]
      split_ifs with hx
      · simp [c₀, incidenceCol_induceComponent Γ K₀ (fun _ ↦ true) ⟨x.1, hx⟩ v]
      · have h0 : Γ.incidenceCol (fun _ ↦ true) x.1 v.1 = 0 :=
          Γ.incidenceCol_eq_zero_of_not_isIncident _ fun hinc ↦
            hx (mem_compEdges_of_isIncident Γ v.2 hinc)
        simp [h0]
    have he₀_mem : e₀ ∈ s₀ := by
      refine Finset.mem_biUnion.mpr ⟨x₀, hx₀, ?_⟩
      dsimp only [tSet]
      split_ifs
      exact Finset.mem_singleton_self e₀
    exact linearIndependent_iff'.mp (hliK K₀) s₀ c₀ hsum₀ e₀ he₀_mem

/-- Bundled matroid isomorphism between `Γ.signedMatroid` and the `Matroid.sigma` direct sum of
its connected-component signed matroids (`arXiv:2409.15227v1`, Remark `\label{wlogproducts}`,
line 1284). -/
noncomputable def signedMatroid_iso_sigma {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) :
    Γ.signedMatroid.Iso
      (Matroid.sigma fun K : Γ.toLinkGraph.ConnectedComponent ↦
        (Γ.induceComponent K).signedMatroid) :=
  (Matroid.Iso.ofEquiv (signedMatroid_eq_mapEquiv_sigma Γ).symm).symm

/-- Bundled matroid isomorphism between `(Γ.signedMatroid)✶` and the `Matroid.sigma` direct sum
of the dual component signed matroids (`arXiv:2409.15227v1`, Remark `\label{wlogproducts}`,
line 1288). -/
noncomputable def signedMatroid_dual_iso_sigma {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) :
    (Γ.signedMatroid)✶.Iso
      (Matroid.sigma fun K : Γ.toLinkGraph.ConnectedComponent ↦
        (Γ.induceComponent K).signedMatroid✶) :=
  (sigma_dual fun K : Γ.toLinkGraph.ConnectedComponent ↦
    (Γ.induceComponent K).signedMatroid) ▸ (signedMatroid_iso_sigma Γ).dual

/-- Component signed graphic matroid embedded into the ambient edge type `E`. -/
noncomputable def compSignedMatroid {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) : Matroid E :=
  (Γ.induceComponent K).signedMatroid.mapEmbedding ⟨Subtype.val, Subtype.val_injective⟩

/-- Ground set of `compSignedMatroid Γ K` is `Γ.compEdges K`. -/
@[simp]
theorem compSignedMatroid_ground {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) :
    (compSignedMatroid Γ K).E = Γ.compEdges K := by
  rw [compSignedMatroid, Matroid.mapEmbedding_ground_eq, signedMatroid_ground_eq_univ,
    Set.image_univ]
  ext x; simp

/-- Pairwise disjointness of the ground sets of `compSignedMatroid Γ`. -/
theorem compSignedMatroid_pairwise_disjoint {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) :
    Pairwise
      (Disjoint on fun K : Γ.toLinkGraph.ConnectedComponent ↦ (compSignedMatroid Γ K).E) := by
  intro K₁ K₂ hne
  simp only [Function.onFun, compSignedMatroid_ground]
  exact Γ.compEdges_disjoint hne

/-- Direct-sum decomposition of `Γ.signedMatroid` on `Matroid E` via `Matroid.disjointSigma`
(`arXiv:2409.15227v1`, Remark `\label{wlogproducts}`, line 1284). -/
theorem signedMatroid_eq_disjointSigma {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) :
    Γ.signedMatroid =
      Matroid.disjointSigma (compSignedMatroid Γ) (compSignedMatroid_pairwise_disjoint Γ) := by
  have hE : Γ.signedMatroid.E =
      (Matroid.disjointSigma (compSignedMatroid Γ) (compSignedMatroid_pairwise_disjoint Γ)).E := by
    rw [Matroid.disjointSigma_ground_eq, signedMatroid_ground_eq_univ]
    simp
  refine Matroid.ext_indep hE fun I _ ↦ ?_
  rw [signedMatroid_eq_mapEquiv_sigma Γ, Matroid.mapEquiv_indep_iff, Matroid.sigma_indep_iff,
    Matroid.disjointSigma_indep_iff]
  simp only [compSignedMatroid_ground, Γ.iUnion_compEdges, Set.subset_univ, and_true]
  refine forall_congr' fun K ↦ ?_
  simp only [compSignedMatroid, Matroid.mapEmbedding_indep_iff]
  let emb : Γ.compEdges K ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : I ∩ Γ.compEdges K ⊆ Set.range emb := fun x ⟨_, hxK⟩ ↦ ⟨⟨x, hxK⟩, rfl⟩
  have hpre_val : emb ⁻¹' (I ∩ Γ.compEdges K) = {e : Γ.compEdges K | e.1 ∈ I} := by
    ext e; simp [emb]
  change _ ↔ (Γ.induceComponent K).signedMatroid.Indep (emb ⁻¹' (I ∩ Γ.compEdges K)) ∧
    I ∩ Γ.compEdges K ⊆ Set.range emb
  rw [and_iff_left hsub, hpre_val, ← preimage_compEdgeSigmaEquiv Γ K I]

/-- Direct-sum decomposition of `(Γ.signedMatroid)✶` on `Matroid E` via `Matroid.disjointSigma`
(`arXiv:2409.15227v1`, Remark `\label{wlogproducts}`, line 1288). -/
theorem signedMatroid_dual_eq_disjointSigma {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) :
    (Γ.signedMatroid)✶ =
      Matroid.disjointSigma (fun K ↦ (compSignedMatroid Γ K)✶)
        (by simpa only [Matroid.dual_ground] using compSignedMatroid_pairwise_disjoint Γ) := by
  rw [signedMatroid_eq_disjointSigma Γ, disjointSigma_dual]

/-- Disjoint union of component edge subsets `T_K : Set (Γ.compEdges K)` inside `E`. -/
def compUnionEdges {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K)) : Set E :=
  {e : E | ∃ (K : Γ.toLinkGraph.ConnectedComponent) (he : e ∈ Γ.compEdges K), ⟨e, he⟩ ∈ T_K K}

/-- Definitional characterization of `compUnionEdges`. -/
theorem compUnionEdges_def {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K)) :
    compUnionEdges Γ T_K =
      {e : E | ∃ (K : Γ.toLinkGraph.ConnectedComponent) (he : e ∈ Γ.compEdges K),
        ⟨e, he⟩ ∈ T_K K} := by
  rfl

/-- Membership criterion for `compUnionEdges` on an edge already known to lie in `Γ.compEdges K`.
-/
theorem mem_compUnionEdges_iff_of_mem {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K))
    {K : Γ.toLinkGraph.ConnectedComponent} {e : E} (he : e ∈ Γ.compEdges K) :
    e ∈ compUnionEdges Γ T_K ↔ ⟨e, he⟩ ∈ T_K K := by
  refine ⟨fun ⟨K', he', hT⟩ ↦ ?_, fun hT ↦ ⟨K, he, hT⟩⟩
  have hK : K' = K := by
    by_contra hne
    exact Set.disjoint_left.mp (Γ.compEdges_disjoint hne) he' he
  subst hK
  exact hT

private lemma sigma_subtype_ext {ι : Type*} {α : ι → Type*} {P : ∀ i, α i → Prop}
    {p₁ p₂ : Σ i, {a : α i // P i a}}
    (h : (⟨p₁.1, p₁.2.1⟩ : Σ i, α i) = ⟨p₂.1, p₂.2.1⟩) : p₁ = p₂ := by
  rcases p₁ with ⟨i₁, ⟨a₁, h₁⟩⟩
  rcases p₂ with ⟨i₂, ⟨a₂, h₂⟩⟩
  cases h
  rfl

/-- Canonical bijection `(Σ K, T_K K) ≃ compUnionEdges Γ T_K`. -/
noncomputable def compBasisSigmaEquiv {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K)) :
    (Σ K : Γ.toLinkGraph.ConnectedComponent, T_K K) ≃ compUnionEdges Γ T_K where
  toFun p := ⟨p.2.1.1, ⟨p.1, p.2.1.2, p.2.2⟩⟩
  invFun e :=
    let p := Γ.compEdgeSigmaEquiv.symm e.1
    ⟨p.1, ⟨p.2, (mem_compUnionEdges_iff_of_mem Γ T_K p.2.2).mp
      ((Γ.compEdgeSigmaEquiv.apply_symm_apply e.1).symm ▸ e.2)⟩⟩
  left_inv := fun ⟨K, ⟨e, _⟩⟩ ↦ sigma_subtype_ext (Γ.compEdgeSigmaEquiv.symm_apply_apply ⟨K, e⟩)
  right_inv e := Subtype.ext (Γ.compEdgeSigmaEquiv.apply_symm_apply e.1)

/-- Canonical bijection `(Σ K, (T_K K)ᶜ) ≃ (compUnionEdges Γ T_K)ᶜ`. -/
noncomputable def compNonBasisSigmaEquiv {V E : Type*} (Γ : SignedBidirectedGraph V E)
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K)) :
    (Σ K : Γ.toLinkGraph.ConnectedComponent, ((T_K K)ᶜ : Set (Γ.compEdges K))) ≃
      ((compUnionEdges Γ T_K)ᶜ : Set E) where
  toFun p := ⟨p.2.1.1, fun hmem ↦
    p.2.2 ((mem_compUnionEdges_iff_of_mem Γ T_K p.2.1.2).mp hmem)⟩
  invFun e :=
    let p := Γ.compEdgeSigmaEquiv.symm e.1
    ⟨p.1, ⟨p.2, fun hmem ↦ e.2 (Γ.compEdgeSigmaEquiv.apply_symm_apply e.1 ▸
      (mem_compUnionEdges_iff_of_mem Γ T_K p.2.2).mpr hmem)⟩⟩
  left_inv := fun ⟨K, ⟨e, _⟩⟩ ↦ sigma_subtype_ext (Γ.compEdgeSigmaEquiv.symm_apply_apply ⟨K, e⟩)
  right_inv e := Subtype.ext (Γ.compEdgeSigmaEquiv.apply_symm_apply e.1)

/-- Componentwise invertible basis submatrices assemble into a global invertible basis submatrix
on `compUnionEdges Γ T_K`. -/
theorem isInvertibleBasisSubmatrix_compUnionEdges {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K))
    (hInv_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsInvertibleBasisSubmatrix (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K)) :
    IsInvertibleBasisSubmatrix Γ τ (compUnionEdges Γ T_K) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype E
  let _ : Fintype Γ.toLinkGraph.ConnectedComponent := Fintype.ofFinite _
  let T := compUnionEdges Γ T_K
  rw [isInvertibleBasisSubmatrix_iff]
  refine ⟨?_, ?_⟩
  · calc Fintype.card T
        = Fintype.card (Σ K : Γ.toLinkGraph.ConnectedComponent, T_K K) :=
          Fintype.card_congr (compBasisSigmaEquiv Γ T_K).symm
      _ = ∑ K : Γ.toLinkGraph.ConnectedComponent, Fintype.card (T_K K) := Fintype.card_sigma
      _ = ∑ K : Γ.toLinkGraph.ConnectedComponent, Fintype.card V(K.1) :=
          Finset.sum_congr rfl fun K _ ↦ (hInv_K K).card_eq
      _ = Fintype.card (Σ K : Γ.toLinkGraph.ConnectedComponent, V(K.1)) :=
          Fintype.card_sigma.symm
      _ = Fintype.card V := Fintype.card_congr Γ.compVertexSigmaEquiv
  · let eB := compBasisSigmaEquiv Γ T_K
    rw [← linearIndependent_equiv eB, Fintype.linearIndependent_iff]
    intro c hc ⟨K₀, t₀⟩
    let B_K := (basisIncidenceMatrix (Γ.induceComponent K₀) (fun e ↦ τ e.1) (T_K K₀)).map
      (Int.cast : ℤ → ℝ)
    have hsum_K : ∑ t : T_K K₀, c ⟨K₀, t⟩ • B_K.col t = 0 := by
      ext v
      have hv := congrFun hc v.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Function.comp_def] at hv ⊢
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_eq_single K₀] at hv
      · refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hv
        simp only [B_K, eB, compBasisSigmaEquiv, Matrix.col_apply, Matrix.map_apply,
          basisIncidenceMatrix_apply, Equiv.coe_fn_mk, SignedBidirectedGraph.incidenceMatrix_apply]
        rw [incidenceCol_induceComponent Γ K₀ τ t.1 v]
      · intro K hne
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have h0 : Γ.incidenceCol τ t.1.1 v.1 = 0 :=
          Γ.incidenceCol_eq_zero_of_not_isIncident τ fun hinc ↦ hne.symm
            (Graph.ConnectedComponent.eq_of_mem_of_mem v.2 (t.1.2 v.1 hinc))
        simp [eB, compBasisSigmaEquiv, basisIncidenceMatrix_apply,
          SignedBidirectedGraph.incidenceMatrix_apply, h0]
    exact Fintype.linearIndependent_iff.mp (hInv_K K₀).linearIndependent_col _ hsum_K t₀

private noncomputable def compUnionBinetMatrix {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K))
    (hInt_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsIntegralBinet (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K)) :
    Matrix (compUnionEdges Γ T_K) ((compUnionEdges Γ T_K)ᶜ : Set E) ℤ := by
  classical
  exact (Matrix.of fun (p : Σ K, T_K K) (q : Σ K, ((T_K K)ᶜ : Set (Γ.compEdges K))) ↦
      if h : p.1 = q.1 then intBinetMatrix (hInt_K q.1) (h ▸ p.2) q.2 else 0).submatrix
    (compBasisSigmaEquiv Γ T_K).symm (compNonBasisSigmaEquiv Γ T_K).symm

private lemma compUnionBinetMatrix_apply_eq {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K))
    (hInt_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsIntegralBinet (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K))
    (K : Γ.toLinkGraph.ConnectedComponent) (t : T_K K)
    (r : ((T_K K)ᶜ : Set (Γ.compEdges K))) :
    compUnionBinetMatrix T_K hInt_K
      (compBasisSigmaEquiv Γ T_K ⟨K, t⟩) (compNonBasisSigmaEquiv Γ T_K ⟨K, r⟩) =
      intBinetMatrix (hInt_K K) t r := by
  classical
  simp [compUnionBinetMatrix]

private lemma compUnionBinetMatrix_apply_ne {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K))
    (hInt_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsIntegralBinet (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K))
    {K₁ K₂ : Γ.toLinkGraph.ConnectedComponent} (hne : K₁ ≠ K₂)
    (t : T_K K₁) (r : ((T_K K₂)ᶜ : Set (Γ.compEdges K₂))) :
    compUnionBinetMatrix T_K hInt_K
      (compBasisSigmaEquiv Γ T_K ⟨K₁, t⟩) (compNonBasisSigmaEquiv Γ T_K ⟨K₂, r⟩) = 0 := by
  classical
  simp [compUnionBinetMatrix, hne]

private lemma basisIncidenceMatrix_mul_compUnionBinetMatrix {V E : Type*} [Finite V]
    [DecidableEq V] [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K))
    [Fintype (compUnionEdges Γ T_K)]
    (hInv_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsInvertibleBasisSubmatrix (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K))
    (hInt_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsIntegralBinet (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K)) :
    basisIncidenceMatrix Γ τ (compUnionEdges Γ T_K) * compUnionBinetMatrix T_K hInt_K =
      nonBasisIncidenceMatrix Γ τ (compUnionEdges Γ T_K) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype E
  let _ : Fintype Γ.toLinkGraph.ConnectedComponent := Fintype.ofFinite _
  let T := compUnionEdges Γ T_K
  ext v r
  rcases hv_p : Γ.compVertexSigmaEquiv.symm v with ⟨K_v, v'⟩
  rcases hr_p : (compNonBasisSigmaEquiv Γ T_K).symm r with ⟨K_r, r'⟩
  have hv_eq : v'.1 = v :=
    ((Γ.compVertexSigmaEquiv.apply_symm_apply v).symm.trans
      (congrArg Γ.compVertexSigmaEquiv hv_p)).symm
  have hr_eq : compNonBasisSigmaEquiv Γ T_K ⟨K_r, r'⟩ = r := by
    rw [← hr_p, (compNonBasisSigmaEquiv Γ T_K).apply_symm_apply]
  have hr_val : r'.1.1 = r.1 := congrArg Subtype.val hr_eq
  rw [Matrix.mul_apply, nonBasisIncidenceMatrix_apply,
    ← (compBasisSigmaEquiv Γ T_K).sum_comp
      (fun t : T ↦ basisIncidenceMatrix Γ τ T v t * compUnionBinetMatrix T_K hInt_K t r),
    ← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_eq_single K_r]
  · simp_rw [← hr_eq, compUnionBinetMatrix_apply_eq]
    by_cases hKv : K_v = K_r
    · subst hKv
      have hmul_K := congrFun (congrFun
        (basisIncidenceMatrix_mul_intBinetMatrix (hInv_K K_v) (hInt_K K_v)) v') r'
      simp only [Matrix.mul_apply, nonBasisIncidenceMatrix_apply] at hmul_K
      have hlhs : (∑ t : T_K K_v,
          basisIncidenceMatrix Γ τ T v (compBasisSigmaEquiv Γ T_K ⟨K_v, t⟩) *
            intBinetMatrix (hInt_K K_v) t r') =
          ∑ t : T_K K_v,
            basisIncidenceMatrix (Γ.induceComponent K_v) (fun e ↦ τ e.1) (T_K K_v) v' t *
              intBinetMatrix (hInt_K K_v) t r' := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [basisIncidenceMatrix_apply, compBasisSigmaEquiv, Equiv.coe_fn_mk,
          SignedBidirectedGraph.incidenceMatrix_apply, ← hv_eq]
        rw [incidenceCol_induceComponent Γ K_v τ t.1 v']
      rw [hlhs, hmul_K]
      simp only [SignedBidirectedGraph.incidenceMatrix_apply, ← hv_eq]
      exact incidenceCol_induceComponent Γ K_v τ r'.1 v'
    · have hzero_lhs : (∑ t : T_K K_r,
          basisIncidenceMatrix Γ τ T v (compBasisSigmaEquiv Γ T_K ⟨K_r, t⟩) *
            intBinetMatrix (hInt_K K_r) t r') = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          have h0 : Γ.incidenceCol τ t.1.1 v = 0 :=
            Γ.incidenceCol_eq_zero_of_not_isIncident τ fun hinc ↦ hKv
              (Graph.ConnectedComponent.eq_of_mem_of_mem (hv_eq ▸ v'.2) (t.1.2 v hinc))
          simp [compBasisSigmaEquiv, h0]
      have hzero_rhs :
          Γ.incidenceMatrix τ v ((compNonBasisSigmaEquiv Γ T_K ⟨K_r, r'⟩).1) = 0 := by
        change Γ.incidenceCol τ r'.1.1 v = 0
        exact Γ.incidenceCol_eq_zero_of_not_isIncident τ fun hinc ↦ hKv
          (Graph.ConnectedComponent.eq_of_mem_of_mem (hv_eq ▸ v'.2) (r'.1.2 v hinc))
      rw [hzero_lhs, hzero_rhs]
  · intro K hne
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [← hr_eq, compUnionBinetMatrix_apply_ne T_K hInt_K hne, mul_zero]

/-- Componentwise integral Binet matrices assemble into a global integral Binet matrix on
`compUnionEdges Γ T_K`. -/
theorem isIntegralBinet_compUnionEdges {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K))
    (hInv_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsInvertibleBasisSubmatrix (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K))
    (hInt_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsIntegralBinet (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K)) :
    IsIntegralBinet Γ τ (compUnionEdges Γ T_K) := by
  classical
  let _ : Fintype (compUnionEdges Γ T_K) := Fintype.ofFinite _
  have hInv := isInvertibleBasisSubmatrix_compUnionEdges T_K hInv_K
  rw [isIntegralBinet_iff]
  refine ⟨compUnionBinetMatrix T_K hInt_K, (binetMatrix_unique hInv _).mpr ?_⟩
  rw [← map_mul_intCast, basisIncidenceMatrix_mul_compUnionBinetMatrix T_K hInv_K hInt_K]

/-- Block-diagonal decomposition of `signedDualMatrix` across connected components
(`arXiv:2409.15227v1`, Remark `\label{wlogproducts}`, lines 1291–1298): off-diagonal blocks vanish
and diagonal block `K` equals `signedDualMatrix (hInt_K K)`. -/
theorem signedDualMatrix_compUnionEdges_block {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K))
    (hInv_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsInvertibleBasisSubmatrix (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K))
    (hInt_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsIntegralBinet (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K)) :
    let hInt := isIntegralBinet_compUnionEdges T_K hInv_K hInt_K
    (∀ ⦃K₁ K₂ : Γ.toLinkGraph.ConnectedComponent⦄
      (r : ((T_K K₁)ᶜ : Set (Γ.compEdges K₁))) (e : Γ.compEdges K₂), K₁ ≠ K₂ →
      (signedDualMatrix hInt).submatrix (compNonBasisSigmaEquiv Γ T_K) Γ.compEdgeSigmaEquiv
        ⟨K₁, r⟩ ⟨K₂, e⟩ = 0) ∧
    (∀ K : Γ.toLinkGraph.ConnectedComponent,
      ((signedDualMatrix hInt).submatrix (compNonBasisSigmaEquiv Γ T_K)
        Γ.compEdgeSigmaEquiv).submatrix (Sigma.mk K) (Sigma.mk K) =
        signedDualMatrix (hInt_K K)) := by
  classical
  let T := compUnionEdges Γ T_K
  let _ : Fintype T := Fintype.ofFinite T
  have hInv := isInvertibleBasisSubmatrix_compUnionEdges T_K hInv_K
  have hInt := isIntegralBinet_compUnionEdges T_K hInv_K hInt_K
  have hB_eq : intBinetMatrix hInt = compUnionBinetMatrix T_K hInt_K := by
    refine (intBinetMatrix_eq_of_map_cast hInt ((binetMatrix_unique hInv _).mpr ?_)).symm
    rw [← map_mul_intCast, basisIncidenceMatrix_mul_compUnionBinetMatrix T_K hInv_K hInt_K]
  have hcomp : ∀ (K : Γ.toLinkGraph.ConnectedComponent) (e : Γ.compEdges K),
      Γ.compEdgeSigmaEquiv ⟨K, e⟩ = e.1 := fun _ _ ↦ rfl
  refine ⟨fun K₁ K₂ r e hne ↦ ?_, fun K ↦ ?_⟩
  · simp only [Matrix.submatrix_apply, compNonBasisSigmaEquiv, Equiv.coe_fn_mk]
    rw [hcomp]
    by_cases heT : e.1 ∈ T
    · rw [signedDualMatrix_apply_of_mem hInt _ heT, hB_eq]
      have heK₂ : e ∈ T_K K₂ := (mem_compUnionEdges_iff_of_mem Γ T_K e.2).mp heT
      exact (compUnionBinetMatrix_apply_ne T_K hInt_K hne.symm ⟨e, heK₂⟩ r).symm ▸ neg_zero
    · rw [signedDualMatrix_apply_of_notMem hInt _ heT]
      have hne_r : (⟨r.1.1, fun h ↦ r.2 ((mem_compUnionEdges_iff_of_mem Γ T_K r.1.2).mp h)⟩ :
          (Tᶜ : Set E)) ≠ ⟨e.1, heT⟩ := fun heq ↦
        Set.disjoint_left.mp (Γ.compEdges_disjoint hne) r.1.2 (congrArg Subtype.val heq ▸ e.2)
      simp [hne_r]
  · ext r e
    simp only [Matrix.submatrix_apply, compNonBasisSigmaEquiv, Equiv.coe_fn_mk]
    rw [hcomp]
    by_cases heK : e ∈ T_K K
    · have heT : e.1 ∈ T := (mem_compUnionEdges_iff_of_mem Γ T_K e.2).mpr heK
      rw [signedDualMatrix_apply_of_mem hInt _ heT,
        signedDualMatrix_apply_of_mem (hInt_K K) r heK, hB_eq]
      exact congrArg Neg.neg (compUnionBinetMatrix_apply_eq T_K hInt_K K ⟨e, heK⟩ r)
    · have heT : e.1 ∉ T := fun h ↦ heK ((mem_compUnionEdges_iff_of_mem Γ T_K e.2).mp h)
      rw [signedDualMatrix_apply_of_notMem hInt _ heT,
        signedDualMatrix_apply_of_notMem (hInt_K K) r heK]
      have hiff : (⟨r.1.1, fun h ↦ r.2 ((mem_compUnionEdges_iff_of_mem Γ T_K r.1.2).mp h)⟩ :
          (Tᶜ : Set E)) = ⟨e.1, heT⟩ ↔ r = ⟨e, heK⟩ := by simp [Subtype.ext_iff]
      simp [hiff]

/-- Cartesian product decomposition of `signedTocyclotope` across connected components
(`arXiv:2409.15227v1`, Remark `\label{wlogproducts}`, line 1300). -/
theorem signedTocyclotope_compUnionEdges_eq_reindex_piPolytope {V E : Type*} [Finite V]
    [DecidableEq V] [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K))
    (hInv_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsInvertibleBasisSubmatrix (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K))
    (hInt_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsIntegralBinet (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K)) :
    signedTocyclotope (isIntegralBinet_compUnionEdges T_K hInv_K hInt_K) =
      LatticePolytope.reindexPolytope (compNonBasisSigmaEquiv Γ T_K)
        (LatticePolytope.piPolytope fun K : Γ.toLinkGraph.ConnectedComponent ↦
          signedTocyclotope (hInt_K K)) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype E
  let _ : Fintype Γ.toLinkGraph.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨hoff, hdiag⟩ := signedDualMatrix_compUnionEdges_block T_K hInv_K hInt_K
  rw [signedTocyclotope_eq_zonotope_signedDualMatrix]
  simp_rw [signedTocyclotope_eq_zonotope_signedDualMatrix]
  exact zonotope_map_intCast_block _ (compNonBasisSigmaEquiv Γ T_K) Γ.compEdgeSigmaEquiv
    (fun K ↦ signedDualMatrix (hInt_K K)) hoff hdiag

/-- Ehrhart polynomial product formula for `signedTocyclotope` across connected components
(`arXiv:2409.15227v1`, Remark `\label{wlogproducts}`, line 1303). -/
theorem ehrCount_signedTocyclotope_compUnionEdges {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    (T_K : ∀ K : Γ.toLinkGraph.ConnectedComponent, Set (Γ.compEdges K))
    [Fintype Γ.toLinkGraph.ConnectedComponent]
    (hInv_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsInvertibleBasisSubmatrix (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K))
    (hInt_K : ∀ K : Γ.toLinkGraph.ConnectedComponent,
      IsIntegralBinet (Γ.induceComponent K) (fun e ↦ τ e.1) (T_K K)) (t : ℕ) :
    LatticePolytope.ehrCount
        (signedTocyclotope (isIntegralBinet_compUnionEdges T_K hInv_K hInt_K)) t =
      ∏ K : Γ.toLinkGraph.ConnectedComponent,
        LatticePolytope.ehrCount (signedTocyclotope (hInt_K K)) t := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype E
  rw [signedTocyclotope_compUnionEdges_eq_reindex_piPolytope T_K hInv_K hInt_K,
    LatticePolytope.ehrCount_reindexPolytope]
  refine LatticePolytope.ehrCount_piPolytope (fun K ↦ ?_) t
  rw [signedTocyclotope_eq_zonotope_signedDualMatrix (hInt_K K)]
  exact Matrix.isBounded_zonotope _

end ConnectedComponentProducts

/-! ### 4. Concrete Non-Vacuous Witness -/

section Witness

/-- Concrete 2-vertex, 3-edge coloop-free signed bidirected graph with positive link `0`,
negative link `1`, and halfedge `2`. -/
def witnessSignedGraph : SignedBidirectedGraph (Fin 2) (Fin 3) where
  edge
    | 0 => .posLink 0 1
    | 1 => .negLink 0 1
    | 2 => .halfedge 0

/-- `witnessSignedGraph` has loopless links. -/
instance instIsLooplessLinksWitnessSignedGraph : IsLooplessLinks witnessSignedGraph where
  ne_of_link e u v h := by
    fin_cases e <;> rcases h with h | h <;> cases h <;> decide

/-- Non-vacuous witness jointly verifying `IsInvertibleBasisSubmatrix`, `IsIntegralBinet`,
`minorGcd = 1`, `IsLatticeGaleDual`, `signedDualMatrix_bijOn_flowSpace_of_no_coloops`, and
`ehrCount (signedTocyclotope hInt) t = 4 * t + 1` on `witnessSignedGraph`. -/
theorem signedDualFlow_witness (t : ℕ) :
    let τ : Fin 3 → Bool := fun _ ↦ true
    let T : Set (Fin 3) := {0, 2}
    ∃ (_ : IsInvertibleBasisSubmatrix witnessSignedGraph τ T)
      (hInt : IsIntegralBinet witnessSignedGraph τ T),
      (signedDualMatrix hInt).minorGcd = 1 ∧
      (∀ e : Fin 3, ¬ witnessSignedGraph.signedMatroid.IsColoop e) ∧
      Set.BijOn ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)).mulVecLin
        (LinearMap.ker ((witnessSignedGraph.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin)
        Set.univ ∧
      (∀ e : Fin 3, (signedDualMatrix hInt).col e ≠ 0) ∧
      LatticePolytope.ehrCount (signedTocyclotope hInt) t = 4 * t + 1 := by
  classical
  intro τ T
  have hc0 (v : Fin 2) : witnessSignedGraph.incidenceCol τ 0 v = if v = 0 then 1 else -1 := by
    rw [witnessSignedGraph.incidenceCol_posLink τ (rfl : witnessSignedGraph.edge 0 = .posLink 0 1)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]; fin_cases v <;> decide
  have hc1 (v : Fin 2) : witnessSignedGraph.incidenceCol τ 1 v = 1 := by
    rw [witnessSignedGraph.incidenceCol_negLink τ (rfl : witnessSignedGraph.edge 1 = .negLink 0 1)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]; fin_cases v <;> decide
  have hc2 (v : Fin 2) : witnessSignedGraph.incidenceCol τ 2 v = if v = 0 then 1 else 0 := by
    rw [witnessSignedGraph.incidenceCol_halfedge τ (rfl : witnessSignedGraph.edge 2 = .halfedge 0)]
    simp only [τ, SignedBidirectedGraph.orientSign_true]
  let t0 : T := ⟨0, by simp [T]⟩
  let t2 : T := ⟨2, by simp [T]⟩
  let r1 : (Tᶜ : Set (Fin 3)) := ⟨1, by simp [T]⟩
  have hT_univ : (Finset.univ : Finset T) = {t0, t2} := by
    ext ⟨e, he⟩; fin_cases e <;> simp [T, t0, t2] at he ⊢
  have hTc_univ : (Finset.univ : Finset (Tᶜ : Set (Fin 3))) = {r1} := by
    ext ⟨e, he⟩; fin_cases e <;> simp [T, r1] at he ⊢
  have hcard : Fintype.card T = Fintype.card (Fin 2) := by
    rw [Fintype.card_fin, ← Finset.card_univ, hT_univ]; decide
  have hli : LinearIndependent ℝ ((basisIncidenceMatrix witnessSignedGraph τ T).map
      (Int.cast : ℤ → ℝ)).col := by
    rw [Fintype.linearIndependent_iff]; intro c hc t_idx
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hT_univ,
      Finset.sum_pair (by simp [t0, t2] : t0 ≠ t2), Matrix.col_apply, Matrix.map_apply,
      basisIncidenceMatrix_apply, SignedBidirectedGraph.incidenceMatrix_apply] at h0 h1
    have h0' : c t0 * 1 + c t2 * 1 = 0 := by simpa [t0, t2, hc0, hc2] using h0
    have h1' : c t0 * (-1) + c t2 * 0 = 0 := by simpa [t0, t2, hc0, hc2] using h1
    rcases Finset.mem_insert.mp (hT_univ ▸ Finset.mem_univ t_idx) with rfl | hmem
    · linarith
    · rw [Finset.mem_singleton.mp hmem]; linarith
  have hInv : IsInvertibleBasisSubmatrix witnessSignedGraph τ T :=
    (isInvertibleBasisSubmatrix_iff witnessSignedGraph τ T).mpr ⟨hcard, hli⟩
  let B_Z : Matrix T (Tᶜ : Set (Fin 3)) ℤ :=
    Matrix.of fun t_idx _ ↦ if t_idx = t0 then -1 else 2
  have hBZ_mul : (basisIncidenceMatrix witnessSignedGraph τ T).map (Int.cast : ℤ → ℝ) *
      B_Z.map (Int.cast : ℤ → ℝ) =
      (nonBasisIncidenceMatrix witnessSignedGraph τ T).map (Int.cast : ℤ → ℝ) := by
    rw [← map_mul_intCast]; congr 1; ext v r_idx
    have hr_eq : r_idx = r1 := Finset.mem_singleton.mp (hTc_univ ▸ Finset.mem_univ r_idx)
    subst hr_eq
    rw [Matrix.mul_apply, hT_univ, Finset.sum_pair (by simp [t0, t2] : t0 ≠ t2)]
    have hne : t2 ≠ t0 := by simp [t0, t2]
    fin_cases v <;> simp [B_Z, t0, t2, r1, hne, hc0, hc1, hc2]
  have hInt : IsIntegralBinet witnessSignedGraph τ T :=
    (isIntegralBinet_iff witnessSignedGraph τ T).mpr ⟨B_Z, (binetMatrix_unique hInv _).mpr hBZ_mul⟩
  have hB_eq : intBinetMatrix hInt = B_Z :=
    (intBinetMatrix_eq_of_map_cast hInt ((binetMatrix_unique hInv _).mpr hBZ_mul)).symm
  let eTc : (Tᶜ : Set (Fin 3)) ≃ Fin (Fintype.card (Fin 3) - Fintype.card (Fin 2)) :=
    { toFun := fun _ ↦ ⟨0, by decide⟩, invFun := fun _ ↦ r1
      left_inv := fun r_idx ↦ (Finset.mem_singleton.mp (hTc_univ ▸ Finset.mem_univ r_idx)).symm
      right_inv := fun k ↦ by revert k; decide }
  let D0 : Matrix (Fin (3 - 2)) (Fin 3) ℤ := Matrix.of ![![1, 1, -2]]
  let D_sub : Matrix (Fin (3 - 2)) (Fin 3) ℤ :=
    (signedDualMatrix hInt).submatrix eTc.symm (Equiv.refl (Fin 3)).symm
  have hD_sub : D_sub = D0 := by
    ext i j
    have hi : i = ⟨0, by decide⟩ := by revert i; decide
    subst hi
    have hm0 : (0 : Fin 3) ∈ T := by simp [T]
    have hm1 : (1 : Fin 3) ∉ T := by simp [T]
    have hm2 : (2 : Fin 3) ∈ T := by simp [T]
    fin_cases j
    · change signedDualMatrix hInt r1 0 = 1
      rw [signedDualMatrix_apply_of_mem hInt r1 hm0, hB_eq]; rfl
    · change signedDualMatrix hInt r1 1 = 1
      rw [signedDualMatrix_apply_of_notMem hInt r1 hm1]; rfl
    · change signedDualMatrix hInt r1 2 = -2
      rw [signedDualMatrix_apply_of_mem hInt r1 hm2, hB_eq]
      simp [B_Z, show (⟨2, hm2⟩ : T) ≠ t0 by simp [t0]]
  have hcol_ne : ∀ e : Fin 3, (signedDualMatrix hInt).col e ≠ 0 := fun e he0 ↦ by
    have hr : D_sub ⟨0, by decide⟩ e = 0 := congrFun he0 r1
    rw [hD_sub] at hr; fin_cases e <;> simp [D0] at hr
  have hcoloop : ∀ e : Fin 3, ¬ witnessSignedGraph.signedMatroid.IsColoop e := fun e hc ↦
    hcol_ne e ((signedDualMatrix_col_eq_zero_iff_isColoop witnessSignedGraph τ hInv hInt e).mpr hc)
  have hehr : LatticePolytope.ehrCount (signedTocyclotope hInt) t = 4 * t + 1 := by
    rw [ehrCount_signedTocyclotope_eq_ehrCount_submatrix hInt (Equiv.refl (Fin 3)) eTc t]
    change LatticePolytope.ehrCount (Matrix.zonotope (D_sub.map Int.cast)) t = 4 * t + 1
    rw [hD_sub, LatticePolytope.ehrCount_zonotope_eq_sum]
    have hli_sing (a : Fin 3) (ha : (D0 ⟨0, by decide⟩ a : ℝ) ≠ 0) :
        LinearIndependent ℝ (fun j : ({a} : Finset (Fin 3)) ↦
          (fun i : Fin (3 - 2) ↦ (D0 i j.1 : ℝ))) := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      rw [Finset.sum_eq_single j (fun x _ hx ↦ False.elim (hx (Subtype.ext
        ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp j.2).symm))))
        (fun hm ↦ False.elim (hm (Finset.mem_univ _)))] at hc
      have h0 := congrFun hc ⟨0, by decide⟩
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.mem_singleton.mp j.2] at h0
      exact (mul_eq_zero.mp h0).resolve_right ha
    have hindep : D0.indepColSubsets = {∅, {0}, {1}, {2}} := by
      ext F
      rw [Matrix.mem_indepColSubsets_iff, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hF ↦ ?_, ?_⟩
      · have hcardF : F.card ≤ 1 := by
          simpa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using
            hF.fintype_card_le_finrank
        rcases Finset.card_le_one_iff_subset_singleton.mp hcardF with ⟨a, ha⟩
        rcases Finset.subset_singleton_iff.mp ha with rfl | rfl
        · exact Or.inl rfl
        · fin_cases a <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact linearIndependent_empty_type
        · exact hli_sing 0 (by simp [D0])
        · exact hli_sing 1 (by simp [D0])
        · exact hli_sing 2 (by simp [D0])
    rw [hindep, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Matrix.submatrixMinorGcd_empty,
      show D0.submatrixMinorGcd {0} = 1 by rw [Matrix.submatrixMinorGcd_singleton]; decide,
      show D0.submatrixMinorGcd {1} = 1 by rw [Matrix.submatrixMinorGcd_singleton]; decide,
      show D0.submatrixMinorGcd {2} = 2 by rw [Matrix.submatrixMinorGcd_singleton]; decide]
    simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]; ring
  exact ⟨hInv, hInt, signedDualMatrix_minorGcd hInt, hcoloop,
    signedDualMatrix_bijOn_flowSpace hInv hInt, hcol_ne, hehr⟩

end Witness

end Papers.arxiv_2409_15227
