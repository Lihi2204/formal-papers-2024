module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Jung, "Stop using Landau gauge for
   Tight-binding Models", arXiv:2410.11909 (v1), https://arxiv.org/abs/2410.11909v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11909.LatticeFloor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crystal Structure, Hopping Network, and Magnetic Brillouin Zone

This module formalizes Section 2 (`main.tex:77–100`) of `arXiv:2410.11909v1` under standard Lean
axioms:

* `HoppingBond` and `TightBindingCrystal`: primitive lattice matrix `V ∈ ℝ^{2×2}` with `0 < V.det`,
  sublattice atomic positions `r_n ∈ ℝ²`, hopping bonds `(src, dst, Δ, t)`, and the MUC-inherited
  hopping bonds `(j, n_m) → ({j + Δ_m}_T, n_m')` across MUC shift `⌊j + Δ_m⌋_T`.
* `hopDisp` and `hopSet`: normalized hopping trajectories `S_hop = {Δ_m + V⁻¹(r_{n_m'} - r_{n_m})}`,
  the infinite crystal `SimpleGraph` `hopGraph` on `(Fin 2 → ℤ) × Fin N_atom`, and the connectedness
  theorem `stdBasis_mem_zSpan_of_connected` proving that if `hopGraph` is connected, both
  `(1, 0)` and `(0, 1)` belong to `span_ℤ {Δ_m}` as well as to `span_ℤ(S_hop)` (`main.tex:78`).
* `recipMatrix`, `recipBasis`, and `brillouinZone`: the magnetic reciprocal lattice primitive matrix
  `B = 2π (Vᵀ)⁻¹ (Tᵀ)⁻¹`, the canonical `ZSpan.fundamentalDomain` Brillouin zone `BZ(V, T)`,
  its `IsAddFundamentalDomain` property, its exact Lebesgue measure
  `volume.real (brillouinZone V T) = (2π)² / (V.det * T.det)` for `0 < V.det` and `0 < T.det`,
  and the plane-wave orthogonality identity
  `(|V| |T| / (2π)²) ∬_{BZ} exp(i (V T u) · k) d²k = δ_{u, 0}` (`main.tex:96–100, 470`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_11909

open Matrix MeasureTheory Submodule

/-! ### Section 2: 2D Crystal Structure and Hopping Network -/

/-- A directed tight-binding hopping bond `(n_m, n_m', Δ_m, t_m)` (`main.tex:78`), representing an
electron hop from sublattice atom `src` in unit cell `j` to atom `dst` in unit cell `j + delta`
with hopping amplitude `amp` (accompanied by its Hermitian-conjugate reverse hop). -/
structure HoppingBond (N_atom : ℕ) where
  /-- Source sublattice atom index `n_m`. -/
  src : Fin N_atom
  /-- Destination sublattice atom index `n_m'`. -/
  dst : Fin N_atom
  /-- Unit-cell displacement vector `Δ_m ∈ ℤ²`. -/
  delta : Fin 2 → ℤ
  /-- Hopping amplitude `t_m ∈ ℂ`. -/
  amp : ℂ

/-- A 2D tight-binding crystal model (`main.tex:78`): primitive lattice matrix `V ∈ ℝ^{2×2}` with
`0 < V.det`, `N_atom` basis atoms at positions `atomPos n`, and `N_hop` hopping bonds. -/
structure TightBindingCrystal where
  /-- Number of basis atoms per unit cell `N_atom`. -/
  N_atom : ℕ
  /-- Number of hopping bond types `N_hop`. -/
  N_hop : ℕ
  /-- Primitive lattice matrix `V = (v₁  v₂) ∈ ℝ^{2×2}`. -/
  V : Matrix (Fin 2) (Fin 2) ℝ
  /-- Positive orientation / non-degeneracy `|V| > 0`. -/
  hV : 0 < V.det
  /-- Relative position `r_n ∈ ℝ²` of basis atom `n` inside the unit cell. -/
  atomPos : Fin N_atom → (Fin 2 → ℝ)
  /-- Family of hopping bonds `(n_m, n_m', Δ_m, t_m)` for `m ∈ Fin N_hop`. -/
  bonds : Fin N_hop → HoppingBond N_atom

namespace TightBindingCrystal

/-- Real-space position `V (T i + j) + r_n` of atom `(j, n)` in MUC `i` (`main.tex:93`). -/
def sitePos (C : TightBindingCrystal) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (i j : Fin 2 → ℤ) (n : Fin C.N_atom) : Fin 2 → ℝ :=
  C.V *ᵥ intVecToReal (T *ᵥ i + j) + C.atomPos n

lemma sitePos_def (C : TightBindingCrystal) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (i j : Fin 2 → ℤ) (n : Fin C.N_atom) :
    C.sitePos T i j n = C.V *ᵥ intVecToReal (T *ᵥ i + j) + C.atomPos n := by
  rw [sitePos]

/-- Initial real-space endpoint `V (T i + j) + r_{n_m}` of bond `m` from UC `j` in MUC `i`. -/
def bondStartPos (C : TightBindingCrystal) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (i j : Fin 2 → ℤ) (m : Fin C.N_hop) : Fin 2 → ℝ :=
  C.sitePos T i j (C.bonds m).src

lemma bondStartPos_def (C : TightBindingCrystal) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (i j : Fin 2 → ℤ) (m : Fin C.N_hop) :
    C.bondStartPos T i j m = C.sitePos T i j (C.bonds m).src := by
  rw [bondStartPos]

/-- Final real-space endpoint `V (T i + j + Δ_m) + r_{n_m'}` of bond `m` from UC `j` in MUC `i`. -/
def bondEndPos (C : TightBindingCrystal) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (i j : Fin 2 → ℤ) (m : Fin C.N_hop) : Fin 2 → ℝ :=
  C.V *ᵥ intVecToReal (T *ᵥ i + j + (C.bonds m).delta) + C.atomPos (C.bonds m).dst

lemma bondEndPos_def (C : TightBindingCrystal) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (i j : Fin 2 → ℤ) (m : Fin C.N_hop) :
    C.bondEndPos T i j m =
      C.V *ᵥ intVecToReal (T *ᵥ i + j + (C.bonds m).delta) + C.atomPos (C.bonds m).dst := by
  rw [bondEndPos]

/-- Decomposition of the destination unit cell `T i + j + Δ_m = T (i + ⌊j + Δ_m⌋_T) + {j + Δ_m}_T`
matching the MUC-inherited hopping network (`main.tex:80, 94`). -/
theorem bondEndPos_eq_sitePos (C : TightBindingCrystal) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (i j : Fin 2 → ℤ) (m : Fin C.N_hop) :
    C.bondEndPos T i j m =
      C.sitePos T (i + intLatFloor T (j + (C.bonds m).delta))
        (intLatRem T (j + (C.bonds m).delta)) (C.bonds m).dst := by
  rw [bondEndPos_def, sitePos_def]
  have hcell : T *ᵥ i + j + (C.bonds m).delta =
      T *ᵥ (i + intLatFloor T (j + (C.bonds m).delta)) +
        intLatRem T (j + (C.bonds m).delta) := by
    have h := intLatFloor_mul_add_intLatRem T (j + (C.bonds m).delta)
    rw [Matrix.mulVec_add]
    ext a
    have ha := congr_fun h a
    simp only [Pi.add_apply] at ha ⊢
    linarith
  rw [hcell]

/-- Normalized lattice-coordinate hopping vector `Δ_m + V⁻¹ (r_{n_m'} - r_{n_m}) ∈ ℝ²`
(`main.tex:78`). -/
def hopDisp (C : TightBindingCrystal) (m : Fin C.N_hop) : Fin 2 → ℝ :=
  intVecToReal (C.bonds m).delta +
    C.V⁻¹ *ᵥ (C.atomPos (C.bonds m).dst - C.atomPos (C.bonds m).src)

lemma hopDisp_def (C : TightBindingCrystal) (m : Fin C.N_hop) :
    C.hopDisp m = intVecToReal (C.bonds m).delta +
      C.V⁻¹ *ᵥ (C.atomPos (C.bonds m).dst - C.atomPos (C.bonds m).src) := by
  rw [hopDisp]

/-- The set of normalized hopping trajectories `S_hop = {hopDisp m | m}` (`main.tex:78`). -/
def hopSet (C : TightBindingCrystal) : Set (Fin 2 → ℝ) :=
  Set.range C.hopDisp

lemma hopSet_def (C : TightBindingCrystal) : C.hopSet = Set.range C.hopDisp := by
  rw [hopSet]

@[simp]
lemma hopDisp_mem_hopSet (C : TightBindingCrystal) (m : Fin C.N_hop) :
    C.hopDisp m ∈ C.hopSet := by
  rw [hopSet]; exact Set.mem_range_self m

/-- The infinite crystal hopping network as a symmetric loopless `SimpleGraph` on
`(Fin 2 → ℤ) × Fin C.N_atom` (`main.tex:78`). -/
def hopGraph (C : TightBindingCrystal) : SimpleGraph ((Fin 2 → ℤ) × Fin C.N_atom) where
  Adj x y := x ≠ y ∧
    ((∃ m : Fin C.N_hop, x.2 = (C.bonds m).src ∧ y.2 = (C.bonds m).dst ∧
        y.1 = x.1 + (C.bonds m).delta) ∨
     (∃ m : Fin C.N_hop, y.2 = (C.bonds m).src ∧ x.2 = (C.bonds m).dst ∧
        x.1 = y.1 + (C.bonds m).delta))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma hopGraph_adj_iff (C : TightBindingCrystal) (x y : (Fin 2 → ℤ) × Fin C.N_atom) :
    C.hopGraph.Adj x y ↔ x ≠ y ∧
      ((∃ m : Fin C.N_hop, x.2 = (C.bonds m).src ∧ y.2 = (C.bonds m).dst ∧
          y.1 = x.1 + (C.bonds m).delta) ∨
       (∃ m : Fin C.N_hop, y.2 = (C.bonds m).src ∧ x.2 = (C.bonds m).dst ∧
          x.1 = y.1 + (C.bonds m).delta)) := by
  rw [hopGraph]

/-- Standard integer basis vector `e_a ∈ ℤ²` (`e₀ = (1, 0)`, `e₁ = (0, 1)`). -/
def stdIntVec (a : Fin 2) : Fin 2 → ℤ := Pi.single a 1

lemma stdIntVec_def (a : Fin 2) : stdIntVec a = Pi.single a 1 := by
  rw [stdIntVec]

@[simp]
lemma stdIntVec_zero_apply (i : Fin 2) : stdIntVec 0 i = if i = 0 then 1 else 0 := by
  rw [stdIntVec]; fin_cases i <;> simp

@[simp]
lemma stdIntVec_one_apply (i : Fin 2) : stdIntVec 1 i = if i = 1 then 1 else 0 := by
  rw [stdIntVec]; fin_cases i <;> simp

private lemma walk_diff_mem_delta_and_hopSpan (C : TightBindingCrystal)
    {x y : (Fin 2 → ℤ) × Fin C.N_atom} (p : C.hopGraph.Walk x y) :
    intVecToReal (y.1 - x.1) ∈
        zSpan (Set.range fun m : Fin C.N_hop ↦ intVecToReal (C.bonds m).delta) ∧
      intVecToReal (y.1 - x.1) + C.V⁻¹ *ᵥ (C.atomPos y.2 - C.atomPos x.2) ∈ zSpan C.hopSet := by
  induction p with
  | nil =>
    simp only [sub_self, intVecToReal_zero, Matrix.mulVec_zero, add_zero]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | @cons u v w hadj _ ih =>
    have huv : intVecToReal (v.1 - u.1) ∈
          zSpan (Set.range fun m : Fin C.N_hop ↦ intVecToReal (C.bonds m).delta) ∧
        intVecToReal (v.1 - u.1) + C.V⁻¹ *ᵥ (C.atomPos v.2 - C.atomPos u.2) ∈ zSpan C.hopSet := by
      rcases (hopGraph_adj_iff C u v).mp hadj with ⟨_, ⟨m, hsrc, hdst, hv⟩ | ⟨m, hsrc, hdst, hu⟩⟩
      · have hdiff : v.1 - u.1 = (C.bonds m).delta := by
          rw [hv]; ext a; simp
        refine ⟨?_, ?_⟩
        · rw [hdiff]
          exact subset_zSpan _ ⟨m, rfl⟩
        · rw [hdiff, hsrc, hdst, ← hopDisp_def]
          exact subset_zSpan _ (hopDisp_mem_hopSet C m)
      · have hdiff : v.1 - u.1 = -(C.bonds m).delta := by
          rw [hu]; ext a; simp
        refine ⟨?_, ?_⟩
        · rw [hdiff, intVecToReal_neg]
          exact Submodule.neg_mem _ (subset_zSpan _ ⟨m, rfl⟩)
        · have hneg : intVecToReal (v.1 - u.1) + C.V⁻¹ *ᵥ (C.atomPos v.2 - C.atomPos u.2) =
              -C.hopDisp m := by
            have hsub : C.atomPos v.2 - C.atomPos u.2 =
                -(C.atomPos (C.bonds m).dst - C.atomPos (C.bonds m).src) := by
              rw [hsrc, hdst]; ext a; simp
            rw [hdiff, intVecToReal_neg, hsub, Matrix.mulVec_neg, hopDisp_def]
            ext a; simp; ring
          rw [hneg]
          exact Submodule.neg_mem _ (subset_zSpan _ (hopDisp_mem_hopSet C m))
    refine ⟨?_, ?_⟩
    · have heq : intVecToReal (w.1 - u.1) =
          intVecToReal (v.1 - u.1) + intVecToReal (w.1 - v.1) := by
        rw [← intVecToReal_add]; congr 1; ext a; simp
      rw [heq]
      exact Submodule.add_mem _ huv.1 ih.1
    · have heq : intVecToReal (w.1 - u.1) + C.V⁻¹ *ᵥ (C.atomPos w.2 - C.atomPos u.2) =
          (intVecToReal (v.1 - u.1) + C.V⁻¹ *ᵥ (C.atomPos v.2 - C.atomPos u.2)) +
          (intVecToReal (w.1 - v.1) + C.V⁻¹ *ᵥ (C.atomPos w.2 - C.atomPos v.2)) := by
        have hpos : C.atomPos w.2 - C.atomPos u.2 =
            (C.atomPos v.2 - C.atomPos u.2) + (C.atomPos w.2 - C.atomPos v.2) := by
          ext a; simp
        have hlat : intVecToReal (w.1 - u.1) =
            intVecToReal (v.1 - u.1) + intVecToReal (w.1 - v.1) := by
          rw [← intVecToReal_add]; congr 1; ext a; simp
        rw [hpos, Matrix.mulVec_add, hlat]
        ext a; simp; ring
      rw [heq]
      exact Submodule.add_mem _ huv.2 ih.2

/-- Connectedness of the crystal hopping network implies that both `(1, 0)` and `(0, 1)` lie in
`span_ℤ {Δ_m}` as well as in `span_ℤ(S_hop)` (`main.tex:78`). Walking between `(0, n₀)` and
`(e_a, n₀)` at the same basis atom `n₀` cancels the sublattice offset `V⁻¹(r_{n₀} - r_{n₀})`. -/
theorem stdBasis_mem_zSpan_of_connected (C : TightBindingCrystal) (hconn : C.hopGraph.Connected)
    (a : Fin 2) :
    intVecToReal (stdIntVec a) ∈
        zSpan (Set.range fun m : Fin C.N_hop ↦ intVecToReal (C.bonds m).delta) ∧
      intVecToReal (stdIntVec a) ∈ zSpan C.hopSet := by
  obtain ⟨⟨_, n₀⟩⟩ := hconn.nonempty
  obtain ⟨p⟩ := hconn (0, n₀) (stdIntVec a, n₀)
  have h := walk_diff_mem_delta_and_hopSpan C p
  simpa [sub_zero, sub_self, Matrix.mulVec_zero, add_zero] using h

end TightBindingCrystal

/-! ### Section 2: Reciprocal Lattice, Brillouin Zone, and Plane-Wave Orthogonality -/

/-- Primitive matrix `2π ((V T)ᵀ)⁻¹ = 2π (Vᵀ)⁻¹ (Tᵀ)⁻¹` of the reciprocal lattice of the magnetic
superlattice (`main.tex:96`). -/
def recipMatrix (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * Real.pi) • ((V * intMatToReal T)ᵀ)⁻¹

lemma recipMatrix_def (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    recipMatrix V T = (2 * Real.pi) • ((V * intMatToReal T)ᵀ)⁻¹ := by
  rw [recipMatrix]

lemma det_recipMatrix (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    (recipMatrix V T).det = (2 * Real.pi) ^ 2 / (V.det * (T.det : ℝ)) := by
  rw [recipMatrix_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv,
    Matrix.det_transpose, Matrix.det_mul, det_intMatToReal, Ring.inverse_eq_inv', div_eq_mul_inv]

/-- Linear equivalence `ℝ² ≃ₗ[ℝ] ℝ²` given by multiplication by `recipMatrix V T`. -/
def recipLinearEquiv (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : V.det ≠ 0) (hT : T.det ≠ 0) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin' (recipMatrix V T))
    (Matrix.toLin' ((2 * Real.pi)⁻¹ • (V * intMatToReal T)ᵀ))
    (by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hVT : IsUnit ((V * intMatToReal T)ᵀ).det := by
        rw [Matrix.det_transpose, Matrix.det_mul, det_intMatToReal]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero hV (Int.cast_ne_zero.mpr hT))
      rw [← Matrix.toLin'_mul, recipMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hpi, one_smul, Matrix.nonsing_inv_mul _ hVT, Matrix.toLin'_one])
    (by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hVT : IsUnit ((V * intMatToReal T)ᵀ).det := by
        rw [Matrix.det_transpose, Matrix.det_mul, det_intMatToReal]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero hV (Int.cast_ne_zero.mpr hT))
      rw [← Matrix.toLin'_mul, recipMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hpi, one_smul, Matrix.mul_nonsing_inv _ hVT, Matrix.toLin'_one])

@[simp]
lemma recipLinearEquiv_apply (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : V.det ≠ 0) (hT : T.det ≠ 0) (x : Fin 2 → ℝ) :
    recipLinearEquiv V T hV hT x = recipMatrix V T *ᵥ x := by
  rw [recipLinearEquiv]; rfl

@[simp]
lemma recipLinearEquiv_symm_apply (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : V.det ≠ 0) (hT : T.det ≠ 0) (k : Fin 2 → ℝ) :
    (recipLinearEquiv V T hV hT).symm k = (2 * Real.pi)⁻¹ • ((V * intMatToReal T)ᵀ *ᵥ k) := by
  rw [recipLinearEquiv]
  change ((2 * Real.pi)⁻¹ • (V * intMatToReal T)ᵀ) *ᵥ k = _
  rw [Matrix.smul_mulVec]

/-- The `ℝ`-basis of momentum space whose columns are the primitive reciprocal lattice vectors of
the magnetic superlattice (`main.tex:96`). -/
def recipBasis (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : V.det ≠ 0) (hT : T.det ≠ 0) : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).map (recipLinearEquiv V T hV hT)

lemma recipBasis_def (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : V.det ≠ 0) (hT : T.det ≠ 0) :
    recipBasis V T hV hT = (Pi.basisFun ℝ (Fin 2)).map (recipLinearEquiv V T hV hT) := by
  rw [recipBasis]

lemma matrix_of_recipBasis (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : V.det ≠ 0) (hT : T.det ≠ 0) :
    Matrix.of (recipBasis V T hV hT) = (recipMatrix V T)ᵀ := by
  ext i j
  rw [recipBasis_def]
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The magnetic Brillouin zone `BZ(V, T)` defined as the canonical `ZSpan.fundamentalDomain` of
`recipBasis V T hV hT` (`main.tex:96`). -/
def brillouinZone (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : V.det ≠ 0) (hT : T.det ≠ 0) : Set (Fin 2 → ℝ) :=
  ZSpan.fundamentalDomain (recipBasis V T hV hT)

lemma brillouinZone_def (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : V.det ≠ 0) (hT : T.det ≠ 0) :
    brillouinZone V T hV hT = ZSpan.fundamentalDomain (recipBasis V T hV hT) := by
  rw [brillouinZone]

/-- `brillouinZone V T hV hT` is the image of `[0, 1)²` under `recipLinearEquiv V T hV hT`. -/
theorem brillouinZone_eq_image_unitSquare (V : Matrix (Fin 2) (Fin 2) ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (hV : V.det ≠ 0) (hT : T.det ≠ 0) :
    brillouinZone V T hV hT =
      (recipLinearEquiv V T hV hT) '' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) := by
  rw [brillouinZone_def, recipBasis_def, ← ZSpan.map_fundamentalDomain,
    ZSpan.fundamentalDomain_pi_basisFun]

/-- `brillouinZone V T hV hT` is an additive fundamental domain for the magnetic reciprocal lattice
`span_ℤ (range (recipBasis V T hV hT))` (`main.tex:96`). -/
theorem isAddFundamentalDomain_brillouinZone (V : Matrix (Fin 2) (Fin 2) ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (hV : V.det ≠ 0) (hT : T.det ≠ 0) :
    IsAddFundamentalDomain (Submodule.span ℤ (Set.range (recipBasis V T hV hT)))
      (brillouinZone V T hV hT) volume := by
  rw [brillouinZone_def]
  exact ZSpan.isAddFundamentalDomain (recipBasis V T hV hT) volume

/-- Exact Lebesgue area of the magnetic Brillouin zone:
`volume.real (BZ) = (2π)² / (|V| |T|)` (`main.tex:98, 470`). -/
theorem volume_real_brillouinZone (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : 0 < V.det) (hT : 0 < T.det) :
    volume.real (brillouinZone V T hV.ne' hT.ne') =
      (2 * Real.pi) ^ 2 / (V.det * (T.det : ℝ)) := by
  rw [brillouinZone_def, ZSpan.volume_real_fundamentalDomain, matrix_of_recipBasis,
    Matrix.det_transpose, det_recipMatrix V T]
  have hpos : 0 < (2 * Real.pi) ^ 2 / (V.det * (T.det : ℝ)) := by
    have hTpos : (0 : ℝ) < (T.det : ℝ) := Int.cast_pos.mpr hT
    positivity
  exact abs_of_pos hpos

/-- Change of variables from `BZ(V, T)` to the unit square `[0, 1)²`: for any `f : (Fin 2 → ℝ) → E`,
`∫_{k ∈ BZ} f(k) d²k = ((2π)² / (|V| |T|)) ∫_{q ∈ [0, 1)²} f(recipMatrix V T *ᵥ q) d²q`. -/
theorem setIntegral_brillouinZone_eq_unitSquare
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : 0 < V.det) (hT : 0 < T.det) (f : (Fin 2 → ℝ) → E) :
    ∫ k in brillouinZone V T hV.ne' hT.ne', f k =
      ((2 * Real.pi) ^ 2 / (V.det * (T.det : ℝ))) •
        ∫ q in (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1),
          f (recipMatrix V T *ᵥ q) := by
  let L := (recipLinearEquiv V T hV.ne' hT.ne').toContinuousLinearEquiv
  let Q : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1
  have hQmeas : MeasurableSet Q :=
    MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ico
  have hBZ : brillouinZone V T hV.ne' hT.ne' = L '' Q := by
    simpa [L, Q] using brillouinZone_eq_image_unitSquare V T hV.ne' hT.ne'
  rw [hBZ]
  have hfderiv : ∀ x ∈ Q, HasFDerivWithinAt L (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) Q x :=
    fun x _ ↦ L.hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hQmeas hfderiv
    L.injective.injOn f]
  have hdetL : ContinuousLinearMap.det (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) =
      (2 * Real.pi) ^ 2 / (V.det * (T.det : ℝ)) := by
    change LinearMap.det (recipLinearEquiv V T hV.ne' hT.ne').toLinearMap = _
    have hmat : LinearMap.toMatrix' (recipLinearEquiv V T hV.ne' hT.ne').toLinearMap =
        recipMatrix V T := by
      ext i j
      fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← LinearMap.det_toMatrix', hmat, det_recipMatrix V T]
  have hpos : 0 < (2 * Real.pi) ^ 2 / (V.det * (T.det : ℝ)) := by
    have hTpos : (0 : ℝ) < (T.det : ℝ) := Int.cast_pos.mpr hT
    positivity
  have habs : |ContinuousLinearMap.det (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))| =
      (2 * Real.pi) ^ 2 / (V.det * (T.det : ℝ)) := by
    rw [hdetL, abs_of_pos hpos]
  simp_rw [habs]
  rw [MeasureTheory.integral_smul]
  have hLapply : ∀ q : Fin 2 → ℝ, L q = recipMatrix V T *ᵥ q := fun q ↦
    recipLinearEquiv_apply V T hV.ne' hT.ne' q
  simp_rw [hLapply]
  rfl

private lemma integral_Ico_exp_two_pi_I_int (m : ℤ) :
    ∫ t in Set.Ico (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then 1 else 0 := by
  have hIco : ∫ t in Set.Ico (0 : ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
      ∫ t in (0 : ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (t : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ico' Real.volume_singleton]
  rw [hIco]
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero hpi Complex.I_ne_zero) hmC
    rw [integral_exp_mul_complex hc]
    have hexp1 : Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * ((1 : ℝ) : ℂ)) = 1 := by
      have harg : (2 * Real.pi * Complex.I * (m : ℂ)) * ((1 : ℝ) : ℂ) =
          (m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hexp0 : Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * ((0 : ℝ) : ℂ)) = 1 := by
      simp
    rw [hexp1, hexp0, sub_self, zero_div]

/-- Normalized plane-wave orthogonality on the magnetic Brillouin zone (`main.tex:98–100, 470`):
`(|V| |T| / (2π)²) ∬_{k ∈ BZ} exp(i (V T u) · k) d²k = δ_{u, 0}` for `u ∈ ℤ²`. -/
theorem brillouinZone_planeWave_orthogonality
    (V : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hV : 0 < V.det) (hT : 0 < T.det) (u : Fin 2 → ℤ) :
    ((V.det * (T.det : ℝ)) / (2 * Real.pi) ^ 2 : ℂ) *
      (∫ k in brillouinZone V T hV.ne' hT.ne',
        Complex.exp (Complex.I * (((V * intMatToReal T) *ᵥ intVecToReal u) ⬝ᵥ k : ℝ))) =
      if u = 0 then 1 else 0 := by
  rw [setIntegral_brillouinZone_eq_unitSquare V T hV hT]
  rw [Complex.real_smul, ← mul_assoc]
  have hscale : ((V.det * (T.det : ℝ)) / (2 * Real.pi) ^ 2 : ℂ) *
      (((2 * Real.pi) ^ 2 / (V.det * (T.det : ℝ)) : ℝ) : ℂ) = 1 := by
    have hreal : ((V.det * (T.det : ℝ)) / (2 * Real.pi) ^ 2) *
        ((2 * Real.pi) ^ 2 / (V.det * (T.det : ℝ))) = 1 := by
      have hVT : V.det * (T.det : ℝ) ≠ 0 := mul_ne_zero hV.ne' (Int.cast_ne_zero.mpr hT.ne')
      have hpi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      field_simp [hVT, hpi]
    exact_mod_cast hreal
  rw [hscale, one_mul]
  have hVTunit : IsUnit ((V * intMatToReal T)ᵀ).det := by
    rw [Matrix.det_transpose, Matrix.det_mul, det_intMatToReal]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hV.ne' (Int.cast_ne_zero.mpr hT.ne'))
  have hdot : ∀ q : Fin 2 → ℝ,
      ((V * intMatToReal T) *ᵥ intVecToReal u) ⬝ᵥ (recipMatrix V T *ᵥ q) =
        (2 * Real.pi) * ((u 0 : ℝ) * q 0 + (u 1 : ℝ) * q 1) := by
    intro q
    rw [recipMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    let M := V * intMatToReal T
    let w := (Mᵀ)⁻¹ *ᵥ q
    have h1 : (M *ᵥ intVecToReal u) ⬝ᵥ w = intVecToReal u ⬝ᵥ (Mᵀ *ᵥ w) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    change (M *ᵥ intVecToReal u) ⬝ᵥ w = _
    rw [h1]
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVTunit, Matrix.one_mulVec]
    simp [dotProduct, Fin.sum_univ_two]
  simp_rw [hdot]
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmeas : Measure.map e volume = (volume : Measure (ℝ × ℝ)) := by
    exact (volume_preserving_finTwoArrow ℝ).map_eq
  have hset : e ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) =
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) := by
    ext q
    simp [e, Fin.forall_fin_two]
  let g1 : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (u 0 : ℂ) * (t : ℂ))
  let g2 : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (u 1 : ℂ) * (t : ℂ))
  have hfun : ∀ q : Fin 2 → ℝ,
      Complex.exp (Complex.I * (((2 * Real.pi) * ((u 0 : ℝ) * q 0 + (u 1 : ℝ) * q 1) : ℝ) : ℂ)) =
        g1 (e q).1 * g2 (e q).2 := by
    intro q
    have he0 : (e q).1 = q 0 := rfl
    have he1 : (e q).2 = q 1 := rfl
    dsimp only [g1, g2]
    rw [he0, he1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hfun, ← hset]
  rw [← MeasureTheory.setIntegral_map_equiv e (fun p : ℝ × ℝ ↦ g1 p.1 * g2 p.2)
    (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1), hmeas, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul g1 g2 (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1)]
  dsimp [g1, g2]
  rw [integral_Ico_exp_two_pi_I_int (u 0), integral_Ico_exp_two_pi_I_int (u 1)]
  have hu0 : (u = 0) ↔ (u 0 = 0 ∧ u 1 = 0) := by
    simp [funext_iff, Fin.forall_fin_two]
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> simp [hu0, h0, h1]

end Papers.arxiv_2410_11909
