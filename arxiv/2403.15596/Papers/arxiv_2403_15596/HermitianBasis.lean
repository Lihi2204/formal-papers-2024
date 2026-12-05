module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Karnamohit
   Ranka, Christine M. Isborn, "Incorporating memory into propagation of 1-electron reduced
   density matrices", arXiv:2403.15596, https://arxiv.org/abs/2403.15596, DOI:
   https://doi.org/10.1063/5.0223327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2403_15596.SuperoperatorSchur

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases

/-!
# Hermitian Matrix Basis, Trace Elimination, and Zero-Entry Reduction

Formalization of Section 4.4 (Definition 7 `Hbasis`, Lemma 1 `HermLem`, Propositions 3–5
`Hermitian`, `traceconstr`, `identzero`, and Appendix A.3 proofs) of
`mainREVISED.tex` (`arXiv:2403.15596v2`), proved under standard
Lean axioms, together with erratum counterexamples for Proposition 5 (`identzero`).

## Main declarations

- `Papers.arxiv_2403_15596.UpperTriPair`, `Papers.arxiv_2403_15596.upperTriEquiv`,
  `Papers.arxiv_2403_15596.card_upperTriPair`,
  `Papers.arxiv_2403_15596.nat_add_two_mul_upperTri`
- `Papers.arxiv_2403_15596.hermitianBasisElem`,
  `Papers.arxiv_2403_15596.hermitianSubmodule`, `Papers.arxiv_2403_15596.hermitianBasis`
- `Papers.arxiv_2403_15596.hermitianBasisMatrix`,
  `Papers.arxiv_2403_15596.isHermitian_iff_exists_vecCol_eq_hermitianBasisMatrix_mulVec`,
  `Papers.arxiv_2403_15596.hermitian_linear_system_equiv`
- `Papers.arxiv_2403_15596.traceReducedMatrix`, `Papers.arxiv_2403_15596.traceShiftRHS`,
  `Papers.arxiv_2403_15596.traceLiftAffine`, `Papers.arxiv_2403_15596.traceconstr_equiv`
- `Papers.arxiv_2403_15596.HermitianZeroPattern`, `Papers.arxiv_2403_15596.KeptCoords`,
  `Papers.arxiv_2403_15596.zeroReducedMatrix`, `Papers.arxiv_2403_15596.zeroLiftAffine`,
  `Papers.arxiv_2403_15596.identzero_equiv`
- `Papers.arxiv_2403_15596.identzero_erratum_last_diag_zero_counterexample`,
  `Papers.arxiv_2403_15596.identzero_erratum_single_offdiag_counterexample`

## Source correspondence

- Definition 7 (`\label{Hbasis}`) & Lemma 1 (`\label{HermLem}`): `UpperTriPair`,
  `upperTriEquiv`, `hermitianBasisElem`, `hermitianBasisElem_two`,
  `hermitianBasisElem_frobenius_ne`, `hermitianBasisElem_frobenius_self`, `hermitianSubmodule`,
  `hermitianBasis`.
- Proposition 3 (`\label{Hermitian}`, `\label{eqn:bigsys2}`): `hermitianBasisMatrix`,
  `hermitianBasisMatrix_mulVec_ofReal`, `hermitianBasisMatrix_mulVec_ofReal_inj`,
  `isHermitian_iff_exists_vecCol_eq_hermitianBasisMatrix_mulVec`,
  `hermitian_linear_system_equiv`.
- Proposition 4 (`\label{traceconstr}`, `\label{eqn:bigsys3}`): `traceReducedMatrix`,
  `traceShiftRHS`, `traceLiftAffine`, `traceLiftAffine_trace_eq_one`, `traceconstr_equiv`.
- Proposition 5 (`\label{identzero}`, `\label{eqn:bigsys4}`): `HermitianZeroPattern`,
  `KeptCoords`, `zeroReducedMatrix`, `zeroLiftAffine`, `identzero_equiv`,
  `identzero_exists_equiv`.

## Formalization notes

1. Proposition 5 (`\label{identzero}`, `\label{eqn:bigsys4}`, lines 619–627, 1000–1003) assumes the
   `N_C`-th diagonal entry was eliminated in Proposition 4 and claims deleting `D` known zero
   entries leaves width `N_C^2 - 1 - D`. For `N_C = 2` and `P = diag(1, 0)` (`a_1 = 0`, `D = 3`
   including `P_{1,1} = 0`), `2^2 - 1 - 3 = 0` yields an inconsistent zero-column system
   (`identzero_erratum_last_diag_zero_counterexample`); repairing this requires `p₀ ∉ pat.zeroDiag`.
2. Counting one off-diagonal zero `P_{0,1} = 0` as `D = 1` gives `2^2 - 1 - 1 = 2`, whereas
   Hermitian symmetry forces `P_{1,0} = 0`, leaving real dimension `1` under `trace P = 1`
   (`identzero_erratum_single_offdiag_counterexample`).
-/

public section

namespace Papers.arxiv_2403_15596

open scoped Matrix

/-! ### 1. Strictly upper-triangular index pairs and Hermitian matrix basis -/

section UpperTriangular

/-- Strictly upper-triangular index pairs `(i, j)` in `Fin N_C × Fin N_C` with `i < j`. -/
abbrev UpperTriPair (N_C : ℕ) : Type := { p : Fin N_C × Fin N_C // p.1 < p.2 }

/-- Dimension identity `N_C + 2 * (N_C * (N_C - 1) / 2) = N_C * N_C`. -/
theorem nat_add_two_mul_upperTri (N_C : ℕ) :
    N_C + 2 * (N_C * (N_C - 1) / 2) = N_C * N_C := by
  cases N_C with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hmul : (n + 1) * n = 2 * ((n + 1) * n / 2) := by
      rcases Nat.even_mul_succ_self n with ⟨k, hk⟩; have : (n + 1) * n = 2 * k := by linarith
      omega
    have hsq : (n + 1) * (n + 1) = (n + 1) + (n + 1) * n := by ring
    omega

/-- Dimension identity `N_C + N_C * (N_C - 1) / 2 = N_C * (N_C + 1) / 2`. -/
theorem nat_add_upperTri_eq (N_C : ℕ) :
    N_C + N_C * (N_C - 1) / 2 = N_C * (N_C + 1) / 2 := by
  have := nat_add_two_mul_upperTri N_C
  have : N_C * (N_C + 1) = N_C * N_C + N_C := by ring
  omega

private def upperTriFinset (N_C : ℕ) : Finset (Fin N_C × Fin N_C) :=
  Finset.univ.filter fun p : Fin N_C × Fin N_C ↦ p.1 < p.2

private lemma card_upperTriFinset_eq (N_C : ℕ) :
    (upperTriFinset N_C).card = N_C * (N_C - 1) / 2 := by
  let d := Finset.univ.filter fun p : Fin N_C × Fin N_C ↦ p.1 = p.2
  let l := Finset.univ.filter fun p : Fin N_C × Fin N_C ↦ p.2 < p.1
  have hdiag : d.card = N_C := by
    rw [show d = Finset.univ.image (fun i : Fin N_C ↦ (i, i)) from by
      ext ⟨i, j⟩; simp [d, eq_comm]]
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_univ,
      Fintype.card_fin]
  have hlow : l.card = (upperTriFinset N_C).card := by
    rw [show l = (upperTriFinset N_C).image Prod.swap from by ext ⟨i, j⟩; simp [l, upperTriFinset]]
    exact Finset.card_image_of_injective _ Prod.swap_injective
  have hd1 : Disjoint d (upperTriFinset N_C) := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [d, upperTriFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact (ne_of_lt hp2) hp1
  have hd2 : Disjoint (d ∪ upperTriFinset N_C) l := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Finset.mem_union, d, upperTriFinset, l, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp1 hp2
    rcases hp1 with h | h <;> [exact (ne_of_lt hp2).symm h; exact lt_asymm h hp2]
  have hunion : d ∪ upperTriFinset N_C ∪ l = Finset.univ := by
    ext ⟨i, j⟩; simp only [Finset.mem_union, d, upperTriFinset, l, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy i j with h | h | h <;> tauto
  have hcard : (Finset.univ : Finset (Fin N_C × Fin N_C)).card = N_C * N_C := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hsum : N_C * N_C = N_C + 2 * (upperTriFinset N_C).card := by
    rw [← hcard, ← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hdiag, hlow]; omega
  have := nat_add_two_mul_upperTri N_C; omega

/-- Number of strictly upper-triangular index pairs in an `N_C × N_C` matrix. -/
theorem card_upperTriPair (N_C : ℕ) :
    Fintype.card (UpperTriPair N_C) = N_C * (N_C - 1) / 2 := by
  rw [Fintype.card_subtype, ← card_upperTriFinset_eq N_C]; rfl

private def upperTriLexFinset (N_C : ℕ) : Finset (Fin N_C ×ₗ Fin N_C) :=
  (upperTriFinset N_C).map toLex.toEmbedding

private lemma card_upperTriLexFinset (N_C : ℕ) :
    (upperTriLexFinset N_C).card = N_C * (N_C - 1) / 2 := by
  rw [upperTriLexFinset, Finset.card_map, card_upperTriFinset_eq]

private lemma mem_upperTriLexFinset_iff {N_C : ℕ} {x : Fin N_C ×ₗ Fin N_C} :
    x ∈ upperTriLexFinset N_C ↔ (ofLex x).1 < (ofLex x).2 := by
  simp only [upperTriLexFinset, Finset.mem_map, Equiv.coe_toEmbedding, upperTriFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hp, h⟩ ↦ h ▸ hp, fun hx ↦ ⟨ofLex x, hx, toLex_ofLex x⟩⟩

/-- Lexicographic bijection between strictly upper-triangular pairs `UpperTriPair N_C` and
`Fin (N_C * (N_C - 1) / 2)`, ordering `(0,1), ..., (0,N_C-1), (1,2), ..., (N_C-2, N_C-1)`. -/
def upperTriEquiv (N_C : ℕ) : UpperTriPair N_C ≃ Fin (N_C * (N_C - 1) / 2) :=
  let e1 : UpperTriPair N_C ≃ upperTriLexFinset N_C :=
    { toFun := fun p ↦ ⟨toLex p.1, mem_upperTriLexFinset_iff.mpr p.2⟩
      invFun := fun x ↦ ⟨ofLex x.1, mem_upperTriLexFinset_iff.mp x.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  e1.trans ((upperTriLexFinset N_C).orderIsoOfFin (card_upperTriLexFinset N_C)).symm.toEquiv

/-- `(upperTriEquiv N_C).symm` is strictly monotone in lexicographic order on
`Fin N_C ×ₗ Fin N_C`. -/
theorem toLex_upperTriEquiv_symm_strictMono (N_C : ℕ) :
    StrictMono (fun k : Fin (N_C * (N_C - 1) / 2) ↦ toLex ((upperTriEquiv N_C).symm k).1) :=
  fun _ _ hab ↦ by
    simpa [upperTriEquiv] using
      ((upperTriLexFinset N_C).orderIsoOfFin (card_upperTriLexFinset N_C)).strictMono hab

@[simp] theorem upperTriEquiv_two_symm_zero :
    (upperTriEquiv 2).symm 0 = ⟨(0, 1), by decide⟩ := by
  rcases h : (upperTriEquiv 2).symm 0 with ⟨⟨a, b⟩, hab⟩
  have ha := a.isLt; have hb := b.isLt; change a.val < b.val at hab
  exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

end UpperTriangular

section HermitianBasisDefs

/-- Diagonal basis index corresponding to `i : Fin N_C`. -/
def diagIdx (N_C : ℕ) (i : Fin N_C) : Fin (N_C * N_C) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_self N_C)⟩
@[simp] theorem diagIdx_val {N_C : ℕ} (i : Fin N_C) : (diagIdx N_C i).val = i.val := by rfl
theorem diagIdx_injective (N_C : ℕ) : Function.Injective (diagIdx N_C) := fun _ _ h ↦
  Fin.ext (by simpa [diagIdx_val] using congrArg Fin.val h)

/-- Real symmetric off-diagonal basis index corresponding to `p : UpperTriPair N_C`. -/
def realOffIdx (N_C : ℕ) (p : UpperTriPair N_C) : Fin (N_C * N_C) :=
  ⟨N_C + (upperTriEquiv N_C p).val, by
    have := nat_add_two_mul_upperTri N_C; have := (upperTriEquiv N_C p).isLt; omega⟩
@[simp] theorem realOffIdx_val {N_C : ℕ} (p : UpperTriPair N_C) :
    (realOffIdx N_C p).val = N_C + (upperTriEquiv N_C p).val := by rfl
theorem realOffIdx_injective (N_C : ℕ) : Function.Injective (realOffIdx N_C) := fun _ _ h ↦
  (upperTriEquiv N_C).injective <| Fin.ext <| by
    have hv := congrArg Fin.val h; simp only [realOffIdx_val] at hv; omega

/-- Imaginary Hermitian off-diagonal basis index corresponding to `p : UpperTriPair N_C`. -/
def imagOffIdx (N_C : ℕ) (p : UpperTriPair N_C) : Fin (N_C * N_C) :=
  ⟨N_C + N_C * (N_C - 1) / 2 + (upperTriEquiv N_C p).val, by
    have := nat_add_two_mul_upperTri N_C; have := (upperTriEquiv N_C p).isLt; omega⟩
@[simp] theorem imagOffIdx_val {N_C : ℕ} (p : UpperTriPair N_C) :
    (imagOffIdx N_C p).val = N_C + N_C * (N_C - 1) / 2 + (upperTriEquiv N_C p).val := by rfl
theorem imagOffIdx_injective (N_C : ℕ) : Function.Injective (imagOffIdx N_C) := fun _ _ h ↦
  (upperTriEquiv N_C).injective <| Fin.ext <| by
    have hv := congrArg Fin.val h; simp only [imagOffIdx_val] at hv; omega

theorem diagIdx_ne_realOffIdx {N_C : ℕ} (i : Fin N_C) (p : UpperTriPair N_C) :
    diagIdx N_C i ≠ realOffIdx N_C p := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [diagIdx_val, realOffIdx_val] at hv; omega
theorem diagIdx_ne_imagOffIdx {N_C : ℕ} (i : Fin N_C) (p : UpperTriPair N_C) :
    diagIdx N_C i ≠ imagOffIdx N_C p := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [diagIdx_val, imagOffIdx_val] at hv; omega
theorem realOffIdx_ne_imagOffIdx {N_C : ℕ} (p q : UpperTriPair N_C) :
    realOffIdx N_C p ≠ imagOffIdx N_C q := fun h ↦ by
  have hv := congrArg Fin.val h; have := (upperTriEquiv N_C p).isLt
  simp only [realOffIdx_val, imagOffIdx_val] at hv; omega

/-- Partition of `Fin (N_C * N_C)` into diagonal, real off-diagonal, and imaginary off-diagonal
Hermitian basis indices. -/
def hermitianIndexEquiv (N_C : ℕ) :
    Fin N_C ⊕ UpperTriPair N_C ⊕ UpperTriPair N_C ≃ Fin (N_C * N_C) where
  toFun := Sum.elim (diagIdx N_C) (Sum.elim (realOffIdx N_C) (imagOffIdx N_C))
  invFun j :=
    let P := N_C * (N_C - 1) / 2
    have hdim : N_C + 2 * P = N_C * N_C := nat_add_two_mul_upperTri N_C
    if hj1 : j.val < N_C then Sum.inl ⟨j.val, hj1⟩
    else if hj2 : j.val < N_C + P then
      Sum.inr (Sum.inl ((upperTriEquiv N_C).symm ⟨j.val - N_C, by omega⟩))
    else Sum.inr (Sum.inr ((upperTriEquiv N_C).symm ⟨j.val - (N_C + P), by omega⟩))
  left_inv x := by
    rcases x with i | p | p <;> dsimp only [Sum.elim]
    · split_ifs with h1 <;> first | simp [diagIdx_val] | exact False.elim (h1 i.isLt)
    · split_ifs with h1 h2
      · simp only [realOffIdx_val] at h1; omega
      · congr 2; exact (upperTriEquiv N_C).symm_apply_eq.mpr <| Fin.ext (by simp)
      · have := (upperTriEquiv N_C p).isLt; simp only [realOffIdx_val] at h2; omega
    · split_ifs with h1 h2
      · simp only [imagOffIdx_val] at h1; omega
      · simp only [imagOffIdx_val] at h2; omega
      · congr 2; exact (upperTriEquiv N_C).symm_apply_eq.mpr <| Fin.ext (by simp)
  right_inv j := by
    have hdim : N_C + 2 * (N_C * (N_C - 1) / 2) = N_C * N_C := nat_add_two_mul_upperTri N_C
    by_cases hj1 : j.val < N_C
    · ext; simp [hj1, diagIdx_val]
    · by_cases hj2 : j.val < N_C + N_C * (N_C - 1) / 2
      · ext; simp [hj1, hj2, realOffIdx_val]; omega
      · ext; simp [hj1, hj2, imagOffIdx_val]; omega

/-- Canonical `j`-th Hermitian basis matrix `S^j` (`0 ≤ j < N_C^2`) from Definition 7. -/
def hermitianBasisElem (N_C : ℕ) (j : Fin (N_C * N_C)) : Matrix (Fin N_C) (Fin N_C) ℂ :=
  match (hermitianIndexEquiv N_C).symm j with
  | Sum.inl i => Matrix.single i i (1 : ℂ)
  | Sum.inr (Sum.inl p) => Matrix.single p.1.1 p.1.2 (1 : ℂ) + Matrix.single p.1.2 p.1.1 (1 : ℂ)
  | Sum.inr (Sum.inr p) =>
      Matrix.single p.1.1 p.1.2 Complex.I + Matrix.single p.1.2 p.1.1 (-Complex.I)

theorem hermitianBasisElem_def (N_C : ℕ) (j : Fin (N_C * N_C)) :
    hermitianBasisElem N_C j =
      match (hermitianIndexEquiv N_C).symm j with
      | Sum.inl i => Matrix.single i i (1 : ℂ)
      | Sum.inr (Sum.inl p) =>
          Matrix.single p.1.1 p.1.2 (1 : ℂ) + Matrix.single p.1.2 p.1.1 (1 : ℂ)
      | Sum.inr (Sum.inr p) =>
          Matrix.single p.1.1 p.1.2 Complex.I + Matrix.single p.1.2 p.1.1 (-Complex.I) := by rfl

@[simp] theorem hermitianBasisElem_diagIdx {N_C : ℕ} (i : Fin N_C) :
    hermitianBasisElem N_C (diagIdx N_C i) = Matrix.single i i (1 : ℂ) := by
  have h : (hermitianIndexEquiv N_C).symm (diagIdx N_C i) = Sum.inl i :=
    (hermitianIndexEquiv N_C).symm_apply_apply (Sum.inl i)
  rw [hermitianBasisElem_def, h]
@[simp] theorem hermitianBasisElem_realOffIdx {N_C : ℕ} (p : UpperTriPair N_C) :
    hermitianBasisElem N_C (realOffIdx N_C p) =
      Matrix.single p.1.1 p.1.2 (1 : ℂ) + Matrix.single p.1.2 p.1.1 (1 : ℂ) := by
  have h : (hermitianIndexEquiv N_C).symm (realOffIdx N_C p) = Sum.inr (Sum.inl p) :=
    (hermitianIndexEquiv N_C).symm_apply_apply (Sum.inr (Sum.inl p))
  rw [hermitianBasisElem_def, h]
@[simp] theorem hermitianBasisElem_imagOffIdx {N_C : ℕ} (p : UpperTriPair N_C) :
    hermitianBasisElem N_C (imagOffIdx N_C p) =
      Matrix.single p.1.1 p.1.2 Complex.I + Matrix.single p.1.2 p.1.1 (-Complex.I) := by
  have h : (hermitianIndexEquiv N_C).symm (imagOffIdx N_C p) = Sum.inr (Sum.inr p) :=
    (hermitianIndexEquiv N_C).symm_apply_apply (Sum.inr (Sum.inr p))
  rw [hermitianBasisElem_def, h]

/-- Explicit `N_C = 2` check for Definition 7 (`Hbasis`). -/
theorem hermitianBasisElem_two :
    hermitianBasisElem 2 0 = !![(1 : ℂ), 0; 0, 0] ∧
    hermitianBasisElem 2 1 = !![(0 : ℂ), 0; 0, 1] ∧
    hermitianBasisElem 2 2 = !![(0 : ℂ), 1; 1, 0] ∧
    hermitianBasisElem 2 3 = !![(0 : ℂ), Complex.I; -Complex.I, 0] := by
  have hp : ∀ k : Fin (2 * (2 - 1) / 2), k = 0 := fun k ↦ Fin.ext (by omega)
  have h0 : hermitianBasisElem 2 0 = Matrix.single (0 : Fin 2) 0 (1 : ℂ) :=
    hermitianBasisElem_diagIdx (N_C := 2) 0
  have h1 : hermitianBasisElem 2 1 = Matrix.single (1 : Fin 2) 1 (1 : ℂ) :=
    hermitianBasisElem_diagIdx (N_C := 2) 1
  have h2 : hermitianBasisElem 2 2 =
      Matrix.single (0 : Fin 2) 1 (1 : ℂ) + Matrix.single (1 : Fin 2) 0 (1 : ℂ) := by
    rw [show (2 : Fin (2 * 2)) = realOffIdx 2 ⟨(0, 1), by decide⟩ from
      Fin.ext (by simp [realOffIdx_val, hp _]), hermitianBasisElem_realOffIdx]
  have h3 : hermitianBasisElem 2 3 =
      Matrix.single (0 : Fin 2) 1 Complex.I + Matrix.single (1 : Fin 2) 0 (-Complex.I) := by
    rw [show (3 : Fin (2 * 2)) = imagOffIdx 2 ⟨(0, 1), by decide⟩ from
      Fin.ext (by simp [imagOffIdx_val, hp _]), hermitianBasisElem_imagOffIdx]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3]

private lemma conjTranspose_single {m n : Type*} [DecidableEq m] [DecidableEq n]
    (a : m) (b : n) (c : ℂ) : (Matrix.single a b c)ᴴ = Matrix.single b a (star c) := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  split_ifs with h1 h2 h3 <;> simp_all

/-- Every basis matrix `hermitianBasisElem N_C j` is Hermitian. -/
theorem hermitianBasisElem_isHermitian (N_C : ℕ) (j : Fin (N_C * N_C)) :
    (hermitianBasisElem N_C j).IsHermitian := by
  obtain ⟨x, rfl⟩ := (hermitianIndexEquiv N_C).surjective j
  rcases x with i | p | p <;> dsimp only [hermitianIndexEquiv, Equiv.coe_fn_mk, Sum.elim]
  · rw [hermitianBasisElem_diagIdx]; change (Matrix.single i i (1 : ℂ))ᴴ = _
    rw [conjTranspose_single, star_one]
  · rw [hermitianBasisElem_realOffIdx]
    rw [show Matrix.single p.1.2 p.1.1 (1 : ℂ) = (Matrix.single p.1.1 p.1.2 (1 : ℂ))ᴴ from by
      rw [conjTranspose_single, star_one]]
    exact Matrix.isHermitian_add_transpose_self _
  · rw [hermitianBasisElem_imagOffIdx]
    rw [show Matrix.single p.1.2 p.1.1 (-Complex.I) =
      (Matrix.single p.1.1 p.1.2 Complex.I)ᴴ from by
        rw [conjTranspose_single, Complex.star_def, Complex.conj_I]]
    exact Matrix.isHermitian_add_transpose_self _

private lemma trace_pair_mul {N_C : ℕ} (a b : Fin N_C) (c₁ c₂ : ℂ)
    (B : Matrix (Fin N_C) (Fin N_C) ℂ) :
    ((Matrix.single a b c₁ + Matrix.single b a c₂) * B).trace = c₁ * B b a + c₂ * B a b := by
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul, Matrix.trace_single_mul]
  simp [smul_eq_mul]

private lemma trace_diag_mul_pair {N_C : ℕ} (i : Fin N_C) (p : UpperTriPair N_C) (c₁ c₂ : ℂ) :
    (Matrix.single i i (1 : ℂ) *
      (Matrix.single p.1.1 p.1.2 c₁ + Matrix.single p.1.2 p.1.1 c₂)).trace = 0 := by
  rw [Matrix.trace_single_mul]; have hne := ne_of_lt p.2
  have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h ↦ hne (h.1.trans h.2.symm)
  have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h ↦ hne (h.2.trans h.1.symm)
  simp [h1, h2]

private lemma trace_pair_mul_pair_ne {N_C : ℕ} {p q : UpperTriPair N_C} (hpq : p ≠ q)
    (c₁ c₂ d₁ d₂ : ℂ) :
    ((Matrix.single p.1.1 p.1.2 c₁ + Matrix.single p.1.2 p.1.1 c₂) *
      (Matrix.single q.1.1 q.1.2 d₁ + Matrix.single q.1.2 q.1.1 d₂)).trace = 0 := by
  rw [trace_pair_mul]
  have h1 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := fun h ↦ lt_asymm p.2 (h.1 ▸ h.2 ▸ q.2)
  have h2 : ¬ (q.1.2 = p.1.2 ∧ q.1.1 = p.1.1) :=
    fun h ↦ hpq (Subtype.ext (Prod.ext h.2.symm h.1.symm))
  have h3 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) :=
    fun h ↦ hpq (Subtype.ext (Prod.ext h.1.symm h.2.symm))
  have h4 : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := fun h ↦ lt_asymm p.2 (h.1 ▸ h.2 ▸ q.2)
  simp [h1, h2, h3, h4]

/-- Distinct basis matrices `hermitianBasisElem N_C j` (`j ≠ k`) are orthogonal in the complex
Frobenius inner product. -/
theorem hermitianBasisElem_trace_conjTranspose_mul_ne {N_C : ℕ} {j k : Fin (N_C * N_C)}
    (hjk : j ≠ k) :
    ((hermitianBasisElem N_C j)ᴴ * hermitianBasisElem N_C k).trace = 0 := by
  rw [(hermitianBasisElem_isHermitian N_C j).eq]
  obtain ⟨x, rfl⟩ := (hermitianIndexEquiv N_C).surjective j
  obtain ⟨y, rfl⟩ := (hermitianIndexEquiv N_C).surjective k
  have hxy : x ≠ y := fun h ↦ hjk (congrArg (hermitianIndexEquiv N_C) h)
  rcases x with i | p | p <;> rcases y with i' | q | q <;>
    dsimp only [hermitianIndexEquiv, Equiv.coe_fn_mk, Sum.elim]
  · have hii : i ≠ i' := fun h ↦ hxy (congrArg Sum.inl h)
    rw [hermitianBasisElem_diagIdx, hermitianBasisElem_diagIdx, Matrix.trace_single_mul]
    simp [hii.symm]
  · rw [hermitianBasisElem_diagIdx, hermitianBasisElem_realOffIdx]; exact trace_diag_mul_pair ..
  · rw [hermitianBasisElem_diagIdx, hermitianBasisElem_imagOffIdx]; exact trace_diag_mul_pair ..
  · rw [Matrix.trace_mul_comm, hermitianBasisElem_diagIdx, hermitianBasisElem_realOffIdx]
    exact trace_diag_mul_pair ..
  · rw [hermitianBasisElem_realOffIdx, hermitianBasisElem_realOffIdx]
    exact trace_pair_mul_pair_ne (fun h ↦ hxy (congrArg (Sum.inr ∘ Sum.inl) h)) ..
  · rw [hermitianBasisElem_realOffIdx, hermitianBasisElem_imagOffIdx]
    by_cases hpq : p = q
    · subst hpq; rw [trace_pair_mul]; have hne := ne_of_lt p.2; simp [hne, hne.symm]
    · exact trace_pair_mul_pair_ne hpq ..
  · rw [Matrix.trace_mul_comm, hermitianBasisElem_diagIdx, hermitianBasisElem_imagOffIdx]
    exact trace_diag_mul_pair ..
  · rw [hermitianBasisElem_imagOffIdx, hermitianBasisElem_realOffIdx]
    by_cases hpq : p = q
    · subst hpq; rw [trace_pair_mul]; have hne := ne_of_lt p.2; simp [hne, hne.symm]
    · exact trace_pair_mul_pair_ne hpq ..
  · rw [hermitianBasisElem_imagOffIdx, hermitianBasisElem_imagOffIdx]
    exact trace_pair_mul_pair_ne (fun h ↦ hxy (congrArg (Sum.inr ∘ Sum.inr) h)) ..

/-- Frobenius inner product orthogonality of distinct Hermitian basis matrices (`re` part). -/
theorem hermitianBasisElem_frobenius_ne {N_C : ℕ} {j k : Fin (N_C * N_C)} (hjk : j ≠ k) :
    (((hermitianBasisElem N_C j)ᴴ * hermitianBasisElem N_C k).trace).re = 0 := by
  rw [hermitianBasisElem_trace_conjTranspose_mul_ne hjk, Complex.zero_re]

/-- Squared Frobenius norm of `hermitianBasisElem N_C j`: `1` on the diagonal and `2` off the
diagonal, hence always strictly positive. -/
theorem hermitianBasisElem_frobenius_self {N_C : ℕ} (j : Fin (N_C * N_C)) :
    (((hermitianBasisElem N_C j)ᴴ * hermitianBasisElem N_C j).trace).re =
      if j.val < N_C then 1 else 2 := by
  rw [(hermitianBasisElem_isHermitian N_C j).eq]
  obtain ⟨x, rfl⟩ := (hermitianIndexEquiv N_C).surjective j
  rcases x with i | p | p
  · have hlt : ((hermitianIndexEquiv N_C) (Sum.inl i)).val < N_C := i.isLt
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]
    change ((hermitianBasisElem N_C (diagIdx N_C i) *
      hermitianBasisElem N_C (diagIdx N_C i)).trace).re = 1
    rw [hermitianBasisElem_diagIdx, Matrix.trace_single_mul, Matrix.single_apply_same]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ by
      change (realOffIdx N_C p).val < N_C at h; simp [realOffIdx_val] at h]
    change ((hermitianBasisElem N_C (realOffIdx N_C p) *
      hermitianBasisElem N_C (realOffIdx N_C p)).trace).re = 2
    rw [hermitianBasisElem_realOffIdx, trace_pair_mul]
    have hne := ne_of_lt p.2; simp [hne, hne.symm]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ by
      change (imagOffIdx N_C p).val < N_C at h; simp [imagOffIdx_val] at h; omega]
    change ((hermitianBasisElem N_C (imagOffIdx N_C p) *
      hermitianBasisElem N_C (imagOffIdx N_C p)).trace).re = 2
    rw [hermitianBasisElem_imagOffIdx, trace_pair_mul]
    have hne := ne_of_lt p.2; simp [hne, hne.symm]; norm_num

theorem hermitianBasisElem_frobenius_self_pos {N_C : ℕ} (j : Fin (N_C * N_C)) :
    0 < (((hermitianBasisElem N_C j)ᴴ * hermitianBasisElem N_C j).trace).re := by
  rw [hermitianBasisElem_frobenius_self]; split_ifs <;> norm_num

/-- Real linear independence of `{S^j}` directly from Frobenius orthogonality. -/
theorem hermitianBasisElem_linearIndependent (N_C : ℕ) :
    LinearIndependent ℝ (hermitianBasisElem N_C) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have htr : (((hermitianBasisElem N_C k)ᴴ *
      ∑ j : Fin (N_C * N_C), c j • hermitianBasisElem N_C j).trace).re = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  rw [Matrix.mul_sum, Matrix.trace_sum] at htr
  simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_sum] at htr
  have hre : (∑ j : Fin (N_C * N_C),
      ((c j : ℂ) * ((hermitianBasisElem N_C k)ᴴ * hermitianBasisElem N_C j).trace).re) =
      c k * (((hermitianBasisElem N_C k)ᴴ * hermitianBasisElem N_C k).trace).re := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
      simp [Complex.mul_re, hermitianBasisElem_frobenius_ne hjk.symm]) (by simp)]
    simp [Complex.mul_re]
  rw [hre] at htr
  exact (mul_eq_zero.mp htr).resolve_right (ne_of_gt (hermitianBasisElem_frobenius_self_pos k))

/-- Explicit real coordinate vector of an `N_C × N_C` matrix with respect to the Hermitian basis. -/
def hermitianCoords (N_C : ℕ) (Z : Matrix (Fin N_C) (Fin N_C) ℂ) : Fin (N_C * N_C) → ℝ := fun j ↦
  match (hermitianIndexEquiv N_C).symm j with
  | Sum.inl i => (Z i i).re
  | Sum.inr (Sum.inl p) => (Z p.1.1 p.1.2).re
  | Sum.inr (Sum.inr p) => (Z p.1.1 p.1.2).im

theorem hermitianCoords_def (N_C : ℕ) (Z : Matrix (Fin N_C) (Fin N_C) ℂ) :
    hermitianCoords N_C Z = fun j ↦
      match (hermitianIndexEquiv N_C).symm j with
      | Sum.inl i => (Z i i).re
      | Sum.inr (Sum.inl p) => (Z p.1.1 p.1.2).re
      | Sum.inr (Sum.inr p) => (Z p.1.1 p.1.2).im := by rfl

@[simp] theorem hermitianCoords_diagIdx {N_C : ℕ} (Z : Matrix (Fin N_C) (Fin N_C) ℂ)
    (i : Fin N_C) : hermitianCoords N_C Z (diagIdx N_C i) = (Z i i).re := by
  have h : (hermitianIndexEquiv N_C).symm (diagIdx N_C i) = Sum.inl i :=
    (hermitianIndexEquiv N_C).symm_apply_apply (Sum.inl i)
  rw [hermitianCoords_def]; dsimp only; rw [h]

@[simp] theorem hermitianCoords_realOffIdx {N_C : ℕ} (Z : Matrix (Fin N_C) (Fin N_C) ℂ)
    (p : UpperTriPair N_C) : hermitianCoords N_C Z (realOffIdx N_C p) = (Z p.1.1 p.1.2).re := by
  have h : (hermitianIndexEquiv N_C).symm (realOffIdx N_C p) = Sum.inr (Sum.inl p) :=
    (hermitianIndexEquiv N_C).symm_apply_apply (Sum.inr (Sum.inl p))
  rw [hermitianCoords_def]; dsimp only; rw [h]

@[simp] theorem hermitianCoords_imagOffIdx {N_C : ℕ} (Z : Matrix (Fin N_C) (Fin N_C) ℂ)
    (p : UpperTriPair N_C) : hermitianCoords N_C Z (imagOffIdx N_C p) = (Z p.1.1 p.1.2).im := by
  have h : (hermitianIndexEquiv N_C).symm (imagOffIdx N_C p) = Sum.inr (Sum.inr p) :=
    (hermitianIndexEquiv N_C).symm_apply_apply (Sum.inr (Sum.inr p))
  rw [hermitianCoords_def]; dsimp only; rw [h]

private lemma sum_diagIdx_smul_apply {N_C : ℕ} (x : Fin (N_C * N_C) → ℝ) (a b : Fin N_C) :
    (∑ i : Fin N_C, (x (diagIdx N_C i) • hermitianBasisElem N_C (diagIdx N_C i)) a b) =
      if a = b then (x (diagIdx N_C a) : ℂ) else 0 := by
  split_ifs with hab
  · subst hab; rw [Finset.sum_eq_single a]
    · simp [hermitianBasisElem_diagIdx, Complex.real_smul]
    · intro i _ hi; simp [hermitianBasisElem_diagIdx, hi]
    · simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : ¬ (i = a ∧ i = b) := fun h ↦ hab (h.1.symm.trans h.2)
    simp [hermitianBasisElem_diagIdx, hne]

private lemma sum_upperTri_pair_apply {N_C : ℕ} (c₁ c₂ : UpperTriPair N_C → ℂ) (a b : Fin N_C) :
    (∑ p : UpperTriPair N_C,
        (Matrix.single p.1.1 p.1.2 (c₁ p) + Matrix.single p.1.2 p.1.1 (c₂ p)) a b) =
      if hlt : a < b then c₁ ⟨(a, b), hlt⟩
      else if hgt : b < a then c₂ ⟨(b, a), hgt⟩ else 0 := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [Finset.sum_eq_single ⟨(a, b), hlt⟩ (fun p _ hp ↦ by
      have h1 : ¬ (p.1.1 = a ∧ p.1.2 = b) := fun h ↦ hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = a ∧ p.1.1 = b) := fun h ↦ lt_asymm hlt (h.1 ▸ h.2 ▸ p.2)
      simp [h1, h2]) (by simp)]
    simp [hlt, ne_of_lt hlt]
  · simp only [lt_irrefl, ↓reduceDIte]
    refine Finset.sum_eq_zero fun p _ ↦ ?_; have hne := ne_of_lt p.2
    simp [show ¬ (p.1.1 = a ∧ p.1.2 = a) from fun h ↦ hne (h.1.trans h.2.symm),
      show ¬ (p.1.2 = a ∧ p.1.1 = a) from fun h ↦ hne (h.2.trans h.1.symm)]
  · rw [Finset.sum_eq_single ⟨(b, a), hgt⟩ (fun p _ hp ↦ by
      have h1 : ¬ (p.1.1 = a ∧ p.1.2 = b) := fun h ↦ lt_asymm hgt (h.1 ▸ h.2 ▸ p.2)
      have h2 : ¬ (p.1.2 = a ∧ p.1.1 = b) := fun h ↦ hp (Subtype.ext (Prod.ext h.2 h.1))
      simp [h1, h2]) (by simp)]
    simp [lt_asymm hgt, hgt, ne_of_lt hgt]

/-- Entrywise expansion of `∑ j, x j • hermitianBasisElem N_C j` for `x : Fin (N_C^2) → ℝ`. -/
theorem sum_smul_hermitianBasisElem_apply {N_C : ℕ} (x : Fin (N_C * N_C) → ℝ) (a b : Fin N_C) :
    (∑ j : Fin (N_C * N_C), x j • hermitianBasisElem N_C j) a b =
      if hlt : a < b then
        (x (realOffIdx N_C ⟨(a, b), hlt⟩) : ℂ) +
          (x (imagOffIdx N_C ⟨(a, b), hlt⟩) : ℂ) * Complex.I
      else if hgt : b < a then
        (x (realOffIdx N_C ⟨(b, a), hgt⟩) : ℂ) -
          (x (imagOffIdx N_C ⟨(b, a), hgt⟩) : ℂ) * Complex.I
      else (x (diagIdx N_C a) : ℂ) := by
  rw [Matrix.sum_apply, ← (hermitianIndexEquiv N_C).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  dsimp only [hermitianIndexEquiv, Equiv.coe_fn_mk, Sum.elim]
  have hr : (∑ p : UpperTriPair N_C,
      (x (realOffIdx N_C p) • hermitianBasisElem N_C (realOffIdx N_C p)) a b) =
      ∑ p : UpperTriPair N_C,
        (Matrix.single p.1.1 p.1.2 (x (realOffIdx N_C p) : ℂ) +
          Matrix.single p.1.2 p.1.1 (x (realOffIdx N_C p) : ℂ)) a b :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp only [hermitianBasisElem_realOffIdx, Matrix.smul_apply, Matrix.add_apply,
        Matrix.single_apply, Complex.real_smul]; split_ifs <;> ring
  have hi : (∑ p : UpperTriPair N_C,
      (x (imagOffIdx N_C p) • hermitianBasisElem N_C (imagOffIdx N_C p)) a b) =
      ∑ p : UpperTriPair N_C,
        (Matrix.single p.1.1 p.1.2 ((x (imagOffIdx N_C p) : ℂ) * Complex.I) +
          Matrix.single p.1.2 p.1.1 (-((x (imagOffIdx N_C p) : ℂ) * Complex.I))) a b :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp only [hermitianBasisElem_imagOffIdx, Matrix.smul_apply, Matrix.add_apply,
        Matrix.single_apply, Complex.real_smul]; split_ifs <;> ring
  rw [sum_diagIdx_smul_apply, hr, hi, sum_upperTri_pair_apply, sum_upperTri_pair_apply]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [hlt, ne_of_lt hlt]
  · simp
  · simp [lt_asymm hgt, hgt, (ne_of_lt hgt).symm]; ring

/-- Every real linear combination of `hermitianBasisElem N_C` is Hermitian. -/
theorem sum_smul_hermitianBasisElem_isHermitian {N_C : ℕ} (x : Fin (N_C * N_C) → ℝ) :
    (∑ j : Fin (N_C * N_C), x j • hermitianBasisElem N_C j).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b ↦ ?_
  rw [sum_smul_hermitianBasisElem_apply, sum_smul_hermitianBasisElem_apply]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [hlt, lt_asymm hlt]
  · simp
  · simp [hgt, lt_asymm hgt, sub_eq_add_neg]

@[simp] theorem hermitianCoords_sum_smul {N_C : ℕ} (x : Fin (N_C * N_C) → ℝ) :
    hermitianCoords N_C (∑ j : Fin (N_C * N_C), x j • hermitianBasisElem N_C j) = x := by
  ext k; obtain ⟨y, rfl⟩ := (hermitianIndexEquiv N_C).surjective k
  rcases y with i | p | p <;> dsimp only [hermitianIndexEquiv, Equiv.coe_fn_mk, Sum.elim]
  · rw [hermitianCoords_diagIdx, sum_smul_hermitianBasisElem_apply]; simp
  · rw [hermitianCoords_realOffIdx, sum_smul_hermitianBasisElem_apply]; simp [p.2]
  · rw [hermitianCoords_imagOffIdx, sum_smul_hermitianBasisElem_apply]; simp [p.2]

/-- Any Hermitian matrix `Z` equals `∑ j, hermitianCoords N_C Z j • hermitianBasisElem N_C j`. -/
theorem sum_hermitianCoords_smul_eq {N_C : ℕ} {Z : Matrix (Fin N_C) (Fin N_C) ℂ}
    (hZ : Z.IsHermitian) :
    ∑ j : Fin (N_C * N_C), hermitianCoords N_C Z j • hermitianBasisElem N_C j = Z := by
  ext a b; rw [sum_smul_hermitianBasisElem_apply]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp only [hlt, ↓reduceDIte, hermitianCoords_realOffIdx, hermitianCoords_imagOffIdx]
    exact Complex.re_add_im (Z a b)
  · simp only [lt_irrefl, ↓reduceDIte, hermitianCoords_diagIdx]
    have him : (Z a a).im = 0 := by
      have := congrArg Complex.im (hZ.apply a a); simp at this; linarith
    apply Complex.ext <;> simp [him]
  · simp only [lt_asymm hgt, hgt, ↓reduceDIte, hermitianCoords_realOffIdx,
      hermitianCoords_imagOffIdx]
    rw [← hZ.apply a b]; apply Complex.ext <;> simp

/-- Trace of a real linear combination of `hermitianBasisElem N_C` equals the sum of its diagonal
coordinates. -/
theorem trace_sum_smul_hermitianBasisElem {N_C : ℕ} (x : Fin (N_C * N_C) → ℝ) :
    (∑ j : Fin (N_C * N_C), x j • hermitianBasisElem N_C j).trace =
      ((∑ i : Fin N_C, x (diagIdx N_C i) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, sum_smul_hermitianBasisElem_apply, lt_irrefl,
    ↓reduceDIte, Complex.ofReal_sum]

/-- Real vector space `ℍ` of `N_C × N_C` complex Hermitian matrices. -/
def hermitianSubmodule (N_C : ℕ) : Submodule ℝ (Matrix (Fin N_C) (Fin N_C) ℂ) where
  carrier := { Z | Z.IsHermitian }
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' c _ hA := hA.smul (star_trivial c)

@[simp, grind =] theorem mem_hermitianSubmodule {N_C : ℕ} (Z : Matrix (Fin N_C) (Fin N_C) ℂ) :
    Z ∈ hermitianSubmodule N_C ↔ Z.IsHermitian := by rfl

/-- Real linear equivalence between `hermitianSubmodule N_C` and `Fin (N_C * N_C) → ℝ`. -/
noncomputable def hermitianEquiv (N_C : ℕ) :
    hermitianSubmodule N_C ≃ₗ[ℝ] (Fin (N_C * N_C) → ℝ) where
  toFun Z := hermitianCoords N_C Z.1
  map_add' A B := by
    ext j; rw [hermitianCoords_def, hermitianCoords_def, hermitianCoords_def]
    dsimp only [Submodule.coe_add, Matrix.add_apply, Pi.add_apply]
    rcases (hermitianIndexEquiv N_C).symm j with i | p | p <;> simp
  map_smul' c A := by
    ext j; rw [hermitianCoords_def, hermitianCoords_def]
    dsimp only [Submodule.coe_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
      Complex.real_smul]
    rcases (hermitianIndexEquiv N_C).symm j with i | p | p <;> simp [smul_eq_mul]
  invFun x :=
    ⟨∑ j : Fin (N_C * N_C), x j • hermitianBasisElem N_C j,
      sum_smul_hermitianBasisElem_isHermitian x⟩
  left_inv Z := by ext a b; exact congrFun (congrFun (sum_hermitianCoords_smul_eq Z.2) a) b
  right_inv x := hermitianCoords_sum_smul x

/-- **Lemma 1 (`HermLem`)**: `S = {S^j}_{j=0}^{N_C^2 - 1}` is a basis for
`hermitianSubmodule N_C`. -/
noncomputable def hermitianBasis (N_C : ℕ) :
    Module.Basis (Fin (N_C * N_C)) ℝ (hermitianSubmodule N_C) :=
  Module.Basis.ofEquivFun (hermitianEquiv N_C)

@[simp] theorem hermitianBasis_apply (N_C : ℕ) (j : Fin (N_C * N_C)) :
    ((hermitianBasis N_C j : hermitianSubmodule N_C) : Matrix (Fin N_C) (Fin N_C) ℂ) =
      hermitianBasisElem N_C j := by
  simp only [hermitianBasis, Module.Basis.coe_ofEquivFun]
  change (∑ k : Fin (N_C * N_C),
    (Pi.single j (1 : ℝ) : Fin (N_C * N_C) → ℝ) k • hermitianBasisElem N_C k) = _
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]; simp

@[simp] theorem hermitianBasis_repr_apply (N_C : ℕ) (Z : hermitianSubmodule N_C)
    (j : Fin (N_C * N_C)) : (hermitianBasis N_C).repr Z j = hermitianCoords N_C Z.1 j := by rfl

/-- `dim_ℝ ℍ = N_C^2`. -/
theorem hermitianSubmodule_finrank (N_C : ℕ) :
    Module.finrank ℝ (hermitianSubmodule N_C) = N_C * N_C := by
  rw [Module.finrank_eq_card_basis (hermitianBasis N_C), Fintype.card_fin]

/-- Spanning property of `hermitianBasisElem N_C` over `ℝ`. -/
theorem hermitianSubmodule_span_eq_top (N_C : ℕ) :
    Submodule.span ℝ (Set.range (hermitianBasis N_C)) = ⊤ :=
  (hermitianBasis N_C).span_eq

end HermitianBasisDefs

/-! ### 2. Real vectorization of Hermitian matrices (Proposition 3) -/

section RealVectorization

/-- Basis matrix `\widetilde{S}` of size `N_C^2 × N_C^2` whose `j`-th column is
`vecCol (hermitianBasisElem N_C j)`. -/
def hermitianBasisMatrix (N_C : ℕ) : Matrix (Fin N_C × Fin N_C) (Fin (N_C * N_C)) ℂ :=
  Matrix.of fun row j ↦ vecCol (hermitianBasisElem N_C j) row

theorem hermitianBasisMatrix_def (N_C : ℕ) :
    hermitianBasisMatrix N_C = Matrix.of fun row j ↦ vecCol (hermitianBasisElem N_C j) row := by
  rfl

@[simp, grind =] theorem hermitianBasisMatrix_apply (N_C : ℕ) (row : Fin N_C × Fin N_C)
    (j : Fin (N_C * N_C)) :
    hermitianBasisMatrix N_C row j = vecCol (hermitianBasisElem N_C j) row := by rfl

theorem hermitianBasisMatrix_mulVec_ofReal {N_C : ℕ} (x : Fin (N_C * N_C) → ℝ) :
    hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x) =
      vecCol (∑ j : Fin (N_C * N_C), x j • hermitianBasisElem N_C j) := by
  ext ⟨c, r⟩
  simp only [Matrix.mulVec, dotProduct, hermitianBasisMatrix_apply, vecCol_apply,
    Function.comp_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, mul_comm]

theorem unvecCol_hermitianBasisMatrix_mulVec_ofReal {N_C : ℕ} (x : Fin (N_C * N_C) → ℝ) :
    unvecCol (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x)) =
      ∑ j : Fin (N_C * N_C), x j • hermitianBasisElem N_C j := by
  rw [hermitianBasisMatrix_mulVec_ofReal, unvecCol_vecCol]

theorem unvecCol_hermitianBasisMatrix_mulVec_ofReal_isHermitian {N_C : ℕ}
    (x : Fin (N_C * N_C) → ℝ) :
    (unvecCol (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x))).IsHermitian := by
  rw [unvecCol_hermitianBasisMatrix_mulVec_ofReal]; exact sum_smul_hermitianBasisElem_isHermitian x

/-- Injectivity of `x ↦ hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x)` over `ℝ`. -/
theorem hermitianBasisMatrix_mulVec_ofReal_inj (N_C : ℕ) :
    Function.Injective (fun x : Fin (N_C * N_C) → ℝ ↦
      hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x)) := by
  intro x y hxy; have hmat := congrArg unvecCol hxy
  rw [unvecCol_hermitianBasisMatrix_mulVec_ofReal,
    unvecCol_hermitianBasisMatrix_mulVec_ofReal] at hmat
  have hlin := (Fintype.linearIndependent_iff.mp (hermitianBasisElem_linearIndependent N_C))
    (x - y) (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact hmat)
  ext k; exact sub_eq_zero.mp (hlin k)

/-- A matrix `P` is Hermitian iff `vecCol P = \widetilde{S} x` for some `x ∈ ℝ^{N_C^2}`. -/
theorem isHermitian_iff_exists_vecCol_eq_hermitianBasisMatrix_mulVec {N_C : ℕ}
    (P : Matrix (Fin N_C) (Fin N_C) ℂ) :
    P.IsHermitian ↔
      ∃ x : Fin (N_C * N_C) → ℝ,
        vecCol P = hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x) := by
  constructor
  · intro hP; refine ⟨hermitianCoords N_C P, ?_⟩
    rw [hermitianBasisMatrix_mulVec_ofReal, sum_hermitianCoords_smul_eq hP]
  · rintro ⟨x, hx⟩
    rw [show P = unvecCol (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x)) from by
      rw [← hx, unvecCol_vecCol]]
    exact unvecCol_hermitianBasisMatrix_mulVec_ofReal_isHermitian x

/-- **Proposition 3 (`Hermitian`, `eqn:bigsys2`)**: solving `M *ᵥ vecCol P = q` over Hermitian
`P` is equivalent to solving `(M * hermitianBasisMatrix N_C) *ᵥ (Complex.ofReal ∘ x) = q` over
`x : Fin (N_C * N_C) → ℝ`. -/
theorem hermitian_linear_system_equiv {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (q : rIdx → ℂ) :
    (∃ P : Matrix (Fin N_C) (Fin N_C) ℂ, P.IsHermitian ∧ M *ᵥ vecCol P = q) ↔
      ∃ x : Fin (N_C * N_C) → ℝ,
        (M * hermitianBasisMatrix N_C) *ᵥ (Complex.ofReal ∘ x) = q := by
  constructor
  · rintro ⟨P, hP, hMq⟩
    obtain ⟨x, hx⟩ := (isHermitian_iff_exists_vecCol_eq_hermitianBasisMatrix_mulVec P).mp hP
    exact ⟨x, by rw [← Matrix.mulVec_mulVec, ← hx, hMq]⟩
  · rintro ⟨x, hx⟩
    refine ⟨unvecCol (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x)),
      unvecCol_hermitianBasisMatrix_mulVec_ofReal_isHermitian x, ?_⟩
    rw [vecCol_unvecCol, Matrix.mulVec_mulVec, hx]

end RealVectorization

/-! ### 3. Preserving constant trace (Proposition 4) -/

section TraceConstraint

/-- Embed `Fin (N_C * N_C - 1)` into `Fin (N_C * N_C)` by skipping the diagonal pivot `p₀`. -/
def insertCoord {N_C : ℕ} (p₀ : Fin N_C) (j : Fin (N_C * N_C - 1)) : Fin (N_C * N_C) :=
  have h1 : 1 ≤ N_C * N_C := Nat.mul_pos p₀.pos p₀.pos
  if hj : j.val < p₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
theorem insertCoord_val {N_C : ℕ} (p₀ : Fin N_C) (j : Fin (N_C * N_C - 1)) :
    (insertCoord p₀ j).val = if j.val < p₀.val then j.val else j.val + 1 := by
  dsimp only [insertCoord]; split_ifs <;> rfl
theorem insertCoord_lt_iff {N_C : ℕ} (p₀ : Fin N_C) (j : Fin (N_C * N_C - 1)) :
    (insertCoord p₀ j).val < N_C ↔ j.val < N_C - 1 := by
  rw [insertCoord_val]; have hp := p₀.isLt; have h0 : 0 < N_C := p₀.pos; split_ifs <;> omega
theorem insertCoord_ne_diagIdx {N_C : ℕ} (p₀ : Fin N_C) (j : Fin (N_C * N_C - 1)) :
    insertCoord p₀ j ≠ diagIdx N_C p₀ := by
  intro h; have hv := congrArg Fin.val h; rw [insertCoord_val, diagIdx_val] at hv
  split_ifs at hv <;> omega
theorem insertCoord_injective {N_C : ℕ} (p₀ : Fin N_C) : Function.Injective (insertCoord p₀) := by
  intro a b hab; have hv := congrArg Fin.val hab
  rw [insertCoord_val, insertCoord_val] at hv; ext; split_ifs at hv <;> omega

/-- Delete the diagonal pivot coordinate `p₀` from `x : Fin (N_C * N_C) → ℝ`. -/
def restrictCoord {N_C : ℕ} (p₀ : Fin N_C) (x : Fin (N_C * N_C) → ℝ) :
    Fin (N_C * N_C - 1) → ℝ := fun j ↦ x (insertCoord p₀ j)
theorem restrictCoord_def {N_C : ℕ} (p₀ : Fin N_C) (x : Fin (N_C * N_C) → ℝ) :
    restrictCoord p₀ x = fun j ↦ x (insertCoord p₀ j) := by rfl
@[simp, grind =] theorem restrictCoord_apply {N_C : ℕ} (p₀ : Fin N_C)
    (x : Fin (N_C * N_C) → ℝ) (j : Fin (N_C * N_C - 1)) :
    restrictCoord p₀ x j = x (insertCoord p₀ j) := by rfl

/-- Affine lift from `Fin (N_C * N_C - 1) → ℝ` back to `Fin (N_C * N_C) → ℝ`, setting coordinate
`p₀` to `1 - ∑_{i ≠ p₀} x_i`. -/
def traceLiftAffine {N_C : ℕ} (p₀ : Fin N_C) (xRed : Fin (N_C * N_C - 1) → ℝ) :
    Fin (N_C * N_C) → ℝ := fun k ↦
  if k = diagIdx N_C p₀ then 1 - ∑ j : Fin (N_C * N_C - 1), if j.val < N_C - 1 then xRed j else 0
  else ∑ j : Fin (N_C * N_C - 1), if insertCoord p₀ j = k then xRed j else 0
theorem traceLiftAffine_def {N_C : ℕ} (p₀ : Fin N_C) (xRed : Fin (N_C * N_C - 1) → ℝ) :
    traceLiftAffine p₀ xRed = fun k ↦
      if k = diagIdx N_C p₀ then
        1 - ∑ j : Fin (N_C * N_C - 1), if j.val < N_C - 1 then xRed j else 0
      else ∑ j : Fin (N_C * N_C - 1), if insertCoord p₀ j = k then xRed j else 0 := by rfl
@[simp] theorem traceLiftAffine_diagIdx {N_C : ℕ} (p₀ : Fin N_C)
    (xRed : Fin (N_C * N_C - 1) → ℝ) :
    traceLiftAffine p₀ xRed (diagIdx N_C p₀) =
      1 - ∑ j : Fin (N_C * N_C - 1), if j.val < N_C - 1 then xRed j else 0 := by
  rw [traceLiftAffine_def]; simp
@[simp] theorem traceLiftAffine_insertCoord {N_C : ℕ} (p₀ : Fin N_C)
    (xRed : Fin (N_C * N_C - 1) → ℝ) (j : Fin (N_C * N_C - 1)) :
    traceLiftAffine p₀ xRed (insertCoord p₀ j) = xRed j := by
  rw [traceLiftAffine_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (insertCoord_ne_diagIdx p₀ j h)]
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ ite_eq_right_iff.mpr fun h ↦
    False.elim (hj' (insertCoord_injective p₀ h))) (by simp)]
  simp
@[simp] theorem restrictCoord_traceLiftAffine {N_C : ℕ} (p₀ : Fin N_C)
    (xRed : Fin (N_C * N_C - 1) → ℝ) : restrictCoord p₀ (traceLiftAffine p₀ xRed) = xRed := by
  ext j; simp

/-- Column-reduced matrix `M'(t)` obtained by subtracting column `p₀` of `M * \widetilde{S}`
from every other diagonal column and deleting column `p₀`. -/
def traceReducedMatrix {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (p₀ : Fin N_C) :
    Matrix rIdx (Fin (N_C * N_C - 1)) ℂ :=
  let A := M * hermitianBasisMatrix N_C
  Matrix.of fun row j ↦
    if j.val < N_C - 1 then A row (insertCoord p₀ j) - A row (diagIdx N_C p₀)
    else A row (insertCoord p₀ j)
theorem traceReducedMatrix_def {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (p₀ : Fin N_C) :
    traceReducedMatrix M p₀ =
      let A := M * hermitianBasisMatrix N_C
      Matrix.of fun row j ↦
        if j.val < N_C - 1 then A row (insertCoord p₀ j) - A row (diagIdx N_C p₀)
        else A row (insertCoord p₀ j) := by rfl
@[simp, grind =] theorem traceReducedMatrix_apply {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (p₀ : Fin N_C)
    (row : rIdx) (j : Fin (N_C * N_C - 1)) :
    traceReducedMatrix M p₀ row j =
      if j.val < N_C - 1 then
        (M * hermitianBasisMatrix N_C) row (insertCoord p₀ j) -
          (M * hermitianBasisMatrix N_C) row (diagIdx N_C p₀)
      else (M * hermitianBasisMatrix N_C) row (insertCoord p₀ j) := by rfl

/-- Shifted right-hand side `q - [M \widetilde{S}]_{:, p₀}` for trace elimination. -/
def traceShiftRHS {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (p₀ : Fin N_C) (q : rIdx → ℂ) : rIdx → ℂ :=
  q - (M * hermitianBasisMatrix N_C)ᵀ (diagIdx N_C p₀)
theorem traceShiftRHS_def {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (p₀ : Fin N_C) (q : rIdx → ℂ) :
    traceShiftRHS M p₀ q = q - (M * hermitianBasisMatrix N_C)ᵀ (diagIdx N_C p₀) := by rfl
@[simp, grind =] theorem traceShiftRHS_apply {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (p₀ : Fin N_C) (q : rIdx → ℂ) (row : rIdx) :
    traceShiftRHS M p₀ q row = q row - (M * hermitianBasisMatrix N_C) row (diagIdx N_C p₀) := by rfl

private def insertPivotEquiv {N_C : ℕ} (p₀ : Fin N_C) :
    Unit ⊕ Fin (N_C * N_C - 1) ≃ Fin (N_C * N_C) where
  toFun := Sum.elim (fun _ ↦ diagIdx N_C p₀) (insertCoord p₀)
  invFun k :=
    if h1 : k.val = p₀.val then Sum.inl ()
    else if h2 : k.val < p₀.val then
      Sum.inr ⟨k.val, by have := p₀.isLt; have := Nat.le_mul_self N_C; omega⟩
    else Sum.inr ⟨k.val - 1, by have := k.isLt; omega⟩
  left_inv u := by
    rcases u with ⟨⟩ | j
    · simp [diagIdx_val]
    · dsimp only [Sum.elim]; have := p₀.isLt; have := Nat.le_mul_self N_C; have := j.isLt
      have hv := insertCoord_val p₀ j
      split_ifs at hv <;> split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)
  right_inv k := by
    dsimp only [Sum.elim]; split_ifs with h1 h2
    · ext; simp [h1, diagIdx_val]
    · ext; simp [insertCoord_val, h2]
    · ext; simp only [insertCoord_val]; split_ifs <;> omega

private lemma sum_lt_nc_eq_sum_diag {N_C : ℕ} (f : Fin (N_C * N_C) → ℝ) :
    (∑ k : Fin (N_C * N_C), if k.val < N_C then f k else 0) =
      ∑ i : Fin N_C, f (diagIdx N_C i) := by
  rw [← (hermitianIndexEquiv N_C).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hd : (∑ i : Fin N_C, if ((hermitianIndexEquiv N_C) (Sum.inl i)).val < N_C then
      f ((hermitianIndexEquiv N_C) (Sum.inl i)) else 0) = ∑ i : Fin N_C, f (diagIdx N_C i) :=
    Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h i.isLt)
  have hr : (∑ p : UpperTriPair N_C,
      if ((hermitianIndexEquiv N_C) (Sum.inr (Sum.inl p))).val < N_C then
        f ((hermitianIndexEquiv N_C) (Sum.inr (Sum.inl p))) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp [hermitianIndexEquiv] at h
  have hi : (∑ p : UpperTriPair N_C,
      if ((hermitianIndexEquiv N_C) (Sum.inr (Sum.inr p))).val < N_C then
        f ((hermitianIndexEquiv N_C) (Sum.inr (Sum.inr p))) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by
      simp [hermitianIndexEquiv] at h; omega
  rw [hd, hr, hi, add_zero, add_zero]

private lemma sum_insertCoord_diag {N_C : ℕ} (p₀ : Fin N_C) (x : Fin (N_C * N_C) → ℝ) :
    (∑ j : Fin (N_C * N_C - 1), if j.val < N_C - 1 then x (insertCoord p₀ j) else 0) =
      ∑ i : Fin N_C, if i = p₀ then 0 else x (diagIdx N_C i) := by
  have h1 : (∑ j : Fin (N_C * N_C - 1),
      if j.val < N_C - 1 then x (insertCoord p₀ j) else 0) =
      ∑ k : Fin (N_C * N_C),
        if k.val < N_C then if k = diagIdx N_C p₀ then 0 else x k else 0 := by
    rw [← (insertPivotEquiv p₀).sum_comp, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [insertPivotEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, diagIdx_val,
      p₀.isLt, ↓reduceIte, zero_add, insertCoord_lt_iff, insertCoord_ne_diagIdx]
  rw [h1, sum_lt_nc_eq_sum_diag (fun k ↦ if k = diagIdx N_C p₀ then 0 else x k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hip : i = p₀
  · subst hip; simp
  · have hne : diagIdx N_C i ≠ diagIdx N_C p₀ := fun h ↦ hip (diagIdx_injective N_C h)
    simp [hip, hne]

private lemma sum_diag_eq_one_iff_eq_traceLiftAffine {N_C : ℕ} (p₀ : Fin N_C)
    (x : Fin (N_C * N_C) → ℝ) :
    (∑ i : Fin N_C, x (diagIdx N_C i) = 1) ↔ x = traceLiftAffine p₀ (restrictCoord p₀ x) := by
  have hdiag : (∑ i : Fin N_C, x (diagIdx N_C i)) =
      x (diagIdx N_C p₀) +
        ∑ j : Fin (N_C * N_C - 1), if j.val < N_C - 1 then restrictCoord p₀ x j else 0 := by
    simp only [restrictCoord_apply]
    rw [sum_insertCoord_diag p₀ x,
      ← Finset.add_sum_erase Finset.univ (fun i ↦ x (diagIdx N_C i)) (Finset.mem_univ p₀),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ if i = p₀ then 0 else x (diagIdx N_C i))
        (Finset.mem_univ p₀)]
    simp only [↓reduceIte, zero_add]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦
      (ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hi).1 h)).symm
  constructor
  · intro hsum; ext k; obtain ⟨u, rfl⟩ := (insertPivotEquiv p₀).surjective k
    rcases u with ⟨⟩ | j <;> dsimp only [insertPivotEquiv, Equiv.coe_fn_mk, Sum.elim]
    · rw [traceLiftAffine_diagIdx]; linarith
    · rw [traceLiftAffine_insertCoord, restrictCoord_apply]
  · intro hx; have hp := congrFun hx (diagIdx N_C p₀); rw [traceLiftAffine_diagIdx] at hp; linarith

/-- Every affine lift `traceLiftAffine p₀ xRed` reconstructs a Hermitian matrix with trace `1`. -/
theorem traceLiftAffine_trace_eq_one {N_C : ℕ} (p₀ : Fin N_C) (xRed : Fin (N_C * N_C - 1) → ℝ) :
    (unvecCol (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ traceLiftAffine p₀ xRed))).trace =
      1 := by
  rw [unvecCol_hermitianBasisMatrix_mulVec_ofReal, trace_sum_smul_hermitianBasisElem]
  have hsum := (sum_diag_eq_one_iff_eq_traceLiftAffine p₀ (traceLiftAffine p₀ xRed)).mpr (by simp)
  rw [hsum, Complex.ofReal_one]

private lemma sum_ite_sub_mul {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (a : ι → ℂ) (b : ℂ) (c : ι → ℂ) :
    (∑ j ∈ s, (if p j then a j - b else a j) * c j) =
      (∑ j ∈ s, a j * c j) - b * ∑ j ∈ s, (if p j then c j else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

private lemma mulVec_traceLiftAffine {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (p₀ : Fin N_C) (xRed : Fin (N_C * N_C - 1) → ℝ) :
    (M * hermitianBasisMatrix N_C) *ᵥ (Complex.ofReal ∘ traceLiftAffine p₀ xRed) =
      traceReducedMatrix M p₀ *ᵥ (Complex.ofReal ∘ xRed) +
        (M * hermitianBasisMatrix N_C)ᵀ (diagIdx N_C p₀) := by
  ext row
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.transpose_apply,
    Function.comp_apply, traceReducedMatrix_apply]
  rw [← (insertPivotEquiv p₀).sum_comp, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp only [insertPivotEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
    traceLiftAffine_diagIdx, traceLiftAffine_insertCoord, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_sum]
  rw [sum_ite_sub_mul, show (∑ j : Fin (N_C * N_C - 1),
      if j.val < N_C - 1 then (xRed j : ℂ) else 0) =
      ∑ j : Fin (N_C * N_C - 1), ((if j.val < N_C - 1 then xRed j else 0 : ℝ) : ℂ) from
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp]
  ring

/-- **Proposition 4 (`traceconstr`, `eqn:bigsys3`)**: under constant trace `1`, solving
`(M * hermitianBasisMatrix N_C) *ᵥ (Complex.ofReal ∘ x) = q` is equivalent to solving
`traceReducedMatrix M p₀ *ᵥ (Complex.ofReal ∘ restrictCoord p₀ x) = traceShiftRHS M p₀ q`
together with `x = traceLiftAffine p₀ (restrictCoord p₀ x)`. -/
theorem traceconstr_equiv {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (p₀ : Fin N_C) (q : rIdx → ℂ)
    (x : Fin (N_C * N_C) → ℝ) :
    ((M * hermitianBasisMatrix N_C) *ᵥ (Complex.ofReal ∘ x) = q ∧
      (unvecCol (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x))).trace = 1) ↔
      (traceReducedMatrix M p₀ *ᵥ (Complex.ofReal ∘ restrictCoord p₀ x) = traceShiftRHS M p₀ q ∧
        x = traceLiftAffine p₀ (restrictCoord p₀ x)) := by
  have htr : (unvecCol (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x))).trace = 1 ↔
      x = traceLiftAffine p₀ (restrictCoord p₀ x) := by
    rw [unvecCol_hermitianBasisMatrix_mulVec_ofReal, trace_sum_smul_hermitianBasisElem,
      ← Complex.ofReal_one, Complex.ofReal_inj, sum_diag_eq_one_iff_eq_traceLiftAffine p₀ x]
  constructor
  · rintro ⟨hM, htrace⟩; have hx := htr.mp htrace; refine ⟨?_, hx⟩
    have hmul := mulVec_traceLiftAffine M p₀ (restrictCoord p₀ x)
    rw [← hx, hM] at hmul; rw [traceShiftRHS_def, eq_sub_iff_add_eq]; exact hmul.symm
  · rintro ⟨hred, hx⟩; refine ⟨?_, htr.mpr hx⟩
    rw [hx, mulVec_traceLiftAffine, hred, traceShiftRHS_def, sub_add_cancel]

/-- Existential form of Proposition 4 (`traceconstr`). -/
theorem traceconstr_exists_equiv {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (p₀ : Fin N_C) (q : rIdx → ℂ) :
    (∃ P : Matrix (Fin N_C) (Fin N_C) ℂ, P.IsHermitian ∧ P.trace = 1 ∧ M *ᵥ vecCol P = q) ↔
      ∃ xRed : Fin (N_C * N_C - 1) → ℝ,
        traceReducedMatrix M p₀ *ᵥ (Complex.ofReal ∘ xRed) = traceShiftRHS M p₀ q := by
  constructor
  · rintro ⟨P, hP, htr, hMq⟩
    obtain ⟨x, hx⟩ := (isHermitian_iff_exists_vecCol_eq_hermitianBasisMatrix_mulVec P).mp hP
    refine ⟨restrictCoord p₀ x, ((traceconstr_equiv M p₀ q x).mp ⟨?_, ?_⟩).1⟩
    · rw [← Matrix.mulVec_mulVec, ← hx, hMq]
    · rw [← hx, unvecCol_vecCol, htr]
  · rintro ⟨xRed, hred⟩; let x := traceLiftAffine p₀ xRed
    refine ⟨unvecCol (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x)),
      unvecCol_hermitianBasisMatrix_mulVec_ofReal_isHermitian x,
      traceLiftAffine_trace_eq_one p₀ xRed, ?_⟩
    have h1 := ((traceconstr_equiv M p₀ q x).mpr ⟨by simpa [x] using hred, by simp [x]⟩).1
    rwa [vecCol_unvecCol, Matrix.mulVec_mulVec]

/-- Canonical Proposition 4 specialization using the `N_C`-th (last) diagonal pivot
`Fin.last (N_C - 1)` when `0 < N_C`. -/
theorem traceconstr_equiv_last {rIdx : Type*} {N_C : ℕ} (hN : 0 < N_C)
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (q : rIdx → ℂ) (x : Fin (N_C * N_C) → ℝ) :
    let p₀ : Fin N_C := (Fin.last (N_C - 1)).cast (Nat.sub_add_cancel hN)
    ((M * hermitianBasisMatrix N_C) *ᵥ (Complex.ofReal ∘ x) = q ∧
      (unvecCol (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x))).trace = 1) ↔
      (traceReducedMatrix M p₀ *ᵥ (Complex.ofReal ∘ restrictCoord p₀ x) = traceShiftRHS M p₀ q ∧
        x = traceLiftAffine p₀ (restrictCoord p₀ x)) :=
  traceconstr_equiv M ((Fin.last (N_C - 1)).cast (Nat.sub_add_cancel hN)) q x

end TraceConstraint

/-! ### 4. Eliminating known zero entries (Proposition 5) and erratum counterexamples -/

section ZeroPatternReduction

/-- Specification of known zero entries of a Hermitian `N_C × N_C` matrix. -/
structure HermitianZeroPattern (N_C : ℕ) where
  /-- Diagonal indices `i` forced to vanish (`P_{i,i} = 0`). -/
  zeroDiag : Finset (Fin N_C)
  /-- Strictly upper-triangular pairs `(a, b)` forced to vanish (`P_{a,b} = P_{b,a} = 0`). -/
  zeroOff : Finset (UpperTriPair N_C)

/-- A matrix `P` satisfies `pat` if all specified diagonal entries and conjugate off-diagonal
pairs vanish. -/
def HermitianZeroPattern.Satisfied {N_C : ℕ} (pat : HermitianZeroPattern N_C)
    (P : Matrix (Fin N_C) (Fin N_C) ℂ) : Prop :=
  (∀ i ∈ pat.zeroDiag, P i i = 0) ∧
    (∀ p ∈ pat.zeroOff, P p.1.1 p.1.2 = 0 ∧ P p.1.2 p.1.1 = 0)
theorem HermitianZeroPattern.satisfied_def {N_C : ℕ} (pat : HermitianZeroPattern N_C)
    (P : Matrix (Fin N_C) (Fin N_C) ℂ) :
    pat.Satisfied P ↔
      (∀ i ∈ pat.zeroDiag, P i i = 0) ∧
        (∀ p ∈ pat.zeroOff, P p.1.1 p.1.2 = 0 ∧ P p.1.2 p.1.1 = 0) := by rfl

/-- Number `D = |zeroDiag| + 2 |zeroOff|` of zero entries of `P` specified by `pat`. -/
def HermitianZeroPattern.numZeroEntries {N_C : ℕ} (pat : HermitianZeroPattern N_C) : ℕ :=
  pat.zeroDiag.card + 2 * pat.zeroOff.card
theorem HermitianZeroPattern.numZeroEntries_def {N_C : ℕ} (pat : HermitianZeroPattern N_C) :
    pat.numZeroEntries = pat.zeroDiag.card + 2 * pat.zeroOff.card := by rfl

/-- Set of basis coordinates in `Fin (N_C * N_C)` forced to vanish by `pat`. -/
def zeroBasisCoords {N_C : ℕ} (pat : HermitianZeroPattern N_C) : Finset (Fin (N_C * N_C)) :=
  pat.zeroDiag.image (diagIdx N_C) ∪
    (pat.zeroOff.image (realOffIdx N_C) ∪ pat.zeroOff.image (imagOffIdx N_C))
theorem mem_zeroBasisCoords_iff {N_C : ℕ} {pat : HermitianZeroPattern N_C}
    {k : Fin (N_C * N_C)} :
    k ∈ zeroBasisCoords pat ↔
      (∃ i ∈ pat.zeroDiag, k = diagIdx N_C i) ∨
      (∃ p ∈ pat.zeroOff, k = realOffIdx N_C p) ∨
      (∃ p ∈ pat.zeroOff, k = imagOffIdx N_C p) := by simp [zeroBasisCoords, eq_comm]
theorem diagIdx_mem_zeroBasisCoords_iff {N_C : ℕ} {pat : HermitianZeroPattern N_C}
    {i : Fin N_C} : diagIdx N_C i ∈ zeroBasisCoords pat ↔ i ∈ pat.zeroDiag := by
  rw [mem_zeroBasisCoords_iff]; refine ⟨?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
  rintro (⟨_, hj, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact (diagIdx_injective N_C h) ▸ hj
  · exact False.elim (diagIdx_ne_realOffIdx i _ h)
  · exact False.elim (diagIdx_ne_imagOffIdx i _ h)
theorem realOffIdx_mem_zeroBasisCoords_iff {N_C : ℕ} {pat : HermitianZeroPattern N_C}
    {p : UpperTriPair N_C} : realOffIdx N_C p ∈ zeroBasisCoords pat ↔ p ∈ pat.zeroOff := by
  rw [mem_zeroBasisCoords_iff]; refine ⟨?_, fun hp ↦ Or.inr (Or.inl ⟨p, hp, rfl⟩)⟩
  rintro (⟨_, _, h⟩ | ⟨_, hq, h⟩ | ⟨_, _, h⟩)
  · exact False.elim ((diagIdx_ne_realOffIdx _ p).symm h)
  · exact (realOffIdx_injective N_C h) ▸ hq
  · exact False.elim (realOffIdx_ne_imagOffIdx p _ h)
theorem imagOffIdx_mem_zeroBasisCoords_iff {N_C : ℕ} {pat : HermitianZeroPattern N_C}
    {p : UpperTriPair N_C} : imagOffIdx N_C p ∈ zeroBasisCoords pat ↔ p ∈ pat.zeroOff := by
  rw [mem_zeroBasisCoords_iff]; refine ⟨?_, fun hp ↦ Or.inr (Or.inr ⟨p, hp, rfl⟩)⟩
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, hq, h⟩)
  · exact False.elim ((diagIdx_ne_imagOffIdx _ p).symm h)
  · exact False.elim ((realOffIdx_ne_imagOffIdx _ p).symm h)
  · exact (imagOffIdx_injective N_C h) ▸ hq

theorem card_zeroBasisCoords {N_C : ℕ} (pat : HermitianZeroPattern N_C) :
    (zeroBasisCoords pat).card = pat.numZeroEntries := by
  have hd1 : Disjoint (pat.zeroOff.image (realOffIdx N_C))
      (pat.zeroOff.image (imagOffIdx N_C)) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h2
    exact (realOffIdx_ne_imagOffIdx p q).symm hq
  have hd2 : Disjoint (pat.zeroDiag.image (diagIdx N_C))
      (pat.zeroOff.image (realOffIdx N_C) ∪ pat.zeroOff.image (imagOffIdx N_C)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      rcases Finset.mem_union.mp h2 with h | h <;> obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
      · exact diagIdx_ne_realOffIdx i p hp.symm
      · exact diagIdx_ne_imagOffIdx i p hp.symm
  rw [zeroBasisCoords, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ (diagIdx_injective N_C),
    Finset.card_image_of_injective _ (realOffIdx_injective N_C),
    Finset.card_image_of_injective _ (imagOffIdx_injective N_C),
    HermitianZeroPattern.numZeroEntries_def]; omega

/-- Finset of kept basis coordinates in `Fin (N_C * N_C)` after removing the trace pivot `p₀` and
all zero-pattern coordinates `zeroBasisCoords pat`. -/
def keptCoordFinset {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C) :
    Finset (Fin (N_C * N_C)) :=
  Finset.univ \ insert (diagIdx N_C p₀) (zeroBasisCoords pat)

/-- Kept basis coordinates after trace elimination and zero-pattern deletion. -/
abbrev KeptCoords {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C) : Type :=
  { k : Fin (N_C * N_C) // k ∈ keptCoordFinset pat p₀ }

private lemma card_keptCoordFinset_ge {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C) :
    N_C * N_C - 1 - pat.numZeroEntries ≤ (keptCoordFinset pat p₀).card := by
  rw [keptCoordFinset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]
  have hle := (Finset.card_insert_le (diagIdx N_C p₀) (zeroBasisCoords pat)).trans
    (by rw [card_zeroBasisCoords])
  omega

theorem numZeroEntries_add_one_le {N_C : ℕ} {pat : HermitianZeroPattern N_C} {p₀ : Fin N_C}
    (hp₀ : p₀ ∉ pat.zeroDiag) : pat.numZeroEntries + 1 ≤ N_C * N_C := by
  have hnot : diagIdx N_C p₀ ∉ zeroBasisCoords pat := by rwa [diagIdx_mem_zeroBasisCoords_iff]
  have hcard := Finset.card_le_card
    (Finset.subset_univ (insert (diagIdx N_C p₀) (zeroBasisCoords pat)))
  rw [Finset.card_insert_of_notMem hnot, card_zeroBasisCoords, Finset.card_univ,
    Fintype.card_fin] at hcard; omega

theorem card_keptCoordFinset {N_C : ℕ} {pat : HermitianZeroPattern N_C} {p₀ : Fin N_C}
    (hp₀ : p₀ ∉ pat.zeroDiag) :
    (keptCoordFinset pat p₀).card = N_C * N_C - 1 - pat.numZeroEntries := by
  have hnot : diagIdx N_C p₀ ∉ zeroBasisCoords pat := by rwa [diagIdx_mem_zeroBasisCoords_iff]
  rw [keptCoordFinset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_insert_of_notMem hnot, card_zeroBasisCoords]; omega

theorem card_keptCoords {N_C : ℕ} {pat : HermitianZeroPattern N_C} {p₀ : Fin N_C}
    (hp₀ : p₀ ∉ pat.zeroDiag) :
    Fintype.card (KeptCoords pat p₀) = N_C * N_C - 1 - pat.numZeroEntries := by
  rw [Fintype.card_coe, card_keptCoordFinset hp₀]

/-- `m`-th kept basis index in `Fin (N_C * N_C)` in increasing order. -/
def keptCoordIndex {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (m : Fin (N_C * N_C - 1 - pat.numZeroEntries)) : Fin (N_C * N_C) :=
  (keptCoordFinset pat p₀).orderEmbOfFin rfl
    ⟨m.val, lt_of_lt_of_le m.isLt (card_keptCoordFinset_ge pat p₀)⟩

theorem keptCoordIndex_mem {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (m : Fin (N_C * N_C - 1 - pat.numZeroEntries)) :
    keptCoordIndex pat p₀ m ∈ keptCoordFinset pat p₀ :=
  (keptCoordFinset pat p₀).orderEmbOfFin_mem rfl _
theorem keptCoordIndex_ne_diagIdx {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (m : Fin (N_C * N_C - 1 - pat.numZeroEntries)) :
    keptCoordIndex pat p₀ m ≠ diagIdx N_C p₀ := fun h ↦ by
  have hm := keptCoordIndex_mem pat p₀ m
  simp only [keptCoordFinset, Finset.mem_sdiff, Finset.mem_insert] at hm
  exact hm.2 (Or.inl h)
theorem keptCoordIndex_injective {N_C : ℕ} (pat : HermitianZeroPattern N_C)
    (p₀ : Fin N_C) : Function.Injective (keptCoordIndex pat p₀) := fun _ _ h ↦
  Fin.ext (by
    simpa using congrArg Fin.val (((keptCoordFinset pat p₀).orderEmbOfFin rfl).injective h))

/-- When `p₀ ∉ pat.zeroDiag`, `keptCoordIndex pat p₀` gives a bijection
`Fin (N_C * N_C - 1 - pat.numZeroEntries) ≃ KeptCoords pat p₀`. -/
def keptCoordEquiv {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (hp₀ : p₀ ∉ pat.zeroDiag) : Fin (N_C * N_C - 1 - pat.numZeroEntries) ≃ KeptCoords pat p₀ :=
  ((keptCoordFinset pat p₀).orderIsoOfFin (card_keptCoordFinset hp₀)).toEquiv
@[simp] theorem keptCoordEquiv_apply_val {N_C : ℕ} (pat : HermitianZeroPattern N_C)
    (p₀ : Fin N_C) (hp₀ : p₀ ∉ pat.zeroDiag) (m : Fin (N_C * N_C - 1 - pat.numZeroEntries)) :
    (keptCoordEquiv pat p₀ hp₀ m).1 = keptCoordIndex pat p₀ m := by
  change (keptCoordFinset pat p₀).orderEmbOfFin (card_keptCoordFinset hp₀) m =
    (keptCoordFinset pat p₀).orderEmbOfFin rfl _
  rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]

/-- Restrict a coordinate vector `x : Fin (N_C * N_C) → ℝ` to the kept coordinates. -/
def restrictZeroCoord {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (x : Fin (N_C * N_C) → ℝ) : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ :=
  fun m ↦ x (keptCoordIndex pat p₀ m)
theorem restrictZeroCoord_def {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (x : Fin (N_C * N_C) → ℝ) :
    restrictZeroCoord pat p₀ x = fun m ↦ x (keptCoordIndex pat p₀ m) := by rfl
@[simp, grind =] theorem restrictZeroCoord_apply {N_C : ℕ} (pat : HermitianZeroPattern N_C)
    (p₀ : Fin N_C) (x : Fin (N_C * N_C) → ℝ) (m : Fin (N_C * N_C - 1 - pat.numZeroEntries)) :
    restrictZeroCoord pat p₀ x m = x (keptCoordIndex pat p₀ m) := by rfl

/-- Reduced matrix `M''(t)` of shape `rIdx × (N_C^2 - 1 - D)` obtained from `traceReducedMatrix`
by removing all columns corresponding to zero coordinates in `pat`. -/
def zeroReducedMatrix {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C) :
    Matrix rIdx (Fin (N_C * N_C - 1 - pat.numZeroEntries)) ℂ :=
  let A := M * hermitianBasisMatrix N_C
  Matrix.of fun row m ↦
    let k := keptCoordIndex pat p₀ m
    if k.val < N_C then A row k - A row (diagIdx N_C p₀) else A row k
theorem zeroReducedMatrix_def {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C) :
    zeroReducedMatrix M pat p₀ =
      let A := M * hermitianBasisMatrix N_C
      Matrix.of fun row m ↦
        let k := keptCoordIndex pat p₀ m
        if k.val < N_C then A row k - A row (diagIdx N_C p₀) else A row k := by rfl
@[simp, grind =] theorem zeroReducedMatrix_apply {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (row : rIdx) (m : Fin (N_C * N_C - 1 - pat.numZeroEntries)) :
    zeroReducedMatrix M pat p₀ row m =
      let k := keptCoordIndex pat p₀ m
      if k.val < N_C then
        (M * hermitianBasisMatrix N_C) row k - (M * hermitianBasisMatrix N_C) row (diagIdx N_C p₀)
      else (M * hermitianBasisMatrix N_C) row k := by rfl

/-- Affine lift `xMinus ↦ x` reconstructing the full `N_C^2`-dimensional real coordinate vector by
setting zero-pattern coordinates to `0` and the trace pivot `p₀` to `1 - ∑_{kept diag} xMinus`. -/
def zeroLiftAffine {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) : Fin (N_C * N_C) → ℝ := fun k ↦
  if k = diagIdx N_C p₀ then
    1 - ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
      if (keptCoordIndex pat p₀ m).val < N_C then xMinus m else 0
  else
    ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
      if keptCoordIndex pat p₀ m = k then xMinus m else 0
theorem zeroLiftAffine_def {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) :
    zeroLiftAffine pat p₀ xMinus = fun k ↦
      if k = diagIdx N_C p₀ then
        1 - ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
          if (keptCoordIndex pat p₀ m).val < N_C then xMinus m else 0
      else
        ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
          if keptCoordIndex pat p₀ m = k then xMinus m else 0 := by rfl
@[simp] theorem zeroLiftAffine_diagIdx {N_C : ℕ} (pat : HermitianZeroPattern N_C)
    (p₀ : Fin N_C) (xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) :
    zeroLiftAffine pat p₀ xMinus (diagIdx N_C p₀) =
      1 - ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
        if (keptCoordIndex pat p₀ m).val < N_C then xMinus m else 0 := by
  rw [zeroLiftAffine_def]; simp
theorem zeroLiftAffine_keptCoordIndex {N_C : ℕ} (pat : HermitianZeroPattern N_C)
    (p₀ : Fin N_C) (xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ)
    (m : Fin (N_C * N_C - 1 - pat.numZeroEntries)) :
    zeroLiftAffine pat p₀ xMinus (keptCoordIndex pat p₀ m) = xMinus m := by
  rw [zeroLiftAffine_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (keptCoordIndex_ne_diagIdx pat p₀ m h)]
  rw [Finset.sum_eq_single m (fun m' _ hm' ↦ ite_eq_right_iff.mpr fun h ↦
    False.elim (hm' (keptCoordIndex_injective pat p₀ h))) (by simp)]; simp
theorem zeroLiftAffine_of_mem_zeroBasisCoords {N_C : ℕ} (pat : HermitianZeroPattern N_C)
    (p₀ : Fin N_C) (hp₀ : p₀ ∉ pat.zeroDiag)
    (xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ)
    {k : Fin (N_C * N_C)} (hk : k ∈ zeroBasisCoords pat) :
    zeroLiftAffine pat p₀ xMinus k = 0 := by
  rw [zeroLiftAffine_def]; dsimp only
  have hne : k ≠ diagIdx N_C p₀ := fun h ↦ hp₀ (diagIdx_mem_zeroBasisCoords_iff.mp (h ▸ hk))
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
  refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun hm ↦ ?_
  have hmem := hm ▸ keptCoordIndex_mem pat p₀ m; simp [keptCoordFinset, hk] at hmem
@[simp] theorem restrictZeroCoord_zeroLiftAffine {N_C : ℕ} (pat : HermitianZeroPattern N_C)
    (p₀ : Fin N_C) (xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) :
    restrictZeroCoord pat p₀ (zeroLiftAffine pat p₀ xMinus) = xMinus := by
  ext m; exact zeroLiftAffine_keptCoordIndex pat p₀ xMinus m

private lemma sum_univ_split_zeroPattern {N_C : ℕ} {pat : HermitianZeroPattern N_C}
    {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag) {M : Type*} [AddCommMonoid M]
    (f : Fin (N_C * N_C) → M) (hzero : ∀ k ∈ zeroBasisCoords pat, f k = 0) :
    (∑ k : Fin (N_C * N_C), f k) =
      f (diagIdx N_C p₀) +
        ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries), f (keptCoordIndex pat p₀ m) := by
  have hs := Finset.sum_sdiff
    (Finset.subset_univ (insert (diagIdx N_C p₀) (zeroBasisCoords pat))) (f := f)
  change (∑ k ∈ keptCoordFinset pat p₀, f k) +
      ∑ k ∈ insert (diagIdx N_C p₀) (zeroBasisCoords pat), f k = ∑ k : Fin (N_C * N_C), f k at hs
  have hnot : diagIdx N_C p₀ ∉ zeroBasisCoords pat := by rwa [diagIdx_mem_zeroBasisCoords_iff]
  have hkept : (∑ k ∈ keptCoordFinset pat p₀, f k) =
      ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries), f (keptCoordIndex pat p₀ m) := by
    rw [← Finset.sum_coe_sort (keptCoordFinset pat p₀),
      ← (keptCoordEquiv pat p₀ hp₀).sum_comp (fun k : KeptCoords pat p₀ ↦ f k.1)]
    exact Finset.sum_congr rfl fun m _ ↦ by simp
  rw [← hs, Finset.sum_insert hnot, Finset.sum_eq_zero hzero, add_zero, hkept, add_comm]

private theorem zeroLiftAffine_eq_of_coords {N_C : ℕ} {pat : HermitianZeroPattern N_C}
    {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag) {x : Fin (N_C * N_C) → ℝ}
    (hsum : ∑ i : Fin N_C, x (diagIdx N_C i) = 1)
    (hzero : ∀ k ∈ zeroBasisCoords pat, x k = 0) :
    x = zeroLiftAffine pat p₀ (restrictZeroCoord pat p₀ x) := by
  have hdiag : (∑ i : Fin N_C, x (diagIdx N_C i)) = x (diagIdx N_C p₀) +
      ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
        if (keptCoordIndex pat p₀ m).val < N_C then restrictZeroCoord pat p₀ x m else 0 := by
    rw [← sum_lt_nc_eq_sum_diag x,
      sum_univ_split_zeroPattern hp₀ _ (fun k hk ↦ by simp [hzero k hk])]
    simp [p₀.isLt]
  ext k; by_cases hkp : k = diagIdx N_C p₀
  · subst hkp; rw [zeroLiftAffine_diagIdx]; linarith
  · by_cases hkz : k ∈ zeroBasisCoords pat
    · rw [hzero k hkz, zeroLiftAffine_of_mem_zeroBasisCoords pat p₀ hp₀ _ hkz]
    · obtain ⟨m, hm⟩ := (keptCoordEquiv pat p₀ hp₀).surjective
        ⟨k, by simp [keptCoordFinset, hkp, hkz]⟩
      rw [← show keptCoordIndex pat p₀ m = k from by
        simpa [keptCoordEquiv_apply_val] using congrArg Subtype.val hm,
        zeroLiftAffine_keptCoordIndex, restrictZeroCoord_apply]

theorem zeroLiftAffine_trace_eq_one {N_C : ℕ} {pat : HermitianZeroPattern N_C}
    {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag)
    (xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) :
    (unvecCol (hermitianBasisMatrix N_C *ᵥ
      (Complex.ofReal ∘ zeroLiftAffine pat p₀ xMinus))).trace = 1 := by
  rw [unvecCol_hermitianBasisMatrix_mulVec_ofReal, trace_sum_smul_hermitianBasisElem]
  have hpart : (∑ i : Fin N_C, zeroLiftAffine pat p₀ xMinus (diagIdx N_C i)) = 1 := by
    rw [← sum_lt_nc_eq_sum_diag (zeroLiftAffine pat p₀ xMinus),
      sum_univ_split_zeroPattern hp₀ _ (fun k hk ↦ by
        simp [zeroLiftAffine_of_mem_zeroBasisCoords pat p₀ hp₀ xMinus hk])]
    simp only [diagIdx_val, p₀.isLt, ↓reduceIte, zeroLiftAffine_diagIdx,
      zeroLiftAffine_keptCoordIndex]; ring
  rw [hpart, Complex.ofReal_one]

theorem zeroLiftAffine_satisfied {N_C : ℕ} {pat : HermitianZeroPattern N_C}
    {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag)
    (xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) :
    pat.Satisfied (unvecCol (hermitianBasisMatrix N_C *ᵥ
      (Complex.ofReal ∘ zeroLiftAffine pat p₀ xMinus))) := by
  rw [unvecCol_hermitianBasisMatrix_mulVec_ofReal, HermitianZeroPattern.satisfied_def]
  refine ⟨fun i hi ↦ ?_, fun p hp ↦ ?_⟩
  · rw [sum_smul_hermitianBasisElem_apply]; simp only [lt_irrefl, ↓reduceDIte]
    rw [zeroLiftAffine_of_mem_zeroBasisCoords pat p₀ hp₀ xMinus
      (diagIdx_mem_zeroBasisCoords_iff.mpr hi), Complex.ofReal_zero]
  · have hre := zeroLiftAffine_of_mem_zeroBasisCoords pat p₀ hp₀ xMinus
      (realOffIdx_mem_zeroBasisCoords_iff.mpr hp)
    have him := zeroLiftAffine_of_mem_zeroBasisCoords pat p₀ hp₀ xMinus
      (imagOffIdx_mem_zeroBasisCoords_iff.mpr hp)
    constructor <;> rw [sum_smul_hermitianBasisElem_apply] <;> simp [p.2, lt_asymm p.2, hre, him]

private lemma mulVec_zeroLiftAffine {rIdx : Type*} {N_C : ℕ}
    (M : Matrix rIdx (Fin N_C × Fin N_C) ℂ) {pat : HermitianZeroPattern N_C}
    {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag)
    (xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) :
    (M * hermitianBasisMatrix N_C) *ᵥ (Complex.ofReal ∘ zeroLiftAffine pat p₀ xMinus) =
      zeroReducedMatrix M pat p₀ *ᵥ (Complex.ofReal ∘ xMinus) +
        (M * hermitianBasisMatrix N_C)ᵀ (diagIdx N_C p₀) := by
  ext row
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.transpose_apply,
    Function.comp_apply, zeroReducedMatrix_apply]
  rw [sum_univ_split_zeroPattern hp₀
    (fun k ↦ (M * hermitianBasisMatrix N_C) row k * (zeroLiftAffine pat p₀ xMinus k : ℂ))
    (fun k hk ↦ by
      rw [zeroLiftAffine_of_mem_zeroBasisCoords pat p₀ hp₀ xMinus hk,
        Complex.ofReal_zero, mul_zero])]
  simp_rw [zeroLiftAffine_diagIdx, zeroLiftAffine_keptCoordIndex, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_sum]
  rw [sum_ite_sub_mul, show (∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
      if (keptCoordIndex pat p₀ m).val < N_C then (xMinus m : ℂ) else 0) =
      ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
        ((if (keptCoordIndex pat p₀ m).val < N_C then xMinus m else 0 : ℝ) : ℂ) from
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp]
  ring

private lemma satisfied_iff_coords_zero {N_C : ℕ} {pat : HermitianZeroPattern N_C}
    {P : Matrix (Fin N_C) (Fin N_C) ℂ} (hP : P.IsHermitian) :
    pat.Satisfied P ↔ ∀ k ∈ zeroBasisCoords pat, hermitianCoords N_C P k = 0 := by
  rw [HermitianZeroPattern.satisfied_def]; constructor
  · rintro ⟨hdiag, hoff⟩ k hk
    rcases mem_zeroBasisCoords_iff.mp hk with ⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [hermitianCoords_diagIdx, hdiag i hi, Complex.zero_re]
    · rw [hermitianCoords_realOffIdx, (hoff p hp).1, Complex.zero_re]
    · rw [hermitianCoords_imagOffIdx, (hoff p hp).1, Complex.zero_im]
  · intro hzero; refine ⟨fun i hi ↦ Complex.ext ?_ ?_, fun p hp ↦ ?_⟩
    · simpa [hermitianCoords_diagIdx] using
        hzero (diagIdx N_C i) (diagIdx_mem_zeroBasisCoords_iff.mpr hi)
    · have := congrArg Complex.im (hP.apply i i); simp at this
      simp only [Complex.zero_im]; linarith
    · have h1 : P p.1.1 p.1.2 = 0 := Complex.ext
        (by simpa [hermitianCoords_realOffIdx] using
          hzero (realOffIdx N_C p) (realOffIdx_mem_zeroBasisCoords_iff.mpr hp))
        (by simpa [hermitianCoords_imagOffIdx] using
          hzero (imagOffIdx N_C p) (imagOffIdx_mem_zeroBasisCoords_iff.mpr hp))
      exact ⟨h1, by rw [← hP.apply p.1.2 p.1.1, h1, star_zero]⟩

/-- **Repaired Proposition 5 (`identzero`, `eqn:bigsys4`)**: whenever `p₀ ∉ pat.zeroDiag`, solving
`P.IsHermitian ∧ P.trace = 1 ∧ pat.Satisfied P ∧ M *ᵥ vecCol P = q` is equivalent to solving
`zeroReducedMatrix M pat p₀ *ᵥ (Complex.ofReal ∘ xMinus) = traceShiftRHS M p₀ q` with
`vecCol P = hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ zeroLiftAffine pat p₀ xMinus)`. -/
theorem identzero_equiv {rIdx : Type*} {N_C : ℕ}
    {M : Matrix rIdx (Fin N_C × Fin N_C) ℂ} {q : rIdx → ℂ}
    {pat : HermitianZeroPattern N_C} {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag)
    (P : Matrix (Fin N_C) (Fin N_C) ℂ) :
    (P.IsHermitian ∧ P.trace = 1 ∧ pat.Satisfied P ∧ M *ᵥ vecCol P = q) ↔
      ∃ xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ,
        zeroReducedMatrix M pat p₀ *ᵥ (Complex.ofReal ∘ xMinus) = traceShiftRHS M p₀ q ∧
        vecCol P =
          hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ zeroLiftAffine pat p₀ xMinus) := by
  constructor
  · rintro ⟨hP, htr, hsat, hMq⟩; let x := hermitianCoords N_C P
    have hxP : vecCol P = hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ x) := by
      rw [hermitianBasisMatrix_mulVec_ofReal, sum_hermitianCoords_smul_eq hP]
    have hsum : ∑ i : Fin N_C, x (diagIdx N_C i) = 1 := by
      rw [← unvecCol_vecCol P, hxP, unvecCol_hermitianBasisMatrix_mulVec_ofReal,
        trace_sum_smul_hermitianBasisElem, ← Complex.ofReal_one, Complex.ofReal_inj] at htr
      exact htr
    have hx := zeroLiftAffine_eq_of_coords hp₀ hsum ((satisfied_iff_coords_zero hP).mp hsat)
    refine ⟨restrictZeroCoord pat p₀ x, ?_, by rw [hxP, ← hx]⟩
    have hmul := mulVec_zeroLiftAffine M hp₀ (restrictZeroCoord pat p₀ x)
    rw [← hx, ← Matrix.mulVec_mulVec, ← hxP, hMq] at hmul
    rw [traceShiftRHS_def, eq_sub_iff_add_eq]; exact hmul.symm
  · rintro ⟨xMinus, hred, hvec⟩
    rw [show P = unvecCol (hermitianBasisMatrix N_C *ᵥ
      (Complex.ofReal ∘ zeroLiftAffine pat p₀ xMinus)) from by rw [← hvec, unvecCol_vecCol]]
    refine ⟨unvecCol_hermitianBasisMatrix_mulVec_ofReal_isHermitian _,
      zeroLiftAffine_trace_eq_one hp₀ xMinus, zeroLiftAffine_satisfied hp₀ xMinus, ?_⟩
    rw [vecCol_unvecCol, Matrix.mulVec_mulVec, mulVec_zeroLiftAffine M hp₀ xMinus, hred,
      traceShiftRHS_def, sub_add_cancel]

/-- Existential form of repaired Proposition 5 (`identzero`). -/
theorem identzero_exists_equiv {rIdx : Type*} {N_C : ℕ}
    {M : Matrix rIdx (Fin N_C × Fin N_C) ℂ} {q : rIdx → ℂ}
    {pat : HermitianZeroPattern N_C} {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag) :
    (∃ P : Matrix (Fin N_C) (Fin N_C) ℂ,
      P.IsHermitian ∧ P.trace = 1 ∧ pat.Satisfied P ∧ M *ᵥ vecCol P = q) ↔
      ∃ xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ,
        zeroReducedMatrix M pat p₀ *ᵥ (Complex.ofReal ∘ xMinus) = traceShiftRHS M p₀ q :=
  ⟨fun ⟨P, h⟩ ↦ let ⟨xMinus, hred, _⟩ := (identzero_equiv hp₀ P).mp h; ⟨xMinus, hred⟩,
   fun ⟨xMinus, hred⟩ ↦ let P := unvecCol (hermitianBasisMatrix N_C *ᵥ
     (Complex.ofReal ∘ zeroLiftAffine pat p₀ xMinus))
     ⟨P, (identzero_equiv hp₀ P).mpr ⟨xMinus, hred, by simp [P]⟩⟩⟩

/-- **Erratum Counterexample 1 for Proposition 5 (`identzero`)**: for `N_C = 2` and
`P = diag(1, 0)` (`a_1 = 0`, `D = 3` zero entries including `P_{1,1} = 0`), `P` solves `eqn:bigsys3`
with `M = 1`, `q = vecCol P`, yet `2^2 - 1 - 3 = 0` gives a `0`-column system with nonzero shifted
RHS `traceShiftRHS M (Fin.last 1) q`, so NO `M''` admits a solution `x_- : Fin 0 → ℝ`. -/
theorem identzero_erratum_last_diag_zero_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
    let q : Fin 2 × Fin 2 → ℂ := vecCol P
    let p₀ : Fin 2 := Fin.last 1
    let pat : HermitianZeroPattern 2 :=
      { zeroDiag := {p₀}, zeroOff := {⟨(0, 1), by decide⟩} }
    P.IsHermitian ∧ P.trace = 1 ∧ pat.Satisfied P ∧ M *ᵥ vecCol P = q ∧
      pat.numZeroEntries = 3 ∧ 2 * 2 - 1 - pat.numZeroEntries = 0 ∧
      (∃ xRed : Fin (2 * 2 - 1) → ℝ,
        traceReducedMatrix M p₀ *ᵥ (Complex.ofReal ∘ xRed) = traceShiftRHS M p₀ q) ∧
      traceShiftRHS M p₀ q ≠ 0 ∧
      ∀ M'' : Matrix (Fin 2 × Fin 2) (Fin (2 * 2 - 1 - pat.numZeroEntries)) ℂ,
        ¬ ∃ xMinus : Fin (2 * 2 - 1 - pat.numZeroEntries) → ℝ,
          M'' *ᵥ (Complex.ofReal ∘ xMinus) = traceShiftRHS M p₀ q := by
  intro P M q p₀ pat
  have hP : P.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp)
  have htr : P.trace = 1 := by simp [P, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hsat : pat.Satisfied P := by
    rw [HermitianZeroPattern.satisfied_def]
    exact ⟨fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; simp [P, p₀],
      fun p hp ↦ by rw [Finset.mem_singleton.mp hp]; simp [P]⟩
  have hD : pat.numZeroEntries = 3 := by decide
  have hrhs : traceShiftRHS M p₀ q ≠ 0 := by
    intro h0; have h00 := congrFun h0 (0, 0)
    rw [traceShiftRHS_apply, Matrix.one_mul, hermitianBasisMatrix_apply, vecCol_apply,
      hermitianBasisElem_diagIdx] at h00
    simp only [q, vecCol_apply, P, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.single_apply, show p₀ ≠ 0 from by decide, false_and, ↓reduceIte, sub_zero,
      Pi.zero_apply] at h00
    exact one_ne_zero h00
  refine ⟨hP, htr, hsat, by simp [M, q], hD, by rw [hD],
    (traceconstr_exists_equiv M p₀ q).mp ⟨P, hP, htr, by simp [M, q]⟩, hrhs, fun M'' ⟨_, hx⟩ ↦ ?_⟩
  apply hrhs; rw [← hx]; ext row; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact Finset.sum_eq_zero fun c _ ↦ Fin.elim0 (c.cast (by rw [hD]))

/-- Real subspace of trace-zero `2 × 2` Hermitian matrices with `(0, 1)` entry vanishing. -/
def zeroOffDiagTraceZeroSubmodule : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := { P | P.IsHermitian ∧ P.trace = 0 ∧ P 0 1 = 0 }
  add_mem' := fun ⟨hA1, hA2, hA3⟩ ⟨hB1, hB2, hB3⟩ ↦
    ⟨hA1.add hB1, by simp [Matrix.trace_add, hA2, hB2], by simp [hA3, hB3]⟩
  zero_mem' := ⟨Matrix.isHermitian_zero, by simp, rfl⟩
  smul_mem' := fun c _ ⟨hA1, hA2, hA3⟩ ↦
    ⟨hA1.smul (star_trivial c), by simp [Matrix.trace_smul, hA2], by simp [hA3]⟩

private lemma eq_diag_of_isHermitian_zero {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.IsHermitian) (h01 : P 0 1 = 0) :
    P = Matrix.diagonal ![((P 0 0).re : ℂ), P.trace - ((P 0 0).re : ℂ)] := by
  have hP10 : P 1 0 = 0 := by rw [← hP.apply 1 0, h01, star_zero]
  have him0 : (P 0 0).im = 0 := by
    have := congrArg Complex.im (hP.apply 0 0); simp at this; linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (P 0 0).re = t := ⟨_, rfl⟩
  have h00 : P 0 0 = (t : ℂ) := Complex.ext ht him0
  have h11 : P 1 1 = P.trace - (t : ℂ) := by simp [Matrix.trace_fin_two, h00]
  rw [← ht] at h11; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, hP10, h11]

/-- **Erratum Counterexample 2 for Proposition 5 (`identzero`)**: for `N_C = 2`, specifying
`P 0 1 = 0` (`1` entry) forces `P 1 0 = 0` by Hermitian symmetry, so under `trace P = 1` the
solution space has real dimension `1` rather than `2^2 - 1 - 1 = 2`. -/
theorem identzero_erratum_single_offdiag_counterexample :
    (∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.IsHermitian → P 0 1 = 0 → P 1 0 = 0) ∧
    (∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.IsHermitian → P.trace = 1 → P 0 1 = 0 →
      P = Matrix.diagonal ![((P 0 0).re : ℂ), ((1 - (P 0 0).re : ℝ) : ℂ)]) ∧
    Module.finrank ℝ zeroOffDiagTraceZeroSubmodule = 1 := by
  refine ⟨fun P hP h01 ↦ by rw [← hP.apply 1 0, h01, star_zero], fun P hP htr h01 ↦ ?_, ?_⟩
  · have hPeq := eq_diag_of_isHermitian_zero hP h01
    rw [htr] at hPeq; rw [Complex.ofReal_sub, Complex.ofReal_one]; exact hPeq
  let e : zeroOffDiagTraceZeroSubmodule ≃ₗ[ℝ] ℝ :=
    { toFun := fun P ↦ (P.1 0 0).re
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul]
      invFun := fun t ↦
        ⟨Matrix.diagonal ![(t : ℂ), (-t : ℂ)],
          Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp),
          by simp, rfl⟩
      left_inv := fun ⟨P, hP, htr, h01⟩ ↦ Subtype.ext <| by
        have hPeq := eq_diag_of_isHermitian_zero hP h01
        rw [htr, zero_sub] at hPeq; exact hPeq.symm
      right_inv := fun _ ↦ by simp }
  rw [e.finrank_eq, Module.finrank_self]

end ZeroPatternReduction

end Papers.arxiv_2403_15596
