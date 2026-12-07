module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Lie.AffineKacMoody.StringFunctions
public import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation
public import Mathlib.LinearAlgebra.Matrix.Dual

import Mathlib.Tactic.Simproc.IsIndecomposable

/-!
# Concrete $A_3 \cong D_3$ Root System and Weyl Group Realization

This module constructs the canonical $A_3 \cong D_3$ root system on $\mathbb{Q}^3$ via
`CartanMatrix.Realisation` and `CartanMatrix.A 3`, verifies all untwisted affine Kac–Moody
invariants for $\widehat{\mathfrak{sl}}_4$, and establishes the explicit equivalence between
its Weyl group and the $24$-element group of even-signed permutations of $\mathrm{Fin}\;3$.

## Main declarations

* `Papers.arxiv_2403_03464.isFiniteCartan_A3`, `Papers.arxiv_2403_03464.a3SimpleRoot`,
  `Papers.arxiv_2403_03464.a3Realisation`, `Papers.arxiv_2403_03464.a3RootPairing`,
  `Papers.arxiv_2403_03464.a3Base`: concrete realization of the $A_3 \cong D_3$ root system on
  `Fin 3 → ℚ` together with its `IsRootSystem`, `IsCrystallographic`, `IsReduced`, and
  `IsIrreducible` instances.
* `Papers.arxiv_2403_03464.normalizedRootForm_a3`,
  `Papers.arxiv_2403_03464.a3Base_highestRoot`,
  `Papers.arxiv_2403_03464.a3Base_dualCoxeterNumber`,
  `Papers.arxiv_2403_03464.a3Base_weylVector`,
  `Papers.arxiv_2403_03464.a3Base_fundamentalWeight_zero`,
  `Papers.arxiv_2403_03464.a3Base_fundamentalWeight_one`,
  `Papers.arxiv_2403_03464.a3Base_fundamentalWeight_two`: exact values of the normalized
  bilinear form, highest root, dual Coxeter number $h^\vee = 4$, Weyl vector $\bar{\rho}$, and
  fundamental weights $\omega_0, \omega_1, \omega_2$.
* `Papers.arxiv_2403_03464.mem_longRootSublattice_a3_iff`,
  `Papers.arxiv_2403_03464.mem_finiteWeightLattice_a3_iff`: coordinate characterizations of
  the long-root lattice $D_3$ and the finite weight lattice $P_{\mathrm{wt}}$.
* `Papers.arxiv_2403_03464.a3AffineWeight`, `Papers.arxiv_2403_03464.a3Weight2000`,
  `Papers.arxiv_2403_03464.a3Weight0020`, `Papers.arxiv_2403_03464.a3Weight0101`,
  `Papers.arxiv_2403_03464.a3Weight1100`, `Papers.arxiv_2403_03464.a3Weight0011`,
  `Papers.arxiv_2403_03464.a3Weight0002`: affine weight constructor by Dynkin labels and the
  six level-$2$ integrable dominant weights of $\widehat{\mathfrak{sl}}_4$.
* `Papers.arxiv_2403_03464.D3SignedPerm`, `Papers.arxiv_2403_03464.a3WeylGroupEquiv`:
  explicit $24$-element signed-permutation model of $W(A_3) \cong W(D_3)$ compatible with the
  weight-space action and `TauCeti.weylSign`.
* `Papers.arxiv_2403_03464.a3EvenCosetCoeff`, `Papers.arxiv_2403_03464.a3Omega0CosetCoeff`:
  explicit $W(D_3)$-invariant, $2 D_3$-periodic coefficient builders supported on $D_3$ and
  $\omega_0 + D_3$.

## Source correspondence

* Section 2.4 (`\ref{th:sl4strfun}`) of `arXiv:2403.03464v2`: root-system, weight-lattice,
  and level-$2$ integrable dominant weight realization for $(\widehat{\mathfrak{sl}}_4)_2$.

## Formalization notes

None.
-/

public section

open Set Function Matrix PaperLib PaperLib.AffineKacMoody

namespace Papers.arxiv_2403_03464

/-! ### 1. Concrete $A_3 \cong D_3$ Realisation and Root Pairing -/

/-- The Cartan matrix `CartanMatrix.A 3` is a finite-type Cartan matrix. -/
theorem isFiniteCartan_A3 : (CartanMatrix.A 3).IsFiniteCartan where
  diag i := by simpa using congrFun (CartanMatrix.A_diag 3) i
  offDiag_nonpos i j h := CartanMatrix.A_apply_le_zero_of_ne 3 i j h
  zero_comm i j := by
    have hsym : CartanMatrix.A 3 i j = CartanMatrix.A 3 j i := by
      simpa using congrFun₂ (CartanMatrix.A_transpose 3) j i
    rw [hsym]
  exists_posDef := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
    have hmul : Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℤ)) * CartanMatrix.A 3 =
        CartanMatrix.A 3 := by
      ext i j; simp
    rw [hmul, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian], fun v hv ↦ ?_⟩
    have hquad : star v ⬝ᵥ CartanMatrix.A 3 *ᵥ v =
        v 0 ^ 2 + (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + v 2 ^ 2 := by
      rw [CartanMatrix.A_three]
      simp [dotProduct, mulVec, Fin.sum_univ_three]
      ring
    rw [hquad]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      ext i
      fin_cases i <;> simp [hall]
    rcases hne with h0 | h1 | h2
    · have := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
    · have := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (2 * v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
    · have := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2)]

private lemma isIndecomposable_A3 : (CartanMatrix.A 3).IsIndecomposable := by
  simp only [CartanMatrix.A_three, reduceIsIndecomposable]

/-- The three simple roots of $A_3 \cong D_3$ in $\mathbb{Q}^3$:
$\beta_0 = (0, 1, -1)$, $\beta_1 = (1, -1, 0)$, $\beta_2 = (0, 1, 1)$. -/
@[expose] def a3SimpleRoot : Fin 3 → (Fin 3 → ℚ) :=
  ![![0, 1, -1], ![1, -1, 0], ![0, 1, 1]]

@[simp] lemma a3SimpleRoot_zero : a3SimpleRoot 0 = ![0, 1, -1] := rfl
@[simp] lemma a3SimpleRoot_one : a3SimpleRoot 1 = ![1, -1, 0] := rfl
@[simp] lemma a3SimpleRoot_two : a3SimpleRoot 2 = ![0, 1, 1] := rfl

private lemma a3_dotProduct_eq (x y : Fin 3 → ℚ) :
    (dotProductEquiv ℚ (Fin 3)).toLinearMap x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  change dotProduct x y = _
  simp [dotProduct, Fin.sum_univ_three]

/-- The concrete Cartan matrix realization of $A_3 \cong D_3$ on `Fin 3 → ℚ` with the standard
dot-product pairing. -/
@[expose] noncomputable def a3Realisation :
    CartanMatrix.Realisation (Fin 3) ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) where
  sRoot := a3SimpleRoot
  sCoroot := a3SimpleRoot
  matrix := CartanMatrix.A 3
  isCartan := isFiniteCartan_A3
  pairing := (dotProductEquiv ℚ (Fin 3)).toLinearMap
  isPerfPair := LinearEquiv.instIsPerfPair _
  pairingMatrix i j := by
    rw [a3_dotProduct_eq, CartanMatrix.A_three]
    fin_cases i <;> fin_cases j <;> norm_num [a3SimpleRoot]

/-- The $A_3 \cong D_3$ root pairing associated to `a3Realisation`. -/
noncomputable abbrev a3RootPairing :
    RootPairing a3Realisation.idx ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) :=
  a3Realisation.toRootPairing

/-- The simple-root base of `a3RootPairing`. -/
noncomputable abbrev a3Base : a3RootPairing.Base :=
  a3Realisation.rootPairingBase

private lemma span_range_a3SimpleRoot : Submodule.span ℚ (range a3SimpleRoot) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x =
      ((x 0 + x 1 - x 2) / 2) • a3SimpleRoot 0 +
        (x 0) • a3SimpleRoot 1 +
        ((x 0 + x 1 + x 2) / 2) • a3SimpleRoot 2 := by
    ext i
    fin_cases i <;> simp [a3SimpleRoot] <;> ring
  rw [hx]
  exact add_mem
    (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- Finiteness (`Fintype`) of the root index set `a3Realisation.idx`. -/
noncomputable scoped instance instFintypeA3Idx : Fintype a3Realisation.idx :=
  Fintype.ofFinite a3Realisation.idx

/-- Nonemptiness of the root index set `a3Realisation.idx`. -/
scoped instance instNonemptyA3Idx : Nonempty a3Realisation.idx :=
  ⟨a3Realisation.baseIdx 0⟩

/-- `a3RootPairing` is a root system. -/
scoped instance instIsRootSystemA3 : a3RootPairing.IsRootSystem :=
  a3Realisation.isRootSystem_toRootPairing span_range_a3SimpleRoot span_range_a3SimpleRoot

/-- `a3RootPairing` is crystallographic. -/
scoped instance instIsCrystallographicA3 : a3RootPairing.IsCrystallographic :=
  inferInstanceAs a3Realisation.toRootPairing.IsCrystallographic

/-- `a3RootPairing` is reduced. -/
scoped instance instIsReducedA3 : a3RootPairing.IsReduced :=
  inferInstanceAs a3Realisation.toRootPairing.IsReduced

/-- `a3RootPairing` is irreducible. -/
scoped instance instIsIrreducibleA3 : a3RootPairing.IsIrreducible :=
  a3Realisation.isIrreducible_toRootPairing span_range_a3SimpleRoot isIndecomposable_A3

/-! ### 2. Explicit Enumeration of the 12 Roots of $A_3 \cong D_3$ -/

private def a3RootVec : Fin 12 → (Fin 3 → ℚ)
  | 0 => ![0, 1, -1]
  | 1 => ![1, -1, 0]
  | 2 => ![0, 1, 1]
  | 3 => ![1, 0, -1]
  | 4 => ![1, 0, 1]
  | 5 => ![1, 1, 0]
  | 6 => ![0, -1, 1]
  | 7 => ![-1, 1, 0]
  | 8 => ![0, -1, -1]
  | 9 => ![-1, 0, 1]
  | 10 => ![-1, 0, -1]
  | 11 => ![-1, -1, 0]

private lemma mem_a3Realisation_idx_iff (p : (Fin 3 → ℚ) × (Fin 3 → ℚ)) :
    p ∈ a3Realisation.idx ↔
      ∃ w ∈ a3Realisation.weylGroup, ∃ i : Fin 3,
        (w.1 (a3SimpleRoot i), w.2 (a3SimpleRoot i)) = p := by
  rw [CartanMatrix.Realisation.idx_eq_smul, Set.mem_smul]
  constructor
  · rintro ⟨w, -, q, ⟨i, rfl⟩, rfl⟩
    exact ⟨w.1, w.2, i, rfl⟩
  · rintro ⟨w, hw, i, rfl⟩
    exact ⟨⟨w, hw⟩, Set.mem_univ _, (a3SimpleRoot i, a3SimpleRoot i), ⟨i, rfl⟩, rfl⟩

private lemma a3Realisation_reflection_eq_coreflection (i : Fin 3) :
    a3Realisation.reflection i = a3Realisation.coreflection i := by
  ext x j
  rw [CartanMatrix.Realisation.reflection_apply, CartanMatrix.Realisation.coreflection_apply]
  change (x - (dotProductEquiv ℚ (Fin 3)).toLinearMap x (a3SimpleRoot i) •
      a3SimpleRoot i) j =
    (x - (dotProductEquiv ℚ (Fin 3)).toLinearMap (a3SimpleRoot i) x •
      a3SimpleRoot i) j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a3_dotProduct_eq]
  ring

private lemma a3Realisation_reflection_apply_zero (v : Fin 3 → ℚ) :
    a3Realisation.reflection 0 v = ![v 0, v 2, v 1] := by
  ext j
  rw [CartanMatrix.Realisation.reflection_apply]
  change (v - (dotProductEquiv ℚ (Fin 3)).toLinearMap v (a3SimpleRoot 0) •
    a3SimpleRoot 0) j = _
  rw [a3_dotProduct_eq]
  fin_cases j <;> simp [a3SimpleRoot]

private lemma a3Realisation_reflection_apply_one (v : Fin 3 → ℚ) :
    a3Realisation.reflection 1 v = ![v 1, v 0, v 2] := by
  ext j
  rw [CartanMatrix.Realisation.reflection_apply]
  change (v - (dotProductEquiv ℚ (Fin 3)).toLinearMap v (a3SimpleRoot 1) •
    a3SimpleRoot 1) j = _
  rw [a3_dotProduct_eq]
  fin_cases j <;> simp [a3SimpleRoot]

private lemma a3Realisation_reflection_apply_two (v : Fin 3 → ℚ) :
    a3Realisation.reflection 2 v = ![v 0, -v 2, -v 1] := by
  ext j
  rw [CartanMatrix.Realisation.reflection_apply]
  change (v - (dotProductEquiv ℚ (Fin 3)).toLinearMap v (a3SimpleRoot 2) •
    a3SimpleRoot 2) j = _
  rw [a3_dotProduct_eq]
  fin_cases j <;> simp [a3SimpleRoot]

private lemma a3Realisation_weyl_fst_eq_snd
    {w : ((Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) × ((Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))}
    (hw : w ∈ a3Realisation.weylGroup) : w.1 = w.2 := by
  induction hw using CartanMatrix.Realisation.weylGroup.induction with
  | mem i => exact a3Realisation_reflection_eq_coreflection i
  | one => rfl
  | mul u v _ _ hu hv => simp [hu, hv]

private lemma a3Realisation_idx_fst_eq_snd (p : a3Realisation.idx) : p.1.1 = p.1.2 := by
  obtain ⟨w, hw, i, hi⟩ := (mem_a3Realisation_idx_iff p.1).mp p.2
  have heq := a3Realisation_weyl_fst_eq_snd hw
  have h1 : p.1.1 = w.1 (a3SimpleRoot i) := by rw [← hi]
  have h2 : p.1.2 = w.2 (a3SimpleRoot i) := by rw [← hi]
  rw [h1, h2, heq]

private lemma a3RootVec_mem_idx (k : Fin 12) : (a3RootVec k, a3RootVec k) ∈ a3Realisation.idx := by
  have h0 : (a3RootVec 0, a3RootVec 0) ∈ a3Realisation.idx := a3Realisation.sPair_mem_idx 0
  have h1 : (a3RootVec 1, a3RootVec 1) ∈ a3Realisation.idx := a3Realisation.sPair_mem_idx 1
  have h2 : (a3RootVec 2, a3RootVec 2) ∈ a3Realisation.idx := a3Realisation.sPair_mem_idx 2
  have step (i : Fin 3) {v : Fin 3 → ℚ} (hv : (v, v) ∈ a3Realisation.idx) :
      (a3Realisation.reflection i v, a3Realisation.reflection i v) ∈ a3Realisation.idx := by
    have h := a3Realisation.apply_mem_idx (a3Realisation.mem_weyl i) hv
    rwa [← a3Realisation_reflection_eq_coreflection i] at h
  have h3 : (a3RootVec 3, a3RootVec 3) ∈ a3Realisation.idx := by
    have h := step 1 h0; rwa [a3Realisation_reflection_apply_one] at h
  have h4 : (a3RootVec 4, a3RootVec 4) ∈ a3Realisation.idx := by
    have h := step 1 h2; rwa [a3Realisation_reflection_apply_one] at h
  have h5 : (a3RootVec 5, a3RootVec 5) ∈ a3Realisation.idx := by
    have h := step 0 h4; rwa [a3Realisation_reflection_apply_zero] at h
  have h6 : (a3RootVec 6, a3RootVec 6) ∈ a3Realisation.idx := by
    have h := step 0 h0; rwa [a3Realisation_reflection_apply_zero] at h
  have h7 : (a3RootVec 7, a3RootVec 7) ∈ a3Realisation.idx := by
    have h := step 1 h1; rwa [a3Realisation_reflection_apply_one] at h
  have h8 : (a3RootVec 8, a3RootVec 8) ∈ a3Realisation.idx := by
    have h := step 2 h2; rwa [a3Realisation_reflection_apply_two] at h
  have h9 : (a3RootVec 9, a3RootVec 9) ∈ a3Realisation.idx := by
    have h := step 1 h6; rwa [a3Realisation_reflection_apply_one] at h
  have h10 : (a3RootVec 10, a3RootVec 10) ∈ a3Realisation.idx := by
    have h := step 1 h8; rwa [a3Realisation_reflection_apply_one] at h
  have h11 : (a3RootVec 11, a3RootVec 11) ∈ a3Realisation.idx := by
    have h := step 0 h10; rwa [a3Realisation_reflection_apply_zero] at h
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11

private lemma a3RootVec_injective : Function.Injective a3RootVec := by
  intro i j h
  have h' : (a3RootVec i 0, a3RootVec i 1, a3RootVec i 2) =
      (a3RootVec j 0, a3RootVec j 1, a3RootVec j 2) := by rw [h]
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [a3RootVec] at h')

private lemma mem_range_a3RootVec_of_coords {v : Fin 3 → ℚ}
    (hc : ∀ j : Fin 3, v j = 0 ∨ v j = 1 ∨ v j = -1)
    (hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 2) : v ∈ Set.range a3RootVec := by
  have hmk (k : Fin 12) (h0 : v 0 = a3RootVec k 0) (h1 : v 1 = a3RootVec k 1)
      (h2 : v 2 = a3RootVec k 2) : v ∈ Set.range a3RootVec :=
    ⟨k, by ext j; fin_cases j <;> simp [h0, h1, h2]⟩
  rcases hc 0 with h0 | h0 | h0 <;> rcases hc 1 with h1 | h1 | h1 <;>
    rcases hc 2 with h2 | h2 | h2
  all_goals first
    | (rw [h0, h1, h2] at hsq; norm_num at hsq; done)
    | (refine hmk 0 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 1 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 2 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 3 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 4 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 5 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 6 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 7 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 8 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 9 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 10 ?_ ?_ ?_ <;> (simp [h0, h1, h2, a3RootVec]; done))
    | (refine hmk 11 ?_ ?_ ?_ <;> simp [h0, h1, h2, a3RootVec])

private lemma a3Realisation_idx_mem_range (p : a3Realisation.idx) :
    p.1.1 ∈ Set.range a3RootVec := by
  let P : (Fin 3 → ℚ) → Prop :=
    fun v ↦ (∀ j : Fin 3, v j = 0 ∨ v j = 1 ∨ v j = -1) ∧ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 2
  have hrefl (i : Fin 3) {v : Fin 3 → ℚ} (hv : P v) : P (a3Realisation.reflection i v) := by
    obtain ⟨hc, hsq⟩ := hv
    match i with
    | 0 =>
      rw [a3Realisation_reflection_apply_zero]
      refine ⟨fun j ↦ by fin_cases j <;> simp [hc 0, hc 1, hc 2], by simp; linarith⟩
    | 1 =>
      rw [a3Realisation_reflection_apply_one]
      refine ⟨fun j ↦ by fin_cases j <;> simp [hc 0, hc 1, hc 2], by simp; linarith⟩
    | 2 =>
      rw [a3Realisation_reflection_apply_two]
      refine ⟨fun j ↦ ?_, by simp; linarith⟩
      fin_cases j
      · simpa using hc 0
      · rcases hc 2 with h | h | h <;> simp [h]
      · rcases hc 1 with h | h | h <;> simp [h]
  obtain ⟨w, hw, i, hi⟩ := (mem_a3Realisation_idx_iff p.1).mp p.2
  have h1 : p.1.1 = w.1 (a3SimpleRoot i) := by rw [← hi]
  rw [h1]
  have hbase : P (a3SimpleRoot i) := by
    fin_cases i <;>
      refine ⟨fun j ↦ by fin_cases j <;> simp [a3SimpleRoot], by norm_num [a3SimpleRoot]⟩
  have hmaps : ∀ {g : ((Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) × ((Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))},
      g ∈ a3Realisation.weylGroup → ∀ x, P x → P (g.1 x) := by
    intro g hg
    induction hg using CartanMatrix.Realisation.weylGroup.induction with
    | mem j => intro x hx; exact hrefl j hx
    | one => intro x hx; exact hx
    | mul a b _ _ ha hb => intro x hx; exact ha _ (hb _ hx)
  exact mem_range_a3RootVec_of_coords (hmaps hw _ hbase).1 (hmaps hw _ hbase).2

private noncomputable def a3IdxEquiv : Fin 12 ≃ a3Realisation.idx :=
  Equiv.ofBijective (fun k ↦ ⟨(a3RootVec k, a3RootVec k), a3RootVec_mem_idx k⟩)
    ⟨fun i j h ↦ a3RootVec_injective (by simpa using congrArg (fun p ↦ p.1.1) h),
     fun p ↦ by
       obtain ⟨k, hk⟩ := a3Realisation_idx_mem_range p
       refine ⟨k, Subtype.ext (Prod.ext hk ?_)⟩
       dsimp only
       rw [← a3Realisation_idx_fst_eq_snd p, hk]⟩

private lemma a3IdxEquiv_val (k : Fin 12) :
    (a3IdxEquiv k : (Fin 3 → ℚ) × (Fin 3 → ℚ)) = (a3RootVec k, a3RootVec k) := rfl

private lemma a3RootPairing_coroot'_apply (p : a3Realisation.idx) (x : Fin 3 → ℚ) :
    a3RootPairing.coroot' p x = x 0 * p.1.1 0 + x 1 * p.1.1 1 + x 2 * p.1.1 2 := by
  change a3RootPairing.toLinearMap x (a3RootPairing.coroot p) = _
  rw [CartanMatrix.Realisation.toRootPairing_toLinearMap,
    CartanMatrix.Realisation.toRootPairing_coroot, ← a3Realisation_idx_fst_eq_snd p]
  exact a3_dotProduct_eq x p.1.1

private lemma a3RootPairing_root'_apply (p : a3Realisation.idx) (x : Fin 3 → ℚ) :
    a3RootPairing.root' p x = p.1.1 0 * x 0 + p.1.1 1 * x 1 + p.1.1 2 * x 2 := by
  change a3RootPairing.toLinearMap (a3RootPairing.root p) x = _
  rw [CartanMatrix.Realisation.toRootPairing_toLinearMap,
    CartanMatrix.Realisation.toRootPairing_root]
  exact a3_dotProduct_eq p.1.1 x

private lemma a3_coroot'_baseEquiv (j : Fin 3) (x : Fin 3 → ℚ) :
    a3RootPairing.coroot' (a3Realisation.rootPairingBaseEquiv j) x =
      x 0 * a3SimpleRoot j 0 + x 1 * a3SimpleRoot j 1 + x 2 * a3SimpleRoot j 2 := by
  rw [a3RootPairing_coroot'_apply, CartanMatrix.Realisation.val_rootPairingBaseEquiv_apply]
  rfl

private lemma a3_eq_of_forall_coroot'_baseEquiv {x y : Fin 3 → ℚ}
    (h : ∀ j : Fin 3,
      a3RootPairing.coroot' (a3Realisation.rootPairingBaseEquiv j) x =
        a3RootPairing.coroot' (a3Realisation.rootPairingBaseEquiv j) y) :
    x = y := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [a3_coroot'_baseEquiv] at h0 h1 h2
  norm_num [a3SimpleRoot] at h0 h1 h2
  ext i
  fin_cases i <;> dsimp <;> linarith

/-! ### 3. Exact Affine Kac–Moody Invariants of $A_3 \cong D_3$ -/

/-- The Weyl vector of `a3Base` is $\bar{\rho} = (2, 1, 0)$. -/
theorem a3Base_weylVector : TauCeti.weylVector a3RootPairing a3Base = ![2, 1, 0] := by
  refine a3_eq_of_forall_coroot'_baseEquiv fun j ↦ ?_
  rw [TauCeti.coroot'_weylVector a3RootPairing a3Base (a3Realisation.rootPairingBaseEquiv j).2,
    a3_coroot'_baseEquiv]
  fin_cases j <;> norm_num [a3SimpleRoot]

/-- The highest root of `a3Base` is $\theta = (1, 1, 0)$. -/
theorem a3Base_highestRoot : a3RootPairing.root a3Base.highestRoot = ![1, 1, 0] := by
  have hdom : ∀ i ∈ a3Base.support, 0 ≤ a3RootPairing.root' i (![2, 1, 0] : Fin 3 → ℚ) := by
    intro i hi
    obtain ⟨j, hj⟩ := a3Realisation.rootPairingBaseEquiv.surjective ⟨i, hi⟩
    have hij : i = (a3Realisation.rootPairingBaseEquiv j : a3Realisation.idx) :=
      congrArg Subtype.val hj.symm
    rw [hij, a3RootPairing_root'_apply, CartanMatrix.Realisation.val_rootPairingBaseEquiv_apply]
    change 0 ≤ a3SimpleRoot j 0 * 2 + a3SimpleRoot j 1 * 1 + a3SimpleRoot j 2 * 0
    fin_cases j <;> norm_num [a3SimpleRoot]
  have hle := RootPairing.root'_le_root'_highestRoot (b := a3Base) hdom (a3IdxEquiv 5)
  obtain ⟨k, hk⟩ := a3IdxEquiv.surjective a3Base.highestRoot
  rw [← hk] at hle ⊢
  rw [a3RootPairing_root'_apply, a3RootPairing_root'_apply, a3IdxEquiv_val, a3IdxEquiv_val] at hle
  rw [CartanMatrix.Realisation.toRootPairing_root, a3IdxEquiv_val]
  dsimp only at hle ⊢
  fin_cases k <;> first | (norm_num [a3RootVec] at hle; done) | simp [a3RootVec]

/-- The dual Coxeter number of `a3Base` is $h^\vee = 4$. -/
theorem a3Base_dualCoxeterNumber : a3Base.dualCoxeterNumber = 4 := by
  rw [RootPairing.Base.dualCoxeterNumber_def]
  have hht : (a3Base.flip.height a3Base.highestRoot : ℚ) = 3 := by
    rw [← TauCeti.coroot'_weylVector_eq_height_flip a3RootPairing a3Base a3Base.highestRoot,
      a3Base_weylVector, a3RootPairing_coroot'_apply]
    have hθ : a3Base.highestRoot.1.1 = ![1, 1, 0] := by
      simpa [CartanMatrix.Realisation.toRootPairing_root] using a3Base_highestRoot
    rw [hθ]
    norm_num
  have hhtZ : a3Base.flip.height a3Base.highestRoot = 3 := by exact_mod_cast hht
  omega

/-- The normalized root bilinear form of `a3Base` is the standard dot product on $\mathbb{Q}^3$.
-/
theorem normalizedRootForm_a3 (x y : Fin 3 → ℚ) :
    AffineKacMoody.normalizedRootForm a3Base x y = ∑ j : Fin 3, x j * y j := by
  have h12 : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  have hRF (u v : Fin 3 → ℚ) :
      a3RootPairing.RootForm u v = 8 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by
    rw [RootPairing.rootForm_apply_apply, ← Equiv.sum_comp a3IdxEquiv]
    simp only [a3RootPairing_coroot'_apply, a3IdxEquiv_val]
    rw [h12]
    simp [a3RootVec]
    ring
  rw [AffineKacMoody.normalizedRootForm_apply, a3Base_highestRoot, hRF, hRF, Fin.sum_univ_three]
  norm_num
  ring

/-- The $0$-th fundamental weight of `a3Base` is $\omega_0 = (1/2, 1/2, -1/2)$. -/
theorem a3Base_fundamentalWeight_zero :
    AffineKacMoody.fundamentalWeight a3Base (a3Realisation.rootPairingBaseEquiv 0) =
      ![1 / 2, 1 / 2, -1 / 2] := by
  refine a3_eq_of_forall_coroot'_baseEquiv fun j ↦ ?_
  match j with
  | 0 =>
    rw [AffineKacMoody.coroot'_fundamentalWeight_self, a3_coroot'_baseEquiv]
    norm_num [a3SimpleRoot]
  | 1 =>
    rw [AffineKacMoody.coroot'_fundamentalWeight_of_ne a3Base
      (a3Realisation.rootPairingBaseEquiv.injective.ne (by decide)), a3_coroot'_baseEquiv]
    norm_num [a3SimpleRoot]
  | 2 =>
    rw [AffineKacMoody.coroot'_fundamentalWeight_of_ne a3Base
      (a3Realisation.rootPairingBaseEquiv.injective.ne (by decide)), a3_coroot'_baseEquiv]
    norm_num [a3SimpleRoot]

/-- The $1$-st fundamental weight of `a3Base` is $\omega_1 = (1, 0, 0)$. -/
theorem a3Base_fundamentalWeight_one :
    AffineKacMoody.fundamentalWeight a3Base (a3Realisation.rootPairingBaseEquiv 1) =
      ![1, 0, 0] := by
  refine a3_eq_of_forall_coroot'_baseEquiv fun j ↦ ?_
  match j with
  | 0 =>
    rw [AffineKacMoody.coroot'_fundamentalWeight_of_ne a3Base
      (a3Realisation.rootPairingBaseEquiv.injective.ne (by decide)), a3_coroot'_baseEquiv]
    norm_num [a3SimpleRoot]
  | 1 =>
    rw [AffineKacMoody.coroot'_fundamentalWeight_self, a3_coroot'_baseEquiv]
    norm_num [a3SimpleRoot]
  | 2 =>
    rw [AffineKacMoody.coroot'_fundamentalWeight_of_ne a3Base
      (a3Realisation.rootPairingBaseEquiv.injective.ne (by decide)), a3_coroot'_baseEquiv]
    norm_num [a3SimpleRoot]

/-- The $2$-nd fundamental weight of `a3Base` is $\omega_2 = (1/2, 1/2, 1/2)$. -/
theorem a3Base_fundamentalWeight_two :
    AffineKacMoody.fundamentalWeight a3Base (a3Realisation.rootPairingBaseEquiv 2) =
      ![1 / 2, 1 / 2, 1 / 2] := by
  refine a3_eq_of_forall_coroot'_baseEquiv fun j ↦ ?_
  match j with
  | 0 =>
    rw [AffineKacMoody.coroot'_fundamentalWeight_of_ne a3Base
      (a3Realisation.rootPairingBaseEquiv.injective.ne (by decide)), a3_coroot'_baseEquiv]
    norm_num [a3SimpleRoot]
  | 1 =>
    rw [AffineKacMoody.coroot'_fundamentalWeight_of_ne a3Base
      (a3Realisation.rootPairingBaseEquiv.injective.ne (by decide)), a3_coroot'_baseEquiv]
    norm_num [a3SimpleRoot]
  | 2 =>
    rw [AffineKacMoody.coroot'_fundamentalWeight_self, a3_coroot'_baseEquiv]
    norm_num [a3SimpleRoot]

/-- Coordinate characterization of `AffineKacMoody.longRootSublattice a3Base` as the $D_3$ lattice
$\{n \in \mathbb{Z}^3 \mid n_0 + n_1 + n_2 \in 2\mathbb{Z}\}$. -/
theorem mem_longRootSublattice_a3_iff (v : Fin 3 → ℚ) :
    v ∈ AffineKacMoody.longRootSublattice a3Base ↔
      ∃ n : Fin 3 → ℤ, (∀ j, v j = (n j : ℚ)) ∧ Even (n 0 + n 1 + n 2) := by
  have hroot (j : Fin 3) :
      a3RootPairing.root (a3Realisation.rootPairingBaseEquiv j) = a3SimpleRoot j := by
    rw [CartanMatrix.Realisation.toRootPairing_root,
      CartanMatrix.Realisation.val_rootPairingBaseEquiv_apply]
    rfl
  have hgen (j : Fin 3) :
      (2 / AffineKacMoody.normalizedRootForm a3Base
          (a3RootPairing.root (a3Realisation.rootPairingBaseEquiv j))
          (a3RootPairing.root (a3Realisation.rootPairingBaseEquiv j))) •
        a3RootPairing.root (a3Realisation.rootPairingBaseEquiv j) = a3SimpleRoot j := by
    rw [hroot j]
    have hlen : AffineKacMoody.normalizedRootForm a3Base (a3SimpleRoot j) (a3SimpleRoot j) = 2 := by
      rw [normalizedRootForm_a3, Fin.sum_univ_three]
      fin_cases j <;> norm_num [a3SimpleRoot]
    rw [hlen, div_self two_ne_zero, one_smul]
  constructor
  · intro hv
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := a3Realisation.rootPairingBaseEquiv.surjective i
      dsimp only
      rw [hgen j]
      fin_cases j
      · exact ⟨![0, 1, -1], fun l ↦ by fin_cases l <;> rfl, ⟨0, by norm_num⟩⟩
      · exact ⟨![1, -1, 0], fun l ↦ by fin_cases l <;> rfl, ⟨0, by norm_num⟩⟩
      · exact ⟨![0, 1, 1], fun l ↦ by fin_cases l <;> rfl, ⟨1, by norm_num⟩⟩
    | zero => exact ⟨0, fun _ ↦ by simp, ⟨0, by norm_num⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, hn, a, ha⟩ := hx
      obtain ⟨m, hm, b, hb⟩ := hy
      refine ⟨n + m, fun j ↦ by simp [hn j, hm j], ⟨a + b, ?_⟩⟩
      simp only [Pi.add_apply]; linarith
    | neg x _ hx =>
      obtain ⟨n, hn, a, ha⟩ := hx
      refine ⟨-n, fun j ↦ by simp [hn j], ⟨-a, ?_⟩⟩
      simp only [Pi.neg_apply]; linarith
  · rintro ⟨n, hn, k, hk⟩
    have hv : v = (k - n 2) • a3SimpleRoot 0 + n 0 • a3SimpleRoot 1 + k • a3SimpleRoot 2 := by
      ext j
      rw [hn j]
      have hk' : (n 0 : ℚ) + (n 1 : ℚ) + (n 2 : ℚ) = (k : ℚ) + (k : ℚ) := by exact_mod_cast hk
      fin_cases j <;> simp [a3SimpleRoot]; linarith
    rw [hv]
    have hmem (j : Fin 3) : a3SimpleRoot j ∈ AffineKacMoody.longRootSublattice a3Base := by
      rw [← hgen j]
      exact AffineKacMoody.longRootGen_mem_longRootSublattice a3Base
        (a3Realisation.rootPairingBaseEquiv j)
    exact add_mem (add_mem (zsmul_mem (hmem 0) _) (zsmul_mem (hmem 1) _)) (zsmul_mem (hmem 2) _)

/-- Coordinate characterization of `AffineKacMoody.finiteWeightLattice a3Base` as
$\mathbb{Z}^3 \cup (\mathbb{Z} + 1/2)^3$. -/
theorem mem_finiteWeightLattice_a3_iff (v : Fin 3 → ℚ) :
    v ∈ AffineKacMoody.finiteWeightLattice a3Base ↔
      (∃ n : Fin 3 → ℤ, ∀ j, v j = (n j : ℚ)) ∨
        (∃ n : Fin 3 → ℤ, ∀ j, v j = (n j : ℚ) + 1 / 2) := by
  rw [AffineKacMoody.mem_finiteWeightLattice_iff]
  constructor
  · intro hv
    obtain ⟨z₀, hz₀⟩ := hv (a3Realisation.rootPairingBaseEquiv 0)
    obtain ⟨z₁, hz₁⟩ := hv (a3Realisation.rootPairingBaseEquiv 1)
    obtain ⟨z₂, hz₂⟩ := hv (a3Realisation.rootPairingBaseEquiv 2)
    rw [a3_coroot'_baseEquiv] at hz₀ hz₁ hz₂
    norm_num [a3SimpleRoot] at hz₀ hz₁ hz₂
    rcases Int.even_or_odd (z₀ + z₂) with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      refine ⟨![m + z₁, m, z₂ - m], fun j ↦ ?_⟩
      have hmq : (z₀ : ℚ) + (z₂ : ℚ) = (m : ℚ) + (m : ℚ) := by exact_mod_cast hm
      fin_cases j <;> simp <;> linarith
    · right
      refine ⟨![m + z₁, m, z₂ - m - 1], fun j ↦ ?_⟩
      have hmq : (z₀ : ℚ) + (z₂ : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hm
      fin_cases j <;> simp <;> linarith
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩) i
    · obtain ⟨j, rfl⟩ := a3Realisation.rootPairingBaseEquiv.surjective i
      rw [a3_coroot'_baseEquiv, hn 0, hn 1, hn 2]
      fin_cases j
      · exact ⟨n 1 - n 2, by simp [a3SimpleRoot]; ring⟩
      · exact ⟨n 0 - n 1, by simp [a3SimpleRoot]; ring⟩
      · exact ⟨n 1 + n 2, by simp [a3SimpleRoot]⟩
    · obtain ⟨j, rfl⟩ := a3Realisation.rootPairingBaseEquiv.surjective i
      rw [a3_coroot'_baseEquiv, hn 0, hn 1, hn 2]
      fin_cases j
      · exact ⟨n 1 - n 2, by simp [a3SimpleRoot]; ring⟩
      · exact ⟨n 0 - n 1, by simp [a3SimpleRoot]; ring⟩
      · exact ⟨n 1 + n 2 + 1, by simp [a3SimpleRoot]; ring⟩

/-! ### 4. Affine Weight Constructor and Level-2 Integrable Dominant Weights -/

/-- Explicit constructor of an affine weight of $\widehat{\mathfrak{sl}}_4$ from its four affine
Dynkin labels $(k_0, k_1, k_2, k_3)$, normalized to null-root coordinate $0$. -/
@[expose] def a3AffineWeight (k₀ k₁ k₂ k₃ : ℤ) : AffineKacMoody.AffineWeight (Fin 3 → ℚ) where
  finitePart :=
    ![((k₁ + 2 * k₂ + k₃ : ℤ) : ℚ) / 2,
      ((k₁ + k₃ : ℤ) : ℚ) / 2,
      ((-k₁ + k₃ : ℤ) : ℚ) / 2]
  level := k₀ + k₁ + k₂ + k₃
  nullCoord := 0

lemma a3AffineWeight_finitePart (k₀ k₁ k₂ k₃ : ℤ) :
    (a3AffineWeight k₀ k₁ k₂ k₃).finitePart =
      k₁ • AffineKacMoody.fundamentalWeight a3Base (a3Realisation.rootPairingBaseEquiv 0) +
        k₂ • AffineKacMoody.fundamentalWeight a3Base (a3Realisation.rootPairingBaseEquiv 1) +
        k₃ • AffineKacMoody.fundamentalWeight a3Base (a3Realisation.rootPairingBaseEquiv 2) := by
  rw [a3Base_fundamentalWeight_zero, a3Base_fundamentalWeight_one, a3Base_fundamentalWeight_two]
  ext j
  fin_cases j <;> simp [a3AffineWeight] <;> ring

lemma affineCorootPairing_a3AffineWeight_none (k₀ k₁ k₂ k₃ : ℤ) :
    AffineKacMoody.affineCorootPairing a3Base none (a3AffineWeight k₀ k₁ k₂ k₃) = (k₀ : ℚ) := by
  rw [AffineKacMoody.affineCorootPairing_none, a3RootPairing_coroot'_apply]
  have hθ : a3Base.highestRoot.1.1 = ![1, 1, 0] := by
    simpa [CartanMatrix.Realisation.toRootPairing_root] using a3Base_highestRoot
  rw [hθ]
  simp [a3AffineWeight]
  ring

lemma affineCorootPairing_a3AffineWeight_zero (k₀ k₁ k₂ k₃ : ℤ) :
    AffineKacMoody.affineCorootPairing a3Base (some (a3Realisation.rootPairingBaseEquiv 0))
      (a3AffineWeight k₀ k₁ k₂ k₃) = (k₁ : ℚ) := by
  rw [AffineKacMoody.affineCorootPairing_some, a3_coroot'_baseEquiv]
  simp [a3AffineWeight, a3SimpleRoot]
  ring

lemma affineCorootPairing_a3AffineWeight_one (k₀ k₁ k₂ k₃ : ℤ) :
    AffineKacMoody.affineCorootPairing a3Base (some (a3Realisation.rootPairingBaseEquiv 1))
      (a3AffineWeight k₀ k₁ k₂ k₃) = (k₂ : ℚ) := by
  rw [AffineKacMoody.affineCorootPairing_some, a3_coroot'_baseEquiv]
  simp [a3AffineWeight, a3SimpleRoot]
  ring

lemma affineCorootPairing_a3AffineWeight_two (k₀ k₁ k₂ k₃ : ℤ) :
    AffineKacMoody.affineCorootPairing a3Base (some (a3Realisation.rootPairingBaseEquiv 2))
      (a3AffineWeight k₀ k₁ k₂ k₃) = (k₃ : ℚ) := by
  rw [AffineKacMoody.affineCorootPairing_some, a3_coroot'_baseEquiv]
  simp [a3AffineWeight, a3SimpleRoot]
  ring

/-- Every `a3AffineWeight k₀ k₁ k₂ k₃` with nonnegative Dynkin labels is an integrable dominant
weight at level `k₀ + k₁ + k₂ + k₃`. -/
theorem isIntegrableDominantWeight_a3AffineWeight {k₀ k₁ k₂ k₃ : ℤ}
    (h0 : 0 ≤ k₀) (h1 : 0 ≤ k₁) (h2 : 0 ≤ k₂) (h3 : 0 ≤ k₃) :
    AffineKacMoody.IsIntegrableDominantWeight a3Base (k₀ + k₁ + k₂ + k₃)
      (a3AffineWeight k₀ k₁ k₂ k₃) := by
  rw [AffineKacMoody.isIntegrableDominantWeight_iff_affineCorootPairing]
  refine ⟨by omega, rfl, rfl, (mem_finiteWeightLattice_iff a3Base).mpr fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨l, rfl⟩ := a3Realisation.rootPairingBaseEquiv.surjective i
    match l with
    | 0 =>
      exact ⟨k₁, (AffineKacMoody.affineCorootPairing_some _ _ _).symm.trans
        (affineCorootPairing_a3AffineWeight_zero k₀ k₁ k₂ k₃)⟩
    | 1 =>
      exact ⟨k₂, (AffineKacMoody.affineCorootPairing_some _ _ _).symm.trans
        (affineCorootPairing_a3AffineWeight_one k₀ k₁ k₂ k₃)⟩
    | 2 =>
      exact ⟨k₃, (AffineKacMoody.affineCorootPairing_some _ _ _).symm.trans
        (affineCorootPairing_a3AffineWeight_two k₀ k₁ k₂ k₃)⟩
  · cases j with
    | none =>
      rw [affineCorootPairing_a3AffineWeight_none]
      exact_mod_cast h0
    | some i =>
      obtain ⟨l, rfl⟩ := a3Realisation.rootPairingBaseEquiv.surjective i
      match l with
      | 0 => rw [affineCorootPairing_a3AffineWeight_zero]; exact_mod_cast h1
      | 1 => rw [affineCorootPairing_a3AffineWeight_one]; exact_mod_cast h2
      | 2 => rw [affineCorootPairing_a3AffineWeight_two]; exact_mod_cast h3

/-- The level-$2$ integrable dominant weight $(2, 0, 0, 0)$ of $\widehat{\mathfrak{sl}}_4$. -/
@[expose] def a3Weight2000 : AffineKacMoody.AffineWeight (Fin 3 → ℚ) := a3AffineWeight 2 0 0 0

/-- The level-$2$ integrable dominant weight $(0, 0, 2, 0)$ of $\widehat{\mathfrak{sl}}_4$. -/
@[expose] def a3Weight0020 : AffineKacMoody.AffineWeight (Fin 3 → ℚ) := a3AffineWeight 0 0 2 0

/-- The level-$2$ integrable dominant weight $(0, 1, 0, 1)$ of $\widehat{\mathfrak{sl}}_4$. -/
@[expose] def a3Weight0101 : AffineKacMoody.AffineWeight (Fin 3 → ℚ) := a3AffineWeight 0 1 0 1

/-- The level-$2$ integrable dominant weight $(1, 1, 0, 0)$ of $\widehat{\mathfrak{sl}}_4$. -/
@[expose] def a3Weight1100 : AffineKacMoody.AffineWeight (Fin 3 → ℚ) := a3AffineWeight 1 1 0 0

/-- The level-$2$ integrable dominant weight $(0, 0, 1, 1)$ of $\widehat{\mathfrak{sl}}_4$. -/
@[expose] def a3Weight0011 : AffineKacMoody.AffineWeight (Fin 3 → ℚ) := a3AffineWeight 0 0 1 1

/-- The level-$2$ integrable dominant weight $(0, 0, 0, 2)$ of $\widehat{\mathfrak{sl}}_4$. -/
@[expose] def a3Weight0002 : AffineKacMoody.AffineWeight (Fin 3 → ℚ) := a3AffineWeight 0 0 0 2

lemma a3Weight2000_finitePart : a3Weight2000.finitePart = ![0, 0, 0] := by
  ext j; fin_cases j <;> norm_num [a3Weight2000, a3AffineWeight]

lemma a3Weight0020_finitePart : a3Weight0020.finitePart = ![2, 0, 0] := by
  ext j; fin_cases j <;> norm_num [a3Weight0020, a3AffineWeight]

lemma a3Weight0101_finitePart : a3Weight0101.finitePart = ![1, 1, 0] := by
  ext j; fin_cases j <;> norm_num [a3Weight0101, a3AffineWeight]

lemma a3Weight1100_finitePart : a3Weight1100.finitePart = ![1 / 2, 1 / 2, -1 / 2] := by
  ext j; fin_cases j <;> norm_num [a3Weight1100, a3AffineWeight]

lemma a3Weight0011_finitePart : a3Weight0011.finitePart = ![3 / 2, 1 / 2, 1 / 2] := by
  ext j; fin_cases j <;> norm_num [a3Weight0011, a3AffineWeight]

lemma a3Weight0002_finitePart : a3Weight0002.finitePart = ![1, 1, 1] := by
  ext j; fin_cases j <;> norm_num [a3Weight0002, a3AffineWeight]

/-- `a3Weight2000` is a level-$2$ integrable dominant weight. -/
theorem isIntegrableDominantWeight_a3Weight2000 :
    AffineKacMoody.IsIntegrableDominantWeight a3Base 2 a3Weight2000 :=
  isIntegrableDominantWeight_a3AffineWeight (k₀ := 2) (k₁ := 0) (k₂ := 0) (k₃ := 0)
    (by omega) (by omega) (by omega) (by omega)

/-- `a3Weight0020` is a level-$2$ integrable dominant weight. -/
theorem isIntegrableDominantWeight_a3Weight0020 :
    AffineKacMoody.IsIntegrableDominantWeight a3Base 2 a3Weight0020 :=
  isIntegrableDominantWeight_a3AffineWeight (k₀ := 0) (k₁ := 0) (k₂ := 2) (k₃ := 0)
    (by omega) (by omega) (by omega) (by omega)

/-- `a3Weight0101` is a level-$2$ integrable dominant weight. -/
theorem isIntegrableDominantWeight_a3Weight0101 :
    AffineKacMoody.IsIntegrableDominantWeight a3Base 2 a3Weight0101 :=
  isIntegrableDominantWeight_a3AffineWeight (k₀ := 0) (k₁ := 1) (k₂ := 0) (k₃ := 1)
    (by omega) (by omega) (by omega) (by omega)

/-- `a3Weight1100` is a level-$2$ integrable dominant weight. -/
theorem isIntegrableDominantWeight_a3Weight1100 :
    AffineKacMoody.IsIntegrableDominantWeight a3Base 2 a3Weight1100 :=
  isIntegrableDominantWeight_a3AffineWeight (k₀ := 1) (k₁ := 1) (k₂ := 0) (k₃ := 0)
    (by omega) (by omega) (by omega) (by omega)

/-- `a3Weight0011` is a level-$2$ integrable dominant weight. -/
theorem isIntegrableDominantWeight_a3Weight0011 :
    AffineKacMoody.IsIntegrableDominantWeight a3Base 2 a3Weight0011 :=
  isIntegrableDominantWeight_a3AffineWeight (k₀ := 0) (k₁ := 0) (k₂ := 1) (k₃ := 1)
    (by omega) (by omega) (by omega) (by omega)

/-- `a3Weight0002` is a level-$2$ integrable dominant weight. -/
theorem isIntegrableDominantWeight_a3Weight0002 :
    AffineKacMoody.IsIntegrableDominantWeight a3Base 2 a3Weight0002 :=
  isIntegrableDominantWeight_a3AffineWeight (k₀ := 0) (k₁ := 0) (k₂ := 0) (k₃ := 2)
    (by omega) (by omega) (by omega) (by omega)

/-! ### 5. Concrete 24-Element Signed-Permutation Model of $W(D_3)$ -/

/-- An even-signed permutation of `Fin 3`, representing an element of the Weyl group
$W(D_3) \cong W(A_3)$ acting on `Fin 3 → ℚ` by `(σ, s) • v := fun i ↦ s i * v (σ i)`. -/
@[ext]
structure D3SignedPerm where
  /-- The coordinate permutation $\sigma \in S_3$. -/
  perm : Equiv.Perm (Fin 3)
  /-- The coordinate signs $s : \mathrm{Fin}\;3 \to \{\pm 1\}$. -/
  signs : Fin 3 → ℤ
  /-- Every sign entry is $+1$ or $-1$. -/
  signs_eq : ∀ i : Fin 3, signs i = 1 ∨ signs i = -1
  /-- The product of all three signs is $+1$. -/
  signs_prod : signs 0 * signs 1 * signs 2 = 1

/-- Action of `D3SignedPerm` on $\mathbb{Q}^3$ by `(σ, s) • v = fun i ↦ s i * v (σ i)`. -/
scoped instance instSMulD3SignedPermRat : SMul D3SignedPerm (Fin 3 → ℚ) where
  smul g v i := (g.signs i : ℚ) * v (g.perm i)

namespace D3SignedPerm

@[simp] lemma smul_apply (g : D3SignedPerm) (v : Fin 3 → ℚ) (i : Fin 3) :
    (g • v) i = (g.signs i : ℚ) * v (g.perm i) := rfl

/-- The sign character $\det(g) = \mathrm{sgn}(\sigma) \in \{\pm 1\}$ of `g : D3SignedPerm`. -/
@[expose] def sign (g : D3SignedPerm) : ℤˣ := Equiv.Perm.sign g.perm

lemma sign_def (g : D3SignedPerm) : g.sign = Equiv.Perm.sign g.perm := rfl

/-- Identity element of `D3SignedPerm`. -/
@[expose] def one : D3SignedPerm where
  perm := 1
  signs := ![1, 1, 1]
  signs_eq i := by fin_cases i <;> left <;> rfl
  signs_prod := by decide

@[simp] lemma one_perm : one.perm = 1 := rfl
@[simp] lemma one_signs : one.signs = ![1, 1, 1] := rfl
@[simp] lemma one_smul (v : Fin 3 → ℚ) : one • v = v := by
  ext i; fin_cases i <;> simp [one]

/-- Composition in `D3SignedPerm` matching sequential action `(g.comp h) • v = g • (h • v)`. -/
@[expose] def comp (g h : D3SignedPerm) : D3SignedPerm where
  perm := h.perm * g.perm
  signs i := g.signs i * h.signs (g.perm i)
  signs_eq i := by
    rcases g.signs_eq i with hg | hg <;> rcases h.signs_eq (g.perm i) with hh | hh <;>
      simp [hg, hh]
  signs_prod := by
    have hperm : h.signs (g.perm 0) * h.signs (g.perm 1) * h.signs (g.perm 2) =
        h.signs 0 * h.signs 1 * h.signs 2 := by
      have hprod := Fintype.prod_equiv g.perm (fun i ↦ h.signs (g.perm i)) h.signs (fun _ ↦ rfl)
      simpa [Fin.prod_univ_three, mul_assoc] using hprod
    calc (g.signs 0 * h.signs (g.perm 0)) * (g.signs 1 * h.signs (g.perm 1)) *
          (g.signs 2 * h.signs (g.perm 2))
        = (g.signs 0 * g.signs 1 * g.signs 2) *
            (h.signs (g.perm 0) * h.signs (g.perm 1) * h.signs (g.perm 2)) := by ring
      _ = 1 * (h.signs 0 * h.signs 1 * h.signs 2) := by rw [g.signs_prod, hperm]
      _ = 1 := by rw [h.signs_prod, mul_one]

lemma comp_smul (g h : D3SignedPerm) (v : Fin 3 → ℚ) :
    g.comp h • v = g • (h • v) := by
  ext i
  simp only [smul_apply, comp, Equiv.Perm.coe_mul, Function.comp_apply, Int.cast_mul]
  ring

/-- The explicit enumeration of the 6 permutations of `Fin 3`. -/
@[expose] def fin6ToPerm : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 5 => Equiv.swap 1 2 * Equiv.swap 0 1

@[simp] lemma fin6ToPerm_zero : fin6ToPerm 0 = 1 := rfl
@[simp] lemma fin6ToPerm_one : fin6ToPerm 1 = Equiv.swap 1 2 := rfl
@[simp] lemma fin6ToPerm_two : fin6ToPerm 2 = Equiv.swap 0 1 := rfl
@[simp] lemma fin6ToPerm_three : fin6ToPerm 3 = Equiv.swap 0 2 := rfl
@[simp] lemma fin6ToPerm_four : fin6ToPerm 4 = Equiv.swap 0 1 * Equiv.swap 1 2 := rfl
@[simp] lemma fin6ToPerm_five : fin6ToPerm 5 = Equiv.swap 1 2 * Equiv.swap 0 1 := rfl

/-- The explicit enumeration of the 4 even sign triples in `Fin 3 → ℤ`. -/
@[expose] def fin4ToSigns : Fin 4 → (Fin 3 → ℤ)
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

@[simp] lemma fin4ToSigns_zero : fin4ToSigns 0 = ![1, 1, 1] := rfl
@[simp] lemma fin4ToSigns_one : fin4ToSigns 1 = ![1, -1, -1] := rfl
@[simp] lemma fin4ToSigns_two : fin4ToSigns 2 = ![-1, 1, -1] := rfl
@[simp] lemma fin4ToSigns_three : fin4ToSigns 3 = ![-1, -1, 1] := rfl

private lemma fin4ToSigns_eq (b : Fin 4) (i : Fin 3) :
    fin4ToSigns b i = 1 ∨ fin4ToSigns b i = -1 := by
  fin_cases b <;> fin_cases i <;> simp [fin4ToSigns]

private lemma fin4ToSigns_prod (b : Fin 4) :
    fin4ToSigns b 0 * fin4ToSigns b 1 * fin4ToSigns b 2 = 1 := by
  fin_cases b <;> norm_num [fin4ToSigns]

/-- Construct a `D3SignedPerm` from an index pair `(a, b) : Fin 6 × Fin 4`. -/
def ofFin6Fin4 (p : Fin 6 × Fin 4) : D3SignedPerm where
  perm := fin6ToPerm p.1
  signs := fin4ToSigns p.2
  signs_eq := fin4ToSigns_eq p.2
  signs_prod := fin4ToSigns_prod p.2

@[simp] lemma ofFin6Fin4_perm (p : Fin 6 × Fin 4) :
    (ofFin6Fin4 p).perm = fin6ToPerm p.1 := by rfl
@[simp] lemma ofFin6Fin4_signs (p : Fin 6 × Fin 4) :
    (ofFin6Fin4 p).signs = fin4ToSigns p.2 := by rfl

/-- Explicit coordinate tables for the 6 permutations `fin6ToPerm`. -/
lemma fin6ToPerm_apply_eq :
    (∀ i, fin6ToPerm 0 i = ![0, 1, 2] i) ∧
    (∀ i, fin6ToPerm 1 i = ![0, 2, 1] i) ∧
    (∀ i, fin6ToPerm 2 i = ![1, 0, 2] i) ∧
    (∀ i, fin6ToPerm 3 i = ![2, 1, 0] i) ∧
    (∀ i, fin6ToPerm 4 i = ![1, 2, 0] i) ∧
    (∀ i, fin6ToPerm 5 i = ![2, 0, 1] i) := by
  decide

private lemma fin6ToPerm_bijective : Function.Bijective fin6ToPerm := by
  refine ⟨fun a b h ↦ ?_, fun σ ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  · have hcases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have hp := fin6ToPerm_apply_eq
    rcases hcases (σ 0) with h0 | h0 | h0 <;> rcases hcases (σ 1) with h1 | h1 | h1 <;>
      rcases hcases (σ 2) with h2 | h2 | h2
    all_goals first
      | exact absurd (h0.trans h1.symm) h01
      | exact absurd (h0.trans h2.symm) h02
      | exact absurd (h1.trans h2.symm) h12
      | (refine ⟨0, Equiv.ext fun x ↦ ?_⟩; rw [hp.1]; fin_cases x <;> (simp [h0, h1, h2]; done))
      | (refine ⟨1, Equiv.ext fun x ↦ ?_⟩; rw [hp.2.1]; fin_cases x <;> (simp [h0, h1, h2]; done))
      | (refine ⟨2, Equiv.ext fun x ↦ ?_⟩; rw [hp.2.2.1]; fin_cases x <;> (simp [h0, h1, h2]; done))
      | (refine ⟨3, Equiv.ext fun x ↦ ?_⟩; rw [hp.2.2.2.1];
          fin_cases x <;> (simp [h0, h1, h2]; done))
      | (refine ⟨4, Equiv.ext fun x ↦ ?_⟩; rw [hp.2.2.2.2.1];
          fin_cases x <;> (simp [h0, h1, h2]; done))
      | (refine ⟨5, Equiv.ext fun x ↦ ?_⟩; rw [hp.2.2.2.2.2];
          fin_cases x <;> simp [h0, h1, h2])

private lemma fin4ToSigns_injective : Function.Injective fin4ToSigns := by
  intro a b h
  have h' : (fin4ToSigns a 0, fin4ToSigns a 1) = (fin4ToSigns b 0, fin4ToSigns b 1) := by rw [h]
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [fin4ToSigns] at h')

private lemma exists_fin4ToSigns (g : D3SignedPerm) : ∃ b : Fin 4, fin4ToSigns b = g.signs := by
  rcases g.signs_eq 0 with h0 | h0 <;> rcases g.signs_eq 1 with h1 | h1 <;>
    rcases g.signs_eq 2 with h2 | h2
  · exact ⟨0, by ext i; fin_cases i <;> simp [fin4ToSigns, h0, h1, h2]⟩
  · exfalso; have := g.signs_prod; rw [h0, h1, h2] at this; norm_num at this
  · exfalso; have := g.signs_prod; rw [h0, h1, h2] at this; norm_num at this
  · exact ⟨1, by ext i; fin_cases i <;> simp [fin4ToSigns, h0, h1, h2]⟩
  · exfalso; have := g.signs_prod; rw [h0, h1, h2] at this; norm_num at this
  · exact ⟨2, by ext i; fin_cases i <;> simp [fin4ToSigns, h0, h1, h2]⟩
  · exact ⟨3, by ext i; fin_cases i <;> simp [fin4ToSigns, h0, h1, h2]⟩
  · exfalso; have := g.signs_prod; rw [h0, h1, h2] at this; norm_num at this

/-- Equivalence identifying `Fin 6 × Fin 4` with `D3SignedPerm`. -/
noncomputable def equivFin6Fin4 : Fin 6 × Fin 4 ≃ D3SignedPerm :=
  Equiv.ofBijective ofFin6Fin4
    ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      have hp : fin6ToPerm a₁ = fin6ToPerm a₂ := congrArg D3SignedPerm.perm h
      have hs : fin4ToSigns b₁ = fin4ToSigns b₂ := congrArg D3SignedPerm.signs h
      exact Prod.ext (fin6ToPerm_bijective.1 hp) (fin4ToSigns_injective hs),
     fun g ↦ by
      obtain ⟨a, ha⟩ := fin6ToPerm_bijective.2 g.perm
      obtain ⟨b, hb⟩ := exists_fin4ToSigns g
      exact ⟨(a, b), D3SignedPerm.ext ha hb⟩⟩

lemma eq_of_smul_eq {g h : D3SignedPerm} (hsmul : ∀ v : Fin 3 → ℚ, g • v = h • v) : g = h := by
  have hbasis (k : Fin 3) : ∀ i, (g.signs i : ℚ) * (if g.perm i = k then (1 : ℚ) else 0) =
      (h.signs i : ℚ) * (if h.perm i = k then (1 : ℚ) else 0) := by
    intro i
    simpa [smul_apply, Pi.single_apply] using congrFun (hsmul (Pi.single k 1)) i
  have hperm : g.perm = h.perm := by
    refine Equiv.ext fun i ↦ ?_
    have hi := hbasis (g.perm i) i
    simp only [↓reduceIte, mul_one] at hi
    by_contra hne
    have hne' : h.perm i ≠ g.perm i := Ne.symm hne
    simp only [hne', ↓reduceIte, mul_zero] at hi
    rcases g.signs_eq i with hs | hs <;> simp [hs] at hi
  have hsigns : g.signs = h.signs := by
    ext i
    have hi := hbasis (g.perm i) i
    rw [hperm] at hi
    simp only [↓reduceIte, mul_one] at hi
    exact Int.cast_injective (α := ℚ) hi
  exact D3SignedPerm.ext hperm hsigns

end D3SignedPerm

/-- `Fintype` instance on `D3SignedPerm` via `D3SignedPerm.equivFin6Fin4`. -/
noncomputable scoped instance instFintypeD3SignedPerm : Fintype D3SignedPerm :=
  Fintype.ofEquiv (Fin 6 × Fin 4) D3SignedPerm.equivFin6Fin4

/-- The cardinality of `D3SignedPerm` is 24. -/
theorem card_d3SignedPerm : Fintype.card D3SignedPerm = 24 := by
  rw [Fintype.card_congr D3SignedPerm.equivFin6Fin4.symm]
  decide

private noncomputable def a3SimpleRefl (j : Fin 3) : a3RootPairing.weylGroup :=
  RootPairing.weylGroup.ofIdx a3RootPairing (a3Realisation.baseIdx j)

private lemma a3SimpleRefl_smul_zero (v : Fin 3 → ℚ) :
    a3SimpleRefl 0 • v = ![v 0, v 2, v 1] := by
  change a3RootPairing.reflection (a3Realisation.baseIdx 0) v = _
  rw [RootPairing.reflection_apply]
  simpa [CartanMatrix.Realisation.reflection_apply] using a3Realisation_reflection_apply_zero v

private lemma a3SimpleRefl_smul_one (v : Fin 3 → ℚ) :
    a3SimpleRefl 1 • v = ![v 1, v 0, v 2] := by
  change a3RootPairing.reflection (a3Realisation.baseIdx 1) v = _
  rw [RootPairing.reflection_apply]
  simpa [CartanMatrix.Realisation.reflection_apply] using a3Realisation_reflection_apply_one v

private lemma a3SimpleRefl_smul_two (v : Fin 3 → ℚ) :
    a3SimpleRefl 2 • v = ![v 0, -v 2, -v 1] := by
  change a3RootPairing.reflection (a3Realisation.baseIdx 2) v = _
  rw [RootPairing.reflection_apply]
  simpa [CartanMatrix.Realisation.reflection_apply] using a3Realisation_reflection_apply_two v

private noncomputable def a3PermWeyl : Fin 6 → a3RootPairing.weylGroup
  | 0 => 1
  | 1 => a3SimpleRefl 0
  | 2 => a3SimpleRefl 1
  | 3 => a3SimpleRefl 0 * a3SimpleRefl 1 * a3SimpleRefl 0
  | 4 => a3SimpleRefl 0 * a3SimpleRefl 1
  | 5 => a3SimpleRefl 1 * a3SimpleRefl 0

private noncomputable def a3SignWeyl : Fin 4 → a3RootPairing.weylGroup
  | 0 => 1
  | 1 => a3SimpleRefl 0 * a3SimpleRefl 2
  | 2 => a3SimpleRefl 1 * (a3SimpleRefl 0 * a3SimpleRefl 2) * a3SimpleRefl 1
  | 3 => (a3SimpleRefl 0 * a3SimpleRefl 2) *
      (a3SimpleRefl 1 * (a3SimpleRefl 0 * a3SimpleRefl 2) * a3SimpleRefl 1)

private lemma a3PermWeyl_smul (a : Fin 6) (v : Fin 3 → ℚ) :
    a3PermWeyl a • v = fun i ↦ v (D3SignedPerm.fin6ToPerm a i) := by
  have hp := D3SignedPerm.fin6ToPerm_apply_eq
  match a with
  | 0 => ext i; rw [hp.1]; fin_cases i <;> simp [a3PermWeyl]
  | 1 =>
    ext i; rw [hp.2.1]; simp only [a3PermWeyl, a3SimpleRefl_smul_zero]
    fin_cases i <;> rfl
  | 2 =>
    ext i; rw [hp.2.2.1]; simp only [a3PermWeyl, a3SimpleRefl_smul_one]
    fin_cases i <;> rfl
  | 3 =>
    ext i; rw [hp.2.2.2.1]
    simp only [a3PermWeyl, mul_smul, a3SimpleRefl_smul_zero, a3SimpleRefl_smul_one]
    fin_cases i <;> rfl
  | 4 =>
    ext i; rw [hp.2.2.2.2.1]
    simp only [a3PermWeyl, mul_smul, a3SimpleRefl_smul_zero, a3SimpleRefl_smul_one]
    fin_cases i <;> rfl
  | 5 =>
    ext i; rw [hp.2.2.2.2.2]
    simp only [a3PermWeyl, mul_smul, a3SimpleRefl_smul_zero, a3SimpleRefl_smul_one]
    fin_cases i <;> rfl

private lemma a3SignWeyl_smul (b : Fin 4) (v : Fin 3 → ℚ) :
    a3SignWeyl b • v = fun i ↦ (D3SignedPerm.fin4ToSigns b i : ℚ) * v i := by
  fin_cases b
  · ext i; fin_cases i <;> simp [a3SignWeyl, D3SignedPerm.fin4ToSigns]
  · ext i
    simp only [a3SignWeyl, mul_smul, a3SimpleRefl_smul_zero, a3SimpleRefl_smul_two,
      D3SignedPerm.fin4ToSigns]
    fin_cases i <;> simp
  · ext i
    simp only [a3SignWeyl, mul_smul, a3SimpleRefl_smul_zero, a3SimpleRefl_smul_one,
      a3SimpleRefl_smul_two, D3SignedPerm.fin4ToSigns]
    fin_cases i <;> simp
  · ext i
    simp only [a3SignWeyl, mul_smul, a3SimpleRefl_smul_zero, a3SimpleRefl_smul_one,
      a3SimpleRefl_smul_two, D3SignedPerm.fin4ToSigns]
    fin_cases i <;> simp

private lemma weylSign_a3SignWeyl (b : Fin 4) :
    TauCeti.weylSign a3RootPairing a3Base (a3SignWeyl b) = 1 := by
  fin_cases b <;> simp [a3SignWeyl, a3SimpleRefl, TauCeti.weylSign_ofIdx]

private lemma weylSign_a3PermWeyl (a : Fin 6) :
    TauCeti.weylSign a3RootPairing a3Base (a3PermWeyl a) =
      Equiv.Perm.sign (D3SignedPerm.fin6ToPerm a) := by
  fin_cases a <;>
    simp [a3PermWeyl, a3SimpleRefl, D3SignedPerm.fin6ToPerm, TauCeti.weylSign_ofIdx]

private lemma exists_d3SignedPerm_of_reflection (p : a3Realisation.idx) :
    ∃ g : D3SignedPerm, ∀ v : Fin 3 → ℚ, a3RootPairing.reflection p v = g • v := by
  obtain ⟨k, rfl⟩ := a3IdxEquiv.surjective p
  have hp := D3SignedPerm.fin6ToPerm_apply_eq
  have hrefl (v : Fin 3 → ℚ) :
      a3RootPairing.reflection (a3IdxEquiv k) v =
        v - (v 0 * a3RootVec k 0 + v 1 * a3RootVec k 1 + v 2 * a3RootVec k 2) • a3RootVec k := by
    rw [RootPairing.reflection_apply, a3RootPairing_coroot'_apply,
      CartanMatrix.Realisation.toRootPairing_root, a3IdxEquiv_val]
  have mkPerm (a : Fin 6) (b : Fin 4)
      (h : ∀ v : Fin 3 → ℚ, ∀ i : Fin 3,
        (v - (v 0 * a3RootVec k 0 + v 1 * a3RootVec k 1 + v 2 * a3RootVec k 2) •
          a3RootVec k) i =
            (D3SignedPerm.fin4ToSigns b i : ℚ) * v (D3SignedPerm.fin6ToPerm a i)) :
      ∃ g : D3SignedPerm, ∀ v : Fin 3 → ℚ, a3RootPairing.reflection (a3IdxEquiv k) v = g • v :=
    ⟨D3SignedPerm.ofFin6Fin4 (a, b), fun v ↦ funext fun i ↦ by rw [hrefl]; exact h v i⟩
  match k with
  | 0 =>
    exact mkPerm 1 0 fun v i ↦ by
      rw [hp.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 1 =>
    exact mkPerm 2 0 fun v i ↦ by
      rw [hp.2.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 2 =>
    exact mkPerm 1 1 fun v i ↦ by
      rw [hp.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 3 =>
    exact mkPerm 3 0 fun v i ↦ by
      rw [hp.2.2.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 4 =>
    exact mkPerm 3 2 fun v i ↦ by
      rw [hp.2.2.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 5 =>
    exact mkPerm 2 3 fun v i ↦ by
      rw [hp.2.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 6 =>
    exact mkPerm 1 0 fun v i ↦ by
      rw [hp.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 7 =>
    exact mkPerm 2 0 fun v i ↦ by
      rw [hp.2.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 8 =>
    exact mkPerm 1 1 fun v i ↦ by
      rw [hp.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 9 =>
    exact mkPerm 3 0 fun v i ↦ by
      rw [hp.2.2.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 10 =>
    exact mkPerm 3 2 fun v i ↦ by
      rw [hp.2.2.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]
  | 11 =>
    exact mkPerm 2 3 fun v i ↦ by
      rw [hp.2.2.1]; fin_cases i <;> simp [a3RootVec, D3SignedPerm.fin4ToSigns]

private noncomputable def d3SignedPermToWeyl (g : D3SignedPerm) : a3RootPairing.weylGroup :=
  let ab := D3SignedPerm.equivFin6Fin4.symm g
  a3SignWeyl ab.2 * a3PermWeyl ab.1

private lemma d3SignedPermToWeyl_smul (g : D3SignedPerm) (v : Fin 3 → ℚ) :
    d3SignedPermToWeyl g • v = g • v := by
  obtain ⟨⟨a, b⟩, rfl⟩ := D3SignedPerm.equivFin6Fin4.surjective g
  simp only [d3SignedPermToWeyl, Equiv.symm_apply_apply, mul_smul, a3PermWeyl_smul,
    a3SignWeyl_smul]
  rfl

/-- Explicit equivalence between the 24 signed permutations `D3SignedPerm` and the Weyl group
`a3RootPairing.weylGroup`. -/
noncomputable def a3WeylGroupEquiv : D3SignedPerm ≃ a3RootPairing.weylGroup :=
  Equiv.ofBijective d3SignedPermToWeyl
    ⟨fun g h hgh ↦ D3SignedPerm.eq_of_smul_eq fun v ↦ by
      rw [← d3SignedPermToWeyl_smul g, ← d3SignedPermToWeyl_smul h, hgh],
     fun w ↦ by
      have hex : ∃ g : D3SignedPerm, ∀ v : Fin 3 → ℚ, w • v = g • v := by
        obtain ⟨u, hu⟩ := w
        induction hu using RootPairing.weylGroup.induction with
        | mem p => exact exists_d3SignedPerm_of_reflection p
        | one =>
          refine ⟨D3SignedPerm.one, fun v ↦ ?_⟩
          ext i; fin_cases i <;> simp [D3SignedPerm.one]
        | mul u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
          obtain ⟨g₁, hg₁⟩ := ih₁
          obtain ⟨g₂, hg₂⟩ := ih₂
          refine ⟨g₁.comp g₂, fun v ↦ ?_⟩
          change (⟨u₁, hu₁⟩ : a3RootPairing.weylGroup) •
            ((⟨u₂, hu₂⟩ : a3RootPairing.weylGroup) • v) = (g₁.comp g₂) • v
          rw [D3SignedPerm.comp_smul, ← hg₂ v, ← hg₁ _]
      obtain ⟨g, hg⟩ := hex
      refine ⟨g, RootPairing.weylGroup.ext fun v ↦ ?_⟩
      rw [d3SignedPermToWeyl_smul, ← hg v]⟩

/-- `a3WeylGroupEquiv` intertwines the weight-space actions on `Fin 3 → ℚ`. -/
theorem a3WeylGroupEquiv_smul (g : D3SignedPerm) (v : Fin 3 → ℚ) :
    a3WeylGroupEquiv g • v = g • v :=
  d3SignedPermToWeyl_smul g v

/-- `a3WeylGroupEquiv` intertwines `TauCeti.weylSign` with `D3SignedPerm.sign`. -/
theorem weylSign_a3WeylGroupEquiv (g : D3SignedPerm) :
    TauCeti.weylSign a3RootPairing a3Base (a3WeylGroupEquiv g) = g.sign := by
  obtain ⟨⟨a, b⟩, rfl⟩ := D3SignedPerm.equivFin6Fin4.surjective g
  change TauCeti.weylSign a3RootPairing a3Base
    (a3SignWeyl (D3SignedPerm.equivFin6Fin4.symm (D3SignedPerm.equivFin6Fin4 (a, b))).2 *
      a3PermWeyl (D3SignedPerm.equivFin6Fin4.symm (D3SignedPerm.equivFin6Fin4 (a, b))).1) = _
  rw [Equiv.symm_apply_apply, map_mul, weylSign_a3SignWeyl, weylSign_a3PermWeyl, one_mul]
  rfl

/-! ### 6. Explicit $W(D_3)$-Invariant, $2 D_3$-Periodic Coset Coefficient Builders -/

/-- Canonical $W(D_3)$-invariant, $2 D_3$-periodic function supported on $D_3$ taking values
`c₀`, `c₁`, `c₂` at `![0, 0, 0]`, `![2, 0, 0]`, `![1, 1, 0]` respectively. -/
def a3EvenCosetCoeff (c₀ c₁ c₂ : ℂ) (v : Fin 3 → ℚ) : ℂ :=
  if (v 0).den = 1 ∧ (v 1).den = 1 ∧ (v 2).den = 1 ∧
      ((v 0).num + (v 1).num + (v 2).num) % 2 = 0 then
    if (v 0).num % 2 = 0 ∧ (v 1).num % 2 = 0 ∧ (v 2).num % 2 = 0 then
      if ((v 0).num + (v 1).num + (v 2).num) % 4 = 0 then c₀ else c₁
    else c₂
  else 0

private lemma mem_longRootSublattice_a3_iff_rat (v : Fin 3 → ℚ) :
    v ∈ AffineKacMoody.longRootSublattice a3Base ↔
      (v 0).den = 1 ∧ (v 1).den = 1 ∧ (v 2).den = 1 ∧
      ((v 0).num + (v 1).num + (v 2).num) % 2 = 0 := by
  rw [mem_longRootSublattice_a3_iff]
  constructor
  · rintro ⟨n, hn, ⟨t, ht⟩⟩
    have hnum (j : Fin 3) : (v j).num = n j := by rw [hn j, Rat.num_intCast]
    have hden (j : Fin 3) : (v j).den = 1 := by rw [hn j, Rat.den_intCast]
    exact ⟨hden 0, hden 1, hden 2, by rw [hnum 0, hnum 1, hnum 2]; omega⟩
  · rintro ⟨hd0, hd1, hd2, hpar⟩
    refine ⟨fun j ↦ (v j).num, fun j ↦ ?_,
      ⟨((v 0).num + (v 1).num + (v 2).num) / 2, by dsimp only; omega⟩⟩
    have hd : (v j).den = 1 := by fin_cases j <;> assumption
    have hq := (Rat.num_div_den (v j)).symm
    rw [hd] at hq
    simpa using hq

private lemma a3EvenCosetCoeff_eq_of_int (c₀ c₁ c₂ : ℂ) {v : Fin 3 → ℚ} {n : Fin 3 → ℤ}
    (hn : ∀ j, v j = (n j : ℚ)) (hev : Even (n 0 + n 1 + n 2)) :
    a3EvenCosetCoeff c₀ c₁ c₂ v =
      if n 0 % 2 = 0 ∧ n 1 % 2 = 0 ∧ n 2 % 2 = 0 then
        if (n 0 + n 1 + n 2) % 4 = 0 then c₀ else c₁
      else c₂ := by
  obtain ⟨t, ht⟩ := hev
  have hnum (j : Fin 3) : (v j).num = n j := by rw [hn j, Rat.num_intCast]
  have hden (j : Fin 3) : (v j).den = 1 := by rw [hn j, Rat.den_intCast]
  simp only [a3EvenCosetCoeff, hden, hnum, show (n 0 + n 1 + n 2) % 2 = 0 by omega,
    and_self, ↓reduceIte]

lemma a3EvenCosetCoeff_periodic (c₀ c₁ c₂ : ℂ) (v : Fin 3 → ℚ) {γ : Fin 3 → ℚ}
    (hγ : γ ∈ AffineKacMoody.longRootSublattice a3Base) :
    a3EvenCosetCoeff c₀ c₁ c₂ (v + (2 : ℤ) • γ) = a3EvenCosetCoeff c₀ c₁ c₂ v := by
  by_cases hv : v ∈ AffineKacMoody.longRootSublattice a3Base
  · obtain ⟨n, hn, hnev⟩ := (mem_longRootSublattice_a3_iff v).mp hv
    obtain ⟨k, hk, hkev⟩ := (mem_longRootSublattice_a3_iff γ).mp hγ
    have hsum_ev : Even ((n 0 + 2 * k 0) + (n 1 + 2 * k 1) + (n 2 + 2 * k 2)) := by
      obtain ⟨s, hs⟩ := hnev; exact ⟨s + k 0 + k 1 + k 2, by omega⟩
    rw [a3EvenCosetCoeff_eq_of_int c₀ c₁ c₂ (n := fun j ↦ n j + 2 * k j)
        (fun j ↦ by simp [hn j, hk j]) hsum_ev,
      a3EvenCosetCoeff_eq_of_int c₀ c₁ c₂ hn hnev]
    obtain ⟨t, ht⟩ := hkev
    have hmod (j : Fin 3) : (n j + 2 * k j) % 2 = n j % 2 := by omega
    have hmod4 : ((n 0 + 2 * k 0) + (n 1 + 2 * k 1) + (n 2 + 2 * k 2)) % 4 =
        (n 0 + n 1 + n 2) % 4 := by omega
    simp only [hmod, hmod4]
  · have hnot : v + (2 : ℤ) • γ ∉ AffineKacMoody.longRootSublattice a3Base := fun h ↦
      hv (by simpa using sub_mem h (zsmul_mem hγ 2))
    rw [mem_longRootSublattice_a3_iff_rat] at hv hnot
    simp only [a3EvenCosetCoeff, hv, hnot, ↓reduceIte]

lemma a3EvenCosetCoeff_weyl (c₀ c₁ c₂ : ℂ) (w : a3RootPairing.weylGroup) (v : Fin 3 → ℚ) :
    a3EvenCosetCoeff c₀ c₁ c₂ (w • v) = a3EvenCosetCoeff c₀ c₁ c₂ v := by
  by_cases hv : v ∈ AffineKacMoody.longRootSublattice a3Base
  · obtain ⟨g, rfl⟩ := a3WeylGroupEquiv.surjective w
    rw [a3WeylGroupEquiv_smul]
    obtain ⟨n, hn, hnev⟩ := (mem_longRootSublattice_a3_iff v).mp hv
    let m : Fin 3 → ℤ := fun j ↦ g.signs j * n (g.perm j)
    have hperm : n (g.perm 0) + n (g.perm 1) + n (g.perm 2) = n 0 + n 1 + n 2 := by
      simpa [Fin.sum_univ_three, add_assoc] using
        Fintype.sum_equiv g.perm (fun i ↦ n (g.perm i)) n (fun _ ↦ rfl)
    have hm_mod (j : Fin 3) : m j % 2 = n (g.perm j) % 2 := by
      simp only [m]; rcases g.signs_eq j with hs | hs <;> simp [hs]
    have hmev : Even (m 0 + m 1 + m 2) := by
      obtain ⟨t, ht⟩ := hnev
      have h0 := hm_mod 0; have h1 := hm_mod 1; have h2 := hm_mod 2
      exact ⟨(m 0 + m 1 + m 2) / 2, by omega⟩
    rw [a3EvenCosetCoeff_eq_of_int c₀ c₁ c₂ (n := m) (fun j ↦ by simp [m, hn]) hmev,
      a3EvenCosetCoeff_eq_of_int c₀ c₁ c₂ hn hnev]
    have hev_iff : (m 0 % 2 = 0 ∧ m 1 % 2 = 0 ∧ m 2 % 2 = 0) ↔
        (n 0 % 2 = 0 ∧ n 1 % 2 = 0 ∧ n 2 % 2 = 0) := by
      rw [hm_mod 0, hm_mod 1, hm_mod 2]
      constructor
      · intro ⟨h0, h1, h2⟩
        have hf : ∀ j : Fin 3, n (g.perm j) % 2 = 0 := fun j ↦ by fin_cases j <;> assumption
        exact ⟨by simpa using hf (g.perm.symm 0), by simpa using hf (g.perm.symm 1),
          by simpa using hf (g.perm.symm 2)⟩
      · intro ⟨h0, h1, h2⟩
        have hf : ∀ i : Fin 3, n i % 2 = 0 := fun i ↦ by fin_cases i <;> assumption
        exact ⟨hf _, hf _, hf _⟩
    by_cases hall : n 0 % 2 = 0 ∧ n 1 % 2 = 0 ∧ n 2 % 2 = 0
    · have hall' := hev_iff.mpr hall
      have hf : ∀ i : Fin 3, n i % 2 = 0 := fun i ↦ by fin_cases i <;> tauto
      have hs (j : Fin 3) : (m j - n (g.perm j)) % 4 = 0 := by
        have := hf (g.perm j); simp only [m]
        rcases g.signs_eq j with h | h
        · simp [h]
        · simp [h]; omega
      have h4 : (m 0 + m 1 + m 2) % 4 = (n 0 + n 1 + n 2) % 4 := by
        have := hs 0; have := hs 1; have := hs 2; omega
      simp only [hall, hall', h4]
    · have hall' : ¬ (m 0 % 2 = 0 ∧ m 1 % 2 = 0 ∧ m 2 % 2 = 0) := fun h ↦ hall (hev_iff.mp h)
      simp only [hall, hall', ↓reduceIte]
  · have hnot : w • v ∉ AffineKacMoody.longRootSublattice a3Base := fun h ↦
      hv (by simpa using AffineKacMoody.weylGroup_smul_mem_longRootSublattice a3Base w⁻¹ h)
    rw [mem_longRootSublattice_a3_iff_rat] at hv hnot
    simp only [a3EvenCosetCoeff, hv, hnot, ↓reduceIte]

lemma a3EvenCosetCoeff_support (c₀ c₁ c₂ : ℂ) {v : Fin 3 → ℚ}
    (hv : v ∉ AffineKacMoody.longRootSublattice a3Base) :
    a3EvenCosetCoeff c₀ c₁ c₂ v = 0 := by
  rw [mem_longRootSublattice_a3_iff_rat] at hv
  simp only [a3EvenCosetCoeff, hv, ↓reduceIte]

@[simp] lemma a3EvenCosetCoeff_zero (c₀ c₁ c₂ : ℂ) :
    a3EvenCosetCoeff c₀ c₁ c₂ ![0, 0, 0] = c₀ := by
  rw [a3EvenCosetCoeff_eq_of_int c₀ c₁ c₂ (n := ![0, 0, 0])
    (fun j ↦ by fin_cases j <;> simp) (by decide)]
  norm_num

@[simp] lemma a3EvenCosetCoeff_two_zero_zero (c₀ c₁ c₂ : ℂ) :
    a3EvenCosetCoeff c₀ c₁ c₂ ![2, 0, 0] = c₁ := by
  rw [a3EvenCosetCoeff_eq_of_int c₀ c₁ c₂ (n := ![2, 0, 0])
    (fun j ↦ by fin_cases j <;> simp) (by decide)]
  norm_num

@[simp] lemma a3EvenCosetCoeff_one_one_zero (c₀ c₁ c₂ : ℂ) :
    a3EvenCosetCoeff c₀ c₁ c₂ ![1, 1, 0] = c₂ := by
  rw [a3EvenCosetCoeff_eq_of_int c₀ c₁ c₂ (n := ![1, 1, 0])
    (fun j ↦ by fin_cases j <;> simp) (by decide)]
  norm_num

/-- Canonical $W(D_3)$-invariant, $2 D_3$-periodic function supported on $\omega_0 + D_3$ taking
values `d₀`, `d₁` at `![1 / 2, 1 / 2, -1 / 2]`, `![3 / 2, 1 / 2, 1 / 2]` respectively. -/
def a3Omega0CosetCoeff (d₀ d₁ : ℂ) (v : Fin 3 → ℚ) : ℂ :=
  if (2 * v 0).den = 1 ∧ (2 * v 1).den = 1 ∧ (2 * v 2).den = 1 ∧
      (2 * v 0).num % 2 = 1 ∧ (2 * v 1).num % 2 = 1 ∧ (2 * v 2).num % 2 = 1 ∧
      ((2 * v 0).num + (2 * v 1).num + (2 * v 2).num) % 4 = 1 then
    if ((2 * v 0).num ^ 2 + (2 * v 1).num ^ 2 + (2 * v 2).num ^ 2) % 16 = 3 then d₀ else d₁
  else 0

private lemma mem_omega0_coset_iff_rat (v : Fin 3 → ℚ) :
    v - ![1 / 2, 1 / 2, -1 / 2] ∈ AffineKacMoody.longRootSublattice a3Base ↔
      (2 * v 0).den = 1 ∧ (2 * v 1).den = 1 ∧ (2 * v 2).den = 1 ∧
      (2 * v 0).num % 2 = 1 ∧ (2 * v 1).num % 2 = 1 ∧ (2 * v 2).num % 2 = 1 ∧
      ((2 * v 0).num + (2 * v 1).num + (2 * v 2).num) % 4 = 1 := by
  rw [mem_longRootSublattice_a3_iff]
  constructor
  · rintro ⟨n, hn, ⟨t, ht⟩⟩
    have h2 (j : Fin 3) : 2 * v j = ((2 * n j + (![1, 1, -1] : Fin 3 → ℤ) j : ℤ) : ℚ) := by
      have := hn j; fin_cases j <;> simp at this ⊢ <;> linarith
    have hnum (j : Fin 3) : (2 * v j).num = 2 * n j + (![1, 1, -1] : Fin 3 → ℤ) j := by
      rw [h2 j, Rat.num_intCast]
    have hden (j : Fin 3) : (2 * v j).den = 1 := by rw [h2 j, Rat.den_intCast]
    refine ⟨hden 0, hden 1, hden 2, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hnum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> omega
  · rintro ⟨hd0, hd1, hd2, ho0, ho1, ho2, hsum⟩
    let a : Fin 3 → ℤ := fun j ↦ (2 * v j).num
    have ha (j : Fin 3) : 2 * v j = (a j : ℚ) := by
      have hd : (2 * v j).den = 1 := by fin_cases j <;> assumption
      have hq := (Rat.num_div_den (2 * v j)).symm
      rw [hd] at hq; simpa [a] using hq
    refine ⟨![(a 0 - 1) / 2, (a 1 - 1) / 2, (a 2 + 1) / 2], fun j ↦ ?_,
      ⟨((a 0 - 1) / 2 + (a 1 - 1) / 2 + (a 2 + 1) / 2) / 2, by
        simp [a] at ho0 ho1 ho2 hsum ⊢; omega⟩⟩
    have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
    match j with
    | 0 =>
      have : (2 : ℤ) * ((a 0 - 1) / 2) = a 0 - 1 := by simp [a] at ho0 ⊢; omega
      have hq : (2 : ℚ) * (((a 0 - 1) / 2 : ℤ) : ℚ) = (a 0 : ℚ) - 1 := by exact_mod_cast this
      simp only [Pi.sub_apply, Matrix.cons_val_zero]; linarith
    | 1 =>
      have : (2 : ℤ) * ((a 1 - 1) / 2) = a 1 - 1 := by simp [a] at ho1 ⊢; omega
      have hq : (2 : ℚ) * (((a 1 - 1) / 2 : ℤ) : ℚ) = (a 1 : ℚ) - 1 := by exact_mod_cast this
      simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    | 2 =>
      have : (2 : ℤ) * ((a 2 + 1) / 2) = a 2 + 1 := by simp [a] at ho2 ⊢; omega
      have hq : (2 : ℚ) * (((a 2 + 1) / 2 : ℤ) : ℚ) = (a 2 : ℚ) + 1 := by exact_mod_cast this
      simp only [Pi.sub_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith

private lemma a3Omega0CosetCoeff_eq_of_odd (d₀ d₁ : ℂ) {v : Fin 3 → ℚ} {a : Fin 3 → ℤ}
    (ha : ∀ j, 2 * v j = (a j : ℚ)) (hodd : ∀ j, a j % 2 = 1)
    (hsum : (a 0 + a 1 + a 2) % 4 = 1) :
    a3Omega0CosetCoeff d₀ d₁ v =
      if (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) % 16 = 3 then d₀ else d₁ := by
  have hnum (j : Fin 3) : (2 * v j).num = a j := by rw [ha j, Rat.num_intCast]
  have hden (j : Fin 3) : (2 * v j).den = 1 := by rw [ha j, Rat.den_intCast]
  simp only [a3Omega0CosetCoeff, hden, hnum, hodd 0, hodd 1, hodd 2, hsum, and_self, ↓reduceIte]

lemma a3Omega0CosetCoeff_periodic (d₀ d₁ : ℂ) (v : Fin 3 → ℚ) {γ : Fin 3 → ℚ}
    (hγ : γ ∈ AffineKacMoody.longRootSublattice a3Base) :
    a3Omega0CosetCoeff d₀ d₁ (v + (2 : ℤ) • γ) = a3Omega0CosetCoeff d₀ d₁ v := by
  by_cases hv : v - ![1 / 2, 1 / 2, -1 / 2] ∈ AffineKacMoody.longRootSublattice a3Base
  · obtain ⟨k, hk, ⟨s, hs⟩⟩ := (mem_longRootSublattice_a3_iff γ).mp hγ
    have hrat := (mem_omega0_coset_iff_rat v).mp hv
    let a : Fin 3 → ℤ := fun j ↦ (2 * v j).num
    let a' : Fin 3 → ℤ := fun j ↦ a j + 4 * k j
    have ha (j : Fin 3) : 2 * v j = (a j : ℚ) := by
      have hd : (2 * v j).den = 1 := by fin_cases j <;> tauto
      have hq := (Rat.num_div_den (2 * v j)).symm; rw [hd] at hq; simpa [a] using hq
    have ha' (j : Fin 3) : 2 * (v + (2 : ℤ) • γ) j = (a' j : ℚ) := by
      have hcoord : (v + (2 : ℤ) • γ) j = v j + 2 * (k j : ℚ) := by simp [hk j]
      rw [hcoord]; simp only [a']; push_cast; linarith [ha j]
    have hodd (j : Fin 3) : a j % 2 = 1 := by fin_cases j <;> simp only [a] <;> tauto
    have hodd' (j : Fin 3) : a' j % 2 = 1 := by have := hodd j; simp only [a']; omega
    have hsum : (a 0 + a 1 + a 2) % 4 = 1 := hrat.2.2.2.2.2.2
    have hsum' : (a' 0 + a' 1 + a' 2) % 4 = 1 := by simp only [a']; omega
    rw [a3Omega0CosetCoeff_eq_of_odd d₀ d₁ ha' hodd' hsum',
      a3Omega0CosetCoeff_eq_of_odd d₀ d₁ ha hodd hsum]
    have hsq : (a' 0 ^ 2 + a' 1 ^ 2 + a' 2 ^ 2) % 16 = (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) % 16 := by
      have hexp : a' 0 ^ 2 + a' 1 ^ 2 + a' 2 ^ 2 =
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + 8 * (a 0 * k 0 + a 1 * k 1 + a 2 * k 2) +
            16 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by simp only [a']; ring
      have hp (x y : ℤ) (hx : x % 2 = 1) : (x * y) % 2 = y % 2 := by
        have h1 : x * y = 2 * ((x / 2) * y) + y := by
          have : x = 2 * (x / 2) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      have := hp (a 0) (k 0) (hodd 0); have := hp (a 1) (k 1) (hodd 1)
      have := hp (a 2) (k 2) (hodd 2)
      rw [hexp]; omega
    rw [hsq]
  · have hnot : (v + (2 : ℤ) • γ) - ![1 / 2, 1 / 2, -1 / 2] ∉
        AffineKacMoody.longRootSublattice a3Base := fun h ↦ hv (by
      have h1 : v - ![1 / 2, 1 / 2, -1 / 2] =
          ((v + (2 : ℤ) • γ) - ![1 / 2, 1 / 2, -1 / 2]) - (2 : ℤ) • γ := by abel
      rw [h1]; exact sub_mem h (zsmul_mem hγ 2))
    rw [mem_omega0_coset_iff_rat] at hv hnot
    simp only [a3Omega0CosetCoeff, hv, hnot, ↓reduceIte]

lemma a3Omega0CosetCoeff_weyl (d₀ d₁ : ℂ) (w : a3RootPairing.weylGroup) (v : Fin 3 → ℚ) :
    a3Omega0CosetCoeff d₀ d₁ (w • v) = a3Omega0CosetCoeff d₀ d₁ v := by
  have hcoset (u : a3RootPairing.weylGroup) {x : Fin 3 → ℚ}
      (hx : x - ![1 / 2, 1 / 2, -1 / 2] ∈ AffineKacMoody.longRootSublattice a3Base) :
      u • x - ![1 / 2, 1 / 2, -1 / 2] ∈ AffineKacMoody.longRootSublattice a3Base := by
    obtain ⟨g, rfl⟩ := a3WeylGroupEquiv.surjective u
    rw [a3WeylGroupEquiv_smul, mem_omega0_coset_iff_rat]
    have hrat := (mem_omega0_coset_iff_rat x).mp hx
    let a : Fin 3 → ℤ := fun j ↦ (2 * x j).num
    let a' : Fin 3 → ℤ := fun j ↦ g.signs j * a (g.perm j)
    have ha (j : Fin 3) : 2 * x j = (a j : ℚ) := by
      have hd : (2 * x j).den = 1 := by fin_cases j <;> tauto
      have hq := (Rat.num_div_den (2 * x j)).symm; rw [hd] at hq; simpa [a] using hq
    have ha' (j : Fin 3) : 2 * (g • x) j = (a' j : ℚ) := by
      calc 2 * (g • x) j = (g.signs j : ℚ) * (2 * x (g.perm j)) := by simp; ring
        _ = (a' j : ℚ) := by rw [ha (g.perm j)]; simp [a']
    have hnum (j : Fin 3) : (2 * (g • x) j).num = a' j := by rw [ha' j, Rat.num_intCast]
    have hden (j : Fin 3) : (2 * (g • x) j).den = 1 := by rw [ha' j, Rat.den_intCast]
    have hodd (j : Fin 3) : a j % 2 = 1 := by fin_cases j <;> simp only [a] <;> tauto
    have hodd' (j : Fin 3) : a' j % 2 = 1 := by
      have := hodd (g.perm j); simp only [a']
      rcases g.signs_eq j with hs | hs <;> simp [hs] <;> omega
    have hperm : a (g.perm 0) + a (g.perm 1) + a (g.perm 2) = a 0 + a 1 + a 2 := by
      simpa [Fin.sum_univ_three, add_assoc] using
        Fintype.sum_equiv g.perm (fun i ↦ a (g.perm i)) a (fun _ ↦ rfl)
    have hsum : (a' 0 + a' 1 + a' 2) % 4 = 1 := by
      have h0 := hodd (g.perm 0); have h1 := hodd (g.perm 1); have h2 := hodd (g.perm 2)
      have hs0 : (a 0 + a 1 + a 2) % 4 = 1 := hrat.2.2.2.2.2.2
      rcases g.signs_eq 0 with s0 | s0 <;> rcases g.signs_eq 1 with s1 | s1 <;>
        rcases g.signs_eq 2 with s2 | s2
      all_goals
        have hp := g.signs_prod; simp only [s0, s1, s2] at hp
        first | (norm_num at hp; done) | (simp only [a', s0, s1, s2]; omega)
    exact ⟨hden 0, hden 1, hden 2, by rw [hnum]; exact hodd' 0, by rw [hnum]; exact hodd' 1,
      by rw [hnum]; exact hodd' 2, by rw [hnum, hnum, hnum]; exact hsum⟩
  by_cases hv : v - ![1 / 2, 1 / 2, -1 / 2] ∈ AffineKacMoody.longRootSublattice a3Base
  · obtain ⟨g, rfl⟩ := a3WeylGroupEquiv.surjective w
    have hv' := (mem_omega0_coset_iff_rat _).mp (hcoset (a3WeylGroupEquiv g) hv)
    have hrat := (mem_omega0_coset_iff_rat v).mp hv
    rw [a3WeylGroupEquiv_smul] at hv' ⊢
    let a : Fin 3 → ℤ := fun j ↦ (2 * v j).num
    let a' : Fin 3 → ℤ := fun j ↦ g.signs j * a (g.perm j)
    have ha (j : Fin 3) : 2 * v j = (a j : ℚ) := by
      have hd : (2 * v j).den = 1 := by fin_cases j <;> tauto
      have hq := (Rat.num_div_den (2 * v j)).symm; rw [hd] at hq; simpa [a] using hq
    have ha' (j : Fin 3) : 2 * (g • v) j = (a' j : ℚ) := by
      calc 2 * (g • v) j = (g.signs j : ℚ) * (2 * v (g.perm j)) := by simp; ring
        _ = (a' j : ℚ) := by rw [ha (g.perm j)]; simp [a']
    have hnum (j : Fin 3) : (2 * (g • v) j).num = a' j := by rw [ha' j, Rat.num_intCast]
    have hsq : a' 0 ^ 2 + a' 1 ^ 2 + a' 2 ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
      have hs (j : Fin 3) : a' j ^ 2 = a (g.perm j) ^ 2 := by
        simp only [a', mul_pow]; rcases g.signs_eq j with h | h <;> simp [h]
      rw [hs 0, hs 1, hs 2]
      simpa [Fin.sum_univ_three, add_assoc] using
        Fintype.sum_equiv g.perm (fun i ↦ a (g.perm i) ^ 2) (fun i ↦ a i ^ 2) (fun _ ↦ rfl)
    simp only [a3Omega0CosetCoeff, hv', hrat]
    rw [hnum 0, hnum 1, hnum 2, hsq]
  · have hnot : w • v - ![1 / 2, 1 / 2, -1 / 2] ∉ AffineKacMoody.longRootSublattice a3Base :=
      fun h ↦ hv (by simpa using hcoset w⁻¹ h)
    rw [mem_omega0_coset_iff_rat] at hv hnot
    simp only [a3Omega0CosetCoeff, hv, hnot, ↓reduceIte]

lemma a3Omega0CosetCoeff_support (d₀ d₁ : ℂ) {v : Fin 3 → ℚ}
    (hv : v - ![1 / 2, 1 / 2, -1 / 2] ∉ AffineKacMoody.longRootSublattice a3Base) :
    a3Omega0CosetCoeff d₀ d₁ v = 0 := by
  rw [mem_omega0_coset_iff_rat] at hv
  simp only [a3Omega0CosetCoeff, hv, ↓reduceIte]

lemma a3Omega0CosetCoeff_omega0 (d₀ d₁ : ℂ) :
    a3Omega0CosetCoeff d₀ d₁ ![1 / 2, 1 / 2, -1 / 2] = d₀ := by
  rw [a3Omega0CosetCoeff_eq_of_odd d₀ d₁ (a := ![1, 1, -1])
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> decide) (by decide)]
  norm_num

lemma a3Omega0CosetCoeff_three_half (d₀ d₁ : ℂ) :
    a3Omega0CosetCoeff d₀ d₁ ![3 / 2, 1 / 2, 1 / 2] = d₁ := by
  rw [a3Omega0CosetCoeff_eq_of_odd d₀ d₁ (a := ![3, 1, 1])
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> decide) (by decide)]
  norm_num

end Papers.arxiv_2403_03464
