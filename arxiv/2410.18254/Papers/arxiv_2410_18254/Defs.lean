module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, "Refining Ky Fan's
   majorization relation with linear programming", arXiv:2410.18254 (v3),
   https://arxiv.org/abs/2410.18254v3, DOI: https://doi.org/10.1007/s00023-025-01592-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.BlockPerturbation
public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.UpperLower.Closure
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Definitions for LP Refinements of Ky Fan Majorization and 2-Letter Spin Alignment

Core definitions, structures, and `@[simp]`/`_def`/`_iff` APIs for Mohammad A. Alhejji,
"Refining Ky Fan's majorization relation with linear programming", `arXiv:2410.18254v3` (2025),
formalized under standard Lean axioms.

## Main declarations

- `SpectralFlag`, `SpectralFlag.canonical`, `kyFanSum`, `opKyFanSum`, `sortedEigenvalues`,
  `IsMatrixMajorizedBy`: ordered eigenbases / complete spectral flags $V_\bullet(A)$, Ky Fan
  sums $s_k$, and spectral majorization $A' \preceq A$.
- `alignmentMap`, `IsPerfectlyAligned`: the alignment map $X \mapsto X^\downarrow$ and perfect
  alignment (`def: alignment map`, `def: perfect alignment`).
- `overlapVecPart`, `overlapVec`, `basicPolyhedron`, `alignmentTerm`, `alignmentTermVal`,
  `alignedPolyhedron`, `lpObjective`, `lpBound`: overlap vectors $x_W$, basic polyhedron
  $\mathcal{P}_0^{(k)}$, alignment terms $\alpha_{(\ell_1,\ell_2)}^{(k)}$, polyhedron
  $\mathcal{P}_1^{(k)}$, and LP optimal value $u_k(A_1, A_2)$ (`def: overlap var`,
  `eq: basic conditions`, `def: alignment term`, `thm: linear programming bound`).
- `diagTopIdx`, `diagRank`, `IsFeasiblePair`: simultaneously diagonalizable index chains
  $\Omega^1_\ell, \Omega^2_\ell$, induced rank orders $\ge^1, \ge^2$, and combinatorial
  feasible pairs (`subsec: tightness`).
- `StinespringChannel`, `coherentInfo`, `IsPureState`, `spinAlignmentTwo`,
  `alignedSpinMixtureTwo`, `IsPlatypusWeight`, `platypusChannel`, `platypusAssociatedState`,
  `IsPlatypusChannel`: quantum channels via Stinespring isometries, coherent information in terms
  of `Matrix.vonNeumannEntropyTwo`, pure states via `Matrix.pureStateDensity`, 2-letter
  spin-alignment mixtures, and platypus channels.

## Source correspondence

Corresponds to `main.tex` Sections 1–4 (`arXiv:2410.18254v3`):
- `eq: coherent info` (L63-65), `eq: align entropy` (L82-84), `rel: spin alignment maj` (L92-94).
- `def: alignment map` (L109-112), `def: perfect alignment` (L113-116).
- `eq: majorization cond` (L159-163), `eq: subspace flag` (L176-186), `sec: prelims` poset sets
  (L195-196).
- `def: overlap var` (L209-212), `eq: basic conditions` (L223-229), `def: alignment term`
  (L250-258), `ineq: alignment cons` (L265-270), `def: lin program for thm` (L275-282).
- `subsec: tightness` (L457-506): $\tilde{\lambda}$, $\Omega^r_\ell$, $\ge^r$, feasible pairs.
- `prop: spin alignment n=2` (L756-763) and `cor: platypus channel additivity` (L80-85, 804-807;
  Leditzky et al., IEEE Trans. Inf. Theory 69 (2023), Sec. V).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_18254

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Ky Fan Sums, Spectral Majorization, Flags, and Alignment -/

section SpectralAndMajorization

/-- Sum of the `k` largest coordinates of `x : Fin d → ℝ` (`s_k(x) := ∑_{i < k} x_i^↓`). -/
def kyFanSum {d : ℕ} (k : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k), TauCeti.decSort x i

/-- Definitional unfolding of `kyFanSum`. -/
theorem kyFanSum_def {d : ℕ} (k : ℕ) (x : Fin d → ℝ) :
    kyFanSum k x =
      ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k), TauCeti.decSort x i := by
  rfl

@[simp]
theorem kyFanSum_zero {d : ℕ} (x : Fin d → ℝ) : kyFanSum 0 x = 0 := by
  simp [kyFanSum_def]

/-- For `k ≤ d`, `kyFanSum k x` equals `∑ i : Fin k, decSort x (Fin.castLE hk i)`. -/
theorem kyFanSum_eq_sum_fin {d k : ℕ} (hk : k ≤ d) (x : Fin d → ℝ) :
    kyFanSum k x = ∑ i : Fin k, TauCeti.decSort x (Fin.castLE hk i) := by
  rw [kyFanSum_def]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨Fin.castLE hk i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- For `d ≤ k`, `kyFanSum k x` equals the sum of all coordinates of `x`. -/
theorem kyFanSum_eq_sum_of_le {d k : ℕ} (hk : d ≤ k) (x : Fin d → ℝ) :
    kyFanSum k x = ∑ i : Fin d, x i := by
  rw [kyFanSum_def, Finset.filter_true_of_mem fun i _ ↦ lt_of_lt_of_le i.2 hk,
    TauCeti.sum_decSort]

/-- `kyFanSum k x` is invariant under coordinate permutations. -/
theorem kyFanSum_comp_perm {d : ℕ} (k : ℕ) (x : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    kyFanSum k (x ∘ σ) = kyFanSum k x := by
  simp [kyFanSum_def, TauCeti.decSort_comp_perm]

/-- `kyFanSum k x` coincides with `TauCeti.prefixSum k (decSort x)`. -/
theorem kyFanSum_eq_prefixSum {d : ℕ} (k : ℕ) (x : Fin d → ℝ) :
    kyFanSum k x = TauCeti.prefixSum k (TauCeti.decSort x) := by
  rw [kyFanSum_def, TauCeti.prefixSum_def]

/-- Ordered tuple of eigenvalues `λ₁(A) ≥ ⋯ ≥ λ_d(A)` indexed by `Fin d`. -/
def sortedEigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) : Fin d → ℝ :=
  fun i ↦ hA.eigenvalues₀ (finCongr (Fintype.card_fin d).symm i)

/-- Definitional unfolding of `sortedEigenvalues`. -/
theorem sortedEigenvalues_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    sortedEigenvalues hA = fun i ↦ hA.eigenvalues₀ (finCongr (Fintype.card_fin d).symm i) := by
  rfl

@[simp]
theorem sortedEigenvalues_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (i : Fin d) :
    sortedEigenvalues hA i = hA.eigenvalues₀ (finCongr (Fintype.card_fin d).symm i) := by
  rfl

/-- `sortedEigenvalues hA` is antitone. -/
theorem sortedEigenvalues_antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Antitone (sortedEigenvalues hA) := fun _ _ h ↦ hA.eigenvalues₀_antitone h

@[simp]
theorem decSort_sortedEigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    TauCeti.decSort (sortedEigenvalues hA) = sortedEigenvalues hA :=
  TauCeti.decSort_eq_self_of_antitone (sortedEigenvalues_antitone hA)

/-- Sum of the `k` largest eigenvalues of a Hermitian matrix `A : Matrix (Fin d) (Fin d) ℂ`. -/
def opKyFanSum {d : ℕ} (k : ℕ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin d)) ↦ (j : ℕ) < k),
    hA.eigenvalues₀ i

/-- Definitional unfolding of `opKyFanSum`. -/
theorem opKyFanSum_def {d : ℕ} (k : ℕ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    opKyFanSum k hA =
      ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin d)) ↦ (j : ℕ) < k),
        hA.eigenvalues₀ i := by
  rfl

@[simp]
theorem opKyFanSum_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    opKyFanSum 0 hA = 0 := by
  simp [opKyFanSum_def]

/-- `opKyFanSum k hA` equals `kyFanSum k (sortedEigenvalues hA)`. -/
theorem opKyFanSum_eq_kyFanSum {d : ℕ} (k : ℕ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    opKyFanSum k hA = kyFanSum k (sortedEigenvalues hA) := by
  rw [opKyFanSum_def, kyFanSum_def, decSort_sortedEigenvalues]
  refine Finset.sum_bij (fun i _ ↦ finCongr (Fintype.card_fin d) i)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun _ _ _ _ h ↦ (finCongr (Fintype.card_fin d)).injective h)
    (fun j hj ↦ ⟨(finCongr (Fintype.card_fin d)).symm j,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj, by simp⟩)
    (fun i _ ↦ by simp)

/-- For `k ≤ d`, `opKyFanSum k hA` is the sum of the first `k` sorted eigenvalues. -/
theorem opKyFanSum_eq_sum_fin {d k : ℕ} (hk : k ≤ d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    opKyFanSum k hA =
      ∑ i : Fin k, sortedEigenvalues hA (Fin.castLE hk i) := by
  rw [opKyFanSum_eq_kyFanSum, kyFanSum_eq_sum_fin hk, decSort_sortedEigenvalues]

/-- Sum of `sortedEigenvalues hA` equals `RCLike.re A.trace`. -/
theorem sum_sortedEigenvalues_eq_re_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    ∑ i : Fin d, sortedEigenvalues hA i = RCLike.re A.trace := by
  rw [hA.trace_eq_sum_eigenvalues, map_sum]
  let e : Fin d ≃ Fin d :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm.trans
      (finCongr (Fintype.card_fin d))
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [e, Equiv.trans_apply, sortedEigenvalues_apply, RCLike.ofReal_re,
    finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA, Equiv.apply_symm_apply]

/-- For `d ≤ k`, `opKyFanSum k hA` equals `RCLike.re A.trace`. -/
theorem opKyFanSum_eq_re_trace {d k : ℕ} (hk : d ≤ k) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : opKyFanSum k hA = RCLike.re A.trace := by
  rw [opKyFanSum_eq_kyFanSum, kyFanSum_eq_sum_of_le hk, sum_sortedEigenvalues_eq_re_trace]

private lemma majorizedBy_comp_finCongr {a b : ℕ} (hab : a = b) (x y : Fin b → ℝ) :
    TauCeti.MajorizedBy (x ∘ finCongr hab) (y ∘ finCongr hab) ↔ TauCeti.MajorizedBy x y := by
  subst hab; rfl

/-- Spectral majorization `A' ⪯ A` between Hermitian matrices on a finite index set `n`:
`λ(A') ⪯ λ(A)` in the sense of `TauCeti.MajorizedBy`. -/
def IsMatrixMajorizedBy {n : Type*} [Fintype n] [DecidableEq n]
    (A' A : Matrix n n ℂ) : Prop :=
  ∃ (hA' : A'.IsHermitian) (hA : A.IsHermitian),
    TauCeti.MajorizedBy hA'.eigenvalues₀ hA.eigenvalues₀

/-- Definitional unfolding of `IsMatrixMajorizedBy`. -/
theorem isMatrixMajorizedBy_def {n : Type*} [Fintype n] [DecidableEq n]
    (A' A : Matrix n n ℂ) :
    IsMatrixMajorizedBy A' A =
      (∃ (hA' : A'.IsHermitian) (hA : A.IsHermitian),
        TauCeti.MajorizedBy hA'.eigenvalues₀ hA.eigenvalues₀) := by
  rfl

/-- Characterization of `IsMatrixMajorizedBy A' A` via `eigenvalues₀`. -/
theorem isMatrixMajorizedBy_iff_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A' A : Matrix n n ℂ} (hA' : A'.IsHermitian) (hA : A.IsHermitian) :
    IsMatrixMajorizedBy A' A ↔ TauCeti.MajorizedBy hA'.eigenvalues₀ hA.eigenvalues₀ :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hA', hA, h⟩⟩

/-- Spectral majorization is invariant under simultaneous index equivalence `Matrix.reindex e e`.
-/
theorem isMatrixMajorizedBy_reindex_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A' A : Matrix m m ℂ) :
    IsMatrixMajorizedBy (A'.reindex e e) (A.reindex e e) ↔ IsMatrixMajorizedBy A' A := by
  have heig : ∀ {M : Matrix m m ℂ} (hM : M.IsHermitian) (hMe : (M.reindex e e).IsHermitian),
      hMe.eigenvalues₀ = hM.eigenvalues₀ ∘ finCongr (Fintype.card_congr e).symm := by
    intro M hM hMe
    ext i
    rw [congrFun (Matrix.IsHermitian.eigenvalues₀_congr rfl hMe (hM.reindex e)) i,
      Matrix.IsHermitian.eigenvalues₀_reindex hM e i]
    rfl
  constructor
  · rintro ⟨hA'e, hAe, hmaj⟩
    have hA' : A'.IsHermitian := by simpa [Matrix.reindex_apply] using hA'e.submatrix e
    have hA : A.IsHermitian := by simpa [Matrix.reindex_apply] using hAe.submatrix e
    rw [heig hA' hA'e, heig hA hAe, majorizedBy_comp_finCongr] at hmaj
    exact ⟨hA', hA, hmaj⟩
  · rintro ⟨hA', hA, hmaj⟩
    refine ⟨hA'.reindex e, hA.reindex e, ?_⟩
    rw [heig hA' (hA'.reindex e), heig hA (hA.reindex e), majorizedBy_comp_finCongr]
    exact hmaj

/-- Characterization of `IsMatrixMajorizedBy A' A` on `Fin d` via `sortedEigenvalues`. -/
theorem isMatrixMajorizedBy_iff_of_isHermitian {d : ℕ} {A' A : Matrix (Fin d) (Fin d) ℂ}
    (hA' : A'.IsHermitian) (hA : A.IsHermitian) :
    IsMatrixMajorizedBy A' A ↔
      TauCeti.MajorizedBy (sortedEigenvalues hA') (sortedEigenvalues hA) := by
  rw [isMatrixMajorizedBy_iff_eigenvalues₀ hA' hA, sortedEigenvalues_def, sortedEigenvalues_def]
  exact (majorizedBy_comp_finCongr (Fintype.card_fin d).symm _ _).symm

/-- Spectral majorization in terms of Ky Fan sums `opKyFanSum k hA' ≤ opKyFanSum k hA` and trace
equality (`eq: majorization cond`, `main.tex:159-163`). -/
theorem isMatrixMajorizedBy_iff_kyFanSum {d : ℕ} {A' A : Matrix (Fin d) (Fin d) ℂ}
    (hA' : A'.IsHermitian) (hA : A.IsHermitian) :
    IsMatrixMajorizedBy A' A ↔
      (∀ k : ℕ, k ≤ d → opKyFanSum k hA' ≤ opKyFanSum k hA) ∧
        opKyFanSum d hA' = opKyFanSum d hA := by
  rw [isMatrixMajorizedBy_iff_of_isHermitian hA' hA,
    TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  constructor
  · rintro ⟨hk, hsum⟩
    refine ⟨fun k _ ↦ ?_, ?_⟩
    · rw [opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_eq_prefixSum,
        kyFanSum_eq_prefixSum]
      exact hk k
    · rw [opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_eq_sum_of_le le_rfl,
        kyFanSum_eq_sum_of_le le_rfl]
      exact hsum
  · rintro ⟨hk, hsum⟩
    refine ⟨fun k ↦ ?_, ?_⟩
    · by_cases hkd : k ≤ d
      · have hkk := hk k hkd
        rwa [opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_eq_prefixSum,
          kyFanSum_eq_prefixSum] at hkk
      · have hle : d ≤ k := Nat.le_of_not_le hkd
        have h1 : TauCeti.prefixSum k (TauCeti.decSort (sortedEigenvalues hA')) =
            opKyFanSum d hA' := by
          rw [← kyFanSum_eq_prefixSum, kyFanSum_eq_sum_of_le hle, opKyFanSum_eq_kyFanSum,
            kyFanSum_eq_sum_of_le le_rfl]
        have h2 : TauCeti.prefixSum k (TauCeti.decSort (sortedEigenvalues hA)) =
            opKyFanSum d hA := by
          rw [← kyFanSum_eq_prefixSum, kyFanSum_eq_sum_of_le hle, opKyFanSum_eq_kyFanSum,
            kyFanSum_eq_sum_of_le le_rfl]
        rw [h1, h2, hsum]
    · rwa [opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_eq_sum_of_le le_rfl,
        kyFanSum_eq_sum_of_le le_rfl] at hsum

/-- Diagonal matrix `X^↓ = ∑ i, λ_i(X) q_i q_i^*` in the standard orthonormal basis
(`def: alignment map`, `main.tex:109-112`). -/
def alignmentMap {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  if hX : X.IsHermitian then Matrix.diagonal fun i ↦ (sortedEigenvalues hX i : ℂ) else 0

/-- Definitional unfolding of `alignmentMap`. -/
theorem alignmentMap_def {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    alignmentMap X =
      if hX : X.IsHermitian then Matrix.diagonal fun i ↦ (sortedEigenvalues hX i : ℂ) else 0 := by
  rfl

/-- Unfolding of `alignmentMap` for Hermitian matrices. -/
theorem alignmentMap_of_isHermitian {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) :
    alignmentMap X = Matrix.diagonal fun i ↦ (sortedEigenvalues hX i : ℂ) := by
  simp [alignmentMap_def, hX]

@[simp]
theorem alignmentMap_apply_eq {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian)
    (i : Fin d) :
    alignmentMap X i i = (sortedEigenvalues hX i : ℂ) := by
  simp [alignmentMap_of_isHermitian hX]

@[simp]
theorem alignmentMap_apply_ne {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian)
    {i j : Fin d} (hij : i ≠ j) :
    alignmentMap X i j = 0 := by
  simp [alignmentMap_of_isHermitian hX, hij]

/-- `alignmentMap X` is always Hermitian. -/
theorem isHermitian_alignmentMap {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    (alignmentMap X).IsHermitian := by
  by_cases hX : X.IsHermitian
  · rw [alignmentMap_of_isHermitian hX]
    exact Matrix.isHermitian_diagonal_ofReal (sortedEigenvalues hX)
  · simp [alignmentMap_def, hX]

/-- `alignmentMap X` is positive semidefinite when `X` is positive semidefinite. -/
theorem posSemidef_alignmentMap {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) :
    (alignmentMap X).PosSemidef := by
  rw [alignmentMap_of_isHermitian hX.isHermitian, Matrix.posSemidef_diagonal_iff]
  intro i
  exact RCLike.ofReal_nonneg.mpr (Matrix.PosSemidef.eigenvalues₀_nonneg hX _)

/-- A family of Hermitian operators `(X_j)_{j ∈ ι}` on `ℂ^d` is *perfectly aligned*
if a single unitary `U` simultaneously brings each `X_j` to `X_j^↓`
(`def: perfect alignment`, `main.tex:113-116`). -/
def IsPerfectlyAligned {ι : Type*} {d : ℕ} (X : ι → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ j, (X j).IsHermitian) ∧
    ∃ U : Matrix (Fin d) (Fin d) ℂ, U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      ∀ j, alignmentMap (X j) = U * X j * Uᴴ

/-- Definitional unfolding of `IsPerfectlyAligned`. -/
theorem isPerfectlyAligned_def {ι : Type*} {d : ℕ} (X : ι → Matrix (Fin d) (Fin d) ℂ) :
    IsPerfectlyAligned X =
      ((∀ j, (X j).IsHermitian) ∧
        ∃ U : Matrix (Fin d) (Fin d) ℂ, U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
          ∀ j, alignmentMap (X j) = U * X j * Uᴴ) := by
  rfl

@[simp]
theorem isPerfectlyAligned_iff {ι : Type*} {d : ℕ} {X : ι → Matrix (Fin d) (Fin d) ℂ} :
    IsPerfectlyAligned X ↔
      (∀ j, (X j).IsHermitian) ∧
        ∃ U : Matrix (Fin d) (Fin d) ℂ, U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
          ∀ j, alignmentMap (X j) = U * X j * Uᴴ := by
  rfl

/-- Ordered orthonormal spectral decomposition `(ξ_1(A), ..., ξ_d(A))` of a Hermitian matrix `A`
corresponding to decreasing eigenvalues `sortedEigenvalues hA` (`eq: subspace flag`,
`main.tex:176-186`). -/
@[ext]
structure SpectralFlag {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) where
  /-- Orthonormal eigenvector sequence `ξ_0, ..., ξ_{d-1}` ordered by decreasing eigenvalues. -/
  vec : Fin d → EuclideanSpace ℂ (Fin d)
  /-- Orthonormality of the eigenbasis. -/
  orthonormal : Orthonormal ℂ vec
  /-- Eigenvalue equation `A *ᵥ ξ_i = λ_i(A) • ξ_i`. -/
  mulVec_eq : ∀ i : Fin d, A *ᵥ (vec i).ofLp = (sortedEigenvalues hA i : ℂ) • (vec i).ofLp

/-- Canonical spectral flag built from `hA.eigenvectorBasis`. -/
def SpectralFlag.canonical {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    SpectralFlag hA where
  vec i := hA.eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
      (finCongr (Fintype.card_fin d).symm i))
  orthonormal := hA.eigenvectorBasis.orthonormal.comp _ <|
    (Fintype.equivOfCardEq _).injective.comp (finCongr _).injective
  mulVec_eq i := by
    let j := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
      (finCongr (Fintype.card_fin d).symm i)
    change A *ᵥ ⇑(hA.eigenvectorBasis j) = (sortedEigenvalues hA i : ℂ) • ⇑(hA.eigenvectorBasis j)
    rw [hA.mulVec_eigenvectorBasis j, sortedEigenvalues_apply,
      ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl

/-- Rank-1 projector `Π_i(A) = ξ_i ξ_i^*` (`main.tex:176`). -/
def rankOneProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (i : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec (V.vec i).ofLp (star (V.vec i).ofLp)

/-- Definitional unfolding of `rankOneProj`. -/
theorem rankOneProj_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (i : Fin d) :
    rankOneProj V i = Matrix.vecMulVec (V.vec i).ofLp (star (V.vec i).ofLp) := by
  rfl

@[simp]
theorem rankOneProj_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (i a b : Fin d) :
    rankOneProj V i a b = (V.vec i).ofLp a * star ((V.vec i).ofLp b) := by
  rfl

/-- Largest-`ℓ` eigenvalue subspace `V_{↓ℓ}(A) = span {ξ_0, ..., ξ_{ℓ-1}}` (`main.tex:177-180`).
-/
def topEigSpace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
  Submodule.span ℂ (V.vec '' {i : Fin d | (i : ℕ) < ℓ})

/-- Definitional unfolding of `topEigSpace`. -/
theorem topEigSpace_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) :
    topEigSpace V ℓ = Submodule.span ℂ (V.vec '' {i : Fin d | (i : ℕ) < ℓ}) := by
  rfl

/-- Largest-`ℓ` spectral projector matrix `P_{↓ℓ}(A) = ∑_{i < ℓ} Π_i(A)` (`main.tex:181`). -/
def topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < ℓ), rankOneProj V i

/-- Definitional unfolding of `topEigProj`. -/
theorem topEigProj_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) :
    topEigProj V ℓ =
      ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < ℓ), rankOneProj V i := by
  rfl

@[simp]
theorem topEigProj_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) : topEigProj V 0 = 0 := by
  simp [topEigProj_def]

/-- Orthogonal projector matrix `P_W` onto a subspace `W ≤ ℂ^d`, defined as the standard-basis
matrix of `W.starProjection.toLinearMap` (`main.tex:167`). -/
def subspaceProj {d : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis W.starProjection.toLinearMap

/-- Definitional unfolding of `subspaceProj`. -/
theorem subspaceProj_def {d : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    subspaceProj W = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℂ).toBasis W.starProjection.toLinearMap := by
  rfl

end SpectralAndMajorization

/-! ### 2. Linear Programming Refinements and Alignment Terms -/

section LinearProgramming

/-- Prefix indicator vector `1_{[ℓ]} ∈ ℝ^d` (`main.tex:157, 267`), taking value `1` on
`i < ℓ` and `0` otherwise. -/
def prefixInd {d : ℕ} (ℓ : ℕ) : Fin d → ℝ :=
  fun i ↦ if (i : ℕ) < ℓ then 1 else 0

/-- Definitional unfolding of `prefixInd`. -/
theorem prefixInd_def {d : ℕ} (ℓ : ℕ) :
    prefixInd (d := d) ℓ = fun i : Fin d ↦ if (i : ℕ) < ℓ then (1 : ℝ) else 0 := by
  rfl

@[simp]
theorem prefixInd_apply {d : ℕ} (ℓ : ℕ) (i : Fin d) :
    prefixInd (d := d) ℓ i = if (i : ℕ) < ℓ then 1 else 0 := by
  rfl

/-- Indicator vector `1_S ∈ ℝ^d` of a subset `S : Finset (Fin d)` (`main.tex:157`). -/
def setInd {d : ℕ} (S : Finset (Fin d)) : Fin d → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Definitional unfolding of `setInd`. -/
theorem setInd_def {d : ℕ} (S : Finset (Fin d)) :
    setInd S = fun i ↦ if i ∈ S then 1 else 0 := by
  rfl

@[simp]
theorem setInd_apply {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    setInd S i = if i ∈ S then 1 else 0 := by
  rfl

/-- Single-flag overlap vector `x_W^{(r)} ∈ ℝ^d` for a subspace `W ≤ ℂ^d` and spectral flag `V`
(`def: overlap var`, `main.tex:207-212`). -/
def overlapVecPart {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (V : SpectralFlag hA) : Fin d → ℝ :=
  fun i ↦ RCLike.re ((subspaceProj W * rankOneProj V i).trace)

/-- Definitional unfolding of `overlapVecPart`. -/
theorem overlapVecPart_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (V : SpectralFlag hA) :
    overlapVecPart W V = fun i ↦ RCLike.re ((subspaceProj W * rankOneProj V i).trace) := by
  rfl

@[simp]
theorem overlapVecPart_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (V : SpectralFlag hA) (i : Fin d) :
    overlapVecPart W V i = RCLike.re ((subspaceProj W * rankOneProj V i).trace) := by
  rfl

/-- Concatenated overlap vector `x_W = x_W^{(1)} ⊕ x_W^{(2)} ∈ ℝ^{Fin d ⊕ Fin d}`
(`main.tex:212`). -/
def overlapVec {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) : Fin d ⊕ Fin d → ℝ :=
  Sum.elim (overlapVecPart W V₁) (overlapVecPart W V₂)

/-- Definitional unfolding of `overlapVec`. -/
theorem overlapVec_def {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    overlapVec W V₁ V₂ = Sum.elim (overlapVecPart W V₁) (overlapVecPart W V₂) := by
  rfl

@[simp]
theorem overlapVec_inl {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (i : Fin d) :
    overlapVec W V₁ V₂ (Sum.inl i) = overlapVecPart W V₁ i := by
  rfl

@[simp]
theorem overlapVec_inr {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (i : Fin d) :
    overlapVec W V₁ V₂ (Sum.inr i) = overlapVecPart W V₂ i := by
  rfl

/-- Basic LP feasible polyhedron `P_0^{(k)} ⊆ ℝ^{Fin d ⊕ Fin d}` (`eq: basic conditions`,
`main.tex:220-230`). -/
def basicPolyhedron (d k : ℕ) : Set (Fin d ⊕ Fin d → ℝ) :=
  {x | (∀ z, 0 ≤ x z ∧ x z ≤ 1) ∧
    (∑ i : Fin d, x (Sum.inl i) = (k : ℝ)) ∧ (∑ i : Fin d, x (Sum.inr i) = (k : ℝ))}

/-- Definitional unfolding of `basicPolyhedron`. -/
theorem basicPolyhedron_def (d k : ℕ) :
    basicPolyhedron d k =
      {x | (∀ z, 0 ≤ x z ∧ x z ≤ 1) ∧
        (∑ i : Fin d, x (Sum.inl i) = (k : ℝ)) ∧ (∑ i : Fin d, x (Sum.inr i) = (k : ℝ))} := by
  rfl

@[simp]
theorem mem_basicPolyhedron_iff {d k : ℕ} {x : Fin d ⊕ Fin d → ℝ} :
    x ∈ basicPolyhedron d k ↔
      (∀ z, 0 ≤ x z ∧ x z ≤ 1) ∧
        (∑ i : Fin d, x (Sum.inl i) = (k : ℝ)) ∧ (∑ i : Fin d, x (Sum.inr i) = (k : ℝ)) := by
  rfl

/-- Alignment term `α_{(ℓ₁, ℓ₂)}^{(k)}(V_•(A₁), V_•(A₂)) = s_k(P_{↓ℓ₁}(A₁) + P_{↓ℓ₂}(A₂))`
(`def: alignment term`, `main.tex:250-258`). -/
def alignmentTerm {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k ℓ₁ ℓ₂ : ℕ)
    (hsum : (topEigProj V₁ ℓ₁ + topEigProj V₂ ℓ₂).IsHermitian) : ℝ :=
  opKyFanSum k hsum

/-- Definitional unfolding of `alignmentTerm`. -/
theorem alignmentTerm_def {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k ℓ₁ ℓ₂ : ℕ)
    (hsum : (topEigProj V₁ ℓ₁ + topEigProj V₂ ℓ₂).IsHermitian) :
    alignmentTerm V₁ V₂ k ℓ₁ ℓ₂ hsum = opKyFanSum k hsum := by
  rfl

/-- Unpacked alignment term `alignmentTermVal` requiring no explicit `IsHermitian` proof
argument (`opKyFanSum k` of `P_{↓ℓ₁}(A₁) + P_{↓ℓ₂}(A₂)`, which is always Hermitian). -/
def alignmentTermVal {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k ℓ₁ ℓ₂ : ℕ) : ℝ :=
  if h : (topEigProj V₁ ℓ₁ + topEigProj V₂ ℓ₂).IsHermitian then opKyFanSum k h else 0

/-- Definitional unfolding of `alignmentTermVal`. -/
theorem alignmentTermVal_def {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k ℓ₁ ℓ₂ : ℕ) :
    alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ =
      if h : (topEigProj V₁ ℓ₁ + topEigProj V₂ ℓ₂).IsHermitian then opKyFanSum k h else 0 := by
  rfl

/-- Agreement between `alignmentTermVal` and `opKyFanSum` when Hermiticity is supplied. -/
theorem alignmentTermVal_eq {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k ℓ₁ ℓ₂ : ℕ)
    (hsum : (topEigProj V₁ ℓ₁ + topEigProj V₂ ℓ₂).IsHermitian) :
    alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ = opKyFanSum k hsum := by
  simp [alignmentTermVal_def, hsum]

/-- Alignment-constrained LP polyhedron `P_1^{(k)}(V₁, V₂)` (`ineq: alignment cons`,
`main.tex:265-271`), adding `(1_{[ℓ₁]} ⊕ 1_{[ℓ₂]})^T x ≤ α_{(ℓ₁,ℓ₂)}^{(k)}` for all
`ℓ₁, ℓ₂ ∈ {1, ..., d}`. -/
def alignedPolyhedron {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k : ℕ) : Set (Fin d ⊕ Fin d → ℝ) :=
  {x ∈ basicPolyhedron d k |
    ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
      (∑ i : Fin d, prefixInd ℓ₁ i * x (Sum.inl i)) +
        (∑ j : Fin d, prefixInd ℓ₂ j * x (Sum.inr j)) ≤
        alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂}

/-- Definitional unfolding of `alignedPolyhedron`. -/
theorem alignedPolyhedron_def {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k : ℕ) :
    alignedPolyhedron V₁ V₂ k =
      {x ∈ basicPolyhedron d k |
        ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
          (∑ i : Fin d, prefixInd ℓ₁ i * x (Sum.inl i)) +
            (∑ j : Fin d, prefixInd ℓ₂ j * x (Sum.inr j)) ≤
            alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂} := by
  rfl

@[simp]
theorem mem_alignedPolyhedron_iff {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    {V₁ : SpectralFlag hA₁} {V₂ : SpectralFlag hA₂} {k : ℕ} {x : Fin d ⊕ Fin d → ℝ} :
    x ∈ alignedPolyhedron V₁ V₂ k ↔
      x ∈ basicPolyhedron d k ∧
        ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
          (∑ i : Fin d, prefixInd ℓ₁ i * x (Sum.inl i)) +
            (∑ j : Fin d, prefixInd ℓ₂ j * x (Sum.inr j)) ≤
            alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ := by
  rfl

/-- Linear objective function `(λ(A₁) ⊕ λ(A₂))^T x` (`def: lin program for thm`, `main.tex:279`).
-/
def lpObjective {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (x : Fin d ⊕ Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, sortedEigenvalues hA₁ i * x (Sum.inl i)) +
    (∑ j : Fin d, sortedEigenvalues hA₂ j * x (Sum.inr j))

/-- Definitional unfolding of `lpObjective`. -/
theorem lpObjective_def {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    lpObjective hA₁ hA₂ = fun x ↦
      (∑ i : Fin d, sortedEigenvalues hA₁ i * x (Sum.inl i)) +
        (∑ j : Fin d, sortedEigenvalues hA₂ j * x (Sum.inr j)) := by
  rfl

@[simp]
theorem lpObjective_apply {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (x : Fin d ⊕ Fin d → ℝ) :
    lpObjective hA₁ hA₂ x =
      (∑ i : Fin d, sortedEigenvalues hA₁ i * x (Sum.inl i)) +
        (∑ j : Fin d, sortedEigenvalues hA₂ j * x (Sum.inr j)) := by
  rfl

/-- Optimal value `u_k(A₁, A₂)` of the LP maximizing `lpObjective hA₁ hA₂` over
`alignedPolyhedron V₁ V₂ k` (`thm: linear programming bound`, `main.tex:273-284`). -/
def lpBound {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k : ℕ) : ℝ :=
  sSup (lpObjective hA₁ hA₂ '' alignedPolyhedron V₁ V₂ k)

/-- Definitional unfolding of `lpBound`. -/
theorem lpBound_def {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k : ℕ) :
    lpBound V₁ V₂ k = sSup (lpObjective hA₁ hA₂ '' alignedPolyhedron V₁ V₂ k) := by
  rfl

end LinearProgramming

/-! ### 3. Simultaneously Diagonalizable Operators and Combinatorial Feasibility -/

section DiagonalTightnessDefs

/-- Support set `Ω_ℓ(σ) = {i ∈ Fin d | σ⁻¹(i) < ℓ}` for a diagonal spectral flag ordered by
permutation `σ` (`subsec: tightness`, `main.tex:458-460`). Here `q_i` is the `i`-th standard
basis vector and the `t`-th eigenvector in the flag is `q_{σ(t)}`. -/
def diagTopIdx {d : ℕ} (σ : Equiv.Perm (Fin d)) (ℓ : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ (σ.symm i : ℕ) < ℓ

/-- Definitional unfolding of `diagTopIdx`. -/
theorem diagTopIdx_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (ℓ : ℕ) :
    diagTopIdx σ ℓ = Finset.univ.filter fun i : Fin d ↦ (σ.symm i : ℕ) < ℓ := by
  rfl

@[simp]
theorem mem_diagTopIdx_iff {d : ℕ} (σ : Equiv.Perm (Fin d)) (ℓ : ℕ) (i : Fin d) :
    i ∈ diagTopIdx σ ℓ ↔ (σ.symm i : ℕ) < ℓ := by
  simp [diagTopIdx_def]

/-- Zero-indexed rank `(σ.symm x : ℕ)` induced by a diagonal flag permutation `σ`, so
`min {ℓ ≥ 1 | x ∈ Ω_ℓ} = diagRank σ x + 1` (`def: induced total order`, `main.tex:462-469`). -/
def diagRank {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d) : ℕ :=
  (σ.symm x : ℕ)

/-- Definitional unfolding of `diagRank`. -/
theorem diagRank_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    diagRank σ = fun x ↦ (σ.symm x : ℕ) := by
  rfl

@[simp]
theorem diagRank_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d) :
    diagRank σ x = (σ.symm x : ℕ) := by
  rfl

/-- Combinatorial feasible pair `(S₁, S₂)` of `k`-subsets of `Fin d` satisfying the diagonal
alignment constraints (`eq: comb align cons`, `main.tex:501-505`). -/
def IsFeasiblePair {d : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) (k : ℕ)
    (S₁ S₂ : Finset (Fin d)) : Prop :=
  S₁.card = k ∧ S₂.card = k ∧
    ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
      (S₁ ∩ diagTopIdx σ₁ ℓ₁).card + (S₂ ∩ diagTopIdx σ₂ ℓ₂).card ≤
        min k (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂).card +
          min k (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂).card

/-- Definitional unfolding of `IsFeasiblePair`. -/
theorem isFeasiblePair_def {d : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) (k : ℕ)
    (S₁ S₂ : Finset (Fin d)) :
    IsFeasiblePair σ₁ σ₂ k S₁ S₂ =
      (S₁.card = k ∧ S₂.card = k ∧
        ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
          (S₁ ∩ diagTopIdx σ₁ ℓ₁).card + (S₂ ∩ diagTopIdx σ₂ ℓ₂).card ≤
            min k (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂).card +
              min k (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂).card) := by
  rfl

@[simp]
theorem isFeasiblePair_iff {d : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin d)} {k : ℕ}
    {S₁ S₂ : Finset (Fin d)} :
    IsFeasiblePair σ₁ σ₂ k S₁ S₂ ↔
      S₁.card = k ∧ S₂.card = k ∧
        ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
          (S₁ ∩ diagTopIdx σ₁ ℓ₁).card + (S₂ ∩ diagTopIdx σ₂ ℓ₂).card ≤
            min k (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂).card +
              min k (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂).card := by
  rfl

/-- Combinatorial objective `(λ̃(D₁) ⊕ λ̃(D₂))^T (1_{S₁} ⊕ 1_{S₂})` (`eq: obj comb`,
`main.tex:498-500`). -/
def combObjective {d : ℕ} (μ₁ μ₂ : Fin d → ℝ) (S₁ S₂ : Finset (Fin d)) : ℝ :=
  (∑ i ∈ S₁, μ₁ i) + (∑ j ∈ S₂, μ₂ j)

/-- Definitional unfolding of `combObjective`. -/
theorem combObjective_def {d : ℕ} (μ₁ μ₂ : Fin d → ℝ) (S₁ S₂ : Finset (Fin d)) :
    combObjective μ₁ μ₂ S₁ S₂ = (∑ i ∈ S₁, μ₁ i) + (∑ j ∈ S₂, μ₂ j) := by
  rfl

@[simp]
theorem combObjective_apply {d : ℕ} (μ₁ μ₂ : Fin d → ℝ) (S₁ S₂ : Finset (Fin d)) :
    combObjective μ₁ μ₂ S₁ S₂ = (∑ i ∈ S₁, μ₁ i) + (∑ j ∈ S₂, μ₂ j) := by
  rfl

end DiagonalTightnessDefs

/-! ### 4. Quantum Information Definitions -/

section QuantumDefs

/-- Pure (rank-1) quantum state `ψ = u u^*` on `ℂ^n` (`main.tex:80, 758`). -/
def IsPureState {n : Type*} [Fintype n] (ψ : Matrix n n ℂ) : Prop :=
  ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧ ψ = Matrix.pureStateDensity u

/-- Definitional unfolding of `IsPureState`. -/
theorem isPureState_def {n : Type*} [Fintype n] (ψ : Matrix n n ℂ) :
    IsPureState ψ =
      (∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧ ψ = Matrix.pureStateDensity u) := by
  rfl

@[simp]
theorem isPureState_iff {n : Type*} [Fintype n] {ψ : Matrix n n ℂ} :
    IsPureState ψ ↔
      ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧ ψ = Matrix.pureStateDensity u := by
  rfl

/-- A finite-dimensional quantum channel represented via its Stinespring dilation isometry
`V : Matrix (b × e) a ℂ` satisfying `Vᴴ * V = 1`, yielding output `Tr_E(V ρ Vᴴ)` and
complementary output `Tr_B(V ρ Vᴴ)` (`main.tex:61-65`). -/
@[ext]
structure StinespringChannel (a b e : Type*) [Fintype a] [DecidableEq a]
    [Fintype b] [Fintype e] where
  /-- Stinespring dilation isometry `a → b × e`. -/
  iso : Matrix (b × e) a ℂ
  /-- Isometry condition `Vᴴ * V = 1`. -/
  isometry : isoᴴ * iso = 1

/-- Direct channel action `N(ρ) = Tr_E(V ρ Vᴴ)` of a Stinespring channel. -/
def StinespringChannel.eval {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : Papers.arxiv_2410_18254.StinespringChannel a b e) (ρ : Matrix a a ℂ) : Matrix b b ℂ :=
  Matrix.partialTraceRight (N.iso * ρ * N.isoᴴ)

/-- Definitional unfolding of `StinespringChannel.eval`. -/
theorem StinespringChannel.eval_def {a b e : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [Fintype e] (N : Papers.arxiv_2410_18254.StinespringChannel a b e)
    (ρ : Matrix a a ℂ) :
    N.eval ρ = Matrix.partialTraceRight (N.iso * ρ * N.isoᴴ) := by
  rfl

/-- Complementary channel action `N^c(ρ) = Tr_B(V ρ Vᴴ)` of a Stinespring channel. -/
def StinespringChannel.comp {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : Papers.arxiv_2410_18254.StinespringChannel a b e) (ρ : Matrix a a ℂ) : Matrix e e ℂ :=
  Matrix.partialTraceLeft (N.iso * ρ * N.isoᴴ)

/-- Definitional unfolding of `StinespringChannel.comp`. -/
theorem StinespringChannel.comp_def {a b e : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [Fintype e] (N : Papers.arxiv_2410_18254.StinespringChannel a b e)
    (ρ : Matrix a a ℂ) :
    N.comp ρ = Matrix.partialTraceLeft (N.iso * ρ * N.isoᴴ) := by
  rfl

/-- Two-fold tensor product `N ⊗ N` of a Stinespring channel on `(a × a) → (b × b) × (e × e)`. -/
def StinespringChannel.tensorTwo {a b e : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [Fintype e]
    (N : Papers.arxiv_2410_18254.StinespringChannel a b e) :
    Papers.arxiv_2410_18254.StinespringChannel (a × a) (b × b) (e × e) where
  iso := Matrix.of fun ((b₁, b₂), (e₁, e₂)) (a₁, a₂) ↦ N.iso (b₁, e₁) a₁ * N.iso (b₂, e₂) a₂
  isometry := by
    ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have h1 := congrFun (congrFun N.isometry a₁) a₁'
    have h2 := congrFun (congrFun N.isometry a₂) a₂'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] at h1 h2
    calc ∑ b₁, ∑ b₂, ∑ e₁, ∑ e₂,
          star (N.iso (b₁, e₁) a₁ * N.iso (b₂, e₂) a₂) *
            (N.iso (b₁, e₁) a₁' * N.iso (b₂, e₂) a₂')
        = (∑ b₁, ∑ e₁, star (N.iso (b₁, e₁) a₁) * N.iso (b₁, e₁) a₁') *
            (∑ b₂, ∑ e₂, star (N.iso (b₂, e₂) a₂) * N.iso (b₂, e₂) a₂') := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
          refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
          rw [star_mul]; ring
      _ = (if a₁ = a₁' then 1 else 0) * (if a₂ = a₂' then 1 else 0) := by rw [h1, h2]
      _ = if (a₁, a₂) = (a₁', a₂') then 1 else 0 := by
          by_cases ha1 : a₁ = a₁' <;> by_cases ha2 : a₂ = a₂' <;> simp [ha1, ha2]

/-- Single-shot coherent information `I^{(coh)}(N) = sup_ρ (H(N(ρ)) - H(N^c(ρ)))`
(`eq: coherent info`, `main.tex:63-65`). -/
def coherentInfo {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e] (N : StinespringChannel a b e) : ℝ :=
  sSup {r : ℝ | ∃ ρ : Matrix a a ℂ, ρ.IsDensityMatrix ∧
    r = (N.eval ρ).vonNeumannEntropyTwo - (N.comp ρ).vonNeumannEntropyTwo}

/-- Definitional unfolding of `coherentInfo`. -/
theorem coherentInfo_def {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e] (N : StinespringChannel a b e) :
    coherentInfo N = sSup {r : ℝ | ∃ ρ : Matrix a a ℂ, ρ.IsDensityMatrix ∧
      r = (N.eval ρ).vonNeumannEntropyTwo - (N.comp ρ).vonNeumannEntropyTwo} := by
  rfl

/-- Bipartite 2-letter spin-alignment mixture
`p_∅ (M ⊗ M) + p_{1} (ψ_1 ⊗ M) + p_{2} (M ⊗ ψ_2) + p_{1,2} ψ_{1,2}` on `ℂ^d ⊗ ℂ^d`
(`maj: n=2`, `prop: spin alignment n=2`, `main.tex:756-763`). Indexed over subsets
`J : Finset (Fin 2)` via `p : Finset (Fin 2) → ℝ`. -/
def spinAlignmentTwo {d : ℕ} (M ψ₁ ψ₂ : Matrix (Fin d) (Fin d) ℂ)
    (ψ₁₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p : Finset (Fin 2) → ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  p ∅ • (M ⊗ₖ M) + p {0} • (ψ₁ ⊗ₖ M) + p {1} • (M ⊗ₖ ψ₂) + p {0, 1} • ψ₁₂

/-- Definitional unfolding of `spinAlignmentTwo`. -/
theorem spinAlignmentTwo_def {d : ℕ} (M ψ₁ ψ₂ : Matrix (Fin d) (Fin d) ℂ)
    (ψ₁₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p : Finset (Fin 2) → ℝ) :
    spinAlignmentTwo M ψ₁ ψ₂ ψ₁₂ p =
      p ∅ • (M ⊗ₖ M) + p {0} • (ψ₁ ⊗ₖ M) + p {1} • (M ⊗ₖ ψ₂) + p {0, 1} • ψ₁₂ := by
  rfl

/-- Aligned 2-letter spin-alignment mixture
`∑_{J ⊆ {0,1}} p_J (v_M v_M^*)^{⊗ J} ⊗ M^{⊗ J^c}` (`maj: n=2`, `main.tex:759-762`). -/
def alignedSpinMixtureTwo {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (vM : EuclideanSpace ℂ (Fin d)) (p : Finset (Fin 2) → ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  spinAlignmentTwo M (Matrix.pureStateDensity vM) (Matrix.pureStateDensity vM)
    (Matrix.pureStateDensity vM ⊗ₖ Matrix.pureStateDensity vM) p

/-- Definitional unfolding of `alignedSpinMixtureTwo`. -/
theorem alignedSpinMixtureTwo_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (vM : EuclideanSpace ℂ (Fin d)) (p : Finset (Fin 2) → ℝ) :
    alignedSpinMixtureTwo M vM p =
      spinAlignmentTwo M (Matrix.pureStateDensity vM) (Matrix.pureStateDensity vM)
        (Matrix.pureStateDensity vM ⊗ₖ Matrix.pureStateDensity vM) p := by
  rfl

/-- Parameter predicate for a generalized platypus channel `M_s` on input dimension `d + 1`
(Leditzky et al., IEEE Trans. Inf. Theory 69 (2023), Sec. V, Eq. (V.1)–(V.7)):
`s : Fin d → ℝ` is a probability vector (`s j ≥ 0` and `∑ j, s j = 1`) for the associated
diagonal state `M_s = diag(s)` on the `d`-dimensional `0..(d-1)` sector, while `Fin.last d` maps
to `∑ j, √(s j) |j⟩_B ⊗ |j⟩_E`. -/
def IsPlatypusWeight {d : ℕ} (s : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, 0 ≤ s i) ∧ ∑ i : Fin d, s i = 1

/-- Definitional unfolding of `IsPlatypusWeight`. -/
theorem isPlatypusWeight_def {d : ℕ} (s : Fin d → ℝ) :
    IsPlatypusWeight s = ((∀ i : Fin d, 0 ≤ s i) ∧ ∑ i : Fin d, s i = 1) := by
  rfl

@[simp]
theorem isPlatypusWeight_iff {d : ℕ} {s : Fin d → ℝ} :
    IsPlatypusWeight s ↔ (∀ i : Fin d, 0 ≤ s i) ∧ ∑ i : Fin d, s i = 1 := by
  rfl

/-- Associated environment state `M_s = diag(s_0, ..., s_{d-1})` on `ℂ^d` for the generalized
platypus channel `F_s` of Leditzky et al., IEEE Trans. Inf. Theory 69 (2023), Sec. V. -/
def platypusAssociatedState {d : ℕ} (s : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j ↦ (s j : ℂ)

/-- Definitional unfolding of `platypusAssociatedState`. -/
theorem platypusAssociatedState_def {d : ℕ} (s : Fin d → ℝ) :
    platypusAssociatedState s = Matrix.diagonal fun j ↦ (s j : ℂ) := by
  rfl

/-- Canonical Stinespring dilation `F_s : ℂ^{d+1} → ℂ^{d+1}_B ⊗ ℂ^d_E` of the generalized
platypus channel `M_s` (Leditzky et al., IEEE Trans. Inf. Theory 69 (2023), Sec. V):
- for `a = Fin.castSucc j` (`j : Fin d`), `F_s |j⟩ = |d⟩_B ⊗ |j⟩_E`,
- for `a = Fin.last d`, `F_s |d⟩ = ∑_{j : Fin d} √(s_j) |j⟩_B ⊗ |j⟩_E`. -/
def platypusChannel {d : ℕ} (s : Fin d → ℝ) (hs : IsPlatypusWeight s) :
    StinespringChannel (Fin (d + 1)) (Fin (d + 1)) (Fin d) where
  iso := Matrix.of fun (b, e) a ↦
    if ha : a = Fin.last d then
      if b = Fin.castSucc e then (Real.sqrt (s e) : ℂ) else 0
    else
      if b = Fin.last d ∧ a = Fin.castSucc e then 1 else 0
  isometry := by
    ext a a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    by_cases ha : a = Fin.last d <;> by_cases ha' : a' = Fin.last d
    · subst ha ha'
      simp only [↓reduceDIte, ↓reduceIte]
      have hinner : ∀ b : Fin (d + 1),
          (∑ e : Fin d,
            star (if b = Fin.castSucc e then (Real.sqrt (s e) : ℂ) else 0) *
              (if b = Fin.castSucc e then (Real.sqrt (s e) : ℂ) else 0)) =
          ∑ e : Fin d, if b = Fin.castSucc e then (s e : ℂ) else 0 := by
        intro b
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hbe : b = Fin.castSucc e
        · simp [hbe, ← Complex.ofReal_mul, Real.mul_self_sqrt (hs.1 e)]
        · simp [hbe]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have houter : ∀ e : Fin d,
          (∑ b : Fin (d + 1), if b = Fin.castSucc e then (s e : ℂ) else 0) = (s e : ℂ) := by
        intro e
        simp
      simp_rw [houter, ← Complex.ofReal_sum, hs.2, Complex.ofReal_one]
    · subst ha
      have hne' : Fin.last d ≠ a' := Ne.symm ha'
      simp only [ha', hne', ↓reduceDIte, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hbe : b = Fin.castSucc e
      · subst hbe
        have hne : Fin.castSucc e ≠ Fin.last d := Fin.castSucc_ne_last e
        simp [hne]
      · simp [hbe]
    · subst ha'
      simp only [ha, ↓reduceDIte, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hbe : b = Fin.castSucc e
      · subst hbe
        have hne : Fin.castSucc e ≠ Fin.last d := Fin.castSucc_ne_last e
        simp [hne]
      · simp [hbe]
    · simp only [ha, ha', ↓reduceDIte]
      obtain ⟨e₀, rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      obtain ⟨e₀', rfl⟩ := Fin.exists_castSucc_eq.mpr ha'
      by_cases hee : e₀ = e₀'
      · subst hee
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (Fin.last d)]
        · rw [Finset.sum_eq_single e₀]
          · simp
          · intro e _ he
            have hce : Fin.castSucc e₀ ≠ Fin.castSucc e := fun h ↦
              he (Fin.castSucc_injective _ h).symm
            simp [hce]
          · simp
        · intro b _ hb
          simp [hb]
        · simp
      · have hce : Fin.castSucc e₀ ≠ Fin.castSucc e₀' := fun h ↦
          hee (Fin.castSucc_injective _ h)
        simp only [hce, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
        by_cases hb : b = Fin.last d
        · by_cases he : e₀ = e
          · subst he
            have he' : e₀ ≠ e₀' := hee
            simp [hb, he'.symm]
          · simp [hb, he]
        · simp [hb]

@[simp]
theorem platypusChannel_iso_apply {d : ℕ} (s : Fin d → ℝ) (hs : IsPlatypusWeight s)
    (b : Fin (d + 1)) (e : Fin d) (a : Fin (d + 1)) :
    (platypusChannel s hs).iso (b, e) a =
      if a = Fin.last d then
        if b = Fin.castSucc e then (Real.sqrt (s e) : ℂ) else 0
      else
        if b = Fin.last d ∧ a = Fin.castSucc e then 1 else 0 := by
  by_cases ha : a = Fin.last d <;> simp [platypusChannel, ha]

@[simp]
theorem tensorTwo_iso_apply {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : StinespringChannel a b e) (b₁ b₂ : b) (e₁ e₂ : e) (a₁ a₂ : a) :
    N.tensorTwo.iso ((b₁, b₂), (e₁, e₂)) (a₁, a₂) = N.iso (b₁, e₁) a₁ * N.iso (b₂, e₂) a₂ := by
  rfl

/-- Predicate characterizing a platypus channel (`cor: platypus channel additivity`,
`main.tex:804-807`; Leditzky et al., IEEE Trans. Inf. Theory 69 (2023), Sec. V). -/
def IsPlatypusChannel {d : ℕ}
    (M : StinespringChannel (Fin (d + 1)) (Fin (d + 1)) (Fin d)) : Prop :=
  ∃ (s : Fin d → ℝ) (hs : IsPlatypusWeight s), M = platypusChannel s hs

/-- Definitional unfolding of `IsPlatypusChannel`. -/
theorem isPlatypusChannel_def {d : ℕ}
    (M : StinespringChannel (Fin (d + 1)) (Fin (d + 1)) (Fin d)) :
    IsPlatypusChannel M =
      ∃ (s : Fin d → ℝ) (hs : IsPlatypusWeight s), M = platypusChannel s hs := by
  rfl

@[simp]
theorem isPlatypusChannel_iff {d : ℕ}
    {M : StinespringChannel (Fin (d + 1)) (Fin (d + 1)) (Fin d)} :
    IsPlatypusChannel M ↔
      ∃ (s : Fin d → ℝ) (hs : IsPlatypusWeight s), M = platypusChannel s hs := by
  rfl

end QuantumDefs

end Papers.arxiv_2410_18254
