module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Mirjanić and Challenger Mishra, "Symbolic Approximations to Ricci-flat Metrics Via Extrinsic
Symmetries of Calabi-Yau Hypersurfaces", arXiv:2412.19778 (v1), https://arxiv.org/abs/2412.19778.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Complex.ProjectiveSpace
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fermat Calabi–Yau Hypersurfaces, Symmetry Graphs, and Rotational Factorization

Formalization of Sections 2–3 of Viktor Mirjanić and Challenger Mishra, *"Symbolic Approximations
to Ricci-flat Metrics Via Extrinsic Symmetries of Calabi-Yau Hypersurfaces"* (`arXiv:2412.19778v1`):

## Source correspondence (`arXiv:2412.19778v1`)

1. **Calabi–Yau hypersurface families** (`body.tex` §2.2, §4.2–4.3, §6): `fermatPoly`,
   `fermatAffinePoly`, `fermatHypersurface`, nonemptiness of the Fermat torus, K3, quintic, and
   sextic hypersurfaces, `IsPseudoOrigin`, `IsEquimodular`, `pseudoOrigin_isPseudoOrigin`,
   `mixed01Poly`, `dworkPoly` (`dworkPoly_gradNormSq`, `not_dworkPoly_gradNormSq_paper_formula`),
   and `cefaluQuarticPoly`.
2. **Symmetries, graphs, and invariant features** (`body.tex` §3.1–3.2): `toricUnitary`,
   `diagSingleUnitary`, `discreteToricUnitary`, `permUnitary`, `conjProjectiveDiffeomorph`,
   `k3SymmetryGraph` (`fig:k3_graph_sym`), `tianYauSymmetryGraph` (`fig:tian_graph_sym`),
   `spectralMatrix`, `projSpectralMatrix`, `projPowerSum` (including `not_projPowerSum_zero_eq_n`),
   and `modNetFeatures`.
3. **Rotational symmetry factorization** (`body.tex` §3, Proposition 3.1, `\label{prop:f_rot_sym}`):
   counterexamples `not_exists_factor_pow_of_pow_eq_one_zero`,
   `not_exists_factor_pow_of_pow_eq_one_two`, and `not_exists_factor_pow_of_pow_eq_one_four`, and
   the sharp characterization `exists_factor_pow_iff_of_isPrimitiveRoot` for primitive `n`-th
   roots of unity.

## Formalization notes

1. Proposition 3.1 (`body.tex:142-148`) omits `1 ≤ n` and the primitivity assumption on `ζ`
   (refuted by `not_exists_factor_pow_of_pow_eq_one_zero`,
   `not_exists_factor_pow_of_pow_eq_one_two`, and `not_exists_factor_pow_of_pow_eq_one_four`,
   repaired in `exists_factor_pow_iff_of_isPrimitiveRoot`).
2. Line `body.tex:190` prints `s₀ = n` instead of `s₀ = n + 1` in homogeneous coordinates
   `Z₀, …, Zₙ` (verified in `projPowerSum_zero` and `not_projPowerSum_zero_eq_n`).
3. The Dwork gradient formula (`body.tex:477-479`, `\label{sec:phi_dwork}`) prints `Z_j^2` inside
   the product and omits squaring each modulus (refuted by `not_dworkPoly_gradNormSq_paper_formula`,
   repaired in `dworkPoly_gradNormSq`).
-/

public section
noncomputable section

open Finset Function Matrix MvPolynomial Projectivization Set
open scoped ContDiff ComplexConjugate LinearAlgebra.Projectivization Manifold MatrixGroups

namespace Papers.arxiv_2412_19778

/-! ### Section 1: Fermat, 0–1 Mixed, Dwork, and Cefalù Hypersurfaces -/

/-- The homogeneous Fermat polynomial `∑ i : Fin (n + 1), X i ^ (n + 1)` in `ℂ[Z₀, ..., Zₙ]`. -/
@[expose] def fermatPoly (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i : Fin (n + 1), (MvPolynomial.X i) ^ (n + 1)

/-- Definitional unfolding of `fermatPoly`. -/
theorem fermatPoly_def (n : ℕ) :
    fermatPoly n = ∑ i : Fin (n + 1), (MvPolynomial.X i) ^ (n + 1) := rfl

@[simp, grind =]
theorem eval_fermatPoly (n : ℕ) (Z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval Z (fermatPoly n) = ∑ i : Fin (n + 1), Z i ^ (n + 1) := by
  simp [fermatPoly]

/-- `fermatPoly n` is homogeneous of degree `n + 1`. -/
theorem fermatPoly_isHomogeneous (n : ℕ) : (fermatPoly n).IsHomogeneous (n + 1) :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X_pow i (n + 1)

/-- The Fermat Calabi–Yau hypersurface in `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
@[expose] def fermatHypersurface (n : ℕ) : Set (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ fermatPoly n)

/-- Membership of `[Z]` in `fermatHypersurface n`. -/
theorem mem_fermatHypersurface_mk_iff {n : ℕ} (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0) :
    Projectivization.mk ℂ Z hZ ∈ fermatHypersurface n ↔ ∑ i : Fin (n + 1), Z i ^ (n + 1) = 0 := by
  rw [fermatHypersurface,
    TauCeti.complexProjectiveZeroLocus_mk_iff (fun _ : Unit ↦ fermatPoly_isHomogeneous n)]
  simp

/-- The dehomogenized Fermat polynomial `1 + ∑ i : Fin n, X i ^ (n + 1)` in the chart `Z₀ = 1`. -/
@[expose] def fermatAffinePoly (n : ℕ) : MvPolynomial (Fin n) ℂ :=
  1 + ∑ i : Fin n, (MvPolynomial.X i) ^ (n + 1)

/-- Dehomogenizing `fermatPoly n` at coordinate `0` yields `fermatAffinePoly n`. -/
theorem dehomogenize_zero_fermatPoly (n : ℕ) :
    TauCeti.dehomogenize (0 : Fin (n + 1)) (fermatPoly n) = fermatAffinePoly n := by
  rw [fermatPoly, map_sum, Fin.sum_univ_succ]; simp [fermatAffinePoly]

/-- Chart equation for `fermatHypersurface n` on the standard affine open `Z₀ ≠ 0`. -/
theorem mem_fermatHypersurface_affineChart_zero_iff (n : ℕ) {L : ℙ ℂ (Fin (n + 1) → ℂ)}
    (hL : L ∈ Projectivization.affineOpen (0 : Fin (n + 1))) :
    L ∈ fermatHypersurface n ↔
      1 + ∑ i : Fin n, (Projectivization.affineChart (0 : Fin (n + 1)) L i) ^ (n + 1) = 0 := by
  rw [fermatHypersurface,
    TauCeti.mem_complexProjectiveZeroLocus_iff_eval_affineChart
      (fun _ : Unit ↦ fermatPoly_isHomogeneous n) hL]
  simp [dehomogenize_zero_fermatPoly, fermatAffinePoly]

/-- The Fermat complex torus in `ℙ²` (`d = 1`, `n = 2`). -/
@[expose] def fermatTorusHypersurface : Set (ℙ ℂ (Fin 3 → ℂ)) := fermatHypersurface 2

/-- The Fermat K3 surface in `ℙ³` (`d = 2`, `n = 3`). -/
@[expose] def fermatK3Hypersurface : Set (ℙ ℂ (Fin 4 → ℂ)) := fermatHypersurface 3

/-- The Fermat quintic threefold in `ℙ⁴` (`d = 3`, `n = 4`). -/
@[expose] def fermatQuinticHypersurface : Set (ℙ ℂ (Fin 5 → ℂ)) := fermatHypersurface 4

/-- The Fermat sextic fourfold in `ℙ⁵` (`d = 4`, `n = 5`). -/
@[expose] def fermatSexticHypersurface : Set (ℙ ℂ (Fin 6 → ℂ)) := fermatHypersurface 5

/-- A point `p ∈ ℙ ℂ (Fin (n + 1) → ℂ)` is a pseudo-origin if it lies on `fermatHypersurface n`
and has at most two nonzero homogeneous coordinates. -/
@[expose] def IsPseudoOrigin {n : ℕ} (p : ℙ ℂ (Fin (n + 1) → ℂ)) : Prop :=
  p ∈ fermatHypersurface n ∧
    ∃ (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0), Projectivization.mk ℂ Z hZ = p ∧
      ∃ i j : Fin (n + 1), i ≠ j ∧ ∀ k : Fin (n + 1), k ≠ i → k ≠ j → Z k = 0

/-- A point `p ∈ ℙ ℂ (Fin (n + 1) → ℂ)` lies on the equimodular locus if it lies on
`fermatHypersurface n` and all of its homogeneous coordinates have equal modulus. -/
@[expose] def IsEquimodular {n : ℕ} (p : ℙ ℂ (Fin (n + 1) → ℂ)) : Prop :=
  p ∈ fermatHypersurface n ∧
    ∃ (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0), Projectivization.mk ℂ Z hZ = p ∧
      ∀ i j : Fin (n + 1), ‖Z i‖ = ‖Z j‖

/-- Explicit pseudo-origin vector `(1, exp(iπ / (n + 1)), 0, ..., 0)`. -/
def pseudoOriginVec (n : ℕ) : Fin (n + 1) → ℂ :=
  fun k ↦ if k.val = 0 then 1 else if k.val = 1 then Complex.exp (Complex.I * Real.pi / (n + 1))
    else 0

private lemma pseudoOriginVec_ne_zero (n : ℕ) : pseudoOriginVec n ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp [pseudoOriginVec] at h0

private lemma sum_pseudoOriginVec_pow (n : ℕ) (hn : 1 ≤ n) :
    ∑ i : Fin (n + 1), (pseudoOriginVec n i) ^ (n + 1) = 0 := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 1) := ⟨1, by omega⟩
  rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin (n + 1))))]
  · rw [Finset.sum_pair (fun h ↦ absurd (congrArg Fin.val h) (by norm_num))]
    have hv0 : pseudoOriginVec n i0 = 1 := by simp [pseudoOriginVec, i0]
    have hv1 : pseudoOriginVec n i1 = Complex.exp (Complex.I * Real.pi / (n + 1)) := by
      simp [pseudoOriginVec, i1]
    rw [hv0, hv1, one_pow, ← Complex.exp_nat_mul]
    have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((n + 1 : ℕ) : ℂ) * (Complex.I * Real.pi / (n + 1)) = Real.pi * Complex.I := by
      push_cast; field_simp [hn0]
    rw [hmul, Complex.exp_pi_mul_I]; ring
  · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    dsimp only [pseudoOriginVec]
    split_ifs with h0 h1
    · exact absurd (Fin.ext h0) hk.1
    · exact absurd (Fin.ext h1) hk.2
    · exact zero_pow (Nat.succ_ne_zero n)

/-- Explicit pseudo-origin point on `fermatHypersurface n`. -/
def pseudoOrigin (n : ℕ) : ℙ ℂ (Fin (n + 1) → ℂ) :=
  Projectivization.mk ℂ (pseudoOriginVec n) (pseudoOriginVec_ne_zero n)

/-- For `1 ≤ n`, `pseudoOrigin n` lies on `fermatHypersurface n` and satisfies `IsPseudoOrigin`. -/
theorem pseudoOrigin_isPseudoOrigin (n : ℕ) (hn : 1 ≤ n) : IsPseudoOrigin (pseudoOrigin n) := by
  refine ⟨(mem_fermatHypersurface_mk_iff _ _).mpr (sum_pseudoOriginVec_pow n hn),
    pseudoOriginVec n, pseudoOriginVec_ne_zero n, rfl,
    ⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ absurd (congrArg Fin.val h) (by norm_num), ?_⟩
  intro k hk0 hk1; dsimp only [pseudoOriginVec]
  split_ifs with h0 h1
  · exact absurd (Fin.ext h0) hk0
  · exact absurd (Fin.ext h1) hk1
  · rfl

/-- Every Fermat hypersurface `fermatHypersurface n` with `1 ≤ n` is nonempty. -/
theorem fermatHypersurface_nonempty (n : ℕ) (hn : 1 ≤ n) : (fermatHypersurface n).Nonempty :=
  ⟨pseudoOrigin n, (pseudoOrigin_isPseudoOrigin n hn).1⟩

/-- The Fermat complex torus hypersurface in `ℙ²` is nonempty. -/
theorem fermatTorusHypersurface_nonempty : fermatTorusHypersurface.Nonempty :=
  fermatHypersurface_nonempty 2 (by omega)

/-- The Fermat K3 surface in `ℙ³` is nonempty. -/
theorem fermatK3Hypersurface_nonempty : fermatK3Hypersurface.Nonempty :=
  fermatHypersurface_nonempty 3 (by omega)

/-- The Fermat quintic threefold in `ℙ⁴` is nonempty. -/
theorem fermatQuinticHypersurface_nonempty : fermatQuinticHypersurface.Nonempty :=
  fermatHypersurface_nonempty 4 (by omega)

/-- The Fermat sextic fourfold in `ℙ⁵` is nonempty. -/
theorem fermatSexticHypersurface_nonempty : fermatSexticHypersurface.Nonempty :=
  fermatHypersurface_nonempty 5 (by omega)

/-- The $0$–$1$ mixed defining polynomial `∑ i, X i ^ (n + 1) - (n + 1) * ψ * X 0 ^ n * X 1`. -/
@[expose] def mixed01Poly (n : ℕ) (ψ : ℂ) : MvPolynomial (Fin (n + 1)) ℂ :=
  fermatPoly n - MvPolynomial.C ((n + 1 : ℂ) * ψ) *
    ((MvPolynomial.X (0 : Fin (n + 1))) ^ n * MvPolynomial.X (1 : Fin (n + 1)))

/-- Definitional unfolding of `mixed01Poly`. -/
theorem mixed01Poly_def (n : ℕ) (ψ : ℂ) :
    mixed01Poly n ψ =
      fermatPoly n - MvPolynomial.C ((n + 1 : ℂ) * ψ) *
        ((MvPolynomial.X (0 : Fin (n + 1))) ^ n * MvPolynomial.X (1 : Fin (n + 1))) := rfl

/-- `mixed01Poly n ψ` is homogeneous of degree `n + 1`. -/
theorem mixed01Poly_isHomogeneous (n : ℕ) (ψ : ℂ) : (mixed01Poly n ψ).IsHomogeneous (n + 1) := by
  refine (fermatPoly_isHomogeneous n).sub (MvPolynomial.IsHomogeneous.C_mul ?_ _)
  simpa using (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin (n + 1)) n).mul
    (MvPolynomial.isHomogeneous_X (R := ℂ) (1 : Fin (n + 1)))

/-- The $0$–$1$ mixed Calabi–Yau hypersurface in `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
@[expose] def mixed01Hypersurface (n : ℕ) (ψ : ℂ) : Set (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ mixed01Poly n ψ)

/-- The Dwork family polynomial `∑ i, X i ^ (n + 1) - (n + 1) * ψ * ∏ i, X i`. -/
@[expose] def dworkPoly (n : ℕ) (ψ : ℂ) : MvPolynomial (Fin (n + 1)) ℂ :=
  fermatPoly n - MvPolynomial.C ((n + 1 : ℂ) * ψ) * ∏ i : Fin (n + 1), MvPolynomial.X i

/-- `dworkPoly n ψ` is homogeneous of degree `n + 1`. -/
theorem dworkPoly_isHomogeneous (n : ℕ) (ψ : ℂ) : (dworkPoly n ψ).IsHomogeneous (n + 1) := by
  refine (fermatPoly_isHomogeneous n).sub (MvPolynomial.IsHomogeneous.C_mul ?_ _)
  have hprod : ∀ s : Finset (Fin (n + 1)),
      (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ)).IsHomogeneous s.card := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.isHomogeneous_one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm s.card 1]
      exact (MvPolynomial.isHomogeneous_X (R := ℂ) a).mul ih
  simpa using hprod Finset.univ

/-- The Dwork Calabi–Yau hypersurface in `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
@[expose] def dworkHypersurface (n : ℕ) (ψ : ℂ) : Set (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ dworkPoly n ψ)

/-- The Cefalù quartic polynomial `∑ i : Fin 4, X i ^ 4 - (λ / 3) * (∑ i : Fin 4, X i ^ 2) ^ 2`. -/
@[expose] def cefaluQuarticPoly (lam : ℂ) : MvPolynomial (Fin 4) ℂ :=
  fermatPoly 3 - MvPolynomial.C (lam / 3) * (∑ i : Fin 4, (MvPolynomial.X i) ^ 2) ^ 2

/-- `cefaluQuarticPoly lam` is homogeneous of degree `4`. -/
theorem cefaluQuarticPoly_isHomogeneous (lam : ℂ) : (cefaluQuarticPoly lam).IsHomogeneous 4 := by
  refine (fermatPoly_isHomogeneous 3).sub (MvPolynomial.IsHomogeneous.C_mul ?_ _)
  have hq : (∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) ℂ) ^ 2).IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X_pow i 2
  simpa [pow_two] using hq.mul hq

private lemma pderiv_fermatPoly {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial.pderiv i (fermatPoly n) = MvPolynomial.C (n + 1 : ℂ) * (MvPolynomial.X i) ^ n := by
  classical
  rw [fermatPoly, map_sum, Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]; simp
  · intro k _ hk
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hk]; simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma pderiv_prod_X {n : ℕ} (s : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    MvPolynomial.pderiv i (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℂ)) =
      if i ∈ s then ∏ j ∈ s.erase i, MvPolynomial.X j else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · have hne : a ≠ i := Ne.symm hia
      simp only [Pi.single_eq_of_ne hne, zero_mul, zero_add, Finset.mem_insert, hia, false_or]
      split_ifs with his
      · rw [Finset.erase_insert_of_ne hne,
          Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
      · simp

/-- Exact squared Euclidean norm of the gradient of the Dwork polynomial:
`∑ i, ‖∂ᵢ Q_n(Z)‖² = (n + 1)² ∑ i, ‖Zᵢ^n - ψ ∏_{j ≠ i} Zⱼ‖²`. -/
theorem dworkPoly_gradNormSq (n : ℕ) (ψ : ℂ) (Z : Fin (n + 1) → ℂ) :
    ∑ i : Fin (n + 1), ‖MvPolynomial.eval Z (MvPolynomial.pderiv i (dworkPoly n ψ))‖ ^ 2 =
      ((n + 1 : ℝ) ^ 2) *
        ∑ i : Fin (n + 1), ‖Z i ^ n - ψ * ∏ j ∈ Finset.univ.erase i, Z j‖ ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : MvPolynomial.pderiv i (dworkPoly n ψ) = MvPolynomial.C (n + 1 : ℂ) *
      ((MvPolynomial.X i) ^ n -
        MvPolynomial.C ψ * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j) := by
    rw [dworkPoly, map_sub, pderiv_fermatPoly, MvPolynomial.pderiv_C_mul, pderiv_prod_X]
    simp only [Finset.mem_univ, ↓reduceIte, map_add, map_mul, map_natCast, map_one]; ring
  rw [hp, map_mul, MvPolynomial.eval_C, norm_mul, mul_pow]
  have hnorm : ‖(n + 1 : ℂ)‖ ^ 2 = (n + 1 : ℝ) ^ 2 := by
    have hcast : (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm]; simp

/-- Counterexample refuting the printed Dwork gradient norm formula
`(n + 1)² ∑ᵢ |Zᵢ^n - ψ ∏_{j ≠ i} Zⱼ²|` on the Dwork hypersurface itself at `n = 2`, `ψ = 5 / 3`,
`Z = ![2, 1, 1]` (`Q₂(Z) = 0`, while the true squared norm is `147` and the printed formula gives
`123`). -/
theorem not_dworkPoly_gradNormSq_paper_formula :
    ∃ (n : ℕ) (ψ : ℂ) (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0),
      Projectivization.mk ℂ Z hZ ∈ dworkHypersurface n ψ ∧
      ∑ i : Fin (n + 1), ‖MvPolynomial.eval Z (MvPolynomial.pderiv i (dworkPoly n ψ))‖ ^ 2 ≠
        ((n + 1 : ℝ) ^ 2) *
          ∑ i : Fin (n + 1), ‖Z i ^ n - ψ * ∏ j ∈ Finset.univ.erase i, Z j ^ 2‖ := by
  have hZ : (![(2 : ℂ), 1, 1] : Fin 3 → ℂ) ≠ 0 := by
    intro h; have h0 := congrFun h 0; simp at h0
  refine ⟨2, (5 / 3 : ℂ), ![2, 1, 1], hZ, ?_, ?_⟩
  · rw [dworkHypersurface,
      TauCeti.complexProjectiveZeroLocus_mk_iff (fun _ : Unit ↦ dworkPoly_isHomogeneous 2 (5 / 3))]
    intro _
    simp only [dworkPoly, map_sub, eval_fermatPoly, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Nat.reduceAdd, Fin.sum_univ_three, Fin.prod_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num
  · rw [dworkPoly_gradNormSq]
    simp only [Nat.reduceAdd, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [he0, he1, he2]
    simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h1 : ‖(2 : ℂ) ^ 2 - (5 / 3 : ℂ) * (1 * 1)‖ = 7 / 3 := by
      have : (2 : ℂ) ^ 2 - (5 / 3 : ℂ) * (1 * 1) = ((7 / 3 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h2 : ‖(1 : ℂ) ^ 2 - (5 / 3 : ℂ) * (2 * 1)‖ = 7 / 3 := by
      have : (1 : ℂ) ^ 2 - (5 / 3 : ℂ) * (2 * 1) = ((-(7 / 3) : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]; norm_num
    have h3 : ‖(2 : ℂ) ^ 2 - (5 / 3 : ℂ) * (1 ^ 2 * 1 ^ 2)‖ = 7 / 3 := by
      have : (2 : ℂ) ^ 2 - (5 / 3 : ℂ) * (1 ^ 2 * 1 ^ 2) = ((7 / 3 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h4 : ‖(1 : ℂ) ^ 2 - (5 / 3 : ℂ) * (2 ^ 2 * 1 ^ 2)‖ = 17 / 3 := by
      have : (1 : ℂ) ^ 2 - (5 / 3 : ℂ) * (2 ^ 2 * 1 ^ 2) = ((-(17 / 3) : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]; norm_num
    rw [h1, h2, h3, h4]
    norm_num

/-! ### Section 2: Symmetries, Graphs, Spectral Features, and Power Sums -/

private lemma diagonal_exp_mem_unitary {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) ∈
      Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    rw [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add]
    have hzero : Complex.I * (θ i : ℂ) + (-Complex.I) * (θ i : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  · rfl

/-- Diagonal phase unitary operator `diag(exp(iθ₀), ..., exp(iθₙ)) ∈ U(n + 1)`. -/
def toricUnitary {n : ℕ} (θ : Fin (n + 1) → ℝ) : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))), diagonal_exp_mem_unitary θ⟩

@[simp, grind =]
theorem toricUnitary_mulVec {n : ℕ} (θ : Fin (n + 1) → ℝ) (Z : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((toricUnitary θ).1 *ᵥ Z) i = Complex.exp (Complex.I * (θ i : ℂ)) * Z i := by
  simp [toricUnitary, Matrix.mulVec_diagonal]

/-- Single-coordinate `U(1)` phase unitary operator acting on coordinate `i` by `exp(iθ)`. -/
@[expose] def diagSingleUnitary {n : ℕ} (i : Fin (n + 1)) (θ : ℝ) :
    Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  toricUnitary (Pi.single i θ)

/-- Definitional unfolding of `diagSingleUnitary`. -/
theorem diagSingleUnitary_def {n : ℕ} (i : Fin (n + 1)) (θ : ℝ) :
    diagSingleUnitary i θ = toricUnitary (Pi.single i θ) := rfl

/-- Action of `diagSingleUnitary i θ` on `Z` multiplies coordinate `i` by `exp(iθ)`. -/
theorem diagSingleUnitary_mulVec {n : ℕ} (i : Fin (n + 1)) (θ : ℝ) (Z : Fin (n + 1) → ℂ) :
    (diagSingleUnitary i θ).1 *ᵥ Z = Function.update Z i (Complex.exp (Complex.I * θ) * Z i) := by
  ext j; rw [diagSingleUnitary, toricUnitary_mulVec]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Discrete toric symmetry operator `Zⱼ ↦ exp(2πi kⱼ / (n + 1)) Zⱼ` for `kⱼ ∈ ZMod (n + 1)`. -/
@[expose] def discreteToricUnitary {n : ℕ} (k : Fin (n + 1) → ZMod (n + 1)) :
    Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  toricUnitary fun j ↦ 2 * Real.pi * ((k j).val : ℝ) / (n + 1 : ℝ)

/-- Definitional unfolding of `discreteToricUnitary`. -/
theorem discreteToricUnitary_def {n : ℕ} (k : Fin (n + 1) → ZMod (n + 1)) :
    discreteToricUnitary k =
      toricUnitary fun j ↦ 2 * Real.pi * ((k j).val : ℝ) / (n + 1 : ℝ) := rfl

/-- Coordinate permutation unitary matrix `P_σ ∈ U(n + 1)`. -/
@[expose] def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  Matrix.permutationUnitary σ

@[simp, grind =]
theorem permUnitary_mulVec {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (Z : Fin (n + 1) → ℂ) :
    (permUnitary σ).1 *ᵥ Z = Z ∘ σ.symm := by
  simp [permUnitary, Matrix.permMatrix_mulVec]

private def conjPiSemilinear (n : ℕ) :
    (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) where
  toFun := star
  map_add' := star_add
  map_smul' c v := by ext i; simp [star_mul']

private lemma conjPiSemilinear_injective (n : ℕ) : Function.Injective (conjPiSemilinear n) :=
  fun _ _ h ↦ star_injective h

private lemma contMDiff_conjProjectiveFun (n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (Projectivization.map (conjPiSemilinear n) (conjPiSemilinear_injective n)) := by
  intro x; obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen x
  have hchart : ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (Projectivization.affineChart i) (Projectivization.affineOpen (K := ℂ) i) := by
    simpa using (Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) i ∞).restrictScalars ℝ
  have hsymm : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (Projectivization.affineChart (K := ℂ) i).symm := by
    simpa using (Projectivization.contMDiff_affineChart_symm (𝕜 := ℂ) i ∞).restrictScalars ℝ
  have hstar : ContDiff ℝ ∞ (star : (Fin n → ℂ) → (Fin n → ℂ)) :=
    contDiff_pi.2 fun j ↦ Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℂ) j)
  refine (((hsymm.comp hstar.contMDiff).comp_contMDiffOn hchart).congr fun y hy ↦ ?_)
    |>.contMDiffAt ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
  obtain ⟨z, rfl⟩ : ∃ z, (Projectivization.affineChart (K := ℂ) i).symm z = y :=
    ⟨_, (Projectivization.affineChart i).left_inv (by simpa using hy)⟩
  rw [Function.comp_apply, Function.comp_apply,
    (Projectivization.affineChart i).right_inv (by simp),
    Projectivization.affineChart_symm_apply, Projectivization.map_mk,
    Projectivization.affineChart_symm_apply]
  congr 1; ext l; refine Fin.succAboveCases i ?_ (fun j ↦ ?_) l <;> simp [conjPiSemilinear]

/-- Complex conjugation `[Z] ↦ [star Z]` as a smooth real diffeomorphism of `ℙⁿ`. -/
def conjProjectiveDiffeomorph (n : ℕ) :
    ℙ ℂ (Fin (n + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ) where
  toFun := Projectivization.map (conjPiSemilinear n) (conjPiSemilinear_injective n)
  invFun := Projectivization.map (conjPiSemilinear n) (conjPiSemilinear_injective n)
  left_inv p := by
    induction p using Projectivization.ind with | h Z hZ =>
      rw [Projectivization.map_mk, Projectivization.map_mk]; simp [conjPiSemilinear]
  right_inv p := by
    induction p using Projectivization.ind with | h Z hZ =>
      rw [Projectivization.map_mk, Projectivization.map_mk]; simp [conjPiSemilinear]
  contMDiff_toFun := contMDiff_conjProjectiveFun n
  contMDiff_invFun := contMDiff_conjProjectiveFun n

@[simp, grind =]
theorem conjProjectiveDiffeomorph_mk {n : ℕ} (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0) :
    conjProjectiveDiffeomorph n (Projectivization.mk ℂ Z hZ) =
      Projectivization.mk ℂ (star Z) (star_ne_zero.mpr hZ) :=
  Projectivization.map_mk (conjPiSemilinear n) (conjPiSemilinear_injective n) Z hZ

/-- `discreteToricUnitary k` leaves `fermatPoly n` invariant. -/
theorem discreteToricUnitary_eval_fermatPoly {n : ℕ} (k : Fin (n + 1) → ZMod (n + 1))
    (Z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval ((discreteToricUnitary k).1 *ᵥ Z) (fermatPoly n) =
      MvPolynomial.eval Z (fermatPoly n) := by
  simp only [eval_fermatPoly, discreteToricUnitary, toricUnitary_mulVec, mul_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_nat_mul]
  have harg : ((n + 1 : ℕ) : ℂ) *
      (Complex.I * ((2 * Real.pi * ((k j).val : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ)) =
      ((k j).val : ℕ) * (2 * Real.pi * Complex.I) := by
    have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn0]
  rw [harg, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

/-- `discreteToricUnitary k` preserves `fermatHypersurface n`. -/
theorem discreteToricUnitary_mapsTo_fermatHypersurface {n : ℕ} (k : Fin (n + 1) → ZMod (n + 1))
    {p : ℙ ℂ (Fin (n + 1) → ℂ)} (hp : p ∈ fermatHypersurface n) :
    TauCeti.unitaryBiholomorph n (discreteToricUnitary k) p ∈ fermatHypersurface n := by
  induction p using Projectivization.ind with | h Z hZ =>
    rw [TauCeti.unitaryBiholomorph_mk, mem_fermatHypersurface_mk_iff]
    rw [mem_fermatHypersurface_mk_iff] at hp
    rw [← eval_fermatPoly, discreteToricUnitary_eval_fermatPoly, eval_fermatPoly, hp]

/-- Constant-phase `toricUnitary` preserves `fermatHypersurface n`. -/
theorem toricUnitary_const_mapsTo_fermatHypersurface {n : ℕ} (θ : ℝ)
    {p : ℙ ℂ (Fin (n + 1) → ℂ)} (hp : p ∈ fermatHypersurface n) :
    TauCeti.unitaryBiholomorph n (toricUnitary fun _ ↦ θ) p ∈ fermatHypersurface n := by
  induction p using Projectivization.ind with | h Z hZ =>
    rw [TauCeti.unitaryBiholomorph_mk, mem_fermatHypersurface_mk_iff]
    rw [mem_fermatHypersurface_mk_iff] at hp
    simp only [toricUnitary_mulVec, mul_pow, ← Finset.mul_sum, hp, mul_zero]

/-- `permUnitary σ` leaves `fermatPoly n` invariant. -/
theorem permUnitary_eval_fermatPoly {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (Z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval ((permUnitary σ).1 *ᵥ Z) (fermatPoly n) =
      MvPolynomial.eval Z (fermatPoly n) := by
  simp only [eval_fermatPoly, permUnitary_mulVec, Function.comp_apply]
  exact Equiv.sum_comp σ.symm (fun i ↦ Z i ^ (n + 1))

/-- `permUnitary σ` preserves `fermatHypersurface n`. -/
theorem permUnitary_mapsTo_fermatHypersurface {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    {p : ℙ ℂ (Fin (n + 1) → ℂ)} (hp : p ∈ fermatHypersurface n) :
    TauCeti.unitaryBiholomorph n (permUnitary σ) p ∈ fermatHypersurface n := by
  induction p using Projectivization.ind with | h Z hZ =>
    rw [TauCeti.unitaryBiholomorph_mk, mem_fermatHypersurface_mk_iff]
    rw [mem_fermatHypersurface_mk_iff] at hp
    rw [← eval_fermatPoly, permUnitary_eval_fermatPoly, eval_fermatPoly, hp]

/-- `conjProjectiveDiffeomorph n` preserves `fermatHypersurface n`. -/
theorem conjProjectiveDiffeomorph_mapsTo_fermatHypersurface {n : ℕ}
    {p : ℙ ℂ (Fin (n + 1) → ℂ)} (hp : p ∈ fermatHypersurface n) :
    conjProjectiveDiffeomorph n p ∈ fermatHypersurface n := by
  induction p using Projectivization.ind with | h Z hZ =>
    rw [conjProjectiveDiffeomorph_mk, mem_fermatHypersurface_mk_iff]
    rw [mem_fermatHypersurface_mk_iff] at hp
    have hconj : ∑ i : Fin (n + 1), (star Z i) ^ (n + 1) =
        star (∑ i : Fin (n + 1), Z i ^ (n + 1)) := by simp
    rw [hconj, hp, star_zero]

/-- The K3 permutation symmetry graph `K₄` on `Fin 4`. -/
@[expose] def k3SymmetryGraph : SimpleGraph (Fin 4) := ⊤

/-- Every `σ ∈ S₄` is an automorphism of `k3SymmetryGraph` and preserves `fermatPoly 3`. -/
theorem k3SymmetryGraph_perm_iso (σ : Equiv.Perm (Fin 4)) :
    (∃ e : k3SymmetryGraph ≃g k3SymmetryGraph, e.toEquiv = σ) ∧
      (∀ Z : Fin 4 → ℂ,
        MvPolynomial.eval ((permUnitary σ).1 *ᵥ Z) (fermatPoly 3) =
          MvPolynomial.eval Z (fermatPoly 3)) :=
  ⟨⟨{ toEquiv := σ, map_rel_iff' := σ.injective.ne_iff }, rfl⟩,
    permUnitary_eval_fermatPoly σ⟩

/-- The three defining polynomials of the Tian–Yau manifold in `ℙ³ × ℙ³`. -/
def tianYauPolynomials : Fin 3 → MvPolynomial (Fin 8) ℂ
  | 0 => ∑ i : Fin 4, (MvPolynomial.X (i.castAdd 4)) ^ 3
  | 1 => ∑ i : Fin 4, (MvPolynomial.X (i.natAdd 4)) ^ 3
  | 2 => ∑ i : Fin 4, MvPolynomial.X (i.castAdd 4) * MvPolynomial.X (i.natAdd 4)

private lemma eval_tianYauPolynomials (Z W : Fin 4 → ℂ) :
    MvPolynomial.eval (Fin.append Z W) (tianYauPolynomials 0) = ∑ i : Fin 4, Z i ^ 3 ∧
    MvPolynomial.eval (Fin.append Z W) (tianYauPolynomials 1) = ∑ i : Fin 4, W i ^ 3 ∧
    MvPolynomial.eval (Fin.append Z W) (tianYauPolynomials 2) = ∑ i : Fin 4, Z i * W i := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [tianYauPolynomials, map_sum, map_pow, MvPolynomial.eval_X, Fin.append_left]
  · simp only [tianYauPolynomials, map_sum, map_pow, MvPolynomial.eval_X, Fin.append_right]
  · simp only [tianYauPolynomials, map_sum, map_mul, MvPolynomial.eval_X,
      Fin.append_left, Fin.append_right]

/-- The Tian–Yau biprojective zero locus in `ℙ ℂ (Fin 4 → ℂ) × ℙ ℂ (Fin 4 → ℂ)`. -/
def tianYauBiProjectiveZeroLocus : Set (ℙ ℂ (Fin 4 → ℂ) × ℙ ℂ (Fin 4 → ℂ)) :=
  {pq | ∀ k : Fin 3, ∀ Z ∈ pq.1.submodule, ∀ W ∈ pq.2.submodule,
    MvPolynomial.eval (Fin.append Z W) (tianYauPolynomials k) = 0}

/-- Membership of `([Z], [W])` in `tianYauBiProjectiveZeroLocus`. -/
theorem mem_tianYauBiProjectiveZeroLocus_mk_iff (Z W : Fin 4 → ℂ) (hZ : Z ≠ 0) (hW : W ≠ 0) :
    (Projectivization.mk ℂ Z hZ, Projectivization.mk ℂ W hW) ∈ tianYauBiProjectiveZeroLocus ↔
      (∑ i : Fin 4, Z i ^ 3 = 0) ∧ (∑ i : Fin 4, W i ^ 3 = 0) ∧ (∑ i : Fin 4, Z i * W i = 0) := by
  simp only [tianYauBiProjectiveZeroLocus, Set.mem_ofPred_eq, Projectivization.submodule_mk,
    Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h; refine ⟨?_, ?_, ?_⟩
    · have h0 := h 0 1 1; rw [(eval_tianYauPolynomials _ _).1] at h0; simpa using h0
    · have h1 := h 1 1 1; rw [(eval_tianYauPolynomials _ _).2.1] at h1; simpa using h1
    · have h2 := h 2 1 1; rw [(eval_tianYauPolynomials _ _).2.2] at h2; simpa using h2
  · rintro ⟨h0, h1, h2⟩ k c d; fin_cases k
    · change MvPolynomial.eval (Fin.append (c • Z) (d • W)) (tianYauPolynomials 0) = 0
      rw [(eval_tianYauPolynomials _ _).1]
      simp [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, h0]
    · change MvPolynomial.eval (Fin.append (c • Z) (d • W)) (tianYauPolynomials 1) = 0
      rw [(eval_tianYauPolynomials _ _).2.1]
      simp [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, h1]
    · change MvPolynomial.eval (Fin.append (c • Z) (d • W)) (tianYauPolynomials 2) = 0
      rw [(eval_tianYauPolynomials _ _).2.2]
      have hmul : ∑ i : Fin 4, (c • Z) i * (d • W) i = (c * d) * ∑ i : Fin 4, Z i * W i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hmul, h2, mul_zero]

/-- Coordinate reindexing `Fin 4 × Fin 2 ≃ Fin 8` for the two `ℙ³` factors of Tian–Yau. -/
@[expose] def tianYauIdxEquiv : Fin 4 × Fin 2 ≃ Fin 8 where
  toFun p := if p.2 = 0 then p.1.castAdd 4 else p.1.natAdd 4
  invFun u := if h : u.val < 4 then (⟨u.val, h⟩, 0) else (⟨u.val - 4, by omega⟩, 1)
  left_inv p := by rcases p with ⟨i, b⟩; fin_cases b <;> ext <;> simp
  right_inv u := by ext; by_cases h : u.val < 4 <;> simp [h]; omega

/-- The Tian–Yau coordinate symmetry graph `K₄ □ K₂` on `Fin 8`. -/
@[expose] def tianYauSymmetryGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    let p := tianYauIdxEquiv.symm u
    let q := tianYauIdxEquiv.symm v
    (p.2 = q.2 ∧ p.1 ≠ q.1) ∨ (p.2 ≠ q.2 ∧ p.1 = q.1)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1.1.symm, h1.2.symm⟩)
    (fun h2 ↦ Or.inr ⟨h2.1.symm, h2.2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2 rfl) (fun h2 ↦ h2.1 rfl)⟩

/-- Adjacency characterization for `tianYauSymmetryGraph`. -/
@[simp]
theorem tianYauSymmetryGraph_adj (u v : Fin 8) :
    tianYauSymmetryGraph.Adj u v ↔
      let p := tianYauIdxEquiv.symm u
      let q := tianYauIdxEquiv.symm v
      (p.2 = q.2 ∧ p.1 ≠ q.1) ∨ (p.2 ≠ q.2 ∧ p.1 = q.1) :=
  Iff.rfl

/-- Action of `S₄ × S₂` on the two projective factors of `ℙ³ × ℙ³`. -/
def tianYauProjAction (g : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2))
    (pq : ℙ ℂ (Fin 4 → ℂ) × ℙ ℂ (Fin 4 → ℂ)) : ℙ ℂ (Fin 4 → ℂ) × ℙ ℂ (Fin 4 → ℂ) :=
  let p' := TauCeti.unitaryBiholomorph 3 (permUnitary g.1) pq.1
  let q' := TauCeti.unitaryBiholomorph 3 (permUnitary g.1) pq.2
  if g.2 0 = 0 then (p', q') else (q', p')

/-- Every element of `S₄ × S₂` induces a graph automorphism of `tianYauSymmetryGraph` and
preserves `tianYauBiProjectiveZeroLocus`. -/
theorem tianYauSymmetryGraph_perm_iso (g : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2)) :
    (∃ e : tianYauSymmetryGraph ≃g tianYauSymmetryGraph,
      e.toEquiv = (tianYauIdxEquiv.symm.trans (Equiv.prodCongr g.1 g.2)).trans tianYauIdxEquiv) ∧
    (∀ pq : ℙ ℂ (Fin 4 → ℂ) × ℙ ℂ (Fin 4 → ℂ),
      pq ∈ tianYauBiProjectiveZeroLocus ↔
        tianYauProjAction g pq ∈ tianYauBiProjectiveZeroLocus) := by
  let e : Fin 8 ≃ Fin 8 :=
    (tianYauIdxEquiv.symm.trans (Equiv.prodCongr g.1 g.2)).trans tianYauIdxEquiv
  refine ⟨⟨{ toEquiv := e, map_rel_iff' := by simp [e, tianYauSymmetryGraph_adj] }, rfl⟩,
    fun pq ↦ ?_⟩
  rcases pq with ⟨p, q⟩
  induction p using Projectivization.ind with | h Z hZ =>
  induction q using Projectivization.ind with | h W hW =>
  dsimp only [tianYauProjAction]
  rw [TauCeti.unitaryBiholomorph_mk, TauCeti.unitaryBiholomorph_mk]
  have hsZ : ∑ i : Fin 4, ((permUnitary g.1).1 *ᵥ Z) i ^ 3 = ∑ i : Fin 4, Z i ^ 3 := by
    simp only [permUnitary_mulVec, Function.comp_apply]
    exact Equiv.sum_comp g.1.symm (fun i ↦ Z i ^ 3)
  have hsW : ∑ i : Fin 4, ((permUnitary g.1).1 *ᵥ W) i ^ 3 = ∑ i : Fin 4, W i ^ 3 := by
    simp only [permUnitary_mulVec, Function.comp_apply]
    exact Equiv.sum_comp g.1.symm (fun i ↦ W i ^ 3)
  have hsZW : ∑ i : Fin 4, ((permUnitary g.1).1 *ᵥ Z) i * ((permUnitary g.1).1 *ᵥ W) i =
      ∑ i : Fin 4, Z i * W i := by
    simp only [permUnitary_mulVec, Function.comp_apply]
    exact Equiv.sum_comp g.1.symm (fun i ↦ Z i * W i)
  have hsWZ : ∑ i : Fin 4, ((permUnitary g.1).1 *ᵥ W) i * ((permUnitary g.1).1 *ᵥ Z) i =
      ∑ i : Fin 4, Z i * W i := by
    calc ∑ i : Fin 4, ((permUnitary g.1).1 *ᵥ W) i * ((permUnitary g.1).1 *ᵥ Z) i
        = ∑ i : Fin 4, ((permUnitary g.1).1 *ᵥ Z) i * ((permUnitary g.1).1 *ᵥ W) i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = ∑ i : Fin 4, Z i * W i := hsZW
  split_ifs
  · rw [mem_tianYauBiProjectiveZeroLocus_mk_iff, mem_tianYauBiProjectiveZeroLocus_mk_iff,
      hsZ, hsW, hsZW]
  · rw [mem_tianYauBiProjectiveZeroLocus_mk_iff, mem_tianYauBiProjectiveZeroLocus_mk_iff,
      hsZ, hsW, hsWZ]
    tauto

/-- Spectral matrix `Aᵢⱼ(Z) = Zᵢ Z̄ⱼ / ‖Z‖²` on homogeneous vectors. -/
def spectralMatrix {n : ℕ} (Z : Fin (n + 1) → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  TauCeti.rankOneHermitianProjector Z

/-- Projective spectral matrix `A(p)` on `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
def projSpectralMatrix (n : ℕ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Projectivization.hermitianProjector p

@[simp, grind =]
theorem projSpectralMatrix_mk {n : ℕ} (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0) :
    projSpectralMatrix n (Projectivization.mk ℂ Z hZ) = spectralMatrix Z :=
  Projectivization.hermitianProjector_mk Z hZ

private lemma star_dotProduct_self_eq_sum_norm_sq {n : ℕ} (Z : Fin (n + 1) → ℂ) :
    star Z ⬝ᵥ Z = ((∑ i : Fin (n + 1), ‖Z i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_sum]

/-- Entrywise formula for `spectralMatrix`. -/
theorem spectralMatrix_apply {n : ℕ} (Z : Fin (n + 1) → ℂ) (i j : Fin (n + 1)) :
    spectralMatrix Z i j = Z i * star (Z j) / ((∑ k : Fin (n + 1), ‖Z k‖ ^ 2 : ℝ) : ℂ) := by
  rw [spectralMatrix, TauCeti.rankOneHermitianProjector_apply, star_dotProduct_self_eq_sum_norm_sq]

/-- Normalized power sum symmetric forms `s_k([Z]) = (∑ᵢ |Zᵢ|^{2k}) / (∑ᵢ |Zᵢ|²)^k`. -/
def projPowerSum (n k : ℕ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) : ℝ :=
  ∑ i : Fin (n + 1), ((projSpectralMatrix n p i i).re) ^ k

private lemma sum_norm_sq_pos {n : ℕ} {Z : Fin (n + 1) → ℂ} (hZ : Z ≠ 0) :
    0 < ∑ i : Fin (n + 1), ‖Z i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hZ; dsimp at hi
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg ‖Z j‖)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

/-- Evaluation of `projPowerSum n k` on `[Z]`. -/
theorem projPowerSum_mk {n k : ℕ} (Z : Fin (n + 1) → ℂ) (hZ : Z ≠ 0) :
    projPowerSum n k (Projectivization.mk ℂ Z hZ) =
      (∑ i : Fin (n + 1), ‖Z i‖ ^ (2 * k)) / (∑ i : Fin (n + 1), ‖Z i‖ ^ 2) ^ k := by
  simp only [projPowerSum, projSpectralMatrix_mk, spectralMatrix_apply,
    RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre (i : Fin (n + 1)) :
      (((‖Z i‖ ^ 2 : ℝ) : ℂ) / ((∑ j : Fin (n + 1), ‖Z j‖ ^ 2 : ℝ) : ℂ)).re =
        ‖Z i‖ ^ 2 / ∑ j : Fin (n + 1), ‖Z j‖ ^ 2 := by
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  simp_rw [hre, div_pow, ← pow_mul, ← Finset.sum_div]

/-- `s₀([Z]) = n + 1`. -/
theorem projPowerSum_zero (n : ℕ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projPowerSum n 0 p = n + 1 := by simp [projPowerSum]

/-- Counterexample showing `s₀ ≠ n` in `n + 1` homogeneous coordinates `Z₀, …, Zₙ` on `ℙⁿ`:
`s₀([Z]) = n + 1 ≠ n`. -/
theorem not_projPowerSum_zero_eq_n (n : ℕ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projPowerSum n 0 p ≠ (n : ℝ) := by
  rw [projPowerSum_zero]
  linarith

/-- `s₁([Z]) = 1`. -/
theorem projPowerSum_one (n : ℕ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projPowerSum n 1 p = 1 := by
  induction p using Projectivization.ind with
  | h Z hZ => rw [projPowerSum_mk]; simp [div_self (sum_norm_sq_pos hZ).ne']

/-- Smoothness (`C^∞`) of `projPowerSum n k` on `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
theorem contMDiff_projPowerSum (n k : ℕ) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (projPowerSum n k) := by
  have heq : projPowerSum n k = fun p ↦
      ∑ i : Fin (n + 1), (Complex.reCLM (TauCeti.projectorFlat n p (i, i))) ^ k := rfl
  rw [heq]
  exact ContMDiff.sum fun i _ ↦ (Complex.reCLM.contDiff.contMDiff.comp
    ((contDiff_apply ℝ (fun _ ↦ ℂ) (i, i)).contMDiff.comp
      (TauCeti.contMDiff_projectorFlat n ∞))).pow k

/-- `projPowerSum n k` is invariant under arbitrary toric phase unitaries `toricUnitary θ`. -/
theorem projPowerSum_toricUnitary {n k : ℕ} (θ : Fin (n + 1) → ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projPowerSum n k (TauCeti.unitaryBiholomorph n (toricUnitary θ) p) = projPowerSum n k p := by
  induction p using Projectivization.ind with | h Z hZ =>
    rw [TauCeti.unitaryBiholomorph_mk, projPowerSum_mk, projPowerSum_mk]
    have hnorm (i : Fin (n + 1)) : ‖((toricUnitary θ).1 *ᵥ Z) i‖ = ‖Z i‖ := by
      rw [toricUnitary_mulVec, norm_mul, mul_comm Complex.I (θ i : ℂ),
        Complex.norm_exp_ofReal_mul_I, one_mul]
    simp_rw [hnorm]

/-- `projPowerSum n k` is invariant under coordinate permutations `permUnitary σ`. -/
theorem projPowerSum_permUnitary {n k : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projPowerSum n k (TauCeti.unitaryBiholomorph n (permUnitary σ) p) = projPowerSum n k p := by
  induction p using Projectivization.ind with | h Z hZ =>
    rw [TauCeti.unitaryBiholomorph_mk, projPowerSum_mk, projPowerSum_mk]
    simp only [permUnitary_mulVec, Function.comp_apply]
    rw [Equiv.sum_comp σ.symm (fun i ↦ ‖Z i‖ ^ (2 * k)),
      Equiv.sum_comp σ.symm (fun i ↦ ‖Z i‖ ^ 2)]

/-- `projPowerSum n k` is invariant under complex conjugation `conjProjectiveDiffeomorph n`. -/
theorem projPowerSum_conj {n k : ℕ} (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projPowerSum n k (conjProjectiveDiffeomorph n p) = projPowerSum n k p := by
  induction p using Projectivization.ind with | h Z hZ =>
    rw [conjProjectiveDiffeomorph_mk, projPowerSum_mk, projPowerSum_mk]; simp

/-- ModNet input features `((s_{k+1})^{j+1 / (n+1)})_{j, k ∈ Fin (n + 1)}`. -/
def modNetFeatures (n : ℕ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) : Fin (n + 1) × Fin (n + 1) → ℝ :=
  fun jk ↦ Real.rpow (projPowerSum n (jk.2.val + 1) p) ((jk.1.val + 1 : ℝ) / (n + 1 : ℝ))

/-- `modNetFeatures` is invariant under arbitrary toric phase unitaries `toricUnitary θ`. -/
theorem modNetFeatures_toricUnitary {n : ℕ} (θ : Fin (n + 1) → ℝ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    modNetFeatures n (TauCeti.unitaryBiholomorph n (toricUnitary θ) p) = modNetFeatures n p := by
  ext jk; simp [modNetFeatures, projPowerSum_toricUnitary]

/-- `modNetFeatures` is invariant under coordinate permutations `permUnitary σ`. -/
theorem modNetFeatures_permUnitary {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    modNetFeatures n (TauCeti.unitaryBiholomorph n (permUnitary σ) p) = modNetFeatures n p := by
  ext jk; simp [modNetFeatures, projPowerSum_permUnitary]

/-- `modNetFeatures` is invariant under complex conjugation `conjProjectiveDiffeomorph n`. -/
theorem modNetFeatures_conj {n : ℕ} (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    modNetFeatures n (conjProjectiveDiffeomorph n p) = modNetFeatures n p := by
  ext jk; simp [modNetFeatures, projPowerSum_conj]

/-! ### Section 3: Rotational Factorization Counterexamples and Sharp Repair -/

/-- Counterexample with `n = 0`, `ζ = 1`, and `f = id`: `ζ ^ 0 = 1` and `∀ z, f (ζ * z) = f z`,
yet `z ^ 0 = 1` is constant so `f` does not factor through `z ↦ z ^ 0`. -/
theorem not_exists_factor_pow_of_pow_eq_one_zero :
    ∃ (n : ℕ) (ζ : ℂ) (f : ℂ → ℂ),
      ζ ^ n = 1 ∧ (∀ z : ℂ, f (ζ * z) = f z) ∧ ¬ ∃ g : ℂ → ℂ, ∀ z : ℂ, f z = g (z ^ n) := by
  refine ⟨0, 1, id, by norm_num, fun z ↦ by simp, ?_⟩
  rintro ⟨g, hg⟩; have h0 := hg 0; have h1 := hg 1
  simp only [pow_zero] at h0 h1; exact zero_ne_one (h0.trans h1.symm)

/-- Counterexample with `n = 2`, `ζ = 1`, and `f = id`: we have `ζ ^ 2 = 1` and
`∀ z, f (ζ * z) = f z`, yet `f` does not factor through `z ↦ z ^ 2`. -/
theorem not_exists_factor_pow_of_pow_eq_one_two :
    ∃ (n : ℕ) (ζ : ℂ) (f : ℂ → ℂ),
      ζ ^ n = 1 ∧ (∀ z : ℂ, f (ζ * z) = f z) ∧ ¬ ∃ g : ℂ → ℂ, ∀ z : ℂ, f z = g (z ^ n) := by
  refine ⟨2, 1, id, by norm_num, fun z ↦ by simp, ?_⟩
  rintro ⟨g, hg⟩; have h1 := hg 1; have h2 := hg (-1)
  have hsq : (1 : ℂ) ^ 2 = (-1 : ℂ) ^ 2 := by norm_num
  rw [hsq, ← h2] at h1; norm_num at h1

/-- Counterexample with `n = 4`, `ζ = -1 ≠ 1`, and `f(z) = z ^ 2`: `(-1) ^ 4 = 1` and
`f (-z) = f z`, yet `f` does not factor through `z ^ 4`. -/
theorem not_exists_factor_pow_of_pow_eq_one_four :
    ∃ (n : ℕ) (ζ : ℂ) (f : ℂ → ℂ),
      ζ ≠ 1 ∧ ζ ^ n = 1 ∧ (∀ z : ℂ, f (ζ * z) = f z) ∧
        ¬ ∃ g : ℂ → ℂ, ∀ z : ℂ, f z = g (z ^ n) := by
  refine ⟨4, -1, fun z ↦ z ^ 2, by norm_num, by norm_num, fun z ↦ by ring, ?_⟩
  rintro ⟨g, hg⟩; have h1 := hg Complex.I; have h2 := hg 1
  have hp : Complex.I ^ 4 = (1 : ℂ) ^ 4 := by rw [Complex.I_pow_four, one_pow]
  rw [hp, ← h2] at h1; dsimp only at h1; rw [Complex.I_sq] at h1; norm_num at h1

/-- Sharp rotational symmetry factorization: for `1 ≤ n` and a primitive `n`-th root of unity
`ζ`, `f : ℂ → ℂ` satisfies `∀ z, f (ζ * z) = f z` if and only if `f` factors as
`f z = g (z ^ n)` for some `g : ℂ → ℂ`. -/
theorem exists_factor_pow_iff_of_isPrimitiveRoot {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (f : ℂ → ℂ) :
    (∀ z : ℂ, f (ζ * z) = f z) ↔ ∃ g : ℂ → ℂ, ∀ z : ℂ, f z = g (z ^ n) := by
  constructor
  · intro hf
    have hpow (k : ℕ) (z : ℂ) : f (ζ ^ k * z) = f z := by
      induction k with | zero => simp | succ k ih => rw [pow_succ', mul_assoc, hf, ih]
    have hfiber (z w : ℂ) (hzw : z ^ n = w ^ n) : f z = f w := by
      by_cases hw : w = 0
      · subst hw; rw [zero_pow (by omega)] at hzw; rw [eq_zero_of_pow_eq_zero hzw]
      · have hdiv : (z / w) ^ n = 1 := by rw [div_pow, hzw, div_self (pow_ne_zero n hw)]
        have : NeZero n := ⟨by omega⟩
        obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hdiv
        rw [show z = ζ ^ k * w by rw [hk, div_mul_cancel₀ _ hw], hpow]
    let root : ℂ → ℂ := fun u ↦ if u = 0 then 0 else Complex.exp (Complex.log u / (n : ℂ))
    refine ⟨f ∘ root, fun z ↦ hfiber z (root (z ^ n)) ?_⟩
    dsimp only [root]; split_ifs with h0
    · rw [h0, zero_pow (by omega)]
    · rw [← Complex.exp_nat_mul]
      have hn0 : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel₀ _ hn0, Complex.exp_log h0]
  · rintro ⟨g, hg⟩ z; rw [hg (ζ * z), hg z, mul_pow, hζ.pow_eq_one, one_mul]

end Papers.arxiv_2412_19778
