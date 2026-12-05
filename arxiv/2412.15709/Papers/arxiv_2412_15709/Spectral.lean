module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Arati, P. Devaraj, Shankhadeep Mondal,
   "Optimal dual pairs of frames for erasures", arXiv:2412.15709,
   https://arxiv.org/abs/2412.15709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15709.Basic

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Spectral-Radius Optimality of Dual Frame Pairs for Erasures

Worst-case spectral-radius erasure errors `specMaxError`, nested optimal dual-pair sets
`SpecOptimalDualPairs`, optimal error values `specOptInf`, explicit optimal constructions, and full
characterizations of `1`-erasure and `2`-erasure spectrally optimal dual pairs.

Note on inner-product convention: Lean's `⟪x, y⟫_ℂ` is conjugate-linear in `x` and linear in `y`,
whereas the source preprint writes `\langle y, x \rangle` linearly in the first argument and
conjugate-linearly in the second.

## Main declarations

* `specMaxError`, `specOptInf`, `SpecOptimalDualPairs`: worst-case spectral-radius error
  `r_{F,G}^{(m)}`, optimal error value `r^{(m)}`, and nested optimal dual-pair sets
  `\mathcal{R}^{(m)}` (with `specOptimalDualPairs_card_eq_pred`).
* `exists_dualPair_specMaxError_one_eq`, `specOptInf_one_eq_finrank_div`,
  `mem_specOptimalOne_iff_isOneUniform`: explicit `1`-erasure optimal dual pair, exact infimum
  `r^{(1)} = n / N`, and characterization of `\mathcal{R}^{(1)}` as `1`-uniform dual pairs.
* `principalSqrt`, `specMaxError_two_of_mem_specOptimalOne`: principal square root and exact
  evaluation of `r_{F,G}^{(2)}` on `\mathcal{R}^{(1)}`.
* `le_specOptInf_two`, `specMaxError_two_eq_iff_isTwoUniform`,
  `specOptInf_two_eq_of_exists_isTwoUniform`, `mem_specOptimalTwo_iff_isTwoUniform`,
  `mem_specOptimalTwo_of_finrank_eq`: lower bound on `r^{(2)}`, characterization of `2`-erasure
  spectrally optimal dual pairs as `2`-uniform dual pairs for `n < N`, and optimality of all dual
  pairs when `n = N`.
* `canonicalDual_mem_specOptimalTwo_of_isEquiangular`,
  `isEquiangular_canonicalParseval_of_mem_specOptimalTwo`: equivalence with equiangularity of the
  canonical Parseval frame.
* `exists_succ_mem_specOptimalTwo`: existence of a `2`-erasure spectrally optimal `(n + 1, n)`
  dual pair for every finite-dimensional Hilbert space.
* `mem_specOptimalOne_continuousLinearEquiv_iff`, `mem_specOptimalTwo_continuousLinearEquiv_iff`,
  `mem_specOptimal_continuousLinearEquiv_iff`: invariance of `1`- and `2`-erasure spectral
  optimality under `(T, (T^*)^{-1})`.

## Source correspondence

Corresponds to Section 4 of `main.tex`:
* Section 4 definitions (`r_{F,G}^{(m)}`, `r^{(m)}`, `\mathcal{R}^{(m)}`): `specMaxError`,
  `specOptInf`, `SpecOptimalDualPairs`, `specOptimalDualPairs_card_eq_pred`.
* `lem4point2`: `exists_dualPair_specMaxError_one_eq`.
* `thm4point3`: `specOptInf_one_eq_finrank_div`, `mem_specOptimalOne_iff_isOneUniform`.
* `eqn4point10`: `specMaxError_two_of_mem_specOptimalOne`.
* `Thm4point4`: `le_specOptInf_two`, `specOptInf_two_eq_of_exists_isTwoUniform`,
  `mem_specOptimalTwo_iff_isTwoUniform`.
* Remarks following `Thm4point4`: `specMaxError_two_eq_iff_isTwoUniform`,
  `mem_specOptimalTwo_of_finrank_eq`.
* Corollary following `Thm4point4`: `canonicalDual_mem_specOptimalTwo_of_isEquiangular`,
  `isEquiangular_canonicalParseval_of_mem_specOptimalTwo`.
* Existence theorem for `(n + 1, n)`: `exists_succ_mem_specOptimalTwo`.
* Invertible operator invariance theorem: `mem_specOptimalOne_continuousLinearEquiv_iff`,
  `mem_specOptimalTwo_continuousLinearEquiv_iff`, `mem_specOptimal_continuousLinearEquiv_iff`.
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2412_15709

section ComplexSqrtHelpers

/-- Principal complex square root `w` of `z` chosen with `0 ≤ w.re`. -/
def principalSqrt (z : ℂ) : ℂ :=
  Classical.choose (exists_sq_eq_and_re_nonneg z)

/-- The principal square root squares to `z`. -/
@[simp]
theorem principalSqrt_sq (z : ℂ) : principalSqrt z ^ 2 = z :=
  (Classical.choose_spec (exists_sq_eq_and_re_nonneg z)).1

/-- The principal square root has nonnegative real part. -/
theorem principalSqrt_re_nonneg (z : ℂ) : 0 ≤ (principalSqrt z).re :=
  (Classical.choose_spec (exists_sq_eq_and_re_nonneg z)).2

/-- For `r : ℝ`, `‖(r : ℂ) + w‖` depends only on `w ^ 2` whenever `0 ≤ w.re`. -/
theorem norm_ofReal_add_eq_of_sq_eq {r : ℝ} {z w₁ w₂ : ℂ}
    (hw₁ : w₁ ^ 2 = z) (hre₁ : 0 ≤ w₁.re) (hw₂ : w₂ ^ 2 = z) (hre₂ : 0 ≤ w₂.re) :
    ‖(r : ℂ) + w₁‖ = ‖(r : ℂ) + w₂‖ := by
  have hsq : w₁ ^ 2 = w₂ ^ 2 := hw₁.trans hw₂.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [h]
  · have hre_neg : w₁.re = -w₂.re := by
      have h' := congrArg Complex.re h
      simpa using h'
    have hw₁_re : w₁.re = 0 := by linarith
    have hw₂_re : w₂.re = 0 := by linarith
    have hconj : (r : ℂ) + w₁ = star ((r : ℂ) + w₂) := by
      apply Complex.ext
      · simp [hw₁_re, hw₂_re]
      · have him := congrArg Complex.im h
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.star_def,
          Complex.conj_im, Complex.neg_im] at him ⊢
        linarith
    rw [hconj, norm_star]

/-- `‖(r : ℂ) + w‖ = ‖(r : ℂ) + principalSqrt z‖` whenever `w ^ 2 = z` and `0 ≤ w.re`. -/
theorem norm_ofReal_add_eq_principalSqrt {r : ℝ} {z w : ℂ}
    (hw : w ^ 2 = z) (hre : 0 ≤ w.re) :
    ‖(r : ℂ) + w‖ = ‖(r : ℂ) + principalSqrt z‖ :=
  norm_ofReal_add_eq_of_sq_eq hw hre (principalSqrt_sq z) (principalSqrt_re_nonneg z)

/-- The principal square root of `0` is `0`. -/
@[simp]
theorem principalSqrt_zero : principalSqrt 0 = 0 :=
  sq_eq_zero_iff.mp (principalSqrt_sq 0)

/-- When `0 ≤ x`, `‖(r : ℂ) + principalSqrt (x : ℂ)‖ = r + Real.sqrt x` for `0 ≤ r`. -/
theorem norm_ofReal_add_principalSqrt_ofReal {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    ‖(r : ℂ) + principalSqrt (x : ℂ)‖ = r + Real.sqrt x := by
  have hsq : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
  rw [← norm_ofReal_add_eq_principalSqrt hsq (by simp [Real.sqrt_nonneg])]
  rw [← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg hr (Real.sqrt_nonneg x))]

/-- Strict real-part inequality for complex square roots off the positive real ray: if `w ^ 2 = z`,
`0 ≤ w.re`, `0 < z.re`, and `z.im ≠ 0`, then `Real.sqrt z.re < w.re`. -/
theorem sqrt_re_lt_re_of_sq_eq {z w : ℂ} (hw : w ^ 2 = z) (hw_re : 0 ≤ w.re)
    (hz_re : 0 < z.re) (hz_im : z.im ≠ 0) : Real.sqrt z.re < w.re := by
  have him : z.im = 2 * w.re * w.im := by
    have h := congrArg Complex.im hw
    simp only [sq, Complex.mul_im] at h
    linarith
  have hw_im : w.im ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at him
    exact hz_im him
  have hre : z.re = w.re ^ 2 - w.im ^ 2 := by
    have h := congrArg Complex.re hw
    simp only [sq, Complex.mul_re] at h
    linarith
  have hw_pos : 0 < w.re := by
    refine lt_of_le_of_ne hw_re fun h0 ↦ ?_
    rw [← h0, zero_pow two_ne_zero, zero_sub] at hre
    linarith [sq_nonneg w.im]
  have hlt : z.re < w.re ^ 2 := by linarith [sq_pos_iff.mpr hw_im]
  exact Real.sqrt_lt' hw_pos |>.mpr hlt

end ComplexSqrtHelpers

section SpecMaxErrorDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Worst-case `m`-erasure spectral-radius error `r_{F,G}^{(m)}` for `(F, G)`. -/
@[expose]
def specMaxError {N : ℕ} (F G : Fin N → H) (m : ℕ) : ℝ :=
  sSup ((fun Λ ↦ spectralRadiusReal (erasureErrorOp F G Λ)) ''
    (erasureSubsets N m : Set (Finset (Fin N))))

/-- Definitional equation for `specMaxError`. -/
theorem specMaxError_def {N : ℕ} (F G : Fin N → H) (m : ℕ) :
    specMaxError F G m =
      sSup ((fun Λ ↦ spectralRadiusReal (erasureErrorOp F G Λ)) ''
        (erasureSubsets N m : Set (Finset (Fin N)))) :=
  rfl

/-- Nonnegativity of `specMaxError`. -/
theorem specMaxError_nonneg {N : ℕ} (F G : Fin N → H) (m : ℕ) : 0 ≤ specMaxError F G m :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ spectralRadiusReal_nonneg _

private lemma spectralRadiusReal_zero_op : spectralRadiusReal (0 : H →L[ℂ] H) = 0 := by
  have hsub : spectrum ℂ (0 : H →L[ℂ] H) ⊆ {(0 : ℂ)} := by
    intro μ hμ
    by_contra h0
    rw [Set.mem_singleton_iff] at h0
    have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - 0) := by
      rw [sub_zero, Algebra.algebraMap_eq_smul_one]
      refine ⟨⟨μ • (1 : H →L[ℂ] H), μ⁻¹ • (1 : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
      · ext x
        change (μ • (1 : H →L[ℂ] H)) ((μ⁻¹ • (1 : H →L[ℂ] H)) x) = x
        simp [h0]
      · ext x
        change (μ⁻¹ • (1 : H →L[ℂ] H)) ((μ • (1 : H →L[ℂ] H)) x) = x
        simp [h0]
    exact hμ hunit
  have hle : spectralRadius ℂ (0 : H →L[ℂ] H) ≤ 0 := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have h0 : μ = 0 := Set.mem_singleton_iff.mp (hsub hμ)
    simp [h0]
  rw [spectralRadiusReal_def, le_antisymm hle bot_le, ENNReal.toReal_zero]

/-- Worst-case `0`-erasure spectral error is `0`. -/
@[simp]
theorem specMaxError_zero {N : ℕ} (F G : Fin N → H) : specMaxError F G 0 = 0 := by
  rw [specMaxError_def]
  have hset : ((fun Λ ↦ spectralRadiusReal (erasureErrorOp F G Λ)) ''
      (erasureSubsets N 0 : Set (Finset (Fin N)))) = {0} := by
    ext r
    simp only [Set.mem_image, Finset.mem_coe, erasureSubsets_def, Finset.powersetCard_zero,
      Finset.mem_singleton, exists_eq_left, erasureErrorOp_empty, spectralRadiusReal_zero_op,
      Set.mem_singleton_iff, eq_comm]
  rw [hset, csSup_singleton]

/-- Worst-case `m`-erasure spectral error vanishes when `N < m`. -/
theorem specMaxError_of_lt {N m : ℕ} (F G : Fin N → H) (h : N < m) :
    specMaxError F G m = 0 := by
  rw [specMaxError_def]
  have hempty : erasureSubsets N m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro Λ hΛ
    have hcard : Λ.card = m := mem_erasureSubsets_iff.mp hΛ
    have hle : Λ.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ Λ
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  simp [hempty]

/-- Every `m`-erasure error operator has spectral radius at most `specMaxError F G m`. -/
theorem spectralRadiusReal_le_specMaxError {N m : ℕ} (F G : Fin N → H)
    {Λ : Finset (Fin N)} (hΛ : Λ ∈ erasureSubsets N m) :
    spectralRadiusReal (erasureErrorOp F G Λ) ≤ specMaxError F G m := by
  rw [specMaxError_def]
  refine le_csSup ?_ ⟨Λ, hΛ, rfl⟩
  exact ((erasureSubsets N m).finite_toSet.image _).bddAbove

/-- When `m ≤ N`, `specMaxError F G m ≤ c` iff every `m`-erasure operator has spectral radius
at most `c`. -/
theorem specMaxError_le_iff {N m : ℕ} (hm : m ≤ N) {F G : Fin N → H} {c : ℝ} :
    specMaxError F G m ≤ c ↔
      ∀ Λ ∈ erasureSubsets N m, spectralRadiusReal (erasureErrorOp F G Λ) ≤ c := by
  rw [specMaxError_def]
  obtain ⟨Λ₀, hΛ₀⟩ := erasureSubsets_nonempty hm
  refine ⟨fun h Λ hΛ ↦ le_trans (le_csSup (((erasureSubsets N m).finite_toSet.image _).bddAbove)
    ⟨Λ, hΛ, rfl⟩) h, fun h ↦ csSup_le ⟨_, ⟨Λ₀, hΛ₀, rfl⟩⟩ ?_⟩
  rintro r ⟨Λ, hΛ, rfl⟩
  exact h Λ hΛ

end SpecMaxErrorDefs

universe u in
mutual
  /-- Universe-lifted helper for `specOptInf` so both mutual definitions live in `Type u`. -/
  def specOptInfLift (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (N m : ℕ) : ULift.{u} ℝ :=
    match m with
    | 0 => ULift.up 0
    | k + 1 =>
        ULift.up (sInf ((fun p : (Fin N → H) × (Fin N → H) ↦ specMaxError p.1 p.2 (k + 1)) ''
          SpecOptimalDualPairs H N k))
  termination_by (m, 0)

  /-- Nested set `\mathcal{R}^{(m)}` of `m`-erasure spectrally optimal `(N, n)` dual pairs in
  `H`, starting with all dual pairs at `m = 0`. -/
  def SpecOptimalDualPairs (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (N m : ℕ) : Set ((Fin N → H) × (Fin N → H)) :=
    match m with
    | 0 => {p | IsDualPair p.1 p.2}
    | k + 1 =>
        {p ∈ SpecOptimalDualPairs H N k |
          specMaxError p.1 p.2 (k + 1) = (specOptInfLift H N (k + 1)).down}
  termination_by (m, 1)
end

/-- Optimal worst-case `m`-erasure spectral-radius error `r^{(m)}` over `(N, n)` dual pairs in
`H` (with `r^{(0)} = 0` as the base of the nested recursion). -/
def specOptInf (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N m : ℕ) : ℝ :=
  (specOptInfLift H N m).down

section OptimalDualPairProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Base equation `specOptInf H N 0 = 0`. -/
@[simp]
theorem specOptInf_zero (N : ℕ) : specOptInf H N 0 = 0 := by
  conv_lhs => unfold specOptInf specOptInfLift

/-- Recursive equation for `specOptInf H N (m + 1)`. -/
theorem specOptInf_succ (N m : ℕ) :
    specOptInf H N (m + 1) =
      sInf ((fun p : (Fin N → H) × (Fin N → H) ↦ specMaxError p.1 p.2 (m + 1)) ''
        SpecOptimalDualPairs H N m) := by
  conv_lhs => unfold specOptInf specOptInfLift

/-- Membership characterization for `SpecOptimalDualPairs H N 0`. -/
@[simp]
theorem mem_specOptimalDualPairs_zero {N : ℕ} {p : (Fin N → H) × (Fin N → H)} :
    p ∈ SpecOptimalDualPairs H N 0 ↔ IsDualPair p.1 p.2 := by
  conv_lhs => unfold SpecOptimalDualPairs
  rfl

/-- Membership characterization for `SpecOptimalDualPairs H N (m + 1)`. -/
theorem mem_specOptimalDualPairs_succ {N m : ℕ} {p : (Fin N → H) × (Fin N → H)} :
    p ∈ SpecOptimalDualPairs H N (m + 1) ↔
      p ∈ SpecOptimalDualPairs H N m ∧ specMaxError p.1 p.2 (m + 1) = specOptInf H N (m + 1) := by
  conv_lhs => unfold SpecOptimalDualPairs
  conv_rhs => rhs; rhs; unfold specOptInf
  rfl

/-- The sets `SpecOptimalDualPairs H N m` are nested antitonely in `m`. -/
theorem specOptimalDualPairs_antitone (N : ℕ) : Antitone (SpecOptimalDualPairs H N) := by
  refine antitone_nat_of_succ_le fun m p hp ↦ ?_
  exact (mem_specOptimalDualPairs_succ.mp hp).1

/-- Every element of `SpecOptimalDualPairs H N m` is a dual pair. -/
theorem isDualPair_of_mem_specOptimalDualPairs {N m : ℕ} {p : (Fin N → H) × (Fin N → H)}
    (h : p ∈ SpecOptimalDualPairs H N m) : IsDualPair p.1 p.2 :=
  mem_specOptimalDualPairs_zero.mp (specOptimalDualPairs_antitone N (Nat.zero_le m) h)

/-- Nonnegativity of `specOptInf H N m`. -/
theorem specOptInf_nonneg (N m : ℕ) : 0 ≤ specOptInf H N m := by
  cases m with
  | zero => simp
  | succ k =>
      rw [specOptInf_succ]
      refine Real.sInf_nonneg ?_
      rintro r ⟨p, _, rfl⟩
      exact specMaxError_nonneg p.1 p.2 (k + 1)

/-- Optimal value bound: `specOptInf H N (m + 1) ≤ specMaxError p.1 p.2 (m + 1)` for every
`p ∈ SpecOptimalDualPairs H N m`. -/
theorem specOptInf_le_specMaxError {N m : ℕ} {p : (Fin N → H) × (Fin N → H)}
    (hp : p ∈ SpecOptimalDualPairs H N m) :
    specOptInf H N (m + 1) ≤ specMaxError p.1 p.2 (m + 1) := by
  rw [specOptInf_succ]
  refine csInf_le ?_ ⟨p, hp, rfl⟩
  refine ⟨0, ?_⟩
  rintro r ⟨q, _, rfl⟩
  exact specMaxError_nonneg q.1 q.2 (m + 1)

end OptimalDualPairProps

section SpecMaxErrorOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Exact evaluation of `specMaxError F G 1` for `0 < N` as the supremum of `‖⟪G i, F i⟫_ℂ‖`. -/
theorem specMaxError_one_eq_sup' {N : ℕ} (hN : 0 < N) (F G : Fin N → H) :
    specMaxError F G 1 =
      (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun i ↦ ‖⟪G i, F i⟫_ℂ‖) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  refine le_antisymm ?_ ?_
  · rw [specMaxError_le_iff hN]
    intro Λ hΛ
    rw [mem_erasureSubsets_iff, Finset.card_eq_one] at hΛ
    rcases hΛ with ⟨i, rfl⟩
    rw [spectralRadiusReal_erasureErrorOp_singleton']
    exact Finset.le_sup' (fun j ↦ ‖⟪G j, F j⟫_ℂ‖) (Finset.mem_univ i)
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    have hi : ({i} : Finset (Fin N)) ∈ erasureSubsets N 1 := by
      simp [mem_erasureSubsets_iff]
    rw [← spectralRadiusReal_erasureErrorOp_singleton' F G i]
    exact spectralRadiusReal_le_specMaxError F G hi

/-- Every diagonal overlap modulus `‖⟪G i, F i⟫_ℂ‖` is bounded by `specMaxError F G 1`. -/
theorem norm_inner_le_specMaxError_one {N : ℕ} (F G : Fin N → H) (i : Fin N) :
    ‖⟪G i, F i⟫_ℂ‖ ≤ specMaxError F G 1 := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hi : ({i} : Finset (Fin N)) ∈ erasureSubsets N 1 := by
    simp [mem_erasureSubsets_iff]
  rw [← spectralRadiusReal_erasureErrorOp_singleton' F G i]
  exact spectralRadiusReal_le_specMaxError F G hi

/-- For any dual pair `(F, G)`, erasing all `N` elements yields the identity operator, so
`specMaxError F G N = spectralRadiusReal (1 : H →L[ℂ] H)`. -/
theorem specMaxError_card {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) :
    specMaxError F G N = spectralRadiusReal (1 : H →L[ℂ] H) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have huniv : erasureSubsets N N = {Finset.univ} := by
    rw [erasureSubsets_def]
    simpa [Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  have hop : erasureErrorOp F G Finset.univ = (1 : H →L[ℂ] H) := by
    ext f
    simp [erasureErrorOp_apply, h.sum_left_smul_right f]
  rw [specMaxError_def, huniv]
  simp only [Finset.coe_singleton, Set.image_singleton, csSup_singleton, hop]

/-- For every `N`, `SpecOptimalDualPairs H N N = SpecOptimalDualPairs H N (N - 1)`. -/
theorem specOptimalDualPairs_card_eq_pred (N : ℕ) :
    SpecOptimalDualPairs H N N = SpecOptimalDualPairs H N (N - 1) := by
  cases N with
  | zero => rfl
  | succ k =>
      simp only [Nat.succ_sub_one]
      refine Set.Subset.antisymm (specOptimalDualPairs_antitone (k + 1) (Nat.le_succ k)) ?_
      intro p hp
      rw [mem_specOptimalDualPairs_succ]
      refine ⟨hp, ?_⟩
      have hd : IsDualPair p.1 p.2 := isDualPair_of_mem_specOptimalDualPairs hp
      have hpval : specMaxError p.1 p.2 (k + 1) = spectralRadiusReal (1 : H →L[ℂ] H) :=
        specMaxError_card hd
      have himg : ((fun q : (Fin (k + 1) → H) × (Fin (k + 1) → H) ↦
          specMaxError q.1 q.2 (k + 1)) '' SpecOptimalDualPairs H (k + 1) k) =
          {spectralRadiusReal (1 : H →L[ℂ] H)} := by
        ext r
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact Set.mem_singleton_iff.mpr
            (specMaxError_card (isDualPair_of_mem_specOptimalDualPairs hq))
        · intro hr
          rw [Set.mem_singleton_iff] at hr
          exact ⟨p, hp, hpval.trans hr.symm⟩
      rw [specOptInf_succ, himg, csInf_singleton, hpval]

end SpecMaxErrorOne

/-! ### Explicit `1`-Erasure and `(n + 1, n)` `2`-Erasure Optimal Construction -/

private def explicitOptimalLeft (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N : ℕ) (i : Fin N) : H :=
  let b := stdOrthonormalBasis ℂ H
  if h : i.val < finrank ℂ H then b ⟨i.val, h⟩
  else ∑ j : Fin (finrank ℂ H), b j

private def explicitOptimalRight (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (N : ℕ) (i : Fin N) : H :=
  let b := stdOrthonormalBasis ℂ H
  let n := finrank ℂ H
  let s := ∑ j : Fin n, b j
  if h : i.val < n then
    b ⟨i.val, h⟩ - ((((N : ℝ) - n) / (N : ℝ) : ℝ) : ℂ) • s
  else
    (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) • s

section FiniteDimSection4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma explicitOptimal_isDualPair {N : ℕ} (hN : 0 < N) (hle : finrank ℂ H ≤ N) :
    IsDualPair (explicitOptimalLeft H N) (explicitOptimalRight H N) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let b := stdOrthonormalBasis ℂ H
  let n := finrank ℂ H
  let s : H := ∑ j : Fin n, b j
  have hframe : FiniteFrame.IsFrame ℂ (explicitOptimalLeft H N) := by
    rw [FiniteFrame.isFrame_iff_span_range_eq_top, eq_top_iff]
    intro f _
    rw [← b.sum_repr' f]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hle⟩, ?_⟩
    simp [explicitOptimalLeft, b, k.isLt]
  refine ⟨hframe, fun f ↦ ?_⟩
  let e : Fin N ≃ Fin (n + (N - n)) := finCongr (Nat.add_sub_of_le hle).symm
  rw [← Equiv.sum_comp e.symm]
  rw [Fin.sum_univ_add]
  have h1 : ∑ k : Fin n, ⟪explicitOptimalRight H N (e.symm (Fin.castAdd (N - n) k)), f⟫_ℂ •
      explicitOptimalLeft H N (e.symm (Fin.castAdd (N - n) k)) =
      f - ((((N : ℝ) - n) / (N : ℝ) : ℝ) : ℂ) • ⟪s, f⟫_ℂ • s := by
    have hterm : ∀ k : Fin n,
        ⟪explicitOptimalRight H N (e.symm (Fin.castAdd (N - n) k)), f⟫_ℂ •
          explicitOptimalLeft H N (e.symm (Fin.castAdd (N - n) k)) =
        ⟪b k, f⟫_ℂ • b k -
          ((((N : ℝ) - n) / (N : ℝ) : ℝ) : ℂ) • ⟪s, f⟫_ℂ • b k := fun k ↦ by
      have hk : (e.symm (Fin.castAdd (N - n) k)).val < n := by
        simp [e]
      dsimp only [explicitOptimalLeft, explicitOptimalRight]
      split_ifs with hlt
      · have hidx : (⟨(e.symm (Fin.castAdd (N - n) k)).val, hlt⟩ : Fin n) = k := by
          ext; simp [e]
        rw [hidx, inner_sub_left, inner_smul_left, Complex.conj_ofReal, sub_smul, smul_smul]
      · exact False.elim (hlt hk)
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, b.sum_repr' f, ← Finset.smul_sum, ← Finset.smul_sum]
  have h2 : ∑ k : Fin (N - n),
      ⟪explicitOptimalRight H N (e.symm (Fin.natAdd n k)), f⟫_ℂ •
        explicitOptimalLeft H N (e.symm (Fin.natAdd n k)) =
      ((((N : ℝ) - n) / (N : ℝ) : ℝ) : ℂ) • ⟪s, f⟫_ℂ • s := by
    have hterm : ∀ k : Fin (N - n),
        ⟪explicitOptimalRight H N (e.symm (Fin.natAdd n k)), f⟫_ℂ •
          explicitOptimalLeft H N (e.symm (Fin.natAdd n k)) =
        (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) • ⟪s, f⟫_ℂ • s := fun k ↦ by
      have hk : ¬ (e.symm (Fin.natAdd n k)).val < n := by
        simp [e]
      dsimp only [explicitOptimalLeft, explicitOptimalRight]
      split_ifs with hlt
      · exact False.elim (hk hlt)
      · rw [inner_smul_left, Complex.conj_ofReal, smul_smul]
    have hcoeff : ((N - n : ℕ) : ℂ) * (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) =
        ((((N : ℝ) - n) / (N : ℝ) : ℝ) : ℂ) := by
      rw [Nat.cast_sub hle]
      dsimp only [n]
      push_cast
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hN0]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, hcoeff]
  rw [h1, h2, sub_add_cancel]

private lemma explicitOptimal_diag_inner {N : ℕ} (hN : 0 < N) (i : Fin N) :
    ⟪explicitOptimalRight H N i, explicitOptimalLeft H N i⟫_ℂ =
      (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
  let b := stdOrthonormalBasis ℂ H
  let n := finrank ℂ H
  let s : H := ∑ j : Fin n, b j
  have hb_eq : ∀ x y : Fin n, ⟪b x, b y⟫_ℂ = if x = y then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hs_basis : ∀ k : Fin n, ⟪s, b k⟫_ℂ = 1 := fun k ↦ by
    simp only [s, sum_inner, hb_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hs_self : ⟪s, s⟫_ℂ = (n : ℂ) := by
    simp only [s, inner_sum, hs_basis, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp only [explicitOptimalLeft, explicitOptimalRight]
  split_ifs with hi
  · rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    change ⟪b ⟨i.val, hi⟩, b ⟨i.val, hi⟩⟫_ℂ -
      ((((N : ℝ) - n) / (N : ℝ) : ℝ) : ℂ) * ⟪s, b ⟨i.val, hi⟩⟫_ℂ =
      (((n : ℝ) / (N : ℝ) : ℝ) : ℂ)
    simp only [hb_eq, ↓reduceIte, hs_basis, mul_one]
    push_cast
    field_simp [hN0]
    ring
  · rw [inner_smul_left, Complex.conj_ofReal]
    change (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * ⟪s, s⟫_ℂ = (((n : ℝ) / (N : ℝ) : ℝ) : ℂ)
    rw [hs_self]
    push_cast
    field_simp [hN0]

private lemma explicitOptimal_isOneUniform {N : ℕ} (hN : 0 < N) (hle : finrank ℂ H ≤ N) :
    IsOneUniform (explicitOptimalLeft H N) (explicitOptimalRight H N) :=
  ⟨explicitOptimal_isDualPair hN hle, _, explicitOptimal_diag_inner hN⟩

private lemma explicitOptimal_succ_isTwoUniform :
    IsTwoUniform (explicitOptimalLeft H (finrank ℂ H + 1))
      (explicitOptimalRight H (finrank ℂ H + 1)) := by
  let n := finrank ℂ H
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have hle : n ≤ N := Nat.le_succ n
  refine ⟨explicitOptimal_isOneUniform hN hle,
    ((1 / ((N : ℝ) ^ 2) : ℝ) : ℂ), fun i j hij ↦ ?_⟩
  let b := stdOrthonormalBasis ℂ H
  let s : H := ∑ k : Fin n, b k
  have hb_eq : ∀ x y : Fin n, ⟪b x, b y⟫_ℂ = if x = y then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hs_basis : ∀ k : Fin n, ⟪s, b k⟫_ℂ = 1 := fun k ↦ by
    simp only [s, sum_inner, hb_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hbasis_s : ∀ k : Fin n, ⟪b k, s⟫_ℂ = 1 := fun k ↦ by
    rw [← inner_conj_symm, hs_basis, map_one]
  have hs_self : ⟪s, s⟫_ℂ = (n : ℂ) := by
    simp only [s, inner_sum, hs_basis, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hN_sub : (((N : ℝ) - n) / (N : ℝ) : ℝ) = 1 / (N : ℝ) := by
    simp [N]
  have hcross : ∀ x y : Fin N, x ≠ y →
      ⟪explicitOptimalRight H N y, explicitOptimalLeft H N x⟫_ℂ =
        if x.val < n ∧ y.val < n then (-(((1 : ℝ) / (N : ℝ) : ℝ) : ℂ))
        else (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
    intro x y hxy
    by_cases hx : x.val < finrank ℂ H <;> by_cases hy : y.val < finrank ℂ H
    · have hne_idx : (⟨y.val, hy⟩ : Fin n) ≠ ⟨x.val, hx⟩ := by
        intro heq
        apply hxy
        ext
        exact (congrArg Fin.val heq).symm
      dsimp only [explicitOptimalLeft, explicitOptimalRight]
      split_ifs <;> try (exfalso; omega)
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, hN_sub]
      change ⟪b ⟨y.val, hy⟩, b ⟨x.val, hx⟩⟫_ℂ -
          (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * ⟪s, b ⟨x.val, hx⟩⟫_ℂ =
        -(((1 : ℝ) / (N : ℝ) : ℝ) : ℂ)
      simp only [hb_eq, hne_idx, ↓reduceIte, hs_basis, mul_one, zero_sub]
    · dsimp only [explicitOptimalLeft, explicitOptimalRight]
      split_ifs <;> try (exfalso; omega)
      rw [inner_smul_left, Complex.conj_ofReal]
      change (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * ⟪s, b ⟨x.val, hx⟩⟫_ℂ =
        (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ)
      rw [hs_basis, mul_one]
    · dsimp only [explicitOptimalLeft, explicitOptimalRight]
      split_ifs <;> try (exfalso; omega)
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, hN_sub]
      change ⟪b ⟨y.val, hy⟩, s⟫_ℂ - (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * ⟪s, s⟫_ℂ =
        (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ)
      rw [hbasis_s, hs_self]
      push_cast [N]
      have hN0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast hN.ne'
      field_simp [hN0]
      ring
    · exfalso
      apply hxy
      ext
      dsimp only [n, N] at *
      omega
  rw [hcross i j hij, hcross j i hij.symm]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [hi, hj, sq]

/-- Existence of an `(N, n)` dual pair attaining worst-case `1`-erasure spectral error `n / N`. -/
theorem exists_dualPair_specMaxError_one_eq {N : ℕ} (hN : 0 < N) (hle : finrank ℂ H ≤ N) :
    ∃ F G : Fin N → H, IsDualPair F G ∧ specMaxError F G 1 = (finrank ℂ H : ℝ) / N := by
  refine ⟨explicitOptimalLeft H N, explicitOptimalRight H N,
    explicitOptimal_isDualPair hN hle, ?_⟩
  rw [specMaxError_one_eq_sup' hN]
  have hnorm : ∀ i : Fin N,
      ‖⟪explicitOptimalRight H N i, explicitOptimalLeft H N i⟫_ℂ‖ =
        (finrank ℂ H : ℝ) / N := fun i ↦ by
    rw [explicitOptimal_diag_inner hN i, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  simp_rw [hnorm]
  exact Finset.sup'_const ⟨⟨0, hN⟩, Finset.mem_univ _⟩ ((finrank ℂ H : ℝ) / N)

/-! ### `1`-Erasure Spectral Optimality (`specOptInf H N 1` and `\mathcal{R}^{(1)}`) -/

private lemma finrank_div_le_specMaxError_one {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (h : IsDualPair F G) : (finrank ℂ H : ℝ) / N ≤ specMaxError F G 1 := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have htr : ∑ i : Fin N, ⟪G i, F i⟫_ℂ = (finrank ℂ H : ℂ) :=
    trace_dualPair_inner_symm_eq_finrank h
  have hnorm : (finrank ℂ H : ℝ) ≤ ∑ i : Fin N, ‖⟪G i, F i⟫_ℂ‖ := by
    calc
      (finrank ℂ H : ℝ) = ‖(finrank ℂ H : ℂ)‖ := by simp
      _ = ‖∑ i : Fin N, ⟪G i, F i⟫_ℂ‖ := by rw [htr]
      _ ≤ ∑ i : Fin N, ‖⟪G i, F i⟫_ℂ‖ := norm_sum_le _ _
  have hsum : ∑ i : Fin N, ‖⟪G i, F i⟫_ℂ‖ ≤ (N : ℝ) * specMaxError F G 1 := by
    calc
      ∑ i : Fin N, ‖⟪G i, F i⟫_ℂ‖ ≤ ∑ _i : Fin N, specMaxError F G 1 :=
          Finset.sum_le_sum fun i _ ↦ norm_inner_le_specMaxError_one F G i
      _ = (N : ℝ) * specMaxError F G 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact (div_le_iff₀' hNpos).mpr (hnorm.trans hsum)

/-- The optimal `1`-erasure spectral error `r^{(1)}` equals `finrank ℂ H / N`. -/
theorem specOptInf_one_eq_finrank_div {N : ℕ} (hN : 0 < N) (hle : finrank ℂ H ≤ N) :
    specOptInf H N 1 = (finrank ℂ H : ℝ) / N := by
  obtain ⟨F₀, G₀, hd₀, hmax₀⟩ := exists_dualPair_specMaxError_one_eq hN hle
  have hle_inf : (finrank ℂ H : ℝ) / N ≤ specOptInf H N 1 := by
    rw [specOptInf_succ]
    refine le_csInf ⟨_, ⟨(F₀, G₀), mem_specOptimalDualPairs_zero.mpr hd₀, rfl⟩⟩ ?_
    rintro r ⟨⟨F, G⟩, hp, rfl⟩
    exact finrank_div_le_specMaxError_one hN (mem_specOptimalDualPairs_zero.mp hp)
  have hinf_le : specOptInf H N 1 ≤ (finrank ℂ H : ℝ) / N := by
    rw [specOptInf_succ, ← hmax₀]
    refine csInf_le ⟨0, ?_⟩ ⟨(F₀, G₀), mem_specOptimalDualPairs_zero.mpr hd₀, rfl⟩
    rintro r ⟨p, _, rfl⟩
    exact specMaxError_nonneg p.1 p.2 1
  exact le_antisymm hinf_le hle_inf

/-- A pair `(F, G)` belongs to `\mathcal{R}^{(1)}` iff it is `1`-uniform. -/
theorem mem_specOptimalOne_iff_isOneUniform {N : ℕ} (hN : 0 < N) {F G : Fin N → H} :
    (F, G) ∈ SpecOptimalDualPairs H N 1 ↔ IsOneUniform F G := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  rw [mem_specOptimalDualPairs_succ, mem_specOptimalDualPairs_zero]
  constructor
  · rintro ⟨hd, hmax⟩
    have hle : finrank ℂ H ≤ N := finrank_le_card_of_isDualPair hd
    rw [specOptInf_one_eq_finrank_div hN hle] at hmax
    let q : ℝ := (finrank ℂ H : ℝ) / N
    have hre_le : ∀ i : Fin N, (⟪G i, F i⟫_ℂ).re ≤ q := fun i ↦
      (Complex.re_le_norm _).trans ((norm_inner_le_specMaxError_one F G i).trans_eq hmax)
    have hre_sum : ∑ i : Fin N, (⟪G i, F i⟫_ℂ).re = ∑ _i : Fin N, q := by
      have htr := congrArg Complex.re (trace_dualPair_inner_symm_eq_finrank hd)
      simp only [Complex.re_sum, Complex.natCast_re] at htr
      rw [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp [q, mul_div_cancel₀ _ hN0]
    have hre_eq : ∀ i : Fin N, (⟪G i, F i⟫_ℂ).re = q := fun i ↦ by
      have hsub : ∑ j : Fin N, (q - (⟪G j, F j⟫_ℂ).re) = 0 := by
        rw [Finset.sum_sub_distrib, hre_sum, sub_self]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sub_nonneg.mpr (hre_le j)).mp hsub i (Finset.mem_univ i)
      linarith
    rw [isOneUniform_iff_eq_div hN]
    refine ⟨hd, fun i ↦ ?_⟩
    have hnorm_sq : (⟪G i, F i⟫_ℂ).re ^ 2 + (⟪G i, F i⟫_ℂ).im ^ 2 ≤ q ^ 2 := by
      have hnorm : ‖⟪G i, F i⟫_ℂ‖ ≤ q := (norm_inner_le_specMaxError_one F G i).trans_eq hmax
      have hsq : ‖⟪G i, F i⟫_ℂ‖ ^ 2 ≤ q ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ⟪G i, F i⟫_ℂ]) hnorm
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hsq
      exact hsq
    have him0 : (⟪G i, F i⟫_ℂ).im = 0 := by
      rw [hre_eq i] at hnorm_sq
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    apply Complex.ext
    · exact hre_eq i
    · exact him0
  · intro h1
    have hd : IsDualPair F G := h1.isDualPair
    have hle : finrank ℂ H ≤ N := finrank_le_card_of_isDualPair hd
    refine ⟨hd, ?_⟩
    rw [specOptInf_one_eq_finrank_div hN hle, specMaxError_one_eq_sup' hN]
    have hnorm : ∀ i : Fin N, ‖⟪G i, F i⟫_ℂ‖ = (finrank ℂ H : ℝ) / N := fun i ↦ by
      rw [h1.inner_eq_div hN i, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    simp_rw [hnorm]
    exact Finset.sup'_const ⟨⟨0, hN⟩, Finset.mem_univ _⟩ ((finrank ℂ H : ℝ) / N)

/-! ### Two-Erasure Evaluation on `\mathcal{R}^{(1)}` -/

/-- Exact formula for `specMaxError F G 2` when `1 < N` and
`(F, G) ∈ SpecOptimalDualPairs H N 1`. -/
theorem specMaxError_two_of_mem_specOptimalOne {N : ℕ} (hN : 1 < N) {F G : Fin N → H}
    (h : (F, G) ∈ SpecOptimalDualPairs H N 1) :
    specMaxError F G 2 =
      sSup ((fun p : Fin N × Fin N ↦
        ‖(((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) +
          principalSqrt (⟪G p.2, F p.1⟫_ℂ * ⟪G p.1, F p.2⟫_ℂ)‖) ''
        {p : Fin N × Fin N | p.1 ≠ p.2}) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  have h1 : IsOneUniform F G := (mem_specOptimalOne_iff_isOneUniform hN0).mp h
  rw [specMaxError_def]
  congr 1
  ext r
  constructor
  · rintro ⟨Λ, hΛ, rfl⟩
    rw [Finset.mem_coe, mem_erasureSubsets_iff, Finset.card_eq_two] at hΛ
    rcases hΛ with ⟨i, j, hij, rfl⟩
    refine ⟨(i, j), hij, ?_⟩
    exact (spectralRadiusReal_erasureErrorOp_pair_of_isOneUniform hN0 h1 hij
      (principalSqrt_sq _) (principalSqrt_re_nonneg _)).symm
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    have hmem : ({i, j} : Finset (Fin N)) ∈ erasureSubsets N 2 := by
      rw [mem_erasureSubsets_iff, Finset.card_pair hij]
    refine ⟨{i, j}, hmem, ?_⟩
    exact spectralRadiusReal_erasureErrorOp_pair_of_isOneUniform hN0 h1 hij
      (principalSqrt_sq _) (principalSqrt_re_nonneg _)

/-- Universal square-root variant of `specMaxError_two_of_mem_specOptimalOne`. -/
theorem specMaxError_two_of_mem_specOptimalOne_eq_of_sq {N : ℕ} (hN : 1 < N) {F G : Fin N → H}
    (h : (F, G) ∈ SpecOptimalDualPairs H N 1) (w : Fin N → Fin N → ℂ)
    (hw : ∀ {i j}, i ≠ j → w i j ^ 2 = ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ)
    (hre : ∀ {i j}, i ≠ j → 0 ≤ (w i j).re) :
    specMaxError F G 2 =
      sSup ((fun p : Fin N × Fin N ↦
        ‖(((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) + w p.1 p.2‖) ''
        {p : Fin N × Fin N | p.1 ≠ p.2}) := by
  rw [specMaxError_two_of_mem_specOptimalOne hN h]
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, hp, ?_⟩
    dsimp only
    exact norm_ofReal_add_eq_principalSqrt (r := (finrank ℂ H : ℝ) / N) (hw hp) (hre hp)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, hp, ?_⟩
    dsimp only
    exact (norm_ofReal_add_eq_principalSqrt (r := (finrank ℂ H : ℝ) / N) (hw hp) (hre hp)).symm

private lemma norm_add_principalSqrt_le_specMaxError_two {N : ℕ} (hN : 1 < N)
    {F G : Fin N → H} (h : (F, G) ∈ SpecOptimalDualPairs H N 1) {i j : Fin N} (hij : i ≠ j) :
    ‖(((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) +
        principalSqrt (⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ)‖ ≤
      specMaxError F G 2 := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  have h1 : IsOneUniform F G := (mem_specOptimalOne_iff_isOneUniform hN0).mp h
  rw [← spectralRadiusReal_erasureErrorOp_pair_of_isOneUniform hN0 h1 hij
    (principalSqrt_sq _) (principalSqrt_re_nonneg _)]
  refine spectralRadiusReal_le_specMaxError F G ?_
  rw [mem_erasureSubsets_iff, Finset.card_pair hij]

/-! ### `2`-Erasure Spectral Optimality Lower Bound, Characterization, and Remarks -/

private lemma sum_offDiag_cross_eq {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (h1 : IsOneUniform F G) :
    ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, ⟪G p.2, F p.1⟫_ℂ * ⟪G p.1, F p.2⟫_ℂ =
      ((((finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / (N : ℝ)) : ℝ) : ℂ) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hdouble := sum_cross_dualPair_double_eq_finrank h1.isDualPair
  have hoff : ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, ⟪G p.2, F p.1⟫_ℂ * ⟪G p.1, F p.2⟫_ℂ =
      ∑ i : Fin N, ∑ j ∈ (Finset.univ : Finset (Fin N)).erase i,
        ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ := by
    have hfilt : (Finset.univ : Finset (Fin N)).offDiag =
        ((Finset.univ : Finset (Fin N)) ×ˢ Finset.univ).filter (fun p ↦ p.1 ≠ p.2) := by
      ext p; simp [Finset.mem_offDiag]
    rw [hfilt, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : (Finset.univ : Finset (Fin N)).erase i =
        (Finset.univ : Finset (Fin N)).filter (fun j ↦ i ≠ j) := by
      ext j; simp [Finset.mem_erase, ne_comm]
    rw [hrow, Finset.sum_filter]
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ =
      (∑ i : Fin N, ⟪G i, F i⟫_ℂ * ⟪G i, F i⟫_ℂ) +
        ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, ⟪G p.2, F p.1⟫_ℂ * ⟪G p.1, F p.2⟫_ℂ := by
    rw [hoff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      (Finset.add_sum_erase Finset.univ (fun j ↦ ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ)
        (Finset.mem_univ i)).symm
  have hdiag : ∑ i : Fin N, ⟪G i, F i⟫_ℂ * ⟪G i, F i⟫_ℂ =
      (N : ℂ) * (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ 2 := by
    have hterm : ∀ i : Fin N,
        ⟪G i, F i⟫_ℂ * ⟪G i, F i⟫_ℂ = (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ 2 := fun i ↦ by
      rw [h1.inner_eq_div hN i, sq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsplit, hdiag] at hdouble
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
      ⟪G p.2, F p.1⟫_ℂ * ⟪G p.1, F p.2⟫_ℂ =
      (finrank ℂ H : ℂ) - (N : ℂ) * (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ 2 :=
    eq_sub_of_add_eq' hdouble
  rw [hsum]
  push_cast
  field_simp [hN0]

private lemma sum_offDiag_cross_re_eq {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (h1 : IsOneUniform F G) :
    ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, (⟪G p.2, F p.1⟫_ℂ * ⟪G p.1, F p.2⟫_ℂ).re =
      (finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / (N : ℝ) := by
  have h := congrArg Complex.re (sum_offDiag_cross_eq hN h1)
  simpa only [Complex.re_sum, Complex.ofReal_re] using h

private lemma offDiag_card_cast (N : ℕ) (hN : 0 < N) :
    (((Finset.univ : Finset (Fin N)).offDiag.card : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
  have hcard : (Finset.univ : Finset (Fin N)).offDiag.card = N * (N - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.mul_sub_left_distrib, mul_one]
  rw [hcard, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]

private lemma offDiag_nonempty {N : ℕ} (hN : 1 < N) :
    (Finset.univ : Finset (Fin N)).offDiag.Nonempty := by
  refine ⟨(⟨0, Nat.zero_lt_of_lt hN⟩, ⟨1, hN⟩), ?_⟩
  simp [Finset.mem_offDiag, Fin.ext_iff]

private lemma le_specMaxError_two_of_mem_specOptimalOne {N : ℕ} (hlt : finrank ℂ H < N)
    {F G : Fin N → H} (h1 : (F, G) ∈ SpecOptimalDualPairs H N 1) :
    (finrank ℂ H : ℝ) / N +
        Real.sqrt ((finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) ≤
      specMaxError F G 2 := by
  rcases Nat.eq_zero_or_pos (finrank ℂ H) with hd0 | hdpos
  · simp [hd0, specMaxError_nonneg]
  · have hN : 1 < N := lt_of_le_of_lt hdpos hlt
    have hN0 : 0 < N := Nat.zero_lt_of_lt hN
    have hu : IsOneUniform F G := (mem_specOptimalOne_iff_isOneUniform hN0).mp h1
    let off := (Finset.univ : Finset (Fin N)).offDiag
    let f : Fin N × Fin N → ℝ := fun p ↦ (⟪G p.2, F p.1⟫_ℂ * ⟪G p.1, F p.2⟫_ℂ).re
    let c₀ : ℝ :=
      (finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))
    have hc₀_pos : 0 < c₀ := by
      have h1' : (0 : ℝ) < finrank ℂ H := Nat.cast_pos.mpr hdpos
      have h2' : (0 : ℝ) < (N : ℝ) - finrank ℂ H := sub_pos.mpr (Nat.cast_lt.mpr hlt)
      have h3' : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
      exact div_pos (mul_pos h1' h2') (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hN0)) h3')
    have hsum_f : ∑ p ∈ off, f p = (off.card : ℝ) * c₀ := by
      rw [sum_offDiag_cross_re_eq hN0 hu, offDiag_card_cast N hN0]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
      have hN1_ne : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN.ne')
      dsimp [c₀]
      field_simp [hN_ne, hN1_ne]
    obtain ⟨p₀, hp₀, hp₀_max⟩ := Finset.exists_max_image off f (offDiag_nonempty hN)
    have hc₀_le : c₀ ≤ f p₀ := by
      have hcard_pos : (0 : ℝ) < off.card := by
        rw [offDiag_card_cast N hN0]
        exact mul_pos (Nat.cast_pos.mpr hN0) (sub_pos.mpr (by exact_mod_cast hN))
      have hle_sum : (off.card : ℝ) * c₀ ≤ (off.card : ℝ) * f p₀ := by
        calc
          (off.card : ℝ) * c₀ = ∑ p ∈ off, f p := hsum_f.symm
          _ ≤ ∑ _p ∈ off, f p₀ := Finset.sum_le_sum fun p hp ↦ hp₀_max p hp
          _ = (off.card : ℝ) * f p₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_iff_right₀ hcard_pos).mp hle_sum
    have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_offDiag.mp hp₀).2.2
    let w := principalSqrt (⟪G p₀.2, F p₀.1⟫_ℂ * ⟪G p₀.1, F p₀.2⟫_ℂ)
    calc
      (finrank ℂ H : ℝ) / N + Real.sqrt c₀
          ≤ (finrank ℂ H : ℝ) / N + Real.sqrt (f p₀) :=
              add_le_add_right (Real.sqrt_le_sqrt hc₀_le) _
      _ ≤ (finrank ℂ H : ℝ) / N + w.re :=
            add_le_add_right
              (sqrt_re_le_re_of_sq_eq (principalSqrt_sq _) (principalSqrt_re_nonneg _)) _
      _ = ((((finrank ℂ H : ℝ) / N : ℝ) : ℂ) + w).re := by simp
      _ ≤ ‖(((finrank ℂ H : ℝ) / N : ℝ) : ℂ) + w‖ := Complex.re_le_norm _
      _ ≤ specMaxError F G 2 :=
            norm_add_principalSqrt_le_specMaxError_two hN h1 hp₀_ne

/-- Lower bound for `r^{(2)}` when `finrank ℂ H < N`. -/
theorem le_specOptInf_two {N : ℕ} (hlt : finrank ℂ H < N) :
    (finrank ℂ H : ℝ) / N +
        Real.sqrt ((finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) ≤
      specOptInf H N 2 := by
  have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hmem₀ : (explicitOptimalLeft H N, explicitOptimalRight H N) ∈
      SpecOptimalDualPairs H N 1 :=
    (mem_specOptimalOne_iff_isOneUniform hN0).mpr (explicitOptimal_isOneUniform hN0 hlt.le)
  rw [specOptInf_succ]
  refine le_csInf ⟨_, ⟨_, hmem₀, rfl⟩⟩ ?_
  rintro r ⟨⟨F, G⟩, h1, rfl⟩
  exact le_specMaxError_two_of_mem_specOptimalOne hlt h1

/-- Exact `2`-erasure spectral error of any `2`-uniform dual pair when `1 < N`. -/
theorem specMaxError_two_of_isTwoUniform {N : ℕ} (hN : 1 < N) {F G : Fin N → H}
    (h2 : IsTwoUniform F G) :
    specMaxError F G 2 =
      (finrank ℂ H : ℝ) / N +
        Real.sqrt ((finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) /
          ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  have h1 : (F, G) ∈ SpecOptimalDualPairs H N 1 :=
    (mem_specOptimalOne_iff_isOneUniform hN0).mpr h2.isOneUniform
  have hle : finrank ℂ H ≤ N := finrank_le_card_of_isDualPair h2.isOneUniform.isDualPair
  let c₀ : ℝ :=
    (finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))
  have hc₀_nn : 0 ≤ c₀ := by
    have hsub : (0 : ℝ) ≤ (N : ℝ) - finrank ℂ H := sub_nonneg.mpr (Nat.cast_le.mpr hle)
    have hsub1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN.le)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hsub)
      (mul_nonneg (sq_nonneg _) hsub1)
  have hr_nn : (0 : ℝ) ≤ (finrank ℂ H : ℝ) / N :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [specMaxError_two_of_mem_specOptimalOne hN h1]
  have hset : ((fun p : Fin N × Fin N ↦
      ‖(((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) +
        principalSqrt (⟪G p.2, F p.1⟫_ℂ * ⟪G p.1, F p.2⟫_ℂ)‖) ''
      {p : Fin N × Fin N | p.1 ≠ p.2}) = {(finrank ℂ H : ℝ) / N + Real.sqrt c₀} := by
    ext r
    constructor
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      dsimp only
      rw [Set.mem_singleton_iff, h2.cross_inner_eq hN hij]
      exact norm_ofReal_add_principalSqrt_ofReal hr_nn hc₀_nn
    · intro hr
      rw [Set.mem_singleton_iff] at hr
      obtain ⟨p₀, hp₀⟩ := offDiag_nonempty hN
      have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_offDiag.mp hp₀).2.2
      refine ⟨p₀, hp₀_ne, ?_⟩
      dsimp only
      rw [h2.cross_inner_eq hN hp₀_ne, norm_ofReal_add_principalSqrt_ofReal hr_nn hc₀_nn, hr]
  rw [hset, csSup_singleton]

private lemma inner_dualPair_eq_ite_of_finrank_eq {N : ℕ} (hN : finrank ℂ H = N)
    {F G : Fin N → H} (h : IsDualPair F G) (i j : Fin N) :
    ⟪G j, F i⟫_ℂ = if i = j then 1 else 0 := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range F) :=
    (FiniteFrame.isFrame_iff_span_range_eq_top.mp h.isFrame_left).ge
  have hcard : Fintype.card (Fin N) = finrank ℂ H := by simp [hN]
  have hli : LinearIndependent ℂ F :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard
  let c : Fin N → ℂ := fun k ↦ ⟪G k, F i⟫_ℂ - if i = k then 1 else 0
  have hsum : ∑ k : Fin N, c k • F k = 0 := by
    simp only [c, sub_smul, Finset.sum_sub_distrib, h.sum_right_smul_left (F i)]
    have hite : ∑ k : Fin N, (if i = k then (1 : ℂ) else 0) • F k = F i := by
      simp [ite_smul]
    rw [hite, sub_self]
  have hc := Fintype.linearIndependent_iff.mp hli c hsum j
  exact sub_eq_zero.mp hc

/-- Characterization of `2`-uniformity for `1`-erasure optimal pairs when `1 < N` and
`finrank ℂ H ≤ N`. -/
theorem specMaxError_two_eq_iff_isTwoUniform {N : ℕ} (hN : 1 < N) (hle : finrank ℂ H ≤ N)
    {F G : Fin N → H} (h1 : (F, G) ∈ SpecOptimalDualPairs H N 1) :
    specMaxError F G 2 =
        (finrank ℂ H : ℝ) / N +
          Real.sqrt ((finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) /
            ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) ↔
      IsTwoUniform F G := by
  constructor
  · intro heq
    have hN0 : 0 < N := Nat.zero_lt_of_lt hN
    have hu : IsOneUniform F G := (mem_specOptimalOne_iff_isOneUniform hN0).mp h1
    rcases Nat.eq_zero_or_pos (finrank ℂ H) with hd0 | hdpos
    · have hsub : Subsingleton H := Module.finrank_zero_iff.mp hd0
      refine ⟨hu, 0, fun i j _ ↦ ?_⟩
      simp [Subsingleton.elim (F i) 0]
    · rcases lt_or_eq_of_le hle with hlt | heq_dim
      · let off := (Finset.univ : Finset (Fin N)).offDiag
        let z : Fin N × Fin N → ℂ := fun p ↦ ⟪G p.2, F p.1⟫_ℂ * ⟪G p.1, F p.2⟫_ℂ
        let c₀ : ℝ :=
          (finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))
        have hc₀_pos : 0 < c₀ := by
          have h1' : (0 : ℝ) < finrank ℂ H := Nat.cast_pos.mpr hdpos
          have h2' : (0 : ℝ) < (N : ℝ) - finrank ℂ H := sub_pos.mpr (Nat.cast_lt.mpr hlt)
          have h3' : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
          exact div_pos (mul_pos h1' h2') (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hN0)) h3')
        have hre_le : ∀ p ∈ off, (z p).re ≤ c₀ := by
          intro p hp
          by_contra hgt
          rw [not_le] at hgt
          have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
          have hlt_sqrt : Real.sqrt c₀ < Real.sqrt (z p).re :=
            Real.sqrt_lt_sqrt hc₀_pos.le hgt
          have hle_re : Real.sqrt (z p).re ≤ (principalSqrt (z p)).re :=
            sqrt_re_le_re_of_sq_eq (principalSqrt_sq _) (principalSqrt_re_nonneg _)
          have hlt_norm : (finrank ℂ H : ℝ) / N + Real.sqrt c₀ <
              ‖(((finrank ℂ H : ℝ) / N : ℝ) : ℂ) + principalSqrt (z p)‖ := by
            calc
              (finrank ℂ H : ℝ) / N + Real.sqrt c₀
                  < (finrank ℂ H : ℝ) / N + Real.sqrt (z p).re := add_lt_add_right hlt_sqrt _
              _ ≤ (finrank ℂ H : ℝ) / N + (principalSqrt (z p)).re :=
                    add_le_add_right hle_re _
              _ = ((((finrank ℂ H : ℝ) / N : ℝ) : ℂ) + principalSqrt (z p)).re := by simp
              _ ≤ ‖(((finrank ℂ H : ℝ) / N : ℝ) : ℂ) + principalSqrt (z p)‖ :=
                    Complex.re_le_norm _
          have hle_max := norm_add_principalSqrt_le_specMaxError_two hN h1 hp_ne
          linarith
        have hre_sum : ∑ p ∈ off, (z p).re = ∑ _p ∈ off, c₀ := by
          rw [sum_offDiag_cross_re_eq hN0 hu, Finset.sum_const, nsmul_eq_mul,
            offDiag_card_cast N hN0]
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
          have hN1_ne : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN.ne')
          dsimp [c₀]
          field_simp [hN_ne, hN1_ne]
        have hre_eq : ∀ p ∈ off, (z p).re = c₀ := fun p hp ↦ by
          have hsub : ∑ q ∈ off, (c₀ - (z q).re) = 0 := by
            rw [Finset.sum_sub_distrib, hre_sum, sub_self]
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
            sub_nonneg.mpr (hre_le q hq)).mp hsub p hp
          linarith
        have him_eq : ∀ p ∈ off, (z p).im = 0 := fun p hp ↦ by
          by_contra him0
          have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
          have hz_re_pos : 0 < (z p).re := by rw [hre_eq p hp]; exact hc₀_pos
          have hlt_re : Real.sqrt (z p).re < (principalSqrt (z p)).re :=
            sqrt_re_lt_re_of_sq_eq (principalSqrt_sq _) (principalSqrt_re_nonneg _)
              hz_re_pos him0
          have hlt_norm : (finrank ℂ H : ℝ) / N + Real.sqrt c₀ <
              ‖(((finrank ℂ H : ℝ) / N : ℝ) : ℂ) + principalSqrt (z p)‖ := by
            calc
              (finrank ℂ H : ℝ) / N + Real.sqrt c₀
                  = (finrank ℂ H : ℝ) / N + Real.sqrt (z p).re := by rw [hre_eq p hp]
              _ < (finrank ℂ H : ℝ) / N + (principalSqrt (z p)).re := add_lt_add_right hlt_re _
              _ = ((((finrank ℂ H : ℝ) / N : ℝ) : ℂ) + principalSqrt (z p)).re := by simp
              _ ≤ ‖(((finrank ℂ H : ℝ) / N : ℝ) : ℂ) + principalSqrt (z p)‖ :=
                    Complex.re_le_norm _
          have hle_max := norm_add_principalSqrt_le_specMaxError_two hN h1 hp_ne
          linarith
        refine ⟨hu, (c₀ : ℂ), fun i j hij ↦ ?_⟩
        have hp : (i, j) ∈ off := Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
        apply Complex.ext
        · exact hre_eq (i, j) hp
        · exact him_eq (i, j) hp
      · refine ⟨hu, 0, fun i j hij ↦ ?_⟩
        rw [inner_dualPair_eq_ite_of_finrank_eq heq_dim hu.isDualPair i j]
        simp [hij]
  · intro h2
    exact specMaxError_two_of_isTwoUniform hN h2

/-- When `finrank ℂ H < N` and a `2`-uniform dual pair exists, `r^{(2)}` attains the lower bound
`(n / N) + Real.sqrt (n * (N - n) / (N^2 * (N - 1)))`. -/
theorem specOptInf_two_eq_of_exists_isTwoUniform {N : ℕ} (hlt : finrank ℂ H < N)
    (hex : ∃ p : (Fin N → H) × (Fin N → H), IsTwoUniform p.1 p.2) :
    specOptInf H N 2 =
      (finrank ℂ H : ℝ) / N +
        Real.sqrt ((finrank ℂ H : ℝ) * ((N : ℝ) - finrank ℂ H) /
          ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) := by
  rcases Nat.eq_zero_or_pos (finrank ℂ H) with hd0 | hdpos
  · have hsub : Subsingleton H := Module.finrank_zero_iff.mp hd0
    rcases Nat.lt_or_ge N 2 with hNlt2 | hN2
    · have hN1 : N = 1 := by omega
      subst hN1
      have hmax0 : ∀ F G : Fin 1 → H, specMaxError F G 2 = 0 := fun F G ↦
        specMaxError_of_lt F G (by omega)
      have hinf0 : specOptInf H 1 2 = 0 := by
        obtain ⟨⟨F₀, G₀⟩, h2₀⟩ := hex
        have h1₀ : (F₀, G₀) ∈ SpecOptimalDualPairs H 1 1 :=
          (mem_specOptimalOne_iff_isOneUniform one_pos).mpr h2₀.isOneUniform
        exact le_antisymm (by simpa [hmax0 F₀ G₀] using specOptInf_le_specMaxError h1₀)
          (specOptInf_nonneg 1 2)
      simp [hd0, hinf0]
    · obtain ⟨⟨F₀, G₀⟩, h2₀⟩ := hex
      have h1₀ : (F₀, G₀) ∈ SpecOptimalDualPairs H N 1 :=
        (mem_specOptimalOne_iff_isOneUniform (by omega)).mpr h2₀.isOneUniform
      have hle_inf := le_specOptInf_two hlt
      have hinf_le := (specOptInf_le_specMaxError h1₀).trans_eq
        (specMaxError_two_of_isTwoUniform hN2 h2₀)
      exact le_antisymm hinf_le hle_inf
  · have hN : 1 < N := lt_of_le_of_lt hdpos hlt
    have hN0 : 0 < N := Nat.zero_lt_of_lt hN
    obtain ⟨⟨F₀, G₀⟩, h2₀⟩ := hex
    have h1₀ : (F₀, G₀) ∈ SpecOptimalDualPairs H N 1 :=
      (mem_specOptimalOne_iff_isOneUniform hN0).mpr h2₀.isOneUniform
    exact le_antisymm
      ((specOptInf_le_specMaxError h1₀).trans_eq (specMaxError_two_of_isTwoUniform hN h2₀))
      (le_specOptInf_two hlt)

/-- When `finrank ℂ H < N` and a `2`-uniform dual pair exists, `\mathcal{R}^{(2)}` consists
precisely of the `2`-uniform dual pairs. -/
theorem mem_specOptimalTwo_iff_isTwoUniform {N : ℕ} (hlt : finrank ℂ H < N)
    (hex : ∃ p : (Fin N → H) × (Fin N → H), IsTwoUniform p.1 p.2) {F G : Fin N → H} :
    (F, G) ∈ SpecOptimalDualPairs H N 2 ↔ IsTwoUniform F G := by
  have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hlt
  rw [mem_specOptimalDualPairs_succ, mem_specOptimalOne_iff_isOneUniform hN0,
    specOptInf_two_eq_of_exists_isTwoUniform hlt hex]
  rcases Nat.eq_zero_or_pos (finrank ℂ H) with hd0 | hdpos
  · have hsub : Subsingleton H := Module.finrank_zero_iff.mp hd0
    have htwo : IsTwoUniform F G := by
      refine ⟨⟨⟨?_, fun f ↦ Subsingleton.elim _ _⟩, 0, fun i ↦ ?_⟩, 0, fun i j _ ↦ ?_⟩
      · rw [FiniteFrame.isFrame_iff_span_range_eq_top, eq_top_iff]
        intro f _
        rw [Subsingleton.elim f 0]
        exact Submodule.zero_mem _
      · simp [Subsingleton.elim (F i) 0]
      · simp [Subsingleton.elim (F i) 0]
    have hmax0 : specMaxError F G 2 = 0 := by
      rcases lt_or_ge N 2 with hNlt2 | hN2
      · exact specMaxError_of_lt F G hNlt2
      · simpa [hd0] using specMaxError_two_of_isTwoUniform hN2 htwo
    rw [hd0, hmax0]
    simp only [Nat.cast_zero, zero_div, zero_mul, Real.sqrt_zero, add_zero, and_true]
    exact ⟨fun _ ↦ htwo, fun h ↦ h.isOneUniform⟩
  · have hN : 1 < N := lt_of_le_of_lt hdpos hlt
    constructor
    · rintro ⟨hu, hmax⟩
      have h1 : (F, G) ∈ SpecOptimalDualPairs H N 1 :=
        (mem_specOptimalOne_iff_isOneUniform hN0).mpr hu
      exact (specMaxError_two_eq_iff_isTwoUniform hN hlt.le h1).mp hmax
    · intro h2
      refine ⟨h2.isOneUniform, specMaxError_two_of_isTwoUniform hN h2⟩

/-- When `finrank ℂ H = N`, every dual pair `(F, G)` belongs to `\mathcal{R}^{(2)}`. -/
theorem mem_specOptimalTwo_of_finrank_eq {N : ℕ} (hN : finrank ℂ H = N) {F G : Fin N → H}
    (h : IsDualPair F G) : (F, G) ∈ SpecOptimalDualPairs H N 2 := by
  have hall1 : ∀ p : (Fin N → H) × (Fin N → H), IsDualPair p.1 p.2 →
      ∀ i j : Fin N, ⟪p.2 j, p.1 i⟫_ℂ = if i = j then 1 else 0 :=
    fun p hp i j ↦ inner_dualPair_eq_ite_of_finrank_eq hN hp i j
  rcases Nat.lt_or_ge N 2 with hNlt2 | hN2
  · interval_cases N
    · rw [mem_specOptimalDualPairs_succ, mem_specOptimalDualPairs_succ,
        mem_specOptimalDualPairs_zero]
      have hmax1 : ∀ p : (Fin 0 → H) × (Fin 0 → H), specMaxError p.1 p.2 1 = 0 :=
        fun p ↦ specMaxError_of_lt p.1 p.2 one_pos
      have hmax2 : ∀ p : (Fin 0 → H) × (Fin 0 → H), specMaxError p.1 p.2 2 = 0 :=
        fun p ↦ specMaxError_of_lt p.1 p.2 two_pos
      have hinf1 : specOptInf H 0 1 = 0 := by
        rw [specOptInf_succ]
        have himg : ((fun p : (Fin 0 → H) × (Fin 0 → H) ↦ specMaxError p.1 p.2 1) ''
            SpecOptimalDualPairs H 0 0) = {0} := by
          ext r
          constructor
          · rintro ⟨p, _, rfl⟩; simp [hmax1 p]
          · intro hr; rw [Set.mem_singleton_iff] at hr
            exact ⟨(F, G), mem_specOptimalDualPairs_zero.mpr h, (hmax1 _).trans hr.symm⟩
        rw [himg, csInf_singleton]
      have hinf2 : specOptInf H 0 2 = 0 := by
        rw [specOptInf_succ]
        have himg : ((fun p : (Fin 0 → H) × (Fin 0 → H) ↦ specMaxError p.1 p.2 2) ''
            SpecOptimalDualPairs H 0 1) = {0} := by
          ext r
          constructor
          · rintro ⟨p, _, rfl⟩; simp [hmax2 p]
          · intro hr; rw [Set.mem_singleton_iff] at hr
            refine ⟨(F, G), ?_, (hmax2 _).trans hr.symm⟩
            rw [mem_specOptimalDualPairs_succ, mem_specOptimalDualPairs_zero]
            exact ⟨h, (hmax1 _).trans hinf1.symm⟩
        rw [himg, csInf_singleton]
      exact ⟨⟨h, (hmax1 _).trans hinf1.symm⟩, (hmax2 _).trans hinf2.symm⟩
    · have hu : IsOneUniform F G := by
        refine ⟨h, 1, fun i ↦ ?_⟩
        simpa using hall1 (F, G) h i i
      have hmem1 : (F, G) ∈ SpecOptimalDualPairs H 1 1 :=
        (mem_specOptimalOne_iff_isOneUniform one_pos).mpr hu
      rw [mem_specOptimalDualPairs_succ]
      refine ⟨hmem1, ?_⟩
      have hmax2 : ∀ p : (Fin 1 → H) × (Fin 1 → H), specMaxError p.1 p.2 2 = 0 :=
        fun p ↦ specMaxError_of_lt p.1 p.2 (by omega)
      have hinf2 : specOptInf H 1 2 = 0 := by
        rw [specOptInf_succ]
        have himg : ((fun p : (Fin 1 → H) × (Fin 1 → H) ↦ specMaxError p.1 p.2 2) ''
            SpecOptimalDualPairs H 1 1) = {0} := by
          ext r
          constructor
          · rintro ⟨p, _, rfl⟩; simp [hmax2 p]
          · intro hr; rw [Set.mem_singleton_iff] at hr
            exact ⟨(F, G), hmem1, (hmax2 _).trans hr.symm⟩
        rw [himg, csInf_singleton]
      exact (hmax2 (F, G)).trans hinf2.symm
  · have hN0 : 0 < N := lt_of_lt_of_le (by omega) hN2
    have h2_of_dp : ∀ (A B : Fin N → H), IsDualPair A B → IsTwoUniform A B := fun A B hAB ↦
      ⟨⟨hAB, 1, fun i ↦ by simpa using hall1 (A, B) hAB i i⟩,
        0, fun i j hij ↦ by
          rw [hall1 (A, B) hAB i j]
          simp [hij]⟩
    have hmem1 : (F, G) ∈ SpecOptimalDualPairs H N 1 :=
      (mem_specOptimalOne_iff_isOneUniform hN0).mpr (h2_of_dp F G h).isOneUniform
    have hval : ∀ (A B : Fin N → H), IsDualPair A B → specMaxError A B 2 = 1 := fun A B hAB ↦ by
      have h1_ab : (A, B) ∈ SpecOptimalDualPairs H N 1 :=
        (mem_specOptimalOne_iff_isOneUniform hN0).mpr (h2_of_dp A B hAB).isOneUniform
      have hconst := (specMaxError_two_eq_iff_isTwoUniform hN2 hN.le h1_ab).mpr (h2_of_dp A B hAB)
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
      simpa [hN, div_self hN_ne] using hconst
    rw [mem_specOptimalDualPairs_succ]
    refine ⟨hmem1, ?_⟩
    have himg : ((fun p : (Fin N → H) × (Fin N → H) ↦ specMaxError p.1 p.2 2) ''
        SpecOptimalDualPairs H N 1) = {1} := by
      ext r
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact Set.mem_singleton_iff.mpr (hval p.1 p.2 (isDualPair_of_mem_specOptimalDualPairs hp))
      · intro hr
        rw [Set.mem_singleton_iff] at hr
        exact ⟨(F, G), hmem1, (hval F G h).trans hr.symm⟩
    rw [specOptInf_succ, himg, csInf_singleton, hval F G h]

/-! ### `(n + 1, n)` Existence, Equiangular Canonical Parseval Frames, and Invertible Invariance -/

/-- For every finite-dimensional Hilbert space `H` of dimension `n = finrank ℂ H`, there exists a
`2`-erasure spectrally optimal `(n + 1, n)` dual pair. -/
theorem exists_succ_mem_specOptimalTwo :
    ∃ F G : Fin (finrank ℂ H + 1) → H,
      (F, G) ∈ SpecOptimalDualPairs H (finrank ℂ H + 1) 2 := by
  let F₀ := explicitOptimalLeft H (finrank ℂ H + 1)
  let G₀ := explicitOptimalRight H (finrank ℂ H + 1)
  have h2 : IsTwoUniform F₀ G₀ := explicitOptimal_succ_isTwoUniform (H := H)
  exact ⟨F₀, G₀,
    (mem_specOptimalTwo_iff_isTwoUniform (Nat.lt_succ_self (finrank ℂ H)) ⟨(F₀, G₀), h2⟩).mpr h2⟩

section CompleteSection4

local instance instCompleteSpec : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- If the canonical Parseval frame of `F` is equiangular, then `(F, canonicalDual ℂ F)` is
`2`-erasure spectrally optimal. -/
theorem canonicalDual_mem_specOptimalTwo_of_isEquiangular {N : ℕ} (hN : 0 < N)
    {F : Fin N → H} (hF : FiniteFrame.IsFrame ℂ F)
    (heq : IsEquiangular (FiniteFrame.canonicalParseval ℂ F)) :
    (F, FiniteFrame.canonicalDual ℂ F) ∈ SpecOptimalDualPairs H N 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let P := FiniteFrame.canonicalParseval ℂ F
  let G := FiniteFrame.canonicalDual ℂ F
  have hd : IsDualPair F G := isDualPair_canonicalDual hF
  have hle : finrank ℂ H ≤ N := finrank_le_card_of_isDualPair hd
  rcases lt_or_eq_of_le hle with hlt | hdim
  · have hP : FiniteFrame.IsEqualNormParseval ℂ P :=
      ⟨hF.isParseval_canonicalParseval, heq.isEqualNorm⟩
    have hdiag : ∀ i : Fin N, ⟪G i, F i⟫_ℂ = (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      intro i
      have h1 : ((‖P i‖ ^ 2 : ℝ) : ℂ) = ⟪F i, G i⟫_ℂ := by
        simpa only [P, G, Complex.ofReal_pow] using norm_canonicalParseval_sq_eq_inner F i
      have h2 : ‖P i‖ ^ 2 = (finrank ℂ H : ℝ) / (N : ℝ) := by
        simpa using hP.norm_sq_eq_finrank_div_card i
      rw [← inner_conj_symm (G i) (F i), ← h1, Complex.conj_ofReal, h2]
    have h1 : IsOneUniform F G := (isOneUniform_iff_eq_div hN).mpr ⟨hd, hdiag⟩
    obtain ⟨c, hc⟩ := heq.2
    have h2 : IsTwoUniform F G := by
      refine ⟨h1, ((c ^ 2 : ℝ) : ℂ), fun i j hij ↦ ?_⟩
      have hij' : ⟪P i, P j⟫_ℂ = ⟪F i, G j⟫_ℂ :=
        inner_canonicalParseval_eq_inner_canonicalDual F i j
      have hji' : ⟪P j, P i⟫_ℂ = ⟪F j, G i⟫_ℂ :=
        inner_canonicalParseval_eq_inner_canonicalDual F j i
      have hmul : ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ = ((‖⟪P i, P j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm (G j) (F i), ← inner_conj_symm (G i) (F j), ← hij', ← hji',
          ← inner_conj_symm (P j) (P i), Complex.conj_conj, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      rw [hmul, hc i j hij]
    exact (mem_specOptimalTwo_iff_isTwoUniform hlt ⟨(F, G), h2⟩).mpr h2
  · exact mem_specOptimalTwo_of_finrank_eq hdim hd

/-- If `(F, canonicalDual ℂ F)` is `2`-erasure spectrally optimal and a `2`-uniform dual pair
exists for `H`, then the canonical Parseval frame of `F` is equiangular. -/
theorem isEquiangular_canonicalParseval_of_mem_specOptimalTwo {N : ℕ} (hN : 0 < N)
    {F : Fin N → H} (hF : FiniteFrame.IsFrame ℂ F)
    (hopt : (F, FiniteFrame.canonicalDual ℂ F) ∈ SpecOptimalDualPairs H N 2)
    (hex : ∃ p : (Fin N → H) × (Fin N → H), IsTwoUniform p.1 p.2) :
    IsEquiangular (FiniteFrame.canonicalParseval ℂ F) := by
  let P := FiniteFrame.canonicalParseval ℂ F
  let G := FiniteFrame.canonicalDual ℂ F
  have hd : IsDualPair F G := isDualPair_canonicalDual hF
  have hle : finrank ℂ H ≤ N := finrank_le_card_of_isDualPair hd
  have hij_sq : ∀ i j : Fin N,
      ((‖⟪P i, P j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ := fun i j ↦ by
    have hij' : ⟪P i, P j⟫_ℂ = ⟪F i, G j⟫_ℂ :=
      inner_canonicalParseval_eq_inner_canonicalDual F i j
    have hji' : ⟪P j, P i⟫_ℂ = ⟪F j, G i⟫_ℂ :=
      inner_canonicalParseval_eq_inner_canonicalDual F j i
    symm
    rw [← inner_conj_symm (G j) (F i), ← inner_conj_symm (G i) (F j), ← hij', ← hji',
      ← inner_conj_symm (P j) (P i), Complex.conj_conj, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rcases lt_or_eq_of_le hle with hlt | hdim
  · have h2 : IsTwoUniform F G := (mem_specOptimalTwo_iff_isTwoUniform hlt hex).mp hopt
    have hnorm : FiniteFrame.IsEqualNorm P := by
      rw [FiniteFrame.isEqualNorm_iff_norm_sq]
      intro i j
      have hi : ((‖P i‖ ^ 2 : ℝ) : ℂ) = ⟪F i, G i⟫_ℂ := by
        simpa only [P, G, Complex.ofReal_pow] using norm_canonicalParseval_sq_eq_inner F i
      have hj : ((‖P j‖ ^ 2 : ℝ) : ℂ) = ⟪F j, G j⟫_ℂ := by
        simpa only [P, G, Complex.ofReal_pow] using norm_canonicalParseval_sq_eq_inner F j
      have hEq : ((‖P i‖ ^ 2 : ℝ) : ℂ) = ((‖P j‖ ^ 2 : ℝ) : ℂ) := by
        rw [hi, hj, h2.isOneUniform.inner_symm_eq_div hN i,
          h2.isOneUniform.inner_symm_eq_div hN j]
      exact Complex.ofReal_injective hEq
    obtain ⟨c, hc⟩ := h2.2
    refine ⟨hnorm, Real.sqrt c.re, fun i j hij ↦ ?_⟩
    have hsq : ‖⟪P i, P j⟫_ℂ‖ ^ 2 = c.re := by
      have h := congrArg Complex.re (hij_sq i j)
      rw [hc i j hij, Complex.ofReal_re] at h
      exact h
    change ‖⟪P i, P j⟫_ℂ‖ = Real.sqrt c.re
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  · have hnorm : FiniteFrame.IsEqualNorm P := by
      rw [FiniteFrame.isEqualNorm_iff_norm_sq]
      intro i j
      have hi : ((‖P i‖ ^ 2 : ℝ) : ℂ) = ⟪F i, G i⟫_ℂ := by
        simpa only [P, G, Complex.ofReal_pow] using norm_canonicalParseval_sq_eq_inner F i
      have hj : ((‖P j‖ ^ 2 : ℝ) : ℂ) = ⟪F j, G j⟫_ℂ := by
        simpa only [P, G, Complex.ofReal_pow] using norm_canonicalParseval_sq_eq_inner F j
      have hgi : ⟪F i, G i⟫_ℂ = 1 := by
        rw [← inner_conj_symm (F i) (G i), inner_dualPair_eq_ite_of_finrank_eq hdim hd i i]
        simp
      have hgj : ⟪F j, G j⟫_ℂ = 1 := by
        rw [← inner_conj_symm (F j) (G j), inner_dualPair_eq_ite_of_finrank_eq hdim hd j j]
        simp
      exact Complex.ofReal_injective (by rw [hi, hj, hgi, hgj])
    refine ⟨hnorm, 0, fun i j hij ↦ ?_⟩
    have hsq : ((‖⟪P i, P j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [hij_sq i j, inner_dualPair_eq_ite_of_finrank_eq hdim hd i j]
      simp [hij]
    have hnorm0 : ‖⟪P i, P j⟫_ℂ‖ = 0 := eq_zero_of_pow_eq_zero (Complex.ofReal_eq_zero.mp hsq)
    exact hnorm0

private lemma specMaxError_one_comp_continuousLinearEquiv {N : ℕ} (T : H ≃L[ℂ] H)
    (F G : Fin N → H) :
    specMaxError (fun i ↦ T (F i))
        (fun i ↦ ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G i)) 1 =
      specMaxError F G 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [specMaxError_of_lt _ _ one_pos]
  · rw [specMaxError_one_eq_sup' hN, specMaxError_one_eq_sup' hN]
    refine Finset.sup'_congr ⟨⟨0, hN⟩, Finset.mem_univ _⟩ rfl fun i _ ↦ ?_
    rw [inner_adjoint_symm_continuousLinearEquiv T (G i) (F i)]

private lemma spectralRadiusReal_pair_comp_continuousLinearEquiv {N : ℕ} (T : H ≃L[ℂ] H)
    (F G : Fin N → H) {i j : Fin N} (hij : i ≠ j) :
    spectralRadiusReal
        (erasureErrorOp (fun k ↦ T (F k))
          (fun k ↦ ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G k)) {i, j}) =
      spectralRadiusReal (erasureErrorOp F G {i, j}) := by
  let tr : ℂ := ⟪F i, G i⟫_ℂ + ⟪F j, G j⟫_ℂ
  let det : ℂ := ⟪F i, G i⟫_ℂ * ⟪F j, G j⟫_ℂ - ⟪F i, G j⟫_ℂ * ⟪F j, G i⟫_ℂ
  obtain ⟨d, hd2, _⟩ := exists_sq_eq_and_re_nonneg (tr ^ 2 - 4 * det)
  let μ₁ : ℂ := (tr + d) / 2
  let μ₂ : ℂ := (tr - d) / 2
  have htr : μ₁ + μ₂ = ⟪F i, G i⟫_ℂ + ⟪F j, G j⟫_ℂ := by
    dsimp only [μ₁, μ₂, tr]; ring
  have hdet : μ₁ * μ₂ = ⟪F i, G i⟫_ℂ * ⟪F j, G j⟫_ℂ - ⟪F i, G j⟫_ℂ * ⟪F j, G i⟫_ℂ := by
    dsimp only [μ₁, μ₂]
    calc
      ((tr + d) / 2) * ((tr - d) / 2) = (tr ^ 2 - d ^ 2) / 4 := by ring
      _ = (tr ^ 2 - (tr ^ 2 - 4 * det)) / 4 := by rw [hd2]
      _ = det := by ring
  have htr' : μ₁ + μ₂ =
      ⟪T (F i), ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G i)⟫_ℂ +
        ⟪T (F j), ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G j)⟫_ℂ := by
    simp only [inner_continuousLinearEquiv_adjoint_symm]; exact htr
  have hdet' : μ₁ * μ₂ =
      ⟪T (F i), ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G i)⟫_ℂ *
          ⟪T (F j), ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G j)⟫_ℂ -
        ⟪T (F i), ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G j)⟫_ℂ *
          ⟪T (F j), ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G i)⟫_ℂ := by
    simp only [inner_continuousLinearEquiv_adjoint_symm]; exact hdet
  rw [spectralRadiusReal_erasureErrorOp_pair _ _ hij htr' hdet',
    spectralRadiusReal_erasureErrorOp_pair F G hij htr hdet]

private lemma specMaxError_two_comp_continuousLinearEquiv {N : ℕ} (T : H ≃L[ℂ] H)
    (F G : Fin N → H) :
    specMaxError (fun i ↦ T (F i))
        (fun i ↦ ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G i)) 2 =
      specMaxError F G 2 := by
  rcases Nat.lt_or_ge N 2 with hNlt2 | _
  · simp [specMaxError_of_lt _ _ hNlt2]
  · rw [specMaxError_def, specMaxError_def]
    congr 1
    refine Set.image_congr fun Λ hΛ ↦ ?_
    rw [Finset.mem_coe, mem_erasureSubsets_iff, Finset.card_eq_two] at hΛ
    rcases hΛ with ⟨i, j, hij, rfl⟩
    exact spectralRadiusReal_pair_comp_continuousLinearEquiv T F G hij

/-- Invariance of `1`-erasure spectral optimality under `(T, (T^*)^{-1})` for any invertible
operator `T : H ≃L[ℂ] H`. -/
theorem mem_specOptimalOne_continuousLinearEquiv_iff {N : ℕ} (T : H ≃L[ℂ] H) (F G : Fin N → H) :
    (fun i ↦ T (F i), fun i ↦ ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G i)) ∈
        SpecOptimalDualPairs H N 1 ↔
      (F, G) ∈ SpecOptimalDualPairs H N 1 := by
  rw [mem_specOptimalDualPairs_succ, mem_specOptimalDualPairs_succ,
    mem_specOptimalDualPairs_zero, mem_specOptimalDualPairs_zero,
    isDualPair_comp_continuousLinearEquiv_iff, specMaxError_one_comp_continuousLinearEquiv]

/-- Invariance of `2`-erasure spectral optimality under `(T, (T^*)^{-1})` for any invertible
operator `T : H ≃L[ℂ] H`. -/
theorem mem_specOptimalTwo_continuousLinearEquiv_iff {N : ℕ} (T : H ≃L[ℂ] H) (F G : Fin N → H) :
    (fun i ↦ T (F i), fun i ↦ ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G i)) ∈
        SpecOptimalDualPairs H N 2 ↔
      (F, G) ∈ SpecOptimalDualPairs H N 2 := by
  rw [mem_specOptimalDualPairs_succ (m := 1), mem_specOptimalDualPairs_succ (m := 1),
    mem_specOptimalOne_continuousLinearEquiv_iff, specMaxError_two_comp_continuousLinearEquiv]

/-- Invariance of `m`-erasure spectral optimality under `(T, (T^*)^{-1})` for `m = 1` or `m = 2`. -/
theorem mem_specOptimal_continuousLinearEquiv_iff {N m : ℕ} (hm : m = 1 ∨ m = 2)
    (T : H ≃L[ℂ] H) (F G : Fin N → H) :
    (fun i ↦ T (F i), fun i ↦ ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G i)) ∈
        SpecOptimalDualPairs H N m ↔
      (F, G) ∈ SpecOptimalDualPairs H N m := by
  rcases hm with rfl | rfl
  · exact mem_specOptimalOne_continuousLinearEquiv_iff T F G
  · exact mem_specOptimalTwo_continuousLinearEquiv_iff T F G

end CompleteSection4

end FiniteDimSection4

end Papers.arxiv_2412_15709
