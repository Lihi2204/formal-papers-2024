module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Milen Yakimov, "The
   restricted discrete Fourier transform", arXiv:2407.20379, https://arxiv.org/abs/2407.20379.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20379.CommutingOperators
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spectral Decomposition of `J` and Joint Eigenbasis of `F_N|_{𝒞_a}`

Formalization of Section 2 (Propositions 2.3, 2.4, 2.5) and parts (b)–(d) of the Spectral Theorem
in W. Riley Casper and Milen Yakimov, *The restricted Discrete Fourier Transform*
(`arXiv:2407.20379`):

1. **Invariant subspaces and coefficient signs**:
   `J` is real symmetric (`jMatrix_isHermitian`), preserves `L²([-a, a])`, `L²([-a, a]')`, and
   `𝒞_a` (`jOp_mapsTo_interval`, `jOp_mapsTo_intervalCompl`, `jOp_mapsTo_restrictedDFTSubspace`),
   with `A(x) > 0` on `{-a, ..., a - 1}` and `A(x) < 0` on `{a + 1, ..., N - a - 2}`.
2. **Jacobi tridiagonal structure and simple spectra (Spectral Theorem (b), Proposition 2.3)**:
   the restrictions of `J` to `L²([-a, a])` and `L²([-a, a]')` are represented by real symmetric
   Jacobi matrices (`jIntervalMatrix`, `jIntervalComplMatrix`) with strictly nonzero superdiagonals,
   so both restrictions and `J|_{𝒞_a}` have simple spectrum (`jOp_simple_on_interval`,
   `jOp_simple_on_intervalCompl`, `jOp_simple_on_restrictedDFTSubspace`).
3. **Eigenspace multiplicities and orthonormal eigenbasis (Propositions 2.4 & 2.5, Spectral
   Theorem (c)–(d))**:
   every eigenspace of `J` has dimension `1` or `2` (`eigenspace_jOp_finrank_le_two`), each
   eigenvalue of `J|_{L²([-a, a]')}` is also an eigenvalue of `J|_{L²([-a, a])}` via `P_a ∘ F_N`
   (`intervalProj_dft_mem_interval_eigenspace`), and `exists_jOrthonormalEigenbasis` constructs
   the canonical real orthonormal eigenbasis `{ρ_k, φ_j, \tilde φ_j}` of `J` whose simple
   eigenvectors `{ρ_1, ..., ρ_r}` form a joint orthonormal eigenbasis of `F_N|_{𝒞_a}` and
   `J|_{𝒞_a}`.

## Source correspondence

* `restricted-dft.tex` (`arXiv:2407.20379`):
  - Spectral Theorem (b)–(d) (`\label{tspectral theorem}`): `jIntervalMatrix_isJacobi`,
    `jIntervalComplMatrix_isJacobi`, `jOp_simple_on_interval`, `jOp_simple_on_intervalCompl`,
    `jOp_eigenspace_finrank_two_iff`, `JOrthonormalEigenbasis`, `exists_jOrthonormalEigenbasis`.
  - Proposition 2.3 (`\label{psimple spectrum}`): `jOp_simple_on_restrictedDFTSubspace`.
  - Proposition 2.4 (`\label{prepeated eigenvalues of J}`):
    `intervalProj_dft_mem_interval_eigenspace`, `jOp_eigenspace_finrank_two_iff`.
  - Proposition 2.5 (`\label{pdimension of restriction}`): `jOp_eigenspace_finrank_two_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2407_20379

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix ZMod

/-! ### Invariant Subspaces, Symmetry, and Coefficient Sign Properties -/

section InvariantSubspaces

theorem jCoeffA_at_a (N a : ℕ) (ha : 2 * a + 1 ≤ N) :
    jCoeffA N a (a : ZMod N) = 0 := by
  have ha_lt : a < N := by omega
  simp only [jCoeffA_apply, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, sub_self]

theorem jCoeffA_at_neg_a_sub_one (N a : ℕ) [NeZero N] :
    jCoeffA N a (-(a : ZMod N) - 1) = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have ha1 : (-(a : ZMod N) - 1) + 1 = -(a : ZMod N) := sub_add_cancel _ 1
  have h := j1OffDiagCoeff_add_one (N := N) (-(a : ZMod N) - 1)
  rw [ha1] at h
  simp only [jCoeffA_apply]
  rw [← h, j1OffDiagCoeff_apply]
  obtain ⟨q, hq⟩ := zmod_val_eq_add_mul N (-(a : ℤ))
  have hqR : (((-(a : ZMod N)).val : ℕ) : ℝ) = -(a : ℝ) + (N : ℝ) * (q : ℝ) := by
    have hcast : (Int.cast (-(a : ℤ)) : ZMod N) = -(a : ZMod N) := by simp
    rw [hcast] at hq
    exact_mod_cast hq
  rw [hqR]
  have harg :
      Real.pi * (2 * (-(a : ℝ) + (N : ℝ) * (q : ℝ)) - 1) / (N : ℝ) =
        -(Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) + (q : ℤ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg, sub_self]

/-- `J` preserves `L²([-a, a])` when `2 * a + 1 ≤ N`. -/
theorem jOp_mapsTo_interval {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    {f : ZMod N → ℂ} (hf : f ∈ supportSubspace N (discreteInterval N a)) :
    jOp N a f ∈ supportSubspace N (discreteInterval N a) := by
  intro x hx
  rw [jOp_eq_difference]
  have hfx : f x = 0 := hf x hx
  have hplus : (jCoeffA N a x : ℂ) * f (x + 1) = 0 := by
    by_cases hx1 : x + 1 ∈ discreteInterval N a
    · obtain ⟨k, hlo, hhi, hxk⟩ := hx1
      by_cases hka : k = -(a : ℤ)
      · have hxa : x = -(a : ZMod N) - 1 := by
          subst hka
          apply eq_sub_of_add_eq
          simpa using hxk
        rw [hxa, jCoeffA_at_neg_a_sub_one N a, Complex.ofReal_zero, zero_mul]
      · exfalso
        apply hx
        refine ⟨k - 1, by omega, by omega, ?_⟩
        apply add_right_cancel (b := (1 : ZMod N))
        rw [hxk]
        push_cast
        ring
    · rw [hf (x + 1) hx1, mul_zero]
  have hminus : (jCoeffA N a (x - 1) : ℂ) * f (x - 1) = 0 := by
    by_cases hx1 : x - 1 ∈ discreteInterval N a
    · obtain ⟨k, hlo, hhi, hxk⟩ := hx1
      by_cases hka : k = (a : ℤ)
      · have hxa : x - 1 = (a : ZMod N) := by
          subst hka
          simpa using hxk
        rw [hxa, jCoeffA_at_a N a ha, Complex.ofReal_zero, zero_mul]
      · exfalso
        apply hx
        refine ⟨k + 1, by omega, by omega, ?_⟩
        rw [← sub_add_cancel x 1, hxk]
        push_cast
        ring
    · rw [hf (x - 1) hx1, mul_zero]
  rw [hfx, hplus, hminus]
  ring

/-- The matrix `jMatrix N a` is real symmetric, hence Hermitian. -/
theorem jMatrix_isHermitian (N a : ℕ) :
    (jMatrix N a).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, star_trivial, jMatrix_apply]
  have ht1 :
      (if y = x + 1 then jCoeffA N a x else 0) =
        (if x = y - 1 then jCoeffA N a (y - 1) else 0) := by
    by_cases h : y = x + 1
    · subst h; simp
    · have h' : ¬(x = y - 1) := fun h' ↦ h (by rw [h', sub_add_cancel])
      simp only [h, h', ↓reduceIte]
  have ht2 :
      (if y = x then jCoeffB N a x else 0) =
        (if x = y then jCoeffB N a y else 0) := by
    by_cases h : y = x
    · subst h; simp
    · have h' : ¬(x = y) := Ne.symm h
      simp only [h, h', ↓reduceIte]
  have ht3 :
      (if y = x - 1 then jCoeffA N a (x - 1) else 0) =
        (if x = y + 1 then jCoeffA N a y else 0) := by
    by_cases h : y = x - 1
    · subst h; simp
    · have h' : ¬(x = y + 1) := fun h' ↦ h (by rw [h', add_sub_cancel_right])
      simp only [h, h', ↓reduceIte]
  rw [ht1, ht2, ht3]
  ring

/-- `J` preserves `L²([-a, a]')` when `2 * a + 1 ≤ N`. -/
theorem jOp_mapsTo_intervalCompl {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    {f : ZMod N → ℂ} (hf : f ∈ supportSubspace N (discreteIntervalCompl N a)) :
    jOp N a f ∈ supportSubspace N (discreteIntervalCompl N a) := by
  classical
  intro x hx
  rw [mem_discreteIntervalCompl_iff, not_not] at hx
  let δ : ZMod N → ℂ := Pi.single x (1 : ℂ)
  have hδ_mem : δ ∈ supportSubspace N (discreteInterval N a) := by
    intro y hy
    simp only [δ, Pi.single_apply]
    split_ifs with hyx
    · subst hyx; exact absurd hx hy
    · rfl
  have hJδ : jOp N a δ ∈ supportSubspace N (discreteInterval N a) :=
    jOp_mapsTo_interval ha hδ_mem
  have hsymm :
      ∑ y : ZMod N, jOp N a δ y * f y = ∑ y : ZMod N, δ y * jOp N a f y := by
    have h1 (u v : ZMod N → ℂ) :
        ∑ y : ZMod N, u y * jOp N a v y =
          ∑ y : ZMod N, ∑ z : ZMod N, u y * ((jMatrix N a y z : ℂ) * v z) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rfl
    simp_rw [mul_comm (jOp N a δ _) (f _)]
    rw [h1 f δ, h1 δ f, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    have hHerm := congrFun (congrFun (jMatrix_isHermitian N a) z) y
    simp only [Matrix.conjTranspose_apply, star_trivial] at hHerm
    rw [hHerm]
    ring
  have hlhs : ∑ y : ZMod N, jOp N a δ y * f y = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y ∈ discreteInterval N a
    · simp [hf y (by simp [hy])]
    · simp [hJδ y hy]
  have hrhs : ∑ y : ZMod N, δ y * jOp N a f y = jOp N a f x := by
    rw [Finset.sum_eq_single x]
    · simp [δ]
    · intro y _ hyx
      simp [δ, Pi.single_eq_of_ne hyx]
    · intro h
      exact absurd (Finset.mem_univ x) h
  rw [← hrhs, ← hsymm, hlhs]

/-- Proposition 2.3 (invariance): `J` preserves `𝒞_a` when `2 * a + 1 ≤ N`. -/
theorem jOp_mapsTo_restrictedDFTSubspace {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    {f : ZMod N → ℂ} (hf : f ∈ restrictedDFTSubspace N a) :
    jOp N a f ∈ restrictedDFTSubspace N a := by
  refine ⟨jOp_mapsTo_interval ha hf.1, ?_⟩
  change 𝓕 (jOp N a f) ∈ supportSubspace N (discreteInterval N a)
  rw [← jOp_comm_dft]
  exact jOp_mapsTo_interval ha hf.2

/-- Strict positivity `A(x) > 0` on `{-a, ..., a - 1}` when `2 * a + 1 ≤ N`. -/
theorem jCoeffA_pos_of_mem_Ico {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) {k : ℤ}
    (hk_lo : -(a : ℤ) ≤ k) (hk_hi : k < (a : ℤ)) :
    0 < jCoeffA N a (Int.cast k) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  simp only [jCoeffA_apply, sub_pos]
  obtain ⟨q, hq⟩ := zmod_val_eq_add_mul N k
  have hqR : (((Int.cast k : ZMod N).val : ℕ) : ℝ) = (k : ℝ) + (N : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  rw [hqR]
  have harg :
      Real.pi * (2 * ((k : ℝ) + (N : ℝ) * (q : ℝ)) + 1) / (N : ℝ) =
        Real.pi * (2 * (k : ℝ) + 1) / (N : ℝ) + (q : ℤ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]
  have habs_lt : |Real.pi * (2 * (k : ℝ) + 1) / (N : ℝ)| <
      Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ) := by
    rw [abs_div, abs_of_pos hNpos, abs_mul, abs_of_pos Real.pi_pos]
    apply div_lt_div_of_pos_right _ hNpos
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    have hk1 : -(2 * (a : ℝ) + 1) < 2 * (k : ℝ) + 1 := by
      have : -(a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
      linarith
    have hk2 : 2 * (k : ℝ) + 1 < 2 * (a : ℝ) + 1 := by
      have : (k : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hk_hi
      linarith
    exact abs_lt.mpr ⟨hk1, hk2⟩
  have hhi_pi : Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    have haN : 2 * (a : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast ha
    nlinarith [Real.pi_pos]
  rw [← Real.cos_abs (Real.pi * (2 * (k : ℝ) + 1) / (N : ℝ))]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hhi_pi habs_lt

/-- Strict negativity `A(x) < 0` on `{a + 1, ..., N - a - 2}` when `2 * a + 1 ≤ N`. -/
theorem jCoeffA_neg_of_mem_compl {N a : ℕ} [NeZero N] {x : ℕ}
    (hx_lo : a + 1 ≤ x) (hx_hi : x + a + 2 ≤ N) :
    jCoeffA N a (x : ZMod N) < 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hx_lt : x < N := by omega
  simp only [jCoeffA_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt, sub_neg]
  have h1 : Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ) <
      Real.pi * (2 * (x : ℝ) + 1) / (N : ℝ) := by
    apply div_lt_div_of_pos_right _ hNpos
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    have : (a : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx_lo
    linarith
  have h2 : Real.pi * (2 * (x : ℝ) + 1) / (N : ℝ) <
      2 * Real.pi - Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ) := by
    rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hNpos]
    have hxN : (x : ℝ) + (a : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hx_hi
    nlinarith [Real.pi_pos]
  have h_nn : 0 ≤ Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ) := by positivity
  by_cases hmid : Real.pi * (2 * (x : ℝ) + 1) / (N : ℝ) ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi h_nn hmid h1
  · push Not at hmid
    have hrefl : Real.cos (Real.pi * (2 * (x : ℝ) + 1) / (N : ℝ)) =
        Real.cos (2 * Real.pi - Real.pi * (2 * (x : ℝ) + 1) / (N : ℝ)) := by
      rw [Real.cos_two_pi_sub]
    rw [hrefl]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi h_nn (by linarith) (by linarith)

end InvariantSubspaces

/-! ### Jacobi Matrices and Simple Spectra (Spectral Theorem (b), Proposition 2.4) -/

section JacobiMatrices

/-- A real symmetric tridiagonal matrix with strictly nonzero superdiagonal entries. -/
structure IsJacobiMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop where
  isHermitian : M.IsHermitian
  tridiagonal : ∀ i j : Fin n, 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) → M i j = 0
  superdiag_ne_zero : ∀ (i : ℕ) (hi : i + 1 < n), M ⟨i, by omega⟩ ⟨i + 1, hi⟩ ≠ 0

lemma IsJacobiMatrix.subdiag_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsJacobiMatrix M) (i : ℕ) (hi : i + 1 < n) :
    M ⟨i + 1, hi⟩ ⟨i, by omega⟩ ≠ 0 := by
  have hsym := congrFun (congrFun hM.isHermitian ⟨i, by omega⟩) ⟨i + 1, hi⟩
  simp only [Matrix.conjTranspose_apply, star_trivial] at hsym
  rw [hsym]
  exact hM.superdiag_ne_zero i hi

/-- Three-term recurrence coefficients `P_i(μ)` of a Jacobi matrix starting from `P_0 = 1`. -/
noncomputable def jacobiRecCoeff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 =>
    if h1 : 1 < n then
      ((μ - (M ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ)) / (M ⟨0, by omega⟩ ⟨1, h1⟩ : ℂ))
    else 0
  | k + 2 =>
    if hk2 : k + 2 < n then
      ((μ - (M ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ : ℂ)) * jacobiRecCoeff M μ (k + 1) -
          (M ⟨k + 1, by omega⟩ ⟨k, by omega⟩ : ℂ) * jacobiRecCoeff M μ k) /
        (M ⟨k + 1, by omega⟩ ⟨k + 2, hk2⟩ : ℂ)
    else 0

/-- Every eigenvector `u : Fin n → ℂ` of a Jacobi matrix is determined by its initial entry
`u 0`. -/
theorem IsJacobiMatrix.eigenvector_eq_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsJacobiMatrix M) {μ : ℂ} {u : Fin n → ℂ}
    (hu : (M.map Complex.ofReal).mulVec u = μ • u) (i : Fin n) :
    u i = jacobiRecCoeff M μ i.1 * u ⟨0, Fin.pos i⟩ := by
  have hrow (k : Fin n) :
      (∑ j : Fin n, (M k j : ℂ) * u j) = μ * u k := congrFun hu k
  have hstrong : ∀ m : ℕ, ∀ hm : m < n, u ⟨m, hm⟩ = jacobiRecCoeff M μ m * u ⟨0, by omega⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases m with _ | _ | k
      · simp [jacobiRecCoeff]
      · have h0 := hrow ⟨0, by omega⟩
        have hsum0 : (∑ j : Fin n, (M ⟨0, by omega⟩ j : ℂ) * u j) =
            (M ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ) * u ⟨0, by omega⟩ +
              (M ⟨0, by omega⟩ ⟨1, hm⟩ : ℂ) * u ⟨1, hm⟩ := by
          rw [Finset.sum_eq_add (a := (⟨0, by omega⟩ : Fin n)) (b := (⟨1, hm⟩ : Fin n))
            (by simp [Fin.ext_iff]) (fun j _ hj ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
          have hj_gt : 1 < Int.natAbs (((⟨0, by omega⟩ : Fin n) : ℤ) - (j : ℤ)) := by
            have hj0' : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
            have hj1' : j.1 ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
            change 1 < Int.natAbs ((0 : ℤ) - (j.1 : ℤ))
            omega
          simp [hM.tridiagonal _ _ hj_gt]
        rw [hsum0] at h0
        have ha0 : (M ⟨0, by omega⟩ ⟨1, hm⟩ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hM.superdiag_ne_zero 0 hm)
        simp only [jacobiRecCoeff, hm, dite_true]
        rw [div_mul_eq_mul_div, eq_div_iff ha0]
        linear_combination h0
      · have hk1 := hrow ⟨k + 1, by omega⟩
        have hsumk : (∑ j : Fin n, (M ⟨k + 1, by omega⟩ j : ℂ) * u j) =
            (M ⟨k + 1, by omega⟩ ⟨k, by omega⟩ : ℂ) * u ⟨k, by omega⟩ +
              (M ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ : ℂ) * u ⟨k + 1, by omega⟩ +
              (M ⟨k + 1, by omega⟩ ⟨k + 2, hm⟩ : ℂ) * u ⟨k + 2, hm⟩ := by
          have htri : ∑ j ∈ ({⟨k, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, hm⟩} : Finset (Fin n)),
              (M ⟨k + 1, by omega⟩ j : ℂ) * u j =
              (M ⟨k + 1, by omega⟩ ⟨k, by omega⟩ : ℂ) * u ⟨k, by omega⟩ +
                (M ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ : ℂ) * u ⟨k + 1, by omega⟩ +
                (M ⟨k + 1, by omega⟩ ⟨k + 2, hm⟩ : ℂ) * u ⟨k + 2, hm⟩ := by
            rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
            · ring
            · simp [Fin.ext_iff]
            · simp [Fin.ext_iff]
          rw [← htri]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hj_gt : 1 < Int.natAbs (((⟨k + 1, by omega⟩ : Fin n) : ℤ) - (j : ℤ)) := by
            have hjk : j.1 ≠ k := fun h ↦ hj.1 (Fin.ext h)
            have hjk1 : j.1 ≠ k + 1 := fun h ↦ hj.2.1 (Fin.ext h)
            have hjk2 : j.1 ≠ k + 2 := fun h ↦ hj.2.2 (Fin.ext h)
            change 1 < Int.natAbs (((k + 1 : ℕ) : ℤ) - (j.1 : ℤ))
            omega
          simp [hM.tridiagonal _ _ hj_gt]
        rw [hsumk, ih k (by omega) (by omega), ih (k + 1) (by omega) (by omega)] at hk1
        have hak : (M ⟨k + 1, by omega⟩ ⟨k + 2, hm⟩ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hM.superdiag_ne_zero (k + 1) hm)
        simp only [jacobiRecCoeff, hm, dite_true]
        rw [div_mul_eq_mul_div, eq_div_iff hak]
        linear_combination hk1
  exact hstrong i.1 i.2

/-- Every eigenspace of a Jacobi matrix has dimension at most `1` (simple spectrum). -/
theorem IsJacobiMatrix.eigenspace_finrank_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsJacobiMatrix M) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ) ≤ 1 := by
  rw [finrank_le_one_iff]
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun ⟨u, _⟩ ↦ ⟨0, Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩⟩
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    by_cases hex : ∃ v : Fin n → ℂ,
        v ∈ Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ ∧ v ⟨0, hn0⟩ ≠ 0
    · obtain ⟨v, hv, hv0⟩ := hex
      refine ⟨⟨v, hv⟩, fun ⟨w, hw⟩ ↦ ?_⟩
      refine ⟨w ⟨0, hn0⟩ / v ⟨0, hn0⟩, Subtype.ext (funext fun i ↦ ?_)⟩
      rw [Module.End.mem_eigenspace_iff] at hv hw
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      rw [hM.eigenvector_eq_smul hw i, hM.eigenvector_eq_smul hv i]
      field_simp [hv0]
    · push Not at hex
      refine ⟨0, fun ⟨w, hw⟩ ↦ ⟨0, Subtype.ext (funext fun i ↦ ?_)⟩⟩
      have hw0 : w ⟨0, hn0⟩ = 0 := hex w hw
      rw [Module.End.mem_eigenspace_iff] at hw
      simp [hM.eigenvector_eq_smul hw i, hw0]

/-- The eigenvalues `hM.isHermitian.eigenvalues : Fin n → ℝ` of a Jacobi matrix are distinct. -/
theorem IsJacobiMatrix.eigenvalues_injective {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsJacobiMatrix M) :
    Function.Injective hM.isHermitian.eigenvalues := by
  intro i j hij
  by_contra hne
  have hn0 : 0 < n := Fin.pos i
  let vi : Fin n → ℂ := fun k ↦ (hM.isHermitian.eigenvectorBasis i k : ℂ)
  let vj : Fin n → ℂ := fun k ↦ (hM.isHermitian.eigenvectorBasis j k : ℂ)
  have hvi : (M.map Complex.ofReal).mulVec vi = (hM.isHermitian.eigenvalues i : ℂ) • vi := by
    ext k
    have hreal := congrFun (hM.isHermitian.mulVec_eigenvectorBasis i) k
    simpa [vi, Matrix.mulVec, dotProduct, Complex.ofReal_sum] using congrArg Complex.ofReal hreal
  have hvj : (M.map Complex.ofReal).mulVec vj = (hM.isHermitian.eigenvalues i : ℂ) • vj := by
    rw [hij]
    ext k
    have hreal := congrFun (hM.isHermitian.mulVec_eigenvectorBasis j) k
    simpa [vj, Matrix.mulVec, dotProduct, Complex.ofReal_sum] using congrArg Complex.ofReal hreal
  have hvi0 : vi ⟨0, hn0⟩ ≠ 0 := by
    intro h0
    have hall : vi = 0 := funext fun k ↦ by simp [hM.eigenvector_eq_smul hvi k, h0]
    have hnorm := hM.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hzero : hM.isHermitian.eigenvectorBasis i = 0 := by
      ext k
      exact Complex.ofReal_eq_zero.mp (congrFun hall k)
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hrel : vj = (vj ⟨0, hn0⟩ / vi ⟨0, hn0⟩) • vi := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hM.eigenvector_eq_smul hvj k, hM.eigenvector_eq_smul hvi k]
    field_simp [hvi0]
  have horth := hM.isHermitian.eigenvectorBasis.orthonormal.2 hne
  dsimp only at horth
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
  have hsum_zero : (∑ k : Fin n, hM.isHermitian.eigenvectorBasis i k *
      hM.isHermitian.eigenvectorBasis i k) = 0 := by
    have hC : (∑ k : Fin n, vi k * vj k) = 0 := by
      simpa [vi, vj, star_trivial, Complex.ofReal_sum, mul_comm] using
        congrArg Complex.ofReal horth
    rw [hrel] at hC
    simp only [Pi.smul_apply, smul_eq_mul] at hC
    have hfac : (vj ⟨0, hn0⟩ / vi ⟨0, hn0⟩) * ∑ k : Fin n, vi k * vi k = 0 := by
      convert hC using 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rcases mul_eq_zero.mp hfac with hc0 | hsq0
    · have hvj0 : vj = 0 := by rw [hrel, hc0, zero_smul]
      have hnorm := hM.isHermitian.eigenvectorBasis.orthonormal.1 j
      have hzero : hM.isHermitian.eigenvectorBasis j = 0 := by
        ext k
        exact Complex.ofReal_eq_zero.mp (congrFun hvj0 k)
      rw [hzero, norm_zero] at hnorm
      exact False.elim (zero_ne_one hnorm)
    · exact Complex.ofReal_eq_zero.mp (by simpa [vi, Complex.ofReal_sum] using hsq0)
  have hnorm := hM.isHermitian.eigenvectorBasis.orthonormal.1 i
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  have hsq_eq : ∑ k : Fin n, hM.isHermitian.eigenvectorBasis i k *
      hM.isHermitian.eigenvectorBasis i k = 1 := by
    simpa [sq] using hnorm
  linarith

/-- The `(2a + 1) × (2a + 1)` real Jacobi matrix representing `J|_{L²([-a, a])}`
(Spectral Theorem (b)). -/
noncomputable def jIntervalMatrix (N a : ℕ) :
    Matrix (Fin (2 * a + 1)) (Fin (2 * a + 1)) ℝ :=
  Matrix.of fun r c ↦ jMatrix N a (intervalEmbed N a r) (intervalEmbed N a c)

/-- Spectral Theorem (b) (part 1): `jIntervalMatrix N a` is a real symmetric Jacobi matrix. -/
theorem jIntervalMatrix_isJacobi {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) :
    IsJacobiMatrix (jIntervalMatrix N a) where
  isHermitian := by
    ext r c
    simpa [jIntervalMatrix] using
      congrFun (congrFun (jMatrix_isHermitian N a) (intervalEmbed N a r)) (intervalEmbed N a c)
  tridiagonal r c hgt := by
    simp only [jIntervalMatrix, Matrix.of_apply, jMatrix_apply]
    have ht1 : (if intervalEmbed N a c = intervalEmbed N a r + 1 then
        jCoeffA N a (intervalEmbed N a r) else 0) = 0 := by
      split_ifs with h
      · by_cases hr : r.1 < 2 * a
        · have heq : intervalEmbed N a r + 1 = intervalEmbed N a ⟨r.1 + 1, by omega⟩ := by
            simp only [intervalEmbed_apply]; push_cast; ring
          rw [heq] at h
          have hrc := Fin.mk.inj (intervalEmbed_injective ha h)
          omega
        · have hr_eq : r.1 = 2 * a := by omega
          have hra : intervalEmbed N a r = (a : ZMod N) := by
            simp only [intervalEmbed_apply, hr_eq]; push_cast; ring
          rw [hra, jCoeffA_at_a N a ha]
      · rfl
    have ht2 : (if intervalEmbed N a c = intervalEmbed N a r then
        jCoeffB N a (intervalEmbed N a r) else 0) = 0 := by
      split_ifs with h
      · have hrc := Fin.mk.inj (intervalEmbed_injective ha h)
        omega
      · rfl
    have ht3 : (if intervalEmbed N a c = intervalEmbed N a r - 1 then
        jCoeffA N a (intervalEmbed N a r - 1) else 0) = 0 := by
      split_ifs with h
      · by_cases hr : 0 < r.1
        · have heq : intervalEmbed N a r - 1 = intervalEmbed N a ⟨r.1 - 1, by omega⟩ := by
            simp only [intervalEmbed_apply]
            have hr1 : ((r.1 - 1 : ℕ) : ℤ) = (r.1 : ℤ) - 1 := by omega
            rw [hr1]; push_cast; ring
          rw [heq] at h
          have hrc := Fin.mk.inj (intervalEmbed_injective ha h)
          omega
        · have hr0 : r.1 = 0 := by omega
          have hra : intervalEmbed N a r - 1 = -(a : ZMod N) - 1 := by
            simp only [intervalEmbed_apply, hr0]; push_cast; ring
          rw [hra, jCoeffA_at_neg_a_sub_one N a]
      · rfl
    rw [ht1, ht2, ht3]
    ring
  superdiag_ne_zero i hi := by
    simp only [jIntervalMatrix, Matrix.of_apply, jMatrix_apply]
    have heq : intervalEmbed N a ⟨i + 1, hi⟩ = intervalEmbed N a ⟨i, by omega⟩ + 1 := by
      simp only [intervalEmbed_apply]; push_cast; ring
    have hne1 : intervalEmbed N a ⟨i + 1, hi⟩ ≠ intervalEmbed N a ⟨i, by omega⟩ := by
      intro h
      have h0 := Fin.mk.inj (intervalEmbed_injective ha h)
      omega
    have hne2 : intervalEmbed N a ⟨i + 1, hi⟩ ≠ intervalEmbed N a ⟨i, by omega⟩ - 1 := by
      intro h
      rw [heq] at h
      have h0 : (2 : ZMod N) = 0 := by linear_combination h
      have hdvd : (N : ℤ) ∣ 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using h0
      have hle := Int.le_of_dvd (by decide) hdvd
      omega
    have hne1' : intervalEmbed N a ⟨i, by omega⟩ + 1 ≠ intervalEmbed N a ⟨i, by omega⟩ :=
      heq ▸ hne1
    have hne2' : intervalEmbed N a ⟨i, by omega⟩ + 1 ≠ intervalEmbed N a ⟨i, by omega⟩ - 1 :=
      heq ▸ hne2
    simp only [heq, hne1', hne2', ↓reduceIte, add_zero]
    have hpos : 0 < jCoeffA N a (intervalEmbed N a ⟨i, by omega⟩) := by
      rw [intervalEmbed_apply]
      exact jCoeffA_pos_of_mem_Ico ha (k := (i : ℤ) - (a : ℤ)) (by omega) (by omega)
    exact ne_of_gt hpos

/-- The `(N - 2a - 1) × (N - 2a - 1)` real Jacobi matrix representing `J|_{L²([-a, a]')}`
(Section 4, proof of Proposition 4.3). -/
noncomputable def jIntervalComplMatrix (N a : ℕ) :
    Matrix (Fin (N - (2 * a + 1))) (Fin (N - (2 * a + 1))) ℝ :=
  Matrix.of fun r c ↦ jMatrix N a (complEmbed N a r) (complEmbed N a c)

/-- Spectral Theorem (b) (part 2): `jIntervalComplMatrix N a` is a real symmetric Jacobi matrix. -/
theorem jIntervalComplMatrix_isJacobi {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) :
    IsJacobiMatrix (jIntervalComplMatrix N a) where
  isHermitian := by
    ext r c
    simpa [jIntervalComplMatrix] using
      congrFun (congrFun (jMatrix_isHermitian N a) (complEmbed N a r)) (complEmbed N a c)
  tridiagonal r c hgt := by
    simp only [jIntervalComplMatrix, Matrix.of_apply, jMatrix_apply]
    have ht1 : (if complEmbed N a c = complEmbed N a r + 1 then
        jCoeffA N a (complEmbed N a r) else 0) = 0 := by
      split_ifs with h
      · by_cases hr : r.1 + 1 < N - (2 * a + 1)
        · have heq : complEmbed N a r + 1 = complEmbed N a ⟨r.1 + 1, hr⟩ := by
            simp only [complEmbed_apply]; push_cast; ring
          rw [heq] at h
          have hrc := Fin.mk.inj (complEmbed_injective ha h)
          omega
        · have hr_eq : r.1 = N - (2 * a + 1) - 1 := by omega
          have hra : complEmbed N a r = -(a : ZMod N) - 1 := by
            simp only [complEmbed_apply, hr_eq]
            have hcast : ((N - (2 * a + 1) - 1 : ℕ) : ℤ) = (N : ℤ) - (2 * (a : ℤ) + 1) - 1 := by
              omega
            rw [hcast]
            have hN0 : ((N : ℤ) : ZMod N) = 0 := by simp
            calc Int.cast ((a : ℤ) + 1 + ((N : ℤ) - (2 * (a : ℤ) + 1) - 1))
                = ((N : ℤ) : ZMod N) - (a : ZMod N) - 1 := by push_cast; ring
              _ = -(a : ZMod N) - 1 := by rw [hN0, zero_sub]
          rw [hra, jCoeffA_at_neg_a_sub_one N a]
      · rfl
    have ht2 : (if complEmbed N a c = complEmbed N a r then
        jCoeffB N a (complEmbed N a r) else 0) = 0 := by
      split_ifs with h
      · have hrc := Fin.mk.inj (complEmbed_injective ha h)
        omega
      · rfl
    have ht3 : (if complEmbed N a c = complEmbed N a r - 1 then
        jCoeffA N a (complEmbed N a r - 1) else 0) = 0 := by
      split_ifs with h
      · by_cases hr : 0 < r.1
        · have heq : complEmbed N a r - 1 = complEmbed N a ⟨r.1 - 1, by omega⟩ := by
            simp only [complEmbed_apply]
            have hr1 : ((r.1 - 1 : ℕ) : ℤ) = (r.1 : ℤ) - 1 := by omega
            rw [hr1]; push_cast; ring
          rw [heq] at h
          have hrc := Fin.mk.inj (complEmbed_injective ha h)
          omega
        · have hr0 : r.1 = 0 := by omega
          have hra : complEmbed N a r - 1 = (a : ZMod N) := by
            simp only [complEmbed_apply, hr0]; push_cast; ring
          rw [hra, jCoeffA_at_a N a ha]
      · rfl
    rw [ht1, ht2, ht3]
    ring
  superdiag_ne_zero i hi := by
    simp only [jIntervalComplMatrix, Matrix.of_apply, jMatrix_apply]
    have heq : complEmbed N a ⟨i + 1, hi⟩ = complEmbed N a ⟨i, by omega⟩ + 1 := by
      simp only [complEmbed_apply]; push_cast; ring
    have hne1 : complEmbed N a ⟨i + 1, hi⟩ ≠ complEmbed N a ⟨i, by omega⟩ := by
      intro h
      have h0 := Fin.mk.inj (complEmbed_injective ha h)
      omega
    have hne2 : complEmbed N a ⟨i + 1, hi⟩ ≠ complEmbed N a ⟨i, by omega⟩ - 1 := by
      intro h
      rw [heq] at h
      have h0 : (2 : ZMod N) = 0 := by linear_combination h
      have hdvd : (N : ℤ) ∣ 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using h0
      have hle := Int.le_of_dvd (by decide) hdvd
      omega
    have hne1' : complEmbed N a ⟨i, by omega⟩ + 1 ≠ complEmbed N a ⟨i, by omega⟩ :=
      heq ▸ hne1
    have hne2' : complEmbed N a ⟨i, by omega⟩ + 1 ≠ complEmbed N a ⟨i, by omega⟩ - 1 :=
      heq ▸ hne2
    simp only [heq, hne1', hne2', ↓reduceIte, add_zero]
    have hval : complEmbed N a ⟨i, by omega⟩ = ((a + 1 + i : ℕ) : ZMod N) := by
      simp only [complEmbed_apply]; push_cast; ring
    rw [hval]
    exact ne_of_lt (jCoeffA_neg_of_mem_compl (by omega) (by omega))

/-- Restriction of `J` to `L²([-a, a])` as a `ℂ`-linear endomorphism. -/
noncomputable def jIntervalEnd (N a : ℕ) [NeZero N] (ha : 2 * a + 1 ≤ N) :
    Module.End ℂ (supportSubspace N (discreteInterval N a)) :=
  (jOp N a).restrict (fun _ hf ↦ jOp_mapsTo_interval ha hf)

/-- Restriction of `J` to `L²([-a, a]')` as a `ℂ`-linear endomorphism. -/
noncomputable def jIntervalComplEnd (N a : ℕ) [NeZero N] (ha : 2 * a + 1 ≤ N) :
    Module.End ℂ (supportSubspace N (discreteIntervalCompl N a)) :=
  (jOp N a).restrict (fun _ hf ↦ jOp_mapsTo_intervalCompl ha hf)

/-- Restriction of `J` to `𝒞_a` as a `ℂ`-linear endomorphism. -/
noncomputable def jRestrictedEnd (N a : ℕ) [NeZero N] (ha : 2 * a + 1 ≤ N) :
    Module.End ℂ (restrictedDFTSubspace N a) :=
  (jOp N a).restrict (fun _ hf ↦ jOp_mapsTo_restrictedDFTSubspace ha hf)

/-- Spectral Theorem (b) (simplicity on `L²([-a, a])`): every eigenspace of `J|_{L²([-a, a])}`
has dimension at most `1`. -/
theorem jOp_simple_on_interval {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (jIntervalEnd N a ha) μ) ≤ 1 := by
  let Φ : Module.End.eigenspace (jIntervalEnd N a ha) μ →ₗ[ℂ]
      Module.End.eigenspace ((jIntervalMatrix N a).map Complex.ofReal).mulVecLin μ :=
    { toFun := fun f ↦
        ⟨fun c ↦ f.1.1 (intervalEmbed N a c), by
          rw [Module.End.mem_eigenspace_iff]
          ext r
          have hf := congrFun (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp f.2))
            (intervalEmbed N a r)
          simp only [jIntervalEnd, LinearMap.restrict_apply, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul] at hf
          rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct] at hf
          simp only [Matrix.map_apply] at hf
          have hsum := sum_zmod_eq_sum_fin_of_support_subset_range (intervalEmbed_injective ha)
            (fun y ↦ (jMatrix N a (intervalEmbed N a r) y : ℂ) * f.1.1 y)
            (fun y hy ↦ by
              rw [range_intervalEmbed] at hy
              simp [f.1.2 y hy])
          rw [hsum] at hf
          simpa [Matrix.mulVec, dotProduct, jIntervalMatrix] using hf⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective Φ := by
    intro f g hfg
    ext x
    by_cases hx : x ∈ discreteInterval N a
    · rw [← range_intervalEmbed] at hx
      obtain ⟨c, rfl⟩ := hx
      exact congrFun (congrArg Subtype.val hfg) c
    · rw [f.1.2 x hx, g.1.2 x hx]
  calc Module.finrank ℂ (Module.End.eigenspace (jIntervalEnd N a ha) μ)
      ≤ Module.finrank ℂ
          (Module.End.eigenspace ((jIntervalMatrix N a).map Complex.ofReal).mulVecLin μ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ ≤ 1 := (jIntervalMatrix_isJacobi ha).eigenspace_finrank_le_one μ

/-- Spectral Theorem (b) (simplicity on `L²([-a, a]')`): every eigenspace of `J|_{L²([-a, a]')}`
has dimension at most `1`. -/
theorem jOp_simple_on_intervalCompl {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (jIntervalComplEnd N a ha) μ) ≤ 1 := by
  let Φ : Module.End.eigenspace (jIntervalComplEnd N a ha) μ →ₗ[ℂ]
      Module.End.eigenspace ((jIntervalComplMatrix N a).map Complex.ofReal).mulVecLin μ :=
    { toFun := fun f ↦
        ⟨fun c ↦ f.1.1 (complEmbed N a c), by
          rw [Module.End.mem_eigenspace_iff]
          ext r
          have hf := congrFun (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp f.2))
            (complEmbed N a r)
          simp only [jIntervalComplEnd, LinearMap.restrict_apply, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul] at hf
          rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct] at hf
          simp only [Matrix.map_apply] at hf
          have hsum := sum_zmod_eq_sum_fin_of_support_subset_range (complEmbed_injective ha)
            (fun y ↦ (jMatrix N a (complEmbed N a r) y : ℂ) * f.1.1 y)
            (fun y hy ↦ by
              rw [range_complEmbed ha] at hy
              simp [f.1.2 y hy])
          rw [hsum] at hf
          simpa [Matrix.mulVec, dotProduct, jIntervalComplMatrix] using hf⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective Φ := by
    intro f g hfg
    ext x
    by_cases hx : x ∈ discreteIntervalCompl N a
    · rw [← range_complEmbed ha] at hx
      obtain ⟨c, rfl⟩ := hx
      exact congrFun (congrArg Subtype.val hfg) c
    · rw [f.1.2 x hx, g.1.2 x hx]
  calc Module.finrank ℂ (Module.End.eigenspace (jIntervalComplEnd N a ha) μ)
      ≤ Module.finrank ℂ
          (Module.End.eigenspace ((jIntervalComplMatrix N a).map Complex.ofReal).mulVecLin μ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ ≤ 1 := (jIntervalComplMatrix_isJacobi ha).eigenspace_finrank_le_one μ

/-- Proposition 2.3 (`\label{psimple spectrum}`): `J` preserves `𝒞_a` and has simple spectrum on
it; moreover, any eigenvector of `J` in `𝒞_a` is automatically an eigenvector of `F_N`. -/
theorem jOp_simple_on_restrictedDFTSubspace {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (jRestrictedEnd N a ha) μ) ≤ 1 := by
  let ι : Module.End.eigenspace (jRestrictedEnd N a ha) μ →ₗ[ℂ]
      Module.End.eigenspace (jIntervalEnd N a ha) μ :=
    { toFun := fun f ↦
        ⟨⟨f.1.1, f.1.2.1⟩, by
          rw [Module.End.mem_eigenspace_iff]
          ext x
          exact congrFun (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp f.2)) x⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ι := fun f g h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (jOp_simple_on_interval ha μ)

/-- Every eigenvector of `J` in `𝒞_a` is an eigenvector of `F_N` (Proposition 2.3, part 2). -/
theorem dft_eigenvector_of_jOp_eigenvector_mem_restrictedDFTSubspace {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) {μ : ℂ} {f : ZMod N → ℂ}
    (hf : f ∈ restrictedDFTSubspace N a) (heig : jOp N a f = μ • f) :
    ∃ ν : ℂ, 𝓕 f = ν • f := by
  have hmem2 : 𝓕 f ∈ restrictedDFTSubspace N a := dft_mem_restrictedDFTSubspace hf
  have hJhat : jOp N a (𝓕 f) = μ • 𝓕 f := by
    rw [jOp_comm_dft, heig, map_smul]
  have hdim := jOp_simple_on_restrictedDFTSubspace ha μ
  rw [finrank_le_one_iff] at hdim
  obtain ⟨v₀, hv₀⟩ := hdim
  obtain ⟨c₁, hc₁⟩ := hv₀ ⟨⟨f, hf⟩, Module.End.mem_eigenspace_iff.mpr (Subtype.ext heig)⟩
  obtain ⟨c₂, hc₂⟩ := hv₀ ⟨⟨𝓕 f, hmem2⟩, Module.End.mem_eigenspace_iff.mpr (Subtype.ext hJhat)⟩
  by_cases hc₁0 : c₁ = 0
  · subst hc₁0
    have hf0 : f = 0 := by simpa using congrArg (fun z ↦ z.1.1) hc₁.symm
    exact ⟨1, by simp [hf0]⟩
  · refine ⟨c₂ / c₁, ?_⟩
    have hf1 : c₁ • v₀.1.1 = f := congrArg (fun z ↦ z.1.1) hc₁
    have hf2 : c₂ • v₀.1.1 = 𝓕 f := congrArg (fun z ↦ z.1.1) hc₂
    rw [← hf2, ← hf1, smul_smul, div_mul_cancel₀ _ hc₁0]

end JacobiMatrices

/-! ### Multiplicities of `J` and Orthonormal Eigenbasis (Propositions 2.4 & 2.5, Spectral
Theorem (b)–(d)) -/

section SpectralMultAndBasis

/-- Every eigenspace of `J` on `ZMod N → ℂ` has dimension at most `2`. -/
theorem eigenspace_jOp_finrank_le_two {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (jOp N a) μ) ≤ 2 := by
  let Φ : Module.End.eigenspace (jOp N a) μ →ₗ[ℂ]
      Module.End.eigenspace (jIntervalEnd N a ha) μ ×
        Module.End.eigenspace (jIntervalComplEnd N a ha) μ :=
    { toFun := fun f ↦
        (⟨⟨intervalProj N a f.1, intervalProj_mem_supportSubspace N a f.1⟩, by
            rw [Module.End.mem_eigenspace_iff]
            ext x
            have hf := Module.End.mem_eigenspace_iff.mp f.2
            have hdecomp : jOp N a (intervalProj N a f.1) + jOp N a (intervalComplProj N a f.1) =
                μ • intervalProj N a f.1 + μ • intervalComplProj N a f.1 := by
              rw [← map_add, ← smul_add, intervalProj_add_intervalComplProj, hf]
            by_cases hx : x ∈ discreteInterval N a
            · have h1 := intervalComplProj_mem_supportSubspace N a f.1 x (by simp [hx])
              have h2 := jOp_mapsTo_intervalCompl ha
                (intervalComplProj_mem_supportSubspace N a f.1) x (by simp [hx])
              have hrow := congrFun hdecomp x
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, mul_zero, add_zero]
                at hrow
              simpa [jIntervalEnd] using hrow
            · have h1 := intervalProj_mem_supportSubspace N a f.1 x hx
              have h2 := jOp_mapsTo_interval ha
                (intervalProj_mem_supportSubspace N a f.1) x hx
              simp [jIntervalEnd, h1, h2]⟩,
         ⟨⟨intervalComplProj N a f.1, intervalComplProj_mem_supportSubspace N a f.1⟩, by
            rw [Module.End.mem_eigenspace_iff]
            ext x
            have hf := Module.End.mem_eigenspace_iff.mp f.2
            have hdecomp : jOp N a (intervalProj N a f.1) + jOp N a (intervalComplProj N a f.1) =
                μ • intervalProj N a f.1 + μ • intervalComplProj N a f.1 := by
              rw [← map_add, ← smul_add, intervalProj_add_intervalComplProj, hf]
            by_cases hx : x ∈ discreteIntervalCompl N a
            · have h1 := intervalProj_mem_supportSubspace N a f.1 x (by
                rw [mem_discreteIntervalCompl_iff] at hx; exact hx)
              have h2 := jOp_mapsTo_interval ha
                (intervalProj_mem_supportSubspace N a f.1) x (by
                  rw [mem_discreteIntervalCompl_iff] at hx; exact hx)
              have hrow := congrFun hdecomp x
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, mul_zero, zero_add]
                at hrow
              simpa [jIntervalComplEnd] using hrow
            · have h1 := intervalComplProj_mem_supportSubspace N a f.1 x hx
              have h2 := jOp_mapsTo_intervalCompl ha
                (intervalComplProj_mem_supportSubspace N a f.1) x hx
              simp [jIntervalComplEnd, h1, h2]⟩)
      map_add' := fun _ _ ↦ by ext <;> simp [map_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul] }
  have hinj : Function.Injective Φ := by
    intro f g hfg
    ext x
    have h1 : intervalProj N a f.1 x = intervalProj N a g.1 x :=
      congrFun (congrArg (fun p ↦ p.1.1.1) hfg) x
    have h2 : intervalComplProj N a f.1 x = intervalComplProj N a g.1 x :=
      congrFun (congrArg (fun p ↦ p.2.1.1) hfg) x
    have hf := congrFun (intervalProj_add_intervalComplProj N a f.1) x
    have hg := congrFun (intervalProj_add_intervalComplProj N a g.1) x
    simp only [Pi.add_apply] at hf hg
    rw [← hf, ← hg, h1, h2]
  calc Module.finrank ℂ (Module.End.eigenspace (jOp N a) μ)
      ≤ Module.finrank ℂ (Module.End.eigenspace (jIntervalEnd N a ha) μ ×
          Module.End.eigenspace (jIntervalComplEnd N a ha) μ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank ℂ (Module.End.eigenspace (jIntervalEnd N a ha) μ) +
          Module.finrank ℂ (Module.End.eigenspace (jIntervalComplEnd N a ha) μ) :=
        Module.finrank_prod
    _ ≤ 1 + 1 := Nat.add_le_add (jOp_simple_on_interval ha μ) (jOp_simple_on_intervalCompl ha μ)
    _ = 2 := rfl

/-- Proposition 2.4 (second half) and Spectral Theorem (c): for `a ≥ (N - 2) / 4`
(`N ≤ 4 * a + 2`), if `f ∈ L²([-a, a]')` is a nonzero eigenvector of `J` with eigenvalue `μ`,
then `P_a(𝓕 f) ∈ L²([-a, a])` is a nonzero eigenvector of `J` with the same eigenvalue `μ`. -/
theorem intervalProj_dft_mem_interval_eigenspace {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) {μ : ℂ} {f : ZMod N → ℂ}
    (hf_supp : f ∈ supportSubspace N (discreteIntervalCompl N a))
    (hf_ne : f ≠ 0) (hf_eig : jOp N a f = μ • f) :
    intervalProj N a (𝓕 f) ≠ 0 ∧
      jOp N a (intervalProj N a (𝓕 f)) = μ • intervalProj N a (𝓕 f) := by
  have hproj_ne : intervalProj N a (𝓕 f) ≠ 0 := by
    intro h0
    have hfhat_compl : 𝓕 f ∈ supportSubspace N (discreteIntervalCompl N a) := by
      intro x hx
      rw [mem_discreteIntervalCompl_iff, not_not] at hx
      have hx0 := congrFun h0 x
      rwa [intervalProj_apply_of_mem (𝓕 f) hx] at hx0
    exact hf_ne (no_nonzero_compl_dft_compl ha ha4 hf_supp hfhat_compl)
  refine ⟨hproj_ne, ?_⟩
  have hJhat : jOp N a (𝓕 f) = μ • 𝓕 f := by
    rw [jOp_comm_dft, hf_eig, map_smul]
  have hdecomp : jOp N a (intervalProj N a (𝓕 f)) + jOp N a (intervalComplProj N a (𝓕 f)) =
      μ • intervalProj N a (𝓕 f) + μ • intervalComplProj N a (𝓕 f) := by
    rw [← map_add, ← smul_add, intervalProj_add_intervalComplProj, hJhat]
  ext x
  by_cases hx : x ∈ discreteInterval N a
  · have h1 := intervalComplProj_mem_supportSubspace N a (𝓕 f) x (by simp [hx])
    have h2 := jOp_mapsTo_intervalCompl ha
      (intervalComplProj_mem_supportSubspace N a (𝓕 f)) x (by simp [hx])
    have hrow := congrFun hdecomp x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, mul_zero, add_zero] at hrow
    exact hrow
  · have h1 := intervalProj_mem_supportSubspace N a (𝓕 f) x hx
    have h2 := jOp_mapsTo_interval ha (intervalProj_mem_supportSubspace N a (𝓕 f)) x hx
    simp [h1, h2]

/-- Spectral Theorem (c) and Propositions 2.4 & 2.5: for `(N - 2) / 4 ≤ a ≤ (N - 1) / 2`,
an eigenvalue `μ` of `J` has multiplicity `2` if and only if `μ` is an eigenvalue of
`J|_{L²([-a, a]')}`, and multiplicity `1` if and only if `μ` is an eigenvalue of `J|_{𝒞_a}`. -/
theorem jOp_eigenspace_finrank_two_iff {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (jOp N a) μ) = 2 ↔
      Nontrivial (Module.End.eigenspace (jIntervalComplEnd N a ha) μ) := by
  constructor
  · intro h2
    by_contra htriv
    rw [not_nontrivial_iff_subsingleton] at htriv
    have hsub : Module.End.eigenspace (jOp N a) μ ≤
        LinearMap.range (supportSubspace N (discreteInterval N a)).subtype := by
      intro f hf
      rw [Module.End.mem_eigenspace_iff] at hf
      have hcompl_eig :
          ⟨intervalComplProj N a f, intervalComplProj_mem_supportSubspace N a f⟩ ∈
            Module.End.eigenspace (jIntervalComplEnd N a ha) μ := by
        rw [Module.End.mem_eigenspace_iff]
        ext x
        have hdecomp : jOp N a (intervalProj N a f) + jOp N a (intervalComplProj N a f) =
            μ • intervalProj N a f + μ • intervalComplProj N a f := by
          rw [← map_add, ← smul_add, intervalProj_add_intervalComplProj, hf]
        by_cases hx : x ∈ discreteIntervalCompl N a
        · have h1 := intervalProj_mem_supportSubspace N a f x (by
            rw [mem_discreteIntervalCompl_iff] at hx; exact hx)
          have h2' := jOp_mapsTo_interval ha
            (intervalProj_mem_supportSubspace N a f) x (by
              rw [mem_discreteIntervalCompl_iff] at hx; exact hx)
          have hrow := congrFun hdecomp x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2', mul_zero, zero_add] at hrow
          simpa [jIntervalComplEnd] using hrow
        · have h1 := intervalComplProj_mem_supportSubspace N a f x hx
          have h2' := jOp_mapsTo_intervalCompl ha
            (intervalComplProj_mem_supportSubspace N a f) x hx
          simp [jIntervalComplEnd, h1, h2']
      have h0 := Subsingleton.elim
        (⟨⟨intervalComplProj N a f, intervalComplProj_mem_supportSubspace N a f⟩, hcompl_eig⟩ :
          Module.End.eigenspace (jIntervalComplEnd N a ha) μ) 0
      have hc0 : intervalComplProj N a f = 0 := congrArg (fun z ↦ z.1.1) h0
      refine ⟨⟨f, fun x hx ↦ ?_⟩, rfl⟩
      have hsum := congrFun (intervalProj_add_intervalComplProj N a f) x
      simp only [Pi.add_apply, hc0, Pi.zero_apply, add_zero,
        intervalProj_apply_of_notMem f hx] at hsum
      exact hsum.symm
    let ι : Module.End.eigenspace (jOp N a) μ →ₗ[ℂ]
        Module.End.eigenspace (jIntervalEnd N a ha) μ :=
      { toFun := fun f ↦
          ⟨⟨f.1, by
              obtain ⟨u, hu⟩ := LinearMap.mem_range.mp (hsub f.2)
              exact hu ▸ u.2⟩, by
            rw [Module.End.mem_eigenspace_iff]
            ext x
            exact congrFun (Module.End.mem_eigenspace_iff.mp f.2) x⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle := LinearMap.finrank_le_finrank_of_injective
      (fun f g h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)) (f := ι)
    have h1 := jOp_simple_on_interval ha μ
    omega
  · intro hnt
    obtain ⟨⟨⟨f, hf_supp⟩, hf_eig⟩, hf_ne⟩ := exists_ne (0 :
      Module.End.eigenspace (jIntervalComplEnd N a ha) μ)
    have hf_ne' : f ≠ 0 := fun h ↦ hf_ne (Subtype.ext (Subtype.ext h))
    have hf_eig' : jOp N a f = μ • f :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hf_eig)
    obtain ⟨hg_ne, hg_eig⟩ :=
      intervalProj_dft_mem_interval_eigenspace ha ha4 hf_supp hf_ne' hf_eig'
    set g := intervalProj N a (𝓕 f)
    have hg_supp : g ∈ supportSubspace N (discreteInterval N a) :=
      intervalProj_mem_supportSubspace N a (𝓕 f)
    have hli : LinearIndependent ℂ ![
        (⟨f, Module.End.mem_eigenspace_iff.mpr hf_eig'⟩ : Module.End.eigenspace (jOp N a) μ),
        (⟨g, Module.End.mem_eigenspace_iff.mpr hg_eig⟩ : Module.End.eigenspace (jOp N a) μ)] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • f + c 1 • g = 0 := by
        simpa [Fin.sum_univ_two] using congrArg Subtype.val hc
      have hc0 : c 0 = 0 := by
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hf_ne'
        have hx_compl : x ∈ discreteIntervalCompl N a := by
          by_contra hnc
          exact hx (hf_supp x hnc)
        have hgx : g x = 0 := hg_supp x (by
          rw [mem_discreteIntervalCompl_iff] at hx_compl; exact hx_compl)
        have hx0 := congrFun hsum x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgx, mul_zero, add_zero,
          Pi.zero_apply] at hx0
        exact (mul_eq_zero.mp hx0).resolve_right hx
      have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at hsum
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hg_ne
        have hx0 := congrFun hsum x
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx0
        exact (mul_eq_zero.mp hx0).resolve_right hx
      intro i
      fin_cases i <;> assumption
    have hge2 : 2 ≤ Module.finrank ℂ (Module.End.eigenspace (jOp N a) μ) := by
      simpa using hli.fintype_card_le_finrank
    exact le_antisymm (eigenspace_jOp_finrank_le_two ha μ) hge2

/-- Real orthonormal eigenbasis `{ρ_k, φ_j, \tilde φ_j}` of `J` from parts (b)–(d) of the
Spectral Theorem (equation (1.3)). -/
structure JOrthonormalEigenbasis (N a : ℕ) [NeZero N] where
  /-- Simple eigenvalues `μ_1, ..., μ_r` of `J` (corresponding to `𝒞_a`). -/
  simpleEig : Fin (4 * a + 2 - N) → ℝ
  /-- Multiplicity-two eigenvalues `ν_1, ..., ν_s` of `J`. -/
  doubleEig : Fin (N - (2 * a + 1)) → ℝ
  /-- Orthonormal simple eigenfunctions `ρ_k ∈ 𝒞_a`. -/
  rho : Fin (4 * a + 2 - N) → ZMod N → ℂ
  /-- Orthonormal double eigenfunctions `φ_j ∈ L²([-a, a])`. -/
  phi : Fin (N - (2 * a + 1)) → ZMod N → ℂ
  /-- Orthonormal double eigenfunctions `\tilde{φ}_j ∈ L²([-a, a]')`. -/
  phiTilde : Fin (N - (2 * a + 1)) → ZMod N → ℂ
  rho_real : ∀ k x, (rho k x).im = 0
  phi_real : ∀ j x, (phi j x).im = 0
  phiTilde_real : ∀ j x, (phiTilde j x).im = 0
  rho_mem_restrictedDFT : ∀ k, rho k ∈ restrictedDFTSubspace N a
  phi_supp : ∀ j, phi j ∈ supportSubspace N (discreteInterval N a)
  phiTilde_supp : ∀ j, phiTilde j ∈ supportSubspace N (discreteIntervalCompl N a)
  jOp_rho : ∀ k, jOp N a (rho k) = (simpleEig k : ℂ) • rho k
  jOp_phi : ∀ j, jOp N a (phi j) = (doubleEig j : ℂ) • phi j
  jOp_phiTilde : ∀ j, jOp N a (phiTilde j) = (doubleEig j : ℂ) • phiTilde j
  simpleEig_injective : Function.Injective simpleEig
  doubleEig_injective : Function.Injective doubleEig
  eig_disjoint : ∀ k j, simpleEig k ≠ doubleEig j
  orthonormal_basis :
    Orthonormal ℂ (Sum.elim (fun k ↦ WithLp.toLp 2 (rho k))
      (Sum.elim (fun j ↦ WithLp.toLp 2 (phi j)) (fun j ↦ WithLp.toLp 2 (phiTilde j))))

/-- Existence of the canonical real orthonormal eigenbasis `{ρ_k, φ_j, \tilde φ_j}` of `J`
for `(N - 2) / 4 ≤ a ≤ (N - 1) / 2` (Spectral Theorem (b)–(d)). -/
theorem exists_jOrthonormalEigenbasis {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) :
    Nonempty (JOrthonormalEigenbasis N a) := by
  classical
  let hA := (jIntervalMatrix_isJacobi (N := N) (a := a) ha).isHermitian
  let hC := (jIntervalComplMatrix_isJacobi (N := N) (a := a) ha).isHermitian
  have hinjA : Function.Injective hA.eigenvalues :=
    (jIntervalMatrix_isJacobi ha).eigenvalues_injective
  have hinjC : Function.Injective hC.eigenvalues :=
    (jIntervalComplMatrix_isJacobi ha).eigenvalues_injective
  -- Embed each `Fin (2a + 1)` real eigenvector into `L²([-a, a])` and each `Fin s` real
  -- eigenvector into `L²([-a, a]')`.
  let embA (i : Fin (2 * a + 1)) : ZMod N → ℂ := fun x ↦
    if hx : x ∈ discreteInterval N a then
      ((hA.eigenvectorBasis i ((Equiv.ofInjective (intervalEmbed N a)
        (intervalEmbed_injective ha)).symm ⟨x, by rwa [range_intervalEmbed]⟩) : ℝ) : ℂ)
    else 0
  let embC (j : Fin (N - (2 * a + 1))) : ZMod N → ℂ := fun x ↦
    if hx : x ∈ discreteIntervalCompl N a then
      ((hC.eigenvectorBasis j ((Equiv.ofInjective (complEmbed N a)
        (complEmbed_injective ha)).symm ⟨x, by rwa [range_complEmbed ha]⟩) : ℝ) : ℂ)
    else 0
  have hembA_supp : ∀ i, embA i ∈ supportSubspace N (discreteInterval N a) := fun i x hx ↦ by
    dsimp only [embA]
    split_ifs
    rfl
  have hembC_supp : ∀ j, embC j ∈ supportSubspace N (discreteIntervalCompl N a) := fun j x hx ↦ by
    dsimp only [embC]
    split_ifs
    rfl
  have hembA_eig : ∀ i, jOp N a (embA i) = (hA.eigenvalues i : ℂ) • embA i := by
    intro i
    have hsupp := jOp_mapsTo_interval ha (hembA_supp i)
    ext x
    by_cases hx : x ∈ discreteInterval N a
    · rw [← range_intervalEmbed] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct]
      simp only [Matrix.map_apply]
      have hsum := sum_zmod_eq_sum_fin_of_support_subset_range (intervalEmbed_injective ha)
        (fun y ↦ (jMatrix N a (intervalEmbed N a r) y : ℂ) * embA i y)
        (fun y hy ↦ by rw [range_intervalEmbed] at hy; simp [hembA_supp i y hy])
      rw [hsum]
      have hrow := congrFun (hA.mulVec_eigenvectorBasis i) r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
      have hrowC := congrArg Complex.ofReal hrow
      simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hrowC
      have hc_eq (c : Fin (2 * a + 1)) :
          embA i (intervalEmbed N a c) = (hA.eigenvectorBasis i c : ℂ) := by
        dsimp only [embA]
        split_ifs with h
        · simp [Equiv.ofInjective_symm_apply]
        · exact absurd (by rw [← range_intervalEmbed]; exact ⟨c, rfl⟩) h
      simp_rw [hc_eq]
      simpa [jIntervalMatrix, hc_eq] using hrowC
    · simp [hsupp x hx, hembA_supp i x hx]
  have hembC_eig : ∀ j, jOp N a (embC j) = (hC.eigenvalues j : ℂ) • embC j := by
    intro j
    have hsupp := jOp_mapsTo_intervalCompl ha (hembC_supp j)
    ext x
    by_cases hx : x ∈ discreteIntervalCompl N a
    · rw [← range_complEmbed ha] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct]
      simp only [Matrix.map_apply]
      have hsum := sum_zmod_eq_sum_fin_of_support_subset_range (complEmbed_injective ha)
        (fun y ↦ (jMatrix N a (complEmbed N a r) y : ℂ) * embC j y)
        (fun y hy ↦ by rw [range_complEmbed ha] at hy; simp [hembC_supp j y hy])
      rw [hsum]
      have hrow := congrFun (hC.mulVec_eigenvectorBasis j) r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
      have hrowC := congrArg Complex.ofReal hrow
      simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hrowC
      have hc_eq (c : Fin (N - (2 * a + 1))) :
          embC j (complEmbed N a c) = (hC.eigenvectorBasis j c : ℂ) := by
        dsimp only [embC]
        split_ifs with h
        · simp [Equiv.ofInjective_symm_apply]
        · exact absurd (complEmbed_mem_compl ha c) h
      simp_rw [hc_eq]
      simpa [jIntervalComplMatrix, hc_eq] using hrowC
    · simp [hsupp x hx, hembC_supp j x hx]
  -- Every eigenvalue `hC.eigenvalues j` appears among `hA.eigenvalues i` by Proposition 2.4.
  have hC_in_A : ∀ j : Fin (N - (2 * a + 1)), ∃ i : Fin (2 * a + 1),
      hA.eigenvalues i = hC.eigenvalues j := by
    intro j
    have hembC_ne : embC j ≠ 0 := by
      intro h0
      have hnorm := hC.eigenvectorBasis.orthonormal.1 j
      have hzero : hC.eigenvectorBasis j = 0 := by
        ext c
        have h1 := congrFun h0 (complEmbed N a c)
        dsimp only [embC] at h1
        split_ifs at h1 with h
        · simp only [Equiv.ofInjective_symm_apply, Pi.zero_apply] at h1
          exact Complex.ofReal_eq_zero.mp h1
        · exact absurd (complEmbed_mem_compl ha c) h
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    obtain ⟨hg_ne, hg_eig⟩ :=
      intervalProj_dft_mem_interval_eigenspace ha ha4 (hembC_supp j) hembC_ne (hembC_eig j)
    set g := intervalProj N a (𝓕 (embC j))
    -- Since `embA i` form an orthonormal basis of `L²([-a, a])`, some `i` has nonzero inner
    -- product with `g`, forcing `hA.eigenvalues i = hC.eigenvalues j`.
    by_contra hnone
    push Not at hnone
    have horthA : ∀ i : Fin (2 * a + 1),
        ∑ c : Fin (2 * a + 1), (hA.eigenvectorBasis i c : ℂ) * g (intervalEmbed N a c) = 0 := by
      intro i
      have hsym : ∑ x : ZMod N, jOp N a (embA i) x * g x =
          ∑ x : ZMod N, embA i x * jOp N a g x := by
        have h1 : ∑ x : ZMod N, embA i x * jOp N a g x =
            ∑ x : ZMod N, ∑ y : ZMod N, embA i x * ((jMatrix N a x y : ℂ) * g y) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct, Finset.mul_sum]
          simp only [Matrix.map_apply]
        have h2 : ∑ x : ZMod N, jOp N a (embA i) x * g x =
            ∑ x : ZMod N, ∑ y : ZMod N, embA i y * ((jMatrix N a x y : ℂ) * g x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct, Finset.sum_mul]
          simp only [Matrix.map_apply]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          ring
        rw [h1, h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        have hHerm := congrFun (congrFun (jMatrix_isHermitian N a) x) y
        simp only [Matrix.conjTranspose_apply, star_trivial] at hHerm
        rw [hHerm]
      rw [hembA_eig i] at hsym
      rw [hg_eig] at hsym
      simp only [Pi.smul_apply, smul_eq_mul] at hsym
      have hdiff : ((hA.eigenvalues i : ℂ) - (hC.eigenvalues j : ℂ)) *
          ∑ x : ZMod N, embA i x * g x = 0 := by
        have hl : ∑ x : ZMod N, (hA.eigenvalues i : ℂ) * embA i x * g x =
            (hA.eigenvalues i : ℂ) * ∑ x : ZMod N, embA i x * g x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        have hr : ∑ x : ZMod N, embA i x * ((hC.eigenvalues j : ℂ) * g x) =
            (hC.eigenvalues j : ℂ) * ∑ x : ZMod N, embA i x * g x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        linear_combination hsym - hl + hr
      have hne_eig : (hA.eigenvalues i : ℂ) - (hC.eigenvalues j : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (hnone i))
      have hsum0 := (mul_eq_zero.mp hdiff).resolve_left hne_eig
      have hreidx := sum_zmod_eq_sum_fin_of_support_subset_range (intervalEmbed_injective ha)
        (fun x ↦ embA i x * g x)
        (fun x hx ↦ by rw [range_intervalEmbed] at hx; simp [hembA_supp i x hx])
      rw [hreidx] at hsum0
      refine Eq.trans ?_ hsum0
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [embA]
      split_ifs with h
      · simp [Equiv.ofInjective_symm_apply]
      · exact absurd (by rw [← range_intervalEmbed]; exact ⟨c, rfl⟩) h
    -- Expand `v := fun c ↦ g (intervalEmbed N a c)` in `hA.eigenvectorBasis` to get `g = 0`.
    let v : EuclideanSpace ℂ (Fin (2 * a + 1)) :=
      WithLp.toLp 2 fun c ↦ g (intervalEmbed N a c)
    have hv0 : v = 0 := by
      apply ext_inner_left ℂ
      intro w
      -- Use the orthonormal basis `hA.eigenvectorBasis` lifted to `ℂ`.
      have hw : w = ∑ i : Fin (2 * a + 1),
          (∑ c : Fin (2 * a + 1), w c * (hA.eigenvectorBasis i c : ℂ)) •
            WithLp.toLp 2 (fun c ↦ (hA.eigenvectorBasis i c : ℂ)) := by
        ext c
        have hbasis : (∑ i : Fin (2 * a + 1),
            (∑ c' : Fin (2 * a + 1), (w c').re * hA.eigenvectorBasis i c') *
              hA.eigenvectorBasis i c) = (w c).re ∧
            (∑ i : Fin (2 * a + 1),
              (∑ c' : Fin (2 * a + 1), (w c').im * hA.eigenvectorBasis i c') *
                hA.eigenvectorBasis i c) = (w c).im := by
          constructor
          · have hvec := hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 fun c' ↦ (w c').re)
            simpa [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
              dotProduct, mul_comm] using congrFun (congrArg WithLp.ofLp hvec) c
          · have hvec := hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 fun c' ↦ (w c').im)
            simpa [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
              dotProduct, mul_comm] using congrFun (congrArg WithLp.ofLp hvec) c
        apply Complex.ext
        · simpa [Complex.re_sum, mul_comm] using hbasis.1.symm
        · simpa [Complex.im_sum, mul_comm] using hbasis.2.symm
      rw [inner_zero_right, hw, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left]
      have hinner0 : ⟪WithLp.toLp 2 (fun c ↦ (hA.eigenvectorBasis i c : ℂ)), v⟫_ℂ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simpa [v, star_trivial, mul_comm] using horthA i
      rw [hinner0, mul_zero]
    apply hg_ne
    ext x
    by_cases hx : x ∈ discreteInterval N a
    · rw [← range_intervalEmbed] at hx
      obtain ⟨c, rfl⟩ := hx
      exact congrFun (congrArg WithLp.ofLp hv0) c
    · exact intervalProj_mem_supportSubspace N a (𝓕 (embC j)) x hx
  -- Choose the matching index `matchIdx : Fin s ↪ Fin (2a + 1)` and complement `remIdx`.
  let matchIdx : Fin (N - (2 * a + 1)) ↪ Fin (2 * a + 1) :=
    ⟨fun j ↦ (hC_in_A j).choose, fun j₁ j₂ h ↦ by
      change (hC_in_A j₁).choose = (hC_in_A j₂).choose at h
      exact hinjC (by rw [← (hC_in_A j₁).choose_spec, ← (hC_in_A j₂).choose_spec, h])⟩
  have hcard_compl : Fintype.card {i : Fin (2 * a + 1) // i ∉ Set.range matchIdx} =
      Fintype.card (Fin (4 * a + 2 - N)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_range, Fintype.card_fin,
      Fintype.card_fin]
    omega
  let remEquiv : Fin (4 * a + 2 - N) ≃ {i : Fin (2 * a + 1) // i ∉ Set.range matchIdx} :=
    (Fintype.equivOfCardEq hcard_compl).symm
  let remIdx : Fin (4 * a + 2 - N) ↪ Fin (2 * a + 1) :=
    ⟨fun k ↦ (remEquiv k).1, fun k₁ k₂ h ↦ remEquiv.injective (Subtype.ext h)⟩
  -- Each `embA (remIdx k)` has eigenvalue not in `hC.eigenvalues`, so
  -- `P_a^⊥ (𝓕 (embA (remIdx k))) = 0`, hence `embA (remIdx k) ∈ 𝒞_a`.
  have hrho_mem : ∀ k : Fin (4 * a + 2 - N), embA (remIdx k) ∈ restrictedDFTSubspace N a := by
    intro k
    refine ⟨hembA_supp (remIdx k), ?_⟩
    intro x hx
    rw [← mem_discreteIntervalCompl_iff] at hx
    -- `P_a^⊥ (𝓕 (embA (remIdx k)))` is an eigenvector of `J|_{L²([-a,a]')}` with eigenvalue
    -- `hA.eigenvalues (remIdx k)`, which cannot be nonzero since `hC` lists all `s` eigenvalues.
    have hnotC : ∀ j : Fin (N - (2 * a + 1)), hC.eigenvalues j ≠ hA.eigenvalues (remIdx k) := by
      intro j hj
      have hmatch : matchIdx j = remIdx k :=
        hinjA ((hC_in_A j).choose_spec.trans hj)
      exact (remEquiv k).2 ⟨j, hmatch⟩
    -- Any eigenvector in `L²([-a, a]')` with eigenvalue `λ` lies in `range hC.eigenvalues`.
    have hcomp_eig : jOp N a (intervalComplProj N a (𝓕 (embA (remIdx k)))) =
        (hA.eigenvalues (remIdx k) : ℂ) • intervalComplProj N a (𝓕 (embA (remIdx k))) := by
      have hJhat : jOp N a (𝓕 (embA (remIdx k))) =
          (hA.eigenvalues (remIdx k) : ℂ) • 𝓕 (embA (remIdx k)) := by
        rw [jOp_comm_dft, hembA_eig (remIdx k), map_smul]
      have hdecomp : jOp N a (intervalProj N a (𝓕 (embA (remIdx k)))) +
          jOp N a (intervalComplProj N a (𝓕 (embA (remIdx k)))) =
          (hA.eigenvalues (remIdx k) : ℂ) • intervalProj N a (𝓕 (embA (remIdx k))) +
            (hA.eigenvalues (remIdx k) : ℂ) • intervalComplProj N a (𝓕 (embA (remIdx k))) := by
        rw [← map_add, ← smul_add, intervalProj_add_intervalComplProj, hJhat]
      ext y
      by_cases hy : y ∈ discreteIntervalCompl N a
      · have h1 := intervalProj_mem_supportSubspace N a (𝓕 (embA (remIdx k))) y (by
          rw [mem_discreteIntervalCompl_iff] at hy; exact hy)
        have h2 := jOp_mapsTo_interval ha
          (intervalProj_mem_supportSubspace N a (𝓕 (embA (remIdx k)))) y (by
            rw [mem_discreteIntervalCompl_iff] at hy; exact hy)
        have hrow := congrFun hdecomp y
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, mul_zero, zero_add] at hrow
        exact hrow
      · have h1 := intervalComplProj_mem_supportSubspace N a (𝓕 (embA (remIdx k))) y hy
        have h2 := jOp_mapsTo_intervalCompl ha
          (intervalComplProj_mem_supportSubspace N a (𝓕 (embA (remIdx k)))) y hy
        simp [h1, h2]
    have hcomp0 : intervalComplProj N a (𝓕 (embA (remIdx k))) = 0 := by
      by_contra hne0
      have horthC : ∀ j : Fin (N - (2 * a + 1)),
          ∑ c : Fin (N - (2 * a + 1)), (hC.eigenvectorBasis j c : ℂ) *
            intervalComplProj N a (𝓕 (embA (remIdx k))) (complEmbed N a c) = 0 := by
        intro j
        set w0 := intervalComplProj N a (𝓕 (embA (remIdx k)))
        have hsym : ∑ y : ZMod N, jOp N a (embC j) y * w0 y =
            ∑ y : ZMod N, embC j y * jOp N a w0 y := by
          have h1 : ∑ y : ZMod N, embC j y * jOp N a w0 y =
              ∑ y : ZMod N, ∑ z : ZMod N, embC j y * ((jMatrix N a y z : ℂ) * w0 z) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct, Finset.mul_sum]
            simp only [Matrix.map_apply]
          have h2 : ∑ y : ZMod N, jOp N a (embC j) y * w0 y =
              ∑ y : ZMod N, ∑ z : ZMod N, embC j z * ((jMatrix N a y z : ℂ) * w0 y) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct, Finset.sum_mul]
            simp only [Matrix.map_apply]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            ring
          rw [h1, h2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
          have hHerm := congrFun (congrFun (jMatrix_isHermitian N a) y) z
          simp only [Matrix.conjTranspose_apply, star_trivial] at hHerm
          rw [hHerm]
        rw [hembC_eig j] at hsym
        rw [hcomp_eig] at hsym
        simp only [Pi.smul_apply, smul_eq_mul] at hsym
        have hdiff : ((hC.eigenvalues j : ℂ) - (hA.eigenvalues (remIdx k) : ℂ)) *
            ∑ y : ZMod N, embC j y * w0 y = 0 := by
          have hl : ∑ y : ZMod N, (hC.eigenvalues j : ℂ) * embC j y * w0 y =
              (hC.eigenvalues j : ℂ) * ∑ y : ZMod N, embC j y * w0 y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
          have hr : ∑ y : ZMod N, embC j y * ((hA.eigenvalues (remIdx k) : ℂ) * w0 y) =
              (hA.eigenvalues (remIdx k) : ℂ) * ∑ y : ZMod N, embC j y * w0 y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
          linear_combination hsym - hl + hr
        have hne_eig : (hC.eigenvalues j : ℂ) - (hA.eigenvalues (remIdx k) : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (Complex.ofReal_injective.ne (hnotC j))
        have hsum0 := (mul_eq_zero.mp hdiff).resolve_left hne_eig
        have hreidx := sum_zmod_eq_sum_fin_of_support_subset_range (complEmbed_injective ha)
          (fun y ↦ embC j y * w0 y)
          (fun y hy ↦ by rw [range_complEmbed ha] at hy; simp [hembC_supp j y hy])
        rw [hreidx] at hsum0
        refine Eq.trans ?_ hsum0
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        dsimp only [embC]
        split_ifs with h
        · simp [Equiv.ofInjective_symm_apply]
        · exact absurd (complEmbed_mem_compl ha c) h
      let v : EuclideanSpace ℂ (Fin (N - (2 * a + 1))) :=
        WithLp.toLp 2 fun c ↦ intervalComplProj N a (𝓕 (embA (remIdx k))) (complEmbed N a c)
      have hv0 : v = 0 := by
        apply ext_inner_left ℂ
        intro w
        have hw : w = ∑ j : Fin (N - (2 * a + 1)),
            (∑ c : Fin (N - (2 * a + 1)), w c * (hC.eigenvectorBasis j c : ℂ)) •
              WithLp.toLp 2 (fun c ↦ (hC.eigenvectorBasis j c : ℂ)) := by
          ext c
          have hbasis : (∑ j : Fin (N - (2 * a + 1)),
              (∑ c' : Fin (N - (2 * a + 1)), (w c').re * hC.eigenvectorBasis j c') *
                hC.eigenvectorBasis j c) = (w c).re ∧
              (∑ j : Fin (N - (2 * a + 1)),
                (∑ c' : Fin (N - (2 * a + 1)), (w c').im * hC.eigenvectorBasis j c') *
                  hC.eigenvectorBasis j c) = (w c).im := by
            constructor
            · have hvec := hC.eigenvectorBasis.sum_repr (WithLp.toLp 2 fun c' ↦ (w c').re)
              simpa [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
                dotProduct, mul_comm] using congrFun (congrArg WithLp.ofLp hvec) c
            · have hvec := hC.eigenvectorBasis.sum_repr (WithLp.toLp 2 fun c' ↦ (w c').im)
              simpa [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
                dotProduct, mul_comm] using congrFun (congrArg WithLp.ofLp hvec) c
          apply Complex.ext
          · simpa [Complex.re_sum, mul_comm] using hbasis.1.symm
          · simpa [Complex.im_sum, mul_comm] using hbasis.2.symm
        rw [inner_zero_right, hw, sum_inner]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [inner_smul_left]
        have hinner0 : ⟪WithLp.toLp 2 (fun c ↦ (hC.eigenvectorBasis j c : ℂ)), v⟫_ℂ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simpa [v, star_trivial, mul_comm] using horthC j
        rw [hinner0, mul_zero]
      apply hne0
      ext y
      by_cases hy : y ∈ discreteIntervalCompl N a
      · rw [← range_complEmbed ha] at hy
        obtain ⟨c, rfl⟩ := hy
        exact congrFun (congrArg WithLp.ofLp hv0) c
      · exact intervalComplProj_mem_supportSubspace N a (𝓕 (embA (remIdx k))) y hy
    have hy0 := congrFun hcomp0 x
    simp only [intervalComplProj_apply, Pi.zero_apply] at hy0
    have hpx : intervalProj N a (𝓕 (embA (remIdx k))) x = 0 :=
      intervalProj_apply_of_notMem _ (by simpa [mem_discreteIntervalCompl_iff] using hx)
    linear_combination hy0 + hpx
  -- Orthonormality of the combined family in `EuclideanSpace ℂ (ZMod N)`.
  have hembA_inner : ∀ i₁ i₂,
      ⟪WithLp.toLp 2 (embA i₁), WithLp.toLp 2 (embA i₂)⟫_ℂ = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hreidx := sum_zmod_eq_sum_fin_of_support_subset_range (intervalEmbed_injective ha)
      (fun x ↦ embA i₂ x * star (embA i₁ x))
      (fun x hx ↦ by rw [range_intervalEmbed] at hx; simp [hembA_supp i₂ x hx])
    rw [hreidx]
    have hsum : (∑ c : Fin (2 * a + 1),
        embA i₂ (intervalEmbed N a c) * star (embA i₁ (intervalEmbed N a c))) =
        ((∑ c : Fin (2 * a + 1), hA.eigenvectorBasis i₁ c * hA.eigenvectorBasis i₂ c : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc : intervalEmbed N a c ∈ discreteInterval N a := by
        rw [← range_intervalEmbed]; exact ⟨c, rfl⟩
      dsimp only [embA]
      split_ifs
      simp [Equiv.ofInjective_symm_apply, mul_comm]
    rw [hsum]
    by_cases h12 : i₁ = i₂
    · subst h12
      have hnorm := hA.eigenvectorBasis.orthonormal.1 i₁
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hnorm
      simp only [Real.norm_eq_abs, sq_abs] at hnorm
      have hsq : ∑ c : Fin (2 * a + 1),
          hA.eigenvectorBasis i₁ c * hA.eigenvectorBasis i₁ c = 1 := by
        simpa [sq] using hnorm
      simp [hsq]
    · have horth := hA.eigenvectorBasis.orthonormal.2 h12
      dsimp only at horth
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
      simp only [star_trivial] at horth
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12]
      have horth' : ∑ c : Fin (2 * a + 1),
          hA.eigenvectorBasis i₁ c * hA.eigenvectorBasis i₂ c = 0 := by
        simpa [mul_comm] using horth
      simp [horth']
  have hembC_inner : ∀ j₁ j₂,
      ⟪WithLp.toLp 2 (embC j₁), WithLp.toLp 2 (embC j₂)⟫_ℂ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hreidx := sum_zmod_eq_sum_fin_of_support_subset_range (complEmbed_injective ha)
      (fun x ↦ embC j₂ x * star (embC j₁ x))
      (fun x hx ↦ by rw [range_complEmbed ha] at hx; simp [hembC_supp j₂ x hx])
    rw [hreidx]
    have hsum : (∑ c : Fin (N - (2 * a + 1)),
        embC j₂ (complEmbed N a c) * star (embC j₁ (complEmbed N a c))) =
        ((∑ c : Fin (N - (2 * a + 1)),
          hC.eigenvectorBasis j₁ c * hC.eigenvectorBasis j₂ c : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc := complEmbed_mem_compl ha c
      dsimp only [embC]
      split_ifs
      simp [Equiv.ofInjective_symm_apply, mul_comm]
    rw [hsum]
    by_cases h12 : j₁ = j₂
    · subst h12
      have hnorm := hC.eigenvectorBasis.orthonormal.1 j₁
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hnorm
      simp only [Real.norm_eq_abs, sq_abs] at hnorm
      have hsq : ∑ c : Fin (N - (2 * a + 1)),
          hC.eigenvectorBasis j₁ c * hC.eigenvectorBasis j₁ c = 1 := by
        simpa [sq] using hnorm
      simp [hsq]
    · have horth := hC.eigenvectorBasis.orthonormal.2 h12
      dsimp only at horth
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
      simp only [star_trivial] at horth
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12]
      have horth' : ∑ c : Fin (N - (2 * a + 1)),
          hC.eigenvectorBasis j₁ c * hC.eigenvectorBasis j₂ c = 0 := by
        simpa [mul_comm] using horth
      simp [horth']
  have hembAC_inner : ∀ i j,
      ⟪WithLp.toLp 2 (embA i), WithLp.toLp 2 (embC j)⟫_ℂ = 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ discreteInterval N a
    · simp [hembC_supp j x (by simp [hx])]
    · simp [hembA_supp i x hx]
  refine ⟨⟨fun k ↦ hA.eigenvalues (remIdx k), hC.eigenvalues,
    fun k ↦ embA (remIdx k), fun j ↦ embA (matchIdx j), embC,
    fun k x ↦ by simp only [embA]; split_ifs <;> simp,
    fun j x ↦ by simp only [embA]; split_ifs <;> simp,
    fun j x ↦ by simp only [embC]; split_ifs <;> simp,
    hrho_mem, fun j ↦ hembA_supp (matchIdx j), hembC_supp,
    fun k ↦ hembA_eig (remIdx k),
    fun j ↦ by
      have hspec := (hC_in_A j).choose_spec
      change hA.eigenvalues (matchIdx j) = hC.eigenvalues j at hspec
      rw [hembA_eig (matchIdx j), hspec],
    hembC_eig,
    hinjA.comp remIdx.injective,
    hinjC,
    fun k j h ↦ (remEquiv k).2 ⟨j, hinjA ((hC_in_A j).choose_spec.trans h.symm)⟩,
    ?_⟩⟩
  rw [orthonormal_iff_ite]
  intro u v
  rcases u with k₁ | (j₁ | j₁) <;> rcases v with k₂ | (j₂ | j₂)
  · simp only [Sum.elim_inl, Sum.inl.injEq, hembA_inner, remIdx.injective.eq_iff]
  · simp only [Sum.elim_inl, Sum.elim_inr, hembA_inner, reduceCtorEq, reduceIte]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm fun h' ↦ (remEquiv k₁).2 ⟨j₂, h'⟩
  · simp [hembAC_inner]
  · simp only [Sum.elim_inr, Sum.elim_inl, hembA_inner, reduceCtorEq, reduceIte]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ (remEquiv k₂).2 ⟨j₁, h'⟩
  · simp only [Sum.elim_inr, Sum.elim_inl, Sum.inr.injEq, Sum.inl.injEq, hembA_inner,
      matchIdx.injective.eq_iff]
  · simp [hembAC_inner]
  · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, reduceIte]
    rw [← inner_conj_symm, hembAC_inner, map_zero]
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [← inner_conj_symm, hembAC_inner, map_zero]
    simp
  · simp [hembC_inner]

end SpectralMultAndBasis

end Papers.arxiv_2407_20379
