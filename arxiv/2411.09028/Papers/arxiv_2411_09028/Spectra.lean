module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Harrison, Clare Pruss, "Circulant
   graphs as an example of discrete quantum unique ergodicity", arXiv:2411.09028 (v1),
   https://arxiv.org/abs/2411.09028. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09028.Defs
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Spectra and Eigenvalue Multiplicities of Circulant Graphs

This module formalizes Section 3 of Harrison and Pruss (`arXiv:2411.09028v1`): trigonometric
eigenvalues and real/rotated Fourier eigenbases of `circulantGraphFin n a`, the cyclotomic
root-of-unity multiplicity classification for prime-order 4-regular circulant graphs, the
`C_{13}(2, 3)` quadruple-multiplicity witness, and a standard-Lean-axioms disproof of the
unguarded literal statement of Proposition 3 at `j = k`.

## Main declarations

- **Eigenvalues & eigenbases**: `circulantAdjEigenvalue`, `fourRegEigenvalue`,
  `adjMatrix_circulantGraphFin_mulVec_cycleCosVec`,
  `adjMatrix_circulantGraphFin_mulVec_cycleSinVec`,
  `adjMatrix_circulantGraphFin_mulVec_cycleFourierVec`,
  `adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis`, `isAdjEigenbasis_cycleFourierBasis`,
  `adjMatrix_circulantGraphFin_mulVec_rotatedFourierBasis`, `isAdjEigenbasis_rotatedFourierBasis`,
  `adjEuclideanEigenspace_circulantGraphFin_eq_span`,
  `finrank_adjEuclideanEigenspace_circulantGraphFin`,
  `finrank_adjEuclideanEigenspace_top_eq_one_of_gcd_eq_one`,
  `finrank_adjEuclideanEigenspace_top_eq_one_of_connected`,
  `two_le_finrank_adjEuclideanEigenspace_of_ne`.
- **Prime-order 4-regular multiplicity (`prop: spec multiplicity`, `LMPdraft1.tex:268-318`)**:
  `fourRegEigenvalue_eq_iff_of_prime`, `prop_spec_multiplicity_not_dvd`,
  `prop_spec_multiplicity_dvd`.
- **Example `C_{13}(2, 3)` & literal-statement disproof (`LMPdraft1.tex:233-252, 269, 345-349`)**:
  `c13_2_3_adjMatrix_eq`, `c13_2_3_spectral_witness`,
  `prop_spec_multiplicity_literal_counterexample`.

## Source correspondence & formalization notes

Formalizes Section 3 (`\label{sec spectra}`, `LMPdraft1.tex:257-357`). At `LMPdraft1.tex:269`,
Proposition 3 omits `j ≠ k` (used at line 273); `prop_spec_multiplicity_literal_counterexample`
refutes the literal statement at `C_{13}(2, 3)`, `j = k = 1`, while `prop_spec_multiplicity_dvd`
gives the sharp repaired result (`Papers/arxiv_2411_09028/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2411_09028

open Finset Function
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Circulant Eigenvalues and Real Fourier Eigenbases -/

section CirculantEigenvalues

/-- The `j`-th adjacency eigenvalue
`∑ k : Fin m, 2 * Real.cos (2 * Real.pi * a k * j / n)` of `circulantGraphFin n a`. -/
noncomputable def circulantAdjEigenvalue {m : ℕ} (n : ℕ) (a : Fin m → ℕ) (j : ℕ) : ℝ :=
  ∑ k : Fin m, 2 * Real.cos (2 * Real.pi * (a k : ℝ) * (j : ℝ) / (n : ℝ))

/-- Definitional expansion of `circulantAdjEigenvalue`. -/
theorem circulantAdjEigenvalue_def {m : ℕ} (n : ℕ) (a : Fin m → ℕ) (j : ℕ) :
    circulantAdjEigenvalue n a j =
      ∑ k : Fin m, 2 * Real.cos (2 * Real.pi * (a k : ℝ) * (j : ℝ) / (n : ℝ)) := by
  rfl

/-- At frequency `j = 0`, `circulantAdjEigenvalue n a 0 = 2 * m`. -/
@[simp]
theorem circulantAdjEigenvalue_zero {m : ℕ} (n : ℕ) (a : Fin m → ℕ) :
    circulantAdjEigenvalue n a 0 = 2 * (m : ℝ) := by
  simp [circulantAdjEigenvalue_def, mul_comm]

/-- Specialized 4-regular circulant eigenvalue `λ_j` for `C_n(a₁, a₂)`. -/
noncomputable def fourRegEigenvalue (n a₁ a₂ j : ℕ) : ℝ :=
  circulantAdjEigenvalue n ![a₁, a₂] j

/-- Definitional expansion of `fourRegEigenvalue`. -/
theorem fourRegEigenvalue_def (n a₁ a₂ j : ℕ) :
    fourRegEigenvalue n a₁ a₂ j = circulantAdjEigenvalue n ![a₁, a₂] j := by
  rfl

/-- Expansion of `circulantAdjEigenvalue` for two generators `![a₁, a₂]`. -/
@[simp]
theorem circulantAdjEigenvalue_two (n a₁ a₂ j : ℕ) :
    circulantAdjEigenvalue n ![a₁, a₂] j =
      2 * Real.cos (2 * Real.pi * (a₁ : ℝ) * (j : ℝ) / (n : ℝ)) +
        2 * Real.cos (2 * Real.pi * (a₂ : ℝ) * (j : ℝ) / (n : ℝ)) := by
  simp [circulantAdjEigenvalue_def, Fin.sum_univ_two]

/-- Closed-form cosine sum formula for `fourRegEigenvalue`. -/
@[simp]
theorem fourRegEigenvalue_eq (n a₁ a₂ j : ℕ) :
    fourRegEigenvalue n a₁ a₂ j =
      2 * Real.cos (2 * Real.pi * (a₁ : ℝ) * (j : ℝ) / (n : ℝ)) +
        2 * Real.cos (2 * Real.pi * (a₂ : ℝ) * (j : ℝ) / (n : ℝ)) := by
  rw [fourRegEigenvalue_def, circulantAdjEigenvalue_two]

private lemma circulantAdjEigenvalue_eq_of_dvd_sub_or_add {m : ℕ} {n : ℕ} (hn : n ≠ 0)
    (a : Fin m → ℕ) {j k : ℕ}
    (hdvd : (n : ℤ) ∣ (j : ℤ) - (k : ℤ) ∨ (n : ℤ) ∣ (j : ℤ) + (k : ℤ)) :
    circulantAdjEigenvalue n a j = circulantAdjEigenvalue n a k := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [circulantAdjEigenvalue_def, circulantAdjEigenvalue_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hj : (j : ℝ) = k + n * q := by exact_mod_cast (by linarith : (j : ℤ) = k + n * q)
    rw [show 2 * Real.pi * (a r : ℝ) * j / n =
        2 * Real.pi * (a r : ℝ) * k / n + ((a r : ℤ) * q : ℤ) * (2 * Real.pi) by
      rw [hj]; push_cast; field_simp [hn_ne], Real.cos_add_int_mul_two_pi]
  · have hj : (j : ℝ) = -k + n * q := by exact_mod_cast (by linarith : (j : ℤ) = -k + n * q)
    rw [show 2 * Real.pi * (a r : ℝ) * j / n =
        -(2 * Real.pi * (a r : ℝ) * k / n) + ((a r : ℤ) * q : ℤ) * (2 * Real.pi) by
      rw [hj]; push_cast; field_simp [hn_ne], Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Cosine parity invariance `λ_{n - j} = λ_j` for `j ≤ n` (`n ≠ 0`). -/
theorem circulantAdjEigenvalue_sub {m : ℕ} {n : ℕ} (hn : n ≠ 0) (a : Fin m → ℕ)
    {j : ℕ} (hj : j ≤ n) :
    circulantAdjEigenvalue n a (n - j) = circulantAdjEigenvalue n a j :=
  circulantAdjEigenvalue_eq_of_dvd_sub_or_add hn a
    (Or.inr ⟨1, by rw [Nat.cast_sub hj]; ring⟩)

/-- `circulantAdjEigenvalue` agrees on `SimpleGraph.cycleFourierFreq n k` and `k.val`. -/
theorem circulantAdjEigenvalue_cycleFourierFreq {m : ℕ} {n : ℕ} [NeZero n]
    (a : Fin m → ℕ) (k : Fin n) :
    circulantAdjEigenvalue n a (SimpleGraph.cycleFourierFreq n k) =
      circulantAdjEigenvalue n a k.val := by
  rw [SimpleGraph.cycleFourierFreq_apply]
  split_ifs
  · rfl
  · exact circulantAdjEigenvalue_sub (NeZero.ne n) a k.isLt.le

private lemma reg_ofNat_injective {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) :
    Function.Injective (fun k : Fin m ↦ Fin.ofNat n (a k)) := by
  obtain ⟨hmono, hbd⟩ := (isRegularCirculantGenerators_iff n a).mp ha
  intro i j hij
  have h1 : (a i) % n = (a j) % n := congrArg Fin.val hij
  rw [Nat.mod_eq_of_lt (by have := (hbd i).2; omega),
    Nat.mod_eq_of_lt (by have := (hbd j).2; omega)] at h1
  exact hmono.injective h1

private lemma reg_ofNat_ne_neg {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (i j : Fin m) :
    Fin.ofNat n (a i) ≠ -Fin.ofNat n (a j) := by
  obtain ⟨_, hbd⟩ := (isRegularCirculantGenerators_iff n a).mp ha
  intro heq
  have hi := hbd i; have hj := hbd j
  have hvi : (Fin.ofNat n (a i)).val = a i := by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvj : (Fin.ofNat n (a j)).val = a j := by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hval := congrArg Fin.val (eq_neg_iff_add_eq_zero.mp heq)
  rw [Fin.val_add, Fin.val_zero, hvi, hvj, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma adjMatrix_circulantGraphFin_mulVec_apply {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (u : Fin n → ℝ) (v : Fin n) :
    ((circulantGraphFin n a).adjMatrix ℝ *ᵥ u) v =
      ∑ k : Fin m, (u (v + Fin.ofNat n (a k)) + u (v - Fin.ofNat n (a k))) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hfilter : ∑ w : Fin n, (circulantGraphFin n a).adjMatrix ℝ v w * u w =
      ∑ w ∈ (circulantGraphFin n a).neighborFinset v, u w := by
    simp_rw [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext w; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  rw [hfilter, circulantGraphFin_neighborFinset_eq ha v]
  have hdisj : Disjoint
      (Finset.univ.image (fun k : Fin m ↦ v + Fin.ofNat n (a k)))
      (Finset.univ.image (fun k : Fin m ↦ v - Fin.ofNat n (a k))) := by
    rw [Finset.disjoint_left]; rintro w hw1 hw2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw1 hw2
    obtain ⟨i, rfl⟩ := hw1; obtain ⟨j, hj⟩ := hw2
    exact reg_ofNat_ne_neg ha i j (add_left_cancel (by rw [sub_eq_add_neg] at hj; exact hj.symm))
  rw [Finset.sum_union hdisj,
    Finset.sum_image (fun i _ j _ hij ↦ reg_ofNat_injective ha (add_left_cancel hij)),
    Finset.sum_image (fun i _ j _ hij ↦ reg_ofNat_injective ha
      (by rw [sub_eq_add_neg, sub_eq_add_neg] at hij; exact neg_inj.mp (add_left_cancel hij))),
    ← Finset.sum_add_distrib]

private lemma fin_add_sub_ofNat_cos_sin {n : ℕ} [NeZero n] (j d : ℕ) (v : Fin n) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ)
    let β : ℝ := 2 * Real.pi * (d : ℝ) * (j : ℝ) / (n : ℝ)
    Real.cos (α * ((v + Fin.ofNat n d).val : ℝ)) = Real.cos (α * (v.val : ℝ) + β) ∧
    Real.cos (α * ((v - Fin.ofNat n d).val : ℝ)) = Real.cos (α * (v.val : ℝ) - β) ∧
    Real.sin (α * ((v + Fin.ofNat n d).val : ℝ)) = Real.sin (α * (v.val : ℝ) + β) ∧
    Real.sin (α * ((v - Fin.ofNat n d).val : ℝ)) = Real.sin (α * (v.val : ℝ) - β) := by
  intro α β
  have hn_pos : 0 < n := NeZero.pos n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  obtain ⟨q₁, hq₁⟩ : (n : ℤ) ∣ (((v + Fin.ofNat n d).val : ℤ) - ((v.val : ℤ) + (d : ℤ))) := by
    rw [Fin.val_add, Fin.val_ofNat, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; ring
  obtain ⟨q₂, hq₂⟩ : (n : ℤ) ∣ (((v - Fin.ofNat n d).val : ℤ) - ((v.val : ℤ) - (d : ℤ))) := by
    rw [Fin.val_sub, Fin.val_ofNat, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [Nat.cast_sub (Nat.mod_lt d hn_pos).le, ZMod.natCast_self, zero_sub,
      ZMod.natCast_mod]; ring
  have harg₁ : α * ((v + Fin.ofNat n d).val : ℝ) =
      (α * (v.val : ℝ) + β) + ((j : ℤ) * q₁ : ℤ) * (2 * Real.pi) := by
    have : ((v + Fin.ofNat n d).val : ℝ) = v.val + d + n * q₁ := by
      exact_mod_cast (by linarith : ((v + Fin.ofNat n d).val : ℤ) = v.val + d + n * q₁)
    rw [this]; dsimp [α, β]; push_cast; field_simp [hn_ne]
  have harg₂ : α * ((v - Fin.ofNat n d).val : ℝ) =
      (α * (v.val : ℝ) - β) + ((j : ℤ) * q₂ : ℤ) * (2 * Real.pi) := by
    have : ((v - Fin.ofNat n d).val : ℝ) = v.val - d + n * q₂ := by
      exact_mod_cast (by linarith : ((v - Fin.ofNat n d).val : ℤ) = v.val - d + n * q₂)
    rw [this]; dsimp [α, β]; push_cast; field_simp [hn_ne]
  simp only [harg₁, harg₂, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, and_self]

/-- Every cosine Fourier mode `SimpleGraph.cycleCosVec n j` is an eigenvector of
`(circulantGraphFin n a).adjMatrix ℝ` with eigenvalue `circulantAdjEigenvalue n a j`. -/
theorem adjMatrix_circulantGraphFin_mulVec_cycleCosVec
    {n m : ℕ} [NeZero n] {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) (j : ℕ) :
    (circulantGraphFin n a).adjMatrix ℝ *ᵥ SimpleGraph.cycleCosVec n j =
      circulantAdjEigenvalue n a j • SimpleGraph.cycleCosVec n j := by
  ext v
  rw [adjMatrix_circulantGraphFin_mulVec_apply ha, Pi.smul_apply, smul_eq_mul,
    circulantAdjEigenvalue_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hc_add, hc_sub, -, -⟩ := fin_add_sub_ofNat_cos_sin j (a k) v
  simp only [SimpleGraph.cycleCosVec_apply, ← div_mul_eq_mul_div (2 * Real.pi * (j : ℝ))]
  rw [hc_add, hc_sub, Real.cos_add, Real.cos_sub]; ring

/-- Every sine Fourier mode `SimpleGraph.cycleSinVec n j` is an eigenvector of
`(circulantGraphFin n a).adjMatrix ℝ` with eigenvalue `circulantAdjEigenvalue n a j`. -/
theorem adjMatrix_circulantGraphFin_mulVec_cycleSinVec
    {n m : ℕ} [NeZero n] {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) (j : ℕ) :
    (circulantGraphFin n a).adjMatrix ℝ *ᵥ SimpleGraph.cycleSinVec n j =
      circulantAdjEigenvalue n a j • SimpleGraph.cycleSinVec n j := by
  ext v
  rw [adjMatrix_circulantGraphFin_mulVec_apply ha, Pi.smul_apply, smul_eq_mul,
    circulantAdjEigenvalue_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨-, -, hs_add, hs_sub⟩ := fin_add_sub_ofNat_cos_sin j (a k) v
  simp only [SimpleGraph.cycleSinVec_apply, ← div_mul_eq_mul_div (2 * Real.pi * (j : ℝ))]
  rw [hs_add, hs_sub, Real.sin_add, Real.sin_sub]; ring

/-- Every unnormalized Fourier vector `SimpleGraph.cycleFourierVec n k` is an eigenvector of
`(circulantGraphFin n a).adjMatrix ℝ` with eigenvalue `circulantAdjEigenvalue n a k.val`. -/
theorem adjMatrix_circulantGraphFin_mulVec_cycleFourierVec
    {n m : ℕ} [NeZero n] {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) (k : Fin n) :
    (circulantGraphFin n a).adjMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierVec n k) =
      circulantAdjEigenvalue n a k.val • ⇑(SimpleGraph.cycleFourierVec n k) := by
  by_cases hk : 2 * k.val ≤ n
  · rw [show ⇑(SimpleGraph.cycleFourierVec n k) = SimpleGraph.cycleCosVec n k.val from
      funext fun _ ↦ by simp [hk]]
    exact adjMatrix_circulantGraphFin_mulVec_cycleCosVec ha k.val
  · rw [show ⇑(SimpleGraph.cycleFourierVec n k) = SimpleGraph.cycleSinVec n (n - k.val) from
      funext fun _ ↦ by simp [hk],
      adjMatrix_circulantGraphFin_mulVec_cycleSinVec ha (n - k.val),
      circulantAdjEigenvalue_sub (NeZero.ne n) a k.isLt.le]

/-- Every basis vector `SimpleGraph.cycleFourierBasis n k` is an eigenvector of
`(circulantGraphFin n a).adjMatrix ℝ` with eigenvalue `circulantAdjEigenvalue n a k.val`. -/
theorem adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis
    {n m : ℕ} [NeZero n] {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) (k : Fin n) :
    (circulantGraphFin n a).adjMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierBasis n k) =
      circulantAdjEigenvalue n a k.val • ⇑(SimpleGraph.cycleFourierBasis n k) := by
  rw [SimpleGraph.cycleFourierBasis_apply]
  change (circulantGraphFin n a).adjMatrix ℝ *ᵥ (_ • ⇑(SimpleGraph.cycleFourierVec n k)) =
    circulantAdjEigenvalue n a k.val • (_ • ⇑(SimpleGraph.cycleFourierVec n k))
  rw [Matrix.mulVec_smul, adjMatrix_circulantGraphFin_mulVec_cycleFourierVec ha k, smul_comm]

/-- `SimpleGraph.cycleFourierBasis n` is an orthonormal eigenbasis of `circulantGraphFin n a`. -/
theorem isAdjEigenbasis_cycleFourierBasis
    {n m : ℕ} [NeZero n] {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) :
    IsAdjEigenbasis ℝ (circulantGraphFin n a) (SimpleGraph.cycleFourierBasis n) :=
  (isAdjEigenbasis_iff ℝ _ _).mpr fun k ↦ ⟨circulantAdjEigenvalue n a k.val,
    adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis ha k⟩

private lemma mulVec_linear_comb {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (α β μ : ℝ) (u v : EuclideanSpace ℝ V)
    (hu : M *ᵥ ⇑u = μ • ⇑u) (hv : M *ᵥ ⇑v = μ • ⇑v) :
    M *ᵥ ⇑(α • u + β • v) = μ • ⇑(α • u + β • v) := by
  change M *ᵥ (α • ⇑u + β • ⇑v) = μ • (α • ⇑u + β • ⇑v)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- For odd `n`, every basis vector `rotatedFourierBasis n θ k` is an eigenvector of
`(circulantGraphFin n a).adjMatrix ℝ` with eigenvalue `circulantAdjEigenvalue n a k.val`. -/
theorem adjMatrix_circulantGraphFin_mulVec_rotatedFourierBasis
    {n m : ℕ} [NeZero n] (hodd : Odd n) {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (θ : Fin ((n - 1) / 2) → ℝ) (k : Fin n) :
    (circulantGraphFin n a).adjMatrix ℝ *ᵥ ⇑(rotatedFourierBasis n θ k) =
      circulantAdjEigenvalue n a k.val • ⇑(rotatedFourierBasis n θ k) := by
  have hk_lt := k.isLt; have hn_pos : 0 < n := NeZero.pos n
  by_cases hk0 : k.val = 0
  · have hkeq : k = ⟨0, hn_pos⟩ := Fin.ext hk0
    subst hkeq
    rw [rotatedFourierBasis_apply_zero hn_pos θ]
    exact adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis ha ⟨0, hn_pos⟩
  · by_cases hkhalf : k.val ≤ (n - 1) / 2
    · have hrot := rotatedFourierBasis_apply_cos (Nat.pos_of_ne_zero hk0) hkhalf θ
      dsimp only at hrot; rw [show k = ⟨k.val, hk_lt⟩ from rfl, hrot]
      have h1 := adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis ha ⟨k.val, hk_lt⟩
      have h2 := adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis ha ⟨n - k.val, by omega⟩
      rw [circulantAdjEigenvalue_sub (NeZero.ne n) a hk_lt.le] at h2
      exact mulVec_linear_comb _ _ _ _ _ _ h1 h2
    · obtain ⟨t, ht⟩ := hodd
      let r : ℕ := n - k.val
      have hrot := rotatedFourierBasis_apply_sin (k := r) (by omega) (by omega) (by omega) θ
      dsimp only at hrot
      have hk_nr : k.val = n - r := by dsimp [r]; omega
      rw [hk_nr, show k = ⟨n - r, by omega⟩ from Fin.ext hk_nr, hrot]
      have h1 := adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis ha ⟨r, by omega⟩
      have h2 := adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis ha ⟨n - r, by omega⟩
      rw [(circulantAdjEigenvalue_sub (NeZero.ne n) a (by omega)).symm] at h1
      exact mulVec_linear_comb _ _ _ _ _ _ h1 h2

/-- For odd `n`, `rotatedFourierBasis n θ` is an orthonormal eigenbasis of
`circulantGraphFin n a`. -/
theorem isAdjEigenbasis_rotatedFourierBasis
    {n m : ℕ} [NeZero n] (hodd : Odd n) {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (θ : Fin ((n - 1) / 2) → ℝ) :
    IsAdjEigenbasis ℝ (circulantGraphFin n a) (rotatedFourierBasis n θ) :=
  (isAdjEigenbasis_iff ℝ _ _).mpr fun k ↦ ⟨circulantAdjEigenvalue n a k.val,
    adjMatrix_circulantGraphFin_mulVec_rotatedFourierBasis hodd ha θ k⟩

private lemma eigenspace_eq_span_of_onb {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (heig : ∀ i : ι, G.adjMatrix ℝ *ᵥ ⇑(b i) = μ i • ⇑(b i)) (θ : ℝ) :
    G.adjEuclideanEigenspace θ =
      Submodule.span ℝ {x : EuclideanSpace ℝ V | ∃ i : ι, μ i = θ ∧ b i = x} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hAx : Matrix.toEuclideanLin (G.adjMatrix ℝ) x = θ • x := by
      ext v; simpa [Matrix.toLpLin_apply] using
        congrFun ((G.mem_adjEuclideanEigenspace_iff θ x).mp hx) v
    have hcoeff : ∀ i : ι, μ i ≠ θ → b.repr x i = 0 := fun i hne ↦ by
      have h1 : inner ℝ (b i) (Matrix.toEuclideanLin (G.adjMatrix ℝ) x) = μ i * b.repr x i := by
        rw [b.repr_apply_apply]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
        rw [dotProduct_comm, ← (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, heig i,
          dotProduct_smul, smul_eq_mul, mul_comm (μ i), dotProduct_comm]
      have h2 : θ * b.repr x i = μ i * b.repr x i := by
        rw [← h1, hAx, inner_smul_right, b.repr_apply_apply]
      exact by_contra fun h0 ↦ hne (mul_right_cancel₀ h0 h2.symm)
    rw [← b.sum_repr' x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : μ i = θ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [← b.repr_apply_apply, hcoeff i hi, zero_smul]; exact Submodule.zero_mem _
  · rintro x ⟨i, hi, rfl⟩; exact (G.mem_adjEuclideanEigenspace_iff θ (b i)).mpr (hi ▸ heig i)

/-- Exact span characterization of the Euclidean `θ`-eigenspace of `circulantGraphFin n a` in
terms of `SimpleGraph.cycleFourierBasis n`. -/
theorem adjEuclideanEigenspace_circulantGraphFin_eq_span
    {n m : ℕ} [NeZero n] {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) (θ : ℝ) :
    (circulantGraphFin n a).adjEuclideanEigenspace θ =
      Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) |
        ∃ k : Fin n, circulantAdjEigenvalue n a k.val = θ ∧
          SimpleGraph.cycleFourierBasis n k = x} :=
  eigenspace_eq_span_of_onb (circulantGraphFin n a) (SimpleGraph.cycleFourierBasis n)
    (fun k ↦ circulantAdjEigenvalue n a k.val)
    (adjMatrix_circulantGraphFin_mulVec_cycleFourierBasis ha) θ

/-- Exact dimension formula for the Euclidean `θ`-eigenspace of `circulantGraphFin n a`. -/
theorem finrank_adjEuclideanEigenspace_circulantGraphFin
    {n m : ℕ} [NeZero n] {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) (θ : ℝ) :
    Module.finrank ℝ ((circulantGraphFin n a).adjEuclideanEigenspace θ) =
      #(Finset.univ.filter fun k : Fin n ↦ circulantAdjEigenvalue n a k.val = θ) := by
  classical
  rw [adjEuclideanEigenspace_circulantGraphFin_eq_span ha θ]
  let v : {k : Fin n // circulantAdjEigenvalue n a k.val = θ} → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ SimpleGraph.cycleFourierBasis n s.1
  have hv_ortho : Orthonormal ℝ v :=
    (SimpleGraph.cycleFourierBasis n).orthonormal.comp (f := Subtype.val) Subtype.coe_injective
  rw [show {x : EuclideanSpace ℝ (Fin n) | ∃ k : Fin n,
        circulantAdjEigenvalue n a k.val = θ ∧ SimpleGraph.cycleFourierBasis n k = x} =
      Set.range v from Set.ext fun x ↦ by simp [v],
    finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_subtype]

/-- When `gcd(n, a_1, ..., a_m) = 1`, the top adjacency eigenvalue `2 * m` of
`circulantGraphFin n a` has multiplicity `1`. -/
theorem finrank_adjEuclideanEigenspace_top_eq_one_of_gcd_eq_one
    {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a)
    (hgcd : Nat.gcd n (Finset.univ.gcd a) = 1) :
    Module.finrank ℝ ((circulantGraphFin n a).adjEuclideanEigenspace (2 * (m : ℝ))) = 1 := by
  rw [finrank_adjEuclideanEigenspace_circulantGraphFin ha]
  have hfilt : (Finset.univ.filter fun k : Fin n ↦
      circulantAdjEigenvalue n a k.val = 2 * (m : ℝ)) = {⟨0, NeZero.pos n⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun hk ↦ by subst hk; simp⟩
    rw [circulantAdjEigenvalue_def] at hk
    have hsum_eq :
        ∑ r : Fin m, 2 * Real.cos (2 * Real.pi * (a r : ℝ) * (k.val : ℝ) / (n : ℝ)) =
          ∑ _r : Fin m, (2 : ℝ) := by
      simpa [mul_comm] using hk
    have hcos_all := (Finset.sum_eq_sum_iff_of_le fun r _ ↦ by
      linarith [Real.cos_le_one (2 * Real.pi * (a r : ℝ) * (k.val : ℝ) / (n : ℝ))]).mp hsum_eq
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hpi_ne : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hdvd_all : ∀ r ∈ Finset.univ, n ∣ a r * k.val := fun r _ ↦ by
      have hcos1 : Real.cos (2 * Real.pi * (a r : ℝ) * (k.val : ℝ) / (n : ℝ)) = 1 := by
        linarith [hcos_all r (Finset.mem_univ r)]
      obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).mp hcos1
      have hreal : (a r : ℝ) * (k.val : ℝ) = (n : ℝ) * (z : ℝ) := by
        have hz' := congrArg (· * (n : ℝ)) hz
        rw [div_mul_cancel₀ _ hn_ne] at hz'
        exact mul_left_cancel₀ hpi_ne (by linarith)
      have hint : (a r : ℤ) * (k.val : ℤ) = (n : ℤ) * z := by exact_mod_cast hreal
      exact Int.natCast_dvd_natCast.mp ⟨z, by push_cast; exact hint⟩
    have hdvd_gcd : n ∣ (Finset.univ.gcd a) * k.val := by
      have h := Finset.dvd_gcd hdvd_all
      rw [Finset.gcd_mul_right] at h
      simpa using h
    have hdvd_k : n ∣ k.val :=
      (Nat.coprime_iff_gcd_eq_one.mpr hgcd).dvd_of_dvd_mul_left hdvd_gcd
    exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hdvd_k k.isLt)
  rw [hfilt, Finset.card_singleton]

/-- For a connected regular circulant graph `circulantGraphFin n a`, the top
adjacency eigenvalue `2 * m` has multiplicity `1`. -/
theorem finrank_adjEuclideanEigenspace_top_eq_one_of_connected
    {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a)
    (hconn : (circulantGraphFin n a).Connected) :
    Module.finrank ℝ ((circulantGraphFin n a).adjEuclideanEigenspace (2 * (m : ℝ))) = 1 :=
  finrank_adjEuclideanEigenspace_top_eq_one_of_gcd_eq_one ha
    ((connected_circulantGraphFin_iff n a).mp hconn)

/-- Every eigenvalue `λ_j` of `circulantGraphFin n a` with `j ≠ 0` and `2 * j ≠ n` has
multiplicity at least `2` (since `λ_{n - j} = λ_j`). -/
theorem two_le_finrank_adjEuclideanEigenspace_of_ne
    {n m : ℕ} [NeZero n] {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a)
    {j : Fin n} (hj0 : j.val ≠ 0) (hj_half : 2 * j.val ≠ n) :
    2 ≤ Module.finrank ℝ ((circulantGraphFin n a).adjEuclideanEigenspace
      (circulantAdjEigenvalue n a j.val)) := by
  rw [finrank_adjEuclideanEigenspace_circulantGraphFin ha]
  let j' : Fin n := ⟨n - j.val, by omega⟩
  have hne : j ≠ j' := fun h ↦
    hj_half (by have := congrArg Fin.val h; dsimp [j'] at this; omega)
  have hsub : ({j, j'} : Finset (Fin n)) ⊆
      Finset.univ.filter fun k : Fin n ↦
        circulantAdjEigenvalue n a k.val = circulantAdjEigenvalue n a j.val := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk with rfl | rfl
    · rfl
    · exact circulantAdjEigenvalue_sub (NeZero.ne n) a j.isLt.le
  calc
    2 = ({j, j'} : Finset (Fin n)).card := (Finset.card_pair hne).symm
    _ ≤ #(Finset.univ.filter fun k : Fin n ↦
          circulantAdjEigenvalue n a k.val = circulantAdjEigenvalue n a j.val) :=
        Finset.card_le_card hsub

end CirculantEigenvalues

/-! ### 2. Cyclotomic Multiplicity Classification for 4-Regular Prime-Order Circulants -/

section CyclotomicMultiplicity

private lemma reg_gen_two_unpack {n a₁ a₂ : ℕ}
    (ha : IsRegularCirculantGenerators n ![a₁, a₂]) :
    1 ≤ a₁ ∧ a₁ < a₂ ∧ 2 * a₂ < n := by
  obtain ⟨hmono, hbd⟩ := (isRegularCirculantGenerators_iff n ![a₁, a₂]).mp ha
  exact ⟨(hbd 0).1, hmono (by decide : (0 : Fin 2) < 1), (hbd 1).2⟩

private lemma int_dvd_sub_eq_zero {n j k : ℕ} (hj : j < n) (hk : k < n)
    (h : (n : ℤ) ∣ (j : ℤ) - (k : ℤ)) : j = k := by
  obtain ⟨q, hq⟩ := h
  have : q = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  subst this; omega

private lemma int_dvd_add_eq_sub {n j k : ℕ} (hj0 : 0 < j) (hj : j < n) (hk : k < n)
    (h : (n : ℤ) ∣ (j : ℤ) + (k : ℤ)) : k = n - j := by
  obtain ⟨q, hq⟩ := h
  have : q = 1 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  subst this; omega

private lemma two_mul_cos_eq_root_sum (n r : ℕ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    ((2 * Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
      ω ^ (r : ℤ) + ω ^ (-(r : ℤ)) := by
  intro ω
  set x : ℝ := 2 * Real.pi * (r : ℝ) / (n : ℝ)
  have hωp : ω ^ (r : ℤ) = Complex.exp ((x : ℂ) * Complex.I) := by
    rw [zpow_natCast, show ω = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) from rfl,
      ← Complex.exp_nat_mul]; congr 1; dsimp [x]; push_cast; ring
  have hωn : ω ^ (-(r : ℤ)) = Complex.exp ((-x : ℝ) * Complex.I) := by
    rw [zpow_neg, zpow_natCast,
      show ω = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) from rfl,
      ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; dsimp [x]; push_cast; ring
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, hωp, hωn,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg]; ring

private lemma zpow_root_eq_pow_zmod_val {n : ℕ} [NeZero n] {ω : ℂ} (hω : ω ^ n = 1) (z : ℤ) :
    ω ^ z = ω ^ ((z : ZMod n).val) := by
  obtain ⟨q, hq⟩ : (n : ℤ) ∣ z - ((z : ZMod n).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
  have hz_eq : z = ((z : ZMod n).val : ℤ) + (n : ℤ) * q := by linarith
  have hω_ne : ω ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, zero_pow (NeZero.ne n)] at hω; exact hω)
  conv_lhs => rw [hz_eq]
  rw [zpow_add₀ hω_ne, zpow_natCast, zpow_mul, zpow_natCast, hω, one_zpow, mul_one]

private lemma zmod_fin_cast_eq_iff {n : ℕ} [NeZero n] (a : ZMod n) (i : Fin n) :
    (i.val : ZMod n) = a ↔ i = ⟨a.val, ZMod.val_lt a⟩ :=
  ⟨fun h ↦ Fin.ext (by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt] at hv),
    fun h ↦ by subst h; exact ZMod.natCast_zmod_val a⟩

private lemma sum_count_mul_eq_multiset_sum {n : ℕ} [NeZero n] (M : Multiset (ZMod n))
    (g : ZMod n → ℂ) :
    ∑ i : Fin n, ((M.count (i.val : ZMod n) : ℤ) : ℂ) * g (i.val : ZMod n) = (M.map g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
      Int.cast_add, add_mul, Finset.sum_add_distrib, ih, zmod_fin_cast_eq_iff a]
    simp [add_comm]

private lemma sum_count_eq_card {n : ℕ} [NeZero n] (M : Multiset (ZMod n)) :
    ∑ i : Fin n, (M.count (i.val : ZMod n) : ℤ) = (M.card : ℤ) := by
  have h := sum_count_mul_eq_multiset_sum M (fun _ ↦ (1 : ℂ))
  simp only [mul_one, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h
  exact Int.cast_injective (α := ℂ) (by simpa using h)

private lemma fourRegEigenvalue_cast_eq_multiset_sum {n a₁ a₂ j : ℕ} [NeZero n] :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    let x₁ : ZMod n := (a₁ : ZMod n) * (j : ZMod n)
    let x₂ : ZMod n := (a₂ : ZMod n) * (j : ZMod n)
    ((({x₁, -x₁, x₂, -x₂} : Multiset (ZMod n)).map fun z : ZMod n ↦ ω ^ z.val).sum) =
      (circulantAdjEigenvalue n ![a₁, a₂] j : ℂ) := by
  intro ω x₁ x₂
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hr (t : ℕ) : ((2 * Real.cos (2 * Real.pi * (t : ℝ) * (j : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
      ω ^ ((t : ZMod n) * (j : ZMod n)).val + ω ^ (-((t : ZMod n) * (j : ZMod n))).val := by
    rw [mul_assoc (2 * Real.pi) (t : ℝ) (j : ℝ), ← Nat.cast_mul, two_mul_cos_eq_root_sum n,
      zpow_root_eq_pow_zmod_val hω.pow_eq_one, zpow_root_eq_pow_zmod_val hω.pow_eq_one]; simp
  rw [circulantAdjEigenvalue_two, Complex.ofReal_add, hr a₁, hr a₂]; simp [x₁, x₂, add_assoc]

private lemma zmod_multiset_eq_of_fourReg_eq {n a₁ a₂ j k : ℕ} (hn : n.Prime)
    (heq : circulantAdjEigenvalue n ![a₁, a₂] j = circulantAdjEigenvalue n ![a₁, a₂] k) :
    let x₁ : ZMod n := (a₁ : ZMod n) * (j : ZMod n)
    let x₂ : ZMod n := (a₂ : ZMod n) * (j : ZMod n)
    let y₁ : ZMod n := (a₁ : ZMod n) * (k : ZMod n)
    let y₂ : ZMod n := (a₂ : ZMod n) * (k : ZMod n)
    ({x₁, -x₁, x₂, -x₂} : Multiset (ZMod n)) = {y₁, -y₁, y₂, -y₂} := by
  intro x₁ x₂ y₁ y₂
  have hnz : NeZero n := ⟨hn.ne_zero⟩
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn.ne_zero
  let J : Multiset (ZMod n) := {x₁, -x₁, x₂, -x₂}
  let K : Multiset (ZMod n) := {y₁, -y₁, y₂, -y₂}
  let α : Fin n → ℤ := fun i ↦ (J.count (i.val : ZMod n) : ℤ) - (K.count (i.val : ZMod n) : ℤ)
  have hsum_zero : ∑ i : Fin n, (α i : ℂ) * ω ^ i.val = 0 := by
    rw [show (∑ i : Fin n, (α i : ℂ) * ω ^ i.val) =
        (∑ i : Fin n, ((J.count (i.val : ZMod n) : ℤ) : ℂ) * ω ^ (i.val : ZMod n).val) -
          (∑ i : Fin n, ((K.count (i.val : ZMod n) : ℤ) : ℂ) * ω ^ (i.val : ZMod n).val) by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]; dsimp [α]; push_cast; ring,
      sum_count_mul_eq_multiset_sum J (fun z ↦ ω ^ z.val),
      sum_count_mul_eq_multiset_sum K (fun z ↦ ω ^ z.val),
      fourRegEigenvalue_cast_eq_multiset_sum,
      fourRegEigenvalue_cast_eq_multiset_sum, heq, sub_self]
  have hall_eq := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hn hω α).mp hsum_zero
  let i0 : Fin n := ⟨0, hn.pos⟩
  have hsum_alpha : (n : ℤ) * α i0 = 0 := by
    have hconst : ∀ i : Fin n, α i = α i0 := fun i ↦ hall_eq i i0
    rw [← show ∑ i : Fin n, α i = (n : ℤ) * α i0 by simp [hconst],
      show ∑ i : Fin n, α i = (∑ i : Fin n, (J.count (i.val : ZMod n) : ℤ)) -
        (∑ i : Fin n, (K.count (i.val : ZMod n) : ℤ)) by rw [Finset.sum_sub_distrib],
      sum_count_eq_card J, sum_count_eq_card K]; dsimp [J, K]; simp
  have hc0 : α i0 = 0 :=
    (mul_eq_zero.mp hsum_alpha).resolve_left (Int.natCast_ne_zero.mpr hn.ne_zero)
  refine Multiset.ext.mpr fun z ↦ ?_
  have hz := (hall_eq ⟨z.val, ZMod.val_lt z⟩ i0).trans hc0
  dsimp only [α, J, K] at hz; rw [ZMod.natCast_zmod_val z] at hz
  exact Int.ofNat.inj (sub_eq_zero.mp hz)

private lemma zmod_multiset_classification {n a₁ a₂ : ℕ}
    (hn : n.Prime) (ha : IsRegularCirculantGenerators n ![a₁, a₂]) (j k : ZMod n)
    (hJK : ({(a₁ : ZMod n) * j, -((a₁ : ZMod n) * j),
        (a₂ : ZMod n) * j, -((a₂ : ZMod n) * j)} : Multiset (ZMod n)) =
      {(a₁ : ZMod n) * k, -((a₁ : ZMod n) * k),
        (a₂ : ZMod n) * k, -((a₂ : ZMod n) * k)}) :
    j = k ∨ j = -k ∨ ((a₁ : ZMod n) ^ 2 + (a₂ : ZMod n) ^ 2 = 0 ∧ j ^ 2 + k ^ 2 = 0) := by
  have : Fact n.Prime := ⟨hn⟩
  obtain ⟨ha1, ha12, ha2n⟩ := reg_gen_two_unpack ha
  have hnz_nat : ∀ t, 1 ≤ t → t < n → (t : ZMod n) ≠ 0 := fun t ht1 htn ↦ by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h ↦ absurd (Nat.le_of_dvd ht1 h) (by omega)
  have ha1_ne := hnz_nat a₁ ha1 (by omega)
  have ha2_ne := hnz_nat a₂ (by omega) (by omega)
  have ha1_add_a2_ne : (a₁ : ZMod n) + (a₂ : ZMod n) ≠ 0 := by
    rw [← Nat.cast_add]; exact hnz_nat (a₁ + a₂) (by omega) (by omega)
  have ha1_sub_a2_ne : (a₁ : ZMod n) - (a₂ : ZMod n) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← Nat.cast_sub ha12.le]
    exact hnz_nat (a₂ - a₁) (by omega) (by omega)
  by_cases hj0 : j = 0
  · subst hj0; simp only [mul_zero, neg_zero] at hJK
    have hmem : (a₁ : ZMod n) * k ∈ ({0, 0, 0, 0} : Multiset (ZMod n)) := by rw [hJK]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton, or_self] at hmem
    exact Or.inl ((mul_eq_zero.mp hmem).resolve_left ha1_ne).symm
  · by_cases hk0 : k = 0
    · subst hk0; simp only [mul_zero, neg_zero] at hJK
      have hmem : (a₁ : ZMod n) * j ∈ ({0, 0, 0, 0} : Multiset (ZMod n)) := by rw [← hJK]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton, or_self] at hmem
      exact Or.inl ((mul_eq_zero.mp hmem).resolve_left ha1_ne)
    · by_cases hjk : j = k
      · exact Or.inl hjk
      · by_cases hjnegk : j = -k
        · exact Or.inr (Or.inl hjnegk)
        · have hx_elim : ∀ {a b : ZMod n}, a ≠ 0 →
              a * j ∈ ({(a₁ : ZMod n) * k, -((a₁ : ZMod n) * k),
                (a₂ : ZMod n) * k, -((a₂ : ZMod n) * k)} : Multiset (ZMod n)) →
              (a = a₁ ∧ b = a₂ ∨ a = a₂ ∧ b = a₁) →
              a * j = b * k ∨ a * j = -(b * k) := fun {a b} ha0 hmem hab ↦ by
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
              Multiset.mem_singleton] at hmem
            have hcontra : a * j = a * k ∨ a * j = -(a * k) → False := fun h ↦
              h.elim (fun heq ↦ hjk (mul_left_cancel₀ ha0 heq))
                fun heq ↦ hjnegk (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
                  (by linear_combination heq : a * (j + k) = 0)).resolve_left ha0))
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hmem with h | h | h | h <;>
              (try exact Or.inl h) <;> (try exact Or.inr h) <;>
              (try exact absurd (Or.inl h) hcontra) <;> exact absurd (Or.inr h) hcontra
          have hx1 := hx_elim (b := a₂) ha1_ne (by rw [← hJK]; simp) (Or.inl ⟨rfl, rfl⟩)
          have hx2 := hx_elim (b := a₁) ha2_ne (by rw [← hJK]; simp) (Or.inr ⟨rfl, rfl⟩)
          right; right
          rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
          · exact absurd (sub_eq_zero.mp (Or.resolve_left (mul_eq_zero.mp (by
              linear_combination h1 + h2 : ((a₁ : ZMod n) + (a₂ : ZMod n)) * (j - k) = 0))
              ha1_add_a2_ne)) hjk
          · exact ⟨Or.resolve_right (mul_eq_zero.mp (by
                linear_combination -(a₂ : ZMod n) * h1 + (a₁ : ZMod n) * h2 :
                  ((a₁ : ZMod n) ^ 2 + (a₂ : ZMod n) ^ 2) * k = 0)) hk0,
              Or.resolve_left (mul_eq_zero.mp (by linear_combination j * h1 + k * h2 :
                (a₁ : ZMod n) * (j ^ 2 + k ^ 2) = 0)) ha1_ne⟩
          · exact ⟨Or.resolve_right (mul_eq_zero.mp (by
                linear_combination (a₂ : ZMod n) * h1 - (a₁ : ZMod n) * h2 :
                  ((a₁ : ZMod n) ^ 2 + (a₂ : ZMod n) ^ 2) * k = 0)) hk0,
              Or.resolve_left (mul_eq_zero.mp (by linear_combination j * h1 - k * h2 :
                (a₁ : ZMod n) * (j ^ 2 + k ^ 2) = 0)) ha1_ne⟩
          · exact absurd (sub_eq_zero.mp (Or.resolve_left (mul_eq_zero.mp (by
              linear_combination h1 - h2 : ((a₁ : ZMod n) - (a₂ : ZMod n)) * (j - k) = 0))
              ha1_sub_a2_ne)) hjk

/-- Sharp characterization of spectral collisions in prime-order `4`-regular circulant graphs: for
`n` prime and `1 ≤ a₁ < a₂ < n / 2`, two eigenvalues `λ_j` and `λ_k` of `C_n(a₁, a₂)` coincide
if and only if `n ∣ j - k`, `n ∣ j + k`, or both `n ∣ a₁ ^ 2 + a₂ ^ 2` and `n ∣ j ^ 2 + k ^ 2`.
-/
theorem fourRegEigenvalue_eq_iff_of_prime {n a₁ a₂ j k : ℕ}
    (hn : n.Prime) (ha : IsRegularCirculantGenerators n ![a₁, a₂]) :
    circulantAdjEigenvalue n ![a₁, a₂] j = circulantAdjEigenvalue n ![a₁, a₂] k ↔
      ((n : ℤ) ∣ (j : ℤ) - (k : ℤ)) ∨
      ((n : ℤ) ∣ (j : ℤ) + (k : ℤ)) ∨
      (n ∣ a₁ ^ 2 + a₂ ^ 2 ∧ n ∣ j ^ 2 + k ^ 2) := by
  have : Fact n.Prime := ⟨hn⟩
  constructor
  · intro heq
    rcases zmod_multiset_classification hn ha (j : ZMod n) (k : ZMod n)
        (zmod_multiset_eq_of_fourReg_eq hn heq) with hsub | hadd | ⟨ha_sq, hj_sq⟩
    · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
        (by push_cast; exact sub_eq_zero.mpr hsub))
    · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
        (by push_cast; exact add_eq_zero_iff_eq_neg.mpr hadd)))
    · exact Or.inr (Or.inr ⟨(ZMod.natCast_eq_zero_iff _ n).mp (by push_cast; exact ha_sq),
        (ZMod.natCast_eq_zero_iff _ n).mp (by push_cast; exact hj_sq)⟩)
  · rintro (hsub | hadd | ⟨ha_dvd, hjk_dvd⟩)
    · exact circulantAdjEigenvalue_eq_of_dvd_sub_or_add hn.ne_zero ![a₁, a₂] (Or.inl hsub)
    · exact circulantAdjEigenvalue_eq_of_dvd_sub_or_add hn.ne_zero ![a₁, a₂] (Or.inr hadd)
    · have hsq_neg : ∀ x y : ℕ, n ∣ x ^ 2 + y ^ 2 →
          (x : ZMod n) ^ 2 = -((y : ZMod n) ^ 2) := fun x y hxy ↦ eq_neg_of_add_eq_zero_left
        (by have h0 := (ZMod.natCast_eq_zero_iff _ n).mpr hxy; push_cast at h0; exact h0)
      have ha_sq := hsq_neg a₁ a₂ ha_dvd
      have hjk_sq := hsq_neg j k hjk_dvd
      have hsq1 : ((a₁ : ZMod n) * j) ^ 2 = ((a₂ : ZMod n) * k) ^ 2 := by
        rw [mul_pow, mul_pow, ha_sq, hjk_sq, neg_mul_neg]
      have hsq2 : ((a₂ : ZMod n) * j) ^ 2 = ((a₁ : ZMod n) * k) ^ 2 := by
        rw [mul_pow, mul_pow, hjk_sq, show (a₂ : ZMod n) ^ 2 = -((a₁ : ZMod n) ^ 2) by
          rw [ha_sq, neg_neg], neg_mul_neg]
      have hcos_eq : ∀ u v : ℕ, (u : ZMod n) = (v : ZMod n) ∨ (u : ZMod n) = -(v : ZMod n) →
          Real.cos (2 * Real.pi * (u : ℝ) / (n : ℝ)) =
            Real.cos (2 * Real.pi * (v : ℝ) / (n : ℝ)) := fun u v huv ↦ by
        have hdvd : (n : ℤ) ∣ (u : ℤ) - v ∨ (n : ℤ) ∣ (u : ℤ) + v := huv.imp
          (fun h ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
            (by push_cast; exact sub_eq_zero.mpr h))
          (fun h ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
            (by push_cast; exact add_eq_zero_iff_eq_neg.mpr h))
        have hc := circulantAdjEigenvalue_eq_of_dvd_sub_or_add hn.ne_zero ![1] hdvd
        simp only [circulantAdjEigenvalue_def, Fin.sum_univ_one, Fin.isValue,
          Matrix.cons_val_zero, Nat.cast_one, mul_one] at hc
        linarith
      have h1 := hcos_eq (a₁ * j) (a₂ * k)
        (by simpa [Nat.cast_mul] using sq_eq_sq_iff_eq_or_eq_neg.mp hsq1)
      have h2 := hcos_eq (a₂ * j) (a₁ * k)
        (by simpa [Nat.cast_mul] using sq_eq_sq_iff_eq_or_eq_neg.mp hsq2)
      have hmul (x y : ℕ) : 2 * Real.pi * (x : ℝ) * (y : ℝ) / (n : ℝ) =
          2 * Real.pi * ((x * y : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring
      simp only [circulantAdjEigenvalue_two]
      rw [hmul a₁ j, hmul a₂ j, hmul a₁ k, hmul a₂ k, h1, h2]; ring

private lemma finrank_fourReg_of_not_dvd {n a₁ a₂ : ℕ} [NeZero n]
    (hn : n.Prime) (ha : IsRegularCirculantGenerators n ![a₁, a₂])
    (hndvd : ¬ n ∣ a₁ ^ 2 + a₂ ^ 2) (j : Fin n) :
    Module.finrank ℝ ((circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace
      (circulantAdjEigenvalue n ![a₁, a₂] j.val)) = if j.val = 0 then 1 else 2 := by
  obtain ⟨ha1, ha12, ha2n⟩ := reg_gen_two_unpack ha
  have hodd : Odd n := hn.odd_of_ne_two (by omega)
  rw [finrank_adjEuclideanEigenspace_circulantGraphFin ha]
  split_ifs with hj0
  · have hfilt : (Finset.univ.filter fun k : Fin n ↦
        circulantAdjEigenvalue n ![a₁, a₂] k.val =
          circulantAdjEigenvalue n ![a₁, a₂] j.val) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        fourRegEigenvalue_eq_iff_of_prime hn ha, hndvd, false_and, or_false, hj0,
        Nat.cast_zero, sub_zero, add_zero, or_self]
      exact ⟨fun h ↦ Fin.ext (by
          rw [hj0]; exact int_dvd_sub_eq_zero k.isLt hn.pos (by simpa using h)),
        fun h ↦ by subst h; exact ⟨0, by simp [hj0]⟩⟩
    rw [hfilt, Finset.card_singleton]
  · let j' : Fin n := ⟨n - j.val, by omega⟩
    have hne : j ≠ j' := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp [j'] at hval; obtain ⟨t, ht⟩ := hodd; omega
    have hfilt : (Finset.univ.filter fun k : Fin n ↦
        circulantAdjEigenvalue n ![a₁, a₂] k.val =
          circulantAdjEigenvalue n ![a₁, a₂] j.val) = {j, j'} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, fourRegEigenvalue_eq_iff_of_prime hn ha, hndvd, false_and, or_false]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (Fin.ext (int_dvd_sub_eq_zero k.isLt j.isLt h1)))
          (fun h2 ↦ Or.inr (Fin.ext (int_dvd_add_eq_sub (Nat.pos_of_ne_zero hj0)
            j.isLt k.isLt (by rw [add_comm]; exact h2)))),
        fun h ↦ h.elim (fun h1 ↦ by subst h1; exact Or.inl ⟨0, by simp⟩)
          (fun h2 ↦ by subst h2; exact Or.inr ⟨1, by dsimp [j']; omega⟩)⟩
    rw [hfilt, Finset.card_pair hne]

/-- Multiplicity bound when `n ∤ a₁ ^ 2 + a₂ ^ 2`: for `n` prime and `1 ≤ a₁ < a₂ < n / 2`, the
eigenvalue `4` of `circulantGraphFin n ![a₁, a₂]` has multiplicity `1`, every other eigenvalue in
the spectrum has multiplicity `2`, and all eigenspaces have dimension at most `2`. -/
theorem prop_spec_multiplicity_not_dvd {n a₁ a₂ : ℕ} [NeZero n]
    (hn : n.Prime) (ha : IsRegularCirculantGenerators n ![a₁, a₂])
    (hndvd : ¬ n ∣ a₁ ^ 2 + a₂ ^ 2) :
    Module.finrank ℝ ((circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace 4) = 1 ∧
      (∀ θ ∈ ((circulantGraphFin n ![a₁, a₂]).adjMatrix ℝ).charpoly.roots, θ ≠ 4 →
        Module.finrank ℝ ((circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace θ) = 2) ∧
      (∀ θ : ℝ,
        Module.finrank ℝ ((circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace θ) ≤ 2) := by
  refine ⟨?_, fun θ hroot hne4 ↦ ?_, fun θ ↦ ?_⟩
  · rw [show (4 : ℝ) = circulantAdjEigenvalue n ![a₁, a₂] (⟨0, hn.pos⟩ : Fin n).val by
      norm_num]
    simpa using finrank_fourReg_of_not_dvd hn ha hndvd ⟨0, hn.pos⟩
  · have hpos :
        0 < Module.finrank ℝ ((circulantGraphFin n ![a₁, a₂]).adjEuclideanEigenspace θ) := by
      rw [SimpleGraph.finrank_adjEuclideanEigenspace_eq_count_roots]
      exact Multiset.count_pos.mpr hroot
    rw [finrank_adjEuclideanEigenspace_circulantGraphFin ha, Finset.card_pos] at hpos
    obtain ⟨j, hj⟩ := hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; subst hj
    have hj0 : j.val ≠ 0 := fun h0 ↦ hne4 (by rw [h0, circulantAdjEigenvalue_zero]; norm_num)
    simpa [hj0] using finrank_fourReg_of_not_dvd hn ha hndvd j
  · by_cases hmem : ∃ j : Fin n, circulantAdjEigenvalue n ![a₁, a₂] j.val = θ
    · obtain ⟨j, rfl⟩ := hmem
      rw [finrank_fourReg_of_not_dvd hn ha hndvd j]; split_ifs <;> omega
    · rw [finrank_adjEuclideanEigenspace_circulantGraphFin ha, Finset.card_eq_zero.mpr]
      · omega
      · rw [Finset.filter_eq_empty_iff]; exact fun k _ hk ↦ hmem ⟨k, hk⟩

/-- Spectral collision equivalence when `n ∣ a₁ ^ 2 + a₂ ^ 2`: for `n` prime,
`1 ≤ a₁ < a₂ < n / 2`, and distinct indices `j ≠ k` in `Fin n`, `λ_j = λ_k` if and only if
`n ∣ j + k` or `n ∣ j ^ 2 + k ^ 2`. -/
theorem prop_spec_multiplicity_dvd {n a₁ a₂ : ℕ}
    (hn : n.Prime) (ha : IsRegularCirculantGenerators n ![a₁, a₂])
    (hdvd : n ∣ a₁ ^ 2 + a₂ ^ 2) {j k : Fin n} (hjk : j ≠ k) :
    circulantAdjEigenvalue n ![a₁, a₂] j.val = circulantAdjEigenvalue n ![a₁, a₂] k.val ↔
      n ∣ j.val + k.val ∨ n ∣ j.val ^ 2 + k.val ^ 2 := by
  rw [fourRegEigenvalue_eq_iff_of_prime hn ha]
  have hnot_sub : ¬ ((n : ℤ) ∣ (j.val : ℤ) - (k.val : ℤ)) :=
    fun h ↦ hjk (Fin.ext (int_dvd_sub_eq_zero j.isLt k.isLt h))
  have hadd_iff : ((n : ℤ) ∣ (j.val : ℤ) + (k.val : ℤ)) ↔ n ∣ j.val + k.val := by
    exact_mod_cast Int.natCast_dvd_natCast (m := n) (n := j.val + k.val)
  simp only [hnot_sub, false_or, hdvd, true_and, hadd_iff]

end CyclotomicMultiplicity

/-! ### 3. Concrete Spectral Witness `C_{13}(2, 3)` and Literal-Statement Disproof -/

section ConcreteWitnessAndErratum

private lemma isRegularCirculantGenerators_13_2_3 :
    IsRegularCirculantGenerators 13 ![2, 3] :=
  (isRegularCirculantGenerators_iff 13 ![2, 3]).mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun k ↦ by fin_cases k <;> decide⟩

private lemma c13_finrank_eq_card {j c : ℕ} {S : Finset (Fin 13)} (hcard : S.card = c)
    (hS : ∀ k : Fin 13,
      circulantAdjEigenvalue 13 ![2, 3] k.val = circulantAdjEigenvalue 13 ![2, 3] j ↔ k ∈ S) :
    Module.finrank ℝ ((circulantGraphFin 13 ![2, 3]).adjEuclideanEigenspace
      (circulantAdjEigenvalue 13 ![2, 3] j)) = c := by
  rw [finrank_adjEuclideanEigenspace_circulantGraphFin isRegularCirculantGenerators_13_2_3,
    show (Finset.univ.filter fun k : Fin 13 ↦
        circulantAdjEigenvalue 13 ![2, 3] k.val = circulantAdjEigenvalue 13 ![2, 3] j) = S from
      Finset.ext fun k ↦ by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ k), hS k],
    hcard]

private lemma c13_eig_one_eq :
    circulantAdjEigenvalue 13 ![2, 3] 1 =
      2 * Real.sin (Real.pi / 26) + 2 * Real.sin (5 * Real.pi / 26) := by
  rw [circulantAdjEigenvalue_two]; push_cast
  rw [show Real.cos (2 * Real.pi * 2 * 1 / 13) = Real.sin (5 * Real.pi / 26) from by
        rw [← Real.sin_pi_div_two_sub]; congr 1; ring,
      show Real.cos (2 * Real.pi * 3 * 1 / 13) = Real.sin (Real.pi / 26) from by
        rw [← Real.sin_pi_div_two_sub]; congr 1; ring]; ring

private lemma c13_eig_two_eq :
    circulantAdjEigenvalue 13 ![2, 3] 2 =
      -2 * Real.cos (Real.pi / 13) - 2 * Real.sin (3 * Real.pi / 26) := by
  rw [circulantAdjEigenvalue_two]; push_cast
  rw [show 2 * Real.pi * 2 * 2 / 13 = 3 * Real.pi / 26 + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two,
      show 2 * Real.pi * 3 * 2 / 13 = Real.pi - Real.pi / 13 by ring, Real.cos_pi_sub]; ring

private lemma c13_eig_four_eq :
    circulantAdjEigenvalue 13 ![2, 3] 4 =
      2 * Real.cos (2 * Real.pi / 13) - 2 * Real.cos (3 * Real.pi / 13) := by
  rw [circulantAdjEigenvalue_two]; push_cast
  rw [show 2 * Real.pi * 2 * 4 / 13 = 2 * Real.pi - (Real.pi - 3 * Real.pi / 13) by ring,
      Real.cos_two_pi_sub, Real.cos_pi_sub,
      show 2 * Real.pi * 3 * 4 / 13 = 2 * Real.pi - 2 * Real.pi / 13 by ring,
      Real.cos_two_pi_sub]; ring

/-- Explicit `13 × 13` adjacency matrix of `C_{13}(2, 3)`. -/
theorem c13_2_3_adjMatrix_eq :
    (circulantGraphFin 13 ![2, 3]).adjMatrix ℕ =
      ![![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0],
        ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1],
        ![1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1],
        ![1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
        ![0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0],
        ![0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0],
        ![0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0],
        ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0],
        ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1],
        ![1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1],
        ![1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
        ![0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0]] := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, circulantGraphFin_adj_iff]
  fin_cases i <;> fin_cases j <;> decide

/-- Concrete spectral witness for `C_{13}(2, 3)`: `13` is prime, `13 ∣ 2 ^ 2 + 3 ^ 2`,
`C_{13}(2, 3)` is connected and `4`-regular, `λ_0 = 4` is simple (`finrank = 1`), and the
remaining 12 eigenvalues partition into three distinct quadruple eigenvalues with `finrank = 4`. -/
theorem c13_2_3_spectral_witness :
    let G := circulantGraphFin 13 ![2, 3]
    let μ₁ : ℝ := 2 * Real.sin (Real.pi / 26) + 2 * Real.sin (5 * Real.pi / 26)
    let μ₂ : ℝ := -2 * Real.cos (Real.pi / 13) - 2 * Real.sin (3 * Real.pi / 26)
    let μ₃ : ℝ := 2 * Real.cos (2 * Real.pi / 13) - 2 * Real.cos (3 * Real.pi / 13)
    Nat.Prime 13 ∧ IsRegularCirculantGenerators 13 ![2, 3] ∧ 13 ∣ 2 ^ 2 + 3 ^ 2 ∧
      G.Connected ∧ G.IsRegularOfDegree 4 ∧
      Module.finrank ℝ (G.adjEuclideanEigenspace 4) = 1 ∧
      circulantAdjEigenvalue 13 ![2, 3] 1 = μ₁ ∧ circulantAdjEigenvalue 13 ![2, 3] 5 = μ₁ ∧
      circulantAdjEigenvalue 13 ![2, 3] 8 = μ₁ ∧ circulantAdjEigenvalue 13 ![2, 3] 12 = μ₁ ∧
      Module.finrank ℝ (G.adjEuclideanEigenspace μ₁) = 4 ∧
      circulantAdjEigenvalue 13 ![2, 3] 2 = μ₂ ∧ circulantAdjEigenvalue 13 ![2, 3] 3 = μ₂ ∧
      circulantAdjEigenvalue 13 ![2, 3] 10 = μ₂ ∧ circulantAdjEigenvalue 13 ![2, 3] 11 = μ₂ ∧
      Module.finrank ℝ (G.adjEuclideanEigenspace μ₂) = 4 ∧
      circulantAdjEigenvalue 13 ![2, 3] 4 = μ₃ ∧ circulantAdjEigenvalue 13 ![2, 3] 6 = μ₃ ∧
      circulantAdjEigenvalue 13 ![2, 3] 7 = μ₃ ∧ circulantAdjEigenvalue 13 ![2, 3] 9 = μ₃ ∧
      Module.finrank ℝ (G.adjEuclideanEigenspace μ₃) = 4 ∧
      4 ≠ μ₁ ∧ 4 ≠ μ₂ ∧ 4 ≠ μ₃ ∧ μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ := by
  intro G μ₁ μ₂ μ₃
  have hprime : Nat.Prime 13 := by decide
  have hreg := isRegularCirculantGenerators_13_2_3
  have hdvd : 13 ∣ 2 ^ 2 + 3 ^ 2 := by decide
  have hconn : G.Connected := by rw [connected_circulantGraphFin_iff]; decide
  have hdeg : G.IsRegularOfDegree 4 := by simpa using circulantGraphFin_isRegularOfDegree hreg
  have hS : ∀ (j : ℕ) (S : Finset (Fin 13)),
      (∀ k : Fin 13, ((13 : ℤ) ∣ (k.val : ℤ) - j ∨ (13 : ℤ) ∣ (k.val : ℤ) + j ∨
        (13 ∣ 2 ^ 2 + 3 ^ 2 ∧ 13 ∣ k.val ^ 2 + j ^ 2)) ↔ k ∈ S) →
      ∀ k : Fin 13, circulantAdjEigenvalue 13 ![2, 3] k.val =
        circulantAdjEigenvalue 13 ![2, 3] j ↔ k ∈ S := fun j S h k ↦ by
    rw [fourRegEigenvalue_eq_iff_of_prime hprime hreg]; exact h k
  have hS0 := hS 0 {0} fun k ↦ by fin_cases k <;> decide
  have hS1 := hS 1 {1, 5, 8, 12} fun k ↦ by fin_cases k <;> decide
  have hS2 := hS 2 {2, 3, 10, 11} fun k ↦ by fin_cases k <;> decide
  have hS4 := hS 4 {4, 6, 7, 9} fun k ↦ by fin_cases k <;> decide
  have he1 : circulantAdjEigenvalue 13 ![2, 3] 1 = μ₁ := c13_eig_one_eq
  have he2 : circulantAdjEigenvalue 13 ![2, 3] 2 = μ₂ := c13_eig_two_eq
  have he4 : circulantAdjEigenvalue 13 ![2, 3] 4 = μ₃ := c13_eig_four_eq
  have h40 : (4 : ℝ) = circulantAdjEigenvalue 13 ![2, 3] 0 := by norm_num
  have hne : ∀ {u v : ℕ},
      ¬ ((13 : ℤ) ∣ (u : ℤ) - v ∨ (13 : ℤ) ∣ (u : ℤ) + v ∨
        (13 ∣ 2 ^ 2 + 3 ^ 2 ∧ 13 ∣ u ^ 2 + v ^ 2)) →
      circulantAdjEigenvalue 13 ![2, 3] u ≠ circulantAdjEigenvalue 13 ![2, 3] v :=
    fun {u v} h hEq ↦ h ((fourRegEigenvalue_eq_iff_of_prime hprime hreg).mp hEq)
  exact ⟨hprime, hreg, hdvd, hconn, hdeg, h40 ▸ c13_finrank_eq_card (by decide) hS0,
    he1, he1 ▸ (hS1 5).mpr (by decide), he1 ▸ (hS1 8).mpr (by decide),
    he1 ▸ (hS1 12).mpr (by decide), he1 ▸ c13_finrank_eq_card (by decide) hS1,
    he2, he2 ▸ (hS2 3).mpr (by decide), he2 ▸ (hS2 10).mpr (by decide),
    he2 ▸ (hS2 11).mpr (by decide), he2 ▸ c13_finrank_eq_card (by decide) hS2,
    he4, he4 ▸ (hS4 6).mpr (by decide), he4 ▸ (hS4 7).mpr (by decide),
    he4 ▸ (hS4 9).mpr (by decide), he4 ▸ c13_finrank_eq_card (by decide) hS4,
    h40 ▸ he1 ▸ hne (by decide), h40 ▸ he2 ▸ hne (by decide), h40 ▸ he4 ▸ hne (by decide),
    he1 ▸ he2 ▸ hne (by decide), he1 ▸ he4 ▸ hne (by decide), he2 ▸ he4 ▸ hne (by decide)⟩

/-- Counterexample refuting the unguarded eigenvalue-collision equivalence without `j ≠ k` (or
`n ∣ j - k`): on `C_{13}(2, 3)` at `j = k = 1`, `λ_1 = λ_1` holds while `13 ∤ 1 + 1` and
`13 ∤ 1 ^ 2 + 1 ^ 2`. -/
theorem prop_spec_multiplicity_literal_counterexample :
    ¬ ∀ (n a₁ a₂ : ℕ), n.Prime → IsRegularCirculantGenerators n ![a₁, a₂] →
      n ∣ a₁ ^ 2 + a₂ ^ 2 →
      ∀ j k : Fin n,
        circulantAdjEigenvalue n ![a₁, a₂] j.val =
          circulantAdjEigenvalue n ![a₁, a₂] k.val ↔
            n ∣ j.val + k.val ∨ n ∣ j.val ^ 2 + k.val ^ 2 := by
  intro h
  have h11 := (h 13 2 3 (by decide) isRegularCirculantGenerators_13_2_3 (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩).mp rfl
  revert h11
  decide

end ConcreteWitnessAndErratum

end Papers.arxiv_2411_09028
