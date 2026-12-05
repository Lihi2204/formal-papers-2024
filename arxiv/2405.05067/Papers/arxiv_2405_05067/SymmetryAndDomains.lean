module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Aljoscha Hübner, Olof Rubin,
   "Computing Chebyshev polynomials using the complex Remez algorithm", arXiv:2405.05067 (v1),
   https://arxiv.org/abs/2405.05067, DOI: https://doi.org/10.1080/10586458.2025.2514710.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05067.Defs

import PaperLib.Analysis.Approximation.WeightedChebyshev.Symmetry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Arg
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Symmetry and Symmetric Domains for `arXiv:2405.05067v1`

Formalizes Section 3 symmetry results and domain properties (regular `m`-gons, hypocycloids,
circular lunes, and equipotential hypocycloids) along with Lemma 4.1 from Hübner and Rubin,
*Computing Chebyshev polynomials using the complex Remez algorithm* (`arXiv:2405.05067v1`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_05067

open Filter Metric Topology
open scoped LaurentSeries Polynomial

private lemma infinite_natEmbedding_inj {E : Set ℂ} (hinf : E.Infinite) (N : ℕ) :
    ∃ z : Fin N → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E :=
  let f := hinf.natEmbedding
  ⟨fun j ↦ (f j.1 : ℂ), fun _ _ h ↦ Fin.ext (f.injective (Subtype.ext h)), fun j ↦ (f j.1).2⟩

/-! ### 1. Lemma 3.1: Rotational and Conjugation Symmetry of Chebyshev Polynomials -/

/-- **Lemma 3.1 (`\label{lem:symmetry}`)**: if `E ⊆ ℂ` is compact, infinite, and invariant under
rotation by `exp (2πi / m)` (`1 ≤ m`), then `T_{nm+l}^E(z) = z^l Q_n(z^m)` (`l < m`) for a monic
polynomial `Q_n : ℂ[X]` of degree `n`. -/
theorem lemma_3_1_rotational_symmetry {E : Set ℂ} (hE : IsCompact E) (hinf : E.Infinite)
    {m : ℕ} (hm : 1 ≤ m)
    (hrot : ∀ z ∈ E, Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ E)
    (n : ℕ) {l : ℕ} (hl : l < m) :
    ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = n ∧
      chebyshevPoly E (n * m + l) = Polynomial.X ^ l * Q.comp (Polynomial.X ^ m) :=
  Polynomial.exists_monic_comp_pow_of_rot_inv_infinite hE hinf hm hrot n hl

/-- **Lemma 3.1 (real coefficients)**: if `E ⊆ ℂ` is also invariant under complex conjugation,
then `Q_n` has real coefficients. -/
theorem lemma_3_1_real_coeffs {E : Set ℂ} (hE : IsCompact E) (hinf : E.Infinite)
    (hconj : ∀ z ∈ E, star z ∈ E) {m : ℕ} (hm : 1 ≤ m)
    (hrot : ∀ z ∈ E, Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ E)
    (n : ℕ) {l : ℕ} (hl : l < m) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧
      chebyshevPoly E (n * m + l) =
        Polynomial.X ^ l * (q.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ m) :=
  Polynomial.exists_real_monic_comp_pow_of_rot_conj_inv hE hconj hm hrot n hl
    (infinite_natEmbedding_inj hinf (n * m + l))

/-! ### 2. Lemma 4.1: Faber–Chebyshev Symmetry and Low-Degree Equality -/

/-- **Lemma 4.1 (`\label{lem:faber-chebyshev-equality}`)**: for an `m`-fold rotation-invariant
compact infinite set `E ⊆ ℂ` and lacunary Faber coefficients `c` (`¬ (m ∣ (k + 1)) → c k = 0`),
both `T_{nm+l}^E` and `F_{nm+l}^E` factor as `z^l Q(z^m)` with `Q` monic of degree `n`. -/
theorem lemma_4_1_faber_chebyshev_symmetry {E : Set ℂ} (hE : IsCompact E) (hinf : E.Infinite)
    {m : ℕ} (hm : 1 ≤ m)
    (hrot : ∀ z ∈ E, Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ E)
    {c : ℕ → ℂ} (hc : ∀ k : ℕ, ¬ (m ∣ (k + 1)) → c k = 0)
    (n : ℕ) {l : ℕ} (hl : l < m) :
    (∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = n ∧
      chebyshevPoly E (n * m + l) = Polynomial.X ^ l * Q.comp (Polynomial.X ^ m)) ∧
    (∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = n ∧
      faberPolyOfCoeffs c (n * m + l) = Polynomial.X ^ l * Q.comp (Polynomial.X ^ m)) :=
  ⟨lemma_3_1_rotational_symmetry hE hinf hm hrot n hl,
    Polynomial.exists_monic_comp_pow_faberPoly_of_lacunary hm hc n hl⟩

/-- **Lemma 4.1 (low-degree equality)**: under the hypotheses of
`lemma_4_1_faber_chebyshev_symmetry`, `T_l^E = F_l^E = X^l` for every `l < m`. -/
theorem lemma_4_1_low_degree_equality {E : Set ℂ} (hE : IsCompact E) (hinf : E.Infinite)
    {m : ℕ} (hm : 1 ≤ m)
    (hrot : ∀ z ∈ E, Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ E)
    {c : ℕ → ℂ} (hc : ∀ k : ℕ, ¬ (m ∣ (k + 1)) → c k = 0)
    {l : ℕ} (hl : l < m) :
    chebyshevPoly E l = Polynomial.X ^ l ∧ faberPolyOfCoeffs c l = Polynomial.X ^ l :=
  ⟨Polynomial.complexWeightedChebyshev_eq_X_pow_of_rot_inv hE hm hrot hl
      (infinite_natEmbedding_inj hinf l),
    Polynomial.faberPoly_eq_X_pow_of_lacunary hm hc hl⟩

/-! ### 3. Geometric Symmetries and Chebyshev Decompositions (§3.1.1–3.1.3) -/

/-- The filled regular `m`-gon `regularPolygon m` is compact. -/
theorem regularPolygon_isCompact (m : ℕ) : IsCompact (regularPolygon m) :=
  TopologicalSpace.isCompact_regularPolygon m

/-- For `2 ≤ m`, the filled regular `m`-gon `regularPolygon m` is infinite. -/
theorem regularPolygon_infinite {m : ℕ} (hm : 2 ≤ m) : (regularPolygon m).Infinite := by
  let v₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hv0 : (1 : ℂ) ∈ regularPolygon m := by
    rw [regularPolygon_def, regularPolygonVertices_def]
    exact subset_convexHull ℝ _ ⟨⟨0, by omega⟩, by simp⟩
  have hv1 : v₁ ∈ regularPolygon m := by
    rw [regularPolygon_def, regularPolygonVertices_def]
    exact subset_convexHull ℝ _ ⟨⟨1, by omega⟩, by simp [v₁]⟩
  have hv_ne : v₁ ≠ 1 := fun h1 ↦ by
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        ((q * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      calc ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
          = (2 * Real.pi * Complex.I / (m : ℂ)) * (m : ℂ) := by
              rw [Int.cast_one]; field_simp [hm_ne]
        _ = ((q * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by rw [hq]; push_cast; ring
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hint : (1 : ℤ) = q * (m : ℤ) := Int.cast_injective (mul_right_cancel₀ h2pi hmul)
    have hm2 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    rcases le_or_gt q 0 with hq | hq <;> nlinarith
  let seg : ℝ → ℂ := fun t ↦ (1 - t) • (1 : ℂ) + t • v₁
  have hseg_inj : Function.Injective seg := fun t₁ t₂ ht ↦ by
    have h1 : ∀ t : ℝ, seg t = (1 : ℂ) + (t : ℂ) * (v₁ - 1) := fun t ↦ by
      simp only [seg, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ (sub_ne_zero.mpr hv_ne)
      (add_left_cancel (by rw [← h1 t₁, ← h1 t₂, ht])))
  exact ((Set.Icc_infinite zero_lt_one).image hseg_inj.injOn).mono (by
    rintro _ ⟨t, ht, rfl⟩
    exact (convex_convexHull ℝ _) hv0 hv1 (by linarith [ht.2]) ht.1 (by ring))

/-- For `1 ≤ m`, `regularPolygon m` is invariant under rotation by `exp (2πi / m)`. -/
theorem regularPolygon_rot_inv {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ regularPolygon m) :
    Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ regularPolygon m := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have himg : (Algebra.lmul ℝ ℂ ω) '' regularPolygon m ⊆ regularPolygon m := by
    rw [regularPolygon_def, LinearMap.image_convexHull, regularPolygonVertices_def]
    refine convexHull_mono ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    let k' : Fin m := ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((k.1 + 1 : ℕ) : ℂ) = (((k.1 + 1) / m : ℕ) : ℂ) * (m : ℂ) + (k'.1 : ℂ) := by
      exact_mod_cast (by have := Nat.div_add_mod (k.1 + 1) m; dsimp [k']; linarith)
    refine ⟨k', ?_⟩
    change Complex.exp (2 * Real.pi * Complex.I * (k'.1 : ℂ) / (m : ℂ)) =
      ω * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
    rw [← Complex.exp_add, show 2 * Real.pi * Complex.I / (m : ℂ) +
        2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ) =
        (((k.1 + 1) / m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * (k'.1 : ℂ) / (m : ℂ) by
        calc _ = 2 * Real.pi * Complex.I * ((k.1 + 1 : ℕ) : ℂ) / (m : ℂ) := by push_cast; ring
          _ = 2 * Real.pi * Complex.I *
                ((((k.1 + 1) / m : ℕ) : ℂ) * (m : ℂ) + (k'.1 : ℂ)) / (m : ℂ) := by rw [hdiv]
          _ = _ := by field_simp [hm_ne],
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  exact himg ⟨z, hz, rfl⟩

/-- For `1 ≤ m`, `regularPolygon m` is invariant under complex conjugation. -/
theorem regularPolygon_conj_inv {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ regularPolygon m) :
    star z ∈ regularPolygon m := by
  have himg : Complex.conjAe.toLinearMap '' regularPolygon m ⊆ regularPolygon m := by
    rw [regularPolygon_def, LinearMap.image_convexHull, regularPolygonVertices_def]
    refine convexHull_mono ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    change star (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))) ∈
      Set.range fun k : Fin m ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
    rw [Complex.star_def, ← Complex.exp_conj,
      show (starRingEnd ℂ) (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
        -(2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) by
        simp [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]; ring]
    by_cases hk0 : k.1 = 0
    · exact ⟨⟨0, hm⟩, by simp [hk0]⟩
    · let k' : Fin m := ⟨m - k.1, by omega⟩
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_le : (k'.1 : ℂ) = (m : ℂ) - (k.1 : ℂ) := by
        have hcast : (k'.1 : ℂ) + (k.1 : ℂ) = (m : ℂ) := by
          exact_mod_cast Nat.sub_add_cancel k.isLt.le
        exact eq_sub_of_add_eq hcast
      refine ⟨k', ?_⟩
      dsimp only
      rw [show 2 * Real.pi * Complex.I * (k'.1 : ℂ) / (m : ℂ) =
        2 * Real.pi * Complex.I + -(2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) by
        rw [hk_le]; field_simp [hm_ne]; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  exact himg ⟨z, hz, rfl⟩

/-- Equation `\eqref{eq:mgon_representation}`: for `3 ≤ m`, `T_{nm+l}^{E_m}(z) = z^l Q_n(z^m)`
where `Q_n` is a monic real polynomial of degree `n`. -/
theorem regularPolygon_chebyshevPoly_decomp {m : ℕ} (hm : 3 ≤ m) (n : ℕ) {l : ℕ} (hl : l < m) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧
      chebyshevPoly (regularPolygon m) (n * m + l) =
        Polynomial.X ^ l * (q.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ m) :=
  lemma_3_1_real_coeffs (regularPolygon_isCompact m) (regularPolygon_infinite (by omega))
    (fun _ hz ↦ regularPolygon_conj_inv (by omega) hz) (by omega)
    (fun _ hz ↦ regularPolygon_rot_inv (by omega) hz) n hl

private noncomputable def hypocycloidParam (m : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) +
    Complex.exp (-Complex.I * ((m : ℂ) - 1) * (θ : ℂ)) / ((m : ℂ) - 1)

private lemma hypocycloidParam_periodic (m : ℕ) :
    Function.Periodic (hypocycloidParam m) (2 * Real.pi) := fun θ ↦ by
  simp only [hypocycloidParam, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [show Complex.I * ((θ : ℂ) + 2 * Real.pi) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by
      ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
    show -Complex.I * ((m : ℂ) - 1) * ((θ : ℂ) + 2 * Real.pi) =
      -Complex.I * ((m : ℂ) - 1) * (θ : ℂ) + ((1 - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The `m`-cusped hypocycloid `hypocycloid m` is compact. -/
theorem hypocycloid_isCompact (m : ℕ) : IsCompact (hypocycloid m) := by
  have hcont : Continuous (hypocycloidParam m) := by unfold hypocycloidParam; fun_prop
  rw [show hypocycloid m = hypocycloidParam m '' Set.Icc 0 (2 * Real.pi) from
    ((hypocycloidParam_periodic m).image_Icc Real.two_pi_pos 0).symm.trans
      (by simp [hypocycloidParam])]
  exact isCompact_Icc.image hcont

/-- For `1 ≤ m`, `hypocycloid m` is invariant under rotation by `exp (2πi / m)`. -/
theorem hypocycloid_rot_inv {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ hypocycloid m) :
    Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ hypocycloid m := by
  rcases hz with ⟨θ, rfl⟩
  refine ⟨θ + 2 * Real.pi / (m : ℝ), ?_⟩
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change hypocycloidParam m (θ + 2 * Real.pi / (m : ℝ)) =
    Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * hypocycloidParam m θ
  simp only [hypocycloidParam]
  rw [show Complex.I * ((θ + 2 * Real.pi / (m : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I / (m : ℂ) + Complex.I * (θ : ℂ) by push_cast; ring, Complex.exp_add,
    show -Complex.I * ((m : ℂ) - 1) * ((θ + 2 * Real.pi / (m : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I / (m : ℂ) +
        (-Complex.I * ((m : ℂ) - 1) * (θ : ℂ) + -(2 * Real.pi * Complex.I)) by
      push_cast; field_simp [hm_ne]; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  ring

/-- `hypocycloid m` is invariant under complex conjugation. -/
theorem hypocycloid_conj_inv (m : ℕ) {z : ℂ} (hz : z ∈ hypocycloid m) :
    star z ∈ hypocycloid m := by
  rcases hz with ⟨θ, rfl⟩
  refine ⟨-θ, ?_⟩
  change hypocycloidParam m (-θ) = star (hypocycloidParam m θ)
  simp only [hypocycloidParam, Complex.star_def, map_add, map_div₀, map_mul, map_sub, map_neg,
    map_one, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast, ← Complex.exp_conj,
    Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

/-- For `3 ≤ m`, the `m`-cusped hypocycloid `hypocycloid m` is infinite. -/
theorem hypocycloid_infinite {m : ℕ} (hm : 3 ≤ m) : (hypocycloid m).Infinite := by
  let b : ℝ := Real.pi / (2 * (m : ℝ))
  let f : ℝ → ℝ := fun θ ↦ Real.sin θ - Real.sin (((m : ℝ) - 1) * θ) / ((m : ℝ) - 1)
  have hm_ge : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_ne : ((m : ℝ) - 1) ≠ 0 := by linarith
  have hf_im (θ : ℝ) : (hypocycloidParam m θ).im = f θ := by
    have h1 : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_im]
    have h2 : (Complex.exp (-Complex.I * ((m : ℂ) - 1) * (θ : ℂ)) / ((m : ℂ) - 1)).im =
        -Real.sin (((m : ℝ) - 1) * θ) / ((m : ℝ) - 1) := by
      rw [show -Complex.I * ((m : ℂ) - 1) * (θ : ℂ) =
          ((-(((m : ℝ) - 1) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show ((m : ℂ) - 1) = (((m : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    simp only [hypocycloidParam, Complex.add_im, h1, h2, f]; ring
  have hf_deriv (θ : ℝ) : HasDerivAt f (Real.cos θ - Real.cos (((m : ℝ) - 1) * θ)) θ :=
    (Real.hasDerivAt_sin θ).sub (by
      simpa [div_eq_mul_inv, hm_ne] using ((Real.hasDerivAt_sin (((m : ℝ) - 1) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul ((m : ℝ) - 1))).div_const ((m : ℝ) - 1))
  have hf_mono : StrictMonoOn f (Set.Icc 0 b) := fun θ₁ hθ₁ θ₂ hθ₂ hlt ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
      (fun θ ↦ Real.cos θ - Real.cos (((m : ℝ) - 1) * θ)) hlt
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hf_deriv x)
    have hc_pos : 0 < c := lt_of_le_of_lt hθ₁.1 hc.1
    have hc_lt : c < ((m : ℝ) - 1) * c := by nlinarith
    have hmc_le : ((m : ℝ) - 1) * c ≤ Real.pi := by
      have h1 : ((m : ℝ) - 1) * c ≤ (m : ℝ) * b := by nlinarith [hc.2, hθ₂.2]
      have h2 : (m : ℝ) * b = Real.pi / 2 := by
        simp only [b]; field_simp [show (m : ℝ) ≠ 0 by linarith]
      linarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hmc_le⟩ hc_lt
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp (by linarith))
  exact ((Set.Icc_infinite (div_pos Real.pi_pos (by positivity))).image (fun θ₁ h₁ θ₂ h₂ h ↦
    hf_mono.injOn h₁ h₂ (by
      rw [← hf_im θ₁, ← hf_im θ₂]
      exact congrArg Complex.im h))).mono (Set.image_subset_range _ _)

/-- For `3 ≤ m`, `T_{nm+l}^{H_m}(z) = z^l Q_n(z^m)` where `Q_n` is a monic real polynomial
of degree `n`. -/
theorem hypocycloid_chebyshevPoly_decomp {m : ℕ} (hm : 3 ≤ m) (n : ℕ) {l : ℕ} (hl : l < m) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧
      chebyshevPoly (hypocycloid m) (n * m + l) =
        Polynomial.X ^ l * (q.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ m) :=
  lemma_3_1_real_coeffs (hypocycloid_isCompact m) (hypocycloid_infinite hm)
    (fun _ hz ↦ hypocycloid_conj_inv m hz) (by omega)
    (fun _ hz ↦ hypocycloid_rot_inv (by omega) hz) n hl

private lemma unit_circle_mobius_re_zero {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (hwm1 : w ≠ -1) :
    ((w - 1) / (w + 1)).re = 0 ∧ ((w - 1) / (w + 1)).im ≠ 0 := by
  let v : ℂ := (w - 1) / (w + 1)
  have hw_add : w + 1 ≠ 0 := fun h ↦ hwm1 (eq_neg_of_add_eq_zero_left h)
  have hconj_mul : (starRingEnd ℂ) w * w = 1 := by
    rw [Complex.conj_mul', hw, Complex.ofReal_one, one_pow]
  have hcw_add : (starRingEnd ℂ) w + 1 ≠ 0 := fun h ↦
    hwm1 (by simpa [Complex.star_def] using congrArg star (eq_neg_of_add_eq_zero_left h))
  have hv_conj : star v = -v := by
    simp only [v, Complex.star_def, map_div₀, map_sub, map_add, map_one]
    rw [eq_neg_iff_add_eq_zero]
    field_simp [hcw_add, hw_add]
    linear_combination 2 * hconj_mul
  have hre : v.re = 0 := by
    have h := congrArg Complex.re hv_conj
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
    linarith
  exact ⟨hre, fun him0 ↦ div_ne_zero (sub_ne_zero.mpr hw1) hw_add (Complex.ext hre him0)⟩

private lemma conj_zero_cpow (α : ℝ) : star ((0 : ℂ) ^ (α : ℂ)) = (0 : ℂ) ^ (α : ℂ) := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα), star_zero]

/-- Every circular lune `circularLune α` is invariant under complex conjugation. -/
theorem circularLune_conj_inv (α : ℝ) {z : ℂ} (hz : z ∈ circularLune α) :
    star z ∈ circularLune α := by
  rcases hz with ⟨w, hw, rfl⟩
  refine ⟨star w, by simpa using hw, ?_⟩
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, map_div₀, map_add, map_sub, map_one]
  have h0 := conj_zero_cpow α
  simp only [Complex.star_def] at h0
  by_cases hw1 : w = 1
  · subst hw1
    simp only [map_one, sub_self, zero_div, h0]
  · by_cases hwm1 : w = -1
    · subst hwm1
      simp only [map_neg, map_one, neg_add_cancel, div_zero, h0]
    · obtain ⟨_, him⟩ := unit_circle_mobius_re_zero hw hw1 hwm1
      have harg : ((w - 1) / (w + 1)).arg ≠ Real.pi :=
        fun h ↦ him (Complex.arg_eq_pi_iff.mp h).2
      have hcpow : (((starRingEnd ℂ) w - 1) / ((starRingEnd ℂ) w + 1)) ^ (α : ℂ) =
          (starRingEnd ℂ) (((w - 1) / (w + 1)) ^ (α : ℂ)) := by
        have hc := congrArg (starRingEnd ℂ)
          (Complex.cpow_conj ((w - 1) / (w + 1)) (α : ℂ) harg)
        simp only [Complex.conj_ofReal, starRingEnd_self_apply, map_div₀, map_sub, map_add,
          map_one] at hc
        exact hc.symm
      rw [hcpow]

/-- For any `α : ℝ` and any `z ∈ circularLune α` with `z ≠ α`, `-z ∈ circularLune α`. -/
theorem circularLune_neg_inv_of_ne (α : ℝ) {z : ℂ} (hz : z ∈ circularLune α)
    (hne : z ≠ (α : ℂ)) : -z ∈ circularLune α := by
  rcases hz with ⟨w, hw, rfl⟩
  by_cases hα0 : α = 0
  · subst hα0; exact ⟨w, hw, by simp⟩
  · have hw1 : w ≠ 1 := by
      rintro rfl; exact hne (by simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα0)])
    have hwm1 : w ≠ -1 := by
      rintro rfl; exact hne (by simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα0)])
    refine ⟨-w, by simpa using hw, ?_⟩
    obtain ⟨_, him⟩ := unit_circle_mobius_re_zero hw hw1 hwm1
    have hv_ne : (w - 1) / (w + 1) ≠ 0 := fun h ↦ him (by rw [h, Complex.zero_im])
    have harg : ((w - 1) / (w + 1)).arg ≠ Real.pi :=
      fun h ↦ him (Complex.arg_eq_pi_iff.mp h).2
    have hmob : (-w - 1) / (-w + 1) = ((w - 1) / (w + 1))⁻¹ := by
      have hmw_add : -w + 1 ≠ 0 := fun h ↦ hw1 (by linear_combination -h)
      rw [inv_div, div_eq_div_iff hmw_add (sub_ne_zero.mpr hw1)]; ring
    rw [hmob, Complex.inv_cpow _ _ harg]
    set u : ℂ := ((w - 1) / (w + 1)) ^ (α : ℂ)
    have hu_ne : u ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
      (Complex.ofReal_ne_zero.mpr hα0)).mpr hv_ne
    by_cases hu1 : 1 - u = 0
    · rw [(sub_eq_zero.mp hu1).symm]; simp
    · have hui1 : 1 - u⁻¹ ≠ 0 := fun h ↦
        hu1 (by rw [inv_eq_one.mp (sub_eq_zero.mp h).symm, sub_self])
      rw [← mul_neg]; congr 1
      rw [eq_comm, div_eq_iff hui1]
      field_simp [hu_ne, hu1]; ring

/-- At `α = 0`, `circularLune 0 = {0}` is unconditionally invariant under negation. -/
theorem circularLune_neg_inv_zero {z : ℂ} (hz : z ∈ circularLune 0) :
    -z ∈ circularLune 0 := by
  rcases hz with ⟨w, hw, rfl⟩; exact ⟨w, hw, by simp⟩

/-- **Boundary counterexample for `circularLune α`**: for every `α ≠ 0`, `α ∈ circularLune α`
(attained at `w = 1`), whereas `-α ∉ circularLune α` because `(1 + u) / (1 - u) = -1` has no
solution `u ∈ ℂ` (the point `-α` is only approached as `w → -1`). -/
theorem not_circularLune_neg_inv {α : ℝ} (hα : α ≠ 0) :
    (α : ℂ) ∈ circularLune α ∧ -(α : ℂ) ∉ circularLune α := by
  refine ⟨⟨1, norm_one, by simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα)]⟩, ?_⟩
  rintro ⟨w, _, hw⟩
  set u : ℂ := ((w - 1) / (w + 1)) ^ (α : ℂ)
  have hdiv : (1 + u) / (1 - u) = -1 := by
    have h := congrArg ((α : ℂ)⁻¹ * ·) hw.symm
    simpa [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα)] using h
  by_cases hu : 1 - u = 0
  · rw [hu, div_zero] at hdiv; norm_num at hdiv
  · have h1 : 1 + u = -1 * (1 - u) := (div_eq_iff hu).mp hdiv
    have h2 : (1 : ℂ) = -1 := by linear_combination h1
    norm_num at h2

private noncomputable def luneCircleRay (t : ℝ) : ℂ :=
  (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)

private lemma norm_luneCircleRay (t : ℝ) : ‖luneCircleRay t‖ = 1 := by
  have hden : 1 - (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  rw [luneCircleRay, norm_div, show 1 + (t : ℂ) * Complex.I = star (1 - (t : ℂ) * Complex.I) by
    simp [Complex.conj_ofReal], norm_star, div_self (norm_ne_zero_iff.mpr hden)]

private lemma mobius_luneCircleRay (t : ℝ) :
    (luneCircleRay t - 1) / (luneCircleRay t + 1) = (t : ℂ) * Complex.I := by
  have hden : 1 - (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  simp only [luneCircleRay]; field_simp [hden]; ring

private lemma norm_cpow_ofReal_mul_I {t : ℝ} (ht : 0 < t) (α : ℝ) :
    ‖((t : ℂ) * Complex.I) ^ (α : ℂ)‖ = t ^ α := by
  have hv : (t : ℂ) * Complex.I ≠ 0 := by simp [ht.ne', Complex.I_ne_zero]
  rw [Complex.norm_cpow_of_ne_zero hv, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_I, mul_one,
    Complex.ofReal_re]

/-- For every `α ≠ 0`, `circularLune α` is infinite. -/
theorem circularLune_infinite {α : ℝ} (hα : α ≠ 0) : (circularLune α).Infinite := by
  let g : ℝ → ℂ := fun t ↦
    (α : ℂ) * ((1 + ((t : ℂ) * Complex.I) ^ (α : ℂ)) / (1 - ((t : ℂ) * Complex.I) ^ (α : ℂ)))
  have rpow_ne1 : ∀ {t : ℝ}, 1 < t → t ^ α ≠ 1 := fun {t} ht ↦ by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact (by simpa using Real.rpow_lt_rpow_of_neg zero_lt_one ht hneg : t ^ α < 1).ne
    · exact (by simpa using Real.rpow_lt_rpow zero_le_one ht hpos : 1 < t ^ α).ne'
  have hg_inj : Set.InjOn g (Set.Ioo (1 : ℝ) 2) := fun t₁ ht₁ t₂ ht₂ hge ↦ by
    set u₁ : ℂ := ((t₁ : ℂ) * Complex.I) ^ (α : ℂ)
    set u₂ : ℂ := ((t₂ : ℂ) * Complex.I) ^ (α : ℂ)
    have ht₁_pos : 0 < t₁ := zero_lt_one.trans ht₁.1
    have ht₂_pos : 0 < t₂ := zero_lt_one.trans ht₂.1
    have hu₁_ne : 1 - u₁ ≠ 0 := fun h ↦ rpow_ne1 ht₁.1
      (by calc t₁ ^ α = ‖u₁‖ := (norm_cpow_ofReal_mul_I ht₁_pos α).symm
            _ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one])
    have hu₂_ne : 1 - u₂ ≠ 0 := fun h ↦ rpow_ne1 ht₂.1
      (by calc t₂ ^ α = ‖u₂‖ := (norm_cpow_ofReal_mul_I ht₂_pos α).symm
            _ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one])
    have hdiv := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hα) hge
    rw [div_eq_div_iff hu₁_ne hu₂_ne] at hdiv
    have hu_eq : u₁ = u₂ := mul_left_cancel₀ two_ne_zero (by linear_combination hdiv)
    have hr_eq : t₁ ^ α = t₂ ^ α := by
      calc t₁ ^ α = ‖u₁‖ := (norm_cpow_ofReal_mul_I ht₁_pos α).symm
        _ = ‖u₂‖ := by rw [hu_eq]
        _ = t₂ ^ α := norm_cpow_ofReal_mul_I ht₂_pos α
    exact Real.rpow_left_injOn hα ht₁_pos.le ht₂_pos.le hr_eq
  exact ((Set.Ioo_infinite one_lt_two).image hg_inj).mono (by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨luneCircleRay t, norm_luneCircleRay t, by simp [g, mobius_luneCircleRay]⟩)

private lemma circularLune_neg_vertex_mem_closure {α : ℝ} (hα : 0 < α) :
    -(α : ℂ) ∈ closure (circularLune α) := by
  let zseq : ℕ → ℂ := fun k ↦
    (α : ℂ) * ((1 + (((k + 2 : ℝ) : ℂ) * Complex.I) ^ (α : ℂ)) /
      (1 - (((k + 2 : ℝ) : ℂ) * Complex.I) ^ (α : ℂ)))
  have hlim : Tendsto zseq atTop (𝓝 (-(α : ℂ))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp
      ((tendsto_rpow_atTop hα).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      (max 2 (2 * α / ε + 2)))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_bound := hN k hk
    dsimp only [Function.comp_apply] at hk_bound
    have hr_gt : 1 < (k + 2 : ℝ) ^ α := lt_of_lt_of_le one_lt_two (le_of_max_le_left hk_bound)
    set u : ℂ := (((k + 2 : ℝ) : ℂ) * Complex.I) ^ (α : ℂ)
    have hu_norm : ‖u‖ = (k + 2 : ℝ) ^ α := norm_cpow_ofReal_mul_I (by positivity) α
    have hden_ge : (k + 2 : ℝ) ^ α - 1 ≤ ‖1 - u‖ := by
      rw [← hu_norm, norm_sub_rev]
      linarith [norm_sub_norm_le u (1 : ℂ), norm_one (α := ℂ)]
    have hden_ne : 1 - u ≠ 0 := norm_ne_zero_iff.mp (by linarith : (0 : ℝ) < ‖1 - u‖).ne'
    have hz_sub : zseq k - -(α : ℂ) = (2 * (α : ℂ)) / (1 - u) := by
      change (α : ℂ) * ((1 + u) / (1 - u)) - -(α : ℂ) = _
      field_simp [hden_ne]; ring
    rw [Complex.dist_eq, hz_sub, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hα.le]
    have h_eps : 2 * α / ε < (k + 2 : ℝ) ^ α - 1 := by linarith [le_of_max_le_right hk_bound]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge).trans_lt
      ((div_lt_iff₀ (by linarith)).mpr (by rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp h_eps))
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦
    ⟨luneCircleRay (k + 2 : ℝ), norm_luneCircleRay _,
      by dsimp [zseq]; rw [mobius_luneCircleRay]⟩)

/-- For `0 < α ≤ 2`, the closure `closure (circularLune α)` is compact. -/
theorem closure_circularLune_isCompact {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    IsCompact (closure (circularLune α)) := by
  let c : ℝ := Real.cos (α * Real.pi / 2)
  have hc_le : c ≤ 1 := Real.cos_le_one _
  have hc_ge : -1 ≤ c := Real.neg_one_le_cos _
  let δ : ℝ := (1 - c) / 2
  have hδ : 0 < δ := by
    have hc_lt : c < 1 := by
      simpa [c, Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by positivity : 0 < α * Real.pi / 2)
    dsimp [δ]; linarith
  let R : ℝ := α * Real.sqrt (2 / δ) + α
  have hsub : circularLune α ⊆ Metric.closedBall 0 R := by
    rintro z ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(α : ℂ) * ((1 + ((w - 1) / (w + 1)) ^ (α : ℂ)) /
      (1 - ((w - 1) / (w + 1)) ^ (α : ℂ)))‖ ≤ α * Real.sqrt (2 / δ) + α
    have hsqrt_nonneg : 0 ≤ α * Real.sqrt (2 / δ) := by positivity
    by_cases hw1 : w = 1
    · subst hw1
      simp only [sub_self, zero_div, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα0.ne'),
        add_zero, sub_zero, div_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hα0.le]
      linarith
    · by_cases hwm1 : w = -1
      · subst hwm1
        simp only [neg_add_cancel, div_zero,
          Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα0.ne'), add_zero, sub_zero, div_one,
          mul_one, Complex.norm_real, Real.norm_of_nonneg hα0.le]
        linarith
      · obtain ⟨hre, him⟩ := unit_circle_mobius_re_zero hw hw1 hwm1
        set v : ℂ := (w - 1) / (w + 1)
        have hv_ne : v ≠ 0 := fun h ↦ him (by rw [h, Complex.zero_im])
        set u : ℂ := v ^ (α : ℂ)
        set r : ℝ := ‖u‖
        have harg_cos : Real.cos (α * v.arg) = c := by
          rcases lt_or_gt_of_ne him with hy | hy
          · rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre, hy⟩, mul_neg, Real.cos_neg,
              ← mul_div_assoc]
          · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, hy⟩, ← mul_div_assoc]
        have hu_re : u.re = r * c := by
          rw [← harg_cos]
          have hre_exp : u.re = Real.exp (Real.log ‖v‖ * α) * Real.cos (v.arg * α) := by
            dsimp [u]; rw [Complex.cpow_def_of_ne_zero hv_ne, Complex.exp_re]
            simp [Complex.log_re, Complex.log_im]
          have hr_eq : ‖v ^ (α : ℂ)‖ = Real.exp (Real.log ‖v‖ * α) := by
            rw [Complex.norm_cpow_of_ne_zero hv_ne]
            simp [Complex.ofReal_re, Complex.ofReal_im,
              Real.rpow_def_of_pos (norm_pos_iff.mpr hv_ne)]
          change u.re = ‖v ^ (α : ℂ)‖ * Real.cos (α * v.arg)
          rw [hre_exp, hr_eq, mul_comm v.arg α]
        have hnsq_u : u.re ^ 2 + u.im ^ 2 = r ^ 2 := by
          have h := Complex.normSq_eq_norm_sq u
          rw [Complex.normSq_apply] at h; simpa [r, sq] using h
        have hnum : ‖1 + u‖ ^ 2 ≤ 2 * (1 + r ^ 2) := by
          have h1u : ‖1 + u‖ ^ 2 = (1 + u.re) ^ 2 + u.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
          have hrc : r * c ≤ r * 1 := mul_le_mul_of_nonneg_left hc_le (norm_nonneg u)
          rw [h1u]
          calc (1 + u.re) ^ 2 + u.im ^ 2 = 1 + 2 * u.re + (u.re ^ 2 + u.im ^ 2) := by ring
            _ = 1 + 2 * (r * c) + r ^ 2 := by rw [hnsq_u, hu_re]
            _ ≤ 1 + 2 * (r * 1) + r ^ 2 := by linarith
            _ ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
        have hden : δ * (1 + r ^ 2) ≤ ‖1 - u‖ ^ 2 := by
          have h1u : ‖1 - u‖ ^ 2 = (1 - u.re) ^ 2 + u.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
          rw [h1u, show (1 - u.re) ^ 2 + u.im ^ 2 = 1 - 2 * r * c + r ^ 2 by
            calc (1 - u.re) ^ 2 + u.im ^ 2 = 1 - 2 * u.re + (u.re ^ 2 + u.im ^ 2) := by ring
              _ = 1 - 2 * r * c + r ^ 2 := by rw [hnsq_u, hu_re]; ring]
          have hsq1 : 0 ≤ (1 + c) * (r - 1) ^ 2 / 2 :=
            div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) zero_le_two
          have hsq2 : 0 ≤ (1 - c) * r := mul_nonneg (by linarith) (norm_nonneg u)
          have hid : 1 - 2 * r * c + r ^ 2 =
              δ * (1 + r ^ 2) + (1 + c) * (r - 1) ^ 2 / 2 + (1 - c) * r := by
            dsimp [δ]; ring
          linarith
        have hden_pos : 0 < ‖1 - u‖ := by
          have hpos : 0 < ‖1 - u‖ ^ 2 := lt_of_lt_of_le (mul_pos hδ (by positivity)) hden
          nlinarith [norm_nonneg (1 - u)]
        have hratio : ‖(1 + u) / (1 - u)‖ ≤ Real.sqrt (2 / δ) := by
          rw [norm_div, ← Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _)), div_pow]
          refine Real.sqrt_le_sqrt ((div_le_div_iff₀ (sq_pos_of_pos hden_pos) hδ).mpr ?_)
          calc ‖1 + u‖ ^ 2 * δ ≤ (2 * (1 + r ^ 2)) * δ := mul_le_mul_of_nonneg_right hnum hδ.le
            _ = 2 * (δ * (1 + r ^ 2)) := by ring
            _ ≤ 2 * ‖1 - u‖ ^ 2 := mul_le_mul_of_nonneg_left hden zero_le_two
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
        have hmul : α * ‖(1 + u) / (1 - u)‖ ≤ α * Real.sqrt (2 / δ) :=
          mul_le_mul_of_nonneg_left hratio hα0.le
        linarith
  exact (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall)

/-- For `α ≠ 0`, `closure (circularLune α)` is infinite. -/
theorem closure_circularLune_infinite {α : ℝ} (hα : α ≠ 0) :
    (closure (circularLune α)).Infinite :=
  (circularLune_infinite hα).mono subset_closure

/-- For `0 < α`, `closure (circularLune α)` is invariant under negation `z ↦ -z`. -/
theorem closure_circularLune_neg_inv {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : z ∈ closure (circularLune α)) : -z ∈ closure (circularLune α) := by
  by_cases hza : z = (α : ℂ)
  · subst hza; exact circularLune_neg_vertex_mem_closure hα
  · obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hz
    exact mem_closure_of_tendsto hu_tend.neg
      ((hu_tend.eventually_ne hza).mono fun n hn ↦ circularLune_neg_inv_of_ne α (hu_mem n) hn)

/-- For any `α : ℝ`, `closure (circularLune α)` is invariant under complex conjugation. -/
theorem closure_circularLune_conj_inv (α : ℝ) {z : ℂ} (hz : z ∈ closure (circularLune α)) :
    star z ∈ closure (circularLune α) := by
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hz
  exact mem_closure_of_tendsto (continuous_star.continuousAt.tendsto.comp hu_tend)
    (Eventually.of_forall fun n ↦ circularLune_conj_inv α (hu_mem n))

/-- For `0 < α ≤ 2`, `T_{2n+l}^{\overline{C_\alpha}}(z) = z^l Q_n^\alpha(z^2)` (`l < 2`)
with `Q_n^\alpha` monic of degree `n` with real coefficients. -/
theorem closure_circularLune_chebyshevPoly_decomp {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (n : ℕ) {l : ℕ} (hl : l < 2) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧
      chebyshevPoly (closure (circularLune α)) (n * 2 + l) =
        Polynomial.X ^ l * (q.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ 2) := by
  refine lemma_3_1_real_coeffs (closure_circularLune_isCompact hα0 hα2)
    (closure_circularLune_infinite hα0.ne') (fun z hz ↦ closure_circularLune_conj_inv α hz)
    (by omega) (fun z hz ↦ ?_) n hl
  rw [show Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) = -1 by
      rw [show ((2 : ℕ) : ℂ) = 2 by rfl,
        show 2 * Real.pi * Complex.I / (2 : ℂ) = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I],
    neg_one_mul]
  exact closure_circularLune_neg_inv hα0 hz

/-! ### 4. Equipotential Hypocycloids (§3.2.2) -/

/-- Equipotential `m`-cusped hypocycloid `H_m^r` of level `r` (§3.2.2). -/
noncomputable def equipotentialHypocycloid (m : ℕ) (r : ℝ) : Set ℂ :=
  Set.range fun θ : ℝ ↦
    (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((m : ℤ) - 1)) / ((m : ℂ) - 1)

@[simp] theorem equipotentialHypocycloid_def (m : ℕ) (r : ℝ) :
    equipotentialHypocycloid m r =
      Set.range fun θ : ℝ ↦
        (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((m : ℤ) - 1)) / ((m : ℂ) - 1) := by
  unfold equipotentialHypocycloid; rfl

/-- For `1 ≤ m`, `equipotentialHypocycloid m r` is invariant under rotation by `exp (2πi / m)`. -/
theorem equipotentialHypocycloid_rot_inv {m : ℕ} (hm : 1 ≤ m) (r : ℝ) {z : ℂ}
    (hz : z ∈ equipotentialHypocycloid m r) :
    Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ equipotentialHypocycloid m r := by
  rcases hz with ⟨θ, rfl⟩
  dsimp only
  refine ⟨θ + 2 * Real.pi / (m : ℝ), ?_⟩
  dsimp only
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hωm : ω ^ (m : ℤ) = 1 := by
    rw [zpow_natCast, ← Complex.exp_nat_mul,
      show (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I by
        field_simp [hm_ne],
      Complex.exp_two_pi_mul_I]
  have hω_pow : ω ^ (-((m : ℤ) - 1)) = ω := by
    rw [show -((m : ℤ) - 1) = 1 - (m : ℤ) by ring, zpow_sub₀ hω_ne, zpow_one, hωm, div_one]
  have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi / (m : ℝ) : ℝ) : ℂ)) =
      ω * Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [show Complex.I * ((θ + 2 * Real.pi / (m : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I / (m : ℂ) + Complex.I * (θ : ℂ) by push_cast; ring,
      Complex.exp_add]
  rw [hexp, show (r : ℂ) * (ω * Complex.exp (Complex.I * (θ : ℂ))) =
      ω * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) by ring,
    mul_zpow, hω_pow]
  ring

/-- `equipotentialHypocycloid m r` is invariant under complex conjugation. -/
theorem equipotentialHypocycloid_conj_inv (m : ℕ) (r : ℝ) {z : ℂ}
    (hz : z ∈ equipotentialHypocycloid m r) :
    star z ∈ equipotentialHypocycloid m r := by
  rcases hz with ⟨θ, rfl⟩
  dsimp only
  refine ⟨-θ, ?_⟩
  dsimp only
  simp only [Complex.star_def, map_add, map_div₀, map_zpow₀, map_mul, Complex.conj_ofReal,
    map_sub, Complex.conj_natCast, map_one, ← Complex.exp_conj, Complex.conj_I,
    Complex.ofReal_neg]
  rw [show Complex.I * -(θ : ℂ) = -Complex.I * (θ : ℂ) by ring]

end Papers.arxiv_2405_05067
