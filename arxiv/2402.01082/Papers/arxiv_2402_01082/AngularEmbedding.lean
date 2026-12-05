module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Stevens, Emily Wenger, Cathy Li,
   Niklas Nolte, Eshika Saxena, François Charton, Kristin Lauter, "Salsa Fresca: Angular
   Embeddings and Pre-Training for ML Attacks on Learning With Errors", arXiv:2402.01082,
   https://arxiv.org/abs/2402.01082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01082.Defs
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry and `L₂` Decoding of the Angular Embedding (`arXiv:2402.01082`)

This module formalizes the mathematical properties of the angular embedding introduced in
Section 4.2 of *Salsa Fresca* (`arXiv:2402.01082`, `main.tex:416-435` and `main.tex:1121`):

- **Unit-circle representation, periodicity, and injectivity** (`main.tex:431-432`): every residue
  `a : ZMod q` maps onto the unit circle `‖angularEmbed q a‖ = 1`, agrees with the integer angle
  `2π (a + k q) / q`, and embeds injectively for `q ≠ 0`.
- **Modular continuity and Lee-distance monotonicity** (`main.tex:427, 1121`): exact chord length
  `‖φ(a) - φ(b)‖ = 2 sin (π · leeDist a b / q)`, translation invariance, symmetry
  `‖φ(0) - φ(1)‖ = ‖φ(0) - φ(-1)‖`, exact order-isomorphism with `leeDist`, and characterization
  of `{1, -1}` as the unique nearest neighbors of `0` on `φ(ZMod q)`.
- **Elliptic image under a linear projection `W_e : ℝ² → ℝ^d`** (`main.tex:432`): via the spectral
  theorem on the Gram operator `W† ∘ W`, any injective linear map `W` embeds the unit circle `S¹`
  as a genuine ellipse with orthonormal principal axes `v₀, v₁ ∈ ℝ^d` and semi-axis lengths
  `σ₀ ≥ σ₁ > 0`, preserving angular distances up to `[σ₁, σ₀]`.
- **`L₂` decoding and Bayes-optimal recovery under symmetric noise** (`main.tex:433-434`):
  nearest-neighbor `L₂` decoding maximizes inner product, the expected squared `L₂` loss admits an
  exact bias-variance decomposition minimized by `μ = ∑ p(b) • φ(b)`, and under any symmetric error
  distribution `p(-e) = p(e)` with positive circular attenuation `α = ∑ p(e) cos(2π e / q) > 0`,
  the Bayes-optimal prediction `α • φ(y₀)` decodes uniquely to the noiseless target `y₀`.

All declarations live in `namespace Papers.arxiv_2402_01082` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_01082

open scoped RealInnerProductSpace

/-! ## Helper Modular Angle Identities -/

private lemma exists_int_mul_sub_val {q : ℕ} [NeZero q] (a : ℤ) :
    ∃ m : ℤ, (a : ℝ) = ((a : ZMod q).val : ℝ) + (m : ℝ) * (q : ℝ) := by
  refine ⟨a / (q : ℤ), ?_⟩
  have hqpos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hmod_nonneg : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a (ne_of_gt hqpos)
  have hval : ((a : ZMod q).val : ℤ) = a % (q : ℤ) := by
    have h1 := ZMod.val_intCast (n := q) a
    have h2 : ((a % (q : ℤ)).toNat : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    omega
  have hdiv : a = a % (q : ℤ) + (a / (q : ℤ)) * (q : ℤ) := by
    have := Int.emod_add_mul_ediv a (q : ℤ)
    linarith
  have hcast : (a : ℝ) = ((a % (q : ℤ) : ℤ) : ℝ) + ((a / (q : ℤ) : ℤ) : ℝ) * (q : ℝ) := by
    exact_mod_cast hdiv
  rw [hcast, ← hval]
  norm_cast

private lemma sin_angularAngle_intCast {q : ℕ} [NeZero q] (a : ℤ) :
    Real.sin (2 * Real.pi * (a : ℝ) / (q : ℝ)) = Real.sin (angularAngle q (a : ZMod q)) := by
  obtain ⟨m, hm⟩ := exists_int_mul_sub_val (q := q) a
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hang :
      2 * Real.pi * (a : ℝ) / (q : ℝ) =
        angularAngle q (a : ZMod q) + (m : ℝ) * (2 * Real.pi) := by
    rw [angularAngle_eq, hm]
    field_simp [hqne]
  rw [hang, Real.sin_add_int_mul_two_pi]

private lemma cos_angularAngle_intCast {q : ℕ} [NeZero q] (a : ℤ) :
    Real.cos (2 * Real.pi * (a : ℝ) / (q : ℝ)) = Real.cos (angularAngle q (a : ZMod q)) := by
  obtain ⟨m, hm⟩ := exists_int_mul_sub_val (q := q) a
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hang :
      2 * Real.pi * (a : ℝ) / (q : ℝ) =
        angularAngle q (a : ZMod q) + (m : ℝ) * (2 * Real.pi) := by
    rw [angularAngle_eq, hm]
    field_simp [hqne]
  rw [hang, Real.cos_add_int_mul_two_pi]

private lemma angularAngle_add_sin {q : ℕ} [NeZero q] (a b : ZMod q) :
    Real.sin (angularAngle q (a + b)) =
      Real.sin (angularAngle q a) * Real.cos (angularAngle q b) +
      Real.cos (angularAngle q a) * Real.sin (angularAngle q b) := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hcast : ((a.val + b.val : ℤ) : ZMod q) = a + b := by
    simp
  have hsin := sin_angularAngle_intCast (q := q) (a.val + b.val : ℤ)
  rw [hcast] at hsin
  rw [← hsin]
  have hang :
      2 * Real.pi * ((a.val + b.val : ℤ) : ℝ) / (q : ℝ) =
        angularAngle q a + angularAngle q b := by
    rw [angularAngle_eq, angularAngle_eq]
    push_cast
    field_simp [hqne]
  rw [hang, Real.sin_add]

private lemma angularAngle_add_cos {q : ℕ} [NeZero q] (a b : ZMod q) :
    Real.cos (angularAngle q (a + b)) =
      Real.cos (angularAngle q a) * Real.cos (angularAngle q b) -
      Real.sin (angularAngle q a) * Real.sin (angularAngle q b) := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hcast : ((a.val + b.val : ℤ) : ZMod q) = a + b := by
    simp
  have hcos := cos_angularAngle_intCast (q := q) (a.val + b.val : ℤ)
  rw [hcast] at hcos
  rw [← hcos]
  have hang :
      2 * Real.pi * ((a.val + b.val : ℤ) : ℝ) / (q : ℝ) =
        angularAngle q a + angularAngle q b := by
    rw [angularAngle_eq, angularAngle_eq]
    push_cast
    field_simp [hqne]
  rw [hang, Real.cos_add]

private lemma angularAngle_neg_sin {q : ℕ} [NeZero q] (a : ZMod q) :
    Real.sin (angularAngle q (-a)) = -Real.sin (angularAngle q a) := by
  have hsin := sin_angularAngle_intCast (q := q) (-(a.val : ℤ))
  have hcast : (((-(a.val : ℤ)) : ℤ) : ZMod q) = -a := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast] at hsin
  rw [← hsin]
  have hang : 2 * Real.pi * ((-(a.val : ℤ) : ℤ) : ℝ) / (q : ℝ) = -angularAngle q a := by
    rw [angularAngle_eq]
    push_cast
    ring
  rw [hang, Real.sin_neg]

/-! ## Unit-Circle Geometry, Periodicity, and Lee-Distance Isometry (§4.2) -/

/-- Squared Euclidean norm of `angularEmbed q a` equals `1` (Section 4.2, `main.tex:432`). -/
theorem norm_angularEmbed_sq (q : ℕ) (a : ZMod q) : ‖angularEmbed q a‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [angularEmbed_zero, angularEmbed_one, Real.norm_eq_abs, sq_abs]
  exact Real.sin_sq_add_cos_sq (angularAngle q a)

/-- Every residue `a : ZMod q` maps onto the unit circle `‖angularEmbed q a‖ = 1` in `ℝ²`
(Section 4.2, `main.tex:431-432`). -/
theorem norm_angularEmbed (q : ℕ) (a : ZMod q) : ‖angularEmbed q a‖ = 1 := by
  have hsq := norm_angularEmbed_sq q a
  nlinarith [norm_nonneg (angularEmbed q a)]

/-- The integer-to-circle map `a ↦ (sin (2π a / q), cos (2π a / q))` is `q`-periodic and depends
only on `a` modulo `q` (Section 4.2, `main.tex:431`). -/
theorem angularEmbed_intCast_periodic {q : ℕ} [NeZero q] (a k : ℤ) :
    WithLp.toLp 2
      ![Real.sin (2 * Real.pi * ((a + k * q : ℤ) : ℝ) / (q : ℝ)),
        Real.cos (2 * Real.pi * ((a + k * q : ℤ) : ℝ) / (q : ℝ))] =
      angularEmbed q (a : ZMod q) := by
  ext i
  fin_cases i
  · change Real.sin (2 * Real.pi * ((a + k * q : ℤ) : ℝ) / (q : ℝ)) =
      angularEmbed q (a : ZMod q) 0
    rw [angularEmbed_zero, sin_angularAngle_intCast]
    have hcast : ((a + k * (q : ℤ) : ℤ) : ZMod q) = (a : ZMod q) := by simp
    rw [hcast]
  · change Real.cos (2 * Real.pi * ((a + k * q : ℤ) : ℝ) / (q : ℝ)) =
      angularEmbed q (a : ZMod q) 1
    rw [angularEmbed_one, cos_angularAngle_intCast]
    have hcast : ((a + k * (q : ℤ) : ℤ) : ZMod q) = (a : ZMod q) := by simp
    rw [hcast]

/-- Inner product between two angular embeddings equals `cos (2π · leeDist a b / q)`. -/
theorem inner_angularEmbed {q : ℕ} [NeZero q] (a b : ZMod q) :
    inner ℝ (angularEmbed q a) (angularEmbed q b) =
      Real.cos (2 * Real.pi * (leeDist a b : ℝ) / (q : ℝ)) := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hinner :
      inner ℝ (angularEmbed q a) (angularEmbed q b) =
        Real.cos (angularAngle q a - angularAngle q b) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, angularEmbed_zero, angularEmbed_one]
    rw [Real.cos_sub]
    ring
  rw [hinner]
  have hdiff :
      angularAngle q a - angularAngle q b =
        2 * Real.pi * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
    rw [angularAngle_eq, angularAngle_eq]
    push_cast
    ring
  rw [hdiff, cos_angularAngle_intCast]
  have hcast : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod q) = a - b := by simp
  rw [hcast, angularAngle_eq, leeDist_eq_min]
  by_cases hle : (a - b).val ≤ q - (a - b).val
  · rw [min_eq_left hle]
  · rw [min_eq_right (le_of_not_ge hle)]
    have hlt : (a - b).val ≤ q := le_of_lt (ZMod.val_lt (a - b))
    have hsub :
        2 * Real.pi * ((q - (a - b).val : ℕ) : ℝ) / (q : ℝ) =
          2 * Real.pi - 2 * Real.pi * ((a - b).val : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub hlt]
      field_simp [hqne]
    rw [hsub, Real.cos_two_pi_sub]

/-- Squared Euclidean chord length between two angular embeddings:
`‖φ(a) - φ(b)‖² = 4 sin²(π · leeDist a b / q)`. -/
theorem dist_angularEmbed_sq {q : ℕ} [NeZero q] (a b : ZMod q) :
    ‖angularEmbed q a - angularEmbed q b‖ ^ 2 =
      4 * Real.sin (Real.pi * (leeDist a b : ℝ) / (q : ℝ)) ^ 2 := by
  have h1 := norm_angularEmbed_sq q a
  have h2 := norm_angularEmbed_sq q b
  have hsub := norm_sub_sq_real (angularEmbed q a) (angularEmbed q b)
  rw [hsub, h1, h2, inner_angularEmbed]
  have h2θ :
      2 * Real.pi * (leeDist a b : ℝ) / (q : ℝ) =
        2 * (Real.pi * (leeDist a b : ℝ) / (q : ℝ)) := by
    ring
  rw [h2θ, Real.cos_two_mul']
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi * (leeDist a b : ℝ) / (q : ℝ))
  linarith

/-- Exact Euclidean chord-length formula for the angular embedding:
`‖φ(a) - φ(b)‖ = 2 sin (π · leeDist a b / q)` (Section 4.2, `main.tex:427, 431`). -/
theorem dist_angularEmbed_eq {q : ℕ} [NeZero q] (a b : ZMod q) :
    ‖angularEmbed q a - angularEmbed q b‖ =
      2 * Real.sin (Real.pi * (leeDist a b : ℝ) / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hlee : (leeDist a b : ℝ) ≤ (q : ℝ) / 2 := by
    have h1 : 2 * leeDist a b ≤ q := by
      have := leeDist_le_half a b
      omega
    have h2 : (2 : ℝ) * (leeDist a b : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
    linarith
  have hθ0 : 0 ≤ Real.pi * (leeDist a b : ℝ) / (q : ℝ) := by positivity
  have hθpi : Real.pi * (leeDist a b : ℝ) / (q : ℝ) ≤ Real.pi := by
    have : Real.pi * (leeDist a b : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hqpos (by positivity : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (leeDist a b : ℝ) / (q : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have hsq := dist_angularEmbed_sq a b
  nlinarith [norm_nonneg (angularEmbed q a - angularEmbed q b)]

/-- The angular embedding is translation-invariant on `ZMod q`. -/
theorem dist_angularEmbed_add_right {q : ℕ} [NeZero q] (a b c : ZMod q) :
    ‖angularEmbed q (a + c) - angularEmbed q (b + c)‖ =
      ‖angularEmbed q a - angularEmbed q b‖ := by
  rw [dist_angularEmbed_eq, dist_angularEmbed_eq, leeDist_add_right]

/-- The angular embedding is order-isomorphic to cyclic Lee distance on `ZMod q`:
`‖φ(a) - φ(b)‖ ≤ ‖φ(a') - φ(b')‖ ↔ leeDist a b ≤ leeDist a' b'`. -/
theorem dist_angularEmbed_le_iff_leeDist_le {q : ℕ} [NeZero q] (a b a' b' : ZMod q) :
    ‖angularEmbed q a - angularEmbed q b‖ ≤ ‖angularEmbed q a' - angularEmbed q b'‖ ↔
      leeDist a b ≤ leeDist a' b' := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hmem : ∀ x y : ZMod q,
      Real.pi * (leeDist x y : ℝ) / (q : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro x y
    have h1 : 2 * leeDist x y ≤ q := by
      have := leeDist_le_half x y
      omega
    have h2 : (2 : ℝ) * (leeDist x y : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
    constructor
    · have : 0 ≤ Real.pi * (leeDist x y : ℝ) / (q : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hqpos (by positivity : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
  rw [dist_angularEmbed_eq, dist_angularEmbed_eq]
  constructor
  · intro h
    have hsin :
        Real.sin (Real.pi * (leeDist a b : ℝ) / (q : ℝ)) ≤
          Real.sin (Real.pi * (leeDist a' b' : ℝ) / (q : ℝ)) := by
      linarith
    have harg :
        Real.pi * (leeDist a b : ℝ) / (q : ℝ) ≤
          Real.pi * (leeDist a' b' : ℝ) / (q : ℝ) :=
      (Real.strictMonoOn_sin.le_iff_le (hmem a b) (hmem a' b')).mp hsin
    have hcast : (leeDist a b : ℝ) ≤ (leeDist a' b' : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right harg (le_of_lt hqpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hqpos), div_mul_cancel₀ _ (ne_of_gt hqpos)] at hmul
      exact le_of_mul_le_mul_left hmul Real.pi_pos
    exact_mod_cast hcast
  · intro h
    have harg :
        Real.pi * (leeDist a b : ℝ) / (q : ℝ) ≤
          Real.pi * (leeDist a' b' : ℝ) / (q : ℝ) := by
      have hcast : (leeDist a b : ℝ) ≤ (leeDist a' b' : ℝ) := by exact_mod_cast h
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcast (le_of_lt Real.pi_pos)) (le_of_lt hqpos)
    have hsin :=
      (Real.strictMonoOn_sin.le_iff_le (hmem a b) (hmem a' b')).mpr harg
    linarith

/-- The angular embedding is injective on `ZMod q` for every nonzero modulus `q`, representing all
`q` residues faithfully with a single token (Section 4.2, `main.tex:430-432`). -/
theorem angularEmbed_injective (q : ℕ) [NeZero q] : Function.Injective (angularEmbed q) := by
  intro a b hab
  have hle : ‖angularEmbed q a - angularEmbed q b‖ ≤ ‖angularEmbed q a - angularEmbed q a‖ := by
    simp [hab]
  have hlee := (dist_angularEmbed_le_iff_leeDist_le a b a a).mp hle
  have h0 : leeDist a a = 0 := leeDist_eq_zero.mpr rfl
  rw [h0, Nat.le_zero] at hlee
  exact leeDist_eq_zero.mp hlee

/-- Modular wrap-around symmetry: `0` is equidistant to `1` and `q - 1` (`-1 : ZMod q`) under the
angular embedding for every `q ≥ 2`, with exact chord distance `2 sin (π / q)`
(Section 4.2, `main.tex:427`; Appendix F, `main.tex:1121`). -/
theorem dist_angularEmbed_zero_one_eq_neg_one {q : ℕ} (hq : 2 ≤ q) :
    ‖angularEmbed q 0 - angularEmbed q 1‖ = 2 * Real.sin (Real.pi / (q : ℝ)) ∧
    ‖angularEmbed q 0 - angularEmbed q (-1)‖ = 2 * Real.sin (Real.pi / (q : ℝ)) := by
  have : NeZero q := ⟨by omega⟩
  have h1 : leeDist (0 : ZMod q) 1 = 1 := by
    rw [leeDist_zero_left, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hn1 : leeDist (0 : ZMod q) (-1) = 1 := by
    rw [leeDist_zero_left, ZMod.natAbs_valMinAbs_neg, ← leeDist_zero_left, h1]
  rw [dist_angularEmbed_eq, dist_angularEmbed_eq, h1, hn1]
  simp

/-- For `q ≥ 2`, the residues `1` and `-1` (`q - 1`) are the unique nearest nonzero neighbors of
`0` under the angular embedding (Section 4.2, `main.tex:427`; Appendix F, `main.tex:1121`). -/
theorem angularEmbed_nearest_neighbors_zero {q : ℕ} (hq : 2 ≤ q) {a : ZMod q} (ha : a ≠ 0) :
    ‖angularEmbed q 0 - angularEmbed q 1‖ ≤ ‖angularEmbed q 0 - angularEmbed q a‖ ∧
    (‖angularEmbed q 0 - angularEmbed q a‖ = ‖angularEmbed q 0 - angularEmbed q 1‖ ↔
      a = 1 ∨ a = -1) := by
  have : NeZero q := ⟨by omega⟩
  have h1 : leeDist (0 : ZMod q) 1 = 1 := by
    rw [leeDist_zero_left, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hpos : 1 ≤ leeDist (0 : ZMod q) a := by
    have hne0 : leeDist (0 : ZMod q) a ≠ 0 := fun h0 ↦ ha (leeDist_eq_zero.mp h0).symm
    omega
  constructor
  · exact (dist_angularEmbed_le_iff_leeDist_le 0 1 0 a).mpr (by rw [h1]; exact hpos)
  · constructor
    · intro hEq
      have hle : leeDist (0 : ZMod q) a ≤ leeDist (0 : ZMod q) 1 :=
        (dist_angularEmbed_le_iff_leeDist_le 0 a 0 1).mp (le_of_eq hEq)
      have ha1 : leeDist (0 : ZMod q) a = 1 := le_antisymm (by rw [h1] at hle; exact hle) hpos
      have hval : a.valMinAbs.natAbs = (1 : ZMod q).valMinAbs.natAbs := by
        rw [← leeDist_zero_left, ← leeDist_zero_left, ha1, h1]
      exact ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp hval
    · rintro (rfl | rfl)
      · rfl
      · obtain ⟨hA, hB⟩ := dist_angularEmbed_zero_one_eq_neg_one hq
        rw [hA, hB]

/-! ## Elliptic Image under Learned Linear Projection `W_e` (§4.2, `main.tex:432`) -/

/-- Any injective linear projection `W : ℝ² →ₗ[ℝ] ℝ^d` maps the unit circle `S¹ ⊂ ℝ²` onto a
genuine ellipse in `ℝ^d` with orthonormal principal axes `v 0, v 1` and semi-axis lengths
`σ 0 ≥ σ 1 > 0`, and preserves Euclidean distances up to `[σ 1, σ 0]`
(Section 4.2, `main.tex:432`). -/
theorem linearImage_unitCircle_isEllipse {d : ℕ}
    (W : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hW : Function.Injective W) :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin d)) (σ : Fin 2 → ℝ),
      Orthonormal ℝ v ∧
      0 < σ 1 ∧ σ 1 ≤ σ 0 ∧
      (∀ y : EuclideanSpace ℝ (Fin d),
        (∃ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 ∧ W x = y) ↔
          (y = inner ℝ (v 0) y • v 0 + inner ℝ (v 1) y • v 1 ∧
            (inner ℝ (v 0) y / σ 0) ^ 2 + (inner ℝ (v 1) y / σ 1) ^ 2 = 1)) ∧
      (∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
        σ 1 * ‖x₁ - x₂‖ ≤ ‖W x₁ - W x₂‖ ∧ ‖W x₁ - W x₂‖ ≤ σ 0 * ‖x₁ - x₂‖) := by
  let G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.adjoint W ∘ₗ W
  have hGsym : G.IsSymmetric := by
    intro x y
    simp only [G, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right]
  have hGpos : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → 0 < inner ℝ x (G x) := by
    intro x hx
    have hinner : inner ℝ x (G x) = ‖W x‖ ^ 2 := by
      simp only [G, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    rw [hinner]
    have hWx : W x ≠ 0 := fun h0 ↦ hx (hW (h0.trans (map_zero W).symm))
    exact sq_pos_of_pos (norm_pos_iff.mpr hWx)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
    finrank_euclideanSpace_fin
  let u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    hGsym.eigenvectorBasis hfin
  let lam : Fin 2 → ℝ := hGsym.eigenvalues hfin
  have hlam_pos : ∀ i : Fin 2, 0 < lam i := fun i ↦ by
    have heig := hGsym.hasEigenvalue_eigenvalues hfin i
    exact eigenvalue_pos_of_pos heig (fun x hx ↦ by simpa using hGpos x hx)
  have hlam_anti : lam 1 ≤ lam 0 := hGsym.eigenvalues_antitone hfin (by decide)
  let σ : Fin 2 → ℝ := fun i ↦ Real.sqrt (lam i)
  have hσ_pos : ∀ i : Fin 2, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hlam_pos i)
  have hσ_sq : ∀ i : Fin 2, σ i ^ 2 = lam i := fun i ↦ Real.sq_sqrt (le_of_lt (hlam_pos i))
  obtain ⟨v, hv_def⟩ : ∃ v : Fin 2 → EuclideanSpace ℝ (Fin d),
      ∀ i : Fin 2, v i = (σ i)⁻¹ • W (u i) := ⟨fun i ↦ (σ i)⁻¹ • W (u i), fun _ ↦ rfl⟩
  have hWu : ∀ i : Fin 2, W (u i) = σ i • v i := fun i ↦ by
    rw [hv_def i, smul_smul, mul_inv_cancel₀ (ne_of_gt (hσ_pos i)), one_smul]
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hinner : inner ℝ (W (u i)) (W (u j)) = lam j * inner ℝ (u i) (u j) := by
      have h1 : inner ℝ (W (u i)) (W (u j)) = inner ℝ (u i) (G (u j)) := by
        simp only [G, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      have h2 : G (u j) = lam j • u j := hGsym.apply_eigenvectorBasis hfin j
      rw [h1, h2, inner_smul_right]
    rw [hv_def i, hv_def j]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, hinner]
    rw [orthonormal_iff_ite.mp u.orthonormal i j]
    split_ifs with hij
    · subst hij
      rw [mul_one, ← hσ_sq i]
      have hne : σ i ≠ 0 := ne_of_gt (hσ_pos i)
      field_simp [hne]
    · simp
  have hv00 : inner ℝ (v 0) (v 0) = 1 := (orthonormal_iff_ite.mp hv_ortho 0 0).trans (by simp)
  have hv11 : inner ℝ (v 1) (v 1) = 1 := (orthonormal_iff_ite.mp hv_ortho 1 1).trans (by simp)
  have hv01 : inner ℝ (v 0) (v 1) = 0 := (orthonormal_iff_ite.mp hv_ortho 0 1).trans (by simp)
  have hv10 : inner ℝ (v 1) (v 0) = 0 := (orthonormal_iff_ite.mp hv_ortho 1 0).trans (by simp)
  have hW_expand : ∀ x : EuclideanSpace ℝ (Fin 2),
      W x = (σ 0 * u.repr x 0) • v 0 + (σ 1 * u.repr x 1) • v 1 := fun x ↦ by
    have hx : x = u.repr x 0 • u 0 + u.repr x 1 • u 1 := by
      have := (u.sum_repr x).symm
      rw [Fin.sum_univ_two] at this
      exact this
    calc
      W x = W (u.repr x 0 • u 0 + u.repr x 1 • u 1) := by rw [← hx]
      _ = u.repr x 0 • W (u 0) + u.repr x 1 • W (u 1) := by rw [map_add, map_smul, map_smul]
      _ = (σ 0 * u.repr x 0) • v 0 + (σ 1 * u.repr x 1) • v 1 := by
        rw [hWu 0, hWu 1, smul_smul, smul_smul, mul_comm (u.repr x 0), mul_comm (u.repr x 1)]
  have hnorm_x : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ 2 = (u.repr x 0) ^ 2 + (u.repr x 1) ^ 2 := fun x ↦ by
    have h1 : ‖u.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [u.repr.norm_map]
    rw [← h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  have hnorm_Wx : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖W x‖ ^ 2 = (σ 0 * u.repr x 0) ^ 2 + (σ 1 * u.repr x 1) ^ 2 := fun x ↦ by
    rw [hW_expand x, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hv_ortho.1, mul_one, inner_smul_left,
      inner_smul_right, conj_trivial, hv01, mul_zero, add_zero, mul_pow, sq_abs]
  refine ⟨v, σ, hv_ortho, hσ_pos 1, Real.sqrt_le_sqrt hlam_anti, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨x, hx1, rfl⟩
      have hc0 : inner ℝ (v 0) (W x) = σ 0 * u.repr x 0 := by
        rw [hW_expand x, inner_add_right, inner_smul_right, inner_smul_right, hv00, hv01]
        ring
      have hc1 : inner ℝ (v 1) (W x) = σ 1 * u.repr x 1 := by
        rw [hW_expand x, inner_add_right, inner_smul_right, inner_smul_right, hv10, hv11]
        ring
      refine ⟨?_, ?_⟩
      · rw [hc0, hc1, ← hW_expand x]
      · rw [hc0, hc1, mul_div_cancel_left₀ _ (ne_of_gt (hσ_pos 0)),
          mul_div_cancel_left₀ _ (ne_of_gt (hσ_pos 1)), ← hnorm_x x, hx1, one_pow]
    · rintro ⟨hy_span, hy_eq⟩
      let c0 : ℝ := inner ℝ (v 0) y / σ 0
      let c1 : ℝ := inner ℝ (v 1) y / σ 1
      let x : EuclideanSpace ℝ (Fin 2) := c0 • u 0 + c1 • u 1
      have hrx0 : u.repr x 0 = c0 := by
        simp [x, map_add, map_smul]
      have hrx1 : u.repr x 1 = c1 := by
        simp [x, map_add, map_smul]
      refine ⟨x, ?_, ?_⟩
      · have hxsq : ‖x‖ ^ 2 = 1 := by
          rw [hnorm_x x, hrx0, hrx1]
          exact hy_eq
        nlinarith [norm_nonneg x]
      · rw [hW_expand x, hrx0, hrx1]
        simp only [c0, c1, mul_div_cancel₀ _ (ne_of_gt (hσ_pos 0)),
          mul_div_cancel₀ _ (ne_of_gt (hσ_pos 1))]
        exact hy_span.symm
  · intro x₁ x₂
    have hdiff : W x₁ - W x₂ = W (x₁ - x₂) := (map_sub W x₁ x₂).symm
    rw [hdiff]
    have hσ_le : σ 1 ≤ σ 0 := Real.sqrt_le_sqrt hlam_anti
    have hσ1_nn : 0 ≤ σ 1 := le_of_lt (hσ_pos 1)
    have hσ0_nn : 0 ≤ σ 0 := le_of_lt (hσ_pos 0)
    have hσ_sq_le : σ 1 ^ 2 ≤ σ 0 ^ 2 := by nlinarith
    have hsq_lo : (σ 1 * ‖x₁ - x₂‖) ^ 2 ≤ ‖W (x₁ - x₂)‖ ^ 2 := by
      rw [mul_pow, hnorm_x (x₁ - x₂), hnorm_Wx (x₁ - x₂), mul_pow, mul_pow]
      nlinarith [sq_nonneg (u.repr (x₁ - x₂) 0), sq_nonneg (u.repr (x₁ - x₂) 1), hσ_sq_le]
    have hsq_hi : ‖W (x₁ - x₂)‖ ^ 2 ≤ (σ 0 * ‖x₁ - x₂‖) ^ 2 := by
      rw [mul_pow, hnorm_x (x₁ - x₂), hnorm_Wx (x₁ - x₂), mul_pow, mul_pow]
      nlinarith [sq_nonneg (u.repr (x₁ - x₂) 0), sq_nonneg (u.repr (x₁ - x₂) 1), hσ_sq_le]
    constructor
    · nlinarith [norm_nonneg (W (x₁ - x₂)), mul_nonneg hσ1_nn (norm_nonneg (x₁ - x₂))]
    · nlinarith [norm_nonneg (W (x₁ - x₂)), mul_nonneg hσ0_nn (norm_nonneg (x₁ - x₂))]

/-- Corollary for `angularLinearEmbed`: any injective linear projection `W` maps every angular
codeword `angularLinearEmbed W q a` onto the ellipse `W(S¹)` and preserves pairwise Lee chord
distances up to `[σ 1, σ 0]` (Section 4.2, `main.tex:432`). -/
theorem angularLinearEmbed_bilipschitz {d q : ℕ} [NeZero q]
    (W : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hW : Function.Injective W) :
    ∃ σ₁ σ₀ : ℝ, 0 < σ₁ ∧ σ₁ ≤ σ₀ ∧
      ∀ a b : ZMod q,
        σ₁ * (2 * Real.sin (Real.pi * (leeDist a b : ℝ) / (q : ℝ))) ≤
          ‖angularLinearEmbed W q a - angularLinearEmbed W q b‖ ∧
        ‖angularLinearEmbed W q a - angularLinearEmbed W q b‖ ≤
          σ₀ * (2 * Real.sin (Real.pi * (leeDist a b : ℝ) / (q : ℝ))) := by
  obtain ⟨_, σ, _, hσ1, hσle, _, hbilip⟩ := linearImage_unitCircle_isEllipse W hW
  refine ⟨σ 1, σ 0, hσ1, hσle, fun a b ↦ ?_⟩
  rw [angularLinearEmbed_eq, angularLinearEmbed_eq, ← dist_angularEmbed_eq a b]
  exact hbilip (angularEmbed q a) (angularEmbed q b)

/-! ## `L₂` Loss Decoding and Bayes-Optimal Recovery under Symmetric Noise (§4.2) -/

/-- For any model prediction `pred : ℝ²`, minimizing `angularL2Loss` over `b : ZMod q` is
equivalent to maximizing the inner product `⟪pred, angularEmbed q b⟫`
(Section 4.2, `main.tex:433-434`). -/
theorem angularL2Loss_le_iff_inner_ge {q : ℕ} (pred : EuclideanSpace ℝ (Fin 2))
    (b₁ b₂ : ZMod q) :
    angularL2Loss q pred b₁ ≤ angularL2Loss q pred b₂ ↔
      inner ℝ pred (angularEmbed q b₂) ≤ inner ℝ pred (angularEmbed q b₁) := by
  rw [angularL2Loss_eq_norm, angularL2Loss_eq_norm]
  have h1 : ‖pred - angularEmbed q b₁‖ ^ 2 =
      ‖pred‖ ^ 2 - 2 * inner ℝ pred (angularEmbed q b₁) + 1 := by
    rw [norm_sub_sq_real, norm_angularEmbed_sq]
  have h2 : ‖pred - angularEmbed q b₂‖ ^ 2 =
      ‖pred‖ ^ 2 - 2 * inner ℝ pred (angularEmbed q b₂) + 1 := by
    rw [norm_sub_sq_real, norm_angularEmbed_sq]
  constructor
  · intro hle
    have hsq : ‖pred - angularEmbed q b₁‖ ^ 2 ≤ ‖pred - angularEmbed q b₂‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  · intro hin
    have hsq : ‖pred - angularEmbed q b₁‖ ^ 2 ≤ ‖pred - angularEmbed q b₂‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (pred - angularEmbed q b₁), norm_nonneg (pred - angularEmbed q b₂)]

/-- Bias–variance decomposition of expected squared `L₂` loss on `S¹`: for any normalized weights
`p : ZMod q → ℝ` (`∑ b, p b = 1`), the expected squared `L₂` loss at `pred` decomposes as
`‖pred - μ‖² + ∑ b, p b * ‖φ(b) - μ‖²`, where `μ = ∑ b, p b • φ(b)` is the unique global
minimizer (Section 4.2, `main.tex:434`). -/
theorem expected_angularL2SqLoss_eq {q : ℕ} [NeZero q] (p : ZMod q → ℝ)
    (hp : ∑ b : ZMod q, p b = 1) (pred : EuclideanSpace ℝ (Fin 2)) :
    let μ : EuclideanSpace ℝ (Fin 2) := ∑ b : ZMod q, p b • angularEmbed q b
    ∑ b : ZMod q, p b * angularL2SqLoss q pred b =
      ‖pred - μ‖ ^ 2 + ∑ b : ZMod q, p b * ‖angularEmbed q b - μ‖ ^ 2 := by
  intro μ
  have hcross : ∑ b : ZMod q, p b * inner ℝ (pred - μ) (μ - angularEmbed q b) = 0 := by
    calc
      ∑ b : ZMod q, p b * inner ℝ (pred - μ) (μ - angularEmbed q b)
        = ∑ b : ZMod q, inner ℝ (pred - μ) (p b • (μ - angularEmbed q b)) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [inner_smul_right]
      _ = inner ℝ (pred - μ) (∑ b : ZMod q, p b • (μ - angularEmbed q b)) := by
            rw [inner_sum]
      _ = inner ℝ (pred - μ) ((∑ b : ZMod q, p b) • μ - ∑ b : ZMod q, p b • angularEmbed q b) := by
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      _ = inner ℝ (pred - μ) 0 := by
            rw [hp, one_smul, sub_self]
      _ = 0 := inner_zero_right _
  have hterm : ∀ b : ZMod q,
      p b * angularL2SqLoss q pred b =
        p b * ‖pred - μ‖ ^ 2 +
        2 * (p b * inner ℝ (pred - μ) (μ - angularEmbed q b)) +
        p b * ‖angularEmbed q b - μ‖ ^ 2 := fun b ↦ by
    rw [angularL2SqLoss_eq_sq, angularL2Loss_eq_norm]
    have hsplit : pred - angularEmbed q b = (pred - μ) + (μ - angularEmbed q b) := by abel
    have hnorm : ‖μ - angularEmbed q b‖ = ‖angularEmbed q b - μ‖ := norm_sub_rev _ _
    rw [hsplit, norm_add_sq_real, hnorm]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp, one_mul, hcross,
    mul_zero, add_zero]

/-- Under any symmetric modular error distribution `p(-e) = p(e)` around `0`, the Bayes-optimal
`L₂` predictor `∑ e, p e • φ(y₀ + e)` points in the exact direction of the noiseless codeword
`φ(y₀)` with attenuation factor `α = ∑ e, p e * cos (2π e / q)`. -/
theorem expected_angularEmbed_symmetric_noise {q : ℕ} [NeZero q] (p : ZMod q → ℝ)
    (hsym : ∀ e : ZMod q, p (-e) = p e) (y₀ : ZMod q) :
    ∑ e : ZMod q, p e • angularEmbed q (y₀ + e) =
      (∑ e : ZMod q, p e * Real.cos (angularAngle q e)) • angularEmbed q y₀ := by
  have hsin_zero : ∑ e : ZMod q, p e * Real.sin (angularAngle q e) = 0 := by
    have hneg :
        ∑ e : ZMod q, p e * Real.sin (angularAngle q e) =
          ∑ e : ZMod q, p (-e) * Real.sin (angularAngle q (-e)) :=
      (Equiv.sum_comp (Equiv.neg (ZMod q))
        (fun e ↦ p e * Real.sin (angularAngle q e))).symm
    have hneg2 :
        ∑ e : ZMod q, p (-e) * Real.sin (angularAngle q (-e)) =
          -(∑ e : ZMod q, p e * Real.sin (angularAngle q e)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hsym e, angularAngle_neg_sin]
      ring
    linarith
  ext i
  rw [PiLp.smul_apply, smul_eq_mul]
  have hsum_coord :
      (∑ e : ZMod q, p e • angularEmbed q (y₀ + e)) i =
        ∑ e : ZMod q, p e * angularEmbed q (y₀ + e) i := by
    simp
  rw [hsum_coord]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, angularEmbed_zero]
    calc
      ∑ e : ZMod q, p e * Real.sin (angularAngle q (y₀ + e))
        = ∑ e : ZMod q,
            (Real.sin (angularAngle q y₀) * (p e * Real.cos (angularAngle q e)) +
             Real.cos (angularAngle q y₀) * (p e * Real.sin (angularAngle q e))) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [angularAngle_add_sin]
            ring
      _ = Real.sin (angularAngle q y₀) * (∑ e : ZMod q, p e * Real.cos (angularAngle q e)) +
          Real.cos (angularAngle q y₀) * (∑ e : ZMod q, p e * Real.sin (angularAngle q e)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ e : ZMod q, p e * Real.cos (angularAngle q e)) * Real.sin (angularAngle q y₀) := by
            rw [hsin_zero, mul_zero, add_zero, mul_comm]
  · simp only [Fin.mk_one, Fin.isValue, angularEmbed_one]
    calc
      ∑ e : ZMod q, p e * Real.cos (angularAngle q (y₀ + e))
        = ∑ e : ZMod q,
            (Real.cos (angularAngle q y₀) * (p e * Real.cos (angularAngle q e)) -
             Real.sin (angularAngle q y₀) * (p e * Real.sin (angularAngle q e))) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [angularAngle_add_cos]
            ring
      _ = Real.cos (angularAngle q y₀) * (∑ e : ZMod q, p e * Real.cos (angularAngle q e)) -
          Real.sin (angularAngle q y₀) * (∑ e : ZMod q, p e * Real.sin (angularAngle q e)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ e : ZMod q, p e * Real.cos (angularAngle q e)) * Real.cos (angularAngle q y₀) := by
            rw [hsin_zero, mul_zero, sub_zero, mul_comm]

/-- Whenever the circular attenuation `α > 0`, the unique nearest-neighbor `L₂` decoding of the
Bayes-optimal predictor `α • angularEmbed q y₀` recovers the exact noiseless target `y₀`. -/
theorem bayesOptimal_decodes_noiseless_target {q : ℕ} [NeZero q] {α : ℝ} (hα : 0 < α)
    (y₀ b : ZMod q) :
    angularL2Loss q (α • angularEmbed q y₀) y₀ ≤ angularL2Loss q (α • angularEmbed q y₀) b ∧
    (angularL2Loss q (α • angularEmbed q y₀) b = angularL2Loss q (α • angularEmbed q y₀) y₀ ↔
      b = y₀) := by
  have hinner_self : inner ℝ (α • angularEmbed q y₀) (angularEmbed q y₀) = α := by
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, norm_angularEmbed_sq, mul_one]
  have hinner_b : inner ℝ (α • angularEmbed q y₀) (angularEmbed q b) =
      α * Real.cos (2 * Real.pi * (leeDist y₀ b : ℝ) / (q : ℝ)) := by
    rw [inner_smul_left, conj_trivial, inner_angularEmbed]
  have hcos_le : Real.cos (2 * Real.pi * (leeDist y₀ b : ℝ) / (q : ℝ)) ≤ 1 :=
    Real.cos_le_one _
  constructor
  · rw [angularL2Loss_le_iff_inner_ge, hinner_self, hinner_b]
    nlinarith
  · constructor
    · intro hEq
      have hle := (angularL2Loss_le_iff_inner_ge (α • angularEmbed q y₀) b y₀).mp (le_of_eq hEq)
      rw [hinner_self, hinner_b] at hle
      have hcos1 : Real.cos (2 * Real.pi * (leeDist y₀ b : ℝ) / (q : ℝ)) = 1 := by
        nlinarith
      have hsq : ‖angularEmbed q y₀ - angularEmbed q b‖ ^ 2 = 0 := by
        have hsub := norm_sub_sq_real (angularEmbed q y₀) (angularEmbed q b)
        rw [hsub, norm_angularEmbed_sq, norm_angularEmbed_sq, inner_angularEmbed, hcos1]
        ring
      have h0 : angularEmbed q y₀ = angularEmbed q b :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      exact (angularEmbed_injective q h0).symm
    · rintro rfl
      rfl

/-- Unconditional non-degenerate witness inhabiting an injective linear embedding
`W : ℝ² →ₗ[ℝ] ℝ³` (anisotropic ellipse with axes `2` and `3`) and a nontrivial symmetric modular
noise distribution `p` on `ZMod 5` with strictly positive circular attenuation
`α = ∑ e, p e * cos (2π e / 5) > 0`. -/
theorem angularEmbedding_nondegenerate_witness :
    ∃ (W : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (p : ZMod 5 → ℝ),
      Function.Injective W ∧
      (∑ e : ZMod 5, p e = 1) ∧
      (∀ e : ZMod 5, p (-e) = p e) ∧
      p 1 ≠ 0 ∧
      0 < ∑ e : ZMod 5, p e * Real.cos (angularAngle 5 e) := by
  let W : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![2 * x 0, 3 * x 1, 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.add_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          ring
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply,
            smul_eq_mul, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] <;>
          ring }
  let p : ZMod 5 → ℝ := fun e ↦
    match e.val with
    | 0 => 1 / 2
    | 1 => 1 / 4
    | 4 => 1 / 4
    | _ => 0
  have hWinj : Function.Injective W := by
    intro x y hxy
    have h0 : 2 * x 0 = 2 * y 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hxy
    have h1 : 3 * x 1 = 3 * y 1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hxy
    ext i
    fin_cases i
    · change x 0 = y 0
      linarith
    · change x 1 = y 1
      linarith
  have huniv5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  have hsum5 : ∀ g : ZMod 5 → ℝ, ∑ e : ZMod 5, g e = g 0 + g 1 + g 2 + g 3 + g 4 := fun g ↦ by
    rw [huniv5]
    have h0 : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
    have h1 : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) := by decide
    have h2 : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
    have h3 : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_singleton]
    ring
  have hp0 : p 0 = 1 / 2 := rfl
  have hp1 : p 1 = 1 / 4 := rfl
  have hp2 : p 2 = 0 := rfl
  have hp3 : p 3 = 0 := rfl
  have hp4 : p 4 = 1 / 4 := rfl
  have hsum1 : ∑ e : ZMod 5, p e = 1 := by
    rw [hsum5, hp0, hp1, hp2, hp3, hp4]
    norm_num
  have hsym : ∀ e : ZMod 5, p (-e) = p e := by
    intro e
    fin_cases e <;> rfl
  have hp1_ne : p 1 ≠ 0 := by
    rw [hp1]
    norm_num
  have hα : 0 < ∑ e : ZMod 5, p e * Real.cos (angularAngle 5 e) := by
    rw [hsum5, hp0, hp1, hp2, hp3, hp4]
    have h0 : angularAngle 5 (0 : ZMod 5) = 0 := by rw [angularAngle_eq]; simp
    have h1 : angularAngle 5 (1 : ZMod 5) = 2 * Real.pi / 5 := by
      rw [angularAngle_eq]
      have hv : (1 : ZMod 5).val = 1 := by decide
      rw [hv]
      ring
    have h4 : Real.cos (angularAngle 5 (4 : ZMod 5)) = Real.cos (2 * Real.pi / 5) := by
      have h4neg : (4 : ZMod 5) = -(1 : ZMod 5) := by decide
      rw [h4neg]
      have hcos := cos_angularAngle_intCast (q := 5) (-1 : ℤ)
      have hcast : ((-1 : ℤ) : ZMod 5) = -(1 : ZMod 5) := by simp
      rw [hcast] at hcos
      rw [← hcos]
      have hang : 2 * Real.pi * ((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = -(2 * Real.pi / 5) := by
        push_cast; ring
      rw [hang, Real.cos_neg]
    have hcos_pos : 0 < Real.cos (2 * Real.pi / 5) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]
    rw [h0, h1, h4, Real.cos_zero]
    linarith
  exact ⟨W, p, hWinj, hsum1, hsym, hp1_ne, hα⟩

end Papers.arxiv_2402_01082
