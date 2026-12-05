module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayobami Olajube, Koto Omiloli, Satish
   Vedula, Olugbenga Anubi, "Decentralized Droop-based Finite-Control-Set Model Predictive
   Control of Inverter-based Resources in Islanded AC Microgrid", arXiv:2407.07281,
   https://arxiv.org/abs/2407.07281. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Three-Phase Two-Level Inverter Switching Vectors and Hexagon Covering Geometry

This module formalizes the three-phase, two-level inverter switching state map from
`(S_a, S_b, S_c) ∈ {0, 1}³` to space vectors in the stationary `(α, β)` / `(d, q)` plane, the
resulting 7-point regular hexagon control set $\mathcal{U}$ for one and $n$ parallel inverters,
and the exact covering radius connecting the finite control set to the quantization error
bound $\epsilon$.

## Main declarations

- `switchingComplex`, `switchingComplex_def`, `switchingComplex_re`, `switchingComplex_im`:
  complex space-vector map $S_{abc}$ and its explicit real and imaginary parts.
- `switchingComplex_zero_zero_zero`, `switchingComplex_one_one_one`,
  `switchingComplex_one_zero_zero`, `switchingComplex_one_one_zero`,
  `switchingComplex_zero_one_zero`, `switchingComplex_zero_one_one`,
  `switchingComplex_zero_zero_one`, `switchingComplex_one_zero_one`: explicit complex values at
  all eight switching states.
- `switchingVec2`, `switchingVec2_def`, `switchingVec2_apply`, `switchingVec2_smul_one`, and the
  eight explicit vector evaluations `switchingVec2_zero_zero_zero` through
  `switchingVec2_one_zero_one`.
- `inverterSwitchingSet`, `inverterSwitchingSet_def`, `mem_inverterSwitchingSet_iff`,
  `inverterSwitchingSet_eq_image`, `inverterSwitchingSet_nonempty`,
  `norm_switchingVec2_zero_states`, `norm_switchingVec2_active`, `card_inverterSwitchingSet`:
  finite control set of a single inverter, vector norms, and exact cardinality $7$ when
  $V_{\mathrm{dc}} \ne 0$.
- `multiSwitchingVec`, `multiInverterSwitchingSet`, `multiInverterSwitchingSet_nonempty`,
  `card_multiInverterSwitchingSet`, `inverterSlice`, `norm_sq_eq_sum_norm_sq_inverterSlice`,
  `norm_inverterSlice_le`: $n$-inverter stacked finite control set in
  `EuclideanSpace ℝ (Fin 2 × Fin n)` of cardinality $7^n$ when $V_{\mathrm{dc}} \ne 0$.
- `isCompact_convexHull_inverterSwitchingSet`, `mem_convexHull_inverterSwitchingSet_iff`,
  `closedBall_subset_convexHull_inverterSwitchingSet`,
  `exists_switchingVec_dist_le_of_mem_convexHull`, `exists_switchingVec_dist_le_of_norm_le`,
  `exists_mem_closedBall_forall_dist_ge`: exact regular-hexagon characterization, inscribed-disk
  inclusion (`‖u‖ ≤ Vdc / √3`), and sharp covering radius `(2 / (3 * √3)) * Vdc` on both the
  hexagon and its inscribed disk.
- `exists_multiSwitchingVec_dist_le`,
  `exists_multiSwitchingVec_dist_le_of_slice_mem_convexHull`,
  `exists_multiSwitchingVec_dist_le_of_slice_norm_le`,
  `exists_multiSwitchingVec_dist_le_of_norm_le`: product covering bound `√n * r` for $n$
  parallel inverters.

## Source correspondence

Covers `main.tex` (`arXiv:2407.07281`):
- Section IV-B (`\label{input_set}`, lines 289–291; `\label{switching_S}`, lines 292–298):
  `switchingComplex`, `switchingVec2`, `inverterSwitchingSet`, `multiInverterSwitchingSet`.
- Section II-A (eq. (3), lines 106–114): covering radius connecting the finite control set to
  the quantization error $\epsilon$ via `exists_switchingVec_dist_le_of_norm_le`,
  `exists_switchingVec_dist_le_of_mem_convexHull`, and `exists_multiSwitchingVec_dist_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07281

/-! ### Trigonometric values and single-inverter space vectors -/

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.sin_pi,
    Real.cos_pi, Real.sin_pi_div_three]
  ring

/-- Complex switching state space vector $S_{abc} = \frac{2}{3}(S_a + S_b e^{i 2\pi/3} +
S_c e^{i 4\pi/3})$ for a three-phase, two-level inverter with leg states
`(S_a, S_b, S_c) : Fin 2 × Fin 2 × Fin 2`. -/
noncomputable def switchingComplex (s : Fin 2 × Fin 2 × Fin 2) : ℂ :=
  ((2 : ℂ) / 3) * ((s.1 : ℝ) + (s.2.1 : ℝ) * Complex.exp (2 * Real.pi * Complex.I / 3) +
    (s.2.2 : ℝ) * Complex.exp (4 * Real.pi * Complex.I / 3))

/-- Definitional characterization of `Microgrid.switchingComplex`. -/
theorem switchingComplex_def (s : Fin 2 × Fin 2 × Fin 2) :
    switchingComplex s =
      ((2 : ℂ) / 3) * ((s.1 : ℝ) + (s.2.1 : ℝ) * Complex.exp (2 * Real.pi * Complex.I / 3) +
        (s.2.2 : ℝ) * Complex.exp (4 * Real.pi * Complex.I / 3)) :=
  rfl

private lemma exp_two_pi_div_three_mul_I :
    Complex.exp (2 * Real.pi * Complex.I / 3) =
      ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I, cos_two_pi_div_three, sin_two_pi_div_three]

private lemma exp_four_pi_div_three_mul_I :
    Complex.exp (4 * Real.pi * Complex.I / 3) =
      ((-1 / 2 : ℝ) : ℂ) + ((-Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show (4 * Real.pi * Complex.I / 3 : ℂ) = ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I, cos_four_pi_div_three, sin_four_pi_div_three]

/-- Real part of `Microgrid.switchingComplex s`. -/
theorem switchingComplex_re (s : Fin 2 × Fin 2 × Fin 2) :
    (switchingComplex s).re = (2 * (s.1 : ℝ) - (s.2.1 : ℝ) - (s.2.2 : ℝ)) / 3 := by
  rw [switchingComplex_def, exp_two_pi_div_three_mul_I, exp_four_pi_div_three_mul_I]
  simp [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re]
  ring

/-- Imaginary part of `Microgrid.switchingComplex s`. -/
theorem switchingComplex_im (s : Fin 2 × Fin 2 × Fin 2) :
    (switchingComplex s).im = Real.sqrt 3 * ((s.2.1 : ℝ) - (s.2.2 : ℝ)) / 3 := by
  rw [switchingComplex_def, exp_two_pi_div_three_mul_I, exp_four_pi_div_three_mul_I]
  simp [Complex.add_im, Complex.mul_im, Complex.div_ofNat_im]
  ring

/-- Zero switching vector at `(0, 0, 0)`. -/
theorem switchingComplex_zero_zero_zero : switchingComplex (0, 0, 0) = 0 := by
  apply Complex.ext <;> simp [switchingComplex_re, switchingComplex_im]

/-- Zero switching vector at `(1, 1, 1)`. -/
theorem switchingComplex_one_one_one : switchingComplex (1, 1, 1) = 0 := by
  apply Complex.ext <;> simp [switchingComplex_re, switchingComplex_im]
  ring

/-- Active switching vector at `(1, 0, 0)`. -/
theorem switchingComplex_one_zero_zero : switchingComplex (1, 0, 0) = (2 / 3 : ℂ) := by
  apply Complex.ext <;> simp [switchingComplex_re, switchingComplex_im]

/-- Active switching vector at `(1, 1, 0)`. -/
theorem switchingComplex_one_one_zero :
    switchingComplex (1, 1, 0) =
      ((1 / 3 : ℝ) : ℂ) + ((Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [switchingComplex_re, switchingComplex_im]
  ring

/-- Active switching vector at `(0, 1, 0)`. -/
theorem switchingComplex_zero_one_zero :
    switchingComplex (0, 1, 0) =
      ((-1 / 3 : ℝ) : ℂ) + ((Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [switchingComplex_re, switchingComplex_im]

/-- Active switching vector at `(0, 1, 1)`. -/
theorem switchingComplex_zero_one_one : switchingComplex (0, 1, 1) = (-2 / 3 : ℂ) := by
  apply Complex.ext <;> simp [switchingComplex_re, switchingComplex_im]
  ring

/-- Active switching vector at `(0, 0, 1)`. -/
theorem switchingComplex_zero_zero_one :
    switchingComplex (0, 0, 1) =
      ((-1 / 3 : ℝ) : ℂ) - ((Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [switchingComplex_re, switchingComplex_im]
  ring

/-- Active switching vector at `(1, 0, 1)`. -/
theorem switchingComplex_one_zero_one :
    switchingComplex (1, 0, 1) =
      ((1 / 3 : ℝ) : ℂ) - ((Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [switchingComplex_re, switchingComplex_im] <;> ring

/-- Planar Euclidean switching voltage vector $V_{\mathrm{dc}} S_{abc}$ in
`EuclideanSpace ℝ (Fin 2)` with coordinates
`(Vdc * (switchingComplex s).re, Vdc * (switchingComplex s).im)`. -/
noncomputable def switchingVec2 (Vdc : ℝ) (s : Fin 2 × Fin 2 × Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[Vdc * (switchingComplex s).re, Vdc * (switchingComplex s).im]

/-- Definitional characterization of `Microgrid.switchingVec2`. -/
theorem switchingVec2_def (Vdc : ℝ) (s : Fin 2 × Fin 2 × Fin 2) :
    switchingVec2 Vdc s = !₂[Vdc * (switchingComplex s).re, Vdc * (switchingComplex s).im] :=
  rfl

/-- Coordinate evaluation of `Microgrid.switchingVec2`. -/
@[simp, grind =]
theorem switchingVec2_apply (Vdc : ℝ) (s : Fin 2 × Fin 2 × Fin 2) (j : Fin 2) :
    switchingVec2 Vdc s j =
      if j = 0 then Vdc * (switchingComplex s).re else Vdc * (switchingComplex s).im := by
  fin_cases j <;> rfl

/-- Scaling property of `Microgrid.switchingVec2`:
`switchingVec2 Vdc s = Vdc • switchingVec2 1 s`. -/
theorem switchingVec2_smul_one (Vdc : ℝ) (s : Fin 2 × Fin 2 × Fin 2) :
    switchingVec2 Vdc s = Vdc • switchingVec2 1 s := by
  ext j
  fin_cases j <;> simp

/-- Planar switching vector at `(0, 0, 0)`. -/
theorem switchingVec2_zero_zero_zero (Vdc : ℝ) : switchingVec2 Vdc (0, 0, 0) = 0 := by
  ext j
  fin_cases j <;> simp [switchingComplex_zero_zero_zero]

/-- Planar switching vector at `(1, 1, 1)`. -/
theorem switchingVec2_one_one_one (Vdc : ℝ) : switchingVec2 Vdc (1, 1, 1) = 0 := by
  ext j
  fin_cases j <;> simp [switchingComplex_one_one_one]

/-- Planar switching vector at `(1, 0, 0)`. -/
theorem switchingVec2_one_zero_zero (Vdc : ℝ) :
    switchingVec2 Vdc (1, 0, 0) = !₂[2 / 3 * Vdc, 0] := by
  ext j
  fin_cases j <;> simp [switchingComplex_one_zero_zero]
  ring

/-- Planar switching vector at `(1, 1, 0)`. -/
theorem switchingVec2_one_one_zero (Vdc : ℝ) :
    switchingVec2 Vdc (1, 1, 0) = !₂[1 / 3 * Vdc, Real.sqrt 3 / 3 * Vdc] := by
  ext j
  fin_cases j <;> simp [switchingComplex_one_one_zero] <;> ring

/-- Planar switching vector at `(0, 1, 0)`. -/
theorem switchingVec2_zero_one_zero (Vdc : ℝ) :
    switchingVec2 Vdc (0, 1, 0) = !₂[-1 / 3 * Vdc, Real.sqrt 3 / 3 * Vdc] := by
  ext j
  fin_cases j <;> simp [switchingComplex_zero_one_zero] <;> ring

/-- Planar switching vector at `(0, 1, 1)`. -/
theorem switchingVec2_zero_one_one (Vdc : ℝ) :
    switchingVec2 Vdc (0, 1, 1) = !₂[-2 / 3 * Vdc, 0] := by
  ext j
  fin_cases j <;> simp [switchingComplex_zero_one_one]
  ring

/-- Planar switching vector at `(0, 0, 1)`. -/
theorem switchingVec2_zero_zero_one (Vdc : ℝ) :
    switchingVec2 Vdc (0, 0, 1) = !₂[-1 / 3 * Vdc, -Real.sqrt 3 / 3 * Vdc] := by
  ext j
  fin_cases j <;> simp [switchingComplex_zero_zero_one] <;> ring

/-- Planar switching vector at `(1, 0, 1)`. -/
theorem switchingVec2_one_zero_one (Vdc : ℝ) :
    switchingVec2 Vdc (1, 0, 1) = !₂[1 / 3 * Vdc, -Real.sqrt 3 / 3 * Vdc] := by
  ext j
  fin_cases j <;> simp [switchingComplex_one_zero_one] <;> ring

/-! ### Finite switching control sets and norms -/

/-- Finite control set of a single three-phase, two-level inverter with DC bus voltage `Vdc`. -/
noncomputable def inverterSwitchingSet (Vdc : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.image _ _ (Classical.decEq _) (switchingVec2 Vdc) Finset.univ

/-- Definitional characterization of `Microgrid.inverterSwitchingSet`. -/
theorem inverterSwitchingSet_def (Vdc : ℝ) :
    inverterSwitchingSet Vdc =
      @Finset.image _ _ (Classical.decEq _) (switchingVec2 Vdc) Finset.univ :=
  rfl

/-- Membership characterization for `Microgrid.inverterSwitchingSet`. -/
@[simp, grind =]
theorem mem_inverterSwitchingSet_iff (Vdc : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ inverterSwitchingSet Vdc ↔ ∃ s, switchingVec2 Vdc s = u := by
  classical simp [inverterSwitchingSet]

/-- Every switching state maps into `Microgrid.inverterSwitchingSet`. -/
theorem switchingVec2_mem_inverterSwitchingSet (Vdc : ℝ) (s : Fin 2 × Fin 2 × Fin 2) :
    switchingVec2 Vdc s ∈ inverterSwitchingSet Vdc :=
  (mem_inverterSwitchingSet_iff Vdc _).mpr ⟨s, rfl⟩

/-- `Microgrid.inverterSwitchingSet` agrees with `Finset.univ.image (switchingVec2 Vdc)` under any
`DecidableEq` instance. -/
theorem inverterSwitchingSet_eq_image [DecidableEq (EuclideanSpace ℝ (Fin 2))] (Vdc : ℝ) :
    inverterSwitchingSet Vdc = Finset.univ.image (switchingVec2 Vdc) := by
  ext u
  simp

/-- `Microgrid.inverterSwitchingSet Vdc` is always nonempty. -/
theorem inverterSwitchingSet_nonempty (Vdc : ℝ) : (inverterSwitchingSet Vdc).Nonempty :=
  ⟨switchingVec2 Vdc (0, 0, 0), switchingVec2_mem_inverterSwitchingSet Vdc (0, 0, 0)⟩

/-- Stacked `n`-inverter switching voltage vector in `EuclideanSpace ℝ (Fin 2 × Fin n)` whose
`(j, i)`-th coordinate is `switchingVec2 Vdc (s i) j`. -/
noncomputable def multiSwitchingVec {n : ℕ} (Vdc : ℝ)
    (s : Fin n → Fin 2 × Fin 2 × Fin 2) : EuclideanSpace ℝ (Fin 2 × Fin n) :=
  WithLp.toLp 2 (fun p : Fin 2 × Fin n ↦ switchingVec2 Vdc (s p.2) p.1)

/-- Definitional characterization of `Microgrid.multiSwitchingVec`. -/
theorem multiSwitchingVec_def {n : ℕ} (Vdc : ℝ) (s : Fin n → Fin 2 × Fin 2 × Fin 2) :
    multiSwitchingVec Vdc s =
      WithLp.toLp 2 (fun p : Fin 2 × Fin n ↦ switchingVec2 Vdc (s p.2) p.1) :=
  rfl

/-- Coordinate evaluation of `Microgrid.multiSwitchingVec`. -/
theorem multiSwitchingVec_apply {n : ℕ} (Vdc : ℝ) (s : Fin n → Fin 2 × Fin 2 × Fin 2)
    (j : Fin 2) (i : Fin n) :
    multiSwitchingVec Vdc s (j, i) = switchingVec2 Vdc (s i) j :=
  rfl

/-- Finite control set $\mathcal{U}$ of `n` parallel three-phase, two-level inverters in
`EuclideanSpace ℝ (Fin 2 × Fin n)`. -/
noncomputable def multiInverterSwitchingSet (n : ℕ) (Vdc : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2 × Fin n)) :=
  @Finset.image _ _ (Classical.decEq _) (multiSwitchingVec (n := n) Vdc) Finset.univ

/-- Definitional characterization of `Microgrid.multiInverterSwitchingSet`. -/
theorem multiInverterSwitchingSet_def (n : ℕ) (Vdc : ℝ) :
    multiInverterSwitchingSet n Vdc =
      @Finset.image _ _ (Classical.decEq _) (multiSwitchingVec (n := n) Vdc) Finset.univ :=
  rfl

/-- Membership characterization for `Microgrid.multiInverterSwitchingSet`. -/
@[simp, grind =]
theorem mem_multiInverterSwitchingSet_iff {n : ℕ} (Vdc : ℝ)
    (u : EuclideanSpace ℝ (Fin 2 × Fin n)) :
    u ∈ multiInverterSwitchingSet n Vdc ↔ ∃ s, multiSwitchingVec Vdc s = u := by
  classical simp [multiInverterSwitchingSet]

/-- Every `n`-inverter switching configuration maps into `Microgrid.multiInverterSwitchingSet`. -/
theorem multiSwitchingVec_mem_multiInverterSwitchingSet {n : ℕ} (Vdc : ℝ)
    (s : Fin n → Fin 2 × Fin 2 × Fin 2) :
    multiSwitchingVec Vdc s ∈ multiInverterSwitchingSet n Vdc :=
  (mem_multiInverterSwitchingSet_iff Vdc _).mpr ⟨s, rfl⟩

/-- `Microgrid.multiInverterSwitchingSet` agrees with `Finset.univ.image` under any
`DecidableEq` instance. -/
theorem multiInverterSwitchingSet_eq_image (n : ℕ)
    [DecidableEq (EuclideanSpace ℝ (Fin 2 × Fin n))] (Vdc : ℝ) :
    multiInverterSwitchingSet n Vdc = Finset.univ.image (multiSwitchingVec Vdc) := by
  ext u
  simp

/-- `Microgrid.multiInverterSwitchingSet n Vdc` is always nonempty. -/
theorem multiInverterSwitchingSet_nonempty (n : ℕ) (Vdc : ℝ) :
    (multiInverterSwitchingSet n Vdc).Nonempty :=
  ⟨multiSwitchingVec Vdc (fun _ ↦ (0, 0, 0)),
    multiSwitchingVec_mem_multiInverterSwitchingSet Vdc _⟩

/-- Extracts the `i`-th inverter's 2D `(d, q)` slice from a stacked `n`-inverter vector in
`EuclideanSpace ℝ (Fin 2 × Fin n)`. -/
noncomputable def inverterSlice {n : ℕ} (u : EuclideanSpace ℝ (Fin 2 × Fin n)) (i : Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ u (j, i))

/-- Definitional characterization of `Microgrid.inverterSlice`. -/
theorem inverterSlice_def {n : ℕ} (u : EuclideanSpace ℝ (Fin 2 × Fin n)) (i : Fin n) :
    inverterSlice u i = WithLp.toLp 2 (fun j : Fin 2 ↦ u (j, i)) :=
  rfl

/-- Coordinate evaluation of `Microgrid.inverterSlice`. -/
@[simp, grind =]
theorem inverterSlice_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin 2 × Fin n)) (i : Fin n)
    (j : Fin 2) :
    inverterSlice u i j = u (j, i) :=
  rfl

/-- Slicing `Microgrid.multiSwitchingVec Vdc s` at inverter `i` recovers
`switchingVec2 Vdc (s i)`. -/
@[simp, grind =]
theorem inverterSlice_multiSwitchingVec {n : ℕ} (Vdc : ℝ)
    (s : Fin n → Fin 2 × Fin 2 × Fin 2) (i : Fin n) :
    inverterSlice (multiSwitchingVec Vdc s) i = switchingVec2 Vdc (s i) := by
  ext j
  rfl

/-- Slicing is linear with respect to subtraction. -/
@[simp]
theorem inverterSlice_sub {n : ℕ} (u v : EuclideanSpace ℝ (Fin 2 × Fin n)) (i : Fin n) :
    inverterSlice (u - v) i = inverterSlice u i - inverterSlice v i := by
  ext j
  rfl

/-- Pythagorean decomposition of the squared norm on `EuclideanSpace ℝ (Fin 2 × Fin n)` into the
sum of squared norms of the `n` per-inverter slices. -/
theorem norm_sq_eq_sum_norm_sq_inverterSlice {n : ℕ} (u : EuclideanSpace ℝ (Fin 2 × Fin n)) :
    ‖u‖ ^ 2 = ∑ i : Fin n, ‖inverterSlice u i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right, inverterSlice_apply]

/-- Each per-inverter slice norm is bounded by the full stacked vector norm. -/
theorem norm_inverterSlice_le {n : ℕ} (u : EuclideanSpace ℝ (Fin 2 × Fin n)) (i : Fin n) :
    ‖inverterSlice u i‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_norm_sq_inverterSlice]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖inverterSlice u j‖) (Finset.mem_univ i)

/-- The zero switching states `(0, 0, 0)` and `(1, 1, 1)` have norm `0`. -/
theorem norm_switchingVec2_zero_states (Vdc : ℝ) {s : Fin 2 × Fin 2 × Fin 2}
    (hs : s = (0, 0, 0) ∨ s = (1, 1, 1)) : ‖switchingVec2 Vdc s‖ = 0 := by
  rcases hs with rfl | rfl
  · simp [switchingVec2_zero_zero_zero]
  · simp [switchingVec2_one_one_one]

private lemma norm_switchingVec2_one_active {s : Fin 2 × Fin 2 × Fin 2}
    (hs0 : s ≠ (0, 0, 0)) (hs1 : s ≠ (1, 1, 1)) : ‖switchingVec2 1 s‖ = 2 / 3 := by
  have hsq : ‖switchingVec2 1 s‖ ^ 2 = (2 / 3 : ℝ) ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rcases s with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | exact False.elim (hs0 rfl)
      | exact False.elim (hs1 rfl)
      | (simp [switchingComplex_re, switchingComplex_im]; done)
      | (simp [switchingComplex_re, switchingComplex_im];
          simp only [div_pow, neg_sq, hsq3]; norm_num)
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Every active switching state (`s ≠ (0, 0, 0)` and `s ≠ (1, 1, 1)`) has norm
`(2 / 3) * |Vdc|`. -/
theorem norm_switchingVec2_active (Vdc : ℝ) {s : Fin 2 × Fin 2 × Fin 2}
    (hs0 : s ≠ (0, 0, 0)) (hs1 : s ≠ (1, 1, 1)) :
    ‖switchingVec2 Vdc s‖ = (2 / 3) * |Vdc| := by
  rw [switchingVec2_smul_one, norm_smul, Real.norm_eq_abs, norm_switchingVec2_one_active hs0 hs1]
  ring

private noncomputable def hexSeven : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => switchingVec2 1 (0, 0, 0)
  | 1 => switchingVec2 1 (1, 0, 0)
  | 2 => switchingVec2 1 (1, 1, 0)
  | 3 => switchingVec2 1 (0, 1, 0)
  | 4 => switchingVec2 1 (0, 1, 1)
  | 5 => switchingVec2 1 (0, 0, 1)
  | 6 => switchingVec2 1 (1, 0, 1)

private lemma hexSeven_injective : Function.Injective hexSeven := by
  intro a b hab
  have h0 : hexSeven a 0 = hexSeven b 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
  have h1 : hexSeven a 1 = hexSeven b 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases a <;> fin_cases b <;>
    simp only [hexSeven, switchingVec2_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Nat.one_ne_zero, ite_true, ite_false, switchingComplex_re, switchingComplex_im,
      Nat.cast_zero, Nat.cast_one] at h0 h1 <;>
    first | rfl | nlinarith [hsqrt]

private lemma inverterSwitchingSet_one_eq_range :
    inverterSwitchingSet 1 = by classical exact Finset.univ.image hexSeven := by
  classical
  ext u
  simp only [mem_inverterSwitchingSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    fin_cases a <;> fin_cases b <;> fin_cases c
    · exact ⟨0, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨2, rfl⟩
    · refine ⟨0, ?_⟩
      change hexSeven 0 = switchingVec2 1 (1, 1, 1)
      rw [hexSeven, switchingVec2_zero_zero_zero, switchingVec2_one_one_one]
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact ⟨(0, 0, 0), rfl⟩
    · exact ⟨(1, 0, 0), rfl⟩
    · exact ⟨(1, 1, 0), rfl⟩
    · exact ⟨(0, 1, 0), rfl⟩
    · exact ⟨(0, 1, 1), rfl⟩
    · exact ⟨(0, 0, 1), rfl⟩
    · exact ⟨(1, 0, 1), rfl⟩

/-- When `Vdc ≠ 0`, `Microgrid.inverterSwitchingSet Vdc` has exact cardinality `7`. -/
theorem card_inverterSwitchingSet {Vdc : ℝ} (hVdc : Vdc ≠ 0) :
    (inverterSwitchingSet Vdc).card = 7 := by
  classical
  have himg : inverterSwitchingSet Vdc = (inverterSwitchingSet 1).image (Vdc • ·) := by
    ext u
    simp only [mem_inverterSwitchingSet_iff, Finset.mem_image]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨switchingVec2 1 s, ⟨s, rfl⟩, (switchingVec2_smul_one Vdc s).symm⟩
    · rintro ⟨v, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, switchingVec2_smul_one Vdc s⟩
  have hinj : Function.Injective (fun v : EuclideanSpace ℝ (Fin 2) ↦ Vdc • v) :=
    fun _ _ h ↦ (smul_right_inj hVdc).mp h
  rw [himg, Finset.card_image_of_injective _ hinj, inverterSwitchingSet_one_eq_range,
    Finset.card_image_of_injective _ hexSeven_injective, Finset.card_fin]

/-- When `Vdc ≠ 0`, `Microgrid.multiInverterSwitchingSet n Vdc` has exact cardinality `7 ^ n`. -/
theorem card_multiInverterSwitchingSet (n : ℕ) {Vdc : ℝ} (hVdc : Vdc ≠ 0) :
    (multiInverterSwitchingSet n Vdc).card = 7 ^ n := by
  classical
  let φ : (Fin n → inverterSwitchingSet Vdc) → EuclideanSpace ℝ (Fin 2 × Fin n) :=
    fun f ↦ WithLp.toLp 2 (fun p : Fin 2 × Fin n ↦ (f p.2 : EuclideanSpace ℝ (Fin 2)) p.1)
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    ext i j
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2 × Fin n) ↦ v (j, i)) hfg
  have himg : multiInverterSwitchingSet n Vdc = Finset.univ.image φ := by
    ext u
    simp only [mem_multiInverterSwitchingSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨fun i ↦ ⟨switchingVec2 Vdc (s i), switchingVec2_mem_inverterSwitchingSet Vdc _⟩, ?_⟩
      ext p
      rfl
    · rintro ⟨f, rfl⟩
      have hmem : ∀ i : Fin n, ∃ s, switchingVec2 Vdc s = (f i : EuclideanSpace ℝ (Fin 2)) :=
        fun i ↦ (mem_inverterSwitchingSet_iff Vdc _).mp (f i).2
      choose s hs using hmem
      refine ⟨s, ?_⟩
      ext ⟨j, i⟩
      simp [φ, multiSwitchingVec_apply, hs i]
  rw [himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_pi]
  simp [Fintype.card_coe, card_inverterSwitchingSet hVdc]

/-! ### Regular hexagon geometry, inscribed disk, and covering radius -/

/-- The convex hull of `Microgrid.inverterSwitchingSet Vdc` is compact for every `Vdc : ℝ`. -/
theorem isCompact_convexHull_inverterSwitchingSet (Vdc : ℝ) :
    IsCompact (convexHull ℝ (inverterSwitchingSet Vdc : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (inverterSwitchingSet Vdc).finite_toSet.isCompact_convexHull ℝ

private lemma switchingVec2_one_mem_hexagon_bounds (s : Fin 2 × Fin 2 × Fin 2) :
    |switchingVec2 1 s 1| ≤ 1 / Real.sqrt 3 ∧
      3 * |switchingVec2 1 s 0| + Real.sqrt 3 * |switchingVec2 1 s 1| ≤ 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hle1 : Real.sqrt 3 / 3 ≤ (Real.sqrt 3)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by norm_num) hpos]
    nlinarith [hsq]
  rcases s with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [switchingVec2_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
      ite_true, ite_false, switchingComplex_re, switchingComplex_im, Nat.cast_zero, Nat.cast_one,
      mul_zero, mul_one, one_mul, sub_zero, zero_sub, sub_self, zero_div, mul_neg, abs_zero,
      abs_div, abs_neg, abs_of_pos hpos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      one_div]
  all_goals constructor
  all_goals
    first
    | positivity
    | exact hle1
    | (norm_num; done)
    | (field_simp; rw [hsq]; norm_num)

private lemma convex_comb_three_dist_sq {p₀ p₁ p₂ u : EuclideanSpace ℝ (Fin 2)}
    {a₀ a₁ a₂ rsq : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsum : a₀ + a₁ + a₂ = 1) (hu : u = a₀ • p₀ + a₁ • p₁ + a₂ • p₂)
    (h01 : ‖p₀ - p₁‖ ^ 2 = rsq) (h12 : ‖p₁ - p₂‖ ^ 2 = rsq) (h20 : ‖p₂ - p₀‖ ^ 2 = rsq) :
    ‖u - p₀‖ ^ 2 ≤ rsq / 3 ∨ ‖u - p₁‖ ^ 2 ≤ rsq / 3 ∨ ‖u - p₂‖ ^ 2 ≤ rsq / 3 := by
  have hc10 : inner ℝ p₁ p₀ = inner ℝ p₀ p₁ := real_inner_comm _ _
  have hc20 : inner ℝ p₂ p₀ = inner ℝ p₀ p₂ := real_inner_comm _ _
  have hc21 : inner ℝ p₂ p₁ = inner ℝ p₁ p₂ := real_inner_comm _ _
  have h01' : ‖p₀‖ ^ 2 - 2 * inner ℝ p₀ p₁ + ‖p₁‖ ^ 2 - rsq = 0 := by
    rw [← norm_sub_sq_real, h01, sub_self]
  have h12' : ‖p₁‖ ^ 2 - 2 * inner ℝ p₁ p₂ + ‖p₂‖ ^ 2 - rsq = 0 := by
    rw [← norm_sub_sq_real, h12, sub_self]
  have h20'' : ‖p₂‖ ^ 2 - 2 * inner ℝ p₂ p₀ + ‖p₀‖ ^ 2 - rsq = 0 := by
    rw [← norm_sub_sq_real, h20, sub_self]
  have h20' : ‖p₀‖ ^ 2 - 2 * inner ℝ p₀ p₂ + ‖p₂‖ ^ 2 - rsq = 0 := by
    linarith [h20'', hc20]
  have hid :
      a₀ * ‖u - p₀‖ ^ 2 + a₁ * ‖u - p₁‖ ^ 2 + a₂ * ‖u - p₂‖ ^ 2 =
        (a₀ * a₁ + a₁ * a₂ + a₂ * a₀) * rsq := by
    rw [hu]
    simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_add_left, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hc10, hc20, hc21]
    linear_combination
      (‖p₀‖ ^ 2 * a₀ ^ 2 - ‖p₀‖ ^ 2 * a₀ + 2 * a₀ * a₁ * inner ℝ p₀ p₁ +
        2 * a₀ * a₂ * inner ℝ p₀ p₂ + ‖p₁‖ ^ 2 * a₁ ^ 2 - ‖p₁‖ ^ 2 * a₁ +
        2 * a₁ * a₂ * inner ℝ p₁ p₂ + ‖p₂‖ ^ 2 * a₂ ^ 2 - ‖p₂‖ ^ 2 * a₂) * hsum +
        a₀ * a₁ * h01' + a₁ * a₂ * h12' + a₂ * a₀ * h20'
  have hprod : a₀ * a₁ + a₁ * a₂ + a₂ * a₀ ≤ 1 / 3 := by
    nlinarith [sq_nonneg (a₀ - a₁), sq_nonneg (a₁ - a₂), sq_nonneg (a₂ - a₀)]
  have hrsq : 0 ≤ rsq := by rw [← h01]; exact sq_nonneg _
  have havg : a₀ * ‖u - p₀‖ ^ 2 + a₁ * ‖u - p₁‖ ^ 2 + a₂ * ‖u - p₂‖ ^ 2 ≤ rsq / 3 := by
    rw [hid]
    nlinarith
  let m := min (‖u - p₀‖ ^ 2) (min (‖u - p₁‖ ^ 2) (‖u - p₂‖ ^ 2))
  have hm0 : m ≤ ‖u - p₀‖ ^ 2 := min_le_left _ _
  have hm1 : m ≤ ‖u - p₁‖ ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m ≤ ‖u - p₂‖ ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hmle : m ≤ rsq / 3 := by
    calc
      m = (a₀ + a₁ + a₂) * m := by rw [hsum, one_mul]
      _ = a₀ * m + a₁ * m + a₂ * m := by ring
      _ ≤ a₀ * ‖u - p₀‖ ^ 2 + a₁ * ‖u - p₁‖ ^ 2 + a₂ * ‖u - p₂‖ ^ 2 := by nlinarith
      _ ≤ rsq / 3 := havg
  simpa [m, min_le_iff] using hmle

private noncomputable def reflectX (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-u 0, u 1]

private noncomputable def reflectY (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[u 0, -u 1]

private lemma reflectX_apply (u : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    reflectX u j = if j = 0 then -u 0 else u 1 := by
  fin_cases j <;> rfl

private lemma reflectY_apply (u : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    reflectY u j = if j = 0 then u 0 else -u 1 := by
  fin_cases j <;> rfl

private lemma reflectX_involutive (u : EuclideanSpace ℝ (Fin 2)) : reflectX (reflectX u) = u := by
  ext j
  fin_cases j <;> simp [reflectX_apply]

private lemma reflectY_involutive (u : EuclideanSpace ℝ (Fin 2)) : reflectY (reflectY u) = u := by
  ext j
  fin_cases j <;> simp [reflectY_apply]

private lemma reflectX_comb (a₀ a₁ a₂ : ℝ) (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    reflectX (a₀ • p₀ + a₁ • p₁ + a₂ • p₂) =
      a₀ • reflectX p₀ + a₁ • reflectX p₁ + a₂ • reflectX p₂ := by
  ext j
  fin_cases j <;> simp [reflectX_apply]
  ring

private lemma reflectY_comb (a₀ a₁ a₂ : ℝ) (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    reflectY (a₀ • p₀ + a₁ • p₁ + a₂ • p₂) =
      a₀ • reflectY p₀ + a₁ • reflectY p₁ + a₂ • reflectY p₂ := by
  ext j
  fin_cases j <;> simp [reflectY_apply]
  ring

private lemma norm_reflectX_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖reflectX x - reflectX y‖ = ‖x - y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [reflectX_apply]
  ring

private lemma norm_reflectY_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖reflectY x - reflectY y‖ = ‖x - y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [reflectY_apply]
  ring

private lemma reflectX_mem_inverterSwitchingSet {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ inverterSwitchingSet 1) : reflectX p ∈ inverterSwitchingSet 1 := by
  rw [mem_inverterSwitchingSet_iff] at hp ⊢
  rcases hp with ⟨⟨a, b, c⟩, rfl⟩
  refine ⟨(1 - a, 1 - c, 1 - b), ?_⟩
  ext j
  fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [reflectX_apply, switchingComplex_re, switchingComplex_im] <;> ring

private lemma reflectY_mem_inverterSwitchingSet {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ inverterSwitchingSet 1) : reflectY p ∈ inverterSwitchingSet 1 := by
  rw [mem_inverterSwitchingSet_iff] at hp ⊢
  rcases hp with ⟨⟨a, b, c⟩, rfl⟩
  refine ⟨(a, c, b), ?_⟩
  ext j
  fin_cases j <;> simp [reflectY_apply, switchingComplex_re, switchingComplex_im] <;> ring

private lemma first_quadrant_triangle_cover {u : EuclideanSpace ℝ (Fin 2)}
    (hx : 0 ≤ u 0) (hy : 0 ≤ u 1) (hyb : u 1 ≤ 1 / Real.sqrt 3)
    (hhex : 3 * u 0 + Real.sqrt 3 * u 1 ≤ 2) :
    ∃ (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (a₀ a₁ a₂ : ℝ),
      p₀ ∈ inverterSwitchingSet 1 ∧ p₁ ∈ inverterSwitchingSet 1 ∧ p₂ ∈ inverterSwitchingSet 1 ∧
      0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
      u = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ ∧
      ‖p₀ - p₁‖ ^ 2 = 4 / 9 ∧ ‖p₁ - p₂‖ ^ 2 = 4 / 9 ∧ ‖p₂ - p₀‖ ^ 2 = 4 / 9 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hsec : u 1 ≤ Real.sqrt 3 * u 0
  · refine ⟨switchingVec2 1 (0, 0, 0), switchingVec2 1 (1, 0, 0), switchingVec2 1 (1, 1, 0),
      1 - (3 * u 0 + Real.sqrt 3 * u 1) / 2, (3 * u 0 - Real.sqrt 3 * u 1) / 2,
      Real.sqrt 3 * u 1,
      switchingVec2_mem_inverterSwitchingSet 1 _, switchingVec2_mem_inverterSwitchingSet 1 _,
      switchingVec2_mem_inverterSwitchingSet 1 _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · have : Real.sqrt 3 * u 1 ≤ 3 * u 0 := by nlinarith [hsq, hpos]
      linarith
    · exact mul_nonneg hpos.le hy
    · ring
    · ext j
      fin_cases j <;> simp [switchingComplex_re, switchingComplex_im]
      · ring
      · nlinarith [hsq]
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [switchingComplex_re, switchingComplex_im]; norm_num
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [switchingComplex_re, switchingComplex_im]; nlinarith [hsq]
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [switchingComplex_re, switchingComplex_im]; nlinarith [hsq]
  · refine ⟨switchingVec2 1 (0, 0, 0), switchingVec2 1 (1, 1, 0), switchingVec2 1 (0, 1, 0),
      1 - Real.sqrt 3 * u 1, (Real.sqrt 3 * u 1 + 3 * u 0) / 2,
      (Real.sqrt 3 * u 1 - 3 * u 0) / 2,
      switchingVec2_mem_inverterSwitchingSet 1 _, switchingVec2_mem_inverterSwitchingSet 1 _,
      switchingVec2_mem_inverterSwitchingSet 1 _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmul : u 1 * Real.sqrt 3 ≤ 1 := (le_div_iff₀ hpos).mp hyb
      linarith
    · nlinarith [hpos]
    · have : 3 * u 0 ≤ Real.sqrt 3 * u 1 := by nlinarith [hsq, hpos]
      linarith
    · ring
    · ext j
      fin_cases j <;> simp [switchingComplex_re, switchingComplex_im]
      · ring
      · nlinarith [hsq]
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [switchingComplex_re, switchingComplex_im]; nlinarith [hsq]
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [switchingComplex_re, switchingComplex_im]; norm_num
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [switchingComplex_re, switchingComplex_im]; nlinarith [hsq]

private lemma unit_hexagon_cover_and_mem {u : EuclideanSpace ℝ (Fin 2)}
    (hyb : |u 1| ≤ 1 / Real.sqrt 3) (hhex : 3 * |u 0| + Real.sqrt 3 * |u 1| ≤ 2) :
    u ∈ convexHull ℝ (inverterSwitchingSet 1 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ ui ∈ inverterSwitchingSet 1, ‖u - ui‖ ≤ 2 / (3 * Real.sqrt 3) := by
  let fx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    if u 0 < 0 then reflectX else id
  let fy : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    if u 1 < 0 then reflectY else id
  let u₀ : EuclideanSpace ℝ (Fin 2) := fx (fy u)
  have hfy0 : (fy u) 0 = u 0 := by
    dsimp [fy]
    split_ifs <;> simp [reflectY_apply]
  have hfy1 : (fy u) 1 = |u 1| := by
    rcases lt_or_ge (u 1) 0 with hy | hy
    · simp [fy, hy, reflectY_apply, abs_of_neg hy]
    · simp [fy, not_lt_of_ge hy, abs_of_nonneg hy]
  have hu₀_0 : u₀ 0 = |u 0| := by
    rcases lt_or_ge (u 0) 0 with hx | hx
    · simp [u₀, fx, hx, reflectX_apply, hfy0, abs_of_neg hx]
    · simp [u₀, fx, not_lt_of_ge hx, hfy0, abs_of_nonneg hx]
  have hu₀_1 : u₀ 1 = |u 1| := by
    rcases lt_or_ge (u 0) 0 with hx | hx
    · simp [u₀, fx, hx, reflectX_apply, hfy1]
    · simp [u₀, fx, not_lt_of_ge hx, hfy1]
  obtain ⟨p₀, p₁, p₂, a₀, a₁, a₂, hp₀, hp₁, hp₂, ha₀, ha₁, ha₂, hsum, hu₀, h01, h12, h20⟩ :=
    first_quadrant_triangle_cover (hu₀_0 ▸ abs_nonneg _) (hu₀_1 ▸ abs_nonneg _)
      (hu₀_1 ▸ hyb) (hu₀_0 ▸ hu₀_1 ▸ hhex)
  let q₀ := fy (fx p₀)
  let q₁ := fy (fx p₁)
  let q₂ := fy (fx p₂)
  have hfx_inv : ∀ v, fx (fx v) = v := fun v ↦ by
    dsimp [fx]; split_ifs with h <;> [exact reflectX_involutive v; rfl]
  have hfy_inv : ∀ v, fy (fy v) = v := fun v ↦ by
    dsimp [fy]; split_ifs with h <;> [exact reflectY_involutive v; rfl]
  have hfx_mem : ∀ {v}, v ∈ inverterSwitchingSet 1 → fx v ∈ inverterSwitchingSet 1 := by
    intro v hv
    dsimp [fx]
    split_ifs with h <;> [exact reflectX_mem_inverterSwitchingSet hv; exact hv]
  have hfy_mem : ∀ {v}, v ∈ inverterSwitchingSet 1 → fy v ∈ inverterSwitchingSet 1 := by
    intro v hv
    dsimp [fy]
    split_ifs with h <;> [exact reflectY_mem_inverterSwitchingSet hv; exact hv]
  have hfx_comb : ∀ a b c x y z,
      fx (a • x + b • y + c • z) = a • fx x + b • fx y + c • fx z := fun a b c x y z ↦ by
    dsimp [fx]; split_ifs <;> [exact reflectX_comb a b c x y z; rfl]
  have hfy_comb : ∀ a b c x y z,
      fy (a • x + b • y + c • z) = a • fy x + b • fy y + c • fy z := fun a b c x y z ↦ by
    dsimp [fy]; split_ifs <;> [exact reflectY_comb a b c x y z; rfl]
  have hfx_norm : ∀ x y, ‖fx x - fx y‖ = ‖x - y‖ := fun x y ↦ by
    dsimp [fx]; split_ifs <;> [exact norm_reflectX_sub x y; rfl]
  have hfy_norm : ∀ x y, ‖fy x - fy y‖ = ‖x - y‖ := fun x y ↦ by
    dsimp [fy]; split_ifs <;> [exact norm_reflectY_sub x y; rfl]
  have hq₀ : q₀ ∈ inverterSwitchingSet 1 := hfy_mem (hfx_mem hp₀)
  have hq₁ : q₁ ∈ inverterSwitchingSet 1 := hfy_mem (hfx_mem hp₁)
  have hq₂ : q₂ ∈ inverterSwitchingSet 1 := hfy_mem (hfx_mem hp₂)
  have hu_eq : u = a₀ • q₀ + a₁ • q₁ + a₂ • q₂ := by
    calc
      u = fy (fx u₀) := by rw [show u₀ = fx (fy u) from rfl, hfx_inv, hfy_inv]
      _ = fy (fx (a₀ • p₀ + a₁ • p₁ + a₂ • p₂)) := by rw [hu₀]
      _ = a₀ • q₀ + a₁ • q₁ + a₂ • q₂ := by rw [hfx_comb, hfy_comb]
  have hmem : u ∈ convexHull ℝ (inverterSwitchingSet 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine mem_convexHull_of_exists_fintype ![a₀, a₁, a₂] ![q₀, q₁, q₂] ?_ ?_ ?_ ?_
    · intro i; fin_cases i; exacts [ha₀, ha₁, ha₂]
    · simp [Fin.sum_univ_three, hsum]
    · intro i; fin_cases i; exacts [Finset.mem_coe.mpr hq₀, Finset.mem_coe.mpr hq₁,
        Finset.mem_coe.mpr hq₂]
    · simp [Fin.sum_univ_three, hu_eq]
  have hq01 : ‖q₀ - q₁‖ ^ 2 = 4 / 9 := by simp [q₀, q₁, hfy_norm, hfx_norm, h01]
  have hq12 : ‖q₁ - q₂‖ ^ 2 = 4 / 9 := by simp [q₁, q₂, hfy_norm, hfx_norm, h12]
  have hq20 : ‖q₂ - q₀‖ ^ 2 = 4 / 9 := by simp [q₂, q₀, hfy_norm, hfx_norm, h20]
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrad_sq : (2 / (3 * Real.sqrt 3)) ^ 2 = (4 / 9 : ℝ) / 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  refine ⟨hmem, ?_⟩
  rcases convex_comb_three_dist_sq ha₀ ha₁ ha₂ hsum hu_eq hq01 hq12 hq20 with h | h | h
  · refine ⟨q₀, hq₀, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    rwa [hrad_sq]
  · refine ⟨q₁, hq₁, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    rwa [hrad_sq]
  · refine ⟨q₂, hq₂, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    rwa [hrad_sq]

/-- Exact linear-inequality characterization of the regular hexagon
`convexHull ℝ (Microgrid.inverterSwitchingSet Vdc : Set _)` for `0 ≤ Vdc`. -/
theorem mem_convexHull_inverterSwitchingSet_iff {Vdc : ℝ} (hVdc : 0 ≤ Vdc)
    (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ convexHull ℝ (inverterSwitchingSet Vdc : Set (EuclideanSpace ℝ (Fin 2))) ↔
      |u 1| ≤ Vdc / Real.sqrt 3 ∧ 3 * |u 0| + Real.sqrt 3 * |u 1| ≤ 2 * Vdc := by
  constructor
  · intro hu
    let H : Set (EuclideanSpace ℝ (Fin 2)) :=
      {v | |v 1| ≤ Vdc / Real.sqrt 3 ∧ 3 * |v 0| + Real.sqrt 3 * |v 1| ≤ 2 * Vdc}
    have hH_conv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      have hx1 := hx.1
      have hy1 := hy.1
      have hx2 := hx.2
      have hy2 := hy.2
      have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have h0 : |(a • x + b • y) 0| ≤ a * |x 0| + b * |y 0| := by
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x 0) (b * y 0)
      have h1 : |(a • x + b • y) 1| ≤ a * |x 1| + b * |y 1| := by
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x 1) (b * y 1)
      refine ⟨?_, ?_⟩
      · calc
          |(a • x + b • y) 1| ≤ a * |x 1| + b * |y 1| := h1
          _ ≤ a * (Vdc / Real.sqrt 3) + b * (Vdc / Real.sqrt 3) := by nlinarith
          _ = Vdc / Real.sqrt 3 := by linear_combination (Vdc / Real.sqrt 3) * hab
      · calc
          3 * |(a • x + b • y) 0| + Real.sqrt 3 * |(a • x + b • y) 1|
            ≤ 3 * (a * |x 0| + b * |y 0|) + Real.sqrt 3 * (a * |x 1| + b * |y 1|) := by nlinarith
          _ = a * (3 * |x 0| + Real.sqrt 3 * |x 1|) + b * (3 * |y 0| + Real.sqrt 3 * |y 1|) := by
            ring
          _ ≤ a * (2 * Vdc) + b * (2 * Vdc) := by nlinarith
          _ = 2 * Vdc := by linear_combination (2 * Vdc) * hab
    have hsub : (inverterSwitchingSet Vdc : Set (EuclideanSpace ℝ (Fin 2))) ⊆ H := by
      intro v hv
      simp only [Finset.mem_coe, mem_inverterSwitchingSet_iff] at hv
      rcases hv with ⟨s, rfl⟩
      obtain ⟨hs1, hs2⟩ := switchingVec2_one_mem_hexagon_bounds s
      rw [switchingVec2_smul_one]
      have h0 : |(Vdc • switchingVec2 1 s) 0| = Vdc * |switchingVec2 1 s 0| := by
        simp [abs_mul, abs_of_nonneg hVdc]
      have h1 : |(Vdc • switchingVec2 1 s) 1| = Vdc * |switchingVec2 1 s 1| := by
        simp [abs_mul, abs_of_nonneg hVdc]
      refine ⟨?_, ?_⟩
      · rw [h1, show Vdc / Real.sqrt 3 = Vdc * (1 / Real.sqrt 3) by ring]
        exact mul_le_mul_of_nonneg_left hs1 hVdc
      · rw [h0, h1]
        calc
          3 * (Vdc * |switchingVec2 1 s 0|) + Real.sqrt 3 * (Vdc * |switchingVec2 1 s 1|)
            = Vdc * (3 * |switchingVec2 1 s 0| + Real.sqrt 3 * |switchingVec2 1 s 1|) := by ring
          _ ≤ Vdc * 2 := mul_le_mul_of_nonneg_left hs2 hVdc
          _ = 2 * Vdc := by ring
    exact convexHull_min hsub hH_conv hu
  · rintro ⟨hu1, hu2⟩
    rcases eq_or_lt_of_le hVdc with rfl | hpos
    · have hu1_zero : u 1 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hu1) (abs_nonneg _))
      have hu0_zero : u 0 = 0 := by
        rw [hu1_zero, abs_zero, mul_zero, add_zero, mul_zero] at hu2
        exact abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (u 0)]) (abs_nonneg _))
      have hu_eq : u = switchingVec2 0 (0, 0, 0) := by
        ext j
        fin_cases j <;> simp [hu0_zero, hu1_zero]
      rw [hu_eq]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (switchingVec2_mem_inverterSwitchingSet 0 _))
    · have hinv : 0 < Vdc⁻¹ := inv_pos.mpr hpos
      let u' : EuclideanSpace ℝ (Fin 2) := Vdc⁻¹ • u
      have hu'1 : |u' 1| ≤ 1 / Real.sqrt 3 := by
        simp only [u', PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hinv]
        calc
          Vdc⁻¹ * |u 1| ≤ Vdc⁻¹ * (Vdc / Real.sqrt 3) := mul_le_mul_of_nonneg_left hu1 hinv.le
          _ = 1 / Real.sqrt 3 := by field_simp [hpos.ne']
      have hu'2 : 3 * |u' 0| + Real.sqrt 3 * |u' 1| ≤ 2 := by
        simp only [u', PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hinv]
        calc
          3 * (Vdc⁻¹ * |u 0|) + Real.sqrt 3 * (Vdc⁻¹ * |u 1|)
            = Vdc⁻¹ * (3 * |u 0| + Real.sqrt 3 * |u 1|) := by ring
          _ ≤ Vdc⁻¹ * (2 * Vdc) := mul_le_mul_of_nonneg_left hu2 hinv.le
          _ = 2 := by field_simp [hpos.ne']
      have hu'_mem := (unit_hexagon_cover_and_mem hu'1 hu'2).1
      rw [mem_convexHull_iff_exists_fintype] at hu'_mem
      rcases hu'_mem with ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩
      refine mem_convexHull_of_exists_fintype w (fun i ↦ Vdc • z i) hw₀ hw₁ ?_ ?_
      · intro i
        have hzi := hz i
        simp only [Finset.mem_coe, mem_inverterSwitchingSet_iff] at hzi ⊢
        rcases hzi with ⟨s, hs⟩
        exact ⟨s, by rw [switchingVec2_smul_one, hs]⟩
      · calc
          ∑ i, w i • (Vdc • z i) = Vdc • ∑ i, w i • z i := by
            simp only [Finset.smul_sum, smul_comm (w _) Vdc]
          _ = Vdc • u' := by rw [hsum]
          _ = u := by simp [u', smul_smul, hpos.ne']

/-- For `0 ≤ Vdc`, the inscribed closed disk `Metric.closedBall 0 (Vdc / √3)` is contained in
the regular hexagon `convexHull ℝ (Microgrid.inverterSwitchingSet Vdc : Set _)`. -/
theorem closedBall_subset_convexHull_inverterSwitchingSet {Vdc : ℝ} (hVdc : 0 ≤ Vdc) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Vdc / Real.sqrt 3) ⊆
      convexHull ℝ (inverterSwitchingSet Vdc : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hrad_nonneg : 0 ≤ Vdc / Real.sqrt 3 := div_nonneg hVdc (Real.sqrt_nonneg 3)
  have hu_sq : ‖u‖ ^ 2 ≤ (Vdc / Real.sqrt 3) ^ 2 := sq_le_sq₀ (norm_nonneg u) hrad_nonneg |>.mpr hu
  have hu1 : |u 1| ≤ Vdc / Real.sqrt 3 := by
    rw [← sq_le_sq₀ (abs_nonneg _) hrad_nonneg, sq_abs]
    nlinarith [sq_nonneg (u 0)]
  have hu2 : 3 * |u 0| + Real.sqrt 3 * |u 1| ≤ 2 * Vdc := by
    have hnonneg : 0 ≤ 3 * |u 0| + Real.sqrt 3 * |u 1| := by positivity
    rw [← sq_le_sq₀ hnonneg (by positivity)]
    have hcs :
        (3 * |u 0| + Real.sqrt 3 * |u 1|) ^ 2 =
          12 * (u 0 ^ 2 + u 1 ^ 2) - (Real.sqrt 3 * |u 0| - 3 * |u 1|) ^ 2 := by
      nlinarith [sq_abs (u 0), sq_abs (u 1), hsq3]
    have hrad_sq : 12 * (Vdc / Real.sqrt 3) ^ 2 = (2 * Vdc) ^ 2 := by
      have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_pow, hsq3]
      ring
    nlinarith [sq_nonneg (Real.sqrt 3 * |u 0| - 3 * |u 1|)]
  exact (mem_convexHull_inverterSwitchingSet_iff hVdc u).mpr ⟨hu1, hu2⟩

/-- Covering radius on the regular hexagon: for `0 ≤ Vdc`, every `u` in
`convexHull ℝ (Microgrid.inverterSwitchingSet Vdc : Set _)` is within distance
`(2 / (3 * √3)) * Vdc` of some switching vector in `Microgrid.inverterSwitchingSet Vdc`. -/
theorem exists_switchingVec_dist_le_of_mem_convexHull {Vdc : ℝ} (hVdc : 0 ≤ Vdc)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ convexHull ℝ (inverterSwitchingSet Vdc : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ ui ∈ inverterSwitchingSet Vdc, ‖u - ui‖ ≤ (2 / (3 * Real.sqrt 3)) * Vdc := by
  obtain ⟨hu1, hu2⟩ := (mem_convexHull_inverterSwitchingSet_iff hVdc u).mp hu
  rcases eq_or_lt_of_le hVdc with rfl | hpos
  · have hu_zero : u = 0 := by
      have h1 : u 1 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hu1) (abs_nonneg _))
      have h0 : u 0 = 0 := by
        rw [h1, abs_zero, mul_zero, add_zero, mul_zero] at hu2
        exact abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (u 0)]) (abs_nonneg _))
      ext j; fin_cases j <;> simp [h0, h1]
    refine ⟨switchingVec2 0 (0, 0, 0), switchingVec2_mem_inverterSwitchingSet 0 _, ?_⟩
    simp [hu_zero, switchingVec2_zero_zero_zero]
  · have hinv : 0 < Vdc⁻¹ := inv_pos.mpr hpos
    let u' : EuclideanSpace ℝ (Fin 2) := Vdc⁻¹ • u
    have hu'1 : |u' 1| ≤ 1 / Real.sqrt 3 := by
      simp only [u', PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hinv]
      calc
        Vdc⁻¹ * |u 1| ≤ Vdc⁻¹ * (Vdc / Real.sqrt 3) := mul_le_mul_of_nonneg_left hu1 hinv.le
        _ = 1 / Real.sqrt 3 := by field_simp [hpos.ne']
    have hu'2 : 3 * |u' 0| + Real.sqrt 3 * |u' 1| ≤ 2 := by
      simp only [u', PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hinv]
      calc
        3 * (Vdc⁻¹ * |u 0|) + Real.sqrt 3 * (Vdc⁻¹ * |u 1|)
          = Vdc⁻¹ * (3 * |u 0| + Real.sqrt 3 * |u 1|) := by ring
        _ ≤ Vdc⁻¹ * (2 * Vdc) := mul_le_mul_of_nonneg_left hu2 hinv.le
        _ = 2 := by field_simp [hpos.ne']
    obtain ⟨ui', hui', hdist⟩ := (unit_hexagon_cover_and_mem hu'1 hu'2).2
    rw [mem_inverterSwitchingSet_iff] at hui'
    rcases hui' with ⟨s, rfl⟩
    refine ⟨switchingVec2 Vdc s, switchingVec2_mem_inverterSwitchingSet Vdc s, ?_⟩
    have hdiff : u - switchingVec2 Vdc s = Vdc • (u' - switchingVec2 1 s) := by
      rw [switchingVec2_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_comm Vdc _]
    exact mul_le_mul_of_nonneg_right hdist hpos.le

/-- Covering radius on the inscribed closed ball: for `0 ≤ Vdc`, every `u` with `‖u‖ ≤ Vdc / √3`
is within distance `(2 / (3 * √3)) * Vdc` of some switching vector in
`Microgrid.inverterSwitchingSet Vdc`. -/
theorem exists_switchingVec_dist_le_of_norm_le {Vdc : ℝ} (hVdc : 0 ≤ Vdc)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ Vdc / Real.sqrt 3) :
    ∃ ui ∈ inverterSwitchingSet Vdc, ‖u - ui‖ ≤ (2 / (3 * Real.sqrt 3)) * Vdc :=
  exists_switchingVec_dist_le_of_mem_convexHull hVdc
    (closedBall_subset_convexHull_inverterSwitchingSet hVdc
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hu))

/-- Sharpness of the covering radius `(2 / (3 * √3)) * Vdc`: the circumcenter of the first-sector
equilateral triangle lies in both the inscribed closed ball and the regular hexagon, and its
distance to every point of `Microgrid.inverterSwitchingSet Vdc` is at least
`(2 / (3 * √3)) * Vdc`. -/
theorem exists_mem_closedBall_forall_dist_ge {Vdc : ℝ} (hVdc : 0 ≤ Vdc) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ ≤ Vdc / Real.sqrt 3 ∧
      u ∈ convexHull ℝ (inverterSwitchingSet Vdc : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ ui ∈ inverterSwitchingSet Vdc, (2 / (3 * Real.sqrt 3)) * Vdc ≤ ‖u - ui‖ := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[Vdc / 3, Real.sqrt 3 / 9 * Vdc]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm : ‖u‖ = (2 / (3 * Real.sqrt 3)) * Vdc := by
    have hsq : ‖u‖ ^ 2 = ((2 / (3 * Real.sqrt 3)) * Vdc) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [u]
      simp only [div_pow, mul_pow, hsq3]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hball : ‖u‖ ≤ Vdc / Real.sqrt 3 := by
    rw [hnorm, show Vdc / Real.sqrt 3 = (1 / Real.sqrt 3) * Vdc by ring]
    refine mul_le_mul_of_nonneg_right ?_ hVdc
    rw [div_le_div_iff₀ (by positivity) hpos3]
    nlinarith [hpos3]
  refine ⟨u, hball, closedBall_subset_convexHull_inverterSwitchingSet hVdc
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hball), ?_⟩
  intro ui hui
  rw [mem_inverterSwitchingSet_iff] at hui
  rcases hui with ⟨⟨a, b, c⟩, rfl⟩
  have hrad_nonneg : 0 ≤ (2 / (3 * Real.sqrt 3)) * Vdc := by positivity
  rw [← sq_le_sq₀ hrad_nonneg (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hrad_sq : ((2 / (3 * Real.sqrt 3)) * Vdc) ^ 2 = 4 / 27 * Vdc ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, hsq3]
    ring
  rw [hrad_sq]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [u, switchingVec2_apply, switchingComplex_re, switchingComplex_im] <;>
    nlinarith [hsq3, sq_nonneg Vdc]

/-! ### Multi-inverter product covering bounds -/

/-- Multi-inverter product covering bound: if every inverter `i : Fin n` admits a switching vector
`ui ∈ Microgrid.inverterSwitchingSet Vdc` within distance `r` of `Microgrid.inverterSlice u i`,
then `u : EuclideanSpace ℝ (Fin 2 × Fin n)` admits a stacked switching vector
`ui ∈ Microgrid.multiInverterSwitchingSet n Vdc` within distance `√n * r`. -/
theorem exists_multiSwitchingVec_dist_le {n : ℕ} {Vdc r : ℝ}
    (u : EuclideanSpace ℝ (Fin 2 × Fin n))
    (hcov : ∀ i : Fin n, ∃ ui ∈ inverterSwitchingSet Vdc, ‖inverterSlice u i - ui‖ ≤ r) :
    ∃ ui ∈ multiInverterSwitchingSet n Vdc, ‖u - ui‖ ≤ Real.sqrt n * r := by
  have hstates :
      ∀ i : Fin n, ∃ s : Fin 2 × Fin 2 × Fin 2, ‖inverterSlice u i - switchingVec2 Vdc s‖ ≤ r := by
    intro i
    rcases hcov i with ⟨ui, hui, hdist⟩
    rw [mem_inverterSwitchingSet_iff] at hui
    rcases hui with ⟨s, rfl⟩
    exact ⟨s, hdist⟩
  choose s hs using hstates
  refine ⟨multiSwitchingVec Vdc s, multiSwitchingVec_mem_multiInverterSwitchingSet Vdc s, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, norm_le_zero_iff]
    ext ⟨j, i⟩
    exact Fin.elim0 i
  · have hr : 0 ≤ r := (norm_nonneg _).trans (hs ⟨0, hn⟩)
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg n) hr)]
    calc
      ‖u - multiSwitchingVec Vdc s‖ ^ 2
        = ∑ i : Fin n, ‖inverterSlice u i - switchingVec2 Vdc (s i)‖ ^ 2 := by
          rw [norm_sq_eq_sum_norm_sq_inverterSlice]
          simp [inverterSlice_sub, inverterSlice_multiSwitchingVec]
      _ ≤ ∑ _ : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ ↦
          (sq_le_sq₀ (norm_nonneg _) hr).mpr (hs i)
      _ = (n : ℝ) * r ^ 2 := by simp
      _ = (Real.sqrt n * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Multi-inverter covering bound when every inverter slice belongs to the single-inverter
regular hexagon `convexHull ℝ (Microgrid.inverterSwitchingSet Vdc : Set _)`. -/
theorem exists_multiSwitchingVec_dist_le_of_slice_mem_convexHull {n : ℕ} {Vdc : ℝ}
    (hVdc : 0 ≤ Vdc) (u : EuclideanSpace ℝ (Fin 2 × Fin n))
    (hu : ∀ i : Fin n,
      inverterSlice u i ∈
        convexHull ℝ (inverterSwitchingSet Vdc : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ ui ∈ multiInverterSwitchingSet n Vdc,
      ‖u - ui‖ ≤ Real.sqrt n * ((2 / (3 * Real.sqrt 3)) * Vdc) :=
  exists_multiSwitchingVec_dist_le u fun i ↦
    exists_switchingVec_dist_le_of_mem_convexHull hVdc (hu i)

/-- Multi-inverter covering bound when every inverter slice lies in the inscribed closed ball
`‖inverterSlice u i‖ ≤ Vdc / √3`. -/
theorem exists_multiSwitchingVec_dist_le_of_slice_norm_le {n : ℕ} {Vdc : ℝ}
    (hVdc : 0 ≤ Vdc) (u : EuclideanSpace ℝ (Fin 2 × Fin n))
    (hu : ∀ i : Fin n, ‖inverterSlice u i‖ ≤ Vdc / Real.sqrt 3) :
    ∃ ui ∈ multiInverterSwitchingSet n Vdc,
      ‖u - ui‖ ≤ Real.sqrt n * ((2 / (3 * Real.sqrt 3)) * Vdc) :=
  exists_multiSwitchingVec_dist_le u fun i ↦
    exists_switchingVec_dist_le_of_norm_le hVdc (hu i)

/-- Multi-inverter covering bound on the global closed ball `‖u‖ ≤ Vdc / √3` in
`EuclideanSpace ℝ (Fin 2 × Fin n)`. -/
theorem exists_multiSwitchingVec_dist_le_of_norm_le {n : ℕ} {Vdc : ℝ}
    (hVdc : 0 ≤ Vdc) {u : EuclideanSpace ℝ (Fin 2 × Fin n)} (hu : ‖u‖ ≤ Vdc / Real.sqrt 3) :
    ∃ ui ∈ multiInverterSwitchingSet n Vdc,
      ‖u - ui‖ ≤ Real.sqrt n * ((2 / (3 * Real.sqrt 3)) * Vdc) :=
  exists_multiSwitchingVec_dist_le_of_slice_norm_le hVdc u fun i ↦
    (norm_inverterSlice_le u i).trans hu

end Papers.arxiv_2407_07281
