

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Collocation method for a
   functional equation arising in behavioral sciences", arXiv:2411.01862,
   https://arxiv.org/abs/2411.01862, DOI: https://doi.org/10.1016/j.cam.2024.116343. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01862.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Basepoint Norms, Boundary Reduction, and Existence on `H_0^1[0, 1]`

Develops the normed-space properties of `H1Icc.normAt`, boundary-condition reduction to
homogeneous Dirichlet data, the Neumann series inverse `(I - A)⁻¹` on `H01Icc`, and Banach
fixed-point existence, uniqueness, and norm bounds for `u = T u + f`.

## Main declarations

* `Papers.arxiv_2411_01862.H1Icc.normAt_zero`,
  `Papers.arxiv_2411_01862.H1Icc.normAt_eq_zero_iff`,
  `Papers.arxiv_2411_01862.H1Icc.normAt_neg`,
  `Papers.arxiv_2411_01862.H1Icc.normAt_add_le`,
  `Papers.arxiv_2411_01862.H1Icc.normAt_sub_le`,
  `Papers.arxiv_2411_01862.H1Icc.normAt_smul`,
  `Papers.arxiv_2411_01862.H1Icc.normAt_le_two_mul_normAt`,
  `Papers.arxiv_2411_01862.H1Icc.abs_apply_le_normAt`: norm axioms, pointwise bound, and uniform
  equivalence between basepoint norms `H1Icc.normAt ξ`.
* `Papers.arxiv_2411_01862.H01Icc.normAt_pt0`, `Papers.arxiv_2411_01862.H01Icc.normAt_pt1`:
  agreement of `H1Icc.normAt` at the endpoints `0` and `1` with the `H01Icc` norm.
* `Papers.arxiv_2411_01862.one_le_lipNorm_phi`,
  `Papers.arxiv_2411_01862.two_le_one_add_lipNorm_phi`,
  `Papers.arxiv_2411_01862.lipNorm_phi1_add_phi2_lt_half`,
  `Papers.arxiv_2411_01862.opNorm_opT_lt_one`: coefficient lower/upper bounds under `(A)` and the
  contraction hypothesis `(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) < 1`.
* `Papers.arxiv_2411_01862.linearBoundaryH1`, `Papers.arxiv_2411_01862.opTMap_lipschitz`,
  `Papers.arxiv_2411_01862.boundaryShiftForcing`, `Papers.arxiv_2411_01862.boundaryShiftCoeffs`,
  `Papers.arxiv_2411_01862.boundaryShift_iff`, `Papers.arxiv_2411_01862.boundaryShift_sol_iff`:
  affine reduction of general boundary values `u(0) = u₀, u(1) = u₁` to homogeneous Dirichlet data
  in `H_0^1[0, 1]`.
* `Papers.arxiv_2411_01862.invOneSubCLM`, `Papers.arxiv_2411_01862.comp_invOneSubCLM`,
  `Papers.arxiv_2411_01862.invOneSubCLM_comp`,
  `Papers.arxiv_2411_01862.invOneSubCLM_apply_eq_tsum`,
  `Papers.arxiv_2411_01862.opNorm_invOneSubCLM_le`: Neumann series inverse `(I - A)⁻¹` for strict
  contractions `A : H01Icc →L[ℝ] H01Icc`.
* `Papers.arxiv_2411_01862.contractingWith_opT_add`, `Papers.arxiv_2411_01862.existsUnique_sol`,
  `Papers.arxiv_2411_01862.exactSol`, `Papers.arxiv_2411_01862.exactSol_eq_invOneSub`,
  `Papers.arxiv_2411_01862.exactSol_eq_tsum`, `Papers.arxiv_2411_01862.norm_exactSol_le_opNorm`,
  `Papers.arxiv_2411_01862.norm_exactSol_le`, `Papers.arxiv_2411_01862.tendsto_picard_exactSol`,
  `Papers.arxiv_2411_01862.existsUnique_boundarySol`: existence, uniqueness, explicit
  geometric-series representation, a priori norm estimates, Picard iteration convergence, and
  well-posedness for general Dirichlet boundary data.

## Source correspondence

Formalizes the `H^1` / `H_0^1` basepoint norm discussion, Eq. (3), the boundary-condition
reduction, Theorem 1, and Eq. (4) from Section 2 of the paper.
-/

@[expose] public section

open scoped NNReal Topology

namespace Papers.arxiv_2411_01862

/-! ### Norm axioms and equivalence for `H1Icc.normAt` -/

namespace H1Icc

@[simp]
theorem normAt_zero (ξ : Icc01) : normAt ξ 0 = 0 := by
  simp [normAt_def]

/-- A Lipschitz function on `[0, 1]` has zero basepoint norm `normAt ξ` iff it is identically
zero. -/
@[simp]
theorem normAt_eq_zero_iff (ξ : Icc01) (v : H1Icc) : normAt ξ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ext fun x ↦ ?_, fun h ↦ by subst h; exact normAt_zero ξ⟩
  have hdef : |v ξ| + lipNorm v = 0 := by rwa [← normAt_def]
  have habs_zero : |v ξ| = 0 := by linarith [abs_nonneg (v ξ), lipNorm_nonneg v]
  have hlip_zero : lipNorm v = 0 := by linarith [abs_nonneg (v ξ), lipNorm_nonneg v]
  have hconst := (lipNorm_eq_zero_iff v.lip).mp hlip_zero x ξ
  simpa [zero_apply, abs_eq_zero.mp habs_zero] using hconst

/-- Symmetry under negation of the basepoint norm `normAt`. -/
@[simp]
theorem normAt_neg (ξ : Icc01) (v : H1Icc) : normAt ξ (-v) = normAt ξ v := by
  rw [normAt_def, normAt_def, neg_apply, abs_neg]
  exact congrArg (|v ξ| + ·) (lipNorm_neg (v : Icc01 → ℝ))

/-- Triangle inequality for the basepoint norm `normAt`. -/
theorem normAt_add_le (ξ : Icc01) (u v : H1Icc) :
    normAt ξ (u + v) ≤ normAt ξ u + normAt ξ v := by
  rw [normAt_def, normAt_def, normAt_def, add_apply]
  have hadd : lipNorm (fun x ↦ u x + v x) ≤ lipNorm u + lipNorm v := lipNorm_add_le u.lip v.lip
  have htri : |u ξ + v ξ| ≤ |u ξ| + |v ξ| := abs_add_le _ _
  change |u ξ + v ξ| + lipNorm (fun x ↦ u x + v x) ≤ (|u ξ| + lipNorm u) + (|v ξ| + lipNorm v)
  linarith

/-- Triangle inequality for differences under `normAt`. -/
theorem normAt_sub_le (ξ : Icc01) (u v : H1Icc) :
    normAt ξ (u - v) ≤ normAt ξ u + normAt ξ v := by
  simpa only [sub_eq_add_neg, normAt_neg] using normAt_add_le ξ u (-v)

/-- Positive homogeneity of the basepoint norm `normAt`. -/
theorem normAt_smul (ξ : Icc01) (a : ℝ) (v : H1Icc) :
    normAt ξ (a • v) = |a| * normAt ξ v := by
  rw [normAt_def, normAt_def, smul_apply, abs_mul]
  have hsmul : lipNorm (fun x ↦ a * v x) = |a| * lipNorm v := lipNorm_smul a v.lip
  change |a| * |v ξ| + lipNorm (fun x ↦ a * v x) = |a| * (|v ξ| + lipNorm v)
  rw [hsmul]
  ring

/-- Uniform equivalence `normAt ξ₁ v ≤ 2 * normAt ξ₂ v` across basepoints `ξ₁, ξ₂ ∈ [0, 1]`. -/
theorem normAt_le_two_mul_normAt (ξ₁ ξ₂ : Icc01) (v : H1Icc) :
    normAt ξ₁ v ≤ 2 * normAt ξ₂ v := by
  rw [normAt_def, normAt_def]
  have hv_diff : |v ξ₁ - v ξ₂| ≤ lipNorm v := by
    calc |v ξ₁ - v ξ₂| ≤ lipNorm v * dist ξ₁ ξ₂ := abs_sub_le_lipNorm_mul_dist v.lip ξ₁ ξ₂
      _ ≤ lipNorm v * 1 := mul_le_mul_of_nonneg_left (dist_Icc01_le_one ξ₁ ξ₂) (lipNorm_nonneg v)
      _ = lipNorm v := mul_one _
  have hv_pt : |v ξ₁| ≤ |v ξ₂| + lipNorm v := by
    calc |v ξ₁| = |(v ξ₁ - v ξ₂) + v ξ₂| := by ring_nf
      _ ≤ |v ξ₁ - v ξ₂| + |v ξ₂| := abs_add_le _ _
      _ ≤ lipNorm v + |v ξ₂| := by linarith
      _ = |v ξ₂| + lipNorm v := add_comm _ _
  linarith [abs_nonneg (v ξ₂)]

/-- Pointwise bound `|v x| ≤ normAt ξ v` for `v : H1Icc`. -/
theorem abs_apply_le_normAt (ξ : Icc01) (v : H1Icc) (x : Icc01) :
    |v x| ≤ normAt ξ v := by
  rw [normAt_def]
  calc |v x| = |(v x - v ξ) + v ξ| := by ring_nf
    _ ≤ |v x - v ξ| + |v ξ| := abs_add_le _ _
    _ ≤ lipNorm v * dist x ξ + |v ξ| :=
      add_le_add (abs_sub_le_lipNorm_mul_dist v.lip x ξ) le_rfl
    _ ≤ lipNorm v * 1 + |v ξ| :=
      add_le_add (mul_le_mul_of_nonneg_left (dist_Icc01_le_one x ξ) (lipNorm_nonneg v)) le_rfl
    _ = |v ξ| + lipNorm v := by ring

end H1Icc

namespace H01Icc

/-- On `H_0^1[0, 1]`, the basepoint norm anchored at `0` agrees with `‖v‖`. -/
@[simp]
theorem normAt_pt0 (v : H01Icc) : H1Icc.normAt pt0 v.toH1 = ‖v‖ := by
  rw [H1Icc.normAt_def, H01Icc.norm_def, v.toH1_apply pt0, v.apply_pt0, abs_zero, zero_add]

/-- On `H_0^1[0, 1]`, the basepoint norm anchored at `1` agrees with `‖v‖`. -/
@[simp]
theorem normAt_pt1 (v : H01Icc) : H1Icc.normAt pt1 v.toH1 = ‖v‖ := by
  rw [H1Icc.normAt_def, H01Icc.norm_def, v.toH1_apply pt1, v.apply_pt1, abs_zero, zero_add]

end H01Icc

/-! ### Coefficient consequences under `(A)` and contraction -/

/-- Under assumptions `(A)`, `φ(0) = 0` and `φ(1) = 1` imply `1 ≤ ‖φ‖`. -/
theorem one_le_lipNorm_phi (c : AdmissibleCoeffs) : 1 ≤ lipNorm c.phi := by
  have hdist : dist pt1 pt0 = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, coe_pt1, coe_pt0, sub_zero, abs_one]
  calc (1 : ℝ) = |c.phi pt1 - c.phi pt0| := by rw [c.phi_one, c.phi_zero, sub_zero, abs_one]
    _ ≤ lipNorm c.phi * dist pt1 pt0 := abs_sub_le_lipNorm_mul_dist c.phi.lip pt1 pt0
    _ = lipNorm c.phi := by rw [hdist, mul_one]

/-- Under assumptions `(A)`, `2 ≤ 1 + ‖φ‖`. -/
theorem two_le_one_add_lipNorm_phi (c : AdmissibleCoeffs) : 2 ≤ 1 + lipNorm c.phi := by
  linarith [one_le_lipNorm_phi c]

/-- Under `(A)` and the contraction hypothesis `(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) < 1`, we necessarily have
`‖φ₁‖ + ‖φ₂‖ < 1 / 2`. -/
theorem lipNorm_phi1_add_phi2_lt_half (c : AdmissibleCoeffs) (hc : contractConst c < 1) :
    lipNorm c.phi1 + lipNorm c.phi2 < 1 / 2 := by
  have hsum_nonneg : 0 ≤ lipNorm c.phi1 + lipNorm c.phi2 :=
    add_nonneg (lipNorm_nonneg c.phi1) (lipNorm_nonneg c.phi2)
  have hmul : 2 * (lipNorm c.phi1 + lipNorm c.phi2) ≤ contractConst c := by
    rw [contractConst_def]
    exact mul_le_mul_of_nonneg_right (two_le_one_add_lipNorm_phi c) hsum_nonneg
  linarith

/-- Under the contraction hypothesis `contractConst c < 1`, the bounded linear operator `opT c`
has operator norm strictly less than `1`. -/
theorem opNorm_opT_lt_one (c : AdmissibleCoeffs) (hc : contractConst c < 1) : ‖opT c‖ < 1 :=
  (opNorm_opT_le c).trans_lt hc

/-! ### General boundary-condition reduction -/

/-- Affine interpolant `x ↦ (1 - x) u₀ + x u₁` in `H^1[0, 1]` matching Dirichlet values `u₀` at
`0` and `u₁` at `1`. -/
def linearBoundaryH1 (u0 u1 : ℝ) : H1Icc :=
  let f : Icc01 → ℝ := fun x ↦ (1 - (x : ℝ)) * u0 + (x : ℝ) * u1
  have hlip : LipschitzWith ‖u1 - u0‖₊ f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
      have hid : f x - f y = (u1 - u0) * ((x : ℝ) - (y : ℝ)) := by
        dsimp only [f]
        ring
      rw [hid, abs_mul]
  { toContinuousMap := ⟨f, hlip.continuous⟩
    lipschitz := ⟨_, hlip⟩ }

@[simp]
theorem linearBoundaryH1_apply (u0 u1 : ℝ) (x : Icc01) :
    linearBoundaryH1 u0 u1 x = (1 - (x : ℝ)) * u0 + (x : ℝ) * u1 := rfl

/-- Evaluation of `linearBoundaryH1 u0 u1` at `0`. -/
theorem linearBoundaryH1_pt0 (u0 u1 : ℝ) : linearBoundaryH1 u0 u1 pt0 = u0 := by
  simp

/-- Evaluation of `linearBoundaryH1 u0 u1` at `1`. -/
theorem linearBoundaryH1_pt1 (u0 u1 : ℝ) : linearBoundaryH1 u0 u1 pt1 = u1 := by
  simp

/-- The nonlocal operator `opTMap c` preserves Lipschitz continuity on `H^1[0, 1]`. -/
theorem opTMap_lipschitz (c : AdmissibleCoeffs) (w : H1Icc) :
    ∃ K : ℝ≥0, LipschitzWith K (opTMap c w) := by
  obtain ⟨Kp, hp⟩ := c.phi.lip
  obtain ⟨K1, h1⟩ := c.phi1.lip
  obtain ⟨K2, h2⟩ := c.phi2.lip
  obtain ⟨Kw, hw⟩ := w.lip
  let M : ℝ≥0 := ‖w pt0‖₊ + Kw
  have hw_bound : ∀ z : Icc01, |w z| ≤ (M : ℝ) := fun z ↦ by
    have hz : dist (w z) (w pt0) ≤ Kw * dist z pt0 := hw.dist_le_mul z pt0
    rw [Real.dist_eq] at hz
    have hdz : dist z pt0 ≤ 1 := dist_Icc01_le_one z pt0
    calc |w z| = |(w z - w pt0) + w pt0| := by ring_nf
      _ ≤ |w z - w pt0| + |w pt0| := abs_add_le _ _
      _ ≤ Kw * dist z pt0 + |w pt0| := by linarith
      _ ≤ Kw * 1 + |w pt0| := by
        gcongr
      _ = (M : ℝ) := by
        simp only [M, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs]
        ring
  refine ⟨Kp * (2 * M) + Kw * K1 + Kw * K2, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq]
  have hid : opTMap c w x - opTMap c w y =
      (c.phi x - c.phi y) * (w (c.phi1Val x) - w (c.phi2Val x)) +
        c.phi y * (w (c.phi1Val x) - w (c.phi1Val y)) +
        (1 - c.phi y) * (w (c.phi2Val x) - w (c.phi2Val y)) := by
    simp only [opTMap_def]; ring
  have hphi_b : |c.phi y| ≤ 1 := by
    rw [abs_of_nonneg (c.phi_nonneg y)]; exact c.phi_le_one y
  have h1phi_b : |1 - c.phi y| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (c.phi_le_one y))]; linarith [c.phi_nonneg y]
  have hp_xy : |c.phi x - c.phi y| ≤ Kp * dist x y := by
    simpa only [Real.dist_eq] using hp.dist_le_mul x y
  have h1_xy : |w (c.phi1Val x) - w (c.phi1Val y)| ≤ Kw * K1 * dist x y := by
    have hwa := hw.dist_le_mul (c.phi1Val x) (c.phi1Val y)
    have h1a := h1.dist_le_mul x y
    rw [Subtype.dist_eq, Real.dist_eq, AdmissibleCoeffs.coe_phi1Val,
      AdmissibleCoeffs.coe_phi1Val] at hwa
    rw [Real.dist_eq] at h1a
    calc |w (c.phi1Val x) - w (c.phi1Val y)|
        ≤ Kw * |c.phi1 x - c.phi1 y| := by simpa only [Real.dist_eq] using hwa
      _ ≤ Kw * (K1 * dist x y) := mul_le_mul_of_nonneg_left h1a Kw.coe_nonneg
      _ = Kw * K1 * dist x y := by ring
  have h2_xy : |w (c.phi2Val x) - w (c.phi2Val y)| ≤ Kw * K2 * dist x y := by
    have hwa := hw.dist_le_mul (c.phi2Val x) (c.phi2Val y)
    have h2a := h2.dist_le_mul x y
    rw [Subtype.dist_eq, Real.dist_eq, AdmissibleCoeffs.coe_phi2Val,
      AdmissibleCoeffs.coe_phi2Val] at hwa
    rw [Real.dist_eq] at h2a
    calc |w (c.phi2Val x) - w (c.phi2Val y)|
        ≤ Kw * |c.phi2 x - c.phi2 y| := by simpa only [Real.dist_eq] using hwa
      _ ≤ Kw * (K2 * dist x y) := mul_le_mul_of_nonneg_left h2a Kw.coe_nonneg
      _ = Kw * K2 * dist x y := by ring
  have hterm1 : |(c.phi x - c.phi y) * (w (c.phi1Val x) - w (c.phi2Val x))| ≤
      Kp * (2 * M) * dist x y := by
    rw [abs_mul]
    have hdiff : |w (c.phi1Val x) - w (c.phi2Val x)| ≤ 2 * (M : ℝ) := by
      calc |w (c.phi1Val x) - w (c.phi2Val x)|
          ≤ |w (c.phi1Val x)| + |w (c.phi2Val x)| := abs_sub _ _
        _ ≤ (M : ℝ) + (M : ℝ) := add_le_add (hw_bound _) (hw_bound _)
        _ = 2 * (M : ℝ) := by ring
    calc |c.phi x - c.phi y| * |w (c.phi1Val x) - w (c.phi2Val x)|
        ≤ (Kp * dist x y) * (2 * (M : ℝ)) :=
          mul_le_mul hp_xy hdiff (abs_nonneg _) (mul_nonneg Kp.coe_nonneg dist_nonneg)
      _ = Kp * (2 * M) * dist x y := by ring
  have hterm2 : |c.phi y * (w (c.phi1Val x) - w (c.phi1Val y))| ≤ Kw * K1 * dist x y := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hphi_b h1_xy (abs_nonneg _) zero_le_one
  have hterm3 : |(1 - c.phi y) * (w (c.phi2Val x) - w (c.phi2Val y))| ≤ Kw * K2 * dist x y := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul h1phi_b h2_xy (abs_nonneg _) zero_le_one
  rw [hid]
  calc |(c.phi x - c.phi y) * (w (c.phi1Val x) - w (c.phi2Val x)) +
          c.phi y * (w (c.phi1Val x) - w (c.phi1Val y)) +
          (1 - c.phi y) * (w (c.phi2Val x) - w (c.phi2Val y))|
      ≤ |(c.phi x - c.phi y) * (w (c.phi1Val x) - w (c.phi2Val x))| +
          |c.phi y * (w (c.phi1Val x) - w (c.phi1Val y))| +
          |(1 - c.phi y) * (w (c.phi2Val x) - w (c.phi2Val y))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Kp * (2 * M) * dist x y + Kw * K1 * dist x y + Kw * K2 * dist x y :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ↑(Kp * (2 * M) + Kw * K1 + Kw * K2) * dist x y := by
        push_cast; ring

/-- Shifted forcing function `f + T h - h ∈ H_0^1[0, 1]` obtained when subtracting the affine
boundary interpolant `h = linearBoundaryH1 u0 u1`. -/
noncomputable def boundaryShiftForcing (c : AdmissibleCoeffs) (u0 u1 : ℝ) : H01Icc :=
  let h := linearBoundaryH1 u0 u1
  let hLip := opTMap_lipschitz c h
  let Th : H1Icc :=
    { toContinuousMap := ⟨opTMap c h, hLip.choose_spec.continuous⟩
      lipschitz := hLip }
  { toH1 := c.f.toH1 + (Th - h)
    map_pt0 := by
      simp [Th, opTMap_def, c.phi_zero, h]
    map_pt1 := by
      simp [Th, opTMap_def, c.phi_one, h] }

/-- Pointwise evaluation formula for `boundaryShiftForcing`. -/
theorem boundaryShiftForcing_apply (c : AdmissibleCoeffs) (u0 u1 : ℝ) (x : Icc01) :
    boundaryShiftForcing c u0 u1 x =
      c.f x + (opTMap c (linearBoundaryH1 u0 u1) x - linearBoundaryH1 u0 u1 x) :=
  rfl

/-- Modified admissible coefficients with the same `(φ, φ₁, φ₂)` and shifted forcing
`boundaryShiftForcing c u0 u1`. -/
noncomputable def boundaryShiftCoeffs (c : AdmissibleCoeffs) (u0 u1 : ℝ) : AdmissibleCoeffs where
  phi := c.phi
  phi1 := c.phi1
  phi2 := c.phi2
  f := boundaryShiftForcing c u0 u1
  phi_zero := c.phi_zero
  phi_one := c.phi_one
  phi_nonneg := c.phi_nonneg
  phi_le_one := c.phi_le_one
  phi1_one := c.phi1_one
  phi1_nonneg := c.phi1_nonneg
  phi1_le_one := c.phi1_le_one
  phi2_zero := c.phi2_zero
  phi2_nonneg := c.phi2_nonneg
  phi2_le_one := c.phi2_le_one

@[simp]
theorem boundaryShiftCoeffs_phi (c : AdmissibleCoeffs) (u0 u1 : ℝ) :
    (boundaryShiftCoeffs c u0 u1).phi = c.phi := rfl

@[simp]
theorem boundaryShiftCoeffs_phi1 (c : AdmissibleCoeffs) (u0 u1 : ℝ) :
    (boundaryShiftCoeffs c u0 u1).phi1 = c.phi1 := rfl

@[simp]
theorem boundaryShiftCoeffs_phi2 (c : AdmissibleCoeffs) (u0 u1 : ℝ) :
    (boundaryShiftCoeffs c u0 u1).phi2 = c.phi2 := rfl

@[simp]
theorem boundaryShiftCoeffs_f (c : AdmissibleCoeffs) (u0 u1 : ℝ) :
    (boundaryShiftCoeffs c u0 u1).f = boundaryShiftForcing c u0 u1 := rfl

/-- Shifting the boundary values preserves the contraction constant `contractConst`. -/
@[simp]
theorem contractConst_boundaryShiftCoeffs (c : AdmissibleCoeffs) (u0 u1 : ℝ) :
    contractConst (boundaryShiftCoeffs c u0 u1) = contractConst c := rfl

/-- Shifting the boundary values preserves the linear operator `opT`. -/
@[simp]
theorem opT_boundaryShiftCoeffs (c : AdmissibleCoeffs) (u0 u1 : ℝ) :
    opT (boundaryShiftCoeffs c u0 u1) = opT c := by
  ext v x
  simp only [opT_apply, boundaryShiftCoeffs_phi]
  rfl

/-- Equivalence between solving the inhomogeneous functional equation `u = T u + f` with boundary
data `u(0) = u₀, u(1) = u₁` and solving the homogeneous `H_0^1` problem for `v = u - h`. -/
theorem boundaryShift_iff (c : AdmissibleCoeffs) (u0 u1 : ℝ) (u : H1Icc)
    (hu0 : u pt0 = u0) (hu1 : u pt1 = u1) :
    (∀ x, u x = opTMap c u x + c.f x) ↔
      let v : H01Icc :=
        { toH1 := u - linearBoundaryH1 u0 u1
          map_pt0 := by simp [hu0]
          map_pt1 := by simp [hu1] }
      v = opT (boundaryShiftCoeffs c u0 u1) v + (boundaryShiftCoeffs c u0 u1).f := by
  dsimp only
  let v : H01Icc :=
    { toH1 := u - linearBoundaryH1 u0 u1
      map_pt0 := by simp [hu0]
      map_pt1 := by simp [hu1] }
  have huv : ∀ x : Icc01, u x = v x + linearBoundaryH1 u0 u1 x := fun x ↦ by
    change u x = (u x - linearBoundaryH1 u0 u1 x) + linearBoundaryH1 u0 u1 x
    ring
  have hTsplit : ∀ x : Icc01,
      opTMap c u x = opT c v x + opTMap c (linearBoundaryH1 u0 u1) x := fun x ↦ by
    rw [opTMap_def, opT_apply, opTMap_def]
    have h1 : u (c.phi1Val x) = v (c.phi1Val x) + linearBoundaryH1 u0 u1 (c.phi1Val x) :=
      huv (c.phi1Val x)
    have h2 : u (c.phi2Val x) = v (c.phi2Val x) + linearBoundaryH1 u0 u1 (c.phi2Val x) :=
      huv (c.phi2Val x)
    dsimp only at h1 h2 ⊢
    rw [h1, h2]
    ring
  constructor
  · intro hu
    refine H01Icc.ext fun x ↦ ?_
    have hx : (u : Icc01 → ℝ) x = opTMap c u x + c.f x := hu x
    have huvx : (u : Icc01 → ℝ) x = v x + linearBoundaryH1 u0 u1 x := huv x
    rw [huvx, hTsplit x] at hx
    rw [H01Icc.add_apply, opT_boundaryShiftCoeffs, boundaryShiftCoeffs_f,
      boundaryShiftForcing_apply]
    linarith
  · intro hv x
    have hx : v x = (opT (boundaryShiftCoeffs c u0 u1) v + (boundaryShiftCoeffs c u0 u1).f) x :=
      congrArg (fun w : H01Icc ↦ w x) hv
    rw [H01Icc.add_apply, opT_boundaryShiftCoeffs, boundaryShiftCoeffs_f,
      boundaryShiftForcing_apply] at hx
    have huvx : (u : Icc01 → ℝ) x = v x + linearBoundaryH1 u0 u1 x := huv x
    change (u : Icc01 → ℝ) x = opTMap c u x + c.f x
    rw [huvx, hTsplit x]
    linarith

/-- Bundled equivalence characterizing solutions `u ∈ H^1[0, 1]` with boundary values
`u(0) = u₀, u(1) = u₁` as translates `v + linearBoundaryH1 u0 u1` of `H_0^1[0, 1]` solutions. -/
theorem boundaryShift_sol_iff (c : AdmissibleCoeffs) (u0 u1 : ℝ) (u : H1Icc) :
    (u pt0 = u0 ∧ u pt1 = u1 ∧ ∀ x, u x = opTMap c u x + c.f x) ↔
      ∃ v : H01Icc, u = v.toH1 + linearBoundaryH1 u0 u1 ∧
        v = opT (boundaryShiftCoeffs c u0 u1) v + (boundaryShiftCoeffs c u0 u1).f := by
  constructor
  · rintro ⟨hu0, hu1, hu⟩
    let v : H01Icc :=
      { toH1 := u - linearBoundaryH1 u0 u1
        map_pt0 := by simp [hu0]
        map_pt1 := by simp [hu1] }
    refine ⟨v, H1Icc.ext fun x ↦ ?_, (boundaryShift_iff c u0 u1 u hu0 hu1).mp hu⟩
    change u x = (u x - linearBoundaryH1 u0 u1 x) + linearBoundaryH1 u0 u1 x
    ring
  · rintro ⟨v, rfl, hv⟩
    have hu0 : (v.toH1 + linearBoundaryH1 u0 u1) pt0 = u0 := by
      rw [H1Icc.add_apply, H01Icc.toH1_apply, v.apply_pt0, zero_add, linearBoundaryH1_pt0]
    have hu1 : (v.toH1 + linearBoundaryH1 u0 u1) pt1 = u1 := by
      rw [H1Icc.add_apply, H01Icc.toH1_apply, v.apply_pt1, zero_add, linearBoundaryH1_pt1]
    refine ⟨hu0, hu1, (boundaryShift_iff c u0 u1 (v.toH1 + linearBoundaryH1 u0 u1) hu0 hu1).mpr ?_⟩
    have hv_eq :
        ({ toH1 := (v.toH1 + linearBoundaryH1 u0 u1) - linearBoundaryH1 u0 u1
           map_pt0 := by simp
           map_pt1 := by simp } : H01Icc) = v :=
      H01Icc.ext fun x ↦ by
        change (v.toH1 x + linearBoundaryH1 u0 u1 x) - linearBoundaryH1 u0 u1 x = v x
        rw [H01Icc.toH1_apply, add_sub_cancel_right]
    simpa only [hv_eq] using hv

/-! ### Neumann geometric-series inverse for contractions on `H01Icc` -/

/-- The Neumann-series inverse `(I - A)⁻¹` on `H_0^1[0, 1]` for any bounded linear operator `A`
with `‖A‖ < 1`. -/
noncomputable def invOneSubCLM (A : H01Icc →L[ℝ] H01Icc) (hA : ‖A‖ < 1) :
    H01Icc →L[ℝ] H01Icc :=
  ↑(Units.oneSub A hA)⁻¹

/-- Right inverse identity `(I - A) ∘ (I - A)⁻¹ = I`. -/
theorem comp_invOneSubCLM (A : H01Icc →L[ℝ] H01Icc) (hA : ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ H01Icc - A).comp (invOneSubCLM A hA) =
      ContinuousLinearMap.id ℝ H01Icc :=
  (Units.oneSub A hA).val_inv

/-- Left inverse identity `(I - A)⁻¹ ∘ (I - A) = I`. -/
theorem invOneSubCLM_comp (A : H01Icc →L[ℝ] H01Icc) (hA : ‖A‖ < 1) :
    (invOneSubCLM A hA).comp (ContinuousLinearMap.id ℝ H01Icc - A) =
      ContinuousLinearMap.id ℝ H01Icc :=
  (Units.oneSub A hA).inv_val

/-- Pointwise geometric series expansion `(I - A)⁻¹ v = ∑' k, A^k v`. -/
theorem invOneSubCLM_apply_eq_tsum (A : H01Icc →L[ℝ] H01Icc) (hA : ‖A‖ < 1) (v : H01Icc) :
    invOneSubCLM A hA v = ∑' k : ℕ, (A ^ k) v := by
  have hsum : Summable (fun k : ℕ ↦ A ^ k) := summable_geometric_of_norm_lt_one hA
  change (∑' k : ℕ, A ^ k) v = ∑' k : ℕ, (A ^ k) v
  exact (hsum.hasSum.map (ContinuousLinearMap.apply ℝ H01Icc v)
    (ContinuousLinearMap.continuous _)).tsum_eq.symm

/-- Operator norm bound `‖(I - A)⁻¹‖ ≤ (1 - ‖A‖)⁻¹` for `‖A‖ < 1`. -/
theorem opNorm_invOneSubCLM_le (A : H01Icc →L[ℝ] H01Icc) (hA : ‖A‖ < 1) :
    ‖invOneSubCLM A hA‖ ≤ (1 - ‖A‖)⁻¹ := by
  have hle := tsum_geometric_le_of_norm_lt_one A hA
  have hid : ‖(1 : H01Icc →L[ℝ] H01Icc)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  change ‖∑' k : ℕ, A ^ k‖ ≤ (1 - ‖A‖)⁻¹
  linarith

/-! ### Existence, uniqueness, explicit representation, and norm bounds -/

/-- Under `contractConst c < 1`, the affine operator `u ↦ T u + f` is a strict contraction on
`H_0^1[0, 1]` with constant `(contractConst c).toNNReal`. -/
theorem contractingWith_opT_add (c : AdmissibleCoeffs) (hc : contractConst c < 1) :
    ContractingWith (contractConst c).toNNReal (fun u : H01Icc ↦ opT c u + c.f) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  · rw [← NNReal.coe_lt_one, Real.coe_toNNReal _ (contractConst_nonneg c)]
    exact hc
  · rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub,
      Real.coe_toNNReal _ (contractConst_nonneg c)]
    exact norm_opT_le c (u - v)

/-- Canonical unique solution in `H_0^1[0, 1]` of `u = T u + f` under `contractConst c < 1`. -/
noncomputable def exactSol (c : AdmissibleCoeffs) (hc : contractConst c < 1) : H01Icc :=
  (contractingWith_opT_add c hc).fixedPoint (fun u : H01Icc ↦ opT c u + c.f)

/-- Fixed-point property `exactSol c hc = opT c (exactSol c hc) + c.f`. -/
theorem exactSol_spec (c : AdmissibleCoeffs) (hc : contractConst c < 1) :
    exactSol c hc = opT c (exactSol c hc) + c.f :=
  ((contractingWith_opT_add c hc).fixedPoint_isFixedPt).symm

/-- Uniqueness of solutions to `u = opT c u + c.f` in `H_0^1[0, 1]`. -/
theorem exactSol_unique (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    {u : H01Icc} (hu : u = opT c u + c.f) : u = exactSol c hc :=
  (contractingWith_opT_add c hc).fixedPoint_unique hu.symm

/-- Existence and uniqueness of a solution to `u = T u + f` in `H_0^1[0, 1]` under
`(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) < 1`. -/
theorem existsUnique_sol (c : AdmissibleCoeffs) (hc : contractConst c < 1) :
    ∃! u : H01Icc, u = opT c u + c.f :=
  ⟨exactSol c hc, exactSol_spec c hc, fun _ hu ↦ exactSol_unique c hc hu⟩

/-- Explicit representation `u = (I - T)⁻¹ f` for the unique solution. -/
theorem exactSol_eq_invOneSub (c : AdmissibleCoeffs) (hc : contractConst c < 1) :
    exactSol c hc = invOneSubCLM (opT c) (opNorm_opT_lt_one c hc) c.f := by
  let w : H01Icc := invOneSubCLM (opT c) (opNorm_opT_lt_one c hc) c.f
  have hcomp := congrArg (fun L : H01Icc →L[ℝ] H01Icc ↦ L c.f)
    (comp_invOneSubCLM (opT c) (opNorm_opT_lt_one c hc))
  change w - opT c w = c.f at hcomp
  have hw : w = opT c w + c.f := eq_add_of_sub_eq' hcomp
  exact (exactSol_unique c hc hw).symm

/-- Explicit Neumann series expansion `u = ∑' k, T^k f` for the unique solution. -/
theorem exactSol_eq_tsum (c : AdmissibleCoeffs) (hc : contractConst c < 1) :
    exactSol c hc = ∑' k : ℕ, ((opT c) ^ k) c.f :=
  (exactSol_eq_invOneSub c hc).trans
    (invOneSubCLM_apply_eq_tsum (opT c) (opNorm_opT_lt_one c hc) c.f)

/-- Sharp a priori norm estimate `‖u‖ ≤ ‖f‖ / (1 - ‖T‖)` for the unique solution. -/
theorem norm_exactSol_le_opNorm (c : AdmissibleCoeffs) (hc : contractConst c < 1) :
    ‖exactSol c hc‖ ≤ ‖c.f‖ / (1 - ‖opT c‖) := by
  rw [exactSol_eq_invOneSub c hc]
  calc ‖invOneSubCLM (opT c) (opNorm_opT_lt_one c hc) c.f‖
      ≤ ‖invOneSubCLM (opT c) (opNorm_opT_lt_one c hc)‖ * ‖c.f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 - ‖opT c‖)⁻¹ * ‖c.f‖ :=
        mul_le_mul_of_nonneg_right (opNorm_invOneSubCLM_le _ _) (norm_nonneg _)
    _ = ‖c.f‖ / (1 - ‖opT c‖) := by rw [div_eq_mul_inv, mul_comm]

/-- A priori norm estimate `‖u‖ ≤ ‖f‖ / (1 - (1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖))` for the unique solution. -/
theorem norm_exactSol_le (c : AdmissibleCoeffs) (hc : contractConst c < 1) :
    ‖exactSol c hc‖ ≤ ‖c.f‖ / (1 - contractConst c) := by
  refine (norm_exactSol_le_opNorm c hc).trans ?_
  have hpos : 0 < 1 - contractConst c := sub_pos.mpr hc
  have hden : 1 - contractConst c ≤ 1 - ‖opT c‖ := sub_le_sub_left (opNorm_opT_le c) 1
  gcongr

/-- Convergence of Picard iterates `(u ↦ T u + f)^[n] u₀ → exactSol c hc` in `H_0^1[0, 1]` for
any starting point `u₀`. -/
theorem tendsto_picard_exactSol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (u0 : H01Icc) :
    Filter.Tendsto (fun n ↦ (fun u ↦ opT c u + c.f)^[n] u0) Filter.atTop (𝓝 (exactSol c hc)) :=
  (contractingWith_opT_add c hc).tendsto_iterate_fixedPoint u0

/-- Existence and uniqueness of a solution `u ∈ H^1[0, 1]` to `u = T u + f` with prescribed
Dirichlet boundary values `u(0) = u₀` and `u(1) = u₁` under `contractConst c < 1`. -/
theorem existsUnique_boundarySol (c : AdmissibleCoeffs) (hc : contractConst c < 1)
    (u0 u1 : ℝ) :
    ∃! u : H1Icc, u pt0 = u0 ∧ u pt1 = u1 ∧ ∀ x, u x = opTMap c u x + c.f x := by
  have hc' : contractConst (boundaryShiftCoeffs c u0 u1) < 1 := by
    simpa only [contractConst_boundaryShiftCoeffs] using hc
  let v0 : H01Icc := exactSol (boundaryShiftCoeffs c u0 u1) hc'
  refine ⟨v0.toH1 + linearBoundaryH1 u0 u1, ?_, ?_⟩
  · exact (boundaryShift_sol_iff c u0 u1 _).mpr ⟨v0, rfl, exactSol_spec _ hc'⟩
  · intro u hu
    obtain ⟨v, huv, hv⟩ := (boundaryShift_sol_iff c u0 u1 u).mp hu
    rw [huv, exactSol_unique (boundaryShiftCoeffs c u0 u1) hc' hv]

end Papers.arxiv_2411_01862
